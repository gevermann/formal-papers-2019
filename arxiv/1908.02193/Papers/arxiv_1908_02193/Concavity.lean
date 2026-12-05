module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nabaneet Das, Subir K. Bhandari, "Bound on
   FWER for correlated normal distribution", arXiv:1908.02193v2, https://arxiv.org/abs/1908.02193,
   DOI: https://doi.org/10.1016/j.spl.2020.108943. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1908_02193.AppendixEstimates
public import Papers.arxiv_1908_02193.BonferroniBound

/-!
# Asymptotic Second-Derivative Vanishing and Concavity of $H(\rho)$ (Main Theorem 3.1)

This module completes the proof of Theorem 3.1 (`\label{theorem 1}`) and Section 4 (Step 1 and
Step 2) from Nabaneet Das and Subir K. Bhandari, *Bound on FWER for correlated normal distribution*
(`main.tex`, `arXiv:1908.02193v2`).

Specifically, for any threshold sequence $c_n$ satisfying $n\,Q(c_n) \to \alpha \in (0, 1)$ and any
compact correlation subinterval $[a, b] \subset (0, 1)$, we establish:
- **Bernstein score kernel (`Section 4.1, lines 213–220`)**: exact sign structure, zero mean
  $\int_0^1 f_n(u)\,\mathrm{d}u = 0$, positive-part integral $(1 - 1/n)^{n-1}$, and uniform $L^1$
  bound $\int_0^1 |f_n(u)|\,\mathrm{d}u \le 2$ for $f_n(u) = n(n u - 1)(1 - u)^{n-2}$.
- **Idealized first term and Case 1 / Case 2 partition (`Section 4.1, lines 204–239`)**:
  decomposing the idealized quadratic term at the critical latent point
  $z_0 = (\sqrt{1 - \rho}\,d_0(n) - c_n) / \sqrt{\rho}$ into Case 1 ($\alpha_1 \ge 1/n$,
  i.e., $z \le z_0$) and Case 2 ($\alpha_1 < 1/n$, i.e., $z > z_0$), we prove that the Case-1
  integral converges to $0$ uniformly on $[a, b]$, the Case-2 integral is strictly negative for all
  sufficiently large $n$ and converges to $0$ uniformly on $[a, b]$, and hence both the idealized
  first term and (via Lemma 6.2) `equicorrelatedSecondTerm1 n ρ (c n)` converge to $0$
  uniformly on $[a, b]$.
- **Theorem 3.1 (`\label{theorem 1}`, `lines 75–79`)**: combining Step 2 with Lemma 6.1
  (`tendsto_equicorrelatedSecondTerm2_on_Icc`, `tendsto_equicorrelatedSecondTerm3_on_Icc`),
  we prove $\lim_{n \to \infty} H_n''(\rho, c_n) = 0 \le 0$ (and $\lim_{n \to \infty}
  H_n''(\rho, z_{\alpha_n}) = 0 \le 0$ whenever $n\,\alpha_n \to \alpha \in (0, 1)$) uniformly on
  every compact $[a, b] \subset (0, 1)$ and pointwise on $(0, 1)$, together with pointwise
  convergence $H_n(\rho, z_{\alpha_n}) \to H_\infty(\rho)$ on $[0, 1]$ to the globally concave
  limit function on $[0, 1]$.

## Main declarations

- `Papers.arxiv_1908_02193.bernsteinScoreKernel`,
  `Papers.arxiv_1908_02193.bernsteinScoreKernel_def`,
  `Papers.arxiv_1908_02193.bernsteinScoreKernel_pos_of_gt_inv`,
  `Papers.arxiv_1908_02193.bernsteinScoreKernel_neg_of_lt_inv`,
  `Papers.arxiv_1908_02193.integral_bernsteinScoreKernel_Ioc_zero_one`,
  `Papers.arxiv_1908_02193.integral_bernsteinScoreKernel_Ioc_inv_one`,
  `Papers.arxiv_1908_02193.integral_abs_bernsteinScoreKernel_Ioc_le`: sign, zero-integral, and
  $L^1$ properties of $f_n(u) = n(n u - 1)(1 - u)^{n-2}$.
- `Papers.arxiv_1908_02193.equicorrelatedIdealFirstTerm`,
  `Papers.arxiv_1908_02193.equicorrelatedIdealFirstTerm_def`,
  `Papers.arxiv_1908_02193.integrable_equicorrelatedIdealFirstTerm`,
  `Papers.arxiv_1908_02193.tendsto_equicorrelatedIdealFirstTerm_Iic_critical_on_Icc`,
  `Papers.arxiv_1908_02193.tendsto_equicorrelatedSecondTerm1_Iic_critical_on_Icc`,
  `Papers.arxiv_1908_02193.eventually_equicorrelatedIdealFirstTerm_Ioi_critical_neg_on_Icc`,
  `Papers.arxiv_1908_02193.tendsto_equicorrelatedIdealFirstTerm_Ioi_critical_on_Icc`: Section 4.1
  Case 1 ($\alpha_1 \ge 1/n$) and Case 2 ($\alpha_1 < 1/n$) estimates.
- `Papers.arxiv_1908_02193.tendsto_equicorrelatedIdealFirstTerm_on_Icc`,
  `Papers.arxiv_1908_02193.tendsto_equicorrelatedIdealFirstTerm`,
  `Papers.arxiv_1908_02193.tendsto_equicorrelatedSecondTerm1_on_Icc`,
  `Papers.arxiv_1908_02193.tendsto_equicorrelatedSecondTerm1`,
  `Papers.arxiv_1908_02193.tendsto_deriv2_equicorrelatedAcceptanceProb_on_Icc`,
  `Papers.arxiv_1908_02193.tendsto_deriv2_equicorrelatedAcceptanceProb`,
  `Papers.arxiv_1908_02193.tendsto_deriv2_acceptanceProb_criticalValue_on_Icc`,
  `Papers.arxiv_1908_02193.tendsto_deriv2_acceptanceProb_criticalValue`,
  `Papers.arxiv_1908_02193.tendsto_acceptanceProb_criticalValue_and_concaveOn_limit`: Main
  Theorem 3.1 (`\label{theorem 1}`) establishing asymptotic vanishing $H_n''(\rho, z_{\alpha_n})
  \to 0 \le 0$ and global concavity of the limiting acceptance function on $[0, 1]$.

## Source correspondence

`main.tex` (`arXiv:1908.02193v2`):
- Section 4.1 (`lines 213–220`), Bernstein score kernel $f_n(\alpha_1)$:
  `Papers.arxiv_1908_02193.bernsteinScoreKernel`,
  `Papers.arxiv_1908_02193.bernsteinScoreKernel_def`,
  `Papers.arxiv_1908_02193.bernsteinScoreKernel_pos_of_gt_inv`,
  `Papers.arxiv_1908_02193.bernsteinScoreKernel_neg_of_lt_inv`,
  `Papers.arxiv_1908_02193.integral_bernsteinScoreKernel_Ioc_zero_one`,
  `Papers.arxiv_1908_02193.integral_bernsteinScoreKernel_Ioc_inv_one`,
  `Papers.arxiv_1908_02193.integral_abs_bernsteinScoreKernel_Ioc_le`.
- Section 4.1 (`lines 204–239`), Step 2 Case 1 ($\alpha_1 \ge 1/n$) and Case 2 ($\alpha_1 < 1/n$):
  `Papers.arxiv_1908_02193.equicorrelatedIdealFirstTerm`,
  `Papers.arxiv_1908_02193.equicorrelatedIdealFirstTerm_def`,
  `Papers.arxiv_1908_02193.integrable_equicorrelatedIdealFirstTerm`,
  `Papers.arxiv_1908_02193.tendsto_equicorrelatedIdealFirstTerm_Iic_critical_on_Icc`,
  `Papers.arxiv_1908_02193.tendsto_equicorrelatedSecondTerm1_Iic_critical_on_Icc`,
  `Papers.arxiv_1908_02193.eventually_equicorrelatedIdealFirstTerm_Ioi_critical_neg_on_Icc`,
  `Papers.arxiv_1908_02193.tendsto_equicorrelatedIdealFirstTerm_Ioi_critical_on_Icc`.
- Section 3, Theorem 3.1 (`\label{theorem 1}`, `lines 75–79`) and Section 4 (`lines 143–243`):
  `Papers.arxiv_1908_02193.tendsto_equicorrelatedIdealFirstTerm_on_Icc`,
  `Papers.arxiv_1908_02193.tendsto_equicorrelatedIdealFirstTerm`,
  `Papers.arxiv_1908_02193.tendsto_equicorrelatedSecondTerm1_on_Icc`,
  `Papers.arxiv_1908_02193.tendsto_equicorrelatedSecondTerm1`,
  `Papers.arxiv_1908_02193.tendsto_deriv2_equicorrelatedAcceptanceProb_on_Icc`,
  `Papers.arxiv_1908_02193.tendsto_deriv2_equicorrelatedAcceptanceProb`,
  `Papers.arxiv_1908_02193.tendsto_deriv2_acceptanceProb_criticalValue_on_Icc`,
  `Papers.arxiv_1908_02193.tendsto_deriv2_acceptanceProb_criticalValue`,
  `Papers.arxiv_1908_02193.tendsto_acceptanceProb_criticalValue_and_concaveOn_limit`.

## Formalization notes

- **Finite-$n$ boundary behavior near $\rho = 1$ (`lines 77–79`)**: As proved in
  `Papers.arxiv_1908_02193.exists_deriv2_equicorrelatedAcceptanceProb_pos` and
  `Papers.arxiv_1908_02193.not_concaveOn_equicorrelatedAcceptanceProb_Icc`, for every fixed
  finite $n \ge 2$ and threshold $c$, $H_n''(\rho, c)$ takes strictly positive values as
  $\rho \to 1^-$ and $H_n(\cdot, c)$ is not concave on $[0, 1]$. Thus Theorem 3.1 holds in the
  asymptotic regime $n \to \infty$, where $H_n''(\rho, z_{\alpha_n}) \to 0 \le 0$ uniformly on
  compact subintervals $[a, b] \subset (0, 1)$ and pointwise on $(0, 1)$, and the limiting
  acceptance function $H_\infty(\rho) = \lim_{n \to \infty} H_n(\rho, z_{\alpha_n})$ is concave on
  $[0, 1]$.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology NNReal

namespace Papers.arxiv_1908_02193

/-! ### Bernstein score kernel $f_n(\alpha_1) = n(n\alpha_1 - 1)(1 - \alpha_1)^{n-2}$ -/

/-- The Bernstein score kernel $f_n(u) = n(n u - 1)(1 - u)^{n-2}$ appearing in Section 4.1
(`line 213`) of Das and Bhandari. -/
def bernsteinScoreKernel (n : ℕ) (u : ℝ) : ℝ :=
  (n : ℝ) * ((n : ℝ) * u - 1) * (1 - u) ^ (n - 2)

/-- Defining formula for `Papers.arxiv_1908_02193.bernsteinScoreKernel`. -/
theorem bernsteinScoreKernel_def (n : ℕ) (u : ℝ) :
    bernsteinScoreKernel n u = (n : ℝ) * ((n : ℝ) * u - 1) * (1 - u) ^ (n - 2) := by
  rfl

/-- For $n \ge 2$ and $u \in (1 / n, 1)$, `bernsteinScoreKernel n u` is strictly positive. -/
theorem bernsteinScoreKernel_pos_of_gt_inv {n : ℕ} (hn : 2 ≤ n) {u : ℝ}
    (hu_gt : 1 / (n : ℝ) < u) (hu_lt : u < 1) :
    0 < bernsteinScoreKernel n u := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnu : 1 < (n : ℝ) * u := by
    have h1 := (div_lt_iff₀ hn_pos).mp hu_gt
    linarith [show u * (n : ℝ) = (n : ℝ) * u by ring]
  have h1u : 0 < 1 - u := sub_pos.mpr hu_lt
  rw [bernsteinScoreKernel_def]
  positivity

/-- For $n \ge 2$ and $u \in (0, 1 / n)$, `bernsteinScoreKernel n u` is strictly negative. -/
theorem bernsteinScoreKernel_neg_of_lt_inv {n : ℕ} (hn : 2 ≤ n) {u : ℝ}
    (_hu_pos : 0 < u) (hu_lt : u < 1 / (n : ℝ)) :
    bernsteinScoreKernel n u < 0 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnu : (n : ℝ) * u < 1 := by
    have h1 := (lt_div_iff₀ hn_pos).mp hu_lt
    linarith [show u * (n : ℝ) = (n : ℝ) * u by ring]
  have h1u : 0 < 1 - u := by
    have hinv_le1 : 1 / (n : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ n))
      hn_pos.le
    linarith
  rw [bernsteinScoreKernel_def]
  have hpre : 0 < (n : ℝ) * (1 - u) ^ (n - 2) := by positivity
  nlinarith

private lemma hasDerivAt_bernsteinPrimitive {n : ℕ} (hn : 2 ≤ n) (u : ℝ) :
    HasDerivAt (fun x : ℝ ↦ -(n : ℝ) * x * (1 - x) ^ (n - 1)) (bernsteinScoreKernel n u) u := by
  have h1 : HasDerivAt (fun x : ℝ ↦ -(n : ℝ) * x) (-(n : ℝ)) u := by
    simpa using (hasDerivAt_id u).const_mul (-(n : ℝ))
  have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) u := by
    have hsub_fn : ((fun _ : ℝ ↦ (1 : ℝ)) - id) = fun x : ℝ ↦ 1 - x := funext fun _ ↦ rfl
    rw [← hsub_fn]
    simpa using (hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)
  have hpow : HasDerivAt (fun x : ℝ ↦ (1 - x) ^ (n - 1))
      (((n - 1 : ℕ) : ℝ) * (1 - u) ^ (n - 1 - 1) * (-1)) u :=
    hsub.pow (n - 1)
  have hmul := h1.mul hpow
  refine hmul.congr_deriv ?_
  have hsub1 : n - 1 - 1 = n - 2 := by omega
  have hpow_eq : (1 - u) ^ (n - 1) = (1 - u) ^ (n - 2) * (1 - u) := by
    have hidx : n - 1 = (n - 2) + 1 := by omega
    rw [hidx, pow_succ]
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [hsub1, hpow_eq, hcast, bernsteinScoreKernel_def]
  ring

private lemma continuous_bernsteinScoreKernel (n : ℕ) : Continuous (bernsteinScoreKernel n) := by
  rw [funext (bernsteinScoreKernel_def n)]
  fun_prop

/-- Exact zero-mean property $\int_0^1 f_n(u)\,\mathrm{d}u = 0$ for every $n \ge 2$. -/
theorem integral_bernsteinScoreKernel_Ioc_zero_one {n : ℕ} (hn : 2 ≤ n) :
    ∫ u in Set.Ioc (0 : ℝ) 1, bernsteinScoreKernel n u = 0 := by
  rw [← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u _ ↦ hasDerivAt_bernsteinPrimitive hn u)
      ((continuous_bernsteinScoreKernel n).intervalIntegrable 0 1)]
  have hpow : (0 : ℝ) ^ (n - 1) = 0 := zero_pow (by omega)
  simp [hpow]

/-- Exact positive-part integral $\int_{1/n}^1 f_n(u)\,\mathrm{d}u = (1 - 1/n)^{n-1}$ for
every $n \ge 2$. -/
theorem integral_bernsteinScoreKernel_Ioc_inv_one {n : ℕ} (hn : 2 ≤ n) :
    ∫ u in Set.Ioc (1 / (n : ℝ)) 1, bernsteinScoreKernel n u = (1 - 1 / (n : ℝ)) ^ (n - 1) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hinv_le1 : 1 / (n : ℝ) ≤ 1 := div_le_one_of_le₀
    (by exact_mod_cast (by omega : 1 ≤ n)) hn_pos.le
  rw [← intervalIntegral.integral_of_le hinv_le1,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u _ ↦ hasDerivAt_bernsteinPrimitive hn u)
      ((continuous_bernsteinScoreKernel n).intervalIntegrable (1 / (n : ℝ)) 1)]
  have hpow : (0 : ℝ) ^ (n - 1) = 0 := zero_pow (by omega)
  simp only [sub_self, hpow, mul_zero, zero_sub]
  have hmul : (n : ℝ) * (1 / (n : ℝ)) = 1 := mul_one_div_cancel hn_pos.ne'
  calc
    -(-(n : ℝ) * (1 / (n : ℝ)) * (1 - 1 / (n : ℝ)) ^ (n - 1)) =
        ((n : ℝ) * (1 / (n : ℝ))) * (1 - 1 / (n : ℝ)) ^ (n - 1) := by ring
    _ = (1 - 1 / (n : ℝ)) ^ (n - 1) := by rw [hmul, one_mul]

/-- Uniform $L^1$ bound $\int_0^1 |f_n(u)|\,\mathrm{d}u \le 2$ for every $n \ge 2$. -/
theorem integral_abs_bernsteinScoreKernel_Ioc_le {n : ℕ} (hn : 2 ≤ n) :
    ∫ u in Set.Ioc (0 : ℝ) 1, |bernsteinScoreKernel n u| ≤ 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hinv_pos : 0 < 1 / (n : ℝ) := one_div_pos.mpr hn_pos
  have hinv_le1 : 1 / (n : ℝ) ≤ 1 := div_le_one_of_le₀
    (by exact_mod_cast (by omega : 1 ≤ n)) hn_pos.le
  have hsplit : ∫ u in Set.Ioc (0 : ℝ) 1, |bernsteinScoreKernel n u| =
      (∫ u in Set.Ioc (0 : ℝ) (1 / (n : ℝ)), |bernsteinScoreKernel n u|) +
        (∫ u in Set.Ioc (1 / (n : ℝ)) 1, |bernsteinScoreKernel n u|) := by
    rw [← setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (((continuous_bernsteinScoreKernel n).abs.intervalIntegrable 0 (1 / (n : ℝ))).1)
      (((continuous_bernsteinScoreKernel n).abs.intervalIntegrable (1 / (n : ℝ)) 1).1),
      Set.Ioc_union_Ioc_eq_Ioc hinv_pos.le hinv_le1]
  have hleft_eq : ∫ u in Set.Ioc (0 : ℝ) (1 / (n : ℝ)), |bernsteinScoreKernel n u| =
      -∫ u in Set.Ioc (0 : ℝ) (1 / (n : ℝ)), bernsteinScoreKernel n u := by
    rw [← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
    rcases eq_or_lt_of_le hu.2 with rfl | hlt
    · simp [bernsteinScoreKernel_def, mul_inv_cancel₀ hn_pos.ne']
    · exact abs_of_neg (bernsteinScoreKernel_neg_of_lt_inv hn hu.1 hlt)
  have hright_eq : ∫ u in Set.Ioc (1 / (n : ℝ)) 1, |bernsteinScoreKernel n u| =
      ∫ u in Set.Ioc (1 / (n : ℝ)) 1, bernsteinScoreKernel n u := by
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
    rcases eq_or_lt_of_le hu.2 with rfl | hlt
    · have hnonneg : 0 ≤ bernsteinScoreKernel n 1 := by
        rw [bernsteinScoreKernel_def, sub_self]
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (by omega)
        exact mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (by linarith)) (pow_nonneg le_rfl _)
      exact abs_of_nonneg hnonneg
    · exact abs_of_pos (bernsteinScoreKernel_pos_of_gt_inv hn hu.1 hlt)
  have hzero_split : ∫ u in Set.Ioc (0 : ℝ) 1, bernsteinScoreKernel n u =
      (∫ u in Set.Ioc (0 : ℝ) (1 / (n : ℝ)), bernsteinScoreKernel n u) +
        (∫ u in Set.Ioc (1 / (n : ℝ)) 1, bernsteinScoreKernel n u) := by
    rw [← setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (((continuous_bernsteinScoreKernel n).intervalIntegrable 0 (1 / (n : ℝ))).1)
      (((continuous_bernsteinScoreKernel n).intervalIntegrable (1 / (n : ℝ)) 1).1),
      Set.Ioc_union_Ioc_eq_Ioc hinv_pos.le hinv_le1]
  have hpow_le1 : (1 - 1 / (n : ℝ)) ^ (n - 1) ≤ 1 :=
    pow_le_one₀ (by linarith) (by linarith)
  have htot0 := integral_bernsteinScoreKernel_Ioc_zero_one hn
  have hpos_val := integral_bernsteinScoreKernel_Ioc_inv_one hn
  linarith

/-! ### Idealized first derivative term and Section 4.1 Case 1 / Case 2 decomposition -/

/-- The idealized first second-derivative term obtained by replacing $a_n(d)$ with
$d(n\,Q(d) - 1)$ in `Papers.arxiv_1908_02193.equicorrelatedSecondTerm1` (`main.tex` line 206). -/
def equicorrelatedIdealFirstTerm (n : ℕ) (ρ c : ℝ) : ℝ :=
  ∫ z, (n : ℝ) * cdf (gaussianReal 0 1) (equicorrelatedThresholdShift ρ c z) ^ (n - 2) *
    gaussianPDFReal 0 1 (equicorrelatedThresholdShift ρ c z) *
    (equicorrelatedThresholdShift ρ c z *
      ((n : ℝ) * gaussianQ (equicorrelatedThresholdShift ρ c z) - 1) *
      equicorrelatedShiftDeriv ρ c z ^ 2) *
    gaussianPDFReal 0 1 z

/-- Defining formula for `Papers.arxiv_1908_02193.equicorrelatedIdealFirstTerm`. -/
theorem equicorrelatedIdealFirstTerm_def (n : ℕ) (ρ c : ℝ) :
    equicorrelatedIdealFirstTerm n ρ c =
      ∫ z, (n : ℝ) * cdf (gaussianReal 0 1) (equicorrelatedThresholdShift ρ c z) ^ (n - 2) *
        gaussianPDFReal 0 1 (equicorrelatedThresholdShift ρ c z) *
        (equicorrelatedThresholdShift ρ c z *
          ((n : ℝ) * gaussianQ (equicorrelatedThresholdShift ρ c z) - 1) *
          equicorrelatedShiftDeriv ρ c z ^ 2) *
        gaussianPDFReal 0 1 z := by
  rfl

private lemma integrable_poly_abs_mul_pdf' (k : ℕ) :
    Integrable (fun z : ℝ ↦ |z| ^ k * gaussianPDFReal 0 1 z) := by
  by_cases hk : k = 0
  · subst hk
    simpa using ((TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
      one_ne_zero).mp (integrable_const (1 : ℝ))).congr
      (ae_of_all _ fun z ↦ by dsimp only; rw [smul_eq_mul, mul_one])
  · have hmem := memLp_id_gaussianReal' (μ := (0 : ℝ)) (v := (1 : ℝ≥0)) (k : ℝ≥0)
      ENNReal.coe_ne_top
    have hint_g : Integrable (fun z : ℝ ↦ |z| ^ k) (gaussianReal 0 1) := by
      have h1 := hmem.norm.integrable_norm_rpow (by exact_mod_cast hk) ENNReal.coe_ne_top
      simpa [Real.norm_eq_abs, Real.rpow_natCast] using h1
    exact ((TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
      one_ne_zero).mp hint_g).congr (ae_of_all _ fun z ↦ by dsimp only; rw [smul_eq_mul, mul_comm])

private lemma continuous_cdf_std : Continuous (cdf (gaussianReal 0 1)) :=
  Differentiable.continuous fun x ↦
    (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero x).differentiableAt

private lemma continuous_pdf_std : Continuous (gaussianPDFReal 0 1) :=
  (TauCeti.Probability.contDiff_gaussianPDFReal (n := (1 : WithTop ℕ∞)) 0 1).continuous

private lemma continuous_Q_std : Continuous gaussianQ := by
  rw [funext gaussianQ_eq_one_sub_cdf]
  exact continuous_const.sub continuous_cdf_std

private lemma pdf_std_le_one (x : ℝ) : gaussianPDFReal 0 1 x ≤ 1 := by
  rw [TauCeti.Probability.gaussianPDFReal_zero_one]
  exact (mul_le_of_le_one_right (inv_nonneg.mpr (Real.sqrt_nonneg _))
    (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x]))).trans
    (inv_le_one_of_one_le₀ (Real.le_sqrt_of_sq_le (by linarith [Real.two_le_pi])))

private lemma integrable_idealFirstTerm_abs (n : ℕ) {ρ : ℝ} (hρ : ρ ∈ Set.Ioo 0 1) (c : ℝ) :
    Integrable (fun z : ℝ ↦
      (n : ℝ) * cdf (gaussianReal 0 1) (equicorrelatedThresholdShift ρ c z) ^ (n - 2) *
        gaussianPDFReal 0 1 (equicorrelatedThresholdShift ρ c z) *
        |equicorrelatedThresholdShift ρ c z *
          ((n : ℝ) * gaussianQ (equicorrelatedThresholdShift ρ c z) - 1) *
          equicorrelatedShiftDeriv ρ c z ^ 2| *
        gaussianPDFReal 0 1 z) := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ.2
  have hsρ : 0 < √ρ := Real.sqrt_pos.mpr hρ.1
  have hs1ρ : 0 < √(1 - ρ) := Real.sqrt_pos.mpr h1ρ
  have hcont_d : Continuous (equicorrelatedThresholdShift ρ c) := by
    rw [funext (equicorrelatedThresholdShift_def ρ c)]; fun_prop
  have hcont_G : Continuous (equicorrelatedShiftDeriv ρ c) := by
    rw [funext (equicorrelatedShiftDeriv_def ρ c)]; fun_prop
  have hmeas : AEStronglyMeasurable (fun z : ℝ ↦
      (n : ℝ) * cdf (gaussianReal 0 1) (equicorrelatedThresholdShift ρ c z) ^ (n - 2) *
        gaussianPDFReal 0 1 (equicorrelatedThresholdShift ρ c z) *
        |equicorrelatedThresholdShift ρ c z *
          ((n : ℝ) * gaussianQ (equicorrelatedThresholdShift ρ c z) - 1) *
          equicorrelatedShiftDeriv ρ c z ^ 2| *
        gaussianPDFReal 0 1 z) volume :=
    (((((continuous_cdf_std.comp hcont_d).pow (n - 2)).const_mul (n : ℝ)).mul
      (continuous_pdf_std.comp hcont_d)).mul
      ((hcont_d.mul
        ((continuous_const.mul (continuous_Q_std.comp hcont_d)).sub continuous_const)).mul
        (hcont_G.pow 2)).abs).mul continuous_pdf_std |>.aestronglyMeasurable
  have hpoly_int : Integrable (fun z : ℝ ↦ (1 + |z| ^ 3) * gaussianPDFReal 0 1 z) :=
    (Integrable.add (integrable_poly_abs_mul_pdf' 0) (integrable_poly_abs_mul_pdf' 3)).congr
      (ae_of_all _ fun z ↦ by simp only [Pi.add_apply, pow_zero, one_mul, add_mul])
  let A_d : ℝ := 1 + 1 / √(1 - ρ)
  let A_g : ℝ := (1 + 1 / √ρ) / (2 * ((1 - ρ) * √(1 - ρ)))
  let K_int : ℝ := 4 * (n : ℝ) * ((n : ℝ) + 1) * (A_d * A_g ^ 2 * (|c| + 1) ^ 3)
  refine (hpoly_int.const_mul K_int).mono' hmeas (ae_of_all _ fun z ↦ ?_)
  set d : ℝ := equicorrelatedThresholdShift ρ c z
  have hcdf0 := cdf_nonneg (gaussianReal 0 1) d
  have hφd0 := gaussianPDFReal_nonneg 0 1 d
  have hφz0 := gaussianPDFReal_nonneg 0 1 z
  rw [Real.norm_of_nonneg (by positivity)]
  have hcdf1 : cdf (gaussianReal 0 1) d ^ (n - 2) ≤ 1 := pow_le_one₀ hcdf0 (cdf_le_one _ _)
  have hφd1 : gaussianPDFReal 0 1 d ≤ 1 := pdf_std_le_one d
  have hd_le : |d| ≤ A_d * (|c| + 1) * (1 + |z|) := by
    have hsρ_le1 : √ρ ≤ 1 := Real.sqrt_le_one.mpr hρ.2.le
    have h1 : |c + √ρ * z| ≤ (|c| + 1) * (1 + |z|) := by
      have h2 := abs_add_le c (√ρ * z)
      rw [abs_mul, abs_of_nonneg hsρ.le] at h2
      nlinarith [mul_le_of_le_one_left (abs_nonneg z) hsρ_le1, abs_nonneg c, abs_nonneg z]
    rw [show d = (c + √ρ * z) / √(1 - ρ) from equicorrelatedThresholdShift_def ρ c z,
      abs_div, abs_of_pos hs1ρ]
    calc
      |c + √ρ * z| / √(1 - ρ) ≤ ((|c| + 1) * (1 + |z|)) / √(1 - ρ) :=
        div_le_div_of_nonneg_right h1 hs1ρ.le
      _ = (1 / √(1 - ρ)) * (|c| + 1) * (1 + |z|) := by ring
      _ ≤ A_d * (|c| + 1) * (1 + |z|) := by
        dsimp only [A_d]
        nlinarith [abs_nonneg c, abs_nonneg z]
  have hG_le : |equicorrelatedShiftDeriv ρ c z| ≤ A_g * (|c| + 1) * (1 + |z|) := by
    have h1 : |c + z / √ρ| ≤ (1 + 1 / √ρ) * (|c| + 1) * (1 + |z|) := by
      have h2 := abs_add_le c (z / √ρ)
      rw [abs_div, abs_of_pos hsρ] at h2
      have hc0 : 0 ≤ |c| := abs_nonneg c
      have hz0 : 0 ≤ |z| := abs_nonneg z
      have hir : 0 ≤ 1 / √ρ := one_div_nonneg.mpr hsρ.le
      have h1a : |c| ≤ (|c| + 1) * (1 + |z|) := by nlinarith
      have h1b : |z| ≤ (|c| + 1) * (1 + |z|) := by nlinarith
      calc
        |c + z / √ρ| ≤ |c| + |z| / √ρ := h2
        _ = |c| + (1 / √ρ) * |z| := by ring
        _ ≤ (|c| + 1) * (1 + |z|) + (1 / √ρ) * ((|c| + 1) * (1 + |z|)) := by
          linarith [mul_le_mul_of_nonneg_left h1b hir]
        _ = (1 + 1 / √ρ) * (|c| + 1) * (1 + |z|) := by ring
    rw [equicorrelatedShiftDeriv_def, abs_div,
      abs_of_pos (by positivity : 0 < 2 * ((1 - ρ) * √(1 - ρ)))]
    exact (div_le_div_of_nonneg_right h1 (by positivity)).trans_eq (by dsimp only [A_g]; ring)
  have hq_le : |(n : ℝ) * gaussianQ d - 1| ≤ (n : ℝ) + 1 := by
    have hq0 := gaussianQ_nonneg d
    have hq1 := (gaussianQ_lt_one d).le
    rw [abs_le]
    constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hz3 : (1 + |z|) ^ 3 ≤ 4 * (1 + |z| ^ 3) := by
    have hz0 : 0 ≤ |z| := abs_nonneg z
    nlinarith [sq_nonneg (|z| - 1), sq_nonneg |z|]
  have habs_w : |d * ((n : ℝ) * gaussianQ d - 1) * equicorrelatedShiftDeriv ρ c z ^ 2| ≤
      ((n : ℝ) + 1) * A_d * A_g ^ 2 * (|c| + 1) ^ 3 * (1 + |z|) ^ 3 := by
    rw [abs_mul, abs_mul, abs_sq]
    have hG_sq : equicorrelatedShiftDeriv ρ c z ^ 2 ≤ A_g ^ 2 * (|c| + 1) ^ 2 * (1 + |z|) ^ 2 := by
      rw [← sq_abs]
      exact (pow_le_pow_left₀ (abs_nonneg _) hG_le 2).trans_eq (by ring)
    calc
      |d| * |(n : ℝ) * gaussianQ d - 1| * equicorrelatedShiftDeriv ρ c z ^ 2 ≤
          (A_d * (|c| + 1) * (1 + |z|)) * ((n : ℝ) + 1) *
            (A_g ^ 2 * (|c| + 1) ^ 2 * (1 + |z|) ^ 2) := by gcongr
      _ = ((n : ℝ) + 1) * A_d * A_g ^ 2 * (|c| + 1) ^ 3 * (1 + |z|) ^ 3 := by ring
  calc
    (n : ℝ) * cdf (gaussianReal 0 1) d ^ (n - 2) * gaussianPDFReal 0 1 d *
        |d * ((n : ℝ) * gaussianQ d - 1) * equicorrelatedShiftDeriv ρ c z ^ 2| *
        gaussianPDFReal 0 1 z ≤
      (n : ℝ) * 1 * 1 * (((n : ℝ) + 1) * A_d * A_g ^ 2 * (|c| + 1) ^ 3 * (1 + |z|) ^ 3) *
        gaussianPDFReal 0 1 z := by gcongr
    _ ≤ (n : ℝ) * 1 * 1 *
        (((n : ℝ) + 1) * A_d * A_g ^ 2 * (|c| + 1) ^ 3 * (4 * (1 + |z| ^ 3))) *
        gaussianPDFReal 0 1 z := by gcongr
    _ = K_int * ((1 + |z| ^ 3) * gaussianPDFReal 0 1 z) := by dsimp only [K_int]; ring

/-- Integrability of the idealized first second-derivative integrand on $\mathbb{R}$ for every
$\rho \in (0, 1)$. -/
theorem integrable_equicorrelatedIdealFirstTerm (n : ℕ) {ρ : ℝ} (hρ : ρ ∈ Set.Ioo 0 1) (c : ℝ) :
    Integrable (fun z : ℝ ↦
      (n : ℝ) * cdf (gaussianReal 0 1) (equicorrelatedThresholdShift ρ c z) ^ (n - 2) *
        gaussianPDFReal 0 1 (equicorrelatedThresholdShift ρ c z) *
        (equicorrelatedThresholdShift ρ c z *
          ((n : ℝ) * gaussianQ (equicorrelatedThresholdShift ρ c z) - 1) *
          equicorrelatedShiftDeriv ρ c z ^ 2) *
        gaussianPDFReal 0 1 z) := by
  have hcont_d : Continuous (equicorrelatedThresholdShift ρ c) := by
    rw [funext (equicorrelatedThresholdShift_def ρ c)]; fun_prop
  have hcont_G : Continuous (equicorrelatedShiftDeriv ρ c) := by
    rw [funext (equicorrelatedShiftDeriv_def ρ c)]; fun_prop
  have hmeas : AEStronglyMeasurable (fun z : ℝ ↦
      (n : ℝ) * cdf (gaussianReal 0 1) (equicorrelatedThresholdShift ρ c z) ^ (n - 2) *
        gaussianPDFReal 0 1 (equicorrelatedThresholdShift ρ c z) *
        (equicorrelatedThresholdShift ρ c z *
          ((n : ℝ) * gaussianQ (equicorrelatedThresholdShift ρ c z) - 1) *
          equicorrelatedShiftDeriv ρ c z ^ 2) *
        gaussianPDFReal 0 1 z) volume :=
    (((((continuous_cdf_std.comp hcont_d).pow (n - 2)).const_mul (n : ℝ)).mul
      (continuous_pdf_std.comp hcont_d)).mul
      ((hcont_d.mul
        ((continuous_const.mul (continuous_Q_std.comp hcont_d)).sub continuous_const)).mul
        (hcont_G.pow 2))).mul continuous_pdf_std |>.aestronglyMeasurable
  refine (integrable_idealFirstTerm_abs n hρ c).mono' hmeas (ae_of_all _ fun z ↦ ?_)
  have hcdf0 := cdf_nonneg (gaussianReal 0 1) (equicorrelatedThresholdShift ρ c z)
  have hφd0 := gaussianPDFReal_nonneg 0 1 (equicorrelatedThresholdShift ρ c z)
  have hφz0 := gaussianPDFReal_nonneg 0 1 z
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul,
    abs_of_nonneg (Nat.cast_nonneg n), abs_of_nonneg (pow_nonneg hcdf0 _),
    abs_of_nonneg hφd0, abs_of_nonneg hφz0]

private theorem tendsto_equicorrelatedIdealFirstTerm_abs_on_Icc {a b : ℝ} {c : ℕ → ℝ} {α : ℝ}
    (ha : 0 < a) (hb : b < 1) (hα : α ∈ Set.Ioo 0 1)
    (hc : Tendsto (fun n : ℕ ↦ (n : ℝ) * gaussianQ (c n)) atTop (nhds α)) :
    TendstoUniformlyOn (fun (n : ℕ) (ρ : ℝ) ↦ ∫ z,
        (n : ℝ) * cdf (gaussianReal 0 1) (equicorrelatedThresholdShift ρ (c n) z) ^ (n - 2) *
          gaussianPDFReal 0 1 (equicorrelatedThresholdShift ρ (c n) z) *
          |equicorrelatedThresholdShift ρ (c n) z *
            ((n : ℝ) * gaussianQ (equicorrelatedThresholdShift ρ (c n) z) - 1) *
            equicorrelatedShiftDeriv ρ (c n) z ^ 2| *
          gaussianPDFReal 0 1 z) (fun _ ↦ 0) atTop (Set.Icc a b) := by
  obtain ⟨κ, hκ, N_pdf, hN_pdf⟩ := gaussianPDFReal_latent_div_critical_le ha hb hα hc
  obtain ⟨M₃, hM₃, hM₃_le⟩ := exists_rpow_mul_exp_neg_sq_le 3 hκ
  have h1b : 0 < 1 - b := sub_pos.mpr hb
  let C_G : ℝ := (1 + 2 / a) / (2 * ((1 - b) * √(1 - b)))
  have hCG_pos : 0 < C_G := by dsimp only [C_G]; positivity
  let C_Gt : ℝ := (1 + 1 / √a) / (2 * ((1 - b) * √(1 - b)))
  have hCGt_pos : 0 < C_Gt := by dsimp only [C_Gt]; positivity
  let C_d : ℝ := 1 + 1 / √(1 - b)
  have hCd_pos : 0 < C_d := by dsimp only [C_d]; positivity
  rcases eventually_atTop.mp
    ((tendsto_threshold_atTop hc).eventually (eventually_gt_atTop (1 : ℝ))) with ⟨N_c, hN_c⟩
  rcases eventually_atTop.mp
    ((tendsto_unitTailThreshold_atTop.eventually (eventually_gt_atTop (0 : ℝ))).and
      (eventually_unitTailThreshold_lt_threshold hα hc)) with ⟨N_d, hN_d⟩
  let N₀ : ℕ := max 1 (max N_pdf (max N_c N_d))
  have hN₀_pdf : ∀ n ≥ N₀, ∀ ρ ∈ Set.Icc a b, ∀ u ∈ Set.Ioo 0 (n : ℝ),
      gaussianPDFReal 0 1 ((√(1 - ρ) * scaledTailThreshold n u - c n) / √ρ) /
          gaussianPDFReal 0 1 (criticalLatentPoint ρ (c n) n) ≤
        √2 * max (u ^ (-(1 : ℝ) / 2)) 1 *
          Real.exp (-κ * (scaledTailThreshold n u - unitTailThreshold n) ^ 2) :=
    fun n hn ↦ hN_pdf n ((le_max_left _ _).trans ((le_max_right _ _).trans hn))
  refine tendstoUniformlyOn_secondMoment_integral_abs_zero ha hb hα hc
    (fun (n : ℕ) (ρ z : ℝ) ↦ equicorrelatedThresholdShift ρ (c n) z *
      ((n : ℝ) * gaussianQ (equicorrelatedThresholdShift ρ (c n) z) - 1) *
      equicorrelatedShiftDeriv ρ (c n) z ^ 2)
    (fun n ρ ↦ by
      have hcont_d : Continuous (equicorrelatedThresholdShift ρ (c n)) := by
        rw [funext (equicorrelatedThresholdShift_def ρ (c n))]; fun_prop
      have hcont_G : Continuous (equicorrelatedShiftDeriv ρ (c n)) := by
        rw [funext (equicorrelatedShiftDeriv_def ρ (c n))]; fun_prop
      exact (hcont_d.mul ((continuous_const.mul (continuous_Q_std.comp hcont_d)).sub
        continuous_const)).mul (hcont_G.pow 2))
    (by positivity : 0 < 8 * C_d * C_Gt ^ 2)
    (by positivity : 0 < 4 * C_G ^ 2 * (1 + M₃))
    1 3 3 3 N₀ hN₀_pdf
    (fun n _ ρ hρ ↦ integrable_idealFirstTerm_abs n
      ⟨ha.trans_le hρ.1, hρ.2.trans_lt hb⟩ (c n))
    (fun n hn ρ hρ z _ ↦ by
      have hn_ge1 : 1 ≤ n := (le_max_left _ _).trans hn
      have hcn1 : 1 < c n :=
        hN_c n ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hn)))
      have habs_cn : 1 ≤ |c n| := by rw [abs_of_pos (zero_lt_one.trans hcn1)]; exact hcn1.le
      have hρ_ioo : ρ ∈ Set.Ioo 0 1 := ⟨ha.trans_le hρ.1, hρ.2.trans_lt hb⟩
      have h1r : 1 - b ≤ 1 - ρ := sub_le_sub_left hρ.2 1
      have h1r_pos : 0 < 1 - ρ := h1b.trans_le h1r
      have hd_le : |equicorrelatedThresholdShift ρ (c n) z| ≤ C_d * |c n| * (1 + |z|) := by
        have hsρ_le1 : √ρ ≤ 1 := Real.sqrt_le_one.mpr hρ_ioo.2.le
        have h1 : |c n + √ρ * z| ≤ |c n| * (1 + |z|) := by
          have h2 := abs_add_le (c n) (√ρ * z)
          rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)] at h2
          nlinarith [mul_le_of_le_one_left (abs_nonneg z) hsρ_le1, abs_nonneg z]
        rw [equicorrelatedThresholdShift_def, abs_div, abs_of_pos (Real.sqrt_pos.mpr h1r_pos)]
        have hden : √(1 - b) ≤ √(1 - ρ) := Real.sqrt_le_sqrt h1r
        calc
          |c n + √ρ * z| / √(1 - ρ) ≤ (|c n| * (1 + |z|)) / √(1 - b) :=
            div_le_div₀ (by positivity) h1 (Real.sqrt_pos.mpr h1b) hden
          _ = (1 / √(1 - b)) * |c n| * (1 + |z|) := by ring
          _ ≤ C_d * |c n| * (1 + |z|) := by dsimp only [C_d]; nlinarith [abs_nonneg z]
      have hG_le : |equicorrelatedShiftDeriv ρ (c n) z| ≤ C_Gt * |c n| * (1 + |z|) := by
        have hsρ : 0 < √ρ := Real.sqrt_pos.mpr hρ_ioo.1
        have h1 : |c n + z / √ρ| ≤ (1 + 1 / √a) * |c n| * (1 + |z|) := by
          have h2 := abs_add_le (c n) (z / √ρ)
          rw [abs_div, abs_of_pos hsρ] at h2
          have hdiv : |z| / √ρ ≤ |z| / √a :=
            div_le_div_of_nonneg_left (abs_nonneg z) (Real.sqrt_pos.mpr ha)
              (Real.sqrt_le_sqrt hρ.1)
          have hza0 : 0 ≤ 1 / √a := one_div_nonneg.mpr (Real.sqrt_nonneg a)
          have hz0 : 0 ≤ |z| := abs_nonneg z
          have h1a : |c n| ≤ |c n| * (1 + |z|) := by nlinarith
          have h1b : |z| ≤ |c n| * (1 + |z|) := by nlinarith
          calc
            |c n + z / √ρ| ≤ |c n| + |z| / √ρ := h2
            _ ≤ |c n| + |z| / √a := add_le_add le_rfl hdiv
            _ = |c n| + (1 / √a) * |z| := by ring
            _ ≤ |c n| * (1 + |z|) + (1 / √a) * (|c n| * (1 + |z|)) := by
              linarith [mul_le_mul_of_nonneg_left h1b hza0]
            _ = (1 + 1 / √a) * |c n| * (1 + |z|) := by ring
        have hden : 2 * ((1 - b) * √(1 - b)) ≤ 2 * ((1 - ρ) * √(1 - ρ)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul h1r (Real.sqrt_le_sqrt h1r) (Real.sqrt_nonneg _) h1r_pos.le) zero_le_two
        rw [equicorrelatedShiftDeriv_def, abs_div,
          abs_of_pos (by positivity : 0 < 2 * ((1 - ρ) * √(1 - ρ)))]
        exact (div_le_div₀ (by positivity) h1 (by positivity) hden).trans_eq
          (by dsimp only [C_Gt]; ring)
      have hq_le : |(n : ℝ) * gaussianQ (equicorrelatedThresholdShift ρ (c n) z) - 1| ≤
          2 * (n : ℝ) := by
        have hq0 := gaussianQ_nonneg (equicorrelatedThresholdShift ρ (c n) z)
        have hq1 := (gaussianQ_lt_one (equicorrelatedThresholdShift ρ (c n) z)).le
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn_ge1
        rw [abs_le]
        constructor <;> nlinarith
      have hz3 : (1 + |z|) ^ 3 ≤ 4 * (1 + |z| ^ 3) := by
        have hz0 : 0 ≤ |z| := abs_nonneg z
        nlinarith [sq_nonneg (|z| - 1), sq_nonneg |z|]
      have hG_sq : equicorrelatedShiftDeriv ρ (c n) z ^ 2 ≤
          C_Gt ^ 2 * |c n| ^ 2 * (1 + |z|) ^ 2 := by
        rw [← sq_abs]
        exact (pow_le_pow_left₀ (abs_nonneg _) hG_le 2).trans_eq (by ring)
      rw [abs_mul, abs_mul, abs_sq, pow_one]
      calc
        |equicorrelatedThresholdShift ρ (c n) z| *
            |(n : ℝ) * gaussianQ (equicorrelatedThresholdShift ρ (c n) z) - 1| *
            equicorrelatedShiftDeriv ρ (c n) z ^ 2 ≤
          (C_d * |c n| * (1 + |z|)) * (2 * (n : ℝ)) * (C_Gt ^ 2 * |c n| ^ 2 * (1 + |z|) ^ 2) := by
            gcongr
        _ = 2 * C_d * C_Gt ^ 2 * (n : ℝ) * |c n| ^ 3 * (1 + |z|) ^ 3 := by ring
        _ ≤ 2 * C_d * C_Gt ^ 2 * (n : ℝ) * |c n| ^ 3 * (4 * (1 + |z| ^ 3)) := by gcongr
        _ = (8 * C_d * C_Gt ^ 2) * (n : ℝ) * |c n| ^ 3 * (1 + |z| ^ 3) := by ring)
    (fun n hn ρ hρ u hu ↦ by
      have hn_ge1 : 1 ≤ n := (le_max_left _ _).trans hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_ge1
      have hcn1 : 1 < c n :=
        hN_c n ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hn)))
      obtain ⟨hd₀_pos, hd₀_lt⟩ :=
        hN_d n ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hn)))
      have habs_cn : 1 ≤ |c n| := by rw [abs_of_pos (zero_lt_one.trans hcn1)]; exact hcn1.le
      have hρ_ioo : ρ ∈ Set.Ioo 0 1 := ⟨ha.trans_le hρ.1, hρ.2.trans_lt hb⟩
      set d_u : ℝ := scaledTailThreshold n u
      set x : ℝ := d_u - unitTailThreshold n
      have hd_eq : equicorrelatedThresholdShift ρ (c n) (latentQuantilePoint n ρ (c n) u) = d_u :=
        shift_latentQuantilePoint hρ_ioo (c n) u
      have huMax_lt : (n : ℝ) * gaussianQ 1 < (n : ℝ) :=
        mul_lt_of_lt_one_right hn_pos (gaussianQ_lt_one 1)
      have hqu : (n : ℝ) * gaussianQ d_u = u := by
        dsimp only [d_u]
        rw [gaussianQ_scaledTailThreshold hu.1 (hu.2.trans huMax_lt)]
        exact mul_div_cancel₀ u hn_pos.ne'
      have hd_abs_le : d_u ≤ |c n| + |x| := by
        have h1 : d_u = unitTailThreshold n + x := by dsimp only [x]; ring
        have h2 : x ≤ |x| := le_abs_self x
        rw [abs_of_pos (zero_lt_one.trans hcn1)]
        linarith [hd₀_lt]
      have hd_pos : 0 < d_u := by
        have hQ1_mem : gaussianQ 1 ∈ Set.Ioo 0 1 := ⟨gaussianQ_pos 1, gaussianQ_lt_one 1⟩
        have hu_mem : u / (n : ℝ) ∈ Set.Ioo 0 1 :=
          ⟨div_pos hu.1 hn_pos, (div_lt_one hn_pos).mpr (hu.2.trans huMax_lt)⟩
        have h1 : 1 < d_u := by
          rw [← gaussianCriticalValue_gaussianQ 1]
          dsimp only [d_u]
          rw [scaledTailThreshold_def]
          exact strictAntiOn_gaussianCriticalValue hu_mem hQ1_mem
            ((div_lt_iff₀ hn_pos).mpr (hu.2.trans_eq (mul_comm _ _)))
        linarith
      set z_u := latentQuantilePoint n ρ (c n) u
      have hz_abs : |z_u| ≤ (2 / √a) * (|c n| + |x|) := by
        have hs1ρ_le1 : √(1 - ρ) ≤ 1 := Real.sqrt_le_one.mpr (by linarith [hρ.1])
        have hnum : |√(1 - ρ) * d_u - c n| ≤ 2 * (|c n| + |x|) := by
          calc
            |√(1 - ρ) * d_u - c n| ≤ |√(1 - ρ) * d_u| + |c n| := abs_sub _ _
            _ = √(1 - ρ) * |d_u| + |c n| := by rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
            _ ≤ |d_u| + |c n| := add_le_add (mul_le_of_le_one_left (abs_nonneg d_u) hs1ρ_le1) le_rfl
            _ ≤ 2 * (|c n| + |x|) := by rw [abs_of_pos hd_pos]; linarith [abs_nonneg x]
        dsimp only [z_u]
        rw [latentQuantilePoint_def, abs_div, abs_of_pos (Real.sqrt_pos.mpr hρ_ioo.1)]
        exact (div_le_div₀ (by positivity) hnum (Real.sqrt_pos.mpr ha)
          (Real.sqrt_le_sqrt hρ.1)).trans_eq (by ring)
      have hG : |equicorrelatedShiftDeriv ρ (c n) z_u| ≤ C_G * (|c n| + |x|) := by
        have hsρ : 0 < √ρ := Real.sqrt_pos.mpr hρ_ioo.1
        have h1r : 1 - b ≤ 1 - ρ := sub_le_sub_left hρ.2 1
        have h1r_pos : 0 < 1 - ρ := h1b.trans_le h1r
        have hnum : |c n + z_u / √ρ| ≤ (1 + 2 / a) * (|c n| + |x|) := by
          calc
            |c n + z_u / √ρ| ≤ |c n| + |z_u / √ρ| := abs_add_le _ _
            _ = |c n| + |z_u| / √ρ := by rw [abs_div, abs_of_pos hsρ]
            _ ≤ |c n| + ((2 / √a) * (|c n| + |x|)) / √a :=
              add_le_add le_rfl (div_le_div₀ (by positivity) hz_abs (Real.sqrt_pos.mpr ha)
                (Real.sqrt_le_sqrt hρ.1))
            _ = |c n| + (2 / (√a * √a)) * (|c n| + |x|) := by ring
            _ = |c n| + (2 / a) * (|c n| + |x|) := by rw [Real.mul_self_sqrt ha.le]
            _ ≤ (1 + 2 / a) * (|c n| + |x|) := by nlinarith [abs_nonneg x]
        have hden : 2 * ((1 - b) * √(1 - b)) ≤ 2 * ((1 - ρ) * √(1 - ρ)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul h1r (Real.sqrt_le_sqrt h1r) (Real.sqrt_nonneg _) h1r_pos.le) zero_le_two
        rw [equicorrelatedShiftDeriv_def, abs_div,
          abs_of_pos (by positivity : 0 < 2 * ((1 - ρ) * √(1 - ρ)))]
        exact (div_le_div₀ (by positivity) hnum (by positivity) hden).trans_eq
          (by dsimp only [C_G]; ring)
      have hG_sq : equicorrelatedShiftDeriv ρ (c n) z_u ^ 2 ≤ C_G ^ 2 * (|c n| + |x|) ^ 2 := by
        rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) hG 2).trans_eq (by ring)
      have hexp3 : (|c n| + |x|) ^ 3 * Real.exp (-κ * x ^ 2) ≤ 4 * (1 + M₃) * |c n| ^ 3 := by
        have he1 : Real.exp (-κ * x ^ 2) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])
        have hm3 : |x| ^ 3 * Real.exp (-κ * x ^ 2) ≤ M₃ := by simpa using hM₃_le x
        have hcube : (|c n| + |x|) ^ 3 ≤ 4 * (|c n| ^ 3 + |x| ^ 3) := by
          have hc0 := abs_nonneg (c n); have hx0 := abs_nonneg x
          nlinarith [sq_nonneg (|c n| - |x|)]
        have hcn_cube : 1 ≤ |c n| ^ 3 := one_le_pow₀ habs_cn
        calc
          (|c n| + |x|) ^ 3 * Real.exp (-κ * x ^ 2) ≤
              4 * (|c n| ^ 3 + |x| ^ 3) * Real.exp (-κ * x ^ 2) :=
            mul_le_mul_of_nonneg_right hcube (Real.exp_nonneg _)
          _ = 4 * (|c n| ^ 3 * Real.exp (-κ * x ^ 2) + |x| ^ 3 * Real.exp (-κ * x ^ 2)) := by ring
          _ ≤ 4 * (|c n| ^ 3 + M₃) :=
            mul_le_mul_of_nonneg_left
              (add_le_add (mul_le_of_le_one_right (pow_nonneg (abs_nonneg (c n)) 3) he1) hm3)
              (by norm_num)
          _ ≤ 4 * (|c n| ^ 3 + M₃ * |c n| ^ 3) :=
            mul_le_mul_of_nonneg_left
              (add_le_add le_rfl (le_mul_of_one_le_right hM₃.le hcn_cube)) (by norm_num)
          _ = 4 * (1 + M₃) * |c n| ^ 3 := by ring
      have hu1_abs : |u - 1| ≤ 1 + u := by rw [abs_le]; constructor <;> linarith [hu.1]
      have hcxu0 : 0 ≤ (|c n| + |x|) * (1 + u) := by
        have hu0 : 0 ≤ u := hu.1.le
        positivity
      have hCGu0 : 0 ≤ C_G ^ 2 * (1 + u) := by
        have hu0 : 0 ≤ u := hu.1.le
        positivity
      rw [hd_eq, hqu, abs_mul, abs_mul, abs_of_pos hd_pos, abs_sq]
      calc
        d_u * |u - 1| * equicorrelatedShiftDeriv ρ (c n) z_u ^ 2 * Real.exp (-κ * x ^ 2) ≤
          (|c n| + |x|) * (1 + u) * (C_G ^ 2 * (|c n| + |x|) ^ 2) * Real.exp (-κ * x ^ 2) := by
            gcongr
        _ = C_G ^ 2 * (1 + u) * ((|c n| + |x|) ^ 3 * Real.exp (-κ * x ^ 2)) := by ring
        _ ≤ C_G ^ 2 * (1 + u) * (4 * (1 + M₃) * |c n| ^ 3) := by gcongr
        _ = 4 * C_G ^ 2 * (1 + M₃) * |c n| ^ 3 * (1 + u) := by ring)

private lemma secondMoment_abs_integrand_nonneg (n : ℕ) (ρ c : ℝ) (w : ℝ → ℝ) (z : ℝ) :
    0 ≤ (n : ℝ) * cdf (gaussianReal 0 1) (equicorrelatedThresholdShift ρ c z) ^ (n - 2) *
      gaussianPDFReal 0 1 (equicorrelatedThresholdShift ρ c z) *
      |w z| * gaussianPDFReal 0 1 z := by
  have hcdf0 := cdf_nonneg (gaussianReal 0 1) (equicorrelatedThresholdShift ρ c z)
  have hφd0 := gaussianPDFReal_nonneg 0 1 (equicorrelatedThresholdShift ρ c z)
  have hφz0 := gaussianPDFReal_nonneg 0 1 z
  positivity

private lemma norm_setIntegral_secondMoment_le {s : Set ℝ} (hs : MeasurableSet s)
    (n : ℕ) (ρ c : ℝ) (w : ℝ → ℝ)
    (hint : Integrable (fun z : ℝ ↦
      (n : ℝ) * cdf (gaussianReal 0 1) (equicorrelatedThresholdShift ρ c z) ^ (n - 2) *
        gaussianPDFReal 0 1 (equicorrelatedThresholdShift ρ c z) *
        |w z| * gaussianPDFReal 0 1 z)) :
    ‖∫ z in s, (n : ℝ) * cdf (gaussianReal 0 1) (equicorrelatedThresholdShift ρ c z) ^ (n - 2) *
        gaussianPDFReal 0 1 (equicorrelatedThresholdShift ρ c z) *
        w z * gaussianPDFReal 0 1 z‖ ≤
      ∫ z, (n : ℝ) * cdf (gaussianReal 0 1) (equicorrelatedThresholdShift ρ c z) ^ (n - 2) *
        gaussianPDFReal 0 1 (equicorrelatedThresholdShift ρ c z) *
        |w z| * gaussianPDFReal 0 1 z := by
  calc
    ‖∫ z in s, _‖ ≤ ∫ z in s,
        ‖(n : ℝ) * cdf (gaussianReal 0 1) (equicorrelatedThresholdShift ρ c z) ^ (n - 2) *
          gaussianPDFReal 0 1 (equicorrelatedThresholdShift ρ c z) *
          w z * gaussianPDFReal 0 1 z‖ := norm_integral_le_integral_norm _
    _ = ∫ z in s, (n : ℝ) * cdf (gaussianReal 0 1) (equicorrelatedThresholdShift ρ c z) ^ (n - 2) *
          gaussianPDFReal 0 1 (equicorrelatedThresholdShift ρ c z) *
          |w z| * gaussianPDFReal 0 1 z :=
        setIntegral_congr_fun hs fun z _ ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul,
            abs_of_nonneg (Nat.cast_nonneg n),
            abs_of_nonneg (pow_nonneg (cdf_nonneg (gaussianReal 0 1) _) _),
            abs_of_nonneg (gaussianPDFReal_nonneg 0 1 _),
            abs_of_nonneg (gaussianPDFReal_nonneg 0 1 z)]
    _ ≤ ∫ z, (n : ℝ) * cdf (gaussianReal 0 1) (equicorrelatedThresholdShift ρ c z) ^ (n - 2) *
          gaussianPDFReal 0 1 (equicorrelatedThresholdShift ρ c z) *
          |w z| * gaussianPDFReal 0 1 z :=
        setIntegral_le_integral hint (ae_of_all _ (secondMoment_abs_integrand_nonneg n ρ c w))

private lemma integrable_secondCoeffA_sub_approx_moment (n : ℕ) {ρ : ℝ} (hρ : ρ ∈ Set.Ioo 0 1)
    (c : ℝ) :
    Integrable (fun z : ℝ ↦
      (n : ℝ) * cdf (gaussianReal 0 1) (equicorrelatedThresholdShift ρ c z) ^ (n - 2) *
        gaussianPDFReal 0 1 (equicorrelatedThresholdShift ρ c z) *
        (equicorrelatedShiftDeriv ρ c z ^ 2 *
          abs (equicorrelatedSecondCoeffA n (equicorrelatedThresholdShift ρ c z) -
            equicorrelatedThresholdShift ρ c z *
              ((n : ℝ) * gaussianQ (equicorrelatedThresholdShift ρ c z) - 1))) *
        gaussianPDFReal 0 1 z) := by
  have hcont_d : Continuous (equicorrelatedThresholdShift ρ c) := by
    rw [funext (equicorrelatedThresholdShift_def ρ c)]; fun_prop
  have hcont_G : Continuous (equicorrelatedShiftDeriv ρ c) := by
    rw [funext (equicorrelatedShiftDeriv_def ρ c)]; fun_prop
  have hcont_A : Continuous (equicorrelatedSecondCoeffA n) := by
    rw [funext (equicorrelatedSecondCoeffA_def n)]
    exact (continuous_const.mul continuous_pdf_std).sub (continuous_id.mul continuous_cdf_std)
  have hmeas : AEStronglyMeasurable (fun z : ℝ ↦
      (n : ℝ) * cdf (gaussianReal 0 1) (equicorrelatedThresholdShift ρ c z) ^ (n - 2) *
        gaussianPDFReal 0 1 (equicorrelatedThresholdShift ρ c z) *
        (equicorrelatedShiftDeriv ρ c z ^ 2 *
          abs (equicorrelatedSecondCoeffA n (equicorrelatedThresholdShift ρ c z) -
            equicorrelatedThresholdShift ρ c z *
              ((n : ℝ) * gaussianQ (equicorrelatedThresholdShift ρ c z) - 1))) *
        gaussianPDFReal 0 1 z) volume :=
    (((((continuous_cdf_std.comp hcont_d).pow (n - 2)).const_mul (n : ℝ)).mul
      (continuous_pdf_std.comp hcont_d)).mul
      ((hcont_G.pow 2).mul
        (((hcont_A.comp hcont_d).sub
          (hcont_d.mul ((continuous_const.mul
            (continuous_Q_std.comp hcont_d)).sub continuous_const))).abs))).mul
      continuous_pdf_std |>.aestronglyMeasurable
  refine ((integrable_equicorrelatedSecondTerm1 n hρ c).norm.add
    (integrable_equicorrelatedIdealFirstTerm n hρ c).norm).mono' hmeas (ae_of_all _ fun z ↦ ?_)
  set d := equicorrelatedThresholdShift ρ c z
  have hcdf0 := cdf_nonneg (gaussianReal 0 1) d
  have hφd0 := gaussianPDFReal_nonneg 0 1 d
  have hφz0 := gaussianPDFReal_nonneg 0 1 z
  have hG0 := sq_nonneg (equicorrelatedShiftDeriv ρ c z)
  have hpref0 : 0 ≤ (n : ℝ) * cdf (gaussianReal 0 1) d ^ (n - 2) *
      gaussianPDFReal 0 1 d * equicorrelatedShiftDeriv ρ c z ^ 2 * gaussianPDFReal 0 1 z := by
    positivity
  rw [Real.norm_of_nonneg (by positivity)]
  dsimp only [Pi.add_apply]
  calc
    (n : ℝ) * cdf (gaussianReal 0 1) d ^ (n - 2) * gaussianPDFReal 0 1 d *
        (equicorrelatedShiftDeriv ρ c z ^ 2 *
          |equicorrelatedSecondCoeffA n d - d * ((n : ℝ) * gaussianQ d - 1)|) *
        gaussianPDFReal 0 1 z =
      ((n : ℝ) * cdf (gaussianReal 0 1) d ^ (n - 2) * gaussianPDFReal 0 1 d *
        equicorrelatedShiftDeriv ρ c z ^ 2 * gaussianPDFReal 0 1 z) *
        |equicorrelatedSecondCoeffA n d - d * ((n : ℝ) * gaussianQ d - 1)| := by ring
    _ ≤ ((n : ℝ) * cdf (gaussianReal 0 1) d ^ (n - 2) * gaussianPDFReal 0 1 d *
        equicorrelatedShiftDeriv ρ c z ^ 2 * gaussianPDFReal 0 1 z) *
        (|equicorrelatedSecondCoeffA n d| + |d * ((n : ℝ) * gaussianQ d - 1)|) :=
      mul_le_mul_of_nonneg_left (abs_sub _ _) hpref0
    _ = |(n : ℝ) * cdf (gaussianReal 0 1) d ^ (n - 2) * gaussianPDFReal 0 1 d *
          (equicorrelatedSecondCoeffA n d * equicorrelatedShiftDeriv ρ c z ^ 2) *
          gaussianPDFReal 0 1 z| +
        |(n : ℝ) * cdf (gaussianReal 0 1) d ^ (n - 2) * gaussianPDFReal 0 1 d *
          (d * ((n : ℝ) * gaussianQ d - 1) * equicorrelatedShiftDeriv ρ c z ^ 2) *
          gaussianPDFReal 0 1 z| := by
      have hterm1 : |(n : ℝ) * cdf (gaussianReal 0 1) d ^ (n - 2) * gaussianPDFReal 0 1 d *
          (equicorrelatedSecondCoeffA n d * equicorrelatedShiftDeriv ρ c z ^ 2) *
          gaussianPDFReal 0 1 z| =
          ((n : ℝ) * cdf (gaussianReal 0 1) d ^ (n - 2) * gaussianPDFReal 0 1 d *
            equicorrelatedShiftDeriv ρ c z ^ 2 * gaussianPDFReal 0 1 z) *
            |equicorrelatedSecondCoeffA n d| := by
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul,
          abs_of_nonneg (a := (n : ℝ)) (Nat.cast_nonneg n),
          abs_of_nonneg (a := cdf (gaussianReal 0 1) d ^ (n - 2)) (pow_nonneg hcdf0 _),
          abs_of_nonneg (a := gaussianPDFReal 0 1 d) hφd0,
          abs_of_nonneg (a := equicorrelatedShiftDeriv ρ c z ^ 2) hG0,
          abs_of_nonneg (a := gaussianPDFReal 0 1 z) hφz0]
        ring
      have hterm2 : |(n : ℝ) * cdf (gaussianReal 0 1) d ^ (n - 2) * gaussianPDFReal 0 1 d *
          (d * ((n : ℝ) * gaussianQ d - 1) * equicorrelatedShiftDeriv ρ c z ^ 2) *
          gaussianPDFReal 0 1 z| =
          ((n : ℝ) * cdf (gaussianReal 0 1) d ^ (n - 2) * gaussianPDFReal 0 1 d *
            equicorrelatedShiftDeriv ρ c z ^ 2 * gaussianPDFReal 0 1 z) *
            |d * ((n : ℝ) * gaussianQ d - 1)| := by
        calc
          |(n : ℝ) * cdf (gaussianReal 0 1) d ^ (n - 2) * gaussianPDFReal 0 1 d *
              (d * ((n : ℝ) * gaussianQ d - 1) * equicorrelatedShiftDeriv ρ c z ^ 2) *
              gaussianPDFReal 0 1 z| =
            |((n : ℝ) * cdf (gaussianReal 0 1) d ^ (n - 2) * gaussianPDFReal 0 1 d *
              equicorrelatedShiftDeriv ρ c z ^ 2 * gaussianPDFReal 0 1 z) *
              (d * ((n : ℝ) * gaussianQ d - 1))| := by ring_nf
          _ = ((n : ℝ) * cdf (gaussianReal 0 1) d ^ (n - 2) * gaussianPDFReal 0 1 d *
              equicorrelatedShiftDeriv ρ c z ^ 2 * gaussianPDFReal 0 1 z) *
              |d * ((n : ℝ) * gaussianQ d - 1)| := by
            rw [abs_mul, abs_of_nonneg hpref0]
      rw [hterm1, hterm2, ← mul_add]
    _ = _ := by rw [Real.norm_eq_abs, Real.norm_eq_abs]

/-- **Section 4.1, Case 1 ($\alpha_1 \ge 1/n$, idealized)**: for any $0 < a \le b < 1$ and
threshold sequence $c_n$ with $n\,Q(c_n) \to \alpha \in (0, 1)$, the idealized first-term integral
restricted to $\{z \le z_0\}$ (where $\alpha_1 = Q(d) \ge 1/n$) converges to $0$ uniformly for
$\rho \in [a, b]$. -/
theorem tendsto_equicorrelatedIdealFirstTerm_Iic_critical_on_Icc {a b : ℝ} {c : ℕ → ℝ} {α : ℝ}
    (ha : 0 < a) (hb : b < 1) (hα : α ∈ Set.Ioo 0 1)
    (hc : Tendsto (fun n : ℕ ↦ (n : ℝ) * gaussianQ (c n)) atTop (nhds α)) :
    TendstoUniformlyOn (fun (n : ℕ) (ρ : ℝ) ↦
        ∫ z in Set.Iic (criticalLatentPoint ρ (c n) n),
          (n : ℝ) * cdf (gaussianReal 0 1) (equicorrelatedThresholdShift ρ (c n) z) ^ (n - 2) *
            gaussianPDFReal 0 1 (equicorrelatedThresholdShift ρ (c n) z) *
            (equicorrelatedThresholdShift ρ (c n) z *
              ((n : ℝ) * gaussianQ (equicorrelatedThresholdShift ρ (c n) z) - 1) *
              equicorrelatedShiftDeriv ρ (c n) z ^ 2) *
            gaussianPDFReal 0 1 z) (fun _ ↦ 0) atTop (Set.Icc a b) := by
  have habs := tendsto_equicorrelatedIdealFirstTerm_abs_on_Icc ha hb hα hc
  rw [Metric.tendstoUniformlyOn_iff] at habs ⊢
  intro ε hε
  filter_upwards [habs ε hε] with n hlt ρ hρ
  have hρ_ioo : ρ ∈ Set.Ioo 0 1 := ⟨ha.trans_le hρ.1, hρ.2.trans_lt hb⟩
  have hnorm_le := norm_setIntegral_secondMoment_le
    (s := Set.Iic (criticalLatentPoint ρ (c n) n)) measurableSet_Iic n ρ (c n)
    (fun z ↦ equicorrelatedThresholdShift ρ (c n) z *
      ((n : ℝ) * gaussianQ (equicorrelatedThresholdShift ρ (c n) z) - 1) *
      equicorrelatedShiftDeriv ρ (c n) z ^ 2)
    (integrable_idealFirstTerm_abs n hρ_ioo (c n))
  have hlt_ρ := hlt ρ hρ
  rw [Real.dist_eq, zero_sub, abs_neg,
    abs_of_nonneg (integral_nonneg (secondMoment_abs_integrand_nonneg n ρ (c n) _))] at hlt_ρ
  rw [Real.dist_eq, zero_sub, abs_neg, ← Real.norm_eq_abs]
  exact hnorm_le.trans_lt hlt_ρ

/-- **Section 4.1, Case 1 ($\alpha_1 \ge 1/n$, actual first term)**: for any $0 < a \le b < 1$
and threshold sequence $c_n$ with $n\,Q(c_n) \to \alpha \in (0, 1)$, the first second-derivative
integral restricted to $\{z \le z_0\}$ converges to $0$ uniformly for $\rho \in [a, b]$. -/
theorem tendsto_equicorrelatedSecondTerm1_Iic_critical_on_Icc {a b : ℝ} {c : ℕ → ℝ} {α : ℝ}
    (ha : 0 < a) (hb : b < 1) (hα : α ∈ Set.Ioo 0 1)
    (hc : Tendsto (fun n : ℕ ↦ (n : ℝ) * gaussianQ (c n)) atTop (nhds α)) :
    TendstoUniformlyOn (fun (n : ℕ) (ρ : ℝ) ↦
        ∫ z in Set.Iic (criticalLatentPoint ρ (c n) n),
          (n : ℝ) * cdf (gaussianReal 0 1) (equicorrelatedThresholdShift ρ (c n) z) ^ (n - 2) *
            gaussianPDFReal 0 1 (equicorrelatedThresholdShift ρ (c n) z) *
            (equicorrelatedSecondCoeffA n (equicorrelatedThresholdShift ρ (c n) z) *
              equicorrelatedShiftDeriv ρ (c n) z ^ 2) *
            gaussianPDFReal 0 1 z) (fun _ ↦ 0) atTop (Set.Icc a b) := by
  have hideal := tendsto_equicorrelatedIdealFirstTerm_Iic_critical_on_Icc ha hb hα hc
  have herr := tendsto_equicorrelatedSecondCoeffA_approx_error_on_Icc ha hb hα hc
  rw [Metric.tendstoUniformlyOn_iff] at hideal herr ⊢
  intro ε hε
  filter_upwards [hideal (ε / 2) (half_pos hε), herr (ε / 2) (half_pos hε)] with
    n hid_lt herr_lt ρ hρ
  have hρ_ioo : ρ ∈ Set.Ioo 0 1 := ⟨ha.trans_le hρ.1, hρ.2.trans_lt hb⟩
  have h1 := (integrable_equicorrelatedSecondTerm1 n hρ_ioo (c n)).integrableOn
    (s := Set.Iic (criticalLatentPoint ρ (c n) n))
  have h2 := (integrable_equicorrelatedIdealFirstTerm n hρ_ioo (c n)).integrableOn
    (s := Set.Iic (criticalLatentPoint ρ (c n) n))
  have herr_int := integrable_secondCoeffA_sub_approx_moment n hρ_ioo (c n)
  have hdiff_norm : ‖(∫ z in Set.Iic (criticalLatentPoint ρ (c n) n),
      (n : ℝ) * cdf (gaussianReal 0 1) (equicorrelatedThresholdShift ρ (c n) z) ^ (n - 2) *
        gaussianPDFReal 0 1 (equicorrelatedThresholdShift ρ (c n) z) *
        (equicorrelatedSecondCoeffA n (equicorrelatedThresholdShift ρ (c n) z) *
          equicorrelatedShiftDeriv ρ (c n) z ^ 2) *
        gaussianPDFReal 0 1 z) -
      (∫ z in Set.Iic (criticalLatentPoint ρ (c n) n),
        (n : ℝ) * cdf (gaussianReal 0 1) (equicorrelatedThresholdShift ρ (c n) z) ^ (n - 2) *
          gaussianPDFReal 0 1 (equicorrelatedThresholdShift ρ (c n) z) *
          (equicorrelatedThresholdShift ρ (c n) z *
            ((n : ℝ) * gaussianQ (equicorrelatedThresholdShift ρ (c n) z) - 1) *
            equicorrelatedShiftDeriv ρ (c n) z ^ 2) *
          gaussianPDFReal 0 1 z)‖ ≤
      ∫ z, (n : ℝ) * cdf (gaussianReal 0 1) (equicorrelatedThresholdShift ρ (c n) z) ^ (n - 2) *
        gaussianPDFReal 0 1 (equicorrelatedThresholdShift ρ (c n) z) *
        (equicorrelatedShiftDeriv ρ (c n) z ^ 2 *
          abs (equicorrelatedSecondCoeffA n (equicorrelatedThresholdShift ρ (c n) z) -
            equicorrelatedThresholdShift ρ (c n) z *
              ((n : ℝ) * gaussianQ (equicorrelatedThresholdShift ρ (c n) z) - 1))) *
        gaussianPDFReal 0 1 z := by
    rw [← integral_sub h1 h2]
    refine (norm_integral_le_integral_norm _).trans ?_
    calc
      ∫ z in Set.Iic (criticalLatentPoint ρ (c n) n), ‖_‖ ≤
          ∫ z in Set.Iic (criticalLatentPoint ρ (c n) n),
            (n : ℝ) * cdf (gaussianReal 0 1) (equicorrelatedThresholdShift ρ (c n) z) ^ (n - 2) *
              gaussianPDFReal 0 1 (equicorrelatedThresholdShift ρ (c n) z) *
              (equicorrelatedShiftDeriv ρ (c n) z ^ 2 *
                abs (equicorrelatedSecondCoeffA n (equicorrelatedThresholdShift ρ (c n) z) -
                  equicorrelatedThresholdShift ρ (c n) z *
                    ((n : ℝ) * gaussianQ (equicorrelatedThresholdShift ρ (c n) z) - 1))) *
              gaussianPDFReal 0 1 z := by
          refine integral_mono_of_nonneg
            (ae_of_all _ fun _ ↦ norm_nonneg _) herr_int.integrableOn (ae_of_all _ fun z ↦ ?_)
          dsimp only
          set d := equicorrelatedThresholdShift ρ (c n) z
          have hcdf0 := cdf_nonneg (gaussianReal 0 1) d
          have hφd0 := gaussianPDFReal_nonneg 0 1 d
          have hφz0 := gaussianPDFReal_nonneg 0 1 z
          rw [Real.norm_eq_abs, ← sub_mul, ← mul_sub, ← sub_mul,
            mul_comm _ (equicorrelatedShiftDeriv ρ (c n) z ^ 2),
            abs_mul, abs_mul, abs_mul, abs_mul, abs_mul,
            abs_of_nonneg (Nat.cast_nonneg n), abs_of_nonneg (pow_nonneg hcdf0 _),
            abs_of_nonneg hφd0, abs_of_nonneg hφz0,
            abs_of_nonneg (sq_nonneg (equicorrelatedShiftDeriv ρ (c n) z))]
      _ ≤ ∫ z, _ := setIntegral_le_integral herr_int (ae_of_all _ fun z ↦ by
            have hcdf0 := cdf_nonneg (gaussianReal 0 1) (equicorrelatedThresholdShift ρ (c n) z)
            have hφd0 := gaussianPDFReal_nonneg 0 1 (equicorrelatedThresholdShift ρ (c n) z)
            have hφz0 := gaussianPDFReal_nonneg 0 1 z
            positivity)
  have herr_nn : (0 : ℝ) ≤ ∫ z : ℝ, (n : ℝ) *
      cdf (gaussianReal 0 1) (equicorrelatedThresholdShift ρ (c n) z) ^ (n - 2) *
      gaussianPDFReal 0 1 (equicorrelatedThresholdShift ρ (c n) z) *
      (equicorrelatedShiftDeriv ρ (c n) z ^ 2 *
        abs (equicorrelatedSecondCoeffA n (equicorrelatedThresholdShift ρ (c n) z) -
          equicorrelatedThresholdShift ρ (c n) z *
            ((n : ℝ) * gaussianQ (equicorrelatedThresholdShift ρ (c n) z) - 1))) *
      gaussianPDFReal 0 1 z := integral_nonneg fun z ↦ by
    have hcdf0 := cdf_nonneg (gaussianReal 0 1) (equicorrelatedThresholdShift ρ (c n) z)
    have hφd0 := gaussianPDFReal_nonneg 0 1 (equicorrelatedThresholdShift ρ (c n) z)
    have hφz0 := gaussianPDFReal_nonneg 0 1 z
    positivity
  have hid_ρ := hid_lt ρ hρ
  have herr_ρ := herr_lt ρ hρ
  rw [Real.dist_eq, zero_sub, abs_neg, ← Real.norm_eq_abs] at hid_ρ ⊢
  rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg herr_nn] at herr_ρ
  have htri := norm_add_le
    ((∫ z in Set.Iic (criticalLatentPoint ρ (c n) n),
        (n : ℝ) * cdf (gaussianReal 0 1) (equicorrelatedThresholdShift ρ (c n) z) ^ (n - 2) *
          gaussianPDFReal 0 1 (equicorrelatedThresholdShift ρ (c n) z) *
          (equicorrelatedSecondCoeffA n (equicorrelatedThresholdShift ρ (c n) z) *
            equicorrelatedShiftDeriv ρ (c n) z ^ 2) *
          gaussianPDFReal 0 1 z) -
      (∫ z in Set.Iic (criticalLatentPoint ρ (c n) n),
        (n : ℝ) * cdf (gaussianReal 0 1) (equicorrelatedThresholdShift ρ (c n) z) ^ (n - 2) *
          gaussianPDFReal 0 1 (equicorrelatedThresholdShift ρ (c n) z) *
          (equicorrelatedThresholdShift ρ (c n) z *
            ((n : ℝ) * gaussianQ (equicorrelatedThresholdShift ρ (c n) z) - 1) *
            equicorrelatedShiftDeriv ρ (c n) z ^ 2) *
          gaussianPDFReal 0 1 z))
    (∫ z in Set.Iic (criticalLatentPoint ρ (c n) n),
      (n : ℝ) * cdf (gaussianReal 0 1) (equicorrelatedThresholdShift ρ (c n) z) ^ (n - 2) *
        gaussianPDFReal 0 1 (equicorrelatedThresholdShift ρ (c n) z) *
        (equicorrelatedThresholdShift ρ (c n) z *
          ((n : ℝ) * gaussianQ (equicorrelatedThresholdShift ρ (c n) z) - 1) *
          equicorrelatedShiftDeriv ρ (c n) z ^ 2) *
        gaussianPDFReal 0 1 z)
  rw [sub_add_cancel] at htri
  linarith

/-- **Section 4.1, Case 2 ($\alpha_1 < 1/n$, strict negativity)**: for any $0 < a \le b < 1$ and
threshold sequence $c_n$ with $n\,Q(c_n) \to \alpha \in (0, 1)$, eventually for all
$\rho \in [a, b]$, the idealized first-term integral restricted to $\{z > z_0\}$ (where
$\alpha_1 = Q(d) < 1/n$) is strictly negative (and hence $\le 0$). -/
theorem eventually_equicorrelatedIdealFirstTerm_Ioi_critical_neg_on_Icc
    {a b : ℝ} {c : ℕ → ℝ} {α : ℝ}
    (ha : 0 < a) (hb : b < 1) (_hα : α ∈ Set.Ioo 0 1)
    (hc : Tendsto (fun n : ℕ ↦ (n : ℝ) * gaussianQ (c n)) atTop (nhds α)) :
    ∀ᶠ n in atTop, ∀ ρ ∈ Set.Icc a b,
      ∫ z in Set.Ioi (criticalLatentPoint ρ (c n) n),
        (n : ℝ) * cdf (gaussianReal 0 1) (equicorrelatedThresholdShift ρ (c n) z) ^ (n - 2) *
          gaussianPDFReal 0 1 (equicorrelatedThresholdShift ρ (c n) z) *
          (equicorrelatedThresholdShift ρ (c n) z *
            ((n : ℝ) * gaussianQ (equicorrelatedThresholdShift ρ (c n) z) - 1) *
            equicorrelatedShiftDeriv ρ (c n) z ^ 2) *
          gaussianPDFReal 0 1 z < 0 := by
  filter_upwards [eventually_ge_atTop 2,
    tendsto_unitTailThreshold_atTop.eventually (eventually_gt_atTop (1 : ℝ)),
    (tendsto_threshold_atTop hc).eventually (eventually_gt_atTop (0 : ℝ))] with
    n hn2 hd₀_gt1 hcn_pos ρ hρ
  have hρ_ioo : ρ ∈ Set.Ioo 0 1 := ⟨ha.trans_le hρ.1, hρ.2.trans_lt hb⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsρ_pos : 0 < √ρ := Real.sqrt_pos.mpr hρ_ioo.1
  have hs1ρ_pos : 0 < √(1 - ρ) := Real.sqrt_pos.mpr (sub_pos.mpr hρ_ioo.2)
  set z₀ : ℝ := criticalLatentPoint ρ (c n) n
  let g : ℝ → ℝ := fun z ↦
    -((n : ℝ) * cdf (gaussianReal 0 1) (equicorrelatedThresholdShift ρ (c n) z) ^ (n - 2) *
      gaussianPDFReal 0 1 (equicorrelatedThresholdShift ρ (c n) z) *
      (equicorrelatedThresholdShift ρ (c n) z *
        ((n : ℝ) * gaussianQ (equicorrelatedThresholdShift ρ (c n) z) - 1) *
        equicorrelatedShiftDeriv ρ (c n) z ^ 2) *
      gaussianPDFReal 0 1 z)
  have hg_int : IntegrableOn g (Set.Ioi z₀) :=
    (integrable_equicorrelatedIdealFirstTerm n hρ_ioo (c n)).neg.integrableOn
  have hg_nonneg : ∀ z ∈ Set.Ioi z₀, 0 ≤ g z := by
    intro z hz
    set d : ℝ := equicorrelatedThresholdShift ρ (c n) z
    have hd_gt : unitTailThreshold n < d := by
      rw [← shift_criticalLatentPoint (c := c n) (n := n) hρ_ioo]
      dsimp only [d]
      rw [equicorrelatedThresholdShift_def]
      exact div_lt_div_of_pos_right
        (add_lt_add_right (mul_lt_mul_of_pos_left hz.out hsρ_pos) (c n)) hs1ρ_pos
    have hQd_lt : gaussianQ d < gaussianQ (unitTailThreshold n) := strictAnti_gaussianQ hd_gt
    have hnQd_lt1 : (n : ℝ) * gaussianQ d < 1 := by
      have h1 : (n : ℝ) * gaussianQ (unitTailThreshold n) = 1 := by
        rw [gaussianQ_unitTailThreshold hn2]
        exact mul_one_div_cancel hn_pos.ne'
      nlinarith [mul_lt_mul_of_pos_left hQd_lt hn_pos]
    have hcdf0 := cdf_nonneg (gaussianReal 0 1) d
    have hφd0 := gaussianPDFReal_nonneg 0 1 d
    have hφz0 := gaussianPDFReal_nonneg 0 1 z
    have hd_pos : 0 < d := zero_lt_one.trans (hd₀_gt1.trans hd_gt)
    have hG2 : 0 ≤ equicorrelatedShiftDeriv ρ (c n) z ^ 2 := sq_nonneg _
    dsimp only [g]
    have hprod_nonpos : (n : ℝ) * cdf (gaussianReal 0 1) d ^ (n - 2) * gaussianPDFReal 0 1 d *
        (d * ((n : ℝ) * gaussianQ d - 1) * equicorrelatedShiftDeriv ρ (c n) z ^ 2) *
        gaussianPDFReal 0 1 z ≤ 0 := by
      have hA : 0 ≤ (n : ℝ) * cdf (gaussianReal 0 1) d ^ (n - 2) * gaussianPDFReal 0 1 d := by
        positivity
      have hB : d * ((n : ℝ) * gaussianQ d - 1) * equicorrelatedShiftDeriv ρ (c n) z ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hd_pos.le (by linarith)) hG2
      exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hA hB) hφz0
    linarith
  let z₁ : ℝ := max z₀ 0
  have hcont_g : Continuous g := by
    have hcont_d : Continuous (equicorrelatedThresholdShift ρ (c n)) := by
      rw [funext (equicorrelatedThresholdShift_def ρ (c n))]; fun_prop
    have hcont_G : Continuous (equicorrelatedShiftDeriv ρ (c n)) := by
      rw [funext (equicorrelatedShiftDeriv_def ρ (c n))]; fun_prop
    dsimp only [g]
    exact (((((continuous_cdf_std.comp hcont_d).pow (n - 2)).const_mul (n : ℝ)).mul
      (continuous_pdf_std.comp hcont_d)).mul
      ((hcont_d.mul
        ((continuous_const.mul (continuous_Q_std.comp hcont_d)).sub continuous_const)).mul
        (hcont_G.pow 2))).mul continuous_pdf_std |>.neg
  have hz₁1_mem : z₁ + 1 ∈ Set.Ioi z₀ := by
    rw [Set.mem_Ioi]
    have : z₀ ≤ z₁ := le_max_left z₀ 0
    linarith
  have hg_pos_at : 0 < g (z₁ + 1) := by
    set z := z₁ + 1
    set d : ℝ := equicorrelatedThresholdShift ρ (c n) z
    have hd_gt : unitTailThreshold n < d := by
      rw [← shift_criticalLatentPoint (c := c n) (n := n) hρ_ioo]
      dsimp only [d]
      rw [equicorrelatedThresholdShift_def]
      exact div_lt_div_of_pos_right
        (add_lt_add_right (mul_lt_mul_of_pos_left hz₁1_mem.out hsρ_pos) (c n)) hs1ρ_pos
    have hQd_lt : gaussianQ d < gaussianQ (unitTailThreshold n) := strictAnti_gaussianQ hd_gt
    have hnQd_lt1 : (n : ℝ) * gaussianQ d < 1 := by
      have h1 : (n : ℝ) * gaussianQ (unitTailThreshold n) = 1 := by
        rw [gaussianQ_unitTailThreshold hn2]
        exact mul_one_div_cancel hn_pos.ne'
      nlinarith [mul_lt_mul_of_pos_left hQd_lt hn_pos]
    have hd_pos : 0 < d := zero_lt_one.trans (hd₀_gt1.trans hd_gt)
    have hcdf_pos : 0 < cdf (gaussianReal 0 1) d := by
      have hq_lt1 : gaussianQ d < 1 := gaussianQ_lt_one d
      linarith [gaussianQ_eq_one_sub_cdf d]
    have hφd_pos : 0 < gaussianPDFReal 0 1 d := gaussianPDFReal_pos 0 1 d one_ne_zero
    have hφz_pos : 0 < gaussianPDFReal 0 1 z := gaussianPDFReal_pos 0 1 z one_ne_zero
    have hz_pos : 0 < z := by have : 0 ≤ z₁ := le_max_right z₀ 0; dsimp only [z]; linarith
    have hG_pos : 0 < equicorrelatedShiftDeriv ρ (c n) z := by
      rw [equicorrelatedShiftDeriv_def]
      exact div_pos (add_pos hcn_pos (div_pos hz_pos hsρ_pos))
        (mul_pos zero_lt_two (mul_pos (sub_pos.mpr hρ_ioo.2) hs1ρ_pos))
    have hG2_pos : 0 < equicorrelatedShiftDeriv ρ (c n) z ^ 2 := sq_pos_of_pos hG_pos
    dsimp only [g]
    have hprod_neg : (n : ℝ) * cdf (gaussianReal 0 1) d ^ (n - 2) * gaussianPDFReal 0 1 d *
        (d * ((n : ℝ) * gaussianQ d - 1) * equicorrelatedShiftDeriv ρ (c n) z ^ 2) *
        gaussianPDFReal 0 1 z < 0 := by
      have hA : 0 < (n : ℝ) * cdf (gaussianReal 0 1) d ^ (n - 2) * gaussianPDFReal 0 1 d := by
        positivity
      have hB : d * ((n : ℝ) * gaussianQ d - 1) * equicorrelatedShiftDeriv ρ (c n) z ^ 2 < 0 :=
        mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hd_pos (by linarith)) hG2_pos
      exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hA hB) hφz_pos
    linarith
  have hpos_int : 0 < ∫ z in Set.Ioi z₀, g z :=
    (setIntegral_pos_iff_support_of_nonneg_ae
      ((ae_restrict_mem measurableSet_Ioi).mono hg_nonneg) hg_int).mpr
      (by
        have hopen : IsOpen (Function.support g ∩ Set.Ioi z₀) :=
          hcont_g.isOpen_support.inter isOpen_Ioi
        refine hopen.measure_pos volume ⟨z₁ + 1, hg_pos_at.ne', hz₁1_mem⟩)
  have hneg_eq : ∫ z in Set.Ioi z₀, g z =
      -∫ z in Set.Ioi z₀,
        (n : ℝ) * cdf (gaussianReal 0 1) (equicorrelatedThresholdShift ρ (c n) z) ^ (n - 2) *
          gaussianPDFReal 0 1 (equicorrelatedThresholdShift ρ (c n) z) *
          (equicorrelatedThresholdShift ρ (c n) z *
            ((n : ℝ) * gaussianQ (equicorrelatedThresholdShift ρ (c n) z) - 1) *
            equicorrelatedShiftDeriv ρ (c n) z ^ 2) *
          gaussianPDFReal 0 1 z := integral_neg _
  linarith

/-- **Section 4.1, Case 2 ($\alpha_1 < 1/n$, vanishing)**: for any $0 < a \le b < 1$ and threshold
sequence $c_n$ with $n\,Q(c_n) \to \alpha \in (0, 1)$, the idealized first-term integral restricted
to $\{z > z_0\}$ also converges to $0$ uniformly for $\rho \in [a, b]$. -/
theorem tendsto_equicorrelatedIdealFirstTerm_Ioi_critical_on_Icc {a b : ℝ} {c : ℕ → ℝ} {α : ℝ}
    (ha : 0 < a) (hb : b < 1) (hα : α ∈ Set.Ioo 0 1)
    (hc : Tendsto (fun n : ℕ ↦ (n : ℝ) * gaussianQ (c n)) atTop (nhds α)) :
    TendstoUniformlyOn (fun (n : ℕ) (ρ : ℝ) ↦
        ∫ z in Set.Ioi (criticalLatentPoint ρ (c n) n),
          (n : ℝ) * cdf (gaussianReal 0 1) (equicorrelatedThresholdShift ρ (c n) z) ^ (n - 2) *
            gaussianPDFReal 0 1 (equicorrelatedThresholdShift ρ (c n) z) *
            (equicorrelatedThresholdShift ρ (c n) z *
              ((n : ℝ) * gaussianQ (equicorrelatedThresholdShift ρ (c n) z) - 1) *
              equicorrelatedShiftDeriv ρ (c n) z ^ 2) *
            gaussianPDFReal 0 1 z) (fun _ ↦ 0) atTop (Set.Icc a b) := by
  have habs := tendsto_equicorrelatedIdealFirstTerm_abs_on_Icc ha hb hα hc
  rw [Metric.tendstoUniformlyOn_iff] at habs ⊢
  intro ε hε
  filter_upwards [habs ε hε] with n hlt ρ hρ
  have hρ_ioo : ρ ∈ Set.Ioo 0 1 := ⟨ha.trans_le hρ.1, hρ.2.trans_lt hb⟩
  have hnorm_le := norm_setIntegral_secondMoment_le
    (s := Set.Ioi (criticalLatentPoint ρ (c n) n)) measurableSet_Ioi n ρ (c n)
    (fun z ↦ equicorrelatedThresholdShift ρ (c n) z *
      ((n : ℝ) * gaussianQ (equicorrelatedThresholdShift ρ (c n) z) - 1) *
      equicorrelatedShiftDeriv ρ (c n) z ^ 2)
    (integrable_idealFirstTerm_abs n hρ_ioo (c n))
  have hlt_ρ := hlt ρ hρ
  rw [Real.dist_eq, zero_sub, abs_neg,
    abs_of_nonneg (integral_nonneg (secondMoment_abs_integrand_nonneg n ρ (c n) _))] at hlt_ρ
  rw [Real.dist_eq, zero_sub, abs_neg, ← Real.norm_eq_abs]
  exact hnorm_le.trans_lt hlt_ρ

/-! ### Main Theorem 3.1: asymptotic vanishing of $H''(\rho)$ and concavity of $H(\rho)$ -/

/-- **Step 2 combined (idealized first term, uniform on compact subintervals)**: for any
$0 < a \le b < 1$ and threshold sequence $c_n$ with $n\,Q(c_n) \to \alpha \in (0, 1)$,
`equicorrelatedIdealFirstTerm n ρ (c n)` converges to $0$ uniformly for $\rho \in [a, b]$. -/
theorem tendsto_equicorrelatedIdealFirstTerm_on_Icc {a b : ℝ} {c : ℕ → ℝ} {α : ℝ}
    (ha : 0 < a) (hb : b < 1) (hα : α ∈ Set.Ioo 0 1)
    (hc : Tendsto (fun n : ℕ ↦ (n : ℝ) * gaussianQ (c n)) atTop (nhds α)) :
    TendstoUniformlyOn (fun (n : ℕ) (ρ : ℝ) ↦ equicorrelatedIdealFirstTerm n ρ (c n))
      (fun _ ↦ 0) atTop (Set.Icc a b) := by
  have h1 := tendsto_equicorrelatedIdealFirstTerm_Iic_critical_on_Icc ha hb hα hc
  have h2 := tendsto_equicorrelatedIdealFirstTerm_Ioi_critical_on_Icc ha hb hα hc
  have hsum := h1.add h2
  have hzero_eq : ((fun _ : ℝ ↦ (0 : ℝ)) + fun _ : ℝ ↦ (0 : ℝ)) = fun _ ↦ 0 :=
    funext fun _ ↦ add_zero 0
  rw [hzero_eq] at hsum
  refine hsum.congr ?_
  filter_upwards with n ρ hρ
  dsimp only [Pi.add_apply]
  have hρ_ioo : ρ ∈ Set.Ioo 0 1 := ⟨ha.trans_le hρ.1, hρ.2.trans_lt hb⟩
  have hint := integrable_equicorrelatedIdealFirstTerm n hρ_ioo (c n)
  rw [equicorrelatedIdealFirstTerm_def,
    ← setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hint.integrableOn hint.integrableOn,
    Set.Iic_union_Ioi, setIntegral_univ]

/-- **Step 2 combined (idealized first term, pointwise)**: for every $\rho \in (0, 1)$ and
threshold sequence $c_n$ with $n\,Q(c_n) \to \alpha \in (0, 1)$,
`equicorrelatedIdealFirstTerm n ρ (c n) → 0` as $n \to \infty$. -/
theorem tendsto_equicorrelatedIdealFirstTerm {c : ℕ → ℝ} {α ρ : ℝ}
    (hα : α ∈ Set.Ioo 0 1)
    (hc : Tendsto (fun n : ℕ ↦ (n : ℝ) * gaussianQ (c n)) atTop (nhds α))
    (hρ : ρ ∈ Set.Ioo 0 1) :
    Tendsto (fun n : ℕ ↦ equicorrelatedIdealFirstTerm n ρ (c n)) atTop (nhds 0) :=
  (tendsto_equicorrelatedIdealFirstTerm_on_Icc hρ.1 hρ.2 hα hc).tendsto_at ⟨le_rfl, le_rfl⟩

/-- **Step 2 combined (first derivative term, uniform on compact subintervals)**: for any
$0 < a \le b < 1$ and threshold sequence $c_n$ with $n\,Q(c_n) \to \alpha \in (0, 1)$,
`equicorrelatedSecondTerm1 n ρ (c n)` converges to $0$ uniformly for $\rho \in [a, b]$. -/
theorem tendsto_equicorrelatedSecondTerm1_on_Icc {a b : ℝ} {c : ℕ → ℝ} {α : ℝ}
    (ha : 0 < a) (hb : b < 1) (hα : α ∈ Set.Ioo 0 1)
    (hc : Tendsto (fun n : ℕ ↦ (n : ℝ) * gaussianQ (c n)) atTop (nhds α)) :
    TendstoUniformlyOn (fun (n : ℕ) (ρ : ℝ) ↦ equicorrelatedSecondTerm1 n ρ (c n))
      (fun _ ↦ 0) atTop (Set.Icc a b) := by
  have hideal := tendsto_equicorrelatedIdealFirstTerm_on_Icc ha hb hα hc
  have herr := tendsto_equicorrelatedSecondCoeffA_approx_error_on_Icc ha hb hα hc
  rw [Metric.tendstoUniformlyOn_iff] at hideal herr ⊢
  intro ε hε
  filter_upwards [hideal (ε / 2) (half_pos hε), herr (ε / 2) (half_pos hε)] with
    n hid_lt herr_lt ρ hρ
  have hρ_ioo : ρ ∈ Set.Ioo 0 1 := ⟨ha.trans_le hρ.1, hρ.2.trans_lt hb⟩
  have h1 := integrable_equicorrelatedSecondTerm1 n hρ_ioo (c n)
  have h2 := integrable_equicorrelatedIdealFirstTerm n hρ_ioo (c n)
  have herr_int := integrable_secondCoeffA_sub_approx_moment n hρ_ioo (c n)
  have hdiff_norm : ‖equicorrelatedSecondTerm1 n ρ (c n) -
      equicorrelatedIdealFirstTerm n ρ (c n)‖ ≤
      ∫ z, (n : ℝ) * cdf (gaussianReal 0 1) (equicorrelatedThresholdShift ρ (c n) z) ^ (n - 2) *
        gaussianPDFReal 0 1 (equicorrelatedThresholdShift ρ (c n) z) *
        (equicorrelatedShiftDeriv ρ (c n) z ^ 2 *
          abs (equicorrelatedSecondCoeffA n (equicorrelatedThresholdShift ρ (c n) z) -
            equicorrelatedThresholdShift ρ (c n) z *
              ((n : ℝ) * gaussianQ (equicorrelatedThresholdShift ρ (c n) z) - 1))) *
        gaussianPDFReal 0 1 z := by
    rw [equicorrelatedSecondTerm1_def, equicorrelatedIdealFirstTerm_def, ← integral_sub h1 h2]
    refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
      (ae_of_all _ fun _ ↦ norm_nonneg _) herr_int (ae_of_all _ fun z ↦ ?_))
    dsimp only
    set d := equicorrelatedThresholdShift ρ (c n) z
    have hcdf0 := cdf_nonneg (gaussianReal 0 1) d
    have hφd0 := gaussianPDFReal_nonneg 0 1 d
    have hφz0 := gaussianPDFReal_nonneg 0 1 z
    rw [Real.norm_eq_abs, ← sub_mul, ← mul_sub, ← sub_mul,
      mul_comm _ (equicorrelatedShiftDeriv ρ (c n) z ^ 2),
      abs_mul, abs_mul, abs_mul, abs_mul, abs_mul,
      abs_of_nonneg (Nat.cast_nonneg n), abs_of_nonneg (pow_nonneg hcdf0 _),
      abs_of_nonneg hφd0, abs_of_nonneg hφz0,
      abs_of_nonneg (sq_nonneg (equicorrelatedShiftDeriv ρ (c n) z))]
  have herr_nn : (0 : ℝ) ≤ ∫ z : ℝ, (n : ℝ) *
      cdf (gaussianReal 0 1) (equicorrelatedThresholdShift ρ (c n) z) ^ (n - 2) *
      gaussianPDFReal 0 1 (equicorrelatedThresholdShift ρ (c n) z) *
      (equicorrelatedShiftDeriv ρ (c n) z ^ 2 *
        abs (equicorrelatedSecondCoeffA n (equicorrelatedThresholdShift ρ (c n) z) -
          equicorrelatedThresholdShift ρ (c n) z *
            ((n : ℝ) * gaussianQ (equicorrelatedThresholdShift ρ (c n) z) - 1))) *
      gaussianPDFReal 0 1 z := integral_nonneg fun z ↦ by
    have hcdf0 := cdf_nonneg (gaussianReal 0 1) (equicorrelatedThresholdShift ρ (c n) z)
    have hφd0 := gaussianPDFReal_nonneg 0 1 (equicorrelatedThresholdShift ρ (c n) z)
    have hφz0 := gaussianPDFReal_nonneg 0 1 z
    positivity
  have hid_ρ := hid_lt ρ hρ
  have herr_ρ := herr_lt ρ hρ
  rw [Real.dist_eq, zero_sub, abs_neg, ← Real.norm_eq_abs] at hid_ρ ⊢
  rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg herr_nn] at herr_ρ
  have htri := norm_add_le
    (equicorrelatedSecondTerm1 n ρ (c n) - equicorrelatedIdealFirstTerm n ρ (c n))
    (equicorrelatedIdealFirstTerm n ρ (c n))
  rw [sub_add_cancel] at htri
  linarith

/-- **Step 2 combined (first derivative term, pointwise)**: for every $\rho \in (0, 1)$ and
threshold sequence $c_n$ with $n\,Q(c_n) \to \alpha \in (0, 1)$,
`equicorrelatedSecondTerm1 n ρ (c n) → 0` as $n \to \infty$. -/
theorem tendsto_equicorrelatedSecondTerm1 {c : ℕ → ℝ} {α ρ : ℝ}
    (hα : α ∈ Set.Ioo 0 1)
    (hc : Tendsto (fun n : ℕ ↦ (n : ℝ) * gaussianQ (c n)) atTop (nhds α))
    (hρ : ρ ∈ Set.Ioo 0 1) :
    Tendsto (fun n : ℕ ↦ equicorrelatedSecondTerm1 n ρ (c n)) atTop (nhds 0) :=
  (tendsto_equicorrelatedSecondTerm1_on_Icc hρ.1 hρ.2 hα hc).tendsto_at ⟨le_rfl, le_rfl⟩

/-- **Main Theorem 3.1 (asymptotic second-derivative vanishing on compact subintervals)**: for any
$0 < a \le b < 1$ and threshold sequence $c_n$ with $n\,Q(c_n) \to \alpha \in (0, 1)$, the second
derivative $H_n''(\rho, c_n)$ converges to $0$ (and hence $\limsup_{n \to \infty} H_n''(\rho, c_n)
\le 0$) uniformly for $\rho \in [a, b]$. -/
theorem tendsto_deriv2_equicorrelatedAcceptanceProb_on_Icc {a b : ℝ} {c : ℕ → ℝ} {α : ℝ}
    (ha : 0 < a) (hb : b < 1) (hα : α ∈ Set.Ioo 0 1)
    (hc : Tendsto (fun n : ℕ ↦ (n : ℝ) * gaussianQ (c n)) atTop (nhds α)) :
    TendstoUniformlyOn (fun (n : ℕ) (ρ : ℝ) ↦
        deriv^[2] (fun r ↦ equicorrelatedAcceptanceProb n r (c n)) ρ)
      (fun _ ↦ 0) atTop (Set.Icc a b) := by
  have h1 := tendsto_equicorrelatedSecondTerm1_on_Icc ha hb hα hc
  have h2 := tendsto_equicorrelatedSecondTerm2_on_Icc ha hb hα hc
  have h3 := tendsto_equicorrelatedSecondTerm3_on_Icc ha hb hα hc
  have hsum := (h1.add h2).add h3
  have hzero_eq : ((fun _ : ℝ ↦ (0 : ℝ)) + fun _ : ℝ ↦ (0 : ℝ)) = fun _ ↦ 0 :=
    funext fun _ ↦ add_zero 0
  rw [hzero_eq, hzero_eq] at hsum
  refine hsum.congr ?_
  filter_upwards [eventually_ge_atTop 2] with n hn ρ hρ
  exact (deriv2_equicorrelatedAcceptanceProb_eq_add_terms hn
    ⟨ha.trans_le hρ.1, hρ.2.trans_lt hb⟩ (c n)).symm

/-- **Main Theorem 3.1 (pointwise asymptotic second-derivative vanishing)**: for every
$\rho \in (0, 1)$ and threshold sequence $c_n$ with $n\,Q(c_n) \to \alpha \in (0, 1)$,
$\lim_{n \to \infty} H_n''(\rho, c_n) = 0 \le 0$. -/
theorem tendsto_deriv2_equicorrelatedAcceptanceProb {c : ℕ → ℝ} {α ρ : ℝ}
    (hα : α ∈ Set.Ioo 0 1)
    (hc : Tendsto (fun n : ℕ ↦ (n : ℝ) * gaussianQ (c n)) atTop (nhds α))
    (hρ : ρ ∈ Set.Ioo 0 1) :
    Tendsto (fun n : ℕ ↦ deriv^[2] (fun r ↦ equicorrelatedAcceptanceProb n r (c n)) ρ)
      atTop (nhds 0) :=
  (tendsto_deriv2_equicorrelatedAcceptanceProb_on_Icc hρ.1 hρ.2 hα hc).tendsto_at ⟨le_rfl, le_rfl⟩

/-- **Main Theorem 3.1 (`\label{theorem 1}`, uniform on compact subintervals in test-size form)**:
if each $H_{0i}$ is tested at size $\alpha_n$ with $\lim_{n \to \infty} n\,\alpha_n = \alpha \in
(0, 1)$ and critical value $z_{\alpha_n}$, then $\lim_{n \to \infty} H_n''(\rho, z_{\alpha_n}) =
0 \le 0$ uniformly for $\rho \in [a, b] \subset (0, 1)$. -/
theorem tendsto_deriv2_acceptanceProb_criticalValue_on_Icc
    {a b : ℝ} {αSeq : ℕ → ℝ} {α : ℝ}
    (ha : 0 < a) (hb : b < 1) (hα : α ∈ Set.Ioo 0 1)
    (hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) * αSeq n) atTop (nhds α)) :
    TendstoUniformlyOn (fun (n : ℕ) (ρ : ℝ) ↦
        deriv^[2] (fun r ↦ equicorrelatedAcceptanceProb n r (gaussianCriticalValue (αSeq n))) ρ)
      (fun _ ↦ 0) atTop (Set.Icc a b) :=
  tendsto_deriv2_equicorrelatedAcceptanceProb_on_Icc ha hb hα
    (tendsto_mul_gaussianQ_gaussianCriticalValue hα.1 hlim)

/-- **Main Theorem 3.1 (`\label{theorem 1}`, pointwise in test-size form)**: if each $H_{0i}$ is
tested at size $\alpha_n$ with $\lim_{n \to \infty} n\,\alpha_n = \alpha \in (0, 1)$ and critical
value $z_{\alpha_n}$, then $\lim_{n \to \infty} H_n''(\rho, z_{\alpha_n}) = 0 \le 0$ for every
$\rho \in (0, 1)$. -/
theorem tendsto_deriv2_acceptanceProb_criticalValue {αSeq : ℕ → ℝ} {α ρ : ℝ}
    (hα : α ∈ Set.Ioo 0 1)
    (hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) * αSeq n) atTop (nhds α))
    (hρ : ρ ∈ Set.Ioo 0 1) :
    Tendsto (fun n : ℕ ↦
        deriv^[2] (fun r ↦ equicorrelatedAcceptanceProb n r (gaussianCriticalValue (αSeq n))) ρ)
      atTop (nhds 0) :=
  (tendsto_deriv2_acceptanceProb_criticalValue_on_Icc hρ.1 hρ.2 hα hlim).tendsto_at
    ⟨le_rfl, le_rfl⟩

/-- **Main Theorem 3.1 (`\label{theorem 1}`, global asymptotic limit and concavity on $[0, 1]$)**:
when $n\,\alpha_n \to \alpha \in (0, 1)$, the simultaneous acceptance probabilities
$H_n(\rho, z_{\alpha_n})$ converge pointwise on $[0, 1]$ to $H_\infty(\rho)$
(`asymptoticAcceptanceProb α ρ`), which is concave on $[0, 1]$, while
$\mathrm{FWER}_n(\rho, z_{\alpha_n})$ converges pointwise on $[0, 1]$ to
$\mathrm{FWER}_\infty(\rho)$ (`asymptoticFWER α ρ`), which is convex on $[0, 1]$. -/
theorem tendsto_acceptanceProb_criticalValue_and_concaveOn_limit
    {αSeq : ℕ → ℝ} {α : ℝ} (hα : α ∈ Set.Ioo 0 1)
    (hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) * αSeq n) atTop (nhds α)) :
    (∀ ρ ∈ Set.Icc (0 : ℝ) 1,
      Tendsto (fun n : ℕ ↦ equicorrelatedAcceptanceProb n ρ (gaussianCriticalValue (αSeq n)))
        atTop (nhds (asymptoticAcceptanceProb α ρ))) ∧
    ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (asymptoticAcceptanceProb α) ∧
    (∀ ρ ∈ Set.Icc (0 : ℝ) 1,
      Tendsto (fun n : ℕ ↦ equicorrelatedFWER n ρ (gaussianCriticalValue (αSeq n)))
        atTop (nhds (asymptoticFWER α ρ))) ∧
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (asymptoticFWER α) := by
  have hc := tendsto_mul_gaussianQ_gaussianCriticalValue hα.1 hlim
  exact ⟨fun ρ hρ ↦ tendsto_equicorrelatedAcceptanceProb hc hρ,
    concaveOn_asymptoticAcceptanceProb_Icc hα.1.le,
    fun ρ hρ ↦ tendsto_equicorrelatedFWER hc hρ,
    convexOn_asymptoticFWER_Icc hα.1.le⟩

end Papers.arxiv_1908_02193

end
