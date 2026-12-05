module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zaid Laadjal, "Note on a Lyapunov-type
   inequality for a fractional boundary value problem with Caputo-Fabrizio derivative",
   arXiv:1907.06599, https://arxiv.org/abs/1907.06599. Original paper copyright (c) 2019 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.FractionalCalculus.CaputoFabrizioDirichlet
public import Papers.arxiv_1907_06599.GreenExtrema

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Lyapunov-Type Inequality for the Caputo–Fabrizio Dirichlet Boundary Value Problem

Formalizes Problem (1), its Green's integral equivalence Eq. (3), the two-regime Lyapunov-type
inequality of Theorem 4 (Eq. (24)) proved directly from Proposition 3's kernel bounds, the
refutation of Kirane and Torebek's Theorem 1 (Eq. (2)), and smooth nontrivial fractional
eigenfunction witnesses in both interval-length regimes for Zaid Laadjal's *Note on a Lyapunov-type
inequality for a fractional boundary value problem with Caputo-Fabrizio derivative*
(`arXiv:1907.06599`, Sections 1–2; staged TeX last revised `2020-01-21`).

## Main declarations

- `Papers.arxiv_1907_06599.IsProblem1Sol`, `Papers.arxiv_1907_06599.IsProblem1C1Sol`,
  `Papers.arxiv_1907_06599.IsProblem1Sol.eq_integral_eq`,
  `Papers.arxiv_1907_06599.IsProblem1C1Sol.eq_integral_eq`,
  `Papers.arxiv_1907_06599.isProblem1C1Sol_iff_integral_eq`,
  `Papers.arxiv_1907_06599.isProblem1Sol_of_integral_eq_of_contDiffOn`: Problem (1) and its
  equivalence with the Green's integral equation Eq. (3).
- `Papers.arxiv_1907_06599.lyapunovBound`, `Papers.arxiv_1907_06599.theorem_4_i`,
  `Papers.arxiv_1907_06599.theorem_4_ii`, `Papers.arxiv_1907_06599.theorem_4`,
  `Papers.arxiv_1907_06599.theorem_4_strict`, `Papers.arxiv_1907_06599.theorem_4_c1`,
  `Papers.arxiv_1907_06599.theorem_4_integral`,
  `Papers.arxiv_1907_06599.eq_zero_of_integral_abs_le`: two-regime Lyapunov-type inequalities
  and zero-uniqueness criterion.
- `Papers.arxiv_1907_06599.kiraneTorebekBound`,
  `Papers.arxiv_1907_06599.kiraneTorebekBound_denom_eq_zero_at_threshold`,
  `Papers.arxiv_1907_06599.exists_counterexample_to_kirane_torebek`: threshold singularity and
  smooth BVP counterexample refuting Kirane–Torebek's Theorem 1 (Eq. (2)).
- `Papers.arxiv_1907_06599.exists_nontrivial_problem1_regime1`,
  `Papers.arxiv_1907_06599.exists_nontrivial_problem1_regime2`: joint non-vacuity witnesses for
  Theorem 4 in both interval-length regimes.

## Source correspondence

* `main.tex`:
  - Problem (1), Eq. (1) (Section 1, lines 80–94): `IsProblem1Sol`, `IsProblem1C1Sol`.
  - Theorem 1, Eq. (2) (Section 1, lines 96–107): `kiraneTorebekBound`,
    `kiraneTorebekBound_denom_eq_zero_at_threshold`, `exists_counterexample_to_kirane_torebek`.
  - Integral equation, Eq. (3) (Section 2, lines 127–130):
    `IsProblem1Sol.eq_integral_eq`, `IsProblem1C1Sol.eq_integral_eq`,
    `isProblem1C1Sol_iff_integral_eq`, `isProblem1Sol_of_integral_eq_of_contDiffOn`.
  - Theorem 4, Eq. (24) (Section 2, lines 363–376):
    `lyapunovBound`, `theorem_4_i`, `theorem_4_i_strict`, `theorem_4_ii`, `theorem_4_ii_strict`,
    `theorem_4`, `theorem_4_strict`, `theorem_4_c1`, `theorem_4_c1_strict`,
    `theorem_4_integral`, `eq_zero_of_integral_abs_le`.
-/

public section

namespace Papers.arxiv_1907_06599

open MeasureTheory ODE Set
open scoped ContDiff Real Topology

section ProblemOneAndIntegralEquivalence

/-- Classical-order-$2$ solution predicate for the Caputo–Fabrizio Dirichlet boundary value
problem $({}^{CF}D_{a^+}^\alpha u)(t) + q(t) u(t) = 0$ on $(a, b)$ with $u(a) = u(b) = 0$. -/
abbrev IsProblem1Sol := ODE.IsCaputoFabrizioDirichletSol

/-- Integrated-by-parts $C^1$ solution predicate for the Caputo–Fabrizio Dirichlet boundary value
problem ($1 < \alpha < 2$). -/
abbrev IsProblem1C1Sol := ODE.IsCaputoFabrizioC1DirichletSol

/-- Equivalence between classical solutions of the Caputo–Fabrizio Dirichlet boundary value
problem and the Green's integral equation $u(t) = \int_a^b G(t, s) q(s) u(s)\,\mathrm{d}s$
($1 < \alpha \le 2$, $a < b$, continuous $q$). -/
theorem IsProblem1Sol.eq_integral_eq {α a b : ℝ} {q u : ℝ → ℝ}
    (hα₁ : 1 < α) (hα₂ : α ≤ 2) (hab : a < b) (hq : ContinuousOn q (Icc a b))
    (hsol : IsProblem1Sol α a b q u) :
    ∀ t ∈ Icc a b, u t = ∫ s in a..b, greenKernel α a b t s * (q s * u s) :=
  ODE.IsCaputoFabrizioDirichletSol.eq_green_integral hα₁ hα₂ hab hq hsol

/-- Green's integral equation for $C^1$ solutions of the Caputo–Fabrizio Dirichlet boundary value
problem ($1 < \alpha < 2$, $a < b$, continuous $q$). -/
theorem IsProblem1C1Sol.eq_integral_eq {α a b : ℝ} {q u : ℝ → ℝ}
    (hα₁ : 1 < α) (hα₂ : α < 2) (hab : a < b) (hq : ContinuousOn q (Icc a b))
    (hsol : IsProblem1C1Sol α a b q u) :
    ∀ t ∈ Icc a b, u t = ∫ s in a..b, greenKernel α a b t s * (q s * u s) :=
  ODE.IsCaputoFabrizioC1DirichletSol.eq_green_integral hα₁ hα₂ hab hq hsol

/-- Full equivalence between the $C^1$ formulation of the Caputo–Fabrizio Dirichlet boundary value
problem and the Green's integral equation ($1 < \alpha < 2$, $a < b$, continuous $q$). -/
theorem isProblem1C1Sol_iff_integral_eq {α a b : ℝ} {q u : ℝ → ℝ}
    (hα₁ : 1 < α) (hα₂ : α < 2) (hab : a < b) (hq : ContinuousOn q (Icc a b)) :
    IsProblem1C1Sol α a b q u ↔
      ContinuousOn u (Icc a b) ∧
        ∀ t ∈ Icc a b, u t = ∫ s in a..b, greenKernel α a b t s * (q s * u s) :=
  ODE.isCaputoFabrizioC1DirichletSol_iff_green_integral hα₁ hα₂ hab hq

/-- Converse equivalence: any $C^2([a, b])$ solution of the Green's integral equation is a
classical solution of the Caputo–Fabrizio Dirichlet boundary value problem ($1 < \alpha \le 2$,
$a < b$, continuous $q$). -/
theorem isProblem1Sol_of_integral_eq_of_contDiffOn {α a b : ℝ} {q u : ℝ → ℝ}
    (hα₁ : 1 < α) (hα₂ : α ≤ 2) (hab : a < b) (hq : ContinuousOn q (Icc a b))
    (hu : ContDiffOn ℝ 2 u (Icc a b))
    (hrep : ∀ t ∈ Icc a b, u t = ∫ s in a..b, greenKernel α a b t s * (q s * u s)) :
    IsProblem1Sol α a b q u :=
  ODE.isCaputoFabrizioDirichletSol_of_green_integral_of_contDiffOn hα₁ hα₂ hab hq hu hrep

end ProblemOneAndIntegralEquivalence

section LyapunovInequalityTheoremFour

/-- Sharp two-regime Lyapunov lower bound for the Caputo–Fabrizio Dirichlet boundary value problem:
$\frac{1}{2 - \alpha}$ if $b - a < \frac{2 - \alpha}{\alpha - 1}$, and
$\frac{4(\alpha - 1)(b - a)}{[(\alpha - 1)(b - a) + (2 - \alpha)]^2}$ if
$b - a \ge \frac{2 - \alpha}{\alpha - 1}$. -/
@[expose] noncomputable def lyapunovBound (α a b : ℝ) : ℝ :=
  if b - a < (2 - α) / (α - 1) then 1 / (2 - α)
  else 4 * (α - 1) * (b - a) / ((α - 1) * (b - a) + (2 - α)) ^ 2

private lemma lyapunovBound_def (α a b : ℝ) :
    lyapunovBound α a b =
      if b - a < (2 - α) / (α - 1) then 1 / (2 - α)
      else 4 * (α - 1) * (b - a) / ((α - 1) * (b - a) + (2 - α)) ^ 2 := rfl

private lemma lyapunovBound_of_lt {α a b : ℝ} (hlt : b - a < (2 - α) / (α - 1)) :
    lyapunovBound α a b = 1 / (2 - α) := by
  simp [lyapunovBound_def, hlt]

private lemma lyapunovBound_of_ge {α a b : ℝ} (hge : (2 - α) / (α - 1) ≤ b - a) :
    lyapunovBound α a b = 4 * (α - 1) * (b - a) / ((α - 1) * (b - a) + (2 - α)) ^ 2 := by
  simp [lyapunovBound_def, not_lt.mpr hge]

private lemma lyapunovBound_eq_inv_kernelSupNormIcc {α a b : ℝ}
    (hα₁ : 1 < α) (hα₂ : α ≤ 2) (hab : a < b) :
    lyapunovBound α a b = 1 / kernelSupNormIcc a b (greenKernel α a b) := by
  rcases lt_or_ge (b - a) ((2 - α) / (α - 1)) with hlt | hge
  · rw [lyapunovBound_of_lt hlt, proposition_3_i_supNorm hα₁ hα₂ hab hlt]
  · rw [lyapunovBound_of_ge hge, proposition_3_ii_supNorm hα₁ hα₂ hab hge, one_div_div]

private lemma lyapunovBound_pos {α a b : ℝ} (hα₁ : 1 < α) (hα₂ : α ≤ 2) (hab : a < b) :
    0 < lyapunovBound α a b := by
  have hα1 : 0 < α - 1 := sub_pos.mpr hα₁; have hba : 0 < b - a := sub_pos.mpr hab
  rcases lt_or_ge (b - a) ((2 - α) / (α - 1)) with hlt | hge
  · rw [lyapunovBound_of_lt hlt]
    exact div_pos one_pos (by linarith [mul_pos hba hα1, (lt_div_iff₀ hα1).mp hlt])
  · rw [lyapunovBound_of_ge hge]
    exact div_pos (by positivity)
      (sq_pos_of_pos (add_pos_of_pos_of_nonneg (mul_pos hα1 hba) (sub_nonneg.mpr hα₂)))

private lemma abs_green_branches_le_norm {α a b t₀ : ℝ}
    (hα₁ : 1 < α) (hα₂ : α ≤ 2) (hab : a < b) (ht₀ : t₀ ∈ Icc a b) :
    (∀ s ∈ Icc a t₀, |greenLower α a b t₀ s| ≤ kernelSupNormIcc a b (greenKernel α a b)) ∧
    (∀ s ∈ Icc t₀ b, |greenUpper α a b t₀ s| ≤ kernelSupNormIcc a b (greenKernel α a b)) := by
  rcases lt_or_ge (b - a) ((2 - α) / (α - 1)) with hlt | hge
  · rw [proposition_3_i_supNorm hα₁ hα₂ hab hlt]
    exact ⟨fun s hs ↦ (case1_max_abs_greenLower hα₁ hα₂ hab hlt).2
        ⟨(t₀, s), ⟨hs.1, hs.2, ht₀.2⟩, rfl⟩,
      fun s hs ↦ (case1_max_abs_greenUpper hα₁ hα₂ hab hlt).2
        ⟨(t₀, s), ⟨ht₀.1, hs.1, hs.2⟩, rfl⟩⟩
  · rw [proposition_3_ii_supNorm hα₁ hα₂ hab hge]
    exact ⟨fun s hs ↦ by
        have hmem := (case2_max_abs_greenLower hα₁ hα₂ hab hge).2
          ⟨(t₀, s), ⟨hs.1, hs.2, ht₀.2⟩, rfl⟩
        have hcomp : max (2 - α) (((α - 1) * (b - a) - 2 + α) ^ 2 / (4 * (α - 1) * (b - a))) ≤
            ((α - 1) * (b - a) + (2 - α)) ^ 2 / (4 * (α - 1) * (b - a)) := by
          refine max_le (two_sub_le_case2_bound hα₁ hab) ?_
          have hαb : 0 < (α - 1) * (b - a) := mul_pos (sub_pos.mpr hα₁) (sub_pos.mpr hab)
          have hprod : 0 ≤ ((α - 1) * (b - a)) * (2 - α) := mul_nonneg hαb.le (sub_nonneg.mpr hα₂)
          refine div_le_div_of_nonneg_right ?_ (by linarith)
          linarith [show ((α - 1) * (b - a) + (2 - α)) ^ 2 -
            ((α - 1) * (b - a) - 2 + α) ^ 2 = 4 * (((α - 1) * (b - a)) * (2 - α)) by ring]
        exact hmem.trans hcomp,
      fun s hs ↦ (case2_max_abs_greenUpper hα₁ hα₂ hab hge).2
        ⟨(t₀, s), ⟨ht₀.1, hs.1, hs.2⟩, rfl⟩⟩

private lemma abs_greenKernel_lt_norm {α a b t₀ s : ℝ}
    (hα₁ : 1 < α) (hα₂ : α ≤ 2) (ht₀ : t₀ ∈ Ioo a b) (hs : s ∈ Icc a b)
    (hne : s ≠ stationaryPt α a b) :
    |greenKernel α a b t₀ s| < kernelSupNormIcc a b (greenKernel α a b) := by
  have hab : a < b := ht₀.1.trans ht₀.2
  rcases lt_or_ge (b - a) ((2 - α) / (α - 1)) with hlt | hge
  · rw [proposition_3_i_supNorm hα₁ hα₂ hab hlt]
    exact abs_greenKernel_lt_of_lt hα₁ hlt ht₀ hs
  · rw [proposition_3_ii_supNorm hα₁ hα₂ hab hge]
    exact abs_greenKernel_lt_of_ge hα₁ hα₂ hge ht₀ hs hne

private lemma integral_abs_mul_le_and_lt {c d M : ℝ} {K q : ℝ → ℝ}
    (hcd : c ≤ d) (hK : Continuous K) (hq : ContinuousOn q (Icc c d))
    (hle : ∀ s ∈ Icc c d, |K s| ≤ M) :
    (∫ s in c..d, |K s| * |q s| ≤ M * ∫ s in c..d, |q s|) ∧
      (∀ s₀ ∈ Icc c d, c < d → |K s₀| < M → q s₀ ≠ 0 →
        ∫ s in c..d, |K s| * |q s| < M * ∫ s in c..d, |q s|) := by
  have hKq : IntervalIntegrable (fun s ↦ |K s| * |q s|) volume c d :=
    ((ContinuousOn.mul hK.abs.continuousOn hq.abs :
      ContinuousOn (fun s ↦ |K s| * |q s|) (Icc c d))).intervalIntegrable_of_Icc hcd
  have hsub : ∫ s in c..d, (M - |K s|) * |q s| =
      M * (∫ s in c..d, |q s|) - ∫ s in c..d, |K s| * |q s| := by
    rw [intervalIntegral.integral_congr fun _ _ ↦ sub_mul _ _ _,
      intervalIntegral.integral_sub
        ((hq.abs.intervalIntegrable_of_Icc (μ := volume) hcd).const_mul M) hKq,
      intervalIntegral.integral_const_mul]
  have hnn : ∀ s ∈ Icc c d, 0 ≤ (M - |K s|) * |q s| :=
    fun s hs ↦ mul_nonneg (sub_nonneg.mpr (hle s hs)) (abs_nonneg _)
  refine ⟨by linarith [hsub, intervalIntegral.integral_nonneg (μ := volume) hcd hnn],
    fun s₀ hs₀ hlt_cd hKlt hq0 ↦ ?_⟩
  have hpos : 0 < ∫ s in c..d, (M - |K s|) * |q s| := intervalIntegral.integral_pos hlt_cd
    ((continuousOn_const.sub hK.abs.continuousOn).mul hq.abs)
    (fun s hs ↦ hnn s (Ioc_subset_Icc_self hs))
    ⟨s₀, hs₀, mul_pos (sub_pos.mpr hKlt) (abs_pos.mpr hq0)⟩
  linarith [hsub, hpos]

private lemma abs_integral_mul_le_supNormIcc {a b c d : ℝ} {K q u : ℝ → ℝ}
    (hcd : c ≤ d) (hsub : Icc c d ⊆ Icc a b) (hK : Continuous K)
    (hq : ContinuousOn q (Icc c d)) (hu : ContinuousOn u (Icc a b)) :
    |∫ s in c..d, K s * (q s * u s)| ≤ supNormIcc a b u * ∫ s in c..d, |K s| * |q s| := by
  have hKq_int : IntervalIntegrable (fun s ↦ |K s| * |q s|) volume c d :=
    ((ContinuousOn.mul hK.abs.continuousOn hq.abs :
      ContinuousOn (fun s ↦ |K s| * |q s|) (Icc c d))).intervalIntegrable_of_Icc hcd
  have hKqu_int : IntervalIntegrable (fun s ↦ |K s * (q s * u s)|) volume c d :=
    ((ContinuousOn.mul hK.continuousOn (hq.mul (hu.mono hsub)) :
      ContinuousOn (fun s ↦ K s * (q s * u s)) (Icc c d)).abs).intervalIntegrable_of_Icc hcd
  refine ((intervalIntegral.abs_integral_le_integral_abs hcd).trans
    (intervalIntegral.integral_mono_on hcd hKqu_int (hKq_int.const_mul (supNormIcc a b u))
      fun s hs ↦ ?_)).trans_eq (intervalIntegral.integral_const_mul _ _)
  rw [abs_mul, abs_mul,
    show supNormIcc a b u * (|K s| * |q s|) = |K s| * (|q s| * supNormIcc a b u) by ring]
  gcongr; exact abs_le_supNormIcc hu (hsub hs)

private lemma lt_integral_abs_of_green_eq {α a b : ℝ} {q u : ℝ → ℝ}
    (hα₁ : 1 < α) (hα₂ : α ≤ 2) (hab : a < b) (hq : ContinuousOn q (Icc a b))
    (hu : ContinuousOn u (Icc a b)) (hua : u a = 0) (hub : u b = 0)
    (hu_ne : ∃ t ∈ Icc a b, u t ≠ 0)
    (hrep : ∀ t ∈ Icc a b, u t = ∫ s in a..b, greenKernel α a b t s * (q s * u s)) :
    lyapunovBound α a b < ∫ s in a..b, |q s| := by
  have hU_pos : 0 < supNormIcc a b u := supNormIcc_pos_of_exists_ne_zero hu hu_ne
  obtain ⟨t₀, ht₀, hut₀⟩ := exists_mem_Icc_abs_eq_supNormIcc hab.le hu
  have ht₀_Ioo : t₀ ∈ Ioo a b :=
    ⟨lt_of_le_of_ne ht₀.1 fun h ↦ by rw [← h, hua, abs_zero] at hut₀; linarith,
      lt_of_le_of_ne ht₀.2 fun h ↦ by rw [h, hub, abs_zero] at hut₀; linarith⟩
  let M : ℝ := kernelSupNormIcc a b (greenKernel α a b)
  let sStar : ℝ := stationaryPt α a b
  have hM_pos : 0 < M := one_div_pos.mp (lyapunovBound_eq_inv_kernelSupNormIcc
    hα₁ hα₂ hab ▸ lyapunovBound_pos hα₁ hα₂ hab)
  obtain ⟨s₀, hs₀, hs₀_t₀, hs₀_st, hqs₀⟩ : ∃ s₀ ∈ Ioo a b, s₀ ≠ t₀ ∧ s₀ ≠ sStar ∧ q s₀ ≠ 0 := by
    by_contra hnone; push Not at hnone
    have hae : ∀ᵐ s ∂(volume.restrict (Ioc a b)),
        greenKernel α a b t₀ s * (q s * u s) = 0 := by
      have hnull : volume.restrict (Ioc a b) ({b, t₀, sStar} : Set ℝ) = 0 :=
        le_antisymm ((Measure.restrict_apply_le _ _).trans
          ((Set.to_countable _).measure_zero volume).le) bot_le
      filter_upwards [ae_restrict_mem measurableSet_Ioc, compl_mem_ae_iff.mpr hnull] with s hs hnot
      simp [hnone s ⟨hs.1, lt_of_le_of_ne hs.2 fun h ↦ hnot (by simp [h])⟩
        (fun h ↦ hnot (by simp [h])) (fun h ↦ hnot (by simp [h]))]
    linarith [show supNormIcc a b u = 0 by rw [← hut₀, hrep t₀ ht₀,
      intervalIntegral.integral_of_le hab.le, integral_eq_zero_of_ae hae, abs_zero]]
  have hg1_c : Continuous (fun s ↦ greenLower α a b t₀ s) := by
    simp only [greenLower_def]; fun_prop
  have hg2_c : Continuous (fun s ↦ greenUpper α a b t₀ s) := by
    simp only [greenUpper_def]; fun_prop
  have hq_at : ContinuousOn q (Icc a t₀) := hq.mono (Icc_subset_Icc_right ht₀.2)
  have hq_tb : ContinuousOn q (Icc t₀ b) := hq.mono (Icc_subset_Icc_left ht₀.1)
  obtain ⟨hb1, hb2⟩ := abs_green_branches_le_norm hα₁ hα₂ hab ht₀
  obtain ⟨hi1_le, hi1_lt⟩ := integral_abs_mul_le_and_lt ht₀.1 hg1_c hq_at hb1
  obtain ⟨hi2_le, hi2_lt⟩ := integral_abs_mul_le_and_lt ht₀.2 hg2_c hq_tb hb2
  have hq_adj := congrArg (M * ·) (intervalIntegral.integral_add_adjacent_intervals
    (hq_at.abs.intervalIntegrable_of_Icc (μ := volume) ht₀.1)
    (hq_tb.abs.intervalIntegrable_of_Icc (μ := volume) ht₀.2))
  have hint_strict : (∫ s in a..t₀, |greenLower α a b t₀ s| * |q s|) +
      (∫ s in t₀..b, |greenUpper α a b t₀ s| * |q s|) < M * ∫ s in a..b, |q s| := by
    have hs₀_lt_M := abs_greenKernel_lt_norm hα₁ hα₂ ht₀_Ioo (Ioo_subset_Icc_self hs₀) hs₀_st
    rcases lt_or_gt_of_ne hs₀_t₀ with hslt | hsgt
    · linarith [hi1_lt s₀ ⟨hs₀.1.le, hslt.le⟩ ht₀_Ioo.1
        (greenKernel_of_lt ⟨hs₀.1.le, hslt, ht₀.2⟩ ▸ hs₀_lt_M) hqs₀]
    · linarith [hi2_lt s₀ ⟨hsgt.le, hs₀.2.le⟩ ht₀_Ioo.2
        (greenKernel_of_le ⟨ht₀.1, hsgt.le, hs₀.2.le⟩ ▸ hs₀_lt_M) hqs₀]
  have h1_lt : 1 < M * ∫ s in a..b, |q s| := by
    refine lt_of_mul_lt_mul_left ?_ hU_pos.le; rw [mul_one]
    have hsplit := (hrep t₀ ht₀).trans (integral_caputoFabrizioDirichletGreenKernel_mul_eq_add ht₀
      ((hq.mul hu).intervalIntegrable_of_Icc hab.le))
    have hle1 := abs_integral_mul_le_supNormIcc ht₀.1 (Icc_subset_Icc_right ht₀.2) hg1_c hq_at hu
    have hle2 := abs_integral_mul_le_supNormIcc ht₀.2 (Icc_subset_Icc_left ht₀.1) hg2_c hq_tb hu
    have htri : |u t₀| ≤ |∫ s in a..t₀, greenLower α a b t₀ s * (q s * u s)| +
        |∫ s in t₀..b, greenUpper α a b t₀ s * (q s * u s)| := by
      rw [hsplit]; exact abs_add_le _ _
    linarith [hut₀, htri, mul_lt_mul_of_pos_left hint_strict hU_pos]
  rw [lyapunovBound_eq_inv_kernelSupNormIcc hα₁ hα₂ hab, div_lt_iff₀ hM_pos]
  linarith

/-- Strict small-interval Lyapunov inequality: if $b - a < \frac{2 - \alpha}{\alpha - 1}$ and the
Caputo–Fabrizio Dirichlet boundary value problem has a nontrivial classical solution on $[a, b]$
($1 < \alpha \le 2$, $a < b$, continuous $q$), then
$\int_a^b |q(t)|\,\mathrm{d}t > \frac{1}{2 - \alpha}$. -/
theorem theorem_4_i_strict {α a b : ℝ} {q u : ℝ → ℝ}
    (hα₁ : 1 < α) (hα₂ : α ≤ 2) (hab : a < b) (hlt : b - a < (2 - α) / (α - 1))
    (hq : ContinuousOn q (Icc a b)) (hsol : IsProblem1Sol α a b q u)
    (hu_ne : ∃ t ∈ Icc a b, u t ≠ 0) :
    1 / (2 - α) < ∫ t in a..b, |q t| := by
  have hlt' := lt_integral_abs_of_green_eq hα₁ hα₂ hab hq hsol.1 hsol.2.2.2.2.1
    hsol.2.2.2.2.2.1 hu_ne (hsol.eq_integral_eq hα₁ hα₂ hab hq)
  rwa [lyapunovBound_of_lt hlt] at hlt'

/-- Non-strict small-interval Lyapunov inequality:
$\int_a^b |q(t)|\,\mathrm{d}t \ge \frac{1}{2 - \alpha}$ when
$b - a < \frac{2 - \alpha}{\alpha - 1}$. -/
theorem theorem_4_i {α a b : ℝ} {q u : ℝ → ℝ}
    (hα₁ : 1 < α) (hα₂ : α ≤ 2) (hab : a < b) (hlt : b - a < (2 - α) / (α - 1))
    (hq : ContinuousOn q (Icc a b)) (hsol : IsProblem1Sol α a b q u)
    (hu_ne : ∃ t ∈ Icc a b, u t ≠ 0) :
    1 / (2 - α) ≤ ∫ t in a..b, |q t| :=
  (theorem_4_i_strict hα₁ hα₂ hab hlt hq hsol hu_ne).le

/-- Strict large-interval Lyapunov inequality: if $b - a \ge \frac{2 - \alpha}{\alpha - 1}$ and
the Caputo–Fabrizio Dirichlet boundary value problem has a nontrivial classical solution on
$[a, b]$ ($1 < \alpha \le 2$, $a < b$, continuous $q$), then $\int_a^b |q(t)|\,\mathrm{d}t$
strictly exceeds $\frac{4(\alpha - 1)(b - a)}{[(\alpha - 1)(b - a) + (2 - \alpha)]^2}$. -/
theorem theorem_4_ii_strict {α a b : ℝ} {q u : ℝ → ℝ}
    (hα₁ : 1 < α) (hα₂ : α ≤ 2) (hab : a < b) (hge : (2 - α) / (α - 1) ≤ b - a)
    (hq : ContinuousOn q (Icc a b)) (hsol : IsProblem1Sol α a b q u)
    (hu_ne : ∃ t ∈ Icc a b, u t ≠ 0) :
    4 * (α - 1) * (b - a) / ((α - 1) * (b - a) + (2 - α)) ^ 2 < ∫ t in a..b, |q t| := by
  have hlt' := lt_integral_abs_of_green_eq hα₁ hα₂ hab hq hsol.1 hsol.2.2.2.2.1
    hsol.2.2.2.2.2.1 hu_ne (hsol.eq_integral_eq hα₁ hα₂ hab hq)
  rwa [lyapunovBound_of_ge hge] at hlt'

/-- Non-strict large-interval Lyapunov inequality: $\int_a^b |q(t)|\,\mathrm{d}t$ is at least
$\frac{4(\alpha - 1)(b - a)}{[(\alpha - 1)(b - a) + (2 - \alpha)]^2}$ when
$b - a \ge \frac{2 - \alpha}{\alpha - 1}$. -/
theorem theorem_4_ii {α a b : ℝ} {q u : ℝ → ℝ}
    (hα₁ : 1 < α) (hα₂ : α ≤ 2) (hab : a < b) (hge : (2 - α) / (α - 1) ≤ b - a)
    (hq : ContinuousOn q (Icc a b)) (hsol : IsProblem1Sol α a b q u)
    (hu_ne : ∃ t ∈ Icc a b, u t ≠ 0) :
    4 * (α - 1) * (b - a) / ((α - 1) * (b - a) + (2 - α)) ^ 2 ≤ ∫ t in a..b, |q t| :=
  (theorem_4_ii_strict hα₁ hα₂ hab hge hq hsol hu_ne).le

/-- **Strict two-regime Lyapunov-type inequality**: if the Caputo–Fabrizio Dirichlet boundary value
problem ($a < b$, $1 < \alpha \le 2$, continuous $q$; generalizing $0 \le a$) has a nontrivial
classical solution, then $\int_a^b |q(t)|\,\mathrm{d}t$ strictly exceeds the two-regime lower
bound. -/
theorem theorem_4_strict {α a b : ℝ} {q u : ℝ → ℝ}
    (hα₁ : 1 < α) (hα₂ : α ≤ 2) (hab : a < b)
    (hq : ContinuousOn q (Icc a b)) (hsol : IsProblem1Sol α a b q u)
    (hu_ne : ∃ t ∈ Icc a b, u t ≠ 0) :
    (b - a < (2 - α) / (α - 1) → 1 / (2 - α) < ∫ t in a..b, |q t|) ∧
    ((2 - α) / (α - 1) ≤ b - a →
      4 * (α - 1) * (b - a) / ((α - 1) * (b - a) + (2 - α)) ^ 2 < ∫ t in a..b, |q t|) :=
  ⟨fun hlt ↦ theorem_4_i_strict hα₁ hα₂ hab hlt hq hsol hu_ne,
   fun hge ↦ theorem_4_ii_strict hα₁ hα₂ hab hge hq hsol hu_ne⟩

/-- **Two-regime Lyapunov-type inequality**: if the Caputo–Fabrizio Dirichlet boundary value
problem ($a < b$, $1 < \alpha \le 2$, continuous $q$; generalizing $0 \le a$) has a nontrivial
classical solution, then $\int_a^b |q(t)|\,\mathrm{d}t \ge \frac{1}{2 - \alpha}$ for
$b - a < \frac{2 - \alpha}{\alpha - 1}$ and $\int_a^b |q(t)|\,\mathrm{d}t$ is at least
$\frac{4(\alpha - 1)(b - a)}{[(\alpha - 1)(b - a) + (2 - \alpha)]^2}$ for
$b - a \ge \frac{2 - \alpha}{\alpha - 1}$. -/
theorem theorem_4 {α a b : ℝ} {q u : ℝ → ℝ}
    (hα₁ : 1 < α) (hα₂ : α ≤ 2) (hab : a < b)
    (hq : ContinuousOn q (Icc a b)) (hsol : IsProblem1Sol α a b q u)
    (hu_ne : ∃ t ∈ Icc a b, u t ≠ 0) :
    (b - a < (2 - α) / (α - 1) → 1 / (2 - α) ≤ ∫ t in a..b, |q t|) ∧
    ((2 - α) / (α - 1) ≤ b - a →
      4 * (α - 1) * (b - a) / ((α - 1) * (b - a) + (2 - α)) ^ 2 ≤ ∫ t in a..b, |q t|) :=
  ⟨fun hlt ↦ (theorem_4_strict hα₁ hα₂ hab hq hsol hu_ne).1 hlt |>.le,
   fun hge ↦ (theorem_4_strict hα₁ hα₂ hab hq hsol hu_ne).2 hge |>.le⟩

/-- **Strict $C^1$ two-regime Lyapunov-type inequality** ($1 < \alpha < 2$). -/
theorem theorem_4_c1_strict {α a b : ℝ} {q u : ℝ → ℝ}
    (hα₁ : 1 < α) (hα₂ : α < 2) (hab : a < b)
    (hq : ContinuousOn q (Icc a b)) (hsol : IsProblem1C1Sol α a b q u)
    (hu_ne : ∃ t ∈ Icc a b, u t ≠ 0) :
    (b - a < (2 - α) / (α - 1) → 1 / (2 - α) < ∫ t in a..b, |q t|) ∧
    ((2 - α) / (α - 1) ≤ b - a →
      4 * (α - 1) * (b - a) / ((α - 1) * (b - a) + (2 - α)) ^ 2 < ∫ t in a..b, |q t|) := by
  have hlt' := lt_integral_abs_of_green_eq hα₁ hα₂.le hab hq hsol.1.continuousOn hsol.2.1
    hsol.2.2.1 hu_ne (hsol.eq_integral_eq hα₁ hα₂ hab hq)
  refine ⟨fun hlt ↦ ?_, fun hge ↦ ?_⟩
  · rwa [lyapunovBound_of_lt hlt] at hlt'
  · rwa [lyapunovBound_of_ge hge] at hlt'

/-- **$C^1$ two-regime Lyapunov-type inequality** ($1 < \alpha < 2$). -/
theorem theorem_4_c1 {α a b : ℝ} {q u : ℝ → ℝ}
    (hα₁ : 1 < α) (hα₂ : α < 2) (hab : a < b)
    (hq : ContinuousOn q (Icc a b)) (hsol : IsProblem1C1Sol α a b q u)
    (hu_ne : ∃ t ∈ Icc a b, u t ≠ 0) :
    (b - a < (2 - α) / (α - 1) → 1 / (2 - α) ≤ ∫ t in a..b, |q t|) ∧
    ((2 - α) / (α - 1) ≤ b - a →
      4 * (α - 1) * (b - a) / ((α - 1) * (b - a) + (2 - α)) ^ 2 ≤ ∫ t in a..b, |q t|) :=
  ⟨fun hlt ↦ (theorem_4_c1_strict hα₁ hα₂ hab hq hsol hu_ne).1 hlt |>.le,
   fun hge ↦ (theorem_4_c1_strict hα₁ hα₂ hab hq hsol hu_ne).2 hge |>.le⟩

/-- **Integral-equation two-regime Lyapunov-type inequality**: directly from the Green's
integral representation on $[a, b]$. -/
theorem theorem_4_integral {α a b : ℝ} {q u : ℝ → ℝ}
    (hα₁ : 1 < α) (hα₂ : α ≤ 2) (hab : a < b) (hq : ContinuousOn q (Icc a b))
    (hu : ContinuousOn u (Icc a b)) (hua : u a = 0) (hub : u b = 0)
    (hu_ne : ∃ t ∈ Icc a b, u t ≠ 0)
    (hrep : ∀ t ∈ Icc a b, u t = ∫ s in a..b, greenKernel α a b t s * (q s * u s)) :
    (b - a < (2 - α) / (α - 1) → 1 / (2 - α) ≤ ∫ t in a..b, |q t|) ∧
    ((2 - α) / (α - 1) ≤ b - a →
      4 * (α - 1) * (b - a) / ((α - 1) * (b - a) + (2 - α)) ^ 2 ≤ ∫ t in a..b, |q t|) := by
  have hlt' := lt_integral_abs_of_green_eq hα₁ hα₂ hab hq hu hua hub hu_ne hrep
  refine ⟨fun hlt ↦ ?_, fun hge ↦ ?_⟩
  · rw [lyapunovBound_of_lt hlt] at hlt'; exact hlt'.le
  · rw [lyapunovBound_of_ge hge] at hlt'; exact hlt'.le

/-- **Zero-uniqueness criterion**: if
$\int_a^b |q(t)|\,\mathrm{d}t \le \mathrm{lyapunovBound}(\alpha, a, b)$,
then the Caputo–Fabrizio Dirichlet boundary value problem has only the trivial solution on
$[a, b]$. -/
theorem eq_zero_of_integral_abs_le {α a b : ℝ} {q u : ℝ → ℝ}
    (hα₁ : 1 < α) (hα₂ : α ≤ 2) (hab : a < b) (hq : ContinuousOn q (Icc a b))
    (hsol : IsProblem1Sol α a b q u) (hq_le : ∫ t in a..b, |q t| ≤ lyapunovBound α a b) :
    ∀ t ∈ Icc a b, u t = 0 := by
  by_contra hne; push Not at hne
  linarith [lt_integral_abs_of_green_eq hα₁ hα₂ hab hq hsol.1 hsol.2.2.2.2.1
    hsol.2.2.2.2.2.1 hne (hsol.eq_integral_eq hα₁ hα₂ hab hq)]

end LyapunovInequalityTheoremFour

section KiraneTorebekRefutation

/-- The erroneous bound $\frac{4(\alpha - 1)(b - a)}{[(\alpha - 1)(b - a) - 2 + \alpha]^2}$
stated in Kirane and Torebek (2018). -/
@[expose] noncomputable def kiraneTorebekBound (α a b : ℝ) : ℝ :=
  4 * (α - 1) * (b - a) / ((α - 1) * (b - a) - 2 + α) ^ 2

/-- **Threshold singularity**: at $b - a = \frac{2 - \alpha}{\alpha - 1}$ ($\alpha > 1$), the
denominator $[(\alpha - 1)(b - a) - 2 + \alpha]^2$ of Kirane and Torebek's bound vanishes
identically. -/
theorem kiraneTorebekBound_denom_eq_zero_at_threshold {α a b : ℝ}
    (hα : 1 < α) (heq : b - a = (2 - α) / (α - 1)) :
    ((α - 1) * (b - a) - 2 + α) ^ 2 = 0 := by
  rw [heq, mul_div_cancel₀ _ (sub_pos.mpr hα).ne']; ring

private lemma regime1_witness_exists :
    ∃ q u : ℝ → ℝ,
      ContinuousOn q (Icc (0 : ℝ) 1) ∧ IsProblem1Sol (61 / 41) 0 1 q u ∧
      (∃ t ∈ Icc (0 : ℝ) 1, u t ≠ 0) ∧ ∫ t in (0 : ℝ)..1, |q t| ≤ 1400 := by
  let D : ℝ → ℝ := fun x ↦ 20 / 1223 + x * (1 - x)
  let P : ℝ → ℝ := fun x ↦
    49726 / 25683 - (3198332 / 539343) * x + (320 / 147) * x ^ 2 - (80 / 441) * x ^ 3
  let v : ℝ → ℝ := fun x ↦ x * (1 - x) * D x
  let u : ℝ → ℝ := fun x ↦ Real.exp (-(20 / 21 : ℝ) * x) * v x
  let q : ℝ → ℝ := fun x ↦ -(41 / 21) * P x / D x
  have hD_pos : ∀ x ∈ Icc (0 : ℝ) 1, 20 / 1223 ≤ D x := fun x hx ↦ by
    dsimp only [D]; nlinarith [hx.1, hx.2]
  have hq_cont : ContinuousOn q (Icc 0 1) := by
    refine ContinuousOn.div (continuousOn_const.mul (by dsimp only [P]; fun_prop))
      (by dsimp only [D]; fun_prop) ?_
    intro x hx; linarith [hD_pos x hx]
  have hv_cd : ContDiff ℝ 2 v := by
    dsimp only [v, D]; fun_prop
  have hu_cd : ContDiff ℝ 2 u :=
    (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).mul hv_cd
  have hdv : ∀ x : ℝ, deriv v x =
      20 / 1223 + 2 * (1 - 20 / 1223) * x - 6 * x ^ 2 + 4 * x ^ 3 := fun x ↦ by
    have hd : HasDerivAt v (20 / 1223 + 2 * (1 - 20 / 1223) * x - 6 * x ^ 2 + 4 * x ^ 3) x := by
      have hv_eq : v = fun s ↦ (20 / 1223 : ℝ) * s + (1 - 20 / 1223) * s ^ 2 -
          2 * s ^ 3 + s ^ 4 := funext fun s ↦ by dsimp only [v, D]; ring
      rw [hv_eq]
      have h1 := (hasDerivAt_id x).const_mul (20 / 1223 : ℝ)
      have h2 := ((hasDerivAt_pow 2 x).const_mul (1 - 20 / 1223 : ℝ))
      have h3 := ((hasDerivAt_pow 3 x).const_mul (2 : ℝ))
      have h4 := hasDerivAt_pow 4 x
      exact (((h1.add h2).sub h3).add h4).congr_deriv (by dsimp; ring)
    exact hd.deriv
  have hint_v : ∀ t : ℝ, 0 ≤ t → ∫ τ in (0 : ℝ)..t, v τ =
      (20 / 1223) / 2 * t ^ 2 + (1 - 20 / 1223) / 3 * t ^ 3 - (1 / 2 : ℝ) * t ^ 4 +
        (1 / 5 : ℝ) * t ^ 5 := fun t ht ↦ by
    have hv_eq : v = fun s ↦ (20 / 1223 : ℝ) * s + (1 - 20 / 1223) * s ^ 2 -
        2 * s ^ 3 + s ^ 4 := funext fun s ↦ by dsimp only [v, D]; ring
    let F : ℝ → ℝ := fun s ↦
      (20 / 1223) / 2 * s ^ 2 + (1 - 20 / 1223) / 3 * s ^ 3 - (1 / 2 : ℝ) * s ^ 4 +
        (1 / 5 : ℝ) * s ^ 5
    have hF_cont : ContinuousOn F (Icc 0 t) := by fun_prop
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hF_cont
      (fun τ _ ↦ by
        have h1 := ((hasDerivAt_pow 2 τ).const_mul ((20 / 1223 : ℝ) / 2))
        have h2 := ((hasDerivAt_pow 3 τ).const_mul ((1 - 20 / 1223 : ℝ) / 3))
        have h3 := ((hasDerivAt_pow 4 τ).const_mul (1 / 2 : ℝ))
        have h4 := ((hasDerivAt_pow 5 τ).const_mul (1 / 5 : ℝ))
        exact (((h1.add h2).sub h3).add h4).congr_deriv (by rw [hv_eq]; dsimp; ring))
      (hv_cd.continuous.intervalIntegrable 0 t)
    simpa [F] using hftc
  have heq : ∀ t ∈ Ioo (0 : ℝ) 1,
      caputoFabrizioDerivExact (61 / 41) 0 u t + q t * u t = 0 := fun t ht ↦ by
    have hα_eq : (61 / 41 : ℝ) = 1 + (20 / 21) / (1 + 20 / 21) := by norm_num
    have hcf := ODE.caputoFabrizioDerivExact_exp_neg_mul (w := 20 / 21) (by norm_num) hv_cd
      (by simp [v]) ht.1
    rw [← hα_eq] at hcf
    have hu_eq : (fun x ↦ Real.exp (-(20 / 21 : ℝ) * x) * v x) = u := rfl
    rw [hu_eq] at hcf
    have hD_ne : D t ≠ 0 := by linarith [hD_pos t (Ioo_subset_Icc_self ht)]
    have hqu_eq : q t * u t =
        -(41 / 21) * Real.exp (-(20 / 21 : ℝ) * t) * (t * (1 - t) * P t) := by
      dsimp only [q, u, v]; field_simp [hD_ne]
    rw [hcf, hdv t, hdv 0, hint_v t ht.1.le, hqu_eq]
    dsimp only [v, D, P]; ring
  have hsol : IsProblem1Sol (61 / 41) 0 1 q u :=
    ODE.IsCaputoFabrizioDirichletSol.of_contDiffOn zero_lt_one hu_cd.contDiffOn
      (by simp [u, v]) (by simp [u, v]) heq
  have hq_bnd : ∀ x ∈ Icc (0 : ℝ) 1, |q x| ≤ 1400 := fun x hx ↦ by
    have hD_x : 20 / 1223 ≤ D x := hD_pos x hx
    have hx2 : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
    have hx3 : x ^ 3 ≤ 1 := by nlinarith [hx.1, hx.2, hx2]
    have hx2_nn : 0 ≤ x ^ 2 := sq_nonneg x
    have hx3_nn : 0 ≤ x ^ 3 := pow_nonneg hx.1 3
    have hP_le : |P x| ≤ 11 := by
      dsimp only [P]
      exact abs_le.mpr
        ⟨by linarith [hx.1, hx.2, hx2, hx3, hx2_nn, hx3_nn],
         by linarith [hx.1, hx.2, hx2, hx3, hx2_nn, hx3_nn]⟩
    rw [show q x = -(41 / 21) * P x / D x from rfl, abs_div, abs_mul,
      abs_of_neg (by norm_num : -(41 / 21 : ℝ) < 0), abs_of_pos (by linarith : 0 < D x)]
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hint_le : ∫ t in (0 : ℝ)..1, |q t| ≤ ∫ _ in (0 : ℝ)..1, (1400 : ℝ) :=
    intervalIntegral.integral_mono_on zero_le_one
      (hq_cont.abs.intervalIntegrable_of_Icc zero_le_one) intervalIntegrable_const hq_bnd
  refine ⟨q, u, hq_cont, hsol, ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩, ?_⟩
  · simp only [u, v, D, ne_eq, mul_eq_zero, (Real.exp_pos _).ne', false_or]; norm_num
  · linarith [hint_le, show ∫ _ in (0 : ℝ)..1, (1400 : ℝ) = 1400 by simp]

/-- **Refutation of Kirane and Torebek's bound**: there exist $1 < \alpha \le 2$, $0 \le a < b$,
a continuous potential $q$, and a smooth nontrivial Caputo–Fabrizio Dirichlet solution $u$
satisfying
$\int_a^b |q(t)|\,\mathrm{d}t < \frac{4(\alpha - 1)(b - a)}{[(\alpha - 1)(b - a) - 2 + \alpha]^2}$.
-/
theorem exists_counterexample_to_kirane_torebek :
    ∃ (α a b : ℝ) (q u : ℝ → ℝ),
      1 < α ∧ α ≤ 2 ∧ 0 ≤ a ∧ a < b ∧ ContinuousOn q (Icc a b) ∧
      IsProblem1Sol α a b q u ∧ (∃ t ∈ Icc a b, u t ≠ 0) ∧
      ∫ t in a..b, |q t| < kiraneTorebekBound α a b := by
  obtain ⟨q, u, hq_cont, hsol, hne, hint_le⟩ := regime1_witness_exists
  have hkt : kiraneTorebekBound (61 / 41) 0 1 = 3280 := by rw [kiraneTorebekBound]; norm_num
  exact ⟨61 / 41, 0, 1, q, u, by norm_num, by norm_num, le_rfl, zero_lt_one, hq_cont, hsol,
    hne, hkt ▸ hint_le.trans_lt (by norm_num)⟩

end KiraneTorebekRefutation

section JointNonVacuityWitnesses

/-- **Joint non-vacuity witness in Regime 1** ($b - a < \frac{2 - \alpha}{\alpha - 1}$): at
$\alpha = 61/41$ on $[0, 1]$, a smooth polynomial–exponential eigenpair solves the
Caputo–Fabrizio Dirichlet boundary value problem and satisfies
$\int_0^1 |q(t)|\,\mathrm{d}t > \frac{1}{2 - \alpha} = \frac{41}{21}$. -/
theorem exists_nontrivial_problem1_regime1 :
    ∃ (α a b : ℝ) (q u : ℝ → ℝ),
      1 < α ∧ α ≤ 2 ∧ 0 ≤ a ∧ a < b ∧ b - a < (2 - α) / (α - 1) ∧
      ContinuousOn q (Icc a b) ∧ IsProblem1Sol α a b q u ∧
      (∃ t ∈ Icc a b, u t ≠ 0) ∧ 1 / (2 - α) < ∫ t in a..b, |q t| := by
  obtain ⟨q, u, hq_cont, hsol, hne, _⟩ := regime1_witness_exists
  exact ⟨61 / 41, 0, 1, q, u, by norm_num, by norm_num, le_rfl, zero_lt_one, by norm_num,
    hq_cont, hsol, hne, theorem_4_i_strict (by norm_num) (by norm_num) zero_lt_one (by norm_num)
      hq_cont hsol hne⟩

/-- **Joint non-vacuity witness in Regime 2** ($b - a \ge \frac{2 - \alpha}{\alpha - 1}$): at
$\alpha = 3/2$ on $[0, \pi]$ with $q(t) = 4$, $u(t) = \mathrm{e}^{-t}\sin t$ is a smooth
nontrivial Caputo–Fabrizio Dirichlet solution, and
$\int_0^\pi |q(t)|\,\mathrm{d}t = 4\pi > \frac{8\pi}{(\pi + 1)^2}$. -/
theorem exists_nontrivial_problem1_regime2 :
    ∃ (α a b : ℝ) (q u : ℝ → ℝ),
      1 < α ∧ α ≤ 2 ∧ 0 ≤ a ∧ a < b ∧ (2 - α) / (α - 1) ≤ b - a ∧
      ContinuousOn q (Icc a b) ∧ IsProblem1Sol α a b q u ∧
      (∃ t ∈ Icc a b, u t ≠ 0) ∧
      4 * (α - 1) * (b - a) / ((α - 1) * (b - a) + (2 - α)) ^ 2 < ∫ t in a..b, |q t| := by
  let u : ℝ → ℝ := fun x ↦ Real.exp (-x) * Real.sin x
  have hu_cd : ContDiff ℝ 2 u := (Real.contDiff_exp.comp contDiff_neg).mul Real.contDiff_sin
  have heq : ∀ t ∈ Ioo (0 : ℝ) Real.pi,
      caputoFabrizioDerivExact (3 / 2) 0 u t + (4 : ℝ) * u t = 0 := fun t ht ↦ by
    have heig := ODE.caputoFabrizioDerivExact_eigenfunction (w := 1) zero_lt_one ht.1
    norm_num at heig
    dsimp only [u]; linarith [heig]
  have hsol : IsProblem1Sol (3 / 2) 0 Real.pi (fun _ ↦ 4) u :=
    ODE.IsCaputoFabrizioDirichletSol.of_contDiffOn Real.pi_pos hu_cd.contDiffOn
      (by simp [u]) (by simp [u]) heq
  have hge : (2 - (3 / 2 : ℝ)) / (3 / 2 - 1) ≤ Real.pi - 0 := by
    norm_num; linarith [Real.two_le_pi]
  have hne : ∃ t ∈ Icc (0 : ℝ) Real.pi, u t ≠ 0 :=
    ⟨Real.pi / 2, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩,
      by simp [u, (Real.exp_pos _).ne']⟩
  exact ⟨3 / 2, 0, Real.pi, fun _ ↦ 4, u, by norm_num, by norm_num, le_rfl, Real.pi_pos, hge,
    continuousOn_const, hsol, hne,
    theorem_4_ii_strict (by norm_num) (by norm_num) Real.pi_pos hge continuousOn_const hsol hne⟩

end JointNonVacuityWitnesses

end Papers.arxiv_1907_06599
