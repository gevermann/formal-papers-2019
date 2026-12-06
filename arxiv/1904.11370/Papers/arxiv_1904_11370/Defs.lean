module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shehu Maitama, Weidong Zhao, "New integral
   transform: Shehu transform a generalization of Sumudu and Laplace transform for solving
   differential equations", arXiv:1904.11370 (v1), https://arxiv.org/abs/1904.11370v1, DOI:
   https://doi.org/10.28924/2291-8639-17-2019-167. Original paper copyright (c) 2019 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.LaplaceTransform.AbateWhitt.DiniFourier
public import PaperLib.Analysis.LaplaceTransform.BromwichRieszKernel
public import PaperLib.Probability.Cdf.LatticeOscillation
public import Mathlib.MeasureTheory.Integral.Bochner.Set

import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Definitions for the Shehu Integral Transform

Core definitions and basic API for the Shehu integral transform and its specializations to the
Laplace, Yang, natural, Sumudu, Elzaki, and Laplace–Carson transforms, stated directly on the
canonical real and complex Laplace transform and vertical line integral carriers.

## Main declarations

* `Papers.arxiv_1904_11370.ExpOrderSet`: the exponential-order function class $A$ of
  Definition 1 (`Template.tex`, ).
* `Papers.arxiv_1904_11370.IsExpOrderOn`: one-sided exponential order $\alpha$ for $t > \beta$.
* `Papers.arxiv_1904_11370.IsPiecewiseContinuousOnIci`: piecewise continuity on every compact
  interval $[0, \beta]$, bridged from `ProbabilityTheory.IsPiecewiseContinuous`.
* `Papers.arxiv_1904_11370.ShehuIntegrable`: integrability of the Shehu kernel integrand
  $t \mapsto e^{-st/u} v(t)$ on $(0, \infty)$.
* `Papers.arxiv_1904_11370.shehuTransform`: the real Shehu transform
  $\mathbb{S}[v](s, u) = \int_0^\infty e^{-st/u} v(t)\,dt$.
* `Papers.arxiv_1904_11370.shehuTransformComplex`, `Papers.arxiv_1904_11370.shehuInverse`,
  `Papers.arxiv_1904_11370.shehuInverseReal`: the complex Shehu transform and its Bromwich
  inversion integral.
* `Papers.arxiv_1904_11370.shehuTransformMeasure`: the Shehu transform of a measure on
  $[0, \infty)$, used for the shifted Dirac measure $\delta(t - \alpha)$.
* `Papers.arxiv_1904_11370.naturalTransform`, `Papers.arxiv_1904_11370.sumuduTransform`,
  `Papers.arxiv_1904_11370.yangTransform`, `Papers.arxiv_1904_11370.elzakiTransform`,
  `Papers.arxiv_1904_11370.laplaceCarsonTransform`: related Laplace-type integral transforms
  from Section 1 and Tables 1 and 3, with reduction identities from the Shehu transform.

## Source correspondence

Formalizes Section 1 (`Template.tex` lines 125–239), Definition 1 (, ,
lines 244–256), the inverse Shehu transform (, lines 260–273), and Table 3
(`Template.tex` lines 1388–1409) of `arXiv:1904.11370v1`.

## Formalization Notes

None in the definitions themselves; discrepancies in subsequent properties, applications, and
tables are documented in `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_1904_11370

open MeasureTheory Set

/-! ### Exponential-order classes and piecewise continuity -/

/-- The set $A$ of two-sided exponential-order functions: $v : \mathbb{R} \to \mathbb{R}$ belongs
to `ExpOrderSet` if there exist $N, \eta_1, \eta_2 > 0$ such that
$|v(t)| < N e^{|t|/\eta_1}$ for all $t \le 0$ and $|v(t)| < N e^{|t|/\eta_2}$ for all $t \ge 0$. -/
def ExpOrderSet : Set (ℝ → ℝ) :=
  {v : ℝ → ℝ | ∃ N η₁ η₂ : ℝ, 0 < N ∧ 0 < η₁ ∧ 0 < η₂ ∧
    (∀ t ≤ 0, |v t| < N * Real.exp (|t| / η₁)) ∧
    (∀ t ≥ 0, |v t| < N * Real.exp (|t| / η₂))}

@[simp]
theorem mem_expOrderSet_iff {v : ℝ → ℝ} :
    v ∈ ExpOrderSet ↔ ∃ N η₁ η₂ : ℝ, 0 < N ∧ 0 < η₁ ∧ 0 < η₂ ∧
      (∀ t ≤ 0, |v t| < N * Real.exp (|t| / η₁)) ∧
      (∀ t ≥ 0, |v t| < N * Real.exp (|t| / η₂)) :=
  Iff.rfl

/-- A function $v : \mathbb{R} \to \mathbb{R}$ is of one-sided exponential order $\alpha$ for
$t > \beta$ if there exists $N > 0$ such that $|v(t)| \le N e^{\alpha t}$ for all $t > \beta$. -/
def IsExpOrderOn (v : ℝ → ℝ) (α β : ℝ) : Prop :=
  ∃ N : ℝ, 0 < N ∧ ∀ t > β, |v t| ≤ N * Real.exp (α * t)

@[simp]
theorem isExpOrderOn_iff {v : ℝ → ℝ} {α β : ℝ} :
    IsExpOrderOn v α β ↔ ∃ N : ℝ, 0 < N ∧ ∀ t > β, |v t| ≤ N * Real.exp (α * t) :=
  Iff.rfl

/-- Every function in `ExpOrderSet` has one-sided positive exponential order on $( \beta, \infty )$
for every $\beta \ge 0$. -/
theorem exists_isExpOrderOn_of_mem_expOrderSet {v : ℝ → ℝ} (hv : v ∈ ExpOrderSet) :
    ∃ α : ℝ, 0 < α ∧ ∀ β : ℝ, 0 ≤ β → IsExpOrderOn v α β := by
  obtain ⟨N, _, η₂, hN, _, hη₂, _, hpos⟩ := hv
  refine ⟨η₂⁻¹, inv_pos.mpr hη₂, fun β hβ ↦ ⟨N, hN, fun t ht ↦ ?_⟩⟩
  have ht0 : 0 ≤ t := hβ.trans ht.le
  have hlt := hpos t ht0
  rw [abs_of_nonneg ht0, div_eq_inv_mul] at hlt
  exact hlt.le

/-- A function $v : \mathbb{R} \to \mathbb{R}$ is piecewise continuous on every finite interval
$[0, \beta]$ ($\beta \ge 0$) if $|v|$ is bounded above on $[0, \beta]$ and $v$ is continuous on
$[0, \beta] \setminus s$ for some finite set $s$. -/
def IsPiecewiseContinuousOnIci (v : ℝ → ℝ) : Prop :=
  ∀ β : ℝ, 0 ≤ β → BddAbove ((fun t ↦ |v t|) '' Icc 0 β) ∧
    ∃ s : Finset ℝ, ContinuousOn v (Icc 0 β \ (s : Set ℝ))

@[simp]
theorem isPiecewiseContinuousOnIci_iff {v : ℝ → ℝ} :
    IsPiecewiseContinuousOnIci v ↔
      ∀ β : ℝ, 0 ≤ β → BddAbove ((fun t ↦ |v t|) '' Icc 0 β) ∧
        ∃ s : Finset ℝ, ContinuousOn v (Icc 0 β \ (s : Set ℝ)) :=
  Iff.rfl

/-- Every function satisfying `ProbabilityTheory.IsPiecewiseContinuous` on $\mathbb{R}$ is
piecewise continuous on every finite interval $[0, \beta]$. -/
theorem isPiecewiseContinuousOnIci_of_isPiecewiseContinuous {v : ℝ → ℝ}
    (hv : ProbabilityTheory.IsPiecewiseContinuous v) : IsPiecewiseContinuousOnIci v :=
  fun β _ ↦ hv 0 β

/-- Every function continuous on $[0, \infty)$ is piecewise continuous on every interval
$[0, \beta]$. -/
theorem isPiecewiseContinuousOnIci_of_continuousOn {v : ℝ → ℝ}
    (hv : ContinuousOn v (Ici 0)) : IsPiecewiseContinuousOnIci v := by
  intro β _
  have hsub : Icc (0 : ℝ) β ⊆ Ici 0 := fun _ hx ↦ hx.1
  refine ⟨(isCompact_Icc.image_of_continuousOn (hv.mono hsub).abs).bddAbove, ∅, ?_⟩
  simpa using hv.mono hsub

/-- Every continuous function on $\mathbb{R}$ is piecewise continuous on every interval
$[0, \beta]$. -/
theorem isPiecewiseContinuousOnIci_of_continuous {v : ℝ → ℝ} (hv : Continuous v) :
    IsPiecewiseContinuousOnIci v :=
  isPiecewiseContinuousOnIci_of_isPiecewiseContinuous
    (ProbabilityTheory.IsPiecewiseContinuous.of_continuous hv)

/-! ### The Shehu integral transform and its Bromwich inverse -/

/-- Integrability of the Shehu transform integrand $t \mapsto e^{-st/u} v(t)$ on $(0, \infty)$. -/
def ShehuIntegrable (v : ℝ → ℝ) (s u : ℝ) : Prop :=
  IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t / u) * v t) (Ioi 0)

theorem shehuIntegrable_iff {v : ℝ → ℝ} {s u : ℝ} :
    ShehuIntegrable v s u ↔
      IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t / u) * v t) (Ioi 0) :=
  Iff.rfl

/-- Equivalence between `ShehuIntegrable v s u` and integrability of the real Laplace transform
integrand at frequency $\sigma = s / u$. -/
theorem shehuIntegrable_iff_laplace {v : ℝ → ℝ} {s u : ℝ} :
    ShehuIntegrable v s u ↔
      IntegrableOn (fun t : ℝ ↦ Real.exp (-(s / u) * t) * v t) (Ioi 0) := by
  have heq : (fun t : ℝ ↦ Real.exp (-s * t / u) * v t) =
      (fun t : ℝ ↦ Real.exp (-(s / u) * t) * v t) := by
    ext t
    congr 2
    ring
  rw [shehuIntegrable_iff, heq]

/-- The real Shehu integral transform
$\mathbb{S}[v](s, u) = \int_0^\infty e^{-st/u} v(t)\,dt$, defined directly via the canonical
real Laplace transform `LaplaceTransform.realLaplaceTransform` evaluated at $s / u$. -/
noncomputable def shehuTransform (v : ℝ → ℝ) (s u : ℝ) : ℝ :=
  LaplaceTransform.realLaplaceTransform v (s / u)

theorem shehuTransform_def (v : ℝ → ℝ) (s u : ℝ) :
    shehuTransform v s u = LaplaceTransform.realLaplaceTransform v (s / u) := by
  rfl

/-- Integral representation of the Shehu transform:
$\mathbb{S}[v](s, u) = \int_0^\infty e^{-st/u} v(t)\,dt$. -/
theorem shehuTransform_eq_integral (v : ℝ → ℝ) (s u : ℝ) :
    shehuTransform v s u = ∫ t in Ioi (0 : ℝ), Real.exp (-s * t / u) * v t := by
  rw [shehuTransform_def, LaplaceTransform.realLaplaceTransform_def]
  congr 1
  ext t
  congr 2
  ring

@[simp]
theorem shehuTransform_zero (s u : ℝ) : shehuTransform (fun _ ↦ 0) s u = 0 := by
  rw [shehuTransform_eq_integral]
  simp

/-- Congruence of the Shehu transform under agreement on $(0, \infty)$. -/
theorem shehuTransform_congr {v w : ℝ → ℝ} {s u : ℝ} (h : ∀ t > 0, v t = w t) :
    shehuTransform v s u = shehuTransform w s u := by
  rw [shehuTransform_eq_integral, shehuTransform_eq_integral]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  rw [h t ht]

/-- Scaled-variable representation of the Shehu transform for $u > 0$:
$\mathbb{S}[v](s, u) = u \int_0^\infty e^{-st} v(ut)\,dt$. -/
theorem shehuTransform_eq_u_mul_integral_comp (v : ℝ → ℝ) (s : ℝ) {u : ℝ} (hu : 0 < u) :
    shehuTransform v s u = u * ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * v (u * t) := by
  rw [shehuTransform_eq_integral]
  have hsub := MeasureTheory.integral_comp_mul_left_Ioi'
    (g := fun τ : ℝ ↦ Real.exp (-s * τ / u) * v τ) 0 hu
  rw [mul_zero, smul_eq_mul] at hsub
  have heq : (fun t : ℝ ↦ Real.exp (-s * (u * t) / u) * v (u * t)) =
      (fun t : ℝ ↦ Real.exp (-s * t) * v (u * t)) := by
    ext t
    congr 2
    have hu' : u ≠ 0 := hu.ne'
    field_simp [hu']
  rw [heq] at hsub
  exact hsub.symm

/-- The complex Shehu integral transform
$V(s, u) = \int_0^\infty e^{-st/u} v(t)\,dt$ for $s \in \mathbb{C}$ and $u \in \mathbb{R}$,
defined via `LaplaceTransform.laplaceTransform` at $s / u$. -/
noncomputable def shehuTransformComplex (v : ℝ → ℝ) (s : ℂ) (u : ℝ) : ℂ :=
  LaplaceTransform.laplaceTransform v (s / (u : ℂ))

theorem shehuTransformComplex_def (v : ℝ → ℝ) (s : ℂ) (u : ℝ) :
    shehuTransformComplex v s u = LaplaceTransform.laplaceTransform v (s / (u : ℂ)) := by
  rfl

/-- Agreement of the complex and real Shehu transforms on real frequency parameters. -/
theorem shehuTransformComplex_ofReal (v : ℝ → ℝ) (s u : ℝ) :
    shehuTransformComplex v (s : ℂ) u = (shehuTransform v s u : ℂ) := by
  rw [shehuTransformComplex_def, shehuTransform_def, ← Complex.ofReal_div,
    LaplaceTransform.laplaceTransform_ofReal]

/-- The complex Bromwich inverse Shehu transform along the vertical line $\mathrm{Re}(s) =
\alpha$:
$\mathbb{S}^{-1}[V](t) = \frac{1}{2\pi i} \int_{\alpha - i\infty}^{\alpha + i\infty}
\frac{1}{u} e^{st/u} V(s, u)\,ds$. -/
noncomputable def shehuInverse (α u : ℝ) (V : ℂ → ℝ → ℂ) (t : ℝ) : ℂ :=
  verticalLineIntegral α
    (fun s : ℂ ↦ (u : ℂ)⁻¹ * Complex.exp (s * (t : ℂ) / (u : ℂ)) * V s u)

theorem shehuInverse_def (α u : ℝ) (V : ℂ → ℝ → ℂ) (t : ℝ) :
    shehuInverse α u V t =
      verticalLineIntegral α
        (fun s : ℂ ↦ (u : ℂ)⁻¹ * Complex.exp (s * (t : ℂ) / (u : ℂ)) * V s u) := by
  rfl

/-- The real part of the Bromwich inverse Shehu transform. -/
noncomputable def shehuInverseReal (α u : ℝ) (V : ℂ → ℝ → ℂ) (t : ℝ) : ℝ :=
  (shehuInverse α u V t).re

theorem shehuInverseReal_def (α u : ℝ) (V : ℂ → ℝ → ℂ) (t : ℝ) :
    shehuInverseReal α u V t = (shehuInverse α u V t).re := by
  rfl

/-! ### Measure-theoretic Shehu transform (including Dirac delta distributions) -/

/-- The Shehu transform of a measure $\mu$ on $\mathbb{R}$, integrated over $[0, \infty)$:
$\mathbb{S}[\mu](s, u) = \int_{[0, \infty)} e^{-st/u}\,d\mu(t)$. -/
noncomputable def shehuTransformMeasure (μ : Measure ℝ) (s u : ℝ) : ℝ :=
  ∫ t in Ici (0 : ℝ), Real.exp (-s * t / u) ∂μ

theorem shehuTransformMeasure_def (μ : Measure ℝ) (s u : ℝ) :
    shehuTransformMeasure μ s u = ∫ t in Ici (0 : ℝ), Real.exp (-s * t / u) ∂μ := by
  rfl

/-- The natural transform of a measure $\mu$ on $[0, \infty)$:
$\mathbb{N}^+[\mu](s, u) = \frac{1}{u}\int_{[0, \infty)} e^{-st/u}\,d\mu(t)$. -/
noncomputable def naturalTransformMeasure (μ : Measure ℝ) (s u : ℝ) : ℝ :=
  u⁻¹ * shehuTransformMeasure μ s u

theorem naturalTransformMeasure_def (μ : Measure ℝ) (s u : ℝ) :
    naturalTransformMeasure μ s u = u⁻¹ * shehuTransformMeasure μ s u := by
  rfl

/-- The Sumudu transform of a measure $\mu$ on $[0, \infty)$:
$\mathbf{S}[\mu](u) = \frac{1}{u}\int_{[0, \infty)} e^{-t/u}\,d\mu(t)$. -/
noncomputable def sumuduTransformMeasure (μ : Measure ℝ) (u : ℝ) : ℝ :=
  u⁻¹ * shehuTransformMeasure μ 1 u

theorem sumuduTransformMeasure_def (μ : Measure ℝ) (u : ℝ) :
    sumuduTransformMeasure μ u = u⁻¹ * shehuTransformMeasure μ 1 u := by
  rfl

/-- The unilateral Laplace transform of a measure $\mu$ on $[0, \infty)$:
$\mathcal{L}[\mu](s) = \int_{[0, \infty)} e^{-st}\,d\mu(t)$. -/
noncomputable def laplaceTransformMeasure (μ : Measure ℝ) (s : ℝ) : ℝ :=
  shehuTransformMeasure μ s 1

theorem laplaceTransformMeasure_def (μ : Measure ℝ) (s : ℝ) :
    laplaceTransformMeasure μ s = shehuTransformMeasure μ s 1 := by
  rfl

/-! ### Related Laplace-type integral transforms and reduction identities -/

/-- The natural integral transform
$\mathbb{N}^+[v](s, u) = \frac{1}{u}\int_0^\infty e^{-st/u} v(t)\,dt$. -/
noncomputable def naturalTransform (v : ℝ → ℝ) (s u : ℝ) : ℝ :=
  u⁻¹ * LaplaceTransform.realLaplaceTransform v (s / u)

theorem naturalTransform_def (v : ℝ → ℝ) (s u : ℝ) :
    naturalTransform v s u = u⁻¹ * LaplaceTransform.realLaplaceTransform v (s / u) := by
  rfl

/-- The Sumudu integral transform
$\mathbf{S}[v](u) = \frac{1}{u}\int_0^\infty e^{-t/u} v(t)\,dt$. -/
noncomputable def sumuduTransform (v : ℝ → ℝ) (u : ℝ) : ℝ :=
  u⁻¹ * LaplaceTransform.realLaplaceTransform v u⁻¹

theorem sumuduTransform_def (v : ℝ → ℝ) (u : ℝ) :
    sumuduTransform v u = u⁻¹ * LaplaceTransform.realLaplaceTransform v u⁻¹ := by
  rfl

/-- The Yang integral transform
$Y[v](\omega) = \int_0^\infty e^{-t/\omega} v(t)\,dt$. -/
noncomputable def yangTransform (v : ℝ → ℝ) (ω : ℝ) : ℝ :=
  LaplaceTransform.realLaplaceTransform v ω⁻¹

theorem yangTransform_def (v : ℝ → ℝ) (ω : ℝ) :
    yangTransform v ω = LaplaceTransform.realLaplaceTransform v ω⁻¹ := by
  rfl

/-- The Elzaki integral transform
$E[v](u) = u \int_0^\infty e^{-t/u} v(t)\,dt$. -/
noncomputable def elzakiTransform (v : ℝ → ℝ) (u : ℝ) : ℝ :=
  u * LaplaceTransform.realLaplaceTransform v u⁻¹

theorem elzakiTransform_def (v : ℝ → ℝ) (u : ℝ) :
    elzakiTransform v u = u * LaplaceTransform.realLaplaceTransform v u⁻¹ := by
  rfl

/-- The Laplace–Carson integral transform
$\hat{f}_C(p) = p \int_0^\infty e^{-pt} f(t)\,dt$. -/
noncomputable def laplaceCarsonTransform (v : ℝ → ℝ) (p : ℝ) : ℝ :=
  p * LaplaceTransform.realLaplaceTransform v p

theorem laplaceCarsonTransform_def (v : ℝ → ℝ) (p : ℝ) :
    laplaceCarsonTransform v p = p * LaplaceTransform.realLaplaceTransform v p := by
  rfl

/-- At $u = 1$, the Shehu transform reduces to the unilateral Laplace transform. -/
theorem shehuTransform_u_one (v : ℝ → ℝ) (s : ℝ) :
    shehuTransform v s 1 = LaplaceTransform.realLaplaceTransform v s := by
  rw [shehuTransform_def, div_one]

/-- At $s = 1$, the Shehu transform reduces to the Yang integral transform. -/
theorem shehuTransform_s_one (v : ℝ → ℝ) (u : ℝ) :
    shehuTransform v 1 u = yangTransform v u := by
  rw [shehuTransform_def, yangTransform_def, one_div]

/-- Relationship between the natural transform and the Shehu transform:
$\mathbb{N}^+[v](s, u) = u^{-1} \mathbb{S}[v](s, u)$. -/
theorem naturalTransform_eq_inv_mul_shehuTransform (v : ℝ → ℝ) (s u : ℝ) :
    naturalTransform v s u = u⁻¹ * shehuTransform v s u := by
  rw [naturalTransform_def, shehuTransform_def]

/-- Relationship between the Sumudu transform and the Shehu transform:
$\mathbf{S}[v](u) = u^{-1} \mathbb{S}[v](1, u)$. -/
theorem sumuduTransform_eq_inv_mul_shehuTransform (v : ℝ → ℝ) (u : ℝ) :
    sumuduTransform v u = u⁻¹ * shehuTransform v 1 u := by
  rw [sumuduTransform_def, shehuTransform_def, one_div]

/-- Relationship between the Elzaki transform and the Shehu transform:
$E[v](u) = u \cdot \mathbb{S}[v](1, u)$. -/
theorem elzakiTransform_eq_mul_shehuTransform (v : ℝ → ℝ) (u : ℝ) :
    elzakiTransform v u = u * shehuTransform v 1 u := by
  rw [elzakiTransform_def, shehuTransform_def, one_div]

/-- Relationship between the Laplace–Carson transform and the Shehu transform:
$\hat{f}_C(p) = p \cdot \mathbb{S}[f](p, 1)$. -/
theorem laplaceCarsonTransform_eq_mul_shehuTransform (v : ℝ → ℝ) (p : ℝ) :
    laplaceCarsonTransform v p = p * shehuTransform v p 1 := by
  rw [laplaceCarsonTransform_def, shehuTransform_u_one]

end Papers.arxiv_1904_11370

end
