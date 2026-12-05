module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ehsan Taheri, John L. Junkins, Ilya
   Kolmanovsky, Anouck Girard, "A Novel Approach for Optimal Trajectory Design with Multiple
   Operation Modes of Propulsion System, Part 1", arXiv:1910.09109 (v1),
   https://arxiv.org/abs/1910.09109. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.CompositeSmoothControl
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Order.Filter.Defs
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Topology.Order.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Papers.arxiv_1910_09109.PowerAndPropulsion

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Algebra.Order.Field
import TauCeti.Order.Interval.Set.ProjIcc


/-!
# Composite Smooth Control for VIVT Engines, Multi-Mode Actuation, and Operational Constraints

Formalization of Sections 4.0–4.3 of `ProblemFormulation.tex` (`arXiv:1910.09109v1`):
1. Smooth composite exhaust velocity (`zetaCMin`, `zetaCOp1`, `zetaCOp2`, `zetaCOp`, `zetaCMax`,
   `smoothCompositeC`), global uniform $O(\rho_c)$ convergence to
   $\max(c_{\min}, \min(c_{\mathrm{op}}, c_{\max}))$, and the $0.6 \sin x$ benchmark on $[0, 2\pi]$.
2. Smooth bang-off-bang power and thrust (`smoothBangOffBangPower`, `smoothBangOffBangThrust`,
   `vivtSmoothThrust`), $C^\infty$ smoothness, strict monotonicity, and coupled product-filter
   convergence along $(\mathcal{N}_>(0)) \times (\mathcal{N}_>(0))$.
3. General $m$-channel composite smooth control (`generalSmoothActivation`,
   `idealSwitchActivation`, `generalCompositeChannel`, `generalCompositeMultiInput`) and recovery of
   the VIVT controls.
4. No-power activation (`noPowerActivation`, `smoothPowerWithNoPower`), forced no-thrust time
   window (`zeroThrustWindow`, `smoothPowerWithZeroThrust`), and smooth thrust-direction blending
   (`smoothThrustDirection`) with sub-unit norm bound and exponential convergence rates.

## Source correspondence

From `ProblemFormulation.tex` (Sections 4.0–4.3, `arXiv:1910.09109v1`):
- Eqs. (38)–(43) and Figure 2: `zetaCMin`, `zetaCOp1`, `zetaCOp2`, `zetaCOp`, `zetaCMax`,
  `smoothCompositeC`, `abs_smoothCompositeC_sub_max_min_le`, `tendstoUniformly_smoothCompositeC`,
  `smoothCompositeC_sine_test_case`.
- Eqs. (44)–(46): `smoothBangOffBangPower`, `smoothBangOffBangThrust`, `vivtSmoothThrust`,
  `tendsto_vivtSmoothThrust_prod`.
- Section 4.1, Eqs. (47)–(51): `generalSmoothActivation`, `idealSwitchActivation`,
  `generalCompositeChannel`, `generalCompositeMultiInput`,
  `smoothCompositeC_eq_generalCompositeMultiInput`, `tendsto_generalCompositeChannel_idealSwitch`.
- Sections 4.2–4.3, Eqs. (52)–(58): `noPowerActivation`, `smoothPowerWithNoPower`,
  `zeroThrustWindow`, `smoothPowerWithZeroThrust`, `smoothThrustDirection`,
  `norm_smoothThrustDirection_le_one`, `tendsto_smoothPowerWithZeroThrust_prod`.
-/

public section

open Filter Finset Metric PaperLib Set
open scoped Topology

noncomputable section

namespace Papers.arxiv_1910_09109

/-! ### 1. Smooth Composite Exhaust Velocity -/

section SmoothCompositeExhaustVelocity

/-- Lower exhaust-velocity activation
$\zeta_{c_{\min}} = \frac{1}{2}[1 - \tanh((c_{\mathrm{op}} - c_{\min}) / \rho_c)]$. -/
@[expose] def zetaCMin (cMin cOp rhoC : ℝ) : ℝ := Optimization.htsActivation (cOp - cMin) rhoC

/-- Definitional unfolding of `zetaCMin`. -/
theorem zetaCMin_def (cMin cOp rhoC : ℝ) :
    zetaCMin cMin cOp rhoC = Optimization.htsActivation (cOp - cMin) rhoC := rfl

/-- Degenerate evaluation of `zetaCMin` at $\rho_c = 0$. -/
@[simp, grind =]
theorem zetaCMin_zero_right (cMin cOp : ℝ) : zetaCMin cMin cOp 0 = 1 / 2 :=
  Optimization.htsActivation_zero_right (cOp - cMin)

/-- Lower-bound guard $\zeta_{c_{\mathrm{op}}, 1} =
\frac{1}{2}[1 - \tanh((c_{\min} - c_{\mathrm{op}}) / \rho_c)]$ for intermediate exhaust velocity. -/
@[expose] def zetaCOp1 (cMin cOp rhoC : ℝ) : ℝ := Optimization.htsActivation (cMin - cOp) rhoC

/-- Definitional unfolding of `zetaCOp1`. -/
theorem zetaCOp1_def (cMin cOp rhoC : ℝ) :
    zetaCOp1 cMin cOp rhoC = Optimization.htsActivation (cMin - cOp) rhoC := rfl

/-- Degenerate evaluation of `zetaCOp1` at $\rho_c = 0$. -/
@[simp, grind =]
theorem zetaCOp1_zero_right (cMin cOp : ℝ) : zetaCOp1 cMin cOp 0 = 1 / 2 :=
  Optimization.htsActivation_zero_right (cMin - cOp)

/-- Upper-bound guard $\zeta_{c_{\mathrm{op}}, 2} =
\frac{1}{2}[1 - \tanh((c_{\mathrm{op}} - c_{\max}) / \rho_c)]$ for intermediate exhaust velocity. -/
@[expose] def zetaCOp2 (cMax cOp rhoC : ℝ) : ℝ := Optimization.htsActivation (cOp - cMax) rhoC

/-- Definitional unfolding of `zetaCOp2`. -/
theorem zetaCOp2_def (cMax cOp rhoC : ℝ) :
    zetaCOp2 cMax cOp rhoC = Optimization.htsActivation (cOp - cMax) rhoC := rfl

/-- Degenerate evaluation of `zetaCOp2` at $\rho_c = 0$. -/
@[simp, grind =]
theorem zetaCOp2_zero_right (cMax cOp : ℝ) : zetaCOp2 cMax cOp 0 = 1 / 2 :=
  Optimization.htsActivation_zero_right (cOp - cMax)

/-- Intermediate exhaust-velocity activation product
$\zeta_{c_{\mathrm{op}}} = \zeta_{c_{\mathrm{op}}, 1} \zeta_{c_{\mathrm{op}}, 2}$. -/
@[expose]
def zetaCOp (cMin cMax cOp rhoC : ℝ) : ℝ := zetaCOp1 cMin cOp rhoC * zetaCOp2 cMax cOp rhoC

/-- Definitional unfolding of `zetaCOp`. -/
theorem zetaCOp_def (cMin cMax cOp rhoC : ℝ) :
    zetaCOp cMin cMax cOp rhoC = zetaCOp1 cMin cOp rhoC * zetaCOp2 cMax cOp rhoC := rfl

/-- Degenerate evaluation of `zetaCOp` at $\rho_c = 0$. -/
@[simp, grind =]
theorem zetaCOp_zero_right (cMin cMax cOp : ℝ) : zetaCOp cMin cMax cOp 0 = 1 / 4 := by
  rw [zetaCOp_def, zetaCOp1_zero_right, zetaCOp2_zero_right]; ring

/-- Upper exhaust-velocity activation
$\zeta_{c_{\max}} = \frac{1}{2}[1 - \tanh((c_{\max} - c_{\mathrm{op}}) / \rho_c)]$. -/
@[expose] def zetaCMax (cMax cOp rhoC : ℝ) : ℝ := Optimization.htsActivation (cMax - cOp) rhoC

/-- Definitional unfolding of `zetaCMax`. -/
theorem zetaCMax_def (cMax cOp rhoC : ℝ) :
    zetaCMax cMax cOp rhoC = Optimization.htsActivation (cMax - cOp) rhoC := rfl

/-- Degenerate evaluation of `zetaCMax` at $\rho_c = 0$. -/
@[simp, grind =]
theorem zetaCMax_zero_right (cMax cOp : ℝ) : zetaCMax cMax cOp 0 = 1 / 2 :=
  Optimization.htsActivation_zero_right (cMax - cOp)

/-- Smooth composite exhaust velocity
$c^*(\rho_c) = \zeta_{c_{\min}} c_{\min} + \zeta_{c_{\mathrm{op}}} c_{\mathrm{op}} +
\zeta_{c_{\max}} c_{\max}$. -/
@[expose] def smoothCompositeC (cMin cMax cOp rhoC : ℝ) : ℝ :=
  zetaCMin cMin cOp rhoC * cMin + zetaCOp cMin cMax cOp rhoC * cOp +
    zetaCMax cMax cOp rhoC * cMax

/-- Definitional unfolding of `smoothCompositeC`. -/
theorem smoothCompositeC_def (cMin cMax cOp rhoC : ℝ) :
    smoothCompositeC cMin cMax cOp rhoC =
      zetaCMin cMin cOp rhoC * cMin + zetaCOp cMin cMax cOp rhoC * cOp +
        zetaCMax cMax cOp rhoC * cMax := rfl

/-- Degenerate evaluation of `smoothCompositeC` at $\rho_c = 0$. -/
@[simp, grind =]
theorem smoothCompositeC_zero_right (cMin cMax cOp : ℝ) :
    smoothCompositeC cMin cMax cOp 0 =
      (1 / 2 : ℝ) * cMin + (1 / 4 : ℝ) * cOp + (1 / 2 : ℝ) * cMax := by
  rw [smoothCompositeC_def, zetaCMin_zero_right, zetaCOp_zero_right, zetaCMax_zero_right]

/-- Exact identification of `smoothCompositeC` with `Optimization.cscClamp`. -/
theorem smoothCompositeC_eq_cscClamp (cMin cMax cOp rhoC : ℝ) :
    smoothCompositeC cMin cMax cOp rhoC = Optimization.cscClamp cMin cMax cOp rhoC := rfl

/-- Exact activation-weight sum identity
$\zeta_{c_{\min}} + \zeta_{c_{\mathrm{op}}} + \zeta_{c_{\max}} =
1 + \zeta_{c_{\min}} \zeta_{c_{\max}}$. -/
theorem zetaCMin_add_zetaCOp_add_zetaCMax (cMin cMax cOp rhoC : ℝ) :
    zetaCMin cMin cOp rhoC + zetaCOp cMin cMax cOp rhoC + zetaCMax cMax cOp rhoC =
      1 + zetaCMin cMin cOp rhoC * zetaCMax cMax cOp rhoC :=
  Optimization.cscClamp_weights_sum cMin cMax cOp rhoC

/-- Strict positivity of `smoothCompositeC` when $c_{\min} > 0$, $c_{\max} \ge 0$, and
$c_{\mathrm{op}} \ge 0$. -/
theorem smoothCompositeC_pos_of_nonneg {cMin cMax cOp : ℝ} (hcMin : 0 < cMin)
    (hcMax : 0 ≤ cMax) (hcOp : 0 ≤ cOp) (rhoC : ℝ) :
    0 < smoothCompositeC cMin cMax cOp rhoC := by
  rw [smoothCompositeC_def, zetaCMin_def, zetaCOp_def, zetaCOp1_def, zetaCOp2_def, zetaCMax_def]
  linarith [mul_pos (Optimization.htsActivation_pos (cOp - cMin) rhoC) hcMin,
    mul_nonneg (mul_nonneg (Optimization.htsActivation_pos (cMin - cOp) rhoC).le
      (Optimization.htsActivation_pos (cOp - cMax) rhoC).le) hcOp,
    mul_nonneg (Optimization.htsActivation_pos (cMax - cOp) rhoC).le hcMax]

/-- Higher-order smoothness (`ContDiff ℝ n`) of $c_{\mathrm{op}} \mapsto c^*(\rho_c)$
on $\mathbb{R}$. -/
theorem contDiff_smoothCompositeC {n : WithTop ℕ∞} (cMin cMax rhoC : ℝ) :
    ContDiff ℝ n (fun cOp ↦ smoothCompositeC cMin cMax cOp rhoC) :=
  Optimization.contDiff_cscClamp cMin cMax rhoC

private lemma coe_projIcc_eq_max_min {l u : ℝ} (hlu : l ≤ u) (x : ℝ) :
    (Set.projIcc l u hlu x : ℝ) = max l (min x u) := by
  rcases le_total x l with hxl | hxl
  · rw [Set.projIcc_of_le_left hlu hxl, min_eq_left (hxl.trans hlu), max_eq_left hxl]
  · rcases le_total x u with hxu | hxu
    · rw [Set.projIcc_of_mem hlu ⟨hxl, hxu⟩, min_eq_left hxu, max_eq_right hxl]
    · rw [Set.projIcc_of_right_le hlu hxu, min_eq_right hxu, max_eq_right hlu]

/-- **Quantitative global uniform $O(\rho_c)$ convergence of `smoothCompositeC` to
$\max(c_{\min}, \min(c_{\mathrm{op}}, c_{\max}))$.** -/
theorem abs_smoothCompositeC_sub_max_min_le {cMin cMax : ℝ} (hcc : cMin < cMax) (cOp : ℝ)
    {rhoC : ℝ} (hρ : 0 < rhoC) :
    |smoothCompositeC cMin cMax cOp rhoC - max cMin (min cOp cMax)| ≤
      ((4 + (|cMin| + |cMax|) / (cMax - cMin)) / (2 * Real.exp 1)) * rhoC := by
  rw [smoothCompositeC_eq_cscClamp, ← coe_projIcc_eq_max_min hcc.le cOp]
  exact Optimization.abs_cscClamp_sub_projIcc_le hcc cOp hρ

/-- Strict positivity of `smoothCompositeC` across all $c_{\mathrm{op}} \in \mathbb{R}$ when
$\rho_c > 0$ satisfies the uniform error threshold. -/
theorem smoothCompositeC_pos_of_small_rhoC {cMin cMax : ℝ} (hcc : cMin < cMax)
    (cOp : ℝ) {rhoC : ℝ} (hρ : 0 < rhoC)
    (hsmall : ((4 + (|cMin| + |cMax|) / (cMax - cMin)) / (2 * Real.exp 1)) * rhoC < cMin) :
    0 < smoothCompositeC cMin cMax cOp rhoC := by
  linarith [le_max_left cMin (min cOp cMax),
    (abs_sub_le_iff.mp (abs_smoothCompositeC_sub_max_min_le hcc cOp hρ)).2]

/-- **Global uniform convergence of `smoothCompositeC` to
$\max(c_{\min}, \min(c_{\mathrm{op}}, c_{\max}))$ across all of $\mathbb{R}$ as
$\rho_c \to 0^+$.** -/
theorem tendstoUniformly_smoothCompositeC {cMin cMax : ℝ} (hcc : cMin < cMax) :
    TendstoUniformly (fun rhoC cOp ↦ smoothCompositeC cMin cMax cOp rhoC)
      (fun cOp ↦ max cMin (min cOp cMax)) (𝓝[>] 0) := by
  rw [show (fun cOp ↦ max cMin (min cOp cMax)) =
      fun cOp ↦ (Set.projIcc cMin cMax hcc.le cOp : ℝ) from
    funext fun cOp ↦ (coe_projIcc_eq_max_min hcc.le cOp).symm]
  exact Optimization.tendstoUniformly_cscClamp hcc

/-- Section 4 demonstration problem ($c_{\min} = -0.5$, $c_{\max} = 0.5$,
$c_{\mathrm{op}}(x) = 0.6 \sin x$ on $[0, 2\pi]$). -/
theorem smoothCompositeC_sine_test_case (rhoC : ℝ) :
    ContDiff ℝ ⊤ (fun x ↦ smoothCompositeC (-1 / 2) (1 / 2) ((3 / 5) * Real.sin x) rhoC) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) (2 * Real.pi), ∀ {r : ℝ}, 0 < r →
        |smoothCompositeC (-1 / 2) (1 / 2) ((3 / 5) * Real.sin x) r -
          max (-1 / 2) (min ((3 / 5) * Real.sin x) (1 / 2))| ≤ (5 / (2 * Real.exp 1)) * r) ∧
      TendstoUniformlyOn
        (fun r x ↦ smoothCompositeC (-1 / 2) (1 / 2) ((3 / 5) * Real.sin x) r)
        (fun x ↦ max (-1 / 2) (min ((3 / 5) * Real.sin x) (1 / 2)))
        (𝓝[>] 0) (Set.Icc (0 : ℝ) (2 * Real.pi)) ∧
      max (-1 / 2 : ℝ) (min ((3 / 5) * Real.sin (Real.pi / 2)) (1 / 2)) = 1 / 2 ∧
      max (-1 / 2 : ℝ) (min ((3 / 5) * Real.sin 0) (1 / 2)) = 0 := by
  refine ⟨(contDiff_smoothCompositeC (-1 / 2) (1 / 2) rhoC).comp
      (contDiff_const.mul Real.contDiff_sin), fun x _ r hr ↦ ?_,
    ((tendstoUniformly_smoothCompositeC (cMin := (-1 / 2 : ℝ)) (cMax := 1 / 2)
      (by norm_num)).comp (fun x ↦ (3 / 5 : ℝ) * Real.sin x)).tendstoUniformlyOn,
    by norm_num [Real.sin_pi_div_two], by norm_num [Real.sin_zero]⟩
  have h := abs_smoothCompositeC_sub_max_min_le (cMin := (-1 / 2 : ℝ)) (cMax := 1 / 2)
    (by norm_num) ((3 / 5) * Real.sin x) hr
  rwa [show (4 + (|(-1 / 2 : ℝ)| + |(1 / 2 : ℝ)|) / ((1 / 2 : ℝ) - (-1 / 2))) /
      (2 * Real.exp 1) = 5 / (2 * Real.exp 1) by norm_num] at h

end SmoothCompositeExhaustVelocity

/-! ### 2. Smooth Bang-Off-Bang Power and Coupled VIVT Thrust -/

section SmoothBangOffBangPowerAndThrust

/-- Smooth bang-off-bang power approximation
$P^*(S, \rho_b) = \frac{1}{2}[1 + \tanh(S / \rho_b)] P_{\max}^*$. -/
@[expose] def smoothBangOffBangPower (pMax S rhoB : ℝ) : ℝ := Optimization.htsStep S rhoB * pMax

/-- Definitional unfolding of `smoothBangOffBangPower`. -/
theorem smoothBangOffBangPower_def (pMax S rhoB : ℝ) :
    smoothBangOffBangPower pMax S rhoB = Optimization.htsStep S rhoB * pMax := rfl

/-- Degenerate evaluation of `smoothBangOffBangPower` at $\rho_b = 0$. -/
@[simp, grind =]
theorem smoothBangOffBangPower_zero_right (pMax S : ℝ) :
    smoothBangOffBangPower pMax S 0 = pMax / 2 := by
  rw [smoothBangOffBangPower_def, Optimization.htsStep_zero_right]; ring

/-- Smooth bang-off-bang thrust approximation
$T^*(S, \rho_b) = \frac{1}{2}[1 + \tanh(S / \rho_b)] T_{\max}^*$. -/
@[expose] def smoothBangOffBangThrust (tMax S rhoB : ℝ) : ℝ := Optimization.htsStep S rhoB * tMax

/-- Definitional unfolding of `smoothBangOffBangThrust`. -/
theorem smoothBangOffBangThrust_def (tMax S rhoB : ℝ) :
    smoothBangOffBangThrust tMax S rhoB = Optimization.htsStep S rhoB * tMax := rfl

/-- Degenerate evaluation of `smoothBangOffBangThrust` at $\rho_b = 0$. -/
@[simp, grind =]
theorem smoothBangOffBangThrust_zero_right (tMax S : ℝ) :
    smoothBangOffBangThrust tMax S 0 = tMax / 2 := by
  rw [smoothBangOffBangThrust_def, Optimization.htsStep_zero_right]; ring

/-- Ideal bang-off-bang power switching law with midpoint $P_{\max} / 2$ at $S = 0$. -/
@[expose] def idealBangOffBangPower (pMax S : ℝ) : ℝ :=
  if 0 < S then pMax else if S = 0 then pMax / 2 else 0

/-- Definitional unfolding of `idealBangOffBangPower`. -/
theorem idealBangOffBangPower_def (pMax S : ℝ) :
    idealBangOffBangPower pMax S = if 0 < S then pMax else if S = 0 then pMax / 2 else 0 := rfl

/-- Evaluation of `idealBangOffBangPower` on active thrust arcs $S > 0$. -/
@[simp, grind =]
theorem idealBangOffBangPower_pos (pMax : ℝ) {S : ℝ} (hS : 0 < S) :
    idealBangOffBangPower pMax S = pMax := by rw [idealBangOffBangPower_def]; split_ifs; rfl

/-- Evaluation of `idealBangOffBangPower` on coast arcs $S < 0$. -/
@[simp, grind =]
theorem idealBangOffBangPower_neg (pMax : ℝ) {S : ℝ} (hS : S < 0) :
    idealBangOffBangPower pMax S = 0 := by
  rw [idealBangOffBangPower_def]; split_ifs <;> first | rfl | linarith

/-- Coupled smoothed VIVT thrust magnitude $T^s = 2 \eta P^*(S, \rho_b) / c^*(\rho_c)$. -/
@[expose] def vivtSmoothThrust (eta pMax cMin cMax S cOp rhoB rhoC : ℝ) : ℝ :=
  vivtThrust eta (smoothBangOffBangPower pMax S rhoB) (smoothCompositeC cMin cMax cOp rhoC)

/-- Definitional unfolding of `vivtSmoothThrust`. -/
theorem vivtSmoothThrust_def (eta pMax cMin cMax S cOp rhoB rhoC : ℝ) :
    vivtSmoothThrust eta pMax cMin cMax S cOp rhoB rhoC =
      vivtThrust eta (smoothBangOffBangPower pMax S rhoB) (smoothCompositeC cMin cMax cOp rhoC) :=
  rfl

/-- Strict positivity $0 < P^*(S, \rho_b)$ when $P_{\max} > 0$. -/
theorem smoothBangOffBangPower_pos {pMax : ℝ} (hpMax : 0 < pMax) (S rhoB : ℝ) :
    0 < smoothBangOffBangPower pMax S rhoB := mul_pos (Optimization.htsStep_pos S rhoB) hpMax

/-- Strict upper bound $P^*(S, \rho_b) < P_{\max}$ when $P_{\max} > 0$. -/
theorem smoothBangOffBangPower_lt {pMax : ℝ} (hpMax : 0 < pMax) (S rhoB : ℝ) :
    smoothBangOffBangPower pMax S rhoB < pMax := by
  rw [smoothBangOffBangPower_def]; nlinarith [Optimization.htsStep_lt_one S rhoB]

/-- Strict positivity $0 < T^*(S, \rho_b)$ when $T_{\max} > 0$. -/
theorem smoothBangOffBangThrust_pos {tMax : ℝ} (htMax : 0 < tMax) (S rhoB : ℝ) :
    0 < smoothBangOffBangThrust tMax S rhoB := mul_pos (Optimization.htsStep_pos S rhoB) htMax

/-- Strict upper bound $T^*(S, \rho_b) < T_{\max}$ when $T_{\max} > 0$. -/
theorem smoothBangOffBangThrust_lt {tMax : ℝ} (htMax : 0 < tMax) (S rhoB : ℝ) :
    smoothBangOffBangThrust tMax S rhoB < tMax := by
  rw [smoothBangOffBangThrust_def]; nlinarith [Optimization.htsStep_lt_one S rhoB]

/-- Higher-order smoothness (`ContDiff ℝ n`) of $S \mapsto P^*(S, \rho_b)$ on $\mathbb{R}$. -/
theorem contDiff_smoothBangOffBangPower {n : WithTop ℕ∞} (pMax rhoB : ℝ) :
    ContDiff ℝ n (fun S ↦ smoothBangOffBangPower pMax S rhoB) :=
  (Optimization.contDiff_htsStep rhoB).mul contDiff_const

/-- Higher-order smoothness (`ContDiff ℝ n`) of $S \mapsto T^*(S, \rho_b)$ on $\mathbb{R}$. -/
theorem contDiff_smoothBangOffBangThrust {n : WithTop ℕ∞} (tMax rhoB : ℝ) :
    ContDiff ℝ n (fun S ↦ smoothBangOffBangThrust tMax S rhoB) :=
  (Optimization.contDiff_htsStep rhoB).mul contDiff_const

/-- Strict monotonicity of $S \mapsto P^*(S, \rho_b)$ for $\rho_b > 0$ and $P_{\max} > 0$. -/
theorem strictMono_smoothBangOffBangPower {pMax rhoB : ℝ} (hpMax : 0 < pMax) (hρ : 0 < rhoB) :
    StrictMono (fun S ↦ smoothBangOffBangPower pMax S rhoB) :=
  fun _ _ hS ↦ mul_lt_mul_of_pos_right (Optimization.strictMono_htsStep hρ hS) hpMax

/-- Strict monotonicity of $S \mapsto T^*(S, \rho_b)$ for $\rho_b > 0$ and $T_{\max} > 0$. -/
theorem strictMono_smoothBangOffBangThrust {tMax rhoB : ℝ} (htMax : 0 < tMax) (hρ : 0 < rhoB) :
    StrictMono (fun S ↦ smoothBangOffBangThrust tMax S rhoB) :=
  fun _ _ hS ↦ mul_lt_mul_of_pos_right (Optimization.strictMono_htsStep hρ hS) htMax

/-- Pointwise convergence of $P^*(S, \rho_b)$ as $\rho_b \to 0^+$ to the midpoint bang-off-bang
switching law. -/
theorem tendsto_smoothBangOffBangPower_nhdsGT_zero (pMax S : ℝ) :
    Tendsto (fun rhoB ↦ smoothBangOffBangPower pMax S rhoB) (𝓝[>] 0)
      (𝓝 (if 0 < S then pMax else if S = 0 then pMax / 2 else 0)) := by
  simp_rw [smoothBangOffBangPower_def]
  have hlim := (Optimization.tendsto_htsStep_nhdsGT_zero S).mul_const pMax
  rwa [show (if 0 < S then (1 : ℝ) else if S = 0 then 1 / 2 else 0) * pMax =
      if 0 < S then pMax else if S = 0 then pMax / 2 else 0 by split_ifs <;> ring] at hlim

/-- Pointwise convergence of $T^*(S, \rho_b)$ as $\rho_b \to 0^+$ to the midpoint bang-off-bang
thrust law. -/
theorem tendsto_smoothBangOffBangThrust_nhdsGT_zero (tMax S : ℝ) :
    Tendsto (fun rhoB ↦ smoothBangOffBangThrust tMax S rhoB) (𝓝[>] 0)
      (𝓝 (if 0 < S then tMax else if S = 0 then tMax / 2 else 0)) := by
  simp_rw [smoothBangOffBangThrust_def]
  have hlim := (Optimization.tendsto_htsStep_nhdsGT_zero S).mul_const tMax
  rwa [show (if 0 < S then (1 : ℝ) else if S = 0 then 1 / 2 else 0) * tMax =
      if 0 < S then tMax else if S = 0 then tMax / 2 else 0 by split_ifs <;> ring] at hlim

/-- **Coupled two-parameter product-filter convergence of smoothed VIVT thrust.** -/
theorem tendsto_vivtSmoothThrust_prod (eta pMax : ℝ) {cMin cMax : ℝ} (hcMin : 0 < cMin)
    (hcc : cMin < cMax) (S cOp : ℝ) :
    Tendsto (fun q : ℝ × ℝ ↦ vivtSmoothThrust eta pMax cMin cMax S cOp q.1 q.2)
      ((𝓝[>] 0) ×ˢ (𝓝[>] 0))
      (𝓝 (vivtThrust eta (idealBangOffBangPower pMax S) (max cMin (min cOp cMax)))) := by
  simp_rw [vivtSmoothThrust_def, vivtThrust_def]
  have hP : Tendsto (fun q : ℝ × ℝ ↦ smoothBangOffBangPower pMax S q.1)
      ((𝓝[>] 0) ×ˢ (𝓝[>] 0)) (𝓝 (idealBangOffBangPower pMax S)) := by
    rw [idealBangOffBangPower_def]
    exact (tendsto_smoothBangOffBangPower_nhdsGT_zero pMax S).comp tendsto_fst
  exact (tendsto_const_nhds.mul hP).div
    (((tendstoUniformly_smoothCompositeC hcc).tendsto_at cOp).comp tendsto_snd)
    (lt_of_lt_of_le hcMin (le_max_left cMin _)).ne'

/-- Off-switching specialization ($S \neq 0$) of `tendsto_vivtSmoothThrust_prod`. -/
theorem tendsto_vivtSmoothThrust_prod_of_ne_zero (eta pMax : ℝ) {cMin cMax : ℝ} (hcMin : 0 < cMin)
    (hcc : cMin < cMax) {S : ℝ} (hS : S ≠ 0) (cOp : ℝ) :
    Tendsto (fun q : ℝ × ℝ ↦ vivtSmoothThrust eta pMax cMin cMax S cOp q.1 q.2)
      ((𝓝[>] 0) ×ˢ (𝓝[>] 0))
      (𝓝 (vivtThrust eta (if 0 < S then pMax else 0) (max cMin (min cOp cMax)))) := by
  have h := tendsto_vivtSmoothThrust_prod eta pMax hcMin hcc S cOp
  rwa [show idealBangOffBangPower pMax S = if 0 < S then pMax else 0 by
    rw [idealBangOffBangPower_def]; split_ifs <;> rfl] at h

end SmoothBangOffBangPowerAndThrust

/-! ### 3. General $m$-Channel Composite Smooth Control -/

section GeneralCompositeControl

/-- General smooth constraint-activation function
$\zeta_{i,j} = \frac{1}{2}[1 - \tanh(g_{i,j} / \rho_c)]$. -/
@[expose] def generalSmoothActivation (g rhoC : ℝ) : ℝ := Optimization.htsActivation g rhoC

/-- Definitional unfolding of `generalSmoothActivation`. -/
theorem generalSmoothActivation_def (g rhoC : ℝ) :
    generalSmoothActivation g rhoC = Optimization.htsActivation g rhoC := rfl

/-- Degenerate evaluation of `generalSmoothActivation` at $\rho_c = 0$. -/
@[simp, grind =]
theorem generalSmoothActivation_zero_right (g : ℝ) :
    generalSmoothActivation g 0 = 1 / 2 := Optimization.htsActivation_zero_right g

/-- Ideal discontinuous constraint-activation function
$\zeta_{i,j}^{\mathrm{ideal}} = 1$ if $g_{i,j} \le 0$ and $0$ otherwise. -/
@[expose] def idealSwitchActivation (g : ℝ) : ℝ := if g ≤ 0 then 1 else 0

/-- Definitional unfolding of `idealSwitchActivation`. -/
theorem idealSwitchActivation_def (g : ℝ) :
    idealSwitchActivation g = if g ≤ 0 then 1 else 0 := rfl

/-- Evaluation of `idealSwitchActivation` when $g < 0$. -/
@[simp, grind =]
theorem idealSwitchActivation_of_neg {g : ℝ} (hg : g < 0) : idealSwitchActivation g = 1 := by
  rw [idealSwitchActivation_def]; split_ifs <;> first | rfl | linarith

/-- Evaluation of `idealSwitchActivation` when $g > 0$. -/
@[simp, grind =]
theorem idealSwitchActivation_of_pos {g : ℝ} (hg : 0 < g) : idealSwitchActivation g = 0 := by
  rw [idealSwitchActivation_def]; split_ifs <;> first | rfl | linarith

/-- Single scalar channel $u_k = \sum_{i=1}^{n_b} \left(\prod_{j=1}^{n_{c,i}} \zeta_{i,j}\right)
u_{b,i}$ of the general composite smooth control formulation. -/
@[expose] def generalCompositeChannel {ι : Type*} [Fintype ι] (κ : ι → Type*) [∀ i, Fintype (κ i)]
    (ub : ι → ℝ) (g : (i : ι) → κ i → ℝ) (rhoC : ℝ) : ℝ :=
  ∑ i : ι, (∏ j : κ i, generalSmoothActivation (g i j) rhoC) * ub i

/-- Definitional unfolding of `generalCompositeChannel`. -/
theorem generalCompositeChannel_def {ι : Type*} [Fintype ι] (κ : ι → Type*)
    [∀ i, Fintype (κ i)] (ub : ι → ℝ) (g : (i : ι) → κ i → ℝ) (rhoC : ℝ) :
    generalCompositeChannel κ ub g rhoC =
      ∑ i : ι, (∏ j : κ i, generalSmoothActivation (g i j) rhoC) * ub i := rfl

/-- Degenerate evaluation of `generalCompositeChannel` at $\rho_c = 0$. -/
@[simp, grind =]
theorem generalCompositeChannel_zero_right {ι : Type*} [Fintype ι] (κ : ι → Type*)
    [∀ i, Fintype (κ i)] (ub : ι → ℝ) (g : (i : ι) → κ i → ℝ) :
    generalCompositeChannel κ ub g 0 = ∑ i : ι, (2 : ℝ)⁻¹ ^ Fintype.card (κ i) * ub i := by
  simp_rw [generalCompositeChannel_def, generalSmoothActivation_zero_right, Finset.prod_const,
    Finset.card_univ, one_div]

/-- Multi-input $m$-channel composite smooth control vector
$u_k = \sum_{i=1}^{n_{b,k}} \left(\prod_{j=1}^{n_{c,k,i}} \zeta_{i,j}\right) u_{b,k,i}$. -/
@[expose]
def generalCompositeMultiInput {m : ℕ} (nb : Fin m → ℕ) (nc : (k : Fin m) → Fin (nb k) → ℕ)
    (ub : (k : Fin m) → Fin (nb k) → ℝ)
    (g : (k : Fin m) → (i : Fin (nb k)) → Fin (nc k i) → ℝ) (rhoC : ℝ) : Fin m → ℝ :=
  fun k ↦ generalCompositeChannel (fun i ↦ Fin (nc k i)) (ub k) (g k) rhoC

/-- Definitional unfolding of `generalCompositeMultiInput`. -/
theorem generalCompositeMultiInput_def {m : ℕ} (nb : Fin m → ℕ)
    (nc : (k : Fin m) → Fin (nb k) → ℕ) (ub : (k : Fin m) → Fin (nb k) → ℝ)
    (g : (k : Fin m) → (i : Fin (nb k)) → Fin (nc k i) → ℝ) (rhoC : ℝ) :
    generalCompositeMultiInput nb nc ub g rhoC =
      fun k ↦ generalCompositeChannel (fun i ↦ Fin (nc k i)) (ub k) (g k) rhoC := rfl

/-- Componentwise evaluation of `generalCompositeMultiInput`. -/
@[simp, grind =]
theorem generalCompositeMultiInput_apply {m : ℕ} (nb : Fin m → ℕ)
    (nc : (k : Fin m) → Fin (nb k) → ℕ) (ub : (k : Fin m) → Fin (nb k) → ℝ)
    (g : (k : Fin m) → (i : Fin (nb k)) → Fin (nc k i) → ℝ) (rhoC : ℝ) (k : Fin m) :
    generalCompositeMultiInput nb nc ub g rhoC k =
      generalCompositeChannel (fun i ↦ Fin (nc k i)) (ub k) (g k) rhoC := rfl

/-- Exact identification of `generalCompositeChannel` with `Optimization.compositeControl`. -/
theorem generalCompositeChannel_eq_compositeControl {ι : Type*} [Fintype ι] (κ : ι → Type*)
    [∀ i, Fintype (κ i)] (ub : ι → ℝ) (g : (i : ι) → κ i → ℝ) (rhoC : ℝ) :
    generalCompositeChannel κ ub g rhoC = Optimization.compositeControl κ ub g rhoC := rfl

/-- Higher-order smoothness (`ContDiff ℝ n`) of `generalCompositeChannel`. -/
theorem contDiff_generalCompositeChannel {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} {ι : Type*} [Fintype ι] {κ : ι → Type*} [∀ i, Fintype (κ i)]
    {ub : ι → E → ℝ} {g : (i : ι) → κ i → E → ℝ}
    (hub : ∀ i, ContDiff ℝ n (ub i)) (hg : ∀ i j, ContDiff ℝ n (g i j)) (rhoC : ℝ) :
    ContDiff ℝ n (fun x ↦ generalCompositeChannel κ (fun i ↦ ub i x) (fun i j ↦ g i j x) rhoC) :=
  Optimization.contDiff_compositeControl hub hg rhoC

private lemma sum_fin3 {n : ℕ} (hn : n = 3) (f : Fin n → ℝ) :
    (∑ i : Fin n, f i) = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ := by
  subst hn; exact Fin.sum_univ_three f

private lemma sum_fin1 {n : ℕ} (hn : n = 1) (f : Fin n → ℝ) :
    (∑ i : Fin n, f i) = f ⟨0, by omega⟩ := by
  subst hn; exact Fin.sum_univ_one f

private lemma prod_fin1 {n : ℕ} (hn : n = 1) (f : Fin n → ℝ) :
    (∏ j : Fin n, f j) = f ⟨0, by omega⟩ := by
  subst hn; exact Fin.prod_univ_one f

private lemma prod_fin2 {n : ℕ} (hn : n = 2) (f : Fin n → ℝ) :
    (∏ j : Fin n, f j) = f ⟨0, by omega⟩ * f ⟨1, by omega⟩ := by
  subst hn; exact Fin.prod_univ_two f

/-- Exact recovery of `smoothCompositeC` and `smoothBangOffBangPower` (for $\rho_b = \rho_c$) as the
two components of an $m = 2$ `generalCompositeMultiInput` system with `nb = ![3, 1]`. -/
theorem smoothCompositeC_eq_generalCompositeMultiInput (pMax cMin cMax S cOp rhoC : ℝ) :
    let nc : (k : Fin 2) → Fin (![3, 1] k) → ℕ := fun k ↦
      match k with | ⟨0, _⟩ => ![1, 2, 1] | ⟨1, _⟩ => ![1]
    let ub : (k : Fin 2) → Fin (![3, 1] k) → ℝ := fun k ↦
      match k with | ⟨0, _⟩ => ![cMin, cOp, cMax] | ⟨1, _⟩ => ![pMax]
    let g : (k : Fin 2) → (i : Fin (![3, 1] k)) → Fin (nc k i) → ℝ := fun k ↦
      match k with
      | ⟨0, _⟩ => fun i ↦ match i with
          | ⟨0, _⟩ => fun _ ↦ cOp - cMin
          | ⟨1, _⟩ => ![cMin - cOp, cOp - cMax]
          | ⟨2, _⟩ => fun _ ↦ cMax - cOp
      | ⟨1, _⟩ => fun _ _ ↦ -S
    generalCompositeMultiInput ![3, 1] nc ub g rhoC 0 = smoothCompositeC cMin cMax cOp rhoC ∧
      generalCompositeMultiInput ![3, 1] nc ub g rhoC 1 = smoothBangOffBangPower pMax S rhoC := by
  intro nc ub g
  refine ⟨?_, ?_⟩
  · rw [generalCompositeMultiInput_apply, generalCompositeChannel_def,
      sum_fin3 (show (![3, 1] : Fin 2 → ℕ) 0 = 3 from rfl),
      prod_fin1 (show nc 0 ⟨0, _⟩ = 1 from rfl),
      prod_fin2 (show nc 0 ⟨1, _⟩ = 2 from rfl),
      prod_fin1 (show nc 0 ⟨2, _⟩ = 1 from rfl)]
    dsimp only [nc, ub, g]
    simp only [smoothCompositeC_def, zetaCMin_def, zetaCOp_def, zetaCOp1_def,
      zetaCOp2_def, zetaCMax_def, generalSmoothActivation_def]
    change Optimization.htsActivation (cOp - cMin) rhoC * cMin +
        Optimization.htsActivation (cMin - cOp) rhoC *
          Optimization.htsActivation (cOp - cMax) rhoC * cOp +
        Optimization.htsActivation (cMax - cOp) rhoC * cMax = _
    ring
  · rw [generalCompositeMultiInput_apply, generalCompositeChannel_def,
      sum_fin1 (show (![3, 1] : Fin 2 → ℕ) 1 = 1 from rfl),
      prod_fin1 (show nc 1 ⟨0, _⟩ = 1 from rfl)]
    dsimp only [nc, ub, g]
    simp only [smoothBangOffBangPower_def, generalSmoothActivation_def,
      Optimization.htsActivation_neg]
    rfl

/-- Pointwise active-channel selection limit of `generalCompositeChannel` as $\rho_c \to 0^+$. -/
theorem tendsto_generalCompositeChannel_nhdsGT_zero {ι : Type*} [Fintype ι] (κ : ι → Type*)
    [∀ i, Fintype (κ i)] (ub : ι → ℝ) (g : (i : ι) → κ i → ℝ) {i₀ : ι}
    (hactive : ∀ j : κ i₀, g i₀ j < 0) (hinactive : ∀ i : ι, i ≠ i₀ → ∃ j : κ i, 0 < g i j) :
    Tendsto (fun rhoC ↦ generalCompositeChannel κ ub g rhoC) (𝓝[>] 0) (𝓝 (ub i₀)) :=
  Optimization.tendsto_compositeControl_nhdsGT_zero κ ub g hactive hinactive

/-- Pointwise convergence of `generalCompositeChannel` as $\rho_c \to 0^+$ to the
`idealSwitchActivation` sum whenever all constraint guards are nonzero (`∀ i j, g i j ≠ 0`). -/
theorem tendsto_generalCompositeChannel_idealSwitch {ι : Type*} [Fintype ι] (κ : ι → Type*)
    [∀ i, Fintype (κ i)] (ub : ι → ℝ) (g : (i : ι) → κ i → ℝ) (hg : ∀ i j, g i j ≠ 0) :
    Tendsto (fun rhoC ↦ generalCompositeChannel κ ub g rhoC) (𝓝[>] 0)
      (𝓝 (∑ i : ι, (∏ j : κ i, idealSwitchActivation (g i j)) * ub i)) := by
  simp_rw [generalCompositeChannel_def, generalSmoothActivation_def]
  refine tendsto_finsetSum Finset.univ fun i _ ↦
    (tendsto_finsetProd Finset.univ fun j _ ↦ ?_).mul_const (ub i)
  have hlim := Optimization.tendsto_htsActivation_nhdsGT_zero (g i j)
  rcases lt_trichotomy (g i j) 0 with hlt | heq0 | hgt
  · simpa [idealSwitchActivation_of_neg hlt, hlt] using hlim
  · exact absurd heq0 (hg i j)
  · simpa [idealSwitchActivation_of_pos hgt, hgt.asymm, hgt.ne'] using hlim

end GeneralCompositeControl

/-! ### 4. No-Power Condition, No-Thrust Time Window, and Thrust-Vector Blending -/

section NoPowerAndZeroThrustWindow

/-- Smooth no-power / minimum available-power activation function
$\zeta_{\text{no-power}} = \frac{1}{2}[1 + \tanh((P_{\mathrm{ava}} - P_{\mathrm{ava},\min}) /
\rho_b)]$. -/
@[expose]
def noPowerActivation (pAva pAvaMin rhoB : ℝ) : ℝ := Optimization.htsStep (pAva - pAvaMin) rhoB

/-- Definitional unfolding of `noPowerActivation`. -/
theorem noPowerActivation_def (pAva pAvaMin rhoB : ℝ) :
    noPowerActivation pAva pAvaMin rhoB = Optimization.htsStep (pAva - pAvaMin) rhoB := rfl

/-- Degenerate evaluation of `noPowerActivation` at $\rho_b = 0$. -/
@[simp, grind =]
theorem noPowerActivation_zero_right (pAva pAvaMin : ℝ) :
    noPowerActivation pAva pAvaMin 0 = 1 / 2 := Optimization.htsStep_zero_right (pAva - pAvaMin)

/-- Smooth bang-off-bang power gated by the PPU minimum available-power condition
$\zeta_{\text{no-power}} P^*(S, \rho_b)$. -/
@[expose] def smoothPowerWithNoPower (pMax pAva pAvaMin S rhoB : ℝ) : ℝ :=
  noPowerActivation pAva pAvaMin rhoB * smoothBangOffBangPower pMax S rhoB

/-- Definitional unfolding of `smoothPowerWithNoPower`. -/
theorem smoothPowerWithNoPower_def (pMax pAva pAvaMin S rhoB : ℝ) :
    smoothPowerWithNoPower pMax pAva pAvaMin S rhoB =
      noPowerActivation pAva pAvaMin rhoB * smoothBangOffBangPower pMax S rhoB := rfl

/-- Degenerate evaluation of `smoothPowerWithNoPower` at $\rho_b = 0$. -/
@[simp, grind =]
theorem smoothPowerWithNoPower_zero_right (pMax pAva pAvaMin S : ℝ) :
    smoothPowerWithNoPower pMax pAva pAvaMin S 0 = pMax / 4 := by
  rw [smoothPowerWithNoPower_def, noPowerActivation_zero_right, smoothBangOffBangPower_zero_right]
  ring

/-- Smooth forced no-thrust / reorientation time-window indicator
$\zeta_{\text{zero-thrust}} = \zeta_{t_l} \zeta_{t_u}$ on $[t_l, t_u]$. -/
@[expose] def zeroThrustWindow (tl tu t rhoC : ℝ) : ℝ := Optimization.htsWindow tl tu t rhoC

/-- Definitional unfolding of `zeroThrustWindow`. -/
theorem zeroThrustWindow_def (tl tu t rhoC : ℝ) :
    zeroThrustWindow tl tu t rhoC = Optimization.htsWindow tl tu t rhoC := rfl

/-- Degenerate evaluation of `zeroThrustWindow` at $\rho_c = 0$. -/
@[simp, grind =]
theorem zeroThrustWindow_zero_right (tl tu t : ℝ) :
    zeroThrustWindow tl tu t 0 = 1 / 4 := Optimization.htsWindow_zero_right tl tu t

/-- Complete smoothed power law incorporating both the forced no-thrust time window
$(1 - \zeta_{\text{zero-thrust}})$ and the PPU no-power condition
$\zeta_{\text{no-power}} P^*(S, \rho_b)$. -/
@[expose] def smoothPowerWithZeroThrust (pMax pAva pAvaMin S tl tu t rhoB rhoC : ℝ) : ℝ :=
  (1 - zeroThrustWindow tl tu t rhoC) * smoothPowerWithNoPower pMax pAva pAvaMin S rhoB

/-- Definitional unfolding of `smoothPowerWithZeroThrust`. -/
theorem smoothPowerWithZeroThrust_def (pMax pAva pAvaMin S tl tu t rhoB rhoC : ℝ) :
    smoothPowerWithZeroThrust pMax pAva pAvaMin S tl tu t rhoB rhoC =
      (1 - zeroThrustWindow tl tu t rhoC) * smoothPowerWithNoPower pMax pAva pAvaMin S rhoB := rfl

/-- Smooth time-window thrust-vector blending
$\hat{\bm{\alpha}}^s = (1 - \zeta_{\text{time}}) \frac{\mathbf{p}}{\|\mathbf{p}\|} +
\zeta_{\text{time}} \hat{\bm{\alpha}}_{\text{desired}}$. -/
@[expose] def smoothThrustDirection (p alphaDesired : EuclideanSpace ℝ (Fin 3))
    (tl tu t rhoC : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (1 - zeroThrustWindow tl tu t rhoC) • ((‖p‖⁻¹) • p) +
    zeroThrustWindow tl tu t rhoC • alphaDesired

/-- Definitional unfolding of `smoothThrustDirection`. -/
theorem smoothThrustDirection_def (p alphaDesired : EuclideanSpace ℝ (Fin 3)) (tl tu t rhoC : ℝ) :
    smoothThrustDirection p alphaDesired tl tu t rhoC =
      (1 - zeroThrustWindow tl tu t rhoC) • ((‖p‖⁻¹) • p) +
        zeroThrustWindow tl tu t rhoC • alphaDesired := rfl

/-- Ideal piecewise-defined thrust-vector direction corresponding to the $\rho_c \to 0^+$ limit
of `smoothThrustDirection`. -/
@[expose] def idealThrustDirection (p alphaDesired : EuclideanSpace ℝ (Fin 3))
    (tl tu t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  if t ∈ Set.Ioo tl tu then alphaDesired
  else if t = tl ∨ t = tu then (1 / 2 : ℝ) • ((‖p‖⁻¹) • p + alphaDesired)
  else (‖p‖⁻¹) • p

/-- Definitional unfolding of `idealThrustDirection`. -/
theorem idealThrustDirection_def (p alphaDesired : EuclideanSpace ℝ (Fin 3)) (tl tu t : ℝ) :
    idealThrustDirection p alphaDesired tl tu t =
      if t ∈ Set.Ioo tl tu then alphaDesired
      else if t = tl ∨ t = tu then (1 / 2 : ℝ) • ((‖p‖⁻¹) • p + alphaDesired)
      else (‖p‖⁻¹) • p := rfl

/-- Ideal piecewise power law corresponding to the $(\rho_b, \rho_c) \to (0^+, 0^+)$ limit of
`smoothPowerWithZeroThrust`. -/
@[expose] def idealPowerWithZeroThrust (pMax pAva pAvaMin S tl tu t : ℝ) : ℝ :=
  (1 - (if t ∈ Set.Ioo tl tu then (1 : ℝ) else if t = tl ∨ t = tu then 1 / 2 else 0)) *
    ((if pAvaMin < pAva then (1 : ℝ) else if pAva = pAvaMin then 1 / 2 else 0) *
      idealBangOffBangPower pMax S)

/-- Definitional unfolding of `idealPowerWithZeroThrust`. -/
theorem idealPowerWithZeroThrust_def (pMax pAva pAvaMin S tl tu t : ℝ) :
    idealPowerWithZeroThrust pMax pAva pAvaMin S tl tu t =
      (1 - (if t ∈ Set.Ioo tl tu then (1 : ℝ) else if t = tl ∨ t = tu then 1 / 2 else 0)) *
        ((if pAvaMin < pAva then (1 : ℝ) else if pAva = pAvaMin then 1 / 2 else 0) *
          idealBangOffBangPower pMax S) := rfl

/-- Strict positivity $0 < \zeta_{\text{no-power}}$ for all inputs. -/
theorem noPowerActivation_pos (pAva pAvaMin rhoB : ℝ) :
    0 < noPowerActivation pAva pAvaMin rhoB := Optimization.htsStep_pos (pAva - pAvaMin) rhoB

/-- Strict upper bound $\zeta_{\text{no-power}} < 1$ for all inputs. -/
theorem noPowerActivation_lt_one (pAva pAvaMin rhoB : ℝ) :
    noPowerActivation pAva pAvaMin rhoB < 1 := Optimization.htsStep_lt_one (pAva - pAvaMin) rhoB

/-- Strict positivity $0 < \zeta_{\text{zero-thrust}}$ for all inputs. -/
theorem zeroThrustWindow_pos (tl tu t rhoC : ℝ) :
    0 < zeroThrustWindow tl tu t rhoC := Optimization.htsWindow_pos tl tu t rhoC

/-- Strict upper bound $\zeta_{\text{zero-thrust}} < 1$ for all inputs. -/
theorem zeroThrustWindow_lt_one (tl tu t rhoC : ℝ) :
    zeroThrustWindow tl tu t rhoC < 1 := Optimization.htsWindow_lt_one tl tu t rhoC

/-- Strict range bounds $0 < P_{\text{no-power}} < P_{\max}$ when $P_{\max} > 0$. -/
theorem smoothPowerWithNoPower_pos_and_lt {pMax : ℝ} (hpMax : 0 < pMax)
    (pAva pAvaMin S rhoB : ℝ) :
    0 < smoothPowerWithNoPower pMax pAva pAvaMin S rhoB ∧
      smoothPowerWithNoPower pMax pAva pAvaMin S rhoB < pMax := by
  rw [smoothPowerWithNoPower_def]
  exact ⟨mul_pos (noPowerActivation_pos pAva pAvaMin rhoB)
      (smoothBangOffBangPower_pos hpMax S rhoB),
    by nlinarith [noPowerActivation_pos pAva pAvaMin rhoB,
      noPowerActivation_lt_one pAva pAvaMin rhoB,
      smoothBangOffBangPower_pos hpMax S rhoB, smoothBangOffBangPower_lt hpMax S rhoB]⟩

/-- Strict range bounds $0 < P_{\text{zero-thrust}} < P_{\max}$ when $P_{\max} > 0$. -/
theorem smoothPowerWithZeroThrust_pos_and_lt {pMax : ℝ} (hpMax : 0 < pMax)
    (pAva pAvaMin S tl tu t rhoB rhoC : ℝ) :
    0 < smoothPowerWithZeroThrust pMax pAva pAvaMin S tl tu t rhoB rhoC ∧
      smoothPowerWithZeroThrust pMax pAva pAvaMin S tl tu t rhoB rhoC < pMax := by
  rw [smoothPowerWithZeroThrust_def]
  obtain ⟨hp1, hp2⟩ := smoothPowerWithNoPower_pos_and_lt hpMax pAva pAvaMin S rhoB
  exact ⟨mul_pos (sub_pos.mpr (zeroThrustWindow_lt_one tl tu t rhoC)) hp1,
    by nlinarith [zeroThrustWindow_pos tl tu t rhoC, zeroThrustWindow_lt_one tl tu t rhoC]⟩

/-- Higher-order smoothness (`ContDiff ℝ n`) of
$t \mapsto \zeta_{\text{zero-thrust}}(t, \rho_c)$. -/
theorem contDiff_zeroThrustWindow {n : WithTop ℕ∞} (tl tu rhoC : ℝ) :
    ContDiff ℝ n (fun t ↦ zeroThrustWindow tl tu t rhoC) :=
  Optimization.contDiff_htsWindow tl tu rhoC

/-- Higher-order smoothness (`ContDiff ℝ n`) of $t \mapsto P_{\text{zero-thrust}}(t)$. -/
theorem contDiff_smoothPowerWithZeroThrust {n : WithTop ℕ∞}
    (pMax pAva pAvaMin S tl tu rhoB rhoC : ℝ) :
    ContDiff ℝ n (fun t ↦ smoothPowerWithZeroThrust pMax pAva pAvaMin S tl tu t rhoB rhoC) :=
  (contDiff_const.sub (contDiff_zeroThrustWindow tl tu rhoC)).mul contDiff_const

/-- Higher-order smoothness (`ContDiff ℝ n`) of $t \mapsto \hat{\bm{\alpha}}^s(t)$. -/
theorem contDiff_smoothThrustDirection {n : WithTop ℕ∞}
    (p alphaDesired : EuclideanSpace ℝ (Fin 3)) (tl tu rhoC : ℝ) :
    ContDiff ℝ n (fun t ↦ smoothThrustDirection p alphaDesired tl tu t rhoC) :=
  ((contDiff_const.sub (contDiff_zeroThrustWindow tl tu rhoC)).smul contDiff_const).add
    ((contDiff_zeroThrustWindow tl tu rhoC).smul contDiff_const)

/-- Norm sub-unit bound $\|\hat{\bm{\alpha}}^s\| \le 1$ whenever $\mathbf{p} \neq \mathbf{0}$ and
$\|\hat{\bm{\alpha}}_{\text{desired}}\| \le 1$. -/
theorem norm_smoothThrustDirection_le_one {p alphaDesired : EuclideanSpace ℝ (Fin 3)}
    (hp : p ≠ 0) (halpha : ‖alphaDesired‖ ≤ 1) (tl tu t rhoC : ℝ) :
    ‖smoothThrustDirection p alphaDesired tl tu t rhoC‖ ≤ 1 := by
  rw [smoothThrustDirection_def]; set w : ℝ := zeroThrustWindow tl tu t rhoC
  have hw0 : 0 ≤ w := (zeroThrustWindow_pos tl tu t rhoC).le
  have h1w : 0 ≤ 1 - w := sub_nonneg.mpr (zeroThrustWindow_lt_one tl tu t rhoC).le
  calc ‖(1 - w) • ((‖p‖⁻¹) • p) + w • alphaDesired‖
      ≤ ‖(1 - w) • ((‖p‖⁻¹) • p)‖ + ‖w • alphaDesired‖ := norm_add_le _ _
    _ = (1 - w) * 1 + w * ‖alphaDesired‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg h1w, norm_inv, norm_norm,
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr hp), mul_one, norm_smul, Real.norm_eq_abs,
            abs_of_nonneg hw0]
    _ ≤ (1 - w) * 1 + w * 1 := by gcongr
    _ = 1 := by ring

/-- Quantitative exponential convergence bound inside the reorientation window
$t \in (t_l, t_u)$. -/
theorem norm_smoothThrustDirection_sub_desired_le
    (p alphaDesired : EuclideanSpace ℝ (Fin 3)) (tl tu t rhoC : ℝ) :
    ‖smoothThrustDirection p alphaDesired tl tu t rhoC - alphaDesired‖ ≤
      ‖(‖p‖⁻¹) • p - alphaDesired‖ *
        (Real.exp (-2 * (t - tl) / rhoC) + Real.exp (-2 * (tu - t) / rhoC)) := by
  rw [smoothThrustDirection_def, zeroThrustWindow_def]
  set w : ℝ := Optimization.htsWindow tl tu t rhoC
  have h1w : 0 ≤ 1 - w := sub_nonneg.mpr (Optimization.htsWindow_lt_one tl tu t rhoC).le
  rw [show (1 - w) • ((‖p‖⁻¹) • p) + w • alphaDesired - alphaDesired =
      (1 - w) • ((‖p‖⁻¹) • p - alphaDesired) by module,
    norm_smul, Real.norm_eq_abs, abs_of_nonneg h1w, mul_comm]
  exact mul_le_mul_of_nonneg_left (Optimization.one_sub_htsWindow_le tl tu t rhoC) (norm_nonneg _)

/-- Quantitative exponential convergence bound outside the window $t \notin [t_l, t_u]$. -/
theorem norm_smoothThrustDirection_sub_primer_le
    (p alphaDesired : EuclideanSpace ℝ (Fin 3)) (tl tu t rhoC : ℝ) :
    ‖smoothThrustDirection p alphaDesired tl tu t rhoC - (‖p‖⁻¹) • p‖ ≤
      ‖alphaDesired - (‖p‖⁻¹) • p‖ * Real.exp (-2 * max (tl - t) (t - tu) / rhoC) := by
  rw [smoothThrustDirection_def, zeroThrustWindow_def]
  set w : ℝ := Optimization.htsWindow tl tu t rhoC
  rw [show (1 - w) • ((‖p‖⁻¹) • p) + w • alphaDesired - (‖p‖⁻¹) • p =
      w • (alphaDesired - (‖p‖⁻¹) • p) by module,
    norm_smul, Real.norm_eq_abs, abs_of_nonneg (Optimization.htsWindow_pos tl tu t rhoC).le,
    mul_comm]
  exact mul_le_mul_of_nonneg_left (Optimization.htsWindow_le_exp_max tl tu t rhoC) (norm_nonneg _)

/-- Complete pointwise convergence of $\hat{\bm{\alpha}}^s(t, \rho_c)$ as $\rho_c \to 0^+$ for
$t_l < t_u$. -/
theorem tendsto_smoothThrustDirection_nhdsGT_zero
    (p alphaDesired : EuclideanSpace ℝ (Fin 3)) {tl tu : ℝ} (hlt : tl < tu) (t : ℝ) :
    Tendsto (fun rhoC ↦ smoothThrustDirection p alphaDesired tl tu t rhoC) (𝓝[>] 0)
      (𝓝 (idealThrustDirection p alphaDesired tl tu t)) := by
  simp_rw [smoothThrustDirection_def, zeroThrustWindow_def]
  have hw := Optimization.tendsto_htsWindow_nhdsGT_zero hlt t
  have hcomb := ((tendsto_const_nhds (x := (1 : ℝ))).sub hw).smul_const ((‖p‖⁻¹) • p) |>.add
    (hw.smul_const alphaDesired)
  rw [idealThrustDirection_def]; split_ifs with h1 h2
  · simpa [h1] using hcomb
  · have hhalf : (1 - (1 / 2 : ℝ)) • ((‖p‖⁻¹) • p) + (1 / 2 : ℝ) • alphaDesired =
        (1 / 2 : ℝ) • ((‖p‖⁻¹) • p + alphaDesired) := by module
    simp only [h1, h2, ↓reduceIte] at hcomb
    rwa [hhalf] at hcomb
  · simpa [h1, h2] using hcomb

private lemma tendsto_noPowerActivation_prod (pAva pAvaMin : ℝ) :
    Tendsto (fun q : ℝ × ℝ ↦ noPowerActivation pAva pAvaMin q.1)
      ((𝓝[>] 0) ×ˢ (𝓝[>] 0))
      (𝓝 (if pAvaMin < pAva then (1 : ℝ) else if pAva = pAvaMin then 1 / 2 else 0)) := by
  simp_rw [noPowerActivation_def]
  have h := (Optimization.tendsto_htsStep_nhdsGT_zero (pAva - pAvaMin)).comp
    (tendsto_fst (f := 𝓝[>] (0 : ℝ)) (g := 𝓝[>] (0 : ℝ)))
  rwa [show (if 0 < pAva - pAvaMin then (1 : ℝ) else if pAva - pAvaMin = 0 then 1 / 2 else 0) =
      if pAvaMin < pAva then 1 else if pAva = pAvaMin then 1 / 2 else 0 by
    simp [sub_pos, sub_eq_zero]] at h

/-- **Complete multi-regime product-filter convergence of `smoothPowerWithZeroThrust`.** -/
theorem tendsto_smoothPowerWithZeroThrust_prod (pMax pAva pAvaMin S : ℝ)
    {tl tu : ℝ} (hlt : tl < tu) (t : ℝ) :
    Tendsto (fun q : ℝ × ℝ ↦ smoothPowerWithZeroThrust pMax pAva pAvaMin S tl tu t q.1 q.2)
      ((𝓝[>] 0) ×ˢ (𝓝[>] 0))
      (𝓝 (idealPowerWithZeroThrust pMax pAva pAvaMin S tl tu t)) := by
  simp_rw [smoothPowerWithZeroThrust_def, smoothPowerWithNoPower_def]
  have hw : Tendsto (fun q : ℝ × ℝ ↦ 1 - zeroThrustWindow tl tu t q.2) ((𝓝[>] 0) ×ˢ (𝓝[>] 0))
      (𝓝 (1 - if t ∈ Set.Ioo tl tu then (1 : ℝ) else if t = tl ∨ t = tu then 1 / 2 else 0)) := by
    simp_rw [zeroThrustWindow_def]
    exact (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((Optimization.tendsto_htsWindow_nhdsGT_zero hlt t).comp tendsto_snd)
  have hpow : Tendsto (fun q : ℝ × ℝ ↦ smoothBangOffBangPower pMax S q.1)
      ((𝓝[>] 0) ×ˢ (𝓝[>] 0)) (𝓝 (idealBangOffBangPower pMax S)) := by
    rw [idealBangOffBangPower_def]
    exact (tendsto_smoothBangOffBangPower_nhdsGT_zero pMax S).comp tendsto_fst
  rw [idealPowerWithZeroThrust_def]
  exact hw.mul ((tendsto_noPowerActivation_prod pAva pAvaMin).mul hpow)

/-- Nominal thrust-arc specialization of `tendsto_smoothPowerWithZeroThrust_prod`. -/
theorem tendsto_smoothPowerWithZeroThrust_prod_nominal (pMax : ℝ)
    {pAva pAvaMin S tl tu t : ℝ} (hlt : tl < tu) (ht : t ∉ Set.Icc tl tu)
    (hpAva : pAvaMin < pAva) (hS : S ≠ 0) :
    Tendsto (fun q : ℝ × ℝ ↦ smoothPowerWithZeroThrust pMax pAva pAvaMin S tl tu t q.1 q.2)
      ((𝓝[>] 0) ×ˢ (𝓝[>] 0)) (𝓝 (if 0 < S then pMax else 0)) := by
  have h := tendsto_smoothPowerWithZeroThrust_prod pMax pAva pAvaMin S hlt t
  have ht1 : t ∉ Set.Ioo tl tu := fun hm ↦ ht (Set.Ioo_subset_Icc_self hm)
  have ht2 : ¬ (t = tl ∨ t = tu) := by rintro (rfl | rfl) <;> exact ht (by simp [hlt.le])
  simp only [idealPowerWithZeroThrust_def, idealBangOffBangPower_def, ht1, ht2, hpAva, ↓reduceIte,
    sub_zero, one_mul] at h
  rcases lt_or_gt_of_ne hS with hSn | hSp
  · simpa [hSn.not_gt, hSn.ne] using h
  · simpa [hSp] using h

/-- Forced no-thrust window specialization: for $t \in (t_l, t_u)$, `smoothPowerWithZeroThrust`
converges to $0$ along $(\mathcal{N}_>(0)) \times (\mathcal{N}_>(0))$. -/
theorem tendsto_smoothPowerWithZeroThrust_prod_zeroWindow (pMax pAva pAvaMin S : ℝ)
    {tl tu t : ℝ} (hlt : tl < tu) (ht : t ∈ Set.Ioo tl tu) :
    Tendsto (fun q : ℝ × ℝ ↦ smoothPowerWithZeroThrust pMax pAva pAvaMin S tl tu t q.1 q.2)
      ((𝓝[>] 0) ×ˢ (𝓝[>] 0)) (𝓝 0) := by
  have h := tendsto_smoothPowerWithZeroThrust_prod pMax pAva pAvaMin S hlt t
  simpa [idealPowerWithZeroThrust_def, ht] using h

/-- Insufficient available-power specialization: for
$P_{\mathrm{ava}} < P_{\mathrm{ava},\min}$, `smoothPowerWithZeroThrust` converges to $0$ along
$(\mathcal{N}_>(0)) \times (\mathcal{N}_>(0))$. -/
theorem tendsto_smoothPowerWithZeroThrust_prod_noPower (pMax : ℝ)
    {pAva pAvaMin : ℝ} (hpAva : pAva < pAvaMin) (S : ℝ) {tl tu : ℝ} (hlt : tl < tu) (t : ℝ) :
    Tendsto (fun q : ℝ × ℝ ↦ smoothPowerWithZeroThrust pMax pAva pAvaMin S tl tu t q.1 q.2)
      ((𝓝[>] 0) ×ˢ (𝓝[>] 0)) (𝓝 0) := by
  have h := tendsto_smoothPowerWithZeroThrust_prod pMax pAva pAvaMin S hlt t
  simpa [idealPowerWithZeroThrust_def, hpAva.asymm, hpAva.ne] using h

end NoPowerAndZeroThrustWindow

end Papers.arxiv_1910_09109
