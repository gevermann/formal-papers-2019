module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. M. Motamedinezhad, Rahim Kargar, "A note
   on the paper "Tang et al. [Bull Iran Math Soc (2019) doi:10.1007/s41980-019-00262-y]"",
   arXiv:1908.01306, https://arxiv.org/abs/1908.01306. Original paper copyright (c) 2019 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.UnivalentFunctions.Majorization
public import Papers.arxiv_1908_01306.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Majorization Radius for Cosine-Starlike Functions (`arXiv:1908.01306`)

Formalizes the majorization estimates, critical radius $r_1$, and derivative bounds of
Motamedinezhad and Kargar for the cosine-starlike class $\mathbf{S}^*_c$ (`cosStarlike`), under
standard Lean axioms:

- Exact modulus identity and two-sided disc bounds for $\cos$ (`norm_sq_cos`,
  `norm_cos_le_cosh`, `cos_norm_le_norm_cos`, `cos_comp_schwarz_bounds`), together with the
  subordination quotient representation $g(z)/g'(z) = z/\cos(\omega(z))$ and modulus estimate
  $|g(z)/g'(z)| \le |z|/\cos|z|$ for $g \in \mathbf{S}^*_c$
  (`cosStarlike.exists_schwarz_div_deriv_eq`, `cosStarlike.norm_div_deriv_le`,
  `cosStarlike.norm_le_div_cos_mul_norm_deriv`).
- Analysis of the auxiliary function $k(r) = (1 - r^2)\cos r - 2r$ (`cosMajPoly`), its strict
  decrease on $[0, 1]$ (`strictAntiOn_cosMajPoly`), unique root $r_1 \in (0, 1)$ (`cosMajRadius`)
  and characterization as the smallest positive root (`cosMajRadius_isLeast_pos_root`), tight
  rational enclosure $0.391389 < r_1 < 0.391390$ (`cosMajRadius_gt`, `cosMajRadius_lt`), and
  strict inequality $r_1 < \sqrt{2} - 1$ (`cosMajRadius_lt_sqrt_two_sub_one`).
- Nehari's derivative estimate (`nehari_lemma`), the general MacGregor-type majorization bound
  $|f'(z)| \le |g'(z)|$ on $|z| \le r_1$ for all $f$ holomorphic on $\Delta$ majorized by
  $g \in \mathbf{S}^*_c$ (`norm_deriv_le_of_isMajorizedBy_cosStarlike`), the paper's normalized
  statement (`theorem_2_1`), non-identity majorization witness
  (`isMajorizedBy_mul_id_cosStarlikeWitness`), and sharpness of $r_1$ on $(r_1, 1)$
  (`exists_isMajorizedBy_cosStarlike_norm_deriv_gt`).
- Identity specialization (`corollary_2_1`, `norm_deriv_le_one_of_norm_lt_one_cosMajRadius`),
  comparison with Carathéodory–Dieudonné Theorem B (`theorem_B`,
  `exists_radius_mem_Ioo_cosMajRadius_sqrt_two_sub_one`), and rigidity under simultaneous
  first-order normalization (`eqOn_of_isNormalizedAnalytic_of_isMajorizedBy`,
  `eqOn_id_of_corollary_2_1`).

## Main declarations

- `norm_sq_cos`, `norm_cos_le_cosh`, `cos_norm_le_norm_cos_of_norm_le_pi_div_two`,
  `cos_norm_le_norm_cos`, `cos_comp_schwarz_bounds`.
- `cosStarlike.exists_schwarz_div_deriv_eq`, `cosStarlike.norm_div_deriv_le`,
  `cosStarlike.div_norm_deriv_le`, `cosStarlike.norm_le_div_cos_mul_norm_deriv`.
- `cosMajPoly`, `cosMajPoly_def`, `cosMajPoly_apply`, `strictAntiOn_cosMajPoly`,
  `existsUnique_cosMajRoot`, `cosMajRadius`, `cosMajRadius_mem_Ioo`, `cosMajPoly_cosMajRadius`,
  `cosMajRadius_isLeast_pos_root`, `cosMajPoly_nonneg_of_le_cosMajRadius`, `cosMajRadius_gt`,
  `cosMajRadius_lt`, `cosMajRadius_lt_sqrt_two_sub_one`.
- `nehari_lemma`, `norm_deriv_le_of_isMajorizedBy_cosStarlike`, `theorem_2_1`,
  `eqOn_of_isNormalizedAnalytic_of_isMajorizedBy`, `isMajorizedBy_mul_id_cosStarlikeWitness`,
  `not_eqOn_mul_id_cosStarlikeWitness`, `norm_deriv_mul_id_cosStarlikeWitness_le`,
  `exists_isMajorizedBy_cosStarlike_norm_deriv_gt`.
- `corollary_2_1`, `norm_deriv_le_one_of_norm_lt_one_cosMajRadius`, `eqOn_id_of_corollary_2_1`,
  `theorem_B`, `exists_radius_mem_Ioo_cosMajRadius_sqrt_two_sub_one`.

## Source correspondence

In `Tang-MMM-RK.tex` (`arXiv:1908.01306`):

- Section 1, Definition 1.1 and Lemma 1.1: `Complex.IsMajorizedBy`, `nehari_lemma`.
- Section 2, MacGregor majorization recall and Theorem B:
  `Complex.IsMajorizedBy.sup_sphere_norm_deriv_le`, `theorem_B`.
- Section 2, Theorem 2.1 and Eqs. (2.2)–(2.8): `cosMajPoly`, `cosMajRadius`,
  `cosMajRadius_isLeast_pos_root`, `cosMajRadius_gt`, `cosMajRadius_lt`,
  `cos_comp_schwarz_bounds`, `cosStarlike.exists_schwarz_div_deriv_eq`,
  `cosStarlike.norm_div_deriv_le`, `norm_deriv_le_of_isMajorizedBy_cosStarlike`, `theorem_2_1`,
  `exists_isMajorizedBy_cosStarlike_norm_deriv_gt`.
- Section 2, Corollary 2.1 and preceding Theorem B comparison remark:
  `corollary_2_1`, `norm_deriv_le_one_of_norm_lt_one_cosMajRadius`, `eqOn_id_of_corollary_2_1`,
  `cosMajRadius_lt_sqrt_two_sub_one`, `exists_radius_mem_Ioo_cosMajRadius_sqrt_two_sub_one`.

## Formalization Notes

1. In Theorem 2.1 (`Tang-MMM-RK.tex`, lines 129–138), $f$ is stated in the normalized class
   $\mathcal{A}$ ($f(0) = 0, f'(0) = 1$) rather than $\mathcal{H}$. Since $g \in \mathbf{S}^*_c
   \subset \mathcal{A}$ also satisfies $g(0) = 0$ and $g'(0) = 1$, majorization $f = \psi g$ forces
   $\psi(0) = 1$, so $\psi \equiv 1$ and $f \equiv g$ on $\Delta$ by the maximum modulus principle
   (`eqOn_of_isNormalizedAnalytic_of_isMajorizedBy`). The authors' proof in Eqs. (2.3)–(2.8) and
   the subsequent unnumbered displays (lines 191–216) never uses $f(0) = 0$ or $f'(0) = 1$ and
   establishes the genuine majorization inequality for all $f \in \mathcal{H}$
   (`norm_deriv_le_of_isMajorizedBy_cosStarlike`), for which $r_1$ is the exact sharp radius
   (`exists_isMajorizedBy_cosStarlike_norm_deriv_gt`).
2. Immediately before Corollary 2.1 (`Tang-MMM-RK.tex`, line 221), the authors write that letting
   $g(z) = z$ improves the bound $\sqrt{2} - 1$ in Theorem B. In fact
   $0.391389 < r_1 < 0.391390 < 2/5 < \sqrt{2} - 1 \approx 0.414214$
   (`cosMajRadius_lt_sqrt_two_sub_one`, `exists_radius_mem_Ioo_cosMajRadius_sqrt_two_sub_one`), so
   Corollary 2.1 applies on a strictly smaller closed disc than Theorem B, while adding
   $f'(0) = 1$ to $f(0) = 0$ and $|f(z)| < 1$ restricts $f$ to the identity map on $\Delta$ by
   Schwarz's lemma (`eqOn_id_of_corollary_2_1`).
-/

public section

open Filter Metric Set Topology

namespace Papers.arxiv_1908_01306

/-! ### Modulus bounds for $\cos$ and quotient estimates in $\mathbf{S}^*_c$ -/

section CosModulusAndQuotientBounds

/-- Squared modulus identity $|\cos w|^2 = \cos^2(\mathrm{Re}\, w) + \sinh^2(\mathrm{Im}\, w)$
for every $w \in \mathbb{C}$. -/
theorem norm_sq_cos (w : ℂ) :
    ‖Complex.cos w‖ ^ 2 = Real.cos w.re ^ 2 + Real.sinh w.im ^ 2 := by
  have hre : (Complex.cos w).re = Real.cos w.re * Real.cosh w.im := by
    rw [Complex.cos_eq]
    simp [Complex.cos_ofReal_re]
  have him : (Complex.cos w).im = -(Real.sin w.re * Real.sinh w.im) := by
    rw [Complex.cos_eq]
    simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.sinh_ofReal_re]
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]
  calc
    Real.cos w.re * Real.cosh w.im * (Real.cos w.re * Real.cosh w.im) +
        -(Real.sin w.re * Real.sinh w.im) * -(Real.sin w.re * Real.sinh w.im)
      = Real.cos w.re ^ 2 * Real.cosh w.im ^ 2 + Real.sin w.re ^ 2 * Real.sinh w.im ^ 2 := by ring
    _ = Real.cos w.re ^ 2 * (Real.sinh w.im ^ 2 + 1) +
        Real.sin w.re ^ 2 * Real.sinh w.im ^ 2 := by rw [Real.cosh_sq]
    _ = Real.cos w.re ^ 2 + (Real.cos w.re ^ 2 + Real.sin w.re ^ 2) * Real.sinh w.im ^ 2 := by ring
    _ = Real.cos w.re ^ 2 + Real.sinh w.im ^ 2 := by rw [Real.cos_sq_add_sin_sq, one_mul]

/-- Hyperbolic-trigonometric form $|\cos w|^2 = \cosh^2(\mathrm{Im}\, w) - \sin^2(\mathrm{Re}\, w)$
for every $w \in \mathbb{C}$. -/
theorem norm_sq_cos_eq_cosh_sq_sub_sin_sq (w : ℂ) :
    ‖Complex.cos w‖ ^ 2 = Real.cosh w.im ^ 2 - Real.sin w.re ^ 2 := by
  rw [norm_sq_cos, Real.cos_sq', Real.sinh_sq]
  ring

/-- Upper modulus bound $|\cos w| \le \cosh |w|$ valid for all $w \in \mathbb{C}$. -/
theorem norm_cos_le_cosh (w : ℂ) : ‖Complex.cos w‖ ≤ Real.cosh ‖w‖ := by
  have hcosh_le : Real.cosh w.im ≤ Real.cosh ‖w‖ :=
    Real.cosh_le_cosh.mpr ((Complex.abs_im_le_norm w).trans_eq (abs_of_nonneg (norm_nonneg w)).symm)
  have hsq : ‖Complex.cos w‖ ^ 2 ≤ Real.cosh ‖w‖ ^ 2 := by
    calc
      ‖Complex.cos w‖ ^ 2 = Real.cosh w.im ^ 2 - Real.sin w.re ^ 2 :=
        norm_sq_cos_eq_cosh_sq_sub_sin_sq w
      _ ≤ Real.cosh w.im ^ 2 := sub_le_self _ (sq_nonneg _)
      _ ≤ Real.cosh ‖w‖ ^ 2 :=
        pow_le_pow_left₀ (Real.cosh_pos w.im).le hcosh_le 2
  exact (sq_le_sq₀ (norm_nonneg _) (Real.cosh_pos ‖w‖).le).mp hsq

/-- Lower modulus bound $\cos |w| \le |\cos w|$ whenever $|w| \le \pi / 2$. -/
theorem cos_norm_le_norm_cos_of_norm_le_pi_div_two {w : ℂ} (hw : ‖w‖ ≤ Real.pi / 2) :
    Real.cos ‖w‖ ≤ ‖Complex.cos w‖ := by
  have hcos_nn : 0 ≤ Real.cos ‖w‖ :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [norm_nonneg w, Real.pi_div_two_pos], hw⟩
  have hcos_le : Real.cos ‖w‖ ≤ Real.cos w.re := by
    rw [← Real.cos_abs w.re]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg w.re)
      (hw.trans (half_le_self Real.pi_pos.le)) (Complex.abs_re_le_norm w)
  have hsq : Real.cos ‖w‖ ^ 2 ≤ ‖Complex.cos w‖ ^ 2 := by
    calc
      Real.cos ‖w‖ ^ 2 ≤ Real.cos w.re ^ 2 := pow_le_pow_left₀ hcos_nn hcos_le 2
      _ ≤ Real.cos w.re ^ 2 + Real.sinh w.im ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
      _ = ‖Complex.cos w‖ ^ 2 := (norm_sq_cos w).symm
  exact (sq_le_sq₀ hcos_nn (norm_nonneg _)).mp hsq

/-- Lower modulus bound $\cos |w| \le |\cos w|$ on the closed unit disc $|w| \le 1$. -/
theorem cos_norm_le_norm_cos {w : ℂ} (hw : ‖w‖ ≤ 1) : Real.cos ‖w‖ ≤ ‖Complex.cos w‖ :=
  cos_norm_le_norm_cos_of_norm_le_pi_div_two (hw.trans Real.one_le_pi_div_two)

/-- Four-step chain of modulus inequalities for $\cos(\omega(z))$ when $\omega$ is a Schwarz map on
`Metric.ball (0 : ℂ) 1` and $z \in B(0, 1)$:
$\cos |z| \le \cos |\omega(z)| \le |\cos(\omega(z))| \le \cosh |\omega(z)| \le \cosh |z|$. -/
theorem cos_comp_schwarz_bounds {ω : ℂ → ℂ} (hω : Complex.IsSchwarzMap ω) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    Real.cos ‖z‖ ≤ Real.cos ‖ω z‖ ∧
      Real.cos ‖ω z‖ ≤ ‖Complex.cos (ω z)‖ ∧
      ‖Complex.cos (ω z)‖ ≤ Real.cosh ‖ω z‖ ∧
      Real.cosh ‖ω z‖ ≤ Real.cosh ‖z‖ := by
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hωz_le : ‖ω z‖ ≤ ‖z‖ := hω.norm_le_norm hz
  refine ⟨?_, ?_, norm_cos_le_cosh (ω z), ?_⟩
  · exact Real.cos_le_cos_of_nonneg_of_le_pi (norm_nonneg _)
      (hz_lt.le.trans (by linarith [Real.two_le_pi])) hωz_le
  · exact cos_norm_le_norm_cos (hωz_le.trans hz_lt.le)
  · rw [Real.cosh_le_cosh, abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)]
    exact hωz_le

/-- Every cosine-starlike function $g \in \mathbf{S}^*_c$ admits a Schwarz map $\omega$ such that
$g(z) / g'(z) = z / \cos(\omega(z))$ for all $z \in B(0, 1)$. -/
theorem cosStarlike.exists_schwarz_div_deriv_eq {g : ℂ → ℂ} (hg : cosStarlike g) :
    ∃ ω : ℂ → ℂ, Complex.IsSchwarzMap ω ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, g z / deriv g z = z / Complex.cos (ω z) := by
  obtain ⟨ω, hω, hsub⟩ := Complex.isSubordinate_iff.mp hg.isSubordinate
  refine ⟨ω, hω, fun z hz ↦ ?_⟩
  have hd_ne : dslope g 0 z ≠ 0 := hg.dslope_ne_zero hz
  have hlog : deriv g z / dslope g 0 z = Complex.cos (ω z) :=
    (hg.isSchlicht.logDerivNormalized_eq_deriv_div_dslope hz).symm.trans (hsub hz)
  have hderiv : deriv g z = Complex.cos (ω z) * dslope g 0 z :=
    (div_eq_iff hd_ne).mp hlog
  rw [hg.isNormalizedAnalytic.eq_mul_dslope z, hderiv, mul_div_mul_right _ _ hd_ne]

/-- For every $g \in \mathbf{S}^*_c$ and $z \in B(0, 1)$, $|g(z) / g'(z)| \le |z| / \cos |z|$. -/
theorem cosStarlike.norm_div_deriv_le {g : ℂ → ℂ} (hg : cosStarlike g) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖g z / deriv g z‖ ≤ ‖z‖ / Real.cos ‖z‖ := by
  obtain ⟨ω, hω, hquot⟩ := hg.exists_schwarz_div_deriv_eq
  obtain ⟨h1, h2, -, -⟩ := cos_comp_schwarz_bounds hω hz
  have hz_le : |‖z‖| ≤ 1 := by
    rw [abs_of_nonneg (norm_nonneg z)]
    exact (mem_ball_zero_iff.mp hz).le
  have hcos_pos : 0 < Real.cos ‖z‖ := Real.cos_pos_of_le_one hz_le
  rw [hquot z hz, norm_div]
  exact div_le_div_of_nonneg_left (norm_nonneg z) hcos_pos (h1.trans h2)

/-- Quotient-of-norms form $|g(z)| / |g'(z)| \le |z| / \cos |z|$ for $g \in \mathbf{S}^*_c$ and
$z \in B(0, 1)$. -/
theorem cosStarlike.div_norm_deriv_le {g : ℂ → ℂ} (hg : cosStarlike g) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖g z‖ / ‖deriv g z‖ ≤ ‖z‖ / Real.cos ‖z‖ := by
  simpa only [norm_div] using hg.norm_div_deriv_le hz

/-- Multiplicative modulus estimate $|g(z)| \le (|z| / \cos |z|) |g'(z)|$ for $g \in \mathbf{S}^*_c$
and $z \in B(0, 1)$. -/
theorem cosStarlike.norm_le_div_cos_mul_norm_deriv {g : ℂ → ℂ} (hg : cosStarlike g) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖g z‖ ≤ (‖z‖ / Real.cos ‖z‖) * ‖deriv g z‖ := by
  have hd_pos : 0 < ‖deriv g z‖ := norm_pos_iff.mpr (hg.deriv_ne_zero hz)
  exact (div_le_iff₀ hd_pos).mp (hg.div_norm_deriv_le hz)

end CosModulusAndQuotientBounds

/-! ### Critical function $k(r) = (1 - r^2)\cos r - 2r$ and smallest positive root $r_1$ -/

section CriticalEquationAndRadius

/-- Auxiliary critical function $k(r) = (1 - r^2)\cos r - 2r$ governing the majorization radius of
$\mathbf{S}^*_c$. -/
noncomputable def cosMajPoly (r : ℝ) : ℝ :=
  (1 - r ^ 2) * Real.cos r - 2 * r

/-- Explicit function-level formula for `cosMajPoly`. -/
theorem cosMajPoly_def : cosMajPoly = fun r : ℝ ↦ (1 - r ^ 2) * Real.cos r - 2 * r := by
  ext r
  rw [cosMajPoly]

/-- Pointwise evaluation formula for `cosMajPoly`. -/
@[simp, grind =]
theorem cosMajPoly_apply (r : ℝ) : cosMajPoly r = (1 - r ^ 2) * Real.cos r - 2 * r := by
  rw [cosMajPoly]

/-- At $r = 0$, `cosMajPoly 0 = 1`. -/
theorem cosMajPoly_zero : cosMajPoly 0 = 1 := by simp

/-- At $r = 1$, `cosMajPoly 1 = -2`. -/
theorem cosMajPoly_one : cosMajPoly 1 = -2 := by simp

/-- `cosMajPoly` is continuous on $\mathbb{R}$. -/
theorem continuous_cosMajPoly : Continuous cosMajPoly := by
  rw [cosMajPoly_def]
  fun_prop

/-- Derivative formula $k'(r) = -2r\cos r - (1 - r^2)\sin r - 2$ for `cosMajPoly`. -/
theorem hasDerivAt_cosMajPoly (r : ℝ) :
    HasDerivAt cosMajPoly (-2 * r * Real.cos r - (1 - r ^ 2) * Real.sin r - 2) r := by
  have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x ^ 2) (-(2 * r)) r := by
    simpa using (hasDerivAt_pow 2 r).const_sub (1 : ℝ)
  have h2 : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 r := by
    simpa using (hasDerivAt_id r).const_mul (2 : ℝ)
  rw [cosMajPoly_def]
  exact ((h1.mul (Real.hasDerivAt_cos r)).sub h2).congr_deriv (by ring)

/-- `cosMajPoly` is strictly decreasing on $[0, 1]$. -/
theorem strictAntiOn_cosMajPoly : StrictAntiOn cosMajPoly (Set.Icc 0 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 1) continuous_cosMajPoly.continuousOn fun r hr ↦ ?_
  rw [interior_Icc] at hr
  rw [(hasDerivAt_cosMajPoly r).deriv]
  have hr_abs : |r| ≤ 1 := by
    rw [abs_of_pos hr.1]
    exact hr.2.le
  have hcos : 0 < Real.cos r := Real.cos_pos_of_le_one hr_abs
  have hsin : 0 < Real.sin r := Real.sin_pos_of_pos_of_le_one hr.1 hr.2.le
  have h1r : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
  nlinarith [mul_pos hr.1 hcos, mul_pos h1r hsin]

/-- There exists a unique root of `cosMajPoly` in the open unit interval $(0, 1)$. -/
theorem existsUnique_cosMajRoot : ∃! r : ℝ, r ∈ Set.Ioo 0 1 ∧ cosMajPoly r = 0 := by
  have hivt : (0 : ℝ) ∈ cosMajPoly '' Set.Icc 0 1 := by
    refine intermediate_value_Icc' zero_le_one continuous_cosMajPoly.continuousOn ?_
    rw [cosMajPoly_one, cosMajPoly_zero]
    exact ⟨by norm_num, by norm_num⟩
  obtain ⟨r, hr_mem, hr_zero⟩ := hivt
  have hr0 : r ≠ 0 := by
    intro h0
    subst h0
    norm_num at hr_zero
  have hr1 : r ≠ 1 := by
    intro h1
    subst h1
    norm_num at hr_zero
  have hr_oo : r ∈ Set.Ioo 0 1 :=
    ⟨ lt_of_le_of_ne hr_mem.1 (Ne.symm hr0), lt_of_le_of_ne hr_mem.2 hr1 ⟩
  refine ⟨r, ⟨hr_oo, hr_zero⟩, fun s ⟨hs_oo, hs_zero⟩ ↦ ?_⟩
  exact strictAntiOn_cosMajPoly.injOn (Ioo_subset_Icc_self hs_oo) (Ioo_subset_Icc_self hr_oo)
    (hs_zero.trans hr_zero.symm)

/-- The critical majorization radius $r_1 \in (0, 1)$ for the cosine-starlike class
$\mathbf{S}^*_c$, defined as the unique root of $(1 - r^2)\cos r - 2r = 0$ in $(0, 1)$. -/
noncomputable def cosMajRadius : ℝ :=
  Classical.choose existsUnique_cosMajRoot.exists

/-- Definitional formula for `cosMajRadius`. -/
theorem cosMajRadius_def : cosMajRadius = Classical.choose existsUnique_cosMajRoot.exists := by
  rw [cosMajRadius]

/-- `cosMajRadius` lies in the open interval $(0, 1)$. -/
theorem cosMajRadius_mem_Ioo : cosMajRadius ∈ Set.Ioo 0 1 :=
  (Classical.choose_spec existsUnique_cosMajRoot.exists).1

/-- `cosMajRadius` is strictly positive. -/
theorem cosMajRadius_pos : 0 < cosMajRadius := cosMajRadius_mem_Ioo.1

/-- `cosMajRadius` is strictly less than $1$. -/
theorem cosMajRadius_lt_one : cosMajRadius < 1 := cosMajRadius_mem_Ioo.2

/-- `cosMajRadius` is a root of `cosMajPoly`. -/
theorem cosMajPoly_cosMajRadius : cosMajPoly cosMajRadius = 0 :=
  (Classical.choose_spec existsUnique_cosMajRoot.exists).2

/-- Uniqueness of `cosMajRadius` among roots of `cosMajPoly` in $(0, 1)$. -/
theorem cosMajRadius_eq_of_mem_Ioo_of_eq_zero {r : ℝ} (hr : r ∈ Set.Ioo 0 1)
    (h0 : cosMajPoly r = 0) : r = cosMajRadius :=
  existsUnique_cosMajRoot.unique ⟨hr, h0⟩ ⟨cosMajRadius_mem_Ioo, cosMajPoly_cosMajRadius⟩

/-- `cosMajRadius` is the smallest positive root of $(1 - r^2)\cos r - 2r = 0$ over all
$r \in (0, \infty)$. -/
theorem cosMajRadius_isLeast_pos_root :
    IsLeast {r : ℝ | 0 < r ∧ cosMajPoly r = 0} cosMajRadius := by
  refine ⟨⟨cosMajRadius_pos, cosMajPoly_cosMajRadius⟩, fun r ⟨hr_pos, hr_zero⟩ ↦ ?_⟩
  rcases lt_or_ge r 1 with hr_lt | hr_ge
  · exact (cosMajRadius_eq_of_mem_Ioo_of_eq_zero ⟨hr_pos, hr_lt⟩ hr_zero).ge
  · exact cosMajRadius_lt_one.le.trans hr_ge

/-- On $[0, \mathrm{cosMajRadius}]$, `cosMajPoly` is nonnegative. -/
theorem cosMajPoly_nonneg_of_le_cosMajRadius {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ cosMajRadius) :
    0 ≤ cosMajPoly r := by
  have hr_cc : r ∈ Set.Icc 0 1 := ⟨hr0, hr.trans cosMajRadius_lt_one.le⟩
  have hc_cc : cosMajRadius ∈ Set.Icc 0 1 := Ioo_subset_Icc_self cosMajRadius_mem_Ioo
  rw [← cosMajPoly_cosMajRadius]
  exact strictAntiOn_cosMajPoly.antitoneOn hr_cc hc_cc hr

/-- On $(\mathrm{cosMajRadius}, 1]$, `cosMajPoly` is strictly negative. -/
theorem cosMajPoly_neg_of_cosMajRadius_lt {r : ℝ} (hr : cosMajRadius < r) (hr1 : r ≤ 1) :
    cosMajPoly r < 0 := by
  have hr_cc : r ∈ Set.Icc 0 1 := ⟨(cosMajRadius_pos.trans hr).le, hr1⟩
  have hc_cc : cosMajRadius ∈ Set.Icc 0 1 := Ioo_subset_Icc_self cosMajRadius_mem_Ioo
  rw [← cosMajPoly_cosMajRadius]
  exact strictAntiOn_cosMajPoly hc_cc hr_cc hr

/-- For $r \in [0, 1]$, `0 ≤ cosMajPoly r` holds if and only if `r ≤ cosMajRadius`. -/
theorem cosMajPoly_nonneg_iff_of_mem_Icc {r : ℝ} (hr : r ∈ Set.Icc 0 1) :
    0 ≤ cosMajPoly r ↔ r ≤ cosMajRadius :=
  ⟨fun hnn ↦ le_of_not_gt fun hgt ↦ (cosMajPoly_neg_of_cosMajRadius_lt hgt hr.2).not_ge hnn,
    cosMajPoly_nonneg_of_le_cosMajRadius hr.1⟩

private lemma apply_zero_le_of_hasDerivAt_nonneg {f f' : ℝ → ℝ}
    (hdf : ∀ t : ℝ, HasDerivAt f (f' t) t) (hnn : ∀ t : ℝ, 0 ≤ t → 0 ≤ f' t)
    {x : ℝ} (hx : 0 ≤ x) : f 0 ≤ f x := by
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun t _ ↦ (hdf t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hdf t).differentiableAt.differentiableWithinAt) fun t ht ↦ by
        rw [interior_Ici] at ht
        rw [(hdf t).deriv]
        exact hnn t ht.le
  exact hmono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hx hx

private lemma hasDerivAt_pow_div (n : ℕ) (c t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ s ^ n / c) ((n : ℝ) * t ^ (n - 1) / c) t :=
  (hasDerivAt_pow n t).div_const c

private lemma cos_le_taylor_four {x : ℝ} (hx : 0 ≤ x) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have h0 := apply_zero_le_of_hasDerivAt_nonneg
    (f := fun t ↦ 1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t)
    (f' := fun t ↦ Real.sin t - (t - t ^ 3 / 6))
    (fun t ↦ (((((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_pow_div 2 2 t)).add
      (hasDerivAt_pow_div 4 24 t)).sub (Real.hasDerivAt_cos t)).congr_deriv (by norm_num; ring)))
    (fun _ ht ↦ by linarith [Real.sin_ge_sub_cube ht]) hx
  linarith [Real.cos_zero]

private lemma sin_le_taylor_five {x : ℝ} (hx : 0 ≤ x) :
    Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  have h0 := apply_zero_le_of_hasDerivAt_nonneg
    (f := fun t ↦ t - t ^ 3 / 6 + t ^ 5 / 120 - Real.sin t)
    (f' := fun t ↦ 1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t)
    (fun t ↦ (((((hasDerivAt_id t).sub (hasDerivAt_pow_div 3 6 t)).add
      (hasDerivAt_pow_div 5 120 t)).sub (Real.hasDerivAt_sin t)).congr_deriv (by norm_num; ring)))
    (fun _ ht ↦ by linarith [cos_le_taylor_four ht]) hx
  linarith [Real.sin_zero]

private lemma taylor_six_le_cos {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ Real.cos x := by
  have h0 := apply_zero_le_of_hasDerivAt_nonneg
    (f := fun t ↦ Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720))
    (f' := fun t ↦ t - t ^ 3 / 6 + t ^ 5 / 120 - Real.sin t)
    (fun t ↦ ((Real.hasDerivAt_cos t).sub
      ((((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_pow_div 2 2 t)).add
        (hasDerivAt_pow_div 4 24 t)).sub (hasDerivAt_pow_div 6 720 t))
      |>.congr_deriv (by norm_num; ring)))
    (fun _ ht ↦ by linarith [sin_le_taylor_five ht]) hx
  linarith [Real.cos_zero]

private lemma taylor_seven_le_sin {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 ≤ Real.sin x := by
  have h0 := apply_zero_le_of_hasDerivAt_nonneg
    (f := fun t ↦ Real.sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040))
    (f' := fun t ↦ Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720))
    (fun t ↦ ((Real.hasDerivAt_sin t).sub
      ((((hasDerivAt_id t).sub (hasDerivAt_pow_div 3 6 t)).add
        (hasDerivAt_pow_div 5 120 t)).sub (hasDerivAt_pow_div 7 5040 t))
      |>.congr_deriv (by norm_num; ring)))
    (fun _ ht ↦ by linarith [taylor_six_le_cos ht]) hx
  linarith [Real.sin_zero]

private lemma cos_le_taylor_eight {x : ℝ} (hx : 0 ≤ x) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 := by
  have h0 := apply_zero_le_of_hasDerivAt_nonneg
    (f := fun t ↦ 1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 - Real.cos t)
    (f' := fun t ↦ Real.sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040))
    (fun t ↦ (((((((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_pow_div 2 2 t)).add
      (hasDerivAt_pow_div 4 24 t)).sub (hasDerivAt_pow_div 6 720 t)).add
      (hasDerivAt_pow_div 8 40320 t)).sub (Real.hasDerivAt_cos t))
      |>.congr_deriv (by norm_num; ring)))
    (fun _ ht ↦ by linarith [taylor_seven_le_sin ht]) hx
  linarith [Real.cos_zero]

/-- Certified six-decimal lower bound `0.391389 < cosMajRadius`. -/
theorem cosMajRadius_gt : (391389 / 1000000 : ℝ) < cosMajRadius := by
  let r₀ : ℝ := 391389 / 1000000
  have hr₀_cc : r₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num [r₀], by norm_num [r₀]⟩
  have hc_cc : cosMajRadius ∈ Set.Icc (0 : ℝ) 1 := Ioo_subset_Icc_self cosMajRadius_mem_Ioo
  have hcos : 1 - r₀ ^ 2 / 2 + r₀ ^ 4 / 24 - r₀ ^ 6 / 720 ≤ Real.cos r₀ :=
    taylor_six_le_cos hr₀_cc.1
  have h1r : 0 < 1 - r₀ ^ 2 := by norm_num [r₀]
  have hpos : 0 < cosMajPoly r₀ := by
    rw [cosMajPoly_apply]
    have hmul := mul_le_mul_of_nonneg_left hcos h1r.le
    have hval : 0 < (1 - r₀ ^ 2) * (1 - r₀ ^ 2 / 2 + r₀ ^ 4 / 24 - r₀ ^ 6 / 720) - 2 * r₀ := by
      norm_num [r₀]
    exact hval.trans_le (sub_le_sub_right hmul _)
  exact lt_of_not_ge fun hge ↦
    hpos.not_ge ((strictAntiOn_cosMajPoly.antitoneOn hc_cc hr₀_cc hge).trans_eq
      cosMajPoly_cosMajRadius)

/-- Certified six-decimal upper bound `cosMajRadius < 0.391390`. -/
theorem cosMajRadius_lt : cosMajRadius < (391390 / 1000000 : ℝ) := by
  let r₁ : ℝ := 391390 / 1000000
  have hr₁_cc : r₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num [r₁], by norm_num [r₁]⟩
  have hc_cc : cosMajRadius ∈ Set.Icc (0 : ℝ) 1 := Ioo_subset_Icc_self cosMajRadius_mem_Ioo
  have hcos : Real.cos r₁ ≤ 1 - r₁ ^ 2 / 2 + r₁ ^ 4 / 24 - r₁ ^ 6 / 720 + r₁ ^ 8 / 40320 :=
    cos_le_taylor_eight hr₁_cc.1
  have h1r : 0 < 1 - r₁ ^ 2 := by norm_num [r₁]
  have hneg : cosMajPoly r₁ < 0 := by
    rw [cosMajPoly_apply]
    have hmul := mul_le_mul_of_nonneg_left hcos h1r.le
    have hval : (1 - r₁ ^ 2) *
        (1 - r₁ ^ 2 / 2 + r₁ ^ 4 / 24 - r₁ ^ 6 / 720 + r₁ ^ 8 / 40320) - 2 * r₁ < 0 := by
      norm_num [r₁]
    exact (sub_le_sub_right hmul _).trans_lt hval
  exact lt_of_not_ge fun hle ↦
    hneg.not_ge (cosMajPoly_cosMajRadius.symm.trans_le
      (strictAntiOn_cosMajPoly.antitoneOn hr₁_cc hc_cc hle))

/-- The cosine-starlike majorization radius `cosMajRadius` is strictly smaller than the
MacGregor–Carathéodory–Dieudonné critical radius `Real.sqrt 2 - 1`. -/
theorem cosMajRadius_lt_sqrt_two_sub_one : cosMajRadius < Real.sqrt 2 - 1 := by
  let s : ℝ := Real.sqrt 2 - 1
  have hs_pos : 0 < s := by
    have h1 : (1 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
    dsimp only [s]
    linarith
  have hs_lt_one : s < 1 := by
    have h2 : Real.sqrt 2 < 2 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    dsimp only [s]
    linarith
  have hs_quad : 1 - s ^ 2 = 2 * s := by
    have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    dsimp only [s]
    linear_combination -hsq
  have hcos_ne : Real.cos s ≠ 1 := by
    intro h1
    have hs0 := (Real.cos_eq_one_iff_of_lt_of_lt
      (by linarith [Real.two_pi_pos]) (by linarith [Real.two_le_pi])).mp h1
    exact hs_pos.ne' hs0
  have hcos_lt : Real.cos s < 1 := lt_of_le_of_ne (Real.cos_le_one s) hcos_ne
  have hneg : cosMajPoly s < 0 := by
    rw [cosMajPoly_apply, hs_quad]
    nlinarith
  have hs_cc : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs_pos.le, hs_lt_one.le⟩
  have hc_cc : cosMajRadius ∈ Set.Icc (0 : ℝ) 1 := Ioo_subset_Icc_self cosMajRadius_mem_Ioo
  exact lt_of_not_ge fun hle ↦
    hneg.not_ge (cosMajPoly_cosMajRadius.symm.trans_le
      (strictAntiOn_cosMajPoly.antitoneOn hs_cc hc_cc hle))

end CriticalEquationAndRadius

/-! ### Nehari estimate, majorization derivative bound for $\mathbf{S}^*_c$, and sharpness -/

section MainMajorizationTheorem

/-- **Nehari's derivative estimate** on the open unit disc: if $\psi$ is holomorphic on $B(0, 1)$
with $|\psi(z)| \le 1$ on $B(0, 1)$, then $|\psi'(z)| \le (1 - |\psi(z)|^2)/(1 - |z|^2)$ for every
$z \in B(0, 1)$. -/
theorem nehari_lemma {ψ : ℂ → ℂ} (hψ : DifferentiableOn ℂ ψ (Metric.ball 0 1))
    (hnorm : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖ψ z‖ ≤ 1) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖deriv ψ z‖ ≤ (1 - ‖ψ z‖ ^ 2) / (1 - ‖z‖ ^ 2) :=
  (Complex.isDiskSchur_iff.mpr ⟨hψ, hnorm⟩).norm_deriv_le hz

/-- **Majorization derivative theorem for cosine-starlike functions** (general holomorphic form): if
$g \in \mathbf{S}^*_c$ and $f$ is majorized by $g$ on $B(0, 1)$ (`Complex.IsMajorizedBy f g`), then
$|f'(z)| \le |g'(z)|$ for every $z \in \mathbb{C}$ with $|z| \le \mathrm{cosMajRadius}$. -/
theorem norm_deriv_le_of_isMajorizedBy_cosStarlike {f g : ℂ → ℂ} (hg : cosStarlike g)
    (hmaj : Complex.IsMajorizedBy f g) {z : ℂ} (hz : ‖z‖ ≤ cosMajRadius) :
    ‖deriv f z‖ ≤ ‖deriv g z‖ := by
  let r : ℝ := ‖z‖
  have hr0 : 0 ≤ r := norm_nonneg z
  have hr_lt_one : r < 1 := hz.trans_lt cosMajRadius_lt_one
  have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hr_lt_one
  obtain ⟨ψ, hψ, -, hnehari⟩ := hmaj.exists_isDiskSchur_deriv_bound
  have hstep1 := hnehari z hz_ball
  let β : ℝ := ‖ψ z‖
  have hβ0 : 0 ≤ β := norm_nonneg (ψ z)
  have hβ1 : β ≤ 1 := hψ.norm_le_one hz_ball
  have h1r_pos : 0 < 1 - r ^ 2 := by nlinarith
  have hcos_pos : 0 < Real.cos r := by
    refine Real.cos_pos_of_le_one ?_
    rw [abs_of_nonneg hr0]
    exact hr_lt_one.le
  have hquot : ‖g z‖ ≤ (r / Real.cos r) * ‖deriv g z‖ :=
    hg.norm_le_div_cos_mul_norm_deriv hz_ball
  have hcoef_nn : 0 ≤ (1 - β ^ 2) / (1 - r ^ 2) :=
    div_nonneg (by nlinarith) h1r_pos.le
  have hstep2 : ‖deriv f z‖ ≤
      (((1 - β ^ 2) / (1 - r ^ 2)) * (r / Real.cos r) + β) * ‖deriv g z‖ := by
    have hmul := mul_le_mul_of_nonneg_left hquot hcoef_nn
    linarith [hstep1]
  have hk_nn : 0 ≤ cosMajPoly r := cosMajPoly_nonneg_of_le_cosMajRadius hr0 hz
  have hden_pos : 0 < (1 - r ^ 2) * Real.cos r := mul_pos h1r_pos hcos_pos
  have hnum_le : (1 - β ^ 2) * r + β * ((1 - r ^ 2) * Real.cos r) ≤
      (1 - r ^ 2) * Real.cos r := by
    have hfac : (1 - r ^ 2) * Real.cos r -
        ((1 - β ^ 2) * r + β * ((1 - r ^ 2) * Real.cos r)) =
        (1 - β) * ((1 - r ^ 2) * Real.cos r - (1 + β) * r) := by ring
    have h2 : 0 ≤ (1 - r ^ 2) * Real.cos r - (1 + β) * r := by
      rw [cosMajPoly_apply] at hk_nn
      nlinarith
    have hprod : 0 ≤ (1 - β) * ((1 - r ^ 2) * Real.cos r - (1 + β) * r) :=
      mul_nonneg (by linarith) h2
    linarith
  have hmult_le : ((1 - β ^ 2) / (1 - r ^ 2)) * (r / Real.cos r) + β ≤ 1 := by
    rw [div_mul_div_comm, div_add' _ _ _ hden_pos.ne', div_le_one hden_pos]
    exact hnum_le
  exact hstep2.trans ((mul_le_mul_of_nonneg_right hmult_le (norm_nonneg _)).trans_eq (one_mul _))

/-- **Motamedinezhad and Kargar's majorization theorem** for $\mathbf{S}^*_c$: if
$f \in \mathcal{A}$ (`Complex.IsNormalizedAnalytic f`), $g \in \mathbf{S}^*_c$ (`cosStarlike g`),
and $f$ is majorized by $g$ on $B(0, 1)$, then $|f'(z)| \le |g'(z)|$ for all $|z| \le r_1$, where
$r_1$ is the smallest positive root of $(1 - r^2)\cos r - 2r = 0$. -/
theorem theorem_2_1 {f g : ℂ → ℂ} (hf : Complex.IsNormalizedAnalytic f) (hg : cosStarlike g)
    (hmaj : ∃ ψ : ℂ → ℂ, DifferentiableOn ℂ ψ (Metric.ball 0 1) ∧
      (∀ w ∈ Metric.ball (0 : ℂ) 1, ‖ψ w‖ ≤ 1) ∧
      Set.EqOn f (fun w ↦ ψ w * g w) (Metric.ball 0 1))
    {r₁ : ℝ} (hr₁ : IsLeast {r : ℝ | 0 < r ∧ (1 - r ^ 2) * Real.cos r - 2 * r = 0} r₁)
    {z : ℂ} (hz : ‖z‖ ≤ r₁) :
    ‖deriv f z‖ ≤ ‖deriv g z‖ := by
  obtain ⟨ψ, hψ_diff, hψ_norm, heq⟩ := hmaj
  have hfg : Complex.IsMajorizedBy f g :=
    Complex.isMajorizedBy_iff.mpr
      ⟨hf.differentiableOn, hg.isNormalizedAnalytic.differentiableOn,
        ψ, Complex.isDiskSchur_iff.mpr ⟨hψ_diff, hψ_norm⟩, heq⟩
  have hr₁_eq : r₁ = cosMajRadius := by
    have hr₁' : IsLeast {r : ℝ | 0 < r ∧ cosMajPoly r = 0} r₁ := by
      simpa only [cosMajPoly_apply] using hr₁
    exact hr₁'.unique cosMajRadius_isLeast_pos_root
  exact norm_deriv_le_of_isMajorizedBy_cosStarlike hg hfg (hz.trans_eq hr₁_eq)

/-- Maximum-modulus rigidity for normalized analytic functions: if both $f$ and $g$ belong to
`Complex.IsNormalizedAnalytic` and `Complex.IsMajorizedBy f g`, then $f$ and $g$ agree throughout
`Metric.ball (0 : ℂ) 1`. -/
theorem eqOn_of_isNormalizedAnalytic_of_isMajorizedBy {f g : ℂ → ℂ}
    (hf : Complex.IsNormalizedAnalytic f) (hg : Complex.IsNormalizedAnalytic g)
    (hmaj : Complex.IsMajorizedBy f g) :
    Set.EqOn f g (Metric.ball 0 1) := by
  obtain ⟨-, -, ψ, hψ, heq⟩ := Complex.isMajorizedBy_iff.mp hmaj
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hopen0 : Metric.ball (0 : ℂ) 1 ∈ 𝓝 (0 : ℂ) := isOpen_ball.mem_nhds h0
  have hψd : HasDerivAt ψ (deriv ψ 0) 0 :=
    (hψ.differentiableOn.differentiableAt hopen0).hasDerivAt
  have hgd : HasDerivAt g (deriv g 0) 0 :=
    (hg.differentiableOn.differentiableAt hopen0).hasDerivAt
  have hfd_eq : deriv f 0 = deriv ψ 0 * g 0 + ψ 0 * deriv g 0 :=
    (heq.eventuallyEq_of_mem hopen0).deriv_eq.trans (hψd.mul hgd).deriv
  rw [hf.deriv_zero, hg.map_zero, hg.deriv_zero, mul_zero, zero_add, mul_one] at hfd_eq
  have hψ0 : ψ 0 = 1 := hfd_eq.symm
  have hconst : Set.EqOn ψ (Function.const ℂ 1) (Metric.ball 0 1) := by
    rw [← hψ0]
    exact hψ.eqOn_const_of_norm_eq_one h0 (by rw [hψ0, norm_one])
  intro z hz
  rw [heq hz]
  dsimp only
  rw [hconst hz, Function.const_apply, one_mul]

/-- Non-identity majorization witness: `z ↦ z * cosStarlikeWitness z` is majorized by
`cosStarlikeWitness` on `Metric.ball (0 : ℂ) 1`. -/
theorem isMajorizedBy_mul_id_cosStarlikeWitness :
    Complex.IsMajorizedBy (fun z ↦ z * cosStarlikeWitness z) cosStarlikeWitness :=
  Complex.IsMajorizedBy.of_isDiskSchur_mul Complex.isDiskSchur_id
    differentiable_cosStarlikeWitness.differentiableOn

/-- `z ↦ z * cosStarlikeWitness z` does not coincide with `cosStarlikeWitness` on
`Metric.ball (0 : ℂ) 1`. -/
theorem not_eqOn_mul_id_cosStarlikeWitness :
    ¬ Set.EqOn (fun z ↦ z * cosStarlikeWitness z) cosStarlikeWitness (Metric.ball 0 1) := by
  intro heq
  have hz : (1 / 2 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]
    norm_num
  have hval := heq hz
  dsimp only at hval
  have hg_ne : cosStarlikeWitness (1 / 2 : ℂ) ≠ 0 := by
    rw [cosStarlikeWitness_apply]
    exact mul_ne_zero (by norm_num) (Complex.exp_ne_zero _)
  have h12 : (1 / 2 : ℂ) = 1 := mul_right_cancel₀ hg_ne (hval.trans (one_mul _).symm)
  norm_num at h12

/-- Concrete non-trivial instantiation of `norm_deriv_le_of_isMajorizedBy_cosStarlike` on the
genuinely distinct majorized pair `(fun w ↦ w * cosStarlikeWitness w, cosStarlikeWitness)`. -/
theorem norm_deriv_mul_id_cosStarlikeWitness_le {z : ℂ} (hz : ‖z‖ ≤ cosMajRadius) :
    ‖deriv (fun w ↦ w * cosStarlikeWitness w) z‖ ≤ ‖deriv cosStarlikeWitness z‖ :=
  norm_deriv_le_of_isMajorizedBy_cosStarlike cosStarlike_cosStarlikeWitness
    isMajorizedBy_mul_id_cosStarlikeWitness hz

/-- **Sharpness of `cosMajRadius` for the cosine-starlike class $\mathbf{S}^*_c$.** For every real
radius $r \in (\mathrm{cosMajRadius}, 1)$, there exists a holomorphic function $f$ on $B(0, 1)$
with $f(0) = 0$ majorized by `cosStarlikeWitness` $\in \mathbf{S}^*_c$ such that
$|g'(r)| < |f'(r)|$ for $g = \mathrm{cosStarlikeWitness}$. -/
theorem exists_isMajorizedBy_cosStarlike_norm_deriv_gt {r : ℝ} (hr_lo : cosMajRadius < r)
    (hr_hi : r < 1) :
    ∃ f : ℂ → ℂ, f 0 = 0 ∧ Complex.IsMajorizedBy f cosStarlikeWitness ∧
      ‖deriv cosStarlikeWitness (r : ℂ)‖ < ‖deriv f (r : ℂ)‖ := by
  have hr_pos : 0 < r := cosMajRadius_pos.trans hr_lo
  have hq_pos : 0 < -cosMajPoly r := neg_pos.mpr (cosMajPoly_neg_of_cosMajRadius_lt hr_lo hr_hi.le)
  let δ : ℝ := min (1 / 2) (-cosMajPoly r / 2)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (half_pos hq_pos)
  have hδ_le_half : δ ≤ 1 / 2 := min_le_left _ _
  have hδ_le_q : δ ≤ -cosMajPoly r / 2 := min_le_right _ _
  let a : ℝ := 1 - δ
  have ha_cc : a ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have ha_pos : 0 < a := by linarith
  have hψ : Complex.IsDiskSchur (Complex.diskMoebiusAdd a) :=
    Complex.isDiskSchur_diskMoebiusAdd ha_cc
  let g : ℂ → ℂ := cosStarlikeWitness
  let f : ℂ → ℂ := fun z ↦ Complex.diskMoebiusAdd a z * g z
  have hf0 : f 0 = 0 := by simp [f, g]
  have hmaj : Complex.IsMajorizedBy f g :=
    Complex.IsMajorizedBy.of_isDiskSchur_mul hψ differentiable_cosStarlikeWitness.differentiableOn
  have hr_mem : (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
    exact hr_hi
  have har_pos : 0 < 1 + a * r := by positivity
  have hden_ne : 1 + (a : ℂ) * (r : ℂ) ≠ 0 := by exact_mod_cast har_pos.ne'
  have hcos_pos : 0 < Real.cos r := by
    refine Real.cos_pos_of_le_one ?_
    rw [abs_of_pos hr_pos]
    exact hr_hi.le
  have hcos_c_ne : Complex.cos (r : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_cos]
    exact Complex.ofReal_ne_zero.mpr hcos_pos.ne'
  have hg_star : cosStarlike g := cosStarlike_cosStarlikeWitness
  have hd_ne : dslope g 0 (r : ℂ) ≠ 0 := hg_star.dslope_ne_zero hr_mem
  have hlog : deriv g (r : ℂ) / dslope g 0 (r : ℂ) = Complex.cos (r : ℂ) :=
    (hg_star.isSchlicht.logDerivNormalized_eq_deriv_div_dslope hr_mem).symm.trans
      (logDerivNormalized_cosStarlikeWitness (r : ℂ))
  have hg_eq : g (r : ℂ) = ((r / Real.cos r : ℝ) : ℂ) * deriv g (r : ℂ) := by
    have hd_eq : deriv g (r : ℂ) = Complex.cos (r : ℂ) * dslope g 0 (r : ℂ) :=
      (div_eq_iff hd_ne).mp hlog
    rw [hg_star.isNormalizedAnalytic.eq_mul_dslope (r : ℂ), hd_eq, Complex.ofReal_div,
      Complex.ofReal_cos]
    field_simp [hcos_c_ne]
  have hψ_at : HasDerivAt (Complex.diskMoebiusAdd a) (deriv (Complex.diskMoebiusAdd a) (r : ℂ))
      (r : ℂ) :=
    (hψ.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hr_mem)).hasDerivAt
  have hg_at : HasDerivAt g (deriv g (r : ℂ)) (r : ℂ) :=
    (differentiable_cosStarlikeWitness (r : ℂ)).hasDerivAt
  let C : ℝ := ((1 - a ^ 2) / (1 + a * r) ^ 2) * (r / Real.cos r) + (a + r) / (1 + a * r)
  have hf_deriv : deriv f (r : ℂ) = (C : ℂ) * deriv g (r : ℂ) := by
    rw [(hψ_at.fun_mul hg_at).deriv, Complex.deriv_diskMoebiusAdd hden_ne,
      Complex.diskMoebiusAdd_apply, hg_eq]
    dsimp only [C]
    push_cast
    ring
  have hC_gt_one : 1 < C := by
    have hdenC_pos : 0 < (1 + a * r) ^ 2 * Real.cos r := by positivity
    have hrew : C - 1 =
        ((1 - a) * ((1 + a) * r - (1 - r) * (1 + a * r) * Real.cos r)) /
          ((1 + a * r) ^ 2 * Real.cos r) := by
      dsimp only [C]
      field_simp [har_pos.ne', hcos_pos.ne']
      ring
    have hinner_eq : (1 + a) * r - (1 - r) * (1 + a * r) * Real.cos r =
        -cosMajPoly r - δ * r * (1 - (1 - r) * Real.cos r) := by
      rw [cosMajPoly_apply]
      dsimp only [a]
      ring
    have hrem_le : δ * r * (1 - (1 - r) * Real.cos r) ≤ δ := by
      have h1 : 1 - (1 - r) * Real.cos r ≤ 1 := by nlinarith [mul_pos (sub_pos.mpr hr_hi) hcos_pos]
      have h2 : δ * r ≤ δ := mul_le_of_le_one_right hδ_pos.le hr_hi.le
      exact (mul_le_of_le_one_right (mul_nonneg hδ_pos.le hr_pos.le) h1).trans h2
    have hinner_pos : 0 < (1 + a) * r - (1 - r) * (1 + a * r) * Real.cos r := by
      rw [hinner_eq]
      linarith
    have hnum_pos : 0 < (1 - a) * ((1 + a) * r - (1 - r) * (1 + a * r) * Real.cos r) :=
      mul_pos (by dsimp only [a]; linarith) hinner_pos
    have hsub_pos : 0 < C - 1 := by
      rw [hrew]
      exact div_pos hnum_pos hdenC_pos
    linarith
  have hg'_pos : 0 < ‖deriv g (r : ℂ)‖ := norm_pos_iff.mpr (hg_star.deriv_ne_zero hr_mem)
  refine ⟨f, hf0, hmaj, ?_⟩
  rw [hf_deriv, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  exact lt_mul_of_one_lt_left hg'_pos hC_gt_one

end MainMajorizationTheorem

/-! ### Identity specialization, Schwarz rigidity, and comparison with Theorem B -/

section IdentitySpecializationAndTheoremB

/-- **Identity specialization** (`g = id`) of the cosine-starlike majorization bound: if $f$ is
holomorphic on $B(0, 1)$ with $f(0) = 0$, $f'(0) = 1$, and $|f(z)| < 1$ on $B(0, 1)$, then
$|f'(z)| \le 1$ whenever $|z| \le 0.391389$. -/
theorem corollary_2_1 {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hf0 : f 0 = 0) (hf'0 : deriv f 0 = 1)
    (hnorm : ∀ w ∈ Metric.ball (0 : ℂ) 1, ‖f w‖ < 1)
    {z : ℂ} (hz : ‖z‖ ≤ 391389 / 1000000) :
    ‖deriv f z‖ ≤ 1 := by
  have hfA : Complex.IsNormalizedAnalytic f := Complex.isNormalizedAnalytic_iff.mpr ⟨hf, hf0, hf'0⟩
  have hmaj_id : Complex.IsMajorizedBy f id :=
    (Complex.isMajorizedBy_id_iff hf).mpr ⟨hf0, fun w hw ↦ (hnorm w hw).le⟩
  obtain ⟨-, -, ψ, hψ, heq⟩ := Complex.isMajorizedBy_iff.mp hmaj_id
  have hr₁ : IsLeast {r : ℝ | 0 < r ∧ (1 - r ^ 2) * Real.cos r - 2 * r = 0} cosMajRadius := by
    simpa only [cosMajPoly_apply] using cosMajRadius_isLeast_pos_root
  have hbound := theorem_2_1 hfA cosStarlike_id ⟨ψ, hψ.differentiableOn,
    fun w hw ↦ hψ.norm_le_one hw, heq⟩ hr₁ (hz.trans cosMajRadius_gt.le)
  simpa only [deriv_id, norm_one] using hbound

/-- Non-rigid version of the identity specialization (omitting $f'(0) = 1$) up to the exact radius
`cosMajRadius`: if $f$ is holomorphic on $B(0, 1)$ with $f(0) = 0$ and $|f(z)| < 1$ on $B(0, 1)$,
then $|f'(z)| \le 1$ whenever $|z| \le \mathrm{cosMajRadius}$. -/
theorem norm_deriv_le_one_of_norm_lt_one_cosMajRadius {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (hf0 : f 0 = 0)
    (hnorm : ∀ w ∈ Metric.ball (0 : ℂ) 1, ‖f w‖ < 1) {z : ℂ} (hz : ‖z‖ ≤ cosMajRadius) :
    ‖deriv f z‖ ≤ 1 := by
  have hmaj_id : Complex.IsMajorizedBy f id :=
    (Complex.isMajorizedBy_id_iff hf).mpr ⟨hf0, fun w hw ↦ (hnorm w hw).le⟩
  simpa only [deriv_id, norm_one] using
    norm_deriv_le_of_isMajorizedBy_cosStarlike cosStarlike_id hmaj_id hz

/-- Schwarz-lemma rigidity under the hypotheses $f(0) = 0$, $f'(0) = 1$, and $|f(z)| < 1$ on
$B(0, 1)$: the only such holomorphic function is $f(z) = z$ on $B(0, 1)$. -/
theorem eqOn_id_of_corollary_2_1 {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hf0 : f 0 = 0) (hf'0 : deriv f 0 = 1)
    (hnorm : ∀ w ∈ Metric.ball (0 : ℂ) 1, ‖f w‖ < 1) :
    Set.EqOn f id (Metric.ball 0 1) := by
  have hmaps : Set.MapsTo f (Metric.ball 0 1) (Metric.closedBall (f 0) 1) := by
    rw [hf0]
    exact fun w hw ↦ mem_closedBall_zero_iff.mpr (hnorm w hw).le
  have hd0 : ‖dslope f 0 0‖ = (1 : ℝ) / 1 := by
    rw [dslope_same, hf'0, norm_one, div_one]
  have haff := Complex.affine_of_mapsTo_ball_of_norm_dslope_eq_div hf hmaps
    (mem_ball_self one_pos) hd0
  intro z hz
  have hz_eq := haff hz
  simpa [hf0, dslope_same, hf'0] using hz_eq

/-- **Carathéodory–Dieudonné derivative bound**: if $f$ is holomorphic on $B(0, 1)$ with
$f(0) = 0$ and $|f(z)| \le 1$ on $B(0, 1)$, then $|f'(z)| \le 1$ whenever
$|z| \le \sqrt{2} - 1$. -/
theorem theorem_B {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (hf0 : f 0 = 0)
    (hnorm : ∀ w ∈ Metric.ball (0 : ℂ) 1, ‖f w‖ ≤ 1) {z : ℂ} (hz : ‖z‖ ≤ Real.sqrt 2 - 1) :
    ‖deriv f z‖ ≤ 1 :=
  Complex.norm_deriv_le_one_of_norm_le_one_of_map_zero hf hf0 hnorm hz

/-- Explicit witness radius $r = 2/5 \in (\mathrm{cosMajRadius}, \sqrt{2} - 1)$ showing that the
Carathéodory–Dieudonné derivative bound already guarantees $|f'(z)| \le 1$ strictly beyond
`cosMajRadius`. -/
theorem exists_radius_mem_Ioo_cosMajRadius_sqrt_two_sub_one :
    ∃ r : ℝ, cosMajRadius < r ∧ r < Real.sqrt 2 - 1 ∧
      ∀ f : ℂ → ℂ, DifferentiableOn ℂ f (Metric.ball 0 1) → f 0 = 0 →
        (∀ w ∈ Metric.ball (0 : ℂ) 1, ‖f w‖ ≤ 1) →
        ∀ z : ℂ, ‖z‖ ≤ r → ‖deriv f z‖ ≤ 1 := by
  refine ⟨2 / 5, cosMajRadius_lt.trans (by norm_num), ?_, fun f hf hf0 hnorm z hz ↦ ?_⟩
  · have hsqrt : (7 / 5 : ℝ) < Real.sqrt 2 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    linarith
  · have hle : (2 / 5 : ℝ) ≤ Real.sqrt 2 - 1 := by
      have hsqrt : (7 / 5 : ℝ) ≤ Real.sqrt 2 := by
        rw [Real.le_sqrt (by norm_num) (by norm_num)]
        norm_num
      linarith
    exact theorem_B hf hf0 hnorm (hz.trans hle)

end IdentitySpecializationAndTheoremB

end Papers.arxiv_1908_01306
