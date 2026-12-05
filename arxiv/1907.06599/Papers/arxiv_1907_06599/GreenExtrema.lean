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

public import PaperLib.Analysis.FractionalCalculus.CaputoFabrizioGreen

/-!
# Green's Function Extrema for Caputo–Fabrizio Dirichlet BVPs

Formalizes the two-point Dirichlet Green's function $G(t, s)$ on $[a, b]^2$ ($a < b$,
$1 < \alpha \le 2$), the stationary point $s^*$, diagonal functions $h_1, h_2$, derivative,
square-completion, and sign analyses, and the two-regime global supremum norm calculations leading
to Proposition 3 of Zaid Laadjal's *Note on a Lyapunov-type inequality for a fractional boundary
value problem with Caputo-Fabrizio derivative* (`arXiv:1907.06599`, Section 2; staged TeX last
revised `2020-01-21`).

## Main declarations

- `Papers.arxiv_1907_06599.greenLower`, `Papers.arxiv_1907_06599.greenUpper`,
  `Papers.arxiv_1907_06599.greenKernel`, `Papers.arxiv_1907_06599.greenKernel_of_lt`,
  `Papers.arxiv_1907_06599.greenKernel_of_le`,
  `Papers.arxiv_1907_06599.greenUpper_sub_greenLower_diag`: triangular branches $g_1, g_2$,
  piecewise kernel $G$, branch evaluation, and diagonal jump identity.
- `Papers.arxiv_1907_06599.stationaryPt`,
  `Papers.arxiv_1907_06599.sub_lt_div_iff_lt_stationaryPt`,
  `Papers.arxiv_1907_06599.notMem_Icc_stationaryPt_of_lt`: stationary point $s^*$ and
  regime characterization $b - a < \frac{2 - \alpha}{\alpha - 1} \iff b < s^*$.
- `Papers.arxiv_1907_06599.diagLower`, `Papers.arxiv_1907_06599.diagUpper`,
  `Papers.arxiv_1907_06599.remark_2`, `Papers.arxiv_1907_06599.deriv_diagLower`,
  `Papers.arxiv_1907_06599.deriv_diagUpper`: diagonal restrictions, two-sided lower-triangle
  bounds, and derivative formulas.
- `Papers.arxiv_1907_06599.case1_max_abs_greenKernel`,
  `Papers.arxiv_1907_06599.case2_max_abs_greenKernel`: sharp triangle and global maxima in
  Regimes 1 and 2.
- `Papers.arxiv_1907_06599.proposition_3_i`, `Papers.arxiv_1907_06599.proposition_3_i_supNorm`,
  `Papers.arxiv_1907_06599.proposition_3_ii`,
  `Papers.arxiv_1907_06599.proposition_3_ii_supNorm`,
  `Papers.arxiv_1907_06599.proposition_3`,
  `Papers.arxiv_1907_06599.abs_greenKernel_lt_of_lt`,
  `Papers.arxiv_1907_06599.abs_greenKernel_lt_of_ge`: sharp two-regime maximum, uniform kernel
  norm on $[a, b]^2$, and strict interior slice bounds.

## Source correspondence

* `main.tex` (Section 2):
  - Eq. (4): `greenLower`, `greenUpper`, `greenKernel`, `greenKernel_of_lt`,
    `greenKernel_of_le`, `greenUpper_sub_greenLower_diag`.
  - Eq. (5) and displays (lines 158–177): `stationaryPt`, `sub_lt_div_iff_lt_stationaryPt`,
    `notMem_Icc_stationaryPt_of_lt`.
  - Eqs. (6)–(8): `mul_sub_sub_add_lt_zero`, `greenLower_ge_diag_of_lt`.
  - Remark 2, Eqs. (9)–(10): `diagLower`, `remark_2`.
  - Case 1, Eqs. (11)–(17): `diagUpper`, `deriv_diagLower`, `deriv_diagLower_eq_zero_iff`,
    `case1_max_abs_greenLower`, `greenUpper_bounds`, `deriv_diagUpper`,
    `deriv_diagUpper_eq_zero_iff`, `case1_max_abs_greenUpper`, `case1_max_abs_greenKernel`.
  - Case 2, Eqs. (18)–(21): `case2_mem_Icc`, `case2_greenLower_split_bounds`,
    `case2_max_abs_greenLower`, `case2_max_abs_greenUpper`, `case2_max_abs_greenKernel`
    (interpreting the Case 2 index chains over the full triangles and square on $[a, b]$ under
    $a + \frac{2 - \alpha}{\alpha - 1} \le b$, matching Proposition 3).
  - Proposition 3, Eqs. (22)–(23): `proposition_3_i`, `proposition_3_i_supNorm`,
    `proposition_3_ii`, `proposition_3_ii_supNorm`, `proposition_3`, `proposition_3_supNorm`.
-/

public section

namespace Papers.arxiv_1907_06599

open MeasureTheory ODE Set
open scoped Topology

section GreenKernelAndStationaryPoint

/-- Lower-triangular branch $g_1(t, s) = \frac{b - t}{b - a}[(\alpha - 1)(s - a) - 2 + \alpha]$
of the Caputo–Fabrizio Dirichlet Green's function. -/
noncomputable abbrev greenLower := ODE.caputoFabrizioGreenLower

/-- Definitional unfolding of `Papers.arxiv_1907_06599.greenLower`. -/
lemma greenLower_def (α a b t s : ℝ) :
    greenLower α a b t s = ((b - t) / (b - a)) * ((α - 1) * (s - a) - 2 + α) :=
  caputoFabrizioGreenLower_def α a b t s

/-- Upper-triangular branch $g_2(t, s) = \frac{t - a}{b - a}[(\alpha - 1)(b - s) + 2 - \alpha]$
of the Caputo–Fabrizio Dirichlet Green's function. -/
noncomputable abbrev greenUpper := ODE.caputoFabrizioGreenUpper

/-- Definitional unfolding of `Papers.arxiv_1907_06599.greenUpper`. -/
lemma greenUpper_def (α a b t s : ℝ) :
    greenUpper α a b t s = ((t - a) / (b - a)) * ((α - 1) * (b - s) + 2 - α) :=
  caputoFabrizioGreenUpper_def α a b t s

/-- Piecewise two-point Dirichlet Green's kernel $G(t, s)$ on $[a, b]^2$ for the
Caputo–Fabrizio fractional boundary value problem. -/
noncomputable abbrev greenKernel := ODE.caputoFabrizioDirichletGreenKernel

/-- Strict lower-triangular evaluation $G(t, s) = g_1(t, s)$ for $a \le s < t \le b$. -/
theorem greenKernel_of_lt {α a b t s : ℝ} (h : a ≤ s ∧ s < t ∧ t ≤ b) :
    greenKernel α a b t s = greenLower α a b t s := by
  rw [greenKernel, greenLower, caputoFabrizioDirichletGreenKernel_def]
  exact ite_eq_right (not_le_of_gt h.2.1)

/-- Closed upper-triangular evaluation $G(t, s) = g_2(t, s)$ for $a \le t \le s \le b$. -/
theorem greenKernel_of_le {α a b t s : ℝ} (h : a ≤ t ∧ t ≤ s ∧ s ≤ b) :
    greenKernel α a b t s = greenUpper α a b t s := by
  rw [greenKernel, greenUpper, caputoFabrizioDirichletGreenKernel_def, ite_eq_left h.2.1]

/-- Diagonal evaluation $G(s, s) = g_2(s, s)$. -/
theorem greenKernel_diag (α a b s : ℝ) :
    greenKernel α a b s s = greenUpper α a b s s := by
  rw [greenKernel, greenUpper, caputoFabrizioDirichletGreenKernel_def, ite_eq_left le_rfl]

/-- Constant jump $g_2(s, s) - g_1(s, s) = 2 - \alpha$ along the diagonal ($a \ne b$). -/
theorem greenUpper_sub_greenLower_diag {α a b : ℝ} (hab : a ≠ b) (s : ℝ) :
    greenUpper α a b s s - greenLower α a b s s = 2 - α := by
  dsimp only [greenUpper, greenLower]
  rw [← caputoFabrizioGreenDiagUpper_def, ← caputoFabrizioGreenDiagLower_def]
  exact caputoFabrizioGreenDiagUpper_sub_lower (α := α) hab s

/-- Stationary point $s^* = \frac{1}{2}\bigl(b + a + \frac{2 - \alpha}{\alpha - 1}\bigr)$. -/
@[expose] noncomputable def stationaryPt (α a b : ℝ) : ℝ := (b + a + (2 - α) / (α - 1)) / 2

private lemma stationaryPt_def (α a b : ℝ) :
    stationaryPt α a b = (b + a + (2 - α) / (α - 1)) / 2 := rfl

private lemma sub_lt_div_iff_lt_double {α a b : ℝ} :
    b - a < (2 - α) / (α - 1) ↔ 2 * b < b + a + (2 - α) / (α - 1) := by
  constructor <;> intro h <;> linarith

/-- Equivalence $b - a < \frac{2 - \alpha}{\alpha - 1} \iff b < s^*$. -/
theorem sub_lt_div_iff_lt_stationaryPt {α a b : ℝ} :
    b - a < (2 - α) / (α - 1) ↔ b < stationaryPt α a b := by
  rw [sub_lt_div_iff_lt_double, stationaryPt_def]; constructor <;> intro h <;> linarith

/-- When $b - a < \frac{2 - \alpha}{\alpha - 1}$, the stationary point lies outside $[a, b]$. -/
theorem notMem_Icc_stationaryPt_of_lt {α a b : ℝ}
    (hlt : b - a < (2 - α) / (α - 1)) : stationaryPt α a b ∉ Icc a b :=
  fun hmem ↦ (sub_lt_div_iff_lt_stationaryPt.mp hlt).not_ge hmem.2

end GreenKernelAndStationaryPoint

section LowerBranchEstimates

private lemma sub_lt_div_iff_lt_add_div {α a b : ℝ} :
    b - a < (2 - α) / (α - 1) ↔ b < a + (2 - α) / (α - 1) :=
  sub_lt_iff_lt_add'

/-- Strict negativity $(\alpha - 1)(s - a) - 2 + \alpha < 0$ for $\alpha > 1$ and
$s < a + \frac{2 - \alpha}{\alpha - 1}$. -/
theorem mul_sub_sub_add_lt_zero {α a s : ℝ} (hα : 1 < α) (hs : s < a + (2 - α) / (α - 1)) :
    (α - 1) * (s - a) - 2 + α < 0 := by
  linarith [(lt_div_iff₀ (sub_pos.mpr hα)).mp (by linarith : s - a < (2 - α) / (α - 1))]

private lemma div_sub_le_div_sub {a b t s : ℝ} (hab : a < b) (hst : s ≤ t) :
    (b - t) / (b - a) ≤ (b - s) / (b - a) :=
  div_le_div_of_nonneg_right (sub_le_sub_left hst b) (sub_pos.mpr hab).le

/-- Diagonal lower bound $g_1(t, s) \ge \frac{b - s}{b - a}[(\alpha - 1)(s - a) - 2 + \alpha]$
for $\alpha > 1$, $a \le s \le t \le b$, and $b < a + \frac{2 - \alpha}{\alpha - 1}$. -/
theorem greenLower_ge_diag_of_lt {α a b t s : ℝ} (hα : 1 < α) (has : a ≤ s) (hst : s ≤ t)
    (htb : t ≤ b) (hb : b < a + (2 - α) / (α - 1)) :
    greenLower α a b t s ≥ ((b - s) / (b - a)) * ((α - 1) * (s - a) - 2 + α) := by
  rcases (has.trans (hst.trans htb)).eq_or_lt with rfl | hab
  · have hst' : t = a := le_antisymm htb (has.trans hst)
    have hs' : s = a := le_antisymm (hst.trans htb) has
    subst hst' hs'
    dsimp only [greenLower]; rw [caputoFabrizioGreenLower_def]
  · have hmul : (α - 1) * (s - a) - 2 + α < 0 :=
      mul_sub_sub_add_lt_zero hα (hst.trans_lt (htb.trans_lt hb))
    dsimp only [greenLower]; rw [caputoFabrizioGreenLower_def]
    exact mul_le_mul_of_nonpos_right (div_sub_le_div_sub hab hst) hmul.le

/-- Lower-triangular diagonal restriction $h_1(s) = g_1(s, s)$. -/
noncomputable abbrev diagLower := ODE.caputoFabrizioGreenDiagLower

/-- Endpoint evaluation $h_1(a) = -(2 - \alpha)$ ($a \ne b$). -/
theorem diagLower_left {α a b : ℝ} (hab : a ≠ b) : diagLower α a b a = -(2 - α) :=
  caputoFabrizioGreenDiagLower_left hab

/-- Right-endpoint vanishing $h_1(b) = 0$. -/
theorem diagLower_right (α a b : ℝ) : diagLower α a b b = 0 := by
  dsimp only [diagLower]
  rw [caputoFabrizioGreenDiagLower_def, caputoFabrizioGreenLower_def]
  rw [sub_self, zero_div, zero_mul]

/-- Interior zero locus $h_1\bigl(a + \frac{2 - \alpha}{\alpha - 1}\bigr) = 0$ ($\alpha > 1$). -/
theorem diagLower_zero_locus {α : ℝ} (hα : 1 < α) (a b : ℝ) :
    diagLower α a b (a + (2 - α) / (α - 1)) = 0 :=
  caputoFabrizioGreenDiagLower_zero_locus hα a b

private lemma greenLower_bounds_of_le {α a b t s : ℝ}
    (hα : 1 < α) (hab : a < b) (hst : s ≤ t) (htb : t ≤ b) (hs : s ≤ a + (2 - α) / (α - 1)) :
    diagLower α a b s ≤ greenLower α a b t s ∧ greenLower α a b t s ≤ 0 := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hfac : (α - 1) * (s - a) - 2 + α ≤ 0 := by
    linarith [(le_div_iff₀ (sub_pos.mpr hα)).mp (by linarith : s - a ≤ (2 - α) / (α - 1))]
  dsimp only [diagLower, greenLower]
  rw [caputoFabrizioGreenDiagLower_def, caputoFabrizioGreenLower_def, caputoFabrizioGreenLower_def]
  exact ⟨mul_le_mul_of_nonpos_right (div_sub_le_div_sub hab hst) hfac,
    mul_nonpos_of_nonneg_of_nonpos (div_nonneg (sub_nonneg.mpr htb) hba.le) hfac⟩

private lemma greenLower_bounds_of_ge {α a b t s : ℝ}
    (hα : 1 < α) (hab : a < b) (hs : a + (2 - α) / (α - 1) ≤ s) (hst : s ≤ t) (htb : t ≤ b) :
    0 ≤ greenLower α a b t s ∧ greenLower α a b t s ≤ diagLower α a b s := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hfac : 0 ≤ (α - 1) * (s - a) - 2 + α := by
    linarith [(div_le_iff₀ (sub_pos.mpr hα)).mp (by linarith : (2 - α) / (α - 1) ≤ s - a)]
  dsimp only [diagLower, greenLower]
  rw [caputoFabrizioGreenDiagLower_def, caputoFabrizioGreenLower_def, caputoFabrizioGreenLower_def]
  exact ⟨mul_nonneg (div_nonneg (sub_nonneg.mpr htb) hba.le) hfac,
    mul_le_mul_of_nonneg_right (div_sub_le_div_sub hab hst) hfac⟩

private lemma abs_greenLower_le_abs_diag {α a b t s : ℝ}
    (hab : a < b) (hst : s ≤ t) (htb : t ≤ b) :
    |greenLower α a b t s| ≤ |diagLower α a b s| := by
  have hba : 0 < b - a := sub_pos.mpr hab
  dsimp only [diagLower, greenLower]
  rw [caputoFabrizioGreenDiagLower_def, caputoFabrizioGreenLower_def, caputoFabrizioGreenLower_def,
    abs_mul, abs_mul, abs_of_nonneg (div_nonneg (sub_nonneg.mpr htb) hba.le),
    abs_of_nonneg (div_nonneg (sub_nonneg.mpr (hst.trans htb)) hba.le)]
  exact mul_le_mul_of_nonneg_right (div_sub_le_div_sub hab hst) (abs_nonneg _)

/-- Two-sided lower-triangle bounds $h_1(s) \le g_1(t, s) \le 0$ for $a < b$, $\alpha > 1$,
and $s \le t \le \min\bigl(b, a + \frac{2 - \alpha}{\alpha - 1}\bigr)$ (generalizing the
source remark without requiring $0 \le a$ or $a \le s$). -/
theorem remark_2 {α a b t s : ℝ} (hab : a < b) (hα : 1 < α)
    (hst : s ≤ t) (htb : t ≤ b) (ht : t ≤ a + (2 - α) / (α - 1)) :
    diagLower α a b s ≤ greenLower α a b t s ∧ greenLower α a b t s ≤ 0 :=
  greenLower_bounds_of_le hα hab hst htb (hst.trans ht)

end LowerBranchEstimates

section SmallIntervalRegime

/-- Upper-triangular diagonal restriction $h_2(s) = g_2(s, s)$. -/
noncomputable abbrev diagUpper := ODE.caputoFabrizioGreenDiagUpper

/-- Left-endpoint vanishing $h_2(a) = 0$. -/
theorem diagUpper_left (α a b : ℝ) : diagUpper α a b a = 0 := by
  dsimp only [diagUpper]
  rw [caputoFabrizioGreenDiagUpper_def, caputoFabrizioGreenUpper_def]
  rw [sub_self, zero_div, zero_mul]

/-- Endpoint evaluation $h_2(b) = 2 - \alpha$ ($a \ne b$). -/
theorem diagUpper_right {α a b : ℝ} (hab : a ≠ b) : diagUpper α a b b = 2 - α :=
  caputoFabrizioGreenDiagUpper_right hab

private lemma hasDerivAt_diagLower {α a b : ℝ} (hab : a ≠ b) (s : ℝ) :
    HasDerivAt (diagLower α a b)
      (-(2 * (α - 1) / (b - a)) * s + ((α - 1) * (b + a) + 2 - α) / (b - a)) s := by
  have hd1 : HasDerivAt (fun x ↦ (b - x) / (b - a)) (-1 / (b - a)) s := by
    simpa using ((hasDerivAt_const s b).sub (hasDerivAt_id s)).div_const (b - a)
  have hd2 : HasDerivAt (fun x ↦ (α - 1) * (x - a) - 2 + α) (α - 1) s := by
    simpa using (((hasDerivAt_id s).sub_const a).const_mul (α - 1)).sub_const 2 |>.add_const α
  have hcongr : (fun x ↦ ((b - x) / (b - a)) * ((α - 1) * (x - a) - 2 + α)) =
      diagLower α a b := funext fun x ↦ by
    dsimp only [diagLower]; rw [caputoFabrizioGreenDiagLower_def, caputoFabrizioGreenLower_def]
  rw [← hcongr]
  refine (hd1.mul hd2).congr_deriv ?_; field_simp [sub_ne_zero.mpr hab.symm]; ring

/-- Derivative formula for $h_1$ ($a \ne b$). -/
theorem deriv_diagLower {α a b : ℝ} (hab : a ≠ b) (s : ℝ) :
    deriv (diagLower α a b) s =
      -(2 * (α - 1) / (b - a)) * s + ((α - 1) * (b + a) + 2 - α) / (b - a) :=
  (hasDerivAt_diagLower hab s).deriv

/-- Uniqueness of the critical point $h_1'(s) = 0 \iff s = s^*$ ($\alpha > 1$, $a < b$). -/
theorem deriv_diagLower_eq_zero_iff {α a b s : ℝ} (hα : 1 < α) (hab : a < b) :
    deriv (diagLower α a b) s = 0 ↔ s = stationaryPt α a b := by
  rw [deriv_diagLower hab.ne, stationaryPt_def]
  field_simp [(sub_pos.mpr hα).ne', (sub_pos.mpr hab).ne']
  constructor <;> intro h <;> nlinarith [sub_pos.mpr hα, sub_pos.mpr hab]

private lemma diagLower_stationaryPt_sub {α a b : ℝ} (hα : 1 < α) (hab : a ≠ b) (s : ℝ) :
    diagLower α a b (stationaryPt α a b) - diagLower α a b s =
      ((α - 1) / (b - a)) * (s - stationaryPt α a b) ^ 2 := by
  dsimp only [diagLower]
  rw [caputoFabrizioGreenDiagLower_def, caputoFabrizioGreenDiagLower_def,
    caputoFabrizioGreenLower_def, caputoFabrizioGreenLower_def, stationaryPt_def]
  field_simp [(sub_pos.mpr hα).ne', sub_ne_zero.mpr hab.symm]; ring

private lemma diagUpper_stationaryPt_sub {α a b : ℝ} (hα : 1 < α) (hab : a ≠ b) (s : ℝ) :
    diagUpper α a b (stationaryPt α a b) - diagUpper α a b s =
      ((α - 1) / (b - a)) * (s - stationaryPt α a b) ^ 2 := by
  dsimp only [diagUpper, diagLower]
  rw [caputoFabrizioGreenDiagUpper_eq_add hab, caputoFabrizioGreenDiagUpper_eq_add hab,
    add_sub_add_right_eq_sub]
  exact diagLower_stationaryPt_sub hα hab s

private lemma diagLower_mono_le_stationaryPt {α a b s₁ s₂ : ℝ}
    (hα : 1 < α) (hab : a < b) (h12 : s₁ ≤ s₂) (h2s : s₂ ≤ stationaryPt α a b) :
    diagLower α a b s₁ ≤ diagLower α a b s₂ := by
  have hsq : (s₂ - stationaryPt α a b) ^ 2 ≤ (s₁ - stationaryPt α a b) ^ 2 := by nlinarith
  linarith [diagLower_stationaryPt_sub hα hab.ne s₁, diagLower_stationaryPt_sub hα hab.ne s₂,
    mul_le_mul_of_nonneg_left hsq (div_nonneg (sub_pos.mpr hα).le (sub_pos.mpr hab).le)]

private lemma isGreatest_lower_of_diag {α a b M : ℝ} (hab : a < b)
    (hdiag : IsGreatest ((fun s ↦ |diagLower α a b s|) '' Icc a b) M) :
    IsGreatest ((fun p : ℝ × ℝ ↦ |greenLower α a b p.1 p.2|) ''
      {p : ℝ × ℝ | a ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ b}) M := by
  obtain ⟨⟨s₀, hs₀, hs₀_eq⟩, hub⟩ := hdiag
  refine ⟨⟨(s₀, s₀), ⟨hs₀.1, le_rfl, hs₀.2⟩, by
    dsimp only [greenLower]; rw [← caputoFabrizioGreenDiagLower_def]; exact hs₀_eq⟩, ?_⟩
  rintro _ ⟨⟨t, s⟩, ⟨has, hst, htb⟩, rfl⟩
  exact (abs_greenLower_le_abs_diag hab hst htb).trans (hub ⟨s, ⟨has, hst.trans htb⟩, rfl⟩)

/-- Strict positivity $h_1'(s) > 0$ on $[a, b]$ in the small-interval regime. -/
theorem deriv_diagLower_pos_of_lt {α a b s : ℝ} (hα : 1 < α) (hab : a < b)
    (hlt : b - a < (2 - α) / (α - 1)) (hs : s ∈ Icc a b) :
    0 < deriv (diagLower α a b) s := by
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have hba : 0 < b - a := sub_pos.mpr hab
  have hfac : deriv (diagLower α a b) s =
      (2 * (α - 1) / (b - a)) * (stationaryPt α a b - s) := by
    rw [deriv_diagLower hab.ne, stationaryPt_def]
    field_simp [hα1.ne', hba.ne']; ring
  exact hfac ▸ mul_pos (div_pos (by positivity) hba)
    (sub_pos.mpr (hs.2.trans_lt (sub_lt_div_iff_lt_stationaryPt.mp hlt)))

/-- Nonpositivity $h_1(s) \le 0$ on $[a, b]$ in the small-interval regime. -/
theorem diagLower_nonpos_of_lt {α a b s : ℝ} (hα : 1 < α) (hab : a < b)
    (hlt : b - a < (2 - α) / (α - 1)) (hs : s ∈ Icc a b) :
    diagLower α a b s ≤ 0 :=
  (diagLower_mono_le_stationaryPt hα hab hs.2
    (sub_lt_div_iff_lt_stationaryPt.mp hlt).le).trans_eq (diagLower_right α a b)

/-- Maximum of $|h_1|$ on $[a, b]$ in the small-interval regime equals $-h_1(a) = 2 - \alpha$. -/
theorem case1_max_abs_diagLower {α a b : ℝ} (hα₁ : 1 < α) (hα₂ : α ≤ 2) (hab : a < b)
    (hlt : b - a < (2 - α) / (α - 1)) :
    IsGreatest ((fun s ↦ |diagLower α a b s|) '' Icc a b) (2 - α) := by
  have hbs := (sub_lt_div_iff_lt_stationaryPt.mp hlt).le
  refine ⟨⟨a, ⟨le_rfl, hab.le⟩, by dsimp only; rw [diagLower_left hab.ne,
    abs_neg, abs_of_nonneg (sub_nonneg.mpr hα₂)]⟩, ?_⟩
  rintro _ ⟨s, hs, rfl⟩; dsimp only
  have hlo : -(2 - α) ≤ diagLower α a b s :=
    diagLower_left (α := α) hab.ne ▸ diagLower_mono_le_stationaryPt hα₁ hab hs.1 (hs.2.trans hbs)
  rw [abs_of_nonpos (diagLower_nonpos_of_lt hα₁ hab hlt hs)]; linarith

/-- Maximum of $|g_1|$ on $\{ (t, s) \mid a \le s \le t \le b \}$ in the small-interval regime
equals $2 - \alpha$. -/
theorem case1_max_abs_greenLower {α a b : ℝ} (hα₁ : 1 < α) (hα₂ : α ≤ 2) (hab : a < b)
    (hlt : b - a < (2 - α) / (α - 1)) :
    IsGreatest ((fun p : ℝ × ℝ ↦ |greenLower α a b p.1 p.2|) ''
      {p | a ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ b}) (2 - α) :=
  isGreatest_lower_of_diag hab (case1_max_abs_diagLower hα₁ hα₂ hab hlt)

/-- Two-sided upper-triangle bounds $0 \le g_2(t, s) \le h_2(s)$ for $1 < \alpha \le 2$ and
$a \le t \le s \le b$ ($a < b$). -/
theorem greenUpper_bounds {α a b t s : ℝ} (hα₁ : 1 < α) (hα₂ : α ≤ 2) (hab : a < b)
    (hat : a ≤ t) (hts : t ≤ s) (hsb : s ≤ b) :
    0 ≤ greenUpper α a b t s ∧ greenUpper α a b t s ≤ diagUpper α a b s := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hfac : 0 ≤ (α - 1) * (b - s) + 2 - α := by
    linarith [hα₂, mul_nonneg (sub_pos.mpr hα₁).le (sub_nonneg.mpr hsb)]
  dsimp only [diagUpper, greenUpper]
  rw [caputoFabrizioGreenDiagUpper_def, caputoFabrizioGreenUpper_def, caputoFabrizioGreenUpper_def]
  exact ⟨mul_nonneg (div_nonneg (sub_nonneg.mpr hat) hba.le) hfac,
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (sub_le_sub_right hts a) hba.le) hfac⟩

private lemma hasDerivAt_diagUpper {α a b : ℝ} (hab : a ≠ b) (s : ℝ) :
    HasDerivAt (diagUpper α a b)
      (-(2 * (α - 1) / (b - a)) * s + ((α - 1) * (a + b) + (2 - α)) / (b - a)) s := by
  have heq : (-(2 * (α - 1) / (b - a)) * s + ((α - 1) * (b + a) + 2 - α) / (b - a)) =
      (-(2 * (α - 1) / (b - a)) * s + ((α - 1) * (a + b) + (2 - α)) / (b - a)) := by ring
  rw [← heq]
  exact ((hasDerivAt_diagLower (α := α) hab s).add_const (2 - α)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x ↦ caputoFabrizioGreenDiagUpper_eq_add hab x)

/-- Derivative formula for $h_2$ ($a \ne b$). -/
theorem deriv_diagUpper {α a b : ℝ} (hab : a ≠ b) (s : ℝ) :
    deriv (diagUpper α a b) s =
      -(2 * (α - 1) / (b - a)) * s + ((α - 1) * (a + b) + (2 - α)) / (b - a) :=
  (hasDerivAt_diagUpper hab s).deriv

/-- Uniqueness of the critical point $h_2'(s) = 0 \iff s = s^*$ ($\alpha > 1$, $a < b$). -/
theorem deriv_diagUpper_eq_zero_iff {α a b s : ℝ} (hα : 1 < α) (hab : a < b) :
    deriv (diagUpper α a b) s = 0 ↔ s = stationaryPt α a b := by
  have heq : deriv (diagUpper α a b) s = deriv (diagLower α a b) s := by
    rw [deriv_diagUpper hab.ne, deriv_diagLower hab.ne]; ring
  rw [heq, deriv_diagLower_eq_zero_iff hα hab]

/-- Strict positivity $h_2'(s) > 0$ on $[a, b]$ in the small-interval regime. -/
theorem deriv_diagUpper_pos_of_lt {α a b s : ℝ} (hα : 1 < α) (hab : a < b)
    (hlt : b - a < (2 - α) / (α - 1)) (hs : s ∈ Icc a b) :
    0 < deriv (diagUpper α a b) s := by
  have heq : deriv (diagUpper α a b) s = deriv (diagLower α a b) s := by
    rw [deriv_diagUpper hab.ne, deriv_diagLower hab.ne]; ring
  rw [heq]
  exact deriv_diagLower_pos_of_lt hα hab hlt hs

/-- Maximum of $h_2$ on $[a, b]$ in the small-interval regime equals $h_2(b) = 2 - \alpha$. -/
theorem case1_max_diagUpper {α a b : ℝ} (hα : 1 < α) (hab : a < b)
    (hlt : b - a < (2 - α) / (α - 1)) :
    IsGreatest (diagUpper α a b '' Icc a b) (2 - α) := by
  refine ⟨⟨b, ⟨hab.le, le_rfl⟩, diagUpper_right hab.ne⟩, fun _ ⟨s, hs, h⟩ ↦ ?_⟩
  rw [← h]; dsimp only [diagUpper]
  rw [caputoFabrizioGreenDiagUpper_eq_add hab.ne]
  linarith [diagLower_mono_le_stationaryPt hα hab hs.2 (sub_lt_div_iff_lt_stationaryPt.mp hlt).le,
    diagLower_right α a b]

private lemma isGreatest_upper_of_diag {α a b M : ℝ}
    (hα₁ : 1 < α) (hα₂ : α ≤ 2) (hab : a < b) (hM : 0 ≤ M)
    (hdiag : IsGreatest (diagUpper α a b '' Icc a b) M) :
    IsGreatest ((fun p : ℝ × ℝ ↦ |greenUpper α a b p.1 p.2|) ''
      {p : ℝ × ℝ | a ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ b}) M := by
  obtain ⟨⟨s₀, hs₀, hs₀_eq⟩, hub⟩ := hdiag
  refine ⟨⟨(s₀, s₀), ⟨hs₀.1, le_rfl, hs₀.2⟩, by
    dsimp only [greenUpper]; dsimp only [diagUpper] at hs₀_eq
    rw [← caputoFabrizioGreenDiagUpper_def, hs₀_eq, abs_of_nonneg hM]⟩, ?_⟩
  rintro _ ⟨⟨t, s⟩, ⟨hat, hts, hsb⟩, rfl⟩; dsimp only
  obtain ⟨hnn, hle⟩ := greenUpper_bounds hα₁ hα₂ hab hat hts hsb
  rw [abs_of_nonneg hnn]; exact hle.trans (hub ⟨s, ⟨hat.trans hts, hsb⟩, rfl⟩)

/-- Maximum of $|g_2|$ on $\{ (t, s) \mid a \le t \le s \le b \}$ in the small-interval regime
equals $2 - \alpha$. -/
theorem case1_max_abs_greenUpper {α a b : ℝ} (hα₁ : 1 < α) (hα₂ : α ≤ 2) (hab : a < b)
    (hlt : b - a < (2 - α) / (α - 1)) :
    IsGreatest ((fun p : ℝ × ℝ ↦ |greenUpper α a b p.1 p.2|) ''
      {p : ℝ × ℝ | a ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ b}) (2 - α) :=
  isGreatest_upper_of_diag hα₁ hα₂ hab (sub_nonneg.mpr hα₂) (case1_max_diagUpper hα₁ hab hlt)

private lemma isGreatest_kernel_of_triangles {α a b s₀ M₁ M₂ : ℝ} (hs₀ : s₀ ∈ Icc a b)
    (hval : |diagUpper α a b s₀| = M₂) (hle : M₁ ≤ M₂)
    (hg1 : IsGreatest ((fun p : ℝ × ℝ ↦ |greenLower α a b p.1 p.2|) ''
      {p : ℝ × ℝ | a ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ b}) M₁)
    (hg2 : IsGreatest ((fun p : ℝ × ℝ ↦ |greenUpper α a b p.1 p.2|) ''
      {p : ℝ × ℝ | a ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ b}) M₂) :
    IsGreatest ((fun p : ℝ × ℝ ↦ |greenKernel α a b p.1 p.2|) '' (Icc a b ×ˢ Icc a b)) M₂ := by
  refine ⟨⟨(s₀, s₀), ⟨hs₀, hs₀⟩, by dsimp only; rw [greenKernel_diag]; exact hval⟩, ?_⟩
  rintro _ ⟨⟨t, s⟩, ⟨ht, hs⟩, rfl⟩; dsimp only
  rcases le_or_gt t s with hts | hst
  · rw [greenKernel_of_le ⟨ht.1, hts, hs.2⟩]
    exact hg2.2 ⟨(t, s), ⟨ht.1, hts, hs.2⟩, rfl⟩
  · rw [greenKernel_of_lt ⟨hs.1, hst, ht.2⟩]
    exact (hg1.2 ⟨(t, s), ⟨hs.1, hst.le, ht.2⟩, rfl⟩).trans hle

/-- Global maximum of $|G|$ on $[a, b]^2$ in the small-interval regime equals $2 - \alpha$. -/
theorem case1_max_abs_greenKernel {α a b : ℝ} (hα₁ : 1 < α) (hα₂ : α ≤ 2) (hab : a < b)
    (hlt : b - a < (2 - α) / (α - 1)) :
    IsGreatest ((fun p : ℝ × ℝ ↦ |greenKernel α a b p.1 p.2|) '' (Icc a b ×ˢ Icc a b))
      (2 - α) :=
  isGreatest_kernel_of_triangles ⟨hab.le, le_rfl⟩
    (by rw [diagUpper_right hab.ne, abs_of_nonneg (sub_nonneg.mpr hα₂)]) le_rfl
    (case1_max_abs_greenLower hα₁ hα₂ hab hlt)
    (case1_max_abs_greenUpper hα₁ hα₂ hab hlt)

end SmallIntervalRegime

section LargeIntervalRegime

/-- Interval containment $a + \frac{2 - \alpha}{\alpha - 1} \in [a, b]$ and
$s^* \in \bigl[a + \frac{2 - \alpha}{\alpha - 1}, b\bigr]$ in the large-interval regime. -/
theorem case2_mem_Icc {α a b : ℝ} (hα₁ : 1 < α) (hα₂ : α ≤ 2)
    (hge : (2 - α) / (α - 1) ≤ b - a) :
    a + (2 - α) / (α - 1) ∈ Icc a b ∧
      stationaryPt α a b ∈ Icc (a + (2 - α) / (α - 1)) b := by
  have hnn := div_nonneg (sub_nonneg.mpr hα₂) (sub_pos.mpr hα₁).le
  rw [stationaryPt_def]
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Split-sign lower-triangle bounds above and below $a + \frac{2 - \alpha}{\alpha - 1}$
for $\alpha > 1$ and $a < b$. -/
theorem case2_greenLower_split_bounds {α a b : ℝ} (hα : 1 < α) (hab : a < b) :
    (∀ t s : ℝ, a + (2 - α) / (α - 1) ≤ s → s ≤ t → t ≤ b →
      0 ≤ greenLower α a b t s ∧ greenLower α a b t s ≤ diagLower α a b s) ∧
    (∀ t s : ℝ, a ≤ s → s ≤ t → t ≤ b → s ≤ a + (2 - α) / (α - 1) →
      diagLower α a b s ≤ greenLower α a b t s ∧ greenLower α a b t s ≤ 0) :=
  ⟨fun _ _ hs hst htb ↦ greenLower_bounds_of_ge hα hab hs hst htb,
    fun _ _ _ hst htb hs ↦ greenLower_bounds_of_le hα hab hst htb hs⟩

/-- Evaluation of $h_1$ at the stationary point $s^*$ ($\alpha > 1$, $a \ne b$). -/
theorem diagLower_stationaryPt {α a b : ℝ} (hα : 1 < α) (hab : a ≠ b) :
    diagLower α a b (stationaryPt α a b) =
      ((α - 1) * (b - a) - 2 + α) ^ 2 / (4 * (α - 1) * (b - a)) := by
  dsimp only [diagLower]
  rw [caputoFabrizioGreenDiagLower_def, caputoFabrizioGreenLower_def, stationaryPt_def]
  field_simp [(sub_pos.mpr hα).ne', sub_ne_zero.mpr hab.symm]; ring

/-- Evaluation of $h_2$ at the stationary point $s^*$ ($\alpha > 1$, $a \ne b$). -/
theorem diagUpper_stationaryPt {α a b : ℝ} (hα : 1 < α) (hab : a ≠ b) :
    diagUpper α a b (stationaryPt α a b) =
      ((α - 1) * (b - a) + (2 - α)) ^ 2 / (4 * (α - 1) * (b - a)) := by
  dsimp only [diagUpper]
  rw [caputoFabrizioGreenDiagUpper_eq_add hab]
  change diagLower α a b (stationaryPt α a b) + (2 - α) = _
  rw [diagLower_stationaryPt hα hab]
  field_simp [(sub_pos.mpr hα).ne', sub_ne_zero.mpr hab.symm]; ring

/-- Maximum of $|h_1|$ on $[a, b]$ in the large-interval regime. -/
theorem case2_max_abs_diagLower {α a b : ℝ} (hα₁ : 1 < α) (hα₂ : α ≤ 2) (hab : a < b)
    (hge : (2 - α) / (α - 1) ≤ b - a) :
    IsGreatest ((fun s ↦ |diagLower α a b s|) '' Icc a b)
      (max (2 - α) (((α - 1) * (b - a) - 2 + α) ^ 2 / (4 * (α - 1) * (b - a)))) := by
  obtain ⟨hz_mem, hs_mem⟩ := case2_mem_Icc hα₁ hα₂ hge
  let M₁ : ℝ := ((α - 1) * (b - a) - 2 + α) ^ 2 / (4 * (α - 1) * (b - a))
  have hM₁_nn : 0 ≤ M₁ := by have := sub_pos.mpr hα₁; have := sub_pos.mpr hab; positivity
  refine ⟨?_, ?_⟩
  · rcases le_total (2 - α) M₁ with hle | hle
    · refine ⟨stationaryPt α a b, ⟨hz_mem.1.trans hs_mem.1, hs_mem.2⟩, ?_⟩
      dsimp only [M₁]
      rw [diagLower_stationaryPt hα₁ hab.ne, abs_of_nonneg hM₁_nn, max_eq_right hle]
    · refine ⟨a, ⟨le_rfl, hab.le⟩, by dsimp only; rw [diagLower_left hab.ne,
        abs_neg, abs_of_nonneg (sub_nonneg.mpr hα₂), max_eq_left hle]⟩
  · rintro _ ⟨s, hs, rfl⟩; dsimp only
    rcases le_or_gt s (a + (2 - α) / (α - 1)) with hs_le | hs_gt
    · have hlo : -(2 - α) ≤ diagLower α a b s :=
        diagLower_left (α := α) hab.ne ▸ diagLower_mono_le_stationaryPt hα₁ hab hs.1
          (hs_le.trans hs_mem.1)
      rw [abs_of_nonpos ((diagLower_mono_le_stationaryPt hα₁ hab hs_le hs_mem.1).trans_eq
        (diagLower_zero_locus hα₁ a b))]
      exact (by linarith : -diagLower α a b s ≤ 2 - α).trans (le_max_left _ _)
    · have hnn : 0 ≤ diagLower α a b s :=
        (greenLower_bounds_of_ge hα₁ hab hs_gt.le le_rfl hs.2).1
      have hle_s : diagLower α a b s ≤ M₁ := by
        dsimp only [M₁]; rw [← diagLower_stationaryPt hα₁ hab.ne]
        linarith [diagLower_stationaryPt_sub hα₁ hab.ne s,
          mul_nonneg (div_nonneg (sub_pos.mpr hα₁).le (sub_pos.mpr hab).le)
            (sq_nonneg (s - stationaryPt α a b))]
      rw [abs_of_nonneg hnn]; exact hle_s.trans (le_max_right _ _)

/-- Maximum of $|g_1|$ on $\{ (t, s) \mid a \le s \le t \le b \}$ in the large-interval regime. -/
theorem case2_max_abs_greenLower {α a b : ℝ} (hα₁ : 1 < α) (hα₂ : α ≤ 2) (hab : a < b)
    (hge : (2 - α) / (α - 1) ≤ b - a) :
    IsGreatest ((fun p : ℝ × ℝ ↦ |greenLower α a b p.1 p.2|) ''
      {p | a ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ b})
      (max (2 - α) (((α - 1) * (b - a) - 2 + α) ^ 2 / (4 * (α - 1) * (b - a)))) :=
  isGreatest_lower_of_diag hab (case2_max_abs_diagLower hα₁ hα₂ hab hge)

/-- Maximum of $h_2$ on $[a, b]$ in the large-interval regime equals $h_2(s^*)$. -/
theorem case2_max_diagUpper {α a b : ℝ} (hα₁ : 1 < α) (hα₂ : α ≤ 2) (hab : a < b)
    (hge : (2 - α) / (α - 1) ≤ b - a) :
    IsGreatest (diagUpper α a b '' Icc a b)
      (((α - 1) * (b - a) + (2 - α)) ^ 2 / (4 * (α - 1) * (b - a))) := by
  obtain ⟨hz_mem, hs_mem⟩ := case2_mem_Icc hα₁ hα₂ hge
  refine ⟨⟨stationaryPt α a b, ⟨hz_mem.1.trans hs_mem.1, hs_mem.2⟩,
    diagUpper_stationaryPt hα₁ hab.ne⟩, fun _ ⟨s, _, h⟩ ↦ h ▸ ?_⟩
  rw [← diagUpper_stationaryPt hα₁ hab.ne]
  linarith [diagUpper_stationaryPt_sub hα₁ hab.ne s,
    mul_nonneg (div_nonneg (sub_pos.mpr hα₁).le (sub_pos.mpr hab).le)
      (sq_nonneg (s - stationaryPt α a b))]

/-- Maximum of $|g_2|$ on $\{ (t, s) \mid a \le t \le s \le b \}$ in the large-interval regime. -/
theorem case2_max_abs_greenUpper {α a b : ℝ} (hα₁ : 1 < α) (hα₂ : α ≤ 2) (hab : a < b)
    (hge : (2 - α) / (α - 1) ≤ b - a) :
    IsGreatest ((fun p : ℝ × ℝ ↦ |greenUpper α a b p.1 p.2|) ''
      {p | a ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ b})
      (((α - 1) * (b - a) + (2 - α)) ^ 2 / (4 * (α - 1) * (b - a))) :=
  isGreatest_upper_of_diag hα₁ hα₂ hab
    (by have := sub_pos.mpr hα₁; have := sub_pos.mpr hab; positivity)
    (case2_max_diagUpper hα₁ hα₂ hab hge)

/-- Algebraic comparison $2 - \alpha \le \frac{[(\alpha - 1)(b - a) + (2 - \alpha)]^2}
{4(\alpha - 1)(b - a)}$ ($\alpha > 1$, $a < b$). -/
theorem two_sub_le_case2_bound {α a b : ℝ} (hα : 1 < α) (hab : a < b) :
    2 - α ≤ ((α - 1) * (b - a) + (2 - α)) ^ 2 / (4 * (α - 1) * (b - a)) := by
  have hden : 0 < 4 * (α - 1) * (b - a) := by
    have := sub_pos.mpr hα; have := sub_pos.mpr hab; positivity
  rw [le_div_iff₀ hden]; nlinarith [sq_nonneg ((α - 1) * (b - a) - (2 - α))]

private lemma sq_sub_div_le_sq_add_div {α a b : ℝ} (hα₁ : 1 < α) (hα₂ : α ≤ 2) (hab : a < b) :
    ((α - 1) * (b - a) - 2 + α) ^ 2 / (4 * (α - 1) * (b - a)) ≤
      ((α - 1) * (b - a) + (2 - α)) ^ 2 / (4 * (α - 1) * (b - a)) := by
  have hαb : 0 < (α - 1) * (b - a) := mul_pos (sub_pos.mpr hα₁) (sub_pos.mpr hab)
  have hprod : 0 ≤ ((α - 1) * (b - a)) * (2 - α) := mul_nonneg hαb.le (sub_nonneg.mpr hα₂)
  refine div_le_div_of_nonneg_right ?_ (by linarith)
  linarith [show ((α - 1) * (b - a) + (2 - α)) ^ 2 - ((α - 1) * (b - a) - 2 + α) ^ 2 =
    4 * (((α - 1) * (b - a)) * (2 - α)) by ring]

/-- Global maximum of $|G|$ on $[a, b]^2$ in the large-interval regime. -/
theorem case2_max_abs_greenKernel {α a b : ℝ} (hα₁ : 1 < α) (hα₂ : α ≤ 2) (hab : a < b)
    (hge : (2 - α) / (α - 1) ≤ b - a) :
    IsGreatest ((fun p : ℝ × ℝ ↦ |greenKernel α a b p.1 p.2|) '' (Icc a b ×ˢ Icc a b))
      (((α - 1) * (b - a) + (2 - α)) ^ 2 / (4 * (α - 1) * (b - a))) := by
  obtain ⟨hz_mem, hs_mem⟩ := case2_mem_Icc hα₁ hα₂ hge
  have hM₂_nn : 0 ≤ ((α - 1) * (b - a) + (2 - α)) ^ 2 / (4 * (α - 1) * (b - a)) := by
    have := sub_pos.mpr hα₁; have := sub_pos.mpr hab; positivity
  exact isGreatest_kernel_of_triangles ⟨hz_mem.1.trans hs_mem.1, hs_mem.2⟩
    (by rw [diagUpper_stationaryPt hα₁ hab.ne, abs_of_nonneg hM₂_nn])
    (max_le (two_sub_le_case2_bound hα₁ hab) (sq_sub_div_le_sq_add_div hα₁ hα₂ hab))
    (case2_max_abs_greenLower hα₁ hα₂ hab hge)
    (case2_max_abs_greenUpper hα₁ hα₂ hab hge)

end LargeIntervalRegime

section PropositionThree

/-- First regime of the global maximum of $|G|$ on $[a, b]^2$: when
$b - a < \frac{2 - \alpha}{\alpha - 1}$, the maximum is $2 - \alpha$. -/
theorem proposition_3_i {α a b : ℝ} (hα₁ : 1 < α) (hα₂ : α ≤ 2) (hab : a < b)
    (hlt : b - a < (2 - α) / (α - 1)) :
    IsGreatest ((fun p : ℝ × ℝ ↦ |greenKernel α a b p.1 p.2|) '' (Icc a b ×ˢ Icc a b))
      (2 - α) :=
  case1_max_abs_greenKernel hα₁ hα₂ hab hlt

/-- Supremum-norm formulation of the first regime: $\|G\|_{[a, b]^2} = 2 - \alpha$ when
$b - a < \frac{2 - \alpha}{\alpha - 1}$. -/
theorem proposition_3_i_supNorm {α a b : ℝ} (hα₁ : 1 < α) (hα₂ : α ≤ 2) (hab : a < b)
    (hlt : b - a < (2 - α) / (α - 1)) :
    kernelSupNormIcc a b (greenKernel α a b) = 2 - α :=
  kernelSupNormIcc_def a b _ ▸ (proposition_3_i hα₁ hα₂ hab hlt).csSup_eq

/-- Second regime of the global maximum of $|G|$ on $[a, b]^2$: when
$\frac{2 - \alpha}{\alpha - 1} \le b - a$, the maximum is
$\frac{[(\alpha - 1)(b - a) + (2 - \alpha)]^2}{4(\alpha - 1)(b - a)}$. -/
theorem proposition_3_ii {α a b : ℝ} (hα₁ : 1 < α) (hα₂ : α ≤ 2) (hab : a < b)
    (hge : (2 - α) / (α - 1) ≤ b - a) :
    IsGreatest ((fun p : ℝ × ℝ ↦ |greenKernel α a b p.1 p.2|) '' (Icc a b ×ˢ Icc a b))
      (((α - 1) * (b - a) + (2 - α)) ^ 2 / (4 * (α - 1) * (b - a))) :=
  case2_max_abs_greenKernel hα₁ hα₂ hab hge

/-- Supremum-norm formulation of the second regime:
$\|G\|_{[a, b]^2} = \frac{[(\alpha - 1)(b - a) + (2 - \alpha)]^2}{4(\alpha - 1)(b - a)}$ when
$\frac{2 - \alpha}{\alpha - 1} \le b - a$. -/
theorem proposition_3_ii_supNorm {α a b : ℝ} (hα₁ : 1 < α) (hα₂ : α ≤ 2) (hab : a < b)
    (hge : (2 - α) / (α - 1) ≤ b - a) :
    kernelSupNormIcc a b (greenKernel α a b) =
      ((α - 1) * (b - a) + (2 - α)) ^ 2 / (4 * (α - 1) * (b - a)) :=
  kernelSupNormIcc_def a b _ ▸ (proposition_3_ii hα₁ hα₂ hab hge).csSup_eq

/-- Combined two-regime maximum characterization of $|G|$ on $[a, b]^2$ for $1 < \alpha \le 2$
and $a < b$. -/
theorem proposition_3 {α a b : ℝ} (hα₁ : 1 < α) (hα₂ : α ≤ 2) (hab : a < b) :
    (b - a < (2 - α) / (α - 1) →
      IsGreatest ((fun p : ℝ × ℝ ↦ |greenKernel α a b p.1 p.2|) '' (Icc a b ×ˢ Icc a b))
        (2 - α)) ∧
    ((2 - α) / (α - 1) ≤ b - a →
      IsGreatest ((fun p : ℝ × ℝ ↦ |greenKernel α a b p.1 p.2|) '' (Icc a b ×ˢ Icc a b))
        (((α - 1) * (b - a) + (2 - α)) ^ 2 / (4 * (α - 1) * (b - a)))) :=
  ⟨fun hlt ↦ proposition_3_i hα₁ hα₂ hab hlt, fun hge ↦ proposition_3_ii hα₁ hα₂ hab hge⟩

/-- Combined two-regime uniform kernel norm evaluation $\|G\|_{[a, b]^2}$ for $1 < \alpha \le 2$
and $a < b$. -/
theorem proposition_3_supNorm {α a b : ℝ} (hα₁ : 1 < α) (hα₂ : α ≤ 2) (hab : a < b) :
    (b - a < (2 - α) / (α - 1) → kernelSupNormIcc a b (greenKernel α a b) = 2 - α) ∧
    ((2 - α) / (α - 1) ≤ b - a →
      kernelSupNormIcc a b (greenKernel α a b) =
        ((α - 1) * (b - a) + (2 - α)) ^ 2 / (4 * (α - 1) * (b - a))) :=
  ⟨fun hlt ↦ proposition_3_i_supNorm hα₁ hα₂ hab hlt,
    fun hge ↦ proposition_3_ii_supNorm hα₁ hα₂ hab hge⟩

private lemma abs_lower_lt_two_sub {α a b t₀ s : ℝ} (hα₁ : 1 < α) (hα₂ : α < 2)
    (ht₀ : t₀ ∈ Ioo a b) (has : a ≤ s) (hst : s ≤ t₀) (hs_le : s ≤ a + (2 - α) / (α - 1)) :
    |greenLower α a b t₀ s| < 2 - α := by
  have hab : a < b := ht₀.1.trans ht₀.2
  have hba : 0 < b - a := sub_pos.mpr hab
  rw [abs_of_nonpos (greenLower_bounds_of_le hα₁ hab hst ht₀.2.le hs_le).2]
  dsimp only [greenLower]; rw [caputoFabrizioGreenLower_def, ← mul_neg]
  have hfac_le : -((α - 1) * (s - a) - 2 + α) ≤ 2 - α := by
    linarith [mul_nonneg (sub_pos.mpr hα₁).le (sub_nonneg.mpr has)]
  exact (mul_le_mul_of_nonneg_left hfac_le (div_nonneg (sub_nonneg.mpr ht₀.2.le) hba.le)).trans_lt
    ((mul_lt_mul_of_pos_right ((div_lt_one hba).mpr (by linarith [ht₀.1]))
      (sub_pos.mpr hα₂)).trans_eq (one_mul _))

/-- Strict interior slice bound in the small-interval regime ($t_0 \in (a, b)$, $s \in [a, b]$). -/
theorem abs_greenKernel_lt_of_lt {α a b t₀ s : ℝ}
    (hα : 1 < α) (hlt : b - a < (2 - α) / (α - 1)) (ht₀ : t₀ ∈ Ioo a b) (hs : s ∈ Icc a b) :
    |greenKernel α a b t₀ s| < 2 - α := by
  have hab : a < b := ht₀.1.trans ht₀.2; have hba : 0 < b - a := sub_pos.mpr hab
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have h2α : 0 < 2 - α := by linarith [mul_pos hba hα1, (lt_div_iff₀ hα1).mp hlt]
  rcases le_or_gt t₀ s with hts | hst
  · rw [greenKernel_of_le ⟨ht₀.1.le, hts, hs.2⟩]
    obtain ⟨hnn, hle⟩ := greenUpper_bounds hα (by linarith) hab ht₀.1.le hts hs.2
    rw [abs_of_nonneg hnn]
    rcases hs.2.eq_or_lt with hs_eq | hsb
    · rw [hs_eq]; dsimp only [greenUpper]
      rw [caputoFabrizioGreenUpper_def, sub_self, mul_zero, zero_add]
      exact (mul_lt_mul_of_pos_right ((div_lt_one hba).mpr (sub_lt_sub_right ht₀.2 a))
        h2α).trans_eq (one_mul _)
    · have hbs := sub_lt_div_iff_lt_stationaryPt.mp hlt
      have hsq : (b - stationaryPt α a b) ^ 2 < (s - stationaryPt α a b) ^ 2 := by nlinarith
      refine hle.trans_lt (by rw [← diagUpper_right hab.ne]; linarith
        [mul_lt_mul_of_pos_left hsq (div_pos hα1 hba),
          diagUpper_stationaryPt_sub hα hab.ne s, diagUpper_stationaryPt_sub hα hab.ne b])
  · rw [greenKernel_of_lt ⟨hs.1, hst, ht₀.2.le⟩]
    exact abs_lower_lt_two_sub hα (by linarith) ht₀ hs.1 hst.le (by linarith [hs.2])

/-- Strict interior slice bound in the large-interval regime ($t_0 \in (a, b)$, $s \in [a, b]$,
$s \ne s^*$). -/
theorem abs_greenKernel_lt_of_ge {α a b t₀ s : ℝ}
    (hα₁ : 1 < α) (hα₂ : α ≤ 2) (hge : (2 - α) / (α - 1) ≤ b - a)
    (ht₀ : t₀ ∈ Ioo a b) (hs : s ∈ Icc a b) (hne : s ≠ stationaryPt α a b) :
    |greenKernel α a b t₀ s| <
      ((α - 1) * (b - a) + (2 - α)) ^ 2 / (4 * (α - 1) * (b - a)) := by
  have hab : a < b := ht₀.1.trans ht₀.2; have hba : 0 < b - a := sub_pos.mpr hab
  have hα1 : 0 < α - 1 := sub_pos.mpr hα₁
  have hM₂_pos : 0 < ((α - 1) * (b - a) + (2 - α)) ^ 2 / (4 * (α - 1) * (b - a)) :=
    div_pos (sq_pos_of_pos (add_pos_of_pos_of_nonneg (mul_pos hα1 hba) (sub_nonneg.mpr hα₂)))
      (by positivity)
  have hpos_sq := mul_pos (div_pos hα1 hba) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
  rcases le_or_gt t₀ s with hts | hst
  · rw [greenKernel_of_le ⟨ht₀.1.le, hts, hs.2⟩]
    obtain ⟨hnn, hle⟩ := greenUpper_bounds hα₁ hα₂ hab ht₀.1.le hts hs.2
    have hsub := diagUpper_stationaryPt_sub hα₁ hab.ne s
    rw [abs_of_nonneg hnn]; rw [diagUpper_stationaryPt hα₁ hab.ne] at hsub
    linarith
  · rw [greenKernel_of_lt ⟨hs.1, hst, ht₀.2.le⟩]
    rcases le_or_gt s (a + (2 - α) / (α - 1)) with hs_le | hs_gt
    · rcases hα₂.eq_or_lt with rfl | hα₂_lt
      · simpa [le_antisymm (by simpa using hs_le) hs.1,
          greenLower, caputoFabrizioGreenLower_def] using hM₂_pos
      · exact (abs_lower_lt_two_sub hα₁ hα₂_lt ht₀ hs.1 hst.le hs_le).trans_le
          (two_sub_le_case2_bound hα₁ hab)
    · obtain ⟨hnn, hle⟩ := greenLower_bounds_of_ge hα₁ hab hs_gt.le hst.le ht₀.2.le
      have hsub := diagLower_stationaryPt_sub hα₁ hab.ne s
      rw [abs_of_nonneg hnn]; rw [diagLower_stationaryPt hα₁ hab.ne] at hsub
      linarith [sq_sub_div_le_sq_add_div hα₁ hα₂ hab]

end PropositionThree

section Witnesses

/-- Small-interval witness at $\alpha = 3/2$ on $[0, 1/2]$: $\|G\|_{[0, 1/2]^2} = 1/2$. -/
theorem three_halves_half_supNorm :
    kernelSupNormIcc 0 (1 / 2) (greenKernel (3 / 2) 0 (1 / 2)) = 1 / 2 := by
  rw [proposition_3_i_supNorm (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num

/-- Critical threshold witness at $\alpha = 3/2$ on $[0, 1]$: $\|G\|_{[0, 1]^2} = 1/2$. -/
theorem three_halves_one_supNorm :
    kernelSupNormIcc 0 1 (greenKernel (3 / 2) 0 1) = 1 / 2 := by
  rw [proposition_3_ii_supNorm (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num

/-- Strict large-interval witness at $\alpha = 3/2$ on $[0, 2]$: $\|G\|_{[0, 2]^2} = 9/16$. -/
theorem three_halves_two_supNorm :
    kernelSupNormIcc 0 2 (greenKernel (3 / 2) 0 2) = 9 / 16 := by
  rw [proposition_3_ii_supNorm (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num

/-- Sign-change witness at $\alpha = 3/2$ on $[0, 1]$: $G(1/2, 0) < 0$. -/
theorem greenKernel_neg_witness : greenKernel (3 / 2) 0 1 (1 / 2) 0 < 0 := by
  rw [greenKernel_of_lt ⟨by norm_num, by norm_num, by norm_num⟩]
  dsimp only [greenLower]; rw [caputoFabrizioGreenLower_def]
  norm_num

/-- Large-interval lower-branch maximum witness at $\alpha = 3/2$ on $[0, 6]$ where the interior
stationary maximum $25/48$ strictly exceeds $2 - \alpha = 1/2$. -/
theorem case2_max_abs_greenLower_witness :
    IsGreatest ((fun p : ℝ × ℝ ↦ |greenLower (3 / 2) 0 6 p.1 p.2|) ''
      {p | (0 : ℝ) ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ 6}) (25 / 48) := by
  have h := case2_max_abs_greenLower (α := 3 / 2) (a := 0) (b := 6)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h
  exact h

end Witnesses

end Papers.arxiv_1907_06599
