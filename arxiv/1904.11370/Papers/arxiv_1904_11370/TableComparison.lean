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

public import Papers.arxiv_1904_11370.ElementaryTransforms
public import Papers.arxiv_1904_11370.TableElementary

/-!
# Appendix Table 1: Natural, Sumudu, and Laplace Comparison Columns

Closed-form natural (`naturalTransform`), Sumudu (`sumuduTransform`), and Laplace
(`LaplaceTransform.realLaplaceTransform`) transform identities for all 29 elementary rows
(Rows 1–21 and 25–32) of Appendix Table 1 in `arXiv:1904.11370v1`, complementing the Shehu
transform column in `ElementaryTransforms.lean` and `TableElementary.lean` and the four-column
special-function rows (Rows 22–24 and 33–35) in `SpecialTransforms.lean`.

## Main declarations

* Rows 1–8: `naturalTransform_one`, `sumuduTransform_one`, `realLaplaceTransform_one`,
  `naturalTransform_id`, `sumuduTransform_id`, `realLaplaceTransform_id`,
  `naturalTransform_exp`, `sumuduTransform_exp`, `realLaplaceTransform_exp`,
  `naturalTransform_sin_div`, `sumuduTransform_sin_div`, `realLaplaceTransform_sin_div`,
  `naturalTransform_cos`, `sumuduTransform_cos`, `realLaplaceTransform_cos`,
  `naturalTransform_cosh`, `sumuduTransform_cosh`, `realLaplaceTransform_cosh`,
  `naturalTransform_pow_div_factorial`, `sumuduTransform_pow_div_factorial`,
  `realLaplaceTransform_pow_div_factorial`, `naturalTransform_pow_div_gamma`,
  `sumuduTransform_pow_div_gamma`, `realLaplaceTransform_pow_div_gamma`.
* Rows 9–14: `naturalTransform_cos_one`, `sumuduTransform_cos_one`,
  `realLaplaceTransform_cos_one`, `naturalTransform_sin_one`, `sumuduTransform_sin_one`,
  `realLaplaceTransform_sin_one`, `naturalTransform_sinh_div`, `sumuduTransform_sinh_div`,
  `realLaplaceTransform_sinh_div`, `naturalTransform_exp_mul_cosh`,
  `sumuduTransform_exp_mul_cosh`, `realLaplaceTransform_exp_mul_cosh`,
  `naturalTransform_exp_mul_sinh_div`, `sumuduTransform_exp_mul_sinh_div`,
  `realLaplaceTransform_exp_mul_sinh_div`.
* Rows 15–21: `naturalTransform_mul_sin_div`, `sumuduTransform_mul_sin_div`,
  `realLaplaceTransform_mul_sin_div`, `naturalTransform_mul_cos`, `sumuduTransform_mul_cos`,
  `realLaplaceTransform_mul_cos`, `naturalTransform_sin_add_mul_cos_div`,
  `sumuduTransform_sin_add_mul_cos_div`, `realLaplaceTransform_sin_add_mul_cos_div`,
  `naturalTransform_cos_sub_half_mul_sin`, `sumuduTransform_cos_sub_half_mul_sin`,
  `realLaplaceTransform_cos_sub_half_mul_sin`, `naturalTransform_sin_sub_mul_cos_div`,
  `sumuduTransform_sin_sub_mul_cos_div`, `realLaplaceTransform_sin_sub_mul_cos_div`,
  `naturalTransform_mul_sinh_add_cosh`, `sumuduTransform_mul_sinh_add_cosh`,
  `realLaplaceTransform_mul_sinh_add_cosh`, `naturalTransform_mul_sinh_div`,
  `sumuduTransform_mul_sinh_div`, `realLaplaceTransform_mul_sinh_div`.
* Rows 25–32: `naturalTransform_table1_row25`, `sumuduTransform_table1_row25`,
  `realLaplaceTransform_table1_row25`, `naturalTransform_table1_row26`,
  `sumuduTransform_table1_row26`, `realLaplaceTransform_table1_row26`,
  `naturalTransform_table1_row27`, `sumuduTransform_table1_row27`,
  `realLaplaceTransform_table1_row27`, `naturalTransform_sq_mul_sin_div`,
  `sumuduTransform_sq_mul_sin_div`, `realLaplaceTransform_sq_mul_sin_div`,
  `naturalTransform_sq_mul_cos_div`, `sumuduTransform_sq_mul_cos_div`,
  `realLaplaceTransform_sq_mul_cos_div`, `naturalTransform_cube_mul_sin_div`,
  `sumuduTransform_cube_mul_sin_div`, `realLaplaceTransform_cube_mul_sin_div`,
  `naturalTransform_exp_sub_exp_div`, `sumuduTransform_exp_sub_exp_div`,
  `realLaplaceTransform_exp_sub_exp_div`, `naturalTransform_weighted_exp_sub_div`,
  `sumuduTransform_weighted_exp_sub_div`, `realLaplaceTransform_weighted_exp_sub_div`.

## Source correspondence

Formalizes the Natural (`\mathbb{N}`), Sumudu (`\mathbf{S}`), and Laplace (`\mathcal{L}`)
columns of Appendix Table 1 Rows 1–21 and 25–32 (`Template.tex` lines 1334–1365) of
`arXiv:1904.11370v1`.

## Formalization Notes

Proves the repaired Natural, Sumudu, and Laplace closed-form identities corresponding to the
discrepancies in Table 1 Rows 6, 9, 11, 13, 15, 16, 20, 28, and 30
(`Template.tex:1339, 1342, 1344, 1346, 1348–1349, 1353, 1361, 1363`); see
`README.md#formalization-notes` and `Papers/arxiv_1904_11370/Errata.lean`.
-/

public section

namespace Papers.arxiv_1904_11370

/-! ### Table 1 Rows 1–8 -/

/-- Table 1 Row 1 (Natural): $\mathbb{N}[1](s, u) = 1 / s$ for $s > 0$, $u > 0$. -/
theorem naturalTransform_one {s u : ℝ} (hs : 0 < s) (hu : 0 < u) :
    naturalTransform (fun _ : ℝ ↦ (1 : ℝ)) s u = 1 / s := by
  rw [naturalTransform_eq_inv_mul_shehuTransform, shehuTransform_one hs hu]
  field_simp [hu.ne']

/-- Table 1 Row 1 (Sumudu): $\mathbf{S}[1](u) = 1$ for $u > 0$. -/
theorem sumuduTransform_one {u : ℝ} (hu : 0 < u) :
    sumuduTransform (fun _ : ℝ ↦ (1 : ℝ)) u = 1 := by
  rw [sumuduTransform_eq_inv_mul_shehuTransform, shehuTransform_one one_pos hu]
  field_simp [hu.ne']

/-- Table 1 Row 1 (Laplace): $\mathcal{L}[1](s) = 1 / s$ for $s > 0$. -/
theorem realLaplaceTransform_one {s : ℝ} (hs : 0 < s) :
    LaplaceTransform.realLaplaceTransform (fun _ : ℝ ↦ (1 : ℝ)) s = 1 / s := by
  rw [← shehuTransform_u_one, shehuTransform_one hs one_pos]

/-- Table 1 Row 2 (Natural): $\mathbb{N}[t](s, u) = u / s^2$ for $s > 0$, $u > 0$. -/
theorem naturalTransform_id {s u : ℝ} (hs : 0 < s) (hu : 0 < u) :
    naturalTransform (fun t : ℝ ↦ t) s u = u / s ^ 2 := by
  rw [naturalTransform_eq_inv_mul_shehuTransform, shehuTransform_id hs hu]
  field_simp [hu.ne']

/-- Table 1 Row 2 (Sumudu): $\mathbf{S}[t](u) = u$ for $u > 0$. -/
theorem sumuduTransform_id {u : ℝ} (hu : 0 < u) :
    sumuduTransform (fun t : ℝ ↦ t) u = u := by
  rw [sumuduTransform_eq_inv_mul_shehuTransform, shehuTransform_id one_pos hu]
  field_simp [hu.ne']

/-- Table 1 Row 2 (Laplace): $\mathcal{L}[t](s) = 1 / s^2$ for $s > 0$. -/
theorem realLaplaceTransform_id {s : ℝ} (hs : 0 < s) :
    LaplaceTransform.realLaplaceTransform (fun t : ℝ ↦ t) s = 1 / s ^ 2 := by
  rw [← shehuTransform_u_one, shehuTransform_id hs one_pos, one_pow]

/-- Table 1 Row 3 (Natural): $\mathbb{N}[e^{\alpha t}](s, u) = 1 / (s - \alpha u)$ for $u > 0$,
$\alpha u < s$. -/
theorem naturalTransform_exp {s u α : ℝ} (hu : 0 < u) (hsu : α * u < s) :
    naturalTransform (fun t : ℝ ↦ Real.exp (α * t)) s u = 1 / (s - α * u) := by
  rw [naturalTransform_eq_inv_mul_shehuTransform, shehuTransform_exp hu hsu]
  field_simp [hu.ne']

/-- Table 1 Row 3 (Sumudu): $\mathbf{S}[e^{\alpha t}](u) = 1 / (1 - \alpha u)$ for $u > 0$,
$\alpha u < 1$. -/
theorem sumuduTransform_exp {u α : ℝ} (hu : 0 < u) (hαu : α * u < 1) :
    sumuduTransform (fun t : ℝ ↦ Real.exp (α * t)) u = 1 / (1 - α * u) := by
  rw [sumuduTransform_eq_inv_mul_shehuTransform, shehuTransform_exp hu hαu]
  field_simp [hu.ne']

/-- Table 1 Row 3 (Laplace): $\mathcal{L}[e^{\alpha t}](s) = 1 / (s - \alpha)$ for
$\alpha < s$. -/
theorem realLaplaceTransform_exp {s α : ℝ} (hαs : α < s) :
    LaplaceTransform.realLaplaceTransform (fun t : ℝ ↦ Real.exp (α * t)) s = 1 / (s - α) := by
  rw [← shehuTransform_u_one, shehuTransform_exp one_pos (by linarith), mul_one]

/-- Table 1 Row 4 (Natural): $\mathbb{N}[\sin(\alpha t)/\alpha](s, u) = u / (s^2 + \alpha^2 u^2)$
for $s > 0$, $u > 0$, $\alpha \neq 0$. -/
theorem naturalTransform_sin_div {s u α : ℝ} (hs : 0 < s) (hu : 0 < u) (hα : α ≠ 0) :
    naturalTransform (fun t : ℝ ↦ Real.sin (α * t) / α) s u =
      u / (s ^ 2 + α ^ 2 * u ^ 2) := by
  rw [naturalTransform_eq_inv_mul_shehuTransform, shehuTransform_sin_div hs hu hα]
  field_simp [hu.ne']

/-- Table 1 Row 4 (Sumudu): $\mathbf{S}[\sin(\alpha t)/\alpha](u) = u / (1 + \alpha^2 u^2)$
for $u > 0$, $\alpha \neq 0$. -/
theorem sumuduTransform_sin_div {u α : ℝ} (hu : 0 < u) (hα : α ≠ 0) :
    sumuduTransform (fun t : ℝ ↦ Real.sin (α * t) / α) u = u / (1 + α ^ 2 * u ^ 2) := by
  rw [sumuduTransform_eq_inv_mul_shehuTransform, shehuTransform_sin_div one_pos hu hα]
  field_simp [hu.ne']

/-- Table 1 Row 4 (Laplace): $\mathcal{L}[\sin(\alpha t)/\alpha](s) = 1 / (s^2 + \alpha^2)$
for $s > 0$, $\alpha \neq 0$. -/
theorem realLaplaceTransform_sin_div {s α : ℝ} (hs : 0 < s) (hα : α ≠ 0) :
    LaplaceTransform.realLaplaceTransform (fun t : ℝ ↦ Real.sin (α * t) / α) s =
      1 / (s ^ 2 + α ^ 2) := by
  rw [← shehuTransform_u_one, shehuTransform_sin_div hs one_pos hα]
  simp only [one_pow, mul_one]

/-- Table 1 Row 5 (Natural): $\mathbb{N}[\cos(\alpha t)](s, u) = s / (s^2 + \alpha^2 u^2)$
for $s > 0$, $u > 0$. -/
theorem naturalTransform_cos {s u : ℝ} (hs : 0 < s) (hu : 0 < u) (α : ℝ) :
    naturalTransform (fun t : ℝ ↦ Real.cos (α * t)) s u = s / (s ^ 2 + α ^ 2 * u ^ 2) := by
  rw [naturalTransform_eq_inv_mul_shehuTransform, shehuTransform_cos hs hu α]
  field_simp [hu.ne']

/-- Table 1 Row 5 (Sumudu): $\mathbf{S}[\cos(\alpha t)](u) = 1 / (1 + \alpha^2 u^2)$
for $u > 0$. -/
theorem sumuduTransform_cos {u : ℝ} (hu : 0 < u) (α : ℝ) :
    sumuduTransform (fun t : ℝ ↦ Real.cos (α * t)) u = 1 / (1 + α ^ 2 * u ^ 2) := by
  rw [sumuduTransform_eq_inv_mul_shehuTransform, shehuTransform_cos one_pos hu α]
  field_simp [hu.ne']

/-- Table 1 Row 5 (Laplace): $\mathcal{L}[\cos(\alpha t)](s) = s / (s^2 + \alpha^2)$
for $s > 0$. -/
theorem realLaplaceTransform_cos {s : ℝ} (hs : 0 < s) (α : ℝ) :
    LaplaceTransform.realLaplaceTransform (fun t : ℝ ↦ Real.cos (α * t)) s =
      s / (s ^ 2 + α ^ 2) := by
  rw [← shehuTransform_u_one, shehuTransform_cos hs one_pos α]
  simp only [one_mul, one_pow, mul_one]

/-- Table 1 Rows 6 (repaired) and 12 (Natural):
$\mathbb{N}[\cosh(\alpha t)](s, u) = s / (s^2 - \alpha^2 u^2)$ for $u > 0$, $|\alpha| u < s$. -/
theorem naturalTransform_cosh {s u α : ℝ} (hu : 0 < u) (hsu : |α| * u < s) :
    naturalTransform (fun t : ℝ ↦ Real.cosh (α * t)) s u = s / (s ^ 2 - α ^ 2 * u ^ 2) := by
  rw [naturalTransform_eq_inv_mul_shehuTransform, shehuTransform_cosh hu hsu]
  field_simp [hu.ne']

/-- Table 1 Rows 6 (repaired) and 12 (Sumudu):
$\mathbf{S}[\cosh(\alpha t)](u) = 1 / (1 - \alpha^2 u^2)$ for $u > 0$, $|\alpha| u < 1$. -/
theorem sumuduTransform_cosh {u α : ℝ} (hu : 0 < u) (hαu : |α| * u < 1) :
    sumuduTransform (fun t : ℝ ↦ Real.cosh (α * t)) u = 1 / (1 - α ^ 2 * u ^ 2) := by
  rw [sumuduTransform_eq_inv_mul_shehuTransform, shehuTransform_cosh hu hαu]
  field_simp [hu.ne']

/-- Table 1 Rows 6 (repaired) and 12 (Laplace):
$\mathcal{L}[\cosh(\alpha t)](s) = s / (s^2 - \alpha^2)$ for $|\alpha| < s$. -/
theorem realLaplaceTransform_cosh {s α : ℝ} (hαs : |α| < s) :
    LaplaceTransform.realLaplaceTransform (fun t : ℝ ↦ Real.cosh (α * t)) s =
      s / (s ^ 2 - α ^ 2) := by
  rw [← shehuTransform_u_one, shehuTransform_cosh one_pos (by linarith)]
  simp only [one_mul, one_pow, mul_one]

/-- Table 1 Row 7 (Natural): $\mathbb{N}[t^n / n!](s, u) = u^n / s^{n+1}$ for $s > 0$,
$u > 0$. -/
theorem naturalTransform_pow_div_factorial {s u : ℝ} (hs : 0 < s) (hu : 0 < u) (n : ℕ) :
    naturalTransform (fun t : ℝ ↦ t ^ n / (n.factorial : ℝ)) s u = u ^ n / s ^ (n + 1) := by
  rw [naturalTransform_eq_inv_mul_shehuTransform, shehuTransform_pow_div_factorial hs hu n,
    div_pow, pow_succ]
  field_simp [hu.ne']

/-- Table 1 Row 7 (Sumudu): $\mathbf{S}[t^n / n!](u) = u^n$ for $u > 0$. -/
theorem sumuduTransform_pow_div_factorial {u : ℝ} (hu : 0 < u) (n : ℕ) :
    sumuduTransform (fun t : ℝ ↦ t ^ n / (n.factorial : ℝ)) u = u ^ n := by
  rw [sumuduTransform_eq_inv_mul_shehuTransform, shehuTransform_pow_div_factorial one_pos hu n,
    div_one, pow_succ]
  field_simp [hu.ne']

/-- Table 1 Row 7 (Laplace): $\mathcal{L}[t^n / n!](s) = 1 / s^{n+1}$ for $s > 0$. -/
theorem realLaplaceTransform_pow_div_factorial {s : ℝ} (hs : 0 < s) (n : ℕ) :
    LaplaceTransform.realLaplaceTransform (fun t : ℝ ↦ t ^ n / (n.factorial : ℝ)) s =
      1 / s ^ (n + 1) := by
  rw [← shehuTransform_u_one, shehuTransform_pow_div_factorial hs one_pos n, div_pow, one_pow]

/-- Table 1 Row 8 (Natural): $\mathbb{N}[t^n / \Gamma(n+1)](s, u) = u^n / s^{n+1}$ for $s > 0$,
$u > 0$. -/
theorem naturalTransform_pow_div_gamma {s u : ℝ} (hs : 0 < s) (hu : 0 < u) (n : ℕ) :
    naturalTransform (fun t : ℝ ↦ t ^ n / Real.Gamma ((n : ℝ) + 1)) s u =
      u ^ n / s ^ (n + 1) := by
  rw [naturalTransform_eq_inv_mul_shehuTransform, shehuTransform_pow_div_gamma hs hu n,
    div_pow, pow_succ]
  field_simp [hu.ne']

/-- Table 1 Row 8 (Sumudu): $\mathbf{S}[t^n / \Gamma(n+1)](u) = u^n$ for $u > 0$. -/
theorem sumuduTransform_pow_div_gamma {u : ℝ} (hu : 0 < u) (n : ℕ) :
    sumuduTransform (fun t : ℝ ↦ t ^ n / Real.Gamma ((n : ℝ) + 1)) u = u ^ n := by
  rw [sumuduTransform_eq_inv_mul_shehuTransform, shehuTransform_pow_div_gamma one_pos hu n,
    div_one, pow_succ]
  field_simp [hu.ne']

/-- Table 1 Row 8 (Laplace): $\mathcal{L}[t^n / \Gamma(n+1)](s) = 1 / s^{n+1}$ for $s > 0$. -/
theorem realLaplaceTransform_pow_div_gamma {s : ℝ} (hs : 0 < s) (n : ℕ) :
    LaplaceTransform.realLaplaceTransform (fun t : ℝ ↦ t ^ n / Real.Gamma ((n : ℝ) + 1)) s =
      1 / s ^ (n + 1) := by
  rw [← shehuTransform_u_one, shehuTransform_pow_div_gamma hs one_pos n, div_pow, one_pow]

/-! ### Table 1 Rows 9–14 -/

/-- Table 1 Row 9 (Natural): $\mathbb{N}[\cos(t)](s, u) = s / (s^2 + u^2)$ for $s > 0$,
$u > 0$. -/
theorem naturalTransform_cos_one {s u : ℝ} (hs : 0 < s) (hu : 0 < u) :
    naturalTransform (fun t : ℝ ↦ Real.cos t) s u = s / (s ^ 2 + u ^ 2) := by
  rw [naturalTransform_eq_inv_mul_shehuTransform, shehuTransform_cos_one hs hu]
  field_simp [hu.ne']

/-- Table 1 Row 9 (Sumudu): $\mathbf{S}[\cos(t)](u) = 1 / (1 + u^2)$ for $u > 0$. -/
theorem sumuduTransform_cos_one {u : ℝ} (hu : 0 < u) :
    sumuduTransform (fun t : ℝ ↦ Real.cos t) u = 1 / (1 + u ^ 2) := by
  rw [sumuduTransform_eq_inv_mul_shehuTransform, shehuTransform_cos_one one_pos hu]
  field_simp [hu.ne']

/-- Table 1 Row 9 (Laplace, repaired): $\mathcal{L}[\cos(t)](s) = s / (s^2 + 1)$ for $s > 0$
(repairing the printed numerator $1$). -/
theorem realLaplaceTransform_cos_one {s : ℝ} (hs : 0 < s) :
    LaplaceTransform.realLaplaceTransform (fun t : ℝ ↦ Real.cos t) s = s / (s ^ 2 + 1) := by
  rw [← shehuTransform_u_one, shehuTransform_cos_one hs one_pos]
  simp only [one_mul, one_pow]

/-- Table 1 Row 10 (Natural): $\mathbb{N}[\sin(t)](s, u) = u / (s^2 + u^2)$ for $s > 0$,
$u > 0$. -/
theorem naturalTransform_sin_one {s u : ℝ} (hs : 0 < s) (hu : 0 < u) :
    naturalTransform (fun t : ℝ ↦ Real.sin t) s u = u / (s ^ 2 + u ^ 2) := by
  rw [naturalTransform_eq_inv_mul_shehuTransform, shehuTransform_sin_one hs hu]
  field_simp [hu.ne']

/-- Table 1 Row 10 (Sumudu): $\mathbf{S}[\sin(t)](u) = u / (1 + u^2)$ for $u > 0$. -/
theorem sumuduTransform_sin_one {u : ℝ} (hu : 0 < u) :
    sumuduTransform (fun t : ℝ ↦ Real.sin t) u = u / (1 + u ^ 2) := by
  rw [sumuduTransform_eq_inv_mul_shehuTransform, shehuTransform_sin_one one_pos hu]
  field_simp [hu.ne']

/-- Table 1 Row 10 (Laplace): $\mathcal{L}[\sin(t)](s) = 1 / (s^2 + 1)$ for $s > 0$. -/
theorem realLaplaceTransform_sin_one {s : ℝ} (hs : 0 < s) :
    LaplaceTransform.realLaplaceTransform (fun t : ℝ ↦ Real.sin t) s = 1 / (s ^ 2 + 1) := by
  rw [← shehuTransform_u_one, shehuTransform_sin_one hs one_pos]
  simp only [one_pow]

/-- Table 1 Row 11 (Natural, repaired):
$\mathbb{N}[\sinh(\alpha t)/\alpha](s, u) = u / (s^2 - \alpha^2 u^2)$ for $u > 0$,
$|\alpha| u < s$, $\alpha \neq 0$ (removing the extraneous factor $\alpha$). -/
theorem naturalTransform_sinh_div {s u α : ℝ} (hu : 0 < u) (hsu : |α| * u < s) (hα : α ≠ 0) :
    naturalTransform (fun t : ℝ ↦ Real.sinh (α * t) / α) s u =
      u / (s ^ 2 - α ^ 2 * u ^ 2) := by
  rw [naturalTransform_eq_inv_mul_shehuTransform, shehuTransform_sinh_div hu hsu hα]
  field_simp [hu.ne']

/-- Table 1 Row 11 (Sumudu, repaired):
$\mathbf{S}[\sinh(\alpha t)/\alpha](u) = u / (1 - \alpha^2 u^2)$ for $u > 0$,
$|\alpha| u < 1$, $\alpha \neq 0$ (removing the extraneous factor $\alpha u$). -/
theorem sumuduTransform_sinh_div {u α : ℝ} (hu : 0 < u) (hαu : |α| * u < 1) (hα : α ≠ 0) :
    sumuduTransform (fun t : ℝ ↦ Real.sinh (α * t) / α) u = u / (1 - α ^ 2 * u ^ 2) := by
  rw [sumuduTransform_eq_inv_mul_shehuTransform, shehuTransform_sinh_div hu hαu hα]
  field_simp [hu.ne']

/-- Table 1 Row 11 (Laplace, repaired):
$\mathcal{L}[\sinh(\alpha t)/\alpha](s) = 1 / (s^2 - \alpha^2)$ for $|\alpha| < s$,
$\alpha \neq 0$ (removing the extraneous factor $\alpha$). -/
theorem realLaplaceTransform_sinh_div {s α : ℝ} (hαs : |α| < s) (hα : α ≠ 0) :
    LaplaceTransform.realLaplaceTransform (fun t : ℝ ↦ Real.sinh (α * t) / α) s =
      1 / (s ^ 2 - α ^ 2) := by
  rw [← shehuTransform_u_one, shehuTransform_sinh_div one_pos (by linarith) hα]
  simp only [one_pow, mul_one]

/-- Table 1 Row 13 (Natural):
$\mathbb{N}[e^{\beta t}\cosh(\alpha t)](s, u) = (s - \beta u) / ((s - \beta u)^2 - \alpha^2 u^2)$
for $u > 0$, $(\beta + |\alpha|) u < s$. -/
theorem naturalTransform_exp_mul_cosh {s u α β : ℝ} (hu : 0 < u) (hsu : (β + |α|) * u < s) :
    naturalTransform (fun t : ℝ ↦ Real.exp (β * t) * Real.cosh (α * t)) s u =
      (s - β * u) / ((s - β * u) ^ 2 - α ^ 2 * u ^ 2) := by
  rw [naturalTransform_eq_inv_mul_shehuTransform, shehuTransform_exp_mul_cosh hu hsu]
  field_simp [hu.ne']

/-- Table 1 Row 13 (Sumudu, repaired):
$\mathbf{S}[e^{\beta t}\cosh(\alpha t)](u) = (1 - \beta u) / ((1 - \beta u)^2 - \alpha^2 u^2)$
for $u > 0$, $(\beta + |\alpha|) u < 1$ (substituting $s = 1$ in the denominator). -/
theorem sumuduTransform_exp_mul_cosh {u α β : ℝ} (hu : 0 < u) (hαβ : (β + |α|) * u < 1) :
    sumuduTransform (fun t : ℝ ↦ Real.exp (β * t) * Real.cosh (α * t)) u =
      (1 - β * u) / ((1 - β * u) ^ 2 - α ^ 2 * u ^ 2) := by
  rw [sumuduTransform_eq_inv_mul_shehuTransform, shehuTransform_exp_mul_cosh hu hαβ]
  field_simp [hu.ne']

/-- Table 1 Row 13 (Laplace, repaired):
$\mathcal{L}[e^{\beta t}\cosh(\alpha t)](s) = (s - \beta) / ((s - \beta)^2 - \alpha^2)$
for $\beta + |\alpha| < s$ (substituting $u = 1$ in the denominator). -/
theorem realLaplaceTransform_exp_mul_cosh {s α β : ℝ} (hαβ : β + |α| < s) :
    LaplaceTransform.realLaplaceTransform (fun t : ℝ ↦ Real.exp (β * t) * Real.cosh (α * t)) s =
      (s - β) / ((s - β) ^ 2 - α ^ 2) := by
  rw [← shehuTransform_u_one, shehuTransform_exp_mul_cosh one_pos (by linarith)]
  simp only [one_mul, one_pow, mul_one]

/-- Table 1 Row 14 (Natural):
$\mathbb{N}[e^{\beta t}\sinh(\alpha t)/\alpha](s, u) = u / ((s - \beta u)^2 - \alpha^2 u^2)$
for $u > 0$, $(\beta + |\alpha|) u < s$, $\alpha \neq 0$. -/
theorem naturalTransform_exp_mul_sinh_div {s u α β : ℝ} (hu : 0 < u) (hsu : (β + |α|) * u < s)
    (hα : α ≠ 0) :
    naturalTransform (fun t : ℝ ↦ Real.exp (β * t) * Real.sinh (α * t) / α) s u =
      u / ((s - β * u) ^ 2 - α ^ 2 * u ^ 2) := by
  rw [naturalTransform_eq_inv_mul_shehuTransform, shehuTransform_exp_mul_sinh_div hu hsu hα]
  field_simp [hu.ne']

/-- Table 1 Row 14 (Sumudu):
$\mathbf{S}[e^{\beta t}\sinh(\alpha t)/\alpha](u) = u / ((1 - \beta u)^2 - \alpha^2 u^2)$
for $u > 0$, $(\beta + |\alpha|) u < 1$, $\alpha \neq 0$. -/
theorem sumuduTransform_exp_mul_sinh_div {u α β : ℝ} (hu : 0 < u) (hαβ : (β + |α|) * u < 1)
    (hα : α ≠ 0) :
    sumuduTransform (fun t : ℝ ↦ Real.exp (β * t) * Real.sinh (α * t) / α) u =
      u / ((1 - β * u) ^ 2 - α ^ 2 * u ^ 2) := by
  rw [sumuduTransform_eq_inv_mul_shehuTransform, shehuTransform_exp_mul_sinh_div hu hαβ hα]
  field_simp [hu.ne']

/-- Table 1 Row 14 (Laplace):
$\mathcal{L}[e^{\beta t}\sinh(\alpha t)/\alpha](s) = 1 / ((s - \beta)^2 - \alpha^2)$
for $\beta + |\alpha| < s$, $\alpha \neq 0$. -/
theorem realLaplaceTransform_exp_mul_sinh_div {s α β : ℝ} (hαβ : β + |α| < s) (hα : α ≠ 0) :
    LaplaceTransform.realLaplaceTransform
        (fun t : ℝ ↦ Real.exp (β * t) * Real.sinh (α * t) / α) s =
      1 / ((s - β) ^ 2 - α ^ 2) := by
  rw [← shehuTransform_u_one, shehuTransform_exp_mul_sinh_div one_pos (by linarith) hα]
  simp only [one_pow, mul_one]

/-! ### Table 1 Rows 15–21 -/

/-- Table 1 Row 15 (Natural):
$\mathbb{N}[t\sin(\alpha t)/(2\alpha)](s, u) = u^2 s / (s^2 + \alpha^2 u^2)^2$ for $s > 0$,
$u > 0$, $\alpha \neq 0$. -/
theorem naturalTransform_mul_sin_div {s u α : ℝ} (hs : 0 < s) (hu : 0 < u) (hα : α ≠ 0) :
    naturalTransform (fun t : ℝ ↦ t * Real.sin (α * t) / (2 * α)) s u =
      u ^ 2 * s / (s ^ 2 + α ^ 2 * u ^ 2) ^ 2 := by
  rw [naturalTransform_eq_inv_mul_shehuTransform, shehuTransform_mul_sin_div hs hu hα]
  field_simp [hu.ne']

/-- Table 1 Row 15 (Sumudu, repaired):
$\mathbf{S}[t\sin(\alpha t)/(2\alpha)](u) = u^2 / (1 + \alpha^2 u^2)^2$ for $u > 0$,
$\alpha \neq 0$ (repairing the printed numerator $u^3$). -/
theorem sumuduTransform_mul_sin_div {u α : ℝ} (hu : 0 < u) (hα : α ≠ 0) :
    sumuduTransform (fun t : ℝ ↦ t * Real.sin (α * t) / (2 * α)) u =
      u ^ 2 / (1 + α ^ 2 * u ^ 2) ^ 2 := by
  rw [sumuduTransform_eq_inv_mul_shehuTransform, shehuTransform_mul_sin_div one_pos hu hα]
  field_simp [hu.ne']

/-- Table 1 Row 15 (Laplace):
$\mathcal{L}[t\sin(\alpha t)/(2\alpha)](s) = s / (s^2 + \alpha^2)^2$ for $s > 0$,
$\alpha \neq 0$. -/
theorem realLaplaceTransform_mul_sin_div {s α : ℝ} (hs : 0 < s) (hα : α ≠ 0) :
    LaplaceTransform.realLaplaceTransform (fun t : ℝ ↦ t * Real.sin (α * t) / (2 * α)) s =
      s / (s ^ 2 + α ^ 2) ^ 2 := by
  rw [← shehuTransform_u_one, shehuTransform_mul_sin_div hs one_pos hα]
  simp only [one_pow, one_mul, mul_one]

/-- Table 1 Row 16 (Natural, repaired):
$\mathbb{N}[t\cos(\alpha t)](s, u) = u(s^2 - \alpha^2 u^2) / (s^2 + \alpha^2 u^2)^2$ for $s > 0$,
$u > 0$ (without squaring $s^2 - \alpha^2 u^2$). -/
theorem naturalTransform_mul_cos {s u : ℝ} (hs : 0 < s) (hu : 0 < u) (α : ℝ) :
    naturalTransform (fun t : ℝ ↦ t * Real.cos (α * t)) s u =
      u * (s ^ 2 - α ^ 2 * u ^ 2) / (s ^ 2 + α ^ 2 * u ^ 2) ^ 2 := by
  rw [naturalTransform_eq_inv_mul_shehuTransform, shehuTransform_mul_cos hs hu α]
  field_simp [hu.ne']

/-- Table 1 Row 16 (Sumudu, repaired):
$\mathbf{S}[t\cos(\alpha t)](u) = u(1 - \alpha^2 u^2) / (1 + \alpha^2 u^2)^2$ for $u > 0$
(without squaring $1 - \alpha^2 u^2$). -/
theorem sumuduTransform_mul_cos {u : ℝ} (hu : 0 < u) (α : ℝ) :
    sumuduTransform (fun t : ℝ ↦ t * Real.cos (α * t)) u =
      u * (1 - α ^ 2 * u ^ 2) / (1 + α ^ 2 * u ^ 2) ^ 2 := by
  rw [sumuduTransform_eq_inv_mul_shehuTransform, shehuTransform_mul_cos one_pos hu α]
  field_simp [hu.ne']

/-- Table 1 Row 16 (Laplace, repaired):
$\mathcal{L}[t\cos(\alpha t)](s) = (s^2 - \alpha^2) / (s^2 + \alpha^2)^2$ for $s > 0$
(without squaring $s^2 - \alpha^2$). -/
theorem realLaplaceTransform_mul_cos {s : ℝ} (hs : 0 < s) (α : ℝ) :
    LaplaceTransform.realLaplaceTransform (fun t : ℝ ↦ t * Real.cos (α * t)) s =
      (s ^ 2 - α ^ 2) / (s ^ 2 + α ^ 2) ^ 2 := by
  rw [← shehuTransform_u_one, shehuTransform_mul_cos hs one_pos α]
  simp only [one_pow, one_mul, mul_one]

/-- Table 1 Row 17 (Natural):
$\mathbb{N}[(\sin(\alpha t) + \alpha t\cos(\alpha t))/(2\alpha)](s, u) =
u s^2 / (s^2 + \alpha^2 u^2)^2$ for $s > 0$, $u > 0$, $\alpha \neq 0$. -/
theorem naturalTransform_sin_add_mul_cos_div {s u α : ℝ} (hs : 0 < s) (hu : 0 < u) (hα : α ≠ 0) :
    naturalTransform (fun t : ℝ ↦ (Real.sin (α * t) + α * t * Real.cos (α * t)) / (2 * α)) s u =
      u * s ^ 2 / (s ^ 2 + α ^ 2 * u ^ 2) ^ 2 := by
  rw [naturalTransform_eq_inv_mul_shehuTransform, shehuTransform_sin_add_mul_cos_div hs hu hα]
  field_simp [hu.ne']

/-- Table 1 Row 17 (Sumudu):
$\mathbf{S}[(\sin(\alpha t) + \alpha t\cos(\alpha t))/(2\alpha)](u) =
u / (1 + \alpha^2 u^2)^2$ for $u > 0$, $\alpha \neq 0$. -/
theorem sumuduTransform_sin_add_mul_cos_div {u α : ℝ} (hu : 0 < u) (hα : α ≠ 0) :
    sumuduTransform (fun t : ℝ ↦ (Real.sin (α * t) + α * t * Real.cos (α * t)) / (2 * α)) u =
      u / (1 + α ^ 2 * u ^ 2) ^ 2 := by
  rw [sumuduTransform_eq_inv_mul_shehuTransform, shehuTransform_sin_add_mul_cos_div one_pos hu hα]
  field_simp [hu.ne']

/-- Table 1 Row 17 (Laplace):
$\mathcal{L}[(\sin(\alpha t) + \alpha t\cos(\alpha t))/(2\alpha)](s) =
s^2 / (s^2 + \alpha^2)^2$ for $s > 0$, $\alpha \neq 0$. -/
theorem realLaplaceTransform_sin_add_mul_cos_div {s α : ℝ} (hs : 0 < s) (hα : α ≠ 0) :
    LaplaceTransform.realLaplaceTransform
        (fun t : ℝ ↦ (Real.sin (α * t) + α * t * Real.cos (α * t)) / (2 * α)) s =
      s ^ 2 / (s ^ 2 + α ^ 2) ^ 2 := by
  rw [← shehuTransform_u_one, shehuTransform_sin_add_mul_cos_div hs one_pos hα]
  simp only [one_pow, one_mul, mul_one]

/-- Table 1 Row 18 (Natural):
$\mathbb{N}[\cos(\alpha t) - \alpha t\sin(\alpha t)/2](s, u) = s^3 / (s^2 + \alpha^2 u^2)^2$
for $s > 0$, $u > 0$. -/
theorem naturalTransform_cos_sub_half_mul_sin {s u : ℝ} (hs : 0 < s) (hu : 0 < u) (α : ℝ) :
    naturalTransform (fun t : ℝ ↦ Real.cos (α * t) - α * t * Real.sin (α * t) / 2) s u =
      s ^ 3 / (s ^ 2 + α ^ 2 * u ^ 2) ^ 2 := by
  rw [naturalTransform_eq_inv_mul_shehuTransform, shehuTransform_cos_sub_half_mul_sin hs hu α]
  field_simp [hu.ne']

/-- Table 1 Row 18 (Sumudu):
$\mathbf{S}[\cos(\alpha t) - \alpha t\sin(\alpha t)/2](u) = 1 / (1 + \alpha^2 u^2)^2$
for $u > 0$. -/
theorem sumuduTransform_cos_sub_half_mul_sin {u : ℝ} (hu : 0 < u) (α : ℝ) :
    sumuduTransform (fun t : ℝ ↦ Real.cos (α * t) - α * t * Real.sin (α * t) / 2) u =
      1 / (1 + α ^ 2 * u ^ 2) ^ 2 := by
  rw [sumuduTransform_eq_inv_mul_shehuTransform, shehuTransform_cos_sub_half_mul_sin one_pos hu α]
  field_simp [hu.ne']

/-- Table 1 Row 18 (Laplace):
$\mathcal{L}[\cos(\alpha t) - \alpha t\sin(\alpha t)/2](s) = s^3 / (s^2 + \alpha^2)^2$
for $s > 0$. -/
theorem realLaplaceTransform_cos_sub_half_mul_sin {s : ℝ} (hs : 0 < s) (α : ℝ) :
    LaplaceTransform.realLaplaceTransform
        (fun t : ℝ ↦ Real.cos (α * t) - α * t * Real.sin (α * t) / 2) s =
      s ^ 3 / (s ^ 2 + α ^ 2) ^ 2 := by
  rw [← shehuTransform_u_one, shehuTransform_cos_sub_half_mul_sin hs one_pos α]
  simp only [one_pow, one_mul, mul_one]

/-- Table 1 Row 19 (Natural):
$\mathbb{N}[(\sin(\alpha t) - \alpha t\cos(\alpha t))/(2\alpha^3)](s, u) =
u^3 / (s^2 + \alpha^2 u^2)^2$ for $s > 0$, $u > 0$, $\alpha \neq 0$. -/
theorem naturalTransform_sin_sub_mul_cos_div {s u α : ℝ} (hs : 0 < s) (hu : 0 < u) (hα : α ≠ 0) :
    naturalTransform (fun t : ℝ ↦ (Real.sin (α * t) - α * t * Real.cos (α * t)) / (2 * α ^ 3))
        s u =
      u ^ 3 / (s ^ 2 + α ^ 2 * u ^ 2) ^ 2 := by
  rw [naturalTransform_eq_inv_mul_shehuTransform, shehuTransform_sin_sub_mul_cos_div hs hu hα]
  field_simp [hu.ne']

/-- Table 1 Row 19 (Sumudu):
$\mathbf{S}[(\sin(\alpha t) - \alpha t\cos(\alpha t))/(2\alpha^3)](u) =
u^3 / (1 + \alpha^2 u^2)^2$ for $u > 0$, $\alpha \neq 0$. -/
theorem sumuduTransform_sin_sub_mul_cos_div {u α : ℝ} (hu : 0 < u) (hα : α ≠ 0) :
    sumuduTransform (fun t : ℝ ↦ (Real.sin (α * t) - α * t * Real.cos (α * t)) / (2 * α ^ 3)) u =
      u ^ 3 / (1 + α ^ 2 * u ^ 2) ^ 2 := by
  rw [sumuduTransform_eq_inv_mul_shehuTransform, shehuTransform_sin_sub_mul_cos_div one_pos hu hα]
  field_simp [hu.ne']

/-- Table 1 Row 19 (Laplace):
$\mathcal{L}[(\sin(\alpha t) - \alpha t\cos(\alpha t))/(2\alpha^3)](s) =
1 / (s^2 + \alpha^2)^2$ for $s > 0$, $\alpha \neq 0$. -/
theorem realLaplaceTransform_sin_sub_mul_cos_div {s α : ℝ} (hs : 0 < s) (hα : α ≠ 0) :
    LaplaceTransform.realLaplaceTransform
        (fun t : ℝ ↦ (Real.sin (α * t) - α * t * Real.cos (α * t)) / (2 * α ^ 3)) s =
      1 / (s ^ 2 + α ^ 2) ^ 2 := by
  rw [← shehuTransform_u_one, shehuTransform_sin_sub_mul_cos_div hs one_pos hα]
  simp only [one_pow, mul_one]

/-- Table 1 Row 20 (Natural):
$\mathbb{N}[t\sinh(\alpha t) + t\cosh(\alpha t)](s, u) = u / (s - \alpha u)^2$ for $u > 0$,
$\alpha u < s$. -/
theorem naturalTransform_mul_sinh_add_cosh {s u α : ℝ} (hu : 0 < u) (hsu : α * u < s) :
    naturalTransform (fun t : ℝ ↦ t * Real.sinh (α * t) + t * Real.cosh (α * t)) s u =
      u / (s - α * u) ^ 2 := by
  rw [naturalTransform_eq_inv_mul_shehuTransform, shehuTransform_mul_sinh_add_cosh hu hsu]
  field_simp [hu.ne']

/-- Table 1 Row 20 (Sumudu, repaired):
$\mathbf{S}[t\sinh(\alpha t) + t\cosh(\alpha t)](u) = u / (1 - \alpha u)^2$ for $u > 0$,
$\alpha u < 1$ (repairing the printed numerator $u^2$). -/
theorem sumuduTransform_mul_sinh_add_cosh {u α : ℝ} (hu : 0 < u) (hαu : α * u < 1) :
    sumuduTransform (fun t : ℝ ↦ t * Real.sinh (α * t) + t * Real.cosh (α * t)) u =
      u / (1 - α * u) ^ 2 := by
  rw [sumuduTransform_eq_inv_mul_shehuTransform, shehuTransform_mul_sinh_add_cosh hu hαu]
  field_simp [hu.ne']

/-- Table 1 Row 20 (Laplace):
$\mathcal{L}[t\sinh(\alpha t) + t\cosh(\alpha t)](s) = 1 / (s - \alpha)^2$ for $\alpha < s$. -/
theorem realLaplaceTransform_mul_sinh_add_cosh {s α : ℝ} (hαs : α < s) :
    LaplaceTransform.realLaplaceTransform
        (fun t : ℝ ↦ t * Real.sinh (α * t) + t * Real.cosh (α * t)) s =
      1 / (s - α) ^ 2 := by
  rw [← shehuTransform_u_one, shehuTransform_mul_sinh_add_cosh one_pos (by linarith)]
  simp only [one_pow, mul_one]

/-- Table 1 Row 21 (Natural):
$\mathbb{N}[t\sinh(\alpha t)/(2\alpha)](s, u) = u^2 s / (s^2 - \alpha^2 u^2)^2$ for $u > 0$,
$|\alpha| u < s$, $\alpha \neq 0$. -/
theorem naturalTransform_mul_sinh_div {s u α : ℝ} (hu : 0 < u) (hsu : |α| * u < s) (hα : α ≠ 0) :
    naturalTransform (fun t : ℝ ↦ t * Real.sinh (α * t) / (2 * α)) s u =
      u ^ 2 * s / (s ^ 2 - α ^ 2 * u ^ 2) ^ 2 := by
  rw [naturalTransform_eq_inv_mul_shehuTransform, shehuTransform_mul_sinh_div hu hsu hα]
  field_simp [hu.ne']

/-- Table 1 Row 21 (Sumudu):
$\mathbf{S}[t\sinh(\alpha t)/(2\alpha)](u) = u^2 / (1 - \alpha^2 u^2)^2$ for $u > 0$,
$|\alpha| u < 1$, $\alpha \neq 0$. -/
theorem sumuduTransform_mul_sinh_div {u α : ℝ} (hu : 0 < u) (hαu : |α| * u < 1) (hα : α ≠ 0) :
    sumuduTransform (fun t : ℝ ↦ t * Real.sinh (α * t) / (2 * α)) u =
      u ^ 2 / (1 - α ^ 2 * u ^ 2) ^ 2 := by
  rw [sumuduTransform_eq_inv_mul_shehuTransform, shehuTransform_mul_sinh_div hu hαu hα]
  field_simp [hu.ne']

/-- Table 1 Row 21 (Laplace):
$\mathcal{L}[t\sinh(\alpha t)/(2\alpha)](s) = s / (s^2 - \alpha^2)^2$ for $|\alpha| < s$,
$\alpha \neq 0$. -/
theorem realLaplaceTransform_mul_sinh_div {s α : ℝ} (hαs : |α| < s) (hα : α ≠ 0) :
    LaplaceTransform.realLaplaceTransform (fun t : ℝ ↦ t * Real.sinh (α * t) / (2 * α)) s =
      s / (s ^ 2 - α ^ 2) ^ 2 := by
  rw [← shehuTransform_u_one, shehuTransform_mul_sinh_div one_pos (by linarith) hα]
  simp only [one_pow, one_mul, mul_one]

/-! ### Table 1 Rows 25–32 -/

/-- Table 1 Row 25 (Natural):
$\mathbb{N}[((3 - \alpha^2 t^2)\sin(\alpha t) - 3\alpha t\cos(\alpha t))/(8\alpha^5)](s, u) =
u^5 / (s^2 + \alpha^2 u^2)^3$ for $s > 0$, $u > 0$, $\alpha \neq 0$. -/
theorem naturalTransform_table1_row25 {s u α : ℝ} (hs : 0 < s) (hu : 0 < u) (hα : α ≠ 0) :
    naturalTransform
        (fun t : ℝ ↦
          ((3 - α ^ 2 * t ^ 2) * Real.sin (α * t) - 3 * α * t * Real.cos (α * t)) / (8 * α ^ 5))
        s u =
      u ^ 5 / (s ^ 2 + α ^ 2 * u ^ 2) ^ 3 := by
  rw [naturalTransform_eq_inv_mul_shehuTransform, shehuTransform_table1_row25 hs hu hα]
  field_simp [hu.ne']

/-- Table 1 Row 25 (Sumudu):
$\mathbf{S}[((3 - \alpha^2 t^2)\sin(\alpha t) - 3\alpha t\cos(\alpha t))/(8\alpha^5)](u) =
u^5 / (1 + \alpha^2 u^2)^3$ for $u > 0$, $\alpha \neq 0$. -/
theorem sumuduTransform_table1_row25 {u α : ℝ} (hu : 0 < u) (hα : α ≠ 0) :
    sumuduTransform
        (fun t : ℝ ↦
          ((3 - α ^ 2 * t ^ 2) * Real.sin (α * t) - 3 * α * t * Real.cos (α * t)) / (8 * α ^ 5))
        u =
      u ^ 5 / (1 + α ^ 2 * u ^ 2) ^ 3 := by
  rw [sumuduTransform_eq_inv_mul_shehuTransform, shehuTransform_table1_row25 one_pos hu hα]
  field_simp [hu.ne']

/-- Table 1 Row 25 (Laplace):
$\mathcal{L}[((3 - \alpha^2 t^2)\sin(\alpha t) - 3\alpha t\cos(\alpha t))/(8\alpha^5)](s) =
1 / (s^2 + \alpha^2)^3$ for $s > 0$, $\alpha \neq 0$. -/
theorem realLaplaceTransform_table1_row25 {s α : ℝ} (hs : 0 < s) (hα : α ≠ 0) :
    LaplaceTransform.realLaplaceTransform
        (fun t : ℝ ↦
          ((3 - α ^ 2 * t ^ 2) * Real.sin (α * t) - 3 * α * t * Real.cos (α * t)) / (8 * α ^ 5))
        s =
      1 / (s ^ 2 + α ^ 2) ^ 3 := by
  rw [← shehuTransform_u_one, shehuTransform_table1_row25 hs one_pos hα]
  simp only [one_pow, mul_one]

/-- Table 1 Row 26 (Natural):
$\mathbb{N}[((3 - \alpha^2 t^2)\sin(\alpha t) + 5\alpha t\cos(\alpha t))/(8\alpha)](s, u) =
u s^4 / (s^2 + \alpha^2 u^2)^3$ for $s > 0$, $u > 0$, $\alpha \neq 0$. -/
theorem naturalTransform_table1_row26 {s u α : ℝ} (hs : 0 < s) (hu : 0 < u) (hα : α ≠ 0) :
    naturalTransform
        (fun t : ℝ ↦
          ((3 - α ^ 2 * t ^ 2) * Real.sin (α * t) + 5 * α * t * Real.cos (α * t)) / (8 * α))
        s u =
      u * s ^ 4 / (s ^ 2 + α ^ 2 * u ^ 2) ^ 3 := by
  rw [naturalTransform_eq_inv_mul_shehuTransform, shehuTransform_table1_row26 hs hu hα]
  field_simp [hu.ne']

/-- Table 1 Row 26 (Sumudu):
$\mathbf{S}[((3 - \alpha^2 t^2)\sin(\alpha t) + 5\alpha t\cos(\alpha t))/(8\alpha)](u) =
u / (1 + \alpha^2 u^2)^3$ for $u > 0$, $\alpha \neq 0$. -/
theorem sumuduTransform_table1_row26 {u α : ℝ} (hu : 0 < u) (hα : α ≠ 0) :
    sumuduTransform
        (fun t : ℝ ↦
          ((3 - α ^ 2 * t ^ 2) * Real.sin (α * t) + 5 * α * t * Real.cos (α * t)) / (8 * α))
        u =
      u / (1 + α ^ 2 * u ^ 2) ^ 3 := by
  rw [sumuduTransform_eq_inv_mul_shehuTransform, shehuTransform_table1_row26 one_pos hu hα]
  field_simp [hu.ne']

/-- Table 1 Row 26 (Laplace):
$\mathcal{L}[((3 - \alpha^2 t^2)\sin(\alpha t) + 5\alpha t\cos(\alpha t))/(8\alpha)](s) =
s^4 / (s^2 + \alpha^2)^3$ for $s > 0$, $\alpha \neq 0$. -/
theorem realLaplaceTransform_table1_row26 {s α : ℝ} (hs : 0 < s) (hα : α ≠ 0) :
    LaplaceTransform.realLaplaceTransform
        (fun t : ℝ ↦
          ((3 - α ^ 2 * t ^ 2) * Real.sin (α * t) + 5 * α * t * Real.cos (α * t)) / (8 * α))
        s =
      s ^ 4 / (s ^ 2 + α ^ 2) ^ 3 := by
  rw [← shehuTransform_u_one, shehuTransform_table1_row26 hs one_pos hα]
  simp only [one_pow, one_mul, mul_one]

/-- Table 1 Row 27 (Natural):
$\mathbb{N}[((8 - \alpha^2 t^2)\cos(\alpha t) - 7\alpha t\sin(\alpha t))/8](s, u) =
s^5 / (s^2 + \alpha^2 u^2)^3$ for $s > 0$, $u > 0$. -/
theorem naturalTransform_table1_row27 {s u : ℝ} (hs : 0 < s) (hu : 0 < u) (α : ℝ) :
    naturalTransform
        (fun t : ℝ ↦
          ((8 - α ^ 2 * t ^ 2) * Real.cos (α * t) - 7 * α * t * Real.sin (α * t)) / 8)
        s u =
      s ^ 5 / (s ^ 2 + α ^ 2 * u ^ 2) ^ 3 := by
  rw [naturalTransform_eq_inv_mul_shehuTransform, shehuTransform_table1_row27 hs hu α]
  field_simp [hu.ne']

/-- Table 1 Row 27 (Sumudu):
$\mathbf{S}[((8 - \alpha^2 t^2)\cos(\alpha t) - 7\alpha t\sin(\alpha t))/8](u) =
1 / (1 + \alpha^2 u^2)^3$ for $u > 0$. -/
theorem sumuduTransform_table1_row27 {u : ℝ} (hu : 0 < u) (α : ℝ) :
    sumuduTransform
        (fun t : ℝ ↦
          ((8 - α ^ 2 * t ^ 2) * Real.cos (α * t) - 7 * α * t * Real.sin (α * t)) / 8)
        u =
      1 / (1 + α ^ 2 * u ^ 2) ^ 3 := by
  rw [sumuduTransform_eq_inv_mul_shehuTransform, shehuTransform_table1_row27 one_pos hu α]
  field_simp [hu.ne']

/-- Table 1 Row 27 (Laplace):
$\mathcal{L}[((8 - \alpha^2 t^2)\cos(\alpha t) - 7\alpha t\sin(\alpha t))/8](s) =
s^5 / (s^2 + \alpha^2)^3$ for $s > 0$. -/
theorem realLaplaceTransform_table1_row27 {s : ℝ} (hs : 0 < s) (α : ℝ) :
    LaplaceTransform.realLaplaceTransform
        (fun t : ℝ ↦
          ((8 - α ^ 2 * t ^ 2) * Real.cos (α * t) - 7 * α * t * Real.sin (α * t)) / 8)
        s =
      s ^ 5 / (s ^ 2 + α ^ 2) ^ 3 := by
  rw [← shehuTransform_u_one, shehuTransform_table1_row27 hs one_pos α]
  simp only [one_pow, one_mul, mul_one]

/-- Table 1 Row 28 (Natural, repaired):
$\mathbb{N}[t^2\sin(\alpha t)/(2\alpha)](s, u) =
u^3(3s^2 - \alpha^2 u^2) / (s^2 + \alpha^2 u^2)^3$ for $s > 0$, $u > 0$, $\alpha \neq 0$
(repairing the inner $u^3$ exponent to $u^2$). -/
theorem naturalTransform_sq_mul_sin_div {s u α : ℝ} (hs : 0 < s) (hu : 0 < u) (hα : α ≠ 0) :
    naturalTransform (fun t : ℝ ↦ t ^ 2 * Real.sin (α * t) / (2 * α)) s u =
      u ^ 3 * (3 * s ^ 2 - α ^ 2 * u ^ 2) / (s ^ 2 + α ^ 2 * u ^ 2) ^ 3 := by
  rw [naturalTransform_eq_inv_mul_shehuTransform, shehuTransform_sq_mul_sin_div hs hu hα]
  field_simp [hu.ne']

/-- Table 1 Row 28 (Sumudu, repaired):
$\mathbf{S}[t^2\sin(\alpha t)/(2\alpha)](u) =
u^3(3 - \alpha^2 u^2) / (1 + \alpha^2 u^2)^3$ for $u > 0$, $\alpha \neq 0$
(repairing the printed sign $-3 + \alpha^2 u^2$). -/
theorem sumuduTransform_sq_mul_sin_div {u α : ℝ} (hu : 0 < u) (hα : α ≠ 0) :
    sumuduTransform (fun t : ℝ ↦ t ^ 2 * Real.sin (α * t) / (2 * α)) u =
      u ^ 3 * (3 - α ^ 2 * u ^ 2) / (1 + α ^ 2 * u ^ 2) ^ 3 := by
  rw [sumuduTransform_eq_inv_mul_shehuTransform, shehuTransform_sq_mul_sin_div one_pos hu hα]
  field_simp [hu.ne']

/-- Table 1 Row 28 (Laplace):
$\mathcal{L}[t^2\sin(\alpha t)/(2\alpha)](s) = (3s^2 - \alpha^2) / (s^2 + \alpha^2)^3$
for $s > 0$, $\alpha \neq 0$. -/
theorem realLaplaceTransform_sq_mul_sin_div {s α : ℝ} (hs : 0 < s) (hα : α ≠ 0) :
    LaplaceTransform.realLaplaceTransform (fun t : ℝ ↦ t ^ 2 * Real.sin (α * t) / (2 * α)) s =
      (3 * s ^ 2 - α ^ 2) / (s ^ 2 + α ^ 2) ^ 3 := by
  rw [← shehuTransform_u_one, shehuTransform_sq_mul_sin_div hs one_pos hα]
  simp only [one_pow, one_mul, mul_one]

/-- Table 1 Row 29 (Natural):
$\mathbb{N}[t^2\cos(\alpha t)/2](s, u) =
u^2(s^3 - 3\alpha^2 u^2 s) / (s^2 + \alpha^2 u^2)^3$ for $s > 0$, $u > 0$. -/
theorem naturalTransform_sq_mul_cos_div {s u : ℝ} (hs : 0 < s) (hu : 0 < u) (α : ℝ) :
    naturalTransform (fun t : ℝ ↦ t ^ 2 * Real.cos (α * t) / 2) s u =
      u ^ 2 * (s ^ 3 - 3 * α ^ 2 * u ^ 2 * s) / (s ^ 2 + α ^ 2 * u ^ 2) ^ 3 := by
  rw [naturalTransform_eq_inv_mul_shehuTransform, shehuTransform_sq_mul_cos_div hs hu α]
  field_simp [hu.ne']

/-- Table 1 Row 29 (Sumudu):
$\mathbf{S}[t^2\cos(\alpha t)/2](u) = u^2(1 - 3\alpha^2 u^2) / (1 + \alpha^2 u^2)^3$
for $u > 0$. -/
theorem sumuduTransform_sq_mul_cos_div {u : ℝ} (hu : 0 < u) (α : ℝ) :
    sumuduTransform (fun t : ℝ ↦ t ^ 2 * Real.cos (α * t) / 2) u =
      u ^ 2 * (1 - 3 * α ^ 2 * u ^ 2) / (1 + α ^ 2 * u ^ 2) ^ 3 := by
  rw [sumuduTransform_eq_inv_mul_shehuTransform, shehuTransform_sq_mul_cos_div one_pos hu α]
  field_simp [hu.ne']

/-- Table 1 Row 29 (Laplace):
$\mathcal{L}[t^2\cos(\alpha t)/2](s) = (s^3 - 3\alpha^2 s) / (s^2 + \alpha^2)^3$
for $s > 0$. -/
theorem realLaplaceTransform_sq_mul_cos_div {s : ℝ} (hs : 0 < s) (α : ℝ) :
    LaplaceTransform.realLaplaceTransform (fun t : ℝ ↦ t ^ 2 * Real.cos (α * t) / 2) s =
      (s ^ 3 - 3 * α ^ 2 * s) / (s ^ 2 + α ^ 2) ^ 3 := by
  rw [← shehuTransform_u_one, shehuTransform_sq_mul_cos_div hs one_pos α]
  simp only [one_pow, one_mul, mul_one]

/-- Table 1 Row 30 (Natural, repaired):
$\mathbb{N}[t^3\sin(\alpha t)/(24\alpha)](s, u) =
s u^4 (s^2 - \alpha^2 u^2) / (s^2 + \alpha^2 u^2)^4$ for $s > 0$, $u > 0$, $\alpha \neq 0$
(repairing $(s - \alpha u)^2$ to $s^2 - \alpha^2 u^2$). -/
theorem naturalTransform_cube_mul_sin_div {s u α : ℝ} (hs : 0 < s) (hu : 0 < u) (hα : α ≠ 0) :
    naturalTransform (fun t : ℝ ↦ t ^ 3 * Real.sin (α * t) / (24 * α)) s u =
      s * u ^ 4 * (s ^ 2 - α ^ 2 * u ^ 2) / (s ^ 2 + α ^ 2 * u ^ 2) ^ 4 := by
  rw [naturalTransform_eq_inv_mul_shehuTransform, shehuTransform_cube_mul_sin_div hs hu hα]
  field_simp [hu.ne']

/-- Table 1 Row 30 (Sumudu, repaired):
$\mathbf{S}[t^3\sin(\alpha t)/(24\alpha)](u) =
u^4 (1 - \alpha^2 u^2) / (1 + \alpha^2 u^2)^4$ for $u > 0$, $\alpha \neq 0$
(repairing $(1 - \alpha u)^2$ to $1 - \alpha^2 u^2$). -/
theorem sumuduTransform_cube_mul_sin_div {u α : ℝ} (hu : 0 < u) (hα : α ≠ 0) :
    sumuduTransform (fun t : ℝ ↦ t ^ 3 * Real.sin (α * t) / (24 * α)) u =
      u ^ 4 * (1 - α ^ 2 * u ^ 2) / (1 + α ^ 2 * u ^ 2) ^ 4 := by
  rw [sumuduTransform_eq_inv_mul_shehuTransform, shehuTransform_cube_mul_sin_div one_pos hu hα]
  field_simp [hu.ne']

/-- Table 1 Row 30 (Laplace, repaired):
$\mathcal{L}[t^3\sin(\alpha t)/(24\alpha)](s) = s(s^2 - \alpha^2) / (s^2 + \alpha^2)^4$
for $s > 0$, $\alpha \neq 0$ (repairing $(s - \alpha)^2$ to $s^2 - \alpha^2$). -/
theorem realLaplaceTransform_cube_mul_sin_div {s α : ℝ} (hs : 0 < s) (hα : α ≠ 0) :
    LaplaceTransform.realLaplaceTransform (fun t : ℝ ↦ t ^ 3 * Real.sin (α * t) / (24 * α)) s =
      s * (s ^ 2 - α ^ 2) / (s ^ 2 + α ^ 2) ^ 4 := by
  rw [← shehuTransform_u_one, shehuTransform_cube_mul_sin_div hs one_pos hα]
  simp only [one_pow, mul_one]

/-- Table 1 Row 31 (Natural):
$\mathbb{N}[(e^{\beta t} - e^{\alpha t})/(\beta - \alpha)](s, u) =
u / ((s - \alpha u)(s - \beta u))$ for $u > 0$, $\alpha u < s$, $\beta u < s$,
$\beta \neq \alpha$. -/
theorem naturalTransform_exp_sub_exp_div {s u α β : ℝ} (hu : 0 < u) (hα : α * u < s)
    (hβ : β * u < s) (hne : β ≠ α) :
    naturalTransform (fun t : ℝ ↦ (Real.exp (β * t) - Real.exp (α * t)) / (β - α)) s u =
      u / ((s - α * u) * (s - β * u)) := by
  rw [naturalTransform_eq_inv_mul_shehuTransform, shehuTransform_exp_sub_exp_div hu hα hβ hne]
  field_simp [hu.ne']

/-- Table 1 Row 31 (Sumudu):
$\mathbf{S}[(e^{\beta t} - e^{\alpha t})/(\beta - \alpha)](u) =
u / ((1 - \alpha u)(1 - \beta u))$ for $u > 0$, $\alpha u < 1$, $\beta u < 1$,
$\beta \neq \alpha$. -/
theorem sumuduTransform_exp_sub_exp_div {u α β : ℝ} (hu : 0 < u) (hα : α * u < 1)
    (hβ : β * u < 1) (hne : β ≠ α) :
    sumuduTransform (fun t : ℝ ↦ (Real.exp (β * t) - Real.exp (α * t)) / (β - α)) u =
      u / ((1 - α * u) * (1 - β * u)) := by
  rw [sumuduTransform_eq_inv_mul_shehuTransform, shehuTransform_exp_sub_exp_div hu hα hβ hne]
  field_simp [hu.ne']

/-- Table 1 Row 31 (Laplace):
$\mathcal{L}[(e^{\beta t} - e^{\alpha t})/(\beta - \alpha)](s) =
1 / ((s - \alpha)(s - \beta))$ for $\alpha < s$, $\beta < s$, $\beta \neq \alpha$. -/
theorem realLaplaceTransform_exp_sub_exp_div {s α β : ℝ} (hα : α < s) (hβ : β < s)
    (hne : β ≠ α) :
    LaplaceTransform.realLaplaceTransform
        (fun t : ℝ ↦ (Real.exp (β * t) - Real.exp (α * t)) / (β - α)) s =
      1 / ((s - α) * (s - β)) := by
  rw [← shehuTransform_u_one,
    shehuTransform_exp_sub_exp_div one_pos (by linarith) (by linarith) hne]
  simp only [one_pow, mul_one]

/-- Table 1 Row 32 (Natural):
$\mathbb{N}[(\beta e^{\beta t} - \alpha e^{\alpha t})/(\beta - \alpha)](s, u) =
s / ((s - \alpha u)(s - \beta u))$ for $u > 0$, $\alpha u < s$, $\beta u < s$,
$\beta \neq \alpha$. -/
theorem naturalTransform_weighted_exp_sub_div {s u α β : ℝ} (hu : 0 < u) (hα : α * u < s)
    (hβ : β * u < s) (hne : β ≠ α) :
    naturalTransform
        (fun t : ℝ ↦ (β * Real.exp (β * t) - α * Real.exp (α * t)) / (β - α)) s u =
      s / ((s - α * u) * (s - β * u)) := by
  rw [naturalTransform_eq_inv_mul_shehuTransform,
    shehuTransform_weighted_exp_sub_div hu hα hβ hne]
  field_simp [hu.ne']

/-- Table 1 Row 32 (Sumudu):
$\mathbf{S}[(\beta e^{\beta t} - \alpha e^{\alpha t})/(\beta - \alpha)](u) =
1 / ((1 - \alpha u)(1 - \beta u))$ for $u > 0$, $\alpha u < 1$, $\beta u < 1$,
$\beta \neq \alpha$. -/
theorem sumuduTransform_weighted_exp_sub_div {u α β : ℝ} (hu : 0 < u) (hα : α * u < 1)
    (hβ : β * u < 1) (hne : β ≠ α) :
    sumuduTransform
        (fun t : ℝ ↦ (β * Real.exp (β * t) - α * Real.exp (α * t)) / (β - α)) u =
      1 / ((1 - α * u) * (1 - β * u)) := by
  rw [sumuduTransform_eq_inv_mul_shehuTransform,
    shehuTransform_weighted_exp_sub_div hu hα hβ hne]
  field_simp [hu.ne']

/-- Table 1 Row 32 (Laplace):
$\mathcal{L}[(\beta e^{\beta t} - \alpha e^{\alpha t})/(\beta - \alpha)](s) =
s / ((s - \alpha)(s - \beta))$ for $\alpha < s$, $\beta < s$, $\beta \neq \alpha$. -/
theorem realLaplaceTransform_weighted_exp_sub_div {s α β : ℝ} (hα : α < s) (hβ : β < s)
    (hne : β ≠ α) :
    LaplaceTransform.realLaplaceTransform
        (fun t : ℝ ↦ (β * Real.exp (β * t) - α * Real.exp (α * t)) / (β - α)) s =
      s / ((s - α) * (s - β)) := by
  rw [← shehuTransform_u_one,
    shehuTransform_weighted_exp_sub_div one_pos (by linarith) (by linarith) hne]
  simp only [one_mul, mul_one]

end Papers.arxiv_1904_11370

end
