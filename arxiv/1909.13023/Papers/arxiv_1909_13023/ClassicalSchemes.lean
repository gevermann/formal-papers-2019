module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Samala Rathan, G. Naga Raju, Ashlesha A. Bhise, "Simple smoothness indicator WENO-Z scheme for
hyperbolic conservation laws", arXiv:1909.13023, https://arxiv.org/abs/1909.13023 (DOI:
10.1016/j.apnum.2020.06.006). Original paper copyright (c) 2019 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.NumericalAnalysis.FiniteDifference.Weno
public import PaperLib.NumericalAnalysis.FiniteDifference.Weno5

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Classical Fifth-Order WENO Schemes (WENO-LOC and WENO-JS5)

Formalization of Sections 2.1–2.3 of Rathan, Raju, and Bhise (`arXiv:1909.13023v1`).

## Main declarations

* Section 2.1 (`\label{fs}`, `p^1`): `deriv_lfFluxPos_nonneg`, `deriv_lfFluxNeg_nonpos`,
  `lfFlux_splitting_consistent`, `weno5SubPoly1Literal`,
  `erratum_subPoly1Literal_counterexample`.
* Section 2.2:
  `wenoLocAlpha`, `wenoLocWeight`, `wenoLocAlpha_pos`, `wenoLocWeight_pos`,
  `sum_wenoLocWeight_eq_one`, `wenoLocWeight_lt_one`, `wenoLocWeight_const`,
  `weno5LocBeta_zero_taylor_isBigO`, `weno5LocBeta_one_taylor_isBigO`,
  `weno5LocBeta_two_taylor_isBigO`, `erratum_wenoLocBeta_taylor_dx5_counterexample`,
  `wenoLocWeight_taylor_isBigO`, `wenoLocWeight_sub_linear_isBigO`,
  `erratum_wenoLocWeight_WL1_counterexample`, `wenoLoc_smooth_fourth_order`.
* Section 2.3: `wenoJSAlpha`,
  `wenoJSWeight`, `wenoJSAlpha_pos`, `wenoJSWeight_pos`, `sum_wenoJSWeight_eq_one`,
  `wenoJSWeight_lt_one`, `wenoJSWeight_const`, `weno5JSBeta_zero_taylor_isBigO`,
  `weno5JSBeta_one_taylor_isBigO`, `weno5JSBeta_two_taylor_isBigO`, `wenoJSWeight_taylor_isBigO`,
  `erratum_wenoJSWeight_WJS12_counterexample`, `wenoJS_smooth_fifth_order`.

## Formalization Notes

1. Section 2.1 (`p^1`): prints `26 f_{i-1}` instead of `26 f_i`.
2. Section 2.2: omits `\mp (2/3) f'_i f^{(4)}_i \Delta x^5` in
   `\beta_0, \beta_2`.
3. Section 2.2: prints `(2/5, 0, -6/5)` instead of `(12/25, 12/25, -24/25)`.
4. Section 2.3: prints `f''_i / f'_i` instead of `f'''_i / f'_i`.
-/

@[expose] public section

namespace Papers.arxiv_1909_13023

open NumericalAnalysis Filter Topology Polynomial

/-! ### Private Asymptotics, Stencil-Taylor, and Nonlinear-Weight Ratio Helpers -/

section Helpers

private lemma fin3_cases : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2
  | 0 => Or.inl rfl | 1 => Or.inr (Or.inl rfl) | 2 => Or.inr (Or.inr rfl)

private lemma isBigO_pow_of_le {l : Filter ℝ} (hl : l ≤ 𝓝 (0 : ℝ)) {m n : ℕ} (hmn : m ≤ n) :
    (fun h : ℝ ↦ h ^ n) =O[l] (fun h : ℝ ↦ h ^ m) := by
  rw [Asymptotics.isBigO_iff]; refine ⟨1, ?_⟩
  filter_upwards [hl (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))] with h hh
  simp only [Real.norm_eq_abs, one_mul, abs_pow]
  exact pow_le_pow_of_le_one (abs_nonneg h) (by simpa [Real.dist_eq] using hh : |h| < 1).le hmn

private lemma isBigO_mul_pow_ge {l : Filter ℝ} (hl : l ≤ 𝓝 (0 : ℝ)) {a b : ℝ → ℝ}
    {m n k : ℕ} (hmn : k ≤ m + n) (ha : a =O[l] (fun h : ℝ ↦ h ^ m))
    (hb : b =O[l] (fun h : ℝ ↦ h ^ n)) : (fun h : ℝ ↦ a h * b h) =O[l] (fun h : ℝ ↦ h ^ k) :=
  ((ha.mul hb).trans (Asymptotics.isBigO_of_le _ fun _ ↦ by
    simp only [← pow_add, le_refl])).trans (isBigO_pow_of_le hl hmn)

private lemma isBigO_one_of_continuousAt {P : ℝ → ℝ} (hP : ContinuousAt P 0) :
    P =O[𝓝 (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) := by
  rw [Asymptotics.isBigO_iff]; refine ⟨|P 0| + 1, ?_⟩
  filter_upwards [Metric.tendsto_nhds.mp hP.tendsto 1 zero_lt_one] with h hh
  have hlt : |P h - P 0| < 1 := by simpa [Real.dist_eq] using hh
  simp only [Real.norm_eq_abs, abs_one, mul_one]; linarith [abs_sub_abs_le_abs_sub (P h) (P 0)]

private lemma isBigO_mul_pow_of_continuousAt {P : ℝ → ℝ} (hP : ContinuousAt P 0) (k : ℕ) :
    (fun h : ℝ ↦ P h * h ^ k) =O[𝓝 (0 : ℝ)] (fun h : ℝ ↦ h ^ k) :=
  ((isBigO_one_of_continuousAt hP).mul
    (Asymptotics.isBigO_refl (fun h : ℝ ↦ h ^ k) (𝓝 0))).congr_right fun _ ↦ by ring

private lemma isBigO_quad_mul {f g : ℝ → ℝ} {a₀ a₁ a₂ b₀ b₁ b₂ : ℝ}
    (hf : (fun h ↦ f h - (a₀ + a₁ * h + a₂ * h ^ 2)) =O[𝓝 (0 : ℝ)] (fun h ↦ h ^ 3))
    (hg : (fun h ↦ g h - (b₀ + b₁ * h + b₂ * h ^ 2)) =O[𝓝 (0 : ℝ)] (fun h ↦ h ^ 3)) :
    (fun h ↦ f h * g h - (a₀ * b₀ + (a₀ * b₁ + a₁ * b₀) * h +
      (a₀ * b₂ + a₁ * b₁ + a₂ * b₀) * h ^ 2)) =O[𝓝 (0 : ℝ)] (fun h ↦ h ^ 3) := by
  have hp : (fun h : ℝ ↦ a₀ + a₁ * h + a₂ * h ^ 2) =O[𝓝 (0 : ℝ)] (fun _ ↦ (1 : ℝ)) :=
    isBigO_one_of_continuousAt (by fun_prop)
  have hq : (fun h : ℝ ↦ b₀ + b₁ * h + b₂ * h ^ 2) =O[𝓝 (0 : ℝ)] (fun _ ↦ (1 : ℝ)) :=
    isBigO_one_of_continuousAt (by fun_prop)
  have hf1 : f =O[𝓝 (0 : ℝ)] (fun _ ↦ (1 : ℝ)) := ((hf.trans ((isBigO_pow_of_le le_rfl
    (Nat.zero_le 3)).congr_right fun _ ↦ pow_zero _)).add hp).congr_left fun _ ↦ by ring
  have hpq : (fun h : ℝ ↦ (a₀ + a₁ * h + a₂ * h ^ 2) * (b₀ + b₁ * h + b₂ * h ^ 2) -
      (a₀ * b₀ + (a₀ * b₁ + a₁ * b₀) * h + (a₀ * b₂ + a₁ * b₁ + a₂ * b₀) * h ^ 2))
      =O[𝓝 (0 : ℝ)] (fun h ↦ h ^ 3) := (isBigO_mul_pow_of_continuousAt (by fun_prop :
    ContinuousAt (fun h : ℝ ↦ (a₁ * b₂ + a₂ * b₁) + a₂ * b₂ * h) 0) 3).congr_left fun _ ↦ by ring
  exact ((((hf.mul hq).congr_right fun _ ↦ mul_one _).add
    ((hf1.mul hg).congr_right fun _ ↦ one_mul _)).add hpq).congr_left fun _ ↦ by ring

private lemma isBigO_div_mul_pow {φ : ℝ → ℝ} {c : ℝ} {d k : ℕ} (hc : c ≠ 0)
    (hφ : φ =O[𝓝[≠] (0 : ℝ)] (fun h ↦ h ^ (k + d))) :
    (fun h : ℝ ↦ φ h / (c * h ^ d)) =O[𝓝[≠] (0 : ℝ)] (fun h ↦ h ^ k) := by
  rw [Asymptotics.isBigO_iff] at hφ ⊢; obtain ⟨C, hC⟩ := hφ; refine ⟨C / |c|, ?_⟩
  filter_upwards [hC, self_mem_nhdsWithin] with h hh (hne : h ≠ 0)
  have hc0 : 0 < |c| := abs_pos.mpr hc
  simp only [Real.norm_eq_abs, abs_div, abs_mul, abs_pow] at hh ⊢
  rw [div_le_iff₀ (mul_pos hc0 (pow_pos (abs_pos.mpr hne) d))]
  calc |φ h| ≤ C * |h| ^ (k + d) := hh
    _ = (C / |c|) * |h| ^ k * (|c| * |h| ^ d) := by rw [pow_add]; field_simp [hc0.ne']

private lemma isBigO_div_self {φ : ℝ → ℝ} {k : ℕ} (hφ : φ =O[𝓝[≠] (0 : ℝ)] (fun h ↦ h ^ (k + 1))) :
    (fun h : ℝ ↦ φ h / h) =O[𝓝[≠] (0 : ℝ)] (fun h ↦ h ^ k) :=
  (isBigO_div_mul_pow (c := 1) (d := 1) one_ne_zero hφ).congr_left fun _ ↦ by
    simp only [one_mul, pow_one]

private lemma isBigO_div_of_eventually_ge {l : Filter ℝ} {g d u : ℝ → ℝ}
    (hg : g =O[l] u) (hd : ∀ᶠ h in l, (1 / 2 : ℝ) ≤ |d h|) : (fun h ↦ g h / d h) =O[l] u := by
  rw [Asymptotics.isBigO_iff] at hg ⊢; obtain ⟨C, hC⟩ := hg; refine ⟨2 * C, ?_⟩
  filter_upwards [hC, hd] with h hhg hhd; simp only [Real.norm_eq_abs, abs_div] at hhg ⊢
  rw [div_le_iff₀ (lt_of_lt_of_le (by norm_num) hhd)]
  calc |g h| ≤ C * |u h| := hhg
    _ = (2 * C * |u h|) * (1 / 2) := by ring
    _ ≤ (2 * C * |u h|) * |d h| := mul_le_mul_of_nonneg_left hhd (by linarith [abs_nonneg (g h)])

private lemma not_isBigO_of_tendsto_div {φ : ℝ → ℝ} {k m : ℕ} {L : ℝ} (hkm : k < m) (hL : L ≠ 0)
    (htend : Tendsto (fun h : ℝ ↦ φ h / h ^ k) (𝓝[≠] 0) (𝓝 L)) :
    ¬ (φ =O[𝓝[≠] (0 : ℝ)] (fun h : ℝ ↦ h ^ m)) := by
  intro hO
  have hdiv : (fun h : ℝ ↦ φ h / h ^ k) =O[𝓝[≠] (0 : ℝ)] (fun h : ℝ ↦ h ^ (m - k)) := by
    rw [Asymptotics.isBigO_iff] at hO ⊢; obtain ⟨C, hC⟩ := hO; refine ⟨C, ?_⟩
    filter_upwards [hC, self_mem_nhdsWithin] with h hh (hne : h ≠ 0)
    simp only [Real.norm_eq_abs, abs_div, abs_pow] at hh ⊢
    rw [div_le_iff₀ (pow_pos (abs_pos.mpr hne) k)]
    calc |φ h| ≤ C * |h| ^ m := hh
      _ = C * |h| ^ (m - k) * |h| ^ k := by rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hkm.le]
  have hp0 := ((continuous_pow (m - k)).tendsto (0 : ℝ)).mono_left
    (nhdsWithin_le_nhds : 𝓝[≠] (0 : ℝ) ≤ 𝓝 0)
  rw [zero_pow (by omega : m - k ≠ 0)] at hp0
  exact hL (tendsto_nhds_unique htend (hdiv.trans_tendsto hp0))

private noncomputable def stencilMom (w₀ w₁ w₂ w₃ w₄ s : ℝ) (k : ℕ) : ℝ :=
  w₀ * (s - 2) ^ k + w₁ * (s - 1) ^ k + w₂ * s ^ k + w₃ * (s + 1) ^ k + w₄ * (s + 2) ^ k

private lemma taylor_stencil_linComb {f : ℝ → ℝ} {x : ℝ} {n : ℕ} (hf : ContDiffAt ℝ n f x)
    (w₀ w₁ w₂ w₃ w₄ s : ℝ) :
    (fun h : ℝ ↦ (w₀ * f (x + s * h - 2 * h) + w₁ * f (x + s * h - h) + w₂ * f (x + s * h) +
      w₃ * f (x + s * h + h) + w₄ * f (x + s * h + 2 * h)) - ∑ k ∈ Finset.range n,
      (iteratedDeriv k f x / (k.factorial : ℝ)) * stencilMom w₀ w₁ w₂ w₃ w₄ s k * h ^ k)
      =O[𝓝 (0 : ℝ)] (fun h : ℝ ↦ h ^ n) := by
  have hs := fun w c ↦ (taylor_shift_isBigO hf c).const_mul_left w
  refine (((((hs w₀ (s - 2)).add (hs w₁ (s - 1))).add (hs w₂ s)).add (hs w₃ (s + 1))).add
    (hs w₄ (s + 2))).congr_left fun h ↦ ?_
  rw [mul_sub, mul_sub, mul_sub, mul_sub, mul_sub, show ∀ a b c d e sa sb sc sd se : ℝ,
      (a - sa) + (b - sb) + (c - sc) + (d - sd) + (e - se) = (a + b + c + d + e) -
      (sa + sb + sc + sd + se) from fun _ _ _ _ _ _ _ _ _ _ ↦ by ring,
    Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, show x + (s - 2) * h = x + s * h - 2 * h by ring,
    show x + (s - 1) * h = x + s * h - h by ring, show x + (s + 1) * h = x + s * h + h by ring,
    show x + (s + 2) * h = x + s * h + 2 * h by ring]
  exact congrArg₂ (· - ·) rfl (Finset.sum_congr rfl fun k _ ↦ by
    simp only [stencilMom, mul_pow]; ring)

private lemma isBigO_sum_range_pow_one (c : ℕ → ℝ) (m : ℕ) :
    (fun h : ℝ ↦ ∑ k ∈ Finset.range m, c k * h ^ (k + 1)) =O[𝓝 (0 : ℝ)] (fun h : ℝ ↦ h ^ 1) := by
  induction m with
  | zero => simpa using Asymptotics.isBigO_zero _ _
  | succ k ih =>
    simp_rw [Finset.sum_range_succ]
    exact ih.add ((isBigO_pow_of_le le_rfl (by omega : 1 ≤ k + 1)).const_mul_left (c k))

private lemma stencil_linComb_sq_diff_one {f : ℝ → ℝ} {x : ℝ} {m : ℕ}
    (hf : ContDiffAt ℝ ((m + 1 : ℕ)) f x) (w₀ w₁ w₂ w₃ w₄ s : ℝ)
    (hw0 : w₀ + w₁ + w₂ + w₃ + w₄ = 0) :
    (fun h : ℝ ↦ (w₀ * f (x + s * h - 2 * h) + w₁ * f (x + s * h - h) + w₂ * f (x + s * h) +
      w₃ * f (x + s * h + h) + w₄ * f (x + s * h + 2 * h)) ^ 2 -
      (∑ k ∈ Finset.range (m + 1), (iteratedDeriv k f x / (k.factorial : ℝ)) *
        stencilMom w₀ w₁ w₂ w₃ w₄ s k * h ^ k) ^ 2) =O[𝓝 (0 : ℝ)] (fun h : ℝ ↦ h ^ (m + 2)) := by
  have hP1 : (fun h : ℝ ↦ ∑ k ∈ Finset.range (m + 1), (iteratedDeriv k f x / (k.factorial : ℝ)) *
      stencilMom w₀ w₁ w₂ w₃ w₄ s k * h ^ k) =O[𝓝 (0 : ℝ)] (fun h : ℝ ↦ h ^ 1) :=
    (isBigO_sum_range_pow_one (fun k ↦ (iteratedDeriv (k + 1) f x / ((k + 1).factorial : ℝ)) *
      stencilMom w₀ w₁ w₂ w₃ w₄ s (k + 1)) m).congr_left fun h ↦ by
        have h0 : stencilMom w₀ w₁ w₂ w₃ w₄ s 0 = 0 := by simp [stencilMom, hw0]
        rw [Finset.sum_range_succ', h0, mul_zero, zero_mul, add_zero]
  have hlin := taylor_stencil_linComb hf w₀ w₁ w₂ w₃ w₄ s
  exact (isBigO_mul_pow_ge le_rfl (m := m + 1) (n := 1) (k := m + 2) le_rfl hlin
    ((hP1.const_mul_left 2).add (hlin.trans (isBigO_pow_of_le le_rfl (by omega))))).congr_left
    fun _ ↦ by ring

private lemma linComb_sq_taylor5 {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 5 f x)
    (w₀ w₁ w₂ w₃ w₄ : ℝ) (hw0 : w₀ + w₁ + w₂ + w₃ + w₄ = 0) :
    (fun h : ℝ ↦ (w₀ * f (x - 2 * h) + w₁ * f (x - h) + w₂ * f x + w₃ * f (x + h) +
      w₄ * f (x + 2 * h)) ^ 2 - (stencilMom w₀ w₁ w₂ w₃ w₄ 0 1 * iteratedDeriv 1 f x * h +
      (stencilMom w₀ w₁ w₂ w₃ w₄ 0 2 / 2) * iteratedDeriv 2 f x * h ^ 2 +
      (stencilMom w₀ w₁ w₂ w₃ w₄ 0 3 / 6) * iteratedDeriv 3 f x * h ^ 3 +
      (stencilMom w₀ w₁ w₂ w₃ w₄ 0 4 / 24) * iteratedDeriv 4 f x * h ^ 4) ^ 2)
      =O[𝓝 (0 : ℝ)] (fun h : ℝ ↦ h ^ 6) := by
  refine (stencil_linComb_sq_diff_one (m := 4) hf w₀ w₁ w₂ w₃ w₄ 0 hw0).congr_left fun _ ↦ ?_
  have h0 : stencilMom w₀ w₁ w₂ w₃ w₄ 0 0 = 0 := by simp [stencilMom, hw0]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, h0, mul_zero,
    zero_mul, zero_add, add_zero, Nat.factorial, Nat.cast_mul, Nat.cast_one]; norm_num; ring

private lemma linComb_sq_shifted3 {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 3 f x)
    (w₀ w₁ w₂ w₃ w₄ s : ℝ) (hw0 : w₀ + w₁ + w₂ + w₃ + w₄ = 0) :
    (fun h : ℝ ↦ (w₀ * f (x + s * h - 2 * h) + w₁ * f (x + s * h - h) + w₂ * f (x + s * h) +
      w₃ * f (x + s * h + h) + w₄ * f (x + s * h + 2 * h)) ^ 2 -
      (stencilMom w₀ w₁ w₂ w₃ w₄ s 1 * iteratedDeriv 1 f x * h +
      (stencilMom w₀ w₁ w₂ w₃ w₄ s 2 / 2) * iteratedDeriv 2 f x * h ^ 2) ^ 2)
      =O[𝓝 (0 : ℝ)] (fun h : ℝ ↦ h ^ 4) := by
  refine (stencil_linComb_sq_diff_one (m := 2) hf w₀ w₁ w₂ w₃ w₄ s hw0).congr_left fun _ ↦ ?_
  have h0 : stencilMom w₀ w₁ w₂ w₃ w₄ s 0 = 0 := by simp [stencilMom, hw0]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, h0, mul_zero,
    zero_mul, zero_add, Nat.factorial, Nat.cast_mul, Nat.cast_one]; norm_num; ring

private lemma linComb_sq_shifted4 {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 4 f x)
    (w₀ w₁ w₂ w₃ w₄ s : ℝ) (hw0 : w₀ + w₁ + w₂ + w₃ + w₄ = 0) :
    (fun h : ℝ ↦ (w₀ * f (x + s * h - 2 * h) + w₁ * f (x + s * h - h) + w₂ * f (x + s * h) +
      w₃ * f (x + s * h + h) + w₄ * f (x + s * h + 2 * h)) ^ 2 -
      (stencilMom w₀ w₁ w₂ w₃ w₄ s 1 * iteratedDeriv 1 f x * h +
      (stencilMom w₀ w₁ w₂ w₃ w₄ s 2 / 2) * iteratedDeriv 2 f x * h ^ 2 +
      (stencilMom w₀ w₁ w₂ w₃ w₄ s 3 / 6) * iteratedDeriv 3 f x * h ^ 3) ^ 2)
      =O[𝓝 (0 : ℝ)] (fun h : ℝ ↦ h ^ 5) := by
  refine (stencil_linComb_sq_diff_one (m := 3) hf w₀ w₁ w₂ w₃ w₄ s hw0).congr_left fun _ ↦ ?_
  have h0 : stencilMom w₀ w₁ w₂ w₃ w₄ s 0 = 0 := by simp [stencilMom, hw0]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, h0, mul_zero,
    zero_mul, zero_add, Nat.factorial, Nat.cast_mul, Nat.cast_one]; norm_num; ring

private noncomputable def weno5RatioNum (B : Fin 3 → ℝ) : Fin 3 → ℝ
  | 0 => (1 / 10 : ℝ) * B 1 ^ 2 * B 2 ^ 2 | 1 => (3 / 5 : ℝ) * B 0 ^ 2 * B 2 ^ 2
  | 2 => (3 / 10 : ℝ) * B 0 ^ 2 * B 1 ^ 2

private noncomputable def weno5RatioDen (B : Fin 3 → ℝ) : ℝ :=
  weno5RatioNum B 0 + weno5RatioNum B 1 + weno5RatioNum B 2

private lemma weno5PowerWeight_eq_ratioNum_div_ratioDen {c : ℝ} {β B : Fin 3 → ℝ}
    (hc : 0 < c) (hB : ∀ j, 0 < B j) (hβ : ∀ j, β j = c * B j) (k : Fin 3) :
    weno5PowerWeight 0 2 β k = weno5RatioNum B k / weno5RatioDen B := by
  have hc0 := hc.ne'; have hB0 := (hB 0).ne'; have hB1 := (hB 1).ne'; have hB2 := (hB 2).ne'
  have hden : (1 / 10 : ℝ) / (c * B 0) ^ 2 + (3 / 5) / (c * B 1) ^ 2 +
      (3 / 10) / (c * B 2) ^ 2 ≠ 0 := by positivity
  have hdenR : weno5RatioDen B ≠ 0 := by simp only [weno5RatioDen, weno5RatioNum]; positivity
  rcases fin3_cases k with rfl | rfl | rfl <;>
    (rw [weno5PowerWeight_def, Fin.sum_univ_three]; simp only [weno5PowerAlpha_def,
      weno5LinearWeight_zero, weno5LinearWeight_one, weno5LinearWeight_two, zero_add, hβ 0, hβ 1,
      hβ 2, weno5RatioDen, weno5RatioNum]; field_simp [hc0, hB0, hB1, hB2, hden, hdenR])

private lemma sum_weno5PowerWeight_zero_eq_one {p : ℕ} {β : Fin 3 → ℝ} (hβ : ∀ j, 0 < β j) :
    ∑ k : Fin 3, weno5PowerWeight 0 p β k = 1 := by
  simp only [weno5PowerWeight_def, ← Finset.sum_div]
  refine div_self (Finset.sum_pos (fun j _ ↦ ?_) Finset.univ_nonempty).ne'
  rw [weno5PowerAlpha_def, zero_add]; exact div_pos (weno5LinearWeight_pos j) (pow_pos (hβ j) p)

private lemma isBigO_sq_mul_sq_sub {l : Filter ℝ} {f₁ g₁ f₂ g₂ u : ℝ → ℝ}
    (hd₁ : (fun h ↦ f₁ h - g₁ h) =O[l] u) (hd₂ : (fun h ↦ f₂ h - g₂ h) =O[l] u)
    (hf₁ : f₁ =O[l] (fun _ ↦ (1 : ℝ))) (hg₁ : g₁ =O[l] (fun _ ↦ (1 : ℝ)))
    (hf₂ : f₂ =O[l] (fun _ ↦ (1 : ℝ))) (hg₂ : g₂ =O[l] (fun _ ↦ (1 : ℝ))) :
    (fun h ↦ f₁ h ^ 2 * f₂ h ^ 2 - g₁ h ^ 2 * g₂ h ^ 2) =O[l] u := by
  have hsq₁ : (fun h ↦ f₁ h ^ 2 - g₁ h ^ 2) =O[l] u :=
    (hd₁.mul (hf₁.add hg₁)).congr (fun _ ↦ by ring) (fun _ ↦ mul_one _)
  have hsq₂ : (fun h ↦ f₂ h ^ 2 - g₂ h ^ 2) =O[l] u :=
    (hd₂.mul (hf₂.add hg₂)).congr (fun _ ↦ by ring) (fun _ ↦ mul_one _)
  have hf₂sq : (fun h ↦ f₂ h ^ 2) =O[l] (fun _ ↦ (1 : ℝ)) :=
    (hf₂.mul hf₂).congr (fun _ ↦ by ring) (fun _ ↦ mul_one 1)
  have hg₁sq : (fun h ↦ g₁ h ^ 2) =O[l] (fun _ ↦ (1 : ℝ)) :=
    (hg₁.mul hg₁).congr (fun _ ↦ by ring) (fun _ ↦ mul_one 1)
  exact (((hsq₁.mul hf₂sq).congr_right fun _ ↦ mul_one _).add
    ((hg₁sq.mul hsq₂).congr_right fun _ ↦ one_mul _)).congr_left fun _ ↦ by ring

private noncomputable def ratioT1 (a : Fin 3 → ℝ) : Fin 3 → ℝ
  | 0 => (1 / 10 : ℝ) * (2 * a 1 + 2 * a 2) | 1 => (3 / 5 : ℝ) * (2 * a 0 + 2 * a 2)
  | 2 => (3 / 10 : ℝ) * (2 * a 0 + 2 * a 1)

private noncomputable def ratioD1 (a : Fin 3 → ℝ) : ℝ := ratioT1 a 0 + ratioT1 a 1 + ratioT1 a 2

private noncomputable def ratioQ2 (a b : Fin 3 → ℝ) (i j : Fin 3) : ℝ :=
  a i ^ 2 + 4 * a i * a j + a j ^ 2 + 2 * b i + 2 * b j

private noncomputable def ratioT2 (a b : Fin 3 → ℝ) : Fin 3 → ℝ
  | 0 => (1 / 10 : ℝ) * ratioQ2 a b 1 2 | 1 => (3 / 5 : ℝ) * ratioQ2 a b 0 2
  | 2 => (3 / 10 : ℝ) * ratioQ2 a b 0 1

private noncomputable def ratioD2 (a b : Fin 3 → ℝ) : ℝ :=
  ratioT2 a b 0 + ratioT2 a b 1 + ratioT2 a b 2

private lemma weno5PowerWeight_quad_taylor {r : ℕ} (hr : r = 2 ∨ r = 3)
    {c : ℝ} (hc : c ≠ 0) (β : Fin 3 → ℝ → ℝ) (a b w₁ w₂ : Fin 3 → ℝ)
    (hβ : ∀ j, (fun h ↦ β j h - c ^ 2 * h ^ 2 * (1 + a j * h + b j * h ^ 2))
      =O[𝓝 (0 : ℝ)] (fun h ↦ h ^ (r + 2)))
    (h1 : ∀ k : Fin 3, ratioT1 a k = weno5LinearWeight k * ratioD1 a + w₁ k)
    (h2 : r = 3 → ∀ k : Fin 3,
      ratioT2 a b k = weno5LinearWeight k * ratioD2 a b + w₁ k * ratioD1 a + w₂ k) :
    (∀ᶠ h in 𝓝[≠] (0 : ℝ), ∀ j : Fin 3, 0 < β j h) ∧
    (∀ k : Fin 3, (fun h ↦ weno5PowerWeight 0 2 (fun j ↦ β j h) k -
      (weno5LinearWeight k + w₁ k * h + w₂ k * h ^ 2)) =O[𝓝[≠] (0 : ℝ)] (fun h ↦ h ^ r)) := by
  have hr3 : r ≤ 3 := by rcases hr with rfl | rfl <;> norm_num
  have hr0ne : r ≠ 0 := by rcases hr with rfl | rfl <;> norm_num
  let P : Fin 3 → ℝ → ℝ := fun j h ↦ 1 + a j * h + b j * h ^ 2
  let W : Fin 3 → ℝ → ℝ := fun k h ↦ weno5LinearWeight k + w₁ k * h + w₂ k * h ^ 2
  have hP0 : ∀ j, (fun h ↦ P j h - (1 + a j * h + b j * h ^ 2)) =O[𝓝 (0 : ℝ)] (fun h ↦ h ^ 3) :=
    fun j ↦ by simp only [P, sub_self]; exact Asymptotics.isBigO_zero _ _
  have hPsq : ∀ j, (fun h ↦ P j h ^ 2 - (1 + 2 * a j * h + (a j ^ 2 + 2 * b j) * h ^ 2))
      =O[𝓝 (0 : ℝ)] (fun h ↦ h ^ 3) := fun j ↦
    (isBigO_quad_mul (hP0 j) (hP0 j)).congr_left fun _ ↦ by ring
  have hPprod : ∀ i j, (fun h ↦ P i h ^ 2 * P j h ^ 2 - (1 + (2 * a i + 2 * a j) * h +
      ratioQ2 a b i j * h ^ 2)) =O[𝓝 (0 : ℝ)] (fun h ↦ h ^ 3) := fun i j ↦
    (isBigO_quad_mul (hPsq i) (hPsq j)).congr_left fun _ ↦ by simp only [ratioQ2]; ring
  have hDenO : (fun h ↦ weno5RatioDen (fun j ↦ P j h) - (1 + ratioD1 a * h + ratioD2 a b * h ^ 2))
      =O[𝓝 (0 : ℝ)] (fun h ↦ h ^ 3) :=
    ((((hPprod 1 2).const_mul_left (1 / 10 : ℝ)).add ((hPprod 0 2).const_mul_left (3 / 5 : ℝ))).add
      ((hPprod 0 1).const_mul_left (3 / 10 : ℝ))).congr_left fun _ ↦ by
        simp only [weno5RatioDen, weno5RatioNum, ratioD1, ratioT1, ratioD2, ratioT2]; ring
  have hpoly : ∀ k, (fun h ↦ weno5RatioNum (fun j ↦ P j h) k -
      W k h * weno5RatioDen (fun j ↦ P j h)) =O[𝓝 (0 : ℝ)] (fun h ↦ h ^ r) := fun k ↦ by
    have hW0 : (fun h ↦ W k h - (weno5LinearWeight k + w₁ k * h + w₂ k * h ^ 2))
        =O[𝓝 (0 : ℝ)] (fun h ↦ h ^ 3) := by
      simp only [W, sub_self]; exact Asymptotics.isBigO_zero _ _
    have hWden : (fun h ↦ W k h * weno5RatioDen (fun j ↦ P j h) - (weno5LinearWeight k +
        (weno5LinearWeight k * ratioD1 a + w₁ k) * h +
        (weno5LinearWeight k * ratioD2 a b + w₁ k * ratioD1 a + w₂ k) * h ^ 2))
        =O[𝓝 (0 : ℝ)] (fun h ↦ h ^ 3) := (isBigO_quad_mul hW0 hDenO).congr_left fun _ ↦ by ring
    have hNum3 : ∃ c₂ : ℝ, (fun h ↦ weno5RatioNum (fun j ↦ P j h) k - W k h * weno5RatioDen
        (fun j ↦ P j h) - c₂ * h ^ 2) =O[𝓝 (0 : ℝ)] (fun h ↦ h ^ 3) ∧ (r = 3 → c₂ = 0) := by
      rcases fin3_cases k with rfl | rfl | rfl
      · have h1k : (1 / 10 : ℝ) * (2 * a 1 + 2 * a 2) = weno5LinearWeight 0 * ratioD1 a + w₁ 0 :=
          h1 0
        refine ⟨ratioT2 a b 0 - (weno5LinearWeight 0 * ratioD2 a b + w₁ 0 * ratioD1 a + w₂ 0),
          (((hPprod 1 2).const_mul_left (1 / 10 : ℝ)).sub hWden).congr_left (fun h ↦ by
            simp only [weno5RatioNum, ratioT2, weno5LinearWeight_zero] at h1k ⊢
            linear_combination -h * h1k), fun hr3 ↦ sub_eq_zero.mpr (h2 hr3 0)⟩
      · have h1k : (3 / 5 : ℝ) * (2 * a 0 + 2 * a 2) = weno5LinearWeight 1 * ratioD1 a + w₁ 1 :=
          h1 1
        refine ⟨ratioT2 a b 1 - (weno5LinearWeight 1 * ratioD2 a b + w₁ 1 * ratioD1 a + w₂ 1),
          (((hPprod 0 2).const_mul_left (3 / 5 : ℝ)).sub hWden).congr_left (fun h ↦ by
            simp only [weno5RatioNum, ratioT2, weno5LinearWeight_one] at h1k ⊢
            linear_combination -h * h1k), fun hr3 ↦ sub_eq_zero.mpr (h2 hr3 1)⟩
      · have h1k : (3 / 10 : ℝ) * (2 * a 0 + 2 * a 1) = weno5LinearWeight 2 * ratioD1 a + w₁ 2 :=
          h1 2
        refine ⟨ratioT2 a b 2 - (weno5LinearWeight 2 * ratioD2 a b + w₁ 2 * ratioD1 a + w₂ 2),
          (((hPprod 0 1).const_mul_left (3 / 10 : ℝ)).sub hWden).congr_left (fun h ↦ by
            simp only [weno5RatioNum, ratioT2, weno5LinearWeight_two] at h1k ⊢
            linear_combination -h * h1k), fun hr3 ↦ sub_eq_zero.mpr (h2 hr3 2)⟩
    obtain ⟨c₂, hN3, hc₂⟩ := hNum3
    have hc₂O : (fun h : ℝ ↦ c₂ * h ^ 2) =O[𝓝 (0 : ℝ)] (fun h ↦ h ^ r) := by
      rcases hr with rfl | rfl
      · exact (Asymptotics.isBigO_refl (fun h : ℝ ↦ h ^ 2) (𝓝 0)).const_mul_left c₂
      · simp only [hc₂ rfl, zero_mul]; exact Asymptotics.isBigO_zero _ _
    exact ((hN3.trans (isBigO_pow_of_le le_rfl hr3)).add hc₂O).congr_left fun _ ↦ by ring
  let B : Fin 3 → ℝ → ℝ := fun j h ↦ β j h / (c ^ 2 * h ^ 2)
  have hBP : ∀ j, (fun h ↦ B j h - P j h) =O[𝓝[≠] (0 : ℝ)] (fun h ↦ h ^ r) := fun j ↦
    (isBigO_div_mul_pow (pow_ne_zero 2 hc) ((hβ j).mono nhdsWithin_le_nhds)).congr'
      (Eventually.mono self_mem_nhdsWithin fun h (hne : h ≠ 0) ↦ by
        simp only [B, P]; field_simp [hc, hne]) EventuallyEq.rfl
  have hP1 : ∀ j, P j =O[𝓝[≠] (0 : ℝ)] (fun _ ↦ (1 : ℝ)) := fun j ↦
    (isBigO_one_of_continuousAt (by simp only [P]; fun_prop)).mono nhdsWithin_le_nhds
  have hB1 : ∀ j, B j =O[𝓝[≠] (0 : ℝ)] (fun _ ↦ (1 : ℝ)) := fun j ↦
    (((hBP j).trans ((isBigO_pow_of_le nhdsWithin_le_nhds (Nat.zero_le r)).congr_right fun _ ↦
      pow_zero _)).add (hP1 j)).congr_left fun _ ↦ by ring
  have hr0 : Tendsto (fun h : ℝ ↦ h ^ r) (𝓝[≠] 0) (𝓝 0) := by
    simpa [zero_pow hr0ne] using ((continuous_pow r).tendsto (0 : ℝ)).mono_left
      (nhdsWithin_le_nhds : 𝓝[≠] (0 : ℝ) ≤ 𝓝 0)
  have hBtend : ∀ j, Tendsto (B j) (𝓝[≠] (0 : ℝ)) (𝓝 1) := fun j ↦ by
    have hPt : Tendsto (P j) (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
      simpa [P] using (by simp only [P]; fun_prop : ContinuousAt (P j) 0).tendsto.mono_left
        nhdsWithin_le_nhds
    simpa using ((hBP j).trans_tendsto hr0).add hPt
  have hBpos : ∀ᶠ h in 𝓝[≠] (0 : ℝ), ∀ j : Fin 3, 0 < B j h := by
    filter_upwards [(hBtend 0).eventually (Ioi_mem_nhds zero_lt_one), (hBtend 1).eventually
      (Ioi_mem_nhds zero_lt_one), (hBtend 2).eventually (Ioi_mem_nhds zero_lt_one)] with
      h hh0 hh1 hh2 j
    rcases fin3_cases j with rfl | rfl | rfl <;> assumption
  refine ⟨?_, fun k ↦ ?_⟩
  · filter_upwards [hBpos, self_mem_nhdsWithin] with h hhB (hne : h ≠ 0) j
    rw [show β j h = c ^ 2 * h ^ 2 * B j h by simp only [B]; field_simp [hc, hne]]
    exact mul_pos (mul_pos (sq_pos_of_ne_zero hc) (sq_pos_of_ne_zero hne)) (hhB j)
  let sqsub (i j : Fin 3) (d : ℝ) :=
    ((isBigO_sq_mul_sq_sub (hBP i) (hBP j) (hB1 i) (hP1 i) (hB1 j) (hP1 j)).const_mul_left d)
  have hNum : ∀ j, (fun h ↦ weno5RatioNum (fun i ↦ B i h) j - weno5RatioNum (fun i ↦ P i h) j)
      =O[𝓝[≠] (0 : ℝ)] (fun h ↦ h ^ r) := fun j ↦ by
    rcases fin3_cases j with rfl | rfl | rfl
    · exact (sqsub 1 2 (1 / 10)).congr_left fun _ ↦ by simp only [weno5RatioNum]; ring
    · exact (sqsub 0 2 (3 / 5)).congr_left fun _ ↦ by simp only [weno5RatioNum]; ring
    · exact (sqsub 0 1 (3 / 10)).congr_left fun _ ↦ by simp only [weno5RatioNum]; ring
  have hDen : (fun h ↦ weno5RatioDen (fun i ↦ B i h) - weno5RatioDen (fun i ↦ P i h))
      =O[𝓝[≠] (0 : ℝ)] (fun h ↦ h ^ r) :=
    (((hNum 0).add (hNum 1)).add (hNum 2)).congr_left fun _ ↦ by simp only [weno5RatioDen]; ring
  have htop : (fun h ↦ weno5RatioNum (fun i ↦ B i h) k -
      W k h * weno5RatioDen (fun i ↦ B i h)) =O[𝓝[≠] (0 : ℝ)] (fun h ↦ h ^ r) :=
    (((hNum k).add ((hpoly k).mono nhdsWithin_le_nhds)).sub (((isBigO_one_of_continuousAt
      (by simp only [W]; fun_prop : ContinuousAt (W k) 0)).mono nhdsWithin_le_nhds).mul hDen
      |>.congr_right fun _ ↦ one_mul _)).congr_left fun _ ↦ by ring
  have hDentend : Tendsto (fun h ↦ weno5RatioDen (fun i ↦ B i h)) (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
    have hPc : ContinuousAt (fun h ↦ weno5RatioDen (fun i ↦ P i h)) 0 := by
      simp only [weno5RatioDen, weno5RatioNum, P]; fun_prop
    simpa [show weno5RatioDen (fun i ↦ P i 0) = 1 by
      simp only [weno5RatioDen, weno5RatioNum, P]; norm_num] using
      (hDen.trans_tendsto hr0).add (hPc.tendsto.mono_left nhdsWithin_le_nhds)
  have hdenGe : ∀ᶠ h in 𝓝[≠] (0 : ℝ), (1 / 2 : ℝ) ≤ |weno5RatioDen (fun i ↦ B i h)| :=
    (hDentend.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))).mono fun _ hh ↦
      le_trans hh.le (le_abs_self _)
  refine (isBigO_div_of_eventually_ge htop hdenGe).congr' ?_ EventuallyEq.rfl
  filter_upwards [hBpos, hdenGe, self_mem_nhdsWithin] with h hhB hhden (hne : h ≠ 0)
  have hden0 : weno5RatioDen (fun i ↦ B i h) ≠ 0 := abs_pos.mp (lt_of_lt_of_le (by norm_num) hhden)
  rw [weno5PowerWeight_eq_ratioNum_div_ratioDen (mul_pos (sq_pos_of_ne_zero hc)
    (sq_pos_of_ne_zero hne)) hhB (fun j ↦ by simp only [B]; field_simp [hc, hne]) k]
  simp only [W]; field_simp [hden0]

private lemma quad_example_derivs :
    deriv (fun t : ℝ ↦ t + t ^ 2 / 2) 0 = 1 ∧
    iteratedDeriv 2 (fun t : ℝ ↦ t + t ^ 2 / 2) 0 = 1 := by
  have hderiv : deriv (fun x : ℝ ↦ x + x ^ 2 / 2) = fun t ↦ 1 + t := funext fun t ↦
    (((hasDerivAt_id t).add ((hasDerivAt_pow 2 t).div_const 2)).congr_deriv (by ring)).deriv
  refine ⟨by rw [hderiv]; ring, ?_⟩
  rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv]
  exact ((hasDerivAt_const 0 1).add (hasDerivAt_id 0)).deriv.trans (by ring)

private lemma weight_bounds_of_shifted_taylor {ωPos ωNeg : ℝ → Fin 3 → ℝ} {r : ℕ} (c : Fin 3 → ℝ)
    (hPosS : ∀ k : Fin 3, (fun h : ℝ ↦ ωPos h k - (weno5LinearWeight k + c k * h ^ r))
      =O[𝓝[≠] (0 : ℝ)] (fun h : ℝ ↦ h ^ (r + 1)))
    (hNegS : ∀ k : Fin 3, (fun h : ℝ ↦ ωNeg h k - (weno5LinearWeight k + c k * h ^ r))
      =O[𝓝[≠] (0 : ℝ)] (fun h : ℝ ↦ h ^ (r + 1))) :
    (∀ k : Fin 3, (fun h : ℝ ↦ ωPos h k - weno5LinearWeight k)
      =O[𝓝[≠] (0 : ℝ)] (fun h ↦ h ^ r)) ∧
    (∀ k : Fin 3, (fun h : ℝ ↦ ωNeg h k - weno5LinearWeight k)
      =O[𝓝[≠] (0 : ℝ)] (fun h ↦ h ^ r)) ∧
    (∀ k : Fin 3, (fun h : ℝ ↦ ωPos h k - ωNeg h k) =O[𝓝[≠] (0 : ℝ)] (fun h ↦ h ^ (r + 1))) := by
  have hlin : ∀ {ω : ℝ → Fin 3 → ℝ}, (∀ k, (fun h : ℝ ↦ ω h k - (weno5LinearWeight k +
      c k * h ^ r)) =O[𝓝[≠] (0 : ℝ)] (fun h : ℝ ↦ h ^ (r + 1))) →
      ∀ k, (fun h : ℝ ↦ ω h k - weno5LinearWeight k) =O[𝓝[≠] (0 : ℝ)] (fun h ↦ h ^ r) :=
    fun hS k ↦ (((hS k).trans (isBigO_pow_of_le nhdsWithin_le_nhds (Nat.le_succ r))).add
      ((Asymptotics.isBigO_refl (fun h : ℝ ↦ h ^ r) (𝓝[≠] 0)).const_mul_left (c k))).congr_left
      fun _ ↦ by ring
  exact ⟨hlin hPosS, hlin hNegS, fun k ↦ ((hPosS k).sub (hNegS k)).congr_left fun _ ↦ by ring⟩

end Helpers

/-! ### Section 2.1: Global Lax–Friedrichs Flux Splitting and Literal `p¹` Erratum -/

section FluxSplitting

/-- Monotonicity of the positive global Lax–Friedrichs split flux `f⁺(u) = (f(u) + α u) / 2`. -/
theorem deriv_lfFluxPos_nonneg {f : ℝ → ℝ} {f' u α : ℝ}
    (hf : HasDerivAt f f' u) (hα : |f'| ≤ α) :
    HasDerivAt (fun v ↦ lfFluxPos α (f v) v) ((f' + α) / 2) u ∧ 0 ≤ (f' + α) / 2 := by
  rw [show (fun v ↦ lfFluxPos α (f v) v) = fun v ↦ (1 / 2 : ℝ) * (f v + α * v) from
    funext fun v ↦ lfFluxPos_def α (f v) v]
  exact ⟨((hf.add ((hasDerivAt_id u).const_mul α)).const_mul (1 / 2 : ℝ)).congr_deriv (by ring),
    by linarith [neg_le_of_abs_le hα]⟩

/-- Monotonicity of the negative global Lax–Friedrichs split flux `f⁻(u) = (f(u) - α u) / 2`. -/
theorem deriv_lfFluxNeg_nonpos {f : ℝ → ℝ} {f' u α : ℝ}
    (hf : HasDerivAt f f' u) (hα : |f'| ≤ α) :
    HasDerivAt (fun v ↦ lfFluxNeg α (f v) v) ((f' - α) / 2) u ∧ (f' - α) / 2 ≤ 0 := by
  rw [show (fun v ↦ lfFluxNeg α (f v) v) = fun v ↦ (1 / 2 : ℝ) * (f v - α * v) from
    funext fun v ↦ lfFluxNeg_def α (f v) v]
  exact ⟨((hf.sub ((hasDerivAt_id u).const_mul α)).const_mul (1 / 2 : ℝ)).congr_deriv (by ring),
    by linarith [le_of_abs_le hα]⟩

/-- Consistency of global Lax–Friedrichs flux splitting: `f⁺ + f⁻ = f`. -/
theorem lfFlux_splitting_consistent (f : ℝ → ℝ) (α u : ℝ) :
    lfFluxPos α (f u) u + lfFluxNeg α (f u) u = f u := lfFluxPos_add_lfFluxNeg α (f u) u

/-- Literal printed expression for `p^1` in Section 2.1 of `arXiv:1909.13023v1` (with
`26 f_{i-1}` instead of `26 f_i`). -/
noncomputable def weno5SubPoly1Literal (v : Fin 5 → ℝ) : Polynomial ℝ :=
  C (1 / 24 : ℝ) * (C (-v 1 + 26 * v 1 - v 3) +
    C (12 * (v 3 - v 1)) * X + C (12 * (v 1 - 2 * v 2 + v 3)) * X ^ 2)

theorem weno5SubPoly1Literal_def (v : Fin 5 → ℝ) :
    weno5SubPoly1Literal v = C (1 / 24 : ℝ) * (C (-v 1 + 26 * v 1 - v 3) +
      C (12 * (v 3 - v 1)) * X + C (12 * (v 1 - 2 * v 2 + v 3)) * X ^ 2) := rfl

/-- **Erratum 1 (Section 2.1, `p^1` formula)**: on `v = ![0, 0, 1, 0, 0]`, `weno5SubPoly1Literal v`
fails cell-average interpolation (`-1/12 ≠ v 2`) and interface evaluation
(`-1/4 ≠ weno5FluxCand 1 v`), whereas `weno5SubPoly 1 v` satisfies both. -/
theorem erratum_subPoly1Literal_counterexample :
    let v : Fin 5 → ℝ := ![0, 0, 1, 0, 0]
    (∫ η in (-1 / 2 : ℝ)..(1 / 2), (weno5SubPoly1Literal v).eval η = -1 / 12) ∧
    (∫ η in (-1 / 2 : ℝ)..(1 / 2), (weno5SubPoly1Literal v).eval η ≠ v 2) ∧
    ((weno5SubPoly1Literal v).eval (1 / 2) = -1 / 4) ∧
    ((weno5SubPoly1Literal v).eval (1 / 2) ≠ weno5FluxCand 1 v) ∧
    (∫ η in (-1 / 2 : ℝ)..(1 / 2), (weno5SubPoly 1 v).eval η = v 2) ∧
    ((weno5SubPoly 1 v).eval (1 / 2) = weno5FluxCand 1 v) := by
  intro v; have hv1 : v 1 = 0 := rfl; have hv2 : v 2 = 1 := rfl; have hv3 : v 3 = 0 := rfl
  have heval : ∀ η : ℝ, (weno5SubPoly1Literal v).eval η = -(η ^ 2) := fun η ↦ by
    rw [weno5SubPoly1Literal_def]; simp only [eval_mul, eval_add, eval_C, eval_X, eval_pow, hv1,
      hv2, hv3]; ring
  have hint : ∫ η in (-1 / 2 : ℝ)..(1 / 2), (weno5SubPoly1Literal v).eval η = -1 / 12 := by
    simp_rw [heval]; rw [intervalIntegral.integral_neg, integral_pow]; norm_num
  have hpt : (weno5SubPoly1Literal v).eval (1 / 2) = -1 / 4 := by rw [heval]; norm_num
  have hflux : weno5FluxCand 1 v = 5 / 6 := by rw [weno5FluxCand_one, hv1, hv2, hv3]; norm_num
  have hgoodInt : ∫ η in (-1 / 2 : ℝ)..(1 / 2), (weno5SubPoly 1 v).eval η = v 2 := by
    have h := intervalIntegral_weno5SubPoly 1 1 v
    rw [show ((1 : Fin 3) : ℝ) + ((1 : Fin 3) : ℝ) - 2 - 1 / 2 = -1 / 2 by norm_num,
      show ((1 : Fin 3) : ℝ) + ((1 : Fin 3) : ℝ) - 2 + 1 / 2 = 1 / 2 by norm_num] at h; exact h
  exact ⟨hint, by rw [hint, hv2]; norm_num, hpt, by rw [hpt, hflux]; norm_num,
    hgoodInt, weno5SubPoly_eval_half 1 v⟩

end FluxSplitting

/-! ### Section 2.2: WENO-LOC Smoothness Indicators, Weights, and Fourth-Order Accuracy -/

section WenoLoc

/-- Unnormalized Liu–Osher–Chan (WENO-LOC) nonlinear weight `d_k / (ε + β_k^LOC)^p`. -/
noncomputable def wenoLocAlpha (ε : ℝ) (p : ℕ) (v : Fin 5 → ℝ) (k : Fin 3) : ℝ :=
  weno5PowerAlpha ε p (fun j ↦ weno5LocBeta j v) k

/-- Normalized Liu–Osher–Chan (WENO-LOC) nonlinear weight `α_k^LOC / ∑_l α_l^LOC`. -/
noncomputable def wenoLocWeight (ε : ℝ) (p : ℕ) (v : Fin 5 → ℝ) (k : Fin 3) : ℝ :=
  weno5PowerWeight ε p (fun j ↦ weno5LocBeta j v) k

theorem wenoLocAlpha_def (ε : ℝ) (p : ℕ) (v : Fin 5 → ℝ) (k : Fin 3) :
    wenoLocAlpha ε p v k = weno5PowerAlpha ε p (fun j ↦ weno5LocBeta j v) k := rfl

theorem wenoLocWeight_def (ε : ℝ) (p : ℕ) (v : Fin 5 → ℝ) (k : Fin 3) :
    wenoLocWeight ε p v k = weno5PowerWeight ε p (fun j ↦ weno5LocBeta j v) k := rfl

/-- Positivity of `wenoLocAlpha` for `0 < ε`. -/
theorem wenoLocAlpha_pos {ε : ℝ} (hε : 0 < ε) (p : ℕ) (v : Fin 5 → ℝ) (k : Fin 3) :
    0 < wenoLocAlpha ε p v k := weno5PowerAlpha_pos hε (fun j ↦ weno5LocBeta_nonneg j v) k

/-- Positivity of `wenoLocWeight` for `0 < ε`. -/
theorem wenoLocWeight_pos {ε : ℝ} (hε : 0 < ε) (p : ℕ) (v : Fin 5 → ℝ) (k : Fin 3) :
    0 < wenoLocWeight ε p v k := weno5PowerWeight_pos hε (fun j ↦ weno5LocBeta_nonneg j v) k

/-- Partition of unity for `wenoLocWeight` when `0 < ε`. -/
theorem sum_wenoLocWeight_eq_one {ε : ℝ} (hε : 0 < ε) (p : ℕ) (v : Fin 5 → ℝ) :
    ∑ k : Fin 3, wenoLocWeight ε p v k = 1 :=
  sum_weno5PowerWeight_eq_one hε (fun j ↦ weno5LocBeta_nonneg j v)

/-- Strict upper bound `wenoLocWeight ε p v k < 1` for `0 < ε`. -/
theorem wenoLocWeight_lt_one {ε : ℝ} (hε : 0 < ε) (p : ℕ) (v : Fin 5 → ℝ) (k : Fin 3) :
    wenoLocWeight ε p v k < 1 := weno5PowerWeight_lt_one hε (fun j ↦ weno5LocBeta_nonneg j v) k

/-- Constant stencils recover `weno5LinearWeight` for `wenoLocWeight` when `0 < ε`. -/
theorem wenoLocWeight_const {ε : ℝ} (hε : 0 < ε) (p : ℕ) (c : ℝ) (k : Fin 3) :
    wenoLocWeight ε p (fun _ ↦ c) k = weno5LinearWeight k :=
  weno5PowerWeight_of_eq_beta hε le_rfl (fun j ↦ weno5LocBeta_const j c) k

/-- Exact $O(h^6)$ Taylor expansion of `weno5LocBeta 0 (weno5Stencil f x h)` for
`ContDiffAt ℝ 6 f x`, including `-(2 / 3) * f₁ * f₄ * h ^ 5` omitted in `arXiv:1909.13023v1`. -/
theorem weno5LocBeta_zero_taylor_isBigO {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 6 f x) :
    (fun h : ℝ ↦
        weno5LocBeta 0 (weno5Stencil f x h) -
          (iteratedDeriv 1 f x ^ 2 * h ^ 2 -
            2 * iteratedDeriv 1 f x * iteratedDeriv 2 f x * h ^ 3 +
            ((4 / 3 : ℝ) * iteratedDeriv 1 f x * iteratedDeriv 3 f x +
              (9 / 4 : ℝ) * iteratedDeriv 2 f x ^ 2) * h ^ 4 +
            (-(23 / 6 : ℝ) * iteratedDeriv 2 f x * iteratedDeriv 3 f x -
              (2 / 3 : ℝ) * iteratedDeriv 1 f x * iteratedDeriv 4 f x) * h ^ 5))
      =O[𝓝 (0 : ℝ)] (fun h : ℝ ↦ h ^ 6) := by
  have hf5 : ContDiffAt ℝ 5 f x := hf.of_le (by norm_cast)
  let f₂ := iteratedDeriv 2 f x; let f₃ := iteratedDeriv 3 f x; let f₄ := iteratedDeriv 4 f x
  refine (((((linComb_sq_taylor5 hf5 (-1) 1 0 0 0 (by norm_num)).const_mul_left (1 / 2 : ℝ)).add
    ((linComb_sq_taylor5 hf5 0 (-1) 1 0 0 (by norm_num)).const_mul_left (1 / 2 : ℝ))).add
    (linComb_sq_taylor5 hf5 1 (-2) 1 0 0 (by norm_num))).add (isBigO_mul_pow_of_continuousAt
      (by fun_prop : ContinuousAt (fun h : ℝ ↦ ((17 / 8 : ℝ) * f₂ * f₄ + (61 / 36 : ℝ) * f₃ ^ 2) +
        (-(137 / 72 : ℝ) * f₃ * f₄) * h + ((103 / 192 : ℝ) * f₄ ^ 2) * h ^ 2) 0) 6)).congr_left
    fun _ ↦ by
      rw [weno5LocBeta_zero, weno5Stencil_zero, weno5Stencil_one, weno5Stencil_two]
      simp only [stencilMom, f₂, f₃, f₄]; ring

/-- Exact $O(h^6)$ Taylor expansion of `weno5LocBeta 1 (weno5Stencil f x h)`. -/
theorem weno5LocBeta_one_taylor_isBigO {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 6 f x) :
    (fun h : ℝ ↦
        weno5LocBeta 1 (weno5Stencil f x h) -
          (iteratedDeriv 1 f x ^ 2 * h ^ 2 +
            ((1 / 3 : ℝ) * iteratedDeriv 1 f x * iteratedDeriv 3 f x +
              (5 / 4 : ℝ) * iteratedDeriv 2 f x ^ 2) * h ^ 4))
      =O[𝓝 (0 : ℝ)] (fun h : ℝ ↦ h ^ 6) := by
  have hf5 : ContDiffAt ℝ 5 f x := hf.of_le (by norm_cast)
  let f₂ := iteratedDeriv 2 f x; let f₃ := iteratedDeriv 3 f x; let f₄ := iteratedDeriv 4 f x
  refine (((((linComb_sq_taylor5 hf5 0 (-1) 1 0 0 (by norm_num)).const_mul_left (1 / 2 : ℝ)).add
    ((linComb_sq_taylor5 hf5 0 0 (-1) 1 0 (by norm_num)).const_mul_left (1 / 2 : ℝ))).add
    (linComb_sq_taylor5 hf5 0 1 (-2) 1 0 (by norm_num))).add (isBigO_mul_pow_of_continuousAt
      (by fun_prop : ContinuousAt (fun h : ℝ ↦ ((5 / 24 : ℝ) * f₂ * f₄ + (1 / 36 : ℝ) * f₃ ^ 2) +
        ((5 / 576 : ℝ) * f₄ ^ 2) * h ^ 2) 0) 6)).congr_left fun _ ↦ by
    rw [weno5LocBeta_one, weno5Stencil_one, weno5Stencil_two, weno5Stencil_three]
    simp only [stencilMom, f₂, f₃, f₄]; ring

/-- Exact $O(h^6)$ Taylor expansion of `weno5LocBeta 2 (weno5Stencil f x h)` for
`ContDiffAt ℝ 6 f x`, including `+(2 / 3) * f₁ * f₄ * h ^ 5` omitted in `arXiv:1909.13023v1`. -/
theorem weno5LocBeta_two_taylor_isBigO {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 6 f x) :
    (fun h : ℝ ↦
        weno5LocBeta 2 (weno5Stencil f x h) -
          (iteratedDeriv 1 f x ^ 2 * h ^ 2 +
            2 * iteratedDeriv 1 f x * iteratedDeriv 2 f x * h ^ 3 +
            ((4 / 3 : ℝ) * iteratedDeriv 1 f x * iteratedDeriv 3 f x +
              (9 / 4 : ℝ) * iteratedDeriv 2 f x ^ 2) * h ^ 4 +
            ((23 / 6 : ℝ) * iteratedDeriv 2 f x * iteratedDeriv 3 f x +
              (2 / 3 : ℝ) * iteratedDeriv 1 f x * iteratedDeriv 4 f x) * h ^ 5))
      =O[𝓝 (0 : ℝ)] (fun h : ℝ ↦ h ^ 6) := by
  refine ((weno5LocBeta_zero_taylor_isBigO hf).comp_tendsto
    (by simpa using continuous_neg.tendsto (0 : ℝ))).congr (fun h ↦ ?_)
    (fun _ ↦ by simp only [Function.comp_apply]; ring)
  have hsymm : weno5LocBeta 2 (weno5Stencil f x h) = weno5LocBeta 0 (weno5Stencil f x (-h)) := by
    rw [weno5LocBeta_two, weno5LocBeta_zero]
    simp only [weno5Stencil_zero, weno5Stencil_one, weno5Stencil_two, weno5Stencil_three,
      weno5Stencil_four, show x - 2 * (-h) = x + 2 * h by ring, show x - (-h) = x + h by ring]; ring
  simp only [Function.comp_apply, hsymm]; ring

/-- **Erratum 2 (Section 2.2, `eq:Tbetak`)**: on $f(t) = t + t^4 / 24$ at $x = 0$, the omitted
`-(2 / 3) * f₁ * f₄ * h ^ 5` term makes `(β₀ - h ^ 2) / h ^ 5 → -2 / 3 ≠ 0`. -/
theorem erratum_wenoLocBeta_taylor_dx5_counterexample :
    let f : ℝ → ℝ := fun t ↦ t + t ^ 4 / 24
    Tendsto (fun h : ℝ ↦ (weno5LocBeta 0 (weno5Stencil f 0 h) - h ^ 2) / h ^ 5)
      (𝓝[≠] 0) (𝓝 (-2 / 3)) ∧
    ¬ ((fun h : ℝ ↦ weno5LocBeta 0 (weno5Stencil f 0 h) - h ^ 2)
      =O[𝓝 (0 : ℝ)] (fun h : ℝ ↦ h ^ 6)) := by
  intro f
  have hdiv : ∀ᶠ h in 𝓝[≠] (0 : ℝ),
      (weno5LocBeta 0 (weno5Stencil f 0 h) - h ^ 2) / h ^ 5 =
        -(2 / 3 : ℝ) + (103 / 192 : ℝ) * h ^ 3 :=
    Eventually.mono self_mem_nhdsWithin fun h (hne : h ≠ 0) ↦ by
      rw [weno5LocBeta_zero, weno5Stencil_zero, weno5Stencil_one, weno5Stencil_two]
      simp only [f, zero_sub]; field_simp [hne]; ring
  have htend : Tendsto (fun h : ℝ ↦ (weno5LocBeta 0 (weno5Stencil f 0 h) - h ^ 2) / h ^ 5)
      (𝓝[≠] 0) (𝓝 (-2 / 3)) := by
    refine Tendsto.congr' (hdiv.mono fun _ hh ↦ hh.symm) ?_
    have hlim := ((tendsto_const_nhds (x := -(2 / 3 : ℝ))).add ((tendsto_const_nhds
      (x := (103 / 192 : ℝ))).mul ((continuous_pow 3).tendsto 0))).mono_left
      (nhdsWithin_le_nhds : 𝓝[≠] (0 : ℝ) ≤ 𝓝 0)
    rwa [show -(2 / 3 : ℝ) + (103 / 192 : ℝ) * (0 : ℝ) ^ 3 = -2 / 3 by norm_num] at hlim
  exact ⟨htend, fun hO ↦ not_isBigO_of_tendsto_div (by norm_num : 5 < 6) (by norm_num) htend
    (hO.mono nhdsWithin_le_nhds)⟩

private noncomputable def locShiftCoeff (s : ℝ) : Fin 3 → ℝ
  | 0 => 2 * (s - 1) | 1 => 2 * s | 2 => 2 * (s + 1)

private noncomputable def locWeightCoeff : Fin 3 → ℝ
  | 0 => 12 / 25 | 1 => 12 / 25 | 2 => -(24 / 25)

private lemma weno5LocBeta_shifted_taylor_isBigO {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 3 f x) (s : ℝ) (j : Fin 3) :
    (fun h : ℝ ↦ weno5LocBeta j (weno5Stencil f (x + s * h) h) - (iteratedDeriv 1 f x ^ 2 * h ^ 2 +
      locShiftCoeff s j * iteratedDeriv 1 f x * iteratedDeriv 2 f x * h ^ 3))
      =O[𝓝 (0 : ℝ)] (fun h : ℝ ↦ h ^ 4) := by
  let f₂ := iteratedDeriv 2 f x
  let dsq := fun w₀ w₁ w₂ w₃ w₄ hw0 ↦ linComb_sq_shifted3 hf w₀ w₁ w₂ w₃ w₄ s hw0
  rcases fin3_cases j with rfl | rfl | rfl
  · refine (((((dsq (-1) 1 0 0 0 (by norm_num)).const_mul_left (1 / 2 : ℝ)).add
      ((dsq 0 (-1) 1 0 0 (by norm_num)).const_mul_left (1 / 2 : ℝ))).add
      (dsq 1 (-2) 1 0 0 (by norm_num))).add (isBigO_mul_pow_of_continuousAt (by fun_prop :
        ContinuousAt (fun _ : ℝ ↦ ((1 / 2 : ℝ) * ((s - 3 / 2) ^ 2 + (s - 1 / 2) ^ 2) + 1) *
          f₂ ^ 2) 0) 4)).congr_left fun _ ↦ by
      rw [weno5LocBeta_zero, weno5Stencil_zero, weno5Stencil_one, weno5Stencil_two]
      simp only [stencilMom, locShiftCoeff, f₂]; ring
  · refine (((((dsq 0 (-1) 1 0 0 (by norm_num)).const_mul_left (1 / 2 : ℝ)).add
      ((dsq 0 0 (-1) 1 0 (by norm_num)).const_mul_left (1 / 2 : ℝ))).add
      (dsq 0 1 (-2) 1 0 (by norm_num))).add (isBigO_mul_pow_of_continuousAt (by fun_prop :
        ContinuousAt (fun _ : ℝ ↦ ((1 / 2 : ℝ) * ((s - 1 / 2) ^ 2 + (s + 1 / 2) ^ 2) + 1) *
          f₂ ^ 2) 0) 4)).congr_left fun _ ↦ by
      rw [weno5LocBeta_one, weno5Stencil_one, weno5Stencil_two, weno5Stencil_three]
      simp only [stencilMom, locShiftCoeff, f₂]; ring
  · refine (((((dsq 0 0 (-1) 1 0 (by norm_num)).const_mul_left (1 / 2 : ℝ)).add
      ((dsq 0 0 0 (-1) 1 (by norm_num)).const_mul_left (1 / 2 : ℝ))).add
      (dsq 0 0 1 (-2) 1 (by norm_num))).add (isBigO_mul_pow_of_continuousAt (by fun_prop :
        ContinuousAt (fun _ : ℝ ↦ ((1 / 2 : ℝ) * ((s + 1 / 2) ^ 2 + (s + 3 / 2) ^ 2) + 1) *
          f₂ ^ 2) 0) 4)).congr_left fun _ ↦ by
      rw [weno5LocBeta_two, weno5Stencil_two, weno5Stencil_three, weno5Stencil_four]
      simp only [stencilMom, locShiftCoeff, f₂]; ring

private lemma wenoLocWeight_taylor_shifted {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 4 f x) (hf' : deriv f x ≠ 0) (s : ℝ) :
    (∀ᶠ h in 𝓝[≠] (0 : ℝ),
      ∑ k : Fin 3, wenoLocWeight 0 2 (weno5Stencil f (x + s * h) h) k = 1) ∧
    (∀ k : Fin 3, (fun h : ℝ ↦ wenoLocWeight 0 2 (weno5Stencil f (x + s * h) h) k -
      (weno5LinearWeight k + locWeightCoeff k * (iteratedDeriv 2 f x / deriv f x) * h))
      =O[𝓝[≠] (0 : ℝ)] (fun h : ℝ ↦ h ^ 2)) := by
  have hf1_ne : iteratedDeriv 1 f x ≠ 0 := by rwa [iteratedDeriv_one]
  let r₂ := iteratedDeriv 2 f x / deriv f x
  let a := fun j ↦ locShiftCoeff s j * r₂; let w₁ := fun k ↦ locWeightCoeff k * r₂
  have hmain := weno5PowerWeight_quad_taylor (r := 2) (Or.inl rfl) hf1_ne
    (fun j h ↦ weno5LocBeta j (weno5Stencil f (x + s * h) h)) a (fun _ ↦ 0) w₁ (fun _ ↦ 0)
    (fun j ↦ (weno5LocBeta_shifted_taylor_isBigO (hf.of_le (by norm_cast)) s j).congr_left
      fun _ ↦ by simp only [a, r₂, zero_mul, add_zero, ← iteratedDeriv_one]; field_simp [hf1_ne])
    (fun (k : Fin 3) ↦ by
      rcases fin3_cases k with rfl | rfl | rfl <;>
        (dsimp only [a, w₁]; simp only [ratioD1, ratioT1, locShiftCoeff, locWeightCoeff,
          weno5LinearWeight_zero, weno5LinearWeight_one, weno5LinearWeight_two]; ring))
    (fun h ↦ absurd h (by norm_num))
  refine ⟨?_, fun k ↦ (hmain.2 k).congr_left fun _ ↦ by
    rw [wenoLocWeight_def]; simp only [w₁, r₂, zero_mul, add_zero]⟩
  filter_upwards [hmain.1] with h hh
  simpa only [wenoLocWeight_def] using sum_weno5PowerWeight_zero_eq_one hh

/-- Exact $O(h^2)$ Taylor expansion of the WENO-LOC nonlinear weights (`ε = 0`, `p = 2`). -/
theorem wenoLocWeight_taylor_isBigO {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 4 f x) (hf' : deriv f x ≠ 0) (k : Fin 3) :
    (fun h : ℝ ↦
        wenoLocWeight 0 2 (weno5Stencil f x h) k -
          (weno5LinearWeight k +
            (match k with | 0 => (12 / 25 : ℝ) | 1 => 12 / 25 | 2 => -(24 / 25)) *
              (iteratedDeriv 2 f x / deriv f x) * h))
      =O[𝓝[≠] (0 : ℝ)] (fun h : ℝ ↦ h ^ 2) := by
  refine ((wenoLocWeight_taylor_shifted hf hf' 0).2 k).congr_left fun _ ↦ ?_
  simp only [zero_mul, add_zero]; rcases fin3_cases k with rfl | rfl | rfl <;> rfl

/-- First-order convergence of WENO-LOC nonlinear weights (`ε = 0`, `p = 2`) to
`weno5LinearWeight`. -/
theorem wenoLocWeight_sub_linear_isBigO {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 4 f x) (hf' : deriv f x ≠ 0) (k : Fin 3) :
    (fun h : ℝ ↦ wenoLocWeight 0 2 (weno5Stencil f x h) k - weno5LinearWeight k)
      =O[𝓝[≠] (0 : ℝ)] (fun h : ℝ ↦ h) := by
  have h1 := ((wenoLocWeight_taylor_shifted hf hf' 0).2 k).trans
    ((isBigO_pow_of_le nhdsWithin_le_nhds (by norm_num : 1 ≤ 2)).congr_right fun _ ↦ by ring)
  have h2 := (Asymptotics.isBigO_refl (fun h : ℝ ↦ h) (𝓝[≠] 0)).const_mul_left
    (locWeightCoeff k * (iteratedDeriv 2 f x / deriv f x))
  exact ((h1.congr_right fun _ ↦ by ring).add h2).congr_left fun _ ↦ by
    simp only [zero_mul, add_zero]; ring

/-- **Erratum 3 (Section 2.2, `WL1`)**: on $f(t) = t + t^2 / 2$ at $x = 0$,
`(wenoLocWeight 0 2 (weno5Stencil f 0 h) 1 - 6 / 10) / h → 12 / 25 ≠ 0`. -/
theorem erratum_wenoLocWeight_WL1_counterexample :
    let f : ℝ → ℝ := fun t ↦ t + t ^ 2 / 2
    Tendsto (fun h : ℝ ↦ (wenoLocWeight 0 2 (weno5Stencil f 0 h) 1 - 6 / 10) / h)
      (𝓝[≠] 0) (𝓝 (12 / 25)) ∧
    ¬ ((fun h : ℝ ↦ wenoLocWeight 0 2 (weno5Stencil f 0 h) 1 - 6 / 10)
      =O[𝓝[≠] (0 : ℝ)] (fun h : ℝ ↦ h ^ 2)) := by
  intro f
  have hcd : ContDiffAt ℝ 4 f 0 := (contDiff_id.add ((contDiff_id.pow 2).div_const 2)).contDiffAt
  obtain ⟨hf', hf''⟩ := quad_example_derivs
  have hO := wenoLocWeight_taylor_isBigO hcd (by dsimp only [f]; rw [hf']; norm_num) 1
  dsimp only [f] at hO; rw [weno5LinearWeight_one, hf', hf'', div_one, mul_one] at hO
  have hdiv : (fun h : ℝ ↦ (wenoLocWeight 0 2 (weno5Stencil f 0 h) 1 - 6 / 10) / h - 12 / 25)
      =O[𝓝[≠] (0 : ℝ)] (fun h : ℝ ↦ h) :=
    (isBigO_div_self (k := 1) hO).congr' (Eventually.mono self_mem_nhdsWithin fun h (hne : h ≠ 0) ↦
      by dsimp only [f]; field_simp [hne]; ring) (EventuallyEq.of_eq (funext fun _ ↦ by ring))
  have htend : Tendsto (fun h : ℝ ↦ (wenoLocWeight 0 2 (weno5Stencil f 0 h) 1 - 6 / 10) / h)
      (𝓝[≠] 0) (𝓝 (12 / 25)) := by
    simpa using (hdiv.trans_tendsto ((continuous_id.tendsto 0).mono_left
      (nhdsWithin_le_nhds : 𝓝[≠] (0 : ℝ) ≤ 𝓝 0))).add (tendsto_const_nhds (x := (12 / 25 : ℝ)))
  exact ⟨htend, not_isBigO_of_tendsto_div (by norm_num : 1 < 2) (by norm_num)
    (htend.congr fun _ ↦ by simp only [pow_one])⟩

private noncomputable def weno5CandCubicCoeffLocal : Fin 3 → ℝ
  | 0 => -(1 / 4) | 1 => 1 / 12 | 2 => -(1 / 12)

private lemma weno5FluxCand_sub_linearFlux_taylor_shifted {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 4 f x) (k : Fin 3) (s : ℝ) :
    (fun h : ℝ ↦ weno5FluxCand k (weno5Stencil f (x + s * h) h) -
      weno5LinearFlux (weno5Stencil f (x + s * h) h) -
      weno5CandCubicCoeffLocal k * iteratedDeriv 3 f x * h ^ 3)
      =O[𝓝[≠] (0 : ℝ)] (fun h : ℝ ↦ h ^ 4) := by
  have hlin : ∀ w₀ w₁ w₂ w₃ w₄, (fun h : ℝ ↦
      (w₀ * f (x + s * h - 2 * h) + w₁ * f (x + s * h - h) + w₂ * f (x + s * h) +
        w₃ * f (x + s * h + h) + w₄ * f (x + s * h + 2 * h)) -
      (iteratedDeriv 0 f x * stencilMom w₀ w₁ w₂ w₃ w₄ s 0 +
        iteratedDeriv 1 f x * stencilMom w₀ w₁ w₂ w₃ w₄ s 1 * h +
        (iteratedDeriv 2 f x / 2) * stencilMom w₀ w₁ w₂ w₃ w₄ s 2 * h ^ 2 +
        (iteratedDeriv 3 f x / 6) * stencilMom w₀ w₁ w₂ w₃ w₄ s 3 * h ^ 3))
      =O[𝓝[≠] (0 : ℝ)] (fun h : ℝ ↦ h ^ 4) := fun w₀ w₁ w₂ w₃ w₄ ↦
    ((taylor_stencil_linComb hf w₀ w₁ w₂ w₃ w₄ s).mono nhdsWithin_le_nhds).congr_left fun _ ↦ by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.factorial, Nat.cast_mul, Nat.cast_one]; norm_num
  rcases fin3_cases k with rfl | rfl | rfl
  · exact (hlin (18 / 60) (-57 / 60) (63 / 60) (-27 / 60) (3 / 60)).congr_left fun _ ↦ by
      rw [weno5FluxCand_zero, weno5LinearFlux_def, weno5Stencil_zero, weno5Stencil_one,
        weno5Stencil_two, weno5Stencil_three, weno5Stencil_four]
      simp only [stencilMom, weno5CandCubicCoeffLocal]; ring
  · exact (hlin (-2 / 60) (3 / 60) (3 / 60) (-7 / 60) (3 / 60)).congr_left fun _ ↦ by
      rw [weno5FluxCand_one, weno5LinearFlux_def, weno5Stencil_zero, weno5Stencil_one,
        weno5Stencil_two, weno5Stencil_three, weno5Stencil_four]
      simp only [stencilMom, weno5CandCubicCoeffLocal]; ring
  · exact (hlin (-2 / 60) (13 / 60) (-27 / 60) (23 / 60) (-7 / 60)).congr_left fun _ ↦ by
      rw [weno5FluxCand_two, weno5LinearFlux_def, weno5Stencil_zero, weno5Stencil_one,
        weno5Stencil_two, weno5Stencil_three, weno5Stencil_four]
      simp only [stencilMom, weno5CandCubicCoeffLocal]; ring

/-- Fourth-order accuracy of the WENO-LOC flux difference (`ε = 0`, `p = 2`) in smooth monotone
regions (`ContDiffAt ℝ 6 f x` and `deriv f x ≠ 0`). -/
theorem wenoLoc_smooth_fourth_order {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 6 f x) (hf' : deriv f x ≠ 0) :
    (fun h : ℝ ↦
        (weno5Recon (wenoLocWeight 0 2 (weno5Stencil f x h)) (weno5Stencil f x h) -
          weno5Recon (wenoLocWeight 0 2 (weno5Stencil f (x - h) h))
            (weno5Stencil f (x - h) h)) / h - deriv f x)
      =O[𝓝[≠] (0 : ℝ)] (fun h : ℝ ↦ h ^ 4) := by
  have hf4 : ContDiffAt ℝ 4 f x := hf.of_le (by norm_cast)
  have hPosS := wenoLocWeight_taylor_shifted hf4 hf' 0
  have hNegS := wenoLocWeight_taylor_shifted hf4 hf' (-1)
  let ωPos : ℝ → Fin 3 → ℝ := fun h ↦ wenoLocWeight 0 2 (weno5Stencil f x h)
  let ωNeg : ℝ → Fin 3 → ℝ := fun h ↦ wenoLocWeight 0 2 (weno5Stencil f (x - h) h)
  have hsumPos : ∀ᶠ h in 𝓝[≠] (0 : ℝ), ∑ k : Fin 3, ωPos h k = 1 :=
    hPosS.1.mono fun _ hh ↦ by simpa only [ωPos, zero_mul, add_zero] using hh
  have hsumNeg : ∀ᶠ h in 𝓝[≠] (0 : ℝ), ∑ k : Fin 3, ωNeg h k = 1 :=
    hNegS.1.mono fun h hh ↦ by simpa only [ωNeg, show x + (-1 : ℝ) * h = x - h by ring] using hh
  obtain ⟨hPos, hNeg, hDiff⟩ := weight_bounds_of_shifted_taylor (ωPos := ωPos) (ωNeg := ωNeg)
    (r := 1) (fun k ↦ locWeightCoeff k * (iteratedDeriv 2 f x / deriv f x))
    (fun k ↦ (hPosS.2 k).congr_left fun _ ↦ by simp only [ωPos, zero_mul, add_zero, pow_one])
    (fun k ↦ (hNegS.2 k).congr_left fun h ↦ by
      simp only [ωNeg, show x + (-1 : ℝ) * h = x - h by ring, pow_one])
  have hdev : (fun h : ℝ ↦
      (weno5Recon (ωPos h) (weno5Stencil f x h) - weno5LinearFlux (weno5Stencil f x h)) -
      (weno5Recon (ωNeg h) (weno5Stencil f (x - h) h) -
        weno5LinearFlux (weno5Stencil f (x - h) h))) =O[𝓝[≠] (0 : ℝ)] (fun h : ℝ ↦ h ^ 5) := by
    have hterm : ∀ k : Fin 3, (fun h : ℝ ↦
        (ωPos h k - weno5LinearWeight k) * (weno5FluxCand k (weno5Stencil f x h) -
          weno5LinearFlux (weno5Stencil f x h)) - (ωNeg h k - weno5LinearWeight k) *
          (weno5FluxCand k (weno5Stencil f (x - h) h) -
            weno5LinearFlux (weno5Stencil f (x - h) h))) =O[𝓝[≠] (0 : ℝ)] (fun h : ℝ ↦ h ^ 5) :=
      fun k ↦ by
        have hrPos : (fun h : ℝ ↦ weno5FluxCand k (weno5Stencil f x h) - weno5LinearFlux
            (weno5Stencil f x h) - weno5CandCubicCoeffLocal k * iteratedDeriv 3 f x * h ^ 3)
            =O[𝓝[≠] (0 : ℝ)] (fun h ↦ h ^ 4) :=
          (weno5FluxCand_sub_linearFlux_taylor_shifted hf4 k 0).congr_left fun _ ↦ by
            simp only [zero_mul, add_zero]
        have hrNeg : (fun h : ℝ ↦ weno5FluxCand k (weno5Stencil f (x - h) h) - weno5LinearFlux
            (weno5Stencil f (x - h) h) - weno5CandCubicCoeffLocal k * iteratedDeriv 3 f x * h ^ 3)
            =O[𝓝[≠] (0 : ℝ)] (fun h ↦ h ^ 4) :=
          (weno5FluxCand_sub_linearFlux_taylor_shifted hf4 k (-1)).congr_left fun h ↦ by
            rw [show x + (-1 : ℝ) * h = x - h by ring]
        exact (((isBigO_mul_pow_ge nhdsWithin_le_nhds (m := 1) (n := 4) (k := 5) le_rfl (hPos k)
          hrPos).sub (isBigO_mul_pow_ge nhdsWithin_le_nhds (m := 1) (n := 4) (k := 5) le_rfl
          (hNeg k) hrNeg)).add (isBigO_mul_pow_ge nhdsWithin_le_nhds (m := 2) (n := 3) (k := 5)
          le_rfl (hDiff k) ((Asymptotics.isBigO_refl (fun h : ℝ ↦ h ^ 3) (𝓝[≠] 0)).const_mul_left
            (weno5CandCubicCoeffLocal k * iteratedDeriv 3 f x)))).congr_left fun _ ↦ by ring
    refine (((hterm 0).add (hterm 1)).add (hterm 2)).congr' ?_ EventuallyEq.rfl
    filter_upwards [hsumPos, hsumNeg] with h hp hn
    have hsum3 : (∑ k : Fin 3, ((ωPos h k - weno5LinearWeight k) *
        (weno5FluxCand k (weno5Stencil f x h) - weno5LinearFlux (weno5Stencil f x h)) -
      (ωNeg h k - weno5LinearWeight k) * (weno5FluxCand k (weno5Stencil f (x - h) h) -
        weno5LinearFlux (weno5Stencil f (x - h) h)))) = _ := Fin.sum_univ_three _
    rw [← hsum3, Finset.sum_sub_distrib, ← weno5Recon_sub_linearFlux hp,
      ← weno5Recon_sub_linearFlux hn]
  exact (((weno5LinearFlux_diff_taylor_isBigO hf).trans
    (isBigO_pow_of_le nhdsWithin_le_nhds (by norm_num : 4 ≤ 5))).add
    (isBigO_div_self (k := 4) hdev)).congr_left fun _ ↦ by dsimp only [ωPos, ωNeg]; ring

end WenoLoc

/-! ### Section 2.3: WENO-JS5 Smoothness Indicators, Weights, and Fifth-Order Accuracy -/

section WenoJS

/-- Unnormalized Jiang–Shu fifth-order (WENO-JS5) nonlinear weight `d_k / (ε + β_k^JS)^p`. -/
noncomputable def wenoJSAlpha (ε : ℝ) (p : ℕ) (v : Fin 5 → ℝ) (k : Fin 3) : ℝ :=
  weno5PowerAlpha ε p (fun j ↦ weno5JSBeta j v) k

/-- Normalized Jiang–Shu fifth-order (WENO-JS5) nonlinear weight `α_k^JS / ∑_l α_l^JS`. -/
noncomputable def wenoJSWeight (ε : ℝ) (p : ℕ) (v : Fin 5 → ℝ) (k : Fin 3) : ℝ :=
  weno5PowerWeight ε p (fun j ↦ weno5JSBeta j v) k

theorem wenoJSAlpha_def (ε : ℝ) (p : ℕ) (v : Fin 5 → ℝ) (k : Fin 3) :
    wenoJSAlpha ε p v k = weno5PowerAlpha ε p (fun j ↦ weno5JSBeta j v) k := rfl

theorem wenoJSWeight_def (ε : ℝ) (p : ℕ) (v : Fin 5 → ℝ) (k : Fin 3) :
    wenoJSWeight ε p v k = weno5PowerWeight ε p (fun j ↦ weno5JSBeta j v) k := rfl

/-- Positivity of `wenoJSAlpha` for `0 < ε`. -/
theorem wenoJSAlpha_pos {ε : ℝ} (hε : 0 < ε) (p : ℕ) (v : Fin 5 → ℝ) (k : Fin 3) :
    0 < wenoJSAlpha ε p v k := weno5PowerAlpha_pos hε (fun j ↦ weno5JSBeta_nonneg j v) k

/-- Positivity of `wenoJSWeight` for `0 < ε`. -/
theorem wenoJSWeight_pos {ε : ℝ} (hε : 0 < ε) (p : ℕ) (v : Fin 5 → ℝ) (k : Fin 3) :
    0 < wenoJSWeight ε p v k := weno5PowerWeight_pos hε (fun j ↦ weno5JSBeta_nonneg j v) k

/-- Partition of unity for `wenoJSWeight` when `0 < ε`. -/
theorem sum_wenoJSWeight_eq_one {ε : ℝ} (hε : 0 < ε) (p : ℕ) (v : Fin 5 → ℝ) :
    ∑ k : Fin 3, wenoJSWeight ε p v k = 1 :=
  sum_weno5PowerWeight_eq_one hε (fun j ↦ weno5JSBeta_nonneg j v)

/-- Strict upper bound `wenoJSWeight ε p v k < 1` for `0 < ε`. -/
theorem wenoJSWeight_lt_one {ε : ℝ} (hε : 0 < ε) (p : ℕ) (v : Fin 5 → ℝ) (k : Fin 3) :
    wenoJSWeight ε p v k < 1 := weno5PowerWeight_lt_one hε (fun j ↦ weno5JSBeta_nonneg j v) k

/-- Constant stencils recover `weno5LinearWeight` for `wenoJSWeight` when `0 < ε`. -/
theorem wenoJSWeight_const {ε : ℝ} (hε : 0 < ε) (p : ℕ) (c : ℝ) (k : Fin 3) :
    wenoJSWeight ε p (fun _ ↦ c) k = weno5LinearWeight k :=
  weno5PowerWeight_of_eq_beta hε le_rfl (fun j ↦ weno5JSBeta_const j c) k

/-- Exact $O(h^6)$ Taylor expansion of `weno5JSBeta 0 (weno5Stencil f x h)`. -/
theorem weno5JSBeta_zero_taylor_isBigO {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 6 f x) :
    (fun h : ℝ ↦
        weno5JSBeta 0 (weno5Stencil f x h) -
          (iteratedDeriv 1 f x ^ 2 * h ^ 2 +
            ((13 / 12 : ℝ) * iteratedDeriv 2 f x ^ 2 -
              (2 / 3 : ℝ) * iteratedDeriv 1 f x * iteratedDeriv 3 f x) * h ^ 4 +
            (-(13 / 6 : ℝ) * iteratedDeriv 2 f x * iteratedDeriv 3 f x +
              (1 / 2 : ℝ) * iteratedDeriv 1 f x * iteratedDeriv 4 f x) * h ^ 5))
      =O[𝓝 (0 : ℝ)] (fun h : ℝ ↦ h ^ 6) := by
  have hf5 : ContDiffAt ℝ 5 f x := hf.of_le (by norm_cast)
  let f₂ := iteratedDeriv 2 f x; let f₃ := iteratedDeriv 3 f x; let f₄ := iteratedDeriv 4 f x
  refine ((((linComb_sq_taylor5 hf5 1 (-2) 1 0 0 (by norm_num)).const_mul_left (13 / 12 : ℝ)).add
    ((linComb_sq_taylor5 hf5 1 (-4) 3 0 0 (by norm_num)).const_mul_left (1 / 4 : ℝ))).add
    (isBigO_mul_pow_of_continuousAt (by fun_prop : ContinuousAt (fun h : ℝ ↦ ((91 / 72 : ℝ) *
      f₂ * f₄ + (43 / 36 : ℝ) * f₃ ^ 2) + (-(103 / 72 : ℝ) * f₃ * f₄) * h +
      ((745 / 1728 : ℝ) * f₄ ^ 2) * h ^ 2) 0) 6)).congr_left fun _ ↦ by
    rw [weno5JSBeta_zero, weno5Stencil_zero, weno5Stencil_one, weno5Stencil_two]
    simp only [stencilMom, f₂, f₃, f₄]; ring

/-- Exact $O(h^6)$ Taylor expansion of `weno5JSBeta 1 (weno5Stencil f x h)`. -/
theorem weno5JSBeta_one_taylor_isBigO {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 6 f x) :
    (fun h : ℝ ↦
        weno5JSBeta 1 (weno5Stencil f x h) -
          (iteratedDeriv 1 f x ^ 2 * h ^ 2 +
            ((13 / 12 : ℝ) * iteratedDeriv 2 f x ^ 2 +
              (1 / 3 : ℝ) * iteratedDeriv 1 f x * iteratedDeriv 3 f x) * h ^ 4))
      =O[𝓝 (0 : ℝ)] (fun h : ℝ ↦ h ^ 6) := by
  have hf5 : ContDiffAt ℝ 5 f x := hf.of_le (by norm_cast)
  let f₂ := iteratedDeriv 2 f x; let f₃ := iteratedDeriv 3 f x; let f₄ := iteratedDeriv 4 f x
  refine ((((linComb_sq_taylor5 hf5 0 1 (-2) 1 0 (by norm_num)).const_mul_left (13 / 12 : ℝ)).add
    ((linComb_sq_taylor5 hf5 0 (-1) 0 1 0 (by norm_num)).const_mul_left (1 / 4 : ℝ))).add
    (isBigO_mul_pow_of_continuousAt (by fun_prop : ContinuousAt (fun h : ℝ ↦ ((13 / 72 : ℝ) *
      f₂ * f₄ + (1 / 36 : ℝ) * f₃ ^ 2) + ((13 / 1728 : ℝ) * f₄ ^ 2) * h ^ 2) 0) 6)).congr_left
    fun _ ↦ by
      rw [weno5JSBeta_one, weno5Stencil_one, weno5Stencil_two, weno5Stencil_three]
      simp only [stencilMom, f₂, f₃, f₄]; ring

/-- Exact $O(h^6)$ Taylor expansion of `weno5JSBeta 2 (weno5Stencil f x h)`. -/
theorem weno5JSBeta_two_taylor_isBigO {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 6 f x) :
    (fun h : ℝ ↦
        weno5JSBeta 2 (weno5Stencil f x h) -
          (iteratedDeriv 1 f x ^ 2 * h ^ 2 +
            ((13 / 12 : ℝ) * iteratedDeriv 2 f x ^ 2 -
              (2 / 3 : ℝ) * iteratedDeriv 1 f x * iteratedDeriv 3 f x) * h ^ 4 +
            ((13 / 6 : ℝ) * iteratedDeriv 2 f x * iteratedDeriv 3 f x -
              (1 / 2 : ℝ) * iteratedDeriv 1 f x * iteratedDeriv 4 f x) * h ^ 5))
      =O[𝓝 (0 : ℝ)] (fun h : ℝ ↦ h ^ 6) := by
  refine ((weno5JSBeta_zero_taylor_isBigO hf).comp_tendsto
    (by simpa using continuous_neg.tendsto (0 : ℝ))).congr (fun h ↦ ?_)
    (fun _ ↦ by simp only [Function.comp_apply]; ring)
  have hsymm : weno5JSBeta 2 (weno5Stencil f x h) = weno5JSBeta 0 (weno5Stencil f x (-h)) := by
    rw [weno5JSBeta_two, weno5JSBeta_zero]
    simp only [weno5Stencil_zero, weno5Stencil_one, weno5Stencil_two, weno5Stencil_three,
      weno5Stencil_four, show x - 2 * (-h) = x + 2 * h by ring, show x - (-h) = x + h by ring]; ring
  simp only [Function.comp_apply, hsymm]; ring

private noncomputable def jsCandCubicShift : Fin 3 → ℝ
  | 0 => -(2 / 3) | 1 => 1 / 3 | 2 => -(2 / 3)

private noncomputable def jsWeightCoeff : Fin 3 → ℝ
  | 0 => 3 / 25 | 1 => -(12 / 25) | 2 => 9 / 25

private lemma weno5JSBeta_shifted_taylor_isBigO {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 4 f x) (s : ℝ) (j : Fin 3) :
    (fun h : ℝ ↦
        weno5JSBeta j (weno5Stencil f (x + s * h) h) -
          (iteratedDeriv 1 f x ^ 2 * h ^ 2 +
            2 * s * iteratedDeriv 1 f x * iteratedDeriv 2 f x * h ^ 3 +
            ((s ^ 2 + 13 / 12) * iteratedDeriv 2 f x ^ 2 +
              (s ^ 2 + jsCandCubicShift j) * iteratedDeriv 1 f x * iteratedDeriv 3 f x) * h ^ 4))
      =O[𝓝 (0 : ℝ)] (fun h : ℝ ↦ h ^ 5) := by
  let f₂ := iteratedDeriv 2 f x; let f₃ := iteratedDeriv 3 f x
  let dsq := fun w₀ w₁ w₂ w₃ w₄ hw0 ↦ linComb_sq_shifted4 hf w₀ w₁ w₂ w₃ w₄ s hw0
  rcases fin3_cases j with rfl | rfl | rfl
  · refine ((((dsq 1 (-2) 1 0 0 (by norm_num)).const_mul_left (13 / 12 : ℝ)).add
      ((dsq 1 (-4) 3 0 0 (by norm_num)).const_mul_left (1 / 4 : ℝ))).add
      (isBigO_mul_pow_of_continuousAt (by fun_prop : ContinuousAt (fun h : ℝ ↦ ((13 / 6 *
        (s - 1) + s * (s ^ 2 - 2 / 3)) * f₂ * f₃) + ((13 / 12 * (s - 1) ^ 2 + 1 / 4 *
        (s ^ 2 - 2 / 3) ^ 2) * f₃ ^ 2) * h) 0) 5)).congr_left fun _ ↦ by
      rw [weno5JSBeta_zero, weno5Stencil_zero, weno5Stencil_one, weno5Stencil_two]
      simp only [stencilMom, jsCandCubicShift, f₂, f₃]; ring
  · refine ((((dsq 0 1 (-2) 1 0 (by norm_num)).const_mul_left (13 / 12 : ℝ)).add
      ((dsq 0 (-1) 0 1 0 (by norm_num)).const_mul_left (1 / 4 : ℝ))).add
      (isBigO_mul_pow_of_continuousAt (by fun_prop : ContinuousAt (fun h : ℝ ↦ ((13 / 6 * s +
        s * (s ^ 2 + 1 / 3)) * f₂ * f₃) + ((13 / 12 * s ^ 2 + 1 / 4 * (s ^ 2 + 1 / 3) ^ 2) *
        f₃ ^ 2) * h) 0) 5)).congr_left fun _ ↦ by
      rw [weno5JSBeta_one, weno5Stencil_one, weno5Stencil_two, weno5Stencil_three]
      simp only [stencilMom, jsCandCubicShift, f₂, f₃]; ring
  · refine ((((dsq 0 0 1 (-2) 1 (by norm_num)).const_mul_left (13 / 12 : ℝ)).add
      ((dsq 0 0 3 (-4) 1 (by norm_num)).const_mul_left (1 / 4 : ℝ))).add
      (isBigO_mul_pow_of_continuousAt (by fun_prop : ContinuousAt (fun h : ℝ ↦ ((13 / 6 *
        (s + 1) + s * (s ^ 2 - 2 / 3)) * f₂ * f₃) + ((13 / 12 * (s + 1) ^ 2 + 1 / 4 *
        (s ^ 2 - 2 / 3) ^ 2) * f₃ ^ 2) * h) 0) 5)).congr_left fun _ ↦ by
      rw [weno5JSBeta_two, weno5Stencil_two, weno5Stencil_three, weno5Stencil_four]
      simp only [stencilMom, jsCandCubicShift, f₂, f₃]; ring

private lemma wenoJSWeight_taylor_shifted {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 4 f x) (hf' : deriv f x ≠ 0) (s : ℝ) :
    (∀ᶠ h in 𝓝[≠] (0 : ℝ),
      ∑ k : Fin 3, wenoJSWeight 0 2 (weno5Stencil f (x + s * h) h) k = 1) ∧
    (∀ k : Fin 3, (fun h : ℝ ↦ wenoJSWeight 0 2 (weno5Stencil f (x + s * h) h) k -
      (weno5LinearWeight k + jsWeightCoeff k * (iteratedDeriv 3 f x / deriv f x) * h ^ 2))
      =O[𝓝[≠] (0 : ℝ)] (fun h : ℝ ↦ h ^ 3)) := by
  have hf1_ne : iteratedDeriv 1 f x ≠ 0 := by rwa [iteratedDeriv_one]
  let r₂ := iteratedDeriv 2 f x / deriv f x; let r₃ := iteratedDeriv 3 f x / deriv f x
  let b : Fin 3 → ℝ := fun j ↦ (s ^ 2 + 13 / 12) * r₂ ^ 2 + (s ^ 2 + jsCandCubicShift j) * r₃
  let w₂ : Fin 3 → ℝ := fun k ↦ jsWeightCoeff k * r₃
  have hmain := weno5PowerWeight_quad_taylor (r := 3) (Or.inr rfl) hf1_ne
    (fun j h ↦ weno5JSBeta j (weno5Stencil f (x + s * h) h)) (fun _ ↦ 2 * s * r₂) b
    (fun _ ↦ 0) w₂
    (fun j ↦ (weno5JSBeta_shifted_taylor_isBigO hf s j).congr_left fun _ ↦ by
      simp only [b, r₂, r₃, ← iteratedDeriv_one]; field_simp [hf1_ne])
    (fun (k : Fin 3) ↦ by
      rcases fin3_cases k with rfl | rfl | rfl <;>
        (simp only [ratioD1, ratioT1, weno5LinearWeight_zero, weno5LinearWeight_one,
          weno5LinearWeight_two]; ring))
    (fun _ (k : Fin 3) ↦ by
      rcases fin3_cases k with rfl | rfl | rfl <;>
        (dsimp only [b, w₂]; simp only [ratioD1, ratioT1, ratioQ2, ratioD2, ratioT2,
          jsCandCubicShift, jsWeightCoeff, weno5LinearWeight_zero, weno5LinearWeight_one,
          weno5LinearWeight_two]; ring))
  refine ⟨?_, fun k ↦ (hmain.2 k).congr_left fun _ ↦ by
    rw [wenoJSWeight_def]; simp only [w₂, r₃, zero_mul, add_zero]⟩
  filter_upwards [hmain.1] with h hh
  simpa only [wenoJSWeight_def] using sum_weno5PowerWeight_zero_eq_one hh

/-- Exact $O(h^3)$ Taylor expansion of the WENO-JS5 nonlinear weights (`ε = 0`, `p = 2`). -/
theorem wenoJSWeight_taylor_isBigO {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 5 f x) (hf' : deriv f x ≠ 0) (k : Fin 3) :
    (fun h : ℝ ↦
        wenoJSWeight 0 2 (weno5Stencil f x h) k -
          (weno5LinearWeight k +
            (match k with | 0 => (3 / 25 : ℝ) | 1 => -(12 / 25) | 2 => 9 / 25) *
              (iteratedDeriv 3 f x / deriv f x) * h ^ 2))
      =O[𝓝[≠] (0 : ℝ)] (fun h : ℝ ↦ h ^ 3) := by
  refine ((wenoJSWeight_taylor_shifted (hf.of_le (by norm_cast)) hf' 0).2 k).congr_left
    fun _ ↦ by simp only [zero_mul, add_zero]; rcases fin3_cases k with rfl | rfl | rfl <;> rfl

/-- **Erratum 4 (Section 2.3, `WJS12`)**: on $f(t) = t + t^2 / 2$ at $x = 0$, all three WENO-JS5
smoothness indicators equal `h ^ 2 + (13 / 12) * h ^ 4`, so `wenoJSWeight 0 2 = weno5LinearWeight`
for `h ≠ 0`, refuting the printed `f'' / f'` factor in `(WJS12)`. -/
theorem erratum_wenoJSWeight_WJS12_counterexample :
    let f : ℝ → ℝ := fun t ↦ t + t ^ 2 / 2
    (∀ h : ℝ, ∀ k : Fin 3, weno5JSBeta k (weno5Stencil f 0 h) = h ^ 2 + (13 / 12 : ℝ) * h ^ 4) ∧
    (∀ h : ℝ, h ≠ 0 → ∀ k : Fin 3,
      wenoJSWeight 0 2 (weno5Stencil f 0 h) k = weno5LinearWeight k) ∧
    ¬ ((fun h : ℝ ↦ wenoJSWeight 0 2 (weno5Stencil f 0 h) 0 -
        (1 / 10 + (3 / 25) * (iteratedDeriv 2 f 0 / deriv f 0) * h ^ 2))
      =O[𝓝[≠] (0 : ℝ)] (fun h : ℝ ↦ h ^ 3)) := by
  intro f
  have hbeta : ∀ h : ℝ, ∀ k : Fin 3,
      weno5JSBeta k (weno5Stencil f 0 h) = h ^ 2 + (13 / 12 : ℝ) * h ^ 4 := fun h k ↦ by
    rcases fin3_cases k with rfl | rfl | rfl
    · rw [weno5JSBeta_zero, weno5Stencil_zero, weno5Stencil_one, weno5Stencil_two]
      simp only [f, zero_sub]; ring
    · rw [weno5JSBeta_one, weno5Stencil_one, weno5Stencil_two, weno5Stencil_three]
      simp only [f, zero_sub, zero_add]; ring
    · rw [weno5JSBeta_two, weno5Stencil_two, weno5Stencil_three, weno5Stencil_four]
      simp only [f, zero_add]; ring
  have hwt : ∀ h : ℝ, h ≠ 0 → ∀ k : Fin 3,
      wenoJSWeight 0 2 (weno5Stencil f 0 h) k = weno5LinearWeight k := fun h _ k ↦ by
    set c : ℝ := h ^ 2 + (13 / 12 : ℝ) * h ^ 4
    rw [wenoJSWeight_def, weno5PowerWeight_def]; simp only [weno5PowerAlpha_def, hbeta h, zero_add,
      ← Finset.sum_div, sum_weno5LinearWeight_eq_one]
    change (weno5LinearWeight k / c ^ 2) / (1 / c ^ 2) = weno5LinearWeight k
    field_simp [(by positivity : 0 < c).ne']
  obtain ⟨hf', hf''⟩ := quad_example_derivs
  have hdiv : ∀ᶠ h in 𝓝[≠] (0 : ℝ), (wenoJSWeight 0 2 (weno5Stencil f 0 h) 0 -
      (1 / 10 + (3 / 25) * (iteratedDeriv 2 f 0 / deriv f 0) * h ^ 2)) / h ^ 2 = -(3 / 25) :=
    Eventually.mono self_mem_nhdsWithin fun h (hne : h ≠ 0) ↦ by
      dsimp only [f] at *; rw [hwt h hne 0, weno5LinearWeight_zero, hf', hf'', div_one, mul_one]
      field_simp [hne]; ring
  exact ⟨hbeta, hwt, not_isBigO_of_tendsto_div (by norm_num : 2 < 3) (by norm_num)
    (Tendsto.congr' (hdiv.mono fun _ hh ↦ hh.symm) tendsto_const_nhds)⟩

/-- Fifth-order accuracy of the WENO-JS5 flux difference (`ε = 0`, `p = 2`) in smooth monotone
regions (`ContDiffAt ℝ 6 f x` and `deriv f x ≠ 0`), via `weno5_sufficient_cond_sq_diff`. -/
theorem wenoJS_smooth_fifth_order {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 6 f x) (hf' : deriv f x ≠ 0) :
    (fun h : ℝ ↦
        (weno5Recon (wenoJSWeight 0 2 (weno5Stencil f x h)) (weno5Stencil f x h) -
          weno5Recon (wenoJSWeight 0 2 (weno5Stencil f (x - h) h))
            (weno5Stencil f (x - h) h)) / h - deriv f x)
      =O[𝓝[≠] (0 : ℝ)] (fun h : ℝ ↦ h ^ 5) := by
  have hf4 : ContDiffAt ℝ 4 f x := hf.of_le (by norm_cast)
  have hPosS := wenoJSWeight_taylor_shifted hf4 hf' 0
  have hNegS := wenoJSWeight_taylor_shifted hf4 hf' (-1)
  let ωPos : ℝ → Fin 3 → ℝ := fun h ↦ wenoJSWeight 0 2 (weno5Stencil f x h)
  let ωNeg : ℝ → Fin 3 → ℝ := fun h ↦ wenoJSWeight 0 2 (weno5Stencil f (x - h) h)
  have hsumPos : ∀ᶠ h in 𝓝[≠] (0 : ℝ), ∑ k : Fin 3, ωPos h k = 1 :=
    hPosS.1.mono fun _ hh ↦ by simpa only [ωPos, zero_mul, add_zero] using hh
  have hsumNeg : ∀ᶠ h in 𝓝[≠] (0 : ℝ), ∑ k : Fin 3, ωNeg h k = 1 :=
    hNegS.1.mono fun h hh ↦ by simpa only [ωNeg, show x + (-1 : ℝ) * h = x - h by ring] using hh
  obtain ⟨hPos, hNeg, hDiff⟩ := weight_bounds_of_shifted_taylor (ωPos := ωPos) (ωNeg := ωNeg)
    (r := 2) (fun k ↦ jsWeightCoeff k * (iteratedDeriv 3 f x / deriv f x))
    (fun k ↦ (hPosS.2 k).congr_left fun _ ↦ by simp only [ωPos, zero_mul, add_zero])
    (fun k ↦ (hNegS.2 k).congr_left fun h ↦ by
      simp only [ωNeg, show x + (-1 : ℝ) * h = x - h by ring])
  exact weno5_sufficient_cond_sq_diff hf hsumPos hsumNeg hPos hNeg hDiff

end WenoJS

end Papers.arxiv_1909_13023

end
