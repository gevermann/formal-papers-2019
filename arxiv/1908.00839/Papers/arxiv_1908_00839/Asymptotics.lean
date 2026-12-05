module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnaldo Mandel, "Large finite products of
   small fractions", arXiv:1908.00839v2, https://arxiv.org/abs/1908.00839. Original paper
   copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_1908_00839.Basic
public import Papers.arxiv_1908_00839.GammaProducts

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Asymptotic Convergence of Finite Products and Monotonicity Analysis

This module establishes the asymptotic convergence of the normalized finite products `E_n` and
`D_n` for C-functions and S-functions in Arnaldo Mandel's "Large finite products of small
fractions" (`arXiv:1908.00839v2`, `products.tex`), formalized in standard Lean axioms.

Rather than relying on termwise monotonicity (Lemma 7, which does not hold in general), we
evaluate `lim_{n → ∞} prodD a b c d ε H n` directly via logarithmic telescoping and mean value
bounds, showing that the limit exists, is positive, and equals `(H ε / H 0) ^ ((a - b) / c)`
without requiring parameter compatibility.

## Main declarations

* `Papers.arxiv_1908_00839.prodD_tendsto_of_deriv_zero` and
  `Papers.arxiv_1908_00839.prodD_cFunction_tendsto`: exact convergence
  `prodD a b c d ε H n → (H ε / H 0) ^ ((a - b) / c)` as `n → ∞`.
* `Papers.arxiv_1908_00839.limexists_cFunction`: existence and positivity of the limit of
  `prodD` for C-functions.
* `Papers.arxiv_1908_00839.prodE_sFunction_tendsto` and
  `Papers.arxiv_1908_00839.prodD_sFunction_isEquivalent`: asymptotic formula
  `D_n(a, b, c, d, ε; h) ~ C * n ^ ((a - b) / c)` with explicit positive constant `C`.
* `Papers.arxiv_1908_00839.prodD_cFunction_eventually_pos_bound` and
  `Papers.arxiv_1908_00839.prodD_sFunction_omega`: positive eventual lower bounds.
* `Papers.arxiv_1908_00839.prop4_const_le_gamma_bound`: Gamma upper bound on the leading
  constant when `b < a` (Proposition 8).
* `Papers.arxiv_1908_00839.lemma5_counterexample_boundary`,
  `Papers.arxiv_1908_00839.lemma5_counterexample_strict`,
  `Papers.arxiv_1908_00839.prodE_not_eventually_antitone`, and
  `Papers.arxiv_1908_00839.lemma5_decrease_repaired`: counterexamples and repaired form of
  termwise monotonicity (Lemma 7).

## Source correspondence

* Theorem 5 (`products.tex` lines 338--343):
  `prodD_cFunction_tendsto`, `prodD_cFunction_tendsto_d_one`, `limexists_cFunction`.
* Lemma 6 (`products.tex` lines 353--357):
  `prodD_cFunction_eventually_pos_bound`, `prodD_sFunction_omega`.
* Theorem 2 (`products.tex` lines 259--268):
  `prodD_sFunction_isEquivalent`, `prodD_sFunction_isEquivalent_d_one`, `asymp_sFunction`.
* Proposition 8 (`products.tex` lines 460--463): `prop4_const_le_gamma_bound`.
* Lemma 7 (`products.tex` lines 401--441):
  `lemma5_counterexample_boundary`, `lemma5_counterexample_strict`, `lemma5_decrease_repaired`.

## Formalization notes

* Lemma 7 (`products.tex` lines 401--441) does not hold as stated under all hypotheses (including
  strict compatibility `ε < c * d`), because line 435 inverts the monotonicity inequality in the
  denominator (`δ(b) > δ(a)` makes `H(Y + δ(b)) < H(Y + δ(a))` so `H(Y) / H(Y + δ(a))` is
  smaller than `H(Y) / H(Y + δ(b))`, not larger). Explicit counterexamples are given by
  `H(x) = 1 - x ^ 2 / 10` at `ε = 2 = c * d` and at `ε = 3 / 2 < c * d`.
* In the proof of Theorem 2 (`products.tex` line 448), the claim that `E_n` is eventually
  decreasing does not hold even for `h(x) = x * (1 - x ^ 2 / 10)` on `[0, 3 / 2]`, where
  `E_{4k} < E_{4k + 1}` for every `k ≥ 1` (`prodE_not_eventually_antitone`).
* Theorem 5 and Theorem 2 hold without the compatibility restriction `IsCompatible c d ε`.
-/

public section

open Filter Asymptotics
open scoped Topology

namespace Papers.arxiv_1908_00839

/-! ### Concavity and logarithmic derivative monotonicity helpers -/

private lemma deriv_nonpos_and_antitoneOn_of_tendsto {ε : ℝ} {H : ℝ → ℝ}
    (hH'_diff : DifferentiableOn ℝ (deriv H) (Set.Ioo 0 ε))
    (hH'' : ∀ x ∈ Set.Ioo 0 ε, deriv (deriv H) x ≤ 0)
    (hH'_tendsto : Tendsto (deriv H) (𝓝[>] 0) (𝓝 0)) :
    AntitoneOn (deriv H) (Set.Ioo 0 ε) ∧ ∀ x ∈ Set.Ioo 0 ε, deriv H x ≤ 0 := by
  have hanti : AntitoneOn (deriv H) (Set.Ioo 0 ε) :=
    antitoneOn_of_deriv_nonpos (convex_Ioo 0 ε) hH'_diff.continuousOn
      (by simpa [interior_Ioo] using hH'_diff) (by simpa [interior_Ioo] using hH'')
  refine ⟨hanti, fun x hx ↦ ?_⟩
  have hle : ∀ᶠ t in 𝓝[>] (0 : ℝ), deriv H x ≤ deriv H t := by
    filter_upwards [Ioo_mem_nhdsGT hx.1] with t ht
    exact hanti ⟨ht.1, ht.2.trans hx.2⟩ hx ht.2.le
  exact ge_of_tendsto hH'_tendsto hle

private lemma antitoneOn_Icc_of_deriv_nonpos {ε : ℝ}
    {H : ℝ → ℝ} (hH_cont : ContinuousOn H (Set.Icc 0 ε))
    (hH_diff : DifferentiableOn ℝ H (Set.Ioo 0 ε))
    (hH'_nonpos : ∀ x ∈ Set.Ioo 0 ε, deriv H x ≤ 0) :
    AntitoneOn H (Set.Icc 0 ε) :=
  antitoneOn_of_deriv_nonpos (convex_Icc 0 ε) hH_cont
    (by simpa [interior_Icc] using hH_diff) (by simpa [interior_Icc] using hH'_nonpos)

private lemma log_deriv_antitoneOn {ε : ℝ} {H : ℝ → ℝ}
    (hH_pos : ∀ x ∈ Set.Icc 0 ε, 0 < H x)
    (hH_anti : AntitoneOn H (Set.Icc 0 ε))
    (hH_diff : DifferentiableOn ℝ H (Set.Ioo 0 ε))
    (hH'_anti : AntitoneOn (deriv H) (Set.Ioo 0 ε))
    (hH'_nonpos : ∀ x ∈ Set.Ioo 0 ε, deriv H x ≤ 0) :
    AntitoneOn (deriv (fun x ↦ Real.log (H x))) (Set.Ioo 0 ε) ∧
      ∀ x ∈ Set.Ioo 0 ε, deriv (fun x ↦ Real.log (H x)) x ≤ 0 := by
  have hderiv_eq : ∀ x ∈ Set.Ioo 0 ε,
      deriv (fun t ↦ Real.log (H t)) x = deriv H x / H x := fun x hx ↦ by
    have hd : HasDerivAt (fun t ↦ Real.log (H t)) (deriv H x / H x) x :=
      ((hH_diff.differentiableAt (Ioo_mem_nhds hx.1 hx.2)).hasDerivAt).log
        (hH_pos x (Set.Ioo_subset_Icc_self hx)).ne'
    exact hd.deriv
  refine ⟨fun x hx y hy hxy ↦ ?_, fun x hx ↦ ?_⟩
  · rw [hderiv_eq x hx, hderiv_eq y hy]
    have hHx : 0 < H x := hH_pos x (Set.Ioo_subset_Icc_self hx)
    have hHy : 0 < H y := hH_pos y (Set.Ioo_subset_Icc_self hy)
    have hHyx : H y ≤ H x :=
      hH_anti (Set.Ioo_subset_Icc_self hx) (Set.Ioo_subset_Icc_self hy) hxy
    have hinv : (H x)⁻¹ ≤ (H y)⁻¹ := by
      simpa [one_div] using one_div_le_one_div_of_le hHy hHyx
    have hdxy : -deriv H x ≤ -deriv H y := neg_le_neg (hH'_anti hx hy hxy)
    have hneg_le : -(deriv H x / H x) ≤ -(deriv H y / H y) := by
      rw [neg_div', neg_div', div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul hdxy hinv (inv_pos.mpr hHx).le (neg_nonneg.mpr (hH'_nonpos y hy))
    linarith
  · rw [hderiv_eq x hx]
    exact div_nonpos_of_nonpos_of_nonneg (hH'_nonpos x hx)
      (hH_pos x (Set.Ioo_subset_Icc_self hx)).le

private lemma tendsto_log_comp_within {ε : ℝ} {H : ℝ → ℝ}
    (hH_pos : ∀ x ∈ Set.Icc 0 ε, 0 < H x) (hH_cont : ContinuousOn H (Set.Icc 0 ε))
    {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Icc 0 ε) {u : ℕ → ℝ} (hu_lim : Tendsto u atTop (𝓝 x₀))
    (hu_mem : ∀ᶠ n in atTop, u n ∈ Set.Icc 0 ε) :
    Tendsto (fun n ↦ Real.log (H (u n))) atTop (𝓝 (Real.log (H x₀))) := by
  have hlog_cont : ContinuousOn (fun t ↦ Real.log (H t)) (Set.Icc 0 ε) :=
    hH_cont.log fun t ht ↦ (hH_pos t ht).ne'
  exact (hlog_cont x₀ hx₀).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    u hu_lim hu_mem)

private lemma contDiffOn_two_regularity {ε : ℝ} {H : ℝ → ℝ}
    (hH : ContDiffOn ℝ 2 H (Set.Icc 0 ε)) :
    ContinuousOn H (Set.Icc 0 ε) ∧ DifferentiableOn ℝ H (Set.Ioo 0 ε) ∧
      DifferentiableOn ℝ (deriv H) (Set.Ioo 0 ε) := by
  have hIoo : ContDiffOn ℝ 2 H (Set.Ioo 0 ε) := hH.mono Set.Ioo_subset_Icc_self
  have h1 : ContDiffOn ℝ 1 (deriv H) (Set.Ioo 0 ε) :=
    hIoo.deriv_of_isOpen isOpen_Ioo (by norm_num)
  exact ⟨hH.continuousOn, hIoo.differentiableOn (by norm_num), h1.differentiableOn (by norm_num)⟩

private lemma sum_Ico_one_sub (g : ℕ → ℝ) {N : ℕ} (hN : 1 ≤ N) :
    ∑ j ∈ Finset.Ico 1 N, (g j - g (j - 1)) = g (N - 1) - g 0 := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Ico_succ_top hk, ih]
    simp only [Nat.add_sub_cancel]
    ring

private lemma tendsto_u_trunc_limits {c d ε : ℝ} (hc : 0 < c) (hd : 0 < d) (hε : 0 < ε) (p : ℕ) :
    let u : ℕ → ℕ → ℝ := fun n k ↦ (k : ℝ) * c * (d / (n : ℝ))
    let N : ℕ → ℕ := fun n ↦ Int.toNat ⌊(n : ℝ) * ε / (c * d) - (p : ℝ)⌋
    (Tendsto (fun n ↦ u n (N n + p)) atTop (𝓝 ε) ∧
      ∀ᶠ n in atTop, u n (N n + p) ∈ Set.Icc 0 ε) ∧
    (Tendsto (fun n ↦ u n (N n - 1)) atTop (𝓝 ε) ∧
      ∀ᶠ n in atTop, u n (N n - 1) ∈ Set.Icc 0 ε) := by
  intro u N
  have hcd_pos : 0 < c * d := mul_pos hc hd
  have hslope : 0 < ε / (c * d) := div_pos hε hcd_pos
  have hthresh : ∀ᶠ n : ℕ in atTop, (p : ℝ) + 1 ≤ (n : ℝ) * ε / (c * d) := by
    filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const hslope).eventually_ge_atTop
      ((p : ℝ) + 1)] with n hn
    simpa [mul_div_assoc] using hn
  have h_inv_nat : Tendsto (fun n : ℕ ↦ d / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h_N_props : ∀ᶠ n : ℕ in atTop,
      (0 : ℝ) < (n : ℝ) ∧ 1 ≤ N n ∧
      ε - ((p + 2 : ℕ) : ℝ) * c * (d / (n : ℝ)) ≤ u n (N n - 1) ∧
      u n (N n - 1) ≤ u n (N n + p) ∧ u n (N n + p) ≤ ε ∧
      ε - ((p + 1 : ℕ) : ℝ) * c * (d / (n : ℝ)) ≤ u n (N n + p) := by
    filter_upwards [hthresh] with n hn_th
    have hn_pos : (0 : ℝ) < (n : ℝ) := pos_of_mul_pos_left
      ((by positivity : (0 : ℝ) < (p : ℝ) + 1).trans_le (by simpa [mul_div_assoc] using hn_th))
      hslope.le
    have hw_pos : 0 < d / (n : ℝ) := div_pos hd hn_pos
    have hfl_ge : (1 : ℤ) ≤ ⌊(n : ℝ) * ε / (c * d) - (p : ℝ)⌋ :=
      Int.le_floor.mpr (by push_cast; linarith)
    have hN1 : 1 ≤ N n := by simp only [N]; omega
    have hN_cast : (N n : ℝ) = (⌊(n : ℝ) * ε / (c * d) - (p : ℝ)⌋ : ℝ) := by
      simp only [N]; exact_mod_cast Int.toNat_of_nonneg (by omega)
    have hlt_fl : (n : ℝ) * ε / (c * d) - (p : ℝ) - 1 < (N n : ℝ) := by
      rw [hN_cast]; exact Int.sub_one_lt_floor _
    have hle_fl : (N n : ℝ) ≤ (n : ℝ) * ε / (c * d) - (p : ℝ) := by
      rw [hN_cast]; exact Int.floor_le _
    have h_Np_le : u n (N n + p) ≤ ε := by
      have h1 : ((N n + p : ℕ) : ℝ) ≤ (n : ℝ) * ε / (c * d) := by push_cast; linarith
      have hmul := mul_le_mul_of_nonneg_right h1 (mul_pos hc hw_pos).le
      have hR : (n : ℝ) * ε / (c * d) * (c * (d / (n : ℝ))) = ε := by
        field_simp [hc.ne', hd.ne', hn_pos.ne']
      simpa [u, mul_assoc] using hmul.trans_eq hR
    have h_Nm1_le : u n (N n - 1) ≤ u n (N n + p) := by
      dsimp [u]
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hc.le) hw_pos.le
      exact_mod_cast (by omega : N n - 1 ≤ N n + p)
    have h_lb1 : ε - ((p + 2 : ℕ) : ℝ) * c * (d / (n : ℝ)) ≤ u n (N n - 1) := by
      have h1 : (n : ℝ) * ε / (c * d) - ((p + 2 : ℕ) : ℝ) < ((N n - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub hN1, Nat.cast_one]; push_cast; linarith
      have hmul := mul_lt_mul_of_pos_right h1 (mul_pos hc hw_pos)
      have hL : ((n : ℝ) * ε / (c * d) - ((p + 2 : ℕ) : ℝ)) * (c * (d / (n : ℝ))) =
          ε - ((p + 2 : ℕ) : ℝ) * c * (d / (n : ℝ)) := by
        field_simp [hc.ne', hd.ne', hn_pos.ne']
      dsimp [u]; linarith
    have h_lb2 : ε - ((p + 1 : ℕ) : ℝ) * c * (d / (n : ℝ)) ≤ u n (N n + p) := by
      have h1 : (n : ℝ) * ε / (c * d) - 1 < ((N n + p : ℕ) : ℝ) := by push_cast; linarith
      have hmul := mul_lt_mul_of_pos_right h1 (mul_pos hc hw_pos)
      have hL : ((n : ℝ) * ε / (c * d) - 1) * (c * (d / (n : ℝ))) = ε - c * (d / (n : ℝ)) := by
        field_simp [hc.ne', hd.ne', hn_pos.ne']
      have hle_p : ε - ((p + 1 : ℕ) : ℝ) * c * (d / (n : ℝ)) ≤ ε - c * (d / (n : ℝ)) := by
        have h1p : (1 : ℝ) ≤ ((p + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 p
        nlinarith [mul_pos hc hw_pos]
      dsimp [u]; linarith
    exact ⟨hn_pos, hN1, h_lb1, h_Nm1_le, h_Np_le, h_lb2⟩
  have h_lb_tendsto : ∀ m : ℕ,
      Tendsto (fun n : ℕ ↦ ε - (m : ℝ) * c * (d / (n : ℝ))) atTop (𝓝 ε) := fun m ↦ by
    simpa using (tendsto_const_nhds (x := ε)).sub
      ((tendsto_const_nhds (x := (m : ℝ) * c)).mul h_inv_nat)
  refine ⟨⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' (h_lb_tendsto (p + 1)) tendsto_const_nhds
      (h_N_props.mono fun _ h ↦ h.2.2.2.2.2) (h_N_props.mono fun _ h ↦ h.2.2.2.2.1), ?_⟩,
    ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' (h_lb_tendsto (p + 2)) tendsto_const_nhds
      (h_N_props.mono fun _ h ↦ h.2.2.1) (h_N_props.mono fun _ h ↦ h.2.2.2.1.trans h.2.2.2.2.1),
      ?_⟩⟩
  · filter_upwards [h_N_props] with n hn
    exact ⟨by dsimp [u]; positivity, hn.2.2.2.2.1⟩
  · filter_upwards [h_N_props] with n hn
    exact ⟨by dsimp [u]; positivity, hn.2.2.2.1.trans hn.2.2.2.2.1⟩

/-! ### Master limit theorem via logarithmic telescoping -/

private lemma log_mid_term_bounds {a b c ε : ℝ}
    (hb : 0 < b) (hba : b < a) (hc : 0 < c) {φ : ℝ → ℝ}
    (hφ_cont : ContinuousOn φ (Set.Icc 0 ε)) (hφ_diff : DifferentiableOn ℝ φ (Set.Ioo 0 ε))
    (hφ'_anti : AntitoneOn (deriv φ) (Set.Ioo 0 ε))
    {p : ℕ} (hap : a ≤ (p : ℝ) * c) {w : ℝ} (hw_pos : 0 < w)
    {N j : ℕ} (hj1 : 1 ≤ j) (hjN : j < N)
    (hu_Np : ((N + p : ℕ) : ℝ) * c * w ≤ ε) :
    let u : ℕ → ℝ := fun k ↦ (k : ℝ) * c * w
    ((a - b) / c) * (φ (u (j + p + 1)) - φ (u (j + p))) ≤
      φ ((c * (j : ℝ) + a) * w) - φ ((c * (j : ℝ) + b) * w) ∧
    φ ((c * (j : ℝ) + a) * w) - φ ((c * (j : ℝ) + b) * w) ≤
      ((a - b) / c) * (φ (u j) - φ (u (j - 1))) := by
  intro u
  have hu_mem_Icc : ∀ k ≤ N + p, u k ∈ Set.Icc 0 ε := fun k hk ↦ by
    refine ⟨by dsimp [u]; positivity, le_trans ?_ hu_Np⟩
    dsimp [u]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hc.le)
      hw_pos.le
  have hu_mem_Ioo : ∀ k, 1 ≤ k → k < N + p → u k ∈ Set.Ioo 0 ε := fun k hk1 hk2 ↦ by
    refine ⟨?_, lt_of_lt_of_le ?_ hu_Np⟩
    · dsimp [u]; exact mul_pos (mul_pos (Nat.cast_pos.mpr hk1) hc) hw_pos
    · dsimp [u]
      exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hk2) hc) hw_pos
  set x₁ : ℝ := u j + b * w
  set x₂ : ℝ := u j + a * w
  have hx_arg1 : (c * (j : ℝ) + b) * w = x₁ := by dsimp [x₁, u]; ring
  have hx_arg2 : (c * (j : ℝ) + a) * w = x₂ := by dsimp [x₂, u]; ring
  rw [hx_arg1, hx_arg2]
  have hp1 : 1 ≤ j + p := Nat.le_add_right_of_le hj1
  have hj_lt : j < N + p := lt_of_lt_of_le hjN (Nat.le_add_right N p)
  have hjp_lt : j + p < N + p := Nat.add_lt_add_right hjN p
  have hj_Ioo : u j ∈ Set.Ioo 0 ε := hu_mem_Ioo j hj1 hj_lt
  have hjp_Ioo : u (j + p) ∈ Set.Ioo 0 ε := hu_mem_Ioo (j + p) hp1 hjp_lt
  have hjx1 : u j < x₁ := lt_add_of_pos_right _ (mul_pos hb hw_pos)
  have hx12 : x₁ < x₂ := by dsimp [x₁, x₂]; gcongr
  have hx2jp : x₂ ≤ u (j + p) := by dsimp [x₂, u]; push_cast; nlinarith [hw_pos]
  have hx_Icc : Set.Icc x₁ x₂ ⊆ Set.Icc 0 ε :=
    Set.Icc_subset_Icc (hj_Ioo.1.le.trans hjx1.le) (hx2jp.trans hjp_Ioo.2.le)
  have hx_Ioo : Set.Ioo x₁ x₂ ⊆ Set.Ioo 0 ε :=
    Set.Ioo_subset_Ioo (hj_Ioo.1.le.trans hjx1.le) (hx2jp.trans hjp_Ioo.2.le)
  have h_mvt_lo : deriv φ (u (j + p)) * (x₂ - x₁) ≤ φ x₂ - φ x₁ := by
    refine (convex_Icc x₁ x₂).mul_sub_le_image_sub_of_le_deriv
      (hφ_cont.mono hx_Icc) (by rw [interior_Icc]; exact hφ_diff.mono hx_Ioo)
      (fun ξ hξ ↦ ?_) x₁ (Set.left_mem_Icc.2 hx12.le) x₂ (Set.right_mem_Icc.2 hx12.le) hx12.le
    rw [interior_Icc] at hξ
    exact hφ'_anti (hx_Ioo hξ) hjp_Ioo (hξ.2.le.trans hx2jp)
  have h_mvt_hi : φ x₂ - φ x₁ ≤ deriv φ (u j) * (x₂ - x₁) := by
    refine (convex_Icc x₁ x₂).image_sub_le_mul_sub_of_deriv_le
      (hφ_cont.mono hx_Icc) (by rw [interior_Icc]; exact hφ_diff.mono hx_Ioo)
      (fun ξ hξ ↦ ?_) x₁ (Set.left_mem_Icc.2 hx12.le) x₂ (Set.right_mem_Icc.2 hx12.le) hx12.le
    rw [interior_Icc] at hξ
    exact hφ'_anti hj_Ioo (hx_Ioo hξ) (hjx1.le.trans hξ.1.le)
  have h_step_hi : φ (u (j + p + 1)) - φ (u (j + p)) ≤
      deriv φ (u (j + p)) * (u (j + p + 1) - u (j + p)) := by
    have hlt : u (j + p) < u (j + p + 1) := by
      dsimp [u]; push_cast
      exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right (by linarith) hc) hw_pos
    have hsub_Icc : Set.Icc (u (j + p)) (u (j + p + 1)) ⊆ Set.Icc 0 ε :=
      Set.Icc_subset_Icc (hu_mem_Icc (j + p) (by omega)).1 (hu_mem_Icc (j + p + 1) (by omega)).2
    have hsub_Ioo : Set.Ioo (u (j + p)) (u (j + p + 1)) ⊆ Set.Ioo 0 ε :=
      Set.Ioo_subset_Ioo (hu_mem_Icc (j + p) (by omega)).1 (hu_mem_Icc (j + p + 1) (by omega)).2
    refine (convex_Icc _ _).image_sub_le_mul_sub_of_deriv_le
      (hφ_cont.mono hsub_Icc) (by rw [interior_Icc]; exact hφ_diff.mono hsub_Ioo)
      (fun ξ hξ ↦ ?_) _ (Set.left_mem_Icc.2 hlt.le) _ (Set.right_mem_Icc.2 hlt.le) hlt.le
    rw [interior_Icc] at hξ
    exact hφ'_anti hjp_Ioo (hsub_Ioo hξ) hξ.1.le
  have h_step_lo : deriv φ (u j) * (u j - u (j - 1)) ≤ φ (u j) - φ (u (j - 1)) := by
    have hlt : u (j - 1) < u j := by
      dsimp [u]
      have h1j : ((j - 1 : ℕ) : ℝ) < (j : ℝ) := Nat.cast_lt.mpr (by omega)
      exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right h1j hc) hw_pos
    have hsub_Icc : Set.Icc (u (j - 1)) (u j) ⊆ Set.Icc 0 ε :=
      Set.Icc_subset_Icc (hu_mem_Icc (j - 1) (by omega)).1 (hu_mem_Icc j (by omega)).2
    have hsub_Ioo : Set.Ioo (u (j - 1)) (u j) ⊆ Set.Ioo 0 ε :=
      Set.Ioo_subset_Ioo (hu_mem_Icc (j - 1) (by omega)).1 (hu_mem_Icc j (by omega)).2
    refine (convex_Icc _ _).mul_sub_le_image_sub_of_le_deriv
      (hφ_cont.mono hsub_Icc) (by rw [interior_Icc]; exact hφ_diff.mono hsub_Ioo)
      (fun ξ hξ ↦ ?_) _ (Set.left_mem_Icc.2 hlt.le) _ (Set.right_mem_Icc.2 hlt.le) hlt.le
    rw [interior_Icc] at hξ
    exact hφ'_anti (hsub_Ioo hξ) hj_Ioo hξ.2.le
  have hdx : x₂ - x₁ = (a - b) * w := by dsimp [x₁, x₂]; ring
  have hdu1 : u (j + p + 1) - u (j + p) = c * w := by dsimp [u]; push_cast; ring
  have hdu0 : u j - u (j - 1) = c * w := by dsimp [u]; rw [Nat.cast_sub hj1, Nat.cast_one]; ring
  have hscale : 0 < (a - b) / c := div_pos (sub_pos.mpr hba) hc
  have hm1 := mul_le_mul_of_nonneg_left h_step_hi hscale.le
  have hm2 := mul_le_mul_of_nonneg_left h_step_lo hscale.le
  rw [hdu1] at hm1
  rw [hdu0] at hm2
  rw [hdx] at h_mvt_lo h_mvt_hi
  have h_eq1 : (a - b) / c * (deriv φ (u (j + p)) * (c * w)) =
      deriv φ (u (j + p)) * ((a - b) * w) := by
    field_simp [hc.ne']
  have h_eq2 : (a - b) / c * (deriv φ (u j) * (c * w)) = deriv φ (u j) * ((a - b) * w) := by
    field_simp [hc.ne']
  exact ⟨hm1.trans (h_eq1.symm ▸ h_mvt_lo), h_mvt_hi.trans (h_eq2 ▸ hm2)⟩

private lemma log_tail_sum_bounds {a b c d ε : ℝ}
    (hb : 0 < b) (hba : b < a) (hc : 0 < c) (hd : 0 < d) (hε : 0 < ε)
    {φ : ℝ → ℝ} (hφ_anti : AntitoneOn φ (Set.Icc 0 ε))
    {p n : ℕ} (hapc : a / c ≤ (p : ℝ)) (hn_pos : (0 : ℝ) < (n : ℝ))
    (hn_th : (p : ℝ) + 1 ≤ (n : ℝ) * ε / (c * d)) :
    let N := Int.toNat ⌊(n : ℝ) * ε / (c * d) - (p : ℝ)⌋
    ((p + 2 : ℕ) : ℝ) * (φ ε - φ (ε - ((p + 1 : ℕ) : ℝ) * c * (d / (n : ℝ)))) ≤
      ∑ j ∈ Finset.Ico N (termCount a b c d ε n),
        (φ ((c * (j : ℝ) + a) * d / (n : ℝ)) - φ ((c * (j : ℝ) + b) * d / (n : ℝ))) ∧
    ∑ j ∈ Finset.Ico N (termCount a b c d ε n),
      (φ ((c * (j : ℝ) + a) * d / (n : ℝ)) - φ ((c * (j : ℝ) + b) * d / (n : ℝ))) ≤ 0 := by
  intro N
  have ha : 0 < a := hb.trans hba
  have hn0 : n ≠ 0 := Nat.cast_ne_zero.mp hn_pos.ne'
  have hw_pos : 0 < d / (n : ℝ) := div_pos hd hn_pos
  have hcd_pos : 0 < c * d := mul_pos hc hd
  have hfl_ge : (1 : ℤ) ≤ ⌊(n : ℝ) * ε / (c * d) - (p : ℝ)⌋ :=
    Int.le_floor.mpr (by push_cast; linarith)
  have hN_cast : (N : ℝ) = (⌊(n : ℝ) * ε / (c * d) - (p : ℝ)⌋ : ℝ) := by
    simp only [N]
    exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ ⌊(n : ℝ) * ε / (c * d) - (p : ℝ)⌋)
  have htail_pt_mem : ε - ((p + 1 : ℕ) : ℝ) * c * (d / (n : ℝ)) ∈ Set.Icc 0 ε := by
    have hp1_cd : ((p + 1 : ℕ) : ℝ) * c * (d / (n : ℝ)) ≤ ε := by
      have hmul : ((p : ℝ) + 1) * (c * d) ≤ (n : ℝ) * ε := (le_div_iff₀ hcd_pos).mp hn_th
      rw [show ((p + 1 : ℕ) : ℝ) * c * (d / (n : ℝ)) =
        (((p : ℝ) + 1) * (c * d)) / (n : ℝ) by push_cast; ring, div_le_iff₀ hn_pos]
      exact hmul.trans_eq (mul_comm _ _)
    exact ⟨sub_nonneg.mpr hp1_cd, sub_le_self _ (by positivity)⟩
  have htail_bounds : ∀ j ∈ Finset.Ico N (termCount a b c d ε n),
      φ ε - φ (ε - ((p + 1 : ℕ) : ℝ) * c * (d / (n : ℝ))) ≤
        φ ((c * (j : ℝ) + a) * d / (n : ℝ)) - φ ((c * (j : ℝ) + b) * d / (n : ℝ)) ∧
      φ ((c * (j : ℝ) + a) * d / (n : ℝ)) - φ ((c * (j : ℝ) + b) * d / (n : ℝ)) ≤ 0 := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    have hmem := (lt_termCount_iff hc hd hn0 j).mp hj.2
    have hxb_mem : (c * (j : ℝ) + b) * d / (n : ℝ) ∈ Set.Icc 0 ε := ⟨by positivity, hmem.2⟩
    have hxa_mem : (c * (j : ℝ) + a) * d / (n : ℝ) ∈ Set.Icc 0 ε := ⟨by positivity, hmem.1⟩
    have hhi : φ ((c * (j : ℝ) + a) * d / (n : ℝ)) - φ ((c * (j : ℝ) + b) * d / (n : ℝ)) ≤ 0 :=
      sub_nonpos.mpr (hφ_anti hxb_mem hxa_mem (by gcongr))
    have h_tail_le_uN :
        ε - ((p + 1 : ℕ) : ℝ) * c * (d / (n : ℝ)) ≤ (N : ℝ) * c * (d / (n : ℝ)) := by
      have hlt_floor : (n : ℝ) * ε / (c * d) - (p : ℝ) - 1 < (N : ℝ) := by
        rw [hN_cast]; exact Int.sub_one_lt_floor _
      have hmul := mul_lt_mul_of_pos_right hlt_floor (mul_pos hc hw_pos)
      have hL : ((n : ℝ) * ε / (c * d) - (p : ℝ) - 1) * (c * (d / (n : ℝ))) =
          ε - ((p + 1 : ℕ) : ℝ) * c * (d / (n : ℝ)) := by
        push_cast; field_simp [hc.ne', hd.ne', hn_pos.ne']; ring
      linarith
    have huN_le_xb : (N : ℝ) * c * (d / (n : ℝ)) ≤ (c * (j : ℝ) + b) * d / (n : ℝ) := by
      have hNj : (N : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hj.1
      have h1 : (N : ℝ) * c * (d / (n : ℝ)) ≤ (j : ℝ) * c * (d / (n : ℝ)) := by gcongr
      have heq : (c * (j : ℝ) + b) * d / (n : ℝ) =
          (j : ℝ) * c * (d / (n : ℝ)) + b * (d / (n : ℝ)) := by ring
      linarith [mul_pos hb hw_pos]
    have h1 : φ ((c * (j : ℝ) + b) * d / (n : ℝ)) ≤
        φ (ε - ((p + 1 : ℕ) : ℝ) * c * (d / (n : ℝ))) :=
      hφ_anti htail_pt_mem hxb_mem (h_tail_le_uN.trans huN_le_xb)
    have h2 : φ ε ≤ φ ((c * (j : ℝ) + a) * d / (n : ℝ)) :=
      hφ_anti hxa_mem (Set.right_mem_Icc.2 hε.le) hmem.1
    exact ⟨by linarith, hhi⟩
  refine ⟨?_, Finset.sum_nonpos fun j hj ↦ (htail_bounds j hj).2⟩
  have hconst_sum : ∑ _j ∈ Finset.Ico N (termCount a b c d ε n),
      (φ ε - φ (ε - ((p + 1 : ℕ) : ℝ) * c * (d / (n : ℝ)))) ≤
      ∑ j ∈ Finset.Ico N (termCount a b c d ε n),
        (φ ((c * (j : ℝ) + a) * d / (n : ℝ)) - φ ((c * (j : ℝ) + b) * d / (n : ℝ))) :=
    Finset.sum_le_sum fun j hj ↦ (htail_bounds j hj).1
  rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at hconst_sum
  have hdiff_nonpos : φ ε - φ (ε - ((p + 1 : ℕ) : ℝ) * c * (d / (n : ℝ))) ≤ 0 :=
    sub_nonpos.mpr (hφ_anti htail_pt_mem (Set.right_mem_Icc.2 hε.le) htail_pt_mem.2)
  have hmax_le : max a b / c ≤ (n : ℝ) * ε / (c * d) := by
    rw [max_eq_left hba.le]; exact hapc.trans (by linarith)
  have htc_le : termCount a b c d ε n ≤ N + p + 2 := by
    have h1 := termCount_le_sub_add_one hmax_le
    have h2 : (n : ℝ) * ε / (c * d) - (p : ℝ) - 1 < (N : ℝ) := by
      rw [hN_cast]; exact Int.sub_one_lt_floor _
    have h3 : (0 : ℝ) ≤ max a b / c := by rw [max_eq_left hba.le]; exact div_nonneg ha.le hc.le
    have hlt_real : (termCount a b c d ε n : ℝ) < ((N + p + 2 : ℕ) : ℝ) := by push_cast; linarith
    exact Nat.le_of_lt (Nat.cast_lt.mp hlt_real)
  have hcard_le : ((termCount a b c d ε n - N : ℕ) : ℝ) ≤ ((p + 2 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : termCount a b c d ε n - N ≤ p + 2)
  exact (mul_le_mul_of_nonpos_right hcard_le hdiff_nonpos).trans hconst_sum

private lemma log_sum_range_bounds {a b c d ε : ℝ}
    (hb : 0 < b) (hba : b < a) (hc : 0 < c) (hd : 0 < d) (hε : 0 < ε)
    {φ : ℝ → ℝ} (hφ_cont : ContinuousOn φ (Set.Icc 0 ε))
    (hφ_diff : DifferentiableOn ℝ φ (Set.Ioo 0 ε))
    (hφ_anti : AntitoneOn φ (Set.Icc 0 ε))
    (hφ'_anti : AntitoneOn (deriv φ) (Set.Ioo 0 ε))
    {p n : ℕ} (hapc : a / c ≤ (p : ℝ)) (hap : a ≤ (p : ℝ) * c)
    (hn_th : (p : ℝ) + 1 ≤ (n : ℝ) * ε / (c * d)) :
    let u : ℕ → ℝ := fun k ↦ (k : ℝ) * c * (d / (n : ℝ))
    let N := Int.toNat ⌊(n : ℝ) * ε / (c * d) - (p : ℝ)⌋
    (φ (a * (d / (n : ℝ))) - φ (b * (d / (n : ℝ)))) +
      ((a - b) / c) * (φ (u (N + p)) - φ (u (1 + p))) +
      ((p + 2 : ℕ) : ℝ) * (φ ε - φ (ε - ((p + 1 : ℕ) : ℝ) * c * (d / (n : ℝ)))) ≤
    ∑ j ∈ Finset.range (termCount a b c d ε n),
      (φ ((c * (j : ℝ) + a) * d / (n : ℝ)) - φ ((c * (j : ℝ) + b) * d / (n : ℝ))) ∧
    ∑ j ∈ Finset.range (termCount a b c d ε n),
      (φ ((c * (j : ℝ) + a) * d / (n : ℝ)) - φ ((c * (j : ℝ) + b) * d / (n : ℝ))) ≤
    (φ (a * (d / (n : ℝ))) - φ (b * (d / (n : ℝ)))) +
      ((a - b) / c) * (φ (u (N - 1)) - φ 0) := by
  intro u N
  have hcd_pos : 0 < c * d := mul_pos hc hd
  have hslope : 0 < ε / (c * d) := div_pos hε hcd_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := pos_of_mul_pos_left
    ((by positivity : (0 : ℝ) < (p : ℝ) + 1).trans_le (by simpa [mul_div_assoc] using hn_th))
    hslope.le
  have hw_pos : 0 < d / (n : ℝ) := div_pos hd hn_pos
  have hfl_ge : (1 : ℤ) ≤ ⌊(n : ℝ) * ε / (c * d) - (p : ℝ)⌋ :=
    Int.le_floor.mpr (by push_cast; linarith)
  have hN1 : 1 ≤ N := by simp only [N]; omega
  have hN_cast : (N : ℝ) = (⌊(n : ℝ) * ε / (c * d) - (p : ℝ)⌋ : ℝ) := by
    simp only [N]
    exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ ⌊(n : ℝ) * ε / (c * d) - (p : ℝ)⌋)
  have hmax : max a b = a := max_eq_left hba.le
  have hmax_le : max a b / c ≤ (n : ℝ) * ε / (c * d) := by
    rw [hmax]; exact hapc.trans (by linarith)
  have hN_lt_tc : N < termCount a b c d ε n := by
    rw [termCount_eq_truncIdx_add_one hmax_le, Nat.lt_succ_iff]
    simp only [N, truncIdx_def, hmax]
    have hfl_le : ⌊(n : ℝ) * ε / (c * d) - (p : ℝ)⌋ ≤ ⌊(n : ℝ) * ε / (c * d) - a / c⌋ :=
      Int.floor_mono (by linarith)
    omega
  have hu_Np : ((N + p : ℕ) : ℝ) * c * (d / (n : ℝ)) ≤ ε := by
    have hle1 : (N : ℝ) ≤ (n : ℝ) * ε / (c * d) - (p : ℝ) := by
      rw [hN_cast]; exact Int.floor_le _
    have hle2 : ((N + p : ℕ) : ℝ) ≤ (n : ℝ) * ε / (c * d) := by push_cast; linarith
    have hmul := mul_le_mul_of_nonneg_right hle2 (mul_pos hc hw_pos).le
    have hRHS : (n : ℝ) * ε / (c * d) * (c * (d / (n : ℝ))) = ε := by
      field_simp [hc.ne', hd.ne', hn_pos.ne']
    simpa [mul_assoc] using hmul.trans_eq hRHS
  have hmid_bounds : ∀ j ∈ Finset.Ico 1 N,
      ((a - b) / c) * (φ (u (j + p + 1)) - φ (u (j + p))) ≤
        φ ((c * (j : ℝ) + a) * d / (n : ℝ)) - φ ((c * (j : ℝ) + b) * d / (n : ℝ)) ∧
      φ ((c * (j : ℝ) + a) * d / (n : ℝ)) - φ ((c * (j : ℝ) + b) * d / (n : ℝ)) ≤
        ((a - b) / c) * (φ (u j) - φ (u (j - 1))) := fun j hj ↦ by
    rw [Finset.mem_Ico] at hj
    simpa [u, mul_div_assoc, mul_assoc] using log_mid_term_bounds hb hba hc hφ_cont
      hφ_diff hφ'_anti hap hw_pos hj.1 hj.2 hu_Np
  have hmid_lo : ((a - b) / c) * (φ (u (N + p)) - φ (u (1 + p))) ≤
      ∑ j ∈ Finset.Ico 1 N,
        (φ ((c * (j : ℝ) + a) * d / (n : ℝ)) - φ ((c * (j : ℝ) + b) * d / (n : ℝ))) := by
    have htele : ∑ j ∈ Finset.Ico 1 N, ((a - b) / c) * (φ (u (j + p + 1)) - φ (u (j + p))) =
        ((a - b) / c) * (φ (u (N + p)) - φ (u (1 + p))) := by
      rw [← Finset.mul_sum]; congr 1
      simpa [add_assoc, add_comm, add_left_comm] using
        Finset.sum_Ico_sub (fun k ↦ φ (u (k + p))) hN1
    rw [← htele]; exact Finset.sum_le_sum fun j hj ↦ (hmid_bounds j hj).1
  have hmid_hi : ∑ j ∈ Finset.Ico 1 N,
      (φ ((c * (j : ℝ) + a) * d / (n : ℝ)) - φ ((c * (j : ℝ) + b) * d / (n : ℝ))) ≤
      ((a - b) / c) * (φ (u (N - 1)) - φ 0) := by
    have htele : ∑ j ∈ Finset.Ico 1 N, ((a - b) / c) * (φ (u j) - φ (u (j - 1))) =
        ((a - b) / c) * (φ (u (N - 1)) - φ 0) := by
      rw [← Finset.mul_sum, sum_Ico_one_sub (fun k ↦ φ (u k)) hN1]
      have hu0 : u 0 = 0 := by dsimp [u]; simp
      rw [hu0]
    rw [← htele]; exact Finset.sum_le_sum fun j hj ↦ (hmid_bounds j hj).2
  have hsplit_sum : ∑ j ∈ Finset.range (termCount a b c d ε n),
      (φ ((c * (j : ℝ) + a) * d / (n : ℝ)) - φ ((c * (j : ℝ) + b) * d / (n : ℝ))) =
      (φ (a * (d / (n : ℝ))) - φ (b * (d / (n : ℝ)))) +
        (∑ j ∈ Finset.Ico 1 N,
          (φ ((c * (j : ℝ) + a) * d / (n : ℝ)) - φ ((c * (j : ℝ) + b) * d / (n : ℝ)))) +
        (∑ j ∈ Finset.Ico N (termCount a b c d ε n),
          (φ ((c * (j : ℝ) + a) * d / (n : ℝ)) - φ ((c * (j : ℝ) + b) * d / (n : ℝ)))) := by
    rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le N) hN_lt_tc.le,
      ← Finset.sum_Ico_consecutive _ (Nat.zero_le 1) hN1, Nat.Ico_zero_eq_range,
      Finset.range_one, Finset.sum_singleton]
    simp [mul_div_assoc]
  obtain ⟨htail_lo, htail_hi⟩ := log_tail_sum_bounds hb hba hc hd hε hφ_anti hapc hn_pos hn_th
  rw [hsplit_sum]
  exact ⟨by linarith, by linarith⟩

private lemma prodD_tendsto_of_tendsto_deriv_zero_lt {a b c d ε : ℝ}
    (hb : 0 < b) (hba : b < a) (hc : 0 < c) (hd : 0 < d) (hε : 0 < ε)
    {H : ℝ → ℝ} (hH_pos : ∀ x ∈ Set.Icc 0 ε, 0 < H x)
    (hH_cont : ContinuousOn H (Set.Icc 0 ε)) (hH_diff : DifferentiableOn ℝ H (Set.Ioo 0 ε))
    (hH'_diff : DifferentiableOn ℝ (deriv H) (Set.Ioo 0 ε))
    (hH'' : ∀ x ∈ Set.Ioo 0 ε, deriv (deriv H) x ≤ 0)
    (hH'_tendsto : Tendsto (deriv H) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (prodD a b c d ε H) atTop (𝓝 ((H ε / H 0) ^ ((a - b) / c))) := by
  have ha : 0 < a := hb.trans hba
  obtain ⟨hH'_anti, hH'_nonpos⟩ :=
    deriv_nonpos_and_antitoneOn_of_tendsto hH'_diff hH'' hH'_tendsto
  have hH_anti : AntitoneOn H (Set.Icc 0 ε) :=
    antitoneOn_Icc_of_deriv_nonpos hH_cont hH_diff hH'_nonpos
  set φ : ℝ → ℝ := fun x ↦ Real.log (H x)
  have hφ_cont : ContinuousOn φ (Set.Icc 0 ε) := hH_cont.log fun x hx ↦ (hH_pos x hx).ne'
  have hφ_diff : DifferentiableOn ℝ φ (Set.Ioo 0 ε) := fun x hx ↦
    ((hH_diff x hx).differentiableAt (Ioo_mem_nhds hx.1 hx.2)).log
      (hH_pos x (Set.Ioo_subset_Icc_self hx)).ne' |>.differentiableWithinAt
  have hφ_anti : AntitoneOn φ (Set.Icc 0 ε) := fun x hx y hy hxy ↦
    Real.log_le_log (hH_pos y hy) (hH_anti hx hy hxy)
  obtain ⟨hφ'_anti, _⟩ := log_deriv_antitoneOn hH_pos hH_anti hH_diff hH'_anti hH'_nonpos
  set p : ℕ := max 1 ⌈a / c⌉₊
  have hapc : a / c ≤ (p : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
  have hap : a ≤ (p : ℝ) * c := (div_le_iff₀ hc).mp hapc
  set u : ℕ → ℕ → ℝ := fun n k ↦ (k : ℝ) * c * (d / (n : ℝ))
  set N : ℕ → ℕ := fun n ↦ Int.toNat ⌊(n : ℝ) * ε / (c * d) - (p : ℝ)⌋
  have hcd_pos : 0 < c * d := mul_pos hc hd
  have hslope : 0 < ε / (c * d) := div_pos hε hcd_pos
  have hthresh : ∀ᶠ n : ℕ in atTop, (p : ℝ) + 1 ≤ (n : ℝ) * ε / (c * d) := by
    filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const hslope).eventually_ge_atTop
      ((p : ℝ) + 1)] with n hn
    simpa [mul_div_assoc] using hn
  have h_sum_bounds : ∀ᶠ n : ℕ in atTop,
      (φ (a * (d / (n : ℝ))) - φ (b * (d / (n : ℝ)))) +
        ((a - b) / c) * (φ (u n (N n + p)) - φ (u n (1 + p))) +
        ((p + 2 : ℕ) : ℝ) * (φ ε - φ (ε - ((p + 1 : ℕ) : ℝ) * c * (d / (n : ℝ)))) ≤
      ∑ j ∈ Finset.range (termCount a b c d ε n),
        (φ ((c * (j : ℝ) + a) * d / (n : ℝ)) - φ ((c * (j : ℝ) + b) * d / (n : ℝ))) ∧
      ∑ j ∈ Finset.range (termCount a b c d ε n),
        (φ ((c * (j : ℝ) + a) * d / (n : ℝ)) - φ ((c * (j : ℝ) + b) * d / (n : ℝ))) ≤
      (φ (a * (d / (n : ℝ))) - φ (b * (d / (n : ℝ)))) +
        ((a - b) / c) * (φ (u n (N n - 1)) - φ 0) := by
    filter_upwards [hthresh] with n hn_th
    exact log_sum_range_bounds hb hba hc hd hε hφ_cont hφ_diff hφ_anti hφ'_anti hapc hap hn_th
  have h_inv_nat : Tendsto (fun n : ℕ ↦ d / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h_zero_arg : ∀ C : ℝ, 0 ≤ C →
      (Tendsto (fun n : ℕ ↦ C * (d / (n : ℝ))) atTop (𝓝 0) ∧
        ∀ᶠ n : ℕ in atTop, C * (d / (n : ℝ)) ∈ Set.Icc 0 ε) := by
    intro C hC
    have ht : Tendsto (fun n : ℕ ↦ C * (d / (n : ℝ))) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := C)).mul h_inv_nat
    refine ⟨ht, ?_⟩
    filter_upwards [ht.eventually (Iic_mem_nhds hε), eventually_ge_atTop 1] with n hle _
    exact ⟨mul_nonneg hC (div_nonneg hd.le (Nat.cast_nonneg n)), hle⟩
  have hφ_a : Tendsto (fun n : ℕ ↦ φ (a * (d / (n : ℝ)))) atTop (𝓝 (φ 0)) :=
    tendsto_log_comp_within hH_pos hH_cont (Set.left_mem_Icc.2 hε.le)
      (h_zero_arg a ha.le).1 (h_zero_arg a ha.le).2
  have hφ_b : Tendsto (fun n : ℕ ↦ φ (b * (d / (n : ℝ)))) atTop (𝓝 (φ 0)) :=
    tendsto_log_comp_within hH_pos hH_cont (Set.left_mem_Icc.2 hε.le)
      (h_zero_arg b hb.le).1 (h_zero_arg b hb.le).2
  have h_u1p : Tendsto (fun n : ℕ ↦ φ (u n (1 + p))) atTop (𝓝 (φ 0)) := by
    have heq : (fun n : ℕ ↦ φ (u n (1 + p))) =
        fun n : ℕ ↦ φ ((((1 + p : ℕ) : ℝ) * c) * (d / (n : ℝ))) := by
      ext n; dsimp [u]
    rw [heq]
    exact tendsto_log_comp_within hH_pos hH_cont (Set.left_mem_Icc.2 hε.le)
      (h_zero_arg _ (by positivity)).1 (h_zero_arg _ (by positivity)).2
  have h_tail_arg_tendsto :
      Tendsto (fun n : ℕ ↦ ε - ((p + 1 : ℕ) : ℝ) * c * (d / (n : ℝ))) atTop (𝓝 ε) := by
    simpa using (tendsto_const_nhds (x := ε)).sub
      ((tendsto_const_nhds (x := ((p + 1 : ℕ) : ℝ) * c)).mul h_inv_nat)
  have h_tail_arg_mem :
      ∀ᶠ n : ℕ in atTop, ε - ((p + 1 : ℕ) : ℝ) * c * (d / (n : ℝ)) ∈ Set.Icc 0 ε := by
    filter_upwards [hthresh] with n hn_th
    have hn_pos : (0 : ℝ) < (n : ℝ) := pos_of_mul_pos_left
      ((by positivity : (0 : ℝ) < (p : ℝ) + 1).trans_le (by simpa [mul_div_assoc] using hn_th))
      hslope.le
    have hp1_cd : ((p + 1 : ℕ) : ℝ) * c * (d / (n : ℝ)) ≤ ε := by
      have hmul : ((p : ℝ) + 1) * (c * d) ≤ (n : ℝ) * ε := (le_div_iff₀ hcd_pos).mp hn_th
      rw [show ((p + 1 : ℕ) : ℝ) * c * (d / (n : ℝ)) =
        (((p : ℝ) + 1) * (c * d)) / (n : ℝ) by push_cast; ring, div_le_iff₀ hn_pos]
      exact hmul.trans_eq (mul_comm _ _)
    exact ⟨sub_nonneg.mpr hp1_cd, sub_le_self _ (by positivity)⟩
  have h_tail_pt :
      Tendsto (fun n : ℕ ↦ φ (ε - ((p + 1 : ℕ) : ℝ) * c * (d / (n : ℝ)))) atTop (𝓝 (φ ε)) :=
    tendsto_log_comp_within hH_pos hH_cont (Set.right_mem_Icc.2 hε.le)
      h_tail_arg_tendsto h_tail_arg_mem
  obtain ⟨⟨hNp_lim, hNp_mem⟩, ⟨hNm1_lim, hNm1_mem⟩⟩ := tendsto_u_trunc_limits hc hd hε p
  have h_uNp : Tendsto (fun n : ℕ ↦ φ (u n (N n + p))) atTop (𝓝 (φ ε)) :=
    tendsto_log_comp_within hH_pos hH_cont (Set.right_mem_Icc.2 hε.le) hNp_lim hNp_mem
  have h_uNm1 : Tendsto (fun n : ℕ ↦ φ (u n (N n - 1))) atTop (𝓝 (φ ε)) :=
    tendsto_log_comp_within hH_pos hH_cont (Set.right_mem_Icc.2 hε.le) hNm1_lim hNm1_mem
  have h_lo_lim : Tendsto (fun n : ℕ ↦
      (φ (a * (d / (n : ℝ))) - φ (b * (d / (n : ℝ)))) +
        ((a - b) / c) * (φ (u n (N n + p)) - φ (u n (1 + p))) +
        ((p + 2 : ℕ) : ℝ) * (φ ε - φ (ε - ((p + 1 : ℕ) : ℝ) * c * (d / (n : ℝ)))))
      atTop (𝓝 (((a - b) / c) * (φ ε - φ 0))) := by
    simpa using ((hφ_a.sub hφ_b).add
      ((tendsto_const_nhds (x := (a - b) / c)).mul (h_uNp.sub h_u1p))).add
      ((tendsto_const_nhds (x := ((p + 2 : ℕ) : ℝ))).mul
        ((tendsto_const_nhds (x := φ ε)).sub h_tail_pt))
  have h_hi_lim : Tendsto (fun n : ℕ ↦
      (φ (a * (d / (n : ℝ))) - φ (b * (d / (n : ℝ)))) +
        ((a - b) / c) * (φ (u n (N n - 1)) - φ 0))
      atTop (𝓝 (((a - b) / c) * (φ ε - φ 0))) := by
    simpa using (hφ_a.sub hφ_b).add
      ((tendsto_const_nhds (x := (a - b) / c)).mul
        (h_uNm1.sub (tendsto_const_nhds (x := φ 0))))
  have h_sum_lim : Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.range (termCount a b c d ε n),
      (φ ((c * (j : ℝ) + a) * d / (n : ℝ)) - φ ((c * (j : ℝ) + b) * d / (n : ℝ))))
      atTop (𝓝 (((a - b) / c) * (φ ε - φ 0))) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' h_lo_lim h_hi_lim
      (h_sum_bounds.mono fun _ h ↦ h.1) (h_sum_bounds.mono fun _ h ↦ h.2)
  have h_exp_lim : Tendsto (fun n : ℕ ↦ Real.exp (∑ j ∈ Finset.range (termCount a b c d ε n),
      (φ ((c * (j : ℝ) + a) * d / (n : ℝ)) - φ ((c * (j : ℝ) + b) * d / (n : ℝ)))))
      atTop (𝓝 (Real.exp (((a - b) / c) * (φ ε - φ 0)))) :=
    Real.continuous_exp.continuousAt.tendsto.comp h_sum_lim
  have h_exp_eq : ∀ᶠ n : ℕ in atTop,
      Real.exp (∑ j ∈ Finset.range (termCount a b c d ε n),
        (φ ((c * (j : ℝ) + a) * d / (n : ℝ)) - φ ((c * (j : ℝ) + b) * d / (n : ℝ)))) =
      prodD a b c d ε H n := by
    filter_upwards [eventually_ne_atTop 0] with n hn
    rw [Real.exp_sum, prodD_def]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hmem := mem_range_termCount_le hc hd hn hj
    have hpa : 0 < H ((c * (j : ℝ) + a) * d / (n : ℝ)) :=
      hH_pos _ ⟨by positivity, hmem.1⟩
    have hpb : 0 < H ((c * (j : ℝ) + b) * d / (n : ℝ)) :=
      hH_pos _ ⟨by positivity, hmem.2⟩
    rw [Real.exp_sub, Real.exp_log hpa, Real.exp_log hpb]
  have h_rhs_eq : Real.exp (((a - b) / c) * (φ ε - φ 0)) = (H ε / H 0) ^ ((a - b) / c) := by
    have hHε : 0 < H ε := hH_pos ε (Set.right_mem_Icc.2 hε.le)
    have hH0 : 0 < H 0 := hH_pos 0 (Set.left_mem_Icc.2 hε.le)
    rw [Real.rpow_def_of_pos (div_pos hHε hH0), Real.log_div hHε.ne' hH0.ne', mul_comm]
  rw [h_rhs_eq] at h_exp_lim
  exact h_exp_lim.congr' h_exp_eq

private lemma prodD_tendsto_of_tendsto_deriv_zero {a b c d ε : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (hε : 0 < ε)
    {H : ℝ → ℝ} (hH_pos : ∀ x ∈ Set.Icc 0 ε, 0 < H x)
    (hH_cont : ContinuousOn H (Set.Icc 0 ε)) (hH_diff : DifferentiableOn ℝ H (Set.Ioo 0 ε))
    (hH'_diff : DifferentiableOn ℝ (deriv H) (Set.Ioo 0 ε))
    (hH'' : ∀ x ∈ Set.Ioo 0 ε, deriv (deriv H) x ≤ 0)
    (hH'_tendsto : Tendsto (deriv H) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (prodD a b c d ε H) atTop (𝓝 ((H ε / H 0) ^ ((a - b) / c))) := by
  rcases lt_trichotomy b a with hba | rfl | hab
  · exact prodD_tendsto_of_tendsto_deriv_zero_lt hb hba hc hd hε hH_pos hH_cont hH_diff
      hH'_diff hH'' hH'_tendsto
  · have h_ev : ∀ᶠ n : ℕ in atTop, prodD b b c d ε H n = 1 := by
      filter_upwards [eventually_ne_atTop 0] with n hn
      rw [prodD_def]
      refine Finset.prod_eq_one fun j hj ↦ ?_
      have hmem := mem_range_termCount_le hc hd hn hj
      have hpos : 0 < H ((c * (j : ℝ) + b) * d / (n : ℝ)) :=
        hH_pos _ ⟨by positivity, hmem.1⟩
      exact div_self hpos.ne'
    have h_val : (H ε / H 0) ^ ((b - b) / c) = 1 := by simp
    rw [h_val]
    exact tendsto_const_nhds.congr' (h_ev.mono fun _ h ↦ h.symm)
  · have hswap := prodD_tendsto_of_tendsto_deriv_zero_lt ha hab hc hd hε hH_pos hH_cont
      hH_diff hH'_diff hH'' hH'_tendsto
    have hHε : 0 < H ε := hH_pos ε (Set.right_mem_Icc.2 hε.le)
    have hH0 : 0 < H 0 := hH_pos 0 (Set.left_mem_Icc.2 hε.le)
    have hpow_pos : 0 < (H ε / H 0) ^ ((b - a) / c) :=
      Real.rpow_pos_of_pos (div_pos hHε hH0) _
    have hinv := hswap.inv₀ hpow_pos.ne'
    have h_eq : (fun n : ℕ ↦ (prodD b a c d ε H n)⁻¹) = prodD a b c d ε H := by
      ext n; exact (prodD_swap a b c d ε H n).symm
    have h_lim_eq : ((H ε / H 0) ^ ((b - a) / c))⁻¹ = (H ε / H 0) ^ ((a - b) / c) := by
      rw [← Real.rpow_neg (div_pos hHε hH0).le, show -((b - a) / c) = (a - b) / c by ring]
    rwa [h_eq, h_lim_eq] at hinv

/-- Master convergence theorem for `prodD`: if `H` is analytic at `0` with `deriv H 0 = 0`,
strictly positive and continuous on `[0, ε]`, twice differentiable on `(0, ε)`, and concave on
`(0, ε)`, then `prodD a b c d ε H n` converges to `(H ε / H 0) ^ ((a - b) / c)` as `n → ∞`. -/
theorem prodD_tendsto_of_deriv_zero {a b c d ε : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (hε : 0 < ε)
    {H : ℝ → ℝ} (hHa : AnalyticAt ℝ H 0) (hHd0 : deriv H 0 = 0)
    (hH_pos : ∀ x ∈ Set.Icc 0 ε, 0 < H x)
    (hH_cont : ContinuousOn H (Set.Icc 0 ε)) (hH_diff : DifferentiableOn ℝ H (Set.Ioo 0 ε))
    (hH'_diff : DifferentiableOn ℝ (deriv H) (Set.Ioo 0 ε))
    (hH'' : ∀ x ∈ Set.Ioo 0 ε, deriv (deriv H) x ≤ 0) :
    Tendsto (prodD a b c d ε H) atTop (𝓝 ((H ε / H 0) ^ ((a - b) / c))) := by
  have ht : Tendsto (deriv H) (𝓝[>] 0) (𝓝 0) := by
    have h := hHa.deriv.continuousAt.continuousWithinAt.tendsto (s := Set.Ioi 0)
    rwa [hHd0] at h
  exact prodD_tendsto_of_tendsto_deriv_zero ha hb hc hd hε hH_pos hH_cont hH_diff hH'_diff
    hH'' ht

/-- Convenience `ContDiffOn ℝ 2` version of `prodD_tendsto_of_deriv_zero`. -/
theorem prodD_tendsto_of_deriv_zero_of_contDiffOn {a b c d ε : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (hε : 0 < ε)
    {H : ℝ → ℝ} (hHa : AnalyticAt ℝ H 0) (hHd0 : deriv H 0 = 0)
    (hH_pos : ∀ x ∈ Set.Icc 0 ε, 0 < H x) (hH_c2 : ContDiffOn ℝ 2 H (Set.Icc 0 ε))
    (hH'' : ∀ x ∈ Set.Ioo 0 ε, iteratedDeriv 2 H x ≤ 0) :
    Tendsto (prodD a b c d ε H) atTop (𝓝 ((H ε / H 0) ^ ((a - b) / c))) := by
  obtain ⟨hcont, hdiff, hdiff'⟩ := contDiffOn_two_regularity hH_c2
  exact prodD_tendsto_of_deriv_zero ha hb hc hd hε hHa hHd0 hH_pos hcont hdiff hdiff'
    fun x hx ↦ by simpa [iteratedDeriv_succ, iteratedDeriv_one] using hH'' x hx

/-! ### Convergence of `prodD` for C-functions -/

/-- Exact limit of `prodD` for a C-function `H` with general scale `d > 0`:
`prodD a b c d ε H n → (H ε / H 0) ^ ((a - b) / c)` as `n → ∞`, without requiring compatibility
on `(c, d, ε)`. -/
theorem prodD_cFunction_tendsto {a b c d ε : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (hε : 0 < ε)
    {H : ℝ → ℝ} (hC : IsCFunction H)
    (hH_pos : ∀ x ∈ Set.Icc 0 ε, 0 < H x)
    (hH_cont : ContinuousOn H (Set.Icc 0 ε)) (hH_diff : DifferentiableOn ℝ H (Set.Ioo 0 ε))
    (hH'_diff : DifferentiableOn ℝ (deriv H) (Set.Ioo 0 ε))
    (hH'' : ∀ x ∈ Set.Ioo 0 ε, deriv (deriv H) x ≤ 0) :
    Tendsto (prodD a b c d ε H) atTop (𝓝 ((H ε / H 0) ^ ((a - b) / c))) :=
  prodD_tendsto_of_deriv_zero ha hb hc hd hε hC.analyticAt hC.deriv_zero hH_pos hH_cont hH_diff
    hH'_diff hH''

/-- Normalized `d = 1` specialization of `prodD_cFunction_tendsto`. -/
theorem prodD_cFunction_tendsto_d_one {a b c ε : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hε : 0 < ε)
    {H : ℝ → ℝ} (hC : IsCFunction H)
    (hH_pos : ∀ x ∈ Set.Icc 0 ε, 0 < H x)
    (hH_cont : ContinuousOn H (Set.Icc 0 ε)) (hH_diff : DifferentiableOn ℝ H (Set.Ioo 0 ε))
    (hH'_diff : DifferentiableOn ℝ (deriv H) (Set.Ioo 0 ε))
    (hH'' : ∀ x ∈ Set.Ioo 0 ε, deriv (deriv H) x ≤ 0) :
    Tendsto (prodD a b c 1 ε H) atTop (𝓝 ((H ε / H 0) ^ ((a - b) / c))) :=
  prodD_cFunction_tendsto ha hb hc one_pos hε hC hH_pos hH_cont hH_diff hH'_diff hH''

/-- Convenience `ContDiffOn ℝ 2` version of `prodD_cFunction_tendsto`. -/
theorem prodD_cFunction_tendsto_of_contDiffOn {a b c d ε : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (hε : 0 < ε)
    {H : ℝ → ℝ} (hC : IsCFunction H)
    (hH_pos : ∀ x ∈ Set.Icc 0 ε, 0 < H x) (hH_c2 : ContDiffOn ℝ 2 H (Set.Icc 0 ε))
    (hH'' : ∀ x ∈ Set.Ioo 0 ε, iteratedDeriv 2 H x ≤ 0) :
    Tendsto (prodD a b c d ε H) atTop (𝓝 ((H ε / H 0) ^ ((a - b) / c))) :=
  prodD_tendsto_of_deriv_zero_of_contDiffOn ha hb hc hd hε hC.analyticAt hC.deriv_zero hH_pos
    hH_c2 hH''

private lemma prodD_cFunction_limit_pos {a b c ε : ℝ} (hε : 0 < ε) {H : ℝ → ℝ}
    (hH_pos : ∀ x ∈ Set.Icc 0 ε, 0 < H x) :
    0 < (H ε / H 0) ^ ((a - b) / c) :=
  Real.rpow_pos_of_pos
    (div_pos (hH_pos ε (Set.right_mem_Icc.2 hε.le)) (hH_pos 0 (Set.left_mem_Icc.2 hε.le))) _

/-- Existence and positivity of `lim_{n → ∞} prodD a b c d ε H n` for any C-function `H`
that is positive and concave on `[0, ε]`. -/
theorem limexists_cFunction {a b c d ε : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (hε : 0 < ε)
    {H : ℝ → ℝ} (hC : IsCFunction H)
    (hH_pos : ∀ x ∈ Set.Icc 0 ε, 0 < H x)
    (hH_cont : ContinuousOn H (Set.Icc 0 ε)) (hH_diff : DifferentiableOn ℝ H (Set.Ioo 0 ε))
    (hH'_diff : DifferentiableOn ℝ (deriv H) (Set.Ioo 0 ε))
    (hH'' : ∀ x ∈ Set.Ioo 0 ε, deriv (deriv H) x ≤ 0) :
    ∃ L > 0, Tendsto (prodD a b c d ε H) atTop (𝓝 L) :=
  ⟨(H ε / H 0) ^ ((a - b) / c), prodD_cFunction_limit_pos hε hH_pos,
    prodD_cFunction_tendsto ha hb hc hd hε hC hH_pos hH_cont hH_diff hH'_diff hH''⟩

/-- Eventual positive lower bound on `prodD a b c d ε H n` for C-functions. -/
theorem prodD_cFunction_eventually_pos_bound {a b c d ε : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (hε : 0 < ε)
    {H : ℝ → ℝ} (hC : IsCFunction H)
    (hH_pos : ∀ x ∈ Set.Icc 0 ε, 0 < H x)
    (hH_cont : ContinuousOn H (Set.Icc 0 ε)) (hH_diff : DifferentiableOn ℝ H (Set.Ioo 0 ε))
    (hH'_diff : DifferentiableOn ℝ (deriv H) (Set.Ioo 0 ε))
    (hH'' : ∀ x ∈ Set.Ioo 0 ε, deriv (deriv H) x ≤ 0) :
    ∃ δ > 0, ∀ᶠ n : ℕ in atTop, δ ≤ prodD a b c d ε H n := by
  set L : ℝ := (H ε / H 0) ^ ((a - b) / c)
  have hL : 0 < L := prodD_cFunction_limit_pos hε hH_pos
  have ht := prodD_cFunction_tendsto ha hb hc hd hε hC hH_pos hH_cont hH_diff hH'_diff hH''
  refine ⟨L / 2, half_pos hL, ?_⟩
  filter_upwards [ht.eventually (Ici_mem_nhds (half_lt_self hL))] with n hn
  exact hn

/-! ### S-function asymptotics via `quotRatio` and `prodK` -/

/-- For any S-function `h`, the derivative of `quotRatio h` at `0` vanishes. -/
theorem deriv_quotRatio_zero_of_isSFunction {h : ℝ → ℝ} (hs : IsSFunction h) :
    deriv (quotRatio h) 0 = 0 := by
  have hqa : AnalyticAt ℝ (quotRatio h) 0 := AnalyticAt.quotRatio hs.analyticAt
  have hh_mul : h = fun x ↦ x * quotRatio h x := by
    ext x
    have hm := sub_smul_dslope h 0 x
    rw [sub_zero, hs.apply_zero, sub_zero, smul_eq_mul, ← quotRatio_def] at hm
    exact hm.symm
  have hd_eq : deriv h =ᶠ[𝓝 0] fun x ↦ quotRatio h x + x * deriv (quotRatio h) x := by
    filter_upwards [hqa.eventually_analyticAt] with x hx
    have hmul : HasDerivAt (fun y ↦ y * quotRatio h y)
        (1 * quotRatio h x + x * deriv (quotRatio h) x) x :=
      (hasDerivAt_id x).fun_mul hx.differentiableAt.hasDerivAt
    conv_lhs => rw [hh_mul]
    rw [hmul.deriv, one_mul]
  have hd_q : HasDerivAt (fun x ↦ quotRatio h x + x * deriv (quotRatio h) x)
      (deriv (quotRatio h) 0 + (1 * deriv (quotRatio h) 0 + 0 * deriv (deriv (quotRatio h)) 0)) 0 :=
    hqa.differentiableAt.hasDerivAt.fun_add
      ((hasDerivAt_id 0).fun_mul hqa.deriv.differentiableAt.hasDerivAt)
  have h2 := hd_eq.deriv_eq
  rw [hd_q.deriv, hs.deriv_deriv_zero] at h2
  linarith

/-- Exact limit of `prodE a b c d ε h` for an S-function `h` whose `quotRatio h` is positive
and concave on `[0, ε]`. -/
theorem prodE_sFunction_tendsto {a b c d ε : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (hε : 0 < ε)
    {h : ℝ → ℝ} (hs : IsSFunction h)
    (hH_pos : ∀ x ∈ Set.Icc 0 ε, 0 < quotRatio h x)
    (hH_cont : ContinuousOn (quotRatio h) (Set.Icc 0 ε))
    (hH_diff : DifferentiableOn ℝ (quotRatio h) (Set.Ioo 0 ε))
    (hH'_diff : DifferentiableOn ℝ (deriv (quotRatio h)) (Set.Ioo 0 ε))
    (hH'' : ∀ x ∈ Set.Ioo 0 ε, deriv (deriv (quotRatio h)) x ≤ 0) :
    Tendsto (prodE a b c d ε h) atTop (𝓝 ((quotRatio h ε / deriv h 0) ^ ((a - b) / c))) := by
  have ht := prodD_tendsto_of_deriv_zero ha hb hc hd hε (AnalyticAt.quotRatio hs.analyticAt)
    (deriv_quotRatio_zero_of_isSFunction hs) hH_pos hH_cont hH_diff hH'_diff hH''
  rw [quotRatio_zero h] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  exact (prodE_eq_prodD_quotRatio ha hb hc.le hd.ne' hs.apply_zero hn).symm

/-- Repackaging of `prodK_raw_isEquivalent` in terms of `prodK`. -/
theorem prodK_isEquivalent {a b c d ε : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (hε : 0 < ε) :
    (prodK a b c d ε) ~[atTop] fun n : ℕ ↦
      (Real.Gamma (b / c) / Real.Gamma (a / c)) *
        (ε / (c * d)) ^ ((a - b) / c) * (n : ℝ) ^ ((a - b) / c) := by
  refine (prodK_raw_isEquivalent ha hb hc hd hε).congr_left ?_
  filter_upwards with n
  rw [prodK_def, termCount_def]

private lemma prodK_ne_zero {a b c d ε : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (n : ℕ) :
    prodK a b c d ε n ≠ 0 := by
  rw [prodK_def, Finset.prod_ne_zero_iff]
  intro j _
  exact (div_pos (by positivity) (by positivity)).ne'

/-- Positivity of the leading asymptotic constant for `prodD a b c d ε h`. -/
theorem prodD_sFunction_const_pos {a b c d ε : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (hε : 0 < ε)
    {h : ℝ → ℝ} (hs : IsSFunction h) (hHε : 0 < quotRatio h ε) :
    0 < (quotRatio h ε / deriv h 0) ^ ((a - b) / c) *
      ((Real.Gamma (b / c) / Real.Gamma (a / c)) * (ε / (c * d)) ^ ((a - b) / c)) :=
  mul_pos
    (Real.rpow_pos_of_pos (div_pos hHε hs.deriv_zero_pos) _)
    (gamma_prod_const_pos ha hb hc hd hε)

/-- Exact asymptotic equivalence `prodD a b c d ε h n ~ C * n ^ ((a - b) / c)` for any
S-function `h` whose `quotRatio h` is positive and concave on `[0, ε]`. -/
theorem prodD_sFunction_isEquivalent {a b c d ε : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (hε : 0 < ε)
    {h : ℝ → ℝ} (hs : IsSFunction h)
    (hH_pos : ∀ x ∈ Set.Icc 0 ε, 0 < quotRatio h x)
    (hH_cont : ContinuousOn (quotRatio h) (Set.Icc 0 ε))
    (hH_diff : DifferentiableOn ℝ (quotRatio h) (Set.Ioo 0 ε))
    (hH'_diff : DifferentiableOn ℝ (deriv (quotRatio h)) (Set.Ioo 0 ε))
    (hH'' : ∀ x ∈ Set.Ioo 0 ε, deriv (deriv (quotRatio h)) x ≤ 0) :
    (prodD a b c d ε h) ~[atTop] fun n : ℕ ↦
      ((quotRatio h ε / deriv h 0) ^ ((a - b) / c) *
        ((Real.Gamma (b / c) / Real.Gamma (a / c)) * (ε / (c * d)) ^ ((a - b) / c))) *
        (n : ℝ) ^ ((a - b) / c) := by
  set L : ℝ := (quotRatio h ε / deriv h 0) ^ ((a - b) / c)
  have hL_pos : 0 < L :=
    Real.rpow_pos_of_pos (div_pos (hH_pos ε (Set.right_mem_Icc.2 hε.le)) hs.deriv_zero_pos) _
  have hE_eq : (prodE a b c d ε h) ~[atTop] Function.const ℕ L :=
    (isEquivalent_const_iff_tendsto hL_pos.ne').mpr
      (prodE_sFunction_tendsto ha hb hc hd hε hs hH_pos hH_cont hH_diff hH'_diff hH'')
  have hK_eq := prodK_isEquivalent ha hb hc hd hε
  have hmul := hE_eq.mul hK_eq
  refine (hmul.congr_left ?_).congr_right ?_
  · filter_upwards with n
    simp only [Pi.mul_apply, prodE_def]
    exact div_mul_cancel₀ _ (prodK_ne_zero ha hb hc n)
  · filter_upwards with n
    simp only [Pi.mul_apply, Function.const_apply]
    ring

/-- Normalized `d = 1` specialization of `prodD_sFunction_isEquivalent`. -/
theorem prodD_sFunction_isEquivalent_d_one {a b c ε : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hε : 0 < ε)
    {h : ℝ → ℝ} (hs : IsSFunction h)
    (hH_pos : ∀ x ∈ Set.Icc 0 ε, 0 < quotRatio h x)
    (hH_cont : ContinuousOn (quotRatio h) (Set.Icc 0 ε))
    (hH_diff : DifferentiableOn ℝ (quotRatio h) (Set.Ioo 0 ε))
    (hH'_diff : DifferentiableOn ℝ (deriv (quotRatio h)) (Set.Ioo 0 ε))
    (hH'' : ∀ x ∈ Set.Ioo 0 ε, deriv (deriv (quotRatio h)) x ≤ 0) :
    (prodD a b c 1 ε h) ~[atTop] fun n : ℕ ↦
      ((quotRatio h ε / deriv h 0) ^ ((a - b) / c) *
        ((Real.Gamma (b / c) / Real.Gamma (a / c)) * (ε / c) ^ ((a - b) / c))) *
        (n : ℝ) ^ ((a - b) / c) := by
  simpa only [mul_one] using
    prodD_sFunction_isEquivalent ha hb hc one_pos hε hs hH_pos hH_cont hH_diff hH'_diff hH''

/-- Convenience `ContDiffOn ℝ 2` version of `prodD_sFunction_isEquivalent`. -/
theorem prodD_sFunction_isEquivalent_of_contDiffOn {a b c d ε : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (hε : 0 < ε)
    {h : ℝ → ℝ} (hs : IsSFunction h)
    (hH_pos : ∀ x ∈ Set.Icc 0 ε, 0 < quotRatio h x)
    (hH_c2 : ContDiffOn ℝ 2 (quotRatio h) (Set.Icc 0 ε))
    (hH'' : ∀ x ∈ Set.Ioo 0 ε, iteratedDeriv 2 (quotRatio h) x ≤ 0) :
    (prodD a b c d ε h) ~[atTop] fun n : ℕ ↦
      ((quotRatio h ε / deriv h 0) ^ ((a - b) / c) *
        ((Real.Gamma (b / c) / Real.Gamma (a / c)) * (ε / (c * d)) ^ ((a - b) / c))) *
        (n : ℝ) ^ ((a - b) / c) := by
  obtain ⟨hcont, hdiff, hdiff'⟩ := contDiffOn_two_regularity hH_c2
  exact prodD_sFunction_isEquivalent ha hb hc hd hε hs hH_pos hcont hdiff hdiff'
    fun x hx ↦ by simpa [iteratedDeriv_succ, iteratedDeriv_one] using hH'' x hx

/-- Existential asymptotic statement for S-functions matching the main product asymptotic
theorem: there exists `C > 0` such that `prodD a b c d ε h n ~ C * n ^ ((a - b) / c)`. -/
theorem asymp_sFunction {a b c d ε : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (hε : 0 < ε)
    {h : ℝ → ℝ} (hs : IsSFunction h)
    (hH_pos : ∀ x ∈ Set.Icc 0 ε, 0 < quotRatio h x)
    (hH_cont : ContinuousOn (quotRatio h) (Set.Icc 0 ε))
    (hH_diff : DifferentiableOn ℝ (quotRatio h) (Set.Ioo 0 ε))
    (hH'_diff : DifferentiableOn ℝ (deriv (quotRatio h)) (Set.Ioo 0 ε))
    (hH'' : ∀ x ∈ Set.Ioo 0 ε, deriv (deriv (quotRatio h)) x ≤ 0) :
    ∃ C > 0, (prodD a b c d ε h) ~[atTop] fun n : ℕ ↦ C * (n : ℝ) ^ ((a - b) / c) :=
  ⟨_, prodD_sFunction_const_pos ha hb hc hd hε hs (hH_pos ε (Set.right_mem_Icc.2 hε.le)),
    prodD_sFunction_isEquivalent ha hb hc hd hε hs hH_pos hH_cont hH_diff hH'_diff hH''⟩

/-- Eventual `Ω(n ^ ((a - b) / c))` lower bound for `prodD a b c d ε h`. -/
theorem prodD_sFunction_omega {a b c d ε : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (hε : 0 < ε)
    {h : ℝ → ℝ} (hs : IsSFunction h)
    (hH_pos : ∀ x ∈ Set.Icc 0 ε, 0 < quotRatio h x)
    (hH_cont : ContinuousOn (quotRatio h) (Set.Icc 0 ε))
    (hH_diff : DifferentiableOn ℝ (quotRatio h) (Set.Ioo 0 ε))
    (hH'_diff : DifferentiableOn ℝ (deriv (quotRatio h)) (Set.Ioo 0 ε))
    (hH'' : ∀ x ∈ Set.Ioo 0 ε, deriv (deriv (quotRatio h)) x ≤ 0) :
    ∃ C > 0, ∀ᶠ n : ℕ in atTop, C * (n : ℝ) ^ ((a - b) / c) ≤ prodD a b c d ε h n := by
  obtain ⟨L, hL_pos, heq⟩ :=
    asymp_sFunction ha hb hc hd hε hs hH_pos hH_cont hH_diff hH'_diff hH''
  have h_little : (fun n : ℕ ↦ prodD a b c d ε h n - L * (n : ℝ) ^ ((a - b) / c)) =o[atTop]
      fun n : ℕ ↦ L * (n : ℝ) ^ ((a - b) / c) := heq
  have h_bound := h_little.bound (by norm_num : (0 : ℝ) < 1 / 2)
  refine ⟨L / 2, half_pos hL_pos, ?_⟩
  filter_upwards [h_bound, eventually_gt_atTop 0] with n hn hn0
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn0
  have hval_nonneg : 0 ≤ L * (n : ℝ) ^ ((a - b) / c) :=
    mul_nonneg hL_pos.le (Real.rpow_pos_of_pos hn_pos _).le
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hval_nonneg, abs_le] at hn
  linarith

/-! ### Upper bound on the asymptotic constant when `b < a` -/

/-- When `b ≤ a` and `H` is positive and antitone on `[0, ε]`, every factor of `prodD` is at
most `1`, so `prodD a b c d ε H n ≤ 1` for all `n ≠ 0`. -/
theorem prodD_le_one_of_antitone {a b c d ε : ℝ} (hba : b ≤ a) (hb : 0 ≤ b) (hc : 0 < c)
    (hd : 0 < d) {H : ℝ → ℝ} (hH_pos : ∀ x ∈ Set.Icc 0 ε, 0 < H x)
    (hH_anti : AntitoneOn H (Set.Icc 0 ε)) {n : ℕ} (hn : n ≠ 0) :
    prodD a b c d ε H n ≤ 1 := by
  rw [prodD_def]
  refine Finset.prod_le_one₀ (fun j hj ↦ ?_) fun j hj ↦ ?_
  · have hmem := mem_range_termCount_le hc hd hn hj
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have ha : 0 ≤ a := hb.trans hba
    have h1 : 0 < H ((c * (j : ℝ) + a) * d / (n : ℝ)) := hH_pos _ ⟨by positivity, hmem.1⟩
    have h2 : 0 < H ((c * (j : ℝ) + b) * d / (n : ℝ)) := hH_pos _ ⟨by positivity, hmem.2⟩
    exact (div_pos h1 h2).le
  · have hmem := mem_range_termCount_le hc hd hn hj
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have ha : 0 ≤ a := hb.trans hba
    have hmem_b : (c * (j : ℝ) + b) * d / (n : ℝ) ∈ Set.Icc 0 ε := ⟨by positivity, hmem.2⟩
    have hmem_a : (c * (j : ℝ) + a) * d / (n : ℝ) ∈ Set.Icc 0 ε := ⟨by positivity, hmem.1⟩
    have hle_arg : (c * (j : ℝ) + b) * d / (n : ℝ) ≤ (c * (j : ℝ) + a) * d / (n : ℝ) := by
      gcongr
    exact (div_le_one (hH_pos _ hmem_b)).mpr (hH_anti hmem_b hmem_a hle_arg)

/-- Upper bound on the asymptotic constant of `D_n` when `b < a`: the leading constant is at
most `(Γ(b / c) / Γ(a / c)) * (ε / (c * d)) ^ ((a - b) / c)`. -/
theorem prop4_const_le_gamma_bound {a b c d ε : ℝ}
    (hb : 0 < b) (hba : b < a) (hc : 0 < c) (hd : 0 < d) (hε : 0 < ε)
    {h : ℝ → ℝ} (hs : IsSFunction h)
    (hH_pos : ∀ x ∈ Set.Icc 0 ε, 0 < quotRatio h x)
    (hH_cont : ContinuousOn (quotRatio h) (Set.Icc 0 ε))
    (hH_diff : DifferentiableOn ℝ (quotRatio h) (Set.Ioo 0 ε))
    (hH'_diff : DifferentiableOn ℝ (deriv (quotRatio h)) (Set.Ioo 0 ε))
    (hH'' : ∀ x ∈ Set.Ioo 0 ε, deriv (deriv (quotRatio h)) x ≤ 0) :
    (quotRatio h ε / deriv h 0) ^ ((a - b) / c) *
        ((Real.Gamma (b / c) / Real.Gamma (a / c)) * (ε / (c * d)) ^ ((a - b) / c)) ≤
      (Real.Gamma (b / c) / Real.Gamma (a / c)) * (ε / (c * d)) ^ ((a - b) / c) := by
  have ha : 0 < a := hb.trans hba
  have hqt : Tendsto (deriv (quotRatio h)) (𝓝[>] 0) (𝓝 0) := by
    have h := (AnalyticAt.quotRatio hs.analyticAt).deriv.continuousAt.continuousWithinAt.tendsto
      (s := Set.Ioi 0)
    rwa [deriv_quotRatio_zero_of_isSFunction hs] at h
  obtain ⟨_, hH'_nonpos⟩ := deriv_nonpos_and_antitoneOn_of_tendsto hH'_diff hH'' hqt
  have hH_anti : AntitoneOn (quotRatio h) (Set.Icc 0 ε) :=
    antitoneOn_Icc_of_deriv_nonpos hH_cont hH_diff hH'_nonpos
  have hHε_le : quotRatio h ε ≤ deriv h 0 := by
    simpa [quotRatio_zero] using
      hH_anti (Set.left_mem_Icc.2 hε.le) (Set.right_mem_Icc.2 hε.le) hε.le
  have hratio_pos : 0 < quotRatio h ε / deriv h 0 :=
    div_pos (hH_pos ε (Set.right_mem_Icc.2 hε.le)) hs.deriv_zero_pos
  have hratio_le : quotRatio h ε / deriv h 0 ≤ 1 := (div_le_one hs.deriv_zero_pos).mpr hHε_le
  have hpow_le : (quotRatio h ε / deriv h 0) ^ ((a - b) / c) ≤ 1 :=
    Real.rpow_le_one hratio_pos.le hratio_le (div_pos (sub_pos.mpr hba) hc).le
  have hK_pos := gamma_prod_const_pos ha hb hc hd hε
  simpa using mul_le_mul_of_nonneg_right hpow_le hK_pos.le

/-- Normalized `d = 1` specialization of `prop4_const_le_gamma_bound`. -/
theorem prop4_const_le_gamma_bound_d_one {a b c ε : ℝ}
    (hb : 0 < b) (hba : b < a) (hc : 0 < c) (hε : 0 < ε)
    {h : ℝ → ℝ} (hs : IsSFunction h)
    (hH_pos : ∀ x ∈ Set.Icc 0 ε, 0 < quotRatio h x)
    (hH_cont : ContinuousOn (quotRatio h) (Set.Icc 0 ε))
    (hH_diff : DifferentiableOn ℝ (quotRatio h) (Set.Ioo 0 ε))
    (hH'_diff : DifferentiableOn ℝ (deriv (quotRatio h)) (Set.Ioo 0 ε))
    (hH'' : ∀ x ∈ Set.Ioo 0 ε, deriv (deriv (quotRatio h)) x ≤ 0) :
    (quotRatio h ε / deriv h 0) ^ ((a - b) / c) *
        ((Real.Gamma (b / c) / Real.Gamma (a / c)) * (ε / c) ^ ((a - b) / c)) ≤
      (Real.Gamma (b / c) / Real.Gamma (a / c)) * (ε / c) ^ ((a - b) / c) := by
  simpa only [mul_one] using
    prop4_const_le_gamma_bound hb hba hc one_pos hε hs hH_pos hH_cont hH_diff hH'_diff hH''

/-! ### Termwise monotonicity: counterexamples and repaired theorem -/

private lemma quadC_deriv_eq :
    deriv (fun x : ℝ ↦ (1 : ℝ) - x ^ 2 / 10) = fun x ↦ -x / 5 := by
  ext x
  have hd := (hasDerivAt_const x (1 : ℝ)).fun_sub ((hasDerivAt_pow 2 x).div_const 10)
  rw [hd.deriv]
  ring

private lemma quadC_deriv2_nonpos (x : ℝ) :
    deriv (deriv (fun y : ℝ ↦ 1 - y ^ 2 / 10)) x ≤ 0 := by
  rw [quadC_deriv_eq]
  have hd2 : HasDerivAt (fun y : ℝ ↦ -y / 5) (-1 / 5) x := by
    simpa using (hasDerivAt_id x).neg.div_const 5
  rw [hd2.deriv]
  norm_num

private lemma quadC_isCFunction : IsCFunction (fun x : ℝ ↦ 1 - x ^ 2 / 10) := by
  rw [isCFunction_iff_deriv]
  have h_an : AnalyticOnNhd ℝ (fun x : ℝ ↦ (1 : ℝ) - x ^ 2 / 10) Set.univ := by fun_prop
  have h_nc : ¬ EventuallyConst (fun x : ℝ ↦ (1 : ℝ) - x ^ 2 / 10) (𝓝 0) :=
    not_eventuallyConst_zero_of_analyticOnNhd h_an ⟨0, 1, by norm_num⟩
  refine ⟨by fun_prop, h_nc, by norm_num, ?_,
    Filter.Eventually.of_forall fun x ↦ quadC_deriv2_nonpos x⟩
  rw [quadC_deriv_eq]
  simp

private lemma quadC_pos {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 2) : 0 < 1 - x ^ 2 / 10 := by
  have hx2 : x ^ 2 ≤ 4 := by nlinarith [hx.1, hx.2]
  linarith

/-- Concrete boundary counterexample at `n = 2, j = 1` for `H(x) = 1 - x ^ 2 / 10`,
`a = 2, b = 1, c = 2, d = 1, ε = 2`. -/
theorem lemma5_concrete_boundary :
    let H : ℝ → ℝ := fun x ↦ 1 - x ^ 2 / 10
    H ((2 * (1 : ℝ) + 2) * 1 / 2) / H ((2 * (1 : ℝ) + 1) * 1 / 2) <
      H ((2 * (2 : ℝ) + 2) * 1 / 3) / H ((2 * (2 : ℝ) + 1) * 1 / 3) := by
  norm_num

/-- Boundary counterexample to termwise ratio monotonicity at `ε = c * d`: for
`a = 2, b = 1, c = 2, d = 1, ε = 2` and `H(x) = 1 - x ^ 2 / 10`, compatibility holds, `H` is a
positive concave C-function on `[0, 2]`, yet for every `n ≥ 2` at `j = n - 1` the `(n + 1)`-st
shifted term exceeds the `n`-th term. -/
theorem lemma5_counterexample_boundary :
    let H : ℝ → ℝ := fun x ↦ 1 - x ^ 2 / 10
    IsCompatible 2 1 2 ∧ IsCFunction H ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 2, 0 < H x) ∧
      (∀ x ∈ Set.Ioo (0 : ℝ) 2, deriv (deriv H) x ≤ 0) ∧
      (1 : ℝ) < 2 ∧
      ¬ (∀ᶠ n : ℕ in atTop, ∀ j : ℕ, j < termCount 2 1 2 1 2 n →
          j + 1 < termCount 2 1 2 1 2 (n + 1) →
          H ((2 * ((j + 1 : ℕ) : ℝ) + 2) * 1 / ((n + 1 : ℕ) : ℝ)) /
            H ((2 * ((j + 1 : ℕ) : ℝ) + 1) * 1 / ((n + 1 : ℕ) : ℝ)) ≤
          H ((2 * (j : ℝ) + 2) * 1 / (n : ℝ)) / H ((2 * (j : ℝ) + 1) * 1 / (n : ℝ))) := by
  intro H
  refine ⟨(isCompatible_iff _ _ _).mpr ⟨by norm_num, fun _ ↦ by norm_num⟩, quadC_isCFunction,
    fun x hx ↦ quadC_pos hx, fun x _ ↦ quadC_deriv2_nonpos x, by norm_num, ?_⟩
  rw [eventually_atTop]
  rintro ⟨N, hN⟩
  set n : ℕ := max N 2
  have hn2 : 2 ≤ n := le_max_right N 2
  have hj_lt_n : n - 1 < termCount 2 1 2 1 2 n := by
    rw [lt_termCount_iff (by norm_num) (by norm_num) (by omega)]
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    constructor <;> rw [div_le_iff₀ (by positivity)] <;> linarith
  have hj1_lt_n1 : (n - 1) + 1 < termCount 2 1 2 1 2 (n + 1) := by
    rw [lt_termCount_iff (by norm_num) (by norm_num) (by omega),
      show (n - 1) + 1 = n by omega]
    push_cast
    constructor <;> rw [div_le_iff₀ (by positivity)] <;> linarith
  have hle := hN n (le_max_left N 2) (n - 1) hj_lt_n hj1_lt_n1
  have hfl_sub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have h_lhs_eq : H ((2 * ((n : ℝ) - 1) + 2) * 1 / (n : ℝ)) /
      H ((2 * ((n : ℝ) - 1) + 1) * 1 / (n : ℝ)) =
      (6 * (n : ℝ) ^ 2) / (10 * (n : ℝ) ^ 2 - (2 * (n : ℝ) - 1) ^ 2) := by
    dsimp [H]; field_simp [(by linarith : (n : ℝ) ≠ 0)]; ring
  have h_rhs_eq : H ((2 * (n : ℝ) + 2) * 1 / ((n + 1 : ℕ) : ℝ)) /
      H ((2 * (n : ℝ) + 1) * 1 / ((n + 1 : ℕ) : ℝ)) =
      (6 * ((n : ℝ) + 1) ^ 2) / (10 * ((n : ℝ) + 1) ^ 2 - (2 * (n : ℝ) + 1) ^ 2) := by
    dsimp [H]; push_cast; field_simp [(by positivity : (n : ℝ) + 1 ≠ 0)]; ring
  rw [hfl_sub, show (((n - 1) + 1 : ℕ) : ℝ) = (n : ℝ) by rw [show (n - 1) + 1 = n by omega],
    h_lhs_eq, h_rhs_eq] at hle
  have hd1 : 0 < 10 * (n : ℝ) ^ 2 - (2 * (n : ℝ) - 1) ^ 2 := by nlinarith
  have hd2 : 0 < 10 * ((n : ℝ) + 1) ^ 2 - (2 * (n : ℝ) + 1) ^ 2 := by nlinarith
  rw [div_le_div_iff₀ hd2 hd1] at hle
  nlinarith

/-- Strict interior counterexample to termwise ratio monotonicity with `ε < c * d`: for
`a = 2, b = 1, c = 2, d = 1, ε = 3 / 2 < 2 = c * d` and `H(x) = 1 - x ^ 2 / 10`, strict
compatibility and all C-function positivity/concavity hypotheses hold, yet for every `k ≥ 1`
with `n = 100 * k` and `j = 73 * k` (strictly inside both term counts), the `(n + 1)`-st shifted
ratio exceeds the `n`-th ratio. -/
theorem lemma5_counterexample_strict :
    let H : ℝ → ℝ := fun x ↦ 1 - x ^ 2 / 10
    IsCompatible 2 1 (3 / 2) ∧ IsCFunction H ∧
      (∀ x ∈ Set.Icc (0 : ℝ) (3 / 2), 0 < H x) ∧
      (∀ x ∈ Set.Ioo (0 : ℝ) (3 / 2), deriv (deriv H) x ≤ 0) ∧
      (1 : ℝ) < 2 ∧
      (∀ k : ℕ, 1 ≤ k →
        let n := 100 * k
        let j := 73 * k
        j + 1 < termCount 2 1 2 1 (3 / 2) n ∧
        j + 1 < termCount 2 1 2 1 (3 / 2) (n + 1) ∧
        H ((2 * (j : ℝ) + 2) * 1 / (n : ℝ)) / H ((2 * (j : ℝ) + 1) * 1 / (n : ℝ)) <
          H ((2 * ((j + 1 : ℕ) : ℝ) + 2) * 1 / ((n + 1 : ℕ) : ℝ)) /
            H ((2 * ((j + 1 : ℕ) : ℝ) + 1) * 1 / ((n + 1 : ℕ) : ℝ))) ∧
      ¬ (∀ᶠ n : ℕ in atTop, ∀ j : ℕ, j + 1 < termCount 2 1 2 1 (3 / 2) n →
          j + 1 < termCount 2 1 2 1 (3 / 2) (n + 1) →
          H ((2 * ((j + 1 : ℕ) : ℝ) + 2) * 1 / ((n + 1 : ℕ) : ℝ)) /
            H ((2 * ((j + 1 : ℕ) : ℝ) + 1) * 1 / ((n + 1 : ℕ) : ℝ)) ≤
          H ((2 * (j : ℝ) + 2) * 1 / (n : ℝ)) / H ((2 * (j : ℝ) + 1) * 1 / (n : ℝ))) := by
  intro H
  have hfam : ∀ k : ℕ, 1 ≤ k →
      let n := 100 * k
      let j := 73 * k
      j + 1 < termCount 2 1 2 1 (3 / 2) n ∧
      j + 1 < termCount 2 1 2 1 (3 / 2) (n + 1) ∧
      H ((2 * (j : ℝ) + 2) * 1 / (n : ℝ)) / H ((2 * (j : ℝ) + 1) * 1 / (n : ℝ)) <
        H ((2 * ((j + 1 : ℕ) : ℝ) + 2) * 1 / ((n + 1 : ℕ) : ℝ)) /
          H ((2 * ((j + 1 : ℕ) : ℝ) + 1) * 1 / ((n + 1 : ℕ) : ℝ)) := by
    intro k hk
    dsimp only
    have hk_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have htc1 : 73 * k + 1 < termCount 2 1 2 1 (3 / 2) (100 * k) := by
      rw [lt_termCount_iff (by norm_num) (by norm_num) (by omega)]
      push_cast; constructor <;> rw [div_le_iff₀ (by positivity)] <;> linarith
    have htc2 : 73 * k + 1 < termCount 2 1 2 1 (3 / 2) (100 * k + 1) := by
      rw [lt_termCount_iff (by norm_num) (by norm_num) (by omega)]
      push_cast; constructor <;> rw [div_le_iff₀ (by positivity)] <;> linarith
    refine ⟨htc1, htc2, ?_⟩
    have h_lhs_eq : H ((2 * ((73 * k : ℕ) : ℝ) + 2) * 1 / ((100 * k : ℕ) : ℝ)) /
        H ((2 * ((73 * k : ℕ) : ℝ) + 1) * 1 / ((100 * k : ℕ) : ℝ)) =
        (10 * (100 * (k : ℝ)) ^ 2 - (146 * (k : ℝ) + 2) ^ 2) /
          (10 * (100 * (k : ℝ)) ^ 2 - (146 * (k : ℝ) + 1) ^ 2) := by
      dsimp [H]; push_cast; field_simp [(by positivity : 100 * (k : ℝ) ≠ 0)]; ring
    have h_rhs_eq : H ((2 * ((73 * k + 1 : ℕ) : ℝ) + 2) * 1 / ((100 * k + 1 : ℕ) : ℝ)) /
        H ((2 * ((73 * k + 1 : ℕ) : ℝ) + 1) * 1 / ((100 * k + 1 : ℕ) : ℝ)) =
        (10 * (100 * (k : ℝ) + 1) ^ 2 - (146 * (k : ℝ) + 4) ^ 2) /
          (10 * (100 * (k : ℝ) + 1) ^ 2 - (146 * (k : ℝ) + 3) ^ 2) := by
      dsimp [H]; push_cast; field_simp [(by positivity : 100 * (k : ℝ) + 1 ≠ 0)]; ring
    rw [h_lhs_eq, h_rhs_eq, div_lt_div_iff₀ (by nlinarith) (by nlinarith)]
    nlinarith
  refine ⟨IsCompatible.of_lt (by norm_num), quadC_isCFunction,
    fun x hx ↦ quadC_pos ⟨hx.1, hx.2.trans (by norm_num)⟩,
    fun x _ ↦ quadC_deriv2_nonpos x, by norm_num, hfam, ?_⟩
  rw [eventually_atTop]
  rintro ⟨N, hN⟩
  obtain ⟨htc1, htc2, hlt⟩ := hfam (max N 1) (le_max_right N 1)
  linarith [hN (100 * max N 1) (by omega) (73 * max N 1) htc1 htc2]

private lemma quadC_term_lt_succ {k j : ℕ} (hk : 1 ≤ k)
    (hmem0 : (2 * (j : ℝ) + 2) * 1 / ((4 * k : ℕ) : ℝ) ≤ 3 / 2 ∧
      (2 * (j : ℝ) + 1) * 1 / ((4 * k : ℕ) : ℝ) ≤ 3 / 2) :
    let H : ℝ → ℝ := fun x ↦ 1 - x ^ 2 / 10
    H ((2 * (j : ℝ) + 2) * 1 / ((4 * k : ℕ) : ℝ)) /
        H ((2 * (j : ℝ) + 1) * 1 / ((4 * k : ℕ) : ℝ)) <
      H ((2 * (j : ℝ) + 2) * 1 / ((4 * k + 1 : ℕ) : ℝ)) /
        H ((2 * (j : ℝ) + 1) * 1 / ((4 * k + 1 : ℕ) : ℝ)) := by
  intro H
  set φ : ℝ → ℝ := fun x ↦ Real.log (H x)
  set n0 : ℝ := ((4 * k : ℕ) : ℝ)
  set n1 : ℝ := ((4 * k + 1 : ℕ) : ℝ)
  have hn0_pos : 0 < n0 := by positivity
  have hn1_pos : 0 < n1 := by positivity
  have hn01 : n0 < n1 := by dsimp [n0, n1]; push_cast; linarith
  have h_a0 : (2 * (j : ℝ) + 2) * 1 / n0 ∈ Set.Icc (0 : ℝ) (3 / 2) := ⟨by positivity, hmem0.1⟩
  have h_b0 : (2 * (j : ℝ) + 1) * 1 / n0 ∈ Set.Icc (0 : ℝ) (3 / 2) := ⟨by positivity, hmem0.2⟩
  set g : ℝ → ℝ := fun t ↦ φ ((2 * (j : ℝ) + 1 + t) / n1) - φ ((2 * (j : ℝ) + 1 + t) / n0)
  have h_arg_n0 : ∀ t ∈ Set.Icc (0 : ℝ) 1, (2 * (j : ℝ) + 1 + t) / n0 ∈ Set.Ioo (0 : ℝ) 2 :=
    fun t ht ↦ by
      have ht0 : 0 ≤ t := ht.1
      have hle : (2 * (j : ℝ) + 1 + t) / n0 ≤ (2 * (j : ℝ) + 2) * 1 / n0 := by
        gcongr; linarith [ht.2]
      exact ⟨by positivity, (hle.trans h_a0.2).trans_lt (by norm_num)⟩
  have h_arg_n1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, (2 * (j : ℝ) + 1 + t) / n1 ∈ Set.Ioo (0 : ℝ) 2 :=
    fun t ht ↦ by
      have ht0 : 0 ≤ t := ht.1
      exact ⟨by positivity, ((div_lt_div_iff_of_pos_left (by positivity) hn1_pos hn0_pos).mpr
        hn01).trans (h_arg_n0 t ht).2⟩
  have hφ_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) 2, HasDerivAt φ (-x / (5 * H x)) x := fun x hx ↦ by
    have hdH : HasDerivAt H (-x / 5) x := by
      convert (hasDerivAt_const x (1 : ℝ)).fun_sub ((hasDerivAt_pow 2 x).div_const 10) using 1; ring
    have hH_ne : H x ≠ 0 := (quadC_pos ⟨hx.1.le, hx.2.le⟩).ne'
    convert hdH.log hH_ne using 1; field_simp [hH_ne]
  have hg_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g
      (-((2 * (j : ℝ) + 1 + t) / n1) / (5 * H ((2 * (j : ℝ) + 1 + t) / n1)) * (1 / n1) -
        -((2 * (j : ℝ) + 1 + t) / n0) / (5 * H ((2 * (j : ℝ) + 1 + t) / n0)) * (1 / n0)) t :=
    fun t ht ↦ by
      have hl1 : HasDerivAt (fun s : ℝ ↦ (2 * (j : ℝ) + 1 + s) / n1) (1 / n1) t :=
        ((hasDerivAt_id t).const_add (2 * (j : ℝ) + 1)).div_const n1
      have hl0 : HasDerivAt (fun s : ℝ ↦ (2 * (j : ℝ) + 1 + s) / n0) (1 / n0) t :=
        ((hasDerivAt_id t).const_add (2 * (j : ℝ) + 1)).div_const n0
      exact ((hφ_deriv _ (h_arg_n1 t ht)).comp t hl1).fun_sub
        ((hφ_deriv _ (h_arg_n0 t ht)).comp t hl0)
  have hg_pos : ∀ t ∈ interior (Set.Icc (0 : ℝ) 1), 0 < deriv g t := fun t ht ↦ by
    rw [interior_Icc] at ht
    have hIcc : t ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self ht
    rw [(hg_deriv t hIcc).deriv]
    set num : ℝ := 2 * (j : ℝ) + 1 + t
    have hnum_pos : 0 < num := by linarith [ht.1, Nat.cast_nonneg (α := ℝ) j]
    have h_n1_lt_n0 : num / n1 < num / n0 :=
      (div_lt_div_iff_of_pos_left hnum_pos hn1_pos hn0_pos).mpr hn01
    have h_Hn0_lt : H (num / n0) < H (num / n1) := by
      dsimp [H]; nlinarith [div_pos hnum_pos hn1_pos]
    have hH1_pos : 0 < H (num / n1) := quadC_pos ⟨(h_arg_n1 t hIcc).1.le, (h_arg_n1 t hIcc).2.le⟩
    have hH0_pos : 0 < H (num / n0) := quadC_pos ⟨(h_arg_n0 t hIcc).1.le, (h_arg_n0 t hIcc).2.le⟩
    have h1 : num / n1 ^ 2 / (5 * H (num / n1)) < num / n0 ^ 2 / (5 * H (num / n0)) :=
      (div_lt_div_of_pos_right (div_lt_div_of_pos_left hnum_pos (pow_pos hn0_pos 2)
        (by nlinarith)) (by positivity)).trans
        (div_lt_div_of_pos_left (by positivity) (by positivity) (by linarith))
    have h_rw : -(num / n1) / (5 * H (num / n1)) * (1 / n1) -
        -(num / n0) / (5 * H (num / n0)) * (1 / n0) =
        num / n0 ^ 2 / (5 * H (num / n0)) - num / n1 ^ 2 / (5 * H (num / n1)) := by
      field_simp [hH1_pos.ne', hH0_pos.ne', hn1_pos.ne', hn0_pos.ne']; ring
    linarith
  have hg01 : g 0 < g 1 :=
    (strictMonoOn_of_deriv_pos (convex_Icc 0 1)
      (fun t ht ↦ (hg_deriv t ht).continuousAt.continuousWithinAt) hg_pos)
      (Set.left_mem_Icc.2 zero_le_one) (Set.right_mem_Icc.2 zero_le_one) zero_lt_one
  have hlog_lt : φ ((2 * (j : ℝ) + 2) * 1 / n0) - φ ((2 * (j : ℝ) + 1) * 1 / n0) <
      φ ((2 * (j : ℝ) + 2) * 1 / n1) - φ ((2 * (j : ℝ) + 1) * 1 / n1) := by
    dsimp [g] at hg01
    rw [show (2 * (j : ℝ) + 1 + 1) / n1 = (2 * (j : ℝ) + 2) * 1 / n1 by ring,
      show (2 * (j : ℝ) + 1 + 0) / n1 = (2 * (j : ℝ) + 1) * 1 / n1 by ring,
      show (2 * (j : ℝ) + 1 + 1) / n0 = (2 * (j : ℝ) + 2) * 1 / n0 by ring,
      show (2 * (j : ℝ) + 1 + 0) / n0 = (2 * (j : ℝ) + 1) * 1 / n0 by ring] at hg01
    linarith
  have hexp := Real.exp_lt_exp.mpr hlog_lt
  have h_a1 : (2 * (j : ℝ) + 2) * 1 / n1 ∈ Set.Icc (0 : ℝ) 2 := by
    rw [show (2 * (j : ℝ) + 2) * 1 / n1 = (2 * (j : ℝ) + 1 + 1) / n1 by ring]
    exact Set.Ioo_subset_Icc_self (h_arg_n1 1 (Set.right_mem_Icc.2 zero_le_one))
  have h_b1 : (2 * (j : ℝ) + 1) * 1 / n1 ∈ Set.Icc (0 : ℝ) 2 := by
    rw [show (2 * (j : ℝ) + 1) * 1 / n1 = (2 * (j : ℝ) + 1 + 0) / n1 by ring]
    exact Set.Ioo_subset_Icc_self (h_arg_n1 0 (Set.left_mem_Icc.2 zero_le_one))
  rwa [Real.exp_sub, Real.exp_sub,
    Real.exp_log (quadC_pos ⟨h_a0.1, h_a0.2.trans (by norm_num)⟩),
    Real.exp_log (quadC_pos ⟨h_b0.1, h_b0.2.trans (by norm_num)⟩),
    Real.exp_log (quadC_pos h_a1), Real.exp_log (quadC_pos h_b1)] at hexp

/-- Non-monotonicity of the sequence `prodE` itself: for `a = 2, b = 1, c = 2, d = 1, ε = 3 / 2`
and `h x = x * (1 - x ^ 2 / 10)`, `prodE 2 1 2 1 (3 / 2) h (4 * k) < prodE ... (4 * k + 1)`
for every `k ≥ 1`, so `prodE` is not eventually antitone. -/
theorem prodE_not_eventually_antitone :
    let h : ℝ → ℝ := fun x ↦ x * (1 - x ^ 2 / 10)
    IsCompatible 2 1 (3 / 2) ∧ IsSFunction h ∧
      (∀ x ∈ Set.Icc (0 : ℝ) (3 / 2), 0 < quotRatio h x) ∧
      (∀ k : ℕ, 1 ≤ k →
        prodE 2 1 2 1 (3 / 2) h (4 * k) < prodE 2 1 2 1 (3 / 2) h (4 * k + 1)) ∧
      ¬ (∀ᶠ n : ℕ in atTop,
        prodE 2 1 2 1 (3 / 2) h (n + 1) ≤ prodE 2 1 2 1 (3 / 2) h n) := by
  intro h
  set H : ℝ → ℝ := fun x ↦ 1 - x ^ 2 / 10
  have hq : quotRatio h = H :=
    quotRatio_id_mul (H := H) quadC_isCFunction.analyticAt.differentiableAt
  have hs : IsSFunction h := quadC_isCFunction.isSFunction_id_mul
  have hh0 : h 0 = 0 := by simp [h]
  have h_step : ∀ k : ℕ, 1 ≤ k →
      prodE 2 1 2 1 (3 / 2) h (4 * k) < prodE 2 1 2 1 (3 / 2) h (4 * k + 1) := by
    intro k hk
    have hn0 : 4 * k ≠ 0 := by omega
    have hn10 : 4 * k + 1 ≠ 0 := by omega
    rw [prodE_eq_prodD_quotRatio (by norm_num) (by norm_num) (by norm_num) one_ne_zero hh0 hn0,
      prodE_eq_prodD_quotRatio (by norm_num) (by norm_num) (by norm_num) one_ne_zero hh0 hn10,
      hq, prodD_def, prodD_def]
    have hmax21 : max (2 : ℝ) 1 = 2 := by norm_num
    have htc0 : termCount 2 1 2 1 (3 / 2) (4 * k) = 3 * k := by
      have hfl : ⌊((4 * k : ℕ) : ℝ) * (3 / 2) / (2 * 1) - max (2 : ℝ) 1 / 2⌋ =
          ((3 * k : ℕ) : ℤ) - 1 := by
        rw [hmax21, Int.floor_eq_iff]; push_cast; constructor <;> linarith
      rw [termCount_def, hfl]; omega
    have htc1 : termCount 2 1 2 1 (3 / 2) (4 * k + 1) = 3 * k := by
      have hfl : ⌊((4 * k + 1 : ℕ) : ℝ) * (3 / 2) / (2 * 1) - max (2 : ℝ) 1 / 2⌋ =
          ((3 * k : ℕ) : ℤ) - 1 := by
        rw [hmax21, Int.floor_eq_iff]; push_cast; constructor <;> linarith
      rw [termCount_def, hfl]; omega
    rw [htc0, htc1]
    refine Finset.prod_lt_prod_of_nonempty₀ (fun j hj ↦ ?_) (fun j hj ↦ ?_)
      ⟨0, Finset.mem_range.mpr (by omega)⟩
    · have hmem := (lt_termCount_iff (by norm_num) (by norm_num) hn0 j).mp
        (htc0 ▸ Finset.mem_range.mp hj)
      exact div_pos (quadC_pos ⟨by positivity, hmem.1.trans (by norm_num)⟩)
        (quadC_pos ⟨by positivity, hmem.2.trans (by norm_num)⟩)
    · exact quadC_term_lt_succ hk
        ((lt_termCount_iff (by norm_num) (by norm_num) hn0 j).mp (htc0 ▸ Finset.mem_range.mp hj))
  refine ⟨IsCompatible.of_lt (by norm_num), hs, fun x hx ↦ by
    rw [hq]; exact quadC_pos ⟨hx.1, hx.2.trans (by norm_num)⟩, h_step, ?_⟩
  rw [eventually_atTop]
  rintro ⟨N, hN⟩
  set k := max N 1
  have hle := hN (4 * k) (by omega)
  have hlt := h_step k (le_max_right N 1)
  linarith

private lemma lemma5_antitone_ψ {c d ε : ℝ} {H : ℝ → ℝ}
    (hH_pos : ∀ x ∈ Set.Icc 0 ε, 0 < H x) (hH_diff : DifferentiableOn ℝ H (Set.Ioo 0 ε))
    (hH'_diff : DifferentiableOn ℝ (deriv H) (Set.Ioo 0 ε))
    (h_cond : ∀ x ∈ Set.Ioo 0 ε,
      (c * d - x) * deriv (deriv (Real.log ∘ H)) x - deriv (Real.log ∘ H) x ≤ 0) :
    AntitoneOn (fun x ↦ (c * d - x) * deriv (Real.log ∘ H) x) (Set.Ioo 0 ε) := by
  have hφ'_eq : Set.EqOn (deriv (Real.log ∘ H)) (fun x ↦ deriv H x / H x) (Set.Ioo 0 ε) :=
    fun x hx ↦ (((hH_diff x hx).differentiableAt (Ioo_mem_nhds hx.1 hx.2)).hasDerivAt.log
      (hH_pos x (Set.Ioo_subset_Icc_self hx)).ne').deriv
  have hφ'_diff : DifferentiableOn ℝ (deriv (Real.log ∘ H)) (Set.Ioo 0 ε) :=
    (hH'_diff.div hH_diff fun x hx ↦ (hH_pos x (Set.Ioo_subset_Icc_self hx)).ne').congr hφ'_eq
  have hψ_diff : DifferentiableOn ℝ (fun x ↦ (c * d - x) * deriv (Real.log ∘ H) x)
      (Set.Ioo 0 ε) :=
    ((differentiableOn_const (c * d)).sub differentiableOn_id).mul hφ'_diff
  refine antitoneOn_of_deriv_nonpos (convex_Ioo 0 ε) hψ_diff.continuousOn
    (by simpa [interior_Ioo] using hψ_diff) fun x hx ↦ ?_
  rw [interior_Ioo] at hx
  have h1 : HasDerivAt (fun y : ℝ ↦ c * d - y) (-1) x := by
    simpa using (hasDerivAt_const x (c * d)).fun_sub (hasDerivAt_id x)
  have h2 : HasDerivAt (deriv (Real.log ∘ H)) (deriv (deriv (Real.log ∘ H)) x) x :=
    (hφ'_diff.differentiableAt (Ioo_mem_nhds hx.1 hx.2)).hasDerivAt
  rw [(h1.fun_mul h2).deriv]
  simpa [neg_one_mul, mul_comm, sub_eq_add_neg, add_comm] using h_cond x hx

/-- Sharp repaired version of termwise ratio monotonicity: assuming `ε < c * d` and that
`x ↦ (c * d - x) * deriv (Real.log ∘ H) x` has nonpositive derivative on `(0, ε)`, i.e.,
`(c * d - x) * deriv (deriv (Real.log ∘ H)) x - deriv (Real.log ∘ H) x ≤ 0`, every factor
with `(c * (j + 1) + a) * d / (n + 1) ≤ ε` is nonincreasing from `n` to `n + 1`. -/
theorem lemma5_decrease_repaired {a b c d ε : ℝ}
    (hb : 0 < b) (hba : b < a) (hc : 0 < c) (hd : 0 < d) (hε_lt : ε < c * d)
    {H : ℝ → ℝ} (hH_pos : ∀ x ∈ Set.Icc 0 ε, 0 < H x)
    (hH_cont : ContinuousOn H (Set.Icc 0 ε)) (hH_diff : DifferentiableOn ℝ H (Set.Ioo 0 ε))
    (hH'_diff : DifferentiableOn ℝ (deriv H) (Set.Ioo 0 ε))
    (h_cond : ∀ x ∈ Set.Ioo 0 ε,
      (c * d - x) * deriv (deriv (Real.log ∘ H)) x - deriv (Real.log ∘ H) x ≤ 0)
    {n j : ℕ} (hn : 0 < n)
    (h_end : (c * ((j + 1 : ℕ) : ℝ) + a) * d / ((n + 1 : ℕ) : ℝ) ≤ ε) :
    H ((c * ((j + 1 : ℕ) : ℝ) + a) * d / ((n + 1 : ℕ) : ℝ)) /
      H ((c * ((j + 1 : ℕ) : ℝ) + b) * d / ((n + 1 : ℕ) : ℝ)) ≤
    H ((c * (j : ℝ) + a) * d / (n : ℝ)) /
      H ((c * (j : ℝ) + b) * d / (n : ℝ)) := by
  have ha : 0 < a := hb.trans hba
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hε_pos : 0 < ε := lt_of_lt_of_le (by positivity) h_end
  set φ : ℝ → ℝ := Real.log ∘ H
  have hφ_cont : ContinuousOn φ (Set.Icc 0 ε) := hH_cont.log fun x hx ↦ (hH_pos x hx).ne'
  have hφ_diff : DifferentiableOn ℝ φ (Set.Ioo 0 ε) := fun x hx ↦
    ((hH_diff x hx).differentiableAt (Ioo_mem_nhds hx.1 hx.2)).log
      (hH_pos x (Set.Ioo_subset_Icc_self hx)).ne' |>.differentiableWithinAt
  set ψ : ℝ → ℝ := fun x ↦ (c * d - x) * deriv φ x
  have hψ_anti : AntitoneOn ψ (Set.Ioo 0 ε) :=
    lemma5_antitone_ψ hH_pos hH_diff hH'_diff h_cond
  set Ka : ℝ := (c * ((n : ℝ) - (j : ℝ)) - a) * d
  set Kb : ℝ := (c * ((n : ℝ) - (j : ℝ)) - b) * d
  have hKa_pos : 0 < Ka := by
    have hmul : (c * ((j + 1 : ℕ) : ℝ) + a) * d ≤ ε * ((n + 1 : ℕ) : ℝ) :=
      (div_le_iff₀ (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ))).mp h_end
    have hlt_mul : (c * ((j + 1 : ℕ) : ℝ) + a) * d < (c * d) * ((n + 1 : ℕ) : ℝ) :=
      hmul.trans_lt (mul_lt_mul_of_pos_right hε_lt (by positivity))
    dsimp [Ka]; push_cast at hlt_mul; linarith
  have hKb_gt : Ka < Kb := by dsimp [Ka, Kb]; nlinarith [hd, hba]
  have hKb_pos : 0 < Kb := hKa_pos.trans hKb_gt
  set xa : ℝ → ℝ := fun s ↦ c * d - Ka / s
  set xb : ℝ → ℝ := fun s ↦ c * d - Kb / s
  have hxa_n : xa (n : ℝ) = (c * (j : ℝ) + a) * d / (n : ℝ) := by
    dsimp [xa, Ka]; field_simp [hn_pos.ne']; ring
  have hxb_n : xb (n : ℝ) = (c * (j : ℝ) + b) * d / (n : ℝ) := by
    dsimp [xb, Kb]; field_simp [hn_pos.ne']; ring
  have hxa_n1 : xa ((n + 1 : ℕ) : ℝ) = (c * ((j + 1 : ℕ) : ℝ) + a) * d / ((n + 1 : ℕ) : ℝ) := by
    have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    dsimp [xa, Ka]; push_cast; field_simp [hn1_pos.ne']; ring
  have hxb_n1 : xb ((n + 1 : ℕ) : ℝ) = (c * ((j + 1 : ℕ) : ℝ) + b) * d / ((n + 1 : ℕ) : ℝ) := by
    have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    dsimp [xb, Kb]; push_cast; field_simp [hn1_pos.ne']; ring
  have hxb_n_pos : 0 < xb (n : ℝ) := by rw [hxb_n]; positivity
  have hxa_n1_le : xa ((n + 1 : ℕ) : ℝ) ≤ ε := by rw [hxa_n1]; exact h_end
  have h_maps_Icc : ∀ s ∈ Set.Icc (n : ℝ) ((n + 1 : ℕ) : ℝ),
      xb s ∈ Set.Icc 0 ε ∧ xa s ∈ Set.Icc 0 ε := fun s hs ↦ by
    have hs_pos : 0 < s := hn_pos.trans_le hs.1
    have hxb_mono : xb (n : ℝ) ≤ xb s := by
      dsimp [xb]; linarith [div_le_div_of_nonneg_left hKb_pos.le hn_pos hs.1]
    have hxa_mono : xa s ≤ xa ((n + 1 : ℕ) : ℝ) := by
      dsimp [xa]; linarith [div_le_div_of_nonneg_left hKa_pos.le hs_pos hs.2]
    have hxba : xb s < xa s := by dsimp [xb, xa]; linarith [div_lt_div_of_pos_right hKb_gt hs_pos]
    exact ⟨⟨(hxb_n_pos.trans_le hxb_mono).le, hxba.le.trans (hxa_mono.trans hxa_n1_le)⟩,
      ⟨(hxb_n_pos.trans_le hxb_mono).le.trans hxba.le, hxa_mono.trans hxa_n1_le⟩⟩
  have h_maps_Ioo : ∀ s ∈ Set.Ioo (n : ℝ) ((n + 1 : ℕ) : ℝ),
      xb s ∈ Set.Ioo 0 ε ∧ xa s ∈ Set.Ioo 0 ε ∧ xb s < xa s := fun s hs ↦ by
    have hs_pos : 0 < s := hn_pos.trans hs.1
    have hxb_mono : xb (n : ℝ) < xb s := by
      dsimp [xb]; linarith [div_lt_div_of_pos_left hKb_pos hn_pos hs.1]
    have hxa_mono : xa s < xa ((n + 1 : ℕ) : ℝ) := by
      dsimp [xa]; linarith [div_lt_div_of_pos_left hKa_pos hs_pos hs.2]
    have hxba : xb s < xa s := by dsimp [xb, xa]; linarith [div_lt_div_of_pos_right hKb_gt hs_pos]
    exact ⟨⟨hxb_n_pos.trans hxb_mono, hxba.trans (hxa_mono.trans_le hxa_n1_le)⟩,
      ⟨(hxb_n_pos.trans hxb_mono).trans hxba, hxa_mono.trans_le hxa_n1_le⟩, hxba⟩
  set F : ℝ → ℝ := fun s ↦ φ (xa s) - φ (xb s)
  have hF_cont : ContinuousOn F (Set.Icc (n : ℝ) ((n + 1 : ℕ) : ℝ)) := by
    have hxa_cont : ContinuousOn xa (Set.Icc (n : ℝ) ((n + 1 : ℕ) : ℝ)) :=
      continuousOn_const.sub
        (continuousOn_const.div continuousOn_id fun s hs ↦ (hn_pos.trans_le hs.1).ne')
    have hxb_cont : ContinuousOn xb (Set.Icc (n : ℝ) ((n + 1 : ℕ) : ℝ)) :=
      continuousOn_const.sub
        (continuousOn_const.div continuousOn_id fun s hs ↦ (hn_pos.trans_le hs.1).ne')
    exact (hφ_cont.comp hxa_cont fun s hs ↦ (h_maps_Icc s hs).2).sub
      (hφ_cont.comp hxb_cont fun s hs ↦ (h_maps_Icc s hs).1)
  have hF_deriv : ∀ s ∈ Set.Ioo (n : ℝ) ((n + 1 : ℕ) : ℝ),
      HasDerivAt F ((ψ (xa s) - ψ (xb s)) / s) s := fun s hs ↦ by
    have hs_pos : 0 < s := hn_pos.trans hs.1
    obtain ⟨hxb_mem, hxa_mem, _⟩ := h_maps_Ioo s hs
    have hd_xa : HasDerivAt xa (Ka / s ^ 2) s := by
      have hd_inv : HasDerivAt (fun t : ℝ ↦ Ka / t) (-Ka / s ^ 2) s := by
        simpa [div_eq_mul_inv] using (hasDerivAt_inv hs_pos.ne').const_mul Ka
      convert (hasDerivAt_const s (c * d)).fun_sub hd_inv using 1; ring
    have hd_xb : HasDerivAt xb (Kb / s ^ 2) s := by
      have hd_inv : HasDerivAt (fun t : ℝ ↦ Kb / t) (-Kb / s ^ 2) s := by
        simpa [div_eq_mul_inv] using (hasDerivAt_inv hs_pos.ne').const_mul Kb
      convert (hasDerivAt_const s (c * d)).fun_sub hd_inv using 1; ring
    have hd_φa := (hφ_diff.differentiableAt (Ioo_mem_nhds hxa_mem.1 hxa_mem.2)).hasDerivAt
    have hd_φb := (hφ_diff.differentiableAt (Ioo_mem_nhds hxb_mem.1 hxb_mem.2)).hasDerivAt
    have hψa : ψ (xa s) = (Ka / s) * deriv φ (xa s) := by dsimp [ψ, xa]; ring
    have hψb : ψ (xb s) = (Kb / s) * deriv φ (xb s) := by dsimp [ψ, xb]; ring
    rw [show (ψ (xa s) - ψ (xb s)) / s =
      deriv φ (xa s) * (Ka / s ^ 2) - deriv φ (xb s) * (Kb / s ^ 2) by
        rw [hψa, hψb]; field_simp [hs_pos.ne']]
    exact (hd_φa.comp s hd_xa).fun_sub (hd_φb.comp s hd_xb)
  have hF_anti : AntitoneOn F (Set.Icc (n : ℝ) ((n + 1 : ℕ) : ℝ)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) hF_cont
      (by rw [interior_Icc]
          exact fun s hs ↦ (hF_deriv s hs).differentiableAt.differentiableWithinAt)
      fun s hs ↦ ?_
    rw [interior_Icc] at hs
    obtain ⟨hxb_mem, hxa_mem, hxba⟩ := h_maps_Ioo s hs
    rw [(hF_deriv s hs).deriv]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hψ_anti hxb_mem hxa_mem hxba.le))
      (hn_pos.trans hs.1).le
  have hn_le_n1 : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hexp := Real.exp_le_exp.mpr
    (hF_anti (Set.left_mem_Icc.2 hn_le_n1) (Set.right_mem_Icc.2 hn_le_n1) hn_le_n1)
  have h_mem_n1 := h_maps_Icc ((n + 1 : ℕ) : ℝ) (Set.right_mem_Icc.2 hn_le_n1)
  have h_mem_n := h_maps_Icc (n : ℝ) (Set.left_mem_Icc.2 hn_le_n1)
  rwa [show F ((n + 1 : ℕ) : ℝ) = Real.log (H (xa ((n + 1 : ℕ) : ℝ))) -
        Real.log (H (xb ((n + 1 : ℕ) : ℝ))) from rfl,
    show F (n : ℝ) = Real.log (H (xa (n : ℝ))) - Real.log (H (xb (n : ℝ))) from rfl,
    Real.exp_sub, Real.exp_sub, Real.exp_log (hH_pos _ h_mem_n1.2),
    Real.exp_log (hH_pos _ h_mem_n1.1), Real.exp_log (hH_pos _ h_mem_n.2),
    Real.exp_log (hH_pos _ h_mem_n.1), hxa_n1, hxb_n1, hxa_n, hxb_n] at hexp

end Papers.arxiv_1908_00839
