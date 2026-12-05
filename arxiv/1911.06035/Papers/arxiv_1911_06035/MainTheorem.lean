module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mongkhon Tuntapthai, "A note on second
   order linear functional equations in random normed spaces", arXiv:1911.06035,
   https://arxiv.org/abs/1911.06035. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1911_06035.Defs
public import PaperLib.Analysis.Normed.ProbabilisticNorm.Normed

import PaperLib.Order.Lattice.TriangularNormPower
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Main Stability Theorem for Second-Order Linear Functional Equations in RN-Spaces

This module proves Theorem 2.1 of Mongkhon Tuntapthai's *"A note on second
order linear functional equations in random normed spaces"* (`arXiv:1911.06035`), together with
its uniqueness companion and a concrete non-vacuity witness on `(ℝ, normProbNorm ℝ, TNorm.godel)`.

## Main declarations

- `branchSeq`: the approximating sequence $r^n (f(x - n) - s f(x - n - 1))$ associated with a
  root pair $(r, s)$ of $t^2 - pt + q = 0$.
- `branchLimit`: the RN-limit of `branchSeq`, satisfying the first-order approximation bound (2.4)
  and the homogeneous recurrence (2.5).
- `theorem_2_1`: existence of an exact solution $F$ of $F(x) = p F(x - 1) - q F(x - 2)$
  approximating $f$ with $\mu_{f(x) - F(x)}(t) \ge \varphi_x(\gamma t)$.
- `theorem_2_1_unique`: uniqueness of the approximating solution $F$ under the hypotheses of
  Theorem 2.1.
- `isRNComplete_normProbNorm_real`, `nonvacuity_theorem_2_1`: completeness of `normProbNorm ℝ`
  and joint inhabitation of all hypotheses of `theorem_2_1`.

## Source correspondence

From the compiled TeX source in `arXiv:1911.06035`:

- Section 2 (`L206-210`, `L308-317`): `branchSeq`, `branchLimit`
- Section 2 (`L211-236`, ): `branchSeq_diff_bound`
- Section 2 (`L238-267`, ): `branchSeq_sub_add_bound`
- Section 2 (`L269-283`, ): `isRNCauchy_branchSeq`, `branchLimit_approx_bound`
- Section 2 (`L285-302`, , `L318-332`, , ):
  `branchLimit_eq`
- Section 2 (`L166-201`, , `L338-418`): `theorem_2_1`
- Section 2 (`L468`, uniqueness regime): `theorem_2_1_unique`

## Formalization Notes

See `README.md#formalization-notes` for minor index typos in the proof (`L262`, `L276`, `L395`)
and the Corollary discrepancy (`L451`).
-/

public section

namespace Papers.arxiv_1911_06035

open Filter Real Topology
open PaperLib.ProbabilisticNorm

/-! ### Finite $n$-ary Minimum Triangle Inequality and Geometric Sums -/

private lemma godel_telescope_bound {X : Type*} [AddCommGroup X] [Module ℝ X]
    {μ : X → ℝ → ℝ} (hμ : IsProbabilisticNorm μ TNorm.godel) (u : ℕ → X) (d : ℕ → ℝ)
    (hd : ∀ k, 0 ≤ d k) (m : ℕ) :
    (TNorm.godel.nary (fun i : Fin (m + 1) ↦
      (hμ.distFun (u i.1 - u (i.1 + 1))).unitVal (d i.1)) : ℝ) ≤
      μ (u 0 - u (m + 1)) (∑ i : Fin (m + 1), d i.1) := by
  induction m with
  | zero =>
    have hn : TNorm.godel.nary (fun i : Fin 1 ↦
        (hμ.distFun (u i.1 - u (i.1 + 1))).unitVal (d i.1)) =
        (hμ.distFun (u 0 - u 1)).unitVal (d 0) :=
      TNorm.godel.nary_one _
    rw [hn, Fin.sum_univ_one]
    exact le_rfl
  | succ m ih =>
    rw [TNorm.nary_succ, TNorm.coe_godel, Fin.sum_univ_castSucc]
    have htri := hμ.triangle_add (u 0 - u (m + 1)) (u (m + 1) - u (m + 2))
      (Finset.sum_nonneg (s := Finset.univ) fun (i : Fin (m + 1)) _ ↦ hd i.1) (hd (m + 1))
    rw [TNorm.coe_godel] at htri
    have hvec : (u 0 - u (m + 1)) + (u (m + 1) - u (m + 2)) = u 0 - u (m + 2) := by abel
    rw [hvec] at htri
    refine le_trans (min_le_min ih le_rfl) ?_
    simpa only [Function.comp_apply, Fin.val_castSucc, Fin.val_last,
      IsProbDistFun.coe_unitVal] using htri

private lemma geom_sum_le_inv_one_sub {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (m : ℕ) :
    ∑ i ∈ Finset.range m, r ^ i ≤ 1 / (1 - r) := by
  have hne : r ≠ 1 := hr1.ne
  rw [geom_sum_eq hne]
  have hden : 0 < 1 - r := sub_pos.mpr hr1
  have hpow : 0 ≤ r ^ m := pow_nonneg hr0 m
  have heq : (r ^ m - 1) / (r - 1) = (1 - r ^ m) / (1 - r) := by
    field_simp [(sub_ne_zero.mpr hne), hden.ne']
    ring
  rw [heq]
  exact div_le_div_of_nonneg_right (by linarith) hden.le

/-! ### Single-Root Limit Branch (`G_n`, `G`, `H_n`, `H`) -/

section RootBranch

/-- Approximating sequence $B_n(x) = r^n \bigl(f(x - n) - s f(x - n - 1)\bigr)$ for a root
pair $(r, s)$ of $t^2 - pt + q = 0$. -/
def branchSeq (r s : ℝ) {X : Type*} [AddCommGroup X] [Module ℝ X] (f : ℝ → X) (n : ℕ)
    (x : ℝ) : X :=
  r ^ n • (f (x - n) - s • f (x - n - 1))

/-- Definitional unfolding of `branchSeq`. -/
theorem branchSeq_def (r s : ℝ) {X : Type*} [AddCommGroup X] [Module ℝ X] (f : ℝ → X) (n : ℕ)
    (x : ℝ) :
    branchSeq r s f n x = r ^ n • (f (x - n) - s • f (x - n - 1)) :=
  (rfl)

/-- Evaluation formula for `branchSeq`. -/
@[simp, grind =]
theorem branchSeq_apply (r s : ℝ) {X : Type*} [AddCommGroup X] [Module ℝ X] (f : ℝ → X) (n : ℕ)
    (x : ℝ) :
    branchSeq r s f n x = r ^ n • (f (x - n) - s • f (x - n - 1)) :=
  (rfl)

/-- At `n = 0`, `branchSeq r s f 0 x = f x - s • f (x - 1)`. -/
theorem branchSeq_zero (r s : ℝ) {X : Type*} [AddCommGroup X] [Module ℝ X] (f : ℝ → X)
    (x : ℝ) :
    branchSeq r s f 0 x = f x - s • f (x - 1) := by
  simp [branchSeq_apply]

/-- Shift identity `branchSeq r s f (n + 1) x = r • branchSeq r s f n (x - 1)`. -/
theorem branchSeq_succ (r s : ℝ) {X : Type*} [AddCommGroup X] [Module ℝ X] (f : ℝ → X)
    (n : ℕ) (x : ℝ) :
    branchSeq r s f (n + 1) x = r • branchSeq r s f n (x - 1) := by
  simp only [branchSeq_apply, Nat.cast_succ]
  have h1 : x - ((n : ℝ) + 1) = (x - 1) - n := by ring
  have h2 : x - ((n : ℝ) + 1) - 1 = (x - 1) - n - 1 := by ring
  rw [h2, h1, pow_succ', mul_smul]

private lemma branchSeq_sub_succ {p q r s : ℝ} (hp : r + s = p) (hq : r * s = q)
    {X : Type*} [AddCommGroup X] [Module ℝ X] (f : ℝ → X) (n : ℕ) (x : ℝ) :
    branchSeq r s f n x - branchSeq r s f (n + 1) x =
      r ^ n • (f (x - n) - p • f (x - n - 1) + q • f (x - n - 2)) := by
  rw [branchSeq_apply, branchSeq_apply, pow_succ, mul_smul, ← smul_sub]
  congr 1
  have h1 : x - ((n + 1 : ℕ) : ℝ) = x - (n : ℝ) - 1 := by push_cast; ring
  have h2 : x - ((n + 1 : ℕ) : ℝ) - 1 = x - (n : ℝ) - 2 := by push_cast; ring
  rw [h2, h1, smul_sub, ← hp, ← hq, add_smul, mul_smul]
  abel

/-- One-step difference bound for `branchSeq` at radius `t * |r| ^ n`. -/
theorem branchSeq_diff_bound {X : Type*} [AddCommGroup X] [Module ℝ X] {μ : X → ℝ → ℝ}
    (hμ : IsProbabilisticNorm μ TNorm.godel) {p q r s : ℝ} (hp : r + s = p) (hq : r * s = q)
    (hr0 : r ≠ 0) {φ : ℝ → ℝ → ℝ} {f : ℝ → X}
    (hf : ∀ x t : ℝ, φ x t ≤ μ (f x - p • f (x - 1) + q • f (x - 2)) t)
    (x : ℝ) (n : ℕ) {t : ℝ} (ht : 0 < t) :
    φ (x - n) t ≤ μ (branchSeq r s f n x - branchSeq r s f (n + 1) x) (t * |r| ^ n) := by
  rw [branchSeq_sub_succ hp hq]
  have hrn0 : r ^ n ≠ 0 := pow_ne_zero n hr0
  have hrn_abs_ne : |r| ^ n ≠ 0 := pow_ne_zero n (abs_pos.mpr hr0).ne'
  have hpos : 0 < t * |r| ^ n := mul_pos ht (pow_pos (abs_pos.mpr hr0) n)
  rw [hμ.smul_apply (r ^ n) hrn0 _ hpos, abs_pow, mul_div_cancel_right₀ t hrn_abs_ne]
  have h1 : (x - (n : ℝ)) - 1 = x - (n : ℝ) - 1 := rfl
  have h2 : (x - (n : ℝ)) - 2 = x - (n : ℝ) - 2 := rfl
  rw [← h1, ← h2]
  exact hf (x - n) t

private lemma phi_antitone_nat {φ : ℝ → ℝ → ℝ} (hφ_anti : ∀ x t : ℝ, φ (x + 1) t ≤ φ x t) :
    ∀ k : ℕ, ∀ x t : ℝ, φ (x + k) t ≤ φ x t := by
  intro k
  induction k with
  | zero => intro x t; simp
  | succ k ih =>
    intro x t
    push_cast
    rw [← add_assoc]
    exact (hφ_anti (x + k) t).trans (ih x t)

private lemma phi_sub_le_sub_add {φ : ℝ → ℝ → ℝ} (hφ_anti : ∀ x t : ℝ, φ (x + 1) t ≤ φ x t)
    (x : ℝ) (n k : ℕ) (t : ℝ) :
    φ (x - n) t ≤ φ (x - ((n + k : ℕ) : ℝ)) t := by
  have heq : x - ((n + k : ℕ) : ℝ) + (k : ℝ) = x - (n : ℝ) := by push_cast; ring
  have h := phi_antitone_nat hφ_anti k (x - ((n + k : ℕ) : ℝ)) t
  rwa [heq] at h

/-- Multi-step Gödel triangle bound for `branchSeq` across `m + 1` steps. -/
theorem branchSeq_sub_add_bound {X : Type*} [AddCommGroup X] [Module ℝ X] {μ : X → ℝ → ℝ}
    (hμ : IsProbabilisticNorm μ TNorm.godel) {p q r s : ℝ} (hp : r + s = p) (hq : r * s = q)
    (hr0 : r ≠ 0) {φ : ℝ → ℝ → ℝ}
    (hφ_anti : ∀ x t : ℝ, φ (x + 1) t ≤ φ x t) {f : ℝ → X}
    (hf : ∀ x t : ℝ, φ x t ≤ μ (f x - p • f (x - 1) + q • f (x - 2)) t)
    (x : ℝ) (n m : ℕ) {t : ℝ} (ht : 0 < t) :
    φ (x - n) t ≤
      μ (branchSeq r s f n x - branchSeq r s f (n + m + 1) x)
        (t * ∑ k ∈ Finset.range (m + 1), |r| ^ (n + k)) := by
  let u : ℕ → X := fun k ↦ branchSeq r s f (n + k) x
  let d : ℕ → ℝ := fun k ↦ t * |r| ^ (n + k)
  have hd : ∀ k, 0 ≤ d k := fun k ↦ mul_nonneg ht.le (pow_nonneg (abs_nonneg r) (n + k))
  have htel := godel_telescope_bound hμ u d hd m
  have hsum : ∑ i : Fin (m + 1), d i.1 = t * ∑ k ∈ Finset.range (m + 1), |r| ^ (n + k) := by
    rw [Fin.sum_univ_eq_sum_range d (m + 1), Finset.mul_sum]
  have hu0 : u 0 = branchSeq r s f n x := by simp [u]
  have hum : u (m + 1) = branchSeq r s f (n + m + 1) x := by simp [u, add_assoc]
  rw [hsum, hu0, hum] at htel
  rw [TNorm.coe_nary_godel_succ] at htel
  refine le_trans ?_ htel
  refine Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ ?_
  have hle_phi : φ (x - n) t ≤ φ (x - ((n + i.1 : ℕ) : ℝ)) t :=
    phi_sub_le_sub_add hφ_anti x n i.1 t
  have hstep := branchSeq_diff_bound hμ hp hq hr0 hf x (n + i.1) ht
  exact hle_phi.trans (by simpa [u, d, IsProbDistFun.coe_unitVal, add_assoc] using hstep)

/-- Upper-radius form of the multi-step Gödel bound bounding the step sum by
`t * |r| ^ n / (1 - |r|)`. -/
theorem branchSeq_sub_add_bound_div {X : Type*} [AddCommGroup X] [Module ℝ X] {μ : X → ℝ → ℝ}
    (hμ : IsProbabilisticNorm μ TNorm.godel) {p q r s : ℝ} (hp : r + s = p) (hq : r * s = q)
    (hr0 : r ≠ 0) (hr1 : |r| < 1) {φ : ℝ → ℝ → ℝ}
    (hφ_anti : ∀ x t : ℝ, φ (x + 1) t ≤ φ x t) {f : ℝ → X}
    (hf : ∀ x t : ℝ, φ x t ≤ μ (f x - p • f (x - 1) + q • f (x - 2)) t)
    (x : ℝ) (n m : ℕ) {t : ℝ} (ht : 0 < t) :
    φ (x - n) t ≤
      μ (branchSeq r s f n x - branchSeq r s f (n + m + 1) x) (t * |r| ^ n / (1 - |r|)) := by
  have hbound := branchSeq_sub_add_bound hμ hp hq hr0 hφ_anti hf x n m ht
  have hsum_le : t * ∑ k ∈ Finset.range (m + 1), |r| ^ (n + k) ≤ t * |r| ^ n / (1 - |r|) := by
    have hfac : ∑ k ∈ Finset.range (m + 1), |r| ^ (n + k) =
        |r| ^ n * ∑ k ∈ Finset.range (m + 1), |r| ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [pow_add]
    rw [hfac, ← mul_assoc, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (geom_sum_le_inv_one_sub (abs_nonneg r) hr1 (m + 1))
      (mul_nonneg ht.le (pow_nonneg (abs_nonneg r) n)) |>.trans_eq (by ring)
  exact hbound.trans (hμ.monotone _ hsum_le)

/-- RN-Cauchyness of `n ↦ branchSeq r s f n x` when $0 < |r| < 1$. -/
theorem isRNCauchy_branchSeq {X : Type*} [AddCommGroup X] [Module ℝ X] {μ : X → ℝ → ℝ}
    (hμ : IsProbabilisticNorm μ TNorm.godel) {p q r s : ℝ} (hp : r + s = p) (hq : r * s = q)
    (hr0 : r ≠ 0) (hr1 : |r| < 1) {φ : ℝ → ℝ → ℝ}
    (hφ_lim : ∀ t > 0, Tendsto (fun x : ℝ ↦ φ x t) atBot (𝓝 1))
    (hφ_anti : ∀ x t : ℝ, φ (x + 1) t ≤ φ x t) {f : ℝ → X}
    (hf : ∀ x t : ℝ, φ x t ≤ μ (f x - p • f (x - 1) + q • f (x - 2)) t) (x : ℝ) :
    IsRNCauchy μ (fun n ↦ branchSeq r s f n x) := by
  rw [isRNCauchy_iff]
  intro ε hε lam hlam
  have hlt1 : 1 - lam < (1 : ℝ) := by linarith
  have hev_phi : ∀ᶠ y in atBot, 1 - lam < φ y 1 :=
    (hφ_lim 1 one_pos) (IsOpen.mem_nhds isOpen_Ioi hlt1)
  rcases eventually_atBot.mp hev_phi with ⟨Y, hY⟩
  have hpow_lim : Tendsto (fun n : ℕ ↦ |r| ^ n / (1 - |r|)) atTop (𝓝 0) := by
    simpa [zero_div] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg r) hr1).div_const (1 - |r|)
  have hev_pow : ∀ᶠ n in atTop, |r| ^ n / (1 - |r|) < ε :=
    hpow_lim (IsOpen.mem_nhds isOpen_Iio hε)
  rcases eventually_atTop.mp hev_pow with ⟨N₁, hN₁⟩
  rcases exists_nat_ge (x - Y) with ⟨N₂, hN₂⟩
  refine ⟨max N₁ N₂, fun m n hm hmn ↦ ?_⟩
  rcases eq_or_lt_of_le hmn with rfl | hlt
  · rw [sub_self, hμ.zero_apply_pos hε]
    linarith
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hlt
    have hk' : n = m + k + 1 := by omega
    rw [hk', hμ.sub_comm]
    have hm1 : N₁ ≤ m := (le_max_left N₁ N₂).trans hm
    have hm2 : N₂ ≤ m := (le_max_right N₁ N₂).trans hm
    have hpow_lt : 1 * |r| ^ m / (1 - |r|) < ε := by
      simpa only [one_mul] using hN₁ m hm1
    have hxy : x - (m : ℝ) ≤ Y := by
      have hm_le : (N₂ : ℝ) ≤ m := Nat.cast_le.mpr hm2
      linarith
    have hphi := hY (x - m) hxy
    have hbd := branchSeq_sub_add_bound_div hμ hp hq hr0 hr1 hφ_anti hf x m k one_pos
    exact hphi.trans_le (hbd.trans (hμ.monotone _ hpow_lt.le))

/-- The RN-limit $B(x) = \lim_{n \to \infty} B_n(x)$ for a root pair $(r, s)$ with $0 < |r| < 1$. -/
noncomputable def branchLimit {X : Type*} [AddCommGroup X] [Module ℝ X] {μ : X → ℝ → ℝ}
    (hμ : IsProbabilisticNorm μ TNorm.godel) (hcomp : IsRNComplete μ)
    {p q r s : ℝ} (hp : r + s = p) (hq : r * s = q) (hr0 : r ≠ 0) (hr1 : |r| < 1)
    {φ : ℝ → ℝ → ℝ}
    (hφ_lim : ∀ t > 0, Tendsto (fun x : ℝ ↦ φ x t) atBot (𝓝 1))
    (hφ_anti : ∀ x t : ℝ, φ (x + 1) t ≤ φ x t) {f : ℝ → X}
    (hf : ∀ x t : ℝ, φ x t ≤ μ (f x - p • f (x - 1) + q • f (x - 2)) t) (x : ℝ) : X :=
  Classical.choose
    ((isRNComplete_iff.mp hcomp) _
      (isRNCauchy_branchSeq hμ hp hq hr0 hr1 hφ_lim hφ_anti hf x))

/-- RN-convergence of `branchSeq` to `branchLimit`. -/
theorem isRNConvergent_branchLimit {X : Type*} [AddCommGroup X] [Module ℝ X] {μ : X → ℝ → ℝ}
    (hμ : IsProbabilisticNorm μ TNorm.godel) (hcomp : IsRNComplete μ)
    {p q r s : ℝ} (hp : r + s = p) (hq : r * s = q) (hr0 : r ≠ 0) (hr1 : |r| < 1)
    {φ : ℝ → ℝ → ℝ}
    (hφ_lim : ∀ t > 0, Tendsto (fun x : ℝ ↦ φ x t) atBot (𝓝 1))
    (hφ_anti : ∀ x t : ℝ, φ (x + 1) t ≤ φ x t) {f : ℝ → X}
    (hf : ∀ x t : ℝ, φ x t ≤ μ (f x - p • f (x - 1) + q • f (x - 2)) t) (x : ℝ) :
    IsRNConvergent μ (fun n ↦ branchSeq r s f n x)
      (branchLimit hμ hcomp hp hq hr0 hr1 hφ_lim hφ_anti hf x) :=
  Classical.choose_spec
    ((isRNComplete_iff.mp hcomp) _
      (isRNCauchy_branchSeq hμ hp hq hr0 hr1 hφ_lim hφ_anti hf x))

/-- First-order approximation bound for `branchLimit`, proved by passing $m \to \infty$ and
using left-continuity of $\varphi_x$. -/
theorem branchLimit_approx_bound {X : Type*} [AddCommGroup X] [Module ℝ X] {μ : X → ℝ → ℝ}
    (hμ : IsProbabilisticNorm μ TNorm.godel) (hcomp : IsRNComplete μ)
    {p q r s : ℝ} (hp : r + s = p) (hq : r * s = q) (hr0 : r ≠ 0) (hr1 : |r| < 1)
    {φ : ℝ → ℝ → ℝ} (hφ_dist : ∀ x : ℝ, IsPosDistFun (φ x))
    (hφ_lim : ∀ t > 0, Tendsto (fun x : ℝ ↦ φ x t) atBot (𝓝 1))
    (hφ_anti : ∀ x t : ℝ, φ (x + 1) t ≤ φ x t) {f : ℝ → X}
    (hf : ∀ x t : ℝ, φ x t ≤ μ (f x - p • f (x - 1) + q • f (x - 2)) t)
    (x : ℝ) {t : ℝ} (ht : 0 < t) :
    φ x t ≤ μ (f x - s • f (x - 1) -
      branchLimit hμ hcomp hp hq hr0 hr1 hφ_lim hφ_anti hf x) (t / (1 - |r|)) := by
  let G := branchLimit hμ hcomp hp hq hr0 hr1 hφ_lim hφ_anti hf x
  have hconv := isRNConvergent_branchLimit hμ hcomp hp hq hr0 hr1 hφ_lim hφ_anti hf x
  have hlt_step : ∀ {t' : ℝ}, 0 < t' → t' < t →
      φ x t' ≤ μ (f x - s • f (x - 1) - G) (t / (1 - |r|)) := by
    intro t' ht'_pos ht'_lt
    have h1r : 0 < 1 - |r| := sub_pos.mpr hr1
    set rad : ℝ := (t - t') / (1 - |r|)
    have hrad_pos : 0 < rad := div_pos (sub_pos.mpr ht'_lt) h1r
    have hsum_rad : t' / (1 - |r|) + rad = t / (1 - |r|) := by
      dsimp only [rad]
      ring
    have hle_m : ∀ m : ℕ, min (φ x t') (μ (branchSeq r s f (m + 1) x - G) rad) ≤
        μ (f x - s • f (x - 1) - G) (t / (1 - |r|)) := by
      intro m
      have h0 : φ x t' ≤ μ (branchSeq r s f 0 x - branchSeq r s f (m + 1) x) (t' / (1 - |r|)) := by
        simpa [sub_zero, pow_zero, mul_one] using
          branchSeq_sub_add_bound_div hμ hp hq hr0 hr1 hφ_anti hf x 0 m ht'_pos
      have htri := hμ.triangle_add (branchSeq r s f 0 x - branchSeq r s f (m + 1) x)
        (branchSeq r s f (m + 1) x - G) (div_nonneg ht'_pos.le h1r.le) hrad_pos.le
      rw [TNorm.coe_godel, IsProbDistFun.coe_unitVal, IsProbDistFun.coe_unitVal] at htri
      have hvec : (branchSeq r s f 0 x - branchSeq r s f (m + 1) x) +
          (branchSeq r s f (m + 1) x - G) = f x - s • f (x - 1) - G := by
        rw [branchSeq_zero]
        abel
      rw [hvec, hsum_rad] at htri
      exact (min_le_min h0 le_rfl).trans htri
    have hconv_shift : Tendsto (fun m : ℕ ↦ μ (branchSeq r s f (m + 1) x - G) rad) atTop (𝓝 1) :=
      (isRNConvergent_tendsto_one hμ hconv hrad_pos).comp (tendsto_add_atTop_nat 1)
    have hmin_lim : Tendsto (fun m : ℕ ↦ min (φ x t') (μ (branchSeq r s f (m + 1) x - G) rad))
        atTop (𝓝 (min (φ x t') 1)) :=
      tendsto_const_nhds.min hconv_shift
    rw [min_eq_left ((hφ_dist x).le_one t')] at hmin_lim
    exact le_of_tendsto hmin_lim (Eventually.of_forall hle_m)
  let seq : ℕ → ℝ := fun n ↦ t * (1 - 1 / ((n : ℝ) + 2))
  have hseq_pos : ∀ n : ℕ, 0 < seq n := fun n ↦ by
    have h2 : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hfrac : 1 / ((n : ℝ) + 2) < 1 := (div_lt_one (by positivity)).mpr h2
    exact mul_pos ht (sub_pos.mpr hfrac)
  have hseq_lt : ∀ n : ℕ, seq n < t := fun n ↦ by
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    nlinarith
  have hseq_lim : Tendsto seq atTop (𝓝[Set.Iic t] t) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun n ↦ (hseq_lt n).le⟩
    have hdiv : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)
    have hsub : Tendsto (fun n : ℕ ↦ t * (1 - 1 / ((n : ℝ) + 2))) atTop (𝓝 (t * (1 - 0))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.sub hdiv)
    simpa only [sub_zero, mul_one] using hsub
  have hphi_lim : Tendsto (fun n ↦ φ x (seq n)) atTop (𝓝 (φ x t)) :=
    ((hφ_dist x).continuousWithinAt_Iic t).tendsto.comp hseq_lim
  exact le_of_tendsto hphi_lim (Eventually.of_forall fun n ↦ hlt_step (hseq_pos n) (hseq_lt n))

/-- The limit branch `branchLimit` solves the homogeneous second-order linear functional equation
$G(x) = p \cdot G(x - 1) - q \cdot G(x - 2)$. -/
theorem branchLimit_eq {X : Type*} [AddCommGroup X] [Module ℝ X] {μ : X → ℝ → ℝ}
    (hμ : IsProbabilisticNorm μ TNorm.godel) (hcomp : IsRNComplete μ)
    {p q r s : ℝ} (hroot : r ^ 2 - p * r + q = 0) (hp : r + s = p) (hq : r * s = q)
    (hr0 : r ≠ 0) (hr1 : |r| < 1) {φ : ℝ → ℝ → ℝ}
    (hφ_lim : ∀ t > 0, Tendsto (fun x : ℝ ↦ φ x t) atBot (𝓝 1))
    (hφ_anti : ∀ x t : ℝ, φ (x + 1) t ≤ φ x t) {f : ℝ → X}
    (hf : ∀ x t : ℝ, φ x t ≤ μ (f x - p • f (x - 1) + q • f (x - 2)) t) :
    IsSecondOrderLinearEq p q
      (branchLimit hμ hcomp hp hq hr0 hr1 hφ_lim hφ_anti hf) := by
  let G := branchLimit hμ hcomp hp hq hr0 hr1 hφ_lim hφ_anti hf
  have hstep : ∀ y : ℝ, G y = r • G (y - 1) := fun y ↦
    limit_eq_smul_of_shift hμ r
      (isRNConvergent_branchLimit hμ hcomp hp hq hr0 hr1 hφ_lim hφ_anti hf y)
      (isRNConvergent_branchLimit hμ hcomp hp hq hr0 hr1 hφ_lim hφ_anti hf (y - 1))
      (fun n ↦ branchSeq_succ r s f n y)
  rw [isSecondOrderLinearEq_iff]
  intro x
  have hx : G x = r • G (x - 1) := hstep x
  have hx1 : G (x - 1) = r • G (x - 2) := by
    convert hstep (x - 1) using 2
    ring
  have hcoeff : p * r - q = r ^ 2 := by linarith
  calc
    G x = r • (r • G (x - 2)) := by rw [hx, hx1]
    _ = r ^ 2 • G (x - 2) := by rw [← mul_smul, ← sq]
    _ = (p * r - q) • G (x - 2) := by rw [hcoeff]
    _ = p • (r • G (x - 2)) - q • G (x - 2) := by rw [sub_smul, mul_smul]
    _ = p • G (x - 1) - q • G (x - 2) := by rw [← hx1]

end RootBranch

/-! ### Hyers–Ulam Stability and Uniqueness -/

/-- Hyers–Ulam stability of the second-order linear functional equation
$F(x) = p \cdot F(x - 1) - q \cdot F(x - 2)$ in a complete random normed space $(X, \mu, T_M)$. -/
theorem theorem_2_1 {X : Type*} [AddCommGroup X] [Module ℝ X] {μ : X → ℝ → ℝ}
    (hμ : IsProbabilisticNorm μ TNorm.godel) (hcomp : IsRNComplete μ)
    {p q α β : ℝ} (hα : α ^ 2 - p * α + q = 0) (hβ : β ^ 2 - p * β + q = 0)
    (hαβ : α ≠ β) (hβ_pos : 0 < |β|) (hβα : |β| < |α|) (hα_lt : |α| < 1)
    {φ : ℝ → ℝ → ℝ} (hφ_dist : ∀ x : ℝ, IsPosDistFun (φ x))
    (hφ_lim : ∀ t > 0, Tendsto (fun x : ℝ ↦ φ x t) atBot (𝓝 1))
    (hφ_anti : ∀ x t : ℝ, φ (x + 1) t ≤ φ x t) {f : ℝ → X}
    (hf : ∀ x t : ℝ, φ x t ≤ μ (f x - p • f (x - 1) + q • f (x - 2)) t) :
    ∃ F : ℝ → X, IsSecondOrderLinearEq p q F ∧
      ∀ x t : ℝ, 0 < t → φ x (gamma α β * t) ≤ μ (f x - F x) t := by
  rcases vieta_of_roots hα hβ hαβ with ⟨hp, hq⟩
  have hp' : β + α = p := by linarith
  have hq' : β * α = q := by linarith
  have hα_pos : 0 < |α| := hβ_pos.trans hβα
  have hβ_lt : |β| < 1 := hβα.trans hα_lt
  have hα0 : α ≠ 0 := abs_pos.mp hα_pos
  have hβ0 : β ≠ 0 := abs_pos.mp hβ_pos
  let G := branchLimit hμ hcomp hp hq hα0 hα_lt hφ_lim hφ_anti hf
  let H := branchLimit hμ hcomp hp' hq' hβ0 hβ_lt hφ_lim hφ_anti hf
  have hG_eq : ∀ x, G x = p • G (x - 1) - q • G (x - 2) :=
    (isSecondOrderLinearEq_iff p q).mp
      (branchLimit_eq hμ hcomp hα hp hq hα0 hα_lt hφ_lim hφ_anti hf)
  have hH_eq : ∀ x, H x = p • H (x - 1) - q • H (x - 2) :=
    (isSecondOrderLinearEq_iff p q).mp
      (branchLimit_eq hμ hcomp hβ hp' hq' hβ0 hβ_lt hφ_lim hφ_anti hf)
  have hG_bd : ∀ x t, 0 < t → φ x t ≤ μ (f x - β • f (x - 1) - G x) (t / (1 - |α|)) :=
    fun x {t} ht ↦ branchLimit_approx_bound hμ hcomp hp hq hα0 hα_lt hφ_dist hφ_lim hφ_anti hf x ht
  have hH_bd : ∀ x t, 0 < t → φ x t ≤ μ (f x - α • f (x - 1) - H x) (t / (1 - |β|)) :=
    fun x {t} ht ↦
      branchLimit_approx_bound hμ hcomp hp' hq' hβ0 hβ_lt hφ_dist hφ_lim hφ_anti hf x ht
  let F : ℝ → X := fun x ↦ (α / (α - β)) • G x - (β / (α - β)) • H x
  refine ⟨F, ?_, ?_⟩
  · rw [isSecondOrderLinearEq_iff]
    intro x
    dsimp only [F]
    rw [hG_eq x, hH_eq x]
    simp only [smul_sub, smul_smul]
    module
  · intro x t ht
    have hdiff : f x - F x = (α / (α - β)) • (f x - β • f (x - 1) - G x) +
        (-(β / (α - β))) • (f x - α • f (x - 1) - H x) := by
      have hne : α - β ≠ 0 := sub_ne_zero.mpr hαβ
      have h1 : α / (α - β) - β / (α - β) = 1 := by field_simp [hne]
      have h2 : α / (α - β) * β = β / (α - β) * α := by field_simp [hne]
      dsimp only [F]
      simp only [smul_sub, smul_smul, neg_smul]
      calc
        f x - ((α / (α - β)) • G x - (β / (α - β)) • H x)
          = (1 : ℝ) • f x - (α / (α - β)) • G x + (β / (α - β)) • H x := by
            rw [one_smul]; abel
        _ = (α / (α - β) - β / (α - β)) • f x -
              ((α / (α - β) * β) • f (x - 1) - (β / (α - β) * α) • f (x - 1)) -
              (α / (α - β)) • G x + (β / (α - β)) • H x := by
            rw [h1, h2, sub_self, sub_zero]
        _ = ((α / (α - β)) • f x - (α / (α - β) * β) • f (x - 1) - (α / (α - β)) • G x) +
              -((β / (α - β)) • f x - (β / (α - β) * α) • f (x - 1) - (β / (α - β)) • H x) := by
            rw [sub_smul]; abel
        _ = (α / (α - β)) • f x - (α / (α - β) * β) • f (x - 1) - (α / (α - β)) • G x +
              (-((β / (α - β)) • f x) - (-(β / (α - β)) * α) • f (x - 1) -
                -((β / (α - β)) • H x)) := by
            rw [neg_mul, neg_smul]; abel
    set u : ℝ := gamma α β * t
    have hγ_pos : 0 < gamma α β := gamma_pos hαβ hα_pos hα_lt hβ_pos hβ_lt
    have hu_pos : 0 < u := mul_pos hγ_pos ht
    have hden1 : 0 < |α - β| * (1 - |α|) :=
      mul_pos (abs_pos.mpr (sub_ne_zero.mpr hαβ)) (sub_pos.mpr hα_lt)
    have hden2 : 0 < |α - β| * (1 - |β|) :=
      mul_pos (abs_pos.mpr (sub_ne_zero.mpr hαβ)) (sub_pos.mpr hβ_lt)
    set s₁ : ℝ := |α| * u / (|α - β| * (1 - |α|))
    set s₂ : ℝ := |β| * u / (|α - β| * (1 - |β|))
    have hs₁_pos : 0 < s₁ := div_pos (mul_pos hα_pos hu_pos) hden1
    have hs₂_pos : 0 < s₂ := div_pos (mul_pos hβ_pos hu_pos) hden2
    have hs_sum : s₁ + s₂ = t := by
      dsimp only [s₁, s₂, u]
      rw [inv_gamma_eq hαβ hα_pos hα_lt hβ_pos hβ_lt (gamma α β * t),
        mul_div_cancel_left₀ t hγ_pos.ne']
    have htri := hμ.triangle_add ((α / (α - β)) • (f x - β • f (x - 1) - G x))
      ((-(β / (α - β))) • (f x - α • f (x - 1) - H x)) hs₁_pos.le hs₂_pos.le
    rw [TNorm.coe_godel, IsProbDistFun.coe_unitVal, IsProbDistFun.coe_unitVal,
      ← hdiff, hs_sum] at htri
    have hc1 : α / (α - β) ≠ 0 := div_ne_zero hα0 (sub_ne_zero.mpr hαβ)
    have hc2 : -(β / (α - β)) ≠ 0 := neg_ne_zero.mpr (div_ne_zero hβ0 (sub_ne_zero.mpr hαβ))
    rw [hμ.smul_apply _ hc1 _ hs₁_pos, hμ.smul_apply _ hc2 _ hs₂_pos] at htri
    have harg1 : s₁ / |α / (α - β)| = u / (1 - |α|) := by
      dsimp only [s₁]
      rw [abs_div]
      have ha1 : |α| ≠ 0 := hα_pos.ne'
      have hab1 : |α - β| ≠ 0 := (abs_pos.mpr (sub_ne_zero.mpr hαβ)).ne'
      have h1a : 1 - |α| ≠ 0 := (sub_pos.mpr hα_lt).ne'
      field_simp [ha1, hab1, h1a]
    have harg2 : s₂ / |-(β / (α - β))| = u / (1 - |β|) := by
      dsimp only [s₂]
      rw [abs_neg, abs_div]
      have hb1 : |β| ≠ 0 := hβ_pos.ne'
      have hab1 : |α - β| ≠ 0 := (abs_pos.mpr (sub_ne_zero.mpr hαβ)).ne'
      have h1b : 1 - |β| ≠ 0 := (sub_pos.mpr hβ_lt).ne'
      field_simp [hb1, hab1, h1b]
    rw [harg1, harg2] at htri
    exact le_min (hG_bd x u hu_pos) (hH_bd x u hu_pos) |>.trans htri

private lemma iterate_first_order {X : Type*} [AddCommGroup X] [Module ℝ X] (r : ℝ)
    (W : ℝ → X) (hW : ∀ x : ℝ, W x = r • W (x - 1)) :
    ∀ n : ℕ, ∀ x : ℝ, W x = r ^ n • W (x - n) := by
  intro n
  induction n with
  | zero => intro x; simp
  | succ n ih =>
    intro x
    have hstep := ih x
    rw [hW (x - n)] at hstep
    push_cast
    have hsub : x - (n : ℝ) - 1 = x - ((n : ℝ) + 1) := by ring
    rw [hsub, ← mul_smul, ← pow_succ] at hstep
    exact hstep

private lemma eq_zero_of_shrink_bound {X : Type*} [AddCommGroup X] [Module ℝ X] {μ : X → ℝ → ℝ}
    (hμ : IsProbabilisticNorm μ TNorm.godel) {r s : ℝ} (hr0 : r ≠ 0) (hr1 : |r| < 1)
    (hs : 0 < s) {φ : ℝ → ℝ → ℝ} (hφ_lim : ∀ t > 0, Tendsto (fun x : ℝ ↦ φ x t) atBot (𝓝 1))
    {W : ℝ → X} (hW : ∀ x : ℝ, W x = r • W (x - 1))
    (hbd : ∀ y : ℝ, φ y 1 ≤ μ (W y) s) (x : ℝ) :
    W x = 0 := by
  refine (hμ.forall_pos_eq_one_iff (W x)).mp fun ε hε ↦ ?_
  refine le_antisymm (hμ.le_one (W x) ε) ?_
  refine le_of_forall_pos_le_add fun lam hlam ↦ ?_
  have h1lam : 1 - lam < (1 : ℝ) := by linarith
  have hev_phi : ∀ᶠ y in atBot, 1 - lam < φ y 1 :=
    (hφ_lim 1 one_pos) (IsOpen.mem_nhds isOpen_Ioi h1lam)
  rcases eventually_atBot.mp hev_phi with ⟨Y, hY⟩
  have hpow_lim : Tendsto (fun n : ℕ ↦ |r| ^ n * s) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg r) hr1).mul_const s
  rcases eventually_atTop.mp (hpow_lim (IsOpen.mem_nhds isOpen_Iio hε)) with ⟨N₁, hN₁⟩
  rcases exists_nat_ge (x - Y) with ⟨N₂, hN₂⟩
  set N : ℕ := max N₁ N₂
  have hN_pow : |r| ^ N * s < ε := hN₁ N (le_max_left _ _)
  have hN_pos : 0 < |r| ^ N * s := mul_pos (pow_pos (abs_pos.mpr hr0) N) hs
  have hxy : x - (N : ℝ) ≤ Y := by
    have hN₂_le : (N₂ : ℝ) ≤ N := Nat.cast_le.mpr (le_max_right _ _)
    linarith
  have hphi := hY (x - N) hxy
  have hW_eq := iterate_first_order r W hW N x
  have hscale : μ (W x) (|r| ^ N * s) = μ (W (x - N)) s := by
    conv_lhs => rw [hW_eq]
    rw [hμ.smul_apply (r ^ N) (pow_ne_zero N hr0) _ hN_pos, abs_pow,
      mul_div_cancel_left₀ s (pow_ne_zero N (abs_pos.mpr hr0).ne')]
  have hle : 1 - lam ≤ μ (W x) ε := by
    calc
      1 - lam ≤ φ (x - N) 1 := hphi.le
      _ ≤ μ (W (x - N)) s := hbd (x - N)
      _ = μ (W x) (|r| ^ N * s) := hscale.symm
      _ ≤ μ (W x) ε := hμ.monotone (W x) hN_pow.le
  linarith

/-- Uniqueness of the approximating exact solution under $0 < |\beta| < |\alpha| < 1$. -/
theorem theorem_2_1_unique {X : Type*} [AddCommGroup X] [Module ℝ X] {μ : X → ℝ → ℝ}
    (hμ : IsProbabilisticNorm μ TNorm.godel)
    {p q α β : ℝ} (hα : α ^ 2 - p * α + q = 0) (hβ : β ^ 2 - p * β + q = 0)
    (hαβ : α ≠ β) (hβ_pos : 0 < |β|) (hβα : |β| < |α|) (hα_lt : |α| < 1)
    {φ : ℝ → ℝ → ℝ} (hφ_lim : ∀ t > 0, Tendsto (fun x : ℝ ↦ φ x t) atBot (𝓝 1))
    (hφ_anti : ∀ x t : ℝ, φ (x + 1) t ≤ φ x t) {f F₁ F₂ : ℝ → X}
    (hF₁_eq : IsSecondOrderLinearEq p q F₁) (hF₂_eq : IsSecondOrderLinearEq p q F₂)
    (hF₁_bd : ∀ x t : ℝ, 0 < t → φ x (gamma α β * t) ≤ μ (f x - F₁ x) t)
    (hF₂_bd : ∀ x t : ℝ, 0 < t → φ x (gamma α β * t) ≤ μ (f x - F₂ x) t) :
    F₁ = F₂ := by
  rcases vieta_of_roots hα hβ hαβ with ⟨hp, hq⟩
  have hα_pos : 0 < |α| := hβ_pos.trans hβα
  have hβ_lt : |β| < 1 := hβα.trans hα_lt
  have hα0 : α ≠ 0 := abs_pos.mp hα_pos
  have hβ0 : β ≠ 0 := abs_pos.mp hβ_pos
  have hγ_pos : 0 < gamma α β := gamma_pos hαβ hα_pos hα_lt hβ_pos hβ_lt
  let D : ℝ → X := fun x ↦ F₁ x - F₂ x
  have hD_eq : ∀ x : ℝ, D x = p • D (x - 1) - q • D (x - 2) := fun x ↦ by
    dsimp only [D]
    rw [(isSecondOrderLinearEq_iff p q).mp hF₁_eq x,
      (isSecondOrderLinearEq_iff p q).mp hF₂_eq x]
    module
  let r₀ : ℝ := 1 / gamma α β
  have hr₀_pos : 0 < r₀ := one_div_pos.mpr hγ_pos
  have hD_bd : ∀ y : ℝ, φ y 1 ≤ μ (D y) (2 * r₀) := fun y ↦ by
    have h1 := hF₁_bd y r₀ hr₀_pos
    have h2 := hF₂_bd y r₀ hr₀_pos
    have hγr₀ : gamma α β * r₀ = 1 := mul_one_div_cancel hγ_pos.ne'
    rw [hγr₀] at h1 h2
    have h1' : φ y 1 ≤ μ (F₁ y - f y) r₀ := by
      rwa [hμ.sub_comm (F₁ y) (f y)]
    have htri := hμ.triangle_add (F₁ y - f y) (f y - F₂ y) hr₀_pos.le hr₀_pos.le
    rw [TNorm.coe_godel, IsProbDistFun.coe_unitVal, IsProbDistFun.coe_unitVal] at htri
    have hvec : (F₁ y - f y) + (f y - F₂ y) = D y := by dsimp only [D]; abel
    have hrad : r₀ + r₀ = 2 * r₀ := by ring
    rw [hvec, hrad] at htri
    exact le_min h1' h2 |>.trans htri
  let W : ℝ → X := fun x ↦ D x - β • D (x - 1)
  have hW_step : ∀ x : ℝ, W x = α • W (x - 1) := fun x ↦ by
    dsimp only [W]
    rw [hD_eq x, ← hp, ← hq]
    have hsub : (x - 1) - 1 = x - 2 := by ring
    rw [hsub]
    module
  have hW_bd : ∀ y : ℝ, φ y 1 ≤ μ (W y) (2 * r₀ + 2 * |β| * r₀) := fun y ↦ by
    have hs1_pos : 0 < 2 * r₀ := by positivity
    have hs2_pos : 0 < 2 * |β| * r₀ := by positivity
    have h1 : φ y 1 ≤ μ (D y) (2 * r₀) := hD_bd y
    have h2 : φ y 1 ≤ μ (-(β • D (y - 1))) (2 * |β| * r₀) := by
      rw [hμ.neg_apply, hμ.smul_apply β hβ0 _ hs2_pos]
      have harg : 2 * |β| * r₀ / |β| = 2 * r₀ := by
        field_simp [hβ_pos.ne']
      rw [harg]
      have hsub1 : (y - 1) + 1 = y := by ring
      exact (hsub1 ▸ hφ_anti (y - 1) 1).trans (hD_bd (y - 1))
    have htri := hμ.triangle_add (D y) (-(β • D (y - 1))) hs1_pos.le hs2_pos.le
    rw [TNorm.coe_godel, IsProbDistFun.coe_unitVal, IsProbDistFun.coe_unitVal] at htri
    have hvec : D y + -(β • D (y - 1)) = W y := by dsimp only [W]; abel
    rw [hvec] at htri
    exact le_min h1 h2 |>.trans htri
  have hW_zero : ∀ x : ℝ, W x = 0 :=
    eq_zero_of_shrink_bound hμ hα0 hα_lt (by positivity) hφ_lim hW_step hW_bd
  have hD_step : ∀ x : ℝ, D x = β • D (x - 1) := fun x ↦ sub_eq_zero.mp (hW_zero x)
  have hD_zero : ∀ x : ℝ, D x = 0 :=
    eq_zero_of_shrink_bound hμ hβ0 hβ_lt (by positivity) hφ_lim hD_step hD_bd
  ext x
  exact sub_eq_zero.mp (hD_zero x)

/-! ### Completeness of `normProbNorm ℝ` and Joint Non-Vacuity -/

/-- The canonical standard real RN-space `(ℝ, normProbNorm ℝ, TNorm.godel)` is complete. -/
theorem isRNComplete_normProbNorm_real : IsRNComplete (normProbNorm ℝ) := by
  rw [isRNComplete_iff]
  intro u hu
  rw [isRNCauchy_iff] at hu
  have hcauchy : CauchySeq u := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    rcases hu 1 one_pos (ε / (ε + 1)) (div_pos hε (by linarith)) with ⟨N, hN⟩
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rcases le_total m n with hmn | hnm
    · have hlt := hN m n hm hmn
      have hlam : ε / (ε + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      have hbd := (one_sub_lt_normProbNorm_iff one_pos hlam).mp hlt
      have heq : (ε / (ε + 1)) * 1 / (1 - ε / (ε + 1)) = ε := by
        field_simp [(by linarith : ε + 1 ≠ 0)]
        ring
      rw [heq, Real.norm_eq_abs, abs_sub_comm] at hbd
      simpa only [Real.dist_eq] using hbd
    · have hlt := hN n m hn hnm
      have hlam : ε / (ε + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      have hbd := (one_sub_lt_normProbNorm_iff one_pos hlam).mp hlt
      have heq : (ε / (ε + 1)) * 1 / (1 - ε / (ε + 1)) = ε := by
        field_simp [(by linarith : ε + 1 ≠ 0)]
        ring
      rw [heq, Real.norm_eq_abs] at hbd
      simpa only [Real.dist_eq] using hbd
  rcases cauchySeq_tendsto_of_complete hcauchy with ⟨ξ, hξ⟩
  refine ⟨ξ, (isRNConvergent_iff_tendsto_pnsTopology
    (instIsProbabilisticNormNormProbNormGodel ℝ)).mpr ?_⟩
  rwa [pnsTopology_normProbNorm_eq ℝ]

/-- Joint non-vacuity witness showing all hypotheses of `theorem_2_1` are simultaneously
satisfied on the genuine complete RN-space `(ℝ, normProbNorm ℝ, TNorm.godel)` with
$p = 3/4, q = 1/8, \alpha = 1/2, \beta = 1/4$, $\varphi_x = \mathrm{normalShiftDist}\,x$,
and $f = 0$. -/
theorem nonvacuity_theorem_2_1 :
    ∃ (X : Type) (_ : AddCommGroup X) (_ : Module ℝ X) (μ : X → ℝ → ℝ)
      (p q α β : ℝ) (φ : ℝ → ℝ → ℝ) (f : ℝ → X),
      IsProbabilisticNorm μ TNorm.godel ∧ IsRNComplete μ ∧
      α ^ 2 - p * α + q = 0 ∧ β ^ 2 - p * β + q = 0 ∧ α ≠ β ∧
      0 < |β| ∧ |β| < |α| ∧ |α| < 1 ∧
      (∀ x : ℝ, IsPosDistFun (φ x)) ∧
      (∀ t > 0, Tendsto (fun x : ℝ ↦ φ x t) atBot (𝓝 1)) ∧
      (∀ x t : ℝ, φ (x + 1) t ≤ φ x t) ∧
      (∀ x t : ℝ, φ x t ≤ μ (f x - p • f (x - 1) + q • f (x - 2)) t) := by
  refine ⟨ℝ, inferInstance, inferInstance, normProbNorm ℝ, 3 / 4, 1 / 8, 1 / 2, 1 / 4,
    normalShiftDist, fun _ ↦ 0,
    instIsProbabilisticNormNormProbNormGodel ℝ, isRNComplete_normProbNorm_real,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    isPosDistFun_normalShiftDist, (fun _ ht ↦ tendsto_normalShiftDist_atBot ht),
    antitone_normalShiftDist, fun x t ↦ ?_⟩
  simp only [smul_zero, sub_self, add_zero]
  by_cases ht : t ≤ 0
  · rw [(isPosDistFun_normalShiftDist x).eq_zero_of_nonpos ht, normProbNorm_of_nonpos 0 ht]
  · rw [normProbNorm_of_pos 0 (lt_of_not_ge ht), norm_zero, add_zero,
      div_self (lt_of_not_ge ht).ne']
    exact (isPosDistFun_normalShiftDist x).le_one t

end Papers.arxiv_1911_06035
