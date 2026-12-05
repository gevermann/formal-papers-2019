module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vishesh Jain, "Quantitative invertibility of random matrices: a combinatorial perspective",
arXiv:1908.11255v3 (2021-09-03), https://arxiv.org/abs/1908.11255, published in Discrete Analysis
2021:10 (doi:10.19086/da.27994, published 2021-09-06). Original paper copyright (c) 2019-2021
Vishesh Jain, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_1908_11255.FourierDiscretization
public import Papers.arxiv_1908_11255.SupportBounds

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Set.Card
import Mathlib.FieldTheory.Finite.Basic

/-!
# Counting Theorem for Inverse Littlewood–Offord over Good Complex Laws

Proves Theorem 1.3 of Vishesh Jain,
*Quantitative invertibility of random matrices: a combinatorial perspective* (`arXiv:1908.11255v3`):
for any `Cξ`-good complex probability law `μ` and threshold `ρ ∈ (0, 1)` above
`C * max (exp (-s / k)) (s ^ (-k / 4))`, the mod-`p` image of `latticeLevelSet n μ ρ` has
cardinality at most `(5 * n * p ^ 2 / s) ^ s + (C * ρ⁻¹ / √(s / k)) ^ n`.

## Main declarations

* `zmodReMul`, `zmodReMul_def`:
  bilinear pairing `(x₁, x₂), (r₁, r₂) ↦ x₁ r₁ - x₂ r₂` over `ZMod p`.
* `counting_continuous`: Theorem 1.3.

## Source correspondence

Corresponds to `main.tex` (`arXiv:1908.11255v3`):
- Theorem 1.3 and Section 5 (Steps 4–6):
  `zmodReMul`, `counting_continuous`.

## Formalization notes

In Step 4, the average of `‖Re(v_i r) / p‖_{ℝ/ℤ} ^ 2` over `r ∈ 𝔽_p + i𝔽_p` uses the
symmetric pairs `±r'` so the missing factor of `2` in the source display gives the true lower bound
`(p^2 - 1) * |I| / 12 > |I| * p^2 / 15` for odd primes `p ≥ 3`; Steps 2–3 use single differencing
so `|I| - 160 * Cξ * M > 0` holds cleanly across the full range `k ≥ 1000 * Cξ`.
-/

public section
noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Pointwise Topology BigOperators

namespace Papers.arxiv_1908_11255

open ProbabilityTheory

/-! ### 1. Modular real-part pairing and additive character on `ZMod p` -/

section ModularCharacter

/-- The real-part modular pairing `Re((x₁ + i x₂)(r₁ + i r₂)) = x₁ r₁ - x₂ r₂` on
`ZMod p × ZMod p`. -/
def zmodReMul {p : ℕ} (x r : ZMod p × ZMod p) : ZMod p :=
  x.1 * r.1 - x.2 * r.2

/-- Definitional expansion of `zmodReMul`. -/
theorem zmodReMul_def {p : ℕ} (x r : ZMod p × ZMod p) :
    zmodReMul x r = x.1 * r.1 - x.2 * r.2 := by
  rfl

private lemma zmodReMul_add_right {p : ℕ} (x r₁ r₂ : ZMod p × ZMod p) :
    zmodReMul x (r₁ + r₂) = zmodReMul x r₁ + zmodReMul x r₂ := by
  simp only [zmodReMul_def, Prod.fst_add, Prod.snd_add]
  ring

private lemma zmodReMul_add_left {p : ℕ} (x₁ x₂ r : ZMod p × ZMod p) :
    zmodReMul (x₁ + x₂) r = zmodReMul x₁ r + zmodReMul x₂ r := by
  simp only [zmodReMul_def, Prod.fst_add, Prod.snd_add]
  ring

private lemma zmodReMul_neg_left {p : ℕ} (x r : ZMod p × ZMod p) :
    zmodReMul (-x) r = -zmodReMul x r := by
  simp only [zmodReMul_def, Prod.fst_neg, Prod.snd_neg]
  ring

private lemma zmodReMul_zero_left {p : ℕ} (r : ZMod p × ZMod p) :
    zmodReMul 0 r = 0 := by
  simp [zmodReMul_def]

private lemma zmodReMul_zero_right {p : ℕ} (x : ZMod p × ZMod p) :
    zmodReMul x 0 = 0 := by
  simp [zmodReMul_def]

private lemma zmodReMul_modPrime {p : ℕ} [NeZero p] {v : ℤ × ℤ} {d : ℤ × ℤ} :
    torusDist ((((zmodReMul (((v.1 : ZMod p), (v.2 : ZMod p)) : ZMod p × ZMod p)
      ((d.1 : ZMod p), (d.2 : ZMod p))).val : ℕ) : ℝ) / (p : ℝ)) =
      torusDist (gaussianIntToComplex v *
        (((d.1 : ℝ) / (p : ℝ) : ℝ) + ((d.2 : ℝ) / (p : ℝ) : ℝ) * Complex.I)).re := by
  have hp_pos : 0 < (p : ℝ) := Nat.cast_pos.mpr (NeZero.pos p)
  let m : ℤ := v.1 * d.1 - v.2 * d.2
  have hcast_zmod :
      zmodReMul ((v.1 : ZMod p), (v.2 : ZMod p)) ((d.1 : ZMod p), (d.2 : ZMod p)) =
        (m : ZMod p) := by
    simp only [zmodReMul_def, m, Int.cast_sub, Int.cast_mul]
  have hzmod_dvd : (p : ℤ) ∣ (((m : ZMod p).val : ℤ) - m) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp
  rcases hzmod_dvd with ⟨q, hq⟩
  have hre :
      (gaussianIntToComplex v *
        (((d.1 : ℝ) / (p : ℝ) : ℝ) + ((d.2 : ℝ) / (p : ℝ) : ℝ) * Complex.I)).re =
        (m : ℝ) / (p : ℝ) := by
    simp only [gaussianIntToComplex_def, Complex.mul_re, Complex.add_re, Complex.ofReal_re,
      Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.add_im,
      Complex.intCast_re, Complex.intCast_im, m]
    push_cast
    ring
  have hdiff :
      (((m : ZMod p).val : ℕ) : ℝ) / (p : ℝ) = (m : ℝ) / (p : ℝ) + (q : ℝ) := by
    have hqR : (((m : ZMod p).val : ℕ) : ℝ) - (m : ℝ) = (p : ℝ) * (q : ℝ) := by
      exact_mod_cast hq
    field_simp [hp_pos.ne']
    linarith
  rw [hcast_zmod, hre, hdiff, torusDist_add_int]

private def eChar (p : ℕ) (z : ZMod p) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((z.val : ℕ) : ℂ) / (p : ℂ))

private lemma cexp_two_pi_I_mul_int (q : ℤ) :
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (q : ℂ)) = 1 := by
  rw [mul_comm (2 * (Real.pi : ℂ) * Complex.I) (q : ℂ), ← mul_assoc]
  simpa [mul_assoc] using Complex.exp_int_mul_two_pi_mul_I q

private lemma eChar_eq_cexp_int {p : ℕ} [NeZero p] (m : ℤ) :
    eChar p (m : ZMod p) = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) / (p : ℂ)) := by
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hdvd : (p : ℤ) ∣ (((m : ZMod p).val : ℤ) - m) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp
  rcases hdvd with ⟨q, hq⟩
  have hval : (((m : ZMod p).val : ℕ) : ℂ) = (m : ℂ) + (p : ℂ) * (q : ℂ) := by
    have hqZ : (((m : ZMod p).val : ℕ) : ℤ) = m + (p : ℤ) * q := by linarith
    exact_mod_cast hqZ
  dsimp only [eChar]
  rw [hval, show 2 * (Real.pi : ℂ) * Complex.I * ((m : ℂ) + (p : ℂ) * (q : ℂ)) / (p : ℂ) =
      2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) / (p : ℂ) +
        2 * (Real.pi : ℂ) * Complex.I * (q : ℂ) by field_simp [hp_ne],
    Complex.exp_add, cexp_two_pi_I_mul_int, mul_one]

private lemma eChar_zero {p : ℕ} : eChar p 0 = 1 := by
  simp [eChar]

private lemma eChar_add {p : ℕ} [NeZero p] (x y : ZMod p) :
    eChar p (x + y) = eChar p x * eChar p y := by
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hxZ : ((x.val : ℤ) : ZMod p) = x := by rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have hyZ : ((y.val : ℤ) : ZMod p) = y := by rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have hxy : x + y = (((x.val : ℤ) + (y.val : ℤ) : ℤ) : ZMod p) := by
    rw [Int.cast_add, hxZ, hyZ]
  rw [hxy, eChar_eq_cexp_int]
  conv_rhs => rw [← hxZ, eChar_eq_cexp_int, ← hyZ, eChar_eq_cexp_int, ← Complex.exp_add]
  congr 1
  push_cast
  field_simp [hp_ne]

private lemma eChar_neg {p : ℕ} [NeZero p] (x : ZMod p) :
    eChar p (-x) = (eChar p x)⁻¹ := by
  have h : eChar p x * eChar p (-x) = 1 := by
    rw [← eChar_add, add_neg_cancel, eChar_zero]
  exact eq_inv_of_mul_eq_one_right h

private lemma eChar_add_neg {p : ℕ} [NeZero p] (x : ZMod p) :
    eChar p x + eChar p (-x) =
      ((2 * Real.cos (2 * Real.pi * (x.val : ℝ) / (p : ℝ)) : ℝ) : ℂ) := by
  have harg :
      2 * (Real.pi : ℂ) * Complex.I * ((x.val : ℕ) : ℂ) / (p : ℂ) =
        ((2 * Real.pi * (x.val : ℝ) / (p : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  have hneg : eChar p (-x) =
      Complex.exp (((-(2 * Real.pi * (x.val : ℝ) / (p : ℝ)) : ℝ) : ℂ) * Complex.I) := by
    rw [eChar_neg]
    dsimp only [eChar]
    rw [harg, ← Complex.exp_neg]
    congr 1
    push_cast
    ring
  rw [hneg]
  dsimp only [eChar]
  rw [harg, Complex.exp_mul_I, Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg,
    Complex.sin_neg]
  push_cast
  ring

private lemma eChar_eq_pow {p : ℕ} (j : ℕ) (hj : j < p) :
    eChar p (j : ZMod p) = Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (p : ℂ)) ^ j := by
  dsimp only [eChar]
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hj, ← Complex.exp_nat_mul]
  congr 1
  ring

private lemma sum_eChar_mul {p : ℕ} [Fact p.Prime] (w : ZMod p) :
    ∑ r : ZMod p, eChar p (w * r) = if w = 0 then (p : ℂ) else 0 := by
  split_ifs with hw
  · subst hw
    simp [eChar_zero]
  · have hbij : ∑ r : ZMod p, eChar p (w * r) = ∑ z : ZMod p, eChar p z :=
      Equiv.sum_comp (Equiv.mulLeft₀ w hw) (eChar p)
    rw [hbij]
    have hrange : ∑ z : ZMod p, eChar p z = ∑ j ∈ Finset.range p, eChar p (j : ZMod p) := by
      refine Finset.sum_bij (fun z _ ↦ z.val) (fun z _ ↦ Finset.mem_range.mpr (ZMod.val_lt z))
        (fun _ _ _ _ h ↦ ZMod.val_injective p h)
        (fun j hj ↦ ⟨(j : ZMod p), Finset.mem_univ _, by
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp hj)]⟩)
        (fun z _ ↦ by simp)
    rw [hrange]
    let ζ : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (p : ℂ))
    have hsum_eq : ∑ j ∈ Finset.range p, eChar p (j : ZMod p) = ∑ j ∈ Finset.range p, ζ ^ j :=
      Finset.sum_congr rfl fun j hj ↦ eChar_eq_pow j (Finset.mem_range.mp hj)
    rw [hsum_eq]
    have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    have hp_pos : (0 : ℝ) < p := by positivity
    have hζ_ne : ζ ≠ 1 := by
      intro h1
      have hre : ζ.re = 1 := by rw [h1, Complex.one_re]
      have harg : 2 * (Real.pi : ℂ) * Complex.I / (p : ℂ) =
          ((2 * Real.pi / (p : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      have hre_cos : ζ.re = Real.cos (2 * Real.pi / (p : ℝ)) := by
        dsimp only [ζ]
        rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.add_re,
          Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
          Complex.I_im]
        ring
      rw [hre_cos] at hre
      have h0 : 0 < 2 * Real.pi / (p : ℝ) := by positivity
      have hpi : 2 * Real.pi / (p : ℝ) ≤ Real.pi := by
        rw [div_le_iff₀ hp_pos]
        have hp2R : (2 : ℝ) ≤ p := by exact_mod_cast hp2
        nlinarith [Real.pi_pos]
      have hlt : Real.cos (2 * Real.pi / (p : ℝ)) < 1 := by
        rw [← Real.cos_zero]
        exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨h0.le, hpi⟩ h0
      linarith
    have hζp : ζ ^ p = 1 := by
      dsimp only [ζ]
      rw [← Complex.exp_nat_mul]
      have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
      rw [show (p : ℂ) * (2 * (Real.pi : ℂ) * Complex.I / (p : ℂ)) =
        2 * (Real.pi : ℂ) * Complex.I * ((1 : ℤ) : ℂ) by field_simp [hp_ne]; norm_cast]
      exact cexp_two_pi_I_mul_int 1
    rw [geom_sum_eq hζ_ne, hζp, sub_self, zero_div]

private lemma sum_eChar_zmodReMul {p : ℕ} [Fact p.Prime] (w : ZMod p × ZMod p) :
    ∑ r : ZMod p × ZMod p, eChar p (zmodReMul w r) = if w = 0 then (p : ℂ) ^ 2 else 0 := by
  rw [Fintype.sum_prod_type]
  have hsplit : ∀ r₁ r₂ : ZMod p,
      eChar p (zmodReMul w (r₁, r₂)) = eChar p (w.1 * r₁) * eChar p ((-w.2) * r₂) := by
    intro r₁ r₂
    rw [zmodReMul_def, sub_eq_add_neg, eChar_add, neg_mul_eq_neg_mul]
  simp_rw [hsplit, ← Finset.mul_sum, ← Finset.sum_mul, sum_eChar_mul]
  by_cases hw1 : w.1 = 0 <;> by_cases hw2 : w.2 = 0
  · simp [Prod.ext_iff, hw1, hw2, sq]
  · simp [show w ≠ 0 from fun h ↦ hw2 (congrArg Prod.snd h), hw1, neg_ne_zero.mpr hw2]
  · simp [show w ≠ 0 from fun h ↦ hw1 (congrArg Prod.fst h), hw1]
  · simp [show w ≠ 0 from fun h ↦ hw1 (congrArg Prod.fst h), hw1]

end ModularCharacter

/-! ### 2. Step 4: Embedding `P` into `ZMod p × ZMod p` and Halász sumset expansion -/

section Step4

private lemma zmod_intCast_inj_on_box {p : ℕ} (hp : 64 ≤ p) :
    Set.InjOn (fun d : ℤ × ℤ ↦ ((d.1 : ZMod p), (d.2 : ZMod p)))
      {d : ℤ × ℤ | (-(p : ℤ) / 4 - 2 ≤ d.1 ∧ d.1 ≤ (p : ℤ) / 4 + 2) ∧
        (-(p : ℤ) / 4 - 2 ≤ d.2 ∧ d.2 ≤ (p : ℤ) / 4 + 2)} := by
  intro d₁ hd₁ d₂ hd₂ heq
  have hcoord : ∀ a b : ℤ,
      (-(p : ℤ) / 4 - 2 ≤ a ∧ a ≤ (p : ℤ) / 4 + 2) →
      (-(p : ℤ) / 4 - 2 ≤ b ∧ b ≤ (p : ℤ) / 4 + 2) →
      (a : ZMod p) = (b : ZMod p) → a = b := by
    intro a b ha hb hab
    have hdvd : (p : ℤ) ∣ a - b := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp [hab]
    rcases hdvd with ⟨q, hq⟩
    have hpz : (64 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp
    have hlt : |a - b| < (p : ℤ) := by
      rw [abs_lt]
      omega
    have hq0 : q = 0 := by
      by_contra hne
      have h1 : 1 ≤ |q| := Int.one_le_abs hne
      have h2 : (p : ℤ) ≤ |a - b| := by
        rw [hq, abs_mul, abs_of_nonneg (by omega : 0 ≤ (p : ℤ))]
        nlinarith
      omega
    rw [hq0, mul_zero] at hq
    omega
  exact Prod.ext
    (hcoord d₁.1 d₂.1 hd₁.1 hd₂.1 (congrArg Prod.fst heq))
    (hcoord d₁.2 d₂.2 hd₁.2 hd₂.2 (congrArg Prod.snd heq))

private noncomputable def halaszSet {p n : ℕ} [NeZero p] (a : Fin n → ZMod p × ZMod p)
    (I : Finset (Fin n)) (Cξ m : ℝ) : Finset (ZMod p × ZMod p) :=
  Finset.univ.filter fun r ↦
    ∑ i ∈ I, torusDist (((zmodReMul (a i) r).val : ℝ) / (p : ℝ)) ^ 2 ≤ 8 * Cξ * m

private lemma mem_halaszSet {p n : ℕ} [NeZero p] {a : Fin n → ZMod p × ZMod p}
    {I : Finset (Fin n)} {Cξ m : ℝ} {r : ZMod p × ZMod p} :
    r ∈ halaszSet a I Cξ m ↔
      ∑ i ∈ I, torusDist (((zmodReMul (a i) r).val : ℝ) / (p : ℝ)) ^ 2 ≤ 8 * Cξ * m := by
  simp [halaszSet]

private lemma torusDist_zmodReMul_add_le {p : ℕ} [NeZero p] (x r₁ r₂ : ZMod p × ZMod p) :
    torusDist (((zmodReMul x (r₁ + r₂)).val : ℝ) / (p : ℝ)) ≤
      torusDist (((zmodReMul x r₁).val : ℝ) / (p : ℝ)) +
        torusDist (((zmodReMul x r₂).val : ℝ) / (p : ℝ)) := by
  have hp_pos : 0 < (p : ℝ) := Nat.cast_pos.mpr (NeZero.pos p)
  rw [zmodReMul_add_right]
  set u := zmodReMul x r₁
  set v := zmodReMul x r₂
  have hmod : ∃ q : ℤ, (((u + v).val : ℕ) : ℝ) / (p : ℝ) =
      (((u.val : ℕ) : ℝ) / (p : ℝ) + ((v.val : ℕ) : ℝ) / (p : ℝ)) + (q : ℝ) := by
    have hdvd : (p : ℤ) ∣ (((u + v).val : ℤ) - ((u.val : ℤ) + (v.val : ℤ))) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp
    rcases hdvd with ⟨q, hq⟩
    refine ⟨q, ?_⟩
    have hqR : (((u + v).val : ℕ) : ℝ) - (((u.val : ℕ) : ℝ) + ((v.val : ℕ) : ℝ)) =
        (p : ℝ) * (q : ℝ) := by exact_mod_cast hq
    field_simp [hp_pos.ne']
    linarith
  rcases hmod with ⟨q, hq⟩
  rw [hq, torusDist_add_int]
  exact torusDist_add_le _ _

private lemma iterSumset_halaszSet_subset {p n : ℕ} [NeZero p] (a : Fin n → ZMod p × ZMod p)
    (I : Finset (Fin n)) (Cξ m : ℝ) :
    ∀ t : ℕ, iterSumset t (halaszSet a I Cξ m) ⊆ halaszSet a I Cξ ((t : ℝ) ^ 2 * m) := by
  have hbase : ∀ k : ℕ, ∀ r ∈ iterSumset k (halaszSet a I Cξ m),
      ∃ f : Fin k → ZMod p × ZMod p, (∀ j, f j ∈ halaszSet a I Cξ m) ∧ r = ∑ j, f j := by
    intro k
    induction k with
    | zero =>
      intro r hr
      simp only [iterSumset_zero, Finset.mem_singleton] at hr
      subst hr
      exact ⟨Fin.elim0, fun j ↦ Fin.elim0 j, by simp⟩
    | succ k ih =>
      intro r hr
      rw [iterSumset_def, Finset.mem_add] at hr
      rcases hr with ⟨r₁, hr₁, r₂, hr₂, rfl⟩
      obtain ⟨f, hf, rfl⟩ := ih r₁ hr₁
      refine ⟨Fin.snoc f r₂, fun j ↦ ?_, by rw [Fin.sum_univ_castSucc]; simp⟩
      induction j using Fin.lastCases with
      | last => simp [hr₂]
      | cast j => simpa using hf j
  intro t r hr
  obtain ⟨f, hf, rfl⟩ := hbase t r hr
  rw [mem_halaszSet]
  have htri : ∀ (s : Finset (Fin t)) (x : ZMod p × ZMod p),
      torusDist (((zmodReMul x (∑ j ∈ s, f j)).val : ℝ) / (p : ℝ)) ≤
        ∑ j ∈ s, torusDist (((zmodReMul x (f j)).val : ℝ) / (p : ℝ)) := by
    intro s x
    classical
    induction s using Finset.induction_on with
    | empty => simp [zmodReMul_zero_right]
    | insert j s hj ih =>
      rw [Finset.sum_insert hj, Finset.sum_insert hj]
      exact (torusDist_zmodReMul_add_le x (f j) (∑ j' ∈ s, f j')).trans (add_le_add le_rfl ih)
  calc ∑ i ∈ I, torusDist (((zmodReMul (a i) (∑ j, f j)).val : ℝ) / (p : ℝ)) ^ 2
      ≤ ∑ i ∈ I,
          (∑ j : Fin t, torusDist (((zmodReMul (a i) (f j)).val : ℝ) / (p : ℝ))) ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (torusDist_nonneg _) (htri Finset.univ _) 2
    _ ≤ ∑ i ∈ I, (t : ℝ) * ∑ j : Fin t,
          torusDist (((zmodReMul (a i) (f j)).val : ℝ) / (p : ℝ)) ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        simpa using sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin t)))
          (f := fun j ↦ torusDist (((zmodReMul (a i) (f j)).val : ℝ) / (p : ℝ)))
    _ = (t : ℝ) * ∑ j : Fin t, ∑ i ∈ I,
          torusDist (((zmodReMul (a i) (f j)).val : ℝ) / (p : ℝ)) ^ 2 := by
        rw [Finset.sum_comm, Finset.mul_sum]
    _ ≤ (t : ℝ) * ∑ _j : Fin t, (8 * Cξ * m) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ mem_halaszSet.mp (hf j))
          (Nat.cast_nonneg t)
    _ = 8 * Cξ * ((t : ℝ) ^ 2 * m) := by
        simp [Finset.sum_const, nsmul_eq_mul]; ring

private lemma sum_torusDist_zmod_sq_odd {p : ℕ} [Fact p.Prime] (hp_odd : p ≠ 2) (hp : 3 ≤ p) :
    ∑ z : ZMod p, torusDist ((z.val : ℝ) / (p : ℝ)) ^ 2 = ((p : ℝ) ^ 2 - 1) / (12 * (p : ℝ)) := by
  have hp_pos : 0 < p := by omega
  have : NeZero p := ⟨hp_pos.ne'⟩
  have hpR : (0 : ℝ) < (p : ℝ) := by positivity
  let K : ℕ := (p - 1) / 2
  have h2K : 2 * K + 1 = p := by
    rcases (Fact.out : p.Prime).eq_two_or_odd with rfl | hmod
    · exact absurd rfl hp_odd
    · omega
  have hdecomp :
      Finset.univ = (Finset.Icc 1 K).image (fun j : ℕ ↦ (j : ZMod p)) ∪
        ((Finset.Icc 1 K).image (fun j : ℕ ↦ -(j : ZMod p)) ∪ {(0 : ZMod p)}) := by
    ext z
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_image, Finset.mem_Icc,
      Finset.mem_singleton, true_iff]
    have hz_lt : z.val < p := ZMod.val_lt z
    rcases eq_or_ne z.val 0 with hz0 | hzne
    · right; right; exact ZMod.val_injective p (by simpa using hz0)
    · by_cases hle : z.val ≤ K
      · left; exact ⟨z.val, ⟨by omega, hle⟩, by simp⟩
      · right; left
        refine ⟨p - z.val, ⟨by omega, by omega⟩, ?_⟩
        rw [Nat.cast_sub hz_lt.le, ZMod.natCast_self, zero_sub, neg_neg, ZMod.natCast_zmod_val]
  have hdisj1 : Disjoint ((Finset.Icc 1 K).image (fun j : ℕ ↦ (j : ZMod p)))
      ((Finset.Icc 1 K).image (fun j : ℕ ↦ -(j : ZMod p)) ∪ {(0 : ZMod p)}) := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    rcases Finset.mem_image.mp hz1 with ⟨j, hj, rfl⟩
    have hj_bd := Finset.mem_Icc.mp hj
    have hj_val : (j : ZMod p).val = j := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    rcases Finset.mem_union.mp hz2 with hz2' | hz0
    · rcases Finset.mem_image.mp hz2' with ⟨k, hk, hkeq⟩
      have hk_bd := Finset.mem_Icc.mp hk
      have hk_ne : (k : ZMod p) ≠ 0 := fun h0 ↦ by
        have := congrArg ZMod.val h0
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), ZMod.val_zero] at this
        omega
      have hk_val : (-(k : ZMod p)).val = p - k := by
        rw [ZMod.neg_val]
        split_ifs with h0
        · exact absurd h0 hk_ne
        · rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      have heq_val := congrArg ZMod.val hkeq
      rw [hj_val, hk_val] at heq_val
      omega
    · simp only [Finset.mem_singleton] at hz0
      have := congrArg ZMod.val hz0
      rw [hj_val, ZMod.val_zero] at this
      omega
  have hdisj2 : Disjoint ((Finset.Icc 1 K).image (fun j : ℕ ↦ -(j : ZMod p)))
      ({(0 : ZMod p)} : Finset (ZMod p)) := by
    rw [Finset.disjoint_singleton_right]
    intro hz
    rcases Finset.mem_image.mp hz with ⟨k, hk, hkeq⟩
    have hk_bd := Finset.mem_Icc.mp hk
    have := congrArg ZMod.val (neg_eq_zero.mp hkeq)
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), ZMod.val_zero] at this
    omega
  have hinj1 : Set.InjOn (fun j : ℕ ↦ (j : ZMod p)) (Finset.Icc 1 K) := by
    intro j₁ hj₁ j₂ hj₂ h
    have h1 := (Finset.mem_Icc.mp hj₁).2
    have h2 := (Finset.mem_Icc.mp hj₂).2
    have hv := congrArg ZMod.val h
    rwa [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), ZMod.val_natCast,
      Nat.mod_eq_of_lt (by omega)] at hv
  have hinj2 : Set.InjOn (fun j : ℕ ↦ -(j : ZMod p)) (Finset.Icc 1 K) :=
    fun j₁ hj₁ j₂ hj₂ h ↦ hinj1 hj₁ hj₂ (neg_injective h)
  have hterm_pos : ∀ j ∈ Finset.Icc 1 K,
      torusDist ((((j : ZMod p).val : ℕ) : ℝ) / (p : ℝ)) = (j : ℝ) / (p : ℝ) := by
    intro j hj
    have hj_bd := Finset.mem_Icc.mp hj
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    have hle_half : |(j : ℝ) / (p : ℝ)| ≤ 1 / 2 := by
      rw [abs_of_nonneg (by positivity), div_le_iff₀ hpR]
      have h2jR : 2 * (j : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 2 * j ≤ p)
      linarith
    exact (torusDist_eq_abs_of_abs_le_half hle_half).trans (abs_of_nonneg (by positivity))
  have hterm_neg : ∀ j ∈ Finset.Icc 1 K,
      torusDist ((((-(j : ZMod p)).val : ℕ) : ℝ) / (p : ℝ)) = (j : ℝ) / (p : ℝ) := by
    intro j hj
    have hj_bd := Finset.mem_Icc.mp hj
    have hj_ne : (j : ZMod p) ≠ 0 := fun h0 ↦ by
      have := congrArg ZMod.val h0
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), ZMod.val_zero] at this
      omega
    rw [ZMod.neg_val]
    split_ifs with h0
    · exact absurd h0 hj_ne
    · rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      have hsub : (((p - j : ℕ) : ℝ) / (p : ℝ)) = -((j : ℝ) / (p : ℝ)) + ((1 : ℤ) : ℝ) := by
        rw [Nat.cast_sub (by omega : j ≤ p)]; field_simp [hpR.ne']; ring
      rw [hsub, torusDist_add_int, torusDist_neg]
      have hle_half : |(j : ℝ) / (p : ℝ)| ≤ 1 / 2 := by
        rw [abs_of_nonneg (by positivity), div_le_iff₀ hpR]
        have h2jR : 2 * (j : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 2 * j ≤ p)
        linarith
      exact (torusDist_eq_abs_of_abs_le_half hle_half).trans (abs_of_nonneg (by positivity))
  have hsum_sq : 6 * ∑ j ∈ Finset.Icc 1 K, (j : ℝ) ^ 2 =
      (K : ℝ) * ((K : ℝ) + 1) * (2 * (K : ℝ) + 1) := by
    clear hdecomp hdisj1 hdisj2 hinj1 hinj2 hterm_pos hterm_neg h2K hp_odd hp
    induction K with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1), mul_add, ih]
      push_cast
      ring
  have h1 :
      ∑ z : ZMod p, torusDist ((z.val : ℝ) / (p : ℝ)) ^ 2 =
        2 * ∑ j ∈ Finset.Icc 1 K, ((j : ℝ) / (p : ℝ)) ^ 2 := by
    calc ∑ z : ZMod p, torusDist ((z.val : ℝ) / (p : ℝ)) ^ 2
        = ∑ z ∈ (Finset.Icc 1 K).image (fun j : ℕ ↦ (j : ZMod p)) ∪
              ((Finset.Icc 1 K).image (fun j : ℕ ↦ -(j : ZMod p)) ∪ {(0 : ZMod p)}),
            torusDist ((z.val : ℝ) / (p : ℝ)) ^ 2 := by rw [← hdecomp]
      _ = ∑ z ∈ (Finset.Icc 1 K).image (fun j : ℕ ↦ (j : ZMod p)),
              torusDist ((z.val : ℝ) / (p : ℝ)) ^ 2 +
            (∑ z ∈ (Finset.Icc 1 K).image (fun j : ℕ ↦ -(j : ZMod p)),
              torusDist ((z.val : ℝ) / (p : ℝ)) ^ 2 +
              torusDist (((0 : ZMod p).val : ℝ) / (p : ℝ)) ^ 2) := by
          rw [Finset.sum_union hdisj1, Finset.sum_union hdisj2, Finset.sum_singleton]
      _ = ∑ j ∈ Finset.Icc 1 K, ((j : ℝ) / (p : ℝ)) ^ 2 +
            (∑ j ∈ Finset.Icc 1 K, ((j : ℝ) / (p : ℝ)) ^ 2 + 0) := by
          rw [Finset.sum_image hinj1, Finset.sum_image hinj2]
          congr 1
          · exact Finset.sum_congr rfl fun j hj ↦ by rw [hterm_pos j hj]
          · congr 1
            · exact Finset.sum_congr rfl fun j hj ↦ by rw [hterm_neg j hj]
            · simp
      _ = 2 * ∑ j ∈ Finset.Icc 1 K, ((j : ℝ) / (p : ℝ)) ^ 2 := by ring
  rw [h1]
  have hdiv_sq :
      ∑ j ∈ Finset.Icc 1 K, ((j : ℝ) / (p : ℝ)) ^ 2 =
        (∑ j ∈ Finset.Icc 1 K, (j : ℝ) ^ 2) / (p : ℝ) ^ 2 := by
    simp_rw [div_pow, ← Finset.sum_div]
  rw [hdiv_sq]
  have hp_sub : (p : ℝ) ^ 2 - 1 = 4 * (K : ℝ) * ((K : ℝ) + 1) := by
    have hp_eq : (p : ℝ) = 2 * (K : ℝ) + 1 := by exact_mod_cast h2K.symm
    rw [hp_eq]
    ring
  have hp_eq : (p : ℝ) = 2 * (K : ℝ) + 1 := by exact_mod_cast h2K.symm
  field_simp [hpR.ne']
  nlinarith [hsum_sq, hp_sub, hp_eq]

private lemma sum_zmod_prod_torusDist_sq_of_ne_zero {p : ℕ} [Fact p.Prime] (hp_odd : p ≠ 2)
    (hp : 64 ≤ p) {x : ZMod p × ZMod p} (hx : x ≠ 0) :
    (p : ℝ) ^ 2 / 15 <
      ∑ r : ZMod p × ZMod p, torusDist (((zmodReMul x r).val : ℝ) / (p : ℝ)) ^ 2 := by
  have hcard_fiber : ∀ z : ZMod p,
      (Finset.univ.filter fun r : ZMod p × ZMod p ↦ zmodReMul x r = z).card = p := by
    intro z
    have hsplit : x.1 ≠ 0 ∨ x.2 ≠ 0 := by
      by_contra h
      push Not at h
      exact hx (Prod.ext h.1 h.2)
    rcases hsplit with hx1 | hx2
    · refine (Finset.card_bij (fun r _ ↦ r.2) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_).trans
        (by simp)
      · intro r₁ hr₁ r₂ hr₂ heq
        have h1 : zmodReMul x r₁ = z := (Finset.mem_filter.mp hr₁).2
        have h2 : zmodReMul x r₂ = z := (Finset.mem_filter.mp hr₂).2
        have hdiff : x.1 * (r₁.1 - r₂.1) = 0 := by
          have : zmodReMul x r₁ - zmodReMul x r₂ = 0 := by rw [h1, h2, sub_self]
          simp only [zmodReMul_def] at this
          rw [heq] at this
          linear_combination this
        have hr_eq : r₁.1 - r₂.1 = 0 := (mul_eq_zero.mp hdiff).resolve_left hx1
        exact Prod.ext (sub_eq_zero.mp hr_eq) heq
      · intro b _
        refine ⟨(x.1⁻¹ * (z + x.2 * b), b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        simp only [zmodReMul_def]
        rw [← mul_assoc, mul_inv_cancel₀ hx1, one_mul, add_sub_cancel_right]
    · refine (Finset.card_bij (fun r _ ↦ r.1) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_).trans
        (by simp)
      · intro r₁ hr₁ r₂ hr₂ heq
        have h1 : zmodReMul x r₁ = z := (Finset.mem_filter.mp hr₁).2
        have h2 : zmodReMul x r₂ = z := (Finset.mem_filter.mp hr₂).2
        have hdiff : x.2 * (r₁.2 - r₂.2) = 0 := by
          have : zmodReMul x r₁ - zmodReMul x r₂ = 0 := by rw [h1, h2, sub_self]
          simp only [zmodReMul_def] at this
          rw [heq] at this
          linear_combination -this
        have hr_eq : r₁.2 - r₂.2 = 0 := (mul_eq_zero.mp hdiff).resolve_left hx2
        exact Prod.ext heq (sub_eq_zero.mp hr_eq)
      · intro a _
        refine ⟨(a, x.2⁻¹ * (x.1 * a - z)), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        simp only [zmodReMul_def]
        rw [← mul_assoc, mul_inv_cancel₀ hx2, one_mul, sub_sub_cancel]
  have hfib_sum :
      ∑ r : ZMod p × ZMod p, torusDist (((zmodReMul x r).val : ℝ) / (p : ℝ)) ^ 2 =
        (p : ℝ) * ∑ z : ZMod p, torusDist ((z.val : ℝ) / (p : ℝ)) ^ 2 := by
    rw [← Finset.sum_fiberwise Finset.univ (zmodReMul x)
      (fun r ↦ torusDist (((zmodReMul x r).val : ℝ) / (p : ℝ)) ^ 2)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    have heq :
        ∑ r ∈ Finset.univ.filter (fun r : ZMod p × ZMod p ↦ zmodReMul x r = z),
          torusDist (((zmodReMul x r).val : ℝ) / (p : ℝ)) ^ 2 =
        ∑ _r ∈ Finset.univ.filter (fun r : ZMod p × ZMod p ↦ zmodReMul x r = z),
          torusDist ((z.val : ℝ) / (p : ℝ)) ^ 2 :=
      Finset.sum_congr rfl fun r hr ↦ by rw [(Finset.mem_filter.mp hr).2]
    rw [heq, Finset.sum_const, hcard_fiber z, nsmul_eq_mul]
  rw [hfib_sum, sum_torusDist_zmod_sq_odd hp_odd (by omega)]
  have hpR : (64 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  field_simp [hp_pos.ne']
  nlinarith

private lemma halaszSet_card_lt_sq {p n k s M : ℕ} [Fact p.Prime] (hp_odd : p ≠ 2) (hp : 64 ≤ p)
    {Cξ : ℝ} (hCξ : 1 ≤ Cξ) (hkC : 1000 * Cξ ≤ (k : ℝ))
    (hM_le : (M : ℝ) ≤ 2 * (s : ℝ) / (k : ℝ)) (a : Fin n → ZMod p × ZMod p)
    {I : Finset (Fin n)} (hI_sub : I ⊆ supportZMod a) (hsI : s ≤ I.card) (hs : 1 ≤ s) :
    (halaszSet a I Cξ (M : ℝ)).card < p ^ 2 := by
  by_contra hge
  push Not at hge
  have huniv : halaszSet a I Cξ (M : ℝ) = Finset.univ := by
    apply Finset.eq_univ_of_card
    have hcard : Fintype.card (ZMod p × ZMod p) = p ^ 2 := by
      rw [Fintype.card_prod, ZMod.card, ← sq]
    exact le_antisymm (Finset.card_le_univ _) (hcard.symm ▸ hge)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hM_bound : 8 * Cξ * (M : ℝ) ≤ (I.card : ℝ) / 62 := by
    have h1 : Cξ / (k : ℝ) ≤ 1 / 1000 := by
      rw [div_le_div_iff₀ hk_pos (by norm_num)]
      linarith
    have h2 : 8 * Cξ * (M : ℝ) ≤ 8 * Cξ * (2 * (s : ℝ) / (k : ℝ)) := by gcongr
    have h3 : 8 * Cξ * (2 * (s : ℝ) / (k : ℝ)) = 16 * (Cξ / (k : ℝ)) * (s : ℝ) := by ring
    have hsI_R : (s : ℝ) ≤ (I.card : ℝ) := by exact_mod_cast hsI
    nlinarith
  have hsum_upper :
      ∑ r : ZMod p × ZMod p, ∑ i ∈ I,
          torusDist (((zmodReMul (a i) r).val : ℝ) / (p : ℝ)) ^ 2 ≤
        (p : ℝ) ^ 2 * ((I.card : ℝ) / 62) := by
    calc ∑ r : ZMod p × ZMod p, ∑ i ∈ I,
            torusDist (((zmodReMul (a i) r).val : ℝ) / (p : ℝ)) ^ 2
        ≤ ∑ _r : ZMod p × ZMod p, (8 * Cξ * (M : ℝ)) := by
          refine Finset.sum_le_sum fun r _ ↦ ?_
          have hr : r ∈ halaszSet a I Cξ (M : ℝ) := by rw [huniv]; exact Finset.mem_univ r
          exact mem_halaszSet.mp hr
      _ = (p : ℝ) ^ 2 * (8 * Cξ * (M : ℝ)) := by
          simp [Finset.sum_const, Fintype.card_prod, ZMod.card, sq, nsmul_eq_mul]
      _ ≤ (p : ℝ) ^ 2 * ((I.card : ℝ) / 62) := by gcongr
  have hsum_lower :
      (I.card : ℝ) * ((p : ℝ) ^ 2 / 15) <
        ∑ r : ZMod p × ZMod p, ∑ i ∈ I,
          torusDist (((zmodReMul (a i) r).val : ℝ) / (p : ℝ)) ^ 2 := by
    rw [Finset.sum_comm]
    have hI_ne : I.Nonempty := Finset.card_pos.mp (by omega)
    calc (I.card : ℝ) * ((p : ℝ) ^ 2 / 15)
        = ∑ _i ∈ I, ((p : ℝ) ^ 2 / 15) := by simp [nsmul_eq_mul]
      _ < ∑ i ∈ I, ∑ r : ZMod p × ZMod p,
            torusDist (((zmodReMul (a i) r).val : ℝ) / (p : ℝ)) ^ 2 := by
          refine Finset.sum_lt_sum_of_nonempty hI_ne fun i hi ↦ ?_
          exact sum_zmod_prod_torusDist_sq_of_ne_zero hp_odd hp (mem_supportZMod.mp (hI_sub hi))
  have hI_pos : (0 : ℝ) < (I.card : ℝ) := by exact_mod_cast (by omega : 0 < I.card)
  nlinarith

private lemma step4_halaszSet_card_ge {p n k s M m₀ : ℕ} [Fact p.Prime] (hp_odd : p ≠ 2)
    (hp : 64 ≤ p) {Cξ ρ : ℝ} (hCξ : 1 ≤ Cξ) (hρ_pos : 0 < ρ)
    (hkC : 1000 * Cξ ≤ (k : ℝ)) (hM_le : (M : ℝ) ≤ 2 * (s : ℝ) / (k : ℝ))
    (hm₀_ge1 : 1 ≤ m₀) (hm₀_leM : m₀ ≤ M)
    {c₃ : ℝ} (hc₃_pos : 0 < c₃) (hc₃_p : 2 ≤ c₃ * ρ * (p : ℝ))
    (a : Fin n → ZMod p × ZMod p) {I : Finset (Fin n)} (hI_sub : I ⊆ supportZMod a)
    (hsI : s ≤ I.card) (hs : 1 ≤ s)
    (hm₀_card : c₃ * ρ * Real.exp ((m₀ : ℝ) / 8) * (p : ℝ) ^ 2 ≤
      ((halaszSet a I Cξ (m₀ : ℝ)).card : ℝ)) :
    (c₃ / 8) * Real.sqrt (M : ℝ) * ρ * (p : ℝ) ^ 2 ≤
      ((halaszSet a I Cξ (M : ℝ)).card : ℝ) := by
  have hm₀_pos : (0 : ℝ) < (m₀ : ℝ) := by positivity
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  let t : ℕ := Nat.floor (Real.sqrt ((M : ℝ) / (m₀ : ℝ)))
  have hratio_ge1 : 1 ≤ Real.sqrt ((M : ℝ) / (m₀ : ℝ)) := by
    rw [Real.one_le_sqrt, one_le_div hm₀_pos]
    exact_mod_cast hm₀_leM
  have ht_ge1 : 1 ≤ t := Nat.le_floor (by exact_mod_cast hratio_ge1)
  have ht_le : (t : ℝ) ≤ Real.sqrt ((M : ℝ) / (m₀ : ℝ)) := Nat.floor_le (Real.sqrt_nonneg _)
  have ht_ge_half : Real.sqrt ((M : ℝ) / (m₀ : ℝ)) / 2 ≤ (t : ℝ) := by
    have hlt : Real.sqrt ((M : ℝ) / (m₀ : ℝ)) < (t : ℝ) + 1 := Nat.lt_floor_add_one _
    have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht_ge1
    linarith
  have ht2_le : (t : ℝ) ^ 2 * (m₀ : ℝ) ≤ (M : ℝ) := by
    have h1 := pow_le_pow_left₀ (Nat.cast_nonneg t) ht_le 2
    rw [Real.sq_sqrt (by positivity)] at h1
    calc (t : ℝ) ^ 2 * (m₀ : ℝ) ≤ ((M : ℝ) / (m₀ : ℝ)) * (m₀ : ℝ) := by gcongr
      _ = (M : ℝ) := div_mul_cancel₀ _ hm₀_pos.ne'
  have hsub_t : iterSumset t (halaszSet a I Cξ (m₀ : ℝ)) ⊆ halaszSet a I Cξ (M : ℝ) := by
    refine (iterSumset_halaszSet_subset a I Cξ (m₀ : ℝ) t).trans fun r hr ↦ ?_
    rw [mem_halaszSet] at hr ⊢
    calc ∑ i ∈ I, torusDist (((zmodReMul (a i) r).val : ℝ) / (p : ℝ)) ^ 2
        ≤ 8 * Cξ * ((t : ℝ) ^ 2 * (m₀ : ℝ)) := hr
      _ ≤ 8 * Cξ * (M : ℝ) := by gcongr
  have hne_m₀ : (halaszSet a I Cξ (m₀ : ℝ)).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    rw [hemp, Finset.card_empty, Nat.cast_zero] at hm₀_card
    have hpos : 0 < c₃ * ρ * Real.exp ((m₀ : ℝ) / 8) * (p : ℝ) ^ 2 := by positivity
    linarith
  have hcd := iterated_sumset_card_zmod_prod ht_ge1 hne_m₀
  have hlt_sq : ((halaszSet a I Cξ (M : ℝ)).card : ℝ) < (p : ℝ) ^ 2 := by
    exact_mod_cast halaszSet_card_lt_sq hp_odd hp hCξ hkC hM_le a hI_sub hsI hs
  have hcard_t : ((iterSumset t (halaszSet a I Cξ (m₀ : ℝ))).card : ℝ) ≤
      ((halaszSet a I Cξ (M : ℝ)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub_t
  have hmin_eq :
      min ((p : ℝ) ^ 2) ((t : ℝ) * ((halaszSet a I Cξ (m₀ : ℝ)).card : ℝ) - (t : ℝ) * (p : ℝ)) =
        (t : ℝ) * ((halaszSet a I Cξ (m₀ : ℝ)).card : ℝ) - (t : ℝ) * (p : ℝ) := by
    by_cases hcmp :
        (p : ℝ) ^ 2 ≤ (t : ℝ) * ((halaszSet a I Cξ (m₀ : ℝ)).card : ℝ) - (t : ℝ) * (p : ℝ)
    · rw [min_eq_left hcmp] at hcd
      linarith
    · exact min_eq_right (le_of_not_ge hcmp)
  rw [hmin_eq] at hcd
  have hp_half : (p : ℝ) ≤ ((halaszSet a I Cξ (m₀ : ℝ)).card : ℝ) / 2 := by
    have hexp1 : 1 ≤ Real.exp ((m₀ : ℝ) / 8) := Real.one_le_exp (by positivity)
    calc (p : ℝ) = (2 / 2) * (p : ℝ) := by ring
      _ ≤ ((c₃ * ρ * (p : ℝ)) / 2) * (p : ℝ) := by gcongr
      _ = (c₃ * ρ * 1 * (p : ℝ) ^ 2) / 2 := by ring
      _ ≤ (c₃ * ρ * Real.exp ((m₀ : ℝ) / 8) * (p : ℝ) ^ 2) / 2 := by gcongr
      _ ≤ ((halaszSet a I Cξ (m₀ : ℝ)).card : ℝ) / 2 := by gcongr
  have hsqrt_exp : Real.sqrt (m₀ : ℝ) ≤ 2 * Real.exp ((m₀ : ℝ) / 8) := by
    have h1 : (m₀ : ℝ) / 2 ≤ (1 + (m₀ : ℝ) / 8) ^ 2 := by
      nlinarith [sq_nonneg (1 - (m₀ : ℝ) / 8)]
    have h2 : Real.sqrt ((m₀ : ℝ) / 2) ≤ 1 + (m₀ : ℝ) / 8 :=
      Real.sqrt_le_iff.mpr ⟨by positivity, h1⟩
    have h3 : 1 + (m₀ : ℝ) / 8 ≤ Real.exp ((m₀ : ℝ) / 8) := by
      linarith [Real.add_one_le_exp ((m₀ : ℝ) / 8)]
    have h4 : Real.sqrt (m₀ : ℝ) = Real.sqrt 2 * Real.sqrt ((m₀ : ℝ) / 2) := by
      rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      ring_nf
    have hsqrt2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    calc Real.sqrt (m₀ : ℝ)
        = Real.sqrt 2 * Real.sqrt ((m₀ : ℝ) / 2) := h4
      _ ≤ 2 * Real.exp ((m₀ : ℝ) / 8) :=
          mul_le_mul hsqrt2 (h2.trans h3) (Real.sqrt_nonneg _) (by norm_num)
  have hsqrt_div : Real.sqrt ((M : ℝ) / (m₀ : ℝ)) = Real.sqrt (M : ℝ) / Real.sqrt (m₀ : ℝ) :=
    Real.sqrt_div hM_pos.le (m₀ : ℝ)
  have h1 : (c₃ / 8) * Real.sqrt (M : ℝ) * ρ * (p : ℝ) ^ 2 ≤
      (Real.sqrt (M : ℝ) / (2 * Real.sqrt (m₀ : ℝ))) *
        ((c₃ * ρ * Real.exp ((m₀ : ℝ) / 8) * (p : ℝ) ^ 2) / 2) := by
    have heq : (Real.sqrt (M : ℝ) / (2 * Real.sqrt (m₀ : ℝ))) *
        ((c₃ * ρ * Real.exp ((m₀ : ℝ) / 8) * (p : ℝ) ^ 2) / 2) =
        ((c₃ / 4) * Real.sqrt (M : ℝ) * ρ * (p : ℝ) ^ 2) *
          (Real.exp ((m₀ : ℝ) / 8) / Real.sqrt (m₀ : ℝ)) := by
      field_simp [Real.sqrt_ne_zero'.mpr hm₀_pos]
      ring
    rw [heq]
    have hhalf : (1 / 2 : ℝ) ≤ Real.exp ((m₀ : ℝ) / 8) / Real.sqrt (m₀ : ℝ) := by
      rw [le_div_iff₀ (Real.sqrt_pos.mpr hm₀_pos)]
      linarith
    calc (c₃ / 8) * Real.sqrt (M : ℝ) * ρ * (p : ℝ) ^ 2
        = ((c₃ / 4) * Real.sqrt (M : ℝ) * ρ * (p : ℝ) ^ 2) * (1 / 2) := by ring
      _ ≤ ((c₃ / 4) * Real.sqrt (M : ℝ) * ρ * (p : ℝ) ^ 2) *
            (Real.exp ((m₀ : ℝ) / 8) / Real.sqrt (m₀ : ℝ)) := by gcongr
  have h2 : (Real.sqrt (M : ℝ) / (2 * Real.sqrt (m₀ : ℝ))) *
      ((c₃ * ρ * Real.exp ((m₀ : ℝ) / 8) * (p : ℝ) ^ 2) / 2) ≤
      (t : ℝ) * (((halaszSet a I Cξ (m₀ : ℝ)).card : ℝ) - (p : ℝ)) := by
    have ht_lo : Real.sqrt (M : ℝ) / (2 * Real.sqrt (m₀ : ℝ)) ≤ (t : ℝ) := by
      calc Real.sqrt (M : ℝ) / (2 * Real.sqrt (m₀ : ℝ))
          = (Real.sqrt (M : ℝ) / Real.sqrt (m₀ : ℝ)) / 2 := by ring
        _ = Real.sqrt ((M : ℝ) / (m₀ : ℝ)) / 2 := by rw [← hsqrt_div]
        _ ≤ (t : ℝ) := ht_ge_half
    have hdiff_lo : (c₃ * ρ * Real.exp ((m₀ : ℝ) / 8) * (p : ℝ) ^ 2) / 2 ≤
        ((halaszSet a I Cξ (m₀ : ℝ)).card : ℝ) - (p : ℝ) := by linarith
    exact mul_le_mul ht_lo hdiff_lo (by positivity) (Nat.cast_nonneg t)
  calc (c₃ / 8) * Real.sqrt (M : ℝ) * ρ * (p : ℝ) ^ 2
      ≤ (Real.sqrt (M : ℝ) / (2 * Real.sqrt (m₀ : ℝ))) *
          ((c₃ * ρ * Real.exp ((m₀ : ℝ) / 8) * (p : ℝ) ^ 2) / 2) := h1
    _ ≤ (t : ℝ) * (((halaszSet a I Cξ (m₀ : ℝ)).card : ℝ) - (p : ℝ)) := h2
    _ = (t : ℝ) * ((halaszSet a I Cξ (m₀ : ℝ)).card : ℝ) - (t : ℝ) * (p : ℝ) := by ring
    _ ≤ ((halaszSet a I Cξ (M : ℝ)).card : ℝ) := hcd.trans hcard_t

end Step4

/-! ### 3. Step 5: Passing from `P'_M(I)` to `rkCount` via cosine moments -/

section Step5

private lemma one_sub_twenty_torusDist_sq_le_cos (x : ℝ) :
    1 - 20 * torusDist x ^ 2 ≤ Real.cos (2 * Real.pi * x) := by
  let y : ℝ := x - (round x : ℤ)
  have hx : x = y + (round x : ℤ) := by dsimp only [y]; ring
  have hcos : Real.cos (2 * Real.pi * x) = Real.cos (2 * Real.pi * y) := by
    rw [hx, mul_add, mul_comm (2 * Real.pi) ((round x : ℤ) : ℝ)]
    exact Real.cos_add_int_mul_two_pi (2 * Real.pi * y) (round x)
  rw [hcos, torusDist_def]
  have hy_abs : |y| = |x - round x| := rfl
  have h1 := Real.one_sub_sq_div_two_le_cos (x := 2 * Real.pi * y)
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have hpi_sq : 2 * Real.pi ^ 2 ≤ 20 := by nlinarith [Real.pi_pos]
  have hsq : (2 * Real.pi * y) ^ 2 / 2 = 2 * Real.pi ^ 2 * |x - round x| ^ 2 := by
    rw [← hy_abs, sq_abs]; ring
  rw [hsq] at h1
  nlinarith [sq_nonneg |x - round x|]

private lemma cos_moment_eq_rkCount_neg_one {p n : ℕ} [Fact p.Prime] (a : Fin n → ZMod p × ZMod p)
    (I : Finset (Fin n)) (k : ℕ) :
    ∑ r : ZMod p × ZMod p,
        (2 * ∑ i ∈ I, Real.cos (2 * Real.pi * ((zmodReMul (a i) r).val : ℝ) / (p : ℝ))) ^
          (2 * k) =
      (p : ℝ) ^ 2 * (rkCount (fun i : I ↦ a i) k (-1) : ℝ) := by
  classical
  have hcoe :
      (((∑ r : ZMod p × ZMod p,
          (2 * ∑ i ∈ I, Real.cos (2 * Real.pi * ((zmodReMul (a i) r).val : ℝ) / (p : ℝ))) ^
            (2 * k) : ℝ) : ℂ)) =
        ∑ r : ZMod p × ZMod p,
          (∑ i ∈ I, (eChar p (zmodReMul (a i) r) + eChar p (-zmodReMul (a i) r))) ^ (2 * k) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_sum,
      Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [eChar_add_neg, Complex.ofReal_mul, Complex.ofReal_ofNat]
  have hexpand : ∀ r : ZMod p × ZMod p,
      (∑ i ∈ I, (eChar p (zmodReMul (a i) r) + eChar p (-zmodReMul (a i) r))) ^ (2 * k) =
        ∑ ε : Fin (2 * k) → Bool, ∑ f : Fin (2 * k) → I,
          eChar p (zmodReMul (signedSum (fun i : I ↦ a i) k ε f) r) := by
    intro r
    have hsplit :
        ∑ i ∈ I, (eChar p (zmodReMul (a i) r) + eChar p (-zmodReMul (a i) r)) =
          ∑ x : Bool × I,
            eChar p (if x.1 then zmodReMul (a x.2.1) r else -zmodReMul (a x.2.1) r) := by
      rw [Fintype.sum_prod_type, Fintype.sum_bool, Finset.sum_add_distrib]
      simp only [↓reduceIte, Bool.false_eq_true]
      congr 1 <;> exact (Finset.sum_coe_sort I _).symm
    rw [hsplit, Finset.sum_pow']
    have hprod_bij :
        (∑ g : Fin (2 * k) → Bool × I, ∏ j : Fin (2 * k),
            eChar p (if (g j).1 then zmodReMul (a (g j).2.1) r
              else -zmodReMul (a (g j).2.1) r)) =
          ∑ ε : Fin (2 * k) → Bool, ∑ f : Fin (2 * k) → I,
            eChar p (zmodReMul (signedSum (fun i : I ↦ a i) k ε f) r) := by
      have hprod_eq : ∀ (ε : Fin (2 * k) → Bool) (f : Fin (2 * k) → I),
          (∏ j : Fin (2 * k),
              eChar p (if ε j then zmodReMul (a (f j).1) r else -zmodReMul (a (f j).1) r)) =
            eChar p (zmodReMul (signedSum (fun i : I ↦ a i) k ε f) r) := by
        intro ε f
        rw [signedSum_def]
        have hsum_zmod :
            zmodReMul (∑ j : Fin (2 * k), if ε j then a (f j).1 else -a (f j).1) r =
              ∑ j : Fin (2 * k),
                (if ε j then zmodReMul (a (f j).1) r else -zmodReMul (a (f j).1) r) := by
          clear hcoe hsplit
          induction (Finset.univ : Finset (Fin (2 * k))) using Finset.induction_on with
          | empty => simp [zmodReMul_zero_left]
          | insert j s hj ih =>
            rw [Finset.sum_insert hj, Finset.sum_insert hj, zmodReMul_add_left, ih]
            by_cases hε : ε j <;> simp [hε, zmodReMul_neg_left]
        rw [hsum_zmod]
        clear hcoe hsplit hsum_zmod
        induction (Finset.univ : Finset (Fin (2 * k))) using Finset.induction_on with
        | empty => simp [eChar_zero]
        | insert j s hj ih =>
          rw [Finset.prod_insert hj, Finset.sum_insert hj, eChar_add, ih]
      let e : (Fin (2 * k) → Bool × I) ≃ (Fin (2 * k) → Bool) × (Fin (2 * k) → I) :=
        { toFun := fun g ↦ (fun j ↦ (g j).1, fun j ↦ (g j).2)
          invFun := fun q j ↦ (q.1 j, q.2 j)
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      trans ∑ q : (Fin (2 * k) → Bool) × (Fin (2 * k) → I),
          ∏ j : Fin (2 * k),
            eChar p (if q.1 j then zmodReMul (a (q.2 j).1) r else -zmodReMul (a (q.2 j).1) r)
      · exact Fintype.sum_equiv e _ _ fun _ ↦ rfl
      rw [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun ε _ ↦ Finset.sum_congr rfl fun f _ ↦ hprod_eq ε f
    exact hprod_bij
  simp_rw [hexpand] at hcoe
  have hswap :
      (∑ r : ZMod p × ZMod p, ∑ ε : Fin (2 * k) → Bool, ∑ f : Fin (2 * k) → I,
          eChar p (zmodReMul (signedSum (fun i : I ↦ a i) k ε f) r)) =
        ∑ ε : Fin (2 * k) → Bool, ∑ f : Fin (2 * k) → I, ∑ r : ZMod p × ZMod p,
          eChar p (zmodReMul (signedSum (fun i : I ↦ a i) k ε f) r) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ε _ ↦ ?_
    rw [Finset.sum_comm]
  rw [hswap] at hcoe
  simp_rw [sum_eChar_zmodReMul] at hcoe
  have hcount :
      (∑ ε : Fin (2 * k) → Bool, ∑ f : Fin (2 * k) → I,
          (if signedSum (fun i : I ↦ a i) k ε f = 0 then (p : ℂ) ^ 2 else 0)) =
        ((p : ℝ) ^ 2 * (rkCount (fun i : I ↦ a i) k (-1) : ℝ) : ℂ) := by
    have hrk :
        (rkCount (fun i : I ↦ a i) k (-1) : ℝ) =
          (((Finset.univ : Finset ((Fin (2 * k) → Bool) × (Fin (2 * k) → I))).filter
            fun q ↦ signedSum (fun i : I ↦ a i) k q.1 q.2 = 0).card : ℝ) := by
      rw [rkCount_def]
      congr 2
      ext q
      rw [mem_signedZeroSols]
      simp
    rw [← Fintype.sum_prod_type', Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, nsmul_eq_mul, hrk]
    push_cast
    rw [mul_comm]
  rw [hcount] at hcoe
  exact_mod_cast congrArg Complex.re hcoe

private lemma exp_neg_two_mul_le_one_sub {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    Real.exp (-2 * u) ≤ 1 - u := by
  have hexp : 1 + 2 * u ≤ Real.exp (2 * u) := by linarith [Real.add_one_le_exp (2 * u)]
  have hinv : (Real.exp (2 * u))⁻¹ ≤ (1 + 2 * u)⁻¹ := inv_anti₀ (by linarith) hexp
  have hprod : (1 + 2 * u)⁻¹ ≤ 1 - u := by
    rw [inv_eq_one_div, div_le_iff₀ (by linarith)]
    nlinarith
  simpa [Real.exp_neg] using hinv.trans hprod

private lemma step5_rkCount_ge {p n k s M : ℕ} [Fact p.Prime] {Cξ ρ : ℝ}
    (hCξ : 1 ≤ Cξ) (hkC : 1000 * Cξ ≤ (k : ℝ)) (hs_le_k2 : (k : ℝ) ≤ Real.sqrt (s : ℝ))
    (hM_le : (M : ℝ) ≤ 2 * (s : ℝ) / (k : ℝ)) (hM1 : 1 ≤ M)
    {c₃ : ℝ} (hc₃_pos : 0 < c₃)
    (hρ_pow : (2 / ((c₃ / 8) * Real.exp (-1280 * Cξ))) * (s : ℝ) ^ (-(k : ℝ) / 4) ≤ ρ)
    (a : Fin n → ZMod p × ZMod p) {I : Finset (Fin n)} (hsI : s ≤ I.card)
    (hhalasz : (c₃ / 8) * Real.sqrt (M : ℝ) * ρ * (p : ℝ) ^ 2 ≤
      ((halaszSet a I Cξ (M : ℝ)).card : ℝ)) :
    (2 : ℝ) ^ (2 * k) * (I.card : ℝ) ^ (2 * k) * ρ * Real.sqrt (M : ℝ) /
        (2 / ((c₃ / 8) * Real.exp (-1280 * Cξ))) ≤
      (rkCount (fun i : I ↦ a i) k (1 / 8) : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hk_ge1000 : (1000 : ℝ) ≤ (k : ℝ) := by nlinarith
  have hs_ge106 : (10 ^ 6 : ℝ) ≤ (s : ℝ) := by
    have h1 := pow_le_pow_left₀ (by norm_num) hk_ge1000 2
    have h2 : (k : ℝ) ^ 2 ≤ (s : ℝ) := by
      have := pow_le_pow_left₀ hk_pos.le hs_le_k2 2
      rwa [Real.sq_sqrt (Nat.cast_nonneg s)] at this
    linarith
  have hs_pos : (0 : ℝ) < (s : ℝ) := by linarith
  have hI_ge_s : (s : ℝ) ≤ (I.card : ℝ) := by exact_mod_cast hsI
  have hI_pos : (0 : ℝ) < (I.card : ℝ) := by linarith
  have hI_ge1 : (1 : ℝ) ≤ (I.card : ℝ) := by linarith
  have hk_le_I2 : k ≤ I.card / 2 := by
    have hk_le_s : (k : ℝ) ≤ (s : ℝ) / 1000 := by
      have h1 : (k : ℝ) ^ 2 ≤ (s : ℝ) := by
        have := pow_le_pow_left₀ hk_pos.le hs_le_k2 2
        rwa [Real.sq_sqrt (Nat.cast_nonneg s)] at this
      nlinarith
    have hkr : (k : ℝ) ≤ (I.card : ℝ) / 2 - 1 := by linarith
    have hk_nat : 2 * k ≤ I.card := by
      exact_mod_cast (by linarith : (2 * k : ℝ) ≤ (I.card : ℝ))
    omega
  have hk1 : 1 ≤ k := by
    exact_mod_cast (by linarith : (1 : ℝ) ≤ (k : ℝ))
  have hcos_pt : ∀ r ∈ halaszSet a I Cξ (M : ℝ),
      (I.card : ℝ) - 160 * Cξ * (M : ℝ) ≤
        ∑ i ∈ I, Real.cos (2 * Real.pi * ((zmodReMul (a i) r).val : ℝ) / (p : ℝ)) := by
    intro r hr
    have hsum_td := mem_halaszSet.mp hr
    have hlb : ∑ i ∈ I, (1 - 20 * torusDist (((zmodReMul (a i) r).val : ℝ) / (p : ℝ)) ^ 2) ≤
        ∑ i ∈ I, Real.cos (2 * Real.pi * ((zmodReMul (a i) r).val : ℝ) / (p : ℝ)) :=
      Finset.sum_le_sum fun i _ ↦ by
        convert one_sub_twenty_torusDist_sq_le_cos
          (((zmodReMul (a i) r).val : ℝ) / (p : ℝ)) using 2
        ring
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.mul_sum] at hlb
    nlinarith
  have hu_le : 160 * Cξ * (M : ℝ) ≤ (320 * Cξ / (k : ℝ)) * (I.card : ℝ) := by
    have h1 : 160 * Cξ * (M : ℝ) ≤ 160 * Cξ * (2 * (s : ℝ) / (k : ℝ)) := by gcongr
    have h2 : 160 * Cξ * (2 * (s : ℝ) / (k : ℝ)) = (320 * Cξ / (k : ℝ)) * (s : ℝ) := by ring
    have h3 : (320 * Cξ / (k : ℝ)) * (s : ℝ) ≤ (320 * Cξ / (k : ℝ)) * (I.card : ℝ) := by
      gcongr
    linarith
  let u : ℝ := 320 * Cξ / (k : ℝ)
  have hu0 : 0 ≤ u := by dsimp [u]; positivity
  have hu_half : u ≤ 1 / 2 := by
    dsimp [u]
    rw [div_le_iff₀ hk_pos]
    linarith
  have hdiff_lb : Real.exp (-2 * u) * (I.card : ℝ) ≤ (I.card : ℝ) - 160 * Cξ * (M : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right (exp_neg_two_mul_le_one_sub hu0 hu_half) hI_pos.le
    linarith
  have hexp_k : (Real.exp (-2 * u)) ^ (2 * k) ≥ Real.exp (-1280 * Cξ) := by
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    dsimp [u]
    have heq : ((2 * k : ℕ) : ℝ) * (-2 * (320 * Cξ / (k : ℝ))) = -1280 * Cξ := by
      push_cast
      field_simp [hk_pos.ne']
      ring
    linarith
  have hpow_lb : Real.exp (-1280 * Cξ) * (I.card : ℝ) ^ (2 * k) ≤
      ((I.card : ℝ) - 160 * Cξ * (M : ℝ)) ^ (2 * k) := by
    calc Real.exp (-1280 * Cξ) * (I.card : ℝ) ^ (2 * k)
        ≤ (Real.exp (-2 * u)) ^ (2 * k) * (I.card : ℝ) ^ (2 * k) := by gcongr
      _ = (Real.exp (-2 * u) * (I.card : ℝ)) ^ (2 * k) := (mul_pow _ _ _).symm
      _ ≤ ((I.card : ℝ) - 160 * Cξ * (M : ℝ)) ^ (2 * k) :=
          pow_le_pow_left₀ (by positivity) hdiff_lb (2 * k)
  have hmoment_lb :
      ((halaszSet a I Cξ (M : ℝ)).card : ℝ) * (2 : ℝ) ^ (2 * k) *
          Real.exp (-1280 * Cξ) * (I.card : ℝ) ^ (2 * k) ≤
        (p : ℝ) ^ 2 * (rkCount (fun i : I ↦ a i) k (-1) : ℝ) := by
    have hdiff_nn : 0 ≤ (I.card : ℝ) - 160 * Cξ * (M : ℝ) :=
      le_trans (by positivity) hdiff_lb
    have hterm_le : ∀ r ∈ halaszSet a I Cξ (M : ℝ),
        (2 * ((I.card : ℝ) - 160 * Cξ * (M : ℝ))) ^ (2 * k) ≤
          (2 * ∑ i ∈ I, Real.cos (2 * Real.pi * ((zmodReMul (a i) r).val : ℝ) / (p : ℝ))) ^
            (2 * k) := by
      intro r hr
      exact pow_le_pow_left₀ (by positivity) (by linarith [hcos_pt r hr]) (2 * k)
    have hsum_sub :
        ∑ r ∈ halaszSet a I Cξ (M : ℝ),
            (2 * ((I.card : ℝ) - 160 * Cξ * (M : ℝ))) ^ (2 * k) ≤
          ∑ r : ZMod p × ZMod p,
            (2 * ∑ i ∈ I, Real.cos (2 * Real.pi * ((zmodReMul (a i) r).val : ℝ) / (p : ℝ))) ^
              (2 * k) := by
      calc ∑ r ∈ halaszSet a I Cξ (M : ℝ),
              (2 * ((I.card : ℝ) - 160 * Cξ * (M : ℝ))) ^ (2 * k)
          ≤ ∑ r ∈ halaszSet a I Cξ (M : ℝ),
              (2 * ∑ i ∈ I,
                Real.cos (2 * Real.pi * ((zmodReMul (a i) r).val : ℝ) / (p : ℝ))) ^ (2 * k) :=
            Finset.sum_le_sum hterm_le
        _ ≤ ∑ r : ZMod p × ZMod p,
              (2 * ∑ i ∈ I,
                Real.cos (2 * Real.pi * ((zmodReMul (a i) r).val : ℝ) / (p : ℝ))) ^ (2 * k) :=
            Finset.sum_le_univ_sum_of_nonneg fun r ↦ by
              exact Even.pow_nonneg (even_two_mul k) _
    rw [Finset.sum_const, nsmul_eq_mul, mul_pow, cos_moment_eq_rkCount_neg_one] at hsum_sub
    calc ((halaszSet a I Cξ (M : ℝ)).card : ℝ) * (2 : ℝ) ^ (2 * k) *
            Real.exp (-1280 * Cξ) * (I.card : ℝ) ^ (2 * k)
        = ((halaszSet a I Cξ (M : ℝ)).card : ℝ) * (2 : ℝ) ^ (2 * k) *
            (Real.exp (-1280 * Cξ) * (I.card : ℝ) ^ (2 * k)) := by ring
      _ ≤ ((halaszSet a I Cξ (M : ℝ)).card : ℝ) * (2 : ℝ) ^ (2 * k) *
            ((I.card : ℝ) - 160 * Cξ * (M : ℝ)) ^ (2 * k) := by gcongr
      _ = ((halaszSet a I Cξ (M : ℝ)).card : ℝ) *
            ((2 : ℝ) ^ (2 * k) * ((I.card : ℝ) - 160 * Cξ * (M : ℝ)) ^ (2 * k)) := by ring
      _ ≤ (p : ℝ) ^ 2 * (rkCount (fun i : I ↦ a i) k (-1) : ℝ) := hsum_sub
  let c₄ : ℝ := (c₃ / 8) * Real.exp (-1280 * Cξ)
  have hc₄_pos : 0 < c₄ := by dsimp [c₄]; positivity
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hrk_neg1_lb :
      c₄ * (2 : ℝ) ^ (2 * k) * (I.card : ℝ) ^ (2 * k) * ρ * Real.sqrt (M : ℝ) ≤
        (rkCount (fun i : I ↦ a i) k (-1) : ℝ) := by
    have hmul :
        (p : ℝ) ^ 2 * (c₄ * (2 : ℝ) ^ (2 * k) * (I.card : ℝ) ^ (2 * k) * ρ * Real.sqrt (M : ℝ)) ≤
          (p : ℝ) ^ 2 * (rkCount (fun i : I ↦ a i) k (-1) : ℝ) := by
      calc (p : ℝ) ^ 2 *
              (c₄ * (2 : ℝ) ^ (2 * k) * (I.card : ℝ) ^ (2 * k) * ρ * Real.sqrt (M : ℝ))
          = ((c₃ / 8) * Real.sqrt (M : ℝ) * ρ * (p : ℝ) ^ 2) * (2 : ℝ) ^ (2 * k) *
              Real.exp (-1280 * Cξ) * (I.card : ℝ) ^ (2 * k) := by dsimp [c₄]; ring
        _ ≤ ((halaszSet a I Cξ (M : ℝ)).card : ℝ) * (2 : ℝ) ^ (2 * k) *
              Real.exp (-1280 * Cξ) * (I.card : ℝ) ^ (2 * k) := by gcongr
        _ ≤ (p : ℝ) ^ 2 * (rkCount (fun i : I ↦ a i) k (-1) : ℝ) := hmoment_lb
    exact le_of_mul_le_mul_left hmul (sq_pos_of_pos hp_pos)
  let eI : Fin I.card ≃ I := (Fintype.equivFinOfCardEq (Fintype.card_coe I)).symm
  have hrk_eq : ∀ α : ℝ,
      rkCount (fun j : Fin I.card ↦ a (eI j).1) k α = rkCount (fun i : I ↦ a i.1) k α :=
    fun α ↦ rkCount_comp_equiv (fun i : I ↦ a i.1) eI k α
  have hrk_diff := rkCount_neg_one_le (by omega : 2 * k ≤ I.card)
    (fun j : Fin I.card ↦ a (eI j).1) (α := 1 / 8) (by norm_num) (by norm_num)
  rw [hrk_eq (-1), hrk_eq (1 / 8)] at hrk_diff
  have herr_le :
      (40 * (k : ℝ) ^ (1 - (1 / 8 : ℝ)) * (I.card : ℝ) ^ (1 + (1 / 8 : ℝ))) ^ k ≤
        (c₄ / 2) * (2 : ℝ) ^ (2 * k) * (I.card : ℝ) ^ (2 * k) * ρ * Real.sqrt (M : ℝ) := by
    have hk_rpow : (k : ℝ) ^ (1 - (1 / 8 : ℝ)) ≤ (I.card : ℝ) ^ (7 / 16 : ℝ) := by
      have hk_sq : (k : ℝ) ≤ (I.card : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow]
        exact hs_le_k2.trans (Real.sqrt_le_sqrt hI_ge_s)
      have h1 := Real.rpow_le_rpow hk_pos.le hk_sq (by norm_num : (0 : ℝ) ≤ 7 / 8)
      rw [← Real.rpow_mul hI_pos.le] at h1
      norm_num at h1 ⊢
      exact h1
    have hI_pow3 : (10 : ℝ) ≤ (I.card : ℝ) ^ (3 / 16 : ℝ) := by
      have h1016 : (10 : ℝ) ^ (16 : ℝ) ≤ (I.card : ℝ) ^ (3 : ℝ) := by
        have hI6 : (10 ^ 6 : ℝ) ≤ (I.card : ℝ) := by linarith
        have h3 : ((10 ^ 6 : ℝ)) ^ (3 : ℕ) ≤ (I.card : ℝ) ^ (3 : ℕ) := by gcongr
        norm_num at h3 ⊢
        exact_mod_cast (by linarith : (10 : ℝ) ^ 16 ≤ (I.card : ℝ) ^ 3)
      have h2 := Real.rpow_le_rpow (by positivity) h1016 (by norm_num : (0 : ℝ) ≤ 1 / 16)
      rw [← Real.rpow_mul (by norm_num), ← Real.rpow_mul hI_pos.le] at h2
      norm_num at h2
      exact h2
    have hbase_le :
        40 * (k : ℝ) ^ (1 - (1 / 8 : ℝ)) * (I.card : ℝ) ^ (1 + (1 / 8 : ℝ)) ≤
          4 * (I.card : ℝ) ^ (7 / 4 : ℝ) := by
      have hmul : 40 * (k : ℝ) ^ (1 - (1 / 8 : ℝ)) * (I.card : ℝ) ^ (1 + (1 / 8 : ℝ)) ≤
          40 * (I.card : ℝ) ^ (7 / 16 : ℝ) * (I.card : ℝ) ^ (9 / 8 : ℝ) := by
        have hpow_eq : (I.card : ℝ) ^ (1 + (1 / 8 : ℝ)) = (I.card : ℝ) ^ (9 / 8 : ℝ) := by
          norm_num
        rw [← hpow_eq]
        gcongr
      have hadd1 : (I.card : ℝ) ^ (7 / 16 : ℝ) * (I.card : ℝ) ^ (9 / 8 : ℝ) =
          (I.card : ℝ) ^ (25 / 16 : ℝ) := by
        rw [← Real.rpow_add hI_pos]
        norm_num
      have hadd2 : (I.card : ℝ) ^ (3 / 16 : ℝ) * (I.card : ℝ) ^ (25 / 16 : ℝ) =
          (I.card : ℝ) ^ (7 / 4 : ℝ) := by
        rw [← Real.rpow_add hI_pos]
        norm_num
      calc 40 * (k : ℝ) ^ (1 - (1 / 8 : ℝ)) * (I.card : ℝ) ^ (1 + (1 / 8 : ℝ))
          ≤ 40 * (I.card : ℝ) ^ (7 / 16 : ℝ) * (I.card : ℝ) ^ (9 / 8 : ℝ) := hmul
        _ = 40 * (I.card : ℝ) ^ (25 / 16 : ℝ) := by rw [mul_assoc, hadd1]
        _ = 4 * 10 * (I.card : ℝ) ^ (25 / 16 : ℝ) := by ring
        _ ≤ 4 * (I.card : ℝ) ^ (3 / 16 : ℝ) * (I.card : ℝ) ^ (25 / 16 : ℝ) := by gcongr
        _ = 4 * (I.card : ℝ) ^ (7 / 4 : ℝ) := by rw [mul_assoc, hadd2]
    have hpow_le :
        (40 * (k : ℝ) ^ (1 - (1 / 8 : ℝ)) * (I.card : ℝ) ^ (1 + (1 / 8 : ℝ))) ^ k ≤
          (4 * (I.card : ℝ) ^ (7 / 4 : ℝ)) ^ k :=
      pow_le_pow_left₀ (by positivity) hbase_le k
    have h4k : (4 : ℝ) ^ k = (2 : ℝ) ^ (2 * k) := by rw [pow_mul]; norm_num
    have hIk : ((I.card : ℝ) ^ (7 / 4 : ℝ)) ^ k = (I.card : ℝ) ^ ((7 / 4 : ℝ) * (k : ℝ)) := by
      rw [← Real.rpow_natCast ((I.card : ℝ) ^ (7 / 4 : ℝ)) k, ← Real.rpow_mul hI_pos.le]
    have hs_ge_I : (I.card : ℝ) ^ (-(k : ℝ) / 4) ≤ (s : ℝ) ^ (-(k : ℝ) / 4) :=
      Real.rpow_le_rpow_of_nonpos hs_pos hI_ge_s
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg k)) (by norm_num))
    have hM_sqrt1 : 1 ≤ Real.sqrt (M : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hM1)
    have hρ_pos : 0 < ρ := lt_of_lt_of_le (by positivity) hρ_pow
    have hrhs_ge :
        (2 : ℝ) ^ (2 * k) * (I.card : ℝ) ^ ((7 / 4 : ℝ) * (k : ℝ)) ≤
          (c₄ / 2) * (2 : ℝ) ^ (2 * k) * (I.card : ℝ) ^ (2 * k) * ρ * Real.sqrt (M : ℝ) := by
      have hc4_rho : 1 * (I.card : ℝ) ^ (-(k : ℝ) / 4) ≤ (c₄ / 2) * ρ := by
        have h1 : (c₄ / 2) * ((2 / c₄) * (s : ℝ) ^ (-(k : ℝ) / 4)) ≤ (c₄ / 2) * ρ :=
          mul_le_mul_of_nonneg_left hρ_pow (by positivity)
        have h2 : (c₄ / 2) * ((2 / c₄) * (s : ℝ) ^ (-(k : ℝ) / 4)) = (s : ℝ) ^ (-(k : ℝ) / 4) := by
          field_simp [hc₄_pos.ne']
        linarith
      have hI_split : (I.card : ℝ) ^ ((7 / 4 : ℝ) * (k : ℝ)) =
          (I.card : ℝ) ^ (2 * k) * (I.card : ℝ) ^ (-(k : ℝ) / 4) := by
        rw [← Real.rpow_natCast (I.card : ℝ) (2 * k), ← Real.rpow_add hI_pos]
        congr 1
        push_cast
        ring
      calc (2 : ℝ) ^ (2 * k) * (I.card : ℝ) ^ ((7 / 4 : ℝ) * (k : ℝ))
          = (2 : ℝ) ^ (2 * k) * (I.card : ℝ) ^ (2 * k) *
              (1 * (I.card : ℝ) ^ (-(k : ℝ) / 4)) * 1 := by rw [hI_split]; ring
        _ ≤ (2 : ℝ) ^ (2 * k) * (I.card : ℝ) ^ (2 * k) * ((c₄ / 2) * ρ) *
              Real.sqrt (M : ℝ) := by gcongr
        _ = (c₄ / 2) * (2 : ℝ) ^ (2 * k) * (I.card : ℝ) ^ (2 * k) * ρ *
              Real.sqrt (M : ℝ) := by ring
    calc (40 * (k : ℝ) ^ (1 - (1 / 8 : ℝ)) * (I.card : ℝ) ^ (1 + (1 / 8 : ℝ))) ^ k
        ≤ (4 * (I.card : ℝ) ^ (7 / 4 : ℝ)) ^ k := hpow_le
      _ = (2 : ℝ) ^ (2 * k) * (I.card : ℝ) ^ ((7 / 4 : ℝ) * (k : ℝ)) := by
          rw [mul_pow, h4k, hIk]
      _ ≤ (c₄ / 2) * (2 : ℝ) ^ (2 * k) * (I.card : ℝ) ^ (2 * k) * ρ * Real.sqrt (M : ℝ) :=
          hrhs_ge
  have hgoal_c4 : (c₄ / 2) * (2 : ℝ) ^ (2 * k) * (I.card : ℝ) ^ (2 * k) * ρ * Real.sqrt (M : ℝ) ≤
      (rkCount (fun i : I ↦ a i) k (1 / 8) : ℝ) := by linarith
  simpa [c₄, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hgoal_c4

end Step5

/-! ### 4. Step 6 and Theorem 1.3 (`counting_continuous`) -/

section Theorem13

private lemma log_two_gt_half : (1 / 2 : ℝ) < Real.log 2 := by
  have hexp : Real.exp (1 / 2 : ℝ) < 2 := by
    have hlt := Real.exp_one_lt_d9
    have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
      rw [← Real.exp_nat_mul]
      norm_num
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp

private lemma sqrt_m_pow_le_two_pow {M s n : ℕ} (hM_le : M ≤ s) (hs_ge : 10 ^ 6 ≤ s)
    (hsn : (s : ℝ) ≤ (n : ℝ) / Real.log (n : ℝ)) :
    (Real.sqrt (M : ℝ)) ^ s ≤ (2 : ℝ) ^ n := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  have hn_ge2 : 2 ≤ n := by
    by_contra hn_lt
    have hn_le1 : n ≤ 1 := by omega
    rcases eq_or_ne n 0 with rfl | hn1
    · simp only [Nat.cast_zero, zero_div] at hsn
      linarith
    · have : n = 1 := by omega
      subst this
      simp only [Nat.cast_one, Real.log_one, div_zero] at hsn
      linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_n_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hsn_le : s ≤ n := by
    have hlog_ge_one : 1 ≤ Real.log (n : ℝ) := by
      by_cases hn3 : 3 ≤ n
      · have hexp_lt : Real.exp 1 < (3 : ℝ) := by linarith [Real.exp_one_lt_d9]
        exact (Real.le_log_iff_exp_le hn_pos).mpr (hexp_lt.le.trans (by exact_mod_cast hn3))
      · have hn2 : n = 2 := by omega
        subst hn2
        norm_num at hlog_n_pos hsn ⊢
        have : (2 : ℝ) / Real.log 2 ≤ 4 := by
          have hlog2 := log_two_gt_half
          rw [div_le_iff₀ hlog_n_pos]
          linarith
        have : (s : ℝ) ≤ 4 := hsn.trans this
        have : (10 ^ 6 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs_ge
        linarith
    have hdiv : (n : ℝ) / Real.log (n : ℝ) ≤ (n : ℝ) := div_le_self hn_pos.le hlog_ge_one
    exact_mod_cast (hsn.trans hdiv)
  have hs_log : (s : ℝ) * Real.log (s : ℝ) ≤ (n : ℝ) := by
    have hlog_mono : Real.log (s : ℝ) ≤ Real.log (n : ℝ) :=
      Real.log_le_log hs_pos (by exact_mod_cast hsn_le)
    calc (s : ℝ) * Real.log (s : ℝ) ≤ ((n : ℝ) / Real.log (n : ℝ)) * Real.log (n : ℝ) := by
          gcongr
      _ = (n : ℝ) := div_mul_cancel₀ _ hlog_n_pos.ne'
  have hsqrt_le : Real.sqrt (M : ℝ) ≤ Real.sqrt (s : ℝ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast hM_le)
  have hpow_le : (Real.sqrt (M : ℝ)) ^ s ≤ (Real.sqrt (s : ℝ)) ^ s :=
    pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le s
  have hexp_s : (Real.sqrt (s : ℝ)) ^ s = Real.exp (((s : ℝ) * Real.log (s : ℝ)) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ((s : ℝ) ^ (1 / 2 : ℝ)) s,
      ← Real.rpow_mul hs_pos.le, Real.rpow_def_of_pos hs_pos]
    congr 1
    ring
  have hexp_n : Real.exp (((s : ℝ) * Real.log (s : ℝ)) / 2) ≤ Real.exp ((n : ℝ) / 2) :=
    Real.exp_le_exp.mpr (by linarith)
  have hexp_2n : Real.exp ((n : ℝ) / 2) ≤ (2 : ℝ) ^ n := by
    have hhalf : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have := Real.exp_one_lt_d9
      have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
        rw [← Real.exp_nat_mul]
        norm_num
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    calc Real.exp ((n : ℝ) / 2) = (Real.exp (1 / 2 : ℝ)) ^ n := by
          rw [← Real.exp_nat_mul]
          congr 1
          ring
      _ ≤ (2 : ℝ) ^ n := pow_le_pow_left₀ (Real.exp_pos _).le hhalf n
  exact hpow_le.trans (hexp_s.le.trans (hexp_n.trans hexp_2n))

/-- **Continuous inverse Littlewood–Offord counting bound**: For any `Cξ`-good complex probability
law `μ`, there exists `C ≥ 1` depending only on `Cξ` such that whenever `n, s, k : ℕ` satisfy
`1000 * Cξ ≤ k ≤ √s ≤ s ≤ n / log n`, `ρ ∈ (0, 1)` satisfies
`ρ ≥ C * max (exp (-s / k)) (s ^ (-k / 4))`, and `p` is an odd prime with
`C * ρ⁻¹ ≤ p ≤ 2 ^ (n / s)`, the mod-`p` image of `latticeLevelSet n μ ρ` has size at most
`(5 * n * p ^ 2 / s) ^ s + (C * ρ⁻¹ / √(s / k)) ^ n`. -/
theorem counting_continuous {Cξ : ℝ} (hCξ : 1 ≤ Cξ) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {μ : Measure ℂ} [IsProbabilityMeasure μ], IsGoodComplexLaw μ Cξ →
        ∀ (n s k p : ℕ) [Fact p.Prime], p ≠ 2 →
          1000 * Cξ ≤ (k : ℝ) → (k : ℝ) ≤ Real.sqrt (s : ℝ) →
          Real.sqrt (s : ℝ) ≤ (s : ℝ) → (s : ℝ) ≤ (n : ℝ) / Real.log (n : ℝ) →
          ∀ {ρ : ℝ}, 0 < ρ → ρ < 1 →
          C * max (Real.exp (-(s : ℝ) / (k : ℝ))) ((s : ℝ) ^ (-(k : ℝ) / 4)) ≤ ρ →
          C * ρ⁻¹ ≤ (p : ℝ) → (p : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) / (s : ℝ)) →
          ((modPrime p '' latticeLevelSet n μ ρ).ncard : ℝ) ≤
            (5 * (n : ℝ) * (p : ℝ) ^ 2 / (s : ℝ)) ^ s +
              (C * ρ⁻¹ / Real.sqrt ((s : ℝ) / (k : ℝ))) ^ n := by
  let c₃ : ℝ := Real.exp (-Real.pi - 1 / 2) / (2163200 * Cξ ^ 4)
  have hc₃_pos : 0 < c₃ := by dsimp [c₃]; positivity
  let c₄ : ℝ := (c₃ / 8) * Real.exp (-1280 * Cξ)
  have hc₄_pos : 0 < c₄ := by dsimp [c₄]; positivity
  let Cy : ℝ := max 1 (2 / c₄)
  have hCy1 : 1 ≤ Cy := le_max_left _ _
  let C : ℝ := max 64 (max (4 * Real.exp (Real.pi + 1)) (max (2 / c₃) (256 * Cy)))
  have hC1 : 1 ≤ C := le_trans (by norm_num) (le_max_left 64 _)
  refine ⟨C, hC1, ?_⟩
  intro μ _ hμ n s k p hp_prime hp_odd hkC hks hss hsn ρ hρ0 hρ1 hρ_lb hp_lb hp_ub
  have hp_pos_nat : 0 < p := hp_prime.out.pos
  have : NeZero p := ⟨hp_pos_nat.ne'⟩
  have hk_ge1000 : (1000 : ℝ) ≤ (k : ℝ) := by linarith
  have hk1000 : 1000 ≤ k := by exact_mod_cast hk_ge1000
  have hk1 : 1 ≤ k := by omega
  have hs_ge106_R : (10 ^ 6 : ℝ) ≤ (s : ℝ) := by
    have h1 := pow_le_pow_left₀ (by norm_num) hk_ge1000 2
    have h2 : (k : ℝ) ^ 2 ≤ (s : ℝ) := by
      have := pow_le_pow_left₀ (by positivity) hks 2
      rwa [Real.sq_sqrt (Nat.cast_nonneg s)] at this
    linarith
  have hs_ge106 : 10 ^ 6 ≤ s := by exact_mod_cast hs_ge106_R
  have hs1 : 1 ≤ s := by omega
  have h2s_le_n : 2 * s ≤ n := by
    have hn_ge2 : 2 ≤ n := by
      by_contra hlt
      have hn_le1 : n ≤ 1 := by omega
      rcases eq_or_ne n 0 with rfl | hn1
      · simp only [Nat.cast_zero, zero_div] at hsn; linarith
      · have : n = 1 := by omega
        subst this
        simp only [Nat.cast_one, Real.log_one, div_zero] at hsn; linarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlog_ge : 2 ≤ Real.log (n : ℝ) := by
      have hn8 : 8 ≤ n := by
        by_contra hlt8
        have hn_lt8 : n ≤ 7 := by omega
        have hlog2 := log_two_gt_half
        have hlog_n : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) :=
          hlog2.le.trans (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 2 ≤ n)))
        have h1 : (n : ℝ) / Real.log (n : ℝ) ≤ 14 := by
          rw [div_le_iff₀ (by linarith)]
          have hnR : (n : ℝ) ≤ 7 := by exact_mod_cast hn_lt8
          linarith
        linarith
      have hexp2 : Real.exp 2 ≤ 8 := by
        have h1 := Real.exp_one_lt_d9
        have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
        nlinarith [Real.exp_pos 1]
      exact (Real.le_log_iff_exp_le hn_pos).mpr (hexp2.trans (by exact_mod_cast hn8))
    have hdiv : 2 * (s : ℝ) ≤ (n : ℝ) := by
      rw [le_div_iff₀ (by linarith)] at hsn
      nlinarith
    exact_mod_cast hdiv
  have hs_le_n : s ≤ n := by omega
  have hp64 : 64 ≤ p := by
    have h64_le_C : (64 : ℝ) ≤ C := le_max_left _ _
    have h1_lt_inv : 1 < ρ⁻¹ := (one_lt_inv₀ hρ0).mpr hρ1
    have h64_lt_p : (64 : ℝ) ≤ (p : ℝ) := by nlinarith
    exact_mod_cast h64_lt_p
  have hp2 : 2 ≤ p := by omega
  let M : ℕ := (2 * s) / k
  have hk2_le_s : k ^ 2 ≤ s := by
    have := pow_le_pow_left₀ (by positivity) hks 2
    rw [Real.sq_sqrt (Nat.cast_nonneg s)] at this
    exact_mod_cast this
  have hM1 : 1 ≤ M := by
    dsimp [M]
    exact Nat.div_pos (by nlinarith) (by omega)
  have hM_le_s : M ≤ s := by
    dsimp [M]
    exact Nat.div_le_of_le_mul (by nlinarith)
  have hM_le_div : (M : ℝ) ≤ 2 * (s : ℝ) / (k : ℝ) := by
    have h1 : M * k ≤ 2 * s := Nat.div_mul_le_self (2 * s) k
    have h1R : (M : ℝ) * (k : ℝ) ≤ 2 * (s : ℝ) := by exact_mod_cast h1
    exact (le_div_iff₀ (by positivity)).mpr h1R
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
  have hM_gt_sub : 2 * (s : ℝ) / (k : ℝ) - 1 < (M : ℝ) := by
    have h1 : 2 * s < (M + 1) * k :=
      (Nat.lt_mul_div_succ (2 * s) hk1).trans_eq (mul_comm k (2 * s / k + 1))
    have h1R : 2 * (s : ℝ) < ((M : ℝ) + 1) * (k : ℝ) := by exact_mod_cast h1
    rw [sub_lt_iff_lt_add, div_lt_iff₀ (by positivity)]
    linarith
  have hM_ge_div : (s : ℝ) / (k : ℝ) ≤ (M : ℝ) := by
    have h1 : 1 ≤ (s : ℝ) / (k : ℝ) :=
      (one_le_div (by positivity)).mpr (by exact_mod_cast (by nlinarith : k ≤ s))
    linarith [mul_div_assoc 2 (s : ℝ) (k : ℝ)]
  have hC_exp : 4 * Real.exp (Real.pi + 1) ≤ C :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hC_c3 : 2 / c₃ ≤ C :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hC_Cy : 256 * Cy ≤ C :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hρ_exp : 4 * Real.exp (Real.pi + 1 / 2) * Real.exp (-(M : ℝ) / 2) ≤ ρ := by
    have hmul_div : 2 * (s : ℝ) / (k : ℝ) = 2 * ((s : ℝ) / (k : ℝ)) := mul_div_assoc 2 _ _
    rw [hmul_div] at hM_gt_sub
    have h1 : -(M : ℝ) / 2 ≤ -(s : ℝ) / (k : ℝ) + 1 / 2 := by rw [neg_div, neg_div]; linarith
    have hexp_le :
        Real.exp (-(M : ℝ) / 2) ≤ Real.exp (1 / 2 : ℝ) * Real.exp (-(s : ℝ) / (k : ℝ)) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    have hprod : 4 * Real.exp (Real.pi + 1 / 2) * Real.exp (-(M : ℝ) / 2) ≤
        4 * Real.exp (Real.pi + 1) * Real.exp (-(s : ℝ) / (k : ℝ)) := by
      calc 4 * Real.exp (Real.pi + 1 / 2) * Real.exp (-(M : ℝ) / 2)
          ≤ 4 * Real.exp (Real.pi + 1 / 2) *
              (Real.exp (1 / 2 : ℝ) * Real.exp (-(s : ℝ) / (k : ℝ))) := by gcongr
        _ = 4 * (Real.exp (Real.pi + 1 / 2) * Real.exp (1 / 2 : ℝ)) *
              Real.exp (-(s : ℝ) / (k : ℝ)) := by ring
        _ = 4 * Real.exp (Real.pi + 1) * Real.exp (-(s : ℝ) / (k : ℝ)) := by
            rw [← Real.exp_add, show Real.pi + 1 / 2 + 1 / 2 = Real.pi + 1 by ring]
    have hmax : C * Real.exp (-(s : ℝ) / (k : ℝ)) ≤ ρ :=
      le_trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith)) hρ_lb
    exact hprod.trans (le_trans (mul_le_mul_of_nonneg_right hC_exp (Real.exp_pos _).le) hmax)
  have hc3_p : 2 ≤ c₃ * ρ * (p : ℝ) := by
    have h1 : 2 / c₃ ≤ ρ * (p : ℝ) := by
      have := mul_le_mul_of_nonneg_left hp_lb hρ0.le
      rw [mul_left_comm, mul_inv_cancel₀ hρ0.ne', mul_one] at this
      exact hC_c3.trans this
    calc 2 = c₃ * (2 / c₃) := by field_simp [hc₃_pos.ne']
      _ ≤ c₃ * (ρ * (p : ℝ)) := by gcongr
      _ = c₃ * ρ * (p : ℝ) := by ring
  have hp_large : 1 ≤ c₃ * ρ * (p : ℝ) ^ 2 := by
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 1 ≤ p)
    calc (1 : ℝ) ≤ 2 * 1 := by norm_num
      _ ≤ (c₃ * ρ * (p : ℝ)) * (p : ℝ) := by gcongr
      _ = c₃ * ρ * (p : ℝ) ^ 2 := by ring
  have hcover : modPrime p '' latticeLevelSet n μ ρ ⊆
      ((xSet p s n : Set (Fin n → ZMod p × ZMod p)) ∪
        ⋃ m ∈ Finset.Icc s n,
          (ySet p k s n ρ (M : ℝ) Cy (1 / 8) m : Set (Fin n → ZMod p × ZMod p))) := by
    rintro a ⟨v, hv, rfl⟩
    by_cases hsupp : (supportZMod (modPrime p v)).card < s
    · left
      exact Finset.mem_coe.mpr (mem_xSet.mpr hsupp)
    · push Not at hsupp
      right
      have hm_mem : (supportZMod (modPrime p v)).card ∈ Finset.Icc s n :=
        Finset.mem_Icc.mpr ⟨hsupp, (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)⟩
      refine Set.mem_iUnion₂.mpr ⟨(supportZMod (modPrime p v)).card, hm_mem, Finset.mem_coe.mpr ?_⟩
      rw [mem_ySet]
      refine ⟨rfl, fun I hI_sub hsI ↦ ?_⟩
      obtain ⟨m₀, hm₀, P, hP_card, hP_bd, hP_sum⟩ :=
        exists_gridDiff_of_mem_latticeLevelSet hμ hρ0 hv hM1 hp64 hρ_exp hp_large
      have hm₀_ge1 : 1 ≤ m₀ := (Finset.mem_Icc.mp hm₀).1
      have hm₀_leM : m₀ ≤ M := (Finset.mem_Icc.mp hm₀).2
      let proj : ℤ × ℤ → ZMod p × ZMod p := fun d ↦ ((d.1 : ZMod p), (d.2 : ZMod p))
      have hP_sub : P.image proj ⊆ halaszSet (modPrime p v) I Cξ (m₀ : ℝ) := by
        intro r hr
        rcases Finset.mem_image.mp hr with ⟨d, hd, rfl⟩
        rw [mem_halaszSet]
        calc ∑ i ∈ I,
                torusDist (((zmodReMul (modPrime p v i) (proj d)).val : ℝ) / (p : ℝ)) ^ 2
            = ∑ i ∈ I, torusDist (gaussianIntVecToComplex v i *
                (((d.1 : ℝ) / (p : ℝ) : ℝ) + ((d.2 : ℝ) / (p : ℝ) : ℝ) * Complex.I)).re ^ 2 := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [modPrime_apply, gaussianIntVecToComplex_apply, zmodReMul_modPrime]
          _ ≤ ∑ i : Fin n, torusDist (gaussianIntVecToComplex v i *
                (((d.1 : ℝ) / (p : ℝ) : ℝ) + ((d.2 : ℝ) / (p : ℝ) : ℝ) * Complex.I)).re ^ 2 :=
              Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
          _ ≤ 8 * Cξ * (m₀ : ℝ) := hP_sum d hd
      have hinj_proj : Set.InjOn proj (P : Set (ℤ × ℤ)) :=
        (zmod_intCast_inj_on_box hp64).mono fun d hd ↦ hP_bd d hd
      have hcard_m0 :
          c₃ * ρ * Real.exp ((m₀ : ℝ) / 8) * (p : ℝ) ^ 2 ≤
            ((halaszSet (modPrime p v) I Cξ (m₀ : ℝ)).card : ℝ) := by
        have h1 : P.card ≤ (halaszSet (modPrime p v) I Cξ (m₀ : ℝ)).card := by
          rw [← Finset.card_image_of_injOn hinj_proj]
          exact Finset.card_le_card hP_sub
        exact hP_card.trans (by exact_mod_cast h1)
      have hcard_M :=
        step4_halaszSet_card_ge hp_odd hp64 hCξ hρ0 hkC hM_le_div hm₀_ge1 hm₀_leM hc₃_pos hc3_p
          (modPrime p v) hI_sub hsI hs1 hcard_m0
      have hρ_pow : (2 / c₄) * (s : ℝ) ^ (-(k : ℝ) / 4) ≤ ρ := by
        have h1 : (2 / c₄) ≤ C := (le_max_right 1 (2 / c₄)).trans (le_trans
          (by linarith [hCy1] : Cy ≤ 256 * Cy) hC_Cy)
        have h2 : C * (s : ℝ) ^ (-(k : ℝ) / 4) ≤ ρ :=
          le_trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith)) hρ_lb
        exact (mul_le_mul_of_nonneg_right h1 (by positivity)).trans h2
      have hstep5 :=
        step5_rkCount_ge hCξ hkC hks hM_le_div hM1 hc₃_pos hρ_pow (modPrime p v) hsI hcard_M
      have hCy_ge : (2 / ((c₃ / 8) * Real.exp (-1280 * Cξ))) ≤ Cy := le_max_right 1 (2 / c₄)
      exact (div_le_div_of_nonneg_left (by positivity) (by positivity) hCy_ge).trans hstep5
  have hncard_le :
      ((modPrime p '' latticeLevelSet n μ ρ).ncard : ℝ) ≤
        ((xSet p s n).card : ℝ) +
          ∑ m ∈ Finset.Icc s n, ((ySet p k s n ρ (M : ℝ) Cy (1 / 8) m).card : ℝ) := by
    have hfin_u :
        ((xSet p s n : Set (Fin n → ZMod p × ZMod p)) ∪
          ⋃ m ∈ Finset.Icc s n,
            (ySet p k s n ρ (M : ℝ) Cy (1 / 8) m : Set (Fin n → ZMod p × ZMod p))).Finite :=
      (xSet p s n).finite_toSet.union
        ((Finset.Icc s n).finite_toSet.biUnion fun m _ ↦
          (ySet p k s n ρ (M : ℝ) Cy (1 / 8) m).finite_toSet)
    have hnc1 := Set.ncard_le_ncard hcover hfin_u
    have hnc2 :
        ((xSet p s n : Set (Fin n → ZMod p × ZMod p)) ∪
            ⋃ m ∈ Finset.Icc s n,
              (ySet p k s n ρ (M : ℝ) Cy (1 / 8) m : Set (Fin n → ZMod p × ZMod p))).ncard ≤
          (xSet p s n).card +
            ∑ m ∈ Finset.Icc s n, (ySet p k s n ρ (M : ℝ) Cy (1 / 8) m).card := by
      have hu := Set.ncard_union_le (xSet p s n : Set (Fin n → ZMod p × ZMod p))
        (⋃ m ∈ Finset.Icc s n,
          (ySet p k s n ρ (M : ℝ) Cy (1 / 8) m : Set (Fin n → ZMod p × ZMod p)))
      have hb :
          (⋃ m ∈ Finset.Icc s n,
              (ySet p k s n ρ (M : ℝ) Cy (1 / 8) m : Set (Fin n → ZMod p × ZMod p))).ncard ≤
            ∑ m ∈ Finset.Icc s n, (ySet p k s n ρ (M : ℝ) Cy (1 / 8) m).card := by
        refine Finset.induction_on (Finset.Icc s n) (by simp) fun m T hm ih ↦ ?_
        rw [Finset.set_biUnion_insert, Finset.sum_insert hm]
        exact (Set.ncard_union_le _ _).trans
          (by rw [Set.ncard_coe_finset]; exact add_le_add le_rfl ih)
      rw [Set.ncard_coe_finset] at hu
      omega
    exact_mod_cast hnc1.trans hnc2
  have hx_bound : ((xSet p s n).card : ℝ) ≤ (5 * (n : ℝ) * (p : ℝ) ^ 2 / (s : ℝ)) ^ s :=
    card_xSet_le hs1 h2s_le_n hp2
  have hM_bound : (Real.sqrt (M : ℝ)) ^ s ≤ (2 : ℝ) ^ n :=
    sqrt_m_pow_le_two_pow hM_le_s hs_ge106 hsn
  have hy_term : ∀ m ∈ Finset.Icc s n,
      ((ySet p k s n ρ (M : ℝ) Cy (1 / 8) m).card : ℝ) ≤
        (128 * Cy * ρ⁻¹ / Real.sqrt ((s : ℝ) / (k : ℝ))) ^ n := by
    intro m hm
    have hm_bd := Finset.mem_Icc.mp hm
    have hy := card_ySet_le (p := p) (α := (1 / 8 : ℝ)) hk1 hs1 hm_bd.1 hm_bd.2
      (by norm_num) (by norm_num) hρ0 hρ1.le hM_pos hCy1 hp_ub hM_bound
    have hbase : 16 * Cy / ((1 / 8 : ℝ) * ρ * Real.sqrt (M : ℝ)) ≤
        128 * Cy * ρ⁻¹ / Real.sqrt ((s : ℝ) / (k : ℝ)) := by
      have hsqrt_le : Real.sqrt ((s : ℝ) / (k : ℝ)) ≤ Real.sqrt (M : ℝ) :=
        Real.sqrt_le_sqrt hM_ge_div
      have hsqrt_sk_pos : 0 < Real.sqrt ((s : ℝ) / (k : ℝ)) :=
        Real.sqrt_pos.mpr (div_pos (by exact_mod_cast hs1) (by positivity))
      calc 16 * Cy / ((1 / 8 : ℝ) * ρ * Real.sqrt (M : ℝ))
          = 128 * Cy * ρ⁻¹ / Real.sqrt (M : ℝ) := by
            field_simp [hρ0.ne', (Real.sqrt_pos.mpr hM_pos).ne']; ring
        _ ≤ 128 * Cy * ρ⁻¹ / Real.sqrt ((s : ℝ) / (k : ℝ)) :=
            div_le_div_of_nonneg_left (by positivity) hsqrt_sk_pos hsqrt_le
    exact hy.trans (pow_le_pow_left₀ (by positivity) hbase n)
  have hy_sum :
      ∑ m ∈ Finset.Icc s n, ((ySet p k s n ρ (M : ℝ) Cy (1 / 8) m).card : ℝ) ≤
        (C * ρ⁻¹ / Real.sqrt ((s : ℝ) / (k : ℝ))) ^ n := by
    have hcard_icc : (Finset.Icc s n).card ≤ n := by rw [Nat.card_Icc]; omega
    have hn_le_2n : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast n.lt_two_pow_self.le
    calc ∑ m ∈ Finset.Icc s n, ((ySet p k s n ρ (M : ℝ) Cy (1 / 8) m).card : ℝ)
        ≤ ∑ _m ∈ Finset.Icc s n, (128 * Cy * ρ⁻¹ / Real.sqrt ((s : ℝ) / (k : ℝ))) ^ n :=
          Finset.sum_le_sum hy_term
      _ = ((Finset.Icc s n).card : ℝ) *
            (128 * Cy * ρ⁻¹ / Real.sqrt ((s : ℝ) / (k : ℝ))) ^ n := by simp [nsmul_eq_mul]
      _ ≤ (2 : ℝ) ^ n * (128 * Cy * ρ⁻¹ / Real.sqrt ((s : ℝ) / (k : ℝ))) ^ n := by
          gcongr; exact (Nat.cast_le.mpr hcard_icc).trans hn_le_2n
      _ = (256 * Cy * ρ⁻¹ / Real.sqrt ((s : ℝ) / (k : ℝ))) ^ n := by rw [← mul_pow]; ring_nf
      _ ≤ (C * ρ⁻¹ / Real.sqrt ((s : ℝ) / (k : ℝ))) ^ n := by gcongr
  linarith

end Theorem13

end Papers.arxiv_1908_11255

end
