module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Koneri Chandrasekran, Devasir John
   Prabhakaran, "Geometric properties of Clausen's Hypergeometric Function
   $_3F_2(a,b,c;d,e;z)$", arXiv:1912.11821, https://arxiv.org/abs/1912.11821v1, DOI:
   https://doi.org/10.7153/jmi-2021-15-66. Original paper copyright (c) 2019 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ClausenUnitSum
public import PaperLib.Analysis.UnivalentFunctions.UniformlyConvex
public import PaperLib.Analysis.UnivalentFunctions.RotatedBoundedTurning
public import PaperLib.Analysis.Complex.UnivalentDistortion.Koebe

/-!
# Definitions and Core Coefficient API for `arXiv:1912.11821v1`

This module defines Clausen's generalized hypergeometric function `clausenFun`, the normalized
analytic kernel `clausenShifted` corresponding to $z \, {}_3F_2(a, b, c; b + 1, c + 1; z)$, the
Hadamard convolution operator `clausenOp` corresponding to $\mathcal{I}_{a,b,c}(f)$, and the
real-parameter hypergeometric coefficient sequence `clausenTermReal`, together with Taylor
coefficient (`taylorCoeffZero_clausenShifted_succ`, `taylorCoeffZero_clausenOp_two`,
`taylorCoeffZero_koebeFun_two`), Pochhammer norm (`norm_ascPochhammer_eval_le`), summability
(`hasSum_tail_one_of_hasSum`), and Gamma-ratio reduction (`real_gamma_mul_gamma_succ_div`) lemmas
used throughout the formalization of Chandrasekran and Prabhakaran (`arXiv:1912.11821v1`).

All results use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open Filter Metric Set Topology

namespace Papers.arxiv_1912_11821

/-! ### Non-resonance and real/complex positivity helpers -/

private lemma add_nat_ne_zero_of_pos {x : ℝ} (hx : 0 < x) (n : ℕ) : x + n ≠ 0 := by positivity

private lemma ofReal_add_nat_ne_zero_of_pos {x : ℝ} (hx : 0 < x) (n : ℕ) : (x : ℂ) + n ≠ 0 := by
  exact_mod_cast add_nat_ne_zero_of_pos hx n

private lemma ofReal_add_one_add_nat_ne_zero_of_gt_neg_one {x : ℝ} (hx : -1 < x) (n : ℕ) :
    (x : ℂ) + 1 + n ≠ 0 := by
  have hpos : 0 < x + 1 + (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
  exact_mod_cast hpos.ne'

/-- Lower parameters `![d, e]` avoid nonpositive integers whenever `∀ n, d + n ≠ 0` and
`∀ n, e + n ≠ 0`. -/
theorem nonResonantLower_two {d e : ℂ} (hd : ∀ n : ℕ, d + n ≠ 0) (he : ∀ n : ℕ, e + n ≠ 0) :
    Hypergeometric.NonResonantLower ![d, e] := by
  intro j n
  fin_cases j
  · exact hd n
  · exact he n

/-- Lower parameters `![(b : ℂ) + 1, (c : ℂ) + 1]` satisfy `Hypergeometric.NonResonantLower`
whenever `-1 < b` and `-1 < c`. -/
theorem nonResonantLower_succ_of_gt_neg_one {b c : ℝ} (hb : -1 < b) (hc : -1 < c) :
    Hypergeometric.NonResonantLower ![(b : ℂ) + 1, (c : ℂ) + 1] :=
  nonResonantLower_two
    (ofReal_add_one_add_nat_ne_zero_of_gt_neg_one hb)
    (ofReal_add_one_add_nat_ne_zero_of_gt_neg_one hc)

private lemma ofReal_ascPochhammer_eval (a : ℝ) (n : ℕ) :
    (((ascPochhammer ℝ n).eval a : ℝ) : ℂ) = (ascPochhammer ℂ n).eval (a : ℂ) := by
  induction n with
  | zero => simp
  | succ k ih => simp [ascPochhammer_succ_eval, ih]

/-- Ascending Pochhammer norm bound `‖(a)_n‖ ≤ (‖a‖)_n`. -/
theorem norm_ascPochhammer_eval_le (a : ℂ) (n : ℕ) :
    ‖(ascPochhammer ℂ n).eval a‖ ≤ (ascPochhammer ℝ n).eval ‖a‖ := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, norm_mul]
    have hk_nonneg : 0 ≤ (ascPochhammer ℝ k).eval ‖a‖ := by
      clear ih
      induction k with
      | zero => simp
      | succ m ihm =>
        rw [ascPochhammer_succ_eval]
        exact mul_nonneg ihm (by positivity)
    have hnorm : ‖a + (k : ℂ)‖ ≤ ‖a‖ + (k : ℝ) := by
      simpa using norm_add_le a (k : ℂ)
    exact mul_le_mul ih hnorm (norm_nonneg _) hk_nonneg

private lemma ascPochhammer_eval_pos_of_pos {x : ℝ} (hx : 0 < x) (n : ℕ) :
    0 < (ascPochhammer ℝ n).eval x := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval]
    exact mul_pos ih (by positivity)

/-! ### Clausen's hypergeometric function and integral operator -/

/-- Clausen's generalized hypergeometric function `₃F₂(a, b, c; d, e; z)`. -/
def clausenFun (a b c d e z : ℂ) : ℂ :=
  Hypergeometric.generalized ![a, b, c] ![d, e] z

/-- Definitional characterization of `clausenFun`. -/
theorem clausenFun_def (a b c d e : ℂ) :
    clausenFun a b c d e = fun z ↦ Hypergeometric.generalized ![a, b, c] ![d, e] z := by
  ext z
  rw [clausenFun]

/-- Pointwise evaluation of `clausenFun`. -/
@[simp, grind =]
theorem clausenFun_apply (a b c d e z : ℂ) :
    clausenFun a b c d e z = Hypergeometric.generalized ![a, b, c] ![d, e] z := by
  rw [clausenFun]

/-- `clausenFun` evaluates to `1` at `z = 0`. -/
theorem clausenFun_zero (a b c d e : ℂ) : clausenFun a b c d e 0 = 1 := by
  simp [clausenFun_apply, Hypergeometric.generalized_zero]

/-- `clausenFun a b c d e` is complex differentiable on `Metric.ball (0 : ℂ) 1` when `d, e` avoid
nonpositive integers. -/
theorem differentiableOn_clausenFun_ball (a b c : ℂ) {d e : ℂ} (hd : ∀ n : ℕ, d + n ≠ 0)
    (he : ∀ n : ℕ, e + n ≠ 0) :
    DifferentiableOn ℂ (clausenFun a b c d e) (Metric.ball 0 1) := by
  have hcont : ContDiffOn ℂ 1 (clausenFun a b c d e) (Metric.ball 0 1) := by
    simpa only [clausenFun_def] using
      Hypergeometric.contDiffOn_generalized_ball_of_le (by decide : (3 : ℕ) ≤ 2 + 1)
        ![a, b, c] (nonResonantLower_two hd he) (n := 1)
  exact hcont.differentiableOn one_ne_zero

/-- The shifted normalized Clausen kernel `z * ₃F₂(a, b, c; b + 1, c + 1; z)`. -/
def clausenShifted (a b c z : ℂ) : ℂ :=
  z * clausenFun a b c (b + 1) (c + 1) z

/-- Definitional characterization of `clausenShifted`. -/
theorem clausenShifted_def (a b c : ℂ) :
    clausenShifted a b c = fun z ↦ z * clausenFun a b c (b + 1) (c + 1) z := by
  ext z
  rw [clausenShifted]

/-- Pointwise evaluation of `clausenShifted`. -/
@[simp, grind =]
theorem clausenShifted_apply (a b c z : ℂ) :
    clausenShifted a b c z = z * clausenFun a b c (b + 1) (c + 1) z := by
  rw [clausenShifted]

/-- `clausenShifted` vanishes at `z = 0`. -/
theorem clausenShifted_zero (a b c : ℂ) : clausenShifted a b c 0 = 0 := by
  simp [clausenShifted_apply]

/-- `clausenShifted a b c` is complex differentiable on `Metric.ball (0 : ℂ) 1` when `b + 1` and
`c + 1` avoid nonpositive integers. -/
theorem differentiableOn_clausenShifted_ball (a : ℂ) {b c : ℂ} (hb : ∀ n : ℕ, b + 1 + n ≠ 0)
    (hc : ∀ n : ℕ, c + 1 + n ≠ 0) :
    DifferentiableOn ℂ (clausenShifted a b c) (Metric.ball 0 1) := by
  have hfun : DifferentiableOn ℂ (clausenFun a b c (b + 1) (c + 1)) (Metric.ball 0 1) :=
    differentiableOn_clausenFun_ball a b c hb hc
  rw [clausenShifted_def]
  intro z hz
  have hfd : HasDerivAt (clausenFun a b c (b + 1) (c + 1))
      (deriv (clausenFun a b c (b + 1) (c + 1)) z) z :=
    (hfun.differentiableAt (Metric.isOpen_ball.mem_nhds hz)).hasDerivAt
  exact ((hasDerivAt_id' z).fun_mul hfd).differentiableAt.differentiableWithinAt

/-- `clausenShifted a b c` belongs to `Complex.IsNormalizedAnalytic` when `b + 1` and `c + 1`
avoid nonpositive integers. -/
theorem isNormalizedAnalytic_clausenShifted (a : ℂ) {b c : ℂ} (hb : ∀ n : ℕ, b + 1 + n ≠ 0)
    (hc : ∀ n : ℕ, c + 1 + n ≠ 0) :
    Complex.IsNormalizedAnalytic (clausenShifted a b c) := by
  have hfun : DifferentiableOn ℂ (clausenFun a b c (b + 1) (c + 1)) (Metric.ball 0 1) :=
    differentiableOn_clausenFun_ball a b c hb hc
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self one_pos
  have hfat : HasDerivAt (clausenFun a b c (b + 1) (c + 1))
      (deriv (clausenFun a b c (b + 1) (c + 1)) 0) 0 :=
    (hfun.differentiableAt (Metric.isOpen_ball.mem_nhds h0)).hasDerivAt
  have hd0 : HasDerivAt (clausenShifted a b c) 1 0 := by
    have hm := (hasDerivAt_id' (0 : ℂ)).fun_mul hfat
    simpa [clausenShifted_def, clausenFun_zero] using hm
  exact Complex.isNormalizedAnalytic_iff.mpr
    ⟨differentiableOn_clausenShifted_ball a hb hc, clausenShifted_zero a b c, hd0.deriv⟩

/-- Power-series representation of `clausenShifted a b c` on `Metric.ball (0 : ℂ) 1`. -/
theorem hasSum_clausenShifted (a : ℂ) {b c : ℂ} (hb : ∀ n : ℕ, b + 1 + n ≠ 0)
    (hc : ∀ n : ℕ, c + 1 + n ≠ 0) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum
      (fun n : ℕ ↦
        Hypergeometric.generalizedCoeff ![a, b, c] ![b + 1, c + 1] 1 n * z ^ (n + 1))
      (clausenShifted a b c z) := by
  have hfp := Hypergeometric.hasFPowerSeriesOnBall_generalized (by decide : (3 : ℕ) ≤ 2 + 1)
    ![a, b, c] (nonResonantLower_two hb hc)
  have heball : Metric.eball (0 : ℂ) 1 = Metric.ball (0 : ℂ) 1 := by
    simpa using (Metric.eball_ofReal (x := (0 : ℂ)) (ε := 1))
  rw [← heball] at hz
  have hs := hfp.hasSum hz
  rw [zero_add] at hs
  have hs' : HasSum
      (fun n : ℕ ↦ Hypergeometric.generalizedCoeff ![a, b, c] ![b + 1, c + 1] 1 n * z ^ n)
      (clausenFun a b c (b + 1) (c + 1) z) := by
    rw [clausenFun_apply]
    exact hs.congr_fun fun n ↦ by
      rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm]
  rw [clausenShifted_apply]
  exact (hs'.mul_left z).congr_fun fun n ↦ by
    rw [pow_succ']
    ring

/-- The zeroth Taylor coefficient of `clausenShifted a b c` vanishes. -/
theorem taylorCoeffZero_clausenShifted_zero (a b c : ℂ) :
    Complex.taylorCoeffZero (clausenShifted a b c) 0 = 0 := by
  rw [Complex.taylorCoeffZero_zero, clausenShifted_zero]

/-- For every `n : ℕ`, the `(n + 1)`-th Taylor coefficient of `clausenShifted a b c` equals
`Hypergeometric.generalizedCoeff ![a, b, c] ![b + 1, c + 1] 1 n`. -/
theorem taylorCoeffZero_clausenShifted_succ (a : ℂ) {b c : ℂ} (hb : ∀ n : ℕ, b + 1 + n ≠ 0)
    (hc : ∀ n : ℕ, c + 1 + n ≠ 0) (n : ℕ) :
    Complex.taylorCoeffZero (clausenShifted a b c) (n + 1) =
      Hypergeometric.generalizedCoeff ![a, b, c] ![b + 1, c + 1] 1 n := by
  let coef : ℕ → ℂ := fun k ↦ match k with
    | 0 => 0
    | m + 1 => Hypergeometric.generalizedCoeff ![a, b, c] ![b + 1, c + 1] 1 m
  have hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun k : ℕ ↦ coef k * z ^ k) (clausenShifted a b c z) := by
    intro z hz
    rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one]
    simpa [coef] using hasSum_clausenShifted a hb hc hz
  exact Complex.taylorCoeffZero_eq_of_hasSum_on_ball hsum (n + 1)

/-- Second Taylor coefficient of `clausenShifted a b c` at the origin. -/
theorem taylorCoeffZero_clausenShifted_two (a : ℂ) {b c : ℂ} (hb : ∀ n : ℕ, b + 1 + n ≠ 0)
    (hc : ∀ n : ℕ, c + 1 + n ≠ 0) :
    Complex.taylorCoeffZero (clausenShifted a b c) 2 = a * b * c / ((b + 1) * (c + 1)) := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, taylorCoeffZero_clausenShifted_succ a hb hc 1,
    Hypergeometric.generalizedCoeff_clausen_one_eq]
  simp [ascPochhammer_one]

/-- The Hadamard-product integral operator `I_{a,b,c}(f)` of Chandrasekran and Prabhakaran. -/
def clausenOp (a b c : ℂ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  Complex.hadamardProd (clausenShifted a b c) f z

/-- Definitional characterization of `clausenOp`. -/
theorem clausenOp_def (a b c : ℂ) (f : ℂ → ℂ) :
    clausenOp a b c f = Complex.hadamardProd (clausenShifted a b c) f := by
  ext z
  rw [clausenOp]

/-- Pointwise evaluation of `clausenOp`. -/
@[simp, grind =]
theorem clausenOp_apply (a b c : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    clausenOp a b c f z = Complex.hadamardProd (clausenShifted a b c) f z := by
  rw [clausenOp]

/-- `clausenOp a b c f` belongs to `Complex.IsNormalizedAnalytic` whenever `b + 1`, `c + 1` avoid
nonpositive integers and `f ∈ Complex.IsNormalizedAnalytic`. -/
theorem isNormalizedAnalytic_clausenOp (a : ℂ) {b c : ℂ} (hb : ∀ n : ℕ, b + 1 + n ≠ 0)
    (hc : ∀ n : ℕ, c + 1 + n ≠ 0) {f : ℂ → ℂ} (hf : Complex.IsNormalizedAnalytic f) :
    Complex.IsNormalizedAnalytic (clausenOp a b c f) := by
  rw [clausenOp_def, ← Complex.isNormalizedHolomorphicOn_ball_iff]
  exact (Complex.isNormalizedHolomorphicOn_ball_iff.mpr
    (isNormalizedAnalytic_clausenShifted a hb hc)).hadamardProd
    (Complex.isNormalizedHolomorphicOn_ball_iff.mpr hf)

/-- The zeroth Taylor coefficient of `clausenOp a b c f` vanishes. -/
theorem taylorCoeffZero_clausenOp_zero (a : ℂ) {b c : ℂ} (hb : ∀ n : ℕ, b + 1 + n ≠ 0)
    (hc : ∀ n : ℕ, c + 1 + n ≠ 0) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) :
    Complex.taylorCoeffZero (clausenOp a b c f) 0 = 0 := by
  rw [clausenOp_def,
    Complex.taylorCoeffZero_hadamardProd (differentiableOn_clausenShifted_ball a hb hc) hf 0,
    taylorCoeffZero_clausenShifted_zero, zero_mul]

/-- Taylor coefficients of `clausenOp a b c f` for index `n + 1`. -/
theorem taylorCoeffZero_clausenOp_succ (a : ℂ) {b c : ℂ} (hb : ∀ n : ℕ, b + 1 + n ≠ 0)
    (hc : ∀ n : ℕ, c + 1 + n ≠ 0) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (n : ℕ) :
    Complex.taylorCoeffZero (clausenOp a b c f) (n + 1) =
      Hypergeometric.generalizedCoeff ![a, b, c] ![b + 1, c + 1] 1 n *
        Complex.taylorCoeffZero f (n + 1) := by
  rw [clausenOp_def,
    Complex.taylorCoeffZero_hadamardProd (differentiableOn_clausenShifted_ball a hb hc) hf (n + 1),
    taylorCoeffZero_clausenShifted_succ a hb hc n]

/-- Second Taylor coefficient of `clausenOp a b c f` at the origin. -/
theorem taylorCoeffZero_clausenOp_two (a : ℂ) {b c : ℂ} (hb : ∀ n : ℕ, b + 1 + n ≠ 0)
    (hc : ∀ n : ℕ, c + 1 + n ≠ 0) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) :
    Complex.taylorCoeffZero (clausenOp a b c f) 2 =
      (a * b * c / ((b + 1) * (c + 1))) * Complex.taylorCoeffZero f 2 := by
  rw [clausenOp_def,
    Complex.taylorCoeffZero_hadamardProd (differentiableOn_clausenShifted_ball a hb hc) hf 2,
    taylorCoeffZero_clausenShifted_two a hb hc]

/-- Second Taylor coefficient of `Complex.koebeFun` equals `2`. -/
theorem taylorCoeffZero_koebeFun_two : Complex.taylorCoeffZero Complex.koebeFun 2 = 2 := by
  have hkeq : Complex.koebeFun = Complex.ruscheweyhKernel 2 := by
    ext z
    rw [Complex.koebeFun_apply, Complex.ruscheweyhKernel_apply, div_eq_mul_inv,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Complex.ofReal_natCast, Complex.cpow_neg,
      Complex.cpow_natCast]
  rw [hkeq, Complex.taylorCoeffZero_ruscheweyhKernel_succ]
  simp [ascPochhammer_one, Nat.factorial]

/-! ### Real Clausen coefficient sequence and bounds -/

/-- The `n`-th term `(a)_n (b)_n (c)_n / ((b + 1)_n (c + 1)_n n!)` of the real unit-argument
Clausen series `₃F₂(a, b, c; b + 1, c + 1; 1)`. -/
def clausenTermReal (a b c : ℝ) (n : ℕ) : ℝ :=
  ((ascPochhammer ℝ n).eval a * (ascPochhammer ℝ n).eval b * (ascPochhammer ℝ n).eval c) /
    ((ascPochhammer ℝ n).eval (b + 1) * (ascPochhammer ℝ n).eval (c + 1) * (n.factorial : ℝ))

/-- Definitional characterization of `clausenTermReal`. -/
theorem clausenTermReal_def (a b c : ℝ) :
    clausenTermReal a b c = fun n ↦
      ((ascPochhammer ℝ n).eval a * (ascPochhammer ℝ n).eval b * (ascPochhammer ℝ n).eval c) /
        ((ascPochhammer ℝ n).eval (b + 1) * (ascPochhammer ℝ n).eval (c + 1) *
          (n.factorial : ℝ)) := by
  ext n
  rw [clausenTermReal]

/-- Pointwise evaluation of `clausenTermReal`. -/
@[simp, grind =]
theorem clausenTermReal_apply (a b c : ℝ) (n : ℕ) :
    clausenTermReal a b c n =
      ((ascPochhammer ℝ n).eval a * (ascPochhammer ℝ n).eval b * (ascPochhammer ℝ n).eval c) /
        ((ascPochhammer ℝ n).eval (b + 1) * (ascPochhammer ℝ n).eval (c + 1) *
          (n.factorial : ℝ)) := by
  rw [clausenTermReal]

/-- `clausenTermReal a b c 0 = 1`. -/
theorem clausenTermReal_zero (a b c : ℝ) : clausenTermReal a b c 0 = 1 := by
  simp [clausenTermReal_apply]

/-- `clausenTermReal a b c 1 = a * b * c / ((b + 1) * (c + 1))`. -/
theorem clausenTermReal_one (a b c : ℝ) :
    clausenTermReal a b c 1 = a * b * c / ((b + 1) * (c + 1)) := by
  simp [clausenTermReal_apply, ascPochhammer_one]

/-- Nonnegativity of `clausenTermReal a b c n` when `0 ≤ a`, `0 < b`, and `0 < c`. -/
theorem clausenTermReal_nonneg {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hc : 0 < c) (n : ℕ) :
    0 ≤ clausenTermReal a b c n := by
  have hpa : 0 ≤ (ascPochhammer ℝ n).eval a := by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [ascPochhammer_succ_eval]
      exact mul_nonneg ih (by positivity)
  have hpb : 0 ≤ (ascPochhammer ℝ n).eval b := (ascPochhammer_eval_pos_of_pos hb n).le
  have hpc : 0 ≤ (ascPochhammer ℝ n).eval c := (ascPochhammer_eval_pos_of_pos hc n).le
  have hpb1 : 0 ≤ (ascPochhammer ℝ n).eval (b + 1) :=
    (ascPochhammer_eval_pos_of_pos (by linarith) n).le
  have hpc1 : 0 ≤ (ascPochhammer ℝ n).eval (c + 1) :=
    (ascPochhammer_eval_pos_of_pos (by linarith) n).le
  have hfac : (0 : ℝ) ≤ (n.factorial : ℝ) := by positivity
  rw [clausenTermReal_apply]
  positivity

/-- Cast comparison between `clausenTermReal` and complex `Hypergeometric.generalizedCoeff`. -/
theorem ofReal_clausenTermReal (a b c : ℝ) (n : ℕ) :
    ((clausenTermReal a b c n : ℝ) : ℂ) =
      Hypergeometric.generalizedCoeff ![(a : ℂ), (b : ℂ), (c : ℂ)] ![(b : ℂ) + 1, (c : ℂ) + 1]
        1 n := by
  rw [clausenTermReal_apply, Hypergeometric.generalizedCoeff_clausen_one_eq]
  simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_one,
    Complex.ofReal_natCast, ofReal_ascPochhammer_eval]

/-- Pochhammer telescoping formula `clausenTermReal a b c n = b * c * (a)_n / ((b+n)(c+n) n!)`
for positive `b, c`. -/
theorem clausenTermReal_eq_mul_div (a : ℝ) {b c : ℝ} (hb : 0 < b) (hc : 0 < c) (n : ℕ) :
    clausenTermReal a b c n =
      b * c * (ascPochhammer ℝ n).eval a / ((b + n) * (c + n) * (n.factorial : ℝ)) := by
  have heq := Hypergeometric.generalizedCoeff_clausen_one_eq_mul_div (a : ℂ)
    (ofReal_add_nat_ne_zero_of_pos hb) (ofReal_add_nat_ne_zero_of_pos hc) n
  rw [← ofReal_clausenTermReal] at heq
  have heq' : ((clausenTermReal a b c n : ℝ) : ℂ) =
      (((b * c * (ascPochhammer ℝ n).eval a /
        ((b + n) * (c + n) * (n.factorial : ℝ)) : ℝ)) : ℂ) := by
    simpa only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_natCast,
      ofReal_ascPochhammer_eval] using heq
  exact Complex.ofReal_injective heq'

/-- Coefficient modulus bound `‖generalizedCoeff ![a, b, c] ![b + 1, c + 1] 1 n‖ ≤
clausenTermReal ‖a‖ b c n` when `0 < b` and `0 < c`. -/
theorem norm_generalizedCoeff_clausen_one_le (a : ℂ) {b c : ℝ} (hb : 0 < b) (hc : 0 < c) (n : ℕ) :
    ‖Hypergeometric.generalizedCoeff ![a, (b : ℂ), (c : ℂ)] ![(b : ℂ) + 1, (c : ℂ) + 1] 1 n‖ ≤
      clausenTermReal ‖a‖ b c n := by
  rw [Hypergeometric.generalizedCoeff_clausen_one_eq_mul_div a
    (ofReal_add_nat_ne_zero_of_pos hb) (ofReal_add_nat_ne_zero_of_pos hc),
    clausenTermReal_eq_mul_div ‖a‖ hb hc n]
  have hden_pos : 0 < (b + (n : ℝ)) * (c + (n : ℝ)) * (n.factorial : ℝ) := by positivity
  rw [norm_div, norm_mul, norm_mul,
    show ((b : ℂ) + (n : ℂ)) * ((c : ℂ) + (n : ℂ)) * (n.factorial : ℂ) =
      ((((b + (n : ℝ)) * (c + (n : ℝ)) * (n.factorial : ℝ) : ℝ)) : ℂ) by push_cast; rfl]
  simp only [Complex.norm_real, Real.norm_of_nonneg hb.le, Real.norm_of_nonneg hc.le,
    Real.norm_of_nonneg hden_pos.le]
  gcongr
  exact norm_ascPochhammer_eval_le a n

/-- Taylor coefficient modulus bound for `clausenShifted a b c` when `0 < b` and `0 < c`. -/
theorem norm_taylorCoeffZero_clausenShifted_succ_le (a : ℂ) {b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (n : ℕ) :
    ‖Complex.taylorCoeffZero (clausenShifted a (b : ℂ) (c : ℂ)) (n + 1)‖ ≤
      clausenTermReal ‖a‖ b c n := by
  rw [taylorCoeffZero_clausenShifted_succ a
    (ofReal_add_one_add_nat_ne_zero_of_gt_neg_one (by linarith))
    (ofReal_add_one_add_nat_ne_zero_of_gt_neg_one (by linarith)) n]
  exact norm_generalizedCoeff_clausen_one_le a hb hc n

/-- Taylor coefficient modulus bound for `clausenOp a b c f` when `0 < b` and `0 < c`. -/
theorem norm_taylorCoeffZero_clausenOp_succ_le (a : ℂ) {b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (n : ℕ) :
    ‖Complex.taylorCoeffZero (clausenOp a (b : ℂ) (c : ℂ) f) (n + 1)‖ ≤
      clausenTermReal ‖a‖ b c n * ‖Complex.taylorCoeffZero f (n + 1)‖ := by
  rw [taylorCoeffZero_clausenOp_succ a
    (ofReal_add_one_add_nat_ne_zero_of_gt_neg_one (by linarith))
    (ofReal_add_one_add_nat_ne_zero_of_gt_neg_one (by linarith)) hf n, norm_mul]
  exact mul_le_mul_of_nonneg_right (norm_generalizedCoeff_clausen_one_le a hb hc n) (norm_nonneg _)

/-! ### Real summation wrappers and Gamma cancellation helpers -/

/-- Summability of `clausenTermReal a b c` for `a < 2` and positive `b, c`. -/
theorem summable_clausenTermReal {a b c : ℝ} (ha : a < 2) (hb : 0 < b) (hc : 0 < c) :
    Summable (clausenTermReal a b c) :=
  (Hypergeometric.summable_real_clausen_one ha
    (add_nat_ne_zero_of_pos hb) (add_nat_ne_zero_of_pos hc)).congr fun n ↦
    (clausenTermReal_apply a b c n).symm

/-- Closed-form sum of `clausenTermReal a b c` for `a < 2`, `a ≠ 1`, `0 < b`, `0 < c`, `b ≠ c`. -/
theorem hasSum_clausenTermReal {a b c : ℝ} (ha : a < 2) (ha1 : a ≠ 1) (hb : 0 < b) (hc : 0 < c)
    (hbc : b ≠ c) :
    HasSum (clausenTermReal a b c)
      ((b * c / (c - b)) * Real.Gamma (1 - a) *
        (Real.Gamma b / Real.Gamma (1 - a + b) - Real.Gamma c / Real.Gamma (1 - a + c))) :=
  (Hypergeometric.hasSum_real_clausen_one ha ha1 (add_nat_ne_zero_of_pos hb)
    (add_nat_ne_zero_of_pos hc) hbc).congr_fun fun n ↦ (clausenTermReal_apply a b c n).symm

/-- Summability of `((n : ℝ) + 1) * clausenTermReal a b c n` for `a < 1` and positive `b, c`. -/
theorem summable_succ_mul_clausenTermReal {a b c : ℝ} (ha : a < 1) (hb : 0 < b) (hc : 0 < c) :
    Summable (fun n : ℕ ↦ ((n : ℝ) + 1) * clausenTermReal a b c n) :=
  (Hypergeometric.summable_real_succ_mul_clausen_one ha
    (add_nat_ne_zero_of_pos hb) (add_nat_ne_zero_of_pos hc)).congr fun n ↦ by
    rw [clausenTermReal_apply]

/-- Closed-form sum of `((n : ℝ) + 1) * clausenTermReal a b c n` for `a < 1`, `0 < b`, `0 < c`,
`b ≠ c`. -/
theorem hasSum_succ_mul_clausenTermReal {a b c : ℝ} (ha : a < 1) (hb : 0 < b) (hc : 0 < c)
    (hbc : b ≠ c) :
    HasSum (fun n : ℕ ↦ ((n : ℝ) + 1) * clausenTermReal a b c n)
      ((b * c / (c - b)) * Real.Gamma (1 - a) *
        ((1 - b) * Real.Gamma b / Real.Gamma (1 - a + b) -
          (1 - c) * Real.Gamma c / Real.Gamma (1 - a + c))) :=
  (Hypergeometric.hasSum_real_succ_mul_clausen_one ha (add_nat_ne_zero_of_pos hb)
    (add_nat_ne_zero_of_pos hc) hbc).congr_fun fun n ↦ by rw [clausenTermReal_apply]

/-- Summability of `clausenTermReal a b c n / ((n : ℝ) + 1)` for `a < 3` and positive `b, c`. -/
theorem summable_clausenTermReal_div_succ {a b c : ℝ} (ha : a < 3) (hb : 0 < b) (hc : 0 < c) :
    Summable (fun n : ℕ ↦ clausenTermReal a b c n / ((n : ℝ) + 1)) :=
  (Hypergeometric.summable_real_clausen_one_div_succ ha
    (add_nat_ne_zero_of_pos hb) (add_nat_ne_zero_of_pos hc)).congr fun n ↦ by
    rw [clausenTermReal_apply]

/-- Closed-form sum of `clausenTermReal a b c n / ((n : ℝ) + 1)` for `a < 3`, `a ∉ {1, 2}`,
`0 < b`, `0 < c`, `b, c ≠ 1`, `b ≠ c`. -/
theorem hasSum_clausenTermReal_div_succ {a b c : ℝ} (ha : a < 3) (ha1 : a ≠ 1) (ha2 : a ≠ 2)
    (hb1 : b ≠ 1) (hc1 : c ≠ 1) (hb : 0 < b) (hc : 0 < c) (hbc : b ≠ c) :
    HasSum (fun n : ℕ ↦ clausenTermReal a b c n / ((n : ℝ) + 1))
      ((b * c / ((a - 1) * (b - 1) * (c - 1))) *
        (Real.Gamma (2 - a) / (c - b) *
          ((c - 1) * Real.Gamma b / Real.Gamma (1 - a + b) -
            (b - 1) * Real.Gamma c / Real.Gamma (1 - a + c)) - 1)) :=
  (Hypergeometric.hasSum_real_clausen_one_div_succ ha ha1 ha2 hb1 hc1
    (add_nat_ne_zero_of_pos hb) (add_nat_ne_zero_of_pos hc) hbc).congr_fun fun n ↦ by
    rw [clausenTermReal_apply]

/-- Shifts a convergent series `HasSum g S` to `HasSum (fun n ↦ g (n + 1)) (S - g 0)`. -/
theorem hasSum_tail_one_of_hasSum {g : ℕ → ℝ} {S : ℝ} (hg : HasSum g S) :
    HasSum (fun n : ℕ ↦ g (n + 1)) (S - g 0) := by
  have ht := (hasSum_nat_add_iff' 1).mpr hg
  rwa [Finset.sum_range_one] at ht

/-- Shifted Gamma identity `Γ(x + n) = (x)_n * Γ(x)` when `x` avoids `{0, -1, ..., -(n - 1)}`. -/
theorem real_gamma_add_nat {x : ℝ} (n : ℕ) (hx : ∀ k : ℕ, k < n → x + k ≠ 0) :
    Real.Gamma (x + n) = (ascPochhammer ℝ n).eval x * Real.Gamma x := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hkx : x + (k : ℝ) ≠ 0 := hx k (Nat.lt_succ_self k)
    have hih : Real.Gamma (x + k) = (ascPochhammer ℝ k).eval x * Real.Gamma x :=
      ih fun j hj ↦ hx j (Nat.lt_trans hj (Nat.lt_succ_self k))
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc, Real.Gamma_add_one hkx, hih,
      ascPochhammer_succ_eval]
    ring

/-- Exact Gamma ratio cancellation `Γ(x) * Γ(m + 1) / Γ(x + m + 1) = m! / (x)_{m+1}` whenever
`x + n ≠ 0` for all `n : ℕ`. -/
theorem real_gamma_mul_gamma_succ_div {x : ℝ} (hx : ∀ n : ℕ, x + n ≠ 0) (m : ℕ) :
    Real.Gamma x * Real.Gamma ((m + 1 : ℕ) : ℝ) / Real.Gamma (x + ((m + 1 : ℕ) : ℝ)) =
      (m.factorial : ℝ) / (ascPochhammer ℝ (m + 1)).eval x := by
  have hGx : Real.Gamma x ≠ 0 := Real.Gamma_ne_zero fun k hk ↦ hx k (by linarith)
  have hadd : Real.Gamma (x + ((m + 1 : ℕ) : ℝ)) =
      (ascPochhammer ℝ (m + 1)).eval x * Real.Gamma x :=
    real_gamma_add_nat (m + 1) fun k _ ↦ hx k
  have hpne : ∀ t : ℕ, (ascPochhammer ℝ t).eval x ≠ 0 := fun t ↦ by
    induction t with
    | zero => simp
    | succ k ih =>
      rw [ascPochhammer_succ_eval]
      exact mul_ne_zero ih (hx k)
  nth_rw 1 [Nat.cast_add, Nat.cast_one]
  rw [Real.Gamma_nat_eq_factorial m, hadd,
    div_eq_div_iff (mul_ne_zero (hpne (m + 1)) hGx) (hpne (m + 1))]
  ring

end Papers.arxiv_1912_11821
