module

public import Papers.arxiv_1904_02151.Defs
public import Papers.arxiv_1904_02151.DoubleRootCubicSystems
public import PaperLib.Analysis.Polynomial.RootEvolution
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Connected.Clopen
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Calogero, Farrin Payandeh,
   "Solvable Dynamical Systems in the Plane with Polynomial Interactions", arXiv:1904.02151
   (v1), https://arxiv.org/abs/1904.02151. Original paper copyright (c) 2019 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

/-!
# Example 3 and Remark 3.2.1 (`arXiv:1904.02151v1`, Subsection 3.2)

Formalization of Subsection 3.2 (Example 3, polynomiality counterexample/repair for Eq. 39,
copy-paste typo in Eq. 38, sign discrepancy & repairs for `a = α₁, b = -α₂` and Eq. 44, and
Remark 3.2.1 monodromy periodicity) of Calogero and Payandeh, *Solvable Dynamical Systems in the
Plane with Polynomial Interactions* (`arXiv:1904.02151v1`).
-/

public section

noncomputable section

namespace Papers.arxiv_1904_02151

open Complex Filter Set Topology
open scoped Real Polynomial

private lemma hasDerivAt_fin2_iff {x : ℝ → Fin 2 → ℂ} {v : Fin 2 → ℂ} {t : ℝ} :
    HasDerivAt x v t ↔
      HasDerivAt (fun τ ↦ x τ 0) (v 0) t ∧ HasDerivAt (fun τ ↦ x τ 1) (v 1) t := by
  rw [hasDerivAt_pi, Fin.forall_fin_two]

private lemma eval_aeval_fin2 {R : Type*} [CommRing R]
    (p₁ p₂ : MvPolynomial (Fin 2) R) (v : Fin 2 → R) (f : MvPolynomial (Fin 2) R) :
    MvPolynomial.eval v (MvPolynomial.aeval ![p₁, p₂] f) =
      MvPolynomial.eval ![MvPolynomial.eval v p₁, MvPolynomial.eval v p₂] f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add u w hu hw => simp only [map_add] at *; rw [hu, hw]
  | mul_X u i hu => fin_cases i <;> simp [hu]

private lemma dvd_X_pow_mul_X_sub_Y {R : Type*} [CommRing R] [IsDomain R] [Infinite R]
    (k : ℕ) {P : MvPolynomial (Fin 2) R}
    (hXk : MvPolynomial.X 0 ^ k ∣ P) (hXY : MvPolynomial.X 0 - MvPolynomial.X 1 ∣ P) :
    MvPolynomial.X 0 ^ k * (MvPolynomial.X 0 - MvPolynomial.X 1) ∣ P := by
  rcases hXk with ⟨A, rfl⟩
  let toPoly : MvPolynomial (Fin 2) R →ₐ[R] R[X] :=
    MvPolynomial.aeval (fun _ : Fin 2 ↦ Polynomial.X)
  have hq_ev : ∀ (B : MvPolynomial (Fin 2) R) (x : R),
      (toPoly B).eval x = MvPolynomial.eval (fun _ : Fin 2 ↦ x) B := fun B x ↦ by
    induction B using MvPolynomial.induction_on with
    | C a => simp [toPoly]
    | add u v hu hv => simp only [map_add, Polynomial.eval_add] at *; rw [hu, hv]
    | mul_X u i hu => simp [toPoly, hu]
  have hXq : Polynomial.X * toPoly A = 0 := Polynomial.zero_of_eval_zero _ fun x ↦ by
    simp only [Polynomial.eval_mul, Polynomial.eval_X, hq_ev A x]
    by_cases hx : x = 0
    · simp [hx]
    · have h0 : MvPolynomial.eval (fun _ : Fin 2 ↦ x) (MvPolynomial.X 0 ^ k * A) = 0 := by
        rcases hXY with ⟨B, hB⟩; rw [hB]; simp [sub_self]
      rw [map_mul, map_pow, MvPolynomial.eval_X] at h0
      rw [(mul_eq_zero.mp h0).resolve_left (pow_ne_zero k hx), mul_zero]
  have hq0 : toPoly A = 0 := (mul_eq_zero.mp hXq).resolve_left Polynomial.X_ne_zero
  rcases Polynomial.X_sub_Y_dvd_of_diag_eq_zero A
    (fun x ↦ by rw [← hq_ev A x, hq0, Polynomial.eval_zero]) with ⟨B, rfl⟩
  exact ⟨B, by ring⟩

private lemma hasDerivAt_rational_exp_root {s : Set ℝ} (hs : IsOpen s) {m : ℕ} (hm : m ≠ 0)
    {a b y₀ : ℂ} (ha : a ≠ 0) {φ : ℝ → ℂ} (hdiff : ∀ t ∈ s, DifferentiableAt ℝ φ t)
    (hden : ∀ t ∈ s, 1 + (b / a) * y₀ * (1 - Complex.exp ((m : ℂ) * a * (t : ℂ))) ≠ 0)
    (hpow : ∀ t ∈ s, φ t ^ m = Complex.exp ((m : ℂ) * a * (t : ℂ)) /
      (1 + (b / a) * y₀ * (1 - Complex.exp ((m : ℂ) * a * (t : ℂ)))))
    {t : ℝ} (ht : t ∈ s) : HasDerivAt φ (φ t * (a + b * y₀ * φ t ^ m)) t := by
  let D : ℝ → ℂ := fun τ ↦ 1 + (b / a) * y₀ * (1 - Complex.exp ((m : ℂ) * a * (τ : ℂ)))
  have hDt : D t ≠ 0 := hden t ht
  have hpow_t : φ t ^ m = Complex.exp ((m : ℂ) * a * (t : ℂ)) / D t := hpow t ht
  have hφ_ne : φ t ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow hm] at hpow_t; exact div_ne_zero (Complex.exp_ne_zero _) hDt hpow_t.symm
  have hexp : HasDerivAt (fun τ : ℝ ↦ Complex.exp ((m : ℂ) * a * (τ : ℂ)))
      (Complex.exp ((m : ℂ) * a * (t : ℂ)) * ((m : ℂ) * a)) t :=
    (Complex.hasDerivAt_exp _).comp t
      (by simpa using (hasDerivAt_id t).ofReal_comp.const_mul ((m : ℂ) * a))
  have hD := ((hexp.const_sub 1).const_mul ((b / a) * y₀)).const_add 1
  have heq := (((hdiff t ht).hasDerivAt.fun_pow m).congr_of_eventuallyEq
    (Filter.eventually_of_mem (hs.mem_nhds ht) fun τ hτ ↦ (hpow τ hτ).symm)).unique
      (hexp.div hD hDt)
  have hφ_split : φ t * φ t ^ (m - 1) = φ t ^ m := by
    rcases Nat.exists_eq_succ_of_ne_zero hm with ⟨k, rfl⟩; simp [pow_succ']
  have hderiv_val : deriv φ t = φ t * (a + b * y₀ * φ t ^ m) := by
    apply mul_left_cancel₀ (mul_ne_zero (Nat.cast_ne_zero.mpr hm) (pow_ne_zero _ hφ_ne))
    · have hDt_eq : D t = (a + b * y₀ * (1 - Complex.exp ((m : ℂ) * a * (t : ℂ)))) / a := by
        dsimp [D]; field_simp [ha]
      have hnum_ne : a + b * y₀ * (1 - Complex.exp ((m : ℂ) * a * (t : ℂ))) ≠ 0 :=
        fun h0 ↦ hDt (by rw [hDt_eq, h0, zero_div])
      have hnum : (Complex.exp ((m : ℂ) * a * (t : ℂ)) * ((m : ℂ) * a) * D t -
          Complex.exp ((m : ℂ) * a * (t : ℂ)) * ((b / a) * y₀ *
            -(Complex.exp ((m : ℂ) * a * (t : ℂ)) * ((m : ℂ) * a)))) / D t ^ 2 =
          (m : ℂ) * (Complex.exp ((m : ℂ) * a * (t : ℂ)) / D t) *
            (a + b * y₀ * (Complex.exp ((m : ℂ) * a * (t : ℂ)) / D t)) := by
        rw [hDt_eq]; field_simp [ha, hnum_ne]; ring
      rw [heq, hnum, ← hpow_t, ← hφ_split]; ring
  exact hderiv_val ▸ (hdiff t ht).hasDerivAt

private def rationalExpRoot (m : ℕ) (a b y₀ : ℂ) (t : ℝ) : ℂ :=
  Complex.exp (a * (t : ℂ)) *
    (1 + (b / a) * y₀ * (1 - Complex.exp ((m : ℂ) * a * (t : ℂ)))) ^ (-(1 : ℂ) / (m : ℂ))

private lemma rationalExpRoot_pow {m : ℕ} (hm : m ≠ 0) (a b y₀ : ℂ) (t : ℝ) :
    rationalExpRoot m a b y₀ t ^ m = Complex.exp ((m : ℂ) * a * (t : ℂ)) /
      (1 + (b / a) * y₀ * (1 - Complex.exp ((m : ℂ) * a * (t : ℂ)))) := by
  have hmc : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  rw [rationalExpRoot, mul_pow, ← Complex.exp_nat_mul, ← Complex.cpow_nat_mul,
    show ((m : ℕ) : ℂ) * (a * (t : ℂ)) = (m : ℂ) * a * (t : ℂ) by ring,
    show ((m : ℕ) : ℂ) * (-(1 : ℂ) / (m : ℂ)) = -1 by field_simp [hmc],
    Complex.cpow_neg_one, ← div_eq_mul_inv]

private lemma rationalExpRoot_differentiableAt (m : ℕ) {a b y₀ : ℂ} {t : ℝ}
    (ht : 1 + (b / a) * y₀ * (1 - Complex.exp ((m : ℂ) * a * (t : ℂ))) ∈ Complex.slitPlane) :
    DifferentiableAt ℝ (rationalExpRoot m a b y₀) t := by
  have hexp1 : HasDerivAt (fun τ : ℝ ↦ Complex.exp (a * (τ : ℂ)))
      (Complex.exp (a * (t : ℂ)) * a) t :=
    (Complex.hasDerivAt_exp _).comp t (by simpa using (hasDerivAt_id t).ofReal_comp.const_mul a)
  have hexpM : HasDerivAt (fun τ : ℝ ↦ Complex.exp ((m : ℂ) * a * (τ : ℂ)))
      (Complex.exp ((m : ℂ) * a * (t : ℂ)) * ((m : ℂ) * a)) t :=
    (Complex.hasDerivAt_exp _).comp t
      (by simpa using (hasDerivAt_id t).ofReal_comp.const_mul ((m : ℂ) * a))
  have hD := ((hexpM.const_sub 1).const_mul ((b / a) * y₀)).const_add 1
  have hcpow := (Complex.hasStrictDerivAt_cpow_const (c := -(1 : ℂ) / (m : ℂ)) ht).hasDerivAt
  exact (hexp1.mul (hcpow.scomp t hD)).differentiableAt

private lemma exp_imag_period {ω : ℝ} (hω : ω ≠ 0) :
    Complex.exp (Complex.I * (ω : ℂ) * ((2 * Real.pi / |ω| : ℝ) : ℂ)) = 1 := by
  have hωc : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
  rcases lt_trichotomy ω 0 with hneg | rfl | hpos
  · rw [show Complex.I * (ω : ℂ) * ((2 * Real.pi / |ω| : ℝ) : ℂ) =
        -(2 * (Real.pi : ℂ) * Complex.I) by rw [abs_of_neg hneg]; push_cast; field_simp [hωc],
      Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]
  · exact False.elim (hω rfl)
  · rw [show Complex.I * (ω : ℂ) * ((2 * Real.pi / |ω| : ℝ) : ℂ) =
        2 * (Real.pi : ℂ) * Complex.I by rw [abs_of_pos hpos]; push_cast; field_simp [hωc],
      Complex.exp_two_pi_mul_I]

private def polyDiffFactor (x y : ℂ) : ℕ → ℂ
  | 0 => 0
  | k + 1 => polyDiffFactor x y k * x + y ^ k

private lemma polyDiffFactor_mul (x y : ℂ) (m : ℕ) :
    (x - y) * polyDiffFactor x y m = x ^ m - y ^ m := by
  induction m with
  | zero => simp [polyDiffFactor]
  | succ k ih => rw [polyDiffFactor]; linear_combination x * ih

private lemma polyDiffFactor_self (ζ : ℂ) (m : ℕ) :
    polyDiffFactor ζ ζ m = (m : ℂ) * ζ ^ (m - 1) := by
  induction m with
  | zero => simp [polyDiffFactor]
  | succ k ih =>
      rw [polyDiffFactor, ih]
      rcases k with _ | k
      · simp
      · simp only [Nat.succ_sub_one, Nat.cast_add, Nat.cast_one]; ring

private lemma periodic_of_pow_eq_periodic {m : ℕ} (hm : m ≠ 0) {P : ℝ}
    {φ : ℝ → ℂ} (hcont : Continuous φ) (hne : ∀ t : ℝ, φ t ≠ 0)
    (hpow : Function.Periodic (fun t : ℝ ↦ φ t ^ m) P) : Function.Periodic φ ((m : ℝ) * P) := by
  let q : ℝ → ℂ := fun t ↦ φ (t + P) / φ t
  have hq_cont : Continuous q := (hcont.comp (continuous_id.add continuous_const)).div hcont hne
  have hq_pow : ∀ t : ℝ, q t ^ m = 1 := fun t ↦ by
    have hp : φ (t + P) ^ m = φ t ^ m := hpow t
    dsimp [q]; rw [div_pow, hp, div_self (pow_ne_zero m (hne t))]
  let ζ : ℂ := q 0
  have hζ_pow : ζ ^ m = 1 := hq_pow 0
  have hζ_ne : ζ ≠ 0 := fun h0 ↦ by rw [h0, zero_pow hm] at hζ_pow; exact zero_ne_one hζ_pow
  have hg_cont : ∀ k : ℕ, Continuous (fun s ↦ polyDiffFactor (q s) ζ k) := fun k ↦ by
    induction k with
    | zero => exact continuous_const
    | succ k ih => exact (ih.mul hq_cont).add continuous_const
  have hU_open : IsOpen (q ⁻¹' {ζ}) := by
    rw [isOpen_iff_eventually]; intro t (ht : q t = ζ)
    have hg_ne : polyDiffFactor (q t) ζ m ≠ 0 := by
      rw [ht, polyDiffFactor_self]; exact mul_ne_zero (Nat.cast_ne_zero.mpr hm)
        (pow_ne_zero _ hζ_ne)
    filter_upwards [(hg_cont m).continuousAt.eventually_ne hg_ne] with s hgs
    have hprod := polyDiffFactor_mul (q s) ζ m
    rw [hq_pow s, hζ_pow, sub_self, mul_eq_zero] at hprod
    exact sub_eq_zero.mp (hprod.resolve_right hgs)
  have hU_univ := IsClopen.eq_univ ⟨isClosed_singleton.preimage hq_cont, hU_open⟩ ⟨0, rfl⟩
  have hstep : ∀ t : ℝ, φ (t + P) = ζ * φ t := fun t ↦ by
    have hqt : q t = ζ := by
      have hm : t ∈ q ⁻¹' {ζ} := by rw [hU_univ]; exact Set.mem_univ t
      exact hm
    exact (div_eq_iff (hne t)).mp hqt
  have hiter : ∀ (n : ℕ) (t : ℝ), φ (t + (n : ℝ) * P) = ζ ^ n * φ t := by
    intro n; induction n with
    | zero => intro t; simp
    | succ n ih =>
        intro t
        rw [show t + ((n + 1 : ℕ) : ℝ) * P = (t + (n : ℝ) * P) + P by push_cast; ring,
          hstep, ih, pow_succ']; ring
  intro t; rw [hiter m t, hζ_pow, one_mul]

private lemma branch_periodic_of_pow {m : ℕ} (hm : m ≠ 0) {ω : ℝ} (hω : ω ≠ 0)
    (b y₀ z₀ : ℂ) (x₀ : Fin 2 → ℂ) {φ : ℝ → ℂ} (hcont : Continuous φ) (hne : ∀ t : ℝ, φ t ≠ 0)
    (hpow : ∀ t : ℝ, φ t ^ m = Complex.exp ((m : ℂ) * (Complex.I * (ω : ℂ)) * (t : ℂ)) /
      (1 + (b / (Complex.I * (ω : ℂ))) * y₀ *
        (1 - Complex.exp ((m : ℂ) * (Complex.I * (ω : ℂ)) * (t : ℂ))))) :
    let T : ℝ := 2 * Real.pi / |ω|
    Function.Periodic φ T ∧ Function.Periodic (fun t ↦ y₀ * φ t ^ m) (T / m) ∧
      Function.Periodic (fun t ↦ z₀ * φ t ^ 3) T ∧
      ∀ i : Fin 2, Function.Periodic (fun t ↦ x₀ i * φ t) T := by
  intro T
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have hpow_per : Function.Periodic (fun t : ℝ ↦ φ t ^ m) (T / m) := fun t ↦ by
    dsimp only; rw [hpow (t + T / m), hpow t]
    have harg : (m : ℂ) * (Complex.I * (ω : ℂ)) * ((t + T / m : ℝ) : ℂ) =
        (m : ℂ) * (Complex.I * (ω : ℂ)) * (t : ℂ) + Complex.I * (ω : ℂ) * (T : ℂ) := by
      push_cast; field_simp [hm0]
    rw [harg, Complex.exp_add, exp_imag_period hω, mul_one]
  have hφ_per : Function.Periodic φ T := by
    have h := periodic_of_pow_eq_periodic hm hcont hne hpow_per
    rwa [mul_div_cancel₀ T hm0] at h
  exact ⟨hφ_per, fun t ↦ by dsimp only; have h := hpow_per t; dsimp only at h; rw [h],
    fun t ↦ by dsimp only; rw [hφ_per t], fun i t ↦ by dsimp only; rw [hφ_per t]⟩

/-! ### Subsection 3.2: Example 3 Discrepancies, Repairs,
  and Remark 3.2.1 (`main.tex` lines 595–720) -/

/-- Discrepancy 1 (`main.tex` Eq. `\label{Cond3}`): vanishing of
`x^2 * f₁(-3x, -x^3) - f₃(-3x, -x^3)` does not imply polynomiality without `f₃(y₁, 0) = 0`. -/
theorem cond3_insufficient_for_polynomiality :
    ∃ f₁ f₃ : MvPolynomial (Fin 2) ℂ,
      (∀ x : ℂ, x ^ 2 * MvPolynomial.eval ![-3 * x, -x ^ 3] f₁ -
        MvPolynomial.eval ![-3 * x, -x ^ 3] f₃ = 0) ∧
      ¬ (MvPolynomial.X 0 ∣
        (-(MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) ^ 2 * MvPolynomial.aeval
          ![-(2 * MvPolynomial.X 0 + MvPolynomial.X 1),
            -(MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1)] f₁ +
         MvPolynomial.aeval
          ![-(2 * MvPolynomial.X 0 + MvPolynomial.X 1),
            -(MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1)] f₃)) := by
  refine ⟨0, MvPolynomial.X 0 ^ 3 - 27 * MvPolynomial.X 1, fun x ↦ by simp; ring, ?_⟩
  rintro ⟨Q, hQ⟩
  have h0 := congrArg (MvPolynomial.eval ![0, (1 : ℂ)]) hQ
  simp at h0

private lemma X_zero_dvd_of_eval_zero {R : Type*} [CommRing R] [IsDomain R] [Infinite R]
    (P : MvPolynomial (Fin 2) R) (hP : ∀ y : R, MvPolynomial.eval ![0, y] P = 0) :
    MvPolynomial.X 0 ∣ P := by
  let e := MvPolynomial.finSuccEquiv R 1
  let toPoly : MvPolynomial (Fin 1) R →ₐ[R] R[X] :=
    MvPolynomial.aeval (fun _ : Fin 1 ↦ Polynomial.X)
  let ofPoly : R[X] →+* MvPolynomial (Fin 1) R :=
    Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)
  have hinv : ∀ u : MvPolynomial (Fin 1) R, ofPoly (toPoly u) = u := fun u ↦ by
    induction u using MvPolynomial.induction_on with
    | C a => simp [ofPoly, toPoly, Polynomial.coe_eval₂RingHom]
    | add u v hu hv => simp only [map_add] at *; rw [hu, hv]
    | mul_X u i hu =>
        fin_cases i; have hi : (⟨0, Nat.zero_lt_succ 0⟩ : Fin 1) = 0 := rfl
        have h' : ofPoly (toPoly u) = u := hu
        rw [map_mul, map_mul, h']
        simp only [ofPoly, toPoly, Polynomial.coe_eval₂RingHom, MvPolynomial.aeval_X,
          Polynomial.eval₂_X, hi]
  have hev : ∀ (u : MvPolynomial (Fin 1) R) (y : R),
      (toPoly u).eval y = MvPolynomial.eval ![y] u := fun u y ↦ by
    induction u using MvPolynomial.induction_on with
    | C a => simp [toPoly]
    | add u v hu hv => simp only [map_add, Polynomial.eval_add] at *; rw [hu, hv]
    | mul_X u i hu => fin_cases i; simp [toPoly, hu]
  have hq0 : (e P).coeff 0 = 0 := by
    rw [← hinv ((e P).coeff 0)]
    have hzero : toPoly ((e P).coeff 0) = 0 := Polynomial.zero_of_eval_zero _ fun y ↦ by
      rw [hev _ y]
      have h := MvPolynomial.eval_eq_eval_mv_eval' ![y] 0 P
      have hcons : (Fin.cons (0 : R) ![y] : Fin 2 → R) = ![0, y] := by
        ext i; fin_cases i <;> rfl
      rw [hcons, hP y, ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map] at h
      exact h.symm
    rw [hzero, map_zero]
  obtain ⟨Q, hQ⟩ := Polynomial.X_dvd_iff.mpr hq0
  exact ⟨e.symm Q, e.injective (by rw [map_mul, MvPolynomial.finSuccEquiv_X_zero,
    e.apply_symm_apply, hQ])⟩

/-- Sharp repair of Eq. (`\label{Cond3}`): adding `∀ y₁, f₃(y₁, 0) = 0` yields divisibility of
both corrected Eq. (`\label{Ex3}`) numerators by `X 0 * (X 0 - X 1)`. -/
theorem cond3_polynomiality_of_vanish_zero {R : Type*} [CommRing R] [IsDomain R] [Infinite R]
    (f₁ f₃ : MvPolynomial (Fin 2) R)
    (hcond : ∀ x : R,
      x ^ 2 * MvPolynomial.eval ![-3 * x, -x ^ 3] f₁ -
        MvPolynomial.eval ![-3 * x, -x ^ 3] f₃ = 0)
    (hvan : ∀ y₁ : R, MvPolynomial.eval ![y₁, 0] f₃ = 0) :
    let p₁ : MvPolynomial (Fin 2) R := -(2 * MvPolynomial.X 0 + MvPolynomial.X 1)
    let p₃ : MvPolynomial (Fin 2) R := -(MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1)
    let g₁ := MvPolynomial.aeval ![p₁, p₃] f₁
    let g₃ := MvPolynomial.aeval ![p₁, p₃] f₃
    MvPolynomial.X 0 * (MvPolynomial.X 0 - MvPolynomial.X 1) ∣ -(MvPolynomial.X 0 ^ 2 * g₁ - g₃) ∧
      MvPolynomial.X 0 * (MvPolynomial.X 0 - MvPolynomial.X 1) ∣
        MvPolynomial.X 0 * MvPolynomial.X 1 * g₁ - g₃ := by
  intro p₁ p₃ g₁ g₃
  have hX1 : MvPolynomial.X 1 ∣ f₃ := by
    let s := Equiv.swap (0 : Fin 2) 1
    obtain ⟨Q, hQ⟩ := X_zero_dvd_of_eval_zero (MvPolynomial.rename s f₃) fun y ↦ by
      rw [MvPolynomial.eval_rename]
      have hv : (![0, y] ∘ s : Fin 2 → R) = ![y, 0] := by ext i; fin_cases i <;> rfl
      rw [hv, hvan y]
    refine ⟨MvPolynomial.rename s Q, (MvPolynomial.renameEquiv R s).injective ?_⟩
    simp only [MvPolynomial.renameEquiv_apply, map_mul, MvPolynomial.rename_X]
    have hss : (⇑s ∘ ⇑s) = id := funext (Equiv.swap_apply_self 0 1)
    rw [show s 1 = 0 by decide, hQ, MvPolynomial.rename_rename, hss, MvPolynomial.rename_id]
    rfl
  obtain ⟨Q₃, rfl⟩ := hX1
  have hg₃ : MvPolynomial.X 0 ∣ g₃ :=
    ⟨-(MvPolynomial.X 0 * MvPolynomial.X 1) * MvPolynomial.aeval ![p₁, p₃] Q₃, by
      simp only [g₃, p₃, map_mul, MvPolynomial.aeval_X, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]; ring⟩
  have hev : ∀ (x : R) (f : MvPolynomial (Fin 2) R),
      MvPolynomial.eval (fun _ : Fin 2 ↦ x) (MvPolynomial.aeval ![p₁, p₃] f) =
        MvPolynomial.eval ![-3 * x, -x ^ 3] f := fun x f ↦ by
    have hv : ![MvPolynomial.eval (fun _ : Fin 2 ↦ x) p₁,
        MvPolynomial.eval (fun _ : Fin 2 ↦ x) p₃] = ![-3 * x, -x ^ 3] := by
      ext i; fin_cases i <;> simp [p₁, p₃] <;> ring
    rw [eval_aeval_fin2, hv]
  have hdvd1 : MvPolynomial.X 0 - MvPolynomial.X 1 ∣ -(MvPolynomial.X 0 ^ 2 * g₁ - g₃) :=
    Polynomial.X_sub_Y_dvd_of_diag_eq_zero _ fun x ↦ by
      rw [map_neg, map_sub, map_mul, map_pow, MvPolynomial.eval_X]
      dsimp only [g₁, g₃]
      rw [hev x f₁, hev x (MvPolynomial.X 1 * Q₃), hcond x, neg_zero]
  have hdvd2 : MvPolynomial.X 0 - MvPolynomial.X 1 ∣
      MvPolynomial.X 0 * MvPolynomial.X 1 * g₁ - g₃ :=
    Polynomial.X_sub_Y_dvd_of_diag_eq_zero _ fun x ↦ by
      rw [map_sub, map_mul, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_X, ← sq]
      dsimp only [g₁, g₃]
      rw [hev x f₁, hev x (MvPolynomial.X 1 * Q₃)]
      exact hcond x
  have h1 : MvPolynomial.X 0 ^ 1 ∣ -(MvPolynomial.X 0 ^ 2 * g₁ - g₃) := by
    rw [pow_one]; exact dvd_neg.mpr (dvd_sub ⟨MvPolynomial.X 0 * g₁, by ring⟩ hg₃)
  have h2 : MvPolynomial.X 0 ^ 1 ∣ MvPolynomial.X 0 * MvPolynomial.X 1 * g₁ - g₃ := by
    rw [pow_one]; exact dvd_sub ⟨MvPolynomial.X 1 * g₁, by ring⟩ hg₃
  exact ⟨by simpa only [pow_one] using dvd_X_pow_mul_X_sub_Y 1 h1 hdvd1,
    by simpa only [pow_one] using dvd_X_pow_mul_X_sub_Y 1 h2 hdvd2⟩

/-- Polynomial right-hand side representation for the corrected Eq. (`\label{Ex3}`). -/
theorem cond3_exists_poly_rhs_of_vanish_zero {R : Type*} [Field R] [Infinite R] [NeZero (2 : R)]
    (f₁ f₃ : MvPolynomial (Fin 2) R)
    (hcond : ∀ x : R,
      x ^ 2 * MvPolynomial.eval ![-3 * x, -x ^ 3] f₁ -
        MvPolynomial.eval ![-3 * x, -x ^ 3] f₃ = 0)
    (hvan : ∀ y₁ : R, MvPolynomial.eval ![y₁, 0] f₃ = 0) :
    ∃ P : Fin 2 → MvPolynomial (Fin 2) R, ∀ {x₁ x₂ : R}, x₁ ≠ 0 → x₁ ≠ x₂ →
      -(x₁ ^ 2 * MvPolynomial.eval ![-(2 * x₁ + x₂), -(x₁ ^ 2 * x₂)] f₁ -
          MvPolynomial.eval ![-(2 * x₁ + x₂), -(x₁ ^ 2 * x₂)] f₃) / (2 * x₁ * (x₁ - x₂)) =
        MvPolynomial.eval ![x₁, x₂] (P 0) ∧
      (x₁ * x₂ * MvPolynomial.eval ![-(2 * x₁ + x₂), -(x₁ ^ 2 * x₂)] f₁ -
          MvPolynomial.eval ![-(2 * x₁ + x₂), -(x₁ ^ 2 * x₂)] f₃) / (x₁ * (x₁ - x₂)) =
        MvPolynomial.eval ![x₁, x₂] (P 1) := by
  obtain ⟨⟨Q₁, hQ₁⟩, ⟨Q₂, hQ₂⟩⟩ := cond3_polynomiality_of_vanish_zero f₁ f₃ hcond hvan
  refine ⟨![MvPolynomial.C (2⁻¹ : R) * Q₁, Q₂], fun {x₁ x₂} hx₁ hne ↦ ?_⟩
  have hsub : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hne
  have h2 : (2 : R) ≠ 0 := NeZero.ne 2
  have hev₁ := congrArg (MvPolynomial.eval ![x₁, x₂]) hQ₁
  have hev₂ := congrArg (MvPolynomial.eval ![x₁, x₂]) hQ₂
  simp only [map_sub, map_mul, map_pow, map_neg, MvPolynomial.eval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one] at hev₁ hev₂
  rw [eval_aeval_fin2, eval_aeval_fin2] at hev₁ hev₂
  simp only [map_add, map_mul, map_pow, map_neg, map_ofNat, MvPolynomial.eval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hev₁ hev₂
  refine ⟨?_, ?_⟩
  · rw [hev₁]; simp only [Matrix.cons_val_zero, map_mul, MvPolynomial.eval_C]
    field_simp [h2, hx₁, hsub]
  · rw [hev₂]; simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]; field_simp [hx₁, hsub]

/-- Counterexample to the copy-paste typo in `main.tex:624–627` where the second argument of
`f₁, f₃` in `ẋ₂` was printed as `x₁^2 + 2*x₁*x₂` instead of `-x₁^2 * x₂`. -/
theorem ex3_printed_xdot2_typo_counterexample :
    let f₁ : MvPolynomial (Fin 2) ℂ := MvPolynomial.X 0
    let f₃ : MvPolynomial (Fin 2) ℂ := 3 * MvPolynomial.X 1
    (∀ x : ℂ, x ^ 2 * MvPolynomial.eval ![-3 * x, -x ^ 3] f₁ -
        MvPolynomial.eval ![-3 * x, -x ^ 3] f₃ = 0) ∧
      (∀ y₁ : ℂ, MvPolynomial.eval ![y₁, 0] f₃ = 0) ∧
      ¬ (MvPolynomial.X 0 * (MvPolynomial.X 0 - MvPolynomial.X 1) ∣
        (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) * MvPolynomial.X 1 *
          MvPolynomial.aeval ![-(2 * MvPolynomial.X 0 + MvPolynomial.X 1),
            MvPolynomial.X 0 ^ 2 + 2 * MvPolynomial.X 0 * MvPolynomial.X 1] f₁ -
        MvPolynomial.aeval ![-(2 * MvPolynomial.X 0 + MvPolynomial.X 1),
          MvPolynomial.X 0 ^ 2 + 2 * MvPolynomial.X 0 * MvPolynomial.X 1] f₃) := by
  intro f₁ f₃
  refine ⟨fun x ↦ by simp [f₁, f₃]; ring, fun y₁ ↦ by simp [f₃], ?_⟩
  rintro ⟨Q, hQ⟩
  have h0 := congrArg (MvPolynomial.eval ![1, (1 : ℂ)]) hQ
  simp [f₁, f₃] at h0
  norm_num at h0

/-- Parameter condition (`\label{betaalpha3}`, `main.tex` Eq. 42) for `auxEx3Vec`. -/
theorem example3_param_condition_iff (α₁ α₂ β₁ β₂ : ℂ) :
    (∀ x : ℂ, x ^ 2 * auxEx3Vec α₁ α₂ β₁ β₂ ![-3 * x, -x ^ 3] 0 -
        auxEx3Vec α₁ α₂ β₁ β₂ ![-3 * x, -x ^ 3] 1 = 0) ↔
      β₁ = 3 * α₁ ∧ β₂ = 3 * α₂ := by
  constructor
  · intro h; have h1 := h 1; have h2 := h 2
    simp only [auxEx3Vec_zero, auxEx3Vec_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1 h2
    exact ⟨by linear_combination (64 * h1 - h2) / 56, by linear_combination (8 * h1 - h2) / 56⟩
  · rintro ⟨rfl, rfl⟩ x
    simp only [auxEx3Vec_zero, auxEx3Vec_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring

/-- Algebraic identity showing `main.tex:673–674` (`a = α₁, b = -α₂`) turns Eq. (30) into
`example3PlusVec a b` whenever `x₁ ≠ 0` and `x₁ ≠ x₂`. -/
theorem example3_paper_sign_eq_example3PlusVec {a b : ℂ} {x : Fin 2 → ℂ}
    (hx0 : x 0 ≠ 0) (hne : x 0 ≠ x 1) :
    -(x 0 ^ 2 * auxEx3Vec a (-b) (3 * a) (-3 * b) ![-(2 * x 0 + x 1), -(x 0 ^ 2 * x 1)] 0 -
        auxEx3Vec a (-b) (3 * a) (-3 * b) ![-(2 * x 0 + x 1), -(x 0 ^ 2 * x 1)] 1) /
      (2 * x 0 * (x 0 - x 1)) = example3PlusVec a b x 0 := by
  have hsub : x 0 - x 1 ≠ 0 := sub_ne_zero.mpr hne
  simp only [auxEx3Vec_zero, auxEx3Vec_one, example3PlusVec_zero, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  field_simp [hx0, hsub]; ring

/-- Discrepancy 2 (`main.tex:673–674`): substituting `a = α₁, b = -α₂` into Eq. (30) yields
`example3PlusVec a b`, which disagrees with `example3Vec a b` (`\label{Ex22}`) for `b ≠ 0`
on the non-degenerate domain `x₁ ≠ 0, x₁ ≠ x₂`. -/
theorem example3_paper_sign_counterexample :
    ∃ (a b : ℂ) (x : Fin 2 → ℂ),
      a ≠ 0 ∧ b ≠ 0 ∧ x 0 ≠ 0 ∧ x 1 ≠ 0 ∧ x 0 ≠ x 1 ∧
      -(x 0 ^ 2 * auxEx3Vec a (-b) (3 * a) (-3 * b) ![-(2 * x 0 + x 1), -(x 0 ^ 2 * x 1)] 0 -
          auxEx3Vec a (-b) (3 * a) (-3 * b) ![-(2 * x 0 + x 1), -(x 0 ^ 2 * x 1)] 1) /
        (2 * x 0 * (x 0 - x 1)) ≠ example3Vec a b x 0 := by
  refine ⟨1, 1, ![2, 1], one_ne_zero, one_ne_zero, by norm_num, by norm_num, by norm_num, ?_⟩
  simp only [auxEx3Vec_zero, auxEx3Vec_one, example3Vec_zero, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]; norm_num

/-- Sharp Repair A (forward): `IsExample3SolOn a b x s` maps to `IsAuxEx3SolOn a b (3*a) (3*b)`. -/
theorem example3_to_auxEx3 {a b : ℂ} {x : ℝ → Fin 2 → ℂ} {s : Set ℝ}
    (hx : IsExample3SolOn a b x s) :
    IsAuxEx3SolOn a b (3 * a) (3 * b)
      (fun t ↦ ![-(2 * x t 0 + x t 1), -(x t 0 ^ 2 * x t 1)]) s := by
  intro t ht
  have hxt := (hasDerivAt_pi).mp (hx t ht)
  have hx₀ := hxt 0; have hx₁ := hxt 1
  simp only [example3Vec_zero, example3Vec_one] at hx₀ hx₁
  rw [hasDerivAt_fin2_iff]
  simp only [auxEx3Vec_zero, auxEx3Vec_one, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  exact ⟨((hx₀.const_mul 2).add hx₁).neg.congr_deriv (by ring),
    ((hx₀.pow 2).mul hx₁).neg.congr_deriv (by simp only [Pi.pow_apply]; ring)⟩

/-- Sharp Repair A (backward): `IsAuxEx3SolOn a b (3*a) (3*b) y s` reconstructs
`IsExample3SolOn a b x s` via `2 * x₁^3 + y₁ * x₁^2 - y₃ = 0` and `x₂ = -y₁ - 2 * x₁`. -/
theorem auxEx3_to_example3 {a b : ℂ} {y x : ℝ → Fin 2 → ℂ} {s : Set ℝ}
    (hs : IsOpen s) (hy : IsAuxEx3SolOn a b (3 * a) (3 * b) y s)
    (hx₀ : ∀ t ∈ s, DifferentiableAt ℝ (fun τ ↦ x τ 0) t)
    (hroot : ∀ t ∈ s, 2 * x t 0 ^ 3 + y t 0 * x t 0 ^ 2 - y t 1 = 0)
    (hx₁ : ∀ t ∈ s, x t 1 = -y t 0 - 2 * x t 0)
    (hx₀0 : ∀ t ∈ s, x t 0 ≠ 0) (hne : ∀ t ∈ s, x t 0 ≠ x t 1) :
    IsExample3SolOn a b x s := by
  intro t ht
  have hyt := (hasDerivAt_pi).mp (hy t ht)
  have hy₀ := hyt 0; have hy₁ := hyt 1
  simp only [auxEx3Vec_zero, auxEx3Vec_one] at hy₀ hy₁
  obtain ⟨hy₃_ev, hdx₀, hdx₁⟩ := doubleRootCubic_pairOneThree_converse (hx₀ t ht) hy₀ hy₁
    (Filter.eventually_of_mem (hs.mem_nhds ht) hroot)
    (Filter.eventually_of_mem (hs.mem_nhds ht) hx₁) (hx₀0 t ht) (hne t ht)
  have hy₃_t : y t 1 = -x t 0 ^ 2 * x t 1 := hy₃_ev.self_of_nhds
  have hy₁_t : y t 0 = -(2 * x t 0 + x t 1) := by linear_combination hx₁ t ht
  have hsub : x t 0 - x t 1 ≠ 0 := sub_ne_zero.mpr (hne t ht)
  have hx₀t : x t 0 ≠ 0 := hx₀0 t ht
  rw [hasDerivAt_fin2_iff]
  simp only [example3Vec_zero, example3Vec_one]
  refine ⟨hdx₀.congr_deriv (by rw [hy₁_t, hy₃_t]; field_simp [hx₀t, hsub]; ring),
    hdx₁.congr_deriv (by rw [hy₁_t, hy₃_t]; field_simp [hx₀t, hsub]; ring)⟩

/-- Sharp Repair A (general branch): any differentiable branch `φ` with
`φ(t)^3 = exp(3*a*t) / (1 + (b/a) * y₃₀ * (1 - exp(3*a*t)))` solves
`IsAuxEx3SolOn a b (3*a) (3*b)` and (when `y₃₀ = -x₀ 0 ^ 2 * x₀ 1`) `IsExample3SolOn a b`. -/
theorem example3_repaired_branch_sol {s : Set ℝ} (hs : IsOpen s) {a b y₃₀ : ℂ} (ha : a ≠ 0)
    {φ : ℝ → ℂ} (hdiff : ∀ t ∈ s, DifferentiableAt ℝ φ t)
    (hden : ∀ t ∈ s, 1 + (b / a) * y₃₀ * (1 - Complex.exp (3 * a * (t : ℂ))) ≠ 0)
    (hpow : ∀ t ∈ s, φ t ^ 3 = Complex.exp (3 * a * (t : ℂ)) /
      (1 + (b / a) * y₃₀ * (1 - Complex.exp (3 * a * (t : ℂ))))) :
    (∀ y₁₀ : ℂ, IsAuxEx3SolOn a b (3 * a) (3 * b) (fun t ↦ ![y₁₀ * φ t, y₃₀ * φ t ^ 3]) s) ∧
      (∀ x₀ : Fin 2 → ℂ, y₃₀ = -(x₀ 0 ^ 2 * x₀ 1) →
        IsExample3SolOn a b (fun t ↦ ![x₀ 0 * φ t, x₀ 1 * φ t]) s) := by
  have hφ : ∀ t ∈ s, HasDerivAt φ (φ t * (a + b * y₃₀ * φ t ^ 3)) t := fun t ht ↦
    hasDerivAt_rational_exp_root hs (by norm_num) ha hdiff hden
      (by simpa [Nat.cast_ofNat] using hpow) ht
  refine ⟨fun y₁₀ t ht ↦ ?_, fun x₀ hy₃₀ t ht ↦ ?_⟩
  · rw [hasDerivAt_fin2_iff]
    simp only [auxEx3Vec_zero, auxEx3Vec_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    exact ⟨((hφ t ht).const_mul y₁₀).congr_deriv (by ring),
      (((hφ t ht).pow 3).const_mul y₃₀).congr_deriv (by ring)⟩
  · rw [hasDerivAt_fin2_iff]
    simp only [example3Vec_zero, example3Vec_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    exact ⟨((hφ t ht).const_mul (x₀ 0)).congr_deriv (by rw [hy₃₀]; ring),
      ((hφ t ht).const_mul (x₀ 1)).congr_deriv (by rw [hy₃₀]; ring)⟩

/-- Repaired principal `Complex.cpow` cube-root factor for **Example 3** (`\label{Ex22}`). -/
@[expose]
def ex3Phi (a b y₃₀ : ℂ) (t : ℝ) : ℂ :=
  Complex.exp (a * (t : ℂ)) *
    (1 + (b / a) * y₃₀ * (1 - Complex.exp (3 * a * (t : ℂ)))) ^ (-(1 : ℂ) / 3)

@[simp]
theorem ex3Phi_apply (a b y₃₀ : ℂ) (t : ℝ) :
    ex3Phi a b y₃₀ t = Complex.exp (a * (t : ℂ)) *
      (1 + (b / a) * y₃₀ * (1 - Complex.exp (3 * a * (t : ℂ)))) ^ (-(1 : ℂ) / 3) := rfl

/-- Explicit `Complex.cpow` solution for repaired **Example 3** on `Complex.slitPlane`. -/
theorem example3_repaired_cpow_sol {s : Set ℝ} {a b y₃₀ : ℂ} (ha : a ≠ 0)
    (hslit : ∀ t ∈ s, 1 + (b / a) * y₃₀ * (1 - Complex.exp (3 * a * (t : ℂ))) ∈
      Complex.slitPlane) :
    (∀ y₁₀ : ℂ, IsAuxEx3SolOn a b (3 * a) (3 * b)
      (fun t ↦ ![y₁₀ * ex3Phi a b y₃₀ t, y₃₀ * ex3Phi a b y₃₀ t ^ 3]) s) ∧
      (∀ x₀ : Fin 2 → ℂ, y₃₀ = -(x₀ 0 ^ 2 * x₀ 1) →
        IsExample3SolOn a b (fun t ↦ ![x₀ 0 * ex3Phi a b y₃₀ t, x₀ 1 * ex3Phi a b y₃₀ t]) s) := by
  let S : Set ℝ := {t : ℝ | 1 + (b / a) * y₃₀ * (1 - Complex.exp (3 * a * (t : ℂ))) ∈
    Complex.slitPlane}
  have hS := example3_repaired_branch_sol (Complex.isOpen_slitPlane.preimage (by fun_prop)) ha
    (fun t ht ↦ rationalExpRoot_differentiableAt 3 ht) (fun t ht ↦ Complex.slitPlane_ne_zero ht)
    (fun t _ ↦ by simpa [rationalExpRoot, Nat.cast_ofNat] using
      rationalExpRoot_pow (m := 3) (by norm_num) a b y₃₀ t)
  exact ⟨fun y₁₀ t ht ↦ hS.1 y₁₀ t (hslit t ht), fun x₀ hy₃₀ t ht ↦ hS.2 x₀ hy₃₀ t (hslit t ht)⟩

/-- Literal Eq. (`\label{phi}`) cube-root factor from `main.tex:693–694`. -/
@[expose]
def ex3PaperPhi (a b y₃₀ : ℂ) (t : ℝ) : ℂ :=
  ex3Phi a (-b) y₃₀ t

theorem ex3PaperPhi_eq_ex3Phi (a b y₃₀ : ℂ) :
    ex3PaperPhi a b y₃₀ = ex3Phi a (-b) y₃₀ := rfl

/-- Sharp Repair B (general branch): literal Eq. (`\label{phi}`) solves
`IsAuxEx3SolOn a (-b) (3*a) (-3*b)` and `IsExample3PlusSolOn a b`. -/
theorem example3_paper_phi_branch_sol {s : Set ℝ} (hs : IsOpen s) {a b y₃₀ : ℂ} (ha : a ≠ 0)
    {φ : ℝ → ℂ} (hdiff : ∀ t ∈ s, DifferentiableAt ℝ φ t)
    (hden : ∀ t ∈ s, 1 - (b / a) * y₃₀ * (1 - Complex.exp (3 * a * (t : ℂ))) ≠ 0)
    (hpow : ∀ t ∈ s, φ t ^ 3 = Complex.exp (3 * a * (t : ℂ)) /
      (1 - (b / a) * y₃₀ * (1 - Complex.exp (3 * a * (t : ℂ))))) :
    (∀ y₁₀ : ℂ, IsAuxEx3SolOn a (-b) (3 * a) (-3 * b)
      (fun t ↦ ![y₁₀ * φ t, y₃₀ * φ t ^ 3]) s) ∧
      (∀ x₀ : Fin 2 → ℂ, y₃₀ = -(x₀ 0 ^ 2 * x₀ 1) →
        IsExample3PlusSolOn a b (fun t ↦ ![x₀ 0 * φ t, x₀ 1 * φ t]) s) := by
  have h := example3_repaired_branch_sol hs ha hdiff
    (fun t ht ↦ by rw [show (1 + (-b) / a * y₃₀ * (1 - Complex.exp (3 * a * (t : ℂ))) : ℂ) =
      1 - b / a * y₃₀ * (1 - Complex.exp (3 * a * (t : ℂ))) by ring]; exact hden t ht)
    (fun t ht ↦ by rw [show (1 + (-b) / a * y₃₀ * (1 - Complex.exp (3 * a * (t : ℂ))) : ℂ) =
      1 - b / a * y₃₀ * (1 - Complex.exp (3 * a * (t : ℂ))) by ring]; exact hpow t ht)
  refine ⟨fun y₁₀ t ht ↦ ?_, fun x₀ hy₃₀ t ht ↦ ?_⟩
  · have h1 := h.1 y₁₀ t ht; rwa [show (3 * (-b) : ℂ) = -3 * b by ring] at h1
  · have hxt := (hasDerivAt_pi).mp (h.2 x₀ hy₃₀ t ht)
    rw [hasDerivAt_fin2_iff]
    simp only [example3PlusVec_zero, example3PlusVec_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have h₀ := hxt 0; have h₁ := hxt 1
    simp only [example3Vec_zero, example3Vec_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] at h₀ h₁
    exact ⟨h₀.congr_deriv (by ring), h₁.congr_deriv (by ring)⟩

/-- Sharp Repair B (`Complex.cpow` branch): literal `ex3PaperPhi` solves
`IsAuxEx3SolOn a (-b) (3*a) (-3*b)` and `IsExample3PlusSolOn a b` on `Complex.slitPlane`. -/
theorem example3_paper_phi_cpow_sol {s : Set ℝ} {a b y₃₀ : ℂ} (ha : a ≠ 0)
    (hslit : ∀ t ∈ s, 1 - (b / a) * y₃₀ * (1 - Complex.exp (3 * a * (t : ℂ))) ∈
      Complex.slitPlane) :
    (∀ y₁₀ : ℂ, IsAuxEx3SolOn a (-b) (3 * a) (-3 * b)
      (fun t ↦ ![y₁₀ * ex3PaperPhi a b y₃₀ t, y₃₀ * ex3PaperPhi a b y₃₀ t ^ 3]) s) ∧
      (∀ x₀ : Fin 2 → ℂ, y₃₀ = -(x₀ 0 ^ 2 * x₀ 1) →
        IsExample3PlusSolOn a b
          (fun t ↦ ![x₀ 0 * ex3PaperPhi a b y₃₀ t, x₀ 1 * ex3PaperPhi a b y₃₀ t]) s) := by
  have hslit' : ∀ t ∈ s, 1 + ((-b) / a) * y₃₀ * (1 - Complex.exp (3 * a * (t : ℂ))) ∈
      Complex.slitPlane := fun t ht ↦ by
    rw [show (1 + (-b) / a * y₃₀ * (1 - Complex.exp (3 * a * (t : ℂ))) : ℂ) =
      1 - b / a * y₃₀ * (1 - Complex.exp (3 * a * (t : ℂ))) by ring]; exact hslit t ht
  have h := example3_repaired_cpow_sol ha hslit'
  refine ⟨fun y₁₀ t ht ↦ ?_, fun x₀ hy₃₀ t ht ↦ ?_⟩
  · have h1 := h.1 y₁₀ t ht; rwa [show (3 * (-b) : ℂ) = -3 * b by ring] at h1
  · have hxt := (hasDerivAt_pi).mp (h.2 x₀ hy₃₀ t ht)
    rw [hasDerivAt_fin2_iff]
    simp only [example3PlusVec_zero, example3PlusVec_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, ex3PaperPhi_eq_ex3Phi]
    have h₀ := hxt 0; have h₁ := hxt 1
    simp only [example3Vec_zero, example3Vec_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] at h₀ h₁
    exact ⟨h₀.congr_deriv (by ring), h₁.congr_deriv (by ring)⟩

/-- Remark 3.2.1 (`main.tex:707–720`): for `a = I * ω` (`ω ≠ 0`), `y₃(t)` is `(T / 3)`-periodic
and `T`-periodic where `T = 2 * π / |ω|`. -/
theorem example3_y3_periodic_third {ω : ℝ} (hω : ω ≠ 0) (b y₃₀ : ℂ) :
    let T : ℝ := 2 * Real.pi / |ω|
    let y₃ : ℝ → ℂ := fun t ↦ y₃₀ * Complex.exp (3 * (Complex.I * (ω : ℂ)) * (t : ℂ)) /
      (1 + (b / (Complex.I * (ω : ℂ))) * y₃₀ *
        (1 - Complex.exp (3 * (Complex.I * (ω : ℂ)) * (t : ℂ))))
    Function.Periodic y₃ (T / 3) ∧ Function.Periodic y₃ T := by
  intro T y₃
  have hexp3 : Function.Periodic (fun t : ℝ ↦ Complex.exp (3 * (Complex.I * (ω : ℂ)) * (t : ℂ)))
      (T / 3) := fun t ↦ by
    dsimp only
    rw [show 3 * (Complex.I * (ω : ℂ)) * ((t + T / 3 : ℝ) : ℂ) =
        3 * (Complex.I * (ω : ℂ)) * (t : ℂ) + Complex.I * (ω : ℂ) * (T : ℂ) by push_cast; ring,
      Complex.exp_add, exp_imag_period hω, mul_one]
  have hy3_third : Function.Periodic y₃ (T / 3) := fun t ↦ by
    dsimp [y₃]; have h := hexp3 t; dsimp only at h; rw [h]
  exact ⟨hy3_third, by simpa [T, mul_div_cancel₀] using hy3_third.nat_mul 3⟩

/-- Remark 3.2.1 monodromy periodicity: any continuous nonvanishing branch `φ : ℝ → ℂ` solving
`φ(t)^3 = exp(3*I*ω*t) / (1 + (b/(I*ω))*y₃₀*(1 - exp(3*I*ω*t)))` is `T`-periodic (`T = 2*π/|ω|`),
so `y₁(t) = y₁₀ * φ(t)` and `x_n(t) = x₀ n * φ(t)` are `T`-periodic. -/
theorem example3_branch_periodic {ω : ℝ} (hω : ω ≠ 0) (b y₁₀ y₃₀ : ℂ) (x₀ : Fin 2 → ℂ)
    {φ : ℝ → ℂ} (hcont : Continuous φ) (hne : ∀ t : ℝ, φ t ≠ 0)
    (hpow : ∀ t : ℝ, φ t ^ 3 = Complex.exp (3 * (Complex.I * (ω : ℂ)) * (t : ℂ)) /
      (1 + (b / (Complex.I * (ω : ℂ))) * y₃₀ *
        (1 - Complex.exp (3 * (Complex.I * (ω : ℂ)) * (t : ℂ))))) :
    let T : ℝ := 2 * Real.pi / |ω|
    Function.Periodic φ T ∧ Function.Periodic (fun t ↦ y₁₀ * φ t) T ∧
      ∀ i : Fin 2, Function.Periodic (fun t ↦ x₀ i * φ t) T := by
  have h := branch_periodic_of_pow (m := 3) (by norm_num) hω b y₃₀ y₁₀ x₀ hcont hne
    (by simpa [Nat.cast_ofNat] using hpow)
  exact ⟨h.1, fun t ↦ by dsimp only; rw [h.1 t], h.2.2.2⟩

/-- Remark 3.2.1 witness (i): concrete non-degenerate global solution where `y₁` and `x` are
`T`-periodic and NOT `(T / 3)`-periodic. -/
theorem example3_remark321_T_not_Tdiv3_witness :
    let ω : ℝ := 1; let a : ℂ := Complex.I * (ω : ℂ); let b : ℂ := 1
    let T : ℝ := 2 * Real.pi / |ω|; let x₀ : Fin 2 → ℂ := ![1 / 2, 1]
    let y₁₀ : ℂ := -(2 * x₀ 0 + x₀ 1); let y₃₀ : ℂ := -(x₀ 0 ^ 2 * x₀ 1)
    let φ : ℝ → ℂ := ex3Phi a b y₃₀
    let y : ℝ → Fin 2 → ℂ := fun t ↦ ![y₁₀ * φ t, y₃₀ * φ t ^ 3]
    let x : ℝ → Fin 2 → ℂ := fun t ↦ ![x₀ 0 * φ t, x₀ 1 * φ t]
    IsAuxEx3SolOn a b (3 * a) (3 * b) y Set.univ ∧ IsExample3SolOn a b x Set.univ ∧
      Function.Periodic (fun t ↦ y t 0) T ∧ ¬ Function.Periodic (fun t ↦ y t 0) (T / 3) ∧
      (∀ i : Fin 2, Function.Periodic (fun t ↦ x t i) T) ∧ x 0 0 ≠ x 0 1 := by
  intro ω a b T x₀ y₁₀ y₃₀ φ y x
  have ha : a ≠ 0 := by simp [a, ω]
  have hcoeff : (b / a) * y₃₀ = ((1 / 4 : ℝ) : ℂ) * Complex.I := by simp [a, b, ω, y₃₀, x₀]; ring
  have hslit : ∀ t : ℝ, 1 + (b / a) * y₃₀ * (1 - Complex.exp (3 * a * (t : ℂ))) ∈
      Complex.slitPlane := fun t ↦ by
    rw [hcoeff, Complex.mem_slitPlane_iff]; left
    rw [show 3 * a * (t : ℂ) = ((3 * t : ℝ) : ℂ) * Complex.I by simp [a, ω]; ring_nf,
      Complex.add_re, Complex.one_re, Complex.mul_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    norm_num [Complex.I_im]; linarith [Real.neg_one_le_sin (3 * t)]
  have hsol := example3_repaired_cpow_sol (s := Set.univ) ha (fun t _ ↦ hslit t)
  have hcont : Continuous φ := by
    dsimp [φ, ex3Phi]
    exact (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
      ((continuous_const.add (continuous_const.mul (continuous_const.sub
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))))).cpow
          continuous_const (fun t ↦ hslit t))
  have hne : ∀ t : ℝ, φ t ≠ 0 := fun t ↦ by
    dsimp [φ, ex3Phi]
    exact mul_ne_zero (Complex.exp_ne_zero _) (Complex.cpow_ne_zero_iff.mpr
      (Or.inl (Complex.slitPlane_ne_zero (hslit t))))
  have hpow : ∀ t : ℝ, φ t ^ 3 = Complex.exp (3 * a * (t : ℂ)) /
      (1 + (b / a) * y₃₀ * (1 - Complex.exp (3 * a * (t : ℂ)))) := fun t ↦ by
    simpa [φ, ex3Phi, rationalExpRoot, Nat.cast_ofNat] using
      rationalExpRoot_pow (m := 3) (by norm_num) a b y₃₀ t
  have hper := example3_branch_periodic (ω := 1) one_ne_zero b y₁₀ y₃₀ x₀ hcont hne hpow
  refine ⟨hsol.1 y₁₀, hsol.2 x₀ rfl, fun t ↦ by dsimp [y]; rw [hper.1 t], ?_,
    fun i t ↦ by dsimp [x]; rw [hper.1 t], ?_⟩
  · intro hper3
    have h0 := hper3 0; simp only [y, Matrix.cons_val_zero, zero_add] at h0
    have hy₁₀ : y₁₀ ≠ 0 := by simp [y₁₀, x₀]
    have hφ_eq : φ (T / 3) = φ 0 := mul_left_cancel₀ hy₁₀ h0
    have hexpT : Complex.exp (3 * a * ((T / 3 : ℝ) : ℂ)) = 1 := by
      rw [show 3 * a * ((T / 3 : ℝ) : ℂ) = 2 * (Real.pi : ℂ) * Complex.I by
        simp [a, ω, T]; ring, Complex.exp_two_pi_mul_I]
    have hφT : φ (T / 3) = Complex.exp (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) := by
      dsimp [φ, ex3Phi]; rw [hexpT, sub_self, mul_zero, add_zero, Complex.one_cpow, mul_one]
      congr 1; simp [a, ω, T]; ring
    rw [hφT, show φ 0 = 1 by simp [φ, ex3Phi_apply]] at hφ_eq
    have hre := congrArg Complex.re hφ_eq
    rw [Complex.exp_ofReal_mul_I_re, Complex.one_re] at hre
    have hcos := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
      ⟨by positivity, by linarith [Real.pi_pos]⟩ (by positivity : (0 : ℝ) < 2 * Real.pi / 3)
    rw [Real.cos_zero] at hcos; exact hcos.ne hre
  · simp [x, x₀, φ]

/-- Remark 3.2.1 witness (ii): concrete non-degenerate global solution with `y₃₀ ≠ 0` where a
non-constant differentiable branch `φ` solves the ODE and is `(T / 3)`-periodic. -/
theorem example3_remark321_Tdiv3_witness :
    let ω : ℝ := 1; let a : ℂ := Complex.I * (ω : ℂ); let b : ℂ := 1
    let T : ℝ := 2 * Real.pi / |ω|; let x₀ : Fin 2 → ℂ := ![1, 2 * Complex.I]
    let y₁₀ : ℂ := -(2 * x₀ 0 + x₀ 1); let y₃₀ : ℂ := -(x₀ 0 ^ 2 * x₀ 1)
    let φ : ℝ → ℂ := fun t ↦ (2 - Complex.exp (-3 * Complex.I * (t : ℂ))) ^ (-(1 : ℂ) / 3)
    let y : ℝ → Fin 2 → ℂ := fun t ↦ ![y₁₀ * φ t, y₃₀ * φ t ^ 3]
    let x : ℝ → Fin 2 → ℂ := fun t ↦ ![x₀ 0 * φ t, x₀ 1 * φ t]
    y₃₀ ≠ 0 ∧ IsAuxEx3SolOn a b (3 * a) (3 * b) y Set.univ ∧ IsExample3SolOn a b x Set.univ ∧
      Function.Periodic (fun t ↦ y t 0) (T / 3) ∧
      (∀ i : Fin 2, Function.Periodic (fun t ↦ x t i) (T / 3)) ∧ y (Real.pi / 3) 0 ≠ y 0 0 := by
  intro ω a b T x₀ y₁₀ y₃₀ φ y x
  have ha : a ≠ 0 := by simp [a, ω]
  have hy₃₀ : y₃₀ ≠ 0 := by simp [y₃₀, x₀]
  have h1 : (b / a) * y₃₀ = -2 := by
    have haI : a = Complex.I := by simp [a, ω]
    rw [haI]; dsimp [b, y₃₀, x₀]
    calc (1 / Complex.I) * -(1 ^ 2 * (2 * Complex.I))
        = -2 * (Complex.I / Complex.I) := by ring
      _ = -2 := by rw [div_self Complex.I_ne_zero, mul_one]
  let w : ℝ → ℂ := fun t ↦ 2 - Complex.exp (-3 * Complex.I * (t : ℂ))
  have hw_slit : ∀ t : ℝ, w t ∈ Complex.slitPlane := fun t ↦ by
    rw [Complex.mem_slitPlane_iff]; left
    rw [show w t = 2 - Complex.exp (((-3 * t : ℝ) : ℂ) * Complex.I) by
        dsimp [w]; push_cast; ring_nf,
      Complex.sub_re, Complex.re_ofNat, Complex.exp_ofReal_mul_I_re]
    linarith [Real.cos_le_one (-3 * t)]
  have hdiff : ∀ t ∈ (Set.univ : Set ℝ), DifferentiableAt ℝ φ t := fun t _ ↦ by
    have hexp : HasDerivAt (fun τ : ℝ ↦ Complex.exp (-3 * Complex.I * (τ : ℂ)))
        (Complex.exp (-3 * Complex.I * (t : ℂ)) * (-3 * Complex.I)) t :=
      (Complex.hasDerivAt_exp _).comp t
        (by simpa using (hasDerivAt_id t).ofReal_comp.const_mul (-3 * Complex.I))
    exact ((Complex.hasStrictDerivAt_cpow_const (c := -(1 : ℂ) / 3)
      (hw_slit t)).hasDerivAt.scomp t (hexp.const_sub 2)).differentiableAt
  have hexp1 : ∀ t : ℝ, Complex.exp (3 * a * (t : ℂ)) * Complex.exp (-3 * Complex.I * (t : ℂ)) =
      1 := fun t ↦ by
    rw [← Complex.exp_add, show 3 * a * (t : ℂ) + -3 * Complex.I * (t : ℂ) = 0 by simp [a, ω],
      Complex.exp_zero]
  have hmul : ∀ t : ℝ, (1 + (b / a) * y₃₀ * (1 - Complex.exp (3 * a * (t : ℂ)))) *
      Complex.exp (-3 * Complex.I * (t : ℂ)) = w t := fun t ↦ by
    rw [h1, show (1 + (-2 : ℂ) * (1 - Complex.exp (3 * a * (t : ℂ)))) *
        Complex.exp (-3 * Complex.I * (t : ℂ)) =
        2 * (Complex.exp (3 * a * (t : ℂ)) * Complex.exp (-3 * Complex.I * (t : ℂ))) -
        Complex.exp (-3 * Complex.I * (t : ℂ)) by ring, hexp1 t, mul_one]
  have hden : ∀ t ∈ (Set.univ : Set ℝ),
      1 + (b / a) * y₃₀ * (1 - Complex.exp (3 * a * (t : ℂ))) ≠ 0 := fun t _ h0 ↦ by
    have hmt := hmul t; rw [h0, zero_mul] at hmt
    exact Complex.slitPlane_ne_zero (hw_slit t) hmt.symm
  have hpow : ∀ t ∈ (Set.univ : Set ℝ), φ t ^ 3 = Complex.exp (3 * a * (t : ℂ)) /
      (1 + (b / a) * y₃₀ * (1 - Complex.exp (3 * a * (t : ℂ)))) := fun t _ ↦ by
    have hcp : φ t ^ 3 = (w t)⁻¹ := by
      dsimp [φ, w]; rw [← Complex.cpow_nat_mul]; norm_num [Complex.cpow_neg_one]
    have hprod : (1 + (b / a) * y₃₀ * (1 - Complex.exp (3 * a * (t : ℂ)))) =
        w t * Complex.exp (3 * a * (t : ℂ)) := by
      calc (1 + (b / a) * y₃₀ * (1 - Complex.exp (3 * a * (t : ℂ))))
          = (1 + (b / a) * y₃₀ * (1 - Complex.exp (3 * a * (t : ℂ)))) *
              (Complex.exp (3 * a * (t : ℂ)) * Complex.exp (-3 * Complex.I * (t : ℂ))) := by
            rw [hexp1 t, mul_one]
        _ = ((1 + (b / a) * y₃₀ * (1 - Complex.exp (3 * a * (t : ℂ)))) *
              Complex.exp (-3 * Complex.I * (t : ℂ))) * Complex.exp (3 * a * (t : ℂ)) := by
            ring
        _ = w t * Complex.exp (3 * a * (t : ℂ)) := by rw [hmul t]
    rw [hcp, eq_div_iff (hden t (Set.mem_univ t)), hprod, ← mul_assoc,
      inv_mul_cancel₀ (Complex.slitPlane_ne_zero (hw_slit t)), one_mul]
  have hsol := example3_repaired_branch_sol isOpen_univ ha hdiff hden hpow
  have hφ_per : Function.Periodic φ (T / 3) := fun t ↦ by
    dsimp [φ]
    rw [show -3 * Complex.I * ((t + T / 3 : ℝ) : ℂ) =
        -3 * Complex.I * (t : ℂ) + -(2 * (Real.pi : ℂ) * Complex.I) by simp [T, ω]; ring,
      Complex.exp_add, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one, mul_one]
  refine ⟨hy₃₀, hsol.1 y₁₀, hsol.2 x₀ rfl, fun t ↦ by simp [y, hφ_per t],
    fun i t ↦ by simp [x, hφ_per t], ?_⟩
  intro heq; simp only [y, Matrix.cons_val_zero] at heq
  have hy₁₀ : y₁₀ ≠ 0 := fun h0 ↦ by have hre := congrArg Complex.re h0; simp [y₁₀, x₀] at hre
  have hpow3 := congrArg (· ^ 3) (mul_left_cancel₀ hy₁₀ heq)
  rw [hpow _ (Set.mem_univ _), hpow _ (Set.mem_univ _)] at hpow3
  have hexp_pi : Complex.exp (3 * a * ((Real.pi / 3 : ℝ) : ℂ)) = -1 := by
    have hsq : Complex.exp ((Real.pi : ℂ) * Complex.I) ^ 2 = 1 := by
      rw [← Complex.exp_nat_mul, show ((2 : ℕ) : ℂ) * ((Real.pi : ℂ) * Complex.I) =
        2 * (Real.pi : ℂ) * Complex.I by ring, Complex.exp_two_pi_mul_I]
    have hne1 : Complex.exp ((Real.pi : ℂ) * Complex.I) ≠ 1 := fun h1 ↦ by
      have hre := congrArg Complex.re h1
      rw [Complex.exp_ofReal_mul_I_re, Complex.one_re] at hre
      have hcos := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
        ⟨Real.pi_pos.le, le_rfl⟩ Real.pi_pos
      rw [Real.cos_zero] at hcos; exact hcos.ne hre
    have hpi : Complex.exp ((Real.pi : ℂ) * Complex.I) = -1 := eq_neg_of_add_eq_zero_left
      (((mul_eq_zero.mp (by linear_combination hsq : (Complex.exp ((Real.pi : ℂ) * Complex.I) - 1) *
        (Complex.exp ((Real.pi : ℂ) * Complex.I) + 1) = 0))).resolve_left (sub_ne_zero.mpr hne1))
    rw [show 3 * a * ((Real.pi / 3 : ℝ) : ℂ) = (Real.pi : ℂ) * Complex.I by simp [a, ω]; ring, hpi]
  rw [h1, hexp_pi] at hpow3; norm_num at hpow3

end Papers.arxiv_1904_02151

end
