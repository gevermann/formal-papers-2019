module

public import Papers.arxiv_1904_02151.Defs
public import Papers.arxiv_1904_02151.DoubleRootCubicSystems
public import Papers.arxiv_1904_02151.Example3System
public import PaperLib.Analysis.Polynomial.RootEvolution
public import PaperLib.Analysis.SpecialFunctions.JacobiElliptic.AnharmonicOscillator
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
# Example 4 and Section 3 Non-Vacuity Witness (`arXiv:1904.02151v1`, Subsection 3.3)

Formalization of Subsection 3.3 (Example 4: polynomiality sufficiency of Eq. 47, parameter
conditions, forward/backward ODE reductions, explicit square-root/exponential solutions, and
periodicity) plus the joint unconditional non-degenerate witness for Examples 2, 3, and 4.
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

/-! ### Subsection 3.3: Example 4 (`main.tex` lines 725–825) and Non-Vacuity Witness -/

private lemma mvPoly_ideal_decomp {R : Type*} [CommRing R] (f : MvPolynomial (Fin 2) R) :
    ∃ A B : MvPolynomial (Fin 2) R,
      f - MvPolynomial.C (MvPolynomial.eval ![0, 0] f) =
        MvPolynomial.X 0 * A + MvPolynomial.X 1 * B := by
  induction f using MvPolynomial.induction_on with
  | C a => exact ⟨0, 0, by simp⟩
  | add u v hu hv =>
      rcases hu with ⟨Au, Bu, hu⟩; rcases hv with ⟨Av, Bv, hv⟩
      exact ⟨Au + Av, Bu + Bv, by simp only [map_add]; linear_combination hu + hv⟩
  | mul_X u i hu =>
      fin_cases i
      · have hi : (⟨0, Nat.zero_lt_succ 1⟩ : Fin 2) = 0 := rfl
        exact ⟨u, 0, by rw [hi]; simp [mul_comm]⟩
      · have hi : (⟨1, Nat.one_lt_two⟩ : Fin 2) = 1 := rfl
        exact ⟨0, u, by rw [hi]; simp [mul_comm]⟩

/-- Unconditional polynomiality sufficiency of Eq. (`\label{Cond4}`, `main.tex:776–778`). -/
theorem cond4_dvd_numerators {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    (f₂ f₃ : MvPolynomial (Fin 2) R)
    (hcond : ∀ x : R,
      x * MvPolynomial.eval ![3 * x ^ 2, -x ^ 3] f₂ +
        2 * MvPolynomial.eval ![3 * x ^ 2, -x ^ 3] f₃ = 0) :
    let p₂ : MvPolynomial (Fin 2) R := MvPolynomial.X 0 * (MvPolynomial.X 0 + 2 * MvPolynomial.X 1)
    let p₃ : MvPolynomial (Fin 2) R := -(MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1)
    let g₂ := MvPolynomial.aeval ![p₂, p₃] f₂
    let g₃ := MvPolynomial.aeval ![p₂, p₃] f₃
    MvPolynomial.X 0 * (MvPolynomial.X 0 - MvPolynomial.X 1) ∣ MvPolynomial.X 0 * g₂ + 2 * g₃ ∧
      MvPolynomial.X 0 ^ 2 * (MvPolynomial.X 0 - MvPolynomial.X 1) ∣
        MvPolynomial.X 0 * MvPolynomial.X 1 * g₂ + (MvPolynomial.X 0 + MvPolynomial.X 1) * g₃ := by
  intro p₂ p₃ g₂ g₃
  let φ : MvPolynomial (Fin 2) R →ₐ[R] R[X] :=
    MvPolynomial.aeval ![3 * Polynomial.X ^ 2, -Polynomial.X ^ 3]
  have hφ_ev : ∀ (x : R) (f : MvPolynomial (Fin 2) R),
      (φ f).eval x = MvPolynomial.eval ![3 * x ^ 2, -x ^ 3] f := fun x f ↦ by
    induction f using MvPolynomial.induction_on with
    | C a => simp [φ]
    | add u v hu hv => simp only [map_add, Polynomial.eval_add] at *; rw [hu, hv]
    | mul_X u i hu => fin_cases i <;> simp [φ, hu]
  have hf₃_0 : MvPolynomial.eval ![0, 0] f₃ = 0 := by
    have h0 := hcond 0
    simp only [zero_mul, sq, mul_zero, zero_add, show (-0 ^ 3 : R) = 0 by ring] at h0
    exact (mul_eq_zero.mp h0).resolve_left (by norm_num)
  obtain ⟨A₃, B₃, hA₃B₃⟩ := mvPoly_ideal_decomp f₃
  rw [hf₃_0, map_zero, sub_zero] at hA₃B₃
  have hq₁ : φ f₂ + 6 * Polynomial.X * φ A₃ - 2 * Polynomial.X ^ 2 * φ B₃ = 0 := by
    have hXq : Polynomial.X * (φ f₂ + 6 * Polynomial.X * φ A₃ - 2 * Polynomial.X ^ 2 * φ B₃) =
        0 := Polynomial.zero_of_eval_zero _ fun x ↦ by
      simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat, hφ_ev x]
      have h3 := congrArg (MvPolynomial.eval ![3 * x ^ 2, -x ^ 3]) hA₃B₃
      simp only [map_add, map_mul, MvPolynomial.eval_X, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one] at h3
      linear_combination hcond x - 2 * h3
    exact (mul_eq_zero.mp hXq).resolve_left Polynomial.X_ne_zero
  have hf₂_0 : MvPolynomial.eval ![0, 0] f₂ = 0 := by
    have h0 := congrArg (Polynomial.eval 0) hq₁; simpa [hφ_ev 0] using h0
  obtain ⟨A₂, B₂, hA₂B₂⟩ := mvPoly_ideal_decomp f₂
  rw [hf₂_0, map_zero, sub_zero] at hA₂B₂
  have hA₃_0 : MvPolynomial.eval ![0, 0] A₃ = 0 := by
    have hXq : Polynomial.X * (3 * Polynomial.X * φ A₂ - Polynomial.X ^ 2 * φ B₂ +
        6 * φ A₃ - 2 * Polynomial.X * φ B₃) = 0 := by
      have hf₂_eq := congrArg φ hA₂B₂
      simp only [φ, map_add, map_mul, MvPolynomial.aeval_X, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one] at hf₂_eq
      linear_combination hq₁ - hf₂_eq
    have h0 := congrArg (Polynomial.eval 0) ((mul_eq_zero.mp hXq).resolve_left Polynomial.X_ne_zero)
    simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_zero, mul_zero, zero_mul,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, zero_add,
      hφ_ev 0, neg_zero] at h0
    exact (mul_eq_zero.mp h0).resolve_left (by norm_num)
  obtain ⟨A₃', B₃', hA₃'B₃'⟩ := mvPoly_ideal_decomp A₃
  rw [hA₃_0, map_zero, sub_zero] at hA₃'B₃'
  let ψ : MvPolynomial (Fin 2) R →ₐ[R] MvPolynomial (Fin 2) R := MvPolynomial.aeval ![p₂, p₃]
  have hg₂_eq : g₂ = MvPolynomial.X 0 * ((MvPolynomial.X 0 + 2 * MvPolynomial.X 1) * ψ A₂ -
      MvPolynomial.X 0 * MvPolynomial.X 1 * ψ B₂) := by
    have h := congrArg ψ hA₂B₂
    simp only [ψ, g₂, p₂, p₃, map_add, map_mul, MvPolynomial.aeval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] at h ⊢
    linear_combination h
  have hg₃_eq : g₃ = MvPolynomial.X 0 ^ 2 *
      ((MvPolynomial.X 0 + 2 * MvPolynomial.X 1) ^ 2 * ψ A₃' -
        MvPolynomial.X 0 * MvPolynomial.X 1 * (MvPolynomial.X 0 + 2 * MvPolynomial.X 1) * ψ B₃' -
        MvPolynomial.X 1 * ψ B₃) := by
    have h := congrArg ψ (show f₃ = MvPolynomial.X 0 * (MvPolynomial.X 0 * A₃' +
        MvPolynomial.X 1 * B₃') + MvPolynomial.X 1 * B₃ by rw [hA₃B₃, hA₃'B₃'])
    simp only [ψ, g₃, p₂, p₃, map_add, map_mul, MvPolynomial.aeval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] at h ⊢
    linear_combination h
  have hX1_dvd : MvPolynomial.X 0 ^ 1 ∣ MvPolynomial.X 0 * g₂ + 2 * g₃ := by
    rw [pow_one]
    refine dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_right ?_ 2)
    rw [hg₃_eq, sq]
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have hX2_dvd : MvPolynomial.X 0 ^ 2 ∣
      MvPolynomial.X 0 * MvPolynomial.X 1 * g₂ + (MvPolynomial.X 0 + MvPolynomial.X 1) * g₃ := by
    refine dvd_add ?_ ?_
    · rw [hg₂_eq, sq]
      exact ⟨MvPolynomial.X 1 * ((MvPolynomial.X 0 + 2 * MvPolynomial.X 1) * ψ A₂ -
        MvPolynomial.X 0 * MvPolynomial.X 1 * ψ B₂), by ring⟩
    · rw [hg₃_eq]; exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  have hev : ∀ (x : R) (f : MvPolynomial (Fin 2) R),
      MvPolynomial.eval (fun _ : Fin 2 ↦ x) (MvPolynomial.aeval ![p₂, p₃] f) =
        MvPolynomial.eval ![3 * x ^ 2, -x ^ 3] f := fun x f ↦ by
    have hv : ![MvPolynomial.eval (fun _ : Fin 2 ↦ x) p₂,
        MvPolynomial.eval (fun _ : Fin 2 ↦ x) p₃] = ![3 * x ^ 2, -x ^ 3] := by
      ext i; fin_cases i <;> simp [p₂, p₃] <;> ring
    rw [eval_aeval_fin2, hv]
  have hdvd1 : MvPolynomial.X 0 - MvPolynomial.X 1 ∣ MvPolynomial.X 0 * g₂ + 2 * g₃ :=
    Polynomial.X_sub_Y_dvd_of_diag_eq_zero _ fun x ↦ by
      simp only [map_add, map_mul, map_ofNat, MvPolynomial.eval_X, g₂, g₃]
      rw [hev x f₂, hev x f₃]; exact hcond x
  have hdvd2 : MvPolynomial.X 0 - MvPolynomial.X 1 ∣
      MvPolynomial.X 0 * MvPolynomial.X 1 * g₂ + (MvPolynomial.X 0 + MvPolynomial.X 1) * g₃ :=
    Polynomial.X_sub_Y_dvd_of_diag_eq_zero _ fun x ↦ by
      simp only [map_add, map_mul, MvPolynomial.eval_X, g₂, g₃]
      rw [hev x f₂, hev x f₃]; linear_combination x * hcond x
  exact ⟨by simpa only [pow_one] using dvd_X_pow_mul_X_sub_Y 1 hX1_dvd hdvd1,
    dvd_X_pow_mul_X_sub_Y 2 hX2_dvd hdvd2⟩

/-- Polynomial right-hand side representation for **Example 4** under Eq. (`\label{Cond4}`). -/
theorem cond4_exists_poly_rhs {R : Type*} [Field R] [CharZero R]
    (f₂ f₃ : MvPolynomial (Fin 2) R)
    (hcond : ∀ x : R,
      x * MvPolynomial.eval ![3 * x ^ 2, -x ^ 3] f₂ +
        2 * MvPolynomial.eval ![3 * x ^ 2, -x ^ 3] f₃ = 0) :
    ∃ P : Fin 2 → MvPolynomial (Fin 2) R, ∀ {x₁ x₂ : R}, x₁ ≠ 0 → x₁ ≠ x₂ →
      (x₁ * MvPolynomial.eval ![x₁ * (x₁ + 2 * x₂), -(x₁ ^ 2 * x₂)] f₂ +
          2 * MvPolynomial.eval ![x₁ * (x₁ + 2 * x₂), -(x₁ ^ 2 * x₂)] f₃) /
        (2 * x₁ * (x₁ - x₂)) = MvPolynomial.eval ![x₁, x₂] (P 0) ∧
      -(x₁ * x₂ * MvPolynomial.eval ![x₁ * (x₁ + 2 * x₂), -(x₁ ^ 2 * x₂)] f₂ +
          (x₁ + x₂) * MvPolynomial.eval ![x₁ * (x₁ + 2 * x₂), -(x₁ ^ 2 * x₂)] f₃) /
        (x₁ ^ 2 * (x₁ - x₂)) = MvPolynomial.eval ![x₁, x₂] (P 1) := by
  obtain ⟨⟨Q₁, hQ₁⟩, ⟨Q₂, hQ₂⟩⟩ := cond4_dvd_numerators f₂ f₃ hcond
  refine ⟨![MvPolynomial.C (2⁻¹ : R) * Q₁, -Q₂], fun {x₁ x₂} hx₁ hne ↦ ?_⟩
  have hsub : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hne
  have h2 : (2 : R) ≠ 0 := two_ne_zero
  have hev₁ := congrArg (MvPolynomial.eval ![x₁, x₂]) hQ₁
  have hev₂ := congrArg (MvPolynomial.eval ![x₁, x₂]) hQ₂
  simp only [map_add, map_mul, map_sub, map_pow, map_ofNat, MvPolynomial.eval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hev₁ hev₂
  rw [eval_aeval_fin2, eval_aeval_fin2] at hev₁ hev₂
  simp only [map_add, map_mul, map_pow, map_neg, map_ofNat, MvPolynomial.eval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hev₁ hev₂
  refine ⟨?_, ?_⟩
  · rw [hev₁]; simp only [Matrix.cons_val_zero, map_mul, MvPolynomial.eval_C]
    field_simp [h2, hx₁, hsub]
  · rw [hev₂]; simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, map_neg]
    field_simp [hx₁, hsub]

/-- Parameter condition (`main.tex:803–805`) for `auxEx4Vec`. -/
theorem example4_param_condition_iff (α₁ α₂ β₁ β₂ : ℂ) :
    (∀ x : ℂ, x * auxEx4Vec α₁ α₂ β₁ β₂ ![3 * x ^ 2, -x ^ 3] 0 +
        2 * auxEx4Vec α₁ α₂ β₁ β₂ ![3 * x ^ 2, -x ^ 3] 1 = 0) ↔
      β₁ = 3 * α₁ / 2 ∧ β₂ = 3 * α₂ / 2 := by
  constructor
  · intro h; have h1 := h 1; have h2 := h 2
    simp only [auxEx4Vec_zero, auxEx4Vec_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1 h2
    exact ⟨by linear_combination (h2 - 32 * h1) / 48, by linear_combination (8 * h1 - h2) / 144⟩
  · rintro ⟨rfl, rfl⟩ x
    simp only [auxEx4Vec_zero, auxEx4Vec_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring

/-- Forward ODE reduction for **Example 4** (`\label{Ex23}` with `a = α₁ / 2`, `b = α₂ / 2`). -/
theorem example4_to_auxEx4 {a b : ℂ} {x : ℝ → Fin 2 → ℂ} {s : Set ℝ}
    (hx : IsExample4SolOn a b x s) :
    IsAuxEx4SolOn (2 * a) (2 * b) (3 * a) (3 * b)
      (fun t ↦ ![x t 0 * (x t 0 + 2 * x t 1), -(x t 0 ^ 2 * x t 1)]) s := by
  intro t ht
  have hxt := (hasDerivAt_pi).mp (hx t ht)
  have hx₀ := hxt 0; have hx₁ := hxt 1
  simp only [example4Vec_zero, example4Vec_one] at hx₀ hx₁
  rw [hasDerivAt_fin2_iff]
  simp only [auxEx4Vec_zero, auxEx4Vec_one, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  exact ⟨(hx₀.mul (hx₀.add (hx₁.const_mul 2))).congr_deriv (by simp only [Pi.add_apply]; ring),
    ((hx₀.pow 2).mul hx₁).neg.congr_deriv (by simp only [Pi.pow_apply]; ring)⟩

/-- Backward ODE reconstruction for **Example 4** (`main.tex:818–824`) via
`x₁^3 - y₂ * x₁ - 2 * y₃ = 0` and `x₂ = -y₃ / x₁^2`. -/
theorem auxEx4_to_example4 {a b : ℂ} {y x : ℝ → Fin 2 → ℂ} {s : Set ℝ}
    (hs : IsOpen s) (hy : IsAuxEx4SolOn (2 * a) (2 * b) (3 * a) (3 * b) y s)
    (hx₀ : ∀ t ∈ s, DifferentiableAt ℝ (fun τ ↦ x τ 0) t)
    (hroot : ∀ t ∈ s, x t 0 ^ 3 - y t 0 * x t 0 - 2 * y t 1 = 0)
    (hx₁ : ∀ t ∈ s, x t 1 = -y t 1 / x t 0 ^ 2)
    (hx₀0 : ∀ t ∈ s, x t 0 ≠ 0) (hne : ∀ t ∈ s, x t 0 ≠ x t 1) :
    IsExample4SolOn a b x s := by
  intro t ht
  have hyt := (hasDerivAt_pi).mp (hy t ht)
  have hy₀ := hyt 0; have hy₁ := hyt 1
  simp only [auxEx4Vec_zero, auxEx4Vec_one] at hy₀ hy₁
  obtain ⟨hy₂₃_ev, hdx₀, hdx₁⟩ := doubleRootCubic_pairTwoThree_converse (hx₀ t ht) hy₀ hy₁
    (Filter.eventually_of_mem (hs.mem_nhds ht) hroot)
    (Filter.eventually_of_mem (hs.mem_nhds ht) hx₁) (hx₀0 t ht) (hne t ht)
  obtain ⟨hy₂_t, hy₃_t⟩ := hy₂₃_ev.self_of_nhds
  have hsub : x t 0 - x t 1 ≠ 0 := sub_ne_zero.mpr (hne t ht)
  have hx₀t : x t 0 ≠ 0 := hx₀0 t ht
  rw [hasDerivAt_fin2_iff]
  simp only [example4Vec_zero, example4Vec_one]
  refine ⟨hdx₀.congr_deriv (by rw [hy₂_t, hy₃_t]; field_simp [hx₀t, hsub]; ring),
    hdx₁.congr_deriv (by rw [hy₂_t, hy₃_t]; field_simp [hx₀t, hsub]; ring)⟩

/-- Explicit square-root branch solution for **Example 4**: any differentiable branch `ψ` with
`ψ(t)^2 = exp(2*a*t) / (1 + (b/a) * y₂₀ * (1 - exp(2*a*t)))` solves
`IsAuxEx4SolOn (2*a) (2*b) (3*a) (3*b)` and (when `y₂₀ = x₀ 0 * (x₀ 0 + 2 * x₀ 1)`)
`IsExample4SolOn a b`. -/
theorem example4_branch_sol {s : Set ℝ} (hs : IsOpen s) {a b y₂₀ : ℂ} (ha : a ≠ 0)
    {ψ : ℝ → ℂ} (hdiff : ∀ t ∈ s, DifferentiableAt ℝ ψ t)
    (hden : ∀ t ∈ s, 1 + (b / a) * y₂₀ * (1 - Complex.exp (2 * a * (t : ℂ))) ≠ 0)
    (hpow : ∀ t ∈ s, ψ t ^ 2 = Complex.exp (2 * a * (t : ℂ)) /
      (1 + (b / a) * y₂₀ * (1 - Complex.exp (2 * a * (t : ℂ))))) :
    (∀ y₃₀ : ℂ, IsAuxEx4SolOn (2 * a) (2 * b) (3 * a) (3 * b)
      (fun t ↦ ![y₂₀ * ψ t ^ 2, y₃₀ * ψ t ^ 3]) s) ∧
      (∀ x₀ : Fin 2 → ℂ, y₂₀ = x₀ 0 * (x₀ 0 + 2 * x₀ 1) →
        IsExample4SolOn a b (fun t ↦ ![x₀ 0 * ψ t, x₀ 1 * ψ t]) s) := by
  have hψ : ∀ t ∈ s, HasDerivAt ψ (ψ t * (a + b * y₂₀ * ψ t ^ 2)) t := fun t ht ↦
    hasDerivAt_rational_exp_root hs (by norm_num) ha hdiff hden
      (by simpa [Nat.cast_ofNat] using hpow) ht
  refine ⟨fun y₃₀ t ht ↦ ?_, fun x₀ hy₂₀ t ht ↦ ?_⟩
  · rw [hasDerivAt_fin2_iff]
    simp only [auxEx4Vec_zero, auxEx4Vec_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    exact ⟨(((hψ t ht).pow 2).const_mul y₂₀).congr_deriv (by ring),
      (((hψ t ht).pow 3).const_mul y₃₀).congr_deriv (by ring)⟩
  · rw [hasDerivAt_fin2_iff]
    simp only [example4Vec_zero, example4Vec_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    exact ⟨((hψ t ht).const_mul (x₀ 0)).congr_deriv (by rw [hy₂₀]; ring),
      ((hψ t ht).const_mul (x₀ 1)).congr_deriv (by rw [hy₂₀]; ring)⟩

/-- Principal `Complex.cpow` square-root factor for **Example 4** (`\label{Ex23}`). -/
@[expose]
def ex4Psi (a b y₂₀ : ℂ) (t : ℝ) : ℂ :=
  Complex.exp (a * (t : ℂ)) *
    (1 + (b / a) * y₂₀ * (1 - Complex.exp (2 * a * (t : ℂ)))) ^ (-(1 : ℂ) / 2)

@[simp]
theorem ex4Psi_apply (a b y₂₀ : ℂ) (t : ℝ) :
    ex4Psi a b y₂₀ t = Complex.exp (a * (t : ℂ)) *
      (1 + (b / a) * y₂₀ * (1 - Complex.exp (2 * a * (t : ℂ)))) ^ (-(1 : ℂ) / 2) := rfl

/-- Explicit `Complex.cpow` solution for **Example 4** on `Complex.slitPlane`. -/
theorem example4_cpow_sol {s : Set ℝ} {a b y₂₀ : ℂ} (ha : a ≠ 0)
    (hslit : ∀ t ∈ s, 1 + (b / a) * y₂₀ * (1 - Complex.exp (2 * a * (t : ℂ))) ∈
      Complex.slitPlane) :
    (∀ y₃₀ : ℂ, IsAuxEx4SolOn (2 * a) (2 * b) (3 * a) (3 * b)
      (fun t ↦ ![y₂₀ * ex4Psi a b y₂₀ t ^ 2, y₃₀ * ex4Psi a b y₂₀ t ^ 3]) s) ∧
      (∀ x₀ : Fin 2 → ℂ, y₂₀ = x₀ 0 * (x₀ 0 + 2 * x₀ 1) →
        IsExample4SolOn a b (fun t ↦ ![x₀ 0 * ex4Psi a b y₂₀ t, x₀ 1 * ex4Psi a b y₂₀ t]) s) := by
  let S : Set ℝ := {t : ℝ | 1 + (b / a) * y₂₀ * (1 - Complex.exp (2 * a * (t : ℂ))) ∈
    Complex.slitPlane}
  have hS := example4_branch_sol (Complex.isOpen_slitPlane.preimage (by fun_prop)) ha
    (fun t ht ↦ rationalExpRoot_differentiableAt 2 ht) (fun t ht ↦ Complex.slitPlane_ne_zero ht)
    (fun t _ ↦ by simpa [rationalExpRoot, Nat.cast_ofNat] using
      rationalExpRoot_pow (m := 2) (by norm_num) a b y₂₀ t)
  exact ⟨fun y₃₀ t ht ↦ hS.1 y₃₀ t (hslit t ht), fun x₀ hy₂₀ t ht ↦ hS.2 x₀ hy₂₀ t (hslit t ht)⟩

/-- Periodicity in **Example 4** when `a = I * ω` (`ω ≠ 0`): `ψ` and `x` are `T`-periodic
(`T = 2 * π / |ω|`), while `y₂` is `(T / 2)`-periodic. -/
theorem example4_branch_periodic {ω : ℝ} (hω : ω ≠ 0) (b y₂₀ y₃₀ : ℂ) (x₀ : Fin 2 → ℂ)
    {ψ : ℝ → ℂ} (hcont : Continuous ψ) (hne : ∀ t : ℝ, ψ t ≠ 0)
    (hpow : ∀ t : ℝ, ψ t ^ 2 = Complex.exp (2 * (Complex.I * (ω : ℂ)) * (t : ℂ)) /
      (1 + (b / (Complex.I * (ω : ℂ))) * y₂₀ *
        (1 - Complex.exp (2 * (Complex.I * (ω : ℂ)) * (t : ℂ))))) :
    let T : ℝ := 2 * Real.pi / |ω|
    Function.Periodic ψ T ∧ Function.Periodic (fun t ↦ y₂₀ * ψ t ^ 2) (T / 2) ∧
      Function.Periodic (fun t ↦ y₃₀ * ψ t ^ 3) T ∧
      ∀ i : Fin 2, Function.Periodic (fun t ↦ x₀ i * ψ t) T := by
  simpa [Nat.cast_ofNat] using branch_periodic_of_pow (m := 2) (by norm_num) hω b y₂₀ y₃₀ x₀
    hcont hne (by simpa [Nat.cast_ofNat] using hpow)

/-- Unconditional non-degenerate joint existence witness for **Examples 2, 3, and 4** and their
auxiliary systems. -/
theorem nonvacuity_doubleRootCubic_systems :
    (∃ (β₀ β₁ : ℂ) (s₂ : Set ℝ) (x₂ y₂ : ℝ → Fin 2 → ℂ),
      β₀ ≠ 0 ∧ β₁ ≠ 0 ∧ IsOpen s₂ ∧ (0 : ℝ) ∈ s₂ ∧
      IsAuxAnharmonicSolOn (3 * β₀ / 2) (9 * β₁ / 2) β₀ β₁ y₂ s₂ ∧
      IsExample2SolOn (-β₀ / 2) (-β₁ / 2) x₂ s₂ ∧ x₂ 0 0 ≠ x₂ 0 1) ∧
    (∃ (a₃ b₃ : ℂ) (x₃ y₃ : ℝ → Fin 2 → ℂ),
      a₃ ≠ 0 ∧ b₃ ≠ 0 ∧ IsAuxEx3SolOn a₃ b₃ (3 * a₃) (3 * b₃) y₃ Set.univ ∧
      IsExample3SolOn a₃ b₃ x₃ Set.univ ∧ x₃ 0 0 ≠ x₃ 0 1 ∧ y₃ 0 1 ≠ 0) ∧
    (∃ (a₄ b₄ : ℂ) (x₄ y₄ : ℝ → Fin 2 → ℂ),
      a₄ ≠ 0 ∧ b₄ ≠ 0 ∧ IsAuxEx4SolOn (2 * a₄) (2 * b₄) (3 * a₄) (3 * b₄) y₄ Set.univ ∧
      IsExample4SolOn a₄ b₄ x₄ Set.univ ∧ x₄ 0 0 ≠ x₄ 0 1 ∧ y₄ 0 0 ≠ 0) := by
  refine ⟨?_, ?_, ?_⟩
  · let k : ℝ := 1 / 2; let β₀r : ℝ := -5 / 3; let β₁r : ℝ := 4 / 3
    let lam : ℝ := 2 * Real.sqrt 2; let μ : ℝ := 1 / Real.sqrt 2
    have hk : k ^ 2 < 1 := by norm_num [k]
    have hβ₁r : β₁r ≠ 0 := by norm_num [β₁r]
    have hB₁r : 3 * β₁r / 4 ≠ 0 := by norm_num [β₁r]
    have hlam : lam ^ 2 = -8 * (3 * β₀r / 4) * (3 * β₁r / 4) / (1 + k ^ 2) := by
      simp only [lam, k, β₀r, β₁r, mul_pow]; norm_num
    have hμ : μ ^ 2 = -2 * (3 * β₀r / 4) * k ^ 2 / ((3 * β₁r / 4) * (1 + k ^ 2)) := by
      simp only [μ, k, β₀r, β₁r, div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    let y₂ : ℝ → Fin 2 → ℂ := fun t ↦
      ![((JacobiElliptic.realAnharmonicSnSol k lam μ 0 t : ℝ) : ℂ),
        2 * (((deriv (JacobiElliptic.realAnharmonicSnSol k lam μ 0) t : ℝ) : ℂ) -
          3 * (β₀r : ℂ) / 2) / (9 * (β₁r : ℂ))]
    have hy₂ := example2_auxAnharmonic_real_sn_sol hk hβ₁r hlam hμ (ρ := 0)
    let w : ℝ → ℂ := fun t ↦ 3 * y₂ t 1 - y₂ t 0 ^ 2
    have hw0 : w 0 = 9 / 4 := by
      have hsn0 : JacobiElliptic.realAnharmonicSnSol k lam μ 0 0 = 0 := by
        rw [JacobiElliptic.realAnharmonicSnSol_def, mul_zero, zero_add,
          TauCeti.Real.jacobiSn_zero, mul_zero]
      have hd0 : deriv (JacobiElliptic.realAnharmonicSnSol k lam μ 0) 0 = 2 := by
        rw [(JacobiElliptic.hasDerivAt_realAnharmonicSnSol hk lam μ 0 0).deriv,
          mul_zero, zero_add, TauCeti.Real.jacobiCn_zero, TauCeti.Real.jacobiDn_zero,
          mul_one, mul_one]
        simp only [μ, lam]; field_simp
      simp only [w, y₂, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hsn0,
        hd0, β₀r, β₁r]; push_cast; norm_num
    let s₂ : Set ℝ := w ⁻¹' Complex.slitPlane
    have hs₂_open : IsOpen s₂ := Complex.isOpen_slitPlane.preimage <| by
      have hy0_cont : Continuous fun t : ℝ ↦ y₂ t 0 := Complex.continuous_ofReal.comp
        (continuous_iff_continuousAt.mpr fun t ↦
          (JacobiElliptic.hasDerivAt_realAnharmonicSnSol hk lam μ 0 t).continuousAt)
      have hy1_cont : Continuous fun t : ℝ ↦ y₂ t 1 := (((Complex.continuous_ofReal.comp
        (continuous_iff_continuousAt.mpr fun t ↦
          (JacobiElliptic.hasDerivAt_deriv_realAnharmonicSnSol hk hB₁r hlam hμ (ρ :=
            0) t).continuousAt)).sub
        continuous_const).const_mul 2).div_const _
      exact (continuous_const.mul hy1_cont).sub (hy0_cont.pow 2)
    have h0_mem : (0 : ℝ) ∈ s₂ := by
      change w 0 ∈ Complex.slitPlane; rw [hw0, Complex.mem_slitPlane_iff]; left; norm_num
    let x₁ : ℝ → ℂ := fun t ↦ (-y₂ t 0 + Complex.I * w t ^ ((1 : ℂ) / 2)) / 3
    let x₂ : ℝ → Fin 2 → ℂ := fun t ↦ ![x₁ t, -y₂ t 0 - 2 * x₁ t]
    have hx₀_diff : ∀ t ∈ s₂, DifferentiableAt ℝ (fun τ ↦ x₂ τ 0) t := fun t ht ↦ by
      have hyt := (hasDerivAt_pi).mp (hy₂ t (Set.mem_univ t))
      have hcp := ((Complex.hasStrictDerivAt_cpow_const (c := (1 : ℂ) / 2) ht).hasDerivAt.scomp
        t (((hyt 1).const_mul 3).sub ((hyt 0).pow 2))).const_mul Complex.I
      exact (((hyt 0).neg.add hcp).div_const 3).differentiableAt
    have hroot : ∀ t ∈ s₂, 3 * x₂ t 0 ^ 2 + 2 * y₂ t 0 * x₂ t 0 + y₂ t 1 = 0 := fun t _ ↦ by
      have hsq : (w t ^ ((1 : ℂ) / 2)) ^ 2 = w t := by
        rw [← Complex.cpow_nat_mul]; norm_num [Complex.cpow_one]
      have hIx : (Complex.I * w t ^ ((1 : ℂ) / 2)) ^ 2 = y₂ t 0 ^ 2 - 3 * y₂ t 1 := by
        rw [mul_pow, Complex.I_sq, hsq]; dsimp [w]; ring
      simp only [x₂, Matrix.cons_val_zero, x₁]; linear_combination (1 / 3 : ℂ) * hIx
    have hne : ∀ t ∈ s₂, x₂ t 0 ≠ x₂ t 1 := fun t ht h0 ↦ by
      simp only [x₂, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, x₁] at h0
      exact (mul_ne_zero Complex.I_ne_zero (Complex.cpow_ne_zero_iff.mpr
        (Or.inl (Complex.slitPlane_ne_zero ht))))
          (by linear_combination h0 : Complex.I * w t ^ ((1 : ℂ) / 2) = 0)
    exact ⟨β₀r, β₁r, s₂, x₂, y₂, by norm_num [β₀r], by norm_num [β₁r], hs₂_open, h0_mem,
      fun t _ ↦ hy₂ t (Set.mem_univ t),
      auxAnharmonic_to_example2 hs₂_open (fun t _ ↦ hy₂ t (Set.mem_univ t)) hx₀_diff hroot
        (fun _ _ ↦ rfl) hne, hne 0 h0_mem⟩
  · obtain ⟨hy₃₀, hy, hx, _, _, _⟩ := example3_remark321_Tdiv3_witness
    refine ⟨Complex.I, 1, _, _, Complex.I_ne_zero, one_ne_zero, by simpa using hy,
      by simpa using hx, ?_, ?_⟩
    · intro h0; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0
      have hre := congrArg Complex.re h0; norm_num at hre
    · simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero,
        show (2 - 1 : ℂ) = 1 by norm_num, Complex.one_cpow, one_pow, mul_one]
      exact neg_ne_zero.mpr (mul_ne_zero two_ne_zero Complex.I_ne_zero)
  · let x₀ : Fin 2 → ℂ := ![1 / 4, 1 / 2]
    let y₂₀ : ℂ := x₀ 0 * (x₀ 0 + 2 * x₀ 1)
    have hslit : ∀ t : ℝ, 1 + (1 / Complex.I) * y₂₀ * (1 - Complex.exp (2 * Complex.I * (t : ℂ))) ∈
        Complex.slitPlane := fun t ↦ by
      rw [Complex.mem_slitPlane_iff]; left
      rw [show (1 / Complex.I) * y₂₀ = -((5 / 16 : ℝ) : ℂ) * Complex.I by
          dsimp [y₂₀, x₀]; rw [show (1 / 4 : ℂ) * (1 / 4 + 2 * (1 / 2)) = (5 / 16 : ℂ) by norm_num,
            one_div, Complex.inv_I]; push_cast; ring,
        show 2 * Complex.I * (t : ℂ) = ((2 * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.add_re, Complex.one_re, Complex.mul_re, Complex.mul_re, Complex.neg_re,
        Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
        Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
      norm_num [Complex.I_im]; linarith [Real.sin_le_one (2 * t)]
    have hsol := example4_cpow_sol (s := Set.univ) Complex.I_ne_zero (fun t _ ↦ hslit t)
    refine ⟨Complex.I, 1, _, _, Complex.I_ne_zero, one_ne_zero, hsol.1 1, hsol.2 x₀ rfl, ?_, ?_⟩
    · simp [x₀, ex4Psi_apply]
    · simp [y₂₀, x₀, ex4Psi_apply]; norm_num

end Papers.arxiv_1904_02151

end
