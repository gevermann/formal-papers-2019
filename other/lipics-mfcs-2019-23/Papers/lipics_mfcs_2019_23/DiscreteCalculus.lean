module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olivier Bournez and Arnaud Durand, "Recursion
   Schemes, Discrete Differential Equations and Characterization of Polynomial Time Computations",
   lipics-mfcs-2019-23, DOI: https://doi.org/10.4230/LIPIcs.MFCS.2019.23. Original paper copyright
   (c) the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Discrete Calculus and Discrete Linear Differential Equations

Formalizes Section 2 of *Recursion Schemes, Discrete Differential Equations and Characterization
of Polynomial Time Computations* (Bournez & Durand, MFCS 2019): discrete derivatives, discrete
integrals, the Fundamental Theorem of Finite Calculus and summation by parts, falling powers and
(possibly non-commutative) falling exponentials, IVP uniqueness over `ℕ` vs failure over `ℤ`,
and the explicit variation-of-constants formula and sup-norm growth bound for discrete linear ODEs.
-/

public section

namespace Papers.lipics_mfcs_2019_23

/-! ### Discrete derivative (Definition 2) -/

/-- The forward discrete derivative `Δ f x = f (x + 1) - f x` on `ℤ`. -/
@[expose] def discreteDeriv {G : Type*} [AddGroup G] (f : ℤ → G) (x : ℤ) : G :=
  f (x + 1) - f x

/-- The forward discrete derivative `Δ f x = f (x + 1) - f x` on `ℕ`. -/
@[expose] def discreteDerivNat {G : Type*} [AddGroup G] (f : ℕ → G) (x : ℕ) : G :=
  f (x + 1) - f x

@[simp]
theorem discreteDeriv_const {G : Type*} [AddGroup G] (c : G) (x : ℤ) :
    discreteDeriv (fun _ => c) x = 0 :=
  sub_self c

theorem discreteDerivNat_eq {G : Type*} [AddGroup G] (f : ℕ → G) (x : ℕ) :
    discreteDerivNat f x = f (x + 1) - f x := rfl

@[simp]
theorem discreteDerivNat_const {G : Type*} [AddGroup G] (c : G) (x : ℕ) :
    discreteDerivNat (fun _ => c) x = 0 :=
  sub_self c

theorem discreteDeriv_add {G : Type*} [AddCommGroup G] (f g : ℤ → G) (x : ℤ) :
    discreteDeriv (fun t => f t + g t) x = discreteDeriv f x + discreteDeriv g x := by
  simp only [discreteDeriv]; abel

theorem discreteDerivNat_add {G : Type*} [AddCommGroup G] (f g : ℕ → G) (x : ℕ) :
    discreteDerivNat (fun t => f t + g t) x = discreteDerivNat f x + discreteDerivNat g x := by
  simp only [discreteDerivNat]; abel

theorem discreteDeriv_sub {G : Type*} [AddCommGroup G] (f g : ℤ → G) (x : ℤ) :
    discreteDeriv (fun t => f t - g t) x = discreteDeriv f x - discreteDeriv g x := by
  simp only [discreteDeriv]; abel

theorem discreteDerivNat_sub {G : Type*} [AddCommGroup G] (f g : ℕ → G) (x : ℕ) :
    discreteDerivNat (fun t => f t - g t) x = discreteDerivNat f x - discreteDerivNat g x := by
  simp only [discreteDerivNat]; abel

theorem discreteDeriv_neg {G : Type*} [AddCommGroup G] (f : ℤ → G) (x : ℤ) :
    discreteDeriv (fun t => -f t) x = -discreteDeriv f x := by
  simp only [discreteDeriv]; abel

theorem discreteDeriv_smul {R G : Type*} [Ring R] [AddCommGroup G] [Module R G]
    (c : R) (f : ℤ → G) (x : ℤ) :
    discreteDeriv (fun t => c • f t) x = c • discreteDeriv f x := by
  simp only [discreteDeriv, smul_sub]

/-- Product rule for the discrete derivative over a ring. -/
theorem discreteDeriv_mul {R : Type*} [Ring R] (f g : ℤ → R) (x : ℤ) :
    discreteDeriv (fun t => f t * g t) x =
      discreteDeriv f x * g (x + 1) + f x * discreteDeriv g x := by
  simp only [discreteDeriv, sub_mul, mul_sub]
  abel

/-! ### Discrete integral (Definition 3) -/

/-- The definite discrete integral `∫_a^b f(x) δx` on `ℤ`. -/
@[expose] def discreteIntegral {G : Type*} [AddCommGroup G] (f : ℤ → G) (a b : ℤ) : G :=
  if a ≤ b then ∑ x ∈ Finset.Ico a b, f x else -∑ x ∈ Finset.Ico b a, f x

/-- The definite discrete integral on `ℕ`. -/
@[expose] def discreteIntegralNat {G : Type*} [AddCommGroup G] (f : ℕ → G) (a b : ℕ) : G :=
  if a ≤ b then ∑ x ∈ Finset.Ico a b, f x else -∑ x ∈ Finset.Ico b a, f x

theorem discreteIntegralNat_eq {G : Type*} [AddCommGroup G] (f : ℕ → G) (a b : ℕ) :
    discreteIntegralNat f a b =
      if a ≤ b then ∑ x ∈ Finset.Ico a b, f x else -∑ x ∈ Finset.Ico b a, f x := rfl

@[simp]
theorem discreteIntegral_self {G : Type*} [AddCommGroup G] (f : ℤ → G) (a : ℤ) :
    discreteIntegral f a a = 0 := by
  simp [discreteIntegral]

@[simp]
theorem discreteIntegralNat_self {G : Type*} [AddCommGroup G] (f : ℕ → G) (a : ℕ) :
    discreteIntegralNat f a a = 0 := by
  simp [discreteIntegralNat]

theorem discreteIntegral_swap {G : Type*} [AddCommGroup G] (f : ℤ → G) (a b : ℤ) :
    discreteIntegral f a b = -discreteIntegral f b a := by
  unfold discreteIntegral
  rcases lt_trichotomy a b with h | rfl | h
  · have h1 : a ≤ b := h.le
    have h2 : ¬ b ≤ a := not_le.mpr h
    simp [h1, h2]
  · simp
  · have h1 : ¬ a ≤ b := not_le.mpr h
    have h2 : b ≤ a := h.le
    simp [h1, h2]

private theorem sum_Ico_int_consecutive {G : Type*} [AddCommGroup G] (f : ℤ → G)
    {a b c : ℤ} (hab : a ≤ b) (hbc : b ≤ c) :
    (∑ x ∈ Finset.Ico a b, f x) + ∑ x ∈ Finset.Ico b c, f x = ∑ x ∈ Finset.Ico a c, f x := by
  rw [← Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive a b c),
    Finset.Ico_union_Ico_eq_Ico hab hbc]

private theorem ico_int_succ_self (b : ℤ) : Finset.Ico b (b + 1) = {b} := by
  ext z
  simp only [Finset.mem_Ico, Finset.mem_singleton]
  omega

theorem discreteIntegral_succ_right {G : Type*} [AddCommGroup G] (f : ℤ → G) (a b : ℤ)
    (h : a ≤ b) :
    discreteIntegral f a (b + 1) = discreteIntegral f a b + f b := by
  have h1 : a ≤ b + 1 := by omega
  simp only [discreteIntegral, h, h1, ↓reduceIte]
  rw [← sum_Ico_int_consecutive f h (by omega : b ≤ b + 1), ico_int_succ_self b]
  simp

theorem discreteIntegralNat_of_le {G : Type*} [AddCommGroup G] (f : ℕ → G) {a b : ℕ}
    (h : a ≤ b) :
    discreteIntegralNat f a b = ∑ x ∈ Finset.Ico a b, f x := by
  simp [discreteIntegralNat, h]

theorem discreteIntegralNat_succ_right {G : Type*} [AddCommGroup G] (f : ℕ → G) {a b : ℕ}
    (h : a ≤ b) :
    discreteIntegralNat f a (b + 1) = discreteIntegralNat f a b + f b := by
  rw [discreteIntegralNat_of_le f (by omega), discreteIntegralNat_of_le f h,
    Finset.sum_Ico_succ_top h]

theorem discreteIntegral_add {G : Type*} [AddCommGroup G] (f g : ℤ → G) (a b : ℤ) :
    discreteIntegral (fun t => f t + g t) a b =
      discreteIntegral f a b + discreteIntegral g a b := by
  unfold discreteIntegral
  split_ifs
  · exact Finset.sum_add_distrib
  · rw [Finset.sum_add_distrib, neg_add]

theorem discreteIntegral_neg {G : Type*} [AddCommGroup G] (f : ℤ → G) (a b : ℤ) :
    discreteIntegral (fun t => -f t) a b = -discreteIntegral f a b := by
  unfold discreteIntegral
  split_ifs <;> simp [Finset.sum_neg_distrib]

theorem discreteIntegral_sub {G : Type*} [AddCommGroup G] (f g : ℤ → G) (a b : ℤ) :
    discreteIntegral (fun t => f t - g t) a b =
      discreteIntegral f a b - discreteIntegral g a b := by
  simp only [sub_eq_add_neg, discreteIntegral_add, discreteIntegral_neg]

/-! ### Fundamental Theorem of Finite Calculus and Summation by Parts (Theorem 4) -/

/-- Telescoping sum of discrete derivatives over `Finset.Ico a b` on `ℤ`. -/
private theorem sum_Ico_discreteDeriv {G : Type*} [AddCommGroup G] (f : ℤ → G)
    {a b : ℤ} (h : a ≤ b) :
    ∑ x ∈ Finset.Ico a b, discreteDeriv f x = f b - f a := by
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr h)
  have hb : b = a + k := by omega
  subst hb
  induction k with
  | zero => simp
  | succ k ih =>
    have hak : a ≤ a + k := by omega
    rw [Nat.cast_succ, ← add_assoc,
      ← sum_Ico_int_consecutive (discreteDeriv f) hak (by omega : a + k ≤ a + k + 1),
      ico_int_succ_self (a + k)]
    simp only [Finset.sum_singleton]
    rw [ih hak (by omega)]
    simp only [discreteDeriv]
    abel

/-- Fundamental Theorem of Finite Calculus on `ℤ`: `∫_a^b Δ f(x) δx = f(b) - f(a)`. -/
theorem discreteIntegral_discreteDeriv {G : Type*} [AddCommGroup G] (f : ℤ → G) (a b : ℤ) :
    discreteIntegral (discreteDeriv f) a b = f b - f a := by
  unfold discreteIntegral
  split_ifs with h
  · exact sum_Ico_discreteDeriv f h
  · have hba : b ≤ a := le_of_not_ge h
    rw [sum_Ico_discreteDeriv f hba, neg_sub]

/-- Fundamental Theorem of Finite Calculus on `ℕ`. -/
theorem discreteIntegralNat_discreteDerivNat {G : Type*} [AddCommGroup G] (f : ℕ → G)
    (a b : ℕ) :
    discreteIntegralNat (discreteDerivNat f) a b = f b - f a := by
  unfold discreteIntegralNat
  split_ifs with h
  · simpa only [discreteDerivNat] using Finset.sum_Ico_sub (fun x => f x) h
  · have hsum : ∑ x ∈ Finset.Ico b a, discreteDerivNat f x = f a - f b := by
      simpa only [discreteDerivNat] using Finset.sum_Ico_sub (fun x => f x) (le_of_not_ge h)
    rw [hsum, neg_sub]

/-- Derivative of an indefinite discrete integral recovers the integrand. -/
theorem discreteDeriv_discreteIntegral {G : Type*} [AddCommGroup G] (f : ℤ → G) (a x : ℤ) :
    discreteDeriv (discreteIntegral f a) x = f x := by
  simp only [discreteDeriv]
  rcases le_or_gt a x with h | h
  · rw [discreteIntegral_succ_right f a x h]; abel
  · rw [discreteIntegral_swap f a x, discreteIntegral_swap f a (x + 1)]
    have hx : x ≤ a := h.le
    have hx1 : x + 1 ≤ a := by omega
    have h1 : x ≤ x + 1 := by omega
    unfold discreteIntegral
    simp only [hx, hx1, ↓reduceIte]
    rw [← sum_Ico_int_consecutive f h1 hx1, ico_int_succ_self x]
    simp only [Finset.sum_singleton]
    abel

/-- Summation by parts (Theorem 4):
`∫_a^b f(x) Δ g(x) δx = f(b) g(b) - f(a) g(a) - ∫_a^b Δ f(x) g(x+1) δx`. -/
theorem discreteIntegral_mul_discreteDeriv {R : Type*} [Ring R] (f g : ℤ → R) (a b : ℤ) :
    discreteIntegral (fun x => f x * discreteDeriv g x) a b =
      f b * g b - f a * g a -
        discreteIntegral (fun x => discreteDeriv f x * g (x + 1)) a b := by
  have hprod : (fun x => f x * discreteDeriv g x) =
      fun x => discreteDeriv (fun t => f t * g t) x - discreteDeriv f x * g (x + 1) := by
    funext x
    rw [discreteDeriv_mul]
    abel
  rw [hprod, discreteIntegral_sub, discreteIntegral_discreteDeriv]

/-! ### Falling powers and non-commutative falling exponentials (Definition 5) -/

/-- The falling power `x^{\underline{m}} = ∏_{i=0}^{m-1} (x - i)` on `ℤ`. -/
@[expose] def fallingPow (m : ℕ) (x : ℤ) : ℤ :=
  ∏ i ∈ Finset.range m, (x - i)

@[simp]
theorem fallingPow_zero (x : ℤ) : fallingPow 0 x = 1 := by
  simp [fallingPow]

@[simp]
theorem fallingPow_succ (m : ℕ) (x : ℤ) : fallingPow (m + 1) x = fallingPow m x * (x - m) := by
  simp [fallingPow, Finset.prod_range_succ]

/-- Discrete derivative of a falling power:
`Δ (x ↦ x^{\underline{m+1}}) = (m+1) x^{\underline{m}}`. -/
theorem discreteDeriv_fallingPow (m : ℕ) (x : ℤ) :
    discreteDeriv (fallingPow (m + 1)) x = (m + 1 : ℤ) * fallingPow m x := by
  rw [discreteDeriv]
  have hp1 : fallingPow (m + 1) (x + 1) = (x + 1) * fallingPow m x := by
    rw [fallingPow, Finset.prod_range_succ' (fun i : ℕ => x + 1 - (i : ℤ)) m]
    have hcongr :
        ∏ i ∈ Finset.range m, (x + 1 - ↑(i + 1)) = ∏ i ∈ Finset.range m, (x - (i : ℤ)) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      push_cast; ring
    rw [hcongr, ← fallingPow]
    simp [mul_comm]
  rw [hp1, fallingPow_succ]
  ring

/-- Left-ordered falling exponential product `∏_{k=b-1}^{a} (1 + A(k))` over a general
(possibly non-commutative) ring `R`, returning `1` when `b ≤ a`. -/
@[expose] def fallingExpFrom {R : Type*} [Ring R] (A : ℕ → R) (a b : ℕ) : R :=
  (List.range (b - a)).foldl (fun acc k => (1 + A (a + k)) * acc) 1

@[simp]
theorem fallingExpFrom_self {R : Type*} [Ring R] (A : ℕ → R) (a : ℕ) :
    fallingExpFrom A a a = 1 := by
  simp [fallingExpFrom]

theorem fallingExpFrom_of_le {R : Type*} [Ring R] (A : ℕ → R) {a b : ℕ} (h : b ≤ a) :
    fallingExpFrom A a b = 1 := by
  simp [fallingExpFrom, Nat.sub_eq_zero_of_le h]

theorem fallingExpFrom_succ_right {R : Type*} [Ring R] (A : ℕ → R) {a b : ℕ} (h : a ≤ b) :
    fallingExpFrom A a (b + 1) = (1 + A b) * fallingExpFrom A a b := by
  have hsub : b + 1 - a = (b - a) + 1 := by omega
  have hadd : a + (b - a) = b := by omega
  simp only [fallingExpFrom, hsub, List.range_succ, List.foldl_append, List.foldl_cons,
    List.foldl_nil, hadd]

/-- Discrete derivative of `b ↦ fallingExpFrom A a b` for `a ≤ b`. -/
theorem discreteDerivNat_fallingExpFrom {R : Type*} [Ring R] (A : ℕ → R) {a b : ℕ}
    (h : a ≤ b) :
    discreteDerivNat (fallingExpFrom A a) b = A b * fallingExpFrom A a b := by
  simp only [discreteDerivNat, fallingExpFrom_succ_right A h, add_mul, one_mul,
    add_sub_cancel_left]

/-- Falling exponential `2̄^{U(x)} = fallingExpFrom (discreteDerivNat U) 0 x` (Definition 5). -/
@[expose] def fallingExp {R : Type*} [Ring R] (U : ℕ → R) (x : ℕ) : R :=
  fallingExpFrom (discreteDerivNat U) 0 x

@[simp]
theorem fallingExp_zero {R : Type*} [Ring R] (U : ℕ → R) : fallingExp U 0 = 1 :=
  fallingExpFrom_self _ 0

theorem fallingExp_succ {R : Type*} [Ring R] (U : ℕ → R) (x : ℕ) :
    fallingExp U (x + 1) = (1 + discreteDerivNat U x) * fallingExp U x :=
  fallingExpFrom_succ_right (discreteDerivNat U) (Nat.zero_le x)

theorem discreteDerivNat_fallingExp {R : Type*} [Ring R] (U : ℕ → R) (x : ℕ) :
    discreteDerivNat (fallingExp U) x = discreteDerivNat U x * fallingExp U x :=
  discreteDerivNat_fallingExpFrom (discreteDerivNat U) (Nat.zero_le x)

/-! ### IVP Uniqueness on `ℕ` and Remarks 6–7 -/

/-- Any initial value problem `f 0 = g 0`, `Δ f x = Φ x (f x)` has at most one solution on `ℕ`. -/
theorem ivp_nat_unique {G : Type*} [AddGroup G] (Φ : ℕ → G → G) {f g : ℕ → G}
    (h0 : f 0 = g 0) (hf : ∀ x, discreteDerivNat f x = Φ x (f x))
    (hg : ∀ x, discreteDerivNat g x = Φ x (g x)) : f = g := by
  funext x
  induction x with
  | zero => exact h0
  | succ x ih =>
    have hfx : f (x + 1) = Φ x (f x) + f x := sub_eq_iff_eq_add.mp (hf x)
    have hgx : g (x + 1) = Φ x (g x) + g x := sub_eq_iff_eq_add.mp (hg x)
    rw [hfx, hgx, ih]

/-- Remark 6: `Δ f x = -f x + 1, f 0 = 0` has no solution on `ℤ`. -/
theorem ivp_int_no_solution :
    ¬ ∃ f : ℤ → ℤ, f 0 = 0 ∧ ∀ x : ℤ, discreteDeriv f x = -f x + 1 := by
  rintro ⟨f, h0, hf⟩
  have hneg1 := hf (-1)
  simp only [discreteDeriv, neg_add_cancel] at hneg1
  omega

/-- The sign indicator `sg(0) = 0`, `sg(n+1) = 1` on `ℕ`. -/
@[expose] def sgNat (n : ℕ) : ℕ :=
  if n = 0 then 0 else 1

theorem sgNat_eq (n : ℕ) : sgNat n = if n = 0 then 0 else 1 := rfl

@[simp]
theorem sgNat_zero : sgNat 0 = 0 := rfl

@[simp]
theorem sgNat_succ (n : ℕ) : sgNat (n + 1) = 1 := rfl

/-- The sign indicator `sg(z) = 1` if `0 < z` else `0` on `ℤ`. -/
@[expose] def sgInt (z : ℤ) : ℤ :=
  if 0 < z then 1 else 0

theorem sgInt_eq (z : ℤ) : sgInt z = if 0 < z then 1 else 0 := rfl

@[simp]
theorem sgInt_natCast (n : ℕ) : sgInt (n : ℤ) = (sgNat n : ℤ) := by
  cases n <;> simp [sgInt, sgNat]

/-- Remark 7: `sgNat` is the unique solution on `ℕ` to `f 0 = 0`, `Δ f x = -f x + 1`. -/
theorem sgNat_ivp :
    (sgNat 0 : ℤ) = 0 ∧
      ∀ x : ℕ, discreteDerivNat (fun n => (sgNat n : ℤ)) x = -(sgNat x : ℤ) + 1 := by
  refine ⟨rfl, fun x => ?_⟩
  cases x <;> simp [discreteDerivNat, sgNat]

/-! ### Explicit solution & norm bound for discrete linear ODEs (Lemma 9 & Remark 10) -/

private theorem mulVec_finset_sum {d : ℕ} (M : Matrix (Fin d) (Fin d) ℤ) (s : Finset ℕ)
    (v : ℕ → Fin d → ℤ) :
    M.mulVec (∑ u ∈ s, v u) = ∑ u ∈ s, M.mulVec (v u) := by
  classical
  induction s using Finset.induction with
  | empty => simp [Matrix.mulVec_zero]
  | @insert a s ha ih => simp [Finset.sum_insert ha, Matrix.mulVec_add, ih]

/-- Variation of constants for a matrix discrete linear ODE on `ℕ` (Lemma 9):
if `Δ f x = A(x) f(x) + B(x)`, then `f(x) = fallingExpFrom A 0 x · f(0) +
∑ u ∈ range x, fallingExpFrom A (u + 1) x · B(u)`. -/
theorem linearODESol_eq {d : ℕ} (A : ℕ → Matrix (Fin d) (Fin d) ℤ) (B : ℕ → Fin d → ℤ)
    (f : ℕ → Fin d → ℤ) (hode : ∀ x, discreteDerivNat f x = (A x).mulVec (f x) + B x)
    (x : ℕ) :
    f x = (fallingExpFrom A 0 x).mulVec (f 0) +
      ∑ u ∈ Finset.range x, (fallingExpFrom A (u + 1) x).mulVec (B u) := by
  induction x with
  | zero =>
    simp
  | succ x ih =>
    have hstep : f (x + 1) = (1 + A x).mulVec (f x) + B x := by
      have hx := hode x
      simp only [discreteDerivNat] at hx
      funext i
      have hi := congrFun hx i
      simp only [Pi.sub_apply, Pi.add_apply, Matrix.add_mulVec, Matrix.one_mulVec] at hi ⊢
      linarith
    rw [hstep, ih, Matrix.mulVec_add, mulVec_finset_sum]
    rw [Finset.sum_range_succ, fallingExpFrom_self, Matrix.one_mulVec]
    rw [fallingExpFrom_succ_right A (Nat.zero_le x), Matrix.mulVec_mulVec]
    have hsum :
        (∑ u ∈ Finset.range x, (1 + A x).mulVec ((fallingExpFrom A (u + 1) x).mulVec (B u))) =
          ∑ u ∈ Finset.range x, (fallingExpFrom A (u + 1) (x + 1)).mulVec (B u) := by
      refine Finset.sum_congr rfl fun u hu => ?_
      have hu' : u + 1 ≤ x := Finset.mem_range.mp hu
      rw [Matrix.mulVec_mulVec, fallingExpFrom_succ_right A hu']
    rw [hsum]
    abel

/-- Vector sup-norm `‖v‖ = max_i |v_i|` on `Fin d → ℤ`. -/
@[expose] def vecSupNorm {d : ℕ} (v : Fin d → ℤ) : ℕ :=
  Finset.univ.sup fun i => (v i).natAbs

/-- Matrix sup-norm `‖M‖ = max_{i,j} |M_{i,j}|` on `Matrix (Fin d) (Fin d) ℤ`. -/
@[expose] def matSupNorm {d : ℕ} (M : Matrix (Fin d) (Fin d) ℤ) : ℕ :=
  Finset.univ.sup fun p : Fin d × Fin d => (M p.1 p.2).natAbs

theorem vecSupNorm_eq {d : ℕ} (v : Fin d → ℤ) :
    vecSupNorm v = Finset.univ.sup fun i => (v i).natAbs := rfl

theorem matSupNorm_eq {d : ℕ} (M : Matrix (Fin d) (Fin d) ℤ) :
    matSupNorm M = Finset.univ.sup fun p : Fin d × Fin d => (M p.1 p.2).natAbs := rfl

theorem natAbs_le_vecSupNorm {d : ℕ} (v : Fin d → ℤ) (i : Fin d) :
    (v i).natAbs ≤ vecSupNorm v :=
  Finset.le_sup (f := fun j => (v j).natAbs) (Finset.mem_univ i)

theorem natAbs_le_matSupNorm {d : ℕ} (M : Matrix (Fin d) (Fin d) ℤ) (i j : Fin d) :
    (M i j).natAbs ≤ matSupNorm M :=
  Finset.le_sup (f := fun p : Fin d × Fin d => (M p.1 p.2).natAbs) (Finset.mem_univ (i, j))

theorem vecSupNorm_le {d : ℕ} {v : Fin d → ℤ} {m : ℕ}
    (h : ∀ i, (v i).natAbs ≤ m) : vecSupNorm v ≤ m :=
  Finset.sup_le fun i _ => h i

theorem vecSupNorm_add_le {d : ℕ} (u v : Fin d → ℤ) :
    vecSupNorm (u + v) ≤ vecSupNorm u + vecSupNorm v := by
  refine vecSupNorm_le fun i => ?_
  calc (u i + v i).natAbs
      ≤ (u i).natAbs + (v i).natAbs := Int.natAbs_add_le (u i) (v i)
    _ ≤ vecSupNorm u + vecSupNorm v :=
        Nat.add_le_add (natAbs_le_vecSupNorm u i) (natAbs_le_vecSupNorm v i)

theorem vecSupNorm_mulVec_le {d : ℕ} (M : Matrix (Fin d) (Fin d) ℤ) (v : Fin d → ℤ) :
    vecSupNorm (M.mulVec v) ≤ d * matSupNorm M * vecSupNorm v := by
  refine vecSupNorm_le fun i => ?_
  simp only [Matrix.mulVec, dotProduct]
  calc (∑ j : Fin d, M i j * v j).natAbs
      ≤ ∑ j : Fin d, (M i j * v j).natAbs := by
        simpa using Int.natAbs_sum_le Finset.univ (fun j => M i j * v j)
    _ = ∑ j : Fin d, (M i j).natAbs * (v j).natAbs := by
        refine Finset.sum_congr rfl fun j _ => Int.natAbs_mul (M i j) (v j)
    _ ≤ ∑ _j : Fin d, matSupNorm M * vecSupNorm v := by
        refine Finset.sum_le_sum fun j _ => ?_
        exact Nat.mul_le_mul (natAbs_le_matSupNorm M i j) (natAbs_le_vecSupNorm v j)
    _ = d * matSupNorm M * vecSupNorm v := by
        simp [Finset.sum_const, smul_eq_mul, mul_assoc]

/-- One-step sup-norm bound for `(1 + M) v + b`:
`‖(1 + M) v + b‖ ≤ (1 + d ‖M‖) ‖v‖ + ‖b‖`. -/
theorem vecSupNorm_one_add_mulVec_add_le {d : ℕ} (M : Matrix (Fin d) (Fin d) ℤ)
    (v b : Fin d → ℤ) :
    vecSupNorm ((1 + M).mulVec v + b) ≤
      (1 + d * matSupNorm M) * vecSupNorm v + vecSupNorm b := by
  rw [Matrix.add_mulVec, Matrix.one_mulVec]
  calc vecSupNorm (v + M.mulVec v + b)
      ≤ vecSupNorm (v + M.mulVec v) + vecSupNorm b := vecSupNorm_add_le _ _
    _ ≤ (vecSupNorm v + vecSupNorm (M.mulVec v)) + vecSupNorm b :=
        Nat.add_le_add_right (vecSupNorm_add_le _ _) _
    _ ≤ (vecSupNorm v + d * matSupNorm M * vecSupNorm v) + vecSupNorm b := by
        have h := vecSupNorm_mulVec_le M v
        omega
    _ = (1 + d * matSupNorm M) * vecSupNorm v + vecSupNorm b := by ring

/-- Explicit norm bound for discrete linear ODEs (Remark 10):
if `Δ f x = A x · f x + B x`, then
`‖f x‖ ≤ (∏ u < x, (1 + d ‖A u‖)) * (‖f 0‖ + ∑ u < x, ‖B u‖)`. -/
theorem vecSupNorm_linearODE_le {d : ℕ} (A : ℕ → Matrix (Fin d) (Fin d) ℤ) (B : ℕ → Fin d → ℤ)
    (f : ℕ → Fin d → ℤ) (hode : ∀ x, discreteDerivNat f x = (A x).mulVec (f x) + B x)
    (x : ℕ) :
    vecSupNorm (f x) ≤
      (∏ u ∈ Finset.range x, (1 + d * matSupNorm (A u))) *
        (vecSupNorm (f 0) + ∑ u ∈ Finset.range x, vecSupNorm (B u)) := by
  induction x with
  | zero => simp
  | succ x ih =>
    have hstep : f (x + 1) = (1 + A x).mulVec (f x) + B x := by
      have hx := hode x
      simp only [discreteDerivNat] at hx
      funext i
      have hi := congrFun hx i
      simp only [Pi.sub_apply, Pi.add_apply, Matrix.add_mulVec, Matrix.one_mulVec] at hi ⊢
      linarith
    have h1 : vecSupNorm (f (x + 1)) ≤
        (1 + d * matSupNorm (A x)) * vecSupNorm (f x) + vecSupNorm (B x) := by
      rw [hstep]
      exact vecSupNorm_one_add_mulVec_add_le (A x) (f x) (B x)
    have hprod_pos : 1 ≤ ∏ u ∈ Finset.range x, (1 + d * matSupNorm (A u)) :=
      Finset.one_le_prod fun _ _ => Nat.le_add_right 1 _
    have hcoef_pos : 1 ≤ (1 + d * matSupNorm (A x)) *
        ∏ u ∈ Finset.range x, (1 + d * matSupNorm (A u)) :=
      Nat.mul_pos (by omega) hprod_pos
    rw [Finset.prod_range_succ, Finset.sum_range_succ, mul_comm (∏ u ∈ Finset.range x, _)]
    calc vecSupNorm (f (x + 1))
        ≤ (1 + d * matSupNorm (A x)) * vecSupNorm (f x) + vecSupNorm (B x) := h1
      _ ≤ (1 + d * matSupNorm (A x)) *
            ((∏ u ∈ Finset.range x, (1 + d * matSupNorm (A u))) *
              (vecSupNorm (f 0) + ∑ u ∈ Finset.range x, vecSupNorm (B u))) +
          1 * vecSupNorm (B x) := by
          gcongr
          simp
      _ ≤ (1 + d * matSupNorm (A x)) * (∏ u ∈ Finset.range x, (1 + d * matSupNorm (A u))) *
            (vecSupNorm (f 0) + ∑ u ∈ Finset.range x, vecSupNorm (B u)) +
          ((1 + d * matSupNorm (A x)) * (∏ u ∈ Finset.range x, (1 + d * matSupNorm (A u)))) *
            vecSupNorm (B x) := by
          rw [mul_assoc]
          exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hcoef_pos) _
      _ = (1 + d * matSupNorm (A x)) * (∏ u ∈ Finset.range x, (1 + d * matSupNorm (A u))) *
            (vecSupNorm (f 0) + (∑ u ∈ Finset.range x, vecSupNorm (B u) + vecSupNorm (B x))) := by
          ring

end Papers.lipics_mfcs_2019_23
