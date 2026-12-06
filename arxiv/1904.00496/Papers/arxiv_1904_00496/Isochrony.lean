module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Calogero, Farrin Payandeh,
   "Polynomials with Multiple Zeros and Solvable Dynamical Systems including Models in the Plane
   with Polynomial Interactions", arXiv:1904.00496 (arXiv:1904.00496v1),
   https://arxiv.org/abs/1904.00496v1, DOI: https://doi.org/10.1063/1.5082249. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_1904_00496.QuadraticReshuffle

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Connected.Basic

/-!
# Topological Monodromy and Rational Isochrony (`arXiv:1904.00496v1`)

Continuous $q$-th-root branch monodromy periodicity and rational isochrony for the autonomous
linear-plus-quadratic planar ODE systems of Remarks 5-2 and 5-4 in Section 5 of
`arXiv:1904.00496v1`, together with a global non-coalescent periodic trajectory witness, proved
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1904_00496.periodic_of_continuous_pow_eq`: continuous nowhere-vanishing $q$-th
  roots of $T$-periodic complex functions on $\mathbb{R}$ are $(q \cdot T)$-periodic.
- `Papers.arxiv_1904_00496.isochronous_exponent_eq_rat`: rationality of the Remark A.2-1
  integrating-factor exponent when $a_2 / b_2 \in \mathbb{Q}$.
- `Papers.arxiv_1904_00496.isochronous_remarkA21_periodic`: global rational isochrony for
  Remark 5-2 ($a = i \omega$, $\omega \neq 0$, $a_2 / b_2 = p / q$).
- `Papers.arxiv_1904_00496.isochronous_remark54_periodic`: global rational isochrony for
  invertible linear reshuffles (Remark 5-4).
- `Papers.arxiv_1904_00496.isochronous_rational_ode_witness`: global smooth non-coalescent
  periodic solution witness ($X_1(t) \neq X_2(t)$ for all $t \in \mathbb{R}$).

## Source correspondence

Anchored to `main.tex` (`arXiv:1904.00496v1`, Section 5, Remarks 5-2 and 5-4: Eqs. (74)–(75)
(`5Xx`, `5Isochr`, `main.tex:1941–1949`) and Eqs. (80a)–(80b) (`5Zz`, `52zndot`,
`main.tex:2046–2053`); lines 1938–1960 and 2042–2056).

## Formalization Notes

None (builds on the repaired exponential time-change of `QuadraticReshuffle.lean`).
-/

public section

namespace Papers.arxiv_1904_00496

open Complex

/-- Topological monodromy periodicity along $\mathbb{R}$: if $w : \mathbb{R} \to \mathbb{C}$ is
continuous and nowhere vanishing, and satisfies $w(t)^q = F(t)$ for all $t \in \mathbb{R}$
with $q > 0$ and $F$ periodic of period $T$, then $w$ is periodic of period $q \cdot T$. -/
theorem periodic_of_continuous_pow_eq {w F : ℝ → ℂ} {q : ℕ} {T : ℝ}
    (hq : 0 < q) (hw_cont : Continuous w) (hw_ne : ∀ t, w t ≠ 0)
    (hpow : ∀ t, w t ^ q = F t) (hper : Function.Periodic F T) :
    Function.Periodic w ((q : ℝ) * T) := by
  let φ : ℝ → ℂ := fun t ↦ w (t + T) / w t
  have hφ_cont : Continuous φ :=
    (hw_cont.comp (continuous_id.add continuous_const)).div hw_cont hw_ne
  have hφ_pow : ∀ t, φ t ^ q = 1 := by
    intro t
    have hFt_ne : F t ≠ 0 := by
      rw [← hpow t]
      exact pow_ne_zero q (hw_ne t)
    dsimp only [φ]
    rw [div_pow, hpow (t + T), hpow t, hper t, div_self hFt_ne]
  have hP_ne : (Polynomial.X ^ q - (1 : Polynomial ℂ)) ≠ 0 := by
    intro h0
    have hc := congrArg (fun p : Polynomial ℂ ↦ p.coeff q) h0
    simp [Polynomial.coeff_one, hq.ne'] at hc
  let S : Finset ℂ := (Polynomial.X ^ q - (1 : Polynomial ℂ)).roots.toFinset
  have hmemS : ∀ t, φ t ∈ S := by
    intro t
    refine Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP_ne).mpr ?_)
    simp [Polynomial.IsRoot, hφ_pow t]
  let ζ₀ : ℂ := φ 0
  let U : Set ℝ := φ ⁻¹' {ζ₀}
  let V : Set ℝ := φ ⁻¹' ((S : Set ℂ) \ {ζ₀})
  have hU : IsClosed U := isClosed_singleton.preimage hφ_cont
  have hV : IsClosed V := S.finite_toSet.sdiff.isClosed.preimage hφ_cont
  have hUV : Set.univ ⊆ U ∪ V := by
    intro t _
    by_cases ht : φ t = ζ₀
    · exact Or.inl ht
    · exact Or.inr ⟨hmemS t, ht⟩
  have hdisj : Disjoint U V := by
    rw [Set.disjoint_iff]
    intro t ⟨htU, htV⟩
    exact htV.2 htU
  have hsub : Set.univ ⊆ U ∨ Set.univ ⊆ V :=
    (isPreconnected_iff_subset_of_fully_disjoint_closed isClosed_univ).mp
      isPreconnected_univ U V hU hV hUV hdisj
  have hconst : ∀ t, φ t = ζ₀ := by
    rcases hsub with hsubU | hsubV
    · exact fun t ↦ hsubU (Set.mem_univ t)
    · exfalso
      have h0 : (0 : ℝ) ∈ V := hsubV (Set.mem_univ 0)
      exact h0.2 rfl
  have hstep : ∀ t, w (t + T) = ζ₀ * w t := by
    intro t
    have h := hconst t
    dsimp only [φ] at h
    exact (div_eq_iff (hw_ne t)).mp h
  have hmul_step : ∀ n : ℕ, ∀ t : ℝ, w (t + (n : ℝ) * T) = ζ₀ ^ n * w t := by
    intro n
    induction n with
    | zero =>
      intro t
      simp
    | succ n ih =>
      intro t
      have harg : t + ((n + 1 : ℕ) : ℝ) * T = (t + (n : ℝ) * T) + T := by
        push_cast
        ring
      rw [harg, hstep, ih, pow_succ', mul_assoc]
  intro t
  rw [hmul_step q t, hφ_pow 0, one_mul]

/-- Rationality of the monodromy exponent in the explicit solution of the base quadratic system:
when $a_2 / b_2 = p / q$ with $p, q \in \mathbb{Z}$, $b_2 \neq 0$, $q \neq 0$, and $p + 4 q \neq 0$,
the exponent $-\beta_2 / \alpha_2 = -(-2 a_2) / (-(a_2 + 4 b_2)) = -2 a_2 / (a_2 + 4 b_2)$ equals
the rational number $(-2 p) / (p + 4 q)$. -/
theorem isochronous_exponent_eq_rat {a₂ b₂ : ℂ} {p q : ℤ}
    (hb₂ : b₂ ≠ 0) (hq : (q : ℂ) ≠ 0) (hpq : (p : ℂ) + 4 * (q : ℂ) ≠ 0)
    (hrat : a₂ / b₂ = (p : ℂ) / (q : ℂ)) :
    -(-2 * a₂) / (-(a₂ + 4 * b₂)) = (-2 * (p : ℂ)) / ((p : ℂ) + 4 * (q : ℂ)) := by
  have ha₂ : a₂ = (p : ℂ) * b₂ / (q : ℂ) := by
    have h1 : a₂ = (p : ℂ) / (q : ℂ) * b₂ := (div_eq_iff hb₂).mp hrat
    rw [h1]
    ring
  rw [ha₂]
  have hden : (p : ℂ) * b₂ / (q : ℂ) + 4 * b₂ ≠ 0 := by
    intro h0
    apply mul_ne_zero hpq hb₂
    have h2 : ((p : ℂ) * b₂ / (q : ℂ) + 4 * b₂) * (q : ℂ) = 0 := by rw [h0, zero_mul]
    field_simp [hq] at h2
    linear_combination h2
  field_simp [hq, hpq, hden, hb₂]

private lemma eq_of_hasDerivAt_zero_complex {f : ℝ → ℂ}
    (hf : ∀ s : ℝ, HasDerivAt f 0 s) (t : ℝ) : f t = f 0 := by
  have hnorm : ‖f t - f 0‖ ≤ 0 * ‖t - 0‖ :=
    Convex.norm_image_sub_le_of_norm_deriv_le
      (fun s _ ↦ (hf s).differentiableAt)
      (fun s _ ↦ by simp [(hf s).deriv])
      convex_univ (Set.mem_univ 0) (Set.mem_univ t)
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hnorm
  exact hnorm

private lemma linear_ode_sol_eq {φ v : ℝ → ℂ} (hφ : Continuous φ)
    (hv : ∀ t : ℝ, HasDerivAt v (φ t * v t) t) (t : ℝ) :
    v t = v 0 * Complex.exp (∫ s in (0 : ℝ)..t, φ s) := by
  let Φ : ℝ → ℂ := fun u ↦ ∫ s in (0 : ℝ)..u, -φ s
  have hcont : Continuous fun s ↦ -φ s := hφ.neg
  have hΦ : ∀ u : ℝ, HasDerivAt Φ (-φ u) u := fun u ↦
    intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 u)
      hcont.stronglyMeasurable.stronglyMeasurableAtFilter hcont.continuousAt
  have hzero : ∀ u : ℝ, HasDerivAt (fun s ↦ Complex.exp (Φ s) * v s) 0 u := by
    intro u
    have hmul := (hΦ u).cexp.mul (hv u)
    convert hmul using 1
    simp only [Φ]
    ring
  have hconst := eq_of_hasDerivAt_zero_complex hzero t
  have hΦ0 : Φ 0 = 0 := by simp [Φ]
  rw [hΦ0, Complex.exp_zero, one_mul] at hconst
  have hΦneg : -Φ t = ∫ s in (0 : ℝ)..t, φ s := by
    simp only [Φ, intervalIntegral.integral_neg, neg_neg]
  calc
    v t = Complex.exp (-Φ t) * (Complex.exp (Φ t) * v t) := by
      rw [← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
    _ = Complex.exp (-Φ t) * v 0 := by rw [hconst]
    _ = v 0 * Complex.exp (∫ s in (0 : ℝ)..t, φ s) := by rw [hΦneg, mul_comm]

private lemma hasDerivAt_zpow_ne {f : ℝ → ℂ} {f' : ℂ} {t : ℝ} (k : ℤ)
    (hf : HasDerivAt f f' t) (hne : f t ≠ 0) :
    HasDerivAt (fun s ↦ f s ^ k) ((k : ℂ) * f t ^ (k - 1) * f') t := by
  cases k with
  | ofNat n =>
    cases n with
    | zero => simpa using hasDerivAt_const t (1 : ℂ)
    | succ m =>
      have hfun : (fun s ↦ f s ^ Int.ofNat (m + 1)) = fun s ↦ f s ^ (m + 1) := by
        ext s; exact zpow_natCast (f s) (m + 1)
      have hsub : Int.ofNat (m + 1) - 1 = (m : ℤ) := by
        rw [Int.ofNat_eq_natCast]; omega
      have hderiv : ((Int.ofNat (m + 1) : ℤ) : ℂ) * f t ^ (Int.ofNat (m + 1) - 1) * f' =
          ((m + 1 : ℕ) : ℂ) * f t ^ (m + 1 - 1) * f' := by
        rw [hsub, zpow_natCast]; simp
      rw [hfun, hderiv]
      exact hf.pow (m + 1)
  | negSucc n =>
    have hfun : (fun s ↦ f s ^ Int.negSucc n) = fun s ↦ (f s ^ (n + 1))⁻¹ := by
      ext s
      exact zpow_negSucc (f s) n
    rw [hfun]
    have hinv := (hf.pow (n + 1)).inv (pow_ne_zero (n + 1) hne)
    convert hinv using 1
    have hsub : Int.negSucc n - 1 = -((n + 2 : ℕ) : ℤ) := by omega
    rw [hsub, zpow_neg, zpow_natCast]
    simp only [Pi.pow_apply]
    push_cast
    field_simp [hne]
    ring

private lemma zpow_prod_deriv_zero {w u ePos y₁ : ℝ → ℂ} {y₁₀ a₂ b₂ : ℂ} {p q : ℤ}
    (hw_ne : ∀ t, w t ≠ 0) (hu_ne : ∀ t, u t ≠ 0)
    (hw : ∀ t, HasDerivAt w ((-2 * a₂ * ePos t * y₁ t) * w t) t)
    (hu : ∀ t, HasDerivAt u ((a₂ + 4 * b₂) * y₁₀ * ePos t) t)
    (hy₁u : ∀ t, y₁ t * u t = y₁₀)
    (hrel : ((p : ℂ) + 4 * (q : ℂ)) * (-2 * a₂) + 2 * (p : ℂ) * (a₂ + 4 * b₂) = 0) :
    ∀ t : ℝ, HasDerivAt (fun s ↦ w s ^ (p + 4 * q) * u s ^ (2 * p)) 0 t := by
  intro t
  have hmul := (hasDerivAt_zpow_ne (p + 4 * q) (hw t) (hw_ne t)).mul
    (hasDerivAt_zpow_ne (2 * p) (hu t) (hu_ne t))
  convert hmul using 1
  have hw_s : w t ^ (p + 4 * q - 1) * w t = w t ^ (p + 4 * q) := by
    rw [← zpow_add_one₀ (hw_ne t)]; congr 1; omega
  have hu_s : u t ^ (2 * p - 1) * u t = u t ^ (2 * p) := by
    rw [← zpow_add_one₀ (hu_ne t)]; congr 1; omega
  have hp1 : ((p + 4 * q : ℤ) : ℂ) = (p : ℂ) + 4 * (q : ℂ) := by push_cast; rfl
  have hp2 : ((2 * p : ℤ) : ℂ) = 2 * (p : ℂ) := by push_cast; rfl
  rw [hp1, hp2, ← hu_s]
  have h1 : ((p : ℂ) + 4 * (q : ℂ)) * w t ^ (p + 4 * q - 1) * ((-2 * a₂ * ePos t * y₁ t) * w t) *
        (u t ^ (2 * p - 1) * u t) =
      (w t ^ (p + 4 * q - 1) * w t) * u t ^ (2 * p - 1) * ePos t *
        (((p : ℂ) + 4 * (q : ℂ)) * (-2 * a₂) * (y₁ t * u t)) := by
    ring
  rw [h1, hw_s, hy₁u t]
  linear_combination -w t ^ (p + 4 * q) * u t ^ (2 * p - 1) * ePos t * y₁₀ * hrel

private lemma hasDerivAt_exp_I_mul_ofReal (ω t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * (ω : ℂ) * (s : ℂ)))
      (Complex.I * (ω : ℂ) * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ Complex.I * (ω : ℂ) * (s : ℂ))
      (Complex.I * (ω : ℂ)) t := by
    have h := (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (Complex.I * (ω : ℂ))
    simpa [mul_comm, mul_left_comm, mul_assoc] using h
  simpa [mul_comm] using hlin.cexp

private lemma hasDerivAt_tau_I_mul {ω : ℝ} (hω : ω ≠ 0) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦
      (Complex.exp (Complex.I * (ω : ℂ) * (s : ℂ)) - 1) / (Complex.I * (ω : ℂ)))
      (Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))) t := by
  have hωc : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
  have h1 := ((hasDerivAt_exp_I_mul_ofReal ω t).sub_const 1).div_const (Complex.I * (ω : ℂ))
  convert h1 using 1
  field_simp [Complex.I_ne_zero, hωc]

private lemma hasDerivAt_exp_neg_mul {ω : ℝ} {X : ℝ → ℂ} {Q : ℂ} {t : ℝ}
    (hX : HasDerivAt X (Complex.I * (ω : ℂ) * X t + Q) t) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (-(Complex.I * (ω : ℂ) * (s : ℂ))) * X s)
      (Complex.exp (-(Complex.I * (ω : ℂ) * (t : ℂ))) * Q) t := by
  have hneg : HasDerivAt (fun s : ℝ ↦ Complex.exp (-(Complex.I * (ω : ℂ) * (s : ℂ))))
      (-(Complex.I * (ω : ℂ)) * Complex.exp (-(Complex.I * (ω : ℂ) * (t : ℂ)))) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ -(Complex.I * (ω : ℂ) * (s : ℂ)))
        (-(Complex.I * (ω : ℂ))) t := by
      have h := (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-(Complex.I * (ω : ℂ)))
      simpa [mul_comm, mul_left_comm, mul_assoc] using h
    simpa [mul_comm] using hlin.cexp
  convert hneg.mul hX using 1
  ring

private lemma exp_neg_mul_base_ode {ω : ℝ} {a₂ b₂ : ℂ} {X₁ X₂ : ℝ → ℂ}
    (hX₁ : ∀ t : ℝ, HasDerivAt X₁
      (Complex.I * (ω : ℂ) * X₁ t + (quadCoeffBase a₂ b₂).rhs1 (X₁ t) (X₂ t)) t)
    (hX₂ : ∀ t : ℝ, HasDerivAt X₂
      (Complex.I * (ω : ℂ) * X₂ t + (quadCoeffBase a₂ b₂).rhs2 (X₁ t) (X₂ t)) t) :
    let ePos : ℝ → ℂ := fun t ↦ Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))
    let eNeg : ℝ → ℂ := fun t ↦ Complex.exp (-(Complex.I * (ω : ℂ) * (t : ℂ)))
    let x₁ : ℝ → ℂ := fun t ↦ eNeg t * X₁ t
    let x₂ : ℝ → ℂ := fun t ↦ eNeg t * X₂ t
    (∀ t : ℝ, HasDerivAt x₁ (ePos t * (quadCoeffBase a₂ b₂).rhs1 (x₁ t) (x₂ t)) t) ∧
      (∀ t : ℝ, HasDerivAt x₂ (ePos t * (quadCoeffBase a₂ b₂).rhs2 (x₁ t) (x₂ t)) t) := by
  intro ePos eNeg x₁ x₂
  have h10 : ∀ t : ℝ, eNeg t * ePos t = 1 := fun t ↦ by
    simp only [eNeg, ePos, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  constructor <;> intro t
  · convert hasDerivAt_exp_neg_mul (hX₁ t) using 1
    have hmul := (quadCoeffBase a₂ b₂).rhs1_mul (eNeg t) (X₁ t) (X₂ t)
    change ePos t * (quadCoeffBase a₂ b₂).rhs1 (eNeg t * X₁ t) (eNeg t * X₂ t) = _
    rw [hmul]
    linear_combination (quadCoeffBase a₂ b₂).rhs1 (X₁ t) (X₂ t) * eNeg t * (h10 t)
  · convert hasDerivAt_exp_neg_mul (hX₂ t) using 1
    have hmul := (quadCoeffBase a₂ b₂).rhs2_mul (eNeg t) (X₁ t) (X₂ t)
    change ePos t * (quadCoeffBase a₂ b₂).rhs2 (eNeg t * X₁ t) (eNeg t * X₂ t) = _
    rw [hmul]
    linear_combination (quadCoeffBase a₂ b₂).rhs2 (X₁ t) (X₂ t) * eNeg t * (h10 t)

private lemma y1_u_relation {ω : ℝ} (hω : ω ≠ 0) {a₂ b₂ : ℂ} {y₁ : ℝ → ℂ}
    (hy₁ : ∀ t : ℝ, HasDerivAt y₁
      (-(a₂ + 4 * b₂) * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * y₁ t ^ 2) t) :
    let ePos : ℝ → ℂ := fun t ↦ Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))
    let τ : ℝ → ℂ := fun t ↦ (ePos t - 1) / (Complex.I * (ω : ℂ))
    let u : ℝ → ℂ := fun t ↦ 1 + (a₂ + 4 * b₂) * y₁ 0 * τ t
    (∀ t : ℝ, y₁ t * u t = y₁ 0) ∧ Function.Periodic y₁ (2 * Real.pi / |ω|) := by
  intro ePos τ u
  have hu : ∀ t : ℝ, HasDerivAt u ((a₂ + 4 * b₂) * y₁ 0 * ePos t) t := fun t ↦
    ((hasDerivAt_tau_I_mul hω t).const_mul ((a₂ + 4 * b₂) * y₁ 0)).const_add 1
  have hu0 : u 0 = 1 := by simp [u, τ, ePos]
  have hy₁u : ∀ t : ℝ, y₁ t * u t = y₁ 0 := by
    let h : ℝ → ℂ := fun t ↦ y₁ 0 - y₁ t * u t
    have hh_ode : ∀ t : ℝ, HasDerivAt h ((-(a₂ + 4 * b₂) * ePos t * y₁ t) * h t) t := fun t ↦ by
      have hd := ((hy₁ t).mul (hu t)).const_sub (y₁ 0)
      convert hd using 1
      dsimp only [h]
      ring
    have hePos_cont : Continuous ePos :=
      continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_exp_I_mul_ofReal ω t).continuousAt
    have hy₁_cont : Continuous y₁ :=
      continuous_iff_continuousAt.mpr fun t ↦ (hy₁ t).continuousAt
    have hh_cont : Continuous fun t ↦ -(a₂ + 4 * b₂) * ePos t * y₁ t := by fun_prop
    intro t
    have hsol := linear_ode_sol_eq hh_cont hh_ode t
    have hh0 : h 0 = 0 := by simp [h, hu0]
    rw [hh0, zero_mul] at hsol
    exact (sub_eq_zero.mp hsol).symm
  refine ⟨hy₁u, ?_⟩
  have hu_per : Function.Periodic u (2 * Real.pi / |ω|) := fun t ↦ by
    dsimp only [u, τ, ePos]
    have hper := periodic_exp_I_mul hω t
    dsimp only at hper
    rw [hper]
  by_cases hy₁0 : y₁ 0 = 0
  · have hy₁_zero : ∀ t, y₁ t = 0 := fun t ↦ by
      have hu_one : u t = 1 := by simp [u, hy₁0]
      have h := hy₁u t
      rwa [hu_one, mul_one, hy₁0] at h
    intro t
    rw [hy₁_zero, hy₁_zero]
  · have hu_ne : ∀ t, u t ≠ 0 := fun t hu0' ↦ by
      have h := hy₁u t
      rw [hu0', mul_zero] at h
      exact hy₁0 h.symm
    intro t
    have h1 : y₁ (t + 2 * Real.pi / |ω|) = y₁ 0 / u (t + 2 * Real.pi / |ω|) :=
      (eq_div_iff (hu_ne (t + 2 * Real.pi / |ω|))).mpr (hy₁u (t + 2 * Real.pi / |ω|))
    have h2 : y₁ t = y₁ 0 / u t := (eq_div_iff (hu_ne t)).mpr (hy₁u t)
    rw [h1, h2, hu_per t]

private lemma v_branch_periodic {ω : ℝ} (hω : ω ≠ 0) {a₂ b₂ : ℂ} {p q : ℤ}
    (hb₂ : b₂ ≠ 0) (hq : (q : ℂ) ≠ 0) (hrat : a₂ / b₂ = (p : ℂ) / (q : ℂ)) {y₁ v : ℝ → ℂ}
    (hy₁_cont : Continuous y₁)
    (hv_ode : ∀ t : ℝ,
      HasDerivAt v ((-2 * a₂ * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * y₁ t) * v t) t)
    (hy₁u : ∀ t : ℝ,
      y₁ t * (1 + (a₂ + 4 * b₂) * y₁ 0 *
        ((Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) - 1) / (Complex.I * (ω : ℂ)))) = y₁ 0) :
    Function.Periodic v (((max 1 (Int.natAbs (p + 4 * q)) : ℕ) : ℝ) * (2 * Real.pi / |ω|)) ∧
      (v 0 = 0 ∨ ∀ t : ℝ, v t ≠ 0) := by
  let T : ℝ := 2 * Real.pi / |ω|
  let m : ℕ := max 1 (Int.natAbs (p + 4 * q))
  let ePos : ℝ → ℂ := fun t ↦ Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))
  let τ : ℝ → ℂ := fun t ↦ (ePos t - 1) / (Complex.I * (ω : ℂ))
  let u : ℝ → ℂ := fun t ↦ 1 + (a₂ + 4 * b₂) * y₁ 0 * τ t
  have hePos_cont : Continuous ePos :=
    continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_exp_I_mul_ofReal ω t).continuousAt
  have hv_cont : Continuous fun t ↦ -2 * a₂ * ePos t * y₁ t := by fun_prop
  have hv_sol : ∀ t : ℝ, v t = v 0 * Complex.exp (∫ s in (0 : ℝ)..t, -2 * a₂ * ePos s * y₁ s) :=
    fun t ↦ linear_ode_sol_eq hv_cont hv_ode t
  by_cases hv0 : v 0 = 0
  · refine ⟨?_, Or.inl hv0⟩
    have hv_zero : ∀ t, v t = 0 := fun t ↦ by rw [hv_sol t, hv0, zero_mul]
    intro t; rw [hv_zero, hv_zero]
  · have hv_ne : ∀ t, v t ≠ 0 := fun t ↦ by
      rw [hv_sol t]; exact mul_ne_zero hv0 (Complex.exp_ne_zero _)
    refine ⟨?_, Or.inr hv_ne⟩
    by_cases hpq0 : (p : ℂ) + 4 * (q : ℂ) = 0
    · have ha4b : a₂ + 4 * b₂ = 0 := by
        have h1 : a₂ = (p : ℂ) / (q : ℂ) * b₂ := (div_eq_iff hb₂).mp hrat
        rw [h1]; field_simp [hq]; linear_combination b₂ * hpq0
      have hy₁_const : ∀ t, y₁ t = y₁ 0 := fun t ↦ by
        have h := hy₁u t
        change y₁ t * (1 + (a₂ + 4 * b₂) * y₁ 0 * τ t) = y₁ 0 at h
        simpa [ha4b] using h
      let g : ℝ → ℂ := fun t ↦ v t * Complex.exp (2 * a₂ * y₁ 0 * τ t)
      have hg_deriv : ∀ t : ℝ, HasDerivAt g 0 t := fun t ↦ by
        have hd := (hv_ode t).mul ((hasDerivAt_tau_I_mul hω t).const_mul (2 * a₂ * y₁ 0)).cexp
        convert hd using 1
        rw [hy₁_const t]; ring
      have hg_eq : ∀ t, v t * Complex.exp (2 * a₂ * y₁ 0 * τ t) = v 0 := fun t ↦ by
        have hc := eq_of_hasDerivAt_zero_complex hg_deriv t
        simpa [g, τ, ePos] using hc
      have hv_exp : ∀ t, v t = v 0 * Complex.exp (-(2 * a₂ * y₁ 0 * τ t)) := fun t ↦ by
        calc
          v t = (v t * Complex.exp (2 * a₂ * y₁ 0 * τ t)) *
              Complex.exp (-(2 * a₂ * y₁ 0 * τ t)) := by
            rw [mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
          _ = v 0 * Complex.exp (-(2 * a₂ * y₁ 0 * τ t)) := by rw [hg_eq t]
      have hpqZ : p + 4 * q = 0 := by exact_mod_cast hpq0
      have hm1 : ((max 1 (Int.natAbs (p + 4 * q)) : ℕ) : ℝ) = 1 := by simp [hpqZ]
      have hτ_per : Function.Periodic τ T := periodic_tau_I_mul hω
      intro t; rw [hm1, one_mul, hv_exp (t + T), hv_exp t, hτ_per t]
    · have hm_int : m = Int.natAbs (p + 4 * q) := by
        have hpos : 0 < Int.natAbs (p + 4 * q) := Int.natAbs_pos.mpr fun h0 ↦ hpq0 (by
          have hcast : ((p + 4 * q : ℤ) : ℂ) = 0 := by rw [h0, Int.cast_zero]
          simpa using hcast)
        exact max_eq_right hpos
      have hm_pos : 0 < m := hm_int ▸ Int.natAbs_pos.mpr fun h0 ↦ hpq0 (by
        have hcast : ((p + 4 * q : ℤ) : ℂ) = 0 := by rw [h0, Int.cast_zero]
        simpa using hcast)
      by_cases hy₁0 : y₁ 0 = 0
      · have hy₁_zero : ∀ t, y₁ t = 0 := fun t ↦ by
          have h := hy₁u t
          have hu_one : 1 + (a₂ + 4 * b₂) * y₁ 0 * τ t = 1 := by simp [hy₁0]
          change y₁ t * (1 + (a₂ + 4 * b₂) * y₁ 0 * τ t) = y₁ 0 at h
          rwa [hu_one, mul_one, hy₁0] at h
        have hv_const : ∀ t, v t = v 0 := fun t ↦
          eq_of_hasDerivAt_zero_complex (fun s ↦ by simpa [hy₁_zero s] using hv_ode s) t
        intro t; rw [hv_const (t + (m : ℝ) * T), hv_const t]
      · have hu_ne : ∀ t, u t ≠ 0 := fun t hu0' ↦ by
          have h := hy₁u t
          change y₁ t * u t = y₁ 0 at h
          rw [hu0', mul_zero] at h
          exact hy₁0 h.symm
        have hu0 : u 0 = 1 := by simp [u, τ, ePos]
        have hu_per : Function.Periodic u T := fun t ↦ by
          dsimp only [u, τ, ePos]
          have hper := periodic_exp_I_mul hω t
          dsimp only at hper
          rw [hper]
        have hu : ∀ t : ℝ, HasDerivAt u ((a₂ + 4 * b₂) * y₁ 0 * ePos t) t := fun t ↦
          ((hasDerivAt_tau_I_mul hω t).const_mul ((a₂ + 4 * b₂) * y₁ 0)).const_add 1
        let w : ℝ → ℂ := fun t ↦ v t / v 0
        have hw_ne : ∀ t, w t ≠ 0 := fun t ↦ div_ne_zero (hv_ne t) hv0
        have hw_ode : ∀ t, HasDerivAt w ((-2 * a₂ * ePos t * y₁ t) * w t) t := fun t ↦ by
          convert (hv_ode t).div_const (v 0) using 1
          dsimp only [w]; ring
        have hw_cont : Continuous w :=
          continuous_iff_continuousAt.mpr fun t ↦ (hw_ode t).continuousAt
        have haq : a₂ * (q : ℂ) = b₂ * (p : ℂ) := by
          rw [(div_eq_iff hb₂).mp hrat]; field_simp [hq]
        have hrel : ((p : ℂ) + 4 * (q : ℂ)) * (-2 * a₂) + 2 * (p : ℂ) * (a₂ + 4 * b₂) = 0 := by
          linear_combination -8 * haq
        have hprod_one : ∀ t, w t ^ (p + 4 * q) * u t ^ (2 * p) = 1 := fun t ↦ by
          have hc := eq_of_hasDerivAt_zero_complex
            (zpow_prod_deriv_zero hw_ne hu_ne hw_ode hu hy₁u hrel) t
          have hw0 : w 0 = 1 := div_self hv0
          rwa [hw0, hu0, one_zpow, one_zpow, one_mul] at hc
        let F : ℝ → ℂ := fun t ↦ if 0 ≤ p + 4 * q then u t ^ (-2 * p) else u t ^ (2 * p)
        have hwm : ∀ t, w t ^ m = F t := fun t ↦ by
          have h1 : w t ^ (p + 4 * q) = u t ^ (-2 * p) := by
            have hadd : (2 * p) + (-2 * p) = 0 := by omega
            calc w t ^ (p + 4 * q)
                = w t ^ (p + 4 * q) * (u t ^ (2 * p) * u t ^ (-2 * p)) := by
                  rw [← zpow_add₀ (hu_ne t), hadd, zpow_zero, mul_one]
              _ = (w t ^ (p + 4 * q) * u t ^ (2 * p)) * u t ^ (-2 * p) := by ring
              _ = u t ^ (-2 * p) := by rw [hprod_one t, one_mul]
          rw [hm_int]
          dsimp only [F]
          split_ifs with hsign
          · rw [← zpow_natCast, Int.natAbs_of_nonneg hsign, h1]
          · rw [← zpow_natCast, Int.ofNat_natAbs_of_nonpos (le_of_not_ge hsign), zpow_neg, h1,
              ← zpow_neg]
            congr 1; omega
        have hF_per : Function.Periodic F T := fun t ↦ by
          dsimp only [F]; split_ifs <;> simp [hu_per t]
        have hw_per := periodic_of_continuous_pow_eq hm_pos hw_cont hw_ne hwm hF_per
        intro t
        have hvt : v (t + (m : ℝ) * T) = v 0 * w (t + (m : ℝ) * T) := by
          dsimp only [w]; rw [mul_div_cancel₀ _ hv0]
        have hvt0 : v t = v 0 * w t := by dsimp only [w]; rw [mul_div_cancel₀ _ hv0]
        rw [hvt, hvt0, hw_per t]

/-- Remark 5-2 rational isochrony: for purely imaginary $a = i \omega$ ($\omega \in \mathbb{R}
\setminus \{0\}$) and rational parameter ratio $a_2 / b_2 = p / q$ ($p, q \in \mathbb{Z}$,
$b_2 \neq 0$, $q \neq 0$), every global differentiable solution
$(X_1, X_2) : \mathbb{R} \to \mathbb{C}$ of the Remark 5-2 autonomous system
$\dot{X}_n = i \omega X_n + Q_n(X_1, X_2)$ is periodic with period
$2 \max(1, |p + 4 q|) \cdot (2 \pi / \|i \omega\|)$, a positive integer multiple of
$2 \pi / \|i \omega\|$ independent of the initial data (equal to $2 |p + 4 q| \cdot T$ whenever
$p + 4 q \neq 0$, and $2 T$ when $a_2 / b_2 = -4$). -/
theorem isochronous_remarkA21_periodic {ω : ℝ} (hω : ω ≠ 0)
    {a₂ b₂ : ℂ} {p q : ℤ} (hb₂ : b₂ ≠ 0) (hq : (q : ℂ) ≠ 0)
    (hrat : a₂ / b₂ = (p : ℂ) / (q : ℂ))
    {X₁ X₂ : ℝ → ℂ}
    (hX₁ : ∀ t : ℝ, HasDerivAt X₁
      (Complex.I * (ω : ℂ) * X₁ t + (quadCoeffBase a₂ b₂).rhs1 (X₁ t) (X₂ t)) t)
    (hX₂ : ∀ t : ℝ, HasDerivAt X₂
      (Complex.I * (ω : ℂ) * X₂ t + (quadCoeffBase a₂ b₂).rhs2 (X₁ t) (X₂ t)) t) :
    let m : ℕ := max 1 (Int.natAbs (p + 4 * q))
    let P : ℝ := ((2 * m : ℕ) : ℝ) * (2 * Real.pi / ‖Complex.I * (ω : ℂ)‖)
    Function.Periodic X₁ P ∧ Function.Periodic X₂ P := by
  dsimp only
  have hnorm : 2 * Real.pi / ‖Complex.I * (ω : ℂ)‖ = 2 * Real.pi / |ω| := by
    simp [Complex.norm_real]
  rw [hnorm]
  let T : ℝ := 2 * Real.pi / |ω|
  let m : ℕ := max 1 (Int.natAbs (p + 4 * q))
  let ePos : ℝ → ℂ := fun t ↦ Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))
  let eNeg : ℝ → ℂ := fun t ↦ Complex.exp (-(Complex.I * (ω : ℂ) * (t : ℂ)))
  let x₁ : ℝ → ℂ := fun t ↦ eNeg t * X₁ t
  let x₂ : ℝ → ℂ := fun t ↦ eNeg t * X₂ t
  obtain ⟨hx₁, hx₂⟩ := exp_neg_mul_base_ode hX₁ hX₂
  have h01 : ∀ t : ℝ, ePos t * eNeg t = 1 := fun t ↦ by
    simp only [eNeg, ePos, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  let y₁ : ℝ → ℂ := fun t ↦ -(3 * x₁ t + x₂ t)
  let y₂ : ℝ → ℂ := fun t ↦ 3 * x₁ t * (x₁ t + x₂ t)
  have hy₁ : ∀ t : ℝ, HasDerivAt y₁ (-(a₂ + 4 * b₂) * ePos t * y₁ t ^ 2) t := fun t ↦ by
    convert (((hx₁ t).const_mul 3).add (hx₂ t)).neg using 1
    dsimp only [y₁]; rw [quadCoeffBase_rhs1, quadCoeffBase_rhs2]; ring
  have hy₂ : ∀ t : ℝ,
      HasDerivAt y₂ (-2 * a₂ * ePos t * y₂ t * y₁ t - 3 * b₂ * ePos t * y₁ t ^ 3) t := fun t ↦ by
    convert ((hx₁ t).const_mul 3).mul ((hx₁ t).add (hx₂ t)) using 1
    dsimp only [y₁, y₂, Pi.add_apply]; rw [quadCoeffBase_rhs1, quadCoeffBase_rhs2]; ring
  have hy₁_cont : Continuous y₁ := continuous_iff_continuousAt.mpr fun t ↦ (hy₁ t).continuousAt
  obtain ⟨hy₁u, hy₁_per⟩ := y1_u_relation hω hy₁
  let v : ℝ → ℂ := fun t ↦ y₂ t - (3 / 8 : ℂ) * y₁ t ^ 2
  have hv_ode : ∀ t : ℝ, HasDerivAt v ((-2 * a₂ * ePos t * y₁ t) * v t) t := fun t ↦ by
    convert (hy₂ t).sub (((hy₁ t).pow 2).const_mul (3 / 8 : ℂ)) using 1
    dsimp only [v]; ring
  obtain ⟨hv_per, hv_dich⟩ := v_branch_periodic hω hb₂ hq hrat hy₁_cont hv_ode hy₁u
  let d : ℝ → ℂ := fun t ↦ x₁ t - x₂ t
  have hd_sq : ∀ t, d t ^ 2 = -(8 / 3 : ℂ) * v t := fun t ↦ by dsimp only [d, v, y₁, y₂]; ring
  have hd_per : Function.Periodic d (2 * ((m : ℝ) * T)) := by
    rcases hv_dich with hv0 | hv_ne
    · have hv_cont : Continuous fun t ↦ -2 * a₂ * ePos t * y₁ t := by
        have hePos_cont : Continuous ePos :=
          continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_exp_I_mul_ofReal ω t).continuousAt
        fun_prop
      have hd_zero : ∀ t, d t = 0 := fun t ↦ by
        have hv0t : v t = 0 := by rw [linear_ode_sol_eq hv_cont hv_ode t, hv0, zero_mul]
        have h := hd_sq t
        rw [hv0t, mul_zero] at h
        exact sq_eq_zero_iff.mp h
      intro t; rw [hd_zero, hd_zero]
    · have hd_ne : ∀ t, d t ≠ 0 := fun t hdt ↦ by
        have h := hd_sq t
        rw [hdt, sq, zero_mul] at h
        exact hv_ne t ((mul_eq_zero.mp h.symm).resolve_left (by norm_num))
      have hd_cont : Continuous d :=
        (continuous_iff_continuousAt.mpr fun t ↦ (hx₁ t).continuousAt).sub
          (continuous_iff_continuousAt.mpr fun t ↦ (hx₂ t).continuousAt)
      have hG_per : Function.Periodic (fun t ↦ -(8 / 3 : ℂ) * v t) ((m : ℝ) * T) := fun t ↦ by
        dsimp only; rw [hv_per t]
      simpa using periodic_of_continuous_pow_eq (by decide : 0 < 2) hd_cont hd_ne hd_sq hG_per
  have hP_eq : ((2 * m : ℕ) : ℝ) * T = 2 * ((m : ℝ) * T) := by push_cast; ring
  have hy₁_per2 : Function.Periodic y₁ (((2 * m : ℕ) : ℝ) * T) := hy₁_per.nat_mul (2 * m)
  have hePos_per2 : Function.Periodic ePos (((2 * m : ℕ) : ℝ) * T) :=
    (periodic_exp_I_mul hω).nat_mul (2 * m)
  have hx₁_rec : ∀ t, x₁ t = (d t - y₁ t) / 4 := fun t ↦ by dsimp only [d, y₁]; ring
  have hx₂_rec : ∀ t, x₂ t = (-3 * d t - y₁ t) / 4 := fun t ↦ by dsimp only [d, y₁]; ring
  have hx₁_per : Function.Periodic x₁ (((2 * m : ℕ) : ℝ) * T) := fun t ↦ by
    rw [hx₁_rec, hx₁_rec, hP_eq, hd_per t, ← hP_eq, hy₁_per2 t]
  have hx₂_per : Function.Periodic x₂ (((2 * m : ℕ) : ℝ) * T) := fun t ↦ by
    rw [hx₂_rec, hx₂_rec, hP_eq, hd_per t, ← hP_eq, hy₁_per2 t]
  constructor <;> intro t
  · have h1 : ∀ s, X₁ s = ePos s * x₁ s := fun s ↦ by
      dsimp only [x₁]; rw [← mul_assoc, h01, one_mul]
    rw [h1, h1, hePos_per2 t, hx₁_per t]
  · have h1 : ∀ s, X₂ s = ePos s * x₂ s := fun s ↦ by
      dsimp only [x₂]; rw [← mul_assoc, h01, one_mul]
    rw [h1, h1, hePos_per2 t, hx₂_per t]

/-- Remark 5-4 rational isochrony under invertible linear reshuffles: if $\det A \neq 0$,
$\omega \in \mathbb{R} \setminus \{0\}$, and $a_2 / b_2 = p / q \in \mathbb{Q}$,
then every global differentiable solution $(Z_1, Z_2) : \mathbb{R} \to \mathbb{C}$ of the
reshuffled autonomous quadratic system with linear term $i \omega Z_n$ is periodic with
period $2 \max(1, |p + 4 q|) \cdot (2 \pi / \|i \omega\|)$. -/
theorem isochronous_remark54_periodic {ω : ℝ} (hω : ω ≠ 0)
    {a₂ b₂ : ℂ} {p q : ℤ} (hb₂ : b₂ ≠ 0) (hq : (q : ℂ) ≠ 0)
    (hrat : a₂ / b₂ = (p : ℂ) / (q : ℂ))
    {A : Matrix (Fin 2) (Fin 2) ℂ} (hdet : A.det ≠ 0) {Z₁ Z₂ : ℝ → ℂ}
    (hZ₁ : ∀ t : ℝ, HasDerivAt Z₁ (Complex.I * (ω : ℂ) * Z₁ t +
      (reshuffleCoeffs A (quadCoeffBase a₂ b₂)).rhs1 (Z₁ t) (Z₂ t)) t)
    (hZ₂ : ∀ t : ℝ, HasDerivAt Z₂ (Complex.I * (ω : ℂ) * Z₂ t +
      (reshuffleCoeffs A (quadCoeffBase a₂ b₂)).rhs2 (Z₁ t) (Z₂ t)) t) :
    let m : ℕ := max 1 (Int.natAbs (p + 4 * q))
    let P : ℝ := ((2 * m : ℕ) : ℝ) * (2 * Real.pi / ‖Complex.I * (ω : ℂ)‖)
    Function.Periodic Z₁ P ∧ Function.Periodic Z₂ P := by
  let c := quadCoeffBase a₂ b₂
  let X₁ : ℝ → ℂ := fun t ↦ (A 1 1 * Z₁ t - A 0 1 * Z₂ t) / A.det
  let X₂ : ℝ → ℂ := fun t ↦ (-A 1 0 * Z₁ t + A 0 0 * Z₂ t) / A.det
  have hZ_eq1 : ∀ t : ℝ, Z₁ t = A 0 0 * X₁ t + A 0 1 * X₂ t := fun t ↦ by
    dsimp only [X₁, X₂]; field_simp [hdet]; rw [Matrix.det_fin_two]; ring
  have hZ_eq2 : ∀ t : ℝ, Z₂ t = A 1 0 * X₁ t + A 1 1 * X₂ t := fun t ↦ by
    dsimp only [X₁, X₂]; field_simp [hdet]; rw [Matrix.det_fin_two]; ring
  have hX₁ : ∀ t : ℝ, HasDerivAt X₁ (Complex.I * (ω : ℂ) * X₁ t + c.rhs1 (X₁ t) (X₂ t)) t :=
    fun t ↦ by
      have hd := (((hZ₁ t).const_mul (A 1 1)).sub ((hZ₂ t).const_mul (A 0 1))).div_const A.det
      convert hd using 1
      rw [← linearReshuffle_inv_fst A hdet (Complex.I * (ω : ℂ) * X₁ t + c.rhs1 (X₁ t) (X₂ t))
        (Complex.I * (ω : ℂ) * X₂ t + c.rhs2 (X₁ t) (X₂ t)),
        hZ_eq1 t, hZ_eq2 t, reshuffleCoeffs_rhs1 A hdet c, reshuffleCoeffs_rhs2 A hdet c]
      ring
  have hX₂ : ∀ t : ℝ, HasDerivAt X₂ (Complex.I * (ω : ℂ) * X₂ t + c.rhs2 (X₁ t) (X₂ t)) t :=
    fun t ↦ by
      have hd := (((hZ₁ t).const_mul (-A 1 0)).add ((hZ₂ t).const_mul (A 0 0))).div_const A.det
      convert hd using 1
      rw [← linearReshuffle_inv_snd A hdet (Complex.I * (ω : ℂ) * X₁ t + c.rhs1 (X₁ t) (X₂ t))
        (Complex.I * (ω : ℂ) * X₂ t + c.rhs2 (X₁ t) (X₂ t)),
        hZ_eq1 t, hZ_eq2 t, reshuffleCoeffs_rhs1 A hdet c, reshuffleCoeffs_rhs2 A hdet c]
      ring
  obtain ⟨hP₁, hP₂⟩ := isochronous_remarkA21_periodic hω hb₂ hq hrat hX₁ hX₂
  constructor <;> intro t
  · rw [hZ_eq1, hZ_eq1, hP₁ t, hP₂ t]
  · rw [hZ_eq2, hZ_eq2, hP₁ t, hP₂ t]

private lemma witness_tau_norm_and_slit (t : ℝ) :
    let a : ℂ := Complex.I * (1 : ℝ)
    let τ : ℂ := (Complex.exp (a * (t : ℂ)) - 1) / a
    1 - (5 / 16 : ℂ) * τ ∈ Complex.slitPlane := by
  intro a τ
  have hexp_norm : ‖Complex.exp (a * (t : ℂ))‖ = 1 := by
    have heq : a * (t : ℂ) = ((t : ℝ) : ℂ) * Complex.I := by
      dsimp only [a]; simp only [Complex.ofReal_one, mul_one]; ring
    rw [heq]; exact Complex.norm_exp_ofReal_mul_I t
  have hnum : ‖Complex.exp (a * (t : ℂ)) - 1‖ ≤ 2 :=
    (norm_sub_le _ _).trans_eq (by rw [hexp_norm, norm_one]; norm_num)
  have hτ_norm : ‖τ‖ ≤ 2 := by
    have ha_norm : ‖a‖ = 1 := by simp [a]
    dsimp only [τ]; rwa [norm_div, ha_norm, div_one]
  have hsub_norm : ‖(5 / 16 : ℂ) * τ‖ ≤ 5 / 8 := by
    have h516 : ‖(5 / 16 : ℂ)‖ = 5 / 16 := by norm_num
    rw [norm_mul, h516]; linarith
  have hre_le : ((5 / 16 : ℂ) * τ).re ≤ ‖(5 / 16 : ℂ) * τ‖ :=
    (le_abs_self _).trans (Complex.abs_re_le_norm _)
  have hre_eq : (1 - (5 / 16 : ℂ) * τ).re = 1 - ((5 / 16 : ℂ) * τ).re := by simp
  exact Complex.mem_slitPlane_iff.mpr (Or.inl (by linarith))

/-- Concrete non-degenerate rational isochronous ODE witness for Remark 5-2: with $\omega = 1$
($a = i$) and $a_2 = b_2 = 1$ ($p = q = 1$, $m = |p + 4 q| = 5$), there exists a global smooth
non-coalescent solution $(X_1, X_2)$ of the autonomous linear-plus-quadratic system satisfying
$X_1(0) = 1/32$, $X_2(0) = -1/32$, $X_1(t) \neq X_2(t)$ for all $t \in \mathbb{R}$, and
periodicity with period $10 \cdot (2 \pi / \|i \cdot 1\|)$. -/
theorem isochronous_rational_ode_witness :
    let ω : ℝ := 1
    let a₂ : ℂ := 1
    let b₂ : ℂ := 1
    let P : ℝ := ((2 * Int.natAbs (1 + 4 * 1) : ℕ) : ℝ) * (2 * Real.pi / ‖Complex.I * (ω : ℂ)‖)
    ∃ X₁ X₂ : ℝ → ℂ,
      X₁ 0 = 1 / 32 ∧
      X₂ 0 = -(1 / 32) ∧
      (∀ t : ℝ, X₁ t ≠ X₂ t) ∧
      (∀ t : ℝ, HasDerivAt X₁
        (Complex.I * (ω : ℂ) * X₁ t + (quadCoeffBase a₂ b₂).rhs1 (X₁ t) (X₂ t)) t) ∧
      (∀ t : ℝ, HasDerivAt X₂
        (Complex.I * (ω : ℂ) * X₂ t + (quadCoeffBase a₂ b₂).rhs2 (X₁ t) (X₂ t)) t) ∧
      Function.Periodic X₁ P ∧
      Function.Periodic X₂ P := by
  intro ω a₂ b₂ P
  let a : ℂ := Complex.I * (ω : ℂ)
  let τ : ℝ → ℂ := fun t ↦ (Complex.exp (a * (t : ℂ)) - 1) / a
  let u : ℝ → ℂ := fun t ↦ 1 - (5 / 16 : ℂ) * τ t
  let w₁ : ℝ → ℂ := fun t ↦ Complex.exp (-(1 / 5 : ℂ) * Complex.log (u t))
  let y₁ : ℝ → ℂ := fun t ↦ (-1 / 16 : ℂ) / u t
  let d : ℝ → ℂ := fun t ↦ (1 / 16 : ℂ) * w₁ t
  let x₁ : ℝ → ℂ := fun t ↦ (d t - y₁ t) / 4
  let x₂ : ℝ → ℂ := fun t ↦ (-3 * d t - y₁ t) / 4
  let X₁ : ℝ → ℂ := fun t ↦ Complex.exp (a * (t : ℂ)) * x₁ t
  let X₂ : ℝ → ℂ := fun t ↦ Complex.exp (a * (t : ℂ)) * x₂ t
  have hu_slit : ∀ t : ℝ, u t ∈ Complex.slitPlane := fun t ↦ witness_tau_norm_and_slit t
  have hu_ne : ∀ t : ℝ, u t ≠ 0 := fun t ↦ Complex.slitPlane_ne_zero (hu_slit t)
  have hu0 : u 0 = 1 := by simp [u, τ]
  have hw1_0 : w₁ 0 = 1 := by simp [w₁, hu0]
  have hu_deriv : ∀ t : ℝ, HasDerivAt u (-(5 / 16 : ℂ) * Complex.exp (a * (t : ℂ))) t := fun t ↦ by
    convert ((hasDerivAt_tau_I_mul (ω := 1) one_ne_zero t).const_mul (5 / 16 : ℂ)).const_sub 1
      using 1; ring
  have hw₁_deriv : ∀ t : ℝ,
      HasDerivAt w₁ ((1 / 16 : ℂ) * Complex.exp (a * (t : ℂ)) / u t * w₁ t) t := fun t ↦ by
    have hlog := (Complex.hasDerivAt_log (hu_slit t)).comp t (hu_deriv t)
    have hmul := (hlog.const_mul (-(1 / 5 : ℂ))).cexp
    have hfn : (fun s ↦ Complex.exp (-(1 / 5 : ℂ) * (Complex.log ∘ u) s)) = w₁ := rfl
    rw [hfn] at hmul; convert hmul using 1
    simp only [w₁, Function.comp_apply]; field_simp [hu_ne t]
  have hy₁_deriv : ∀ t : ℝ,
      HasDerivAt y₁ (-(5 : ℂ) * Complex.exp (a * (t : ℂ)) * y₁ t ^ 2) t := fun t ↦ by
    have h1 := ((hu_deriv t).inv (hu_ne t)).const_mul (-1 / 16 : ℂ)
    have hfn : (fun s ↦ (-1 / 16 : ℂ) * (u⁻¹) s) = y₁ := by ext s; simp [y₁, div_eq_mul_inv]
    rw [hfn] at h1; convert h1 using 1
    simp only [y₁]; field_simp [hu_ne t]
  have hd_deriv : ∀ t : ℝ, HasDerivAt d (-Complex.exp (a * (t : ℂ)) * y₁ t * d t) t := fun t ↦ by
    convert (hw₁_deriv t).const_mul (1 / 16 : ℂ) using 1
    simp only [d, y₁]; field_simp [hu_ne t]
  have hx₁_deriv : ∀ t : ℝ,
      HasDerivAt x₁ (Complex.exp (a * (t : ℂ)) * (quadCoeffBase a₂ b₂).rhs1 (x₁ t) (x₂ t)) t :=
    fun t ↦ by
      convert ((hd_deriv t).sub (hy₁_deriv t)).div_const 4 using 1
      rw [quadCoeffBase_rhs1]; simp only [x₁, x₂, y₁, a₂, b₂]; ring
  have hx₂_deriv : ∀ t : ℝ,
      HasDerivAt x₂ (Complex.exp (a * (t : ℂ)) * (quadCoeffBase a₂ b₂).rhs2 (x₁ t) (x₂ t)) t :=
    fun t ↦ by
      convert (((hd_deriv t).const_mul (-3 : ℂ)).sub (hy₁_deriv t)).div_const 4 using 1
      rw [quadCoeffBase_rhs2]; simp only [x₁, x₂, y₁, a₂, b₂]; ring
  have hX₁_deriv : ∀ t : ℝ,
      HasDerivAt X₁ (a * X₁ t + (quadCoeffBase a₂ b₂).rhs1 (X₁ t) (X₂ t)) t := fun t ↦ by
    convert (hasDerivAt_exp_I_mul_ofReal ω t).mul (hx₁_deriv t) using 1
    rw [quadCoeffBase_rhs1, quadCoeffBase_rhs1]; simp only [X₁, X₂, a₂, b₂]; ring
  have hX₂_deriv : ∀ t : ℝ,
      HasDerivAt X₂ (a * X₂ t + (quadCoeffBase a₂ b₂).rhs2 (X₁ t) (X₂ t)) t := fun t ↦ by
    convert (hasDerivAt_exp_I_mul_ofReal ω t).mul (hx₂_deriv t) using 1
    rw [quadCoeffBase_rhs2, quadCoeffBase_rhs2]; simp only [X₁, X₂, a₂, b₂]; ring
  obtain ⟨hper₁, hper₂⟩ := isochronous_remarkA21_periodic (ω := ω) one_ne_zero (p := 1) (q := 1)
    one_ne_zero (by norm_num) (by norm_num) hX₁_deriv hX₂_deriv
  have hP_eq : ((2 * max 1 (Int.natAbs (1 + 4 * 1)) : ℕ) : ℝ) *
      (2 * Real.pi / ‖Complex.I * (ω : ℂ)‖) = P := by
    have hm : max 1 (Int.natAbs (1 + 4 * 1)) = Int.natAbs (1 + 4 * 1) := by decide
    dsimp only [P]; rw [hm]
  refine ⟨X₁, X₂, ?_, ?_, ?_, hX₁_deriv, hX₂_deriv, hP_eq ▸ hper₁, hP_eq ▸ hper₂⟩
  · dsimp only [X₁, x₁, y₁, d]; rw [hw1_0, hu0]; norm_num
  · dsimp only [X₂, x₂, y₁, d]; rw [hw1_0, hu0]; norm_num
  · intro t hEq
    have hxEq : x₁ t = x₂ t := mul_left_cancel₀ (Complex.exp_ne_zero _) hEq
    have hd0 : d t = 0 := by dsimp only [x₁, x₂] at hxEq; linear_combination hxEq
    have hw0 : w₁ t = 0 := by
      dsimp only [d] at hd0; exact (mul_eq_zero.mp hd0).resolve_left (by norm_num)
    exact Complex.exp_ne_zero _ hw0


end Papers.arxiv_1904_00496

end

