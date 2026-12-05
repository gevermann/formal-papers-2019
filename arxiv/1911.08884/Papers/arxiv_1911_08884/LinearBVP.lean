module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saleh S. Redhwan, Sadikali L. Shaikh,
   Mohammed S. Abdo, "Theory of Nonlinear Caputo-Katugampola Fractional Differential Equations",
   arXiv:1911.08884 (v1), https://arxiv.org/abs/1911.08884. Original paper copyright (c) 2019
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
public import Mathlib.Order.Interval.Set.ProjIcc
public import Papers.arxiv_1911_08884.FixedPointPrelims

/-!
# Section 3 (Part 1): Auxiliary Lemmas 3.1–3.3 and Theorem 3.4 (Banach Contraction Uniqueness)

Formalizes the first part of Section 3 ("Existence and uniqueness theorems",
`Theory_of_Nonlinear_Caputo-Katugampola.tex:420-696`) of Redhwan, Shaikh, and Abdo
(`arXiv:1911.08884v1`):

- **Lemma 3.1 (`\label{L3}`, Eq. `\label{u}`,
  `Theory_of_Nonlinear_Caputo-Katugampola.tex:427-515`)**:
  1. Solutions of the homogeneous Caputo–Katugampola equation ${}^c D_{a^+}^{\alpha; \rho} y(t) = 0$
     are $\psi_{\rho, a}$-polynomials
     $\sum_{k=0}^{n-1} c_k \left(\frac{t^\rho - a^\rho}{\rho}\right)^k$ with
     $n = \lceil \alpha \rceil$ (`caputoKatugampolaDerivOrder_sum_scale_pow_eq_zero`,
     `caputoKatugampolaDeriv_sum_scale_pow_eq_zero`,
     `psiCaputoDeriv_eq_zero_iff_exists_scale_poly`,
     `caputoKatugampolaDeriv_eq_zero_iff_exists_scale_poly`).
  2. Law of composition (Eq. `\label{u}`):
     $I_{a^+}^{\alpha; \rho} {}^C D_{a^+}^{\alpha; \rho} y(t) =
     y(t) + \sum_{k=0}^{n-1} c_k \left(\frac{t^\rho - a^\rho}{\rho}\right)^k$
     (`katugampolaFracIntegral_caputoKatugampolaDeriv_eq_sub`,
     `katugampolaFracIntegral_caputoKatugampolaDeriv_eq_sub_of_contDiffOn`,
     `katugampolaFracIntegral_psiCaputoDeriv_eq_add_sum_scale_pow`,
     `katugampolaFracIntegral_caputoKatugampolaDeriv_eq_add_sum_scale_pow`).
- **Lemma 3.2 (`\label{L1}`, Eqs. `\label{eq1}`,
  `Theory_of_Nonlinear_Caputo-Katugampola.tex:517-558`)**:
  For $0 < \alpha < 1$, $\rho > 0$, $0 < a < b$, and $g \in \mathcal{C}([a, b], \mathbb{R})$, the
  linear anti-periodic boundary value problem
  ${}^c D_{a^+}^{\alpha; \rho} y(t) = g(t)$, $y(a) + y(b) = 0$ has a unique solution given by Eq.
  (\ref{7}) (`isLinearAntiPeriodicCKSolution_iff`, `existsUnique_linearAntiPeriodicCKSolution`).
- **Lemma 3.3 (Eq. `\label{r}`, `Theory_of_Nonlinear_Caputo-Katugampola.tex:560-579`)**:
  A function $y \in \mathcal{C}([a, b], \mathbb{R})$ solves the nonlinear anti-periodic boundary
  value problem (1.1)–(1.2) if and only if $y$ is a fixed point of the integral operator $T$ defined
  by Eq. (\ref{r}) (`isAntiPeriodicCKSolution_iff_isFixedPt`).
- **Theorem 3.4 (`\label{Th1}`, Eq. `\label{ew}`,
  `Theory_of_Nonlinear_Caputo-Katugampola.tex:583-695`)**:
  Under the Lipschitz hypothesis $(H_1)$ with $L \mathcal{N} < 1$, where
  $\mathcal{N} = \frac{3}{2}\frac{\rho^{-\alpha}}{\Gamma(\alpha + 1)}(b^\rho - a^\rho)^\alpha$,
  $T$ maps $\mathcal{B}_r$ into $\mathcal{B}_r$ for
  $r \ge \frac{\mu \mathcal{N}}{1 - L \mathcal{N}}$, is a contraction with constant
  $L \mathcal{N} < 1$, and problem (1.1)–(1.2) has a unique solution on $J = [a, b]$
  (`antiPeriodicCKOperator_mapsTo_closedBall`, `lipschitzWith_antiPeriodicCKOperator`,
  `existsUnique_antiPeriodicCKSolution_of_lipschitz`).
-/

public section

namespace Papers.arxiv_1911_08884

open Filter Function MeasureTheory Metric PaperLib.MeasureTheory Set
open scoped ContDiff ENNReal NNReal Topology

/-! ### 1. Lemma 3.1 (`\label{L3}`, Eq. `\label{u}`): Homogeneous Kernel and Composition Law -/

private lemma katugampolaGammaDeriv_const_mul_scale_pow_Ioi {ρ a c : ℝ} (hρ : 0 < ρ) (m : ℕ) :
    EqOn (katugampolaGammaDeriv ρ (fun s ↦ c * ((s ^ ρ - a ^ ρ) / ρ) ^ (m + 1)))
      (fun s ↦ (c * ((m + 1 : ℕ) : ℝ)) * ((s ^ ρ - a ^ ρ) / ρ) ^ m) (Ioi (0 : ℝ)) := by
  intro t ht
  have h1 : HasDerivAt (katugampolaScale ρ a) (t ^ (ρ - 1)) t :=
    hasDerivAt_katugampolaScale hρ.ne' ht
  have h2 : HasDerivAt (fun s : ℝ ↦ ((s ^ ρ - a ^ ρ) / ρ) ^ (m + 1))
      (((m + 1 : ℕ) : ℝ) * ((t ^ ρ - a ^ ρ) / ρ) ^ m * t ^ (ρ - 1)) t := by
    have hcomp := (hasDerivAt_pow (m + 1) (katugampolaScale ρ a t)).comp t h1
    simpa [Function.comp_def, katugampolaScale_def] using hcomp
  have h3 := h2.const_mul c
  rw [katugampolaGammaDeriv_def, h3.deriv]
  have hcancel : t ^ (1 - ρ) * t ^ (ρ - 1) = 1 := by
    rw [← Real.rpow_add ht, show 1 - ρ + (ρ - 1) = 0 by ring, Real.rpow_zero]
  calc
    t ^ (1 - ρ) * (c * (((m + 1 : ℕ) : ℝ) * ((t ^ ρ - a ^ ρ) / ρ) ^ m * t ^ (ρ - 1)))
      = (c * ((m + 1 : ℕ) : ℝ)) * ((t ^ ρ - a ^ ρ) / ρ) ^ m *
          (t ^ (1 - ρ) * t ^ (ρ - 1)) := by ring
    _ = (c * ((m + 1 : ℕ) : ℝ)) * ((t ^ ρ - a ^ ρ) / ρ) ^ m := by rw [hcancel, mul_one]

private lemma katugampolaIteratedDeriv_scale_pow_formula {ρ a : ℝ} (hρ : 0 < ρ) :
    ∀ (j k : ℕ),
      (j ≤ k → EqOn (katugampolaIteratedDeriv j ρ (fun s ↦ ((s ^ ρ - a ^ ρ) / ρ) ^ k))
        (fun s ↦ ((k.factorial : ℝ) / ((k - j).factorial : ℝ)) *
          ((s ^ ρ - a ^ ρ) / ρ) ^ (k - j)) (Ioi (0 : ℝ))) ∧
      (k < j → EqOn (katugampolaIteratedDeriv j ρ (fun s ↦ ((s ^ ρ - a ^ ρ) / ρ) ^ k))
        0 (Ioi (0 : ℝ)))
  | 0, k =>
    ⟨fun _ s _ ↦ by
      have hne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      rw [katugampolaIteratedDeriv_zero]
      dsimp only
      rw [Nat.sub_zero, div_self hne, one_mul],
      fun h ↦ absurd h (Nat.not_lt_zero k)⟩
  | j + 1, k => by
    obtain ⟨hle_ih, hgt_ih⟩ := katugampolaIteratedDeriv_scale_pow_formula hρ j k
    refine ⟨fun hjk s hs ↦ ?_, fun hkj s hs ↦ ?_⟩
    · have hjk' : j ≤ k := Nat.le_of_succ_le hjk
      have hsub : k - j = (k - (j + 1)) + 1 := by omega
      have h_ih : EqOn (katugampolaIteratedDeriv j ρ (fun s ↦ ((s ^ ρ - a ^ ρ) / ρ) ^ k))
          (fun s ↦ ((k.factorial : ℝ) / (((k - (j + 1)) + 1).factorial : ℝ)) *
            ((s ^ ρ - a ^ ρ) / ρ) ^ ((k - (j + 1)) + 1)) (Ioi (0 : ℝ)) := by
        simpa [hsub] using hle_ih hjk'
      rw [katugampolaIteratedDeriv_succ, katugampolaGammaDeriv_def,
        (h_ih.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hs)).deriv_eq,
        ← katugampolaGammaDeriv_def,
        katugampolaGammaDeriv_const_mul_scale_pow_Ioi hρ (k - (j + 1)) hs]
      dsimp only
      have hne : ((k - (j + 1) + 1 : ℕ) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
      rw [Nat.factorial_succ (k - (j + 1)), Nat.cast_mul]
      have hcoef :
          (k.factorial : ℝ) / (((k - (j + 1) + 1 : ℕ) : ℝ) * ((k - (j + 1)).factorial : ℝ)) *
            ((k - (j + 1) + 1 : ℕ) : ℝ) =
          (k.factorial : ℝ) / ((k - (j + 1)).factorial : ℝ) := by
        field_simp [hne]
      rw [hcoef]
    · rcases eq_or_lt_of_le (Nat.le_of_lt_succ hkj) with rfl | hlt
      · have h_ih := hle_ih le_rfl
        simp only [Nat.sub_self, Nat.factorial_zero, Nat.cast_one, div_one, pow_zero,
          mul_one] at h_ih
        rw [katugampolaIteratedDeriv_succ, katugampolaGammaDeriv_def,
          (h_ih.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hs)).deriv_eq, deriv_const, mul_zero]
        rfl
      · have h_ih := hgt_ih hlt
        rw [katugampolaIteratedDeriv_succ, katugampolaGammaDeriv_def,
          (h_ih.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hs)).deriv_eq, Pi.zero_def, deriv_const,
          mul_zero]

private lemma differentiableAt_katugampolaIteratedDeriv_scale_pow {ρ a t : ℝ}
    (hρ : 0 < ρ) (ht : 0 < t) (j k : ℕ) :
    DifferentiableAt ℝ (katugampolaIteratedDeriv j ρ (fun s ↦ ((s ^ ρ - a ^ ρ) / ρ) ^ k)) t := by
  obtain ⟨hle, hgt⟩ := katugampolaIteratedDeriv_scale_pow_formula (a := a) hρ j k
  rcases le_or_gt j k with hjk | hkj
  · have h1 : DifferentiableAt ℝ
        (fun s : ℝ ↦ ((k.factorial : ℝ) / ((k - j).factorial : ℝ)) *
          ((s ^ ρ - a ^ ρ) / ρ) ^ (k - j)) t := by
      have hd : HasDerivAt (katugampolaScale ρ a) (t ^ (ρ - 1)) t :=
        hasDerivAt_katugampolaScale hρ.ne' ht
      simpa [katugampolaScale_def] using
        (hd.pow (k - j)).const_mul ((k.factorial : ℝ) / ((k - j).factorial : ℝ)) |>.differentiableAt
    exact h1.congr_of_eventuallyEq ((hle hjk).eventuallyEq_of_mem (isOpen_Ioi.mem_nhds ht))
  · exact (differentiableAt_const (0 : ℝ)).congr_of_eventuallyEq
      ((hgt hkj).eventuallyEq_of_mem (isOpen_Ioi.mem_nhds ht))

private lemma katugampolaIteratedDeriv_sum_scale_pow {ρ a : ℝ} (hρ : 0 < ρ)
    (n : ℕ) (c : ℕ → ℝ) :
    ∀ j : ℕ, EqOn
      (katugampolaIteratedDeriv j ρ
        (fun s ↦ ∑ k ∈ Finset.range n, c k * ((s ^ ρ - a ^ ρ) / ρ) ^ k))
      (fun s ↦ ∑ k ∈ Finset.range n,
        c k * katugampolaIteratedDeriv j ρ (fun τ ↦ ((τ ^ ρ - a ^ ρ) / ρ) ^ k) s)
      (Ioi (0 : ℝ))
  | 0 => fun _ _ ↦ by simp
  | j + 1 => by
    intro t (ht : 0 < t)
    have h_ih := katugampolaIteratedDeriv_sum_scale_pow (a := a) hρ n c j
    have hdiff : ∀ k ∈ Finset.range n,
        DifferentiableAt ℝ
          (fun s ↦ c k * katugampolaIteratedDeriv j ρ (fun τ ↦ ((τ ^ ρ - a ^ ρ) / ρ) ^ k) s) t :=
      fun k _ ↦ (differentiableAt_katugampolaIteratedDeriv_scale_pow hρ ht j k).const_mul (c k)
    rw [katugampolaIteratedDeriv_succ, katugampolaGammaDeriv_def,
      (h_ih.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds ht)).deriv_eq]
    have hdsum :
        deriv (fun s ↦ ∑ k ∈ Finset.range n,
            c k * katugampolaIteratedDeriv j ρ (fun τ ↦ ((τ ^ ρ - a ^ ρ) / ρ) ^ k) s) t =
          ∑ k ∈ Finset.range n,
            deriv (fun s ↦
              c k * katugampolaIteratedDeriv j ρ (fun τ ↦ ((τ ^ ρ - a ^ ρ) / ρ) ^ k) s) t := by
      have h1 := HasDerivAt.sum (u := Finset.range n)
        (A := fun k s ↦ c k * katugampolaIteratedDeriv j ρ (fun τ ↦ ((τ ^ ρ - a ^ ρ) / ρ) ^ k) s)
        fun k hk ↦ (hdiff k hk).hasDerivAt
      exact (h1.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by simp)).deriv
    rw [hdsum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [deriv_const_mul _ (differentiableAt_katugampolaIteratedDeriv_scale_pow hρ ht j k),
      katugampolaIteratedDeriv_succ, katugampolaGammaDeriv_def]
    ring

/-- **Lemma 3.1, Part 1 (`\label{L3}`, `Theory_of_Nonlinear_Caputo-Katugampola.tex:440-456`)**:
For any order bound $n \ge 1$, $\alpha \in \mathbb{R}$, $\rho > 0$, $0 < a$, and coefficients
$c_0, c_1, \dots, c_{n-1} \in \mathbb{R}$, the $\psi_{\rho, a}$-polynomial
$$y(t) = \sum_{k=0}^{n-1} c_k \left(\frac{t^\rho - a^\rho}{\rho}\right)^k$$
satisfies ${}^C D_{a^+}^{\alpha; \rho} y(t) = 0$. -/
theorem caputoKatugampolaDerivOrder_sum_scale_pow_eq_zero {n : ℕ} {α ρ a t : ℝ}
    (hρ : 0 < ρ) (ha : 0 < a) (c : ℕ → ℝ) :
    caputoKatugampolaDerivOrder n α ρ a
      (fun s ↦ ∑ k ∈ Finset.range n, c k * ((s ^ ρ - a ^ ρ) / ρ) ^ k) t = 0 := by
  let P : ℝ → ℝ := fun s ↦ ∑ k ∈ Finset.range n, c k * ((s ^ ρ - a ^ ρ) / ρ) ^ k
  have hdiffP : ∀ i : ℕ, ∀ s ∈ Ici a, DifferentiableAt ℝ (katugampolaIteratedDeriv i ρ P) s := by
    intro i s hs
    have hs_pos : 0 < s := lt_of_lt_of_le ha hs
    have hsum_diff : DifferentiableAt ℝ (fun u ↦ ∑ k ∈ Finset.range n,
        c k * katugampolaIteratedDeriv i ρ (fun τ ↦ ((τ ^ ρ - a ^ ρ) / ρ) ^ k) u) s := by
      have h1 := HasDerivAt.sum (u := Finset.range n)
        (A := fun k u ↦ c k * katugampolaIteratedDeriv i ρ (fun τ ↦ ((τ ^ ρ - a ^ ρ) / ρ) ^ k) u)
        fun k _ ↦ ((differentiableAt_katugampolaIteratedDeriv_scale_pow hρ hs_pos i k).const_mul
          (c k)).hasDerivAt
      exact (h1.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ by simp)).differentiableAt
    exact hsum_diff.congr_of_eventuallyEq
      ((katugampolaIteratedDeriv_sum_scale_pow (a := a) hρ n c i).eventuallyEq_of_mem
        (isOpen_Ioi.mem_nhds hs_pos))
  have heval :
      ∀ j < n, katugampolaIteratedDerivWithin j (Ici a) ρ P a / (j.factorial : ℝ) = c j := by
    intro j hj
    rw [eqOn_katugampolaIteratedDerivWithin_Ici_of_differentiable j (fun i _ ↦ hdiffP i) le_rfl,
      katugampolaIteratedDeriv_sum_scale_pow hρ n c j ha]
    dsimp only
    have hsum : ∑ k ∈ Finset.range n,
        c k * katugampolaIteratedDeriv j ρ (fun τ ↦ ((τ ^ ρ - a ^ ρ) / ρ) ^ k) a =
        ∑ k ∈ Finset.range n, if k = j then c j * (j.factorial : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      obtain ⟨hle, hgt⟩ := katugampolaIteratedDeriv_scale_pow_formula (a := a) hρ j k
      rcases lt_trichotomy j k with hlt | rfl | hgt'
      · have h1 := hle hlt.le ha
        dsimp only at h1
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hlt.ne), h1, sub_self, zero_div,
          zero_pow (Nat.sub_ne_zero_of_lt hlt), mul_zero, mul_zero]
      · have h1 := hle le_rfl ha
        dsimp only at h1
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), h1, Nat.sub_self, Nat.factorial_zero,
          Nat.cast_one, div_one, pow_zero, mul_one]
      · have h1 := hgt hgt' ha
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hgt'.ne), h1, Pi.zero_apply, mul_zero]
    have hne : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    rw [hsum, Finset.sum_ite_eq' (Finset.range n) j (fun _ ↦ c j * (j.factorial : ℝ)),
      ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_range.mpr hj) h),
      mul_div_cancel_right₀ (c j) hne]
  have hrem : (fun s ↦ P s -
      ∑ j ∈ Finset.range n,
        (katugampolaIteratedDerivWithin j (Ici a) ρ P a / (j.factorial : ℝ)) *
          ((s ^ ρ - a ^ ρ) / ρ) ^ j) = 0 := by
    ext s
    have hcongr : ∑ j ∈ Finset.range n,
        (katugampolaIteratedDerivWithin j (Ici a) ρ P a / (j.factorial : ℝ)) *
          ((s ^ ρ - a ^ ρ) / ρ) ^ j = P s := by
      dsimp [P]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [heval j (Finset.mem_range.mp hj)]
    rw [hcongr, sub_self]
    rfl
  have hI0 : katugampolaFracIntegral ((n : ℝ) - α) ρ a 0 = 0 := by
    ext s
    simp [katugampolaFracIntegral_def]
  have hit0 : ∀ m : ℕ, katugampolaIteratedDeriv m ρ 0 = 0 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      ext s
      rw [katugampolaIteratedDeriv_succ, ih, katugampolaGammaDeriv_def, Pi.zero_def, deriv_const,
        mul_zero]
  rw [caputoKatugampolaDerivOrder_def, hrem, katugampolaRLDerivOrder_def, hI0, hit0 n,
    Pi.zero_apply]

/-- **Lemma 3.1, Part 1 (`\label{L3}`, `Theory_of_Nonlinear_Caputo-Katugampola.tex:440-456`)**:
For $\alpha > 0$, $\rho > 0$, $0 < a$, $0 < t$, and $c : \mathbb{N} \to \mathbb{R}$,
$${}^C D_{a^+}^{\alpha; \rho}\left(
  \sum_{k=0}^{\lceil \alpha \rceil - 1} c_k \left(\frac{t^\rho - a^\rho}{\rho}\right)^k
\right) = 0.$$ -/
theorem caputoKatugampolaDeriv_sum_scale_pow_eq_zero {α ρ a t : ℝ}
    (hα : 0 < α) (hρ : 0 < ρ) (ha : 0 < a) (ht : 0 < t) (c : ℕ → ℝ) :
    caputoKatugampolaDeriv α ρ a
      (fun s ↦ ∑ k ∈ Finset.range (Nat.ceil α), c k * ((s ^ ρ - a ^ ρ) / ρ) ^ k) t = 0 := by
  rw [caputoKatugampolaDeriv_def]
  split_ifs with hfl
  · have hceil : Nat.ceil α = Nat.floor α := by
      rw [hfl, Nat.ceil_natCast, Nat.floor_natCast]
    rw [katugampolaIteratedDeriv_sum_scale_pow hρ (Nat.ceil α) c (Nat.floor α) ht]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hlt : k < Nat.floor α := by
      rw [← hceil]
      exact Finset.mem_range.mp hk
    rw [(katugampolaIteratedDeriv_scale_pow_formula (a := a) hρ (Nat.floor α) k).2 hlt ht,
      Pi.zero_apply, mul_zero]
  · have hceil : Nat.ceil α = Nat.floor α + 1 := by
      refine le_antisymm ?_ ?_
      · rw [Nat.ceil_le, Nat.cast_add, Nat.cast_one]
        exact (Nat.lt_floor_add_one α).le
      · rw [Nat.add_one_le_ceil_iff]
        exact lt_of_le_of_ne (Nat.floor_le hα.le) (Ne.symm hfl)
    rw [hceil]
    exact caputoKatugampolaDerivOrder_sum_scale_pow_eq_zero hρ ha c

/-- **Lemma 3.1, Part 1 (iff characterization,
`Theory_of_Nonlinear_Caputo-Katugampola.tex:440-456`)**:
For $n \ge 1$, $n - 1 < \alpha \le n$, $\rho > 0$, $0 < a < b$, and
$y \in \mathcal{C}^n([a, b], \mathbb{R})$,
$(\forall t \in (a, b),\,\mathrm{psiCaputoDeriv}\,\alpha\,a\,\psi_{\rho, a}\,y\,t = 0)$ holds if and
only if there exist $c_0, \dots, c_{n-1} \in \mathbb{R}$ such that
$y(t) = \sum_{k=0}^{n-1} c_k \left(\frac{t^\rho - a^\rho}{\rho}\right)^k$ on $[a, b]$. -/
theorem psiCaputoDeriv_eq_zero_iff_exists_scale_poly {n : ℕ} {α ρ a b : ℝ} {y : ℝ → ℝ}
    (hn : 1 ≤ n) (hα1 : (n : ℝ) - 1 < α) (hα2 : α ≤ (n : ℝ)) (hρ : 0 < ρ) (ha : 0 < a)
    (hab : a < b) (hy : ContDiffOn ℝ n y (Icc a b)) :
    (∀ t ∈ Ioo a b, psiCaputoDeriv α a (katugampolaScale ρ a) y t = 0) ↔
      ∃ c : Fin n → ℝ, ∀ t ∈ Icc a b,
        y t = ∑ k : Fin n, c k * ((t ^ ρ - a ^ ρ) / ρ) ^ (k : ℕ) := by
  have hψ : IsIncreasingC1On a b (katugampolaScale ρ a) :=
    isIncreasingC1On_katugampolaScale hρ ha hab
  rw [psiCaputoDeriv_eq_zero_iff_exists_psi_poly hn hα1 hα2 hab
    (contDiffOn_katugampolaScale ha n) hψ.2 hy]
  refine exists_congr fun c ↦ forall₂_congr fun t _ ↦ ?_
  rw [katugampolaScale_self, sub_zero]
  refine iff_of_eq (congrArg (y t = ·) (Finset.sum_congr rfl fun k _ ↦ ?_))
  rw [katugampolaScale_apply, smul_eq_mul, mul_comm]

/-- **Lemma 3.1, Part 1 (iff characterization for `caputoKatugampolaDeriv`,
`Theory_of_Nonlinear_Caputo-Katugampola.tex:440-456`)**:
For $n \ge 1$, $n - 1 < \alpha \le n$, $\rho > 0$, $0 < a < b$, and
$y \in \mathcal{C}^n([a, b], \mathbb{R})$,
$(\forall t \in (a, b),\,{}^C D_{a^+}^{\alpha; \rho} y(t) = 0)$ holds if and only if there exist
$c_0, \dots, c_{n-1} \in \mathbb{R}$ such that
$y(t) = \sum_{k=0}^{n-1} c_k \left(\frac{t^\rho - a^\rho}{\rho}\right)^k$ on $[a, b]$. -/
theorem caputoKatugampolaDeriv_eq_zero_iff_exists_scale_poly {n : ℕ} {α ρ a b : ℝ} {y : ℝ → ℝ}
    (hn : 1 ≤ n) (hα1 : (n : ℝ) - 1 < α) (hα2 : α ≤ (n : ℝ)) (hρ : 0 < ρ) (ha : 0 < a)
    (hab : a < b) (hy : ContDiffOn ℝ n y (Icc a b)) :
    (∀ t ∈ Ioo a b, caputoKatugampolaDeriv α ρ a y t = 0) ↔
      ∃ c : Fin n → ℝ, ∀ t ∈ Icc a b,
        y t = ∑ k : Fin n, c k * ((t ^ ρ - a ^ ρ) / ρ) ^ (k : ℕ) := by
  rw [← psiCaputoDeriv_eq_zero_iff_exists_scale_poly hn hα1 hα2 hρ ha hab hy]
  refine forall₂_congr fun t ht ↦ ?_
  rw [caputoKatugampolaDeriv_eq_psiCaputoDeriv_of_contDiffOn hn hα1 hα2 hρ ha hab hy ht]

/-- **Lemma 3.1, Part 2 (order $0 < \alpha < 1$, Eq. `\label{u}`,
`Theory_of_Nonlinear_Caputo-Katugampola.tex:458-515`)**:
For $0 < \alpha < 1$, $\rho > 0$, $0 < a < b$, and $y \in \mathcal{C}([a, b], \mathbb{R})$ such that
$I_{a^+}^{1-\alpha; \rho}(y - y(a)) \in \mathcal{C}^1([a, b], \mathbb{R})$, for every
$t \in [a, b]$,
$$I_{a^+}^{\alpha; \rho}\left({}^C D_{a^+}^{\alpha; \rho} y\right)(t) = y(t) - y(a).$$ -/
theorem katugampolaFracIntegral_caputoKatugampolaDeriv_eq_sub {α ρ a b t : ℝ} {y : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hρ : 0 < ρ) (ha : 0 < a) (hab : a < b)
    (hy : ContinuousOn y (Icc a b))
    (hF : ContDiffOn ℝ 1 (katugampolaFracIntegral (1 - α) ρ a (fun s ↦ y s - y a)) (Icc a b))
    (ht : t ∈ Icc a b) :
    katugampolaFracIntegral α ρ a (caputoKatugampolaDeriv α ρ a y) t = y t - y a := by
  let ψ := katugampolaScale ρ a
  have hψ : IsIncreasingC1On a b ψ := isIncreasingC1On_katugampolaScale hρ ha hab
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  let F := katugampolaFracIntegral (1 - α) ρ a (fun s ↦ y s - y a)
  let g₀ := psiDerivWithin (Icc a b) ψ F
  have hg₀_cont : ContinuousOn g₀ (Icc a b) :=
    ((hψ.contDiffOn.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl).inv₀
      fun s hs ↦ (hψ.derivWithin_pos hs).ne').smul
      (hF.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl)
  have hg₀_eq : EqOn (caputoKatugampolaDeriv α ρ a y) g₀ (Ioo a b) := by
    intro s hs
    rw [caputoKatugampolaDeriv_of_mem_Ioo_zero_one hα0 hα1,
      katugampolaRLDeriv_of_mem_Ioo_zero_one hα1,
      katugampolaGammaDeriv_eq_psiDeriv hρ.ne' (lt_trans ha hs.1)]
    change psiDeriv ψ F s = psiDerivWithin (Icc a b) ψ F s
    rw [psiDeriv_def, psiDerivWithin_def,
      derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2),
      derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2)]
  have hIg_eq : ∀ s ∈ Icc a b,
      katugampolaFracIntegral α ρ a (caputoKatugampolaDeriv α ρ a y) s =
        katugampolaFracIntegral α ρ a g₀ s := by
    intro s hs
    rw [katugampolaFracIntegral_eq_psiRiemannLiouvilleIntegral hρ ha,
      katugampolaFracIntegral_eq_psiRiemannLiouvilleIntegral hρ ha]
    exact psiRiemannLiouvilleIntegral_congr fun τ hτ ↦ hg₀_eq ⟨hτ.1, hτ.2.trans_le hs.2⟩
  have hF_ftc : ∀ s ∈ Icc a b, psiRiemannLiouvilleIntegral ψ 1 a g₀ s = F s := by
    intro s hs
    have hcongr : ∫ τ in Ioo a s, deriv ψ τ • g₀ τ = ∫ τ in Ioo a s, deriv F τ :=
      setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ by
        have hτ_oo : τ ∈ Ioo a b := ⟨hτ.1, hτ.2.trans_le hs.2⟩
        dsimp [g₀]
        rw [psiDerivWithin_def, derivWithin_of_mem_nhds (Icc_mem_nhds hτ_oo.1 hτ_oo.2),
          derivWithin_of_mem_nhds (Icc_mem_nhds hτ_oo.1 hτ_oo.2), smul_eq_mul,
          mul_inv_cancel_left₀ (hψ.deriv_pos hτ_oo).ne']
    have h1 : psiRiemannLiouvilleIntegral ψ 1 a g₀ s = F s - F a := by
      rw [psiRiemannLiouvilleIntegral_one, hcongr,
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hs.1]
      exact intervalIntegral.integral_deriv_of_contDiffOn_Icc
        (hF.mono (Icc_subset_Icc_right hs.2)) hs.1
    have hFa : F a = 0 := katugampolaFracIntegral_same (1 - α) ρ a (fun s ↦ y s - y a)
    rw [h1, hFa, sub_zero]
  have hI1α_eq : ∀ s ∈ Icc a b,
      katugampolaFracIntegral (1 - α) ρ a (katugampolaFracIntegral α ρ a g₀) s = F s := by
    intro s hs
    rw [katugampolaFracIntegral_katugampolaFracIntegral_of_continuousOn h1α hα0 hρ ha hab
        hg₀_cont hs,
      sub_add_cancel, katugampolaFracIntegral_eq_psiRiemannLiouvilleIntegral hρ ha, hF_ftc s hs]
  have hIg₀_cont : ContinuousOn (katugampolaFracIntegral α ρ a g₀) (Icc a b) := by
    refine (continuousOn_psiRiemannLiouvilleIntegral hα0 hψ hg₀_cont).congr fun s _ ↦ ?_
    exact katugampolaFracIntegral_eq_psiRiemannLiouvilleIntegral hρ ha g₀
  have hysub_cont : ContinuousOn (fun s ↦ y s - y a) (Icc a b) :=
    hy.sub continuousOn_const
  have hI1_eq : ∀ s ∈ Icc a b,
      psiRiemannLiouvilleIntegral ψ 1 a (katugampolaFracIntegral α ρ a g₀) s =
        psiRiemannLiouvilleIntegral ψ 1 a (fun τ ↦ y τ - y a) s := by
    intro s hs
    have hlhs := katugampolaFracIntegral_katugampolaFracIntegral_of_continuousOn hα0 h1α hρ ha hab
      hIg₀_cont hs
    have hrhs := katugampolaFracIntegral_katugampolaFracIntegral_of_continuousOn hα0 h1α hρ ha hab
      hysub_cont hs
    have hcongr :
        katugampolaFracIntegral α ρ a
          (katugampolaFracIntegral (1 - α) ρ a (katugampolaFracIntegral α ρ a g₀)) s =
        katugampolaFracIntegral α ρ a F s := by
      rw [katugampolaFracIntegral_eq_psiRiemannLiouvilleIntegral hρ ha,
        katugampolaFracIntegral_eq_psiRiemannLiouvilleIntegral hρ ha]
      exact psiRiemannLiouvilleIntegral_congr fun τ hτ ↦
        hI1α_eq τ ⟨hτ.1.le, (hτ.2.trans_le hs.2).le⟩
    rw [add_sub_cancel] at hlhs hrhs
    rw [← katugampolaFracIntegral_eq_psiRiemannLiouvilleIntegral hρ ha,
      ← katugampolaFracIntegral_eq_psiRiemannLiouvilleIntegral hρ ha,
      ← hlhs, ← hrhs, hcongr]
  have hpt_oo : ∀ s ∈ Ioo a b, katugampolaFracIntegral α ρ a g₀ s = y s - y a := by
    intro s hs
    let w : ℝ → ℝ := fun τ ↦ katugampolaFracIntegral α ρ a g₀ τ - (y τ - y a)
    have hw_cont : ContinuousOn (fun τ ↦ deriv ψ τ * w τ) (Icc a b) := by
      refine ContinuousOn.mul ?_ (hIg₀_cont.sub hysub_cont)
      have hrp : ContinuousOn (fun τ : ℝ ↦ τ ^ (ρ - 1)) (Icc a b) :=
        continuousOn_id.rpow_const fun τ (hτ : τ ∈ Icc a b) ↦ Or.inl (lt_of_lt_of_le ha hτ.1).ne'
      exact hrp.congr fun τ (hτ : τ ∈ Icc a b) ↦
        deriv_katugampolaScale hρ.ne' (lt_of_lt_of_le ha hτ.1)
    have hderiv_w : HasDerivAt (fun u ↦ ∫ τ in a..u, deriv ψ τ * w τ)
        (deriv ψ s * w s) s :=
      intervalIntegral.integral_hasDerivAt_right
        ((hw_cont.mono (Icc_subset_Icc_right hs.2.le)).intervalIntegrable_of_Icc hs.1.le)
        ((hw_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo s hs)
        (hw_cont.continuousAt (Icc_mem_nhds hs.1 hs.2))
    have hzero_int : ∀ u ∈ Ioo a b, ∫ τ in a..u, deriv ψ τ * w τ = 0 := by
      intro u hu
      have hu_cc : u ∈ Icc a b := Ioo_subset_Icc_self hu
      have h1 :
          IntegrableOn (fun τ ↦ deriv ψ τ * katugampolaFracIntegral α ρ a g₀ τ) (Ioo a u) := by
        refine (ContinuousOn.mul ?_ hIg₀_cont).integrableOn_Icc.mono_set
          (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right hu.2.le))
        have hrp : ContinuousOn (fun τ : ℝ ↦ τ ^ (ρ - 1)) (Icc a b) :=
          continuousOn_id.rpow_const fun τ (hτ : τ ∈ Icc a b) ↦
            Or.inl (lt_of_lt_of_le ha hτ.1).ne'
        exact hrp.congr fun τ (hτ : τ ∈ Icc a b) ↦
          deriv_katugampolaScale hρ.ne' (lt_of_lt_of_le ha hτ.1)
      have h2 : IntegrableOn (fun τ ↦ deriv ψ τ * (y τ - y a)) (Ioo a u) := by
        refine (ContinuousOn.mul ?_ hysub_cont).integrableOn_Icc.mono_set
          (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right hu.2.le))
        have hrp : ContinuousOn (fun τ : ℝ ↦ τ ^ (ρ - 1)) (Icc a b) :=
          continuousOn_id.rpow_const fun τ (hτ : τ ∈ Icc a b) ↦
            Or.inl (lt_of_lt_of_le ha hτ.1).ne'
        exact hrp.congr fun τ (hτ : τ ∈ Icc a b) ↦
          deriv_katugampolaScale hρ.ne' (lt_of_lt_of_le ha hτ.1)
      rw [intervalIntegral.integral_of_le hu.1.le, integral_Ioc_eq_integral_Ioo]
      have hsub_int : ∫ τ in Ioo a u, deriv ψ τ * w τ =
          (∫ τ in Ioo a u, deriv ψ τ * katugampolaFracIntegral α ρ a g₀ τ) -
            ∫ τ in Ioo a u, deriv ψ τ * (y τ - y a) := by
        rw [← integral_sub h1 h2]
        refine setIntegral_congr_fun measurableSet_Ioo fun τ _ ↦ ?_
        dsimp [w]
        ring
      rw [hsub_int]
      have heq_u := hI1_eq u hu_cc
      simp only [psiRiemannLiouvilleIntegral_one, smul_eq_mul] at heq_u
      exact sub_eq_zero.mpr heq_u
    have hderiv0 : HasDerivAt (fun u ↦ ∫ τ in a..u, deriv ψ τ * w τ) 0 s := by
      refine (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hs.1 hs.2] with u hu
      exact hzero_int u hu
    have hmul0 : deriv ψ s * w s = 0 := hderiv_w.unique hderiv0
    have hw0 : w s = 0 := by
      rcases mul_eq_zero.mp hmul0 with h1 | h2
      · exact absurd h1 (hψ.deriv_pos hs).ne'
      · exact h2
    exact sub_eq_zero.mp hw0
  have hpt_cc : ∀ s ∈ Icc a b, katugampolaFracIntegral α ρ a g₀ s = y s - y a := by
    have hcl : Icc a b ⊆ closure (Ioo a b) := (closure_Ioo hab.ne).ge
    exact EqOn.of_subset_closure hpt_oo hIg₀_cont hysub_cont Ioo_subset_Icc_self hcl
  rw [hIg_eq t ht, hpt_cc t ht]

private lemma contDiffOn_one_intervalIntegral_of_continuousOn {a b : ℝ} (hab : a ≤ b)
    {F : ℝ → ℝ} (hF : ContinuousOn F (Icc a b)) :
    ContDiffOn ℝ 1 (fun t ↦ ∫ s in a..t, F s) (Icc a b) := by
  let Fext : ℝ → ℝ := fun s ↦ F (Set.projIcc a b hab s)
  have hFext_cont : Continuous Fext :=
    hF.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      fun s ↦ (Set.projIcc a b hab s).2
  have hderiv : ∀ t : ℝ, HasDerivAt (fun u ↦ ∫ s in a..u, Fext s) (Fext t) t :=
    fun t ↦ intervalIntegral.integral_hasDerivAt_right
      (hFext_cont.intervalIntegrable a t)
      (hFext_cont.stronglyMeasurableAtFilter volume (𝓝 t))
      hFext_cont.continuousAt
  have hcd : ContDiff ℝ 1 (fun u ↦ ∫ s in a..u, Fext s) :=
    contDiff_one_iff_deriv.mpr
      ⟨fun t ↦ (hderiv t).differentiableAt,
        hFext_cont.congr fun t ↦ (hderiv t).deriv.symm⟩
  refine hcd.contDiffOn.congr fun t ht ↦ ?_
  rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
  refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
  dsimp [Fext]
  rw [Set.projIcc_of_mem hab ⟨hs.1.le, hs.2.trans ht.2⟩]

/-- If $y \in \mathcal{C}^1([a, b], \mathbb{R})$ and $\alpha < 1$, then
$I_{a^+}^{1-\alpha; \rho}(y - y(a)) \in \mathcal{C}^1([a, b], \mathbb{R})$. -/
theorem contDiffOn_katugampolaFracIntegral_sub_of_contDiffOn {α ρ a b : ℝ} {y : ℝ → ℝ}
    (hα1 : α < 1) (hρ : 0 < ρ) (ha : 0 < a) (hab : a < b)
    (hy : ContDiffOn ℝ 1 y (Icc a b)) :
    ContDiffOn ℝ 1 (katugampolaFracIntegral (1 - α) ρ a (fun s ↦ y s - y a)) (Icc a b) := by
  let ψ := katugampolaScale ρ a
  have hψ : IsIncreasingC1On a b ψ := isIncreasingC1On_katugampolaScale hρ ha hab
  have hψ_cn : ContDiffOn ℝ 1 ψ (Icc a b) := contDiffOn_katugampolaScale ha 1
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  let w₁ := iteratedPsiDerivWithin 1 (Icc a b) ψ y
  have hw₁_cont : ContinuousOn w₁ (Icc a b) := by
    have hw₁_eq : w₁ = fun s ↦ (derivWithin ψ (Icc a b) s)⁻¹ • derivWithin y (Icc a b) s :=
      funext fun s ↦ by
        change iteratedPsiDerivWithin 1 (Icc a b) ψ y s = _
        rw [iteratedPsiDerivWithin_one, psiDerivWithin_def]
    rw [hw₁_eq]
    exact ((hψ_cn.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl).inv₀
      fun s hs ↦ (hψ.derivWithin_pos hs).ne').smul
      (hy.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl)
  have htaylor : ∀ s ∈ Icc a b, y s - y a = psiRiemannLiouvilleIntegral ψ 1 a w₁ s := by
    intro s hs
    have h1 := eq_sum_psi_taylor_add_psiRiemannLiouvilleIntegral le_rfl hab hψ_cn hψ.2 hy hs
    simp only [Finset.range_one, Finset.sum_singleton, pow_zero, Nat.factorial_zero, Nat.cast_one,
      div_one, one_smul, iteratedPsiDerivWithin_zero, Nat.cast_one] at h1
    exact sub_eq_iff_eq_add'.mpr h1
  let g := psiRiemannLiouvilleIntegral ψ (1 - α) a w₁
  have hg_cont : ContinuousOn g (Icc a b) :=
    continuousOn_psiRiemannLiouvilleIntegral h1α hψ hw₁_cont
  have hI_eq : EqOn (katugampolaFracIntegral (1 - α) ρ a (fun s ↦ y s - y a))
      (fun t ↦ ∫ s in a..t, s ^ (ρ - 1) * g s) (Icc a b) := by
    intro t ht
    rw [katugampolaFracIntegral_eq_psiRiemannLiouvilleIntegral hρ ha,
      psiRiemannLiouvilleIntegral_congr (g := psiRiemannLiouvilleIntegral ψ 1 a w₁)
        (fun s hs ↦ htaylor s ⟨hs.1.le, (hs.2.trans_le ht.2).le⟩),
      psiRiemannLiouvilleIntegral_psiRiemannLiouvilleIntegral h1α zero_lt_one hψ hw₁_cont ht,
      show (1 - α) + 1 = (1 : ℝ) + (1 - α) by ring,
      ← psiRiemannLiouvilleIntegral_psiRiemannLiouvilleIntegral zero_lt_one h1α hψ hw₁_cont ht,
      psiRiemannLiouvilleIntegral_one]
    dsimp only
    rw [intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    rw [deriv_katugampolaScale hρ.ne' (lt_trans ha hs.1), smul_eq_mul]
  have hfg_cont : ContinuousOn (fun s ↦ s ^ (ρ - 1) * g s) (Icc a b) :=
    (continuousOn_id.rpow_const fun s (hs : s ∈ Icc a b) ↦
      Or.inl (lt_of_lt_of_le ha hs.1).ne').mul hg_cont
  exact (contDiffOn_one_intervalIntegral_of_continuousOn hab.le hfg_cont).congr hI_eq

/-- **Lemma 3.1, Part 2 ($C^1$ specialization for $0 < \alpha < 1$, Eq. `\label{u}`,
`Theory_of_Nonlinear_Caputo-Katugampola.tex:458-515`)**:
For $0 < \alpha < 1$, $\rho > 0$, $0 < a < b$, $y \in \mathcal{C}^1([a, b], \mathbb{R})$, and
$t \in [a, b]$,
$$I_{a^+}^{\alpha; \rho}\left({}^C D_{a^+}^{\alpha; \rho} y\right)(t) = y(t) - y(a).$$ -/
theorem katugampolaFracIntegral_caputoKatugampolaDeriv_eq_sub_of_contDiffOn
    {α ρ a b t : ℝ} {y : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hρ : 0 < ρ) (ha : 0 < a) (hab : a < b)
    (hy : ContDiffOn ℝ 1 y (Icc a b)) (ht : t ∈ Icc a b) :
    katugampolaFracIntegral α ρ a (caputoKatugampolaDeriv α ρ a y) t = y t - y a :=
  katugampolaFracIntegral_caputoKatugampolaDeriv_eq_sub hα0 hα1 hρ ha hab hy.continuousOn
    (contDiffOn_katugampolaFracIntegral_sub_of_contDiffOn hα1 hρ ha hab hy) ht

/-- **Lemma 3.1, Part 2 (general order $n - 1 < \alpha \le n$, Eq. `\label{u}`,
`Theory_of_Nonlinear_Caputo-Katugampola.tex:458-515`)**:
For $n \ge 1$, $n - 1 < \alpha \le n$, $\rho > 0$, $0 < a < b$, and
$y \in \mathcal{C}^n([a, b], \mathbb{R})$, there exist coefficients
$c_0, c_1, \dots, c_{n-1} \in \mathbb{R}$ such that for all $t \in [a, b]$,
$$I_{a^+}^{\alpha; \rho}\left(\mathrm{psiCaputoDeriv}\,\alpha\,a\,\psi_{\rho, a}\,y\right)(t) =
  y(t) + \sum_{k=0}^{n-1} c_k \left(\frac{t^\rho - a^\rho}{\rho}\right)^k.$$ -/
theorem katugampolaFracIntegral_psiCaputoDeriv_eq_add_sum_scale_pow
    {n : ℕ} {α ρ a b : ℝ} {y : ℝ → ℝ}
    (hn : 1 ≤ n) (hα1 : (n : ℝ) - 1 < α) (hα2 : α ≤ (n : ℝ))
    (hρ : 0 < ρ) (ha : 0 < a) (hab : a < b) (hy : ContDiffOn ℝ n y (Icc a b)) :
    ∃ c : Fin n → ℝ, ∀ t ∈ Icc a b,
      katugampolaFracIntegral α ρ a (psiCaputoDeriv α a (katugampolaScale ρ a) y) t =
        y t + ∑ k : Fin n, c k * ((t ^ ρ - a ^ ρ) / ρ) ^ (k : ℕ) := by
  let ψ := katugampolaScale ρ a
  have hψ : IsIncreasingC1On a b ψ := isIncreasingC1On_katugampolaScale hρ ha hab
  have hψ_cn : ContDiffOn ℝ n ψ (Icc a b) := contDiffOn_katugampolaScale ha n
  have hα_pos : 0 < α := lt_of_le_of_lt (sub_nonneg.mpr (by exact_mod_cast hn)) hα1
  let wn := iteratedPsiDerivWithin n (Icc a b) ψ y
  have hwn_cont : ContinuousOn wn (Icc a b) := by
    have hstep : ∀ k ≤ n,
        ContDiffOn ℝ (n - k : ℕ) (iteratedPsiDerivWithin k (Icc a b) ψ y) (Icc a b) := by
      intro k
      induction k with
      | zero => intro _; simpa using hy
      | succ k ih =>
        intro hk
        have h_ih := ih (Nat.le_of_succ_le hk)
        rw [iteratedPsiDerivWithin_succ]
        exact ((hψ_cn.derivWithin (uniqueDiffOn_Icc hab)
          (by exact_mod_cast (by omega : n - (k + 1) + 1 ≤ n))).inv
          fun t ht ↦ (hψ.2 t ht).ne').smul
          (h_ih.derivWithin (uniqueDiffOn_Icc hab)
            (by exact_mod_cast (by omega : n - (k + 1) + 1 ≤ n - k)))
    exact (hstep n le_rfl).continuousOn
  refine ⟨fun k ↦ -(((k : ℕ).factorial : ℝ)⁻¹ * iteratedPsiDerivWithin (k : ℕ) (Icc a b) ψ y a),
    fun t ht ↦ ?_⟩
  have htaylor := eq_sum_psi_taylor_add_psiRiemannLiouvilleIntegral hn hab hψ_cn hψ.2 hy ht
  have hI_eq : katugampolaFracIntegral α ρ a (psiCaputoDeriv α a ψ y) t =
      psiRiemannLiouvilleIntegral ψ (n : ℝ) a wn t := by
    rw [katugampolaFracIntegral_eq_psiRiemannLiouvilleIntegral hρ ha]
    rcases eq_or_lt_of_le hα2 with rfl | hlt
    · refine psiRiemannLiouvilleIntegral_congr fun τ hτ ↦ ?_
      have hτ_oo : τ ∈ Ioo a b := ⟨hτ.1, hτ.2.trans_le ht.2⟩
      rw [psiCaputoDeriv_natCast]
      exact eqOn_iteratedPsiDeriv_iteratedPsiDerivWithin_Icc n a b ψ y hτ_oo
    · have hsem := psiRiemannLiouvilleIntegral_psiRiemannLiouvilleIntegral hα_pos
        (sub_pos.mpr hlt) hψ hwn_cont ht
      rw [show α + ((n : ℝ) - α) = (n : ℝ) by ring] at hsem
      rw [← hsem]
      refine psiRiemannLiouvilleIntegral_congr fun τ hτ ↦ ?_
      have hτ_oo : τ ∈ Ioo a b := ⟨hτ.1, hτ.2.trans_le ht.2⟩
      rw [psiCaputoDeriv_of_mem_Ioo hα1 hlt, psiCaputoDerivOrder_def]
      exact psiRiemannLiouvilleIntegral_congr fun s hs ↦
        eqOn_iteratedPsiDeriv_iteratedPsiDerivWithin_Icc n a b ψ y ⟨hs.1, hs.2.trans hτ_oo.2⟩
  rw [hI_eq, htaylor, ← Fin.sum_univ_eq_sum_range]
  have hsum_cancel :
      (∑ k : Fin n, ((ψ t - ψ a) ^ (k : ℕ) / ((k : ℕ).factorial : ℝ)) •
          iteratedPsiDerivWithin (k : ℕ) (Icc a b) ψ y a) +
        (∑ k : Fin n,
          -(((k : ℕ).factorial : ℝ)⁻¹ * iteratedPsiDerivWithin (k : ℕ) (Icc a b) ψ y a) *
            ((t ^ ρ - a ^ ρ) / ρ) ^ (k : ℕ)) = 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    dsimp [ψ]
    rw [katugampolaScale_self, sub_zero, katugampolaScale_apply]
    ring
  linarith

/-- **Lemma 3.1, Part 2 (general order $n - 1 < \alpha \le n$ for `caputoKatugampolaDeriv`, Eq.
`\label{u}`, `Theory_of_Nonlinear_Caputo-Katugampola.tex:458-515`)**:
For $n \ge 1$, $n - 1 < \alpha \le n$, $\rho > 0$, $0 < a < b$, and
$y \in \mathcal{C}^n([a, b], \mathbb{R})$, there exist coefficients
$c_0, c_1, \dots, c_{n-1} \in \mathbb{R}$ such that for all $t \in [a, b]$,
$$I_{a^+}^{\alpha; \rho}\left({}^C D_{a^+}^{\alpha; \rho} y\right)(t) =
  y(t) + \sum_{k=0}^{n-1} c_k \left(\frac{t^\rho - a^\rho}{\rho}\right)^k.$$ -/
theorem katugampolaFracIntegral_caputoKatugampolaDeriv_eq_add_sum_scale_pow
    {n : ℕ} {α ρ a b : ℝ} {y : ℝ → ℝ}
    (hn : 1 ≤ n) (hα1 : (n : ℝ) - 1 < α) (hα2 : α ≤ (n : ℝ))
    (hρ : 0 < ρ) (ha : 0 < a) (hab : a < b) (hy : ContDiffOn ℝ n y (Icc a b)) :
    ∃ c : Fin n → ℝ, ∀ t ∈ Icc a b,
      katugampolaFracIntegral α ρ a (caputoKatugampolaDeriv α ρ a y) t =
        y t + ∑ k : Fin n, c k * ((t ^ ρ - a ^ ρ) / ρ) ^ (k : ℕ) := by
  obtain ⟨c, hc⟩ :=
    katugampolaFracIntegral_psiCaputoDeriv_eq_add_sum_scale_pow hn hα1 hα2 hρ ha hab hy
  refine ⟨c, fun t ht ↦ ?_⟩
  rw [← hc t ht, katugampolaFracIntegral_eq_psiRiemannLiouvilleIntegral hρ ha,
    katugampolaFracIntegral_eq_psiRiemannLiouvilleIntegral hρ ha]
  exact psiRiemannLiouvilleIntegral_congr fun s hs ↦
    caputoKatugampolaDeriv_eq_psiCaputoDeriv_of_contDiffOn hn hα1 hα2 hρ ha hab hy
      ⟨hs.1, hs.2.trans_le ht.2⟩

/-! ### 2. Lemma 3.2: Linear Anti-Periodic Boundary Value Problem -/

/-- Solution predicate for the linear anti-periodic Caputo–Katugampola boundary value problem
(\ref{eq1})–(\ref{eq2}) (`Theory_of_Nonlinear_Caputo-Katugampola.tex:523-529`):
$$
\begin{cases}
  {}^c D_{a^+}^{\alpha; \rho} y(t) = g(t), & t \in (a, b), \\
  y(a) + y(b) = 0,
\end{cases}
$$
where $y \in \mathcal{C}([a, b], \mathbb{R})$ with
$I_{a^+}^{1-\alpha; \rho}(y - y(a)) \in \mathcal{C}^1([a, b], \mathbb{R})$. -/
def IsLinearAntiPeriodicCKSolution (α ρ a b : ℝ) (g y : ℝ → ℝ) : Prop :=
  ContinuousOn y (Icc a b) ∧
    ContDiffOn ℝ 1 (katugampolaFracIntegral (1 - α) ρ a (fun s ↦ y s - y a)) (Icc a b) ∧
    (∀ t ∈ Ioo a b, caputoKatugampolaDeriv α ρ a y t = g t) ∧
    y a + y b = 0

/-- Simp characterization of `IsLinearAntiPeriodicCKSolution`. -/
@[simp]
theorem isLinearAntiPeriodicCKSolution_iff_def {α ρ a b : ℝ} {g y : ℝ → ℝ} :
    IsLinearAntiPeriodicCKSolution α ρ a b g y ↔
      ContinuousOn y (Icc a b) ∧
        ContDiffOn ℝ 1 (katugampolaFracIntegral (1 - α) ρ a (fun s ↦ y s - y a)) (Icc a b) ∧
        (∀ t ∈ Ioo a b, caputoKatugampolaDeriv α ρ a y t = g t) ∧
        y a + y b = 0 :=
  Iff.rfl

/-- Explicit solution operator for the linear anti-periodic boundary value problem (Eq. `\label{7}`,
`Theory_of_Nonlinear_Caputo-Katugampola.tex:531-536`):
$$y(t) = -\frac{1}{2} I_{a^+}^{\alpha; \rho} g(b) + I_{a^+}^{\alpha; \rho} g(t).$$ -/
noncomputable def linearAntiPeriodicCKSolution (α ρ a b : ℝ) (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  -(1 / 2) * katugampolaFracIntegral α ρ a g b + katugampolaFracIntegral α ρ a g t

/-- Unfolding lemma for `linearAntiPeriodicCKSolution`. -/
lemma linearAntiPeriodicCKSolution_def (α ρ a b : ℝ) (g : ℝ → ℝ) (t : ℝ) :
    linearAntiPeriodicCKSolution α ρ a b g t =
      -(1 / 2) * katugampolaFracIntegral α ρ a g b + katugampolaFracIntegral α ρ a g t := by
  rfl

/-- Explicit integral formula for `linearAntiPeriodicCKSolution` matching Equation (\ref{7})
(`Theory_of_Nonlinear_Caputo-Katugampola.tex:531-536`) verbatim:
$$y(t) = -\frac{1}{2}\frac{\rho^{1-\alpha}}{\Gamma(\alpha)}
  \int_a^b s^{\rho-1}(b^\rho - s^\rho)^{\alpha-1} g(s)\,ds
  + \frac{\rho^{1-\alpha}}{\Gamma(\alpha)}
  \int_a^t s^{\rho-1}(t^\rho - s^\rho)^{\alpha-1} g(s)\,ds.$$ -/
theorem linearAntiPeriodicCKSolution_eq_integral {α ρ a b t : ℝ} (hρ : 0 < ρ) (ha : 0 ≤ a)
    (g : ℝ → ℝ) :
    linearAntiPeriodicCKSolution α ρ a b g t =
      -(1 / 2) * (ρ ^ (1 - α) / Real.Gamma α) *
          (∫ s in Ioo a b, s ^ (ρ - 1) * (b ^ ρ - s ^ ρ) ^ (α - 1) * g s) +
        (ρ ^ (1 - α) / Real.Gamma α) *
          (∫ s in Ioo a t, s ^ (ρ - 1) * (t ^ ρ - s ^ ρ) ^ (α - 1) * g s) := by
  rw [linearAntiPeriodicCKSolution_def,
    katugampolaFracIntegral_eq_rho_rpow_mul_integral hρ ha g,
    katugampolaFracIntegral_eq_rho_rpow_mul_integral hρ ha g]
  ring

/-- For any continuous $g \in \mathcal{C}([a, b], \mathbb{R})$,
$I_{a^+}^{1-\alpha; \rho}(I_{a^+}^{\alpha; \rho} g) \in \mathcal{C}^1([a, b], \mathbb{R})$ when
$0 < \alpha < 1$. -/
theorem contDiffOn_katugampolaFracIntegral_of_continuousOn {α ρ a b : ℝ} {g : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hρ : 0 < ρ) (ha : 0 < a) (hab : a < b)
    (hg : ContinuousOn g (Icc a b)) :
    ContDiffOn ℝ 1 (katugampolaFracIntegral (1 - α) ρ a (katugampolaFracIntegral α ρ a g))
      (Icc a b) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hI_eq : EqOn (katugampolaFracIntegral (1 - α) ρ a (katugampolaFracIntegral α ρ a g))
      (fun t ↦ ∫ s in a..t, s ^ (ρ - 1) * g s) (Icc a b) := by
    intro t ht
    rw [katugampolaFracIntegral_katugampolaFracIntegral_of_continuousOn h1α hα0 hρ ha hab hg ht,
      sub_add_cancel, katugampolaFracIntegral_eq_psiRiemannLiouvilleIntegral hρ ha,
      psiRiemannLiouvilleIntegral_one]
    dsimp only
    rw [intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    rw [deriv_katugampolaScale hρ.ne' (lt_trans ha hs.1), smul_eq_mul]
  have hfg_cont : ContinuousOn (fun s ↦ s ^ (ρ - 1) * g s) (Icc a b) :=
    (continuousOn_id.rpow_const fun s (hs : s ∈ Icc a b) ↦
      Or.inl (lt_of_lt_of_le ha hs.1).ne').mul hg
  exact (contDiffOn_one_intervalIntegral_of_continuousOn hab.le hfg_cont).congr hI_eq

/-- `linearAntiPeriodicCKSolution α ρ a b g` is a solution of the linear anti-periodic boundary
value problem (\ref{eq1})–(\ref{eq2}) whenever $0 < \alpha < 1$, $\rho > 0$, $0 < a < b$, and
$g \in \mathcal{C}([a, b], \mathbb{R})$. -/
theorem isLinearAntiPeriodicCKSolution_linearAntiPeriodicCKSolution {α ρ a b : ℝ} {g : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hρ : 0 < ρ) (ha : 0 < a) (hab : a < b)
    (hg : ContinuousOn g (Icc a b)) :
    IsLinearAntiPeriodicCKSolution α ρ a b g (linearAntiPeriodicCKSolution α ρ a b g) := by
  let ψ := katugampolaScale ρ a
  have hψ : IsIncreasingC1On a b ψ := isIncreasingC1On_katugampolaScale hρ ha hab
  have hIg_cont : ContinuousOn (katugampolaFracIntegral α ρ a g) (Icc a b) :=
    (continuousOn_psiRiemannLiouvilleIntegral hα0 hψ hg).congr fun s _ ↦
      katugampolaFracIntegral_eq_psiRiemannLiouvilleIntegral hρ ha g
  have hsub_eq :
      (fun s ↦ linearAntiPeriodicCKSolution α ρ a b g s -
          linearAntiPeriodicCKSolution α ρ a b g a) =
        katugampolaFracIntegral α ρ a g := by
    ext s
    rw [linearAntiPeriodicCKSolution_def, linearAntiPeriodicCKSolution_def,
      katugampolaFracIntegral_same]
    ring
  refine ⟨continuousOn_const.add hIg_cont, ?_, ?_, ?_⟩
  · rw [hsub_eq]
    exact contDiffOn_katugampolaFracIntegral_of_continuousOn hα0 hα1 hρ ha hab hg
  · intro t ht
    have hsub_I :
        (fun s ↦ katugampolaFracIntegral α ρ a g s - katugampolaFracIntegral α ρ a g a) =
          katugampolaFracIntegral α ρ a g := by
      ext s
      rw [katugampolaFracIntegral_same, sub_zero]
    rw [caputoKatugampolaDeriv_of_mem_Ioo_zero_one hα0 hα1, hsub_eq, ← hsub_I,
      ← caputoKatugampolaDeriv_of_mem_Ioo_zero_one hα0 hα1]
    exact caputoKatugampolaDeriv_katugampolaFracIntegral_of_continuousOn hα0 hα1 hρ ha hab hg ht
  · rw [linearAntiPeriodicCKSolution_def, linearAntiPeriodicCKSolution_def,
      katugampolaFracIntegral_same]
    ring

/-- **Lemma 3.2 (`\label{L1}`, Eqs. `\label{eq1}`,
`Theory_of_Nonlinear_Caputo-Katugampola.tex:517-558`)**:
For $0 < \alpha < 1$, $\rho > 0$, $0 < a < b$, and $g \in \mathcal{C}([a, b], \mathbb{R})$, a
function $y : \mathbb{R} \to \mathbb{R}$ solves the linear anti-periodic boundary value problem
(\ref{eq1})–(\ref{eq2}) if and only if $y$ is continuous on $[a, b]$ and coincides on $[a, b]$ with
`linearAntiPeriodicCKSolution α ρ a b g` (Equation (\ref{7})). -/
theorem isLinearAntiPeriodicCKSolution_iff {α ρ a b : ℝ} {g y : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hρ : 0 < ρ) (ha : 0 < a) (hab : a < b)
    (hg : ContinuousOn g (Icc a b)) :
    IsLinearAntiPeriodicCKSolution α ρ a b g y ↔
      ContinuousOn y (Icc a b) ∧ EqOn y (linearAntiPeriodicCKSolution α ρ a b g) (Icc a b) := by
  constructor
  · rintro ⟨hy_cont, hF, hderiv, hbdy⟩
    refine ⟨hy_cont, fun t ht ↦ ?_⟩
    have hcomp : ∀ s ∈ Icc a b, y s = y a + katugampolaFracIntegral α ρ a g s := by
      intro s hs
      have h1 := katugampolaFracIntegral_caputoKatugampolaDeriv_eq_sub hα0 hα1 hρ ha hab
        hy_cont hF hs
      have h2 : katugampolaFracIntegral α ρ a (caputoKatugampolaDeriv α ρ a y) s =
          katugampolaFracIntegral α ρ a g s := by
        rw [katugampolaFracIntegral_eq_psiRiemannLiouvilleIntegral hρ ha,
          katugampolaFracIntegral_eq_psiRiemannLiouvilleIntegral hρ ha]
        exact psiRiemannLiouvilleIntegral_congr fun τ hτ ↦ hderiv τ ⟨hτ.1, hτ.2.trans_le hs.2⟩
      linarith
    have h_at_b := hcomp b ⟨hab.le, le_rfl⟩
    have hya : y a = -(1 / 2) * katugampolaFracIntegral α ρ a g b := by
      linarith
    rw [hcomp t ht, hya, linearAntiPeriodicCKSolution_def]
  · rintro ⟨_, heq⟩
    have hsol := isLinearAntiPeriodicCKSolution_linearAntiPeriodicCKSolution hα0 hα1 hρ ha hab hg
    have hsub_eq : EqOn (fun s ↦ y s - y a)
        (fun s ↦ linearAntiPeriodicCKSolution α ρ a b g s -
          linearAntiPeriodicCKSolution α ρ a b g a) (Icc a b) :=
      fun s hs ↦ by
        dsimp only
        rw [heq hs, heq ⟨le_rfl, hab.le⟩]
    have hI_eq : EqOn (katugampolaFracIntegral (1 - α) ρ a (fun s ↦ y s - y a))
        (katugampolaFracIntegral (1 - α) ρ a
          (fun s ↦ linearAntiPeriodicCKSolution α ρ a b g s -
            linearAntiPeriodicCKSolution α ρ a b g a)) (Icc a b) := by
      intro s hs
      rw [katugampolaFracIntegral_eq_psiRiemannLiouvilleIntegral hρ ha,
        katugampolaFracIntegral_eq_psiRiemannLiouvilleIntegral hρ ha]
      exact psiRiemannLiouvilleIntegral_congr fun τ hτ ↦
        hsub_eq ⟨hτ.1.le, (hτ.2.trans_le hs.2).le⟩
    refine ⟨hsol.1.congr heq, hsol.2.1.congr hI_eq, fun t ht ↦ ?_, ?_⟩
    · rw [caputoKatugampolaDeriv_of_mem_Ioo_zero_one hα0 hα1,
        katugampolaRLDeriv_of_mem_Ioo_zero_one hα1,
        katugampolaGammaDeriv_def,
        ((hI_eq.mono Ioo_subset_Icc_self).eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht)).deriv_eq,
        ← katugampolaGammaDeriv_def,
        ← katugampolaRLDeriv_of_mem_Ioo_zero_one hα1,
        ← caputoKatugampolaDeriv_of_mem_Ioo_zero_one hα0 hα1]
      exact hsol.2.2.1 t ht
    · rw [heq ⟨le_rfl, hab.le⟩, heq ⟨hab.le, le_rfl⟩]
      exact hsol.2.2.2

/-- Canonical extension of `y : C(Icc a b, ℝ)` to `ℝ → ℝ` via `Set.projIcc a b`, coinciding with
`y` on $[a, b]$. -/
noncomputable def extendIcc {a b : ℝ} (y : C(Icc a b, ℝ)) (t : ℝ) : ℝ :=
  if hab : a ≤ b then y (Set.projIcc a b hab t) else 0

/-- Unfolding lemma for `extendIcc`. -/
lemma extendIcc_def {a b : ℝ} (y : C(Icc a b, ℝ)) (t : ℝ) :
    extendIcc y t = if hab : a ≤ b then y (Set.projIcc a b hab t) else 0 := by
  rfl

/-- On `Icc a b`, `extendIcc` evaluates to `y`. -/
@[simp]
theorem extendIcc_coe {a b : ℝ} (y : C(Icc a b, ℝ)) (t : Icc a b) :
    extendIcc y t = y t := by
  have hab : a ≤ b := t.2.1.trans t.2.2
  simp [extendIcc_def, hab]

/-- For `t ∈ Icc a b`, `extendIcc y t = y ⟨t, ht⟩`. -/
theorem extendIcc_of_mem {a b : ℝ} (y : C(Icc a b, ℝ)) {t : ℝ} (ht : t ∈ Icc a b) :
    extendIcc y t = y ⟨t, ht⟩ := by
  have hab : a ≤ b := ht.1.trans ht.2
  simp [extendIcc_def, hab, Set.projIcc_of_mem hab ht]

/-- Global continuity of `extendIcc y` when $a \le b$. -/
theorem continuous_extendIcc {a b : ℝ} (hab : a ≤ b) (y : C(Icc a b, ℝ)) :
    Continuous (extendIcc y) := by
  have heq : extendIcc y = fun t ↦ y (Set.projIcc a b hab t) := by
    ext t
    simp [extendIcc_def, hab]
  rw [heq]
  exact y.continuous.comp continuous_projIcc

/-- Continuity of `extendIcc y` on `Icc a b`. -/
theorem continuousOn_extendIcc {a b : ℝ} (y : C(Icc a b, ℝ)) :
    ContinuousOn (extendIcc y) (Icc a b) := by
  rcases le_or_gt a b with hab | hba
  · exact (continuous_extendIcc hab y).continuousOn
  · rw [Icc_eq_empty (not_le.mpr hba)]
    exact continuousOn_empty _

/-- **Lemma 3.2 (unique existence in $\mathcal{C}([a, b], \mathbb{R})$,
`Theory_of_Nonlinear_Caputo-Katugampola.tex:517-558`)**:
For $0 < \alpha < 1$, $\rho > 0$, $0 < a < b$, and $g \in \mathcal{C}([a, b], \mathbb{R})$, there
exists a unique $y \in C(Icc a b, ℝ)$ solving the linear anti-periodic boundary value problem
(\ref{eq1})–(\ref{eq2}), and it is given by Equation (\ref{7}). -/
theorem existsUnique_linearAntiPeriodicCKSolution {α ρ a b : ℝ} {g : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hρ : 0 < ρ) (ha : 0 < a) (hab : a < b)
    (hg : ContinuousOn g (Icc a b)) :
    ∃! y : C(Icc a b, ℝ),
      IsLinearAntiPeriodicCKSolution α ρ a b g (extendIcc y) := by
  have hsol := isLinearAntiPeriodicCKSolution_linearAntiPeriodicCKSolution hα0 hα1 hρ ha hab hg
  let y₀ : C(Icc a b, ℝ) :=
    ⟨(Icc a b).domRestrict (linearAntiPeriodicCKSolution α ρ a b g),
      continuousOn_iff_continuous_domRestrict.mp hsol.1⟩
  refine ⟨y₀, ?_, fun y hy ↦ ?_⟩
  · change IsLinearAntiPeriodicCKSolution α ρ a b g (extendIcc y₀)
    rw [isLinearAntiPeriodicCKSolution_iff hα0 hα1 hρ ha hab hg]
    refine ⟨continuousOn_extendIcc y₀, fun t ht ↦ ?_⟩
    rw [extendIcc_of_mem y₀ ht]
    rfl
  · obtain ⟨_, heq⟩ := (isLinearAntiPeriodicCKSolution_iff hα0 hα1 hρ ha hab hg).mp hy
    ext t
    have ht := heq t.2
    rw [extendIcc_coe] at ht
    exact ht

/-! ### 3. Lemma 3.3 (Eq. `\label{r}`): Fixed-Point Equivalence for the Nonlinear BVP -/

/-- Solution predicate for the nonlinear anti-periodic Caputo–Katugampola boundary value problem
(1.1)–(1.2) (`Theory_of_Nonlinear_Caputo-Katugampola.tex:98-105`):
$$
\begin{cases}
  {}^c D_{a^+}^{\alpha; \rho} y(t) = f(t, y(t)), & t \in J = [a, b],\; 0 < \alpha < 1, \\
  y(a) + y(b) = 0.
\end{cases}
$$ -/
def IsAntiPeriodicCKSolution (α ρ a b : ℝ) (f : ℝ → ℝ → ℝ) (y : C(Icc a b, ℝ)) : Prop :=
  IsLinearAntiPeriodicCKSolution α ρ a b
    (fun s ↦ f s (extendIcc y s)) (extendIcc y)

/-- Simp characterization of `IsAntiPeriodicCKSolution`. -/
@[simp]
theorem isAntiPeriodicCKSolution_iff_linear {α ρ a b : ℝ}
    (f : ℝ → ℝ → ℝ) (y : C(Icc a b, ℝ)) :
    IsAntiPeriodicCKSolution α ρ a b f y ↔
      IsLinearAntiPeriodicCKSolution α ρ a b
        (fun s ↦ f s (extendIcc y s)) (extendIcc y) :=
  Iff.rfl

/-- The nonlinear integral operator $T : \mathcal{C}(J, \mathbb{R}) \to \mathcal{C}(J, \mathbb{R})$
defined by Equation (\ref{r}) (`Theory_of_Nonlinear_Caputo-Katugampola.tex:573-579`):
$$Ty(t) = -\frac{1}{2}\frac{\rho^{1-\alpha}}{\Gamma(\alpha)}
  \int_a^b s^{\rho-1}(b^\rho - s^\rho)^{\alpha-1} f(s, y(s))\,ds
  + \frac{\rho^{1-\alpha}}{\Gamma(\alpha)}
  \int_a^t s^{\rho-1}(t^\rho - s^\rho)^{\alpha-1} f(s, y(s))\,ds.$$ -/
noncomputable def antiPeriodicCKOperator (α ρ a b : ℝ) (hα : 0 < α) (hρ : 0 < ρ)
    (ha : 0 < a) (hab : a < b) (f : ℝ → ℝ → ℝ)
    (hf : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ univ))
    (y : C(Icc a b, ℝ)) : C(Icc a b, ℝ) :=
  ⟨(Icc a b).domRestrict
      (linearAntiPeriodicCKSolution α ρ a b (fun s ↦ f s (extendIcc y s))),
    by
      have hfy_cont : ContinuousOn (fun s ↦ f s (extendIcc y s)) (Icc a b) :=
        hf.comp (continuousOn_id.prodMk (continuousOn_extendIcc y))
          (fun s hs ↦ ⟨hs, mem_univ _⟩)
      have hψ : IsIncreasingC1On a b (katugampolaScale ρ a) :=
        isIncreasingC1On_katugampolaScale hρ ha hab
      have hI_cont : ContinuousOn
          (katugampolaFracIntegral α ρ a (fun s ↦ f s (extendIcc y s))) (Icc a b) :=
        (continuousOn_psiRiemannLiouvilleIntegral hα hψ hfy_cont).congr fun s _ ↦
          katugampolaFracIntegral_eq_psiRiemannLiouvilleIntegral hρ ha _
      exact continuousOn_iff_continuous_domRestrict.mp (continuousOn_const.add hI_cont)⟩

/-- Pointwise evaluation of `antiPeriodicCKOperator` in terms of
`linearAntiPeriodicCKSolution`. -/
@[simp]
theorem antiPeriodicCKOperator_apply (α ρ a b : ℝ) (hα : 0 < α) (hρ : 0 < ρ)
    (ha : 0 < a) (hab : a < b) (f : ℝ → ℝ → ℝ)
    (hf : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ univ))
    (y : C(Icc a b, ℝ)) (t : Icc a b) :
    antiPeriodicCKOperator α ρ a b hα hρ ha hab f hf y t =
      linearAntiPeriodicCKSolution α ρ a b (fun s ↦ f s (extendIcc y s)) t := by
  rfl

/-- Explicit integral formula for `antiPeriodicCKOperator` matching Equation (\ref{r})
(`Theory_of_Nonlinear_Caputo-Katugampola.tex:573-579`). -/
theorem antiPeriodicCKOperator_eq_integral (α ρ a b : ℝ) (hα : 0 < α) (hρ : 0 < ρ)
    (ha : 0 < a) (hab : a < b) (f : ℝ → ℝ → ℝ)
    (hf : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ univ))
    (y : C(Icc a b, ℝ)) (t : Icc a b) :
    antiPeriodicCKOperator α ρ a b hα hρ ha hab f hf y t =
      -(1 / 2) * (ρ ^ (1 - α) / Real.Gamma α) *
          (∫ s in Ioo a b, s ^ (ρ - 1) * (b ^ ρ - s ^ ρ) ^ (α - 1) *
            f s (extendIcc y s)) +
        (ρ ^ (1 - α) / Real.Gamma α) *
          (∫ s in Ioo a t, s ^ (ρ - 1) * ((t : ℝ) ^ ρ - s ^ ρ) ^ (α - 1) *
            f s (extendIcc y s)) := by
  rw [antiPeriodicCKOperator_apply, linearAntiPeriodicCKSolution_eq_integral hρ ha.le]

/-- **Lemma 3.3 (Eq. `\label{r}`, `Theory_of_Nonlinear_Caputo-Katugampola.tex:560-579`)**:
For $0 < \alpha < 1$, $\rho > 0$, $0 < a < b$, and $f : [a, b] \times \mathbb{R} \to \mathbb{R}$
continuous, a function $y \in \mathcal{C}([a, b], \mathbb{R})$ solves the nonlinear anti-periodic
boundary value problem (1.1)–(1.2) if and only if $y$ is a fixed point of the operator $T$ defined
by Equation (\ref{r}). -/
theorem isAntiPeriodicCKSolution_iff_isFixedPt {α ρ a b : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hρ : 0 < ρ) (ha : 0 < a) (hab : a < b)
    (f : ℝ → ℝ → ℝ) (hf : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ univ))
    (y : C(Icc a b, ℝ)) :
    IsAntiPeriodicCKSolution α ρ a b f y ↔
      IsFixedPt (antiPeriodicCKOperator α ρ a b hα0 hρ ha hab f hf) y := by
  have hfy_cont : ContinuousOn (fun s ↦ f s (extendIcc y s)) (Icc a b) :=
    hf.comp (continuousOn_id.prodMk (continuousOn_extendIcc y))
      (fun s hs ↦ ⟨hs, mem_univ _⟩)
  rw [isAntiPeriodicCKSolution_iff_linear,
    isLinearAntiPeriodicCKSolution_iff hα0 hα1 hρ ha hab hfy_cont]
  constructor
  · rintro ⟨_, heq⟩
    ext t
    rw [antiPeriodicCKOperator_apply, ← heq t.2, extendIcc_coe]
  · intro hfix
    refine ⟨continuousOn_extendIcc y, fun t ht ↦ ?_⟩
    have hpt : (antiPeriodicCKOperator α ρ a b hα0 hρ ha hab f hf y) ⟨t, ht⟩ = y ⟨t, ht⟩ :=
      congrArg (fun z : C(Icc a b, ℝ) ↦ z ⟨t, ht⟩) hfix.eq
    rw [extendIcc_of_mem y ht, ← hpt, antiPeriodicCKOperator_apply]

/-! ### 4. Theorem 3.4: Existence and Uniqueness via Banach Contraction -/

/-- The constant $\mathcal{N} := \frac{3}{2}\frac{\rho^{-\alpha}}{\Gamma(\alpha + 1)}
(b^\rho - a^\rho)^\alpha$ from Theorem 3.4
(`Theory_of_Nonlinear_Caputo-Katugampola.tex:609-610`). -/
noncomputable def ckBoundConst (α ρ a b : ℝ) : ℝ :=
  (3 / 2) * (ρ ^ (-α) / Real.Gamma (α + 1)) * (b ^ ρ - a ^ ρ) ^ α

/-- Unfolding lemma for `ckBoundConst`. -/
lemma ckBoundConst_def (α ρ a b : ℝ) :
    ckBoundConst α ρ a b =
      (3 / 2) * (ρ ^ (-α) / Real.Gamma (α + 1)) * (b ^ ρ - a ^ ρ) ^ α := by
  rfl

/-- Positivity of $\mathcal{N}$ for $\alpha > 0$, $\rho > 0$, and $0 < a < b$. -/
theorem ckBoundConst_pos {α ρ a b : ℝ} (hα : 0 < α) (hρ : 0 < ρ) (ha : 0 ≤ a) (hab : a < b) :
    0 < ckBoundConst α ρ a b := by
  rw [ckBoundConst_def]
  have hsub : 0 < b ^ ρ - a ^ ρ := sub_pos.mpr (Real.rpow_lt_rpow ha hab hρ)
  have hG : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
  positivity

/-- Identity $\mathcal{N} = \frac{3}{2}\frac{((b^\rho - a^\rho)/\rho)^\alpha}{\Gamma(\alpha + 1)}$
for $\rho > 0$ and $0 \le a \le b$. -/
theorem ckBoundConst_eq_three_halves_mul_scale_rpow {α ρ a b : ℝ}
    (hρ : 0 < ρ) (ha : 0 ≤ a) (hab : a ≤ b) :
    ckBoundConst α ρ a b =
      (3 / 2) * (((b ^ ρ - a ^ ρ) / ρ) ^ α / Real.Gamma (α + 1)) := by
  rw [ckBoundConst_def]
  have hsub : 0 ≤ b ^ ρ - a ^ ρ := sub_nonneg.mpr (Real.rpow_le_rpow ha hab hρ.le)
  rw [Real.div_rpow hsub hρ.le, div_eq_mul_inv ((b ^ ρ - a ^ ρ) ^ α),
    ← Real.rpow_neg hρ.le]
  ring

/-- Uniform pointwise bound for `katugampolaFracIntegral`: if $|g(s)| \le M$ on $(a, t)$ for
$t \in [a, b]$, then
$|I_{a^+}^{\alpha; \rho} g(t)| \le M \frac{((b^\rho - a^\rho)/\rho)^\alpha}{\Gamma(\alpha + 1)}$. -/
theorem abs_katugampolaFracIntegral_le_of_bound {α ρ a b t M : ℝ} {g : ℝ → ℝ}
    (hα : 0 < α) (hρ : 0 < ρ) (ha : 0 < a) (hab : a < b) (ht : t ∈ Icc a b)
    (hM_nn : 0 ≤ M) (hM : ∀ s ∈ Ioo a t, |g s| ≤ M) :
    |katugampolaFracIntegral α ρ a g t| ≤
      M * (((b ^ ρ - a ^ ρ) / ρ) ^ α / Real.Gamma (α + 1)) := by
  have hψ : IsIncreasingC1On a b (katugampolaScale ρ a) :=
    isIncreasingC1On_katugampolaScale hρ ha hab
  rw [katugampolaFracIntegral_eq_psiRiemannLiouvilleIntegral hρ ha, ← Real.norm_eq_abs]
  have h1 := norm_psiRiemannLiouvilleIntegral_le_of_norm_le hα hψ ht
    (f := g) (M := M) fun s hs ↦ by
      rw [Real.norm_eq_abs]
      exact hM s hs
  have hψ_le : katugampolaScale ρ a t - katugampolaScale ρ a a ≤ (b ^ ρ - a ^ ρ) / ρ := by
    have hmono := hψ.strictMonoOn.monotoneOn ht ⟨hab.le, le_rfl⟩ ht.2
    rw [katugampolaScale_self, sub_zero, ← katugampolaScale_apply]
    exact hmono
  have hψ_nn : 0 ≤ katugampolaScale ρ a t - katugampolaScale ρ a a :=
    hψ.sub_nonneg ⟨le_rfl, hab.le⟩ ht ht.1
  have hG_pos : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
  calc
    ‖psiRiemannLiouvilleIntegral (katugampolaScale ρ a) α a g t‖
      ≤ M * (katugampolaScale ρ a t - katugampolaScale ρ a a) ^ α / Real.Gamma (α + 1) := h1
    _ ≤ M * ((b ^ ρ - a ^ ρ) / ρ) ^ α / Real.Gamma (α + 1) := by
        refine div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hψ_nn hψ_le hα.le) hM_nn) hG_pos.le
    _ = M * (((b ^ ρ - a ^ ρ) / ρ) ^ α / Real.Gamma (α + 1)) := mul_div_assoc _ _ _

/-- Fundamental $L^\infty$ bound for `linearAntiPeriodicCKSolution`: if $|g(s)| \le M$ on $(a, b)$,
then $|y(t)| \le \mathcal{N}\,M$ for all $t \in [a, b]$. -/
theorem abs_linearAntiPeriodicCKSolution_le {α ρ a b t M : ℝ} {g : ℝ → ℝ}
    (hα : 0 < α) (hρ : 0 < ρ) (ha : 0 < a) (hab : a < b) (ht : t ∈ Icc a b)
    (hM_nn : 0 ≤ M) (hM : ∀ s ∈ Ioo a b, |g s| ≤ M) :
    |linearAntiPeriodicCKSolution α ρ a b g t| ≤ ckBoundConst α ρ a b * M := by
  rw [linearAntiPeriodicCKSolution_def, ckBoundConst_eq_three_halves_mul_scale_rpow hρ ha.le hab.le]
  have hb := abs_katugampolaFracIntegral_le_of_bound hα hρ ha hab ⟨hab.le, le_rfl⟩ hM_nn hM
  have ht' := abs_katugampolaFracIntegral_le_of_bound hα hρ ha hab ht hM_nn
    (fun s hs ↦ hM s ⟨hs.1, hs.2.trans_le ht.2⟩)
  calc
    |-(1 / 2) * katugampolaFracIntegral α ρ a g b + katugampolaFracIntegral α ρ a g t|
      ≤ |-(1 / 2) * katugampolaFracIntegral α ρ a g b| +
          |katugampolaFracIntegral α ρ a g t| := abs_add_le _ _
    _ = (1 / 2) * |katugampolaFracIntegral α ρ a g b| +
          |katugampolaFracIntegral α ρ a g t| := by
        rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    _ ≤ (1 / 2) * (M * (((b ^ ρ - a ^ ρ) / ρ) ^ α / Real.Gamma (α + 1))) +
          M * (((b ^ ρ - a ^ ρ) / ρ) ^ α / Real.Gamma (α + 1)) := by linarith
    _ = (3 / 2) * (((b ^ ρ - a ^ ρ) / ρ) ^ α / Real.Gamma (α + 1)) * M := by ring

/-- **Theorem 3.4, Step 1 (Ball Invariance $T\mathcal{B}_r \subseteq \mathcal{B}_r$,
Eq. `\label{ew}`, `Theory_of_Nonlinear_Caputo-Katugampola.tex:615-663`)**:
Under the Lipschitz condition $(H_1)$ with constant $L \ge 0$, if $|f(t, 0)| \le \mu$ for all
$t \in [a, b]$, $L \mathcal{N} < 1$, and $r \ge \frac{\mu \mathcal{N}}{1 - L \mathcal{N}}$, then
$T$ maps the closed ball $\mathcal{B}_r = \{y \in \mathcal{C}(J, \mathbb{R}) : \|y\| \le r\}$ into
itself. -/
theorem antiPeriodicCKOperator_mapsTo_closedBall {α ρ a b L μ r : ℝ}
    (hα : 0 < α) (hρ : 0 < ρ) (ha : 0 < a) (hab : a < b)
    (f : ℝ → ℝ → ℝ) (hf : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ univ))
    (hL_nn : 0 ≤ L) (hLip : ∀ t ∈ Icc a b, ∀ x y : ℝ, |f t x - f t y| ≤ L * |x - y|)
    (hμ_nn : 0 ≤ μ) (hμ : ∀ t ∈ Icc a b, |f t 0| ≤ μ)
    (hLN : L * ckBoundConst α ρ a b < 1)
    (hr : μ * ckBoundConst α ρ a b / (1 - L * ckBoundConst α ρ a b) ≤ r) :
    MapsTo (antiPeriodicCKOperator α ρ a b hα hρ ha hab f hf)
      (closedBall (0 : C(Icc a b, ℝ)) r) (closedBall (0 : C(Icc a b, ℝ)) r) := by
  have hN_pos : 0 < ckBoundConst α ρ a b := ckBoundConst_pos hα hρ ha.le hab
  have h1LN : 0 < 1 - L * ckBoundConst α ρ a b := sub_pos.mpr hLN
  have hr_nn : 0 ≤ r :=
    le_trans (div_nonneg (mul_nonneg hμ_nn hN_pos.le) h1LN.le) hr
  have hr_bound : (L * r + μ) * ckBoundConst α ρ a b ≤ r := by
    have h1 := (div_le_iff₀ h1LN).mp hr
    linarith
  intro y hy
  rw [mem_closedBall_zero_iff] at hy ⊢
  rw [ContinuousMap.norm_le _ hr_nn]
  intro t
  rw [Real.norm_eq_abs, antiPeriodicCKOperator_apply]
  have hEst : |linearAntiPeriodicCKSolution α ρ a b (fun s ↦ f s (extendIcc y s)) t| ≤
      ckBoundConst α ρ a b * (L * r + μ) := by
    refine abs_linearAntiPeriodicCKSolution_le hα hρ ha hab t.2 (by positivity) fun s hs ↦ ?_
    have hs_cc : s ∈ Icc a b := Ioo_subset_Icc_self hs
    have hys : |extendIcc y s| ≤ r := by
      rw [extendIcc_of_mem y hs_cc]
      exact (ContinuousMap.norm_coe_le_norm y ⟨s, hs_cc⟩).trans hy
    calc
      |f s (extendIcc y s)|
        = |(f s (extendIcc y s) - f s 0) + f s 0| := by ring_nf
      _ ≤ |f s (extendIcc y s) - f s 0| + |f s 0| := abs_add_le _ _
      _ ≤ L * |extendIcc y s - 0| + μ :=
          add_le_add (hLip s hs_cc _ 0) (hμ s hs_cc)
      _ ≤ L * r + μ := by
          rw [sub_zero]
          exact add_le_add_left (mul_le_mul_of_nonneg_left hys hL_nn) μ
  linarith

/-- **Theorem 3.4, Step 2 (Contraction Estimate,
`Theory_of_Nonlinear_Caputo-Katugampola.tex:665-691`)**:
Under the Lipschitz condition $(H_1)$ with constant $L \ge 0$, for all
$y_1, y_2 \in \mathcal{C}([a, b], \mathbb{R})$,
$$\|T y_1 - T y_2\| \le L \mathcal{N}\,\|y_1 - y_2\|.$$ -/
theorem norm_antiPeriodicCKOperator_sub_le {α ρ a b L : ℝ}
    (hα : 0 < α) (hρ : 0 < ρ) (ha : 0 < a) (hab : a < b)
    (f : ℝ → ℝ → ℝ) (hf : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ univ))
    (hL_nn : 0 ≤ L) (hLip : ∀ t ∈ Icc a b, ∀ x y : ℝ, |f t x - f t y| ≤ L * |x - y|)
    (y₁ y₂ : C(Icc a b, ℝ)) :
    ‖antiPeriodicCKOperator α ρ a b hα hρ ha hab f hf y₁ -
      antiPeriodicCKOperator α ρ a b hα hρ ha hab f hf y₂‖ ≤
      L * ckBoundConst α ρ a b * ‖y₁ - y₂‖ := by
  have hN_pos : 0 < ckBoundConst α ρ a b := ckBoundConst_pos hα hρ ha.le hab
  have hψ : IsIncreasingC1On a b (katugampolaScale ρ a) :=
    isIncreasingC1On_katugampolaScale hρ ha hab
  let g₁ : ℝ → ℝ := fun s ↦ f s (extendIcc y₁ s)
  let g₂ : ℝ → ℝ := fun s ↦ f s (extendIcc y₂ s)
  have hg₁_cont : ContinuousOn g₁ (Icc a b) :=
    hf.comp (continuousOn_id.prodMk (continuousOn_extendIcc y₁))
      (fun s hs ↦ ⟨hs, mem_univ _⟩)
  have hg₂_cont : ContinuousOn g₂ (Icc a b) :=
    hf.comp (continuousOn_id.prodMk (continuousOn_extendIcc y₂))
      (fun s hs ↦ ⟨hs, mem_univ _⟩)
  have hI_sub : ∀ s ∈ Icc a b,
      katugampolaFracIntegral α ρ a g₁ s - katugampolaFracIntegral α ρ a g₂ s =
        katugampolaFracIntegral α ρ a (fun τ ↦ g₁ τ - g₂ τ) s := by
    intro s hs
    rw [katugampolaFracIntegral_eq_psiRiemannLiouvilleIntegral hρ ha,
      katugampolaFracIntegral_eq_psiRiemannLiouvilleIntegral hρ ha,
      katugampolaFracIntegral_eq_psiRiemannLiouvilleIntegral hρ ha]
    exact (psiRiemannLiouvilleIntegral_sub
      (ContinuousOn.psiRiemannLiouvilleIntegrable hα hψ hg₁_cont hs)
      (ContinuousOn.psiRiemannLiouvilleIntegrable hα hψ hg₂_cont hs)).symm
  rw [ContinuousMap.norm_le _ (by positivity)]
  intro t
  rw [ContinuousMap.sub_apply, antiPeriodicCKOperator_apply, antiPeriodicCKOperator_apply]
  have hdiff_eq :
      linearAntiPeriodicCKSolution α ρ a b g₁ t - linearAntiPeriodicCKSolution α ρ a b g₂ t =
        linearAntiPeriodicCKSolution α ρ a b (fun τ ↦ g₁ τ - g₂ τ) t := by
    rw [linearAntiPeriodicCKSolution_def, linearAntiPeriodicCKSolution_def,
      linearAntiPeriodicCKSolution_def, ← hI_sub b ⟨hab.le, le_rfl⟩, ← hI_sub t t.2]
    ring
  rw [Real.norm_eq_abs, hdiff_eq]
  have hEst := abs_linearAntiPeriodicCKSolution_le hα hρ ha hab t.2
    (mul_nonneg hL_nn (norm_nonneg (y₁ - y₂)))
    (g := fun τ ↦ g₁ τ - g₂ τ) fun s hs ↦ by
      have hs_cc : s ∈ Icc a b := Ioo_subset_Icc_self hs
      dsimp [g₁, g₂]
      calc
        |f s (extendIcc y₁ s) - f s (extendIcc y₂ s)|
          ≤ L * |extendIcc y₁ s - extendIcc y₂ s| := hLip s hs_cc _ _
        _ = L * |(y₁ - y₂) ⟨s, hs_cc⟩| := by
            rw [extendIcc_of_mem y₁ hs_cc, extendIcc_of_mem y₂ hs_cc,
              ContinuousMap.sub_apply]
        _ ≤ L * ‖y₁ - y₂‖ :=
            mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm (y₁ - y₂) ⟨s, hs_cc⟩) hL_nn
  linarith

/-- `LipschitzWith` formulation of the contraction estimate in Theorem 3.4. -/
theorem lipschitzWith_antiPeriodicCKOperator {α ρ a b : ℝ} {L : ℝ≥0}
    (hα : 0 < α) (hρ : 0 < ρ) (ha : 0 < a) (hab : a < b)
    (f : ℝ → ℝ → ℝ) (hf : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ univ))
    (hLip : ∀ t ∈ Icc a b, ∀ x y : ℝ, |f t x - f t y| ≤ (L : ℝ) * |x - y|) :
    LipschitzWith (L * Real.toNNReal (ckBoundConst α ρ a b))
      (antiPeriodicCKOperator α ρ a b hα hρ ha hab f hf) := by
  refine LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_
  rw [NNReal.coe_mul, Real.coe_toNNReal _ (ckBoundConst_pos hα hρ ha.le hab).le,
    dist_eq_norm, dist_eq_norm]
  exact norm_antiPeriodicCKOperator_sub_le hα hρ ha hab f hf L.2 hLip y₁ y₂

/-- **Theorem 3.4 (`\label{Th1}`, `Theory_of_Nonlinear_Caputo-Katugampola.tex:583-695`)**:
Assume that $f : [a, b] \times \mathbb{R} \to \mathbb{R}$ is continuous and satisfies the Lipschitz
condition $(H_1)$:
$$|f(t, x) - f(t, y)| \le L |x - y| \quad \forall t \in [a, b],\; x, y \in \mathbb{R}.$$
If $L \mathcal{N} < 1$, where
$\mathcal{N} = \frac{3}{2}\frac{\rho^{-\alpha}}{\Gamma(\alpha + 1)}(b^\rho - a^\rho)^\alpha$, then
the nonlinear anti-periodic Caputo–Katugampola boundary value problem (1.1)–(1.2) has a unique
solution on $J = [a, b]$. -/
theorem existsUnique_antiPeriodicCKSolution_of_lipschitz {α ρ a b L : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hρ : 0 < ρ) (ha : 0 < a) (hab : a < b)
    (f : ℝ → ℝ → ℝ) (hf : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ univ))
    (hL_nn : 0 ≤ L) (hLip : ∀ t ∈ Icc a b, ∀ x y : ℝ, |f t x - f t y| ≤ L * |x - y|)
    (hLN : L * ckBoundConst α ρ a b < 1) :
    ∃! y : C(Icc a b, ℝ), IsAntiPeriodicCKSolution α ρ a b f y := by
  let L_nn : ℝ≥0 := ⟨L, hL_nn⟩
  let N_nn : ℝ≥0 := Real.toNNReal (ckBoundConst α ρ a b)
  have hK_lt : L_nn * N_nn < 1 := by
    rw [← NNReal.coe_lt_one, NNReal.coe_mul,
      Real.coe_toNNReal _ (ckBoundConst_pos hα0 hρ ha.le hab).le]
    exact hLN
  have hContract : ContractingWith (L_nn * N_nn)
      (antiPeriodicCKOperator α ρ a b hα0 hρ ha hab f hf) :=
    ⟨hK_lt, lipschitzWith_antiPeriodicCKOperator (L := L_nn) hα0 hρ ha hab f hf hLip⟩
  obtain ⟨y, hy_fix, hy_uniq⟩ := banach_existsUnique_fixedPoint hContract
  refine ⟨y, (isAntiPeriodicCKSolution_iff_isFixedPt hα0 hα1 hρ ha hab f hf y).mpr hy_fix,
    fun z hz ↦ hy_uniq z
      ((isAntiPeriodicCKSolution_iff_isFixedPt hα0 hα1 hρ ha hab f hf z).mp hz)⟩

end Papers.arxiv_1911_08884
