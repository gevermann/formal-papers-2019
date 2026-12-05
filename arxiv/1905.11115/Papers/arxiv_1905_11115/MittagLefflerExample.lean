module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Momenzadeh, S. Norouzpoor, "Study of New
   Class of q-fractional Derivative Operator and its Properties", arXiv:1905.11115v1 (submitted
   2019-05-27; source main.tex LastRevised 2020-01-29), https://arxiv.org/abs/1905.11115.
   Original paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_1905_11115.Defs
public import PaperLib.Analysis.QCalculus.QMittagLeffler

/-!
# Linear $(p, q)$-Caputo Cauchy Problem and the $(p, q)$-Mittag-Leffler Function

Complete, `sorry`-free formalization under standard Lean axioms of Section 4 of M. Momenzadeh and
S. Norouzpoor, *Study of New Class of q-fractional Derivative Operator and its Properties*
(`arXiv:1905.11115v1`, lines 604–689), together with rigorous counterexamples for typographical
discrepancies in the source text:

1. **Successive approximations (`linearPicardApprox`)**: 1-indexed Picard iteration
   $\varphi_0(x) = \varphi_1(x) = 1$, $\varphi_{n+1}(x) = 1 + J_{0^+, p, q}^\alpha \varphi_n(x)$
   ($n \ge 1$) for the linear $(p, q)$-Caputo initial-value problem
   $({}^c D_{0^+, p, q}^\alpha u)(t) = u(t)$, $u(0) = 1$.
2. **Closed-form inductive evaluation**: power integration formula `pqFracInt_zero_rpow_mul_alpha`,
   general finite-sum representation `linearPicardApprox_eq_sum_rpow` (for $x \ge 0$) and
   `linearPicardApprox_eq_sum` (for $x > 0$), and explicit specializations for $m = 1, 2, 3$.
3. **Convergence and solution property (`pqMittagLeffler`)**: definition of
   $E_\alpha^{(p, q)}(x) = E_\alpha^{(q^p)}(([p]_q)^{-\alpha} x^{p\alpha})$, uniform convergence
   `tendstoUniformlyOn_linearPicardApprox` on $[0, R]$ within the disk of convergence
   $([p]_q)^{-\alpha} R^{p\alpha} < (1 - q^p)^{-\alpha}$, initial value `pqMittagLeffler_zero`,
   integral fixed-point equation `pqFracInt_zero_pqMittagLeffler`, and Caputo differential
   equation `caputoPQDeriv_zero_pqMittagLeffler`.
4. **Formalization note counterexamples**: `erratum_prop1_counterexample` (showing the kernel in
   Proposition 2, Eq. (13) omits the factor $q$ in $(wq)^p$ and differs from the true Caputo
   derivative by a factor of $1/2$ at $p = 1$, $q = 1/2$, $\alpha = 1/2$, $a = 0$, $x = 1$,
   $f = \mathrm{id}$),
   `erratum_cor1_counterexample` (showing Corollary 3, Eq. (14) includes an extraneous prefactor
   and $q$-differentiation), and `erratum_example_sum_index_counterexample` (showing the upper
   summation index $m$ in Eq. (30) is off by $1$ from $m - 1$).

## Main declarations

* `Papers.arxiv_1905_11115.linearPicardApprox`,
  `Papers.arxiv_1905_11115.linearPicardApprox_zero`,
  `Papers.arxiv_1905_11115.linearPicardApprox_one`,
  `Papers.arxiv_1905_11115.linearPicardApprox_succ_of_pos`.
* `Papers.arxiv_1905_11115.pqFracInt_zero_rpow_mul_alpha`,
  `Papers.arxiv_1905_11115.linearPicardApprox_eq_sum_rpow`,
  `Papers.arxiv_1905_11115.linearPicardApprox_eq_sum`,
  `Papers.arxiv_1905_11115.linearPicardApprox_two_rpow`,
  `Papers.arxiv_1905_11115.linearPicardApprox_two`,
  `Papers.arxiv_1905_11115.linearPicardApprox_three_rpow`,
  `Papers.arxiv_1905_11115.linearPicardApprox_three`.
* `Papers.arxiv_1905_11115.pqMittagLeffler`,
  `Papers.arxiv_1905_11115.pqMittagLeffler_def`,
  `Papers.arxiv_1905_11115.pqMittagLeffler_zero`,
  `Papers.arxiv_1905_11115.tendstoUniformlyOn_linearPicardApprox`,
  `Papers.arxiv_1905_11115.pqFracInt_zero_pqMittagLeffler`,
  `Papers.arxiv_1905_11115.caputoPQDeriv_zero_pqMittagLeffler`.
* `Papers.arxiv_1905_11115.erratum_prop1_counterexample`,
  `Papers.arxiv_1905_11115.erratum_example_sum_index_counterexample`,
  `Papers.arxiv_1905_11115.erratum_cor1_counterexample`.

## Source correspondence

* `main.tex` (`arXiv:1905.11115v1`, Section 4, lines 604–689):
  - Eqs. (27)–(29) (lines 610–635): `linearPicardApprox`.
  - Unnumbered displays for $\varphi_1, \varphi_2, \varphi_3$ (lines 641–667):
    `pqFracInt_zero_rpow_mul_alpha`, `linearPicardApprox_one`, `linearPicardApprox_two`,
    `linearPicardApprox_three`.
  - Eq. (30) and Mittag-Leffler limit (lines 670–688): `linearPicardApprox_eq_sum`,
    `pqMittagLeffler`, `tendstoUniformlyOn_linearPicardApprox`, `pqMittagLeffler_zero`,
    `pqFracInt_zero_pqMittagLeffler`, `caputoPQDeriv_zero_pqMittagLeffler`.

## Formalization notes

* In Section 1, Proposition 2, Eq. (13) (lines 279–287), the integrand writes
  $(x^p - w^p)_{q^p}^{(-\alpha)}$ instead of $(x^p - (wq)^p)_{q^p}^{(-\alpha)}$;
  `erratum_prop1_counterexample` proves the two expressions disagree at $p = 1$, $q = 1/2$,
  $\alpha = 1/2$, $a = 0$, $x = 1$, $f = \mathrm{id}$.
* In Section 1, Corollary 3, Eqs. (14)–(15) (lines 317–330), an extraneous prefactor
  $\frac{1}{[p(1-\alpha)]_q}(x^{1-p} D_q)$ appears on the right-hand side;
  `erratum_cor1_counterexample` refutes Eq. (14) at $p = 1$, $q = 1/2$, $\alpha = 1/2$, $a = 0$,
  $x = 4$, $f = \mathrm{id}$.
* In Section 4, Eq. (30) (lines 673–681), the summation upper limit is written as $n = m$ instead
  of $n = m - 1$; `erratum_example_sum_index_counterexample` proves the $n = m$ sum differs from
  $\varphi_1(1) = 1$ at $m = 1$, $p = 1$, $q = 1/2$, $\alpha = 1/2$, $x = 1$.
-/

public section

namespace Papers.arxiv_1905_11115

open Filter Finset QCalculus
open scoped Topology

/-! ### Successive approximations for the linear $(p, q)$-Caputo Cauchy problem -/

section PicardApproximations

/-- 1-indexed Picard successive approximations $\varphi_n(x)$ for the linear $(p, q)$-Caputo
Cauchy problem $({}^c D_{0^+, p, q}^\alpha u)(t) = u(t)$, $u(0) = 1$:
$\varphi_0(x) = \varphi_1(x) = 1$ and $\varphi_{n+1}(x) = 1 + J_{0^+, p, q}^\alpha \varphi_n(x)$
for $n \ge 1$. -/
@[expose] noncomputable def linearPicardApprox (p q α : ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, _ => 1
  | n + 2, x => 1 + pqFracInt 0 p q α (linearPicardApprox p q α (n + 1)) x

/-- Zeroth index evaluation $\varphi_0(x) = 1$. -/
@[simp, grind =]
theorem linearPicardApprox_zero (p q α x : ℝ) :
    linearPicardApprox p q α 0 x = 1 := rfl

/-- First Picard iterate $\varphi_1(x) = 1$ (Eq. (29), $n = 1$). -/
@[simp, grind =]
theorem linearPicardApprox_one (p q α x : ℝ) :
    linearPicardApprox p q α 1 x = 1 := rfl

/-- Recurrence step $\varphi_{n+1}(x) = 1 + J_{0^+, p, q}^\alpha \varphi_n(x)$ for $n \ge 1$
(Eq. (29), $n \ge 2$). -/
theorem linearPicardApprox_succ_of_pos (p q α : ℝ) {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    linearPicardApprox p q α (n + 1) x =
      1 + pqFracInt 0 p q α (linearPicardApprox p q α n) x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rfl

/-- Evaluation at $x = 0$ for $\alpha \ne 0$: $\varphi_m(0) = 1$ for all $m \in \mathbb{N}$. -/
theorem linearPicardApprox_at_zero (p q : ℝ) {α : ℝ} (hα : α ≠ 0) (m : ℕ) :
    linearPicardApprox p q α m 0 = 1 := by
  rcases m with _ | _ | k
  · rfl
  · rfl
  · change 1 + pqFracInt 0 p q α (linearPicardApprox p q α (k + 1)) 0 = 1
    rw [pqFracInt_zero_at_zero p q hα, add_zero]

end PicardApproximations

/-! ### Closed-form inductive evaluation of the Picard iterates -/

section ClosedForm

private lemma rpow_inv_mul_rpow {p r s : ℝ} (hp : 0 < p) (hs : 0 ≤ s) :
    (s ^ (1 / p)) ^ (p * r) = s ^ r := by
  rw [← Real.rpow_mul hs, ← mul_assoc, one_div_mul_cancel hp.ne', one_mul]

/-- Left-sided $(p, q)$-fractional integral of the power function $w \mapsto w^{p n \alpha}$:
$J_{0^+, p, q}^\alpha (w \mapsto w^{p n \alpha})(x) =
\frac{([p]_q)^{-\alpha} \Gamma_{q^p}(n\alpha + 1)}{\Gamma_{q^p}((n + 1)\alpha + 1)}
x^{p(n + 1)\alpha}$
for $0 < q < 1$, $0 < p$, $0 < \alpha$, $n \in \mathbb{N}$, and $0 \le x$. -/
theorem pqFracInt_zero_rpow_mul_alpha {p q α : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hp : 0 < p) (hα : 0 < α) (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    pqFracInt 0 p q α (fun w ↦ w ^ (p * ((n : ℝ) * α))) x =
      ((qNumberReal q p) ^ (-α) * qGammaReal (q ^ p) ((n : ℝ) * α + 1) /
        qGammaReal (q ^ p) (((n + 1 : ℕ) : ℝ) * α + 1)) *
        x ^ (p * (((n + 1 : ℕ) : ℝ) * α)) := by
  rcases hx.eq_or_lt with rfl | hxpos
  · have hexp_ne : p * (((n + 1 : ℕ) : ℝ) * α) ≠ 0 := by positivity
    rw [pqFracInt_zero_at_zero p q hα.ne', Real.zero_rpow hexp_ne, mul_zero]
  · have hqp0 : 0 < q ^ p := Real.rpow_pos_of_pos hq0 p
    have hqp1 : q ^ p < 1 := Real.rpow_lt_one hq0.le hq1 hp
    have hxp0 : 0 < x ^ p := Real.rpow_pos_of_pos hxpos p
    have hnα : 0 ≤ (n : ℝ) * α := mul_nonneg (Nat.cast_nonneg n) hα.le
    rw [pqFracInt_zero_eq_qFracInt hq0 hq1 hp hα (fun w ↦ w ^ (p * ((n : ℝ) * α))) hxpos,
      qFracInt_congr hqp0.le hqp1.le α hxp0.le
        (fun s hs ↦ rpow_inv_mul_rpow hp hs.1),
      qFracInt_rpow hqp0 hqp1 hα hnα hxp0.le, ← Real.rpow_mul hxpos.le]
    have harg : (n : ℝ) * α + α = ((n + 1 : ℕ) : ℝ) * α := by push_cast; ring
    rw [harg]
    ring

private lemma qFracInt_finset_sum {q ν : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hν : 0 < ν)
    {ι : Type*} (s : Finset ι) (g : ι → ℝ → ℝ) (t : ℝ)
    (hg : ∀ i ∈ s, ∃ M, ∀ j : ℕ, |g i (t * q ^ j)| ≤ M) :
    qFracInt q ν (fun u ↦ ∑ i ∈ s, g i u) t = ∑ i ∈ s, qFracInt q ν (g i) t := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    simpa only [zero_mul] using qFracInt_const_mul q ν 0 (fun _ ↦ 0) t
  | @insert a s ha ih =>
    have ha_b : ∃ M, ∀ j : ℕ, |g a (t * q ^ j)| ≤ M := hg a (Finset.mem_insert_self a s)
    have hs_b : ∀ i ∈ s, ∃ M, ∀ j : ℕ, |g i (t * q ^ j)| ≤ M :=
      fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    have hsum_b : ∃ M, ∀ j : ℕ, |∑ i ∈ s, g i (t * q ^ j)| ≤ M := by
      choose M hM using hs_b
      refine ⟨∑ i ∈ s.attach, M i.1 i.2, fun j ↦ ?_⟩
      calc
        |∑ i ∈ s, g i (t * q ^ j)| ≤ ∑ i ∈ s, |g i (t * q ^ j)| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i ∈ s.attach, |g i.1 (t * q ^ j)| := (Finset.sum_attach s _).symm
        _ ≤ ∑ i ∈ s.attach, M i.1 i.2 := Finset.sum_le_sum fun i _ ↦ hM i.1 i.2 j
    have hfun : (fun u ↦ ∑ i ∈ insert a s, g i u) =
        fun u ↦ g a u + ∑ i ∈ s, g i u := by
      ext u; exact Finset.sum_insert ha
    rw [hfun, qFracInt_add hq0 hq1 hν.le ha_b hsum_b, Finset.sum_insert ha, ih hs_b]

private lemma pqFracInt_zero_finset_sum {p q α : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hp : 0 < p) (hα : 0 < α) {ι : Type*} (s : Finset ι) (g : ι → ℝ → ℝ) {x : ℝ}
    (hx : 0 ≤ x) (hg : ∀ i ∈ s, ∃ M, ∀ j : ℕ, |g i (x * q ^ j)| ≤ M) :
    pqFracInt 0 p q α (fun w ↦ ∑ i ∈ s, g i w) x = ∑ i ∈ s, pqFracInt 0 p q α (g i) x := by
  rcases hx.eq_or_lt with rfl | hxpos
  · simp [pqFracInt_zero_at_zero p q hα.ne']
  · have hqp0 : 0 < q ^ p := Real.rpow_pos_of_pos hq0 p
    have hqp1 : q ^ p < 1 := Real.rpow_lt_one hq0.le hq1 hp
    have horbit : ∀ j : ℕ, ((x ^ p * (q ^ p) ^ j) ^ (1 / p)) = x * q ^ j := by
      intro j
      have hxq_nn : 0 ≤ x * q ^ j := mul_nonneg hxpos.le (pow_nonneg hq0.le j)
      have hxq_pow : (x * q ^ j) ^ p = x ^ p * (q ^ p) ^ j := by
        rw [Real.mul_rpow hxpos.le (pow_nonneg hq0.le j), ← Real.rpow_natCast q j,
          ← Real.rpow_mul hq0.le, mul_comm (j : ℝ) p, Real.rpow_mul hq0.le, Real.rpow_natCast]
      rw [← hxq_pow, ← Real.rpow_mul hxq_nn, mul_one_div_cancel hp.ne', Real.rpow_one]
    have hg' : ∀ i ∈ s, ∃ M, ∀ j : ℕ, |g i ((x ^ p * (q ^ p) ^ j) ^ (1 / p))| ≤ M := by
      intro i hi
      obtain ⟨M, hM⟩ := hg i hi
      exact ⟨M, fun j ↦ by rw [horbit j]; exact hM j⟩
    rw [pqFracInt_zero_eq_qFracInt hq0 hq1 hp hα (fun w ↦ ∑ i ∈ s, g i w) hxpos,
      qFracInt_finset_sum hqp0 hqp1 hα s (fun i u ↦ g i (u ^ (1 / p))) (x ^ p) hg',
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦
      (pqFracInt_zero_eq_qFracInt hq0 hq1 hp hα (g i) hxpos).symm

/-- Closed-form finite-sum formula for the $m$-th Picard iterate ($m \ge 1$) on $[0, \infty)$:
$\varphi_m(x) = \sum_{n=0}^{m-1} \frac{([p]_q)^{-n\alpha}}{\Gamma_{q^p}(n\alpha + 1)}
x^{p n \alpha}$. -/
theorem linearPicardApprox_eq_sum_rpow {p q α : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hp : 0 < p) (hα : 0 < α) {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : 0 ≤ x) :
    linearPicardApprox p q α m x =
      ∑ n ∈ Finset.range m,
        ((qNumberReal q p) ^ (-(n : ℝ) * α) / qGammaReal (q ^ p) ((n : ℝ) * α + 1)) *
          x ^ (p * ((n : ℝ) * α)) := by
  have hqp0 : 0 < q ^ p := Real.rpow_pos_of_pos hq0 p
  have hqp1 : q ^ p < 1 := Real.rpow_lt_one hq0.le hq1 hp
  have hpq0 : 0 < qNumberReal q p := qNumberReal_pos hq0 hq1 hp
  let c : ℕ → ℝ := fun n ↦
    (qNumberReal q p) ^ (-(n : ℝ) * α) / qGammaReal (q ^ p) ((n : ℝ) * α + 1)
  have hc0 : c 0 = 1 := by
    dsimp only [c]
    simp [qGammaReal_one hqp0 hqp1]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  clear hm
  induction k generalizing x with
  | zero =>
    rw [Finset.sum_range_one]
    change linearPicardApprox p q α 1 x = c 0 * x ^ (p * (((0 : ℕ) : ℝ) * α))
    rw [linearPicardApprox_one, hc0]
    simp
  | succ k ih =>
    have hstep : linearPicardApprox p q α (k + 1 + 1) x =
        1 + pqFracInt 0 p q α (linearPicardApprox p q α (k + 1)) x := rfl
    have hcongr : pqFracInt 0 p q α (linearPicardApprox p q α (k + 1)) x =
        pqFracInt 0 p q α
          (fun w ↦ ∑ n ∈ Finset.range (k + 1), c n * w ^ (p * ((n : ℝ) * α))) x := by
      rcases hx.eq_or_lt with rfl | hxpos
      · simp [pqFracInt_zero_at_zero p q hα.ne']
      · rw [pqFracInt_zero_eq_qFracInt hq0 hq1 hp hα _ hxpos,
          pqFracInt_zero_eq_qFracInt hq0 hq1 hp hα _ hxpos]
        congr 1
        refine qFracInt_congr hqp0.le hqp1.le α (Real.rpow_nonneg hxpos.le p) fun s hs ↦ ?_
        exact ih (Real.rpow_nonneg hs.1 (1 / p))
    have horbit : ∀ n ∈ Finset.range (k + 1),
        ∃ M, ∀ j : ℕ, |c n * (x * q ^ j) ^ (p * ((n : ℝ) * α))| ≤ M := by
      intro n _
      refine ⟨|c n| * x ^ (p * ((n : ℝ) * α)), fun j ↦ ?_⟩
      have hnn : 0 ≤ x * q ^ j := mul_nonneg hx (pow_nonneg hq0.le j)
      have hle : x * q ^ j ≤ x := mul_le_of_le_one_right hx (pow_le_one₀ hq0.le hq1.le)
      have hexp : 0 ≤ p * ((n : ℝ) * α) := by positivity
      rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hnn _)]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hnn hle hexp) (abs_nonneg _)
    rw [hstep, hcongr, pqFracInt_zero_finset_sum hq0 hq1 hp hα _ _ hx horbit]
    have hterm : ∀ n ∈ Finset.range (k + 1),
        pqFracInt 0 p q α (fun w ↦ c n * w ^ (p * ((n : ℝ) * α))) x =
          c (n + 1) * x ^ (p * (((n + 1 : ℕ) : ℝ) * α)) := by
      intro n _
      rw [pqFracInt_const_mul, pqFracInt_zero_rpow_mul_alpha hq0 hq1 hp hα n hx]
      have hG_ne : qGammaReal (q ^ p) ((n : ℝ) * α + 1) ≠ 0 :=
        qGammaReal_ne_zero hqp0 hqp1 (by positivity)
      have hpow : (qNumberReal q p) ^ (-(n : ℝ) * α) * (qNumberReal q p) ^ (-α) =
          (qNumberReal q p) ^ (-((n + 1 : ℕ) : ℝ) * α) := by
        rw [← Real.rpow_add hpq0]
        congr 1
        push_cast
        ring
      dsimp only [c]
      calc
        ((qNumberReal q p) ^ (-(n : ℝ) * α) / qGammaReal (q ^ p) ((n : ℝ) * α + 1)) *
            (((qNumberReal q p) ^ (-α) * qGammaReal (q ^ p) ((n : ℝ) * α + 1) /
              qGammaReal (q ^ p) (((n + 1 : ℕ) : ℝ) * α + 1)) *
              x ^ (p * (((n + 1 : ℕ) : ℝ) * α)))
            = (((qNumberReal q p) ^ (-(n : ℝ) * α) * (qNumberReal q p) ^ (-α)) *
                (qGammaReal (q ^ p) ((n : ℝ) * α + 1) / qGammaReal (q ^ p) ((n : ℝ) * α + 1)) /
                qGammaReal (q ^ p) (((n + 1 : ℕ) : ℝ) * α + 1)) *
                x ^ (p * (((n + 1 : ℕ) : ℝ) * α)) := by ring
        _ = ((qNumberReal q p) ^ (-((n + 1 : ℕ) : ℝ) * α) /
              qGammaReal (q ^ p) (((n + 1 : ℕ) : ℝ) * α + 1)) *
              x ^ (p * (((n + 1 : ℕ) : ℝ) * α)) := by
            rw [hpow, div_self hG_ne, mul_one]
    rw [Finset.sum_congr (s₁ := Finset.range (k + 1)) (s₂ := Finset.range (k + 1)) rfl hterm]
    change 1 + ∑ n ∈ Finset.range (k + 1), c (n + 1) * x ^ (p * (((n + 1 : ℕ) : ℝ) * α)) =
      ∑ n ∈ Finset.range (k + 1 + 1), c n * x ^ (p * ((n : ℝ) * α))
    conv_rhs => rw [Finset.sum_range_succ']
    have hzero_term : c 0 * x ^ (p * (((0 : ℕ) : ℝ) * α)) = 1 := by
      rw [hc0]; simp
    rw [hzero_term, add_comm]

/-- Closed-form finite-sum formula in terms of `pqSubPow` (Eq. (30) with corrected upper limit
$m - 1$) for $0 < q < 1$, $0 < p$, $0 < \alpha$, $m \ge 1$, and $0 < x$:
$\varphi_m(x) = \sum_{n=0}^{m-1} \frac{([p]_q)^{-n\alpha}}{\Gamma_{q^p}(n\alpha + 1)}
(x^p - 0^p)_{q^p}^{(n\alpha)}$. -/
theorem linearPicardApprox_eq_sum {p q α : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hp : 0 < p) (hα : 0 < α) {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : 0 < x) :
    linearPicardApprox p q α m x =
      ∑ n ∈ Finset.range m,
        ((qNumberReal q p) ^ (-(n : ℝ) * α) / qGammaReal (q ^ p) ((n : ℝ) * α + 1)) *
          pqSubPow p q x 0 ((n : ℝ) * α) := by
  rw [linearPicardApprox_eq_sum_rpow hq0 hq1 hp hα hm hx.le]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [pqSubPow_zero_right hp q hx ((n : ℝ) * α)]

/-- Power-form evaluation of the second Picard iterate $\varphi_2(x)$ for $0 \le x$. -/
theorem linearPicardApprox_two_rpow {p q α : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hp : 0 < p) (hα : 0 < α) {x : ℝ} (hx : 0 ≤ x) :
    linearPicardApprox p q α 2 x =
      1 + ((qNumberReal q p) ^ (-α) / qGammaReal (q ^ p) (α + 1)) * x ^ (p * α) := by
  have hqp0 : 0 < q ^ p := Real.rpow_pos_of_pos hq0 p
  have hqp1 : q ^ p < 1 := Real.rpow_lt_one hq0.le hq1 hp
  rw [linearPicardApprox_eq_sum_rpow hq0 hq1 hp hα (by decide) hx,
    Finset.sum_range_succ, Finset.sum_range_one]
  simp [qGammaReal_one hqp0 hqp1]

/-- Evaluation of the second Picard iterate $\varphi_2(x)$ in `pqSubPow` form (line 648)
for $0 < x$. -/
theorem linearPicardApprox_two {p q α : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hp : 0 < p) (hα : 0 < α) {x : ℝ} (hx : 0 < x) :
    linearPicardApprox p q α 2 x =
      1 + ((qNumberReal q p) ^ (-α) / qGammaReal (q ^ p) (α + 1)) * pqSubPow p q x 0 α := by
  rw [linearPicardApprox_two_rpow hq0 hq1 hp hα hx.le, pqSubPow_zero_right hp q hx α]

/-- Power-form evaluation of the third Picard iterate $\varphi_3(x)$ for $0 \le x$. -/
theorem linearPicardApprox_three_rpow {p q α : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hp : 0 < p) (hα : 0 < α) {x : ℝ} (hx : 0 ≤ x) :
    linearPicardApprox p q α 3 x =
      1 + ((qNumberReal q p) ^ (-α) / qGammaReal (q ^ p) (α + 1)) * x ^ (p * α) +
        ((qNumberReal q p) ^ (-2 * α) / qGammaReal (q ^ p) (2 * α + 1)) * x ^ (p * (2 * α)) := by
  have hqp0 : 0 < q ^ p := Real.rpow_pos_of_pos hq0 p
  have hqp1 : q ^ p < 1 := Real.rpow_lt_one hq0.le hq1 hp
  rw [linearPicardApprox_eq_sum_rpow hq0 hq1 hp hα (by decide) hx,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp [qGammaReal_one hqp0 hqp1]

/-- Evaluation of the third Picard iterate $\varphi_3(x)$ in `pqSubPow` form (line 664)
for $0 < x$. -/
theorem linearPicardApprox_three {p q α : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hp : 0 < p) (hα : 0 < α) {x : ℝ} (hx : 0 < x) :
    linearPicardApprox p q α 3 x =
      1 + ((qNumberReal q p) ^ (-α) / qGammaReal (q ^ p) (α + 1)) * pqSubPow p q x 0 α +
        ((qNumberReal q p) ^ (-2 * α) / qGammaReal (q ^ p) (2 * α + 1)) *
          pqSubPow p q x 0 (2 * α) := by
  rw [linearPicardApprox_three_rpow hq0 hq1 hp hα hx.le,
    pqSubPow_zero_right hp q hx α, pqSubPow_zero_right hp q hx (2 * α)]

end ClosedForm

/-! ### Convergence to the $(p, q)$-Mittag-Leffler function and solution property -/

section MittagLefflerLimit

/-- The one-parameter $(p, q)$-Mittag-Leffler function
$E_{\alpha}^{(p, q)}(x) = E_{\alpha}^{(q^p)}(([p]_q)^{-\alpha} x^{p\alpha}) =
\sum_{n=0}^\infty \frac{([p]_q)^{-n\alpha} x^{pn\alpha}}{\Gamma_{q^p}(n\alpha + 1)}$. -/
@[expose] noncomputable def pqMittagLeffler (p q α x : ℝ) : ℝ :=
  qMittagLefflerOne (q ^ p) α ((qNumberReal q p) ^ (-α) * x ^ (p * α))

/-- Defining formula for `pqMittagLeffler`. -/
theorem pqMittagLeffler_def (p q α x : ℝ) :
    pqMittagLeffler p q α x =
      qMittagLefflerOne (q ^ p) α ((qNumberReal q p) ^ (-α) * x ^ (p * α)) := rfl

/-- Initial condition $E_{\alpha}^{(p, q)}(0) = 1$ for $0 < q < 1$, $0 < p$, and $0 < \alpha$. -/
@[simp, grind =]
theorem pqMittagLeffler_zero {p q α : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hp : 0 < p) (hα : 0 < α) :
    pqMittagLeffler p q α 0 = 1 := by
  have hqp0 : 0 < q ^ p := Real.rpow_pos_of_pos hq0 p
  have hqp1 : q ^ p < 1 := Real.rpow_lt_one hq0.le hq1 hp
  rw [pqMittagLeffler_def, Real.zero_rpow (mul_ne_zero hp.ne' hα.ne'), mul_zero,
    qMittagLefflerOne_zero hqp0 hqp1 α]

private lemma linearPicardApprox_ofReal_eq_sum {p q α : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hp : 0 < p) (hα : 0 < α) {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : 0 ≤ x) :
    ((linearPicardApprox p q α m x : ℝ) : ℂ) =
      ∑ n ∈ Finset.range m,
        qMittagLefflerTerm (q ^ p) α 1 (((qNumberReal q p) ^ (-α) * x ^ (p * α) : ℝ) : ℂ) n := by
  have hqp0 : 0 < q ^ p := Real.rpow_pos_of_pos hq0 p
  have hqp1 : q ^ p < 1 := Real.rpow_lt_one hq0.le hq1 hp
  have hpq0 : 0 < qNumberReal q p := qNumberReal_pos hq0 hq1 hp
  rw [linearPicardApprox_eq_sum_rpow hq0 hq1 hp hα hm hx, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hpow : (((qNumberReal q p) ^ (-α) * x ^ (p * α)) ^ n : ℝ) =
      (qNumberReal q p) ^ (-(n : ℝ) * α) * x ^ (p * ((n : ℝ) * α)) := by
    rw [mul_pow, ← Real.rpow_natCast ((qNumberReal q p) ^ (-α)) n, ← Real.rpow_mul hpq0.le,
      ← Real.rpow_natCast (x ^ (p * α)) n, ← Real.rpow_mul hx]
    congr 1
    · congr 1; ring
    · congr 1; ring
  have hG : ((qGammaReal (q ^ p) ((n : ℝ) * α + 1) : ℝ) : ℂ) =
      qGamma (q ^ p) ((α * (n : ℝ) + 1 : ℝ) : ℂ) := by
    rw [qGamma_ofReal hqp0 hqp1]
    congr 2
    ring
  rw [qMittagLefflerTerm_def, ← Complex.ofReal_pow, hpow, ← hG]
  push_cast
  ring

/-- Uniform convergence of the Picard iterates $\varphi_m$ to $E_{\alpha}^{(p, q)}$ on every
closed interval $[0, R]$ within the disk of convergence
$([p]_q)^{-\alpha} R^{p\alpha} < (1 - q^p)^{-\alpha}$. -/
theorem tendstoUniformlyOn_linearPicardApprox {p q α R : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hp : 0 < p) (hα : 0 < α) (hR : 0 ≤ R)
    (hR_rad : (qNumberReal q p) ^ (-α) * R ^ (p * α) < (1 - q ^ p) ^ (-α)) :
    TendstoUniformlyOn (linearPicardApprox p q α) (pqMittagLeffler p q α) atTop
      (Set.Icc 0 R) := by
  rcases hR.eq_or_lt with rfl | hRpos
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    refine Eventually.of_forall fun m x hx ↦ ?_
    rw [Set.Icc_self, Set.mem_singleton_iff] at hx
    subst hx
    rw [linearPicardApprox_at_zero p q hα.ne' m, pqMittagLeffler_zero hq0 hq1 hp hα, dist_self]
    exact hε
  · have hqp0 : 0 < q ^ p := Real.rpow_pos_of_pos hq0 p
    have hqp1 : q ^ p < 1 := Real.rpow_lt_one hq0.le hq1 hp
    have hpq0 : 0 < qNumberReal q p := qNumberReal_pos hq0 hq1 hp
    let r : ℝ := (qNumberReal q p) ^ (-α) * R ^ (p * α)
    have hr_pos : 0 < r :=
      mul_pos (Real.rpow_pos_of_pos hpq0 _) (Real.rpow_pos_of_pos hRpos _)
    let φ : ℝ → ℂ := fun x ↦ (((qNumberReal q p) ^ (-α) * x ^ (p * α) : ℝ) : ℂ)
    have hmap : Set.MapsTo φ (Set.Icc 0 R) (Metric.closedBall (0 : ℂ) r) := by
      intro x hx
      have hx_pow : x ^ (p * α) ≤ R ^ (p * α) :=
        Real.rpow_le_rpow hx.1 hx.2 (mul_nonneg hp.le hα.le)
      have hnn : 0 ≤ (qNumberReal q p) ^ (-α) * x ^ (p * α) :=
        mul_nonneg (Real.rpow_nonneg hpq0.le _) (Real.rpow_nonneg hx.1 _)
      rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hnn]
      exact mul_le_mul_of_nonneg_left hx_pow (Real.rpow_nonneg hpq0.le _)
    have hunif_c :=
      ((tendstoUniformlyOn_qMittagLeffler_closedBall hqp0 hqp1 hα one_pos hR_rad).comp φ).mono hmap
    rw [Metric.tendstoUniformlyOn_iff] at hunif_c ⊢
    intro ε hε
    filter_upwards [hunif_c ε hε, eventually_ge_atTop 1] with N hN hN1 x hx
    have hdist : dist (pqMittagLeffler p q α x) (linearPicardApprox p q α N x) =
        dist (qMittagLeffler (q ^ p) α 1 (φ x))
          (∑ k ∈ Finset.range N, qMittagLefflerTerm (q ^ p) α 1 (φ x) k) := by
      have hml : ((pqMittagLeffler p q α x : ℝ) : ℂ) = qMittagLeffler (q ^ p) α 1 (φ x) := by
        rw [pqMittagLeffler_def, qMittagLefflerOne_def, qMittagLeffler_ofReal hqp0 hqp1]
      rw [Real.dist_eq, Complex.dist_eq, ← Real.norm_eq_abs,
        ← Complex.norm_real (pqMittagLeffler p q α x - linearPicardApprox p q α N x),
        Complex.ofReal_sub, hml, linearPicardApprox_ofReal_eq_sum hq0 hq1 hp hα hN1 hx.1]
    rw [hdist]
    exact hN x hx

/-- Volterra integral fixed-point equation satisfied by $E_{\alpha}^{(p, q)}$:
$1 + J_{0^+, p, q}^\alpha E_{\alpha}^{(p, q)}(x) = E_{\alpha}^{(p, q)}(x)$ for $0 < q < 1$,
$0 < p$, $0 < \alpha$, and $0 \le x$ with $([p]_q)^{-\alpha} x^{p\alpha} < (1 - q^p)^{-\alpha}$. -/
theorem pqFracInt_zero_pqMittagLeffler {p q α x : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hp : 0 < p) (hα : 0 < α) (hx0 : 0 ≤ x)
    (hx : (qNumberReal q p) ^ (-α) * x ^ (p * α) < (1 - q ^ p) ^ (-α)) :
    1 + pqFracInt 0 p q α (pqMittagLeffler p q α) x = pqMittagLeffler p q α x := by
  rcases hx0.eq_or_lt with rfl | hxpos
  · rw [pqFracInt_zero_at_zero p q hα.ne', pqMittagLeffler_zero hq0 hq1 hp hα, add_zero]
  · have hqp0 : 0 < q ^ p := Real.rpow_pos_of_pos hq0 p
    have hqp1 : q ^ p < 1 := Real.rpow_lt_one hq0.le hq1 hp
    have hxp0 : 0 < x ^ p := Real.rpow_pos_of_pos hxpos p
    have hpq0 : 0 < qNumberReal q p := qNumberReal_pos hq0 hq1 hp
    have hunif := tendstoUniformlyOn_linearPicardApprox hq0 hq1 hp hα hxpos.le hx
    have hlim_lhs : Tendsto (fun m : ℕ ↦ linearPicardApprox p q α (m + 1) x) atTop
        (𝓝 (pqMittagLeffler p q α x)) :=
      (hunif.tendsto_at ⟨hxpos.le, le_rfl⟩).comp (tendsto_add_atTop_nat 1)
    have hlim_int : Tendsto (fun m : ℕ ↦ pqFracInt 0 p q α (linearPicardApprox p q α m) x) atTop
        (𝓝 (pqFracInt 0 p q α (pqMittagLeffler p q α) x)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      let C : ℝ :=
        (qNumberReal q p) ^ (-α) * ((1 / qGammaReal (q ^ p) (α + 1)) * (x ^ p) ^ α)
      have hC_pos : 0 < C := by
        have hG_pos : 0 < qGammaReal (q ^ p) (α + 1) :=
          qGammaReal_pos hqp0 hqp1 (by positivity)
        positivity
      let δ : ℝ := ε / (2 * C)
      have hδ_pos : 0 < δ := by positivity
      rw [Metric.tendstoUniformlyOn_iff] at hunif
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hunif δ hδ_pos)
      refine ⟨max N 1, fun m hm ↦ ?_⟩
      have hmN : N ≤ m := (le_max_left _ _).trans hm
      have hm1 : 1 ≤ m := (le_max_right _ _).trans hm
      have hdiff_eq :
          pqFracInt 0 p q α (linearPicardApprox p q α m) x -
            pqFracInt 0 p q α (pqMittagLeffler p q α) x =
          (qNumberReal q p) ^ (-α) *
            qFracInt (q ^ p) α
              (fun s ↦ linearPicardApprox p q α m (s ^ (1 / p)) -
                pqMittagLeffler p q α (s ^ (1 / p))) (x ^ p) := by
        have horbit_m : ∃ M, ∀ j : ℕ,
            |linearPicardApprox p q α m ((x ^ p * (q ^ p) ^ j) ^ (1 / p))| ≤ M := by
          let c : ℕ → ℝ := fun n ↦
            (qNumberReal q p) ^ (-(n : ℝ) * α) / qGammaReal (q ^ p) ((n : ℝ) * α + 1)
          refine ⟨∑ n ∈ Finset.range m, |c n| * x ^ (p * ((n : ℝ) * α)), fun j ↦ ?_⟩
          have hw_nn : 0 ≤ (x ^ p * (q ^ p) ^ j) ^ (1 / p) := Real.rpow_nonneg (by positivity) _
          have hw_le : (x ^ p * (q ^ p) ^ j) ^ (1 / p) ≤ x := by
            have h1 : x ^ p * (q ^ p) ^ j ≤ x ^ p :=
              mul_le_of_le_one_right hxp0.le (pow_le_one₀ hqp0.le hqp1.le)
            calc
              (x ^ p * (q ^ p) ^ j) ^ (1 / p) ≤ (x ^ p) ^ (1 / p) :=
                Real.rpow_le_rpow (by positivity) h1 (by positivity)
              _ = x := by
                rw [← Real.rpow_mul hxpos.le, mul_one_div_cancel hp.ne', Real.rpow_one]
          rw [linearPicardApprox_eq_sum_rpow hq0 hq1 hp hα hm1 hw_nn]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)
          rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hw_nn _)]
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow hw_nn hw_le (by positivity)) (abs_nonneg _)
        have horbit_ml : ∃ M, ∀ j : ℕ,
            |pqMittagLeffler p q α ((x ^ p * (q ^ p) ^ j) ^ (1 / p))| ≤ M := by
          obtain ⟨M₁, hM₁⟩ := horbit_m
          refine ⟨M₁ + δ, fun j ↦ ?_⟩
          have hw_nn : 0 ≤ (x ^ p * (q ^ p) ^ j) ^ (1 / p) := Real.rpow_nonneg (by positivity) _
          have hw_le : (x ^ p * (q ^ p) ^ j) ^ (1 / p) ≤ x := by
            have h1 : x ^ p * (q ^ p) ^ j ≤ x ^ p :=
              mul_le_of_le_one_right hxp0.le (pow_le_one₀ hqp0.le hqp1.le)
            calc
              (x ^ p * (q ^ p) ^ j) ^ (1 / p) ≤ (x ^ p) ^ (1 / p) :=
                Real.rpow_le_rpow (by positivity) h1 (by positivity)
              _ = x := by
                rw [← Real.rpow_mul hxpos.le, mul_one_div_cancel hp.ne', Real.rpow_one]
          have hclose := hN m hmN _ ⟨hw_nn, hw_le⟩
          rw [Real.dist_eq] at hclose
          have htri : |pqMittagLeffler p q α ((x ^ p * (q ^ p) ^ j) ^ (1 / p))| ≤
              |pqMittagLeffler p q α ((x ^ p * (q ^ p) ^ j) ^ (1 / p)) -
                linearPicardApprox p q α m ((x ^ p * (q ^ p) ^ j) ^ (1 / p))| +
              |linearPicardApprox p q α m ((x ^ p * (q ^ p) ^ j) ^ (1 / p))| := by
            calc
              |pqMittagLeffler p q α ((x ^ p * (q ^ p) ^ j) ^ (1 / p))|
                  = |(pqMittagLeffler p q α ((x ^ p * (q ^ p) ^ j) ^ (1 / p)) -
                      linearPicardApprox p q α m ((x ^ p * (q ^ p) ^ j) ^ (1 / p))) +
                    linearPicardApprox p q α m ((x ^ p * (q ^ p) ^ j) ^ (1 / p))| := by
                      ring_nf
              _ ≤ |pqMittagLeffler p q α ((x ^ p * (q ^ p) ^ j) ^ (1 / p)) -
                    linearPicardApprox p q α m ((x ^ p * (q ^ p) ^ j) ^ (1 / p))| +
                  |linearPicardApprox p q α m ((x ^ p * (q ^ p) ^ j) ^ (1 / p))| :=
                    abs_add_le _ _
          linarith [hM₁ j]
        rw [pqFracInt_zero_eq_qFracInt hq0 hq1 hp hα (linearPicardApprox p q α m) hxpos,
          pqFracInt_zero_eq_qFracInt hq0 hq1 hp hα (pqMittagLeffler p q α) hxpos,
          ← mul_sub, ← qFracInt_sub hqp0 hqp1 hα.le horbit_m horbit_ml]
      have hbound :
          |pqFracInt 0 p q α (linearPicardApprox p q α m) x -
            pqFracInt 0 p q α (pqMittagLeffler p q α) x| ≤ C * δ := by
        rw [hdiff_eq, abs_mul, abs_of_nonneg (Real.rpow_nonneg hpq0.le _)]
        have hqint := abs_qFracInt_le hqp0 hqp1 hα hxp0.le hδ_pos.le
          (f := fun s ↦ linearPicardApprox p q α m (s ^ (1 / p)) -
            pqMittagLeffler p q α (s ^ (1 / p)))
          (t := x ^ p) (M := δ) fun j ↦ by
            have hw_nn : 0 ≤ (x ^ p * (q ^ p) ^ j) ^ (1 / p) :=
              Real.rpow_nonneg (by positivity) _
            have hw_le : (x ^ p * (q ^ p) ^ j) ^ (1 / p) ≤ x := by
              have h1 : x ^ p * (q ^ p) ^ j ≤ x ^ p :=
                mul_le_of_le_one_right hxp0.le (pow_le_one₀ hqp0.le hqp1.le)
              calc
                (x ^ p * (q ^ p) ^ j) ^ (1 / p) ≤ (x ^ p) ^ (1 / p) :=
                  Real.rpow_le_rpow (by positivity) h1 (by positivity)
                _ = x := by
                  rw [← Real.rpow_mul hxpos.le, mul_one_div_cancel hp.ne', Real.rpow_one]
            have hclose := hN m hmN _ ⟨hw_nn, hw_le⟩
            rw [Real.dist_eq, abs_sub_comm] at hclose
            exact hclose.le
        calc
          (qNumberReal q p) ^ (-α) *
              |qFracInt (q ^ p) α
                (fun s ↦ linearPicardApprox p q α m (s ^ (1 / p)) -
                  pqMittagLeffler p q α (s ^ (1 / p))) (x ^ p)|
              ≤ (qNumberReal q p) ^ (-α) * ((1 / qGammaReal (q ^ p) (α + 1)) * (x ^ p) ^ α * δ) :=
                mul_le_mul_of_nonneg_left hqint (Real.rpow_nonneg hpq0.le _)
          _ = C * δ := by dsimp only [C]; ring
      rw [Real.dist_eq]
      have hCδ : C * δ = ε / 2 := by
        dsimp only [δ]
        field_simp [hC_pos.ne']
      linarith
    have hlim_rhs : Tendsto (fun m : ℕ ↦ 1 + pqFracInt 0 p q α (linearPicardApprox p q α m) x) atTop
        (𝓝 (1 + pqFracInt 0 p q α (pqMittagLeffler p q α) x)) :=
      tendsto_const_nhds.add hlim_int
    have hev : (fun m : ℕ ↦ linearPicardApprox p q α (m + 1) x) =ᶠ[atTop]
        fun m : ℕ ↦ 1 + pqFracInt 0 p q α (linearPicardApprox p q α m) x := by
      filter_upwards [eventually_ge_atTop 1] with m hm1
      exact linearPicardApprox_succ_of_pos p q α hm1 x
    exact tendsto_nhds_unique (hlim_rhs.congr' hev.symm) hlim_lhs

/-- Differential equation property: $E_{\alpha}^{(p, q)}$ solves the linear $(p, q)$-Caputo
Cauchy problem $({}^c D_{0^+, p, q}^\alpha E_{\alpha}^{(p, q)})(x) = E_{\alpha}^{(p, q)}(x)$
for $0 < q < 1$, $0 < p$, $0 < \alpha < 1$, and $0 < x$ with
$([p]_q)^{-\alpha} x^{p\alpha} < (1 - q^p)^{-\alpha}$. -/
theorem caputoPQDeriv_zero_pqMittagLeffler {p q α x : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hp : 0 < p) (hα0 : 0 < α) (hα1 : α < 1) (hx0 : 0 < x)
    (hx : (qNumberReal q p) ^ (-α) * x ^ (p * α) < (1 - q ^ p) ^ (-α)) :
    caputoPQDeriv 0 p q α (pqMittagLeffler p q α) x = pqMittagLeffler p q α x := by
  have hqp0 : 0 < q ^ p := Real.rpow_pos_of_pos hq0 p
  have hqp1 : q ^ p < 1 := Real.rpow_lt_one hq0.le hq1 hp
  have hxp0 : 0 < x ^ p := Real.rpow_pos_of_pos hx0 p
  have hpq0 : 0 < qNumberReal q p := qNumberReal_pos hq0 hq1 hp
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  let F : ℝ → ℝ := fun s ↦ pqMittagLeffler p q α (s ^ (1 / p))
  have hF_zero : F 0 = 1 := by
    dsimp only [F]
    rw [Real.zero_rpow (one_div_ne_zero hp.ne'), pqMittagLeffler_zero hq0 hq1 hp hα0]
  have hF_eq : ∀ s ∈ Set.Icc (0 : ℝ) (x ^ p),
      F s - 1 = (qNumberReal q p) ^ (-α) * qFracInt (q ^ p) α F s := by
    intro s hs
    have hs_rpow_nn : 0 ≤ s ^ (1 / p) := Real.rpow_nonneg hs.1 (1 / p)
    have hs_rpow_le : s ^ (1 / p) ≤ x := by
      calc
        s ^ (1 / p) ≤ (x ^ p) ^ (1 / p) := Real.rpow_le_rpow hs.1 hs.2 (by positivity)
        _ = x := by rw [← Real.rpow_mul hx0.le, mul_one_div_cancel hp.ne', Real.rpow_one]
    have hs_rad : (qNumberReal q p) ^ (-α) * (s ^ (1 / p)) ^ (p * α) < (1 - q ^ p) ^ (-α) := by
      have hle : (s ^ (1 / p)) ^ (p * α) ≤ x ^ (p * α) :=
        Real.rpow_le_rpow hs_rpow_nn hs_rpow_le (by positivity)
      calc
        (qNumberReal q p) ^ (-α) * (s ^ (1 / p)) ^ (p * α)
            ≤ (qNumberReal q p) ^ (-α) * x ^ (p * α) :=
              mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg hpq0.le _)
        _ < (1 - q ^ p) ^ (-α) := hx
    have hfp := pqFracInt_zero_pqMittagLeffler hq0 hq1 hp hα0 hs_rpow_nn hs_rad
    rcases hs.1.eq_or_lt with rfl | hspos
    · rw [hF_zero, sub_self, qFracInt_zero hα0.ne', mul_zero]
    · have hs_rpow_pos : 0 < s ^ (1 / p) := Real.rpow_pos_of_pos hspos (1 / p)
      have hsp : (s ^ (1 / p)) ^ p = s := by
        rw [← Real.rpow_mul hspos.le, one_div_mul_cancel hp.ne', Real.rpow_one]
      have hconj := pqFracInt_zero_eq_qFracInt hq0 hq1 hp hα0 (pqMittagLeffler p q α) hs_rpow_pos
      rw [hsp] at hconj
      dsimp only [F]
      linarith
  have houter : ∀ s : ℝ, 0 < s →
      pqFracInt 0 p q (1 - α) (fun w ↦ pqMittagLeffler p q α w - pqMittagLeffler p q α 0)
        (s ^ (1 / p)) =
      (qNumberReal q p) ^ (-(1 - α)) * qFracInt (q ^ p) (1 - α) (fun r ↦ F r - 1) s := by
    intro s hs
    have hs_rpow_pos : 0 < s ^ (1 / p) := Real.rpow_pos_of_pos hs (1 / p)
    have hsp : (s ^ (1 / p)) ^ p = s := by
      rw [← Real.rpow_mul hs.le, one_div_mul_cancel hp.ne', Real.rpow_one]
    rw [pqFracInt_zero_eq_qFracInt hq0 hq1 hp h1α _ hs_rpow_pos, hsp]
    congr 2
    ext r
    simp [F, pqMittagLeffler_zero hq0 hq1 hp hα0]
  have hqderiv_eq :
      qDeriv (q ^ p)
        (fun s ↦ pqFracInt 0 p q (1 - α)
          (fun w ↦ pqMittagLeffler p q α w - pqMittagLeffler p q α 0) (s ^ (1 / p))) (x ^ p) =
      qDeriv (q ^ p)
        (fun s ↦ (qNumberReal q p) ^ (-(1 - α)) * qFracInt (q ^ p) (1 - α) (fun r ↦ F r - 1) s)
        (x ^ p) := by
    rw [qDeriv_of_ne_zero hxp0.ne', qDeriv_of_ne_zero hxp0.ne',
      houter (x ^ p) hxp0, houter (q ^ p * x ^ p) (mul_pos hqp0 hxp0)]
  rw [caputoPQDeriv_def, pqRLDeriv_of_lt_one 0 p q hα0 hα1, ← pqDiffOp_def,
    pqDiffOp_eq_qDeriv_rpow hq0 hq1 hp _ hx0, hqderiv_eq,
    qDeriv_const_mul (q ^ p) _ _ hxp0.ne']
  have hF_bdd : ∃ M, ∀ s ∈ Set.Icc (0 : ℝ) (x ^ p), |F s| ≤ M := by
    have hunif := tendstoUniformlyOn_linearPicardApprox hq0 hq1 hp hα0 hx0.le hx
    rw [Metric.tendstoUniformlyOn_iff] at hunif
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hunif 1 zero_lt_one)
    let c : ℕ → ℝ := fun n ↦
      (qNumberReal q p) ^ (-(n : ℝ) * α) / qGammaReal (q ^ p) ((n : ℝ) * α + 1)
    refine ⟨(∑ n ∈ Finset.range (max N 1), |c n| * x ^ (p * ((n : ℝ) * α))) + 1, fun s hs ↦ ?_⟩
    have hw_nn : 0 ≤ s ^ (1 / p) := Real.rpow_nonneg hs.1 (1 / p)
    have hw_le : s ^ (1 / p) ≤ x := by
      calc
        s ^ (1 / p) ≤ (x ^ p) ^ (1 / p) := Real.rpow_le_rpow hs.1 hs.2 (by positivity)
        _ = x := by rw [← Real.rpow_mul hx0.le, mul_one_div_cancel hp.ne', Real.rpow_one]
    have hclose := hN (max N 1) (le_max_left _ _) _ ⟨hw_nn, hw_le⟩
    rw [Real.dist_eq] at hclose
    have hfin : |linearPicardApprox p q α (max N 1) (s ^ (1 / p))| ≤
        ∑ n ∈ Finset.range (max N 1), |c n| * x ^ (p * ((n : ℝ) * α)) := by
      rw [linearPicardApprox_eq_sum_rpow hq0 hq1 hp hα0 (le_max_right N 1) hw_nn]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)
      rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hw_nn _)]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hw_nn hw_le (by positivity)) (abs_nonneg _)
    have htri : |F s| ≤ |F s - linearPicardApprox p q α (max N 1) (s ^ (1 / p))| +
        |linearPicardApprox p q α (max N 1) (s ^ (1 / p))| := by
      calc
        |F s| = |(F s - linearPicardApprox p q α (max N 1) (s ^ (1 / p))) +
            linearPicardApprox p q α (max N 1) (s ^ (1 / p))| := by ring_nf
        _ ≤ |F s - linearPicardApprox p q α (max N 1) (s ^ (1 / p))| +
            |linearPicardApprox p q α (max N 1) (s ^ (1 / p))| := abs_add_le _ _
    linarith
  have hqint_eq : ∀ s ∈ Set.Icc (0 : ℝ) (x ^ p),
      qFracInt (q ^ p) (1 - α) (fun r ↦ F r - 1) s =
        (qNumberReal q p) ^ (-α) * qFracInt (q ^ p) 1 F s := by
    intro s hs
    obtain ⟨M, hM⟩ := hF_bdd
    have hcongr := qFracInt_congr hqp0.le hqp1.le (1 - α) hs.1 fun r hr ↦
      hF_eq r ⟨hr.1, hr.2.trans hs.2⟩
    rw [hcongr, qFracInt_const_mul,
      qFracInt_qFracInt hqp0 hqp1 h1α hα0 hs.1 ⟨M, fun r hr ↦ hM r ⟨hr.1, hr.2.trans hs.2⟩⟩,
      sub_add_cancel]
  have hderiv_1 : qDeriv (q ^ p) (qFracInt (q ^ p) 1 F) (x ^ p) = F (x ^ p) := by
    rw [qDeriv_qFracInt hqp0 hqp1 one_pos hxp0 hF_bdd]
    simp only [sub_self, Real.rpow_zero, one_mul]
    rw [tsum_eq_single 0]
    · simp
    · intro k hk
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
      simp [TauCeti.qPochhammer_one_left_succ]
  have hderiv_sub :
      qDeriv (q ^ p) (qFracInt (q ^ p) (1 - α) (fun r ↦ F r - 1)) (x ^ p) =
        (qNumberReal q p) ^ (-α) * F (x ^ p) := by
    have hqs_mem : q ^ p * x ^ p ∈ Set.Icc (0 : ℝ) (x ^ p) :=
      ⟨mul_nonneg hqp0.le hxp0.le, mul_le_of_le_one_left hxp0.le hqp1.le⟩
    rw [qDeriv_of_ne_zero hxp0.ne', hqint_eq (x ^ p) ⟨hxp0.le, le_rfl⟩,
      hqint_eq (q ^ p * x ^ p) hqs_mem, ← mul_sub, mul_div_assoc,
      ← qDeriv_of_ne_zero hxp0.ne', hderiv_1]
  have hFx : F (x ^ p) = pqMittagLeffler p q α x := by
    dsimp only [F]
    rw [← Real.rpow_mul hx0.le, mul_one_div_cancel hp.ne', Real.rpow_one]
  have hpow_cancel :
      qNumberReal q p * ((qNumberReal q p) ^ (-(1 - α)) * (qNumberReal q p) ^ (-α)) = 1 := by
    rw [← Real.rpow_add hpq0, show -(1 - α) + -α = -1 by ring, Real.rpow_neg_one,
      mul_inv_cancel₀ hpq0.ne']
  rw [hderiv_sub, hFx]
  linear_combination pqMittagLeffler p q α x * hpow_cancel

end MittagLefflerLimit

/-! ### Compiling counterexamples for `README.md` (`## Formalization Notes`) -/

section ErrataCounterexamples

/-- Counterexample to Section 1, Proposition 2, Eq. (13) (`main.tex` lines 279–287):
at $p = 1$, $q = 1/2$, $\alpha = 1/2$, $a = 0$, $x = 1$, and $f = \mathrm{id}$, the true Caputo
$(p, q)$-fractional derivative equals $(\Gamma_{1/2}(3/2))^{-1} > 0$, whereas the paper's Eq. (13)
with kernel $(x^p - w^p)_{q^p}^{(-\alpha)}$ instead of $(x^p - (wq)^p)_{q^p}^{(-\alpha)}$
evaluates to $\frac{1}{2} (\Gamma_{1/2}(3/2))^{-1}$. -/
theorem erratum_prop1_counterexample :
    caputoPQDeriv 0 1 (1 / 2) (1 / 2) id 1 ≠
      ((qNumberReal (1 / 2) 1) ^ (1 / 2 : ℝ) /
        qGammaReal ((1 / 2 : ℝ) ^ (1 : ℝ)) (1 - 1 / 2)) *
        jacksonIntegralOn (1 / 2)
          (fun w ↦ qDeriv (1 / 2) id w * pqSubPow 1 (1 / 2) 1 w (-(1 / 2 : ℝ))) 0 1 := by
  have hq0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hq1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hα0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hα1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hq_ne : (1 / 2 : ℝ) ≠ 1 := by norm_num
  have hq_norm : ‖(1 / 2 : ℝ)‖ < 1 := by norm_num
  have hlhs : caputoPQDeriv 0 1 (1 / 2) (1 / 2) id 1 =
      (qGammaReal (1 / 2) (3 / 2))⁻¹ := by
    have hid_eq : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        qFracInt (1 / 2) 1 (fun _ ↦ 1) s = id s := by
      intro s hs
      rw [qFracInt_const hq0 hq1 one_pos 1 hs.1, Real.rpow_one, one_mul,
        show (1 : ℝ) + 1 = ((1 + 1 : ℕ) : ℝ) by norm_num,
        qGammaReal_natCast_add_one hq0 hq1 1]
      norm_num [qGammaNat_succ]
    rw [caputoPQDeriv_def, pqRLDeriv_of_lt_one 0 1 (1 / 2) hα0 hα1,
      show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
      show (fun w : ℝ ↦ id w - id 0) = id by ext w; simp,
      show pqFracInt 0 1 (1 / 2) (1 / 2) id = qFracInt (1 / 2) (1 / 2) id from
        funext fun y ↦ by
          rcases le_or_gt y 0 with hy | hy
          · rcases hy.eq_or_lt with rfl | hneg
            · rw [pqFracInt_zero_at_zero 1 (1 / 2) hα0.ne', qFracInt_zero hα0.ne']
            · rw [pqFracInt_of_ne_zero 0 1 (1 / 2) hα0.ne', qFracInt_of_nonpos hα0.ne' _ hy,
                jacksonIntegralOn_zero_left, jacksonIntegral_def]
              have hzero : (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n *
                  ((y * (1 / 2) ^ n) ^ (1 - 1 : ℝ) * id (y * (1 / 2) ^ n) *
                    pqSubPow 1 (1 / 2) y (y * (1 / 2) ^ n * (1 / 2)) (1 / 2 - 1))) =
                  fun _ ↦ 0 := by
                ext n
                rw [pqSubPow_one_left, qSubPow_nonpos hy, mul_zero, mul_zero]
              rw [hzero, tsum_zero, mul_zero, mul_zero]
          · exact pqFracInt_zero_one_eq_qFracInt hq0 hq1 hα0 id hy,
      show (1 : ℝ) ^ (1 - 1 : ℝ) = 1 by norm_num, one_mul, qDeriv_of_ne_zero one_ne_zero]
    have hqint_eq : ∀ y ∈ Set.Icc (0 : ℝ) 1,
        qFracInt (1 / 2) (1 / 2) id y = qFracInt (1 / 2) (3 / 2) (fun _ ↦ 1) y := by
      intro y hy
      have hcongr := qFracInt_congr hq0.le hq1.le (1 / 2) hy.1 fun s hs ↦
        (hid_eq s ⟨hs.1, hs.2.trans hy.2⟩).symm
      rw [hcongr, qFracInt_qFracInt hq0 hq1 hα0 one_pos hy.1 ⟨1, fun _ _ ↦ by norm_num⟩,
        show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num]
    have hderiv_eq : qDeriv (1 / 2) (qFracInt (1 / 2) (3 / 2) (fun _ ↦ 1)) 1 =
        qFracInt (1 / 2) (1 / 2) (fun _ ↦ 1) 1 := by
      rw [qDeriv_qFracInt hq0 hq1 (by norm_num) zero_lt_one ⟨1, fun _ _ ↦ by norm_num⟩,
        qFracInt_eq_tsum hq0 hq1 hα0 _ zero_lt_one,
        show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num]
    rw [hqint_eq 1 ⟨zero_le_one, le_rfl⟩, hqint_eq (1 / 2 * 1) (by constructor <;> norm_num),
      ← qDeriv_of_ne_zero one_ne_zero, hderiv_eq,
      qFracInt_const hq0 hq1 hα0 1 zero_le_one, Real.one_rpow, mul_one,
      show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num, one_div]
  have hrhs :
      ((qNumberReal (1 / 2) 1) ^ (1 / 2 : ℝ) /
        qGammaReal ((1 / 2 : ℝ) ^ (1 : ℝ)) (1 - 1 / 2)) *
        jacksonIntegralOn (1 / 2)
          (fun w ↦ qDeriv (1 / 2) id w * pqSubPow 1 (1 / 2) 1 w (-(1 / 2 : ℝ))) 0 1 =
      (1 / 2) * (qGammaReal (1 / 2) (3 / 2))⁻¹ := by
    have hqderiv_id : qDeriv (1 / 2) id = fun _ : ℝ ↦ 1 := by
      ext w
      rcases eq_or_ne w 0 with rfl | hw
      · simp [qDeriv_zero]
      · rw [qDeriv_of_ne_zero hw]
        simp only [id_eq]
        field_simp [hw]
    rw [qNumberReal_one hq_ne, Real.one_rpow, Real.rpow_one,
      show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, hqderiv_id, jacksonIntegralOn_zero_left]
    have hsum_summ : Summable fun n : ℕ ↦
        (1 / 2 : ℝ) ^ n * (1 * pqSubPow 1 (1 / 2) 1 (1 * (1 / 2) ^ n) (-(1 / 2 : ℝ))) := by
      have hgeom : Summable fun n : ℕ ↦ (1 / 2 : ℝ) ^ n :=
        summable_geometric_of_lt_one hq0.le hq1
      have htend0 : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1
      have hqC : ‖((1 / 2 : ℝ) : ℂ)‖ < 1 := by norm_num
      have hofReal : ∀ a : ℝ,
          ((TauCeti.qPochhammerInf a (1 / 2) : ℝ) : ℂ) =
            TauCeti.qPochhammerInf (a : ℂ) ((1 / 2 : ℝ) : ℂ) := by
        intro a
        have h1 :=
          (Complex.continuous_ofReal.tendsto _).comp (TauCeti.tendsto_qPochhammer hq_norm a)
        have h2 : Tendsto (Complex.ofReal ∘ TauCeti.qPochhammer a (1 / 2)) atTop
            (𝓝 (TauCeti.qPochhammerInf (a : ℂ) ((1 / 2 : ℝ) : ℂ))) :=
          (TauCeti.tendsto_qPochhammer hqC (a : ℂ)).congr fun m ↦ by
            change TauCeti.qPochhammer (a : ℂ) ((1 / 2 : ℝ) : ℂ) m =
              Complex.ofRealHom (TauCeti.qPochhammer a (1 / 2) m)
            exact (TauCeti.map_qPochhammer Complex.ofRealHom a (1 / 2) m).symm
        exact tendsto_nhds_unique h1 h2
      have hcont_fn : Continuous fun a : ℝ ↦ TauCeti.qPochhammerInf a (1 / 2) := by
        have hc : Continuous fun a : ℝ ↦
            (TauCeti.qPochhammerInf (a : ℂ) ((1 / 2 : ℝ) : ℂ)).re :=
          Complex.continuous_re.comp
            ((TauCeti.continuous_qPochhammerInf_left hqC).comp Complex.continuous_ofReal)
        refine hc.congr fun a ↦ ?_
        rw [← hofReal a, Complex.ofReal_re]
      have hcont := hcont_fn.continuousAt.tendsto (x := 0)
      rw [TauCeti.qPochhammerInf_zero_left] at hcont
      have htend_ker :
          Tendsto (fun n : ℕ ↦ pqSubPow 1 (1 / 2) 1 (1 * (1 / 2) ^ n) (-(1 / 2 : ℝ)))
            atTop (𝓝 1) := by
        have h1 : Tendsto (fun n : ℕ ↦
            TauCeti.qPochhammerInf (1 * (1 / 2 : ℝ) ^ n / 1) (1 / 2) /
              TauCeti.qPochhammerInf ((1 / 2 : ℝ) ^ (-(1 / 2 : ℝ)) * (1 * (1 / 2 : ℝ) ^ n / 1))
                (1 / 2)) atTop (𝓝 (1 / 1)) := by
          refine (hcont.comp ?_).div (hcont.comp ?_) one_ne_zero
          · simpa using htend0
          · simpa using htend0.const_mul ((1 / 2 : ℝ) ^ (-(1 / 2 : ℝ)))
        rw [div_one] at h1
        refine h1.congr fun n ↦ ?_
        simp [pqSubPow_one_left, qSubPow_def]
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend_ker 1 zero_lt_one
      let C : ℝ := max 2 (∑ k ∈ Finset.range (N + 1),
        |pqSubPow 1 (1 / 2) 1 (1 * (1 / 2) ^ k) (-(1 / 2 : ℝ))|)
      have hC_nn : 0 ≤ C := le_trans zero_le_two (le_max_left _ _)
      have horbit : ∀ n : ℕ, ‖(1 / 2 : ℝ) ^ n *
          (1 * pqSubPow 1 (1 / 2) 1 (1 * (1 / 2) ^ n) (-(1 / 2 : ℝ)))‖ ≤
          (1 / 2 : ℝ) ^ n * C := by
        intro n
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity), one_mul]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rcases le_or_gt N n with hNn | hnN
        · have hd := hN n hNn
          rw [Real.dist_eq] at hd
          have habs : |pqSubPow 1 (1 / 2) 1 (1 * (1 / 2) ^ n) (-(1 / 2 : ℝ))| ≤ 2 := by
            calc
              |pqSubPow 1 (1 / 2) 1 (1 * (1 / 2) ^ n) (-(1 / 2 : ℝ))|
                  = |(pqSubPow 1 (1 / 2) 1 (1 * (1 / 2) ^ n) (-(1 / 2 : ℝ)) - 1) + 1| := by
                      ring_nf
              _ ≤ |pqSubPow 1 (1 / 2) 1 (1 * (1 / 2) ^ n) (-(1 / 2 : ℝ)) - 1| + |1| :=
                    abs_add_le _ _
              _ ≤ 2 := by norm_num at hd ⊢; linarith
          exact habs.trans (le_max_left _ _)
        · have hmem : n ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
          have hle_sum : |pqSubPow 1 (1 / 2) 1 (1 * (1 / 2) ^ n) (-(1 / 2 : ℝ))| ≤
              ∑ k ∈ Finset.range (N + 1),
                |pqSubPow 1 (1 / 2) 1 (1 * (1 / 2) ^ k) (-(1 / 2 : ℝ))| :=
            Finset.single_le_sum
              (f := fun k ↦ |pqSubPow 1 (1 / 2) 1 (1 * (1 / 2) ^ k) (-(1 / 2 : ℝ))|)
              (fun _ _ ↦ abs_nonneg _) hmem
          exact hle_sum.trans (le_max_right _ _)
      exact (hgeom.mul_right C).of_norm_bounded horbit
    rw [jacksonIntegral_def, hsum_summ.tsum_eq_zero_add]
    have hzero0 : (1 / 2 : ℝ) ^ 0 *
        (1 * pqSubPow 1 (1 / 2) 1 (1 * (1 / 2) ^ 0) (-(1 / 2 : ℝ))) = 0 := by
      simp [pqSubPow_one_left, qSubPow_def, TauCeti.qPochhammerInf_one_left]
    have hshift :
        (∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) *
          (1 * pqSubPow 1 (1 / 2) 1 (1 * (1 / 2) ^ (n + 1)) (-(1 / 2 : ℝ)))) =
        (1 / 2 : ℝ) * ∑' n : ℕ, (1 / 2 : ℝ) ^ n *
          (qSubPow (1 / 2) 1 ((1 / 2) * (1 * (1 / 2) ^ n)) (-(1 / 2 : ℝ)) * 1) := by
      rw [← tsum_mul_left]
      refine tsum_congr fun n ↦ ?_
      rw [pow_succ', pqSubPow_one_left]
      simp only [one_mul, mul_one]
      ring
    rw [hzero0, zero_add, hshift]
    have hqfrac :
        (qGammaReal (1 / 2) (1 / 2))⁻¹ *
          ((1 - 1 / 2) * 1 * ∑' n : ℕ, (1 / 2 : ℝ) ^ n *
            (qSubPow (1 / 2) 1 ((1 / 2) * (1 * (1 / 2) ^ n)) (-(1 / 2 : ℝ)) * 1)) =
        qFracInt (1 / 2) (1 / 2) (fun _ ↦ 1) 1 := by
      rw [qFracInt_of_pos hα0.ne' _ zero_lt_one, jacksonIntegral_def]
      norm_num
    calc
      1 / qGammaReal (1 / 2) (1 / 2) *
          ((1 - 1 / 2) * 1 *
            ((1 / 2) * ∑' n : ℕ, (1 / 2 : ℝ) ^ n *
              (qSubPow (1 / 2) 1 ((1 / 2) * (1 * (1 / 2) ^ n)) (-(1 / 2 : ℝ)) * 1)))
          = (1 / 2) * ((qGammaReal (1 / 2) (1 / 2))⁻¹ *
              ((1 - 1 / 2) * 1 * ∑' n : ℕ, (1 / 2 : ℝ) ^ n *
                (qSubPow (1 / 2) 1 ((1 / 2) * (1 * (1 / 2) ^ n)) (-(1 / 2 : ℝ)) * 1))) := by
              rw [one_div]; ring
      _ = (1 / 2) * qFracInt (1 / 2) (1 / 2) (fun _ ↦ 1) 1 := by rw [hqfrac]
      _ = (1 / 2) * (qGammaReal (1 / 2) (3 / 2))⁻¹ := by
          rw [qFracInt_const hq0 hq1 hα0 1 zero_le_one, Real.one_rpow, mul_one,
            show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num, one_div (qGammaReal (1 / 2) (3 / 2))]
  rw [hlhs, hrhs]
  have hpos : 0 < (qGammaReal (1 / 2) (3 / 2))⁻¹ :=
    inv_pos.mpr (qGammaReal_pos hq0 hq1 (by norm_num))
  linarith

/-- Counterexample to Section 4, Eq. (30) (`main.tex` lines 673–681):
at $m = 1$, $p = 1$, $q = 1/2$, $\alpha = 1/2$, $x = 1$, the first Picard iterate is
$\varphi_1(1) = 1$, whereas summing Eq. (30) up to $n = m = 1$ yields
$1 + (\Gamma_{1/2}(3/2))^{-1} \ne 1$. -/
theorem erratum_example_sum_index_counterexample :
    linearPicardApprox 1 (1 / 2) (1 / 2) 1 1 = 1 ∧
      (∑ n ∈ Finset.range (1 + 1),
        ((qNumberReal (1 / 2) 1) ^ (-(n : ℝ) * (1 / 2)) /
          qGammaReal ((1 / 2 : ℝ) ^ (1 : ℝ)) ((n : ℝ) * (1 / 2) + 1)) *
        pqSubPow 1 (1 / 2) 1 0 ((n : ℝ) * (1 / 2))) =
        1 + (qGammaReal (1 / 2) (3 / 2))⁻¹ ∧
      (∑ n ∈ Finset.range (1 + 1),
        ((qNumberReal (1 / 2) 1) ^ (-(n : ℝ) * (1 / 2)) /
          qGammaReal ((1 / 2 : ℝ) ^ (1 : ℝ)) ((n : ℝ) * (1 / 2) + 1)) *
        pqSubPow 1 (1 / 2) 1 0 ((n : ℝ) * (1 / 2))) ≠
        linearPicardApprox 1 (1 / 2) (1 / 2) 1 1 := by
  have hq0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hq1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hq_ne : (1 / 2 : ℝ) ≠ 1 := by norm_num
  have hG1 : qGammaReal 2⁻¹ 1 = 1 := by simpa using qGammaReal_one hq0 hq1
  have hsum :
      (∑ n ∈ Finset.range (1 + 1),
        ((qNumberReal (1 / 2) 1) ^ (-(n : ℝ) * (1 / 2)) /
          qGammaReal ((1 / 2 : ℝ) ^ (1 : ℝ)) ((n : ℝ) * (1 / 2) + 1)) *
        pqSubPow 1 (1 / 2) 1 0 ((n : ℝ) * (1 / 2))) =
      1 + (qGammaReal (1 / 2) (3 / 2))⁻¹ := by
    rw [Finset.sum_range_succ, Finset.sum_range_one, qNumberReal_one hq_ne,
      pqSubPow_zero_right one_pos (1 / 2) zero_lt_one,
      pqSubPow_zero_right one_pos (1 / 2) zero_lt_one]
    simp only [Nat.cast_zero, neg_zero, zero_mul, Real.rpow_zero, zero_add, Real.rpow_one,
      one_mul, Nat.cast_one, one_div]
    rw [hG1, Real.one_rpow, show (2⁻¹ : ℝ) + 1 = 3 / 2 by norm_num]
    norm_num
  have hpos : 0 < (qGammaReal (1 / 2) (3 / 2))⁻¹ :=
    inv_pos.mpr (qGammaReal_pos hq0 hq1 (by norm_num))
  exact ⟨rfl, hsum, by rw [hsum, linearPicardApprox_one]; linarith⟩

/-- Counterexample to Section 1, Corollary 3, Eq. (14) (`main.tex` lines 322–325):
for $p = 1$, $q = 1/2$, $\alpha = 1/2$, $a = 0$, $x = 4$, and $f = \mathrm{id}$,
$({}^c D_{0^+, 1, 1/2}^{1/2}\,\mathrm{id})(4) = 2 (\Gamma_{1/2}(3/2))^{-1}$, whereas the
paper's Eq. (14) expression
$\frac{1}{[1/2]_{1/2}} D_{1/2}(J_{0^+, 1, 1/2}^{1/2}(D_{1/2}\,\mathrm{id}))(4)$
evaluates to $\frac{1}{2}(\Gamma_{1/2}(3/2))^{-1}$. -/
theorem erratum_cor1_counterexample :
    caputoPQDeriv 0 1 (1 / 2) (1 / 2) id 4 ≠
      (1 / qNumberReal (1 / 2) (1 * (1 - 1 / 2))) *
        pqDiffOp 1 (1 / 2)
          (pqFracInt 0 1 (1 / 2) (1 - 1 / 2) (fun w ↦ pqDiffOp 1 (1 / 2) id w)) 4 := by
  have hq0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hq1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hq_ne : (1 / 2 : ℝ) ≠ 1 := by norm_num
  have hα0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hα1 : (1 / 2 : ℝ) < 1 := by norm_num
  have h4_pos : (0 : ℝ) < 4 := by norm_num
  have h4_half : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  have h2_eq : (1 / 2 : ℝ) * 4 = 2 := by norm_num
  have h2_rpow : (2 : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 := by
    rw [← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero]
  have hqderiv_id : qDeriv (1 / 2) id = fun _ : ℝ ↦ 1 := by
    ext w
    rcases eq_or_ne w 0 with rfl | hw
    · simp [qDeriv_zero]
    · rw [qDeriv_of_ne_zero hw]
      simp only [id_eq]
      field_simp [hw]
  have hqint_one : ∀ y : ℝ, 0 ≤ y →
      pqFracInt 0 1 (1 / 2) (1 / 2) (fun _ ↦ 1) y =
        (qGammaReal (1 / 2) (3 / 2))⁻¹ * y ^ (1 / 2 : ℝ) := by
    intro y hy
    rcases hy.eq_or_lt with rfl | hypos
    · rw [pqFracInt_zero_at_zero 1 (1 / 2) hα0.ne', Real.zero_rpow hα0.ne', mul_zero]
    · rw [pqFracInt_zero_one_eq_qFracInt hq0 hq1 hα0 _ hypos,
        qFracInt_const hq0 hq1 hα0 1 hypos.le,
        show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num, one_mul, div_eq_inv_mul]
  have hlhs : caputoPQDeriv 0 1 (1 / 2) (1 / 2) id 4 =
      2 * (qGammaReal (1 / 2) (3 / 2))⁻¹ := by
    have hid_eq : ∀ s ∈ Set.Icc (0 : ℝ) 4,
        qFracInt (1 / 2) 1 (fun _ ↦ 1) s = id s := by
      intro s hs
      rw [qFracInt_const hq0 hq1 one_pos 1 hs.1, Real.rpow_one, one_mul,
        show (1 : ℝ) + 1 = ((1 + 1 : ℕ) : ℝ) by norm_num,
        qGammaReal_natCast_add_one hq0 hq1 1]
      norm_num [qGammaNat_succ]
    rw [caputoPQDeriv_def, pqRLDeriv_of_lt_one 0 1 (1 / 2) hα0 hα1,
      show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
      show (fun w : ℝ ↦ id w - id 0) = id by ext w; simp,
      show pqFracInt 0 1 (1 / 2) (1 / 2) id = qFracInt (1 / 2) (1 / 2) id from
        funext fun y ↦ by
          rcases le_or_gt y 0 with hy | hy
          · rcases hy.eq_or_lt with rfl | hneg
            · rw [pqFracInt_zero_at_zero 1 (1 / 2) hα0.ne', qFracInt_zero hα0.ne']
            · rw [pqFracInt_of_ne_zero 0 1 (1 / 2) hα0.ne', qFracInt_of_nonpos hα0.ne' _ hy,
                jacksonIntegralOn_zero_left, jacksonIntegral_def]
              have hzero : (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n *
                  ((y * (1 / 2) ^ n) ^ (1 - 1 : ℝ) * id (y * (1 / 2) ^ n) *
                    pqSubPow 1 (1 / 2) y (y * (1 / 2) ^ n * (1 / 2)) (1 / 2 - 1))) =
                  fun _ ↦ 0 := by
                ext n
                rw [pqSubPow_one_left, qSubPow_nonpos hy, mul_zero, mul_zero]
              rw [hzero, tsum_zero, mul_zero, mul_zero]
          · exact pqFracInt_zero_one_eq_qFracInt hq0 hq1 hα0 id hy,
      show (4 : ℝ) ^ (1 - 1 : ℝ) = 1 by norm_num, one_mul, qDeriv_of_ne_zero h4_pos.ne']
    have hqint_eq : ∀ y ∈ Set.Icc (0 : ℝ) 4,
        qFracInt (1 / 2) (1 / 2) id y = qFracInt (1 / 2) (3 / 2) (fun _ ↦ 1) y := by
      intro y hy
      have hcongr := qFracInt_congr hq0.le hq1.le (1 / 2) hy.1 fun s hs ↦
        (hid_eq s ⟨hs.1, hs.2.trans hy.2⟩).symm
      rw [hcongr, qFracInt_qFracInt hq0 hq1 hα0 one_pos hy.1 ⟨1, fun _ _ ↦ by norm_num⟩,
        show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num]
    have hderiv_eq : qDeriv (1 / 2) (qFracInt (1 / 2) (3 / 2) (fun _ ↦ 1)) 4 =
        qFracInt (1 / 2) (1 / 2) (fun _ ↦ 1) 4 := by
      rw [qDeriv_qFracInt hq0 hq1 (by norm_num) h4_pos ⟨1, fun _ _ ↦ by norm_num⟩,
        qFracInt_eq_tsum hq0 hq1 hα0 _ h4_pos,
        show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num]
    rw [hqint_eq 4 ⟨h4_pos.le, le_rfl⟩, hqint_eq (1 / 2 * 4) (by constructor <;> norm_num),
      ← qDeriv_of_ne_zero h4_pos.ne', hderiv_eq,
      qFracInt_const hq0 hq1 hα0 1 h4_pos.le, h4_half,
      show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num]
    ring
  have hrhs :
      (1 / qNumberReal (1 / 2) (1 * (1 - 1 / 2))) *
        pqDiffOp 1 (1 / 2)
          (pqFracInt 0 1 (1 / 2) (1 - 1 / 2) (fun w ↦ pqDiffOp 1 (1 / 2) id w)) 4 =
      (1 / 2) * (qGammaReal (1 / 2) (3 / 2))⁻¹ := by
    have hinner : (fun w : ℝ ↦ pqDiffOp 1 (1 / 2) id w) = fun _ ↦ 1 := by
      ext w
      rw [pqDiffOp_one_left, hqderiv_id]
    have hqnum_ne : qNumberReal (1 / 2) (1 / 2) ≠ 0 :=
      qNumberReal_ne_zero hq0 hq1 hα0
    have h12_eq : (1 / 2 : ℝ) ^ (1 / 2 : ℝ) = (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.inv_rpow (by norm_num),
        Real.rpow_neg (by norm_num)]
    have h2_sq : (2 : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
      rw [← Real.rpow_add (by norm_num)]; norm_num
    have hden_ne : 1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≠ 0 := by
      have hlt : (2 : ℝ) ^ (-(1 / 2 : ℝ)) < 1 := by
        rw [← h12_eq]; exact Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
      linarith
    have hnum_eq : 2 - (2 : ℝ) ^ (1 / 2 : ℝ) = 2 * (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ))) := by
      calc
        2 - (2 : ℝ) ^ (1 / 2 : ℝ)
            = 2 - (2 : ℝ) ^ (1 / 2 : ℝ) * ((2 : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (-(1 / 2 : ℝ))) := by
                rw [h2_rpow, mul_one]
        _ = 2 - ((2 : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (1 / 2 : ℝ)) * (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
                ring
        _ = 2 * (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ))) := by rw [h2_sq]; ring
    rw [show (1 : ℝ) * (1 - 1 / 2) = 1 / 2 by norm_num, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
      hinner, pqDiffOp_one_left,
      qDeriv_of_ne_zero h4_pos.ne', hqint_one 4 h4_pos.le, h2_eq, hqint_one 2 (by norm_num),
      h4_half, ← mul_sub, qNumberReal_def, h12_eq, hnum_eq]
    field_simp [hden_ne, hq_ne]
    norm_num
  rw [hlhs, hrhs]
  have hpos : 0 < (qGammaReal (1 / 2) (3 / 2))⁻¹ :=
    inv_pos.mpr (qGammaReal_pos hq0 hq1 (by norm_num))
  linarith

end ErrataCounterexamples

end Papers.arxiv_1905_11115
