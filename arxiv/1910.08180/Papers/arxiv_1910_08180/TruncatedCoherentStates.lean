module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sama Arjika, Manuel Calixto, Julio
   Guerrero, "Quantum statistical properties of multiphoton hypergeometric coherent states and
   the discrete circle representation", arXiv:1910.08180 (v1), https://arxiv.org/abs/1910.08180,
   DOI: https://doi.org/10.1063/1.5099683. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1910_08180.NonlinearOscillator

/-!
# Truncated Hypergeometric Coherent States and $SU(2)$ Spin Realizations

This module formalizes Section II.B (Eq. 19, Proposition 1, Eqs. 20--21, and Table II: $SU(2)$
Barut--Girardello and Perelomov CS) of Arjika--Calixto--Guerrero (`arXiv:1910.08180v1`) under
standard Lean axioms. Section III.D (truncated $k$-hypercats, Proposition 4, and Corollary 5) is
formalized in the companion module `Papers.arxiv_1910_08180.TruncatedHypercats`.

## Main declarations

* `Papers.arxiv_1910_08180.TruncatedFockSpace`: finite-dimensional $(N + 1)$-dimensional Hilbert
  space `EuclideanSpace ℂ (Fin (N + 1))` spanned by truncated number kets `truncFockKet`.
* `Papers.arxiv_1910_08180.truncHypergeomDeformation`,
  `Papers.arxiv_1910_08180.truncHypergeomRho`,
  `Papers.arxiv_1910_08180.truncFAnnihilationOp`: truncated $f$-oscillator deformation and
  annihilation operator on `TruncatedFockSpace N`.
* `Papers.arxiv_1910_08180.truncHypergeomNorm`,
  `Papers.arxiv_1910_08180.truncHypergeomPolySignComp`,
  `Papers.arxiv_1910_08180.truncHypergeomCoherentState`: truncated hypergeometric coherent
  states $|z; \alpha, \beta\rangle_N$, rising-Pochhammer sign factorization
  `ascPochhammer_eval_neg_eq_sign_mul_abs`, and the sign-compensated polynomial identity
  $\mathcal{N}_f(|z|) = {}_p F_q(\alpha, \beta; (-1)^\varsigma |z|^2)_N$.
* `Papers.arxiv_1910_08180.normSq_truncFAnnihilationOp_sub_smul_truncNonlinearCoherentState`:
  exact quasi-eigenstate residual of Proposition 1, strict upper bound
  $\frac{|z|^{2(N+1)}}{N!\,|f(N)!|^2}$, pure negative-spin $(N!)^{q - p + 1}$ bound, general
  asymptotic vanishing `tendsto_normSq_truncFAnnihilationOp_sub_smul_zero` as $N \to \infty$, and
  all-large-$N$ mixed-parameter sharpness counterexample
  `not_quasiBarut_pure_factorial_bound_shifted`.
* `Papers.arxiv_1910_08180.su2BGCoherentState`, `Papers.arxiv_1910_08180.su2PerelomovNorm`,
  `Papers.arxiv_1910_08180.su2PerelomovCoherentState`: Eqs. (20)--(21) & Table II $SU(2)$
  Barut--Girardello and Perelomov coherent states and ladder relations.

## Source correspondence

* Section II.B, Eq. (19) and Proposition 1: `truncHypergeomNorm`, `truncHypergeomPolySignComp`,
  `truncHypergeomCoherentState`,
  `normSq_truncFAnnihilationOp_sub_smul_truncHypergeomCoherentState`,
  `normSq_truncFAnnihilationOp_sub_smul_lt`, `tendsto_normSq_truncFAnnihilationOp_sub_smul_zero`.
* Section II.B (Eqs. 20--21) and Table II: `su2BGCoherentState`, `su2PerelomovNorm`,
  `su2PerelomovCoherentState`.

## Formalization notes

* Section II.B (after Eq. 19, `arXiv:1910.08180v1`): the inline display writes
  $(-|\alpha_j|)_n = (-1)^n (|\alpha_j|)_n$, conflating falling and rising Pochhammer symbols;
  correctly $(-M)_n = (-1)^n |(-M)_n|$ for $n \le M$ (`ascPochhammer_eval_neg_eq_sign_mul_abs`,
  counterexample `ascPochhammer_two_eval_neg_two_ne_sign_mul_eval_two`).
* Section II.B, Proposition 1 (`arXiv:1910.08180v1`): while asymptotic vanishing as $N \to \infty$
  holds generally (`tendsto_normSq_truncFAnnihilationOp_sub_smul_zero`) and the pure-factorial
  bound $|z|^{2(N+1)} / (N!)^{q - p + 1}$ holds for pure negative-spin parameters, mixed tuples
  such as $p = 1, q = 1, \alpha = (4), \beta = (-N), z = 1/2$ reverse the finite-$N$
  pure-factorial inequality for all $N \ge 2$ (`not_quasiBarut_pure_factorial_bound_shifted`).
* Section II.B (`arXiv:1910.08180v1`): in the $SU(2)$ BG coordinate expansion (Eq. 20),
  $1 / i^n = (-i)^n$ gives $(-i z)^n$ rather than $(+i z)^n$ (`su2BGCoherentState_apply`,
  spin-$1/2$ counterexample `normSq_su2BGPlusSignState_spin_half_eq_five_halves`); in the $SU(2)$
  Perelomov paragraph, parameters are $p = 1, q = 0, \alpha_1 = -2s$ (as in Table II), the
  $n = 2s$ ladder term has $2s - n = 0$ and is omitted on the $(2s + 1)$-dimensional space, and
  Table II's `Dual` entry for GP $SU(2)$ CS corresponds to `BG SU(2) CS`.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_1910_08180

open Filter Finset
open scoped Topology ComplexConjugate BigOperators InnerProductSpace Real

/-! ### 1. Finite-Dimensional Truncated Fock Space and Ladder Operators -/

/-- The finite-dimensional $(N + 1)$-dimensional Hilbert space $\mathcal{H}_N = \mathbb{C}^{N+1}$
(`EuclideanSpace ℂ (Fin (N + 1))`) used for truncated hypergeometric coherent states. -/
abbrev TruncatedFockSpace (N : ℕ) : Type := EuclideanSpace ℂ (Fin (N + 1))

/-- The $n$-th number basis ket $|n\rangle$ in `TruncatedFockSpace N`. -/
def truncFockKet (N : ℕ) (n : Fin (N + 1)) : TruncatedFockSpace N :=
  WithLp.toLp 2 (fun m : Fin (N + 1) ↦ if m = n then (1 : ℂ) else 0)

/-- Unfolding identity for `truncFockKet`. -/
theorem truncFockKet_def (N : ℕ) (n : Fin (N + 1)) :
    truncFockKet N n = WithLp.toLp 2 (fun m : Fin (N + 1) ↦ if m = n then (1 : ℂ) else 0) := rfl

/-- Coordinate evaluation of `truncFockKet`. -/
@[simp, grind =]
theorem truncFockKet_apply (N : ℕ) (n m : Fin (N + 1)) :
    truncFockKet N n m = if m = n then 1 else 0 := rfl

/-- Coordinate extraction via inner product $\langle n | \psi \rangle = \psi_n$. -/
@[simp, grind =]
theorem inner_truncFockKet_left (N : ℕ) (n : Fin (N + 1)) (ψ : TruncatedFockSpace N) :
    ⟪truncFockKet N n, ψ⟫_ℂ = ψ n := by
  rw [PiLp.inner_apply]; simp only [truncFockKet_apply, RCLike.inner_apply]
  rw [Finset.sum_eq_single n]
  · simp
  · intro m _ hm; simp [hm]
  · intro hn; exact absurd (Finset.mem_univ n) hn

/-- Orthonormality $\langle m | n \rangle = \delta_{m,n}$ of `truncFockKet`. -/
theorem inner_truncFockKet_truncFockKet (N : ℕ) (m n : Fin (N + 1)) :
    ⟪truncFockKet N m, truncFockKet N n⟫_ℂ = if m = n then 1 else 0 := by
  rw [inner_truncFockKet_left, truncFockKet_apply, eq_comm]

/-- `truncFockKet N` is an orthonormal basis of `TruncatedFockSpace N`. -/
theorem orthonormal_truncFockKet (N : ℕ) : Orthonormal ℂ (truncFockKet N) :=
  orthonormal_iff_ite.mpr (inner_truncFockKet_truncFockKet N)

/-- Any vector in `TruncatedFockSpace N` expands as $\sum_{n=0}^N \psi_n |n\rangle$. -/
theorem eq_sum_truncFockKet (N : ℕ) (ψ : TruncatedFockSpace N) :
    ψ = ∑ n : Fin (N + 1), ψ n • truncFockKet N n := by
  ext m
  have hsum : (∑ n : Fin (N + 1), ψ n • truncFockKet N n) m =
      ∑ n : Fin (N + 1), ψ n * truncFockKet N n m := by simp [smul_eq_mul]
  rw [hsum, Finset.sum_eq_single m]
  · simp
  · intro n _ hn; simp [truncFockKet_apply, Ne.symm hn]
  · intro hm; exact absurd (Finset.mem_univ m) hm

/-- The signed hypergeometric ratio
$\frac{\prod_j (\beta_j + n - 1)}{\prod_i (\alpha_i + n - 1)}$ for $n \ge 1$ and $1$ at $n = 0$. -/
def truncHypergeomRatio {p q : ℕ} (α : Fin p → ℝ) (β : Fin q → ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 1 else (∏ j : Fin q, (β j + n - 1)) / (∏ i : Fin p, (α i + n - 1))

/-- Unfolding identity for `truncHypergeomRatio`. -/
theorem truncHypergeomRatio_def {p q : ℕ} (α : Fin p → ℝ) (β : Fin q → ℝ) (n : ℕ) :
    truncHypergeomRatio α β n =
      if n = 0 then 1 else (∏ j : Fin q, (β j + n - 1)) / (∏ i : Fin p, (α i + n - 1)) := rfl

/-- Complex truncated deformation function $f(n)$ defined via the principal complex square root
of `truncHypergeomRatio α β n`. -/
def truncHypergeomDeformation {p q : ℕ} (α : Fin p → ℝ) (β : Fin q → ℝ) (n : ℕ) : ℂ :=
  if 0 ≤ truncHypergeomRatio α β n then (Real.sqrt (truncHypergeomRatio α β n) : ℂ)
  else Complex.I * (Real.sqrt (-truncHypergeomRatio α β n) : ℂ)

/-- Unfolding identity for `truncHypergeomDeformation`. -/
theorem truncHypergeomDeformation_def {p q : ℕ} (α : Fin p → ℝ) (β : Fin q → ℝ) (n : ℕ) :
    truncHypergeomDeformation α β n =
      if 0 ≤ truncHypergeomRatio α β n then (Real.sqrt (truncHypergeomRatio α β n) : ℂ)
      else Complex.I * (Real.sqrt (-truncHypergeomRatio α β n) : ℂ) := rfl

/-- Base value $f(0) = 1$ of `truncHypergeomDeformation`. -/
@[simp]
theorem truncHypergeomDeformation_zero {p q : ℕ} (α : Fin p → ℝ) (β : Fin q → ℝ) :
    truncHypergeomDeformation α β 0 = 1 := by
  simp [truncHypergeomDeformation, truncHypergeomRatio]

/-- Squared modulus $|f(n)|^2$ equals the absolute value of `truncHypergeomRatio α β n`. -/
theorem norm_sq_truncHypergeomDeformation {p q : ℕ} (α : Fin p → ℝ) (β : Fin q → ℝ) (n : ℕ) :
    ‖truncHypergeomDeformation α β n‖ ^ 2 = |truncHypergeomRatio α β n| := by
  rw [truncHypergeomDeformation_def]; split_ifs with h
  · rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt h,
      abs_of_nonneg h]
  · rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by linarith),
      abs_of_neg (lt_of_not_ge h)]

/-- Truncated hypergeometric factorial product ${}_p\rho_q(n) = \frac{n!\,\prod_j (\beta_j)_n}
{\prod_i (\alpha_i)_n}$ allowing negative integer parameters. -/
def truncHypergeomRho {p q : ℕ} (α : Fin p → ℝ) (β : Fin q → ℝ) (n : ℕ) : ℝ :=
  (n.factorial : ℝ) * (∏ j : Fin q, (ascPochhammer ℝ n).eval (β j)) /
    (∏ i : Fin p, (ascPochhammer ℝ n).eval (α i))

/-- Unfolding identity for `truncHypergeomRho`. -/
theorem truncHypergeomRho_def {p q : ℕ} (α : Fin p → ℝ) (β : Fin q → ℝ) (n : ℕ) :
    truncHypergeomRho α β n =
      (n.factorial : ℝ) * (∏ j : Fin q, (ascPochhammer ℝ n).eval (β j)) /
        (∏ i : Fin p, (ascPochhammer ℝ n).eval (α i)) := rfl

/-- Base value ${}_p\rho_q(0) = 1$ of `truncHypergeomRho`. -/
@[simp]
theorem truncHypergeomRho_zero {p q : ℕ} (α : Fin p → ℝ) (β : Fin q → ℝ) :
    truncHypergeomRho α β 0 = 1 := by simp [truncHypergeomRho]

/-- Absolute value of `truncHypergeomRho` expressed in terms of absolute Pochhammer symbols. -/
theorem abs_truncHypergeomRho_eq {p q : ℕ} (α : Fin p → ℝ) (β : Fin q → ℝ) (n : ℕ) :
    |truncHypergeomRho α β n| =
      (n.factorial : ℝ) * (∏ j : Fin q, |(ascPochhammer ℝ n).eval (β j)|) /
        (∏ i : Fin p, |(ascPochhammer ℝ n).eval (α i)|) := by
  rw [truncHypergeomRho_def, abs_div, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
    Finset.abs_prod, Finset.abs_prod]

/-- Under non-vanishing of denominator shifts on $\{1, \dots, n\}$, $|{}_p\rho_q(n)|$ coincides
with $n!\,|f(n)!|^2$. -/
theorem truncHypergeomRho_eq_factorial_mul_deformedFactorial_sq {p q : ℕ}
    (α : Fin p → ℝ) (β : Fin q → ℝ) (n : ℕ)
    (hα : ∀ i, ∀ m ∈ Finset.Icc 1 n, α i + (m : ℝ) - 1 ≠ 0) :
    |truncHypergeomRho α β n| =
      (n.factorial : ℝ) * ‖deformedFactorial (truncHypergeomDeformation α β) n‖ ^ 2 := by
  rw [deformedFactorial_def, norm_prod, ← Finset.prod_pow, Finset.prod_congr rfl fun m _ ↦
    norm_sq_truncHypergeomDeformation α β m]
  have hratio : ∏ m ∈ Finset.Icc 1 n, |truncHypergeomRatio α β m| =
      (∏ j : Fin q, |(ascPochhammer ℝ n).eval (β j)|) /
        (∏ i : Fin p, |(ascPochhammer ℝ n).eval (α i)|) := by
    induction n with
    | zero => simp
    | succ k ih =>
      have hk1 : ∀ i, ∀ m ∈ Finset.Icc 1 k, α i + (m : ℝ) - 1 ≠ 0 :=
        fun i m hm ↦ hα i m (Finset.Icc_subset_Icc_right (Nat.le_succ k) hm)
      have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.prod_insert (by simp), ih hk1]
      simp only [truncHypergeomRatio_def, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        abs_div, Finset.abs_prod, Nat.cast_add, Nat.cast_one]
      have hsucc_eval : ∀ r : ℝ, |(ascPochhammer ℝ (k + 1)).eval r| =
          |r + k| * |(ascPochhammer ℝ k).eval r| := fun r ↦ by
        rw [ascPochhammer_succ_eval, abs_mul, mul_comm]
      simp_rw [hsucc_eval, Finset.prod_mul_distrib]
      have hden1 : (∏ i : Fin p, |α i + k|) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦
        abs_ne_zero.mpr fun hzero ↦ by
          have := hα i (k + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
          push_cast at this; exact this (by linarith)
      have hden2 : (∏ i : Fin p, |(ascPochhammer ℝ k).eval (α i)|) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun i _ ↦ abs_ne_zero.mpr fun hz ↦ by
          rcases (ascPochhammer_eval_eq_zero_iff _ _).mp hz with ⟨m, hm, hzero⟩
          have := hk1 i (m + 1) (Finset.mem_Icc.mpr ⟨by omega, hm⟩)
          push_cast at this; exact this (by linarith)
      simp_rw [show ∀ r : ℝ, r + ((k : ℝ) + 1) - 1 = r + k from fun r ↦ by ring]
      field_simp
  rw [abs_truncHypergeomRho_eq, hratio, mul_div_assoc']

/-- The truncated $f$-deformed annihilation operator on `TruncatedFockSpace N`, acting by
$\hat{a}_f^{(N)} |0\rangle = 0$ and $\hat{a}_f^{(N)} |n\rangle = \sqrt{n}\,f(n)\,|n - 1\rangle$
for $1 \le n \le N$. -/
def truncFAnnihilationOp (f : ℕ → ℂ) (N : ℕ) : TruncatedFockSpace N →ₗ[ℂ] TruncatedFockSpace N where
  toFun ψ := WithLp.toLp 2 fun m : Fin (N + 1) ↦ if hm : (m : ℕ) < N then
    (Real.sqrt ((m : ℕ) + 1) : ℂ) * f ((m : ℕ) + 1) * ψ ⟨(m : ℕ) + 1, by omega⟩ else 0
  map_add' ψ φ := by
    ext m; by_cases hm : (m : ℕ) < N <;> simp only [PiLp.add_apply, hm, ↓reduceDIte] <;> ring
  map_smul' c ψ := by
    ext m; by_cases hm : (m : ℕ) < N <;>
      simp only [RingHom.id_apply, PiLp.smul_apply, smul_eq_mul, hm, ↓reduceDIte] <;> ring

/-- Action of `truncFAnnihilationOp` on truncated number basis states $|n\rangle$. -/
theorem truncFAnnihilationOp_truncFockKet (f : ℕ → ℂ) (N : ℕ) (n : Fin (N + 1)) :
    truncFAnnihilationOp f N (truncFockKet N n) = if hn : (n : ℕ) = 0 then 0
      else ((Real.sqrt (n : ℕ) : ℂ) * f (n : ℕ)) • truncFockKet N ⟨(n : ℕ) - 1, by omega⟩ := by
  ext m
  change (if hm : (m : ℕ) < N then (Real.sqrt ((m : ℕ) + 1) : ℂ) * f ((m : ℕ) + 1) *
    (if (⟨(m : ℕ) + 1, by omega⟩ : Fin (N + 1)) = n then (1 : ℂ) else 0) else 0) = _
  by_cases hn : (n : ℕ) = 0
  · rw [dite_eq_left hn]; change _ = (0 : ℂ); split_ifs with hm hEq
    · have hval : (m : ℕ) + 1 = (n : ℕ) := congrArg Fin.val hEq; omega
    · simp
    · rfl
  · rw [dite_eq_right hn]; simp only [PiLp.smul_apply, smul_eq_mul, truncFockKet_apply]
    by_cases hm : (m : ℕ) < N
    · rw [dite_eq_left hm]
      by_cases hmn : (m : ℕ) + 1 = (n : ℕ)
      · rw [ite_eq_left (Fin.ext hmn), ite_eq_left (Fin.ext (by simp; omega)), ← hmn]; simp
      · rw [ite_eq_right (fun h ↦ hmn (congrArg Fin.val h)),
          ite_eq_right (fun h ↦ hmn (by have : (m : ℕ) = (n : ℕ) - 1 := congrArg Fin.val h; omega))]
        ring
    · rw [dite_eq_right hm, ite_eq_right (fun h ↦ by
        have : (m : ℕ) = (n : ℕ) - 1 := congrArg Fin.val h; have := n.isLt; omega)]; ring

/-- The truncated $f$-coherent norm $\mathcal{N}_f(|z|)_N = \sum_{n=0}^N \frac{|z|^{2n}}
{n!\,|f(n)!|^2}$. -/
def truncNonlinearNorm (f : ℕ → ℂ) (N : ℕ) (r : ℝ) : ℝ :=
  ∑ n ∈ Finset.range (N + 1), r ^ (2 * n) / ((n.factorial : ℝ) * ‖deformedFactorial f n‖ ^ 2)

/-- Unfolding identity for `truncNonlinearNorm`. -/
theorem truncNonlinearNorm_def (f : ℕ → ℂ) (N : ℕ) (r : ℝ) :
    truncNonlinearNorm f N r = ∑ n ∈ Finset.range (N + 1),
      r ^ (2 * n) / ((n.factorial : ℝ) * ‖deformedFactorial f n‖ ^ 2) := rfl

/-- The truncated $f$-coherent normalization factor satisfies $\mathcal{N}_f(r)_N \ge 1$. -/
theorem one_le_truncNonlinearNorm (f : ℕ → ℂ) (N : ℕ) (r : ℝ) :
    1 ≤ truncNonlinearNorm f N r := by
  rw [truncNonlinearNorm_def, Finset.sum_range_succ']
  have h0 : r ^ (2 * 0) / (((0 : ℕ).factorial : ℝ) * ‖deformedFactorial f 0‖ ^ 2) = 1 := by simp
  have hnonneg : 0 ≤ ∑ x ∈ Finset.range N,
      r ^ (2 * (x + 1)) / (((x + 1).factorial : ℝ) * ‖deformedFactorial f (x + 1)‖ ^ 2) :=
    Finset.sum_nonneg fun x _ ↦ div_nonneg (by rw [pow_mul]; positivity) (by positivity)
  linarith

/-- Strict positivity $\mathcal{N}_f(r)_N > 0$ of `truncNonlinearNorm`. -/
theorem truncNonlinearNorm_pos (f : ℕ → ℂ) (N : ℕ) (r : ℝ) : 0 < truncNonlinearNorm f N r :=
  lt_of_lt_of_le zero_lt_one (one_le_truncNonlinearNorm f N r)

/-- Truncated nonlinear $f$-coherent state $|z; f\rangle_N \in \mathrm{TruncatedFockSpace}\ N$. -/
def truncNonlinearCoherentState (f : ℕ → ℂ) (N : ℕ) (z : ℂ) : TruncatedFockSpace N :=
  WithLp.toLp 2 fun n : Fin (N + 1) ↦
    ((Real.sqrt (truncNonlinearNorm f N ‖z‖))⁻¹ : ℂ) *
      (z ^ (n : ℕ) / ((Real.sqrt (n : ℕ).factorial : ℂ) * deformedFactorial f (n : ℕ)))

/-- Unfolding identity for `truncNonlinearCoherentState`. -/
theorem truncNonlinearCoherentState_def (f : ℕ → ℂ) (N : ℕ) (z : ℂ) :
    truncNonlinearCoherentState f N z =
      WithLp.toLp 2 fun n : Fin (N + 1) ↦
        ((Real.sqrt (truncNonlinearNorm f N ‖z‖))⁻¹ : ℂ) *
          (z ^ (n : ℕ) / ((Real.sqrt (n : ℕ).factorial : ℂ) * deformedFactorial f (n : ℕ))) := rfl

/-- Coordinate evaluation of `truncNonlinearCoherentState`. -/
@[simp, grind =]
theorem truncNonlinearCoherentState_apply (f : ℕ → ℂ) (N : ℕ) (z : ℂ) (n : Fin (N + 1)) :
    truncNonlinearCoherentState f N z n =
      ((Real.sqrt (truncNonlinearNorm f N ‖z‖))⁻¹ : ℂ) *
        (z ^ (n : ℕ) / ((Real.sqrt (n : ℕ).factorial : ℂ) * deformedFactorial f (n : ℕ))) := rfl

/-- Every truncated nonlinear $f$-coherent state has unit Hilbert-space norm. -/
theorem norm_truncNonlinearCoherentState (f : ℕ → ℂ) (N : ℕ) (z : ℂ) :
    ‖truncNonlinearCoherentState f N z‖ = 1 := by
  have hN : 0 < truncNonlinearNorm f N ‖z‖ := truncNonlinearNorm_pos f N ‖z‖
  have hsq : ‖truncNonlinearCoherentState f N z‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ n : Fin (N + 1), ‖truncNonlinearCoherentState f N z n‖ ^ 2 =
        (truncNonlinearNorm f N ‖z‖)⁻¹ *
          (‖z‖ ^ (2 * (n : ℕ)) / (((n : ℕ).factorial : ℝ) * ‖deformedFactorial f (n : ℕ)‖ ^ 2)) :=
      fun n ↦ by
        rw [truncNonlinearCoherentState_apply]
        simp only [norm_mul, norm_inv, Complex.norm_real, norm_div, norm_pow,
          Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow, div_pow, Real.sq_sqrt hN.le,
          Real.sq_sqrt (Nat.cast_nonneg _), pow_mul']
    simp_rw [hterm, ← Finset.mul_sum]
    rw [Fin.sum_univ_eq_sum_range
      (fun k : ℕ ↦ ‖z‖ ^ (2 * k) / ((k.factorial : ℝ) * ‖deformedFactorial f k‖ ^ 2))]
    exact inv_mul_cancel₀ hN.ne'
  nlinarith [norm_nonneg (truncNonlinearCoherentState f N z)]

/-- Exact quasi-eigenstate residual norm-squared identity for truncated $f$-coherent states:
$\|\hat{a}_f^{(N)} |z; f\rangle_N - z |z; f\rangle_N\|^2 =
\mathcal{N}_f(|z|)_N^{-1} \frac{|z|^{2(N+1)}}{N!\,|f(N)!|^2}$. -/
theorem normSq_truncFAnnihilationOp_sub_smul_truncNonlinearCoherentState
    {f : ℕ → ℂ} (N : ℕ) (z : ℂ) (hf : ∀ n ∈ Finset.Icc 1 N, f n ≠ 0) :
    ‖truncFAnnihilationOp f N (truncNonlinearCoherentState f N z) -
        z • truncNonlinearCoherentState f N z‖ ^ 2 =
      (truncNonlinearNorm f N ‖z‖)⁻¹ *
        (‖z‖ ^ (2 * (N + 1)) / ((N.factorial : ℝ) * ‖deformedFactorial f N‖ ^ 2)) := by
  have hN : 0 < truncNonlinearNorm f N ‖z‖ := truncNonlinearNorm_pos f N ‖z‖
  have hcoord : ∀ m : Fin (N + 1),
      (truncFAnnihilationOp f N (truncNonlinearCoherentState f N z) -
          z • truncNonlinearCoherentState f N z) m =
        if (m : ℕ) = N then -(z * ((Real.sqrt (truncNonlinearNorm f N ‖z‖))⁻¹ : ℂ) *
          (z ^ N / ((Real.sqrt N.factorial : ℂ) * deformedFactorial f N))) else 0 := fun m ↦ by
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    change (if hm : (m : ℕ) < N then (Real.sqrt ((m : ℕ) + 1) : ℂ) * f ((m : ℕ) + 1) *
        truncNonlinearCoherentState f N z ⟨(m : ℕ) + 1, by omega⟩ else 0) -
      z * truncNonlinearCoherentState f N z m = _
    by_cases hm : (m : ℕ) < N
    · rw [dite_eq_left hm, ite_eq_right hm.ne, truncNonlinearCoherentState_apply,
        truncNonlinearCoherentState_apply]
      have hsqrt_ne : (Real.sqrt ((m : ℕ) + 1) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by positivity))
      have hf_ne : f ((m : ℕ) + 1) ≠ 0 := hf ((m : ℕ) + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      have hsqrt_fact : (Real.sqrt (((m : ℕ) + 1).factorial : ℝ) : ℂ) =
          (Real.sqrt ((m : ℕ) + 1) : ℂ) * (Real.sqrt ((m : ℕ).factorial : ℝ) : ℂ) := by
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
          Real.sqrt_mul (by positivity), Complex.ofReal_mul]
      have hdeformed : deformedFactorial f ((m : ℕ) + 1) =
          f ((m : ℕ) + 1) * deformedFactorial f (m : ℕ) := by rw [deformedFactorial_succ, mul_comm]
      have hfact_ne : (Real.sqrt ((m : ℕ).factorial : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (Nat.factorial_pos _)))
      have hdf_ne : deformedFactorial f (m : ℕ) ≠ 0 :=
        deformedFactorial_ne_zero fun k hk1 hk2 ↦ hf k (Finset.mem_Icc.mpr ⟨hk1, by omega⟩)
      change (Real.sqrt ((m : ℕ) + 1) : ℂ) * f ((m : ℕ) + 1) *
          (((Real.sqrt (truncNonlinearNorm f N ‖z‖))⁻¹ : ℂ) * (z ^ ((m : ℕ) + 1) /
            ((Real.sqrt (((m : ℕ) + 1).factorial : ℝ) : ℂ) * deformedFactorial f ((m : ℕ) + 1)))) -
          z * (((Real.sqrt (truncNonlinearNorm f N ‖z‖))⁻¹ : ℂ) *
            (z ^ (m : ℕ) / ((Real.sqrt ((m : ℕ).factorial : ℝ) : ℂ) * deformedFactorial f (m : ℕ))))
          = 0
      rw [hsqrt_fact, hdeformed, pow_succ]; field_simp; ring
    · have hm_eq : (m : ℕ) = N := by omega
      rw [dite_eq_right hm, ite_eq_left hm_eq, zero_sub, truncNonlinearCoherentState_apply]
      simp only [hm_eq]; ring
  rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single ⟨N, Nat.lt_succ_self N⟩
    (fun m _ hm ↦ by simp [hcoord, show (m : ℕ) ≠ N from fun h ↦ hm (Fin.ext h)])
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp only [hcoord, ↓reduceIte, norm_neg, norm_mul, norm_inv, Complex.norm_real, norm_div,
    norm_pow, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow, div_pow,
    Real.sq_sqrt hN.le, Real.sq_sqrt (Nat.cast_nonneg _)]
  rw [show ‖z‖ ^ 2 * (truncNonlinearNorm f N ‖z‖)⁻¹ * ((‖z‖ ^ N) ^ 2 /
      ((N.factorial : ℝ) * ‖deformedFactorial f N‖ ^ 2)) = (truncNonlinearNorm f N ‖z‖)⁻¹ *
      ((‖z‖ ^ 2 * (‖z‖ ^ N) ^ 2) / ((N.factorial : ℝ) * ‖deformedFactorial f N‖ ^ 2)) by ring,
    ← pow_mul, mul_comm N 2, ← pow_add, show 2 + 2 * N = 2 * (N + 1) by ring]

/-! ### 2. Truncated Hypergeometric Coherent States and Quasi-Eigenstate Bounds -/

/-- Truncated hypergeometric normalization polynomial
$\mathcal{N}_f(|z|)_N = \sum_{n=0}^N \frac{x^n}{|{}_p\rho_q(n)|}$ evaluated at $x = |z|^2$. -/
def truncHypergeomNorm {p q : ℕ} (α : Fin p → ℝ) (β : Fin q → ℝ) (N : ℕ) (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.range (N + 1), x ^ n / |truncHypergeomRho α β n|

/-- Unfolding identity for `truncHypergeomNorm`. -/
theorem truncHypergeomNorm_def {p q : ℕ} (α : Fin p → ℝ) (β : Fin q → ℝ) (N : ℕ) (x : ℝ) :
    truncHypergeomNorm α β N x =
      ∑ n ∈ Finset.range (N + 1), x ^ n / |truncHypergeomRho α β n| := rfl

/-- Explicit absolute-Pochhammer sum representation of `truncHypergeomNorm`:
$\sum_{n=0}^N \frac{\prod_i |(\alpha_i)_n|}{\prod_j |(\beta_j)_n|}\,\frac{x^n}{n!}$. -/
theorem truncHypergeomNorm_eq_sum_abs_pochhammer {p q : ℕ}
    (α : Fin p → ℝ) (β : Fin q → ℝ) (N : ℕ) (x : ℝ) :
    truncHypergeomNorm α β N x =
      ∑ n ∈ Finset.range (N + 1),
        ((∏ i : Fin p, |(ascPochhammer ℝ n).eval (α i)|) /
          (∏ j : Fin q, |(ascPochhammer ℝ n).eval (β j)|)) * (x ^ n / (n.factorial : ℝ)) := by
  rw [truncHypergeomNorm_def]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [abs_truncHypergeomRho_eq, div_div_eq_mul_div]; ring

/-- For $x \ge 0$, `truncHypergeomNorm α β N x` is at least $1$. -/
theorem one_le_truncHypergeomNorm {p q : ℕ} (α : Fin p → ℝ) (β : Fin q → ℝ) (N : ℕ)
    {x : ℝ} (hx : 0 ≤ x) :
    1 ≤ truncHypergeomNorm α β N x := by
  rw [truncHypergeomNorm_def, Finset.sum_range_succ']
  simp only [pow_zero, truncHypergeomRho_zero, abs_one, div_one]
  linarith [Finset.sum_nonneg fun m (_ : m ∈ Finset.range N) ↦
    div_nonneg (pow_nonneg hx (m + 1)) (abs_nonneg (truncHypergeomRho α β (m + 1)))]

/-- Strict positivity of `truncHypergeomNorm` for $x \ge 0$. -/
theorem truncHypergeomNorm_pos {p q : ℕ} (α : Fin p → ℝ) (β : Fin q → ℝ) (N : ℕ)
    {x : ℝ} (hx : 0 ≤ x) :
    0 < truncHypergeomNorm α β N x :=
  lt_of_lt_of_le zero_lt_one (one_le_truncHypergeomNorm α β N hx)

/-- Number $\varsigma$ of strictly negative components among $\alpha$ and $\beta$. -/
def negParamCount {p q : ℕ} (α : Fin p → ℝ) (β : Fin q → ℝ) : ℕ :=
  (Finset.univ.filter fun i ↦ α i < 0).card + (Finset.univ.filter fun j ↦ β j < 0).card

/-- Unfolding identity for `negParamCount`. -/
theorem negParamCount_def {p q : ℕ} (α : Fin p → ℝ) (β : Fin q → ℝ) :
    negParamCount α β =
      (Finset.univ.filter fun i ↦ α i < 0).card +
        (Finset.univ.filter fun j ↦ β j < 0).card := rfl

/-- Sign-compensated truncated hypergeometric polynomial
${}_p F_q(\alpha, \beta; (-1)^\varsigma x)_N =
\sum_{n=0}^N \frac{((-1)^\varsigma x)^n}{{}_p\rho_q(n)}$. -/
def truncHypergeomPolySignComp {p q : ℕ} (α : Fin p → ℝ) (β : Fin q → ℝ) (N : ℕ) (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.range (N + 1), ((-1 : ℝ) ^ negParamCount α β * x) ^ n / truncHypergeomRho α β n

/-- Unfolding identity for `truncHypergeomPolySignComp`. -/
theorem truncHypergeomPolySignComp_def {p q : ℕ}
    (α : Fin p → ℝ) (β : Fin q → ℝ) (N : ℕ) (x : ℝ) :
    truncHypergeomPolySignComp α β N x =
      ∑ n ∈ Finset.range (N + 1),
        ((-1 : ℝ) ^ negParamCount α β * x) ^ n / truncHypergeomRho α β n := rfl

/-- Under denominator non-singularity on $\{1, \dots, N\}$, the truncated $f$-coherent norm
coincides with `truncHypergeomNorm α β N (‖z‖ ^ 2)`. -/
theorem truncNonlinearNorm_truncHypergeomDeformation_eq {p q : ℕ}
    (α : Fin p → ℝ) (β : Fin q → ℝ) (N : ℕ) (z : ℂ)
    (hα : ∀ i, ∀ m ∈ Finset.Icc 1 N, α i + (m : ℝ) - 1 ≠ 0) :
    truncNonlinearNorm (truncHypergeomDeformation α β) N ‖z‖ =
      truncHypergeomNorm α β N (‖z‖ ^ 2) := by
  rw [truncNonlinearNorm_def, truncHypergeomNorm_def]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hn_le : n ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
  rw [← truncHypergeomRho_eq_factorial_mul_deformedFactorial_sq α β n
    (fun i m hm ↦ hα i m (Finset.Icc_subset_Icc_right hn_le hm)), ← pow_mul]

/-- Any parameter tuple whose negative entries are $\le -N$ and whose non-negative entries are
strictly positive has non-vanishing shifts on $\{1, \dots, N\}$. -/
theorem shift_ne_zero_of_neg_le_of_nonneg_pos {r : ℝ} {N : ℕ}
    (hneg : r < 0 → r ≤ -(N : ℝ)) (hpos : 0 ≤ r → 0 < r) :
    ∀ m ∈ Finset.Icc 1 N, r + (m : ℝ) - 1 ≠ 0 := by
  intro m hm; rw [Finset.mem_Icc] at hm
  rcases lt_or_ge r 0 with hr | hr
  · have : (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast hm.2
    linarith [hneg hr]
  · have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm.1
    linarith [hpos hr]

/-- Whenever every negative parameter is $\le -N$ and every non-negative parameter is $> 0$,
`truncNonlinearNorm (truncHypergeomDeformation α β) N ‖z‖` equals
`truncHypergeomNorm α β N (‖z‖ ^ 2)`. -/
theorem truncNonlinearNorm_eq_truncHypergeomNorm_of_param_bounds {p q : ℕ}
    {α : Fin p → ℝ} {β : Fin q → ℝ} {N : ℕ} (z : ℂ)
    (hα_neg : ∀ i, α i < 0 → α i ≤ -(N : ℝ))
    (hα_pos : ∀ i, 0 ≤ α i → 0 < α i) :
    truncNonlinearNorm (truncHypergeomDeformation α β) N ‖z‖ =
      truncHypergeomNorm α β N (‖z‖ ^ 2) :=
  truncNonlinearNorm_truncHypergeomDeformation_eq α β N z fun i ↦
    shift_ne_zero_of_neg_le_of_nonneg_pos (hα_neg i) (hα_pos i)

/-- Sign-factorization identity $(-M)_n = (-1)^n |(-M)_n|$ for rising Pochhammer symbols at
negative arguments $-M$ when $n \le M$. -/
theorem ascPochhammer_eval_neg_eq_sign_mul_abs {M : ℝ} {n : ℕ} (hn : (n : ℝ) ≤ M) :
    (ascPochhammer ℝ n).eval (-M) = (-1 : ℝ) ^ n * |(ascPochhammer ℝ n).eval (-M)| := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hk_lt : (k : ℝ) < M := by linarith [show (k : ℝ) + 1 ≤ M by exact_mod_cast hn]
    rw [ascPochhammer_succ_eval, ih hk_lt.le,
      show |(-1 : ℝ) ^ k * |(ascPochhammer ℝ k).eval (-M)| * (-M + (k : ℝ))| =
        |(ascPochhammer ℝ k).eval (-M)| * |-M + (k : ℝ)| by
        rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_abs],
      abs_of_neg (show -M + (k : ℝ) < 0 by linarith), pow_succ]
    ring

/-- Counterexample to the falling-versus-rising Pochhammer typo $(-|\alpha_j|)_n =
(-1)^n (|\alpha_j|)_n$: at $|\alpha_j| = 2, n = 2$, $(-2)_2 = 2$ whereas $(-1)^2 (2)_2 = 6$. -/
theorem ascPochhammer_two_eval_neg_two_ne_sign_mul_eval_two :
    (ascPochhammer ℝ 2).eval (-2) ≠ (-1 : ℝ) ^ 2 * (ascPochhammer ℝ 2).eval 2 := by
  simp_rw [show (2 : ℕ) = 1 + 1 from rfl, ascPochhammer_succ_eval]
  simp only [ascPochhammer_zero, Polynomial.eval_one]; norm_num

/-- Exact falling-factorial evaluation $(-N)_n = (-1)^n \frac{N!}{(N - n)!}$ for $n \le N$. -/
theorem ascPochhammer_eval_neg_nat_eq {N n : ℕ} (hn : n ≤ N) :
    (ascPochhammer ℝ n).eval (-(N : ℝ)) =
      (-1 : ℝ) ^ n * ((N.factorial : ℝ) / ((N - n).factorial : ℝ)) := by
  induction n with
  | zero => simp [div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N) : (N.factorial : ℝ) ≠ 0)]
  | succ k ih =>
    have hk : k ≤ N := Nat.le_of_succ_le hn
    rw [ascPochhammer_succ_eval, ih hk, pow_succ]
    have hsub : N - k = (N - (k + 1)) + 1 := by omega
    have hne1 : ((N - (k + 1)).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hne2 : ((N - k : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : N - k ≠ 0)
    rw [show -(N : ℝ) + (k : ℝ) = -((N - k : ℕ) : ℝ) by rw [Nat.cast_sub hk]; ring,
      show ((N - k).factorial : ℝ) = ((N - k : ℕ) : ℝ) * ((N - (k + 1)).factorial : ℝ) by
        rw [hsub, Nat.factorial_succ, Nat.cast_mul, ← hsub]]
    field_simp

/-- Absolute value $|(-N)_n| = \frac{N!}{(N - n)!}$ for $n \le N$. -/
theorem abs_ascPochhammer_eval_neg_nat_eq {N n : ℕ} (hn : n ≤ N) :
    |(ascPochhammer ℝ n).eval (-(N : ℝ))| = (N.factorial : ℝ) / ((N - n).factorial : ℝ) := by
  rw [ascPochhammer_eval_neg_nat_eq hn, abs_mul, abs_neg_one_pow, one_mul,
    abs_of_nonneg (by positivity)]

private lemma prod_ascPochhammer_eq_sign_mul_prod_abs {k : ℕ} (γ : Fin k → ℝ) (N n : ℕ)
    (hn : n ≤ N) (hneg : ∀ i, γ i < 0 → γ i ≤ -(N : ℝ)) (hpos : ∀ i, 0 ≤ γ i → 0 < γ i) :
    ∏ i : Fin k, (ascPochhammer ℝ n).eval (γ i) =
      ((-1 : ℝ) ^ (Finset.univ.filter fun i ↦ γ i < 0).card) ^ n *
        ∏ i : Fin k, |(ascPochhammer ℝ n).eval (γ i)| := by
  have hfactor : ∀ i : Fin k, (ascPochhammer ℝ n).eval (γ i) =
      (if γ i < 0 then (-1 : ℝ) ^ n else 1) * |(ascPochhammer ℝ n).eval (γ i)| := fun i ↦ by
    split_ifs with hi
    · have hm_le : (n : ℝ) ≤ -γ i := by
        linarith [show (n : ℝ) ≤ (N : ℝ) by exact_mod_cast hn, hneg i hi]
      have heq := ascPochhammer_eval_neg_eq_sign_mul_abs hm_le; rwa [neg_neg] at heq
    · rw [one_mul, abs_of_pos (ascPochhammer_pos n (γ i) (hpos i (le_of_not_gt hi)))]
  rw [Finset.prod_congr rfl fun i _ ↦ hfactor i, Finset.prod_mul_distrib]; congr 1
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, ← pow_mul, mul_comm,
    pow_mul]

/-- Sign-compensation theorem: whenever negative parameters are $\le -N$ and non-negative
parameters are $> 0$, `truncHypergeomNorm` equals `truncHypergeomPolySignComp`. -/
theorem truncHypergeomNorm_eq_truncHypergeomPolySignComp {p q : ℕ} {α : Fin p → ℝ} {β : Fin q → ℝ}
    {N : ℕ} (hα_neg : ∀ i, α i < 0 → α i ≤ -(N : ℝ)) (hα_pos : ∀ i, 0 ≤ α i → 0 < α i)
    (hβ_neg : ∀ j, β j < 0 → β j ≤ -(N : ℝ)) (hβ_pos : ∀ j, 0 ≤ β j → 0 < β j) (x : ℝ) :
    truncHypergeomNorm α β N x = truncHypergeomPolySignComp α β N x := by
  rw [truncHypergeomNorm_def, truncHypergeomPolySignComp_def]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hn_le : n ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
  rw [abs_truncHypergeomRho_eq, truncHypergeomRho_def,
    prod_ascPochhammer_eq_sign_mul_prod_abs α N n hn_le hα_neg hα_pos,
    prod_ascPochhammer_eq_sign_mul_prod_abs β N n hn_le hβ_neg hβ_pos,
    mul_pow, negParamCount_def, pow_add, mul_pow]
  set sα : ℝ := ((-1 : ℝ) ^ (Finset.univ.filter fun i ↦ α i < 0).card) ^ n
  set sβ : ℝ := ((-1 : ℝ) ^ (Finset.univ.filter fun j ↦ β j < 0).card) ^ n
  have hsα_sq : sα * sα = 1 := by dsimp [sα]; rw [← pow_mul, ← mul_pow]; norm_num
  have hsβ_sq : sβ * sβ = 1 := by dsimp [sβ]; rw [← pow_mul, ← mul_pow]; norm_num
  have hsα_ne : sα ≠ 0 := fun h ↦ by simp [h] at hsα_sq
  have hsβ_ne : sβ ≠ 0 := fun h ↦ by simp [h] at hsβ_sq
  set Pα : ℝ := ∏ i : Fin p, |(ascPochhammer ℝ n).eval (α i)|
  set Pβ : ℝ := ∏ j : Fin q, |(ascPochhammer ℝ n).eval (β j)|
  calc x ^ n / ((n.factorial : ℝ) * Pβ / Pα)
      = (sα * sα) * (sβ * sβ) * x ^ n / ((n.factorial : ℝ) * Pβ / Pα) := by
        rw [hsα_sq, hsβ_sq, one_mul, one_mul]
    _ = (sα * sβ) * x ^ n / ((n.factorial : ℝ) * (sβ * Pβ) / (sα * Pα)) := by
        field_simp; rw [sq, hsβ_sq, one_mul]

/-- Truncated hypergeometric coherent state $|z; \alpha, \beta\rangle_N$ in `TruncatedFockSpace N`.
-/
def truncHypergeomCoherentState {p q : ℕ}
    (α : Fin p → ℝ) (β : Fin q → ℝ) (N : ℕ) (z : ℂ) : TruncatedFockSpace N :=
  truncNonlinearCoherentState (truncHypergeomDeformation α β) N z

/-- Unfolding identity for `truncHypergeomCoherentState`. -/
theorem truncHypergeomCoherentState_def {p q : ℕ}
    (α : Fin p → ℝ) (β : Fin q → ℝ) (N : ℕ) (z : ℂ) :
    truncHypergeomCoherentState α β N z =
      truncNonlinearCoherentState (truncHypergeomDeformation α β) N z := rfl

/-- Coordinate evaluation of `truncHypergeomCoherentState` under denominator non-singularity on
$\{1, \dots, N\}$. -/
@[grind =]
theorem truncHypergeomCoherentState_apply {p q : ℕ} (α : Fin p → ℝ) (β : Fin q → ℝ) (N : ℕ) (z : ℂ)
    (hα : ∀ i, ∀ m ∈ Finset.Icc 1 N, α i + (m : ℝ) - 1 ≠ 0) (n : Fin (N + 1)) :
    truncHypergeomCoherentState α β N z n =
      ((Real.sqrt (truncHypergeomNorm α β N (‖z‖ ^ 2)))⁻¹ : ℂ) *
        (z ^ (n : ℕ) / ((Real.sqrt (n : ℕ).factorial : ℂ) *
          deformedFactorial (truncHypergeomDeformation α β) (n : ℕ))) := by
  rw [truncHypergeomCoherentState_def, truncNonlinearCoherentState_apply,
    truncNonlinearNorm_truncHypergeomDeformation_eq α β N z hα]

/-- Every truncated hypergeometric coherent state has unit Hilbert-space norm. -/
@[simp]
theorem norm_truncHypergeomCoherentState {p q : ℕ}
    (α : Fin p → ℝ) (β : Fin q → ℝ) (N : ℕ) (z : ℂ) :
    ‖truncHypergeomCoherentState α β N z‖ = 1 :=
  norm_truncNonlinearCoherentState (truncHypergeomDeformation α β) N z

/-- Overlap inner product $\langle z; \alpha, \beta |_N | w; \alpha, \beta \rangle_N$ of two
truncated hypergeometric coherent states. -/
theorem inner_truncHypergeomCoherentState {p q : ℕ} (α : Fin p → ℝ) (β : Fin q → ℝ) (N : ℕ)
    (z w : ℂ) (hα : ∀ i, ∀ m ∈ Finset.Icc 1 N, α i + (m : ℝ) - 1 ≠ 0) :
    ⟪truncHypergeomCoherentState α β N z, truncHypergeomCoherentState α β N w⟫_ℂ =
      ((Real.sqrt (truncHypergeomNorm α β N (‖z‖ ^ 2) *
          truncHypergeomNorm α β N (‖w‖ ^ 2)))⁻¹ : ℂ) *
        ∑ n ∈ Finset.range (N + 1),
          (starRingEnd ℂ z * w) ^ n / ((|truncHypergeomRho α β n| : ℝ) : ℂ) := by
  have hz_pos := truncHypergeomNorm_pos α β N (sq_nonneg ‖z‖)
  rw [PiLp.inner_apply]
  have hterm : ∀ n : Fin (N + 1),
      ⟪truncHypergeomCoherentState α β N z n, truncHypergeomCoherentState α β N w n⟫_ℂ =
        ((Real.sqrt (truncHypergeomNorm α β N (‖z‖ ^ 2) *
            truncHypergeomNorm α β N (‖w‖ ^ 2)))⁻¹ : ℂ) *
          ((starRingEnd ℂ z * w) ^ (n : ℕ) / ((|truncHypergeomRho α β (n : ℕ)| : ℝ) : ℂ)) :=
    fun n ↦ by
      have hα_n : ∀ i, ∀ m ∈ Finset.Icc 1 (n : ℕ), α i + (m : ℝ) - 1 ≠ 0 := fun i m hm ↦
        hα i m (Finset.Icc_subset_Icc_right (Nat.lt_succ_iff.mp n.isLt) hm)
      rw [RCLike.inner_apply, truncHypergeomCoherentState_apply α β N z hα,
        truncHypergeomCoherentState_apply α β N w hα]
      simp only [map_mul, map_inv₀, Complex.conj_ofReal, map_div₀, map_pow]
      rw [Real.sqrt_mul hz_pos.le, Complex.ofReal_mul, mul_inv,
        truncHypergeomRho_eq_factorial_mul_deformedFactorial_sq α β (n : ℕ) hα_n,
        Complex.ofReal_mul, Complex.ofReal_natCast, mul_pow,
        show ((‖deformedFactorial (truncHypergeomDeformation α β) (n : ℕ)‖ ^ 2 : ℝ) : ℂ) =
          starRingEnd ℂ (deformedFactorial (truncHypergeomDeformation α β) (n : ℕ)) *
            deformedFactorial (truncHypergeomDeformation α β) (n : ℕ) by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self],
        ← Complex.ofReal_natCast,
        show (((n : ℕ).factorial : ℝ) : ℂ) =
          (Real.sqrt (n : ℕ).factorial : ℂ) * (Real.sqrt (n : ℕ).factorial : ℂ) by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]]
      simp only [div_eq_mul_inv, mul_inv]; ring
  simp_rw [hterm, ← Finset.mul_sum]
  rw [Fin.sum_univ_eq_sum_range
    (fun k : ℕ ↦ (starRingEnd ℂ z * w) ^ k / ((|truncHypergeomRho α β k| : ℝ) : ℂ))]

/-- Non-vanishing of `truncHypergeomDeformation α β m` under non-singularity of shifts. -/
theorem truncHypergeomDeformation_ne_zero {p q : ℕ} {α : Fin p → ℝ} {β : Fin q → ℝ} {N : ℕ}
    (hα : ∀ i, ∀ m ∈ Finset.Icc 1 N, α i + (m : ℝ) - 1 ≠ 0)
    (hβ : ∀ j, ∀ m ∈ Finset.Icc 1 N, β j + (m : ℝ) - 1 ≠ 0) :
    ∀ m ∈ Finset.Icc 1 N, truncHypergeomDeformation α β m ≠ 0 := by
  intro m hm hzero
  have hm_ne : m ≠ 0 := by rw [Finset.mem_Icc] at hm; omega
  have hnorm := norm_sq_truncHypergeomDeformation α β m
  rw [hzero, norm_zero, sq, zero_mul, eq_comm, abs_eq_zero, truncHypergeomRatio_def,
    ite_eq_right hm_ne, div_eq_zero_iff] at hnorm
  rcases hnorm with hnum | hden
  · rcases Finset.prod_eq_zero_iff.mp hnum with ⟨j, _, hj⟩; exact hβ j m hm hj
  · rcases Finset.prod_eq_zero_iff.mp hden with ⟨i, _, hi⟩; exact hα i m hm hi

/-- Strict positivity $|{}_p\rho_q(n)| > 0$ when parameter shifts are non-singular on
$\{1, \dots, n\}$. -/
theorem abs_truncHypergeomRho_pos {p q : ℕ} {α : Fin p → ℝ} {β : Fin q → ℝ} {n : ℕ}
    (hα : ∀ i, ∀ m ∈ Finset.Icc 1 n, α i + (m : ℝ) - 1 ≠ 0)
    (hβ : ∀ j, ∀ m ∈ Finset.Icc 1 n, β j + (m : ℝ) - 1 ≠ 0) :
    0 < |truncHypergeomRho α β n| := by
  rw [truncHypergeomRho_eq_factorial_mul_deformedFactorial_sq α β n hα]
  have hdf : 0 < ‖deformedFactorial (truncHypergeomDeformation α β) n‖ :=
    norm_pos_iff.mpr (deformedFactorial_ne_zero fun k hk1 hk2 ↦
      truncHypergeomDeformation_ne_zero hα hβ k (Finset.mem_Icc.mpr ⟨hk1, hk2⟩))
  positivity

/-- Exact quasi-eigenstate residual norm-squared identity for truncated hypergeometric coherent
states. -/
theorem normSq_truncFAnnihilationOp_sub_smul_truncHypergeomCoherentState {p q : ℕ}
    {α : Fin p → ℝ} {β : Fin q → ℝ} {N : ℕ} (z : ℂ)
    (hα : ∀ i, ∀ m ∈ Finset.Icc 1 N, α i + (m : ℝ) - 1 ≠ 0)
    (hβ : ∀ j, ∀ m ∈ Finset.Icc 1 N, β j + (m : ℝ) - 1 ≠ 0) :
    ‖truncFAnnihilationOp (truncHypergeomDeformation α β) N (truncHypergeomCoherentState α β N z) -
      z • truncHypergeomCoherentState α β N z‖ ^ 2 =
      (truncHypergeomNorm α β N (‖z‖ ^ 2))⁻¹ *
        (‖z‖ ^ (2 * (N + 1)) / |truncHypergeomRho α β N|) := by
  rw [truncHypergeomCoherentState_def,
    normSq_truncFAnnihilationOp_sub_smul_truncNonlinearCoherentState N z
      (truncHypergeomDeformation_ne_zero hα hβ),
    truncNonlinearNorm_truncHypergeomDeformation_eq α β N z hα,
    truncHypergeomRho_eq_factorial_mul_deformedFactorial_sq α β N hα]

/-- For $N \ge 1$ and $z \ne 0$ under non-singular shifts, `1 < truncHypergeomNorm α β N (‖z‖ ^ 2)`.
-/
theorem one_lt_truncHypergeomNorm {p q : ℕ} {α : Fin p → ℝ} {β : Fin q → ℝ} {N : ℕ} (hN : 1 ≤ N)
    {z : ℂ} (hz : z ≠ 0) (hα : ∀ i, ∀ m ∈ Finset.Icc 1 N, α i + (m : ℝ) - 1 ≠ 0)
    (hβ : ∀ j, ∀ m ∈ Finset.Icc 1 N, β j + (m : ℝ) - 1 ≠ 0) :
    1 < truncHypergeomNorm α β N (‖z‖ ^ 2) := by
  rw [truncHypergeomNorm_def, Finset.sum_range_succ']
  simp only [pow_zero, truncHypergeomRho_zero, abs_one, div_one]
  obtain ⟨K, rfl⟩ : ∃ K, N = K + 1 := Nat.exists_eq_add_of_le' hN
  rw [Finset.sum_range_succ']
  have hrho1 := abs_truncHypergeomRho_pos
    (fun i m (hm : m ∈ Finset.Icc (1 : ℕ) 1) ↦ hα i m (Finset.Icc_subset_Icc_right hN hm))
    (fun j m (hm : m ∈ Finset.Icc (1 : ℕ) 1) ↦ hβ j m (Finset.Icc_subset_Icc_right hN hm))
  have hterm1 : 0 < (‖z‖ ^ 2) ^ 1 / |truncHypergeomRho α β 1| :=
    div_pos (by simpa using sq_pos_of_pos (norm_pos_iff.mpr hz)) hrho1
  linarith [Finset.sum_nonneg fun x (_ : x ∈ Finset.range K) ↦
    div_nonneg (by positivity : 0 ≤ (‖z‖ ^ 2) ^ (x + 1 + 1))
      (abs_nonneg (truncHypergeomRho α β (x + 1 + 1)))]

/-- Strict upper bound $\|\hat{a}_f^{(N)} |z; \alpha, \beta\rangle_N -
z |z; \alpha, \beta\rangle_N\|^2 < \frac{|z|^{2(N+1)}}{|{}_p\rho_q(N)|}$ for $N \ge 1, z \ne 0$. -/
theorem normSq_truncFAnnihilationOp_sub_smul_lt {p q : ℕ} {α : Fin p → ℝ} {β : Fin q → ℝ}
    {N : ℕ} (hN : 1 ≤ N) {z : ℂ} (hz : z ≠ 0)
    (hα : ∀ i, ∀ m ∈ Finset.Icc 1 N, α i + (m : ℝ) - 1 ≠ 0)
    (hβ : ∀ j, ∀ m ∈ Finset.Icc 1 N, β j + (m : ℝ) - 1 ≠ 0) :
    ‖truncFAnnihilationOp (truncHypergeomDeformation α β) N (truncHypergeomCoherentState α β N z) -
      z • truncHypergeomCoherentState α β N z‖ ^ 2 <
      ‖z‖ ^ (2 * (N + 1)) / |truncHypergeomRho α β N| := by
  rw [normSq_truncFAnnihilationOp_sub_smul_truncHypergeomCoherentState z hα hβ]
  have hinv_lt := inv_lt_one_of_one_lt₀ (one_lt_truncHypergeomNorm hN hz hα hβ)
  nlinarith [div_pos (pow_pos (norm_pos_iff.mpr hz) (2 * (N + 1)))
    (abs_truncHypergeomRho_pos hα hβ)]

/-- Pure-factorial quasi-eigenstate bound
$\|\hat{a}_f^{(N)} |z; \alpha, \beta\rangle_N - z |z; \alpha, \beta\rangle_N\|^2 <
\frac{|z|^{2(N+1)}}{(N!)^{q - p + 1}}$ whenever $|(\alpha_i)_N| \le N!$ and
$N! \le |(\beta_j)_N|$. -/
theorem normSq_truncFAnnihilationOp_sub_smul_lt_zpow_factorial {p q : ℕ}
    {α : Fin p → ℝ} {β : Fin q → ℝ} {N : ℕ} (hN : 1 ≤ N) {z : ℂ} (hz : z ≠ 0)
    (hα : ∀ i, ∀ m ∈ Finset.Icc 1 N, α i + (m : ℝ) - 1 ≠ 0)
    (hβ : ∀ j, ∀ m ∈ Finset.Icc 1 N, β j + (m : ℝ) - 1 ≠ 0)
    (hα_le : ∀ i, |(ascPochhammer ℝ N).eval (α i)| ≤ (N.factorial : ℝ))
    (hβ_ge : ∀ j, (N.factorial : ℝ) ≤ |(ascPochhammer ℝ N).eval (β j)|) :
    ‖truncFAnnihilationOp (truncHypergeomDeformation α β) N
        (truncHypergeomCoherentState α β N z) -
      z • truncHypergeomCoherentState α β N z‖ ^ 2 <
      ‖z‖ ^ (2 * (N + 1)) / ((N.factorial : ℝ) ^ ((q : ℤ) - (p : ℤ) + 1)) := by
  refine (normSq_truncFAnnihilationOp_sub_smul_lt hN hz hα hβ).trans_le ?_
  have hfact_pos : (0 : ℝ) < (N.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos N)
  have hprod_α_pos : 0 < ∏ i : Fin p, |(ascPochhammer ℝ N).eval (α i)| :=
    Finset.prod_pos fun i _ ↦ abs_pos.mpr fun hz0 ↦ by
      rcases (ascPochhammer_eval_eq_zero_iff _ _).mp hz0 with ⟨m, hm, hzero⟩
      have := hα i (m + 1) (Finset.mem_Icc.mpr ⟨by omega, hm⟩)
      push_cast at this; exact this (by linarith)
  have hprod_α_le : ∏ i : Fin p, |(ascPochhammer ℝ N).eval (α i)| ≤ (N.factorial : ℝ) ^ p :=
    (by gcongr with i; exact hα_le i : _ ≤ ∏ _i : Fin p, (N.factorial : ℝ)).trans_eq (by simp)
  have hprod_β_ge : (N.factorial : ℝ) ^ q ≤ ∏ j : Fin q, |(ascPochhammer ℝ N).eval (β j)| :=
    (by simp : (N.factorial : ℝ) ^ q = ∏ _j : Fin q, (N.factorial : ℝ)).trans_le
      (by gcongr with j; exact hβ_ge j)
  have hrho_ge : (N.factorial : ℝ) ^ ((q : ℤ) - (p : ℤ) + 1) ≤ |truncHypergeomRho α β N| := by
    rw [show (q : ℤ) - (p : ℤ) + 1 = (1 + (q : ℤ)) - (p : ℤ) by ring, zpow_sub₀ hfact_pos.ne',
      zpow_add₀ hfact_pos.ne', zpow_one, zpow_natCast, zpow_natCast, abs_truncHypergeomRho_eq]
    exact (by gcongr : (N.factorial : ℝ) * (N.factorial : ℝ) ^ q / (N.factorial : ℝ) ^ p ≤
        (N.factorial : ℝ) * (∏ j : Fin q, |(ascPochhammer ℝ N).eval (β j)|) /
          (N.factorial : ℝ) ^ p).trans
      (div_le_div_of_nonneg_left (by positivity) hprod_α_pos hprod_α_le)
  exact div_le_div_of_nonneg_left (by positivity) (zpow_pos hfact_pos _) hrho_ge

private lemma factorial_le_abs_ascPochhammer_of_le_neg {b : ℝ} {N : ℕ} (hb : b ≤ -(N : ℝ)) :
    (N.factorial : ℝ) ≤ |(ascPochhammer ℝ N).eval b| := by
  have hprod_le : ∀ K : ℕ, K ≤ N →
      |(ascPochhammer ℝ K).eval (-(N : ℝ))| ≤ |(ascPochhammer ℝ K).eval b| := fun K hKN ↦ by
    induction K with
    | zero => simp
    | succ k ih =>
      have hkN : k < N := Nat.lt_of_succ_le hKN
      have hk_real : (k : ℝ) < (N : ℝ) := by exact_mod_cast hkN
      rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, abs_mul, abs_mul]
      exact mul_le_mul (ih hkN.le)
        (by rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]; linarith)
        (abs_nonneg _) (abs_nonneg _)
  have hN_eq : |(ascPochhammer ℝ N).eval (-(N : ℝ))| = (N.factorial : ℝ) := by
    rw [abs_ascPochhammer_eval_neg_nat_eq le_rfl, Nat.sub_self, Nat.factorial_zero,
      Nat.cast_one, div_one]
  linarith [hprod_le N le_rfl]

/-- Pure negative-spin parameter tuples $\alpha = (-N, \dots, -N)$ and $\beta_j \le -N$ satisfy
the pure-factorial quasi-eigenstate bound for every $N \ge 1$ and $z \ne 0$. -/
theorem normSq_truncFAnnihilationOp_sub_smul_pure_neg_lt_zpow_factorial {p q : ℕ}
    {β : Fin q → ℝ} {N : ℕ} (hN : 1 ≤ N) {z : ℂ} (hz : z ≠ 0)
    (hβ : ∀ j, β j ≤ -(N : ℝ)) :
    ‖truncFAnnihilationOp (truncHypergeomDeformation (fun _ : Fin p ↦ -(N : ℝ)) β) N
        (truncHypergeomCoherentState (fun _ : Fin p ↦ -(N : ℝ)) β N z) -
      z • truncHypergeomCoherentState (fun _ : Fin p ↦ -(N : ℝ)) β N z‖ ^ 2 <
      ‖z‖ ^ (2 * (N + 1)) / ((N.factorial : ℝ) ^ ((q : ℤ) - (p : ℤ) + 1)) := by
  have hα_shift : ∀ _i : Fin p, ∀ m ∈ Finset.Icc 1 N, -(N : ℝ) + (m : ℝ) - 1 ≠ 0 :=
    fun _ m hm ↦ by
      rw [Finset.mem_Icc] at hm; have : (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast hm.2
      linarith
  have hβ_shift : ∀ j : Fin q, ∀ m ∈ Finset.Icc 1 N, β j + (m : ℝ) - 1 ≠ 0 := fun j m hm ↦ by
    rw [Finset.mem_Icc] at hm; have : (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast hm.2
    linarith [hβ j]
  have hα_le : ∀ _i : Fin p, |(ascPochhammer ℝ N).eval (-(N : ℝ))| ≤ (N.factorial : ℝ) :=
    fun _ ↦ by
      rw [abs_ascPochhammer_eval_neg_nat_eq le_rfl, Nat.sub_self, Nat.factorial_zero,
        Nat.cast_one, div_one]
  exact normSq_truncFAnnihilationOp_sub_smul_lt_zpow_factorial hN hz hα_shift hβ_shift hα_le
    fun j ↦ factorial_le_abs_ascPochhammer_of_le_neg (hβ j)

/-- The factorial bound $\frac{|z|^{2(N+1)}}{(N!)^{q - p + 1}}$ tends to $0$ as $N \to \infty$
whenever $p < q + 1$ (for any $z \in \mathbb{C}$) or $p = q + 1$ and $|z| < 1$. -/
theorem tendsto_zpow_factorial_bound_zero {p q : ℕ} {z : ℂ}
    (hw : p < q + 1 ∨ (p = q + 1 ∧ ‖z‖ < 1)) :
    Tendsto (fun N : ℕ ↦ ‖z‖ ^ (2 * (N + 1)) / ((N.factorial : ℝ) ^ ((q : ℤ) - (p : ℤ) + 1)))
      atTop (𝓝 0) := by
  rcases hw with hpq | ⟨hpq, hz⟩
  · have hexp_ge : (1 : ℤ) ≤ (q : ℤ) - (p : ℤ) + 1 := by omega
    have hbase := (FloorSemiring.tendsto_pow_div_factorial_atTop (‖z‖ ^ 2)).const_mul (‖z‖ ^ 2)
    rw [mul_zero] at hbase
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbase ?_ ?_
    · filter_upwards with N
      exact div_nonneg (by positivity)
        (zpow_pos (Nat.cast_pos.mpr (Nat.factorial_pos N) : (0 : ℝ) < N.factorial) _).le
    · filter_upwards with N
      have hfact_ge : (1 : ℝ) ≤ (N.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos N
      have hzpow_ge : (N.factorial : ℝ) ≤ (N.factorial : ℝ) ^ ((q : ℤ) - (p : ℤ) + 1) := by
        simpa using zpow_le_zpow_right₀ hfact_ge hexp_ge
      rw [show ‖z‖ ^ (2 * (N + 1)) = ‖z‖ ^ 2 * (‖z‖ ^ 2) ^ N by
        rw [← pow_mul, ← pow_add, show 2 + 2 * N = 2 * (N + 1) by ring], mul_div_assoc]
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hzpow_ge) (sq_nonneg _)
  · subst hpq
    simp_rw [show (q : ℤ) - ((q + 1 : ℕ) : ℤ) + 1 = 0 by push_cast; ring, zpow_zero, div_one]
    have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg ‖z‖)
      (by nlinarith [norm_nonneg z])).const_mul (‖z‖ ^ 2)
    rw [mul_zero] at hlim
    exact hlim.congr fun N ↦ by rw [← pow_mul, ← pow_add, show 2 + 2 * N = 2 * (N + 1) by ring]

private lemma pow_mul_add_le_pow_succ (n k : ℕ) :
    (n + 1 : ℝ) ^ k * (n + k + 1 : ℝ) ≤ (n + 2 : ℝ) ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hle : (n + 1 : ℝ) ^ (k + 1) ≤ (n + 2 : ℝ) ^ (k + 1) :=
      pow_le_pow_left₀ (by positivity) (by linarith) _
    calc
      (n + 1 : ℝ) ^ (k + 1) * (n + (k + 1 : ℕ) + 1 : ℝ) =
          (n + 1 : ℝ) * ((n + 1 : ℝ) ^ k * (n + k + 1 : ℝ)) + (n + 1 : ℝ) ^ (k + 1) := by
        push_cast; rw [pow_succ]; ring
      _ ≤ (n + 1 : ℝ) * (n + 2 : ℝ) ^ (k + 1) + (n + 2 : ℝ) ^ (k + 1) :=
        add_le_add (mul_le_mul_of_nonneg_left ih (by positivity)) hle
      _ = (n + 2 : ℝ) ^ (k + 2) := by rw [pow_succ]; ring

private lemma ascPochhammer_succ_nat_le_factorial_mul_pow (k N : ℕ) :
    (ascPochhammer ℝ N).eval ((k + 1 : ℕ) : ℝ) ≤ (N.factorial : ℝ) * (N + 1 : ℝ) ^ (k + 1) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul]
    calc
      (ascPochhammer ℝ n).eval ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + n) ≤
          ((n.factorial : ℝ) * (n + 1 : ℝ) ^ (k + 1)) * (n + k + 1 : ℝ) := by
        rw [show ((k + 1 : ℕ) : ℝ) + (n : ℝ) = (n + k + 1 : ℝ) by push_cast; ring]
        exact mul_le_mul_of_nonneg_right ih (by positivity)
      _ = (n.factorial : ℝ) * ((n + 1 : ℝ) * ((n + 1 : ℝ) ^ k * (n + k + 1 : ℝ))) := by
        rw [pow_succ]; ring
      _ ≤ (n.factorial : ℝ) * ((n + 1 : ℝ) * (n + 2 : ℝ) ^ (k + 1)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (pow_mul_add_le_pow_succ n k) (by positivity)) (by positivity)
      _ = ((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ) * (((n + 1 : ℕ) : ℝ) + 1) ^ (k + 1) := by
        push_cast; ring

private lemma ascPochhammer_mono_pos {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (N : ℕ) :
    (ascPochhammer ℝ N).eval a ≤ (ascPochhammer ℝ N).eval b := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval]
    exact mul_le_mul ih (by linarith) (by positivity) ((ascPochhammer_pos n a ha).le.trans ih)

private lemma abs_ascPochhammer_neg_shift_eq (c : ℝ) (hc : 0 ≤ c) (N : ℕ) :
    |(ascPochhammer ℝ N).eval (-(N : ℝ) - c)| = (ascPochhammer ℝ N).eval (c + 1) := by
  have hprod : ∀ s : ℝ, (ascPochhammer ℝ N).eval s = ∏ m ∈ Finset.range N, (s + m) := fun s ↦ by
    induction N with
    | zero => simp
    | succ k ih => rw [ascPochhammer_succ_eval, ih, Finset.prod_range_succ]
  rw [hprod, hprod, Finset.abs_prod,
    ← Finset.prod_range_reflect (fun k : ℕ ↦ c + 1 + (k : ℝ)) N]
  refine Finset.prod_congr rfl fun m hm ↦ ?_
  have hmN : m < N := Finset.mem_range.mp hm
  have hm_real : (m : ℝ) < (N : ℝ) := by exact_mod_cast hmN
  rw [abs_of_neg (by linarith), show ((N - 1 - m : ℕ) : ℝ) = (N : ℝ) - 1 - (m : ℝ) by
    rw [Nat.cast_sub (by omega : m ≤ N - 1), Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]]
  ring

private lemma pos_pochhammer_ge_div_succ {d : ℝ} (hd : 0 < d) {N : ℕ} (hN : 1 ≤ N) :
    min d 1 * (N.factorial : ℝ) / (N + 1 : ℝ) ≤ |(ascPochhammer ℝ N).eval d| := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hN
  rw [abs_of_pos (ascPochhammer_pos (n + 1) d hd)]
  have hstep : ∀ m : ℕ, d * (m.factorial : ℝ) ≤ (ascPochhammer ℝ (m + 1)).eval d := fun m ↦ by
    induction m with
    | zero => simp
    | succ r ihr =>
      rw [Nat.factorial_succ, Nat.cast_mul, ascPochhammer_succ_eval]
      calc
        d * (((r + 1 : ℕ) : ℝ) * (r.factorial : ℝ)) =
            (d * (r.factorial : ℝ)) * ((r + 1 : ℕ) : ℝ) := by ring
        _ ≤ (ascPochhammer ℝ (r + 1)).eval d * (d + ((r + 1 : ℕ) : ℝ)) :=
          mul_le_mul ihr (by linarith) (by positivity) (ascPochhammer_pos (r + 1) d hd).le
  have hmin_pos : 0 < min d 1 := lt_min hd zero_lt_one
  rw [Nat.factorial_succ, Nat.cast_mul]
  calc
    min d 1 * (((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ)) / (((n + 1 : ℕ) : ℝ) + 1) ≤
        min d 1 * (((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ)) / ((n + 1 : ℕ) : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    _ = min d 1 * (n.factorial : ℝ) := by field_simp
    _ ≤ d * (n.factorial : ℝ) := mul_le_mul_of_nonneg_right (min_le_left d 1) (by positivity)
    _ ≤ (ascPochhammer ℝ (n + 1)).eval d := hstep n

/-- General asymptotic quasi-eigenstate theorem as $N \to \infty$: for any parameter family in
which each $\alpha_{N, i}$ is either a fixed positive real $c > 0$ or a shifted negative parameter
$-N - c$ ($c \ge 0$), and each $\beta_{N, j}$ is either a fixed positive real $d > 0$ or satisfies
$\beta_{N, j} \le -N$ for $N \ge 1$, the residual norm-squared tends to $0$ whenever $p < q + 1$
(for all $z \in \mathbb{C}$) or $p = q + 1$ and $|z| < 1$. -/
theorem tendsto_normSq_truncFAnnihilationOp_sub_smul_zero {p q : ℕ}
    {α : ℕ → Fin p → ℝ} {β : ℕ → Fin q → ℝ} {z : ℂ}
    (hα : ∀ i, (∃ c > 0, ∀ N, α N i = c) ∨ (∃ c ≥ 0, ∀ N, α N i = -(N : ℝ) - c))
    (hβ : ∀ j, (∃ d > 0, ∀ N, β N j = d) ∨ (∀ N, 1 ≤ N → β N j ≤ -(N : ℝ)))
    (hw : p < q + 1 ∨ (p = q + 1 ∧ ‖z‖ < 1)) :
    Tendsto (fun N : ℕ ↦
      ‖truncFAnnihilationOp (truncHypergeomDeformation (α N) (β N)) N
          (truncHypergeomCoherentState (α N) (β N) N z) -
        z • truncHypergeomCoherentState (α N) (β N) N z‖ ^ 2)
      atTop (𝓝 0) := by
  have hα_ub : ∀ i, ∃ K : ℕ, ∀ N, 1 ≤ N →
      (∀ m ∈ Finset.Icc 1 N, α N i + (m : ℝ) - 1 ≠ 0) ∧
        |(ascPochhammer ℝ N).eval (α N i)| ≤ (N.factorial : ℝ) * (N + 1 : ℝ) ^ K := by
    intro i; rcases hα i with ⟨c, hc, hci⟩ | ⟨c, hc, hci⟩
    · refine ⟨Nat.ceil c + 1, fun N _ ↦ ⟨fun m hm ↦ ?_, ?_⟩⟩
      · rw [hci N]; rw [Finset.mem_Icc] at hm
        have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm.1
        linarith
      · rw [hci N, abs_of_pos (ascPochhammer_pos N c hc)]
        have hceil : c ≤ ((Nat.ceil c + 1 : ℕ) : ℝ) := by push_cast; linarith [Nat.le_ceil c]
        exact (ascPochhammer_mono_pos hc hceil N).trans
          (ascPochhammer_succ_nat_le_factorial_mul_pow (Nat.ceil c) N)
    · refine ⟨Nat.ceil (c + 1) + 1, fun N _ ↦ ⟨fun m hm ↦ ?_, ?_⟩⟩
      · rw [hci N]; rw [Finset.mem_Icc] at hm
        have : (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast hm.2
        linarith
      · rw [hci N, abs_ascPochhammer_neg_shift_eq c hc N]
        have hceil : c + 1 ≤ ((Nat.ceil (c + 1) + 1 : ℕ) : ℝ) := by
          push_cast; linarith [Nat.le_ceil (c + 1)]
        exact (ascPochhammer_mono_pos (by linarith) hceil N).trans
          (ascPochhammer_succ_nat_le_factorial_mul_pow (Nat.ceil (c + 1)) N)
  have hβ_lb : ∀ j, ∃ δ > 0, ∀ N, 1 ≤ N →
      (∀ m ∈ Finset.Icc 1 N, β N j + (m : ℝ) - 1 ≠ 0) ∧
        δ * (N.factorial : ℝ) / (N + 1 : ℝ) ≤ |(ascPochhammer ℝ N).eval (β N j)| := by
    intro j; rcases hβ j with ⟨d, hd, hdj⟩ | hdj
    · refine ⟨min d 1, lt_min hd zero_lt_one, fun N hN ↦ ⟨fun m hm ↦ ?_, ?_⟩⟩
      · rw [hdj N]; rw [Finset.mem_Icc] at hm
        have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm.1
        linarith
      · rw [hdj N]; exact pos_pochhammer_ge_div_succ hd hN
    · refine ⟨1 / 2, by norm_num, fun N hN ↦ ⟨fun m hm ↦ ?_, ?_⟩⟩
      · rw [Finset.mem_Icc] at hm
        have : (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast hm.2
        linarith [hdj N hN]
      · have hfp : (0 : ℝ) ≤ (N.factorial : ℝ) := Nat.cast_nonneg _
        exact ((div_le_div_of_nonneg_left (by positivity) zero_lt_one
          (by linarith : (1 : ℝ) ≤ N + 1)).trans (by linarith)).trans
          (factorial_le_abs_ascPochhammer_of_le_neg (hdj N hN))
  choose K hK using hα_ub
  choose δ hδ_pos hδ using hβ_lb
  set M : ℕ := (∑ i : Fin p, K i) + q
  set C : ℝ := (∏ j : Fin q, δ j)⁻¹
  have hC_pos : 0 < C := inv_pos.mpr (Finset.prod_pos fun j _ ↦ hδ_pos j)
  have hmaj_tendsto : Tendsto (fun N : ℕ ↦
      C * (N + 1 : ℝ) ^ M * ‖z‖ ^ (2 * (N + 1)) /
        ((N.factorial : ℝ) ^ ((q : ℤ) - (p : ℤ) + 1))) atTop (𝓝 0) := by
    rcases hw with hpq | ⟨hpq, hz⟩
    · have hexp_ge : (1 : ℤ) ≤ (q : ℤ) - (p : ℤ) + 1 := by omega
      set R : ℝ := (2 : ℝ) ^ M * ‖z‖ ^ 2
      have hlim := (FloorSemiring.tendsto_pow_div_factorial_atTop R).const_mul (C * R)
      rw [mul_zero] at hlim
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
      · filter_upwards with N
        exact div_nonneg (by positivity)
          (zpow_pos (Nat.cast_pos.mpr (Nat.factorial_pos N) : (0 : ℝ) < N.factorial) _).le
      · filter_upwards with N
        have h2pow : (N + 1 : ℝ) ≤ (2 : ℝ) ^ (N + 1) := by
          exact_mod_cast (Nat.lt_two_pow_self (n := N + 1)).le
        have hMpow : (N + 1 : ℝ) ^ M ≤ ((2 : ℝ) ^ M) ^ (N + 1) :=
          (pow_le_pow_left₀ (by positivity) h2pow M).trans_eq (by rw [← pow_mul, mul_comm, pow_mul])
        have hzpow_ge : (N.factorial : ℝ) ≤ (N.factorial : ℝ) ^ ((q : ℤ) - (p : ℤ) + 1) := by
          simpa using zpow_le_zpow_right₀ (by exact_mod_cast Nat.factorial_pos N) hexp_ge
        have hnum_le : C * (N + 1 : ℝ) ^ M * ‖z‖ ^ (2 * (N + 1)) ≤ C * R * R ^ N := by
          rw [pow_mul ‖z‖ 2 (N + 1), mul_assoc]
          exact (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hMpow (by positivity)) hC_pos.le).trans_eq
              (by dsimp [R]; rw [← mul_pow, pow_succ']; ring)
        rw [← mul_div_assoc]
        exact (div_le_div_of_nonneg_left (by positivity) (by positivity) hzpow_ge).trans
          (div_le_div_of_nonneg_right hnum_le (by positivity))
    · subst hpq
      simp_rw [show (q : ℤ) - ((q + 1 : ℕ) : ℤ) + 1 = 0 by push_cast; ring, zpow_zero, div_one]
      have h0 := ((tendsto_pow_const_mul_const_pow_of_lt_one M (sq_nonneg ‖z‖)
        (by nlinarith [norm_nonneg z])).comp (tendsto_add_atTop_nat 1)).const_mul C
      rw [mul_zero] at h0
      exact h0.congr fun N ↦ by
        simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; rw [pow_mul]; ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmaj_tendsto
    (by filter_upwards with N; positivity) ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [normSq_truncFAnnihilationOp_sub_smul_truncHypergeomCoherentState z
    (fun i ↦ (hK i N hN).1) (fun j ↦ (hδ j N hN).1)]
  have hinv_le := inv_le_one_of_one_le₀ (one_le_truncHypergeomNorm (α N) (β N) N (sq_nonneg ‖z‖))
  have hfact_pos : (0 : ℝ) < (N.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos N)
  have hprod_α_le : ∏ i : Fin p, |(ascPochhammer ℝ N).eval (α N i)| ≤
      (N.factorial : ℝ) ^ p * (N + 1 : ℝ) ^ (∑ i : Fin p, K i) :=
    (by gcongr with i; exact (hK i N hN).2 :
      _ ≤ ∏ i : Fin p, ((N.factorial : ℝ) * (N + 1 : ℝ) ^ K i)).trans_eq
      (by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin,
        Finset.prod_pow_eq_pow_sum])
  have hprod_β_ge : (∏ j : Fin q, δ j) * (N.factorial : ℝ) ^ q / (N + 1 : ℝ) ^ q ≤
      ∏ j : Fin q, |(ascPochhammer ℝ N).eval (β N j)| := by
    rw [show (∏ j : Fin q, δ j) * (N.factorial : ℝ) ^ q / (N + 1 : ℝ) ^ q =
      ∏ j : Fin q, (δ j * (N.factorial : ℝ) / (N + 1 : ℝ)) by
        rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
          Finset.card_fin]]
    gcongr with j
    · exact fun i _ ↦ div_nonneg (mul_nonneg (hδ_pos i).le hfact_pos.le) (Nat.cast_add_one_pos N).le
    · exact (hδ j N hN).2
  have hrho_inv_le : (|truncHypergeomRho (α N) (β N) N|)⁻¹ ≤
      C * (N + 1 : ℝ) ^ M / ((N.factorial : ℝ) ^ ((q : ℤ) - (p : ℤ) + 1)) := by
    rw [abs_truncHypergeomRho_eq, inv_div]
    have hzpow : (N.factorial : ℝ) ^ ((q : ℤ) - (p : ℤ) + 1) =
        (N.factorial : ℝ) * (N.factorial : ℝ) ^ q / (N.factorial : ℝ) ^ p := by
      rw [show (q : ℤ) - (p : ℤ) + 1 = (1 + (q : ℤ)) - (p : ℤ) by ring,
        zpow_sub₀ hfact_pos.ne', zpow_add₀ hfact_pos.ne', zpow_one, zpow_natCast, zpow_natCast]
    have hpδ : 0 < ∏ j : Fin q, δ j := Finset.prod_pos fun j _ ↦ hδ_pos j
    refine (div_le_div₀ (by positivity) hprod_α_le (by positivity)
      (mul_le_mul_of_nonneg_left hprod_β_ge hfact_pos.le)).trans_eq ?_
    rw [hzpow]; dsimp [C, M]; rw [pow_add]
    have hpδ_ne := hpδ.ne'; have hf1 := hfact_pos.ne'; field_simp
  exact (mul_le_mul_of_nonneg_right hinv_le (div_nonneg (by positivity) (abs_nonneg _))).trans
    (by rw [one_mul, div_eq_mul_inv]; exact (mul_le_mul_of_nonneg_left hrho_inv_le
      (by positivity)).trans_eq (by ring))

/-- Pure negative-spin specialization of `tendsto_normSq_truncFAnnihilationOp_sub_smul_zero` for
$\alpha_N = (-N, \dots, -N)$ and $\beta_{N, j} \le -N$. -/
theorem tendsto_normSq_truncFAnnihilationOp_sub_smul_pure_neg_zero {p q : ℕ}
    {β : ℕ → Fin q → ℝ} {z : ℂ} (hβ : ∀ N, 1 ≤ N → ∀ j, β N j ≤ -(N : ℝ))
    (hw : p < q + 1 ∨ (p = q + 1 ∧ ‖z‖ < 1)) :
    Tendsto (fun N : ℕ ↦ ‖truncFAnnihilationOp
        (truncHypergeomDeformation (fun _ : Fin p ↦ -(N : ℝ)) (β N)) N
        (truncHypergeomCoherentState (fun _ : Fin p ↦ -(N : ℝ)) (β N) N z) -
      z • truncHypergeomCoherentState (fun _ : Fin p ↦ -(N : ℝ)) (β N) N z‖ ^ 2) atTop (𝓝 0) :=
  tendsto_normSq_truncFAnnihilationOp_sub_smul_zero
    (fun _ ↦ Or.inr ⟨0, le_rfl, fun _ ↦ by ring⟩) (fun j ↦ Or.inr fun N hN ↦ hβ N hN j) hw

private lemma pochhammer_four_eq (n : ℕ) :
    (ascPochhammer ℝ n).eval 4 = ((n + 1 : ℝ) * (n + 2) * (n + 3) / 6) * (n.factorial : ℝ) := by
  induction n with
  | zero => simp; norm_num
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ih, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    ring

private lemma cubic_le_eight_mul_three_pow (n : ℕ) :
    ((n + 1 : ℝ) * (n + 2) * (n + 3)) ≤ 8 * (3 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    cases k with
    | zero => norm_num
    | succ m =>
      have hm5 : ((m + 5 : ℝ)) ≤ 3 * (m + 2 : ℝ) := by linarith
      calc
        (((m + 1 + 1 : ℕ) : ℝ) + 1) * (((m + 1 + 1 : ℕ) : ℝ) + 2) *
            (((m + 1 + 1 : ℕ) : ℝ) + 3) = ((m + 3 : ℝ) * (m + 4)) * (m + 5) := by push_cast; ring
        _ ≤ ((m + 3 : ℝ) * (m + 4)) * (3 * (m + 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hm5 (by positivity)
        _ = 3 * (((m + 1 : ℕ) + 1 : ℝ) * ((m + 1 : ℕ) + 2) * ((m + 1 : ℕ) + 3)) := by
          push_cast; ring
        _ ≤ 3 * (8 * (3 : ℝ) ^ (m + 1)) := mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = 8 * (3 : ℝ) ^ (m + 1 + 1) := by rw [pow_succ]; ring

/-- All-large-$N$ sharpness counterexample to extending the pure-factorial bound
$\frac{|z|^{2(N+1)}}{(N!)^{q - p + 1}}$ to mixed positive/negative parameter tuples: for
$p = 1, q = 1, \alpha = (4), \beta = (-N)$ and $z = 1/2$, the inequality reverses strictly for
**every** $N \ge 2$. -/
theorem not_quasiBarut_pure_factorial_bound_shifted {N : ℕ} (hN : 2 ≤ N) :
    ‖(1 / 2 : ℂ)‖ ^ (2 * (N + 1)) / ((N.factorial : ℝ) ^ ((1 : ℤ) - (1 : ℤ) + 1)) <
      ‖truncFAnnihilationOp (truncHypergeomDeformation ![(4 : ℝ)] ![-(N : ℝ)]) N
          (truncHypergeomCoherentState ![(4 : ℝ)] ![-(N : ℝ)] N (1 / 2)) -
        (1 / 2 : ℂ) • truncHypergeomCoherentState ![(4 : ℝ)] ![-(N : ℝ)] N (1 / 2)‖ ^ 2 := by
  have hα_sh : ∀ i : Fin 1, ∀ m ∈ Finset.Icc 1 N, (![(4 : ℝ)] i) + (m : ℝ) - 1 ≠ 0 :=
    fun i m hm ↦ by
      rcases Subsingleton.elim i 0 with rfl; rw [Finset.mem_Icc] at hm
      have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm.1
      simp only [Matrix.cons_val_zero]; linarith
  have hβ_sh : ∀ j : Fin 1, ∀ m ∈ Finset.Icc 1 N, (![-(N : ℝ)] j) + (m : ℝ) - 1 ≠ 0 :=
    fun j m hm ↦ by
      rcases Subsingleton.elim j 0 with rfl; rw [Finset.mem_Icc] at hm
      have : (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast hm.2
      simp only [Matrix.cons_val_zero]; linarith
  rw [normSq_truncFAnnihilationOp_sub_smul_truncHypergeomCoherentState (1 / 2 : ℂ) hα_sh hβ_sh,
    show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
  simp only [sub_self, zero_add, zpow_one]
  have hnorm_pos := truncHypergeomNorm_pos ![(4 : ℝ)] ![-(N : ℝ)] N
    (by positivity : 0 ≤ (1 / 2 : ℝ) ^ 2)
  have hfact_pos : (0 : ℝ) < (N.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos N)
  have hrhoN_eq : |truncHypergeomRho ![(4 : ℝ)] ![-(N : ℝ)] N| =
      6 * (N.factorial : ℝ) / ((N + 1 : ℝ) * (N + 2) * (N + 3)) := by
    rw [abs_truncHypergeomRho_eq, Fin.prod_univ_one, Fin.prod_univ_one, Matrix.cons_val_zero,
      Matrix.cons_val_zero, abs_ascPochhammer_eval_neg_nat_eq le_rfl, Nat.sub_self,
      Nat.factorial_zero, Nat.cast_one, div_one, abs_of_pos (ascPochhammer_pos N 4 (by norm_num)),
      pochhammer_four_eq]
    have hfn := hfact_pos.ne'; field_simp
  have hrhoN_pos : 0 < |truncHypergeomRho ![(4 : ℝ)] ![-(N : ℝ)] N| := by rw [hrhoN_eq]; positivity
  have hrhoN_le : |truncHypergeomRho ![(4 : ℝ)] ![-(N : ℝ)] N| ≤ (N.factorial : ℝ) / 10 := by
    rw [hrhoN_eq]
    have hN_real : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have h12 : (12 : ℝ) ≤ (N + 1 : ℝ) * (N + 2) := by nlinarith
    exact (div_le_div_of_nonneg_left (by positivity) (by norm_num)
      (by nlinarith : (60 : ℝ) ≤ (N + 1 : ℝ) * (N + 2) * (N + 3))).trans_eq (by ring)
  have hnorm_le : truncHypergeomNorm ![(4 : ℝ)] ![-(N : ℝ)] N ((1 / 2 : ℝ) ^ 2) ≤ 16 / 3 := by
    rw [truncHypergeomNorm_def, show ((1 / 2 : ℝ) ^ 2) = 1 / 4 by norm_num]
    have hterm_le : ∀ n ∈ Finset.range (N + 1),
        (1 / 4 : ℝ) ^ n / |truncHypergeomRho ![(4 : ℝ)] ![-(N : ℝ)] n| ≤
          (4 / 3 : ℝ) * (3 / 4 : ℝ) ^ n := fun n hn ↦ by
      have hn_le : n ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
      rw [abs_truncHypergeomRho_eq, Fin.prod_univ_one, Fin.prod_univ_one, Matrix.cons_val_zero,
        Matrix.cons_val_zero, abs_ascPochhammer_eval_neg_nat_eq hn_le,
        abs_of_pos (ascPochhammer_pos n 4 (by norm_num)), pochhammer_four_eq]
      have hfn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      have hpoch_ge : 1 ≤ (N.factorial : ℝ) / ((N - n).factorial : ℝ) :=
        (one_le_div (Nat.cast_pos.mpr (Nat.factorial_pos _))).mpr
          (by exact_mod_cast Nat.factorial_le (Nat.sub_le N n))
      rw [show (1 / 4 : ℝ) ^ n /
          ((n.factorial : ℝ) * ((N.factorial : ℝ) / ((N - n).factorial : ℝ)) /
            (((n + 1 : ℝ) * (n + 2) * (n + 3) / 6) * (n.factorial : ℝ))) =
          ((1 / 4 : ℝ) ^ n * (((n + 1 : ℝ) * (n + 2) * (n + 3)) / 6)) /
            ((N.factorial : ℝ) / ((N - n).factorial : ℝ)) by field_simp]
      have hm8 : (1 / 4 : ℝ) ^ n * (((n + 1 : ℝ) * (n + 2) * (n + 3)) / 6) ≤
          (4 / 3 : ℝ) * (3 / 4 : ℝ) ^ n :=
        (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (cubic_le_eight_mul_three_pow n)
          (by norm_num)) (by positivity)).trans_eq
          (by rw [show (3 / 4 : ℝ) = (1 / 4) * 3 by norm_num, mul_pow]; ring)
      exact (div_le_div_of_nonneg_left (by positivity) zero_lt_one hpoch_ge).trans
        (by rw [div_one]; exact hm8)
    have hgeom : ∀ K : ℕ, ∑ n ∈ Finset.range K, (4 / 3 : ℝ) * (3 / 4 : ℝ) ^ n =
        (16 / 3 : ℝ) * (1 - (3 / 4 : ℝ) ^ K) := fun K ↦ by
      induction K with
      | zero => simp
      | succ k ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
    have hp0 : 0 ≤ (3 / 4 : ℝ) ^ (N + 1) := by positivity
    exact (Finset.sum_le_sum hterm_le).trans ((hgeom (N + 1)).le.trans (by linarith))
  have hprod_lt : |truncHypergeomRho ![(4 : ℝ)] ![-(N : ℝ)] N| *
      truncHypergeomNorm ![(4 : ℝ)] ![-(N : ℝ)] N ((1 / 2 : ℝ) ^ 2) < (N.factorial : ℝ) :=
    (mul_le_mul hrhoN_le hnorm_le hnorm_pos.le (by positivity)).trans_lt (by linarith)
  rw [inv_mul_eq_div, div_div]
  exact div_lt_div_of_pos_left (by positivity) (mul_pos hrhoN_pos hnorm_pos) hprod_lt

/-! ### 3. $SU(2)$ Barut--Girardello and Perelomov Coherent States -/

private lemma prod_sqrt_sub_eq {twoS n : ℕ} (hn : n ≤ twoS) :
    ∏ m ∈ Finset.Icc 1 n, Real.sqrt ((twoS : ℝ) - (m : ℝ) + 1) =
      Real.sqrt (twoS.choose n : ℝ) * Real.sqrt (n.factorial : ℝ) := by
  refine (sq_eq_sq₀ (Finset.prod_nonneg fun _ _ ↦ Real.sqrt_nonneg _) (by positivity)).mp ?_
  rw [← Finset.prod_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _),
    Real.sq_sqrt (Nat.cast_nonneg _)]
  have hprod : ∏ m ∈ Finset.Icc 1 n, (Real.sqrt ((twoS : ℝ) - (m : ℝ) + 1)) ^ 2 =
      |(ascPochhammer ℝ n).eval (-(twoS : ℝ))| := by
    induction n with
    | zero => simp
    | succ k ih =>
      have hk : k < twoS := Nat.lt_of_succ_le hn
      have hk_r : (k : ℝ) < (twoS : ℝ) := by exact_mod_cast hk
      have hneg : -(twoS : ℝ) + (k : ℝ) < 0 := by linarith
      have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.prod_insert (by simp), ih hk.le, ascPochhammer_succ_eval, abs_mul,
        Real.sq_sqrt (by push_cast; linarith), abs_of_neg hneg]
      push_cast; ring
  rw [hprod, abs_ascPochhammer_eval_neg_nat_eq hn]
  have hch : (twoS.choose n : ℝ) * (n.factorial : ℝ) * ((twoS - n).factorial : ℝ) =
      (twoS.factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hn
  have hfs : ((twoS - n).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [← hch]; field_simp

/-- Evaluation of `truncHypergeomDeformation` at $n + 1$ for $SU(2)$ Barut--Girardello parameters
($p = 0, q = 1, \beta = (-2s)$): $f(n + 1) = i \sqrt{2s - n}$ for $n < 2s$. -/
theorem truncHypergeomDeformation_su2BG_succ {twoS n : ℕ} (hn : n < twoS) :
    truncHypergeomDeformation (![] : Fin 0 → ℝ) ![-(twoS : ℝ)] (n + 1) =
      Complex.I * (Real.sqrt ((twoS - n : ℕ) : ℝ) : ℂ) := by
  have hr : truncHypergeomRatio (![] : Fin 0 → ℝ) ![-(twoS : ℝ)] (n + 1) =
      -((twoS - n : ℕ) : ℝ) := by
    rw [truncHypergeomRatio_def, ite_eq_right (Nat.succ_ne_zero n), Fin.prod_univ_one,
      Fin.prod_univ_zero, div_one, Matrix.cons_val_zero, Nat.cast_sub hn.le]
    push_cast; ring
  have hneg : truncHypergeomRatio (![] : Fin 0 → ℝ) ![-(twoS : ℝ)] (n + 1) < 0 := by
    rw [hr, neg_lt_zero]; exact_mod_cast Nat.sub_pos_of_lt hn
  rw [truncHypergeomDeformation_def, ite_eq_right (not_le.mpr hneg), hr, neg_neg]

/-- Action of the $SU(2)$ Barut--Girardello truncated annihilation operator ($p = 0, q = 1,
\beta = (-2s)$) on number kets:
$\hat{a}_f^{(2s)} |n + 1\rangle = i \sqrt{(n + 1)(2s - n)}\,|n\rangle$, coinciding with $i J_-$. -/
theorem truncFAnnihilationOp_su2BG_truncFockKet (twoS : ℕ) {n : ℕ} (hn : n < twoS) :
    truncFAnnihilationOp (truncHypergeomDeformation (![] : Fin 0 → ℝ) ![-(twoS : ℝ)]) twoS
        (truncFockKet twoS ⟨n + 1, by omega⟩) =
      (Complex.I * (Real.sqrt (((n + 1) * (twoS - n) : ℕ)) : ℂ)) •
        truncFockKet twoS ⟨n, by omega⟩ := by
  rw [truncFAnnihilationOp_truncFockKet, dite_eq_right (Nat.succ_ne_zero n)]
  simp only [Nat.add_sub_cancel, truncHypergeomDeformation_su2BG_succ hn]
  congr 1; rw [Nat.cast_mul, Real.sqrt_mul (by positivity), Complex.ofReal_mul]; ring

/-- The $SU(2)$ Barut--Girardello truncated coherent state $|z; \cdot, -2s\rangle_{2s}$ in
`TruncatedFockSpace twoS`. -/
def su2BGCoherentState (twoS : ℕ) (z : ℂ) : TruncatedFockSpace twoS :=
  truncHypergeomCoherentState (![] : Fin 0 → ℝ) ![-(twoS : ℝ)] twoS z

/-- Unfolding identity for `su2BGCoherentState`. -/
theorem su2BGCoherentState_def (twoS : ℕ) (z : ℂ) :
    su2BGCoherentState twoS z =
      truncHypergeomCoherentState (![] : Fin 0 → ℝ) ![-(twoS : ℝ)] twoS z := rfl

private lemma deformedFactorial_su2BG_eq {twoS n : ℕ} (hn : n ≤ twoS) :
    deformedFactorial (truncHypergeomDeformation (![] : Fin 0 → ℝ) ![-(twoS : ℝ)]) n =
      Complex.I ^ n *
        ((Real.sqrt (twoS.choose n : ℝ) : ℂ) * (Real.sqrt (n.factorial : ℝ) : ℂ)) := by
  rw [deformedFactorial_def]
  have hfac : ∀ m ∈ Finset.Icc 1 n,
      truncHypergeomDeformation (![] : Fin 0 → ℝ) ![-(twoS : ℝ)] m =
        Complex.I * (Real.sqrt ((twoS : ℝ) - (m : ℝ) + 1) : ℂ) := fun m hm ↦ by
    rcases Finset.mem_Icc.mp hm with ⟨hm1, hmn⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm1
    have hk : k < twoS := Nat.lt_of_succ_le (hmn.trans hn)
    rw [truncHypergeomDeformation_su2BG_succ hk, Nat.cast_sub hk.le]; push_cast; ring_nf
  rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc,
    Nat.add_sub_cancel, ← Complex.ofReal_prod, prod_sqrt_sub_eq hn, Complex.ofReal_mul]

/-- Exact binomial coordinate expansion of `su2BGCoherentState`, featuring $(-i z)^n$ from
$1 / i^n = (-i)^n$. -/
theorem su2BGCoherentState_apply (twoS : ℕ) (z : ℂ) (n : Fin (twoS + 1)) :
    su2BGCoherentState twoS z n =
      ((Real.sqrt (truncHypergeomNorm (![] : Fin 0 → ℝ) ![-(twoS : ℝ)] twoS (‖z‖ ^ 2)))⁻¹ : ℂ) *
        (((Real.sqrt (twoS.choose (n : ℕ)))⁻¹ : ℂ) *
          ((-Complex.I * z) ^ (n : ℕ) / ((n : ℕ).factorial : ℂ))) := by
  have hn_le := Nat.lt_succ_iff.mp n.isLt
  have hα : ∀ i : Fin 0, ∀ m ∈ Finset.Icc 1 twoS, (![] i : ℝ) + (m : ℝ) - 1 ≠ 0 :=
    fun i ↦ Fin.elim0 i
  rw [su2BGCoherentState_def, truncHypergeomCoherentState_apply _ _ twoS z hα,
    deformedFactorial_su2BG_eq hn_le]
  congr 1
  have hsq : (Real.sqrt ((n : ℕ).factorial : ℝ) : ℂ) *
      (Complex.I ^ (n : ℕ) *
        ((Real.sqrt (twoS.choose (n : ℕ) : ℝ) : ℂ) * (Real.sqrt ((n : ℕ).factorial : ℝ) : ℂ))) =
      Complex.I ^ (n : ℕ) * (Real.sqrt (twoS.choose (n : ℕ) : ℝ) : ℂ) *
        (((n : ℕ).factorial : ℂ)) := by
    calc
      _ = Complex.I ^ (n : ℕ) * (Real.sqrt (twoS.choose (n : ℕ) : ℝ) : ℂ) *
          ((Real.sqrt ((n : ℕ).factorial : ℝ) * Real.sqrt ((n : ℕ).factorial : ℝ) : ℝ) : ℂ) := by
        push_cast; ring
      _ = _ := by rw [Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
  rw [hsq]
  have hchoose_ne : (Real.sqrt (twoS.choose (n : ℕ) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (Nat.choose_pos hn_le)))
  have hfact_ne : (((n : ℕ).factorial : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hI_ne : Complex.I ^ (n : ℕ) ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
  have hIz : Complex.I ^ (n : ℕ) * (-(Complex.I * z)) ^ (n : ℕ) = z ^ (n : ℕ) := by
    rw [← mul_pow, show Complex.I * -(Complex.I * z) = z by
      calc Complex.I * -(Complex.I * z) = -(Complex.I * Complex.I) * z := by ring
      _ = z := by simp]
  field_simp; exact hIz.symm

/-- Vector obtained by replacing $(-i z)^n$ in `su2BGCoherentState` with the literal $(+i z)^n$
sign. -/
def su2BGPlusSignState (twoS : ℕ) (z : ℂ) : TruncatedFockSpace twoS :=
  WithLp.toLp 2 fun n : Fin (twoS + 1) ↦
    ((Real.sqrt (truncHypergeomNorm (![] : Fin 0 → ℝ) ![-(twoS : ℝ)] twoS (‖z‖ ^ 2)))⁻¹ : ℂ) *
      (((Real.sqrt (twoS.choose (n : ℕ)))⁻¹ : ℂ) *
        ((Complex.I * z) ^ (n : ℕ) / ((n : ℕ).factorial : ℂ)))

/-- Unfolding identity for `su2BGPlusSignState`. -/
theorem su2BGPlusSignState_def (twoS : ℕ) (z : ℂ) :
    su2BGPlusSignState twoS z =
      WithLp.toLp 2 fun n : Fin (twoS + 1) ↦
        ((Real.sqrt (truncHypergeomNorm (![] : Fin 0 → ℝ) ![-(twoS : ℝ)] twoS (‖z‖ ^ 2)))⁻¹ : ℂ) *
          (((Real.sqrt (twoS.choose (n : ℕ)))⁻¹ : ℂ) *
            ((Complex.I * z) ^ (n : ℕ) / ((n : ℕ).factorial : ℂ))) := rfl

/-- Counterexample at spin $s = 1/2$ (`twoS = 1`, $z = 1$): replacing $(-i z)^n$ by $(+i z)^n$
yields residual norm-squared $5 / 2 > 1 = |z|^{2(N+1)} / (N!)^2$, violating the quasi-eigenstate
bound. -/
theorem normSq_su2BGPlusSignState_spin_half_eq_five_halves :
    ‖truncFAnnihilationOp (truncHypergeomDeformation (![] : Fin 0 → ℝ) ![(-1 : ℝ)]) 1
        (su2BGPlusSignState 1 1) - (1 : ℂ) • su2BGPlusSignState 1 1‖ ^ 2 = 5 / 2 ∧
      (1 : ℝ) <
        ‖truncFAnnihilationOp (truncHypergeomDeformation (![] : Fin 0 → ℝ) ![(-1 : ℝ)]) 1
          (su2BGPlusSignState 1 1) - (1 : ℂ) • su2BGPlusSignState 1 1‖ ^ 2 := by
  have hnorm_val : truncHypergeomNorm (![] : Fin 0 → ℝ) ![(-1 : ℝ)] 1 (‖(1 : ℂ)‖ ^ 2) = 2 := by
    rw [truncHypergeomNorm_def, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [norm_one, one_pow, truncHypergeomRho_zero, abs_one, div_one,
      abs_truncHypergeomRho_eq, Nat.factorial_one, Nat.cast_one, one_mul, Fin.prod_univ_one,
      Fin.prod_univ_zero, Matrix.cons_val_zero, ascPochhammer_one, Polynomial.eval_X, abs_neg]
    norm_num
  have hf1 : truncHypergeomDeformation (![] : Fin 0 → ℝ) ![(-1 : ℝ)] 1 = Complex.I := by
    simpa using truncHypergeomDeformation_su2BG_succ (twoS := 1) (n := 0) Nat.zero_lt_one
  have heq : ‖truncFAnnihilationOp (truncHypergeomDeformation (![] : Fin 0 → ℝ) ![(-1 : ℝ)]) 1
      (su2BGPlusSignState 1 1) - (1 : ℂ) • su2BGPlusSignState 1 1‖ ^ 2 = 5 / 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp only [PiLp.sub_apply, one_smul]
    change ‖((Real.sqrt ((0 : ℕ) + 1) : ℂ) *
        truncHypergeomDeformation (![] : Fin 0 → ℝ) ![(-1 : ℝ)] 1 *
          su2BGPlusSignState 1 1 1) - su2BGPlusSignState 1 1 0‖ ^ 2 +
      ‖(0 : ℂ) - su2BGPlusSignState 1 1 1‖ ^ 2 = 5 / 2
    simp only [su2BGPlusSignState_def, hnorm_val, hf1, Fin.val_zero, Fin.val_one, Nat.choose_self,
      Nat.choose_zero_right, Nat.cast_zero, zero_add, Nat.cast_one, Real.sqrt_one,
      Complex.ofReal_one, inv_one, one_mul, pow_zero, pow_one, mul_one, Nat.factorial_zero,
      Nat.factorial_one, div_one]
    have h0 : Complex.I * ((Real.sqrt 2 : ℂ)⁻¹ * Complex.I) - (Real.sqrt 2 : ℂ)⁻¹ =
        (-2 : ℂ) * (Real.sqrt 2 : ℂ)⁻¹ := by
      calc Complex.I * ((Real.sqrt 2 : ℂ)⁻¹ * Complex.I) - (Real.sqrt 2 : ℂ)⁻¹
          = (Complex.I * Complex.I) * (Real.sqrt 2 : ℂ)⁻¹ - (Real.sqrt 2 : ℂ)⁻¹ := by ring
        _ = (-2 : ℂ) * (Real.sqrt 2 : ℂ)⁻¹ := by simp; ring
    rw [h0, zero_sub, norm_neg, norm_mul, norm_mul, norm_inv, Complex.norm_real, Complex.norm_I,
      mul_one, show ‖(-2 : ℂ)‖ = 2 by norm_num, Real.norm_of_nonneg (Real.sqrt_nonneg 2),
      mul_pow, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  exact ⟨heq, by linarith⟩

/-- Closed-form $SU(2)$ Perelomov Bergman kernel $\mathcal{N}(r) = (1 + r^2)^{2s}$. -/
def su2PerelomovNorm (twoS : ℕ) (r : ℝ) : ℝ := (1 + r ^ 2) ^ twoS

/-- Unfolding identity for `su2PerelomovNorm`. -/
theorem su2PerelomovNorm_def (twoS : ℕ) (r : ℝ) :
    su2PerelomovNorm twoS r = (1 + r ^ 2) ^ twoS := rfl

/-- Binomial theorem evaluation of `truncHypergeomNorm` for $SU(2)$ Perelomov parameters
($p = 1, q = 0, \alpha = (-2s)$): ${}_1 F_0(-2s, \cdot; -x)_{2s} = (1 + x)^{2s}$. -/
theorem truncHypergeomNorm_su2Perelomov_eq (twoS : ℕ) (x : ℝ) :
    truncHypergeomNorm ![-(twoS : ℝ)] (![] : Fin 0 → ℝ) twoS x = (1 + x) ^ twoS := by
  rw [truncHypergeomNorm_def, add_comm 1 x, add_pow]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hn_le : n ≤ twoS := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
  rw [one_pow, mul_one, abs_truncHypergeomRho_eq, Fin.prod_univ_zero, Fin.prod_univ_one, mul_one,
    Matrix.cons_val_zero, abs_ascPochhammer_eval_neg_nat_eq hn_le]
  have hchoose : (twoS.choose n : ℝ) * (n.factorial : ℝ) * ((twoS - n).factorial : ℝ) =
      (twoS.factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hn_le
  have hfn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfs : ((twoS - n).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hft : (twoS.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [← hchoose]; field_simp

/-- Agreement of `truncHypergeomNorm` at $|z|^2$ with `su2PerelomovNorm`. -/
theorem su2PerelomovNorm_eq_truncHypergeomNorm (twoS : ℕ) (z : ℂ) :
    truncHypergeomNorm ![-(twoS : ℝ)] (![] : Fin 0 → ℝ) twoS (‖z‖ ^ 2) =
      su2PerelomovNorm twoS ‖z‖ :=
  truncHypergeomNorm_su2Perelomov_eq twoS (‖z‖ ^ 2)

/-- The $SU(2)$ Perelomov deformation function $f(n) = -i / \sqrt{2s - n + 1}$ for $n \ge 1$
and $f(0) = 1$, selecting the $-i$ square-root branch of $1 / (-2s + n - 1)$. -/
def su2PerelomovDeformation (twoS : ℕ) (n : ℕ) : ℂ :=
  if n = 0 then 1 else -Complex.I / (Real.sqrt ((twoS : ℝ) - (n : ℝ) + 1) : ℂ)

/-- Unfolding identity for `su2PerelomovDeformation`. -/
theorem su2PerelomovDeformation_def (twoS : ℕ) (n : ℕ) :
    su2PerelomovDeformation twoS n =
      if n = 0 then 1 else -Complex.I / (Real.sqrt ((twoS : ℝ) - (n : ℝ) + 1) : ℂ) := rfl

/-- Ladder action of `truncFAnnihilationOp (su2PerelomovDeformation twoS) twoS` on number kets:
$\hat{a}_f^{(2s)} |n + 1\rangle = -i \sqrt{\frac{n + 1}{2s - n}}\,|n\rangle$ for $0 \le n < 2s$. -/
theorem truncFAnnihilationOp_su2Perelomov_truncFockKet (twoS : ℕ) {n : ℕ} (hn : n < twoS) :
    truncFAnnihilationOp (su2PerelomovDeformation twoS) twoS
        (truncFockKet twoS ⟨n + 1, by omega⟩) =
      (-Complex.I * (Real.sqrt (((n + 1 : ℝ) / ((twoS : ℝ) - (n : ℝ)))) : ℂ)) •
        truncFockKet twoS ⟨n, by omega⟩ := by
  rw [truncFAnnihilationOp_truncFockKet, dite_eq_right (Nat.succ_ne_zero n)]
  simp only [Nat.add_sub_cancel, su2PerelomovDeformation_def, ite_eq_right (Nat.succ_ne_zero n)]
  congr 1
  have hpos : (0 : ℝ) < (twoS : ℝ) - (n : ℝ) := sub_pos.mpr (by exact_mod_cast hn)
  have hne : (Real.sqrt ((twoS : ℝ) - (n : ℝ)) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hpos)
  rw [show (twoS : ℝ) - ((n + 1 : ℕ) : ℝ) + 1 = (twoS : ℝ) - (n : ℝ) by push_cast; ring,
    Real.sqrt_div (by positivity), Complex.ofReal_div, Nat.cast_add, Nat.cast_one]
  field_simp

/-- The $SU(2)$ Perelomov coherent state $|z; -2s, \cdot\rangle_{2s}$ in `TruncatedFockSpace twoS`.
-/
def su2PerelomovCoherentState (twoS : ℕ) (z : ℂ) : TruncatedFockSpace twoS :=
  truncNonlinearCoherentState (su2PerelomovDeformation twoS) twoS z

/-- Unfolding identity for `su2PerelomovCoherentState`. -/
theorem su2PerelomovCoherentState_def (twoS : ℕ) (z : ℂ) :
    su2PerelomovCoherentState twoS z =
      truncNonlinearCoherentState (su2PerelomovDeformation twoS) twoS z := rfl

private lemma deformedFactorial_su2Perelomov_eq {twoS n : ℕ} (hn : n ≤ twoS) :
    deformedFactorial (su2PerelomovDeformation twoS) n =
      (-Complex.I) ^ n /
        ((Real.sqrt (twoS.choose n : ℝ) : ℂ) * (Real.sqrt (n.factorial : ℝ) : ℂ)) := by
  rw [deformedFactorial_def]
  have hfac : ∀ m ∈ Finset.Icc 1 n, su2PerelomovDeformation twoS m =
      -Complex.I / (Real.sqrt ((twoS : ℝ) - (m : ℝ) + 1) : ℂ) := fun m hm ↦ by
    rw [su2PerelomovDeformation_def, ite_eq_right (by rw [Finset.mem_Icc] at hm; omega)]
  rw [Finset.prod_congr rfl hfac, Finset.prod_div_distrib, Finset.prod_const, Nat.card_Icc,
    Nat.add_sub_cancel, ← Complex.ofReal_prod, prod_sqrt_sub_eq hn, Complex.ofReal_mul]

private lemma truncNonlinearNorm_su2Perelomov_eq (twoS : ℕ) (z : ℂ) :
    truncNonlinearNorm (su2PerelomovDeformation twoS) twoS ‖z‖ = (1 + ‖z‖ ^ 2) ^ twoS := by
  rw [truncNonlinearNorm_def, add_comm 1 (‖z‖ ^ 2), add_pow]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hn_le := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
  rw [one_pow, mul_one, deformedFactorial_su2Perelomov_eq hn_le, norm_div, norm_pow, norm_neg,
    Complex.norm_I, one_pow, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _),
    div_pow, mul_pow, one_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _),
    pow_mul]
  have hch : (0 : ℝ) < (twoS.choose n : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hn_le)
  have hfn : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hcne := hch.ne'; have hfne := hfn.ne'; field_simp

/-- Closed-form binomial coordinate formula for `su2PerelomovCoherentState`:
$(1 + |z|^2)^{-s} \sqrt{\binom{2s}{n}}\,(i z)^n$. -/
theorem su2PerelomovCoherentState_apply (twoS : ℕ) (z : ℂ) (n : Fin (twoS + 1)) :
    su2PerelomovCoherentState twoS z n =
      (((1 + ‖z‖ ^ 2) ^ (-(twoS : ℝ) / 2) : ℝ) : ℂ) *
        ((Real.sqrt (twoS.choose (n : ℕ)) : ℂ) * (Complex.I * z) ^ (n : ℕ)) := by
  have hn_le := Nat.lt_succ_iff.mp n.isLt
  rw [su2PerelomovCoherentState_def, truncNonlinearCoherentState_apply,
    truncNonlinearNorm_su2Perelomov_eq, deformedFactorial_su2Perelomov_eq hn_le]
  have h1pos : 0 < 1 + ‖z‖ ^ 2 := by positivity
  have hrpow : (Real.sqrt ((1 + ‖z‖ ^ 2) ^ twoS))⁻¹ = (1 + ‖z‖ ^ 2) ^ (-(twoS : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (1 + ‖z‖ ^ 2) twoS,
      ← Real.rpow_mul h1pos.le, ← Real.rpow_neg h1pos.le]
    congr 1; ring
  rw [← Complex.ofReal_inv, hrpow]; congr 1
  have hfn_ne : (Real.sqrt ((n : ℕ).factorial : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (Nat.factorial_pos _)))
  have hch_ne : (Real.sqrt (twoS.choose (n : ℕ) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (Nat.choose_pos hn_le)))
  have hnegI_ne : (-Complex.I) ^ (n : ℕ) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr Complex.I_ne_zero)
  have hIz : (-Complex.I) ^ (n : ℕ) * (Complex.I * z) ^ (n : ℕ) = z ^ (n : ℕ) := by
    rw [← mul_pow, ← mul_assoc, show -Complex.I * Complex.I = 1 by simp, one_mul]
  field_simp; exact hIz.symm

end Papers.arxiv_1910_08180
end
