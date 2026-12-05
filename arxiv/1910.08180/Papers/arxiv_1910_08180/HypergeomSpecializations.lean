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

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.RingTheory.Binomial
public import Papers.arxiv_1910_08180.NonlinearOscillator
public import Papers.arxiv_1910_08180.TruncatedCoherentStates
public import TauCeti.Analysis.SpecialFunctions.BesselI

import Mathlib.Analysis.Analytic.Binomial

/-!
# Hypergeometric Coherent-State Specializations and Coherent States on the Circle

This module formalizes the specializations of generalized hypergeometric coherent states in
Section II.A, Subsections II.A.1--II.A.3, Table I, and Appendix A of Arjika--Calixto--Guerrero
(`arXiv:1910.08180v1`) under standard Lean axioms.

## Main declarations

* `hypergeomCanonicalCreationTerm`, `hasSum_hypergeomCoherentState_canonicalCreation_iff`:
  canonical creation-series terms of ${}_p F_q(\alpha, \beta; z \hat{a}^\dagger)|0\rangle$ and
  exact criterion for agreement with $|z; \alpha, \beta\rangle$.
* `su11BGAnnihilationOp`, `bgSU11_genHypergeomReal_eq_besselI`,
  `perelomovSU11_coherentState_apply`: $SU(1,1)$ Barut--Girardello and Perelomov coherent states.
* `susskindGlogowerV`, `susskindGlogowerVStar`, `dualSG_genHypergeomReal_eq_besselI_zero`:
  Susskind--Glogower phase operators and dual $I_0$-normalized coherent states.
* `not_summable_inverseBosonic_of_ne_zero`, `fHamiltonian_hydrogenLike_eigenvalue`: inverse
  bosonic divergence, dual inverse bosonic states, and hydrogen-like energy spectrum.
* `CircleHilbertSpace`, `circlePhaseU`, `circleNumberOp`, `peggBarnettState`: $E(2)$ circle
  algebra, non-normalizability of circle phase states, and Pegg--Barnett states.

## Source correspondence

* Section II.A, Eq. (7): `hypergeomCanonicalCreationTerm`,
  `hasSum_hypergeomCoherentState_canonicalCreation`,
  `hasSum_hypergeomCoherentState_canonicalCreation_iff`.
* Subsections II.A.1--II.A.3 (Eqs. 13--18) & Table I: `su11BGAnnihilationOp`,
  `bgSU11_genHypergeomReal_eq_besselI`, `bgSU11_coherentState_apply`,
  `perelomovSU11_genHypergeomReal_eq`, `perelomovSU11_coherentState_apply`, `susskindGlogowerV`,
  `susskindGlogowerVStar`, `dualSG_genHypergeomReal_eq_besselI_zero`,
  `canonical_coherentState_apply`, `not_summable_inverseBosonic_of_ne_zero`,
  `dualInverseBosonic_coherentState_apply`, `fHamiltonian_hydrogenLike_eigenvalue`.
* Appendix A (Eqs. A1--A2): `CircleHilbertSpace`, `circlePhaseU`, `circleNumberOp`,
  `not_memℓp_circlePhaseSeries`, `peggBarnettState`, `orthonormal_peggBarnettState`,
  `peggBarnettState_resolution_of_identity`.

## Formalization notes

* Section II.A, Eq. (7) (`arXiv:1910.08180v1`): ${}_p F_q(\alpha, \beta; z \hat{a}^\dagger)
  |0\rangle$ agrees with $|z; \alpha, \beta\rangle$ iff $\prod_i (\alpha_i)_n =
  \prod_j (\beta_j)_n$ for all $n$ (`hasSum_hypergeomCoherentState_canonicalCreation_iff`;
  counterexample at $\alpha = (2), z = 1/2$ in `hypergeomCanonicalCreationTerm_perelomov_two_ne`).
* Subsection II.A.3 heading (`arXiv:1910.08180v1`): $p = 3, q = 0, \alpha = (1, 2, 2)$ yields
  $n|f(n)|^2 = 1/(n+1)^2$ (`hydrogenLike_header_params_eigenvalue_ne`), whereas body parameters
  $p = 2, q = 1, \alpha = (2, 2), \beta = (3)$ yield $\omega(1 - 1/(n+1)^2)$
  (`fHamiltonian_hydrogenLike_eigenvalue`).
* Table I row 7 (`arXiv:1910.08180v1`): the state formula prints an extra $z^n$ factor
  $\frac{z^n}{(n!)^{3/2}}\,z^n |n\rangle$; the true coordinate is $\frac{z^n}{(n!)^{3/2}}$
  (`dualInverseBosonic_coherentState_apply`, counterexample
  `dualInverseBosonic_tableI_extra_zn_ne`).
-/

public section
noncomputable section

namespace Papers.arxiv_1910_08180

open Filter Finset
open scoped Topology ComplexConjugate BigOperators InnerProductSpace Real

private lemma pos_empty : ∀ i : Fin 0, 0 < (![] : Fin 0 → ℝ) i := fun i ↦ Fin.elim0 i
private lemma pos_singleton {a : ℝ} (ha : 0 < a) : ∀ i : Fin 1, 0 < (![a] i) :=
  fun i ↦ by fin_cases i; simpa using ha

private lemma ascPochhammer_eval_one_eq_factorial (n : ℕ) :
    (ascPochhammer ℝ n).eval 1 = (n.factorial : ℝ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ih, Nat.factorial_succ, Nat.cast_mul, mul_comm]; push_cast; ring

private lemma linearPMap_apply_eq_of_eq {E : Type*} [AddCommGroup E] [Module ℂ E]
    {S T : E →ₗ.[ℂ] E} (h : S = T) (x : E) (hxS : x ∈ S.domain) (hxT : x ∈ T.domain) :
    S ⟨x, hxS⟩ = T ⟨x, hxT⟩ := by cases h; rfl

private lemma lp_norm_le_of_tsum_le {ι : Type*} {v w : lp (fun _ : ι ↦ ℂ) 2}
    (h : ∑' i, ‖v i‖ ^ (2 : ENNReal).toReal ≤ ∑' i, ‖w i‖ ^ (2 : ENNReal).toReal) : ‖v‖ ≤ ‖w‖ := by
  have hp2 : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  rw [← lp.norm_rpow_eq_tsum hp2, ← lp.norm_rpow_eq_tsum hp2] at h
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h; nlinarith [norm_nonneg v, norm_nonneg w]

private lemma lp_norm_eq_of_tsum_eq {ι : Type*} {v w : lp (fun _ : ι ↦ ℂ) 2}
    (h : ∑' i, ‖v i‖ ^ (2 : ENNReal).toReal = ∑' i, ‖w i‖ ^ (2 : ENNReal).toReal) : ‖v‖ = ‖w‖ :=
  le_antisymm (lp_norm_le_of_tsum_le h.le) (lp_norm_le_of_tsum_le h.ge)

/-! ### 1. Canonical Creation Hypergeometric Series vs. Dual Exponential Creation Series -/

/-- Vacuum ket membership in the domain of $(\hat{a}^\dagger)^n$. -/
theorem vacuum_mem_pMapPow_canonicalCreationOp (n : ℕ) :
    fockKet 0 ∈ (pMapPow canonicalCreationOp n).domain := by
  rw [canonicalCreationOp_def]; exact fockKet_mem_pMapPow_fCreationOp_domain (fun _ ↦ 1) n 0

/-- The $n$-th term $\frac{(\alpha)_n}{(\beta)_n} \frac{z^n}{n!} (\hat{a}^\dagger)^n |0\rangle$ of
${}_p F_q(\alpha, \beta; z \hat{a}^\dagger)|0\rangle$. -/
def hypergeomCanonicalCreationTerm {p q : ℕ} (α : Fin p → ℝ) (β : Fin q → ℝ) (z : ℂ) (n : ℕ) :
    BosonicFockSpace :=
  (((∏ i, (ascPochhammer ℝ n).eval (α i)) / (∏ j, (ascPochhammer ℝ n).eval (β j)) : ℝ) : ℂ) •
    ((n.factorial : ℂ)⁻¹ • (z ^ n • pMapPow canonicalCreationOp n
      ⟨fockKet 0, vacuum_mem_pMapPow_canonicalCreationOp n⟩))

theorem hypergeomCanonicalCreationTerm_def {p q : ℕ} (α : Fin p → ℝ) (β : Fin q → ℝ) (z : ℂ)
    (n : ℕ) : hypergeomCanonicalCreationTerm α β z n =
      (((∏ i, (ascPochhammer ℝ n).eval (α i)) / (∏ j, (ascPochhammer ℝ n).eval (β j)) : ℝ) : ℂ) •
        ((n.factorial : ℂ)⁻¹ • (z ^ n • pMapPow canonicalCreationOp n
          ⟨fockKet 0, vacuum_mem_pMapPow_canonicalCreationOp n⟩)) := by rfl

/-- Fock-ket form $\frac{(\alpha)_n}{(\beta)_n \sqrt{n!}} z^n |n\rangle$ of the canonical creation
series term. -/
theorem hypergeomCanonicalCreationTerm_eq_fockKet {p q : ℕ} (α : Fin p → ℝ) (β : Fin q → ℝ)
    (z : ℂ) (n : ℕ) : hypergeomCanonicalCreationTerm α β z n =
      ((((∏ i, (ascPochhammer ℝ n).eval (α i)) /
          ((∏ j, (ascPochhammer ℝ n).eval (β j)) * Real.sqrt n.factorial) : ℝ) : ℂ) * z ^ n) •
        fockKet n := by
  have h := pMapPow_fCreationOp_fockKet_zero (fun _ ↦ 1) n
  simp only [deformedFactorial_const_one, map_one, mul_one] at h
  rw [hypergeomCanonicalCreationTerm_def, linearPMap_apply_eq_of_eq
    (congrArg (fun T ↦ pMapPow T n) canonicalCreationOp_def) _ _
    (fockKet_mem_pMapPow_fCreationOp_domain (fun _ ↦ 1) n 0), h, smul_smul, smul_smul, smul_smul]
  congr 1; have hne : (Real.sqrt (n.factorial : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (Nat.factorial_pos n)))
  rw [show (n.factorial : ℂ) = (Real.sqrt n.factorial : ℂ) * (Real.sqrt n.factorial : ℂ) by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]]
  push_cast; field_simp

@[simp, grind =] theorem hypergeomCanonicalCreationTerm_apply {p q : ℕ} (α : Fin p → ℝ)
    (β : Fin q → ℝ) (z : ℂ) (n m : ℕ) : hypergeomCanonicalCreationTerm α β z n m = if m = n then
      (((∏ i, (ascPochhammer ℝ n).eval (α i)) /
          ((∏ j, (ascPochhammer ℝ n).eval (β j)) * Real.sqrt n.factorial) : ℝ) : ℂ) * z ^ n
      else 0 := by
  rw [hypergeomCanonicalCreationTerm_eq_fockKet, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    fockKet_apply]; split_ifs <;> simp

/-- When $\prod_i (\alpha_i)_n = \prod_j (\beta_j)_n$ for all $n$, the normalized canonical
creation series sums to `hypergeomCoherentState`. -/
theorem hasSum_hypergeomCoherentState_canonicalCreation {p q : ℕ} {α : Fin p → ℝ} {β : Fin q → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j)
    (hprod : ∀ n : ℕ, ∏ i, (ascPochhammer ℝ n).eval (α i) =
      ∏ j, (ascPochhammer ℝ n).eval (β j)) (z : ℂ) :
    HasSum (fun n : ℕ ↦ ((Real.sqrt (genHypergeomReal α β (‖z‖ ^ 2)))⁻¹ : ℂ) •
        hypergeomCanonicalCreationTerm α β z n) (hypergeomCoherentState α β z) := by
  have hB : ∀ n : ℕ, ∏ j, (ascPochhammer ℝ n).eval (β j) ≠ 0 := fun n ↦
    (Finset.prod_pos fun j _ ↦ ascPochhammer_pos n (β j) (hβ j)).ne'
  have hrho : ∀ n : ℕ, hypergeomRho α β n = n.factorial := fun n ↦ by
    rw [hypergeomRho_def, hprod n, mul_div_cancel_right₀ _ (hB n)]
  have hsum : Summable (fun n : ℕ ↦ (‖z‖ ^ 2) ^ n / hypergeomRho α β n) := by
    simp_rw [hrho]; exact Real.summable_pow_div_factorial (‖z‖ ^ 2)
  refine (hasSum_fockKet (hypergeomCoherentState α β z)).congr_fun fun n ↦ ?_
  rw [hypergeomCanonicalCreationTerm_eq_fockKet, smul_smul,
    hypergeomCoherentState_apply hα hβ hsum n, hprod n, hrho n, div_mul_eq_div_div,
    div_self (hB n), one_div, Complex.ofReal_inv, div_eq_mul_inv]; congr 1; ring

/-- For $z \ne 0$ in the convergence domain, the normalized canonical creation series sums to
`hypergeomCoherentState α β z` iff $\prod_i (\alpha_i)_n = \prod_j (\beta_j)_n$ for all $n$. -/
theorem hasSum_hypergeomCoherentState_canonicalCreation_iff {p q : ℕ} {α : Fin p → ℝ}
    {β : Fin q → ℝ} {z : ℂ} (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j) (hz : z ≠ 0)
    (hsum : Summable (fun n : ℕ ↦ (‖z‖ ^ 2) ^ n / hypergeomRho α β n)) :
    HasSum (fun n : ℕ ↦ ((Real.sqrt (genHypergeomReal α β (‖z‖ ^ 2)))⁻¹ : ℂ) •
        hypergeomCanonicalCreationTerm α β z n) (hypergeomCoherentState α β z) ↔
      ∀ n : ℕ, ∏ i, (ascPochhammer ℝ n).eval (α i) = ∏ j, (ascPochhammer ℝ n).eval (β j) := by
  refine ⟨fun h m ↦ ?_, fun hprod ↦ hasSum_hypergeomCoherentState_canonicalCreation hα hβ hprod z⟩
  have heq := ((innerSL ℂ (fockKet m)).hasSum h).tsum_eq
  simp only [coe_innerSL_apply, inner_fockKet_left, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    hypergeomCanonicalCreationTerm_apply] at heq
  rw [tsum_eq_single m (fun n hnm ↦ by simp [hnm.symm]), ite_eq_left rfl,
    hypergeomCoherentState_apply hα hβ hsum m] at heq
  have hF_ne : ((Real.sqrt (genHypergeomReal α β (‖z‖ ^ 2)))⁻¹ : ℂ) ≠ 0 :=
    inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr
      (genHypergeomReal_pos (sq_nonneg _) hα hβ hsum)))
  have heq' : (((∏ i, (ascPochhammer ℝ m).eval (α i)) /
      ((∏ j, (ascPochhammer ℝ m).eval (β j)) * Real.sqrt m.factorial) : ℝ) : ℂ) =
      (((Real.sqrt (hypergeomRho α β m))⁻¹ : ℝ) : ℂ) := by
    rw [Complex.ofReal_inv]
    rw [div_eq_mul_inv (z ^ m)] at heq
    apply mul_right_cancel₀ (pow_ne_zero m hz)
    apply mul_left_cancel₀ hF_ne
    linear_combination heq
  set A : ℝ := ∏ i, (ascPochhammer ℝ m).eval (α i)
  set B : ℝ := ∏ j, (ascPochhammer ℝ m).eval (β j)
  have hA : 0 < A := Finset.prod_pos fun i _ ↦ ascPochhammer_pos m (α i) (hα i)
  have hB : 0 < B := Finset.prod_pos fun j _ ↦ ascPochhammer_pos m (β j) (hβ j)
  have hF : 0 < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hsq := congrArg (· ^ 2) (Complex.ofReal_injective heq')
  rw [div_pow, mul_pow, inv_pow, Real.sq_sqrt hF.le, Real.sq_sqrt (hypergeomRho_pos hα hβ m).le,
    hypergeomRho_def, inv_div] at hsq
  have hcross := (div_eq_div_iff (mul_pos (sq_pos_of_pos hB) hF).ne' (mul_pos hF hB).ne').mp hsq
  have hfac : (A * B * (m.factorial : ℝ)) * (A - B) = 0 := by linear_combination hcross
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (mul_pos (mul_pos hA hB) hF).ne')

/-- Counterexample at $p = 1, q = 0, \alpha = (2), z = 1/2$: the $n = 1$ canonical creation-series
amplitude is $2 z = 1$, whereas the unnormalized Fock amplitude is $\sqrt{2}\,z \ne 1$. -/
theorem hypergeomCanonicalCreationTerm_perelomov_two_ne :
    hypergeomCanonicalCreationTerm ![(2 : ℝ)] ![] (1 / 2 : ℂ) 1 1 = 1 ∧
      ((1 / 2 : ℂ) ^ 1 / (Real.sqrt (hypergeomRho ![(2 : ℝ)] ![] 1) : ℂ)) =
        (Real.sqrt 2 : ℂ) * (1 / 2 : ℂ) ∧
      hypergeomCanonicalCreationTerm ![(2 : ℝ)] ![] (1 / 2 : ℂ) 1 1 ≠
        ((1 / 2 : ℂ) ^ 1 / (Real.sqrt (hypergeomRho ![(2 : ℝ)] ![] 1) : ℂ)) := by
  have hp : (ascPochhammer ℝ 1).eval (2 : ℝ) = 2 := by rw [ascPochhammer_one, Polynomial.eval_X]
  have hterm : hypergeomCanonicalCreationTerm ![(2 : ℝ)] ![] (1 / 2 : ℂ) 1 1 = 1 := by
    rw [hypergeomCanonicalCreationTerm_apply]
    simp only [↓reduceIte, Fin.prod_univ_one, Fin.isValue, Matrix.cons_val_zero,
      Fin.prod_univ_zero, hp, Nat.factorial_one, Nat.cast_one, Real.sqrt_one, mul_one]; norm_num
  have hfock : ((1 / 2 : ℂ) ^ 1 / (Real.sqrt (hypergeomRho ![(2 : ℝ)] ![] 1) : ℂ)) =
      (Real.sqrt 2 : ℂ) * (1 / 2 : ℂ) := by
    rw [show hypergeomRho ![(2 : ℝ)] ![] 1 = (2 : ℝ)⁻¹ by
      rw [hypergeomRho_singleton_empty, hp]; norm_num, Real.sqrt_inv, pow_one, Complex.ofReal_inv,
      div_inv_eq_mul, mul_comm]
  refine ⟨hterm, hfock, fun heq ↦ ?_⟩; rw [hterm, hfock] at heq
  have hsq := congrArg (· ^ 2) (Complex.ofReal_injective
    (show ((2 : ℝ) : ℂ) = (Real.sqrt 2 : ℂ) by push_cast; linear_combination 2 * heq))
  rw [Real.sq_sqrt (by norm_num)] at hsq; norm_num at hsq

/-! ### 2. $SU(1,1)$ Barut--Girardello and Perelomov Coherent States -/

private lemma ascPochhammer_div_factorial_eq_choose (a : ℝ) (n : ℕ) :
    (ascPochhammer ℝ n).eval a / (n.factorial : ℝ) = Ring.choose (a + n - 1) n := by
  rw [← Ring.multichoose_eq, div_eq_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)),
    mul_comm, ← nsmul_eq_mul, Ring.factorial_nsmul_multichoose_eq_ascPochhammer,
    Polynomial.ascPochhammer_smeval_eq_eval]

/-- The $SU(1,1)$ Barut--Girardello lowering operator $K_- = \hat{a}_f$ for $\beta = (2s)$. -/
def su11BGAnnihilationOp (s : ℝ) : BosonicFockSpace →ₗ.[ℂ] BosonicFockSpace :=
  fAnnihilationOp (fun n ↦ (hypergeomDeformation ![] ![2 * s] n : ℂ))
theorem su11BGAnnihilationOp_def (s : ℝ) : su11BGAnnihilationOp s =
    fAnnihilationOp (fun n ↦ (hypergeomDeformation ![] ![2 * s] n : ℂ)) := by rfl
theorem fockKet_mem_su11BGAnnihilationOp_domain (s : ℝ) (n : ℕ) :
    fockKet n ∈ (su11BGAnnihilationOp s).domain := by
  rw [su11BGAnnihilationOp_def]; exact fockKet_mem_fAnnihilationOp_domain _ n
@[simp] theorem su11BGAnnihilationOp_fockKet_zero (s : ℝ) :
    su11BGAnnihilationOp s ⟨fockKet 0, fockKet_mem_su11BGAnnihilationOp_domain s 0⟩ = 0 := by
  rw [linearPMap_apply_eq_of_eq (su11BGAnnihilationOp_def s) _ _
    (fockKet_mem_fAnnihilationOp_domain _ 0), fAnnihilationOp_fockKet_zero]

/-- Ladder action $K_- |n + 1\rangle = \sqrt{(n + 1)(2s + n)}\,|n\rangle$. -/
theorem su11BGAnnihilationOp_fockKet_succ (s : ℝ) (n : ℕ) :
    su11BGAnnihilationOp s ⟨fockKet (n + 1), fockKet_mem_su11BGAnnihilationOp_domain s (n + 1)⟩ =
      (Real.sqrt (((n : ℝ) + 1) * (2 * s + n)) : ℂ) • fockKet n := by
  rw [linearPMap_apply_eq_of_eq (su11BGAnnihilationOp_def s) _ _
      (fockKet_mem_fAnnihilationOp_domain _ (n + 1)), fAnnihilationOp_fockKet_succ,
    hypergeomDeformation_succ]
  simp only [Fin.prod_univ_one, Fin.isValue, Matrix.cons_val_zero, Fin.prod_univ_zero, div_one]
  rw [← Complex.ofReal_mul, ← Real.sqrt_mul (by positivity)]

/-- Entire planar convergence of the Barut--Girardello $SU(1,1)$ normalization series ($s > 0$). -/
theorem summable_bgSU11_norm {s : ℝ} (hs : 0 < s) (z : ℂ) :
    Summable (fun n : ℕ ↦ (‖z‖ ^ 2) ^ n / hypergeomRho ![] ![2 * s] n) := by
  have hw := summable_norm_pow_div_hypergeomRho (w := ((‖z‖ ^ 2 : ℝ) : ℂ)) pos_empty
    (pos_singleton (mul_pos zero_lt_two hs)) (Or.inl (by omega))
  simpa [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)] using hw

/-- Modified Bessel identity ${}_0 F_1(\cdot; 2s; |z|^2) = \Gamma(2s)\,|z|^{1 - 2s}\,
I_{2s - 1}(2|z|)$ for $s > 0$ and $z \ne 0$. -/
theorem bgSU11_genHypergeomReal_eq_besselI {s : ℝ} (hs : 0 < s) {z : ℂ} (hz : z ≠ 0) :
    genHypergeomReal ![] ![2 * s] (‖z‖ ^ 2) =
      Real.Gamma (2 * s) * ‖z‖ ^ (1 - 2 * s) * Real.besselI (2 * s - 1) (2 * ‖z‖) := by
  have h2z : 0 < 2 * ‖z‖ := by positivity [norm_pos_iff.mpr hz]
  have hre := congrArg Complex.re (genHypergeomSeries_ofReal ![] ![2 * s] (‖z‖ ^ 2) ▸
    genHypergeomSeries_eq_prod_gamma_mul_regularizedHGFun (α := (![] : Fin 0 → ℝ))
      (pos_singleton (mul_pos zero_lt_two hs)) ((‖z‖ ^ 2 : ℝ) : ℂ))
  have hm0 : (Finset.univ.val.map fun i : Fin 0 ↦ ((![] : Fin 0 → ℝ) i : ℂ)) = 0 := rfl
  have hm1 : (Finset.univ.val.map fun j : Fin 1 ↦ (![2 * s] j : ℂ)) = {((2 * s : ℝ) : ℂ)} := rfl
  rw [Complex.ofReal_re, Fin.prod_univ_one, Matrix.cons_val_zero, Complex.Gamma_ofReal,
    Complex.re_ofReal_mul, hm0, hm1] at hre
  rw [hre, show (‖z‖ ^ 2 : ℝ) = (2 * ‖z‖) ^ 2 / 4 by ring,
    Real.regularizedHGFun_zero_singleton_ofReal_re_eq_rpow_mul_besselI (2 * s) h2z,
    show 2 * ‖z‖ / 2 = ‖z‖ by ring, mul_assoc]

/-- Generalized binomial Fock coordinates of the Barut--Girardello $SU(1,1)$ coherent state. -/
theorem bgSU11_coherentState_apply {s : ℝ} (hs : 0 < s) (z : ℂ) (n : ℕ) :
    hypergeomCoherentState ![] ![2 * s] z n =
      ((Real.sqrt (genHypergeomReal ![] ![2 * s] (‖z‖ ^ 2)))⁻¹ : ℂ) *
        (z ^ n / ((n.factorial : ℂ) * (Real.sqrt (Ring.choose (2 * s + n - 1) n) : ℂ))) := by
  rw [hypergeomCoherentState_apply pos_empty (pos_singleton (mul_pos zero_lt_two hs))
      (summable_bgSU11_norm hs z) n, hypergeomRho_empty_singleton]
  have hfn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [show (n.factorial : ℝ) * (ascPochhammer ℝ n).eval (2 * s) =
      (n.factorial : ℝ) ^ 2 * Ring.choose (2 * s + n - 1) n by
    rw [← ascPochhammer_div_factorial_eq_choose]; field_simp,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _),
    Complex.ofReal_mul, Complex.ofReal_natCast]

/-- Binomial-series identity ${}_1 F_0(2s, \cdot; x) = (1 - x)^{-2s}$ for $0 \le x < 1$. -/
theorem perelomovSU11_genHypergeomReal_eq (s : ℝ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    genHypergeomReal ![2 * s] ![] x = (1 - x) ^ (-2 * s) := by
  have hx_ball : x ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ENNReal.ofReal_lt_one,
      Real.norm_eq_abs, abs_lt]; exact ⟨by linarith, hx1⟩
  have hfps := (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero (2 * s)).hasSum hx_ball
  rw [zero_add, one_div, ← Real.rpow_neg (by linarith : 0 ≤ 1 - x),
    show -(2 * s) = -2 * s by ring] at hfps
  rw [genHypergeomReal_def]; refine (hfps.congr_fun fun n ↦ ?_).tsum_eq
  rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, hypergeomRho_singleton_empty,
    ← ascPochhammer_div_factorial_eq_choose, div_div_eq_mul_div]; ring

/-- Closed-form Fock coordinates $(1 - |z|^2)^s \sqrt{\frac{(2s)_n}{n!}}\,z^n$ of the Perelomov
$SU(1,1)$ coherent state for $|z| < 1$. -/
theorem perelomovSU11_coherentState_apply {s : ℝ} (hs : 0 < s) {z : ℂ} (hz : ‖z‖ < 1) (n : ℕ) :
    hypergeomCoherentState ![2 * s] ![] z n = (((1 - ‖z‖ ^ 2) ^ s : ℝ) : ℂ) *
      (Real.sqrt ((ascPochhammer ℝ n).eval (2 * s) / n.factorial) : ℂ) * z ^ n := by
  have hsq_lt : ‖z‖ ^ 2 < 1 := (sq_lt_one_iff₀ (norm_nonneg z)).mpr hz
  have h1m : 0 < 1 - ‖z‖ ^ 2 := by linarith
  rw [hypergeomCoherentState_apply_of_mem (pos_singleton (mul_pos zero_lt_two hs)) pos_empty
      (Or.inr ⟨rfl, hz⟩) n, perelomovSU11_genHypergeomReal_eq s (sq_nonneg _) hsq_lt,
    hypergeomRho_singleton_empty]
  have hr : (1 - ‖z‖ ^ 2) ^ (-2 * s) = ((1 - ‖z‖ ^ 2) ^ (-s)) ^ 2 := by
    rw [← Real.rpow_natCast ((1 - ‖z‖ ^ 2) ^ (-s)) 2, ← Real.rpow_mul h1m.le]
    congr 1; norm_num; ring
  rw [← Complex.ofReal_inv, hr, Real.sqrt_sq (Real.rpow_pos_of_pos h1m _).le,
    ← Real.rpow_neg h1m.le, neg_neg, div_eq_mul_inv, ← Complex.ofReal_inv, ← Real.sqrt_inv,
    inv_div]; ring

/-- For $s > 1/2$, the Perelomov $SU(1,1)$ annihilation operator differs from $K_-$. -/
theorem perelomovSU11_annihilationOp_ne_su11BGAnnihilationOp {s : ℝ} (hs : 1 / 2 < s) :
    fAnnihilationOp (fun n ↦ (hypergeomDeformation ![2 * s] ![] n : ℂ)) ≠
      su11BGAnnihilationOp s := fun hEq ↦ by
  have h1 := linearPMap_apply_eq_of_eq hEq (fockKet 1)
    (fockKet_mem_fAnnihilationOp_domain _ 1) (fockKet_mem_su11BGAnnihilationOp_domain s 1)
  rw [fAnnihilationOp_fockKet_succ, su11BGAnnihilationOp_fockKet_succ s 0] at h1
  have h0 := congrArg (fun ψ : BosonicFockSpace ↦ (ψ 0).re) h1
  simp only [Nat.cast_zero, zero_add, one_mul, add_zero, hypergeomDeformation_succ,
    Fin.prod_univ_zero, Fin.prod_univ_one, Fin.isValue, Matrix.cons_val_zero, one_div,
    Real.sqrt_one, Complex.ofReal_one, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, fockKet_apply,
    ↓reduceIte, mul_one, Complex.ofReal_re, Real.sqrt_inv] at h0
  have hmul := congrArg (· * Real.sqrt (2 * s)) h0
  rw [inv_mul_cancel₀ (Real.sqrt_pos.mpr (by linarith)).ne',
    Real.mul_self_sqrt (by linarith)] at hmul; linarith

/-! ### 3. Susskind--Glogower Phase Operators and Dual Susskind--Glogower Coherent States -/

private lemma memℓp_shift_succ (ψ : BosonicFockSpace) : Memℓp (fun n : ℕ ↦ ψ (n + 1)) 2 := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)]
  exact ((lp.memℓp ψ).summable (by norm_num)).comp_injective (add_left_injective 1)

private lemma memℓp_shift_pred (ψ : BosonicFockSpace) :
    Memℓp (fun n : ℕ ↦ if n = 0 then (0 : ℂ) else ψ (n - 1)) 2 := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal), ← summable_nat_add_iff 1]
  convert (lp.memℓp ψ).summable (by norm_num : 0 < (2 : ENNReal).toReal) using 1; ext n; simp

private lemma norm_shift_pred_eq (ψ : BosonicFockSpace) :
    ‖(⟨fun n ↦ if n = 0 then 0 else ψ (n - 1), memℓp_shift_pred ψ⟩ : BosonicFockSpace)‖ = ‖ψ‖ := by
  let v : BosonicFockSpace := ⟨fun n ↦ if n = 0 then 0 else ψ (n - 1), memℓp_shift_pred ψ⟩
  refine lp_norm_eq_of_tsum_eq (((lp.memℓp v).summable (by norm_num)).tsum_eq_zero_add.trans ?_)
  have hv0 : ‖v 0‖ ^ (2 : ENNReal).toReal = 0 := by
    change ‖(0 : ℂ)‖ ^ (2 : ENNReal).toReal = 0; simp
  rw [hv0, zero_add]; rfl

/-- Bounded Susskind--Glogower lowering operator $\hat{V}$ with $(\hat{V}\psi)_n = \psi_{n+1}$. -/
def susskindGlogowerV : BosonicFockSpace →L[ℂ] BosonicFockSpace :=
  LinearMap.mkContinuous
    { toFun := fun ψ ↦ ⟨fun n ↦ ψ (n + 1), memℓp_shift_succ ψ⟩
      map_add' := fun _ _ ↦ by ext; rfl
      map_smul' := fun _ _ ↦ by ext; rfl } 1 fun ψ ↦ by
    rw [one_mul]; refine lp_norm_le_of_tsum_le ?_
    rw [((lp.memℓp ψ).summable (by norm_num : 0 < (2 : ENNReal).toReal)).tsum_eq_zero_add]
    exact le_add_of_nonneg_left (by positivity)
theorem susskindGlogowerV_def (ψ : BosonicFockSpace) :
    (susskindGlogowerV ψ : ℕ → ℂ) = fun n ↦ ψ (n + 1) := by rfl
@[simp, grind =] theorem susskindGlogowerV_apply (ψ : BosonicFockSpace) (n : ℕ) :
    susskindGlogowerV ψ n = ψ (n + 1) := by rfl
@[simp] theorem susskindGlogowerV_fockKet_zero : susskindGlogowerV (fockKet 0) = 0 := by ext; simp
@[simp] theorem susskindGlogowerV_fockKet_succ (n : ℕ) :
    susskindGlogowerV (fockKet (n + 1)) = fockKet n := by ext; simp

/-- Bounded Susskind--Glogower raising operator $\hat{V}^\dagger$ with
$\hat{V}^\dagger |n\rangle = |n + 1\rangle$. -/
def susskindGlogowerVStar : BosonicFockSpace →L[ℂ] BosonicFockSpace :=
  LinearMap.mkContinuous
    { toFun := fun ψ ↦ ⟨fun n ↦ if n = 0 then 0 else ψ (n - 1), memℓp_shift_pred ψ⟩
      map_add' := fun _ _ ↦ by ext (_ | _); · exact (add_zero 0).symm
                               · rfl
      map_smul' := fun c _ ↦ by ext (_ | _); · exact (mul_zero c).symm
                                · rfl }
    1 fun ψ ↦ by rw [one_mul]; exact (norm_shift_pred_eq ψ).le
theorem susskindGlogowerVStar_def (ψ : BosonicFockSpace) :
    (susskindGlogowerVStar ψ : ℕ → ℂ) = fun n ↦ if n = 0 then 0 else ψ (n - 1) := by rfl
@[simp, grind =] theorem susskindGlogowerVStar_apply_zero (ψ : BosonicFockSpace) :
    susskindGlogowerVStar ψ 0 = 0 := by rfl
@[simp, grind =] theorem susskindGlogowerVStar_apply_succ (ψ : BosonicFockSpace) (n : ℕ) :
    susskindGlogowerVStar ψ (n + 1) = ψ n := by rfl
@[simp] theorem susskindGlogowerVStar_fockKet (n : ℕ) :
    susskindGlogowerVStar (fockKet n) = fockKet (n + 1) := by ext m; cases m <;> simp

/-- Deformation $f(n) = 1 / \sqrt{n}$ ($n \ge 1$) for $p = 1, q = 0, \alpha = (1)$. -/
theorem hypergeomDeformation_susskindGlogower {n : ℕ} (hn : 1 ≤ n) :
    hypergeomDeformation ![(1 : ℝ)] ![] n = 1 / Real.sqrt n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; rw [hypergeomDeformation_succ]
  simp only [Fin.prod_univ_zero, Fin.prod_univ_one, Fin.isValue, Matrix.cons_val_zero,
    Real.sqrt_div zero_le_one, Real.sqrt_one, Nat.cast_add, Nat.cast_one]; ring_nf

/-- For $\alpha = (1)$, `fAnnihilationOp` has domain `⊤` and equals `susskindGlogowerV`. -/
theorem fAnnihilationOp_susskindGlogower_eq :
    fAnnihilationOp (fun n ↦ (hypergeomDeformation ![(1 : ℝ)] ![] n : ℂ)) =
      susskindGlogowerV.toLinearMap.toPMap ⊤ := by
  have hc : ∀ n : ℕ, (Real.sqrt (n + 1) : ℂ) *
      (hypergeomDeformation ![(1 : ℝ)] ![] (n + 1) : ℂ) = 1 := fun n ↦ by
    rw [hypergeomDeformation_susskindGlogower (Nat.le_add_left 1 n), Nat.cast_add, Nat.cast_one,
      one_div, Complex.ofReal_inv, mul_inv_cancel₀]
    exact Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by positivity))
  have hf : ∀ ψ : BosonicFockSpace, (fun n : ℕ ↦ (Real.sqrt (n + 1) : ℂ) *
      (hypergeomDeformation ![(1 : ℝ)] ![] (n + 1) : ℂ) * ψ (n + 1)) =
      fun n : ℕ ↦ ψ (n + 1) := fun ψ ↦ by ext n; rw [hc n, one_mul]
  refine LinearPMap.ext ?_ ?_
  · ext ψ
    rw [mem_fAnnihilationOp_domain_iff, hf ψ]
    exact ⟨fun _ ↦ Submodule.mem_top, fun _ ↦ memℓp_shift_succ ψ⟩
  · intro ψ h₁ _
    ext n
    rw [fAnnihilationOp_apply_coe _ ψ h₁ n, hc n, one_mul]
    rfl

/-- For $\alpha = (1)$, `fCreationOp` has domain `⊤` and equals `susskindGlogowerVStar`. -/
theorem fCreationOp_susskindGlogower_eq :
    fCreationOp (fun n ↦ (hypergeomDeformation ![(1 : ℝ)] ![] n : ℂ)) =
      susskindGlogowerVStar.toLinearMap.toPMap ⊤ := by
  have hc : ∀ n : ℕ, n ≠ 0 → (Real.sqrt n : ℂ) *
      starRingEnd ℂ (hypergeomDeformation ![(1 : ℝ)] ![] n : ℂ) = 1 := fun n hn ↦ by
    rw [Complex.conj_ofReal, hypergeomDeformation_susskindGlogower (Nat.one_le_iff_ne_zero.mpr hn),
      one_div, Complex.ofReal_inv, mul_inv_cancel₀]
    exact Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr
      (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)))
  have hf : ∀ ψ : BosonicFockSpace, (fun n : ℕ ↦ if n = 0 then (0 : ℂ) else
      (Real.sqrt n : ℂ) * starRingEnd ℂ (hypergeomDeformation ![(1 : ℝ)] ![] n : ℂ) * ψ (n - 1)) =
      fun n : ℕ ↦ if n = 0 then 0 else ψ (n - 1) := fun ψ ↦ by
    ext n; by_cases hn : n = 0
    · simp [hn]
    · rw [ite_eq_right_iff.mpr fun h ↦ (hn h).elim, ite_eq_right_iff.mpr fun h ↦ (hn h).elim,
        hc n hn, one_mul]
  refine LinearPMap.ext ?_ ?_
  · ext ψ
    rw [mem_fCreationOp_domain_iff, hf ψ]
    exact ⟨fun _ ↦ Submodule.mem_top, fun _ ↦ memℓp_shift_pred ψ⟩
  · intro ψ h₁ _
    ext n
    rw [fCreationOp_apply_coe _ ψ h₁ n, congrFun (hf ψ) n]
    cases n <;> rfl

/-- Bounded Hilbert-space adjoint identity $\hat{V}^* = \hat{V}^\dagger$. -/
@[simp] theorem adjoint_susskindGlogowerV :
    ContinuousLinearMap.adjoint susskindGlogowerV = susskindGlogowerVStar := by
  refine ContinuousLinearMap.ext fun ψ ↦ ext_inner_left ℂ fun φ ↦ ?_
  have hs : Summable (fun n : ℕ ↦ ⟪φ n, (susskindGlogowerVStar ψ) n⟫_ℂ) :=
    lp.summable_inner φ (susskindGlogowerVStar ψ)
  rw [ContinuousLinearMap.adjoint_inner_right, lp.inner_eq_tsum, lp.inner_eq_tsum,
    hs.tsum_eq_zero_add]
  simp only [susskindGlogowerVStar_apply_zero, inner_zero_right, zero_add,
    susskindGlogowerVStar_apply_succ, susskindGlogowerV_apply]

/-- Co-isometry relation $\hat{V}\hat{V}^\dagger = 1$. -/
@[simp] theorem susskindGlogowerV_comp_star :
    susskindGlogowerV.comp susskindGlogowerVStar = ContinuousLinearMap.id ℂ BosonicFockSpace :=
  ContinuousLinearMap.ext fun ψ ↦ by ext n; simp

/-- Initial projection relation $\hat{V}^\dagger \hat{V}\psi = \psi - \langle 0 | \psi\rangle
|0\rangle$. -/
theorem susskindGlogowerVStar_comp (ψ : BosonicFockSpace) :
    (susskindGlogowerVStar.comp susskindGlogowerV) ψ = ψ - ⟪fockKet 0, ψ⟫_ℂ • fockKet 0 := by
  ext n; rw [ContinuousLinearMap.comp_apply, lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul,
    Pi.smul_apply, smul_eq_mul, inner_fockKet_left, fockKet_apply]; cases n <;> simp

/-- Isometry property $\|\hat{V}^\dagger \psi\| = \|\psi\|$ of `susskindGlogowerVStar`. -/
@[simp] theorem norm_susskindGlogowerVStar (ψ : BosonicFockSpace) :
    ‖susskindGlogowerVStar ψ‖ = ‖ψ‖ := norm_shift_pred_eq ψ

/-- Non-unitarity of `susskindGlogowerV`: $\hat{V}$ is not injective since $\hat{V}|0\rangle = 0$.
-/
theorem not_injective_susskindGlogowerV : ¬ Function.Injective susskindGlogowerV := fun hinj ↦
  fockKet_ne_zero 0 (hinj (by simp : susskindGlogowerV (fockKet 0) = susskindGlogowerV 0))

/-- Commutation relation $[\hat{V}, \hat{V}^\dagger]\psi = \langle 0 | \psi\rangle |0\rangle$. -/
theorem susskindGlogower_commutator (ψ : BosonicFockSpace) :
    (susskindGlogowerV.comp susskindGlogowerVStar -
        susskindGlogowerVStar.comp susskindGlogowerV) ψ = ⟪fockKet 0, ψ⟫_ℂ • fockKet 0 := by
  rw [FunLike.coe_sub, Pi.sub_apply, susskindGlogowerV_comp_star, ContinuousLinearMap.id_apply,
    susskindGlogowerVStar_comp, sub_sub_cancel]

/-- Geometric normalization factor $\mathcal{N}_f(|z|) = (1 - x)^{-1}$ on $0 \le x < 1$. -/
theorem susskindGlogower_genHypergeomReal_eq {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    genHypergeomReal ![(1 : ℝ)] ![] x = (1 - x)⁻¹ := by
  have h := perelomovSU11_genHypergeomReal_eq (1 / 2) hx0 hx1
  norm_num at h; rwa [Real.rpow_neg_one] at h

/-- Fock coordinates $\langle n | z; 1, \cdot\rangle = \sqrt{1 - |z|^2}\,z^n$ for $|z| < 1$. -/
theorem susskindGlogower_coherentState_apply {z : ℂ} (hz : ‖z‖ < 1) (n : ℕ) :
    hypergeomCoherentState ![(1 : ℝ)] ![] z n = (Real.sqrt (1 - ‖z‖ ^ 2) : ℂ) * z ^ n := by
  have h := perelomovSU11_coherentState_apply (s := 1 / 2) (by norm_num) hz n
  have hfn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rwa [show (2 * (1 / 2 : ℝ)) = 1 by norm_num, ascPochhammer_eval_one_eq_factorial n, div_self hfn,
    Real.sqrt_one, Complex.ofReal_one, mul_one, ← Real.sqrt_eq_rpow] at h

/-- Exact eigenstate equation $\hat{V}|z; 1, \cdot\rangle = z |z; 1, \cdot\rangle$ for $|z| < 1$. -/
theorem susskindGlogowerV_coherentState {z : ℂ} (hz : ‖z‖ < 1) :
    susskindGlogowerV (hypergeomCoherentState ![(1 : ℝ)] ![] z) =
      z • hypergeomCoherentState ![(1 : ℝ)] ![] z := by
  ext n; rw [susskindGlogowerV_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    susskindGlogower_coherentState_apply hz (n + 1), susskindGlogower_coherentState_apply hz n,
    pow_succ]; ring

/-- Deformation $f(n) = \sqrt{n}$ ($n \ge 1$) for dual Susskind--Glogower ($\beta = (1)$). -/
theorem hypergeomDeformation_dualSG {n : ℕ} (hn : 1 ≤ n) :
    hypergeomDeformation ![] ![(1 : ℝ)] n = Real.sqrt n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; rw [hypergeomDeformation_succ]; simp [add_comm]

/-- Ladder action $\hat{a}_f |n + 1\rangle = (n + 1)|n\rangle$ for dual Susskind--Glogower. -/
theorem fAnnihilationOp_dualSG_fockKet_succ (n : ℕ) :
    fAnnihilationOp (fun m ↦ (hypergeomDeformation ![] ![(1 : ℝ)] m : ℂ))
        ⟨fockKet (n + 1), fockKet_mem_fAnnihilationOp_domain _ (n + 1)⟩ =
      ((n + 1 : ℕ) : ℂ) • fockKet n := by
  rw [fAnnihilationOp_fockKet_succ, hypergeomDeformation_dualSG (Nat.le_add_left 1 n),
    Nat.cast_add, Nat.cast_one, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
  push_cast; rfl

/-- Moment sequence ${}_0\rho_1(\cdot; 1; n) = (n!)^2$ of the dual Susskind--Glogower state. -/
theorem hypergeomRho_dualSG (n : ℕ) : hypergeomRho ![] ![(1 : ℝ)] n = (n.factorial : ℝ) ^ 2 := by
  rw [hypergeomRho_empty_singleton, ascPochhammer_eval_one_eq_factorial, sq]

/-- Entire convergence of the dual Susskind--Glogower normalization series on $\mathbb{C}$. -/
theorem summable_dualSG_norm (z : ℂ) :
    Summable (fun n : ℕ ↦ (‖z‖ ^ 2) ^ n / hypergeomRho ![] ![(1 : ℝ)] n) := by
  simpa only [show (2 * (1 / 2 : ℝ)) = 1 by norm_num] using
    summable_bgSU11_norm (s := 1 / 2) (by norm_num) z

/-- Modified Bessel normalization ${}_0 F_1(\cdot; 1; |z|^2) = I_0(2|z|)$ on $\mathbb{C}$. -/
theorem dualSG_genHypergeomReal_eq_besselI_zero (z : ℂ) :
    genHypergeomReal ![] ![(1 : ℝ)] (‖z‖ ^ 2) = Real.besselI 0 (2 * ‖z‖) := by
  rw [genHypergeomReal_def]
  have hc : HasSum (fun n : ℕ ↦ (‖z‖ ^ 2) ^ n / hypergeomRho ![] ![(1 : ℝ)] n)
      (Real.besselI 0 (2 * ‖z‖)) := by
    simpa only [Nat.cast_zero] using (Real.hasSum_besselI_natCast 0 (2 * ‖z‖)).congr_fun fun n ↦ by
      rw [hypergeomRho_dualSG]; simp only [add_zero, pow_mul, sq]; congr 1; ring
  exact hc.tsum_eq

/-- Fock coordinates $I_0(2|z|)^{-1/2} z^n / n!$ of the dual Susskind--Glogower coherent state. -/
theorem dualSG_coherentState_apply (z : ℂ) (n : ℕ) :
    hypergeomCoherentState ![] ![(1 : ℝ)] z n =
      ((Real.sqrt (Real.besselI 0 (2 * ‖z‖)))⁻¹ : ℂ) * (z ^ n / (n.factorial : ℂ)) := by
  rw [hypergeomCoherentState_apply pos_empty (pos_singleton zero_lt_one)
      (summable_dualSG_norm z) n, dualSG_genHypergeomReal_eq_besselI_zero,
    hypergeomRho_dualSG, Real.sqrt_sq (Nat.cast_nonneg _), Complex.ofReal_natCast]

/-! ### 4. Inverse Bosonic Operators, Dual States, and Hydrogen-Like Spectrum -/

/-- Deformation $f(n) = 1 / n$ ($n \ge 1$) for inverse bosonic parameters $\alpha = (1, 1)$. -/
theorem hypergeomDeformation_inverseBosonic {n : ℕ} (hn : 1 ≤ n) :
    hypergeomDeformation ![(1 : ℝ), 1] ![] n = 1 / (n : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; rw [hypergeomDeformation_succ]
  simp only [Fin.prod_univ_zero, Fin.prod_univ_two, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Nat.cast_add, Nat.cast_one]
  rw [Real.sqrt_div zero_le_one, Real.sqrt_one, ← sq, Real.sqrt_sq (by positivity)]; ring

/-- Ladder action $\hat{a}_f |n + 1\rangle = \frac{1}{\sqrt{n + 1}} |n\rangle$ for inverse bosonic
parameters. -/
theorem fAnnihilationOp_inverseBosonic_fockKet_succ (n : ℕ) :
    fAnnihilationOp (fun m ↦ (hypergeomDeformation ![(1 : ℝ), 1] ![] m : ℂ))
        ⟨fockKet (n + 1), fockKet_mem_fAnnihilationOp_domain _ (n + 1)⟩ =
      (1 / (Real.sqrt (n + 1) : ℂ)) • fockKet n := by
  rw [fAnnihilationOp_fockKet_succ, hypergeomDeformation_inverseBosonic (Nat.le_add_left 1 n)]
  congr 1; have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [Nat.cast_add, Nat.cast_one, ← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_div]
  congr 1
  calc Real.sqrt ((n : ℝ) + 1) * (1 / ((n : ℝ) + 1))
    _ = Real.sqrt ((n : ℝ) + 1) / (Real.sqrt ((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1)) := by
        rw [Real.mul_self_sqrt hpos.le, mul_one_div]
    _ = 1 / Real.sqrt ((n : ℝ) + 1) := by
        have hne : Real.sqrt ((n : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
        field_simp

/-- Moment sequence ${}_2\rho_0((1, 1), \cdot; n) = 1 / n!$ of the inverse bosonic parameters. -/
theorem hypergeomRho_inverseBosonic (n : ℕ) :
    hypergeomRho ![(1 : ℝ), 1] ![] n = 1 / (n.factorial : ℝ) := by
  rw [hypergeomRho_def, Fin.prod_univ_zero, Fin.prod_univ_two]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    ascPochhammer_eval_one_eq_factorial, mul_one]
  have hfn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n); field_simp

/-- Radius $R = 0$ divergence of inverse bosonic coherent states for every $z \ne 0$. -/
theorem not_summable_inverseBosonic_of_ne_zero {z : ℂ} (hz : z ≠ 0) :
    ¬ Summable (fun n : ℕ ↦ (‖z‖ ^ 2) ^ n / hypergeomRho ![(1 : ℝ), 1] ![] n) := fun hsum ↦ by
  set r : ℝ := ‖z‖ ^ 2
  have hr : 0 < r := sq_pos_of_pos (norm_pos_iff.mpr hz)
  have hprod := hsum.tendsto_atTop_zero.mul (Real.summable_pow_div_factorial r⁻¹).tendsto_atTop_zero
  rw [mul_zero] at hprod
  have hconst : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 0) := hprod.congr fun n ↦ by
    rw [hypergeomRho_inverseBosonic, div_div_eq_mul_div, div_one, inv_pow]
    have hfn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hrn : r ^ n ≠ 0 := pow_ne_zero n hr.ne'; field_simp
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hconst)

/-- Deformation $f(n) = n$ ($n \ge 1$) for dual inverse bosonic parameters $\beta = (1, 1)$. -/
theorem hypergeomDeformation_dualInverseBosonic {n : ℕ} (hn : 1 ≤ n) :
    hypergeomDeformation ![] ![(1 : ℝ), 1] n = n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; rw [hypergeomDeformation_succ]
  simp only [Fin.prod_univ_zero, Fin.prod_univ_two, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, div_one, Nat.cast_add, Nat.cast_one]
  rw [← sq, Real.sqrt_sq (by positivity)]; ring

/-- Ladder action $\hat{a}_f |n + 1\rangle = (n + 1)^{3/2} |n\rangle$ for dual inverse bosonic
parameters. -/
theorem fAnnihilationOp_dualInverseBosonic_fockKet_succ (n : ℕ) :
    fAnnihilationOp (fun m ↦ (hypergeomDeformation ![] ![(1 : ℝ), 1] m : ℂ))
        ⟨fockKet (n + 1), fockKet_mem_fAnnihilationOp_domain _ (n + 1)⟩ =
      ((((n : ℝ) + 1) ^ ((3 : ℝ) / 2) : ℝ) : ℂ) • fockKet n := by
  rw [fAnnihilationOp_fockKet_succ, hypergeomDeformation_dualInverseBosonic (Nat.le_add_left 1 n)]
  congr 1; rw [Nat.cast_add, Nat.cast_one, ← Complex.ofReal_mul, Real.sqrt_eq_rpow,
    ← Real.rpow_add_one (by positivity : (n : ℝ) + 1 ≠ 0)]; norm_num

/-- Moment sequence ${}_0\rho_2(\cdot, (1, 1); n) = (n!)^3$ of the dual inverse bosonic state. -/
theorem hypergeomRho_dualInverseBosonic (n : ℕ) :
    hypergeomRho ![] ![(1 : ℝ), 1] n = (n.factorial : ℝ) ^ 3 := by
  rw [hypergeomRho_def, Fin.prod_univ_zero, Fin.prod_univ_two]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    ascPochhammer_eval_one_eq_factorial, div_one]; ring

/-- Entire convergence of the dual inverse bosonic normalization series on $\mathbb{C}$. -/
theorem summable_dualInverseBosonic_norm (z : ℂ) :
    Summable (fun n : ℕ ↦ (‖z‖ ^ 2) ^ n / hypergeomRho ![] ![(1 : ℝ), 1] n) := by
  have hβ : ∀ j : Fin 2, 0 < (![(1 : ℝ), 1] j) := fun j ↦ by fin_cases j <;> simp
  have hw := summable_norm_pow_div_hypergeomRho (w := ((‖z‖ ^ 2 : ℝ) : ℂ)) pos_empty hβ
    (Or.inl (by omega))
  simpa [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)] using hw

/-- Fock coordinates $e^{-|z|^2 / 2} \frac{z^n}{\sqrt{n!}}$ of the canonical ($p = q = 0$)
coherent state $|z; \cdot, \cdot\rangle$. -/
theorem canonical_coherentState_apply (z : ℂ) (n : ℕ) :
    hypergeomCoherentState (![] : Fin 0 → ℝ) (![] : Fin 0 → ℝ) z n =
      (Real.exp (-(‖z‖ ^ 2) / 2) : ℂ) * (z ^ n / (Real.sqrt n.factorial : ℂ)) := by
  have hexp : genHypergeomReal (![] : Fin 0 → ℝ) (![] : Fin 0 → ℝ) (‖z‖ ^ 2) =
      Real.exp (‖z‖ ^ 2) := by
    rw [genHypergeomReal_def, Real.exp_eq_exp_ℝ]
    simp_rw [hypergeomRho_empty_empty]
    exact (NormedSpace.expSeries_div_hasSum_exp (‖z‖ ^ 2)).tsum_eq
  rw [hypergeomCoherentState_apply_of_mem pos_empty pos_empty (Or.inl (by omega)) n, hexp,
    hypergeomRho_empty_empty, ← Real.exp_half, ← Complex.ofReal_inv, ← Real.exp_neg,
    show -(‖z‖ ^ 2 / 2) = -(‖z‖ ^ 2) / 2 by ring]

/-- Fock coordinates ${}_0 F_2(\cdot, (1, 1); |z|^2)^{-1/2} \frac{z^n}{(n!)^{3/2}}$
of the dual inverse bosonic ($p = 0, q = 2, \beta = (1, 1)$) coherent state. -/
theorem dualInverseBosonic_coherentState_apply (z : ℂ) (n : ℕ) :
    hypergeomCoherentState ![] ![(1 : ℝ), 1] z n =
      ((Real.sqrt (genHypergeomReal ![] ![(1 : ℝ), 1] (‖z‖ ^ 2)))⁻¹ : ℂ) *
        (z ^ n / (((n.factorial : ℝ) ^ ((3 : ℝ) / 2) : ℝ) : ℂ)) := by
  have hβ : ∀ j : Fin 2, 0 < (![(1 : ℝ), 1] j) := fun j ↦ by fin_cases j <;> simp
  rw [hypergeomCoherentState_apply pos_empty hβ (summable_dualInverseBosonic_norm z) n,
    hypergeomRho_dualInverseBosonic]
  congr 2; rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (n.factorial : ℝ) 3,
    ← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num

/-- Sharpness counterexample against an extra $z^n$ factor (`z^n / (n!)^{3/2} * z^n`) in the
dual inverse bosonic ($p = 0, q = 2, \beta = (1, 1)$) coherent state: at $z = 2$ and $n = 1$,
the $n = 1$ coordinate relative to $n = 0$ has ratio $z = 2$ rather than $z^2 = 4$. -/
theorem dualInverseBosonic_tableI_extra_zn_ne :
    hypergeomCoherentState ![] ![(1 : ℝ), 1] (2 : ℂ) 1 =
        (2 : ℂ) * hypergeomCoherentState ![] ![(1 : ℝ), 1] (2 : ℂ) 0 ∧
      hypergeomCoherentState ![] ![(1 : ℝ), 1] (2 : ℂ) 1 ≠
        ((Real.sqrt (genHypergeomReal ![] ![(1 : ℝ), 1] (‖(2 : ℂ)‖ ^ 2)))⁻¹ : ℂ) *
          (((2 : ℂ) ^ 1 / ((((1 : ℕ).factorial : ℝ) ^ ((3 : ℝ) / 2) : ℝ) : ℂ)) *
            (2 : ℂ) ^ 1) := by
  have hc1 := dualInverseBosonic_coherentState_apply (2 : ℂ) 1
  have hc0 := dualInverseBosonic_coherentState_apply (2 : ℂ) 0
  simp only [Nat.factorial_one, Nat.cast_one, Real.one_rpow, Complex.ofReal_one, div_one, pow_one,
    Nat.factorial_zero, pow_zero] at hc1 hc0
  refine ⟨by rw [hc1, hc0]; ring, fun heq ↦ ?_⟩
  simp only [Nat.factorial_one, Nat.cast_one, Real.one_rpow, Complex.ofReal_one, div_one, pow_one]
    at heq
  have hβ : ∀ j : Fin 2, 0 < (![(1 : ℝ), 1] j) := fun j ↦ by fin_cases j <;> simp
  have hN_pos : 0 < Real.sqrt (genHypergeomReal ![] ![(1 : ℝ), 1] (‖(2 : ℂ)‖ ^ 2)) :=
    Real.sqrt_pos.mpr (genHypergeomReal_pos (sq_nonneg _) pos_empty hβ
      (summable_dualInverseBosonic_norm 2))
  have hN_ne : ((Real.sqrt (genHypergeomReal ![] ![(1 : ℝ), 1] (‖(2 : ℂ)‖ ^ 2)))⁻¹ : ℂ) ≠ 0 :=
    inv_ne_zero (Complex.ofReal_ne_zero.mpr hN_pos.ne')
  rw [hc1] at heq
  have h24 : (2 : ℂ) = 4 := mul_left_cancel₀ hN_ne (by linear_combination heq)
  norm_num at h24

/-- Deformation $f(n) = \frac{\sqrt{n + 2}}{n + 1}$ ($n \ge 1$) for hydrogen-like parameters
$\alpha = (2, 2), \beta = (3)$. -/
theorem hypergeomDeformation_hydrogenLike {n : ℕ} (hn : 1 ≤ n) :
    hypergeomDeformation ![(2 : ℝ), 2] ![(3 : ℝ)] n = Real.sqrt (n + 2) / (n + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; rw [hypergeomDeformation_succ]
  simp only [Fin.prod_univ_one, Fin.isValue, Matrix.cons_val_zero, Fin.prod_univ_two,
    Matrix.cons_val_one, Nat.cast_add, Nat.cast_one]
  rw [Real.sqrt_div (by positivity), ← sq, Real.sqrt_sq (by positivity),
    show (3 : ℝ) + m = m + 1 + 2 by ring, show (2 : ℝ) + m = m + 1 + 1 by ring]

/-- Hydrogen-like spectrum $H_f |n\rangle = \omega(1 - 1 / (n + 1)^2)|n\rangle$ for all $n \in
\mathbb{N}$ at $\alpha = (2, 2), \beta = (3)$. -/
theorem fHamiltonian_hydrogenLike_eigenvalue (ω : ℝ) (n : ℕ) :
    fHamiltonian ω (fun m ↦ (hypergeomDeformation ![(2 : ℝ), 2] ![(3 : ℝ)] m : ℂ))
        ⟨fockKet n, fockKet_mem_fHamiltonian_domain ω _ n⟩ =
      ((ω * (1 - 1 / ((n : ℝ) + 1) ^ 2) : ℝ) : ℂ) • fockKet n := by
  rw [fHamiltonian_fockKet]; congr 2; cases n with
  | zero => norm_num
  | succ m =>
    rw [hypergeomDeformation_hydrogenLike (Nat.le_add_left 1 m), Complex.norm_real,
      Real.norm_of_nonneg (by positivity), div_pow, Real.sq_sqrt (by positivity),
      Nat.cast_add, Nat.cast_one]
    have hden : (m : ℝ) + 1 + 1 ≠ 0 := by positivity
    field_simp; ring

/-- The tuple $p = 3, q = 0, \alpha = (1, 2, 2)$ yields $n |f(n)|^2 = 1 / (n + 1)^2$ for $n \ge 1$,
differing from $1 - 1 / (n + 1)^2$ at $n = 1$ ($1/4 \ne 3/4$). -/
theorem hydrogenLike_header_params_eigenvalue_ne :
    (∀ {n : ℕ}, 1 ≤ n → (n : ℝ) * ‖(hypergeomDeformation ![(1 : ℝ), 2, 2] ![] n : ℂ)‖ ^ 2 =
        1 / ((n : ℝ) + 1) ^ 2) ∧
      ((1 : ℕ) : ℝ) * ‖(hypergeomDeformation ![(1 : ℝ), 2, 2] ![] 1 : ℂ)‖ ^ 2 ≠
        1 - 1 / (((1 : ℕ) : ℝ) + 1) ^ 2 := by
  have hgen : ∀ {n : ℕ}, 1 ≤ n →
      (n : ℝ) * ‖(hypergeomDeformation ![(1 : ℝ), 2, 2] ![] n : ℂ)‖ ^ 2 =
        1 / ((n : ℝ) + 1) ^ 2 := fun {n} hn ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [hypergeomDeformation_succ, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    simp only [Fin.prod_univ_zero, Fin.prod_univ_succ, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_succ, mul_one, Nat.cast_add, Nat.cast_one]
    rw [Real.sq_sqrt (by positivity)]
    have hm1 : (1 : ℝ) + m ≠ 0 := by positivity
    have hm2 : (2 : ℝ) + m ≠ 0 := by positivity
    have hm3 : (m : ℝ) + 1 + 1 ≠ 0 := by positivity
    field_simp; ring
  exact ⟨hgen, by rw [hgen le_rfl]; norm_num⟩

/-! ### 5. Coherent States on the Circle and Pegg--Barnett Truncated Phase States -/

/-- The circle angular-momentum Hilbert space $\ell^2(\mathbb{Z}, \mathbb{C})$. -/
abbrev CircleHilbertSpace : Type := lp (fun _ : ℤ ↦ ℂ) 2

/-- The $n$-th angular-momentum basis ket $|n\rangle \in \ell^2(\mathbb{Z}, \mathbb{C})$. -/
def circleKet (n : ℤ) : CircleHilbertSpace := lp.single 2 n (1 : ℂ)
theorem circleKet_def (n : ℤ) : circleKet n = lp.single 2 n (1 : ℂ) := by rfl
@[simp, grind =] theorem circleKet_apply (n m : ℤ) :
    circleKet n m = if m = n then 1 else 0 := by
  simp [circleKet_def, lp.single_apply, Pi.single_apply]
@[simp] theorem inner_circleKet_left (n : ℤ) (ψ : CircleHilbertSpace) :
    ⟪circleKet n, ψ⟫_ℂ = ψ n := by rw [circleKet_def, lp.inner_single_left]; simp

/-- Orthonormality of $\{|n\rangle\}_{n \in \mathbb{Z}}$ in `CircleHilbertSpace`. -/
theorem orthonormal_circleKet : Orthonormal ℂ circleKet :=
  orthonormal_iff_ite.mpr fun n m ↦ by rw [inner_circleKet_left, circleKet_apply, eq_comm]

private lemma memℓp_int_shift (k : ℤ) (ψ : CircleHilbertSpace) :
    Memℓp (fun n : ℤ ↦ ψ (n + k)) 2 := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)]
  exact ((lp.memℓp ψ).summable (by norm_num)).comp_injective (add_left_injective k)

private lemma norm_int_shift_eq (k : ℤ) (ψ : CircleHilbertSpace) :
    ‖(⟨fun n : ℤ ↦ ψ (n + k), memℓp_int_shift k ψ⟩ : CircleHilbertSpace)‖ = ‖ψ‖ :=
  lp_norm_eq_of_tsum_eq ((Equiv.addRight k).tsum_eq fun m : ℤ ↦ ‖ψ m‖ ^ (2 : ENNReal).toReal)

/-- Louisell--Newton $E(2)$ unitary phase-shift operator $\hat{U}$ with
$(\hat{U}\psi)_n = \psi_{n + 1}$. -/
def circlePhaseU : CircleHilbertSpace ≃ₗᵢ[ℂ] CircleHilbertSpace where
  toFun ψ := ⟨fun n ↦ ψ (n + 1), memℓp_int_shift 1 ψ⟩
  invFun ψ := ⟨fun n ↦ ψ (n - 1), by
    have h : (fun n : ℤ ↦ ψ (n - 1)) = fun n ↦ ψ (n + -1) := funext fun n ↦ by rw [sub_eq_add_neg]
    change Memℓp _ 2; rw [h]; exact memℓp_int_shift (-1) ψ⟩
  left_inv ψ := by ext n; exact congrArg ψ (sub_add_cancel n 1)
  right_inv ψ := by ext n; exact congrArg ψ (add_sub_cancel_right n 1)
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl
  norm_map' ψ := norm_int_shift_eq 1 ψ
theorem circlePhaseU_def (ψ : CircleHilbertSpace) :
    (circlePhaseU ψ : ℤ → ℂ) = fun n ↦ ψ (n + 1) := by rfl
@[simp, grind =] theorem circlePhaseU_apply (ψ : CircleHilbertSpace) (n : ℤ) :
    circlePhaseU ψ n = ψ (n + 1) := by rfl
@[simp, grind =] theorem circlePhaseU_symm_apply (ψ : CircleHilbertSpace) (n : ℤ) :
    circlePhaseU.symm ψ n = ψ (n - 1) := by rfl
@[simp] theorem circlePhaseU_circleKet (n : ℤ) :
    circlePhaseU (circleKet n) = circleKet (n - 1) := by
  ext m; simp [show m + 1 = n ↔ m = n - 1 by omega]
@[simp] theorem circlePhaseU_symm_circleKet (n : ℤ) :
    circlePhaseU.symm (circleKet n) = circleKet (n + 1) := by
  ext m; simp [show m - 1 = n ↔ m = n + 1 by omega]

/-- Hilbert-space adjoint identity $\hat{U}^* = \hat{U}^\dagger$. -/
@[simp] theorem adjoint_circlePhaseU :
    ContinuousLinearMap.adjoint circlePhaseU.toLinearIsometry.toContinuousLinearMap =
      circlePhaseU.symm.toLinearIsometry.toContinuousLinearMap := by
  refine ContinuousLinearMap.ext fun ψ ↦ ext_inner_left ℂ fun φ ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, lp.inner_eq_tsum, lp.inner_eq_tsum]
  simpa [add_sub_cancel_right] using
    (Equiv.addRight (1 : ℤ)).tsum_eq fun m : ℤ ↦ ⟪φ m, ψ (m - 1)⟫_ℂ

/-- Unitarity $\hat{U}\hat{U}^\dagger = 1$ on `CircleHilbertSpace`. -/
@[simp] theorem circlePhaseU_comp_symm :
    circlePhaseU.toLinearIsometry.toContinuousLinearMap.comp
        circlePhaseU.symm.toLinearIsometry.toContinuousLinearMap =
      ContinuousLinearMap.id ℂ CircleHilbertSpace := ContinuousLinearMap.ext fun ψ ↦ by ext n; simp

/-- Unitarity $\hat{U}^\dagger \hat{U} = 1$ on `CircleHilbertSpace`. -/
@[simp] theorem circlePhaseU_symm_comp :
    circlePhaseU.symm.toLinearIsometry.toContinuousLinearMap.comp
        circlePhaseU.toLinearIsometry.toContinuousLinearMap =
      ContinuousLinearMap.id ℂ CircleHilbertSpace := ContinuousLinearMap.ext fun ψ ↦ by ext n; simp

/-- Commutation $[\hat{U}, \hat{U}^\dagger] = 0$ of the unitary $E(2)$ phase operators. -/
theorem circlePhaseU_commutator :
    circlePhaseU.toLinearIsometry.toContinuousLinearMap.comp
        circlePhaseU.symm.toLinearIsometry.toContinuousLinearMap -
      circlePhaseU.symm.toLinearIsometry.toContinuousLinearMap.comp
        circlePhaseU.toLinearIsometry.toContinuousLinearMap = 0 := by
  rw [circlePhaseU_comp_symm, circlePhaseU_symm_comp, sub_self]

/-- Unbounded integer number operator $\hat{n}|n\rangle = n|n\rangle$ on `CircleHilbertSpace`. -/
def circleNumberOp : CircleHilbertSpace →ₗ.[ℂ] CircleHilbertSpace where
  domain :=
    { carrier := {ψ : CircleHilbertSpace | Memℓp (fun n : ℤ ↦ (n : ℂ) * ψ n) 2}
      zero_mem' := (memℓp_zero (by simp)).of_exponent_ge (by simp)
      add_mem' := fun {ψ φ} hψ hφ ↦ by
        have heq : (fun n : ℤ ↦ (n : ℂ) * (ψ + φ) n) =
            (fun n : ℤ ↦ (n : ℂ) * ψ n) + fun n : ℤ ↦ (n : ℂ) * φ n :=
          funext fun n ↦ by change (n : ℂ) * (ψ n + φ n) = (n : ℂ) * ψ n + (n : ℂ) * φ n; ring
        change Memℓp (fun n : ℤ ↦ (n : ℂ) * (ψ + φ) n) 2; rw [heq]; exact hψ.add hφ
      smul_mem' := fun c ψ hψ ↦ by
        have heq : (fun n : ℤ ↦ (n : ℂ) * (c • ψ) n) = c • fun n : ℤ ↦ (n : ℂ) * ψ n :=
          funext fun n ↦ by change (n : ℂ) * (c * ψ n) = c * ((n : ℂ) * ψ n); ring
        change Memℓp (fun n : ℤ ↦ (n : ℂ) * (c • ψ) n) 2; rw [heq]; exact hψ.const_smul c }
  toFun :=
    { toFun := fun ψ ↦ ⟨fun n ↦ (n : ℂ) * ψ.1 n, ψ.2⟩
      map_add' := fun ψ φ ↦ by
        ext n; change (n : ℂ) * (ψ.1 n + φ.1 n) = (n : ℂ) * ψ.1 n + (n : ℂ) * φ.1 n; ring
      map_smul' := fun c ψ ↦ by
        ext n; change (n : ℂ) * (c * ψ.1 n) = (RingHom.id ℂ c) * ((n : ℂ) * ψ.1 n); simp; ring }
theorem circleNumberOp_def : circleNumberOp.domain.carrier =
    {ψ : CircleHilbertSpace | Memℓp (fun n : ℤ ↦ (n : ℂ) * ψ n) 2} := by rfl
@[simp, grind =] theorem mem_circleNumberOp_domain_iff (ψ : CircleHilbertSpace) :
    ψ ∈ circleNumberOp.domain ↔ Memℓp (fun n : ℤ ↦ (n : ℂ) * ψ n) 2 := by rfl
@[simp, grind =] theorem circleNumberOp_apply_coe (ψ : CircleHilbertSpace)
    (hψ : ψ ∈ circleNumberOp.domain) (n : ℤ) :
    (circleNumberOp ⟨ψ, hψ⟩) n = (n : ℂ) * ψ n := by rfl
theorem circleKet_mem_circleNumberOp_domain (n : ℤ) : circleKet n ∈ circleNumberOp.domain := by
  rw [mem_circleNumberOp_domain_iff]
  refine (memℓp_zero ((Set.finite_singleton n).subset fun m hm ↦ ?_)).of_exponent_ge (by simp)
  simp only [Set.mem_ofPred_eq, circleKet_apply] at hm
  by_cases hmn : m = n; · exact hmn
  · simp [hmn] at hm
@[simp] theorem circleNumberOp_circleKet (n : ℤ) :
    circleNumberOp ⟨circleKet n, circleKet_mem_circleNumberOp_domain n⟩ =
      (n : ℂ) • circleKet n := by
  ext m; simp only [circleNumberOp_apply_coe, circleKet_apply, lp.coeFn_smul, Pi.smul_apply,
    smul_eq_mul]; split_ifs with h <;> simp [h]

/-- $E(2)$ commutation relation $[\hat{n}, \hat{U}]|n\rangle = -\hat{U}|n\rangle$. -/
theorem circleNumberOp_comm_circlePhaseU_circleKet (n : ℤ) :
    circleNumberOp ⟨circlePhaseU (circleKet n), by
        rw [circlePhaseU_circleKet]; exact circleKet_mem_circleNumberOp_domain (n - 1)⟩ -
      circlePhaseU (circleNumberOp ⟨circleKet n, circleKet_mem_circleNumberOp_domain n⟩) =
      -circlePhaseU (circleKet n) := by
  ext m; simp only [lp.coeFn_sub, Pi.sub_apply, circleNumberOp_circleKet, map_smul,
    circlePhaseU_circleKet, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.coeFn_neg,
    Pi.neg_apply, circleKet_apply]
  split_ifs with h <;> [subst h; skip] <;> push_cast <;> ring

/-- $E(2)$ commutation relation $[\hat{n}, \hat{U}^\dagger]|n\rangle = \hat{U}^\dagger|n\rangle$. -/
theorem circleNumberOp_comm_circlePhaseUSymm_circleKet (n : ℤ) :
    circleNumberOp ⟨circlePhaseU.symm (circleKet n), by
        rw [circlePhaseU_symm_circleKet]; exact circleKet_mem_circleNumberOp_domain (n + 1)⟩ -
      circlePhaseU.symm (circleNumberOp ⟨circleKet n, circleKet_mem_circleNumberOp_domain n⟩) =
      circlePhaseU.symm (circleKet n) := by
  ext m; simp only [lp.coeFn_sub, Pi.sub_apply, circleNumberOp_circleKet, map_smul,
    circlePhaseU_symm_circleKet, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, circleKet_apply]
  split_ifs with h <;> [subst h; skip] <;> push_cast <;> ring

/-- Non-normalizability of $(2\pi)^{-1/2} \sum_{n \in \mathbb{Z}} e^{-i n \phi} |n\rangle$ in
$\ell^2(\mathbb{Z}, \mathbb{C})$ for every $\phi \in \mathbb{R}$. -/
theorem not_memℓp_circlePhaseSeries (φ : ℝ) :
    ¬ Memℓp (fun n : ℤ ↦ ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) *
      Complex.exp (-Complex.I * n * φ)) 2 := fun hmem ↦ by
  have hlim := ((hmem.summable (by norm_num : 0 < (2 : ENNReal).toReal)).comp_injective
    (fun _ _ h ↦ Int.ofNat_inj.mp h)).tendsto_atTop_zero
  have hconst : ((fun n : ℤ ↦ ‖((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) *
      Complex.exp (-Complex.I * n * φ)‖ ^ (2 : ENNReal).toReal) ∘ Nat.cast) =
      fun _ : ℕ ↦ (2 * Real.pi)⁻¹ := by
    ext k; change ‖((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) *
      Complex.exp (-Complex.I * ((k : ℕ) : ℤ) * φ)‖ ^ (2 : ENNReal).toReal = (2 * Real.pi)⁻¹
    have hexp : ‖Complex.exp (-Complex.I * ((k : ℕ) : ℤ) * φ)‖ = 1 := by
      rw [show -Complex.I * (((k : ℕ) : ℤ) : ℂ) * (φ : ℂ) =
          ((-(k : ℝ) * φ : ℝ) : ℂ) * Complex.I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_mul, hexp, mul_one, norm_inv,
      Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
      Real.sq_sqrt (by positivity : 0 ≤ 2 * Real.pi)]
  rw [hconst] at hlim
  exact inv_ne_zero (by positivity : 2 * Real.pi ≠ 0) (tendsto_nhds_unique tendsto_const_nhds hlim)

/-- Pegg--Barnett truncated phase state $|\theta_m\rangle$ in `TruncatedFockSpace N`. -/
def peggBarnettState (N : ℕ) (m : Fin (N + 1)) : TruncatedFockSpace N :=
  WithLp.toLp 2 fun n : Fin (N + 1) ↦ ((Real.sqrt (N + 1))⁻¹ : ℂ) *
    Complex.exp (-2 * Real.pi * Complex.I * (m : ℕ) * (n : ℕ) / (N + 1))
theorem peggBarnettState_def (N : ℕ) (m : Fin (N + 1)) :
    peggBarnettState N m = WithLp.toLp 2 fun n : Fin (N + 1) ↦ ((Real.sqrt (N + 1))⁻¹ : ℂ) *
      Complex.exp (-2 * Real.pi * Complex.I * (m : ℕ) * (n : ℕ) / (N + 1)) := by rfl
@[simp, grind =] theorem peggBarnettState_apply (N : ℕ) (m n : Fin (N + 1)) :
    peggBarnettState N m n = ((Real.sqrt (N + 1))⁻¹ : ℂ) *
      Complex.exp (-2 * Real.pi * Complex.I * (m : ℕ) * (n : ℕ) / (N + 1)) := by rfl

/-- Orthonormality $\langle \theta_m | \theta_{m'}\rangle = \delta_{m, m'}$ of `peggBarnettState`.
-/
theorem orthonormal_peggBarnettState (N : ℕ) : Orthonormal ℂ (peggBarnettState N) := by
  rw [orthonormal_iff_ite]; intro m m'; rw [PiLp.inner_apply]
  have hN_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hN_c : ((N : ℂ) + 1) ≠ 0 := by exact_mod_cast hN_pos.ne'
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((m : ℤ) - (m' : ℤ)) / (N + 1))
  have hterm : ∀ n : Fin (N + 1), ⟪peggBarnettState N m n, peggBarnettState N m' n⟫_ℂ =
      ((((N : ℝ) + 1)⁻¹ : ℝ) : ℂ) * ζ ^ (n : ℕ) := fun n ↦ by
    rw [RCLike.inner_apply, peggBarnettState_apply, peggBarnettState_apply]
    simp only [map_mul, map_inv₀, Complex.conj_ofReal, ← Complex.exp_conj]
    have hconj : starRingEnd ℂ (-2 * (Real.pi : ℂ) * Complex.I * (m : ℕ) * (n : ℕ) / (N + 1)) =
        2 * (Real.pi : ℂ) * Complex.I * (m : ℕ) * (n : ℕ) / (N + 1) := by
      simp only [map_div₀, map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
        map_natCast, map_add, map_one]; ring
    have hsq : ((Real.sqrt ((N : ℝ) + 1))⁻¹ : ℂ) * ((Real.sqrt ((N : ℝ) + 1))⁻¹ : ℂ) =
        ((((N : ℝ) + 1)⁻¹ : ℝ) : ℂ) := by
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hN_pos.le, Complex.ofReal_inv]
    rw [hconj, mul_mul_mul_comm, hsq, ← Complex.exp_add, ← Complex.exp_nat_mul]
    congr 2; push_cast; ring
  simp_rw [hterm, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ ζ ^ k)]
  by_cases hm : m = m'
  · subst hm; rw [show ζ = 1 by simp [ζ], ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    push_cast; exact inv_mul_cancel₀ hN_c
  · rw [ite_eq_right_iff.mpr fun h ↦ (hm h).elim]
    have hζ_pow : ζ ^ (N + 1) = 1 := by
      rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
      refine ⟨(m : ℤ) - (m' : ℤ), ?_⟩; push_cast; field_simp
    have hζ_ne : ζ ≠ 1 := fun h1 ↦ by
      rcases Complex.exp_eq_one_iff.mp h1 with ⟨k, hk⟩
      have h2pi_ne : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have heq_c : (((m : ℤ) - (m' : ℤ) : ℤ) : ℂ) = ((k * (N + 1) : ℤ) : ℂ) := by
        apply mul_left_cancel₀ h2pi_ne; have hk' := congrArg (· * ((N : ℂ) + 1)) hk
        simp only [div_mul_cancel₀ _ hN_c] at hk'; push_cast at hk' ⊢; linear_combination hk'
      have heq_z : (m : ℤ) - (m' : ℤ) = k * (N + 1) := Int.cast_injective heq_c
      have hk0 : k = 0 := by nlinarith [m.isLt, m'.isLt]
      rw [hk0, zero_mul, sub_eq_zero] at heq_z; exact hm (Fin.ext (Int.ofNat_inj.mp heq_z))
    have hgeom := geom_sum_mul ζ (N + 1); rw [hζ_pow, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).elim (fun hs ↦ by rw [hs, mul_zero])
      fun hsub ↦ absurd (sub_eq_zero.mp hsub) hζ_ne

/-- Discrete phase resolution of the identity $\sum_{m=0}^N |\theta_m\rangle\langle\theta_m|\psi =
\psi$ on `TruncatedFockSpace N`. -/
theorem peggBarnettState_resolution_of_identity (N : ℕ) (ψ : TruncatedFockSpace N) :
    ∑ m : Fin (N + 1), ⟪peggBarnettState N m, ψ⟫_ℂ • peggBarnettState N m = ψ := by
  have hsymm : ∀ m n : Fin (N + 1), peggBarnettState N m n = peggBarnettState N n m :=
    fun m n ↦ by simp only [peggBarnettState_apply]; ring_nf
  ext k
  have hsum : (∑ m : Fin (N + 1), ⟪peggBarnettState N m, ψ⟫_ℂ • peggBarnettState N m) k =
      ∑ m : Fin (N + 1), ⟪peggBarnettState N m, ψ⟫_ℂ * peggBarnettState N m k := by
    simp [smul_eq_mul]
  have lhs_eq : ∑ m : Fin (N + 1), ⟪peggBarnettState N m, ψ⟫_ℂ * peggBarnettState N m k =
      ∑ j : Fin (N + 1), ψ j * ⟪peggBarnettState N j, peggBarnettState N k⟫_ℂ := by
    simp_rw [PiLp.inner_apply, RCLike.inner_apply, Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [hsymm m j, hsymm m k]; ring
  rw [hsum, lhs_eq]; simp_rw [orthonormal_iff_ite.mp (orthonormal_peggBarnettState N)]; simp

end Papers.arxiv_1910_08180
end
