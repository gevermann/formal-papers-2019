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

public import PaperLib.NumberTheory.GaussSum.ModulusNorm
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_1910_08180.KHypercatStates

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Moments.Variance

/-!
# Kerr Medium Amplitude Dispersion, Fractional Revivals, and Confluent Widths

This module builds on `Papers.arxiv_1910_08180.KHypercatStates` and
`PaperLib.NumberTheory.GaussSum.ModulusNorm` to formalize unitary amplitude dispersion of
generalized hypergeometric coherent states in a Kerr medium, fractional revivals at $t_k = \tau / k$
into $k$-hypercats and discrete circle superpositions, the generalized Husimi $Q$-function, the
quadratic Gauss sum classification of active coherent-state components across all three parity
regimes of $k$, and the confluent radial profile variances $\sigma_{3,1}^2 < \sigma_{1,1}^2 = 1 <
\sigma_{1,3}^2$ under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1910_08180.kerrHamiltonian`, `Papers.arxiv_1910_08180.kerrPhase`,
  `Papers.arxiv_1910_08180.kerrEvolutionOp`, `Papers.arxiv_1910_08180.kerrEvolvedHCS`,
  `Papers.arxiv_1910_08180.kerrRevivalTime`: Kerr Hamiltonian, unitary evolution, and revival.
* `Papers.arxiv_1910_08180.kerrEvolvedHCS_eq_sum_kHypercat`,
  `Papers.arxiv_1910_08180.kerrEvolvedHCS_eq_circle_superposition`,
  `Papers.arxiv_1910_08180.genHusimiQ`, `Papers.arxiv_1910_08180.kerrCircleCoeff`,
  `Papers.arxiv_1910_08180.kerrCircleCoeff_eq_genQuadGaussSum`,
  `Papers.arxiv_1910_08180.norm_kerrCircleCoeff_of_odd`,
  `Papers.arxiv_1910_08180.kerrCircleCoeff_of_four_dvd`,
  `Papers.arxiv_1910_08180.kerrCircleCoeff_of_even_not_four_dvd`: fractional-revival $k$-hypercat
  and circle superpositions, Husimi $Q$-function, Gauss sum bridge, and three-regime classification.
* `Papers.arxiv_1910_08180.confluentProfileKernel`,
  `Papers.arxiv_1910_08180.confluentProfilePDF`, `Papers.arxiv_1910_08180.confluentProfileVar`,
  `Papers.arxiv_1910_08180.confluentProfilePDF_self_eq_gaussianPDFReal`,
  `Papers.arxiv_1910_08180.confluentProfileVar_ordering`: confluent radial density integrability,
  Gaussian reduction at $\alpha = \beta$, and $\sigma_{3,1}^2 < \sigma_{1,1}^2 = 1 <
  \sigma_{1,3}^2$.

## Source correspondence

* Section IV: Eqs. (47)--(51), regimes (a)--(c), $k = 1, 2, 6$, and confluent widths
  $\sigma_{\alpha,\beta}^2$.

## Formalization notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_1910_08180

open Filter MeasureTheory
open scoped Topology ComplexConjugate BigOperators InnerProductSpace

/-! ### 1. Kerr Anharmonic Hamiltonian, Unitary Evolution, and Revival Time -/

/-- Kerr anharmonic Hamiltonian $H = \omega \hat{n} + \Omega \hat{n}^\kappa$ on its maximal domain
in `BosonicFockSpace`. -/
def kerrHamiltonian (ω Ω : ℝ) (κ : ℕ) : BosonicFockSpace →ₗ.[ℂ] BosonicFockSpace where
  domain :=
    { carrier := {ψ | Memℓp (fun n : ℕ ↦ ((ω * (n : ℝ) + Ω * (n : ℝ) ^ κ : ℝ) : ℂ) * ψ n) 2}
      zero_mem' := (memℓp_zero (by simp)).of_exponent_ge (by simp)
      add_mem' := fun {ψ φ} hψ hφ ↦ by
        rw [Set.mem_ofPred_eq]; convert hψ.add hφ using 1
        ext n; change _ * (ψ n + φ n) = _ * ψ n + _ * φ n; ring
      smul_mem' := fun c ψ hψ ↦ by
        rw [Set.mem_ofPred_eq]; convert hψ.const_smul c using 1
        ext n; change _ * (c * ψ n) = c * (_ * ψ n); ring }
  toFun :=
    { toFun := fun ψ ↦ ⟨fun n ↦ ((ω * (n : ℝ) + Ω * (n : ℝ) ^ κ : ℝ) : ℂ) * ψ.1 n, ψ.2⟩
      map_add' := fun ψ φ ↦ by ext n; change _ * (ψ.1 n + φ.1 n) = _ * ψ.1 n + _ * φ.1 n; ring
      map_smul' := fun c ψ ↦ by
        ext n; change _ * (c * ψ.1 n) = RingHom.id ℂ c * (_ * ψ.1 n); rw [RingHom.id_apply]; ring }

theorem kerrHamiltonian_def (ω Ω : ℝ) (κ : ℕ) :
    (kerrHamiltonian ω Ω κ).domain.carrier =
      {ψ | Memℓp (fun n : ℕ ↦ ((ω * (n : ℝ) + Ω * (n : ℝ) ^ κ : ℝ) : ℂ) * ψ n) 2} := by rfl
@[simp, grind =] theorem mem_kerrHamiltonian_domain_iff (ω Ω : ℝ) (κ : ℕ) (ψ : BosonicFockSpace) :
    ψ ∈ (kerrHamiltonian ω Ω κ).domain ↔
      Memℓp (fun n : ℕ ↦ ((ω * (n : ℝ) + Ω * (n : ℝ) ^ κ : ℝ) : ℂ) * ψ n) 2 := by rfl
@[simp, grind =] theorem kerrHamiltonian_apply_coe (ω Ω : ℝ) (κ : ℕ) (ψ : BosonicFockSpace)
    (hψ : ψ ∈ (kerrHamiltonian ω Ω κ).domain) (n : ℕ) :
    (kerrHamiltonian ω Ω κ ⟨ψ, hψ⟩) n = ((ω * (n : ℝ) + Ω * (n : ℝ) ^ κ : ℝ) : ℂ) * ψ n := by rfl

/-- Every number ket $|n\rangle$ belongs to the domain of `kerrHamiltonian`. -/
theorem fockKet_mem_kerrHamiltonian_domain (ω Ω : ℝ) (κ n : ℕ) :
    fockKet n ∈ (kerrHamiltonian ω Ω κ).domain := by
  rw [mem_kerrHamiltonian_domain_iff]
  refine (memℓp_zero ((Set.finite_singleton n).subset fun m hm ↦ ?_)).of_exponent_ge (by simp)
  simp only [Set.mem_ofPred_eq, fockKet_apply] at hm; by_cases hmn : m = n <;> simp_all

/-- Eigenvalue equation $H |n\rangle = (\omega n + \Omega n^\kappa)|n\rangle$ on number kets. -/
@[simp] theorem kerrHamiltonian_fockKet (ω Ω : ℝ) (κ n : ℕ) :
    kerrHamiltonian ω Ω κ ⟨fockKet n, fockKet_mem_kerrHamiltonian_domain ω Ω κ n⟩ =
      ((ω * (n : ℝ) + Ω * (n : ℝ) ^ κ : ℝ) : ℂ) • fockKet n := by
  ext m; simp only [kerrHamiltonian_apply_coe, fockKet_apply, lp.coeFn_smul, Pi.smul_apply,
    smul_eq_mul]; split_ifs with h <;> simp [h]

/-- Interaction-picture Kerr phase shift $\phi_n(t) = \Omega t n^\kappa$. -/
def kerrPhase (Ω t : ℝ) (κ n : ℕ) : ℝ := Ω * t * (n : ℝ) ^ κ
theorem kerrPhase_def (Ω t : ℝ) (κ : ℕ) : kerrPhase Ω t κ = fun n : ℕ ↦ Ω * t * (n : ℝ) ^ κ := by
  rfl
@[simp, grind =] theorem kerrPhase_apply (Ω t : ℝ) (κ n : ℕ) :
    kerrPhase Ω t κ n = Ω * t * (n : ℝ) ^ κ := by rfl

private lemma norm_exp_neg_I_mul_ofReal (r : ℝ) : ‖Complex.exp (-Complex.I * (r : ℂ))‖ = 1 := by
  rw [show -Complex.I * (r : ℂ) = ((-r : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private lemma memℓp_kerrEvolution (Ω t : ℝ) (κ : ℕ) (ψ : BosonicFockSpace) :
    Memℓp (fun n : ℕ ↦ Complex.exp (-Complex.I * (kerrPhase Ω t κ n : ℂ)) * ψ n) 2 := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)]
  convert (lp.memℓp ψ).summable (by norm_num : 0 < (2 : ENNReal).toReal) using 1
  ext n; rw [norm_mul, norm_exp_neg_I_mul_ofReal, one_mul]

private lemma exp_kerrPhase_cancel (Ω t₁ t₂ : ℝ) (κ n : ℕ) (ht : t₁ + t₂ = 0) (z : ℂ) :
    Complex.exp (-Complex.I * (kerrPhase Ω t₁ κ n : ℂ)) *
      (Complex.exp (-Complex.I * (kerrPhase Ω t₂ κ n : ℂ)) * z) = z := by
  have htC : (t₁ : ℂ) + (t₂ : ℂ) = 0 := by exact_mod_cast ht
  have hexp : -Complex.I * (kerrPhase Ω t₁ κ n : ℂ) +
      -Complex.I * (kerrPhase Ω t₂ κ n : ℂ) = 0 := by
    rw [kerrPhase_apply, kerrPhase_apply]; push_cast
    linear_combination -(Complex.I * (Ω : ℂ) * (n : ℂ) ^ κ) * htC
  rw [← mul_assoc, ← Complex.exp_add, hexp, Complex.exp_zero, one_mul]

/-- Unitary Kerr time-evolution operator $U(\Omega, t, \kappa) = \exp(-i \Omega t \hat{n}^\kappa)$.
-/
def kerrEvolutionOp (Ω t : ℝ) (κ : ℕ) : BosonicFockSpace ≃ₗᵢ[ℂ] BosonicFockSpace where
  toFun ψ := ⟨_, memℓp_kerrEvolution Ω t κ ψ⟩
  invFun ψ := ⟨_, memℓp_kerrEvolution Ω (-t) κ ψ⟩
  left_inv ψ := by ext n; exact exp_kerrPhase_cancel Ω (-t) t κ n (neg_add_cancel t) (ψ n)
  right_inv ψ := by ext n; exact exp_kerrPhase_cancel Ω t (-t) κ n (add_neg_cancel t) (ψ n)
  map_add' ψ φ := by ext n; change _ * (ψ n + φ n) = _ * ψ n + _ * φ n; ring
  map_smul' c ψ := by ext n; change _ * (c * ψ n) = c * (_ * ψ n); ring
  norm_map' ψ := by
    let u : BosonicFockSpace := ⟨_, memℓp_kerrEvolution Ω t κ ψ⟩
    have hsq : ‖u‖ ^ (2 : ENNReal).toReal = ‖ψ‖ ^ (2 : ENNReal).toReal := by
      rw [lp.norm_rpow_eq_tsum (by norm_num), lp.norm_rpow_eq_tsum (by norm_num)]
      exact tsum_congr fun n ↦ by
        change ‖Complex.exp _ * ψ n‖ ^ _ = _; rw [norm_mul, norm_exp_neg_I_mul_ofReal, one_mul]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hsq
    exact (sq_eq_sq₀ (norm_nonneg u) (norm_nonneg ψ)).mp hsq

theorem kerrEvolutionOp_def (Ω t : ℝ) (κ : ℕ) (ψ : BosonicFockSpace) :
    (kerrEvolutionOp Ω t κ ψ : ℕ → ℂ) =
      fun n : ℕ ↦ Complex.exp (-Complex.I * (kerrPhase Ω t κ n : ℂ)) * ψ n := by rfl
@[simp, grind =] theorem kerrEvolutionOp_apply (Ω t : ℝ) (κ : ℕ) (ψ : BosonicFockSpace) (n : ℕ) :
    kerrEvolutionOp Ω t κ ψ n = Complex.exp (-Complex.I * (kerrPhase Ω t κ n : ℂ)) * ψ n := by rfl
@[simp] theorem kerrEvolutionOp_symm (Ω t : ℝ) (κ : ℕ) :
    (kerrEvolutionOp Ω t κ).symm = kerrEvolutionOp Ω (-t) κ := by ext ψ n; rfl

/-- Identity law $U(\Omega, 0, \kappa) = \mathrm{id}$ at zero interaction time. -/
@[simp] theorem kerrEvolutionOp_zero_time (Ω : ℝ) (κ : ℕ) :
    kerrEvolutionOp Ω 0 κ = LinearIsometryEquiv.refl ℂ BosonicFockSpace := by
  ext ψ n; simp [kerrPhase_apply]

/-- Unitary group law $U(\Omega, t_1 + t_2, \kappa) =
U(\Omega, t_2, \kappa) U(\Omega, t_1, \kappa)$. -/
theorem kerrEvolutionOp_add_time (Ω t₁ t₂ : ℝ) (κ : ℕ) :
    kerrEvolutionOp Ω (t₁ + t₂) κ = (kerrEvolutionOp Ω t₁ κ).trans (kerrEvolutionOp Ω t₂ κ) := by
  ext ψ n; simp only [kerrEvolutionOp_apply, LinearIsometryEquiv.trans_apply, kerrPhase_apply]
  rw [← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring

/-- Eigenket phase evolution $U(\Omega, t, \kappa)|n\rangle = e^{-i \phi_n(t)}|n\rangle$. -/
@[simp] theorem kerrEvolutionOp_fockKet (Ω t : ℝ) (κ n : ℕ) :
    kerrEvolutionOp Ω t κ (fockKet n) =
      Complex.exp (-Complex.I * (kerrPhase Ω t κ n : ℂ)) • fockKet n := by
  ext m; simp only [kerrEvolutionOp_apply, fockKet_apply, lp.coeFn_smul, Pi.smul_apply,
    smul_eq_mul]; split_ifs with h <;> [subst h; simp]; rfl

/-- Evolved hypergeometric coherent state $|z, t; \alpha, \beta\rangle = U(\Omega, t, \kappa)|z;
\alpha, \beta\rangle$. -/
def kerrEvolvedHCS {p q : ℕ} (α : Fin p → ℝ) (β : Fin q → ℝ) (Ω t : ℝ) (κ : ℕ) (z : ℂ) :
    BosonicFockSpace := kerrEvolutionOp Ω t κ (hypergeomCoherentState α β z)
theorem kerrEvolvedHCS_def {p q : ℕ} (α : Fin p → ℝ) (β : Fin q → ℝ) (Ω t : ℝ) (κ : ℕ) (z : ℂ) :
    kerrEvolvedHCS α β Ω t κ z = kerrEvolutionOp Ω t κ (hypergeomCoherentState α β z) := by rfl

/-- Coordinate expansion of $|z, t; \alpha, \beta\rangle$ on its convergence domain. -/
@[grind =] theorem kerrEvolvedHCS_apply {p q : ℕ} {α : Fin p → ℝ} {β : Fin q → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j) (Ω t : ℝ) (κ : ℕ) {z : ℂ}
    (hsum : Summable (fun n : ℕ ↦ (‖z‖ ^ 2) ^ n / hypergeomRho α β n)) (n : ℕ) :
    kerrEvolvedHCS α β Ω t κ z n = ((Real.sqrt (genHypergeomReal α β (‖z‖ ^ 2)))⁻¹ : ℂ) *
      (z ^ n * Complex.exp (-Complex.I * (kerrPhase Ω t κ n : ℂ)) /
        (Real.sqrt (hypergeomRho α β n) : ℂ)) := by
  rw [kerrEvolvedHCS_def, kerrEvolutionOp_apply, hypergeomCoherentState_apply hα hβ hsum n]; ring

/-- Unconditional number-basis `HasSum` expansion of $|z, t; \alpha, \beta\rangle$. -/
theorem hasSum_kerrEvolvedHCS {p q : ℕ} {α : Fin p → ℝ} {β : Fin q → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j) (Ω t : ℝ) (κ : ℕ) {z : ℂ}
    (hsum : Summable (fun n : ℕ ↦ (‖z‖ ^ 2) ^ n / hypergeomRho α β n)) :
    HasSum (fun n : ℕ ↦ (((Real.sqrt (genHypergeomReal α β (‖z‖ ^ 2)))⁻¹ : ℂ) *
      (z ^ n * Complex.exp (-Complex.I * (kerrPhase Ω t κ n : ℂ)) /
        (Real.sqrt (hypergeomRho α β n) : ℂ))) • fockKet n) (kerrEvolvedHCS α β Ω t κ z) := by
  convert hasSum_fockKet (kerrEvolvedHCS α β Ω t κ z) using 1
  ext n; rw [kerrEvolvedHCS_apply hα hβ Ω t κ hsum n]

/-- Kerr revival time $\tau = 2 \pi / \Omega$. -/
def kerrRevivalTime (Ω : ℝ) : ℝ := 2 * Real.pi / Ω
theorem kerrRevivalTime_def : kerrRevivalTime = fun Ω : ℝ ↦ 2 * Real.pi / Ω := by rfl
@[simp, grind =] theorem kerrRevivalTime_apply (Ω : ℝ) : kerrRevivalTime Ω = 2 * Real.pi / Ω := by
  rfl

/-- Exact full revival of `kerrEvolutionOp` at $\tau = 2\pi / \Omega$ for $\Omega \ne 0$. -/
theorem kerrEvolutionOp_revival {Ω : ℝ} (hΩ : Ω ≠ 0) (κ : ℕ) :
    kerrEvolutionOp Ω (kerrRevivalTime Ω) κ = LinearIsometryEquiv.refl ℂ BosonicFockSpace := by
  ext ψ n; simp only [kerrEvolutionOp_apply, LinearIsometryEquiv.coe_refl, id_eq,
    kerrRevivalTime_apply, kerrPhase_apply]
  have hΩC : (Ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΩ
  rw [show -Complex.I * ((Ω * (2 * Real.pi / Ω) * (n : ℝ) ^ κ : ℝ) : ℂ) =
      ((-(n ^ κ : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; field_simp,
    Complex.exp_int_mul_two_pi_mul_I, one_mul]

/-- Exact revival $|z, \tau; \alpha, \beta\rangle = |z; \alpha, \beta\rangle$ at $t = \tau$. -/
theorem kerrEvolvedHCS_revival {p q : ℕ} (α : Fin p → ℝ) (β : Fin q → ℝ)
    {Ω : ℝ} (hΩ : Ω ≠ 0) (κ : ℕ) (z : ℂ) :
    kerrEvolvedHCS α β Ω (kerrRevivalTime Ω) κ z = hypergeomCoherentState α β z := by
  rw [kerrEvolvedHCS_def, kerrEvolutionOp_revival hΩ κ]; rfl

/-! ### 2. Fractional Revivals at $t_k = \tau / k$, Husimi $Q$-Function, and Gauss Sums -/

/-- Periodic residue-class phase identity $\exp(-i \phi_{n' k + j}(\tau / k)) =
\exp(-2 \pi i j^2 / k)$ at $\kappa = 2$. -/
theorem exp_neg_I_kerrPhase_two_div {Ω : ℝ} (hΩ : Ω ≠ 0) {k : ℕ} (hk : 1 ≤ k) (n' j : ℕ) :
    Complex.exp (-Complex.I * (kerrPhase Ω (kerrRevivalTime Ω / k) 2 (n' * k + j) : ℂ)) =
      Complex.exp (-2 * Real.pi * Complex.I * (j : ℂ) ^ 2 / k) := by
  rw [kerrRevivalTime_apply, kerrPhase_apply]
  have hΩC : (Ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΩ
  have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [show -Complex.I * ((Ω * (2 * Real.pi / Ω / k) * ((n' * k + j : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) =
      -2 * Real.pi * Complex.I * (j : ℂ) ^ 2 / k +
        ((-((n' ^ 2 * k + 2 * n' * j : ℕ) : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
      push_cast; field_simp; ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma finset_sum_lp_apply' {ι : Type*} (s : Finset ι) (v : ι → BosonicFockSpace) (m : ℕ) :
    (∑ i ∈ s, v i) m = ∑ i ∈ s, v i m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, lp.coeFn_add, Pi.add_apply, ih]

private lemma norm_rotated_eq' (k : ℕ) (z : ℂ) (l : ℕ) :
    ‖z * Complex.exp (2 * Real.pi * Complex.I * l / k)‖ = ‖z‖ := by
  rw [norm_mul, show 2 * (Real.pi : ℂ) * Complex.I * l / k =
    ((2 * Real.pi * l / k : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Decomposition of $|z, \tau / k; \alpha, \beta\rangle$ for $\kappa = 2$ into $k$-hypercats. -/
theorem kerrEvolvedHCS_eq_sum_kHypercat {p q : ℕ} {α : Fin p → ℝ} {β : Fin q → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ l, 0 < β l) {Ω : ℝ} (hΩ : Ω ≠ 0) {k : ℕ} (hk : 1 ≤ k)
    {z : ℂ} (hsum : Summable (fun n : ℕ ↦ (‖z‖ ^ 2) ^ n / hypergeomRho α β n)) :
    kerrEvolvedHCS α β Ω (kerrRevivalTime Ω / k) 2 z =
      ∑ j ∈ Finset.range k,
        ((Real.sqrt (kHypercatNorm α β k j (‖z‖ ^ 2) / genHypergeomReal α β (‖z‖ ^ 2)) : ℂ) *
          Complex.exp (-2 * Real.pi * Complex.I * (j : ℂ) ^ 2 / k)) • kHypercat α β k j z := by
  ext m; rw [finset_sum_lp_apply']; simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  by_cases hz : z = 0
  · subst hz; rw [kerrEvolvedHCS_def, hypergeomCoherentState_zero, kerrEvolutionOp_fockKet]
    simp only [kerrPhase_apply, Nat.cast_zero, zero_pow two_ne_zero, mul_zero, Complex.ofReal_zero,
      Complex.exp_zero, one_smul]
    rw [Finset.sum_eq_single 0]
    · have hsum0 : Summable (fun n ↦
          (‖(0 : ℂ)‖ ^ 2) ^ (n * k + 0) / hypergeomRho α β (n * k + 0)) :=
        summable_kHypercatNorm_pos hα hβ hk 0
          (hsum.congr fun n ↦ by rw [norm_zero, zero_pow two_ne_zero, abs_zero])
      rw [kHypercat_apply hα hβ hk hk (Or.inr rfl) hsum0 m]
      rcases m with _ | r <;> simp [kHypercatNorm_at_zero α β hk 0, zero_pow]
    · intro j _ hj0; simp [norm_zero, kHypercatNorm_at_zero α β hk j, hj0]
    · exact fun h0 ↦ absurd (Finset.mem_range.mpr hk) h0
  · let j₀ : ℕ := m % k
    have hj₀_lt : j₀ < k := Nat.mod_lt m hk
    have hm_eq : (m / k) * k + j₀ = m := by dsimp only [j₀]; rw [mul_comm, Nat.div_add_mod]
    have hsum_abs := hsum.congr fun n ↦ (congrArg (· ^ n / _) (abs_of_nonneg (sq_nonneg ‖z‖))).symm
    rw [kerrEvolvedHCS_apply hα hβ Ω (kerrRevivalTime Ω / k) 2 hsum m]
    conv_lhs => rw [← hm_eq, exp_neg_I_kerrPhase_two_div hΩ hk (m / k) j₀, hm_eq]
    symm; rw [Finset.sum_eq_single j₀]
    · have hK_pos : 0 < kHypercatNorm α β k j₀ (‖z‖ ^ 2) := kHypercatNorm_pos hα hβ hk j₀
        (sq_nonneg _) (Or.inl (sq_pos_of_pos (norm_pos_iff.mpr hz))) hsum
      have hK_ne : (Real.sqrt (kHypercatNorm α β k j₀ (‖z‖ ^ 2)) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hK_pos)
      rw [kHypercat_apply hα hβ hk hj₀_lt (Or.inl hz)
        (summable_kHypercatNorm_pos hα hβ hk j₀ hsum_abs) m]
      have hmod : m % k = j₀ := rfl
      simp only [hmod, ↓reduceIte]; rw [Real.sqrt_div hK_pos.le, Complex.ofReal_div]; field_simp
    · intro j hj_mem hjj₀
      rw [kHypercat_apply hα hβ hk (Finset.mem_range.mp hj_mem) (Or.inl hz)
        (summable_kHypercatNorm_pos hα hβ hk j hsum_abs) m]
      simp [show m % k ≠ j from fun h ↦ hjj₀ h.symm]
    · exact fun hj₀_mem ↦ absurd (Finset.mem_range.mpr hj₀_lt) hj₀_mem

/-- Discrete circle superposition of $|z, \tau / k; \alpha, \beta\rangle$ into rotated
hypergeometric coherent states $|z e^{2\pi i l / k}; \alpha, \beta\rangle$. -/
theorem kerrEvolvedHCS_eq_circle_superposition {p q : ℕ} {α : Fin p → ℝ} {β : Fin q → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ l, 0 < β l) {Ω : ℝ} (hΩ : Ω ≠ 0) {k : ℕ} (hk : 1 ≤ k)
    {z : ℂ} (hsum : Summable (fun n : ℕ ↦ (‖z‖ ^ 2) ^ n / hypergeomRho α β n)) :
    kerrEvolvedHCS α β Ω (kerrRevivalTime Ω / k) 2 z =
      (1 / (k : ℂ)) • ∑ j ∈ Finset.range k, ∑ l ∈ Finset.range k,
        Complex.exp (-2 * Real.pi * Complex.I * (j : ℂ) * ((j : ℂ) + (l : ℂ)) / k) •
          hypergeomCoherentState α β (z * Complex.exp (2 * Real.pi * Complex.I * l / k)) := by
  have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  by_cases hz : z = 0
  · subst hz; rw [kerrEvolvedHCS_def, hypergeomCoherentState_zero, kerrEvolutionOp_fockKet]
    simp only [zero_mul, hypergeomCoherentState_zero, kerrPhase_apply, Nat.cast_zero,
      zero_pow two_ne_zero, mul_zero, Complex.ofReal_zero, Complex.exp_zero, one_smul,
      ← Finset.sum_smul]
    have hinner : ∀ j ∈ Finset.range k, (∑ l ∈ Finset.range k,
        Complex.exp (-2 * Real.pi * Complex.I * (j : ℂ) * ((j : ℂ) + (l : ℂ)) / k)) =
        if j = 0 then (k : ℂ) else 0 := fun j hj ↦ by
      rw [show (∑ l ∈ Finset.range k,
          Complex.exp (-2 * Real.pi * Complex.I * (j : ℂ) * ((j : ℂ) + (l : ℂ)) / k)) =
          Complex.exp (-2 * Real.pi * Complex.I * (j : ℂ) ^ 2 / k) *
            ∑ l ∈ Finset.range k,
              Complex.exp (2 * Real.pi * Complex.I * (((0 : ℕ) : ℤ) - (j : ℤ)) * l / k) by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by
            rw [← Complex.exp_add]; congr 1; push_cast; ring,
        sum_exp_two_pi_mul_I_div hk 0 j]
      rcases eq_or_ne j 0 with rfl | hj0
      · simp
      · have hmod : j % k = j := Nat.mod_eq_of_lt (Finset.mem_range.mp hj)
        simp [Nat.zero_mod, hmod, hj0, hj0.symm]
    rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq' (Finset.range k) 0]
    simp [Finset.mem_range.mpr hk, smul_smul, hkC]
  · rw [kerrEvolvedHCS_eq_sum_kHypercat hα hβ hΩ hk hsum, Finset.smul_sum]
    have hF_pos : 0 < genHypergeomReal α β (‖z‖ ^ 2) :=
      genHypergeomReal_pos (sq_nonneg _) hα hβ hsum
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hK_pos : 0 < kHypercatNorm α β k j (‖z‖ ^ 2) :=
      kHypercatNorm_pos hα hβ hk j (sq_nonneg _) (Or.inl (sq_pos_of_pos (norm_pos_iff.mpr hz))) hsum
    rw [kHypercat_eq_dft_superposition hα hβ hk (Finset.mem_range.mp hj) (Or.inl hz) hsum,
      smul_smul, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [smul_smul, smul_smul]; congr 1
    set s₁ : ℂ := (Real.sqrt (kHypercatNorm α β k j (‖z‖ ^ 2) / genHypergeomReal α β (‖z‖ ^ 2)) : ℂ)
    set s₂ : ℂ := (Real.sqrt (genHypergeomReal α β (‖z‖ ^ 2) / kHypercatNorm α β k j (‖z‖ ^ 2)) : ℂ)
    have hs : s₁ * s₂ = 1 := by
      rw [← Complex.ofReal_mul, ← Real.sqrt_mul (div_nonneg hK_pos.le hF_pos.le),
        div_mul_div_cancel₀ hF_pos.ne', div_self hK_pos.ne', Real.sqrt_one, Complex.ofReal_one]
    have hexp : Complex.exp (-2 * Real.pi * Complex.I * (j : ℂ) ^ 2 / k) *
        Complex.exp (-2 * Real.pi * Complex.I * (j : ℂ) * (l : ℂ) / k) =
        Complex.exp (-2 * Real.pi * Complex.I * (j : ℂ) * ((j : ℂ) + (l : ℂ)) / k) := by
      rw [← Complex.exp_add]; congr 1; ring
    linear_combination (1 / (k : ℂ)) * Complex.exp (-2 * Real.pi * Complex.I * (j : ℂ) ^ 2 / k) *
      Complex.exp (-2 * Real.pi * Complex.I * (j : ℂ) * (l : ℂ) / k) * hs + (1 / (k : ℂ)) * hexp

/-- Generalized Husimi $Q$-function $Q_\psi^{\alpha, \beta}(z) = |\langle \psi \mid z; \alpha,
\beta\rangle|^2$. -/
def genHusimiQ {p q : ℕ} (α : Fin p → ℝ) (β : Fin q → ℝ) (ψ : BosonicFockSpace) (z : ℂ) : ℝ :=
  ‖⟪ψ, hypergeomCoherentState α β z⟫_ℂ‖ ^ 2
theorem genHusimiQ_def {p q : ℕ} (α : Fin p → ℝ) (β : Fin q → ℝ) (ψ : BosonicFockSpace) :
    genHusimiQ α β ψ = fun z : ℂ ↦ ‖⟪ψ, hypergeomCoherentState α β z⟫_ℂ‖ ^ 2 := by rfl
@[simp, grind =] theorem genHusimiQ_apply {p q : ℕ} (α : Fin p → ℝ) (β : Fin q → ℝ)
    (ψ : BosonicFockSpace) (z : ℂ) :
    genHusimiQ α β ψ z = ‖⟪ψ, hypergeomCoherentState α β z⟫_ℂ‖ ^ 2 := by rfl

/-- Nonnegativity $0 \le Q_\psi^{\alpha, \beta}(z)$ of the generalized Husimi $Q$-function. -/
theorem genHusimiQ_nonneg {p q : ℕ} (α : Fin p → ℝ) (β : Fin q → ℝ) (ψ : BosonicFockSpace)
    (z : ℂ) : 0 ≤ genHusimiQ α β ψ z := sq_nonneg _

/-- Cauchy--Schwarz bound $Q_\psi^{\alpha, \beta}(z) \le \|\psi\|^2$ on the convergence domain. -/
theorem genHusimiQ_le_norm_sq {p q : ℕ} {α : Fin p → ℝ} {β : Fin q → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j) (ψ : BosonicFockSpace) {z : ℂ}
    (hsum : Summable (fun n : ℕ ↦ (‖z‖ ^ 2) ^ n / hypergeomRho α β n)) :
    genHusimiQ α β ψ z ≤ ‖ψ‖ ^ 2 := by
  rw [genHusimiQ_apply]; refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  simpa [norm_hypergeomCoherentState hα hβ hsum] using
    norm_inner_le_norm ψ (hypergeomCoherentState α β z)

/-- Closed-form generalized Husimi $Q$-function of $|z_0, \tau / k; \alpha, \beta\rangle$. -/
theorem genHusimiQ_kerrEvolvedHCS {p q : ℕ} {α : Fin p → ℝ} {β : Fin q → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ m, 0 < β m) {Ω : ℝ} (hΩ : Ω ≠ 0) {k : ℕ} (hk : 1 ≤ k) {z₀ z : ℂ}
    (hz₀ : Summable (fun n : ℕ ↦ (‖z₀‖ ^ 2) ^ n / hypergeomRho α β n))
    (hz : Summable (fun n : ℕ ↦ (‖z‖ ^ 2) ^ n / hypergeomRho α β n)) :
    genHusimiQ α β (kerrEvolvedHCS α β Ω (kerrRevivalTime Ω / k) 2 z₀) z =
      ‖(1 / (k : ℂ)) * ∑ j ∈ Finset.range k, ∑ l ∈ Finset.range k,
          Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * ((j : ℂ) + (l : ℂ)) / k) *
            genHypergeomSeries α β
              (starRingEnd ℂ z₀ * Complex.exp (-2 * Real.pi * Complex.I * l / k) * z) /
            (Real.sqrt (genHypergeomReal α β (‖z₀‖ ^ 2) *
              genHypergeomReal α β (‖z‖ ^ 2)) : ℂ)‖ ^ 2 := by
  rw [genHusimiQ_apply, kerrEvolvedHCS_eq_circle_superposition hα hβ hΩ hk hz₀, inner_smul_left]
  congr 2; rw [show starRingEnd ℂ (1 / (k : ℂ)) = 1 / (k : ℂ) by simp]
  refine congrArg ((1 / (k : ℂ)) * ·) ?_
  rw [sum_inner]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [sum_inner]; refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hz₀_rot : Summable (fun n : ℕ ↦
      (‖z₀ * Complex.exp (2 * Real.pi * Complex.I * l / k)‖ ^ 2) ^ n / hypergeomRho α β n) :=
    hz₀.congr fun n ↦ by rw [norm_rotated_eq' k z₀ l]
  rw [inner_smul_left, inner_hypergeomCoherentState hα hβ hz₀_rot hz, norm_rotated_eq' k z₀ l]
  have hconj_phase :
      starRingEnd ℂ (Complex.exp (-2 * Real.pi * Complex.I * (j : ℂ) * ((j : ℂ) + (l : ℂ)) / k)) =
        Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * ((j : ℂ) + (l : ℂ)) / k) := by
    rw [← Complex.exp_conj]; congr 1
    simp only [map_div₀, map_mul, map_neg, map_ofNat, map_add, Complex.conj_ofReal, Complex.conj_I,
      Complex.conj_natCast]; ring
  have hconj_arg : starRingEnd ℂ (z₀ * Complex.exp (2 * Real.pi * Complex.I * l / k)) * z =
      starRingEnd ℂ z₀ * Complex.exp (-2 * Real.pi * Complex.I * l / k) * z := by
    rw [map_mul, ← Complex.exp_conj]
    refine congrArg (· * z) (congrArg (starRingEnd ℂ z₀ * ·) (congrArg Complex.exp ?_))
    simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
      Complex.conj_natCast]; ring
  rw [hconj_phase, hconj_arg]; ring

/-- Confluent ($p = 1, q = 1$) generalized Husimi $Q$-function of $|z_0, \tau / k; a, b\rangle$. -/
theorem genHusimiQ_kerrEvolvedHCS_confluent {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {Ω : ℝ} (hΩ : Ω ≠ 0) {k : ℕ} (hk : 1 ≤ k) (z₀ z : ℂ) :
    genHusimiQ ![a] ![b] (kerrEvolvedHCS ![a] ![b] Ω (kerrRevivalTime Ω / k) 2 z₀) z =
      ‖(1 / (k : ℂ)) * ∑ j ∈ Finset.range k, ∑ l ∈ Finset.range k,
          Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * ((j : ℂ) + (l : ℂ)) / k) *
            genHypergeomSeries ![a] ![b]
              (starRingEnd ℂ z₀ * Complex.exp (-2 * Real.pi * Complex.I * l / k) * z) /
            (Real.sqrt (genHypergeomReal ![a] ![b] (‖z₀‖ ^ 2) *
              genHypergeomReal ![a] ![b] (‖z‖ ^ 2)) : ℂ)‖ ^ 2 := by
  have hα : ∀ i : Fin 1, 0 < (![a] : Fin 1 → ℝ) i := Fin.forall_fin_one.mpr ha
  have hβ : ∀ j : Fin 1, 0 < (![b] : Fin 1 → ℝ) j := Fin.forall_fin_one.mpr hb
  have hsum : ∀ w : ℂ, Summable (fun n : ℕ ↦ (‖w‖ ^ 2) ^ n / hypergeomRho ![a] ![b] n) := fun w ↦
    (summable_norm_pow_div_hypergeomRho (w := ((‖w‖ ^ 2 : ℝ) : ℂ)) hα hβ
      (Or.inl (Nat.lt_succ_self 1))).congr fun n ↦ by
      rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg ‖w‖)]
  exact genHusimiQ_kerrEvolvedHCS hα hβ hΩ hk (hsum z₀) (hsum z)

/-- Fractional-revival circle coefficient $c_{k, l} = \frac{1}{k} \sum_{j=0}^{k-1}
\exp(-2\pi i j(j + l) / k)$. -/
def kerrCircleCoeff (k l : ℕ) : ℂ :=
  (1 / (k : ℂ)) * ∑ j ∈ Finset.range k,
    Complex.exp (-2 * Real.pi * Complex.I * (j : ℂ) * ((j : ℂ) + (l : ℂ)) / k)
theorem kerrCircleCoeff_def (k : ℕ) :
    kerrCircleCoeff k = fun l : ℕ ↦ (1 / (k : ℂ)) * ∑ j ∈ Finset.range k,
      Complex.exp (-2 * Real.pi * Complex.I * (j : ℂ) * ((j : ℂ) + (l : ℂ)) / k) := by rfl
@[simp, grind =] theorem kerrCircleCoeff_apply (k l : ℕ) :
    kerrCircleCoeff k l = (1 / (k : ℂ)) * ∑ j ∈ Finset.range k,
      Complex.exp (-2 * Real.pi * Complex.I * (j : ℂ) * ((j : ℂ) + (l : ℂ)) / k) := by rfl

/-- Completion-of-the-square factorization of `kerrCircleCoeff`. -/
theorem kerrCircleCoeff_eq_completed_square {k : ℕ} (hk : 1 ≤ k) (l : ℕ) :
    kerrCircleCoeff k l =
      (1 / (k : ℂ)) * Complex.exp (Real.pi * Complex.I * (l : ℂ) ^ 2 / (2 * (k : ℂ))) *
        ∑ j ∈ Finset.range k,
          Complex.exp (-2 * Real.pi * Complex.I * ((j : ℂ) + (l : ℂ) / 2) ^ 2 / k) := by
  have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [kerrCircleCoeff_apply, mul_assoc (1 / (k : ℂ)),
    Finset.mul_sum (Finset.range k) _ (Complex.exp _)]
  refine congrArg ((1 / (k : ℂ)) * ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [← Complex.exp_add]; congr 1; field_simp; ring

/-- Single-circle-sum representation $|z_0, \tau / k; \alpha, \beta\rangle = \sum_{l=0}^{k-1}
c_{k, l} |z_0 e^{2\pi i l / k}; \alpha, \beta\rangle$. -/
theorem kerrEvolvedHCS_eq_sum_kerrCircleCoeff {p q : ℕ} {α : Fin p → ℝ} {β : Fin q → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ m, 0 < β m) {Ω : ℝ} (hΩ : Ω ≠ 0) {k : ℕ} (hk : 1 ≤ k)
    {z₀ : ℂ} (hsum : Summable (fun n : ℕ ↦ (‖z₀‖ ^ 2) ^ n / hypergeomRho α β n)) :
    kerrEvolvedHCS α β Ω (kerrRevivalTime Ω / k) 2 z₀ =
      ∑ l ∈ Finset.range k, kerrCircleCoeff k l •
        hypergeomCoherentState α β (z₀ * Complex.exp (2 * Real.pi * Complex.I * l / k)) := by
  rw [kerrEvolvedHCS_eq_circle_superposition hα hβ hΩ hk hsum, Finset.sum_comm, Finset.smul_sum]
  exact Finset.sum_congr rfl fun l _ ↦ by rw [← Finset.sum_smul, smul_smul, kerrCircleCoeff_apply]

/-- Completed-square circle representation of $|z_0, \tau / k; \alpha, \beta\rangle$. -/
theorem kerrEvolvedHCS_eq_completed_square_sum {p q : ℕ} {α : Fin p → ℝ} {β : Fin q → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ m, 0 < β m) {Ω : ℝ} (hΩ : Ω ≠ 0) {k : ℕ} (hk : 1 ≤ k)
    {z₀ : ℂ} (hsum : Summable (fun n : ℕ ↦ (‖z₀‖ ^ 2) ^ n / hypergeomRho α β n)) :
    kerrEvolvedHCS α β Ω (kerrRevivalTime Ω / k) 2 z₀ =
      ∑ l ∈ Finset.range k,
        ((1 / (k : ℂ)) * Complex.exp (Real.pi * Complex.I * (l : ℂ) ^ 2 / (2 * (k : ℂ))) *
          ∑ j ∈ Finset.range k,
            Complex.exp (-2 * Real.pi * Complex.I * ((j : ℂ) + (l : ℂ) / 2) ^ 2 / k)) •
          hypergeomCoherentState α β (z₀ * Complex.exp (2 * Real.pi * Complex.I * l / k)) := by
  rw [kerrEvolvedHCS_eq_sum_kerrCircleCoeff hα hβ hΩ hk hsum]
  exact Finset.sum_congr rfl fun l _ ↦ by rw [kerrCircleCoeff_eq_completed_square hk l]

/-- Bridge expressing `kerrCircleCoeff k l` via `GaussSum.genQuadGaussSum (-1) (-l) k`. -/
theorem kerrCircleCoeff_eq_genQuadGaussSum (k l : ℕ) :
    kerrCircleCoeff k l = (1 / (k : ℂ)) * GaussSum.genQuadGaussSum (-1) (-(l : ℤ)) (k : ℤ) := by
  rw [kerrCircleCoeff_apply, GaussSum.genQuadGaussSum_def, Int.natAbs_natCast, Int.cast_natCast]
  exact congrArg ((1 / (k : ℂ)) * ·) (Finset.sum_congr rfl fun j _ ↦ by congr 1; push_cast; ring)

/-! ### 3. Three-Regime Component Classification and Special Cases $k = 1, 2, 6$ -/

private lemma coprime_neg_one (k : ℕ) : Nat.Coprime (-1 : ℤ).natAbs k := Nat.coprime_one_left k

private lemma inv_mul_sqrt_two_mul {k : ℕ} (hk : 1 ≤ k) :
    (1 / (k : ℝ)) * Real.sqrt (2 * (k : ℝ)) = Real.sqrt (2 / (k : ℝ)) := by
  have : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
  rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; field_simp

private lemma sum_range_two_mul {E : Type*} [AddCommMonoid E] (f : ℕ → E) (m : ℕ) :
    ∑ l ∈ Finset.range (2 * m), f l = ∑ r ∈ Finset.range m, (f (2 * r) + f (2 * r + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
    ac_rfl

private lemma card_filter_two_mul {m : ℕ} (P : ℕ → Prop) [DecidablePred P]
    (h : ∀ r, (P (2 * r) ∧ ¬ P (2 * r + 1)) ∨ (¬ P (2 * r) ∧ P (2 * r + 1))) :
    ({l ∈ Finset.range (2 * m) | P l}).card = m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, Finset.range_add_one, Finset.range_add_one,
      Finset.filter_insert, Finset.filter_insert]
    have hm1 : 2 * m + 1 ∉ {l ∈ Finset.range (2 * m) | P l} := by simp
    have hm0 : 2 * m ∉ {l ∈ Finset.range (2 * m) | P l} := by simp
    rcases h m with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> simp [h0, h1, hm0, hm1, ih]

/-- Regime (a), odd $k$: every coefficient `kerrCircleCoeff k l` has modulus $1 / \sqrt{k}$. -/
theorem norm_kerrCircleCoeff_of_odd {k : ℕ} (hk : Odd k) (l : ℕ) :
    ‖kerrCircleCoeff k l‖ = 1 / Real.sqrt k := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk.pos
  rw [kerrCircleCoeff_eq_genQuadGaussSum k l, norm_mul,
    GaussSum.norm_genQuadGaussSum_of_odd (a := -1) (-(l : ℤ)) hk (coprime_neg_one k),
    one_div, norm_inv, Complex.norm_natCast]
  have : Real.sqrt k ≠ 0 := (Real.sqrt_pos.mpr hk_pos).ne'
  field_simp; exact Real.sq_sqrt hk_pos.le

/-- Regime (a), odd $k$: every coefficient `kerrCircleCoeff k l` is nonzero. -/
theorem kerrCircleCoeff_ne_zero_of_odd {k : ℕ} (hk : Odd k) (l : ℕ) : kerrCircleCoeff k l ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_kerrCircleCoeff_of_odd hk l]
  have : (0 : ℝ) < k := Nat.cast_pos.mpr hk.pos; positivity

/-- Regime (a), odd $k$: all $m = k$ components in `Finset.range k` are active. -/
theorem card_active_kerrCircleCoeff_of_odd {k : ℕ} (hk : Odd k) :
    ({l ∈ Finset.range k | kerrCircleCoeff k l ≠ 0}).card = k := by
  rw [Finset.filter_true_of_mem (fun l _ ↦ kerrCircleCoeff_ne_zero_of_odd hk l), Finset.card_range]

private lemma even_kerrCircleCoeff_zero {k l : ℕ} (heven : Even k)
    (hmod : ((k : ℤ) / 2) % 2 ≠ (-(l : ℤ)) % 2) : kerrCircleCoeff k l = 0 := by
  rw [kerrCircleCoeff_eq_genQuadGaussSum k l,
    GaussSum.genQuadGaussSum_eq_zero_of_even_of_half_not_modEq (a := -1) (b := -(l : ℤ))
      heven (coprime_neg_one k) hmod, mul_zero]

private lemma even_kerrCircleCoeff_norm {k l : ℕ} (hk : 1 ≤ k) (heven : Even k)
    (hmod : ((k : ℤ) / 2) % 2 = (-(l : ℤ)) % 2) :
    ‖kerrCircleCoeff k l‖ = Real.sqrt (2 / (k : ℝ)) ∧ kerrCircleCoeff k l ≠ 0 := by
  have hn : ‖kerrCircleCoeff k l‖ = Real.sqrt (2 / (k : ℝ)) := by
    rw [kerrCircleCoeff_eq_genQuadGaussSum k l, norm_mul,
      GaussSum.norm_genQuadGaussSum_of_even_of_half_modEq (a := -1) (b := -(l : ℤ))
        heven (coprime_neg_one k) hmod,
      one_div, norm_inv, Complex.norm_natCast, ← one_div, inv_mul_sqrt_two_mul hk]
  have : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  exact ⟨hn, norm_ne_zero_iff.mp (by rw [hn]; positivity)⟩

/-- Regime (b), $4 \mid k$: odd-indexed coefficients vanish, even-indexed coefficients have
modulus $\sqrt{2 / k} \ne 0$, and $m = k / 2$ components in `Finset.range k` are active. -/
theorem kerrCircleCoeff_of_four_dvd {k : ℕ} (hk : 1 ≤ k) (hk4 : 4 ∣ k) :
    (∀ l, Odd l → kerrCircleCoeff k l = 0) ∧
      (∀ l, Even l → ‖kerrCircleCoeff k l‖ = Real.sqrt (2 / (k : ℝ)) ∧
        kerrCircleCoeff k l ≠ 0) ∧
      ({l ∈ Finset.range k | kerrCircleCoeff k l ≠ 0}).card = k / 2 := by
  obtain ⟨m, rfl⟩ := hk4
  have hev : Even (4 * m) := ⟨2 * m, by omega⟩
  have hodd : ∀ l, Odd l → kerrCircleCoeff (4 * m) l = 0 :=
    fun _ ⟨r, hr⟩ ↦ hr ▸ even_kerrCircleCoeff_zero hev (by omega)
  have hevn : ∀ l, Even l → ‖kerrCircleCoeff (4 * m) l‖ = Real.sqrt (2 / ((4 * m : ℕ) : ℝ)) ∧
      kerrCircleCoeff (4 * m) l ≠ 0 :=
    fun _ ⟨r, hr⟩ ↦ hr ▸ even_kerrCircleCoeff_norm hk hev (by omega)
  refine ⟨hodd, hevn, ?_⟩
  have hcard := card_filter_two_mul (m := 2 * m) (fun l ↦ kerrCircleCoeff (4 * m) l ≠ 0)
    fun r ↦ Or.inl ⟨(hevn (2 * r) ⟨r, by omega⟩).2, not_not.mpr (hodd (2 * r + 1) ⟨r, rfl⟩)⟩
  rwa [show 2 * (2 * m) = 4 * m by ring, show 2 * m = 4 * m / 2 by omega] at hcard

/-- Regime (b) active-component expansion at the $(k / 2)$-th roots of unity multiplied by $z_0$. -/
theorem kerrEvolvedHCS_of_four_dvd {p q : ℕ} {α : Fin p → ℝ} {β : Fin q → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ n, 0 < β n) {Ω : ℝ} (hΩ : Ω ≠ 0)
    {k : ℕ} (hk : 1 ≤ k) (hk4 : 4 ∣ k) {z₀ : ℂ}
    (hsum : Summable (fun n : ℕ ↦ (‖z₀‖ ^ 2) ^ n / hypergeomRho α β n)) :
    kerrEvolvedHCS α β Ω (kerrRevivalTime Ω / k) 2 z₀ =
      ∑ r ∈ Finset.range (k / 2), kerrCircleCoeff k (2 * r) •
        hypergeomCoherentState α β
          (z₀ * Complex.exp (2 * Real.pi * Complex.I * r / (k / 2 : ℕ))) := by
  have hodd := (kerrCircleCoeff_of_four_dvd hk hk4).1
  obtain ⟨m, rfl⟩ := hk4
  have h4m : 4 * m = 2 * (2 * m) := by ring
  rw [kerrEvolvedHCS_eq_sum_kerrCircleCoeff hα hβ hΩ hk hsum]
  conv_lhs => rw [h4m, sum_range_two_mul]
  rw [show 4 * m / 2 = 2 * m by omega]; refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← h4m, hodd (2 * r + 1) ⟨r, rfl⟩, zero_smul, add_zero]
  refine congrArg (kerrCircleCoeff (4 * m) (2 * r) • ·)
    (congrArg (hypergeomCoherentState α β) (congrArg (z₀ * ·) (congrArg Complex.exp ?_)))
  have : ((2 * m : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  push_cast; field_simp; ring

/-- Regime (c), $2 \mid k$ and $4 \nmid k$: even-indexed coefficients vanish, odd-indexed
coefficients have modulus $\sqrt{2 / k} \ne 0$, and $m = k / 2$ components are active. -/
theorem kerrCircleCoeff_of_even_not_four_dvd {k : ℕ} (hk2 : Even k) (hk4 : ¬ 4 ∣ k) :
    (∀ l, Even l → kerrCircleCoeff k l = 0) ∧
      (∀ l, Odd l → ‖kerrCircleCoeff k l‖ = Real.sqrt (2 / (k : ℝ)) ∧
        kerrCircleCoeff k l ≠ 0) ∧
      ({l ∈ Finset.range k | kerrCircleCoeff k l ≠ 0}).card = k / 2 := by
  obtain ⟨q0, hq0⟩ := hk2
  obtain ⟨m, rfl⟩ : Odd q0 := Nat.not_even_iff_odd.mp fun ⟨s, hs⟩ ↦ hk4 ⟨s, by omega⟩
  obtain rfl : k = 2 * (2 * m + 1) := by omega
  have hk1 : 1 ≤ 2 * (2 * m + 1) := by omega
  have hev : Even (2 * (2 * m + 1)) := ⟨2 * m + 1, by omega⟩
  have hevn : ∀ l, Even l → kerrCircleCoeff (2 * (2 * m + 1)) l = 0 :=
    fun _ ⟨r, hr⟩ ↦ hr ▸ even_kerrCircleCoeff_zero hev (by omega)
  have hodd : ∀ l, Odd l → ‖kerrCircleCoeff (2 * (2 * m + 1)) l‖ =
      Real.sqrt (2 / ((2 * (2 * m + 1) : ℕ) : ℝ)) ∧ kerrCircleCoeff (2 * (2 * m + 1)) l ≠ 0 :=
    fun _ ⟨r, hr⟩ ↦ hr ▸ even_kerrCircleCoeff_norm hk1 hev (by omega)
  refine ⟨hevn, hodd, ?_⟩
  rw [show 2 * (2 * m + 1) / 2 = 2 * m + 1 by omega]
  exact card_filter_two_mul (fun l ↦ kerrCircleCoeff (2 * (2 * m + 1)) l ≠ 0) fun r ↦ Or.inr
    ⟨not_not.mpr (hevn (2 * r) ⟨r, by omega⟩), (hodd (2 * r + 1) ⟨r, rfl⟩).2⟩

/-- Regime (c) active-component expansion at the $(k / 2)$-th roots of unity rotated by
$e^{2\pi i / k}$. -/
theorem kerrEvolvedHCS_of_even_not_four_dvd {p q : ℕ} {α : Fin p → ℝ} {β : Fin q → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ n, 0 < β n) {Ω : ℝ} (hΩ : Ω ≠ 0)
    {k : ℕ} (hk2 : Even k) (hk4 : ¬ 4 ∣ k) {z₀ : ℂ}
    (hsum : Summable (fun n : ℕ ↦ (‖z₀‖ ^ 2) ^ n / hypergeomRho α β n)) :
    kerrEvolvedHCS α β Ω (kerrRevivalTime Ω / k) 2 z₀ =
      ∑ r ∈ Finset.range (k / 2), kerrCircleCoeff k (2 * r + 1) •
        hypergeomCoherentState α β
          (z₀ * Complex.exp (2 * Real.pi * Complex.I / k) *
            Complex.exp (2 * Real.pi * Complex.I * r / (k / 2 : ℕ))) := by
  have heven := (kerrCircleCoeff_of_even_not_four_dvd hk2 hk4).1
  obtain ⟨m, hm⟩ := hk2
  have hm_pos : 1 ≤ m := by by_contra h; exact hk4 ⟨0, by omega⟩
  have hk_eq : k = 2 * m := by omega
  rw [kerrEvolvedHCS_eq_sum_kerrCircleCoeff hα hβ hΩ (by omega) hsum]
  conv_lhs => rw [hk_eq, sum_range_two_mul]
  rw [show k / 2 = m by omega]; refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← hk_eq, heven (2 * r) ⟨r, by omega⟩, zero_smul, zero_add]
  congr 2; rw [mul_assoc z₀, ← Complex.exp_add]; congr 2
  have : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hk_eq]; push_cast; field_simp; ring

/-- At $k = 6$, the $3$ active components of $|z_0, \tau / 6; \alpha, \beta\rangle$ sit at the
$3$-rd roots of unity multiplied by $z_0$ and rotated by $\pi / 3$. -/
theorem kerrEvolvedHCS_six {p q : ℕ} {α : Fin p → ℝ} {β : Fin q → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ m, 0 < β m) {Ω : ℝ} (hΩ : Ω ≠ 0) {z₀ : ℂ}
    (hsum : Summable (fun n : ℕ ↦ (‖z₀‖ ^ 2) ^ n / hypergeomRho α β n)) :
    kerrEvolvedHCS α β Ω (kerrRevivalTime Ω / (6 : ℕ)) 2 z₀ =
      ∑ r ∈ Finset.range 3, kerrCircleCoeff 6 (2 * r + 1) •
        hypergeomCoherentState α β
          (z₀ * Complex.exp (Real.pi * Complex.I / 3) *
            Complex.exp (2 * Real.pi * Complex.I * r / (3 : ℕ))) := by
  rw [kerrEvolvedHCS_of_even_not_four_dvd hα hβ hΩ (by decide) (by decide) hsum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  refine congrArg (kerrCircleCoeff 6 (2 * r + 1) • ·)
    (congrArg (hypergeomCoherentState α β)
      (congrArg (· * Complex.exp (2 * Real.pi * Complex.I * r / (3 : ℕ)))
        (congrArg (z₀ * ·) (congrArg Complex.exp ?_))))
  push_cast; ring

/-- Complete revival at $k = 1$: $|z_0, \tau / 1; \alpha, \beta\rangle =
|z_0; \alpha, \beta\rangle$. -/
theorem kerrEvolvedHCS_one {p q : ℕ} (α : Fin p → ℝ) (β : Fin q → ℝ)
    {Ω : ℝ} (hΩ : Ω ≠ 0) (κ : ℕ) (z₀ : ℂ) :
    kerrEvolvedHCS α β Ω (kerrRevivalTime Ω / (1 : ℕ)) κ z₀ = hypergeomCoherentState α β z₀ := by
  simpa using kerrEvolvedHCS_revival α β hΩ κ z₀

/-- Half-revival parity reversal at $k = 2$:
$|z_0, \tau / 2; \alpha, \beta\rangle = |-z_0; \alpha, \beta\rangle$. -/
theorem kerrEvolvedHCS_two {p q : ℕ} {α : Fin p → ℝ} {β : Fin q → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ m, 0 < β m) {Ω : ℝ} (hΩ : Ω ≠ 0) {z₀ : ℂ}
    (hsum : Summable (fun n : ℕ ↦ (‖z₀‖ ^ 2) ^ n / hypergeomRho α β n)) :
    kerrEvolvedHCS α β Ω (kerrRevivalTime Ω / (2 : ℕ)) 2 z₀ =
      hypergeomCoherentState α β (-z₀) := by
  rw [kerrEvolvedHCS_of_even_not_four_dvd hα hβ hΩ (by decide) (by decide) hsum]
  simp only [show (2 : ℕ) / 2 = 1 by decide, Finset.sum_range_one, mul_zero, zero_add]
  have hc1 : kerrCircleCoeff 2 1 = 1 := by
    rw [kerrCircleCoeff_apply, Finset.sum_range_succ, Finset.sum_range_one,
      show -2 * (Real.pi : ℂ) * Complex.I * (1 : ℕ) * ((1 : ℕ) + (1 : ℕ)) / (2 : ℕ) =
        ((-1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_int_mul_two_pi_mul_I]; simp; norm_num
  have hrot : z₀ * Complex.exp (2 * Real.pi * Complex.I / (2 : ℕ)) *
      Complex.exp (2 * Real.pi * Complex.I * (0 : ℕ) / (1 : ℕ)) = -z₀ := by
    simp only [Nat.cast_zero, mul_zero, zero_div, Complex.exp_zero, mul_one, Nat.cast_ofNat]
    rw [show 2 * (Real.pi : ℂ) * Complex.I / 2 = Real.pi * Complex.I by ring,
      Complex.exp_pi_mul_I]; ring
  rw [hc1, hrot, one_smul]

/-! ### 4. Confluent Radial Width Profiles and Variance Ordering -/

/-- Confluent parameter-cancellation identity ${}_1 F_1(a, a; x) = \exp(x)$ for $a > 0$. -/
theorem confluent_self_genHypergeomReal_eq_exp {a : ℝ} (ha : 0 < a) (x : ℝ) :
    genHypergeomReal ![a] ![a] x = Real.exp x := by
  rw [genHypergeomReal_def, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  exact tsum_congr fun n ↦ by
    rw [hypergeomRho_singleton_singleton, mul_div_cancel_right₀ _ (ascPochhammer_pos n a ha).ne']

/-- Unnormalized confluent radial width kernel $g_{a, b}(x) = {}_1 F_1(a, b; x^2)^{-1/2}$. -/
def confluentProfileKernel (a b x : ℝ) : ℝ := (Real.sqrt (genHypergeomReal ![a] ![b] (x ^ 2)))⁻¹
theorem confluentProfileKernel_def (a b : ℝ) :
    confluentProfileKernel a b = fun x : ℝ ↦ (Real.sqrt (genHypergeomReal ![a] ![b] (x ^ 2)))⁻¹ :=
  by rfl
@[simp, grind =] theorem confluentProfileKernel_apply (a b x : ℝ) :
    confluentProfileKernel a b x = (Real.sqrt (genHypergeomReal ![a] ![b] (x ^ 2)))⁻¹ := by rfl

/-- Normalization constant $\mathcal{N}_{a, b} = \int_{-\infty}^\infty g_{a, b}(x)\,dx$. -/
def confluentProfileNorm (a b : ℝ) : ℝ := ∫ x : ℝ, confluentProfileKernel a b x
theorem confluentProfileNorm_def (a b : ℝ) :
    confluentProfileNorm a b = ∫ x : ℝ, confluentProfileKernel a b x := by rfl

/-- Normalized confluent radial density $f_{a, b}(x) = g_{a, b}(x) / \mathcal{N}_{a, b}$. -/
def confluentProfilePDF (a b x : ℝ) : ℝ := confluentProfileKernel a b x / confluentProfileNorm a b
theorem confluentProfilePDF_def (a b : ℝ) :
    confluentProfilePDF a b = fun x : ℝ ↦ confluentProfileKernel a b x / confluentProfileNorm a b :=
  by rfl
@[simp, grind =] theorem confluentProfilePDF_apply (a b x : ℝ) :
    confluentProfilePDF a b x = confluentProfileKernel a b x / confluentProfileNorm a b := by rfl

/-- Variance $\sigma_{a, b}^2 = \int_{-\infty}^\infty x^2 f_{a, b}(x)\,dx$ of `confluentProfilePDF`.
-/
def confluentProfileVar (a b : ℝ) : ℝ := ∫ x : ℝ, x ^ 2 * confluentProfilePDF a b x
theorem confluentProfileVar_def (a b : ℝ) :
    confluentProfileVar a b = ∫ x : ℝ, x ^ 2 * confluentProfilePDF a b x := by rfl

private lemma summable_confluent_real {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (y : ℝ) :
    Summable (fun n : ℕ ↦ y ^ n / hypergeomRho ![a] ![b] n) := by
  have hα : ∀ i : Fin 1, 0 < (![a] : Fin 1 → ℝ) i := Fin.forall_fin_one.mpr ha
  have hβ : ∀ j : Fin 1, 0 < (![b] : Fin 1 → ℝ) j := Fin.forall_fin_one.mpr hb
  have habs := (summable_norm_pow_div_hypergeomRho (w := (y : ℂ)) hα hβ
    (Or.inl (Nat.lt_succ_self 1))).congr fun n ↦ by rw [Complex.norm_real, Real.norm_eq_abs]
  exact Summable.of_norm_bounded habs fun n ↦ by
    rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos (hypergeomRho_pos hα hβ n)]

private lemma continuous_confluent_genHypergeomReal {a b : ℝ} (hb : 0 < b) :
    Continuous (genHypergeomReal ![a] ![b]) := by
  have hfun : genHypergeomReal ![a] ![b] = fun y : ℝ ↦
      ((∏ j : Fin 1, Complex.Gamma (![b] j)) * Complex.regularizedHGFun
        (Finset.univ.val.map fun i : Fin 1 ↦ ((![a] i : ℝ) : ℂ))
        (Finset.univ.val.map fun j : Fin 1 ↦ ((![b] j : ℝ) : ℂ)) (y : ℂ)).re := by
    ext y; rw [← Complex.ofReal_re (genHypergeomReal ![a] ![b] y), ← genHypergeomSeries_ofReal,
      genHypergeomSeries_eq_prod_gamma_mul_regularizedHGFun (Fin.forall_fin_one.mpr hb)]
  rw [hfun]; exact Complex.continuous_re.comp (continuous_const.mul
    (continuous_iff_continuousAt.mpr fun y ↦
      (Complex.analyticAt_regularizedHGFun_of_card_le (by simp) (y : ℂ)).continuousAt.comp
        Complex.continuous_ofReal.continuousAt))

/-- Continuity of `confluentProfileKernel a b` for $a > 0, b > 0$. -/
theorem continuous_confluentProfileKernel {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Continuous (confluentProfileKernel a b) := by
  rw [confluentProfileKernel_def]
  exact Continuous.inv₀ (Real.continuous_sqrt.comp
    ((continuous_confluent_genHypergeomReal hb).comp (continuous_pow 2))) fun x ↦
    Real.sqrt_ne_zero'.mpr (genHypergeomReal_pos (sq_nonneg x) (Fin.forall_fin_one.mpr ha)
      (Fin.forall_fin_one.mpr hb) (summable_confluent_real ha hb (x ^ 2)))

/-- Strict positivity of `confluentProfileKernel a b x` for $a > 0, b > 0$. -/
theorem confluentProfileKernel_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : ℝ) :
    0 < confluentProfileKernel a b x := by
  rw [confluentProfileKernel_apply]
  exact inv_pos.mpr (Real.sqrt_pos.mpr (genHypergeomReal_pos (sq_nonneg x)
    (Fin.forall_fin_one.mpr ha) (Fin.forall_fin_one.mpr hb)
    (summable_confluent_real ha hb (x ^ 2))))

private lemma integrable_of_le_one_add_sq_kernel {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {f : ℝ → ℝ}
    (hf_cont : Continuous f) (hf_nonneg : ∀ x, 0 ≤ f x)
    (hf_le : ∀ x, f x ≤ (1 + x ^ 2) * confluentProfileKernel a b x) : Integrable f := by
  have hα : ∀ i : Fin 1, 0 < (![a] : Fin 1 → ℝ) i := Fin.forall_fin_one.mpr ha
  have hβ : ∀ j : Fin 1, 0 < (![b] : Fin 1 → ℝ) j := Fin.forall_fin_one.mpr hb
  let c₄ : ℝ := 1 / hypergeomRho ![a] ![b] 4
  have hm : 0 < min 1 c₄ := lt_min one_pos (div_pos one_pos (hypergeomRho_pos hα hβ 4))
  set C : ℝ := (Real.sqrt (min 1 c₄ / 8))⁻¹
  have hmaj : Integrable (fun x : ℝ ↦ C * (1 + x ^ 2)⁻¹) := by
    simpa using (integrable_inv_one_add_mul_sq one_ne_zero).const_mul C
  refine hmaj.mono' hf_cont.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (hf_nonneg x)]; refine (hf_le x).trans ?_
  have hle := Summable.sum_le_tsum ({0, 4} : Finset ℕ)
    (fun n _ ↦ div_nonneg (pow_nonneg (sq_nonneg x) n) (hypergeomRho_pos hα hβ n).le)
    (summable_confluent_real ha hb (x ^ 2))
  rw [Finset.sum_pair (by decide : (0 : ℕ) ≠ 4), pow_zero, hypergeomRho_zero, div_one] at hle
  have hs1 : (1 + x ^ 2) ^ 2 ≤ 2 * (1 + (x ^ 2) ^ 2) := by nlinarith [sq_nonneg (1 - x ^ 2)]
  have hs4 : (1 + x ^ 2) ^ 4 ≤ 8 * (1 + (x ^ 2) ^ 4) := by
    nlinarith [pow_le_pow_left₀ (by positivity) hs1 2, sq_nonneg (1 - (x ^ 2) ^ 2)]
  have hlow : (Real.sqrt (min 1 c₄ / 8) * (1 + x ^ 2) ^ 2) ^ 2 ≤
      genHypergeomReal ![a] ![b] (x ^ 2) := by
    rw [mul_pow, Real.sq_sqrt (by positivity), genHypergeomReal_def]
    have hc4 : (x ^ 2) ^ 4 / hypergeomRho ![a] ![b] 4 = c₄ * (x ^ 2) ^ 4 := by dsimp [c₄]; ring
    nlinarith [show 0 ≤ (x ^ 2) ^ 4 by positivity, min_le_left 1 c₄, min_le_right 1 c₄, hc4]
  have hinv : confluentProfileKernel a b x ≤ C * ((1 + x ^ 2) ^ 2)⁻¹ := by
    rw [confluentProfileKernel_apply, ← mul_inv]; refine inv_anti₀ (by positivity) ?_
    rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt (min 1 c₄ / 8) * (1 + x ^ 2) ^ 2)]
    exact Real.sqrt_le_sqrt hlow
  have h1 : 0 < 1 + x ^ 2 := by positivity
  exact (mul_le_mul_of_nonneg_left hinv h1.le).trans_eq (by rw [sq]; field_simp)

/-- Integrability of `confluentProfileKernel a b` on $\mathbb{R}$ for $a > 0, b > 0$. -/
theorem integrable_confluentProfileKernel {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Integrable (confluentProfileKernel a b) :=
  integrable_of_le_one_add_sq_kernel ha hb (continuous_confluentProfileKernel ha hb)
    (fun x ↦ (confluentProfileKernel_pos ha hb x).le) fun x ↦ by
    nlinarith [sq_nonneg x, (confluentProfileKernel_pos ha hb x).le]

/-- Integrability of $x \mapsto x^2 g_{a, b}(x)$ on $\mathbb{R}$ for $a > 0, b > 0$. -/
theorem integrable_sq_mul_confluentProfileKernel {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Integrable (fun x : ℝ ↦ x ^ 2 * confluentProfileKernel a b x) :=
  integrable_of_le_one_add_sq_kernel ha hb
    ((continuous_pow 2).mul (continuous_confluentProfileKernel ha hb))
    (fun x ↦ mul_nonneg (sq_nonneg x) (confluentProfileKernel_pos ha hb x).le) fun x ↦ by
    nlinarith [(confluentProfileKernel_pos ha hb x).le]

/-- Strict positivity $\mathcal{N}_{a, b} > 0$ for $a > 0, b > 0$. -/
theorem confluentProfileNorm_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 < confluentProfileNorm a b :=
  integral_pos_of_integrable_nonneg_ne_zero (x := 0) (continuous_confluentProfileKernel ha hb)
    (integrable_confluentProfileKernel ha hb) (fun x ↦ (confluentProfileKernel_pos ha hb x).le)
    (confluentProfileKernel_pos ha hb 0).ne'

/-- Unit total mass $\int_{-\infty}^\infty f_{a, b}(x)\,dx = 1$ for $a > 0, b > 0$. -/
theorem integral_confluentProfilePDF_eq_one {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ x : ℝ, confluentProfilePDF a b x = 1 := by
  simp_rw [confluentProfilePDF_apply, div_eq_mul_inv]
  rw [integral_mul_const, ← confluentProfileNorm_def,
    mul_inv_cancel₀ (confluentProfileNorm_pos ha hb).ne']

/-- Integrability of $x \mapsto x^2 f_{a, b}(x)$ on $\mathbb{R}$ for $a > 0, b > 0$. -/
theorem integrable_sq_mul_confluentProfilePDF {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Integrable (fun x : ℝ ↦ x ^ 2 * confluentProfilePDF a b x) := by
  have heq : (fun x : ℝ ↦ x ^ 2 * confluentProfilePDF a b x) =
      fun x : ℝ ↦ (x ^ 2 * confluentProfileKernel a b x) / confluentProfileNorm a b := by
    ext x; rw [confluentProfilePDF_apply]; ring
  rw [heq]; exact (integrable_sq_mul_confluentProfileKernel ha hb).div_const _

/-- For $a = b > 0$, the confluent normalization constant equals $\sqrt{2 \pi}$. -/
theorem confluentProfileNorm_self {a : ℝ} (ha : 0 < a) :
    confluentProfileNorm a a = Real.sqrt (2 * Real.pi) := by
  have hker : confluentProfileKernel a a = fun x : ℝ ↦ Real.exp (-(1 / 2) * x ^ 2) := by
    ext x; rw [confluentProfileKernel_apply, confluent_self_genHypergeomReal_eq_exp ha,
      show Real.exp (x ^ 2) = (Real.exp ((1 / 2) * x ^ 2)) ^ 2 by
        rw [sq (Real.exp _), ← Real.exp_add]; congr 1; ring,
      Real.sqrt_sq (Real.exp_pos _).le, ← Real.exp_neg]; congr 1; ring
  rw [confluentProfileNorm_def, hker, integral_gaussian (1 / 2)]; congr 1; ring

/-- For $a = b > 0$, `confluentProfilePDF a a` equals `ProbabilityTheory.gaussianPDFReal 0 1`. -/
theorem confluentProfilePDF_self_eq_gaussianPDFReal {a : ℝ} (ha : 0 < a) (x : ℝ) :
    confluentProfilePDF a a x = ProbabilityTheory.gaussianPDFReal 0 1 x := by
  rw [confluentProfilePDF_apply, confluentProfileNorm_self ha, confluentProfileKernel_apply,
    confluent_self_genHypergeomReal_eq_exp ha, ProbabilityTheory.gaussianPDFReal_def,
    show Real.exp (x ^ 2) = (Real.exp (x ^ 2 / 2)) ^ 2 by
      rw [sq (Real.exp _), ← Real.exp_add]; congr 1; ring,
    Real.sqrt_sq (Real.exp_pos _).le, ← Real.exp_neg]
  simp only [NNReal.coe_one, mul_one, sub_zero, div_eq_inv_mul]; congr 2; ring

/-- For $a = b > 0$, the variance of the confluent radial profile is $\sigma_{a, a}^2 = 1$. -/
theorem confluentProfileVar_self {a : ℝ} (ha : 0 < a) : confluentProfileVar a a = 1 := by
  rw [confluentProfileVar_def]
  have hfun : (fun x : ℝ ↦ x ^ 2 * confluentProfilePDF a a x) =
      fun x : ℝ ↦ ProbabilityTheory.gaussianPDFReal 0 1 x • x ^ 2 := by
    ext x; rw [confluentProfilePDF_self_eq_gaussianPDFReal ha x, smul_eq_mul, mul_comm]
  rw [hfun, ← ProbabilityTheory.integral_gaussianReal_eq_integral_smul one_ne_zero]
  have hvar := ProbabilityTheory.variance_id_gaussianReal (μ := 0) (v := 1)
  rw [ProbabilityTheory.variance_eq_integral aemeasurable_id] at hvar
  simpa [ProbabilityTheory.integral_id_gaussianReal] using hvar

/-- Unit variance $\sigma_{1, 1}^2 = 1$ in the Poissonian confluent case $\alpha = \beta = 1$. -/
@[simp] theorem confluentProfileVar_one_one : confluentProfileVar 1 1 = 1 :=
  confluentProfileVar_self zero_lt_one

private lemma confluentProfileVar_lt_of_ratio_strictMono {a₁ b₁ a₂ b₂ : ℝ}
    (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (ha₂ : 0 < a₂) (hb₂ : 0 < b₂)
    (hr : ∀ ⦃x y : ℝ⦄, 0 ≤ x → x < y →
      confluentProfileKernel a₂ b₂ x / confluentProfileKernel a₁ b₁ x <
        confluentProfileKernel a₂ b₂ y / confluentProfileKernel a₁ b₁ y) :
    confluentProfileVar a₁ b₁ < confluentProfileVar a₂ b₂ := by
  let p₁ := confluentProfilePDF a₁ b₁
  let p₂ := confluentProfilePDF a₂ b₂
  have hp₁_pos : ∀ x, 0 < p₁ x := fun x ↦
    div_pos (confluentProfileKernel_pos ha₁ hb₁ x) (confluentProfileNorm_pos ha₁ hb₁)
  have hp_abs : ∀ a b x, confluentProfilePDF a b |x| = confluentProfilePDF a b x :=
    fun a b x ↦ by simp [confluentProfilePDF_apply]
  have hp_ratio : ∀ ⦃x y : ℝ⦄, 0 ≤ x → x < y → p₂ x / p₁ x < p₂ y / p₁ y := fun x y hx hxy ↦ by
    have hfac : ∀ t, p₂ t / p₁ t = (confluentProfileNorm a₁ b₁ / confluentProfileNorm a₂ b₂) *
        (confluentProfileKernel a₂ b₂ t / confluentProfileKernel a₁ b₁ t) := fun t ↦ by
      dsimp only [p₁, p₂]
      rw [confluentProfilePDF_apply, confluentProfilePDF_apply]
      have hn1 := (confluentProfileNorm_pos ha₁ hb₁).ne'
      have hn2 := (confluentProfileNorm_pos ha₂ hb₂).ne'
      have hk1 := (confluentProfileKernel_pos ha₁ hb₁ t).ne'
      field_simp
    rw [hfac x, hfac y]; exact mul_lt_mul_of_pos_left (hr hx hxy)
      (div_pos (confluentProfileNorm_pos ha₁ hb₁) (confluentProfileNorm_pos ha₂ hb₂))
  have hv₁_pos : 0 < confluentProfileVar a₁ b₁ :=
    integral_pos_of_integrable_nonneg_ne_zero (x := 1)
      ((continuous_pow 2).mul ((continuous_confluentProfileKernel ha₁ hb₁).div_const _))
      (integrable_sq_mul_confluentProfilePDF ha₁ hb₁)
      (fun x ↦ mul_nonneg (sq_nonneg x) (hp₁_pos x).le)
      (by rw [one_pow, one_mul]; exact (hp₁_pos 1).ne')
  set c : ℝ := Real.sqrt (confluentProfileVar a₁ b₁)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr hv₁_pos
  have hc_sq : c ^ 2 = confluentProfileVar a₁ b₁ := Real.sq_sqrt hv₁_pos.le
  set κ : ℝ := p₂ c / p₁ c
  have hp₁_int : Integrable p₁ := (integrable_confluentProfileKernel ha₁ hb₁).div_const _
  have hp₂_int : Integrable p₂ := (integrable_confluentProfileKernel ha₂ hb₂).div_const _
  have hi1 : Integrable (fun x ↦ x ^ 2 * p₂ x - c ^ 2 * p₂ x) :=
    (integrable_sq_mul_confluentProfilePDF ha₂ hb₂).sub (hp₂_int.const_mul _)
  have hi2 : Integrable (fun x ↦ κ * (x ^ 2 * p₁ x - c ^ 2 * p₁ x)) :=
    ((integrable_sq_mul_confluentProfilePDF ha₁ hb₁).sub (hp₁_int.const_mul _)).const_mul _
  have hg_eq : (fun x ↦ (x ^ 2 - c ^ 2) * (p₂ x - κ * p₁ x)) =
      fun x ↦ (x ^ 2 * p₂ x - c ^ 2 * p₂ x) - κ * (x ^ 2 * p₁ x - c ^ 2 * p₁ x) := by ext x; ring
  have hg_nonneg : ∀ x, 0 ≤ (x ^ 2 - c ^ 2) * (p₂ x - κ * p₁ x) := fun x ↦ by
    rcases lt_trichotomy |x| c with hlt | heq | hgt
    · have hratio := hp_ratio (abs_nonneg x) hlt
      dsimp only [p₁, p₂] at hratio
      rw [hp_abs, hp_abs, div_lt_iff₀ (hp₁_pos x)] at hratio
      exact (mul_pos_of_neg_of_neg (sub_neg.mpr
        (by rw [← sq_abs x]; exact pow_lt_pow_left₀ hlt (abs_nonneg x) two_ne_zero))
        (sub_neg.mpr hratio)).le
    · rw [← sq_abs x, heq, sub_self, zero_mul]
    · have hratio := hp_ratio hc_pos.le hgt
      dsimp only [p₁, p₂] at hratio
      rw [hp_abs, hp_abs, lt_div_iff₀ (hp₁_pos x)] at hratio
      exact (mul_pos (sub_pos.mpr
        (by rw [← sq_abs x]; exact pow_lt_pow_left₀ hgt hc_pos.le two_ne_zero))
        (sub_pos.mpr hratio)).le
  have hg0_pos : 0 < ((0 : ℝ) ^ 2 - c ^ 2) * (p₂ 0 - κ * p₁ 0) :=
    mul_pos_of_neg_of_neg (by nlinarith)
      (sub_neg.mpr ((div_lt_iff₀ (hp₁_pos 0)).mp (hp_ratio le_rfl hc_pos)))
  have hp_cont : Continuous (fun x ↦ (x ^ 2 - c ^ 2) * (p₂ x - κ * p₁ x)) :=
    ((continuous_pow 2).sub continuous_const).mul
      (((continuous_confluentProfileKernel ha₂ hb₂).div_const _).sub
        (continuous_const.mul ((continuous_confluentProfileKernel ha₁ hb₁).div_const _)))
  have hg_int : Integrable (fun x ↦ (x ^ 2 - c ^ 2) * (p₂ x - κ * p₁ x)) :=
    (hi1.sub hi2).congr (Filter.Eventually.of_forall fun x ↦ (congrFun hg_eq x).symm)
  have hint_pos := integral_pos_of_integrable_nonneg_ne_zero (x := 0) hp_cont
    hg_int hg_nonneg hg0_pos.ne'
  rw [hg_eq, integral_sub hi1 hi2, integral_const_mul,
    integral_sub (integrable_sq_mul_confluentProfilePDF ha₂ hb₂) (hp₂_int.const_mul _),
    integral_sub (integrable_sq_mul_confluentProfilePDF ha₁ hb₁) (hp₁_int.const_mul _),
    integral_const_mul, integral_const_mul] at hint_pos
  dsimp only [p₁, p₂] at hint_pos
  rw [integral_confluentProfilePDF_eq_one ha₁ hb₁, integral_confluentProfilePDF_eq_one ha₂ hb₂,
    ← confluentProfileVar_def, ← confluentProfileVar_def, hc_sq] at hint_pos
  linarith

private lemma ascPochhammer_eval_three (n : ℕ) :
    (ascPochhammer ℝ n).eval 3 = ((n + 1 : ℝ) * (n + 2 : ℝ) / 2) * (n.factorial : ℝ) := by
  induction n with
  | zero => norm_num
  | succ n ih => rw [ascPochhammer_succ_eval, ih, Nat.factorial_succ]; push_cast; ring

private lemma tsum_exp_tails (y : ℝ) :
    (∑' n : ℕ, y ^ n / (n.factorial : ℝ)) = Real.exp y ∧
      (∑' n : ℕ, y ^ (n + 1) / ((n + 1).factorial : ℝ)) = Real.exp y - 1 ∧
      (∑' n : ℕ, y ^ (n + 2) / ((n + 2).factorial : ℝ)) = Real.exp y - 1 - y := by
  have hs := Real.summable_pow_div_factorial y
  have hexp : ∑' n : ℕ, y ^ n / (n.factorial : ℝ) = Real.exp y := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  have h0 := hs.tsum_eq_zero_add
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, hexp] at h0
  have h1 := ((summable_nat_add_iff 1).mpr hs).tsum_eq_zero_add
  simp only [zero_add, pow_one, Nat.factorial_one, Nat.cast_one, div_one] at h1
  change _ = y + ∑' n : ℕ, y ^ (n + 2) / ((n + 2).factorial : ℝ) at h1
  exact ⟨hexp, by linarith, by linarith⟩

/-- Closed-form evaluation ${}_1 F_1(3, 1; y) = e^y (1 + 2 y + y^2 / 2)$ for all
$y \in \mathbb{R}$. -/
theorem genHypergeomReal_three_one (y : ℝ) :
    genHypergeomReal ![3] ![1] y = Real.exp y * (1 + 2 * y + y ^ 2 / 2) := by
  have hs := Real.summable_pow_div_factorial y
  have hs1 : Summable (fun n : ℕ ↦ y ^ (n + 1) / ((n + 1).factorial : ℝ)) :=
    (summable_nat_add_iff 1).mpr hs
  have hs2 : Summable (fun n : ℕ ↦ y ^ (n + 2) / ((n + 2).factorial : ℝ)) :=
    (summable_nat_add_iff 2).mpr hs
  obtain ⟨hexp, htsum1, htsum2⟩ := tsum_exp_tails y
  have hterm : ∀ n : ℕ, y ^ n / hypergeomRho ![3] ![1] n =
      ((n + 1 : ℝ) * (n + 2 : ℝ) / 2) * (y ^ n / (n.factorial : ℝ)) := fun n ↦ by
    rw [hypergeomRho_singleton_singleton, ascPochhammer_eval_one, ascPochhammer_eval_three]
    have : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n); field_simp
  have hf := summable_confluent_real (by norm_num : (0 : ℝ) < 3) zero_lt_one y
  rw [genHypergeomReal_def, hf.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr hf).tsum_eq_zero_add,
    show y ^ 0 / hypergeomRho ![3] ![1] 0 = 1 by simp,
    show y ^ (0 + 1) / hypergeomRho ![3] ![1] (0 + 1) = 3 * y by rw [hterm 1]; norm_num]
  have htail : (fun n : ℕ ↦ y ^ (n + 1 + 1) / hypergeomRho ![3] ![1] (n + 1 + 1)) =
       fun n : ℕ ↦ y ^ (n + 2) / ((n + 2).factorial : ℝ) +
        (2 * y * (y ^ (n + 1) / ((n + 1).factorial : ℝ)) +
          (y ^ 2 / 2) * (y ^ n / (n.factorial : ℝ))) := by
    ext n; change y ^ (n + 2) / hypergeomRho ![3] ![1] (n + 2) = _
    rw [hterm (n + 2), Nat.factorial_succ, Nat.factorial_succ, pow_succ, pow_succ]
    have : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have : (n : ℝ) + 1 ≠ 0 := by positivity
    have : (n : ℝ) + 1 + 1 ≠ 0 := by positivity
    push_cast; field_simp; ring
  rw [htail, Summable.tsum_add hs2 ((hs1.mul_left (2 * y)).add (hs.mul_left (y ^ 2 / 2))),
    Summable.tsum_add (hs1.mul_left (2 * y)) (hs.mul_left (y ^ 2 / 2)),
    tsum_mul_left, tsum_mul_left, htsum2, htsum1, hexp]; ring

private lemma sq_mul_genHypergeomReal_one_three (y : ℝ) :
    y ^ 2 * genHypergeomReal ![1] ![3] y = 2 * (Real.exp y - 1 - y) := by
  rw [genHypergeomReal_def, ← tsum_mul_left]
  have hterm : (fun n : ℕ ↦ y ^ 2 * (y ^ n / hypergeomRho ![1] ![3] n)) =
      fun n : ℕ ↦ 2 * (y ^ (n + 2) / ((n + 2).factorial : ℝ)) := by
    ext n; rw [hypergeomRho_singleton_singleton, ascPochhammer_eval_one, ascPochhammer_eval_three,
      Nat.factorial_succ, Nat.factorial_succ, pow_add]
    have : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have : (n : ℝ) + 1 ≠ 0 := by positivity
    have : (n : ℝ) + 1 + 1 ≠ 0 := by positivity
    push_cast; field_simp; ring
  rw [hterm, tsum_mul_left, (tsum_exp_tails y).2.2]

/-- Integral representation $e^{-y} {}_1 F_1(1, 3; y) = \int_0^1 2 t e^{-y t}\,dt$. -/
theorem exp_neg_mul_genHypergeomReal_one_three (y : ℝ) :
    Real.exp (-y) * genHypergeomReal ![1] ![3] y =
      ∫ t in (0 : ℝ)..1, 2 * t * Real.exp (-y * t) := by
  by_cases hy : y = 0
  · subst hy; simp only [neg_zero, Real.exp_zero, genHypergeomReal_zero, mul_one, zero_mul]
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t :=
      fun t _ ↦ by simpa using hasDerivAt_pow 2 t
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((continuous_const.mul continuous_id).intervalIntegrable 0 1)]; norm_num
  · let F : ℝ → ℝ := fun t ↦ (-2 / y ^ 2) * (y * t + 1) * Real.exp (-y * t)
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (2 * t * Real.exp (-y * t)) t := by
      intro t _
      have hd1 := (((hasDerivAt_id' t).const_mul y).add_const 1).const_mul (-2 / y ^ 2)
      have hd2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-y * s)) (-y * Real.exp (-y * t)) t := by
        simpa [mul_comm] using ((hasDerivAt_id' t).const_mul (-y)).exp
      exact (hd1.mul hd2).congr_deriv (by field_simp; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) 0 1)]; dsimp only [F]
    have hy2 : y ^ 2 ≠ 0 := pow_ne_zero 2 hy
    have hexp_cancel : Real.exp (-y) * Real.exp y = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    rw [show genHypergeomReal ![1] ![3] y = 2 * (Real.exp y - 1 - y) / y ^ 2 from
      (eq_div_iff hy2).mpr (by rw [mul_comm, sq_mul_genHypergeomReal_one_three])]
    simp only [mul_one, mul_zero, zero_add, Real.exp_zero]
    rw [show Real.exp (-y) * (2 * (Real.exp y - 1 - y) / y ^ 2) =
      (2 * (Real.exp (-y) * Real.exp y) - 2 * (y + 1) * Real.exp (-y)) / y ^ 2 by ring,
      hexp_cancel]; field_simp; ring

/-- Strict variance ordering across the sub-Poissonian, Poissonian, and super-Poissonian confluent
profiles: $\sigma_{3, 1}^2 < \sigma_{1, 1}^2 = 1 < \sigma_{1, 3}^2$. -/
theorem confluentProfileVar_ordering :
    confluentProfileVar 3 1 < confluentProfileVar 1 1 ∧
      confluentProfileVar 1 1 = 1 ∧ confluentProfileVar 1 1 < confluentProfileVar 1 3 := by
  have h1 : (0 : ℝ) < 1 := zero_lt_one
  have h3 : (0 : ℝ) < 3 := by norm_num
  have hker11 : ∀ x : ℝ, confluentProfileKernel 1 1 x = (Real.sqrt (Real.exp (x ^ 2)))⁻¹ :=
    fun x ↦ by rw [confluentProfileKernel_apply, confluent_self_genHypergeomReal_eq_exp h1]
  refine ⟨confluentProfileVar_lt_of_ratio_strictMono h3 h1 h1 h1 fun x y hx hxy ↦ ?_,
    confluentProfileVar_one_one,
    confluentProfileVar_lt_of_ratio_strictMono h1 h1 h1 h3 fun x y hx hxy ↦ ?_⟩
  · have hratio : ∀ t : ℝ, confluentProfileKernel 1 1 t / confluentProfileKernel 3 1 t =
        Real.sqrt (1 + 2 * t ^ 2 + (t ^ 2) ^ 2 / 2) := fun t ↦ by
      rw [hker11 t, confluentProfileKernel_apply, genHypergeomReal_three_one (t ^ 2),
        Real.sqrt_mul (Real.exp_pos _).le]
      have : Real.sqrt (Real.exp (t ^ 2)) ≠ 0 := (Real.sqrt_pos.mpr (Real.exp_pos _)).ne'
      field_simp
    rw [hratio x, hratio y]
    have hsq_lt : x ^ 2 < y ^ 2 := pow_lt_pow_left₀ hxy hx two_ne_zero
    have h4_lt : (x ^ 2) ^ 2 < (y ^ 2) ^ 2 := pow_lt_pow_left₀ hsq_lt (sq_nonneg x) two_ne_zero
    exact Real.sqrt_lt_sqrt (by positivity) (by linarith)
  · have hratio : ∀ t : ℝ, confluentProfileKernel 1 3 t / confluentProfileKernel 1 1 t =
        (Real.sqrt (Real.exp (-(t ^ 2)) * genHypergeomReal ![1] ![3] (t ^ 2)))⁻¹ := fun t ↦ by
      have hpos : 0 < genHypergeomReal ![1] ![3] (t ^ 2) := genHypergeomReal_pos (sq_nonneg t)
        (Fin.forall_fin_one.mpr h1) (Fin.forall_fin_one.mpr h3) (summable_confluent_real h1 h3 _)
      rw [confluentProfileKernel_apply, hker11 t, div_inv_eq_mul, Real.exp_neg,
        mul_comm (Real.exp (t ^ 2))⁻¹, Real.sqrt_mul hpos.le, Real.sqrt_inv, mul_inv, inv_inv]
    rw [hratio x, hratio y]
    have hsq_lt : x ^ 2 < y ^ 2 := pow_lt_pow_left₀ hxy hx two_ne_zero
    have hy_pos : 0 < Real.exp (-(y ^ 2)) * genHypergeomReal ![1] ![3] (y ^ 2) :=
      mul_pos (Real.exp_pos _) (genHypergeomReal_pos (sq_nonneg y)
        (Fin.forall_fin_one.mpr h1) (Fin.forall_fin_one.mpr h3) (summable_confluent_real h1 h3 _))
    have hint_diff : 0 < Real.exp (-(x ^ 2)) * genHypergeomReal ![1] ![3] (x ^ 2) -
        Real.exp (-(y ^ 2)) * genHypergeomReal ![1] ![3] (y ^ 2) := by
      rw [exp_neg_mul_genHypergeomReal_one_three (x ^ 2),
        exp_neg_mul_genHypergeomReal_one_three (y ^ 2),
        ← intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) 0 1)
          (Continuous.intervalIntegrable (by fun_prop) 0 1)]
      refine intervalIntegral.intervalIntegral_pos_of_pos_on
        (Continuous.intervalIntegrable (by fun_prop) 0 1) (fun t ht ↦ ?_) h1
      have ht_pos : 0 < t := ht.1
      nlinarith [Real.exp_lt_exp.mpr (by nlinarith : -(y ^ 2) * t < -(x ^ 2) * t)]
    exact inv_strictAnti₀ (Real.sqrt_pos.mpr hy_pos)
      (Real.sqrt_lt_sqrt hy_pos.le (sub_pos.mp hint_diff))

end Papers.arxiv_1910_08180
end
