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

public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Connection
public import Papers.arxiv_1910_08180.MomentProblemExamples

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.FirstKind
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Explicit Moment Weights, Unconditional Resolutions, and Counterexamples

Companion module to `Papers.arxiv_1910_08180.MomentProblemExamples` formalizing explicit
nonnegative moment densities and unconditional Hilbert-space resolutions of the identity for the
hypergeometric families in Section II.A and Table I of Arjika--Calixto--Guerrero
(`arXiv:1910.08180v1`), together with sharpness counterexamples under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1910_08180.canonicalMomentWeight`,
  `Papers.arxiv_1910_08180.inner_resolutionOfIdentity_canonical`: Gaussian weight $e^{-x}$ on
  $(0, \infty)$ for canonical ($p = q = 0$) coherent states.
* `Papers.arxiv_1910_08180.perelomovSU11MomentWeight`,
  `Papers.arxiv_1910_08180.inner_resolutionOfIdentity_perelomovSU11`: Beta weight
  $(2s - 1)(1 - x)^{2s - 2}$ on $(0, 1)$ for Perelomov $SU(1,1)$ coherent states ($s > 1/2$).
* `Papers.arxiv_1910_08180.bgSU11MomentWeight`,
  `Papers.arxiv_1910_08180.inner_resolutionOfIdentity_bgSU11`: Macdonald modified Bessel weight
  $\frac{2}{\Gamma(2s)} x^{s - 1/2} K_{2s - 1}(2\sqrt{x})$ on $(0, \infty)$ for
  Barut--Girardello $SU(1,1)$ coherent states ($s > 0$).
* `Papers.arxiv_1910_08180.confluentMomentWeight`,
  `Papers.arxiv_1910_08180.inner_resolutionOfIdentity_confluent`: Beta--Gamma Mellin-convolution
  weight on $(0, \infty)$ for confluent ${}_1 F_1$ coherent states ($0 < b < a$).
* `Papers.arxiv_1910_08180.not_exists_integrable_moment_weight_susskindGlogower`,
  `Papers.arxiv_1910_08180.not_exists_nonneg_moment_weight_confluent_quarter_two`: counterexamples
  showing that parameter positivity $\alpha_i, \beta_j > 0$ does not guarantee a nonnegative
  integrable moment density (Susskind--Glogower and confluent $(1/4, 2)$ negative Hankel form).

## Source correspondence

* Section II.A, Eqs. (9)--(11), and Table I (`arXiv:1910.08180v1`): all four explicit moment
  densities and resolutions of the identity.

## Formalization notes

* Section II.A, Eqs. (9)--(10) (`arXiv:1910.08180v1`): positive parameters $\alpha_i, \beta_j > 0$
  do not by themselves guarantee an integrable nonnegative Lebesgue density ${}_p\omega_q(x)$ on
  $(0, R)$ solving Eq. (10). Both the Susskind--Glogower constant-moment case
  ($p = 1, q = 0, \alpha = (1)$ on $(0, 1)$,
  `not_exists_integrable_moment_weight_susskindGlogower`) and the confluent $(1/4, 2)$ case with
  negative Hankel form $\mu_2 - 16\mu_1 + 64\mu_0 = -128/5 < 0$
  (`not_exists_nonneg_moment_weight_confluent_quarter_two`) admit no such density.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_1910_08180

open Filter MeasureTheory Set
open scoped Topology ComplexConjugate BigOperators InnerProductSpace Real ENNReal

/-! ### 2. Explicit Moment Weights, Unconditional Resolutions, and Sharpness Counterexamples -/

private lemma gamma_add_nat_eq_mul_ascPochhammer {s : ℝ} (hs : 0 < s) (n : ℕ) :
    Real.Gamma (s + n) = Real.Gamma s * (ascPochhammer ℝ n).eval s := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc,
      Real.Gamma_add_one (add_pos_of_pos_of_nonneg hs (Nat.cast_nonneg k)).ne',
      ih, ascPochhammer_succ_eval]
    ring

private lemma planarMomentDomain_Ioi_zero_ae_eq_univ :
    planarMomentDomain (Ioi 0) =ᵐ[volume] (univ : Set ℂ) := by
  have heq : planarMomentDomain (Ioi 0) = ({0}ᶜ : Set ℂ) := by
    ext z
    simp [mem_planarMomentDomain_iff, sq_pos_iff]
  rw [heq, ae_eq_univ]
  simp

private lemma planarMomentDomain_Ioo_zero_one_ae_eq_unitBall :
    planarMomentDomain (Ioo 0 1) =ᵐ[volume] {z : ℂ | ‖z‖ < 1} := by
  have heq : planarMomentDomain (Ioo 0 1) = {z : ℂ | ‖z‖ < 1} \ {0} := by
    ext z
    simp only [mem_planarMomentDomain_iff, mem_Ioo, Set.mem_sdiff, mem_singleton_iff,
      sq_pos_iff, sq_lt_one_iff₀ (norm_nonneg z), norm_ne_zero_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩, fun ⟨h2, h1⟩ ↦ ⟨h1, h2⟩⟩
  rw [heq]
  exact sdiff_ae_eq_self.mpr (measure_mono_null inter_subset_right (measure_singleton 0))

/-- Canonical Gaussian radial weight $w(x) = e^{-x}$ for canonical ($p = 0, q = 0$) coherent
states on $(0, \infty)$. -/
def canonicalMomentWeight (x : ℝ) : ℝ :=
  Real.exp (-x)

/-- Unfolding identity for `canonicalMomentWeight`. -/
theorem canonicalMomentWeight_def (x : ℝ) :
    canonicalMomentWeight x = Real.exp (-x) := rfl

/-- Evaluation of `canonicalMomentWeight`. -/
@[simp, grind =]
theorem canonicalMomentWeight_apply (x : ℝ) :
    canonicalMomentWeight x = Real.exp (-x) := rfl

/-- Nonnegativity of `canonicalMomentWeight`. -/
theorem canonicalMomentWeight_nonneg (x : ℝ) : 0 ≤ canonicalMomentWeight x :=
  (Real.exp_pos (-x)).le

/-- Integrability of all algebraic moments of `canonicalMomentWeight` on $(0, \infty)$. -/
theorem integrableOn_canonicalMomentWeight_mul_pow (n : ℕ) :
    IntegrableOn (fun x : ℝ ↦ canonicalMomentWeight x * x ^ n) (Ioi 0) := by
  have hgam : IntegrableOn (fun x : ℝ ↦ Real.exp (-x) * x ^ (((n : ℝ) + 1) - 1)) (Ioi 0) :=
    Real.GammaIntegral_convergent (s := (n : ℝ) + 1) (by positivity)
  refine hgam.congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [canonicalMomentWeight, add_sub_cancel_right, Real.rpow_natCast]

/-- Euler Gamma moment identity $\int_0^\infty e^{-x} x^n\,dx = n! = {}_0\rho_0(n)$. -/
theorem integral_canonicalMomentWeight_mul_pow (n : ℕ) :
    ∫ x in Ioi (0 : ℝ), canonicalMomentWeight x * x ^ n =
      hypergeomRho (![] : Fin 0 → ℝ) (![] : Fin 0 → ℝ) n := by
  have hcongr : ∫ x in Ioi (0 : ℝ), canonicalMomentWeight x * x ^ n =
      ∫ x in Ioi (0 : ℝ), Real.exp (-x) * x ^ (((n : ℝ) + 1) - 1) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    rw [canonicalMomentWeight, add_sub_cancel_right, Real.rpow_natCast]
  rw [hcongr, ← Real.Gamma_eq_integral (by positivity : (0 : ℝ) < (n : ℝ) + 1),
    Real.Gamma_nat_eq_factorial, hypergeomRho_empty_empty]

/-- Exponential closed form ${}_0 F_0(\cdot, \cdot; x) = e^x$ for canonical coherent states. -/
theorem canonical_genHypergeomReal_eq_exp (x : ℝ) :
    genHypergeomReal (![] : Fin 0 → ℝ) (![] : Fin 0 → ℝ) x = Real.exp x := by
  rw [genHypergeomReal_def, Real.exp_eq_exp_ℝ]
  simp_rw [hypergeomRho_empty_empty]
  exact (NormedSpace.expSeries_div_hasSum_exp x).tsum_eq

/-- **Unconditional canonical coherent-state resolution of the identity**:
$\frac{1}{\pi}\int_{\mathbb{C}} \langle \psi | z \rangle \langle z | \varphi \rangle \, d^2 z
= \langle \psi, \varphi \rangle$ for all $\psi, \varphi \in \mathrm{BosonicFockSpace}$. -/
theorem inner_resolutionOfIdentity_canonical (ψ φ : BosonicFockSpace) :
    Integrable (fun z : ℂ ↦
        ⟪ψ, hypergeomCoherentState (![] : Fin 0 → ℝ) (![] : Fin 0 → ℝ) z⟫_ℂ *
          ⟪hypergeomCoherentState (![] : Fin 0 → ℝ) (![] : Fin 0 → ℝ) z, φ⟫_ℂ) ∧
      (1 / Real.pi : ℂ) * ∫ z : ℂ,
          ⟪ψ, hypergeomCoherentState (![] : Fin 0 → ℝ) (![] : Fin 0 → ℝ) z⟫_ℂ *
            ⟪hypergeomCoherentState (![] : Fin 0 → ℝ) (![] : Fin 0 → ℝ) z, φ⟫_ℂ =
        ⟪ψ, φ⟫_ℂ := by
  have hres := inner_resolutionOfIdentity_of_moment_eq
    (α := (![] : Fin 0 → ℝ)) (β := (![] : Fin 0 → ℝ))
    (fun i ↦ Fin.elim0 i) (fun j ↦ Fin.elim0 j)
    measurableSet_Ioi Subset.rfl (fun _ _ ↦ Or.inl zero_lt_one)
    (fun x _ ↦ canonicalMomentWeight_nonneg x)
    integrableOn_canonicalMomentWeight_mul_pow
    integral_canonicalMomentWeight_mul_pow ψ φ
  have hprod_one : ∀ z : ℂ,
      ((canonicalMomentWeight (‖z‖ ^ 2) *
        genHypergeomReal (![] : Fin 0 → ℝ) (![] : Fin 0 → ℝ) (‖z‖ ^ 2) : ℝ) : ℂ) = 1 := by
    intro z
    rw [canonicalMomentWeight_apply, canonical_genHypergeomReal_eq_exp, ← Real.exp_add,
      neg_add_cancel, Real.exp_zero, Complex.ofReal_one]
  have hres' : IntegrableOn (fun z : ℂ ↦
        ⟪ψ, hypergeomCoherentState (![] : Fin 0 → ℝ) (![] : Fin 0 → ℝ) z⟫_ℂ *
          ⟪hypergeomCoherentState (![] : Fin 0 → ℝ) (![] : Fin 0 → ℝ) z, φ⟫_ℂ)
      (planarMomentDomain (Ioi 0)) ∧
      (1 / Real.pi : ℂ) * ∫ z in planarMomentDomain (Ioi 0),
          ⟪ψ, hypergeomCoherentState (![] : Fin 0 → ℝ) (![] : Fin 0 → ℝ) z⟫_ℂ *
            ⟪hypergeomCoherentState (![] : Fin 0 → ℝ) (![] : Fin 0 → ℝ) z, φ⟫_ℂ =
        ⟪ψ, φ⟫_ℂ := by
    have hfun : (fun z : ℂ ↦
        (canonicalMomentWeight (‖z‖ ^ 2) *
          genHypergeomReal (![] : Fin 0 → ℝ) (![] : Fin 0 → ℝ) (‖z‖ ^ 2) : ℂ) *
          ⟪ψ, hypergeomCoherentState (![] : Fin 0 → ℝ) (![] : Fin 0 → ℝ) z⟫_ℂ *
          ⟪hypergeomCoherentState (![] : Fin 0 → ℝ) (![] : Fin 0 → ℝ) z, φ⟫_ℂ) =
        fun z : ℂ ↦
          ⟪ψ, hypergeomCoherentState (![] : Fin 0 → ℝ) (![] : Fin 0 → ℝ) z⟫_ℂ *
            ⟪hypergeomCoherentState (![] : Fin 0 → ℝ) (![] : Fin 0 → ℝ) z, φ⟫_ℂ := by
      ext z
      rw [← Complex.ofReal_mul, hprod_one z, one_mul]
    rw [hfun] at hres
    exact hres
  refine ⟨?_, ?_⟩
  · rw [← integrableOn_univ]
    exact hres'.1.congr_set_ae planarMomentDomain_Ioi_zero_ae_eq_univ.symm
  · rw [← setIntegral_univ,
      ← setIntegral_congr_set planarMomentDomain_Ioi_zero_ae_eq_univ, hres'.2]

/-- Perelomov $SU(1,1)$ Beta moment weight $w(x) = (2s - 1)(1 - x)^{2s - 2}$ on $(0, 1)$. -/
def perelomovSU11MomentWeight (s x : ℝ) : ℝ :=
  (2 * s - 1) * (1 - x) ^ (2 * s - 2)

/-- Unfolding identity for `perelomovSU11MomentWeight`. -/
theorem perelomovSU11MomentWeight_def (s x : ℝ) :
    perelomovSU11MomentWeight s x = (2 * s - 1) * (1 - x) ^ (2 * s - 2) := rfl

/-- Evaluation of `perelomovSU11MomentWeight`. -/
@[simp, grind =]
theorem perelomovSU11MomentWeight_apply (s x : ℝ) :
    perelomovSU11MomentWeight s x = (2 * s - 1) * (1 - x) ^ (2 * s - 2) := rfl

/-- Nonnegativity of `perelomovSU11MomentWeight s` on $(0, 1)$ for $s > 1/2$. -/
theorem perelomovSU11MomentWeight_nonneg {s x : ℝ} (hs : 1 / 2 < s) (hx : x ∈ Ioo 0 1) :
    0 ≤ perelomovSU11MomentWeight s x :=
  mul_nonneg (by linarith) (Real.rpow_nonneg (by linarith [hx.2]) _)

/-- Integrability of all algebraic moments of `perelomovSU11MomentWeight s` on $(0, 1)$ for
$s > 1/2$. -/
theorem integrableOn_perelomovSU11MomentWeight_mul_pow {s : ℝ} (hs : 1 / 2 < s) (n : ℕ) :
    IntegrableOn (fun x : ℝ ↦ perelomovSU11MomentWeight s x * x ^ n) (Ioo 0 1) := by
  have hbeta : IntegrableOn
      (fun x : ℝ ↦ (2 * s - 1) * (x ^ ((n : ℝ) + 1 - 1) * (1 - x) ^ (2 * s - 1 - 1)))
      (Ioo 0 1) :=
    ((TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff
      (a := (n : ℝ) + 1) (b := 2 * s - 1)).mpr ⟨by positivity, by linarith⟩).const_mul (2 * s - 1)
  refine hbeta.congr_fun (fun x _ ↦ ?_) measurableSet_Ioo
  dsimp only
  rw [perelomovSU11MomentWeight_apply, add_sub_cancel_right, Real.rpow_natCast]
  have hexp : 2 * s - 1 - 1 = 2 * s - 2 := by ring
  rw [hexp]
  ring

/-- Hausdorff Beta moment identity $\int_0^1 (2s - 1)(1 - x)^{2s - 2} x^n\,dx = {}_1\rho_0(2s; n)$
for $s > 1/2$. -/
theorem integral_perelomovSU11MomentWeight_mul_pow {s : ℝ} (hs : 1 / 2 < s) (n : ℕ) :
    ∫ x in Ioo (0 : ℝ) 1, perelomovSU11MomentWeight s x * x ^ n =
      hypergeomRho ![2 * s] (![] : Fin 0 → ℝ) n := by
  have hcongr : ∫ x in Ioo (0 : ℝ) 1, perelomovSU11MomentWeight s x * x ^ n =
      (2 * s - 1) * ∫ x in Ioo (0 : ℝ) 1,
        x ^ (((n : ℝ) + 1) - 1) * (1 - x) ^ ((2 * s - 1) - 1) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_
    rw [perelomovSU11MomentWeight_apply, add_sub_cancel_right, Real.rpow_natCast]
    ring
  rw [hcongr, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    TauCeti.integral_rpow_mul_one_sub_rpow (by positivity) (by linarith),
    ProbabilityTheory.beta, Real.Gamma_nat_eq_factorial,
    show (n : ℝ) + 1 + (2 * s - 1) = 2 * s + (n : ℝ) by ring,
    gamma_add_nat_eq_mul_ascPochhammer (by linarith : 0 < 2 * s) n,
    hypergeomRho_singleton_empty]
  have hs1 : 2 * s - 1 ≠ 0 := by linarith
  have hgam : (2 * s - 1) * Real.Gamma (2 * s - 1) = Real.Gamma (2 * s) := by
    simpa [show 2 * s - 1 + 1 = 2 * s by ring] using (Real.Gamma_add_one hs1).symm
  have hgam_ne : Real.Gamma (2 * s) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hpoch_ne : (ascPochhammer ℝ n).eval (2 * s) ≠ 0 :=
    (ascPochhammer_pos n (2 * s) (by linarith)).ne'
  calc
    (2 * s - 1) * ((n.factorial : ℝ) * Real.Gamma (2 * s - 1) /
        (Real.Gamma (2 * s) * (ascPochhammer ℝ n).eval (2 * s))) =
      ((2 * s - 1) * Real.Gamma (2 * s - 1)) * (n.factorial : ℝ) /
        (Real.Gamma (2 * s) * (ascPochhammer ℝ n).eval (2 * s)) := by ring
    _ = (n.factorial : ℝ) / (ascPochhammer ℝ n).eval (2 * s) := by
      rw [hgam]; field_simp

/-- **Unconditional Perelomov $SU(1,1)$ coherent-state resolution of the identity**:
for $s > 1/2$ and all $\psi, \varphi \in \mathrm{BosonicFockSpace}$, the planar resolution
integral over the open unit disk $\{z \in \mathbb{C} \mid |z| < 1\}$ converges and equals
$\langle \psi, \varphi\rangle$. -/
theorem inner_resolutionOfIdentity_perelomovSU11 {s : ℝ} (hs : 1 / 2 < s)
    (ψ φ : BosonicFockSpace) :
    IntegrableOn (fun z : ℂ ↦
        (perelomovSU11MomentWeight s (‖z‖ ^ 2) *
          genHypergeomReal ![2 * s] (![] : Fin 0 → ℝ) (‖z‖ ^ 2) : ℂ) *
          ⟪ψ, hypergeomCoherentState ![2 * s] (![] : Fin 0 → ℝ) z⟫_ℂ *
          ⟪hypergeomCoherentState ![2 * s] (![] : Fin 0 → ℝ) z, φ⟫_ℂ)
      {z : ℂ | ‖z‖ < 1} ∧
    (1 / Real.pi : ℂ) * ∫ z in {z : ℂ | ‖z‖ < 1},
        (perelomovSU11MomentWeight s (‖z‖ ^ 2) *
          genHypergeomReal ![2 * s] (![] : Fin 0 → ℝ) (‖z‖ ^ 2) : ℂ) *
          ⟪ψ, hypergeomCoherentState ![2 * s] (![] : Fin 0 → ℝ) z⟫_ℂ *
          ⟪hypergeomCoherentState ![2 * s] (![] : Fin 0 → ℝ) z, φ⟫_ℂ =
      ⟪ψ, φ⟫_ℂ := by
  have hres := inner_resolutionOfIdentity_of_moment_eq
    (α := ![2 * s]) (β := (![] : Fin 0 → ℝ))
    (by simp; linarith) (fun j ↦ Fin.elim0 j)
    measurableSet_Ioo Ioo_subset_Ioi_self (fun _ hx ↦ Or.inr ⟨rfl, hx.2⟩)
    (fun _ hx ↦ perelomovSU11MomentWeight_nonneg hs hx)
    (integrableOn_perelomovSU11MomentWeight_mul_pow hs)
    (integral_perelomovSU11MomentWeight_mul_pow hs) ψ φ
  refine ⟨hres.1.congr_set_ae planarMomentDomain_Ioo_zero_one_ae_eq_unitBall.symm, ?_⟩
  rw [← setIntegral_congr_set planarMomentDomain_Ioo_zero_one_ae_eq_unitBall, hres.2]

/-- Barut--Girardello $SU(1,1)$ Macdonald Bessel moment weight
$w(x) = \frac{2}{\Gamma(2s)} x^{s - 1/2} K_{2s - 1}(2\sqrt{x})$ on $(0, \infty)$. -/
def bgSU11MomentWeight (s x : ℝ) : ℝ :=
  (2 / Real.Gamma (2 * s)) * x ^ (s - 1 / 2) * Real.besselK (2 * s - 1) (2 * Real.sqrt x)

/-- Unfolding identity for `bgSU11MomentWeight`. -/
theorem bgSU11MomentWeight_def (s x : ℝ) :
    bgSU11MomentWeight s x =
      (2 / Real.Gamma (2 * s)) * x ^ (s - 1 / 2) *
        Real.besselK (2 * s - 1) (2 * Real.sqrt x) := rfl

/-- Evaluation of `bgSU11MomentWeight`. -/
@[simp, grind =]
theorem bgSU11MomentWeight_apply (s x : ℝ) :
    bgSU11MomentWeight s x =
      (2 / Real.Gamma (2 * s)) * x ^ (s - 1 / 2) *
        Real.besselK (2 * s - 1) (2 * Real.sqrt x) := rfl

/-- Nonnegativity of `bgSU11MomentWeight s` on $(0, \infty)$ for $s > 0$. -/
theorem bgSU11MomentWeight_nonneg {s x : ℝ} (hs : 0 < s) (hx : x ∈ Ioi 0) :
    0 ≤ bgSU11MomentWeight s x := by
  have hxpos : 0 < x := hx
  have hgam : 0 < Real.Gamma (2 * s) := Real.Gamma_pos_of_pos (by linarith)
  have hbessel : 0 < Real.besselK (2 * s - 1) (2 * Real.sqrt x) :=
    Real.besselK_pos _ (mul_pos zero_lt_two (Real.sqrt_pos.mpr hxpos))
  exact mul_nonneg (mul_nonneg (div_nonneg zero_le_two hgam.le) (Real.rpow_nonneg hxpos.le _))
    hbessel.le

private lemma quarter_sq_image_Ioi : (fun y : ℝ ↦ y ^ 2 / 4) '' Ioi 0 = Ioi 0 := by
  ext x
  simp only [mem_image, mem_Ioi]
  refine ⟨fun ⟨y, _, hy⟩ ↦ hy ▸ by positivity, fun hx ↦ ?_⟩
  refine ⟨2 * Real.sqrt x, mul_pos zero_lt_two (Real.sqrt_pos.mpr hx), ?_⟩
  rw [mul_pow, Real.sq_sqrt hx.le]
  ring

private lemma monotoneOn_quarter_sq_Ioi : MonotoneOn (fun y : ℝ ↦ y ^ 2 / 4) (Ioi 0) :=
  fun _ ha _ _ hab ↦ div_le_div_of_nonneg_right (pow_le_pow_left₀ (mem_Ioi.mp ha).le hab 2)
    (by positivity)

private lemma hasDerivWithinAt_quarter_sq_Ioi :
    ∀ y ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun u : ℝ ↦ u ^ 2 / 4) (y / 2) (Ioi 0) y :=
  fun y _ ↦ (((hasDerivAt_pow 2 y).div_const 4).congr_deriv (by ring)).hasDerivWithinAt

private lemma quarter_sq_bgSU11_integrand_eq (s : ℝ) (n : ℕ) {y : ℝ} (hy : 0 < y) :
    (y / 2) • (bgSU11MomentWeight s (y ^ 2 / 4) * (y ^ 2 / 4) ^ n) =
      ((2 : ℝ) ^ (-(2 * s + 2 * (n : ℝ) - 1)) / Real.Gamma (2 * s)) *
        (y ^ ((2 * s + 2 * (n : ℝ) + 1) - 1) * Real.besselK (2 * s - 1) y) := by
  have hy2 : 0 < y / 2 := half_pos hy
  have hsq : y ^ 2 / 4 = (y / 2) ^ 2 := by ring
  have hsqrt : 2 * Real.sqrt (y ^ 2 / 4) = y := by
    rw [hsq, Real.sqrt_sq hy2.le]
    ring
  rw [smul_eq_mul, bgSU11MomentWeight_apply, hsqrt, hsq]
  have hrpow1 : ((y / 2) ^ 2) ^ (s - 1 / 2) * ((y / 2) ^ 2) ^ n =
      (y / 2) ^ (2 * s - 1 + 2 * (n : ℝ)) := by
    rw [← Real.rpow_natCast ((y / 2) ^ 2) n, ← Real.rpow_add (pow_pos hy2 2),
      ← Real.rpow_natCast (y / 2) 2, ← Real.rpow_mul hy2.le]
    congr 1; ring
  have hrpow2 : (y / 2) * (y / 2) ^ (2 * s - 1 + 2 * (n : ℝ)) =
      (y / 2) ^ (2 * s + 2 * (n : ℝ)) := by
    conv_rhs => rw [show 2 * s + 2 * (n : ℝ) = 1 + (2 * s - 1 + 2 * (n : ℝ)) by ring,
      Real.rpow_add hy2, Real.rpow_one]
  have hrpow3 : (y / 2) ^ (2 * s + 2 * (n : ℝ)) =
      y ^ (2 * s + 2 * (n : ℝ)) * (2 : ℝ) ^ (-(2 * s + 2 * (n : ℝ))) := by
    rw [div_eq_mul_inv, Real.mul_rpow hy.le (by positivity), Real.inv_rpow zero_le_two,
      Real.rpow_neg zero_le_two]
  have h2pow : (2 : ℝ) * (2 : ℝ) ^ (-(2 * s + 2 * (n : ℝ))) =
      (2 : ℝ) ^ (-(2 * s + 2 * (n : ℝ) - 1)) := by
    have hadd := Real.rpow_add two_pos (1 : ℝ) (-(2 * s + 2 * (n : ℝ)))
    rw [Real.rpow_one] at hadd
    rw [← hadd]
    congr 1
    ring
  have hypow : y ^ ((2 * s + 2 * (n : ℝ) + 1) - 1) = y ^ (2 * s + 2 * (n : ℝ)) := by
    congr 1; ring
  rw [hypow]
  calc
    y / 2 * (2 / Real.Gamma (2 * s) * ((y / 2) ^ 2) ^ (s - 1 / 2) *
        Real.besselK (2 * s - 1) y * ((y / 2) ^ 2) ^ n) =
      (2 / Real.Gamma (2 * s)) * ((y / 2) *
        (((y / 2) ^ 2) ^ (s - 1 / 2) * ((y / 2) ^ 2) ^ n)) * Real.besselK (2 * s - 1) y := by ring
    _ = (2 / Real.Gamma (2 * s)) * (y / 2) ^ (2 * s + 2 * (n : ℝ)) *
        Real.besselK (2 * s - 1) y := by rw [hrpow1, hrpow2]
    _ = ((2 * (2 : ℝ) ^ (-(2 * s + 2 * (n : ℝ)))) / Real.Gamma (2 * s)) *
        (y ^ (2 * s + 2 * (n : ℝ)) * Real.besselK (2 * s - 1) y) := by rw [hrpow3]; ring
    _ = _ := by rw [h2pow]

/-- Integrability of all Stieltjes moments of `bgSU11MomentWeight s` on $(0, \infty)$ for $s > 0$.
-/
theorem integrableOn_bgSU11MomentWeight_mul_pow {s : ℝ} (hs : 0 < s) (n : ℕ) :
    IntegrableOn (fun x : ℝ ↦ bgSU11MomentWeight s x * x ^ n) (Ioi 0) := by
  have habs : |2 * s - 1| < 2 * s + 2 * (n : ℝ) + 1 :=
    abs_lt.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) n], by linarith [Nat.cast_nonneg (α := ℝ) n]⟩
  have hmellin : IntegrableOn (fun y : ℝ ↦
      ((2 : ℝ) ^ (-(2 * s + 2 * (n : ℝ) - 1)) / Real.Gamma (2 * s)) *
        (y ^ ((2 * s + 2 * (n : ℝ) + 1) - 1) * Real.besselK (2 * s - 1) y)) (Ioi 0) :=
    (Real.integrableOn_rpow_mul_besselK habs).const_mul
      ((2 : ℝ) ^ (-(2 * s + 2 * (n : ℝ) - 1)) / Real.Gamma (2 * s))
  rw [← quarter_sq_image_Ioi,
    integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn measurableSet_Ioi
      hasDerivWithinAt_quarter_sq_Ioi monotoneOn_quarter_sq_Ioi]
  exact hmellin.congr_fun (fun y hy ↦ (quarter_sq_bgSU11_integrand_eq s n hy).symm)
    measurableSet_Ioi

/-- Heine--Basset Stieltjes moment identity
$\int_0^\infty \frac{2}{\Gamma(2s)} x^{s - 1/2} K_{2s - 1}(2\sqrt{x}) x^n\,dx = {}_0\rho_1(2s; n)$
for $s > 0$. -/
theorem integral_bgSU11MomentWeight_mul_pow {s : ℝ} (hs : 0 < s) (n : ℕ) :
    ∫ x in Ioi (0 : ℝ), bgSU11MomentWeight s x * x ^ n =
      hypergeomRho (![] : Fin 0 → ℝ) ![2 * s] n := by
  have habs : |2 * s - 1| < 2 * s + 2 * (n : ℝ) + 1 :=
    abs_lt.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) n], by linarith [Nat.cast_nonneg (α := ℝ) n]⟩
  have hchg := integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioi
    hasDerivWithinAt_quarter_sq_Ioi monotoneOn_quarter_sq_Ioi
    (fun x : ℝ ↦ bgSU11MomentWeight s x * x ^ n)
  rw [quarter_sq_image_Ioi] at hchg
  rw [hchg, setIntegral_congr_fun measurableSet_Ioi (fun y hy ↦
    quarter_sq_bgSU11_integrand_eq s n hy), integral_const_mul,
    Real.integral_rpow_mul_besselK habs]
  have h1 : (2 * s + 2 * (n : ℝ) + 1 - (2 * s - 1)) / 2 = (n : ℝ) + 1 := by ring
  have h2 : (2 * s + 2 * (n : ℝ) + 1 + (2 * s - 1)) / 2 = 2 * s + (n : ℝ) := by ring
  have h3 : (2 : ℝ) ^ (-(2 * s + 2 * (n : ℝ) - 1)) *
      (2 : ℝ) ^ (2 * s + 2 * (n : ℝ) + 1 - 2) = 1 := by
    rw [← Real.rpow_add two_pos,
      show -(2 * s + 2 * (n : ℝ) - 1) + (2 * s + 2 * (n : ℝ) + 1 - 2) = 0 by ring,
      Real.rpow_zero]
  rw [h1, h2, Real.Gamma_nat_eq_factorial, gamma_add_nat_eq_mul_ascPochhammer (by linarith) n,
    hypergeomRho_empty_singleton]
  have hgam_ne : Real.Gamma (2 * s) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  calc
    (2 : ℝ) ^ (-(2 * s + 2 * (n : ℝ) - 1)) / Real.Gamma (2 * s) *
        ((2 : ℝ) ^ (2 * s + 2 * (n : ℝ) + 1 - 2) * (n.factorial : ℝ) *
          (Real.Gamma (2 * s) * (ascPochhammer ℝ n).eval (2 * s))) =
      ((2 : ℝ) ^ (-(2 * s + 2 * (n : ℝ) - 1)) * (2 : ℝ) ^ (2 * s + 2 * (n : ℝ) + 1 - 2)) *
        (Real.Gamma (2 * s) / Real.Gamma (2 * s)) *
        ((n.factorial : ℝ) * (ascPochhammer ℝ n).eval (2 * s)) := by ring
    _ = (n.factorial : ℝ) * (ascPochhammer ℝ n).eval (2 * s) := by
      rw [h3, div_self hgam_ne, one_mul, one_mul]

/-- **Unconditional Barut--Girardello $SU(1,1)$ coherent-state resolution of the identity**:
for $s > 0$ (including Dual Susskind--Glogower at $s = 1/2$) and all
$\psi, \varphi \in \mathrm{BosonicFockSpace}$, the planar resolution integral over $\mathbb{C}$
converges and equals $\langle \psi, \varphi\rangle$. -/
theorem inner_resolutionOfIdentity_bgSU11 {s : ℝ} (hs : 0 < s) (ψ φ : BosonicFockSpace) :
    Integrable (fun z : ℂ ↦
        (bgSU11MomentWeight s (‖z‖ ^ 2) *
          genHypergeomReal (![] : Fin 0 → ℝ) ![2 * s] (‖z‖ ^ 2) : ℂ) *
          ⟪ψ, hypergeomCoherentState (![] : Fin 0 → ℝ) ![2 * s] z⟫_ℂ *
          ⟪hypergeomCoherentState (![] : Fin 0 → ℝ) ![2 * s] z, φ⟫_ℂ) ∧
      (1 / Real.pi : ℂ) * ∫ z : ℂ,
          (bgSU11MomentWeight s (‖z‖ ^ 2) *
            genHypergeomReal (![] : Fin 0 → ℝ) ![2 * s] (‖z‖ ^ 2) : ℂ) *
            ⟪ψ, hypergeomCoherentState (![] : Fin 0 → ℝ) ![2 * s] z⟫_ℂ *
            ⟪hypergeomCoherentState (![] : Fin 0 → ℝ) ![2 * s] z, φ⟫_ℂ =
        ⟪ψ, φ⟫_ℂ := by
  have hres := inner_resolutionOfIdentity_of_moment_eq
    (α := (![] : Fin 0 → ℝ)) (β := ![2 * s])
    (fun i ↦ Fin.elim0 i) (by simp; linarith)
    measurableSet_Ioi Subset.rfl (fun _ _ ↦ Or.inl (by omega))
    (fun _ hx ↦ bgSU11MomentWeight_nonneg hs hx)
    (integrableOn_bgSU11MomentWeight_mul_pow hs)
    (integral_bgSU11MomentWeight_mul_pow hs) ψ φ
  refine ⟨?_, ?_⟩
  · rw [← integrableOn_univ]
    exact hres.1.congr_set_ae planarMomentDomain_Ioi_zero_ae_eq_univ.symm
  · rw [← setIntegral_univ,
      ← setIntegral_congr_set planarMomentDomain_Ioi_zero_ae_eq_univ, hres.2]

/-- Confluent ${}_1 F_1(a; b; \cdot)$ Mellin-convolution moment weight on $(0, \infty)$ for
$0 < b < a$:
$w(x) = \frac{\Gamma(a)}{\Gamma(b)\Gamma(a - b)} x^{b - 1} \int_x^\infty u^{1 - a}
(u - x)^{a - b - 1} e^{-u}\,du$. -/
def confluentMomentWeight (a b x : ℝ) : ℝ :=
  (Real.Gamma a / (Real.Gamma b * Real.Gamma (a - b))) * x ^ (b - 1) *
    ∫ u in Ioi x, u ^ (1 - a) * (u - x) ^ (a - b - 1) * Real.exp (-u)

/-- Unfolding identity for `confluentMomentWeight`. -/
theorem confluentMomentWeight_def (a b x : ℝ) :
    confluentMomentWeight a b x =
      (Real.Gamma a / (Real.Gamma b * Real.Gamma (a - b))) * x ^ (b - 1) *
        ∫ u in Ioi x, u ^ (1 - a) * (u - x) ^ (a - b - 1) * Real.exp (-u) := rfl

/-- Evaluation of `confluentMomentWeight`. -/
@[simp, grind =]
theorem confluentMomentWeight_apply (a b x : ℝ) :
    confluentMomentWeight a b x =
      (Real.Gamma a / (Real.Gamma b * Real.Gamma (a - b))) * x ^ (b - 1) *
        ∫ u in Ioi x, u ^ (1 - a) * (u - x) ^ (a - b - 1) * Real.exp (-u) := rfl

/-- Nonnegativity of `confluentMomentWeight a b` on $(0, \infty)$ for $0 < b < a$. -/
theorem confluentMomentWeight_nonneg {a b x : ℝ} (hb : 0 < b) (hba : b < a) (hx : x ∈ Ioi 0) :
    0 ≤ confluentMomentWeight a b x := by
  have hxpos : 0 < x := hx
  have ha : 0 < a := hb.trans hba
  have hpref : 0 ≤ Real.Gamma a / (Real.Gamma b * Real.Gamma (a - b)) * x ^ (b - 1) :=
    mul_nonneg (div_nonneg (Real.Gamma_pos_of_pos ha).le
      (mul_pos (Real.Gamma_pos_of_pos hb) (Real.Gamma_pos_of_pos (by linarith))).le)
      (Real.rpow_nonneg hxpos.le _)
  refine mul_nonneg hpref (setIntegral_nonneg measurableSet_Ioi fun u hu ↦ ?_)
  have hux : 0 < u - x := sub_pos.mpr hu
  have hu_pos : 0 < u := hxpos.trans hu
  exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hu_pos.le _) (Real.rpow_nonneg hux.le _))
    (Real.exp_pos (-u)).le

private lemma confluent_slice_x_integrable_and_eq {a b u : ℝ} (hb : 0 < b) (hba : b < a)
    (hu : 0 < u) (n : ℕ) :
    IntegrableOn (fun x : ℝ ↦
        if x < u then x ^ (b + (n : ℝ) - 1) * u ^ (1 - a) * (u - x) ^ (a - b - 1) * Real.exp (-u)
        else 0) (Ioi 0) ∧
      ∫ x in Ioi (0 : ℝ),
        (if x < u then x ^ (b + (n : ℝ) - 1) * u ^ (1 - a) * (u - x) ^ (a - b - 1) * Real.exp (-u)
          else 0) =
        ProbabilityTheory.beta (b + n) (a - b) * (Real.exp (-u) * u ^ (n : ℝ)) := by
  have hbn : 0 < b + (n : ℝ) := add_pos_of_pos_of_nonneg hb (Nat.cast_nonneg n)
  have hab : 0 < a - b := sub_pos.mpr hba
  have hchart : (fun t : ℝ ↦ u * t) '' Ioo 0 1 = Ioo 0 u := by
    ext x
    simp only [mem_image, mem_Ioo]
    refine ⟨fun ⟨t, ⟨ht0, ht1⟩, ht⟩ ↦ ht ▸ ⟨mul_pos hu ht0, by nlinarith⟩, fun ⟨hx0, hxu⟩ ↦ ?_⟩
    exact ⟨x / u, ⟨div_pos hx0 hu, (div_lt_one hu).mpr hxu⟩, mul_div_cancel₀ x hu.ne'⟩
  have hderiv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt (fun s : ℝ ↦ u * s) u (Ioo 0 1) t :=
    fun t _ ↦ (((hasDerivAt_id' t).const_mul u).congr_deriv (by ring)).hasDerivWithinAt
  have hmono : MonotoneOn (fun t : ℝ ↦ u * t) (Ioo 0 1) :=
    fun _ _ _ _ hle ↦ mul_le_mul_of_nonneg_left hle hu.le
  let g : ℝ → ℝ := fun x ↦
    x ^ (b + (n : ℝ) - 1) * u ^ (1 - a) * (u - x) ^ (a - b - 1) * Real.exp (-u)
  have hpull : ∀ t ∈ Ioo (0 : ℝ) 1,
      u • g (u * t) =
        (Real.exp (-u) * u ^ (n : ℝ)) * (t ^ ((b + (n : ℝ)) - 1) * (1 - t) ^ ((a - b) - 1)) := by
    intro t ht
    dsimp only [g]
    have h1t : 0 < 1 - t := sub_pos.mpr ht.2
    have hut : u - u * t = u * (1 - t) := by ring
    have hupow : u * (u ^ (b + (n : ℝ) - 1) * u ^ (1 - a) * u ^ (a - b - 1)) = u ^ (n : ℝ) := by
      calc
        u * (u ^ (b + (n : ℝ) - 1) * u ^ (1 - a) * u ^ (a - b - 1)) =
          u ^ (1 : ℝ) * (u ^ (b + (n : ℝ) - 1) * u ^ (1 - a) * u ^ (a - b - 1)) := by
          rw [Real.rpow_one]
        _ = u ^ (1 + (b + (n : ℝ) - 1) + (1 - a) + (a - b - 1)) := by
          rw [← Real.rpow_add hu, ← Real.rpow_add hu, ← Real.rpow_add hu]; congr 1; ring
        _ = u ^ (n : ℝ) := by congr 1; ring
    rw [smul_eq_mul, hut, Real.mul_rpow hu.le ht.1.le, Real.mul_rpow hu.le h1t.le]
    linear_combination Real.exp (-u) * t ^ (b + (n : ℝ) - 1) * (1 - t) ^ (a - b - 1) * hupow
  have hg_Ioo : IntegrableOn g (Ioo 0 u) := by
    rw [← hchart, integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn measurableSet_Ioo
      hderiv hmono]
    have hbeta : IntegrableOn
        (fun t : ℝ ↦ (Real.exp (-u) * u ^ (n : ℝ)) *
          (t ^ ((b + (n : ℝ)) - 1) * (1 - t) ^ ((a - b) - 1))) (Ioo 0 1) :=
      (TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨hbn, hab⟩).const_mul
        (Real.exp (-u) * u ^ (n : ℝ))
    exact hbeta.congr_fun (fun t ht ↦ (hpull t ht).symm) measurableSet_Ioo
  have hind_eq : ∀ x ∈ Ioi (0 : ℝ),
      (if x < u then g x else 0) = (Ioo 0 u).indicator g x := by
    intro x hx
    by_cases hxu : x < u
    · have hmem : x ∈ Ioo 0 u := ⟨hx, hxu⟩
      simp [hxu, hmem]
    · have hnmem : x ∉ Ioo 0 u := fun h ↦ hxu h.2
      simp [hxu, hnmem]
  have hIoi_inter : Ioo 0 u ∩ Ioi 0 = Ioo 0 u :=
    inter_eq_left.mpr Ioo_subset_Ioi_self
  refine ⟨?_, ?_⟩
  · have hind_int : IntegrableOn ((Ioo 0 u).indicator g) (Ioi 0) := by
      rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioo]
      change IntegrableOn g (Ioo 0 u) (volume.restrict (Ioi 0))
      rw [IntegrableOn, Measure.restrict_restrict measurableSet_Ioo, hIoi_inter]
      exact hg_Ioo
    exact hind_int.congr_fun (fun x hx ↦ (hind_eq x hx).symm) measurableSet_Ioi
  · rw [setIntegral_congr_fun measurableSet_Ioi hind_eq,
      setIntegral_indicator measurableSet_Ioo, inter_comm, hIoi_inter, ← hchart,
      integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioo hderiv hmono,
      setIntegral_congr_fun measurableSet_Ioo hpull, integral_const_mul,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      TauCeti.integral_rpow_mul_one_sub_rpow hbn hab, mul_comm]

private lemma integrable_confluent_prod {a b : ℝ} (hb : 0 < b) (hba : b < a) (n : ℕ) :
    Integrable (Function.uncurry fun x u : ℝ ↦
      if x < u then x ^ (b + (n : ℝ) - 1) * u ^ (1 - a) * (u - x) ^ (a - b - 1) * Real.exp (-u)
      else 0) ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
  have hmeas : Measurable (Function.uncurry fun x u : ℝ ↦
      if x < u then x ^ (b + (n : ℝ) - 1) * u ^ (1 - a) * (u - x) ^ (a - b - 1) * Real.exp (-u)
      else 0) := by
    refine Measurable.ite (measurableSet_lt measurable_fst measurable_snd) ?_ measurable_const
    exact (((measurable_fst.pow_const _).mul (measurable_snd.pow_const _)).mul
      ((measurable_snd.sub measurable_fst).pow_const _)).mul (Real.measurable_exp.comp
      measurable_snd.neg)
  rw [integrable_prod_iff' hmeas.aestronglyMeasurable]
  refine ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact (confluent_slice_x_integrable_and_eq hb hba hu n).1
  · have hgam : IntegrableOn
        (fun u : ℝ ↦ ProbabilityTheory.beta (b + n) (a - b) * (Real.exp (-u) * u ^ (n : ℝ)))
        (Ioi 0) := by
      have hg : IntegrableOn (fun u : ℝ ↦ Real.exp (-u) * u ^ (((n : ℝ) + 1) - 1)) (Ioi 0) :=
        Real.GammaIntegral_convergent (s := (n : ℝ) + 1) (by positivity)
      have hgm : IntegrableOn
          (fun u : ℝ ↦ ProbabilityTheory.beta (b + n) (a - b) *
            (Real.exp (-u) * u ^ (((n : ℝ) + 1) - 1))) (Ioi 0) :=
        hg.const_mul (ProbabilityTheory.beta (b + n) (a - b))
      refine hgm.congr_fun (fun u _ ↦ ?_) measurableSet_Ioi
      dsimp only
      rw [add_sub_cancel_right]
    refine hgam.congr_fun (fun u hu ↦ ?_) measurableSet_Ioi
    dsimp only [Function.uncurry_apply_pair]
    rw [← (confluent_slice_x_integrable_and_eq hb hba hu n).2]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    split_ifs with hxu
    · have hux : 0 < u - x := sub_pos.mpr hxu
      exact (Real.norm_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
        (Real.rpow_nonneg (mem_Ioi.mp hx).le _) (Real.rpow_nonneg (mem_Ioi.mp hu).le _))
        (Real.rpow_nonneg hux.le _)) (Real.exp_pos (-u)).le)).symm
    · simp

/-- Integrability of all Stieltjes moments of `confluentMomentWeight a b` on $(0, \infty)$ for
$0 < b < a$. -/
theorem integrableOn_confluentMomentWeight_mul_pow {a b : ℝ} (hb : 0 < b) (hba : b < a) (n : ℕ) :
    IntegrableOn (fun x : ℝ ↦ confluentMomentWeight a b x * x ^ n) (Ioi 0) := by
  have hleft : IntegrableOn (fun x : ℝ ↦ (Real.Gamma a / (Real.Gamma b * Real.Gamma (a - b))) *
      ∫ u in Ioi (0 : ℝ), Function.uncurry (fun x u : ℝ ↦
        if x < u then x ^ (b + (n : ℝ) - 1) * u ^ (1 - a) * (u - x) ^ (a - b - 1) * Real.exp (-u)
        else 0) (x, u)) (Ioi 0) :=
    ((integrable_confluent_prod hb hba n).integral_prod_left).const_mul
      (Real.Gamma a / (Real.Gamma b * Real.Gamma (a - b)))
  refine hleft.congr_fun (fun x (hx : 0 < x) ↦ ?_) measurableSet_Ioi
  dsimp only [Function.uncurry_apply_pair]
  have hu_eq : ∫ u in Ioi (0 : ℝ),
      (if x < u then x ^ (b + (n : ℝ) - 1) * u ^ (1 - a) * (u - x) ^ (a - b - 1) * Real.exp (-u)
        else 0) =
      x ^ (b + (n : ℝ) - 1) *
        ∫ u in Ioi x, u ^ (1 - a) * (u - x) ^ (a - b - 1) * Real.exp (-u) := by
    let h : ℝ → ℝ := fun u ↦ u ^ (1 - a) * (u - x) ^ (a - b - 1) * Real.exp (-u)
    have hind : ∀ u ∈ Ioi (0 : ℝ),
        (if x < u then x ^ (b + (n : ℝ) - 1) * u ^ (1 - a) * (u - x) ^ (a - b - 1) * Real.exp (-u)
          else 0) =
          (Ioi x).indicator (fun u ↦ x ^ (b + (n : ℝ) - 1) * h u) u := by
      intro u _
      by_cases hxu : x < u
      · simp [hxu, h, mul_assoc]
      · simp [hxu]
    have hinter : Ioi x ∩ Ioi 0 = Ioi x :=
      inter_eq_left.mpr fun u hu ↦ hx.trans hu
    rw [setIntegral_congr_fun measurableSet_Ioi hind, setIntegral_indicator measurableSet_Ioi,
      inter_comm, hinter, integral_const_mul]
  rw [hu_eq, confluentMomentWeight_apply]
  have hxpow : x ^ (b + (n : ℝ) - 1) = x ^ (b - 1) * x ^ n := by
    rw [show b + (n : ℝ) - 1 = (b - 1) + (n : ℝ) by ring, Real.rpow_add hx, Real.rpow_natCast]
  rw [hxpow]
  ring

/-- Stieltjes moment identity $\int_0^\infty w_{a, b}(x) x^n\,dx = {}_1\rho_1(a; b; n)$ for the
confluent Mellin-convolution weight with $0 < b < a$. -/
theorem integral_confluentMomentWeight_mul_pow {a b : ℝ} (hb : 0 < b) (hba : b < a) (n : ℕ) :
    ∫ x in Ioi (0 : ℝ), confluentMomentWeight a b x * x ^ n =
      hypergeomRho ![a] ![b] n := by
  have ha : 0 < a := hb.trans hba
  have hab : 0 < a - b := sub_pos.mpr hba
  have hswap := integral_integral_swap (integrable_confluent_prod hb hba n)
  have hlhs : ∫ x in Ioi (0 : ℝ), confluentMomentWeight a b x * x ^ n =
      (Real.Gamma a / (Real.Gamma b * Real.Gamma (a - b))) *
        ∫ x in Ioi (0 : ℝ), ∫ u in Ioi (0 : ℝ),
          (if x < u then
              x ^ (b + (n : ℝ) - 1) * u ^ (1 - a) * (u - x) ^ (a - b - 1) * Real.exp (-u)
            else 0) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
    let h : ℝ → ℝ := fun u ↦ u ^ (1 - a) * (u - x) ^ (a - b - 1) * Real.exp (-u)
    have hind : ∀ u ∈ Ioi (0 : ℝ),
        (if x < u then x ^ (b + (n : ℝ) - 1) * u ^ (1 - a) * (u - x) ^ (a - b - 1) * Real.exp (-u)
          else 0) =
          (Ioi x).indicator (fun u ↦ x ^ (b + (n : ℝ) - 1) * h u) u := by
      intro u _
      by_cases hxu : x < u
      · simp [hxu, h, mul_assoc]
      · simp [hxu]
    have hinter : Ioi x ∩ Ioi 0 = Ioi x := inter_eq_left.mpr fun u hu ↦ hx.trans hu
    rw [setIntegral_congr_fun measurableSet_Ioi hind, setIntegral_indicator measurableSet_Ioi,
      inter_comm, hinter, integral_const_mul, confluentMomentWeight_apply]
    have hxpow : x ^ (b + (n : ℝ) - 1) = x ^ (b - 1) * x ^ n := by
      rw [show b + (n : ℝ) - 1 = (b - 1) + (n : ℝ) by ring, Real.rpow_add hx, Real.rpow_natCast]
    rw [hxpow]; ring
  have hrhs : ∫ u in Ioi (0 : ℝ), ∫ x in Ioi (0 : ℝ),
      (if x < u then x ^ (b + (n : ℝ) - 1) * u ^ (1 - a) * (u - x) ^ (a - b - 1) * Real.exp (-u)
        else 0) =
      ProbabilityTheory.beta (b + n) (a - b) * (n.factorial : ℝ) := by
    rw [setIntegral_congr_fun measurableSet_Ioi
      (fun u hu ↦ (confluent_slice_x_integrable_and_eq hb hba hu n).2),
      integral_const_mul]
    have hgam : ∫ u in Ioi (0 : ℝ), Real.exp (-u) * u ^ (n : ℝ) = (n.factorial : ℝ) := by
      have h1 : ∫ u in Ioi (0 : ℝ), Real.exp (-u) * u ^ (n : ℝ) =
          ∫ u in Ioi (0 : ℝ), Real.exp (-u) * u ^ (((n : ℝ) + 1) - 1) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
        rw [add_sub_cancel_right]
      rw [h1, ← Real.Gamma_eq_integral (by positivity), Real.Gamma_nat_eq_factorial]
    rw [hgam]
  have hswap' : ∫ x in Ioi (0 : ℝ), ∫ u in Ioi (0 : ℝ),
      (if x < u then x ^ (b + (n : ℝ) - 1) * u ^ (1 - a) * (u - x) ^ (a - b - 1) * Real.exp (-u)
        else 0) =
      ∫ u in Ioi (0 : ℝ), ∫ x in Ioi (0 : ℝ),
      (if x < u then x ^ (b + (n : ℝ) - 1) * u ^ (1 - a) * (u - x) ^ (a - b - 1) * Real.exp (-u)
        else 0) := hswap
  rw [hlhs, hswap', hrhs, ProbabilityTheory.beta,
    show b + (n : ℝ) + (a - b) = a + (n : ℝ) by ring,
    gamma_add_nat_eq_mul_ascPochhammer hb n, gamma_add_nat_eq_mul_ascPochhammer ha n,
    hypergeomRho_singleton_singleton]
  have hGa : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  have hGb : Real.Gamma b ≠ 0 := (Real.Gamma_pos_of_pos hb).ne'
  have hGab : Real.Gamma (a - b) ≠ 0 := (Real.Gamma_pos_of_pos hab).ne'
  have hPa : (ascPochhammer ℝ n).eval a ≠ 0 := (ascPochhammer_pos n a ha).ne'
  field_simp

/-- **Unconditional confluent ${}_1 F_1$ coherent-state resolution of the identity**:
for $0 < b < a$ and all $\psi, \varphi \in \mathrm{BosonicFockSpace}$, the planar resolution
integral over $\mathbb{C}$ converges and equals $\langle \psi, \varphi\rangle$. -/
theorem inner_resolutionOfIdentity_confluent {a b : ℝ} (hb : 0 < b) (hba : b < a)
    (ψ φ : BosonicFockSpace) :
    Integrable (fun z : ℂ ↦
        (confluentMomentWeight a b (‖z‖ ^ 2) *
          genHypergeomReal ![a] ![b] (‖z‖ ^ 2) : ℂ) *
          ⟪ψ, hypergeomCoherentState ![a] ![b] z⟫_ℂ *
          ⟪hypergeomCoherentState ![a] ![b] z, φ⟫_ℂ) ∧
      (1 / Real.pi : ℂ) * ∫ z : ℂ,
          (confluentMomentWeight a b (‖z‖ ^ 2) *
            genHypergeomReal ![a] ![b] (‖z‖ ^ 2) : ℂ) *
            ⟪ψ, hypergeomCoherentState ![a] ![b] z⟫_ℂ *
            ⟪hypergeomCoherentState ![a] ![b] z, φ⟫_ℂ =
        ⟪ψ, φ⟫_ℂ := by
  have ha : 0 < a := hb.trans hba
  have hres := inner_resolutionOfIdentity_of_moment_eq
    (α := ![a]) (β := ![b])
    (by simp [ha]) (by simp [hb])
    measurableSet_Ioi Subset.rfl (fun _ _ ↦ Or.inl (by omega))
    (fun _ hx ↦ confluentMomentWeight_nonneg hb hba hx)
    (integrableOn_confluentMomentWeight_mul_pow hb hba)
    (integral_confluentMomentWeight_mul_pow hb hba) ψ φ
  refine ⟨?_, ?_⟩
  · rw [← integrableOn_univ]
    exact hres.1.congr_set_ae planarMomentDomain_Ioi_zero_ae_eq_univ.symm
  · rw [← setIntegral_univ,
      ← setIntegral_congr_set planarMomentDomain_Ioi_zero_ae_eq_univ, hres.2]

private lemma ascPochhammer_eval_one (n : ℕ) :
    (ascPochhammer ℝ n).eval (1 : ℝ) = (n.factorial : ℝ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ih, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    ring

/-- For Susskind--Glogower parameters $p = 1, q = 0, \alpha = (1)$, the moment sequence
${}_1\rho_0(1; \cdot; n)$ is identically $1$. -/
theorem hypergeomRho_susskindGlogower (n : ℕ) :
    hypergeomRho ![(1 : ℝ)] (![] : Fin 0 → ℝ) n = 1 := by
  rw [hypergeomRho_singleton_empty, ascPochhammer_eval_one,
    div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]

/-- At the Susskind--Glogower Bargmann value $s = 1/2$, the Perelomov Beta weight formula vanishes
identically. -/
theorem sg_formal_weight_zero (x : ℝ) : perelomovSU11MomentWeight (1 / 2) x = 0 := by
  simp [perelomovSU11MomentWeight]

/-- The unnormalized boundary kernel $(1 - x)^{-1}$ is not integrable on $(0, 1)$. -/
theorem not_integrableOn_sg_limit_weight :
    ¬ IntegrableOn (fun x : ℝ ↦ (1 - x) ^ (-1 : ℝ)) (Ioo 0 1) := by
  intro hint
  have hbeta : IntegrableOn (fun x : ℝ ↦ x ^ ((1 : ℝ) - 1) * (1 - x) ^ ((0 : ℝ) - 1))
      (Ioo 0 1) := by
    refine hint.congr_fun (fun x _ ↦ ?_) measurableSet_Ioo
    dsimp only
    rw [sub_self, Real.rpow_zero, one_mul, zero_sub]
  have hpos := (TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff (a := 1) (b := 0)).mp hbeta
  linarith [hpos.2]

/-- **Susskind--Glogower moment-density impossibility**: no Lebesgue-integrable function `w` on
$(0, 1)$ satisfies $\int_0^1 w(x) x^n\,dx = {}_1\rho_0(1; \cdot; n)$ for every $n \in \mathbb{N}$
(the Hausdorff moment measure is the boundary Dirac point mass $\delta_1$). -/
theorem not_exists_integrable_moment_weight_susskindGlogower :
    ¬ ∃ w : ℝ → ℝ, IntegrableOn w (Ioo 0 1) ∧
      ∀ n : ℕ, ∫ x in Ioo (0 : ℝ) 1, w x * x ^ n =
        hypergeomRho ![(1 : ℝ)] (![] : Fin 0 → ℝ) n := by
  rintro ⟨w, hw_int, hw_mom⟩
  have hlim0 : Tendsto (fun n : ℕ ↦ ∫ x in Ioo (0 : ℝ) 1, w x * x ^ n) atTop (𝓝 0) := by
    have hzero : (0 : ℝ) = ∫ _ in Ioo (0 : ℝ) 1, (0 : ℝ) := by simp
    conv_rhs => rw [hzero]
    refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖w x‖)
      (fun n ↦ hw_int.1.mul (Continuous.aestronglyMeasurable (by fun_prop))) hw_int.norm ?_ ?_
    · intro n
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hx.1.le n)]
      exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hx.1.le hx.2.le)
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      have hpow : Tendsto (fun n : ℕ ↦ x ^ n) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one hx.1.le hx.2
      have hconst : Tendsto (fun _ : ℕ ↦ w x) atTop (𝓝 (w x)) := tendsto_const_nhds
      simpa using hconst.mul hpow
  have hlim1 : Tendsto (fun n : ℕ ↦ ∫ x in Ioo (0 : ℝ) 1, w x * x ^ n) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr fun n ↦ ?_
    rw [hw_mom n, hypergeomRho_susskindGlogower]
  linarith [tendsto_nhds_unique hlim0 hlim1]

/-- **Confluent negative-Hankel-determinant counterexample**: for positive parameters
$p = 1, q = 1, \alpha = (1/4), \beta = (2)$ ($R = \infty$), no nonnegative density `w` on
$(0, \infty)$ can match even the first three moments ${}_1\rho_1(1/4; 2; n)$ ($n = 0, 1, 2$),
because $\int_0^\infty w(x)(x - 8)^2\,dx = \mu_2 - 16\mu_1 + 64\mu_0 = -128/5 < 0$. -/
theorem not_exists_nonneg_moment_weight_confluent_quarter_two :
    ¬ ∃ w : ℝ → ℝ, (∀ x ∈ Ioi (0 : ℝ), 0 ≤ w x) ∧
      (∀ n ≤ 2, IntegrableOn (fun x : ℝ ↦ w x * x ^ n) (Ioi 0)) ∧
      (∀ n ≤ 2, ∫ x in Ioi (0 : ℝ), w x * x ^ n =
        hypergeomRho ![(1 / 4 : ℝ)] ![(2 : ℝ)] n) := by
  rintro ⟨w, hw_nonneg, hw_int, hw_mom⟩
  have hm0 : ∫ x in Ioi (0 : ℝ), w x * x ^ 0 = 1 := by
    rw [hw_mom 0 (by omega), hypergeomRho_zero]
  have hm1 : ∫ x in Ioi (0 : ℝ), w x * x ^ 1 = 8 := by
    rw [hw_mom 1 (by omega), hypergeomRho_singleton_singleton]
    simp
    norm_num
  have hm2 : ∫ x in Ioi (0 : ℝ), w x * x ^ 2 = 192 / 5 := by
    rw [hw_mom 2 (by omega), hypergeomRho_singleton_singleton]
    simp [Nat.factorial, ascPochhammer_succ_eval]
    norm_num
  have hint0 := hw_int 0 (by omega)
  have hint1 := hw_int 1 (by omega)
  have hint2 := hw_int 2 (by omega)
  have hnonneg : 0 ≤ ∫ x in Ioi (0 : ℝ), w x * (x - 8) ^ 2 :=
    setIntegral_nonneg measurableSet_Ioi fun x hx ↦
      mul_nonneg (hw_nonneg x hx) (sq_nonneg _)
  have hquad : ∫ x in Ioi (0 : ℝ), w x * (x - 8) ^ 2 = -128 / 5 := by
    have hfun : (fun x : ℝ ↦ w x * (x - 8) ^ 2) =
        fun x : ℝ ↦ (w x * x ^ 2 - 16 * (w x * x ^ 1)) + 64 * (w x * x ^ 0) := by
      ext x; ring
    have hadd := integral_add (hint2.sub (hint1.const_mul 16)) (hint0.const_mul 64)
    have hsub := integral_sub hint2 (hint1.const_mul 16)
    simp only [Pi.sub_apply] at hadd hsub
    rw [hfun, hadd, hsub, integral_const_mul, integral_const_mul, hm0, hm1, hm2]
    norm_num
  linarith

end Papers.arxiv_1910_08180
end
