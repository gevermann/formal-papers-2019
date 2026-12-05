module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanan A. Wahash, Mohammed S. Abdo, Satish
   K. Panchal, Sandeep P. Bhairat, "Existence of solution for Hilfer fractional differential
   problem with nonlocal boundary condition", arXiv:1909.13679 (v1),
   https://arxiv.org/abs/1909.13679v1. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1909_13679.NonlocalBVP

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Beta Constants, Hölder Weighted Estimates, and Contraction Hypotheses

Formalizes the Beta-function constants $\Lambda_{q,\mu,\gamma}$ and $\Delta_{q,\mu,\gamma}$,
the Hölder weighted integral bounds (eqs. (3.11)–(3.13)), the repaired contraction constant
$\mathcal{G}$ (eq. (3.14)), the hypotheses `(H1)`–`(H3)`, and the isometric profile map
`nonlocalProfileMap` and shared weighted lift / interval helpers (such as
`rpow_sub_mul_sub_rpow_eq_one`) from Section 3 of Hanan A. Wahash, Mohammed S. Abdo, Satish K.
Panchal, and Sandeep P. Bhairat, *Existence of solution for Hilfer fractional differential problem
with nonlocal boundary condition*, `arXiv:1909.13679v1` (2019), over an arbitrary real Banach
space $E$ under standard Lean axioms.
-/

public section

namespace Papers.arxiv_1909_13679

open MeasureTheory Dynamics Filter Set
open scoped Topology Interval ENNReal

/-! ### 1. Beta Constants and Hölder Weighted Integral Estimates (eqs. (3.11)–(3.13)) -/

section BetaAndHolder

/-- Beta-function constant $\Lambda_{q, \mu, \gamma} =
\frac{\Gamma(q(\mu - 1) + 1)\,\Gamma(q(\gamma - 1) + 1)}{\Gamma(q(\mu + \gamma - 2) + 2)}$. -/
@[expose] noncomputable def betaLambda (q μ γ : ℝ) : ℝ :=
  Real.Gamma (q * (μ - 1) + 1) * Real.Gamma (q * (γ - 1) + 1) / Real.Gamma (q * (μ + γ - 2) + 2)

/-- Definitional unfolding of `betaLambda`. -/
lemma betaLambda_def (q μ γ : ℝ) :
    betaLambda q μ γ =
      Real.Gamma (q * (μ - 1) + 1) * Real.Gamma (q * (γ - 1) + 1) /
        Real.Gamma (q * (μ + γ - 2) + 2) := rfl

/-- Beta-function constant $\Delta_{q, \mu, \gamma} =
\frac{\Gamma(q(\mu - \gamma) + 1)\,\Gamma(q(\gamma - 1) + 1)}{\Gamma(q(\mu - 1) + 2)}$. -/
@[expose] noncomputable def betaDelta (q μ γ : ℝ) : ℝ :=
  Real.Gamma (q * (μ - γ) + 1) * Real.Gamma (q * (γ - 1) + 1) / Real.Gamma (q * (μ - 1) + 2)

/-- Definitional unfolding of `betaDelta`. -/
lemma betaDelta_def (q μ γ : ℝ) :
    betaDelta q μ γ =
      Real.Gamma (q * (μ - γ) + 1) * Real.Gamma (q * (γ - 1) + 1) /
        Real.Gamma (q * (μ - 1) + 2) := rfl

/-- Basic positivity and conjugate-exponent identities for $1 / \mu < p$, $1 < q$,
$1 / p + 1 / q = 1$. -/
lemma holder_exponent_props {μ p q : ℝ}
    (hμ₀ : 0 < μ) (hp : 1 / μ < p) (hq : 1 < q) (hpq : 1 / p + 1 / q = 1) :
    0 < p ∧ 0 < q ∧ p.HolderConjugate q ∧ 0 < q * (μ - 1) + 1 ∧
      0 < (μ - 1) * q + 1 ∧ ((μ - 1) * q + 1) / q = μ - 1 / p := by
  have hp_pos : 0 < p := lt_trans (one_div_pos.mpr hμ₀) hp
  have hq_pos : 0 < q := zero_lt_one.trans hq
  have hp1 : 1 < p := (div_lt_one hp_pos).mp (by linarith [one_div_pos.mpr hq_pos])
  have h1p_lt : 1 / p < μ := by rw [div_lt_iff₀ hp_pos, mul_comm]; exact (div_lt_iff₀ hμ₀).mp hp
  have hmul : q * (1 / p) + 1 = q := by
    have hm := congrArg (q * ·) hpq; rwa [mul_add, mul_one_div_cancel hq_pos.ne', mul_one] at hm
  have hpos1 : 0 < q * (μ - 1) + 1 := by have := mul_lt_mul_of_pos_left h1p_lt hq_pos; nlinarith
  exact ⟨hp_pos, hq_pos, Real.holderConjugate_iff.mpr ⟨hp1, by simpa only [one_div] using hpq⟩,
    hpos1, by linarith [mul_comm q (μ - 1)], by rw [div_eq_iff hq_pos.ne']; linarith⟩

/-- Positivity $\Lambda_{q, \mu, \gamma} > 0$ when $0 < \mu \le \gamma \le 1$, $p > 1 / \mu$,
$q > 1$, and $1 / p + 1 / q = 1$. -/
theorem betaLambda_pos {μ γ p q : ℝ}
    (hμ₀ : 0 < μ) (hμγ : μ ≤ γ) (hp : 1 / μ < p) (hq : 1 < q) (hpq : 1 / p + 1 / q = 1) :
    0 < betaLambda q μ γ := by
  obtain ⟨_, hq_pos, _, h1, _, _⟩ := holder_exponent_props hμ₀ hp hq hpq
  exact div_pos (mul_pos (Real.Gamma_pos_of_pos h1) (Real.Gamma_pos_of_pos (by nlinarith)))
    (Real.Gamma_pos_of_pos (by nlinarith))

/-- Positivity $\Delta_{q, \mu, \gamma} > 0$ when $0 < \mu \le \gamma \le 1$, $p > 1 / \mu$,
$q > 1$, and $1 / p + 1 / q = 1$. -/
theorem betaDelta_pos {μ γ p q : ℝ}
    (hμ₀ : 0 < μ) (hμγ : μ ≤ γ) (hγ₁ : γ ≤ 1) (hp : 1 / μ < p) (hq : 1 < q)
    (hpq : 1 / p + 1 / q = 1) : 0 < betaDelta q μ γ := by
  obtain ⟨_, hq_pos, _, h1, _, _⟩ := holder_exponent_props hμ₀ hp hq hpq
  exact div_pos (mul_pos (Real.Gamma_pos_of_pos (by nlinarith))
    (Real.Gamma_pos_of_pos (by nlinarith))) (Real.Gamma_pos_of_pos (by nlinarith))

private lemma intervalIntegral_sub_rpow_mul_sub_rpow_eq_gamma {α β a x : ℝ}
    (hα : 0 < α) (hβ : -1 < β) (hax : a < x) :
    (∫ s in a..x, (x - s) ^ (α - 1) * (s - a) ^ β) =
      (Real.Gamma α * Real.Gamma (β + 1) / Real.Gamma (α + β + 1)) * (x - a) ^ (α + β) := by
  rw [intervalIntegral.integral_of_le hax.le, integral_Ioc_eq_integral_Ioo]
  have hrl : (∫ s in Ioo a x, (x - s) ^ (α - 1) * (s - a) ^ β) =
      Real.Gamma α * riemannLiouvilleIntegral α a (fun s ↦ (s - a) ^ β) x := by
    rw [riemannLiouvilleIntegral_def, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by
      rw [smul_eq_mul, ← mul_assoc, mul_div_cancel₀ _ (Real.Gamma_pos_of_pos hα).ne']
  rw [hrl, riemannLiouvilleIntegral_sub_rpow hα hβ hax, ← mul_assoc, ← mul_div_assoc]

/-- Exact Beta-integral evaluation on $(a, x)$ for $\Lambda_{q, \mu, \gamma}$:
$\int_a^x (x - s)^{(\mu - 1)q} (s - a)^{(\gamma - 1)q}\,\mathrm{d}s =
\Lambda_{q,\mu,\gamma} (x - a)^{q(\mu + \gamma - 2) + 1}$. -/
theorem intervalIntegral_rpow_mul_rpow_eq_betaLambda {μ γ p q a x : ℝ}
    (hμ₀ : 0 < μ) (hμγ : μ ≤ γ) (hp : 1 / μ < p) (hq : 1 < q) (hpq : 1 / p + 1 / q = 1)
    (hax : a < x) :
    (∫ s in a..x, (x - s) ^ ((μ - 1) * q) * (s - a) ^ ((γ - 1) * q)) =
      betaLambda q μ γ * (x - a) ^ (q * (μ + γ - 2) + 1) := by
  obtain ⟨_, hq_pos, _, h1, _, _⟩ := holder_exponent_props hμ₀ hp hq hpq
  have h := intervalIntegral_sub_rpow_mul_sub_rpow_eq_gamma
    (α := q * (μ - 1) + 1) (β := q * (γ - 1)) h1 (by nlinarith) hax
  rw [show q * (μ - 1) + 1 - 1 = (μ - 1) * q by ring,
    show q * (γ - 1) = (γ - 1) * q by ring] at h
  rw [h, betaLambda_def]; congr 1
  · congr 1
    · congr 1; ring_nf
    · congr 1; ring
  · congr 1; ring

/-- Exact Beta-integral evaluation on $(a, x)$ for $\Delta_{q, \mu, \gamma}$:
$\int_a^x (x - s)^{(\mu - \gamma)q} (s - a)^{(\gamma - 1)q}\,\mathrm{d}s =
\Delta_{q,\mu,\gamma} (x - a)^{q(\mu - 1) + 1}$. -/
theorem intervalIntegral_rpow_mul_rpow_eq_betaDelta {μ γ p q a x : ℝ}
    (hμ₀ : 0 < μ) (hμγ : μ ≤ γ) (hγ₁ : γ ≤ 1) (hp : 1 / μ < p) (hq : 1 < q)
    (hpq : 1 / p + 1 / q = 1) (hax : a < x) :
    (∫ s in a..x, (x - s) ^ ((μ - γ) * q) * (s - a) ^ ((γ - 1) * q)) =
      betaDelta q μ γ * (x - a) ^ (q * (μ - 1) + 1) := by
  obtain ⟨_, hq_pos, _, h1, _, _⟩ := holder_exponent_props hμ₀ hp hq hpq
  have h := intervalIntegral_sub_rpow_mul_sub_rpow_eq_gamma
    (α := q * (μ - γ) + 1) (β := q * (γ - 1)) (by nlinarith) (by nlinarith) hax
  rw [show q * (μ - γ) + 1 - 1 = (μ - γ) * q by ring,
    show q * (γ - 1) = (γ - 1) * q by ring] at h
  rw [h, betaDelta_def]; congr 1
  · congr 1
    · congr 1; ring_nf
    · congr 1; ring
  · congr 1; ring

/-- `MemLp` membership for an a.e.-nonnegative function whose $p$-th power is integrable. -/
lemma memLp_of_nonneg_of_integrableOn_rpow {s : Set ℝ} {p : ℝ} (hp : 0 < p) {f : ℝ → ℝ}
    (hf_nn : ∀ᵐ t ∂volume.restrict s, 0 ≤ f t) (hf_int : IntegrableOn (fun t ↦ f t ^ p) s) :
    MemLp f (ENNReal.ofReal p) (volume.restrict s) := by
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have haes : AEStronglyMeasurable f (volume.restrict s) :=
    ((Real.continuous_rpow_const (inv_nonneg.mpr hp.le)).measurable.comp_aemeasurable
      hf_int.aemeasurable).aestronglyMeasurable.congr
      (hf_nn.mono fun t ht ↦ Real.rpow_rpow_inv ht hp.ne')
  rw [← memLp_norm_rpow_iff haes hp0 ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp.le,
    ENNReal.div_self hp0 ENNReal.ofReal_ne_top, memLp_one_iff_integrable]
  exact hf_int.congr (hf_nn.mono fun t ht ↦ by dsimp only; rw [Real.norm_of_nonneg ht])

/-- `MemLp` membership for $\rho$ on any subinterval $(u, v] \subseteq (a, b]$. -/
lemma memLp_rho_Ioc {a u v b p : ℝ} {ρ : ℝ → ℝ}
    (hau : a ≤ u) (hvb : v ≤ b) (hp : 0 < p) (hρ_nn : ∀ s ∈ Icc a b, 0 ≤ ρ s)
    (hρ_int : IntegrableOn (fun s ↦ ρ s ^ p) (Ioc a b)) :
    MemLp ρ (ENNReal.ofReal p) (volume.restrict (Ioc u v)) :=
  (memLp_of_nonneg_of_integrableOn_rpow hp
    ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ hρ_nn s (Ioc_subset_Icc_self hs))
    hρ_int).mono_measure (Measure.restrict_mono (Ioc_subset_Ioc hau hvb) le_rfl)

/-- `MemLp` membership for $(x - s)^\alpha (s - a)^\beta$ on $(u, v] \subseteq (a, x]$. -/
lemma memLp_sub_rpow_mul_sub_rpow {a u v x α β q : ℝ}
    (hau : a ≤ u) (huv : u ≤ v) (hvx : v ≤ x) (hq : 0 < q)
    (hαq : 0 < α * q + 1) (hβq : 0 < β * q + 1) :
    MemLp (fun s ↦ (x - s) ^ α * (s - a) ^ β) (ENNReal.ofReal q) (volume.restrict (Ioc u v)) := by
  have hax : a ≤ x := hau.trans (huv.trans hvx)
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le hax).mp
    (intervalIntegrable_sub_rpow_mul_sub_rpow (a := a) (x := x)
      (p := β * q + 1) (q := α * q + 1) hβq hαq hax)
  have hae : ∀ P : ℝ → Prop, (∀ s ∈ Ioo a x, P s) → ∀ᵐ s ∂volume.restrict (Ioc a x), P s := by
    intro P hP; rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [Ioo_ae_eq_Ioc] with s hs hm using hP s (hs.mpr hm)
  refine (memLp_of_nonneg_of_integrableOn_rpow hq
    (hae _ fun s hs ↦ mul_nonneg (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)
      (Real.rpow_nonneg (sub_pos.mpr hs.1).le _))
    (hi.congr (hae _ fun s hs ↦ by
      dsimp only; rw [Real.mul_rpow (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)
        (Real.rpow_nonneg (sub_pos.mpr hs.1).le _), ← Real.rpow_mul (sub_pos.mpr hs.2).le,
        ← Real.rpow_mul (sub_pos.mpr hs.1).le, mul_comm ((s - a) ^ _), add_sub_cancel_right,
        add_sub_cancel_right]))).mono_measure
    (Measure.restrict_mono (Ioc_subset_Ioc hau hvx) le_rfl)

/-- Hölder inequality for nonnegative kernel $K$ and weight $\rho$ on a subinterval $[u, v]$. -/
lemma holder_subinterval_nonneg {a u v b p q : ℝ} {K ρ : ℝ → ℝ}
    (hau : a ≤ u) (huv : u ≤ v) (hvb : v ≤ b) (hp : 1 < p) (hq : 1 < q)
    (hpq : 1 / p + 1 / q = 1) (hK_nn : ∀ s ∈ Ioo u v, 0 ≤ K s)
    (hK_int : IntervalIntegrable (fun s ↦ K s ^ q) volume u v)
    (hρ_nn : ∀ s ∈ Icc a b, 0 ≤ ρ s) (hρ_int : IntegrableOn (fun s ↦ ρ s ^ p) (Ioc a b)) :
    (∫ s in u..v, K s * ρ s) ≤
      (∫ s in u..v, K s ^ q) ^ (1 / q) * (∫ s in a..b, ρ s ^ p) ^ (1 / p) := by
  have hconj := Real.holderConjugate_iff.mpr ⟨hp, by simpa only [one_div] using hpq⟩
  have hsub := Ioc_subset_Ioc hau hvb
  have hK_ae : ∀ᵐ s ∂volume.restrict (Ioc u v), 0 ≤ K s := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [Ioo_ae_eq_Ioc] with s hs hm using hK_nn s (hs.mpr hm)
  have hρ_ae : ∀ᵐ s ∂volume.restrict (Ioc u v), 0 ≤ ρ s :=
    (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ hρ_nn s (Ioc_subset_Icc_self (hsub hs))
  have hhold := integral_mul_le_Lp_mul_Lq_of_nonneg hconj.symm hK_ae hρ_ae
    (memLp_of_nonneg_of_integrableOn_rpow (zero_lt_one.trans hq) hK_ae
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le huv).mp hK_int))
    (memLp_rho_Ioc hau hvb (zero_lt_one.trans hp) hρ_nn hρ_int)
  rw [intervalIntegral.integral_of_le huv, intervalIntegral.integral_of_le huv,
    intervalIntegral.integral_of_le (hau.trans (huv.trans hvb))]
  exact hhold.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
    (setIntegral_nonneg measurableSet_Ioc fun s hs ↦
      Real.rpow_nonneg (hρ_nn s (Ioc_subset_Icc_self (hsub hs))) p)
    (setIntegral_mono_set hρ_int ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦
      Real.rpow_nonneg (hρ_nn s (Ioc_subset_Icc_self hs)) p) (Eventually.of_forall hsub))
    (by positivity))
    (Real.rpow_nonneg (integral_nonneg_of_ae (hK_ae.mono fun _ hs ↦ Real.rpow_nonneg hs q)) _))

/-- Hölder inequality for two-endpoint Beta kernels $(v - s)^\alpha (s - u)^\beta \rho(s)$. -/
lemma holder_rpow_mul_rpow_rho_le_Ioc {α β p q a u v b : ℝ} {ρ : ℝ → ℝ}
    (hau : a ≤ u) (huv : u ≤ v) (hvb : v ≤ b) (hp : 1 < p) (hq : 1 < q)
    (hpq : 1 / p + 1 / q = 1) (hαq : 0 < α * q + 1) (hβq : 0 < β * q + 1)
    (hρ_nn : ∀ s ∈ Icc a b, 0 ≤ ρ s) (hρ_int : IntegrableOn (fun s ↦ ρ s ^ p) (Ioc a b)) :
    (∫ s in u..v, (v - s) ^ α * (s - u) ^ β * ρ s) ≤
      ((∫ s in u..v, (v - s) ^ (α * q) * (s - u) ^ (β * q)) ^ (1 / q)) *
        (∫ s in a..b, ρ s ^ p) ^ (1 / p) := by
  have hq_pos : 0 < q := zero_lt_one.trans hq
  have hnorm := (memLp_sub_rpow_mul_sub_rpow le_rfl huv le_rfl hq_pos hαq hβq).integrable_norm_rpow
    (ENNReal.ofReal_pos.mpr hq_pos).ne' ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hq_pos.le] at hnorm
  have hKq_ii : IntervalIntegrable (fun s ↦ ((v - s) ^ α * (s - u) ^ β) ^ q) volume u v := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le huv]
    refine hnorm.congr ?_; change ∀ᵐ s ∂volume.restrict (Ioc u v), _
    rw [ae_restrict_iff' measurableSet_Ioc]; filter_upwards [Ioo_ae_eq_Ioc] with s hs hm
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (sub_pos.mpr (hs.mpr hm).2).le _)
      (Real.rpow_nonneg (sub_pos.mpr (hs.mpr hm).1).le _))]
  have hhold := holder_subinterval_nonneg hau huv hvb hp hq hpq
    (fun s hs ↦ mul_nonneg (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)
      (Real.rpow_nonneg (sub_pos.mpr hs.1).le _)) hKq_ii hρ_nn hρ_int
  have hcongr : (∫ s in u..v, ((v - s) ^ α * (s - u) ^ β) ^ q) =
      ∫ s in u..v, (v - s) ^ (α * q) * (s - u) ^ (β * q) := by
    rw [intervalIntegral.integral_of_le huv, intervalIntegral.integral_of_le huv,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
      rw [Real.mul_rpow (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)
        (Real.rpow_nonneg (sub_pos.mpr hs.1).le _),
        ← Real.rpow_mul (sub_pos.mpr hs.2).le, ← Real.rpow_mul (sub_pos.mpr hs.1).le]
  rwa [hcongr] at hhold

/-- Single-endpoint Hölder bounds for $(v - s)^{\alpha - 1} \rho(s)$ and
$(s - a)^{\alpha - 1} \rho(s)$. -/
lemma holder_rpow_single_le {a u v b α p q : ℝ} {ρ : ℝ → ℝ}
    (hau : a ≤ u) (huv : u ≤ v) (hvb : v ≤ b) (hp : 1 < p) (hq : 1 < q)
    (hpq : 1 / p + 1 / q = 1) (hαq : 0 < (α - 1) * q + 1)
    (hρ_nn : ∀ s ∈ Icc a b, 0 ≤ ρ s) (hρ_int : IntegrableOn (fun s ↦ ρ s ^ p) (Ioc a b)) :
    (∫ s in u..v, (v - s) ^ (α - 1) * ρ s) ≤
      ((α - 1) * q + 1)⁻¹ ^ (1 / q) * (v - u) ^ (((α - 1) * q + 1) * (1 / q)) *
        (∫ s in a..b, ρ s ^ p) ^ (1 / p) ∧
    (∫ s in a..v, (s - a) ^ (α - 1) * ρ s) ≤
      ((α - 1) * q + 1)⁻¹ ^ (1 / q) * (v - a) ^ (((α - 1) * q + 1) * (1 / q)) *
        (∫ s in a..b, ρ s ^ p) ^ (1 / p) := by
  have hav := hau.trans huv
  refine ⟨?_, ?_⟩
  · simpa [Real.rpow_zero, mul_one,
      intervalIntegral.integral_comp_sub_left (fun s ↦ s ^ ((α - 1) * q)) v,
      integral_rpow (r := (α - 1) * q) (Or.inl (by linarith)), Real.zero_rpow hαq.ne',
      div_eq_inv_mul,
      Real.mul_rpow (inv_nonneg.mpr hαq.le) (Real.rpow_nonneg (sub_nonneg.mpr huv) _),
      ← Real.rpow_mul (sub_nonneg.mpr huv)] using holder_rpow_mul_rpow_rho_le_Ioc
        (α := α - 1) (β := 0) hau huv hvb hp hq hpq hαq (by norm_num) hρ_nn hρ_int
  · simpa [Real.rpow_zero, one_mul,
      intervalIntegral.integral_comp_sub_right (fun s ↦ s ^ ((α - 1) * q)) a,
      integral_rpow (r := (α - 1) * q) (Or.inl (by linarith)), Real.zero_rpow hαq.ne',
      div_eq_inv_mul,
      Real.mul_rpow (inv_nonneg.mpr hαq.le) (Real.rpow_nonneg (sub_nonneg.mpr hav) _),
      ← Real.rpow_mul (sub_nonneg.mpr hav)] using holder_rpow_mul_rpow_rho_le_Ioc
        (α := 0) (β := α - 1) le_rfl hav hvb hp hq hpq (by norm_num) hαq hρ_nn hρ_int

/-- Hölder weighted integral bound on $(a, x]$ with constant $\Lambda_{q, \mu, \gamma}^{1 / q}$
(eq. (3.13)): for $x \in (a, b]$,
$\int_a^x (x - s)^{\mu - 1} (s - a)^{\gamma - 1} \rho(s)\,\mathrm{d}s \le
\Lambda_{q, \mu, \gamma}^{1 / q} (x - a)^{\gamma + \mu - 1 - 1 / p} \|\rho\|_{L^p(a, b)}$. -/
theorem holder_rpow_rho_le_betaLambda {μ γ p q a b x : ℝ} {ρ : ℝ → ℝ}
    (hμ₀ : 0 < μ) (hμγ : μ ≤ γ) (hp : 1 / μ < p) (hq : 1 < q) (hpq : 1 / p + 1 / q = 1)
    (hx : x ∈ Ioc a b) (hρ_nonneg : ∀ s ∈ Icc a b, 0 ≤ ρ s)
    (hρ_int : IntegrableOn (fun s ↦ ρ s ^ p) (Ioc a b)) :
    (∫ s in a..x, (x - s) ^ (μ - 1) * (s - a) ^ (γ - 1) * ρ s) ≤
      betaLambda q μ γ ^ (1 / q) * (x - a) ^ (γ + μ - 1 - 1 / p) *
        (∫ s in a..b, ρ s ^ p) ^ (1 / p) := by
  obtain ⟨_, hq_pos, hconj, _, h1', _⟩ := holder_exponent_props hμ₀ hp hq hpq
  have hexp : (q * (μ + γ - 2) + 1) * (1 / q) = γ + μ - 1 - 1 / p := by
    have hm := congrArg (q * ·) hpq; rw [mul_add, mul_one_div_cancel hq_pos.ne', mul_one] at hm
    rw [mul_one_div, div_eq_iff hq_pos.ne']; linarith
  refine (holder_rpow_mul_rpow_rho_le_Ioc le_rfl hx.1.le hx.2 hconj.lt hq hpq h1' (by nlinarith)
    hρ_nonneg hρ_int).trans_eq ?_
  rw [intervalIntegral_rpow_mul_rpow_eq_betaLambda hμ₀ hμγ hp hq hpq hx.1,
    Real.mul_rpow (betaLambda_pos hμ₀ hμγ hp hq hpq).le
      (Real.rpow_nonneg (sub_pos.mpr hx.1).le _), ← Real.rpow_mul (sub_pos.mpr hx.1).le, hexp]

/-- Hölder weighted integral bound on $(a, b]$ with constant $\Delta_{q, \mu, \gamma}^{1 / q}$
(eq. (3.12)):
$\int_a^b (b - s)^{\mu - \gamma} (s - a)^{\gamma - 1} \rho(s)\,\mathrm{d}s \le
\Delta_{q, \mu, \gamma}^{1 / q} (b - a)^{\mu - 1 / p} \|\rho\|_{L^p(a, b)}$. -/
theorem holder_rpow_rho_le_betaDelta {μ γ p q a b : ℝ} {ρ : ℝ → ℝ}
    (hμ₀ : 0 < μ) (hμγ : μ ≤ γ) (hγ₁ : γ ≤ 1) (hab : a < b)
    (hp : 1 / μ < p) (hq : 1 < q) (hpq : 1 / p + 1 / q = 1)
    (hρ_nonneg : ∀ s ∈ Icc a b, 0 ≤ ρ s)
    (hρ_int : IntegrableOn (fun s ↦ ρ s ^ p) (Ioc a b)) :
    (∫ s in a..b, (b - s) ^ (μ - γ) * (s - a) ^ (γ - 1) * ρ s) ≤
      betaDelta q μ γ ^ (1 / q) * (b - a) ^ (μ - 1 / p) *
        (∫ s in a..b, ρ s ^ p) ^ (1 / p) := by
  obtain ⟨_, _, hconj, _, _, hdiv⟩ := holder_exponent_props hμ₀ hp hq hpq
  refine (holder_rpow_mul_rpow_rho_le_Ioc le_rfl hab.le le_rfl hconj.lt hq hpq
    (by nlinarith) (by nlinarith) hρ_nonneg hρ_int).trans_eq ?_
  rw [intervalIntegral_rpow_mul_rpow_eq_betaDelta hμ₀ hμγ hγ₁ hp hq hpq hab,
    Real.mul_rpow (betaDelta_pos hμ₀ hμγ hγ₁ hp hq hpq).le
      (Real.rpow_nonneg (sub_pos.mpr hab).le _), ← Real.rpow_mul (sub_pos.mpr hab).le,
    show (q * (μ - 1) + 1) * (1 / q) = ((μ - 1) * q + 1) / q by ring, hdiv]

end BetaAndHolder

/-! ### 2. Repaired Contraction Constant and Hypotheses `(H1)`–`(H3)` -/

section Hypotheses

/-- Repaired contraction constant $\mathcal{G}$ (Hypothesis `(H3)`, eq. (3.14)) with exact Hölder
exponents $\gamma + \mu - 1 - 1 / p$ and $\mu - 1 / p$ and denominator $\Gamma(1 - \gamma + \mu)$.
-/
@[expose] noncomputable def nonlocalContractionBound (μ ν a b c d p q : ℝ) {m : ℕ}
    (τ lam : Fin m → ℝ) (rhoLp : ℝ) : ℝ :=
  let γ := hilferOrderParam μ ν
  let A := nonlocalBoundaryConst μ ν a τ lam
  ((betaLambda q μ γ ^ (1 / q) / (Real.Gamma γ * |c + d - A|)) *
      (∑ k, |lam k| / Real.Gamma μ * (τ k - a) ^ (γ + μ - 1 - 1 / p)) +
    (|d| * betaDelta q μ γ ^ (1 / q) /
      (Real.Gamma γ * |c + d - A| * Real.Gamma (1 - γ + μ))) * (b - a) ^ (μ - 1 / p) +
    (betaLambda q μ γ ^ (1 / q) / Real.Gamma μ) * (b - a) ^ (μ - 1 / p)) * rhoLp

/-- Definitional unfolding of `nonlocalContractionBound`. -/
lemma nonlocalContractionBound_def (μ ν a b c d p q : ℝ) {m : ℕ}
    (τ lam : Fin m → ℝ) (rhoLp : ℝ) :
    nonlocalContractionBound μ ν a b c d p q τ lam rhoLp =
      let γ := hilferOrderParam μ ν
      let A := nonlocalBoundaryConst μ ν a τ lam
      ((betaLambda q μ γ ^ (1 / q) / (Real.Gamma γ * |c + d - A|)) *
          (∑ k, |lam k| / Real.Gamma μ * (τ k - a) ^ (γ + μ - 1 - 1 / p)) +
        (|d| * betaDelta q μ γ ^ (1 / q) /
          (Real.Gamma γ * |c + d - A| * Real.Gamma (1 - γ + μ))) * (b - a) ^ (μ - 1 / p) +
        (betaLambda q μ γ ^ (1 / q) / Real.Gamma μ) * (b - a) ^ (μ - 1 / p)) * rhoLp := rfl

/-- Nonnegativity of `nonlocalContractionBound` for admissible parameters and `rhoLp ≥ 0`. -/
theorem nonlocalContractionBound_nonneg {μ ν a b c d p q : ℝ} {m : ℕ}
    {τ lam : Fin m → ℝ} {rhoLp : ℝ}
    (hμ₀ : 0 < μ) (hμ₁ : μ < 1) (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) (hab : a < b)
    (hτ : ∀ k, τ k ∈ Ioc a b) (hp : 1 / μ < p) (hq : 1 < q) (hpq : 1 / p + 1 / q = 1)
    (hrho : 0 ≤ rhoLp) : 0 ≤ nonlocalContractionBound μ ν a b c d p q τ lam rhoLp := by
  set γ := hilferOrderParam μ ν
  have hγ₀ := hilferOrderParam_pos hμ₀ hμ₁.le hν₀
  have hγ₁ := hilferOrderParam_le_one hμ₁.le hν₁
  have hμγ : μ ≤ γ := by dsimp [γ]; rw [hilferOrderParam_def]; nlinarith
  have := (betaLambda_pos hμ₀ hμγ hp hq hpq).le
  have := (betaDelta_pos hμ₀ hμγ hγ₁ hp hq hpq).le
  have := (Real.Gamma_pos_of_pos hμ₀).le; have := (Real.Gamma_pos_of_pos hγ₀).le
  have := (Real.Gamma_pos_of_pos (by linarith : 0 < 1 - γ + μ)).le
  have := sub_pos.mpr hab
  rw [nonlocalContractionBound_def]; dsimp only
  refine mul_nonneg (add_nonneg (add_nonneg (mul_nonneg (by positivity)
    (Finset.sum_nonneg fun k _ ↦ by have := sub_pos.mpr (hτ k).1; positivity))
    (by positivity)) (by positivity)) hrho

/-- Contraction, Carathéodory, $L^p$ growth, weighted extension, and Szufla Kuratowski MNC
hypotheses for `nonlocalProfileMap` on a real Banach space $E$ (all conditions of `(H1)`–`(H3)`
together with Szufla's local measure-of-noncompactness condition from Lemma 2.14, except the
differentiability assumptions needed only to lift a fixed point to a Hilfer solution). -/
structure HilferNonlocalContractionHypotheses {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (μ ν a b c d p q : ℝ) {m : ℕ} (τ lam : Fin m → ℝ)
    (f : ℝ → E → E) (ρ : ℝ → ℝ) : Prop where
  hμ₀ : 0 < μ
  hμ₁ : μ < 1
  hν₀ : 0 ≤ ν
  hν₁ : ν ≤ 1
  hab : a < b
  hτ : ∀ k, τ k ∈ Ioc a b
  hA : c + d ≠ nonlocalBoundaryConst μ ν a τ lam
  hp : 1 / μ < p
  hq : 1 < q
  hpq : 1 / p + 1 / q = 1
  hf_meas : ∀ x : E, StronglyMeasurable (fun t ↦ f t x)
  hf_cont : ∀ t ∈ Ioc a b, Continuous (fun x ↦ f t x)
  hf_ext : ∀ w : C(Icc a b, E), ∃ b' > b,
    MemWeightedContinuousOn (1 - hilferOrderParam μ ν) a b'
      (fun s ↦ f s (weightedLift (hilferOrderParam μ ν) a b w s))
  hρ_nonneg : ∀ s ∈ Icc a b, 0 ≤ ρ s
  hρ_int : IntegrableOn (fun s ↦ ρ s ^ p) (Ioc a b)
  hf_bound : ∀ t ∈ Ioc a b, ∀ x : E, ‖f t x‖ ≤ ρ t * ‖x‖
  hf_mnc : ∀ (Bstar : Set E), Bornology.IsBounded Bstar →
    ∀ s ∈ Ioc a b, ∀ ε > 0, ∃ r > 0,
      Bornology.IsBounded {f u x | (u ∈ Ioc a b ∩ Metric.closedBall s r) (x ∈ Bstar)} ∧
      kuratowskiMeasure {f u x | (u ∈ Ioc a b ∩ Metric.closedBall s r) (x ∈ Bstar)} ≤
        ρ s * kuratowskiMeasure Bstar + ε
  hG_lt : nonlocalContractionBound μ ν a b c d p q τ lam ((∫ s in a..b, ρ s ^ p) ^ (1 / p)) < 1

/-- Full hypotheses `(H1)`–`(H3)` for Theorem 3.3 on a real Banach space $E$:
`HilferNonlocalContractionHypotheses` together with the Riemann–Liouville differentiability and
weighted continuity conditions on $I_{a^+}^{1 - \nu(1 - \mu)} f(\cdot, z(\cdot))$. -/
structure HilferNonlocalHypotheses {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (μ ν a b c d p q : ℝ) {m : ℕ} (τ lam : Fin m → ℝ)
    (f : ℝ → E → E) (ρ : ℝ → ℝ) : Prop extends
    HilferNonlocalContractionHypotheses μ ν a b c d p q τ lam f ρ where
  hf_diff : ∀ w : C(Icc a b, E), ∀ t ∈ Ioo a b, DifferentiableAt ℝ
    (unitalRiemannLiouvilleIntegral (1 - ν * (1 - μ)) a
      (fun s ↦ f s (weightedLift (hilferOrderParam μ ν) a b w s))) t
  hf_deriv_mem : ∀ w : C(Icc a b, E),
    MemWeightedContinuousOn (1 - hilferOrderParam μ ν) a b
      (riemannLiouvilleDerivGeneral (ν * (1 - μ)) a
        (fun s ↦ f s (weightedLift (hilferOrderParam μ ν) a b w s)))

end Hypotheses

/-! ### 3. Profile Fixed-Point Map and Shared Weighted Lift / Interval Helpers -/

section ProfileAndHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Profile fixed-point map on $C([a, b], E)$ corresponding to $\mathcal{T}$ under the
weighted isometry `weightedProfile` and `weightedLift`. -/
@[expose] noncomputable def nonlocalProfileMap (μ ν a b c d : ℝ) {m : ℕ} (τ lam : Fin m → ℝ)
    (f : ℝ → E → E) (w : C(Icc a b, E)) : C(Icc a b, E) :=
  weightedProfile (hilferOrderParam μ ν) a b
    (hilferNonlocalOperator μ ν a b c d τ lam f (weightedLift (hilferOrderParam μ ν) a b w))

/-- Definitional unfolding of `nonlocalProfileMap`. -/
lemma nonlocalProfileMap_def (μ ν a b c d : ℝ) {m : ℕ} (τ lam : Fin m → ℝ)
    (f : ℝ → E → E) (w : C(Icc a b, E)) :
    nonlocalProfileMap μ ν a b c d τ lam f w =
      weightedProfile (hilferOrderParam μ ν) a b
        (hilferNonlocalOperator μ ν a b c d τ lam f (weightedLift (hilferOrderParam μ ν) a b w)) :=
  rfl

/-- Cancellation identity $(x - a)^{1 - \gamma} (x - a)^{\gamma - 1} = 1$ for $x > a$. -/
lemma rpow_sub_mul_sub_rpow_eq_one {x a γ : ℝ} (hxa : 0 < x - a) :
    (x - a) ^ (1 - γ) * (x - a) ^ (γ - 1) = 1 := by
  rw [← Real.rpow_add hxa, sub_add_sub_cancel, sub_self, Real.rpow_zero]

/-- Pointwise formula for `weightedLift` on $(a, b]$. -/
lemma weightedLift_apply_Ioc {γ a b s : ℝ} (w : C(Icc a b, E)) (hs : s ∈ Ioc a b) :
    weightedLift γ a b w s = (s - a) ^ (γ - 1) • w ⟨s, Ioc_subset_Icc_self hs⟩ := by
  have hwp := weightedProfile_apply_Ioc (memWeightedContinuousOn_weightedLift γ a b w) hs
  rw [weightedProfile_weightedLift (hs.1.trans_le hs.2)] at hwp
  calc weightedLift γ a b w s
      = (s - a) ^ (γ - 1) • ((s - a) ^ (1 - γ) • weightedLift γ a b w s) := by
        rw [smul_smul, mul_comm, rpow_sub_mul_sub_rpow_eq_one (sub_pos.mpr hs.1), one_smul]
    _ = (s - a) ^ (γ - 1) • w ⟨s, Ioc_subset_Icc_self hs⟩ := by rw [← hwp]

/-- Pointwise norm bound on `weightedLift` in terms of `‖w‖`. -/
lemma norm_weightedLift_apply_le {γ a b R s : ℝ} {w : C(Icc a b, E)}
    (hw : ‖w‖ ≤ R) (hs : s ∈ Ioc a b) : ‖weightedLift γ a b w s‖ ≤ (s - a) ^ (γ - 1) * R := by
  rw [weightedLift_apply_Ioc w hs, norm_smul,
    Real.norm_of_nonneg (Real.rpow_nonneg (sub_pos.mpr hs.1).le _)]
  exact mul_le_mul_of_nonneg_left ((w.norm_coe_le_norm _).trans hw)
    (Real.rpow_nonneg (sub_pos.mpr hs.1).le _)

/-- Continuous clamping projection from $\mathbb{R}$ onto $[a, b]$. -/
@[expose] def clampIcc {a b : ℝ} (hab : a ≤ b) (t : ℝ) : Icc a b :=
  ⟨max a (min b t), le_max_left _ _, max_le hab (min_le_left _ _)⟩

/-- Coercion value of `clampIcc`. -/
lemma coe_clampIcc {a b : ℝ} (hab : a ≤ b) (t : ℝ) :
    (clampIcc hab t : ℝ) = max a (min b t) := rfl

/-- `clampIcc` agrees with subtype coercion on $[a, b]$. -/
lemma clampIcc_of_mem_Icc {a b t : ℝ} (hab : a ≤ b) (ht : t ∈ Icc a b) :
    clampIcc hab t = ⟨t, ht⟩ :=
  Subtype.ext (by simp [clampIcc, min_eq_right ht.2, max_eq_right ht.1])

/-- `clampIcc` agrees with subtype inclusion on $(a, b]$. -/
lemma clampIcc_of_mem_Ioc {a b t : ℝ} (hab : a ≤ b) (ht : t ∈ Ioc a b) :
    clampIcc hab t = ⟨t, Ioc_subset_Icc_self ht⟩ :=
  clampIcc_of_mem_Icc hab (Ioc_subset_Icc_self ht)

/-- Right-hand limit of `clampIcc` at $a^+$. -/
lemma tendsto_clampIcc_nhdsGT {a b : ℝ} (hab : a < b) :
    Tendsto (clampIcc hab.le) (𝓝[>] a) (𝓝 ⟨a, le_rfl, hab.le⟩) := by
  rw [tendsto_subtype_rng]
  have h1 : Tendsto (fun t : ℝ ↦ max a (min b t)) (𝓝 a) (𝓝 (max a (min b a))) :=
    (continuous_const.max (continuous_const.min continuous_id)).continuousAt
  rw [min_eq_right hab.le, max_self] at h1; exact h1.mono_left nhdsWithin_le_nhds

omit [NormedSpace ℝ E] in
/-- Supremum norm bound on $C([a, b], E)$ deduced from pointwise bounds on $(a, b]$. -/
lemma continuousMap_norm_le_of_Ioc {a b C : ℝ} (hab : a < b) (hC : 0 ≤ C)
    (u : C(Icc a b, E)) (h : ∀ t (ht : t ∈ Ioc a b), ‖u ⟨t, Ioc_subset_Icc_self ht⟩‖ ≤ C) :
    ‖u‖ ≤ C := by
  rw [ContinuousMap.norm_le _ hC]; intro x
  rcases x.2.1.eq_or_lt with ha | hax
  · have hx : x = ⟨a, le_rfl, hab.le⟩ := Subtype.ext ha.symm; subst hx
    refine le_of_tendsto ((u.continuous.norm.continuousAt.tendsto).comp
      (tendsto_clampIcc_nhdsGT hab)) ?_
    filter_upwards [Ioc_mem_nhdsGT hab] with t ht
    change ‖u (clampIcc hab.le t)‖ ≤ C; rw [clampIcc_of_mem_Ioc hab.le ht]; exact h t ht
  · exact h x.1 ⟨hax, x.2.2⟩

section Complete

variable [CompleteSpace E]

/-- Weighted continuity of $s \mapsto f(s, (\mathcal{L} w)(s))$ on $(a, b]$ under
`HilferNonlocalContractionHypotheses`. -/
lemma memWeightedContinuousOn_f_weightedLift
    {μ ν a b c d p q : ℝ} {m : ℕ} {τ lam : Fin m → ℝ} {f : ℝ → E → E} {ρ : ℝ → ℝ}
    (h : HilferNonlocalContractionHypotheses μ ν a b c d p q τ lam f ρ) (w : C(Icc a b, E)) :
    MemWeightedContinuousOn (1 - hilferOrderParam μ ν) a b
      (fun s ↦ f s (weightedLift (hilferOrderParam μ ν) a b w s)) := by
  obtain ⟨b', hb', hmw⟩ := h.hf_ext w; exact hmw.mono_interval hb'.le

/-- Integrability of $(x - s)^\alpha (s - a)^\beta \rho(s)$ on $(u, v] \subseteq (a, x]$. -/
lemma integrableOn_rpow_mul_rho
    {μ ν a b c d p q u v x α β : ℝ} {m : ℕ} {τ lam : Fin m → ℝ} {f : ℝ → E → E} {ρ : ℝ → ℝ}
    (h : HilferNonlocalContractionHypotheses μ ν a b c d p q τ lam f ρ)
    (hau : a ≤ u) (huv : u ≤ v) (hvx : v ≤ x) (hxb : x ≤ b)
    (hαq : 0 < α * q + 1) (hβq : 0 < β * q + 1) :
    IntegrableOn (fun s ↦ (x - s) ^ α * (s - a) ^ β * ρ s) (Ioc u v) := by
  obtain ⟨hp_pos, hq_pos, hconj, _, _, _⟩ := holder_exponent_props h.hμ₀ h.hp h.hq h.hpq
  have := hconj.ennrealOfReal
  exact ((memLp_rho_Ioc hau (hvx.trans hxb) hp_pos h.hρ_nonneg h.hρ_int).integrable_mul
    (memLp_sub_rpow_mul_sub_rpow hau huv hvx hq_pos hαq hβq)).congr
    (Eventually.of_forall fun _ ↦ mul_comm _ _)

/-- Pointwise growth bound on $f(s, (\mathcal{L} w)(s))$ for `‖w‖ ≤ R`. -/
lemma norm_rpow_smul_f_weightedLift_le
    {μ ν a b c d p q R s : ℝ} {m : ℕ} {τ lam : Fin m → ℝ} {f : ℝ → E → E} {ρ : ℝ → ℝ}
    (h : HilferNonlocalContractionHypotheses μ ν a b c d p q τ lam f ρ) {w : C(Icc a b, E)}
    (hw : ‖w‖ ≤ R) (hs : s ∈ Ioc a b) :
    ‖f s (weightedLift (hilferOrderParam μ ν) a b w s)‖ ≤
      R * ((s - a) ^ (hilferOrderParam μ ν - 1) * ρ s) :=
  ((h.hf_bound s hs _).trans (mul_le_mul_of_nonneg_left
    (norm_weightedLift_apply_le hw hs) (h.hρ_nonneg s (Ioc_subset_Icc_self hs)))).trans_eq (by ring)

/-- Subinterval norm estimate for $\int_u^v (x - s)^\eta f(s, (\mathcal{L} w)(s))\,\mathrm{d}s$.
-/
lemma norm_subinterval_rpow_smul_le
    {μ ν a b c d p q R u v x η : ℝ} {m : ℕ} {τ lam : Fin m → ℝ} {f : ℝ → E → E} {ρ : ℝ → ℝ}
    (h : HilferNonlocalContractionHypotheses μ ν a b c d p q τ lam f ρ) {w : C(Icc a b, E)}
    (hw : ‖w‖ ≤ R) (hau : a ≤ u) (huv : u ≤ v) (hvx : v ≤ x) (hxb : x ≤ b)
    (hηq : 0 < η * q + 1) :
    ‖∫ s in u..v, (x - s) ^ η • f s (weightedLift (hilferOrderParam μ ν) a b w s)‖ ≤
      R * ∫ s in u..v, (x - s) ^ η * (s - a) ^ (hilferOrderParam μ ν - 1) * ρ s := by
  have hμγ : μ ≤ hilferOrderParam μ ν := by rw [hilferOrderParam_def]; nlinarith [h.hμ₁, h.hν₀]
  obtain ⟨_, hq_pos, _, _, hqμ_pos, _⟩ := holder_exponent_props h.hμ₀ h.hp h.hq h.hpq
  rw [intervalIntegral.integral_of_le huv, intervalIntegral.integral_of_le huv,
    ← integral_const_mul]
  refine norm_integral_le_of_norm_le
    ((integrableOn_rpow_mul_rho h hau huv hvx hxb hηq (by nlinarith)).const_mul R) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (sub_nonneg.mpr (hs.2.trans hvx)) _)]
  exact (mul_le_mul_of_nonneg_left
    (norm_rpow_smul_f_weightedLift_le h hw ⟨hau.trans_lt hs.1, (hs.2.trans hvx).trans hxb⟩)
    (Real.rpow_nonneg (sub_nonneg.mpr (hs.2.trans hvx)) _)).trans_eq (by ring)

end Complete

end ProfileAndHelpers

end Papers.arxiv_1909_13679
