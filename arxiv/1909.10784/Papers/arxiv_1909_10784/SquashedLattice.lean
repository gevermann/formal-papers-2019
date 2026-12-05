module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sylvain Ribault, "The non-rational limit of
   D-series minimal models", arXiv:1909.10784 (v4), https://arxiv.org/abs/1909.10784, DOI:
   https://doi.org/10.21468/SciPostPhysCore.3.1.002. Original paper copyright (c) 2019 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_1909_10784.DiophantineTrig
public import Papers.arxiv_1909_10784.Spectrum

import PaperLib.Analysis.Distribution.SchwartzSpace.FourierContourShift
import PaperLib.Analysis.SpecialFunctions.DoubleGamma.Extension
import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic

/-!
# Sums Over Squashed Lattices, Half-Integer Poisson Summation, and Limits

Formalizes Section 3 and the normalized divergence analysis of Section 4.1 (Eq. (4.3)) of
Sylvain Ribault, *"The non-rational limit of D-series minimal models"*
(`arXiv:1909.10784v4`, `SciPost Phys. Core 3, 002 (2020)`).

## Main declarations

* `Papers.arxiv_1909_10784.phiSum`, `phiSum_def`, `phiSum_eq_sum_pow_of_mod_four`:
  the finite squashed-lattice sum $\Phi^\pm_{(r_1,s_1)}[f]$ (Eq. (2.33)) and
  center-shift sign parity for $r_1 \equiv 1 \pmod 4$.
* `sum_centered_eq_tsum_sub_tails`, `phiSum_eq_tsum_sub_tail`: exact finite-to-infinite split
  (Eq. (3.1)) and infinite-tail decomposition (Eq. (3.2)) for $r_1 \in 4\mathbb{N}+1$.
* `norm_integral_mul_exp_le`, `norm_integral_mul_cos_le`, `tsum_halfInt_eq_tsum_fourier`,
  `tsum_halfInt_eq_tsum_fourier_contour`: exponential Fourier strip decay via horizontal contour
  shifting and half-integer Poisson summation (Eq. (3.3)).
* `sum_alt_exp_kacMomentum`, `sum_exp_kacMomentum_zero`, `sum_exp_kacMomentum_ne_zero`,
  `sum_exp_kacMomentum`: exact finite alternating and non-alternating geometric sums at
  $P_{\langle r_1, s_1\rangle}$ (Eqs. (3.4), (3.8), (3.9)).
* `phiMinusLimit`, `summable_phiMinusFourierSeries`, `summable_phiMinusTail`,
  `phiMinus_tendsto`, `exists_kacApproximation_tendsto`: convergence of $\Phi^-_{(r_k, s_k)}[f]$
  to $\Phi^-_{P_1}[f]$ (Eqs. (2.34), (3.5)) for non-Liouville $\beta^2$, and existence of
  approximating sequences for irrational $\beta^2$.
* `phiPlus_div_tendsto`, `phiPlus_norm_tendsto_atTop`: normalized convergence of
  $r_k^{-1} \Phi^+_{(r_k, s_k)}[f]$ to $\beta \int_{\mathbb{R}} f(P + P_2)\, dP$ and divergence
  of $\|\Phi^+_{(r_k, s_k)}[f]\|$ (Eqs. (3.10), (4.3)).

## Source correspondence

* Section 2.3, Eqs. (2.33)–(2.34): finite squashed-lattice sums and fixed-$c$ limits.
* Section 3, Eqs. (3.1)–(3.10): tail split, half-integer Poisson summation, alternating and
  non-alternating geometric sums, Fourier strip decay, and convergence/divergence theorems.
* Section 4.1 ("The limit from minimal models and its divergence"), Eq. (4.3): normalized
  diagonal four-point limit.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1909_10784

open Asymptotics Filter MeasureTheory Set
open scoped FourierTransform Topology

/-! ### 1. Finite squashed-lattice sum `phiSum` and sign parity -/

/-- Finite squashed-lattice sum `Φ^±_{(r₁, s₁)}[f]` (Eq. (2.33)). -/
noncomputable def phiSum (β : ℝ) (P₂ : ℂ) (f : ℂ → ℂ) (ε : ℂ) (r₁ s₁ : ℕ) : ℂ :=
  ∑ j : Fin r₁, ∑ m : Fin s₁,
    ε ^ ((j : ℤ) - ((r₁ : ℤ) - 1) / 2) *
      f (P₂ + (((j : ℂ) - ((r₁ : ℂ) - 1) / 2) * (β : ℂ)) +
        (((m : ℂ) - ((s₁ : ℂ) - 1) / 2) * ((β⁻¹ : ℝ) : ℂ)))

/-- Definitional formula for `phiSum`. -/
theorem phiSum_def (β : ℝ) (P₂ : ℂ) (f : ℂ → ℂ) (ε : ℂ) (r₁ s₁ : ℕ) :
    phiSum β P₂ f ε r₁ s₁ =
      ∑ j : Fin r₁, ∑ m : Fin s₁,
        ε ^ ((j : ℤ) - ((r₁ : ℤ) - 1) / 2) *
          f (P₂ + (((j : ℂ) - ((r₁ : ℂ) - 1) / 2) * (β : ℂ)) +
            (((m : ℂ) - ((s₁ : ℂ) - 1) / 2) * ((β⁻¹ : ℝ) : ℂ))) :=
  rfl

/-- When `r₁ % 4 = 1` and `ε = 1 ∨ ε = -1`, the centered sign exponent `(j : ℤ) - (r₁ - 1) / 2`
simplifies to `ε ^ (j : ℕ)`. -/
theorem sign_zpow_sub_center_of_mod_four {ε : ℂ} (hε : ε = 1 ∨ ε = -1) {r₁ : ℕ}
    (hr : r₁ % 4 = 1) (j : ℕ) :
    ε ^ ((j : ℤ) - ((r₁ : ℤ) - 1) / 2) = ε ^ j := by
  have hsq : ε ^ (2 : ℤ) = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hne : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  have hdiv : ((r₁ : ℤ) - 1) / 2 = 2 * ((r₁ / 4 : ℕ) : ℤ) := by omega
  rw [hdiv, sub_eq_add_neg, zpow_add₀ hne, zpow_neg, zpow_mul, hsq, one_zpow, inv_one, mul_one,
    zpow_natCast]

/-- Simplified `phiSum` expression when `r₁ % 4 = 1` and `ε ∈ {1, -1}`. -/
theorem phiSum_eq_sum_pow_of_mod_four (β : ℝ) (P₂ : ℂ) (f : ℂ → ℂ) {ε : ℂ}
    (hε : ε = 1 ∨ ε = -1) {r₁ : ℕ} (hr : r₁ % 4 = 1) (s₁ : ℕ) :
    phiSum β P₂ f ε r₁ s₁ =
      ∑ j : Fin r₁, ε ^ (j : ℕ) * ∑ m : Fin s₁,
        f (P₂ + (((j : ℂ) - ((r₁ : ℂ) - 1) / 2) * (β : ℂ)) +
          (((m : ℂ) - ((s₁ : ℂ) - 1) / 2) * ((β⁻¹ : ℝ) : ℂ))) := by
  rw [phiSum_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [sign_zpow_sub_center_of_mod_four hε hr j]

/-! ### 2. Finite-to-infinite split and tail decomposition (Eqs. (3.1)–(3.2)) -/

private def intNatEquiv : ℕ ⊕ ℕ ≃ ℤ where
  toFun | .inl k => (k : ℤ) | .inr k => Int.negSucc k
  invFun | .ofNat k => .inl k | .negSucc k => .inr k
  left_inv x := by rcases x with _ | _ <;> rfl
  right_inv z := by cases z <;> rfl

private lemma tsum_int_split (s₁ : ℕ) {ψ : ℤ → ℂ} (hψ : Summable ψ) :
    ∑' k : ℤ, ψ k = (∑ m ∈ Finset.range s₁, ψ ((m : ℤ) - s₁)) +
      (∑' k : ℕ, ψ k) + ∑' k : ℕ, ψ (Int.negSucc k - s₁) := by
  have h1 : Summable fun x : ℕ ⊕ ℕ ↦ ψ (intNatEquiv x - s₁) :=
    intNatEquiv.summable_iff.mpr ((Equiv.subRight (s₁ : ℤ)).summable_iff.mpr hψ)
  have hpos : Summable fun k : ℕ ↦ ψ (intNatEquiv (.inl k) - s₁) :=
    h1.comp_injective Sum.inl_injective
  have hneg : Summable fun k : ℕ ↦ ψ (intNatEquiv (.inr k) - s₁) :=
    h1.comp_injective Sum.inr_injective
  rw [← (Equiv.subRight (s₁ : ℤ)).tsum_eq ψ]
  simp only [Equiv.subRight_apply]
  rw [← intNatEquiv.tsum_eq (fun z ↦ ψ (z - s₁)), Summable.tsum_sum hpos hneg,
    ← hpos.sum_add_tsum_nat_add s₁]
  have htp : (∑' k : ℕ, ψ (intNatEquiv (.inl (k + s₁)) - s₁)) = ∑' k : ℕ, ψ k :=
    tsum_congr fun k ↦ by change ψ (((k + s₁ : ℕ) : ℤ) - s₁) = _; congr 1; omega
  rw [htp]; rfl

/-- Exact finite-to-infinite split (Eq. (3.1)) for any `s₁ : ℕ` (in particular
`0 < s₁`), splitting `∑ m : Fin s₁, φ (m - (s₁ - 1) / 2)` as a full `ℤ`-sum minus the two `ℕ`
tails. -/
theorem sum_centered_eq_tsum_sub_tails {φ : ℝ → ℂ} {s₁ : ℕ}
    (hsum : Summable fun k : ℤ ↦ φ ((k : ℝ) + 1 / 2 + (s₁ : ℝ) / 2)) :
    ∑ m : Fin s₁, φ ((m : ℝ) - ((s₁ : ℝ) - 1) / 2) =
      (∑' k : ℤ, φ ((k : ℝ) + 1 / 2 + (s₁ : ℝ) / 2)) -
        (∑' k : ℕ, φ ((k : ℝ) + 1 / 2 + (s₁ : ℝ) / 2)) -
        (∑' k : ℕ, φ (-((k : ℝ) + 1 / 2 + (s₁ : ℝ) / 2))) := by
  let ψ : ℤ → ℂ := fun k ↦ φ ((k : ℝ) + 1 / 2 + (s₁ : ℝ) / 2)
  have hfin : ∑ m ∈ Finset.range s₁, ψ ((m : ℤ) - s₁) =
      ∑ m : Fin s₁, φ ((m : ℝ) - ((s₁ : ℝ) - 1) / 2) := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun m _ ↦ by dsimp only [ψ]; congr 1; push_cast; ring
  have htm : ∑' k : ℕ, ψ (Int.negSucc k - s₁) =
      ∑' k : ℕ, φ (-((k : ℝ) + 1 / 2 + (s₁ : ℝ) / 2)) :=
    tsum_congr fun k ↦ by
      dsimp only [ψ]; rw [Int.cast_sub, Int.cast_negSucc]; congr 1; push_cast; ring
  change ∑ m : Fin s₁, φ _ = (∑' k : ℤ, ψ k) - (∑' k : ℕ, ψ k) - _
  rw [tsum_int_split s₁ hsum, hfin, htm]; ring

private lemma summable_quartic_shift {β : ℝ} (hβ : 0 < β) (C a : ℝ) :
    Summable fun k : ℤ ↦ max C 0 / (1 + (a + ((k : ℝ) + 1 / 2) * β⁻¹) ^ 2) ^ 2 := by
  have hinv : 0 < β⁻¹ := inv_pos.mpr hβ
  let b : ℝ := a + β⁻¹ / 2
  let M : ℤ := ⌈2 * |b| * β⌉ + 1
  refine summable_of_isBigO (Real.summable_abs_int_rpow (by norm_num : (1 : ℝ) < 2)) ?_
  refine isBigO_iff.mpr ⟨max C 0 * (2 * β) ^ 2, ?_⟩
  filter_upwards [(Finset.finite_toSet (Finset.Icc (-M) M)).compl_mem_cofinite] with k hk
  have hk_not : ¬ (-M ≤ k ∧ k ≤ M) := by simpa [Finset.mem_Icc] using hk
  have hk_gt : (M : ℝ) < |(k : ℝ)| :=
    mod_cast lt_of_not_ge (fun hle ↦ hk_not (abs_le.mp hle))
  have hM_pos : (1 : ℝ) ≤ (M : ℝ) := by
    have : (0 : ℤ) ≤ ⌈2 * |b| * β⌉ := Int.ceil_nonneg (by positivity)
    exact_mod_cast (by omega : (1 : ℤ) ≤ M)
  have hpos_k : 0 < |(k : ℝ)| := by linarith
  have hb_le : |b| ≤ |(k : ℝ)| * β⁻¹ / 2 := by
    have h1 : 2 * |b| * β ≤ |(k : ℝ)| := by
      have : 2 * |b| * β ≤ (⌈2 * |b| * β⌉ : ℝ) := Int.le_ceil _
      have : (M : ℝ) = (⌈2 * |b| * β⌉ : ℝ) + 1 := by simp [M]
      linarith
    calc |b| = (2 * |b| * β) * β⁻¹ / 2 := by field_simp [hβ.ne']
      _ ≤ |(k : ℝ)| * β⁻¹ / 2 := by gcongr
  have hshift : |(k : ℝ)| * β⁻¹ / 2 ≤ |a + ((k : ℝ) + 1 / 2) * β⁻¹| := by
    rw [show a + ((k : ℝ) + 1 / 2) * β⁻¹ = (k : ℝ) * β⁻¹ + b by dsimp only [b]; ring]
    calc |(k : ℝ)| * β⁻¹ / 2 = |(k : ℝ)| * β⁻¹ - |(k : ℝ)| * β⁻¹ / 2 := by ring
      _ ≤ |(k : ℝ) * β⁻¹| - |b| := by rw [abs_mul, abs_of_pos hinv]; linarith
      _ ≤ |(k : ℝ) * β⁻¹ + b| := abs_sub_abs_le_abs_add _ _
  have hden : (|(k : ℝ)| * β⁻¹ / 2) ^ 2 ≤ (1 + (a + ((k : ℝ) + 1 / 2) * β⁻¹) ^ 2) ^ 2 := by
    have hsq1 : (|(k : ℝ)| * β⁻¹ / 2) ^ 2 ≤ (a + ((k : ℝ) + 1 / 2) * β⁻¹) ^ 2 := by
      rw [← sq_abs (a + ((k : ℝ) + 1 / 2) * β⁻¹)]; exact pow_le_pow_left₀ (by positivity) hshift 2
    nlinarith [sq_nonneg (a + ((k : ℝ) + 1 / 2) * β⁻¹)]
  have hC0 : 0 ≤ max C 0 := le_max_right C 0
  rw [Real.norm_of_nonneg (div_nonneg hC0 (sq_nonneg _)),
    Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  calc max C 0 / (1 + (a + ((k : ℝ) + 1 / 2) * β⁻¹) ^ 2) ^ 2
      ≤ max C 0 / (|(k : ℝ)| * β⁻¹ / 2) ^ 2 := div_le_div_of_nonneg_left hC0 (by positivity) hden
    _ = max C 0 * (2 * β) ^ 2 * (|(k : ℝ)| ^ 2)⁻¹ := by field_simp [hβ.ne', hpos_k.ne']
    _ = max C 0 * (2 * β) ^ 2 * |(k : ℝ)| ^ (-2 : ℝ) := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hpos_k.le, Real.rpow_natCast]

private lemma summable_strip_shift {β : ℝ} (hβ : 0 < β) (P₂ : ℂ) (f : ℂ → ℂ) {δ C : ℝ}
    (hδ : 0 < δ) (hbound : ∀ t : ℝ, ∀ y ∈ Set.Icc (-δ) δ,
      ‖f (P₂ + (t : ℂ) + (y : ℂ) * Complex.I)‖ ≤ C / (1 + t ^ 2) ^ 2) (a : ℝ) :
    Summable fun k : ℤ ↦ f (P₂ + (a : ℂ) + ((k : ℂ) + 1 / 2) * ((β⁻¹ : ℝ) : ℂ)) := by
  refine (summable_quartic_shift hβ C a).of_norm_bounded fun k ↦ ?_
  have hb := hbound (a + ((k : ℝ) + 1 / 2) * β⁻¹) 0 ⟨by linarith, by linarith⟩
  rw [show P₂ + (a : ℂ) + ((k : ℂ) + 1 / 2) * ((β⁻¹ : ℝ) : ℂ) =
      P₂ + ((a + ((k : ℝ) + 1 / 2) * β⁻¹ : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact hb.trans (div_le_div_of_nonneg_right (le_max_left C 0) (sq_nonneg _))

private lemma pow_rev_eq_of_mod_four {ε : ℂ} (hε : ε = 1 ∨ ε = -1) {r₁ : ℕ}
    (hr : r₁ % 4 = 1) (j : Fin r₁) : ε ^ (Fin.rev j : ℕ) = ε ^ (j : ℕ) := by
  have hsq : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hmul : ∀ m : ℕ, ε ^ (2 * m) = 1 := fun m ↦ by rw [pow_mul, hsq, one_pow]
  have hj : (Fin.rev j : ℕ) + (j : ℕ) = r₁ - 1 := by rw [Fin.val_rev]; omega
  calc ε ^ (Fin.rev j : ℕ)
      = ε ^ (Fin.rev j : ℕ) * ε ^ (2 * ((j : ℕ) + 2 * (r₁ / 4))) := by rw [hmul, mul_one]
    _ = ε ^ (2 * (4 * (r₁ / 4)) + (j : ℕ)) := by rw [← pow_add]; congr 1; omega
    _ = ε ^ (j : ℕ) := by rw [pow_add, hmul, one_mul]

/-- Infinite-tail decomposition (Eq. (3.2)) for any `r₁ % 4 = 1`,
`s₁ : ℕ` (in particular `0 < s₁`), `0 < β`, and `ε = 1 ∨ ε = -1`, expressed cleanly in terms of
`kacMomentumReal β r₁ s₁`. -/
theorem phiSum_eq_tsum_sub_tail {β : ℝ} (hβ : 0 < β) (P₂ : ℂ) (f : ℂ → ℂ)
    {ε : ℂ} (hε : ε = 1 ∨ ε = -1) {r₁ : ℕ} (hr : r₁ % 4 = 1) (s₁ : ℕ)
    {δ C : ℝ} (hδ : 0 < δ)
    (hbound : ∀ t : ℝ, ∀ y ∈ Set.Icc (-δ) δ,
      ‖f (P₂ + (t : ℂ) + (y : ℂ) * Complex.I)‖ ≤ C / (1 + t ^ 2) ^ 2) :
    phiSum β P₂ f ε r₁ s₁ =
      (∑ j : Fin r₁, ε ^ (j : ℕ) *
        ∑' k : ℤ, f (P₂ - (kacMomentumReal β r₁ s₁ : ℂ) + ((j : ℂ) + 1 / 2) * (β : ℂ) +
          ((k : ℂ) + 1 / 2) * ((β⁻¹ : ℝ) : ℂ))) -
      ∑ j : Fin r₁, ε ^ (j : ℕ) *
        ∑' k : ℕ,
          (f (P₂ + (((j : ℂ) + 1 / 2) * (β : ℂ) +
              ((k : ℂ) + 1 / 2) * ((β⁻¹ : ℝ) : ℂ) - (kacMomentumReal β r₁ s₁ : ℂ))) +
           f (P₂ - (((j : ℂ) + 1 / 2) * (β : ℂ) +
              ((k : ℂ) + 1 / 2) * ((β⁻¹ : ℝ) : ℂ) - (kacMomentumReal β r₁ s₁ : ℂ)))) := by
  have hP_idC : ((s₁ : ℂ) / 2) * (β : ℂ)⁻¹ =
      ((r₁ : ℂ) / 2) * (β : ℂ) - (kacMomentumReal β r₁ s₁ : ℂ) := by
    rw [kacMomentumReal_def]; push_cast; field_simp [hβ.ne']; ring
  rw [phiSum_eq_sum_pow_of_mod_four β P₂ f hε hr s₁]
  let Tp (j : Fin r₁) (k : ℕ) : ℂ := f (P₂ + (((j : ℂ) + 1 / 2) * (β : ℂ) +
    ((k : ℂ) + 1 / 2) * ((β⁻¹ : ℝ) : ℂ) - (kacMomentumReal β r₁ s₁ : ℂ)))
  let Tm (j : Fin r₁) (k : ℕ) : ℂ := f (P₂ - (((j : ℂ) + 1 / 2) * (β : ℂ) +
    ((k : ℂ) + 1 / 2) * ((β⁻¹ : ℝ) : ℂ) - (kacMomentumReal β r₁ s₁ : ℂ)))
  have hsum_tp : ∀ j : Fin r₁, Summable (Tp j) := fun j ↦
    ((summable_strip_shift hβ P₂ f hδ hbound
      (-kacMomentumReal β r₁ s₁ + ((j : ℝ) + 1 / 2) * β)).comp_injective
      (Nat.cast_injective (R := ℤ))).congr fun k ↦ by
      dsimp only [Function.comp_apply, Tp]; congr 1; push_cast; ring
  have hsum_tm : ∀ j : Fin r₁, Summable (Tm j) := fun j ↦
    ((summable_strip_shift hβ P₂ f hδ hbound
      (kacMomentumReal β r₁ s₁ - ((j : ℝ) + 1 / 2) * β)).comp_injective
      (show Function.Injective (fun k : ℕ ↦ (-1 : ℤ) - k) from
        fun a b h ↦ Nat.cast_injective (R := ℤ) (by dsimp only at h; linarith))).congr
      fun k ↦ by dsimp only [Function.comp_apply, Tm]; congr 1; push_cast; ring
  have hsplit_j : ∀ j : Fin r₁,
      (∑ m : Fin s₁, f (P₂ + (((j : ℂ) - ((r₁ : ℂ) - 1) / 2) * (β : ℂ)) +
          (((m : ℂ) - ((s₁ : ℂ) - 1) / 2) * ((β⁻¹ : ℝ) : ℂ)))) =
        (∑' k : ℤ, f (P₂ - (kacMomentumReal β r₁ s₁ : ℂ) + ((j : ℂ) + 1 / 2) * (β : ℂ) +
            ((k : ℂ) + 1 / 2) * ((β⁻¹ : ℝ) : ℂ))) -
          (∑' k : ℕ, Tp j k) - (∑' k : ℕ, Tm (Fin.rev j) k) := fun j ↦ by
    let φ : ℝ → ℂ := fun u ↦
      f (P₂ + (((j : ℂ) - ((r₁ : ℂ) - 1) / 2) * (β : ℂ)) + (u : ℂ) * ((β⁻¹ : ℝ) : ℂ))
    have hfin : (∑ m : Fin s₁, f (P₂ + (((j : ℂ) - ((r₁ : ℂ) - 1) / 2) * (β : ℂ)) +
          (((m : ℂ) - ((s₁ : ℂ) - 1) / 2) * ((β⁻¹ : ℝ) : ℂ)))) =
        ∑ m : Fin s₁, φ ((m : ℝ) - ((s₁ : ℝ) - 1) / 2) :=
      Finset.sum_congr rfl fun m _ ↦ by dsimp only [φ]; congr 1; push_cast; ring
    have heq_z : (fun k : ℤ ↦ φ ((k : ℝ) + 1 / 2 + (s₁ : ℝ) / 2)) =
        fun k : ℤ ↦ f (P₂ + ((-kacMomentumReal β r₁ s₁ + ((j : ℝ) + 1 / 2) * β : ℝ) : ℂ) +
          ((k : ℂ) + 1 / 2) * ((β⁻¹ : ℝ) : ℂ)) := funext fun k ↦ by
      dsimp only [φ]; congr 1; push_cast; rw [add_mul, add_mul, hP_idC]; ring
    have hsumφ : Summable fun k : ℤ ↦ φ ((k : ℝ) + 1 / 2 + (s₁ : ℝ) / 2) := by
      rw [heq_z]; exact summable_strip_shift hβ P₂ f hδ hbound _
    have htp : (∑' k : ℕ, φ ((k : ℝ) + 1 / 2 + (s₁ : ℝ) / 2)) = ∑' k : ℕ, Tp j k :=
      tsum_congr fun k ↦ by
        dsimp only [φ, Tp]; congr 1; push_cast; rw [add_mul, add_mul, hP_idC]; ring
    have htm : (∑' k : ℕ, φ (-((k : ℝ) + 1 / 2 + (s₁ : ℝ) / 2))) =
        ∑' k : ℕ, Tm (Fin.rev j) k := tsum_congr fun k ↦ by
      dsimp only [φ, Tm]; congr 1
      have hrc : ((Fin.rev j : ℕ) : ℂ) = (r₁ : ℂ) - 1 - (j : ℂ) := by
        rw [Fin.val_rev, Nat.cast_sub (Nat.succ_le_of_lt j.isLt)]; push_cast; ring
      rw [hrc]; push_cast; rw [neg_mul, add_mul, add_mul, neg_add, neg_add, hP_idC]; ring
    rw [hfin, sum_centered_eq_tsum_sub_tails hsumφ, heq_z, htp, htm]
    congr 2; refine tsum_congr fun k ↦ ?_; congr 1; push_cast; ring
  simp_rw [hsplit_j, mul_sub, Finset.sum_sub_distrib]
  have hrev : (∑ j : Fin r₁, ε ^ (j : ℕ) * ∑' k : ℕ, Tm (Fin.rev j) k) =
      ∑ j : Fin r₁, ε ^ (j : ℕ) * ∑' k : ℕ, Tm j k := by
    rw [← Equiv.sum_comp Fin.revPerm (fun j : Fin r₁ ↦ ε ^ (j : ℕ) * ∑' k : ℕ, Tm j k)]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Fin.revPerm_apply, pow_rev_eq_of_mod_four hε hr j]
  rw [sub_sub, hrev, ← Finset.sum_add_distrib]
  congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [← mul_add, (hsum_tp j).tsum_add (hsum_tm j)]

/-! ### 3. Exponential Fourier strip decay and half-integer Poisson summation -/

private lemma summable_exp_neg_abs {α : ℝ} (hα : 0 < α) :
    Summable fun n : ℤ ↦ Real.exp (-α * |(n : ℝ)|) := by
  have hnat : Summable fun k : ℕ ↦ (Real.exp (-α)) ^ k :=
    summable_geometric_of_lt_one (Real.exp_nonneg _) (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hα))
  rw [summable_int_iff_summable_nat_and_neg]
  exact ⟨hnat.congr fun k ↦ by
      rw [← Real.exp_nat_mul, Int.cast_natCast, Nat.abs_cast]; congr 1; ring,
    hnat.congr fun k ↦ by
      rw [← Real.exp_nat_mul, Int.cast_neg, Int.cast_natCast, abs_neg, Nat.abs_cast]; congr 1; ring⟩

private lemma norm_exp_two_pi_I_ofReal (x : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (x : ℂ))‖ = 1 := by
  rw [Complex.norm_exp, show (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)).re = 0 by
    simp [mul_assoc], Real.exp_zero]

private lemma integral_ofReal_add_decay_integrable (P₂ : ℂ) (f : ℂ → ℂ) {δ C : ℝ} (hδ : 0 < δ)
    (hg : DifferentiableOn ℂ (fun z ↦ f (P₂ + z)) (Set.univ ×ℂ Set.Icc (-δ) δ))
    (hbound : ∀ t : ℝ, ∀ y ∈ Set.Icc (-δ) δ,
      ‖f (P₂ + (t : ℂ) + (y : ℂ) * Complex.I)‖ ≤ C / (1 + t ^ 2) ^ 2) (ξ : ℝ) :
    Integrable fun P : ℝ ↦
      f ((P : ℂ) + P₂) * Complex.exp (2 * Real.pi * Complex.I * (ξ : ℂ) * (P : ℂ)) := by
  have h0 : (0 : ℝ) ∈ Set.Icc (-δ) δ := ⟨by linarith, by linarith⟩
  have hcont : Continuous fun P : ℝ ↦
      f ((P : ℂ) + P₂) * Complex.exp (2 * Real.pi * Complex.I * (ξ : ℂ) * (P : ℂ)) :=
    ((hg.continuousOn.comp_continuous Complex.continuous_ofReal fun t ↦ by
      simp [Complex.mem_reProdIm, h0]).congr fun P ↦ by
      dsimp only [Function.comp_def]; rw [add_comm]).mul (by fun_prop)
  refine (integrable_inv_one_add_sq.const_mul (max C 0)).mono' hcont.aestronglyMeasurable
    (.of_forall fun P ↦ ?_)
  rw [norm_mul, show 2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ) * (P : ℂ) =
    2 * Real.pi * Complex.I * ((ξ * P : ℝ) : ℂ) by push_cast; ring,
    norm_exp_two_pi_I_ofReal, mul_one, add_comm (P : ℂ) P₂]
  have hb : ‖f (P₂ + (P : ℂ))‖ ≤ C / (1 + P ^ 2) ^ 2 := by simpa using hbound P 0 h0
  have hsq : 1 + P ^ 2 ≤ (1 + P ^ 2) ^ 2 := by nlinarith [sq_nonneg P]
  exact hb.trans ((div_le_div_of_nonneg_right (le_max_left C 0) (sq_nonneg _)).trans
    ((div_le_div_of_nonneg_left (le_max_right C 0) (by positivity) hsq).trans_eq
      (div_eq_mul_inv _ _)))

/-- Exponential strip decay for `∫ P, f(P + P₂) * exp (2πi ξ P)` (Section 3, "Convergence of
alternating sums") via `Complex.integral_mul_exp_shift_im_of_differentiableOn`. -/
theorem norm_integral_mul_exp_ofReal_le (P₂ : ℂ) (f : ℂ → ℂ) {δ C : ℝ} (hδ : 0 < δ)
    (hg : DifferentiableOn ℂ (fun z ↦ f (P₂ + z)) (Set.univ ×ℂ Set.Icc (-δ) δ))
    (hbound : ∀ t : ℝ, ∀ y ∈ Set.Icc (-δ) δ,
      ‖f (P₂ + (t : ℂ) + (y : ℂ) * Complex.I)‖ ≤ C / (1 + t ^ 2) ^ 2) (ξ : ℝ) :
    ‖∫ P : ℝ, f ((P : ℂ) + P₂) * Complex.exp (2 * Real.pi * Complex.I * (ξ : ℂ) * (P : ℂ))‖ ≤
      Real.pi * max C 0 * Real.exp (-2 * Real.pi * δ * |ξ|) := by
  let g : ℂ → ℂ := fun z ↦ f (P₂ + z)
  let η : ℝ := if 0 ≤ ξ then δ else -δ
  have hη_sub : Set.uIcc 0 η ⊆ Set.Icc (-δ) δ := by
    dsimp only [η]; split_ifs
    · rw [Set.uIcc_of_le hδ.le]; exact Set.Icc_subset_Icc (by linarith) le_rfl
    · rw [Set.uIcc_of_ge (by linarith)]; exact Set.Icc_subset_Icc le_rfl hδ.le
  have hgη : DifferentiableOn ℂ g (Set.univ ×ℂ Set.uIcc 0 η) :=
    hg.mono (Complex.reProdIm_subset_iff.mpr (Set.prod_mono Subset.rfl hη_sub))
  have hbdη : ∀ t : ℝ, ∀ y ∈ Set.uIcc 0 η,
      ‖g ((t : ℂ) + (y : ℂ) * Complex.I)‖ ≤ max C 0 / (1 + t ^ 2) := fun t y hy ↦ by
    have hsq : 1 + t ^ 2 ≤ (1 + t ^ 2) ^ 2 := by nlinarith [sq_nonneg t]
    dsimp only [g]; rw [← add_assoc]
    exact (hbound t y (hη_sub hy)).trans ((div_le_div_of_nonneg_right (le_max_left C 0)
      (sq_nonneg _)).trans (div_le_div_of_nonneg_left (le_max_right C 0) (by positivity) hsq))
  have hshift := Complex.integral_mul_exp_shift_im_of_differentiableOn (x := ξ) hgη hbdη
  have heq_lhs : (∫ P : ℝ, f ((P : ℂ) + P₂) *
        Complex.exp (2 * Real.pi * Complex.I * (ξ : ℂ) * (P : ℂ))) =
      ∫ t : ℝ, g (t : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (ξ : ℂ) * (t : ℂ)) :=
    integral_congr_ae (.of_forall fun P ↦ by simp [g, add_comm])
  rw [heq_lhs, hshift]
  have hξ_prod : ξ * η = δ * |ξ| := by
    dsimp only [η]; split_ifs with hξ
    · rw [abs_of_nonneg hξ, mul_comm]
    · push Not at hξ; rw [abs_of_neg hξ]; ring
  have hnorm_pt : ∀ t : ℝ,
      ‖g ((t : ℂ) + (η : ℂ) * Complex.I) *
          Complex.exp (2 * Real.pi * Complex.I * (ξ : ℂ) * ((t : ℂ) + (η : ℂ) * Complex.I))‖ ≤
        (max C 0 * Real.exp (-2 * Real.pi * δ * |ξ|)) * (1 + t ^ 2)⁻¹ := fun t ↦ by
    rw [norm_mul, Complex.norm_exp, show (2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ) *
        ((t : ℂ) + (η : ℂ) * Complex.I)).re = -2 * Real.pi * (ξ * η) by simp [mul_add]; ring,
      hξ_prod]
    have h1 := (hbdη t η Set.right_mem_uIcc).trans_eq (div_eq_mul_inv _ _)
    calc ‖g ((t : ℂ) + (η : ℂ) * Complex.I)‖ * Real.exp (-2 * Real.pi * (δ * |ξ|))
        ≤ (max C 0 * (1 + t ^ 2)⁻¹) * Real.exp (-2 * Real.pi * (δ * |ξ|)) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)
      _ = (max C 0 * Real.exp (-2 * Real.pi * δ * |ξ|)) * (1 + t ^ 2)⁻¹ := by ring_nf
  refine (norm_integral_le_of_norm_le (integrable_inv_one_add_sq.const_mul _)
    (.of_forall hnorm_pt)).trans ?_
  rw [integral_const_mul, integral_univ_inv_one_add_sq]; exact le_of_eq (by ring)

/-- Exponential Fourier strip decay bound (Section 3, "Convergence of alternating sums"):
`‖∫ P : ℝ, f (P + P₂) * exp (-2πi β n P)‖ ≤ π * max C 0 * exp (-2π |β| δ |n|)`. -/
theorem norm_integral_mul_exp_le (β : ℝ) (P₂ : ℂ) (f : ℂ → ℂ) {δ C : ℝ} (hδ : 0 < δ)
    (hg : DifferentiableOn ℂ (fun z ↦ f (P₂ + z)) (Set.univ ×ℂ Set.Icc (-δ) δ))
    (hbound : ∀ t : ℝ, ∀ y ∈ Set.Icc (-δ) δ,
      ‖f (P₂ + (t : ℂ) + (y : ℂ) * Complex.I)‖ ≤ C / (1 + t ^ 2) ^ 2) (n : ℤ) :
    ‖∫ P : ℝ, f ((P : ℂ) + P₂) *
        Complex.exp (-2 * Real.pi * Complex.I * (β : ℂ) * (n : ℂ) * (P : ℂ))‖ ≤
      Real.pi * max C 0 * Real.exp (-2 * Real.pi * |β| * δ * |(n : ℝ)|) := by
  rw [show (fun P : ℝ ↦ f ((P : ℂ) + P₂) *
        Complex.exp (-2 * Real.pi * Complex.I * (β : ℂ) * (n : ℂ) * (P : ℂ))) =
      fun P : ℝ ↦ f ((P : ℂ) + P₂) *
        Complex.exp (2 * Real.pi * Complex.I * ((-(β * (n : ℝ)) : ℝ) : ℂ) * (P : ℂ)) from
    funext fun P ↦ by congr 2; push_cast; ring]
  refine (norm_integral_mul_exp_ofReal_le P₂ f hδ hg hbound (-(β * (n : ℝ)))).trans_eq ?_
  rw [abs_neg, abs_mul]; ring_nf

/-- Exponential cosine-Fourier strip decay bound (Section 3, Eq. (3.5)):
`‖∫ P : ℝ, f (P + P₂) * cos (2π n β P)‖ ≤ π * max C 0 * exp (-2π |β| δ |n|)`. -/
theorem norm_integral_mul_cos_le (β : ℝ) (P₂ : ℂ) (f : ℂ → ℂ) {δ C : ℝ} (hδ : 0 < δ)
    (hg : DifferentiableOn ℂ (fun z ↦ f (P₂ + z)) (Set.univ ×ℂ Set.Icc (-δ) δ))
    (hbound : ∀ t : ℝ, ∀ y ∈ Set.Icc (-δ) δ,
      ‖f (P₂ + (t : ℂ) + (y : ℂ) * Complex.I)‖ ≤ C / (1 + t ^ 2) ^ 2) (n : ℤ) :
    ‖∫ P : ℝ, f ((P : ℂ) + P₂) *
        Complex.cos (2 * Real.pi * (n : ℂ) * (β : ℂ) * (P : ℂ))‖ ≤
      Real.pi * max C 0 * Real.exp (-2 * Real.pi * |β| * δ * |(n : ℝ)|) := by
  let fp : ℝ → ℂ := fun P ↦
    f ((P : ℂ) + P₂) * Complex.exp (2 * Real.pi * Complex.I * ((β * (n : ℝ) : ℝ) : ℂ) * (P : ℂ))
  let fm : ℝ → ℂ := fun P ↦
    f ((P : ℂ) + P₂) * Complex.exp (-2 * Real.pi * Complex.I * (β : ℂ) * (n : ℂ) * (P : ℂ))
  have hfp : Integrable fp := integral_ofReal_add_decay_integrable P₂ f hδ hg hbound (β * (n : ℝ))
  have hfm : Integrable fm :=
    (integral_ofReal_add_decay_integrable P₂ f hδ hg hbound (-(β * (n : ℝ)))).congr
      (.of_forall fun P ↦ by dsimp only [fm]; congr 2; push_cast; ring)
  have hcos : (fun P : ℝ ↦ f ((P : ℂ) + P₂) *
        Complex.cos (2 * Real.pi * (n : ℂ) * (β : ℂ) * (P : ℂ))) =
      fun P : ℝ ↦ ((2 : ℂ)⁻¹) * (fp P + fm P) := funext fun P ↦ by
    rw [Complex.cos]; dsimp only [fp, fm]; push_cast; ring_nf
  rw [hcos, integral_const_mul, integral_add hfp hfm, norm_mul, norm_inv, Complex.norm_ofNat]
  have hbp : ‖∫ P : ℝ, fp P‖ ≤ Real.pi * max C 0 * Real.exp (-2 * Real.pi * |β| * δ * |(n : ℝ)|) :=
    (norm_integral_mul_exp_ofReal_le P₂ f hδ hg hbound (β * (n : ℝ))).trans_eq
      (by rw [abs_mul]; ring_nf)
  have hbm : ‖∫ P : ℝ, fm P‖ ≤ Real.pi * max C 0 * Real.exp (-2 * Real.pi * |β| * δ * |(n : ℝ)|) :=
    norm_integral_mul_exp_le β P₂ f hδ hg hbound n
  have hadd := norm_add_le (∫ P : ℝ, fp P) (∫ P : ℝ, fm P)
  linarith

private lemma fourier_scaled_eq {β : ℝ} (hβ : 0 < β) (P₂ : ℂ) (f : ℂ → ℂ) (n : ℤ) :
    𝓕 (fun u : ℝ ↦ f (P₂ + ((β⁻¹ * u : ℝ) : ℂ))) (n : ℝ) =
      (β : ℂ) * ∫ P : ℝ, f ((P : ℂ) + P₂) *
        Complex.exp (-2 * Real.pi * Complex.I * (β : ℂ) * (n : ℂ) * (P : ℂ)) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  simp_rw [smul_eq_mul, mul_comm (Complex.exp _)]
  have hcomp := Measure.integral_comp_mul_left
    (fun u : ℝ ↦ f (P₂ + ((β⁻¹ * u : ℝ) : ℂ)) *
      Complex.exp (((-2 * Real.pi * u * (n : ℝ) : ℝ) : ℂ) * Complex.I)) β
  rw [abs_of_pos (inv_pos.mpr hβ)] at hcomp
  have hcomp' : (∫ P : ℝ, f ((P : ℂ) + P₂) *
        Complex.exp (-2 * Real.pi * Complex.I * (β : ℂ) * (n : ℂ) * (P : ℂ))) =
      β⁻¹ • ∫ u : ℝ, f (P₂ + ((β⁻¹ * u : ℝ) : ℂ)) *
        Complex.exp (((-2 * Real.pi * u * (n : ℝ) : ℝ) : ℂ) * Complex.I) := by
    rw [← hcomp]; refine integral_congr_ae (.of_forall fun P ↦ ?_); dsimp only
    rw [show β⁻¹ * (β * P) = P by field_simp [hβ.ne'], add_comm P₂ (P : ℂ)]
    congr 2; push_cast; ring
  rw [hcomp', Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hβ.ne',
    Complex.ofReal_one, one_mul]

/-- Half-integer Poisson summation (Eq. (3.3)) for strip-holomorphic decaying
functions, proven via `Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable` and
`norm_integral_mul_exp_le`. -/
theorem tsum_halfInt_eq_tsum_fourier {β : ℝ} (hβ : 0 < β) (P₂ : ℂ) (f : ℂ → ℂ)
    {δ C : ℝ} (hδ : 0 < δ)
    (hg : DifferentiableOn ℂ (fun z ↦ f (P₂ + z)) (Set.univ ×ℂ Set.Icc (-δ) δ))
    (hbound : ∀ t : ℝ, ∀ y ∈ Set.Icc (-δ) δ,
      ‖f (P₂ + (t : ℂ) + (y : ℂ) * Complex.I)‖ ≤ C / (1 + t ^ 2) ^ 2) (a : ℝ) :
    ∑' k : ℤ, f (P₂ + (a : ℂ) + ((k : ℂ) + 1 / 2) * ((β⁻¹ : ℝ) : ℂ)) =
      (β : ℂ) * ∑' n : ℤ, (-1 : ℂ) ^ n *
        Complex.exp (2 * Real.pi * Complex.I * (β : ℂ) * (n : ℂ) * (a : ℂ)) *
        ∫ P : ℝ, f ((P : ℂ) + P₂) *
          Complex.exp (-2 * Real.pi * Complex.I * (β : ℂ) * (n : ℂ) * (P : ℂ)) := by
  let φ₀ : ℝ → ℂ := fun u ↦ f (P₂ + ((β⁻¹ * u : ℝ) : ℂ))
  have h0 : (0 : ℝ) ∈ Set.Icc (-δ) δ := ⟨by linarith, by linarith⟩
  have hcont : Continuous φ₀ := hg.continuousOn.comp_continuous
    (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id))
    fun u ↦ by simp [Complex.mem_reProdIm, h0]
  have hbig : φ₀ =O[cocompact ℝ] fun u : ℝ ↦ |u| ^ (-2 : ℝ) := by
    refine isBigO_iff.mpr ⟨max C 0 * β ^ 2, ?_⟩
    filter_upwards [(isCompact_Icc (a := (-1 : ℝ)) (b := 1)).compl_mem_cocompact] with u hu
    have hu1 : 1 < |u| :=
      lt_of_not_ge fun hle ↦ (by simpa [Set.mem_Icc] using hu : ¬ (-1 ≤ u ∧ u ≤ 1)) (abs_le.mp hle)
    have hu0 : 0 < |u| := zero_lt_one.trans hu1
    have hden : (β⁻¹ * u) ^ 2 ≤ (1 + (β⁻¹ * u) ^ 2) ^ 2 := by nlinarith [sq_nonneg (β⁻¹ * u)]
    have hpos : 0 < (β⁻¹ * u) ^ 2 := by
      rw [← sq_abs, abs_mul]
      exact sq_pos_of_pos (mul_pos (abs_pos.mpr (inv_ne_zero hβ.ne')) hu0)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg u) _)]
    calc ‖φ₀ u‖ ≤ C / (1 + (β⁻¹ * u) ^ 2) ^ 2 := by simpa [φ₀] using hbound (β⁻¹ * u) 0 h0
      _ ≤ max C 0 / (1 + (β⁻¹ * u) ^ 2) ^ 2 :=
        div_le_div_of_nonneg_right (le_max_left C 0) (sq_nonneg _)
      _ ≤ max C 0 / (β⁻¹ * u) ^ 2 := div_le_div_of_nonneg_left (le_max_right C 0) hpos hden
      _ = max C 0 * β ^ 2 * (|u| ^ 2)⁻¹ := by rw [sq_abs]; field_simp [hβ.ne', hu0.ne']
      _ = max C 0 * β ^ 2 * |u| ^ (-2 : ℝ) := by
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hu0.le, Real.rpow_natCast]
  have hsumF : Summable fun n : ℤ ↦ 𝓕 φ₀ (n : ℝ) := by
    refine (((summable_exp_neg_abs (by positivity : 0 < 2 * Real.pi * |β| * δ)).mul_left
      (Real.pi * max C 0)).mul_left β).of_norm_bounded fun n ↦ ?_
    rw [fourier_scaled_eq hβ P₂ f n, norm_mul, Complex.norm_real, Real.norm_of_nonneg hβ.le]
    exact mul_le_mul_of_nonneg_left
      ((norm_integral_mul_exp_le β P₂ f hδ hg hbound n).trans_eq (by ring_nf)) hβ.le
  have hlhs : (∑' k : ℤ, φ₀ (β * a + 1 / 2 + (k : ℝ))) =
      ∑' k : ℤ, f (P₂ + (a : ℂ) + ((k : ℂ) + 1 / 2) * ((β⁻¹ : ℝ) : ℂ)) :=
    tsum_congr fun k ↦ by
      dsimp only [φ₀]; congr 1
      rw [show β⁻¹ * (β * a + 1 / 2 + (k : ℝ)) = a + ((k : ℝ) + 1 / 2) * β⁻¹ by
        field_simp [hβ.ne']; ring]; push_cast; ring
  have hrhs : (∑' n : ℤ, 𝓕 φ₀ (n : ℝ) * fourier n ((β * a + 1 / 2 : ℝ) : UnitAddCircle)) =
      (β : ℂ) * ∑' n : ℤ, (-1 : ℂ) ^ n *
        Complex.exp (2 * Real.pi * Complex.I * (β : ℂ) * (n : ℂ) * (a : ℂ)) *
        ∫ P : ℝ, f ((P : ℂ) + P₂) *
          Complex.exp (-2 * Real.pi * Complex.I * (β : ℂ) * (n : ℂ) * (P : ℂ)) := by
    rw [← tsum_mul_left]; refine tsum_congr fun n ↦ ?_
    rw [fourier_scaled_eq hβ P₂ f n, fourier_coe_apply,
      show 2 * Real.pi * Complex.I * (n : ℂ) * ((β * a + 1 / 2 : ℝ) : ℂ) / ((1 : ℝ) : ℂ) =
        (n : ℂ) * (Real.pi * Complex.I) +
          2 * Real.pi * Complex.I * (β : ℂ) * (n : ℂ) * (a : ℂ) by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul, Complex.exp_pi_mul_I]; ring
  rw [← hlhs, ← hrhs]
  exact Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable hcont one_lt_two hbig hsumF
    (β * a + 1 / 2)

/-- Contour form of half-integer Poisson summation at `P₀ = P₂ + a` (Eq. (3.3)). -/
theorem tsum_halfInt_eq_tsum_fourier_contour {β : ℝ} (hβ : 0 < β) (P₂ : ℂ) (f : ℂ → ℂ)
    {δ C : ℝ} (hδ : 0 < δ)
    (hg : DifferentiableOn ℂ (fun z ↦ f (P₂ + z)) (Set.univ ×ℂ Set.Icc (-δ) δ))
    (hbound : ∀ t : ℝ, ∀ y ∈ Set.Icc (-δ) δ,
      ‖f (P₂ + (t : ℂ) + (y : ℂ) * Complex.I)‖ ≤ C / (1 + t ^ 2) ^ 2) (a : ℝ) :
    ∑' k : ℤ, f (P₂ + (a : ℂ) + ((k : ℂ) + 1 / 2) * ((β⁻¹ : ℝ) : ℂ)) =
      (β : ℂ) * ∑' n : ℤ, (-1 : ℂ) ^ n *
        Complex.exp (2 * Real.pi * Complex.I * (β : ℂ) * (n : ℂ) * (P₂ + (a : ℂ))) *
        ∫ P : ℝ, f ((P : ℂ) + (P₂ + (a : ℂ))) *
          Complex.exp (-2 * Real.pi * Complex.I * (β : ℂ) * (n : ℂ) *
            ((P : ℂ) + (P₂ + (a : ℂ)))) := by
  rw [tsum_halfInt_eq_tsum_fourier hβ P₂ f hδ hg hbound a]
  congr 1; refine tsum_congr fun n ↦ ?_
  have heq1 : (fun P : ℝ ↦ f ((P : ℂ) + (P₂ + (a : ℂ))) *
        Complex.exp (-2 * Real.pi * Complex.I * (β : ℂ) * (n : ℂ) *
          ((P : ℂ) + (P₂ + (a : ℂ))))) =
      fun P : ℝ ↦ Complex.exp (-2 * Real.pi * Complex.I * (β : ℂ) * (n : ℂ) * P₂) *
        (f (((P + a : ℝ) : ℂ) + P₂) *
          Complex.exp (-2 * Real.pi * Complex.I * (β : ℂ) * (n : ℂ) * ((P + a : ℝ) : ℂ))) :=
    funext fun P ↦ by
      rw [mul_left_comm (Complex.exp _), ← mul_assoc, mul_assoc (f _), ← Complex.exp_add]
      congr 2; · push_cast; ring
      · push_cast; ring
  rw [heq1, integral_const_mul,
    integral_add_right_eq_self (fun P : ℝ ↦ f ((P : ℂ) + P₂) *
      Complex.exp (-2 * Real.pi * Complex.I * (β : ℂ) * (n : ℂ) * (P : ℂ))) a,
    ← mul_assoc, mul_assoc _ (Complex.exp _) (Complex.exp _), ← Complex.exp_add]
  congr 2; ring_nf

/-! ### 4. Exact finite geometric sums -/

private lemma exp_two_pi_I_mul_int (m : ℤ) :
    Complex.exp (2 * Real.pi * Complex.I * (m : ℂ)) = 1 := by
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) = (m : ℂ) * (2 * Real.pi * Complex.I) by ring,
    Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]

private lemma exp_kac_boundary {β : ℝ} (hβ : β ≠ 0) (n : ℤ) (r₁ s₁ : ℕ) :
    Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (β : ℂ) *
        (kacMomentumReal β r₁ s₁ : ℂ)) *
      Complex.exp (2 * Complex.I * (r₁ : ℂ) * (Real.pi * (n : ℂ) * (β : ℂ) ^ 2)) =
    Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (β : ℂ) *
      (kacMomentumReal β r₁ s₁ : ℂ)) := by
  have hbr : (β : ℂ) ^ 2 * (r₁ : ℂ) =
      2 * (β : ℂ) * (kacMomentumReal β r₁ s₁ : ℂ) + (s₁ : ℂ) := by
    have : β ^ 2 * (r₁ : ℝ) = 2 * β * kacMomentumReal β r₁ s₁ + (s₁ : ℝ) := by
      rw [kacMomentumReal_def]; field_simp [hβ]; ring
    exact_mod_cast this
  rw [← Complex.exp_add, show -2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (β : ℂ) *
        (kacMomentumReal β r₁ s₁ : ℂ) +
      2 * Complex.I * (r₁ : ℂ) * (Real.pi * (n : ℂ) * (β : ℂ) ^ 2) =
    2 * Real.pi * Complex.I * (n : ℂ) * (β : ℂ) * (kacMomentumReal β r₁ s₁ : ℂ) +
      2 * Real.pi * Complex.I * ((n * (s₁ : ℤ) : ℤ) : ℂ) by
    calc _ = 2 * Real.pi * Complex.I * (n : ℂ) *
          ((β : ℂ) ^ 2 * (r₁ : ℂ) - (β : ℂ) * (kacMomentumReal β r₁ s₁ : ℂ)) := by ring
      _ = _ := by rw [hbr]; push_cast; ring,
    Complex.exp_add, exp_two_pi_I_mul_int, mul_one]

private lemma two_mul_cos (z : ℂ) :
    (2 : ℂ) * Complex.cos z = Complex.exp (Complex.I * z) + Complex.exp (-(Complex.I * z)) := by
  rw [Complex.cos, mul_div_cancel₀ _ two_ne_zero]; congr 2 <;> ring

private lemma two_I_mul_sin (z : ℂ) :
    (2 * Complex.I : ℂ) * Complex.sin z =
      Complex.exp (Complex.I * z) - Complex.exp (-(Complex.I * z)) := by
  rw [Complex.sin]
  calc _ = -(Complex.I ^ 2) * (Complex.exp (z * Complex.I) - Complex.exp (-z * Complex.I)) := by
        ring
    _ = _ := by rw [Complex.I_sq]; norm_num; congr 2 <;> ring

private lemma sum_geom_halfInt (z a : ℂ) (r₁ : ℕ) :
    (∑ j : Fin r₁, z ^ (j : ℕ) * Complex.exp (Complex.I * a * (2 * (j : ℂ) + 1))) *
        (z * Complex.exp (Complex.I * a) - Complex.exp (-(Complex.I * a))) =
      z ^ r₁ * Complex.exp (2 * Complex.I * (r₁ : ℂ) * a) - 1 := by
  let v : ℕ → ℂ := fun j ↦ z ^ j * Complex.exp (Complex.I * a * (2 * (j : ℂ)))
  have htel : ∀ j : ℕ, z ^ j * Complex.exp (Complex.I * a * (2 * (j : ℂ) + 1)) *
      (z * Complex.exp (Complex.I * a) - Complex.exp (-(Complex.I * a))) = v (j + 1) - v j := by
    intro j; dsimp only [v]
    rw [mul_sub, pow_succ]
    have h1 : Complex.exp (Complex.I * a * (2 * (j : ℂ) + 1)) * Complex.exp (Complex.I * a) =
        Complex.exp (Complex.I * a * (2 * ((j + 1 : ℕ) : ℂ))) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have h2 : Complex.exp (Complex.I * a * (2 * (j : ℂ) + 1)) * Complex.exp (-(Complex.I * a)) =
        Complex.exp (Complex.I * a * (2 * (j : ℂ))) := by rw [← Complex.exp_add]; congr 1; ring
    calc z ^ j * Complex.exp (Complex.I * a * (2 * (j : ℂ) + 1)) *
          (z * Complex.exp (Complex.I * a)) -
          z ^ j * Complex.exp (Complex.I * a * (2 * (j : ℂ) + 1)) * Complex.exp (-(Complex.I * a))
        = (z ^ j * z) * (Complex.exp (Complex.I * a * (2 * (j : ℂ) + 1)) *
            Complex.exp (Complex.I * a)) -
          z ^ j * (Complex.exp (Complex.I * a * (2 * (j : ℂ) + 1)) *
            Complex.exp (-(Complex.I * a))) := by ring
      _ = _ := by rw [h1, h2]
  rw [Finset.sum_mul, Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ z ^ j *
    Complex.exp (Complex.I * a * (2 * (j : ℂ) + 1)) *
    (z * Complex.exp (Complex.I * a) - Complex.exp (-(Complex.I * a))))]
  simp_rw [htel]
  rw [Finset.sum_range_sub v r₁]
  simp only [v, pow_zero, Nat.cast_zero, mul_zero, Complex.exp_zero, one_mul]
  congr 2; ring_nf

private lemma sum_kac_factor (β : ℝ) (n : ℤ) (r₁ s₁ : ℕ) (z : ℂ) :
    (∑ j : Fin r₁, z ^ (j : ℕ) * Complex.exp (2 * Real.pi * Complex.I * (β : ℂ) * (n : ℂ) *
        (-(kacMomentumReal β r₁ s₁ : ℂ) + (β : ℂ) * ((j : ℂ) + 1 / 2)))) =
      Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (β : ℂ) *
        (kacMomentumReal β r₁ s₁ : ℂ)) *
      ∑ j : Fin r₁, z ^ (j : ℕ) *
        Complex.exp (Complex.I * (Real.pi * (n : ℂ) * (β : ℂ) ^ 2) * (2 * (j : ℂ) + 1)) := by
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_left_comm (Complex.exp _), ← Complex.exp_add]; congr 2; ring

/-- Exact finite alternating geometric sum (Eq. (3.4)) at
`P_app = kacMomentumReal β r₁ s₁` for any `r₁ % 4 = 1`, `s₁ : ℕ`, and `n : ℤ`. -/
theorem sum_alt_exp_kacMomentum (β : ℝ) (n : ℤ) {r₁ : ℕ} (hr : r₁ % 4 = 1) (s₁ : ℕ)
    (hcos : Complex.cos (Real.pi * (n : ℂ) * (β : ℂ) ^ 2) ≠ 0) :
    ∑ j : Fin r₁, (-1 : ℂ) ^ (j : ℕ) *
        Complex.exp (2 * Real.pi * Complex.I * (β : ℂ) * (n : ℂ) *
          (-(kacMomentumReal β r₁ s₁ : ℂ) + (β : ℂ) * ((j : ℂ) + 1 / 2))) =
      Complex.cos (2 * Real.pi * (n : ℂ) * (β : ℂ) * (kacMomentumReal β r₁ s₁ : ℂ)) /
        Complex.cos (Real.pi * (n : ℂ) * (β : ℂ) ^ 2) := by
  have hr_odd : (-1 : ℂ) ^ r₁ = -1 := by
    rw [show r₁ = 2 * (2 * (r₁ / 4)) + 1 by omega, pow_add, pow_mul]; norm_num
  by_cases hβ : β = 0
  · subst hβ
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, sq,
      Complex.cos_zero, div_one, mul_one]
    have hsum2 : (2 : ℂ) * ∑ j : Fin r₁, (-1 : ℂ) ^ (j : ℕ) = 2 := by
      rw [Fin.sum_univ_eq_sum_range, Finset.mul_sum]
      have htel : (∑ j ∈ Finset.range r₁, (2 : ℂ) * (-1 : ℂ) ^ j) =
          ∑ j ∈ Finset.range r₁, ((-1 : ℂ) ^ j - (-1 : ℂ) ^ (j + 1)) :=
        Finset.sum_congr rfl fun j _ ↦ by rw [pow_succ]; ring
      rw [htel, Finset.sum_range_sub' (fun j ↦ (-1 : ℂ) ^ j) r₁, pow_zero, hr_odd]; ring
    exact mul_left_cancel₀ two_ne_zero (by simpa using hsum2)
  · let a : ℂ := Real.pi * (n : ℂ) * (β : ℂ) ^ 2
    have hS_mul : (∑ j : Fin r₁, (-1 : ℂ) ^ (j : ℕ) * Complex.exp (2 * Real.pi * Complex.I *
          (β : ℂ) * (n : ℂ) * (-(kacMomentumReal β r₁ s₁ : ℂ) + (β : ℂ) * ((j : ℂ) + 1 / 2)))) *
        (2 * Complex.cos a) =
        2 * Complex.cos (2 * Real.pi * (n : ℂ) * (β : ℂ) * (kacMomentumReal β r₁ s₁ : ℂ)) := by
      have hneg_fac : (2 * Complex.cos a) =
          -((-1 : ℂ) * Complex.exp (Complex.I * a) - Complex.exp (-(Complex.I * a))) := by
        rw [two_mul_cos]; ring
      rw [sum_kac_factor, hneg_fac, mul_neg, mul_assoc, sum_geom_halfInt (-1) a r₁, hr_odd,
        ← mul_neg, show -((-1 : ℂ) * Complex.exp (2 * Complex.I * (r₁ : ℂ) * a) - 1) =
          1 + Complex.exp (2 * Complex.I * (r₁ : ℂ) * a) by ring,
        mul_add, mul_one, exp_kac_boundary hβ n r₁ s₁, add_comm, two_mul_cos]
      congr 2 <;> ring
    exact eq_div_of_mul_eq hcos (mul_left_cancel₀ two_ne_zero (by linear_combination hS_mul))

/-- Exact non-alternating sum at `n = 0` (Eq. (3.9)). -/
theorem sum_exp_kacMomentum_zero (β : ℝ) (r₁ s₁ : ℕ) :
    ∑ j : Fin r₁, Complex.exp (2 * Real.pi * Complex.I * (β : ℂ) * ((0 : ℤ) : ℂ) *
        (-(kacMomentumReal β r₁ s₁ : ℂ) + (β : ℂ) * ((j : ℂ) + 1 / 2))) = (r₁ : ℂ) := by
  simp

/-- Exact finite non-alternating geometric sum (Eq. (3.8)) at
`P_app = kacMomentumReal β r₁ s₁` for any `r₁ s₁ : ℕ` and `sin (π n β^2) ≠ 0`. -/
theorem sum_exp_kacMomentum_ne_zero (β : ℝ) (n : ℤ) (r₁ s₁ : ℕ)
    (hsin : Complex.sin (Real.pi * (n : ℂ) * (β : ℂ) ^ 2) ≠ 0) :
    ∑ j : Fin r₁, Complex.exp (2 * Real.pi * Complex.I * (β : ℂ) * (n : ℂ) *
        (-(kacMomentumReal β r₁ s₁ : ℂ) + (β : ℂ) * ((j : ℂ) + 1 / 2))) =
      Complex.sin (2 * Real.pi * (n : ℂ) * (β : ℂ) * (kacMomentumReal β r₁ s₁ : ℂ)) /
        Complex.sin (Real.pi * (n : ℂ) * (β : ℂ) ^ 2) := by
  have hβ : β ≠ 0 := by rintro rfl; simp at hsin
  let a : ℂ := Real.pi * (n : ℂ) * (β : ℂ) ^ 2
  have hS_mul : (∑ j : Fin r₁, Complex.exp (2 * Real.pi * Complex.I * (β : ℂ) * (n : ℂ) *
        (-(kacMomentumReal β r₁ s₁ : ℂ) + (β : ℂ) * ((j : ℂ) + 1 / 2)))) *
        (2 * Complex.I * Complex.sin a) =
      2 * Complex.I *
        Complex.sin (2 * Real.pi * (n : ℂ) * (β : ℂ) * (kacMomentumReal β r₁ s₁ : ℂ)) := by
    have h1 : (∑ j : Fin r₁, Complex.exp (2 * Real.pi * Complex.I * (β : ℂ) * (n : ℂ) *
          (-(kacMomentumReal β r₁ s₁ : ℂ) + (β : ℂ) * ((j : ℂ) + 1 / 2)))) =
        Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (β : ℂ) *
          (kacMomentumReal β r₁ s₁ : ℂ)) *
        ∑ j : Fin r₁, (1 : ℂ) ^ (j : ℕ) * Complex.exp (Complex.I * a * (2 * (j : ℂ) + 1)) := by
      simpa using sum_kac_factor β n r₁ s₁ 1
    rw [h1, two_I_mul_sin a, show Complex.exp (Complex.I * a) - Complex.exp (-(Complex.I * a)) =
        (1 : ℂ) * Complex.exp (Complex.I * a) - Complex.exp (-(Complex.I * a)) by ring,
      mul_assoc, sum_geom_halfInt 1 a r₁, one_pow, one_mul, mul_sub, mul_one,
      exp_kac_boundary hβ n r₁ s₁, two_I_mul_sin]
    congr 2 <;> ring
  exact eq_div_of_mul_eq hsin
    (mul_left_cancel₀ (mul_ne_zero two_ne_zero Complex.I_ne_zero) (by linear_combination hS_mul))

/-- Combined exact finite non-alternating geometric sum at `P_app = kacMomentumReal β r₁ s₁`. -/
theorem sum_exp_kacMomentum (β : ℝ) (n : ℤ) (r₁ s₁ : ℕ)
    (hsin : n ≠ 0 → Complex.sin (Real.pi * (n : ℂ) * (β : ℂ) ^ 2) ≠ 0) :
    ∑ j : Fin r₁, Complex.exp (2 * Real.pi * Complex.I * (β : ℂ) * (n : ℂ) *
        (-(kacMomentumReal β r₁ s₁ : ℂ) + (β : ℂ) * ((j : ℂ) + 1 / 2))) =
      if n = 0 then (r₁ : ℂ)
      else Complex.sin (2 * Real.pi * (n : ℂ) * (β : ℂ) * (kacMomentumReal β r₁ s₁ : ℂ)) /
        Complex.sin (Real.pi * (n : ℂ) * (β : ℂ) ^ 2) := by
  by_cases hn : n = 0
  · subst hn; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, sum_exp_kacMomentum_zero]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn, sum_exp_kacMomentum_ne_zero β n r₁ s₁ (hsin hn)]

/-! ### 5. Alternating limit `phiMinusLimit`, summability, and convergence -/

/-- Individual Fourier summand in `phiMinusLimit` (Eq. (3.5)). -/
noncomputable def phiMinusFourierTerm (β : ℝ) (P₁ P₂ : ℂ) (f : ℂ → ℂ) (n : ℤ) : ℂ :=
  (-1 : ℂ) ^ n *
    (Complex.cos (2 * Real.pi * (n : ℂ) * (β : ℂ) * P₁) /
      Complex.cos (Real.pi * (n : ℂ) * (β : ℂ) ^ 2)) *
    ∫ P : ℝ, f ((P : ℂ) + P₂) * Complex.cos (2 * Real.pi * (n : ℂ) * (β : ℂ) * (P : ℂ))

/-- Definitional formula for `phiMinusFourierTerm`. -/
theorem phiMinusFourierTerm_def (β : ℝ) (P₁ P₂ : ℂ) (f : ℂ → ℂ) (n : ℤ) :
    phiMinusFourierTerm β P₁ P₂ f n =
      (-1 : ℂ) ^ n *
        (Complex.cos (2 * Real.pi * (n : ℂ) * (β : ℂ) * P₁) /
          Complex.cos (Real.pi * (n : ℂ) * (β : ℂ) ^ 2)) *
        ∫ P : ℝ, f ((P : ℂ) + P₂) * Complex.cos (2 * Real.pi * (n : ℂ) * (β : ℂ) * (P : ℂ)) :=
  rfl

/-- Individual 2D tail summand in `phiMinusLimit` (Eq. (3.5)). -/
noncomputable def phiMinusTailTerm (β : ℝ) (P₁ P₂ : ℂ) (f : ℂ → ℂ) (p : ℕ × ℕ) : ℂ :=
  (-1 : ℂ) ^ p.1 *
    (f (P₂ + (((p.1 : ℂ) + 1 / 2) * (β : ℂ) + ((p.2 : ℂ) + 1 / 2) * ((β⁻¹ : ℝ) : ℂ) - P₁)) +
     f (P₂ - (((p.1 : ℂ) + 1 / 2) * (β : ℂ) + ((p.2 : ℂ) + 1 / 2) * ((β⁻¹ : ℝ) : ℂ) - P₁)))

/-- Definitional formula for `phiMinusTailTerm`. -/
theorem phiMinusTailTerm_def (β : ℝ) (P₁ P₂ : ℂ) (f : ℂ → ℂ) (p : ℕ × ℕ) :
    phiMinusTailTerm β P₁ P₂ f p =
      (-1 : ℂ) ^ p.1 *
        (f (P₂ + (((p.1 : ℂ) + 1 / 2) * (β : ℂ) +
            ((p.2 : ℂ) + 1 / 2) * ((β⁻¹ : ℝ) : ℂ) - P₁)) +
         f (P₂ - (((p.1 : ℂ) + 1 / 2) * (β : ℂ) +
            ((p.2 : ℂ) + 1 / 2) * ((β⁻¹ : ℝ) : ℂ) - P₁))) :=
  rfl

/-- Alternating squashed-lattice limit `Φ⁻_{P₁}[f]` (Eq. (3.5)). -/
noncomputable def phiMinusLimit (β : ℝ) (P₁ P₂ : ℂ) (f : ℂ → ℂ) : ℂ :=
  (β : ℂ) * (∑' n : ℤ, phiMinusFourierTerm β P₁ P₂ f n) -
    ∑' p : ℕ × ℕ, phiMinusTailTerm β P₁ P₂ f p

/-- Definitional formula for `phiMinusLimit`. -/
theorem phiMinusLimit_def (β : ℝ) (P₁ P₂ : ℂ) (f : ℂ → ℂ) :
    phiMinusLimit β P₁ P₂ f =
      (β : ℂ) * (∑' n : ℤ, phiMinusFourierTerm β P₁ P₂ f n) -
        ∑' p : ℕ × ℕ, phiMinusTailTerm β P₁ P₂ f p :=
  rfl

private lemma summable_poly_mul_exp_neg {κ : ℝ} (hκ : 0 < κ) (m : ℕ) :
    Summable fun n : ℤ ↦ (1 + |(n : ℝ)|) ^ m * Real.exp (-κ * |(n : ℝ)|) := by
  have hlim : Tendsto (fun x : ℝ ↦ (1 + x) ^ m * Real.exp (-(κ / 2) * x)) atTop (𝓝 0) := by
    have hpow := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero m).comp
      ((tendsto_atTop_add_const_left atTop 1 tendsto_id).const_mul_atTop (half_pos hκ))
    have hsc := hpow.const_mul (((κ / 2) ^ m)⁻¹ * Real.exp (κ / 2))
    rw [mul_zero] at hsc
    refine hsc.congr fun x ↦ ?_
    dsimp only [Function.comp_apply, id_eq]
    have hk0 : (κ / 2) ^ m ≠ 0 := pow_ne_zero m (half_pos hκ).ne'
    calc ((κ / 2) ^ m)⁻¹ * Real.exp (κ / 2) *
          (((κ / 2) * (1 + x)) ^ m * Real.exp (-(κ / 2 * (1 + x))))
        = ((κ / 2) ^ m)⁻¹ * (κ / 2) ^ m * (1 + x) ^ m *
            (Real.exp (κ / 2) * Real.exp (-(κ / 2 * (1 + x)))) := by rw [mul_pow]; ring
      _ = (1 + x) ^ m * Real.exp (-(κ / 2) * x) := by
          rw [inv_mul_cancel₀ hk0, one_mul, ← Real.exp_add]; congr 2; ring
  obtain ⟨R, hR⟩ := eventually_atTop.mp (hlim.eventually (Metric.ball_mem_nhds 0 one_pos))
  let M : ℝ := max 1 ((1 + max R 0) ^ m)
  refine ((summable_exp_neg_abs (half_pos hκ)).mul_left M).of_nonneg_of_le
    (fun _ ↦ by positivity) fun n ↦ ?_
  rw [show Real.exp (-κ * |(n : ℝ)|) = Real.exp (-(κ / 2) * |(n : ℝ)|) *
    Real.exp (-(κ / 2) * |(n : ℝ)|) by rw [← Real.exp_add]; congr 1; ring, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
  by_cases hn : R ≤ |(n : ℝ)|
  · have h1 := hR |(n : ℝ)| hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
    exact h1.le.trans (le_max_left _ _)
  · push Not at hn
    have h1 : (1 + |(n : ℝ)|) ^ m ≤ (1 + max R 0) ^ m := by
      gcongr; exact hn.le.trans (le_max_left _ _)
    have h2 : Real.exp (-(κ / 2) * |(n : ℝ)|) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg (n : ℝ)])
    exact (mul_le_mul h1 h2 (Real.exp_nonneg _) (by positivity)).trans
      (by rw [mul_one]; exact le_max_right _ _)

private lemma exists_summable_fourier_bound {β : ℝ} (hβ : 0 < β) (hNL : IsNonLiouville (β ^ 2))
    (P₂ : ℂ) (f : ℂ → ℂ) {δ C : ℝ} (hδ : 0 < δ)
    (hg : DifferentiableOn ℂ (fun z ↦ f (P₂ + z)) (Set.univ ×ℂ Set.Icc (-δ) δ))
    (hbound : ∀ t : ℝ, ∀ y ∈ Set.Icc (-δ) δ,
      ‖f (P₂ + (t : ℂ) + (y : ℂ) * Complex.I)‖ ≤ C / (1 + t ^ 2) ^ 2)
    {η : ℝ} (hη : η < δ) :
    ∃ B : ℤ → ℝ, Summable B ∧ (∀ n, 0 ≤ B n) ∧
      ∀ P₁ : ℂ, |P₁.im| ≤ η → ∀ n : ℤ, ‖phiMinusFourierTerm β P₁ P₂ f n‖ ≤ B n := by
  obtain ⟨D, m, _, hcos_bd⟩ := inv_abs_cos_pi_mul_le hNL
  let κ : ℝ := 2 * Real.pi * β * (δ - max η 0)
  let K : ℝ := D * (Real.pi * max C 0)
  refine ⟨fun n ↦ K * ((1 + |(n : ℝ)|) ^ m * Real.exp (-κ * |(n : ℝ)|)),
    (summable_poly_mul_exp_neg (mul_pos (by positivity) (sub_pos.mpr (max_lt hη hδ))) m).mul_left
      K, fun _ ↦ by positivity, fun P₁ hP₁ n ↦ ?_⟩
  have hcos_num := norm_complex_cos_two_pi_mul_le β n P₁
  have hcos_den : ‖Complex.cos (Real.pi * (n : ℂ) * (β : ℂ) ^ 2)‖⁻¹ ≤
      D * (1 + |(n : ℝ)|) ^ m := by
    rw [show Real.pi * (n : ℂ) * (β : ℂ) ^ 2 = ((Real.pi * (n : ℝ) * β ^ 2 : ℝ) : ℂ) by
      push_cast; rfl, ← Complex.ofReal_cos, Complex.norm_real, Real.norm_eq_abs]
    exact hcos_bd n
  have hint := norm_integral_mul_cos_le β P₂ f hδ hg hbound n
  have him_le : |β * P₁.im| ≤ β * max η 0 := by
    rw [abs_mul, abs_of_pos hβ]; exact mul_le_mul_of_nonneg_left (hP₁.trans (le_max_left _ _)) hβ.le
  have hexp_prod : Real.exp (2 * Real.pi * |β * P₁.im| * |(n : ℝ)|) *
        Real.exp (-2 * Real.pi * |β| * δ * |(n : ℝ)|) ≤ Real.exp (-κ * |(n : ℝ)|) := by
    rw [← Real.exp_add, abs_of_pos hβ]
    refine Real.exp_le_exp.mpr ?_
    have h1 : 2 * Real.pi * |β * P₁.im| * |(n : ℝ)| ≤ 2 * Real.pi * (β * max η 0) * |(n : ℝ)| := by
      gcongr
    dsimp only [κ]; linarith
  rw [phiMinusFourierTerm_def, norm_mul, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow,
    one_mul, norm_div, div_eq_mul_inv, mul_comm ‖Complex.cos _‖]
  calc ‖Complex.cos (Real.pi * (n : ℂ) * (β : ℂ) ^ 2)‖⁻¹ *
        ‖Complex.cos (2 * Real.pi * (n : ℂ) * (β : ℂ) * P₁)‖ *
        ‖∫ P : ℝ, f ((P : ℂ) + P₂) *
          Complex.cos (2 * Real.pi * (n : ℂ) * (β : ℂ) * (P : ℂ))‖
      ≤ ((D * (1 + |(n : ℝ)|) ^ m) * Real.exp (2 * Real.pi * |β * P₁.im| * |(n : ℝ)|)) *
          (Real.pi * max C 0 * Real.exp (-2 * Real.pi * |β| * δ * |(n : ℝ)|)) := by gcongr
    _ = K * ((1 + |(n : ℝ)|) ^ m * (Real.exp (2 * Real.pi * |β * P₁.im| * |(n : ℝ)|) *
          Real.exp (-2 * Real.pi * |β| * δ * |(n : ℝ)|))) := by dsimp only [K]; ring
    _ ≤ K * ((1 + |(n : ℝ)|) ^ m * Real.exp (-κ * |(n : ℝ)|)) := by gcongr

/-- Summability of the Fourier series in `phiMinusLimit` (Section 3, Eqs. (3.5), (3.7))
when `0 < β`, `IsNonLiouville (β ^ 2)`, and `|P₁.im| < δ`. -/
theorem summable_phiMinusFourierSeries {β : ℝ} (hβ : 0 < β) (hNL : IsNonLiouville (β ^ 2))
    (P₁ P₂ : ℂ) (f : ℂ → ℂ) {δ C : ℝ} (hδ : 0 < δ) (hP₁ : |P₁.im| < δ)
    (hg : DifferentiableOn ℂ (fun z ↦ f (P₂ + z)) (Set.univ ×ℂ Set.Icc (-δ) δ))
    (hbound : ∀ t : ℝ, ∀ y ∈ Set.Icc (-δ) δ,
      ‖f (P₂ + (t : ℂ) + (y : ℂ) * Complex.I)‖ ≤ C / (1 + t ^ 2) ^ 2) :
    Summable (phiMinusFourierTerm β P₁ P₂ f) := by
  obtain ⟨B, hB_sum, _, hB_le⟩ := exists_summable_fourier_bound hβ hNL P₂ f hδ hg hbound hP₁
  exact hB_sum.of_norm_bounded fun n ↦ hB_le P₁ le_rfl n

private lemma exists_summable_tail_bound {β δ C : ℝ} (hβ : 0 < β) (P₂ : ℂ) (f : ℂ → ℂ)
    (hbound : ∀ t : ℝ, ∀ y ∈ Set.Icc (-δ) δ,
      ‖f (P₂ + (t : ℂ) + (y : ℂ) * Complex.I)‖ ≤ C / (1 + t ^ 2) ^ 2) (M_P : ℝ) :
    ∃ B : ℕ × ℕ → ℝ, Summable B ∧ (∀ p, 0 ≤ B p) ∧
      ∀ P₁ : ℂ, |P₁.im| ≤ δ → |P₁.re| ≤ M_P → ∀ p : ℕ × ℕ,
        ‖f (P₂ + (((p.1 : ℂ) + 1 / 2) * (β : ℂ) +
            ((p.2 : ℂ) + 1 / 2) * ((β⁻¹ : ℝ) : ℂ) - P₁)) +
          f (P₂ - (((p.1 : ℂ) + 1 / 2) * (β : ℂ) +
            ((p.2 : ℂ) + 1 / 2) * ((β⁻¹ : ℝ) : ℂ) - P₁))‖ ≤ B p := by
  let c : ℝ := min β β⁻¹
  have hc : 0 < c := lt_min hβ (inv_pos.mpr hβ)
  let A : ℝ := |β / 2 + β⁻¹ / 2| + max M_P 0
  let M₀ : ℕ := max (Nat.ceil (2 * A / c) + 1) 1
  let K : ℝ := 2 * max C 0 * max ((c / 6)⁻¹ ^ 4) ((M₀ : ℝ) ^ 4)
  have h1d : Summable fun n : ℕ ↦ (((n : ℝ) + 1) ^ 2)⁻¹ :=
    ((summable_nat_add_iff 1).mpr (Real.summable_nat_rpow_inv.mpr one_lt_two)).congr fun n ↦ by
      rw [Real.rpow_two, Nat.cast_add, Nat.cast_one]
  refine ⟨fun p ↦ K * (((p.1 : ℝ) + 1) ^ 2 * ((p.2 : ℝ) + 1) ^ 2)⁻¹,
    ((h1d.mul_of_nonneg h1d (fun _ ↦ by positivity) (fun _ ↦ by positivity)).congr
      fun p ↦ by rw [mul_inv]).mul_left K, fun _ ↦ by positivity, fun P₁ him hre p ↦ ?_⟩
  let t : ℝ := ((p.1 : ℝ) + 1 / 2) * β + ((p.2 : ℝ) + 1 / 2) * β⁻¹ - P₁.re
  have harg1 : P₂ + (((p.1 : ℂ) + 1 / 2) * (β : ℂ) +
      ((p.2 : ℂ) + 1 / 2) * ((β⁻¹ : ℝ) : ℂ) - P₁) =
      P₂ + (t : ℂ) + ((-P₁.im : ℝ) : ℂ) * Complex.I := by
    conv_lhs => rw [← Complex.re_add_im P₁]
    dsimp only [t]; push_cast; ring
  have harg2 : P₂ - (((p.1 : ℂ) + 1 / 2) * (β : ℂ) +
      ((p.2 : ℂ) + 1 / 2) * ((β⁻¹ : ℝ) : ℂ) - P₁) =
      P₂ + ((-t : ℝ) : ℂ) + ((P₁.im : ℝ) : ℂ) * Complex.I := by
    conv_lhs => rw [← Complex.re_add_im P₁]
    dsimp only [t]; push_cast; ring
  have hbd : ‖f (P₂ + (((p.1 : ℂ) + 1 / 2) * (β : ℂ) +
        ((p.2 : ℂ) + 1 / 2) * ((β⁻¹ : ℝ) : ℂ) - P₁)) +
      f (P₂ - (((p.1 : ℂ) + 1 / 2) * (β : ℂ) +
        ((p.2 : ℂ) + 1 / 2) * ((β⁻¹ : ℝ) : ℂ) - P₁))‖ ≤ 2 * max C 0 / (1 + t ^ 2) ^ 2 := by
    have him' := abs_le.mp him
    have h1 := (hbound t (-P₁.im) ⟨by linarith, by linarith⟩).trans
      (div_le_div_of_nonneg_right (le_max_left C 0) (sq_nonneg _))
    have h2 := (hbound (-t) P₁.im him').trans
      (div_le_div_of_nonneg_right (le_max_left C 0) (sq_nonneg _))
    rw [neg_sq] at h2; rw [harg1, harg2]
    exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
  refine hbd.trans ?_
  by_cases hp : M₀ ≤ p.1 + p.2
  · have h2A : 2 * A ≤ c * ((p.1 : ℝ) + (p.2 : ℝ)) := by
      rw [mul_comm c, ← div_le_iff₀ hc]
      exact (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (2 * A / c) ≤ p.1 + p.2))
    have hR : c * ((p.1 : ℝ) + (p.2 : ℝ)) ≤ (p.1 : ℝ) * β + (p.2 : ℝ) * β⁻¹ := by
      rw [mul_add, mul_comm c (p.1 : ℝ), mul_comm c (p.2 : ℝ)]
      exact add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) (Nat.cast_nonneg _))
        (mul_le_mul_of_nonneg_left (min_le_right _ _) (Nat.cast_nonneg _))
    have hA : |β / 2 + β⁻¹ / 2 - P₁.re| ≤ A :=
      (abs_sub _ _).trans (add_le_add le_rfl (hre.trans (le_max_left _ _)))
    have hp1 : (1 : ℝ) ≤ (p.1 : ℝ) + (p.2 : ℝ) := by
      exact_mod_cast ((le_max_right _ 1).trans hp : 1 ≤ p.1 + p.2)
    have ht_low : (c / 6) * (((p.1 : ℝ) + 1) + ((p.2 : ℝ) + 1)) ≤ t := by
      have ht0 : (c / 2) * ((p.1 : ℝ) + (p.2 : ℝ)) ≤ t := by
        dsimp only [t]; linarith [(neg_le_abs _).trans hA]
      nlinarith
    have ht4 : (c / 6) ^ 4 * (((p.1 : ℝ) + 1) ^ 2 * ((p.2 : ℝ) + 1) ^ 2) ≤ (1 + t ^ 2) ^ 2 := by
      have hx : (p.1 : ℝ) + 1 ≤ (p.1 : ℝ) + 1 + ((p.2 : ℝ) + 1) := by linarith
      have hy : (p.2 : ℝ) + 1 ≤ (p.1 : ℝ) + 1 + ((p.2 : ℝ) + 1) := by linarith
      have hsq1 : ((c / 6) * (((p.1 : ℝ) + 1) + ((p.2 : ℝ) + 1))) ^ 2 ≤ 1 + t ^ 2 := by
        nlinarith [pow_le_pow_left₀ (by positivity) ht_low 2]
      calc (c / 6) ^ 4 * (((p.1 : ℝ) + 1) ^ 2 * ((p.2 : ℝ) + 1) ^ 2)
          ≤ (c / 6) ^ 4 * ((((p.1 : ℝ) + 1) + ((p.2 : ℝ) + 1)) ^ 2 *
              (((p.1 : ℝ) + 1) + ((p.2 : ℝ) + 1)) ^ 2) := by gcongr
        _ = (((c / 6) * (((p.1 : ℝ) + 1) + ((p.2 : ℝ) + 1))) ^ 2) ^ 2 := by ring
        _ ≤ (1 + t ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) hsq1 2
    calc 2 * max C 0 / (1 + t ^ 2) ^ 2
        ≤ 2 * max C 0 / ((c / 6) ^ 4 * (((p.1 : ℝ) + 1) ^ 2 * ((p.2 : ℝ) + 1) ^ 2)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) ht4
      _ = 2 * max C 0 * (c / 6)⁻¹ ^ 4 * (((p.1 : ℝ) + 1) ^ 2 * ((p.2 : ℝ) + 1) ^ 2)⁻¹ := by
          rw [div_eq_mul_inv, mul_inv, ← inv_pow]; ring
      _ ≤ K * (((p.1 : ℝ) + 1) ^ 2 * ((p.2 : ℝ) + 1) ^ 2)⁻¹ := by
          dsimp only [K]; gcongr; exact le_max_left _ _
  · push Not at hp
    have hp1 : (p.1 : ℝ) + 1 ≤ (M₀ : ℝ) := by exact_mod_cast (by omega : p.1 + 1 ≤ M₀)
    have hp2 : (p.2 : ℝ) + 1 ≤ (M₀ : ℝ) := by exact_mod_cast (by omega : p.2 + 1 ≤ M₀)
    have h1_le : 1 ≤ (M₀ : ℝ) ^ 4 * (((p.1 : ℝ) + 1) ^ 2 * ((p.2 : ℝ) + 1) ^ 2)⁻¹ := by
      rw [← div_eq_mul_inv, one_le_div (by positivity)]
      calc ((p.1 : ℝ) + 1) ^ 2 * ((p.2 : ℝ) + 1) ^ 2
          ≤ (M₀ : ℝ) ^ 2 * (M₀ : ℝ) ^ 2 := by gcongr
        _ = (M₀ : ℝ) ^ 4 := by ring
    calc 2 * max C 0 / (1 + t ^ 2) ^ 2
        ≤ 2 * max C 0 := div_le_self (by positivity) (by nlinarith [sq_nonneg t])
      _ ≤ 2 * max C 0 * ((M₀ : ℝ) ^ 4 * (((p.1 : ℝ) + 1) ^ 2 * ((p.2 : ℝ) + 1) ^ 2)⁻¹) := by
          simpa using mul_le_mul_of_nonneg_left h1_le (by positivity : 0 ≤ 2 * max C 0)
      _ = 2 * max C 0 * (M₀ : ℝ) ^ 4 * (((p.1 : ℝ) + 1) ^ 2 * ((p.2 : ℝ) + 1) ^ 2)⁻¹ := by ring
      _ ≤ K * (((p.1 : ℝ) + 1) ^ 2 * ((p.2 : ℝ) + 1) ^ 2)⁻¹ := by
          dsimp only [K]; gcongr; exact le_max_right _ _

/-- Summability of the 2D `ℕ × ℕ` discrete tail in `phiMinusLimit` (Eq. (3.5))
under `C / (1 + t^2)^2` strip decay and `|P₁.im| ≤ δ`. -/
theorem summable_phiMinusTail {β : ℝ} (hβ : 0 < β) (P₁ P₂ : ℂ) (f : ℂ → ℂ)
    {δ C : ℝ} (hP₁ : |P₁.im| ≤ δ)
    (hbound : ∀ t : ℝ, ∀ y ∈ Set.Icc (-δ) δ,
      ‖f (P₂ + (t : ℂ) + (y : ℂ) * Complex.I)‖ ≤ C / (1 + t ^ 2) ^ 2) :
    Summable (phiMinusTailTerm β P₁ P₂ f) := by
  obtain ⟨B, hB_sum, _, hB_le⟩ := exists_summable_tail_bound hβ P₂ f hbound |P₁.re|
  refine hB_sum.of_norm_bounded fun p ↦ ?_
  rw [phiMinusTailTerm_def, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  exact hB_le P₁ hP₁ le_rfl p

private lemma phiSum_fourier_prep {β : ℝ} (hβ : 0 < β) (P₂ : ℂ) (f : ℂ → ℂ) {δ C : ℝ}
    (hδ : 0 < δ)
    (hg : DifferentiableOn ℂ (fun z ↦ f (P₂ + z)) (Set.univ ×ℂ Set.Icc (-δ) δ))
    (hbound : ∀ t : ℝ, ∀ y ∈ Set.Icc (-δ) δ,
      ‖f (P₂ + (t : ℂ) + (y : ℂ) * Complex.I)‖ ≤ C / (1 + t ^ 2) ^ 2)
    {ε : ℂ} (hε : ε = 1 ∨ ε = -1) {r₁ : ℕ} (hr : r₁ % 4 = 1) (s₁ : ℕ) :
    let I_exp : ℤ → ℂ := fun n ↦ ∫ P : ℝ, f ((P : ℂ) + P₂) *
      Complex.exp (-2 * Real.pi * Complex.I * (β : ℂ) * (n : ℂ) * (P : ℂ))
    (Summable fun n : ℤ ↦ (-1 : ℂ) ^ n * (∑ j : Fin r₁, ε ^ (j : ℕ) *
        Complex.exp (2 * Real.pi * Complex.I * (β : ℂ) * (n : ℂ) *
          (-(kacMomentumReal β r₁ s₁ : ℂ) + (β : ℂ) * ((j : ℂ) + 1 / 2)))) * I_exp n) ∧
      phiSum β P₂ f ε r₁ s₁ =
        (β : ℂ) * (∑' n : ℤ, (-1 : ℂ) ^ n * (∑ j : Fin r₁, ε ^ (j : ℕ) *
          Complex.exp (2 * Real.pi * Complex.I * (β : ℂ) * (n : ℂ) *
            (-(kacMomentumReal β r₁ s₁ : ℂ) + (β : ℂ) * ((j : ℂ) + 1 / 2)))) * I_exp n) -
        ∑ j : Fin r₁, ε ^ (j : ℕ) * ∑' m : ℕ,
          (f (P₂ + (((j : ℂ) + 1 / 2) * (β : ℂ) +
              ((m : ℂ) + 1 / 2) * ((β⁻¹ : ℝ) : ℂ) - (kacMomentumReal β r₁ s₁ : ℂ))) +
           f (P₂ - (((j : ℂ) + 1 / 2) * (β : ℂ) +
              ((m : ℂ) + 1 / 2) * ((β⁻¹ : ℝ) : ℂ) - (kacMomentumReal β r₁ s₁ : ℂ)))) := by
  dsimp only
  let I_exp : ℤ → ℂ := fun n ↦ ∫ P : ℝ, f ((P : ℂ) + P₂) *
    Complex.exp (-2 * Real.pi * Complex.I * (β : ℂ) * (n : ℂ) * (P : ℂ))
  have hexp_eq : ∀ j : Fin r₁, ∀ n : ℤ,
      Complex.exp (2 * Real.pi * Complex.I * (β : ℂ) * (n : ℂ) *
        (((-kacMomentumReal β r₁ s₁ + ((j : ℝ) + 1 / 2) * β : ℝ) : ℂ))) =
      Complex.exp (2 * Real.pi * Complex.I * (β : ℂ) * (n : ℂ) *
        (-(kacMomentumReal β r₁ s₁ : ℂ) + (β : ℂ) * ((j : ℂ) + 1 / 2))) := fun j n ↦ by
    congr 1; push_cast; ring
  have hsum_j : ∀ j : Fin r₁, Summable fun n : ℤ ↦
      ε ^ (j : ℕ) * ((-1 : ℂ) ^ n *
        Complex.exp (2 * Real.pi * Complex.I * (β : ℂ) * (n : ℂ) *
          (((-kacMomentumReal β r₁ s₁ + ((j : ℝ) + 1 / 2) * β : ℝ) : ℂ))) * I_exp n) := fun j ↦ by
    refine ((summable_exp_neg_abs (by positivity : 0 < 2 * Real.pi * |β| * δ)).mul_left
      (Real.pi * max C 0)).of_norm_bounded fun n ↦ ?_
    have hε1 : ‖ε ^ (j : ℕ)‖ = 1 := by rcases hε with rfl | rfl <;> simp
    rw [norm_mul, norm_mul, norm_mul, hε1, norm_zpow, norm_neg, norm_one, one_zpow,
      show 2 * (Real.pi : ℂ) * Complex.I * (β : ℂ) * (n : ℂ) *
        (((-kacMomentumReal β r₁ s₁ + ((j : ℝ) + 1 / 2) * β : ℝ) : ℂ)) =
        2 * Real.pi * Complex.I *
          ((β * (n : ℝ) * (-kacMomentumReal β r₁ s₁ + ((j : ℝ) + 1 / 2) * β) : ℝ) : ℂ) by
        push_cast; ring, norm_exp_two_pi_I_ofReal, one_mul, one_mul, one_mul]
    dsimp only [I_exp]; exact (norm_integral_mul_exp_le β P₂ f hδ hg hbound n).trans_eq (by ring_nf)
  have hsum_tot : Summable fun n : ℤ ↦ (-1 : ℂ) ^ n * (∑ j : Fin r₁, ε ^ (j : ℕ) *
      Complex.exp (2 * Real.pi * Complex.I * (β : ℂ) * (n : ℂ) *
        (-(kacMomentumReal β r₁ s₁ : ℂ) + (β : ℂ) * ((j : ℂ) + 1 / 2)))) * I_exp n := by
    refine (summable_sum (s := Finset.univ) fun j _ ↦ hsum_j j).congr fun n ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hexp_eq j n]; ring
  refine ⟨hsum_tot, ?_⟩
  rw [phiSum_eq_tsum_sub_tail hβ P₂ f hε hr s₁ hδ hbound]
  congr 1
  have hrow : ∀ j : Fin r₁,
      ε ^ (j : ℕ) * (∑' k : ℤ, f (P₂ - (kacMomentumReal β r₁ s₁ : ℂ) +
        ((j : ℂ) + 1 / 2) * (β : ℂ) + ((k : ℂ) + 1 / 2) * ((β⁻¹ : ℝ) : ℂ))) =
      (β : ℂ) * ∑' n : ℤ, ε ^ (j : ℕ) * ((-1 : ℂ) ^ n *
        Complex.exp (2 * Real.pi * Complex.I * (β : ℂ) * (n : ℂ) *
          (((-kacMomentumReal β r₁ s₁ + ((j : ℝ) + 1 / 2) * β : ℝ) : ℂ))) * I_exp n) := fun j ↦ by
    have hp := tsum_halfInt_eq_tsum_fourier hβ P₂ f hδ hg hbound
      (-kacMomentumReal β r₁ s₁ + ((j : ℝ) + 1 / 2) * β)
    rw [show (fun k : ℤ ↦ f (P₂ - (kacMomentumReal β r₁ s₁ : ℂ) + ((j : ℂ) + 1 / 2) * (β : ℂ) +
          ((k : ℂ) + 1 / 2) * ((β⁻¹ : ℝ) : ℂ))) =
        fun k : ℤ ↦ f (P₂ + ((-kacMomentumReal β r₁ s₁ + ((j : ℝ) + 1 / 2) * β : ℝ) : ℂ) +
          ((k : ℂ) + 1 / 2) * ((β⁻¹ : ℝ) : ℂ)) from
      funext fun k ↦ by congr 2; push_cast; ring, hp, ← mul_assoc,
      mul_comm (ε ^ (j : ℕ)) (β : ℂ), mul_assoc, tsum_mul_left]
  rw [Finset.sum_congr rfl fun j _ ↦ hrow j, ← Finset.mul_sum,
    ← Summable.tsum_finsetSum fun j _ ↦ hsum_j j]
  congr 1; refine tsum_congr fun n ↦ ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [hexp_eq j n]; ring

private lemma phiSum_alt_eq_series_sub_tail {β : ℝ} (hβ : 0 < β) (hNL : IsNonLiouville (β ^ 2))
    (P₂ : ℂ) (f : ℂ → ℂ) {δ C : ℝ} (hδ : 0 < δ)
    (hg : DifferentiableOn ℂ (fun z ↦ f (P₂ + z)) (Set.univ ×ℂ Set.Icc (-δ) δ))
    (hbound : ∀ t : ℝ, ∀ y ∈ Set.Icc (-δ) δ,
      ‖f (P₂ + (t : ℂ) + (y : ℂ) * Complex.I)‖ ≤ C / (1 + t ^ 2) ^ 2)
    {r₁ : ℕ} (hr : r₁ % 4 = 1) (s₁ : ℕ) :
    phiSum β P₂ f (-1) r₁ s₁ =
      (β : ℂ) * (∑' n : ℤ, phiMinusFourierTerm β (kacMomentumReal β r₁ s₁ : ℂ) P₂ f n) -
        ∑ j : Fin r₁, ∑' m : ℕ, phiMinusTailTerm β (kacMomentumReal β r₁ s₁ : ℂ) P₂ f (j, m) := by
  obtain ⟨hsum_tot, hprep⟩ := phiSum_fourier_prep hβ P₂ f hδ hg hbound (Or.inr rfl) hr s₁
  rw [hprep]
  let I_exp : ℤ → ℂ := fun n ↦ ∫ P : ℝ, f ((P : ℂ) + P₂) *
    Complex.exp (-2 * Real.pi * Complex.I * (β : ℂ) * (n : ℂ) * (P : ℂ))
  let a : ℤ → ℂ := fun n ↦ (-1 : ℂ) ^ n *
    (Complex.cos (2 * Real.pi * (n : ℂ) * (β : ℂ) * (kacMomentumReal β r₁ s₁ : ℂ)) /
      Complex.cos (Real.pi * (n : ℂ) * (β : ℂ) ^ 2))
  have hgeom : ∀ n : ℤ,
      (-1 : ℂ) ^ n * (∑ j : Fin r₁, (-1 : ℂ) ^ (j : ℕ) *
        Complex.exp (2 * Real.pi * Complex.I * (β : ℂ) * (n : ℂ) *
          (-(kacMomentumReal β r₁ s₁ : ℂ) + (β : ℂ) * ((j : ℂ) + 1 / 2)))) * I_exp n =
      a n * I_exp n := fun n ↦ by
    have hcos_ne : Complex.cos (Real.pi * (n : ℂ) * (β : ℂ) ^ 2) ≠ 0 := by
      rw [show Real.pi * (n : ℂ) * (β : ℂ) ^ 2 = ((Real.pi * (n : ℝ) * β ^ 2 : ℝ) : ℂ) by
        push_cast; rfl, ← Complex.ofReal_cos, Complex.ofReal_ne_zero]
      exact cos_pi_mul_ne_zero_of_irrational hNL.irrational n
    rw [sum_alt_exp_kacMomentum β n hr s₁ hcos_ne]
  have hsum_aI : Summable fun n : ℤ ↦ a n * I_exp n := hsum_tot.congr hgeom
  have ha_even : ∀ n : ℤ, a (-n) = a n := fun n ↦ by
    dsimp only [a]
    have hpow : (-1 : ℂ) ^ (-n) = (-1 : ℂ) ^ n := by
      rw [zpow_neg, inv_eq_of_mul_eq_one_left (by
        rw [← zpow_add₀ (by norm_num), show n + n = 2 * n by ring, zpow_mul]; norm_num)]
    push_cast
    rw [hpow, show 2 * (Real.pi : ℂ) * (-n : ℂ) * (β : ℂ) * (kacMomentumReal β r₁ s₁ : ℂ) =
        -(2 * Real.pi * (n : ℂ) * (β : ℂ) * (kacMomentumReal β r₁ s₁ : ℂ)) by ring,
      show (Real.pi : ℂ) * (-n : ℂ) * (β : ℂ) ^ 2 = -(Real.pi * (n : ℂ) * (β : ℂ) ^ 2) by ring,
      Complex.cos_neg, Complex.cos_neg]
  have hneg_tsum : (∑' n : ℤ, a n * I_exp n) = ∑' n : ℤ, a n * I_exp (-n) := by
    rw [← (Equiv.neg ℤ).tsum_eq (fun n ↦ a n * I_exp n)]
    exact tsum_congr fun n ↦ by rw [Equiv.neg_apply, ha_even]
  have hsum_neg : Summable fun n : ℤ ↦ a n * I_exp (-n) :=
    ((Equiv.neg ℤ).summable_iff.mpr hsum_aI).congr fun n ↦ by
      dsimp only [Function.comp_def]; rw [Equiv.neg_apply, ha_even]
  have havg : (2 : ℂ) * (∑' n : ℤ, a n * I_exp n) =
      (2 : ℂ) * ∑' n : ℤ, phiMinusFourierTerm β (kacMomentumReal β r₁ s₁ : ℂ) P₂ f n := by
    calc (2 : ℂ) * (∑' n : ℤ, a n * I_exp n)
        = (∑' n : ℤ, a n * I_exp n) + (∑' n : ℤ, a n * I_exp (-n)) := by rw [← hneg_tsum]; ring
      _ = ∑' n : ℤ, (a n * I_exp n + a n * I_exp (-n)) := (hsum_aI.tsum_add hsum_neg).symm
      _ = ∑' n : ℤ, (2 : ℂ) * phiMinusFourierTerm β (kacMomentumReal β r₁ s₁ : ℂ) P₂ f n := by
        refine tsum_congr fun n ↦ ?_
        have hint (m : ℤ) : Integrable fun P : ℝ ↦ f ((P : ℂ) + P₂) *
            Complex.exp (-2 * Real.pi * Complex.I * (β : ℂ) * (m : ℂ) * (P : ℂ)) :=
          (integral_ofReal_add_decay_integrable P₂ f hδ hg hbound (-(β * (m : ℝ)))).congr
            (.of_forall fun P ↦ congrArg (fun z ↦ f ((P : ℂ) + P₂) * Complex.exp z)
              (by push_cast; ring))
        have hI_sum : I_exp n + I_exp (-n) = 2 * ∫ P : ℝ, f ((P : ℂ) + P₂) *
            Complex.cos (2 * Real.pi * (n : ℂ) * (β : ℂ) * (P : ℂ)) := by
          dsimp only [I_exp]
          rw [← integral_add (hint n) (hint (-n)), ← integral_const_mul]
          refine integral_congr_ae (.of_forall fun P ↦ ?_); dsimp only
          rw [Complex.cos]; push_cast
          have h1 : -2 * (Real.pi : ℂ) * Complex.I * (β : ℂ) * (n : ℂ) * (P : ℂ) =
              -(2 * Real.pi * (n : ℂ) * (β : ℂ) * (P : ℂ)) * Complex.I := by ring
          have h2 : -2 * (Real.pi : ℂ) * Complex.I * (β : ℂ) * -(n : ℂ) * (P : ℂ) =
              2 * Real.pi * (n : ℂ) * (β : ℂ) * (P : ℂ) * Complex.I := by ring
          rw [h1, h2]; ring
        rw [← mul_add, hI_sum, phiMinusFourierTerm_def]; dsimp only [a]; ring
      _ = (2 : ℂ) * ∑' n : ℤ, phiMinusFourierTerm β (kacMomentumReal β r₁ s₁ : ℂ) P₂ f n :=
        tsum_mul_left
  rw [tsum_congr hgeom, mul_left_cancel₀ two_ne_zero havg]
  congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [← tsum_mul_left]; rfl

private lemma exists_seq_abs_le {u : ℕ → ℝ} {L : ℝ} (hu : Tendsto u atTop (𝓝 L)) :
    ∃ M : ℝ, ∀ k : ℕ, |u k| ≤ M := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hu.eventually (Metric.ball_mem_nhds L one_pos))
  let M₀ : ℝ := (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
    (fun k ↦ |u k|)
  refine ⟨max M₀ (|L| + 1), fun k ↦ ?_⟩
  by_cases hk : k < N + 1
  · exact (Finset.le_sup' (fun j ↦ |u j|) (Finset.mem_range.mpr hk)).trans (le_max_left _ _)
  · have hball := hN k (by omega)
    rw [Real.dist_eq] at hball
    exact (show |u k| ≤ |L| + 1 by linarith [abs_sub_abs_le_abs_sub (u k) L]).trans
      (le_max_right _ _)

private lemma sum_fin_tsum_norm_le {B : ℕ × ℕ → ℝ} (hB : Summable B) (hB0 : ∀ p, 0 ≤ B p)
    {g : ℕ × ℕ → ℂ} (hg : ∀ p, ‖g p‖ ≤ B p) (n : ℕ) :
    ‖∑ j : Fin n, ∑' m : ℕ, g (j, m)‖ ≤ ∑' p : ℕ × ℕ, B p := by
  have hfib := hB.prod_factor
  have h1 : ‖∑ j : Fin n, ∑' m : ℕ, g (j, m)‖ ≤ ∑ j ∈ Finset.range n, ∑' m : ℕ, B (j, m) := by
    refine (norm_sum_le _ _).trans ?_
    rw [← Fin.sum_univ_eq_sum_range (fun j ↦ ∑' m : ℕ, B (j, m))]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hjm : Summable fun m : ℕ ↦ g (j, m) := (hfib j).of_norm_bounded fun m ↦ hg (j, m)
    exact (norm_tsum_le_tsum_norm hjm.norm).trans
      (hjm.norm.tsum_le_tsum (fun m ↦ hg (j, m)) (hfib j))
  have h2 := Summable.sum_le_tsum (Finset.range n)
    (fun j _ ↦ tsum_nonneg fun m ↦ hB0 (j, m)) hB.prod
  rw [← hB.tsum_prod' hfib] at h2
  exact h1.trans h2

/-- **Convergence of alternating squashed-lattice sums** (Eqs. (2.34) and (3.5)):
for `0 < β`, `IsNonLiouville (β ^ 2)`, strip-holomorphic decaying `f`, and sequences `r s : ℕ → ℕ`
with `r k % 4 = 1`, `r k → ∞`, and `kacMomentumReal β (r k) (s k) → P₁` (which together with
`0 < β` also imply `s k → ∞` and eventually `0 < s k`), we have
`phiSum β P₂ f (-1) (r k) (s k) → phiMinusLimit β P₁ P₂ f`. -/
theorem phiMinus_tendsto {β : ℝ} (hβ : 0 < β) (hNL : IsNonLiouville (β ^ 2))
    (P₁ : ℝ) (P₂ : ℂ) (f : ℂ → ℂ) {δ C : ℝ} (hδ : 0 < δ)
    (hg : DifferentiableOn ℂ (fun z ↦ f (P₂ + z)) (Set.univ ×ℂ Set.Icc (-δ) δ))
    (hbound : ∀ t : ℝ, ∀ y ∈ Set.Icc (-δ) δ,
      ‖f (P₂ + (t : ℂ) + (y : ℂ) * Complex.I)‖ ≤ C / (1 + t ^ 2) ^ 2)
    {r s : ℕ → ℕ} (hr_mod : ∀ k, r k % 4 = 1) (hr_top : Tendsto r atTop atTop)
    (hP_lim : Tendsto (fun k ↦ kacMomentumReal β (r k) (s k)) atTop (𝓝 P₁)) :
    Tendsto (fun k ↦ phiSum β P₂ f (-1) (r k) (s k)) atTop
      (𝓝 (phiMinusLimit β (P₁ : ℂ) P₂ f)) := by
  let P_app : ℕ → ℝ := fun k ↦ kacMomentumReal β (r k) (s k)
  obtain ⟨Bf, hBf_sum, _, hBf_le⟩ := exists_summable_fourier_bound hβ hNL P₂ f hδ hg hbound hδ
  have hF_lim : Tendsto (fun k ↦ (β : ℂ) * ∑' n : ℤ, phiMinusFourierTerm β (P_app k : ℂ) P₂ f n)
      atTop (𝓝 ((β : ℂ) * ∑' n : ℤ, phiMinusFourierTerm β (P₁ : ℂ) P₂ f n)) := by
    refine tendsto_const_nhds.mul (tendsto_tsum_of_dominated_convergence hBf_sum (fun n ↦ ?_) ?_)
    · have hcos : Tendsto (fun k ↦
          Complex.cos (2 * Real.pi * (n : ℂ) * (β : ℂ) * (P_app k : ℂ))) atTop
          (𝓝 (Complex.cos (2 * Real.pi * (n : ℂ) * (β : ℂ) * (P₁ : ℂ)))) :=
        ((Complex.continuous_cos.comp (continuous_const.mul Complex.continuous_ofReal)).tendsto
          P₁).comp hP_lim
      exact (tendsto_const_nhds.mul (hcos.div_const _)).mul tendsto_const_nhds
    · exact .of_forall fun k n ↦ hBf_le (P_app k : ℂ) (by simp) n
  obtain ⟨M_P, hM_P⟩ := exists_seq_abs_le hP_lim
  obtain ⟨Bt, hBt_sum, hBt_nonneg, hBt_le⟩ := exists_summable_tail_bound hβ P₂ f hbound M_P
  let tailApprox : ℕ → ℕ × ℕ → ℂ := fun k p ↦
    if p.1 < r k then phiMinusTailTerm β (P_app k : ℂ) P₂ f p else 0
  have htail_bd : ∀ k p, ‖tailApprox k p‖ ≤ Bt p := fun k p ↦ by
    dsimp only [tailApprox]; split_ifs
    · rw [phiMinusTailTerm_def, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      exact hBt_le (P_app k : ℂ) (by simp [hδ.le]) (by simpa using hM_P k) p
    · simpa using hBt_nonneg p
  have htail_eq : ∀ k : ℕ,
      (∑ j : Fin (r k), ∑' m : ℕ, phiMinusTailTerm β (P_app k : ℂ) P₂ f (j, m)) =
        ∑' p : ℕ × ℕ, tailApprox k p := fun k ↦ by
    have hsum_k : Summable (tailApprox k) := hBt_sum.of_norm_bounded (htail_bd k)
    rw [hsum_k.tsum_prod' hsum_k.prod_factor]
    have hfib : (fun j : ℕ ↦ ∑' m : ℕ, tailApprox k (j, m)) = fun j : ℕ ↦
        if j < r k then ∑' m : ℕ, phiMinusTailTerm β (P_app k : ℂ) P₂ f (j, m) else 0 :=
      funext fun j ↦ by
        split_ifs with hj
        · exact tsum_congr fun m ↦ by dsimp only [tailApprox]; exact ite_eq_left_iff.mpr (by omega)
        · dsimp only [tailApprox]; simp [ite_eq_right_iff.mpr fun h ↦ absurd h hj]
    rw [hfib, tsum_eq_sum (s := Finset.range (r k)) fun j hj ↦
        ite_eq_right_iff.mpr fun h ↦ absurd (Finset.mem_range.mpr h) hj,
      Fin.sum_univ_eq_sum_range
        (fun j : ℕ ↦ ∑' m : ℕ, phiMinusTailTerm β (P_app k : ℂ) P₂ f (j, m))]
    exact Finset.sum_congr rfl fun j hj ↦
      (ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mp hj) h).symm
  have hcont_real : Continuous fun t : ℝ ↦ f (P₂ + (t : ℂ)) :=
    hg.continuousOn.comp_continuous Complex.continuous_ofReal fun t ↦ by
      simp [Complex.mem_reProdIm, hδ.le]
  have hT_lim : Tendsto (fun k ↦ ∑' p : ℕ × ℕ, tailApprox k p) atTop
      (𝓝 (∑' p : ℕ × ℕ, phiMinusTailTerm β (P₁ : ℂ) P₂ f p)) := by
    refine tendsto_tsum_of_dominated_convergence hBt_sum (fun p ↦ ?_) (.of_forall htail_bd)
    have h_ev : (fun k ↦ phiMinusTailTerm β (P_app k : ℂ) P₂ f p) =ᶠ[atTop]
        fun k ↦ tailApprox k p := by
      filter_upwards [hr_top.eventually_gt_atTop p.1] with k hk
      dsimp only [tailApprox]; exact (ite_eq_left_iff.mpr fun h ↦ absurd hk h).symm
    refine Tendsto.congr' h_ev ?_
    have hpm : ∀ sgn : ℝ, Tendsto (fun k ↦ f (P₂ + (sgn : ℂ) * (((p.1 : ℂ) + 1 / 2) * (β : ℂ) +
          ((p.2 : ℂ) + 1 / 2) * ((β⁻¹ : ℝ) : ℂ) - (P_app k : ℂ)))) atTop
        (𝓝 (f (P₂ + (sgn : ℂ) * (((p.1 : ℂ) + 1 / 2) * (β : ℂ) +
          ((p.2 : ℂ) + 1 / 2) * ((β⁻¹ : ℝ) : ℂ) - (P₁ : ℂ))))) := fun sgn ↦ by
      have heq (x : ℝ) : P₂ + (sgn : ℂ) * (((p.1 : ℂ) + 1 / 2) * (β : ℂ) +
          ((p.2 : ℂ) + 1 / 2) * ((β⁻¹ : ℝ) : ℂ) - (x : ℂ)) = P₂ +
          ((sgn * (((p.1 : ℝ) + 1 / 2) * β + ((p.2 : ℝ) + 1 / 2) * β⁻¹ - x) : ℝ) : ℂ) := by
        push_cast; ring
      simp_rw [heq]
      exact (hcont_real.tendsto _).comp (tendsto_const_nhds.mul (tendsto_const_nhds.sub hP_lim))
    have hf1 := hpm 1; simp only [Complex.ofReal_one, one_mul] at hf1
    have hf2 := hpm (-1)
    simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul, ← sub_eq_add_neg] at hf2
    exact tendsto_const_nhds.mul (hf1.add hf2)
  rw [phiMinusLimit_def]
  refine (hF_lim.sub hT_lim).congr fun k ↦ ?_
  rw [phiSum_alt_eq_series_sub_tail hβ hNL P₂ f hδ hg hbound (hr_mod k) (s k), htail_eq k]

/-- Existence of approximating sequences `(r, s)` with `r k % 4 = 1`, `0 < s k`, `r k → ∞`,
`s k → ∞`, and `kacMomentumReal β (r k) (s k) → P₁` for any `P₁ : ℝ` when `0 < β` and
`Irrational (β ^ 2)` (Eq. (2.34)), via
`dense_add_nat_smul_sub_nat_smul_of_irrational`. -/
theorem exists_kacApproximation_tendsto {β : ℝ} (hβ : 0 < β) (hirr : Irrational (β ^ 2))
    (P₁ : ℝ) :
    ∃ r s : ℕ → ℕ, (∀ k, r k % 4 = 1 ∧ 0 < s k) ∧
      Tendsto r atTop atTop ∧ Tendsto s atTop atTop ∧
      Tendsto (fun k ↦ kacMomentumReal β (r k) (s k)) atTop (𝓝 P₁) := by
  have hab : Irrational ((2 * β) / (β⁻¹ / 2)) := by
    rw [show (2 * β) / (β⁻¹ / 2) = ((4 : ℚ) : ℝ) * β ^ 2 by field_simp [hβ.ne']; norm_num]
    exact hirr.ratCast_mul (by norm_num : (4 : ℚ) ≠ 0)
  have hd : ∀ k : ℕ, ∃ m n : ℕ,
      |((β - β⁻¹) / 2 + (k : ℝ) * (2 * β) - (k : ℝ) * (β⁻¹ / 2)) +
        (m : ℝ) * (2 * β) - (n : ℝ) * (β⁻¹ / 2) - P₁| < 1 / ((k : ℝ) + 1) := fun k ↦ by
    have hd_k := dense_add_nat_smul_sub_nat_smul_of_irrational (by positivity) (by positivity) hab
      ((β - β⁻¹) / 2 + (k : ℝ) * (2 * β) - (k : ℝ) * (β⁻¹ / 2))
    obtain ⟨y, hy_ball, m, n, rfl⟩ :=
      Metric.dense_iff.mp hd_k P₁ (1 / ((k : ℝ) + 1)) (by positivity)
    rw [Metric.mem_ball, Real.dist_eq] at hy_ball
    exact ⟨m, n, hy_ball⟩
  choose m n hmn using hd
  refine ⟨fun k ↦ 4 * (k + m k) + 1, fun k ↦ k + n k + 1,
    fun k ↦ ⟨by dsimp only; omega, by dsimp only; omega⟩,
    tendsto_atTop_mono (fun k ↦ show k ≤ 4 * (k + m k) + 1 by omega) tendsto_id,
    tendsto_atTop_mono (fun k ↦ show k ≤ k + n k + 1 by omega) tendsto_id, ?_⟩
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
  refine ⟨K, fun k hk ↦ ?_⟩
  rw [Real.dist_eq, show kacMomentumReal β ((4 * (k + m k) + 1 : ℕ) : ℝ) ((k + n k + 1 : ℕ) : ℝ) =
      ((β - β⁻¹) / 2 + (k : ℝ) * (2 * β) - (k : ℝ) * (β⁻¹ / 2)) +
        (m k : ℝ) * (2 * β) - (n k : ℝ) * (β⁻¹ / 2) by rw [kacMomentumReal_def]; push_cast; ring]
  exact lt_of_lt_of_le (hmn k) ((one_div_le_one_div_of_le (by positivity)
    (by exact_mod_cast Nat.add_le_add_right hk 1)).trans hK.le)

/-! ### 6. Non-alternating limit `phiPlus_div_tendsto` and divergence (Eqs. (3.10), (4.3)) -/

/-- **Normalized non-alternating limit** (Eqs. (3.8)–(3.10) and (4.3)): for `0 < β`,
`IsNonLiouville (β ^ 2)`, strip-holomorphic decaying `f`, and sequences
`r s : ℕ → ℕ` with `r k % 4 = 1`, `r k → ∞`, and `kacMomentumReal β (r k) (s k) → P₁` (which
together with `0 < β` imply `s k → ∞` and eventually `0 < s k`), we have
`((r k : ℂ)⁻¹) * phiSum β P₂ f 1 (r k) (s k) → (β : ℂ) * ∫ P : ℝ, f ((P : ℂ) + P₂)`. -/
theorem phiPlus_div_tendsto {β : ℝ} (hβ : 0 < β) (hNL : IsNonLiouville (β ^ 2))
    (P₁ : ℝ) (P₂ : ℂ) (f : ℂ → ℂ) {δ C : ℝ} (hδ : 0 < δ)
    (hg : DifferentiableOn ℂ (fun z ↦ f (P₂ + z)) (Set.univ ×ℂ Set.Icc (-δ) δ))
    (hbound : ∀ t : ℝ, ∀ y ∈ Set.Icc (-δ) δ,
      ‖f (P₂ + (t : ℂ) + (y : ℂ) * Complex.I)‖ ≤ C / (1 + t ^ 2) ^ 2)
    {r s : ℕ → ℕ} (hr_mod : ∀ k, r k % 4 = 1) (hr_top : Tendsto r atTop atTop)
    (hP_lim : Tendsto (fun k ↦ kacMomentumReal β (r k) (s k)) atTop (𝓝 P₁)) :
    Tendsto (fun k ↦ ((r k : ℂ)⁻¹) * phiSum β P₂ f 1 (r k) (s k)) atTop
      (𝓝 ((β : ℂ) * ∫ P : ℝ, f ((P : ℂ) + P₂))) := by
  let P_app : ℕ → ℝ := fun k ↦ kacMomentumReal β (r k) (s k)
  let I_exp : ℤ → ℂ := fun n ↦ ∫ P : ℝ, f ((P : ℂ) + P₂) *
    Complex.exp (-2 * Real.pi * Complex.I * (β : ℂ) * (n : ℂ) * (P : ℂ))
  obtain ⟨D, m, _, hsin_bd⟩ := inv_abs_sin_pi_mul_le hNL
  let B_plus : ℤ → ℝ := fun n ↦
    if n = 0 then 0 else D * (Real.pi * max C 0) *
      ((1 + |(n : ℝ)|) ^ m * Real.exp (-(2 * Real.pi * β * δ) * |(n : ℝ)|))
  have hB_plus_sum : Summable B_plus :=
    ((summable_poly_mul_exp_neg (by positivity : 0 < 2 * Real.pi * β * δ) m).mul_left
      (D * (Real.pi * max C 0))).of_nonneg_of_le
      (fun n ↦ by dsimp only [B_plus]; split_ifs <;> positivity)
      (fun n ↦ by dsimp only [B_plus]; split_ifs <;> [positivity; exact le_rfl])
  obtain ⟨M_P, hM_P⟩ := exists_seq_abs_le hP_lim
  obtain ⟨Bt, hBt_sum, hBt_nonneg, hBt_le⟩ := exists_summable_tail_bound hβ P₂ f hbound M_P
  let M_err : ℝ := β * (∑' n : ℤ, B_plus n) + ∑' p : ℕ × ℕ, Bt p
  have hdecomp : ∀ k : ℕ,
      ‖((r k : ℂ)⁻¹) * phiSum β P₂ f 1 (r k) (s k) -
        (β : ℂ) * ∫ P : ℝ, f ((P : ℂ) + P₂)‖ ≤ (r k : ℝ)⁻¹ * M_err := fun k ↦ by
    have hrk_pos : 0 < r k := by have := hr_mod k; omega
    have hrk_ne : (r k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hrk_pos.ne'
    obtain ⟨hsum_tot, hprep⟩ :=
      phiSum_fourier_prep hβ P₂ f hδ hg hbound (Or.inl rfl) (hr_mod k) (s k)
    let g_k : ℤ → ℂ := fun n ↦ if n = 0 then (r k : ℂ) * I_exp 0 else (-1 : ℂ) ^ n *
      (Complex.sin (2 * Real.pi * (n : ℂ) * (β : ℂ) * (P_app k : ℂ)) /
        Complex.sin (Real.pi * (n : ℂ) * (β : ℂ) ^ 2)) * I_exp n
    have hgeom : ∀ n : ℤ, (-1 : ℂ) ^ n * (∑ j : Fin (r k), (1 : ℂ) ^ (j : ℕ) *
          Complex.exp (2 * Real.pi * Complex.I * (β : ℂ) * (n : ℂ) *
            (-(P_app k : ℂ) + (β : ℂ) * ((j : ℂ) + 1 / 2)))) * I_exp n = g_k n := fun n ↦ by
      simp_rw [one_pow, one_mul]
      rw [sum_exp_kacMomentum β n (r k) (s k) (fun hn ↦ by
        rw [show Real.pi * (n : ℂ) * (β : ℂ) ^ 2 = ((Real.pi * (n : ℝ) * β ^ 2 : ℝ) : ℂ) by
          push_cast; rfl, ← Complex.ofReal_sin, Complex.ofReal_ne_zero]
        exact sin_pi_mul_ne_zero_of_irrational hNL.irrational hn)]
      dsimp only [g_k, P_app]; split_ifs with hn
      · subst hn; rw [zpow_zero, one_mul]
      · rfl
    have hsum_gk : Summable g_k := hsum_tot.congr hgeom
    let g_nz : ℤ → ℂ := fun n ↦ if n = 0 then 0 else g_k n
    have hsum_0 : Summable fun n : ℤ ↦ if n = 0 then g_k 0 else 0 :=
      summable_of_ne_finset_zero (s := {0}) fun n hn ↦
        ite_eq_right_iff.mpr fun h0 ↦ absurd (by simpa using h0) hn
    have hsum_nz : Summable g_nz := (hsum_gk.sub hsum_0).congr fun n ↦ by
      dsimp only [g_nz]; split_ifs with hn <;> simp [hn]
    have hsplit_tsum : (∑' n : ℤ, g_k n) = (r k : ℂ) * I_exp 0 + ∑' n : ℤ, g_nz n := by
      have heq : g_k = fun n ↦ (if n = 0 then g_k 0 else 0) + g_nz n := funext fun n ↦ by
        dsimp only [g_nz]; by_cases hn : n = 0 <;> simp only [hn, ↓reduceIte, zero_add, add_zero]
      rw [heq, hsum_0.tsum_add hsum_nz,
        tsum_eq_single (0 : ℤ) (fun n hn ↦ ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hn)]
      simp only [↓reduceIte, g_k]
    rw [hprep, tsum_congr hgeom]
    let tail_fn : ℕ × ℕ → ℂ := fun p ↦
      f (P₂ + (((p.1 : ℂ) + 1 / 2) * (β : ℂ) +
          ((p.2 : ℂ) + 1 / 2) * ((β⁻¹ : ℝ) : ℂ) - (P_app k : ℂ))) +
      f (P₂ - (((p.1 : ℂ) + 1 / 2) * (β : ℂ) +
          ((p.2 : ℂ) + 1 / 2) * ((β⁻¹ : ℝ) : ℂ) - (P_app k : ℂ)))
    let tail_k : ℂ := ∑ j : Fin (r k), (1 : ℂ) ^ (j : ℕ) * ∑' m : ℕ, tail_fn (j, m)
    have herr_eq : ((r k : ℂ)⁻¹) * ((β : ℂ) * ∑' n : ℤ, g_k n - tail_k) -
          (β : ℂ) * ∫ P : ℝ, f ((P : ℂ) + P₂) =
        ((r k : ℂ)⁻¹) * ((β : ℂ) * ∑' n : ℤ, g_nz n - tail_k) := by
      rw [hsplit_tsum, show I_exp 0 = ∫ P : ℝ, f ((P : ℂ) + P₂) by simp [I_exp]]
      field_simp [hrk_ne]; ring
    change ‖((r k : ℂ)⁻¹) * ((β : ℂ) * ∑' n : ℤ, g_k n - tail_k) -
        (β : ℂ) * ∫ P : ℝ, f ((P : ℂ) + P₂)‖ ≤ (r k : ℝ)⁻¹ * M_err
    rw [herr_eq, norm_mul, norm_inv, Complex.norm_natCast]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hnz_le : ‖∑' n : ℤ, g_nz n‖ ≤ ∑' n : ℤ, B_plus n := by
      refine (norm_tsum_le_tsum_norm hsum_nz.norm).trans
        (hsum_nz.norm.tsum_le_tsum (fun n ↦ ?_) hB_plus_sum)
      dsimp only [g_nz, g_k, B_plus]; split_ifs with hn
      · simp
      · have hsin_num : ‖Complex.sin (2 * Real.pi * (n : ℂ) * (β : ℂ) * (P_app k : ℂ))‖ ≤ 1 := by
          rw [show 2 * Real.pi * (n : ℂ) * (β : ℂ) * (P_app k : ℂ) =
              ((2 * Real.pi * (n : ℝ) * β * P_app k : ℝ) : ℂ) by push_cast; rfl,
            ← Complex.ofReal_sin, Complex.norm_real, Real.norm_eq_abs]
          exact Real.abs_sin_le_one _
        have hsin_den : ‖Complex.sin (Real.pi * (n : ℂ) * (β : ℂ) ^ 2)‖⁻¹ ≤
            D * (1 + |(n : ℝ)|) ^ m := by
          rw [show Real.pi * (n : ℂ) * (β : ℂ) ^ 2 = ((Real.pi * (n : ℝ) * β ^ 2 : ℝ) : ℂ) by
              push_cast; rfl, ← Complex.ofReal_sin, Complex.norm_real, Real.norm_eq_abs]
          exact hsin_bd n hn
        have hint_bd := norm_integral_mul_exp_le β P₂ f hδ hg hbound n
        rw [abs_of_pos hβ] at hint_bd
        rw [norm_mul, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, norm_div,
          div_eq_mul_inv, mul_comm ‖Complex.sin _‖]
        calc ‖Complex.sin (Real.pi * (n : ℂ) * (β : ℂ) ^ 2)‖⁻¹ *
              ‖Complex.sin (2 * Real.pi * (n : ℂ) * (β : ℂ) * (P_app k : ℂ))‖ * ‖I_exp n‖
            ≤ ((D * (1 + |(n : ℝ)|) ^ m) * 1) *
              (Real.pi * max C 0 * Real.exp (-2 * Real.pi * β * δ * |(n : ℝ)|)) := by gcongr
          _ = D * (Real.pi * max C 0) *
              ((1 + |(n : ℝ)|) ^ m * Real.exp (-(2 * Real.pi * β * δ) * |(n : ℝ)|)) := by ring_nf
    have htail_le : ‖tail_k‖ ≤ ∑' p : ℕ × ℕ, Bt p := by
      have htail_k_eq : tail_k = ∑ j : Fin (r k), ∑' m : ℕ, tail_fn (j, m) := by
        dsimp only [tail_k]; exact Finset.sum_congr rfl fun j _ ↦ by rw [one_pow, one_mul]
      rw [htail_k_eq]
      exact sum_fin_tsum_norm_le hBt_sum hBt_nonneg
        (fun p ↦ hBt_le (P_app k : ℂ) (by simp [hδ.le]) (by simpa using hM_P k) p) (r k)
    calc ‖(β : ℂ) * ∑' n : ℤ, g_nz n - tail_k‖
        ≤ ‖(β : ℂ) * ∑' n : ℤ, g_nz n‖ + ‖tail_k‖ := norm_sub_le _ _
      _ = β * ‖∑' n : ℤ, g_nz n‖ + ‖tail_k‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hβ.le]
      _ ≤ M_err := by dsimp only [M_err]; gcongr
  have hlim_err : Tendsto (fun k ↦ (r k : ℝ)⁻¹ * M_err) atTop (𝓝 0) := by
    have hinv : Tendsto (fun k ↦ (r k : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hr_top)
    simpa only [zero_mul] using hinv.mul_const M_err
  exact tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero (fun _ ↦ norm_nonneg _) hdecomp hlim_err)

/-- **Divergence of non-alternating squashed-lattice sums** (Eqs. (3.9)–(3.10)): whenever
`∫ P : ℝ, f ((P : ℂ) + P₂) ≠ 0`, `‖phiSum β P₂ f 1 (r k) (s k)‖ → ∞`. -/
theorem phiPlus_norm_tendsto_atTop {β : ℝ} (hβ : 0 < β) (hNL : IsNonLiouville (β ^ 2))
    (P₁ : ℝ) (P₂ : ℂ) (f : ℂ → ℂ) {δ C : ℝ} (hδ : 0 < δ)
    (hg : DifferentiableOn ℂ (fun z ↦ f (P₂ + z)) (Set.univ ×ℂ Set.Icc (-δ) δ))
    (hbound : ∀ t : ℝ, ∀ y ∈ Set.Icc (-δ) δ,
      ‖f (P₂ + (t : ℂ) + (y : ℂ) * Complex.I)‖ ≤ C / (1 + t ^ 2) ^ 2)
    (hint_ne : ∫ P : ℝ, f ((P : ℂ) + P₂) ≠ 0)
    {r s : ℕ → ℕ} (hr_mod : ∀ k, r k % 4 = 1) (hr_top : Tendsto r atTop atTop)
    (hP_lim : Tendsto (fun k ↦ kacMomentumReal β (r k) (s k)) atTop (𝓝 P₁)) :
    Tendsto (fun k ↦ ‖phiSum β P₂ f 1 (r k) (s k)‖) atTop atTop := by
  have hdiv := phiPlus_div_tendsto hβ hNL P₁ P₂ f hδ hg hbound hr_mod hr_top hP_lim
  have hnorm_div : Tendsto (fun k ↦ (r k : ℝ)⁻¹ * ‖phiSum β P₂ f 1 (r k) (s k)‖) atTop
      (𝓝 ‖(β : ℂ) * ∫ P : ℝ, f ((P : ℂ) + P₂)‖) :=
    hdiv.norm.congr fun k ↦ by rw [norm_mul, norm_inv, Complex.norm_natCast]
  have hlim_pos : 0 < ‖(β : ℂ) * ∫ P : ℝ, f ((P : ℂ) + P₂)‖ :=
    norm_pos_iff.mpr (mul_ne_zero (Complex.ofReal_ne_zero.mpr hβ.ne') hint_ne)
  refine ((tendsto_natCast_atTop_atTop.comp hr_top).atTop_mul_pos hlim_pos hnorm_div).congr' ?_
  filter_upwards [hr_top.eventually_ge_atTop 1] with k hk
  dsimp only [Function.comp_def]
  have hrk : (r k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hrk]

end Papers.arxiv_1909_10784
