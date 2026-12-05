module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prashantkumar Patel, "Some Approximation
   Properties of New Families of Positive Linear Operators", arXiv:1904.08635v1,
   https://arxiv.org/abs/1904.08635v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1904_08635.JainNormalization

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# One-Step Recurrence and Basis-Weight Normalization

Proves the one-step recurrence `S(r + 1, α, β) = α * S(r, α, β) + β * S(r + 1, α + β, β)`
(Eq. `(2.2)`) and the basis-weight normalization `(1 - β) * S(0, α, β) = 1` /
`∑' k, patelWeight β α k = 1` (Eq. `(1.5)`) for `0 ≤ α` and `0 ≤ β < 1` from Sections 1–2 of
Prashantkumar Patel, *Some Approximation Properties of New Families of Positive Linear Operators*
(`arXiv:1904.08635v1`, *FILOMAT*).

## Main declarations
- `Papers.arxiv_1904_08635.abelPowerSum_step`.
- `Papers.arxiv_1904_08635.abelPowerSum_zero_eq_inv_one_sub`.
- `Papers.arxiv_1904_08635.tsum_patelWeight_eq_one`.

## Source correspondence
- `Family_of_New_Positive_Linear_Operators_for_arxis.tex`:
  Equations `(1.5)` and `(2.2)`.

## Formalization notes
- Equations `(1.5)`–`(1.6)` state `|β| < 1`, which diverges for `-1 < β ≤ -W(1 / e)`;
  see `SharpAbelDomain.lean` and `README.md` (`## Formalization Notes`, Note 5) for the
  `β = -1 / 2` counterexample and the extension of `(1.5)` and `(2.2)` to `|β| < 1`,
  `|β| e^{1 - β} < 1`.
-/

@[expose] public section

open Filter Set Topology

namespace Papers.arxiv_1904_08635

/-- One-step recurrence `(2.2)`:
`S(r + 1, α, β) = α * S(r, α, β) + β * S(r + 1, α + β, β)` for `0 ≤ β < 1`. -/
theorem abelPowerSum_step (r : ℕ) (α : ℝ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    abelPowerSum (r + 1) α β =
      α * abelPowerSum r α β + β * abelPowerSum (r + 1) (α + β) β := by
  let f : ℕ → ℝ := fun k ↦
    ((α + β * (k : ℝ)) ^ (k + r) / (k.factorial : ℝ)) * Real.exp (-(α + β * (k : ℝ)))
  let g : ℕ → ℝ := fun k ↦
    β * (k : ℝ) * f k
  have hf : Summable f := summable_abelPowerSum r α hβ0 hβ1
  have hg : Summable g := by
    have hsum1 := summable_abelPowerSum (r + 1) α hβ0 hβ1
    have hdiff : (fun k : ℕ ↦
        ((α + β * (k : ℝ)) ^ (k + (r + 1)) / (k.factorial : ℝ)) * Real.exp (-(α + β * (k : ℝ))) -
          α * f k) = g := by
      ext k; dsimp [f, g]
      rw [show k + (r + 1) = (k + r) + 1 by omega, pow_succ]
      ring
    rw [← hdiff]
    exact hsum1.sub (hf.mul_left α)
  have hsplit : abelPowerSum (r + 1) α β = α * abelPowerSum r α β + ∑' k : ℕ, g k := by
    rw [abelPowerSum_def, abelPowerSum_def, ← Summable.tsum_mul_left _ hf,
      ← Summable.tsum_add (hf.mul_left α) hg]
    congr 1; ext k; dsimp [f, g]
    rw [show k + (r + 1) = (k + r) + 1 by omega, pow_succ]
    ring
  have hshift : ∑' k : ℕ, g k = β * abelPowerSum (r + 1) (α + β) β := by
    rw [hg.tsum_eq_zero_add]
    have hg0 : g 0 = 0 := by dsimp [g]; simp
    rw [hg0, zero_add, abelPowerSum_def,
      ← Summable.tsum_mul_left _ (summable_abelPowerSum (r + 1) (α + β) hβ0 hβ1)]
    congr 1; ext k; dsimp [g, f]
    have hfact : (((k + 1).factorial : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_succ k
    have hk_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [hfact, show α + β * ((k + 1 : ℕ) : ℝ) = (α + β) + β * (k : ℝ) by push_cast; ring,
      show k + 1 + r = k + (r + 1) by omega]
    field_simp [hk_ne]
  rw [hsplit, hshift]

/-- Exact evaluation of `S(0, α, β)` (Eq. `(1.5)`):
`S(0, α, β) = (1 - β)⁻¹` for `0 ≤ α` and `0 ≤ β < 1`. -/
theorem abelPowerSum_zero_eq_inv_one_sub {α β : ℝ} (hα : 0 ≤ α) (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    abelPowerSum 0 α β = (1 - β)⁻¹ := by
  have hrel : ∀ γ : ℝ, 0 ≤ γ → abelPowerSum 0 γ β - β * abelPowerSum 0 (γ + β) β = 1 := by
    intro γ hγ
    have hsum0 := summable_abelPowerSum 0 γ hβ0 hβ1
    rw [abelPowerSum_def, hsum0.tsum_eq_zero_add]
    have hterm0 : ((γ + β * (0 : ℕ)) ^ (0 + 0) / ((0 : ℕ).factorial : ℝ)) *
        Real.exp (-(γ + β * (0 : ℕ))) = Real.exp (-γ) := by simp
    rw [hterm0]
    have hjain := jain_weight_sum_eq_one hγ hβ0 hβ1
    let u₁ : ℕ → ℝ := fun m ↦
      (γ * (γ + β * ((m + 1 : ℕ) : ℝ)) ^ m / ((m + 1).factorial : ℝ)) *
        Real.exp (-(γ + β * ((m + 1 : ℕ) : ℝ)))
    let u₂ : ℕ → ℝ := fun m ↦
      β * (((γ + β) + β * (m : ℝ)) ^ (m + 0) / (m.factorial : ℝ)) *
        Real.exp (-((γ + β) + β * (m : ℝ)))
    have hu₂ : Summable u₂ := by
      have hs := (summable_abelPowerSum 0 (γ + β) hβ0 hβ1).mul_left β
      refine hs.congr fun m ↦ ?_
      dsimp [u₂]; ring
    have hu₁ : Summable u₁ := by
      have hshift_sum : Summable fun m : ℕ ↦
          ((γ + β * ((m + 1 : ℕ) : ℝ)) ^ (m + 1 + 0) / ((m + 1).factorial : ℝ)) *
            Real.exp (-(γ + β * ((m + 1 : ℕ) : ℝ))) :=
        (summable_nat_add_iff 1).mpr hsum0
      have hdiff : (fun m : ℕ ↦
          ((γ + β * ((m + 1 : ℕ) : ℝ)) ^ (m + 1 + 0) / ((m + 1).factorial : ℝ)) *
            Real.exp (-(γ + β * ((m + 1 : ℕ) : ℝ))) - u₂ m) = u₁ := by
        ext m; dsimp [u₁, u₂]
        have hfact : (((m + 1).factorial : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
          exact_mod_cast Nat.factorial_succ m
        have hm_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        rw [hfact, show γ + β * ((m + 1 : ℕ) : ℝ) = (γ + β) + β * (m : ℝ) by push_cast; ring,
          pow_succ]
        field_simp [hm_ne]; push_cast; ring
      rw [← hdiff]
      exact hshift_sum.sub hu₂
    have hsplit : (∑' m : ℕ,
        ((γ + β * ((m + 1 : ℕ) : ℝ)) ^ (m + 1 + 0) / ((m + 1).factorial : ℝ)) *
          Real.exp (-(γ + β * ((m + 1 : ℕ) : ℝ)))) =
        (∑' m : ℕ, u₁ m) + (∑' m : ℕ, u₂ m) := by
      rw [← Summable.tsum_add hu₁ hu₂]
      congr 1; ext m; dsimp [u₁, u₂]
      have hfact : (((m + 1).factorial : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
        exact_mod_cast Nat.factorial_succ m
      have hm_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      rw [hfact, show γ + β * ((m + 1 : ℕ) : ℝ) = (γ + β) + β * (m : ℝ) by push_cast; ring,
        pow_succ]
      field_simp [hm_ne]; push_cast; ring
    rw [hsplit, ← add_assoc, hjain]
    have hu₂_eq : ∑' m : ℕ, u₂ m = β * abelPowerSum 0 (γ + β) β := by
      rw [abelPowerSum_def, ← Summable.tsum_mul_left _ (summable_abelPowerSum 0 (γ + β) hβ0 hβ1)]
      congr 1; ext m; dsimp [u₂]; ring
    rw [hu₂_eq, add_sub_cancel_right]
  have hunif : ∃ C : ℝ, ∀ γ : ℝ, 0 ≤ γ → abelPowerSum 0 γ β ≤ C := by
    let ρ : ℝ := (1 + β) / 2
    have hρ0 : 0 ≤ ρ := by dsimp [ρ]; positivity
    have hρ1 : ρ < 1 := by dsimp [ρ]; linarith
    have htail_sum :
        Summable fun k : ℕ ↦ ((k : ℝ) ^ k / (k.factorial : ℝ)) * (ρ * Real.exp (-ρ)) ^ k := by
      have h0 := summable_abelPowerSum 0 0 hρ0 hρ1
      refine h0.congr fun k ↦ ?_
      rw [zero_add, mul_pow, mul_pow, ← Real.exp_nat_mul]; ring
    refine ⟨1 + 4 / (1 - β) +
      ∑' k : ℕ, ((k : ℝ) ^ k / (k.factorial : ℝ)) * (ρ * Real.exp (-ρ)) ^ k, fun γ hγ ↦ ?_⟩
    let K : ℕ := Nat.ceil (2 * γ / (1 - β)) + 1
    have hsum0 := summable_abelPowerSum 0 γ hβ0 hβ1
    rw [abelPowerSum_def, ← hsum0.sum_add_tsum_nat_add K]
    have htail_le :
        (∑' m : ℕ,
          ((γ + β * ((m + K : ℕ) : ℝ)) ^ (m + K + 0) / ((m + K).factorial : ℝ)) *
            Real.exp (-(γ + β * ((m + K : ℕ) : ℝ)))) ≤
          ∑' k : ℕ, ((k : ℝ) ^ k / (k.factorial : ℝ)) * (ρ * Real.exp (-ρ)) ^ k := by
      have h1 := (summable_nat_add_iff K).mpr hsum0
      have h2 := (summable_nat_add_iff K).mpr htail_sum
      have hts := h1.tsum_le_tsum (fun m ↦ ?_) h2
      · rw [← htail_sum.sum_add_tsum_nat_add K]
        exact hts.trans (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ by positivity))
      · let k : ℕ := m + K
        have hk_gt : 2 * γ / (1 - β) < (k : ℝ) := by
          have hceil : 2 * γ / (1 - β) ≤ (Nat.ceil (2 * γ / (1 - β)) : ℝ) := Nat.le_ceil _
          have hlt : (Nat.ceil (2 * γ / (1 - β)) : ℝ) < (k : ℝ) := by
            exact_mod_cast (by dsimp [k, K]; omega : Nat.ceil (2 * γ / (1 - β)) < m + K)
          exact hceil.trans_lt hlt
        have hγ_le : γ ≤ ((1 - β) / 2) * (k : ℝ) := by
          have hmul := (div_lt_iff₀ (sub_pos.mpr hβ1)).mp hk_gt
          linarith
        have harg_le : γ + β * (k : ℝ) ≤ ρ * (k : ℝ) := by dsimp [ρ]; linarith
        have hρk_le : ρ * (k : ℝ) ≤ (k : ℝ) :=
          mul_le_of_le_one_left (Nat.cast_nonneg k) hρ1.le
        have hmono := pow_mul_exp_neg_monoOn k
          ⟨by positivity, harg_le.trans hρk_le⟩ ⟨by positivity, hρk_le⟩ harg_le
        rw [add_zero]
        calc
          ((γ + β * (k : ℝ)) ^ k / (k.factorial : ℝ)) * Real.exp (-(γ + β * (k : ℝ)))
            = ((γ + β * (k : ℝ)) ^ k * Real.exp (-(γ + β * (k : ℝ)))) / (k.factorial : ℝ) := by
                ring
          _ ≤ ((ρ * (k : ℝ)) ^ k * Real.exp (-(ρ * (k : ℝ)))) / (k.factorial : ℝ) :=
              div_le_div_of_nonneg_right hmono (by positivity)
          _ = ((k : ℝ) ^ k / (k.factorial : ℝ)) * (ρ * Real.exp (-ρ)) ^ k := by
              rw [mul_pow, mul_pow, ← Real.exp_nat_mul]; ring
    have hpref_le :
        (∑ k ∈ Finset.range K,
          ((γ + β * (k : ℝ)) ^ (k + 0) / (k.factorial : ℝ)) * Real.exp (-(γ + β * (k : ℝ)))) ≤
          1 + 4 / (1 - β) := by
      have hK_pos : 1 ≤ K := by dsimp [K]; omega
      rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hK_pos]
      have h0_le :
          ((γ + β * (0 : ℕ)) ^ (0 + 0) / ((0 : ℕ).factorial : ℝ)) *
            Real.exp (-(γ + β * (0 : ℕ))) ≤ 1 := by
        simp [Real.exp_le_one_iff, hγ]
      refine add_le_add h0_le ?_
      have hterm_le_one : ∀ k : ℕ,
          ((γ + β * (k : ℝ)) ^ (k + 0) / (k.factorial : ℝ)) *
            Real.exp (-(γ + β * (k : ℝ))) ≤ 1 := by
        intro k
        have hx : 0 ≤ γ + β * (k : ℝ) := by positivity
        have hpow_le : (γ + β * (k : ℝ)) ^ k / (k.factorial : ℝ) ≤ Real.exp (γ + β * (k : ℝ)) := by
          have hsum := Real.sum_le_exp_of_nonneg hx (k + 1)
          have hmem : k ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.lt_succ_self k)
          exact (Finset.single_le_sum (fun i _ ↦ by positivity) hmem).trans hsum
        rw [add_zero, Real.exp_neg]
        calc
          ((γ + β * (k : ℝ)) ^ k / (k.factorial : ℝ)) * (Real.exp (γ + β * (k : ℝ)))⁻¹
            ≤ Real.exp (γ + β * (k : ℝ)) * (Real.exp (γ + β * (k : ℝ)))⁻¹ :=
              mul_le_mul_of_nonneg_right hpow_le (inv_nonneg.mpr (Real.exp_pos _).le)
          _ = 1 := mul_inv_cancel₀ (Real.exp_pos _).ne'
      by_cases hγ_small : γ < 1 - β
      · have hK_le3 : K ≤ 3 := by
          have hceil_le2 : Nat.ceil (2 * γ / (1 - β)) ≤ 2 := by
            rw [Nat.ceil_le]
            have h1 : 2 * γ / (1 - β) < 2 := by
              rw [div_lt_iff₀ (sub_pos.mpr hβ1)]; linarith
            exact h1.le
          dsimp [K]; omega
        calc
          (∑ k ∈ Finset.Ico 1 K,
            ((γ + β * (k : ℝ)) ^ (k + 0) / (k.factorial : ℝ)) *
              Real.exp (-(γ + β * (k : ℝ))))
            ≤ ∑ _k ∈ Finset.Ico 1 K, (1 : ℝ) :=
              Finset.sum_le_sum fun k _ ↦ hterm_le_one k
          _ = ((K - 1 : ℕ) : ℝ) := by simp
          _ ≤ 2 := by exact_mod_cast (by omega : K - 1 ≤ 2)
          _ ≤ 4 / (1 - β) := by
              rw [le_div_iff₀ (sub_pos.mpr hβ1)]; nlinarith
      · push Not at hγ_small
        have hγ_pos : 0 < γ := (sub_pos.mpr hβ1).trans_le hγ_small
        have hjain := jain_weight_sum_eq_one hγ hβ0 hβ1
        have hsum_j : Summable fun m : ℕ ↦
            (γ * (γ + β * ((m + 1 : ℕ) : ℝ)) ^ m / ((m + 1).factorial : ℝ)) *
              Real.exp (-(γ + β * ((m + 1 : ℕ) : ℝ))) := by
          have hs := ((summable_nat_add_iff 1).mpr hsum0).mul_left (γ / (1 - β))
          refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_) hs
          have h1β : 0 < 1 - β := sub_pos.mpr hβ1
          have hlow : 1 - β ≤ γ + β * ((m + 1 : ℕ) : ℝ) := by
            have : 0 ≤ β * ((m + 1 : ℕ) : ℝ) := by positivity
            linarith
          have hnonneg_t :
              0 ≤ ((γ + β * ((m + 1 : ℕ) : ℝ)) ^ m / (((m + 1).factorial : ℕ) : ℝ)) *
                Real.exp (-(γ + β * ((m + 1 : ℕ) : ℝ))) := by positivity
          calc
            (γ * (γ + β * ((m + 1 : ℕ) : ℝ)) ^ m / (((m + 1).factorial : ℕ) : ℝ)) *
                Real.exp (-(γ + β * ((m + 1 : ℕ) : ℝ)))
              = (γ / (1 - β)) * ((1 - β) *
                  (((γ + β * ((m + 1 : ℕ) : ℝ)) ^ m / (((m + 1).factorial : ℕ) : ℝ)) *
                    Real.exp (-(γ + β * ((m + 1 : ℕ) : ℝ))))) := by
                  field_simp [h1β.ne']
            _ ≤ (γ / (1 - β)) * ((γ + β * ((m + 1 : ℕ) : ℝ)) *
                  (((γ + β * ((m + 1 : ℕ) : ℝ)) ^ m / (((m + 1).factorial : ℕ) : ℝ)) *
                    Real.exp (-(γ + β * ((m + 1 : ℕ) : ℝ))))) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_right hlow hnonneg_t) (by positivity)
            _ = (γ / (1 - β)) *
                  (((γ + β * ((m + 1 : ℕ) : ℝ)) ^ (m + 1 + 0) / (((m + 1).factorial : ℕ) : ℝ)) *
                    Real.exp (-(γ + β * ((m + 1 : ℕ) : ℝ)))) := by
                  rw [add_zero, pow_succ']; ring
        have hpart_le :
            (∑ m ∈ Finset.range (K - 1),
              (γ * (γ + β * ((m + 1 : ℕ) : ℝ)) ^ m / ((m + 1).factorial : ℝ)) *
                Real.exp (-(γ + β * ((m + 1 : ℕ) : ℝ)))) ≤ 1 := by
          have h1 := hsum_j.sum_le_tsum (Finset.range (K - 1)) fun m _ ↦ by positivity
          linarith [Real.exp_pos (-γ)]
        calc
          (∑ k ∈ Finset.Ico 1 K,
            ((γ + β * (k : ℝ)) ^ (k + 0) / (k.factorial : ℝ)) *
              Real.exp (-(γ + β * (k : ℝ))))
            ≤ ∑ k ∈ Finset.Ico 1 K,
                (4 / (1 - β)) *
                  ((γ * (γ + β * (k : ℝ)) ^ (k - 1) / (k.factorial : ℝ)) *
                    Real.exp (-(γ + β * (k : ℝ)))) := by
              refine Finset.sum_le_sum fun k hk ↦ ?_
              simp only [Finset.mem_Ico] at hk
              obtain ⟨m, hkm⟩ : ∃ m, k = m + 1 := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
              subst hkm
              simp only [Nat.add_sub_cancel, add_zero]
              have hm_lt : (m : ℝ) < 2 * γ / (1 - β) := by
                have hlt : m < Nat.ceil (2 * γ / (1 - β)) := by dsimp [K] at hk; omega
                exact Nat.lt_ceil.mp hlt
              have hratio_le : γ + β * ((m + 1 : ℕ) : ℝ) ≤ (4 / (1 - β)) * γ := by
                have hm_mul : (1 - β) * (m : ℝ) ≤ 2 * γ :=
                  ((lt_div_iff₀' (sub_pos.mpr hβ1)).mp hm_lt).le
                rw [div_mul_eq_mul_div, le_div_iff₀' (sub_pos.mpr hβ1)]
                push_cast
                nlinarith
              have hnonneg_rest :
                  0 ≤ ((γ + β * ((m + 1 : ℕ) : ℝ)) ^ m / (((m + 1).factorial : ℕ) : ℝ)) *
                    Real.exp (-(γ + β * ((m + 1 : ℕ) : ℝ))) := by positivity
              calc
                ((γ + β * ((m + 1 : ℕ) : ℝ)) ^ (m + 1) / (((m + 1).factorial : ℕ) : ℝ)) *
                    Real.exp (-(γ + β * ((m + 1 : ℕ) : ℝ)))
                  = (γ + β * ((m + 1 : ℕ) : ℝ)) *
                      (((γ + β * ((m + 1 : ℕ) : ℝ)) ^ m / (((m + 1).factorial : ℕ) : ℝ)) *
                        Real.exp (-(γ + β * ((m + 1 : ℕ) : ℝ)))) := by
                      rw [pow_succ']; ring
                _ ≤ ((4 / (1 - β)) * γ) *
                      (((γ + β * ((m + 1 : ℕ) : ℝ)) ^ m / (((m + 1).factorial : ℕ) : ℝ)) *
                        Real.exp (-(γ + β * ((m + 1 : ℕ) : ℝ)))) :=
                    mul_le_mul_of_nonneg_right hratio_le hnonneg_rest
                _ = (4 / (1 - β)) *
                      ((γ * (γ + β * ((m + 1 : ℕ) : ℝ)) ^ m /
                        (((m + 1).factorial : ℕ) : ℝ)) *
                        Real.exp (-(γ + β * ((m + 1 : ℕ) : ℝ)))) := by ring
          _ = (4 / (1 - β)) *
                ∑ m ∈ Finset.range (K - 1),
                  (γ * (γ + β * ((m + 1 : ℕ) : ℝ)) ^ m / ((m + 1).factorial : ℝ)) *
                    Real.exp (-(γ + β * ((m + 1 : ℕ) : ℝ))) := by
              rw [← Finset.mul_sum]
              congr 1
              refine Finset.sum_bij (fun k _ ↦ k - 1) ?_ ?_ ?_ ?_
              · intro k hk; simp only [Finset.mem_Ico] at hk; simp only [Finset.mem_range]; omega
              · intro a ha b hb hab; simp only [Finset.mem_Ico] at ha hb; omega
              · intro m hm; simp only [Finset.mem_range] at hm
                refine ⟨m + 1, ?_, by omega⟩; simp only [Finset.mem_Ico]; omega
              · intro k hk
                simp only [Finset.mem_Ico] at hk
                obtain ⟨m, hkm⟩ : ∃ m, k = m + 1 := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
                subst hkm
                simp only [Nat.add_sub_cancel]
          _ ≤ (4 / (1 - β)) * 1 :=
              mul_le_mul_of_nonneg_left hpart_le
                (div_nonneg (by norm_num) (sub_nonneg.mpr hβ1.le))
          _ = 4 / (1 - β) := mul_one _
    linarith
  obtain ⟨C, hC⟩ := hunif
  have hiter : ∀ N : ℕ,
      abelPowerSum 0 α β =
        (∑ j ∈ Finset.range N, β ^ j) + β ^ N * abelPowerSum 0 (α + (N : ℝ) * β) β := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      have hstep := hrel (α + (N : ℝ) * β) (by positivity)
      have harg : α + (N : ℝ) * β + β = α + ((N + 1 : ℕ) : ℝ) * β := by push_cast; ring
      rw [harg] at hstep
      have hsub : abelPowerSum 0 (α + (N : ℝ) * β) β =
          1 + β * abelPowerSum 0 (α + ((N + 1 : ℕ) : ℝ) * β) β := by linarith
      rw [hsub, pow_succ']
      ring
  have hlim_geom : Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range N, β ^ j) atTop (𝓝 ((1 - β)⁻¹)) :=
    hasSum_geometric_of_lt_one hβ0 hβ1 |>.tendsto_sum_nat
  have hlim_rem : Tendsto (fun N : ℕ ↦ β ^ N * abelPowerSum 0 (α + (N : ℝ) * β) β) atTop (𝓝 0) := by
    have hmaj : Tendsto (fun N : ℕ ↦ β ^ N * max 0 C) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hβ0 hβ1).mul_const (max 0 C)
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) hmaj
    rw [Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (pow_nonneg hβ0 N) (abelPowerSum_nonneg 0 (by positivity) hβ0))]
    exact mul_le_mul_of_nonneg_left
      ((hC _ (by positivity)).trans (le_max_right 0 C)) (pow_nonneg hβ0 N)
  have hlim_all := hlim_geom.add hlim_rem
  rw [add_zero] at hlim_all
  have hlim_eq : Tendsto (fun N : ℕ ↦
      (∑ j ∈ Finset.range N, β ^ j) + β ^ N * abelPowerSum 0 (α + (N : ℝ) * β) β)
      atTop (𝓝 (abelPowerSum 0 α β)) := by
    simp_rw [← hiter]; exact tendsto_const_nhds
  exact tendsto_nhds_unique hlim_eq hlim_all

/-- Normalization of the basis weights (Eq. `(1.5)`):
`∑' k : ℕ, patelWeight β α k = 1` for all `0 ≤ α` and `0 ≤ β < 1`. -/
theorem tsum_patelWeight_eq_one {α β : ℝ} (hα : 0 ≤ α) (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    ∑' k : ℕ, patelWeight β α k = 1 := by
  have hsum := summable_abelPowerSum 0 α hβ0 hβ1
  have hrew : ∑' k : ℕ, patelWeight β α k = (1 - β) * abelPowerSum 0 α β := by
    rw [abelPowerSum_def, ← Summable.tsum_mul_left _ hsum]
    congr 1; ext k; rw [patelWeight_def]; ring
  rw [hrew, abelPowerSum_zero_eq_inv_one_sub hα hβ0 hβ1]
  exact mul_inv_cancel₀ (sub_ne_zero.mpr hβ1.ne')

end Papers.arxiv_1904_08635
