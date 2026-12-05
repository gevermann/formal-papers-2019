module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prashantkumar Patel, "Some Approximation
   Properties of New Families of Positive Linear Operators", arXiv:1904.08635v1,
   https://arxiv.org/abs/1904.08635v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1904_08635.AbelNormalization

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Iterated Abel Sum Recurrence and Closed Forms for `S(1)` through `S(4)`

Proves the polynomial growth bound on `S(r, γ, β)`, the iterated sum identity
`S(r + 1, α, β) = ∑' k, β ^ k * (α + k * β) * S(r, α + k * β, β)` (Lemma 1 of Section 2), and
the explicit rational closed forms for `S(1, α, β)` through `S(4, α, β)` (Eqs. `(2.3)`–`(2.6)`)
in Section 2 of Prashantkumar Patel, *Some Approximation Properties of New Families of Positive
Linear Operators* (`arXiv:1904.08635v1`, *FILOMAT*).

## Main declarations
- `Papers.arxiv_1904_08635.abelPowerSum_le_poly`,
  `Papers.arxiv_1904_08635.abelPowerSum_eq_tsum` (Lemma 1).
- `Papers.arxiv_1904_08635.abelPowerSum_one`, `Papers.arxiv_1904_08635.abelPowerSum_two`,
  `Papers.arxiv_1904_08635.abelPowerSum_three`, `Papers.arxiv_1904_08635.abelPowerSum_four`.

## Source correspondence
- `Family_of_New_Positive_Linear_Operators_for_arxis.tex`:
  Lemma 1 and Eqs. `(2.3)`–`(2.6)` (`S(1, α, β)` through `S(4, α, β)`) in Section 2.

## Formalization notes
- Lemma 1 and Eqs. `(2.3)`–`(2.6)` state `|β| < 1`, which diverges for `-1 < β ≤ -W(1 / e)`;
  see `SharpAbelDomain.lean` and `README.md` (`## Formalization Notes`, Note 5) for the
  `β = -1 / 2` counterexample and the sharp-domain extensions under `|β| < 1`,
  `|β| e^{1 - β} < 1`.
-/

@[expose] public section

open Filter Set Topology

namespace Papers.arxiv_1904_08635

private lemma tendsto_nat_pow_mul_geom_zero' (r : ℕ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Tendsto (fun k : ℕ ↦ (k : ℝ) ^ r * q ^ k) atTop (𝓝 0) :=
  (summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) r
    (by rw [Real.norm_eq_abs, abs_of_nonneg hq0]; exact hq1)).tendsto_atTop_zero

/-- Polynomial growth bound `S(r, γ, β) ≤ C * (1 + γ) ^ r` uniformly in `γ ≥ 0`. -/
theorem abelPowerSum_le_poly (r : ℕ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ γ : ℝ, 0 ≤ γ → abelPowerSum r γ β ≤ C * (1 + γ) ^ r := by
  let ρ : ℝ := (1 + β) / 2
  have hρ0 : 0 < ρ := by dsimp [ρ]; positivity
  have hρ1 : ρ < 1 := by dsimp [ρ]; linarith
  have hρ_pow : ρ ^ r ≤ 1 := pow_le_one₀ hρ0.le hρ1.le
  have htail_sum :
      Summable fun k : ℕ ↦ ((k : ℝ) ^ (k + r) / (k.factorial : ℝ)) * (ρ * Real.exp (-ρ)) ^ k := by
    have h0 := (summable_abelPowerSum r 0 hρ0.le hρ1).mul_left (ρ⁻¹ ^ r)
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) h0
    have hρ_ne : ρ ≠ 0 := hρ0.ne'
    have heq :
        ρ⁻¹ ^ r * (((0 + ρ * (k : ℝ)) ^ (k + r) / (k.factorial : ℝ)) *
          Real.exp (-(0 + ρ * (k : ℝ)))) =
        ((k : ℝ) ^ (k + r) / (k.factorial : ℝ)) * (ρ * Real.exp (-ρ)) ^ k := by
      rw [zero_add, mul_pow, pow_add, mul_pow, show -(ρ * (k : ℝ)) = (k : ℝ) * -ρ by ring,
        Real.exp_nat_mul]
      field_simp [hρ_ne]
      rw [one_div, inv_pow, inv_mul_cancel₀ (pow_ne_zero r hρ_ne), one_mul]
    exact heq.ge
  let A : ℝ := 2 / (1 - β) + 1
  have hA_ge_one : 1 ≤ A := by
    dsimp [A]; have : 0 ≤ 2 / (1 - β) := div_nonneg zero_le_two (sub_nonneg.mpr hβ1.le); linarith
  let T : ℝ := ∑' k : ℕ, ((k : ℝ) ^ (k + r) / (k.factorial : ℝ)) * (ρ * Real.exp (-ρ)) ^ k
  have hT0 : 0 ≤ T := tsum_nonneg fun k ↦ by positivity
  refine ⟨A ^ r * (1 - β)⁻¹ + T, by positivity, fun γ hγ ↦ ?_⟩
  let K : ℕ := Nat.ceil (2 * γ / (1 - β)) + 1
  have hsumr := summable_abelPowerSum r γ hβ0 hβ1
  rw [abelPowerSum_def, ← hsumr.sum_add_tsum_nat_add K]
  have htail_le :
      (∑' m : ℕ,
        ((γ + β * ((m + K : ℕ) : ℝ)) ^ (m + K + r) / ((m + K).factorial : ℝ)) *
          Real.exp (-(γ + β * ((m + K : ℕ) : ℝ)))) ≤ T := by
    have h1 := (summable_nat_add_iff K).mpr hsumr
    have h2 := (summable_nat_add_iff K).mpr htail_sum
    have hts := h1.tsum_le_tsum (fun m ↦ ?_) h2
    · dsimp [T]; rw [← htail_sum.sum_add_tsum_nat_add K]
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
      have hρk_le : ρ * (k : ℝ) ≤ ((k + r : ℕ) : ℝ) := by
        have h1 : ρ * (k : ℝ) ≤ (k : ℝ) := mul_le_of_le_one_left (Nat.cast_nonneg k) hρ1.le
        exact h1.trans (by exact_mod_cast Nat.le_add_right k r)
      have hmono := pow_mul_exp_neg_monoOn (k + r)
        ⟨by positivity, harg_le.trans hρk_le⟩ ⟨by positivity, hρk_le⟩ harg_le
      have hnonneg_rhs :
          0 ≤ ((k : ℝ) ^ (k + r) / (k.factorial : ℝ)) * (ρ * Real.exp (-ρ)) ^ k := by positivity
      calc
        ((γ + β * (k : ℝ)) ^ (k + r) / (k.factorial : ℝ)) * Real.exp (-(γ + β * (k : ℝ)))
          = ((γ + β * (k : ℝ)) ^ (k + r) * Real.exp (-(γ + β * (k : ℝ)))) / (k.factorial : ℝ) := by
              ring
        _ ≤ ((ρ * (k : ℝ)) ^ (k + r) * Real.exp (-(ρ * (k : ℝ)))) / (k.factorial : ℝ) :=
            div_le_div_of_nonneg_right hmono (by positivity)
        _ = ρ ^ r * (((k : ℝ) ^ (k + r) / (k.factorial : ℝ)) * (ρ * Real.exp (-ρ)) ^ k) := by
            rw [mul_pow, pow_add, mul_pow, show -(ρ * (k : ℝ)) = (k : ℝ) * -ρ by ring,
              Real.exp_nat_mul]; ring
        _ ≤ 1 * (((k : ℝ) ^ (k + r) / (k.factorial : ℝ)) * (ρ * Real.exp (-ρ)) ^ k) :=
            mul_le_mul_of_nonneg_right hρ_pow hnonneg_rhs
        _ = ((k : ℝ) ^ (k + r) / (k.factorial : ℝ)) * (ρ * Real.exp (-ρ)) ^ k := one_mul _
  have hpref_le :
      (∑ k ∈ Finset.range K,
        ((γ + β * (k : ℝ)) ^ (k + r) / (k.factorial : ℝ)) * Real.exp (-(γ + β * (k : ℝ)))) ≤
        (A * (1 + γ)) ^ r * (1 - β)⁻¹ := by
    have hsum0 := summable_abelPowerSum 0 γ hβ0 hβ1
    have hpart0 :
        (∑ k ∈ Finset.range K,
          ((γ + β * (k : ℝ)) ^ (k + 0) / (k.factorial : ℝ)) *
            Real.exp (-(γ + β * (k : ℝ)))) ≤ (1 - β)⁻¹ := by
      rw [← abelPowerSum_zero_eq_inv_one_sub hγ hβ0 hβ1, abelPowerSum_def]
      exact hsum0.sum_le_tsum (Finset.range K) fun k _ ↦ by positivity
    calc
      (∑ k ∈ Finset.range K,
        ((γ + β * (k : ℝ)) ^ (k + r) / (k.factorial : ℝ)) * Real.exp (-(γ + β * (k : ℝ))))
        ≤ ∑ k ∈ Finset.range K,
            (A * (1 + γ)) ^ r *
              (((γ + β * (k : ℝ)) ^ (k + 0) / (k.factorial : ℝ)) *
                Real.exp (-(γ + β * (k : ℝ)))) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          simp only [Finset.mem_range] at hk
          have hk_le : (k : ℝ) ≤ 2 * γ / (1 - β) + 1 := by
            have hle_ceil : (k : ℝ) ≤ (Nat.ceil (2 * γ / (1 - β)) : ℝ) := by
              exact_mod_cast (by dsimp [K] at hk; omega : k ≤ Nat.ceil (2 * γ / (1 - β)))
            exact hle_ceil.trans (Nat.ceil_lt_add_one (by positivity)).le
          have harg_bound : γ + β * (k : ℝ) ≤ A * (1 + γ) := by
            have hβk : β * (k : ℝ) ≤ 1 * (k : ℝ) :=
              mul_le_mul_of_nonneg_right hβ1.le (Nat.cast_nonneg k)
            have h1β : 0 < 1 - β := sub_pos.mpr hβ1
            have hA_expand : A * (1 + γ) = 2 / (1 - β) + 2 * γ / (1 - β) + 1 + γ := by
              dsimp [A]; ring
            have h2pos : 0 ≤ 2 / (1 - β) := by positivity
            linarith
          rw [pow_add, add_zero]
          have hpow_le : (γ + β * (k : ℝ)) ^ r ≤ (A * (1 + γ)) ^ r :=
            pow_le_pow_left₀ (by positivity) harg_bound r
          calc
            ((γ + β * (k : ℝ)) ^ k * (γ + β * (k : ℝ)) ^ r / (k.factorial : ℝ)) *
                Real.exp (-(γ + β * (k : ℝ)))
              = (γ + β * (k : ℝ)) ^ r *
                  (((γ + β * (k : ℝ)) ^ k / (k.factorial : ℝ)) *
                    Real.exp (-(γ + β * (k : ℝ)))) := by ring
            _ ≤ (A * (1 + γ)) ^ r *
                  (((γ + β * (k : ℝ)) ^ k / (k.factorial : ℝ)) *
                    Real.exp (-(γ + β * (k : ℝ)))) :=
                mul_le_mul_of_nonneg_right hpow_le (by positivity)
      _ = (A * (1 + γ)) ^ r *
            ∑ k ∈ Finset.range K,
              ((γ + β * (k : ℝ)) ^ (k + 0) / (k.factorial : ℝ)) *
                Real.exp (-(γ + β * (k : ℝ))) := by
          rw [← Finset.mul_sum]
      _ ≤ (A * (1 + γ)) ^ r * (1 - β)⁻¹ :=
          mul_le_mul_of_nonneg_left hpart0 (by positivity)
  have h1γ : 1 ≤ (1 + γ) ^ r := one_le_pow₀ (by linarith)
  calc
    (∑ k ∈ Finset.range K,
        ((γ + β * (k : ℝ)) ^ (k + r) / (k.factorial : ℝ)) * Real.exp (-(γ + β * (k : ℝ)))) +
      (∑' m : ℕ,
        ((γ + β * ((m + K : ℕ) : ℝ)) ^ (m + K + r) / ((m + K).factorial : ℝ)) *
          Real.exp (-(γ + β * ((m + K : ℕ) : ℝ))))
      ≤ (A * (1 + γ)) ^ r * (1 - β)⁻¹ + T := add_le_add hpref_le htail_le
    _ ≤ (A ^ r * (1 - β)⁻¹ + T) * (1 + γ) ^ r := by
      rw [mul_pow, add_mul]
      have hT_le : T ≤ T * (1 + γ) ^ r := le_mul_of_one_le_right hT0 h1γ
      linarith [show A ^ r * (1 + γ) ^ r * (1 - β)⁻¹ = A ^ r * (1 - β)⁻¹ * (1 + γ) ^ r by ring]

/-- **Lemma 1** (Eq. `(2.2)` iterated):
`S(r + 1, α, β) = ∑' k : ℕ, β ^ k * (α + k * β) * S(r, α + k * β, β)`
for `0 ≤ α` and `0 ≤ β < 1`. -/
theorem abelPowerSum_eq_tsum (r : ℕ) {α β : ℝ} (hα : 0 ≤ α) (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    abelPowerSum (r + 1) α β =
      ∑' k : ℕ, β ^ k * (α + (k : ℝ) * β) * abelPowerSum r (α + (k : ℝ) * β) β := by
  obtain ⟨C, hC0, hC⟩ := abelPowerSum_le_poly (r + 1) hβ0 hβ1
  let M_succ : ℝ := C * (1 + α + 1) ^ (r + 1)
  have hM_succ0 : 0 ≤ M_succ := by dsimp [M_succ]; positivity
  have hiter : ∀ N : ℕ,
      abelPowerSum (r + 1) α β =
        (∑ k ∈ Finset.range N, β ^ k * (α + (k : ℝ) * β) * abelPowerSum r (α + (k : ℝ) * β) β) +
          β ^ N * abelPowerSum (r + 1) (α + (N : ℝ) * β) β := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      have hstep := abelPowerSum_step r (α + (N : ℝ) * β) hβ0 hβ1
      have harg : α + (N : ℝ) * β + β = α + ((N + 1 : ℕ) : ℝ) * β := by push_cast; ring
      rw [harg] at hstep
      rw [hstep, pow_succ']
      ring
  have hrem_tendsto :
      Tendsto (fun N : ℕ ↦ β ^ N * abelPowerSum (r + 1) (α + (N : ℝ) * β) β) atTop (𝓝 0) := by
    have hpoly_lim : Tendsto (fun N : ℕ ↦ C * (1 + α + (N : ℝ)) ^ (r + 1) * β ^ N) atTop (𝓝 0) := by
      have h1 : Tendsto (fun N : ℕ ↦ M_succ * ((N : ℝ) ^ (r + 1) * β ^ N))
          atTop (𝓝 (M_succ * 0)) :=
        (tendsto_nat_pow_mul_geom_zero' (r + 1) hβ0 hβ1).const_mul M_succ
      rw [mul_zero] at h1
      refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
      refine squeeze_zero_norm' ?_ h1
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hterm_nonneg : 0 ≤ C * (1 + α + (N : ℝ)) ^ (r + 1) * β ^ N :=
        mul_nonneg (mul_nonneg hC0 (pow_nonneg (by positivity) _)) (pow_nonneg hβ0 N)
      simp only [Real.norm_eq_abs, abs_of_nonneg hterm_nonneg]
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have hlin : 1 + α + (N : ℝ) ≤ (1 + α + 1) * (N : ℝ) := by nlinarith
      calc
        C * (1 + α + (N : ℝ)) ^ (r + 1) * β ^ N
          ≤ C * ((1 + α + 1) * (N : ℝ)) ^ (r + 1) * β ^ N :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hlin _) hC0)
              (pow_nonneg hβ0 N)
        _ = M_succ * ((N : ℝ) ^ (r + 1) * β ^ N) := by
            dsimp [M_succ]; rw [mul_pow]; ring
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) hpoly_lim
    rw [Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (pow_nonneg hβ0 N) (abelPowerSum_nonneg (r + 1) (by positivity) hβ0))]
    have harg_le : 1 + (α + (N : ℝ) * β) ≤ 1 + α + (N : ℝ) := by nlinarith
    calc
      β ^ N * abelPowerSum (r + 1) (α + (N : ℝ) * β) β
        ≤ β ^ N * (C * (1 + (α + (N : ℝ) * β)) ^ (r + 1)) :=
          mul_le_mul_of_nonneg_left (hC _ (by positivity)) (pow_nonneg hβ0 N)
      _ ≤ β ^ N * (C * (1 + α + (N : ℝ)) ^ (r + 1)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) harg_le _) hC0)
            (pow_nonneg hβ0 N)
      _ = C * (1 + α + (N : ℝ)) ^ (r + 1) * β ^ N := by ring
  obtain ⟨Cr, hCr0, hCr⟩ := abelPowerSum_le_poly r hβ0 hβ1
  let M_r : ℝ := Cr * (1 + α + 1) ^ (r + 1)
  have hsummable_rhs :
      Summable fun k : ℕ ↦ β ^ k * (α + (k : ℝ) * β) * abelPowerSum r (α + (k : ℝ) * β) β := by
    have hgeom_r : Summable fun k : ℕ ↦ (k : ℝ) ^ (r + 1) * β ^ k :=
      summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) (r + 1)
        (by rw [Real.norm_eq_abs, abs_of_nonneg hβ0]; exact hβ1)
    have hdom : Summable fun k : ℕ ↦ M_r * ((k : ℝ) ^ (r + 1) * β ^ k) :=
      hgeom_r.mul_left M_r
    rw [← summable_nat_add_iff 1] at hdom ⊢
    refine Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (mul_nonneg (pow_nonneg hβ0 _) (by positivity))
        (abelPowerSum_nonneg r (by positivity) hβ0))
      (fun k ↦ ?_) hdom
    have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    have harg1 : α + ((k + 1 : ℕ) : ℝ) * β ≤ (1 + α + 1) * ((k + 1 : ℕ) : ℝ) := by nlinarith
    have harg2 : 1 + (α + ((k + 1 : ℕ) : ℝ) * β) ≤ (1 + α + 1) * ((k + 1 : ℕ) : ℝ) := by nlinarith
    calc
      β ^ (k + 1) * (α + ((k + 1 : ℕ) : ℝ) * β) * abelPowerSum r (α + ((k + 1 : ℕ) : ℝ) * β) β
        ≤ β ^ (k + 1) * ((1 + α + 1) * ((k + 1 : ℕ) : ℝ)) *
            (Cr * ((1 + α + 1) * ((k + 1 : ℕ) : ℝ)) ^ r) := by
          refine mul_le_mul
            (mul_le_mul_of_nonneg_left harg1 (pow_nonneg hβ0 _))
            ((hCr _ (by positivity)).trans
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) harg2 r) hCr0))
            (abelPowerSum_nonneg r (by positivity) hβ0) (by positivity)
      _ = M_r * (((k + 1 : ℕ) : ℝ) ^ (r + 1) * β ^ (k + 1)) := by
          dsimp [M_r]; rw [mul_pow, pow_succ']; ring
  have hpart := hsummable_rhs.hasSum.tendsto_sum_nat
  have hall := hpart.add hrem_tendsto
  rw [add_zero] at hall
  have hconst : Tendsto (fun N : ℕ ↦
      (∑ k ∈ Finset.range N, β ^ k * (α + (k : ℝ) * β) * abelPowerSum r (α + (k : ℝ) * β) β) +
        β ^ N * abelPowerSum (r + 1) (α + (N : ℝ) * β) β)
      atTop (𝓝 (abelPowerSum (r + 1) α β)) := by
    simp_rw [← hiter]; exact tendsto_const_nhds
  exact tendsto_nhds_unique hconst hall

/-! ### Geometric power-moment helpers and closed forms for `S(1)` through `S(4)` -/

private lemma tsum_geom_zero {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    ∑' k : ℕ, β ^ k = (1 - β)⁻¹ :=
  tsum_geometric_of_lt_one hβ0 hβ1

private lemma summable_nat_pow_mul_geom (m : ℕ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    Summable fun k : ℕ ↦ (k : ℝ) ^ m * β ^ k := by
  simpa using summable_pow_mul_geometric_of_norm_lt_one m
    (by rw [Real.norm_eq_abs, abs_of_nonneg hβ0]; exact hβ1)

private lemma tsum_geom_one {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    ∑' k : ℕ, (k : ℝ) * β ^ k = β / (1 - β) ^ 2 := by
  have h1 := summable_nat_pow_mul_geom 1 hβ0 hβ1
  simp only [pow_one] at h1
  have hrew : (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * β ^ (k + 1)) =
      β * (∑' k : ℕ, (k : ℝ) * β ^ k) + β * (∑' k : ℕ, β ^ k) := by
    have hs0 := summable_geometric_of_lt_one hβ0 hβ1
    rw [← Summable.tsum_mul_left β h1, ← Summable.tsum_mul_left β hs0,
      ← Summable.tsum_add (h1.mul_left β) (hs0.mul_left β)]
    congr 1; ext k; push_cast; rw [pow_succ']; ring
  have hne : 1 - β ≠ 0 := sub_ne_zero.mpr hβ1.ne'
  have hlin : (1 - β) * (∑' k : ℕ, (k : ℝ) * β ^ k) = β / (1 - β) := by
    have heq := h1.tsum_eq_zero_add
    simp only [Nat.cast_zero, zero_mul, zero_add] at heq
    rw [hrew, tsum_geom_zero hβ0 hβ1] at heq
    calc
      (1 - β) * (∑' k : ℕ, (k : ℝ) * β ^ k)
        = (∑' k : ℕ, (k : ℝ) * β ^ k) - β * (∑' k : ℕ, (k : ℝ) * β ^ k) := by ring
      _ = β * (1 - β)⁻¹ := by linarith
      _ = β / (1 - β) := (div_eq_mul_inv β (1 - β)).symm
  rw [eq_div_iff (pow_ne_zero 2 hne)]
  calc
    (∑' k : ℕ, (k : ℝ) * β ^ k) * (1 - β) ^ 2
      = ((1 - β) * (∑' k : ℕ, (k : ℝ) * β ^ k)) * (1 - β) := by ring
    _ = (β / (1 - β)) * (1 - β) := by rw [hlin]
    _ = β := div_mul_cancel₀ β hne

private lemma tsum_geom_two {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    ∑' k : ℕ, (k : ℝ) ^ 2 * β ^ k = β * (1 + β) / (1 - β) ^ 3 := by
  have h0 := summable_geometric_of_lt_one hβ0 hβ1
  have h1 : Summable fun k : ℕ ↦ (k : ℝ) * β ^ k := by
    simpa using summable_nat_pow_mul_geom 1 hβ0 hβ1
  have h2 := summable_nat_pow_mul_geom 2 hβ0 hβ1
  have heq := h2.tsum_eq_zero_add
  simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_mul, zero_add] at heq
  have hrew : (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ 2 * β ^ (k + 1)) =
      β * (∑' k : ℕ, (k : ℝ) ^ 2 * β ^ k) + 2 * β * (∑' k : ℕ, (k : ℝ) * β ^ k) +
        β * (∑' k : ℕ, β ^ k) := by
    have sA := h2.mul_left β
    have sB := h1.mul_left (2 * β)
    have sC := h0.mul_left β
    rw [← Summable.tsum_mul_left β h2, ← Summable.tsum_mul_left (2 * β) h1,
      ← Summable.tsum_mul_left β h0, ← Summable.tsum_add sA sB,
      ← Summable.tsum_add (sA.add sB) sC]
    congr 1; ext k; push_cast; rw [pow_succ']; ring
  rw [hrew, tsum_geom_one hβ0 hβ1, tsum_geom_zero hβ0 hβ1] at heq
  have hne : 1 - β ≠ 0 := sub_ne_zero.mpr hβ1.ne'
  rw [eq_div_iff (pow_ne_zero 3 hne)]
  have hlin : (1 - β) * (∑' k : ℕ, (k : ℝ) ^ 2 * β ^ k) =
      2 * β * (β / (1 - β) ^ 2) + β * (1 - β)⁻¹ := by linarith
  calc
    (∑' k : ℕ, (k : ℝ) ^ 2 * β ^ k) * (1 - β) ^ 3
      = ((1 - β) * (∑' k : ℕ, (k : ℝ) ^ 2 * β ^ k)) * (1 - β) ^ 2 := by ring
    _ = (2 * β * (β / (1 - β) ^ 2) + β * (1 - β)⁻¹) * (1 - β) ^ 2 := by rw [hlin]
    _ = β * (1 + β) := by field_simp [hne]; ring

private lemma summable_geom_zero_one_two_three {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    Summable (fun k : ℕ ↦ β ^ k) ∧
      Summable (fun k : ℕ ↦ (k : ℝ) * β ^ k) ∧
      Summable (fun k : ℕ ↦ (k : ℝ) ^ 2 * β ^ k) ∧
      Summable (fun k : ℕ ↦ (k : ℝ) ^ 3 * β ^ k) :=
  ⟨summable_geometric_of_lt_one hβ0 hβ1,
    by simpa using summable_nat_pow_mul_geom 1 hβ0 hβ1,
    summable_nat_pow_mul_geom 2 hβ0 hβ1,
    summable_nat_pow_mul_geom 3 hβ0 hβ1⟩

private lemma tsum_geom_three {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    ∑' k : ℕ, (k : ℝ) ^ 3 * β ^ k = β * (1 + 4 * β + β ^ 2) / (1 - β) ^ 4 := by
  obtain ⟨h0, h1, h2, h3⟩ := summable_geom_zero_one_two_three hβ0 hβ1
  have heq := h3.tsum_eq_zero_add
  simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_mul, zero_add] at heq
  have hrew : (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ 3 * β ^ (k + 1)) =
      β * (∑' k : ℕ, (k : ℝ) ^ 3 * β ^ k) + 3 * β * (∑' k : ℕ, (k : ℝ) ^ 2 * β ^ k) +
        3 * β * (∑' k : ℕ, (k : ℝ) * β ^ k) + β * (∑' k : ℕ, β ^ k) := by
    have sA := h3.mul_left β
    have sB := h2.mul_left (3 * β)
    have sC := h1.mul_left (3 * β)
    have sD := h0.mul_left β
    rw [← Summable.tsum_mul_left β h3, ← Summable.tsum_mul_left (3 * β) h2,
      ← Summable.tsum_mul_left (3 * β) h1, ← Summable.tsum_mul_left β h0,
      ← Summable.tsum_add sA sB, ← Summable.tsum_add (sA.add sB) sC,
      ← Summable.tsum_add ((sA.add sB).add sC) sD]
    congr 1; ext k; push_cast; rw [pow_succ']; ring
  rw [hrew, tsum_geom_two hβ0 hβ1, tsum_geom_one hβ0 hβ1, tsum_geom_zero hβ0 hβ1] at heq
  have hne : 1 - β ≠ 0 := sub_ne_zero.mpr hβ1.ne'
  rw [eq_div_iff (pow_ne_zero 4 hne)]
  have hlin : (1 - β) * (∑' k : ℕ, (k : ℝ) ^ 3 * β ^ k) =
      3 * β * (β * (1 + β) / (1 - β) ^ 3) + 3 * β * (β / (1 - β) ^ 2) + β * (1 - β)⁻¹ := by
    linarith
  calc
    (∑' k : ℕ, (k : ℝ) ^ 3 * β ^ k) * (1 - β) ^ 4
      = ((1 - β) * (∑' k : ℕ, (k : ℝ) ^ 3 * β ^ k)) * (1 - β) ^ 3 := by ring
    _ = (3 * β * (β * (1 + β) / (1 - β) ^ 3) + 3 * β * (β / (1 - β) ^ 2) + β * (1 - β)⁻¹) *
          (1 - β) ^ 3 := by rw [hlin]
    _ = β * (1 + 4 * β + β ^ 2) := by field_simp [hne]; ring

private lemma tsum_geom_four {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    ∑' k : ℕ, (k : ℝ) ^ 4 * β ^ k =
      β * (1 + 11 * β + 11 * β ^ 2 + β ^ 3) / (1 - β) ^ 5 := by
  obtain ⟨h0, h1, h2, h3⟩ := summable_geom_zero_one_two_three hβ0 hβ1
  have h4 := summable_nat_pow_mul_geom 4 hβ0 hβ1
  have heq := h4.tsum_eq_zero_add
  simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_mul, zero_add] at heq
  have hrew : (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ 4 * β ^ (k + 1)) =
      β * (∑' k : ℕ, (k : ℝ) ^ 4 * β ^ k) + 4 * β * (∑' k : ℕ, (k : ℝ) ^ 3 * β ^ k) +
        6 * β * (∑' k : ℕ, (k : ℝ) ^ 2 * β ^ k) + 4 * β * (∑' k : ℕ, (k : ℝ) * β ^ k) +
        β * (∑' k : ℕ, β ^ k) := by
    have sA := h4.mul_left β
    have sB := h3.mul_left (4 * β)
    have sC := h2.mul_left (6 * β)
    have sD := h1.mul_left (4 * β)
    have sE := h0.mul_left β
    rw [← Summable.tsum_mul_left β h4, ← Summable.tsum_mul_left (4 * β) h3,
      ← Summable.tsum_mul_left (6 * β) h2, ← Summable.tsum_mul_left (4 * β) h1,
      ← Summable.tsum_mul_left β h0, ← Summable.tsum_add sA sB,
      ← Summable.tsum_add (sA.add sB) sC, ← Summable.tsum_add ((sA.add sB).add sC) sD,
      ← Summable.tsum_add (((sA.add sB).add sC).add sD) sE]
    congr 1; ext k; push_cast; rw [pow_succ']; ring
  rw [hrew, tsum_geom_three hβ0 hβ1, tsum_geom_two hβ0 hβ1, tsum_geom_one hβ0 hβ1,
    tsum_geom_zero hβ0 hβ1] at heq
  have hne : 1 - β ≠ 0 := sub_ne_zero.mpr hβ1.ne'
  rw [eq_div_iff (pow_ne_zero 5 hne)]
  have hlin : (1 - β) * (∑' k : ℕ, (k : ℝ) ^ 4 * β ^ k) =
      4 * β * (β * (1 + 4 * β + β ^ 2) / (1 - β) ^ 4) +
        6 * β * (β * (1 + β) / (1 - β) ^ 3) + 4 * β * (β / (1 - β) ^ 2) + β * (1 - β)⁻¹ := by
    linarith
  calc
    (∑' k : ℕ, (k : ℝ) ^ 4 * β ^ k) * (1 - β) ^ 5
      = ((1 - β) * (∑' k : ℕ, (k : ℝ) ^ 4 * β ^ k)) * (1 - β) ^ 4 := by ring
    _ = (4 * β * (β * (1 + 4 * β + β ^ 2) / (1 - β) ^ 4) +
          6 * β * (β * (1 + β) / (1 - β) ^ 3) + 4 * β * (β / (1 - β) ^ 2) +
          β * (1 - β)⁻¹) * (1 - β) ^ 4 := by rw [hlin]
    _ = β * (1 + 11 * β + 11 * β ^ 2 + β ^ 3) := by field_simp [hne]; ring

/-- Closed form of `S(1, α, β)` from Section 2:
`S(1, α, β) = α / (1 - β)^2 + β^2 / (1 - β)^3` for `0 ≤ α` and `0 ≤ β < 1`. -/
theorem abelPowerSum_one {α β : ℝ} (hα : 0 ≤ α) (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    abelPowerSum 1 α β = α / (1 - β) ^ 2 + β ^ 2 / (1 - β) ^ 3 := by
  rw [abelPowerSum_eq_tsum 0 hα hβ0 hβ1]
  have h0 := summable_geometric_of_lt_one hβ0 hβ1
  have h1 : Summable fun k : ℕ ↦ (k : ℝ) * β ^ k := by
    simpa using summable_nat_pow_mul_geom 1 hβ0 hβ1
  have sA := h0.mul_left (α * (1 - β)⁻¹)
  have sB := h1.mul_left (β * (1 - β)⁻¹)
  have hrew : (∑' k : ℕ, β ^ k * (α + (k : ℝ) * β) * abelPowerSum 0 (α + (k : ℝ) * β) β) =
      (α * (1 - β)⁻¹) * (∑' k : ℕ, β ^ k) + (β * (1 - β)⁻¹) * (∑' k : ℕ, (k : ℝ) * β ^ k) := by
    rw [← Summable.tsum_mul_left _ h0, ← Summable.tsum_mul_left _ h1, ← Summable.tsum_add sA sB]
    congr 1; ext k
    rw [abelPowerSum_zero_eq_inv_one_sub (by positivity) hβ0 hβ1]
    ring
  rw [hrew, tsum_geom_zero hβ0 hβ1, tsum_geom_one hβ0 hβ1]
  have hne : 1 - β ≠ 0 := sub_ne_zero.mpr hβ1.ne'
  field_simp [hne]

/-- Closed form of `S(2, α, β)` from Section 2:
`S(2, α, β) = α^2 / (1 - β)^3 + 3 α β^2 / (1 - β)^4 + β^3 (1 + 2 β) / (1 - β)^5`. -/
theorem abelPowerSum_two {α β : ℝ} (hα : 0 ≤ α) (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    abelPowerSum 2 α β =
      α ^ 2 / (1 - β) ^ 3 + 3 * α * β ^ 2 / (1 - β) ^ 4 + β ^ 3 * (1 + 2 * β) / (1 - β) ^ 5 := by
  rw [abelPowerSum_eq_tsum 1 hα hβ0 hβ1]
  have h0 := summable_geometric_of_lt_one hβ0 hβ1
  have h1 : Summable fun k : ℕ ↦ (k : ℝ) * β ^ k := by
    simpa using summable_nat_pow_mul_geom 1 hβ0 hβ1
  have h2 := summable_nat_pow_mul_geom 2 hβ0 hβ1
  let c0 : ℝ := α ^ 2 / (1 - β) ^ 2 + α * β ^ 2 / (1 - β) ^ 3
  let c1 : ℝ := 2 * α * β / (1 - β) ^ 2 + β ^ 3 / (1 - β) ^ 3
  let c2 : ℝ := β ^ 2 / (1 - β) ^ 2
  have hrew : (∑' k : ℕ, β ^ k * (α + (k : ℝ) * β) * abelPowerSum 1 (α + (k : ℝ) * β) β) =
      c0 * (∑' k : ℕ, β ^ k) + c1 * (∑' k : ℕ, (k : ℝ) * β ^ k) +
        c2 * (∑' k : ℕ, (k : ℝ) ^ 2 * β ^ k) := by
    have s0 := h0.mul_left c0
    have s1 := h1.mul_left c1
    have s2 := h2.mul_left c2
    rw [← Summable.tsum_mul_left c0 h0, ← Summable.tsum_mul_left c1 h1,
      ← Summable.tsum_mul_left c2 h2, ← Summable.tsum_add s0 s1,
      ← Summable.tsum_add (s0.add s1) s2]
    congr 1; ext k
    rw [abelPowerSum_one (by positivity) hβ0 hβ1]
    dsimp [c0, c1, c2]; ring
  rw [hrew, tsum_geom_zero hβ0 hβ1, tsum_geom_one hβ0 hβ1, tsum_geom_two hβ0 hβ1]
  have hne : 1 - β ≠ 0 := sub_ne_zero.mpr hβ1.ne'
  dsimp [c0, c1, c2]
  field_simp [hne]; ring

/-- Closed form of `S(3, α, β)` from Section 2. -/
theorem abelPowerSum_three {α β : ℝ} (hα : 0 ≤ α) (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    abelPowerSum 3 α β =
      α ^ 3 / (1 - β) ^ 4 + 6 * α ^ 2 * β ^ 2 / (1 - β) ^ 5 +
        α * β ^ 3 * (4 + 11 * β) / (1 - β) ^ 6 +
        (β ^ 4 + 8 * β ^ 5 + 6 * β ^ 6) / (1 - β) ^ 7 := by
  rw [abelPowerSum_eq_tsum 2 hα hβ0 hβ1]
  obtain ⟨h0, h1, h2, h3⟩ := summable_geom_zero_one_two_three hβ0 hβ1
  let c0 : ℝ := α ^ 3 / (1 - β) ^ 3 + 3 * α ^ 2 * β ^ 2 / (1 - β) ^ 4 +
    α * β ^ 3 * (1 + 2 * β) / (1 - β) ^ 5
  let c1 : ℝ := 3 * α ^ 2 * β / (1 - β) ^ 3 + 6 * α * β ^ 3 / (1 - β) ^ 4 +
    β ^ 4 * (1 + 2 * β) / (1 - β) ^ 5
  let c2 : ℝ := 3 * α * β ^ 2 / (1 - β) ^ 3 + 3 * β ^ 4 / (1 - β) ^ 4
  let c3 : ℝ := β ^ 3 / (1 - β) ^ 3
  have hrew : (∑' k : ℕ, β ^ k * (α + (k : ℝ) * β) * abelPowerSum 2 (α + (k : ℝ) * β) β) =
      c0 * (∑' k : ℕ, β ^ k) + c1 * (∑' k : ℕ, (k : ℝ) * β ^ k) +
        c2 * (∑' k : ℕ, (k : ℝ) ^ 2 * β ^ k) + c3 * (∑' k : ℕ, (k : ℝ) ^ 3 * β ^ k) := by
    have s0 := h0.mul_left c0
    have s1 := h1.mul_left c1
    have s2 := h2.mul_left c2
    have s3 := h3.mul_left c3
    rw [← Summable.tsum_mul_left c0 h0, ← Summable.tsum_mul_left c1 h1,
      ← Summable.tsum_mul_left c2 h2, ← Summable.tsum_mul_left c3 h3,
      ← Summable.tsum_add s0 s1, ← Summable.tsum_add (s0.add s1) s2,
      ← Summable.tsum_add ((s0.add s1).add s2) s3]
    congr 1; ext k
    rw [abelPowerSum_two (by positivity) hβ0 hβ1]
    dsimp [c0, c1, c2, c3]; ring
  rw [hrew, tsum_geom_zero hβ0 hβ1, tsum_geom_one hβ0 hβ1, tsum_geom_two hβ0 hβ1,
    tsum_geom_three hβ0 hβ1]
  have hne : 1 - β ≠ 0 := sub_ne_zero.mpr hβ1.ne'
  dsimp [c0, c1, c2, c3]
  field_simp [hne]; ring

/-- Closed form of `S(4, α, β)` from Section 2. -/
theorem abelPowerSum_four {α β : ℝ} (hα : 0 ≤ α) (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    abelPowerSum 4 α β =
      α ^ 4 / (1 - β) ^ 5 + 10 * α ^ 3 * β ^ 2 / (1 - β) ^ 6 +
        5 * α ^ 2 * (2 * β ^ 3 + 7 * β ^ 4) / (1 - β) ^ 7 +
        5 * α * (β ^ 4 + 10 * β ^ 5 + 10 * β ^ 6) / (1 - β) ^ 8 +
        (β ^ 5 + 22 * β ^ 6 + 58 * β ^ 7 + 24 * β ^ 8) / (1 - β) ^ 9 := by
  rw [abelPowerSum_eq_tsum 3 hα hβ0 hβ1]
  obtain ⟨h0, h1, h2, h3⟩ := summable_geom_zero_one_two_three hβ0 hβ1
  have h4 := summable_nat_pow_mul_geom 4 hβ0 hβ1
  let c0 : ℝ := α ^ 4 / (1 - β) ^ 4 + 6 * α ^ 3 * β ^ 2 / (1 - β) ^ 5 +
    α ^ 2 * β ^ 3 * (4 + 11 * β) / (1 - β) ^ 6 +
    α * (β ^ 4 + 8 * β ^ 5 + 6 * β ^ 6) / (1 - β) ^ 7
  let c1 : ℝ := 4 * α ^ 3 * β / (1 - β) ^ 4 + 18 * α ^ 2 * β ^ 3 / (1 - β) ^ 5 +
    2 * α * β ^ 4 * (4 + 11 * β) / (1 - β) ^ 6 +
    β * (β ^ 4 + 8 * β ^ 5 + 6 * β ^ 6) / (1 - β) ^ 7
  let c2 : ℝ := 6 * α ^ 2 * β ^ 2 / (1 - β) ^ 4 + 18 * α * β ^ 4 / (1 - β) ^ 5 +
    β ^ 5 * (4 + 11 * β) / (1 - β) ^ 6
  let c3 : ℝ := 4 * α * β ^ 3 / (1 - β) ^ 4 + 6 * β ^ 5 / (1 - β) ^ 5
  let c4 : ℝ := β ^ 4 / (1 - β) ^ 4
  have hrew : (∑' k : ℕ, β ^ k * (α + (k : ℝ) * β) * abelPowerSum 3 (α + (k : ℝ) * β) β) =
      c0 * (∑' k : ℕ, β ^ k) + c1 * (∑' k : ℕ, (k : ℝ) * β ^ k) +
        c2 * (∑' k : ℕ, (k : ℝ) ^ 2 * β ^ k) + c3 * (∑' k : ℕ, (k : ℝ) ^ 3 * β ^ k) +
        c4 * (∑' k : ℕ, (k : ℝ) ^ 4 * β ^ k) := by
    have s0 := h0.mul_left c0
    have s1 := h1.mul_left c1
    have s2 := h2.mul_left c2
    have s3 := h3.mul_left c3
    have s4 := h4.mul_left c4
    rw [← Summable.tsum_mul_left c0 h0, ← Summable.tsum_mul_left c1 h1,
      ← Summable.tsum_mul_left c2 h2, ← Summable.tsum_mul_left c3 h3,
      ← Summable.tsum_mul_left c4 h4, ← Summable.tsum_add s0 s1,
      ← Summable.tsum_add (s0.add s1) s2, ← Summable.tsum_add ((s0.add s1).add s2) s3,
      ← Summable.tsum_add (((s0.add s1).add s2).add s3) s4]
    congr 1; ext k
    rw [abelPowerSum_three (by positivity) hβ0 hβ1]
    dsimp [c0, c1, c2, c3, c4]; ring
  rw [hrew, tsum_geom_zero hβ0 hβ1, tsum_geom_one hβ0 hβ1, tsum_geom_two hβ0 hβ1,
    tsum_geom_three hβ0 hβ1, tsum_geom_four hβ0 hβ1]
  have hne : 1 - β ≠ 0 := sub_ne_zero.mpr hβ1.ne'
  dsimp [c0, c1, c2, c3, c4]
  field_simp [hne]; ring

end Papers.arxiv_1904_08635
