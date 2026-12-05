module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Gavinsky, Troy Lee, Miklos Santha, and
   Swagato Sanyal, "A Composition Theorem for Randomized Query Complexity via Max-Conflict
   Complexity", lipics-icalp-2019-64, DOI: https://doi.org/10.4230/LIPIcs.ICALP.2019.64. Original
   paper copyright (c) the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.lipics_icalp_2019_64.TightnessBase
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tightness Upper Bound, Theorem 2, and Non-Vacuity Witnesses (Section 6)

This module proves:
- **Repaired Claim 13(iii)** (`claim13_iii_repaired`, `claim13_iii_one_third`):
  `R_ε(f₀ ∘ g₀^n) ≤ 652 · n · max(1, log(1 / ε))` for all `n ≥ 4` and `0 < ε < 1 / 2`.
- **Theorem 2** (`theorem2_tightness`): `R_{4/9}(f₀) ∈ Θ(√n)`, `R_{1/3}(g₀) ∈ Θ(n)`, and
  `R_{1/3}(f₀ ∘ g₀^n) ∈ Θ(n)`, establishing tightness of Theorem 1 up to constant factors.
- Joint non-vacuity witnesses (`nonvacuity_composition`, `nonvacuity_maxConflict_sabotage`).
-/

public section

open scoped BigOperators NNReal ENNReal unitInterval
open Cslib Convexity Probability

namespace Papers.lipics_icalp_2019_64

/-! ### Repaired Claim 13(iii): `R_ε(f₀ ∘ g₀^n) ≤ 652 · n · max(1, log(1 / ε))` -/

/-- Exact binomial majority polynomial
`M_{2r+1}(t) = ∑_{k=r+1}^{2r+1} C(2r+1, k) t^k (1-t)^{2r+1-k}`. -/
private noncomputable def majPoly (r : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc (r + 1) (2 * r + 1),
    ((Nat.choose (2 * r + 1) k : ℝ) * t ^ k * (1 - t) ^ (2 * r + 1 - k))

private theorem choose_mul_succ_eq_self (n k : ℕ) :
    (k + 1) * Nat.choose (n + 1) (k + 1) = (n + 1) * Nat.choose n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k => simp [Nat.choose_eq_zero_of_lt (by omega : 1 < k + 1 + 1)]
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      have h1 := ih k
      have h2 := ih (k + 1)
      rw [Nat.choose_succ_succ (n + 1) (k + 1), mul_add]
      have hsplit : (k + 1 + 1) * Nat.choose (n + 1) (k + 1) =
          (k + 1) * Nat.choose (n + 1) (k + 1) + Nat.choose (n + 1) (k + 1) := by ring
      rw [hsplit, h1, h2, Nat.choose_succ_succ n k]
      ring

private theorem majPoly_half (r : ℕ) : majPoly r (1 / 2 : ℝ) = 1 / 2 := by
  have hfull : (∑ k ∈ Finset.range (2 * r + 2),
      (Nat.choose (2 * r + 1) k : ℝ) * (1 / 2 : ℝ) ^ k *
        (1 - (1 / 2 : ℝ)) ^ (2 * r + 1 - k)) = 1 := by
    calc ∑ k ∈ Finset.range (2 * r + 2),
          (Nat.choose (2 * r + 1) k : ℝ) * (1 / 2 : ℝ) ^ k *
            (1 - (1 / 2 : ℝ)) ^ (2 * r + 1 - k)
        = ((1 / 2 : ℝ) + (1 - (1 / 2 : ℝ))) ^ (2 * r + 1) := by
          rw [add_pow]
          refine Finset.sum_congr rfl fun k _ => by ring
      _ = 1 := by norm_num
  have hsplit :
      Finset.range (2 * r + 2) = Finset.range (r + 1) ∪ Finset.Icc (r + 1) (2 * r + 1) := by
    ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
  have hdisj : Disjoint (Finset.range (r + 1)) (Finset.Icc (r + 1) (2 * r + 1)) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_range, Finset.mem_Icc] at hk1 hk2; omega
  rw [hsplit, Finset.sum_union hdisj] at hfull
  have hsymm :
      (∑ k ∈ Finset.range (r + 1),
        (Nat.choose (2 * r + 1) k : ℝ) * (1 / 2 : ℝ) ^ k * (1 - (1 / 2 : ℝ)) ^ (2 * r + 1 - k)) =
      majPoly r (1 / 2 : ℝ) := by
    unfold majPoly
    refine Finset.sum_bij (fun k _ => 2 * r + 1 - k) ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_range, Finset.mem_Icc] at hk ⊢; omega
    · intro k₁ hk₁ k₂ hk₂ heq
      simp only [Finset.mem_range] at hk₁ hk₂; omega
    · intro k hk; simp only [Finset.mem_Icc] at hk
      exact ⟨2 * r + 1 - k, by simp only [Finset.mem_range]; omega, by omega⟩
    · intro k hk
      simp only [Finset.mem_range] at hk
      have hle : k ≤ 2 * r + 1 := by omega
      have hsub : 2 * r + 1 - (2 * r + 1 - k) = k := by omega
      rw [Nat.choose_symm hle, hsub]
      norm_num
      ring
  change (∑ k ∈ Finset.range (r + 1),
      (Nat.choose (2 * r + 1) k : ℝ) * (1 / 2 : ℝ) ^ k *
        (1 - (1 / 2 : ℝ)) ^ (2 * r + 1 - k)) +
    majPoly r (1 / 2 : ℝ) = 1 at hfull
  linarith

private theorem hasDerivAt_majPoly (r : ℕ) (t : ℝ) :
    HasDerivAt (majPoly r)
      ((2 * r + 1 : ℝ) * (Nat.choose (2 * r) r : ℝ) * t ^ r * (1 - t) ^ r) t := by
  -- Termwise derivative telescopes via `(k) C(2r+1, k) = (2r+1) C(2r, k-1)`
  let g : ℕ → ℝ → ℝ := fun k u =>
    (2 * r + 1 : ℝ) * (Nat.choose (2 * r) k : ℝ) * u ^ k * (1 - u) ^ (2 * r - k)
  have hterm (k : ℕ) (hk : k ∈ Finset.Icc (r + 1) (2 * r + 1)) :
      HasDerivAt
        (fun u => (Nat.choose (2 * r + 1) k : ℝ) * u ^ k * (1 - u) ^ (2 * r + 1 - k))
        (g (k - 1) t - if k = 2 * r + 1 then 0 else g k t) t := by
    simp only [Finset.mem_Icc] at hk
    have h1 : HasDerivAt (fun u : ℝ => u ^ k) ((k : ℝ) * t ^ (k - 1)) t := by
      simpa using hasDerivAt_pow k t
    have h2 : HasDerivAt (fun u : ℝ => (1 - u) ^ (2 * r + 1 - k))
        (-((2 * r + 1 - k : ℕ) : ℝ) * (1 - t) ^ (2 * r + 1 - k - 1)) t := by
      have hlin : HasDerivAt (fun u : ℝ => 1 - u) (-1) t :=
        (hasDerivAt_id t).const_sub 1
      have hpow := hlin.pow (2 * r + 1 - k)
      convert hpow using 1
      ring
    have hmul := ((h1.const_mul (Nat.choose (2 * r + 1) k : ℝ)).fun_mul h2)
    convert hmul using 1
    -- Verify algebraic identity using `k * C(2r+1, k) = (2r+1) * C(2r, k-1)`
    have hch1 : k * Nat.choose (2 * r + 1) k = (2 * r + 1) * Nat.choose (2 * r) (k - 1) := by
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      simpa using choose_mul_succ_eq_self (2 * r) j
    have hch1_r : (k : ℝ) * (Nat.choose (2 * r + 1) k : ℝ) =
        (2 * r + 1 : ℝ) * (Nat.choose (2 * r) (k - 1) : ℝ) := by exact_mod_cast hch1
    have hsub1 : 2 * r + 1 - k = 2 * r - (k - 1) := by omega
    by_cases htop : k = 2 * r + 1
    · subst htop
      simp only [↓reduceIte, sub_zero, Nat.sub_self, pow_zero, Nat.cast_zero, neg_zero, zero_mul,
        mul_zero, add_zero, g]
      have hkm1 : 2 * r + 1 - 1 = 2 * r := by omega
      have hsub0 : 2 * r - 2 * r = 0 := Nat.sub_self _
      rw [hkm1, hsub0, pow_zero, Nat.choose_self, Nat.choose_self]
      push_cast
      ring
    · rw [ite_eq_right htop]
      have hch2 : (2 * r + 1 - k) * Nat.choose (2 * r + 1) k =
          (2 * r + 1) * Nat.choose (2 * r) k := by
        have hle : k ≤ 2 * r := by omega
        have h1' : (2 * r + 1 - k) * Nat.choose (2 * r + 1) (2 * r + 1 - k) =
            (2 * r + 1) * Nat.choose (2 * r) (2 * r - k) := by
          obtain ⟨j, hj⟩ : ∃ j, 2 * r + 1 - k = j + 1 := ⟨2 * r - k, by omega⟩
          rw [hj, show 2 * r - k = j by omega]
          exact choose_mul_succ_eq_self (2 * r) j
        rw [Nat.choose_symm (by omega : k ≤ 2 * r + 1), Nat.choose_symm hle] at h1'
        exact h1'
      have hch2_r : ((2 * r + 1 - k : ℕ) : ℝ) * (Nat.choose (2 * r + 1) k : ℝ) =
          (2 * r + 1 : ℝ) * (Nat.choose (2 * r) k : ℝ) := by exact_mod_cast hch2
      have hsub2 : 2 * r + 1 - k - 1 = 2 * r - k := by omega
      dsimp only [g]
      calc (2 * r + 1 : ℝ) * (Nat.choose (2 * r) (k - 1) : ℝ) * t ^ (k - 1) *
              (1 - t) ^ (2 * r - (k - 1)) -
            (2 * r + 1 : ℝ) * (Nat.choose (2 * r) k : ℝ) * t ^ k * (1 - t) ^ (2 * r - k)
          = ((k : ℝ) * (Nat.choose (2 * r + 1) k : ℝ)) * t ^ (k - 1) *
              (1 - t) ^ (2 * r + 1 - k) -
            (((2 * r + 1 - k : ℕ) : ℝ) * (Nat.choose (2 * r + 1) k : ℝ)) * t ^ k *
              (1 - t) ^ (2 * r + 1 - k - 1) := by rw [← hch1_r, ← hch2_r, hsub2, hsub1]
        _ = _ := by ring
  have hsum := HasDerivAt.fun_sum hterm
  -- Telescope `∑ k ∈ Icc (r + 1) (2r + 1), (g (k - 1) t - if k = 2r + 1 then 0 else g k t) = g r t`
  have htele : (∑ k ∈ Finset.Icc (r + 1) (2 * r + 1),
      (g (k - 1) t - if k = 2 * r + 1 then 0 else g k t)) = g r t := by
    have hshift :
        (∑ k ∈ Finset.Icc (r + 1) (2 * r + 1),
          (g (k - 1) t - if k = 2 * r + 1 then 0 else g k t)) =
        (∑ j ∈ Finset.range (r + 1),
          (g (r + j) t - if j = r then 0 else g (r + j + 1) t)) := by
      refine Finset.sum_bij (fun k _ => k - (r + 1)) ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega
      · intro k₁ hk₁ k₂ hk₂ heq; simp only [Finset.mem_Icc] at hk₁ hk₂; omega
      · intro j hj; simp only [Finset.mem_range] at hj
        exact ⟨r + 1 + j, by simp only [Finset.mem_Icc]; omega, by omega⟩
      · intro k hk
        simp only [Finset.mem_Icc] at hk
        have h1 : k - 1 = r + (k - (r + 1)) := by omega
        have h2 : (k = 2 * r + 1) ↔ (k - (r + 1) = r) := by omega
        have h3 : k = r + (k - (r + 1)) + 1 := by omega
        rw [h1]
        by_cases htop : k = 2 * r + 1
        · have htr' : 2 * r + 1 - (r + 1) = r := by omega
          simp only [htop, htr', ↓reduceIte]
        · have hne : k - (r + 1) ≠ r := mt h2.mpr htop
          simp only [htop, hne, ↓reduceIte, ← h3]
    rw [hshift]
    clear hshift hterm hsum
    have hgen : ∀ (f : ℕ → ℝ) (m : ℕ),
        (∑ j ∈ Finset.range (m + 1), (f j - if j = m then 0 else f (j + 1))) = f 0 := by
      intro f m
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [Finset.sum_range_succ]
        simp only [↓reduceIte, sub_zero]
        have heq : (∑ j ∈ Finset.range (m + 1),
            (f j - if j = m + 1 then 0 else f (j + 1))) =
          (∑ j ∈ Finset.range (m + 1), (f j - if j = m then 0 else f (j + 1))) - f (m + 1) := by
          rw [Finset.sum_range_succ, Finset.sum_range_succ]
          have hrest : (∑ j ∈ Finset.range m, (f j - if j = m + 1 then 0 else f (j + 1))) =
              ∑ j ∈ Finset.range m, (f j - if j = m then 0 else f (j + 1)) := by
            refine Finset.sum_congr rfl fun j hj => ?_
            simp only [Finset.mem_range] at hj
            have h1 : j ≠ m + 1 := by omega
            have h2 : j ≠ m := by omega
            simp [h1, h2]
          rw [hrest]
          have hne : m ≠ m + 1 := by omega
          simp only [hne, ↓reduceIte, sub_zero]
          ring
        rw [heq, ihm]
        ring
    simpa [Nat.add_assoc] using hgen (fun j => g (r + j) t) r
  have hfun : (fun u => ∑ k ∈ Finset.Icc (r + 1) (2 * r + 1),
      (Nat.choose (2 * r + 1) k : ℝ) * u ^ k * (1 - u) ^ (2 * r + 1 - k)) = majPoly r := rfl
  have hgr : g r t = (2 * r + 1 : ℝ) * (Nat.choose (2 * r) r : ℝ) * t ^ r * (1 - t) ^ r := by
    dsimp only [g]
    have : 2 * r - r = r := by omega
    rw [this]
  rw [← hfun, ← hgr, ← htele]
  exact hsum

private theorem centralBinom_div_four_pow_ge (r : ℕ) :
    1 / Real.sqrt (4 * r + 1 : ℝ) ≤ (Nat.choose (2 * r) r : ℝ) / (4 : ℝ) ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hrec : (Nat.choose (2 * (r + 1)) (r + 1) : ℝ) * (r + 1 : ℝ) =
        2 * (2 * r + 1 : ℝ) * (Nat.choose (2 * r) r : ℝ) := by
      have hnat : (r + 1) * Nat.choose (2 * r + 2) (r + 1) =
          2 * (2 * r + 1) * Nat.choose (2 * r) r := by
        have h4 := choose_mul_succ_eq_self (2 * r) r
        have h3 := Nat.choose_succ_succ (2 * r + 1) r
        simp only [Nat.succ_eq_add_one] at h3
        have hsym : Nat.choose (2 * r + 1) (r + 1) = Nat.choose (2 * r + 1) r := by
          rw [← Nat.choose_symm (by omega : r + 1 ≤ 2 * r + 1)]
          congr 1; omega
        rw [show 2 * r + 2 = (2 * r + 1) + 1 by omega, h3, ← hsym]
        linarith
      have hcast : ((r + 1 : ℕ) : ℝ) * (Nat.choose (2 * (r + 1)) (r + 1) : ℝ) =
          (2 * (2 * r + 1 : ℕ) : ℝ) * (Nat.choose (2 * r) r : ℝ) := by
        exact_mod_cast hnat
      push_cast at hcast
      linarith
    have hstep : (Nat.choose (2 * (r + 1)) (r + 1) : ℝ) / (4 : ℝ) ^ (r + 1) =
        ((2 * r + 1 : ℝ) / (2 * (r + 1 : ℝ))) * ((Nat.choose (2 * r) r : ℝ) / (4 : ℝ) ^ r) := by
      rw [pow_succ]
      have hpos : (r + 1 : ℝ) ≠ 0 := by positivity
      have h4 : (4 : ℝ) ^ r ≠ 0 := by positivity
      field_simp
      linarith
    rw [hstep]
    have hmul : ((2 * r + 1 : ℝ) / (2 * (r + 1 : ℝ))) * (1 / Real.sqrt (4 * r + 1 : ℝ)) ≤
        ((2 * r + 1 : ℝ) / (2 * (r + 1 : ℝ))) * ((Nat.choose (2 * r) r : ℝ) / (4 : ℝ) ^ r) :=
      mul_le_mul_of_nonneg_left ih (by positivity)
    refine le_trans ?_ hmul
    rw [div_mul_div_comm, mul_one,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have hsq : (2 * (r + 1 : ℝ) * Real.sqrt (4 * r + 1 : ℝ)) ^ 2 ≤
        ((2 * r + 1 : ℝ) * Real.sqrt (4 * ((r + 1 : ℕ) : ℝ) + 1)) ^ 2 := by
      push_cast
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      nlinarith
    have h1 := Real.le_sqrt_of_sq_le hsq
    rw [Real.sqrt_sq (by positivity)] at h1
    linarith

/-- Lower bound on the bias of `(2r + 1)`-fold majority:
for `p ∈ [1/2 + η, 1]` with `0 ≤ η ≤ 1 / (2 √(2r + 1))`,
`majPoly r p ≥ 1/2 + (1/4) · η · √(2r + 1)`. -/
private theorem majPoly_ge_half_add (r : ℕ) {p η : ℝ} (hη0 : 0 ≤ η)
    (hη_ub : η ≤ 1 / (2 * Real.sqrt (2 * r + 1 : ℝ))) (hp : 1 / 2 + η ≤ p) (hp1 : p ≤ 1) :
    1 / 2 + (1 / 4 : ℝ) * η * Real.sqrt (2 * r + 1 : ℝ) ≤ majPoly r p := by
  have hmono : MonotoneOn (majPoly r) (Set.Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    · exact fun t _ => (hasDerivAt_majPoly r t).continuousAt.continuousWithinAt
    · exact fun t _ => (hasDerivAt_majPoly r t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hasDerivAt_majPoly r t).deriv]
      have h0 : 0 ≤ t := ht.1.le
      have h1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2.le
      positivity
  have hη_half : η ≤ 1 / 2 := by
    have h1 : (1 : ℝ) ≤ Real.sqrt (2 * r + 1 : ℝ) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      have : (0 : ℝ) ≤ r := Nat.cast_nonneg r
      linarith
    have : 1 / (2 * Real.sqrt (2 * r + 1 : ℝ)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have hp_ge : majPoly r (1 / 2 + η) ≤ majPoly r p :=
    hmono ⟨by linarith, by linarith⟩ ⟨by linarith, hp1⟩ hp
  refine le_trans ?_ hp_ge
  rcases eq_or_lt_of_le hη0 with rfl | hηpos
  · rw [add_zero, mul_zero, zero_mul, add_zero, majPoly_half]
  · obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope (majPoly r)
      (show (1 / 2 : ℝ) < 1 / 2 + η by linarith)
      (fun t _ => (hasDerivAt_majPoly r t).continuousAt.continuousWithinAt)
      (fun t _ => (hasDerivAt_majPoly r t).differentiableAt.differentiableWithinAt)
    rw [majPoly_half, add_sub_cancel_left, (hasDerivAt_majPoly r c).deriv] at hslope
    have hdiff : majPoly r (1 / 2 + η) - 1 / 2 =
        η * ((2 * r + 1 : ℝ) * (Nat.choose (2 * r) r : ℝ) * c ^ r * (1 - c) ^ r) := by
      rw [eq_div_iff hηpos.ne'] at hslope
      linarith
    -- Lower bound `(c * (1 - c))^r ≥ (1/4)^r * (1/2)` via Bernoulli
    have hc_prod : (1 / 4 : ℝ) * (1 - 4 * η ^ 2) ≤ c * (1 - c) := by
      have : (c - 1 / 2) ^ 2 ≤ η ^ 2 := by nlinarith [hc.1, hc.2]
      nlinarith
    have h4η2 : 4 * η ^ 2 ≤ 1 / (2 * r + 1 : ℝ) := by
      have hsq : η ^ 2 ≤ (1 / (2 * Real.sqrt (2 * r + 1 : ℝ))) ^ 2 := by nlinarith
      rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)] at hsq
      have heq : (1 : ℝ) ^ 2 / (2 ^ 2 * (2 * r + 1 : ℝ)) =
          (1 / 4 : ℝ) * (1 / (2 * r + 1 : ℝ)) := by
        field_simp [show (2 * r + 1 : ℝ) ≠ 0 by positivity]; ring
      linarith
    have hbern : (1 / 2 : ℝ) ≤ (1 - 4 * η ^ 2) ^ r := by
      have h1 : 1 + (r : ℝ) * (-(4 * η ^ 2)) ≤ (1 + (-(4 * η ^ 2))) ^ r :=
        one_add_mul_le_pow (by
          have : (1 : ℝ) / (2 * r + 1 : ℝ) ≤ 1 := by
            rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) r]
          linarith) r
      have h2 : (r : ℝ) * (4 * η ^ 2) ≤ 1 / 2 := by
        calc (r : ℝ) * (4 * η ^ 2) ≤ (r : ℝ) * (1 / (2 * r + 1 : ℝ)) :=
              mul_le_mul_of_nonneg_left h4η2 (Nat.cast_nonneg r)
          _ ≤ 1 / 2 := by
              rw [mul_one_div, div_le_iff₀ (by positivity)]
              linarith [Nat.cast_nonneg (α := ℝ) r]
      have : 1 + -(4 * η ^ 2) = 1 - 4 * η ^ 2 := by ring
      rw [this] at h1
      linarith
    have hpow_c : (1 / 2 : ℝ) / (4 : ℝ) ^ r ≤ c ^ r * (1 - c) ^ r := by
      rw [← mul_pow]
      have hbase_nn : 0 ≤ (1 / 4 : ℝ) * (1 - 4 * η ^ 2) := by
        have : (1 : ℝ) / (2 * r + 1 : ℝ) ≤ 1 := by
          rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) r]
        nlinarith
      calc (1 / 2 : ℝ) / (4 : ℝ) ^ r
          = (1 / 4 : ℝ) ^ r * (1 / 2 : ℝ) := by rw [one_div_pow]; ring
        _ ≤ (1 / 4 : ℝ) ^ r * (1 - 4 * η ^ 2) ^ r :=
            mul_le_mul_of_nonneg_left hbern (by positivity)
        _ = ((1 / 4 : ℝ) * (1 - 4 * η ^ 2)) ^ r := (mul_pow _ _ _).symm
        _ ≤ (c * (1 - c)) ^ r := pow_le_pow_left₀ hbase_nn hc_prod r
    have hcb := centralBinom_div_four_pow_ge r
    have hsqrt_rel : Real.sqrt (2 * r + 1 : ℝ) / 2 ≤
        (2 * r + 1 : ℝ) / Real.sqrt (4 * r + 1 : ℝ) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      have hsq : (Real.sqrt (2 * r + 1 : ℝ) * Real.sqrt (4 * r + 1 : ℝ)) ^ 2 ≤
          ((2 * r + 1 : ℝ) * 2) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        nlinarith [Nat.cast_nonneg (α := ℝ) r]
      have h1 := Real.le_sqrt_of_sq_le hsq
      rw [Real.sqrt_sq (by positivity)] at h1
      linarith
    have hderiv_ge : (1 / 4 : ℝ) * Real.sqrt (2 * r + 1 : ℝ) ≤
        (2 * r + 1 : ℝ) * (Nat.choose (2 * r) r : ℝ) * c ^ r * (1 - c) ^ r := by
      calc (1 / 4 : ℝ) * Real.sqrt (2 * r + 1 : ℝ)
          = (1 / 2 : ℝ) * (Real.sqrt (2 * r + 1 : ℝ) / 2) := by ring
        _ ≤ (1 / 2 : ℝ) * ((2 * r + 1 : ℝ) / Real.sqrt (4 * r + 1 : ℝ)) :=
            mul_le_mul_of_nonneg_left hsqrt_rel (by norm_num)
        _ = (1 / 2 : ℝ) * (2 * r + 1 : ℝ) * (1 / Real.sqrt (4 * r + 1 : ℝ)) := by ring
        _ ≤ (1 / 2 : ℝ) * (2 * r + 1 : ℝ) * ((Nat.choose (2 * r) r : ℝ) / (4 : ℝ) ^ r) :=
            mul_le_mul_of_nonneg_left hcb (by positivity)
        _ = (2 * r + 1 : ℝ) * (Nat.choose (2 * r) r : ℝ) * ((1 / 2 : ℝ) / (4 : ℝ) ^ r) := by ring
        _ ≤ (2 * r + 1 : ℝ) * (Nat.choose (2 * r) r : ℝ) * (c ^ r * (1 - c) ^ r) :=
            mul_le_mul_of_nonneg_left hpow_c (by positivity)
        _ = (2 * r + 1 : ℝ) * (Nat.choose (2 * r) r : ℝ) * c ^ r * (1 - c) ^ r := by ring
    nlinarith

/-- Non-adaptive decision tree querying a list of coordinates and applying `f` to the answers. -/
private def queryListTree {ι β : Type*} [DecidableEq ι] :
    List ι → ((ι → Bool) → β) → DecisionTree ι β
  | [], f => .leaf (f fun _ => false)
  | q :: qs, f =>
    .node q
      (queryListTree qs fun g => f (Function.update g q false))
      (queryListTree qs fun g => f (Function.update g q true))

private theorem depth_queryListTree {ι β : Type*} [DecidableEq ι] (qs : List ι)
    (f : (ι → Bool) → β) :
    (queryListTree qs f).depth ≤ qs.length := by
  induction qs generalizing f with
  | nil => simp [queryListTree]
  | cons q qs ih =>
    simp only [queryListTree, DecisionTree.depth_node, List.length_cons]
    have h0 := ih (fun g => f (Function.update g q false))
    have h1 := ih (fun g => f (Function.update g q true))
    omega

private theorem eval_queryListTree {ι β : Type*} [DecidableEq ι] (qs : List ι)
    (f : (ι → Bool) → β) (x : ι → Bool)
    (hdep : ∀ g₁ g₂, (∀ q ∈ qs, g₁ q = g₂ q) → f g₁ = f g₂) :
    (queryListTree qs f).eval x = f x := by
  induction qs generalizing f with
  | nil =>
    simp only [queryListTree, DecisionTree.eval_leaf]
    exact hdep _ _ fun _ h => absurd h (List.not_mem_nil)
  | cons q qs ih =>
    simp only [queryListTree, DecisionTree.eval_node]
    cases hxq : x q
    · simp only [Bool.cond_false]
      rw [ih]
      · refine hdep _ _ fun q' hq' => ?_
        by_cases heq : q' = q
        · subst heq; simp [hxq]
        · simp [heq]
      · intro g₁ g₂ hg
        refine hdep _ _ fun q' hq' => ?_
        rcases List.mem_cons.mp hq' with rfl | hmem
        · simp
        · by_cases heq : q' = q
          · subst heq; simp
          · simp [heq, hg q' hmem]
    · simp only [Bool.cond_true]
      rw [ih]
      · refine hdep _ _ fun q' hq' => ?_
        by_cases heq : q' = q
        · subst heq; simp [hxq]
        · simp [heq]
      · intro g₁ g₂ hg
        refine hdep _ _ fun q' hq' => ?_
        rcases List.mem_cons.mp hq' with rfl | hmem
        · simp
        · by_cases heq : q' = q
          · subst heq; simp
          · simp [heq, hg q' hmem]

/-- Exact probability that the majority of `2r + 1` i.i.d. uniform coordinate samples of
`y : Fin n → Bool` equals `b` equals `majPoly r (Pr_j[y j = b])`. -/
private theorem uniform_maj_prob_eq_majPoly {n : ℕ} [Nonempty (Fin n)] (hn : 0 < n) (r : ℕ)
    (y : Fin n → Bool) (b : Bool) :
    (∑ s : Fin (2 * r + 1) → Fin n,
      (PMF.pi (fun _ : Fin (2 * r + 1) => PMF.uniformOfFintype (Fin n)) s).toReal *
        (if r + 1 ≤ (Finset.univ.filter fun t : Fin (2 * r + 1) => y (s t) = b).card then (1 : ℝ)
         else 0)) =
      majPoly r (((Finset.univ.filter fun j : Fin n => y j = b).card : ℝ) / n) := by
  set A : Finset (Fin n) := Finset.univ.filter fun j => y j = b
  set p : ℝ := (A.card : ℝ) / n
  -- Partition `s : Fin (2r+1) → Fin n` by the subset `S = {t | y (s t) = b}` of size `k`
  have hpmf (s : Fin (2 * r + 1) → Fin n) :
      (PMF.pi (fun _ : Fin (2 * r + 1) => PMF.uniformOfFintype (Fin n)) s).toReal =
        ((n : ℝ) ^ (2 * r + 1))⁻¹ := by
    rw [PMF.pi_apply, ENNReal.toReal_prod]
    simp [PMF.uniformOfFintype_apply, Fintype.card_fin, Finset.prod_const]
  simp_rw [hpmf]
  rw [← Finset.mul_sum]
  -- Count functions `s` with `#{t | s t ∈ A} = k`
  have hcount_S (S : Finset (Fin (2 * r + 1))) :
      ((Finset.univ.filter fun s : Fin (2 * r + 1) → Fin n =>
          (Finset.univ.filter fun t => y (s t) = b) = S).card : ℝ) =
        (A.card : ℝ) ^ S.card * ((n - A.card : ℕ) : ℝ) ^ (2 * r + 1 - S.card) := by
    have hcard_eq :
        (Finset.univ.filter fun s : Fin (2 * r + 1) → Fin n =>
            (Finset.univ.filter fun t => y (s t) = b) = S).card =
          A.card ^ S.card * (n - A.card) ^ (2 * r + 1 - S.card) := by
      let B : Finset (Fin n) := Finset.univ \ A
      have hBcard : B.card = n - A.card := by simp [B, Finset.card_sdiff]
      let e : {s : Fin (2 * r + 1) → Fin n //
          (Finset.univ.filter fun t => y (s t) = b) = S} ≃
          (S → A) × ((Finset.univ \ S : Finset (Fin (2 * r + 1))) → B) :=
        { toFun := fun ⟨s, hs⟩ =>
            (fun t => ⟨s t.1, by
                have ht : t.1 ∈ Finset.univ.filter fun u => y (s u) = b := hs.symm ▸ t.2
                simpa [A] using ht⟩,
             fun t => ⟨s t.1, by
                have htS : t.1 ∉ S := (Finset.mem_sdiff.mp t.2).2
                have ht : t.1 ∉ Finset.univ.filter fun u => y (s u) = b := hs.symm ▸ htS
                simpa [B, A] using ht⟩)
          invFun := fun ⟨f, g⟩ =>
            ⟨fun t => if ht : t ∈ S then (f ⟨t, ht⟩).1 else (g ⟨t, by simp [ht]⟩).1, by
              ext t
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              by_cases ht : t ∈ S
              · simp only [ht, ↓reduceDIte, iff_true]
                exact (Finset.mem_filter.mp (f ⟨t, ht⟩).2).2
              · simp only [ht, ↓reduceDIte, iff_false]
                have hmem := (Finset.mem_sdiff.mp (g ⟨t, by simp [ht]⟩).2).2
                simpa [A] using hmem⟩
          left_inv := fun ⟨s, _⟩ => by
            ext t; by_cases ht : t ∈ S <;> simp [ht]
          right_inv := fun ⟨f, g⟩ => by
            ext ⟨t, ht⟩
            · simp [ht]
            · have htS : t ∉ S := (Finset.mem_sdiff.mp ht).2
              simp [htS] }
      have hc := Fintype.card_congr e
      have hScard : (Finset.univ \ S : Finset (Fin (2 * r + 1))).card = 2 * r + 1 - S.card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]
      rw [Fintype.card_subtype, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun,
        Fintype.card_coe, Fintype.card_coe, Fintype.card_coe, Fintype.card_coe, hBcard, hScard]
        at hc
      exact hc
    exact_mod_cast hcard_eq
  have hsum_k :
      (∑ s : Fin (2 * r + 1) → Fin n,
          if r + 1 ≤ (Finset.univ.filter fun t : Fin (2 * r + 1) => y (s t) = b).card then (1 : ℝ)
          else 0) =
        ∑ k ∈ Finset.Icc (r + 1) (2 * r + 1),
          (Nat.choose (2 * r + 1) k : ℝ) * (A.card : ℝ) ^ k *
            ((n - A.card : ℕ) : ℝ) ^ (2 * r + 1 - k) := by
    rw [Finset.sum_boole]
    have hpart :
        (Finset.univ.filter fun s : Fin (2 * r + 1) → Fin n =>
            r + 1 ≤ (Finset.univ.filter fun t => y (s t) = b).card).card =
          ∑ k ∈ Finset.Icc (r + 1) (2 * r + 1),
            ∑ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin (2 * r + 1))),
              (Finset.univ.filter fun s : Fin (2 * r + 1) → Fin n =>
                (Finset.univ.filter fun t => y (s t) = b) = S).card := by
      have hbi :
          (Finset.univ.filter fun s : Fin (2 * r + 1) → Fin n =>
              r + 1 ≤ (Finset.univ.filter fun t => y (s t) = b).card) =
            (Finset.Icc (r + 1) (2 * r + 1)).biUnion fun k =>
              (Finset.powersetCard k (Finset.univ : Finset (Fin (2 * r + 1)))).biUnion fun S =>
                Finset.univ.filter fun s : Fin (2 * r + 1) → Fin n =>
                  (Finset.univ.filter fun t => y (s t) = b) = S := by
        ext s
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Finset.mem_Icc, Finset.mem_powersetCard, Finset.subset_univ]
        constructor
        · intro h
          refine ⟨(Finset.univ.filter fun t => y (s t) = b).card, ⟨h, ?_⟩,
            Finset.univ.filter fun t => y (s t) = b, rfl, rfl⟩
          simpa using Finset.card_le_univ (Finset.univ.filter fun t => y (s t) = b)
        · rintro ⟨k, ⟨hk1, _⟩, S, rfl, rfl⟩; exact hk1
      rw [hbi, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.card_biUnion]
        intro S₁ _ S₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_filter]
        intro s _ h1 h2; exact hne (h1.symm.trans h2)
      · intro k₁ _ k₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro s hs1 hs2
        simp only [Finset.mem_biUnion, Finset.mem_powersetCard, Finset.mem_filter] at hs1 hs2
        obtain ⟨S₁, ⟨_, hk1⟩, _, rfl⟩ := hs1
        obtain ⟨S₂, ⟨_, hk2⟩, _, h2⟩ := hs2
        exact hne (hk1.symm.trans (h2 ▸ hk2))
    rw [hpart, Nat.cast_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Nat.cast_sum]
    calc ∑ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin (2 * r + 1))),
          ((Finset.univ.filter fun s : Fin (2 * r + 1) → Fin n =>
            (Finset.univ.filter fun t => y (s t) = b) = S).card : ℝ)
        = ∑ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin (2 * r + 1))),
            (A.card : ℝ) ^ k * ((n - A.card : ℕ) : ℝ) ^ (2 * r + 1 - k) := by
          refine Finset.sum_congr rfl fun S hS => ?_
          rw [hcount_S S, (Finset.mem_powersetCard.mp hS).2]
      _ = (Nat.choose (2 * r + 1) k : ℝ) * (A.card : ℝ) ^ k *
            ((n - A.card : ℕ) : ℝ) ^ (2 * r + 1 - k) := by
          rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
          ring
  rw [hsum_k, Finset.mul_sum]
  unfold majPoly
  refine Finset.sum_congr rfl fun k hk => ?_
  simp only [Finset.mem_Icc] at hk
  have hAle : A.card ≤ n := by simpa using Finset.card_le_univ A
  have h1p : 1 - p = ((n - A.card : ℕ) : ℝ) / n := by
    dsimp only [p]; rw [Nat.cast_sub hAle, sub_div, div_self (by positivity)]
  rw [h1p]
  dsimp only [p]
  rw [div_pow, div_pow]
  have hpow_n : (n : ℝ) ^ k * (n : ℝ) ^ (2 * r + 1 - k) = (n : ℝ) ^ (2 * r + 1) := by
    rw [← pow_add, Nat.add_sub_of_le hk.2]
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  field_simp [hn_ne]
  rw [mul_assoc _ ((n : ℝ) ^ k), hpow_n]
  ring

/-- **Repaired Claim 13(iii)**: for every `n ≥ 4` and every `ε ∈ (0, 1/2)`,
`R_ε(f₀ ∘ g₀^n) ≤ 652 · n · max(1, log(1 / ε))`. -/
theorem claim13_iii_repaired {n : ℕ} (hn : 4 ≤ n) {ε : ℝ≥0}
    (hε0 : 0 < (ε : ℝ)) (hε1 : (ε : ℝ) < 1 / 2) :
    (randQueryComplexityOn ε (composeRel (tightRel n) (tightFun n)) : ℝ) ≤
      652 * (n : ℝ) * max 1 (Real.log (1 / (ε : ℝ))) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  set K : ℝ := max 1 (Real.log (1 / (ε : ℝ)))
  have hK1 : 1 ≤ K := le_max_left _ _
  have hKlog : Real.log (1 / (ε : ℝ)) ≤ K := le_max_right _ _
  set r : ℕ := Nat.ceil (64 * K) + 16
  have hr_ge : 64 * K + 16 ≤ (r : ℝ) := by
    have : 64 * K ≤ (Nat.ceil (64 * K) : ℝ) := Nat.le_ceil _
    dsimp only [r]; push_cast; linarith
  have hr_le : (r : ℝ) ≤ 64 * K + 17 := by
    have : (Nat.ceil (64 * K) : ℝ) < 64 * K + 1 := Nat.ceil_lt_add_one (by positivity)
    dsimp only [r]; push_cast; linarith
  have h2r1_le : (2 * r + 1 : ℝ) ≤ 163 * K := by linarith
  -- Case split: if `4 * (2r + 1) > n`, query all `n²` bits deterministically!
  by_cases hbig : (n : ℝ) < 4 * (2 * r + 1 : ℝ)
  · -- Deterministic tree querying all `n²` coordinates `(i, j)`
    let allCoords : List (Fin n × Fin n) := (Finset.univ : Finset (Fin n × Fin n)).toList
    let evalAll : ((Fin n × Fin n) → Bool) → (Fin n → Bool) := fun x i =>
      decide ((n : ℝ) / 2 ≤ (hammingWeight (fun j => x (i, j)) : ℝ))
    let T : DecisionTree (Fin n × Fin n) (Fin n → Bool) := queryListTree allCoords evalAll
    have hTdepth : T.depth ≤ n * n := by
      have hlen : allCoords.length = n * n := by
        simp [allCoords, Finset.length_toList, Fintype.card_prod, Fintype.card_fin]
      exact (depth_queryListTree _ _).trans_eq hlen
    have hTcomp : TreeComputesRel T (composeRel (tightRel n) (tightFun n)) := by
      intro x z hz
      have hTeval : T.eval x = evalAll x := by
        refine eval_queryListTree allCoords evalAll x fun g₁ g₂ h => ?_
        have heq : g₁ = g₂ := funext fun q => h q (Finset.mem_toList.mpr (Finset.mem_univ q))
        rw [heq]
      rw [hTeval]
      have hEq : evalAll x = z := by
        funext i
        have hzi := hz i
        dsimp only [evalAll]
        have hsqrt_pos : 0 < Real.sqrt n := by positivity
        rw [tightFun_eq] at hzi
        by_cases h0 : (hammingWeight (fun j => x (i, j)) : ℝ) ≤ (n : ℝ) / 2 - Real.sqrt n
        · rw [ite_eq_left h0] at hzi
          have hzf : z i = false := (Option.some.inj hzi).symm
          rw [hzf, decide_eq_false_iff_not]; linarith
        · rw [ite_eq_right h0] at hzi
          by_cases h1 : (n : ℝ) / 2 + Real.sqrt n ≤ (hammingWeight (fun j => x (i, j)) : ℝ)
          · rw [ite_eq_left h1] at hzi
            have hzt : z i = true := (Option.some.inj hzi).symm
            rw [hzt, decide_eq_true_iff]; linarith
          · rw [ite_eq_right h1] at hzi
            exact absurd hzi (by simp)
      rw [hEq]
      -- `tightRel n z z` holds for `n ≥ 4`
      rw [tightRel_iff, hammingDist_eq]
      simp only [ne_eq, not_true_eq_false, Finset.filter_false, Finset.card_empty, Nat.cast_zero]
      have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
      have hsqrt : Real.sqrt n ≤ (n : ℝ) / 2 := by
        rw [Real.sqrt_le_left (by positivity)]; nlinarith
      linarith
    have hRle : randQueryComplexityOn ε (composeRel (tightRel n) (tightFun n)) ≤ n * n := by
      have h1 : randQueryComplexityOn ε (composeRel (tightRel n) (tightFun n)) ≤
          RandomizedDecisionTree.depth
            (StdSimplex.single T : RandomizedDecisionTree (Fin n × Fin n) (Fin n → Bool)) :=
        randQueryComplexityOn_le_depth fun x => by
          have herr : relRandError (StdSimplex.single T)
              (composeRel (tightRel n) (tightFun n)) x = 0 :=
            StdSimplex.errorProb_single_of_pos
              (Acc := fun U : DecisionTree (Fin n × Fin n) (Fin n → Bool) =>
                composeRel (tightRel n) (tightFun n) x (U.eval x))
              (a := T) (hTcomp x)
          rw [herr]; exact NNReal.coe_nonneg _
      exact h1.trans (by simpa using hTdepth)
    calc (randQueryComplexityOn ε (composeRel (tightRel n) (tightFun n)) : ℝ)
        ≤ ((n * n : ℕ) : ℝ) := Nat.cast_le.mpr hRle
      _ = (n : ℝ) * (n : ℝ) := by push_cast; rfl
      _ ≤ (n : ℝ) * (4 * (2 * r + 1 : ℝ)) := by nlinarith
      _ ≤ (n : ℝ) * (4 * (163 * K)) := by nlinarith
      _ = 652 * (n : ℝ) * K := by ring
  · -- Main regime: `4 * (2r + 1) ≤ n`. Sample `2r + 1` uniform bits per block and take majority!
    push Not at hbig
    -- Index space of random samples `ω : Fin n → Fin (2r + 1) → Fin n`
    let Ω := Fin n → Fin (2 * r + 1) → Fin n
    let samplePMF : PMF Ω :=
      PMF.pi fun _ : Fin n => PMF.pi fun _ : Fin (2 * r + 1) => PMF.uniformOfFintype (Fin n)
    let coordsOf (ω : Ω) : List (Fin n × Fin n) :=
      (List.finRange n).flatMap fun i => (List.finRange (2 * r + 1)).map fun t => (i, ω i t)
    let majOf (ω : Ω) (x : Fin n × Fin n → Bool) : Fin n → Bool :=
      fun i => decide (r + 1 ≤
        (Finset.univ.filter fun t : Fin (2 * r + 1) => x (i, ω i t) = true).card)
    let treeOf (ω : Ω) : DecisionTree (Fin n × Fin n) (Fin n → Bool) :=
      queryListTree (coordsOf ω) (majOf ω)
    let R_alg : RandomizedDecisionTree (Fin n × Fin n) (Fin n → Bool) :=
      pmfMapSimplex samplePMF treeOf
    have hdepth_ω (ω : Ω) : (treeOf ω).depth ≤ n * (2 * r + 1) := by
      have hlen : (coordsOf ω).length = n * (2 * r + 1) := by
        simp [coordsOf, List.length_flatMap, List.map_const', List.sum_replicate]
      exact (depth_queryListTree _ _).trans_eq hlen
    have hRdepth : RandomizedDecisionTree.depth R_alg ≤ n * (2 * r + 1) := by
      unfold RandomizedDecisionTree.depth
      apply Finset.sup_le
      intro T hT
      obtain ⟨ω, rfl⟩ := mem_support_pmfMapSimplex hT
      exact hdepth_ω ω
    have heval_ω (ω : Ω) (x : Fin n × Fin n → Bool) : (treeOf ω).eval x = majOf ω x := by
      refine eval_queryListTree (coordsOf ω) (majOf ω) x fun g₁ g₂ h => ?_
      funext i
      dsimp only [majOf]
      have hfilt : (Finset.univ.filter fun t : Fin (2 * r + 1) => g₁ (i, ω i t) = true) =
          (Finset.univ.filter fun t : Fin (2 * r + 1) => g₂ (i, ω i t) = true) := by
        refine Finset.filter_congr fun t _ => ?_
        have hmem : (i, ω i t) ∈ coordsOf ω := by
          simp only [coordsOf, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map]
          exact ⟨i, t, rfl⟩
        rw [h (i, ω i t) hmem]
      rw [hfilt]
    have hRerr : ∀ x, relRandError R_alg (composeRel (tightRel n) (tightFun n)) x ≤ (ε : ℝ) := by
      intro x
      classical
      rw [relRandError_eq, errorProb_pmfMapSimplex]
      simp_rw [heval_ω]
      by_cases hex : ∃ z : Fin n → Bool, ∀ i, tightFun n (fun j => x (i, j)) = some (z i)
      · obtain ⟨z, hz⟩ := hex
        -- On valid `x`, `composeRel (tightRel n) (tightFun n) x a ↔ tightRel n z a`
        have hcomp_iff (a : Fin n → Bool) :
            composeRel (tightRel n) (tightFun n) x a ↔ tightRel n z a := by
          constructor
          · intro h; exact h z hz
          · intro h z' hz'
            have : z' = z := funext fun i => Option.some.inj ((hz' i).symm.trans (hz i))
            exact this ▸ h
        simp_rw [hcomp_iff]
        -- For each block `i`, `Pr[majOf ω x i ≠ z i] ≤ 1/2 - (2√K + 1) / √n`
        let blockPMF : PMF (Fin (2 * r + 1) → Fin n) :=
          PMF.pi fun _ : Fin (2 * r + 1) => PMF.uniformOfFintype (Fin n)
        let blockErr (i : Fin n) (s : Fin (2 * r + 1) → Fin n) : ℝ :=
          if decide (r + 1 ≤ (Finset.univ.filter fun t => x (i, s t) = true).card) = z i then 0
          else 1
        have hblock_mean (i : Fin n) :
            (∑ s : Fin (2 * r + 1) → Fin n, (blockPMF s).toReal * blockErr i s) ≤
              1 / 2 - (2 * Real.sqrt K + 1) / Real.sqrt n := by
          -- Show `blockErr i s = 0 ↔ r + 1 ≤ #{t | x (i, s t) = z i}`
          have herr_iff (s : Fin (2 * r + 1) → Fin n) :
              (decide (r + 1 ≤ (Finset.univ.filter fun t => x (i, s t) = true).card) = z i) ↔
                r + 1 ≤ (Finset.univ.filter fun t => x (i, s t) = z i).card := by
            cases hzi : z i
            · simp only [decide_eq_false_iff_not, not_le]
              have hpart : (Finset.univ.filter fun t : Fin (2 * r + 1) => x (i, s t) = false).card +
                  (Finset.univ.filter fun t : Fin (2 * r + 1) => x (i, s t) = true).card =
                    2 * r + 1 := by
                rw [← Finset.card_union_of_disjoint]
                · trans (Finset.univ : Finset (Fin (2 * r + 1))).card
                  · congr 1; ext t; cases x (i, s t) <;> simp
                  · simp
                · rw [Finset.disjoint_filter]
                  intro t _ h1 h2; rw [h1] at h2; exact Bool.false_ne_true h2
              omega
            · simp only [decide_eq_true_eq]
          have hcompl :
              (∑ s : Fin (2 * r + 1) → Fin n, (blockPMF s).toReal * blockErr i s) =
                1 - ∑ s : Fin (2 * r + 1) → Fin n,
                  (blockPMF s).toReal *
                    (if r + 1 ≤ (Finset.univ.filter fun t => x (i, s t) = z i).card then (1 : ℝ)
                     else 0) := by
            have hsum1 : (∑ s : Fin (2 * r + 1) → Fin n, (blockPMF s).toReal * blockErr i s) +
                (∑ s : Fin (2 * r + 1) → Fin n,
                  (blockPMF s).toReal *
                    (if r + 1 ≤ (Finset.univ.filter fun t => x (i, s t) = z i).card then (1 : ℝ)
                     else 0)) = 1 := by
              rw [← Finset.sum_add_distrib]
              have hpt (s : Fin (2 * r + 1) → Fin n) :
                  (blockPMF s).toReal * blockErr i s +
                  (blockPMF s).toReal *
                    (if r + 1 ≤ (Finset.univ.filter fun t => x (i, s t) = z i).card then (1 : ℝ)
                     else 0) = (blockPMF s).toReal := by
                dsimp only [blockErr]
                by_cases hcond : r + 1 ≤ (Finset.univ.filter fun t => x (i, s t) = z i).card
                · have hdec := (herr_iff s).mpr hcond
                  simp only [hdec, hcond, ↓reduceIte]; ring
                · have hdec : ¬(decide (r + 1 ≤
                      (Finset.univ.filter fun t => x (i, s t) = true).card) = z i) :=
                    mt (herr_iff s).mp hcond
                  simp only [hdec, hcond, ↓reduceIte]; ring
              simp_rw [hpt]
              exact PMF.sum_toReal _
            linarith
          rw [hcompl, uniform_maj_prob_eq_majPoly (by omega : 0 < n) r (fun j => x (i, j)) (z i)]
          set p_i := (((Finset.univ.filter fun j : Fin n => x (i, j) = z i).card : ℝ) / n)
          have hp_i_ge : 1 / 2 + 1 / Real.sqrt n ≤ p_i := by
            have hzi := hz i
            rw [tightFun_eq] at hzi
            by_cases h0 : (hammingWeight (fun j => x (i, j)) : ℝ) ≤ (n : ℝ) / 2 - Real.sqrt n
            · rw [ite_eq_left h0] at hzi
              have hzf : z i = false := (Option.some.inj hzi).symm
              have hpart : (Finset.univ.filter fun j : Fin n => x (i, j) = false).card +
                  hammingWeight (fun j => x (i, j)) = n := by
                rw [hammingWeight_eq, ← Finset.card_union_of_disjoint]
                · trans (Finset.univ : Finset (Fin n)).card
                  · congr 1; ext j; cases x (i, j) <;> simp
                  · simp
                · rw [Finset.disjoint_filter]
                  intro j _ h1 h2; rw [h1] at h2; exact Bool.false_ne_true h2
              have hpart_r : ((Finset.univ.filter fun j : Fin n => x (i, j) = false).card : ℝ) +
                  (hammingWeight (fun j => x (i, j)) : ℝ) = n := by exact_mod_cast hpart
              dsimp only [p_i]
              rw [hzf, le_div_iff₀ (by positivity)]
              have hmul : (1 / 2 + 1 / Real.sqrt n) * (n : ℝ) = (n : ℝ) / 2 + Real.sqrt n := by
                have hsq : Real.sqrt n * Real.sqrt n = (n : ℝ) := Real.mul_self_sqrt (by positivity)
                field_simp [show Real.sqrt n ≠ 0 by positivity]
                nlinarith
              linarith
            · rw [ite_eq_right h0] at hzi
              by_cases h1 : (n : ℝ) / 2 + Real.sqrt n ≤ (hammingWeight (fun j => x (i, j)) : ℝ)
              · rw [ite_eq_left h1] at hzi
                have hzt : z i = true := (Option.some.inj hzi).symm
                dsimp only [p_i]
                rw [hzt, le_div_iff₀ (by positivity)]
                have hmul : (1 / 2 + 1 / Real.sqrt n) * (n : ℝ) = (n : ℝ) / 2 + Real.sqrt n := by
                  have hsq : Real.sqrt n * Real.sqrt n = (n : ℝ) :=
                    Real.mul_self_sqrt (by positivity)
                  field_simp [show Real.sqrt n ≠ 0 by positivity]
                  nlinarith
                rw [hammingWeight_eq] at h1
                linarith
              · rw [ite_eq_right h1] at hzi
                exact absurd hzi (by simp)
          have hp_i_le : p_i ≤ 1 := by
            dsimp only [p_i]
            rw [div_le_one (by positivity)]
            have hcle : (Finset.univ.filter fun j : Fin n => x (i, j) = z i).card ≤ n := by
              simpa using Finset.card_le_univ
                (Finset.univ.filter fun j : Fin n => x (i, j) = z i)
            exact_mod_cast hcle
          have hη_ub : 1 / Real.sqrt n ≤ 1 / (2 * Real.sqrt (2 * r + 1 : ℝ)) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, one_mul]
            have hsq : (2 * Real.sqrt (2 * r + 1 : ℝ)) ^ 2 ≤ (Real.sqrt n) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
              linarith
            have h1 := Real.le_sqrt_of_sq_le hsq
            rw [Real.sqrt_sq (by positivity)] at h1
            exact h1
          have hmaj := majPoly_ge_half_add r (by positivity) hη_ub hp_i_ge hp_i_le
          have hbias_ge : 2 * Real.sqrt K + 1 ≤ (1 / 4 : ℝ) * Real.sqrt (2 * r + 1 : ℝ) := by
            have hsq : (4 * (2 * Real.sqrt K + 1)) ^ 2 ≤ (2 * r + 1 : ℝ) := by
              have hKsq : Real.sqrt K ≤ K := by
                rw [Real.sqrt_le_left (by positivity)]; nlinarith
              have : (4 * (2 * Real.sqrt K + 1)) ^ 2 =
                  64 * (Real.sqrt K) ^ 2 + 64 * Real.sqrt K + 16 := by ring
              rw [this, Real.sq_sqrt (by positivity)]
              linarith
            have h1 := Real.le_sqrt_of_sq_le hsq
            linarith
          have hbias_div : (2 * Real.sqrt K + 1) / Real.sqrt n ≤
              (1 / 4 : ℝ) * (1 / Real.sqrt n) * Real.sqrt (2 * r + 1 : ℝ) := by
            have : (1 / 4 : ℝ) * (1 / Real.sqrt n) * Real.sqrt (2 * r + 1 : ℝ) =
                ((1 / 4 : ℝ) * Real.sqrt (2 * r + 1 : ℝ)) / Real.sqrt n := by ring
            rw [this]
            exact div_le_div_of_nonneg_right hbias_ge (by positivity)
          linarith
        -- Apply Hoeffding (`pi_sum_ge_mean_add`) across the `n` independent blocks!
        have hmean_sum : (∑ i : Fin n, ∑ s : Fin (2 * r + 1) → Fin n,
            (blockPMF s).toReal * blockErr i s) ≤
            (n : ℝ) / 2 - Real.sqrt n - 2 * Real.sqrt (K * n) := by
          calc ∑ i : Fin n, ∑ s : Fin (2 * r + 1) → Fin n, (blockPMF s).toReal * blockErr i s
              ≤ ∑ _i : Fin n, (1 / 2 - (2 * Real.sqrt K + 1) / Real.sqrt n) :=
                Finset.sum_le_sum fun i _ => hblock_mean i
            _ = (n : ℝ) * (1 / 2 - (2 * Real.sqrt K + 1) / Real.sqrt n) := by
                simp; ring
            _ = (n : ℝ) / 2 - Real.sqrt n - 2 * Real.sqrt (K * n) := by
                have hsq : Real.sqrt n * Real.sqrt n = (n : ℝ) :=
                  Real.mul_self_sqrt (by positivity)
                rw [Real.sqrt_mul (by positivity)]
                field_simp [show Real.sqrt n ≠ 0 by positivity]
                linear_combination (2 + 4 * Real.sqrt K) * hsq
        have hsub : {ω : Ω | ¬tightRel n z (majOf ω x)} ⊆
            {ω : Ω |
              (∑ i : Fin n, ∑ s : Fin (2 * r + 1) → Fin n,
                (blockPMF s).toReal * blockErr i s) + 2 * Real.sqrt (K * n) ≤
                  ∑ i : Fin n, blockErr i (ω i)} := by
          intro ω hω
          simp only [Set.mem_ofPred_eq, tightRel_iff, not_le] at hω ⊢
          have hhd : (∑ i : Fin n, blockErr i (ω i)) = (hammingDist (majOf ω x) z : ℝ) := by
            rw [hammingDist_eq]
            unfold blockErr majOf
            have hpt (i : Fin n) :
                (if decide (r + 1 ≤
                    (Finset.univ.filter fun t : Fin (2 * r + 1) => x (i, ω i t) = true).card) =
                      z i then (0 : ℝ) else 1) =
                  if decide (r + 1 ≤
                    (Finset.univ.filter fun t : Fin (2 * r + 1) => x (i, ω i t) = true).card) ≠
                      z i then 1 else 0 := by
              split_ifs <;> simp_all
            simp_rw [hpt]
            rw [Finset.sum_boole]
          rw [hhd]
          linarith
        have hhoeff := Cslib.Probability.PMF.pi_sum_ge_mean_add
          (fun _ : Fin n => blockPMF) blockErr (bound := 1) (ε := 2 * Real.sqrt (K * n))
          zero_le_one (fun i s _ => by dsimp only [blockErr]; split_ifs <;> norm_num)
          (by positivity)
        have houter :
            (∑ ω : Ω, if tightRel n z (majOf ω x) then (0 : ℝ) else (samplePMF ω).toReal) =
            (samplePMF.toOuterMeasure {ω : Ω | ¬tightRel n z (majOf ω x)}).toReal := by
          rw [PMF.toOuterMeasure_apply, tsum_fintype, ENNReal.toReal_sum fun _ _ => by
            simp only [Set.indicator]; split_ifs
            · exact PMF.apply_ne_top _ _
            · exact ENNReal.zero_ne_top]
          refine Finset.sum_congr rfl fun ω _ => ?_
          by_cases h : tightRel n z (majOf ω x) <;> simp [Set.indicator, h]
        rw [houter]
        have huniv : samplePMF.toOuterMeasure Set.univ = 1 := by
          rw [PMF.toOuterMeasure_apply]
          simp only [Set.indicator_univ]
          exact samplePMF.tsum_coe
        have hle1 : samplePMF.toOuterMeasure {ω : Ω |
            (∑ i : Fin n, ∑ s : Fin (2 * r + 1) → Fin n,
              (blockPMF s).toReal * blockErr i s) + 2 * Real.sqrt (K * n) ≤
                ∑ i : Fin n, blockErr i (ω i)} ≤ 1 := by
          rw [← huniv]
          exact samplePMF.toOuterMeasure.mono (Set.subset_univ _)
        have hmono : (samplePMF.toOuterMeasure {ω : Ω | ¬tightRel n z (majOf ω x)}).toReal ≤
            (samplePMF.toOuterMeasure {ω : Ω |
              (∑ i : Fin n, ∑ s : Fin (2 * r + 1) → Fin n,
                (blockPMF s).toReal * blockErr i s) + 2 * Real.sqrt (K * n) ≤
                  ∑ i : Fin n, blockErr i (ω i)}).toReal :=
          ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top hle1)
            (samplePMF.toOuterMeasure.mono hsub)
        have hexp_le :
            Real.exp (-2 * (2 * Real.sqrt (K * n)) ^ 2 / ((Fintype.card (Fin n) : ℝ) * 1 ^ 2)) ≤
              (ε : ℝ) := by
          rw [Fintype.card_fin, one_pow, mul_one, mul_pow, Real.sq_sqrt (by positivity)]
          have hsimp : -2 * (2 ^ 2 * (K * (n : ℝ))) / (n : ℝ) = -(8 * K) := by
            field_simp [show (n : ℝ) ≠ 0 by positivity]; ring
          rw [hsimp]
          calc Real.exp (-(8 * K))
              ≤ Real.exp (-Real.log (1 / (ε : ℝ))) := by
                apply Real.exp_le_exp.mpr; linarith
            _ = (ε : ℝ) := by
                rw [Real.exp_neg, Real.exp_log (by positivity), one_div, inv_inv]
        exact (hmono.trans hhoeff).trans hexp_le
      · -- No `z` matches `g₀(x)`, so `composeRel` holds vacuously for every output
        have hall (ω : Ω) : composeRel (tightRel n) (tightFun n) x (majOf ω x) := by
          intro z hz; exact absurd ⟨z, hz⟩ hex
        simp only [hall, ↓reduceIte, Finset.sum_const_zero]
        exact NNReal.coe_nonneg _
    have hRle : randQueryComplexityOn ε (composeRel (tightRel n) (tightFun n)) ≤ n * (2 * r + 1) :=
      (randQueryComplexityOn_le_depth hRerr).trans hRdepth
    calc (randQueryComplexityOn ε (composeRel (tightRel n) (tightFun n)) : ℝ)
        ≤ ((n * (2 * r + 1) : ℕ) : ℝ) := Nat.cast_le.mpr hRle
      _ = (n : ℝ) * (2 * r + 1 : ℝ) := by push_cast; rfl
      _ ≤ (n : ℝ) * (163 * K) := by nlinarith
      _ ≤ 652 * (n : ℝ) * K := by nlinarith

/-- Specialization of repaired Claim 13(iii) to `ε = 1 / 3`:
`R_{1/3}(f₀ ∘ g₀^n) ≤ 1000 · n` for all `n ≥ 4`. -/
theorem claim13_iii_one_third {n : ℕ} (hn : 4 ≤ n) :
    (randQueryComplexityOn (1 / 3 : ℝ≥0) (composeRel (tightRel n) (tightFun n)) : ℝ) ≤
      1000 * (n : ℝ) := by
  have h := claim13_iii_repaired hn (ε := (1 / 3 : ℝ≥0)) (by norm_num) (by norm_num)
  have hlog3 : Real.log (1 / ((1 / 3 : ℝ≥0) : ℝ)) ≤ 3 / 2 := by
    have heq : (1 : ℝ) / ((1 / 3 : ℝ≥0) : ℝ) = 3 := by norm_num
    rw [heq, Real.log_le_iff_le_exp (by norm_num)]
    have h1 : (1 + (3 / 2 : ℝ) + (3 / 2 : ℝ) ^ 2 / 2) ≤ Real.exp (3 / 2 : ℝ) := by
      have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2) 3
      simp [Finset.sum_range_succ, Nat.factorial] at this
      linarith
    linarith
  have hmax : max 1 (Real.log (1 / ((1 / 3 : ℝ≥0) : ℝ))) ≤ 3 / 2 :=
    max_le (by norm_num) hlog3
  have hmul : 652 * (n : ℝ) * max 1 (Real.log (1 / ((1 / 3 : ℝ≥0) : ℝ))) ≤
      652 * (n : ℝ) * (3 / 2 : ℝ) :=
    mul_le_mul_of_nonneg_left hmax (by positivity)
  linarith

/-! ### Theorem 2: Tightness of Theorem 1 -/

/-- Upper bound `R_{1/3}(g₀) ≤ n` (querying all `n` bits deterministically). -/
theorem tightFun_rand_le (n : ℕ) :
    randQueryComplexity (1 / 3 : ℝ≥0) (tightFun n).toRel ≤ n := by
  let allCoords : List (Fin n) := (Finset.univ : Finset (Fin n)).toList
  let evalG : (Fin n → Bool) → Bool := fun x =>
    decide ((n : ℝ) / 2 < (hammingWeight x : ℝ))
  let T : DecisionTree (Fin n) Bool := queryListTree allCoords evalG
  have hTdepth : T.depth ≤ n := by
    have hlen : allCoords.length = n := by
      simp [allCoords, Finset.length_toList, Fintype.card_fin]
    exact (depth_queryListTree _ _).trans_eq hlen
  have hTcomp : TreeComputesRel T (tightFun n).toRel := by
    intro x
    have hTeval : T.eval x = evalG x := by
      refine eval_queryListTree allCoords evalG x fun g₁ g₂ h => ?_
      have heq : g₁ = g₂ := funext fun q => h q (Finset.mem_toList.mpr (Finset.mem_univ q))
      rw [heq]
    rw [hTeval]
    dsimp only [evalG]
    by_cases h0 : (hammingWeight x : ℝ) ≤ (n : ℝ) / 2 - Real.sqrt n
    · have htf : tightFun n x = some false := by
        rw [tightFun_eq, ite_eq_left h0]
      rw [PartialBoolFun.toRel_of_some htf]
      simp only [decide_eq_false_iff_not, not_lt]
      linarith [Real.sqrt_nonneg n]
    · by_cases h1 : (n : ℝ) / 2 + Real.sqrt n ≤ (hammingWeight x : ℝ)
      · have htf : tightFun n x = some true := by
          rw [tightFun_eq, ite_eq_right h0, ite_eq_left h1]
        rw [PartialBoolFun.toRel_of_some htf]
        simp only [decide_eq_true_iff]
        rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn_pos
        · exfalso; apply h0; rw [hammingWeight_eq]; simp
        · have : 0 < Real.sqrt n := by positivity
          linarith
      · have htf : tightFun n x = none := by
          rw [tightFun_eq, ite_eq_right h0, ite_eq_right h1]
        exact PartialBoolFun.toRel_of_none htf
  have h1 : randQueryComplexity (1 / 3 : ℝ≥0) (tightFun n).toRel ≤
      RandomizedDecisionTree.depth
        (StdSimplex.single T : RandomizedDecisionTree (Fin n) Bool) :=
    randQueryComplexity_le_depth fun x => by
      have herr : relRandError (StdSimplex.single T) (tightFun n).toRel x = 0 :=
        StdSimplex.errorProb_single_of_pos
          (Acc := fun U : DecisionTree (Fin n) Bool => (tightFun n).toRel x (U.eval x))
          (a := T) (hTcomp x)
      rw [herr]; exact NNReal.coe_nonneg _
  exact h1.trans (by simpa using hTdepth)

/-- **Theorem 2**: There exist universal positive constants and a threshold `N` such that for every
`n ≥ N`, the relation `f₀ = tightRel n` and promise function `g₀ = tightFun n` satisfy:
- `R_{4/9}(f₀) ∈ Θ(√n)`,
- `R_{1/3}(g₀) ∈ Θ(n)`,
- `R_{1/3}(f₀ ∘ g₀^n) ∈ Θ(n)`.

Consequently, `R_{1/3}(f₀ ∘ g₀^n) ∈ O(R_{4/9}(f₀) · √(R_{1/3}(g₀)))`, demonstrating that
Theorem 1 is tight up to constant factors. -/
theorem theorem2_tightness :
    ∃ c₁ c₂ c₃ c₄ c₅ c₆ : ℝ,
      0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧ 0 < c₄ ∧ 0 < c₅ ∧ 0 < c₆ ∧
      ∀ n : ℕ, 100 ≤ n →
        (c₁ * Real.sqrt n ≤ (randQueryComplexity (4 / 9 : ℝ≥0) (tightRel n) : ℝ) ∧
          (randQueryComplexity (4 / 9 : ℝ≥0) (tightRel n) : ℝ) ≤ c₂ * Real.sqrt n) ∧
        (c₃ * (n : ℝ) ≤ (randQueryComplexity (1 / 3 : ℝ≥0) (tightFun n).toRel : ℝ) ∧
          (randQueryComplexity (1 / 3 : ℝ≥0) (tightFun n).toRel : ℝ) ≤ c₄ * (n : ℝ)) ∧
        (c₅ * (n : ℝ) ≤
            (randQueryComplexityOn (1 / 3 : ℝ≥0) (composeRel (tightRel n) (tightFun n)) : ℝ) ∧
          (randQueryComplexityOn (1 / 3 : ℝ≥0) (composeRel (tightRel n) (tightFun n)) : ℝ) ≤
            c₆ * (n : ℝ)) := by
  refine ⟨1 / 2, 1000 * 9 * Real.sqrt 52 * Real.sqrt 1000,
    1 / 1000, 1,
    1 / (18 * Real.sqrt 52 * Real.sqrt 1000), 1000,
    by positivity, by positivity, by positivity, by positivity, by positivity, by positivity, ?_⟩
  intro n hn
  have hn4 : 4 ≤ n := by omega
  have h13i := claim13_i hn4
  have h13ii := claim13_ii hn
  have h13iii := claim13_iii_one_third hn4
  have hg_ub : (randQueryComplexity (1 / 3 : ℝ≥0) (tightFun n).toRel : ℝ) ≤ n := by
    exact_mod_cast tightFun_rand_le n
  have hcomp := theorem1_composition (tightRel_total hn4) (tightFun n)
  have hsqrt_g : Real.sqrt (n : ℝ) / Real.sqrt 1000 ≤
      Real.sqrt (randQueryComplexity (1 / 3 : ℝ≥0) (tightFun n).toRel) := by
    rw [← Real.sqrt_div (by positivity)]
    exact Real.sqrt_le_sqrt h13ii
  have hRcomp_lb : (1 / (18 * Real.sqrt 52 * Real.sqrt 1000)) * (n : ℝ) ≤
      (randQueryComplexityOn (1 / 3 : ℝ≥0) (composeRel (tightRel n) (tightFun n)) : ℝ) := by
    have hmul : (1 / (9 * Real.sqrt 52)) * ((1 / 2 : ℝ) * Real.sqrt n) *
          (Real.sqrt (n : ℝ) / Real.sqrt 1000) ≤
        (1 / (9 * Real.sqrt 52)) * (randQueryComplexity (4 / 9 : ℝ≥0) (tightRel n) : ℝ) *
          Real.sqrt (randQueryComplexity (1 / 3 : ℝ≥0) (tightFun n).toRel) := by
      have hA : (1 / (9 * Real.sqrt 52)) * ((1 / 2 : ℝ) * Real.sqrt n) ≤
          (1 / (9 * Real.sqrt 52)) * (randQueryComplexity (4 / 9 : ℝ≥0) (tightRel n) : ℝ) :=
        mul_le_mul_of_nonneg_left h13i (by positivity)
      exact mul_le_mul hA hsqrt_g (by positivity) (by positivity)
    have heq : (1 / (9 * Real.sqrt 52)) * ((1 / 2 : ℝ) * Real.sqrt n) *
          (Real.sqrt (n : ℝ) / Real.sqrt 1000) =
        (1 / (18 * Real.sqrt 52 * Real.sqrt 1000)) * (n : ℝ) := by
      have hsq : Real.sqrt n * Real.sqrt n = (n : ℝ) := Real.mul_self_sqrt (by positivity)
      calc (1 / (9 * Real.sqrt 52)) * ((1 / 2 : ℝ) * Real.sqrt n) *
              (Real.sqrt (n : ℝ) / Real.sqrt 1000)
          = (1 / (18 * Real.sqrt 52 * Real.sqrt 1000)) * (Real.sqrt n * Real.sqrt n) := by ring
        _ = (1 / (18 * Real.sqrt 52 * Real.sqrt 1000)) * (n : ℝ) := by rw [hsq]
    linarith
  have hRf_ub : (randQueryComplexity (4 / 9 : ℝ≥0) (tightRel n) : ℝ) ≤
      1000 * 9 * Real.sqrt 52 * Real.sqrt 1000 * Real.sqrt n := by
    have hpos : (0 : ℝ) < (1 / (9 * Real.sqrt 52)) * (Real.sqrt (n : ℝ) / Real.sqrt 1000) := by
      positivity
    have h1 : (randQueryComplexity (4 / 9 : ℝ≥0) (tightRel n) : ℝ) *
        ((1 / (9 * Real.sqrt 52)) * (Real.sqrt (n : ℝ) / Real.sqrt 1000)) ≤ 1000 * (n : ℝ) := by
      have hA : (1 / (9 * Real.sqrt 52)) * (randQueryComplexity (4 / 9 : ℝ≥0) (tightRel n) : ℝ) *
          (Real.sqrt (n : ℝ) / Real.sqrt 1000) ≤
        (1 / (9 * Real.sqrt 52)) * (randQueryComplexity (4 / 9 : ℝ≥0) (tightRel n) : ℝ) *
          Real.sqrt (randQueryComplexity (1 / 3 : ℝ≥0) (tightFun n).toRel) :=
        mul_le_mul_of_nonneg_left hsqrt_g (by positivity)
      linarith
    have hsq : Real.sqrt n * Real.sqrt n = (n : ℝ) := Real.mul_self_sqrt (by positivity)
    rw [← le_div_iff₀ hpos] at h1
    refine h1.trans_eq ?_
    have hne1 : Real.sqrt 52 ≠ 0 := by positivity
    have hne2 : Real.sqrt 1000 ≠ 0 := by positivity
    have hne3 : Real.sqrt n ≠ 0 := by positivity
    field_simp [hne1, hne2, hne3]
    nlinarith [hsq]
  refine ⟨⟨h13i, hRf_ub⟩, ⟨by linarith, by linarith⟩, ⟨hRcomp_lb, h13iii⟩⟩

/-! ### Joint non-vacuity witnesses -/

/-- Joint non-vacuity witness for Theorems 1, 3, 4, 5, 6, 7: the concrete pair
`(tightRel 100, tightFun 100)` is a genuine non-trivial total relation and promise Boolean
function with strictly positive complexities (`R_{4/9}(f₀) ≥ 5`, `R_{1/3}(g₀) ≥ 1/10`,
`χ(g₀) > 0`, `χ̄(g₀) ≥ RS(g₀)`, and `R_{1/3}(f₀ ∘ g₀^{100}) > 0`). -/
theorem nonvacuity_composition :
    (∀ z, ∃ a, tightRel 100 z a) ∧
    (0 < (randQueryComplexity (4 / 9 : ℝ≥0) (tightRel 100) : ℝ)) ∧
    (0 < (randQueryComplexity (1 / 3 : ℝ≥0) (tightFun 100).toRel : ℝ)) ∧
    (0 < conflictComplexity (tightFun 100)) ∧
    (0 < maxConflictComplexity (tightFun 100)) ∧
    (sabotageComplexity (tightFun 100) ≤ maxConflictComplexity (tightFun 100)) ∧
    (0 < (randQueryComplexityOn (1 / 3 : ℝ≥0) (composeRel (tightRel 100) (tightFun 100)) : ℝ)) := by
  have htot := tightRel_total (n := 100) (by norm_num)
  have hf := claim13_i (n := 100) (by norm_num)
  have hg := claim13_ii (n := 100) (by norm_num)
  have h6 := theorem6_conflict_ge_sqrt_rand (tightFun 100)
  have h3 := theorem3_maxConflict_ge_sqrt_rand (tightFun 100)
  have h5 := theorem5_maxConflict_ge_sabotage (tightFun 100)
  have h1 := theorem1_composition htot (tightFun 100)
  have hsqrt100 : (0 : ℝ) < Real.sqrt 100 := by positivity
  have hf_pos : 0 < (randQueryComplexity (4 / 9 : ℝ≥0) (tightRel 100) : ℝ) := by linarith
  have hg_pos : 0 < (randQueryComplexity (1 / 3 : ℝ≥0) (tightFun 100).toRel : ℝ) := by
    have : (100 : ℝ) / 1000 = 1 / 10 := by norm_num
    linarith
  have hsqrt_g_pos : 0 < Real.sqrt (randQueryComplexity (1 / 3 : ℝ≥0) (tightFun 100).toRel) :=
    Real.sqrt_pos.mpr hg_pos
  have hχ_pos : 0 < conflictComplexity (tightFun 100) := by
    have : 0 < (1 / Real.sqrt 52) *
        Real.sqrt (randQueryComplexity (1 / 3 : ℝ≥0) (tightFun 100).toRel) := by positivity
    linarith
  have hχbar_pos : 0 < maxConflictComplexity (tightFun 100) := by
    have : 0 < (1 / Real.sqrt 52) *
        Real.sqrt (randQueryComplexity (1 / 3 : ℝ≥0) (tightFun 100).toRel) := by positivity
    linarith
  have hcomp_pos :
      0 < (randQueryComplexityOn (1 / 3 : ℝ≥0) (composeRel (tightRel 100) (tightFun 100)) : ℝ) := by
    have : 0 < (1 / (9 * Real.sqrt 52)) *
        (randQueryComplexity (4 / 9 : ℝ≥0) (tightRel 100) : ℝ) *
        Real.sqrt (randQueryComplexity (1 / 3 : ℝ≥0) (tightFun 100).toRel) := by positivity
    linarith
  exact ⟨htot, hf_pos, hg_pos, hχ_pos, hχbar_pos, h5, hcomp_pos⟩

end Papers.lipics_icalp_2019_64
