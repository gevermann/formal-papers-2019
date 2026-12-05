module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prashantkumar Patel, "Some Approximation
   Properties of New Families of Positive Linear Operators", arXiv:1904.08635v1,
   https://arxiv.org/abs/1904.08635v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1904_08635.AbelWeights

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Abel's Finite Binomial Identity and Jain Weight Normalization

Proves Abel's finite binomial identity by polynomial differentiation and derives the Generalized
Poisson / Jain weight normalization (Eq. `(1.3)`) via Poisson-limit dominated convergence for
`0 ≤ α` and `0 ≤ β < 1` from Section 1 of Prashantkumar Patel, *Some Approximation Properties of
New Families of Positive Linear Operators* (`arXiv:1904.08635v1`, *FILOMAT*).

## Main declarations
- `Papers.arxiv_1904_08635.abel_binomial_identity`.
- `Papers.arxiv_1904_08635.jain_weight_sum_eq_one`.

## Source correspondence
- `Family_of_New_Positive_Linear_Operators_for_arxis.tex`:
  Equation `(1.3)` (Generalized Poisson / Jain normalization used for `(1.5)`).
-/

@[expose] public section

open Filter Set Topology

namespace Papers.arxiv_1904_08635

private lemma isConst_of_hasDerivAt_zero {f : ℝ → ℝ}
    (hderiv : ∀ t : ℝ, HasDerivAt f 0 t) (x y : ℝ) : f x = f y := by
  by_cases hxy : x = y
  · subst hxy; rfl
  · suffices hlt : ∀ a b : ℝ, a < b → f a = f b by
      rcases lt_or_gt_of_ne hxy with h1 | h2
      · exact hlt x y h1
      · exact (hlt y x h2).symm
    intro a b hab
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope f (fun _ ↦ 0) hab
      (fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt) (fun t _ ↦ hderiv t)
    have hsub : f b - f a = 0 :=
      (div_eq_zero_iff.mp hc.symm).resolve_right (sub_ne_zero.mpr hab.ne')
    exact (sub_eq_zero.mp hsub).symm

private lemma hasDerivAt_x_mul_shift_pow_succ (m : ℕ) (z x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ t * (t + ((m + 2 : ℕ) : ℝ) * z) ^ (m + 1))
      (((m + 2 : ℕ) : ℝ) * (x + z) * (x + ((m + 2 : ℕ) : ℝ) * z) ^ m) x := by
  have hd1 : HasDerivAt (fun t : ℝ ↦ t) 1 x := hasDerivAt_id x
  have hd2 : HasDerivAt (fun t : ℝ ↦ (t + ((m + 2 : ℕ) : ℝ) * z) ^ (m + 1))
      (((m + 1 : ℕ) : ℝ) * (x + ((m + 2 : ℕ) : ℝ) * z) ^ m * 1) x := by
    have h := ((hasDerivAt_id x).add_const (((m + 2 : ℕ) : ℝ) * z)).pow (m + 1)
    simp only [Nat.add_sub_cancel] at h
    exact h
  refine (hd1.mul hd2).congr_deriv ?_
  rw [pow_succ (x + ((m + 2 : ℕ) : ℝ) * z) m]
  push_cast
  ring

private lemma choose_mul_succ_eq (n m : ℕ) :
    (n + 1).choose (m + 1) * (m + 1) = (n + 1) * n.choose m := by
  induction n generalizing m with
  | zero =>
    rcases m with _ | m
    · simp
    · rw [Nat.choose_eq_zero_of_lt (by omega : 0 + 1 < m + 1 + 1),
        Nat.choose_eq_zero_of_lt (by omega : 0 < m + 1)]
      simp
  | succ n ih =>
    rcases m with _ | m
    · simp
    · have hm0 := ih m
      have hm1 := ih (m + 1)
      rw [Nat.choose_succ_succ n m] at hm0
      rw [Nat.choose_succ_succ n (m + 1)] at hm1
      rw [Nat.choose_succ_succ (n + 1) (m + 1), Nat.choose_succ_succ n m,
        Nat.choose_succ_succ n (m + 1)]
      simp only [Nat.succ_eq_add_one] at hm0 hm1 ⊢
      linarith

/-- Abel's finite binomial identity:
`(x + y + n z)^n = (y + n z)^n + ∑_{k=1}^n \binom{n}{k} x (x + k z)^{k-1} (y + (n - k) z)^{n - k}`.
-/
theorem abel_binomial_identity :
    ∀ (n : ℕ) (x y z : ℝ),
      (x + y + (n : ℝ) * z) ^ n =
        (y + (n : ℝ) * z) ^ n +
          ∑ k ∈ Finset.Icc 1 n,
            (n.choose k : ℝ) * x * (x + (k : ℝ) * z) ^ (k - 1) *
              (y + ((n - k : ℕ) : ℝ) * z) ^ (n - k) := by
  intro n
  induction n with
  | zero => intro x y z; simp
  | succ n ih =>
    intro x y z
    let lhs : ℝ → ℝ := fun t ↦ (t + y + ((n + 1 : ℕ) : ℝ) * z) ^ (n + 1)
    let rhs : ℝ → ℝ := fun t ↦
      (y + ((n + 1 : ℕ) : ℝ) * z) ^ (n + 1) +
        ∑ k ∈ Finset.Icc 1 (n + 1),
          ((n + 1).choose k : ℝ) * t * (t + (k : ℝ) * z) ^ (k - 1) *
            (y + ((n + 1 - k : ℕ) : ℝ) * z) ^ (n + 1 - k)
    have h0 : rhs 0 - lhs 0 = 0 := by
      dsimp [lhs, rhs]
      simp [Finset.sum_eq_zero]
    have hderiv : ∀ t : ℝ, HasDerivAt (fun s ↦ rhs s - lhs s) 0 t := by
      intro t
      have hlhs : HasDerivAt lhs
          (((n + 1 : ℕ) : ℝ) * (t + y + ((n + 1 : ℕ) : ℝ) * z) ^ n) t := by
        have hbase : HasDerivAt (fun s : ℝ ↦ s + y + ((n + 1 : ℕ) : ℝ) * z) 1 t :=
          ((hasDerivAt_id t).add_const y).add_const (((n + 1 : ℕ) : ℝ) * z)
        have hpow := hbase.pow (n + 1)
        simp only [Nat.add_sub_cancel, mul_one] at hpow
        exact hpow
      have hterm_ge2 : ∀ k : ℕ, 2 ≤ k →
          HasDerivAt
            (fun s : ℝ ↦
              ((n + 1).choose k : ℝ) * s * (s + (k : ℝ) * z) ^ (k - 1) *
                (y + ((n + 1 - k : ℕ) : ℝ) * z) ^ (n + 1 - k))
            (((n + 1 : ℕ) : ℝ) * (n.choose (k - 1) : ℝ) * (t + z) *
              (t + (k : ℝ) * z) ^ (k - 2) *
              (y + ((n + 1 - k : ℕ) : ℝ) * z) ^ (n + 1 - k)) t := by
        intro k hk2
        obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
        have hbase := (hasDerivAt_x_mul_shift_pow_succ m z t).const_mul ((n + 1).choose (m + 2) : ℝ)
        have hconst := hbase.mul_const
          ((y + ((n + 1 - (m + 2) : ℕ) : ℝ) * z) ^ (n + 1 - (m + 2)))
        have hchoose : ((n + 1).choose (m + 2) : ℝ) * ((m + 2 : ℕ) : ℝ) =
            ((n + 1 : ℕ) : ℝ) * (n.choose (m + 1) : ℝ) := by
          exact_mod_cast choose_mul_succ_eq n (m + 1)
        rw [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        convert hconst using 1
        · ext s
          rw [pow_succ (s + ((m + 2 : ℕ) : ℝ) * z) m]
          ring
        · calc
            ((n + 1 : ℕ) : ℝ) * (n.choose (m + 1) : ℝ) * (t + z) *
                (t + ((m + 2 : ℕ) : ℝ) * z) ^ m *
                (y + ((n + 1 - (m + 2) : ℕ) : ℝ) * z) ^ (n + 1 - (m + 2))
              = (((n + 1).choose (m + 2) : ℝ) * ((m + 2 : ℕ) : ℝ)) * (t + z) *
                  (t + ((m + 2 : ℕ) : ℝ) * z) ^ m *
                  (y + ((n + 1 - (m + 2) : ℕ) : ℝ) * z) ^ (n + 1 - (m + 2)) := by
                rw [hchoose]
            _ = ((n + 1).choose (m + 2) : ℝ) *
                  (((m + 2 : ℕ) : ℝ) * (t + z) * (t + ((m + 2 : ℕ) : ℝ) * z) ^ m) *
                  (y + ((n + 1 - (m + 2) : ℕ) : ℝ) * z) ^ (n + 1 - (m + 2)) := by
                ring
      have hsum_deriv_aux : ∀ m : ℕ,
          HasDerivAt
            (fun s : ℝ ↦ ∑ k ∈ Finset.Icc 2 m,
              ((n + 1).choose k : ℝ) * s * (s + (k : ℝ) * z) ^ (k - 1) *
                (y + ((n + 1 - k : ℕ) : ℝ) * z) ^ (n + 1 - k))
            (∑ k ∈ Finset.Icc 2 m,
              ((n + 1 : ℕ) : ℝ) * (n.choose (k - 1) : ℝ) * (t + z) *
                (t + (k : ℝ) * z) ^ (k - 2) *
                (y + ((n + 1 - k : ℕ) : ℝ) * z) ^ (n + 1 - k)) t := by
        intro m
        induction m with
        | zero =>
          rw [Finset.Icc_eq_empty_of_lt (by omega : 0 < 2), Finset.sum_empty]
          exact hasDerivAt_const t 0
        | succ m ihm =>
          by_cases hm1 : m + 1 < 2
          · rw [Finset.Icc_eq_empty_of_lt hm1, Finset.sum_empty]
            exact hasDerivAt_const t 0
          · have hstep : ∀ g : ℕ → ℝ,
                ∑ k ∈ Finset.Icc 2 (m + 1), g k = (∑ k ∈ Finset.Icc 2 m, g k) + g (m + 1) :=
              fun g ↦ Finset.sum_Icc_succ_top (by omega : 2 ≤ m + 1) g
            have hcomb := ihm.add (hterm_ge2 (m + 1) (by omega))
            have hstep_r := hstep (fun k ↦
              ((n + 1 : ℕ) : ℝ) * (n.choose (k - 1) : ℝ) * (t + z) *
                (t + (k : ℝ) * z) ^ (k - 2) *
                (y + ((n + 1 - k : ℕ) : ℝ) * z) ^ (n + 1 - k))
            rw [← hstep_r] at hcomb
            refine hcomb.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
            dsimp only [Pi.add_apply]
            rw [hstep]
      have hterm1 :
          HasDerivAt
            (fun s : ℝ ↦
              ((n + 1).choose 1 : ℝ) * s * (s + (1 : ℕ) * z) ^ (1 - 1) *
                (y + ((n + 1 - 1 : ℕ) : ℝ) * z) ^ (n + 1 - 1))
            (((n + 1 : ℕ) : ℝ) * (y + (n : ℝ) * z) ^ n) t := by
        have hlin : (fun s : ℝ ↦
            ((n + 1).choose 1 : ℝ) * s * (s + (1 : ℕ) * z) ^ (1 - 1) *
              (y + ((n + 1 - 1 : ℕ) : ℝ) * z) ^ (n + 1 - 1)) =
            fun s : ℝ ↦ (((n + 1 : ℕ) : ℝ) * (y + (n : ℝ) * z) ^ n) * s := by
          ext s; simp; ring
        rw [hlin]
        simpa using (hasDerivAt_id t).const_mul (((n + 1 : ℕ) : ℝ) * (y + (n : ℝ) * z) ^ n)
      have hsum_split : ∀ g : ℕ → ℝ,
          ∑ k ∈ Finset.Icc 1 (n + 1), g k = g 1 + ∑ k ∈ Finset.Icc 2 (n + 1), g k := by
        intro g
        have hIcc : Finset.Icc 1 (n + 1) = insert 1 (Finset.Icc 2 (n + 1)) := by
          ext k; simp [Finset.mem_Icc]; omega
        rw [hIcc, Finset.sum_insert (by simp)]
      have hsum_deriv :
          HasDerivAt
            (fun s : ℝ ↦ ∑ k ∈ Finset.Icc 1 (n + 1),
              ((n + 1).choose k : ℝ) * s * (s + (k : ℝ) * z) ^ (k - 1) *
                (y + ((n + 1 - k : ℕ) : ℝ) * z) ^ (n + 1 - k))
            (((n + 1 : ℕ) : ℝ) * (y + (n : ℝ) * z) ^ n +
              ∑ k ∈ Finset.Icc 2 (n + 1),
                ((n + 1 : ℕ) : ℝ) * (n.choose (k - 1) : ℝ) * (t + z) *
                  (t + (k : ℝ) * z) ^ (k - 2) *
                  (y + ((n + 1 - k : ℕ) : ℝ) * z) ^ (n + 1 - k)) t := by
        refine (hterm1.add (hsum_deriv_aux (n + 1))).congr_of_eventuallyEq
          (Eventually.of_forall fun s ↦ ?_)
        dsimp only [Pi.add_apply]
        rw [hsum_split]
      have hrhs : HasDerivAt rhs
          (((n + 1 : ℕ) : ℝ) * (y + (n : ℝ) * z) ^ n +
            ∑ k ∈ Finset.Icc 2 (n + 1),
              ((n + 1 : ℕ) : ℝ) * (n.choose (k - 1) : ℝ) * (t + z) *
                (t + (k : ℝ) * z) ^ (k - 2) *
                (y + ((n + 1 - k : ℕ) : ℝ) * z) ^ (n + 1 - k)) t := by
        have h1 := (hasDerivAt_const t ((y + ((n + 1 : ℕ) : ℝ) * z) ^ (n + 1))).add hsum_deriv
        rw [zero_add] at h1
        exact h1
      have hsum_eq :
          ((n + 1 : ℕ) : ℝ) * (y + (n : ℝ) * z) ^ n +
            (∑ k ∈ Finset.Icc 2 (n + 1),
              ((n + 1 : ℕ) : ℝ) * (n.choose (k - 1) : ℝ) * (t + z) *
                (t + (k : ℝ) * z) ^ (k - 2) *
                (y + ((n + 1 - k : ℕ) : ℝ) * z) ^ (n + 1 - k)) =
            ((n + 1 : ℕ) : ℝ) * (t + y + ((n + 1 : ℕ) : ℝ) * z) ^ n := by
        have hfac :
            (∑ k ∈ Finset.Icc 2 (n + 1),
              ((n + 1 : ℕ) : ℝ) * (n.choose (k - 1) : ℝ) * (t + z) *
                (t + (k : ℝ) * z) ^ (k - 2) *
                (y + ((n + 1 - k : ℕ) : ℝ) * z) ^ (n + 1 - k)) =
              ((n + 1 : ℕ) : ℝ) *
                ∑ j ∈ Finset.Icc 1 n,
                  (n.choose j : ℝ) * (t + z) * ((t + z) + (j : ℝ) * z) ^ (j - 1) *
                    (y + ((n - j : ℕ) : ℝ) * z) ^ (n - j) := by
          rw [Finset.mul_sum]
          refine Finset.sum_bij (fun k _ ↦ k - 1) ?_ ?_ ?_ ?_
          · intro k hk; rw [Finset.mem_Icc] at hk ⊢; omega
          · intro a ha b hb hab; rw [Finset.mem_Icc] at ha hb; omega
          · intro j hj; rw [Finset.mem_Icc] at hj
            refine ⟨j + 1, ?_, by omega⟩; rw [Finset.mem_Icc]; omega
          · intro k hk
            rw [Finset.mem_Icc] at hk
            obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
            rw [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega,
              show m + 1 - 1 = m by omega, show n + 1 - (m + 2) = n - (m + 1) by omega]
            have harg1 : t + ((m + 2 : ℕ) : ℝ) * z = (t + z) + ((m + 1 : ℕ) : ℝ) * z := by
              push_cast; ring
            rw [harg1]
            ring
        rw [hfac, ← mul_add]
        congr 1
        have hih := ih (t + z) y z
        have hshift : (t + z) + y + (n : ℝ) * z = t + y + ((n + 1 : ℕ) : ℝ) * z := by
          push_cast; ring
        rw [hshift] at hih
        exact hih.symm
      have hsub := hrhs.sub hlhs
      rw [hsum_eq, sub_self] at hsub
      exact hsub
    have hconst : rhs x - lhs x = 0 := (isConst_of_hasDerivAt_zero hderiv x 0).trans h0
    exact (sub_eq_zero.mp hconst).symm

private lemma choose_mul_pow_ratio_le_one {n k : ℕ} (hkn : k ≤ n) (hn : 1 ≤ n) :
    (n.choose k : ℝ) * (((k : ℝ) / (n : ℝ)) ^ k) * ((1 - (k : ℝ) / (n : ℝ)) ^ (n - k)) ≤ 1 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_le : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hkn
  have h1 : 0 ≤ (k : ℝ) / (n : ℝ) := by positivity
  have h2 : 0 ≤ 1 - (k : ℝ) / (n : ℝ) := sub_nonneg.mpr ((div_le_one hn_pos).mpr hk_le)
  have hbin := add_pow ((k : ℝ) / (n : ℝ)) (1 - (k : ℝ) / (n : ℝ)) n
  rw [add_sub_cancel, one_pow] at hbin
  have hmem : k ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hkn)
  have hsingle := Finset.single_le_sum
    (f := fun m ↦ ((k : ℝ) / (n : ℝ)) ^ m * (1 - (k : ℝ) / (n : ℝ)) ^ (n - m) * (n.choose m : ℝ))
    (fun m _ ↦ by positivity) hmem
  rw [← hbin] at hsingle
  calc
    (n.choose k : ℝ) * (((k : ℝ) / (n : ℝ)) ^ k) * ((1 - (k : ℝ) / (n : ℝ)) ^ (n - k))
      = ((k : ℝ) / (n : ℝ)) ^ k * (1 - (k : ℝ) / (n : ℝ)) ^ (n - k) * (n.choose k : ℝ) := by ring
    _ ≤ 1 := hsingle

private lemma tendsto_one_add_div_pow_exp (x : ℝ) :
    Tendsto (fun n : ℕ ↦ (1 + x / (n : ℝ)) ^ n) atTop (𝓝 (Real.exp x)) := by
  have hslope : Tendsto (fun h : ℝ ↦ (Real.log (1 + h) - Real.log 1) / h) (𝓝[≠] 0) (𝓝 1) := by
    have hd : HasDerivAt (fun h : ℝ ↦ Real.log (1 + h)) 1 (0 : ℝ) := by
      have h1 : HasDerivAt (fun h : ℝ ↦ Real.log (1 + h)) ((1 + (0 : ℝ))⁻¹ * 1) (0 : ℝ) :=
        (Real.hasDerivAt_log (by norm_num : (1 + (0 : ℝ)) ≠ 0)).comp (0 : ℝ)
          ((hasDerivAt_id (0 : ℝ)).const_add 1)
      convert h1 using 1
      norm_num
    have hts := hd.tendsto_slope_zero
    simpa only [smul_eq_mul, zero_add, add_zero, div_eq_inv_mul] using hts
  have hseq_h : Tendsto (fun n : ℕ ↦ x / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  by_cases hx0 : x = 0
  · subst hx0; simp
  · have hseq_nhds : Tendsto (fun n : ℕ ↦ x / (n : ℝ)) atTop (𝓝[≠] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨hseq_h, ?_⟩
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      exact div_ne_zero hx0 hn_ne
    have hlog_quot :
        Tendsto (fun n : ℕ ↦ x * ((Real.log (1 + x / (n : ℝ)) - Real.log 1) / (x / (n : ℝ))))
          atTop (𝓝 (x * 1)) :=
      (hslope.comp hseq_nhds).const_mul x
    rw [mul_one] at hlog_quot
    have hexp_lim :
        Tendsto
          (fun n : ℕ ↦ Real.exp (x * ((Real.log (1 + x / (n : ℝ)) - Real.log 1) / (x / (n : ℝ)))))
          atTop (𝓝 (Real.exp x)) :=
      Real.continuous_exp.continuousAt.tendsto.comp hlog_quot
    refine hexp_lim.congr' ?_
    filter_upwards [eventually_ge_atTop (Nat.ceil (|x| + 1) + 1)] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have h1x_pos : 0 < 1 + x / (n : ℝ) := by
      have hceil : |x| < (n : ℝ) := by
        have := Nat.le_ceil (|x| + 1)
        have hle : (Nat.ceil (|x| + 1) + 1 : ℕ) ≤ n := hn
        have hle' : ((Nat.ceil (|x| + 1) + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hle
        push_cast at hle'; linarith
      have habs_lt : |x / (n : ℝ)| < 1 := by
        rw [abs_div, Nat.abs_cast, div_lt_one hn_pos]; exact hceil
      linarith [(abs_lt.mp habs_lt).1]
    simp only [Real.log_one, sub_zero]
    have harg : x * (Real.log (1 + x / (n : ℝ)) / (x / (n : ℝ))) =
        (n : ℝ) * Real.log (1 + x / (n : ℝ)) := by
      field_simp [hx0, hn_pos.ne']
    rw [harg, Real.exp_nat_mul, Real.exp_log h1x_pos]

private lemma tendsto_one_sub_div_pow_sub_const (c : ℝ) (k : ℕ) :
    Tendsto (fun n : ℕ ↦ (1 - c / (n : ℝ)) ^ (n - k)) atTop (𝓝 (Real.exp (-c))) := by
  have hbase : Tendsto (fun n : ℕ ↦ (1 + (-c) / (n : ℝ)) ^ n) atTop (𝓝 (Real.exp (-c))) :=
    tendsto_one_add_div_pow_exp (-c)
  have hratio : Tendsto (fun n : ℕ ↦ (1 + (-c) / (n : ℝ)) ^ k) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ ↦ 1 + (-c) / (n : ℝ)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    simpa using h1.pow k
  have hquot :
      Tendsto (fun n : ℕ ↦ ((1 + (-c) / (n : ℝ)) ^ n) / ((1 + (-c) / (n : ℝ)) ^ k))
        atTop (𝓝 (Real.exp (-c) / 1)) :=
    hbase.div hratio one_ne_zero
  rw [div_one] at hquot
  refine hquot.congr' ?_
  filter_upwards [eventually_ge_atTop (max k (Nat.ceil (|c| + 1) + 1))] with n hn
  have hkn : k ≤ n := (le_max_left _ _).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hne : 1 + (-c) / (n : ℝ) ≠ 0 := by
    have hc_lt : |c| < (n : ℝ) := by
      have hceil : |c| < (Nat.ceil (|c| + 1) + 1 : ℕ) := by
        have := Nat.le_ceil (|c| + 1)
        push_cast; linarith
      exact hceil.trans_le (Nat.cast_le.mpr ((le_max_right _ _).trans hn))
    have hdiv_lt : |(-c) / (n : ℝ)| < 1 := by
      rw [abs_div, abs_neg, Nat.abs_cast, div_lt_one hn_pos]
      exact hc_lt
    linarith [(abs_lt.mp hdiv_lt).1]
  have hpow : (1 + (-c) / (n : ℝ)) ^ n =
      (1 + (-c) / (n : ℝ)) ^ (n - k) * (1 + (-c) / (n : ℝ)) ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hkn]
  rw [sub_eq_add_neg, ← neg_div, hpow, mul_div_cancel_right₀ _ (pow_ne_zero k hne)]

private lemma tendsto_tsum_of_dom {term : ℕ → ℕ → ℝ} {dom lim : ℕ → ℝ}
    (hnonneg : ∀ n m, 0 ≤ term n m)
    (hdom : Summable dom)
    (hle : ∀ n m, term n m ≤ dom m)
    (hpt : ∀ m, Tendsto (fun n ↦ term n m) atTop (𝓝 (lim m))) :
    Tendsto (fun n ↦ ∑' m, term n m) atTop (𝓝 (∑' m, lim m)) := by
  have hlim_nonneg : ∀ m, 0 ≤ lim m := fun m ↦ ge_of_tendsto' (hpt m) (fun n ↦ hnonneg n m)
  have hlim_le : ∀ m, lim m ≤ dom m := fun m ↦ le_of_tendsto' (hpt m) (fun n ↦ hle n m)
  have hlim_sum : Summable lim := Summable.of_nonneg_of_le hlim_nonneg hlim_le hdom
  have hterm_sum : ∀ n, Summable (term n) :=
    fun n ↦ Summable.of_nonneg_of_le (hnonneg n) (hle n) hdom
  rw [Metric.tendsto_atTop]
  intro ε hε
  have htail_dom : Tendsto (fun K : ℕ ↦ ∑' m : ℕ, dom (m + K)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun K : ℕ ↦ (∑ k ∈ Finset.range K, dom k) + ∑' m : ℕ, dom (m + K))
        atTop (𝓝 (∑' k, dom k)) := by
      simp_rw [hdom.sum_add_tsum_nat_add]; exact tendsto_const_nhds
    have h2 := hdom.hasSum.tendsto_sum_nat
    simpa using h1.sub h2
  have htail_lim : Tendsto (fun K : ℕ ↦ ∑' m : ℕ, lim (m + K)) atTop (𝓝 0) := by
    refine squeeze_zero (fun K ↦ tsum_nonneg fun m ↦ hlim_nonneg (m + K)) (fun K ↦ ?_) htail_dom
    exact ((summable_nat_add_iff K).mpr hlim_sum).tsum_le_tsum
      (fun m ↦ hlim_le (m + K)) ((summable_nat_add_iff K).mpr hdom)
  obtain ⟨K₁, hK₁⟩ := (Metric.tendsto_atTop.mp htail_dom) (ε / 3) (by positivity)
  obtain ⟨K₂, hK₂⟩ := (Metric.tendsto_atTop.mp htail_lim) (ε / 3) (by positivity)
  let K : ℕ := max K₁ K₂
  have hK_dom : ∑' m : ℕ, dom (m + K) < ε / 3 := by
    have hd := hK₁ K (le_max_left _ _)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun m ↦
      (hnonneg 0 (m + K)).trans (hle 0 (m + K)))] at hd
  have hK_lim : ∑' m : ℕ, lim (m + K) < ε / 3 := by
    have hd := hK₂ K (le_max_right _ _)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun m ↦ hlim_nonneg (m + K))] at hd
  have hfin_lim : Tendsto (fun n : ℕ ↦ ∑ m ∈ Finset.range K, term n m) atTop
      (𝓝 (∑ m ∈ Finset.range K, lim m)) := by
    induction K with
    | zero => simp
    | succ r ih =>
      simp_rw [Finset.sum_range_succ]
      exact ih.add (hpt r)
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hfin_lim) (ε / 3) (by positivity)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq]
  have hfin_dist := hN n hn
  rw [Real.dist_eq] at hfin_dist
  have hs_n := (hterm_sum n).sum_add_tsum_nat_add K
  have hs_l := hlim_sum.sum_add_tsum_nat_add K
  have htail_n_nonneg : 0 ≤ ∑' m : ℕ, term n (m + K) := tsum_nonneg fun m ↦ hnonneg n (m + K)
  have htail_l_nonneg : 0 ≤ ∑' m : ℕ, lim (m + K) := tsum_nonneg fun m ↦ hlim_nonneg (m + K)
  have htail_n_le : ∑' m : ℕ, term n (m + K) ≤ ∑' m : ℕ, dom (m + K) :=
    ((summable_nat_add_iff K).mpr (hterm_sum n)).tsum_le_tsum
      (fun m ↦ hle n (m + K)) ((summable_nat_add_iff K).mpr hdom)
  rw [abs_lt] at hfin_dist ⊢
  constructor <;> linarith

/-- Normalization of the Generalized Poisson / Jain weights `(1.3)` for `0 ≤ α`
and `0 ≤ β < 1`. -/
theorem jain_weight_sum_eq_one {α β : ℝ} (hα : 0 ≤ α) (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    Real.exp (-α) +
      ∑' m : ℕ,
        (α * (α + β * ((m + 1 : ℕ) : ℝ)) ^ m / ((m + 1).factorial : ℝ)) *
          Real.exp (-(α + β * ((m + 1 : ℕ) : ℝ))) = 1 := by
  let N₀ : ℕ := max 1 (Nat.ceil (α / (1 - β)) + 1)
  have hN₀_one : 1 ≤ N₀ := le_max_left _ _
  let term : ℕ → ℕ → ℝ := fun n m ↦
    if hm : m + 1 ≤ n + N₀ then
      (((n + N₀).choose (m + 1) : ℝ) * (α / ((n + N₀ : ℕ) : ℝ)) *
        ((α + β * ((m + 1 : ℕ) : ℝ)) / ((n + N₀ : ℕ) : ℝ)) ^ m *
        (1 - (α + β * ((m + 1 : ℕ) : ℝ)) / ((n + N₀ : ℕ) : ℝ)) ^ ((n + N₀) - (m + 1)))
    else 0
  have hN_bound : ∀ (n m : ℕ), m + 1 ≤ n + N₀ →
      α + β * ((m + 1 : ℕ) : ℝ) ≤ ((n + N₀ : ℕ) : ℝ) := by
    intro n m hm
    have h1 : α + β * ((m + 1 : ℕ) : ℝ) ≤ α + β * ((n + N₀ : ℕ) : ℝ) :=
      add_le_add_right (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hm) hβ0) α
    have h2 : α / (1 - β) ≤ ((n + N₀ : ℕ) : ℝ) := by
      have hceil : α / (1 - β) ≤ (Nat.ceil (α / (1 - β)) : ℝ) := Nat.le_ceil _
      have hle_n0 : (Nat.ceil (α / (1 - β)) : ℝ) ≤ (N₀ : ℝ) := by
        exact_mod_cast (le_add_right (le_refl (Nat.ceil (α / (1 - β)))) :
          Nat.ceil (α / (1 - β)) ≤ Nat.ceil (α / (1 - β)) + 1).trans (le_max_right 1 _)
      exact (hceil.trans hle_n0).trans (Nat.cast_le.mpr (Nat.le_add_left N₀ n))
    have h3 : α ≤ ((n + N₀ : ℕ) : ℝ) * (1 - β) := (div_le_iff₀ (sub_pos.mpr hβ1)).mp h2
    linarith
  have hid : ∀ n : ℕ,
      (1 - α / ((n + N₀ : ℕ) : ℝ)) ^ (n + N₀) + ∑ m ∈ Finset.range (n + N₀), term n m = 1 := by
    intro n
    let M : ℕ := n + N₀
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by dsimp [M]; omega)
    have habel := abel_binomial_identity M (α / (M : ℝ))
      (1 - (α + (M : ℝ) * β) / (M : ℝ)) (β / (M : ℝ))
    have hlhs1 : α / (M : ℝ) + (1 - (α + (M : ℝ) * β) / (M : ℝ)) +
        (M : ℝ) * (β / (M : ℝ)) = 1 := by
      field_simp [hM_pos.ne']; ring
    have hrhs0 : 1 - (α + (M : ℝ) * β) / (M : ℝ) + (M : ℝ) * (β / (M : ℝ)) =
        1 - α / (M : ℝ) := by
      field_simp [hM_pos.ne']; ring
    rw [hlhs1, one_pow, hrhs0] at habel
    dsimp [M] at habel
    refine Eq.trans ?_ habel.symm
    congr 1
    refine Finset.sum_bij (fun m _ ↦ m + 1) ?_ ?_ ?_ ?_
    · intro m hm; rw [Finset.mem_range] at hm; rw [Finset.mem_Icc]; omega
    · intro a _ b _ hab; omega
    · intro k hk; rw [Finset.mem_Icc] at hk
      refine ⟨k - 1, ?_, by omega⟩; rw [Finset.mem_range]; omega
    · intro m hm
      rw [Finset.mem_range] at hm
      dsimp [term]
      split_ifs with hlt
      · have harg1 : α / ((n + N₀ : ℕ) : ℝ) + ((m + 1 : ℕ) : ℝ) * (β / ((n + N₀ : ℕ) : ℝ)) =
            (α + β * ((m + 1 : ℕ) : ℝ)) / ((n + N₀ : ℕ) : ℝ) := by
          field_simp [hM_pos.ne']
        have harg2 : 1 - (α + ((n + N₀ : ℕ) : ℝ) * β) / ((n + N₀ : ℕ) : ℝ) +
            (((n + N₀) - (m + 1) : ℕ) : ℝ) * (β / ((n + N₀ : ℕ) : ℝ)) =
            1 - (α + β * ((m + 1 : ℕ) : ℝ)) / ((n + N₀ : ℕ) : ℝ) := by
          rw [Nat.cast_sub (by omega : m + 1 ≤ n + N₀)]
          field_simp [hM_pos.ne']; ring
        rw [harg1, harg2]
      · omega
  let dom : ℕ → ℝ := fun m ↦
    α * ((α / ((m + 1 : ℕ) : ℝ) + β) * Real.exp (1 - β)) ^ m * Real.exp (1 - β) /
      ((m + 1 : ℕ) : ℝ)
  have hdom_summable : Summable dom := by
    have hbase : β * Real.exp (1 - β) < 1 := beta_mul_exp_one_sub_lt_one hβ0 hβ1
    let ρ : ℝ := (1 + β * Real.exp (1 - β)) / 2
    have hρ0 : 0 < ρ := by dsimp [ρ]; positivity
    have hρ1 : ρ < 1 := by dsimp [ρ]; linarith
    have hρ_gt : β * Real.exp (1 - β) < ρ := by dsimp [ρ]; linarith
    obtain ⟨K, hK⟩ := exists_nat_gt (α * Real.exp (1 - β) / (ρ - β * Real.exp (1 - β)))
    have hgeom : Summable fun m : ℕ ↦ (α * Real.exp (1 - β)) * ρ ^ m :=
      (summable_geometric_of_lt_one hρ0.le hρ1).mul_left _
    rw [← summable_nat_add_iff K] at hgeom ⊢
    refine Summable.of_nonneg_of_le (fun m ↦ by dsimp [dom]; positivity) (fun m ↦ ?_) hgeom
    dsimp [dom]
    have hm1_pos : (0 : ℝ) < ((m + K + 1 : ℕ) : ℝ) := by positivity
    have hm1_ge_one : (1 : ℝ) ≤ ((m + K + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 1 ≤ m + K + 1)
    have hle_ρ : (α / ((m + K + 1 : ℕ) : ℝ) + β) * Real.exp (1 - β) ≤ ρ := by
      have hK_le : (K : ℝ) < ((m + K + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : K < m + K + 1)
      have h1 : α * Real.exp (1 - β) <
          (ρ - β * Real.exp (1 - β)) * ((m + K + 1 : ℕ) : ℝ) := by
        rw [← div_lt_iff₀' (sub_pos.mpr hρ_gt)]
        exact hK.trans hK_le
      have h2 : α / ((m + K + 1 : ℕ) : ℝ) * Real.exp (1 - β) < ρ - β * Real.exp (1 - β) := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ hm1_pos]
        exact h1
      linarith [show (α / ((m + K + 1 : ℕ) : ℝ) + β) * Real.exp (1 - β) =
        α / ((m + K + 1 : ℕ) : ℝ) * Real.exp (1 - β) + β * Real.exp (1 - β) by ring]
    calc
      α * ((α / ((m + K + 1 : ℕ) : ℝ) + β) * Real.exp (1 - β)) ^ (m + K) * Real.exp (1 - β) /
          ((m + K + 1 : ℕ) : ℝ)
        ≤ α * ((α / ((m + K + 1 : ℕ) : ℝ) + β) * Real.exp (1 - β)) ^ (m + K) * Real.exp (1 - β) :=
          div_le_self (by positivity) hm1_ge_one
      _ = (α * Real.exp (1 - β)) *
            ((α / ((m + K + 1 : ℕ) : ℝ) + β) * Real.exp (1 - β)) ^ (m + K) := by ring
      _ ≤ (α * Real.exp (1 - β)) * ρ ^ (m + K) :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity) hle_ρ _) (by positivity)
  have hterm_nonneg : ∀ (n m : ℕ), 0 ≤ term n m := by
    intro n m; dsimp [term]; split_ifs with hm
    · have hM_pos : (0 : ℝ) < ((n + N₀ : ℕ) : ℝ) := by positivity
      have hub := hN_bound n m hm
      have hbase : 0 ≤ 1 - (α + β * ((m + 1 : ℕ) : ℝ)) / ((n + N₀ : ℕ) : ℝ) :=
        sub_nonneg.mpr ((div_le_one hM_pos).mpr hub)
      positivity
    · exact le_rfl
  have hterm_le_dom : ∀ (n m : ℕ), term n m ≤ dom m := by
    intro n m
    dsimp [term]
    split_ifs with hm
    · let M : ℕ := n + N₀
      let k : ℕ := m + 1
      have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by dsimp [M]; omega)
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by dsimp [k]; omega)
      have hub := hN_bound n m hm
      have hbase_nonneg : 0 ≤ 1 - (α + β * (k : ℝ)) / (M : ℝ) :=
        sub_nonneg.mpr ((div_le_one hM_pos).mpr hub)
      have htail_bound :
          (1 - (α + β * (k : ℝ)) / (M : ℝ)) ^ (M - k) ≤
            (1 - (k : ℝ) / (M : ℝ)) ^ (M - k) * Real.exp ((1 - β) * (k : ℝ)) := by
        by_cases hkn : k = M
        · rw [hkn, Nat.sub_self, pow_zero, pow_zero, one_mul]
          exact Real.one_le_exp (by positivity)
        · have hlt : k < M := lt_of_le_of_ne hm hkn
          have hMk_pos : (0 : ℝ) < ((M - k : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hlt)
          have h1k_pos : 0 < 1 - (k : ℝ) / (M : ℝ) := by
            rw [sub_pos, div_lt_one hM_pos]; exact_mod_cast hlt
          have hquot_le :
              (1 - (α + β * (k : ℝ)) / (M : ℝ)) / (1 - (k : ℝ) / (M : ℝ)) ≤
                Real.exp ((1 - β) * (k : ℝ) / ((M - k : ℕ) : ℝ)) := by
            have hstep1 :
                (1 - (α + β * (k : ℝ)) / (M : ℝ)) / (1 - (k : ℝ) / (M : ℝ)) ≤
                  1 + (1 - β) * (k : ℝ) / ((M - k : ℕ) : ℝ) := by
              rw [div_le_iff₀ h1k_pos, Nat.cast_sub hm]
              have hclear : (1 + (1 - β) * (k : ℝ) / ((M : ℝ) - (k : ℝ))) *
                  (1 - (k : ℝ) / (M : ℝ)) =
                  1 - β * (k : ℝ) / (M : ℝ) := by
                have hsub_ne : (M : ℝ) - (k : ℝ) ≠ 0 :=
                  sub_ne_zero.mpr (by exact_mod_cast hlt.ne')
                field_simp [hM_pos.ne', hsub_ne]; ring
              rw [hclear]
              have : β * (k : ℝ) / (M : ℝ) ≤ (α + β * (k : ℝ)) / (M : ℝ) :=
                div_le_div_of_nonneg_right (by linarith) hM_pos.le
              linarith
            exact hstep1.trans (by
              have := Real.add_one_le_exp ((1 - β) * (k : ℝ) / ((M - k : ℕ) : ℝ))
              linarith)
          have hpow := pow_le_pow_left₀ (div_nonneg hbase_nonneg h1k_pos.le) hquot_le (M - k)
          rw [div_pow, div_le_iff₀ (pow_pos h1k_pos _), ← Real.exp_nat_mul] at hpow
          have hexp_arg : ((M - k : ℕ) : ℝ) * ((1 - β) * (k : ℝ) / ((M - k : ℕ) : ℝ)) =
              (1 - β) * (k : ℝ) := mul_div_cancel₀ _ hMk_pos.ne'
          rw [hexp_arg] at hpow
          exact hpow.trans_eq (mul_comm _ _)
      have hbin := choose_mul_pow_ratio_le_one hm (by omega)
      calc
        (M.choose k : ℝ) * (α / (M : ℝ)) *
            ((α + β * (k : ℝ)) / (M : ℝ)) ^ m *
            (1 - (α + β * (k : ℝ)) / (M : ℝ)) ^ (M - k)
          ≤ (M.choose k : ℝ) * (α / (M : ℝ)) *
              ((α + β * (k : ℝ)) / (M : ℝ)) ^ m *
              ((1 - (k : ℝ) / (M : ℝ)) ^ (M - k) * Real.exp ((1 - β) * (k : ℝ))) :=
            mul_le_mul_of_nonneg_left htail_bound (by positivity)
        _ = ((M.choose k : ℝ) * (((k : ℝ) / (M : ℝ)) ^ k) *
              ((1 - (k : ℝ) / (M : ℝ)) ^ (M - k))) *
            (α * ((α / (k : ℝ) + β) * Real.exp (1 - β)) ^ m * Real.exp (1 - β) / (k : ℝ)) := by
          have hk_pow : ((k : ℝ) / (M : ℝ)) ^ k =
              ((k : ℝ) / (M : ℝ)) * ((k : ℝ) / (M : ℝ)) ^ m := by
            dsimp [k]; rw [pow_succ']
          have hexp_split : Real.exp ((1 - β) * (k : ℝ)) =
              (Real.exp (1 - β)) ^ m * Real.exp (1 - β) := by
            dsimp [k]; rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
          rw [hk_pow, hexp_split, mul_pow]
          simp only [div_pow]
          have hkne : (k : ℝ) ≠ 0 := hk_pos.ne'
          have hMne : (M : ℝ) ≠ 0 := hM_pos.ne'
          field_simp [hkne, hMne]
          simp only [div_pow]
          field_simp [hkne, hMne]
        _ ≤ 1 * dom m := by
          refine mul_le_mul_of_nonneg_right hbin ?_
          change 0 ≤ α * ((α / (k : ℝ) + β) * Real.exp (1 - β)) ^ m * Real.exp (1 - β) / (k : ℝ)
          positivity
        _ = dom m := one_mul _
    · dsimp [dom]; positivity
  have hpointwise : ∀ m : ℕ,
      Tendsto (fun n : ℕ ↦ term n m) atTop
        (𝓝 ((α * (α + β * ((m + 1 : ℕ) : ℝ)) ^ m / ((m + 1).factorial : ℝ)) *
          Real.exp (-(α + β * ((m + 1 : ℕ) : ℝ))))) := by
    intro m
    let c : ℝ := α + β * ((m + 1 : ℕ) : ℝ)
    have hprod : Tendsto (fun n : ℕ ↦
        ∏ j ∈ Finset.range (m + 1), ((((n + N₀) - j : ℕ) : ℝ) / ((n + N₀ : ℕ) : ℝ)))
        atTop (𝓝 1) := by
      have hprod_aux : ∀ r : ℕ, Tendsto (fun n : ℕ ↦
          ∏ j ∈ Finset.range r, ((((n + N₀) - j : ℕ) : ℝ) / ((n + N₀ : ℕ) : ℝ)))
          atTop (𝓝 1) := by
        intro r
        induction r with
        | zero => simp
        | succ r ih =>
          have hlim_j : Tendsto (fun n : ℕ ↦
              ((((n + N₀) - r : ℕ) : ℝ) / ((n + N₀ : ℕ) : ℝ))) atTop (𝓝 1) := by
            have h1 : Tendsto (fun M : ℕ ↦ 1 - (r : ℝ) / (M : ℝ)) atTop (𝓝 (1 - 0)) :=
              tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
            rw [sub_zero] at h1
            refine (h1.comp (tendsto_add_atTop_nat N₀)).congr' ?_
            filter_upwards [eventually_ge_atTop r] with n hn
            have hM_pos : (0 : ℝ) < ((n + N₀ : ℕ) : ℝ) := by positivity
            simp only [Function.comp_apply]
            rw [Nat.cast_sub (by omega : r ≤ n + N₀)]
            field_simp [hM_pos.ne']
          have hmul := ih.mul hlim_j
          rw [mul_one] at hmul
          refine hmul.congr fun n ↦ ?_
          rw [Finset.prod_range_succ]
      exact hprod_aux (m + 1)
    have h1 : Tendsto (fun n : ℕ ↦
        (((n + N₀).choose (m + 1) : ℝ) * (α / ((n + N₀ : ℕ) : ℝ)) *
          (c / ((n + N₀ : ℕ) : ℝ)) ^ m)) atTop
        (𝓝 (α * c ^ m / ((m + 1).factorial : ℝ))) := by
      have hscaled := hprod.const_mul (α * c ^ m / ((m + 1).factorial : ℝ))
      rw [mul_one] at hscaled
      refine hscaled.congr' ?_
      filter_upwards [eventually_ge_atTop (m + 1)] with n hn
      have hle : m + 1 ≤ n + N₀ := by omega
      have hM_pos : (0 : ℝ) < ((n + N₀ : ℕ) : ℝ) := by positivity
      have hchoose_prod :
          (((m + 1).factorial : ℕ) : ℝ) * (((n + N₀).choose (m + 1) : ℕ) : ℝ) =
            ∏ j ∈ Finset.range (m + 1), (((n + N₀) - j : ℕ) : ℝ) := by
        have hd := Nat.descFactorial_eq_factorial_mul_choose (n + N₀) (m + 1)
        rw [Nat.descFactorial_eq_prod_range] at hd
        exact_mod_cast hd.symm
      have hprod_div :
          (∏ j ∈ Finset.range (m + 1), ((((n + N₀) - j : ℕ) : ℝ) / ((n + N₀ : ℕ) : ℝ))) =
            (∏ j ∈ Finset.range (m + 1), (((n + N₀) - j : ℕ) : ℝ)) /
              ((n + N₀ : ℕ) : ℝ) ^ (m + 1) := by
        rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_range]
      have hfact_ne : (((m + 1).factorial : ℕ) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hM_ne : ((n + N₀ : ℕ) : ℝ) ≠ 0 := hM_pos.ne'
      rw [hprod_div, ← hchoose_prod, pow_succ, div_pow]
      field_simp [hfact_ne, hM_ne]
    have h2 : Tendsto (fun n : ℕ ↦
        (1 - c / ((n + N₀ : ℕ) : ℝ)) ^ ((n + N₀) - (m + 1))) atTop (𝓝 (Real.exp (-c))) :=
      (tendsto_one_sub_div_pow_sub_const c (m + 1)).comp (tendsto_add_atTop_nat N₀)
    have hmul := h1.mul h2
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop (m + 1)] with n hn
    dsimp [term, c]
    split_ifs with hlt
    · rfl
    · omega
  have htsum_lim := tendsto_tsum_of_dom hterm_nonneg hdom_summable hterm_le_dom hpointwise
  have hlead_lim : Tendsto (fun n : ℕ ↦ (1 - α / ((n + N₀ : ℕ) : ℝ)) ^ (n + N₀))
      atTop (𝓝 (Real.exp (-α))) := by
    have h0 := (tendsto_one_sub_div_pow_sub_const α 0).comp (tendsto_add_atTop_nat N₀)
    refine h0.congr fun n ↦ ?_
    simp only [Function.comp_apply, Nat.sub_zero, Nat.cast_add]
  have hsum_eq : ∀ n : ℕ,
      (1 - α / ((n + N₀ : ℕ) : ℝ)) ^ (n + N₀) + ∑' m : ℕ, term n m = 1 := by
    intro n
    have hfin : ∑' m : ℕ, term n m = ∑ m ∈ Finset.range (n + N₀), term n m := by
      refine tsum_eq_sum fun m hm ↦ ?_
      simp only [Finset.mem_range, not_lt] at hm
      dsimp [term]
      split_ifs with hlt
      · omega
      · rfl
    rw [hfin]; exact hid n
  have hlim_all := hlead_lim.add htsum_lim
  have hlim_const : Tendsto (fun n : ℕ ↦
      (1 - α / ((n + N₀ : ℕ) : ℝ)) ^ (n + N₀) + ∑' m : ℕ, term n m) atTop (𝓝 1) := by
    simp_rw [hsum_eq]; exact tendsto_const_nhds
  exact tendsto_nhds_unique hlim_all hlim_const

end Papers.arxiv_1904_08635
