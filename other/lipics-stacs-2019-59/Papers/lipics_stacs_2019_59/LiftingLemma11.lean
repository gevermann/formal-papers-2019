module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Watson, "A ZPP ${ }^{\text {NP
   }[1]}$ Lifting Theorem", lipics-stacs-2019-59, DOI:
   https://doi.org/10.4230/LIPIcs.STACS.2019.59. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_stacs_2019_59.ApplicationsMA
public import Papers.lipics_stacs_2019_59.Simulation
public import Papers.lipics_stacs_2019_59.Theorem1QueryCC

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Claim 12 and Lemma 11 for the `ZPP^{NP[1]}` Lifting Theorem

This module proves the rectangle-cover-to-DNF extraction step used in `Lifting.lean`:

1. **Claim 12** (`claim12_weighty_rows`): every union of `2^k` rectangles covering a
   `ρ`-structured slice `G⁻¹(z) ∩ (X × Y)` contains a rectangle with at least `|X| / 2^(k + 1)`
   weighty rows (`|Y_x^w| ≥ 2^(n * m - n^3)`).
2. **Lemma 11** (`lemma11_dnf_of_rect_cover`): any `CautiousBPP^{NP[1]}` union-of-rectangles query
   solving `f ∘ IND_m^n` on a `ρ`-structured rectangle `X × Y` with `deficiency Y ≤ n^(5/2)` can
   be replaced on `ρ`-consistent inputs by a DNF of width `O((projDeficiency (freePos ρ) X + k + 1)
   / log n)`.
-/

namespace Papers.lipics_stacs_2019_59

open Cslib Cslib.Communication Cslib.Communication.Lifting Cslib.Probability Finset BigOperators

/-! ### Claim 12 and Lemma 11 -/

section Claim12Lemma11

private theorem numeric_claim12_exponent {n m : ℕ} (hn : 1024 ≤ n) (hm : m = n ^ 30) :
    (n : ℝ) ^ (5 / 2 : ℝ) + (n : ℝ) + (n : ℝ) * Real.logb 2 m + 10 ≤ (n : ℝ) ^ 3 := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn_ge : (1024 : ℝ) ≤ n := by exact_mod_cast hn
  have h52 : 32 * (n : ℝ) ^ (5 / 2 : ℝ) ≤ (n : ℝ) ^ 3 := by
    have hsqrt : (32 : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
      have h1024 : (32 : ℝ) = (1024 : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow]
        have : (1024 : ℝ) = 32 ^ 2 := by norm_num
        rw [this, Real.sqrt_sq (by norm_num)]
      rw [h1024]
      exact Real.rpow_le_rpow (by norm_num) hn_ge (by norm_num)
    have hmul : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (5 / 2 : ℝ) = (n : ℝ) ^ 3 := by
      rw [← Real.rpow_add hn_pos]
      have : (1 / 2 : ℝ) + 5 / 2 = (3 : ℕ) := by norm_num
      rw [this, Real.rpow_natCast]
    calc 32 * (n : ℝ) ^ (5 / 2 : ℝ)
        ≤ (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (5 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right hsqrt (by positivity)
      _ = (n : ℝ) ^ 3 := hmul
  have hlogn : Real.logb 2 n ≤ (n : ℝ) := by
    have h2n : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
    have h := Real.logb_le_logb_of_le (b := 2) (by norm_num) hn_pos h2n
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h
    exact h
  have hlogm : (n : ℝ) * Real.logb 2 m ≤ 30 * (n : ℝ) ^ 2 := by
    rw [hm, Nat.cast_pow, Real.logb_pow]
    have h30 : ((30 : ℕ) : ℝ) = 30 := by norm_num
    rw [h30]
    nlinarith
  have hn2 : 1024 * (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 := by nlinarith [sq_nonneg (n : ℝ)]
  have hn1 : 1024 * (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have h10 : (10 : ℝ) ≤ (n : ℝ) := by linarith
  linarith

private theorem numeric_claim12_tail {n : ℕ} (hn : 1024 ≤ n) :
    64 / (n : ℝ) ^ 5 ≤ 1 / 4 := by
  have hn_ge : (1024 : ℝ) ≤ n := by exact_mod_cast hn
  have hpow : (1024 : ℝ) ^ 5 ≤ (n : ℝ) ^ 5 := pow_le_pow_left₀ (by norm_num) hn_ge 5
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith [show (256 : ℝ) ≤ 1024 ^ 5 by norm_num]

/-- **Claim 12**: If `X × Y` is `ρ`-structured with `deficiency Y ≤ n^(5/2)` and a union `U` of
`2^k` rectangles (`k ≤ n * log₂ m`) covers `G⁻¹(z) ∩ (X × Y)` for a `ρ`-consistent string `z`,
then some rectangle `w` has at least `|X| / 2^(k + 1)` rows `x ∈ X ∩ U.alice w` whose `z`-fiber
in `Y ∩ U.bob w` has size at least `2^(n * m - n^3)`. -/
public theorem claim12_weighty_rows {n m : ℕ} (hn : 1024 ≤ n) (hm : m = n ^ 30)
    {ρ : PartialAssignment n} {X : Finset (Fin n → Fin m)} {Y : Finset (Fin n → Fin m → Bool)}
    (hstruct : IsRhoStructured ρ X Y) (hYD : deficiency Y ≤ (n : ℝ) ^ (5 / 2 : ℝ))
    (U : RectUnion (Fin n → Fin m) (Fin n → Fin m → Bool))
    (hUk : (U.k : ℝ) ≤ (n : ℝ) * Real.logb 2 m)
    {z : Fin n → Bool} (hz : ConsistentWith z ρ)
    (hcov : ∀ x ∈ X, ∀ y ∈ Y, ind x y = z → U.eval x y = true) :
    ∃ w : Fin U.k → Bool,
      (X.card : ℝ) / (2 : ℝ) ^ (U.k + 1) ≤
        ((@Finset.filter _ (fun x =>
          x ∈ U.alice w ∧
          (2 : ℝ) ^ (((n * m : ℕ) : ℝ) - (n : ℝ) ^ 3) ≤
            ((@Finset.filter _ (fun y => y ∈ U.bob w ∧ ind x y = z)
              (Classical.decPred _) Y).card : ℝ))
          (Classical.decPred _) X).card : ℝ) := by
  classical
  have hYD3 : deficiency Y ≤ (n : ℝ) ^ 3 := by
    linarith [rpow_five_halves_add_le_cube hn]
  have hlem8 := lemma8 (by omega) hm hstruct hYD3
  obtain ⟨hne, htvX, _⟩ := hlem8.1 z hz
  have hpt := hlem8.2 z hz
  set slice := (X ×ˢ Y).filter fun p => ind p.1 p.2 = z
  let thresh : ℝ := (2 : ℝ) ^ (((n * m : ℕ) : ℝ) - (n : ℝ) ^ 3)
  let Aw : (Fin U.k → Bool) → Finset (Fin n → Fin m) := fun w =>
    X.filter fun x => x ∈ U.alice w ∧
      thresh ≤ ((Y.filter fun y => y ∈ U.bob w ∧ ind x y = z).card : ℝ)
  let A : Finset (Fin n → Fin m) := X.filter fun x => ∃ w, x ∈ Aw w
  have hA_sub : A ⊆ X := filter_subset _ _
  have hXpos : (0 : ℝ) < X.card := by exact_mod_cast hstruct.1.card_pos
  have hYpos : (0 : ℝ) < Y.card := by exact_mod_cast hstruct.2.1.card_pos
  have hsl_pos : (0 : ℝ) < slice.card := by exact_mod_cast hne.card_pos
  -- Bound the fraction of `slice` with `x ∈ A` via TV-closeness of the first marginal.
  have hA_slice_bound :
      (((slice.filter fun p => p.1 ∈ A).card : ℝ) / (slice.card : ℝ)) ≤
        (A.card : ℝ) / (X.card : ℝ) + 64 / (n : ℝ) ^ 5 := by
    have htv_ev := isTVClose_iff_forall_finset.mp htvX A
    have hlhs : ∑ x ∈ A, (((PMF.uniformOfFinset slice hne).map Prod.fst) x).toReal =
        ((slice.filter fun p => p.1 ∈ A).card : ℝ) / (slice.card : ℝ) := by
      have hterm : ∀ x ∈ A, (((PMF.uniformOfFinset slice hne).map Prod.fst) x).toReal =
          ((slice.filter fun p => p.1 = x).card : ℝ) / (slice.card : ℝ) := fun x _ => by
        rw [PMF.map_apply,
          tsum_eq_sum (s := slice) (fun p hp => by simp [PMF.uniformOfFinset_apply, hp]),
          ENNReal.toReal_sum (fun p _ => by
            split_ifs <;> [exact PMF.apply_ne_top _ p; exact ENNReal.zero_ne_top])]
        refine Eq.trans (sum_congr rfl
          (g := fun p : (Fin n → Fin m) × (Fin n → Fin m → Bool) =>
            if p.1 = x then (1 : ℝ) / (slice.card : ℝ) else 0) ?_) ?_
        · intro p hp
          by_cases hpx : p.1 = x
          · simp [PMF.uniformOfFinset_apply, hp, hpx, ENNReal.toReal_inv]
          · have hpx' : x ≠ p.1 := Ne.symm hpx; simp [hpx, hpx']
        rw [sum_ite, sum_const, nsmul_eq_mul, sum_const_zero, add_zero, mul_one_div]
      rw [sum_congr rfl hterm, ← sum_div]
      congr 1
      have hpart : (slice.filter fun p => p.1 ∈ A).card =
          ∑ x ∈ A, (slice.filter fun p => p.1 = x).card := by
        rw [← card_biUnion]
        · congr 1; ext p; simp [and_comm]
        · intro x₁ _ x₂ _ hne'
          dsimp only [Function.onFun]
          rw [disjoint_left]; intro p hp1 hp2
          exact hne' ((mem_filter.mp hp1).2.symm.trans (mem_filter.mp hp2).2)
      exact_mod_cast hpart.symm
    have hrhs : ∑ x ∈ A, (PMF.uniformOfFinset X hstruct.1 x).toReal =
        (A.card : ℝ) / (X.card : ℝ) := by
      have hterm : ∀ x ∈ A, (PMF.uniformOfFinset X hstruct.1 x).toReal =
          (1 : ℝ) / (X.card : ℝ) := fun x hx => by
        simp [PMF.uniformOfFinset_apply, hA_sub hx, ENNReal.toReal_inv]
      rw [sum_congr rfl hterm, sum_const, nsmul_eq_mul, mul_one_div]
    linarith
  -- Bound the count of `(x, y) ∈ slice` with `x ∉ A` by `|X| * 2^{U.k} * thresh`.
  have hnotA_bound :
      ((slice.filter fun p => p.1 ∉ A).card : ℝ) ≤
        (X.card : ℝ) * (2 : ℝ) ^ U.k * thresh := by
    let badPair : (Fin U.k → Bool) → (Fin n → Fin m) → Finset (Fin n → Fin m → Bool) := fun w x =>
      if x ∈ U.alice w ∧ x ∉ A then Y.filter fun y => y ∈ U.bob w ∧ ind x y = z else ∅
    have hsub_union : (slice.filter fun p => p.1 ∉ A) ⊆
        (univ : Finset (Fin U.k → Bool)).biUnion fun w =>
          X.biUnion fun x => (badPair w x).image fun y => (x, y) := by
      intro ⟨x, y⟩ hp
      obtain ⟨hslice, hxnotA⟩ := mem_filter.mp hp
      obtain ⟨hXY, hind⟩ := mem_filter.mp hslice
      obtain ⟨hxX, hyY⟩ := mem_product.mp hXY
      dsimp only at hxX hyY hind hxnotA
      have hev := hcov x hxX y hyY hind
      simp only [RectUnion.eval_eq, decide_eq_true_eq] at hev
      obtain ⟨w, hxw, hyw⟩ := hev
      refine mem_biUnion.mpr ⟨w, mem_univ w, mem_biUnion.mpr ⟨x, hxX, mem_image.mpr ⟨y, ?_, rfl⟩⟩⟩
      dsimp only [badPair]
      split_ifs with h
      · exact mem_filter.mpr ⟨hyY, hyw, hind⟩
      · exact absurd ⟨hxw, hxnotA⟩ h
    have hcard_le : ((slice.filter fun p => p.1 ∉ A).card : ℝ) ≤
        ∑ w : Fin U.k → Bool, ∑ x ∈ X, ((badPair w x).card : ℝ) := by
      have h1 : (slice.filter fun p => p.1 ∉ A).card ≤
          ∑ w : Fin U.k → Bool, ∑ x ∈ X, (badPair w x).card := by
        calc (slice.filter fun p => p.1 ∉ A).card
            ≤ ((univ : Finset (Fin U.k → Bool)).biUnion fun w =>
                X.biUnion fun x => (badPair w x).image fun y => (x, y)).card :=
              card_le_card hsub_union
          _ ≤ ∑ w : Fin U.k → Bool,
                (X.biUnion fun x => (badPair w x).image fun y => (x, y)).card := card_biUnion_le
          _ ≤ ∑ w : Fin U.k → Bool, ∑ x ∈ X,
                ((badPair w x).image fun y => (x, y)).card :=
              sum_le_sum fun _ _ => card_biUnion_le
          _ ≤ ∑ w : Fin U.k → Bool, ∑ x ∈ X, (badPair w x).card :=
              sum_le_sum fun _ _ => sum_le_sum fun _ _ => card_image_le
      exact_mod_cast h1
    have hterm_le : ∀ (w : Fin U.k → Bool) (x : Fin n → Fin m), x ∈ X →
        ((badPair w x).card : ℝ) ≤ thresh := fun w x hxX => by
      dsimp only [badPair]
      split_ifs with h
      · have hnotAw : x ∉ Aw w := fun hmem => h.2 (mem_filter.mpr ⟨hxX, w, hmem⟩)
        have hlt : ((Y.filter fun y => y ∈ U.bob w ∧ ind x y = z).card : ℝ) < thresh := by
          by_contra hge
          push Not at hge
          exact hnotAw (mem_filter.mpr ⟨hxX, h.1, hge⟩)
        exact hlt.le
      · simp only [card_empty, Nat.cast_zero]; positivity
    calc ((slice.filter fun p => p.1 ∉ A).card : ℝ)
        ≤ ∑ w : Fin U.k → Bool, ∑ x ∈ X, ((badPair w x).card : ℝ) := hcard_le
      _ ≤ ∑ _w : Fin U.k → Bool, ∑ _x ∈ X, thresh :=
          sum_le_sum fun w _ => sum_le_sum fun x hx => hterm_le w x hx
      _ = (X.card : ℝ) * (2 : ℝ) ^ U.k * thresh := by
          simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
          ring
  -- Lower bound `|slice|` via Lemma 8 part (2) and `deficiency Y ≤ n^(5/2)`.
  have hslice_lb : (3 / 4 : ℝ) * (X.card : ℝ) * (Y.card : ℝ) / (2 : ℝ) ^ n ≤ (slice.card : ℝ) := by
    have h16 : 16 / (n : ℝ) ^ 5 ≤ 1 / 4 := by
      have h64 := numeric_claim12_tail hn
      have hle : (16 : ℝ) / (n : ℝ) ^ 5 ≤ 64 / (n : ℝ) ^ 5 :=
        div_le_div_of_nonneg_right (by norm_num) (by positivity)
      linarith
    have hlow : 3 / 4 ≤
        (2 : ℝ) ^ (freePos ρ).card * (slice.card : ℝ) / ((X.card : ℝ) * Y.card) := by
      have := (abs_sub_le_iff.mp hpt).2
      linarith
    have hfp : (freePos ρ).card ≤ n := (card_le_univ _).trans_eq (Fintype.card_fin n)
    have h2fp : (2 : ℝ) ^ (freePos ρ).card ≤ (2 : ℝ) ^ n :=
      pow_le_pow_right₀ (by norm_num) hfp
    have hmul : (3 / 4 : ℝ) * ((X.card : ℝ) * Y.card) ≤
        (2 : ℝ) ^ (freePos ρ).card * (slice.card : ℝ) :=
      (le_div_iff₀ (mul_pos hXpos hYpos)).mp hlow
    rw [div_le_iff₀ (by positivity)]
    calc (3 / 4 : ℝ) * (X.card : ℝ) * (Y.card : ℝ)
        = (3 / 4 : ℝ) * ((X.card : ℝ) * (Y.card : ℝ)) := by ring
      _ ≤ (2 : ℝ) ^ (freePos ρ).card * (slice.card : ℝ) := hmul
      _ ≤ (2 : ℝ) ^ n * (slice.card : ℝ) := mul_le_mul_of_nonneg_right h2fp (by positivity)
      _ = (slice.card : ℝ) * (2 : ℝ) ^ n := by ring
  have hY_lb : (2 : ℝ) ^ (((n * m : ℕ) : ℝ)) ≤
      (2 : ℝ) ^ ((n : ℝ) ^ (5 / 2 : ℝ)) * (Y.card : ℝ) := by
    have h := (deficiency_le_iff hstruct.2.1).mp hYD
    have hcard : Fintype.card (Fin n → Fin m → Bool) = 2 ^ (n * m) := by
      simp [pow_mul, mul_comm n m]
    rw [hcard, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast] at h
    exact h
  have hnotA_frac : ((slice.filter fun p => p.1 ∉ A).card : ℝ) / (slice.card : ℝ) ≤ 1 / 4 := by
    have hexp := numeric_claim12_exponent hn hm
    have h2_neg10 : (2 : ℝ) ^ ((U.k : ℝ) + (n : ℝ) + (n : ℝ) ^ (5 / 2 : ℝ) - (n : ℝ) ^ 3) ≤
        (2 : ℝ) ^ (-10 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have h2_10 : (2 : ℝ) ^ (-10 : ℝ) = 1 / 1024 := by
      rw [Real.rpow_neg (by norm_num),
        show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      norm_num
    have hnum_le : (X.card : ℝ) * (2 : ℝ) ^ U.k * thresh * (2 : ℝ) ^ n ≤
        (1 / 1024 : ℝ) * ((X.card : ℝ) * (2 : ℝ) ^ ((n : ℝ) ^ (5 / 2 : ℝ)) * (Y.card : ℝ)) /
          (2 : ℝ) ^ ((n : ℝ) ^ (5 / 2 : ℝ)) := by
      have hpow_comb : (2 : ℝ) ^ U.k * thresh * (2 : ℝ) ^ n * (2 : ℝ) ^ ((n : ℝ) ^ (5 / 2 : ℝ)) =
          (2 : ℝ) ^ ((U.k : ℝ) + (n : ℝ) + (n : ℝ) ^ (5 / 2 : ℝ) - (n : ℝ) ^ 3) *
            (2 : ℝ) ^ (((n * m : ℕ) : ℝ)) := by
        dsimp only [thresh]
        rw [← Real.rpow_natCast (2 : ℝ) U.k, ← Real.rpow_natCast (2 : ℝ) n,
          ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num),
          ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
        congr 1; ring
      rw [le_div_iff₀ (by positivity)]
      calc (X.card : ℝ) * (2 : ℝ) ^ U.k * thresh * (2 : ℝ) ^ n *
            (2 : ℝ) ^ ((n : ℝ) ^ (5 / 2 : ℝ))
          = (X.card : ℝ) * ((2 : ℝ) ^ U.k * thresh * (2 : ℝ) ^ n *
              (2 : ℝ) ^ ((n : ℝ) ^ (5 / 2 : ℝ))) := by ring
        _ = (X.card : ℝ) *
              ((2 : ℝ) ^ ((U.k : ℝ) + (n : ℝ) + (n : ℝ) ^ (5 / 2 : ℝ) - (n : ℝ) ^ 3) *
                (2 : ℝ) ^ (((n * m : ℕ) : ℝ))) := by rw [hpow_comb]
        _ ≤ (X.card : ℝ) * ((1 / 1024 : ℝ) *
              ((2 : ℝ) ^ ((n : ℝ) ^ (5 / 2 : ℝ)) * (Y.card : ℝ))) := by
            gcongr; linarith
        _ = 1 / 1024 * ((X.card : ℝ) * (2 : ℝ) ^ ((n : ℝ) ^ (5 / 2 : ℝ)) * (Y.card : ℝ)) := by ring
    have hsimp_rhs : (1 / 1024 : ℝ) * ((X.card : ℝ) * (2 : ℝ) ^ ((n : ℝ) ^ (5 / 2 : ℝ)) *
        (Y.card : ℝ)) / (2 : ℝ) ^ ((n : ℝ) ^ (5 / 2 : ℝ)) =
        (1 / 1024 : ℝ) * (X.card : ℝ) * (Y.card : ℝ) := by
      have hne0 : (2 : ℝ) ^ ((n : ℝ) ^ (5 / 2 : ℝ)) ≠ 0 := by positivity
      field_simp
    rw [hsimp_rhs] at hnum_le
    rw [div_le_iff₀ hsl_pos]
    have hmul_sl : (1 / 4 : ℝ) * ((3 / 4 : ℝ) * (X.card : ℝ) * (Y.card : ℝ)) ≤
        (1 / 4 : ℝ) * ((slice.card : ℝ) * (2 : ℝ) ^ n) := by
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)).mp hslice_lb
      linarith
    have hmain : ((slice.filter fun p => p.1 ∉ A).card : ℝ) * (2 : ℝ) ^ n ≤
        (1 / 4 : ℝ) * (slice.card : ℝ) * (2 : ℝ) ^ n := by
      have h1 : ((slice.filter fun p => p.1 ∉ A).card : ℝ) * (2 : ℝ) ^ n ≤
          (X.card : ℝ) * (2 : ℝ) ^ U.k * thresh * (2 : ℝ) ^ n :=
        mul_le_mul_of_nonneg_right hnotA_bound (by positivity)
      have h2 : (1 / 1024 : ℝ) * (X.card : ℝ) * (Y.card : ℝ) ≤
          (1 / 4 : ℝ) * ((3 / 4 : ℝ) * (X.card : ℝ) * (Y.card : ℝ)) := by
        nlinarith [mul_pos hXpos hYpos]
      linarith
    nlinarith [show (0 : ℝ) < (2 : ℝ) ^ n by positivity]
  -- Combine to get `|A| ≥ |X| / 2`, then average over `w : Fin U.k → Bool`.
  have hsplit_sl : ((slice.filter fun p => p.1 ∈ A).card : ℝ) / (slice.card : ℝ) +
      ((slice.filter fun p => p.1 ∉ A).card : ℝ) / (slice.card : ℝ) = 1 := by
    rw [← add_div]
    have hadd : (slice.filter fun p => p.1 ∈ A).card +
        (slice.filter fun p => p.1 ∉ A).card = slice.card :=
      card_filter_add_card_filter_not (s := slice) (fun p => p.1 ∈ A)
    have haddR : ((slice.filter fun p => p.1 ∈ A).card : ℝ) +
        ((slice.filter fun p => p.1 ∉ A).card : ℝ) = (slice.card : ℝ) := by exact_mod_cast hadd
    rw [haddR, div_self hsl_pos.ne']
  have hA_half : (X.card : ℝ) / 2 ≤ (A.card : ℝ) := by
    have htail := numeric_claim12_tail hn
    have hfrac : (1 / 2 : ℝ) ≤ (A.card : ℝ) / (X.card : ℝ) := by linarith
    rw [le_div_iff₀ hXpos] at hfrac
    linarith
  have hA_le_sum : (A.card : ℝ) ≤ ∑ w : Fin U.k → Bool, ((Aw w).card : ℝ) := by
    have hsub : A ⊆ (univ : Finset (Fin U.k → Bool)).biUnion Aw := fun x hx => by
      obtain ⟨_, w, hw⟩ := mem_filter.mp hx
      exact mem_biUnion.mpr ⟨w, mem_univ w, hw⟩
    exact_mod_cast (card_le_card hsub).trans card_biUnion_le
  by_contra hnone
  push Not at hnone
  have hsum_lt : ∑ w : Fin U.k → Bool, ((Aw w).card : ℝ) <
      ∑ _w : Fin U.k → Bool, ((X.card : ℝ) / (2 : ℝ) ^ (U.k + 1)) :=
    sum_lt_sum_of_nonempty univ_nonempty fun w _ => by
      convert hnone w using 3; ext x; simp only [Aw, thresh, mem_filter]
      exact and_congr_right fun _ => and_congr_right fun _ =>
        iff_of_eq (by congr 3; ext y; simp)
  have hrhs_eq : ∑ _w : Fin U.k → Bool, ((X.card : ℝ) / (2 : ℝ) ^ (U.k + 1)) =
      (X.card : ℝ) / 2 := by
    rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, pow_succ]
    have hne0 : (2 : ℝ) ^ U.k ≠ 0 := by positivity
    field_simp
  linarith

/-- **Lemma 11**: If a union `U` of `2^k` rectangles (with optional output negation `flip`) agrees
with `f ∘ IND_m^n` on a `ρ`-structured rectangle `X × Y` with `deficiency Y ≤ n^(5/2)`, then there
is a DNF `D` of width satisfying `D.width * (3 * log₂ n) ≤ projDeficiency (freePos ρ) X + k + 1`
such that `xor (D.eval z) flip = b` for all `ρ`-consistent `z` with `f z = some b`. -/
public theorem lemma11_dnf_of_rect_cover {n m : ℕ} (hn : 1024 ≤ n) (hm : m = n ^ 30)
    {ρ : PartialAssignment n} {X : Finset (Fin n → Fin m)} {Y : Finset (Fin n → Fin m → Bool)}
    (hstruct : IsRhoStructured ρ X Y) (hYD : deficiency Y ≤ (n : ℝ) ^ (5 / 2 : ℝ))
    (U : RectUnion (Fin n → Fin m) (Fin n → Fin m → Bool))
    (f : PartialBoolFun (Fin n → Bool)) (flip : Bool)
    (hsol : ∀ x ∈ X, ∀ y ∈ Y, ∀ b, f (ind x y) = some b → xor (U.eval x y) flip = b) :
    ∃ D : DNF n,
      (DNF.width D : ℝ) * (3 * Real.logb 2 n) ≤ projDeficiency (freePos ρ) X + (U.k : ℝ) + 1 ∧
      ∀ z b, ConsistentWith z ρ → f z = some b → xor (DNF.eval D z) flip = b := by
  classical
  have hm1 : 1 ≤ m := by rw [hm]; exact Nat.one_le_pow 30 n (by omega)
  have hm2 : 2 ≤ m := by
    rw [hm]
    have : 2 ^ 30 ≤ n ^ 30 := Nat.pow_le_pow_left (by omega) 30
    omega
  have hlogn_pos : 0 < Real.logb 2 n :=
    Real.logb_pos (by norm_num) (by exact_mod_cast (show 1 < n by omega))
  have hpd_nn : 0 ≤ projDeficiency (freePos ρ) X := by
    have hfix : ∀ x ∈ X, ∀ x' ∈ X, ∀ i ∈ (freePos ρ)ᶜ, x i = x' i := fun x hx x' hx' i hi => by
      have hfixi : i ∈ fixPos ρ := by
        simp only [mem_compl, freePos_eq, mem_filter, mem_univ, true_and] at hi
        simp only [fixPos_eq, mem_filter, mem_univ, true_and]
        cases hρ : ρ i with
        | none => exact absurd hρ hi
        | some _ => rfl
      exact hstruct.2.2.2.1 x hx x' hx' i hfixi
    have hcard := card_le_pow_of_fixed (J := (freePos ρ)ᶜ) hfix
    rw [compl_compl] at hcard
    have hXpos : (0 : ℝ) < X.card := by exact_mod_cast hstruct.1.card_pos
    have hcardR : (X.card : ℝ) ≤ (m : ℝ) ^ (freePos ρ).card := by exact_mod_cast hcard
    have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) hXpos hcardR
    rw [Real.logb_pow] at hlog
    rw [projDeficiency_eq]; linarith
  by_cases hUk : (U.k : ℝ) ≤ (n : ℝ) * Real.logb 2 m
  · -- Main case: `U.k ≤ n * log₂ m`. Construct one term per `ρ`-consistent `(!flip)`-input.
    let S : Finset (Fin n → Bool) := univ.filter fun z => ConsistentWith z ρ ∧ f z = some (!flip)
    have hterm_exists : ∀ z ∈ S,
        ∃ t : Term n,
          (t.length : ℝ) * (3 * Real.logb 2 n) ≤ projDeficiency (freePos ρ) X + (U.k : ℝ) + 1 ∧
          Term.eval t z = true ∧
          ∀ z', ConsistentWith z' ρ → Term.eval t z' = true → f z' ≠ some flip := by
      intro z hzS
      obtain ⟨_, hzρ, hfz⟩ := mem_filter.mp hzS
      have hcov : ∀ x ∈ X, ∀ y ∈ Y, ind x y = z → U.eval x y = true := fun x hx y hy hind => by
        have h1 := hsol x hx y hy (!flip) (by rw [hind]; exact hfz)
        cases hU : U.eval x y <;> cases flip <;> simp [hU] at h1 ⊢
      obtain ⟨w, hw⟩ := claim12_weighty_rows hn hm hstruct hYD U hUk hzρ hcov
      let Aw : Finset (Fin n → Fin m) := X.filter fun x =>
        x ∈ U.alice w ∧
        (2 : ℝ) ^ (((n * m : ℕ) : ℝ) - (n : ℝ) ^ 3) ≤
          ((Y.filter fun y => y ∈ U.bob w ∧ ind x y = z).card : ℝ)
      have hw : (X.card : ℝ) / (2 : ℝ) ^ (U.k + 1) ≤ (Aw.card : ℝ) := by
        convert hw using 3; ext x; simp only [Aw, mem_filter]
        exact and_congr_right fun _ => and_congr_right fun _ =>
          iff_of_eq (by congr 3; ext y; simp)
      have hAw_pos : (0 : ℝ) < Aw.card := by
        have hXpos : (0 : ℝ) < X.card := by exact_mod_cast hstruct.1.card_pos
        have hdiv : (0 : ℝ) < (X.card : ℝ) / (2 : ℝ) ^ (U.k + 1) := by positivity
        exact lt_of_lt_of_le hdiv hw
      have hAw_ne : Aw.Nonempty := card_pos.mp (by exact_mod_cast hAw_pos)
      have hAw_sub : Aw ⊆ X := filter_subset _ _
      have hAw_fix : ∀ x ∈ Aw, ∀ x' ∈ Aw, ∀ i ∉ freePos ρ, x i = x' i := fun x hx x' hx' i hi => by
        have hfixi : i ∈ fixPos ρ := by
          simp only [freePos_eq, mem_filter, mem_univ, true_and] at hi
          simp only [fixPos_eq, mem_filter, mem_univ, true_and]
          cases hρ : ρ i with
          | none => exact absurd hρ hi
          | some _ => rfl
        exact hstruct.2.2.2.1 x (hAw_sub hx) x' (hAw_sub hx') i hfixi
      obtain ⟨I, α, hIsub, hA'ne, hA'dense, hIcard⟩ :=
        claim5_density_restoration hm2 hAw_ne hAw_fix
      set A' := agreeOn Aw I α
      obtain ⟨x', hx'⟩ := hA'ne
      have hx'Aw : x' ∈ Aw := filter_subset _ _ hx'
      obtain ⟨hx'X, hx'U, hBx'_card⟩ := mem_filter.mp hx'Aw
      let B : Finset (Fin n → Fin m → Bool) := Y.filter fun y => y ∈ U.bob w ∧ ind x' y = z
      have hBpos : (0 : ℝ) < B.card := lt_of_lt_of_le (by positivity) hBx'_card
      have hBne : B.Nonempty := card_pos.mp (by exact_mod_cast hBpos)
      have hBdef : deficiency B ≤ (n : ℝ) ^ 3 := by
        rw [deficiency_le_iff hBne]
        have hcard : Fintype.card (Fin n → Fin m → Bool) = 2 ^ (n * m) := by
          simp [pow_mul, mul_comm n m]
        rw [hcard, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
        calc (2 : ℝ) ^ (((n * m : ℕ) : ℝ))
            = (2 : ℝ) ^ ((n : ℝ) ^ 3) * (2 : ℝ) ^ (((n * m : ℕ) : ℝ) - (n : ℝ) ^ 3) := by
              rw [← Real.rpow_add (by norm_num)]; congr 1; ring
          _ ≤ (2 : ℝ) ^ ((n : ℝ) ^ 3) * (B.card : ℝ) :=
              mul_le_mul_of_nonneg_left hBx'_card (by positivity)
      let ρ' : PartialAssignment n := extendAssign ρ I z
      have hstruct' : IsRhoStructured ρ' A' B := by
        refine ⟨⟨x', hx'⟩, hBne, ?_, ?_, ?_⟩
        · simpa [ρ', freePos_extendAssign] using hA'dense
        · intro x₁ hx₁ x₂ hx₂ i hi
          rw [show fixPos ρ' = fixPos ρ ∪ I from fixPos_extendAssign ρ I z] at hi
          rcases mem_union.mp hi with hi1 | hi2
          · exact hstruct.2.2.2.1 x₁ (hAw_sub (filter_subset _ _ hx₁))
              x₂ (hAw_sub (filter_subset _ _ hx₂)) i hi1
          · rw [(mem_filter.mp hx₁).2 i hi2, (mem_filter.mp hx₂).2 i hi2]
        · intro x hx y hy i b hρ'
          by_cases hiI : i ∈ I
          · have hzb : z i = b := by
              simp only [ρ', extendAssign_apply, hiI, ↓reduceIte, Option.some.injEq] at hρ'
              exact hρ'
            have hxx' : x i = x' i := by
              rw [(mem_filter.mp hx).2 i hiI, (mem_filter.mp hx').2 i hiI]
            have hyind : ind x' y i = z i := congrFun (mem_filter.mp hy).2.2 i
            simp only [ind, hxx']
            exact hyind.trans hzb
          · have hρi : ρ i = some b := by
              simpa [ρ', extendAssign_apply, hiI] using hρ'
            exact hstruct.2.2.2.2 x (hAw_sub (filter_subset _ _ hx))
              y (filter_subset _ _ hy) i b hρi
      let t : Term n := I.toList.map fun i => (i, z i)
      refine ⟨t, ?_, ?_, ?_⟩
      · have hlen : t.length = I.card := by simp [t]
        have hpd_Aw : projDeficiency (freePos ρ) Aw ≤
            projDeficiency (freePos ρ) X + (U.k : ℝ) + 1 := by
          have hXpos : (0 : ℝ) < X.card := by exact_mod_cast hstruct.1.card_pos
          have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hw
          rw [Real.logb_div hXpos.ne' (by positivity), Real.logb_pow,
            Real.logb_self_eq_one (by norm_num), mul_one, Nat.cast_add, Nat.cast_one] at hlog
          rw [projDeficiency_eq, projDeficiency_eq]; linarith
        have hlogm : Real.logb 2 m = 30 * Real.logb 2 n := by
          rw [hm, Nat.cast_pow, Real.logb_pow]; norm_num
        rw [hlen]
        rw [hlogm] at hIcard
        linarith
      · rw [Term.eval_eq_true_iff]
        intro p hp
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
        rfl
      · intro z' hz'ρ ht' hfz'
        have hz'ρ' : ConsistentWith z' ρ' := by
          refine (consistentWith_extendAssign_iff ρ hIsub z z').mpr ⟨hz'ρ, fun i hi => ?_⟩
          have hp : (i, z i) ∈ t := List.mem_map.mpr ⟨i, Finset.mem_toList.mpr hi, rfl⟩
          exact (Term.eval_eq_true_iff t z').mp ht' (i, z i) hp
        obtain ⟨⟨⟨x, y⟩, hxy⟩, _, _⟩ := (lemma8 (by omega) hm hstruct' hBdef).1 z' hz'ρ'
        obtain ⟨hAB, hind⟩ := mem_filter.mp hxy
        obtain ⟨hxA', hyB⟩ := mem_product.mp hAB
        dsimp only at hxA' hyB hind
        have hxAw : x ∈ Aw := filter_subset _ _ hxA'
        have hxX : x ∈ X := hAw_sub hxAw
        have hxU : x ∈ U.alice w := (mem_filter.mp hxAw).2.1
        have hyY : y ∈ Y := filter_subset _ _ hyB
        have hyU : y ∈ U.bob w := (mem_filter.mp hyB).2.1
        have hUev : U.eval x y = true := by
          simp only [RectUnion.eval_eq, decide_eq_true_eq]
          exact ⟨w, hxU, hyU⟩
        have h1 := hsol x hxX y hyY flip (by rw [hind]; exact hfz')
        rw [hUev] at h1
        cases flip <;> simp at h1
    let D : DNF n := S.toList.map fun z =>
      if h : z ∈ S then (hterm_exists z h).choose else []
    refine ⟨D, ?_, ?_⟩
    · have hmax : ∀ t ∈ D,
          (t.length : ℝ) * (3 * Real.logb 2 n) ≤ projDeficiency (freePos ρ) X + (U.k : ℝ) + 1 := by
        intro t ht
        obtain ⟨z, hz, rfl⟩ := List.mem_map.mp ht
        have hzS : z ∈ S := Finset.mem_toList.mp hz
        simp only [hzS, ↓reduceDIte]
        exact (hterm_exists z hzS).choose_spec.1
      have hw_nat : DNF.width D ≤
          ⌊(projDeficiency (freePos ρ) X + (U.k : ℝ) + 1) / (3 * Real.logb 2 n)⌋₊ := by
        rw [DNF.width_le_iff]
        intro t ht
        exact Nat.le_floor ((le_div_iff₀ (by positivity)).mpr (hmax t ht))
      have hwR : (DNF.width D : ℝ) ≤
          (projDeficiency (freePos ρ) X + (U.k : ℝ) + 1) / (3 * Real.logb 2 n) :=
        (Nat.cast_le.mpr hw_nat).trans (Nat.floor_le (div_nonneg (by positivity) (by positivity)))
      exact (le_div_iff₀ (by positivity)).mp hwR
    · intro z b hzρ hfz
      by_cases hb : b = !flip
      · subst hb
        have hzS : z ∈ S := mem_filter.mpr ⟨mem_univ _, hzρ, hfz⟩
        have hDtrue : DNF.eval D z = true := by
          rw [DNF.eval_eq_true_iff]
          refine ⟨(hterm_exists z hzS).choose, ?_, (hterm_exists z hzS).choose_spec.2.1⟩
          refine List.mem_map.mpr ⟨z, Finset.mem_toList.mpr hzS, ?_⟩
          simp [hzS]
        rw [hDtrue]; cases flip <;> rfl
      · have hbf : b = flip := by cases b <;> cases flip <;> simp at hb ⊢
        subst hbf
        have hDfalse : DNF.eval D z = false := by
          by_contra hne'
          have hDtrue : DNF.eval D z = true := by cases h : DNF.eval D z <;> simp_all
          obtain ⟨t, htD, htz⟩ := (DNF.eval_eq_true_iff D z).mp hDtrue
          obtain ⟨z₀, hz₀, rfl⟩ := List.mem_map.mp htD
          have hz₀S : z₀ ∈ S := Finset.mem_toList.mp hz₀
          simp only [hz₀S, ↓reduceDIte] at htz
          exact (hterm_exists z₀ hz₀S).choose_spec.2.2 z hzρ htz hfz
        rw [hDfalse]; cases b <;> rfl
  · -- Large `U.k > n * log₂ m`: trivial width-`n` DNF listing all `ρ`-consistent `(!flip)`-inputs.
    push Not at hUk
    let S : Finset (Fin n → Bool) := univ.filter fun z => ConsistentWith z ρ ∧ f z = some (!flip)
    let fullTerm : (Fin n → Bool) → Term n := fun z => (List.finRange n).map fun i => (i, z i)
    let D : DNF n := S.toList.map fullTerm
    refine ⟨D, ?_, ?_⟩
    · have hw_le : DNF.width D ≤ n := by
        rw [DNF.width_le_iff]
        intro t ht
        obtain ⟨z, _, rfl⟩ := List.mem_map.mp ht
        simp [fullTerm]
      have hwR : (DNF.width D : ℝ) ≤ (n : ℝ) := by exact_mod_cast hw_le
      have hlogm : Real.logb 2 m = 30 * Real.logb 2 n := by
        rw [hm, Nat.cast_pow, Real.logb_pow]; norm_num
      have h1 : (DNF.width D : ℝ) * (3 * Real.logb 2 n) ≤ (n : ℝ) * (30 * Real.logb 2 n) := by
        nlinarith
      rw [hlogm] at hUk
      linarith
    · intro z b hzρ hfz
      have hfull_iff : ∀ z₀ z₁ : Fin n → Bool,
          Term.eval (fullTerm z₀) z₁ = true ↔ z₁ = z₀ := fun z₀ z₁ => by
        rw [Term.eval_eq_true_iff]
        constructor
        · intro h; funext i
          exact h (i, z₀ i) (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
        · rintro rfl p hp
          obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
          rfl
      by_cases hb : b = !flip
      · subst hb
        have hzS : z ∈ S := mem_filter.mpr ⟨mem_univ _, hzρ, hfz⟩
        have hDtrue : DNF.eval D z = true :=
          (DNF.eval_eq_true_iff D z).mpr
            ⟨fullTerm z, List.mem_map.mpr ⟨z, Finset.mem_toList.mpr hzS, rfl⟩,
              (hfull_iff z z).mpr rfl⟩
        rw [hDtrue]; cases flip <;> rfl
      · have hbf : b = flip := by cases b <;> cases flip <;> simp at hb ⊢
        subst hbf
        have hDfalse : DNF.eval D z = false := by
          by_contra hne'
          have hDtrue : DNF.eval D z = true := by cases h : DNF.eval D z <;> simp_all
          obtain ⟨t, htD, htz⟩ := (DNF.eval_eq_true_iff D z).mp hDtrue
          obtain ⟨z₀, hz₀, rfl⟩ := List.mem_map.mp htD
          have heq : z = z₀ := (hfull_iff z₀ z).mp htz
          subst heq
          have hfz2 := (mem_filter.mp (Finset.mem_toList.mp hz₀)).2.2
          rw [hfz] at hfz2
          cases b <;> simp at hfz2
        rw [hDfalse]; cases b <;> rfl

end Claim12Lemma11

end Papers.lipics_stacs_2019_59
