module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jordan S. Ellenberg, Lalit Jain,
   "Convergence rates for ordinal embedding", arXiv:1904.12994 (arXiv:1904.12994v1),
   https://arxiv.org/abs/1904.12994v1. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Additive.AP.Three.Defs
public import Papers.arxiv_1904_12994.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Combinatorics.Additive.AP.Three.Behrend
import Mathlib.Data.Finset.Sort
import Mathlib.Data.ZMod.Basic

/-!
# Lower Bounds for 1D Ordinal Embedding via Bounded-Gap 3-AP-Free Sets

This module proves the near-linear lower bound for `1`-dimensional ordinal embedding from
Ellenberg and Jain, *Convergence rates for ordinal embedding* (`arXiv:1904.12994v1`), formalized
under standard Lean axioms.

First, we give an elementary, self-contained proof of Graham's bounded-gap `ThreeAPFree` theorem
from Behrend's sphere bound (`Behrend.roth_lower_bound`): greedy covering of `ZMod (2 * N)` by
translates of a Behrend `3`-AP-free subset partitions `{0, ..., 2 * N - 1}` into a subpolynomial
number of `3`-AP-free color classes, and lifting those colors into a `3`-AP-free subset of
`{1, ..., ⌊k / 3⌋}` produces a `ThreeAPFree` subset `S ⊆ [1, M]` with `M ≥ k ^ (c * log k)` and
successive gaps at most `k`.

Second, we establish the `1 / M` midpoint and edge-difference separation for rescaled `3`-AP-free
configurations, prove the sharp `< 1 / (4 * M)` simultaneous perturbation stability theorem
together with an explicit `< 1 / (2 * M)` counterexample on `S = {1, 2, 4, 5} ⊆ [1, 5]`, prove
both the two-pair and alternating similarity lower-bound lemmas, and deduce the `Ω_ε(α ^ (1 + ε))`
lower bounds for `similarityDisplacement`, `lpDisplacement`, `l1AvgDisplacement`, and
`lpAvgDisplacement`.

## Main declarations

* `Papers.arxiv_1904_12994.graham_bounded_gap_threeAPFree`,
  `Papers.arxiv_1904_12994.graham_bounded_gap_threeAPFree_pos`: constructive proof of Graham's
  bounded-gap `ThreeAPFree` theorem under standard Lean axioms.
* `Papers.arxiv_1904_12994.hausdorffDist_rescaled_le_of_gap`: Hausdorff distance bound
  `δ_H({s / M : s ∈ S}, [0, 1]) ≤ k / (2 * M)` from `[0, M]` gap control.
* `Papers.arxiv_1904_12994.two_mul_sub_add_ne_zero_of_threeAPFree`,
  `Papers.arxiv_1904_12994.exists_strict_midpoint_margin_of_threeAPFree`,
  `Papers.arxiv_1904_12994.inv_le_abs_dist_sub_dist_of_threeAPFree`: `1 / M` midpoint and
  edge-length separation for rescaled `ThreeAPFree` integer configurations.
* `Papers.arxiv_1904_12994.areWeaklyIsotonic_of_perturbation_lt_quarter_inv`,
  `Papers.arxiv_1904_12994.perturbation_half_inv_counterexample`: sharp `< 1 / (4 * M)`
  simultaneous perturbation invariance of weak isotonicity and concrete `< 1 / (2 * M)`
  counterexample on `S = {1, 2, 4, 5} ⊆ [1, 5]`.
* `Papers.arxiv_1904_12994.le_similarityDisplacement_of_two_consecutive_pairs`,
  `Papers.arxiv_1904_12994.alternatingPerturbation`,
  `Papers.arxiv_1904_12994.le_similarityDisplacement_alternatingPerturbation`,
  `Papers.arxiv_1904_12994.le_lpDisplacement_alternatingPerturbation`,
  `Papers.arxiv_1904_12994.le_l1AvgDisplacement_alternatingPerturbation`,
  `Papers.arxiv_1904_12994.le_lpAvgDisplacement_alternatingPerturbation`: similarity-invariant
  lower bounds for `d_∞`, `d_p`, and normalized average `L^1` and `L^p` displacements.
* `Papers.arxiv_1904_12994.exists_weaklyIsotonic_similarityDisplacement_exp_sqrt_log`,
  `Papers.arxiv_1904_12994.proposition_pr_ap`,
  `Papers.arxiv_1904_12994.proposition_pr_ap_choice_uniform`,
  `Papers.arxiv_1904_12994.proposition_pr_ap_lp`,
  `Papers.arxiv_1904_12994.proposition_pr_ap_l1Avg`,
  `Papers.arxiv_1904_12994.proposition_pr_ap_lpAvg`: Behrend-rate and `Ω_ε(α ^ (1 + ε))` lower
  bounds for `1`-dimensional ordinal embedding.

## Source correspondence

*  (lines 236–244) and Section 3 (lines 347–382): Graham's bounded-gap `3`-AP-free
  input, rescaling into `[0, 1]`, `1 / M` midpoint margin, perturbation stability, similarity
  fixed-point lower bound, and `d_p` / normalized average `L^1` and `L^p` extension remark.

## Formalization Notes

* In Section 3 (line 373, `arXiv:1904.12994v1`), the intermediate step states that if
  `|y_i - x_i| < 1 / (2 * M)` for all `i`, then `y` is weakly isotonic to `x`. When `x_i` lies
  between `x_j` and `x_l`, simultaneous perturbations of all three points can change
  `|x_i - x_j| - |x_i - x_l| = ±(2 * x_i - x_j - x_l)` by up to `4` times the pointwise bound
  rather than `2` times (`perturbation_half_inv_counterexample`, witnessed on
  `S = {1, 2, 4, 5} ⊆ [1, 5]`). Tightening the simultaneous pointwise bound to `< 1 / (4 * M)`
  (`areWeaklyIsotonic_of_perturbation_lt_quarter_inv`) restores weak isotonicity without altering
  the `Ω_ε(α ^ (1 + ε))` rate in Proposition 3 (`proposition_pr_ap`).
-/

public section

namespace Papers.arxiv_1904_12994

/-! ### 1. Greedy translate covering and 3-AP-free colorings of `{0, ..., 2 * N - 1}` -/

section GreedyColoring

private noncomputable def greedyTranslate {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A U : Finset G) : G :=
  (Finset.exists_max_image Finset.univ (fun t : G ↦ (U.filter fun u ↦ u - t ∈ A).card)
    Finset.univ_nonempty).choose

private lemma greedyTranslate_spec {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A U : Finset G) (t : G) :
    (U.filter fun u ↦ u - t ∈ A).card ≤
      (U.filter fun u ↦ u - greedyTranslate A U ∈ A).card :=
  (Finset.exists_max_image Finset.univ (fun s : G ↦ (U.filter fun u ↦ u - s ∈ A).card)
    Finset.univ_nonempty).choose_spec.2 t (Finset.mem_univ t)

private lemma card_mul_le_card_mul_greedyTranslate {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (A U : Finset G) :
    U.card * A.card ≤
      Fintype.card G * (U.filter fun u ↦ u - greedyTranslate A U ∈ A).card := by
  have hdouble : ∑ t : G, (U.filter fun u ↦ u - t ∈ A).card = U.card * A.card := by
    calc ∑ t : G, (U.filter fun u ↦ u - t ∈ A).card
        = ∑ t : G, ∑ u ∈ U, if u - t ∈ A then 1 else 0 := by simp_rw [Finset.card_filter]
      _ = ∑ u ∈ U, ∑ t : G, if u - t ∈ A then 1 else 0 := Finset.sum_comm
      _ = ∑ u ∈ U, (Finset.univ.filter fun t : G ↦ u - t ∈ A).card := by
          simp_rw [Finset.card_filter]
      _ = ∑ _u ∈ U, A.card := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          have heq : (Finset.univ.filter fun t : G ↦ u - t ∈ A) = A.image (fun a ↦ u - a) := by
            ext t
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
            exact ⟨fun h ↦ ⟨u - t, h, sub_sub_cancel u t⟩,
              fun ⟨a, ha, hat⟩ ↦ by rwa [← hat, sub_sub_cancel]⟩
          rw [heq, Finset.card_image_of_injective A fun a₁ a₂ h ↦ by
            simpa only [sub_sub_cancel] using congr_arg (fun z ↦ u - z) h]
      _ = U.card * A.card := by simp
  rw [← hdouble]
  exact (Finset.sum_le_sum fun t _ ↦ greedyTranslate_spec A U t).trans_eq (by simp)

private noncomputable def greedyUncovered {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A : Finset G) : ℕ → Finset G
  | 0 => Finset.univ
  | r + 1 =>
    (greedyUncovered A r).filter fun u ↦ u - greedyTranslate A (greedyUncovered A r) ∉ A

private lemma mem_greedyUncovered_or_exists {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (A : Finset G) (r : ℕ) (x : G) :
    x ∈ greedyUncovered A r ∨
      ∃ i < r, x - greedyTranslate A (greedyUncovered A i) ∈ A := by
  induction r with
  | zero => exact Or.inl (Finset.mem_univ x)
  | succ r ih =>
    rcases ih with hmem | ⟨i, hi, hcov⟩
    · by_cases hx : x - greedyTranslate A (greedyUncovered A r) ∈ A
      · exact Or.inr ⟨r, Nat.lt_succ_self r, hx⟩
      · exact Or.inl (Finset.mem_filter.mpr ⟨hmem, hx⟩)
    · exact Or.inr ⟨i, Nat.lt_succ_of_lt hi, hcov⟩

private lemma card_greedyUncovered_le {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A : Finset G) (r : ℕ) :
    ((greedyUncovered A r).card : ℝ) ≤
      (Fintype.card G : ℝ) * (1 - (A.card : ℝ) / (Fintype.card G : ℝ)) ^ r := by
  have hG_pos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hA_le : (A.card : ℝ) ≤ (Fintype.card G : ℝ) := by exact_mod_cast A.card_le_univ
  have hbase_nonneg : 0 ≤ 1 - (A.card : ℝ) / (Fintype.card G : ℝ) :=
    sub_nonneg.mpr ((div_le_one hG_pos).mpr hA_le)
  induction r with
  | zero => simp [greedyUncovered]
  | succ r ih =>
    let U := greedyUncovered A r
    let H := U.filter fun u ↦ u - greedyTranslate A U ∈ A
    have hpart : H.card + (greedyUncovered A (r + 1)).card = U.card :=
      Finset.card_filter_add_card_filter_not (s := U) (fun u ↦ u - greedyTranslate A U ∈ A)
    have hmul : (U.card : ℝ) * (A.card : ℝ) ≤ (Fintype.card G : ℝ) * (H.card : ℝ) := by
      exact_mod_cast card_mul_le_card_mul_greedyTranslate A U
    have hH_lb : (U.card : ℝ) * ((A.card : ℝ) / (Fintype.card G : ℝ)) ≤ (H.card : ℝ) := by
      rw [← mul_div_assoc, div_le_iff₀ hG_pos, mul_comm _ (Fintype.card G : ℝ)]
      exact hmul
    have hstep : ((greedyUncovered A (r + 1)).card : ℝ) ≤
        (U.card : ℝ) * (1 - (A.card : ℝ) / (Fintype.card G : ℝ)) := by
      have h1 : (H.card : ℝ) + ((greedyUncovered A (r + 1)).card : ℝ) = (U.card : ℝ) := by
        exact_mod_cast hpart
      rw [mul_sub, mul_one]
      linarith
    calc ((greedyUncovered A (r + 1)).card : ℝ)
        ≤ (U.card : ℝ) * (1 - (A.card : ℝ) / (Fintype.card G : ℝ)) := hstep
      _ ≤ ((Fintype.card G : ℝ) * (1 - (A.card : ℝ) / (Fintype.card G : ℝ)) ^ r) *
            (1 - (A.card : ℝ) / (Fintype.card G : ℝ)) :=
          mul_le_mul_of_nonneg_right ih hbase_nonneg
      _ = (Fintype.card G : ℝ) * (1 - (A.card : ℝ) / (Fintype.card G : ℝ)) ^ (r + 1) := by
          rw [mul_assoc, pow_succ]

private lemma exists_translate_cover_finset {G : Type*} [AddCommGroup G] [Fintype G]
    {A : Finset G} (hA : 1 ≤ A.card) :
    let R : ℕ := ⌊((Fintype.card G : ℝ) / (A.card : ℝ)) * Real.log (Fintype.card G : ℝ)⌋₊ + 1
    ∃ t : Fin R → G, ∀ x : G, ∃ r : Fin R, x - t r ∈ A := by
  classical
  intro R
  have hG_pos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hA_pos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast hA
  have hA_le : (A.card : ℝ) ≤ (Fintype.card G : ℝ) := by exact_mod_cast A.card_le_univ
  let δ : ℝ := (A.card : ℝ) / (Fintype.card G : ℝ)
  have hδ_pos : 0 < δ := div_pos hA_pos hG_pos
  have h1_sub_nonneg : 0 ≤ 1 - δ := sub_nonneg.mpr ((div_le_one hG_pos).mpr hA_le)
  have hpow_le : (1 - δ) ^ R ≤ Real.exp (-(R : ℝ) * δ) := by
    have h1 : 1 - δ ≤ Real.exp (-δ) := by linarith [Real.add_one_le_exp (-δ)]
    calc (1 - δ) ^ R ≤ (Real.exp (-δ)) ^ R := pow_le_pow_left₀ h1_sub_nonneg h1 R
      _ = Real.exp (-(R : ℝ) * δ) := by rw [← Real.exp_nat_mul]; ring_nf
  have hR_gt : ((Fintype.card G : ℝ) / (A.card : ℝ)) * Real.log (Fintype.card G : ℝ) < (R : ℝ) := by
    push_cast [R]
    exact Nat.lt_floor_add_one _
  have hRδ_gt : Real.log (Fintype.card G : ℝ) < (R : ℝ) * δ := by
    have hmul := mul_lt_mul_of_pos_right hR_gt hδ_pos
    have hsimp : ((Fintype.card G : ℝ) / (A.card : ℝ)) * Real.log (Fintype.card G : ℝ) * δ =
        Real.log (Fintype.card G : ℝ) := by
      dsimp [δ]; field_simp [hG_pos.ne', hA_pos.ne']
    rwa [hsimp] at hmul
  have hexp_lt : Real.exp (-(R : ℝ) * δ) < (Fintype.card G : ℝ)⁻¹ := by
    calc Real.exp (-(R : ℝ) * δ)
        < Real.exp (-Real.log (Fintype.card G : ℝ)) := Real.exp_lt_exp.mpr (by linarith)
      _ = (Fintype.card G : ℝ)⁻¹ := by rw [Real.exp_neg, Real.exp_log hG_pos]
  have hcard_lt : ((greedyUncovered A R).card : ℝ) < 1 := by
    calc ((greedyUncovered A R).card : ℝ)
        ≤ (Fintype.card G : ℝ) * (1 - δ) ^ R := card_greedyUncovered_le A R
      _ ≤ (Fintype.card G : ℝ) * Real.exp (-(R : ℝ) * δ) :=
          mul_le_mul_of_nonneg_left hpow_le hG_pos.le
      _ < (Fintype.card G : ℝ) * (Fintype.card G : ℝ)⁻¹ :=
          mul_lt_mul_of_pos_left hexp_lt hG_pos
      _ = 1 := mul_inv_cancel₀ hG_pos.ne'
  have hempty : greedyUncovered A R = ∅ :=
    Finset.card_eq_zero.mp (Nat.lt_one_iff.mp (by exact_mod_cast hcard_lt))
  refine ⟨fun r ↦ greedyTranslate A (greedyUncovered A r.1), fun x ↦ ?_⟩
  rcases mem_greedyUncovered_or_exists A R x with hmem | ⟨i, hi, hcov⟩
  · rw [hempty] at hmem; exact False.elim (Finset.notMem_empty x hmem)
  · exact ⟨⟨i, hi⟩, hcov⟩

private lemma exists_threeAPFree_coloring_two_mul {N : ℕ} (hN : 1 ≤ N) :
    1 ≤ rothNumberNat N ∧
      let P : ℕ := 2 * N
      let R : ℕ := ⌊((P : ℝ) / (rothNumberNat N : ℝ)) * Real.log (P : ℝ)⌋₊ + 1
      ∃ c : Fin P → Fin R,
        ∀ (j₁ j₂ j₃ : Fin P), c j₁ = c j₂ → c j₂ = c j₃ →
          (j₁ : ℕ) + (j₃ : ℕ) = (j₂ : ℕ) + (j₂ : ℕ) → j₁ = j₂ := by
  obtain ⟨A₀, hA₀_sub, hA₀_card, hA₀_ap⟩ := rothNumberNat_spec N
  have hroth_pos : 1 ≤ rothNumberNat N := by
    have h0 : ({0} : Finset ℕ) ⊆ Finset.range N :=
      Finset.singleton_subset_iff.mpr (Finset.mem_range.mpr hN)
    have h1 : ThreeAPFree (({0} : Finset ℕ) : Set ℕ) := by
      rw [Finset.coe_singleton]; exact threeAPFree_singleton 0
    simpa [rothNumberNat_def] using h1.le_addRothNumber h0
  refine ⟨hroth_pos, ?_⟩
  let P : ℕ := 2 * N
  have : NeZero P := ⟨by omega⟩
  let A : Finset (ZMod P) := A₀.image (Nat.cast : ℕ → ZMod P)
  have hinj_A₀ : Set.InjOn (Nat.cast : ℕ → ZMod P) (A₀ : Set ℕ) := fun a ha b hb hab ↦ by
    have ha_lt : a < P := lt_of_lt_of_le (Finset.mem_range.mp (hA₀_sub ha)) (by omega)
    have hb_lt : b < P := lt_of_lt_of_le (Finset.mem_range.mp (hA₀_sub hb)) (by omega)
    rw [← ZMod.val_natCast_of_lt ha_lt, ← ZMod.val_natCast_of_lt hb_lt, hab]
  have hA_card : A.card = rothNumberNat N := by
    rw [Finset.card_image_of_injOn hinj_A₀, hA₀_card]
  have hA_ap : ThreeAPFree (A : Set (ZMod P)) := by
    intro x hx y hy z hz hxyz
    rw [Finset.coe_image, Set.mem_image] at hx hy hz
    rcases hx with ⟨a, ha, rfl⟩; rcases hy with ⟨b, hb, rfl⟩; rcases hz with ⟨d, hd, rfl⟩
    have haN := Finset.mem_range.mp (hA₀_sub ha)
    have hbN := Finset.mem_range.mp (hA₀_sub hb)
    have hdN := Finset.mem_range.mp (hA₀_sub hd)
    have hcast : ((a + d : ℕ) : ZMod P) = ((b + b : ℕ) : ZMod P) := by
      simpa only [Nat.cast_add] using hxyz
    have hnat : a + d = b + b := by
      rw [← ZMod.val_natCast_of_lt (n := P) (by omega : a + d < P),
        ← ZMod.val_natCast_of_lt (n := P) (by omega : b + b < P), hcast]
    exact congr_arg (Nat.cast : ℕ → ZMod P) (hA₀_ap ha hb hd hnat)
  obtain ⟨t, ht⟩ := exists_translate_cover_finset (G := ZMod P) (hA_card ▸ hroth_pos)
  let R : ℕ := ⌊((P : ℝ) / (rothNumberNat N : ℝ)) * Real.log (P : ℝ)⌋₊ + 1
  have hR_eq :
      ⌊((Fintype.card (ZMod P) : ℝ) / (A.card : ℝ)) *
        Real.log (Fintype.card (ZMod P) : ℝ)⌋₊ + 1 = R := by
    rw [ZMod.card P, hA_card]
  let t' : Fin R → ZMod P := fun r ↦ t (Fin.cast hR_eq.symm r)
  have ht' : ∀ x : ZMod P, ∃ r : Fin R, x - t' r ∈ A := fun x ↦ by
    obtain ⟨r₀, hr₀⟩ := ht x
    exact ⟨Fin.cast hR_eq r₀, by simpa [t'] using hr₀⟩
  let col : Fin P → Fin R := fun j ↦ (ht' (j.1 : ZMod P)).choose
  refine ⟨col, fun j₁ j₂ j₃ h12 h23 hj_ap ↦ ?_⟩
  let r : Fin R := col j₁
  have hr₁ : (j₁.1 : ZMod P) - t' r ∈ (A : Set (ZMod P)) := (ht' (j₁.1 : ZMod P)).choose_spec
  have hr₂ : (j₂.1 : ZMod P) - t' r ∈ (A : Set (ZMod P)) := by
    change (j₂.1 : ZMod P) - t' (col j₁) ∈ (A : Set (ZMod P))
    rw [h12]
    exact (ht' (j₂.1 : ZMod P)).choose_spec
  have hr₃ : (j₃.1 : ZMod P) - t' r ∈ (A : Set (ZMod P)) := by
    change (j₃.1 : ZMod P) - t' (col j₁) ∈ (A : Set (ZMod P))
    rw [h12, h23]
    exact (ht' (j₃.1 : ZMod P)).choose_spec
  have hmod_ap :
      ((j₁.1 : ZMod P) - t' r) + ((j₃.1 : ZMod P) - t' r) =
        ((j₂.1 : ZMod P) - t' r) + ((j₂.1 : ZMod P) - t' r) := by
    have hcast : (j₁.1 : ZMod P) + (j₃.1 : ZMod P) = (j₂.1 : ZMod P) + (j₂.1 : ZMod P) := by
      simpa only [Nat.cast_add] using congr_arg (Nat.cast : ℕ → ZMod P) hj_ap
    calc ((j₁.1 : ZMod P) - t' r) + ((j₃.1 : ZMod P) - t' r)
        = ((j₁.1 : ZMod P) + (j₃.1 : ZMod P)) - (t' r + t' r) := by abel
      _ = ((j₂.1 : ZMod P) + (j₂.1 : ZMod P)) - (t' r + t' r) := by rw [hcast]
      _ = ((j₂.1 : ZMod P) - t' r) + ((j₂.1 : ZMod P) - t' r) := by abel
  have heq_cast : (j₁.1 : ZMod P) = (j₂.1 : ZMod P) :=
    sub_left_inj.mp (hA_ap hr₁ hr₂ hr₃ hmod_ap)
  ext
  rw [← ZMod.val_natCast_of_lt j₁.2, ← ZMod.val_natCast_of_lt j₂.2, heq_cast]

end GreedyColoring

/-! ### 2. Block color-lifting and Graham's bounded-gap `ThreeAPFree` theorem -/

section GrahamConstruction

private lemma exists_shifted_threeAPFree_palette {R m : ℕ} (hR : 1 ≤ R)
    (hRm : R ≤ rothNumberNat m) (r₀ : Fin R) :
    ∃ f : Fin R → ℕ,
      Function.Injective f ∧
      (∀ r : Fin R, 1 ≤ f r ∧ f r ≤ m) ∧
      f r₀ = 1 ∧
      ThreeAPFree (Set.range f) := by
  obtain ⟨F₀, hF₀_sub, hF₀_card, hF₀_ap⟩ := rothNumberNat_spec m
  obtain ⟨F₁, hF₁_sub, hF₁_card⟩ := Finset.exists_subset_card_eq (hF₀_card.symm ▸ hRm)
  have hF₁_ne : F₁.Nonempty := Finset.card_pos.mp (by omega)
  have hF₁_ap : ThreeAPFree (F₁ : Set ℕ) := hF₀_ap.mono (Finset.coe_subset.mpr hF₁_sub)
  let u₀ : ℕ := F₁.min' hF₁_ne
  let shift : ℕ → ℕ := fun u ↦ u - u₀ + 1
  have hinj_shift : Set.InjOn shift (F₁ : Set ℕ) := fun a ha b hb hab ↦ by
    have := F₁.min'_le a ha; have := F₁.min'_le b hb; dsimp [shift] at hab; omega
  let F₂ : Finset ℕ := F₁.image shift
  have hF₂_card : F₂.card = R := by rw [Finset.card_image_of_injOn hinj_shift, hF₁_card]
  have h1_mem : 1 ∈ F₂ :=
    Finset.mem_image.mpr ⟨u₀, F₁.min'_mem hF₁_ne, by dsimp [shift]; omega⟩
  have hF₂_bounds : ∀ v ∈ F₂, 1 ≤ v ∧ v ≤ m := fun v hv ↦ by
    rcases Finset.mem_image.mp hv with ⟨u, hu, rfl⟩
    have := Finset.mem_range.mp (hF₀_sub (hF₁_sub hu))
    have := F₁.min'_le u hu
    dsimp [shift]; omega
  have hF₂_ap : ThreeAPFree (F₂ : Set ℕ) := by
    intro a ha b hb d hd habd
    rw [Finset.coe_image, Set.mem_image] at ha hb hd
    rcases ha with ⟨a', ha', rfl⟩; rcases hb with ⟨b', hb', rfl⟩; rcases hd with ⟨d', hd', rfl⟩
    have := F₁.min'_le a' ha'; have := F₁.min'_le b' hb'; have := F₁.min'_le d' hd'
    dsimp [shift] at habd ⊢
    have heq := hF₁_ap ha' hb' hd' (by omega)
    omega
  let embF : Fin R ↪o ℕ := F₂.orderEmbOfFin hF₂_card
  let z₀ : Fin R := ⟨0, by omega⟩
  have hembF_zero : embF z₀ = 1 := by
    rw [Finset.orderEmbOfFin_zero hF₂_card (by omega)]
    exact le_antisymm (Finset.min'_le F₂ 1 h1_mem) (hF₂_bounds _ (F₂.min'_mem _)).1
  let f : Fin R → ℕ := fun r ↦ embF (Equiv.swap r₀ z₀ r)
  refine ⟨f, embF.injective.comp (Equiv.swap r₀ z₀).injective,
    fun r ↦ hF₂_bounds _ (Finset.orderEmbOfFin_mem F₂ hF₂_card _),
    by simp [f, hembF_zero], ?_⟩
  have hrange : Set.range f = (F₂ : Set ℕ) := by
    calc Set.range f = Set.range embF := (Equiv.swap r₀ z₀).surjective.range_comp embF
      _ = (F₂ : Set ℕ) := Finset.range_orderEmbOfFin F₂ hF₂_card
  rwa [hrange]

private lemma exists_lifted_threeAPFree_Icc {P R m : ℕ} (hP : 2 ≤ P) (hR : 1 ≤ R) (hm : 1 ≤ m)
    (hRm : R ≤ rothNumberNat m) (c : Fin P → Fin R)
    (hc : ∀ (j₁ j₂ j₃ : Fin P), c j₁ = c j₂ → c j₂ = c j₃ →
      (j₁ : ℕ) + (j₃ : ℕ) = (j₂ : ℕ) + (j₂ : ℕ) → j₁ = j₂) :
    ∃ M : ℕ, P ≤ M ∧
      ∃ S : Finset ℤ, (S : Set ℤ) ⊆ Set.Icc 1 (M : ℤ) ∧
        (1 : ℤ) ∈ S ∧ (M : ℤ) ∈ S ∧
        ThreeAPFree (S : Set ℤ) ∧
        ∀ t ∈ Set.Icc (1 : ℝ) (M : ℝ), ∃ s ∈ S, |t - (s : ℝ)| ≤ (3 * (m : ℝ) - 1) / 2 := by
  have hP0 : 0 < P := by omega
  obtain ⟨f, hf_inj, hf_bdd, hf0, hf_ap⟩ :=
    exists_shifted_threeAPFree_palette hR hRm (c ⟨0, hP0⟩)
  let seq : Fin P → ℕ := fun j ↦ (j : ℕ) * (2 * m) + f (c j)
  have hseq_strictMono : StrictMono seq := fun j₁ j₂ hj ↦ by
    have hj_le : (j₁ : ℕ) + 1 ≤ (j₂ : ℕ) := hj
    obtain ⟨_, h₁_hi⟩ := hf_bdd (c j₁); obtain ⟨h₂_lo, _⟩ := hf_bdd (c j₂)
    dsimp [seq]; nlinarith
  have hseq0 : seq ⟨0, hP0⟩ = 1 := by simp [seq, hf0]
  let j_last : Fin P := ⟨P - 1, by omega⟩
  let M : ℕ := seq j_last
  have hP_le_M : P ≤ M := by
    obtain ⟨hlast_lo, _⟩ := hf_bdd (c j_last)
    have hP1 : (P - 1) + 1 = P := Nat.sub_add_cancel (by omega)
    dsimp [M, seq, j_last]
    nlinarith
  let S : Finset ℤ := Finset.univ.image (fun j : Fin P ↦ (seq j : ℤ))
  refine ⟨M, hP_le_M, S, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    rw [Finset.mem_coe, Finset.mem_image] at hz
    rcases hz with ⟨j, _, rfl⟩
    have hlo : seq ⟨0, hP0⟩ ≤ seq j := hseq_strictMono.monotone (Nat.zero_le j.1)
    have hhi : seq j ≤ seq j_last := hseq_strictMono.monotone (show j.1 ≤ P - 1 by omega)
    rw [hseq0] at hlo
    exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
  · exact Finset.mem_image.mpr ⟨⟨0, hP0⟩, Finset.mem_univ _, by simp [hseq0]⟩
  · exact Finset.mem_image.mpr ⟨j_last, Finset.mem_univ _, rfl⟩
  · intro a ha b hb d hd habd
    rw [Finset.mem_coe, Finset.mem_image] at ha hb hd
    rcases ha with ⟨j₁, _, rfl⟩; rcases hb with ⟨j₂, _, rfl⟩; rcases hd with ⟨j₃, _, rfl⟩
    obtain ⟨hf₁_lo, hf₁_hi⟩ := hf_bdd (c j₁)
    obtain ⟨hf₂_lo, hf₂_hi⟩ := hf_bdd (c j₂)
    obtain ⟨hf₃_lo, hf₃_hi⟩ := hf_bdd (c j₃)
    have hlin :
        ((j₁ : ℤ) + (j₃ : ℤ) - 2 * (j₂ : ℤ)) * (2 * (m : ℤ)) +
          ((f (c j₁) : ℤ) + (f (c j₃) : ℤ) - 2 * (f (c j₂) : ℤ)) = 0 := by
      dsimp [seq] at habd; linarith
    have hrem_lo : -(2 * (m : ℤ)) < (f (c j₁) : ℤ) + (f (c j₃) : ℤ) - 2 * (f (c j₂) : ℤ) := by
      omega
    have hrem_hi : (f (c j₁) : ℤ) + (f (c j₃) : ℤ) - 2 * (f (c j₂) : ℤ) < 2 * (m : ℤ) := by
      omega
    have hm_int : (1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
    have hq_zero : (j₁ : ℤ) + (j₃ : ℤ) - 2 * (j₂ : ℤ) = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hneg | hpos
      · have : (j₁ : ℤ) + (j₃ : ℤ) - 2 * (j₂ : ℤ) ≤ -1 := by omega
        nlinarith
      · have : 1 ≤ (j₁ : ℤ) + (j₃ : ℤ) - 2 * (j₂ : ℤ) := by omega
        nlinarith
    have hf_eq_int : (f (c j₁) : ℤ) + (f (c j₃) : ℤ) = (f (c j₂) : ℤ) + (f (c j₂) : ℤ) := by
      rw [hq_zero, zero_mul, zero_add] at hlin; linarith
    have hf_eq_nat : f (c j₁) + f (c j₃) = f (c j₂) + f (c j₂) := by exact_mod_cast hf_eq_int
    have hc₁₂ : c j₁ = c j₂ := hf_inj (hf_ap ⟨c j₁, rfl⟩ ⟨c j₂, rfl⟩ ⟨c j₃, rfl⟩ hf_eq_nat)
    have hc₂₃ : c j₂ = c j₃ :=
      hf_inj (hf_ap.eq_right ⟨c j₁, rfl⟩ ⟨c j₂, rfl⟩ ⟨c j₃, rfl⟩ hf_eq_nat)
    rw [hc j₁ j₂ j₃ hc₁₂ hc₂₃ (by omega)]
  · intro t ⟨ht1, htM⟩
    let below : Finset (Fin P) := Finset.univ.filter fun j ↦ (seq j : ℝ) ≤ t
    have h0_below : ⟨0, hP0⟩ ∈ below := by simp [below, hseq0, ht1]
    let j₀ : Fin P := below.max' ⟨⟨0, hP0⟩, h0_below⟩
    have hj₀_le : (seq j₀ : ℝ) ≤ t := (Finset.mem_filter.mp (below.max'_mem _)).2
    by_cases hlast : j₀.1 + 1 < P
    · let j₁ : Fin P := ⟨j₀.1 + 1, hlast⟩
      have ht_lt_j₁ : t < (seq j₁ : ℝ) := by
        by_contra hnot
        push Not at hnot
        exact Nat.not_succ_le_self j₀.1
          (below.le_max' j₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ j₁, hnot⟩))
      have hgap_nat : seq j₁ ≤ seq j₀ + (3 * m - 1) := by
        obtain ⟨hf₀_lo, _⟩ := hf_bdd (c j₀); obtain ⟨_, hf₁_hi⟩ := hf_bdd (c j₁)
        change (j₀.1 + 1) * (2 * m) + f (c j₁) ≤ j₀.1 * (2 * m) + f (c j₀) + (3 * m - 1)
        rw [Nat.add_one_mul]
        omega
      have hgap_real : (seq j₁ : ℝ) - (seq j₀ : ℝ) ≤ 3 * (m : ℝ) - 1 := by
        have hm1 : 1 ≤ 3 * m := by omega
        have h := (Nat.cast_le (α := ℝ)).mpr hgap_nat
        push_cast [Nat.cast_sub hm1] at h
        linarith
      by_cases hmid : t ≤ ((seq j₀ : ℝ) + (seq j₁ : ℝ)) / 2
      · refine ⟨(seq j₀ : ℤ), Finset.mem_image.mpr ⟨j₀, Finset.mem_univ _, rfl⟩, ?_⟩
        push_cast; rw [abs_of_nonneg (sub_nonneg.mpr hj₀_le)]; linarith
      · push Not at hmid
        refine ⟨(seq j₁ : ℤ), Finset.mem_image.mpr ⟨j₁, Finset.mem_univ _, rfl⟩, ?_⟩
        push_cast; rw [abs_of_neg (sub_neg.mpr ht_lt_j₁)]; linarith
    · have hj₀_eq : j₀ = j_last := by ext; dsimp [j_last]; omega
      have ht_eq : t = (M : ℝ) := le_antisymm htM (by simpa [hj₀_eq, M] using hj₀_le)
      refine ⟨(M : ℤ), Finset.mem_image.mpr ⟨j_last, Finset.mem_univ _, rfl⟩, ?_⟩
      have hm_real : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      rw [ht_eq]; push_cast; rw [sub_self, abs_zero]; linarith

private lemma graham_large_k {k : ℕ} (hk : 100 ≤ Real.log (k : ℝ)) :
    ∃ M : ℕ, 1 ≤ M ∧ (k : ℝ) ^ ((1 / 20000 : ℝ) * Real.log (k : ℝ)) ≤ (M : ℝ) ∧
      ∃ S : Finset ℤ, (S : Set ℤ) ⊆ Set.Icc 1 (M : ℤ) ∧
        (1 : ℤ) ∈ S ∧ (M : ℤ) ∈ S ∧
        ThreeAPFree (S : Set ℤ) ∧
        ∀ t ∈ Set.Icc (0 : ℝ) (M : ℝ), ∃ s ∈ S, |t - (s : ℝ)| ≤ (k : ℝ) / 2 := by
  let L : ℝ := Real.log (k : ℝ)
  have hL100 : 100 ≤ L := hk
  have hk_real_gt : (100 : ℝ) < (k : ℝ) := by
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos_nat
    · simp [L] at hL100; linarith
    · have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
      linarith [Real.log_le_sub_one_of_pos hk_pos]
  have hk_ge2 : 2 ≤ k := by exact_mod_cast (show (2 : ℝ) ≤ (k : ℝ) by linarith)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hexp_gt2 : (2.7 : ℝ) < Real.exp (L ^ 2 / 10000) := by
    calc (2.7 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9.trans' (by norm_num)
      _ ≤ Real.exp (L ^ 2 / 10000) := Real.exp_le_exp.mpr (by nlinarith)
  let N : ℕ := ⌊Real.exp (L ^ 2 / 10000)⌋₊
  have hN_ge2 : 2 ≤ N := by
    rw [Nat.le_floor_iff (Real.exp_pos _).le]; norm_num; linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN_le : (N : ℝ) ≤ Real.exp (L ^ 2 / 10000) := Nat.floor_le (Real.exp_pos _).le
  have hN_gt : Real.exp (L ^ 2 / 10000) - 1 < (N : ℝ) := Nat.sub_one_lt_floor _
  let P : ℕ := 2 * N
  have hP_gt_exp : Real.exp (L ^ 2 / 10000) ≤ (P : ℝ) := by
    have : (P : ℝ) = 2 * (N : ℝ) := by push_cast [P]; rfl
    linarith
  obtain ⟨hrothN_ge1, c, hc_ap⟩ := exists_threeAPFree_coloring_two_mul (by omega : 1 ≤ N)
  let R : ℕ := ⌊((P : ℝ) / (rothNumberNat N : ℝ)) * Real.log (P : ℝ)⌋₊ + 1
  have hsqrtN_le : Real.sqrt (Real.log (N : ℝ)) ≤ L / 100 :=
    Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith [(Real.log_le_iff_le_exp hN_pos).mpr hN_le]⟩
  have hrothN_lb : (N : ℝ) * Real.exp (-0.04 * L) ≤ (rothNumberNat N : ℝ) :=
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hN_pos.le).trans
      Behrend.roth_lower_bound
  have hrothN_pos : (0 : ℝ) < (rothNumberNat N : ℝ) := by exact_mod_cast hrothN_ge1
  have hPA_ub : (P : ℝ) / (rothNumberNat N : ℝ) ≤ 2 * Real.exp (0.04 * L) := by
    rw [div_le_iff₀ hrothN_pos]
    calc (P : ℝ) = 2 * (N : ℝ) * (Real.exp (-0.04 * L) * Real.exp (0.04 * L)) := by
          rw [← Real.exp_add]; push_cast [P]; norm_num
      _ = 2 * ((N : ℝ) * Real.exp (-0.04 * L)) * Real.exp (0.04 * L) := by ring
      _ ≤ 2 * (rothNumberNat N : ℝ) * Real.exp (0.04 * L) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      _ = 2 * Real.exp (0.04 * L) * (rothNumberNat N : ℝ) := by ring
  have hlogP_ub : 2 * Real.log (P : ℝ) ≤ Real.exp (0.16 * L) := by
    have hlog2 : Real.log 2 ≤ 1 := Real.log_two_lt_d9.le.trans (by norm_num)
    have hlogP_le : Real.log (P : ℝ) ≤ 1 + L ^ 2 / 10000 := by
      rw [show (P : ℝ) = 2 * (N : ℝ) by push_cast [P]; rfl, Real.log_mul two_ne_zero hN_pos.ne']
      linarith [(Real.log_le_iff_le_exp hN_pos).mpr hN_le]
    have hexp08 : 1 + 0.08 * L ≤ Real.exp (0.08 * L) := by
      linarith [Real.add_one_le_exp (0.08 * L)]
    calc 2 * Real.log (P : ℝ) ≤ (1 + 0.08 * L) ^ 2 := by nlinarith
      _ ≤ (Real.exp (0.08 * L)) ^ 2 := pow_le_pow_left₀ (by linarith) hexp08 2
      _ = Real.exp (0.16 * L) := by rw [← Real.exp_nat_mul]; norm_num; ring_nf
  have hR_ub : (R : ℝ) ≤ Real.exp (0.25 * L) := by
    have hlogP_nonneg : 0 ≤ Real.log (P : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ P by omega))
    have hprod_le :
        ((P : ℝ) / (rothNumberNat N : ℝ)) * Real.log (P : ℝ) ≤ Real.exp (0.20 * L) := by
      calc ((P : ℝ) / (rothNumberNat N : ℝ)) * Real.log (P : ℝ)
          ≤ Real.exp (0.04 * L) * (2 * Real.log (P : ℝ)) := by
            nlinarith [mul_le_mul_of_nonneg_right hPA_ub hlogP_nonneg]
        _ ≤ Real.exp (0.04 * L) * Real.exp (0.16 * L) :=
            mul_le_mul_of_nonneg_left hlogP_ub (Real.exp_pos _).le
        _ = Real.exp (0.20 * L) := by rw [← Real.exp_add]; ring_nf
    have h2_le_exp : (2 : ℝ) ≤ Real.exp (0.05 * L) := by
      linarith [Real.add_one_le_exp (0.05 * L)]
    have hfloor_le := Nat.floor_le
      (by positivity : 0 ≤ ((P : ℝ) / (rothNumberNat N : ℝ)) * Real.log (P : ℝ))
    have hexp_ge1 : 1 ≤ Real.exp (0.20 * L) := Real.one_le_exp (by linarith)
    calc (R : ℝ) ≤ Real.exp (0.20 * L) + 1 := by push_cast [R]; linarith
      _ ≤ 2 * Real.exp (0.20 * L) := by linarith
      _ ≤ Real.exp (0.05 * L) * Real.exp (0.20 * L) :=
          mul_le_mul_of_nonneg_right h2_le_exp (Real.exp_pos _).le
      _ = Real.exp (0.25 * L) := by rw [← Real.exp_add]; ring_nf
  let m : ℕ := k / 3
  have hm_ge1 : 1 ≤ m := by
    have : 3 ≤ k := by exact_mod_cast (show (3 : ℝ) ≤ (k : ℝ) by linarith)
    omega
  have hm_lb : Real.exp (L - 3) ≤ (m : ℝ) := by
    have h8_le_exp3 : (8 : ℝ) ≤ Real.exp 3 := by
      have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      calc (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
        _ ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) h2 3
        _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
    have hexpL3_ge1 : 1 ≤ Real.exp (L - 3) := Real.one_le_exp (by linarith)
    have hk_le : (k : ℝ) ≤ 3 * (m : ℝ) + 2 := by
      exact_mod_cast (show k ≤ 3 * m + 2 by omega)
    have hk_exp : (k : ℝ) = Real.exp 3 * Real.exp (L - 3) := by
      rw [← Real.exp_add, show 3 + (L - 3) = L by ring, Real.exp_log hk_pos]
    nlinarith
  have hrothm_lb : Real.exp (0.50 * L) ≤ (rothNumberNat m : ℝ) := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hlogm_le : Real.log (m : ℝ) ≤ L :=
      Real.log_le_log hm_pos (by exact_mod_cast Nat.div_le_self k 3)
    have hsqrtm_le : Real.sqrt (Real.log (m : ℝ)) ≤ L / 10 :=
      (Real.sqrt_le_sqrt hlogm_le).trans (Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩)
    calc Real.exp (0.50 * L)
        ≤ Real.exp (L - 3) * Real.exp (-0.40 * L) := by
          rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
      _ ≤ (m : ℝ) * Real.exp (-4 * Real.sqrt (Real.log (m : ℝ))) :=
          mul_le_mul hm_lb (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le hm_pos.le
      _ ≤ (rothNumberNat m : ℝ) := Behrend.roth_lower_bound
  have hRm : R ≤ rothNumberNat m := by
    exact_mod_cast hR_ub.trans ((Real.exp_le_exp.mpr (by linarith)).trans hrothm_lb)
  obtain ⟨M, hPM, S, hS_sub, h1S, hMS, hS_ap, hS_gap⟩ :=
    exists_lifted_threeAPFree_Icc (by omega) (Nat.succ_le_succ (Nat.zero_le _)) hm_ge1 hRm c hc_ap
  refine ⟨M, by omega, ?_, S, hS_sub, h1S, hMS, hS_ap, ?_⟩
  · calc (k : ℝ) ^ ((1 / 20000 : ℝ) * L)
        = Real.exp (L * ((1 / 20000 : ℝ) * L)) := Real.rpow_def_of_pos hk_pos _
      _ ≤ Real.exp (L ^ 2 / 10000) := Real.exp_le_exp.mpr (by nlinarith)
      _ ≤ (M : ℝ) := hP_gt_exp.trans (by exact_mod_cast hPM)
  · intro t ⟨ht0, htM⟩
    by_cases ht1 : t < 1
    · refine ⟨1, h1S, ?_⟩
      push_cast; rw [abs_of_neg (by linarith)]
      have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge2
      linarith
    · push Not at ht1
      obtain ⟨s, hs, hdist⟩ := hS_gap t ⟨ht1, htM⟩
      have h3m_le : 3 * (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.mul_div_le k 3
      exact ⟨s, hs, hdist.trans (by linarith)⟩

private lemma threeAPFree_pair_one_two :
    (({1, 2} : Finset ℤ) : Set ℤ) ⊆ Set.Icc 1 2 ∧
      (1 : ℤ) ∈ ({1, 2} : Finset ℤ) ∧
      (2 : ℤ) ∈ ({1, 2} : Finset ℤ) ∧
      ThreeAPFree (({1, 2} : Finset ℤ) : Set ℤ) := by
  refine ⟨fun z hz ↦ ?_, by simp, by simp, ?_⟩
  · simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> norm_num
  · simp only [ThreeAPFree, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    rintro a (rfl | rfl) b (rfl | rfl) d (rfl | rfl) h <;> omega

private lemma rpow_small_k_le_two {k : ℕ} (hk1 : 1 ≤ k) (hk_log : Real.log (k : ℝ) ≤ 100) :
    (k : ℝ) ^ ((1 / 20000 : ℝ) * Real.log (k : ℝ)) ≤ 2 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hlog_nonneg : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast hk1)
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := Real.log_two_gt_d9.trans' (by norm_num)
  calc (k : ℝ) ^ ((1 / 20000 : ℝ) * Real.log (k : ℝ))
      = Real.exp (Real.log (k : ℝ) * ((1 / 20000 : ℝ) * Real.log (k : ℝ))) :=
        Real.rpow_def_of_pos hk_pos _
    _ ≤ Real.exp (1 / 2) := Real.exp_le_exp.mpr (by nlinarith)
    _ ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr hlog2.le
    _ = 2 := Real.exp_log zero_lt_two

/-- **Graham's bounded-gap `ThreeAPFree` theorem** (`k ≥ 2`, with `[0, M]` half-gap `k / 2`):
there exists an absolute constant `c > 0` such that for every integer `k ≥ 2`, there exist
`M ≥ 1` with `k ^ (c * log k) ≤ M` and a `ThreeAPFree` subset `S ⊆ [1, M]` containing `1` and `M`
such that every `t ∈ [0, M]` lies within `k / 2` of an element of `S`. -/
theorem graham_bounded_gap_threeAPFree :
    ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, 2 ≤ k →
      ∃ M : ℕ, 1 ≤ M ∧ (k : ℝ) ^ (c * Real.log (k : ℝ)) ≤ (M : ℝ) ∧
        ∃ S : Finset ℤ, (S : Set ℤ) ⊆ Set.Icc 1 (M : ℤ) ∧
          (1 : ℤ) ∈ S ∧ (M : ℤ) ∈ S ∧
          ThreeAPFree (S : Set ℤ) ∧
          (∀ t ∈ Set.Icc (0 : ℝ) (M : ℝ), ∃ s ∈ S, |t - (s : ℝ)| ≤ (k : ℝ) / 2) := by
  refine ⟨1 / 20000, by norm_num, fun k hk ↦ ?_⟩
  by_cases hlog : 100 ≤ Real.log (k : ℝ)
  · exact graham_large_k hlog
  · push Not at hlog
    obtain ⟨hsub, h1, h2, hap⟩ := threeAPFree_pair_one_two
    refine ⟨2, by omega, rpow_small_k_le_two (by omega) hlog.le, {1, 2}, hsub, h1, h2, hap, ?_⟩
    intro t ⟨ht0, ht2⟩
    norm_num at ht2
    have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    by_cases ht1 : t ≤ 1
    · refine ⟨1, h1, ?_⟩; push_cast; rw [abs_le]; exact ⟨by linarith, by linarith⟩
    · refine ⟨2, h2, ?_⟩; push_cast; rw [abs_le]; exact ⟨by linarith, by linarith⟩

/-- **Graham's bounded-gap `ThreeAPFree` theorem for all positive integers `k ≥ 1`**:
there exists an absolute constant `c > 0` such that for every integer `k ≥ 1`, there exist
`M ≥ 1` with `k ^ (c * log k) ≤ M` and a `ThreeAPFree` subset `S ⊆ [1, M]` containing `1` and `M`
such that every `t ∈ [1, M]` lies within `k / 2` of an element of `S`. -/
theorem graham_bounded_gap_threeAPFree_pos :
    ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, 1 ≤ k →
      ∃ M : ℕ, 1 ≤ M ∧ (k : ℝ) ^ (c * Real.log (k : ℝ)) ≤ (M : ℝ) ∧
        ∃ S : Finset ℤ, (S : Set ℤ) ⊆ Set.Icc 1 (M : ℤ) ∧
          (1 : ℤ) ∈ S ∧ (M : ℤ) ∈ S ∧
          ThreeAPFree (S : Set ℤ) ∧
          (∀ t ∈ Set.Icc (1 : ℝ) (M : ℝ), ∃ s ∈ S, |t - (s : ℝ)| ≤ (k : ℝ) / 2) := by
  obtain ⟨c, hc, hgraham⟩ := graham_bounded_gap_threeAPFree
  refine ⟨c, hc, fun k hk ↦ ?_⟩
  rcases eq_or_lt_of_le hk with rfl | hk2
  · obtain ⟨hsub, h1, h2, hap⟩ := threeAPFree_pair_one_two
    refine ⟨2, by omega, by simp, {1, 2}, hsub, h1, h2, hap, ?_⟩
    intro t ⟨ht1, ht2⟩
    norm_num at ht2
    by_cases hmid : t ≤ 3 / 2
    · refine ⟨1, h1, ?_⟩; push_cast; rw [abs_le]; exact ⟨by linarith, by linarith⟩
    · refine ⟨2, h2, ?_⟩; push_cast; rw [abs_le]; exact ⟨by linarith, by linarith⟩
  · obtain ⟨M, hM1, hM_lb, S, hS_sub, h1S, hMS, hS_ap, hS_gap⟩ := hgraham k hk2
    exact ⟨M, hM1, hM_lb, S, hS_sub, h1S, hMS, hS_ap,
      fun t ⟨ht1, htM⟩ ↦ hS_gap t ⟨by linarith, htM⟩⟩

/-- Rescaling a nonempty finite subset `S ⊆ [0, M]` (`0 < M`) whose `[0, M]` gaps are bounded by
`g` (`∀ t ∈ [0, M], ∃ s ∈ S, |t - s| ≤ g / 2`) by `1 / M` produces a configuration in `[0, 1]`
at Hausdorff distance at most `g / (2 * M)` from `[0, 1]`. -/
theorem hausdorffDist_rescaled_le_of_gap {n : ℕ} (hn : 0 < n) {M g : ℝ} (hM : 0 < M)
    {S : Finset ℤ} {s : Fin n → ℤ} (hs_surj : ∀ z ∈ S, ∃ i : Fin n, s i = z)
    (hx_sub : ∀ i : Fin n, 0 ≤ (s i : ℝ) ∧ (s i : ℝ) ≤ M)
    (hgap : ∀ t ∈ Set.Icc (0 : ℝ) M, ∃ z ∈ S, |t - (z : ℝ)| ≤ g / 2) :
    Metric.hausdorffDist (Set.range fun i : Fin n ↦ (s i : ℝ) / M) (Set.Icc (0 : ℝ) 1) ≤
      g / (2 * M) := by
  have hx_mem : ∀ i : Fin n, (s i : ℝ) / M ∈ Set.Icc (0 : ℝ) 1 := fun i ↦
    ⟨div_nonneg (hx_sub i).1 hM.le, (div_le_one hM).mpr (hx_sub i).2⟩
  rw [hausdorffDist_range_Icc_le_iff hn hx_mem]
  intro u ⟨hu0, hu1⟩
  have huM : u * M ∈ Set.Icc (0 : ℝ) M :=
    ⟨mul_nonneg hu0 hM.le, by simpa using mul_le_mul_of_nonneg_right hu1 hM.le⟩
  obtain ⟨z, hzS, hz_dist⟩ := hgap (u * M) huM
  obtain ⟨i, rfl⟩ := hs_surj z hzS
  refine ⟨i, ?_⟩
  rw [show u - (s i : ℝ) / M = (u * M - (s i : ℝ)) / M by field_simp [hM.ne'],
    abs_div, abs_of_pos hM, div_le_iff₀ hM, show g / (2 * M) * M = g / 2 by field_simp [hM.ne']]
  exact hz_dist

end GrahamConstruction

/-! ### 3. Midpoint margin, `< 1 / (4 * M)` stability, and `< 1 / (2 * M)` counterexample -/

section PerturbationMargin

/-- For any injective configuration `s : Fin n → ℤ` taking values in a `ThreeAPFree` set `S` and
rescaled by `M ≠ 0` (`x i = s i / M`), no point `x l` is the midpoint of two distinct points
`x i` and `x j` (`2 * x l - x i - x j ≠ 0`). -/
theorem two_mul_sub_add_ne_zero_of_threeAPFree {n : ℕ} {M : ℝ} (hM : M ≠ 0)
    {S : Finset ℤ} (hS : ThreeAPFree (S : Set ℤ))
    {s : Fin n → ℤ} (hs_mem : ∀ i, s i ∈ S) (hs_inj : Function.Injective s)
    {x : Fin n → ℝ} (hx : ∀ i, x i = (s i : ℝ) / M)
    {i j : Fin n} (hij : i ≠ j) (l : Fin n) :
    2 * x l - x i - x j ≠ 0 := by
  intro hzero
  rw [hx l, hx i, hx j] at hzero
  have hreal : 2 * (s l : ℝ) - (s i : ℝ) - (s j : ℝ) = 0 := by
    have hmul := congr_arg (· * M) hzero; field_simp [hM] at hmul; linarith
  have hint : s i + s j = s l + s l := by
    have h : (2 : ℤ) * s l - s i - s j = 0 := by exact_mod_cast hreal
    omega
  exact hij (hs_inj ((hS (hs_mem i) (hs_mem l) (hs_mem j) hint).trans
    (hS.eq_right (hs_mem i) (hs_mem l) (hs_mem j) hint)))

/-- **Strict `1 / M` midpoint margin**: if `s : Fin n → ℤ` injects into a `ThreeAPFree` set `S`
and `x i = s i / M` (`0 < M`), then every pair of distinct indices `i ≠ j` and every index `l`
satisfy `1 / M ≤ |2 * x l - x i - x j|`. -/
theorem exists_strict_midpoint_margin_of_threeAPFree {n : ℕ} {M : ℝ} (hM : 0 < M)
    {S : Finset ℤ} (hS : ThreeAPFree (S : Set ℤ))
    {s : Fin n → ℤ} (hs_mem : ∀ i, s i ∈ S) (hs_inj : Function.Injective s)
    {x : Fin n → ℝ} (hx : ∀ i, x i = (s i : ℝ) / M)
    {i j : Fin n} (hij : i ≠ j) (l : Fin n) :
    1 / M ≤ |2 * x l - x i - x j| := by
  have hne_real := two_mul_sub_add_ne_zero_of_threeAPFree hM.ne' hS hs_mem hs_inj hx hij l
  have hne_int : 2 * s l - s i - s j ≠ 0 := fun h0 ↦ hne_real <| by
    rw [hx l, hx i, hx j]
    have hcast : (2 : ℝ) * (s l : ℝ) - (s i : ℝ) - (s j : ℝ) = 0 := by exact_mod_cast h0
    field_simp [hM.ne']; linarith
  have habs_real : (1 : ℝ) ≤ |2 * (s l : ℝ) - (s i : ℝ) - (s j : ℝ)| := by
    exact_mod_cast Int.one_le_abs hne_int
  rw [show 2 * x l - x i - x j = (2 * (s l : ℝ) - (s i : ℝ) - (s j : ℝ)) / M by
      rw [hx l, hx i, hx j]; ring, abs_div, abs_of_pos hM]
  exact div_le_div_of_nonneg_right habs_real hM.le

/-- **Strict `1 / M` edge-difference margin**: for any injective `s : Fin n → ℤ` in a `ThreeAPFree`
set `S` and `x i = s i / M` (`0 < M`), every triple `(a, b, c)` with `b ≠ c` satisfies
`1 / M ≤ |dist (x a) (x b) - dist (x a) (x c)|`. -/
theorem inv_le_abs_dist_sub_dist_of_threeAPFree {n : ℕ} {M : ℝ} (hM : 0 < M)
    {S : Finset ℤ} (hS : ThreeAPFree (S : Set ℤ))
    {s : Fin n → ℤ} (hs_mem : ∀ i, s i ∈ S) (hs_inj : Function.Injective s)
    {x : Fin n → ℝ} (hx : ∀ i, x i = (s i : ℝ) / M)
    (a b c : Fin n) (hbc : b ≠ c) :
    1 / M ≤ |dist (x a) (x b) - dist (x a) (x c)| := by
  simp only [Real.dist_eq]
  have hdiff_bc : 1 / M ≤ |x b - x c| := by
    have habs_real : (1 : ℝ) ≤ |(s b : ℝ) - (s c : ℝ)| := by
      exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr (hs_inj.ne hbc))
    rw [hx b, hx c, ← sub_div, abs_div, abs_of_pos hM]
    exact div_le_div_of_nonneg_right habs_real hM.le
  have hmid := exists_strict_midpoint_margin_of_threeAPFree hM hS hs_mem hs_inj hx hbc a
  cases abs_cases (x a - x b) with
  | inl hab =>
    cases abs_cases (x a - x c) with
    | inl hac =>
      rwa [hab.1, hac.1, show x a - x b - (x a - x c) = -(x b - x c) by ring, abs_neg]
    | inr hac =>
      rwa [hab.1, hac.1, show x a - x b - -(x a - x c) = 2 * x a - x b - x c by ring]
  | inr hab =>
    cases abs_cases (x a - x c) with
    | inl hac =>
      rwa [hab.1, hac.1, show -(x a - x b) - (x a - x c) = -(2 * x a - x b - x c) by ring, abs_neg]
    | inr hac =>
      rwa [hab.1, hac.1, show -(x a - x b) - -(x a - x c) = x b - x c by ring]

/-- **Simultaneous `< 1 / (4 * M)` perturbation stability**: if `x i = s i / M` (`0 < M`) comes
from an injective enumeration of a `ThreeAPFree` set `S` and `|y i - x i| < 1 / (4 * M)` for
every `i`, then `AreWeaklyIsotonic x y`. -/
theorem areWeaklyIsotonic_of_perturbation_lt_quarter_inv {n : ℕ} {M : ℝ} (hM : 0 < M)
    {S : Finset ℤ} (hS : ThreeAPFree (S : Set ℤ))
    {s : Fin n → ℤ} (hs_mem : ∀ i, s i ∈ S) (hs_inj : Function.Injective s)
    {x y : Fin n → ℝ} (hx : ∀ i, x i = (s i : ℝ) / M)
    (hy : ∀ i, |y i - x i| < 1 / (4 * M)) :
    AreWeaklyIsotonic x y := by
  rw [areWeaklyIsotonic_iff]
  intro a b c
  by_cases hbc : b = c
  · subst hbc; simp
  · have hmargin := inv_le_abs_dist_sub_dist_of_threeAPFree hM hS hs_mem hs_inj hx a b c hbc
    have hpair : ∀ u v : Fin n, |dist (y u) (y v) - dist (x u) (x v)| < 1 / (2 * M) := fun u v ↦ by
      simp only [Real.dist_eq]
      have htri : |(|y u - y v| - |x u - x v|)| ≤ |(y u - y v) - (x u - x v)| :=
        abs_abs_sub_abs_le_abs_sub (y u - y v) (x u - x v)
      have hsplit : |(y u - y v) - (x u - x v)| ≤ |y u - x u| + |y v - x v| := by
        rw [show (y u - y v) - (x u - x v) = (y u - x u) - (y v - x v) by ring]
        exact abs_sub _ _
      have hquarter : 1 / (4 * M) + 1 / (4 * M) = 1 / (2 * M) := by ring
      linarith [hy u, hy v]
    have hab := abs_lt.mp (hpair a b)
    have hac := abs_lt.mp (hpair a c)
    have hhalf : 1 / (2 * M) + 1 / (2 * M) = 1 / M := by ring
    rcases abs_cases (dist (x a) (x b) - dist (x a) (x c)) with ⟨habs, _⟩ | ⟨habs, _⟩ <;>
      rw [habs] at hmargin <;> (constructor <;> intro h <;> linarith)

/-- **Counterexample to `< 1 / (2 * M)` simultaneous perturbation stability**: on the
`ThreeAPFree` set `S = {1, 2, 4, 5} ⊆ [1, 5]` (`M = 5`, max gap `k = 2`), the rescaled
configuration `x = ![1/5, 2/5, 4/5, 1]` and perturbation `y = ![7/50, 23/50, 37/50, 1]` both lie
in `[0, 1]`, satisfy `δ_H(x, [0, 1]) ≤ 2 / (2 * 5)` and `|y i - x i| < 1 / (2 * 5)` for every `i`,
yet fail `AreWeaklyIsotonic x y`. -/
theorem perturbation_half_inv_counterexample :
    let S : Finset ℤ := {1, 2, 4, 5}
    let s : Fin 4 → ℤ := ![1, 2, 4, 5]
    let x : Fin 4 → ℝ := fun i ↦ (s i : ℝ) / 5
    let y : Fin 4 → ℝ := ![7 / 50, 23 / 50, 37 / 50, 1]
    (S : Set ℤ) ⊆ Set.Icc 1 5 ∧
      (1 : ℤ) ∈ S ∧ (5 : ℤ) ∈ S ∧
      ThreeAPFree (S : Set ℤ) ∧
      Function.Injective s ∧ (∀ i, s i ∈ S) ∧
      (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ i, y i ∈ Set.Icc (0 : ℝ) 1) ∧
      Metric.hausdorffDist (Set.range x) (Set.Icc (0 : ℝ) 1) ≤ (2 : ℝ) / (2 * 5) ∧
      (∀ i, |y i - x i| < 1 / (2 * (5 : ℝ))) ∧
      ¬ AreWeaklyIsotonic x y := by
  intro S s x y
  refine ⟨?_, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    simp only [S, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> norm_num
  · simp only [S, ThreeAPFree, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    rintro a (rfl | rfl | rfl | rfl) b (rfl | rfl | rfl | rfl) d (rfl | rfl | rfl | rfl) h <;>
      omega
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [s]
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> norm_num [x, s]
  · intro i; fin_cases i <;> norm_num [y]
  · have hx_mem : ∀ i : Fin 4, x i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ by
      fin_cases i <;> norm_num [x, s]
    rw [hausdorffDist_range_Icc_le_iff (by omega) hx_mem]
    intro t ⟨ht0, ht1⟩
    by_cases h1 : t ≤ 3 / 10
    · refine ⟨0, ?_⟩; norm_num [x, s]; rw [abs_le]; exact ⟨by linarith, by linarith⟩
    · by_cases h2 : t ≤ 3 / 5
      · refine ⟨1, ?_⟩; norm_num [x, s]; rw [abs_le]; exact ⟨by linarith, by linarith⟩
      · by_cases h3 : t ≤ 9 / 10
        · refine ⟨2, ?_⟩; norm_num [x, s]; rw [abs_le]; exact ⟨by linarith, by linarith⟩
        · refine ⟨3, ?_⟩; norm_num [x, s]; rw [abs_le]; exact ⟨by linarith, by linarith⟩
  · intro i; fin_cases i <;> norm_num [x, y, s]
  · intro hiso
    have hcmp := areWeaklyIsotonic_iff.mp hiso 1 0 2
    have hx_lt : dist (x 1) (x 0) < dist (x 1) (x 2) := by norm_num [Real.dist_eq, x, s]
    have hy_not_lt : ¬ dist (y 1) (y 0) < dist (y 1) (y 2) := by norm_num [Real.dist_eq, y]
    exact hy_not_lt (hcmp.mp hx_lt)

end PerturbationMargin

/-! ### 4. Similarity-invariant lower bounds (`d_∞`, `d_p`, and average `L^1` / `L^p`) -/

section SimilarityLowerBounds

/-- **Outward-perturbation similarity displacement lower bound**: if `x i₀ < x i₁` and
`x i₁ + 2 * β < x j₀` (`0 ≤ β`), with `y i₀ = x i₀ - β`, `y i₁ = x i₁ + β`, and
`y j₀ = x j₀ - β`, then `β ≤ similarityDisplacement x y`. -/
theorem le_similarityDisplacement_of_two_consecutive_pairs {n : ℕ} {x y : Fin n → ℝ} {β : ℝ}
    (hβ : 0 ≤ β) {i₀ i₁ j₀ : Fin n}
    (hi : x i₀ < x i₁) (hsep : x i₁ + 2 * β < x j₀)
    (hy_i₀ : y i₀ = x i₀ - β) (hy_i₁ : y i₁ = x i₁ + β)
    (hy_j₀ : y j₀ = x j₀ - β) :
    β ≤ similarityDisplacement x y := by
  rcases eq_or_lt_of_le hβ with rfl | hβ_pos
  · exact similarityDisplacement_nonneg x y
  · rw [le_similarityDisplacement_iff]
    intro A
    by_contra hlt
    push Not at hlt
    obtain ⟨a, b, _, hA⟩ := exists_affine_of_dilationEquiv_real A
    have hpt : ∀ p : Fin n, |x p - (a * y p + b)| < β := fun p ↦ by
      simpa only [Real.dist_eq, Function.comp_apply, hA] using
        (dist_le_maxDisplacement x (A ∘ y) p).trans_lt hlt
    have hg0 : 0 < (a - 1) * y i₀ + b := by linarith [(abs_lt.mp (hpt i₀)).2, hy_i₀]
    have hg1 : (a - 1) * y i₁ + b < 0 := by linarith [(abs_lt.mp (hpt i₁)).1, hy_i₁]
    have hg2 : 0 < (a - 1) * y j₀ + b := by linarith [(abs_lt.mp (hpt j₀)).2, hy_j₀]
    have hy01 : y i₀ < y i₁ := by linarith [hy_i₀, hy_i₁]
    have hy12 : y i₁ < y j₀ := by linarith [hy_i₁, hy_j₀]
    nlinarith

/-- The alternating `±β` perturbation `x i + (if Even i then -β else β)` moving every point of `x`
by exact distance `|β|` with alternating signs. -/
def alternatingPerturbation {n : ℕ} (β : ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ x i + if Even (i : ℕ) then -β else β

theorem alternatingPerturbation_def {n : ℕ} (β : ℝ) (x : Fin n → ℝ) :
    alternatingPerturbation β x = fun i : Fin n ↦ x i + if Even (i : ℕ) then -β else β := by
  rfl

@[simp, grind =]
theorem alternatingPerturbation_apply {n : ℕ} (β : ℝ) (x : Fin n → ℝ) (i : Fin n) :
    alternatingPerturbation β x i = x i + if Even (i : ℕ) then -β else β := by
  rfl

/-- Every coordinate of `alternatingPerturbation β x` differs from `x` by `|β|`. -/
theorem abs_alternatingPerturbation_sub {n : ℕ} (β : ℝ) (x : Fin n → ℝ) (i : Fin n) :
    |alternatingPerturbation β x i - x i| = |β| := by
  rw [alternatingPerturbation_apply, add_sub_cancel_left]
  split_ifs
  · exact abs_neg β
  · rfl

private lemma even_add_one_iff (m : ℕ) : Even (m + 1) ↔ ¬ Even m := by
  rw [Nat.even_add_one]

private lemma even_add_two_iff (m : ℕ) : Even (m + 2) ↔ Even m :=
  ⟨fun ⟨k, hk⟩ ↦ ⟨k - 1, by omega⟩, fun ⟨k, hk⟩ ↦ ⟨k + 1, by omega⟩⟩

/-- On any three consecutive indices `(r, r + 1, r + 2)` of a `δ`-separated increasing tuple `x`,
every similarity `A : ℝ ≃ᵈ ℝ` leaves at least one of the three points at distance `≥ β` from its
`alternatingPerturbation β x` image whenever `0 ≤ β < δ / 2`. -/
theorem exists_triple_le_dist_alternatingPerturbation {n : ℕ} {x : Fin n → ℝ} {δ β : ℝ}
    (hβ : 0 ≤ β) (hβδ : β < δ / 2)
    (hsep : ∀ (i j : Fin n), (i : ℕ) + 1 = (j : ℕ) → δ ≤ x j - x i)
    {r : ℕ} (hr : r + 2 < n) (A : ℝ ≃ᵈ ℝ) :
    let i₀ : Fin n := ⟨r, by omega⟩
    let i₁ : Fin n := ⟨r + 1, by omega⟩
    let i₂ : Fin n := ⟨r + 2, hr⟩
    let y := alternatingPerturbation β x
    β ≤ dist (x i₀) (A (y i₀)) ∨
      β ≤ dist (x i₁) (A (y i₁)) ∨
      β ≤ dist (x i₂) (A (y i₂)) := by
  intro i₀ i₁ i₂ y
  rcases eq_or_lt_of_le hβ with rfl | hβ_pos
  · exact Or.inl dist_nonneg
  · by_contra hnot
    push Not at hnot
    rcases hnot with ⟨h0, h1, h2⟩
    obtain ⟨a, b, _, hA⟩ := exists_affine_of_dilationEquiv_real A
    rw [Real.dist_eq, hA] at h0 h1 h2
    have h0_lt := abs_lt.mp h0; have h1_lt := abs_lt.mp h1; have h2_lt := abs_lt.mp h2
    have hdx01 : δ ≤ x i₁ - x i₀ := hsep i₀ i₁ rfl
    have hdx12 : δ ≤ x i₂ - x i₁ := hsep i₁ i₂ rfl
    by_cases hev : Even r
    · have hy0 : y i₀ = x i₀ - β := by simp [y, i₀, hev, sub_eq_add_neg]
      have hy1 : y i₁ = x i₁ + β := by simp [y, i₁, even_add_one_iff, hev]
      have hy2 : y i₂ = x i₂ - β := by simp [y, i₂, even_add_two_iff, hev, sub_eq_add_neg]
      have hg0 : 0 < (a - 1) * y i₀ + b := by linarith [h0_lt.2, hy0]
      have hg1 : (a - 1) * y i₁ + b < 0 := by linarith [h1_lt.1, hy1]
      have hg2 : 0 < (a - 1) * y i₂ + b := by linarith [h2_lt.2, hy2]
      have hy01 : y i₀ < y i₁ := by linarith [hy0, hy1]
      have hy12 : y i₁ < y i₂ := by linarith [hy1, hy2]
      nlinarith
    · have hy0 : y i₀ = x i₀ + β := by simp [y, i₀, hev]
      have hy1 : y i₁ = x i₁ - β := by simp [y, i₁, even_add_one_iff, hev, sub_eq_add_neg]
      have hy2 : y i₂ = x i₂ + β := by simp [y, i₂, even_add_two_iff, hev]
      have hg0 : (a - 1) * y i₀ + b < 0 := by linarith [h0_lt.1, hy0]
      have hg1 : 0 < (a - 1) * y i₁ + b := by linarith [h1_lt.2, hy1]
      have hg2 : (a - 1) * y i₂ + b < 0 := by linarith [h2_lt.1, hy2]
      have hy01 : y i₀ < y i₁ := by linarith [hy0, hy1]
      have hy12 : y i₁ < y i₂ := by linarith [hy1, hy2]
      nlinarith

/-- For `3 ≤ n` and any `δ`-separated increasing configuration `x : Fin n → ℝ` (`0 ≤ β < δ / 2`),
`alternatingPerturbation β x` satisfies
`β ≤ similarityDisplacement x (alternatingPerturbation β x)`. -/
theorem le_similarityDisplacement_alternatingPerturbation {n : ℕ} (hn : 3 ≤ n)
    {x : Fin n → ℝ} {δ β : ℝ} (hβ : 0 ≤ β) (hβδ : β < δ / 2)
    (hsep : ∀ (i j : Fin n), (i : ℕ) + 1 = (j : ℕ) → δ ≤ x j - x i) :
    β ≤ similarityDisplacement x (alternatingPerturbation β x) := by
  rw [le_similarityDisplacement_iff]
  intro A
  rcases exists_triple_le_dist_alternatingPerturbation hβ hβδ hsep (r := 0) (by omega) A with
    h0 | h1 | h2
  · exact h0.trans (dist_le_maxDisplacement x (A ∘ alternatingPerturbation β x) ⟨0, by omega⟩)
  · exact h1.trans (dist_le_maxDisplacement x (A ∘ alternatingPerturbation β x) ⟨1, by omega⟩)
  · exact h2.trans (dist_le_maxDisplacement x (A ∘ alternatingPerturbation β x) ⟨2, by omega⟩)

/-- For `3 ≤ n`, `1 ≤ p`, and any `δ`-separated increasing configuration `x : Fin n → ℝ`
(`0 ≤ β < δ / 2`), every similarity `A : ℝ ≃ᵈ ℝ` satisfies
`β ≤ lpDisplacement p x (A ∘ alternatingPerturbation β x)`. -/
theorem le_lpDisplacement_alternatingPerturbation {n : ℕ} (hn : 3 ≤ n) {p : ℝ} (hp : 1 ≤ p)
    {x : Fin n → ℝ} {δ β : ℝ} (hβ : 0 ≤ β) (hβδ : β < δ / 2)
    (hsep : ∀ (i j : Fin n), (i : ℕ) + 1 = (j : ℕ) → δ ≤ x j - x i) (A : ℝ ≃ᵈ ℝ) :
    β ≤ lpDisplacement p x (A ∘ alternatingPerturbation β x) :=
  (le_similarityDisplacement_alternatingPerturbation hn hβ hβδ hsep).trans
    ((similarityDisplacement_le_maxDisplacement x _ A).trans
      (maxDisplacement_le_lpDisplacement hp x _))

/-- For `3 ≤ n` and any `δ`-separated increasing configuration `x : Fin n → ℝ` (`0 ≤ β < δ / 2`),
every similarity `A : ℝ ≃ᵈ ℝ` satisfies
`β / 5 ≤ l1AvgDisplacement x (A ∘ alternatingPerturbation β x)`. -/
theorem le_l1AvgDisplacement_alternatingPerturbation {n : ℕ} (hn : 3 ≤ n)
    {x : Fin n → ℝ} {δ β : ℝ} (hβ : 0 ≤ β) (hβδ : β < δ / 2)
    (hsep : ∀ (i j : Fin n), (i : ℕ) + 1 = (j : ℕ) → δ ≤ x j - x i) (A : ℝ ≃ᵈ ℝ) :
    β / 5 ≤ l1AvgDisplacement x (A ∘ alternatingPerturbation β x) := by
  let q : ℕ := n / 3
  let idx₀ : Fin q → Fin n := fun b ↦ ⟨3 * b.1, by omega⟩
  let idx₁ : Fin q → Fin n := fun b ↦ ⟨3 * b.1 + 1, by omega⟩
  let idx₂ : Fin q → Fin n := fun b ↦ ⟨3 * b.1 + 2, by omega⟩
  let block : Fin q → Finset (Fin n) := fun b ↦ {idx₀ b, idx₁ b, idx₂ b}
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin q))) block := by
    intro b₁ _ b₂ _ hne
    change Disjoint (block b₁) (block b₂)
    rw [Finset.disjoint_left]
    intro idx hm₁ hm₂
    simp only [block, Finset.mem_insert, Finset.mem_singleton] at hm₁ hm₂
    have hb_ne : b₁.1 ≠ b₂.1 := Fin.val_ne_of_ne hne
    rcases hm₁ with rfl | rfl | rfl <;> rcases hm₂ with h | h | h <;>
      simp only [idx₀, idx₁, idx₂, Fin.ext_iff] at h <;> omega
  have hblock_lb : ∀ b : Fin q,
      β ≤ ∑ i ∈ block b, dist (x i) ((A ∘ alternatingPerturbation β x) i) := fun b ↦ by
    rcases exists_triple_le_dist_alternatingPerturbation hβ hβδ hsep (r := 3 * b.1) (by omega) A
      with h0 | h1 | h2
    · exact h0.trans (Finset.single_le_sum
        (f := fun i ↦ dist (x i) ((A ∘ alternatingPerturbation β x) i))
        (fun _ _ ↦ dist_nonneg) (Finset.mem_insert_self (idx₀ b) _))
    · exact h1.trans (Finset.single_le_sum
        (f := fun i ↦ dist (x i) ((A ∘ alternatingPerturbation β x) i))
        (fun _ _ ↦ dist_nonneg) (Finset.mem_insert_of_mem (Finset.mem_insert_self (idx₁ b) _)))
    · exact h2.trans (Finset.single_le_sum
        (f := fun i ↦ dist (x i) ((A ∘ alternatingPerturbation β x) i))
        (fun _ _ ↦ dist_nonneg)
        (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))
  have hsum_lb : (q : ℝ) * β ≤
      ∑ i : Fin n, dist (x i) ((A ∘ alternatingPerturbation β x) i) := by
    calc (q : ℝ) * β = ∑ _b : Fin q, β := by simp
      _ ≤ ∑ b : Fin q, ∑ i ∈ block b, dist (x i) ((A ∘ alternatingPerturbation β x) i) :=
          Finset.sum_le_sum fun b _ ↦ hblock_lb b
      _ = ∑ i ∈ Finset.univ.biUnion block, dist (x i) ((A ∘ alternatingPerturbation β x) i) :=
          (Finset.sum_biUnion hdisj).symm
      _ ≤ ∑ i : Fin n, dist (x i) ((A ∘ alternatingPerturbation β x) i) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ dist_nonneg
  have hn_le_5q : (n : ℝ) ≤ 5 * (q : ℝ) := by exact_mod_cast (show n ≤ 5 * q by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  rw [l1AvgDisplacement_def, le_inv_mul_iff₀ hn_pos]
  calc (n : ℝ) * (β / 5) ≤ (5 * (q : ℝ)) * (β / 5) :=
        mul_le_mul_of_nonneg_right hn_le_5q (by positivity)
    _ = (q : ℝ) * β := by ring
    _ ≤ ∑ i : Fin n, dist (x i) ((A ∘ alternatingPerturbation β x) i) := hsum_lb

/-- For `3 ≤ n`, `1 ≤ p`, and any `δ`-separated increasing configuration `x : Fin n → ℝ`
(`0 ≤ β < δ / 2`), every similarity `A : ℝ ≃ᵈ ℝ` satisfies
`β / 5 ≤ lpAvgDisplacement p x (A ∘ alternatingPerturbation β x)`. -/
theorem le_lpAvgDisplacement_alternatingPerturbation {n : ℕ} (hn : 3 ≤ n) {p : ℝ} (hp : 1 ≤ p)
    {x : Fin n → ℝ} {δ β : ℝ} (hβ : 0 ≤ β) (hβδ : β < δ / 2)
    (hsep : ∀ (i j : Fin n), (i : ℕ) + 1 = (j : ℕ) → δ ≤ x j - x i) (A : ℝ ≃ᵈ ℝ) :
    β / 5 ≤ lpAvgDisplacement p x (A ∘ alternatingPerturbation β x) :=
  (le_l1AvgDisplacement_alternatingPerturbation hn hβ hβδ hsep A).trans
    (l1AvgDisplacement_le_lpAvgDisplacement hp x (A ∘ alternatingPerturbation β x))

end SimilarityLowerBounds

/-! ### 5. Main lower-bound theorems (`pr:ap` and `d_p` / average `L^1` and `L^p` extensions) -/

section MainLowerBounds

/-- **Quantitative Behrend-rate lower bound for `1`-dimensional ordinal embedding**:
there exist constants `c₀ > 0`, `C > 0`, and `α₀ > 0` such that for every `α` with `0 < α ≤ α₀`,
there exist `n > 0` and injective `x, y : Fin n → ℝ` in `[0, 1]` satisfying `δ_H(x, [0, 1]) ≤ α`,
`AreWeaklyIsotonic x y`, and simultaneous `c₀ * α * exp (-C * √(log (1 / α)))` lower bounds on
both `similarityDisplacement x y` and `⨅ A : ℝ ≃ᵈ ℝ, l1AvgDisplacement x (A ∘ y)`. -/
theorem exists_weaklyIsotonic_similarityDisplacement_exp_sqrt_log :
    ∃ (c₀ C α₀ : ℝ), 0 < c₀ ∧ 0 < C ∧ 0 < α₀ ∧
      ∀ α : ℝ, 0 < α → α ≤ α₀ →
        ∃ (n : ℕ) (x y : Fin n → ℝ),
          0 < n ∧ Function.Injective x ∧ Function.Injective y ∧
          (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) ∧
          (∀ i, y i ∈ Set.Icc (0 : ℝ) 1) ∧
          Metric.hausdorffDist (Set.range x) (Set.Icc (0 : ℝ) 1) ≤ α ∧
          AreWeaklyIsotonic x y ∧
          c₀ * α * Real.exp (-C * Real.sqrt (Real.log (1 / α))) ≤
            similarityDisplacement x y ∧
          c₀ * α * Real.exp (-C * Real.sqrt (Real.log (1 / α))) ≤
            ⨅ A : ℝ ≃ᵈ ℝ, l1AvgDisplacement x (A ∘ y) := by
  obtain ⟨cG, hcG, hgraham⟩ := graham_bounded_gap_threeAPFree
  let B : ℝ := Real.sqrt (4 / cG) + 1
  have hB_pos : 0 < B := by positivity
  let R₀ : ℝ := max 10 (2 * B + 10)
  let α₀ : ℝ := Real.exp (-(R₀ ^ 2))
  refine ⟨1 / 200, B, α₀, by norm_num, hB_pos, Real.exp_pos _, fun α hα_pos hα_le ↦ ?_⟩
  let Lα : ℝ := Real.log (1 / α)
  have hLα_ge : R₀ ^ 2 ≤ Lα := by
    refine (Real.le_log_iff_exp_le (one_div_pos.mpr hα_pos)).mpr ?_
    rw [one_div, le_inv_comm₀ (Real.exp_pos _) hα_pos, ← Real.exp_neg]
    exact hα_le
  have hR₀_ge10 : 10 ≤ R₀ := le_max_left _ _
  have hR₀_geB : 2 * B + 10 ≤ R₀ := le_max_right _ _
  have hLα_pos : 0 < Lα := by nlinarith
  have hsqrtL_ge : R₀ ≤ Real.sqrt Lα :=
    (Real.sqrt_sq (by positivity : 0 ≤ R₀)).symm ▸ Real.sqrt_le_sqrt hLα_ge
  have hα_lt_tenth : α < 1 / 10 := by
    have hexp10 : (10 : ℝ) < Real.exp Lα := by
      linarith [Real.add_one_le_exp Lα, show (100 : ℝ) ≤ Lα by nlinarith]
    rw [Real.exp_log (one_div_pos.mpr hα_pos)] at hexp10
    linarith [(lt_div_iff₀ hα_pos).mp hexp10]
  let k : ℕ := ⌈Real.exp (B * Real.sqrt Lα)⌉₊
  have hk_ge2 : 2 ≤ k := by
    have hB1 : 1 ≤ B := by dsimp [B]; linarith [Real.sqrt_nonneg (4 / cG)]
    have h10 : (10 : ℝ) ≤ B * Real.sqrt Lα := by nlinarith
    have h2 : (2 : ℝ) ≤ Real.exp (B * Real.sqrt Lα) := by
      linarith [Real.add_one_le_exp (B * Real.sqrt Lα)]
    exact_mod_cast h2.trans (Nat.le_ceil _)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk_ge_exp : Real.exp (B * Real.sqrt Lα) ≤ (k : ℝ) := Nat.le_ceil _
  have hk_le_two_exp : (k : ℝ) ≤ 2 * Real.exp (B * Real.sqrt Lα) := by
    linarith [Nat.ceil_lt_add_one (Real.exp_pos (B * Real.sqrt Lα)).le,
      Real.one_le_exp (by positivity : 0 ≤ B * Real.sqrt Lα)]
  obtain ⟨MG, _, hMG_lb, SG, hSG_sub, h1_SG, _, hSG_ap, hSG_gap⟩ := hgraham k hk_ge2
  have h4k_div_le_MG : 4 * ((k : ℝ) / α) ≤ (MG : ℝ) := by
    have hlogk_ge : B * Real.sqrt Lα ≤ Real.log (k : ℝ) :=
      (Real.le_log_iff_exp_le hk_pos).mpr hk_ge_exp
    have hcG_B2 : 4 ≤ cG * B ^ 2 := by
      have hsqrt_le : Real.sqrt (4 / cG) ≤ B := by dsimp [B]; linarith
      have hsq : 4 / cG ≤ B ^ 2 :=
        (Real.sq_sqrt (by positivity : 0 ≤ 4 / cG)).symm ▸
          pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
      linarith [(div_le_iff₀ hcG).mp hsq]
    have hcG_logk2 : 4 * Lα ≤ cG * (Real.log (k : ℝ)) ^ 2 := by
      calc 4 * Lα = 4 * (Real.sqrt Lα) ^ 2 := by rw [Real.sq_sqrt hLα_pos.le]
        _ ≤ (cG * B ^ 2) * (Real.sqrt Lα) ^ 2 := mul_le_mul_of_nonneg_right hcG_B2 (sq_nonneg _)
        _ = cG * (B * Real.sqrt Lα) ^ 2 := by ring
        _ ≤ cG * (Real.log (k : ℝ)) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hlogk_ge 2) hcG.le
    have h8_le_exp3 : (8 : ℝ) ≤ Real.exp 3 := by
      have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      calc (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
        _ ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) h2 3
        _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
    have hexp_sum : 3 + B * Real.sqrt Lα + Lα ≤ 4 * Lα := by
      have h2 := mul_le_mul_of_nonneg_right (show 2 * B ≤ Real.sqrt Lα by linarith)
        (Real.sqrt_nonneg Lα)
      rw [Real.mul_self_sqrt hLα_pos.le] at h2
      nlinarith
    calc 4 * ((k : ℝ) / α) = 4 * (k : ℝ) * (1 / α) := by ring
      _ ≤ 4 * (2 * Real.exp (B * Real.sqrt Lα)) * Real.exp Lα := by
          rw [Real.exp_log (one_div_pos.mpr hα_pos)]; gcongr
      _ = 8 * Real.exp (B * Real.sqrt Lα) * Real.exp Lα := by ring
      _ ≤ Real.exp 3 * Real.exp (B * Real.sqrt Lα) * Real.exp Lα := by gcongr
      _ = Real.exp (3 + B * Real.sqrt Lα + Lα) := by rw [← Real.exp_add, ← Real.exp_add]
      _ ≤ Real.exp (cG * (Real.log (k : ℝ)) ^ 2) := Real.exp_le_exp.mpr (hexp_sum.trans hcG_logk2)
      _ = (k : ℝ) ^ (cG * Real.log (k : ℝ)) := by rw [Real.rpow_def_of_pos hk_pos]; ring_nf
      _ ≤ (MG : ℝ) := hMG_lb
  have hk_α_ge20 : (20 : ℝ) ≤ (k : ℝ) / α := by
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge2
    rw [le_div_iff₀ hα_pos]; nlinarith
  let M' : ℕ := ⌈2 * ((k : ℝ) / α)⌉₊
  have hM'_ge_2k_α : 2 * ((k : ℝ) / α) ≤ (M' : ℝ) := Nat.le_ceil _
  have hM'_ge1 : 1 ≤ M' := by exact_mod_cast (show (1 : ℝ) ≤ (M' : ℝ) by linarith)
  have hM'_le_3k_α : (M' : ℝ) ≤ 3 * ((k : ℝ) / α) := by
    linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * ((k : ℝ) / α))]
  have hM'_le_MG : M' ≤ MG := by exact_mod_cast (show (M' : ℝ) ≤ (MG : ℝ) by linarith)
  let S' : Finset ℤ := SG.filter fun z ↦ z ≤ (M' : ℤ)
  have h1_S' : (1 : ℤ) ∈ S' := Finset.mem_filter.mpr ⟨h1_SG, by exact_mod_cast hM'_ge1⟩
  let n : ℕ := S'.card
  have hn_pos : 0 < n := Finset.card_pos.mpr ⟨1, h1_S'⟩
  have hS'_ap : ThreeAPFree (S' : Set ℤ) :=
    hSG_ap.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))
  let emb : Fin n ↪o ℤ := S'.orderEmbOfFin rfl
  let D : ℝ := (M' : ℝ) + 1
  have hD_pos : 0 < D := by positivity
  let x : Fin n → ℝ := fun i ↦ (emb i : ℝ) / D
  have hx_inj : Function.Injective x := fun i j hij ↦ by
    have hmul := congr_arg (· * D) hij
    dsimp [x] at hmul
    field_simp [hD_pos.ne'] at hmul
    exact emb.injective (by exact_mod_cast hmul)
  have hx_bounds : ∀ i : Fin n, 1 / D ≤ x i ∧ x i ≤ (M' : ℝ) / D := fun i ↦ by
    have hi_mem := Finset.orderEmbOfFin_mem S' rfl i
    have hi_lo : (1 : ℤ) ≤ emb i := (hSG_sub (Finset.mem_filter.mp hi_mem).1).1
    have hi_hi : emb i ≤ (M' : ℤ) := (Finset.mem_filter.mp hi_mem).2
    exact ⟨div_le_div_of_nonneg_right (by exact_mod_cast hi_lo) hD_pos.le,
      div_le_div_of_nonneg_right (by exact_mod_cast hi_hi) hD_pos.le⟩
  have hx_Icc : ∀ i : Fin n, x i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦
    ⟨(by positivity : (0 : ℝ) ≤ 1 / D).trans (hx_bounds i).1,
      (hx_bounds i).2.trans ((div_le_one hD_pos).mpr (by dsimp [D]; linarith))⟩
  have hx_hausdorff : Metric.hausdorffDist (Set.range x) (Set.Icc (0 : ℝ) 1) ≤ α := by
    rw [hausdorffDist_range_Icc_le_iff hn_pos hx_Icc]
    intro u ⟨hu0, hu1⟩
    let t : ℝ := u * D
    let t₀ : ℝ := min t ((M' : ℝ) - (k : ℝ) / 2)
    have hM'_ge_2k : 2 * (k : ℝ) ≤ (M' : ℝ) := by
      have : (k : ℝ) ≤ (k : ℝ) / α := le_div_self hk_pos.le hα_pos (by linarith)
      linarith
    have ht₀_mem : t₀ ∈ Set.Icc (0 : ℝ) (MG : ℝ) :=
      ⟨le_min (mul_nonneg hu0 hD_pos.le) (by linarith),
        (min_le_right _ _).trans ((by linarith : (M' : ℝ) - (k : ℝ) / 2 ≤ (M' : ℝ)).trans
          (by exact_mod_cast hM'_le_MG))⟩
    obtain ⟨z, hz_SG, hz_dist⟩ := hSG_gap t₀ ht₀_mem
    have hz_S' : z ∈ S' := Finset.mem_filter.mpr ⟨hz_SG, by
      exact_mod_cast (show (z : ℝ) ≤ (M' : ℝ) by
        linarith [(abs_le.mp hz_dist).1, min_le_right t ((M' : ℝ) - (k : ℝ) / 2)])⟩
    have hz_range : z ∈ Set.range emb := by rwa [Finset.range_orderEmbOfFin]
    rcases hz_range with ⟨i, hi_eq⟩
    refine ⟨i, ?_⟩
    have htt₀ : |t - t₀| ≤ (k : ℝ) := by
      have ht_le_D : t ≤ (M' : ℝ) + 1 := by dsimp [t, D]; nlinarith
      by_cases hcmp : t ≤ (M' : ℝ) - (k : ℝ) / 2
      · simp [t₀, min_eq_left hcmp, hk_pos.le]
      · push Not at hcmp
        rw [show t₀ = (M' : ℝ) - (k : ℝ) / 2 from min_eq_right hcmp.le, abs_of_pos (by linarith)]
        have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge2
        linarith
    have htz : |t - (emb i : ℝ)| ≤ (3 / 2) * (k : ℝ) := by
      rw [hi_eq]
      calc |t - (z : ℝ)| = |(t - t₀) + (t₀ - (z : ℝ))| := by ring_nf
        _ ≤ |t - t₀| + |t₀ - (z : ℝ)| := abs_add_le _ _
        _ ≤ (3 / 2) * (k : ℝ) := by linarith
    have hM'_pos : (0 : ℝ) < (M' : ℝ) := by exact_mod_cast hM'_ge1
    rw [show u - x i = (t - (emb i : ℝ)) / D by dsimp [x, t]; field_simp [hD_pos.ne'],
      abs_div, abs_of_pos hD_pos]
    calc |t - (emb i : ℝ)| / D
        ≤ ((3 / 2) * (k : ℝ)) / D := div_le_div_of_nonneg_right htz hD_pos.le
      _ ≤ (2 * (k : ℝ)) / (M' : ℝ) :=
          div_le_div₀ (by positivity) (by linarith) hM'_pos (by dsimp [D]; linarith)
      _ ≤ α := by
          rw [div_le_iff₀ hM'_pos]
          have hmul : 2 * (k : ℝ) ≤ (M' : ℝ) * α :=
            (div_le_iff₀ hα_pos).mp (by simpa only [mul_div_assoc] using hM'_ge_2k_α)
          linarith
  have hn_ge3 : 3 ≤ n := by
    have hinv := inv_two_mul_le_of_hausdorffDist_range_Icc_le hn_pos hx_Icc hx_hausdorff
    have h2n : 1 ≤ 2 * (n : ℝ) * α := by
      rwa [inv_le_iff_one_le_mul₀ (by positivity : (0 : ℝ) < 2 * (n : ℝ)), mul_comm α _] at hinv
    by_contra hlt
    have : (n : ℝ) ≤ 2 := by exact_mod_cast (show n ≤ 2 by omega)
    nlinarith
  let β : ℝ := 1 / (5 * D)
  have hβ_pos : 0 < β := by positivity
  let y : Fin n → ℝ := alternatingPerturbation β x
  have hy_Icc : ∀ i : Fin n, y i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ by
    obtain ⟨hlo, hhi⟩ := hx_bounds i
    have hdiff := abs_le.mp (le_of_eq (abs_alternatingPerturbation_sub β x i))
    rw [abs_of_pos hβ_pos] at hdiff
    have hβ_lt_inv : β ≤ 1 / D := div_le_div_of_nonneg_left zero_le_one hD_pos (by linarith)
    have h1_sub : (M' : ℝ) / D + 1 / D = 1 := by dsimp [D]; field_simp [hD_pos.ne']
    exact ⟨by linarith, by linarith⟩
  have hiso : AreWeaklyIsotonic x y :=
    areWeaklyIsotonic_of_perturbation_lt_quarter_inv hD_pos hS'_ap
      (fun i ↦ Finset.orderEmbOfFin_mem S' rfl i) emb.injective (fun _ ↦ rfl) fun i ↦ by
        rw [abs_alternatingPerturbation_sub, abs_of_pos hβ_pos]
        exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
  have hy_inj : Function.Injective y := hiso.injective_iff.mp hx_inj
  have hx_sep : ∀ (i j : Fin n), (i : ℕ) + 1 = (j : ℕ) → 1 / D ≤ x j - x i := fun i j hij ↦ by
    have hemb_lt : emb i + 1 ≤ emb j := emb.strictMono (by rw [Fin.lt_def]; omega)
    have hemb_diff : (1 : ℝ) ≤ (emb j : ℝ) - (emb i : ℝ) := by
      have hcast : (emb i : ℝ) + 1 ≤ (emb j : ℝ) := by exact_mod_cast hemb_lt
      linarith
    dsimp [x]; rw [← sub_div]; exact div_le_div_of_nonneg_right hemb_diff hD_pos.le
  have hβ_lt_half : β < (1 / D) / 2 := by
    dsimp [β]; rw [div_div]; exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
  have hsim_lb : β ≤ similarityDisplacement x y :=
    le_similarityDisplacement_alternatingPerturbation hn_ge3 hβ_pos.le hβ_lt_half hx_sep
  have hl1_lb : β / 5 ≤ ⨅ A : ℝ ≃ᵈ ℝ, l1AvgDisplacement x (A ∘ y) := by
    have : Nonempty (ℝ ≃ᵈ ℝ) := ⟨DilationEquiv.refl ℝ⟩
    exact le_ciInf fun A ↦
      le_l1AvgDisplacement_alternatingPerturbation hn_ge3 hβ_pos.le hβ_lt_half hx_sep A
  have hrate_le : (1 / 200 : ℝ) * α * Real.exp (-B * Real.sqrt Lα) ≤ β / 5 := by
    have hD_ub : D ≤ 4 * ((k : ℝ) / α) := by dsimp [D]; linarith
    have h25D_ub : 25 * D ≤ (200 / α) * Real.exp (B * Real.sqrt Lα) := by
      calc 25 * D ≤ 25 * (4 * ((k : ℝ) / α)) := by linarith
        _ = (100 / α) * (k : ℝ) := by ring
        _ ≤ (100 / α) * (2 * Real.exp (B * Real.sqrt Lα)) :=
            mul_le_mul_of_nonneg_left hk_le_two_exp (by positivity)
        _ = (200 / α) * Real.exp (B * Real.sqrt Lα) := by ring
    rw [show β / 5 = 1 / (25 * D) by dsimp [β]; ring_nf]
    calc (1 / 200 : ℝ) * α * Real.exp (-B * Real.sqrt Lα)
        = 1 / ((200 / α) * Real.exp (B * Real.sqrt Lα)) := by
          rw [show -B * Real.sqrt Lα = -(B * Real.sqrt Lα) by ring, Real.exp_neg]
          field_simp [hα_pos.ne', (Real.exp_pos _).ne']
      _ ≤ 1 / (25 * D) := one_div_le_one_div_of_le (by positivity) h25D_ub
  exact ⟨n, x, y, hn_pos, hx_inj, hy_inj, hx_Icc, hy_Icc, hx_hausdorff, hiso,
    hrate_le.trans ((by linarith : β / 5 ≤ β).trans hsim_lb), hrate_le.trans hl1_lb⟩

private lemma rpow_one_add_le_exp_sqrt_log {c₀ C ε α : ℝ} (hc₀ : 0 < c₀) (hε : 0 < ε)
    (hα_pos : 0 < α) (hα1 : α ≤ 1) :
    (c₀ * Real.exp (-(C ^ 2 / (4 * ε)))) * α ^ (1 + ε) ≤
      c₀ * α * Real.exp (-C * Real.sqrt (Real.log (1 / α))) := by
  let L : ℝ := Real.log (1 / α)
  have hL_nonneg : 0 ≤ L := Real.log_nonneg (one_le_one_div hα_pos hα1)
  have hsq : -C * Real.sqrt L ≥ -ε * L - C ^ 2 / (4 * ε) := by
    have hnonneg : 0 ≤ ε * (Real.sqrt L - C / (2 * ε)) ^ 2 := by positivity
    have hexpand :
        ε * (Real.sqrt L - C / (2 * ε)) ^ 2 =
          ε * (Real.sqrt L) ^ 2 - C * Real.sqrt L + C ^ 2 / (4 * ε) := by
      field_simp [hε.ne']; ring
    rw [Real.sq_sqrt hL_nonneg] at hexpand
    linarith
  have hα_rpow : α ^ (1 + ε) = α * Real.exp (-ε * L) := by
    rw [Real.rpow_add hα_pos, Real.rpow_one, Real.rpow_def_of_pos hα_pos]
    have hlog_inv : Real.log α = -L := by
      dsimp [L]; rw [one_div, Real.log_inv, neg_neg]
    rw [hlog_inv]; ring_nf
  rw [hα_rpow]
  calc (c₀ * Real.exp (-(C ^ 2 / (4 * ε)))) * (α * Real.exp (-ε * L))
      = c₀ * α * (Real.exp (-(C ^ 2 / (4 * ε))) * Real.exp (-ε * L)) := by ring
    _ = c₀ * α * Real.exp (-ε * L - C ^ 2 / (4 * ε)) := by rw [← Real.exp_add]; ring_nf
    _ ≤ c₀ * α * Real.exp (-C * Real.sqrt L) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsq) (by positivity)

/-- **Uniform-choice near-linear lower bound for `1`-dimensional ordinal embedding**:
there exist `α₀ > 0` and a positive constant function `c : ℝ → ℝ` (`c ε > 0` for `ε > 0`,
independent of `α`) such that for every `0 < α ≤ α₀`, a single pair of injective `n`-tuples `x, y`
in `[0, 1]` (independent of `ε`) satisfies `δ_H(x, [0, 1]) ≤ α`, `AreWeaklyIsotonic x y`, and
`c ε * α ^ (1 + ε) ≤ similarityDisplacement x y` for every `ε > 0`. -/
theorem proposition_pr_ap_choice_uniform :
    ∃ (α₀ : ℝ) (c : ℝ → ℝ), 0 < α₀ ∧ (∀ ε : ℝ, 0 < ε → 0 < c ε) ∧
      ∀ α : ℝ, 0 < α → α ≤ α₀ →
        ∃ (n : ℕ) (x y : Fin n → ℝ),
          0 < n ∧ Function.Injective x ∧ Function.Injective y ∧
          (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) ∧
          (∀ i, y i ∈ Set.Icc (0 : ℝ) 1) ∧
          Metric.hausdorffDist (Set.range x) (Set.Icc (0 : ℝ) 1) ≤ α ∧
          AreWeaklyIsotonic x y ∧
          ∀ ε : ℝ, 0 < ε → c ε * α ^ (1 + ε) ≤ similarityDisplacement x y := by
  obtain ⟨c₀, C, α₀, hc₀, _, hα₀, hmain⟩ :=
    exists_weaklyIsotonic_similarityDisplacement_exp_sqrt_log
  refine ⟨min α₀ 1, fun ε ↦ c₀ * Real.exp (-(C ^ 2 / (4 * ε))), lt_min hα₀ zero_lt_one,
    fun ε _ ↦ mul_pos hc₀ (Real.exp_pos _), fun α hα_pos hα_le ↦ ?_⟩
  obtain ⟨n, x, y, hn, hx_inj, hy_inj, hx, hy, hH, hiso, hsim, _⟩ :=
    hmain α hα_pos (hα_le.trans (min_le_left _ _))
  exact ⟨n, x, y, hn, hx_inj, hy_inj, hx, hy, hH, hiso, fun ε hε ↦
    (rpow_one_add_le_exp_sqrt_log hc₀ hε hα_pos (hα_le.trans (min_le_right _ _))).trans hsim⟩

/-- **Near-linear lower bound for `1`-dimensional ordinal embedding**:
for every `ε > 0`, there exist `c > 0` and `α₀ > 0` such that for all `0 < α ≤ α₀`, there exist
`n > 0` and injective configurations `x, y : Fin n → ℝ` in `[0, 1]` with Hausdorff distance
`δ_H(x, [0, 1]) ≤ α`, `AreWeaklyIsotonic x y`, and
`c * α ^ (1 + ε) ≤ similarityDisplacement x y`. -/
theorem proposition_pr_ap (ε : ℝ) (hε : 0 < ε) :
    ∃ c > (0 : ℝ), ∃ α₀ > (0 : ℝ),
      ∀ α : ℝ, 0 < α → α ≤ α₀ →
        ∃ (n : ℕ) (x y : Fin n → ℝ),
          0 < n ∧ Function.Injective x ∧ Function.Injective y ∧
          (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) ∧
          (∀ i, y i ∈ Set.Icc (0 : ℝ) 1) ∧
          Metric.hausdorffDist (Set.range x) (Set.Icc (0 : ℝ) 1) ≤ α ∧
          AreWeaklyIsotonic x y ∧
          c * α ^ (1 + ε) ≤ similarityDisplacement x y := by
  obtain ⟨α₀, c, hα₀, hc, hunif⟩ := proposition_pr_ap_choice_uniform
  refine ⟨c ε, hc ε hε, α₀, hα₀, fun α hα_pos hα_le ↦ ?_⟩
  obtain ⟨n, x, y, hn, hx_inj, hy_inj, hx, hy, hH, hiso, hbound⟩ := hunif α hα_pos hα_le
  exact ⟨n, x, y, hn, hx_inj, hy_inj, hx, hy, hH, hiso, hbound ε hε⟩

/-- **`L^p` displacement lower bound (`p ≥ 1`)**: for every `p ≥ 1` and `ε > 0`, there exist
`c > 0` and `α₀ > 0` such that for all `0 < α ≤ α₀`, there exist `n > 0` and injective weakly
isotonic `x, y : Fin n → ℝ` in `[0, 1]` with `δ_H(x, [0, 1]) ≤ α` and
`c * α ^ (1 + ε) ≤ lpDisplacement p x (A ∘ y)` for every similarity `A : ℝ ≃ᵈ ℝ`. -/
theorem proposition_pr_ap_lp {p : ℝ} (hp : 1 ≤ p) (ε : ℝ) (hε : 0 < ε) :
    ∃ c > (0 : ℝ), ∃ α₀ > (0 : ℝ),
      ∀ α : ℝ, 0 < α → α ≤ α₀ →
        ∃ (n : ℕ) (x y : Fin n → ℝ),
          0 < n ∧ Function.Injective x ∧ Function.Injective y ∧
          (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) ∧
          (∀ i, y i ∈ Set.Icc (0 : ℝ) 1) ∧
          Metric.hausdorffDist (Set.range x) (Set.Icc (0 : ℝ) 1) ≤ α ∧
          AreWeaklyIsotonic x y ∧
          ∀ A : ℝ ≃ᵈ ℝ, c * α ^ (1 + ε) ≤ lpDisplacement p x (A ∘ y) := by
  obtain ⟨c, hc, α₀, hα₀, hap⟩ := proposition_pr_ap ε hε
  refine ⟨c, hc, α₀, hα₀, fun α hα_pos hα_le ↦ ?_⟩
  obtain ⟨n, x, y, hn, hx_inj, hy_inj, hx, hy, hH, hiso, hsim⟩ := hap α hα_pos hα_le
  refine ⟨n, x, y, hn, hx_inj, hy_inj, hx, hy, hH, hiso, fun A ↦ ?_⟩
  exact hsim.trans
    ((similarityDisplacement_le_maxDisplacement x y A).trans
      (maxDisplacement_le_lpDisplacement hp x (A ∘ y)))

/-- **Normalized average `L^1` displacement lower bound**: for every `ε > 0`, there exist `c > 0`
and `α₀ > 0` such that for all `0 < α ≤ α₀`, there exist `n > 0` and injective weakly isotonic
`x, y : Fin n → ℝ` in `[0, 1]` with `δ_H(x, [0, 1]) ≤ α` and
`c * α ^ (1 + ε) ≤ l1AvgDisplacement x (A ∘ y)` for every similarity `A : ℝ ≃ᵈ ℝ`. -/
theorem proposition_pr_ap_l1Avg (ε : ℝ) (hε : 0 < ε) :
    ∃ c > (0 : ℝ), ∃ α₀ > (0 : ℝ),
      ∀ α : ℝ, 0 < α → α ≤ α₀ →
        ∃ (n : ℕ) (x y : Fin n → ℝ),
          0 < n ∧ Function.Injective x ∧ Function.Injective y ∧
          (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) ∧
          (∀ i, y i ∈ Set.Icc (0 : ℝ) 1) ∧
          Metric.hausdorffDist (Set.range x) (Set.Icc (0 : ℝ) 1) ≤ α ∧
          AreWeaklyIsotonic x y ∧
          ∀ A : ℝ ≃ᵈ ℝ, c * α ^ (1 + ε) ≤ l1AvgDisplacement x (A ∘ y) := by
  obtain ⟨c₀, C, α₀, hc₀, _, hα₀, hmain⟩ :=
    exists_weaklyIsotonic_similarityDisplacement_exp_sqrt_log
  refine ⟨c₀ * Real.exp (-(C ^ 2 / (4 * ε))), mul_pos hc₀ (Real.exp_pos _),
    min α₀ 1, lt_min hα₀ zero_lt_one, fun α hα_pos hα_le ↦ ?_⟩
  obtain ⟨n, x, y, hn, hx_inj, hy_inj, hx, hy, hH, hiso, _, hl1⟩ :=
    hmain α hα_pos (hα_le.trans (min_le_left _ _))
  refine ⟨n, x, y, hn, hx_inj, hy_inj, hx, hy, hH, hiso, fun A ↦ ?_⟩
  have hle_inf :=
    (rpow_one_add_le_exp_sqrt_log hc₀ hε hα_pos (hα_le.trans (min_le_right _ _))).trans hl1
  exact hle_inf.trans
    (ciInf_le ⟨0, by rintro _ ⟨B, rfl⟩; exact l1AvgDisplacement_nonneg x (B ∘ y)⟩ A)

/-- **Normalized average `L^p` displacement lower bound (`p ≥ 1`)**: for every `p ≥ 1` and `ε > 0`,
there exist `c > 0` and `α₀ > 0` such that for all `0 < α ≤ α₀`, there exist `n > 0` and injective
weakly isotonic `x, y : Fin n → ℝ` in `[0, 1]` with `δ_H(x, [0, 1]) ≤ α` and
`c * α ^ (1 + ε) ≤ lpAvgDisplacement p x (A ∘ y)` for every similarity `A : ℝ ≃ᵈ ℝ`. -/
theorem proposition_pr_ap_lpAvg {p : ℝ} (hp : 1 ≤ p) (ε : ℝ) (hε : 0 < ε) :
    ∃ c > (0 : ℝ), ∃ α₀ > (0 : ℝ),
      ∀ α : ℝ, 0 < α → α ≤ α₀ →
        ∃ (n : ℕ) (x y : Fin n → ℝ),
          0 < n ∧ Function.Injective x ∧ Function.Injective y ∧
          (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) ∧
          (∀ i, y i ∈ Set.Icc (0 : ℝ) 1) ∧
          Metric.hausdorffDist (Set.range x) (Set.Icc (0 : ℝ) 1) ≤ α ∧
          AreWeaklyIsotonic x y ∧
          ∀ A : ℝ ≃ᵈ ℝ, c * α ^ (1 + ε) ≤ lpAvgDisplacement p x (A ∘ y) := by
  obtain ⟨c, hc, α₀, hα₀, hl1⟩ := proposition_pr_ap_l1Avg ε hε
  refine ⟨c, hc, α₀, hα₀, fun α hα_pos hα_le ↦ ?_⟩
  obtain ⟨n, x, y, hn, hx_inj, hy_inj, hx, hy, hH, hiso, hbound⟩ := hl1 α hα_pos hα_le
  exact ⟨n, x, y, hn, hx_inj, hy_inj, hx, hy, hH, hiso, fun A ↦
    (hbound A).trans (l1AvgDisplacement_le_lpAvgDisplacement hp x (A ∘ y))⟩

end MainLowerBounds

end Papers.arxiv_1904_12994
