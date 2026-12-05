module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oswin Aichholzer, Matias Korman, Yoshio
   Okamoto, Irene Parada, Daniel Perz, André van Renssen, Birgit Vogtenhuber, "Graphs with large
   total angular resolution", arXiv:1908.06504, https://arxiv.org/abs/1908.06504. Original paper
   copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1908_06504.HardnessForwardDefs

/-!
# Horizontal Bucket Separation and Injectivity for `tarGraphCore`

Proves the `y`-coordinate bucket separation theorem (`fvYBucket_eq_of_fvY_eq`), variable-gadget
coordinate properties (`fvCoord_of_fvVarAB`, `fvVarAB_bounds`, `fvVarAB_injective`), and global
injectivity of the forward embedding (`fvCoord_injective`, `fwdCoord_injective`) for Section 3 and
Appendix E of `arXiv:1908.06504`.

## Main results

- `fvY_in_bucket`, `fvYBucket_eq_of_fvY_eq`: exact `y`-bucket characterization and separation.
- `fvCoord_of_fvVarAB`, `fvVarAB_bounds`, `fvYBucket_var_cases`, `fvVarAB_injective`: local
  variable-gadget coordinate API.
- `fvCoord_injective`, `fwdCoord_injective`: injectivity of the forward coordinate map on
  `(tarGraphCore φ).vertices`.
-/

public section

namespace Papers.arxiv_1908_06504

open Function
open Cslib.Complexity Cslib.Logic.PL

section ForwardCoordinates

/-! ### Disjointness of `y`-coordinate buckets and injectivity of `fvCoord` -/

/-- Exact `y`-characterization for every `YBucket`. -/
theorem fvY_in_bucket {φ : CNF ℕ} {σ : ℕ → Bool} (hvalid : φ.IsExactThreeDistinct) (hne : φ ≠ [])
    {fv : FwdVert} (hfv : fv.Valid φ) :
    match fvYBucket φ σ fv with
    | .frame => ∃ q : ℕ, q ≤ 2 * φ.length + 2 ∧ fvY φ σ fv = (q : ℝ) / 2
    | .var i =>
        i < φ.vars.length ∧
        1 / 2 + (1 / 2) * varScale φ.length i ≤ fvY φ σ fv ∧
        fvY φ σ fv ≤ 1 / 2 + ((φ.length + 3 : ℕ) : ℝ) * varScale φ.length i
    | .conn i =>
        i < φ.vars.length ∧
        fvY φ σ fv = ((φ.length : ℝ) + 1 + ((φ.length + 3 : ℕ) : ℝ) * varScale φ.length i) / 2
    | .up j k =>
        j < φ.length ∧ k < 3 ∧
        fvY φ σ fv = (j : ℝ) + 1 + pathT φ.vars.length φ.length j k / 2
    | .down j k =>
        j < φ.length ∧ k < 3 ∧
        fvY φ σ fv = (j : ℝ) + 1 - pathT φ.vars.length φ.length j k / 2 := by
  have hm_pos : 0 < φ.length := List.length_pos_of_ne_nil hne
  cases fv with
  | botLo r => exact ⟨0, by omega, by simp [fvY_eq_half_sub]⟩
  | botHi r => exact ⟨1, by omega, by simp [fvY_eq_half_sub]⟩
  | clRungL j =>
      rw [FwdVert.valid_clRungL_iff] at hfv
      refine ⟨2 * j + 1, by omega, ?_⟩
      rw [fvY_eq_half_sub, fvCoord_clRungL]; push_cast; ring
  | clRungR j =>
      rw [FwdVert.valid_clRungR_iff] at hfv
      refine ⟨2 * j + 1, by omega, ?_⟩
      rw [fvY_eq_half_sub, fvCoord_clRungR]; push_cast; ring
  | clCenter j =>
      rw [FwdVert.valid_clCenter_iff] at hfv
      refine ⟨2 * j + 2, by omega, ?_⟩
      rw [fvY_eq_half_sub, fvCoord_clCenter]; push_cast; ring
  | clVert j =>
      rw [FwdVert.valid_clVert_iff] at hfv
      refine ⟨2 * j + 2, by omega, ?_⟩
      rw [fvY_eq_half_sub, fvCoord_clVert]; push_cast; ring
  | topLo r =>
      refine ⟨2 * φ.length + 1, by omega, ?_⟩
      rw [fvY_eq_half_sub, fvCoord_topLo]; push_cast; ring
  | topHi r =>
      refine ⟨2 * φ.length + 2, by omega, ?_⟩
      rw [fvY_eq_half_sub, fvCoord_topHi]; push_cast; ring
  | varL i h =>
      obtain ⟨hi, hh⟩ := hfv
      have hs := varScale_pos φ.length i
      have hh_r : (h : ℝ) + 1 / 2 ≤ ((φ.length + 3 : ℕ) : ℝ) := by
        have : (h : ℝ) ≤ (φ.length : ℝ) + 2 := by exact_mod_cast hh
        push_cast; linarith
      refine ⟨hi, ?_, ?_⟩ <;>
        (rw [fvY_eq_half_sub, fvCoord_varL]; split_ifs <;> nlinarith [Nat.cast_nonneg (α := ℝ) h])
  | varR i h =>
      obtain ⟨hi, hh⟩ := hfv
      have hs := varScale_pos φ.length i
      have hh_r : (h : ℝ) + 1 / 2 ≤ ((φ.length + 3 : ℕ) : ℝ) := by
        have : (h : ℝ) ≤ (φ.length : ℝ) + 2 := by exact_mod_cast hh
        push_cast; linarith
      refine ⟨hi, ?_, ?_⟩ <;>
        (rw [fvY_eq_half_sub, fvCoord_varR]; split_ifs <;> nlinarith [Nat.cast_nonneg (α := ℝ) h])
  | varMid i h =>
      obtain ⟨hi, hh⟩ := hfv
      have hs := varScale_pos φ.length i
      have hh_r : (h : ℝ) + 1 ≤ ((φ.length + 3 : ℕ) : ℝ) := by
        have : (h : ℝ) + 1 ≤ (φ.length : ℝ) + 2 := by exact_mod_cast hh
        push_cast; linarith
      refine ⟨hi, ?_, ?_⟩ <;>
        (rw [fvY_eq_half_sub, fvCoord_varMid]; nlinarith [Nat.cast_nonneg (α := ℝ) h])
  | varPos i h =>
      obtain ⟨hi, hh⟩ := hfv
      have hs := varScale_pos φ.length i
      have hh_r : (h : ℝ) + 1 ≤ ((φ.length + 3 : ℕ) : ℝ) := by
        have : (h : ℝ) + 1 ≤ (φ.length : ℝ) + 2 := by exact_mod_cast hh
        push_cast; linarith
      refine ⟨hi, ?_, ?_⟩ <;>
        (rw [fvY_eq_half_sub, fvCoord_varPos]; split_ifs <;> nlinarith [Nat.cast_nonneg (α := ℝ) h])
  | varNeg i h =>
      obtain ⟨hi, hh⟩ := hfv
      have hs := varScale_pos φ.length i
      have hh_r : (h : ℝ) + 1 ≤ ((φ.length + 3 : ℕ) : ℝ) := by
        have : (h : ℝ) + 1 ≤ (φ.length : ℝ) + 2 := by exact_mod_cast hh
        push_cast; linarith
      refine ⟨hi, ?_, ?_⟩ <;>
        (rw [fvY_eq_half_sub, fvCoord_varNeg]; split_ifs <;> nlinarith [Nat.cast_nonneg (α := ℝ) h])
  | varApex i =>
      have hs := varScale_pos φ.length i
      have hm3 : (3 : ℝ) ≤ ((φ.length + 3 : ℕ) : ℝ) := by
        exact_mod_cast (show 3 ≤ φ.length + 3 by omega)
      refine ⟨hfv, ?_, ?_⟩ <;> (rw [fvY_eq_half_sub, fvCoord_varApex]; nlinarith)
  | connL i =>
      refine ⟨hfv, ?_⟩; rw [fvY_eq_half_sub, fvCoord_connL]; ring
  | connR i =>
      refine ⟨hfv, ?_⟩; rw [fvY_eq_half_sub, fvCoord_connR]; ring
  | pathM1 j k =>
      obtain ⟨hj, hk⟩ := hfv
      rcases pathRole_cases φ σ j k with hr | hr | hr
      · simp only [fvYBucket_pathM1_role0 hr]
        refine ⟨2 * j + 2, by omega, ?_⟩
        rw [fvY_eq_half_sub, fvCoord_pathM1_role0 hr]; push_cast; ring
      · simp only [fvYBucket_pathM1_role1 hr]
        refine ⟨hj, hk, ?_⟩
        rw [fvY_eq_half_sub, fvCoord_pathM1_role1 hr]; ring
      · simp only [fvYBucket_pathM1_role2 hr]
        refine ⟨hj, hk, ?_⟩
        rw [fvY_eq_half_sub, fvCoord_pathM1_role2 hr]; ring
  | pathM2 j k =>
      obtain ⟨hj, hk⟩ := hfv
      rcases pathRole_cases φ σ j k with hr | hr | hr
      · simp only [fvYBucket_pathM2_role0 hr]
        have hi := pathVar_lt hvalid hj hk
        have hs := varScale_pos φ.length (pathVar φ j k)
        have hj_r : (j : ℝ) + 2 ≤ ((φ.length + 3 : ℕ) : ℝ) := by
          have : (j : ℝ) + 1 ≤ (φ.length : ℝ) := by exact_mod_cast hj
          push_cast; linarith
        refine ⟨hi, ?_, ?_⟩ <;>
          (rw [fvY_eq_half_sub, fvCoord_pathM2_role0 hr]; nlinarith [Nat.cast_nonneg (α := ℝ) j])
      · simp only [fvYBucket_pathM2_role1 hr]
        refine ⟨hj, hk, ?_⟩
        rw [fvY_eq_half_sub, fvCoord_pathM2_role1 hr]; split_ifs <;> ring
      · simp only [fvYBucket_pathM2_role2 hr]
        refine ⟨hj, hk, ?_⟩
        rw [fvY_eq_half_sub, fvCoord_pathM2_role2 hr]; split_ifs <;> ring

/-- **Master `y`-bucket separation theorem**: two valid vertices with equal `fvY` MUST lie in the
exact same `YBucket`! -/
theorem fvYBucket_eq_of_fvY_eq {φ : CNF ℕ} {σ : ℕ → Bool}
    (hvalid : φ.IsExactThreeDistinct) (hne : φ ≠ [])
    {u v : FwdVert} (hu : u.Valid φ) (hv : v.Valid φ) (hy : fvY φ σ u = fvY φ σ v) :
    fvYBucket φ σ u = fvYBucket φ σ v := by
  have hm_pos : 0 < φ.length := List.length_pos_of_ne_nil hne
  have hm1 : (1 : ℝ) ≤ (φ.length : ℝ) := by exact_mod_cast hm_pos
  have hM_ge : (100 : ℝ) * ((φ.length : ℝ) + 10) ≤ macroUnit φ.vars.length φ.length := by
    linarith [macroUnit_ge φ.vars.length φ.length,
      Nat.cast_nonneg (α := ℝ) (frameSpan φ.vars.length φ.length)]
  have hbu := fvY_in_bucket (σ := σ) hvalid hne hu
  have hbv := fvY_in_bucket (σ := σ) hvalid hne hv
  -- Helper: `2 * y` bounds for every bucket.
  have hnot_frame_var : ∀ {q i : ℕ} {x : ℝ},
      x = (q : ℝ) / 2 → 1 / 2 + (1 / 2) * varScale φ.length i ≤ x →
      x ≤ 1 / 2 + ((φ.length + 3 : ℕ) : ℝ) * varScale φ.length i → False := by
    intro q i x h1 h2 h3
    have hb := varScale_mul_bound φ.length i
    have hp := varScale_pos φ.length i
    have hgt : (1 : ℝ) < (q : ℝ) := by linarith
    have hlt : (q : ℝ) < (2 : ℝ) := by linarith
    have h1n : 1 < q := by exact_mod_cast hgt
    have h2n : q < 2 := by exact_mod_cast hlt
    omega
  have hnot_frame_conn : ∀ {q i : ℕ} {x : ℝ},
      x = (q : ℝ) / 2 →
      x = ((φ.length : ℝ) + 1 + ((φ.length + 3 : ℕ) : ℝ) * varScale φ.length i) / 2 → False := by
    intro q i x h1 h2
    have hb := varScale_mul_bound φ.length i
    have hp := varScale_pos φ.length i
    have hm3 : (0 : ℝ) < ((φ.length + 3 : ℕ) : ℝ) := by positivity
    have hgt : ((φ.length + 1 : ℕ) : ℝ) < (q : ℝ) := by push_cast; nlinarith
    have hlt : (q : ℝ) < ((φ.length + 2 : ℕ) : ℝ) := by push_cast; nlinarith
    have h1n : φ.length + 1 < q := by exact_mod_cast hgt
    have h2n : q < φ.length + 2 := by exact_mod_cast hlt
    omega
  have hnot_var_var : ∀ {i₁ i₂ : ℕ} {x : ℝ}, i₁ < i₂ →
      1 / 2 + (1 / 2) * varScale φ.length i₁ ≤ x →
      x ≤ 1 / 2 + ((φ.length + 3 : ℕ) : ℝ) * varScale φ.length i₂ → False := by
    intro i₁ i₂ x hlt h1 h2
    have hst := varScale_step_bound (m := φ.length) hlt
    have hp := varScale_pos φ.length i₁
    linarith
  have hidx_eq : ∀ {j₁ k₁ j₂ k₂ : ℕ}, k₁ < 3 → k₂ < 3 →
      3 * j₁ + k₁ + 1 = 3 * j₂ + k₂ + 1 → j₁ = j₂ ∧ k₁ = k₂ := by omega
  have hband_up : ∀ {j₁ k₁ j₂ k₂ : ℕ}, j₁ < φ.length → k₁ < 3 → j₂ < φ.length → k₂ < 3 →
      (j₁ : ℝ) + 1 + pathT φ.vars.length φ.length j₁ k₁ / 2 =
      (j₂ : ℝ) + 1 + pathT φ.vars.length φ.length j₂ k₂ / 2 → j₁ = j₂ ∧ k₁ = k₂ := by
    intro j₁ k₁ j₂ k₂ hj1 hk1 hj2 hk2 heq
    have h1 : (j₁ : ℝ) < (φ.length : ℝ) := by exact_mod_cast hj1
    have h2 : (j₂ : ℝ) < (φ.length : ℝ) := by exact_mod_cast hj2
    rw [pathT_eq_mul, pathT_eq_mul] at heq
    by_contra hne'
    have hidx_ne : 3 * j₁ + k₁ + 1 ≠ 3 * j₂ + k₂ + 1 := fun h ↦ hne' (hidx_eq hk1 hk2 h)
    rcases lt_or_gt_of_ne hidx_ne with hlt | hgt
    · have hstep : ((3 * j₁ + k₁ + 1 : ℕ) : ℝ) + 1 ≤ ((3 * j₂ + k₂ + 1 : ℕ) : ℝ) := by
        exact_mod_cast hlt
      nlinarith [Nat.cast_nonneg (α := ℝ) j₁, Nat.cast_nonneg (α := ℝ) j₂]
    · have hstep : ((3 * j₂ + k₂ + 1 : ℕ) : ℝ) + 1 ≤ ((3 * j₁ + k₁ + 1 : ℕ) : ℝ) := by
        exact_mod_cast hgt
      nlinarith [Nat.cast_nonneg (α := ℝ) j₁, Nat.cast_nonneg (α := ℝ) j₂]
  have hband_down : ∀ {j₁ k₁ j₂ k₂ : ℕ}, j₁ < φ.length → k₁ < 3 → j₂ < φ.length → k₂ < 3 →
      (j₁ : ℝ) + 1 - pathT φ.vars.length φ.length j₁ k₁ / 2 =
      (j₂ : ℝ) + 1 - pathT φ.vars.length φ.length j₂ k₂ / 2 → j₁ = j₂ ∧ k₁ = k₂ := by
    intro j₁ k₁ j₂ k₂ hj1 hk1 hj2 hk2 heq
    have h1 : (j₁ : ℝ) < (φ.length : ℝ) := by exact_mod_cast hj1
    have h2 : (j₂ : ℝ) < (φ.length : ℝ) := by exact_mod_cast hj2
    rw [pathT_eq_mul, pathT_eq_mul] at heq
    by_contra hne'
    have hidx_ne : 3 * j₁ + k₁ + 1 ≠ 3 * j₂ + k₂ + 1 := fun h ↦ hne' (hidx_eq hk1 hk2 h)
    rcases lt_or_gt_of_ne hidx_ne with hlt | hgt
    · have hstep : ((3 * j₁ + k₁ + 1 : ℕ) : ℝ) + 1 ≤ ((3 * j₂ + k₂ + 1 : ℕ) : ℝ) := by
        exact_mod_cast hlt
      nlinarith [Nat.cast_nonneg (α := ℝ) j₁, Nat.cast_nonneg (α := ℝ) j₂]
    · have hstep : ((3 * j₂ + k₂ + 1 : ℕ) : ℝ) + 1 ≤ ((3 * j₁ + k₁ + 1 : ℕ) : ℝ) := by
        exact_mod_cast hgt
      nlinarith [Nat.cast_nonneg (α := ℝ) j₁, Nat.cast_nonneg (α := ℝ) j₂]
  have hup_ge : ∀ {j k : ℕ}, (50 : ℝ) * ((φ.length : ℝ) + 10) ≤
      (j : ℝ) + 1 + pathT φ.vars.length φ.length j k / 2 := fun {j k} ↦ by
    rw [pathT_eq_mul]
    have hidx1 : (1 : ℝ) ≤ ((3 * j + k + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 1 ≤ 3 * j + k + 1)
    nlinarith [Nat.cast_nonneg (α := ℝ) j]
  have hdown_lt : ∀ {j k : ℕ}, j < φ.length →
      (j : ℝ) + 1 - pathT φ.vars.length φ.length j k / 2 < 0 := fun {j k} hj ↦ by
    rw [pathT_eq_mul]
    have hj_r : (j : ℝ) < (φ.length : ℝ) := by exact_mod_cast hj
    have hidx1 : (1 : ℝ) ≤ ((3 * j + k + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 1 ≤ 3 * j + k + 1)
    nlinarith
  cases h1 : fvYBucket φ σ u <;> cases h2 : fvYBucket φ σ v <;>
    (simp only [h1] at hbu; simp only [h2] at hbv)
  · rfl
  · rcases hbu with ⟨q, _, hq⟩; rcases hbv with ⟨_, hl, hr⟩
    exact (hnot_frame_var hq (hy ▸ hl) (hy ▸ hr)).elim
  · rcases hbu with ⟨q, _, hq⟩; rcases hbv with ⟨_, hc⟩
    exact (hnot_frame_conn hq (hy.trans hc)).elim
  · rename_i j₂ k₂
    rcases hbu with ⟨q, hqle, hq⟩; rcases hbv with ⟨_, _, hu'⟩
    have hqr : (q : ℝ) ≤ 2 * (φ.length : ℝ) + 2 := by exact_mod_cast hqle
    linarith [hup_ge (j := j₂) (k := k₂)]
  · rename_i j₂ k₂
    rcases hbu with ⟨q, _, hq⟩; rcases hbv with ⟨hj, _, hd'⟩
    linarith [hdown_lt (k := k₂) hj, Nat.cast_nonneg (α := ℝ) q]
  · rcases hbu with ⟨_, hl, hr⟩; rcases hbv with ⟨q, _, hq⟩
    exact (hnot_frame_var hq (hy.symm ▸ hl) (hy.symm ▸ hr)).elim
  · rename_i i₁ i₂
    rcases hbu with ⟨_, hl1, hr1⟩; rcases hbv with ⟨_, hl2, hr2⟩
    rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
    · exact (hnot_var_var hlt hl1 (hy ▸ hr2)).elim
    · rfl
    · exact (hnot_var_var hgt hl2 (hy.symm ▸ hr1)).elim
  · rename_i i₁ i₂
    rcases hbu with ⟨_, _, hr1⟩; rcases hbv with ⟨_, hc2⟩
    have hb1 := varScale_mul_bound φ.length i₁
    have hp2 := varScale_pos φ.length i₂
    have hm3 : (0 : ℝ) < ((φ.length + 3 : ℕ) : ℝ) := by positivity
    nlinarith
  · rename_i i₁ j₂ k₂
    rcases hbu with ⟨_, _, hr1⟩; rcases hbv with ⟨_, _, hu2⟩
    have hb1 := varScale_mul_bound φ.length i₁
    linarith [hup_ge (j := j₂) (k := k₂)]
  · rename_i i₁ j₂ k₂
    rcases hbu with ⟨_, hl1, _⟩; rcases hbv with ⟨hj2, _, hd2⟩
    have hp1 := varScale_pos φ.length i₁
    linarith [hdown_lt (k := k₂) hj2]
  · rcases hbu with ⟨_, hc⟩; rcases hbv with ⟨q, _, hq⟩
    exact (hnot_frame_conn hq (hy.symm.trans hc)).elim
  · rename_i i₁ i₂
    rcases hbu with ⟨_, hc1⟩; rcases hbv with ⟨_, _, hr2⟩
    have hb2 := varScale_mul_bound φ.length i₂
    have hp1 := varScale_pos φ.length i₁
    have hm3 : (0 : ℝ) < ((φ.length + 3 : ℕ) : ℝ) := by positivity
    nlinarith
  · rename_i i₁ i₂
    rcases hbu with ⟨_, hc1⟩; rcases hbv with ⟨_, hc2⟩
    have hm3 : ((φ.length + 3 : ℕ) : ℝ) ≠ 0 := by positivity
    have hs_eq : varScale φ.length i₁ = varScale φ.length i₂ := by
      have : ((φ.length + 3 : ℕ) : ℝ) * varScale φ.length i₁ =
          ((φ.length + 3 : ℕ) : ℝ) * varScale φ.length i₂ := by linarith
      exact mul_left_cancel₀ hm3 this
    rw [(varScale_strictAnti φ.length).injective hs_eq]
  · rename_i i₁ j₂ k₂
    rcases hbu with ⟨_, hc1⟩; rcases hbv with ⟨_, _, hu2⟩
    have hb1 := varScale_mul_bound φ.length i₁
    linarith [hup_ge (j := j₂) (k := k₂)]
  · rename_i i₁ j₂ k₂
    rcases hbu with ⟨_, hc1⟩; rcases hbv with ⟨hj2, _, hd2⟩
    have hp1 := varScale_pos φ.length i₁
    have hm3 : (0 : ℝ) < ((φ.length + 3 : ℕ) : ℝ) := by positivity
    nlinarith [hdown_lt (k := k₂) hj2]
  · rename_i j₁ k₁
    rcases hbu with ⟨_, _, hu'⟩; rcases hbv with ⟨q, hqle, hq⟩
    have hqr : (q : ℝ) ≤ 2 * (φ.length : ℝ) + 2 := by exact_mod_cast hqle
    linarith [hup_ge (j := j₁) (k := k₁)]
  · rename_i j₁ k₁ i₂
    rcases hbu with ⟨_, _, hu1⟩; rcases hbv with ⟨_, _, hr2⟩
    have hb2 := varScale_mul_bound φ.length i₂
    linarith [hup_ge (j := j₁) (k := k₁)]
  · rename_i j₁ k₁ i₂
    rcases hbu with ⟨_, _, hu1⟩; rcases hbv with ⟨_, hc2⟩
    have hb2 := varScale_mul_bound φ.length i₂
    linarith [hup_ge (j := j₁) (k := k₁)]
  · rename_i j₁ k₁ j₂ k₂
    rcases hbu with ⟨hj1, hk1, hu1⟩; rcases hbv with ⟨hj2, hk2, hu2⟩
    obtain ⟨rfl, rfl⟩ := hband_up hj1 hk1 hj2 hk2 (hu1.symm.trans (hy.trans hu2))
    rfl
  · rename_i j₁ k₁ j₂ k₂
    rcases hbu with ⟨_, _, hu1⟩; rcases hbv with ⟨hj2, _, hd2⟩
    linarith [hup_ge (j := j₁) (k := k₁), hdown_lt (k := k₂) hj2]
  · rename_i j₁ k₁
    rcases hbu with ⟨hj, _, hd'⟩; rcases hbv with ⟨q, _, hq⟩
    linarith [hdown_lt (k := k₁) hj, Nat.cast_nonneg (α := ℝ) q]
  · rename_i j₁ k₁ i₂
    rcases hbu with ⟨hj1, _, hd1⟩; rcases hbv with ⟨_, hl2, _⟩
    have hp2 := varScale_pos φ.length i₂
    linarith [hdown_lt (k := k₁) hj1]
  · rename_i j₁ k₁ i₂
    rcases hbu with ⟨hj1, _, hd1⟩; rcases hbv with ⟨_, hc2⟩
    have hp2 := varScale_pos φ.length i₂
    have hm3 : (0 : ℝ) < ((φ.length + 3 : ℕ) : ℝ) := by positivity
    nlinarith [hdown_lt (k := k₁) hj1]
  · rename_i j₁ k₁ j₂ k₂
    rcases hbu with ⟨hj1, _, hd1⟩; rcases hbv with ⟨_, _, hu2⟩
    linarith [hup_ge (j := j₂) (k := k₂), hdown_lt (k := k₁) hj1]
  · rename_i j₁ k₁ j₂ k₂
    rcases hbu with ⟨hj1, hk1, hd1⟩; rcases hbv with ⟨hj2, hk2, hd2⟩
    obtain ⟨rfl, rfl⟩ := hband_down hj1 hk1 hj2 hk2 (hd1.symm.trans (hy.trans hd2))
    rfl

/-- Exact `(L₁, L₂)` coordinate formula from `fvVarAB`. -/
theorem fvCoord_of_fvVarAB {φ : CNF ℕ} {σ : ℕ → Bool} {i a b : ℕ} {w : FwdVert}
    (h : fvVarAB φ σ i w = some (a, b)) :
    fvCoord φ σ w =
      ((i : ℝ) + 1 - (a : ℝ) * varScale φ.length i,
       (i : ℝ) + 2 + (b : ℝ) * varScale φ.length i) := by
  cases w with
  | varL i' h' =>
      simp only [fvVarAB_varL] at h
      by_cases hi : i' = i; swap; · simp [hi] at h
      subst hi; simp only [↓reduceIte] at h
      cases hval : varVal φ σ i' <;>
        (simp only [hval, ↓reduceIte, Bool.false_eq_true, Option.some.injEq, Prod.mk.injEq] at h;
         rcases h with ⟨rfl, rfl⟩; simp [hval])
  | varR i' h' =>
      simp only [fvVarAB_varR] at h
      by_cases hi : i' = i; swap; · simp [hi] at h
      subst hi; simp only [↓reduceIte] at h
      cases hval : varVal φ σ i' <;>
        (simp only [hval, ↓reduceIte, Bool.false_eq_true, Option.some.injEq, Prod.mk.injEq] at h;
         rcases h with ⟨rfl, rfl⟩; simp [hval])
  | varMid i' h' =>
      simp only [fvVarAB_varMid] at h
      by_cases hi : i' = i; swap; · simp [hi] at h
      subst hi; simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩; simp
  | varPos i' h' =>
      simp only [fvVarAB_varPos] at h
      by_cases hi : i' = i; swap; · simp [hi] at h
      subst hi; simp only [↓reduceIte] at h
      cases hval : varVal φ σ i' <;>
        (simp only [hval, ↓reduceIte, Bool.false_eq_true, Option.some.injEq, Prod.mk.injEq] at h;
         rcases h with ⟨rfl, rfl⟩; simp [hval])
  | varNeg i' h' =>
      simp only [fvVarAB_varNeg] at h
      by_cases hi : i' = i; swap; · simp [hi] at h
      subst hi; simp only [↓reduceIte] at h
      cases hval : varVal φ σ i' <;>
        (simp only [hval, ↓reduceIte, Bool.false_eq_true, Option.some.injEq, Prod.mk.injEq] at h;
         rcases h with ⟨rfl, rfl⟩; simp [hval])
  | varApex i' =>
      simp only [fvVarAB_varApex] at h
      by_cases hi : i' = i; swap; · simp [hi] at h
      subst hi; simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩; rfl
  | _ => simp at h

/-- Bounds on `(a, b)` for valid variable-gadget vertices. -/
theorem fvVarAB_bounds {φ : CNF ℕ} {σ : ℕ → Bool} {i a b : ℕ} {w : FwdVert}
    (hw : w.Valid φ) (h : fvVarAB φ σ i w = some (a, b)) :
    a ≤ φ.length + 3 ∧ b ≤ φ.length + 3 ∧ a ≤ b + 2 ∧ b ≤ a + 2 := by
  cases w with
  | varL i' h' | varR i' h' =>
      obtain ⟨_, hh⟩ := hw
      by_cases hi : i' = i; swap; · simp [hi] at h
      subst hi; simp only [fvVarAB_varL, fvVarAB_varR, ↓reduceIte] at h
      cases hval : varVal φ σ i' <;>
        (simp only [hval, ↓reduceIte, Bool.false_eq_true, Option.some.injEq, Prod.mk.injEq] at h;
         rcases h with ⟨rfl, rfl⟩; omega)
  | varMid i' h' =>
      obtain ⟨_, hh⟩ := hw
      simp only [fvVarAB_varMid] at h
      by_cases hi : i' = i; swap; · simp [hi] at h
      subst hi; simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩; omega
  | varPos i' h' | varNeg i' h' =>
      obtain ⟨_, hh⟩ := hw
      by_cases hi : i' = i; swap; · simp [hi] at h
      subst hi; simp only [fvVarAB_varPos, fvVarAB_varNeg, ↓reduceIte] at h
      cases hval : varVal φ σ i' <;>
        (simp only [hval, ↓reduceIte, Bool.false_eq_true, Option.some.injEq, Prod.mk.injEq] at h;
         rcases h with ⟨rfl, rfl⟩; omega)
  | varApex i' =>
      simp only [fvVarAB_varApex] at h
      by_cases hi : i' = i; swap; · simp [hi] at h
      subst hi; simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩; omega
  | _ => simp at h

/-- Every `YBucket.var i` vertex is either a gadget-`i` vertex (`fvVarAB = some`) or a
`pathM2 j k` with `pathRole = 0` and `pathVar = i`. -/
theorem fvYBucket_var_cases {φ : CNF ℕ} {σ : ℕ → Bool} {i : ℕ} {w : FwdVert}
    (h : fvYBucket φ σ w = .var i) :
    (∃ a b, fvVarAB φ σ i w = some (a, b)) ∨
    (∃ j k, w = .pathM2 j k ∧ pathRole φ σ j k = 0 ∧ pathVar φ j k = i) := by
  cases w with
  | varL i' h' =>
      simp only [fvYBucket_varL, YBucket.var.injEq] at h; subst h
      cases hval : varVal φ σ i'
      · exact Or.inl ⟨h', h' + 1, by simp [hval]⟩
      · exact Or.inl ⟨h' + 1, h', by simp [hval]⟩
  | varR i' h' =>
      simp only [fvYBucket_varR, YBucket.var.injEq] at h; subst h
      cases hval : varVal φ σ i'
      · exact Or.inl ⟨h' + 1, h', by simp [hval]⟩
      · exact Or.inl ⟨h', h' + 1, by simp [hval]⟩
  | varPos i' h' =>
      simp only [fvYBucket_varPos, YBucket.var.injEq] at h; subst h
      cases hval : varVal φ σ i'
      · exact Or.inl ⟨h' + 2, h', by simp [hval]⟩
      · exact Or.inl ⟨h', h' + 2, by simp [hval]⟩
  | varNeg i' h' =>
      simp only [fvYBucket_varNeg, YBucket.var.injEq] at h; subst h
      cases hval : varVal φ σ i'
      · exact Or.inl ⟨h', h' + 2, by simp [hval]⟩
      · exact Or.inl ⟨h' + 2, h', by simp [hval]⟩
  | varMid i' h' =>
      simp only [fvYBucket_varMid, YBucket.var.injEq] at h; subst h
      exact Or.inl ⟨h' + 1, h' + 1, by simp⟩
  | varApex i' =>
      simp only [fvYBucket_varApex, YBucket.var.injEq] at h; subst h
      exact Or.inl ⟨φ.length + 3, φ.length + 3, by simp⟩
  | pathM1 j k =>
      exfalso; rcases pathRole_cases φ σ j k with hr | hr | hr <;> simp [hr] at h
  | pathM2 j k =>
      rcases pathRole_cases φ σ j k with hr | hr | hr
      · simp only [fvYBucket_pathM2_role0 hr, YBucket.var.injEq] at h
        exact Or.inr ⟨j, k, rfl, hr, h⟩
      · simp [hr] at h
      · simp [hr] at h
  | _ => simp at h

private def fvOfVarAB (m i : ℕ) (bval : Bool) (a b : ℕ) : Option FwdVert :=
  if a = b then
    if a = m + 3 then some (.varApex i) else some (.varMid i (a - 1))
  else if a = b + 1 then
    some (if bval then .varL i b else .varR i b)
  else if b = a + 1 then
    some (if bval then .varR i a else .varL i a)
  else if a = b + 2 then
    some (if bval then .varNeg i b else .varPos i b)
  else if b = a + 2 then
    some (if bval then .varPos i a else .varNeg i a)
  else none

private theorem fvOfVarAB_eq {φ : CNF ℕ} {σ : ℕ → Bool} {i a b : ℕ} {w : FwdVert}
    (hw : w.Valid φ) (h : fvVarAB φ σ i w = some (a, b)) :
    fvOfVarAB φ.length i (varVal φ σ i) a b = some w := by
  cases w with
  | varL i' h' =>
      obtain ⟨_, hh⟩ := hw; simp only [fvVarAB_varL] at h
      by_cases hi : i' = i; swap; · simp [hi] at h
      subst hi; simp only [↓reduceIte] at h
      cases hval : varVal φ σ i' <;>
        (simp only [hval, ↓reduceIte, Bool.false_eq_true, Option.some.injEq, Prod.mk.injEq] at h;
         rcases h with ⟨rfl, rfl⟩; unfold fvOfVarAB
         simp only [↓reduceIte, Bool.false_eq_true]
         split_ifs <;> first | rfl | omega)
  | varR i' h' =>
      obtain ⟨_, hh⟩ := hw; simp only [fvVarAB_varR] at h
      by_cases hi : i' = i; swap; · simp [hi] at h
      subst hi; simp only [↓reduceIte] at h
      cases hval : varVal φ σ i' <;>
        (simp only [hval, ↓reduceIte, Bool.false_eq_true, Option.some.injEq, Prod.mk.injEq] at h;
         rcases h with ⟨rfl, rfl⟩; unfold fvOfVarAB
         simp only [↓reduceIte, Bool.false_eq_true]
         split_ifs <;> first | rfl | omega)
  | varMid i' h' =>
      obtain ⟨_, hh⟩ := hw; simp only [fvVarAB_varMid] at h
      by_cases hi : i' = i; swap; · simp [hi] at h
      subst hi; simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩; unfold fvOfVarAB; split_ifs <;> first | rfl | omega
  | varPos i' h' =>
      obtain ⟨_, hh⟩ := hw; simp only [fvVarAB_varPos] at h
      by_cases hi : i' = i; swap; · simp [hi] at h
      subst hi; simp only [↓reduceIte] at h
      cases hval : varVal φ σ i' <;>
        (simp only [hval, ↓reduceIte, Bool.false_eq_true, Option.some.injEq, Prod.mk.injEq] at h;
         rcases h with ⟨rfl, rfl⟩; unfold fvOfVarAB
         simp only [↓reduceIte, Bool.false_eq_true]
         split_ifs <;> first | rfl | omega)
  | varNeg i' h' =>
      obtain ⟨_, hh⟩ := hw; simp only [fvVarAB_varNeg] at h
      by_cases hi : i' = i; swap; · simp [hi] at h
      subst hi; simp only [↓reduceIte] at h
      cases hval : varVal φ σ i' <;>
        (simp only [hval, ↓reduceIte, Bool.false_eq_true, Option.some.injEq, Prod.mk.injEq] at h;
         rcases h with ⟨rfl, rfl⟩; unfold fvOfVarAB
         simp only [↓reduceIte, Bool.false_eq_true]
         split_ifs <;> first | rfl | omega)
  | varApex i' =>
      simp only [fvVarAB_varApex] at h
      by_cases hi : i' = i; swap; · simp [hi] at h
      subst hi; simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩; unfold fvOfVarAB; simp
  | _ => simp at h

/-- `fvVarAB` is injective on valid vertices of gadget `i`. -/
theorem fvVarAB_injective {φ : CNF ℕ} {σ : ℕ → Bool} {i : ℕ} {u v : FwdVert} {p : ℕ × ℕ}
    (hu : u.Valid φ) (hv : v.Valid φ)
    (h1 : fvVarAB φ σ i u = some p) (h2 : fvVarAB φ σ i v = some p) : u = v := by
  have e1 := fvOfVarAB_eq hu h1
  have e2 := fvOfVarAB_eq hv h2
  exact Option.some.inj (e1.symm.trans e2)

private def fvOfFrame (n m : ℕ) (q : ℕ) (c : ℤ) : Option FwdVert :=
  if q = 0 then some (.botLo c.toNat)
  else if q = 1 then some (.botHi c.toNat)
  else if q = 2 * m + 1 then some (.topLo (c + m).toNat)
  else if q = 2 * m + 2 then some (.topHi (c + m + 1).toNat)
  else if q % 2 = 1 then
    if c = (frameSpan n m : ℤ) - 1 - ((q - 1) / 2 : ℕ) then some (.clRungL ((q - 1) / 2))
    else some (.clRungR ((q - 1) / 2))
  else
    if c = (frameSpan n m : ℤ) - 1 - (q / 2 - 1 : ℕ) then some (.clCenter (q / 2 - 1))
    else some (.clVert (q / 2 - 1))

private theorem fvOfFrame_eq {φ : CNF ℕ} {σ : ℕ → Bool} {w : FwdVert} (hw : w.Valid φ)
    (hne : φ ≠ []) (hbf : fvYBucket φ σ w = .frame) (hnp : ∀ j k, w ≠ .pathM1 j k) :
    ∃ q : ℕ, ∃ c : ℤ,
      fvY φ σ w = (q : ℝ) / 2 ∧ (fvCoord φ σ w).1 = (c : ℝ) ∧
      c ≤ (frameSpan φ.vars.length φ.length : ℤ) ∧
      fvOfFrame φ.vars.length φ.length q c = some w := by
  have hm_pos : 0 < φ.length := List.length_pos_of_ne_nil hne
  cases w with
  | botLo r =>
      refine ⟨0, r, by simp [fvY_eq_half_sub], by simp, by exact_mod_cast hw, ?_⟩
      simp [fvOfFrame]
  | botHi r =>
      refine ⟨1, r, by simp [fvY_eq_half_sub], by simp, by exact_mod_cast hw, ?_⟩
      simp [fvOfFrame]
  | clRungL j =>
      rw [FwdVert.valid_clRungL_iff] at hw
      refine ⟨2 * j + 1, (frameSpan φ.vars.length φ.length : ℤ) - 1 - j, ?_, ?_, by omega, ?_⟩
      · rw [fvY_eq_half_sub, fvCoord_clRungL]; push_cast; ring
      · rw [fvCoord_clRungL]; push_cast; ring
      · have hdiv : (2 * j + 1 - 1) / 2 = j := by omega
        simp only [fvOfFrame, show 2 * j + 1 ≠ 0 by omega, show 2 * j + 1 ≠ 1 by omega,
          show 2 * j + 1 ≠ 2 * φ.length + 1 by omega, show 2 * j + 1 ≠ 2 * φ.length + 2 by omega,
          show (2 * j + 1) % 2 = 1 by omega, hdiv, ↓reduceIte]
  | clRungR j =>
      rw [FwdVert.valid_clRungR_iff] at hw
      refine ⟨2 * j + 1, (frameSpan φ.vars.length φ.length : ℤ) - j, ?_, ?_, by omega, ?_⟩
      · rw [fvY_eq_half_sub, fvCoord_clRungR]; push_cast; ring
      · rw [fvCoord_clRungR]; push_cast; ring
      · have hdiv : (2 * j + 1 - 1) / 2 = j := by omega
        simp only [fvOfFrame, show 2 * j + 1 ≠ 0 by omega, show 2 * j + 1 ≠ 1 by omega,
          show 2 * j + 1 ≠ 2 * φ.length + 1 by omega, show 2 * j + 1 ≠ 2 * φ.length + 2 by omega,
          show (2 * j + 1) % 2 = 1 by omega, hdiv,
          show (frameSpan φ.vars.length φ.length : ℤ) - j ≠
            (frameSpan φ.vars.length φ.length : ℤ) - 1 - j by omega, ↓reduceIte]
  | clCenter j =>
      rw [FwdVert.valid_clCenter_iff] at hw
      refine ⟨2 * j + 2, (frameSpan φ.vars.length φ.length : ℤ) - 1 - j, ?_, ?_, by omega, ?_⟩
      · rw [fvY_eq_half_sub, fvCoord_clCenter]; push_cast; ring
      · rw [fvCoord_clCenter]; push_cast; ring
      · have hdiv : (2 * j + 2) / 2 - 1 = j := by omega
        simp only [fvOfFrame, show 2 * j + 2 ≠ 0 by omega, show 2 * j + 2 ≠ 1 by omega,
          show 2 * j + 2 ≠ 2 * φ.length + 1 by omega, show 2 * j + 2 ≠ 2 * φ.length + 2 by omega,
          show (2 * j + 2) % 2 ≠ 1 by omega, hdiv, ↓reduceIte]
  | clVert j =>
      rw [FwdVert.valid_clVert_iff] at hw
      refine ⟨2 * j + 2, (frameSpan φ.vars.length φ.length : ℤ) - j, ?_, ?_, by omega, ?_⟩
      · rw [fvY_eq_half_sub, fvCoord_clVert]; push_cast; ring
      · rw [fvCoord_clVert]; push_cast; ring
      · have hdiv : (2 * j + 2) / 2 - 1 = j := by omega
        simp only [fvOfFrame, show 2 * j + 2 ≠ 0 by omega, show 2 * j + 2 ≠ 1 by omega,
          show 2 * j + 2 ≠ 2 * φ.length + 1 by omega, show 2 * j + 2 ≠ 2 * φ.length + 2 by omega,
          show (2 * j + 2) % 2 ≠ 1 by omega, hdiv,
          show (frameSpan φ.vars.length φ.length : ℤ) - j ≠
            (frameSpan φ.vars.length φ.length : ℤ) - 1 - j by omega, ↓reduceIte]
  | topLo r =>
      rw [FwdVert.valid_topLo_iff] at hw
      refine ⟨2 * φ.length + 1, (r : ℤ) - φ.length, ?_, ?_, by omega, ?_⟩
      · rw [fvY_eq_half_sub, fvCoord_topLo]; push_cast; ring
      · rw [fvCoord_topLo]; push_cast; ring
      · simp only [fvOfFrame, show 2 * φ.length + 1 ≠ 0 by omega,
          show 2 * φ.length + 1 ≠ 1 by omega, ↓reduceIte]
        congr 1; congr 1; omega
  | topHi r =>
      rw [FwdVert.valid_topHi_iff] at hw
      refine ⟨2 * φ.length + 2, (r : ℤ) - 1 - φ.length, ?_, ?_, by omega, ?_⟩
      · rw [fvY_eq_half_sub, fvCoord_topHi]; push_cast; ring
      · rw [fvCoord_topHi]; push_cast; ring
      · simp only [fvOfFrame, show 2 * φ.length + 2 ≠ 0 by omega,
          show 2 * φ.length + 2 ≠ 1 by omega, show 2 * φ.length + 2 ≠ 2 * φ.length + 1 by omega,
          ↓reduceIte]
        congr 1; congr 1; omega
  | pathM1 j k => exact (hnp j k rfl).elim
  | pathM2 j k =>
      exfalso; rcases pathRole_cases φ σ j k with hr | hr | hr <;> simp [hr] at hbf
  | _ => simp at hbf

private theorem fvCoord_injective_frame {φ : CNF ℕ} {σ : ℕ → Bool}
    (hne : φ ≠ []) {u v : FwdVert} (hu : u.Valid φ) (hv : v.Valid φ)
    (hbu : fvYBucket φ σ u = .frame) (hbv : fvYBucket φ σ v = .frame)
    (heq : fvCoord φ σ u = fvCoord φ σ v) : u = v := by
  have hl1 : (fvCoord φ σ u).1 = (fvCoord φ σ v).1 := congrArg Prod.fst heq
  have hl2 : (fvCoord φ σ u).2 = (fvCoord φ σ v).2 := congrArg Prod.snd heq
  have hy : fvY φ σ u = fvY φ σ v := by rw [fvY_eq_half_sub, fvY_eq_half_sub, hl1, hl2]
  have hM_ge := macroUnit_ge φ.vars.length φ.length
  have hM1_gt : ∀ j k, pathRole φ σ j k = 0 → j < φ.length →
      (frameSpan φ.vars.length φ.length : ℝ) < (fvCoord φ σ (.pathM1 j k)).1 := by
    intro j k hr hj
    rw [fvCoord_pathM1_role0 hr, pathT_eq_mul]
    have hj_r : (j : ℝ) < (φ.length : ℝ) := by exact_mod_cast hj
    have hidx : (1 : ℝ) ≤ ((3 * j + k + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 1 ≤ 3 * j + k + 1)
    nlinarith [Nat.cast_nonneg (α := ℝ) (frameSpan φ.vars.length φ.length)]
  have hM1_role : ∀ j k, fvYBucket φ σ (.pathM1 j k) = .frame → pathRole φ σ j k = 0 := by
    intro j k hb
    rcases pathRole_cases φ σ j k with hr | hr | hr
    · exact hr
    · simp [hr] at hb
    · simp [hr] at hb
  by_cases huM : ∃ j k, u = .pathM1 j k
  · rcases huM with ⟨j₁, k₁, rfl⟩
    have hr1 := hM1_role j₁ k₁ hbu
    by_cases hvM : ∃ j k, v = .pathM1 j k
    · rcases hvM with ⟨j₂, k₂, rfl⟩
      have hr2 := hM1_role j₂ k₂ hbv
      rw [fvY_eq_half_sub, fvY_eq_half_sub, fvCoord_pathM1_role0 hr1,
        fvCoord_pathM1_role0 hr2] at hy
      have hj_eq : j₁ = j₂ := by exact_mod_cast (by linarith : (j₁ : ℝ) = (j₂ : ℝ))
      subst hj_eq
      have hk_eq : k₁ = k₂ := pathRole_inj hu.2 hv.2 (hr1.trans hr2.symm)
      subst hk_eq; rfl
    · push Not at hvM
      obtain ⟨_, c, _, hc, hcle, _⟩ := fvOfFrame_eq hv hne hbv hvM
      have hgt := hM1_gt j₁ k₁ hr1 hu.1
      have hle : (c : ℝ) ≤ (frameSpan φ.vars.length φ.length : ℝ) := by exact_mod_cast hcle
      linarith
  · push Not at huM
    obtain ⟨q₁, c₁, hq1, hc1, hcle1, hf1⟩ := fvOfFrame_eq hu hne hbu huM
    by_cases hvM : ∃ j k, v = .pathM1 j k
    · rcases hvM with ⟨j₂, k₂, rfl⟩
      have hr2 := hM1_role j₂ k₂ hbv
      have hgt := hM1_gt j₂ k₂ hr2 hv.1
      have hle : (c₁ : ℝ) ≤ (frameSpan φ.vars.length φ.length : ℝ) := by exact_mod_cast hcle1
      linarith
    · push Not at hvM
      obtain ⟨q₂, c₂, hq2, hc2, _, hf2⟩ := fvOfFrame_eq hv hne hbv hvM
      have hq : q₁ = q₂ := by exact_mod_cast (by linarith : (q₁ : ℝ) = (q₂ : ℝ))
      have hc : c₁ = c₂ := by exact_mod_cast (by linarith : (c₁ : ℝ) = (c₂ : ℝ))
      subst hq; subst hc
      exact Option.some.inj (hf1.symm.trans hf2)

private theorem fvCoord_injective_var {φ : CNF ℕ} {σ : ℕ → Bool}
    (hvalid : φ.IsExactThreeDistinct) {i : ℕ} {u v : FwdVert} (hu : u.Valid φ) (hv : v.Valid φ)
    (hbu : fvYBucket φ σ u = .var i) (hbv : fvYBucket φ σ v = .var i)
    (heq : fvCoord φ σ u = fvCoord φ σ v) : u = v := by
  have hl1 : (fvCoord φ σ u).1 = (fvCoord φ σ v).1 := congrArg Prod.fst heq
  have hl2 : (fvCoord φ σ u).2 = (fvCoord φ σ v).2 := congrArg Prod.snd heq
  have hy : fvY φ σ u = fvY φ σ v := by rw [fvY_eq_half_sub, fvY_eq_half_sub, hl1, hl2]
  have hs := varScale_pos φ.length i
  have hsb := varScale_mul_bound φ.length i
  have hK_eq : (frameSpan φ.vars.length φ.length : ℝ) =
      (φ.vars.length : ℝ) + (φ.length : ℝ) + 2 := by rw [frameSpan_eq_add]; push_cast; ring
  have hM_ge := macroUnit_ge φ.vars.length φ.length
  have hM2_gt : ∀ j k, pathRole φ σ j k = 0 → pathVar φ j k = i → j < φ.length → k < 3 →
      (i : ℝ) + 1 < (fvCoord φ σ (.pathM2 j k)).1 := by
    intro j k hr hpi hj hk
    have hi : i < φ.vars.length := hpi ▸ pathVar_lt hvalid hj hk
    have hi_r : (i : ℝ) + 1 ≤ (φ.vars.length : ℝ) := by exact_mod_cast hi
    have hj_r : (j : ℝ) + 2 ≤ ((φ.length + 3 : ℕ) : ℝ) := by
      have : (j : ℝ) + 1 ≤ (φ.length : ℝ) := by exact_mod_cast hj
      push_cast; linarith
    rw [fvCoord_pathM2_role0 hr, hpi, pathT_eq_mul]
    have hidx : (1 : ℝ) ≤ ((3 * j + k + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 1 ≤ 3 * j + k + 1)
    nlinarith [Nat.cast_nonneg (α := ℝ) j]
  rcases fvYBucket_var_cases hbu with ⟨a₁, b₁, hab1⟩ | ⟨j₁, k₁, rfl, hr1, hp1⟩
  · have hc1 := fvCoord_of_fvVarAB hab1
    rcases fvYBucket_var_cases hbv with ⟨a₂, b₂, hab2⟩ | ⟨j₂, k₂, rfl, hr2, hp2⟩
    · have hc2 := fvCoord_of_fvVarAB hab2
      rw [hc1, hc2] at hl1 hl2
      have ha : a₁ = a₂ := by
        exact_mod_cast mul_right_cancel₀ hs.ne' (by linarith : (a₁ : ℝ) * varScale φ.length i =
          (a₂ : ℝ) * varScale φ.length i)
      have hb : b₁ = b₂ := by
        exact_mod_cast mul_right_cancel₀ hs.ne' (by linarith : (b₁ : ℝ) * varScale φ.length i =
          (b₂ : ℝ) * varScale φ.length i)
      subst ha; subst hb
      exact fvVarAB_injective hu hv hab1 hab2
    · have hgt := hM2_gt j₂ k₂ hr2 hp2 hv.1 hv.2
      rw [hc1] at hl1
      nlinarith [Nat.cast_nonneg (α := ℝ) a₁]
  · rcases fvYBucket_var_cases hbv with ⟨a₂, b₂, hab2⟩ | ⟨j₂, k₂, rfl, hr2, hp2⟩
    · have hc2 := fvCoord_of_fvVarAB hab2
      have hgt := hM2_gt j₁ k₁ hr1 hp1 hu.1 hu.2
      rw [hc2] at hl1
      nlinarith [Nat.cast_nonneg (α := ℝ) a₂]
    · rw [fvY_eq_half_sub, fvY_eq_half_sub, fvCoord_pathM2_role0 hr1, fvCoord_pathM2_role0 hr2,
        hp1, hp2] at hy
      have hj_eq : j₁ = j₂ := by
        have hmul : ((j₁ : ℝ) + 2) * varScale φ.length i =
            ((j₂ : ℝ) + 2) * varScale φ.length i := by linarith
        have := mul_right_cancel₀ hs.ne' hmul
        exact_mod_cast (by linarith : (j₁ : ℝ) = (j₂ : ℝ))
      subst hj_eq
      have hk_eq : k₁ = k₂ := pathRole_inj hu.2 hv.2 (hr1.trans hr2.symm)
      subst hk_eq; rfl

/-- **Injectivity of `fvCoord`** on valid `FwdVert`s (hence `(P1)` for `fwdCoord`). -/
theorem fvCoord_injective {φ : CNF ℕ} {σ : ℕ → Bool}
    (hvalid : φ.IsExactThreeDistinct) (hne : φ ≠ [])
    {u v : FwdVert} (hu : u.Valid φ) (hv : v.Valid φ)
    (heq : fvCoord φ σ u = fvCoord φ σ v) : u = v := by
  have hl1 : (fvCoord φ σ u).1 = (fvCoord φ σ v).1 := congrArg Prod.fst heq
  have hl2 : (fvCoord φ σ u).2 = (fvCoord φ σ v).2 := congrArg Prod.snd heq
  have hy : fvY φ σ u = fvY φ σ v := by rw [fvY_eq_half_sub, fvY_eq_half_sub, hl1, hl2]
  have hb := fvYBucket_eq_of_fvY_eq hvalid hne hu hv hy
  have hm_pos : 0 < φ.length := List.length_pos_of_ne_nil hne
  have hm1 : (1 : ℝ) ≤ (φ.length : ℝ) := by exact_mod_cast hm_pos
  have hK_eq : (frameSpan φ.vars.length φ.length : ℝ) =
      (φ.vars.length : ℝ) + (φ.length : ℝ) + 2 := by rw [frameSpan_eq_add]; push_cast; ring
  have hM_ge := macroUnit_ge φ.vars.length φ.length
  cases hbu : fvYBucket φ σ u with
  | frame => exact fvCoord_injective_frame hne hu hv hbu (hb.symm.trans hbu) heq
  | var i => exact fvCoord_injective_var hvalid hu hv hbu (hb.symm.trans hbu) heq
  | conn i =>
      have hbv : fvYBucket φ σ v = .conn i := hb.symm.trans hbu
      have hsb := varScale_mul_bound φ.length i
      have hconn : ∀ w, fvYBucket φ σ w = .conn i → w = .connL i ∨ w = .connR i := fun w hw ↦ by
        cases w with
        | connL i' =>
            simp only [fvYBucket_connL, YBucket.conn.injEq] at hw; subst hw; exact Or.inl rfl
        | connR i' =>
            simp only [fvYBucket_connR, YBucket.conn.injEq] at hw; subst hw; exact Or.inr rfl
        | pathM1 j k =>
            exfalso; rcases pathRole_cases φ σ j k with hr | hr | hr <;> simp [hr] at hw
        | pathM2 j k =>
            exfalso; rcases pathRole_cases φ σ j k with hr | hr | hr <;> simp [hr] at hw
        | _ => simp at hw
      rcases hconn u hbu with rfl | rfl <;> rcases hconn v hbv with rfl | rfl
      · rfl
      · exfalso; rw [fvCoord_connL, fvCoord_connR] at hl1; linarith
      · exfalso; rw [fvCoord_connL, fvCoord_connR] at hl1; linarith
      · rfl
  | up j k =>
      have hbv : fvYBucket φ σ v = .up j k := hb.symm.trans hbu
      have hup : ∀ w, fvYBucket φ σ w = .up j k →
          (w = .pathM1 j k ∨ w = .pathM2 j k) ∧ pathRole φ σ j k = 1 := fun w hw ↦ by
        cases w with
        | pathM1 j' k' =>
            rcases pathRole_cases φ σ j' k' with hr | hr | hr
            · simp [hr] at hw
            · simp only [fvYBucket_pathM1_role1 hr, YBucket.up.injEq] at hw
              rcases hw with ⟨rfl, rfl⟩; exact ⟨Or.inl rfl, hr⟩
            · simp [hr] at hw
        | pathM2 j' k' =>
            rcases pathRole_cases φ σ j' k' with hr | hr | hr
            · simp [hr] at hw
            · simp only [fvYBucket_pathM2_role1 hr, YBucket.up.injEq] at hw
              rcases hw with ⟨rfl, rfl⟩; exact ⟨Or.inr rfl, hr⟩
            · simp [hr] at hw
        | _ => simp at hw
      obtain ⟨hu', hr⟩ := hup u hbu
      obtain ⟨hv', _⟩ := hup v hbv
      have hhj : j < φ.length := by rcases hu' with rfl | rfl <;> exact hu.1
      have hhk : k < 3 := by rcases hu' with rfl | rfl <;> exact hu.2
      have h1_lt : (fvCoord φ σ (.pathM2 j k)).1 < (fvCoord φ σ (.pathM1 j k)).1 := by
        have hi := pathVar_lt hvalid hhj hhk
        have hi_r : (pathVar φ j k : ℝ) + 1 ≤ (φ.vars.length : ℝ) := by exact_mod_cast hi
        have hj_r : (j : ℝ) + 1 ≤ (φ.length : ℝ) := by exact_mod_cast hhj
        have hs := varScale_pos φ.length (pathVar φ j k)
        have hsb := varScale_mul_bound φ.length (pathVar φ j k)
        rw [fvCoord_pathM2_role1 hr, fvCoord_pathM1_role1 hr, pathT_eq_mul]
        split_ifs <;> dsimp only
        · nlinarith [Nat.cast_nonneg (α := ℝ) j]
        · have hidx : (1 : ℝ) ≤ ((3 * j + k + 1 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : 1 ≤ 3 * j + k + 1)
          have : (j : ℝ) + 1 ≤ ((φ.length + 3 : ℕ) : ℝ) := by push_cast; linarith
          nlinarith [Nat.cast_nonneg (α := ℝ) j]
      rcases hu' with rfl | rfl <;> rcases hv' with rfl | rfl
      · rfl
      · linarith
      · linarith
      · rfl
  | down j k =>
      have hbv : fvYBucket φ σ v = .down j k := hb.symm.trans hbu
      have hdn : ∀ w, fvYBucket φ σ w = .down j k →
          (w = .pathM1 j k ∨ w = .pathM2 j k) ∧ pathRole φ σ j k = 2 := fun w hw ↦ by
        cases w with
        | pathM1 j' k' =>
            rcases pathRole_cases φ σ j' k' with hr | hr | hr
            · simp [hr] at hw
            · simp [hr] at hw
            · simp only [fvYBucket_pathM1_role2 hr, YBucket.down.injEq] at hw
              rcases hw with ⟨rfl, rfl⟩; exact ⟨Or.inl rfl, hr⟩
        | pathM2 j' k' =>
            rcases pathRole_cases φ σ j' k' with hr | hr | hr
            · simp [hr] at hw
            · simp [hr] at hw
            · simp only [fvYBucket_pathM2_role2 hr, YBucket.down.injEq] at hw
              rcases hw with ⟨rfl, rfl⟩; exact ⟨Or.inr rfl, hr⟩
        | _ => simp at hw
      obtain ⟨hu', hr⟩ := hdn u hbu
      obtain ⟨hv', _⟩ := hdn v hbv
      have hhj : j < φ.length := by rcases hu' with rfl | rfl <;> exact hu.1
      have hhk : k < 3 := by rcases hu' with rfl | rfl <;> exact hu.2
      have h1_lt : (fvCoord φ σ (.pathM2 j k)).1 < (fvCoord φ σ (.pathM1 j k)).1 := by
        have hi := pathVar_lt hvalid hhj hhk
        have hi_r : (pathVar φ j k : ℝ) + 1 ≤ (φ.vars.length : ℝ) := by exact_mod_cast hi
        have hj_r : (j : ℝ) + 1 ≤ (φ.length : ℝ) := by exact_mod_cast hhj
        have hs := varScale_pos φ.length (pathVar φ j k)
        have hsb := varScale_mul_bound φ.length (pathVar φ j k)
        rw [fvCoord_pathM2_role2 hr, fvCoord_pathM1_role2 hr, pathT_eq_mul]
        split_ifs <;> dsimp only
        · have hidx : (1 : ℝ) ≤ ((3 * j + k + 1 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : 1 ≤ 3 * j + k + 1)
          have : (j : ℝ) + 3 ≤ ((φ.length + 3 : ℕ) : ℝ) := by push_cast; linarith
          nlinarith [Nat.cast_nonneg (α := ℝ) j]
        · have hidx : (1 : ℝ) ≤ ((3 * j + k + 1 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : 1 ≤ 3 * j + k + 1)
          nlinarith [Nat.cast_nonneg (α := ℝ) j]
      rcases hu' with rfl | rfl <;> rcases hv' with rfl | rfl
      · rfl
      · linarith
      · linarith
      · rfl

theorem fwdCoord_injective {φ : CNF ℕ} {σ : ℕ → Bool}
    (hvalid : φ.IsExactThreeDistinct) (hne : φ ≠ []) :
    Injective (fwdCoord φ σ) := by
  intro u v heq
  obtain ⟨fu, hfu, hfu_eq⟩ := decodeVert_of_mem hvalid u.2
  obtain ⟨fv, hfv, hfv_eq⟩ := decodeVert_of_mem hvalid v.2
  have hu_c : fwdCoord φ σ u = fvCoord φ σ fu := by
    have : u = ⟨fvToNat fu, hfu_eq ▸ u.2⟩ := Subtype.ext hfu_eq.symm
    rw [this, fwdCoord_fvToNat]
  have hv_c : fwdCoord φ σ v = fvCoord φ σ fv := by
    have : v = ⟨fvToNat fv, hfv_eq ▸ v.2⟩ := Subtype.ext hfv_eq.symm
    rw [this, fwdCoord_fvToNat]
  rw [hu_c, hv_c] at heq
  have hfeq := fvCoord_injective hvalid hne hfu hfv heq
  exact Subtype.ext (hfu_eq.symm.trans (congrArg fvToNat hfeq |>.trans hfv_eq))

end ForwardCoordinates

end Papers.arxiv_1908_06504
