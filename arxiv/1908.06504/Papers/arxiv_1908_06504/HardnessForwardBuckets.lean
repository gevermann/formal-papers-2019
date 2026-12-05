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

public import Papers.arxiv_1908_06504.HardnessForwardCoords

/-!
# `L₁`- and `L₂`-Line Bucket Separation for `tarGraphCore`

Partitions the vertices of `tarGraphCore φ` along the `+60°` (`L₁`) and `-60°` (`L₂`) line families
used in the forward NP-hardness embedding (Section 3 and Appendix E of `arXiv:1908.06504`), and
proves exact per-bucket vertex characterizations for checking the 3-direction grid criterion
`tar_ge_pi_div_three_of_grid3`.

## Main definitions

- `L1Bucket`, `fvL1Bucket`: `+60°` line buckets (`int`, `var`, `other`).
- `L2Bucket`, `fvL2Bucket`: `-60°` line buckets (`int`, `var`, `star`, `other`).

## Main results

- `fvL1Bucket_eq_of_fvL1_eq`, `fvL2Bucket_eq_of_fvL2_eq`: bucket separation on `+60°` and `-60°`
  lines.
- `fvY_frame_vert`, `fvY_var_vert`, `fvL1_int_vert`, `fvL1_var_vert`, `fvL2_int_vert`,
  `fvL2_var_vert`, `fvL2_star_vert`: exact vertex classifications inside every edge-bearing bucket.
-/

public section

namespace Papers.arxiv_1908_06504

open Function
open Cslib.Complexity Cslib.Logic.PL

section LineBuckets

/-! ### `L₁` (`+60°`) line buckets -/

/-- Coarse `L₁`-bucket tag for `+60°` lines:
- `int c`: integer line `L₁ = c` (`-m - 1 ≤ c ≤ K`)
- `var i a`: variable-gadget line `L₁ = i + 1 - a * s_i` (`1 ≤ a ≤ m + 3`, in `(i, i + 1)`)
- `other`: vertices with `L₁ < -m - 1` or `L₁ > K` (no `+60°` edge lies here). -/
inductive L1Bucket where
  | int (c : ℤ)
  | var (i a : ℕ)
  | other
  deriving DecidableEq

/-- Canonical `L1Bucket` of every `FwdVert`. -/
@[expose] def fvL1Bucket (φ : CNF ℕ) (σ : ℕ → Bool) : FwdVert → L1Bucket
  | .botLo r => .int (r : ℤ)
  | .botHi r => .int (r : ℤ)
  | .clRungL j => .int ((frameSpan φ.vars.length φ.length : ℤ) - 1 - (j : ℤ))
  | .clRungR j => .int ((frameSpan φ.vars.length φ.length : ℤ) - (j : ℤ))
  | .clCenter j => .int ((frameSpan φ.vars.length φ.length : ℤ) - 1 - (j : ℤ))
  | .clVert j => .int ((frameSpan φ.vars.length φ.length : ℤ) - (j : ℤ))
  | .topLo r => .int ((r : ℤ) - (φ.length : ℤ))
  | .topHi r => .int ((r : ℤ) - 1 - (φ.length : ℤ))
  | .varL i h =>
      let a := if varVal φ σ i then h + 1 else h
      if a = 0 then .int ((i : ℤ) + 1) else .var i a
  | .varR i h =>
      let a := if varVal φ σ i then h else h + 1
      if a = 0 then .int ((i : ℤ) + 1) else .var i a
  | .varMid i h => .var i (h + 1)
  | .varPos i h =>
      let a := if varVal φ σ i then h else h + 2
      if a = 0 then .int ((i : ℤ) + 1) else .var i a
  | .varNeg i h =>
      let a := if varVal φ σ i then h + 2 else h
      if a = 0 then .int ((i : ℤ) + 1) else .var i a
  | .varApex i => .var i (φ.length + 3)
  | .connL i => .int ((i : ℤ) + 1 - (φ.length : ℤ))
  | .connR i => .var i (φ.length + 3)
  | .pathM1 j k =>
      match pathRole φ σ j k with
      | 1 => .int ((frameSpan φ.vars.length φ.length : ℤ) - (j : ℤ))
      | _ => .other
  | .pathM2 j k =>
      match pathRole φ σ j k with
      | 1 => if pathRight φ σ j k then .var (pathVar φ j k) (j + 1) else .other
      | 2 => if pathRight φ σ j k then .other else .var (pathVar φ j k) (j + 3)
      | 0 => .other

@[simp] theorem fvL1Bucket_botLo (φ : CNF ℕ) (σ : ℕ → Bool) (r : ℕ) :
    fvL1Bucket φ σ (.botLo r) = .int (r : ℤ) := rfl

@[simp] theorem fvL1Bucket_botHi (φ : CNF ℕ) (σ : ℕ → Bool) (r : ℕ) :
    fvL1Bucket φ σ (.botHi r) = .int (r : ℤ) := rfl

@[simp] theorem fvL1Bucket_clRungL (φ : CNF ℕ) (σ : ℕ → Bool) (j : ℕ) :
    fvL1Bucket φ σ (.clRungL j) =
      .int ((frameSpan φ.vars.length φ.length : ℤ) - 1 - (j : ℤ)) := rfl

@[simp] theorem fvL1Bucket_clRungR (φ : CNF ℕ) (σ : ℕ → Bool) (j : ℕ) :
    fvL1Bucket φ σ (.clRungR j) =
      .int ((frameSpan φ.vars.length φ.length : ℤ) - (j : ℤ)) := rfl

@[simp] theorem fvL1Bucket_clCenter (φ : CNF ℕ) (σ : ℕ → Bool) (j : ℕ) :
    fvL1Bucket φ σ (.clCenter j) =
      .int ((frameSpan φ.vars.length φ.length : ℤ) - 1 - (j : ℤ)) := rfl

@[simp] theorem fvL1Bucket_clVert (φ : CNF ℕ) (σ : ℕ → Bool) (j : ℕ) :
    fvL1Bucket φ σ (.clVert j) =
      .int ((frameSpan φ.vars.length φ.length : ℤ) - (j : ℤ)) := rfl

@[simp] theorem fvL1Bucket_topLo (φ : CNF ℕ) (σ : ℕ → Bool) (r : ℕ) :
    fvL1Bucket φ σ (.topLo r) = .int ((r : ℤ) - (φ.length : ℤ)) := rfl

@[simp] theorem fvL1Bucket_topHi (φ : CNF ℕ) (σ : ℕ → Bool) (r : ℕ) :
    fvL1Bucket φ σ (.topHi r) = .int ((r : ℤ) - 1 - (φ.length : ℤ)) := rfl

@[simp] theorem fvL1Bucket_varL (φ : CNF ℕ) (σ : ℕ → Bool) (i h : ℕ) :
    fvL1Bucket φ σ (.varL i h) =
      if (if varVal φ σ i then h + 1 else h) = 0 then .int ((i : ℤ) + 1)
      else .var i (if varVal φ σ i then h + 1 else h) := rfl

@[simp] theorem fvL1Bucket_varR (φ : CNF ℕ) (σ : ℕ → Bool) (i h : ℕ) :
    fvL1Bucket φ σ (.varR i h) =
      if (if varVal φ σ i then h else h + 1) = 0 then .int ((i : ℤ) + 1)
      else .var i (if varVal φ σ i then h else h + 1) := rfl

@[simp] theorem fvL1Bucket_varMid (φ : CNF ℕ) (σ : ℕ → Bool) (i h : ℕ) :
    fvL1Bucket φ σ (.varMid i h) = .var i (h + 1) := rfl

@[simp] theorem fvL1Bucket_varPos (φ : CNF ℕ) (σ : ℕ → Bool) (i h : ℕ) :
    fvL1Bucket φ σ (.varPos i h) =
      if (if varVal φ σ i then h else h + 2) = 0 then .int ((i : ℤ) + 1)
      else .var i (if varVal φ σ i then h else h + 2) := rfl

@[simp] theorem fvL1Bucket_varNeg (φ : CNF ℕ) (σ : ℕ → Bool) (i h : ℕ) :
    fvL1Bucket φ σ (.varNeg i h) =
      if (if varVal φ σ i then h + 2 else h) = 0 then .int ((i : ℤ) + 1)
      else .var i (if varVal φ σ i then h + 2 else h) := rfl

@[simp] theorem fvL1Bucket_varApex (φ : CNF ℕ) (σ : ℕ → Bool) (i : ℕ) :
    fvL1Bucket φ σ (.varApex i) = .var i (φ.length + 3) := rfl

@[simp] theorem fvL1Bucket_connL (φ : CNF ℕ) (σ : ℕ → Bool) (i : ℕ) :
    fvL1Bucket φ σ (.connL i) = .int ((i : ℤ) + 1 - (φ.length : ℤ)) := rfl

@[simp] theorem fvL1Bucket_connR (φ : CNF ℕ) (σ : ℕ → Bool) (i : ℕ) :
    fvL1Bucket φ σ (.connR i) = .var i (φ.length + 3) := rfl

@[simp] theorem fvL1Bucket_pathM1_role0 {φ : CNF ℕ} {σ : ℕ → Bool} {j k : ℕ}
    (hr : pathRole φ σ j k = 0) : fvL1Bucket φ σ (.pathM1 j k) = .other := by
  simp [fvL1Bucket, hr]

@[simp] theorem fvL1Bucket_pathM1_role1 {φ : CNF ℕ} {σ : ℕ → Bool} {j k : ℕ}
    (hr : pathRole φ σ j k = 1) :
    fvL1Bucket φ σ (.pathM1 j k) =
      .int ((frameSpan φ.vars.length φ.length : ℤ) - (j : ℤ)) := by
  simp [fvL1Bucket, hr]

@[simp] theorem fvL1Bucket_pathM1_role2 {φ : CNF ℕ} {σ : ℕ → Bool} {j k : ℕ}
    (hr : pathRole φ σ j k = 2) : fvL1Bucket φ σ (.pathM1 j k) = .other := by
  simp [fvL1Bucket, hr]

@[simp] theorem fvL1Bucket_pathM2_role0 {φ : CNF ℕ} {σ : ℕ → Bool} {j k : ℕ}
    (hr : pathRole φ σ j k = 0) : fvL1Bucket φ σ (.pathM2 j k) = .other := by
  simp [fvL1Bucket, hr]

@[simp] theorem fvL1Bucket_pathM2_role1 {φ : CNF ℕ} {σ : ℕ → Bool} {j k : ℕ}
    (hr : pathRole φ σ j k = 1) :
    fvL1Bucket φ σ (.pathM2 j k) =
      if pathRight φ σ j k then .var (pathVar φ j k) (j + 1) else .other := by
  simp [fvL1Bucket, hr]

@[simp] theorem fvL1Bucket_pathM2_role2 {φ : CNF ℕ} {σ : ℕ → Bool} {j k : ℕ}
    (hr : pathRole φ σ j k = 2) :
    fvL1Bucket φ σ (.pathM2 j k) =
      if pathRight φ σ j k then .other else .var (pathVar φ j k) (j + 3) := by
  simp [fvL1Bucket, hr]

/-- Exact `L₁`-characterization for every `L1Bucket`. -/
theorem fvL1_in_bucket {φ : CNF ℕ} {σ : ℕ → Bool} (hvalid : φ.IsExactThreeDistinct) (hne : φ ≠ [])
    {fv : FwdVert} (hfv : fv.Valid φ) :
    match fvL1Bucket φ σ fv with
    | .int c =>
        -((φ.length : ℤ) + 1) ≤ c ∧ c ≤ (frameSpan φ.vars.length φ.length : ℤ) ∧
        (fvCoord φ σ fv).1 = (c : ℝ)
    | .var i a =>
        i < φ.vars.length ∧ 1 ≤ a ∧ a ≤ φ.length + 3 ∧
        (fvCoord φ σ fv).1 = (i : ℝ) + 1 - (a : ℝ) * varScale φ.length i
    | .other =>
        (fvCoord φ σ fv).1 < -((φ.length : ℝ) + 1) ∨
        (frameSpan φ.vars.length φ.length : ℝ) < (fvCoord φ σ fv).1 := by
  have hm_pos : 0 < φ.length := List.length_pos_of_ne_nil hne
  have hK_eq : frameSpan φ.vars.length φ.length = φ.vars.length + φ.length + 2 := rfl
  have hK_r : (frameSpan φ.vars.length φ.length : ℝ) =
      (φ.vars.length : ℝ) + (φ.length : ℝ) + 2 := by rw [frameSpan_eq_add]; push_cast; ring
  have hM_ge := macroUnit_ge φ.vars.length φ.length
  cases fv with
  | botLo r =>
      rw [FwdVert.valid_botLo_iff] at hfv; exact ⟨by omega, by omega, by simp⟩
  | botHi r =>
      rw [FwdVert.valid_botHi_iff] at hfv; exact ⟨by omega, by omega, by simp⟩
  | clRungL j =>
      rw [FwdVert.valid_clRungL_iff] at hfv
      refine ⟨by omega, by omega, ?_⟩; rw [fvCoord_clRungL]; push_cast; ring
  | clCenter j =>
      rw [FwdVert.valid_clCenter_iff] at hfv
      refine ⟨by omega, by omega, ?_⟩; rw [fvCoord_clCenter]; push_cast; ring
  | clRungR j =>
      rw [FwdVert.valid_clRungR_iff] at hfv
      refine ⟨by omega, by omega, ?_⟩; rw [fvCoord_clRungR]; push_cast; ring
  | clVert j =>
      rw [FwdVert.valid_clVert_iff] at hfv
      refine ⟨by omega, by omega, ?_⟩; rw [fvCoord_clVert]; push_cast; ring
  | topLo r =>
      rw [FwdVert.valid_topLo_iff] at hfv
      refine ⟨by omega, by omega, ?_⟩; rw [fvCoord_topLo]; push_cast; ring
  | topHi r =>
      rw [FwdVert.valid_topHi_iff] at hfv
      refine ⟨by omega, by omega, ?_⟩; rw [fvCoord_topHi]; push_cast; ring
  | varL i h =>
      obtain ⟨hi, hh⟩ := hfv
      dsimp only [fvL1Bucket]
      cases hval : varVal φ σ i <;> simp only [↓reduceIte, Bool.false_eq_true]
      · by_cases hh0 : h = 0
        · subst hh0; simp only [↓reduceIte]; refine ⟨by omega, by omega, ?_⟩
          simp only [fvCoord_varL, hval, ↓reduceIte, Bool.false_eq_true, Nat.cast_zero, zero_mul,
            sub_zero]; push_cast; ring
        · simp only [hh0, ↓reduceIte]; refine ⟨hi, by omega, by omega, ?_⟩
          simp only [fvCoord_varL, hval, ↓reduceIte, Bool.false_eq_true]
      · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
        refine ⟨hi, by omega, by omega, ?_⟩
        simp only [fvCoord_varL, hval, ↓reduceIte, Nat.cast_add, Nat.cast_one]
  | varR i h =>
      obtain ⟨hi, hh⟩ := hfv
      dsimp only [fvL1Bucket]
      cases hval : varVal φ σ i <;> simp only [↓reduceIte, Bool.false_eq_true]
      · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
        refine ⟨hi, by omega, by omega, ?_⟩
        simp only [fvCoord_varR, hval, ↓reduceIte, Bool.false_eq_true, Nat.cast_add, Nat.cast_one]
      · by_cases hh0 : h = 0
        · subst hh0; simp only [↓reduceIte]; refine ⟨by omega, by omega, ?_⟩
          simp only [fvCoord_varR, hval, ↓reduceIte, Nat.cast_zero, zero_mul, sub_zero]
          push_cast; ring
        · simp only [hh0, ↓reduceIte]; refine ⟨hi, by omega, by omega, ?_⟩
          simp only [fvCoord_varR, hval, ↓reduceIte]
  | varMid i h =>
      obtain ⟨hi, hh⟩ := hfv
      refine ⟨hi, by omega, by omega, ?_⟩
      simp only [fvCoord_varMid, Nat.cast_add, Nat.cast_one]
  | varPos i h =>
      obtain ⟨hi, hh⟩ := hfv
      dsimp only [fvL1Bucket]
      cases hval : varVal φ σ i <;> simp only [↓reduceIte, Bool.false_eq_true]
      · simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte]
        refine ⟨hi, by omega, by omega, ?_⟩
        simp only [fvCoord_varPos, hval, ↓reduceIte, Bool.false_eq_true, Nat.cast_add,
          Nat.cast_ofNat]
      · by_cases hh0 : h = 0
        · subst hh0; simp only [↓reduceIte]; refine ⟨by omega, by omega, ?_⟩
          simp only [fvCoord_varPos, hval, ↓reduceIte, Nat.cast_zero, zero_mul, sub_zero]
          push_cast; ring
        · simp only [hh0, ↓reduceIte]; refine ⟨hi, by omega, by omega, ?_⟩
          simp only [fvCoord_varPos, hval, ↓reduceIte]
  | varNeg i h =>
      obtain ⟨hi, hh⟩ := hfv
      dsimp only [fvL1Bucket]
      cases hval : varVal φ σ i <;> simp only [↓reduceIte, Bool.false_eq_true]
      · by_cases hh0 : h = 0
        · subst hh0; simp only [↓reduceIte]; refine ⟨by omega, by omega, ?_⟩
          simp only [fvCoord_varNeg, hval, ↓reduceIte, Bool.false_eq_true, Nat.cast_zero, zero_mul,
            sub_zero]; push_cast; ring
        · simp only [hh0, ↓reduceIte]; refine ⟨hi, by omega, by omega, ?_⟩
          simp only [fvCoord_varNeg, hval, ↓reduceIte, Bool.false_eq_true]
      · simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte]
        refine ⟨hi, by omega, by omega, ?_⟩
        simp only [fvCoord_varNeg, hval, ↓reduceIte, Nat.cast_add, Nat.cast_ofNat]
  | varApex i =>
      exact ⟨hfv, by omega, le_rfl, rfl⟩
  | connL i =>
      rw [FwdVert.valid_connL_iff] at hfv
      refine ⟨by omega, by omega, ?_⟩; rw [fvCoord_connL]; push_cast; ring
  | connR i =>
      exact ⟨hfv, by omega, le_rfl, rfl⟩
  | pathM1 j k =>
      obtain ⟨hj, hk⟩ := hfv
      have hj_r : (j : ℝ) < (φ.length : ℝ) := by exact_mod_cast hj
      have hidx : (1 : ℝ) ≤ ((3 * j + k + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 1 ≤ 3 * j + k + 1)
      rcases pathRole_cases φ σ j k with hr | hr | hr
      · simp only [fvL1Bucket_pathM1_role0 hr]; right
        rw [fvCoord_pathM1_role0 hr, pathT_eq_mul]
        nlinarith [Nat.cast_nonneg (α := ℝ) (frameSpan φ.vars.length φ.length),
          Nat.cast_nonneg (α := ℝ) j]
      · simp only [fvL1Bucket_pathM1_role1 hr]
        refine ⟨by omega, by omega, ?_⟩; rw [fvCoord_pathM1_role1 hr]; push_cast; ring
      · simp only [fvL1Bucket_pathM1_role2 hr]; right
        rw [fvCoord_pathM1_role2 hr, pathT_eq_mul]
        nlinarith [Nat.cast_nonneg (α := ℝ) (frameSpan φ.vars.length φ.length),
          Nat.cast_nonneg (α := ℝ) j]
  | pathM2 j k =>
      obtain ⟨hj, hk⟩ := hfv
      have hi := pathVar_lt hvalid hj hk
      have hi_r : (pathVar φ j k : ℝ) + 1 ≤ (φ.vars.length : ℝ) := by exact_mod_cast hi
      have hj_r : (j : ℝ) < (φ.length : ℝ) := by exact_mod_cast hj
      have hidx : (1 : ℝ) ≤ ((3 * j + k + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 1 ≤ 3 * j + k + 1)
      have hs := varScale_pos φ.length (pathVar φ j k)
      have hsb := varScale_mul_bound φ.length (pathVar φ j k)
      rcases pathRole_cases φ σ j k with hr | hr | hr
      · simp only [fvL1Bucket_pathM2_role0 hr]; right
        rw [fvCoord_pathM2_role0 hr, pathT_eq_mul]
        have : (j : ℝ) + 2 ≤ ((φ.length + 3 : ℕ) : ℝ) := by push_cast; linarith
        nlinarith [Nat.cast_nonneg (α := ℝ) j]
      · simp only [fvL1Bucket_pathM2_role1 hr]
        cases hrt : pathRight φ σ j k <;> simp only [↓reduceIte, Bool.false_eq_true]
        · left; simp only [fvCoord_pathM2_role1 hr, hrt, ↓reduceIte, Bool.false_eq_true,
            pathT_eq_mul]
          have : (j : ℝ) + 1 ≤ ((φ.length + 3 : ℕ) : ℝ) := by push_cast; linarith
          nlinarith [Nat.cast_nonneg (α := ℝ) j, Nat.cast_nonneg (α := ℝ) (pathVar φ j k)]
        · refine ⟨hi, by omega, by omega, ?_⟩
          simp only [fvCoord_pathM2_role1 hr, hrt, ↓reduceIte, Nat.cast_add, Nat.cast_one]
      · simp only [fvL1Bucket_pathM2_role2 hr]
        cases hrt : pathRight φ σ j k <;> simp only [↓reduceIte, Bool.false_eq_true]
        · refine ⟨hi, by omega, by omega, ?_⟩
          simp only [fvCoord_pathM2_role2 hr, hrt, ↓reduceIte, Bool.false_eq_true, Nat.cast_add,
            Nat.cast_ofNat]
        · right; simp only [fvCoord_pathM2_role2 hr, hrt, ↓reduceIte, pathT_eq_mul]
          nlinarith [Nat.cast_nonneg (α := ℝ) j, Nat.cast_nonneg (α := ℝ) (pathVar φ j k)]

/-- **Master `L₁`-bucket separation theorem**: if two valid vertices share `L₁` and the first is
not in `.other`, they lie in the exact same `L1Bucket`. -/
theorem fvL1Bucket_eq_of_fvL1_eq {φ : CNF ℕ} {σ : ℕ → Bool}
    (hvalid : φ.IsExactThreeDistinct) (hne : φ ≠ [])
    {u v : FwdVert} (hu : u.Valid φ) (hv : v.Valid φ)
    (hl1 : (fvCoord φ σ u).1 = (fvCoord φ σ v).1)
    (hne_o : fvL1Bucket φ σ u ≠ .other) :
    fvL1Bucket φ σ u = fvL1Bucket φ σ v := by
  have hbu := fvL1_in_bucket (σ := σ) hvalid hne hu
  have hbv := fvL1_in_bucket (σ := σ) hvalid hne hv
  have hvar_Ioo : ∀ {i a : ℕ}, i < φ.vars.length → 1 ≤ a → a ≤ φ.length + 3 →
      (i : ℝ) < (i : ℝ) + 1 - (a : ℝ) * varScale φ.length i ∧
      (i : ℝ) + 1 - (a : ℝ) * varScale φ.length i < (i : ℝ) + 1 := by
    intro i a _ ha1 ha2
    have hs := varScale_pos φ.length i
    have hsb := varScale_mul_bound φ.length i
    have ha1_r : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha1
    have ha2_r : (a : ℝ) ≤ ((φ.length + 3 : ℕ) : ℝ) := by exact_mod_cast ha2
    constructor <;> nlinarith
  have hK_eq : (frameSpan φ.vars.length φ.length : ℝ) =
      (φ.vars.length : ℝ) + (φ.length : ℝ) + 2 := by rw [frameSpan_eq_add]; push_cast; ring
  cases h1 : fvL1Bucket φ σ u <;> cases h2 : fvL1Bucket φ σ v <;>
    (simp only [h1] at hbu; simp only [h2] at hbv)
  · rename_i c₁ c₂
    rcases hbu with ⟨_, _, h1'⟩; rcases hbv with ⟨_, _, h2'⟩
    have hc : c₁ = c₂ := by exact_mod_cast (h1'.symm.trans (hl1.trans h2'))
    rw [hc]
  · rename_i c i a
    rcases hbu with ⟨_, _, h1'⟩; rcases hbv with ⟨hi, ha1, ha2, h2'⟩
    obtain ⟨hgt, hlt⟩ := hvar_Ioo hi ha1 ha2
    have h1i : (i : ℤ) < c := by exact_mod_cast (show (i : ℝ) < (c : ℝ) by linarith)
    have h2i : c < (i : ℤ) + 1 := by
      exact_mod_cast (show (c : ℝ) < ((i : ℤ) + 1 : ℤ) by push_cast; linarith)
    omega
  · rename_i c
    rcases hbu with ⟨hc1, hc2, h1'⟩
    have h1r : -((φ.length : ℝ) + 1) ≤ (fvCoord φ σ u).1 := by
      have : (-((φ.length : ℤ) + 1) : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc1
      push_cast at this; linarith
    have h2r : (fvCoord φ σ u).1 ≤ (frameSpan φ.vars.length φ.length : ℝ) := by
      have : (c : ℝ) ≤ (frameSpan φ.vars.length φ.length : ℝ) := by exact_mod_cast hc2
      linarith
    rcases hbv with hlt | hgt <;> linarith
  · rename_i i a c
    rcases hbu with ⟨hi, ha1, ha2, h1'⟩; rcases hbv with ⟨_, _, h2'⟩
    obtain ⟨hgt, hlt⟩ := hvar_Ioo hi ha1 ha2
    have h1i : (i : ℤ) < c := by exact_mod_cast (show (i : ℝ) < (c : ℝ) by linarith)
    have h2i : c < (i : ℤ) + 1 := by
      exact_mod_cast (show (c : ℝ) < ((i : ℤ) + 1 : ℤ) by push_cast; linarith)
    omega
  · rename_i i₁ a₁ i₂ a₂
    rcases hbu with ⟨hi1, ha11, ha12, h1'⟩; rcases hbv with ⟨hi2, ha21, ha22, h2'⟩
    obtain ⟨hg1, hl1'⟩ := hvar_Ioo hi1 ha11 ha12
    obtain ⟨hg2, hl2'⟩ := hvar_Ioo hi2 ha21 ha22
    have hi_eq : i₁ = i₂ := by
      have h12 : i₁ < i₂ + 1 := by exact_mod_cast (show (i₁ : ℝ) < (i₂ : ℝ) + 1 by linarith)
      have h21 : i₂ < i₁ + 1 := by exact_mod_cast (show (i₂ : ℝ) < (i₁ : ℝ) + 1 by linarith)
      omega
    subst hi_eq
    have hs := varScale_pos φ.length i₁
    have ha_eq : a₁ = a₂ := by
      have hmul : (a₁ : ℝ) * varScale φ.length i₁ = (a₂ : ℝ) * varScale φ.length i₁ := by linarith
      exact_mod_cast mul_right_cancel₀ hs.ne' hmul
    rw [ha_eq]
  · rename_i i a
    rcases hbu with ⟨hi, ha1, ha2, h1'⟩
    obtain ⟨hgt, hlt⟩ := hvar_Ioo hi ha1 ha2
    have hi_r : (i : ℝ) + 1 ≤ (φ.vars.length : ℝ) := by exact_mod_cast hi
    rcases hbv with hlt' | hgt' <;>
      nlinarith [Nat.cast_nonneg (α := ℝ) i, Nat.cast_nonneg (α := ℝ) φ.length]
  · exact (hne_o h1).elim
  · exact (hne_o h1).elim
  · exact (hne_o h1).elim

/-! ### `L₂` (`-60°`) line buckets -/

/-- Coarse `L₂`-bucket tag for `-60°` lines:
- `int c`: integer line `L₂ = c` (`0 ≤ c ≤ K + m + 1`)
- `var i b`: variable-gadget line `L₂ = i + 2 + b * s_i` (`1 ≤ b ≤ m + 3`, in `(i + 2, i + 3)`)
- `star j k`: the satisfied-literal `-60°` connector line `L₂ = K + 2 + j + t_{j,k}` (`role = 0`)
- `other`: all other vertices (no `-60°` edge lies here). -/
inductive L2Bucket where
  | int (c : ℤ)
  | var (i b : ℕ)
  | star (j k : ℕ)
  | other
  deriving DecidableEq

/-- Canonical `L2Bucket` of every `FwdVert`. -/
@[expose] def fvL2Bucket (φ : CNF ℕ) (σ : ℕ → Bool) : FwdVert → L2Bucket
  | .botLo r => .int (r : ℤ)
  | .botHi r => .int ((r : ℤ) + 1)
  | .clRungL j => .int ((frameSpan φ.vars.length φ.length : ℤ) + (j : ℤ))
  | .clRungR j => .int ((frameSpan φ.vars.length φ.length : ℤ) + 1 + (j : ℤ))
  | .clCenter j => .int ((frameSpan φ.vars.length φ.length : ℤ) + 1 + (j : ℤ))
  | .clVert j => .int ((frameSpan φ.vars.length φ.length : ℤ) + 2 + (j : ℤ))
  | .topLo r => .int ((r : ℤ) + 1 + (φ.length : ℤ))
  | .topHi r => .int ((r : ℤ) + 1 + (φ.length : ℤ))
  | .varL i h =>
      let b := if varVal φ σ i then h else h + 1
      if b = 0 then .int ((i : ℤ) + 2) else .var i b
  | .varR i h =>
      let b := if varVal φ σ i then h + 1 else h
      if b = 0 then .int ((i : ℤ) + 2) else .var i b
  | .varMid i h => .var i (h + 1)
  | .varPos i h =>
      let b := if varVal φ σ i then h + 2 else h
      if b = 0 then .int ((i : ℤ) + 2) else .var i b
  | .varNeg i h =>
      let b := if varVal φ σ i then h else h + 2
      if b = 0 then .int ((i : ℤ) + 2) else .var i b
  | .varApex i => .var i (φ.length + 3)
  | .connL i => .var i (φ.length + 3)
  | .connR i => .int ((i : ℤ) + 2 + (φ.length : ℤ))
  | .pathM1 j k =>
      match pathRole φ σ j k with
      | 0 => .star j k
      | 1 => .other
      | 2 => .int ((frameSpan φ.vars.length φ.length : ℤ) + 2 + (j : ℤ))
  | .pathM2 j k =>
      match pathRole φ σ j k with
      | 0 => .star j k
      | 1 => if pathRight φ σ j k then .other else .var (pathVar φ j k) (j + 1)
      | 2 => if pathRight φ σ j k then .var (pathVar φ j k) (j + 3) else .other

@[simp] theorem fvL2Bucket_botLo (φ : CNF ℕ) (σ : ℕ → Bool) (r : ℕ) :
    fvL2Bucket φ σ (.botLo r) = .int (r : ℤ) := rfl

@[simp] theorem fvL2Bucket_botHi (φ : CNF ℕ) (σ : ℕ → Bool) (r : ℕ) :
    fvL2Bucket φ σ (.botHi r) = .int ((r : ℤ) + 1) := rfl

@[simp] theorem fvL2Bucket_clRungL (φ : CNF ℕ) (σ : ℕ → Bool) (j : ℕ) :
    fvL2Bucket φ σ (.clRungL j) =
      .int ((frameSpan φ.vars.length φ.length : ℤ) + (j : ℤ)) := rfl

@[simp] theorem fvL2Bucket_clRungR (φ : CNF ℕ) (σ : ℕ → Bool) (j : ℕ) :
    fvL2Bucket φ σ (.clRungR j) =
      .int ((frameSpan φ.vars.length φ.length : ℤ) + 1 + (j : ℤ)) := rfl

@[simp] theorem fvL2Bucket_clCenter (φ : CNF ℕ) (σ : ℕ → Bool) (j : ℕ) :
    fvL2Bucket φ σ (.clCenter j) =
      .int ((frameSpan φ.vars.length φ.length : ℤ) + 1 + (j : ℤ)) := rfl

@[simp] theorem fvL2Bucket_clVert (φ : CNF ℕ) (σ : ℕ → Bool) (j : ℕ) :
    fvL2Bucket φ σ (.clVert j) =
      .int ((frameSpan φ.vars.length φ.length : ℤ) + 2 + (j : ℤ)) := rfl

@[simp] theorem fvL2Bucket_topLo (φ : CNF ℕ) (σ : ℕ → Bool) (r : ℕ) :
    fvL2Bucket φ σ (.topLo r) = .int ((r : ℤ) + 1 + (φ.length : ℤ)) := rfl

@[simp] theorem fvL2Bucket_topHi (φ : CNF ℕ) (σ : ℕ → Bool) (r : ℕ) :
    fvL2Bucket φ σ (.topHi r) = .int ((r : ℤ) + 1 + (φ.length : ℤ)) := rfl

@[simp] theorem fvL2Bucket_varL (φ : CNF ℕ) (σ : ℕ → Bool) (i h : ℕ) :
    fvL2Bucket φ σ (.varL i h) =
      if (if varVal φ σ i then h else h + 1) = 0 then .int ((i : ℤ) + 2)
      else .var i (if varVal φ σ i then h else h + 1) := rfl

@[simp] theorem fvL2Bucket_varR (φ : CNF ℕ) (σ : ℕ → Bool) (i h : ℕ) :
    fvL2Bucket φ σ (.varR i h) =
      if (if varVal φ σ i then h + 1 else h) = 0 then .int ((i : ℤ) + 2)
      else .var i (if varVal φ σ i then h + 1 else h) := rfl

@[simp] theorem fvL2Bucket_varMid (φ : CNF ℕ) (σ : ℕ → Bool) (i h : ℕ) :
    fvL2Bucket φ σ (.varMid i h) = .var i (h + 1) := rfl

@[simp] theorem fvL2Bucket_varPos (φ : CNF ℕ) (σ : ℕ → Bool) (i h : ℕ) :
    fvL2Bucket φ σ (.varPos i h) =
      if (if varVal φ σ i then h + 2 else h) = 0 then .int ((i : ℤ) + 2)
      else .var i (if varVal φ σ i then h + 2 else h) := rfl

@[simp] theorem fvL2Bucket_varNeg (φ : CNF ℕ) (σ : ℕ → Bool) (i h : ℕ) :
    fvL2Bucket φ σ (.varNeg i h) =
      if (if varVal φ σ i then h else h + 2) = 0 then .int ((i : ℤ) + 2)
      else .var i (if varVal φ σ i then h else h + 2) := rfl

@[simp] theorem fvL2Bucket_varApex (φ : CNF ℕ) (σ : ℕ → Bool) (i : ℕ) :
    fvL2Bucket φ σ (.varApex i) = .var i (φ.length + 3) := rfl

@[simp] theorem fvL2Bucket_connL (φ : CNF ℕ) (σ : ℕ → Bool) (i : ℕ) :
    fvL2Bucket φ σ (.connL i) = .var i (φ.length + 3) := rfl

@[simp] theorem fvL2Bucket_connR (φ : CNF ℕ) (σ : ℕ → Bool) (i : ℕ) :
    fvL2Bucket φ σ (.connR i) = .int ((i : ℤ) + 2 + (φ.length : ℤ)) := rfl

@[simp] theorem fvL2Bucket_pathM1_role0 {φ : CNF ℕ} {σ : ℕ → Bool} {j k : ℕ}
    (hr : pathRole φ σ j k = 0) : fvL2Bucket φ σ (.pathM1 j k) = .star j k := by
  simp [fvL2Bucket, hr]

@[simp] theorem fvL2Bucket_pathM1_role1 {φ : CNF ℕ} {σ : ℕ → Bool} {j k : ℕ}
    (hr : pathRole φ σ j k = 1) : fvL2Bucket φ σ (.pathM1 j k) = .other := by
  simp [fvL2Bucket, hr]

@[simp] theorem fvL2Bucket_pathM1_role2 {φ : CNF ℕ} {σ : ℕ → Bool} {j k : ℕ}
    (hr : pathRole φ σ j k = 2) :
    fvL2Bucket φ σ (.pathM1 j k) =
      .int ((frameSpan φ.vars.length φ.length : ℤ) + 2 + (j : ℤ)) := by
  simp [fvL2Bucket, hr]

@[simp] theorem fvL2Bucket_pathM2_role0 {φ : CNF ℕ} {σ : ℕ → Bool} {j k : ℕ}
    (hr : pathRole φ σ j k = 0) : fvL2Bucket φ σ (.pathM2 j k) = .star j k := by
  simp [fvL2Bucket, hr]

@[simp] theorem fvL2Bucket_pathM2_role1 {φ : CNF ℕ} {σ : ℕ → Bool} {j k : ℕ}
    (hr : pathRole φ σ j k = 1) :
    fvL2Bucket φ σ (.pathM2 j k) =
      if pathRight φ σ j k then .other else .var (pathVar φ j k) (j + 1) := by
  simp [fvL2Bucket, hr]

@[simp] theorem fvL2Bucket_pathM2_role2 {φ : CNF ℕ} {σ : ℕ → Bool} {j k : ℕ}
    (hr : pathRole φ σ j k = 2) :
    fvL2Bucket φ σ (.pathM2 j k) =
      if pathRight φ σ j k then .var (pathVar φ j k) (j + 3) else .other := by
  simp [fvL2Bucket, hr]

/-- Exact `L₂`-characterization for every `L2Bucket`. -/
theorem fvL2_in_bucket {φ : CNF ℕ} {σ : ℕ → Bool} (hvalid : φ.IsExactThreeDistinct) (hne : φ ≠ [])
    {fv : FwdVert} (hfv : fv.Valid φ) :
    match fvL2Bucket φ σ fv with
    | .int c =>
        0 ≤ c ∧ c ≤ (frameSpan φ.vars.length φ.length : ℤ) + (φ.length : ℤ) + 1 ∧
        (fvCoord φ σ fv).2 = (c : ℝ)
    | .var i b =>
        i < φ.vars.length ∧ 1 ≤ b ∧ b ≤ φ.length + 3 ∧
        (fvCoord φ σ fv).2 = (i : ℝ) + 2 + (b : ℝ) * varScale φ.length i
    | .star j k =>
        j < φ.length ∧ k < 3 ∧ pathRole φ σ j k = 0 ∧
        (fvCoord φ σ fv).2 =
          (frameSpan φ.vars.length φ.length : ℝ) + 2 + (j : ℝ) +
            pathT φ.vars.length φ.length j k
    | .other =>
        ((fvCoord φ σ fv).2 < 0 ∨
          (frameSpan φ.vars.length φ.length : ℝ) + (φ.length : ℝ) + 1 < (fvCoord φ σ fv).2) ∧
        ∀ j' k', j' < φ.length → k' < 3 → pathRole φ σ j' k' = 0 →
          (fvCoord φ σ fv).2 ≠
            (frameSpan φ.vars.length φ.length : ℝ) + 2 + (j' : ℝ) +
              pathT φ.vars.length φ.length j' k' := by
  have hm_pos : 0 < φ.length := List.length_pos_of_ne_nil hne
  have hK_eq : frameSpan φ.vars.length φ.length = φ.vars.length + φ.length + 2 := rfl
  have hK_r : (frameSpan φ.vars.length φ.length : ℝ) =
      (φ.vars.length : ℝ) + (φ.length : ℝ) + 2 := by rw [frameSpan_eq_add]; push_cast; ring
  have hM_ge := macroUnit_ge φ.vars.length φ.length
  have hidx_eq : ∀ {j₁ k₁ j₂ k₂ : ℕ}, k₁ < 3 → k₂ < 3 →
      3 * j₁ + k₁ + 1 = 3 * j₂ + k₂ + 1 → j₁ = j₂ ∧ k₁ = k₂ := by omega
  cases fv with
  | botLo r =>
      rw [FwdVert.valid_botLo_iff] at hfv; exact ⟨by omega, by omega, by simp⟩
  | botHi r =>
      rw [FwdVert.valid_botHi_iff] at hfv
      refine ⟨by omega, by omega, ?_⟩; rw [fvCoord_botHi]; push_cast; ring
  | clRungL j =>
      rw [FwdVert.valid_clRungL_iff] at hfv
      refine ⟨by omega, by omega, ?_⟩; rw [fvCoord_clRungL]; push_cast; ring
  | clRungR j =>
      rw [FwdVert.valid_clRungR_iff] at hfv
      refine ⟨by omega, by omega, ?_⟩; rw [fvCoord_clRungR]; push_cast; ring
  | clCenter j =>
      rw [FwdVert.valid_clCenter_iff] at hfv
      refine ⟨by omega, by omega, ?_⟩; rw [fvCoord_clCenter]; push_cast; ring
  | clVert j =>
      rw [FwdVert.valid_clVert_iff] at hfv
      refine ⟨by omega, by omega, ?_⟩; rw [fvCoord_clVert]; push_cast; ring
  | topLo r =>
      rw [FwdVert.valid_topLo_iff] at hfv
      refine ⟨by omega, by omega, ?_⟩; rw [fvCoord_topLo]; push_cast; ring
  | topHi r =>
      rw [FwdVert.valid_topHi_iff] at hfv
      refine ⟨by omega, by omega, ?_⟩; rw [fvCoord_topHi]; push_cast; ring
  | varL i h =>
      obtain ⟨hi, hh⟩ := hfv
      dsimp only [fvL2Bucket]
      cases hval : varVal φ σ i <;> simp only [↓reduceIte, Bool.false_eq_true]
      · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
        refine ⟨hi, by omega, by omega, ?_⟩
        simp only [fvCoord_varL, hval, ↓reduceIte, Bool.false_eq_true, Nat.cast_add, Nat.cast_one]
      · by_cases hh0 : h = 0
        · subst hh0; simp only [↓reduceIte]; refine ⟨by omega, by omega, ?_⟩
          simp only [fvCoord_varL, hval, ↓reduceIte, Nat.cast_zero, zero_mul, add_zero]
          push_cast; ring
        · simp only [hh0, ↓reduceIte]; refine ⟨hi, by omega, by omega, ?_⟩
          simp only [fvCoord_varL, hval, ↓reduceIte]
  | varR i h =>
      obtain ⟨hi, hh⟩ := hfv
      dsimp only [fvL2Bucket]
      cases hval : varVal φ σ i <;> simp only [↓reduceIte, Bool.false_eq_true]
      · by_cases hh0 : h = 0
        · subst hh0; simp only [↓reduceIte]; refine ⟨by omega, by omega, ?_⟩
          simp only [fvCoord_varR, hval, ↓reduceIte, Bool.false_eq_true, Nat.cast_zero, zero_mul,
            add_zero]; push_cast; ring
        · simp only [hh0, ↓reduceIte]; refine ⟨hi, by omega, by omega, ?_⟩
          simp only [fvCoord_varR, hval, ↓reduceIte, Bool.false_eq_true]
      · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
        refine ⟨hi, by omega, by omega, ?_⟩
        simp only [fvCoord_varR, hval, ↓reduceIte, Nat.cast_add, Nat.cast_one]
  | varMid i h =>
      obtain ⟨hi, hh⟩ := hfv
      refine ⟨hi, by omega, by omega, ?_⟩
      simp only [fvCoord_varMid, Nat.cast_add, Nat.cast_one]
  | varPos i h =>
      obtain ⟨hi, hh⟩ := hfv
      dsimp only [fvL2Bucket]
      cases hval : varVal φ σ i <;> simp only [↓reduceIte, Bool.false_eq_true]
      · by_cases hh0 : h = 0
        · subst hh0; simp only [↓reduceIte]; refine ⟨by omega, by omega, ?_⟩
          simp only [fvCoord_varPos, hval, ↓reduceIte, Bool.false_eq_true, Nat.cast_zero, zero_mul,
            add_zero]; push_cast; ring
        · simp only [hh0, ↓reduceIte]; refine ⟨hi, by omega, by omega, ?_⟩
          simp only [fvCoord_varPos, hval, ↓reduceIte, Bool.false_eq_true]
      · simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte]
        refine ⟨hi, by omega, by omega, ?_⟩
        simp only [fvCoord_varPos, hval, ↓reduceIte, Nat.cast_add, Nat.cast_ofNat]
  | varNeg i h =>
      obtain ⟨hi, hh⟩ := hfv
      dsimp only [fvL2Bucket]
      cases hval : varVal φ σ i <;> simp only [↓reduceIte, Bool.false_eq_true]
      · simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte]
        refine ⟨hi, by omega, by omega, ?_⟩
        simp only [fvCoord_varNeg, hval, ↓reduceIte, Bool.false_eq_true, Nat.cast_add,
          Nat.cast_ofNat]
      · by_cases hh0 : h = 0
        · subst hh0; simp only [↓reduceIte]; refine ⟨by omega, by omega, ?_⟩
          simp only [fvCoord_varNeg, hval, ↓reduceIte, Nat.cast_zero, zero_mul, add_zero]
          push_cast; ring
        · simp only [hh0, ↓reduceIte]; refine ⟨hi, by omega, by omega, ?_⟩
          simp only [fvCoord_varNeg, hval, ↓reduceIte]
  | varApex i =>
      exact ⟨hfv, by omega, le_rfl, rfl⟩
  | connL i =>
      exact ⟨hfv, by omega, le_rfl, rfl⟩
  | connR i =>
      rw [FwdVert.valid_connR_iff] at hfv
      refine ⟨by omega, by omega, ?_⟩; rw [fvCoord_connR]; push_cast; ring
  | pathM1 j k =>
      obtain ⟨hj, hk⟩ := hfv
      have hj_r : (j : ℝ) < (φ.length : ℝ) := by exact_mod_cast hj
      have hidx : (1 : ℝ) ≤ ((3 * j + k + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 1 ≤ 3 * j + k + 1)
      rcases pathRole_cases φ σ j k with hr | hr | hr
      · simp only [fvL2Bucket_pathM1_role0 hr]
        exact ⟨hj, hk, hr, by rw [fvCoord_pathM1_role0 hr]⟩
      · simp only [fvL2Bucket_pathM1_role1 hr]
        refine ⟨Or.inr ?_, fun j' k' hj' hk' hr' heq ↦ ?_⟩
        · rw [fvCoord_pathM1_role1 hr, pathT_eq_mul]
          nlinarith [Nat.cast_nonneg (α := ℝ) j,
            Nat.cast_nonneg (α := ℝ) (frameSpan φ.vars.length φ.length)]
        · rw [fvCoord_pathM1_role1 hr, pathT_eq_mul, pathT_eq_mul] at heq
          have hj'_r : (j' : ℝ) < (φ.length : ℝ) := by exact_mod_cast hj'
          have hne_idx : 3 * j + k + 1 ≠ 3 * j' + k' + 1 := fun h ↦ by
            obtain ⟨rfl, rfl⟩ := hidx_eq hk hk' h
            have h01 : (1 : Fin 3) = 0 := hr.symm.trans hr'
            exact absurd h01 (by decide)
          rcases lt_or_gt_of_ne hne_idx with hlt | hgt
          · have hstep : ((3 * j + k + 1 : ℕ) : ℝ) + 1 ≤ ((3 * j' + k' + 1 : ℕ) : ℝ) := by
              exact_mod_cast hlt
            nlinarith [Nat.cast_nonneg (α := ℝ) j, Nat.cast_nonneg (α := ℝ) j',
              Nat.cast_nonneg (α := ℝ) (frameSpan φ.vars.length φ.length)]
          · have hstep : ((3 * j' + k' + 1 : ℕ) : ℝ) + 1 ≤ ((3 * j + k + 1 : ℕ) : ℝ) := by
              exact_mod_cast hgt
            nlinarith [Nat.cast_nonneg (α := ℝ) j, Nat.cast_nonneg (α := ℝ) j',
              Nat.cast_nonneg (α := ℝ) (frameSpan φ.vars.length φ.length)]
      · simp only [fvL2Bucket_pathM1_role2 hr]
        refine ⟨by omega, by omega, ?_⟩; rw [fvCoord_pathM1_role2 hr]; push_cast; ring
  | pathM2 j k =>
      obtain ⟨hj, hk⟩ := hfv
      have hi := pathVar_lt hvalid hj hk
      have hi_r : (pathVar φ j k : ℝ) + 1 ≤ (φ.vars.length : ℝ) := by exact_mod_cast hi
      have hj_r : (j : ℝ) < (φ.length : ℝ) := by exact_mod_cast hj
      have hidx : (1 : ℝ) ≤ ((3 * j + k + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 1 ≤ 3 * j + k + 1)
      have hs := varScale_pos φ.length (pathVar φ j k)
      have hsb := varScale_mul_bound φ.length (pathVar φ j k)
      rcases pathRole_cases φ σ j k with hr | hr | hr
      · simp only [fvL2Bucket_pathM2_role0 hr]
        exact ⟨hj, hk, hr, by rw [fvCoord_pathM2_role0 hr]⟩
      · simp only [fvL2Bucket_pathM2_role1 hr]
        cases hrt : pathRight φ σ j k <;> simp only [↓reduceIte, Bool.false_eq_true]
        · refine ⟨hi, by omega, by omega, ?_⟩
          simp only [fvCoord_pathM2_role1 hr, hrt, ↓reduceIte, Bool.false_eq_true, Nat.cast_add,
            Nat.cast_one]
        · refine ⟨Or.inr ?_, fun j' k' hj' hk' hr' heq ↦ ?_⟩
          · simp only [fvCoord_pathM2_role1 hr, hrt, ↓reduceIte, pathT_eq_mul]
            have : (j : ℝ) + 1 ≤ ((φ.length + 3 : ℕ) : ℝ) := by push_cast; linarith
            nlinarith [Nat.cast_nonneg (α := ℝ) j, Nat.cast_nonneg (α := ℝ) (pathVar φ j k)]
          · simp only [fvCoord_pathM2_role1 hr, hrt, ↓reduceIte, pathT_eq_mul] at heq
            have hj'_r : (j' : ℝ) < (φ.length : ℝ) := by exact_mod_cast hj'
            have hjs : (j : ℝ) + 1 ≤ ((φ.length + 3 : ℕ) : ℝ) := by push_cast; linarith
            have hne_idx : 3 * j + k + 1 ≠ 3 * j' + k' + 1 := fun h ↦ by
              obtain ⟨rfl, rfl⟩ := hidx_eq hk hk' h
              have h01 : (1 : Fin 3) = 0 := hr.symm.trans hr'
              exact absurd h01 (by decide)
            rcases lt_or_gt_of_ne hne_idx with hlt | hgt
            · have hstep : ((3 * j + k + 1 : ℕ) : ℝ) + 1 ≤ ((3 * j' + k' + 1 : ℕ) : ℝ) := by
                exact_mod_cast hlt
              nlinarith [Nat.cast_nonneg (α := ℝ) j, Nat.cast_nonneg (α := ℝ) j',
                Nat.cast_nonneg (α := ℝ) (pathVar φ j k)]
            · have hstep : ((3 * j' + k' + 1 : ℕ) : ℝ) + 1 ≤ ((3 * j + k + 1 : ℕ) : ℝ) := by
                exact_mod_cast hgt
              nlinarith [Nat.cast_nonneg (α := ℝ) j, Nat.cast_nonneg (α := ℝ) j',
                Nat.cast_nonneg (α := ℝ) (pathVar φ j k)]
      · simp only [fvL2Bucket_pathM2_role2 hr]
        cases hrt : pathRight φ σ j k <;> simp only [↓reduceIte, Bool.false_eq_true]
        · refine ⟨Or.inl ?_, fun j' k' hj' hk' _ heq ↦ ?_⟩
          · simp only [fvCoord_pathM2_role2 hr, hrt, ↓reduceIte, Bool.false_eq_true, pathT_eq_mul]
            nlinarith [Nat.cast_nonneg (α := ℝ) j, Nat.cast_nonneg (α := ℝ) (pathVar φ j k)]
          · simp only [fvCoord_pathM2_role2 hr, hrt, ↓reduceIte, Bool.false_eq_true,
              pathT_eq_mul] at heq
            have hidx' : (1 : ℝ) ≤ ((3 * j' + k' + 1 : ℕ) : ℝ) := by
              exact_mod_cast (by omega : 1 ≤ 3 * j' + k' + 1)
            nlinarith [Nat.cast_nonneg (α := ℝ) j, Nat.cast_nonneg (α := ℝ) j',
              Nat.cast_nonneg (α := ℝ) (pathVar φ j k)]
        · refine ⟨hi, by omega, by omega, ?_⟩
          simp only [fvCoord_pathM2_role2 hr, hrt, ↓reduceIte, Nat.cast_add, Nat.cast_ofNat]

/-- **Master `L₂`-bucket separation theorem**: if two valid vertices share `L₂` and the first is
not in `.other`, they lie in the exact same `L2Bucket`. -/
theorem fvL2Bucket_eq_of_fvL2_eq {φ : CNF ℕ} {σ : ℕ → Bool}
    (hvalid : φ.IsExactThreeDistinct) (hne : φ ≠ [])
    {u v : FwdVert} (hu : u.Valid φ) (hv : v.Valid φ)
    (hl2 : (fvCoord φ σ u).2 = (fvCoord φ σ v).2)
    (hne_o : fvL2Bucket φ σ u ≠ .other) :
    fvL2Bucket φ σ u = fvL2Bucket φ σ v := by
  have hbu := fvL2_in_bucket (σ := σ) hvalid hne hu
  have hbv := fvL2_in_bucket (σ := σ) hvalid hne hv
  have hK_eq : (frameSpan φ.vars.length φ.length : ℝ) =
      (φ.vars.length : ℝ) + (φ.length : ℝ) + 2 := by rw [frameSpan_eq_add]; push_cast; ring
  have hM_ge := macroUnit_ge φ.vars.length φ.length
  have hvar_Ioo : ∀ {i b : ℕ}, i < φ.vars.length → 1 ≤ b → b ≤ φ.length + 3 →
      (i : ℝ) + 2 < (i : ℝ) + 2 + (b : ℝ) * varScale φ.length i ∧
      (i : ℝ) + 2 + (b : ℝ) * varScale φ.length i < (i : ℝ) + 3 := by
    intro i b _ hb1 hb2
    have hs := varScale_pos φ.length i
    have hsb := varScale_mul_bound φ.length i
    have hb1_r : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb1
    have hb2_r : (b : ℝ) ≤ ((φ.length + 3 : ℕ) : ℝ) := by exact_mod_cast hb2
    constructor <;> nlinarith
  have hstar_gt : ∀ {j k : ℕ},
      (frameSpan φ.vars.length φ.length : ℝ) + (φ.length : ℝ) + 1 <
        (frameSpan φ.vars.length φ.length : ℝ) + 2 + (j : ℝ) +
          pathT φ.vars.length φ.length j k := fun {j k} ↦ by
    rw [pathT_eq_mul]
    have hidx : (1 : ℝ) ≤ ((3 * j + k + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 1 ≤ 3 * j + k + 1)
    nlinarith [Nat.cast_nonneg (α := ℝ) j,
      Nat.cast_nonneg (α := ℝ) (frameSpan φ.vars.length φ.length)]
  have hidx_eq : ∀ {j₁ k₁ j₂ k₂ : ℕ}, k₁ < 3 → k₂ < 3 →
      3 * j₁ + k₁ + 1 = 3 * j₂ + k₂ + 1 → j₁ = j₂ ∧ k₁ = k₂ := by omega
  cases h1 : fvL2Bucket φ σ u <;> cases h2 : fvL2Bucket φ σ v <;>
    (simp only [h1] at hbu; simp only [h2] at hbv)
  · rename_i c₁ c₂
    rcases hbu with ⟨_, _, h1'⟩; rcases hbv with ⟨_, _, h2'⟩
    have hc : c₁ = c₂ := by exact_mod_cast (h1'.symm.trans (hl2.trans h2'))
    rw [hc]
  · rename_i c i b
    rcases hbu with ⟨_, _, h1'⟩; rcases hbv with ⟨hi, hb1, hb2, h2'⟩
    obtain ⟨hgt, hlt⟩ := hvar_Ioo hi hb1 hb2
    have h1i : (i : ℤ) + 2 < c := by
      exact_mod_cast (show ((i : ℤ) + 2 : ℤ) < (c : ℝ) by push_cast; linarith)
    have h2i : c < (i : ℤ) + 3 := by
      exact_mod_cast (show (c : ℝ) < ((i : ℤ) + 3 : ℤ) by push_cast; linarith)
    omega
  · rename_i c j k
    rcases hbu with ⟨_, hc2, h1'⟩; rcases hbv with ⟨_, _, _, h2'⟩
    have h2r : (c : ℝ) ≤ (frameSpan φ.vars.length φ.length : ℝ) + (φ.length : ℝ) + 1 := by
      exact_mod_cast hc2
    linarith [hstar_gt (j := j) (k := k)]
  · rename_i c
    rcases hbu with ⟨hc1, hc2, h1'⟩; rcases hbv with ⟨hbv', _⟩
    have h1r : (0 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc1
    have h2r : (c : ℝ) ≤ (frameSpan φ.vars.length φ.length : ℝ) + (φ.length : ℝ) + 1 := by
      exact_mod_cast hc2
    rcases hbv' with hlt | hgt <;> linarith
  · rename_i i b c
    rcases hbu with ⟨hi, hb1, hb2, h1'⟩; rcases hbv with ⟨_, _, h2'⟩
    obtain ⟨hgt, hlt⟩ := hvar_Ioo hi hb1 hb2
    have h1i : (i : ℤ) + 2 < c := by
      exact_mod_cast (show ((i : ℤ) + 2 : ℤ) < (c : ℝ) by push_cast; linarith)
    have h2i : c < (i : ℤ) + 3 := by
      exact_mod_cast (show (c : ℝ) < ((i : ℤ) + 3 : ℤ) by push_cast; linarith)
    omega
  · rename_i i₁ b₁ i₂ b₂
    rcases hbu with ⟨hi1, hb11, hb12, h1'⟩; rcases hbv with ⟨hi2, hb21, hb22, h2'⟩
    obtain ⟨hg1, hl1'⟩ := hvar_Ioo hi1 hb11 hb12
    obtain ⟨hg2, hl2'⟩ := hvar_Ioo hi2 hb21 hb22
    have hi_eq : i₁ = i₂ := by
      have h12 : i₁ < i₂ + 1 := by exact_mod_cast (show (i₁ : ℝ) < (i₂ : ℝ) + 1 by linarith)
      have h21 : i₂ < i₁ + 1 := by exact_mod_cast (show (i₂ : ℝ) < (i₁ : ℝ) + 1 by linarith)
      omega
    subst hi_eq
    have hs := varScale_pos φ.length i₁
    have hb_eq : b₁ = b₂ := by
      have hmul : (b₁ : ℝ) * varScale φ.length i₁ = (b₂ : ℝ) * varScale φ.length i₁ := by linarith
      exact_mod_cast mul_right_cancel₀ hs.ne' hmul
    rw [hb_eq]
  · rename_i i b j k
    rcases hbu with ⟨hi, hb1, hb2, h1'⟩; rcases hbv with ⟨_, _, _, h2'⟩
    obtain ⟨_, hlt⟩ := hvar_Ioo hi hb1 hb2
    have hi_r : (i : ℝ) + 1 ≤ (φ.vars.length : ℝ) := by exact_mod_cast hi
    linarith [hstar_gt (j := j) (k := k), Nat.cast_nonneg (α := ℝ) φ.length]
  · rename_i i b
    rcases hbu with ⟨hi, hb1, hb2, h1'⟩; rcases hbv with ⟨hbv', _⟩
    obtain ⟨hgt, hlt⟩ := hvar_Ioo hi hb1 hb2
    have hi_r : (i : ℝ) + 1 ≤ (φ.vars.length : ℝ) := by exact_mod_cast hi
    rcases hbv' with hlt' | hgt' <;>
      linarith [Nat.cast_nonneg (α := ℝ) i, Nat.cast_nonneg (α := ℝ) φ.length]
  · rename_i j k c
    rcases hbu with ⟨_, _, _, h1'⟩; rcases hbv with ⟨_, hc2, h2'⟩
    have h2r : (c : ℝ) ≤ (frameSpan φ.vars.length φ.length : ℝ) + (φ.length : ℝ) + 1 := by
      exact_mod_cast hc2
    linarith [hstar_gt (j := j) (k := k)]
  · rename_i j k i b
    rcases hbu with ⟨_, _, _, h1'⟩; rcases hbv with ⟨hi, hb1, hb2, h2'⟩
    obtain ⟨_, hlt⟩ := hvar_Ioo hi hb1 hb2
    have hi_r : (i : ℝ) + 1 ≤ (φ.vars.length : ℝ) := by exact_mod_cast hi
    linarith [hstar_gt (j := j) (k := k), Nat.cast_nonneg (α := ℝ) φ.length]
  · rename_i j₁ k₁ j₂ k₂
    rcases hbu with ⟨hj1, hk1, _, h1'⟩; rcases hbv with ⟨hj2, hk2, _, h2'⟩
    have hj1_r : (j₁ : ℝ) < (φ.length : ℝ) := by exact_mod_cast hj1
    have hj2_r : (j₂ : ℝ) < (φ.length : ℝ) := by exact_mod_cast hj2
    have heq : (j₁ : ℝ) + pathT φ.vars.length φ.length j₁ k₁ =
        (j₂ : ℝ) + pathT φ.vars.length φ.length j₂ k₂ := by linarith
    rw [pathT_eq_mul, pathT_eq_mul] at heq
    have hidx : 3 * j₁ + k₁ + 1 = 3 * j₂ + k₂ + 1 := by
      by_contra hne_idx
      rcases lt_or_gt_of_ne hne_idx with hlt | hgt
      · have hstep : ((3 * j₁ + k₁ + 1 : ℕ) : ℝ) + 1 ≤ ((3 * j₂ + k₂ + 1 : ℕ) : ℝ) := by
          exact_mod_cast hlt
        nlinarith [Nat.cast_nonneg (α := ℝ) j₁, Nat.cast_nonneg (α := ℝ) j₂]
      · have hstep : ((3 * j₂ + k₂ + 1 : ℕ) : ℝ) + 1 ≤ ((3 * j₁ + k₁ + 1 : ℕ) : ℝ) := by
          exact_mod_cast hgt
        nlinarith [Nat.cast_nonneg (α := ℝ) j₁, Nat.cast_nonneg (α := ℝ) j₂]
    obtain ⟨rfl, rfl⟩ := hidx_eq hk1 hk2 hidx
    rfl
  · rename_i j k
    rcases hbu with ⟨hj, hk, hr, h1'⟩; rcases hbv with ⟨_, hne'⟩
    exact (hne' j k hj hk hr (hl2.symm.trans h1')).elim
  · exact (hne_o h1).elim
  · exact (hne_o h1).elim
  · exact (hne_o h1).elim
  · exact (hne_o h1).elim

/-! ### Exact per-bucket vertex characterizations -/

/-- Exact vertex characterization inside `YBucket.frame`. -/
theorem fvY_frame_vert {φ : CNF ℕ} {σ : ℕ → Bool} {w : FwdVert}
    (hw : w.Valid φ) (hne : φ ≠ []) (hb : fvYBucket φ σ w = .frame) :
    ((∃ c : ℤ, (fvCoord φ σ w).1 = (c : ℝ) ∧ c ≤ (frameSpan φ.vars.length φ.length : ℤ)) ∧
      ∀ j, j < φ.length → fvY φ σ w = (j : ℝ) + 1 →
        (fvCoord φ σ w).1 ≤ (frameSpan φ.vars.length φ.length : ℝ) - (j : ℝ)) ∨
    (∃ j k, w = .pathM1 j k ∧ j < φ.length ∧ k < 3 ∧ pathRole φ σ j k = 0 ∧
      fvY φ σ w = (j : ℝ) + 1 ∧
      (frameSpan φ.vars.length φ.length : ℝ) < (fvCoord φ σ w).1) := by
  have hm_pos : 0 < φ.length := List.length_pos_of_ne_nil hne
  have hM_ge := macroUnit_ge φ.vars.length φ.length
  cases w with
  | botLo r =>
      left; refine ⟨⟨r, by simp, by exact_mod_cast hw⟩, fun j _ hy ↦ ?_⟩
      rw [fvY_eq_half_sub, fvCoord_botLo] at hy; linarith [Nat.cast_nonneg (α := ℝ) j]
  | botHi r =>
      left; refine ⟨⟨r, by simp, by exact_mod_cast hw⟩, fun j _ hy ↦ ?_⟩
      rw [fvY_eq_half_sub, fvCoord_botHi] at hy; linarith [Nat.cast_nonneg (α := ℝ) j]
  | clRungL j' =>
      left; rw [FwdVert.valid_clRungL_iff] at hw
      refine ⟨⟨(frameSpan φ.vars.length φ.length : ℤ) - 1 - j',
        by rw [fvCoord_clRungL]; push_cast; ring, by omega⟩, fun j _ hy ↦ ?_⟩
      rw [fvY_eq_half_sub, fvCoord_clRungL] at hy
      have : (2 * j' + 1 : ℕ) = 2 * j + 2 := by
        exact_mod_cast (by push_cast; linarith : ((2 * j' + 1 : ℕ) : ℝ) = ((2 * j + 2 : ℕ) : ℝ))
      omega
  | clRungR j' =>
      left; rw [FwdVert.valid_clRungR_iff] at hw
      refine ⟨⟨(frameSpan φ.vars.length φ.length : ℤ) - j',
        by rw [fvCoord_clRungR]; push_cast; ring, by omega⟩, fun j _ hy ↦ ?_⟩
      rw [fvY_eq_half_sub, fvCoord_clRungR] at hy
      have : (2 * j' + 1 : ℕ) = 2 * j + 2 := by
        exact_mod_cast (by push_cast; linarith : ((2 * j' + 1 : ℕ) : ℝ) = ((2 * j + 2 : ℕ) : ℝ))
      omega
  | clCenter j' =>
      left; rw [FwdVert.valid_clCenter_iff] at hw
      refine ⟨⟨(frameSpan φ.vars.length φ.length : ℤ) - 1 - j',
        by rw [fvCoord_clCenter]; push_cast; ring, by omega⟩, fun j _ hy ↦ ?_⟩
      rw [fvY_eq_half_sub, fvCoord_clCenter] at hy
      have hj : j' = j := by exact_mod_cast (by linarith : (j' : ℝ) = (j : ℝ))
      subst hj; rw [fvCoord_clCenter]; linarith
  | clVert j' =>
      left; rw [FwdVert.valid_clVert_iff] at hw
      refine ⟨⟨(frameSpan φ.vars.length φ.length : ℤ) - j',
        by rw [fvCoord_clVert]; push_cast; ring, by omega⟩, fun j _ hy ↦ ?_⟩
      rw [fvY_eq_half_sub, fvCoord_clVert] at hy
      have hj : j' = j := by exact_mod_cast (by linarith : (j' : ℝ) = (j : ℝ))
      subst hj; rw [fvCoord_clVert]
  | topLo r =>
      left; rw [FwdVert.valid_topLo_iff] at hw
      refine ⟨⟨(r : ℤ) - φ.length, by rw [fvCoord_topLo]; push_cast; ring, by omega⟩,
        fun j hj hy ↦ ?_⟩
      rw [fvY_eq_half_sub, fvCoord_topLo] at hy
      have : (j : ℝ) + 1 ≤ (φ.length : ℝ) := by exact_mod_cast hj
      linarith
  | topHi r =>
      left; rw [FwdVert.valid_topHi_iff] at hw
      refine ⟨⟨(r : ℤ) - 1 - φ.length, by rw [fvCoord_topHi]; push_cast; ring, by omega⟩,
        fun j hj hy ↦ ?_⟩
      rw [fvY_eq_half_sub, fvCoord_topHi] at hy
      have : (j : ℝ) + 1 ≤ (φ.length : ℝ) := by exact_mod_cast hj
      linarith
  | pathM1 j k =>
      right; obtain ⟨hj, hk⟩ := hw
      rcases pathRole_cases φ σ j k with hr | hr | hr
      · refine ⟨j, k, rfl, hj, hk, hr, ?_, ?_⟩
        · rw [fvY_eq_half_sub, fvCoord_pathM1_role0 hr]; ring
        · rw [fvCoord_pathM1_role0 hr, pathT_eq_mul]
          have hj_r : (j : ℝ) < (φ.length : ℝ) := by exact_mod_cast hj
          have hidx : (1 : ℝ) ≤ ((3 * j + k + 1 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : 1 ≤ 3 * j + k + 1)
          nlinarith [Nat.cast_nonneg (α := ℝ) (frameSpan φ.vars.length φ.length)]
      · simp [hr] at hb
      · simp [hr] at hb
  | pathM2 j k =>
      exfalso; rcases pathRole_cases φ σ j k with hr | hr | hr <;> simp [hr] at hb
  | _ => simp at hb

/-- Exact vertex characterization inside `YBucket.var i`. -/
theorem fvY_var_vert {φ : CNF ℕ} {σ : ℕ → Bool} (hvalid : φ.IsExactThreeDistinct)
    {i : ℕ} {w : FwdVert} (hw : w.Valid φ) (hb : fvYBucket φ σ w = .var i) :
    (∃ a b, fvVarAB φ σ i w = some (a, b) ∧ a ≤ φ.length + 3 ∧ b ≤ φ.length + 3 ∧
      a ≤ b + 2 ∧ b ≤ a + 2) ∨
    (∃ j k, w = .pathM2 j k ∧ j < φ.length ∧ k < 3 ∧ pathRole φ σ j k = 0 ∧
      pathVar φ j k = i ∧ fvY φ σ w = 1 / 2 + ((j : ℝ) + 2) * varScale φ.length i ∧
      (i : ℝ) + 1 < (fvCoord φ σ w).1) := by
  rcases fvYBucket_var_cases hb with ⟨a, b, hab⟩ | ⟨j, k, rfl, hr, hp⟩
  · obtain ⟨h1, h2, h3, h4⟩ := fvVarAB_bounds hw hab
    exact Or.inl ⟨a, b, hab, h1, h2, h3, h4⟩
  · right; obtain ⟨hj, hk⟩ := hw
    have hi : i < φ.vars.length := hp ▸ pathVar_lt hvalid hj hk
    have hi_r : (i : ℝ) + 1 ≤ (φ.vars.length : ℝ) := by exact_mod_cast hi
    have hj_r : (j : ℝ) + 2 ≤ ((φ.length + 3 : ℕ) : ℝ) := by
      have : (j : ℝ) + 1 ≤ (φ.length : ℝ) := by exact_mod_cast hj
      push_cast; linarith
    have hs := varScale_pos φ.length i
    have hsb := varScale_mul_bound φ.length i
    have hK_r : (frameSpan φ.vars.length φ.length : ℝ) =
        (φ.vars.length : ℝ) + (φ.length : ℝ) + 2 := by rw [frameSpan_eq_add]; push_cast; ring
    have hM_ge := macroUnit_ge φ.vars.length φ.length
    have hidx : (1 : ℝ) ≤ ((3 * j + k + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 1 ≤ 3 * j + k + 1)
    refine ⟨j, k, rfl, hj, hk, hr, hp, ?_, ?_⟩
    · rw [fvY_eq_half_sub, fvCoord_pathM2_role0 hr, hp]; ring
    · rw [fvCoord_pathM2_role0 hr, hp, pathT_eq_mul]; nlinarith [Nat.cast_nonneg (α := ℝ) j]

/-- Exact 2-vertex characterizations for `YBucket.conn`, `YBucket.up`, and `YBucket.down`. -/
theorem fvY_conn_vert {φ : CNF ℕ} {σ : ℕ → Bool} {i : ℕ} {w : FwdVert}
    (hb : fvYBucket φ σ w = .conn i) : w = .connL i ∨ w = .connR i := by
  cases w with
  | connL i' =>
      simp only [fvYBucket_connL, YBucket.conn.injEq] at hb; subst hb; exact Or.inl rfl
  | connR i' =>
      simp only [fvYBucket_connR, YBucket.conn.injEq] at hb; subst hb; exact Or.inr rfl
  | pathM1 j k =>
      exfalso; rcases pathRole_cases φ σ j k with hr | hr | hr <;> simp [hr] at hb
  | pathM2 j k =>
      exfalso; rcases pathRole_cases φ σ j k with hr | hr | hr <;> simp [hr] at hb
  | _ => simp at hb

theorem fvY_up_vert {φ : CNF ℕ} {σ : ℕ → Bool} {j k : ℕ} {w : FwdVert}
    (hb : fvYBucket φ σ w = .up j k) : w = .pathM1 j k ∨ w = .pathM2 j k := by
  cases w with
  | pathM1 j' k' =>
      rcases pathRole_cases φ σ j' k' with hr | hr | hr
      · simp [hr] at hb
      · simp only [fvYBucket_pathM1_role1 hr, YBucket.up.injEq] at hb
        rcases hb with ⟨rfl, rfl⟩; exact Or.inl rfl
      · simp [hr] at hb
  | pathM2 j' k' =>
      rcases pathRole_cases φ σ j' k' with hr | hr | hr
      · simp [hr] at hb
      · simp only [fvYBucket_pathM2_role1 hr, YBucket.up.injEq] at hb
        rcases hb with ⟨rfl, rfl⟩; exact Or.inr rfl
      · simp [hr] at hb
  | _ => simp at hb

theorem fvY_down_vert {φ : CNF ℕ} {σ : ℕ → Bool} {j k : ℕ} {w : FwdVert}
    (hb : fvYBucket φ σ w = .down j k) : w = .pathM1 j k ∨ w = .pathM2 j k := by
  cases w with
  | pathM1 j' k' =>
      rcases pathRole_cases φ σ j' k' with hr | hr | hr
      · simp [hr] at hb
      · simp [hr] at hb
      · simp only [fvYBucket_pathM1_role2 hr, YBucket.down.injEq] at hb
        rcases hb with ⟨rfl, rfl⟩; exact Or.inl rfl
  | pathM2 j' k' =>
      rcases pathRole_cases φ σ j' k' with hr | hr | hr
      · simp [hr] at hb
      · simp [hr] at hb
      · simp only [fvYBucket_pathM2_role2 hr, YBucket.down.injEq] at hb
        rcases hb with ⟨rfl, rfl⟩; exact Or.inr rfl
  | _ => simp at hb

/-- Exact vertex characterization inside `L1Bucket.int c`. -/
theorem fvL1_int_vert {φ : CNF ℕ} {σ : ℕ → Bool} {c : ℤ} {w : FwdVert}
    (hw : w.Valid φ) (hb : fvL1Bucket φ σ w = .int c) :
    fvY φ σ w = 0 ∨
    fvY φ σ w = 1 / 2 ∨
    (∃ i < φ.vars.length, c = (i : ℤ) + 1 ∧
      (fvY φ σ w = 1 / 2 + varScale φ.length i / 2 ∨
       fvY φ σ w = 1 / 2 + varScale φ.length i)) ∨
    (∃ i < φ.vars.length, c = (i : ℤ) + 1 - φ.length ∧
      fvY φ σ w = ((φ.length : ℝ) + 1 + ((φ.length + 3 : ℕ) : ℝ) * varScale φ.length i) / 2) ∨
    (∃ q : ℕ, 1 ≤ q ∧ q ≤ 2 * φ.length + 1 ∧ fvY φ σ w = (q : ℝ) / 2 ∧
      (frameSpan φ.vars.length φ.length : ℤ) - φ.length ≤ c ∧
      ∀ j, j < φ.length → c = (frameSpan φ.vars.length φ.length : ℤ) - j → q ≤ 2 * j + 2) ∨
    (fvY φ σ w = (φ.length : ℝ) + 1 / 2 ∧ c ≤ (φ.vars.length : ℤ) + 2) ∨
    (fvY φ σ w = (φ.length : ℝ) + 1 ∧ c ≤ (φ.vars.length : ℤ) + 1) ∨
    (∃ j k, w = .pathM1 j k ∧ j < φ.length ∧ k < 3 ∧ pathRole φ σ j k = 1 ∧
      c = (frameSpan φ.vars.length φ.length : ℤ) - j ∧
      fvY φ σ w = (j : ℝ) + 1 + pathT φ.vars.length φ.length j k / 2) := by
  have hK_eq : frameSpan φ.vars.length φ.length = φ.vars.length + φ.length + 2 := rfl
  cases w with
  | botLo r => exact Or.inl (by simp [fvY_eq_half_sub])
  | botHi r => exact Or.inr (Or.inl (by simp [fvY_eq_half_sub]))
  | clRungL j =>
      right; right; right; right; left
      rw [FwdVert.valid_clRungL_iff] at hw; simp only [fvL1Bucket, L1Bucket.int.injEq] at hb
      refine ⟨2 * j + 1, by omega, by omega, ?_, by omega, fun j' _ hc ↦ by omega⟩
      rw [fvY_eq_half_sub, fvCoord_clRungL]; push_cast; ring
  | clRungR j =>
      right; right; right; right; left
      rw [FwdVert.valid_clRungR_iff] at hw; simp only [fvL1Bucket, L1Bucket.int.injEq] at hb
      refine ⟨2 * j + 1, by omega, by omega, ?_, by omega, fun j' _ hc ↦ by omega⟩
      rw [fvY_eq_half_sub, fvCoord_clRungR]; push_cast; ring
  | clCenter j =>
      right; right; right; right; left
      rw [FwdVert.valid_clCenter_iff] at hw; simp only [fvL1Bucket, L1Bucket.int.injEq] at hb
      refine ⟨2 * j + 2, by omega, by omega, ?_, by omega, fun j' _ hc ↦ by omega⟩
      rw [fvY_eq_half_sub, fvCoord_clCenter]; push_cast; ring
  | clVert j =>
      right; right; right; right; left
      rw [FwdVert.valid_clVert_iff] at hw; simp only [fvL1Bucket, L1Bucket.int.injEq] at hb
      refine ⟨2 * j + 2, by omega, by omega, ?_, by omega, fun j' _ hc ↦ by omega⟩
      rw [fvY_eq_half_sub, fvCoord_clVert]; push_cast; ring
  | topLo r =>
      right; right; right; right; right; left
      rw [FwdVert.valid_topLo_iff] at hw; simp only [fvL1Bucket, L1Bucket.int.injEq] at hb
      exact ⟨by rw [fvY_eq_half_sub, fvCoord_topLo]; ring, by omega⟩
  | topHi r =>
      right; right; right; right; right; right; left
      rw [FwdVert.valid_topHi_iff] at hw; simp only [fvL1Bucket, L1Bucket.int.injEq] at hb
      exact ⟨by rw [fvY_eq_half_sub, fvCoord_topHi]; ring, by omega⟩
  | varL i h =>
      right; right; left; obtain ⟨hi, _⟩ := hw
      dsimp only [fvL1Bucket] at hb
      cases hval : varVal φ σ i <;> simp only [hval, ↓reduceIte, Bool.false_eq_true] at hb
      · by_cases hh0 : h = 0
        · subst hh0; simp only [↓reduceIte, L1Bucket.int.injEq] at hb
          exact ⟨i, hi, hb.symm, Or.inl (by
            simp only [fvY_eq_half_sub, fvCoord_varL, hval, ↓reduceIte, Bool.false_eq_true,
              Nat.cast_zero]; ring)⟩
        · simp [hh0] at hb
      · simp at hb
  | varR i h =>
      right; right; left; obtain ⟨hi, _⟩ := hw
      dsimp only [fvL1Bucket] at hb
      cases hval : varVal φ σ i <;> simp only [hval, ↓reduceIte, Bool.false_eq_true] at hb
      · simp at hb
      · by_cases hh0 : h = 0
        · subst hh0; simp only [↓reduceIte, L1Bucket.int.injEq] at hb
          exact ⟨i, hi, hb.symm, Or.inl (by
            simp only [fvY_eq_half_sub, fvCoord_varR, hval, ↓reduceIte, Nat.cast_zero]; ring)⟩
        · simp [hh0] at hb
  | varMid i h => simp [fvL1Bucket] at hb
  | varPos i h =>
      right; right; left; obtain ⟨hi, _⟩ := hw
      dsimp only [fvL1Bucket] at hb
      cases hval : varVal φ σ i <;> simp only [hval, ↓reduceIte, Bool.false_eq_true] at hb
      · simp at hb
      · by_cases hh0 : h = 0
        · subst hh0; simp only [↓reduceIte, L1Bucket.int.injEq] at hb
          exact ⟨i, hi, hb.symm, Or.inr (by
            simp only [fvY_eq_half_sub, fvCoord_varPos, hval, ↓reduceIte, Nat.cast_zero]; ring)⟩
        · simp [hh0] at hb
  | varNeg i h =>
      right; right; left; obtain ⟨hi, _⟩ := hw
      dsimp only [fvL1Bucket] at hb
      cases hval : varVal φ σ i <;> simp only [hval, ↓reduceIte, Bool.false_eq_true] at hb
      · by_cases hh0 : h = 0
        · subst hh0; simp only [↓reduceIte, L1Bucket.int.injEq] at hb
          exact ⟨i, hi, hb.symm, Or.inr (by
            simp only [fvY_eq_half_sub, fvCoord_varNeg, hval, ↓reduceIte, Bool.false_eq_true,
              Nat.cast_zero]; ring)⟩
        · simp [hh0] at hb
      · simp at hb
  | varApex i => simp [fvL1Bucket] at hb
  | connL i =>
      right; right; right; left; simp only [fvL1Bucket, L1Bucket.int.injEq] at hb
      exact ⟨i, hw, hb.symm, by rw [fvY_eq_half_sub, fvCoord_connL]; ring⟩
  | connR i => simp [fvL1Bucket] at hb
  | pathM1 j k =>
      right; right; right; right; right; right; right
      obtain ⟨hj, hk⟩ := hw
      rcases pathRole_cases φ σ j k with hr | hr | hr
      · simp [hr] at hb
      · simp only [fvL1Bucket_pathM1_role1 hr, L1Bucket.int.injEq] at hb
        exact ⟨j, k, rfl, hj, hk, hr, hb.symm,
          by rw [fvY_eq_half_sub, fvCoord_pathM1_role1 hr]; ring⟩
      · simp [hr] at hb
  | pathM2 j k =>
      exfalso; rcases pathRole_cases φ σ j k with hr | hr | hr
      · simp [hr] at hb
      · cases hrt : pathRight φ σ j k <;> simp [hr, hrt] at hb
      · cases hrt : pathRight φ σ j k <;> simp [hr, hrt] at hb

/-- Exact vertex characterization inside `L1Bucket.var i a`. -/
theorem fvL1_var_vert {φ : CNF ℕ} {σ : ℕ → Bool} {i a : ℕ} {w : FwdVert}
    (hw : w.Valid φ) (hb : fvL1Bucket φ σ w = .var i a) :
    (∃ b, fvVarAB φ σ i w = some (a, b)) ∨
    (a = φ.length + 3 ∧ w = .connR i) ∨
    (∃ j k, w = .pathM2 j k ∧ j < φ.length ∧ k < 3 ∧ pathRole φ σ j k = 1 ∧
      pathRight φ σ j k = true ∧ pathVar φ j k = i ∧ a = j + 1) ∨
    (∃ j k, w = .pathM2 j k ∧ j < φ.length ∧ k < 3 ∧ pathRole φ σ j k = 2 ∧
      pathRight φ σ j k = false ∧ pathVar φ j k = i ∧ a = j + 3) := by
  cases w with
  | varL i' h =>
      dsimp only [fvL1Bucket] at hb
      cases hval : varVal φ σ i' <;> simp only [hval, ↓reduceIte, Bool.false_eq_true] at hb
      · by_cases h0 : h = 0
        · simp [h0] at hb
        · simp only [h0, ↓reduceIte, L1Bucket.var.injEq] at hb
          rcases hb with ⟨rfl, rfl⟩; exact Or.inl ⟨h + 1, by simp [hval]⟩
      · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          L1Bucket.var.injEq] at hb
        rcases hb with ⟨rfl, rfl⟩; exact Or.inl ⟨h, by simp [hval]⟩
  | varR i' h =>
      dsimp only [fvL1Bucket] at hb
      cases hval : varVal φ σ i' <;> simp only [hval, ↓reduceIte, Bool.false_eq_true] at hb
      · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          L1Bucket.var.injEq] at hb
        rcases hb with ⟨rfl, rfl⟩; exact Or.inl ⟨h, by simp [hval]⟩
      · by_cases h0 : h = 0
        · simp [h0] at hb
        · simp only [h0, ↓reduceIte, L1Bucket.var.injEq] at hb
          rcases hb with ⟨rfl, rfl⟩; exact Or.inl ⟨h + 1, by simp [hval]⟩
  | varMid i' h =>
      simp only [fvL1Bucket, L1Bucket.var.injEq] at hb
      rcases hb with ⟨rfl, rfl⟩; exact Or.inl ⟨h + 1, by simp⟩
  | varPos i' h =>
      dsimp only [fvL1Bucket] at hb
      cases hval : varVal φ σ i' <;> simp only [hval, ↓reduceIte, Bool.false_eq_true] at hb
      · simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte,
          L1Bucket.var.injEq] at hb
        rcases hb with ⟨rfl, rfl⟩; exact Or.inl ⟨h, by simp [hval]⟩
      · by_cases h0 : h = 0
        · simp [h0] at hb
        · simp only [h0, ↓reduceIte, L1Bucket.var.injEq] at hb
          rcases hb with ⟨rfl, rfl⟩; exact Or.inl ⟨h + 2, by simp [hval]⟩
  | varNeg i' h =>
      dsimp only [fvL1Bucket] at hb
      cases hval : varVal φ σ i' <;> simp only [hval, ↓reduceIte, Bool.false_eq_true] at hb
      · by_cases h0 : h = 0
        · simp [h0] at hb
        · simp only [h0, ↓reduceIte, L1Bucket.var.injEq] at hb
          rcases hb with ⟨rfl, rfl⟩; exact Or.inl ⟨h + 2, by simp [hval]⟩
      · simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte,
          L1Bucket.var.injEq] at hb
        rcases hb with ⟨rfl, rfl⟩; exact Or.inl ⟨h, by simp [hval]⟩
  | varApex i' =>
      simp only [fvL1Bucket, L1Bucket.var.injEq] at hb
      rcases hb with ⟨rfl, rfl⟩; exact Or.inl ⟨φ.length + 3, by simp⟩
  | connR i' =>
      simp only [fvL1Bucket, L1Bucket.var.injEq] at hb
      rcases hb with ⟨rfl, rfl⟩; exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  | pathM1 j k =>
      exfalso; rcases pathRole_cases φ σ j k with hr | hr | hr <;> simp [hr] at hb
  | pathM2 j k =>
      obtain ⟨hj, hk⟩ := hw
      rcases pathRole_cases φ σ j k with hr | hr | hr
      · simp [hr] at hb
      · simp only [fvL1Bucket_pathM2_role1 hr] at hb
        cases hrt : pathRight φ σ j k
        · simp [hrt] at hb
        · simp only [hrt, ↓reduceIte, L1Bucket.var.injEq] at hb
          rcases hb with ⟨rfl, rfl⟩
          exact Or.inr (Or.inr (Or.inl ⟨j, k, rfl, hj, hk, hr, hrt, rfl, rfl⟩))
      · simp only [fvL1Bucket_pathM2_role2 hr] at hb
        cases hrt : pathRight φ σ j k
        · simp only [hrt, ↓reduceIte, Bool.false_eq_true, L1Bucket.var.injEq] at hb
          rcases hb with ⟨rfl, rfl⟩
          exact Or.inr (Or.inr (Or.inr ⟨j, k, rfl, hj, hk, hr, hrt, rfl, rfl⟩))
        · simp [hrt] at hb
  | _ => simp [fvL1Bucket] at hb

/-- Exact vertex characterization inside `L2Bucket.int c`. -/
theorem fvL2_int_vert {φ : CNF ℕ} {σ : ℕ → Bool} {c : ℤ} {w : FwdVert}
    (hw : w.Valid φ) (hb : fvL2Bucket φ σ w = .int c) :
    fvY φ σ w = 0 ∨
    (fvY φ σ w = 1 / 2 ∧ c ≤ (frameSpan φ.vars.length φ.length : ℤ) + 1) ∨
    (∃ i < φ.vars.length, c = (i : ℤ) + 2 ∧
      (fvY φ σ w = 1 / 2 + varScale φ.length i / 2 ∨
       fvY φ σ w = 1 / 2 + varScale φ.length i)) ∨
    (∃ i < φ.vars.length, c = (i : ℤ) + 2 + φ.length ∧
      fvY φ σ w = ((φ.length : ℝ) + 1 + ((φ.length + 3 : ℕ) : ℝ) * varScale φ.length i) / 2) ∨
    (∃ q : ℕ, 1 ≤ q ∧ q ≤ 2 * φ.length + 1 ∧ fvY φ σ w = (q : ℝ) / 2 ∧
      (frameSpan φ.vars.length φ.length : ℤ) + 1 ≤ c ∧
      ∀ j, j < φ.length → c = (frameSpan φ.vars.length φ.length : ℤ) + 2 + j → 2 * j + 2 ≤ q) ∨
    fvY φ σ w = (φ.length : ℝ) + 1 / 2 ∨
    fvY φ σ w = (φ.length : ℝ) + 1 ∨
    (∃ j k, w = .pathM1 j k ∧ j < φ.length ∧ k < 3 ∧ pathRole φ σ j k = 2 ∧
      c = (frameSpan φ.vars.length φ.length : ℤ) + 2 + j ∧
      fvY φ σ w = (j : ℝ) + 1 - pathT φ.vars.length φ.length j k / 2) := by
  have hK_eq : frameSpan φ.vars.length φ.length = φ.vars.length + φ.length + 2 := rfl
  cases w with
  | botLo r => exact Or.inl (by simp [fvY_eq_half_sub])
  | botHi r =>
      right; left; rw [FwdVert.valid_botHi_iff] at hw
      simp only [fvL2Bucket, L2Bucket.int.injEq] at hb
      exact ⟨by simp [fvY_eq_half_sub], by omega⟩
  | clRungL j =>
      right; right; right; right; left
      rw [FwdVert.valid_clRungL_iff] at hw; simp only [fvL2Bucket, L2Bucket.int.injEq] at hb
      refine ⟨2 * j + 1, by omega, by omega, ?_, by omega, fun j' _ hc ↦ by omega⟩
      rw [fvY_eq_half_sub, fvCoord_clRungL]; push_cast; ring
  | clRungR j =>
      right; right; right; right; left
      rw [FwdVert.valid_clRungR_iff] at hw; simp only [fvL2Bucket, L2Bucket.int.injEq] at hb
      refine ⟨2 * j + 1, by omega, by omega, ?_, by omega, fun j' _ hc ↦ by omega⟩
      rw [fvY_eq_half_sub, fvCoord_clRungR]; push_cast; ring
  | clCenter j =>
      right; right; right; right; left
      rw [FwdVert.valid_clCenter_iff] at hw; simp only [fvL2Bucket, L2Bucket.int.injEq] at hb
      refine ⟨2 * j + 2, by omega, by omega, ?_, by omega, fun j' _ hc ↦ by omega⟩
      rw [fvY_eq_half_sub, fvCoord_clCenter]; push_cast; ring
  | clVert j =>
      right; right; right; right; left
      rw [FwdVert.valid_clVert_iff] at hw; simp only [fvL2Bucket, L2Bucket.int.injEq] at hb
      refine ⟨2 * j + 2, by omega, by omega, ?_, by omega, fun j' _ hc ↦ by omega⟩
      rw [fvY_eq_half_sub, fvCoord_clVert]; push_cast; ring
  | topLo r =>
      right; right; right; right; right; left; rw [fvY_eq_half_sub, fvCoord_topLo]; ring
  | topHi r =>
      right; right; right; right; right; right; left; rw [fvY_eq_half_sub, fvCoord_topHi]; ring
  | varL i h =>
      right; right; left; obtain ⟨hi, _⟩ := hw
      dsimp only [fvL2Bucket] at hb
      cases hval : varVal φ σ i <;> simp only [hval, ↓reduceIte, Bool.false_eq_true] at hb
      · simp at hb
      · by_cases hh0 : h = 0
        · subst hh0; simp only [↓reduceIte, L2Bucket.int.injEq] at hb
          exact ⟨i, hi, hb.symm, Or.inl (by
            simp only [fvY_eq_half_sub, fvCoord_varL, hval, ↓reduceIte, Nat.cast_zero]; ring)⟩
        · simp [hh0] at hb
  | varR i h =>
      right; right; left; obtain ⟨hi, _⟩ := hw
      dsimp only [fvL2Bucket] at hb
      cases hval : varVal φ σ i <;> simp only [hval, ↓reduceIte, Bool.false_eq_true] at hb
      · by_cases hh0 : h = 0
        · subst hh0; simp only [↓reduceIte, L2Bucket.int.injEq] at hb
          exact ⟨i, hi, hb.symm, Or.inl (by
            simp only [fvY_eq_half_sub, fvCoord_varR, hval, ↓reduceIte, Bool.false_eq_true,
              Nat.cast_zero]; ring)⟩
        · simp [hh0] at hb
      · simp at hb
  | varMid i h => simp [fvL2Bucket] at hb
  | varPos i h =>
      right; right; left; obtain ⟨hi, _⟩ := hw
      dsimp only [fvL2Bucket] at hb
      cases hval : varVal φ σ i <;> simp only [hval, ↓reduceIte, Bool.false_eq_true] at hb
      · by_cases hh0 : h = 0
        · subst hh0; simp only [↓reduceIte, L2Bucket.int.injEq] at hb
          exact ⟨i, hi, hb.symm, Or.inr (by
            simp only [fvY_eq_half_sub, fvCoord_varPos, hval, ↓reduceIte, Bool.false_eq_true,
              Nat.cast_zero]; ring)⟩
        · simp [hh0] at hb
      · simp at hb
  | varNeg i h =>
      right; right; left; obtain ⟨hi, _⟩ := hw
      dsimp only [fvL2Bucket] at hb
      cases hval : varVal φ σ i <;> simp only [hval, ↓reduceIte, Bool.false_eq_true] at hb
      · simp at hb
      · by_cases hh0 : h = 0
        · subst hh0; simp only [↓reduceIte, L2Bucket.int.injEq] at hb
          exact ⟨i, hi, hb.symm, Or.inr (by
            simp only [fvY_eq_half_sub, fvCoord_varNeg, hval, ↓reduceIte, Nat.cast_zero]; ring)⟩
        · simp [hh0] at hb
  | varApex i => simp [fvL2Bucket] at hb
  | connL i => simp [fvL2Bucket] at hb
  | connR i =>
      right; right; right; left; simp only [fvL2Bucket, L2Bucket.int.injEq] at hb
      exact ⟨i, hw, hb.symm, by rw [fvY_eq_half_sub, fvCoord_connR]; ring⟩
  | pathM1 j k =>
      right; right; right; right; right; right; right
      obtain ⟨hj, hk⟩ := hw
      rcases pathRole_cases φ σ j k with hr | hr | hr
      · simp [hr] at hb
      · simp [hr] at hb
      · simp only [fvL2Bucket_pathM1_role2 hr, L2Bucket.int.injEq] at hb
        exact ⟨j, k, rfl, hj, hk, hr, hb.symm,
          by rw [fvY_eq_half_sub, fvCoord_pathM1_role2 hr]; ring⟩
  | pathM2 j k =>
      exfalso; rcases pathRole_cases φ σ j k with hr | hr | hr
      · simp [hr] at hb
      · cases hrt : pathRight φ σ j k <;> simp [hr, hrt] at hb
      · cases hrt : pathRight φ σ j k <;> simp [hr, hrt] at hb

/-- Exact vertex characterization inside `L2Bucket.var i b`. -/
theorem fvL2_var_vert {φ : CNF ℕ} {σ : ℕ → Bool} {i b : ℕ} {w : FwdVert}
    (hw : w.Valid φ) (hb : fvL2Bucket φ σ w = .var i b) :
    (∃ a, fvVarAB φ σ i w = some (a, b)) ∨
    (b = φ.length + 3 ∧ w = .connL i) ∨
    (∃ j k, w = .pathM2 j k ∧ j < φ.length ∧ k < 3 ∧ pathRole φ σ j k = 1 ∧
      pathRight φ σ j k = false ∧ pathVar φ j k = i ∧ b = j + 1) ∨
    (∃ j k, w = .pathM2 j k ∧ j < φ.length ∧ k < 3 ∧ pathRole φ σ j k = 2 ∧
      pathRight φ σ j k = true ∧ pathVar φ j k = i ∧ b = j + 3) := by
  cases w with
  | varL i' h =>
      dsimp only [fvL2Bucket] at hb
      cases hval : varVal φ σ i' <;> simp only [hval, ↓reduceIte, Bool.false_eq_true] at hb
      · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          L2Bucket.var.injEq] at hb
        rcases hb with ⟨rfl, rfl⟩; exact Or.inl ⟨h, by simp [hval]⟩
      · by_cases h0 : h = 0
        · simp [h0] at hb
        · simp only [h0, ↓reduceIte, L2Bucket.var.injEq] at hb
          rcases hb with ⟨rfl, rfl⟩; exact Or.inl ⟨h + 1, by simp [hval]⟩
  | varR i' h =>
      dsimp only [fvL2Bucket] at hb
      cases hval : varVal φ σ i' <;> simp only [hval, ↓reduceIte, Bool.false_eq_true] at hb
      · by_cases h0 : h = 0
        · simp [h0] at hb
        · simp only [h0, ↓reduceIte, L2Bucket.var.injEq] at hb
          rcases hb with ⟨rfl, rfl⟩; exact Or.inl ⟨h + 1, by simp [hval]⟩
      · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          L2Bucket.var.injEq] at hb
        rcases hb with ⟨rfl, rfl⟩; exact Or.inl ⟨h, by simp [hval]⟩
  | varMid i' h =>
      simp only [fvL2Bucket, L2Bucket.var.injEq] at hb
      rcases hb with ⟨rfl, rfl⟩; exact Or.inl ⟨h + 1, by simp⟩
  | varPos i' h =>
      dsimp only [fvL2Bucket] at hb
      cases hval : varVal φ σ i' <;> simp only [hval, ↓reduceIte, Bool.false_eq_true] at hb
      · by_cases h0 : h = 0
        · simp [h0] at hb
        · simp only [h0, ↓reduceIte, L2Bucket.var.injEq] at hb
          rcases hb with ⟨rfl, rfl⟩; exact Or.inl ⟨h + 2, by simp [hval]⟩
      · simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte,
          L2Bucket.var.injEq] at hb
        rcases hb with ⟨rfl, rfl⟩; exact Or.inl ⟨h, by simp [hval]⟩
  | varNeg i' h =>
      dsimp only [fvL2Bucket] at hb
      cases hval : varVal φ σ i' <;> simp only [hval, ↓reduceIte, Bool.false_eq_true] at hb
      · simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte,
          L2Bucket.var.injEq] at hb
        rcases hb with ⟨rfl, rfl⟩; exact Or.inl ⟨h, by simp [hval]⟩
      · by_cases h0 : h = 0
        · simp [h0] at hb
        · simp only [h0, ↓reduceIte, L2Bucket.var.injEq] at hb
          rcases hb with ⟨rfl, rfl⟩; exact Or.inl ⟨h + 2, by simp [hval]⟩
  | varApex i' =>
      simp only [fvL2Bucket, L2Bucket.var.injEq] at hb
      rcases hb with ⟨rfl, rfl⟩; exact Or.inl ⟨φ.length + 3, by simp⟩
  | connL i' =>
      simp only [fvL2Bucket, L2Bucket.var.injEq] at hb
      rcases hb with ⟨rfl, rfl⟩; exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  | pathM1 j k =>
      exfalso; rcases pathRole_cases φ σ j k with hr | hr | hr <;> simp [hr] at hb
  | pathM2 j k =>
      obtain ⟨hj, hk⟩ := hw
      rcases pathRole_cases φ σ j k with hr | hr | hr
      · simp [hr] at hb
      · simp only [fvL2Bucket_pathM2_role1 hr] at hb
        cases hrt : pathRight φ σ j k
        · simp only [hrt, ↓reduceIte, Bool.false_eq_true, L2Bucket.var.injEq] at hb
          rcases hb with ⟨rfl, rfl⟩
          exact Or.inr (Or.inr (Or.inl ⟨j, k, rfl, hj, hk, hr, hrt, rfl, rfl⟩))
        · simp [hrt] at hb
      · simp only [fvL2Bucket_pathM2_role2 hr] at hb
        cases hrt : pathRight φ σ j k
        · simp [hrt] at hb
        · simp only [hrt, ↓reduceIte, L2Bucket.var.injEq] at hb
          rcases hb with ⟨rfl, rfl⟩
          exact Or.inr (Or.inr (Or.inr ⟨j, k, rfl, hj, hk, hr, hrt, rfl, rfl⟩))
  | _ => simp [fvL2Bucket] at hb

/-- Exact 2-vertex characterization inside `L2Bucket.star j k`. -/
theorem fvL2_star_vert {φ : CNF ℕ} {σ : ℕ → Bool} {j k : ℕ} {w : FwdVert}
    (hb : fvL2Bucket φ σ w = .star j k) : w = .pathM1 j k ∨ w = .pathM2 j k := by
  cases w with
  | varL i h | varR i h | varPos i h | varNeg i h =>
      exfalso; simp only [fvL2Bucket] at hb; split_ifs at hb
  | pathM1 j' k' =>
      rcases pathRole_cases φ σ j' k' with hr | hr | hr
      · simp only [fvL2Bucket_pathM1_role0 hr, L2Bucket.star.injEq] at hb
        rcases hb with ⟨rfl, rfl⟩; exact Or.inl rfl
      · simp [hr] at hb
      · simp [hr] at hb
  | pathM2 j' k' =>
      rcases pathRole_cases φ σ j' k' with hr | hr | hr
      · simp only [fvL2Bucket_pathM2_role0 hr, L2Bucket.star.injEq] at hb
        rcases hb with ⟨rfl, rfl⟩; exact Or.inr rfl
      · simp only [fvL2Bucket_pathM2_role1 hr] at hb; split_ifs at hb
      · simp only [fvL2Bucket_pathM2_role2 hr] at hb; split_ifs at hb
  | _ => simp [fvL2Bucket] at hb

end LineBuckets

end Papers.arxiv_1908_06504
