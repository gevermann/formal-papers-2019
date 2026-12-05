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

public import Papers.arxiv_1908_06504.HardnessForwardEdges

/-!
# Forward Direction of the NP-Hardness Reduction for `TAR ≥ 60°`

Proves completeness of the polynomial-time reduction `tarGraphCore` (Section 3 and Appendix E of
`arXiv:1908.06504`): if an exact 3-SAT formula `φ` with three distinct variables per clause is
nonempty and satisfiable, then `tarGraphCore φ` admits a straight-line drawing with
`totalAngularResolution ≥ π / 3`.

## Main results

- `tarGraphCore_complete`: `φ.IsExactThreeDistinct → φ ≠ [] → φ.Satisfiable →
  tarGraphCore φ ∈ HasTARGeSixty`.
-/

public section

namespace Papers.arxiv_1908_06504

open Function
open Cslib.Complexity Cslib.Logic.PL

section ForwardCompleteness

/-! ### Verification of `(P3)` (no vertex on open segment) for all 3 axes -/

private theorem no_vert_H {φ : CNF ℕ} {σ : ℕ → Bool}
    (hvalid : φ.IsExactThreeDistinct) (hne : φ ≠ [])
    {u v w : FwdVert} (hu : u.Valid φ) (hw : w.Valid φ)
    (hH : HorizSpec φ σ u v) (hyw : fvY φ σ w = fvY φ σ u) :
    ¬ (min (fvCoord φ σ u).1 (fvCoord φ σ v).1 < (fvCoord φ σ w).1 ∧
       (fvCoord φ σ w).1 < max (fvCoord φ σ u).1 (fvCoord φ σ v).1) := by
  rintro ⟨hlt1, hlt2⟩
  obtain ⟨_, hbody⟩ := hH
  have hbw : fvYBucket φ σ w = fvYBucket φ σ u := fvYBucket_eq_of_fvY_eq hvalid hne hw hu hyw
  rcases hbody with ⟨q, c, hbu, hyu, hmin, hmax, hcle, _⟩ |
    ⟨j, k, hj, hk, hr, hbu, hyu, hmin, hmax⟩ |
    ⟨i, a, hi, hbu, hmin, hmax, _⟩ |
    ⟨i, j, k, hi, hj, hk, hr, hp, hbu, hyu, hmin, hmax⟩ |
    ⟨b, hbu, _, htwo⟩
  · rcases fvY_frame_vert hw hne (hbw.trans hbu) with ⟨⟨cw, hcw, _⟩, _⟩ | ⟨_, _, _, _, _, _, _, hgt⟩
    · rw [hmin, hcw] at hlt1; rw [hmax, hcw] at hlt2
      have h1 : c < cw := by exact_mod_cast hlt1
      have h2 : cw < c + 1 := by
        exact_mod_cast (show (cw : ℝ) < ((c + 1 : ℤ) : ℝ) by push_cast; linarith)
      omega
    · have hcr : (c : ℝ) + 1 ≤ (frameSpan φ.vars.length φ.length : ℝ) := by exact_mod_cast hcle
      linarith
  · rcases fvY_frame_vert hw hne (hbw.trans hbu) with ⟨_, hle⟩ |
      ⟨j', k', rfl, hj', hk', hr', hy', _⟩
    · have := hle j hj (hyw.trans hyu); linarith
    · have hj_eq : j' = j := by exact_mod_cast (by linarith : (j' : ℝ) = (j : ℝ))
      subst hj_eq
      have hk_eq : k' = k := pathRole_inj hk' hk (hr'.trans hr.symm)
      subst hk_eq
      have : (fvCoord φ σ (.pathM1 j' k')).1 =
          (frameSpan φ.vars.length φ.length : ℝ) - (j' : ℝ) +
            pathT φ.vars.length φ.length j' k' := by rw [fvCoord_pathM1_role0 hr]
      linarith
  · have hs := varScale_pos φ.length i
    rcases fvY_var_vert hvalid hw (hbw.trans hbu) with ⟨aw, _, hab, _, _, _, _⟩ |
      ⟨_, _, _, _, _, _, _, _, hgt⟩
    · have hcw := fvCoord_of_fvVarAB hab
      rw [hcw, hmin] at hlt1; rw [hcw, hmax] at hlt2
      have h1 : (a : ℝ) < (aw : ℝ) := by nlinarith only [hlt2, hs]
      have h2 : (aw : ℝ) < (a : ℝ) + 1 := by nlinarith only [hlt1, hs]
      have h1n : a < aw := by exact_mod_cast h1
      have h2n : aw < a + 1 := by
        exact_mod_cast (show (aw : ℝ) < ((a + 1 : ℕ) : ℝ) by push_cast; linarith)
      omega
    · nlinarith only [hlt2, hmax, hgt, hs, Nat.cast_nonneg (α := ℝ) a]
  · have hs := varScale_pos φ.length i
    rcases fvY_var_vert hvalid hw (hbw.trans hbu) with ⟨aw, bw, hab, _, _, _, hba⟩ |
      ⟨j', k', rfl, hj', hk', hr', hp', hy', _⟩
    · have hcw := fvCoord_of_fvVarAB hab
      have hyw' : fvY φ σ w = 1 / 2 + ((aw : ℝ) + (bw : ℝ)) * varScale φ.length i / 2 := by
        rw [fvY_eq_half_sub, hcw]; ring
      have hsum : ((aw : ℝ) + (bw : ℝ)) * varScale φ.length i =
          (2 * (j : ℝ) + 4) * varScale φ.length i := by linarith
      have hab_n : aw + bw = 2 * j + 4 := by
        exact_mod_cast (by push_cast; linarith only [mul_right_cancel₀ hs.ne' hsum] :
          ((aw + bw : ℕ) : ℝ) = ((2 * j + 4 : ℕ) : ℝ))
      have haw_ge : (j : ℝ) + 1 ≤ (aw : ℝ) := by exact_mod_cast (show j + 1 ≤ aw by omega)
      rw [hcw, hmin] at hlt1; nlinarith only [hlt1, haw_ge, hs]
    · have hmul : ((j' : ℝ) + 2) * varScale φ.length i = ((j : ℝ) + 2) * varScale φ.length i := by
        linarith
      have hj_eq : j' = j := by
        exact_mod_cast (by linarith [mul_right_cancel₀ hs.ne' hmul] : (j' : ℝ) = (j : ℝ))
      subst hj_eq
      have hk_eq : k' = k := pathRole_inj hk' hk (hr'.trans hr.symm)
      subst hk_eq; linarith
  · rcases htwo w hw (hbw.trans hbu) with rfl | rfl
    · rcases le_total (fvCoord φ σ w).1 (fvCoord φ σ v).1 with h | h
      · rw [min_eq_left h] at hlt1; exact lt_irrefl _ hlt1
      · rw [max_eq_left h] at hlt2; exact lt_irrefl _ hlt2
    · rcases le_total (fvCoord φ σ u).1 (fvCoord φ σ w).1 with h | h
      · rw [max_eq_right h] at hlt2; exact lt_irrefl _ hlt2
      · rw [min_eq_right h] at hlt1; exact lt_irrefl _ hlt1

private theorem no_vert_L1 {φ : CNF ℕ} {σ : ℕ → Bool}
    (hvalid : φ.IsExactThreeDistinct) (hne : φ ≠ [])
    {u v w : FwdVert} (hu : u.Valid φ) (hw : w.Valid φ)
    (hL1 : L1Spec φ σ u v) (hl1w : (fvCoord φ σ w).1 = (fvCoord φ σ u).1) :
    ¬ (min (fvY φ σ u) (fvY φ σ v) < fvY φ σ w ∧
       fvY φ σ w < max (fvY φ σ u) (fvY φ σ v)) := by
  rintro ⟨hlt1, hlt2⟩
  obtain ⟨_, hbody⟩ := hL1
  have hm_pos : 0 < φ.length := List.length_pos_of_ne_nil hne
  have hm1 : (1 : ℝ) ≤ (φ.length : ℝ) := by exact_mod_cast hm_pos
  have hK_eq : frameSpan φ.vars.length φ.length = φ.vars.length + φ.length + 2 := rfl
  have hsep : ∀ hb, fvL1Bucket φ σ u = hb → hb ≠ .other → fvL1Bucket φ σ w = hb := by
    intro hb hbu hne'
    exact (fvL1Bucket_eq_of_fvL1_eq hvalid hne hu hw hl1w.symm (hbu ▸ hne')).symm.trans hbu
  rcases hbody with ⟨c, q, hbu, hmin, hmax, hq_cases⟩ |
    ⟨i, st, hi, hbu, hst⟩ | ⟨i, hi, hbu, hmin, hmax⟩ |
    ⟨j, k, hj, hk, hr, hbu, hmin, hmax⟩ |
    ⟨i, a, b, hi, ha1, ha2, hab1, hab2, hb2, hbu, hmin, hmax⟩ |
    ⟨i, hi, hbu, hmin, hmax⟩ |
    ⟨i, j, k, hi, hj, hk, hr, hrt, hp, hbu, hmin, hmax⟩ |
    ⟨i, j, k, hi, hj, hk, hr, hrt, hp, hbu, hmin, hmax⟩
  · have hbw := hsep _ hbu (by simp)
    have hv := fvL1_int_vert hw hbw
    rcases hq_cases with rfl | ⟨rfl, hc_le⟩ | ⟨hq1, hq2, hc_ge, hq_cl⟩
    · rcases hv with hy | hy | ⟨i, _, _, hy | hy⟩ | ⟨i, _, _, hy⟩ | ⟨q', hq'1, _, hy, _⟩ |
        ⟨hy, _⟩ | ⟨hy, _⟩ | ⟨j, k, _, _, _, _, _, hy⟩
      · linarith only [hlt1, hmin, hy]
      · linarith only [hlt2, hmax, hy]
      · have := varScale_pos φ.length i; linarith only [hlt2, hmax, hy, this]
      · have := varScale_pos φ.length i; linarith only [hlt2, hmax, hy, this]
      · have hpos : (0 : ℝ) < ((φ.length + 3 : ℕ) : ℝ) * varScale φ.length i :=
          mul_pos (by positivity) (varScale_pos φ.length i)
        linarith only [hlt2, hmax, hy, hm1, hpos]
      · have : (1 : ℝ) ≤ (q' : ℝ) := by exact_mod_cast hq'1
        linarith only [hlt2, hmax, hy, this]
      · linarith only [hlt2, hmax, hy, hm1]
      · linarith only [hlt2, hmax, hy, hm1]
      · have ht := pathT_ge_macro φ.vars.length φ.length j k
        linarith only [hlt2, hmax, hy, ht, Nat.cast_nonneg (α := ℝ) j,
          Nat.cast_nonneg (α := ℝ) (frameSpan φ.vars.length φ.length),
          Nat.cast_nonneg (α := ℝ) φ.length]
    · rcases hv with hy | hy | ⟨i, _, _, hy | hy⟩ | ⟨i, _, _, hy⟩ | ⟨q', _, _, _, hc', _⟩ |
        ⟨hy, _⟩ | ⟨hy, _⟩ | ⟨j, _, _, hj, _, _, hc', _⟩
      · push_cast at hmin; linarith only [hlt1, hmin, hy, hm1]
      · push_cast at hmin; linarith only [hlt1, hmin, hy, hm1]
      · have hsb := varScale_mul_bound φ.length i
        have hm3 : (3 : ℝ) ≤ ((φ.length + 3 : ℕ) : ℝ) := by
          exact_mod_cast (show 3 ≤ φ.length + 3 by omega)
        have hs_lt : varScale φ.length i < 1 / 4 := by
          nlinarith only [hsb, hm3, varScale_pos φ.length i]
        push_cast at hmin; linarith only [hlt1, hmin, hy, hm1, hs_lt]
      · have hsb := varScale_mul_bound φ.length i
        have hm3 : (3 : ℝ) ≤ ((φ.length + 3 : ℕ) : ℝ) := by
          exact_mod_cast (show 3 ≤ φ.length + 3 by omega)
        have hs_lt : varScale φ.length i < 1 / 4 := by
          nlinarith only [hsb, hm3, varScale_pos φ.length i]
        push_cast at hmin; linarith only [hlt1, hmin, hy, hm1, hs_lt]
      · have hsb := varScale_mul_bound φ.length i
        push_cast at hmin; linarith only [hlt1, hmin, hy, hsb, hm1]
      · omega
      · push_cast at hmin; linarith only [hlt1, hmin, hy]
      · push_cast at hmax; linarith only [hlt2, hmax, hy]
      · omega
    · rcases hv with hy | hy | ⟨i, hi', hc', _⟩ | ⟨i, hi', hc', _⟩ | ⟨q', _, _, hy, _⟩ |
        ⟨hy, _⟩ | ⟨_, hc'⟩ | ⟨j, k, _, hj, _, _, hc', hy⟩
      · have hq1_r : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
        linarith only [hlt1, hmin, hy, hq1_r]
      · have hq1_r : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
        linarith only [hlt1, hmin, hy, hq1_r]
      · omega
      · omega
      · have h1 : q < q' := by exact_mod_cast (by linarith : (q : ℝ) < (q' : ℝ))
        have h2 : q' < q + 1 := by
          exact_mod_cast (by push_cast; linarith : (q' : ℝ) < ((q + 1 : ℕ) : ℝ))
        omega
      · have hq2_r : (q : ℝ) + 1 ≤ 2 * (φ.length : ℝ) + 1 := by exact_mod_cast hq2
        linarith only [hlt2, hmax, hy, hq2_r]
      · omega
      · have hqle := hq_cl j hj hc'
        have hqr : (q : ℝ) + 1 ≤ 2 * (j : ℝ) + 2 := by exact_mod_cast hqle
        have ht := pathT_ge_macro φ.vars.length φ.length j k
        linarith only [hlt2, hmax, hy, hqr, ht,
          Nat.cast_nonneg (α := ℝ) (frameSpan φ.vars.length φ.length),
          Nat.cast_nonneg (α := ℝ) φ.length]
  · have hbw := hsep _ hbu (by simp)
    have hs := varScale_pos φ.length i; have hsb := varScale_mul_bound φ.length i
    have hm3 : (3 : ℝ) ≤ ((φ.length + 3 : ℕ) : ℝ) := by
      exact_mod_cast (show 3 ≤ φ.length + 3 by omega)
    have hs_lt : varScale φ.length i < 1 / 4 := by nlinarith only [hsb, hm3, hs]
    rcases fvL1_int_vert hw hbw with hy | hy | ⟨i', _, hc', hy | hy⟩ | ⟨i', _, _, hy⟩ |
      ⟨_, _, _, _, hc', _⟩ | ⟨hy, _⟩ | ⟨hy, _⟩ | ⟨j, _, _, hj, _, _, hc', _⟩
    · cases st <;> simp only [↓reduceIte, Bool.false_eq_true] at hst <;>
        linarith only [hlt1, hst.1, hy, hs]
    · cases st <;> simp only [↓reduceIte, Bool.false_eq_true] at hst <;>
        linarith only [hlt1, hst.1, hy, hs]
    · have : i' = i := by omega
      subst this; cases st <;> simp only [↓reduceIte, Bool.false_eq_true] at hst <;>
        linarith only [hlt1, hlt2, hst.1, hst.2, hy, hs]
    · have : i' = i := by omega
      subst this; cases st <;> simp only [↓reduceIte, Bool.false_eq_true] at hst <;>
        linarith only [hlt1, hlt2, hst.1, hst.2, hy, hs]
    · have hpos : (0 : ℝ) < ((φ.length + 3 : ℕ) : ℝ) * varScale φ.length i' :=
        mul_pos (by positivity) (varScale_pos φ.length i')
      cases st <;> simp only [↓reduceIte, Bool.false_eq_true] at hst <;>
        linarith only [hlt2, hst.2, hy, hm1, hs_lt, hpos]
    · omega
    · cases st <;> simp only [↓reduceIte, Bool.false_eq_true] at hst <;>
        linarith only [hlt2, hst.2, hy, hm1, hs_lt]
    · cases st <;> simp only [↓reduceIte, Bool.false_eq_true] at hst <;>
        linarith only [hlt2, hst.2, hy, hm1, hs_lt]
    · omega
  · have hbw := hsep _ hbu (by simp)
    have hs := varScale_pos φ.length i; have hsb := varScale_mul_bound φ.length i
    have hm3 : (3 : ℝ) ≤ ((φ.length + 3 : ℕ) : ℝ) := by
      exact_mod_cast (show 3 ≤ φ.length + 3 by omega)
    have hpos : (0 : ℝ) < ((φ.length + 3 : ℕ) : ℝ) * varScale φ.length i :=
      mul_pos (by positivity) hs
    rcases fvL1_int_vert hw hbw with hy | hy | ⟨i', _, _, hy | hy⟩ | ⟨i', _, hc', hy⟩ |
      ⟨_, _, _, _, hc', _⟩ | ⟨hy, _⟩ | ⟨hy, _⟩ | ⟨j, _, _, hj, _, _, hc', _⟩
    · linarith only [hlt1, hmin, hy, hm1, hpos]
    · linarith only [hlt1, hmin, hy, hm1, hpos]
    · have hs'_lt : varScale φ.length i' < 1 / 4 := by
        nlinarith only [varScale_mul_bound φ.length i', hm3, varScale_pos φ.length i']
      linarith only [hlt1, hmin, hy, hm1, hpos, hs'_lt]
    · have hs'_lt : varScale φ.length i' < 1 / 4 := by
        nlinarith only [varScale_mul_bound φ.length i', hm3, varScale_pos φ.length i']
      linarith only [hlt1, hmin, hy, hm1, hpos, hs'_lt]
    · have : i' = i := by omega
      subst this; linarith only [hlt1, hmin, hy]
    · omega
    · linarith only [hlt2, hmax, hy]
    · linarith only [hlt2, hmax, hy]
    · omega
  · have hbw := hsep _ hbu (by simp)
    rcases fvL1_int_vert hw hbw with hy | hy | ⟨_, hi', hc', _⟩ | ⟨_, hi', hc', _⟩ |
      ⟨q', _, _, hy, _, hq'⟩ | ⟨_, hc'⟩ | ⟨_, hc'⟩ | ⟨j', k', rfl, hj', hk', hr', hc', hy⟩
    · linarith only [hlt1, hmin, hy, Nat.cast_nonneg (α := ℝ) j]
    · linarith only [hlt1, hmin, hy, Nat.cast_nonneg (α := ℝ) j]
    · omega
    · omega
    · have : (q' : ℝ) ≤ 2 * (j : ℝ) + 2 := by exact_mod_cast hq' j hj rfl
      linarith only [hlt1, hmin, hy, this]
    · omega
    · omega
    · have hj_eq : j' = j := by omega
      subst hj_eq
      have hk_eq : k' = k := pathRole_inj hk' hk (hr'.trans hr.symm)
      subst hk_eq; linarith only [hlt2, hmax, hy]
  · have hbw := hsep _ hbu (by simp)
    have hs := varScale_pos φ.length i; have hsb := varScale_mul_bound φ.length i
    rcases fvL1_var_vert hw hbw with ⟨bw, hab⟩ | ⟨ha_top, rfl⟩ |
      ⟨j', k', rfl, hj', _, hr', hrt', _, ha'⟩ | ⟨j', k', rfl, hj', _, hr', hrt', _, ha'⟩
    · have hyw : fvY φ σ w = 1 / 2 + ((a : ℝ) + (bw : ℝ)) * varScale φ.length i / 2 := by
        rw [fvY_eq_half_sub, fvCoord_of_fvVarAB hab]; ring
      rw [hyw, hmin] at hlt1; rw [hyw, hmax] at hlt2
      have h1 : b < bw := by exact_mod_cast (by nlinarith only [hlt1, hs] : (b : ℝ) < (bw : ℝ))
      have h2 : bw < b + 1 := by
        exact_mod_cast (by push_cast; nlinarith only [hlt2, hs] : (bw : ℝ) < ((b + 1 : ℕ) : ℝ))
      omega
    · have hyw : fvY φ σ (.connR i) =
          ((φ.length : ℝ) + 1 + ((φ.length + 3 : ℕ) : ℝ) * varScale φ.length i) / 2 := by
        rw [fvY_eq_half_sub, fvCoord_connR]; ring
      have hsum : (a : ℝ) + (b : ℝ) + 1 ≤ 2 * ((φ.length + 3 : ℕ) : ℝ) := by
        have : a + b + 1 ≤ 2 * (φ.length + 3) := by omega
        exact_mod_cast this
      have hle : ((a : ℝ) + (b : ℝ) + 1) * varScale φ.length i < 1 / 2 := by
        nlinarith only [hsum, hs, hsb]
      have hpos : (0 : ℝ) < ((φ.length + 3 : ℕ) : ℝ) * varScale φ.length i :=
        mul_pos (by positivity) hs
      linarith only [hlt2, hmax, hyw, hle, hm1, hpos]
    · have hyw : fvY φ σ (.pathM2 j' k') =
          (j' : ℝ) + 1 + pathT φ.vars.length φ.length j' k' / 2 := by
        rw [fvY_eq_half_sub, fvCoord_pathM2_role1 hr']; simp only [hrt', ↓reduceIte]; ring
      have hsum : (a : ℝ) + (b : ℝ) + 1 ≤ 2 * ((φ.length + 3 : ℕ) : ℝ) := by
        have : a + b + 1 ≤ 2 * (φ.length + 3) := by omega
        exact_mod_cast this
      have hle : ((a : ℝ) + (b : ℝ) + 1) * varScale φ.length i < 1 / 2 := by
        nlinarith only [hsum, hs, hsb]
      have ht := pathT_ge_macro φ.vars.length φ.length j' k'
      linarith only [hlt2, hmax, hyw, ht, hle, Nat.cast_nonneg (α := ℝ) j',
        Nat.cast_nonneg (α := ℝ) (frameSpan φ.vars.length φ.length),
        Nat.cast_nonneg (α := ℝ) φ.length]
    · have hyw : fvY φ σ (.pathM2 j' k') =
          (j' : ℝ) + 1 - pathT φ.vars.length φ.length j' k' / 2 := by
        rw [fvY_eq_half_sub, fvCoord_pathM2_role2 hr']
        simp only [hrt', ↓reduceIte, Bool.false_eq_true]; ring
      have hj'_r : (j' : ℝ) < (φ.length : ℝ) := by exact_mod_cast hj'
      have ht := pathT_ge_macro φ.vars.length φ.length j' k'
      have hnn : 0 ≤ ((a : ℝ) + (b : ℝ)) * varScale φ.length i :=
        mul_nonneg (by linarith only [Nat.cast_nonneg (α := ℝ) a, Nat.cast_nonneg (α := ℝ) b]) hs.le
      linarith only [hlt1, hmin, hyw, ht, hj'_r, hnn,
        Nat.cast_nonneg (α := ℝ) (frameSpan φ.vars.length φ.length)]
  · have hbw := hsep _ hbu (by simp)
    have hs := varScale_pos φ.length i
    rcases fvL1_var_vert hw hbw with ⟨bw, hab⟩ | ⟨_, rfl⟩ |
      ⟨j', _, _, hj', _, _, _, _, ha'⟩ | ⟨j', _, _, hj', _, _, _, _, ha'⟩
    · have hbd := fvVarAB_bounds hw hab
      have hyw : fvY φ σ w =
          1 / 2 + (((φ.length + 3 : ℕ) : ℝ) + (bw : ℝ)) * varScale φ.length i / 2 := by
        rw [fvY_eq_half_sub, fvCoord_of_fvVarAB hab]; ring
      have hbw_le : (bw : ℝ) ≤ ((φ.length + 3 : ℕ) : ℝ) := by exact_mod_cast hbd.2.1
      nlinarith only [hlt1, hmin, hyw, hbw_le, hs]
    · have hyw : fvY φ σ (.connR i) =
          ((φ.length : ℝ) + 1 + ((φ.length + 3 : ℕ) : ℝ) * varScale φ.length i) / 2 := by
        rw [fvY_eq_half_sub, fvCoord_connR]; ring
      linarith only [hlt2, hmax, hyw]
    · omega
    · omega
  · have hbw := hsep _ hbu (by simp)
    have hs := varScale_pos φ.length i
    rcases fvL1_var_vert hw hbw with ⟨bw, hab⟩ | ⟨ha', _⟩ |
      ⟨j', k', rfl, hj', hk', hr', hrt', hp', ha'⟩ | ⟨j', k', rfl, hj', _, hr', hrt', _, _⟩
    · have hbd := fvVarAB_bounds hw hab
      have hyw : fvY φ σ w = 1 / 2 + (((j + 1 : ℕ) : ℝ) + (bw : ℝ)) * varScale φ.length i / 2 := by
        rw [fvY_eq_half_sub, fvCoord_of_fvVarAB hab]; ring
      have hbw_le : (bw : ℝ) ≤ (j : ℝ) + 3 := by
        have : bw ≤ j + 3 := by omega
        exact_mod_cast this
      push_cast at hyw; nlinarith only [hlt1, hmin, hyw, hbw_le, hs]
    · omega
    · have hj_eq : j' = j := by omega
      subst hj_eq
      have hk_eq : k' = k := by
        by_contra hne'; exact pathVar_ne_of_ne hvalid hj' hk' hk hne' (hp'.trans hp.symm)
      subst hk_eq
      have hyw : fvY φ σ (.pathM2 j' k') =
          (j' : ℝ) + 1 + pathT φ.vars.length φ.length j' k' / 2 := by
        rw [fvY_eq_half_sub, fvCoord_pathM2_role1 hr']; simp only [hrt', ↓reduceIte]; ring
      linarith only [hlt2, hmax, hyw]
    · have hyw : fvY φ σ (.pathM2 j' k') =
          (j' : ℝ) + 1 - pathT φ.vars.length φ.length j' k' / 2 := by
        rw [fvY_eq_half_sub, fvCoord_pathM2_role2 hr']
        simp only [hrt', ↓reduceIte, Bool.false_eq_true]; ring
      have hj'_r : (j' : ℝ) < (φ.length : ℝ) := by exact_mod_cast hj'
      have ht := pathT_ge_macro φ.vars.length φ.length j' k'
      have hjs : 0 < ((j : ℝ) + 2) * varScale φ.length i :=
        mul_pos (by linarith only [Nat.cast_nonneg (α := ℝ) j]) hs
      linarith only [hlt1, hmin, hyw, ht, hj'_r, hjs,
        Nat.cast_nonneg (α := ℝ) (frameSpan φ.vars.length φ.length)]
  · have hbw := hsep _ hbu (by simp)
    have hs := varScale_pos φ.length i; have hsb := varScale_mul_bound φ.length i
    rcases fvL1_var_vert hw hbw with ⟨bw, hab⟩ | ⟨ha', _⟩ |
      ⟨j', k', rfl, hj', _, hr', hrt', _, _⟩ | ⟨j', k', rfl, hj', hk', hr', hrt', hp', ha'⟩
    · have hbd := fvVarAB_bounds hw hab
      have hyw : fvY φ σ w = 1 / 2 + (((j + 3 : ℕ) : ℝ) + (bw : ℝ)) * varScale φ.length i / 2 := by
        rw [fvY_eq_half_sub, fvCoord_of_fvVarAB hab]; ring
      have hbw_ge : (j : ℝ) + 1 ≤ (bw : ℝ) := by
        have : j + 1 ≤ bw := by omega
        exact_mod_cast this
      push_cast at hyw; nlinarith only [hlt2, hmax, hyw, hbw_ge, hs]
    · omega
    · have hyw : fvY φ σ (.pathM2 j' k') =
          (j' : ℝ) + 1 + pathT φ.vars.length φ.length j' k' / 2 := by
        rw [fvY_eq_half_sub, fvCoord_pathM2_role1 hr']; simp only [hrt', ↓reduceIte]; ring
      have hj_le : (j : ℝ) + 2 ≤ ((φ.length + 3 : ℕ) : ℝ) := by
        have : j + 2 ≤ φ.length + 3 := by omega
        exact_mod_cast this
      have hle : ((j : ℝ) + 2) * varScale φ.length i < 1 / 4 := by
        nlinarith only [hj_le, hs, hsb]
      have ht := pathT_ge_macro φ.vars.length φ.length j' k'
      linarith only [hlt2, hmax, hyw, ht, hle, Nat.cast_nonneg (α := ℝ) j',
        Nat.cast_nonneg (α := ℝ) (frameSpan φ.vars.length φ.length),
        Nat.cast_nonneg (α := ℝ) φ.length]
    · have hj_eq : j' = j := by omega
      subst hj_eq
      have hk_eq : k' = k := by
        by_contra hne'; exact pathVar_ne_of_ne hvalid hj' hk' hk hne' (hp'.trans hp.symm)
      subst hk_eq
      have hyw : fvY φ σ (.pathM2 j' k') =
          (j' : ℝ) + 1 - pathT φ.vars.length φ.length j' k' / 2 := by
        rw [fvY_eq_half_sub, fvCoord_pathM2_role2 hr']
        simp only [hrt', ↓reduceIte, Bool.false_eq_true]; ring
      linarith only [hlt1, hmin, hyw]

private theorem fvL2_int_zero_le {φ : CNF ℕ} {σ : ℕ → Bool} {c : ℤ} {w : FwdVert}
    (hne : φ ≠ []) (hw : w.Valid φ) (hb : fvL2Bucket φ σ w = .int c) (hy : fvY φ σ w = 0) :
    c ≤ (frameSpan φ.vars.length φ.length : ℤ) := by
  have hK_eq : frameSpan φ.vars.length φ.length = φ.vars.length + φ.length + 2 := rfl
  have hm_pos : 0 < φ.length := List.length_pos_of_ne_nil hne
  cases w with
  | botLo r =>
      rw [FwdVert.valid_botLo_iff] at hw
      simp only [fvL2Bucket_botLo, L2Bucket.int.injEq] at hb; omega
  | botHi r | topLo r | topHi r =>
      rw [fvY_eq_half_sub] at hy
      simp only [fvCoord_botHi, fvCoord_topLo, fvCoord_topHi] at hy
      linarith [Nat.cast_nonneg (α := ℝ) φ.length]
  | clRungL j | clRungR j | clCenter j | clVert j =>
      rw [fvY_eq_half_sub] at hy
      simp only [fvCoord_clRungL, fvCoord_clRungR, fvCoord_clCenter, fvCoord_clVert] at hy
      linarith [Nat.cast_nonneg (α := ℝ) j]
  | varL i h | varR i h | varPos i h | varNeg i h =>
      have hs := varScale_pos φ.length i
      rw [fvY_eq_half_sub] at hy
      simp only [fvCoord_varL, fvCoord_varR, fvCoord_varPos, fvCoord_varNeg] at hy
      cases hval : varVal φ σ i <;>
        (simp only [hval, ↓reduceIte, Bool.false_eq_true] at hy;
         nlinarith only [hy, hs, Nat.cast_nonneg (α := ℝ) h])
  | connR i =>
      rw [FwdVert.valid_connR_iff] at hw
      simp only [fvL2Bucket_connR, L2Bucket.int.injEq] at hb; omega
  | pathM1 j k =>
      obtain ⟨hj, _⟩ := hw
      rcases pathRole_cases φ σ j k with hr | hr | hr
      · simp [hr] at hb
      · simp [hr] at hb
      · rw [fvY_eq_half_sub, fvCoord_pathM1_role2 hr] at hy
        have ht := pathT_ge_macro φ.vars.length φ.length j k
        have hj_r : (j : ℝ) < (φ.length : ℝ) := by exact_mod_cast hj
        linarith only [hy, ht, hj_r,
          Nat.cast_nonneg (α := ℝ) (frameSpan φ.vars.length φ.length)]
  | pathM2 j k =>
      rcases pathRole_cases φ σ j k with hr | hr | hr
      · simp [hr] at hb
      · cases hrt : pathRight φ σ j k <;> simp [hr, hrt] at hb
      · cases hrt : pathRight φ σ j k <;> simp [hr, hrt] at hb
  | _ => simp at hb

private theorem no_vert_L2 {φ : CNF ℕ} {σ : ℕ → Bool}
    (hvalid : φ.IsExactThreeDistinct) (hne : φ ≠ [])
    {u v w : FwdVert} (hu : u.Valid φ) (hw : w.Valid φ)
    (hL2 : L2Spec φ σ u v) (hl2w : (fvCoord φ σ w).2 = (fvCoord φ σ u).2) :
    ¬ (min (fvY φ σ u) (fvY φ σ v) < fvY φ σ w ∧
       fvY φ σ w < max (fvY φ σ u) (fvY φ σ v)) := by
  rintro ⟨hlt1, hlt2⟩
  obtain ⟨_, hbody⟩ := hL2
  have hm_pos : 0 < φ.length := List.length_pos_of_ne_nil hne
  have hm1 : (1 : ℝ) ≤ (φ.length : ℝ) := by exact_mod_cast hm_pos
  have hK_eq : frameSpan φ.vars.length φ.length = φ.vars.length + φ.length + 2 := rfl
  have hsep : ∀ hb, fvL2Bucket φ σ u = hb → hb ≠ .other → fvL2Bucket φ σ w = hb := by
    intro hb hbu hne'
    exact (fvL2Bucket_eq_of_fvL2_eq hvalid hne hu hw hl2w.symm (hbu ▸ hne')).symm.trans hbu
  rcases hbody with ⟨c, q, hbu, hmin, hmax, hq_cases⟩ |
    ⟨i, st, hi, hbu, hst⟩ | ⟨i, hi, hbu, hmin, hmax⟩ |
    ⟨j, k, hj, hk, hr, hbu, hmin, hmax⟩ |
    ⟨i, a, b, hi, hb1, hb2, hab1, hab2, ha2, hbu, hmin, hmax⟩ |
    ⟨i, hi, hbu, hmin, hmax⟩ |
    ⟨i, j, k, hi, hj, hk, hr, hrt, hp, hbu, hmin, hmax⟩ |
    ⟨i, j, k, hi, hj, hk, hr, hrt, hp, hbu, hmin, hmax⟩ |
    ⟨j, k, _, _, _, hbu, _, htwo⟩
  · have hbw := hsep _ hbu (by simp)
    have hv := fvL2_int_vert hw hbw
    rcases hq_cases with ⟨rfl, hc_le⟩ | rfl | ⟨hq1, hq2, hc_ge, hq_cl⟩
    · rcases hv with hy | ⟨hy, _⟩ | ⟨i, _, _, hy | hy⟩ | ⟨i, _, _, hy⟩ | ⟨q', hq'1, _, hy, _⟩ |
        hy | hy | ⟨j, _, _, hj, _, _, hc', _⟩
      · linarith only [hlt1, hmin, hy]
      · linarith only [hlt2, hmax, hy]
      · have := varScale_pos φ.length i; linarith only [hlt2, hmax, hy, this]
      · have := varScale_pos φ.length i; linarith only [hlt2, hmax, hy, this]
      · have hpos : (0 : ℝ) < ((φ.length + 3 : ℕ) : ℝ) * varScale φ.length i :=
          mul_pos (by positivity) (varScale_pos φ.length i)
        linarith only [hlt2, hmax, hy, hm1, hpos]
      · have hq'1_r : (1 : ℝ) ≤ (q' : ℝ) := by exact_mod_cast hq'1
        linarith only [hlt2, hmax, hy, hq'1_r]
      · linarith only [hlt2, hmax, hy, hm1]
      · linarith only [hlt2, hmax, hy, hm1]
      · omega
    · rcases hv with hy | ⟨hy, _⟩ | ⟨i, _, _, hy | hy⟩ | ⟨i, _, _, hy⟩ | ⟨q', _, hq'2, hy, _⟩ |
        hy | hy | ⟨j, k, _, hj, _, _, _, hy⟩
      · push_cast at hmin; linarith only [hlt1, hmin, hy, hm1]
      · push_cast at hmin; linarith only [hlt1, hmin, hy, hm1]
      · have hsb := varScale_mul_bound φ.length i
        have hm3 : (3 : ℝ) ≤ ((φ.length + 3 : ℕ) : ℝ) := by
          exact_mod_cast (show 3 ≤ φ.length + 3 by omega)
        have hs_lt : varScale φ.length i < 1 / 4 := by
          nlinarith only [hsb, hm3, varScale_pos φ.length i]
        push_cast at hmin; linarith only [hlt1, hmin, hy, hm1, hs_lt]
      · have hsb := varScale_mul_bound φ.length i
        have hm3 : (3 : ℝ) ≤ ((φ.length + 3 : ℕ) : ℝ) := by
          exact_mod_cast (show 3 ≤ φ.length + 3 by omega)
        have hs_lt : varScale φ.length i < 1 / 4 := by
          nlinarith only [hsb, hm3, varScale_pos φ.length i]
        push_cast at hmin; linarith only [hlt1, hmin, hy, hm1, hs_lt]
      · have hsb := varScale_mul_bound φ.length i
        push_cast at hmin; linarith only [hlt1, hmin, hy, hsb, hm1]
      · have hq'2_r : (q' : ℝ) ≤ 2 * (φ.length : ℝ) + 1 := by exact_mod_cast hq'2
        push_cast at hmin; linarith only [hlt1, hmin, hy, hq'2_r]
      · push_cast at hmin; linarith only [hlt1, hmin, hy]
      · push_cast at hmax; linarith only [hlt2, hmax, hy]
      · have hj_r : (j : ℝ) < (φ.length : ℝ) := by exact_mod_cast hj
        have ht := pathT_ge_macro φ.vars.length φ.length j k
        push_cast at hmin
        linarith only [hlt1, hmin, hy, ht, hj_r,
          Nat.cast_nonneg (α := ℝ) (frameSpan φ.vars.length φ.length)]
    · rcases hv with hy | ⟨hy, _⟩ | ⟨i, hi', hc', _⟩ | ⟨i, hi', hc', _⟩ | ⟨q', _, _, hy, _⟩ |
        hy | hy | ⟨j, k, _, hj, _, _, _, hy⟩
      · have hq1_r : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
        linarith only [hlt1, hmin, hy, hq1_r]
      · have hq1_r : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
        linarith only [hlt1, hmin, hy, hq1_r]
      · omega
      · omega
      · have h1 : q < q' := by exact_mod_cast (by linarith : (q : ℝ) < (q' : ℝ))
        have h2 : q' < q + 1 := by
          exact_mod_cast (by push_cast; linarith : (q' : ℝ) < ((q + 1 : ℕ) : ℝ))
        omega
      · have hq2_r : (q : ℝ) + 1 ≤ 2 * (φ.length : ℝ) + 1 := by exact_mod_cast hq2
        linarith only [hlt2, hmax, hy, hq2_r]
      · have hq2_r : (q : ℝ) + 1 ≤ 2 * (φ.length : ℝ) + 1 := by exact_mod_cast hq2
        linarith only [hlt2, hmax, hy, hq2_r]
      · have hj_r : (j : ℝ) < (φ.length : ℝ) := by exact_mod_cast hj
        have ht := pathT_ge_macro φ.vars.length φ.length j k
        have hq1_r : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
        linarith only [hlt1, hmin, hy, ht, hj_r, hq1_r,
          Nat.cast_nonneg (α := ℝ) (frameSpan φ.vars.length φ.length)]
  · have hbw := hsep _ hbu (by simp)
    have hs := varScale_pos φ.length i; have hsb := varScale_mul_bound φ.length i
    have hm3 : (3 : ℝ) ≤ ((φ.length + 3 : ℕ) : ℝ) := by
      exact_mod_cast (show 3 ≤ φ.length + 3 by omega)
    have hs_lt : varScale φ.length i < 1 / 4 := by nlinarith only [hsb, hm3, hs]
    rcases fvL2_int_vert hw hbw with hy | ⟨hy, _⟩ | ⟨i', _, hc', hy | hy⟩ | ⟨i', _, _, hy⟩ |
      ⟨_, _, _, _, hc', _⟩ | hy | hy | ⟨j, _, _, hj, _, _, hc', _⟩
    · cases st <;> simp only [↓reduceIte, Bool.false_eq_true] at hst <;>
        linarith only [hlt1, hst.1, hy, hs]
    · cases st <;> simp only [↓reduceIte, Bool.false_eq_true] at hst <;>
        linarith only [hlt1, hst.1, hy, hs]
    · have : i' = i := by omega
      subst this; cases st <;> simp only [↓reduceIte, Bool.false_eq_true] at hst <;>
        linarith only [hlt1, hlt2, hst.1, hst.2, hy, hs]
    · have : i' = i := by omega
      subst this; cases st <;> simp only [↓reduceIte, Bool.false_eq_true] at hst <;>
        linarith only [hlt1, hlt2, hst.1, hst.2, hy, hs]
    · have hpos : (0 : ℝ) < ((φ.length + 3 : ℕ) : ℝ) * varScale φ.length i' :=
        mul_pos (by positivity) (varScale_pos φ.length i')
      cases st <;> simp only [↓reduceIte, Bool.false_eq_true] at hst <;>
        linarith only [hlt2, hst.2, hy, hm1, hs_lt, hpos]
    · omega
    · cases st <;> simp only [↓reduceIte, Bool.false_eq_true] at hst <;>
        linarith only [hlt2, hst.2, hy, hm1, hs_lt]
    · cases st <;> simp only [↓reduceIte, Bool.false_eq_true] at hst <;>
        linarith only [hlt2, hst.2, hy, hm1, hs_lt]
    · omega
  · have hbw := hsep _ hbu (by simp)
    have hs := varScale_pos φ.length i; have hsb := varScale_mul_bound φ.length i
    have hm3 : (3 : ℝ) ≤ ((φ.length + 3 : ℕ) : ℝ) := by
      exact_mod_cast (show 3 ≤ φ.length + 3 by omega)
    have hpos : (0 : ℝ) < ((φ.length + 3 : ℕ) : ℝ) * varScale φ.length i :=
      mul_pos (by positivity) hs
    rcases fvL2_int_vert hw hbw with hy | ⟨hy, _⟩ | ⟨i', _, _, hy | hy⟩ | ⟨i', _, hc', hy⟩ |
      ⟨_, _, _, _, hc', _⟩ | hy | hy | ⟨j, _, _, hj, _, _, hc', _⟩
    · linarith only [hlt1, hmin, hy, hm1, hpos]
    · linarith only [hlt1, hmin, hy, hm1, hpos]
    · have hs'_lt : varScale φ.length i' < 1 / 4 := by
        nlinarith only [varScale_mul_bound φ.length i', hm3, varScale_pos φ.length i']
      linarith only [hlt1, hmin, hy, hm1, hpos, hs'_lt]
    · have hs'_lt : varScale φ.length i' < 1 / 4 := by
        nlinarith only [varScale_mul_bound φ.length i', hm3, varScale_pos φ.length i']
      linarith only [hlt1, hmin, hy, hm1, hpos, hs'_lt]
    · have : i' = i := by omega
      subst this; linarith only [hlt1, hmin, hy]
    · omega
    · linarith only [hlt2, hmax, hy]
    · linarith only [hlt2, hmax, hy]
    · omega
  · have hbw := hsep _ hbu (by simp)
    have hj_r : (j : ℝ) + 1 ≤ (φ.length : ℝ) := by exact_mod_cast hj
    rcases fvL2_int_vert hw hbw with hy | ⟨_, hc'⟩ | ⟨_, hi', hc', _⟩ | ⟨_, hi', hc', _⟩ |
      ⟨q', _, _, hy, _, hq'⟩ | hy | hy | ⟨j', k', rfl, hj', hk', hr', hc', hy⟩
    · have hcle := fvL2_int_zero_le hne hw hbw hy; omega
    · omega
    · omega
    · omega
    · have : 2 * (j : ℝ) + 2 ≤ (q' : ℝ) := by exact_mod_cast hq' j hj rfl
      linarith only [hlt2, hmax, hy, this]
    · linarith only [hlt2, hmax, hy, hj_r]
    · linarith only [hlt2, hmax, hy, hj_r]
    · have hj_eq : j' = j := by omega
      subst hj_eq
      have hk_eq : k' = k := pathRole_inj hk' hk (hr'.trans hr.symm)
      subst hk_eq; linarith only [hlt1, hmin, hy]
  · have hbw := hsep _ hbu (by simp)
    have hs := varScale_pos φ.length i; have hsb := varScale_mul_bound φ.length i
    rcases fvL2_var_vert hw hbw with ⟨aw, hab⟩ | ⟨hb_top, rfl⟩ |
      ⟨j', k', rfl, hj', _, hr', hrt', _, _⟩ | ⟨j', k', rfl, hj', _, hr', hrt', _, _⟩
    · have hyw : fvY φ σ w = 1 / 2 + ((aw : ℝ) + (b : ℝ)) * varScale φ.length i / 2 := by
        rw [fvY_eq_half_sub, fvCoord_of_fvVarAB hab]; ring
      rw [hyw, hmin] at hlt1; rw [hyw, hmax] at hlt2
      have h1 : a < aw := by exact_mod_cast (by nlinarith only [hlt1, hs] : (a : ℝ) < (aw : ℝ))
      have h2 : aw < a + 1 := by
        exact_mod_cast (by push_cast; nlinarith only [hlt2, hs] : (aw : ℝ) < ((a + 1 : ℕ) : ℝ))
      omega
    · have hyw : fvY φ σ (.connL i) =
          ((φ.length : ℝ) + 1 + ((φ.length + 3 : ℕ) : ℝ) * varScale φ.length i) / 2 := by
        rw [fvY_eq_half_sub, fvCoord_connL]; ring
      have hsum : (a : ℝ) + (b : ℝ) + 1 ≤ 2 * ((φ.length + 3 : ℕ) : ℝ) := by
        have : a + b + 1 ≤ 2 * (φ.length + 3) := by omega
        exact_mod_cast this
      have hle : ((a : ℝ) + (b : ℝ) + 1) * varScale φ.length i < 1 / 2 := by
        nlinarith only [hsum, hs, hsb]
      have hpos : (0 : ℝ) < ((φ.length + 3 : ℕ) : ℝ) * varScale φ.length i :=
        mul_pos (by positivity) hs
      linarith only [hlt2, hmax, hyw, hle, hm1, hpos]
    · have hyw : fvY φ σ (.pathM2 j' k') =
          (j' : ℝ) + 1 + pathT φ.vars.length φ.length j' k' / 2 := by
        rw [fvY_eq_half_sub, fvCoord_pathM2_role1 hr']
        simp only [hrt', ↓reduceIte, Bool.false_eq_true]; ring
      have hsum : (a : ℝ) + (b : ℝ) + 1 ≤ 2 * ((φ.length + 3 : ℕ) : ℝ) := by
        have : a + b + 1 ≤ 2 * (φ.length + 3) := by omega
        exact_mod_cast this
      have hle : ((a : ℝ) + (b : ℝ) + 1) * varScale φ.length i < 1 / 2 := by
        nlinarith only [hsum, hs, hsb]
      have ht := pathT_ge_macro φ.vars.length φ.length j' k'
      linarith only [hlt2, hmax, hyw, ht, hle, Nat.cast_nonneg (α := ℝ) j',
        Nat.cast_nonneg (α := ℝ) (frameSpan φ.vars.length φ.length),
        Nat.cast_nonneg (α := ℝ) φ.length]
    · have hyw : fvY φ σ (.pathM2 j' k') =
          (j' : ℝ) + 1 - pathT φ.vars.length φ.length j' k' / 2 := by
        rw [fvY_eq_half_sub, fvCoord_pathM2_role2 hr']; simp only [hrt', ↓reduceIte]; ring
      have hj'_r : (j' : ℝ) < (φ.length : ℝ) := by exact_mod_cast hj'
      have ht := pathT_ge_macro φ.vars.length φ.length j' k'
      have hnn : 0 ≤ ((a : ℝ) + (b : ℝ)) * varScale φ.length i :=
        mul_nonneg (by linarith only [Nat.cast_nonneg (α := ℝ) a, Nat.cast_nonneg (α := ℝ) b]) hs.le
      linarith only [hlt1, hmin, hyw, ht, hj'_r, hnn,
        Nat.cast_nonneg (α := ℝ) (frameSpan φ.vars.length φ.length)]
  · have hbw := hsep _ hbu (by simp)
    have hs := varScale_pos φ.length i
    rcases fvL2_var_vert hw hbw with ⟨aw, hab⟩ | ⟨_, rfl⟩ |
      ⟨j', _, _, hj', _, _, _, _, _⟩ | ⟨j', _, _, hj', _, _, _, _, _⟩
    · have hbd := fvVarAB_bounds hw hab
      have hyw : fvY φ σ w =
          1 / 2 + ((aw : ℝ) + ((φ.length + 3 : ℕ) : ℝ)) * varScale φ.length i / 2 := by
        rw [fvY_eq_half_sub, fvCoord_of_fvVarAB hab]; ring
      have haw_le : (aw : ℝ) ≤ ((φ.length + 3 : ℕ) : ℝ) := by exact_mod_cast hbd.1
      nlinarith only [hlt1, hmin, hyw, haw_le, hs]
    · have hyw : fvY φ σ (.connL i) =
          ((φ.length : ℝ) + 1 + ((φ.length + 3 : ℕ) : ℝ) * varScale φ.length i) / 2 := by
        rw [fvY_eq_half_sub, fvCoord_connL]; ring
      linarith only [hlt2, hmax, hyw]
    · omega
    · omega
  · have hbw := hsep _ hbu (by simp)
    have hs := varScale_pos φ.length i
    rcases fvL2_var_vert hw hbw with ⟨aw, hab⟩ | ⟨_, _⟩ |
      ⟨j', k', rfl, hj', hk', hr', hrt', hp', hb'⟩ | ⟨j', k', rfl, hj', _, hr', hrt', _, _⟩
    · have hbd := fvVarAB_bounds hw hab
      have hyw : fvY φ σ w = 1 / 2 + ((aw : ℝ) + ((j + 1 : ℕ) : ℝ)) * varScale φ.length i / 2 := by
        rw [fvY_eq_half_sub, fvCoord_of_fvVarAB hab]; ring
      have haw_le : (aw : ℝ) ≤ (j : ℝ) + 3 := by
        have : aw ≤ j + 3 := by omega
        exact_mod_cast this
      push_cast at hyw; nlinarith only [hlt1, hmin, hyw, haw_le, hs]
    · omega
    · have hj_eq : j' = j := by omega
      subst hj_eq
      have hk_eq : k' = k := by
        by_contra hne'; exact pathVar_ne_of_ne hvalid hj' hk' hk hne' (hp'.trans hp.symm)
      subst hk_eq
      have hyw : fvY φ σ (.pathM2 j' k') =
          (j' : ℝ) + 1 + pathT φ.vars.length φ.length j' k' / 2 := by
        rw [fvY_eq_half_sub, fvCoord_pathM2_role1 hr']
        simp only [hrt', ↓reduceIte, Bool.false_eq_true]; ring
      linarith only [hlt2, hmax, hyw]
    · have hyw : fvY φ σ (.pathM2 j' k') =
          (j' : ℝ) + 1 - pathT φ.vars.length φ.length j' k' / 2 := by
        rw [fvY_eq_half_sub, fvCoord_pathM2_role2 hr']; simp only [hrt', ↓reduceIte]; ring
      have hj'_r : (j' : ℝ) < (φ.length : ℝ) := by exact_mod_cast hj'
      have ht := pathT_ge_macro φ.vars.length φ.length j' k'
      have hjs : 0 < ((j : ℝ) + 2) * varScale φ.length i :=
        mul_pos (by linarith only [Nat.cast_nonneg (α := ℝ) j]) hs
      linarith only [hlt1, hmin, hyw, ht, hj'_r, hjs,
        Nat.cast_nonneg (α := ℝ) (frameSpan φ.vars.length φ.length)]
  · have hbw := hsep _ hbu (by simp)
    have hs := varScale_pos φ.length i; have hsb := varScale_mul_bound φ.length i
    rcases fvL2_var_vert hw hbw with ⟨aw, hab⟩ | ⟨_, _⟩ |
      ⟨j', k', rfl, hj', _, hr', hrt', _, _⟩ | ⟨j', k', rfl, hj', hk', hr', hrt', hp', hb'⟩
    · have hbd := fvVarAB_bounds hw hab
      have hyw : fvY φ σ w = 1 / 2 + ((aw : ℝ) + ((j + 3 : ℕ) : ℝ)) * varScale φ.length i / 2 := by
        rw [fvY_eq_half_sub, fvCoord_of_fvVarAB hab]; ring
      have haw_ge : (j : ℝ) + 1 ≤ (aw : ℝ) := by
        have : j + 1 ≤ aw := by omega
        exact_mod_cast this
      push_cast at hyw; nlinarith only [hlt2, hmax, hyw, haw_ge, hs]
    · omega
    · have hyw : fvY φ σ (.pathM2 j' k') =
          (j' : ℝ) + 1 + pathT φ.vars.length φ.length j' k' / 2 := by
        rw [fvY_eq_half_sub, fvCoord_pathM2_role1 hr']
        simp only [hrt', ↓reduceIte, Bool.false_eq_true]; ring
      have hj_le : (j : ℝ) + 2 ≤ ((φ.length + 3 : ℕ) : ℝ) := by
        have : j + 2 ≤ φ.length + 3 := by omega
        exact_mod_cast this
      have hle : ((j : ℝ) + 2) * varScale φ.length i < 1 / 4 := by
        nlinarith only [hj_le, hs, hsb]
      have ht := pathT_ge_macro φ.vars.length φ.length j' k'
      linarith only [hlt2, hmax, hyw, ht, hle, Nat.cast_nonneg (α := ℝ) j',
        Nat.cast_nonneg (α := ℝ) (frameSpan φ.vars.length φ.length),
        Nat.cast_nonneg (α := ℝ) φ.length]
    · have hj_eq : j' = j := by omega
      subst hj_eq
      have hk_eq : k' = k := by
        by_contra hne'; exact pathVar_ne_of_ne hvalid hj' hk' hk hne' (hp'.trans hp.symm)
      subst hk_eq
      have hyw : fvY φ σ (.pathM2 j' k') =
          (j' : ℝ) + 1 - pathT φ.vars.length φ.length j' k' / 2 := by
        rw [fvY_eq_half_sub, fvCoord_pathM2_role2 hr']; simp only [hrt', ↓reduceIte]; ring
      linarith only [hlt1, hmin, hyw]
  · have hbw := hsep _ hbu (by simp)
    rcases htwo w hw hbw with rfl | rfl
    · rcases le_total (fvY φ σ w) (fvY φ σ v) with h | h
      · rw [min_eq_left h] at hlt1; exact lt_irrefl _ hlt1
      · rw [max_eq_left h] at hlt2; exact lt_irrefl _ hlt2
    · rcases le_total (fvY φ σ u) (fvY φ σ w) with h | h
      · rw [max_eq_right h] at hlt2; exact lt_irrefl _ hlt2
      · rw [min_eq_right h] at hlt1; exact lt_irrefl _ hlt1

/-! ### Verification of `(P4)` (no overlapping parallel edges) for all 3 axes -/

private theorem no_par_H {φ : CNF ℕ} {σ : ℕ → Bool}
    (hvalid : φ.IsExactThreeDistinct) (hne : φ ≠ [])
    {u₁ v₁ u₂ v₂ : FwdVert} (hu1 : u₁.Valid φ) (hv1 : v₁.Valid φ)
    (hu2 : u₂.Valid φ) (hv2 : v₂.Valid φ)
    (hne1 : u₁ ≠ v₁) (hne2 : u₂ ≠ v₂)
    (hdist : ¬ ((u₁ = u₂ ∧ v₁ = v₂) ∨ (u₁ = v₂ ∧ v₁ = u₂)))
    (h1 : HorizSpec φ σ u₁ v₁) (h2 : HorizSpec φ σ u₂ v₂)
    (hy12 : fvY φ σ u₁ = fvY φ σ u₂) :
    max (fvCoord φ σ u₁).1 (fvCoord φ σ v₁).1 ≤ min (fvCoord φ σ u₂).1 (fvCoord φ σ v₂).1 ∨
    max (fvCoord φ σ u₂).1 (fvCoord φ σ v₂).1 ≤ min (fvCoord φ σ u₁).1 (fvCoord φ σ v₁).1 := by
  obtain ⟨hy1, hb1⟩ := h1
  obtain ⟨hy2, hb2⟩ := h2
  have hbeq : fvYBucket φ σ u₁ = fvYBucket φ σ u₂ := fvYBucket_eq_of_fvY_eq hvalid hne hu1 hu2 hy12
  have hsame : ∀ {P : Prop},
      min (fvCoord φ σ u₁).1 (fvCoord φ σ v₁).1 = min (fvCoord φ σ u₂).1 (fvCoord φ σ v₂).1 →
      max (fvCoord φ σ u₁).1 (fvCoord φ σ v₁).1 = max (fvCoord φ σ u₂).1 (fvCoord φ σ v₂).1 →
      P := fun hmin hmax ↦
    (hdist (same_pair_of_same_H hvalid hne hu1 hv1 hu2 hv2 hy1 hy2 hy12 hmin hmax)).elim
  have htwo_kill : ∀ {b : YBucket} {a₁ b₁ a₂ b₂ : FwdVert}, a₂.Valid φ → b₂.Valid φ →
      a₂ ≠ b₂ → fvYBucket φ σ a₂ = b → fvYBucket φ σ b₂ = b →
      (∀ w : FwdVert, w.Valid φ → fvYBucket φ σ w = b → w = a₁ ∨ w = b₁) →
      (a₁ = a₂ ∧ b₁ = b₂) ∨ (a₁ = b₂ ∧ b₁ = a₂) := by
    intro b a₁ b₁ a₂ b₂ ha2 hb2 hne2' hba2 hbb2 htwo
    rcases htwo a₂ ha2 hba2 with rfl | rfl <;> rcases htwo b₂ hb2 hbb2 with rfl | rfl
    · exact (hne2' rfl).elim
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact (hne2' rfl).elim
  have htwo_sym : ∀ {b : YBucket}, fvYBucket φ σ u₂ = b →
      (∀ w : FwdVert, w.Valid φ → fvYBucket φ σ w = b → w = u₂ ∨ w = v₂) → False :=
    fun hbu2 htwo2 ↦
      hdist (Or.imp (fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩) (fun ⟨h1, h2⟩ ↦ ⟨h2.symm, h1.symm⟩)
        (htwo_kill hu1 hv1 hne1 (hbeq.trans hbu2)
          ((fvYBucket_eq_of_fvY_eq hvalid hne hv1 hu1 hy1.symm).trans (hbeq.trans hbu2)) htwo2))
  rcases hb1 with ⟨q₁, c₁, hbu1, hyu1, hmin1, hmax1, _, hcl1⟩ |
    ⟨j₁, k₁, hj1, hk1, hr1, hbu1, hyu1, hmin1, hmax1⟩ |
    ⟨i₁, a₁, hi1, hbu1, hmin1, hmax1, hve1⟩ |
    ⟨i₁, j₁, k₁, hi1, hj1, hk1, hr1, hp1, hbu1, hyu1, hmin1, hmax1⟩ |
    ⟨b, hbu1, _, htwo1⟩
  · rcases hb2 with ⟨q₂, c₂, hbu2, _, hmin2, hmax2, _, _⟩ |
      ⟨j₂, k₂, hj2, _, _, hbu2, hyu2, hmin2, _⟩ | ⟨_, _, _, hbu2, _⟩ |
      ⟨_, _, _, _, _, _, _, _, hbu2, _⟩ | ⟨_, hbu2, _, htwo2⟩
    · by_cases hc : c₁ = c₂
      · subst hc; exact hsame (hmin1.trans hmin2.symm) (hmax1.trans hmax2.symm)
      · rcases lt_or_gt_of_ne hc with hlt | hgt
        · left; have : (c₁ : ℝ) + 1 ≤ (c₂ : ℝ) := (by exact_mod_cast hlt); linarith
        · right; have : (c₂ : ℝ) + 1 ≤ (c₁ : ℝ) := (by exact_mod_cast hgt); linarith
    · left
      have hq : q₁ = 2 * j₂ + 2 := by
        exact_mod_cast (by push_cast; linarith : (q₁ : ℝ) = ((2 * j₂ + 2 : ℕ) : ℝ))
      have hle := hcl1 j₂ hj2 hq
      have : (c₁ : ℝ) + 1 ≤ (frameSpan φ.vars.length φ.length : ℝ) - (j₂ : ℝ) := by
        exact_mod_cast hle
      linarith
    · rw [hbu1, hbu2] at hbeq; cases hbeq
    · rw [hbu1, hbu2] at hbeq; cases hbeq
    · exact (htwo_sym hbu2 htwo2).elim
  · rcases hb2 with ⟨q₂, c₂, hbu2, hyu2, _, hmax2, _, hcl2⟩ |
      ⟨j₂, k₂, hj2, hk2, hr2, hbu2, hyu2, hmin2, hmax2⟩ | ⟨_, _, _, hbu2, _⟩ |
      ⟨_, _, _, _, _, _, _, _, hbu2, _⟩ | ⟨_, hbu2, _, htwo2⟩
    · right
      have hq : q₂ = 2 * j₁ + 2 := by
        exact_mod_cast (by push_cast; linarith : (q₂ : ℝ) = ((2 * j₁ + 2 : ℕ) : ℝ))
      have : (c₂ : ℝ) + 1 ≤ (frameSpan φ.vars.length φ.length : ℝ) - (j₁ : ℝ) := by
        exact_mod_cast hcl2 j₁ hj1 hq
      linarith
    · have hj_eq : j₁ = j₂ := by exact_mod_cast (by linarith : (j₁ : ℝ) = (j₂ : ℝ))
      subst hj_eq
      have hk_eq : k₁ = k₂ := pathRole_inj hk1 hk2 (hr1.trans hr2.symm)
      subst hk_eq
      exact hsame (hmin1.trans hmin2.symm) (hmax1.trans hmax2.symm)
    · rw [hbu1, hbu2] at hbeq; cases hbeq
    · rw [hbu1, hbu2] at hbeq; cases hbeq
    · exact (htwo_sym hbu2 htwo2).elim
  · rcases hb2 with ⟨_, _, hbu2, _⟩ | ⟨_, _, _, _, _, hbu2, _⟩ |
      ⟨i₂, a₂, _, hbu2, hmin2, hmax2, _⟩ |
      ⟨i₂, j₂, k₂, _, hj2, _, _, _, hbu2, hyu2, hmin2, _⟩ | ⟨_, hbu2, _, htwo2⟩
    · rw [hbu1, hbu2] at hbeq; cases hbeq
    · rw [hbu1, hbu2] at hbeq; cases hbeq
    · rw [hbu1, hbu2] at hbeq; cases hbeq
      have hs := varScale_pos φ.length i₁
      by_cases ha : a₁ = a₂
      · subst ha; exact hsame (hmin1.trans hmin2.symm) (hmax1.trans hmax2.symm)
      · rcases lt_or_gt_of_ne ha with hlt | hgt
        · right; have : (a₁ : ℝ) + 1 ≤ (a₂ : ℝ) := (by exact_mod_cast hlt); nlinarith
        · left; have : (a₂ : ℝ) + 1 ≤ (a₁ : ℝ) := (by exact_mod_cast hgt); nlinarith
    · rw [hbu1, hbu2] at hbeq; cases hbeq
      left; have hs := varScale_pos φ.length i₁
      have : (j₂ : ℝ) + 1 ≤ (a₁ : ℝ) := by exact_mod_cast hve1 j₂ hj2 (hy12.trans hyu2)
      nlinarith
    · exact (htwo_sym hbu2 htwo2).elim
  · rcases hb2 with ⟨_, _, hbu2, _⟩ | ⟨_, _, _, _, _, hbu2, _⟩ |
      ⟨i₂, a₂, _, hbu2, _, hmax2, hve2⟩ |
      ⟨i₂, j₂, k₂, _, hj2, hk2, hr2, _, hbu2, hyu2, hmin2, hmax2⟩ | ⟨_, hbu2, _, htwo2⟩
    · rw [hbu1, hbu2] at hbeq; cases hbeq
    · rw [hbu1, hbu2] at hbeq; cases hbeq
    · rw [hbu1, hbu2] at hbeq; cases hbeq
      right; have hs := varScale_pos φ.length i₁
      have : (j₁ : ℝ) + 1 ≤ (a₂ : ℝ) := by exact_mod_cast hve2 j₁ hj1 (hy12.symm.trans hyu1)
      nlinarith
    · rw [hbu1, hbu2] at hbeq; cases hbeq
      have hs := varScale_pos φ.length i₁
      have hmul : ((j₁ : ℝ) + 2) * varScale φ.length i₁ =
          ((j₂ : ℝ) + 2) * varScale φ.length i₁ := by linarith
      have hj_eq : j₁ = j₂ := by
        exact_mod_cast (by linarith [mul_right_cancel₀ hs.ne' hmul] : (j₁ : ℝ) = (j₂ : ℝ))
      subst hj_eq
      have hk_eq : k₁ = k₂ := pathRole_inj hk1 hk2 (hr1.trans hr2.symm)
      subst hk_eq
      exact hsame (hmin1.trans hmin2.symm) (hmax1.trans hmax2.symm)
    · exact (htwo_sym hbu2 htwo2).elim
  · exact (hdist (htwo_kill hu2 hv2 hne2 (hbeq.symm.trans hbu1)
      ((fvYBucket_eq_of_fvY_eq hvalid hne hv2 hu2 hy2.symm).trans
        (hbeq.symm.trans hbu1)) htwo1)).elim

private theorem no_par_L1 {φ : CNF ℕ} {σ : ℕ → Bool}
    (hvalid : φ.IsExactThreeDistinct) (hne : φ ≠ [])
    {u₁ v₁ u₂ v₂ : FwdVert} (hu1 : u₁.Valid φ) (hv1 : v₁.Valid φ)
    (hu2 : u₂.Valid φ) (hv2 : v₂.Valid φ)
    (hdist : ¬ ((u₁ = u₂ ∧ v₁ = v₂) ∨ (u₁ = v₂ ∧ v₁ = u₂)))
    (h1 : L1Spec φ σ u₁ v₁) (h2 : L1Spec φ σ u₂ v₂)
    (hl12 : (fvCoord φ σ u₁).1 = (fvCoord φ σ u₂).1) :
    max (fvY φ σ u₁) (fvY φ σ v₁) ≤ min (fvY φ σ u₂) (fvY φ σ v₂) ∨
    max (fvY φ σ u₂) (fvY φ σ v₂) ≤ min (fvY φ σ u₁) (fvY φ σ v₁) := by
  obtain ⟨hl1, hb1⟩ := h1
  obtain ⟨hl2, hb2⟩ := h2
  have hm_pos : 0 < φ.length := List.length_pos_of_ne_nil hne
  have hm1 : (1 : ℝ) ≤ (φ.length : ℝ) := by exact_mod_cast hm_pos
  have hK_eq : frameSpan φ.vars.length φ.length = φ.vars.length + φ.length + 2 := rfl
  have hne_o : fvL1Bucket φ σ u₁ ≠ .other := by
    rcases hb1 with ⟨_, _, h, _⟩ | ⟨_, _, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, _, _, _, h, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, _, _, _, _, _, _, _, h, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, h, _⟩ <;> simp [h]
  have hbeq : fvL1Bucket φ σ u₁ = fvL1Bucket φ σ u₂ :=
    fvL1Bucket_eq_of_fvL1_eq hvalid hne hu1 hu2 hl12 hne_o
  have hsame : ∀ {P : Prop},
      min (fvY φ σ u₁) (fvY φ σ v₁) = min (fvY φ σ u₂) (fvY φ σ v₂) →
      max (fvY φ σ u₁) (fvY φ σ v₁) = max (fvY φ σ u₂) (fvY φ σ v₂) → P := fun hmin hmax ↦
    (hdist (same_pair_of_same_L1 hvalid hne hu1 hv1 hu2 hv2 hl1 hl2 hl12 hmin hmax)).elim
  have hdisj_int : ∀ {c₁ c₂ : ℤ}, L1Bucket.int c₁ = L1Bucket.int c₂ → c₁ = c₂ := fun h ↦ by
    cases h; rfl
  have hm3 : (3 : ℝ) ≤ ((φ.length + 3 : ℕ) : ℝ) := by
    exact_mod_cast (show 3 ≤ φ.length + 3 by omega)
  rcases hb1 with ⟨c₁, q₁, hbu1, hmin1, hmax1, hqc1⟩ |
    ⟨i₁, st₁, hi1, hbu1, hst1⟩ | ⟨i₁, hi1, hbu1, hmin1, hmax1⟩ |
    ⟨j₁, k₁, hj1, hk1, hr1, hbu1, hmin1, hmax1⟩ |
    ⟨i₁, a₁, b₁, hi1, _, _, hab11, hab12, hb12, hbu1, hmin1, hmax1⟩ |
    ⟨i₁, hi1, hbu1, hmin1, hmax1⟩ |
    ⟨i₁, j₁, k₁, hi1, hj1, hk1, hr1, hrt1, hp1, hbu1, hmin1, hmax1⟩ |
    ⟨i₁, j₁, k₁, hi1, hj1, hk1, hr1, hrt1, hp1, hbu1, hmin1, hmax1⟩
  · -- `intHalf` vs all 8
    rcases hb2 with ⟨c₂, q₂, hbu2, hmin2, hmax2, _⟩ |
      ⟨i₂, st₂, hi2, hbu2, hst2⟩ | ⟨i₂, hi2, hbu2, hmin2, hmax2⟩ |
      ⟨j₂, k₂, hj2, _, _, hbu2, hmin2, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, hbu2, _⟩ | ⟨_, _, hbu2, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, hbu2, _⟩ | ⟨_, _, _, _, _, _, _, _, _, hbu2, _⟩
    · by_cases hq : q₁ = q₂
      · subst hq; exact hsame (hmin1.trans hmin2.symm) (hmax1.trans hmax2.symm)
      · rcases lt_or_gt_of_ne hq with hlt | hgt
        · left; have : (q₁ : ℝ) + 1 ≤ (q₂ : ℝ) := (by exact_mod_cast hlt); linarith
        · right; have : (q₂ : ℝ) + 1 ≤ (q₁ : ℝ) := (by exact_mod_cast hgt); linarith
    · have hc := hdisj_int (hbu1.symm.trans (hbeq.trans hbu2))
      have hs2 := varScale_pos φ.length i₂; have hsb2 := varScale_mul_bound φ.length i₂
      rcases hqc1 with rfl | ⟨rfl, _⟩ | ⟨_, _, hc_ge, _⟩
      · left; cases st₂ <;> simp only [↓reduceIte, Bool.false_eq_true] at hst2 <;> nlinarith
      · right; cases st₂ <;> simp only [↓reduceIte, Bool.false_eq_true] at hst2 <;>
          (push_cast at hmin1; nlinarith)
      · omega
    · have hc := hdisj_int (hbu1.symm.trans (hbeq.trans hbu2))
      have hs2 := varScale_pos φ.length i₂
      rcases hqc1 with rfl | ⟨rfl, _⟩ | ⟨_, _, hc_ge, _⟩
      · left; nlinarith
      · right; push_cast at hmin1; linarith
      · omega
    · have hc := hdisj_int (hbu1.symm.trans (hbeq.trans hbu2))
      rcases hqc1 with rfl | ⟨rfl, hc_le⟩ | ⟨_, _, _, hq_cl⟩
      · left; linarith [Nat.cast_nonneg (α := ℝ) j₂]
      · omega
      · left; have : (q₁ : ℝ) + 1 ≤ 2 * (j₂ : ℝ) + 2 := by exact_mod_cast hq_cl j₂ hj2 hc
        linarith
    · rw [hbu1, hbu2] at hbeq; cases hbeq
    · rw [hbu1, hbu2] at hbeq; cases hbeq
    · rw [hbu1, hbu2] at hbeq; cases hbeq
    · rw [hbu1, hbu2] at hbeq; cases hbeq
  · -- `intVar0` vs all 8
    have hs1 := varScale_pos φ.length i₁; have hsb1 := varScale_mul_bound φ.length i₁
    rcases hb2 with ⟨c₂, q₂, hbu2, hmin2, hmax2, hqc2⟩ |
      ⟨i₂, st₂, hi2, hbu2, hst2⟩ | ⟨i₂, hi2, hbu2, hmin2, hmax2⟩ |
      ⟨j₂, _, hj2, _, _, hbu2, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, hbu2, _⟩ | ⟨_, _, hbu2, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, hbu2, _⟩ | ⟨_, _, _, _, _, _, _, _, _, hbu2, _⟩
    · have hc := hdisj_int (hbu1.symm.trans (hbeq.trans hbu2))
      rcases hqc2 with rfl | ⟨rfl, _⟩ | ⟨_, _, hc_ge, _⟩
      · right; cases st₁ <;> simp only [↓reduceIte, Bool.false_eq_true] at hst1 <;> nlinarith
      · left; cases st₁ <;> simp only [↓reduceIte, Bool.false_eq_true] at hst1 <;>
          (push_cast at hmin2; nlinarith)
      · omega
    · have hc := hdisj_int (hbu1.symm.trans (hbeq.trans hbu2))
      have hi_eq : i₁ = i₂ := by omega
      subst hi_eq
      cases st₁ <;> cases st₂ <;> simp only [↓reduceIte, Bool.false_eq_true] at hst1 hst2
      · exact hsame (hst1.1.trans hst2.1.symm) (hst1.2.trans hst2.2.symm)
      · left; linarith
      · right; linarith
      · exact hsame (hst1.1.trans hst2.1.symm) (hst1.2.trans hst2.2.symm)
    · left; have hs2 := varScale_pos φ.length i₂
      cases st₁ <;> simp only [↓reduceIte, Bool.false_eq_true] at hst1 <;> nlinarith
    · have hc := hdisj_int (hbu1.symm.trans (hbeq.trans hbu2)); omega
    · rw [hbu1, hbu2] at hbeq; cases hbeq
    · rw [hbu1, hbu2] at hbeq; cases hbeq
    · rw [hbu1, hbu2] at hbeq; cases hbeq
    · rw [hbu1, hbu2] at hbeq; cases hbeq
  · -- `intConnL` vs all 8
    have hs1 := varScale_pos φ.length i₁
    rcases hb2 with ⟨c₂, q₂, hbu2, hmin2, hmax2, hqc2⟩ |
      ⟨i₂, st₂, hi2, hbu2, hst2⟩ | ⟨i₂, hi2, hbu2, hmin2, hmax2⟩ |
      ⟨j₂, _, hj2, _, _, hbu2, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, hbu2, _⟩ | ⟨_, _, hbu2, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, hbu2, _⟩ | ⟨_, _, _, _, _, _, _, _, _, hbu2, _⟩
    · have hc := hdisj_int (hbu1.symm.trans (hbeq.trans hbu2))
      rcases hqc2 with rfl | ⟨rfl, _⟩ | ⟨_, _, hc_ge, _⟩
      · right; nlinarith
      · left; push_cast at hmin2; linarith
      · omega
    · right; have hs2 := varScale_pos φ.length i₂; have hsb2 := varScale_mul_bound φ.length i₂
      cases st₂ <;> simp only [↓reduceIte, Bool.false_eq_true] at hst2 <;> nlinarith
    · have hc := hdisj_int (hbu1.symm.trans (hbeq.trans hbu2))
      have hi_eq : i₁ = i₂ := by omega
      subst hi_eq; exact hsame (hmin1.trans hmin2.symm) (hmax1.trans hmax2.symm)
    · have hc := hdisj_int (hbu1.symm.trans (hbeq.trans hbu2)); omega
    · rw [hbu1, hbu2] at hbeq; cases hbeq
    · rw [hbu1, hbu2] at hbeq; cases hbeq
    · rw [hbu1, hbu2] at hbeq; cases hbeq
    · rw [hbu1, hbu2] at hbeq; cases hbeq
  · -- `intClUp` vs all 8
    rcases hb2 with ⟨c₂, q₂, hbu2, _, hmax2, hqc2⟩ |
      ⟨i₂, _, hi2, hbu2, _⟩ | ⟨i₂, hi2, hbu2, _⟩ |
      ⟨j₂, k₂, hj2, hk2, hr2, hbu2, hmin2, hmax2⟩ |
      ⟨_, _, _, _, _, _, _, _, _, hbu2, _⟩ | ⟨_, _, hbu2, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, hbu2, _⟩ | ⟨_, _, _, _, _, _, _, _, _, hbu2, _⟩
    · have hc := hdisj_int (hbu1.symm.trans (hbeq.trans hbu2))
      rcases hqc2 with rfl | ⟨rfl, hc_le⟩ | ⟨_, _, _, hq_cl⟩
      · right; linarith [Nat.cast_nonneg (α := ℝ) j₁]
      · omega
      · right; have : (q₂ : ℝ) + 1 ≤ 2 * (j₁ : ℝ) + 2 := by exact_mod_cast hq_cl j₁ hj1 hc.symm
        linarith
    · have hc := hdisj_int (hbu1.symm.trans (hbeq.trans hbu2)); omega
    · have hc := hdisj_int (hbu1.symm.trans (hbeq.trans hbu2)); omega
    · have hc := hdisj_int (hbu1.symm.trans (hbeq.trans hbu2))
      have hj_eq : j₁ = j₂ := by omega
      subst hj_eq
      have hk_eq : k₁ = k₂ := pathRole_inj hk1 hk2 (hr1.trans hr2.symm)
      subst hk_eq; exact hsame (hmin1.trans hmin2.symm) (hmax1.trans hmax2.symm)
    · rw [hbu1, hbu2] at hbeq; cases hbeq
    · rw [hbu1, hbu2] at hbeq; cases hbeq
    · rw [hbu1, hbu2] at hbeq; cases hbeq
    · rw [hbu1, hbu2] at hbeq; cases hbeq
  · -- `varUnitL1` vs all 8
    have hs1 := varScale_pos φ.length i₁
    rcases hb2 with ⟨_, _, hbu2, _⟩ | ⟨_, _, _, hbu2, _⟩ | ⟨_, _, hbu2, _⟩ |
      ⟨_, _, _, _, _, hbu2, _⟩ |
      ⟨i₂, a₂, b₂, _, _, _, _, _, _, hbu2, hmin2, hmax2⟩ |
      ⟨i₂, _, hbu2, hmin2, _⟩ |
      ⟨i₂, j₂, k₂, _, hj2, _, _, _, _, hbu2, hmin2, _⟩ |
      ⟨i₂, j₂, k₂, _, hj2, _, _, _, _, hbu2, _, hmax2⟩
    · rw [hbu1, hbu2] at hbeq; cases hbeq
    · rw [hbu1, hbu2] at hbeq; cases hbeq
    · rw [hbu1, hbu2] at hbeq; cases hbeq
    · rw [hbu1, hbu2] at hbeq; cases hbeq
    · rw [hbu1, hbu2] at hbeq; cases hbeq
      by_cases hb : b₁ = b₂
      · subst hb; exact hsame (hmin1.trans hmin2.symm) (hmax1.trans hmax2.symm)
      · rcases lt_or_gt_of_ne hb with hlt | hgt
        · left; have : (b₁ : ℝ) + 1 ≤ (b₂ : ℝ) := (by exact_mod_cast hlt); nlinarith
        · right; have : (b₂ : ℝ) + 1 ≤ (b₁ : ℝ) := (by exact_mod_cast hgt); nlinarith
    · rw [hbu1, hbu2] at hbeq; cases hbeq
      left; have : (b₁ : ℝ) + 1 ≤ ((φ.length + 3 : ℕ) : ℝ) := by exact_mod_cast hb12
      nlinarith
    · rw [hbu1, hbu2] at hbeq; cases hbeq
      left; have : (b₁ : ℝ) + 1 ≤ (j₂ : ℝ) + 3 := by
        have : b₁ + 1 ≤ j₂ + 3 := by omega
        exact_mod_cast this
      push_cast at hmax1; nlinarith
    · rw [hbu1, hbu2] at hbeq; cases hbeq
      right; have : (j₂ : ℝ) + 1 ≤ (b₁ : ℝ) := by
        have : j₂ + 1 ≤ b₁ := by omega
        exact_mod_cast this
      push_cast at hmin1; nlinarith
  · -- `varConnR` vs all 8
    have hs1 := varScale_pos φ.length i₁
    rcases hb2 with ⟨_, _, hbu2, _⟩ | ⟨_, _, _, hbu2, _⟩ | ⟨_, _, hbu2, _⟩ |
      ⟨_, _, _, _, _, hbu2, _⟩ |
      ⟨i₂, a₂, b₂, _, _, _, _, _, hb22, hbu2, _, hmax2⟩ |
      ⟨i₂, _, hbu2, hmin2, hmax2⟩ |
      ⟨_, j₂, _, _, hj2, _, _, _, _, hbu2, _⟩ |
      ⟨_, j₂, _, _, hj2, _, _, _, _, hbu2, _⟩
    · rw [hbu1, hbu2] at hbeq; cases hbeq
    · rw [hbu1, hbu2] at hbeq; cases hbeq
    · rw [hbu1, hbu2] at hbeq; cases hbeq
    · rw [hbu1, hbu2] at hbeq; cases hbeq
    · rw [hbu1, hbu2] at hbeq; cases hbeq
      right; have : (b₂ : ℝ) + 1 ≤ ((φ.length + 3 : ℕ) : ℝ) := by exact_mod_cast hb22
      nlinarith
    · rw [hbu1, hbu2] at hbeq; cases hbeq
      exact hsame (hmin1.trans hmin2.symm) (hmax1.trans hmax2.symm)
    · rw [hbu1, hbu2] at hbeq; cases hbeq; omega
    · rw [hbu1, hbu2] at hbeq; cases hbeq; omega
  · -- `varUpL1` vs all 8
    have hs1 := varScale_pos φ.length i₁
    rcases hb2 with ⟨_, _, hbu2, _⟩ | ⟨_, _, _, hbu2, _⟩ | ⟨_, _, hbu2, _⟩ |
      ⟨_, _, _, _, _, hbu2, _⟩ |
      ⟨i₂, a₂, b₂, _, _, _, _, hab22, _, hbu2, _, hmax2⟩ |
      ⟨_, _, hbu2, _⟩ |
      ⟨i₂, j₂, k₂, _, hj2, hk2, _, _, hp2, hbu2, hmin2, hmax2⟩ |
      ⟨i₂, j₂, k₂, _, hj2, _, _, _, _, hbu2, _, hmax2⟩
    · rw [hbu1, hbu2] at hbeq; cases hbeq
    · rw [hbu1, hbu2] at hbeq; cases hbeq
    · rw [hbu1, hbu2] at hbeq; cases hbeq
    · rw [hbu1, hbu2] at hbeq; cases hbeq
    · rw [hbu1, hbu2] at hbeq; cases hbeq
      right; have hb2_le : (b₂ : ℝ) + 1 ≤ (j₁ : ℝ) + 3 := by
        have : b₂ + 1 ≤ j₁ + 3 := by omega
        exact_mod_cast this
      push_cast at hmax2; nlinarith only [hmin1, hmax2, hb2_le, hs1]
    · rw [hbu1, hbu2] at hbeq; cases hbeq; omega
    · rw [hbu1, hbu2] at hbeq; cases hbeq
      have hk_eq : k₁ = k₂ := by
        by_contra hne'; exact pathVar_ne_of_ne hvalid hj1 hk1 hk2 hne' (hp1.trans hp2.symm)
      subst hk_eq; exact hsame (hmin1.trans hmin2.symm) (hmax1.trans hmax2.symm)
    · rw [hbu1, hbu2] at hbeq; cases hbeq
      right; push_cast at hmin1; nlinarith only [hmin1, hmax2, hs1]
  · -- `varDownL1` vs all 8
    have hs1 := varScale_pos φ.length i₁
    rcases hb2 with ⟨_, _, hbu2, _⟩ | ⟨_, _, _, hbu2, _⟩ | ⟨_, _, hbu2, _⟩ |
      ⟨_, _, _, _, _, hbu2, _⟩ |
      ⟨i₂, a₂, b₂, _, _, _, hab21, _, _, hbu2, hmin2, _⟩ |
      ⟨_, _, hbu2, _⟩ |
      ⟨i₂, j₂, k₂, _, hj2, _, _, _, _, hbu2, hmin2, _⟩ |
      ⟨i₂, j₂, k₂, _, hj2, hk2, _, _, hp2, hbu2, hmin2, hmax2⟩
    · rw [hbu1, hbu2] at hbeq; cases hbeq
    · rw [hbu1, hbu2] at hbeq; cases hbeq
    · rw [hbu1, hbu2] at hbeq; cases hbeq
    · rw [hbu1, hbu2] at hbeq; cases hbeq
    · rw [hbu1, hbu2] at hbeq; cases hbeq
      left; have hb2_ge : (j₁ : ℝ) + 1 ≤ (b₂ : ℝ) := by
        have : j₁ + 1 ≤ b₂ := by omega
        exact_mod_cast this
      push_cast at hmin2; nlinarith only [hmax1, hmin2, hb2_ge, hs1]
    · rw [hbu1, hbu2] at hbeq; cases hbeq; omega
    · rw [hbu1, hbu2] at hbeq; cases hbeq
      left; push_cast at hmin2; nlinarith only [hmax1, hmin2, hs1]
    · rw [hbu1, hbu2] at hbeq; cases hbeq
      have hk_eq : k₁ = k₂ := by
        by_contra hne'; exact pathVar_ne_of_ne hvalid hj1 hk1 hk2 hne' (hp1.trans hp2.symm)
      subst hk_eq; exact hsame (hmin1.trans hmin2.symm) (hmax1.trans hmax2.symm)

private theorem no_par_L2 {φ : CNF ℕ} {σ : ℕ → Bool}
    (hvalid : φ.IsExactThreeDistinct) (hne : φ ≠ [])
    {u₁ v₁ u₂ v₂ : FwdVert} (hu1 : u₁.Valid φ) (hv1 : v₁.Valid φ)
    (hu2 : u₂.Valid φ) (hv2 : v₂.Valid φ)
    (hne2 : u₂ ≠ v₂)
    (hdist : ¬ ((u₁ = u₂ ∧ v₁ = v₂) ∨ (u₁ = v₂ ∧ v₁ = u₂)))
    (h1 : L2Spec φ σ u₁ v₁) (h2 : L2Spec φ σ u₂ v₂)
    (hl12 : (fvCoord φ σ u₁).2 = (fvCoord φ σ u₂).2) :
    max (fvY φ σ u₁) (fvY φ σ v₁) ≤ min (fvY φ σ u₂) (fvY φ σ v₂) ∨
    max (fvY φ σ u₂) (fvY φ σ v₂) ≤ min (fvY φ σ u₁) (fvY φ σ v₁) := by
  obtain ⟨hl1, hb1⟩ := h1
  obtain ⟨hl2, hb2⟩ := h2
  have hm_pos : 0 < φ.length := List.length_pos_of_ne_nil hne
  have hm1 : (1 : ℝ) ≤ (φ.length : ℝ) := by exact_mod_cast hm_pos
  have hK_eq : frameSpan φ.vars.length φ.length = φ.vars.length + φ.length + 2 := rfl
  have hne_o : fvL2Bucket φ σ u₁ ≠ .other := by
    rcases hb1 with ⟨_, _, h, _⟩ | ⟨_, _, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, _, _, _, h, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, _, _, _, _, _, _, _, h, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, h, _⟩ | ⟨_, _, _, _, _, h, _⟩ <;> simp [h]
  have hbeq : fvL2Bucket φ σ u₁ = fvL2Bucket φ σ u₂ :=
    fvL2Bucket_eq_of_fvL2_eq hvalid hne hu1 hu2 hl12 hne_o
  have hsame : ∀ {P : Prop},
      min (fvY φ σ u₁) (fvY φ σ v₁) = min (fvY φ σ u₂) (fvY φ σ v₂) →
      max (fvY φ σ u₁) (fvY φ σ v₁) = max (fvY φ σ u₂) (fvY φ σ v₂) → P := fun hmin hmax ↦
    (hdist (same_pair_of_same_L2 hvalid hne hu1 hv1 hu2 hv2 hl1 hl2 hl12 hmin hmax)).elim
  have hdisj_int : ∀ {c₁ c₂ : ℤ}, L2Bucket.int c₁ = L2Bucket.int c₂ → c₁ = c₂ := fun h ↦ by
    cases h; rfl
  have hm3 : (3 : ℝ) ≤ ((φ.length + 3 : ℕ) : ℝ) := by
    exact_mod_cast (show 3 ≤ φ.length + 3 by omega)
  have hstar_kill : ∀ {j k : ℕ} {a₁ b₁ a₂ b₂ : FwdVert}, a₂.Valid φ → b₂.Valid φ →
      a₂ ≠ b₂ → fvL2Bucket φ σ a₂ = .star j k → fvL2Bucket φ σ b₂ = .star j k →
      (∀ w : FwdVert, w.Valid φ → fvL2Bucket φ σ w = .star j k → w = a₁ ∨ w = b₁) →
      (a₁ = a₂ ∧ b₁ = b₂) ∨ (a₁ = b₂ ∧ b₁ = a₂) := by
    intro j k a₁ b₁ a₂ b₂ ha2 hb2 hne2' hba2 hbb2 htwo
    rcases htwo a₂ ha2 hba2 with rfl | rfl <;> rcases htwo b₂ hb2 hbb2 with rfl | rfl
    · exact (hne2' rfl).elim
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact (hne2' rfl).elim
  rcases hb1 with ⟨c₁, q₁, hbu1, hmin1, hmax1, hqc1⟩ |
    ⟨i₁, st₁, hi1, hbu1, hst1⟩ | ⟨i₁, hi1, hbu1, hmin1, hmax1⟩ |
    ⟨j₁, k₁, hj1, hk1, hr1, hbu1, hmin1, hmax1⟩ |
    ⟨i₁, a₁, b₁, hi1, _, _, hab11, hab12, ha12, hbu1, hmin1, hmax1⟩ |
    ⟨i₁, hi1, hbu1, hmin1, hmax1⟩ |
    ⟨i₁, j₁, k₁, hi1, hj1, hk1, hr1, hrt1, hp1, hbu1, hmin1, hmax1⟩ |
    ⟨i₁, j₁, k₁, hi1, hj1, hk1, hr1, hrt1, hp1, hbu1, hmin1, hmax1⟩ |
    ⟨j₁, k₁, _, _, _, hbu1, _, htwo1⟩
  · -- `intHalf2` vs all 9
    rcases hb2 with ⟨c₂, q₂, hbu2, hmin2, hmax2, _⟩ |
      ⟨i₂, st₂, hi2, hbu2, hst2⟩ | ⟨i₂, hi2, hbu2, hmin2, hmax2⟩ |
      ⟨j₂, k₂, hj2, _, _, hbu2, _, hmax2⟩ |
      ⟨_, _, _, _, _, _, _, _, _, hbu2, _⟩ | ⟨_, _, hbu2, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, hbu2, _⟩ | ⟨_, _, _, _, _, _, _, _, _, hbu2, _⟩ |
      ⟨_, _, _, _, _, hbu2, _⟩
    · by_cases hq : q₁ = q₂
      · subst hq; exact hsame (hmin1.trans hmin2.symm) (hmax1.trans hmax2.symm)
      · rcases lt_or_gt_of_ne hq with hlt | hgt
        · left; have : (q₁ : ℝ) + 1 ≤ (q₂ : ℝ) := (by exact_mod_cast hlt); linarith
        · right; have : (q₂ : ℝ) + 1 ≤ (q₁ : ℝ) := (by exact_mod_cast hgt); linarith
    · have hc := hdisj_int (hbu1.symm.trans (hbeq.trans hbu2))
      have hs2 := varScale_pos φ.length i₂; have hsb2 := varScale_mul_bound φ.length i₂
      rcases hqc1 with ⟨rfl, _⟩ | rfl | ⟨_, _, hc_ge, _⟩
      · left; cases st₂ <;> simp only [↓reduceIte, Bool.false_eq_true] at hst2 <;> nlinarith
      · right; cases st₂ <;> simp only [↓reduceIte, Bool.false_eq_true] at hst2 <;>
          (push_cast at hmin1; nlinarith)
      · omega
    · have hc := hdisj_int (hbu1.symm.trans (hbeq.trans hbu2))
      have hs2 := varScale_pos φ.length i₂
      rcases hqc1 with ⟨rfl, _⟩ | rfl | ⟨_, _, hc_ge, _⟩
      · left; nlinarith
      · right; push_cast at hmin1; linarith
      · omega
    · have hc := hdisj_int (hbu1.symm.trans (hbeq.trans hbu2))
      rcases hqc1 with ⟨rfl, hc_le⟩ | rfl | ⟨_, _, _, hq_cl⟩
      · omega
      · right; have : (j₂ : ℝ) + 1 ≤ (φ.length : ℝ) := by exact_mod_cast hj2
        push_cast at hmin1; linarith
      · right; have : 2 * (j₂ : ℝ) + 2 ≤ (q₁ : ℝ) := by exact_mod_cast hq_cl j₂ hj2 hc
        linarith
    · rw [hbu1, hbu2] at hbeq; cases hbeq
    · rw [hbu1, hbu2] at hbeq; cases hbeq
    · rw [hbu1, hbu2] at hbeq; cases hbeq
    · rw [hbu1, hbu2] at hbeq; cases hbeq
    · rw [hbu1, hbu2] at hbeq; cases hbeq
  · -- `intVar02` vs all 9
    have hs1 := varScale_pos φ.length i₁; have hsb1 := varScale_mul_bound φ.length i₁
    rcases hb2 with ⟨c₂, q₂, hbu2, hmin2, hmax2, hqc2⟩ |
      ⟨i₂, st₂, hi2, hbu2, hst2⟩ | ⟨i₂, hi2, hbu2, hmin2, hmax2⟩ |
      ⟨j₂, _, hj2, _, _, hbu2, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, hbu2, _⟩ | ⟨_, _, hbu2, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, hbu2, _⟩ | ⟨_, _, _, _, _, _, _, _, _, hbu2, _⟩ |
      ⟨_, _, _, _, _, hbu2, _⟩
    · have hc := hdisj_int (hbu1.symm.trans (hbeq.trans hbu2))
      rcases hqc2 with ⟨rfl, _⟩ | rfl | ⟨_, _, hc_ge, _⟩
      · right; cases st₁ <;> simp only [↓reduceIte, Bool.false_eq_true] at hst1 <;> nlinarith
      · left; cases st₁ <;> simp only [↓reduceIte, Bool.false_eq_true] at hst1 <;>
          (push_cast at hmin2; nlinarith)
      · omega
    · have hc := hdisj_int (hbu1.symm.trans (hbeq.trans hbu2))
      have hi_eq : i₁ = i₂ := by omega
      subst hi_eq
      cases st₁ <;> cases st₂ <;> simp only [↓reduceIte, Bool.false_eq_true] at hst1 hst2
      · exact hsame (hst1.1.trans hst2.1.symm) (hst1.2.trans hst2.2.symm)
      · left; linarith
      · right; linarith
      · exact hsame (hst1.1.trans hst2.1.symm) (hst1.2.trans hst2.2.symm)
    · left; have hs2 := varScale_pos φ.length i₂
      cases st₁ <;> simp only [↓reduceIte, Bool.false_eq_true] at hst1 <;> nlinarith
    · have hc := hdisj_int (hbu1.symm.trans (hbeq.trans hbu2)); omega
    · rw [hbu1, hbu2] at hbeq; cases hbeq
    · rw [hbu1, hbu2] at hbeq; cases hbeq
    · rw [hbu1, hbu2] at hbeq; cases hbeq
    · rw [hbu1, hbu2] at hbeq; cases hbeq
    · rw [hbu1, hbu2] at hbeq; cases hbeq
  · -- `intConnR` vs all 9
    have hs1 := varScale_pos φ.length i₁
    rcases hb2 with ⟨c₂, q₂, hbu2, hmin2, hmax2, hqc2⟩ |
      ⟨i₂, st₂, hi2, hbu2, hst2⟩ | ⟨i₂, hi2, hbu2, hmin2, hmax2⟩ |
      ⟨j₂, _, hj2, _, _, hbu2, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, hbu2, _⟩ | ⟨_, _, hbu2, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, hbu2, _⟩ | ⟨_, _, _, _, _, _, _, _, _, hbu2, _⟩ |
      ⟨_, _, _, _, _, hbu2, _⟩
    · have hc := hdisj_int (hbu1.symm.trans (hbeq.trans hbu2))
      rcases hqc2 with ⟨rfl, _⟩ | rfl | ⟨_, _, hc_ge, _⟩
      · right; nlinarith
      · left; push_cast at hmin2; linarith
      · omega
    · right; have hs2 := varScale_pos φ.length i₂; have hsb2 := varScale_mul_bound φ.length i₂
      cases st₂ <;> simp only [↓reduceIte, Bool.false_eq_true] at hst2 <;> nlinarith
    · have hc := hdisj_int (hbu1.symm.trans (hbeq.trans hbu2))
      have hi_eq : i₁ = i₂ := by omega
      subst hi_eq; exact hsame (hmin1.trans hmin2.symm) (hmax1.trans hmax2.symm)
    · have hc := hdisj_int (hbu1.symm.trans (hbeq.trans hbu2)); omega
    · rw [hbu1, hbu2] at hbeq; cases hbeq
    · rw [hbu1, hbu2] at hbeq; cases hbeq
    · rw [hbu1, hbu2] at hbeq; cases hbeq
    · rw [hbu1, hbu2] at hbeq; cases hbeq
    · rw [hbu1, hbu2] at hbeq; cases hbeq
  · -- `intClDown` vs all 9
    rcases hb2 with ⟨c₂, q₂, hbu2, hmin2, _, hqc2⟩ |
      ⟨i₂, _, hi2, hbu2, _⟩ | ⟨i₂, hi2, hbu2, _⟩ |
      ⟨j₂, k₂, hj2, hk2, hr2, hbu2, hmin2, hmax2⟩ |
      ⟨_, _, _, _, _, _, _, _, _, hbu2, _⟩ | ⟨_, _, hbu2, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, hbu2, _⟩ | ⟨_, _, _, _, _, _, _, _, _, hbu2, _⟩ |
      ⟨_, _, _, _, _, hbu2, _⟩
    · have hc := hdisj_int (hbu1.symm.trans (hbeq.trans hbu2))
      rcases hqc2 with ⟨rfl, hc_le⟩ | rfl | ⟨_, _, _, hq_cl⟩
      · omega
      · left; have : (j₁ : ℝ) + 1 ≤ (φ.length : ℝ) := by exact_mod_cast hj1
        push_cast at hmin2; linarith
      · left; have : 2 * (j₁ : ℝ) + 2 ≤ (q₂ : ℝ) := by exact_mod_cast hq_cl j₁ hj1 hc.symm
        linarith
    · have hc := hdisj_int (hbu1.symm.trans (hbeq.trans hbu2)); omega
    · have hc := hdisj_int (hbu1.symm.trans (hbeq.trans hbu2)); omega
    · have hc := hdisj_int (hbu1.symm.trans (hbeq.trans hbu2))
      have hj_eq : j₁ = j₂ := by omega
      subst hj_eq
      have hk_eq : k₁ = k₂ := pathRole_inj hk1 hk2 (hr1.trans hr2.symm)
      subst hk_eq; exact hsame (hmin1.trans hmin2.symm) (hmax1.trans hmax2.symm)
    · rw [hbu1, hbu2] at hbeq; cases hbeq
    · rw [hbu1, hbu2] at hbeq; cases hbeq
    · rw [hbu1, hbu2] at hbeq; cases hbeq
    · rw [hbu1, hbu2] at hbeq; cases hbeq
    · rw [hbu1, hbu2] at hbeq; cases hbeq
  · -- `varUnitL2` vs all 9
    have hs1 := varScale_pos φ.length i₁
    rcases hb2 with ⟨_, _, hbu2, _⟩ | ⟨_, _, _, hbu2, _⟩ | ⟨_, _, hbu2, _⟩ |
      ⟨_, _, _, _, _, hbu2, _⟩ |
      ⟨i₂, a₂, b₂, _, _, _, _, _, _, hbu2, hmin2, hmax2⟩ |
      ⟨i₂, _, hbu2, hmin2, _⟩ |
      ⟨i₂, j₂, k₂, _, hj2, _, _, _, _, hbu2, hmin2, _⟩ |
      ⟨i₂, j₂, k₂, _, hj2, _, _, _, _, hbu2, _, hmax2⟩ |
      ⟨_, _, _, _, _, hbu2, _⟩
    · rw [hbu1, hbu2] at hbeq; cases hbeq
    · rw [hbu1, hbu2] at hbeq; cases hbeq
    · rw [hbu1, hbu2] at hbeq; cases hbeq
    · rw [hbu1, hbu2] at hbeq; cases hbeq
    · rw [hbu1, hbu2] at hbeq; cases hbeq
      by_cases ha : a₁ = a₂
      · subst ha; exact hsame (hmin1.trans hmin2.symm) (hmax1.trans hmax2.symm)
      · rcases lt_or_gt_of_ne ha with hlt | hgt
        · left; have : (a₁ : ℝ) + 1 ≤ (a₂ : ℝ) := (by exact_mod_cast hlt); nlinarith
        · right; have : (a₂ : ℝ) + 1 ≤ (a₁ : ℝ) := (by exact_mod_cast hgt); nlinarith
    · rw [hbu1, hbu2] at hbeq; cases hbeq
      left; have : (a₁ : ℝ) + 1 ≤ ((φ.length + 3 : ℕ) : ℝ) := by exact_mod_cast ha12
      nlinarith
    · rw [hbu1, hbu2] at hbeq; cases hbeq
      left; have : (a₁ : ℝ) + 1 ≤ (j₂ : ℝ) + 3 := by
        have : a₁ + 1 ≤ j₂ + 3 := by omega
        exact_mod_cast this
      push_cast at hmax1; nlinarith
    · rw [hbu1, hbu2] at hbeq; cases hbeq
      right; have : (j₂ : ℝ) + 1 ≤ (a₁ : ℝ) := by
        have : j₂ + 1 ≤ a₁ := by omega
        exact_mod_cast this
      push_cast at hmin1; nlinarith
    · rw [hbu1, hbu2] at hbeq; cases hbeq
  · -- `varConnL` vs all 9
    have hs1 := varScale_pos φ.length i₁
    rcases hb2 with ⟨_, _, hbu2, _⟩ | ⟨_, _, _, hbu2, _⟩ | ⟨_, _, hbu2, _⟩ |
      ⟨_, _, _, _, _, hbu2, _⟩ |
      ⟨i₂, a₂, b₂, _, _, _, _, _, ha22, hbu2, _, hmax2⟩ |
      ⟨i₂, _, hbu2, hmin2, hmax2⟩ |
      ⟨_, j₂, _, _, hj2, _, _, _, _, hbu2, _⟩ |
      ⟨_, j₂, _, _, hj2, _, _, _, _, hbu2, _⟩ |
      ⟨_, _, _, _, _, hbu2, _⟩
    · rw [hbu1, hbu2] at hbeq; cases hbeq
    · rw [hbu1, hbu2] at hbeq; cases hbeq
    · rw [hbu1, hbu2] at hbeq; cases hbeq
    · rw [hbu1, hbu2] at hbeq; cases hbeq
    · rw [hbu1, hbu2] at hbeq; cases hbeq
      right; have : (a₂ : ℝ) + 1 ≤ ((φ.length + 3 : ℕ) : ℝ) := by exact_mod_cast ha22
      nlinarith
    · rw [hbu1, hbu2] at hbeq; cases hbeq
      exact hsame (hmin1.trans hmin2.symm) (hmax1.trans hmax2.symm)
    · rw [hbu1, hbu2] at hbeq; cases hbeq; omega
    · rw [hbu1, hbu2] at hbeq; cases hbeq; omega
    · rw [hbu1, hbu2] at hbeq; cases hbeq
  · -- `varUpL2` vs all 9
    have hs1 := varScale_pos φ.length i₁
    rcases hb2 with ⟨_, _, hbu2, _⟩ | ⟨_, _, _, hbu2, _⟩ | ⟨_, _, hbu2, _⟩ |
      ⟨_, _, _, _, _, hbu2, _⟩ |
      ⟨i₂, a₂, b₂, _, _, _, _, hab22, _, hbu2, _, hmax2⟩ |
      ⟨_, _, hbu2, _⟩ |
      ⟨i₂, j₂, k₂, _, hj2, hk2, _, _, hp2, hbu2, hmin2, hmax2⟩ |
      ⟨i₂, j₂, k₂, _, hj2, _, _, _, _, hbu2, _, hmax2⟩ |
      ⟨_, _, _, _, _, hbu2, _⟩
    · rw [hbu1, hbu2] at hbeq; cases hbeq
    · rw [hbu1, hbu2] at hbeq; cases hbeq
    · rw [hbu1, hbu2] at hbeq; cases hbeq
    · rw [hbu1, hbu2] at hbeq; cases hbeq
    · rw [hbu1, hbu2] at hbeq; cases hbeq
      right; have ha2_le : (a₂ : ℝ) + 1 ≤ (j₁ : ℝ) + 3 := by
        have : a₂ + 1 ≤ j₁ + 3 := by omega
        exact_mod_cast this
      push_cast at hmax2; nlinarith only [hmin1, hmax2, ha2_le, hs1]
    · rw [hbu1, hbu2] at hbeq; cases hbeq; omega
    · rw [hbu1, hbu2] at hbeq; cases hbeq
      have hk_eq : k₁ = k₂ := by
        by_contra hne'; exact pathVar_ne_of_ne hvalid hj1 hk1 hk2 hne' (hp1.trans hp2.symm)
      subst hk_eq; exact hsame (hmin1.trans hmin2.symm) (hmax1.trans hmax2.symm)
    · rw [hbu1, hbu2] at hbeq; cases hbeq
      right; push_cast at hmin1; nlinarith only [hmin1, hmax2, hs1]
    · rw [hbu1, hbu2] at hbeq; cases hbeq
  · -- `varDownL2` vs all 9
    have hs1 := varScale_pos φ.length i₁
    rcases hb2 with ⟨_, _, hbu2, _⟩ | ⟨_, _, _, hbu2, _⟩ | ⟨_, _, hbu2, _⟩ |
      ⟨_, _, _, _, _, hbu2, _⟩ |
      ⟨i₂, a₂, b₂, _, _, _, hab21, _, _, hbu2, hmin2, _⟩ |
      ⟨_, _, hbu2, _⟩ |
      ⟨i₂, j₂, k₂, _, hj2, _, _, _, _, hbu2, hmin2, _⟩ |
      ⟨i₂, j₂, k₂, _, hj2, hk2, _, _, hp2, hbu2, hmin2, hmax2⟩ |
      ⟨_, _, _, _, _, hbu2, _⟩
    · rw [hbu1, hbu2] at hbeq; cases hbeq
    · rw [hbu1, hbu2] at hbeq; cases hbeq
    · rw [hbu1, hbu2] at hbeq; cases hbeq
    · rw [hbu1, hbu2] at hbeq; cases hbeq
    · rw [hbu1, hbu2] at hbeq; cases hbeq
      left; have ha2_ge : (j₁ : ℝ) + 1 ≤ (a₂ : ℝ) := by
        have : j₁ + 1 ≤ a₂ := by omega
        exact_mod_cast this
      push_cast at hmin2; nlinarith only [hmax1, hmin2, ha2_ge, hs1]
    · rw [hbu1, hbu2] at hbeq; cases hbeq; omega
    · rw [hbu1, hbu2] at hbeq; cases hbeq
      left; push_cast at hmin2; nlinarith only [hmax1, hmin2, hs1]
    · rw [hbu1, hbu2] at hbeq; cases hbeq
      have hk_eq : k₁ = k₂ := by
        by_contra hne'; exact pathVar_ne_of_ne hvalid hj1 hk1 hk2 hne' (hp1.trans hp2.symm)
      subst hk_eq; exact hsame (hmin1.trans hmin2.symm) (hmax1.trans hmax2.symm)
    · rw [hbu1, hbu2] at hbeq; cases hbeq
  · -- `starL2`
    have hbu2 : fvL2Bucket φ σ u₂ = .star j₁ k₁ := hbeq.symm.trans hbu1
    have hbv2 : fvL2Bucket φ σ v₂ = .star j₁ k₁ :=
      (fvL2Bucket_eq_of_fvL2_eq hvalid hne hu2 hv2 hl2 (by simp [hbu2])).symm.trans hbu2
    exact (hdist (hstar_kill hu2 hv2 hne2 hbu2 hbv2 htwo1)).elim

/-! ### Main Forward Completeness Theorem -/

/-- **Forward completeness of `tarGraphCore`** (`thm:hard`, Section 3 & Appendix E of
`arXiv:1908.06504`): if a valid nonempty `EUThreeSAT` formula `φ` is satisfiable, then
`tarGraphCore φ` admits a straight-line drawing with `totalAngularResolution ≥ π / 3`. -/
theorem tarGraphCore_complete {φ : CNF ℕ}
    (hvalid : φ.IsExactThreeDistinct) (hne : φ ≠ []) (hsat : φ.Satisfiable) :
    tarGraphCore φ ∈ HasTARGeSixty := by
  obtain ⟨σ, hσ⟩ := hsat
  have hdec : ∀ v : {v // v ∈ (tarGraphCore φ).vertices},
      ∃ fv : FwdVert, fv.Valid φ ∧ fvToNat fv = v.1 ∧ fwdCoord φ σ v = fvCoord φ σ fv := fun v ↦ by
    obtain ⟨fv, hfv, hnat⟩ := decodeVert_of_mem hvalid v.2
    refine ⟨fv, hfv, hnat, ?_⟩
    have : v = ⟨fvToNat fv, hnat ▸ v.2⟩ := Subtype.ext hnat.symm
    rw [this, fwdCoord_fvToNat]
  have hadj_spec : ∀ {u v : {v // v ∈ (tarGraphCore φ).vertices}} {fu fv : FwdVert},
      fu.Valid φ → fv.Valid φ → fvToNat fu = u.1 → fvToNat fv = v.1 →
      (tarGraphCore φ).induced.Adj u v →
      HorizSpec φ σ fu fv ∨ L1Spec φ σ fu fv ∨ L2Spec φ σ fu fv := by
    intro u v fu fv hfu hfv hu_nat hv_nat hadj
    rw [Cslib.Complexity.Graph.induced_adj, Cslib.Complexity.Graph.toSimpleGraph_adj] at hadj
    rcases hadj.2 with hdir | hrev
    · rw [← hu_nat, ← hv_nat] at hdir
      exact dirEdge_classify hvalid hne hσ hfu hfv hdir
    · rw [← hu_nat, ← hv_nat] at hrev
      rcases dirEdge_classify hvalid hne hσ hfv hfu hrev with hH | hL1 | hL2
      · exact Or.inl (horizSpec_symm hvalid hne hfv hfu hH)
      · exact Or.inr (Or.inl (l1Spec_symm hvalid hne hfv hfu hL1))
      · exact Or.inr (Or.inr (l2Spec_symm hvalid hne hfv hfu hL2))
  have hspec_H : ∀ {fu fv : FwdVert}, fu.Valid φ → fv.Valid φ → fu ≠ fv →
      (HorizSpec φ σ fu fv ∨ L1Spec φ σ fu fv ∨ L2Spec φ σ fu fv) →
      fvY φ σ fu = fvY φ σ fv → HorizSpec φ σ fu fv := by
    intro fu fv hfu hfv hne' hsp hy
    rcases hsp with hH | hL1 | hL2
    · exact hH
    · exfalso; apply hne'; apply fvCoord_injective hvalid hne hfu hfv
      refine Prod.ext hL1.1 ?_; rw [fvY_eq_half_sub, fvY_eq_half_sub] at hy; linarith [hL1.1]
    · exfalso; apply hne'; apply fvCoord_injective hvalid hne hfu hfv
      refine Prod.ext ?_ hL2.1; rw [fvY_eq_half_sub, fvY_eq_half_sub] at hy; linarith [hL2.1]
  have hspec_L1 : ∀ {fu fv : FwdVert}, fu.Valid φ → fv.Valid φ → fu ≠ fv →
      (HorizSpec φ σ fu fv ∨ L1Spec φ σ fu fv ∨ L2Spec φ σ fu fv) →
      (fvCoord φ σ fu).1 = (fvCoord φ σ fv).1 → L1Spec φ σ fu fv := by
    intro fu fv hfu hfv hne' hsp hl1
    rcases hsp with hH | hL1 | hL2
    · exfalso; apply hne'; apply fvCoord_injective hvalid hne hfu hfv
      refine Prod.ext hl1 ?_; have := hH.1; rw [fvY_eq_half_sub, fvY_eq_half_sub] at this; linarith
    · exact hL1
    · exfalso; apply hne'; apply fvCoord_injective hvalid hne hfu hfv
      exact Prod.ext hl1 hL2.1
  have hspec_L2 : ∀ {fu fv : FwdVert}, fu.Valid φ → fv.Valid φ → fu ≠ fv →
      (HorizSpec φ σ fu fv ∨ L1Spec φ σ fu fv ∨ L2Spec φ σ fu fv) →
      (fvCoord φ σ fu).2 = (fvCoord φ σ fv).2 → L2Spec φ σ fu fv := by
    intro fu fv hfu hfv hne' hsp hl2
    rcases hsp with hH | hL1 | hL2
    · exfalso; apply hne'; apply fvCoord_injective hvalid hne hfu hfv
      refine Prod.ext ?_ hl2; have := hH.1; rw [fvY_eq_half_sub, fvY_eq_half_sub] at this; linarith
    · exfalso; apply hne'; apply fvCoord_injective hvalid hne hfu hfv
      exact Prod.ext hL1.1 hl2
    · exact hL2
  have hres := tar_ge_pi_div_three_of_grid3 (G := (tarGraphCore φ).induced)
    (fwdCoord φ σ) (fwdCoord_injective hvalid hne) ?_ ?_ ?_
  · exact ⟨_, hres.1, hres.2⟩
  · -- `(P2)`: every edge lies on a `{0°, +60°, -60°}` line
    intro u v huv
    obtain ⟨fu, hfu, hu_nat, huc⟩ := hdec u
    obtain ⟨fv, hfv, hv_nat, hvc⟩ := hdec v
    rw [huc, hvc]
    rcases hadj_spec hfu hfv hu_nat hv_nat huv with hH | hL1 | hL2
    · exact Or.inl hH.1
    · exact Or.inr (Or.inl hL1.1)
    · exact Or.inr (Or.inr hL2.1)
  · -- `(P3)`: no vertex strictly between edge endpoints
    intro u v huv w
    obtain ⟨fu, hfu, hu_nat, huc⟩ := hdec u
    obtain ⟨fv, hfv, hv_nat, hvc⟩ := hdec v
    obtain ⟨fw, hfw, _, hwc⟩ := hdec w
    have hne_fv : fu ≠ fv := fun h ↦
      huv.ne (Subtype.ext (hu_nat.symm.trans (congrArg fvToNat h |>.trans hv_nat)))
    have hsp := hadj_spec hfu hfv hu_nat hv_nat huv
    rw [huc, hvc, hwc]
    refine ⟨fun hcy hyw ↦ no_vert_H hvalid hne hfu hfw (hspec_H hfu hfv hne_fv hsp hcy) hyw,
      fun hcl1 hl1w ↦ no_vert_L1 hvalid hne hfu hfw (hspec_L1 hfu hfv hne_fv hsp hcl1) hl1w,
      fun hcl2 hl2w ↦ no_vert_L2 hvalid hne hfu hfw (hspec_L2 hfu hfv hne_fv hsp hcl2) hl2w⟩
  · -- `(P4)`: no two distinct parallel edges overlap
    intro u₁ v₁ u₂ v₂ h₁ h₂ hne_e
    obtain ⟨fu1, hfu1, hu1_nat, huc1⟩ := hdec u₁
    obtain ⟨fv1, hfv1, hv1_nat, hvc1⟩ := hdec v₁
    obtain ⟨fu2, hfu2, hu2_nat, huc2⟩ := hdec u₂
    obtain ⟨fv2, hfv2, hv2_nat, hvc2⟩ := hdec v₂
    have hne1 : fu1 ≠ fv1 := fun h ↦
      h₁.ne (Subtype.ext (hu1_nat.symm.trans (congrArg fvToNat h |>.trans hv1_nat)))
    have hne2 : fu2 ≠ fv2 := fun h ↦
      h₂.ne (Subtype.ext (hu2_nat.symm.trans (congrArg fvToNat h |>.trans hv2_nat)))
    have hdist : ¬ ((fu1 = fu2 ∧ fv1 = fv2) ∨ (fu1 = fv2 ∧ fv1 = fu2)) := by
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · have e1 : u₁ = u₂ := Subtype.ext (hu1_nat.symm.trans hu2_nat)
        have e2 : v₁ = v₂ := Subtype.ext (hv1_nat.symm.trans hv2_nat)
        subst e1; subst e2; exact hne_e rfl
      · have e1 : u₁ = v₂ := Subtype.ext (hu1_nat.symm.trans hv2_nat)
        have e2 : v₁ = u₂ := Subtype.ext (hv1_nat.symm.trans hu2_nat)
        subst e1; subst e2; exact hne_e (Sym2.eq_swap)
    have hsp1 := hadj_spec hfu1 hfv1 hu1_nat hv1_nat h₁
    have hsp2 := hadj_spec hfu2 hfv2 hu2_nat hv2_nat h₂
    rw [huc1, hvc1, huc2, hvc2]
    refine ⟨fun hy1 hy2 hy12 ↦ no_par_H hvalid hne hfu1 hfv1 hfu2 hfv2 hne1 hne2 hdist
        (hspec_H hfu1 hfv1 hne1 hsp1 hy1) (hspec_H hfu2 hfv2 hne2 hsp2 hy2) hy12,
      fun hl1 hl2 hl12 ↦ no_par_L1 hvalid hne hfu1 hfv1 hfu2 hfv2 hdist
        (hspec_L1 hfu1 hfv1 hne1 hsp1 hl1) (hspec_L1 hfu2 hfv2 hne2 hsp2 hl2) hl12,
      fun hl1 hl2 hl12 ↦ no_par_L2 hvalid hne hfu1 hfv1 hfu2 hfv2 hne2 hdist
        (hspec_L2 hfu1 hfv1 hne1 hsp1 hl1) (hspec_L2 hfu2 hfv2 hne2 hsp2 hl2) hl12⟩

end ForwardCompleteness

end Papers.arxiv_1908_06504
