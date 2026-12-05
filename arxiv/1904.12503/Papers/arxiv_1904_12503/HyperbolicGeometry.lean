module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Bläsius, Philipp Fischbeck, Tobias
   Friedrich, Maximilian Katzmann, "Solving Vertex Cover in Polynomial Time on Hyperbolic Random
   Graphs", arXiv:1904.12503, https://arxiv.org/abs/1904.12503. Original paper copyright (c)
   2019 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1904_12503.Defs

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Hyperbolic Polar Geometry and Asymptotic Angle Bounds

This module proves the deterministic hyperbolic geometry and trigonometric/hyperbolic asymptotic
angle bounds of Bläsius–Fischbeck–Friedrich–Katzmann (`arXiv:1904.12503`, Sections 2, 3.1, 3.2):

1. Exact equivalence `hypDist u v ≤ R ↔ angularDist u.φ v.φ ≤ maxAngle R u.r v.r` and
   monotonicity `maxAngle R r₁ r₂ ≤ maxAngle R r₁ r₁` for `r₁ ≤ r₂`.
2. **Unnamed Lemma (`hyperbolic_vertex_cover_arxiv.tex:649-665`)**: `G^S` is a supergraph of `G`
   (`hrgGraph_le_circularArcSupergraph`).
3. **Lemma `lem:domination-angle` (`hyperbolic_vertex_cover_arxiv.tex:470-505`)**: exact
   characterization `v ∈ domArea R u ↔ u.r ≤ v.r ∧ angularDist u.φ v.φ ≤ maxAngle R u.r R -
   maxAngle R v.r R` (for `0 < u.r ≤ R`) and asymptotic expansion of `δ(r(u), r(v))`.
4. Sharp upper and lower exponential bounds on `maxAngle R r x`.

## Main results

* `Papers.arxiv_1904_12503.hypDist_le_iff_angularDist_le_maxAngle`
* `Papers.arxiv_1904_12503.hrgGraph_le_circularArcSupergraph`
* `Papers.arxiv_1904_12503.mem_domArea_iff`
* `Papers.arxiv_1904_12503.domination_angle_asymptotic`
* `Papers.arxiv_1904_12503.maxAngle_diag_le`
* `Papers.arxiv_1904_12503.maxAngle_le_exp`
* `Papers.arxiv_1904_12503.maxAngle_ge_exp_of_ge`
-/

public section

namespace Papers.arxiv_1904_12503

open Filter Real

/-! ### Exact Hyperbolic Law of Cosines and `maxAngle` Identities -/

lemma maxAngle_nonneg (R r₁ r₂ : ℝ) : 0 ≤ maxAngle R r₁ r₂ := by
  simp_rw [maxAngle_eq_ite]
  split_ifs
  · exact Real.pi_pos.le
  · exact Real.arccos_nonneg _

lemma maxAngle_le_pi (R r₁ r₂ : ℝ) : maxAngle R r₁ r₂ ≤ Real.pi := by
  simp_rw [maxAngle_eq_ite]
  split_ifs
  · exact le_rfl
  · exact Real.arccos_le_pi _

lemma maxAngle_comm (R r₁ r₂ : ℝ) : maxAngle R r₁ r₂ = maxAngle R r₂ r₁ := by
  simp only [maxAngle_eq_ite, add_comm r₁ r₂, mul_comm (cosh r₁), mul_comm (sinh r₁)]

/-- Core argument of `arccos` in `maxAngle R r₁ r₂` lies in `[-1, 1]` whenever `0 ≤ r₁, r₂ ≤ R`
and `R < r₁ + r₂`. -/
lemma maxAngle_arg_mem_Icc {R r₁ r₂ : ℝ} (_hr₁ : 0 ≤ r₁) (hr₁R : r₁ ≤ R)
    (_hr₂ : 0 ≤ r₂) (hr₂R : r₂ ≤ R) (hsum : R < r₁ + r₂) :
    (cosh r₁ * cosh r₂ - cosh R) / (sinh r₁ * sinh r₂) ∈ Set.Icc (-1 : ℝ) 1 := by
  have hr₁_pos : 0 < r₁ := by linarith
  have hr₂_pos : 0 < r₂ := by linarith
  have hs1 : 0 < sinh r₁ := sinh_pos_iff.mpr hr₁_pos
  have hs2 : 0 < sinh r₂ := sinh_pos_iff.mpr hr₂_pos
  have hprod : 0 < sinh r₁ * sinh r₂ := mul_pos hs1 hs2
  constructor
  · rw [le_div_iff₀ hprod, neg_one_mul]
    have h1 : cosh R < cosh (r₁ + r₂) := by
      rw [cosh_lt_cosh, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      exact hsum
    rw [cosh_add] at h1
    linarith
  · rw [div_le_iff₀ hprod, one_mul]
    have h2 : cosh (r₁ - r₂) ≤ cosh R := by
      rw [cosh_le_cosh, abs_of_nonneg (show 0 ≤ R by linarith), abs_le]
      constructor <;> linarith
    rw [cosh_sub] at h2
    linarith

lemma maxAngle_lt_pi {R r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₁R : r₁ ≤ R)
    (hr₂ : 0 ≤ r₂) (hr₂R : r₂ ≤ R) (hsum : R < r₁ + r₂) :
    maxAngle R r₁ r₂ < Real.pi := by
  simp_rw [maxAngle_eq_ite]
  rw [ite_eq_right (fun h => absurd h (not_le.mpr hsum))]
  have hr₁_pos : 0 < r₁ := by linarith
  have hr₂_pos : 0 < r₂ := by linarith
  have hprod : 0 < sinh r₁ * sinh r₂ :=
    mul_pos (sinh_pos_iff.mpr hr₁_pos) (sinh_pos_iff.mpr hr₂_pos)
  have hgt : (-1 : ℝ) < (cosh r₁ * cosh r₂ - cosh R) / (sinh r₁ * sinh r₂) := by
    rw [lt_div_iff₀ hprod, neg_one_mul]
    have h1 : cosh R < cosh (r₁ + r₂) := by
      rw [cosh_lt_cosh, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      exact hsum
    rw [cosh_add] at h1
    linarith
  rw [← Real.arccos_neg_one]
  exact Real.strictAntiOn_arccos ⟨by linarith, by linarith⟩
    (maxAngle_arg_mem_Icc hr₁ hr₁R hr₂ hr₂R hsum) hgt

lemma maxAngle_pos {R r₁ r₂ : ℝ} (hR : 0 < R) (hr₁ : 0 ≤ r₁) (hr₁R : r₁ ≤ R)
    (hr₂ : 0 ≤ r₂) (hr₂R : r₂ ≤ R) (hdiff : |r₁ - r₂| < R) :
    0 < maxAngle R r₁ r₂ := by
  simp_rw [maxAngle_eq_ite]
  split_ifs with hsum
  · exact Real.pi_pos
  · push Not at hsum
    have hr₁_pos : 0 < r₁ := by linarith
    have hr₂_pos : 0 < r₂ := by linarith
    have hprod : 0 < sinh r₁ * sinh r₂ :=
      mul_pos (sinh_pos_iff.mpr hr₁_pos) (sinh_pos_iff.mpr hr₂_pos)
    have hlt : (cosh r₁ * cosh r₂ - cosh R) / (sinh r₁ * sinh r₂) < 1 := by
      rw [div_lt_iff₀ hprod, one_mul]
      have h2 : cosh (r₁ - r₂) < cosh R := by
        rw [cosh_lt_cosh, abs_of_nonneg hR.le]
        exact hdiff
      rw [cosh_sub] at h2
      linarith
    rw [← Real.arccos_one]
    exact Real.strictAntiOn_arccos (maxAngle_arg_mem_Icc hr₁ hr₁R hr₂ hr₂R hsum)
      ⟨by linarith, le_rfl⟩ hlt

/-- **Exact connection-angle characterization**: for `0 < R` and `0 ≤ u.r, v.r ≤ R`,
`hypDist u v ≤ R` if and only if `angularDist u.φ v.φ ≤ maxAngle R u.r v.r`. -/
theorem hypDist_le_iff_angularDist_le_maxAngle {R : ℝ} (hR : 0 < R) {u v : PolarPoint}
    (hu : 0 ≤ u.r ∧ u.r ≤ R) (hv : 0 ≤ v.r ∧ v.r ≤ R) :
    hypDist u v ≤ R ↔ angularDist u.φ v.φ ≤ maxAngle R u.r v.r := by
  have harg_ge_one : 1 ≤ cosh u.r * cosh v.r - sinh u.r * sinh v.r * cos (angularDist u.φ v.φ) := by
    have hsh : 0 ≤ sinh u.r * sinh v.r :=
      mul_nonneg (sinh_nonneg_iff.mpr hu.1) (sinh_nonneg_iff.mpr hv.1)
    have h1 : 1 ≤ cosh (u.r - v.r) := Real.one_le_cosh _
    rw [cosh_sub] at h1
    nlinarith [Real.cos_le_one (angularDist u.φ v.φ)]
  have hdist_iff : hypDist u v ≤ R ↔
      cosh u.r * cosh v.r - sinh u.r * sinh v.r * cos (angularDist u.φ v.φ) ≤ cosh R := by
    simp_rw [hypDist_eq_arcosh]
    conv_lhs => rw [← Real.arcosh_cosh hR.le]
    exact Real.arcosh_le_arcosh (lt_of_lt_of_le zero_lt_one harg_ge_one)
      (lt_of_lt_of_le zero_lt_one (Real.one_le_cosh R))
  rw [hdist_iff]
  simp_rw [maxAngle_eq_ite]
  split_ifs with hsum
  · constructor
    · intro _; exact angularDist_le_pi u.φ v.φ
    · intro _
      have hsh : 0 ≤ sinh u.r * sinh v.r :=
        mul_nonneg (sinh_nonneg_iff.mpr hu.1) (sinh_nonneg_iff.mpr hv.1)
      have hle : cosh (u.r + v.r) ≤ cosh R := by
        rw [cosh_le_cosh, abs_of_nonneg (by linarith), abs_of_nonneg hR.le]; exact hsum
      rw [cosh_add] at hle
      nlinarith [Real.neg_one_le_cos (angularDist u.φ v.φ)]
  · push Not at hsum
    have hu_pos : 0 < u.r := by linarith
    have hv_pos : 0 < v.r := by linarith
    have hprod : 0 < sinh u.r * sinh v.r :=
      mul_pos (sinh_pos_iff.mpr hu_pos) (sinh_pos_iff.mpr hv_pos)
    set A := (cosh u.r * cosh v.r - cosh R) / (sinh u.r * sinh v.r)
    have hA : A ∈ Set.Icc (-1 : ℝ) 1 := maxAngle_arg_mem_Icc hu.1 hu.2 hv.1 hv.2 hsum
    have hlin : cosh u.r * cosh v.r - sinh u.r * sinh v.r * cos (angularDist u.φ v.φ) ≤ cosh R ↔
        A ≤ cos (angularDist u.φ v.φ) := by
      dsimp only [A]
      rw [div_le_iff₀ hprod]
      constructor <;> intro h <;> linarith
    rw [hlin]
    constructor
    · intro hle
      have := Real.arccos_le_arccos hle
      rwa [Real.arccos_cos (angularDist_nonneg _ _) (angularDist_le_pi _ _)] at this
    · intro hle
      have := Real.cos_le_cos_of_nonneg_of_le_pi (angularDist_nonneg _ _) (Real.arccos_le_pi A) hle
      rwa [Real.cos_arccos hA.1 hA.2] at this

/-- Algebraic monotonicity of `maxAngle`: for `0 ≤ r₁ ≤ r₂ ≤ R`,
`maxAngle R r₁ r₂ ≤ maxAngle R r₁ r₁`. -/
theorem maxAngle_le_self_of_le {R r₁ r₂ : ℝ} (hR : 0 < R) (hr₁ : 0 ≤ r₁) (h12 : r₁ ≤ r₂)
    (hr₂R : r₂ ≤ R) :
    maxAngle R r₁ r₂ ≤ maxAngle R r₁ r₁ := by
  simp_rw [maxAngle_eq_ite]
  by_cases h1 : r₁ + r₂ ≤ R
  · have h1' : r₁ + r₁ ≤ R := by linarith
    simp only [h1, h1', ↓reduceIte, le_refl]
  · by_cases h2 : r₁ + r₁ ≤ R
    · rw [ite_eq_right (fun h => absurd h h1)]
      simp only [h2, ↓reduceIte]
      exact Real.arccos_le_pi _
    · rw [ite_eq_right (fun h => absurd h h1), ite_eq_right (fun h => absurd h h2)]
      push Not at h1 h2
      have hr₁_pos : 0 < r₁ := by linarith
      have hr₂_pos : 0 < r₂ := by linarith
      have hs1 : 0 < sinh r₁ := sinh_pos_iff.mpr hr₁_pos
      have hs2 : 0 < sinh r₂ := sinh_pos_iff.mpr hr₂_pos
      refine Real.arccos_le_arccos ?_
      rw [div_le_div_iff₀ (mul_pos hs1 hs1) (mul_pos hs1 hs2)]
      -- Reduces to `cosh r₁ * sinh (r₂ - r₁) ≤ cosh R * (sinh r₂ - sinh r₁)`
      have hident : (cosh r₁ * cosh r₁ - cosh R) * (sinh r₁ * sinh r₂) -
          (cosh r₁ * cosh r₂ - cosh R) * (sinh r₁ * sinh r₁) =
          sinh r₁ * (cosh R * (sinh r₁ - sinh r₂) - cosh r₁ * sinh (r₁ - r₂)) := by
        rw [sinh_sub]; ring
      have hpos_rhs : 0 ≤ cosh R * (sinh r₂ - sinh r₁) - cosh r₁ * sinh (r₂ - r₁) := by
        have hsub_sinh : sinh r₂ - sinh r₁ =
            2 * cosh ((r₂ + r₁) / 2) * sinh ((r₂ - r₁) / 2) := by
          have ha := Real.sinh_add ((r₂ + r₁) / 2) ((r₂ - r₁) / 2)
          have hb := Real.sinh_sub ((r₂ + r₁) / 2) ((r₂ - r₁) / 2)
          rw [show (r₂ + r₁) / 2 + (r₂ - r₁) / 2 = r₂ by ring] at ha
          rw [show (r₂ + r₁) / 2 - (r₂ - r₁) / 2 = r₁ by ring] at hb
          linarith
        have hsinh_double : sinh (r₂ - r₁) =
            2 * sinh ((r₂ - r₁) / 2) * cosh ((r₂ - r₁) / 2) := by
          have := sinh_two_mul ((r₂ - r₁) / 2)
          rw [show 2 * ((r₂ - r₁) / 2) = r₂ - r₁ by ring] at this
          exact this
        rw [hsub_sinh, hsinh_double]
        have hsh_nn : 0 ≤ sinh ((r₂ - r₁) / 2) := sinh_nonneg_iff.mpr (by linarith)
        have hch_R : cosh r₁ ≤ cosh R := by
          rw [cosh_le_cosh, abs_of_nonneg hr₁, abs_of_nonneg hR.le]; linarith
        have hch_mid : cosh ((r₂ - r₁) / 2) ≤ cosh ((r₂ + r₁) / 2) := by
          rw [cosh_le_cosh, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
        have hmul := mul_le_mul hch_R hch_mid (cosh_pos _).le (cosh_pos _).le
        nlinarith
      have hsinh_neg : sinh (r₁ - r₂) = -sinh (r₂ - r₁) := by
        rw [← sinh_neg]; congr 1; ring
      rw [hsinh_neg] at hident
      have hprod : 0 ≤ sinh r₁ * (cosh R * (sinh r₂ - sinh r₁) - cosh r₁ * sinh (r₂ - r₁)) :=
        mul_nonneg hs1.le hpos_rhs
      linarith

/-- **Unnamed Lemma (`hyperbolic_vertex_cover_arxiv.tex:649-665`)**: `G^S` is a supergraph of `G`
whenever all vertex coordinates lie in `B_O(R)`. -/
theorem hrgGraph_le_circularArcSupergraph {R : ℝ} (hR : 0 < R) {n : ℕ}
    {coords : Fin n → PolarPoint} (hcoords : ∀ v, InDisk R (coords v)) :
    hrgGraph R coords ≤ circularArcSupergraph R coords := by
  intro u v ⟨hne, hdist⟩
  refine ⟨hne, ?_⟩
  wlog hle : (coords u).r ≤ (coords v).r generalizing u v
  · have hcomm : hypDist (coords v) (coords u) = hypDist (coords u) (coords v) := by
      simp_rw [hypDist_eq_arcosh]
      rw [mul_comm (cosh _), mul_comm (sinh _), angularDist_comm]
    have := this hne.symm (by rwa [hcomm]) (le_of_not_ge hle)
    exact Set.inter_comm _ _ ▸ this
  have hang : angularDist (coords u).φ (coords v).φ ≤ maxAngle R (coords u).r (coords v).r :=
    (hypDist_le_iff_angularDist_le_maxAngle hR
      ⟨(hcoords u).1, (hcoords u).2.1⟩ ⟨(hcoords v).1, (hcoords v).2.1⟩).mp hdist
  have hmono : maxAngle R (coords u).r (coords v).r ≤ maxAngle R (coords u).r (coords u).r :=
    maxAngle_le_self_of_le hR (hcoords u).1 hle (hcoords v).2.1
  refine ⟨(coords v).φ, ?_, ?_⟩
  · change angularDist (coords v).φ (coords u).φ ≤ maxAngle R (coords u).r (coords u).r
    rw [angularDist_comm]
    exact hang.trans hmono
  · change angularDist (coords v).φ (coords v).φ ≤ maxAngle R (coords v).r (coords v).r
    rw [angularDist_self]
    exact maxAngle_nonneg R _ _

/-- Induced outer-band supergraph property: `G_r ≤ G_r^S`. -/
theorem outerBandGraph_le_outerBandSupergraph {R r : ℝ} (hR : 0 < R) {n : ℕ}
    {coords : Fin n → PolarPoint} (hcoords : ∀ v, InDisk R (coords v)) :
    outerBandGraph R r coords ≤ outerBandSupergraph R r coords :=
  fun _ _ h => hrgGraph_le_circularArcSupergraph hR hcoords h

/-! ### Exact Dominance Area Characterization (Lemma `lem:domination-angle`) -/

/-- Derivative formula and monotonicity of `x ↦ maxAngle R r₁ x - maxAngle R r₂ x` on
`(R - r₁, R]` for `0 < r₁ ≤ r₂ ≤ R`. -/
theorem maxAngle_sub_anti {R r₁ r₂ x : ℝ} (hR : 0 < R) (hr₁ : 0 < r₁) (h12 : r₁ ≤ r₂)
    (hr₂R : r₂ ≤ R) (hx_lo : R - r₁ < x) (hx_hi : x ≤ R) :
    maxAngle R r₁ R - maxAngle R r₂ R ≤ maxAngle R r₁ x - maxAngle R r₂ x := by
  rcases eq_or_lt_of_le h12 with rfl | h12_lt
  · simp
  rcases eq_or_lt_of_le hx_hi with rfl | hx_lt
  · exact le_rfl
  -- Define `f r t = arccos ((cosh r * cosh t - cosh R) / (sinh r * sinh t))` for `t ∈ [x, R]`.
  let f : ℝ → ℝ → ℝ := fun r t =>
    Real.arccos ((cosh r * cosh t - cosh R) / (sinh r * sinh t))
  have hEq_f : ∀ r t, 0 < r → r ≤ R → R - r < t → t ≤ R → maxAngle R r t = f r t := by
    intro r t _ _ hlo _
    have hnot : ¬ (r + t ≤ R) := by linarith
    simp only [maxAngle_eq_ite, f, hnot, ↓reduceIte]
  have hderiv_f : ∀ r t, 0 < r → r ≤ R → R - r < t → t < R →
      HasDerivAt (f r)
        (-((cosh R * cosh t - cosh r) /
          (sinh t * √(sinh r ^ 2 * sinh t ^ 2 - (cosh r * cosh t - cosh R) ^ 2)))) t := by
    intro r t hr hrR hlo hhi
    have ht_pos : 0 < t := by linarith
    have hsr : 0 < sinh r := sinh_pos_iff.mpr hr
    have hst : 0 < sinh t := sinh_pos_iff.mpr ht_pos
    have hprod : 0 < sinh r * sinh t := mul_pos hsr hst
    set A := (cosh r * cosh t - cosh R) / (sinh r * sinh t)
    have hA_gt : -1 < A := by
      dsimp only [A]
      rw [lt_div_iff₀ hprod, neg_one_mul]
      have h1 : cosh R < cosh (r + t) := by
        rw [cosh_lt_cosh, abs_of_nonneg hR.le, abs_of_nonneg (by linarith)]; linarith
      rw [cosh_add] at h1; linarith
    have hA_lt : A < 1 := by
      dsimp only [A]
      rw [div_lt_iff₀ hprod, one_mul]
      have h2 : cosh (r - t) < cosh R := by
        rw [cosh_lt_cosh, abs_of_nonneg hR.le, abs_lt]; constructor <;> linarith
      rw [cosh_sub] at h2; linarith
    have h1_sub_A2 : 0 < 1 - A ^ 2 := by nlinarith
    have hnum_d : HasDerivAt (fun s => cosh r * cosh s - cosh R) (cosh r * sinh t) t := by
      simpa using ((Real.hasDerivAt_cosh t).const_mul (cosh r)).sub_const (cosh R)
    have hden_d : HasDerivAt (fun s => sinh r * sinh s) (sinh r * cosh t) t := by
      simpa using (Real.hasDerivAt_sinh t).const_mul (sinh r)
    have hA_d : HasDerivAt (fun s => (cosh r * cosh s - cosh R) / (sinh r * sinh s))
        ((cosh R * cosh t - cosh r) / (sinh r * sinh t ^ 2)) t := by
      convert hnum_d.div hden_d hprod.ne' using 1
      have hcs : cosh t ^ 2 - sinh t ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq t
      field_simp [hsr.ne', hst.ne']
      have halg : cosh r * sinh t ^ 2 - cosh t * (cosh t * cosh r - cosh R) =
          cosh R * cosh t - cosh r * (cosh t ^ 2 - sinh t ^ 2) := by ring
      rw [hcs] at halg
      linarith
    have harccos_d : HasDerivAt Real.arccos (-(1 / √(1 - A ^ 2))) A :=
      Real.hasDerivAt_arccos (by linarith) (by linarith)
    have hcomp := harccos_d.comp t hA_d
    convert hcomp using 1
    · rfl
    · have hQ_pos : 0 < sinh r ^ 2 * sinh t ^ 2 - (cosh r * cosh t - cosh R) ^ 2 := by
        have : 1 - A ^ 2 = (sinh r ^ 2 * sinh t ^ 2 - (cosh r * cosh t - cosh R) ^ 2) /
            (sinh r * sinh t) ^ 2 := by
          dsimp only [A]; field_simp [hprod.ne']
        rw [this] at h1_sub_A2
        exact (div_pos_iff_of_pos_right (sq_pos_of_pos hprod)).mp h1_sub_A2
      have hsqrt_eq : √(1 - A ^ 2) = √(sinh r ^ 2 * sinh t ^ 2 - (cosh r * cosh t - cosh R) ^ 2) /
          (sinh r * sinh t) := by
        have : 1 - A ^ 2 = (sinh r ^ 2 * sinh t ^ 2 - (cosh r * cosh t - cosh R) ^ 2) /
            (sinh r * sinh t) ^ 2 := by
          dsimp only [A]; field_simp [hprod.ne']
        rw [this, Real.sqrt_div hQ_pos.le, Real.sqrt_sq hprod.le]
      rw [hsqrt_eq]
      have hsqrt_pos : 0 < √(sinh r ^ 2 * sinh t ^ 2 - (cosh r * cosh t - cosh R) ^ 2) :=
        Real.sqrt_pos.mpr hQ_pos
      field_simp [hsr.ne', hst.ne', hsqrt_pos.ne']
  have hcont_f' : ∀ r, 0 < r → r ≤ R → R - r < x →
      ContinuousOn (f r) (Set.Icc x R) := by
    intro r hr hrR hlo t ht
    have ht_pos : 0 < t := by linarith [ht.1]
    have hden_ne : sinh r * sinh t ≠ 0 :=
      (mul_pos (sinh_pos_iff.mpr hr) (sinh_pos_iff.mpr ht_pos)).ne'
    have hnum : ContinuousAt (fun s => cosh r * cosh s - cosh R) t := by fun_prop
    have hden : ContinuousAt (fun s => sinh r * sinh s) t := by fun_prop
    exact (Real.continuous_arccos.continuousAt.comp (hnum.div hden hden_ne)).continuousWithinAt
  -- Now apply `antitoneOn_of_deriv_nonpos` to `g t = f r₁ t - f r₂ t` on `[x, R]`!
  let g : ℝ → ℝ := fun t => f r₁ t - f r₂ t
  have hanti : AntitoneOn g (Set.Icc x R) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc x R)
      ((hcont_f' r₁ hr₁ (h12.trans hr₂R) hx_lo).sub
        (hcont_f' r₂ (hr₁.trans h12_lt) hr₂R (by linarith))) ?_ ?_
    · intro t ht
      rw [interior_Icc] at ht
      have hd1 := hderiv_f r₁ t hr₁ (h12.trans hr₂R) (by linarith [ht.1]) ht.2
      have hd2 := hderiv_f r₂ t (hr₁.trans h12_lt) hr₂R (by linarith [ht.1]) ht.2
      exact (hd1.sub hd2).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have hd1 := hderiv_f r₁ t hr₁ (h12.trans hr₂R) (by linarith [ht.1]) ht.2
      have hd2 := hderiv_f r₂ t (hr₁.trans h12_lt) hr₂R (by linarith [ht.1]) ht.2
      have hdg : HasDerivAt g _ t := hd1.sub hd2
      rw [hdg.deriv]
      have ht_pos : 0 < t := by linarith [ht.1]
      have hst : 0 < sinh t := sinh_pos_iff.mpr ht_pos
      set P₁ := cosh R * cosh t - cosh r₁
      set P₂ := cosh R * cosh t - cosh r₂
      set Q₁ := sinh r₁ ^ 2 * sinh t ^ 2 - (cosh r₁ * cosh t - cosh R) ^ 2
      set Q₂ := sinh r₂ ^ 2 * sinh t ^ 2 - (cosh r₂ * cosh t - cosh R) ^ 2
      have hP₂_pos : 0 < P₂ := by
        dsimp only [P₂]
        have hch : cosh r₂ ≤ cosh R := by
          rw [cosh_le_cosh, abs_of_nonneg (hr₁.trans h12_lt).le, abs_of_nonneg hR.le]; exact hr₂R
        have hct : 1 < cosh t := Real.one_lt_cosh.mpr ht_pos.ne'
        nlinarith [cosh_pos R]
      have hP₂_le_P₁ : P₂ ≤ P₁ := by
        dsimp only [P₁, P₂]
        have : cosh r₁ < cosh r₂ := by
          rw [cosh_lt_cosh, abs_of_nonneg hr₁.le, abs_of_nonneg (hr₁.trans h12_lt).le]; exact h12_lt
        linarith
      have hQ_ident : ∀ r, sinh r ^ 2 * sinh t ^ 2 - (cosh r * cosh t - cosh R) ^ 2 =
          sinh t ^ 2 * sinh R ^ 2 - (cosh R * cosh t - cosh r) ^ 2 := by
        intro r
        have h1 := Real.cosh_sq_sub_sinh_sq r
        have h2 := Real.cosh_sq_sub_sinh_sq t
        have h3 := Real.cosh_sq_sub_sinh_sq R
        nlinarith
      have hQ₁_eq : Q₁ = sinh t ^ 2 * sinh R ^ 2 - P₁ ^ 2 := hQ_ident r₁
      have hQ₂_eq : Q₂ = sinh t ^ 2 * sinh R ^ 2 - P₂ ^ 2 := hQ_ident r₂
      have hQ₁_pos : 0 < Q₁ := by
        have hsr : 0 < sinh r₁ := sinh_pos_iff.mpr hr₁
        have hprod := mul_pos hsr hst
        have hA1 : (cosh r₁ * cosh t - cosh R) / (sinh r₁ * sinh t) ∈ Set.Ioo (-1 : ℝ) 1 := by
          constructor
          · rw [lt_div_iff₀ hprod, neg_one_mul]
            have h1 : cosh R < cosh (r₁ + t) := by
              rw [cosh_lt_cosh, abs_of_nonneg hR.le, abs_of_nonneg (by linarith)]
              linarith [ht.1]
            rw [cosh_add] at h1; linarith
          · rw [div_lt_iff₀ hprod, one_mul]
            have h2 : cosh (r₁ - t) < cosh R := by
              rw [cosh_lt_cosh, abs_of_nonneg hR.le, abs_lt]
              constructor <;> linarith [ht.1, ht.2]
            rw [cosh_sub] at h2; linarith
        have h1 : 0 < 1 - ((cosh r₁ * cosh t - cosh R) / (sinh r₁ * sinh t)) ^ 2 := by
          nlinarith [hA1.1, hA1.2]
        have h2 : 1 - ((cosh r₁ * cosh t - cosh R) / (sinh r₁ * sinh t)) ^ 2 =
            Q₁ / (sinh r₁ * sinh t) ^ 2 := by
          dsimp only [Q₁]; field_simp [hprod.ne']
        rw [h2] at h1
        exact (div_pos_iff_of_pos_right (sq_pos_of_pos hprod)).mp h1
      have hQ₁_le_Q₂ : Q₁ ≤ Q₂ := by
        rw [hQ₁_eq, hQ₂_eq]; nlinarith
      have hQ₂_pos : 0 < Q₂ := lt_of_lt_of_le hQ₁_pos hQ₁_le_Q₂
      -- Now `-P₁ / (sinh t * √Q₁) - (-P₂ / (sinh t * √Q₂)) ≤ 0`!
      have hsq₁ : 0 < √Q₁ := Real.sqrt_pos.mpr hQ₁_pos
      have hsq₂ : 0 < √Q₂ := Real.sqrt_pos.mpr hQ₂_pos
      have hfrac : P₂ / (sinh t * √Q₂) ≤ P₁ / (sinh t * √Q₁) := by
        rw [div_le_div_iff₀ (mul_pos hst hsq₂) (mul_pos hst hsq₁)]
        have hsqrt_le : √Q₁ ≤ √Q₂ := Real.sqrt_le_sqrt hQ₁_le_Q₂
        have hmul : P₂ * √Q₁ ≤ P₁ * √Q₂ :=
          mul_le_mul hP₂_le_P₁ hsqrt_le hsq₁.le (by linarith)
        nlinarith
      linarith
  have hres := hanti (Set.left_mem_Icc.mpr hx_hi) (Set.right_mem_Icc.mpr hx_hi) hx_hi
  simpa only [g, ← hEq_f r₁ x hr₁ (h12.trans hr₂R) hx_lo hx_hi,
    ← hEq_f r₂ x (hr₁.trans h12_lt) hr₂R (by linarith) hx_hi,
    ← hEq_f r₁ R hr₁ (h12.trans hr₂R) (by linarith) le_rfl,
    ← hEq_f r₂ R (hr₁.trans h12_lt) hr₂R (by linarith) le_rfl] using hres

/-- **Exact characterization of the dominance area `D(u)` (Lemma `lem:domination-angle`,
`hyperbolic_vertex_cover_arxiv.tex:470-505`)**: for `0 < R` and `u, v ∈ B_O(R)` with `0 < u.r`,
`v ∈ domArea R u ↔ u.r ≤ v.r ∧ angularDist u.φ v.φ ≤ maxAngle R u.r R - maxAngle R v.r R`. -/
theorem mem_domArea_iff {R : ℝ} (hR : 0 < R) {u v : PolarPoint}
    (hu : InDisk R u) (hu_pos : 0 < u.r) (hv : InDisk R v) :
    v ∈ domArea R u ↔ u.r ≤ v.r ∧ angularDist u.φ v.φ ≤ maxAngle R u.r R - maxAngle R v.r R := by
  constructor
  · intro hvD
    -- First show `u.r ≤ v.r` and `angularDist u.φ v.φ ≤ maxAngle R u.r R - maxAngle R v.r R`
    -- by testing a boundary point `q` of radius `R` on `∂B_O(R)`.
    have htest : ∀ ψ : ℝ, angularDist v.φ ψ ≤ maxAngle R v.r R →
        angularDist u.φ ψ ≤ maxAngle R u.r R := by
      intro ψ hψ
      let ψ' := toIcoMod Real.two_pi_pos 0 ψ
      have hψ'_mem : ψ' ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
        have hm := toIcoMod_mem_Ico Real.two_pi_pos 0 ψ
        rw [zero_add] at hm
        exact ⟨hm.1, hm.2.le⟩
      have hψ'_eq : ∀ x, angularDist x ψ' = angularDist x ψ := by
        intro x
        rw [angularDist_eq_abs_angle_toReal, angularDist_eq_abs_angle_toReal]
        have hcoe : ((ψ' : ℝ) : Real.Angle) = ((ψ : ℝ) : Real.Angle) := by simp [ψ']
        rw [Real.Angle.coe_sub, Real.Angle.coe_sub, hcoe]
      let q : PolarPoint := ⟨R, ψ'⟩
      have hq : InDisk R q := ⟨hR.le, le_rfl, hψ'_mem.1, hψ'_mem.2⟩
      have hvq : hypDist v q ≤ R :=
        (hypDist_le_iff_angularDist_le_maxAngle hR ⟨hv.1, hv.2.1⟩ ⟨hR.le, le_rfl⟩).mpr
          (by simpa only [q, hψ'_eq] using hψ)
      have huq : hypDist u q ≤ R := hvD.2 q hq hvq
      have := (hypDist_le_iff_angularDist_le_maxAngle hR ⟨hu.1, hu.2.1⟩ ⟨hR.le, le_rfl⟩).mp huq
      simpa only [q, hψ'_eq] using this
    -- Test the opposite angle `u.φ + π` and the pushed-away boundary angle.
    have hsum_le_pi : angularDist u.φ v.φ + maxAngle R v.r R ≤ Real.pi := by
      by_contra hgt
      push Not at hgt
      have h1 := htest (u.φ + Real.pi) (by
        have htri : angularDist v.φ (u.φ + Real.pi) = Real.pi - angularDist u.φ v.φ := by
          rw [angularDist_eq_abs_angle_toReal, angularDist_eq_abs_angle_toReal]
          have hcos : Real.cos (v.φ - (u.φ + Real.pi)) = -Real.cos (u.φ - v.φ) := by
            rw [show v.φ - (u.φ + Real.pi) = -(u.φ - v.φ) - Real.pi by ring,
              Real.cos_sub_pi, Real.cos_neg]
          have h1 : angularDist v.φ (u.φ + Real.pi) = Real.arccos (-Real.cos (u.φ - v.φ)) := by
            rw [angularDist_eq_arccos_cos, hcos]
          have h2 : angularDist u.φ v.φ = Real.arccos (Real.cos (u.φ - v.φ)) := rfl
          rw [← angularDist_eq_abs_angle_toReal, ← angularDist_eq_abs_angle_toReal, h1, h2]
          exact Real.arccos_neg _
        linarith)
      have h2 : angularDist u.φ (u.φ + Real.pi) = Real.pi := by
        rw [angularDist_eq_arccos_cos, show u.φ - (u.φ + Real.pi) = -Real.pi by ring,
          Real.cos_neg, Real.cos_pi, Real.arccos_neg_one]
      rw [h2] at h1
      have hlt : maxAngle R u.r R < Real.pi :=
        maxAngle_lt_pi hu.1 hu.2.1 hR.le le_rfl (by linarith)
      linarith
    -- Now pick `ψ` at distance `maxAngle R v.r R` from `v.φ` away from `u.φ`:
    -- specifically, `s := ((v.φ - u.φ : ℝ) : Real.Angle).toReal`, choose `ψ = v.φ + sign * θ_v`.
    set s := ((v.φ - u.φ : ℝ) : Real.Angle).toReal
    have hs_abs : |s| = angularDist u.φ v.φ := by
      rw [angularDist_comm, angularDist_eq_abs_angle_toReal]
    let dir : ℝ := if 0 ≤ s then 1 else -1
    let ψ := v.φ + dir * maxAngle R v.r R
    have hψ_v : angularDist v.φ ψ ≤ maxAngle R v.r R := by
      have : |dir * maxAngle R v.r R| = maxAngle R v.r R := by
        rw [abs_mul, abs_of_nonneg (maxAngle_nonneg _ _ _)]
        dsimp only [dir]; split_ifs <;> norm_num
      rw [angularDist_eq_arccos_cos, show v.φ - ψ =
        -(dir * maxAngle R v.r R) by dsimp only [ψ]; ring,
        Real.cos_neg, ← Real.cos_abs, this,
        Real.arccos_cos (maxAngle_nonneg _ _ _) (maxAngle_le_pi _ _ _)]
    have hψ_u : angularDist u.φ ψ = angularDist u.φ v.φ + maxAngle R v.r R := by
      have hangle : ((ψ - u.φ : ℝ) : Real.Angle) =
          ((s + dir * maxAngle R v.r R : ℝ) : Real.Angle) := by
        have h1 : ((s : ℝ) : Real.Angle) = ((v.φ - u.φ : ℝ) : Real.Angle) :=
          Real.Angle.coe_toReal _
        have h2 : (((v.φ - u.φ : ℝ) : Real.Angle) + ((dir * maxAngle R v.r R : ℝ) : Real.Angle)) =
            (((s : ℝ) : Real.Angle) + ((dir * maxAngle R v.r R : ℝ) : Real.Angle)) := by rw [h1]
        simp only [← Real.Angle.coe_add] at h2
        convert h2 using 2; dsimp only [ψ]; ring
      rw [angularDist_comm, angularDist_eq_abs_angle_toReal, hangle]
      have habs : |s + dir * maxAngle R v.r R| = angularDist u.φ v.φ + maxAngle R v.r R := by
        dsimp only [dir]
        split_ifs with h0
        · rw [one_mul, abs_of_nonneg (add_nonneg h0 (maxAngle_nonneg _ _ _)),
            ← hs_abs, abs_of_nonneg h0]
        · push Not at h0
          rw [neg_one_mul, ← sub_eq_add_neg, abs_of_nonpos (by linarith [maxAngle_nonneg R v.r R]),
            ← hs_abs, abs_of_neg h0]; ring
      have hle_pi : |s + dir * maxAngle R v.r R| ≤ Real.pi := by linarith
      rw [← sub_zero (s + dir * maxAngle R v.r R), ← angularDist_eq_abs_angle_toReal,
        angularDist_eq_arccos_cos, sub_zero, ← Real.cos_abs, habs,
        Real.arccos_cos (add_nonneg (angularDist_nonneg _ _) (maxAngle_nonneg _ _ _))
          hsum_le_pi]
    have hbound := htest ψ hψ_v
    rw [hψ_u] at hbound
    have hle_ang : angularDist u.φ v.φ ≤ maxAngle R u.r R - maxAngle R v.r R := by linarith
    have hθ_le : maxAngle R v.r R ≤ maxAngle R u.r R := by
      linarith [angularDist_nonneg u.φ v.φ]
    have hru_le_rv : u.r ≤ v.r := by
      by_contra hlt
      push Not at hlt
      rcases eq_or_lt_of_le hv.1 with hv0 | hv_pos
      · have hmax_v : maxAngle R v.r R = Real.pi := by
          simp [maxAngle_eq_ite, ← hv0]
        have hmax_u : maxAngle R u.r R < Real.pi :=
          maxAngle_lt_pi hu.1 hu.2.1 hR.le le_rfl (by linarith)
        linarith
      · -- `0 < v.r < u.r ≤ R`, so `maxAngle R v.r R > maxAngle R u.r R` by `maxAngle_sub_anti`
        -- or direct `cosh`/`sinh` comparison!
        have hstrict : maxAngle R u.r R < maxAngle R v.r R := by
          simp_rw [maxAngle_eq_ite]
          rw [ite_eq_right (fun _ => by linarith), ite_eq_right (fun _ => by linarith)]
          have hA_u := maxAngle_arg_mem_Icc hu.1 hu.2.1 hR.le le_rfl (by linarith)
          have hA_v := maxAngle_arg_mem_Icc hv.1 hv.2.1 hR.le le_rfl (by linarith)
          refine Real.strictAntiOn_arccos hA_v hA_u ?_
          have hsu : 0 < sinh u.r := sinh_pos_iff.mpr hu_pos
          have hsv : 0 < sinh v.r := sinh_pos_iff.mpr hv_pos
          have hsR : 0 < sinh R := sinh_pos_iff.mpr hR
          rw [div_lt_div_iff₀ (mul_pos hsv hsR) (mul_pos hsu hsR)]
          have hfact : (cosh u.r - 1) * sinh v.r - (cosh v.r - 1) * sinh u.r =
              2 * sinh (u.r / 2) * sinh (v.r / 2) * 2 * sinh ((u.r - v.r) / 2) := by
            have hc1 : cosh u.r - 1 = 2 * sinh (u.r / 2) ^ 2 := by
              have := Real.cosh_two_mul (u.r / 2)
              rw [show 2 * (u.r / 2) = u.r by ring] at this
              have hcs := Real.cosh_sq_sub_sinh_sq (u.r / 2)
              nlinarith
            have hc2 : cosh v.r - 1 = 2 * sinh (v.r / 2) ^ 2 := by
              have := Real.cosh_two_mul (v.r / 2)
              rw [show 2 * (v.r / 2) = v.r by ring] at this
              have hcs := Real.cosh_sq_sub_sinh_sq (v.r / 2)
              nlinarith
            have hs1 : sinh u.r = 2 * sinh (u.r / 2) * cosh (u.r / 2) := by
              have := Real.sinh_two_mul (u.r / 2)
              rwa [show 2 * (u.r / 2) = u.r by ring] at this
            have hs2 : sinh v.r = 2 * sinh (v.r / 2) * cosh (v.r / 2) := by
              have := Real.sinh_two_mul (v.r / 2)
              rwa [show 2 * (v.r / 2) = v.r by ring] at this
            have hsd : sinh ((u.r - v.r) / 2) =
                sinh (u.r / 2) * cosh (v.r / 2) - cosh (u.r / 2) * sinh (v.r / 2) := by
              rw [show (u.r - v.r) / 2 = u.r / 2 - v.r / 2 by ring, sinh_sub]
            rw [hc1, hc2, hs1, hs2, hsd]; ring
          have hpos_f : 0 < (cosh u.r - 1) * sinh v.r - (cosh v.r - 1) * sinh u.r := by
            rw [hfact]
            have := sinh_pos_iff.mpr (show 0 < u.r / 2 by linarith)
            have := sinh_pos_iff.mpr (show 0 < v.r / 2 by linarith)
            have := sinh_pos_iff.mpr (show 0 < (u.r - v.r) / 2 by linarith)
            positivity
          have hdiff : (cosh u.r * cosh R - cosh R) * (sinh v.r * sinh R) -
              (cosh v.r * cosh R - cosh R) * (sinh u.r * sinh R) =
              cosh R * sinh R * ((cosh u.r - 1) * sinh v.r - (cosh v.r - 1) * sinh u.r) := by ring
          have hpos_d : 0 < cosh R * sinh R *
              ((cosh u.r - 1) * sinh v.r - (cosh v.r - 1) * sinh u.r) :=
            mul_pos (mul_pos (cosh_pos R) hsR) hpos_f
          linarith
        linarith
    exact ⟨hru_le_rv, hle_ang⟩
  · rintro ⟨hru_le_rv, hle_ang⟩
    refine ⟨hv, fun q hq hvq => ?_⟩
    rw [hypDist_le_iff_angularDist_le_maxAngle hR ⟨hu.1, hu.2.1⟩ ⟨hq.1, hq.2.1⟩]
    by_cases hsum : u.r + q.r ≤ R
    · simp only [maxAngle_eq_ite, hsum, ↓reduceIte]; exact angularDist_le_pi _ _
    · push Not at hsum
      have hvq_ang :=
        (hypDist_le_iff_angularDist_le_maxAngle hR ⟨hv.1, hv.2.1⟩ ⟨hq.1, hq.2.1⟩).mp hvq
      have hmono := maxAngle_sub_anti hR hu_pos hru_le_rv hv.2.1 (by linarith) hq.2.1
      calc angularDist u.φ q.φ
          ≤ angularDist u.φ v.φ + angularDist v.φ q.φ := angularDist_triangle u.φ v.φ q.φ
        _ ≤ (maxAngle R u.r R - maxAngle R v.r R) + maxAngle R v.r q.r :=
            add_le_add hle_ang hvq_ang
        _ ≤ maxAngle R u.r q.r := by linarith

/-- **Lemma `lem:domination-angle` (sufficiency, `hyperbolic_vertex_cover_arxiv.tex:470-505`)**:
for `0 < R` and `u, v ∈ B_O(R)` with `u.r ≤ v.r`, if `Δ_φ(u, v) ≤ θ(r(u), R) - θ(r(v), R)`,
then `v ∈ D(u)`. -/
theorem domination_angle_sufficient {R : ℝ} (hR : 0 < R) {u v : PolarPoint}
    (hu : InDisk R u) (hv : InDisk R v) (hle : u.r ≤ v.r)
    (hang : angularDist u.φ v.φ ≤ maxAngle R u.r R - maxAngle R v.r R) :
    v ∈ domArea R u := by
  rcases eq_or_lt_of_le hu.1 with hu0 | hu_pos
  · refine ⟨hv, fun q hq _ => ?_⟩
    rw [hypDist_le_iff_angularDist_le_maxAngle hR ⟨hu.1, hu.2.1⟩ ⟨hq.1, hq.2.1⟩]
    have hsum : u.r + q.r ≤ R := by linarith [hq.2.1]
    simp only [maxAngle_eq_ite, hsum, ↓reduceIte]; exact angularDist_le_pi _ _
  · exact (mem_domArea_iff hR hu hu_pos hv).mpr ⟨hle, hang⟩

/-- Decreasing radius increases the dominance area `D(u)` (used in
`lem:whp-domination-near-center`). -/
theorem domArea_subset_of_radius_le {R : ℝ} (hR : 0 < R) {u₁ u₂ : PolarPoint}
    (hu₁ : InDisk R u₁) (hu₂ : InDisk R u₂) (hr : u₁.r ≤ u₂.r) (hφ : u₁.φ = u₂.φ) :
    domArea R u₂ ⊆ domArea R u₁ := by
  have hu₂_in : u₂ ∈ domArea R u₁ := by
    refine domination_angle_sufficient hR hu₁ hu₂ hr ?_
    rw [hφ, angularDist_self, sub_nonneg]
    by_cases hu10 : u₁.r = 0
    · rw [hu10]
      simp only [maxAngle_eq_ite, zero_add, le_refl, ↓reduceIte]
      exact maxAngle_le_pi _ _ _
    · have hu1_pos : 0 < u₁.r := lt_of_le_of_ne hu₁.1 (Ne.symm hu10)
      rcases eq_or_lt_of_le hr with heq | hlt
      · rw [heq]
      · simp_rw [maxAngle_eq_ite]
        rw [ite_eq_right (fun _ => by linarith), ite_eq_right (fun _ => by linarith)]
        refine Real.arccos_le_arccos ?_
        have hs1 : 0 < sinh u₁.r := sinh_pos_iff.mpr hu1_pos
        have hs2 : 0 < sinh u₂.r := sinh_pos_iff.mpr (hu1_pos.trans hlt)
        have hsR : 0 < sinh R := sinh_pos_iff.mpr hR
        rw [div_le_div_iff₀ (mul_pos hs1 hsR) (mul_pos hs2 hsR)]
        have hfact : (cosh u₂.r - 1) * sinh u₁.r - (cosh u₁.r - 1) * sinh u₂.r =
            2 * sinh (u₂.r / 2) * sinh (u₁.r / 2) * 2 * sinh ((u₂.r - u₁.r) / 2) := by
          have hc1 : cosh u₁.r - 1 = 2 * sinh (u₁.r / 2) ^ 2 := by
            have := Real.cosh_two_mul (u₁.r / 2)
            rw [show 2 * (u₁.r / 2) = u₁.r by ring] at this
            nlinarith [Real.cosh_sq_sub_sinh_sq (u₁.r / 2)]
          have hc2 : cosh u₂.r - 1 = 2 * sinh (u₂.r / 2) ^ 2 := by
            have := Real.cosh_two_mul (u₂.r / 2)
            rw [show 2 * (u₂.r / 2) = u₂.r by ring] at this
            nlinarith [Real.cosh_sq_sub_sinh_sq (u₂.r / 2)]
          have hs1' : sinh u₁.r = 2 * sinh (u₁.r / 2) * cosh (u₁.r / 2) := by
            have := Real.sinh_two_mul (u₁.r / 2); rwa [show 2 * (u₁.r / 2) = u₁.r by ring] at this
          have hs2' : sinh u₂.r = 2 * sinh (u₂.r / 2) * cosh (u₂.r / 2) := by
            have := Real.sinh_two_mul (u₂.r / 2); rwa [show 2 * (u₂.r / 2) = u₂.r by ring] at this
          have hsd : sinh ((u₂.r - u₁.r) / 2) =
              sinh (u₂.r / 2) * cosh (u₁.r / 2) - cosh (u₂.r / 2) * sinh (u₁.r / 2) := by
            rw [show (u₂.r - u₁.r) / 2 = u₂.r / 2 - u₁.r / 2 by ring, sinh_sub]
          rw [hc1, hc2, hs1', hs2', hsd]; ring
        have hnn : 0 ≤ (cosh u₂.r - 1) * sinh u₁.r - (cosh u₁.r - 1) * sinh u₂.r := by
          rw [hfact]
          have := sinh_nonneg_iff.mpr (show 0 ≤ u₁.r / 2 by linarith)
          have := sinh_nonneg_iff.mpr (show 0 ≤ u₂.r / 2 by linarith)
          have := sinh_nonneg_iff.mpr (show 0 ≤ (u₂.r - u₁.r) / 2 by linarith)
          positivity
        have hdiff : (cosh u₂.r * cosh R - cosh R) * (sinh u₁.r * sinh R) -
            (cosh u₁.r * cosh R - cosh R) * (sinh u₂.r * sinh R) =
            cosh R * sinh R * ((cosh u₂.r - 1) * sinh u₁.r - (cosh u₁.r - 1) * sinh u₂.r) := by ring
        have hnn_d : 0 ≤ cosh R * sinh R *
            ((cosh u₂.r - 1) * sinh u₁.r - (cosh u₁.r - 1) * sinh u₂.r) :=
          mul_nonneg (mul_nonneg (cosh_pos R).le hsR.le) hnn
        linarith
  intro p hp
  exact ⟨hp.1, fun q hq hpq => hu₂_in.2 q hq (hp.2 q hq hpq)⟩

/-! ### Elementary Trig / Hyperbolic Asymptotic Bounds -/

/-- Exact half-angle sine formula for `maxAngle R r R`:
`sin (maxAngle R r R / 2) = √((cosh R - cosh (R - r)) / (2 * sinh r * sinh R))`. -/
lemma sin_half_maxAngle_boundary {R r : ℝ} (hR : 0 < R) (hr : 0 < r) (hrR : r ≤ R) :
    Real.sin (maxAngle R r R / 2) =
      √((cosh R - cosh (R - r)) / (2 * sinh r * sinh R)) := by
  simp_rw [maxAngle_eq_ite]
  rw [ite_eq_right (fun _ => by linarith)]
  set A := (cosh r * cosh R - cosh R) / (sinh r * sinh R)
  have hA : A ∈ Set.Icc (-1 : ℝ) 1 :=
    maxAngle_arg_mem_Icc hr.le hrR hR.le le_rfl (by linarith)
  have hsin_nn : 0 ≤ Real.sin (Real.arccos A / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [Real.arccos_nonneg A])
      (by linarith [Real.arccos_le_pi A, Real.pi_pos])
  have hsq : Real.sin (Real.arccos A / 2) ^ 2 = (1 - A) / 2 := by
    have := Real.sin_sq (Real.arccos A / 2)
    have hc := Real.cos_two_mul (Real.arccos A / 2)
    rw [show 2 * (Real.arccos A / 2) = Real.arccos A by ring, Real.cos_arccos hA.1 hA.2] at hc
    linarith [Real.sin_sq_add_cos_sq (Real.arccos A / 2)]
  have hval : (1 - A) / 2 = (cosh R - cosh (R - r)) / (2 * sinh r * sinh R) := by
    have hsr : sinh r ≠ 0 := (sinh_pos_iff.mpr hr).ne'
    have hsR : sinh R ≠ 0 := (sinh_pos_iff.mpr hR).ne'
    dsimp only [A]
    rw [cosh_sub]
    field_simp [hsr, hsR]
    ring
  rw [← Real.sqrt_sq hsin_nn, hsq, hval]

/-- Exact half-angle sine formula for `maxAngle R x x`:
`sin (maxAngle R x x / 2) = sinh (R / 2) / sinh x` for `R / 2 ≤ x ≤ R` and `0 < R`. -/
lemma sin_half_maxAngle_diag {R x : ℝ} (hR : 0 < R) (hx : R / 2 ≤ x) (hxR : x ≤ R) :
    Real.sin (maxAngle R x x / 2) = sinh (R / 2) / sinh x := by
  rcases eq_or_lt_of_le hx with rfl | hx_gt
  · have hsum : R / 2 + R / 2 ≤ R := by linarith
    simp only [maxAngle_eq_ite, hsum, ↓reduceIte]
    rw [Real.sin_pi_div_two, div_self (sinh_pos_iff.mpr (by linarith)).ne']
  · simp_rw [maxAngle_eq_ite]
    rw [ite_eq_right (fun _ => by linarith)]
    set A := (cosh x * cosh x - cosh R) / (sinh x * sinh x)
    have hA : A ∈ Set.Icc (-1 : ℝ) 1 :=
      maxAngle_arg_mem_Icc (by linarith) hxR (by linarith) hxR (by linarith)
    have hsin_nn : 0 ≤ Real.sin (Real.arccos A / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [Real.arccos_nonneg A])
        (by linarith [Real.arccos_le_pi A, Real.pi_pos])
    have hsq : Real.sin (Real.arccos A / 2) ^ 2 = (1 - A) / 2 := by
      have hc := Real.cos_two_mul (Real.arccos A / 2)
      rw [show 2 * (Real.arccos A / 2) = Real.arccos A by ring, Real.cos_arccos hA.1 hA.2] at hc
      linarith [Real.sin_sq_add_cos_sq (Real.arccos A / 2)]
    have hval : (1 - A) / 2 = (sinh (R / 2) / sinh x) ^ 2 := by
      have hsx : sinh x ≠ 0 := (sinh_pos_iff.mpr (by linarith)).ne'
      have hcR : cosh R - 1 = 2 * sinh (R / 2) ^ 2 := by
        have := Real.cosh_two_mul (R / 2)
        rw [show 2 * (R / 2) = R by ring] at this
        nlinarith [Real.cosh_sq_sub_sinh_sq (R / 2)]
      dsimp only [A]
      field_simp [hsx]
      nlinarith [Real.cosh_sq_sub_sinh_sq x]
    have hrhs_nn : 0 ≤ sinh (R / 2) / sinh x :=
      div_nonneg (sinh_nonneg_iff.mpr (by linarith)) (sinh_pos_iff.mpr (by linarith)).le
    rw [← Real.sqrt_sq hsin_nn, hsq, hval, Real.sqrt_sq hrhs_nn]

/-- Elementary upper bound `arcsin s ≤ s + 2 * s ^ 3` for all `s ∈ [0, 1]`. -/
theorem arcsin_le_add_two_mul_cube {s : ℝ} (hs0 : 0 ≤ s) (_hs1 : s ≤ 1) :
    Real.arcsin s ≤ s + 2 * s ^ 3 := by
  by_cases hs : s ≤ 9 / 10
  · let g : ℝ → ℝ := fun t => t + 2 * t ^ 3 - Real.arcsin t
    have hmono : MonotoneOn g (Set.Icc 0 (9 / 10)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (9 / 10)) ?_ ?_ ?_
      · exact (continuous_id.add (continuous_const.mul (continuous_pow 3))).sub
          Real.continuous_arcsin |>.continuousOn
      · intro t ht
        rw [interior_Icc] at ht
        have h1 : HasDerivAt (fun x : ℝ => x + 2 * x ^ 3) (1 + 6 * t ^ 2) t := by
          convert (hasDerivAt_id t).add (((hasDerivAt_pow 3 t).const_mul (2 : ℝ))) using 1
          · rfl
          · ring
        have h2 : HasDerivAt Real.arcsin (1 / √(1 - t ^ 2)) t :=
          Real.hasDerivAt_arcsin (by linarith [ht.1]) (by linarith [ht.2])
        exact (h1.sub h2).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        have h1 : HasDerivAt (fun x : ℝ => x + 2 * x ^ 3) (1 + 6 * t ^ 2) t := by
          convert (hasDerivAt_id t).add (((hasDerivAt_pow 3 t).const_mul (2 : ℝ))) using 1
          · rfl
          · ring
        have h2 : HasDerivAt Real.arcsin (1 / √(1 - t ^ 2)) t :=
          Real.hasDerivAt_arcsin (by linarith [ht.1]) (by linarith [ht.2])
        have hdg : HasDerivAt g _ t := h1.sub h2
        rw [hdg.deriv, sub_nonneg, one_div]
        have hsq : 0 < √(1 - t ^ 2) := Real.sqrt_pos.mpr (by nlinarith [ht.1, ht.2])
        rw [inv_le_iff_one_le_mul₀ hsq]
        have hgoal : (1 : ℝ) ≤ (1 + 6 * t ^ 2) ^ 2 * (1 - t ^ 2) := by
          have ht2 : t ^ 2 ≤ 81 / 100 := by nlinarith [ht.1, ht.2]
          nlinarith [sq_nonneg t, sq_nonneg (t ^ 2)]
        have hprod : 1 ≤ ((1 + 6 * t ^ 2) * √(1 - t ^ 2)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by nlinarith [ht.1, ht.2])]; exact hgoal
        nlinarith [mul_nonneg (show (0 : ℝ) ≤ 1 + 6 * t ^ 2 by positivity) hsq.le]
    have h0 := hmono (Set.left_mem_Icc.mpr (by norm_num)) ⟨hs0, hs⟩ hs0
    simp only [g, zero_add, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      Real.arcsin_zero, sub_zero] at h0
    linarith
  · push Not at hs
    have hpi : Real.arcsin s ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two s
    have hpi_le : Real.pi / 2 < 2 := by linarith [Real.pi_lt_four]
    have hs2 : (81 / 100 : ℝ) ≤ s ^ 2 := by nlinarith
    have hcub : (2 : ℝ) ≤ s + 2 * s ^ 3 := by nlinarith
    linarith

/-- Lower bound `s ≤ arcsin s` for `s ∈ [0, 1]`. -/
lemma self_le_arcsin {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : s ≤ Real.arcsin s := by
  let g : ℝ → ℝ := fun t => Real.arcsin t - t
  have hmono : MonotoneOn g (Set.Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (Real.continuous_arcsin.sub continuous_id).continuousOn ?_ ?_
    · intro t ht
      rw [interior_Icc] at ht
      have h1 : HasDerivAt Real.arcsin (1 / √(1 - t ^ 2)) t :=
        Real.hasDerivAt_arcsin (by linarith [ht.1]) (by linarith [ht.2])
      exact (h1.sub (hasDerivAt_id t)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have h1 : HasDerivAt Real.arcsin (1 / √(1 - t ^ 2)) t :=
        Real.hasDerivAt_arcsin (by linarith [ht.1]) (by linarith [ht.2])
      have hdg : HasDerivAt g _ t := h1.sub (hasDerivAt_id t)
      rw [hdg.deriv, sub_nonneg]
      have hsq : 0 < √(1 - t ^ 2) := Real.sqrt_pos.mpr (by nlinarith [ht.1, ht.2])
      rw [le_div_iff₀ hsq, one_mul]
      have hle : 1 - t ^ 2 ≤ 1 := by nlinarith [sq_nonneg t]
      exact (Real.sqrt_le_sqrt hle).trans (by simp)
  have h0 := hmono (Set.left_mem_Icc.mpr zero_le_one) ⟨hs0, hs1⟩ hs0
  simp only [g, Real.arcsin_zero, sub_zero] at h0
  linarith

/-- **Asymptotic expansion of `maxAngle R r R`** (used in `lem:domination-angle` and
`lem:domination-probability`): for `0 < R` and `1 ≤ r ≤ R`,
`|maxAngle R r R - 2 * exp (-r / 2)| ≤ 6 * exp (-3 * r / 2)`. -/
theorem maxAngle_boundary_asymptotic {R r : ℝ} (hR : 2 ≤ R) (hr : 1 ≤ r) (hrR : r ≤ R) :
    |maxAngle R r R - 2 * Real.exp (-r / 2)| ≤ 6 * Real.exp (-3 * r / 2) := by
  have hR_pos : 0 < R := by linarith
  have hr_pos : 0 < r := by linarith
  have hsin := sin_half_maxAngle_boundary hR_pos hr_pos hrR
  set s := Real.sin (maxAngle R r R / 2)
  have hs0 : 0 ≤ s := Real.sin_nonneg_of_nonneg_of_le_pi
    (by linarith [maxAngle_nonneg R r R]) (by linarith [maxAngle_le_pi R r R, Real.pi_pos])
  have hs1 : s ≤ 1 := Real.sin_le_one _
  have hθ_eq : maxAngle R r R = 2 * Real.arcsin s := by
    have := Real.arcsin_sin (x := maxAngle R r R / 2)
      (by linarith [maxAngle_nonneg R r R, Real.pi_pos])
      (by linarith [maxAngle_le_pi R r R])
    linarith
  -- Compute exact bounds on `s^2 = e^{-r} * (1 - e^{r - 2R}) / ((1 + e^{-r}) * (1 - e^{-2R}))`
  set x := Real.exp (-r / 2)
  have hx_pos : 0 < x := Real.exp_pos _
  have hx2 : x ^ 2 = Real.exp (-r) := by rw [← Real.exp_nat_mul]; congr 1; ring
  have hx3 : x ^ 3 = Real.exp (-3 * r / 2) := by rw [← Real.exp_nat_mul]; congr 1; ring
  have hx_le : x ≤ Real.exp (-(1 / 2 : ℝ)) := Real.exp_le_exp.mpr (by linarith)
  have hx2_le_half : x ^ 2 ≤ 1 / 2 := by
    rw [hx2]
    have h1 : Real.exp 1 ≥ 2 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos r)]
    have h2 : (2 : ℝ) ≤ Real.exp r := h1.trans (Real.exp_le_exp.mpr hr)
    linarith
  have hs2_eq : s ^ 2 = x ^ 2 * (1 - Real.exp (r - 2 * R)) /
      ((1 + x ^ 2) * (1 - Real.exp (-2 * R))) := by
    rw [hsin, Real.sq_sqrt (by
      refine div_nonneg ?_ (by
        have := sinh_pos_iff.mpr hr_pos; have := sinh_pos_iff.mpr hR_pos; positivity)
      rw [sub_nonneg, cosh_le_cosh, abs_of_nonneg (by linarith), abs_of_nonneg hR_pos.le]
      linarith)]
    have hnum : cosh R - cosh (R - r) =
        (1 / 2 : ℝ) * Real.exp R * (1 - Real.exp (-r)) * (1 - Real.exp (r - 2 * R)) := by
      rw [cosh_eq, cosh_eq]
      have h1 : Real.exp (R - r) = Real.exp R * Real.exp (-r) := by
        rw [← Real.exp_add, sub_eq_add_neg]
      have h2 : Real.exp (-(R - r)) = Real.exp R * Real.exp (r - 2 * R) := by
        rw [← Real.exp_add]; congr 1; ring
      have h3 : Real.exp (-R) = Real.exp R * Real.exp (r - 2 * R) * Real.exp (-r) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      rw [h1, h2, h3]; ring
    have hden : 2 * sinh r * sinh R =
        (1 / 2 : ℝ) * Real.exp R * Real.exp r * (1 - Real.exp (-2 * r)) *
          (1 - Real.exp (-2 * R)) := by
      rw [sinh_eq, sinh_eq]
      have h1 : Real.exp (-r) = Real.exp r * Real.exp (-2 * r) := by
        rw [← Real.exp_add]; congr 1; ring
      have h2 : Real.exp (-R) = Real.exp R * Real.exp (-2 * R) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [h1, h2]; ring
    rw [hnum, hden, hx2]
    have h1 : 1 - Real.exp (-2 * r) = (1 - Real.exp (-r)) * (1 + Real.exp (-r)) := by
      have : Real.exp (-2 * r) = Real.exp (-r) * Real.exp (-r) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [this]; ring
    have hne1 : (1 - Real.exp (-r)) ≠ 0 := by
      have : Real.exp (-r) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      linarith
    have hne2 : Real.exp R ≠ 0 := (Real.exp_pos R).ne'
    have hne3 : Real.exp r ≠ 0 := (Real.exp_pos r).ne'
    have hne4 : 1 - Real.exp (-2 * R) ≠ 0 := by
      have : Real.exp (-2 * R) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      linarith
    have hne5 : 1 + Real.exp (-r) ≠ 0 := by positivity
    rw [h1]
    have hinv : Real.exp (-r) = (Real.exp r)⁻¹ := Real.exp_neg r
    rw [hinv]
    field_simp [hne1, hne2, hne3, hne4, hne5]
    rw [mul_div_mul_left _ _ (by linarith [Real.add_one_le_exp r])]
  have hs_le_x : s ≤ x := by
    have h1 : Real.exp (-2 * R) ≤ Real.exp (r - 2 * R) := Real.exp_le_exp.mpr (by linarith)
    have h2 : 1 - Real.exp (r - 2 * R) ≤ 1 - Real.exp (-2 * R) := by linarith
    have hden_pos : 0 < 1 - Real.exp (-2 * R) := by
      have : Real.exp (-2 * R) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      linarith
    have h3 : (1 - Real.exp (r - 2 * R)) / (1 - Real.exp (-2 * R)) ≤ 1 :=
      (div_le_one hden_pos).mpr h2
    have h4 : s ^ 2 ≤ x ^ 2 := by
      rw [hs2_eq, mul_div_mul_comm]
      have h5 : x ^ 2 / (1 + x ^ 2) ≤ x ^ 2 :=
        div_le_self (sq_nonneg x) (by nlinarith)
      have h6 : 0 ≤ (1 - Real.exp (r - 2 * R)) / (1 - Real.exp (-2 * R)) :=
        div_nonneg (by
          have : Real.exp (r - 2 * R) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
          linarith) hden_pos.le
      nlinarith
    nlinarith [sq_nonneg (x - s)]
  have hs_ge : x * (1 - x ^ 2) ≤ s := by
    have hden_pos : 0 < (1 + x ^ 2) * (1 - Real.exp (-2 * R)) := by
      have : Real.exp (-2 * R) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      positivity
    have h_er : Real.exp (r - 2 * R) ≤ x ^ 2 := by
      rw [hx2]; exact Real.exp_le_exp.mpr (by linarith)
    have h_low : (1 - x ^ 2) ^ 2 * ((1 + x ^ 2) * (1 - Real.exp (-2 * R))) ≤
        1 - Real.exp (r - 2 * R) := by
      have h1 : (1 - x ^ 2) ^ 2 * (1 + x ^ 2) = 1 - x ^ 2 - x ^ 4 + x ^ 6 := by ring
      have h2 : (1 - x ^ 2) ^ 2 * (1 + x ^ 2) ≤ 1 - x ^ 2 := by
        nlinarith [sq_nonneg x, sq_nonneg (x^2)]
      have h3 : 1 - Real.exp (-2 * R) ≤ 1 := by linarith [Real.exp_pos (-2 * R)]
      have h4 : 0 ≤ (1 - x ^ 2) ^ 2 * (1 + x ^ 2) := by positivity
      nlinarith
    have hsq_le : (x * (1 - x ^ 2)) ^ 2 ≤ s ^ 2 := by
      rw [hs2_eq, le_div_iff₀ hden_pos]
      have : (x * (1 - x ^ 2)) ^ 2 * ((1 + x ^ 2) * (1 - Real.exp (-2 * R))) =
          x ^ 2 * ((1 - x ^ 2) ^ 2 * ((1 + x ^ 2) * (1 - Real.exp (-2 * R)))) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left h_low (sq_nonneg x)
    have hnn : 0 ≤ x * (1 - x ^ 2) := mul_nonneg hx_pos.le (by linarith)
    nlinarith [sq_nonneg (s - x * (1 - x ^ 2))]
  -- Combine `2 * s ≤ 2 * arcsin s ≤ 2 * s + 4 * s^3` with `x - x^3 ≤ s ≤ x`!
  have hlo : 2 * x - 2 * x ^ 3 ≤ maxAngle R r R := by
    rw [hθ_eq]
    have := self_le_arcsin hs0 hs1
    linarith
  have hhi : maxAngle R r R ≤ 2 * x + 4 * x ^ 3 := by
    rw [hθ_eq]
    have h1 := arcsin_le_add_two_mul_cube hs0 hs1
    have h2 : s ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ hs0 hs_le_x 3
    linarith
  rw [hx3] at hlo hhi
  rw [abs_le]
  constructor <;> linarith [Real.exp_pos (-3 * r / 2)]

/-- **Lemma `lem:domination-angle` (asymptotic form, `hyperbolic_vertex_cover_arxiv.tex:470-505`)**:
for `2 ≤ R` and `1 ≤ r_u ≤ r_v ≤ R`,
`|δ(r_u, r_v) - 2(e^{-r_u/2} - e^{-r_v/2})| ≤ 6 e^{-3 r_u / 2} + 6 e^{-3 r_v / 2}`. -/
theorem domination_angle_asymptotic {R r_u r_v : ℝ} (hR : 2 ≤ R) (hru : 1 ≤ r_u)
    (huv : r_u ≤ r_v) (hrvR : r_v ≤ R) :
    |(maxAngle R r_u R - maxAngle R r_v R) -
      2 * (Real.exp (-r_u / 2) - Real.exp (-r_v / 2))| ≤
      6 * Real.exp (-3 * r_u / 2) + 6 * Real.exp (-3 * r_v / 2) := by
  have h1 := maxAngle_boundary_asymptotic hR hru (huv.trans hrvR)
  have h2 := maxAngle_boundary_asymptotic hR (hru.trans huv) hrvR
  have hsplit : (maxAngle R r_u R - maxAngle R r_v R) -
      2 * (Real.exp (-r_u / 2) - Real.exp (-r_v / 2)) =
      (maxAngle R r_u R - 2 * Real.exp (-r_u / 2)) -
      (maxAngle R r_v R - 2 * Real.exp (-r_v / 2)) := by ring
  rw [hsplit]
  exact (abs_sub _ _).trans (add_le_add h1 h2)

/-- Asymptotic upper bound on `maxAngle R x x` for `x ≥ R / 2` and `0 < R`:
`maxAngle R x x ≤ 2 * exp ((R - 2 * x) / 2) * (1 + 2 * exp (R - 2 * x))`. -/
theorem maxAngle_diag_le {R x : ℝ} (hR : 0 < R) (hx : R / 2 ≤ x) (hxR : x ≤ R) :
    maxAngle R x x ≤ 2 * Real.exp ((R - 2 * x) / 2) * (1 + 2 * Real.exp (R - 2 * x)) := by
  have hsin := sin_half_maxAngle_diag hR hx hxR
  set s := Real.sin (maxAngle R x x / 2)
  have hs0 : 0 ≤ s := Real.sin_nonneg_of_nonneg_of_le_pi
    (by linarith [maxAngle_nonneg R x x]) (by linarith [maxAngle_le_pi R x x, Real.pi_pos])
  have hs1 : s ≤ 1 := Real.sin_le_one _
  have hθ_eq : maxAngle R x x = 2 * Real.arcsin s := by
    have := Real.arcsin_sin (x := maxAngle R x x / 2)
      (by linarith [maxAngle_nonneg R x x, Real.pi_pos])
      (by linarith [maxAngle_le_pi R x x])
    linarith
  have hs_le : s ≤ Real.exp ((R - 2 * x) / 2) := by
    rw [hsin, sinh_eq, sinh_eq]
    have hnum : Real.exp (R / 2) - Real.exp (-(R / 2)) =
        Real.exp (R / 2) * (1 - Real.exp (-R)) := by
      have : Real.exp (-(R / 2)) = Real.exp (R / 2) * Real.exp (-R) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [this]; ring
    have hden : Real.exp x - Real.exp (-x) = Real.exp x * (1 - Real.exp (-2 * x)) := by
      have : Real.exp (-x) = Real.exp x * Real.exp (-2 * x) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [this]; ring
    have hdiv : ((Real.exp (R / 2) - Real.exp (-(R / 2))) / 2) /
        ((Real.exp x - Real.exp (-x)) / 2) =
        (Real.exp (R / 2) / Real.exp x) * ((1 - Real.exp (-R)) / (1 - Real.exp (-2 * x))) := by
      rw [hnum, hden, div_div_div_cancel_right₀ (by norm_num), mul_div_mul_comm]
    rw [hdiv, ← Real.exp_sub, show R / 2 - x = (R - 2 * x) / 2 by ring]
    have hden_pos : 0 < 1 - Real.exp (-2 * x) := by
      have : Real.exp (-2 * x) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      linarith
    have hfrac : (1 - Real.exp (-R)) / (1 - Real.exp (-2 * x)) ≤ 1 := by
      rw [div_le_one hden_pos]
      have : Real.exp (-2 * x) ≤ Real.exp (-R) := Real.exp_le_exp.mpr (by linarith)
      linarith
    have hmul := mul_le_mul_of_nonneg_left hfrac (Real.exp_pos ((R - 2 * x) / 2)).le
    simpa using hmul
  rw [hθ_eq]
  have h1 := arcsin_le_add_two_mul_cube hs0 hs1
  have h2 : s ^ 3 ≤ Real.exp ((R - 2 * x) / 2) ^ 3 := pow_le_pow_left₀ hs0 hs_le 3
  have h3 : Real.exp ((R - 2 * x) / 2) ^ 3 =
      Real.exp ((R - 2 * x) / 2) * Real.exp (R - 2 * x) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
  nlinarith

private lemma sin_half_maxAngle_spec (R r x : ℝ) :
    0 ≤ Real.sin (maxAngle R r x / 2) ∧ Real.sin (maxAngle R r x / 2) ≤ 1 ∧
      maxAngle R r x = 2 * Real.arcsin (Real.sin (maxAngle R r x / 2)) := by
  refine ⟨Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [maxAngle_nonneg R r x])
    (by linarith [maxAngle_le_pi R r x, Real.pi_pos]), Real.sin_le_one _, ?_⟩
  have := Real.arcsin_sin (x := maxAngle R r x / 2)
    (by linarith [maxAngle_nonneg R r x, Real.pi_pos]) (by linarith [maxAngle_le_pi R r x])
  linarith

/-- Lower bound on `maxAngle R r x` for `R / 2 ≤ r ≤ x ≤ R`:
`2 * exp ((R - r - x) / 2) * (1 - exp (r - x - R) - exp (x - r - R)) ≤ maxAngle R r x`?
Even simpler: for `r + x > R`, `sin (θ(r, x) / 2) ≥ exp ((R - r - x) / 2) * √(1 - 2 e^{x - r - R})`
— specifically when `R / 2 ≤ r ≤ x ≤ R`, `x - r - R ≤ -r` and `r - x - R ≤ -R`, so
`sin (θ(r, x) / 2) ≥ exp ((R - r - x) / 2) * (1 - 2 * exp (-r))`! -/
theorem maxAngle_ge_exp {R r x : ℝ} (hR : 2 ≤ R) (hr : R / 2 ≤ r) (hrx : r ≤ x) (hxR : x ≤ R)
    (hsum : R < r + x) :
    2 * Real.exp ((R - r - x) / 2) * (1 - 2 * Real.exp (-r)) ≤ maxAngle R r x := by
  have hR_pos : 0 < R := by linarith
  have hr_pos : 0 < r := by linarith
  have hx_pos : 0 < x := by linarith
  set A := (cosh r * cosh x - cosh R) / (sinh r * sinh x)
  have hA : A ∈ Set.Icc (-1 : ℝ) 1 :=
    maxAngle_arg_mem_Icc hr_pos.le (hrx.trans hxR) hx_pos.le hxR hsum
  have hθ_def : maxAngle R r x = Real.arccos A := by
    have hnot : ¬ (r + x ≤ R) := not_le.mpr hsum
    simp only [maxAngle_eq_ite, hnot, ↓reduceIte, A]
  set s := Real.sin (maxAngle R r x / 2)
  obtain ⟨hs0, hs1, hθ_eq⟩ := sin_half_maxAngle_spec R r x
  have hs2 : s ^ 2 = (cosh R - cosh (r - x)) / (2 * sinh r * sinh x) := by
    have hc := Real.cos_two_mul (maxAngle R r x / 2)
    have hcos_eq : Real.cos (maxAngle R r x) = A := by rw [hθ_def, Real.cos_arccos hA.1 hA.2]
    rw [show 2 * (maxAngle R r x / 2) = maxAngle R r x by ring, hcos_eq] at hc
    have hsq : s ^ 2 = (1 - A) / 2 := by
      linarith [Real.sin_sq_add_cos_sq (maxAngle R r x / 2)]
    rw [hsq]
    have hsr : sinh r ≠ 0 := (sinh_pos_iff.mpr hr_pos).ne'
    have hsx : sinh x ≠ 0 := (sinh_pos_iff.mpr hx_pos).ne'
    dsimp only [A]
    rw [cosh_sub]
    field_simp [hsr, hsx]
    ring
  set t := Real.exp ((R - r - x) / 2)
  have ht_pos : 0 < t := Real.exp_pos _
  have ht2 : t ^ 2 = Real.exp (R - r - x) := by rw [← Real.exp_nat_mul]; congr 1; ring
  have hs2_ge : (t * (1 - 2 * Real.exp (-r))) ^ 2 ≤ s ^ 2 := by
    rw [hs2, mul_pow, ht2]
    have hnum : cosh R - cosh (r - x) ≥
        (1 / 2 : ℝ) * Real.exp R * (1 - 2 * Real.exp (-r)) := by
      rw [cosh_eq, cosh_eq]
      have h1 : Real.exp (r - x) ≤ Real.exp R * Real.exp (-r) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
      have h2 : Real.exp (-(r - x)) ≤ Real.exp R * Real.exp (-r) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
      have h3 : 0 ≤ Real.exp (-R) := (Real.exp_pos _).le
      linarith
    have hden_pos : 0 < 2 * sinh r * sinh x := by
      have := sinh_pos_iff.mpr hr_pos; have := sinh_pos_iff.mpr hx_pos; positivity
    have hden_le : 2 * sinh r * sinh x ≤ (1 / 2 : ℝ) * Real.exp (r + x) := by
      rw [sinh_eq, sinh_eq, Real.exp_add]
      have h1 : 0 < Real.exp (-r) := Real.exp_pos _
      have h2 : 0 < Real.exp (-x) := Real.exp_pos _
      have h3 : Real.exp r * Real.exp (-x) ≥ 0 := by positivity
      have h4 : Real.exp (-r) * Real.exp x ≥ 0 := by positivity
      have h5 : Real.exp (-r) * Real.exp (-x) ≤ Real.exp r * Real.exp (-x) := by
        exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) h2.le
      nlinarith
    have hpow_le : (1 - 2 * Real.exp (-r)) ^ 2 ≤ 1 - 2 * Real.exp (-r) := by
      have h_er : 2 * Real.exp (-r) ≤ 1 := by
        have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have h2 : (2 : ℝ) ≤ Real.exp r := h1.trans (Real.exp_le_exp.mpr (by linarith))
        rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos r)]
        linarith
      nlinarith [Real.exp_pos (-r)]
    have hfrac1 : Real.exp (R - r - x) * (1 - 2 * Real.exp (-r)) ≤
        (cosh R - cosh (r - x)) / ((1 / 2 : ℝ) * Real.exp (r + x)) := by
      rw [le_div_iff₀ (by positivity)]
      have heq : Real.exp (R - r - x) * ((1 / 2 : ℝ) * Real.exp (r + x)) =
          (1 / 2 : ℝ) * Real.exp R := by
        have : Real.exp (R - r - x) * Real.exp (r + x) = Real.exp R := by
          rw [← Real.exp_add]; congr 1; ring
        linarith
      nlinarith
    have hfrac2 : (cosh R - cosh (r - x)) / ((1 / 2 : ℝ) * Real.exp (r + x)) ≤
        (cosh R - cosh (r - x)) / (2 * sinh r * sinh x) := by
      refine div_le_div_of_nonneg_left ?_ hden_pos hden_le
      have h_er : 2 * Real.exp (-r) ≤ 1 := by
        have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have h2 : (2 : ℝ) ≤ Real.exp r := h1.trans (Real.exp_le_exp.mpr (by linarith))
        rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos r)]; linarith
      nlinarith [Real.exp_pos R]
    exact (mul_le_mul_of_nonneg_left hpow_le (Real.exp_pos _).le).trans (hfrac1.trans hfrac2)
  have h_er : 0 ≤ 1 - 2 * Real.exp (-r) := by
    have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h2 : (2 : ℝ) ≤ Real.exp r := h1.trans (Real.exp_le_exp.mpr (by linarith))
    have h3 : 2 * (Real.exp r)⁻¹ ≤ 1 := (mul_inv_le_iff₀ (Real.exp_pos r)).mpr (by linarith)
    rw [Real.exp_neg]; linarith
  have hs_ge : t * (1 - 2 * Real.exp (-r)) ≤ s := by
    nlinarith [sq_nonneg (s - t * (1 - 2 * Real.exp (-r))), mul_nonneg ht_pos.le h_er]
  rw [hθ_eq]
  linarith [self_le_arcsin hs0 hs1]

/-- Multiplicative bounds on `sinh a / sinh b` for `0 < a ≤ b`:
`exp (a - b) * (1 - exp (-2 * a)) ≤ sinh a / sinh b ≤ exp (a - b)`. -/
private lemma sinh_div_sinh_bounds {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    Real.exp (a - b) * (1 - Real.exp (-2 * a)) ≤ sinh a / sinh b ∧
      sinh a / sinh b ≤ Real.exp (a - b) := by
  have hb : 0 < b := ha.trans_le hab
  have h1 : sinh a = (1 / 2 : ℝ) * Real.exp a * (1 - Real.exp (-2 * a)) := by
    rw [sinh_eq]
    have : Real.exp (-a) = Real.exp a * Real.exp (-2 * a) := by rw [← Real.exp_add]; congr 1; ring
    linarith
  have h2 : sinh b = (1 / 2 : ℝ) * Real.exp b * (1 - Real.exp (-2 * b)) := by
    rw [sinh_eq]
    have : Real.exp (-b) = Real.exp b * Real.exp (-2 * b) := by rw [← Real.exp_add]; congr 1; ring
    linarith
  have hden_pos : 0 < 1 - Real.exp (-2 * b) := by
    have : Real.exp (-2 * b) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  have hnum_pos : 0 < 1 - Real.exp (-2 * a) := by
    have : Real.exp (-2 * a) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  have hle_den : 1 - Real.exp (-2 * a) ≤ 1 - Real.exp (-2 * b) := by
    have : Real.exp (-2 * b) ≤ Real.exp (-2 * a) := Real.exp_le_exp.mpr (by linarith)
    linarith
  have hden_le1 : 1 - Real.exp (-2 * b) ≤ 1 := by linarith [Real.exp_pos (-2 * b)]
  have hratio : sinh a / sinh b =
      Real.exp (a - b) * ((1 - Real.exp (-2 * a)) / (1 - Real.exp (-2 * b))) := by
    rw [h1, h2, Real.exp_sub]
    have heb : Real.exp b ≠ 0 := (Real.exp_pos b).ne'
    field_simp [heb, hden_pos.ne']
  rw [hratio]
  constructor
  · refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    exact (le_div_iff₀ hden_pos).mpr (by nlinarith)
  · have hq : (1 - Real.exp (-2 * a)) / (1 - Real.exp (-2 * b)) ≤ 1 :=
      (div_le_one hden_pos).mpr hle_den
    simpa using mul_le_mul_of_nonneg_left hq (Real.exp_pos (a - b)).le

/-- Exact half-angle factorization for `maxAngle R r x` when `r + x > R`:
`sin (maxAngle R r x / 2) ^ 2 =
  (sinh ((R + r - x)/2) / sinh r) * (sinh ((R - r + x)/2) / sinh x)`. -/
private lemma sin_sq_half_maxAngle_eq {R r x : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (hx : 0 < x) (hxR : x ≤ R) (hsum : R < r + x) :
    Real.sin (maxAngle R r x / 2) ^ 2 =
      (sinh ((R + r - x) / 2) / sinh r) * (sinh ((R - r + x) / 2) / sinh x) := by
  set A := (cosh r * cosh x - cosh R) / (sinh r * sinh x)
  have hA : A ∈ Set.Icc (-1 : ℝ) 1 := maxAngle_arg_mem_Icc hr.le hrR hx.le hxR hsum
  have hθ_def : maxAngle R r x = Real.arccos A := by
    have hnot : ¬ (r + x ≤ R) := not_le.mpr hsum
    simp only [maxAngle_eq_ite, hnot, ↓reduceIte, A]
  have hc := Real.cos_two_mul (maxAngle R r x / 2)
  have hcos_eq : Real.cos (maxAngle R r x) = A := by rw [hθ_def, Real.cos_arccos hA.1 hA.2]
  rw [show 2 * (maxAngle R r x / 2) = maxAngle R r x by ring, hcos_eq] at hc
  have hsq : Real.sin (maxAngle R r x / 2) ^ 2 = (1 - A) / 2 := by
    linarith [Real.sin_sq_add_cos_sq (maxAngle R r x / 2)]
  rw [hsq]
  have hsr : sinh r ≠ 0 := (sinh_pos_iff.mpr hr).ne'
  have hsx : sinh x ≠ 0 := (sinh_pos_iff.mpr hx).ne'
  have hprod : 2 * sinh ((R + r - x) / 2) * sinh ((R - r + x) / 2) = cosh R - cosh (r - x) := by
    have h1 := Real.cosh_add ((R + r - x) / 2) ((R - r + x) / 2)
    have h2 := Real.cosh_sub ((R + r - x) / 2) ((R - r + x) / 2)
    rw [show (R + r - x) / 2 + (R - r + x) / 2 = R by ring] at h1
    rw [show (R + r - x) / 2 - (R - r + x) / 2 = r - x by ring] at h2
    linarith
  have hnum : (1 - A) / 2 = (cosh R - cosh (r - x)) / (2 * sinh r * sinh x) := by
    dsimp only [A]
    rw [cosh_sub]
    field_simp [hsr, hsx]
    ring
  rw [hnum, ← hprod]
  field_simp [hsr, hsx]

/-- General upper bound on `maxAngle R r x` for ALL `0 < r ≤ R`, `0 < x ≤ R` with `R < r + x`:
`maxAngle R r x ≤ 2 * exp ((R - r - x) / 2) * (1 + 2 * exp (R - r - x))`. -/
theorem maxAngle_le_exp {R r x : ℝ} (hr : 0 < r) (hrR : r ≤ R) (hx : 0 < x) (hxR : x ≤ R)
    (hsum : R < r + x) :
    maxAngle R r x ≤ 2 * Real.exp ((R - r - x) / 2) * (1 + 2 * Real.exp (R - r - x)) := by
  set s := Real.sin (maxAngle R r x / 2)
  obtain ⟨hs0, hs1, hθ_eq⟩ := sin_half_maxAngle_spec R r x
  have hsq := sin_sq_half_maxAngle_eq hr hrR hx hxR hsum
  have hb1 := (sinh_div_sinh_bounds (show 0 < (R + r - x) / 2 by linarith)
    (show (R + r - x) / 2 ≤ r by linarith)).2
  have hb2 := (sinh_div_sinh_bounds (show 0 < (R - r + x) / 2 by linarith)
    (show (R - r + x) / 2 ≤ x by linarith)).2
  have hs2_le : s ^ 2 ≤ Real.exp ((R - r - x) / 2) ^ 2 := by
    rw [hsq, ← Real.exp_nat_mul]
    have hmul := mul_le_mul hb1 hb2
      (div_nonneg (sinh_nonneg_iff.mpr (by linarith)) (sinh_pos_iff.mpr hx).le)
      (Real.exp_pos _).le
    refine hmul.trans (le_of_eq ?_)
    rw [← Real.exp_add]; congr 1; ring
  have hs_le : s ≤ Real.exp ((R - r - x) / 2) := by
    nlinarith [sq_nonneg (Real.exp ((R - r - x) / 2) - s), Real.exp_pos ((R - r - x) / 2)]
  rw [hθ_eq]
  have h1 := arcsin_le_add_two_mul_cube hs0 hs1
  have h2 : s ^ 3 ≤ Real.exp ((R - r - x) / 2) ^ 3 := pow_le_pow_left₀ hs0 hs_le 3
  have h3 : Real.exp ((R - r - x) / 2) ^ 3 =
      Real.exp ((R - r - x) / 2) * Real.exp (R - r - x) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
  nlinarith

/-- Sharp lower bound on `maxAngle R r x` for `R / 2 ≤ r ≤ R` and `R - r / 2 ≤ x ≤ R`:
`2 * exp ((R - r - x) / 2) * (1 - exp (-R / 2)) ≤ maxAngle R r x`. -/
theorem maxAngle_ge_exp_of_ge {R r x : ℝ} (hR : 0 < R) (hr : R / 2 ≤ r) (hrR : r ≤ R)
    (hx : R - r / 2 ≤ x) (hxR : x ≤ R) :
    2 * Real.exp ((R - r - x) / 2) * (1 - Real.exp (-R / 2)) ≤ maxAngle R r x := by
  have hr_pos : 0 < r := by linarith
  have hx_pos : 0 < x := by linarith
  have hsum : R < r + x := by linarith
  set s := Real.sin (maxAngle R r x / 2)
  obtain ⟨hs0, hs1, hθ_eq⟩ := sin_half_maxAngle_spec R r x
  have hsq := sin_sq_half_maxAngle_eq hr_pos hrR hx_pos hxR hsum
  have hb1 := (sinh_div_sinh_bounds (show 0 < (R + r - x) / 2 by linarith)
    (show (R + r - x) / 2 ≤ r by linarith)).1
  have hb2 := (sinh_div_sinh_bounds (show 0 < (R - r + x) / 2 by linarith)
    (show (R - r + x) / 2 ≤ x by linarith)).1
  have hf1 : 1 - Real.exp (-R / 2) ≤ 1 - Real.exp (-2 * ((R + r - x) / 2)) := by
    have : Real.exp (-2 * ((R + r - x) / 2)) ≤ Real.exp (-R / 2) :=
      Real.exp_le_exp.mpr (by linarith)
    linarith
  have hf2 : 1 - Real.exp (-R / 2) ≤ 1 - Real.exp (-2 * ((R - r + x) / 2)) := by
    have : Real.exp (-2 * ((R - r + x) / 2)) ≤ Real.exp (-R / 2) :=
      Real.exp_le_exp.mpr (by linarith)
    linarith
  have hnn : 0 ≤ 1 - Real.exp (-R / 2) := by
    have : Real.exp (-R / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  have hlo1 : Real.exp ((R + r - x) / 2 - r) * (1 - Real.exp (-R / 2)) ≤
      sinh ((R + r - x) / 2) / sinh r :=
    (mul_le_mul_of_nonneg_left hf1 (Real.exp_pos _).le).trans hb1
  have hlo2 : Real.exp ((R - r + x) / 2 - x) * (1 - Real.exp (-R / 2)) ≤
      sinh ((R - r + x) / 2) / sinh x :=
    (mul_le_mul_of_nonneg_left hf2 (Real.exp_pos _).le).trans hb2
  have hs2_ge : (Real.exp ((R - r - x) / 2) * (1 - Real.exp (-R / 2))) ^ 2 ≤ s ^ 2 := by
    rw [hsq]
    have hmul := mul_le_mul hlo1 hlo2 (mul_nonneg (Real.exp_pos _).le hnn)
      (div_nonneg (sinh_nonneg_iff.mpr (by linarith)) (sinh_pos_iff.mpr hr_pos).le)
    refine le_trans (le_of_eq ?_) hmul
    rw [mul_pow, ← Real.exp_nat_mul]
    simp only [Nat.cast_ofNat]
    have : Real.exp ((R + r - x) / 2 - r) * Real.exp ((R - r + x) / 2 - x) =
        Real.exp (2 * ((R - r - x) / 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [← this]; ring
  have hs_ge : Real.exp ((R - r - x) / 2) * (1 - Real.exp (-R / 2)) ≤ s := by
    nlinarith [sq_nonneg (s - Real.exp ((R - r - x) / 2) * (1 - Real.exp (-R / 2))),
      mul_nonneg (Real.exp_pos ((R - r - x) / 2)).le hnn]
  rw [hθ_eq]
  linarith [self_le_arcsin hs0 hs1]


end Papers.arxiv_1904_12503
