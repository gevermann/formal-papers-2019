module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naghmeh Akhavan and James A. Yorke,
   "Population collapse in Elite-dominated societies: A differential equations model without
   differential equations", arXiv:1908.02870v1 (submitted 2019-08-07),
   https://arxiv.org/abs/1908.02870v1.
   Original paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_1908_02870.DownwardMobility
public import Papers.arxiv_1908_02870.Handy

/-!
# Clamped HANDY* Vector Field: Continuity and Lipschitz Estimates

This module constructs the clamped four-dimensional vector field `handyField` used to obtain global
$C^1$ trajectories of the time-varying Elite-dominated HANDY* ODE system (`Eq. (5.1)`) via
Picard–Lindelöf (`ODE.nonautFlow`), proving continuity and global Lipschitz regularity in the state
variable on $[0, T] \times \mathbb{R}^4$.

## Main declarations

* `Papers.arxiv_1908_02870.HandyE4`, `Papers.arxiv_1908_02870.handyMk4`,
  `Papers.arxiv_1908_02870.handyClamp`.
* `Papers.arxiv_1908_02870.handyField`,
  `Papers.arxiv_1908_02870.handyField_continuousOn`,
  `Papers.arxiv_1908_02870.handyField_lipschitz`.

## Source correspondence

* Section 5 (`Eq. (5.1)`, `Eq. (5.8)`): clamped ODE vector field
  for `exists_handyStarTrajectory_of_isHandyStarParams`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function Metric Set Topology

namespace Papers.arxiv_1908_02870

section HandyField

/-- Four-dimensional Euclidean state space `ℝ⁴` for `(BEnv, BStor, C, E)`. -/
abbrev HandyE4 := EuclideanSpace ℝ (Fin 4)

/-- Standard basis vector `e_i` in `HandyE4`. -/
noncomputable def handyUnit4 (i : Fin 4) : HandyE4 :=
  EuclideanSpace.single i (1 : ℝ)

/-- Constructs a point in `HandyE4` from four scalar coordinates `(a, b, c, d)`. -/
noncomputable def handyMk4 (a b c d : ℝ) : HandyE4 :=
  a • handyUnit4 0 + b • handyUnit4 1 + c • handyUnit4 2 + d • handyUnit4 3

/-- Definitional equality for `Papers.arxiv_1908_02870.handyMk4`. -/
lemma handyMk4_def (a b c d : ℝ) :
    handyMk4 a b c d =
      a • EuclideanSpace.single (0 : Fin 4) (1 : ℝ) +
        b • EuclideanSpace.single (1 : Fin 4) (1 : ℝ) +
        c • EuclideanSpace.single (2 : Fin 4) (1 : ℝ) +
        d • EuclideanSpace.single (3 : Fin 4) (1 : ℝ) := rfl

/-- Zero-th coordinate of `handyMk4 a b c d`. -/
lemma handyMk4_apply_zero (a b c d : ℝ) : handyMk4 a b c d 0 = a := by
  dsimp [handyMk4, handyUnit4]
  simp

/-- First coordinate of `handyMk4 a b c d`. -/
lemma handyMk4_apply_one (a b c d : ℝ) : handyMk4 a b c d 1 = b := by
  dsimp [handyMk4, handyUnit4]
  simp

/-- Second coordinate of `handyMk4 a b c d`. -/
lemma handyMk4_apply_two (a b c d : ℝ) : handyMk4 a b c d 2 = c := by
  dsimp [handyMk4, handyUnit4]
  simp

/-- Third coordinate of `handyMk4 a b c d`. -/
lemma handyMk4_apply_three (a b c d : ℝ) : handyMk4 a b c d 3 = d := by
  dsimp [handyMk4, handyUnit4]
  simp

private lemma norm_handyUnit4_le_one (i : Fin 4) : ‖handyUnit4 i‖ ≤ 1 := by
  have hsq : ‖handyUnit4 i‖ ^ 2 = 1 := by
    dsimp [handyUnit4]
    rw [PiLp.norm_sq_eq_of_L2]
    fin_cases i <;> simp [PiLp.single_apply]
  nlinarith [norm_nonneg (handyUnit4 i)]

private lemma norm_handyMk4_sub_le (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℝ) :
    ‖handyMk4 a₁ b₁ c₁ d₁ - handyMk4 a₂ b₂ c₂ d₂‖ ≤
      |a₁ - a₂| + |b₁ - b₂| + |c₁ - c₂| + |d₁ - d₂| := by
  have hdiff : handyMk4 a₁ b₁ c₁ d₁ - handyMk4 a₂ b₂ c₂ d₂ =
      (a₁ - a₂) • handyUnit4 0 + (b₁ - b₂) • handyUnit4 1 + (c₁ - c₂) • handyUnit4 2 +
        (d₁ - d₂) • handyUnit4 3 := by
    dsimp [handyMk4]
    simp only [sub_smul]
    abel
  rw [hdiff]
  have h0 : ‖(a₁ - a₂) • handyUnit4 0‖ ≤ |a₁ - a₂| := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (norm_handyUnit4_le_one 0)
  have h1 : ‖(b₁ - b₂) • handyUnit4 1‖ ≤ |b₁ - b₂| := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (norm_handyUnit4_le_one 1)
  have h2 : ‖(c₁ - c₂) • handyUnit4 2‖ ≤ |c₁ - c₂| := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (norm_handyUnit4_le_one 2)
  have h3 : ‖(d₁ - d₂) • handyUnit4 3‖ ≤ |d₁ - d₂| := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (norm_handyUnit4_le_one 3)
  calc ‖(a₁ - a₂) • handyUnit4 0 + (b₁ - b₂) • handyUnit4 1 + (c₁ - c₂) • handyUnit4 2 +
          (d₁ - d₂) • handyUnit4 3‖
      ≤ ‖(a₁ - a₂) • handyUnit4 0 + (b₁ - b₂) • handyUnit4 1 + (c₁ - c₂) • handyUnit4 2‖ +
          ‖(d₁ - d₂) • handyUnit4 3‖ := norm_add_le _ _
    _ ≤ (‖(a₁ - a₂) • handyUnit4 0 + (b₁ - b₂) • handyUnit4 1‖ +
          ‖(c₁ - c₂) • handyUnit4 2‖) + ‖(d₁ - d₂) • handyUnit4 3‖ :=
          add_le_add (norm_add_le _ _) le_rfl
    _ ≤ ((‖(a₁ - a₂) • handyUnit4 0‖ + ‖(b₁ - b₂) • handyUnit4 1‖) +
          ‖(c₁ - c₂) • handyUnit4 2‖) + ‖(d₁ - d₂) • handyUnit4 3‖ :=
          add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl
    _ ≤ |a₁ - a₂| + |b₁ - b₂| + |c₁ - c₂| + |d₁ - d₂| := by linarith only [h0, h1, h2, h3]

private lemma abs_apply_sub_le (x y : HandyE4) (i : Fin 4) : |x i - y i| ≤ ‖x - y‖ := by
  simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) i

/-- Clamps a real number `u` onto `[a, b]` (assuming `a ≤ b`). -/
def handyClamp (a b u : ℝ) : ℝ :=
  max a (min b u)

/-- Definitional equality for `Papers.arxiv_1908_02870.handyClamp`. -/
lemma handyClamp_def (a b u : ℝ) : handyClamp a b u = max a (min b u) := rfl

/-- Values of `handyClamp a b` lie inside `[a, b]` whenever `a ≤ b`. -/
theorem handyClamp_mem {a b : ℝ} (hab : a ≤ b) (u : ℝ) :
    a ≤ handyClamp a b u ∧ handyClamp a b u ≤ b :=
  ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩

/-- `handyClamp a b u = u` whenever `a ≤ u ≤ b`. -/
theorem handyClamp_eq_self {a b u : ℝ} (ha : a ≤ u) (hb : u ≤ b) :
    handyClamp a b u = u := by
  rw [handyClamp_def, min_eq_right hb, max_eq_right ha]

/-- `handyClamp a b u = a` whenever `u ≤ a`. -/
theorem handyClamp_eq_left {a b u : ℝ} (hu : u ≤ a) : handyClamp a b u = a := by
  rw [handyClamp_def]
  exact max_eq_left ((min_le_right b u).trans hu)

/-- `handyClamp a b u = b` whenever `a ≤ b` and `b ≤ u`. -/
theorem handyClamp_eq_right {a b u : ℝ} (hab : a ≤ b) (hu : b ≤ u) :
    handyClamp a b u = b := by
  rw [handyClamp_def, min_eq_left hu, max_eq_right hab]

private lemma continuous_handyClamp (a b : ℝ) : Continuous (handyClamp a b) := by
  unfold handyClamp; fun_prop

private lemma abs_handyClamp_sub_le (a b u v : ℝ) :
    |handyClamp a b u - handyClamp a b v| ≤ |u - v| := by
  have hmin : |min b u - min b v| ≤ |u - v| := by
    rcases le_total b u with hbu | hub <;> rcases le_total b v with hbv | hvb
    · rw [min_eq_left hbu, min_eq_left hbv, sub_self, abs_zero]; exact abs_nonneg _
    · rw [min_eq_left hbu, min_eq_right hvb]
      have hsub : b - v ≤ u - v := by linarith only [hbu]
      have h0 : 0 ≤ b - v := by linarith only [hvb]
      rw [abs_of_nonneg h0]
      exact hsub.trans (le_abs_self (u - v))
    · rw [min_eq_right hub, min_eq_left hbv]
      have hsub : b - u ≤ v - u := by linarith only [hbv]
      have h0 : 0 ≤ b - u := by linarith only [hub]
      rw [abs_sub_comm u b, abs_of_nonneg h0, abs_sub_comm u v]
      exact hsub.trans (le_abs_self (v - u))
    · rw [min_eq_right hub, min_eq_right hvb]
  have hmax : ∀ p q : ℝ, |max a p - max a q| ≤ |p - q| := fun p q ↦ by
    rcases le_total a p with hap | hpa <;> rcases le_total a q with haq | hqa
    · rw [max_eq_right hap, max_eq_right haq]
    · rw [max_eq_right hap, max_eq_left hqa]
      have hsub : p - a ≤ p - q := by linarith only [hqa]
      have h0 : 0 ≤ p - a := by linarith only [hap]
      rw [abs_of_nonneg h0]
      exact hsub.trans (le_abs_self (p - q))
    · rw [max_eq_left hpa, max_eq_right haq]
      have hsub : q - a ≤ q - p := by linarith only [hpa]
      have h0 : 0 ≤ q - a := by linarith only [haq]
      rw [abs_sub_comm a q, abs_of_nonneg h0, abs_sub_comm p q]
      exact hsub.trans (le_abs_self (q - p))
    · rw [max_eq_left hpa, max_eq_left hqa, sub_self, abs_zero]; exact abs_nonneg _
  exact (hmax (min b u) (min b v)).trans hmin

private lemma abs_min_sub_min_le (a b c d : ℝ) :
    |min a b - min c d| ≤ |a - c| + |b - d| := by
  have hac : |min a b - min c b| ≤ |a - c| := by
    rw [min_comm a b, min_comm c b]
    rcases le_total b a with hba | hab <;> rcases le_total b c with hbc | hcb
    · rw [min_eq_left hba, min_eq_left hbc, sub_self, abs_zero]; exact abs_nonneg _
    · rw [min_eq_left hba, min_eq_right hcb]
      rw [abs_of_nonneg (by linarith only [hcb])]
      exact (by linarith only [hba] : b - c ≤ a - c).trans (le_abs_self _)
    · rw [min_eq_right hab, min_eq_left hbc]
      rw [abs_sub_comm a b, abs_of_nonneg (by linarith only [hab]), abs_sub_comm a c]
      exact (by linarith only [hbc] : b - a ≤ c - a).trans (le_abs_self _)
    · rw [min_eq_right hab, min_eq_right hcb]
  have hbd : |min c b - min c d| ≤ |b - d| := by
    rcases le_total c b with hcb | hbc <;> rcases le_total c d with hcd | hdc
    · rw [min_eq_left hcb, min_eq_left hcd, sub_self, abs_zero]; exact abs_nonneg _
    · rw [min_eq_left hcb, min_eq_right hdc]
      rw [abs_of_nonneg (by linarith only [hdc])]
      exact (by linarith only [hcb] : c - d ≤ b - d).trans (le_abs_self _)
    · rw [min_eq_right hbc, min_eq_left hcd]
      rw [abs_sub_comm b c, abs_of_nonneg (by linarith only [hbc]), abs_sub_comm b d]
      exact (by linarith only [hcd] : c - b ≤ d - b).trans (le_abs_self _)
    · rw [min_eq_right hbc, min_eq_right hdc]
  calc |min a b - min c d|
      = |(min a b - min c b) + (min c b - min c d)| := by ring_nf
    _ ≤ |min a b - min c b| + |min c b - min c d| := abs_add_le _ _
    _ ≤ |a - c| + |b - d| := add_le_add hac hbd

private lemma abs_mul_sub_mul_le {B₁ B₂ u₁ u₂ v₁ v₂ : ℝ}
    (hu₁ : |u₁| ≤ B₁) (hv₂ : |v₂| ≤ B₂) :
    |u₁ * v₁ - u₂ * v₂| ≤ B₁ * |v₁ - v₂| + B₂ * |u₁ - u₂| := by
  have hB1 : 0 ≤ B₁ := (abs_nonneg u₁).trans hu₁
  have hB2 : 0 ≤ B₂ := (abs_nonneg v₂).trans hv₂
  have heq : u₁ * v₁ - u₂ * v₂ = u₁ * (v₁ - v₂) + (u₁ - u₂) * v₂ := by ring
  rw [heq]
  calc |u₁ * (v₁ - v₂) + (u₁ - u₂) * v₂|
      ≤ |u₁ * (v₁ - v₂)| + |(u₁ - u₂) * v₂| := abs_add_le _ _
    _ = |u₁| * |v₁ - v₂| + |u₁ - u₂| * |v₂| := by rw [abs_mul, abs_mul]
    _ ≤ B₁ * |v₁ - v₂| + |u₁ - u₂| * B₂ :=
          add_le_add (mul_le_mul_of_nonneg_right hu₁ (abs_nonneg _))
            (mul_le_mul_of_nonneg_left hv₂ (abs_nonneg _))
    _ = B₁ * |v₁ - v₂| + B₂ * |u₁ - u₂| := by ring

private lemma abs_div_sub_div_le {B u₁ u₂ v₁ v₂ d : ℝ}
    (hd : 0 < d) (hu₂ : |u₂| ≤ B) (hv₁ : d ≤ v₁) (hv₂ : d ≤ v₂) :
    |u₁ / v₁ - u₂ / v₂| ≤ |u₁ - u₂| / d + (B / d ^ 2) * |v₁ - v₂| := by
  have hB : 0 ≤ B := (abs_nonneg u₂).trans hu₂
  have hv1p : 0 < v₁ := lt_of_lt_of_le hd hv₁
  have hv2p : 0 < v₂ := lt_of_lt_of_le hd hv₂
  have heq : u₁ / v₁ - u₂ / v₂ = (u₁ - u₂) / v₁ + u₂ * (v₂ - v₁) / (v₁ * v₂) := by
    field_simp [hv1p.ne', hv2p.ne']; ring
  rw [heq]
  have h1 : |(u₁ - u₂) / v₁| ≤ |u₁ - u₂| / d := by
    rw [abs_div, abs_of_pos hv1p]
    exact div_le_div_of_nonneg_left (abs_nonneg _) hd hv₁
  have h2 : |u₂ * (v₂ - v₁) / (v₁ * v₂)| ≤ (B / d ^ 2) * |v₁ - v₂| := by
    rw [abs_div, abs_mul, abs_of_pos (mul_pos hv1p hv2p), abs_sub_comm v₂ v₁]
    have hnum : |u₂| * |v₁ - v₂| ≤ B * |v₁ - v₂| :=
      mul_le_mul_of_nonneg_right hu₂ (abs_nonneg _)
    have hden : d ^ 2 ≤ v₁ * v₂ := by nlinarith
    calc (|u₂| * |v₁ - v₂|) / (v₁ * v₂)
        ≤ (B * |v₁ - v₂|) / (v₁ * v₂) := div_le_div_of_nonneg_right hnum (mul_pos hv1p hv2p).le
      _ ≤ (B * |v₁ - v₂|) / d ^ 2 :=
            div_le_div_of_nonneg_left (mul_nonneg hB (abs_nonneg _)) (sq_pos_of_pos hd) hden
      _ = (B / d ^ 2) * |v₁ - v₂| := by ring
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

/-- Clamped four-dimensional HANDY* ODE vector field on `ℝ × HandyE4`, clamping the food
coordinates to `[0, M]` and the denominator populations in `Z` and `F` to `[δ, M]`. -/
noncomputable def handyField (lam gam eps rho nu kap : ℝ → ℝ)
    (sigma xi1 xi2 M δ : ℝ) (t : ℝ) (x : HandyE4) : HandyE4 :=
  let bE := handyClamp 0 M (x 0)
  let bS := handyClamp 0 M (x 1)
  let c0 := handyClamp 0 M (x 2)
  let e0 := handyClamp 0 M (x 3)
  let cP := handyClamp δ M (x 2)
  let eP := handyClamp δ M (x 3)
  let z := handyZ (rho t) (kap t) bS cP eP
  handyMk4
    (handyQ (gam t) (lam t) bE - nu t * bE * c0)
    (nu t * bE * c0 - handyF sigma (rho t) (kap t) bS cP eP - eps t * bS)
    (handyG xi1 xi2 z * c0)
    (handyG xi1 xi2 (kap t * z) * e0)

/-- Expanded form of `handyField`. -/
lemma handyField_def (lam gam eps rho nu kap : ℝ → ℝ)
    (sigma xi1 xi2 M δ t : ℝ) (x : HandyE4) :
    handyField lam gam eps rho nu kap sigma xi1 xi2 M δ t x =
      handyMk4
        (handyQ (gam t) (lam t) (handyClamp 0 M (x 0)) -
          nu t * handyClamp 0 M (x 0) * handyClamp 0 M (x 2))
        (nu t * handyClamp 0 M (x 0) * handyClamp 0 M (x 2) -
          handyF sigma (rho t) (kap t) (handyClamp 0 M (x 1)) (handyClamp δ M (x 2))
            (handyClamp δ M (x 3)) -
          eps t * handyClamp 0 M (x 1))
        (handyG xi1 xi2 (handyZ (rho t) (kap t) (handyClamp 0 M (x 1))
          (handyClamp δ M (x 2)) (handyClamp δ M (x 3))) * handyClamp 0 M (x 2))
        (handyG xi1 xi2 (kap t * handyZ (rho t) (kap t) (handyClamp 0 M (x 1))
          (handyClamp δ M (x 2)) (handyClamp δ M (x 3))) * handyClamp 0 M (x 3)) := rfl

/-- Zero-th coordinate of `handyField`. -/
lemma handyField_apply_zero (lam gam eps rho nu kap : ℝ → ℝ)
    (sigma xi1 xi2 M δ t : ℝ) (x : HandyE4) :
    handyField lam gam eps rho nu kap sigma xi1 xi2 M δ t x 0 =
      handyQ (gam t) (lam t) (handyClamp 0 M (x 0)) -
        nu t * handyClamp 0 M (x 0) * handyClamp 0 M (x 2) := by
  rw [handyField_def, handyMk4_apply_zero]

/-- First coordinate of `handyField`. -/
lemma handyField_apply_one (lam gam eps rho nu kap : ℝ → ℝ)
    (sigma xi1 xi2 M δ t : ℝ) (x : HandyE4) :
    handyField lam gam eps rho nu kap sigma xi1 xi2 M δ t x 1 =
      nu t * handyClamp 0 M (x 0) * handyClamp 0 M (x 2) -
        handyF sigma (rho t) (kap t) (handyClamp 0 M (x 1)) (handyClamp δ M (x 2))
          (handyClamp δ M (x 3)) -
        eps t * handyClamp 0 M (x 1) := by
  rw [handyField_def, handyMk4_apply_one]

/-- Second coordinate of `handyField`. -/
lemma handyField_apply_two (lam gam eps rho nu kap : ℝ → ℝ)
    (sigma xi1 xi2 M δ t : ℝ) (x : HandyE4) :
    handyField lam gam eps rho nu kap sigma xi1 xi2 M δ t x 2 =
      handyG xi1 xi2 (handyZ (rho t) (kap t) (handyClamp 0 M (x 1))
        (handyClamp δ M (x 2)) (handyClamp δ M (x 3))) * handyClamp 0 M (x 2) := by
  rw [handyField_def, handyMk4_apply_two]

/-- Third coordinate of `handyField`. -/
lemma handyField_apply_three (lam gam eps rho nu kap : ℝ → ℝ)
    (sigma xi1 xi2 M δ t : ℝ) (x : HandyE4) :
    handyField lam gam eps rho nu kap sigma xi1 xi2 M δ t x 3 =
      handyG xi1 xi2 (kap t * handyZ (rho t) (kap t) (handyClamp 0 M (x 1))
        (handyClamp δ M (x 2)) (handyClamp δ M (x 3))) * handyClamp 0 M (x 3) := by
  rw [handyField_def, handyMk4_apply_three]

/-- Continuity of `handyField` on `[0, T] × ℝ⁴` for valid HANDY* parameters and `0 < δ ≤ M`. -/
theorem handyField_continuousOn {lam gam eps rho nu kap : ℝ → ℝ} {sigma xi1 xi2 M δ T : ℝ}
    (hp : IsHandyStarParams lam gam eps rho nu kap sigma xi1 xi2)
    (hδ : 0 < δ) (hδM : δ ≤ M) :
    ContinuousOn (uncurry (handyField lam gam eps rho nu kap sigma xi1 xi2 M δ))
      (Icc 0 T ×ˢ univ) := by
  have hlam : ContinuousOn (fun p : ℝ × HandyE4 ↦ lam p.1) (Icc 0 T ×ˢ univ) :=
    hp.contDiffOn_lam.continuousOn.comp continuous_fst.continuousOn fun p hp' ↦ hp'.1.1
  have hgam : ContinuousOn (fun p : ℝ × HandyE4 ↦ gam p.1) (Icc 0 T ×ˢ univ) :=
    hp.contDiffOn_gam.continuousOn.comp continuous_fst.continuousOn fun p hp' ↦ hp'.1.1
  have heps : ContinuousOn (fun p : ℝ × HandyE4 ↦ eps p.1) (Icc 0 T ×ˢ univ) :=
    hp.contDiffOn_eps.continuousOn.comp continuous_fst.continuousOn fun p hp' ↦ hp'.1.1
  have hrho : ContinuousOn (fun p : ℝ × HandyE4 ↦ rho p.1) (Icc 0 T ×ˢ univ) :=
    hp.contDiffOn_rho.continuousOn.comp continuous_fst.continuousOn fun p hp' ↦ hp'.1.1
  have hnu : ContinuousOn (fun p : ℝ × HandyE4 ↦ nu p.1) (Icc 0 T ×ˢ univ) :=
    hp.contDiffOn_nu.continuousOn.comp continuous_fst.continuousOn fun p hp' ↦ hp'.1.1
  have hkap : ContinuousOn (fun p : ℝ × HandyE4 ↦ kap p.1) (Icc 0 T ×ˢ univ) :=
    hp.contDiffOn_kap.continuousOn.comp continuous_fst.continuousOn fun p hp' ↦ hp'.1.1
  have hx : ∀ i : Fin 4, ContinuousOn (fun p : ℝ × HandyE4 ↦ p.2 i) (Icc 0 T ×ˢ univ) := fun i ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_snd).continuousOn
  have hbE : ContinuousOn (fun p : ℝ × HandyE4 ↦ handyClamp 0 M (p.2 0)) (Icc 0 T ×ˢ univ) :=
    (continuous_handyClamp 0 M).comp_continuousOn (hx 0)
  have hbS : ContinuousOn (fun p : ℝ × HandyE4 ↦ handyClamp 0 M (p.2 1)) (Icc 0 T ×ˢ univ) :=
    (continuous_handyClamp 0 M).comp_continuousOn (hx 1)
  have hc0 : ContinuousOn (fun p : ℝ × HandyE4 ↦ handyClamp 0 M (p.2 2)) (Icc 0 T ×ˢ univ) :=
    (continuous_handyClamp 0 M).comp_continuousOn (hx 2)
  have he0 : ContinuousOn (fun p : ℝ × HandyE4 ↦ handyClamp 0 M (p.2 3)) (Icc 0 T ×ˢ univ) :=
    (continuous_handyClamp 0 M).comp_continuousOn (hx 3)
  have hcP : ContinuousOn (fun p : ℝ × HandyE4 ↦ handyClamp δ M (p.2 2)) (Icc 0 T ×ˢ univ) :=
    (continuous_handyClamp δ M).comp_continuousOn (hx 2)
  have heP : ContinuousOn (fun p : ℝ × HandyE4 ↦ handyClamp δ M (p.2 3)) (Icc 0 T ×ˢ univ) :=
    (continuous_handyClamp δ M).comp_continuousOn (hx 3)
  have hden_pos : ∀ p ∈ (Icc 0 T ×ˢ univ : Set (ℝ × HandyE4)),
      0 < handyClamp δ M (p.2 2) + kap p.1 * handyClamp δ M (p.2 3) := fun p hp' ↦ by
    have hc_ge := (handyClamp_mem hδM (p.2 2)).1
    have he_ge := (handyClamp_mem hδM (p.2 3)).1
    have hk_gt := hp.one_lt_kap hp'.1.1
    nlinarith only [hδ, hc_ge, he_ge, hk_gt]
  have hz : ContinuousOn (fun p : ℝ × HandyE4 ↦
      handyZ (rho p.1) (kap p.1) (handyClamp 0 M (p.2 1)) (handyClamp δ M (p.2 2))
        (handyClamp δ M (p.2 3))) (Icc 0 T ×ˢ univ) := by
    have hnum := hbS.div hrho fun p hp' ↦ (hp.rho_pos hp'.1.1).ne'
    have hden := hcP.add (hkap.mul heP)
    exact (hnum.div hden fun p hp' ↦ (hden_pos p hp').ne').congr fun p _ ↦
      (handyZ_def _ _ _ _ _).symm
  have hc0_comp : ContinuousOn (fun p : ℝ × HandyE4 ↦
      handyQ (gam p.1) (lam p.1) (handyClamp 0 M (p.2 0)) -
        nu p.1 * handyClamp 0 M (p.2 0) * handyClamp 0 M (p.2 2)) (Icc 0 T ×ˢ univ) := by
    have hq : ContinuousOn (fun p : ℝ × HandyE4 ↦
        handyQ (gam p.1) (lam p.1) (handyClamp 0 M (p.2 0))) (Icc 0 T ×ˢ univ) := by
      have hdiv := hbE.div hlam fun p hp' ↦ (hp.lam_pos hp'.1.1).ne'
      exact ((hgam.mul hbE).mul (continuousOn_const.sub hdiv)).congr fun p _ ↦
        (handyQ_def _ _ _).symm
    exact hq.sub ((hnu.mul hbE).mul hc0)
  have hc1_comp : ContinuousOn (fun p : ℝ × HandyE4 ↦
      nu p.1 * handyClamp 0 M (p.2 0) * handyClamp 0 M (p.2 2) -
        handyF sigma (rho p.1) (kap p.1) (handyClamp 0 M (p.2 1)) (handyClamp δ M (p.2 2))
          (handyClamp δ M (p.2 3)) - eps p.1 * handyClamp 0 M (p.2 1)) (Icc 0 T ×ˢ univ) := by
    have hf : ContinuousOn (fun p : ℝ × HandyE4 ↦
        handyF sigma (rho p.1) (kap p.1) (handyClamp 0 M (p.2 1)) (handyClamp δ M (p.2 2))
          (handyClamp δ M (p.2 3))) (Icc 0 T ×ˢ univ) := by
      have h1 := hcP.add (hkap.mul heP)
      have h2 := hbS.div hrho fun p hp' ↦ (hp.rho_pos hp'.1.1).ne'
      exact (continuousOn_const.mul (ContinuousOn.inf h1 h2)).congr fun p _ ↦
        (handyF_def _ _ _ _ _ _).symm
    exact (((hnu.mul hbE).mul hc0).sub hf).sub (heps.mul hbS)
  have hc2_comp : ContinuousOn (fun p : ℝ × HandyE4 ↦
      handyG xi1 xi2 (handyZ (rho p.1) (kap p.1) (handyClamp 0 M (p.2 1))
        (handyClamp δ M (p.2 2)) (handyClamp δ M (p.2 3))) * handyClamp 0 M (p.2 2))
      (Icc 0 T ×ˢ univ) := by
    have hg : ContinuousOn (fun p : ℝ × HandyE4 ↦
        handyG xi1 xi2 (handyZ (rho p.1) (kap p.1) (handyClamp 0 M (p.2 1))
          (handyClamp δ M (p.2 2)) (handyClamp δ M (p.2 3)))) (Icc 0 T ×ˢ univ) :=
      (continuousOn_const.add (continuousOn_const.mul
        (ContinuousOn.inf continuousOn_const hz))).congr fun p _ ↦ (handyG_def _ _ _).symm
    exact hg.mul hc0
  have hc3_comp : ContinuousOn (fun p : ℝ × HandyE4 ↦
      handyG xi1 xi2 (kap p.1 * handyZ (rho p.1) (kap p.1) (handyClamp 0 M (p.2 1))
        (handyClamp δ M (p.2 2)) (handyClamp δ M (p.2 3))) * handyClamp 0 M (p.2 3))
      (Icc 0 T ×ˢ univ) := by
    have hg : ContinuousOn (fun p : ℝ × HandyE4 ↦
        handyG xi1 xi2 (kap p.1 * handyZ (rho p.1) (kap p.1) (handyClamp 0 M (p.2 1))
          (handyClamp δ M (p.2 2)) (handyClamp δ M (p.2 3)))) (Icc 0 T ×ˢ univ) :=
      (continuousOn_const.add (continuousOn_const.mul
        (ContinuousOn.inf continuousOn_const (hkap.mul hz)))).congr
        fun p _ ↦ (handyG_def _ _ _).symm
    exact hg.mul he0
  have heq : uncurry (handyField lam gam eps rho nu kap sigma xi1 xi2 M δ) =
      fun p : ℝ × HandyE4 ↦
        (handyQ (gam p.1) (lam p.1) (handyClamp 0 M (p.2 0)) -
          nu p.1 * handyClamp 0 M (p.2 0) * handyClamp 0 M (p.2 2)) • handyUnit4 0 +
        (nu p.1 * handyClamp 0 M (p.2 0) * handyClamp 0 M (p.2 2) -
          handyF sigma (rho p.1) (kap p.1) (handyClamp 0 M (p.2 1)) (handyClamp δ M (p.2 2))
            (handyClamp δ M (p.2 3)) - eps p.1 * handyClamp 0 M (p.2 1)) • handyUnit4 1 +
        (handyG xi1 xi2 (handyZ (rho p.1) (kap p.1) (handyClamp 0 M (p.2 1))
          (handyClamp δ M (p.2 2)) (handyClamp δ M (p.2 3))) * handyClamp 0 M (p.2 2)) •
          handyUnit4 2 +
        (handyG xi1 xi2 (kap p.1 * handyZ (rho p.1) (kap p.1) (handyClamp 0 M (p.2 1))
          (handyClamp δ M (p.2 2)) (handyClamp δ M (p.2 3))) * handyClamp 0 M (p.2 3)) •
          handyUnit4 3 := rfl
  rw [heq]
  exact (((hc0_comp.smul continuousOn_const).add (hc1_comp.smul continuousOn_const)).add
    (hc2_comp.smul continuousOn_const)).add (hc3_comp.smul continuousOn_const)

/-- Uniform spatial Lipschitz constant for `handyField` on `[0, T]`. -/
theorem handyField_lipschitz {lam gam eps rho nu kap : ℝ → ℝ} {sigma xi1 xi2 M δ T : ℝ}
    (hp : IsHandyStarParams lam gam eps rho nu kap sigma xi1 xi2)
    (hδ : 0 < δ) (hδM : δ ≤ M) :
    ∃ K : ℝ, ∀ t ∈ Icc (0 : ℝ) T, ∀ x y : HandyE4,
      ‖handyField lam gam eps rho nu kap sigma xi1 xi2 M δ t x -
        handyField lam gam eps rho nu kap sigma xi1 xi2 M δ t y‖ ≤ K * ‖x - y‖ := by
  obtain ⟨M_p, hMp⟩ := hp.bounds
  have hMp0 : 0 ≤ M_p := (abs_nonneg (lam 0)).trans (hMp 0 le_rfl).1
  have hM0 : 0 ≤ M := hδ.le.trans hδM
  let lamMin := sInf (lam '' Ici 0)
  let rhoMin := sInf (rho '' Ici 0)
  have hlamMin : 0 < lamMin := hp.inf_lam_pos
  have hrhoMin : 0 < rhoMin := hp.inf_rho_pos
  have hxi_diff : 0 < xi2 - xi1 := sub_pos.mpr (hp.xi1_neg.trans hp.xi2_pos)
  let MG : ℝ := max (-xi1) xi2
  have hMG0 : 0 ≤ MG := (neg_pos.mpr hp.xi1_neg).le.trans (le_max_left _ _)
  let Lq : ℝ := M_p * (1 + 2 * M / lamMin)
  let Lh : ℝ := 2 * M_p * M
  let Lf : ℝ := sigma * (1 + M_p + 1 / rhoMin)
  let Lz : ℝ := (1 / rhoMin) / δ + ((M / rhoMin) / δ ^ 2) * (1 + M_p)
  let L0 : ℝ := Lq + Lh
  let L1 : ℝ := Lh + Lf + M_p
  let L2 : ℝ := MG + M * ((xi2 - xi1) * Lz)
  let L3 : ℝ := MG + M * ((xi2 - xi1) * (M_p * Lz))
  refine ⟨L0 + L1 + L2 + L3, fun t ht x y ↦ ?_⟩
  have ht0 : 0 ≤ t := ht.1
  have hmp := hMp t ht0
  have hlam_ge : lamMin ≤ lam t := hp.inf_lam_le ht0
  have hrho_ge : rhoMin ≤ rho t := hp.inf_rho_le ht0
  have hkap_pos : 0 < kap t := zero_lt_one.trans (hp.one_lt_kap ht0)
  let bEx := handyClamp 0 M (x 0); let bEy := handyClamp 0 M (y 0)
  let bSx := handyClamp 0 M (x 1); let bSy := handyClamp 0 M (y 1)
  let c0x := handyClamp 0 M (x 2); let c0y := handyClamp 0 M (y 2)
  let e0x := handyClamp 0 M (x 3); let e0y := handyClamp 0 M (y 3)
  let cPx := handyClamp δ M (x 2); let cPy := handyClamp δ M (y 2)
  let ePx := handyClamp δ M (x 3); let ePy := handyClamp δ M (y 3)
  have hbEx := handyClamp_mem hM0 (x 0); have hbEy := handyClamp_mem hM0 (y 0)
  have hbSx := handyClamp_mem hM0 (x 1); have hbSy := handyClamp_mem hM0 (y 1)
  have hc0x := handyClamp_mem hM0 (x 2); have hc0y := handyClamp_mem hM0 (y 2)
  have he0x := handyClamp_mem hM0 (x 3); have he0y := handyClamp_mem hM0 (y 3)
  have hcPx := handyClamp_mem hδM (x 2); have hcPy := handyClamp_mem hδM (y 2)
  have hePx := handyClamp_mem hδM (x 3); have hePy := handyClamp_mem hδM (y 3)
  have hbE_lip : |bEx - bEy| ≤ ‖x - y‖ :=
    (abs_handyClamp_sub_le 0 M (x 0) (y 0)).trans (abs_apply_sub_le x y 0)
  have hbS_lip : |bSx - bSy| ≤ ‖x - y‖ :=
    (abs_handyClamp_sub_le 0 M (x 1) (y 1)).trans (abs_apply_sub_le x y 1)
  have hc0_lip : |c0x - c0y| ≤ ‖x - y‖ :=
    (abs_handyClamp_sub_le 0 M (x 2) (y 2)).trans (abs_apply_sub_le x y 2)
  have he0_lip : |e0x - e0y| ≤ ‖x - y‖ :=
    (abs_handyClamp_sub_le 0 M (x 3) (y 3)).trans (abs_apply_sub_le x y 3)
  have hcP_lip : |cPx - cPy| ≤ ‖x - y‖ :=
    (abs_handyClamp_sub_le δ M (x 2) (y 2)).trans (abs_apply_sub_le x y 2)
  have heP_lip : |ePx - ePy| ≤ ‖x - y‖ :=
    (abs_handyClamp_sub_le δ M (x 3) (y 3)).trans (abs_apply_sub_le x y 3)
  have hQ_lip : |handyQ (gam t) (lam t) bEx - handyQ (gam t) (lam t) bEy| ≤ Lq * ‖x - y‖ := by
    rw [handyQ_def, handyQ_def]
    have heq : gam t * bEx * (1 - bEx / lam t) - gam t * bEy * (1 - bEy / lam t) =
        gam t * (1 - (bEx + bEy) / lam t) * (bEx - bEy) := by
      field_simp [(hp.lam_pos ht0).ne']; ring
    rw [heq, abs_mul, abs_mul]
    have hdiv_le : (bEx + bEy) / lam t ≤ 2 * M / lamMin :=
      div_le_div₀ (by linarith) (by linarith) hlamMin hlam_ge
    have hfac : |1 - (bEx + bEy) / lam t| ≤ 1 + 2 * M / lamMin := by
      have hnn : 0 ≤ (bEx + bEy) / lam t := div_nonneg (by linarith) (hp.lam_pos ht0).le
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    calc |gam t| * |1 - (bEx + bEy) / lam t| * |bEx - bEy|
        ≤ M_p * (1 + 2 * M / lamMin) * ‖x - y‖ :=
            mul_le_mul (mul_le_mul hmp.2.1 hfac (abs_nonneg _) hMp0) hbE_lip (abs_nonneg _)
              (mul_nonneg hMp0 (by positivity))
      _ = Lq * ‖x - y‖ := rfl
  have hH_lip : |nu t * bEx * c0x - nu t * bEy * c0y| ≤ Lh * ‖x - y‖ := by
    have heq : nu t * bEx * c0x - nu t * bEy * c0y = nu t * (bEx * c0x - bEy * c0y) := by ring
    rw [heq, abs_mul]
    have hm := abs_mul_sub_mul_le (u₁ := bEx) (u₂ := bEy) (v₁ := c0x) (v₂ := c0y)
      (abs_of_nonneg hbEx.1 ▸ hbEx.2) (abs_of_nonneg hc0y.1 ▸ hc0y.2)
    have hprod : |bEx * c0x - bEy * c0y| ≤ 2 * M * ‖x - y‖ := by
      calc |bEx * c0x - bEy * c0y| ≤ M * |c0x - c0y| + M * |bEx - bEy| := hm
        _ ≤ M * ‖x - y‖ + M * ‖x - y‖ :=
              add_le_add (mul_le_mul_of_nonneg_left hc0_lip hM0)
                (mul_le_mul_of_nonneg_left hbE_lip hM0)
        _ = 2 * M * ‖x - y‖ := by ring
    calc |nu t| * |bEx * c0x - bEy * c0y|
        ≤ M_p * (2 * M * ‖x - y‖) :=
            mul_le_mul hmp.2.2.2.2.1 hprod (abs_nonneg _) hMp0
      _ = Lh * ‖x - y‖ := by dsimp [Lh]; ring
  have hdiv_rho_lip : |bSx / rho t - bSy / rho t| ≤ (1 / rhoMin) * ‖x - y‖ := by
    have heq : bSx / rho t - bSy / rho t = (bSx - bSy) / rho t := by ring
    rw [heq, abs_div, abs_of_pos (hp.rho_pos ht0)]
    calc |bSx - bSy| / rho t ≤ |bSx - bSy| / rhoMin :=
          div_le_div_of_nonneg_left (abs_nonneg _) hrhoMin hrho_ge
      _ ≤ ‖x - y‖ / rhoMin := div_le_div_of_nonneg_right hbS_lip hrhoMin.le
      _ = (1 / rhoMin) * ‖x - y‖ := by ring
  have hden_lip : |(cPx + kap t * ePx) - (cPy + kap t * ePy)| ≤ (1 + M_p) * ‖x - y‖ := by
    have heq : (cPx + kap t * ePx) - (cPy + kap t * ePy) =
        (cPx - cPy) + kap t * (ePx - ePy) := by ring
    rw [heq]
    have h2 : |kap t * (ePx - ePy)| ≤ M_p * ‖x - y‖ := by
      rw [abs_mul]
      exact mul_le_mul hmp.2.2.2.2.2.1 heP_lip (abs_nonneg _) hMp0
    calc |(cPx - cPy) + kap t * (ePx - ePy)|
        ≤ |cPx - cPy| + |kap t * (ePx - ePy)| := abs_add_le _ _
      _ ≤ ‖x - y‖ + M_p * ‖x - y‖ := add_le_add hcP_lip h2
      _ = (1 + M_p) * ‖x - y‖ := by ring
  have hF_lip : |handyF sigma (rho t) (kap t) bSx cPx ePx -
      handyF sigma (rho t) (kap t) bSy cPy ePy| ≤ Lf * ‖x - y‖ := by
    rw [handyF_def, handyF_def, ← mul_sub, abs_mul, abs_of_pos hp.sigma_pos]
    have hm := (abs_min_sub_min_le (cPx + kap t * ePx) (bSx / rho t)
      (cPy + kap t * ePy) (bSy / rho t)).trans (add_le_add hden_lip hdiv_rho_lip)
    calc sigma * |min (cPx + kap t * ePx) (bSx / rho t) -
            min (cPy + kap t * ePy) (bSy / rho t)|
        ≤ sigma * ((1 + M_p) * ‖x - y‖ + (1 / rhoMin) * ‖x - y‖) :=
            mul_le_mul_of_nonneg_left hm hp.sigma_pos.le
      _ = Lf * ‖x - y‖ := by dsimp [Lf]; ring
  have heps_lip : |eps t * bSx - eps t * bSy| ≤ M_p * ‖x - y‖ := by
    rw [← mul_sub, abs_mul]
    exact mul_le_mul hmp.2.2.1 hbS_lip (abs_nonneg _) hMp0
  let zx := handyZ (rho t) (kap t) bSx cPx ePx
  let zy := handyZ (rho t) (kap t) bSy cPy ePy
  have hzx_nn : 0 ≤ zx := by
    dsimp [zx]; rw [handyZ_def]
    exact div_nonneg (div_nonneg hbSx.1 (hp.rho_pos ht0).le)
      (by linarith only [hδ, hcPx.1, mul_nonneg hkap_pos.le (hδ.le.trans hePx.1)])
  have hzy_nn : 0 ≤ zy := by
    dsimp [zy]; rw [handyZ_def]
    exact div_nonneg (div_nonneg hbSy.1 (hp.rho_pos ht0).le)
      (by linarith only [hδ, hcPy.1, mul_nonneg hkap_pos.le (hδ.le.trans hePy.1)])
  have hZ_lip : |zx - zy| ≤ Lz * ‖x - y‖ := by
    dsimp [zx, zy]
    rw [handyZ_def, handyZ_def]
    have hub : |bSy / rho t| ≤ M / rhoMin := by
      rw [abs_of_nonneg (div_nonneg hbSy.1 (hp.rho_pos ht0).le)]
      exact div_le_div₀ hM0 hbSy.2 hrhoMin hrho_ge
    have hdv1 : δ ≤ cPx + kap t * ePx := by
      linarith only [hcPx.1, mul_nonneg hkap_pos.le (hδ.le.trans hePx.1)]
    have hdv2 : δ ≤ cPy + kap t * ePy := by
      linarith only [hcPy.1, mul_nonneg hkap_pos.le (hδ.le.trans hePy.1)]
    have hdiv := abs_div_sub_div_le hδ hub hdv1 hdv2 (u₁ := bSx / rho t)
    calc |(bSx / rho t) / (cPx + kap t * ePx) - (bSy / rho t) / (cPy + kap t * ePy)|
        ≤ |bSx / rho t - bSy / rho t| / δ +
            (M / rhoMin / δ ^ 2) * |(cPx + kap t * ePx) - (cPy + kap t * ePy)| := hdiv
      _ ≤ ((1 / rhoMin) * ‖x - y‖) / δ + (M / rhoMin / δ ^ 2) * ((1 + M_p) * ‖x - y‖) :=
            add_le_add (div_le_div_of_nonneg_right hdiv_rho_lip hδ.le)
              (mul_le_mul_of_nonneg_left hden_lip (by positivity))
      _ = Lz * ‖x - y‖ := by dsimp [Lz]; ring
  have hG_bd : ∀ z : ℝ, 0 ≤ z → |handyG xi1 xi2 z| ≤ MG := fun z hz ↦ by
    rw [handyG_def]
    have hmin0 : 0 ≤ min 1 z := le_min zero_le_one hz
    have hmin1 : min 1 z ≤ 1 := min_le_left 1 z
    have h1 : xi1 ≤ xi1 + (xi2 - xi1) * min 1 z := by
      linarith only [mul_nonneg hxi_diff.le hmin0]
    have h2 : xi1 + (xi2 - xi1) * min 1 z ≤ xi2 := by nlinarith only [hxi_diff, hmin1]
    exact abs_le.mpr ⟨by linarith only [h1, le_max_left (-xi1) xi2],
      by linarith only [h2, le_max_right (-xi1) xi2]⟩
  have hG_lip : ∀ u v : ℝ,
      |handyG xi1 xi2 u - handyG xi1 xi2 v| ≤ (xi2 - xi1) * |u - v| := by
    intro u v
    rw [handyG_def, handyG_def]
    have heq : (xi1 + (xi2 - xi1) * min 1 u) - (xi1 + (xi2 - xi1) * min 1 v) =
        (xi2 - xi1) * (min 1 u - min 1 v) := by ring
    rw [heq, abs_mul, abs_of_pos hxi_diff]
    have hm := abs_min_sub_min_le 1 u 1 v
    rw [sub_self, abs_zero, zero_add] at hm
    exact mul_le_mul_of_nonneg_left hm hxi_diff.le
  have h2_lip : |handyG xi1 xi2 zx * c0x - handyG xi1 xi2 zy * c0y| ≤ L2 * ‖x - y‖ := by
    have hm := abs_mul_sub_mul_le (u₁ := handyG xi1 xi2 zx) (u₂ := handyG xi1 xi2 zy)
      (v₁ := c0x) (v₂ := c0y) (hG_bd zx hzx_nn) (abs_of_nonneg hc0y.1 ▸ hc0y.2)
    have hgz := (hG_lip zx zy).trans (mul_le_mul_of_nonneg_left hZ_lip hxi_diff.le)
    calc |handyG xi1 xi2 zx * c0x - handyG xi1 xi2 zy * c0y|
        ≤ MG * |c0x - c0y| + M * |handyG xi1 xi2 zx - handyG xi1 xi2 zy| := hm
      _ ≤ MG * ‖x - y‖ + M * ((xi2 - xi1) * (Lz * ‖x - y‖)) :=
            add_le_add (mul_le_mul_of_nonneg_left hc0_lip hMG0)
              (mul_le_mul_of_nonneg_left hgz hM0)
      _ = L2 * ‖x - y‖ := by dsimp [L2]; ring
  have h3_lip : |handyG xi1 xi2 (kap t * zx) * e0x -
      handyG xi1 xi2 (kap t * zy) * e0y| ≤ L3 * ‖x - y‖ := by
    have hkz_nn : 0 ≤ kap t * zx := mul_nonneg hkap_pos.le hzx_nn
    have hm := abs_mul_sub_mul_le (u₁ := handyG xi1 xi2 (kap t * zx))
      (u₂ := handyG xi1 xi2 (kap t * zy)) (v₁ := e0x) (v₂ := e0y)
      (hG_bd (kap t * zx) hkz_nn) (abs_of_nonneg he0y.1 ▸ he0y.2)
    have hkz_lip : |kap t * zx - kap t * zy| ≤ M_p * Lz * ‖x - y‖ := by
      rw [← mul_sub, abs_mul]
      calc |kap t| * |zx - zy| ≤ M_p * (Lz * ‖x - y‖) :=
            mul_le_mul hmp.2.2.2.2.2.1 hZ_lip (abs_nonneg _) hMp0
        _ = M_p * Lz * ‖x - y‖ := by ring
    have hgz := (hG_lip (kap t * zx) (kap t * zy)).trans
      (mul_le_mul_of_nonneg_left hkz_lip hxi_diff.le)
    calc |handyG xi1 xi2 (kap t * zx) * e0x - handyG xi1 xi2 (kap t * zy) * e0y|
        ≤ MG * |e0x - e0y| +
            M * |handyG xi1 xi2 (kap t * zx) - handyG xi1 xi2 (kap t * zy)| := hm
      _ ≤ MG * ‖x - y‖ + M * ((xi2 - xi1) * (M_p * Lz * ‖x - y‖)) :=
            add_le_add (mul_le_mul_of_nonneg_left he0_lip hMG0)
              (mul_le_mul_of_nonneg_left hgz hM0)
      _ = L3 * ‖x - y‖ := by dsimp [L3]; ring
  have h0_lip : |(handyQ (gam t) (lam t) bEx - nu t * bEx * c0x) -
      (handyQ (gam t) (lam t) bEy - nu t * bEy * c0y)| ≤ L0 * ‖x - y‖ := by
    have heq : (handyQ (gam t) (lam t) bEx - nu t * bEx * c0x) -
        (handyQ (gam t) (lam t) bEy - nu t * bEy * c0y) =
        (handyQ (gam t) (lam t) bEx - handyQ (gam t) (lam t) bEy) -
          (nu t * bEx * c0x - nu t * bEy * c0y) := by ring
    rw [heq]
    calc |(handyQ (gam t) (lam t) bEx - handyQ (gam t) (lam t) bEy) -
            (nu t * bEx * c0x - nu t * bEy * c0y)|
        ≤ |handyQ (gam t) (lam t) bEx - handyQ (gam t) (lam t) bEy| +
            |nu t * bEx * c0x - nu t * bEy * c0y| := abs_sub _ _
      _ ≤ Lq * ‖x - y‖ + Lh * ‖x - y‖ := add_le_add hQ_lip hH_lip
      _ = L0 * ‖x - y‖ := by dsimp [L0]; ring
  have h1_lip : |(nu t * bEx * c0x - handyF sigma (rho t) (kap t) bSx cPx ePx - eps t * bSx) -
      (nu t * bEy * c0y - handyF sigma (rho t) (kap t) bSy cPy ePy - eps t * bSy)| ≤
      L1 * ‖x - y‖ := by
    have heq : (nu t * bEx * c0x - handyF sigma (rho t) (kap t) bSx cPx ePx - eps t * bSx) -
        (nu t * bEy * c0y - handyF sigma (rho t) (kap t) bSy cPy ePy - eps t * bSy) =
        ((nu t * bEx * c0x - nu t * bEy * c0y) -
          (handyF sigma (rho t) (kap t) bSx cPx ePx -
            handyF sigma (rho t) (kap t) bSy cPy ePy)) -
          (eps t * bSx - eps t * bSy) := by ring
    rw [heq]
    calc _ ≤ |(nu t * bEx * c0x - nu t * bEy * c0y) -
              (handyF sigma (rho t) (kap t) bSx cPx ePx -
                handyF sigma (rho t) (kap t) bSy cPy ePy)| +
              |eps t * bSx - eps t * bSy| := abs_sub _ _
      _ ≤ (|nu t * bEx * c0x - nu t * bEy * c0y| +
            |handyF sigma (rho t) (kap t) bSx cPx ePx -
              handyF sigma (rho t) (kap t) bSy cPy ePy|) +
            |eps t * bSx - eps t * bSy| := add_le_add (abs_sub _ _) le_rfl
      _ ≤ (Lh * ‖x - y‖ + Lf * ‖x - y‖) + M_p * ‖x - y‖ :=
            add_le_add (add_le_add hH_lip hF_lip) heps_lip
      _ = L1 * ‖x - y‖ := by dsimp [L1]; ring
  exact (norm_handyMk4_sub_le _ _ _ _ _ _ _ _).trans (by
    calc _ ≤ L0 * ‖x - y‖ + L1 * ‖x - y‖ + L2 * ‖x - y‖ + L3 * ‖x - y‖ :=
          add_le_add (add_le_add (add_le_add h0_lip h1_lip) h2_lip) h3_lip
      _ = (L0 + L1 + L2 + L3) * ‖x - y‖ := by ring)

end HandyField

end Papers.arxiv_1908_02870
