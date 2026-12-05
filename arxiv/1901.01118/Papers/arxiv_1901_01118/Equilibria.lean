module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Claudio Arancibia-Ibarra, "The Basins of Attraction in a Modified May-Holling-Tanner Predator-Prey
Model with Allee Effect", arXiv:1901.01118v1 (submitted 2018-12-28, 2019),
https://arxiv.org/abs/1901.01118. Original paper copyright (c) 2019 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_1901_01118.Model

/-!
# Equilibrium Points and Parameter-Space Classification

Characterization of boundary and positive interior equilibrium points of the nondimensionalized
modified May–Holling–Tanner system across strong and weak Allee effect parameter regimes
(`arXiv:1901.01118v1`, Section 2 and Subsection 2.1).

## Main declarations

* `Papers.arxiv_1901_01118.eqOrigin`, `Papers.arxiv_1901_01118.eqCarrying`,
  `Papers.arxiv_1901_01118.eqAllee`, `Papers.arxiv_1901_01118.eqPredatorOnly`: boundary
  equilibria `(0, 0)`, `(1, 0)`, `(M, 0)`, `(0, C)`.
* `Papers.arxiv_1901_01118.eqOne`, `Papers.arxiv_1901_01118.eqTwo`,
  `Papers.arxiv_1901_01118.eqDouble`, `Papers.arxiv_1901_01118.eqThree`,
  `Papers.arxiv_1901_01118.eqFour`: interior equilibria `P₁`, `P₂`, `(E, E + C)`, `P₃`, `P₄`.
* `Papers.arxiv_1901_01118.mhtField_eq_zero_iff_of_add_C_ne_zero`,
  `Papers.arxiv_1901_01118.isPositiveEquilibrium_iff`: complete characterizations of equilibria
  and positive first-quadrant equilibria.
* `Papers.arxiv_1901_01118.positiveEquilibria_strong_no_eq_of_disc_neg`,
  `Papers.arxiv_1901_01118.positiveEquilibria_strong_two_of_disc_pos`,
  `Papers.arxiv_1901_01118.positiveEquilibria_strong_one_of_disc_zero`,
  `Papers.arxiv_1901_01118.positiveEquilibria_strong_no_eq_of_nonpos`,
  `Papers.arxiv_1901_01118.positiveEquilibria_weak_no_eq_of_disc_neg`,
  `Papers.arxiv_1901_01118.positiveEquilibria_weak_two_of_disc_pos`,
  `Papers.arxiv_1901_01118.positiveEquilibria_weak_one_of_disc_zero`,
  `Papers.arxiv_1901_01118.positiveEquilibria_weak_one_P2`,
  `Papers.arxiv_1901_01118.positiveEquilibria_weak_one_P3`,
  `Papers.arxiv_1901_01118.positiveEquilibria_weak_one_P4`,
  `Papers.arxiv_1901_01118.positiveEquilibria_weak_no_eq_of_nonpos`: full classification of
  positive equilibria across all strong and weak Allee regimes.

## Source correspondence

* `MHT1_A_F_preprint.tex` (Section 2 "The Model", Subsection 2.1
  "Number of positive equilibrium points"):
  - Boundary and interior equilibrium points: `eqOrigin`, `eqCarrying`, `eqAllee`,
    `eqPredatorOnly`, `eqOne`, `eqTwo`, `eqDouble`, `eqThree`, `eqFour`.
  - Strong Allee effect (1.(a)(i)–(iii), 1.(b)): `positiveEquilibria_strong_*`.
  - Weak Allee effect (2.(a)(i)–(iii), 2.(b)–(e)): `positiveEquilibria_weak_*`.
-/

@[expose] public section

open Filter Matrix Set Topology

namespace Papers.arxiv_1901_01118

/-! ### 1. Boundary and Interior Equilibrium Points -/

/-- Origin equilibrium `(0, 0)`. -/
def eqOrigin : ℝ × ℝ := (0, 0)

/-- Prey carrying-capacity equilibrium `(1, 0)`. -/
def eqCarrying : ℝ × ℝ := (1, 0)

/-- Allee-threshold boundary equilibrium `(M, 0)`. -/
def eqAllee (p : Params) : ℝ × ℝ := (p.M, 0)

/-- Prey-extinction equilibrium `(0, C)` sustained by alternative predator food. -/
def eqPredatorOnly (p : Params) : ℝ × ℝ := (0, p.C)

theorem eqPredatorOnly_def (p : Params) : eqPredatorOnly p = (0, p.C) := rfl

/-- First positive equilibrium `P₁ = (u₁, u₁ + C)`. -/
noncomputable def eqOne (p : Params) : ℝ × ℝ := (rootOne p, rootOne p + p.C)

theorem eqOne_def (p : Params) : eqOne p = (rootOne p, rootOne p + p.C) := rfl

/-- Second positive equilibrium `P₂ = (u₂, u₂ + C)`. -/
noncomputable def eqTwo (p : Params) : ℝ × ℝ := (rootTwo p, rootTwo p + p.C)

theorem eqTwo_def (p : Params) : eqTwo p = (rootTwo p, rootTwo p + p.C) := rfl

/-- Coalescent double equilibrium `(E, E + C)` when `Δ = 0`. -/
noncomputable def eqDouble (p : Params) : ℝ × ℝ := (midRoot p, midRoot p + p.C)

/-- Unique positive equilibrium `P₃ = (u₃, u₃ + C)` with `u₃ = 1 + M - Q` when `M + C Q = 0`. -/
def eqThree (p : Params) : ℝ × ℝ := (1 + p.M - p.Q, 1 + p.M - p.Q + p.C)

theorem eqThree_def (p : Params) : eqThree p = (1 + p.M - p.Q, 1 + p.M - p.Q + p.C) := rfl

/-- Unique positive equilibrium `P₄ = (u₄, u₄ + C)` with `u₄ = √(-(M + C Q))` when
`1 + M - Q = 0` and `M + C Q < 0`. -/
noncomputable def eqFour (p : Params) : ℝ × ℝ :=
  (Real.sqrt (-(p.M + p.C * p.Q)), Real.sqrt (-(p.M + p.C * p.Q)) + p.C)

theorem eqFour_def (p : Params) :
    eqFour p = (Real.sqrt (-(p.M + p.C * p.Q)), Real.sqrt (-(p.M + p.C * p.Q)) + p.C) := rfl

theorem mhtField_eqOrigin (p : Params) : mhtField p eqOrigin = 0 := by
  ext <;> simp [eqOrigin, mhtField_def]

theorem mhtField_eqCarrying (p : Params) : mhtField p eqCarrying = 0 := by
  ext <;> simp [eqCarrying, mhtField_def]

theorem mhtField_eqAllee (p : Params) : mhtField p (eqAllee p) = 0 := by
  ext <;> simp [eqAllee, mhtField_def]

theorem mhtField_eqPredatorOnly (p : Params) : mhtField p (eqPredatorOnly p) = 0 := by
  ext <;> simp [eqPredatorOnly, mhtField_def]

/-- Characterization of all equilibria `(u, v)` with `u + C ≠ 0`. -/
theorem mhtField_eq_zero_iff_of_add_C_ne_zero (p : Params) {u v : ℝ} (huc : u + p.C ≠ 0) :
    mhtField p (u, v) = 0 ↔
      (u, v) = eqOrigin ∨ (u, v) = eqCarrying ∨ (u, v) = eqAllee p ∨
        (u, v) = eqPredatorOnly p ∨ (v = u + p.C ∧ nullclinePoly p u = 0) := by
  have hS : p.S ≠ 0 := p.S_pos.ne'
  have hQ : p.Q ≠ 0 := p.Q_pos.ne'
  simp only [Prod.ext_iff, mhtField_fst, mhtField_snd, Prod.fst_zero, Prod.snd_zero,
    eqOrigin, eqCarrying, eqAllee, eqPredatorOnly]
  rw [div_mul_eq_mul_div, div_eq_zero_iff, or_iff_left huc]
  constructor
  · rintro ⟨hu, hv⟩
    rcases mul_eq_zero.mp hv with hSv | huvc
    · have hv0 : v = 0 := (mul_eq_zero.mp hSv).resolve_left hS
      rw [hv0, mul_zero, sub_zero] at hu
      rcases mul_eq_zero.mp hu with hu0 | hquad
      · exact Or.inl ⟨hu0, hv0⟩
      · rcases mul_eq_zero.mp hquad with h1u | huM
        · exact Or.inr (Or.inl ⟨by linarith, hv0⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨by linarith, hv0⟩))
    · have hvu : v = u + p.C := by linarith
      rcases mul_eq_zero.mp hu with hu0 | hR
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hu0, by linarith⟩)))
      · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨hvu, ?_⟩)))
        rw [hvu] at hR
        simp only [nullclinePoly_def]
        linear_combination -hR
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, hpoly⟩)
    · simp
    · simp
    · simp
    · simp
    · refine ⟨mul_eq_zero_of_right u ?_, by ring⟩
      simp only [nullclinePoly_def] at hpoly
      linear_combination -hpoly

/-- A point `(u, v)` in the open first quadrant (`0 < u ∧ 0 < v`) is an equilibrium of
`\eqref{hta2}` if and only if `v = u + C` and `d(u) = 0`. -/
theorem isPositiveEquilibrium_iff (p : Params) {u v : ℝ} :
    ((u, v) ∈ openFirstQuad ∧ mhtField p (u, v) = 0) ↔
      0 < u ∧ v = u + p.C ∧ nullclinePoly p u = 0 := by
  constructor
  · rintro ⟨⟨hu, hv⟩, heq⟩
    have huc : u + p.C ≠ 0 := (add_pos hu p.C_pos).ne'
    rcases (mhtField_eq_zero_iff_of_add_C_ne_zero p huc).mp heq with
      h | h | h | h | ⟨hvu, hpoly⟩
    · simp [eqOrigin] at h; linarith
    · simp [eqCarrying] at h; linarith
    · simp [eqAllee] at h; linarith
    · simp [eqPredatorOnly] at h; linarith
    · exact ⟨hu, hvu, hpoly⟩
  · rintro ⟨hu, rfl, hpoly⟩
    have huc : u + p.C ≠ 0 := (add_pos hu p.C_pos).ne'
    exact ⟨⟨hu, add_pos hu p.C_pos⟩,
      (mhtField_eq_zero_iff_of_add_C_ne_zero p huc).mpr
        (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hpoly⟩))))⟩

theorem eqOne_isPositiveEquilibrium {p : Params} (hΔ : 0 ≤ discriminant p) (hu₁ : 0 < rootOne p) :
    eqOne p ∈ openFirstQuad ∧ mhtField p (eqOne p) = 0 :=
  (isPositiveEquilibrium_iff p).mpr ⟨hu₁, rfl, by
    rw [nullclinePoly_eq_factored hΔ]; simp⟩

theorem eqTwo_isPositiveEquilibrium {p : Params} (hΔ : 0 ≤ discriminant p) (hu₂ : 0 < rootTwo p) :
    eqTwo p ∈ openFirstQuad ∧ mhtField p (eqTwo p) = 0 :=
  (isPositiveEquilibrium_iff p).mpr ⟨hu₂, rfl, by
    rw [nullclinePoly_eq_factored hΔ]; simp⟩

theorem eqDouble_isPositiveEquilibrium {p : Params} (hΔ : discriminant p = 0)
    (hE : 0 < midRoot p) :
    eqDouble p ∈ openFirstQuad ∧ mhtField p (eqDouble p) = 0 :=
  (isPositiveEquilibrium_iff p).mpr ⟨hE, rfl, by
    rw [nullclinePoly_midRoot, hΔ]; ring⟩

/-! ### 2. Classification of Positive Equilibria (Subsection 2.1) -/

/-- **Subsection 2.1, Case 1.(a)(i) and 2.(a)(i)**: when `Δ < 0`, system `\eqref{hta2}` has no
equilibrium points in the open first quadrant. -/
theorem no_positiveEquilibrium_of_disc_neg {p : Params} (hΔ : discriminant p < 0)
    {z : ℝ × ℝ} (hz : z ∈ openFirstQuad) : mhtField p z ≠ 0 := by
  intro heq
  obtain ⟨_, _, hpoly⟩ := (isPositiveEquilibrium_iff p).mp ⟨hz, heq⟩
  have hmin : nullclinePoly p (midRoot p) ≤ nullclinePoly p z.1 := by
    simp only [nullclinePoly_def, midRoot_def]; nlinarith [sq_nonneg (z.1 - (1 + p.M - p.Q) / 2)]
  rw [hpoly, nullclinePoly_midRoot] at hmin
  linarith

/-- **Subsection 2.1, Cases 1.(a)(ii) and 2.(a)(ii)**: when `1 + M - Q > 0`, `M + C Q > 0`, and
`Δ > 0`, system `\eqref{hta2}` has exactly two equilibrium points `P₁, P₂` in the open first
quadrant with `0 < u₁ < u₂ < 1`. -/
theorem positiveEquilibria_two_of_disc_pos {p : Params}
    (hsum : 0 < 1 + p.M - p.Q) (hprod : 0 < p.M + p.C * p.Q) (hΔ : 0 < discriminant p) :
    0 < rootOne p ∧ rootOne p < rootTwo p ∧ rootTwo p < 1 ∧
      ∀ z : ℝ × ℝ, (z ∈ openFirstQuad ∧ mhtField p z = 0) ↔ z = eqOne p ∨ z = eqTwo p := by
  have hsqrt : 0 < Real.sqrt (discriminant p) := Real.sqrt_pos.mpr hΔ
  have h12 : rootOne p < rootTwo p := by simp only [rootOne_def, rootTwo_def]; linarith
  have hprod_eq : rootOne p * rootTwo p = p.M + p.C * p.Q := rootOne_mul_rootTwo hΔ.le
  have hsum_eq : rootOne p + rootTwo p = 1 + p.M - p.Q := rootOne_add_rootTwo p
  have hu₁ : 0 < rootOne p := by
    by_contra hle
    push Not at hle
    have hu₂ : 0 < rootTwo p := by linarith
    nlinarith
  have hu₂_lt : rootTwo p < 1 := rootTwo_lt_one hΔ.le
  refine ⟨hu₁, h12, hu₂_lt, fun z ↦ ?_⟩
  rw [isPositiveEquilibrium_iff, nullclinePoly_eq_zero_iff hΔ.le]
  constructor
  · rintro ⟨_, hvu, hu | hu⟩
    · left; ext <;> simp [eqOne, hu, hvu]
    · right; ext <;> simp [eqTwo, hu, hvu]
  · rintro (rfl | rfl)
    · exact ⟨hu₁, rfl, Or.inl rfl⟩
    · exact ⟨hu₁.trans h12, rfl, Or.inr rfl⟩

/-- **Subsection 2.1, Cases 1.(a)(iii) and 2.(a)(iii)**: when `1 + M - Q > 0` and `Δ = 0`,
system `\eqref{hta2}` has a unique equilibrium point `(E, E + C)` of order two in the open first
quadrant with `0 < E < 1`. -/
theorem positiveEquilibria_one_of_disc_zero {p : Params}
    (hsum : 0 < 1 + p.M - p.Q) (hΔ : discriminant p = 0) :
    0 < midRoot p ∧ midRoot p < 1 ∧
      ∀ z : ℝ × ℝ, (z ∈ openFirstQuad ∧ mhtField p z = 0) ↔ z = eqDouble p := by
  have hE : 0 < midRoot p := by simp only [midRoot_def]; linarith
  have hE_lt : midRoot p < 1 := midRoot_lt_one p
  have h1 : rootOne p = midRoot p := by simp [rootOne_def, midRoot_def, hΔ]
  have h2 : rootTwo p = midRoot p := by simp [rootTwo_def, midRoot_def, hΔ]
  refine ⟨hE, hE_lt, fun z ↦ ?_⟩
  rw [isPositiveEquilibrium_iff, nullclinePoly_eq_zero_iff hΔ.ge, h1, h2, or_self]
  constructor
  · rintro ⟨_, hvu, hzu⟩; ext <;> simp [eqDouble, hzu, hvu]
  · rintro rfl; exact ⟨hE, rfl, rfl⟩

/-- **Subsection 2.1, Cases 1.(b) and 2.(e)**: when `1 + M - Q ≤ 0` and `M + C Q ≥ 0` (in
particular, for strong Allee `M > 0` whenever `1 + M - Q ≤ 0`), system `\eqref{hta2}` has no
equilibrium points in the open first quadrant. -/
theorem no_positiveEquilibrium_of_sum_nonpos_prod_nonneg {p : Params}
    (hsum : 1 + p.M - p.Q ≤ 0) (hprod : 0 ≤ p.M + p.C * p.Q)
    {z : ℝ × ℝ} (hz : z ∈ openFirstQuad) : mhtField p z ≠ 0 := by
  intro heq
  obtain ⟨hu, _, hpoly⟩ := (isPositiveEquilibrium_iff p).mp ⟨hz, heq⟩
  simp only [nullclinePoly_def] at hpoly
  have h1 : 0 < z.1 ^ 2 := sq_pos_of_pos hu
  have h2 : 0 ≤ -(1 + p.M - p.Q) * z.1 := mul_nonneg (by linarith) hu.le
  linarith

/-- **Subsection 2.1, Case 2.(b)**: in the weak Allee regime with `M + C Q < 0` (covering both
`1 + M - Q > 0` and `1 + M - Q < 0`), `Δ > 0` and `u₁ < 0 < u₂ < 1`, so `P₂` is the unique
equilibrium point in the open first quadrant. -/
theorem positiveEquilibria_weak_one_P2 {p : Params} (hprod : p.M + p.C * p.Q < 0) :
    0 < discriminant p ∧ rootOne p < 0 ∧ 0 < rootTwo p ∧ rootTwo p < 1 ∧
      ∀ z : ℝ × ℝ, (z ∈ openFirstQuad ∧ mhtField p z = 0) ↔ z = eqTwo p := by
  have hΔ : 0 < discriminant p := by
    simp only [discriminant_def]; nlinarith [sq_nonneg (1 + p.M - p.Q)]
  have hprod_eq : rootOne p * rootTwo p = p.M + p.C * p.Q := rootOne_mul_rootTwo hΔ.le
  have h12 : rootOne p < rootTwo p := by
    simp only [rootOne_def, rootTwo_def]; linarith [Real.sqrt_pos.mpr hΔ]
  have hu₁ : rootOne p < 0 := by
    by_contra hge
    push Not at hge
    have hu₂ : 0 < rootTwo p := by linarith
    nlinarith
  have hu₂ : 0 < rootTwo p := by
    by_contra hle
    push Not at hle
    nlinarith
  have hu₂_lt : rootTwo p < 1 := rootTwo_lt_one hΔ.le
  refine ⟨hΔ, hu₁, hu₂, hu₂_lt, fun z ↦ ?_⟩
  rw [isPositiveEquilibrium_iff, nullclinePoly_eq_zero_iff hΔ.le]
  constructor
  · rintro ⟨hzu, hvu, hu | hu⟩
    · linarith
    · ext <;> simp [eqTwo, hu, hvu]
  · rintro rfl
    exact ⟨hu₂, rfl, Or.inr rfl⟩

/-- **Subsection 2.1, Case 2.(c)**: in the weak Allee regime with `1 + M - Q > 0` and
`M + C Q = 0`, `Δ = (1 + M - Q)²`, `u₁ = 0`, and `u₂ = u₃ = 1 + M - Q > 0`, so `P₃` is the
unique equilibrium point in the open first quadrant. -/
theorem positiveEquilibria_weak_one_P3 {p : Params}
    (hsum : 0 < 1 + p.M - p.Q) (hprod : p.M + p.C * p.Q = 0) :
    discriminant p = (1 + p.M - p.Q) ^ 2 ∧
      rootOne p = 0 ∧ rootTwo p = 1 + p.M - p.Q ∧ eqTwo p = eqThree p ∧
      ∀ z : ℝ × ℝ, (z ∈ openFirstQuad ∧ mhtField p z = 0) ↔ z = eqThree p := by
  have hΔ : discriminant p = (1 + p.M - p.Q) ^ 2 := by
    simp only [discriminant_def, hprod]; ring
  have hsqrt : Real.sqrt (discriminant p) = 1 + p.M - p.Q := by
    rw [hΔ, Real.sqrt_sq hsum.le]
  have hu₁ : rootOne p = 0 := by simp [rootOne_def, hsqrt]
  have hu₂ : rootTwo p = 1 + p.M - p.Q := by simp [rootTwo_def, hsqrt]
  have heq23 : eqTwo p = eqThree p := by simp [eqTwo, eqThree, hu₂]
  refine ⟨hΔ, hu₁, hu₂, heq23, fun z ↦ ?_⟩
  rw [isPositiveEquilibrium_iff, nullclinePoly_eq_zero_iff (by rw [hΔ]; positivity), hu₁, hu₂]
  constructor
  · rintro ⟨hzu, hvu, hu | hu⟩
    · linarith
    · ext <;> simp [eqThree, hu, hvu]
  · rintro rfl
    exact ⟨hsum, rfl, Or.inr rfl⟩

/-- **Subsection 2.1, Case 2.(d)**: in the weak Allee regime with `1 + M - Q = 0` and
`M + C Q < 0`, `Δ = -4(M + C Q) > 0`, `u₁ = -√(-(M + C Q)) < 0`, and
`u₂ = u₄ = √(-(M + C Q)) > 0`, so `P₄` is the unique equilibrium point in the open first
quadrant. -/
theorem positiveEquilibria_weak_one_P4 {p : Params}
    (hsum : 1 + p.M - p.Q = 0) (hprod : p.M + p.C * p.Q < 0) :
    discriminant p = -4 * (p.M + p.C * p.Q) ∧
      rootOne p = -Real.sqrt (-(p.M + p.C * p.Q)) ∧
      rootTwo p = Real.sqrt (-(p.M + p.C * p.Q)) ∧ eqTwo p = eqFour p ∧
      ∀ z : ℝ × ℝ, (z ∈ openFirstQuad ∧ mhtField p z = 0) ↔ z = eqFour p := by
  have hΔ : discriminant p = -4 * (p.M + p.C * p.Q) := by
    simp only [discriminant_def, hsum]; ring
  have hsqrt : Real.sqrt (discriminant p) = 2 * Real.sqrt (-(p.M + p.C * p.Q)) := by
    rw [hΔ, show -4 * (p.M + p.C * p.Q) = 2 ^ 2 * -(p.M + p.C * p.Q) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  have hu₁ : rootOne p = -Real.sqrt (-(p.M + p.C * p.Q)) := by
    simp only [rootOne_def, hsum, hsqrt]; ring
  have hu₂ : rootTwo p = Real.sqrt (-(p.M + p.C * p.Q)) := by
    simp only [rootTwo_def, hsum, hsqrt]; ring
  have heq24 : eqTwo p = eqFour p := by simp [eqTwo, eqFour, hu₂]
  have hu₄_pos : 0 < Real.sqrt (-(p.M + p.C * p.Q)) := Real.sqrt_pos.mpr (by linarith)
  refine ⟨hΔ, hu₁, hu₂, heq24, fun z ↦ ?_⟩
  rw [isPositiveEquilibrium_iff, nullclinePoly_eq_zero_iff (by rw [hΔ]; linarith), hu₁, hu₂]
  constructor
  · rintro ⟨hzu, hvu, hu | hu⟩
    · linarith
    · ext <;> simp [eqFour, hu, hvu]
  · rintro rfl
    exact ⟨hu₄_pos, rfl, Or.inr rfl⟩

end Papers.arxiv_1901_01118
