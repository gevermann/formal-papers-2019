module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Skutin, "Cosmology of Plane
   Geometry", arXiv:1908.05084 (v2), https://arxiv.org/abs/1908.05084. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Geometry.Euclidean.Projection
public import Papers.arxiv_1908_05084.EquilateralNapoleon

/-!
# Subtriangle Second Fermat Points and Undeformed Regular Hexagon (Example 2)

This module formalizes Section 2.3 (**Example 2**: in the undeformed equilateral case
$(A, F_c, B, F_a, C, F_b)$ forms a regular hexagon whose circumcircle is shared with $ABC$, and
in general the second Fermat point $F_2$ of $ABC$ lies on the circumcircle of the second Fermat
points $F_a, F_b, F_c$ of the subtriangles $F_1BC, F_1CA, F_1AB$) of Alexander Skutin, *Cosmology
of Plane Geometry* (`arXiv:1908.05084v2`, line 125).

## Main declarations

* `Papers.arxiv_1908_05084.equilateralHexagonComplex`,
  `Papers.arxiv_1908_05084.equilateralHexagon_isEquilateral_and_isCospherical`,
  `Papers.arxiv_1908_05084.dist_secondFermatPoint_center`,
  `Papers.arxiv_1908_05084.example2_undeformed_equilateral_hexagon`:
  the 6-gon $(A, F_c, B, F_a, C, F_b)$ formed in the undeformed equilateral case by the vertices of
  $ABC$ alternating with $F_a, F_b, F_c$ (proved equal to the reflections of $G = F_1$ across the
  three sides via `EuclideanGeometry.reflection`), its equilaterality and shared circumcircle with
  $ABC$, and the circumradius identity $d(F_2, G) = \|v\| / 3$ connecting the limiting locus of
  $F_2$ to the circumcircle of equilateral $ABC$.
* `Papers.arxiv_1908_05084.subFermatPointA`,
  `Papers.arxiv_1908_05084.subFermatPointB`,
  `Papers.arxiv_1908_05084.subFermatPointC`,
  `Papers.arxiv_1908_05084.fermatRelative_conj_identities`,
  `Papers.arxiv_1908_05084.fermatRelative_harmonic_formulas`,
  `Papers.arxiv_1908_05084.example2_crossRatio_conj_eq`:
  the second Fermat points $F_a, F_b, F_c$ of $F_1BC, F_1CA, F_1AB$, their harmonic formulas
  $F_a - F_1 = \frac{b_0 c_0}{b_0 + c_0}$ relative to $F_1$, and the reality of the cross-ratio of
  $(F_a, F_b, F_c, F_2)$.
* `Papers.arxiv_1908_05084.complexCircumDet`,
  `Papers.arxiv_1908_05084.complexCircumcenter`,
  `Papers.arxiv_1908_05084.cospherical_of_crossRatio_conj_eq`,
  `Papers.arxiv_1908_05084.example2_secondFermat_cospherical`,
  `Papers.arxiv_1908_05084.example2_secondFermat_concyclic`,
  `Papers.arxiv_1908_05084.example2_secondFermat_mem_circumsphere`,
  `Papers.arxiv_1908_05084.example2_secondFermat_cospherical_euclidean`,
  `Papers.arxiv_1908_05084.exists_nonEquilateral_witness_example2`:
  **Example 2** — $F_2$ lies on the circumcircle of $F_a F_b F_c$, its isometric transfer to
  `EuclideanSpace ℝ (Fin 2)`, and a concrete non-equilateral triangle witness.
* `Papers.arxiv_1908_05084.secondFermatPointGeom_mem_inwardFermatLines`,
  `Papers.arxiv_1908_05084.example2_secondFermatGeom_concyclic`,
  `Papers.arxiv_1908_05084.exists_interior_witness_example2`:
  orientation-independent geometric **Example 2** (counterclockwise or clockwise) with a concrete
  non-equilateral interior-$F_1$ witness.

## Source correspondence

* Section 2.3, Example 2 (`main.tex`, line 125).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_1908_05084

open Complex EuclideanGeometry Set
open scoped Affine EuclideanGeometry Matrix RealInnerProductSpace

/-! ### Section 1: Undeformed Regular Hexagon and Subtriangle Second Fermat Points -/

/-- The 6-gon $(A, A + B - G, B, B + C - G, C, C + A - G)$ formed by the vertices of $ABC$
alternating with the reflections of its center $G$ across the side midpoints
(`main.tex` line 125). -/
noncomputable def equilateralHexagonComplex (A B C : ℂ) : Polygon ℂ 6 :=
  ⟨![A, A + B - triangleCenterComplex A B C, B, B + C - triangleCenterComplex A B C,
    C, C + A - triangleCenterComplex A B C]⟩

/-- Definitional unfolding of `equilateralHexagonComplex`. -/
theorem equilateralHexagonComplex_def (A B C : ℂ) :
    equilateralHexagonComplex A B C =
      ⟨![A, A + B - triangleCenterComplex A B C, B, B + C - triangleCenterComplex A B C,
        C, C + A - triangleCenterComplex A B C]⟩ := by rfl

/-- **Undeformed Equilateral Regular Hexagon Theorem (`main.tex` line 125)**:
when $ABC$ is positively oriented equilateral (`fourierModePos A B C = 0`), the 6-gon
`equilateralHexagonComplex A B C` is both equilateral (`Polygon.IsEquilateral`) and cospherical
(`Polygon.IsCospherical`) with common edge length and circumradius $\|v\| / 3$. -/
theorem equilateralHexagon_isEquilateral_and_isCospherical {A B C : ℂ}
    (hu : fourierModePos A B C = 0) :
    (equilateralHexagonComplex A B C).IsEquilateral ∧
      (equilateralHexagonComplex A B C).IsCospherical := by
  set G := triangleCenterComplex A B C
  set v := fourierModeNeg A B C
  have hu' : A + cubeRootOmega * B + cubeRootOmega ^ 2 * C = 0 := by
    rwa [← fourierModePos_def]
  have hA : A - G = v / 3 := by
    dsimp [G, v]; rw [triangleCenterComplex_def, fourierModeNeg_def]
    linear_combination (1 / 3 : ℂ) * hu' - ((B + C) / 3) * cubeRootOmega_sq_add_self_add_one
  have hB : B - G = cubeRootOmega * v / 3 := by
    dsimp [G, v]; rw [triangleCenterComplex_def, fourierModeNeg_def]
    linear_combination (cubeRootOmega ^ 2 / 3) * hu' -
      ((A + C) / 3) * cubeRootOmega_sq_add_self_add_one -
      ((2 * B + cubeRootOmega * C) / 3) * cubeRootOmega_cubed
  have hC : C - G = cubeRootOmega ^ 2 * v / 3 := by
    dsimp [G, v]; rw [triangleCenterComplex_def, fourierModeNeg_def]
    linear_combination (cubeRootOmega / 3) * hu' -
      ((A + B) / 3) * cubeRootOmega_sq_add_self_add_one -
      ((2 * C + cubeRootOmega * B) / 3) * cubeRootOmega_cubed
  have hsum : A + B + C = 3 * G := by
    dsimp [G]; rw [triangleCenterComplex_def]; ring
  have hedge : ∀ i : Fin 6, (equilateralHexagonComplex A B C).edgeLength i = ‖v‖ / 3 := by
    intro i
    rw [Polygon.edgeLength_def, dist_eq_norm]
    fin_cases i
    · have h0 : A - (A + B - G) = -cubeRootOmega * v / 3 := by
        linear_combination -hB
      change ‖A - (A + B - G)‖ = ‖v‖ / 3
      rw [h0, norm_div, norm_mul, norm_neg, norm_cubeRootOmega, one_mul, Complex.norm_ofNat]
    · have h1 : (A + B - G) - B = v / 3 := by linear_combination hA
      change ‖(A + B - G) - B‖ = ‖v‖ / 3
      rw [h1, norm_div, Complex.norm_ofNat]
    · have h2 : B - (B + C - G) = -cubeRootOmega ^ 2 * v / 3 := by
        linear_combination -hC
      change ‖B - (B + C - G)‖ = ‖v‖ / 3
      rw [h2, norm_div, norm_mul, norm_neg, norm_cubeRootOmega_sq, one_mul, Complex.norm_ofNat]
    · have h3 : (B + C - G) - C = cubeRootOmega * v / 3 := by linear_combination hB
      change ‖(B + C - G) - C‖ = ‖v‖ / 3
      rw [h3, norm_div, norm_mul, norm_cubeRootOmega, one_mul, Complex.norm_ofNat]
    · have h4 : C - (C + A - G) = -v / 3 := by linear_combination -hA
      change ‖C - (C + A - G)‖ = ‖v‖ / 3
      rw [h4, norm_div, norm_neg, Complex.norm_ofNat]
    · have h5 : (C + A - G) - A = cubeRootOmega ^ 2 * v / 3 := by linear_combination hC
      change ‖(C + A - G) - A‖ = ‖v‖ / 3
      rw [h5, norm_div, norm_mul, norm_cubeRootOmega_sq, one_mul, Complex.norm_ofNat]
  refine ⟨fun i j ↦ (hedge i).trans (hedge j).symm, ?_⟩
  rw [Polygon.isCospherical_iff]
  refine ⟨G, ‖v‖ / 3, ?_⟩
  rintro p ⟨i, rfl⟩
  rw [dist_eq_norm]
  fin_cases i
  · change ‖A - G‖ = ‖v‖ / 3
    rw [hA, norm_div, Complex.norm_ofNat]
  · have h1 : (A + B - G) - G = -cubeRootOmega ^ 2 * v / 3 := by
      linear_combination hsum - hC
    change ‖(A + B - G) - G‖ = ‖v‖ / 3
    rw [h1, norm_div, norm_mul, norm_neg, norm_cubeRootOmega_sq, one_mul, Complex.norm_ofNat]
  · change ‖B - G‖ = ‖v‖ / 3
    rw [hB, norm_div, norm_mul, norm_cubeRootOmega, one_mul, Complex.norm_ofNat]
  · have h3 : (B + C - G) - G = -v / 3 := by linear_combination hsum - hA
    change ‖(B + C - G) - G‖ = ‖v‖ / 3
    rw [h3, norm_div, norm_neg, Complex.norm_ofNat]
  · change ‖C - G‖ = ‖v‖ / 3
    rw [hC, norm_div, norm_mul, norm_cubeRootOmega_sq, one_mul, Complex.norm_ofNat]
  · have h5 : (C + A - G) - G = -cubeRootOmega * v / 3 := by
      linear_combination hsum - hB
    change ‖(C + A - G) - G‖ = ‖v‖ / 3
    rw [h5, norm_div, norm_mul, norm_neg, norm_cubeRootOmega, one_mul, Complex.norm_ofNat]

/-- Second Fermat point $F_a$ of the subtriangle $F_1 B C$ (`main.tex` line 125). -/
noncomputable def subFermatPointA (A B C : ℂ) : ℂ :=
  secondFermatPointComplex (firstFermatPointComplex A B C) B C

/-- Definitional unfolding of `subFermatPointA`. -/
theorem subFermatPointA_def (A B C : ℂ) :
    subFermatPointA A B C =
      secondFermatPointComplex (firstFermatPointComplex A B C) B C := by rfl

/-- Second Fermat point $F_b$ of the subtriangle $A F_1 C$ (equivalently $F_1 C A$). -/
noncomputable def subFermatPointB (A B C : ℂ) : ℂ :=
  secondFermatPointComplex A (firstFermatPointComplex A B C) C

/-- Definitional unfolding of `subFermatPointB`. -/
theorem subFermatPointB_def (A B C : ℂ) :
    subFermatPointB A B C =
      secondFermatPointComplex A (firstFermatPointComplex A B C) C := by rfl

/-- Second Fermat point $F_c$ of the subtriangle $A B F_1$ (equivalently $F_1 A B$). -/
noncomputable def subFermatPointC (A B C : ℂ) : ℂ :=
  secondFermatPointComplex A B (firstFermatPointComplex A B C)

/-- Definitional unfolding of `subFermatPointC`. -/
theorem subFermatPointC_def (A B C : ℂ) :
    subFermatPointC A B C =
      secondFermatPointComplex A B (firstFermatPointComplex A B C) := by rfl

/-- Key conjugation identities for the vectors $a_0 = A - F_1$, $b_0 = B - F_1$, $c_0 = C - F_1$
relative to the first Fermat point $F_1$:
$v \overline{a_0} = \bar{v} a_0$, $v \overline{b_0} = \bar{v} \omega b_0$, and
$v \overline{c_0} = \bar{v} \omega^2 c_0$. -/
theorem fermatRelative_conj_identities {A B C : ℂ} (hv : fourierModeNeg A B C ≠ 0) :
    let F₁ := firstFermatPointComplex A B C
    let v := fourierModeNeg A B C
    v * starRingEnd ℂ (A - F₁) = starRingEnd ℂ v * (A - F₁) ∧
      v * starRingEnd ℂ (B - F₁) = starRingEnd ℂ v * cubeRootOmega * (B - F₁) ∧
      v * starRingEnd ℂ (C - F₁) = starRingEnd ℂ v * cubeRootOmega ^ 2 * (C - F₁) := by
  intro F₁ v
  set a₀ := A - F₁
  set b₀ := B - F₁
  set c₀ := C - F₁
  set u := fourierModePos A B C
  have hvb : starRingEnd ℂ v ≠ 0 := star_ne_zero.mpr hv
  have hu_eq : u = a₀ + cubeRootOmega * b₀ + cubeRootOmega ^ 2 * c₀ := by
    dsimp [u, a₀, b₀, c₀]; rw [fourierModePos_def]
    linear_combination F₁ * cubeRootOmega_sq_add_self_add_one
  have hv_eq : v = a₀ + cubeRootOmega ^ 2 * b₀ + cubeRootOmega * c₀ := by
    dsimp [v, a₀, b₀, c₀]; rw [fourierModeNeg_def]
    linear_combination F₁ * cubeRootOmega_sq_add_self_add_one
  have hub_eq :
      starRingEnd ℂ u =
        starRingEnd ℂ a₀ + cubeRootOmega ^ 2 * starRingEnd ℂ b₀ +
          cubeRootOmega * starRingEnd ℂ c₀ := by
    have h := congrArg (starRingEnd ℂ) hu_eq
    simpa [map_add, map_mul] using h
  have hvb_eq :
      starRingEnd ℂ v =
        starRingEnd ℂ a₀ + cubeRootOmega * starRingEnd ℂ b₀ +
          cubeRootOmega ^ 2 * starRingEnd ℂ c₀ := by
    have h := congrArg (starRingEnd ℂ) hv_eq
    simpa [map_add, map_mul] using h
  have hsum : a₀ + b₀ + c₀ = v * starRingEnd ℂ u / starRingEnd ℂ v := by
    have hF : F₁ = (A + B + C) / 3 - v * starRingEnd ℂ u / (3 * starRingEnd ℂ v) := by
      dsimp [F₁, u, v]; rw [firstFermatPointComplex_def, triangleCenterComplex_def]
    dsimp [a₀, b₀, c₀]
    rw [hF]
    field_simp [hvb]
    ring
  have hE1 :
      starRingEnd ℂ v * (a₀ + b₀ + c₀) =
        v * (starRingEnd ℂ a₀ + cubeRootOmega ^ 2 * starRingEnd ℂ b₀ +
          cubeRootOmega * starRingEnd ℂ c₀) := by
    rw [ ← hub_eq, hsum, mul_div_cancel₀ _ hvb ]
  have hE2 :
      starRingEnd ℂ v * (a₀ + cubeRootOmega * b₀ + cubeRootOmega ^ 2 * c₀) =
        v * (starRingEnd ℂ a₀ + starRingEnd ℂ b₀ + starRingEnd ℂ c₀) := by
    have h := congrArg (starRingEnd ℂ) hE1
    simp only [map_mul, map_add, RingHomCompTriple.comp_apply, RingHom.id_apply,
      star_cubeRootOmega_sq, star_cubeRootOmega] at h
    exact h.symm
  have hE3 :
      starRingEnd ℂ v * (a₀ + cubeRootOmega ^ 2 * b₀ + cubeRootOmega * c₀) =
        v * (starRingEnd ℂ a₀ + cubeRootOmega * starRingEnd ℂ b₀ +
          cubeRootOmega ^ 2 * starRingEnd ℂ c₀) := by
    rw [← hv_eq, ← hvb_eq, mul_comm]
  refine ⟨?_, ?_, ?_⟩
  · linear_combination -(1 / 3 : ℂ) * hE1 - (1 / 3 : ℂ) * hE2 - (1 / 3 : ℂ) * hE3 +
      ((starRingEnd ℂ v * (b₀ + c₀) - v * (starRingEnd ℂ b₀ + starRingEnd ℂ c₀)) / 3) *
        cubeRootOmega_sq_add_self_add_one
  · linear_combination -(cubeRootOmega / 3) * hE1 - (1 / 3 : ℂ) * hE2 -
      (cubeRootOmega ^ 2 / 3) * hE3 +
      ((starRingEnd ℂ v * (a₀ + c₀) - v * (starRingEnd ℂ a₀ + starRingEnd ℂ c₀)) / 3) *
        cubeRootOmega_sq_add_self_add_one +
      ((starRingEnd ℂ v * (cubeRootOmega * b₀ + c₀) -
          v * (2 * starRingEnd ℂ b₀ + cubeRootOmega * starRingEnd ℂ c₀)) / 3) *
        cubeRootOmega_cubed
  · linear_combination -(cubeRootOmega ^ 2 / 3) * hE1 - (1 / 3 : ℂ) * hE2 -
      (cubeRootOmega / 3) * hE3 +
      ((starRingEnd ℂ v * (a₀ + b₀) - v * (starRingEnd ℂ a₀ + starRingEnd ℂ b₀)) / 3) *
        cubeRootOmega_sq_add_self_add_one +
      ((starRingEnd ℂ v * b₀ -
          v * (cubeRootOmega * starRingEnd ℂ b₀ + 2 * starRingEnd ℂ c₀)) / 3) *
        cubeRootOmega_cubed

private lemma secondFermat_sub_harmonic (F₁ : ℂ) {x y v w : ℂ} (hv : v ≠ 0) (hw : w ≠ 0)
    (hxy : x + y ≠ 0)
    (hx : v * starRingEnd ℂ x = w * cubeRootOmega * x)
    (hy : v * starRingEnd ℂ y = w * cubeRootOmega ^ 2 * y) :
    secondFermatPointComplex F₁ (x + F₁) (y + F₁) - F₁ = x * y / (x + y) := by
  rw [secondFermatPointComplex_def]
  set ux := fourierModePos F₁ (x + F₁) (y + F₁)
  set vx := fourierModeNeg F₁ (x + F₁) (y + F₁)
  have hux : ux = cubeRootOmega * x + cubeRootOmega ^ 2 * y := by
    dsimp [ux]; rw [fourierModePos_def]
    linear_combination F₁ * cubeRootOmega_sq_add_self_add_one
  have hvx : vx = cubeRootOmega ^ 2 * x + cubeRootOmega * y := by
    dsimp [vx]; rw [fourierModeNeg_def]
    linear_combination F₁ * cubeRootOmega_sq_add_self_add_one
  have hcent : triangleCenterComplex F₁ (x + F₁) (y + F₁) - F₁ = (x + y) / 3 := by
    rw [triangleCenterComplex_def]; ring
  have hv_ux : v * starRingEnd ℂ ux = w * (x + y) := by
    rw [hux, map_add, map_mul, map_mul, star_cubeRootOmega, star_cubeRootOmega_sq]
    linear_combination cubeRootOmega ^ 2 * hx + cubeRootOmega * hy +
      w * (x + y) * cubeRootOmega_cubed
  have hv_vx : v * starRingEnd ℂ vx = w * vx := by
    rw [hvx, map_add, map_mul, map_mul, star_cubeRootOmega, star_cubeRootOmega_sq]
    linear_combination cubeRootOmega * hx + cubeRootOmega ^ 2 * hy +
      w * cubeRootOmega * y * cubeRootOmega_cubed
  have hfrac :
      ux * starRingEnd ℂ vx / (3 * starRingEnd ℂ ux) = ux * vx / (3 * (x + y)) := by
    calc
      ux * starRingEnd ℂ vx / (3 * starRingEnd ℂ ux)
          = (v * (ux * starRingEnd ℂ vx)) / (v * (3 * starRingEnd ℂ ux)) := by
            rw [mul_div_mul_left _ _ hv]
      _ = (ux * (v * starRingEnd ℂ vx)) / (3 * (v * starRingEnd ℂ ux)) := by ring
      _ = (w * (ux * vx)) / (w * (3 * (x + y))) := by
            rw [hv_vx, hv_ux]; ring
      _ = ux * vx / (3 * (x + y)) := by
            rw [mul_div_mul_left _ _ hw]
  rw [sub_right_comm, hcent, hfrac]
  have hprod : (x + y) ^ 2 - ux * vx = 3 * (x * y) := by
    rw [hux, hvx]
    linear_combination -(x ^ 2 + y ^ 2 + cubeRootOmega * x * y) * cubeRootOmega_cubed -
      (x * y) * cubeRootOmega_sq_add_self_add_one
  have h3xy : (3 : ℂ) * (x + y) ≠ 0 := mul_ne_zero (by norm_num) hxy
  rw [div_sub_div _ _ (by norm_num) h3xy]
  have hnum : (x + y) * (3 * (x + y)) - 3 * (ux * vx) = 3 * ((x + y) ^ 2 - ux * vx) := by
    ring
  rw [hnum, hprod]
  have hdiv : 3 * (3 * (x * y)) / (3 * (3 * (x + y))) =
      (9 : ℂ) * (x * y) / ((9 : ℂ) * (x + y)) := by ring
  rw [hdiv, mul_div_mul_left _ _ (by norm_num)]

private lemma subFermatRelative_harmonic_formulas {A B C : ℂ} (hv : fourierModeNeg A B C ≠ 0)
    (hbc : B - firstFermatPointComplex A B C + (C - firstFermatPointComplex A B C) ≠ 0)
    (hca : C - firstFermatPointComplex A B C + (A - firstFermatPointComplex A B C) ≠ 0)
    (hab : A - firstFermatPointComplex A B C + (B - firstFermatPointComplex A B C) ≠ 0) :
    let F₁ := firstFermatPointComplex A B C
    let a₀ := A - F₁
    let b₀ := B - F₁
    let c₀ := C - F₁
    subFermatPointA A B C - F₁ = b₀ * c₀ / (b₀ + c₀) ∧
      subFermatPointB A B C - F₁ = c₀ * a₀ / (c₀ + a₀) ∧
      subFermatPointC A B C - F₁ = a₀ * b₀ / (a₀ + b₀) := by
  intro F₁ a₀ b₀ c₀
  set v := fourierModeNeg A B C
  obtain ⟨ha, hb, hc⟩ := fermatRelative_conj_identities hv
  have hvb : starRingEnd ℂ v ≠ 0 := star_ne_zero.mpr hv
  refine ⟨?_, ?_, ?_⟩
  · rw [subFermatPointA_def]
    simpa [F₁, b₀, c₀] using secondFermat_sub_harmonic F₁ hv hvb hbc hb hc
  · rw [subFermatPointB_def, secondFermatPointComplex_cycle, secondFermatPointComplex_cycle]
    have hc' : v * starRingEnd ℂ c₀ =
        (starRingEnd ℂ v * cubeRootOmega) * cubeRootOmega * c₀ := by
      linear_combination hc
    have ha' : v * starRingEnd ℂ a₀ =
        (starRingEnd ℂ v * cubeRootOmega) * cubeRootOmega ^ 2 * a₀ := by
      linear_combination ha - starRingEnd ℂ v * a₀ * cubeRootOmega_cubed
    simpa [F₁, c₀, a₀] using
      secondFermat_sub_harmonic F₁ hv (mul_ne_zero hvb cubeRootOmega_ne_zero) hca hc' ha'
  · rw [subFermatPointC_def, secondFermatPointComplex_cycle]
    have ha' : v * starRingEnd ℂ a₀ =
        (starRingEnd ℂ v * cubeRootOmega ^ 2) * cubeRootOmega * a₀ := by
      linear_combination ha - starRingEnd ℂ v * a₀ * cubeRootOmega_cubed
    have hb' : v * starRingEnd ℂ b₀ =
        (starRingEnd ℂ v * cubeRootOmega ^ 2) * cubeRootOmega ^ 2 * b₀ := by
      linear_combination hb - starRingEnd ℂ v * cubeRootOmega * b₀ * cubeRootOmega_cubed
    simpa [F₁, a₀, b₀] using
      secondFermat_sub_harmonic F₁ hv (mul_ne_zero hvb cubeRootOmega_sq_ne_zero) hab ha' hb'

/-- Exact harmonic formulas for $F_a - F_1$, $F_b - F_1$, $F_c - F_1$, and $F_2 - F_1$ in terms of
$a_0 = A - F_1$, $b_0 = B - F_1$, $c_0 = C - F_1$, under nonvanishing subtriangle and centroid
denominators. -/
theorem fermatRelative_harmonic_formulas {A B C : ℂ} (hv : fourierModeNeg A B C ≠ 0)
    (hbc : B - firstFermatPointComplex A B C + (C - firstFermatPointComplex A B C) ≠ 0)
    (hca : C - firstFermatPointComplex A B C + (A - firstFermatPointComplex A B C) ≠ 0)
    (hab : A - firstFermatPointComplex A B C + (B - firstFermatPointComplex A B C) ≠ 0)
    (habc : A - firstFermatPointComplex A B C + (B - firstFermatPointComplex A B C) +
      (C - firstFermatPointComplex A B C) ≠ 0) :
    let F₁ := firstFermatPointComplex A B C
    let a₀ := A - F₁
    let b₀ := B - F₁
    let c₀ := C - F₁
    subFermatPointA A B C - F₁ = b₀ * c₀ / (b₀ + c₀) ∧
      subFermatPointB A B C - F₁ = c₀ * a₀ / (c₀ + a₀) ∧
      subFermatPointC A B C - F₁ = a₀ * b₀ / (a₀ + b₀) ∧
      secondFermatPointComplex A B C - F₁ =
        (a₀ * b₀ + b₀ * c₀ + c₀ * a₀) / (a₀ + b₀ + c₀) := by
  intro F₁ a₀ b₀ c₀
  obtain ⟨hFa, hFb, hFc⟩ := subFermatRelative_harmonic_formulas hv hbc hca hab
  refine ⟨hFa, hFb, hFc, ?_⟩
  set v := fourierModeNeg A B C
  obtain ⟨ha, hb, hc⟩ := fermatRelative_conj_identities hv
  have hvb : starRingEnd ℂ v ≠ 0 := star_ne_zero.mpr hv
  rw [secondFermatPointComplex_def]
  set u := fourierModePos A B C
  have hu_eq : u = a₀ + cubeRootOmega * b₀ + cubeRootOmega ^ 2 * c₀ := by
    dsimp [u, a₀, b₀, c₀]; rw [fourierModePos_def]
    linear_combination F₁ * cubeRootOmega_sq_add_self_add_one
  have hv_eq : v = a₀ + cubeRootOmega ^ 2 * b₀ + cubeRootOmega * c₀ := by
    dsimp [v, a₀, b₀, c₀]; rw [fourierModeNeg_def]
    linear_combination F₁ * cubeRootOmega_sq_add_self_add_one
  have hcent : triangleCenterComplex A B C - F₁ = (a₀ + b₀ + c₀) / 3 := by
    dsimp [a₀, b₀, c₀]; rw [triangleCenterComplex_def]; ring
  have hv_u : v * starRingEnd ℂ u = starRingEnd ℂ v * (a₀ + b₀ + c₀) := by
    rw [hu_eq, map_add, map_add, map_mul, map_mul, star_cubeRootOmega, star_cubeRootOmega_sq]
    linear_combination ha + cubeRootOmega ^ 2 * hb + cubeRootOmega * hc +
      starRingEnd ℂ v * (b₀ + c₀) * cubeRootOmega_cubed
  have hfrac :
      u * starRingEnd ℂ v / (3 * starRingEnd ℂ u) = u * v / (3 * (a₀ + b₀ + c₀)) := by
    calc
      u * starRingEnd ℂ v / (3 * starRingEnd ℂ u)
          = (v * (u * starRingEnd ℂ v)) / (v * (3 * starRingEnd ℂ u)) := by
            rw [mul_div_mul_left _ _ hv]
      _ = (u * (v * starRingEnd ℂ v)) / (3 * (v * starRingEnd ℂ u)) := by ring
      _ = (starRingEnd ℂ v * (u * v)) / (starRingEnd ℂ v * (3 * (a₀ + b₀ + c₀))) := by
            rw [hv_u]; ring
      _ = u * v / (3 * (a₀ + b₀ + c₀)) := by rw [mul_div_mul_left _ _ hvb]
  rw [sub_right_comm, hcent, hfrac]
  have hprod : (a₀ + b₀ + c₀) ^ 2 - u * v = 3 * (a₀ * b₀ + b₀ * c₀ + c₀ * a₀) := by
    rw [hu_eq, hv_eq]
    linear_combination -(b₀ ^ 2 + c₀ ^ 2 + cubeRootOmega * b₀ * c₀) * cubeRootOmega_cubed -
      (a₀ * b₀ + b₀ * c₀ + c₀ * a₀) * cubeRootOmega_sq_add_self_add_one
  have h3abc : (3 : ℂ) * (a₀ + b₀ + c₀) ≠ 0 := mul_ne_zero (by norm_num) habc
  rw [div_sub_div _ _ (by norm_num) h3abc]
  have hnum : (a₀ + b₀ + c₀) * (3 * (a₀ + b₀ + c₀)) - 3 * (u * v) =
      3 * ((a₀ + b₀ + c₀) ^ 2 - u * v) := by ring
  rw [hnum, hprod]
  have hdiv :
      3 * (3 * (a₀ * b₀ + b₀ * c₀ + c₀ * a₀)) / (3 * (3 * (a₀ + b₀ + c₀))) =
        (9 : ℂ) * (a₀ * b₀ + b₀ * c₀ + c₀ * a₀) / ((9 : ℂ) * (a₀ + b₀ + c₀)) := by ring
  rw [hdiv, mul_div_mul_left _ _ (by norm_num)]

private lemma crossRatio_numerator_conj_eq {a₀ b₀ c₀ v : ℂ} (hv : v ≠ 0)
    (ha3 : v ^ 3 * starRingEnd ℂ (a₀ ^ 3) = (starRingEnd ℂ v) ^ 3 * a₀ ^ 3)
    (hb3 : v ^ 3 * starRingEnd ℂ (b₀ ^ 3) = (starRingEnd ℂ v) ^ 3 * b₀ ^ 3)
    (hc3 : v ^ 3 * starRingEnd ℂ (c₀ ^ 3) = (starRingEnd ℂ v) ^ 3 * c₀ ^ 3) :
    starRingEnd ℂ (-b₀ ^ 3 * (c₀ ^ 3 - a₀ ^ 3)) * (-a₀ ^ 3 * (c₀ ^ 3 - b₀ ^ 3)) =
      (-b₀ ^ 3 * (c₀ ^ 3 - a₀ ^ 3)) * starRingEnd ℂ (-a₀ ^ 3 * (c₀ ^ 3 - b₀ ^ 3)) := by
  have h1 :
      v ^ 6 * (starRingEnd ℂ (-b₀ ^ 3 * (c₀ ^ 3 - a₀ ^ 3)) * (-a₀ ^ 3 * (c₀ ^ 3 - b₀ ^ 3))) =
        -(v ^ 3 * starRingEnd ℂ (b₀ ^ 3)) *
          (v ^ 3 * starRingEnd ℂ (c₀ ^ 3) - v ^ 3 * starRingEnd ℂ (a₀ ^ 3)) *
          (-a₀ ^ 3 * (c₀ ^ 3 - b₀ ^ 3)) := by
    rw [map_mul, map_neg, map_sub]; ring
  have h2 :
      v ^ 6 * ((-b₀ ^ 3 * (c₀ ^ 3 - a₀ ^ 3)) * starRingEnd ℂ (-a₀ ^ 3 * (c₀ ^ 3 - b₀ ^ 3))) =
        (-b₀ ^ 3 * (c₀ ^ 3 - a₀ ^ 3)) * (-(v ^ 3 * starRingEnd ℂ (a₀ ^ 3))) *
          (v ^ 3 * starRingEnd ℂ (c₀ ^ 3) - v ^ 3 * starRingEnd ℂ (b₀ ^ 3)) := by
    rw [map_mul, map_neg, map_sub]; ring
  apply mul_left_cancel₀ (pow_ne_zero 6 hv)
  rw [h1, h2, ha3, hb3, hc3]
  ring

/-- Cross-ratio reality identity for $(F_a, F_b, F_c, F_2)$ (`main.tex` line 125). -/
theorem example2_crossRatio_conj_eq {A B C : ℂ} (hv : fourierModeNeg A B C ≠ 0)
    (hbc : B - firstFermatPointComplex A B C + (C - firstFermatPointComplex A B C) ≠ 0)
    (hca : C - firstFermatPointComplex A B C + (A - firstFermatPointComplex A B C) ≠ 0)
    (hab : A - firstFermatPointComplex A B C + (B - firstFermatPointComplex A B C) ≠ 0)
    (habc : A - firstFermatPointComplex A B C + (B - firstFermatPointComplex A B C) +
      (C - firstFermatPointComplex A B C) ≠ 0) :
    let F_a := subFermatPointA A B C
    let F_b := subFermatPointB A B C
    let F_c := subFermatPointC A B C
    let F₂ := secondFermatPointComplex A B C
    starRingEnd ℂ ((F_a - F_c) * (F_b - F₂)) * ((F_a - F₂) * (F_b - F_c)) =
      ((F_a - F_c) * (F_b - F₂)) * starRingEnd ℂ ((F_a - F₂) * (F_b - F_c)) := by
  intro F_a F_b F_c F₂
  let F₁ := firstFermatPointComplex A B C
  let a₀ := A - F₁
  let b₀ := B - F₁
  let c₀ := C - F₁
  let v := fourierModeNeg A B C
  obtain ⟨ha, hb, hc⟩ := fermatRelative_conj_identities hv
  obtain ⟨hFa, hFb, hFc, hF2⟩ := fermatRelative_harmonic_formulas hv hbc hca hab habc
  have ha3 : v ^ 3 * starRingEnd ℂ (a₀ ^ 3) = (starRingEnd ℂ v) ^ 3 * a₀ ^ 3 := by
    rw [map_pow, ← mul_pow, ha, mul_pow]
  have hb3 : v ^ 3 * starRingEnd ℂ (b₀ ^ 3) = (starRingEnd ℂ v) ^ 3 * b₀ ^ 3 := by
    rw [map_pow, ← mul_pow, hb]
    linear_combination (starRingEnd ℂ v) ^ 3 * b₀ ^ 3 * cubeRootOmega_cubed
  have hc3 : v ^ 3 * starRingEnd ℂ (c₀ ^ 3) = (starRingEnd ℂ v) ^ 3 * c₀ ^ 3 := by
    rw [map_pow, ← mul_pow, hc]
    linear_combination (starRingEnd ℂ v) ^ 3 * c₀ ^ 3 * (cubeRootOmega ^ 3 + 1) *
      cubeRootOmega_cubed
  let D := (b₀ + c₀) * (c₀ + a₀) * (a₀ + b₀) * (a₀ + b₀ + c₀)
  let P := -b₀ ^ 3 * (c₀ ^ 3 - a₀ ^ 3)
  let Q := -a₀ ^ 3 * (c₀ ^ 3 - b₀ ^ 3)
  have hP : (F_a - F_c) * (F_b - F₂) = P / D := by
    have h1 : F_a - F_c = (F_a - F₁) - (F_c - F₁) := by ring
    have h2 : F_b - F₂ = (F_b - F₁) - (F₂ - F₁) := by ring
    rw [h1, h2, hFa, hFb, hFc, hF2, div_sub_div _ _ hbc hab, div_sub_div _ _ hca habc,
      div_mul_div_comm]
    dsimp [P, D]
    congr 1 <;> ring
  have hQ : (F_a - F₂) * (F_b - F_c) = Q / D := by
    have h1 : F_a - F₂ = (F_a - F₁) - (F₂ - F₁) := by ring
    have h2 : F_b - F_c = (F_b - F₁) - (F_c - F₁) := by ring
    rw [h1, h2, hFa, hFb, hFc, hF2, div_sub_div _ _ hbc habc, div_sub_div _ _ hca hab,
      div_mul_div_comm]
    dsimp [Q, D]
    congr 1 <;> ring
  have hPQ : starRingEnd ℂ P * Q = P * starRingEnd ℂ Q :=
    crossRatio_numerator_conj_eq hv ha3 hb3 hc3
  rw [hP, hQ, map_div₀, map_div₀, div_mul_div_comm, div_mul_div_comm, hPQ,
    mul_comm (starRingEnd ℂ D) D]

/-- Determinant $D(w_1, w_2, w_3) = \overline{w_1}(w_2 - w_3) + \overline{w_2}(w_3 - w_1) +
\overline{w_3}(w_1 - w_2)$ for the complex circumcenter of three non-collinear points. -/
noncomputable def complexCircumDet (w₁ w₂ w₃ : ℂ) : ℂ :=
  starRingEnd ℂ w₁ * (w₂ - w₃) + starRingEnd ℂ w₂ * (w₃ - w₁) + starRingEnd ℂ w₃ * (w₁ - w₂)

/-- Definitional unfolding of `complexCircumDet`. -/
theorem complexCircumDet_def (w₁ w₂ w₃ : ℂ) :
    complexCircumDet w₁ w₂ w₃ =
      starRingEnd ℂ w₁ * (w₂ - w₃) + starRingEnd ℂ w₂ * (w₃ - w₁) +
        starRingEnd ℂ w₃ * (w₁ - w₂) := by rfl

/-- Complex circumcenter formula for three non-collinear points $w_1, w_2, w_3 \in \mathbb{C}$. -/
noncomputable def complexCircumcenter (w₁ w₂ w₃ : ℂ) : ℂ :=
  (w₁ * starRingEnd ℂ w₁ * (w₂ - w₃) + w₂ * starRingEnd ℂ w₂ * (w₃ - w₁) +
    w₃ * starRingEnd ℂ w₃ * (w₁ - w₂)) / complexCircumDet w₁ w₂ w₃

/-- Definitional unfolding of `complexCircumcenter`. -/
theorem complexCircumcenter_def (w₁ w₂ w₃ : ℂ) :
    complexCircumcenter w₁ w₂ w₃ =
      (w₁ * starRingEnd ℂ w₁ * (w₂ - w₃) + w₂ * starRingEnd ℂ w₂ * (w₃ - w₁) +
        w₃ * starRingEnd ℂ w₃ * (w₁ - w₂)) / complexCircumDet w₁ w₂ w₃ := by rfl

private lemma dist_eq_of_mul_conj_eq {z₁ z₂ : ℂ}
    (h : z₁ * starRingEnd ℂ z₁ = z₂ * starRingEnd ℂ z₂) : ‖z₁‖ = ‖z₂‖ := by
  rw [Complex.mul_conj, Complex.mul_conj] at h
  have hreal : Complex.normSq z₁ = Complex.normSq z₂ := Complex.ofReal_inj.mp h
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at hreal
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hreal

/-- **4-Point Complex Circumcenter Determinant Lemma**: If `complexCircumDet w₁ w₂ w₃ ≠ 0` and the
cross-ratio of $(w_1, w_2, w_3, w_4)$ is real, then all four points $w_1, w_2, w_3, w_4$ are
equidistant from `complexCircumcenter w₁ w₂ w₃` and form a cospherical set. -/
theorem cospherical_of_crossRatio_conj_eq {w₁ w₂ w₃ w₄ : ℂ}
    (hD : complexCircumDet w₁ w₂ w₃ ≠ 0)
    (hcr : starRingEnd ℂ ((w₁ - w₃) * (w₂ - w₄)) * ((w₁ - w₄) * (w₂ - w₃)) =
      ((w₁ - w₃) * (w₂ - w₄)) * starRingEnd ℂ ((w₁ - w₄) * (w₂ - w₃))) :
    (dist w₁ (complexCircumcenter w₁ w₂ w₃) = dist w₂ (complexCircumcenter w₁ w₂ w₃) ∧
      dist w₂ (complexCircumcenter w₁ w₂ w₃) = dist w₃ (complexCircumcenter w₁ w₂ w₃) ∧
      dist w₃ (complexCircumcenter w₁ w₂ w₃) = dist w₄ (complexCircumcenter w₁ w₂ w₃)) ∧
      EuclideanGeometry.Cospherical ({w₁, w₂, w₃, w₄} : Set ℂ) := by
  set D := complexCircumDet w₁ w₂ w₃
  set N := w₁ * starRingEnd ℂ w₁ * (w₂ - w₃) + w₂ * starRingEnd ℂ w₂ * (w₃ - w₁) +
    w₃ * starRingEnd ℂ w₃ * (w₁ - w₂)
  set O := complexCircumcenter w₁ w₂ w₃
  have h12 : (w₁ * D - N) * starRingEnd ℂ (w₁ * D - N) =
      (w₂ * D - N) * starRingEnd ℂ (w₂ * D - N) := by
    dsimp [D, N]; rw [complexCircumDet_def]
    simp only [map_add, map_mul, map_sub, RingHomCompTriple.comp_apply, RingHom.id_apply]
    ring
  have h23 : (w₂ * D - N) * starRingEnd ℂ (w₂ * D - N) =
      (w₃ * D - N) * starRingEnd ℂ (w₃ * D - N) := by
    dsimp [D, N]; rw [complexCircumDet_def]
    simp only [map_add, map_mul, map_sub, RingHomCompTriple.comp_apply, RingHom.id_apply]
    ring
  have h34 : (w₃ * D - N) * starRingEnd ℂ (w₃ * D - N) =
      (w₄ * D - N) * starRingEnd ℂ (w₄ * D - N) := by
    have hcr' : (starRingEnd ℂ w₁ - starRingEnd ℂ w₃) * (starRingEnd ℂ w₂ - starRingEnd ℂ w₄) *
        ((w₁ - w₄) * (w₂ - w₃)) -
        (w₁ - w₃) * (w₂ - w₄) * ((starRingEnd ℂ w₁ - starRingEnd ℂ w₄) *
          (starRingEnd ℂ w₂ - starRingEnd ℂ w₃)) = 0 := by
      have h := sub_eq_zero.mpr hcr
      simpa only [map_mul, map_sub] using h
    dsimp [D, N]; rw [complexCircumDet_def]
    simp only [map_add, map_mul, map_sub, RingHomCompTriple.comp_apply, RingHom.id_apply]
    linear_combination
      (starRingEnd ℂ w₁ * (w₂ - w₃) + starRingEnd ℂ w₂ * (w₃ - w₁) +
        starRingEnd ℂ w₃ * (w₁ - w₂)) * hcr'
  have hdist_eq : ∀ {x y : ℂ},
      (x * D - N) * starRingEnd ℂ (x * D - N) = (y * D - N) * starRingEnd ℂ (y * D - N) →
      dist x O = dist y O := by
    intro x y hxy
    rw [dist_eq_norm, dist_eq_norm]
    apply dist_eq_of_mul_conj_eq
    have hx : x - O = (x * D - N) / D := by
      dsimp [O]; rw [complexCircumcenter_def]; exact sub_div' hD
    have hy : y - O = (y * D - N) / D := by
      dsimp [O]; rw [complexCircumcenter_def]; exact sub_div' hD
    rw [hx, hy, map_div₀, map_div₀, div_mul_div_comm, div_mul_div_comm, hxy]
  have hd12 := hdist_eq h12
  have hd23 := hdist_eq h23
  have hd34 := hdist_eq h34
  refine ⟨⟨hd12, hd23, hd34⟩, ⟨O, dist w₁ O, ?_⟩⟩
  rintro p (rfl | rfl | rfl | rfl)
  · rfl
  · exact hd12.symm
  · exact (hd12.trans hd23).symm
  · exact ((hd12.trans hd23).trans hd34).symm

/-- **Example 2 (`main.tex` line 125)**: For any triangle $ABC$ whose first Fermat point $F_1$
has nondegenerate subtriangle denominators and non-collinear subtriangle second Fermat points
$F_a, F_b, F_c$ (`complexCircumDet (subFermatPointA A B C) (subFermatPointB A B C)
(subFermatPointC A B C) ≠ 0`), the points $F_a, F_b, F_c$ and the second Fermat point $F_2$ of
$ABC$ are cospherical (`EuclideanGeometry.Cospherical`), with $F_2$ lying on the circumcircle of
$F_a F_b F_c$. -/
theorem example2_secondFermat_cospherical {A B C : ℂ} (hv : fourierModeNeg A B C ≠ 0)
    (hbc : B - firstFermatPointComplex A B C + (C - firstFermatPointComplex A B C) ≠ 0)
    (hca : C - firstFermatPointComplex A B C + (A - firstFermatPointComplex A B C) ≠ 0)
    (hab : A - firstFermatPointComplex A B C + (B - firstFermatPointComplex A B C) ≠ 0)
    (habc : A - firstFermatPointComplex A B C + (B - firstFermatPointComplex A B C) +
      (C - firstFermatPointComplex A B C) ≠ 0)
    (hD : complexCircumDet (subFermatPointA A B C) (subFermatPointB A B C)
      (subFermatPointC A B C) ≠ 0) :
    (dist (subFermatPointA A B C)
        (complexCircumcenter (subFermatPointA A B C) (subFermatPointB A B C)
          (subFermatPointC A B C)) =
      dist (subFermatPointB A B C)
        (complexCircumcenter (subFermatPointA A B C) (subFermatPointB A B C)
          (subFermatPointC A B C)) ∧
      dist (subFermatPointB A B C)
        (complexCircumcenter (subFermatPointA A B C) (subFermatPointB A B C)
          (subFermatPointC A B C)) =
      dist (subFermatPointC A B C)
        (complexCircumcenter (subFermatPointA A B C) (subFermatPointB A B C)
          (subFermatPointC A B C)) ∧
      dist (subFermatPointC A B C)
        (complexCircumcenter (subFermatPointA A B C) (subFermatPointB A B C)
          (subFermatPointC A B C)) =
      dist (secondFermatPointComplex A B C)
        (complexCircumcenter (subFermatPointA A B C) (subFermatPointB A B C)
          (subFermatPointC A B C))) ∧
    EuclideanGeometry.Cospherical
      ({subFermatPointA A B C, subFermatPointB A B C,
        subFermatPointC A B C, secondFermatPointComplex A B C} : Set ℂ) :=
  cospherical_of_crossRatio_conj_eq hD (example2_crossRatio_conj_eq hv hbc hca hab habc)

/-- Concyclic form of **Example 2** in $\mathbb{C}$. -/
theorem example2_secondFermat_concyclic {A B C : ℂ} (hv : fourierModeNeg A B C ≠ 0)
    (hbc : B - firstFermatPointComplex A B C + (C - firstFermatPointComplex A B C) ≠ 0)
    (hca : C - firstFermatPointComplex A B C + (A - firstFermatPointComplex A B C) ≠ 0)
    (hab : A - firstFermatPointComplex A B C + (B - firstFermatPointComplex A B C) ≠ 0)
    (habc : A - firstFermatPointComplex A B C + (B - firstFermatPointComplex A B C) +
      (C - firstFermatPointComplex A B C) ≠ 0)
    (hD : complexCircumDet (subFermatPointA A B C) (subFermatPointB A B C)
      (subFermatPointC A B C) ≠ 0) :
    EuclideanGeometry.Concyclic
      ({subFermatPointA A B C, subFermatPointB A B C,
        subFermatPointC A B C, secondFermatPointComplex A B C} : Set ℂ) := by
  refine ⟨(example2_secondFermat_cospherical hv hbc hca hab habc hD).2, ?_⟩
  rw [coplanar_iff_finrank_le_two]
  exact (Submodule.finrank_le _).trans Complex.finrank_real_complex.le

/-- **Example 2, Circumsphere Membership (`main.tex` line 125)**: For any `Affine.Triangle ℝ ℂ`
with vertices `![subFermatPointA A B C, subFermatPointB A B C, subFermatPointC A B C]`, the second
Fermat point `secondFermatPointComplex A B C` belongs to its `Affine.Simplex.circumsphere`. -/
theorem example2_secondFermat_mem_circumsphere {A B C : ℂ} (hv : fourierModeNeg A B C ≠ 0)
    (hbc : B - firstFermatPointComplex A B C + (C - firstFermatPointComplex A B C) ≠ 0)
    (hca : C - firstFermatPointComplex A B C + (A - firstFermatPointComplex A B C) ≠ 0)
    (hab : A - firstFermatPointComplex A B C + (B - firstFermatPointComplex A B C) ≠ 0)
    (habc : A - firstFermatPointComplex A B C + (B - firstFermatPointComplex A B C) +
      (C - firstFermatPointComplex A B C) ≠ 0)
    (hD : complexCircumDet (subFermatPointA A B C) (subFermatPointB A B C)
      (subFermatPointC A B C) ≠ 0)
    (t : Affine.Triangle ℝ ℂ)
    (ht : t.points = ![subFermatPointA A B C, subFermatPointB A B C, subFermatPointC A B C]) :
    secondFermatPointComplex A B C ∈ t.circumsphere := by
  obtain ⟨⟨hd12, hd23, hd34⟩, _⟩ :=
    example2_secondFermat_cospherical hv hbc hca hab habc hD
  set O := complexCircumcenter (subFermatPointA A B C) (subFermatPointB A B C)
    (subFermatPointC A B C)
  have htop : affineSpan ℝ (range t.points) = ⊤ :=
    t.independent.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr
      (by simp [Complex.finrank_real_complex])
  have hmem : O ∈ affineSpan ℝ (range t.points) := by rw [htop]; trivial
  have hdist : ∀ i : Fin 3, dist (t.points i) O = dist (subFermatPointA A B C) O := by
    intro i; rw [ht]
    fin_cases i
    · rfl
    · exact hd12.symm
    · exact (hd12.trans hd23).symm
  have hO : t.circumcenter = O := (t.eq_circumcenter_of_dist_eq hmem hdist).symm
  have hR : t.circumradius = dist (subFermatPointA A B C) O :=
    (t.eq_circumradius_of_dist_eq hmem hdist).symm
  change dist (secondFermatPointComplex A B C) t.circumcenter = t.circumradius
  rw [hO, hR]
  exact ((hd12.trans hd23).trans hd34).symm

/-! ### Section 2: Euclidean Transfer and Non-Equilateral Witness -/

/-- Transfer of **Example 2** to `EuclideanSpace ℝ (Fin 2)` via `planeToComplexL2.symm`. -/
theorem example2_secondFermat_cospherical_euclidean {A B C : ℂ} (hv : fourierModeNeg A B C ≠ 0)
    (hbc : B - firstFermatPointComplex A B C + (C - firstFermatPointComplex A B C) ≠ 0)
    (hca : C - firstFermatPointComplex A B C + (A - firstFermatPointComplex A B C) ≠ 0)
    (hab : A - firstFermatPointComplex A B C + (B - firstFermatPointComplex A B C) ≠ 0)
    (habc : A - firstFermatPointComplex A B C + (B - firstFermatPointComplex A B C) +
      (C - firstFermatPointComplex A B C) ≠ 0)
    (hD : complexCircumDet (subFermatPointA A B C) (subFermatPointB A B C)
      (subFermatPointC A B C) ≠ 0) :
    EuclideanGeometry.Cospherical
      (planeToComplexL2.symm ''
        ({subFermatPointA A B C, subFermatPointB A B C,
          subFermatPointC A B C, secondFermatPointComplex A B C} : Set ℂ)) :=
  planeToComplexL2.symm.isometry.cospherical
    (example2_secondFermat_cospherical hv hbc hca hab habc hD).2

/-- Concrete non-vacuity witness for **Example 2**: the non-equilateral triangle
$(A, B, C) = (1, -2\omega, -4\omega^2)$ has `fourierModePos A B C ≠ 0`,
`fourierModeNeg A B C = -5 ≠ 0`, `firstFermatPointComplex A B C = 0`, nonvanishing subtriangle
denominators, and `complexCircumDet (subFermatPointA A B C) (subFermatPointB A B C)
(subFermatPointC A B C) ≠ 0`, so all hypotheses and the cosphericality conclusion of
`example2_secondFermat_cospherical` hold jointly. -/
theorem exists_nonEquilateral_witness_example2 :
    let A : ℂ := 1
    let B : ℂ := -2 * cubeRootOmega
    let C : ℂ := -4 * cubeRootOmega ^ 2
    fourierModePos A B C ≠ 0 ∧
      fourierModeNeg A B C ≠ 0 ∧
      B - firstFermatPointComplex A B C + (C - firstFermatPointComplex A B C) ≠ 0 ∧
      C - firstFermatPointComplex A B C + (A - firstFermatPointComplex A B C) ≠ 0 ∧
      A - firstFermatPointComplex A B C + (B - firstFermatPointComplex A B C) ≠ 0 ∧
      A - firstFermatPointComplex A B C + (B - firstFermatPointComplex A B C) +
        (C - firstFermatPointComplex A B C) ≠ 0 ∧
      complexCircumDet (subFermatPointA A B C) (subFermatPointB A B C)
        (subFermatPointC A B C) ≠ 0 ∧
      EuclideanGeometry.Cospherical
        ({subFermatPointA A B C, subFermatPointB A B C,
          subFermatPointC A B C, secondFermatPointComplex A B C} : Set ℂ) := by
  intro A B C
  have hv_eq : fourierModeNeg A B C = -5 := by
    dsimp [A, B, C]; rw [fourierModeNeg_def]; linear_combination (-6 : ℂ) * cubeRootOmega_cubed
  have hv : fourierModeNeg A B C ≠ 0 := by rw [hv_eq]; norm_num
  have hu_eq : fourierModePos A B C = 3 - 2 * cubeRootOmega := by
    dsimp [A, B, C]; rw [fourierModePos_def]
    linear_combination (-4 * cubeRootOmega) * cubeRootOmega_cubed -
      (2 : ℂ) * cubeRootOmega_sq_add_self_add_one
  have hu : fourierModePos A B C ≠ 0 := fun h ↦ by
    have h19 : (19 : ℂ) = 0 := by
      linear_combination (5 + 2 * cubeRootOmega) * (hu_eq.symm.trans h) +
        (4 : ℂ) * cubeRootOmega_sq_add_self_add_one
    norm_num at h19
  have hF1 : firstFermatPointComplex A B C = 0 := by
    rw [firstFermatPointComplex_def, triangleCenterComplex_def, hv_eq, hu_eq]; dsimp [A, B, C]
    simp only [map_sub, map_mul, map_neg, map_ofNat, star_cubeRootOmega]
    linear_combination (-(2 : ℂ) / 3) * cubeRootOmega_sq_add_self_add_one
  have hbc : B - firstFermatPointComplex A B C + (C - firstFermatPointComplex A B C) ≠ 0 := by
    rw [hF1, sub_zero, sub_zero]; intro h
    have h12 : (12 : ℂ) = 0 := by
      dsimp [B, C] at h
      linear_combination (2 - 2 * cubeRootOmega) * h +
        (4 : ℂ) * cubeRootOmega_sq_add_self_add_one - (8 : ℂ) * cubeRootOmega_cubed
    norm_num at h12
  have hca : C - firstFermatPointComplex A B C + (A - firstFermatPointComplex A B C) ≠ 0 := by
    rw [hF1, sub_zero, sub_zero]; intro h
    have h21 : (21 : ℂ) = 0 := by
      dsimp [C, A] at h
      linear_combination (1 - 4 * cubeRootOmega) * h +
        (4 : ℂ) * cubeRootOmega_sq_add_self_add_one - (16 : ℂ) * cubeRootOmega_cubed
    norm_num at h21
  have hab : A - firstFermatPointComplex A B C + (B - firstFermatPointComplex A B C) ≠ 0 := by
    rw [hF1, sub_zero, sub_zero]; intro h
    have h7 : (7 : ℂ) = 0 := by
      dsimp [A, B] at h
      linear_combination (3 + 2 * cubeRootOmega) * h + (4 : ℂ) * cubeRootOmega_sq_add_self_add_one
    norm_num at h7
  have habc : A - firstFermatPointComplex A B C + (B - firstFermatPointComplex A B C) +
      (C - firstFermatPointComplex A B C) ≠ 0 := by
    rw [hF1, sub_zero, sub_zero, sub_zero]; intro h
    have h19 : (19 : ℂ) = 0 := by
      dsimp [A, B, C] at h
      linear_combination (3 - 2 * cubeRootOmega) * h +
        (8 : ℂ) * cubeRootOmega_sq_add_self_add_one - (8 : ℂ) * cubeRootOmega_cubed
    norm_num at h19
  obtain ⟨hFa, hFb, hFc, _⟩ := fermatRelative_harmonic_formulas hv hbc hca hab habc
  rw [hF1, sub_zero, sub_zero, sub_zero] at hFa hFb hFc
  have hFa' : subFermatPointA A B C = (4 - 4 * cubeRootOmega) / 3 := by
    rw [hFa]; apply div_eq_iff (by rwa [hF1, sub_zero, sub_zero] at hbc) |>.mpr; dsimp [B, C]
    linear_combination ((24 - 16 * cubeRootOmega) / 3) * cubeRootOmega_sq_add_self_add_one +
      (8 : ℂ) * cubeRootOmega_cubed
  have hFb' : subFermatPointB A B C = (20 + 4 * cubeRootOmega) / 21 := by
    rw [hFb]; apply div_eq_iff (by rwa [hF1, sub_zero, sub_zero] at hca) |>.mpr; dsimp [C, A]
    linear_combination (-(4 : ℂ) / 21) * cubeRootOmega_sq_add_self_add_one +
      ((16 : ℂ) / 21) * cubeRootOmega_cubed
  have hFc' : subFermatPointC A B C = (4 - 2 * cubeRootOmega) / 7 := by
    rw [hFc]; apply div_eq_iff (by rwa [hF1, sub_zero, sub_zero] at hab) |>.mpr; dsimp [A, B]
    linear_combination (-(4 : ℂ) / 7) * cubeRootOmega_sq_add_self_add_one
  have hD_eq : complexCircumDet (subFermatPointA A B C) (subFermatPointB A B C)
      (subFermatPointC A B C) = (16 + 32 * cubeRootOmega) / 21 := by
    rw [complexCircumDet_def, hFa', hFb', hFc']
    simp only [map_div₀, map_sub, map_add, map_mul, map_ofNat, star_cubeRootOmega]
    linear_combination ((32 - 48 * cubeRootOmega) / 21) * cubeRootOmega_sq_add_self_add_one +
      ((16 : ℂ) / 7) * cubeRootOmega_cubed
  have hD : complexCircumDet (subFermatPointA A B C) (subFermatPointB A B C)
      (subFermatPointC A B C) ≠ 0 := fun h ↦ by
    have h3 : (16 : ℂ) / 7 = 0 := by
      linear_combination (-1 - 2 * cubeRootOmega) * (hD_eq.symm.trans h) +
        ((64 : ℂ) / 21) * cubeRootOmega_sq_add_self_add_one
    norm_num at h3
  exact ⟨hu, hv, hbc, hca, hab, habc, hD,
    (example2_secondFermat_cospherical hv hbc hca hab habc hD).2⟩

/-! ### Section 3: Orientation-Independent Geometric Example 2 & Interior Witness -/

/-- `secondFermatPointGeom` is invariant under cyclic permutation of $(A, B, C)$. -/
theorem secondFermatPointGeom_cycle (A B C : ℂ) :
    secondFermatPointGeom B C A = secondFermatPointGeom A B C := by
  rw [secondFermatPointGeom_def, secondFermatPointGeom_def, ← signedCross_sub_cycle A B C,
    secondFermatPointComplex_cycle, firstFermatPointComplex_cycle]

/-- For non-collinear $A, B, C$, `secondFermatPointGeom` is invariant under swapping $B$ and $C$. -/
theorem secondFermatPointGeom_swap {A B C : ℂ} (hne : ¬Collinear ℝ ({A, B, C} : Set ℂ)) :
    secondFermatPointGeom A C B = secondFermatPointGeom A B C := by
  have hnz : signedCross (B - A) (C - A) ≠ 0 :=
    (not_collinear_iff_signedCross_ne_zero A B C).mp hne
  rw [secondFermatPointGeom_def, secondFermatPointGeom_def, signedCross_sub_swap]
  rcases lt_or_gt_of_ne hnz with hneg | hpos
  · have h1 : ¬0 < signedCross (B - A) (C - A) := not_lt.mpr (le_of_lt hneg)
    have h2 : 0 < -signedCross (B - A) (C - A) := neg_pos.mpr hneg
    rw [ite_eq_left_iff.mpr (fun h ↦ (h h2).elim), ite_eq_right_iff.mpr (fun h ↦ (h1 h).elim),
      secondFermatPointComplex_swap]
  · have h1 : ¬0 < -signedCross (B - A) (C - A) := not_lt.mpr (le_of_lt (neg_lt_zero.mpr hpos))
    rw [ite_eq_right_iff.mpr (fun h ↦ (h1 h).elim), ite_eq_left_iff.mpr (fun h ↦ (h hpos).elim),
      firstFermatPointComplex_swap]

/-- For any non-collinear, non-equilateral triangle $ABC$ (of either orientation),
`secondFermatPointGeom A B C` lies on all three inward Fermat lines. -/
theorem secondFermatPointGeom_mem_inwardFermatLines {A B C : ℂ}
    (hne : ¬Collinear ℝ ({A, B, C} : Set ℂ))
    (hnotEq : ¬(dist A B = dist B C ∧ dist B C = dist C A)) :
    secondFermatPointGeom A B C ∈ line[ℝ, A, sameHalfPlaneEquilateralVertex A B C] ∧
      secondFermatPointGeom A B C ∈ line[ℝ, B, sameHalfPlaneEquilateralVertex B C A] ∧
      secondFermatPointGeom A B C ∈ line[ℝ, C, sameHalfPlaneEquilateralVertex C A B] := by
  have hnz : signedCross (B - A) (C - A) ≠ 0 :=
    (not_collinear_iff_signedCross_ne_zero A B C).mp hne
  rcases lt_or_gt_of_ne hnz with hneg | hpos
  · have h1 : ¬0 < signedCross (B - A) (C - A) := not_lt.mpr (le_of_lt hneg)
    have h2 : ¬0 < signedCross (C - B) (A - B) := by rwa [← signedCross_sub_cycle]
    have h3 : ¬0 < signedCross (A - C) (B - C) := by rwa [← signedCross_sub_cycle]
    have hv : fourierModeNeg A B C ≠ 0 := by
      intro hv0
      have hu' : fourierModePos A C B = 0 := by rw [fourierModePos_swap, hv0]
      obtain ⟨⟨hAC, hCB⟩, _⟩ := equilateral_and_dist_center_of_fourierModePos_eq_zero hu'
      rw [dist_comm A C, dist_comm C B] at hAC
      rw [dist_comm C B, dist_comm B A] at hCB
      exact hnotEq ⟨hCB.symm, hAC.symm⟩
    rw [secondFermatPointGeom_def, ite_eq_right_iff.mpr (fun h ↦ (h1 h).elim),
      sameHalfPlaneEquilateralVertex_def, ite_eq_right_iff.mpr (fun h ↦ (h1 h).elim),
      sameHalfPlaneEquilateralVertex_def, ite_eq_right_iff.mpr (fun h ↦ (h2 h).elim),
      sameHalfPlaneEquilateralVertex_def, ite_eq_right_iff.mpr (fun h ↦ (h3 h).elim)]
    exact firstFermatPointComplex_mem_fermatLines hv
  · have h2 : 0 < signedCross (C - B) (A - B) := by rwa [← signedCross_sub_cycle]
    have h3 : 0 < signedCross (A - C) (B - C) := by rwa [← signedCross_sub_cycle]
    have hu : fourierModePos A B C ≠ 0 := fun hu0 ↦
      hnotEq (equilateral_and_dist_center_of_fourierModePos_eq_zero hu0).1
    rw [secondFermatPointGeom_def, ite_eq_left_iff.mpr (fun h ↦ (h hpos).elim),
      sameHalfPlaneEquilateralVertex_def, ite_eq_left_iff.mpr (fun h ↦ (h hpos).elim),
      sameHalfPlaneEquilateralVertex_def, ite_eq_left_iff.mpr (fun h ↦ (h h2).elim),
      sameHalfPlaneEquilateralVertex_def, ite_eq_left_iff.mpr (fun h ↦ (h h3).elim)]
    exact secondFermatPointComplex_mem_fermatLines hu

private lemma complexCircumDet_swap_23 (w₁ w₂ w₃ : ℂ) :
    complexCircumDet w₁ w₃ w₂ = -complexCircumDet w₁ w₂ w₃ := by
  rw [complexCircumDet_def, complexCircumDet_def]; ring

private lemma add_ne_zero_of_signedCross_ne_zero {u v : ℂ} (h : signedCross u v ≠ 0) :
    u + v ≠ 0 := by
  intro hsum
  apply h
  have hv : v = -u := eq_neg_of_add_eq_zero_right hsum
  rw [hv, signedCross_eq]
  simp
  ring

/-- **Orientation-independent Example 2 (`main.tex` line 125)**: For any non-collinear triangle
$ABC$ (counterclockwise or clockwise) whose geometric first Fermat point
$F_1 = \mathrm{firstFermatPointGeom}(A, B, C)$ lies strictly inside $ABC$ (in the same open
half-plane as each opposite vertex with respect to each side), under the nondegeneracy hypotheses
($F_1$ differs from the centroid and $F_a, F_b, F_c$ are not collinear), the geometric second
Fermat points $F_a, F_b, F_c$ of $F_1 B C, F_1 A C, F_1 A B$ are concyclic with the geometric
second Fermat point $F_2$ of $ABC$. -/
theorem example2_secondFermatGeom_concyclic {A B C : ℂ}
    (hne : ¬Collinear ℝ ({A, B, C} : Set ℂ))
    (hInA : SameOpenHalfPlane B C (firstFermatPointGeom A B C) A)
    (hInB : SameOpenHalfPlane C A (firstFermatPointGeom A B C) B)
    (hInC : SameOpenHalfPlane A B (firstFermatPointGeom A B C) C)
    (habc : A - firstFermatPointGeom A B C + (B - firstFermatPointGeom A B C) +
      (C - firstFermatPointGeom A B C) ≠ 0)
    (hD : complexCircumDet
      (secondFermatPointGeom (firstFermatPointGeom A B C) B C)
      (secondFermatPointGeom (firstFermatPointGeom A B C) A C)
      (secondFermatPointGeom (firstFermatPointGeom A B C) A B) ≠ 0) :
    let F₁ := firstFermatPointGeom A B C
    EuclideanGeometry.Concyclic
      ({secondFermatPointGeom F₁ B C, secondFermatPointGeom F₁ A C,
        secondFermatPointGeom F₁ A B, secondFermatPointGeom A B C} : Set ℂ) := by
  intro F₁
  have hnz : signedCross (B - A) (C - A) ≠ 0 :=
    (not_collinear_iff_signedCross_ne_zero A B C).mp hne
  have hsA : signedCross (C - B) (A - B) = signedCross (B - A) (C - A) :=
    (signedCross_sub_cycle A B C).symm
  have hsB : signedCross (A - C) (B - C) = signedCross (B - A) (C - A) := by
    rw [← signedCross_sub_cycle B C A, hsA]
  have hF1A : signedCross (C - B) (F₁ - B) = signedCross (B - F₁) (C - F₁) :=
    (signedCross_sub_cycle F₁ B C).symm
  have hF1B : signedCross (A - C) (F₁ - C) = signedCross (C - F₁) (A - F₁) :=
    (signedCross_sub_cycle F₁ C A).symm
  have hF1C : signedCross (B - A) (F₁ - A) = signedCross (A - F₁) (B - F₁) :=
    (signedCross_sub_cycle F₁ A B).symm
  rw [sameOpenHalfPlane_iff, hsA, hF1A] at hInA
  rw [sameOpenHalfPlane_iff, hsB, hF1B] at hInB
  rw [sameOpenHalfPlane_iff, hF1C] at hInC
  have hbc : B - F₁ + (C - F₁) ≠ 0 :=
    add_ne_zero_of_signedCross_ne_zero (left_ne_zero_of_mul (ne_of_gt hInA))
  have hca : C - F₁ + (A - F₁) ≠ 0 :=
    add_ne_zero_of_signedCross_ne_zero (left_ne_zero_of_mul (ne_of_gt hInB))
  have hab : A - F₁ + (B - F₁) ≠ 0 :=
    add_ne_zero_of_signedCross_ne_zero (left_ne_zero_of_mul (ne_of_gt hInC))
  rcases lt_or_gt_of_ne hnz with hneg | hpos
  · have h1 : ¬0 < signedCross (B - A) (C - A) := not_lt.mpr (le_of_lt hneg)
    have hF1 : F₁ = firstFermatPointComplex A C B := by
      dsimp [F₁]
      rw [firstFermatPointGeom_def, ite_eq_right_iff.mpr (fun h ↦ (h1 h).elim),
        firstFermatPointComplex_swap]
    have hF2 : secondFermatPointGeom A B C = secondFermatPointComplex A C B := by
      rw [secondFermatPointGeom_def, ite_eq_right_iff.mpr (fun h ↦ (h1 h).elim),
        secondFermatPointComplex_swap]
    have hnegA : ¬0 < signedCross (B - F₁) (C - F₁) := not_lt.mpr (le_of_lt (by nlinarith))
    have hnegB : signedCross (C - F₁) (A - F₁) < 0 := by nlinarith
    have hnegC : ¬0 < signedCross (A - F₁) (B - F₁) := not_lt.mpr (le_of_lt (by nlinarith))
    have hposB' : 0 < signedCross (A - F₁) (C - F₁) := by
      rw [signedCross_sub_swap]; linarith
    have hFa : secondFermatPointGeom F₁ B C = subFermatPointA A C B := by
      rw [secondFermatPointGeom_def, ite_eq_right_iff.mpr (fun h ↦ (hnegA h).elim),
        firstFermatPointComplex_swap, hF1, subFermatPointA_def]
    have hFb : secondFermatPointGeom F₁ A C = subFermatPointC A C B := by
      rw [secondFermatPointGeom_def, ite_eq_left_iff.mpr (fun h ↦ (h hposB').elim),
        ← secondFermatPointComplex_cycle F₁ A C, hF1, subFermatPointC_def]
    have hFc : secondFermatPointGeom F₁ A B = subFermatPointB A C B := by
      rw [secondFermatPointGeom_def, ite_eq_right_iff.mpr (fun h ↦ (hnegC h).elim),
        firstFermatPointComplex_swap, secondFermatPointComplex_cycle A F₁ B, hF1,
        subFermatPointB_def]
    have hv' : fourierModeNeg A C B ≠ 0 := by
      rw [fourierModeNeg_swap]
      exact fourierModePos_ne_zero_of_signedCross_lt_zero hneg
    have hD' : complexCircumDet (subFermatPointA A C B) (subFermatPointB A C B)
        (subFermatPointC A C B) ≠ 0 := by
      rw [hFa, hFb, hFc, complexCircumDet_swap_23] at hD
      exact neg_ne_zero.mp hD
    have hbc' : C - firstFermatPointComplex A C B + (B - firstFermatPointComplex A C B) ≠ 0 := by
      rw [← hF1, add_comm]; exact hbc
    have hca' : B - firstFermatPointComplex A C B + (A - firstFermatPointComplex A C B) ≠ 0 := by
      rw [← hF1, add_comm]; exact hab
    have hab' : A - firstFermatPointComplex A C B + (C - firstFermatPointComplex A C B) ≠ 0 := by
      rw [← hF1, add_comm]; exact hca
    have habc' : A - firstFermatPointComplex A C B + (C - firstFermatPointComplex A C B) +
        (B - firstFermatPointComplex A C B) ≠ 0 := by
      rw [← hF1]; convert habc using 1; ring
    have hset :
        ({secondFermatPointGeom F₁ B C, secondFermatPointGeom F₁ A C,
          secondFermatPointGeom F₁ A B, secondFermatPointGeom A B C} : Set ℂ) =
        {subFermatPointA A C B, subFermatPointB A C B,
          subFermatPointC A C B, secondFermatPointComplex A C B} := by
      rw [hFa, hFb, hFc, hF2]; ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rw [hset]
    exact example2_secondFermat_concyclic hv' hbc' hca' hab' habc' hD'
  · have hF1 : F₁ = firstFermatPointComplex A B C := by
      dsimp [F₁]; rw [firstFermatPointGeom_def, ite_eq_left_iff.mpr (fun h ↦ (h hpos).elim)]
    have hF2 : secondFermatPointGeom A B C = secondFermatPointComplex A B C := by
      rw [secondFermatPointGeom_def, ite_eq_left_iff.mpr (fun h ↦ (h hpos).elim)]
    have hposA : 0 < signedCross (B - F₁) (C - F₁) := by nlinarith
    have hposB : 0 < signedCross (C - F₁) (A - F₁) := by nlinarith
    have hposC : 0 < signedCross (A - F₁) (B - F₁) := by nlinarith
    have hnegB' : ¬0 < signedCross (A - F₁) (C - F₁) := by
      rw [signedCross_sub_swap]; linarith
    have hFa : secondFermatPointGeom F₁ B C = subFermatPointA A B C := by
      rw [secondFermatPointGeom_def, ite_eq_left_iff.mpr (fun h ↦ (h hposA).elim), hF1,
        subFermatPointA_def]
    have hFb : secondFermatPointGeom F₁ A C = subFermatPointB A B C := by
      rw [secondFermatPointGeom_def, ite_eq_right_iff.mpr (fun h ↦ (hnegB' h).elim),
        firstFermatPointComplex_swap, secondFermatPointComplex_cycle A F₁ C, hF1,
        subFermatPointB_def]
    have hFc : secondFermatPointGeom F₁ A B = subFermatPointC A B C := by
      rw [secondFermatPointGeom_def, ite_eq_left_iff.mpr (fun h ↦ (h hposC).elim),
        ← secondFermatPointComplex_cycle F₁ A B, hF1, subFermatPointC_def]
    have hv : fourierModeNeg A B C ≠ 0 :=
      fourierModeNeg_ne_zero_of_isPosOrientedTriangle ((isPosOrientedTriangle_iff A B C).mpr hpos)
    rw [hFa, hFb, hFc] at hD
    have hbc' : B - firstFermatPointComplex A B C + (C - firstFermatPointComplex A B C) ≠ 0 := by
      rwa [← hF1]
    have hca' : C - firstFermatPointComplex A B C + (A - firstFermatPointComplex A B C) ≠ 0 := by
      rwa [← hF1]
    have hab' : A - firstFermatPointComplex A B C + (B - firstFermatPointComplex A B C) ≠ 0 := by
      rwa [← hF1]
    have habc' : A - firstFermatPointComplex A B C + (B - firstFermatPointComplex A B C) +
        (C - firstFermatPointComplex A B C) ≠ 0 := by
      rwa [← hF1]
    rw [hFa, hFb, hFc, hF2]
    exact example2_secondFermat_concyclic hv hbc' hca' hab' habc' hD

/-- Concrete interior-Fermat-point non-vacuity witness for **Example 2**: on the positively
oriented, non-equilateral triangle $(A, B, C) = (1, 2\omega, 4\omega^2)$, the geometric first
Fermat point is $F_1 = 0$, which lies strictly inside $\triangle ABC$ (`SameOpenHalfPlane` on all
three sides), so all three subtriangles $F_1 B C, F_1 C A, F_1 A B$ are positively oriented and all
hypotheses and conclusions of `example2_secondFermatGeom_concyclic` hold jointly. -/
theorem exists_interior_witness_example2 :
    let A : ℂ := 1
    let B : ℂ := 2 * cubeRootOmega
    let C : ℂ := 4 * cubeRootOmega ^ 2
    let F₁ := firstFermatPointGeom A B C
    IsPosOrientedTriangle A B C ∧
      ¬Collinear ℝ ({A, B, C} : Set ℂ) ∧
      fourierModePos A B C ≠ 0 ∧
      F₁ = 0 ∧
      SameOpenHalfPlane B C F₁ A ∧
      SameOpenHalfPlane C A F₁ B ∧
      SameOpenHalfPlane A B F₁ C ∧
      A - F₁ + (B - F₁) + (C - F₁) ≠ 0 ∧
      complexCircumDet (secondFermatPointGeom F₁ B C) (secondFermatPointGeom F₁ A C)
        (secondFermatPointGeom F₁ A B) ≠ 0 ∧
      EuclideanGeometry.Concyclic
        ({secondFermatPointGeom F₁ B C, secondFermatPointGeom F₁ A C,
          secondFermatPointGeom F₁ A B, secondFermatPointGeom A B C} : Set ℂ) := by
  intro A B C F₁
  have hs3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hcrossABC : signedCross (B - A) (C - A) = 7 * Real.sqrt 3 := by
    dsimp [A, B, C]; rw [signedCross_eq]
    simp [cubeRootOmega_sq_eq]; ring
  have hpos_gt : 0 < signedCross (B - A) (C - A) := by rw [hcrossABC]; positivity
  have hpos : IsPosOrientedTriangle A B C := (isPosOrientedTriangle_iff A B C).mpr hpos_gt
  have hne : ¬Collinear ℝ ({A, B, C} : Set ℂ) :=
    (not_collinear_iff_signedCross_ne_zero A B C).mpr (ne_of_gt hpos_gt)
  have hv_eq : fourierModeNeg A B C = 7 := by
    dsimp [A, B, C]; rw [fourierModeNeg_def]; linear_combination (6 : ℂ) * cubeRootOmega_cubed
  have hv : fourierModeNeg A B C ≠ 0 := by rw [hv_eq]; norm_num
  have hu_eq : fourierModePos A B C = -1 + 2 * cubeRootOmega := by
    dsimp [A, B, C]; rw [fourierModePos_def]
    linear_combination (4 * cubeRootOmega) * cubeRootOmega_cubed +
      (2 : ℂ) * cubeRootOmega_sq_add_self_add_one
  have hu : fourierModePos A B C ≠ 0 := fun h ↦ by
    have h7 : (7 : ℂ) = 0 := by
      linear_combination (-3 - 2 * cubeRootOmega) * (hu_eq.symm.trans h) +
        (4 : ℂ) * cubeRootOmega_sq_add_self_add_one
    norm_num at h7
  have hF1c : firstFermatPointComplex A B C = 0 := by
    rw [firstFermatPointComplex_def, triangleCenterComplex_def, hv_eq, hu_eq]; dsimp [A, B, C]
    simp only [map_add, map_neg, map_one, map_mul, map_ofNat, star_cubeRootOmega]
    linear_combination ((2 : ℂ) / 3) * cubeRootOmega_sq_add_self_add_one
  have hF1 : F₁ = 0 := by
    dsimp [F₁]
    rw [firstFermatPointGeom_def, ite_eq_left_iff.mpr (fun h ↦ (h hpos_gt).elim), hF1c]
  have hcrossA : signedCross (B - F₁) (C - F₁) = 4 * Real.sqrt 3 := by
    rw [hF1]; dsimp [B, C]; rw [signedCross_eq]; simp [cubeRootOmega_sq_eq]; ring
  have hcrossB : signedCross (C - F₁) (A - F₁) = 2 * Real.sqrt 3 := by
    rw [hF1]; dsimp [C, A]; rw [signedCross_eq]; simp [cubeRootOmega_sq_eq]; ring
  have hcrossC : signedCross (A - F₁) (B - F₁) = Real.sqrt 3 := by
    rw [hF1]; dsimp [A, B]; rw [signedCross_eq]; simp; ring
  have hInA : SameOpenHalfPlane B C F₁ A := by
    rw [sameOpenHalfPlane_iff, ← signedCross_sub_cycle F₁ B C, ← signedCross_sub_cycle A B C,
      hcrossA, hcrossABC]
    positivity
  have hInB : SameOpenHalfPlane C A F₁ B := by
    rw [sameOpenHalfPlane_iff, ← signedCross_sub_cycle F₁ C A, ← signedCross_sub_cycle B C A,
      ← signedCross_sub_cycle A B C, hcrossB, hcrossABC]
    positivity
  have hInC : SameOpenHalfPlane A B F₁ C := by
    rw [sameOpenHalfPlane_iff, ← signedCross_sub_cycle F₁ A B, hcrossC, hcrossABC]
    positivity
  have hbc : B + C ≠ 0 := by
    have h := add_ne_zero_of_signedCross_ne_zero (by rw [hcrossA]; positivity :
      signedCross (B - F₁) (C - F₁) ≠ 0)
    rwa [hF1, sub_zero, sub_zero] at h
  have hca : C + A ≠ 0 := by
    have h := add_ne_zero_of_signedCross_ne_zero (by rw [hcrossB]; positivity :
      signedCross (C - F₁) (A - F₁) ≠ 0)
    rwa [hF1, sub_zero, sub_zero] at h
  have hab : A + B ≠ 0 := by
    have h := add_ne_zero_of_signedCross_ne_zero (by rw [hcrossC]; positivity :
      signedCross (A - F₁) (B - F₁) ≠ 0)
    rwa [hF1, sub_zero, sub_zero] at h
  have habc : A - F₁ + (B - F₁) + (C - F₁) ≠ 0 := by
    rw [hF1, sub_zero, sub_zero, sub_zero]; intro h
    have h7 : (7 : ℂ) = 0 := by
      dsimp [A, B, C] at h
      linear_combination (-1 + 2 * cubeRootOmega) * h - (8 : ℂ) * cubeRootOmega_cubed
    norm_num at h7
  have hbc0 : B - firstFermatPointComplex A B C + (C - firstFermatPointComplex A B C) ≠ 0 := by
    rwa [hF1c, sub_zero, sub_zero]
  have hca0 : C - firstFermatPointComplex A B C + (A - firstFermatPointComplex A B C) ≠ 0 := by
    rwa [hF1c, sub_zero, sub_zero]
  have hab0 : A - firstFermatPointComplex A B C + (B - firstFermatPointComplex A B C) ≠ 0 := by
    rwa [hF1c, sub_zero, sub_zero]
  have habc0 : A - firstFermatPointComplex A B C + (B - firstFermatPointComplex A B C) +
      (C - firstFermatPointComplex A B C) ≠ 0 := by
    have hFeq : firstFermatPointComplex A B C = F₁ := hF1c.trans hF1.symm
    rwa [hFeq]
  obtain ⟨hFa, hFb, hFc, _⟩ := fermatRelative_harmonic_formulas hv hbc0 hca0 hab0 habc0
  rw [hF1c, sub_zero, sub_zero, sub_zero] at hFa hFb hFc
  have hFa' : subFermatPointA A B C = (-4 + 4 * cubeRootOmega) / 3 := by
    rw [hFa]; apply div_eq_iff hbc |>.mpr; dsimp [B, C]
    linear_combination ((8 : ℂ) / 3 * cubeRootOmega) * cubeRootOmega_sq_add_self_add_one
  have hFb' : subFermatPointB A B C = (12 - 4 * cubeRootOmega) / 13 := by
    rw [hFb]; apply div_eq_iff hca |>.mpr; dsimp [C, A]
    linear_combination ((4 : ℂ) / 13) * cubeRootOmega_sq_add_self_add_one +
      ((16 : ℂ) / 13) * cubeRootOmega_cubed
  have hFc' : subFermatPointC A B C = (4 + 2 * cubeRootOmega) / 3 := by
    rw [hFc]; apply div_eq_iff hab |>.mpr; dsimp [A, B]
    linear_combination (-(4 : ℂ) / 3) * cubeRootOmega_sq_add_self_add_one
  have hposA : 0 < signedCross (B - F₁) (C - F₁) := by rw [hcrossA]; positivity
  have hposB : 0 < signedCross (C - F₁) (A - F₁) := by rw [hcrossB]; positivity
  have hposC : 0 < signedCross (A - F₁) (B - F₁) := by rw [hcrossC]; positivity
  have hnegB' : ¬0 < signedCross (A - F₁) (C - F₁) := by
    rw [signedCross_sub_swap]; linarith
  have hFaG : secondFermatPointGeom F₁ B C = subFermatPointA A B C := by
    rw [secondFermatPointGeom_def, ite_eq_left_iff.mpr (fun h ↦ (h hposA).elim), hF1, ← hF1c,
      subFermatPointA_def]
  have hFbG : secondFermatPointGeom F₁ A C = subFermatPointB A B C := by
    rw [secondFermatPointGeom_def, ite_eq_right_iff.mpr (fun h ↦ (hnegB' h).elim),
      firstFermatPointComplex_swap, secondFermatPointComplex_cycle A F₁ C, hF1, ← hF1c,
      subFermatPointB_def]
  have hFcG : secondFermatPointGeom F₁ A B = subFermatPointC A B C := by
    rw [secondFermatPointGeom_def, ite_eq_left_iff.mpr (fun h ↦ (h hposC).elim),
      ← secondFermatPointComplex_cycle F₁ A B, hF1, ← hF1c, subFermatPointC_def]
  have hD_eq : complexCircumDet (secondFermatPointGeom F₁ B C) (secondFermatPointGeom F₁ A C)
      (secondFermatPointGeom F₁ A B) = (112 + 224 * cubeRootOmega) / 39 := by
    rw [hFaG, hFbG, hFcG, complexCircumDet_def, hFa', hFb', hFc']
    simp only [map_div₀, map_sub, map_add, map_mul, map_neg, map_ofNat, star_cubeRootOmega]
    linear_combination ((-64 - 48 * cubeRootOmega) / 39) * cubeRootOmega_sq_add_self_add_one +
      ((16 : ℂ) / 13) * cubeRootOmega_cubed
  have hD : complexCircumDet (secondFermatPointGeom F₁ B C) (secondFermatPointGeom F₁ A C)
      (secondFermatPointGeom F₁ A B) ≠ 0 := fun h ↦ by
    have h112 : (112 : ℂ) / 13 = 0 := by
      linear_combination (-1 - 2 * cubeRootOmega) * (hD_eq.symm.trans h) +
        ((448 : ℂ) / 39) * cubeRootOmega_sq_add_self_add_one
    norm_num at h112
  exact ⟨hpos, hne, hu, hF1, hInA, hInB, hInC, habc, hD,
    example2_secondFermatGeom_concyclic hne hInA hInB hInC habc hD⟩

/-- For any triangle $ABC$ with `fourierModePos A B C ≠ 0`, the second Fermat point $F_2$ lies at
distance $\|v\| / 3$ from the centroid $G$ — matching the circumradius of an equilateral triangle
(and of its regular hexagon) as `fourierModePos A B C → 0` (`main.tex` line 125). -/
theorem dist_secondFermatPoint_center {A B C : ℂ} (hu : fourierModePos A B C ≠ 0) :
    dist (secondFermatPointComplex A B C) (triangleCenterComplex A B C) =
      ‖fourierModeNeg A B C‖ / 3 := by
  have hu' : ‖fourierModePos A B C‖ ≠ 0 := norm_ne_zero_iff.mpr hu
  rw [dist_eq_norm, secondFermatPointComplex_def, sub_sub_cancel_left, norm_neg, norm_div,
    norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj, Complex.norm_ofNat]
  field_simp [hu']

private lemma reflection_center_across_side {G X Y Z : ℂ}
    (hsum : X + Y + Z = 3 * G) (horth : ⟪X - G, Y - Z⟫ = 0) :
    Y + Z - G = EuclideanGeometry.reflection line[ℝ, Y, Z] G := by
  set M : ℂ := midpoint ℝ Y Z
  have hM_eq : M = (Y + Z) / 2 := by
    dsimp [M]; rw [midpoint_eq_smul_add, invOf_eq_inv, Complex.real_smul]; push_cast; ring
  have hM : M ∈ line[ℝ, Y, Z] := by
    have hline : M = AffineMap.lineMap Y Z (1 / 2 : ℝ) := by
      rw [hM_eq, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, Complex.real_smul]
      push_cast; ring
    rw [hline]
    exact AffineMap.lineMap_mem_affineSpan_pair _ _ _
  have hGM : G -ᵥ M = (X - G) / 2 := by
    change G - M = (X - G) / 2; rw [hM_eq]; linear_combination -(1 / 2 : ℂ) * hsum
  have hv : G -ᵥ M ∈ (line[ℝ, Y, Z]).directionᗮ := by
    rw [direction_affineSpan, vectorSpan_pair, Submodule.mem_orthogonal_singleton_iff_inner_right,
      real_inner_comm, hGM, vsub_eq_sub, div_eq_inv_mul]
    have hsmul : (2 : ℂ)⁻¹ * (X - G) = ((2 : ℝ)⁻¹ : ℝ) • (X - G) := by
      rw [Complex.real_smul]; push_cast; rfl
    rw [hsmul, inner_smul_left, horth, mul_zero]
  have hrefl : EuclideanGeometry.reflection line[ℝ, Y, Z] ((G -ᵥ M) +ᵥ M) = -(G -ᵥ M) +ᵥ M :=
    EuclideanGeometry.reflection_orthogonal_vadd hM hv
  rw [vsub_vadd] at hrefl
  rw [hrefl]
  change Y + Z - G = -(G - M) + M
  rw [hM_eq]; ring

/-- **Example 2, Undeformed Equilateral Case (`main.tex` line 125)**: When $ABC$ is a positively
oriented equilateral triangle (`fourierModePos A B C = 0`, `fourierModeNeg A B C ≠ 0`),
1. the first Fermat point $F_1$ (both `firstFermatPointComplex` and `firstFermatPointGeom`)
   coincides with the center $G$ of $ABC$;
2. the subtriangle second Fermat points $F_a, F_b, F_c$ (both `subFermatPoint*` and
   `secondFermatPointGeom`) coincide with $B + C - G, C + A - G, A + B - G$, and equal the
   Euclidean reflections of $G$ across the sides `line[ℝ, B, C]`, `line[ℝ, A, C]`, `line[ℝ, A, B]`;
3. the alternating 6-gon $(A, F_c, B, F_a, C, F_b)$ equals `equilateralHexagonComplex A B C`, is
   equilateral (`Polygon.IsEquilateral`), and all six vertices lie on the circumcircle of $ABC$
   (centered at $G$ of radius $\|v\| / 3$, matching `dist_secondFermatPoint_center`). -/
theorem example2_undeformed_equilateral_hexagon {A B C : ℂ}
    (hu : fourierModePos A B C = 0) (hv : fourierModeNeg A B C ≠ 0) :
    let G := triangleCenterComplex A B C
    let F₁ := firstFermatPointComplex A B C
    (F₁ = G ∧ firstFermatPointGeom A B C = G) ∧
      (subFermatPointA A B C = B + C - G ∧
        subFermatPointB A B C = C + A - G ∧
        subFermatPointC A B C = A + B - G) ∧
      (secondFermatPointGeom F₁ B C = B + C - G ∧
        secondFermatPointGeom F₁ A C = C + A - G ∧
        secondFermatPointGeom F₁ A B = A + B - G) ∧
      (B + C - G = EuclideanGeometry.reflection line[ℝ, B, C] G ∧
        C + A - G = EuclideanGeometry.reflection line[ℝ, A, C] G ∧
        A + B - G = EuclideanGeometry.reflection line[ℝ, A, B] G) ∧
      equilateralHexagonComplex A B C =
        ⟨![A, subFermatPointC A B C, B, subFermatPointA A B C, C, subFermatPointB A B C]⟩ ∧
      (equilateralHexagonComplex A B C).IsEquilateral ∧
      (∀ i : Fin 6, dist (equilateralHexagonComplex A B C i) G = ‖fourierModeNeg A B C‖ / 3) ∧
      (dist A G = ‖fourierModeNeg A B C‖ / 3 ∧
        dist B G = ‖fourierModeNeg A B C‖ / 3 ∧
        dist C G = ‖fourierModeNeg A B C‖ / 3) := by
  intro G F₁
  set v := fourierModeNeg A B C
  have hsum : A + B + C = 3 * G := by dsimp [G]; rw [triangleCenterComplex_def]; ring
  have hpos_gt : 0 < signedCross (B - A) (C - A) := by
    have hsq := norm_sq_fourierModeNeg_sub_pos A B C
    rw [hu, norm_zero, zero_pow two_ne_zero, sub_zero] at hsq
    have hvpos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
    have hs3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    nlinarith
  have hF1 : firstFermatPointComplex A B C = G := by
    dsimp [G]; rw [firstFermatPointComplex_def, hu, map_zero, mul_zero, zero_div, sub_zero]
  have hF1g : firstFermatPointGeom A B C = G := by
    rw [firstFermatPointGeom_def, ite_eq_left_iff.mpr (fun h ↦ (h hpos_gt).elim), hF1]
  have hAG : A - G = v / 3 := by
    dsimp [G, v]; rw [triangleCenterComplex_def, fourierModeNeg_def]
    have hu' := hu; rw [fourierModePos_def] at hu'
    linear_combination (1 / 3 : ℂ) * hu' - ((B + C) / 3) * cubeRootOmega_sq_add_self_add_one
  have hBG : B - G = cubeRootOmega * v / 3 := by
    dsimp [G, v]; rw [triangleCenterComplex_def, fourierModeNeg_def]
    have hu' := hu; rw [fourierModePos_def] at hu'
    linear_combination (cubeRootOmega ^ 2 / 3) * hu' -
      ((A + C) / 3) * cubeRootOmega_sq_add_self_add_one -
      ((2 * B + cubeRootOmega * C) / 3) * cubeRootOmega_cubed
  have hCG : C - G = cubeRootOmega ^ 2 * v / 3 := by
    dsimp [G, v]; rw [triangleCenterComplex_def, fourierModeNeg_def]
    have hu' := hu; rw [fourierModePos_def] at hu'
    linear_combination (cubeRootOmega / 3) * hu' -
      ((A + B) / 3) * cubeRootOmega_sq_add_self_add_one -
      ((2 * C + cubeRootOmega * B) / 3) * cubeRootOmega_cubed
  have hdenA : cubeRootOmega * v / 3 + cubeRootOmega ^ 2 * v / 3 ≠ 0 := by
    have heq : cubeRootOmega * v / 3 + cubeRootOmega ^ 2 * v / 3 = -v / 3 := by
      linear_combination (v / 3) * cubeRootOmega_sq_add_self_add_one
    rw [heq]; exact div_ne_zero (neg_ne_zero.mpr hv) (by norm_num)
  have hdenB : cubeRootOmega ^ 2 * v / 3 + v / 3 ≠ 0 := by
    have heq : cubeRootOmega ^ 2 * v / 3 + v / 3 = -cubeRootOmega * v / 3 := by
      linear_combination (v / 3) * cubeRootOmega_sq_add_self_add_one
    rw [heq]; exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr cubeRootOmega_ne_zero) hv)
      (by norm_num)
  have hdenC : v / 3 + cubeRootOmega * v / 3 ≠ 0 := by
    have heq : v / 3 + cubeRootOmega * v / 3 = -cubeRootOmega ^ 2 * v / 3 := by
      linear_combination (v / 3) * cubeRootOmega_sq_add_self_add_one
    rw [heq]; exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr cubeRootOmega_sq_ne_zero) hv)
      (by norm_num)
  have hbc0 : B - firstFermatPointComplex A B C + (C - firstFermatPointComplex A B C) ≠ 0 := by
    rwa [hF1, hBG, hCG]
  have hca0 : C - firstFermatPointComplex A B C + (A - firstFermatPointComplex A B C) ≠ 0 := by
    rwa [hF1, hCG, hAG]
  have hab0 : A - firstFermatPointComplex A B C + (B - firstFermatPointComplex A B C) ≠ 0 := by
    rwa [hF1, hAG, hBG]
  obtain ⟨hFa_h, hFb_h, hFc_h⟩ := subFermatRelative_harmonic_formulas hv hbc0 hca0 hab0
  rw [hF1] at hFa_h hFb_h hFc_h
  have hFa : subFermatPointA A B C = B + C - G := by
    apply sub_eq_zero.mp
    have hsub : subFermatPointA A B C - (B + C - G) =
        (subFermatPointA A B C - G) - (-(A - G)) := by linear_combination -hsum
    rw [hsub, hFa_h, hAG, hBG, hCG]
    rw [sub_neg_eq_add, add_eq_zero_iff_eq_neg, div_eq_iff hdenA]
    linear_combination (v ^ 2 / 9) * cubeRootOmega_sq_add_self_add_one +
      (v ^ 2 / 9) * cubeRootOmega_cubed
  have hFb : subFermatPointB A B C = C + A - G := by
    apply sub_eq_zero.mp
    have hsub : subFermatPointB A B C - (C + A - G) =
        (subFermatPointB A B C - G) - (-(B - G)) := by linear_combination -hsum
    rw [hsub, hFb_h, hAG, hBG, hCG]
    rw [sub_neg_eq_add, add_eq_zero_iff_eq_neg, div_eq_iff hdenB]
    linear_combination (cubeRootOmega * v ^ 2 / 9) * cubeRootOmega_sq_add_self_add_one
  have hFc : subFermatPointC A B C = A + B - G := by
    apply sub_eq_zero.mp
    have hsub : subFermatPointC A B C - (A + B - G) =
        (subFermatPointC A B C - G) - (-(C - G)) := by linear_combination -hsum
    rw [hsub, hFc_h, hAG, hBG, hCG]
    rw [sub_neg_eq_add, add_eq_zero_iff_eq_neg, div_eq_iff hdenC]
    linear_combination (cubeRootOmega * v ^ 2 / 9) * cubeRootOmega_sq_add_self_add_one
  have hcross_sub : ∀ (z : ℂ), z ≠ 0 → 0 < signedCross z (cubeRootOmega * z) := fun z hz ↦ by
    rw [signedCross_def, mul_assoc, Complex.mul_conj,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, cubeRootOmega_im, mul_zero, zero_add]
    have hns : 0 < Complex.normSq z := Complex.normSq_pos.mpr hz
    have hs3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    positivity
  have hposA : 0 < signedCross (B - F₁) (C - F₁) := by
    dsimp [F₁]; rw [hF1, hBG, hCG]
    have h : cubeRootOmega ^ 2 * v / 3 = cubeRootOmega * (cubeRootOmega * v / 3) := by ring
    rw [h]; exact hcross_sub _ (div_ne_zero (mul_ne_zero cubeRootOmega_ne_zero hv) (by norm_num))
  have hposB : 0 < signedCross (C - F₁) (A - F₁) := by
    dsimp [F₁]; rw [hF1, hCG, hAG]
    have h : v / 3 = cubeRootOmega * (cubeRootOmega ^ 2 * v / 3) := by
      linear_combination -(v / 3) * cubeRootOmega_cubed
    rw [h]; exact hcross_sub _ (div_ne_zero (mul_ne_zero cubeRootOmega_sq_ne_zero hv) (by norm_num))
  have hposC : 0 < signedCross (A - F₁) (B - F₁) := by
    dsimp [F₁]; rw [hF1, hAG, hBG]
    have h : cubeRootOmega * v / 3 = cubeRootOmega * (v / 3) := by ring
    rw [h]; exact hcross_sub _ (div_ne_zero hv (by norm_num))
  have hnegB' : ¬0 < signedCross (A - F₁) (C - F₁) := by
    rw [signedCross_sub_swap]; linarith
  have hFaG : secondFermatPointGeom F₁ B C = B + C - G := by
    rw [secondFermatPointGeom_def, ite_eq_left_iff.mpr (fun h ↦ (h hposA).elim),
      ← subFermatPointA_def, hFa]
  have hFbG : secondFermatPointGeom F₁ A C = C + A - G := by
    rw [secondFermatPointGeom_def, ite_eq_right_iff.mpr (fun h ↦ (hnegB' h).elim),
      firstFermatPointComplex_swap, secondFermatPointComplex_cycle A F₁ C, ← subFermatPointB_def,
      hFb]
  have hFcG : secondFermatPointGeom F₁ A B = A + B - G := by
    rw [secondFermatPointGeom_def, ite_eq_left_iff.mpr (fun h ↦ (h hposC).elim),
      ← secondFermatPointComplex_cycle F₁ A B, ← subFermatPointC_def, hFc]
  have horth_mul : ∀ (z : ℂ), ⟪z, (cubeRootOmega - cubeRootOmega ^ 2) * z⟫ = 0 := fun z ↦ by
    rw [Complex.inner, mul_assoc, Complex.mul_conj, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero]
    simp [cubeRootOmega_sq_eq]
  have hreflA : B + C - G = EuclideanGeometry.reflection line[ℝ, B, C] G := by
    apply reflection_center_across_side hsum
    have hBC : B - C = (cubeRootOmega - cubeRootOmega ^ 2) * (A - G) := by
      have : B - C = (B - G) - (C - G) := by ring
      rw [this, hBG, hCG, hAG]; ring
    rw [hBC]; exact horth_mul _
  have hreflB : C + A - G = EuclideanGeometry.reflection line[ℝ, A, C] G := by
    have hsum' : B + A + C = 3 * G := by linear_combination hsum
    have hres : A + C - G = EuclideanGeometry.reflection line[ℝ, A, C] G := by
      apply reflection_center_across_side hsum'
      have hAC : A - C = (cubeRootOmega ^ 2 - cubeRootOmega) * (B - G) := by
        have : A - C = (A - G) - (C - G) := by ring
        rw [this, hAG, hBG, hCG]
        linear_combination -(v / 3) * cubeRootOmega_cubed
      have hAC' : A - C = -((cubeRootOmega - cubeRootOmega ^ 2) * (B - G)) := by
        rw [hAC]; ring
      rw [hAC', inner_neg_right, horth_mul, neg_zero]
    rwa [add_comm C A]
  have hreflC : A + B - G = EuclideanGeometry.reflection line[ℝ, A, B] G := by
    have hsum' : C + A + B = 3 * G := by linear_combination hsum
    apply reflection_center_across_side hsum'
    have hAB : A - B = (cubeRootOmega - cubeRootOmega ^ 2) * (C - G) := by
      have : A - B = (A - G) - (B - G) := by ring
      rw [this, hAG, hBG, hCG]
      linear_combination -(v / 3) * cubeRootOmega_cubed +
        (cubeRootOmega * v / 3) * cubeRootOmega_cubed
    rw [hAB]; exact horth_mul _
  have hhexEq : equilateralHexagonComplex A B C =
      ⟨![A, subFermatPointC A B C, B, subFermatPointA A B C, C, subFermatPointB A B C]⟩ := by
    rw [equilateralHexagonComplex_def, hFa, hFb, hFc]
  have hhexDist : ∀ i : Fin 6, dist (equilateralHexagonComplex A B C i) G = ‖v‖ / 3 := by
    intro i; rw [dist_eq_norm]
    fin_cases i
    · change ‖A - G‖ = ‖v‖ / 3; rw [hAG, norm_div, Complex.norm_ofNat]
    · have h1 : (A + B - G) - G = -cubeRootOmega ^ 2 * v / 3 := by linear_combination hsum - hCG
      change ‖(A + B - G) - G‖ = ‖v‖ / 3
      rw [h1, norm_div, norm_mul, norm_neg, norm_cubeRootOmega_sq, one_mul, Complex.norm_ofNat]
    · change ‖B - G‖ = ‖v‖ / 3
      rw [hBG, norm_div, norm_mul, norm_cubeRootOmega, one_mul, Complex.norm_ofNat]
    · have h3 : (B + C - G) - G = -v / 3 := by linear_combination hsum - hAG
      change ‖(B + C - G) - G‖ = ‖v‖ / 3; rw [h3, norm_div, norm_neg, Complex.norm_ofNat]
    · change ‖C - G‖ = ‖v‖ / 3
      rw [hCG, norm_div, norm_mul, norm_cubeRootOmega_sq, one_mul, Complex.norm_ofNat]
    · have h5 : (C + A - G) - G = -cubeRootOmega * v / 3 := by linear_combination hsum - hBG
      change ‖(C + A - G) - G‖ = ‖v‖ / 3
      rw [h5, norm_div, norm_mul, norm_neg, norm_cubeRootOmega, one_mul, Complex.norm_ofNat]
  exact ⟨⟨hF1, hF1g⟩, ⟨hFa, hFb, hFc⟩, ⟨hFaG, hFbG, hFcG⟩, ⟨hreflA, hreflB, hreflC⟩, hhexEq,
    (equilateralHexagon_isEquilateral_and_isCospherical hu).1, hhexDist,
    (equilateral_and_dist_center_of_fourierModePos_eq_zero hu).2⟩

end Papers.arxiv_1908_05084
