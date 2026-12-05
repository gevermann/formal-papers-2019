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

public import PaperLib.Geometry.Euclidean.EquilateralTriangle
public import PaperLib.Geometry.Polygon.OrientedArea
public import Mathlib.Geometry.Euclidean.Angle.Sphere
public import Mathlib.Geometry.Euclidean.Circumcenter

/-!
# Deformations of an Equilateral Triangle: Napoleon Centers and First Fermat Point (Example 1)

This module formalizes Section 2.3 (the undeformed equilateral center coincidence, the first and
second Fermat points $F_1, F_2$, and **Example 1** on the inner Napoleon equilateral triangle
$O_a O_b O_c$ and its circumcircle passing through $F_1$) of Alexander Skutin, *Cosmology of Plane
Geometry* (`arXiv:1908.05084v2`, lines 113–140).

## Main declarations

* `Papers.arxiv_1908_05084.cubeRootOmega`, `Papers.arxiv_1908_05084.triangleCenterComplex`,
  `Papers.arxiv_1908_05084.fourierModePos`, `Papers.arxiv_1908_05084.fourierModeNeg`:
  the primitive cube root of unity $\omega = -\frac{1}{2} + i \frac{\sqrt{3}}{2}$ and the 3-point
  Fourier modes $(G, u, v)$ of a triangle $ABC$ in $\mathbb{C}$.
* `Papers.arxiv_1908_05084.inwardEquilateralVertex`,
  `Papers.arxiv_1908_05084.outwardEquilateralVertex`,
  `Papers.arxiv_1908_05084.innerNapoleonVertexA`,
  `Papers.arxiv_1908_05084.innerNapoleonVertexB`,
  `Papers.arxiv_1908_05084.innerNapoleonVertexC`:
  the third vertices of the inward and outward equilateral triangles erected on the sides of $ABC$
  and the centers $O_a, O_b, O_c$ of the inward equilateral triangles $A'BC, AB'C, ABC'$.
* `Papers.arxiv_1908_05084.firstFermatPointComplex`,
  `Papers.arxiv_1908_05084.secondFermatPointComplex`,
  `Papers.arxiv_1908_05084.firstFermatPointComplex_mem_fermatLines`,
  `Papers.arxiv_1908_05084.secondFermatPointComplex_mem_fermatLines`:
  the first and second Fermat (isogonic) points $F_1, F_2$ of $ABC$ and their concurrency on the
  outward and inward Fermat lines $AA'', BB'', CC''$ and $AA', BB', CC'$.
* `Papers.arxiv_1908_05084.innerNapoleonTriangle`,
  `Papers.arxiv_1908_05084.example1_innerNapoleon_equilateral`,
  `Papers.arxiv_1908_05084.example1_innerNapoleon_fermat_cospherical`,
  `Papers.arxiv_1908_05084.example1_innerNapoleon_fermat_concyclic`,
  `Papers.arxiv_1908_05084.example1_firstFermatPoint_mem_innerNapoleon_circumsphere`:
  **Example 1** — $O_a, O_b, O_c$ form an equilateral triangle whose circumcircle (centered at the
  centroid $G$ of $ABC$) passes through the first Fermat point $F_1$.
* `Papers.arxiv_1908_05084.signedCross`, `Papers.arxiv_1908_05084.IsPosOrientedTriangle`,
  `Papers.arxiv_1908_05084.SameOpenHalfPlane`, `Papers.arxiv_1908_05084.OppositeOpenHalfPlane`,
  `Papers.arxiv_1908_05084.sameHalfPlaneEquilateralVertex`,
  `Papers.arxiv_1908_05084.firstFermatPointGeom`,
  `Papers.arxiv_1908_05084.example1_innerNapoleon_fermat_concyclic_of_not_collinear`,
  `Papers.arxiv_1908_05084.example1_innerNapoleon_equilateral_and_circumsphere_of_not_collinear`,
  `Papers.arxiv_1908_05084.innerNapoleonCenters_eq_center_of_equilateral`:
  orientation, same/opposite half-plane verification, undeformed equilateral coincidence, and
  orientation-independent **Example 1** for any non-collinear triangle $ABC$.

## Source correspondence

* Section 2.3 (`main.tex`, lines 113–140).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_1908_05084

open Complex EuclideanGeometry Set
open scoped Affine EuclideanGeometry Matrix RealInnerProductSpace

/-! ### Section 1: Cube Root of Unity and 3-Point Fourier Transform of a Triangle -/

/-- The primitive cube root of unity
$\omega = -\frac{1}{2} + i \frac{\sqrt{3}}{2} \in \mathbb{C}$. -/
noncomputable def cubeRootOmega : ℂ := -1 / 2 + Complex.I * (Real.sqrt 3 / 2)

/-- Definitional unfolding of `cubeRootOmega`. -/
theorem cubeRootOmega_def :
    cubeRootOmega = -1 / 2 + Complex.I * (Real.sqrt 3 / 2) := by rfl

/-- Real part of `cubeRootOmega`. -/
@[simp]
theorem cubeRootOmega_re : cubeRootOmega.re = -1 / 2 := by
  simp [cubeRootOmega_def]

/-- Imaginary part of `cubeRootOmega`. -/
@[simp]
theorem cubeRootOmega_im : cubeRootOmega.im = Real.sqrt 3 / 2 := by
  simp [cubeRootOmega_def]

private lemma sq_sqrt_three_complex : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
  norm_cast; exact Real.sq_sqrt (by positivity)

/-- Explicit formula for $\omega^2 = -\frac{1}{2} - i \frac{\sqrt{3}}{2}$. -/
theorem cubeRootOmega_sq_eq :
    cubeRootOmega ^ 2 = -1 / 2 - Complex.I * (Real.sqrt 3 / 2) := by
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  have h3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := sq_sqrt_three_complex
  calc cubeRootOmega ^ 2 = (-1 / 2 + Complex.I * ((Real.sqrt 3 : ℝ) : ℂ) / 2) ^ 2 := by
        rw [cubeRootOmega_def]; ring
    _ = 1 / 4 - Complex.I * ((Real.sqrt 3 : ℝ) : ℂ) / 2 +
          Complex.I ^ 2 * ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 / 4 := by ring
    _ = -1 / 2 - Complex.I * (Real.sqrt 3 / 2) := by rw [hI, h3]; ring

/-- The cyclotomic identity $\omega^2 + \omega + 1 = 0$. -/
theorem cubeRootOmega_sq_add_self_add_one :
    cubeRootOmega ^ 2 + cubeRootOmega + 1 = 0 := by
  rw [cubeRootOmega_sq_eq, cubeRootOmega_def]; ring

/-- The cube identity $\omega^3 = 1$. -/
theorem cubeRootOmega_cubed : cubeRootOmega ^ 3 = 1 := by
  linear_combination (cubeRootOmega - 1) * cubeRootOmega_sq_add_self_add_one

/-- Notice $\omega \neq 0$. -/
theorem cubeRootOmega_ne_zero : cubeRootOmega ≠ 0 := by
  intro h; have h1 := cubeRootOmega_cubed
  rw [h, zero_pow three_ne_zero] at h1; exact zero_ne_one h1

/-- Notice $\omega^2 \neq 0$. -/
theorem cubeRootOmega_sq_ne_zero : cubeRootOmega ^ 2 ≠ 0 :=
  pow_ne_zero 2 cubeRootOmega_ne_zero

/-- Complex conjugation maps $\omega$ to $\omega^2$. -/
@[simp]
theorem star_cubeRootOmega : starRingEnd ℂ cubeRootOmega = cubeRootOmega ^ 2 := by
  apply Complex.ext <;> simp [cubeRootOmega_sq_eq]

/-- Complex conjugation maps $\omega^2$ to $\omega$. -/
@[simp]
theorem star_cubeRootOmega_sq : starRingEnd ℂ (cubeRootOmega ^ 2) = cubeRootOmega := by
  rw [map_pow, star_cubeRootOmega]; linear_combination cubeRootOmega * cubeRootOmega_cubed

/-- Product $\omega \overline{\omega} = 1$. -/
theorem cubeRootOmega_mul_star : cubeRootOmega * starRingEnd ℂ cubeRootOmega = 1 := by
  rw [star_cubeRootOmega, ← pow_succ', cubeRootOmega_cubed]

/-- The complex norm of $\omega$ is $1$. -/
@[simp]
theorem norm_cubeRootOmega : ‖cubeRootOmega‖ = 1 := by
  have hsq : ‖cubeRootOmega‖ ^ 2 = 1 ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, cubeRootOmega_re, cubeRootOmega_im]
    nlinarith [Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ 3)]
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

/-- The complex norm of $\omega^2$ is $1$. -/
theorem norm_cubeRootOmega_sq : ‖cubeRootOmega ^ 2‖ = 1 := by
  rw [norm_pow, norm_cubeRootOmega, one_pow]

/-- The norm of $1 - \omega$ is $\sqrt{3}$. -/
theorem norm_one_sub_cubeRootOmega : ‖1 - cubeRootOmega‖ = Real.sqrt 3 := by
  have hsq : ‖1 - cubeRootOmega‖ ^ 2 = Real.sqrt 3 ^ 2 := by
    rw [Real.sq_sqrt (by positivity), Complex.sq_norm, Complex.normSq_apply]
    simp only [sub_re, one_re, cubeRootOmega_re, sub_im, one_im, cubeRootOmega_im]
    nlinarith [Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ 3)]
  exact (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg 3)).mp hsq

/-- The centroid $G = (A + B + C) / 3$ of a triangle $ABC$ in $\mathbb{C}$. -/
noncomputable def triangleCenterComplex (A B C : ℂ) : ℂ := (A + B + C) / 3

/-- Definitional unfolding of `triangleCenterComplex`. -/
theorem triangleCenterComplex_def (A B C : ℂ) :
    triangleCenterComplex A B C = (A + B + C) / 3 := by rfl

/-- Cyclic permutation of $(A, B, C)$ preserves `triangleCenterComplex`. -/
theorem triangleCenterComplex_cycle (A B C : ℂ) :
    triangleCenterComplex B C A = triangleCenterComplex A B C := by
  rw [triangleCenterComplex_def, triangleCenterComplex_def]; ring

/-- Positive-frequency 3-point Fourier mode $u = A + \omega B + \omega^2 C$ of $ABC$. -/
noncomputable def fourierModePos (A B C : ℂ) : ℂ :=
  A + cubeRootOmega * B + cubeRootOmega ^ 2 * C

/-- Definitional unfolding of `fourierModePos`. -/
theorem fourierModePos_def (A B C : ℂ) :
    fourierModePos A B C = A + cubeRootOmega * B + cubeRootOmega ^ 2 * C := by rfl

/-- Negative-frequency 3-point Fourier mode $v = A + \omega^2 B + \omega C$ of $ABC$. -/
noncomputable def fourierModeNeg (A B C : ℂ) : ℂ :=
  A + cubeRootOmega ^ 2 * B + cubeRootOmega * C

/-- Definitional unfolding of `fourierModeNeg`. -/
theorem fourierModeNeg_def (A B C : ℂ) :
    fourierModeNeg A B C = A + cubeRootOmega ^ 2 * B + cubeRootOmega * C := by rfl

/-- Cyclic permutation of $(A, B, C)$ multiplies `fourierModePos` by $\omega^2$. -/
theorem fourierModePos_cycle (A B C : ℂ) :
    fourierModePos B C A = cubeRootOmega ^ 2 * fourierModePos A B C := by
  rw [fourierModePos_def, fourierModePos_def]
  linear_combination -(B + cubeRootOmega * C) * cubeRootOmega_cubed

/-- Cyclic permutation of $(A, B, C)$ multiplies `fourierModeNeg` by $\omega$. -/
theorem fourierModeNeg_cycle (A B C : ℂ) :
    fourierModeNeg B C A = cubeRootOmega * fourierModeNeg A B C := by
  rw [fourierModeNeg_def, fourierModeNeg_def]
  linear_combination -B * cubeRootOmega_cubed

/-- Vanishing of `fourierModePos A B C` characterizes $A - B = \omega^2 (B - C)$. -/
theorem fourierModePos_eq_zero_iff (A B C : ℂ) :
    fourierModePos A B C = 0 ↔ A - B = cubeRootOmega ^ 2 * (B - C) := by
  have hid : fourierModePos A B C - ((A - B) - cubeRootOmega ^ 2 * (B - C)) =
      B * (cubeRootOmega ^ 2 + cubeRootOmega + 1) := by rw [fourierModePos_def]; ring
  rw [cubeRootOmega_sq_add_self_add_one, mul_zero, sub_eq_zero] at hid
  rw [hid, sub_eq_zero]

/-- If `fourierModePos A B C = 0`, then $ABC$ has equal side lengths $d(A, B) = d(B, C) = d(C, A)$
and its centroid `triangleCenterComplex A B C` is equidistant from $A, B, C$. -/
theorem equilateral_and_dist_center_of_fourierModePos_eq_zero {A B C : ℂ}
    (hu : fourierModePos A B C = 0) :
    (dist A B = dist B C ∧ dist B C = dist C A) ∧
      (dist A (triangleCenterComplex A B C) = ‖fourierModeNeg A B C‖ / 3 ∧
        dist B (triangleCenterComplex A B C) = ‖fourierModeNeg A B C‖ / 3 ∧
        dist C (triangleCenterComplex A B C) = ‖fourierModeNeg A B C‖ / 3) := by
  have hab : A - B = cubeRootOmega ^ 2 * (B - C) := (fourierModePos_eq_zero_iff A B C).mp hu
  have hbc : B - C = cubeRootOmega ^ 2 * (C - A) := by
    apply (fourierModePos_eq_zero_iff B C A).mp; rw [fourierModePos_cycle, hu, mul_zero]
  have hu' : A + cubeRootOmega * B + cubeRootOmega ^ 2 * C = 0 := by rwa [← fourierModePos_def]
  have hA : A - triangleCenterComplex A B C = fourierModeNeg A B C / 3 := by
    rw [triangleCenterComplex_def, fourierModeNeg_def]
    linear_combination (1 / 3 : ℂ) * hu' - ((B + C) / 3) * cubeRootOmega_sq_add_self_add_one
  have hB : B - triangleCenterComplex A B C = cubeRootOmega * fourierModeNeg A B C / 3 := by
    rw [triangleCenterComplex_def, fourierModeNeg_def]
    linear_combination (cubeRootOmega ^ 2 / 3) * hu' -
      ((A + C) / 3) * cubeRootOmega_sq_add_self_add_one -
      ((2 * B + cubeRootOmega * C) / 3) * cubeRootOmega_cubed
  have hC : C - triangleCenterComplex A B C = cubeRootOmega ^ 2 * fourierModeNeg A B C / 3 := by
    rw [triangleCenterComplex_def, fourierModeNeg_def]
    linear_combination (cubeRootOmega / 3) * hu' -
      ((A + B) / 3) * cubeRootOmega_sq_add_self_add_one -
      ((2 * C + cubeRootOmega * B) / 3) * cubeRootOmega_cubed
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · rw [dist_eq_norm, dist_eq_norm, hab, norm_mul, norm_cubeRootOmega_sq, one_mul]
  · rw [dist_eq_norm, dist_eq_norm, hbc, norm_mul, norm_cubeRootOmega_sq, one_mul]
  · rw [dist_eq_norm, hA, norm_div, Complex.norm_ofNat]
  · rw [dist_eq_norm, hB, norm_div, norm_mul, norm_cubeRootOmega, one_mul, Complex.norm_ofNat]
  · rw [dist_eq_norm, hC, norm_div, norm_mul, norm_cubeRootOmega_sq, one_mul, Complex.norm_ofNat]

/-! ### Section 2: Inward & Outward Equilateral Triangles and Napoleon Centers -/

/-- The third vertex $A' = -\omega X - \omega^2 Y$ of the equilateral triangle erected on segment
$XY$ on the positive (inward for positively oriented $ABC$) half-plane. -/
noncomputable def inwardEquilateralVertex (X Y : ℂ) : ℂ :=
  -cubeRootOmega * X - cubeRootOmega ^ 2 * Y

/-- Definitional unfolding of `inwardEquilateralVertex`. -/
theorem inwardEquilateralVertex_def (X Y : ℂ) :
    inwardEquilateralVertex X Y = -cubeRootOmega * X - cubeRootOmega ^ 2 * Y := by rfl

/-- The third vertex $A'' = -\omega^2 X - \omega Y$ of the outward equilateral triangle on $XY$. -/
noncomputable def outwardEquilateralVertex (X Y : ℂ) : ℂ :=
  -cubeRootOmega ^ 2 * X - cubeRootOmega * Y

/-- Definitional unfolding of `outwardEquilateralVertex`. -/
theorem outwardEquilateralVertex_def (X Y : ℂ) :
    outwardEquilateralVertex X Y = -cubeRootOmega ^ 2 * X - cubeRootOmega * Y := by rfl

/-- Vector $A' - B = -\omega^2 (C - B)$ from $B$ to `inwardEquilateralVertex B C`. -/
theorem inwardEquilateralVertex_sub_left (B C : ℂ) :
    inwardEquilateralVertex B C - B = -cubeRootOmega ^ 2 * (C - B) := by
  rw [inwardEquilateralVertex_def]
  linear_combination -B * cubeRootOmega_sq_add_self_add_one

/-- Vector $A' - C = -\omega (B - C)$ from $C$ to `inwardEquilateralVertex B C`. -/
theorem inwardEquilateralVertex_sub_right (B C : ℂ) :
    inwardEquilateralVertex B C - C = -cubeRootOmega * (B - C) := by
  rw [inwardEquilateralVertex_def]
  linear_combination -C * cubeRootOmega_sq_add_self_add_one

/-- `inwardEquilateralVertex B C` forms an equilateral triangle with $B$ and $C$. -/
theorem dist_inwardEquilateralVertex (B C : ℂ) :
    dist (inwardEquilateralVertex B C) B = dist B C ∧
      dist (inwardEquilateralVertex B C) C = dist B C := by
  refine ⟨?_, ?_⟩
  · rw [dist_eq_norm, dist_comm B C, dist_eq_norm, inwardEquilateralVertex_sub_left,
      norm_mul, norm_neg, norm_cubeRootOmega_sq, one_mul]
  · rw [dist_eq_norm, dist_eq_norm, inwardEquilateralVertex_sub_right,
      norm_mul, norm_neg, norm_cubeRootOmega, one_mul]

/-- Same-half-plane orientation property: for $B \neq C$, the ratio $(A' - B) / (C - B)$ has
positive imaginary part $\sqrt{3} / 2 > 0$. -/
theorem im_inwardEquilateralVertex_ratio {B C : ℂ} (hBC : B ≠ C) :
    ((inwardEquilateralVertex B C - B) / (C - B)).im = Real.sqrt 3 / 2 ∧
      0 < ((inwardEquilateralVertex B C - B) / (C - B)).im := by
  rw [inwardEquilateralVertex_sub_left, mul_div_cancel_right₀ _ (sub_ne_zero.mpr hBC.symm)]
  have him : (-cubeRootOmega ^ 2).im = Real.sqrt 3 / 2 := by simp [cubeRootOmega_sq_eq]
  rw [him]; exact ⟨rfl, by positivity⟩

/-- Difference `inwardEquilateralVertex B C - A = -fourierModePos A B C`. -/
theorem inwardEquilateralVertex_sub_opposite (A B C : ℂ) :
    inwardEquilateralVertex B C - A = -fourierModePos A B C := by
  rw [inwardEquilateralVertex_def, fourierModePos_def]; ring

/-- Difference `outwardEquilateralVertex B C - A = -fourierModeNeg A B C`. -/
theorem outwardEquilateralVertex_sub_opposite (A B C : ℂ) :
    outwardEquilateralVertex B C - A = -fourierModeNeg A B C := by
  rw [outwardEquilateralVertex_def, fourierModeNeg_def]; ring

/-- Center $O_a$ of the equilateral triangle $A'BC$ constructed on side $BC$. -/
noncomputable def innerNapoleonVertexA (_A B C : ℂ) : ℂ :=
  triangleCenterComplex (inwardEquilateralVertex B C) B C

/-- Definitional unfolding of `innerNapoleonVertexA`. -/
theorem innerNapoleonVertexA_def (A B C : ℂ) :
    innerNapoleonVertexA A B C = triangleCenterComplex (inwardEquilateralVertex B C) B C := by rfl

/-- Center $O_b$ of the equilateral triangle $AB'C$ constructed on side $CA$. -/
noncomputable def innerNapoleonVertexB (A _B C : ℂ) : ℂ :=
  triangleCenterComplex A (inwardEquilateralVertex C A) C

/-- Definitional unfolding of `innerNapoleonVertexB`. -/
theorem innerNapoleonVertexB_def (A B C : ℂ) :
    innerNapoleonVertexB A B C = triangleCenterComplex A (inwardEquilateralVertex C A) C := by rfl

/-- Center $O_c$ of the equilateral triangle $ABC'$ constructed on side $AB$. -/
noncomputable def innerNapoleonVertexC (A B _C : ℂ) : ℂ :=
  triangleCenterComplex A B (inwardEquilateralVertex A B)

/-- Definitional unfolding of `innerNapoleonVertexC`. -/
theorem innerNapoleonVertexC_def (A B C : ℂ) :
    innerNapoleonVertexC A B C = triangleCenterComplex A B (inwardEquilateralVertex A B) := by rfl

/-- Fourier representation $O_a = G - u / 3$. -/
theorem innerNapoleonVertexA_eq (A B C : ℂ) :
    innerNapoleonVertexA A B C = triangleCenterComplex A B C - fourierModePos A B C / 3 := by
  rw [innerNapoleonVertexA_def, triangleCenterComplex_def, triangleCenterComplex_def,
    inwardEquilateralVertex_def, fourierModePos_def]; ring

/-- Fourier representation $O_b = G - \omega^2 u / 3$. -/
theorem innerNapoleonVertexB_eq (A B C : ℂ) :
    innerNapoleonVertexB A B C =
      triangleCenterComplex A B C - cubeRootOmega ^ 2 * fourierModePos A B C / 3 := by
  rw [innerNapoleonVertexB_def, triangleCenterComplex_def, triangleCenterComplex_def,
    inwardEquilateralVertex_def, fourierModePos_def]
  linear_combination ((B + cubeRootOmega * C) / 3) * cubeRootOmega_cubed

/-- Fourier representation $O_c = G - \omega u / 3$. -/
theorem innerNapoleonVertexC_eq (A B C : ℂ) :
    innerNapoleonVertexC A B C =
      triangleCenterComplex A B C - cubeRootOmega * fourierModePos A B C / 3 := by
  rw [innerNapoleonVertexC_def, triangleCenterComplex_def, triangleCenterComplex_def,
    inwardEquilateralVertex_def, fourierModePos_def]
  linear_combination (C / 3) * cubeRootOmega_cubed

/-- **Undeformed Equilateral Case (Example 1)**: when $ABC$ is positively oriented equilateral
(`fourierModePos A B C = 0`), $A' = A$ and $O_a = O_b = O_c = G$. -/
theorem innerNapoleonVertices_eq_center_of_fourierModePos_eq_zero {A B C : ℂ}
    (hu : fourierModePos A B C = 0) :
    inwardEquilateralVertex B C = A ∧
      innerNapoleonVertexA A B C = triangleCenterComplex A B C ∧
      innerNapoleonVertexB A B C = triangleCenterComplex A B C ∧
      innerNapoleonVertexC A B C = triangleCenterComplex A B C := by
  refine ⟨sub_eq_zero.mp ?_, ?_, ?_, ?_⟩
  · rw [inwardEquilateralVertex_sub_opposite, hu, neg_zero]
  · rw [innerNapoleonVertexA_eq, hu, zero_div, sub_zero]
  · rw [innerNapoleonVertexB_eq, hu, mul_zero, zero_div, sub_zero]
  · rw [innerNapoleonVertexC_eq, hu, mul_zero, zero_div, sub_zero]

/-! ### Section 3: First and Second Fermat Points and Concurrency of Fermat Lines -/

/-- The first Fermat (isogonic) point $F_1 = G - \frac{v \bar{u}}{3 \bar{v}}$ of $ABC$. -/
noncomputable def firstFermatPointComplex (A B C : ℂ) : ℂ :=
  triangleCenterComplex A B C -
    fourierModeNeg A B C * starRingEnd ℂ (fourierModePos A B C) /
      (3 * starRingEnd ℂ (fourierModeNeg A B C))

/-- Definitional unfolding of `firstFermatPointComplex`. -/
theorem firstFermatPointComplex_def (A B C : ℂ) :
    firstFermatPointComplex A B C =
      triangleCenterComplex A B C -
        fourierModeNeg A B C * starRingEnd ℂ (fourierModePos A B C) /
          (3 * starRingEnd ℂ (fourierModeNeg A B C)) := by rfl

/-- The second Fermat (isogonic) point $F_2 = G - \frac{u \bar{v}}{3 \bar{u}}$ of $ABC$. -/
noncomputable def secondFermatPointComplex (A B C : ℂ) : ℂ :=
  triangleCenterComplex A B C -
    fourierModePos A B C * starRingEnd ℂ (fourierModeNeg A B C) /
      (3 * starRingEnd ℂ (fourierModePos A B C))

/-- Definitional unfolding of `secondFermatPointComplex`. -/
theorem secondFermatPointComplex_def (A B C : ℂ) :
    secondFermatPointComplex A B C =
      triangleCenterComplex A B C -
        fourierModePos A B C * starRingEnd ℂ (fourierModeNeg A B C) /
          (3 * starRingEnd ℂ (fourierModePos A B C)) := by rfl

/-- `firstFermatPointComplex` is invariant under cyclic permutation of $(A, B, C)$. -/
theorem firstFermatPointComplex_cycle (A B C : ℂ) :
    firstFermatPointComplex B C A = firstFermatPointComplex A B C := by
  rw [firstFermatPointComplex_def, firstFermatPointComplex_def,
    triangleCenterComplex_cycle, fourierModePos_cycle, fourierModeNeg_cycle,
    map_mul, map_mul, star_cubeRootOmega_sq, star_cubeRootOmega]
  have hmul : (cubeRootOmega * fourierModeNeg A B C) *
        (cubeRootOmega * starRingEnd ℂ (fourierModePos A B C)) /
      (3 * (cubeRootOmega ^ 2 * starRingEnd ℂ (fourierModeNeg A B C))) =
      (cubeRootOmega ^ 2 * (fourierModeNeg A B C * starRingEnd ℂ (fourierModePos A B C))) /
      (cubeRootOmega ^ 2 * (3 * starRingEnd ℂ (fourierModeNeg A B C))) := by ring
  rw [hmul, mul_div_mul_left _ _ cubeRootOmega_sq_ne_zero]

/-- `secondFermatPointComplex` is invariant under cyclic permutation of $(A, B, C)$. -/
theorem secondFermatPointComplex_cycle (A B C : ℂ) :
    secondFermatPointComplex B C A = secondFermatPointComplex A B C := by
  rw [secondFermatPointComplex_def, secondFermatPointComplex_def,
    triangleCenterComplex_cycle, fourierModePos_cycle, fourierModeNeg_cycle,
    map_mul, map_mul, star_cubeRootOmega_sq, star_cubeRootOmega]
  have hnum : (cubeRootOmega ^ 2 * fourierModePos A B C) *
        (cubeRootOmega ^ 2 * starRingEnd ℂ (fourierModeNeg A B C)) =
      cubeRootOmega * (fourierModePos A B C * starRingEnd ℂ (fourierModeNeg A B C)) := by
    linear_combination
      cubeRootOmega * fourierModePos A B C * starRingEnd ℂ (fourierModeNeg A B C) *
        cubeRootOmega_cubed
  have hden : 3 * (cubeRootOmega * starRingEnd ℂ (fourierModePos A B C)) =
      cubeRootOmega * (3 * starRingEnd ℂ (fourierModePos A B C)) := by ring
  rw [hnum, hden, mul_div_mul_left _ _ cubeRootOmega_ne_zero]

private lemma two_mul_re_eq_add_conj (z : ℂ) : (2 : ℂ) * (z.re : ℂ) = z + starRingEnd ℂ z := by
  apply Complex.ext <;> simp; ring

private lemma firstFermatPoint_eq_lineMap {A B C : ℂ} (hv : fourierModeNeg A B C ≠ 0) :
    firstFermatPointComplex A B C =
      AffineMap.lineMap A (outwardEquilateralVertex B C)
        ((1 + 2 * (fourierModePos A B C / fourierModeNeg A B C).re) / 3) := by
  set u := fourierModePos A B C; set v := fourierModeNeg A B C
  have hvb : starRingEnd ℂ v ≠ 0 := star_ne_zero.mpr hv
  have hre : (2 : ℂ) * ((u / v).re : ℂ) = u / v + starRingEnd ℂ u / starRingEnd ℂ v := by
    rw [two_mul_re_eq_add_conj, map_div₀]
  have hGA : triangleCenterComplex A B C - A = -(u + v) / 3 := by
    dsimp [u, v]; rw [triangleCenterComplex_def, fourierModePos_def, fourierModeNeg_def]
    linear_combination ((B + C) / 3) * cubeRootOmega_sq_add_self_add_one
  rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, outwardEquilateralVertex_sub_opposite,
    Complex.real_smul, firstFermatPointComplex_def]
  change triangleCenterComplex A B C - v * starRingEnd ℂ u / (3 * starRingEnd ℂ v) =
    (((1 + 2 * (u / v).re) / 3 : ℝ) : ℂ) * (-v) + A
  push_cast; rw [hre]
  apply sub_eq_iff_eq_add.mp; rw [sub_right_comm, hGA]; field_simp [hv, hvb]; ring

private lemma secondFermatPoint_eq_lineMap {A B C : ℂ} (hu : fourierModePos A B C ≠ 0) :
    secondFermatPointComplex A B C =
      AffineMap.lineMap A (inwardEquilateralVertex B C)
        ((1 + 2 * (fourierModeNeg A B C / fourierModePos A B C).re) / 3) := by
  set u := fourierModePos A B C; set v := fourierModeNeg A B C
  have hub : starRingEnd ℂ u ≠ 0 := star_ne_zero.mpr hu
  have hre : (2 : ℂ) * ((v / u).re : ℂ) = v / u + starRingEnd ℂ v / starRingEnd ℂ u := by
    rw [two_mul_re_eq_add_conj, map_div₀]
  have hGA : triangleCenterComplex A B C - A = -(u + v) / 3 := by
    dsimp [u, v]; rw [triangleCenterComplex_def, fourierModePos_def, fourierModeNeg_def]
    linear_combination ((B + C) / 3) * cubeRootOmega_sq_add_self_add_one
  rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, inwardEquilateralVertex_sub_opposite,
    Complex.real_smul, secondFermatPointComplex_def]
  change triangleCenterComplex A B C - u * starRingEnd ℂ v / (3 * starRingEnd ℂ u) =
    (((1 + 2 * (v / u).re) / 3 : ℝ) : ℂ) * (-u) + A
  push_cast; rw [hre]
  apply sub_eq_iff_eq_add.mp; rw [sub_right_comm, hGA]; field_simp [hu, hub]; ring

/-- **Geometric concurrency of the first Fermat point**: when `fourierModeNeg A B C ≠ 0`,
`firstFermatPointComplex A B C` lies on all three outward Fermat lines
`line[ℝ, A, outwardEquilateralVertex B C]`, `line[ℝ, B, outwardEquilateralVertex C A]`, and
`line[ℝ, C, outwardEquilateralVertex A B]`. -/
theorem firstFermatPointComplex_mem_fermatLines {A B C : ℂ} (hv : fourierModeNeg A B C ≠ 0) :
    firstFermatPointComplex A B C ∈ line[ℝ, A, outwardEquilateralVertex B C] ∧
      firstFermatPointComplex A B C ∈ line[ℝ, B, outwardEquilateralVertex C A] ∧
      firstFermatPointComplex A B C ∈ line[ℝ, C, outwardEquilateralVertex A B] := by
  have hvBCA : fourierModeNeg B C A ≠ 0 := by
    rw [fourierModeNeg_cycle]; exact mul_ne_zero cubeRootOmega_ne_zero hv
  have hvCAB : fourierModeNeg C A B ≠ 0 := by
    rw [fourierModeNeg_cycle]; exact mul_ne_zero cubeRootOmega_ne_zero hvBCA
  refine ⟨?_, ?_, ?_⟩
  · rw [firstFermatPoint_eq_lineMap hv]; exact AffineMap.lineMap_mem_affineSpan_pair _ _ _
  · rw [← firstFermatPointComplex_cycle A B C, firstFermatPoint_eq_lineMap hvBCA]
    exact AffineMap.lineMap_mem_affineSpan_pair _ _ _
  · rw [← firstFermatPointComplex_cycle A B C, ← firstFermatPointComplex_cycle B C A,
      firstFermatPoint_eq_lineMap hvCAB]
    exact AffineMap.lineMap_mem_affineSpan_pair _ _ _

/-- **Geometric concurrency of the second Fermat point**: when `fourierModePos A B C ≠ 0`,
`secondFermatPointComplex A B C` lies on all three inward Fermat lines
`line[ℝ, A, inwardEquilateralVertex B C]`, `line[ℝ, B, inwardEquilateralVertex C A]`, and
`line[ℝ, C, inwardEquilateralVertex A B]`. -/
theorem secondFermatPointComplex_mem_fermatLines {A B C : ℂ} (hu : fourierModePos A B C ≠ 0) :
    secondFermatPointComplex A B C ∈ line[ℝ, A, inwardEquilateralVertex B C] ∧
      secondFermatPointComplex A B C ∈ line[ℝ, B, inwardEquilateralVertex C A] ∧
      secondFermatPointComplex A B C ∈ line[ℝ, C, inwardEquilateralVertex A B] := by
  have huBCA : fourierModePos B C A ≠ 0 := by
    rw [fourierModePos_cycle]; exact mul_ne_zero cubeRootOmega_sq_ne_zero hu
  have huCAB : fourierModePos C A B ≠ 0 := by
    rw [fourierModePos_cycle]; exact mul_ne_zero cubeRootOmega_sq_ne_zero huBCA
  refine ⟨?_, ?_, ?_⟩
  · rw [secondFermatPoint_eq_lineMap hu]; exact AffineMap.lineMap_mem_affineSpan_pair _ _ _
  · rw [← secondFermatPointComplex_cycle A B C, secondFermatPoint_eq_lineMap huBCA]
    exact AffineMap.lineMap_mem_affineSpan_pair _ _ _
  · rw [← secondFermatPointComplex_cycle A B C, ← secondFermatPointComplex_cycle B C A,
      secondFermatPoint_eq_lineMap huCAB]
    exact AffineMap.lineMap_mem_affineSpan_pair _ _ _

/-! ### Section 4: Example 1 — Inner Napoleon Triangle and First Fermat Point -/

/-- Distances from $O_a, O_b, O_c$ to the centroid $G$ all equal $\|u\| / 3$. -/
theorem dist_innerNapoleonVertices_center (A B C : ℂ) :
    dist (innerNapoleonVertexA A B C) (triangleCenterComplex A B C) =
        ‖fourierModePos A B C‖ / 3 ∧
      dist (innerNapoleonVertexB A B C) (triangleCenterComplex A B C) =
        ‖fourierModePos A B C‖ / 3 ∧
      dist (innerNapoleonVertexC A B C) (triangleCenterComplex A B C) =
        ‖fourierModePos A B C‖ / 3 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [dist_eq_norm, innerNapoleonVertexA_eq, sub_sub_cancel_left, norm_neg, norm_div,
      Complex.norm_ofNat]
  · rw [dist_eq_norm, innerNapoleonVertexB_eq, sub_sub_cancel_left, norm_neg, norm_div,
      norm_mul, norm_cubeRootOmega_sq, one_mul, Complex.norm_ofNat]
  · rw [dist_eq_norm, innerNapoleonVertexC_eq, sub_sub_cancel_left, norm_neg, norm_div,
      norm_mul, norm_cubeRootOmega, one_mul, Complex.norm_ofNat]

/-- Pairwise distances between the inner Napoleon centers $O_a, O_b, O_c$ all equal
$\sqrt{3}\,\|u\| / 3$. -/
theorem dist_innerNapoleonVertices_pairwise (A B C : ℂ) :
    dist (innerNapoleonVertexA A B C) (innerNapoleonVertexB A B C) =
        Real.sqrt 3 * ‖fourierModePos A B C‖ / 3 ∧
      dist (innerNapoleonVertexB A B C) (innerNapoleonVertexC A B C) =
        Real.sqrt 3 * ‖fourierModePos A B C‖ / 3 ∧
      dist (innerNapoleonVertexC A B C) (innerNapoleonVertexA A B C) =
        Real.sqrt 3 * ‖fourierModePos A B C‖ / 3 := by
  set u := fourierModePos A B C
  have hAB : innerNapoleonVertexA A B C - innerNapoleonVertexB A B C =
      cubeRootOmega ^ 2 * (1 - cubeRootOmega) * u / 3 := by
    rw [innerNapoleonVertexA_eq, innerNapoleonVertexB_eq]
    linear_combination (u / 3) * cubeRootOmega_cubed
  have hBC : innerNapoleonVertexB A B C - innerNapoleonVertexC A B C =
      cubeRootOmega * (1 - cubeRootOmega) * u / 3 := by
    rw [innerNapoleonVertexB_eq, innerNapoleonVertexC_eq]; ring
  have hCA : innerNapoleonVertexC A B C - innerNapoleonVertexA A B C =
      (1 - cubeRootOmega) * u / 3 := by
    rw [innerNapoleonVertexC_eq, innerNapoleonVertexA_eq]; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [dist_eq_norm, hAB, norm_div, norm_mul, norm_mul, norm_cubeRootOmega_sq,
      norm_one_sub_cubeRootOmega, one_mul, Complex.norm_ofNat]
  · rw [dist_eq_norm, hBC, norm_div, norm_mul, norm_mul, norm_cubeRootOmega,
      norm_one_sub_cubeRootOmega, one_mul, Complex.norm_ofNat]
  · rw [dist_eq_norm, hCA, norm_div, norm_mul, norm_one_sub_cubeRootOmega,
      Complex.norm_ofNat]

/-- When `fourierModePos A B C ≠ 0`, the three inner Napoleon centers $O_a, O_b, O_c$ are affinely
independent over $\mathbb{R}$. -/
theorem affineIndependent_innerNapoleonVertices {A B C : ℂ} (hu : fourierModePos A B C ≠ 0) :
    AffineIndependent ℝ
      ![innerNapoleonVertexA A B C, innerNapoleonVertexB A B C, innerNapoleonVertexC A B C] := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ _ 0, Fintype.linearIndependent_iff]
  intro g hg i
  have huniv : (Finset.univ : Finset {x : Fin 3 // x ≠ 0}) = {⟨1, by decide⟩, ⟨2, by decide⟩} := by
    ext ⟨x, hx⟩; fin_cases x
    · exact (hx rfl).elim
    · simp
    · simp
  change ∑ x ∈ (Finset.univ : Finset {x : Fin 3 // x ≠ 0}),
    g x • (![innerNapoleonVertexA A B C, innerNapoleonVertexB A B C,
      innerNapoleonVertexC A B C] x -ᵥ ![innerNapoleonVertexA A B C,
        innerNapoleonVertexB A B C, innerNapoleonVertexC A B C] 0) = 0 at hg
  rw [huniv, Finset.sum_pair (by decide)] at hg
  set g₁ := g ⟨1, by decide⟩
  set g₂ := g ⟨2, by decide⟩
  have hBA : innerNapoleonVertexB A B C - innerNapoleonVertexA A B C =
      (1 - cubeRootOmega ^ 2) * (fourierModePos A B C / 3) := by
    rw [innerNapoleonVertexB_eq, innerNapoleonVertexA_eq]; ring
  have hCA : innerNapoleonVertexC A B C - innerNapoleonVertexA A B C =
      (1 - cubeRootOmega) * (fourierModePos A B C / 3) := by
    rw [innerNapoleonVertexC_eq, innerNapoleonVertexA_eq]; ring
  have hcomb : ((g₁ : ℂ) * (1 - cubeRootOmega ^ 2) + (g₂ : ℂ) * (1 - cubeRootOmega)) *
      (fourierModePos A B C / 3) = 0 := by
    have hg' : g₁ • (innerNapoleonVertexB A B C - innerNapoleonVertexA A B C) +
        g₂ • (innerNapoleonVertexC A B C - innerNapoleonVertexA A B C) = 0 := hg
    rw [hBA, hCA, Complex.real_smul, Complex.real_smul] at hg'
    linear_combination hg'
  have hu3 : fourierModePos A B C / 3 ≠ 0 := div_ne_zero hu (by norm_num)
  have hlin := (mul_eq_zero.mp hcomb).resolve_right hu3
  have hre : g₁ * (3 / 2) + g₂ * (3 / 2) = 0 := by
    have h := congrArg Complex.re hlin
    simp only [add_re, mul_re, ofReal_re, ofReal_im, sub_re, one_re, cubeRootOmega_sq_eq,
      cubeRootOmega_re, zero_mul, sub_zero, zero_re, neg_re, div_ofNat_re, I_re, I_im,
      sub_im, one_im, neg_im, div_ofNat_im] at h
    linarith
  have him : g₁ * (Real.sqrt 3 / 2) - g₂ * (Real.sqrt 3 / 2) = 0 := by
    have h := congrArg Complex.im hlin
    simp only [add_im, mul_im, ofReal_re, ofReal_im, sub_im, one_im, cubeRootOmega_sq_eq,
      cubeRootOmega_im, zero_mul, add_zero, zero_im, sub_re, neg_im, div_ofNat_im, I_re,
      I_im, one_re, div_ofNat_re, one_mul] at h
    linarith
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hg₁ : g₁ = 0 := by nlinarith
  have hg₂ : g₂ = 0 := by nlinarith
  rcases i with ⟨x, hx⟩
  fin_cases x <;> first | exact (hx rfl).elim | exact hg₁ | exact hg₂

/-- Bundled inner Napoleon triangle $O_a O_b O_c$ as an `Affine.Triangle ℝ ℂ` for
`fourierModePos A B C ≠ 0`. -/
noncomputable def innerNapoleonTriangle (A B C : ℂ) (hu : fourierModePos A B C ≠ 0) :
    Affine.Triangle ℝ ℂ :=
  ⟨![innerNapoleonVertexA A B C, innerNapoleonVertexB A B C, innerNapoleonVertexC A B C],
    affineIndependent_innerNapoleonVertices hu⟩

/-- Definitional unfolding of `innerNapoleonTriangle`. -/
theorem innerNapoleonTriangle_def (A B C : ℂ) (hu : fourierModePos A B C ≠ 0) :
    innerNapoleonTriangle A B C hu =
      ⟨![innerNapoleonVertexA A B C, innerNapoleonVertexB A B C, innerNapoleonVertexC A B C],
        affineIndependent_innerNapoleonVertices hu⟩ := by rfl

/-- Vertex array of `innerNapoleonTriangle`. -/
@[simp]
theorem innerNapoleonTriangle_points (A B C : ℂ) (hu : fourierModePos A B C ≠ 0) :
    (innerNapoleonTriangle A B C hu).points =
      ![innerNapoleonVertexA A B C, innerNapoleonVertexB A B C, innerNapoleonVertexC A B C] := by
  rfl

/-- **Example 1, Part (a) (`main.tex` line 123)**: The inner Napoleon triangle $O_a O_b O_c$ is
equilateral. -/
theorem example1_innerNapoleon_equilateral {A B C : ℂ} (hu : fourierModePos A B C ≠ 0) :
    (innerNapoleonTriangle A B C hu).Equilateral := by
  rw [Affine.Triangle.equilateral_iff_dist_01_eq_02_and_dist_01_eq_12]
  simp only [innerNapoleonTriangle_points, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  obtain ⟨hAB, hBC, hCA⟩ := dist_innerNapoleonVertices_pairwise A B C
  rw [dist_comm (innerNapoleonVertexA A B C) (innerNapoleonVertexC A B C)]
  exact ⟨hAB.trans hCA.symm, hAB.trans hBC.symm⟩

/-- The circumcenter of `innerNapoleonTriangle A B C hu` is `triangleCenterComplex A B C`, and its
circumradius is `‖fourierModePos A B C‖ / 3`. -/
theorem innerNapoleonTriangle_circumcenter_and_circumradius {A B C : ℂ}
    (hu : fourierModePos A B C ≠ 0) :
    (innerNapoleonTriangle A B C hu).circumcenter = triangleCenterComplex A B C ∧
      (innerNapoleonTriangle A B C hu).circumradius = ‖fourierModePos A B C‖ / 3 := by
  have htop : affineSpan ℝ (range (innerNapoleonTriangle A B C hu).points) = ⊤ :=
    (innerNapoleonTriangle A B C hu).independent.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr
      (by simp [Complex.finrank_real_complex])
  have hmem : triangleCenterComplex A B C ∈
      affineSpan ℝ (range (innerNapoleonTriangle A B C hu).points) := by rw [htop]; trivial
  obtain ⟨hA, hB, hC⟩ := dist_innerNapoleonVertices_center A B C
  have hdist : ∀ i : Fin 3,
      dist ((innerNapoleonTriangle A B C hu).points i) (triangleCenterComplex A B C) =
        ‖fourierModePos A B C‖ / 3 := by intro i; fin_cases i <;> simp [hA, hB, hC]
  exact ⟨((innerNapoleonTriangle A B C hu).eq_circumcenter_of_dist_eq hmem hdist).symm,
    ((innerNapoleonTriangle A B C hu).eq_circumradius_of_dist_eq hmem hdist).symm⟩

/-- For `fourierModeNeg A B C ≠ 0`, the distance from the first Fermat point $F_1$ to the centroid
$G$ equals $\|u\| / 3$ (the circumradius of the inner Napoleon triangle $O_a O_b O_c$). -/
theorem dist_firstFermatPoint_center {A B C : ℂ} (hv : fourierModeNeg A B C ≠ 0) :
    dist (firstFermatPointComplex A B C) (triangleCenterComplex A B C) =
      ‖fourierModePos A B C‖ / 3 := by
  have hnorm_v : ‖fourierModeNeg A B C‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  rw [dist_eq_norm, firstFermatPointComplex_def, sub_sub_cancel_left, norm_neg, norm_div,
    norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj, Complex.norm_ofNat]
  field_simp [hnorm_v]

/-- **Example 1, Part (b) (`main.tex` line 123)**: For any triangle $ABC$ with
`fourierModeNeg A B C ≠ 0`, the inner Napoleon centers $O_a, O_b, O_c$ and the first Fermat point
$F_1$ are cospherical (and concyclic), all lying on the circle centered at $G$ of radius
$\|u\| / 3$. -/
theorem example1_innerNapoleon_fermat_cospherical {A B C : ℂ}
    (hv : fourierModeNeg A B C ≠ 0) :
    EuclideanGeometry.Cospherical
      ({innerNapoleonVertexA A B C, innerNapoleonVertexB A B C,
        innerNapoleonVertexC A B C, firstFermatPointComplex A B C} : Set ℂ) := by
  obtain ⟨hA, hB, hC⟩ := dist_innerNapoleonVertices_center A B C
  have hF := dist_firstFermatPoint_center hv
  refine ⟨triangleCenterComplex A B C, ‖fourierModePos A B C‖ / 3, ?_⟩
  rintro p (rfl | rfl | rfl | rfl) <;> assumption

/-- Concyclic form of **Example 1, Part (b)** in $\mathbb{C}$. -/
theorem example1_innerNapoleon_fermat_concyclic {A B C : ℂ}
    (hv : fourierModeNeg A B C ≠ 0) :
    EuclideanGeometry.Concyclic
      ({innerNapoleonVertexA A B C, innerNapoleonVertexB A B C,
        innerNapoleonVertexC A B C, firstFermatPointComplex A B C} : Set ℂ) := by
  refine ⟨example1_innerNapoleon_fermat_cospherical hv, ?_⟩
  rw [coplanar_iff_finrank_le_two]
  exact (Submodule.finrank_le _).trans Complex.finrank_real_complex.le

/-- **Example 1, Circumsphere Membership (`main.tex` line 123)**: When `fourierModePos A B C ≠ 0`
and `fourierModeNeg A B C ≠ 0`, the first Fermat point $F_1$ lies on the circumsphere of the
equilateral inner Napoleon triangle $O_a O_b O_c$. -/
theorem example1_firstFermatPoint_mem_innerNapoleon_circumsphere {A B C : ℂ}
    (hu : fourierModePos A B C ≠ 0) (hv : fourierModeNeg A B C ≠ 0) :
    firstFermatPointComplex A B C ∈ (innerNapoleonTriangle A B C hu).circumsphere := by
  obtain ⟨hO, hR⟩ := innerNapoleonTriangle_circumcenter_and_circumradius hu
  change dist (firstFermatPointComplex A B C) (innerNapoleonTriangle A B C hu).circumcenter =
    (innerNapoleonTriangle A B C hu).circumradius
  rw [hO, hR, dist_firstFermatPoint_center hv]

/-- Transfer of **Example 1** to `EuclideanSpace ℝ (Fin 2)` via `planeToComplexL2.symm`. -/
theorem example1_innerNapoleon_fermat_cospherical_euclidean {A B C : ℂ}
    (hv : fourierModeNeg A B C ≠ 0) :
    EuclideanGeometry.Cospherical
      (planeToComplexL2.symm ''
        ({innerNapoleonVertexA A B C, innerNapoleonVertexB A B C,
          innerNapoleonVertexC A B C, firstFermatPointComplex A B C} : Set ℂ)) :=
  planeToComplexL2.symm.isometry.cospherical (example1_innerNapoleon_fermat_cospherical hv)

/-! ### Section 5: Orientation, Half-Planes, and Swap Symmetries -/

/-- Two-dimensional signed cross product $\mathrm{Im}(v \bar{u}) = \mathrm{Re}(u)\,\mathrm{Im}(v)
- \mathrm{Im}(u)\,\mathrm{Re}(v)$ of two complex vectors. -/
noncomputable def signedCross (u v : ℂ) : ℝ := (v * starRingEnd ℂ u).im

/-- Definitional unfolding of `signedCross`. -/
theorem signedCross_def (u v : ℂ) : signedCross u v = (v * starRingEnd ℂ u).im := by rfl

/-- Coordinate expansion of `signedCross`. -/
theorem signedCross_eq (u v : ℂ) : signedCross u v = u.re * v.im - u.im * v.re := by
  rw [signedCross_def]; simp only [mul_im, conj_re, conj_im]; ring

/-- A triangle $ABC$ in $\mathbb{C}$ is positively oriented (counterclockwise) when
`0 < signedCross (B - A) (C - A)`. -/
def IsPosOrientedTriangle (A B C : ℂ) : Prop :=
  0 < signedCross (B - A) (C - A)

/-- Definitional unfolding of `IsPosOrientedTriangle`. -/
theorem isPosOrientedTriangle_def (A B C : ℂ) :
    IsPosOrientedTriangle A B C = (0 < signedCross (B - A) (C - A)) := by rfl

/-- Characterization of `IsPosOrientedTriangle`. -/
@[simp]
theorem isPosOrientedTriangle_iff (A B C : ℂ) :
    IsPosOrientedTriangle A B C ↔ 0 < signedCross (B - A) (C - A) := by rfl

/-- Points $P$ and $Q$ lie in the same open half-plane bounded by the line through $X$ and $Y$. -/
def SameOpenHalfPlane (X Y P Q : ℂ) : Prop :=
  0 < signedCross (Y - X) (P - X) * signedCross (Y - X) (Q - X)

/-- Definitional unfolding of `SameOpenHalfPlane`. -/
theorem sameOpenHalfPlane_def (X Y P Q : ℂ) :
    SameOpenHalfPlane X Y P Q =
      (0 < signedCross (Y - X) (P - X) * signedCross (Y - X) (Q - X)) := by rfl

/-- Characterization of `SameOpenHalfPlane`. -/
@[simp]
theorem sameOpenHalfPlane_iff (X Y P Q : ℂ) :
    SameOpenHalfPlane X Y P Q ↔
      0 < signedCross (Y - X) (P - X) * signedCross (Y - X) (Q - X) := by rfl

/-- Points $P$ and $Q$ lie in opposite open half-planes bounded by the line through $X$ and $Y$. -/
def OppositeOpenHalfPlane (X Y P Q : ℂ) : Prop :=
  signedCross (Y - X) (P - X) * signedCross (Y - X) (Q - X) < 0

/-- Definitional unfolding of `OppositeOpenHalfPlane`. -/
theorem oppositeOpenHalfPlane_def (X Y P Q : ℂ) :
    OppositeOpenHalfPlane X Y P Q =
      (signedCross (Y - X) (P - X) * signedCross (Y - X) (Q - X) < 0) := by rfl

/-- Characterization of `OppositeOpenHalfPlane`. -/
@[simp]
theorem oppositeOpenHalfPlane_iff (X Y P Q : ℂ) :
    OppositeOpenHalfPlane X Y P Q ↔
      signedCross (Y - X) (P - X) * signedCross (Y - X) (Q - X) < 0 := by rfl

/-- Cyclic invariance of the signed cross product of a triangle's edge vectors. -/
theorem signedCross_sub_cycle (A B C : ℂ) :
    signedCross (B - A) (C - A) = signedCross (C - B) (A - B) := by
  rw [signedCross_eq, signedCross_eq]; simp only [sub_re, sub_im]; ring

/-- Antisymmetry of the signed cross product under swapping two vertices. -/
theorem signedCross_sub_swap (A B C : ℂ) :
    signedCross (C - A) (B - A) = -signedCross (B - A) (C - A) := by
  rw [signedCross_eq, signedCross_eq]; ring

/-- Three points in $\mathbb{C}$ are non-collinear over $\mathbb{R}$ if and only if the signed
cross product of their edge vectors is nonzero. -/
theorem not_collinear_iff_signedCross_ne_zero (A B C : ℂ) :
    ¬Collinear ℝ ({A, B, C} : Set ℂ) ↔ signedCross (B - A) (C - A) ≠ 0 := by
  rw [not_iff_not]
  constructor
  · intro hcol
    rw [collinear_iff_exists_forall_eq_smul_vadd] at hcol
    obtain ⟨p₀, v, hv⟩ := hcol
    obtain ⟨rA, hrA⟩ := hv A (by simp)
    obtain ⟨rB, hrB⟩ := hv B (by simp)
    obtain ⟨rC, hrC⟩ := hv C (by simp)
    have hBA : B - A = (rB - rA) • v := by
      rw [hrB, hrA, vadd_eq_add, vadd_eq_add, sub_smul]; abel
    have hCA : C - A = (rC - rA) • v := by
      rw [hrC, hrA, vadd_eq_add, vadd_eq_add, sub_smul]; abel
    rw [hBA, hCA, signedCross_eq, Complex.real_smul, Complex.real_smul]
    simp only [mul_re, mul_im, ofReal_re, ofReal_im]; ring
  · intro hzero
    by_cases hBA : B = A
    · subst hBA
      have hset : ({B, B, C} : Set ℂ) = {B, C} := by ext z; simp
      rw [hset]; exact collinear_pair ℝ B C
    · rw [collinear_iff_exists_forall_eq_smul_vadd]
      set u : ℂ := B - A
      set w : ℂ := C - A
      have hu : u ≠ 0 := sub_ne_zero.mpr hBA
      have hnorm : u.re ^ 2 + u.im ^ 2 ≠ 0 := by
        intro h
        have hre : u.re = 0 := by nlinarith
        have him : u.im = 0 := by nlinarith
        exact hu (Complex.ext hre him)
      have hcross : u.re * w.im - u.im * w.re = 0 := by rwa [← signedCross_eq]
      set t : ℝ := (u.re * w.re + u.im * w.im) / (u.re ^ 2 + u.im ^ 2)
      refine ⟨A, u, ?_⟩
      rintro p (rfl | rfl | rfl)
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp [u]⟩
      · refine ⟨t, Complex.ext ?_ ?_⟩
        · have hnum : t * u.re = w.re := by
            dsimp [t]; field_simp [hnorm]; linear_combination u.im * hcross
          simp only [vadd_eq_add, Complex.real_smul, add_re, mul_re, ofReal_re, ofReal_im,
            zero_mul, sub_zero, hnum]; simp [w]
        · have hnum : t * u.im = w.im := by
            dsimp [t]; field_simp [hnorm]; linear_combination -u.re * hcross
          simp only [vadd_eq_add, Complex.real_smul, add_im, mul_im, ofReal_re, ofReal_im,
            zero_mul, add_zero, hnum]; simp [w]

/-- Parseval-type orientation identity relating the two Fourier mode norms to the signed cross
product of $ABC$: $\|v\|^2 - \|u\|^2 = 2\sqrt{3}\,\mathrm{signedCross}(B - A, C - A)$. -/
theorem norm_sq_fourierModeNeg_sub_pos (A B C : ℂ) :
    ‖fourierModeNeg A B C‖ ^ 2 - ‖fourierModePos A B C‖ ^ 2 =
      2 * Real.sqrt 3 * signedCross (B - A) (C - A) := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply,
    fourierModeNeg_def, fourierModePos_def, signedCross_eq, cubeRootOmega_sq_eq]
  simp only [add_re, add_im, sub_re, sub_im, mul_re, mul_im, neg_re, neg_im,
    div_ofNat_re, div_ofNat_im, one_re, one_im, I_re, I_im, ofReal_re, ofReal_im,
    cubeRootOmega_re, cubeRootOmega_im]; ring

/-- A positively oriented triangle always has nonzero negative-frequency Fourier mode $v$. -/
theorem fourierModeNeg_ne_zero_of_isPosOrientedTriangle {A B C : ℂ}
    (h : IsPosOrientedTriangle A B C) : fourierModeNeg A B C ≠ 0 := by
  intro hv
  have hid := norm_sq_fourierModeNeg_sub_pos A B C
  rw [hv, norm_zero, zero_pow two_ne_zero, zero_sub] at hid
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h' : 0 < signedCross (B - A) (C - A) := h
  have hpos : 0 < 2 * Real.sqrt 3 * signedCross (B - A) (C - A) := by positivity
  nlinarith [sq_nonneg ‖fourierModePos A B C‖]

/-- A negatively oriented triangle always has nonzero positive-frequency Fourier mode $u$. -/
theorem fourierModePos_ne_zero_of_signedCross_lt_zero {A B C : ℂ}
    (h : signedCross (B - A) (C - A) < 0) : fourierModePos A B C ≠ 0 := by
  intro hu
  have hid := norm_sq_fourierModeNeg_sub_pos A B C
  rw [hu, norm_zero, zero_pow two_ne_zero, sub_zero] at hid
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hneg : 2 * Real.sqrt 3 * signedCross (B - A) (C - A) < 0 := by nlinarith
  nlinarith [sq_nonneg ‖fourierModeNeg A B C‖]

private lemma signedCross_inwardEquilateralVertex (X Y : ℂ) :
    signedCross (Y - X) (inwardEquilateralVertex X Y - X) =
      Real.sqrt 3 / 2 * ‖Y - X‖ ^ 2 := by
  rw [signedCross_def, inwardEquilateralVertex_sub_left, mul_assoc, Complex.mul_conj,
    Complex.sq_norm]
  simp only [mul_im, neg_re, neg_im, cubeRootOmega_sq_eq, sub_re, sub_im,
    div_ofNat_re, div_ofNat_im, one_re, one_im, mul_re, I_re, I_im, ofReal_re, ofReal_im]; ring

private lemma signedCross_outwardEquilateralVertex (X Y : ℂ) :
    signedCross (Y - X) (outwardEquilateralVertex X Y - X) =
      -(Real.sqrt 3 / 2) * ‖Y - X‖ ^ 2 := by
  have hout : outwardEquilateralVertex X Y - X = -cubeRootOmega * (Y - X) := by
    rw [outwardEquilateralVertex_def]; linear_combination -X * cubeRootOmega_sq_add_self_add_one
  rw [signedCross_def, hout, mul_assoc, Complex.mul_conj, Complex.sq_norm]
  simp only [mul_im, neg_re, neg_im, cubeRootOmega_re, cubeRootOmega_im, ofReal_re, ofReal_im]; ring

private lemma sameOpenHalfPlane_inward_of_pos {X Y P : ℂ}
    (h : 0 < signedCross (Y - X) (P - X)) :
    SameOpenHalfPlane X Y (inwardEquilateralVertex X Y) P := by
  have hXY : Y - X ≠ 0 := by intro h0; rw [h0, signedCross_eq] at h; simp at h
  rw [sameOpenHalfPlane_iff, signedCross_inwardEquilateralVertex]
  have : 0 < ‖Y - X‖ ^ 2 := by positivity
  positivity

private lemma oppositeOpenHalfPlane_outward_of_pos {X Y P : ℂ}
    (h : 0 < signedCross (Y - X) (P - X)) :
    OppositeOpenHalfPlane X Y (outwardEquilateralVertex X Y) P := by
  have hXY : Y - X ≠ 0 := by intro h0; rw [h0, signedCross_eq] at h; simp at h
  rw [oppositeOpenHalfPlane_iff, signedCross_outwardEquilateralVertex]
  have hpos : 0 < Real.sqrt 3 / 2 * ‖Y - X‖ ^ 2 := by positivity
  nlinarith

/-- For any positively oriented triangle $ABC$, the vertices `inwardEquilateralVertex B C`,
`inwardEquilateralVertex C A`, and `inwardEquilateralVertex A B` lie on the same open half-planes
as $A$, $B$, and $C$ with respect to sides $BC$, $CA$, and $AB$. -/
theorem inwardEquilateralVertex_sameOpenHalfPlane {A B C : ℂ}
    (hpos : IsPosOrientedTriangle A B C) :
    SameOpenHalfPlane B C (inwardEquilateralVertex B C) A ∧
      SameOpenHalfPlane C A (inwardEquilateralVertex C A) B ∧
      SameOpenHalfPlane A B (inwardEquilateralVertex A B) C := by
  have h2 : 0 < signedCross (C - B) (A - B) := by rwa [← signedCross_sub_cycle]
  have h3 : 0 < signedCross (A - C) (B - C) := by rwa [← signedCross_sub_cycle]
  exact ⟨sameOpenHalfPlane_inward_of_pos h2, sameOpenHalfPlane_inward_of_pos h3,
    sameOpenHalfPlane_inward_of_pos hpos⟩

/-- For any positively oriented triangle $ABC$, the vertices `outwardEquilateralVertex B C`,
`outwardEquilateralVertex C A`, and `outwardEquilateralVertex A B` lie on the opposite open
half-planes from $A$, $B$, and $C$ with respect to sides $BC$, $CA$, and $AB$. -/
theorem outwardEquilateralVertex_oppositeOpenHalfPlane {A B C : ℂ}
    (hpos : IsPosOrientedTriangle A B C) :
    OppositeOpenHalfPlane B C (outwardEquilateralVertex B C) A ∧
      OppositeOpenHalfPlane C A (outwardEquilateralVertex C A) B ∧
      OppositeOpenHalfPlane A B (outwardEquilateralVertex A B) C := by
  have h2 : 0 < signedCross (C - B) (A - B) := by rwa [← signedCross_sub_cycle]
  have h3 : 0 < signedCross (A - C) (B - C) := by rwa [← signedCross_sub_cycle]
  exact ⟨oppositeOpenHalfPlane_outward_of_pos h2, oppositeOpenHalfPlane_outward_of_pos h3,
    oppositeOpenHalfPlane_outward_of_pos hpos⟩

/-- Swapping the last two vertices exchanges `fourierModePos` with `fourierModeNeg`. -/
theorem fourierModePos_swap (A B C : ℂ) : fourierModePos A C B = fourierModeNeg A B C := by
  rw [fourierModePos_def, fourierModeNeg_def]; ring

/-- Swapping the last two vertices exchanges `fourierModeNeg` with `fourierModePos`. -/
theorem fourierModeNeg_swap (A B C : ℂ) : fourierModeNeg A C B = fourierModePos A B C := by
  rw [fourierModeNeg_def, fourierModePos_def]; ring

/-- Swapping endpoints exchanges `inwardEquilateralVertex` with `outwardEquilateralVertex`. -/
theorem inwardEquilateralVertex_swap (B C : ℂ) :
    inwardEquilateralVertex C B = outwardEquilateralVertex B C := by
  rw [inwardEquilateralVertex_def, outwardEquilateralVertex_def]; ring

/-- Swapping endpoints exchanges `outwardEquilateralVertex` with `inwardEquilateralVertex`. -/
theorem outwardEquilateralVertex_swap (B C : ℂ) :
    outwardEquilateralVertex C B = inwardEquilateralVertex B C := by
  rw [outwardEquilateralVertex_def, inwardEquilateralVertex_def]; ring

/-- `outwardEquilateralVertex B C` forms an equilateral triangle with $B$ and $C$. -/
theorem dist_outwardEquilateralVertex (B C : ℂ) :
    dist (outwardEquilateralVertex B C) B = dist B C ∧
      dist (outwardEquilateralVertex B C) C = dist B C := by
  rw [← inwardEquilateralVertex_swap]
  obtain ⟨h1, h2⟩ := dist_inwardEquilateralVertex C B
  rw [dist_comm C B] at h1 h2
  exact ⟨h2, h1⟩

/-- Swapping the last two vertices preserves `triangleCenterComplex`. -/
theorem triangleCenterComplex_swap (A B C : ℂ) :
    triangleCenterComplex A C B = triangleCenterComplex A B C := by
  rw [triangleCenterComplex_def, triangleCenterComplex_def]; ring

/-- Swapping the last two vertices exchanges `firstFermatPointComplex` with
`secondFermatPointComplex`. -/
theorem firstFermatPointComplex_swap (A B C : ℂ) :
    firstFermatPointComplex A C B = secondFermatPointComplex A B C := by
  rw [firstFermatPointComplex_def, secondFermatPointComplex_def,
    triangleCenterComplex_swap A B C, fourierModePos_swap A B C, fourierModeNeg_swap A B C]

/-- Swapping the last two vertices exchanges `secondFermatPointComplex` with
`firstFermatPointComplex`. -/
theorem secondFermatPointComplex_swap (A B C : ℂ) :
    secondFermatPointComplex A C B = firstFermatPointComplex A B C := by
  rw [secondFermatPointComplex_def, firstFermatPointComplex_def,
    triangleCenterComplex_swap A B C, fourierModePos_swap A B C, fourierModeNeg_swap A B C]

/-! ### Section 6: Orientation-Independent Example 1 for Any Non-Collinear Triangle -/

/-- The third vertex $A'$ of the equilateral triangle erected on side $BC$ on the same open
half-plane as $A$ (for any non-collinear triangle $ABC$, regardless of orientation). -/
noncomputable def sameHalfPlaneEquilateralVertex (A B C : ℂ) : ℂ :=
  if 0 < signedCross (B - A) (C - A) then inwardEquilateralVertex B C
  else outwardEquilateralVertex B C

/-- Definitional unfolding of `sameHalfPlaneEquilateralVertex`. -/
theorem sameHalfPlaneEquilateralVertex_def (A B C : ℂ) :
    sameHalfPlaneEquilateralVertex A B C =
      if 0 < signedCross (B - A) (C - A) then inwardEquilateralVertex B C
      else outwardEquilateralVertex B C := by rfl

/-- The third vertex $A''$ of the equilateral triangle erected on side $BC$ on the opposite open
half-plane from $A$ (for any non-collinear triangle $ABC$, regardless of orientation). -/
noncomputable def oppositeHalfPlaneEquilateralVertex (A B C : ℂ) : ℂ :=
  if 0 < signedCross (B - A) (C - A) then outwardEquilateralVertex B C
  else inwardEquilateralVertex B C

/-- Definitional unfolding of `oppositeHalfPlaneEquilateralVertex`. -/
theorem oppositeHalfPlaneEquilateralVertex_def (A B C : ℂ) :
    oppositeHalfPlaneEquilateralVertex A B C =
      if 0 < signedCross (B - A) (C - A) then outwardEquilateralVertex B C
      else inwardEquilateralVertex B C := by rfl

/-- Orientation-independent inner Napoleon center $O_a$ on side $BC$. -/
noncomputable def innerNapoleonCenterA (A B C : ℂ) : ℂ :=
  triangleCenterComplex (sameHalfPlaneEquilateralVertex A B C) B C

/-- Definitional unfolding of `innerNapoleonCenterA`. -/
theorem innerNapoleonCenterA_def (A B C : ℂ) :
    innerNapoleonCenterA A B C =
      triangleCenterComplex (sameHalfPlaneEquilateralVertex A B C) B C := by rfl

/-- Orientation-independent inner Napoleon center $O_b$ on side $CA$. -/
noncomputable def innerNapoleonCenterB (A B C : ℂ) : ℂ :=
  triangleCenterComplex A (sameHalfPlaneEquilateralVertex B C A) C

/-- Definitional unfolding of `innerNapoleonCenterB`. -/
theorem innerNapoleonCenterB_def (A B C : ℂ) :
    innerNapoleonCenterB A B C =
      triangleCenterComplex A (sameHalfPlaneEquilateralVertex B C A) C := by rfl

/-- Orientation-independent inner Napoleon center $O_c$ on side $AB$. -/
noncomputable def innerNapoleonCenterC (A B C : ℂ) : ℂ :=
  triangleCenterComplex A B (sameHalfPlaneEquilateralVertex C A B)

/-- Definitional unfolding of `innerNapoleonCenterC`. -/
theorem innerNapoleonCenterC_def (A B C : ℂ) :
    innerNapoleonCenterC A B C =
      triangleCenterComplex A B (sameHalfPlaneEquilateralVertex C A B) := by rfl

/-- Orientation-independent geometric first Fermat point $F_1$ (the concurrency point of the three
outward Fermat lines for any non-collinear triangle $ABC$). -/
noncomputable def firstFermatPointGeom (A B C : ℂ) : ℂ :=
  if 0 < signedCross (B - A) (C - A) then firstFermatPointComplex A B C
  else secondFermatPointComplex A B C

/-- Definitional unfolding of `firstFermatPointGeom`. -/
theorem firstFermatPointGeom_def (A B C : ℂ) :
    firstFermatPointGeom A B C =
      if 0 < signedCross (B - A) (C - A) then firstFermatPointComplex A B C
      else secondFermatPointComplex A B C := by rfl

/-- Orientation-independent geometric second Fermat point $F_2$ (the concurrency point of the three
inward Fermat lines for any non-collinear triangle $ABC$). -/
noncomputable def secondFermatPointGeom (A B C : ℂ) : ℂ :=
  if 0 < signedCross (B - A) (C - A) then secondFermatPointComplex A B C
  else firstFermatPointComplex A B C

/-- Definitional unfolding of `secondFermatPointGeom`. -/
theorem secondFermatPointGeom_def (A B C : ℂ) :
    secondFermatPointGeom A B C =
      if 0 < signedCross (B - A) (C - A) then secondFermatPointComplex A B C
      else firstFermatPointComplex A B C := by rfl

private lemma innerNapoleonCenters_of_pos {A B C : ℂ} (hpos : 0 < signedCross (B - A) (C - A)) :
    innerNapoleonCenterA A B C = innerNapoleonVertexA A B C ∧
      innerNapoleonCenterB A B C = innerNapoleonVertexB A B C ∧
      innerNapoleonCenterC A B C = innerNapoleonVertexC A B C := by
  have h2 : 0 < signedCross (C - B) (A - B) := by rwa [← signedCross_sub_cycle]
  have h3 : 0 < signedCross (A - C) (B - C) := by rwa [← signedCross_sub_cycle]
  refine ⟨?_, ?_, ?_⟩
  · rw [innerNapoleonCenterA_def, sameHalfPlaneEquilateralVertex_def,
      ite_eq_left_iff.mpr (fun h => (h hpos).elim), innerNapoleonVertexA_def]
  · rw [innerNapoleonCenterB_def, sameHalfPlaneEquilateralVertex_def,
      ite_eq_left_iff.mpr (fun h => (h h2).elim), innerNapoleonVertexB_def]
  · rw [innerNapoleonCenterC_def, sameHalfPlaneEquilateralVertex_def,
      ite_eq_left_iff.mpr (fun h => (h h3).elim), innerNapoleonVertexC_def]

private lemma innerNapoleonCenters_of_neg {A B C : ℂ} (hneg : signedCross (B - A) (C - A) < 0) :
    innerNapoleonCenterA A B C = innerNapoleonVertexA A C B ∧
      innerNapoleonCenterB A B C = innerNapoleonVertexC A C B ∧
      innerNapoleonCenterC A B C = innerNapoleonVertexB A C B := by
  have h1 : ¬0 < signedCross (B - A) (C - A) := not_lt.mpr (le_of_lt hneg)
  have h2 : ¬0 < signedCross (C - B) (A - B) := by rwa [← signedCross_sub_cycle]
  have h3 : ¬0 < signedCross (A - C) (B - C) := by rwa [← signedCross_sub_cycle]
  refine ⟨?_, ?_, ?_⟩
  · rw [innerNapoleonCenterA_def, sameHalfPlaneEquilateralVertex_def,
      ite_eq_right_iff.mpr (fun h => (h1 h).elim), ← inwardEquilateralVertex_swap,
      innerNapoleonVertexA_def, triangleCenterComplex_def, triangleCenterComplex_def]; ring
  · rw [innerNapoleonCenterB_def, sameHalfPlaneEquilateralVertex_def,
      ite_eq_right_iff.mpr (fun h => (h2 h).elim), ← inwardEquilateralVertex_swap,
      innerNapoleonVertexC_def, triangleCenterComplex_def, triangleCenterComplex_def]; ring
  · rw [innerNapoleonCenterC_def, sameHalfPlaneEquilateralVertex_def,
      ite_eq_right_iff.mpr (fun h => (h3 h).elim), ← inwardEquilateralVertex_swap,
      innerNapoleonVertexB_def, triangleCenterComplex_def, triangleCenterComplex_def]; ring

private lemma signedCross_sub_reverse (X Y P : ℂ) :
    signedCross (X - Y) (P - Y) = -signedCross (Y - X) (P - X) := by
  rw [signedCross_eq, signedCross_eq]; simp only [sub_re, sub_im]; ring

private lemma sameOpenHalfPlane_swap_line {X Y P Q : ℂ} :
    SameOpenHalfPlane Y X P Q ↔ SameOpenHalfPlane X Y P Q := by
  rw [sameOpenHalfPlane_iff, sameOpenHalfPlane_iff, signedCross_sub_reverse X Y P,
    signedCross_sub_reverse X Y Q, neg_mul_neg]

private lemma oppositeOpenHalfPlane_swap_line {X Y P Q : ℂ} :
    OppositeOpenHalfPlane Y X P Q ↔ OppositeOpenHalfPlane X Y P Q := by
  rw [oppositeOpenHalfPlane_iff, oppositeOpenHalfPlane_iff, signedCross_sub_reverse X Y P,
    signedCross_sub_reverse X Y Q, neg_mul_neg]

private lemma not_collinear_cycle {A B C : ℂ} (hne : ¬Collinear ℝ ({A, B, C} : Set ℂ)) :
    ¬Collinear ℝ ({B, C, A} : Set ℂ) := by
  rw [not_collinear_iff_signedCross_ne_zero] at hne ⊢; rwa [← signedCross_sub_cycle]

private lemma sameHalfPlaneEquilateralVertex_side_spec {A B C : ℂ}
    (hne : ¬Collinear ℝ ({A, B, C} : Set ℂ)) :
    dist (sameHalfPlaneEquilateralVertex A B C) B = dist B C ∧
      dist (sameHalfPlaneEquilateralVertex A B C) C = dist B C ∧
      SameOpenHalfPlane B C (sameHalfPlaneEquilateralVertex A B C) A := by
  rcases lt_or_gt_of_ne ((not_collinear_iff_signedCross_ne_zero A B C).mp hne) with hneg | hpos
  · have hpos' : IsPosOrientedTriangle A C B := by
      rw [isPosOrientedTriangle_iff, signedCross_sub_swap]; linarith
    have h1 : ¬0 < signedCross (B - A) (C - A) := not_lt.mpr (le_of_lt hneg)
    rw [sameHalfPlaneEquilateralVertex_def, ite_eq_right_iff.mpr (fun h => (h1 h).elim)]
    refine ⟨(dist_outwardEquilateralVertex B C).1, (dist_outwardEquilateralVertex B C).2, ?_⟩
    rw [← inwardEquilateralVertex_swap]
    exact sameOpenHalfPlane_swap_line.mp (inwardEquilateralVertex_sameOpenHalfPlane hpos').1
  · rw [sameHalfPlaneEquilateralVertex_def, ite_eq_left_iff.mpr (fun h => (h hpos).elim)]
    exact ⟨(dist_inwardEquilateralVertex B C).1, (dist_inwardEquilateralVertex B C).2,
      (inwardEquilateralVertex_sameOpenHalfPlane hpos).1⟩

private lemma oppositeHalfPlaneEquilateralVertex_side_spec {A B C : ℂ}
    (hne : ¬Collinear ℝ ({A, B, C} : Set ℂ)) :
    dist (oppositeHalfPlaneEquilateralVertex A B C) B = dist B C ∧
      dist (oppositeHalfPlaneEquilateralVertex A B C) C = dist B C ∧
      OppositeOpenHalfPlane B C (oppositeHalfPlaneEquilateralVertex A B C) A := by
  rcases lt_or_gt_of_ne ((not_collinear_iff_signedCross_ne_zero A B C).mp hne) with hneg | hpos
  · have hpos' : IsPosOrientedTriangle A C B := by
      rw [isPosOrientedTriangle_iff, signedCross_sub_swap]; linarith
    have h1 : ¬0 < signedCross (B - A) (C - A) := not_lt.mpr (le_of_lt hneg)
    rw [oppositeHalfPlaneEquilateralVertex_def, ite_eq_right_iff.mpr (fun h => (h1 h).elim)]
    refine ⟨(dist_inwardEquilateralVertex B C).1, (dist_inwardEquilateralVertex B C).2, ?_⟩
    rw [← outwardEquilateralVertex_swap]
    exact oppositeOpenHalfPlane_swap_line.mp
      (outwardEquilateralVertex_oppositeOpenHalfPlane hpos').1
  · rw [oppositeHalfPlaneEquilateralVertex_def, ite_eq_left_iff.mpr (fun h => (h hpos).elim)]
    exact ⟨(dist_outwardEquilateralVertex B C).1, (dist_outwardEquilateralVertex B C).2,
      (outwardEquilateralVertex_oppositeOpenHalfPlane hpos).1⟩

/-- Specification of `sameHalfPlaneEquilateralVertex`: for any non-collinear triangle $ABC$, the
erected triangles $A'BC$, $AB'C$, $ABC'$ are equilateral and $A', B', C'$ lie in the same open
half-planes as $A, B, C$ with respect to sides $BC, CA, AB$. -/
theorem sameHalfPlaneEquilateralVertex_spec {A B C : ℂ}
    (hne : ¬Collinear ℝ ({A, B, C} : Set ℂ)) :
    (dist (sameHalfPlaneEquilateralVertex A B C) B = dist B C ∧
        dist (sameHalfPlaneEquilateralVertex A B C) C = dist B C ∧
        SameOpenHalfPlane B C (sameHalfPlaneEquilateralVertex A B C) A) ∧
      (dist (sameHalfPlaneEquilateralVertex B C A) C = dist C A ∧
        dist (sameHalfPlaneEquilateralVertex B C A) A = dist C A ∧
        SameOpenHalfPlane C A (sameHalfPlaneEquilateralVertex B C A) B) ∧
      (dist (sameHalfPlaneEquilateralVertex C A B) A = dist A B ∧
        dist (sameHalfPlaneEquilateralVertex C A B) B = dist A B ∧
        SameOpenHalfPlane A B (sameHalfPlaneEquilateralVertex C A B) C) :=
  ⟨sameHalfPlaneEquilateralVertex_side_spec hne,
    sameHalfPlaneEquilateralVertex_side_spec (not_collinear_cycle hne),
    sameHalfPlaneEquilateralVertex_side_spec (not_collinear_cycle (not_collinear_cycle hne))⟩

/-- Specification of `oppositeHalfPlaneEquilateralVertex`: for any non-collinear triangle $ABC$,
the outward equilateral vertices lie in the opposite open half-planes from $A, B, C$. -/
theorem oppositeHalfPlaneEquilateralVertex_spec {A B C : ℂ}
    (hne : ¬Collinear ℝ ({A, B, C} : Set ℂ)) :
    (dist (oppositeHalfPlaneEquilateralVertex A B C) B = dist B C ∧
        dist (oppositeHalfPlaneEquilateralVertex A B C) C = dist B C ∧
        OppositeOpenHalfPlane B C (oppositeHalfPlaneEquilateralVertex A B C) A) ∧
      (dist (oppositeHalfPlaneEquilateralVertex B C A) C = dist C A ∧
        dist (oppositeHalfPlaneEquilateralVertex B C A) A = dist C A ∧
        OppositeOpenHalfPlane C A (oppositeHalfPlaneEquilateralVertex B C A) B) ∧
      (dist (oppositeHalfPlaneEquilateralVertex C A B) A = dist A B ∧
        dist (oppositeHalfPlaneEquilateralVertex C A B) B = dist A B ∧
        OppositeOpenHalfPlane A B (oppositeHalfPlaneEquilateralVertex C A B) C) :=
  ⟨oppositeHalfPlaneEquilateralVertex_side_spec hne,
    oppositeHalfPlaneEquilateralVertex_side_spec (not_collinear_cycle hne),
    oppositeHalfPlaneEquilateralVertex_side_spec (not_collinear_cycle (not_collinear_cycle hne))⟩

/-- For any non-collinear triangle $ABC$, `firstFermatPointGeom A B C` lies on all three outward
Fermat lines. -/
theorem firstFermatPointGeom_mem_outwardFermatLines {A B C : ℂ}
    (hne : ¬Collinear ℝ ({A, B, C} : Set ℂ)) :
    firstFermatPointGeom A B C ∈ line[ℝ, A, oppositeHalfPlaneEquilateralVertex A B C] ∧
      firstFermatPointGeom A B C ∈ line[ℝ, B, oppositeHalfPlaneEquilateralVertex B C A] ∧
      firstFermatPointGeom A B C ∈ line[ℝ, C, oppositeHalfPlaneEquilateralVertex C A B] := by
  rcases lt_or_gt_of_ne ((not_collinear_iff_signedCross_ne_zero A B C).mp hne) with hneg | hpos
  · have h1 : ¬0 < signedCross (B - A) (C - A) := not_lt.mpr (le_of_lt hneg)
    have h2 : ¬0 < signedCross (C - B) (A - B) := by rwa [← signedCross_sub_cycle]
    have h3 : ¬0 < signedCross (A - C) (B - C) := by rwa [← signedCross_sub_cycle]
    have hu : fourierModePos A B C ≠ 0 := fourierModePos_ne_zero_of_signedCross_lt_zero hneg
    rw [firstFermatPointGeom_def, ite_eq_right_iff.mpr (fun h => (h1 h).elim),
      oppositeHalfPlaneEquilateralVertex_def, ite_eq_right_iff.mpr (fun h => (h1 h).elim),
      oppositeHalfPlaneEquilateralVertex_def, ite_eq_right_iff.mpr (fun h => (h2 h).elim),
      oppositeHalfPlaneEquilateralVertex_def, ite_eq_right_iff.mpr (fun h => (h3 h).elim)]
    exact secondFermatPointComplex_mem_fermatLines hu
  · have h2 : 0 < signedCross (C - B) (A - B) := by rwa [← signedCross_sub_cycle]
    have h3 : 0 < signedCross (A - C) (B - C) := by rwa [← signedCross_sub_cycle]
    have hv : fourierModeNeg A B C ≠ 0 := fourierModeNeg_ne_zero_of_isPosOrientedTriangle hpos
    rw [firstFermatPointGeom_def, ite_eq_left_iff.mpr (fun h => (h hpos).elim),
      oppositeHalfPlaneEquilateralVertex_def, ite_eq_left_iff.mpr (fun h => (h hpos).elim),
      oppositeHalfPlaneEquilateralVertex_def, ite_eq_left_iff.mpr (fun h => (h h2).elim),
      oppositeHalfPlaneEquilateralVertex_def, ite_eq_left_iff.mpr (fun h => (h h3).elim)]
    exact firstFermatPointComplex_mem_fermatLines hv

/-- **Orientation-independent Example 1 (Concyclicity)**: For any non-collinear triangle $ABC$
(counterclockwise or clockwise), the three inner Napoleon centers and the geometric first Fermat
point are concyclic. -/
theorem example1_innerNapoleon_fermat_concyclic_of_not_collinear {A B C : ℂ}
    (hne : ¬Collinear ℝ ({A, B, C} : Set ℂ)) :
    EuclideanGeometry.Concyclic
      ({innerNapoleonCenterA A B C, innerNapoleonCenterB A B C,
        innerNapoleonCenterC A B C, firstFermatPointGeom A B C} : Set ℂ) := by
  rcases lt_or_gt_of_ne ((not_collinear_iff_signedCross_ne_zero A B C).mp hne) with hneg | hpos
  · have h1 : ¬0 < signedCross (B - A) (C - A) := not_lt.mpr (le_of_lt hneg)
    obtain ⟨hA, hB, hC⟩ := innerNapoleonCenters_of_neg hneg
    have hF : firstFermatPointGeom A B C = firstFermatPointComplex A C B := by
      rw [firstFermatPointGeom_def, ite_eq_right_iff.mpr (fun h => (h1 h).elim),
        firstFermatPointComplex_swap]
    have hv' : fourierModeNeg A C B ≠ 0 := by
      rw [fourierModeNeg_swap]; exact fourierModePos_ne_zero_of_signedCross_lt_zero hneg
    have hset : ({innerNapoleonCenterA A B C, innerNapoleonCenterB A B C,
          innerNapoleonCenterC A B C, firstFermatPointGeom A B C} : Set ℂ) =
        {innerNapoleonVertexA A C B, innerNapoleonVertexB A C B,
          innerNapoleonVertexC A C B, firstFermatPointComplex A C B} := by
      rw [hA, hB, hC, hF]; ext z; simp only [mem_insert_iff, mem_singleton_iff]; tauto
    rw [hset]; exact example1_innerNapoleon_fermat_concyclic hv'
  · obtain ⟨hA, hB, hC⟩ := innerNapoleonCenters_of_pos hpos
    have hF : firstFermatPointGeom A B C = firstFermatPointComplex A B C := by
      rw [firstFermatPointGeom_def, ite_eq_left_iff.mpr (fun h => (h hpos).elim)]
    have hv : fourierModeNeg A B C ≠ 0 := fourierModeNeg_ne_zero_of_isPosOrientedTriangle hpos
    rw [hA, hB, hC, hF]; exact example1_innerNapoleon_fermat_concyclic hv

/-- When $ABC$ is non-collinear and `innerNapoleonCenterA A B C ≠ innerNapoleonCenterB A B C`,
the orientation-independent inner Napoleon centers are affinely independent over $\mathbb{R}$. -/
theorem affineIndependent_innerNapoleonCenters {A B C : ℂ}
    (hne : ¬Collinear ℝ ({A, B, C} : Set ℂ))
    (hnab : innerNapoleonCenterA A B C ≠ innerNapoleonCenterB A B C) :
    AffineIndependent ℝ
      ![innerNapoleonCenterA A B C, innerNapoleonCenterB A B C, innerNapoleonCenterC A B C] := by
  rcases lt_or_gt_of_ne ((not_collinear_iff_signedCross_ne_zero A B C).mp hne) with hneg | hpos
  · obtain ⟨hA, hB, hC⟩ := innerNapoleonCenters_of_neg hneg
    have hu' : fourierModePos A C B ≠ 0 := fun hu ↦ hnab <| by
      rw [hA, hB, innerNapoleonVertexA_eq, innerNapoleonVertexC_eq, hu, zero_div, mul_zero,
        zero_div]
    let e : Fin 3 ≃ Fin 3 := Equiv.swap 1 2
    have hcomp : ![innerNapoleonCenterA A B C, innerNapoleonCenterB A B C,
          innerNapoleonCenterC A B C] =
        ![innerNapoleonVertexA A C B, innerNapoleonVertexB A C B,
          innerNapoleonVertexC A C B] ∘ e := by
      funext i; fin_cases i
      · change innerNapoleonCenterA A B C = innerNapoleonVertexA A C B; exact hA
      · change innerNapoleonCenterB A B C = innerNapoleonVertexC A C B; exact hB
      · change innerNapoleonCenterC A B C = innerNapoleonVertexB A C B; exact hC
    rw [hcomp]; exact (affineIndependent_innerNapoleonVertices hu').comp_embedding e.toEmbedding
  · obtain ⟨hA, hB, hC⟩ := innerNapoleonCenters_of_pos hpos
    have hu : fourierModePos A B C ≠ 0 := fun hu0 ↦ hnab <| by
      rw [hA, hB, innerNapoleonVertexA_eq, innerNapoleonVertexB_eq, hu0, zero_div, mul_zero,
        zero_div]
    rw [hA, hB, hC]; exact affineIndependent_innerNapoleonVertices hu

/-- Bundled orientation-independent inner Napoleon triangle $O_a O_b O_c$ for any non-collinear
triangle $ABC$ with distinct inner Napoleon centers. -/
noncomputable def innerNapoleonGeomTriangle (A B C : ℂ)
    (hne : ¬Collinear ℝ ({A, B, C} : Set ℂ))
    (hnab : innerNapoleonCenterA A B C ≠ innerNapoleonCenterB A B C) :
    Affine.Triangle ℝ ℂ :=
  ⟨![innerNapoleonCenterA A B C, innerNapoleonCenterB A B C, innerNapoleonCenterC A B C],
    affineIndependent_innerNapoleonCenters hne hnab⟩

/-- Definitional unfolding of `innerNapoleonGeomTriangle`. -/
theorem innerNapoleonGeomTriangle_def (A B C : ℂ)
    (hne : ¬Collinear ℝ ({A, B, C} : Set ℂ))
    (hnab : innerNapoleonCenterA A B C ≠ innerNapoleonCenterB A B C) :
    innerNapoleonGeomTriangle A B C hne hnab =
      ⟨![innerNapoleonCenterA A B C, innerNapoleonCenterB A B C, innerNapoleonCenterC A B C],
        affineIndependent_innerNapoleonCenters hne hnab⟩ := by rfl

/-- Vertex array of `innerNapoleonGeomTriangle`. -/
@[simp]
theorem innerNapoleonGeomTriangle_points (A B C : ℂ)
    (hne : ¬Collinear ℝ ({A, B, C} : Set ℂ))
    (hnab : innerNapoleonCenterA A B C ≠ innerNapoleonCenterB A B C) :
    (innerNapoleonGeomTriangle A B C hne hnab).points =
      ![innerNapoleonCenterA A B C, innerNapoleonCenterB A B C, innerNapoleonCenterC A B C] := by
  rfl

/-- **Orientation-independent Example 1 (Equilateral Inner Napoleon Triangle & Circumsphere)**:
for any non-collinear triangle $ABC$ (counterclockwise or clockwise) with
`innerNapoleonCenterA A B C ≠ innerNapoleonCenterB A B C`, the three inner Napoleon centers form
an equilateral `Affine.Triangle ℝ ℂ` whose circumsphere contains `firstFermatPointGeom A B C`. -/
theorem example1_innerNapoleon_equilateral_and_circumsphere_of_not_collinear {A B C : ℂ}
    (hne : ¬Collinear ℝ ({A, B, C} : Set ℂ))
    (hnab : innerNapoleonCenterA A B C ≠ innerNapoleonCenterB A B C) :
    (innerNapoleonGeomTriangle A B C hne hnab).Equilateral ∧
      firstFermatPointGeom A B C ∈ (innerNapoleonGeomTriangle A B C hne hnab).circumsphere := by
  have htop : affineSpan ℝ (range (innerNapoleonGeomTriangle A B C hne hnab).points) = ⊤ :=
    (innerNapoleonGeomTriangle A B C hne hnab).independent
      |>.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp [Complex.finrank_real_complex])
  have hmem : triangleCenterComplex A B C ∈
      affineSpan ℝ (range (innerNapoleonGeomTriangle A B C hne hnab).points) := by
        rw [htop]; trivial
  rcases lt_or_gt_of_ne ((not_collinear_iff_signedCross_ne_zero A B C).mp hne) with hneg | hpos
  · have h1 : ¬0 < signedCross (B - A) (C - A) := not_lt.mpr (le_of_lt hneg)
    obtain ⟨hA, hB, hC⟩ := innerNapoleonCenters_of_neg hneg
    have hF : firstFermatPointGeom A B C = firstFermatPointComplex A C B := by
      rw [firstFermatPointGeom_def, ite_eq_right_iff.mpr (fun h => (h1 h).elim),
        firstFermatPointComplex_swap]
    have hv' : fourierModeNeg A C B ≠ 0 := by
      rw [fourierModeNeg_swap]; exact fourierModePos_ne_zero_of_signedCross_lt_zero hneg
    obtain ⟨hAB, hBC, hCA⟩ := dist_innerNapoleonVertices_pairwise A C B
    obtain ⟨hdA, hdB, hdC⟩ := dist_innerNapoleonVertices_center A C B
    rw [triangleCenterComplex_swap] at hdA hdB hdC
    have hdist : ∀ i : Fin 3, dist ((innerNapoleonGeomTriangle A B C hne hnab).points i)
        (triangleCenterComplex A B C) = ‖fourierModePos A C B‖ / 3 := by
      intro i; fin_cases i <;> simp [hA, hB, hC, hdA, hdB, hdC]
    refine ⟨?_, ?_⟩
    · rw [Affine.Triangle.equilateral_iff_dist_01_eq_02_and_dist_01_eq_12]
      simp only [innerNapoleonGeomTriangle_points, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, hA, hB, hC]
      rw [dist_comm (innerNapoleonVertexA A C B) (innerNapoleonVertexC A C B),
        dist_comm (innerNapoleonVertexC A C B) (innerNapoleonVertexB A C B)]
      exact ⟨hCA.trans hAB.symm, hCA.trans hBC.symm⟩
    · change dist (firstFermatPointGeom A B C)
          (innerNapoleonGeomTriangle A B C hne hnab).circumcenter =
        (innerNapoleonGeomTriangle A B C hne hnab).circumradius
      rw [((innerNapoleonGeomTriangle A B C hne hnab).eq_circumcenter_of_dist_eq hmem hdist).symm,
        ((innerNapoleonGeomTriangle A B C hne hnab).eq_circumradius_of_dist_eq hmem hdist).symm,
        hF, ← triangleCenterComplex_swap A B C, dist_firstFermatPoint_center hv']
  · obtain ⟨hA, hB, hC⟩ := innerNapoleonCenters_of_pos hpos
    have hF : firstFermatPointGeom A B C = firstFermatPointComplex A B C := by
      rw [firstFermatPointGeom_def, ite_eq_left_iff.mpr (fun h => (h hpos).elim)]
    have hv : fourierModeNeg A B C ≠ 0 := fourierModeNeg_ne_zero_of_isPosOrientedTriangle hpos
    obtain ⟨hAB, hBC, hCA⟩ := dist_innerNapoleonVertices_pairwise A B C
    obtain ⟨hdA, hdB, hdC⟩ := dist_innerNapoleonVertices_center A B C
    have hdist : ∀ i : Fin 3, dist ((innerNapoleonGeomTriangle A B C hne hnab).points i)
        (triangleCenterComplex A B C) = ‖fourierModePos A B C‖ / 3 := by
      intro i; fin_cases i <;> simp [hA, hB, hC, hdA, hdB, hdC]
    refine ⟨?_, ?_⟩
    · rw [Affine.Triangle.equilateral_iff_dist_01_eq_02_and_dist_01_eq_12]
      simp only [innerNapoleonGeomTriangle_points, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, hA, hB, hC]
      rw [dist_comm (innerNapoleonVertexA A B C) (innerNapoleonVertexC A B C)]
      exact ⟨hAB.trans hCA.symm, hAB.trans hBC.symm⟩
    · change dist (firstFermatPointGeom A B C)
          (innerNapoleonGeomTriangle A B C hne hnab).circumcenter =
        (innerNapoleonGeomTriangle A B C hne hnab).circumradius
      rw [((innerNapoleonGeomTriangle A B C hne hnab).eq_circumcenter_of_dist_eq hmem hdist).symm,
        ((innerNapoleonGeomTriangle A B C hne hnab).eq_circumradius_of_dist_eq hmem hdist).symm,
        hF, dist_firstFermatPoint_center hv]

/-- For a non-collinear non-equilateral triangle $ABC$ (of either orientation), the inner Napoleon
centers `innerNapoleonCenterA A B C` and `innerNapoleonCenterB A B C` are distinct. -/
theorem innerNapoleonCenterA_ne_B_of_not_equilateral {A B C : ℂ}
    (hne : ¬Collinear ℝ ({A, B, C} : Set ℂ))
    (hnotEq : ¬(dist A B = dist B C ∧ dist B C = dist C A)) :
    innerNapoleonCenterA A B C ≠ innerNapoleonCenterB A B C := by
  have hs3 : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  rcases lt_or_gt_of_ne ((not_collinear_iff_signedCross_ne_zero A B C).mp hne) with hneg | hpos
  · obtain ⟨hA, hB, _⟩ := innerNapoleonCenters_of_neg hneg
    intro heq
    have hd : dist (innerNapoleonVertexC A C B) (innerNapoleonVertexA A C B) = 0 := by
      rw [← hA, ← hB, heq, dist_self]
    have hpair := (dist_innerNapoleonVertices_pairwise A C B).2.2
    rw [hd] at hpair
    have hu' : fourierModePos A C B = 0 := norm_eq_zero.mp <|
      (mul_eq_zero.mp (by linarith : Real.sqrt 3 * ‖fourierModePos A C B‖ = 0)).resolve_left hs3
    obtain ⟨⟨h1, h2⟩, _⟩ := equilateral_and_dist_center_of_fourierModePos_eq_zero hu'
    rw [dist_comm A C, dist_comm C B] at h1; rw [dist_comm C B, dist_comm B A] at h2
    exact hnotEq ⟨h2.symm, h1.symm⟩
  · obtain ⟨hA, hB, _⟩ := innerNapoleonCenters_of_pos hpos
    intro heq
    have hd : dist (innerNapoleonVertexA A B C) (innerNapoleonVertexB A B C) = 0 := by
      rw [← hA, ← hB, heq, dist_self]
    have hpair := (dist_innerNapoleonVertices_pairwise A B C).1
    rw [hd] at hpair
    have hu : fourierModePos A B C = 0 := norm_eq_zero.mp <|
      (mul_eq_zero.mp (by linarith : Real.sqrt 3 * ‖fourierModePos A B C‖ = 0)).resolve_left hs3
    exact hnotEq (equilateral_and_dist_center_of_fourierModePos_eq_zero hu).1

private lemma fourierModePos_eq_zero_of_equilateral_of_pos {A B C : ℂ}
    (hpos : 0 < signedCross (B - A) (C - A))
    (heq : dist A B = dist B C ∧ dist B C = dist C A) :
    fourierModePos A B C = 0 := by
  set b : ℂ := B - A; set c : ℂ := C - A
  have hpos' : 0 < signedCross b c := hpos
  have hb : b ≠ 0 := by intro h0; rw [h0, signedCross_eq] at hpos'; simp at hpos'
  have hnb : ‖b‖ ≠ 0 := norm_ne_zero_iff.mpr hb
  have hnorm_c : ‖c‖ = ‖b‖ := by
    change ‖C - A‖ = ‖B - A‖
    rw [← dist_eq_norm C A, ← dist_eq_norm B A, dist_comm B A, heq.1, heq.2]
  have hnorm_cb : ‖c - b‖ = ‖b‖ := by
    have hcb : c - b = C - B := by dsimp [b, c]; ring
    rw [hcb, ← dist_eq_norm C B, dist_comm C B, ← heq.1, dist_comm A B, dist_eq_norm]
  set z : ℂ := c / b
  have hz_norm : ‖z‖ = 1 := by rw [norm_div, hnorm_c, div_self hnb]
  have hz1_norm : ‖z - 1‖ = 1 := by
    have hz1 : z - 1 = (c - b) / b := by dsimp [z]; rw [div_sub_one hb]
    rw [hz1, norm_div, hnorm_cb, div_self hnb]
  have hsq1 : z.re * z.re + z.im * z.im = 1 := by
    rw [← Complex.normSq_apply, ← Complex.sq_norm, hz_norm, one_pow]
  have hsq2 : (z.re - 1) * (z.re - 1) + z.im * z.im = 1 := by
    have h : ‖z - 1‖ ^ 2 = 1 := by rw [hz1_norm, one_pow]
    rw [Complex.sq_norm, Complex.normSq_apply, sub_re, one_re, sub_im, one_im, sub_zero] at h
    exact h
  have hz_re : z.re = 1 / 2 := by linear_combination (hsq1 - hsq2) / 2
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by positivity)
  have hz_im_sq : z.im ^ 2 = (Real.sqrt 3 / 2) ^ 2 := by
    linear_combination hsq1 - (z.re + 1 / 2) * hz_re - (1 / 4 : ℝ) * hs3
  have hcross_z : signedCross b c = z.im * Complex.normSq b := by
    have hc_eq : c = z * b := (div_mul_cancel₀ c hb).symm
    rw [signedCross_def, hc_eq, mul_assoc, Complex.mul_conj, mul_im, ofReal_re, ofReal_im,
      mul_zero, zero_add]
  have hz_im_pos : 0 < z.im :=
    pos_of_mul_pos_left (hcross_z ▸ hpos') (Complex.normSq_pos.mpr hb).le
  have hz_im : z.im = Real.sqrt 3 / 2 := (sq_eq_sq₀ hz_im_pos.le (by positivity)).mp hz_im_sq
  have hz_eq : z = -cubeRootOmega ^ 2 := by
    apply Complex.ext
    · rw [hz_re]; simp [cubeRootOmega_sq_eq]; norm_num
    · rw [hz_im]; simp [cubeRootOmega_sq_eq]
  have hc_rel : C - A = -cubeRootOmega ^ 2 * (B - A) := by
    change c = -cubeRootOmega ^ 2 * b; rw [← hz_eq]; exact (div_mul_cancel₀ c hb).symm
  rw [fourierModePos_def]
  linear_combination cubeRootOmega ^ 2 * hc_rel + A * cubeRootOmega_sq_add_self_add_one +
    cubeRootOmega * (A - B) * cubeRootOmega_cubed

private lemma sameHalfPlaneEquilateralVertex_of_pos {A B C : ℂ}
    (hpos : 0 < signedCross (B - A) (C - A)) (hu : fourierModePos A B C = 0) :
    sameHalfPlaneEquilateralVertex A B C = A := by
  rw [sameHalfPlaneEquilateralVertex_def, ite_eq_left_iff.mpr (fun h => (h hpos).elim)]
  exact (innerNapoleonVertices_eq_center_of_fourierModePos_eq_zero hu).1

private lemma sameHalfPlaneEquilateralVertex_of_neg {A B C : ℂ}
    (hneg : signedCross (B - A) (C - A) < 0) (hu : fourierModePos A C B = 0) :
    sameHalfPlaneEquilateralVertex A B C = A := by
  rw [sameHalfPlaneEquilateralVertex_def,
    ite_eq_right_iff.mpr (fun h => (not_lt.mpr hneg.le h).elim), ← inwardEquilateralVertex_swap]
  exact (innerNapoleonVertices_eq_center_of_fourierModePos_eq_zero hu).1

/-- **Undeformed Equilateral Case (Example 1, orientation-independent, `main.tex` line 123)**:
for any non-collinear equilateral triangle $ABC$ (of either orientation), the same-half-plane
vertices coincide with $A, B, C$ and all three inner Napoleon centers coincide with the center $G$
of $ABC$. -/
theorem innerNapoleonCenters_eq_center_of_equilateral {A B C : ℂ}
    (hne : ¬Collinear ℝ ({A, B, C} : Set ℂ))
    (heq : dist A B = dist B C ∧ dist B C = dist C A) :
    sameHalfPlaneEquilateralVertex A B C = A ∧
      sameHalfPlaneEquilateralVertex B C A = B ∧
      sameHalfPlaneEquilateralVertex C A B = C ∧
      innerNapoleonCenterA A B C = triangleCenterComplex A B C ∧
      innerNapoleonCenterB A B C = triangleCenterComplex A B C ∧
      innerNapoleonCenterC A B C = triangleCenterComplex A B C := by
  rcases lt_or_gt_of_ne ((not_collinear_iff_signedCross_ne_zero A B C).mp hne) with hneg | hpos
  · have hpos' : 0 < signedCross (C - A) (B - A) := by rw [signedCross_sub_swap]; linarith
    have heq' : dist A C = dist C B ∧ dist C B = dist B A :=
      ⟨by rw [dist_comm A C, ← heq.2, dist_comm B C],
       by rw [dist_comm C B, ← heq.1, dist_comm A B]⟩
    have hu' : fourierModePos A C B = 0 := fourierModePos_eq_zero_of_equilateral_of_pos hpos' heq'
    have huCBA : fourierModePos C B A = 0 := by rw [fourierModePos_cycle, hu', mul_zero]
    have huBAC : fourierModePos B A C = 0 := by rw [fourierModePos_cycle, huCBA, mul_zero]
    have hnegBCA : signedCross (C - B) (A - B) < 0 := by rwa [← signedCross_sub_cycle]
    have hnegCAB : signedCross (A - C) (B - C) < 0 := by rwa [← signedCross_sub_cycle]
    have hA := sameHalfPlaneEquilateralVertex_of_neg hneg hu'
    have hB := sameHalfPlaneEquilateralVertex_of_neg hnegBCA huBAC
    have hC := sameHalfPlaneEquilateralVertex_of_neg hnegCAB huCBA
    exact ⟨hA, hB, hC, by rw [innerNapoleonCenterA_def, hA], by rw [innerNapoleonCenterB_def, hB],
      by rw [innerNapoleonCenterC_def, hC]⟩
  · have hu : fourierModePos A B C = 0 := fourierModePos_eq_zero_of_equilateral_of_pos hpos heq
    have huBCA : fourierModePos B C A = 0 := by rw [fourierModePos_cycle, hu, mul_zero]
    have huCAB : fourierModePos C A B = 0 := by rw [fourierModePos_cycle, huBCA, mul_zero]
    have hposBCA : 0 < signedCross (C - B) (A - B) := by rwa [← signedCross_sub_cycle]
    have hposCAB : 0 < signedCross (A - C) (B - C) := by rwa [← signedCross_sub_cycle]
    have hA := sameHalfPlaneEquilateralVertex_of_pos hpos hu
    have hB := sameHalfPlaneEquilateralVertex_of_pos hposBCA huBCA
    have hC := sameHalfPlaneEquilateralVertex_of_pos hposCAB huCAB
    exact ⟨hA, hB, hC, by rw [innerNapoleonCenterA_def, hA], by rw [innerNapoleonCenterB_def, hB],
      by rw [innerNapoleonCenterC_def, hC]⟩

/-- Non-vacuity witness: the non-equilateral, positively oriented triangle $A = 0$, $B = 2$,
$C = i$ in $\mathbb{C}$ satisfies `IsPosOrientedTriangle`, non-collinearity, `SameOpenHalfPlane` on
all three sides, nonzero Fourier modes, and all hypotheses and conclusions of **Example 1**. -/
theorem exists_nonEquilateral_witness_example1 :
    IsPosOrientedTriangle (0 : ℂ) 2 Complex.I ∧
      ¬Collinear ℝ ({(0 : ℂ), 2, Complex.I} : Set ℂ) ∧
      SameOpenHalfPlane (2 : ℂ) Complex.I (inwardEquilateralVertex 2 Complex.I) 0 ∧
      SameOpenHalfPlane Complex.I (0 : ℂ) (inwardEquilateralVertex Complex.I 0) 2 ∧
      SameOpenHalfPlane (0 : ℂ) 2 (inwardEquilateralVertex 0 2) Complex.I ∧
      fourierModePos (0 : ℂ) 2 Complex.I ≠ 0 ∧
      fourierModeNeg (0 : ℂ) 2 Complex.I ≠ 0 ∧
      (innerNapoleonTriangle (0 : ℂ) 2 Complex.I
        (by
          intro h
          have hre := congrArg Complex.re h
          simp [fourierModePos_def, cubeRootOmega_sq_eq] at hre
          nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)])).Equilateral ∧
      firstFermatPointComplex (0 : ℂ) 2 Complex.I ∈
        (innerNapoleonTriangle (0 : ℂ) 2 Complex.I
          (by
            intro h
            have hre := congrArg Complex.re h
            simp [fourierModePos_def, cubeRootOmega_sq_eq] at hre
            nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)])).circumsphere := by
  have hpos : IsPosOrientedTriangle (0 : ℂ) 2 Complex.I := by
    rw [isPosOrientedTriangle_iff, signedCross_eq]; norm_num
  have hne : ¬Collinear ℝ ({(0 : ℂ), 2, Complex.I} : Set ℂ) :=
    (not_collinear_iff_signedCross_ne_zero 0 2 Complex.I).mpr (ne_of_gt hpos)
  obtain ⟨hS1, hS2, hS3⟩ := inwardEquilateralVertex_sameOpenHalfPlane hpos
  have hu : fourierModePos (0 : ℂ) 2 Complex.I ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp [fourierModePos_def, cubeRootOmega_sq_eq] at hre
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have hv : fourierModeNeg (0 : ℂ) 2 Complex.I ≠ 0 :=
    fourierModeNeg_ne_zero_of_isPosOrientedTriangle hpos
  exact ⟨hpos, hne, hS1, hS2, hS3, hu, hv, example1_innerNapoleon_equilateral hu,
    example1_firstFermatPoint_mem_innerNapoleon_circumsphere hu hv⟩

end Papers.arxiv_1908_05084
