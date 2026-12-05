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
public import Mathlib.Geometry.Euclidean.Circumcenter
public import Mathlib.Geometry.Euclidean.NinePointCircle
public import Mathlib.Geometry.Euclidean.Projection
public import Mathlib.Geometry.Euclidean.Sphere.Basic

/-!
# Circumcevian Triangle and Nine-Point Center Reflections (Example 3)

This module formalizes Section 2.3, Example 3 of Alexander Skutin, *Cosmology of Plane Geometry*
(`arXiv:1908.05084v2`, lines 127–140).

Given a triangle $ABC$ with circumcircle $(ABC)$ centered at $O$ and a point $P$, let $AP, BP, CP$
meet $(ABC)$ a second time at $A', B', C'$ (the circumcevian triangle of $P$ with respect to
$ABC$), and let $N, N_a, N_b, N_c$ be the nine-point centers of $ABC, A'BC, B'AC, C'AB$.
Example 3 considers:
1. The reflections $N_a', N_b', N_c'$ of $N_a, N_b, N_c$ across the side lines $BC, AC, AB$.
2. The reflections $N_a'', N_b'', N_c''$ of $N_a, N_b, N_c$ across the side midpoints of
   $BC, AC, AB$.

We prove:
* **Nine-point center vector formula and circumcevian intersections**: on any real Euclidean affine
  space $(V, P)$, the nine-point center $N$ of a triangle $T$ with circumcenter $O$ satisfies
  $N -_{\mathrm{v}} O = \frac{1}{2}\sum_{i=0}^2 (T_i -_{\mathrm{v}} O)$, the second circumcircle
  intersection `secondCircleIntersection O V₀ P₀` lies on `line[ℝ, V₀, P₀]` and on the sphere of
  center $O$ through $V_0$, and the chord midpoint $M = \mathrm{midpoint}(V_0, V')$ satisfies
  $\langle M -_{\mathrm{v}} O, P_0 -_{\mathrm{v}} M \rangle = 0$ and
  $d(M, \mathrm{midpoint}(O, P_0)) = d(O, P_0) / 2$.
* **Example 3, Part 2 (midpoint reflections are concyclic)**: in any real Euclidean affine space,
  the midpoint reflections $N_a'', N_b'', N_c''$ satisfy
  $N -_{\mathrm{v}} N_a'' = \mathrm{midpoint}(A, A') -_{\mathrm{v}} O$ (and cyclically), so
  $N_a'', N_b'', N_c'', N$ all lie at distance $d(O, P_0) / 2$ from the center
  $C'' = N -_{\mathrm{v}} \frac{1}{2}(P_0 -_{\mathrm{v}} O)$ and hence are cospherical (and
  concyclic).
* **Undeformed equilateral coincidence**: when $ABC$ is equilateral and $P_0 = O$, the nine-point
  center $N$, the side-line reflections $N_a', N_b', N_c'$, and the midpoint reflections
  $N_a'', N_b'', N_c''$ all coincide with $O = N = P_0$.
* **Example 3, Part 1 (side-line reflections are concyclic)**: in the complex plane $\mathbb{C}$
  (and transferred to `EuclideanSpace ℝ (Fin 2)` via `EuclideanGeometry.planeToComplexL2`), the
  side-line reflections $N_a', N_b', N_c'$ and $N$ all lie at equal distance $R'$ from an explicit
  center $C'$ whenever $d(P_0, O) \ne R$, and hence are cospherical and concyclic.

## Main declarations

* `Papers.arxiv_1908_05084.triangleNinePointCenter`,
  `Papers.arxiv_1908_05084.triangleNinePointCenter_vsub_circumcenter`,
  `Papers.arxiv_1908_05084.ninePointCenterOfCircumcenter`:
  nine-point center of a Euclidean triangle and its vector formula relative to the circumcenter.
* `Papers.arxiv_1908_05084.secondCircleIntersection`,
  `Papers.arxiv_1908_05084.secondCircleIntersection_mem_line`,
  `Papers.arxiv_1908_05084.dist_secondCircleIntersection_center`,
  `Papers.arxiv_1908_05084.eq_secondCircleIntersection_of_mem_line_of_dist_eq`,
  `Papers.arxiv_1908_05084.dist_midpoint_chord_midpoint_center_eq_half_dist`:
  second intersection of a secant line with a sphere and the Thales distance identity for the chord
  midpoint.
* `Papers.arxiv_1908_05084.midpointReflectionA`,
  `Papers.arxiv_1908_05084.midpointReflectionB`,
  `Papers.arxiv_1908_05084.midpointReflectionC`,
  `Papers.arxiv_1908_05084.midpointReflectionCircleCenter`,
  `Papers.arxiv_1908_05084.example3_part2_midpointReflections_cospherical`,
  `Papers.arxiv_1908_05084.example3_part2_midpointReflections_concyclic`:
  **Example 3, Part 2** — concyclicity of $N_a'', N_b'', N_c'', N$.
* `Papers.arxiv_1908_05084.example3_undeformed_equilateral_coincidence`:
  **Example 3, Undeformed Case** — coincidence $N_a' = N_b' = N_c' = N_a'' = N_b'' = N_c'' = N = O$
  for an equilateral triangle with $P_0 = O$.
* `Papers.arxiv_1908_05084.lineReflectionA`,
  `Papers.arxiv_1908_05084.lineReflectionB`,
  `Papers.arxiv_1908_05084.lineReflectionC`,
  `Papers.arxiv_1908_05084.lineReflectionCircleCenter`,
  `Papers.arxiv_1908_05084.lineReflectionCircleRadius`,
  `Papers.arxiv_1908_05084.example3_part1_lineReflections_cospherical`,
  `Papers.arxiv_1908_05084.example3_part1_lineReflections_concyclic`,
  `Papers.arxiv_1908_05084.example3_triangle_concyclic`:
  **Example 3, Part 1** — concyclicity of $N_a', N_b', N_c', N$, including the integrated
  `Affine.Triangle` / `ninePointCircle.center` / `EuclideanGeometry.reflection` bridge.

## Source correspondence

* Section 2.3, Example 3 (`main.tex`, lines 127–140).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_1908_05084

open Affine AffineSubspace Complex EuclideanGeometry Set
open scoped Affine EuclideanGeometry Matrix RealInnerProductSpace

/-! ### Section 1: Nine-Point Centers, Circumcevian Intersections, and Chord Midpoints -/

section GeneralEuclidean

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

/-- The nine-point center $N$ of a Euclidean triangle $T$, defined as the center of Mathlib's
`Affine.Simplex.ninePointCircle`. -/
noncomputable def triangleNinePointCenter (T : Affine.Triangle ℝ P) : P :=
  T.ninePointCircle.center

/-- Definitional unfolding of `triangleNinePointCenter`. -/
theorem triangleNinePointCenter_def (T : Affine.Triangle ℝ P) :
    triangleNinePointCenter T = T.ninePointCircle.center := by rfl

/-- Vector formula for the nine-point center of a triangle $T$ relative to its circumcenter $O$:
$N -_{\mathrm{v}} O = \frac{1}{2}((T_0 -_{\mathrm{v}} O) + (T_1 -_{\mathrm{v}} O) +
(T_2 -_{\mathrm{v}} O))$. -/
theorem triangleNinePointCenter_vsub_circumcenter (T : Affine.Triangle ℝ P) :
    T.ninePointCircle.center -ᵥ T.circumcenter =
      (2 : ℝ)⁻¹ •
        ((T.points 0 -ᵥ T.circumcenter) + (T.points 1 -ᵥ T.circumcenter) +
          (T.points 2 -ᵥ T.circumcenter)) := by
  have hmonge : T.mongePoint -ᵥ T.circumcenter =
      (T.points 0 -ᵥ T.circumcenter) + (T.points 1 -ᵥ T.circumcenter) +
        (T.points 2 -ᵥ T.circumcenter) := by
    have h := T.smul_mongePoint_vsub_circumcenter_eq_sum_vsub
    rwa [zero_add, one_smul, Fin.sum_univ_three] at h
  have hnpc : T.ninePointCircle.center -ᵥ T.circumcenter =
      (2 : ℝ)⁻¹ • (T.mongePoint -ᵥ T.circumcenter) := by
    rw [Affine.Simplex.ninePointCircle_center,
      Affine.Simplex.mongePoint_eq_smul_vsub_vadd_circumcenter,
      vadd_vsub, vadd_vsub, Affine.Simplex.univ_centroid_eq, smul_smul]
    norm_num
  rw [hnpc, hmonge]

/-- The nine-point center $N = \frac{1}{2}((X -_{\mathrm{v}} O) + (Y -_{\mathrm{v}} O) +
(Z -_{\mathrm{v}} O)) +_{\mathrm{v}} O$ of three points $X, Y, Z$ on a sphere centered at $O$. -/
noncomputable def ninePointCenterOfCircumcenter (O X Y Z : P) : P :=
  (2 : ℝ)⁻¹ • ((X -ᵥ O) + (Y -ᵥ O) + (Z -ᵥ O)) +ᵥ O

/-- Definitional unfolding of `ninePointCenterOfCircumcenter`. -/
theorem ninePointCenterOfCircumcenter_def (O X Y Z : P) :
    ninePointCenterOfCircumcenter O X Y Z =
      (2 : ℝ)⁻¹ • ((X -ᵥ O) + (Y -ᵥ O) + (Z -ᵥ O)) +ᵥ O := by rfl

/-- Vector from the circumcenter $O$ to `ninePointCenterOfCircumcenter O X Y Z`. -/
@[simp]
theorem ninePointCenterOfCircumcenter_vsub_center (O X Y Z : P) :
    ninePointCenterOfCircumcenter O X Y Z -ᵥ O =
      (2 : ℝ)⁻¹ • ((X -ᵥ O) + (Y -ᵥ O) + (Z -ᵥ O)) :=
  vadd_vsub _ _

/-- For any triangle $T$ with circumcenter $O$, `T.ninePointCircle.center` coincides with
`ninePointCenterOfCircumcenter O (T.points 0) (T.points 1) (T.points 2)`. -/
theorem triangleNinePointCenter_eq_ninePointCenterOfCircumcenter
    (T : Affine.Triangle ℝ P) {O : P} (hO : T.circumcenter = O) :
    T.ninePointCircle.center =
      ninePointCenterOfCircumcenter O (T.points 0) (T.points 1) (T.points 2) := by
  subst hO
  rw [ninePointCenterOfCircumcenter_def, ← triangleNinePointCenter_vsub_circumcenter, vsub_vadd]

/-- If a triangle $T'$ has vertices at equal distance $R$ from a point $O$ in its affine span
(for instance, a subtriangle $A'BC$ inscribed in the circumsphere of $ABC$), then its nine-point
center equals `ninePointCenterOfCircumcenter O (T'.points 0) (T'.points 1) (T'.points 2)`. -/
theorem ninePointCircle_center_eq_ninePointCenterOfCircumcenter_of_dist_eq
    (T' : Affine.Triangle ℝ P) {O : P} {R : ℝ}
    (hO : O ∈ affineSpan ℝ (Set.range T'.points))
    (hdist : ∀ i : Fin 3, dist (T'.points i) O = R) :
    T'.ninePointCircle.center =
      ninePointCenterOfCircumcenter O (T'.points 0) (T'.points 1) (T'.points 2) :=
  triangleNinePointCenter_eq_ninePointCenterOfCircumcenter T'
    (T'.eq_circumcenter_of_dist_eq hO hdist).symm

/-- The second intersection $V'$ of the secant line through $V_0$ and $P_0$ with the sphere centered
at $O$ passing through $V_0$:
$V' = \mathrm{lineMap}(V_0, P_0, -2\langle V_0 -_{\mathrm{v}} O, P_0 -_{\mathrm{v}} V_0\rangle /
\lVert P_0 -_{\mathrm{v}} V_0\rVert^2)$. -/
noncomputable def secondCircleIntersection (O V₀ P₀ : P) : P :=
  AffineMap.lineMap V₀ P₀ (-2 * ⟪V₀ -ᵥ O, P₀ -ᵥ V₀⟫ / ‖P₀ -ᵥ V₀‖ ^ 2)

/-- Definitional unfolding of `secondCircleIntersection`. -/
theorem secondCircleIntersection_def (O V₀ P₀ : P) :
    secondCircleIntersection O V₀ P₀ =
      AffineMap.lineMap V₀ P₀ (-2 * ⟪V₀ -ᵥ O, P₀ -ᵥ V₀⟫ / ‖P₀ -ᵥ V₀‖ ^ 2) := by rfl

/-- The second circumcircle intersection `secondCircleIntersection O V₀ P₀` lies on the affine line
`line[ℝ, V₀, P₀]`. -/
theorem secondCircleIntersection_mem_line (O V₀ P₀ : P) :
    secondCircleIntersection O V₀ P₀ ∈ line[ℝ, V₀, P₀] :=
  AffineMap.lineMap_mem_affineSpan_pair _ _ _

/-- The vertex $V_0$, the point $P_0$, and `secondCircleIntersection O V₀ P₀` are collinear. -/
theorem collinear_secondCircleIntersection (O V₀ P₀ : P) :
    Collinear ℝ ({V₀, P₀, secondCircleIntersection O V₀ P₀} : Set P) := by
  rw [collinear_iff_of_mem (Set.mem_insert V₀ _)]
  refine ⟨P₀ -ᵥ V₀, fun x hx ↦ ?_⟩
  rcases hx with rfl | rfl | hx
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩
  · rcases Set.mem_singleton_iff.mp hx with rfl
    exact ⟨-2 * ⟪V₀ -ᵥ O, P₀ -ᵥ V₀⟫ / ‖P₀ -ᵥ V₀‖ ^ 2,
      by simp [secondCircleIntersection_def, AffineMap.lineMap_apply]⟩

/-- When $P_0 \ne V_0$, `secondCircleIntersection O V₀ P₀` lies at the same distance from $O$
as $V_0$. -/
theorem dist_secondCircleIntersection_center (O V₀ P₀ : P) (hP : P₀ ≠ V₀) :
    dist (secondCircleIntersection O V₀ P₀) O = dist V₀ O := by
  set u : V := V₀ -ᵥ O
  set d : V := P₀ -ᵥ V₀
  set t : ℝ := -2 * ⟪u, d⟫ / ‖d‖ ^ 2
  have hd : ‖d‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (vsub_ne_zero.mpr hP))
  have hvsub : secondCircleIntersection O V₀ P₀ -ᵥ O = u + t • d := by
    rw [secondCircleIntersection_def, AffineMap.lineMap_apply, vadd_vsub_assoc, add_comm]
  have hsq : ‖secondCircleIntersection O V₀ P₀ -ᵥ O‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [hvsub, @norm_add_sq_real V, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_smul_right]
    have ht : 2 * (t * ⟪u, d⟫) + t ^ 2 * ‖d‖ ^ 2 = 0 := by
      dsimp [t]; field_simp [hd]; ring
    linarith
  rw [dist_eq_norm_vsub V (secondCircleIntersection O V₀ P₀) O, dist_eq_norm_vsub V V₀ O]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- For any vertex $T_i$ of a triangle $T$ and any point $P_0 \ne T_i$, the second intersection
`secondCircleIntersection T.circumcenter (T.points i) P₀` lies on the circumsphere of $T$. -/
theorem secondCircleIntersection_mem_circumsphere (T : Affine.Triangle ℝ P) (i : Fin 3) (P₀ : P)
    (hP : P₀ ≠ T.points i) :
    secondCircleIntersection T.circumcenter (T.points i) P₀ ∈ T.circumsphere := by
  rw [EuclideanGeometry.mem_sphere, Affine.Simplex.circumsphere_center,
    Affine.Simplex.circumsphere_radius, dist_secondCircleIntersection_center _ _ _ hP,
    T.dist_circumcenter_eq_circumradius i]

/-- Uniqueness of the second sphere intersection: any point $V' \ne V_0$ on `line[ℝ, V₀, P₀]` with
$d(V', O) = d(V_0, O)$ equals `secondCircleIntersection O V₀ P₀`. -/
theorem eq_secondCircleIntersection_of_mem_line_of_dist_eq {O V₀ P₀ V' : P}
    (hline : V' ∈ line[ℝ, V₀, P₀]) (hdist : dist V' O = dist V₀ O) (hne : V' ≠ V₀) :
    V' = secondCircleIntersection O V₀ P₀ := by
  have hline' : (V' -ᵥ V₀) +ᵥ V₀ ∈ line[ℝ, V₀, P₀] := by rwa [vsub_vadd]
  obtain ⟨t, ht⟩ := vadd_left_mem_affineSpan_pair.mp hline'
  have hV' : V' = AffineMap.lineMap V₀ P₀ t := by rw [AffineMap.lineMap_apply, ht, vsub_vadd]
  subst hV'
  have ht0 : t ≠ 0 := by rintro rfl; exact hne (AffineMap.lineMap_apply_zero V₀ P₀)
  have hP : P₀ ≠ V₀ := by rintro rfl; exact hne (by simp)
  set u : V := V₀ -ᵥ O
  set d : V := P₀ -ᵥ V₀
  have hd : ‖d‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (vsub_ne_zero.mpr hP))
  have hvsub : AffineMap.lineMap V₀ P₀ t -ᵥ O = u + t • d := by
    rw [AffineMap.lineMap_apply, vadd_vsub_assoc, add_comm]
  have hsq : ‖u + t • d‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [← hvsub, ← dist_eq_norm_vsub V, ← dist_eq_norm_vsub V V₀ O, hdist]
  rw [@norm_add_sq_real V, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    real_inner_smul_right] at hsq
  have hquad : t * (2 * ⟪u, d⟫ + t * ‖d‖ ^ 2) = 0 := by linarith
  have hlin : 2 * ⟪u, d⟫ + t * ‖d‖ ^ 2 = 0 := (mul_eq_zero.mp hquad).resolve_left ht0
  have ht_eq : t = -2 * ⟪u, d⟫ / ‖d‖ ^ 2 := by rw [eq_div_iff hd]; linarith
  rw [secondCircleIntersection_def, ht_eq]

/-- For any chord $[V_0, V']$ of a sphere centered at $O$ ($d(V', O) = d(V_0, O)$) and any point
$P_0 \in \mathrm{line}[\mathbb{R}, V_0, V']$, the radius vector to the chord midpoint
$M = \mathrm{midpoint}(V_0, V')$ is orthogonal to $P_0 -_{\mathrm{v}} M$. -/
theorem inner_midpoint_vsub_center_vsub_midpoint_eq_zero {O V₀ V' P₀ : P}
    (hdist : dist V' O = dist V₀ O) (hline : P₀ ∈ line[ℝ, V₀, V']) :
    ⟪midpoint ℝ V₀ V' -ᵥ O, P₀ -ᵥ midpoint ℝ V₀ V'⟫ = 0 := by
  set M := midpoint ℝ V₀ V'
  have hM_mem : M ∈ line[ℝ, V₀, V'] := by
    rw [← vsub_vadd M V₀, vadd_left_mem_affineSpan_pair]
    exact ⟨(2 : ℝ)⁻¹, by rw [midpoint_vsub_left, invOf_eq_inv]⟩
  have hvsub_mem : P₀ -ᵥ M ∈ (line[ℝ, V₀, V']).direction := vsub_mem_direction hline hM_mem
  rw [direction_affineSpan, vectorSpan_pair] at hvsub_mem
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hvsub_mem
  have horth : ⟪M -ᵥ O, V₀ -ᵥ V'⟫ = 0 := by
    have hM_vsub : M -ᵥ O = (2 : ℝ)⁻¹ • ((V₀ -ᵥ O) + (V' -ᵥ O)) := by
      rw [midpoint_vsub, invOf_eq_inv, ← smul_add]
    have hVV : V₀ -ᵥ V' = (V₀ -ᵥ O) - (V' -ᵥ O) := (vsub_sub_vsub_cancel_right V₀ V' O).symm
    have hnorm : ‖V' -ᵥ O‖ = ‖V₀ -ᵥ O‖ := by simpa only [dist_eq_norm_vsub V] using hdist
    rw [hM_vsub, hVV, real_inner_smul_left, inner_add_left, inner_sub_right, inner_sub_right,
      real_inner_self_eq_norm_mul_norm, real_inner_self_eq_norm_mul_norm, hnorm,
      real_inner_comm (V₀ -ᵥ O) (V' -ᵥ O)]
    ring
  rw [← hr, real_inner_smul_right, horth, mul_zero]

/-- **Thales circle property for a sphere chord midpoint**: if $d(V', O) = d(V_0, O)$ and
$P_0 \in \mathrm{line}[\mathbb{R}, V_0, V']$, then the chord midpoint
$M = \mathrm{midpoint}(V_0, V')$ lies at distance $d(O, P_0) / 2$ from
$\mathrm{midpoint}(O, P_0)$. -/
theorem dist_midpoint_chord_midpoint_center_eq_half_dist {O V₀ V' P₀ : P}
    (hdist : dist V' O = dist V₀ O) (hline : P₀ ∈ line[ℝ, V₀, V']) :
    dist (midpoint ℝ V₀ V') (midpoint ℝ O P₀) = dist O P₀ / 2 := by
  set M := midpoint ℝ V₀ V'
  set u : V := M -ᵥ O
  set v : V := P₀ -ᵥ M
  have horth : ⟪u, v⟫ = 0 := inner_midpoint_vsub_center_vsub_midpoint_eq_zero hdist hline
  have hdiff : M -ᵥ midpoint ℝ O P₀ = (2 : ℝ)⁻¹ • (u - v) := by
    dsimp [u, v]
    rw [vsub_midpoint, invOf_eq_inv, ← smul_add, sub_eq_add_neg, neg_vsub_eq_vsub_rev]
  have hsum : P₀ -ᵥ O = u + v := by rw [add_comm]; exact (vsub_add_vsub_cancel P₀ M O).symm
  have hnorm_eq : ‖u - v‖ = ‖u + v‖ := by
    have hsq : ‖u - v‖ ^ 2 = ‖u + v‖ ^ 2 := by
      rw [@norm_sub_sq_real V, @norm_add_sq_real V, horth]; ring
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  rw [dist_eq_norm_vsub V M (midpoint ℝ O P₀), dist_comm O P₀, dist_eq_norm_vsub V P₀ O,
    hdiff, hsum, norm_smul, Real.norm_of_nonneg (by positivity), hnorm_eq, div_eq_inv_mul]

/-- The midpoint of $[V_0, \mathrm{secondCircleIntersection}(O, V_0, P_0)]$ lies at distance
$d(O, P_0) / 2$ from $\mathrm{midpoint}(O, P_0)$. -/
theorem dist_midpoint_secondCircleIntersection_midpoint_center (O V₀ P₀ : P) :
    dist (midpoint ℝ V₀ (secondCircleIntersection O V₀ P₀)) (midpoint ℝ O P₀) =
      dist O P₀ / 2 := by
  by_cases hP : P₀ = V₀
  · subst hP
    have hsec : secondCircleIntersection O P₀ P₀ = P₀ := by simp [secondCircleIntersection_def]
    rw [hsec, midpoint_self, dist_comm P₀ (midpoint ℝ O P₀), dist_eq_norm_vsub V,
      midpoint_vsub_right, invOf_eq_inv, norm_smul, Real.norm_of_nonneg (by positivity),
      ← dist_eq_norm_vsub V O P₀, div_eq_inv_mul]
  · set V' := secondCircleIntersection O V₀ P₀
    set u : V := V₀ -ᵥ O
    set d : V := P₀ -ᵥ V₀
    set t : ℝ := -2 * ⟪u, d⟫ / ‖d‖ ^ 2
    have hd : ‖d‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (vsub_ne_zero.mpr hP))
    have hV' : V' -ᵥ V₀ = t • d := by
      dsimp [V', d, t]; rw [secondCircleIntersection_def, AffineMap.lineMap_apply, vadd_vsub]
    have hM_vsub : midpoint ℝ V₀ V' -ᵥ O = u + (t / 2) • d := by
      calc
        midpoint ℝ V₀ V' -ᵥ O = (midpoint ℝ V₀ V' -ᵥ V₀) + (V₀ -ᵥ O) :=
          (vsub_add_vsub_cancel (midpoint ℝ V₀ V') V₀ O).symm
        _ = (V₀ -ᵥ O) + (2 : ℝ)⁻¹ • (V' -ᵥ V₀) := by
          rw [add_comm, midpoint_vsub_left, invOf_eq_inv]
        _ = u + (t / 2) • d := by rw [hV', smul_smul, div_eq_inv_mul]
    have hPM : P₀ -ᵥ midpoint ℝ V₀ V' = (1 - t / 2) • d := by
      have h1 : P₀ -ᵥ midpoint ℝ V₀ V' = (P₀ -ᵥ V₀) - (midpoint ℝ V₀ V' -ᵥ V₀) :=
        (vsub_sub_vsub_cancel_right P₀ (midpoint ℝ V₀ V') V₀).symm
      rw [h1, midpoint_vsub_left, invOf_eq_inv, hV']; dsimp [d]; module
    have horth : ⟪midpoint ℝ V₀ V' -ᵥ O, P₀ -ᵥ midpoint ℝ V₀ V'⟫ = 0 := by
      rw [hM_vsub, hPM, inner_add_left, real_inner_smul_right, real_inner_smul_left,
        real_inner_smul_right, real_inner_self_eq_norm_mul_norm, ← sq]
      have hinner : ⟪u, d⟫ + t / 2 * ‖d‖ ^ 2 = 0 := by
        have ht : t * ‖d‖ ^ 2 = -2 * ⟪u, d⟫ := div_mul_cancel₀ (-2 * ⟪u, d⟫) hd; linarith
      linear_combination (1 - t / 2) * hinner
    set uM : V := midpoint ℝ V₀ V' -ᵥ O
    set vM : V := P₀ -ᵥ midpoint ℝ V₀ V'
    have hdiff : midpoint ℝ V₀ V' -ᵥ midpoint ℝ O P₀ = (2 : ℝ)⁻¹ • (uM - vM) := by
      dsimp [uM, vM]
      rw [vsub_midpoint, invOf_eq_inv, ← smul_add, sub_eq_add_neg, neg_vsub_eq_vsub_rev]
    have hsum : P₀ -ᵥ O = uM + vM := by
      rw [add_comm]; exact (vsub_add_vsub_cancel P₀ (midpoint ℝ V₀ V') O).symm
    have hnorm_eq : ‖uM - vM‖ = ‖uM + vM‖ := by
      have hsq : ‖uM - vM‖ ^ 2 = ‖uM + vM‖ ^ 2 := by
        rw [@norm_sub_sq_real V, @norm_add_sq_real V, horth]; ring
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    rw [dist_eq_norm_vsub V (midpoint ℝ V₀ V') (midpoint ℝ O P₀), dist_comm O P₀,
      dist_eq_norm_vsub V P₀ O, hdiff, hsum, norm_smul, Real.norm_of_nonneg (by positivity),
      hnorm_eq, div_eq_inv_mul]

/-! ### Section 2: Example 3, Part 2 — Concyclicity of Midpoint Reflections -/

/-- The reflection $N_a''$ of the nine-point center $N_a$ of $A'BC$ across the midpoint of $BC$. -/
noncomputable def midpointReflectionA (O A' B C : P) : P :=
  AffineEquiv.pointReflection ℝ (midpoint ℝ B C) (ninePointCenterOfCircumcenter O A' B C)

/-- Definitional unfolding of `midpointReflectionA`. -/
theorem midpointReflectionA_def (O A' B C : P) :
    midpointReflectionA O A' B C =
      AffineEquiv.pointReflection ℝ (midpoint ℝ B C)
        (ninePointCenterOfCircumcenter O A' B C) := by rfl

/-- The reflection $N_b''$ of the nine-point center $N_b$ of $B'AC$ across the midpoint of $AC$. -/
noncomputable def midpointReflectionB (O A B' C : P) : P :=
  AffineEquiv.pointReflection ℝ (midpoint ℝ A C) (ninePointCenterOfCircumcenter O A B' C)

/-- Definitional unfolding of `midpointReflectionB`. -/
theorem midpointReflectionB_def (O A B' C : P) :
    midpointReflectionB O A B' C =
      AffineEquiv.pointReflection ℝ (midpoint ℝ A C)
        (ninePointCenterOfCircumcenter O A B' C) := by rfl

/-- The reflection $N_c''$ of the nine-point center $N_c$ of $C'AB$ across the midpoint of $AB$. -/
noncomputable def midpointReflectionC (O A B C' : P) : P :=
  AffineEquiv.pointReflection ℝ (midpoint ℝ A B) (ninePointCenterOfCircumcenter O A B C')

/-- Definitional unfolding of `midpointReflectionC`. -/
theorem midpointReflectionC_def (O A B C' : P) :
    midpointReflectionC O A B C' =
      AffineEquiv.pointReflection ℝ (midpoint ℝ A B)
        (ninePointCenterOfCircumcenter O A B C') := by rfl

/-- Symmetry of `midpointReflectionB` in `(A, B', C)` versus `midpointReflectionA` in
`(B', A, C)`. -/
theorem midpointReflectionB_eq_midpointReflectionA (O A B' C : P) :
    midpointReflectionB O A B' C = midpointReflectionA O B' A C := by
  rw [midpointReflectionB_def, midpointReflectionA_def, ninePointCenterOfCircumcenter_def,
    ninePointCenterOfCircumcenter_def, midpoint_comm A C]
  congr 3; abel

/-- Symmetry of `midpointReflectionC` in `(A, B, C')` versus `midpointReflectionA` in
`(C', A, B)`. -/
theorem midpointReflectionC_eq_midpointReflectionA (O A B C' : P) :
    midpointReflectionC O A B C' = midpointReflectionA O C' A B := by
  rw [midpointReflectionC_def, midpointReflectionA_def, ninePointCenterOfCircumcenter_def,
    ninePointCenterOfCircumcenter_def]
  congr 3; abel

/-- Key vector identity for Example 3, Part 2:
$N -_{\mathrm{v}} N_a'' = \mathrm{midpoint}(A, A') -_{\mathrm{v}} O$. -/
theorem ninePointCenter_vsub_midpointReflectionA (O A B C A' : P) :
    ninePointCenterOfCircumcenter O A B C -ᵥ midpointReflectionA O A' B C =
      midpoint ℝ A A' -ᵥ O := by
  have h1 : ninePointCenterOfCircumcenter O A B C -ᵥ midpointReflectionA O A' B C =
      (ninePointCenterOfCircumcenter O A B C -ᵥ O) - (midpointReflectionA O A' B C -ᵥ O) :=
    (vsub_sub_vsub_cancel_right _ _ O).symm
  have h2 : midpointReflectionA O A' B C -ᵥ O =
      (2 : ℝ) • (midpoint ℝ B C -ᵥ O) - (ninePointCenterOfCircumcenter O A' B C -ᵥ O) := by
    rw [midpointReflectionA_def, AffineEquiv.pointReflection_apply, vadd_vsub_assoc,
      ← vsub_sub_vsub_cancel_right (midpoint ℝ B C) _ O, two_smul, add_sub_right_comm]
  have h2mid : (2 : ℝ) • (midpoint ℝ B C -ᵥ O) = (B -ᵥ O) + (C -ᵥ O) := by
    rw [midpoint_vsub, invOf_eq_inv, ← smul_add, smul_smul]; norm_num
  rw [h1, h2, h2mid, ninePointCenterOfCircumcenter_vsub_center,
    ninePointCenterOfCircumcenter_vsub_center, midpoint_vsub, invOf_eq_inv]
  module

/-- Vector identity $N -_{\mathrm{v}} N_b'' = \mathrm{midpoint}(B, B') -_{\mathrm{v}} O$. -/
theorem ninePointCenter_vsub_midpointReflectionB (O A B C B' : P) :
    ninePointCenterOfCircumcenter O A B C -ᵥ midpointReflectionB O A B' C =
      midpoint ℝ B B' -ᵥ O := by
  have hN : ninePointCenterOfCircumcenter O A B C = ninePointCenterOfCircumcenter O B A C := by
    rw [ninePointCenterOfCircumcenter_def, ninePointCenterOfCircumcenter_def]; congr 2; abel
  rw [hN, midpointReflectionB_eq_midpointReflectionA]
  exact ninePointCenter_vsub_midpointReflectionA O B A C B'

/-- Vector identity $N -_{\mathrm{v}} N_c'' = \mathrm{midpoint}(C, C') -_{\mathrm{v}} O$. -/
theorem ninePointCenter_vsub_midpointReflectionC (O A B C C' : P) :
    ninePointCenterOfCircumcenter O A B C -ᵥ midpointReflectionC O A B C' =
      midpoint ℝ C C' -ᵥ O := by
  have hN : ninePointCenterOfCircumcenter O A B C = ninePointCenterOfCircumcenter O C A B := by
    rw [ninePointCenterOfCircumcenter_def, ninePointCenterOfCircumcenter_def]; congr 2; abel
  rw [hN, midpointReflectionC_eq_midpointReflectionA]
  exact ninePointCenter_vsub_midpointReflectionA O C A B C'

/-- The center $C'' = N -_{\mathrm{v}} \frac{1}{2}(P_0 -_{\mathrm{v}} O)$ of the circle passing
through $N_a'', N_b'', N_c'', N$ in Example 3, Part 2. -/
noncomputable def midpointReflectionCircleCenter (O A B C P₀ : P) : P :=
  -(2 : ℝ)⁻¹ • (P₀ -ᵥ O) +ᵥ ninePointCenterOfCircumcenter O A B C

/-- Definitional unfolding of `midpointReflectionCircleCenter`. -/
theorem midpointReflectionCircleCenter_def (O A B C P₀ : P) :
    midpointReflectionCircleCenter O A B C P₀ =
      -(2 : ℝ)⁻¹ • (P₀ -ᵥ O) +ᵥ ninePointCenterOfCircumcenter O A B C := by rfl

/-- The nine-point center $N$ lies at distance $d(O, P_0) / 2$ from
`midpointReflectionCircleCenter O A B C P₀`. -/
theorem dist_ninePointCenter_midpointReflectionCircleCenter (O A B C P₀ : P) :
    dist (ninePointCenterOfCircumcenter O A B C) (midpointReflectionCircleCenter O A B C P₀) =
      dist O P₀ / 2 := by
  rw [dist_comm, dist_eq_norm_vsub V (midpointReflectionCircleCenter O A B C P₀),
    midpointReflectionCircleCenter_def, vadd_vsub, norm_smul, norm_neg,
    Real.norm_of_nonneg (by positivity), dist_comm O P₀, dist_eq_norm_vsub V P₀ O,
    div_eq_inv_mul]

/-- Distance from $N_a''$ to `midpointReflectionCircleCenter O A B C P₀` equals
$d(\mathrm{midpoint}(A, A'), \mathrm{midpoint}(O, P_0))$. -/
theorem dist_midpointReflectionA_circleCenter_eq_dist_midpoint (O A B C A' P₀ : P) :
    dist (midpointReflectionA O A' B C) (midpointReflectionCircleCenter O A B C P₀) =
      dist (midpoint ℝ A A') (midpoint ℝ O P₀) := by
  have hvsub : midpointReflectionCircleCenter O A B C P₀ -ᵥ midpointReflectionA O A' B C =
      midpoint ℝ A A' -ᵥ midpoint ℝ O P₀ := by
    calc
      midpointReflectionCircleCenter O A B C P₀ -ᵥ midpointReflectionA O A' B C
          = (midpointReflectionCircleCenter O A B C P₀ -ᵥ ninePointCenterOfCircumcenter O A B C) +
              (ninePointCenterOfCircumcenter O A B C -ᵥ midpointReflectionA O A' B C) :=
        (vsub_add_vsub_cancel _ _ _).symm
      _ = -(2 : ℝ)⁻¹ • (P₀ -ᵥ O) + (midpoint ℝ A A' -ᵥ O) := by
        rw [midpointReflectionCircleCenter_def, vadd_vsub,
          ninePointCenter_vsub_midpointReflectionA]
      _ = (midpoint ℝ A A' -ᵥ O) - (midpoint ℝ O P₀ -ᵥ O) := by
        rw [midpoint_vsub_left, invOf_eq_inv]; module
      _ = midpoint ℝ A A' -ᵥ midpoint ℝ O P₀ := vsub_sub_vsub_cancel_right _ _ O
  rw [dist_comm, dist_eq_norm_vsub V (midpointReflectionCircleCenter O A B C P₀), hvsub,
    dist_eq_norm_vsub V]

/-- When $d(A', O) = d(A, O)$ and $P_0 \in \mathrm{line}[\mathbb{R}, A, A']$, the reflection
$N_a''$ lies at distance $d(O, P_0) / 2$ from `midpointReflectionCircleCenter O A B C P₀`. -/
theorem dist_midpointReflectionA_midpointReflectionCircleCenter {O A B C A' P₀ : P}
    (hdist : dist A' O = dist A O) (hline : P₀ ∈ line[ℝ, A, A']) :
    dist (midpointReflectionA O A' B C) (midpointReflectionCircleCenter O A B C P₀) =
      dist O P₀ / 2 := by
  rw [dist_midpointReflectionA_circleCenter_eq_dist_midpoint,
    dist_midpoint_chord_midpoint_center_eq_half_dist hdist hline]

/-- When $d(B', O) = d(B, O)$ and $P_0 \in \mathrm{line}[\mathbb{R}, B, B']$, the reflection
$N_b''$ lies at distance $d(O, P_0) / 2$ from `midpointReflectionCircleCenter O A B C P₀`. -/
theorem dist_midpointReflectionB_midpointReflectionCircleCenter {O A B C B' P₀ : P}
    (hdist : dist B' O = dist B O) (hline : P₀ ∈ line[ℝ, B, B']) :
    dist (midpointReflectionB O A B' C) (midpointReflectionCircleCenter O A B C P₀) =
      dist O P₀ / 2 := by
  have hC : midpointReflectionCircleCenter O A B C P₀ =
      midpointReflectionCircleCenter O B A C P₀ := by
    rw [midpointReflectionCircleCenter_def, midpointReflectionCircleCenter_def,
      ninePointCenterOfCircumcenter_def, ninePointCenterOfCircumcenter_def]
    congr 3; abel
  rw [midpointReflectionB_eq_midpointReflectionA, hC]
  exact dist_midpointReflectionA_midpointReflectionCircleCenter hdist hline

/-- When $d(C', O) = d(C, O)$ and $P_0 \in \mathrm{line}[\mathbb{R}, C, C']$, the reflection
$N_c''$ lies at distance $d(O, P_0) / 2$ from `midpointReflectionCircleCenter O A B C P₀`. -/
theorem dist_midpointReflectionC_midpointReflectionCircleCenter {O A B C C' P₀ : P}
    (hdist : dist C' O = dist C O) (hline : P₀ ∈ line[ℝ, C, C']) :
    dist (midpointReflectionC O A B C') (midpointReflectionCircleCenter O A B C P₀) =
      dist O P₀ / 2 := by
  have hC : midpointReflectionCircleCenter O A B C P₀ =
      midpointReflectionCircleCenter O C A B P₀ := by
    rw [midpointReflectionCircleCenter_def, midpointReflectionCircleCenter_def,
      ninePointCenterOfCircumcenter_def, ninePointCenterOfCircumcenter_def]
    congr 3; abel
  rw [midpointReflectionC_eq_midpointReflectionA, hC]
  exact dist_midpointReflectionA_midpointReflectionCircleCenter hdist hline

/-- **Example 3, Part 2 (cosphericality for general circumcevian chords)**: for any points
$A, B, C, A', B', C', O, P_0 \in P$ with $d(A', O) = d(A, O)$, $d(B', O) = d(B, O)$,
$d(C', O) = d(C, O)$ and $P_0$ lying on the lines $AA', BB', CC'$, the four points
$N_a'', N_b'', N_c'', N$ are cospherical (lying on the sphere centered at
`midpointReflectionCircleCenter O A B C P₀` of radius $d(O, P_0) / 2$). -/
theorem example3_part2_midpointReflections_cospherical_of_chords {O A B C A' B' C' P₀ : P}
    (hA : dist A' O = dist A O) (hB : dist B' O = dist B O) (hC : dist C' O = dist C O)
    (hlineA : P₀ ∈ line[ℝ, A, A']) (hlineB : P₀ ∈ line[ℝ, B, B'])
    (hlineC : P₀ ∈ line[ℝ, C, C']) :
    EuclideanGeometry.Cospherical
      ({midpointReflectionA O A' B C, midpointReflectionB O A B' C,
        midpointReflectionC O A B C', ninePointCenterOfCircumcenter O A B C} : Set P) := by
  refine ⟨midpointReflectionCircleCenter O A B C P₀, dist O P₀ / 2, fun x hx ↦ ?_⟩
  rcases hx with rfl | rfl | rfl | hx
  · exact dist_midpointReflectionA_midpointReflectionCircleCenter hA hlineA
  · exact dist_midpointReflectionB_midpointReflectionCircleCenter hB hlineB
  · exact dist_midpointReflectionC_midpointReflectionCircleCenter hC hlineC
  · rcases Set.mem_singleton_iff.mp hx with rfl
    exact dist_ninePointCenter_midpointReflectionCircleCenter O A B C P₀

/-- **Example 3, Part 2 (explicit `secondCircleIntersection` form)**: for any
$O, A, B, C, P_0 \in P$, putting $A' = \mathrm{secondCircleIntersection}(O, A, P_0)$,
$B' = \mathrm{secondCircleIntersection}(O, B, P_0)$, and
$C' = \mathrm{secondCircleIntersection}(O, C, P_0)$, all four points $N_a'', N_b'', N_c'', N$ lie
at distance $d(O, P_0) / 2$ from `midpointReflectionCircleCenter O A B C P₀` and hence are
cospherical. -/
theorem example3_part2_midpointReflections_cospherical (O A B C P₀ : P) :
    let A' := secondCircleIntersection O A P₀
    let B' := secondCircleIntersection O B P₀
    let C' := secondCircleIntersection O C P₀
    EuclideanGeometry.Cospherical
      ({midpointReflectionA O A' B C, midpointReflectionB O A B' C,
        midpointReflectionC O A B C', ninePointCenterOfCircumcenter O A B C} : Set P) := by
  intro A' B' C'
  have hC_B : midpointReflectionCircleCenter O A B C P₀ =
      midpointReflectionCircleCenter O B A C P₀ := by
    rw [midpointReflectionCircleCenter_def, midpointReflectionCircleCenter_def,
      ninePointCenterOfCircumcenter_def, ninePointCenterOfCircumcenter_def]
    congr 3; abel
  have hC_C : midpointReflectionCircleCenter O A B C P₀ =
      midpointReflectionCircleCenter O C A B P₀ := by
    rw [midpointReflectionCircleCenter_def, midpointReflectionCircleCenter_def,
      ninePointCenterOfCircumcenter_def, ninePointCenterOfCircumcenter_def]
    congr 3; abel
  refine ⟨midpointReflectionCircleCenter O A B C P₀, dist O P₀ / 2, fun x hx ↦ ?_⟩
  rcases hx with rfl | rfl | rfl | hx
  · rw [dist_midpointReflectionA_circleCenter_eq_dist_midpoint,
      dist_midpoint_secondCircleIntersection_midpoint_center]
  · rw [midpointReflectionB_eq_midpointReflectionA, hC_B,
      dist_midpointReflectionA_circleCenter_eq_dist_midpoint,
      dist_midpoint_secondCircleIntersection_midpoint_center]
  · rw [midpointReflectionC_eq_midpointReflectionA, hC_C,
      dist_midpointReflectionA_circleCenter_eq_dist_midpoint,
      dist_midpoint_secondCircleIntersection_midpoint_center]
  · rcases Set.mem_singleton_iff.mp hx with rfl
    exact dist_ninePointCenter_midpointReflectionCircleCenter O A B C P₀

/-- **Example 3, Part 2 (concyclicity in 2-dimensional Euclidean spaces)**: in any 2-dimensional
real Euclidean affine space $(V, P)$ (`Module.finrank ℝ V = 2`), the midpoint reflections
$N_a'', N_b'', N_c''$ and the nine-point center $N$ are concyclic. -/
theorem example3_part2_midpointReflections_concyclic [FiniteDimensional ℝ V]
    (hdim : Module.finrank ℝ V = 2) (O A B C P₀ : P) :
    let A' := secondCircleIntersection O A P₀
    let B' := secondCircleIntersection O B P₀
    let C' := secondCircleIntersection O C P₀
    EuclideanGeometry.Concyclic
      ({midpointReflectionA O A' B C, midpointReflectionB O A B' C,
        midpointReflectionC O A B C', ninePointCenterOfCircumcenter O A B C} : Set P) := by
  refine ⟨example3_part2_midpointReflections_cospherical O A B C P₀, ?_⟩
  rw [coplanar_iff_finrank_le_two]; exact (Submodule.finrank_le _).trans hdim.le

end GeneralEuclidean

/-! ### Section 3: Euclidean Line Reflection across a Chord and Undeformed Equilateral Case -/

/-- Euclidean reflection of $Z \in \mathbb{C}$ across the line through $X, Y \in \mathbb{C}$:
$X + \frac{Y - X}{\overline{Y - X}} \overline{Z - X}$. -/
noncomputable def lineReflectionComplex (X Y Z : ℂ) : ℂ :=
  X + (Y - X) / starRingEnd ℂ (Y - X) * starRingEnd ℂ (Z - X)

/-- Definitional unfolding of `lineReflectionComplex`. -/
theorem lineReflectionComplex_def (X Y Z : ℂ) :
    lineReflectionComplex X Y Z =
      X + (Y - X) / starRingEnd ℂ (Y - X) * starRingEnd ℂ (Z - X) := by rfl

/-- `lineReflectionComplex X Y` fixes $X$. -/
@[simp]
theorem lineReflectionComplex_self_left (X Y : ℂ) :
    lineReflectionComplex X Y X = X := by
  simp [lineReflectionComplex_def]

/-- When $X \ne Y$, `lineReflectionComplex X Y` fixes $Y$. -/
theorem lineReflectionComplex_self_right {X Y : ℂ} (hXY : X ≠ Y) :
    lineReflectionComplex X Y Y = Y := by
  have hd : starRingEnd ℂ (Y - X) ≠ 0 :=
    (map_ne_zero (starRingEnd ℂ)).mpr (sub_ne_zero.mpr hXY.symm)
  rw [lineReflectionComplex_def, div_mul_cancel₀ _ hd, add_sub_cancel]

/-- When $X \ne Y$, `lineReflectionComplex X Y Z` is at the same distance from $X$ as $Z$. -/
theorem dist_lineReflectionComplex_left {X Y : ℂ} (hXY : X ≠ Y) (Z : ℂ) :
    dist (lineReflectionComplex X Y Z) X = dist Z X := by
  have hd : ‖Y - X‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hXY.symm)
  rw [lineReflectionComplex_def, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_div,
    Complex.norm_conj, Complex.norm_conj, div_self hd, one_mul, ← dist_eq_norm]

/-- When $X \ne Y$, the midpoint of $Z$ and `lineReflectionComplex X Y Z` lies on
`line[ℝ, X, Y]`. -/
theorem midpoint_lineReflectionComplex_mem_line {X Y : ℂ} (hXY : X ≠ Y) (Z : ℂ) :
    midpoint ℝ Z (lineReflectionComplex X Y Z) ∈ line[ℝ, X, Y] := by
  set d : ℂ := Y - X
  set w : ℂ := Z - X
  have hd : d ≠ 0 := sub_ne_zero.mpr hXY.symm
  have hdc : starRingEnd ℂ d ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hd
  have hnorm : (‖d‖ : ℂ) ^ 2 = d * starRingEnd ℂ d := by
    rw [← ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  have hre : (2 : ℂ) * ((w * starRingEnd ℂ d).re : ℂ) =
      w * starRingEnd ℂ d + starRingEnd ℂ w * d := by
    apply Complex.ext <;> simp <;> ring
  have ht : (((w * starRingEnd ℂ d).re / ‖d‖ ^ 2 : ℝ) : ℂ) * d =
      (2 : ℂ)⁻¹ * (w + d / starRingEnd ℂ d * starRingEnd ℂ w) := by
    push_cast; rw [hnorm]; field_simp [hd, hdc]; linear_combination hre
  have hmid : midpoint ℝ Z (lineReflectionComplex X Y Z) =
      AffineMap.lineMap X Y ((w * starRingEnd ℂ d).re / ‖d‖ ^ 2) := by
    rw [midpoint_eq_smul_add, invOf_eq_inv, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add,
      Complex.real_smul, Complex.real_smul, lineReflectionComplex_def]
    change (((2 : ℝ)⁻¹ : ℝ) : ℂ) * (Z + (X + d / starRingEnd ℂ d * starRingEnd ℂ w)) =
      (((w * starRingEnd ℂ d).re / ‖d‖ ^ 2 : ℝ) : ℂ) * d + X
    rw [ht]; push_cast; dsimp [w]; ring
  rw [hmid]
  exact AffineMap.lineMap_mem_affineSpan_pair _ _ _

/-- For distinct points $X, Y \in \mathbb{C}$, the complex line-reflection formula
`lineReflectionComplex X Y Z` coincides with Mathlib's canonical Euclidean reflection
`EuclideanGeometry.reflection line[ℝ, X, Y] Z`. -/
theorem lineReflectionComplex_eq_reflection {X Y : ℂ} (hXY : X ≠ Y) (Z : ℂ) :
    lineReflectionComplex X Y Z = EuclideanGeometry.reflection line[ℝ, X, Y] Z := by
  set R : ℂ := lineReflectionComplex X Y Z
  set M : ℂ := midpoint ℝ Z R
  have hM : M ∈ line[ℝ, X, Y] := midpoint_lineReflectionComplex_mem_line hXY Z
  have hv : Z -ᵥ M ∈ (line[ℝ, X, Y]).directionᗮ := by
    rw [direction_affineSpan, vectorSpan_pair, Submodule.mem_orthogonal_singleton_iff_inner_right]
    set d : ℂ := Y - X
    set w : ℂ := Z - X
    have hdc : starRingEnd ℂ d ≠ 0 :=
      (map_ne_zero (starRingEnd ℂ)).mpr (sub_ne_zero.mpr hXY.symm)
    have hZM : Z -ᵥ M = (2 : ℂ)⁻¹ * (w - d / starRingEnd ℂ d * starRingEnd ℂ w) := by
      change Z - midpoint ℝ Z R = _
      rw [midpoint_eq_smul_add, invOf_eq_inv, Complex.real_smul]
      dsimp [R, d, w]; rw [lineReflectionComplex_def]; push_cast; ring
    have hprod : (Z -ᵥ M) * starRingEnd ℂ (X -ᵥ Y) =
        -(2 : ℂ)⁻¹ * (w * starRingEnd ℂ d - d * starRingEnd ℂ w) := by
      have hXYd : X -ᵥ Y = -d := by change X - Y = -(Y - X); ring
      rw [hZM, hXYd, map_neg]; field_simp [hdc]
    rw [Complex.inner, hprod]
    simp; ring
  have hrefl : EuclideanGeometry.reflection line[ℝ, X, Y] ((Z -ᵥ M) +ᵥ M) = -(Z -ᵥ M) +ᵥ M :=
    EuclideanGeometry.reflection_orthogonal_vadd hM hv
  rw [vsub_vadd] at hrefl
  rw [hrefl]
  change R = -(Z - M) + M
  dsimp [M]; rw [midpoint_eq_smul_add, invOf_eq_inv, Complex.real_smul]; push_cast; ring

private theorem mul_conj_sub_of_dist_eq {O X : ℂ} {R : ℝ} (hX : dist X O = R) :
    (X - O) * starRingEnd ℂ (X - O) = (R : ℂ) ^ 2 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ← dist_eq_norm, hX, ofReal_pow]

private theorem sub_ne_zero_of_dist_eq {O X : ℂ} {R : ℝ} (hX : dist X O = R) (hR : R ≠ 0) :
    X - O ≠ 0 := by
  rw [← norm_ne_zero_iff, ← dist_eq_norm, hX]; exact hR

/-- **Complex chord reflection formula**: if $X \ne Y$ lie on the circle centered at $O$ of radius
$R \ne 0$, then the reflection of $Z$ across the chord $XY$ satisfies
$\mathrm{lineReflectionComplex}(X, Y, Z) - O = (X - O) + (Y - O) -
\frac{(X - O)(Y - O)\overline{Z - O}}{R^2}$. -/
theorem lineReflectionComplex_sub_center_of_dist_eq {O X Y : ℂ} {R : ℝ}
    (hX : dist X O = R) (hY : dist Y O = R) (hR : R ≠ 0) (hXY : X ≠ Y) (Z : ℂ) :
    lineReflectionComplex X Y Z - O =
      (X - O) + (Y - O) - (X - O) * (Y - O) * starRingEnd ℂ (Z - O) / (R : ℂ) ^ 2 := by
  set x : ℂ := X - O
  set y : ℂ := Y - O
  set z : ℂ := Z - O
  have hx : x * starRingEnd ℂ x = (R : ℂ) ^ 2 := mul_conj_sub_of_dist_eq hX
  have hy : y * starRingEnd ℂ y = (R : ℂ) ^ 2 := mul_conj_sub_of_dist_eq hY
  have hRc : (R : ℂ) ≠ 0 := ofReal_ne_zero.mpr hR
  have hxy_sub : Y - X = y - x := by dsimp [x, y]; ring
  have hzx_sub : Z - X = z - x := by dsimp [x, z]; ring
  have hyx_c : starRingEnd ℂ (y - x) ≠ 0 := by
    rw [← hxy_sub]
    exact (map_ne_zero (starRingEnd ℂ)).mpr (sub_ne_zero.mpr hXY.symm)
  have hX_sub : X + (Y - X) / starRingEnd ℂ (Y - X) * starRingEnd ℂ (Z - X) - O =
      x + (y - x) / starRingEnd ℂ (y - x) * starRingEnd ℂ (z - x) := by
    rw [hxy_sub, hzx_sub]; dsimp [x]; ring
  rw [lineReflectionComplex_def, hX_sub]
  change x + (y - x) / starRingEnd ℂ (y - x) * starRingEnd ℂ (z - x) =
    x + y - x * y * starRingEnd ℂ z / (R : ℂ) ^ 2
  have hmap_yx : starRingEnd ℂ (y - x) = starRingEnd ℂ y - starRingEnd ℂ x := map_sub _ y x
  have hmap_zx : starRingEnd ℂ (z - x) = starRingEnd ℂ z - starRingEnd ℂ x := map_sub _ z x
  rw [hmap_yx] at hyx_c ⊢
  rw [hmap_zx]
  field_simp [hyx_c, hRc]
  linear_combination ((R : ℂ) ^ 2 - y * starRingEnd ℂ z) * hx +
    (x * starRingEnd ℂ z - (R : ℂ) ^ 2) * hy

/-- In $\mathbb{C}$, `ninePointCenterOfCircumcenter O X Y Z - O` equals
$((X - O) + (Y - O) + (Z - O)) / 2$. -/
theorem ninePointCenterOfCircumcenter_sub_center_complex (O X Y Z : ℂ) :
    ninePointCenterOfCircumcenter O X Y Z - O = ((X - O) + (Y - O) + (Z - O)) / 2 := by
  have h : ninePointCenterOfCircumcenter O X Y Z - O =
      ninePointCenterOfCircumcenter O X Y Z -ᵥ O := rfl
  rw [h, ninePointCenterOfCircumcenter_vsub_center]
  simp only [vsub_eq_sub, Complex.real_smul]; push_cast; ring

/-- The reflection $N_a'$ of the nine-point center $N_a$ of $A'BC$ across the side line $BC$. -/
noncomputable def lineReflectionA (O A' B C : ℂ) : ℂ :=
  lineReflectionComplex B C (ninePointCenterOfCircumcenter O A' B C)

/-- Definitional unfolding of `lineReflectionA`. -/
theorem lineReflectionA_def (O A' B C : ℂ) :
    lineReflectionA O A' B C =
      lineReflectionComplex B C (ninePointCenterOfCircumcenter O A' B C) := by rfl

/-- The reflection $N_b'$ of the nine-point center $N_b$ of $B'AC$ across the side line $CA$. -/
noncomputable def lineReflectionB (O A B' C : ℂ) : ℂ :=
  lineReflectionComplex C A (ninePointCenterOfCircumcenter O A B' C)

/-- Definitional unfolding of `lineReflectionB`. -/
theorem lineReflectionB_def (O A B' C : ℂ) :
    lineReflectionB O A B' C =
      lineReflectionComplex C A (ninePointCenterOfCircumcenter O A B' C) := by rfl

/-- The reflection $N_c'$ of the nine-point center $N_c$ of $C'AB$ across the side line $AB$. -/
noncomputable def lineReflectionC (O A B C' : ℂ) : ℂ :=
  lineReflectionComplex A B (ninePointCenterOfCircumcenter O A B C')

/-- Definitional unfolding of `lineReflectionC`. -/
theorem lineReflectionC_def (O A B C' : ℂ) :
    lineReflectionC O A B C' =
      lineReflectionComplex A B (ninePointCenterOfCircumcenter O A B C') := by rfl

/-- Cyclic symmetry identifying `lineReflectionB O A B' C` with `lineReflectionA O B' C A`. -/
theorem lineReflectionB_eq_lineReflectionA (O A B' C : ℂ) :
    lineReflectionB O A B' C = lineReflectionA O B' C A := by
  rw [lineReflectionB_def, lineReflectionA_def, ninePointCenterOfCircumcenter_def,
    ninePointCenterOfCircumcenter_def]
  congr 3; abel

/-- Cyclic symmetry identifying `lineReflectionC O A B C'` with `lineReflectionA O C' A B`. -/
theorem lineReflectionC_eq_lineReflectionA (O A B C' : ℂ) :
    lineReflectionC O A B C' = lineReflectionA O C' A B := by
  rw [lineReflectionC_def, lineReflectionA_def, ninePointCenterOfCircumcenter_def,
    ninePointCenterOfCircumcenter_def]
  congr 3; abel

/-- **Complex formula for the side-line reflection $N_a'$**: when $A', B, C$ lie on the circle
centered at $O$ of radius $R \ne 0$ with $B \ne C$,
$N_a' - O = \frac{(B - O) + (C - O) - (B - O)(C - O) / (A' - O)}{2}$. -/
theorem lineReflectionA_sub_center_of_dist_eq {O A' B C : ℂ} {R : ℝ}
    (hA' : dist A' O = R) (hB : dist B O = R) (hC : dist C O = R) (hR : R ≠ 0) (hBC : B ≠ C) :
    lineReflectionA O A' B C - O =
      ((B - O) + (C - O) - (B - O) * (C - O) / (A' - O)) / 2 := by
  set a' : ℂ := A' - O
  set b : ℂ := B - O
  set c : ℂ := C - O
  have ha' : a' * starRingEnd ℂ a' = (R : ℂ) ^ 2 := mul_conj_sub_of_dist_eq hA'
  have hb : b * starRingEnd ℂ b = (R : ℂ) ^ 2 := mul_conj_sub_of_dist_eq hB
  have hc : c * starRingEnd ℂ c = (R : ℂ) ^ 2 := mul_conj_sub_of_dist_eq hC
  have ha'_ne : a' ≠ 0 := sub_ne_zero_of_dist_eq hA' hR
  have hRc : (R : ℂ) ≠ 0 := ofReal_ne_zero.mpr hR
  rw [lineReflectionA_def, lineReflectionComplex_sub_center_of_dist_eq hB hC hR hBC,
    ninePointCenterOfCircumcenter_sub_center_complex]
  change b + c - b * c * starRingEnd ℂ ((a' + b + c) / 2) / (R : ℂ) ^ 2 =
    (b + c - b * c / a') / 2
  rw [map_div₀, map_add _ (a' + b) c, map_add _ a' b, map_ofNat]
  field_simp [ha'_ne, hRc]
  linear_combination -b * c * ha' - a' * c * hb - a' * b * hc

/-- When $X \ne O$ in $\mathbb{C}$, the second intersection of the line through $X$ and $O$ with
the circle centered at $O$ through $X$ is the antipodal point $2O - X$. -/
theorem secondCircleIntersection_center_complex {O X : ℂ} (hXO : X ≠ O) :
    secondCircleIntersection O X O = 2 * O - X := by
  have hsub : O - X ≠ 0 := sub_ne_zero.mpr hXO.symm
  have hnorm : ‖O - X‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hsub)
  have hinner : ⟪X - O, O - X⟫ = -(‖O - X‖ ^ 2) := by
    have hneg : X - O = -(O - X) := by ring
    rw [hneg, inner_neg_left, real_inner_self_eq_norm_sq]
  rw [secondCircleIntersection_def, AffineMap.lineMap_apply, vsub_eq_sub, vsub_eq_sub,
    vadd_eq_add, hinner]
  have ht : -2 * -(‖O - X‖ ^ 2) / ‖O - X‖ ^ 2 = 2 := by field_simp [hnorm]
  rw [ht, Complex.real_smul]; push_cast; ring

/-- **Example 3, Undeformed Equilateral Case (`main.tex` line 134)**: when $ABC$ is an equilateral
triangle inscribed in the circle centered at $O$ of radius $R \ne 0$
($(A - O) + (B - O) + (C - O) = 0$ and $(A - O)(B - O) + (B - O)(C - O) + (C - O)(A - O) = 0$)
and $P_0 = O$, the circumcevian vertices `secondCircleIntersection O A O`,
`secondCircleIntersection O B O`, `secondCircleIntersection O C O` are the antipodal points
$2O - A$, $2O - B$, $2O - C$, and the nine-point center $N$, the side-line reflections
$N_a', N_b', N_c'$, and the midpoint reflections $N_a'', N_b'', N_c''$ all coincide with $O$. -/
theorem example3_undeformed_equilateral_coincidence {O A B C : ℂ} {R : ℝ}
    (hA : dist A O = R) (hB : dist B O = R) (hC : dist C O = R) (hR : R ≠ 0)
    (hsum : (A - O) + (B - O) + (C - O) = 0)
    (hsym : (A - O) * (B - O) + (B - O) * (C - O) + (C - O) * (A - O) = 0) :
    let A' := secondCircleIntersection O A O
    let B' := secondCircleIntersection O B O
    let C' := secondCircleIntersection O C O
    A' = 2 * O - A ∧
      B' = 2 * O - B ∧
      C' = 2 * O - C ∧
      ninePointCenterOfCircumcenter O A B C = O ∧
      lineReflectionA O A' B C = O ∧
      lineReflectionB O A B' C = O ∧
      lineReflectionC O A B C' = O ∧
      midpointReflectionA O A' B C = O ∧
      midpointReflectionB O A B' C = O ∧
      midpointReflectionC O A B C' = O := by
  intro A' B' C'
  set a : ℂ := A - O
  set b : ℂ := B - O
  set c : ℂ := C - O
  have ha_ne : a ≠ 0 := sub_ne_zero_of_dist_eq hA hR
  have hb_ne : b ≠ 0 := sub_ne_zero_of_dist_eq hB hR
  have hc_ne : c ≠ 0 := sub_ne_zero_of_dist_eq hC hR
  have hA'eq : A' = 2 * O - A := secondCircleIntersection_center_complex (sub_ne_zero.mp ha_ne)
  have hB'eq : B' = 2 * O - B := secondCircleIntersection_center_complex (sub_ne_zero.mp hb_ne)
  have hC'eq : C' = 2 * O - C := secondCircleIntersection_center_complex (sub_ne_zero.mp hc_ne)
  have hne_of_eq : ∀ {X Y : ℂ}, (X - O) ≠ 0 → (Y - O) ≠ 0 →
      (∀ Z, (X - O) + (Y - O) + Z = 0 → (X - O) * (Y - O) + ((X - O) + (Y - O)) * Z = 0 →
        X ≠ Y) := by
    intro X Y _ hY Z hs hsm hEq
    have hxy : (X - O) - (Y - O) = 0 := by rw [hEq, sub_self]
    have h3 : (3 : ℂ) * (Y - O) * (Y - O) = 0 := by
      linear_combination ((X - O) + (Y - O)) * hs - hsm - ((X - O) + 2 * (Y - O)) * hxy
    exact mul_ne_zero (mul_ne_zero (by norm_num) hY) hY h3
  have hBC : B ≠ C :=
    hne_of_eq hb_ne hc_ne a (by linear_combination hsum) (by linear_combination hsym)
  have hCA : C ≠ A :=
    hne_of_eq hc_ne ha_ne b (by linear_combination hsum) (by linear_combination hsym)
  have hAB : A ≠ B :=
    hne_of_eq ha_ne hb_ne c (by linear_combination hsum) (by linear_combination hsym)
  have hdist_anti : ∀ {X : ℂ}, dist X O = R → dist (2 * O - X) O = R := fun {X} hX ↦ by
    have hsub : 2 * O - X - O = -(X - O) := by ring
    rw [dist_eq_norm, hsub, norm_neg, ← dist_eq_norm, hX]
  have hN : ninePointCenterOfCircumcenter O A B C = O := by
    rw [← sub_eq_zero, ninePointCenterOfCircumcenter_sub_center_complex, hsum, zero_div]
  have hLa : lineReflectionA O A' B C = O := by
    rw [hA'eq, ← sub_eq_zero, lineReflectionA_sub_center_of_dist_eq (hdist_anti hA) hB hC hR hBC]
    have hA'O : 2 * O - A - O = -a := by dsimp [a]; ring
    rw [hA'O]; change (b + c - b * c / (-a)) / 2 = 0; field_simp [ha_ne]; linear_combination hsym
  have hLb : lineReflectionB O A B' C = O := by
    rw [hB'eq, lineReflectionB_eq_lineReflectionA, ← sub_eq_zero,
      lineReflectionA_sub_center_of_dist_eq (hdist_anti hB) hC hA hR hCA]
    have hB'O : 2 * O - B - O = -b := by dsimp [b]; ring
    rw [hB'O]; change (c + a - c * a / (-b)) / 2 = 0; field_simp [hb_ne]; linear_combination hsym
  have hLc : lineReflectionC O A B C' = O := by
    rw [hC'eq, lineReflectionC_eq_lineReflectionA, ← sub_eq_zero,
      lineReflectionA_sub_center_of_dist_eq (hdist_anti hC) hA hB hR hAB]
    have hC'O : 2 * O - C - O = -c := by dsimp [c]; ring
    rw [hC'O]; change (a + b - a * b / (-c)) / 2 = 0; field_simp [hc_ne]; linear_combination hsym
  have hmid_anti : ∀ X : ℂ, midpoint ℝ X (2 * O - X) = O := fun X ↦ by
    rw [midpoint_eq_smul_add, invOf_eq_inv, Complex.real_smul]; push_cast; ring
  have hMa : midpointReflectionA O A' B C = O := by
    have hv := ninePointCenter_vsub_midpointReflectionA O A B C A'
    change ninePointCenterOfCircumcenter O A B C - midpointReflectionA O A' B C =
      midpoint ℝ A A' - O at hv
    rw [hN, hA'eq, hmid_anti A, sub_self] at hv
    rw [hA'eq]; exact (sub_eq_zero.mp hv).symm
  have hMb : midpointReflectionB O A B' C = O := by
    have hv := ninePointCenter_vsub_midpointReflectionB O A B C B'
    change ninePointCenterOfCircumcenter O A B C - midpointReflectionB O A B' C =
      midpoint ℝ B B' - O at hv
    rw [hN, hB'eq, hmid_anti B, sub_self] at hv
    rw [hB'eq]; exact (sub_eq_zero.mp hv).symm
  have hMc : midpointReflectionC O A B C' = O := by
    have hv := ninePointCenter_vsub_midpointReflectionC O A B C C'
    change ninePointCenterOfCircumcenter O A B C - midpointReflectionC O A B C' =
      midpoint ℝ C C' - O at hv
    rw [hN, hC'eq, hmid_anti C, sub_self] at hv
    rw [hC'eq]; exact (sub_eq_zero.mp hv).symm
  exact ⟨hA'eq, hB'eq, hC'eq, hN, hLa, hLb, hLc, hMa, hMb, hMc⟩

/-! ### Section 4: Example 3, Part 1 — Concyclicity of Side-Line Reflections -/

/-- In $\mathbb{C}$, when $P_0 \ne A$, the second circle intersection satisfies
$\mathrm{secondCircleIntersection}(O, A, P_0) - O =
-\frac{\overline{A - O}(P_0 - A)}{\overline{P_0 - A}}$. -/
theorem secondCircleIntersection_sub_center_eq_neg_conj_mul_div {O A P₀ : ℂ} (hP : P₀ ≠ A) :
    secondCircleIntersection O A P₀ - O =
      -starRingEnd ℂ (A - O) * (P₀ - A) / starRingEnd ℂ (P₀ - A) := by
  set u : ℂ := A - O
  set d : ℂ := P₀ - A
  have hd : d ≠ 0 := sub_ne_zero.mpr hP
  have hdc : starRingEnd ℂ d ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hd
  have hinner : (2 : ℂ) * (⟪u, d⟫ : ℂ) = u * starRingEnd ℂ d + starRingEnd ℂ u * d := by
    apply Complex.ext <;> simp [Complex.inner] <;> ring
  have hnorm : (‖d‖ : ℂ) ^ 2 = d * starRingEnd ℂ d := by
    rw [← ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  rw [secondCircleIntersection_def, AffineMap.lineMap_apply, vsub_eq_sub, vsub_eq_sub,
    vadd_eq_add, Complex.real_smul]
  change ((-2 * ⟪u, d⟫ / ‖d‖ ^ 2 : ℝ) : ℂ) * d + A - O = -starRingEnd ℂ u * d / starRingEnd ℂ d
  have hAO : A - O = u := rfl
  push_cast
  rw [hnorm]
  field_simp [hd, hdc]
  linear_combination starRingEnd ℂ d * hAO - hinner

/-- Möbius formula for `secondCircleIntersection O A P₀ - O` when $d(A, O) = R \ne 0$ and
$P_0 \ne A$. -/
theorem secondCircleIntersection_sub_center_of_dist_eq {O A P₀ : ℂ} {R : ℝ}
    (hA : dist A O = R) (hR : R ≠ 0) (hP : P₀ ≠ A) :
    secondCircleIntersection O A P₀ - O =
      -(R : ℂ) ^ 2 * ((A - O) - (P₀ - O)) /
        ((R : ℂ) ^ 2 - (A - O) * starRingEnd ℂ (P₀ - O)) := by
  set a : ℂ := A - O
  set p : ℂ := P₀ - O
  have ha : a * starRingEnd ℂ a = (R : ℂ) ^ 2 := mul_conj_sub_of_dist_eq hA
  have ha_ne : a ≠ 0 := sub_ne_zero_of_dist_eq hA hR
  have hpa : P₀ - A = p - a := by dsimp [a, p]; ring
  have hpa_c : starRingEnd ℂ (p - a) ≠ 0 := by
    rw [← hpa]
    exact (map_ne_zero (starRingEnd ℂ)).mpr (sub_ne_zero.mpr hP)
  have hmap_pa : starRingEnd ℂ (p - a) = starRingEnd ℂ p - starRingEnd ℂ a := map_sub _ p a
  have hdenom : (R : ℂ) ^ 2 - a * starRingEnd ℂ p ≠ 0 := by
    have hfac : (R : ℂ) ^ 2 - a * starRingEnd ℂ p = -a * starRingEnd ℂ (p - a) := by
      rw [hmap_pa]
      linear_combination -ha
    rw [hfac]
    exact mul_ne_zero (neg_ne_zero.mpr ha_ne) hpa_c
  rw [secondCircleIntersection_sub_center_eq_neg_conj_mul_div hP, hpa]
  change -starRingEnd ℂ a * (p - a) / starRingEnd ℂ (p - a) =
    -(R : ℂ) ^ 2 * (a - p) / ((R : ℂ) ^ 2 - a * starRingEnd ℂ p)
  rw [hmap_pa] at hpa_c ⊢
  field_simp [hpa_c, hdenom]
  linear_combination -(a - p) * starRingEnd ℂ p * ha

/-- First symmetric Möbius coefficient $\alpha = R^2 ((P_0 - O) - ((A - O) + (B - O) + (C - O)))$
for the side-line reflection circle in Example 3, Part 1. -/
noncomputable def lineReflectionMobiusAlpha (O A B C P₀ : ℂ) (R : ℝ) : ℂ :=
  (R : ℂ) ^ 2 * ((P₀ - O) - ((A - O) + (B - O) + (C - O)))

/-- Definitional unfolding of `lineReflectionMobiusAlpha`. -/
theorem lineReflectionMobiusAlpha_def (O A B C P₀ : ℂ) (R : ℝ) :
    lineReflectionMobiusAlpha O A B C P₀ R =
      (R : ℂ) ^ 2 * ((P₀ - O) - ((A - O) + (B - O) + (C - O))) := by rfl

/-- Second symmetric Möbius coefficient
$\beta = R^2((A - O)(B - O) + (B - O)(C - O) + (C - O)(A - O)) -
(A - O)(B - O)(C - O)\overline{P_0 - O}$ for Example 3, Part 1. -/
noncomputable def lineReflectionMobiusBeta (O A B C P₀ : ℂ) (R : ℝ) : ℂ :=
  (R : ℂ) ^ 2 * ((A - O) * (B - O) + (B - O) * (C - O) + (C - O) * (A - O)) -
    (A - O) * (B - O) * (C - O) * starRingEnd ℂ (P₀ - O)

/-- Definitional unfolding of `lineReflectionMobiusBeta`. -/
theorem lineReflectionMobiusBeta_def (O A B C P₀ : ℂ) (R : ℝ) :
    lineReflectionMobiusBeta O A B C P₀ R =
      (R : ℂ) ^ 2 * ((A - O) * (B - O) + (B - O) * (C - O) + (C - O) * (A - O)) -
        (A - O) * (B - O) * (C - O) * starRingEnd ℂ (P₀ - O) := by rfl

/-- The explicit center $C'$ of the circle through $N_a', N_b', N_c', N$ in Example 3, Part 1. -/
noncomputable def lineReflectionCircleCenter (O A B C P₀ : ℂ) (R : ℝ) : ℂ :=
  ninePointCenterOfCircumcenter O A B C +
    ((R : ℂ) ^ 2 * lineReflectionMobiusAlpha O A B C P₀ R +
        starRingEnd ℂ (P₀ - O) * lineReflectionMobiusBeta O A B C P₀ R) /
      (2 * (R : ℂ) ^ 2 * ((R : ℂ) ^ 2 - (P₀ - O) * starRingEnd ℂ (P₀ - O)))

/-- Definitional unfolding of `lineReflectionCircleCenter`. -/
theorem lineReflectionCircleCenter_def (O A B C P₀ : ℂ) (R : ℝ) :
    lineReflectionCircleCenter O A B C P₀ R =
      ninePointCenterOfCircumcenter O A B C +
        ((R : ℂ) ^ 2 * lineReflectionMobiusAlpha O A B C P₀ R +
            starRingEnd ℂ (P₀ - O) * lineReflectionMobiusBeta O A B C P₀ R) /
          (2 * (R : ℂ) ^ 2 * ((R : ℂ) ^ 2 - (P₀ - O) * starRingEnd ℂ (P₀ - O))) := by rfl

/-- The radius $R' = d(N, C')$ of the circle through $N_a', N_b', N_c', N$ in Example 3, Part 1. -/
noncomputable def lineReflectionCircleRadius (O A B C P₀ : ℂ) (R : ℝ) : ℝ :=
  dist (ninePointCenterOfCircumcenter O A B C) (lineReflectionCircleCenter O A B C P₀ R)

/-- Definitional unfolding of `lineReflectionCircleRadius`. -/
theorem lineReflectionCircleRadius_def (O A B C P₀ : ℂ) (R : ℝ) :
    lineReflectionCircleRadius O A B C P₀ R =
      dist (ninePointCenterOfCircumcenter O A B C) (lineReflectionCircleCenter O A B C P₀ R) := by
  rfl

/-- Cyclic invariance of `lineReflectionCircleCenter` under $(A, B, C) \mapsto (B, C, A)$. -/
theorem lineReflectionCircleCenter_cycle (O A B C P₀ : ℂ) (R : ℝ) :
    lineReflectionCircleCenter O B C A P₀ R = lineReflectionCircleCenter O A B C P₀ R := by
  have hN : ninePointCenterOfCircumcenter O B C A = ninePointCenterOfCircumcenter O A B C := by
    rw [ninePointCenterOfCircumcenter_def, ninePointCenterOfCircumcenter_def]; congr 2; abel
  have hα : lineReflectionMobiusAlpha O B C A P₀ R = lineReflectionMobiusAlpha O A B C P₀ R := by
    rw [lineReflectionMobiusAlpha_def, lineReflectionMobiusAlpha_def]; ring
  have hβ : lineReflectionMobiusBeta O B C A P₀ R = lineReflectionMobiusBeta O A B C P₀ R := by
    rw [lineReflectionMobiusBeta_def, lineReflectionMobiusBeta_def]; ring
  rw [lineReflectionCircleCenter_def, lineReflectionCircleCenter_def, hN, hα, hβ]

/-- Cyclic invariance of `lineReflectionCircleRadius` under $(A, B, C) \mapsto (B, C, A)$. -/
theorem lineReflectionCircleRadius_cycle (O A B C P₀ : ℂ) (R : ℝ) :
    lineReflectionCircleRadius O B C A P₀ R = lineReflectionCircleRadius O A B C P₀ R := by
  have hN : ninePointCenterOfCircumcenter O B C A = ninePointCenterOfCircumcenter O A B C := by
    rw [ninePointCenterOfCircumcenter_def, ninePointCenterOfCircumcenter_def]; congr 2; abel
  rw [lineReflectionCircleRadius_def, lineReflectionCircleRadius_def, hN,
    lineReflectionCircleCenter_cycle]

/-- **Symmetric Möbius expression for $N_a' - N$**: for $A' = \mathrm{secondCircleIntersection}(O,
A, P_0)$, $N_a' - N = \frac{\alpha (A - O) + \beta}{2 R^2 ((A - O) - (P_0 - O))}$. -/
theorem lineReflectionA_sub_ninePointCenter_eq_mobius {O A B C P₀ : ℂ} {R : ℝ}
    (hA : dist A O = R) (hB : dist B O = R) (hC : dist C O = R) (hR : R ≠ 0)
    (hBC : B ≠ C) (hPA : P₀ ≠ A) :
    lineReflectionA O (secondCircleIntersection O A P₀) B C -
        ninePointCenterOfCircumcenter O A B C =
      (lineReflectionMobiusAlpha O A B C P₀ R * (A - O) +
          lineReflectionMobiusBeta O A B C P₀ R) /
        (2 * (R : ℂ) ^ 2 * ((A - O) - (P₀ - O))) := by
  set A' := secondCircleIntersection O A P₀
  set a : ℂ := A - O
  set b : ℂ := B - O
  set c : ℂ := C - O
  set p : ℂ := P₀ - O
  have hA'_dist : dist A' O = R := by
    rw [dist_secondCircleIntersection_center O A P₀ hPA, hA]
  have ha' : A' - O ≠ 0 := sub_ne_zero_of_dist_eq hA'_dist hR
  have hRc : (R : ℂ) ≠ 0 := ofReal_ne_zero.mpr hR
  have hap : a - p ≠ 0 := by
    have h : a - p = -(P₀ - A) := by dsimp [a, p]; ring
    rw [h]; exact neg_ne_zero.mpr (sub_ne_zero.mpr hPA)
  have hsec := secondCircleIntersection_sub_center_of_dist_eq hA hR hPA
  change A' - O = -(R : ℂ) ^ 2 * (a - p) / ((R : ℂ) ^ 2 - a * starRingEnd ℂ p) at hsec
  have hdenom : (R : ℂ) ^ 2 - a * starRingEnd ℂ p ≠ 0 := by
    intro h0; rw [h0, div_zero] at hsec; exact ha' hsec
  have hrel : (A' - O) * ((R : ℂ) ^ 2 - a * starRingEnd ℂ p) = -(R : ℂ) ^ 2 * (a - p) :=
    ((div_eq_iff hdenom).mp hsec.symm).symm
  have hdiff : lineReflectionA O A' B C - ninePointCenterOfCircumcenter O A B C =
      (lineReflectionA O A' B C - O) - (ninePointCenterOfCircumcenter O A B C - O) := by ring
  rw [hdiff, lineReflectionA_sub_center_of_dist_eq hA'_dist hB hC hR hBC,
    ninePointCenterOfCircumcenter_sub_center_complex, lineReflectionMobiusAlpha_def,
    lineReflectionMobiusBeta_def]
  change (b + c - b * c / (A' - O)) / 2 - (a + b + c) / 2 =
    ((R : ℂ) ^ 2 * (p - (a + b + c)) * a +
        ((R : ℂ) ^ 2 * (a * b + b * c + c * a) - a * b * c * starRingEnd ℂ p)) /
      (2 * (R : ℂ) ^ 2 * (a - p))
  field_simp [ha', hRc, hap]
  linear_combination -b * c * hrel

/-- Factorization of $N_a' - C'$ as a constant factor times the unimodular-Times-$R$ factor
$\frac{(A - O)\overline{(A - O) - (P_0 - O)}}{(A - O) - (P_0 - O)}$. -/
theorem lineReflectionA_sub_circleCenter_eq_mul {O A B C P₀ : ℂ} {R : ℝ}
    (hA : dist A O = R) (hB : dist B O = R) (hC : dist C O = R) (hR : R ≠ 0)
    (hBC : B ≠ C) (hPA : P₀ ≠ A) (hPR : dist P₀ O ≠ R) :
    lineReflectionA O (secondCircleIntersection O A P₀) B C -
        lineReflectionCircleCenter O A B C P₀ R =
      ((P₀ - O) * lineReflectionMobiusAlpha O A B C P₀ R +
          lineReflectionMobiusBeta O A B C P₀ R) /
        (2 * (R : ℂ) ^ 2 * ((R : ℂ) ^ 2 - (P₀ - O) * starRingEnd ℂ (P₀ - O))) *
        ((A - O) * starRingEnd ℂ ((A - O) - (P₀ - O)) / ((A - O) - (P₀ - O))) := by
  set a : ℂ := A - O
  set p : ℂ := P₀ - O
  set α : ℂ := lineReflectionMobiusAlpha O A B C P₀ R
  set β : ℂ := lineReflectionMobiusBeta O A B C P₀ R
  have ha : a * starRingEnd ℂ a = (R : ℂ) ^ 2 := mul_conj_sub_of_dist_eq hA
  have hRc : (R : ℂ) ≠ 0 := ofReal_ne_zero.mpr hR
  have hap : a - p ≠ 0 := by
    have h : a - p = -(P₀ - A) := by dsimp [a, p]; ring
    rw [h]; exact neg_ne_zero.mpr (sub_ne_zero.mpr hPA)
  have hpR : (R : ℂ) ^ 2 - p * starRingEnd ℂ p ≠ 0 := by
    intro h0
    have h1 : p * starRingEnd ℂ p = (R : ℂ) ^ 2 := (sub_eq_zero.mp h0).symm
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ← dist_eq_norm, ← ofReal_pow] at h1
    have h2 : dist P₀ O ^ 2 = R ^ 2 := ofReal_injective h1
    have hR_nonneg : 0 ≤ R := hA ▸ dist_nonneg
    exact hPR ((sq_eq_sq₀ dist_nonneg hR_nonneg).mp h2)
  have hsub : lineReflectionA O (secondCircleIntersection O A P₀) B C -
        lineReflectionCircleCenter O A B C P₀ R =
      (lineReflectionA O (secondCircleIntersection O A P₀) B C -
          ninePointCenterOfCircumcenter O A B C) -
        ((R : ℂ) ^ 2 * α + starRingEnd ℂ p * β) /
          (2 * (R : ℂ) ^ 2 * ((R : ℂ) ^ 2 - p * starRingEnd ℂ p)) := by
    rw [lineReflectionCircleCenter_def]; dsimp [α, β, p]; ring
  rw [hsub, lineReflectionA_sub_ninePointCenter_eq_mobius hA hB hC hR hBC hPA]
  change (α * a + β) / (2 * (R : ℂ) ^ 2 * (a - p)) -
      ((R : ℂ) ^ 2 * α + starRingEnd ℂ p * β) /
        (2 * (R : ℂ) ^ 2 * ((R : ℂ) ^ 2 - p * starRingEnd ℂ p)) =
    (p * α + β) / (2 * (R : ℂ) ^ 2 * ((R : ℂ) ^ 2 - p * starRingEnd ℂ p)) *
      (a * starRingEnd ℂ (a - p) / (a - p))
  have hmap_ap : starRingEnd ℂ (a - p) = starRingEnd ℂ a - starRingEnd ℂ p := map_sub _ a p
  rw [hmap_ap]
  field_simp [hRc, hap, hpR]
  linear_combination -(p * α + β) * ha

/-- Key norm relation $\lVert R^2 \alpha + \overline{P_0 - O}\beta \rVert =
R \lVert (P_0 - O)\alpha + \beta \rVert$ for $A, B, C$ on the circle centered at $O$ of radius
$R \ne 0$. -/
theorem norm_mobius_circleCenter_num_eq {O A B C P₀ : ℂ} {R : ℝ}
    (hA : dist A O = R) (hB : dist B O = R) (hC : dist C O = R) (hR : R ≠ 0) :
    ‖(R : ℂ) ^ 2 * lineReflectionMobiusAlpha O A B C P₀ R +
        starRingEnd ℂ (P₀ - O) * lineReflectionMobiusBeta O A B C P₀ R‖ =
      R * ‖(P₀ - O) * lineReflectionMobiusAlpha O A B C P₀ R +
        lineReflectionMobiusBeta O A B C P₀ R‖ := by
  set a : ℂ := A - O
  set b : ℂ := B - O
  set c : ℂ := C - O
  set p : ℂ := P₀ - O
  set α : ℂ := lineReflectionMobiusAlpha O A B C P₀ R
  set β : ℂ := lineReflectionMobiusBeta O A B C P₀ R
  have ha : a * starRingEnd ℂ a = (R : ℂ) ^ 2 := mul_conj_sub_of_dist_eq hA
  have hb : b * starRingEnd ℂ b = (R : ℂ) ^ 2 := mul_conj_sub_of_dist_eq hB
  have hc : c * starRingEnd ℂ c = (R : ℂ) ^ 2 := mul_conj_sub_of_dist_eq hC
  have hR_nonneg : 0 ≤ R := hA ▸ dist_nonneg
  have hα_conj : starRingEnd ℂ α =
      (R : ℂ) ^ 2 * (starRingEnd ℂ p - (starRingEnd ℂ a + starRingEnd ℂ b + starRingEnd ℂ c)) := by
    dsimp [α]; rw [lineReflectionMobiusAlpha_def]
    change starRingEnd ℂ ((R : ℂ) ^ 2 * (p - (a + b + c))) = _
    rw [map_mul, map_pow, Complex.conj_ofReal, map_sub _ p (a + b + c), map_add _ (a + b) c,
      map_add _ a b]
  have hβ_conj : starRingEnd ℂ β =
      (R : ℂ) ^ 2 * (starRingEnd ℂ a * starRingEnd ℂ b + starRingEnd ℂ b * starRingEnd ℂ c +
          starRingEnd ℂ c * starRingEnd ℂ a) -
        starRingEnd ℂ a * starRingEnd ℂ b * starRingEnd ℂ c * p := by
    dsimp [β]; rw [lineReflectionMobiusBeta_def]
    change starRingEnd ℂ ((R : ℂ) ^ 2 * (a * b + b * c + c * a) -
      a * b * c * starRingEnd ℂ p) = _
    rw [map_sub _ ((R : ℂ) ^ 2 * (a * b + b * c + c * a)) (a * b * c * starRingEnd ℂ p),
      map_mul, map_pow, Complex.conj_ofReal,
      map_add _ (a * b + b * c) (c * a), map_add _ (a * b) (b * c),
      map_mul _ a b, map_mul _ b c, map_mul _ c a,
      map_mul _ (a * b * c) (starRingEnd ℂ p), map_mul _ (a * b) c, map_mul _ a b,
      Complex.conj_conj]
  have h1 : a * b * c * starRingEnd ℂ α = -(R : ℂ) ^ 2 * β := by
    rw [hα_conj]; dsimp [β]; rw [lineReflectionMobiusBeta_def]
    change a * b * c * ((R : ℂ) ^ 2 * (starRingEnd ℂ p -
        (starRingEnd ℂ a + starRingEnd ℂ b + starRingEnd ℂ c))) =
      -(R : ℂ) ^ 2 * ((R : ℂ) ^ 2 * (a * b + b * c + c * a) - a * b * c * starRingEnd ℂ p)
    calc
      a * b * c * ((R : ℂ) ^ 2 * (starRingEnd ℂ p -
          (starRingEnd ℂ a + starRingEnd ℂ b + starRingEnd ℂ c)))
          = -(R : ℂ) ^ 2 * ((a * starRingEnd ℂ a) * b * c + a * (b * starRingEnd ℂ b) * c +
              a * b * (c * starRingEnd ℂ c) - a * b * c * starRingEnd ℂ p) := by ring
      _ = -(R : ℂ) ^ 2 * ((R : ℂ) ^ 2 * (a * b + b * c + c * a) - a * b * c * starRingEnd ℂ p) := by
        rw [ha, hb, hc]; ring
  have h2 : a * b * c * starRingEnd ℂ β = -(R : ℂ) ^ 4 * α := by
    rw [hβ_conj]; dsimp [α]; rw [lineReflectionMobiusAlpha_def]
    change a * b * c * ((R : ℂ) ^ 2 * (starRingEnd ℂ a * starRingEnd ℂ b +
        starRingEnd ℂ b * starRingEnd ℂ c + starRingEnd ℂ c * starRingEnd ℂ a) -
        starRingEnd ℂ a * starRingEnd ℂ b * starRingEnd ℂ c * p) =
      -(R : ℂ) ^ 4 * ((R : ℂ) ^ 2 * (p - (a + b + c)))
    calc
      a * b * c * ((R : ℂ) ^ 2 * (starRingEnd ℂ a * starRingEnd ℂ b +
          starRingEnd ℂ b * starRingEnd ℂ c + starRingEnd ℂ c * starRingEnd ℂ a) -
          starRingEnd ℂ a * starRingEnd ℂ b * starRingEnd ℂ c * p)
          = (R : ℂ) ^ 2 * ((a * starRingEnd ℂ a) * (b * starRingEnd ℂ b) * c +
              a * (b * starRingEnd ℂ b) * (c * starRingEnd ℂ c) +
              (a * starRingEnd ℂ a) * b * (c * starRingEnd ℂ c)) -
            (a * starRingEnd ℂ a) * (b * starRingEnd ℂ b) * (c * starRingEnd ℂ c) * p := by ring
      _ = -(R : ℂ) ^ 4 * ((R : ℂ) ^ 2 * (p - (a + b + c))) := by
        rw [ha, hb, hc]; ring
  have hpoly : (R : ℂ) ^ 2 * ((R : ℂ) ^ 2 * α + starRingEnd ℂ p * β) =
      -(a * b * c * starRingEnd ℂ (p * α + β)) := by
    calc
      (R : ℂ) ^ 2 * ((R : ℂ) ^ 2 * α + starRingEnd ℂ p * β)
          = -(starRingEnd ℂ p * (-(R : ℂ) ^ 2 * β) + -(R : ℂ) ^ 4 * α) := by ring
      _ = -(starRingEnd ℂ p * (a * b * c * starRingEnd ℂ α) + a * b * c * starRingEnd ℂ β) := by
        rw [← h1, ← h2]
      _ = -(a * b * c * starRingEnd ℂ (p * α + β)) := by
        rw [map_add _ (p * α) β, map_mul _ p α]; ring
  have hnorm_eq := congr_arg norm hpoly
  have hnorm_R : ‖(R : ℂ)‖ = R := by rw [Complex.norm_real, Real.norm_of_nonneg hR_nonneg]
  have hnorm_a : ‖a‖ = R := by rw [← dist_eq_norm, hA]
  have hnorm_b : ‖b‖ = R := by rw [← dist_eq_norm, hB]
  have hnorm_c : ‖c‖ = R := by rw [← dist_eq_norm, hC]
  rw [norm_mul, norm_pow, hnorm_R, norm_neg, norm_mul, norm_mul, norm_mul, hnorm_a, hnorm_b,
    hnorm_c, Complex.norm_conj] at hnorm_eq
  exact mul_left_cancel₀ (pow_ne_zero 2 hR) (by linarith)

/-- The reflection $N_a'$ lies at distance `lineReflectionCircleRadius O A B C P₀ R` from
`lineReflectionCircleCenter O A B C P₀ R`. -/
theorem dist_lineReflectionA_lineReflectionCircleCenter {O A B C P₀ : ℂ} {R : ℝ}
    (hA : dist A O = R) (hB : dist B O = R) (hC : dist C O = R) (hR : R ≠ 0)
    (hBC : B ≠ C) (hPA : P₀ ≠ A) (hPR : dist P₀ O ≠ R) :
    dist (lineReflectionA O (secondCircleIntersection O A P₀) B C)
        (lineReflectionCircleCenter O A B C P₀ R) =
      lineReflectionCircleRadius O A B C P₀ R := by
  have hap : ‖(A - O) - (P₀ - O)‖ ≠ 0 := by
    have h : (A - O) - (P₀ - O) = -(P₀ - A) := by ring
    rw [h, norm_neg]
    exact norm_ne_zero_iff.mpr (sub_ne_zero.mpr hPA)
  have hnorm_a : ‖A - O‖ = R := by rw [← dist_eq_norm, hA]
  have hfac_norm : ‖(A - O) * starRingEnd ℂ ((A - O) - (P₀ - O)) / ((A - O) - (P₀ - O))‖ = R := by
    rw [norm_div, norm_mul, hnorm_a, Complex.norm_conj, mul_div_cancel_right₀ R hap]
  have hrad : lineReflectionCircleRadius O A B C P₀ R =
      ‖(R : ℂ) ^ 2 * lineReflectionMobiusAlpha O A B C P₀ R +
          starRingEnd ℂ (P₀ - O) * lineReflectionMobiusBeta O A B C P₀ R‖ /
        ‖2 * (R : ℂ) ^ 2 * ((R : ℂ) ^ 2 - (P₀ - O) * starRingEnd ℂ (P₀ - O))‖ := by
    rw [lineReflectionCircleRadius_def, dist_comm, dist_eq_norm, lineReflectionCircleCenter_def,
      add_sub_cancel_left, norm_div]
  rw [dist_eq_norm, lineReflectionA_sub_circleCenter_eq_mul hA hB hC hR hBC hPA hPR,
    norm_mul, hfac_norm, norm_div, hrad, norm_mobius_circleCenter_num_eq hA hB hC hR]
  ring

/-- **Example 3, Part 1 (cosphericality of $N_a', N_b', N_c', N$ in $\mathbb{C}$)**: for any three
distinct vertices $A, B, C$ on the circle centered at $O \in \mathbb{C}$ of radius $R \ne 0$ and any
point $P_0 \in \mathbb{C}$ with $d(P_0, O) \ne R$ and $P_0 \ne A, B, C$, the side-line reflections
$N_a', N_b', N_c'$ of the nine-point centers of $A'BC, B'AC, C'AB$ and the nine-point center $N$ of
$ABC$ all lie at distance `lineReflectionCircleRadius O A B C P₀ R` from
`lineReflectionCircleCenter O A B C P₀ R`, and hence are cospherical. -/
theorem example3_part1_lineReflections_cospherical {O A B C P₀ : ℂ} {R : ℝ}
    (hA : dist A O = R) (hB : dist B O = R) (hC : dist C O = R) (hR : R ≠ 0)
    (hAB : A ≠ B) (hBC : B ≠ C) (hCA : C ≠ A)
    (hPA : P₀ ≠ A) (hPB : P₀ ≠ B) (hPC : P₀ ≠ C) (hPR : dist P₀ O ≠ R) :
    let A' := secondCircleIntersection O A P₀
    let B' := secondCircleIntersection O B P₀
    let C' := secondCircleIntersection O C P₀
    EuclideanGeometry.Cospherical
      ({lineReflectionA O A' B C, lineReflectionB O A B' C,
        lineReflectionC O A B C', ninePointCenterOfCircumcenter O A B C} : Set ℂ) := by
  intro A' B' C'
  refine ⟨lineReflectionCircleCenter O A B C P₀ R, lineReflectionCircleRadius O A B C P₀ R,
    fun x hx ↦ ?_⟩
  rcases hx with rfl | rfl | rfl | hx
  · exact dist_lineReflectionA_lineReflectionCircleCenter hA hB hC hR hBC hPA hPR
  · rw [lineReflectionB_eq_lineReflectionA, ← lineReflectionCircleCenter_cycle O A B C P₀ R,
      ← lineReflectionCircleRadius_cycle O A B C P₀ R]
    exact dist_lineReflectionA_lineReflectionCircleCenter hB hC hA hR hCA hPB hPR
  · rw [lineReflectionC_eq_lineReflectionA, ← lineReflectionCircleCenter_cycle O A B C P₀ R,
      ← lineReflectionCircleCenter_cycle O B C A P₀ R,
      ← lineReflectionCircleRadius_cycle O A B C P₀ R,
      ← lineReflectionCircleRadius_cycle O B C A P₀ R]
    exact dist_lineReflectionA_lineReflectionCircleCenter hC hA hB hR hAB hPC hPR
  · rcases Set.mem_singleton_iff.mp hx with rfl
    rfl

/-- **Example 3, Part 1 (concyclicity of $N_a', N_b', N_c', N$ in $\mathbb{C}$)**: under the
hypotheses of `example3_part1_lineReflections_cospherical`, the four points $N_a', N_b', N_c', N$
are concyclic in $\mathbb{C}$. -/
theorem example3_part1_lineReflections_concyclic {O A B C P₀ : ℂ} {R : ℝ}
    (hA : dist A O = R) (hB : dist B O = R) (hC : dist C O = R) (hR : R ≠ 0)
    (hAB : A ≠ B) (hBC : B ≠ C) (hCA : C ≠ A)
    (hPA : P₀ ≠ A) (hPB : P₀ ≠ B) (hPC : P₀ ≠ C) (hPR : dist P₀ O ≠ R) :
    let A' := secondCircleIntersection O A P₀
    let B' := secondCircleIntersection O B P₀
    let C' := secondCircleIntersection O C P₀
    EuclideanGeometry.Concyclic
      ({lineReflectionA O A' B C, lineReflectionB O A B' C,
        lineReflectionC O A B C', ninePointCenterOfCircumcenter O A B C} : Set ℂ) := by
  refine ⟨example3_part1_lineReflections_cospherical hA hB hC hR hAB hBC hCA hPA hPB hPC hPR, ?_⟩
  rw [coplanar_iff_finrank_le_two]
  exact (Submodule.finrank_le _).trans Complex.finrank_real_complex.le

/-- **Example 3, Part 1 (transfer to `EuclideanSpace ℝ (Fin 2)`)**: isometric image under
`EuclideanGeometry.planeToComplexL2.symm` of the four concyclic points $N_a', N_b', N_c', N$. -/
theorem example3_part1_lineReflections_cospherical_euclidean {O A B C P₀ : ℂ} {R : ℝ}
    (hA : dist A O = R) (hB : dist B O = R) (hC : dist C O = R) (hR : R ≠ 0)
    (hAB : A ≠ B) (hBC : B ≠ C) (hCA : C ≠ A)
    (hPA : P₀ ≠ A) (hPB : P₀ ≠ B) (hPC : P₀ ≠ C) (hPR : dist P₀ O ≠ R) :
    let A' := secondCircleIntersection O A P₀
    let B' := secondCircleIntersection O B P₀
    let C' := secondCircleIntersection O C P₀
    EuclideanGeometry.Cospherical
      (EuclideanGeometry.planeToComplexL2.symm ''
        ({lineReflectionA O A' B C, lineReflectionB O A B' C,
          lineReflectionC O A B C', ninePointCenterOfCircumcenter O A B C} : Set ℂ)) :=
  EuclideanGeometry.planeToComplexL2.symm.isometry.cospherical
    (example3_part1_lineReflections_cospherical hA hB hC hR hAB hBC hCA hPA hPB hPC hPR)

/-- **Example 3 (integrated `Affine.Triangle` bridge)**: given triangles $T = ABC$, $T_a = A'BC$,
$T_b = AB'C$, $T_c = ABC'$ in $\mathbb{C}$ formed from the circumcevian intersections
$A', B', C'$ of $P_0$ with the circumcircle of $T$, the points $A', B', C'$ lie on `T.circumsphere`
and the secant lines $AP_0, BP_0, CP_0$, and both the side-line reflections and the midpoint
reflections of `Ta.ninePointCircle.center`, `Tb.ninePointCircle.center`,
`Tc.ninePointCircle.center` are concyclic with `T.ninePointCircle.center`. -/
theorem example3_triangle_concyclic
    {T Ta Tb Tc : Affine.Triangle ℝ ℂ} {P₀ : ℂ}
    (hTa : Ta.points =
      ![secondCircleIntersection T.circumcenter (T.points 0) P₀, T.points 1, T.points 2])
    (hTb : Tb.points =
      ![T.points 0, secondCircleIntersection T.circumcenter (T.points 1) P₀, T.points 2])
    (hTc : Tc.points =
      ![T.points 0, T.points 1, secondCircleIntersection T.circumcenter (T.points 2) P₀])
    (hPA : P₀ ≠ T.points 0) (hPB : P₀ ≠ T.points 1) (hPC : P₀ ≠ T.points 2)
    (hPR : dist P₀ T.circumcenter ≠ T.circumradius) :
    let A' := secondCircleIntersection T.circumcenter (T.points 0) P₀
    let B' := secondCircleIntersection T.circumcenter (T.points 1) P₀
    let C' := secondCircleIntersection T.circumcenter (T.points 2) P₀
    (A' ∈ T.circumsphere ∧ A' ∈ line[ℝ, T.points 0, P₀]) ∧
      (B' ∈ T.circumsphere ∧ B' ∈ line[ℝ, T.points 1, P₀]) ∧
      (C' ∈ T.circumsphere ∧ C' ∈ line[ℝ, T.points 2, P₀]) ∧
      EuclideanGeometry.Concyclic
        ({EuclideanGeometry.reflection line[ℝ, T.points 1, T.points 2] Ta.ninePointCircle.center,
          EuclideanGeometry.reflection line[ℝ, T.points 2, T.points 0] Tb.ninePointCircle.center,
          EuclideanGeometry.reflection line[ℝ, T.points 0, T.points 1] Tc.ninePointCircle.center,
          T.ninePointCircle.center} : Set ℂ) ∧
      EuclideanGeometry.Concyclic
        ({AffineEquiv.pointReflection ℝ (midpoint ℝ (T.points 1) (T.points 2))
            Ta.ninePointCircle.center,
          AffineEquiv.pointReflection ℝ (midpoint ℝ (T.points 0) (T.points 2))
            Tb.ninePointCircle.center,
          AffineEquiv.pointReflection ℝ (midpoint ℝ (T.points 0) (T.points 1))
            Tc.ninePointCircle.center,
          T.ninePointCircle.center} : Set ℂ) := by
  intro A' B' C'
  set O : ℂ := T.circumcenter
  set A : ℂ := T.points 0
  set B : ℂ := T.points 1
  set C : ℂ := T.points 2
  set R : ℝ := T.circumradius
  have hA : dist A O = R := T.dist_circumcenter_eq_circumradius 0
  have hB : dist B O = R := T.dist_circumcenter_eq_circumradius 1
  have hC : dist C O = R := T.dist_circumcenter_eq_circumradius 2
  have hR : R ≠ 0 := T.circumradius_pos.ne'
  have hAB : A ≠ B := T.independent.injective.ne (by decide : (0 : Fin 3) ≠ 1)
  have hBC : B ≠ C := T.independent.injective.ne (by decide : (1 : Fin 3) ≠ 2)
  have hCA : C ≠ A := T.independent.injective.ne (by decide : (2 : Fin 3) ≠ 0)
  have nine_pt_eq : ∀ (T' : Affine.Triangle ℝ ℂ) {x y z : ℂ}, T'.points = ![x, y, z] →
      dist x O = R → dist y O = R → dist z O = R →
      T'.ninePointCircle.center = ninePointCenterOfCircumcenter O x y z := by
    intro T' x y z hT' hx hy hz
    have h0 : T'.points 0 = x := by rw [hT', Matrix.cons_val_zero]
    have h1 : T'.points 1 = y := by rw [hT', Matrix.cons_val_one, Matrix.cons_val_zero]
    have h2 : T'.points 2 = z := by
      rw [hT', Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    have hO' : O ∈ affineSpan ℝ (Set.range T'.points) := by
      rw [T'.affineSpan_eq_top Complex.finrank_real_complex]; trivial
    have hdist' : ∀ i : Fin 3, dist (T'.points i) O = R := fun i ↦ by
      cases i using Fin.cases with
      | zero => rw [h0]; exact hx
      | succ j => cases j using Fin.cases with
        | zero => rw [hT', Matrix.cons_val_succ, Matrix.cons_val_zero]; exact hy
        | succ k => cases k using Fin.cases with
          | zero =>
            rw [hT', Matrix.cons_val_succ, Matrix.cons_val_succ, Matrix.cons_val_zero]; exact hz
          | succ l => exact l.elim0
    have hnpc := ninePointCircle_center_eq_ninePointCenterOfCircumcenter_of_dist_eq T' hO' hdist'
    rwa [h0, h1, h2] at hnpc
  have hA'_dist : dist A' O = R := (dist_secondCircleIntersection_center O A P₀ hPA).trans hA
  have hB'_dist : dist B' O = R := (dist_secondCircleIntersection_center O B P₀ hPB).trans hB
  have hC'_dist : dist C' O = R := (dist_secondCircleIntersection_center O C P₀ hPC).trans hC
  have hN : T.ninePointCircle.center = ninePointCenterOfCircumcenter O A B C :=
    triangleNinePointCenter_eq_ninePointCenterOfCircumcenter T rfl
  have hNa : Ta.ninePointCircle.center = ninePointCenterOfCircumcenter O A' B C :=
    nine_pt_eq Ta hTa hA'_dist hB hC
  have hNb : Tb.ninePointCircle.center = ninePointCenterOfCircumcenter O A B' C :=
    nine_pt_eq Tb hTb hA hB'_dist hC
  have hNc : Tc.ninePointCircle.center = ninePointCenterOfCircumcenter O A B C' :=
    nine_pt_eq Tc hTc hA hB hC'_dist
  have hL :
      ({EuclideanGeometry.reflection line[ℝ, B, C] Ta.ninePointCircle.center,
        EuclideanGeometry.reflection line[ℝ, C, A] Tb.ninePointCircle.center,
        EuclideanGeometry.reflection line[ℝ, A, B] Tc.ninePointCircle.center,
        T.ninePointCircle.center} : Set ℂ) =
      {lineReflectionA O A' B C, lineReflectionB O A B' C, lineReflectionC O A B C',
        ninePointCenterOfCircumcenter O A B C} := by
    rw [← lineReflectionComplex_eq_reflection hBC, ← lineReflectionComplex_eq_reflection hCA,
      ← lineReflectionComplex_eq_reflection hAB, hNa, hNb, hNc, hN, ← lineReflectionA_def,
      ← lineReflectionB_def, ← lineReflectionC_def]
  have hM :
      ({AffineEquiv.pointReflection ℝ (midpoint ℝ B C) Ta.ninePointCircle.center,
        AffineEquiv.pointReflection ℝ (midpoint ℝ A C) Tb.ninePointCircle.center,
        AffineEquiv.pointReflection ℝ (midpoint ℝ A B) Tc.ninePointCircle.center,
        T.ninePointCircle.center} : Set ℂ) =
      {midpointReflectionA O A' B C, midpointReflectionB O A B' C,
        midpointReflectionC O A B C', ninePointCenterOfCircumcenter O A B C} := by
    rw [hNa, hNb, hNc, hN, ← midpointReflectionA_def, ← midpointReflectionB_def,
      ← midpointReflectionC_def]
  refine ⟨⟨secondCircleIntersection_mem_circumsphere T 0 P₀ hPA,
      secondCircleIntersection_mem_line O A P₀⟩,
    ⟨secondCircleIntersection_mem_circumsphere T 1 P₀ hPB,
      secondCircleIntersection_mem_line O B P₀⟩,
    ⟨secondCircleIntersection_mem_circumsphere T 2 P₀ hPC,
      secondCircleIntersection_mem_line O C P₀⟩, ?_, ?_⟩
  · rw [hL]; exact example3_part1_lineReflections_concyclic hA hB hC hR hAB hBC hCA hPA hPB hPC hPR
  · rw [hM]
    exact example3_part2_midpointReflections_concyclic Complex.finrank_real_complex O A B C P₀

/-- Non-degenerate non-vacuity witness for `example3_part1_lineReflections_concyclic`:
for $O = 0$, $A = 1$, $B = -1$, $C = i$, $R = 1$, and $P_0 = 2 + 2i \in \mathbb{C}$, all
hypotheses hold jointly, $P_0 \ne O$, the circumcevian vertices $A' = \frac{3}{5} - \frac{4}{5}i$,
$B' = \frac{5}{13} + \frac{12}{13}i$, $C' = -\frac{4}{5} + \frac{3}{5}i$ are distinct from
$\{A, B, C\}$ (so $A'BC, B'AC, C'AB$ are genuine non-degenerate triangles), $N_a' \ne N$ (the circle
does not collapse to a point), and $\{N_a', N_b', N_c', N\}$ is concyclic. -/
theorem example3_part1_nonvacuous :
    ∃ (O A B C P₀ : ℂ) (R : ℝ),
      dist A O = R ∧ dist B O = R ∧ dist C O = R ∧ R ≠ 0 ∧
      A ≠ B ∧ B ≠ C ∧ C ≠ A ∧ P₀ ≠ O ∧ P₀ ≠ A ∧ P₀ ≠ B ∧ P₀ ≠ C ∧ dist P₀ O ≠ R ∧
      secondCircleIntersection O A P₀ ∉ ({A, B, C} : Set ℂ) ∧
      secondCircleIntersection O B P₀ ∉ ({A, B, C} : Set ℂ) ∧
      secondCircleIntersection O C P₀ ∉ ({A, B, C} : Set ℂ) ∧
      lineReflectionA O (secondCircleIntersection O A P₀) B C ≠
        ninePointCenterOfCircumcenter O A B C ∧
      EuclideanGeometry.Concyclic
        ({lineReflectionA O (secondCircleIntersection O A P₀) B C,
          lineReflectionB O A (secondCircleIntersection O B P₀) C,
          lineReflectionC O A B (secondCircleIntersection O C P₀),
          ninePointCenterOfCircumcenter O A B C} : Set ℂ) := by
  let P₀ : ℂ := 2 + 2 * Complex.I
  have hA : dist (1 : ℂ) 0 = 1 := by simp
  have hB : dist (-1 : ℂ) 0 = 1 := by simp
  have hC : dist Complex.I 0 = 1 := by simp
  have hAB : (1 : ℂ) ≠ -1 := by norm_num
  have hBC : (-1 : ℂ) ≠ Complex.I := fun h ↦ by have := congrArg Complex.im h; norm_num at this
  have hCA : Complex.I ≠ (1 : ℂ) := fun h ↦ by have := congrArg Complex.im h; norm_num at this
  have hPO : P₀ ≠ 0 := fun h ↦ by have := congrArg Complex.re h; simp [P₀] at this
  have hPA : P₀ ≠ 1 := fun h ↦ by have := congrArg Complex.re h; simp [P₀] at this
  have hPB : P₀ ≠ -1 := fun h ↦ by
    have hre := congrArg Complex.re h; simp [P₀] at hre; norm_num at hre
  have hPC : P₀ ≠ Complex.I := fun h ↦ by have := congrArg Complex.re h; simp [P₀] at this
  have hPR : dist P₀ 0 ≠ 1 := by
    intro h
    have hsq : Complex.normSq P₀ = 1 := by
      rw [Complex.normSq_eq_norm_sq, ← dist_zero_right, h, one_pow]
    have hval : Complex.normSq P₀ = 8 := by simp [P₀, Complex.normSq_apply]; norm_num
    linarith
  have hA' : secondCircleIntersection 0 1 P₀ = 3 / 5 - 4 / 5 * Complex.I := by
    have h := secondCircleIntersection_sub_center_of_dist_eq hA one_ne_zero hPA
    push_cast at h; simp only [sub_zero, one_pow, one_mul] at h
    have hd : (1 : ℂ) - starRingEnd ℂ P₀ ≠ 0 := fun h0 ↦ by
      have := congrArg Complex.re h0; simp [P₀] at this; norm_num at this
    rw [h, div_eq_iff hd]; apply Complex.ext <;> simp [P₀] <;> norm_num
  have hB' : secondCircleIntersection 0 (-1) P₀ = 5 / 13 + 12 / 13 * Complex.I := by
    have h := secondCircleIntersection_sub_center_of_dist_eq hB one_ne_zero hPB
    push_cast at h; simp only [sub_zero, one_pow] at h
    have hd : (1 : ℂ) - (-1 : ℂ) * starRingEnd ℂ P₀ ≠ 0 := fun h0 ↦ by
      have := congrArg Complex.re h0; simp [P₀] at this; norm_num at this
    rw [h, div_eq_iff hd]; apply Complex.ext <;> simp [P₀] <;> norm_num
  have hC' : secondCircleIntersection 0 Complex.I P₀ = -4 / 5 + 3 / 5 * Complex.I := by
    have h := secondCircleIntersection_sub_center_of_dist_eq hC one_ne_zero hPC
    push_cast at h; simp only [sub_zero, one_pow] at h
    have hd : (1 : ℂ) - Complex.I * starRingEnd ℂ P₀ ≠ 0 := fun h0 ↦ by
      have := congrArg Complex.re h0; simp [P₀] at this; norm_num at this
    rw [h, div_eq_iff hd]; apply Complex.ext <;> simp [P₀] <;> norm_num
  have hA'_not : secondCircleIntersection 0 1 P₀ ∉ ({1, -1, Complex.I} : Set ℂ) := by
    rw [hA']; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨fun h ↦ by have := congrArg Complex.re h; simp at this; norm_num at this,
      fun h ↦ by have := congrArg Complex.re h; simp at this; norm_num at this,
      fun h ↦ by have := congrArg Complex.re h; simp at this⟩
  have hB'_not : secondCircleIntersection 0 (-1) P₀ ∉ ({1, -1, Complex.I} : Set ℂ) := by
    rw [hB']; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨fun h ↦ by have := congrArg Complex.re h; simp at this; norm_num at this,
      fun h ↦ by have := congrArg Complex.re h; simp at this; norm_num at this,
      fun h ↦ by have := congrArg Complex.re h; simp at this⟩
  have hC'_not : secondCircleIntersection 0 Complex.I P₀ ∉ ({1, -1, Complex.I} : Set ℂ) := by
    rw [hC']; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨fun h ↦ by have := congrArg Complex.re h; simp at this; norm_num at this,
      fun h ↦ by have := congrArg Complex.re h; simp at this; norm_num at this,
      fun h ↦ by have := congrArg Complex.re h; simp at this⟩
  have hNa_ne : lineReflectionA 0 (secondCircleIntersection 0 1 P₀) (-1) Complex.I ≠
      ninePointCenterOfCircumcenter 0 1 (-1) Complex.I := by
    have hA'dist : dist (secondCircleIntersection 0 1 P₀) 0 = 1 :=
      (dist_secondCircleIntersection_center 0 1 P₀ hPA).trans hA
    have hLa := lineReflectionA_sub_center_of_dist_eq hA'dist hB hC one_ne_zero hBC
    have hN := ninePointCenterOfCircumcenter_sub_center_complex 0 1 (-1) Complex.I
    rw [sub_zero, sub_zero, sub_zero, sub_zero] at hLa
    rw [sub_zero, sub_zero, sub_zero, sub_zero] at hN
    intro heq
    rw [hLa, hN, hA'] at heq
    have hd : (3 / 5 - 4 / 5 * Complex.I : ℂ) ≠ 0 := fun h ↦ by
      have := congrArg Complex.re h; simp at this
    have hdiv : (-1 : ℂ) * Complex.I / (3 / 5 - 4 / 5 * Complex.I) =
        4 / 5 - 3 / 5 * Complex.I := by
      rw [div_eq_iff hd]; apply Complex.ext <;> simp <;> norm_num
    rw [hdiv] at heq
    have hre' := congrArg Complex.re heq; simp at hre'; norm_num at hre'
  exact ⟨0, 1, -1, Complex.I, P₀, 1, hA, hB, hC, one_ne_zero, hAB, hBC, hCA, hPO, hPA, hPB, hPC,
    hPR, hA'_not, hB'_not, hC'_not, hNa_ne,
    example3_part1_lineReflections_concyclic hA hB hC one_ne_zero hAB hBC hCA hPA hPB hPC hPR⟩

end Papers.arxiv_1908_05084
