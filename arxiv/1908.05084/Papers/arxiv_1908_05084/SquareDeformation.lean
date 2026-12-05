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

public import PaperLib.Geometry.Polygon.Basic
public import PaperLib.Geometry.Polygon.SignedArea
public import Mathlib.Geometry.Euclidean.Angle.Oriented.RightAngle
public import Mathlib.Geometry.Euclidean.Angle.Sphere
public import Mathlib.Geometry.Euclidean.Triangle

/-!
# Deformation of a Square with its Center (Section 2.1 & 2.2 of `arXiv:1908.05084v2`)

This module formalizes Section 2.1 (the undeformed square configuration, **Theorem 1** on the
perpendicularity and equal lengths of the opposite apex segments $O_{ab}O_{cd}$ and $O_{bc}O_{da}$
of right-isosceles triangles constructed on the sides of a quadrilateral $ABCD$, and the cyclic
quadrilateral formed by the four adjacent internal angle-bisector intersections $O_1, O_2, O_3,
O_4$) and Section 2.2 of Alexander Skutin, *Cosmology of Plane Geometry* (`arXiv:1908.05084v2`).

## Main declarations

* `Papers.arxiv_1908_05084.rightIsoscelesApex`,
  `Papers.arxiv_1908_05084.IsOrientedRightIsoscelesApex`,
  `Papers.arxiv_1908_05084.quadRightIsoscelesApex`:
  the apex $O_{ab}$ of the oriented right-isosceles triangle constructed on a directed segment $AB$
  in a 2D oriented Euclidean affine space, its relational characterization
  $B -_{\mathrm{v}} O_{ab} = J(A -_{\mathrm{v}} O_{ab})$, its isosceles and right-angle properties
  ($|O_{ab}A| = |O_{ab}B|$ and $\angle A O_{ab} B = \pi / 2$), and the four side apexes
  $O_{ab}, O_{bc}, O_{cd}, O_{da}$ of a quadrilateral `q : Polygon P 4`.
* `Papers.arxiv_1908_05084.IsOrientedSquare`,
  `Papers.arxiv_1908_05084.squareCenter`,
  `Papers.arxiv_1908_05084.undeformed_square_rightIsoscelesApex_eq_center`,
  `Papers.arxiv_1908_05084.quadRightIsoscelesApex_unitSquarePolygon`:
  in an undeformed oriented square $ABCD$, all four side lengths are equal, the diagonals bisect
  each other at $O$, and all four internal right-isosceles apexes coincide with the center
  $O = O_{ab} = O_{bc} = O_{cd} = O_{da}$.
* `Papers.arxiv_1908_05084.rightIsoscelesApex_vsub_opposite_eq_rightAngleRotation`,
  `Papers.arxiv_1908_05084.theorem1_square_deformation_inner_eq_zero`,
  `Papers.arxiv_1908_05084.theorem1_square_deformation_dist_eq`,
  `Papers.arxiv_1908_05084.theorem1_deformation_of_square_with_center`,
  `Papers.arxiv_1908_05084.theorem1_square_deformation_of_isOrientedRightIsoscelesApex`,
  `Papers.arxiv_1908_05084.theorem1_quadRightIsoscelesApex`:
  **Theorem 1 (Deformation of a square with its center)** — for any quadrilateral $ABCD$ with
  similarly oriented right-isosceles triangles $O_{ab}AB, O_{bc}BC, O_{cd}CD, O_{da}DA$ constructed
  on its sides, $O_{ab}O_{cd} \perp O_{bc}O_{da}$ and $|O_{ab}O_{cd}| = |O_{bc}O_{da}|$.
* `Papers.arxiv_1908_05084.asymmetricConvexQuad`,
  `Papers.arxiv_1908_05084.quadRightIsoscelesApex_planarRectangleOneTwo`,
  `Papers.arxiv_1908_05084.quadRightIsoscelesApex_asymmetricConvexQuad_mem_hull`:
  concrete non-square convex quadrilateral instantiations whose internal right-isosceles apexes
  lie in `convexHull ℝ {A, B, C, D}` and split away from a single common center (yielding four
  distinct apexes on `Polygon.planarRectangleOneTwo`, and non-collapsed orthogonal equal-length
  opposite apex segments on the non-parallelogram `asymmetricConvexQuad`).
* `Papers.arxiv_1908_05084.quad_oangle_sum_eq_zero`,
  `Papers.arxiv_1908_05084.angleBisector_opposite_angles_add_eq_pi`,
  `Papers.arxiv_1908_05084.IsAngleBisectorPoint`,
  `Papers.arxiv_1908_05084.two_zsmul_oangle_bisector_intersection`,
  `Papers.arxiv_1908_05084.angleBisector_quad_two_zsmul_oangle_eq`,
  `Papers.arxiv_1908_05084.angleBisector_quad_cospherical`,
  `Papers.arxiv_1908_05084.angleBisector_quad_concyclic`,
  `Papers.arxiv_1908_05084.quadAngleBisectorIntersection`,
  `Papers.arxiv_1908_05084.bisectorTrapezoid`,
  `Papers.arxiv_1908_05084.bisectorTrapezoid_angleBisector_concyclic`:
  the angle-bisector deformation of a square with its center (`main.tex`, line 87), deriving from
  the actual internal angle bisectors of quadrilateral $ABCD$ that the four intersection points
  $O_1, O_2, O_3, O_4$ form a cyclic (concyclic and cospherical) configuration, together with
  concrete rectangle and non-parallelogram isosceles trapezoid witnesses.

## Source correspondence

* Section 2.1 (`main.tex`, lines 59–88) and Section 2.2 (lines
  89–107).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_1908_05084

open EuclideanGeometry Module Set
open scoped Affine EuclideanGeometry Matrix RealInnerProductSpace

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P] [Fact (finrank ℝ V = 2)]

/-! ### Section 1: Oriented Right-Isosceles Triangle Apex on a Directed Segment -/

/-- The apex $O_{ab}$ of the oriented right-isosceles triangle constructed on the directed segment
$AB$ in a two-dimensional oriented Euclidean affine space $(V, P, o)$, obtained by advancing from
the midpoint of $AB$ by $\frac{1}{2} J(B -_{\mathrm{v}} A)$, where
$J = o.\mathrm{rightAngleRotation}$. -/
noncomputable def rightIsoscelesApex (o : Orientation ℝ V (Fin 2)) (A B : P) : P :=
  (2 : ℝ)⁻¹ • o.rightAngleRotation (B -ᵥ A) +ᵥ midpoint ℝ A B

/-- Definitional unfolding of `rightIsoscelesApex`. -/
theorem rightIsoscelesApex_def (o : Orientation ℝ V (Fin 2)) (A B : P) :
    rightIsoscelesApex o A B =
      (2 : ℝ)⁻¹ • o.rightAngleRotation (B -ᵥ A) +ᵥ midpoint ℝ A B := by rfl

/-- When $A = B$, the right-isosceles apex on $AA$ collapses to $A$. -/
@[simp]
theorem rightIsoscelesApex_self (o : Orientation ℝ V (Fin 2)) (A : P) :
    rightIsoscelesApex o A A = A := by
  simp [rightIsoscelesApex_def]

/-- Displacement vector from $A$ to `rightIsoscelesApex o A B` in terms of $B -_{\mathrm{v}} A$ and
its quarter-turn $J(B -_{\mathrm{v}} A)$. -/
theorem rightIsoscelesApex_vsub_left (o : Orientation ℝ V (Fin 2)) (A B : P) :
    rightIsoscelesApex o A B -ᵥ A =
      (2 : ℝ)⁻¹ • (B -ᵥ A) + (2 : ℝ)⁻¹ • o.rightAngleRotation (B -ᵥ A) := by
  rw [rightIsoscelesApex_def, vadd_vsub_assoc, midpoint_vsub_left, invOf_eq_inv, add_comm]

/-- Displacement vector from `rightIsoscelesApex o A B` to $A$. -/
theorem vsub_rightIsoscelesApex_left (o : Orientation ℝ V (Fin 2)) (A B : P) :
    A -ᵥ rightIsoscelesApex o A B =
      -(2 : ℝ)⁻¹ • (B -ᵥ A) - (2 : ℝ)⁻¹ • o.rightAngleRotation (B -ᵥ A) := by
  rw [← neg_vsub_eq_vsub_rev, rightIsoscelesApex_vsub_left, neg_add_rev, add_comm,
    ← sub_eq_add_neg, neg_smul]

/-- Displacement vector from `rightIsoscelesApex o A B` to $B$. -/
theorem vsub_rightIsoscelesApex_right (o : Orientation ℝ V (Fin 2)) (A B : P) :
    B -ᵥ rightIsoscelesApex o A B =
      (2 : ℝ)⁻¹ • (B -ᵥ A) - (2 : ℝ)⁻¹ • o.rightAngleRotation (B -ᵥ A) := by
  calc
    B -ᵥ rightIsoscelesApex o A B
        = (B -ᵥ A) + (A -ᵥ rightIsoscelesApex o A B) := (vsub_add_vsub_cancel B A _).symm
    _ = (2 : ℝ)⁻¹ • (B -ᵥ A) - (2 : ℝ)⁻¹ • o.rightAngleRotation (B -ᵥ A) := by
        rw [vsub_rightIsoscelesApex_left]
        apply ext_inner_right ℝ
        intro w
        simp only [inner_add_left, inner_sub_left, inner_smul_left, conj_trivial]
        ring

/-- Rotating $A -_{\mathrm{v}} O_{ab}$ by $+\pi / 2$ yields $B -_{\mathrm{v}} O_{ab}$. -/
theorem vsub_rightIsoscelesApex_right_eq_rightAngleRotation
    (o : Orientation ℝ V (Fin 2)) (A B : P) :
    B -ᵥ rightIsoscelesApex o A B =
      o.rightAngleRotation (A -ᵥ rightIsoscelesApex o A B) := by
  rw [vsub_rightIsoscelesApex_left, vsub_rightIsoscelesApex_right, map_sub, map_smul,
    map_smul, o.rightAngleRotation_rightAngleRotation, smul_neg, sub_neg_eq_add, neg_smul,
    add_comm, ← sub_eq_add_neg]

/-- Relational predicate characterizing the apex $O_{ab}$ of an oriented right-isosceles triangle
$O_{ab}AB$ with $\angle A O_{ab} B = +\pi/2$ and $|O_{ab}A| = |O_{ab}B|$: the displacement vector
$B -_{\mathrm{v}} O_{ab}$ is the $+\pi/2$ rotation of $A -_{\mathrm{v}} O_{ab}$. -/
def IsOrientedRightIsoscelesApex (o : Orientation ℝ V (Fin 2)) (A B O_ab : P) : Prop :=
  B -ᵥ O_ab = o.rightAngleRotation (A -ᵥ O_ab)

/-- Definitional unfolding of `IsOrientedRightIsoscelesApex`. -/
theorem isOrientedRightIsoscelesApex_def (o : Orientation ℝ V (Fin 2)) (A B O_ab : P) :
    IsOrientedRightIsoscelesApex o A B O_ab =
      (B -ᵥ O_ab = o.rightAngleRotation (A -ᵥ O_ab)) := by rfl

/-- Characterization of `IsOrientedRightIsoscelesApex` as a rotation identity. -/
@[simp]
theorem isOrientedRightIsoscelesApex_iff (o : Orientation ℝ V (Fin 2)) (A B O_ab : P) :
    IsOrientedRightIsoscelesApex o A B O_ab ↔
      B -ᵥ O_ab = o.rightAngleRotation (A -ᵥ O_ab) := by rfl

/-- `rightIsoscelesApex o A B` satisfies `IsOrientedRightIsoscelesApex o A B`. -/
theorem isOrientedRightIsoscelesApex_rightIsoscelesApex
    (o : Orientation ℝ V (Fin 2)) (A B : P) :
    IsOrientedRightIsoscelesApex o A B (rightIsoscelesApex o A B) :=
  vsub_rightIsoscelesApex_right_eq_rightAngleRotation o A B

/-- Uniqueness of the oriented right-isosceles apex: `IsOrientedRightIsoscelesApex o A B O_ab` holds
if and only if `O_ab = rightIsoscelesApex o A B`. -/
theorem isOrientedRightIsoscelesApex_iff_eq_rightIsoscelesApex
    (o : Orientation ℝ V (Fin 2)) (A B O_ab : P) :
    IsOrientedRightIsoscelesApex o A B O_ab ↔ O_ab = rightIsoscelesApex o A B := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ isOrientedRightIsoscelesApex_rightIsoscelesApex o A B⟩
  rw [isOrientedRightIsoscelesApex_iff] at h
  have h0 := vsub_rightIsoscelesApex_right_eq_rightAngleRotation o A B
  set d : V := O_ab -ᵥ rightIsoscelesApex o A B
  have hA : (A -ᵥ rightIsoscelesApex o A B) - (A -ᵥ O_ab) = d :=
    vsub_sub_vsub_cancel_left O_ab (rightIsoscelesApex o A B) A
  have hB : (B -ᵥ rightIsoscelesApex o A B) - (B -ᵥ O_ab) = d :=
    vsub_sub_vsub_cancel_left O_ab (rightIsoscelesApex o A B) B
  have hJd : o.rightAngleRotation d = d := by
    calc
      o.rightAngleRotation d
          = o.rightAngleRotation ((A -ᵥ rightIsoscelesApex o A B) - (A -ᵥ O_ab)) := by rw [hA]
      _ = o.rightAngleRotation (A -ᵥ rightIsoscelesApex o A B) -
            o.rightAngleRotation (A -ᵥ O_ab) := map_sub _ _ _
      _ = (B -ᵥ rightIsoscelesApex o A B) - (B -ᵥ O_ab) := by rw [← h0, ← h]
      _ = d := hB
  have hd0 : d = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    calc
      ⟪d, d⟫ = ⟪o.rightAngleRotation d, d⟫ := by rw [hJd]
      _ = 0 := o.inner_rightAngleRotation_self d
  exact vsub_eq_zero_iff_eq.mp hd0

/-- **Isosceles property**: `rightIsoscelesApex o A B` is equidistant from $A$ and $B$. -/
theorem dist_rightIsoscelesApex_left_eq_right (o : Orientation ℝ V (Fin 2)) (A B : P) :
    dist (rightIsoscelesApex o A B) A = dist (rightIsoscelesApex o A B) B := by
  rw [dist_comm _ A, dist_comm _ B, dist_eq_norm_vsub V A, dist_eq_norm_vsub V B,
    vsub_rightIsoscelesApex_right_eq_rightAngleRotation, o.rightAngleRotation.norm_map]

/-- Any point satisfying `IsOrientedRightIsoscelesApex o A B O_ab` is equidistant from $A$ and
$B$. -/
theorem IsOrientedRightIsoscelesApex.dist_eq {o : Orientation ℝ V (Fin 2)} {A B O_ab : P}
    (h : IsOrientedRightIsoscelesApex o A B O_ab) :
    dist O_ab A = dist O_ab B := by
  rw [(isOrientedRightIsoscelesApex_iff_eq_rightIsoscelesApex o A B O_ab).mp h]
  exact dist_rightIsoscelesApex_left_eq_right o A B

/-- **Right-angle property (inner product form)**: the vectors from `rightIsoscelesApex o A B` to
$A$ and $B$ are orthogonal. -/
theorem inner_vsub_rightIsoscelesApex_eq_zero (o : Orientation ℝ V (Fin 2)) (A B : P) :
    ⟪A -ᵥ rightIsoscelesApex o A B, B -ᵥ rightIsoscelesApex o A B⟫ = 0 := by
  rw [vsub_rightIsoscelesApex_right_eq_rightAngleRotation, real_inner_comm,
    o.inner_rightAngleRotation_self]

/-- Orthogonality of $A -_{\mathrm{v}} O_{ab}$ and $B -_{\mathrm{v}} O_{ab}$ for any point
satisfying `IsOrientedRightIsoscelesApex o A B O_ab`. -/
theorem IsOrientedRightIsoscelesApex.inner_vsub_eq_zero {o : Orientation ℝ V (Fin 2)}
    {A B O_ab : P} (h : IsOrientedRightIsoscelesApex o A B O_ab) :
    ⟪A -ᵥ O_ab, B -ᵥ O_ab⟫ = 0 := by
  rw [(isOrientedRightIsoscelesApex_iff_eq_rightIsoscelesApex o A B O_ab).mp h]
  exact inner_vsub_rightIsoscelesApex_eq_zero o A B

/-- When $A \neq B$, the apex `rightIsoscelesApex o A B` is distinct from $A$. -/
theorem vsub_rightIsoscelesApex_left_ne_zero (o : Orientation ℝ V (Fin 2)) {A B : P}
    (hAB : A ≠ B) : A -ᵥ rightIsoscelesApex o A B ≠ 0 := by
  intro hA
  have hB : B -ᵥ rightIsoscelesApex o A B = 0 := by
    rw [vsub_rightIsoscelesApex_right_eq_rightAngleRotation, hA, map_zero]
  exact hAB ((vsub_eq_zero_iff_eq.mp hA).trans (vsub_eq_zero_iff_eq.mp hB).symm)

/-- **Oriented right-angle property**: when $A \neq B$, the oriented angle from
$A -_{\mathrm{v}} O_{ab}$ to $B -_{\mathrm{v}} O_{ab}$ equals $+\pi / 2$. -/
theorem oangle_rightIsoscelesApex_eq_pi_div_two (o : Orientation ℝ V (Fin 2)) {A B : P}
    (hAB : A ≠ B) :
    o.oangle (A -ᵥ rightIsoscelesApex o A B) (B -ᵥ rightIsoscelesApex o A B) =
      ↑(Real.pi / 2) := by
  rw [vsub_rightIsoscelesApex_right_eq_rightAngleRotation, ← o.rotation_pi_div_two]
  exact o.oangle_rotation_self_right (vsub_rightIsoscelesApex_left_ne_zero o hAB) _

/-- **Unoriented right-angle property** ($\angle A O_{ab} B = 90^\circ$, `main.tex` line 61):
the Euclidean angle $\angle A O_{ab} B$ equals $\pi / 2$. -/
theorem angle_rightIsoscelesApex_eq_pi_div_two (o : Orientation ℝ V (Fin 2)) (A B : P) :
    ∠ A (rightIsoscelesApex o A B) B = Real.pi / 2 := by
  rw [EuclideanGeometry.angle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two]
  exact inner_vsub_rightIsoscelesApex_eq_zero o A B

/-- The four side right-isosceles apexes $O_{ab}, O_{bc}, O_{cd}, O_{da}$ (`i = 0, 1, 2, 3`) of a
quadrilateral `q : Polygon P 4`. -/
noncomputable def quadRightIsoscelesApex (o : Orientation ℝ V (Fin 2)) (q : Polygon P 4)
    (i : Fin 4) : P :=
  rightIsoscelesApex o (q i) (q (finRotate 4 i))

/-- Definitional unfolding of `quadRightIsoscelesApex`. -/
theorem quadRightIsoscelesApex_def (o : Orientation ℝ V (Fin 2)) (q : Polygon P 4) (i : Fin 4) :
    quadRightIsoscelesApex o q i =
      rightIsoscelesApex o (q i) (q (finRotate 4 i)) := by rfl

/-- Side apex `0` ($O_{ab}$) of `q : Polygon P 4`. -/
@[simp]
theorem quadRightIsoscelesApex_zero (o : Orientation ℝ V (Fin 2)) (q : Polygon P 4) :
    quadRightIsoscelesApex o q 0 = rightIsoscelesApex o (q 0) (q 1) := by rfl

/-- Side apex `1` ($O_{bc}$) of `q : Polygon P 4`. -/
@[simp]
theorem quadRightIsoscelesApex_one (o : Orientation ℝ V (Fin 2)) (q : Polygon P 4) :
    quadRightIsoscelesApex o q 1 = rightIsoscelesApex o (q 1) (q 2) := by rfl

/-- Side apex `2` ($O_{cd}$) of `q : Polygon P 4`. -/
@[simp]
theorem quadRightIsoscelesApex_two (o : Orientation ℝ V (Fin 2)) (q : Polygon P 4) :
    quadRightIsoscelesApex o q 2 = rightIsoscelesApex o (q 2) (q 3) := by rfl

/-- Side apex `3` ($O_{da}$) of `q : Polygon P 4`. -/
@[simp]
theorem quadRightIsoscelesApex_three (o : Orientation ℝ V (Fin 2)) (q : Polygon P 4) :
    quadRightIsoscelesApex o q 3 = rightIsoscelesApex o (q 3) (q 0) := by rfl

/-! ### Section 2: Undeformed Square Configuration (`main.tex` lines 61–62) -/

/-- A quadrilateral `q : Polygon P 4` is an oriented square with respect to `o` if its first edge
vector $u = q_1 -_{\mathrm{v}} q_0$ is nonzero, $q_3 -_{\mathrm{v}} q_0 = J u$, and
$q_2 -_{\mathrm{v}} q_0 = u + J u$. -/
def IsOrientedSquare (o : Orientation ℝ V (Fin 2)) (q : Polygon P 4) : Prop :=
  q 1 -ᵥ q 0 ≠ 0 ∧
    q 3 -ᵥ q 0 = o.rightAngleRotation (q 1 -ᵥ q 0) ∧
    q 2 -ᵥ q 0 = (q 1 -ᵥ q 0) + (q 3 -ᵥ q 0)

/-- Definitional unfolding of `IsOrientedSquare`. -/
theorem isOrientedSquare_def (o : Orientation ℝ V (Fin 2)) (q : Polygon P 4) :
    IsOrientedSquare o q =
      (q 1 -ᵥ q 0 ≠ 0 ∧
        q 3 -ᵥ q 0 = o.rightAngleRotation (q 1 -ᵥ q 0) ∧
        q 2 -ᵥ q 0 = (q 1 -ᵥ q 0) + (q 3 -ᵥ q 0)) := by rfl

/-- Characterization of `IsOrientedSquare`. -/
@[simp]
theorem isOrientedSquare_iff (o : Orientation ℝ V (Fin 2)) (q : Polygon P 4) :
    IsOrientedSquare o q ↔
      q 1 -ᵥ q 0 ≠ 0 ∧
        q 3 -ᵥ q 0 = o.rightAngleRotation (q 1 -ᵥ q 0) ∧
        q 2 -ᵥ q 0 = (q 1 -ᵥ q 0) + (q 3 -ᵥ q 0) := by rfl

/-- The center $O$ of a quadrilateral `q : Polygon P 4`, defined as the midpoint of the diagonal
$q_0 q_2$. -/
noncomputable def squareCenter (q : Polygon P 4) : P :=
  midpoint ℝ (q 0) (q 2)

omit [Fact (finrank ℝ V = 2)] in
/-- Definitional unfolding of `squareCenter`. -/
theorem squareCenter_def (q : Polygon P 4) :
    squareCenter q = midpoint ℝ (q 0) (q 2) := by rfl

/-- In an oriented square `q`, the second edge displacement $q_2 -_{\mathrm{v}} q_1$ equals
$J(q_1 -_{\mathrm{v}} q_0)$. -/
theorem IsOrientedSquare.vsub_two_one {o : Orientation ℝ V (Fin 2)} {q : Polygon P 4}
    (hq : IsOrientedSquare o q) :
    q 2 -ᵥ q 1 = o.rightAngleRotation (q 1 -ᵥ q 0) := by
  rw [← vsub_sub_vsub_cancel_right (q 2) (q 1) (q 0), hq.2.2, hq.2.1, add_sub_cancel_left]

/-- In an oriented square `q`, the third edge displacement $q_3 -_{\mathrm{v}} q_2$ equals
$-(q_1 -_{\mathrm{v}} q_0)$. -/
theorem IsOrientedSquare.vsub_three_two {o : Orientation ℝ V (Fin 2)} {q : Polygon P 4}
    (hq : IsOrientedSquare o q) :
    q 3 -ᵥ q 2 = -(q 1 -ᵥ q 0) := by
  rw [← vsub_sub_vsub_cancel_right (q 3) (q 2) (q 0), hq.2.2, sub_add_cancel_right]

/-- In an oriented square `q`, the fourth edge displacement $q_0 -_{\mathrm{v}} q_3$ equals
$-J(q_1 -_{\mathrm{v}} q_0)$. -/
theorem IsOrientedSquare.vsub_zero_three {o : Orientation ℝ V (Fin 2)} {q : Polygon P 4}
    (hq : IsOrientedSquare o q) :
    q 0 -ᵥ q 3 = -o.rightAngleRotation (q 1 -ᵥ q 0) := by
  rw [← neg_vsub_eq_vsub_rev, hq.2.1]

/-- In an oriented square, the diagonals $q_0 q_2$ and $q_1 q_3$ bisect each other at
`squareCenter q`. -/
theorem IsOrientedSquare.squareCenter_eq_midpoint_diag {o : Orientation ℝ V (Fin 2)}
    {q : Polygon P 4} (hq : IsOrientedSquare o q) :
    squareCenter q = midpoint ℝ (q 1) (q 3) := by
  rw [← vsub_left_cancel_iff (p := q 0), squareCenter_def, midpoint_vsub_left, invOf_eq_inv,
    ← vsub_add_vsub_cancel (midpoint ℝ (q 1) (q 3)) (q 1) (q 0), midpoint_vsub_left,
    invOf_eq_inv, ← vsub_sub_vsub_cancel_right (q 3) (q 1) (q 0), hq.2.2]
  apply ext_inner_right ℝ
  intro w
  simp only [inner_add_left, inner_sub_left, inner_smul_left, conj_trivial]
  ring

/-- Every edge of an oriented square has length `‖q 1 -ᵥ q 0‖`. -/
theorem IsOrientedSquare.edgeLength_eq {o : Orientation ℝ V (Fin 2)} {q : Polygon P 4}
    (hq : IsOrientedSquare o q) (i : Fin 4) :
    q.edgeLength i = ‖q 1 -ᵥ q 0‖ := by
  rw [q.edgeLength_eq_norm_edgeVec, Polygon.edgeVec_def]
  fin_cases i
  · rfl
  · change ‖q 2 -ᵥ q 1‖ = ‖q 1 -ᵥ q 0‖
    rw [hq.vsub_two_one, o.rightAngleRotation.norm_map]
  · change ‖q 3 -ᵥ q 2‖ = ‖q 1 -ᵥ q 0‖
    rw [hq.vsub_three_two, norm_neg]
  · change ‖q 0 -ᵥ q 3‖ = ‖q 1 -ᵥ q 0‖
    rw [hq.vsub_zero_three, norm_neg, o.rightAngleRotation.norm_map]

/-- Every oriented square is an equilateral polygon. -/
theorem IsOrientedSquare.isEquilateral {o : Orientation ℝ V (Fin 2)} {q : Polygon P 4}
    (hq : IsOrientedSquare o q) :
    q.IsEquilateral := by
  intro i j
  rw [hq.edgeLength_eq i, hq.edgeLength_eq j]

/-- **Undeformed square configuration** (`main.tex`, lines 61–62): in an oriented square
$ABCD$, all four internal right-isosceles triangle apexes $O_{ab}, O_{bc}, O_{cd}, O_{da}$ coincide
with the center $O$ of the square ($O = O_{ab} = O_{bc} = O_{cd} = O_{da}$). -/
theorem undeformed_square_rightIsoscelesApex_eq_center {o : Orientation ℝ V (Fin 2)}
    {q : Polygon P 4} (hq : IsOrientedSquare o q) (i : Fin 4) :
    quadRightIsoscelesApex o q i = squareCenter q := by
  rw [← vsub_left_cancel_iff (p := q 0), squareCenter_def, midpoint_vsub_left, invOf_eq_inv,
    hq.2.2, hq.2.1]
  fin_cases i
  · change rightIsoscelesApex o (q 0) (q 1) -ᵥ q 0 = _
    rw [rightIsoscelesApex_vsub_left, smul_add]
  · change rightIsoscelesApex o (q 1) (q 2) -ᵥ q 0 = _
    rw [← vsub_add_vsub_cancel (rightIsoscelesApex o (q 1) (q 2)) (q 1) (q 0),
      rightIsoscelesApex_vsub_left, hq.vsub_two_one, o.rightAngleRotation_rightAngleRotation]
    apply ext_inner_right ℝ
    intro w
    simp only [inner_add_left, inner_smul_left, inner_neg_left, conj_trivial]
    ring
  · change rightIsoscelesApex o (q 2) (q 3) -ᵥ q 0 = _
    rw [← vsub_add_vsub_cancel (rightIsoscelesApex o (q 2) (q 3)) (q 2) (q 0),
      rightIsoscelesApex_vsub_left, hq.vsub_three_two, hq.2.2, hq.2.1, map_neg]
    apply ext_inner_right ℝ
    intro w
    simp only [inner_add_left, inner_smul_left, inner_neg_left, conj_trivial]
    ring
  · change rightIsoscelesApex o (q 3) (q 0) -ᵥ q 0 = _
    rw [← vsub_add_vsub_cancel (rightIsoscelesApex o (q 3) (q 0)) (q 3) (q 0),
      rightIsoscelesApex_vsub_left, hq.vsub_zero_three, hq.2.1, map_neg,
      o.rightAngleRotation_rightAngleRotation, neg_neg]
    apply ext_inner_right ℝ
    intro w
    simp only [inner_add_left, inner_smul_left, inner_neg_left, conj_trivial]
    ring

/-- Every oriented square is cospherical, with circumcenter `squareCenter q`. -/
theorem IsOrientedSquare.isCospherical {o : Orientation ℝ V (Fin 2)} {q : Polygon P 4}
    (hq : IsOrientedSquare o q) :
    q.IsCospherical := by
  refine ⟨squareCenter q, dist (q 0) (squareCenter q), ?_⟩
  rintro p ⟨i, rfl⟩
  have h01 : dist (squareCenter q) (q 0) = dist (squareCenter q) (q 1) := by
    have h := dist_rightIsoscelesApex_left_eq_right o (q 0) (q 1)
    rwa [← quadRightIsoscelesApex_zero, undeformed_square_rightIsoscelesApex_eq_center hq 0] at h
  have h12 : dist (squareCenter q) (q 1) = dist (squareCenter q) (q 2) := by
    have h := dist_rightIsoscelesApex_left_eq_right o (q 1) (q 2)
    rwa [← quadRightIsoscelesApex_one, undeformed_square_rightIsoscelesApex_eq_center hq 1] at h
  have h23 : dist (squareCenter q) (q 2) = dist (squareCenter q) (q 3) := by
    have h := dist_rightIsoscelesApex_left_eq_right o (q 2) (q 3)
    rwa [← quadRightIsoscelesApex_two, undeformed_square_rightIsoscelesApex_eq_center hq 2] at h
  rw [dist_comm (q i), dist_comm (q 0)]
  fin_cases i
  · rfl
  · exact h01.symm
  · exact (h01.trans h12).symm
  · exact ((h01.trans h12).trans h23).symm

/-- Explicit coordinate formula for `stdPlaneOrientation.rightAngleRotation` on
`EuclideanSpace ℝ (Fin 2)`: rotating $(u_0, u_1)$ by $+\pi / 2$ yields $(-u_1, u_0)$. -/
@[simp]
theorem stdPlaneOrientation_rightAngleRotation_apply (u : EuclideanSpace ℝ (Fin 2)) :
    stdPlaneOrientation.rightAngleRotation u = !₂[-u 1, u 0] := by
  apply ext_inner_right ℝ
  intro w
  rw [Orientation.inner_rightAngleRotation_left, stdPlaneOrientation_areaForm_apply,
    PiLp.inner_apply, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]
  ring

/-- Explicit coordinate formula for `rightIsoscelesApex stdPlaneOrientation A B` in
`EuclideanSpace ℝ (Fin 2)`. -/
theorem rightIsoscelesApex_stdPlaneOrientation_apply (A B : EuclideanSpace ℝ (Fin 2)) :
    rightIsoscelesApex stdPlaneOrientation A B =
      !₂[(A 0 + B 0 - (B 1 - A 1)) / 2, (A 1 + B 1 + (B 0 - A 0)) / 2] := by
  ext i
  rw [rightIsoscelesApex_def, midpoint_eq_smul_add, invOf_eq_inv, vadd_eq_add, vsub_eq_sub,
    stdPlaneOrientation_rightAngleRotation_apply]
  fin_cases i <;>
    · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, PiLp.add_apply, PiLp.smul_apply,
        PiLp.sub_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring

/-- The counterclockwise unit square `Polygon.unitSquarePolygon` satisfies `IsOrientedSquare` with
respect to `stdPlaneOrientation`. -/
theorem isOrientedSquare_unitSquarePolygon :
    IsOrientedSquare stdPlaneOrientation Polygon.unitSquarePolygon := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp at h0
  · ext i
    rw [vsub_eq_sub, vsub_eq_sub, stdPlaneOrientation_rightAngleRotation_apply]
    fin_cases i <;> simp
  · ext i
    fin_cases i <;> simp

/-- For the counterclockwise unit square `Polygon.unitSquarePolygon`, all four right-isosceles
apexes coincide at the center $(1/2, 1/2)$. -/
theorem quadRightIsoscelesApex_unitSquarePolygon (i : Fin 4) :
    quadRightIsoscelesApex stdPlaneOrientation Polygon.unitSquarePolygon i =
      !₂[(2 : ℝ)⁻¹, (2 : ℝ)⁻¹] := by
  rw [undeformed_square_rightIsoscelesApex_eq_center isOrientedSquare_unitSquarePolygon i,
    squareCenter_def, midpoint_eq_smul_add, invOf_eq_inv]
  ext j
  fin_cases j <;> simp

/-! ### Section 3: Theorem 1 — Deformation of a Square with its Center (`main.tex` lines 69–80) -/

/-- **Quarter-turn vector identity for Theorem 1** (`main.tex`, lines 69–80): for any four
points $A, B, C, D$ in an oriented Euclidean plane, the displacement vector
$O_{cd} -_{\mathrm{v}} O_{ab}$ between opposite right-isosceles apexes is the $+\pi / 2$ rotation of
$O_{da} -_{\mathrm{v}} O_{bc}$. -/
theorem rightIsoscelesApex_vsub_opposite_eq_rightAngleRotation
    (o : Orientation ℝ V (Fin 2)) (A B C D : P) :
    rightIsoscelesApex o C D -ᵥ rightIsoscelesApex o A B =
      o.rightAngleRotation (rightIsoscelesApex o D A -ᵥ rightIsoscelesApex o B C) := by
  have h1 : rightIsoscelesApex o C D -ᵥ rightIsoscelesApex o A B =
      ((rightIsoscelesApex o C D -ᵥ C) + (C -ᵥ A)) - (rightIsoscelesApex o A B -ᵥ A) := by
    rw [vsub_add_vsub_cancel, vsub_sub_vsub_cancel_right]
  have h2 : rightIsoscelesApex o D A -ᵥ rightIsoscelesApex o B C =
      ((rightIsoscelesApex o D A -ᵥ D) + (D -ᵥ A)) -
        ((rightIsoscelesApex o B C -ᵥ B) + (B -ᵥ A)) := by
    rw [vsub_add_vsub_cancel, vsub_add_vsub_cancel, vsub_sub_vsub_cancel_right]
  have hCB : C -ᵥ B = (C -ᵥ A) - (B -ᵥ A) := (vsub_sub_vsub_cancel_right C B A).symm
  have hDC : D -ᵥ C = (D -ᵥ A) - (C -ᵥ A) := (vsub_sub_vsub_cancel_right D C A).symm
  have hAD : A -ᵥ D = -(D -ᵥ A) := (neg_vsub_eq_vsub_rev D A).symm
  rw [h1, h2, rightIsoscelesApex_vsub_left, rightIsoscelesApex_vsub_left,
    rightIsoscelesApex_vsub_left, rightIsoscelesApex_vsub_left, hCB, hDC, hAD]
  simp only [map_sub, map_add, map_neg, map_smul, o.rightAngleRotation_rightAngleRotation]
  apply ext_inner_right ℝ
  intro w
  simp only [inner_add_left, inner_sub_left, inner_smul_left, inner_neg_left, conj_trivial]
  ring

/-- **Theorem 1, Part 1 (Orthogonality)** (`main.tex`, line 74): the opposite apex segments
$O_{ab}O_{cd}$ and $O_{bc}O_{da}$ are mutually perpendicular ($O_{ab}O_{cd} \perp O_{bc}O_{da}$). -/
theorem theorem1_square_deformation_inner_eq_zero
    (o : Orientation ℝ V (Fin 2)) (A B C D : P) :
    ⟪rightIsoscelesApex o C D -ᵥ rightIsoscelesApex o A B,
      rightIsoscelesApex o D A -ᵥ rightIsoscelesApex o B C⟫ = 0 := by
  rw [rightIsoscelesApex_vsub_opposite_eq_rightAngleRotation,
    o.inner_rightAngleRotation_self]

/-- **Theorem 1, Part 1 (Unoriented angle form)**: the unoriented Euclidean angle between the
displacement vectors $O_{cd} -_{\mathrm{v}} O_{ab}$ and $O_{da} -_{\mathrm{v}} O_{bc}$ equals
$\pi / 2$. -/
theorem theorem1_square_deformation_angle_eq_pi_div_two
    (o : Orientation ℝ V (Fin 2)) (A B C D : P) :
    InnerProductGeometry.angle
      (rightIsoscelesApex o C D -ᵥ rightIsoscelesApex o A B)
      (rightIsoscelesApex o D A -ᵥ rightIsoscelesApex o B C) = Real.pi / 2 := by
  rw [← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two]
  exact theorem1_square_deformation_inner_eq_zero o A B C D

/-- **Theorem 1, Part 1 (Oriented angle form)**: when $O_{bc} \neq O_{da}$, the oriented angle from
$O_{da} -_{\mathrm{v}} O_{bc}$ to $O_{cd} -_{\mathrm{v}} O_{ab}$ equals $+\pi / 2$. -/
theorem theorem1_square_deformation_oangle_eq_pi_div_two
    (o : Orientation ℝ V (Fin 2)) {A B C D : P}
    (h : rightIsoscelesApex o B C ≠ rightIsoscelesApex o D A) :
    o.oangle (rightIsoscelesApex o D A -ᵥ rightIsoscelesApex o B C)
      (rightIsoscelesApex o C D -ᵥ rightIsoscelesApex o A B) = ↑(Real.pi / 2) := by
  have hv : rightIsoscelesApex o D A -ᵥ rightIsoscelesApex o B C ≠ 0 := vsub_ne_zero.mpr h.symm
  rw [rightIsoscelesApex_vsub_opposite_eq_rightAngleRotation o A B C D, ← o.rotation_pi_div_two]
  exact o.oangle_rotation_self_right hv (↑(Real.pi / 2) : Real.Angle)

/-- **Theorem 1, Part 2 (Equal lengths)** (`main.tex`, line 75): the opposite apex segments
$O_{ab}O_{cd}$ and $O_{bc}O_{da}$ have equal Euclidean length
($|O_{ab}O_{cd}| = |O_{bc}O_{da}|$). -/
theorem theorem1_square_deformation_dist_eq
    (o : Orientation ℝ V (Fin 2)) (A B C D : P) :
    dist (rightIsoscelesApex o A B) (rightIsoscelesApex o C D) =
      dist (rightIsoscelesApex o B C) (rightIsoscelesApex o D A) := by
  rw [dist_comm (rightIsoscelesApex o A B), dist_comm (rightIsoscelesApex o B C),
    dist_eq_norm_vsub V, dist_eq_norm_vsub V,
    rightIsoscelesApex_vsub_opposite_eq_rightAngleRotation,
    o.rightAngleRotation.norm_map]

/-- **Theorem 1 (Deformation of a square with its center)** (`main.tex`, lines 69–80): for any four
points $A, B, C, D$ in an oriented Euclidean plane, the opposite right-isosceles triangle apexes
$O_{ab}, O_{bc}, O_{cd}, O_{da}$ satisfy:
(1) $O_{ab}O_{cd} \perp O_{bc}O_{da}$ (both in inner-product form and unoriented angle form), and
(2) $|O_{ab}O_{cd}| = |O_{bc}O_{da}|$. -/
theorem theorem1_deformation_of_square_with_center
    (o : Orientation ℝ V (Fin 2)) (A B C D : P) :
    ⟪rightIsoscelesApex o C D -ᵥ rightIsoscelesApex o A B,
      rightIsoscelesApex o D A -ᵥ rightIsoscelesApex o B C⟫ = 0 ∧
    InnerProductGeometry.angle
      (rightIsoscelesApex o C D -ᵥ rightIsoscelesApex o A B)
      (rightIsoscelesApex o D A -ᵥ rightIsoscelesApex o B C) = Real.pi / 2 ∧
    dist (rightIsoscelesApex o A B) (rightIsoscelesApex o C D) =
      dist (rightIsoscelesApex o B C) (rightIsoscelesApex o D A) :=
  ⟨theorem1_square_deformation_inner_eq_zero o A B C D,
    theorem1_square_deformation_angle_eq_pi_div_two o A B C D,
    theorem1_square_deformation_dist_eq o A B C D⟩

/-- Relational version of **Theorem 1**: for any four points $O_{ab}, O_{bc}, O_{cd}, O_{da}$
satisfying `IsOrientedRightIsoscelesApex` on the directed sides $AB, BC, CD, DA$, we have
$O_{cd} -_{\mathrm{v}} O_{ab} = J(O_{da} -_{\mathrm{v}} O_{bc})$,
$O_{ab}O_{cd} \perp O_{bc}O_{da}$, and $|O_{ab}O_{cd}| = |O_{bc}O_{da}|$. -/
theorem theorem1_square_deformation_of_isOrientedRightIsoscelesApex
    (o : Orientation ℝ V (Fin 2)) {A B C D O_ab O_bc O_cd O_da : P}
    (hAB : IsOrientedRightIsoscelesApex o A B O_ab)
    (hBC : IsOrientedRightIsoscelesApex o B C O_bc)
    (hCD : IsOrientedRightIsoscelesApex o C D O_cd)
    (hDA : IsOrientedRightIsoscelesApex o D A O_da) :
    O_cd -ᵥ O_ab = o.rightAngleRotation (O_da -ᵥ O_bc) ∧
      ⟪O_cd -ᵥ O_ab, O_da -ᵥ O_bc⟫ = 0 ∧
      dist O_ab O_cd = dist O_bc O_da := by
  rw [(isOrientedRightIsoscelesApex_iff_eq_rightIsoscelesApex o A B O_ab).mp hAB,
    (isOrientedRightIsoscelesApex_iff_eq_rightIsoscelesApex o B C O_bc).mp hBC,
    (isOrientedRightIsoscelesApex_iff_eq_rightIsoscelesApex o C D O_cd).mp hCD,
    (isOrientedRightIsoscelesApex_iff_eq_rightIsoscelesApex o D A O_da).mp hDA]
  exact ⟨rightIsoscelesApex_vsub_opposite_eq_rightAngleRotation o A B C D,
    theorem1_square_deformation_inner_eq_zero o A B C D,
    theorem1_square_deformation_dist_eq o A B C D⟩

/-- Interior-constrained relational version of **Theorem 1** (`main.tex`, lines 69–71: "Inside of
the convex quadrilateral $ABCD$ points $O_{ab}, O_{bc}, O_{cd}, O_{da}$ are chosen such that the
triangles $O_{ab}AB, O_{bc}BC, O_{cd}CD, O_{da}DA$ are right-isosceles"): the four apexes lie in
`convexHull ℝ {A, B, C, D}` and satisfy $O_{ab}O_{cd} \perp O_{bc}O_{da}$ and
$|O_{ab}O_{cd}| = |O_{bc}O_{da}|$. -/
theorem theorem1_square_deformation_of_mem_convexHull
    (o : Orientation ℝ V (Fin 2)) {A B C D O_ab O_bc O_cd O_da : V}
    (hAB : IsOrientedRightIsoscelesApex o A B O_ab)
    (hBC : IsOrientedRightIsoscelesApex o B C O_bc)
    (hCD : IsOrientedRightIsoscelesApex o C D O_cd)
    (hDA : IsOrientedRightIsoscelesApex o D A O_da)
    (hmAB : O_ab ∈ convexHull ℝ ({A, B, C, D} : Set V))
    (hmBC : O_bc ∈ convexHull ℝ ({A, B, C, D} : Set V))
    (hmCD : O_cd ∈ convexHull ℝ ({A, B, C, D} : Set V))
    (hmDA : O_da ∈ convexHull ℝ ({A, B, C, D} : Set V)) :
    ({O_ab, O_bc, O_cd, O_da} : Set V) ⊆ convexHull ℝ ({A, B, C, D} : Set V) ∧
      ⟪O_cd -ᵥ O_ab, O_da -ᵥ O_bc⟫ = 0 ∧
      dist O_ab O_cd = dist O_bc O_da := by
  have h1 := theorem1_square_deformation_of_isOrientedRightIsoscelesApex o hAB hBC hCD hDA
  refine ⟨?_, h1.2⟩
  simp_rw [Set.insert_subset_iff, Set.singleton_subset_iff]
  exact ⟨hmAB, hmBC, hmCD, hmDA⟩

/-- Polygon-indexed statement of **Theorem 1** for `q : Polygon P 4`. -/
theorem theorem1_quadRightIsoscelesApex
    (o : Orientation ℝ V (Fin 2)) (q : Polygon P 4) :
    ⟪quadRightIsoscelesApex o q 2 -ᵥ quadRightIsoscelesApex o q 0,
      quadRightIsoscelesApex o q 3 -ᵥ quadRightIsoscelesApex o q 1⟫ = 0 ∧
    dist (quadRightIsoscelesApex o q 0) (quadRightIsoscelesApex o q 2) =
      dist (quadRightIsoscelesApex o q 1) (quadRightIsoscelesApex o q 3) :=
  ⟨theorem1_square_deformation_inner_eq_zero o (q 0) (q 1) (q 2) (q 3),
    theorem1_square_deformation_dist_eq o (q 0) (q 1) (q 2) (q 3)⟩

/-! ### Section 4: Non-Square Convex Quadrilateral Witnesses -/

/-- For the non-square rectangle `Polygon.planarRectangleOneTwo` with vertices
$(1, 2), (-1, 2), (-1, -2), (1, -2)$, the four internal right-isosceles apexes split into the four
distinct points $(0, 1), (1, 0), (0, -1), (-1, 0)$. -/
theorem quadRightIsoscelesApex_planarRectangleOneTwo :
    quadRightIsoscelesApex stdPlaneOrientation Polygon.planarRectangleOneTwo 0 = !₂[0, 1] ∧
    quadRightIsoscelesApex stdPlaneOrientation Polygon.planarRectangleOneTwo 1 = !₂[1, 0] ∧
    quadRightIsoscelesApex stdPlaneOrientation Polygon.planarRectangleOneTwo 2 = !₂[0, -1] ∧
    quadRightIsoscelesApex stdPlaneOrientation Polygon.planarRectangleOneTwo 3 = !₂[-1, 0] := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · ext i
      simp only [quadRightIsoscelesApex_zero, quadRightIsoscelesApex_one,
        quadRightIsoscelesApex_two, quadRightIsoscelesApex_three,
        rightIsoscelesApex_stdPlaneOrientation_apply, Polygon.planarRectangleOneTwo_zero,
        Polygon.planarRectangleOneTwo_one, Polygon.planarRectangleOneTwo_two,
        Polygon.planarRectangleOneTwo_three]
      fin_cases i <;>
        · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero,
            Matrix.cons_val_one]
          norm_num

/-- Every internal right-isosceles apex of `Polygon.planarRectangleOneTwo` lies inside the convex
hull `Polygon.planarRectangleOneTwo.hull ℝ`. -/
theorem quadRightIsoscelesApex_planarRectangleOneTwo_mem_hull (i : Fin 4) :
    quadRightIsoscelesApex stdPlaneOrientation Polygon.planarRectangleOneTwo i ∈
      Polygon.planarRectangleOneTwo.hull ℝ := by
  have hconv := Polygon.planarRectangleOneTwo.convex_hull (R := ℝ)
  have h0 := Polygon.planarRectangleOneTwo.apply_mem_hull (R := ℝ) 0
  have h1 := Polygon.planarRectangleOneTwo.apply_mem_hull (R := ℝ) 1
  have h2 := Polygon.planarRectangleOneTwo.apply_mem_hull (R := ℝ) 2
  have h3 := Polygon.planarRectangleOneTwo.apply_mem_hull (R := ℝ) 3
  have hapex := quadRightIsoscelesApex_planarRectangleOneTwo
  fin_cases i
  · change quadRightIsoscelesApex stdPlaneOrientation Polygon.planarRectangleOneTwo 0 ∈ _
    rw [hapex.1]
    have hm01 := hconv h0 h1 (by positivity : (0 : ℝ) ≤ 1 / 2) (by positivity : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    have hm23 := hconv h2 h3 (by positivity : (0 : ℝ) ≤ 1 / 2) (by positivity : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    have hm := hconv hm01 hm23 (by positivity : (0 : ℝ) ≤ 3 / 4) (by positivity : (0 : ℝ) ≤ 1 / 4)
      (by norm_num)
    convert hm using 1
    ext j
    fin_cases j <;>
      · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
        norm_num
  · change quadRightIsoscelesApex stdPlaneOrientation Polygon.planarRectangleOneTwo 1 ∈ _
    rw [hapex.2.1]
    have hm := hconv h3 h0 (by positivity : (0 : ℝ) ≤ 1 / 2) (by positivity : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    convert hm using 1
    ext j
    fin_cases j <;>
      · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
        norm_num
  · change quadRightIsoscelesApex stdPlaneOrientation Polygon.planarRectangleOneTwo 2 ∈ _
    rw [hapex.2.2.1]
    have hm01 := hconv h0 h1 (by positivity : (0 : ℝ) ≤ 1 / 2) (by positivity : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    have hm23 := hconv h2 h3 (by positivity : (0 : ℝ) ≤ 1 / 2) (by positivity : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    have hm := hconv hm01 hm23 (by positivity : (0 : ℝ) ≤ 1 / 4) (by positivity : (0 : ℝ) ≤ 3 / 4)
      (by norm_num)
    convert hm using 1
    ext j
    fin_cases j <;>
      · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
        norm_num
  · change quadRightIsoscelesApex stdPlaneOrientation Polygon.planarRectangleOneTwo 3 ∈ _
    rw [hapex.2.2.2]
    have hm := hconv h1 h2 (by positivity : (0 : ℝ) ≤ 1 / 2) (by positivity : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    convert hm using 1
    ext j
    fin_cases j <;>
      · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
        norm_num

/-- Asymmetric convex quadrilateral in `EuclideanSpace ℝ (Fin 2)` with vertices
$A = (0, 0), B = (4, 0), C = (3, 3), D = (0, 2)$, witnessing Theorem 1 on a non-equilateral,
non-parallelogram convex quadrilateral. -/
noncomputable def asymmetricConvexQuad : Polygon (EuclideanSpace ℝ (Fin 2)) 4 :=
  ⟨![!₂[0, 0], !₂[4, 0], !₂[3, 3], !₂[0, 2]]⟩

/-- Definitional unfolding of `asymmetricConvexQuad`. -/
theorem asymmetricConvexQuad_def :
    asymmetricConvexQuad = ⟨![!₂[0, 0], !₂[4, 0], !₂[3, 3], !₂[0, 2]]⟩ := by rfl

/-- Vertex `0` of `asymmetricConvexQuad` is `(0, 0)`. -/
@[simp]
theorem asymmetricConvexQuad_zero : asymmetricConvexQuad 0 = !₂[0, 0] := by rfl

/-- Vertex `1` of `asymmetricConvexQuad` is `(4, 0)`. -/
@[simp]
theorem asymmetricConvexQuad_one : asymmetricConvexQuad 1 = !₂[4, 0] := by rfl

/-- Vertex `2` of `asymmetricConvexQuad` is `(3, 3)`. -/
@[simp]
theorem asymmetricConvexQuad_two : asymmetricConvexQuad 2 = !₂[3, 3] := by rfl

/-- Vertex `3` of `asymmetricConvexQuad` is `(0, 2)`. -/
@[simp]
theorem asymmetricConvexQuad_three : asymmetricConvexQuad 3 = !₂[0, 2] := by rfl

/-- Explicit coordinates of the four side right-isosceles apexes of `asymmetricConvexQuad`:
$O_{ab} = (2, 2)$, $O_{bc} = (2, 1)$, $O_{cd} = (2, 1)$, and $O_{da} = (1, 1)$. -/
theorem quadRightIsoscelesApex_asymmetricConvexQuad :
    quadRightIsoscelesApex stdPlaneOrientation asymmetricConvexQuad 0 = !₂[2, 2] ∧
    quadRightIsoscelesApex stdPlaneOrientation asymmetricConvexQuad 1 = !₂[2, 1] ∧
    quadRightIsoscelesApex stdPlaneOrientation asymmetricConvexQuad 2 = !₂[2, 1] ∧
    quadRightIsoscelesApex stdPlaneOrientation asymmetricConvexQuad 3 = !₂[1, 1] := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · ext i
      simp only [quadRightIsoscelesApex_zero, quadRightIsoscelesApex_one,
        quadRightIsoscelesApex_two, quadRightIsoscelesApex_three,
        rightIsoscelesApex_stdPlaneOrientation_apply, asymmetricConvexQuad_zero,
        asymmetricConvexQuad_one, asymmetricConvexQuad_two, asymmetricConvexQuad_three]
      fin_cases i <;>
        · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero,
            Matrix.cons_val_one]
          norm_num

/-- All four right-isosceles apexes of `asymmetricConvexQuad` lie inside its convex hull
`asymmetricConvexQuad.hull ℝ` (`main.tex`, line 69: "Inside of the convex quadrilateral $ABCD$
points $O_{ab}, O_{bc}, O_{cd}, O_{da}$ are chosen"). -/
theorem quadRightIsoscelesApex_asymmetricConvexQuad_mem_hull (i : Fin 4) :
    quadRightIsoscelesApex stdPlaneOrientation asymmetricConvexQuad i ∈
      asymmetricConvexQuad.hull ℝ := by
  have hconv := asymmetricConvexQuad.convex_hull (R := ℝ)
  have h0 := asymmetricConvexQuad.apply_mem_hull (R := ℝ) 0
  have h1 := asymmetricConvexQuad.apply_mem_hull (R := ℝ) 1
  have h2 := asymmetricConvexQuad.apply_mem_hull (R := ℝ) 2
  have h3 := asymmetricConvexQuad.apply_mem_hull (R := ℝ) 3
  have hapex := quadRightIsoscelesApex_asymmetricConvexQuad
  have hm13 : !₂[(2 : ℝ), 1] ∈ asymmetricConvexQuad.hull ℝ := by
    have hm := hconv h1 h3 (by positivity : (0 : ℝ) ≤ 1 / 2) (by positivity : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    convert hm using 1
    ext j
    fin_cases j <;>
      · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
        norm_num
  fin_cases i
  · change quadRightIsoscelesApex stdPlaneOrientation asymmetricConvexQuad 0 ∈ _
    rw [hapex.1]
    have hm := hconv h0 h2 (by positivity : (0 : ℝ) ≤ 1 / 3) (by positivity : (0 : ℝ) ≤ 2 / 3)
      (by norm_num)
    convert hm using 1
    ext j
    fin_cases j <;> simp
  · change quadRightIsoscelesApex stdPlaneOrientation asymmetricConvexQuad 1 ∈ _
    rw [hapex.2.1]
    exact hm13
  · change quadRightIsoscelesApex stdPlaneOrientation asymmetricConvexQuad 2 ∈ _
    rw [hapex.2.2.1]
    exact hm13
  · change quadRightIsoscelesApex stdPlaneOrientation asymmetricConvexQuad 3 ∈ _
    rw [hapex.2.2.2]
    have hm := hconv h0 h2 (by positivity : (0 : ℝ) ≤ 2 / 3) (by positivity : (0 : ℝ) ≤ 1 / 3)
      (by norm_num)
    convert hm using 1
    ext j
    fin_cases j <;> simp

/-- For `asymmetricConvexQuad`, the opposite apexes $O_{ab}$ and $O_{cd}$ are distinct (so the
orthogonal equal-length segments of Theorem 1 are nondegenerate). -/
theorem quadRightIsoscelesApex_asymmetricConvexQuad_zero_ne_two :
    quadRightIsoscelesApex stdPlaneOrientation asymmetricConvexQuad 0 ≠
      quadRightIsoscelesApex stdPlaneOrientation asymmetricConvexQuad 2 := by
  rw [quadRightIsoscelesApex_asymmetricConvexQuad.1,
    quadRightIsoscelesApex_asymmetricConvexQuad.2.2.1]
  intro h
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
  norm_num at h1

/-! ### Section 5: Angle-Bisector Deformation of a Square with its Center (`main.tex` line 87) -/

/-- **Sum of the four interior oriented angles of a quadrilateral**: for any four points
$A, B, C, D$ in an oriented Euclidean plane with $A \neq B$, $B \neq C$, $C \neq D$, $D \neq A$,
and $A \neq C$ (where the interior angles at $A$ and $C$ decompose along diagonal $AC$), the sum of
the four interior oriented angles $\measuredangle DAB + \measuredangle ABC + \measuredangle BCD +
\measuredangle CDA$ vanishes in `Real.Angle` (i.e. equals $2\pi \equiv 0 \pmod{2\pi}$). -/
theorem quad_oangle_sum_eq_zero [Module.Oriented ℝ V (Fin 2)] {A B C D : P}
    (hAB : A ≠ B) (hBC : B ≠ C) (hCD : C ≠ D) (hDA : D ≠ A) (hAC : A ≠ C) :
    ∡ D A B + ∡ A B C + ∡ B C D + ∡ C D A = 0 := by
  have hA : ∡ D A B = ∡ D A C + ∡ C A B :=
    (oangle_add hDA hAC.symm hAB.symm).symm
  have hC : ∡ B C D = ∡ B C A + ∡ A C D :=
    (oangle_add hBC hAC hCD.symm).symm
  have hABC : ∡ A B C + ∡ B C A + ∡ C A B = ↑Real.pi :=
    oangle_add_oangle_add_oangle_eq_pi hAB.symm hBC.symm hAC
  have hCDA : ∡ C D A + ∡ D A C + ∡ A C D = ↑Real.pi :=
    oangle_add_oangle_add_oangle_eq_pi hCD.symm hDA.symm hAC.symm
  calc
    ∡ D A B + ∡ A B C + ∡ B C D + ∡ C D A
        = (∡ A B C + ∡ B C A + ∡ C A B) + (∡ C D A + ∡ D A C + ∡ A C D) := by
          rw [hA, hC]; abel
    _ = (Real.pi : Real.Angle) + (Real.pi : Real.Angle) := by rw [hABC, hCDA]
    _ = 0 := Real.Angle.coe_pi_add_coe_pi

omit [Fact (finrank ℝ V = 2)] in
/-- **Angle-bisector opposite apex angles sum to $\pi$** (`main.tex`, line 87): in a convex
quadrilateral $ABCD$ whose interior angles $\alpha, \beta, \gamma, \delta$ satisfy
$\alpha + \beta + \gamma + \delta = 2\pi$, if $O_1$ is the intersection of the internal angle
bisectors at $A$ and $B$ ($\angle O_1 A B = \alpha / 2$, $\angle A B O_1 = \beta / 2$) and $O_3$ is
the intersection of the internal angle bisectors at $C$ and $D$ ($\angle O_3 C D = \gamma / 2$,
$\angle C D O_3 = \delta / 2$), then the opposite angles at $O_1$ and $O_3$ are supplementary:
$\angle A O_1 B + \angle C O_3 D = \pi$. -/
theorem angleBisector_opposite_angles_add_eq_pi {A B C D O₁ O₃ : P} {α β γ δ : ℝ}
    (hAB : A ≠ B) (hCD : C ≠ D)
    (hA : ∠ O₁ A B = α / 2) (hB : ∠ A B O₁ = β / 2)
    (hC : ∠ O₃ C D = γ / 2) (hD : ∠ C D O₃ = δ / 2)
    (hsum : α + β + γ + δ = 2 * Real.pi) :
    ∠ A O₁ B + ∠ C O₃ D = Real.pi := by
  have htri1 := angle_add_angle_add_angle_eq_pi O₁ hAB.symm
  have htri2 := angle_add_angle_add_angle_eq_pi O₃ hCD.symm
  rw [angle_comm B O₁ A, hA, hB] at htri1
  rw [angle_comm D O₃ C, hC, hD] at htri2
  linarith

/-- Point $Q$ lies on the angle bisector of $\measuredangle XYZ$ in an oriented Euclidean plane
when the oriented angles $\measuredangle XYQ$ and $\measuredangle QYZ$ coincide. -/
def IsAngleBisectorPoint [Module.Oriented ℝ V (Fin 2)] (X Y Z Q : P) : Prop :=
  ∡ X Y Q = ∡ Q Y Z

/-- Definitional unfolding of `IsAngleBisectorPoint`. -/
theorem isAngleBisectorPoint_def [Module.Oriented ℝ V (Fin 2)] (X Y Z Q : P) :
    IsAngleBisectorPoint X Y Z Q = (∡ X Y Q = ∡ Q Y Z) := by rfl

/-- Characterization of `IsAngleBisectorPoint` as equality of oriented angles. -/
@[simp]
theorem isAngleBisectorPoint_iff [Module.Oriented ℝ V (Fin 2)] (X Y Z Q : P) :
    IsAngleBisectorPoint X Y Z Q ↔ ∡ X Y Q = ∡ Q Y Z := Iff.rfl

/-- **Bisector doubling (right half-angle)**: if $Q$ lies on the angle bisector of
$\measuredangle XYZ$ with $X, Q, Z \neq Y$, then $2 \measuredangle QYZ = \measuredangle XYZ$. -/
theorem IsAngleBisectorPoint.two_zsmul_oangle_right [Module.Oriented ℝ V (Fin 2)]
    {X Y Z Q : P} (h : IsAngleBisectorPoint X Y Z Q)
    (hXY : X ≠ Y) (hQY : Q ≠ Y) (hZY : Z ≠ Y) :
    (2 : ℤ) • ∡ Q Y Z = ∡ X Y Z := by
  rw [isAngleBisectorPoint_iff] at h
  rw [two_zsmul]
  nth_rw 1 [← h]
  exact oangle_add hXY hQY hZY

/-- **Bisector doubling (left half-angle)**: if $Q$ lies on the angle bisector of
$\measuredangle XYZ$ with $X, Q, Z \neq Y$, then $2 \measuredangle XYQ = \measuredangle XYZ$. -/
theorem IsAngleBisectorPoint.two_zsmul_oangle_left [Module.Oriented ℝ V (Fin 2)]
    {X Y Z Q : P} (h : IsAngleBisectorPoint X Y Z Q)
    (hXY : X ≠ Y) (hQY : Q ≠ Y) (hZY : Z ≠ Y) :
    (2 : ℤ) • ∡ X Y Q = ∡ X Y Z := by
  rw [(isAngleBisectorPoint_iff X Y Z Q).mp h]
  exact h.two_zsmul_oangle_right hXY hQY hZY

/-- Two points $Q_1, Q_2$ distinct from $Y$ lying on the angle bisector of $\measuredangle XYZ$
satisfy $2 \measuredangle Q_1 Y Q_2 = 0$. -/
theorem two_zsmul_oangle_eq_zero_of_isAngleBisectorPoint [Module.Oriented ℝ V (Fin 2)]
    {X Y Z Q₁ Q₂ : P} (hXY : X ≠ Y) (hZY : Z ≠ Y) (hQ₁Y : Q₁ ≠ Y) (hQ₂Y : Q₂ ≠ Y)
    (h₁ : IsAngleBisectorPoint X Y Z Q₁) (h₂ : IsAngleBisectorPoint X Y Z Q₂) :
    (2 : ℤ) • ∡ Q₁ Y Q₂ = 0 := by
  have hadd : (2 : ℤ) • ∡ X Y Q₁ + (2 : ℤ) • ∡ Q₁ Y Q₂ = (2 : ℤ) • ∡ X Y Q₂ := by
    rw [← smul_add, oangle_add hXY hQ₁Y hQ₂Y]
  rw [h₁.two_zsmul_oangle_left hXY hQ₁Y hZY,
    h₂.two_zsmul_oangle_left hXY hQ₂Y hZY] at hadd
  exact add_left_cancel (hadd.trans (add_zero _).symm)

/-- **Collinearity along an angle bisector**: two points $Q_1, Q_2$ distinct from $Y$ lying on the
angle bisector of $\measuredangle XYZ$ are collinear with $Y$. -/
theorem collinear_of_isAngleBisectorPoint [Module.Oriented ℝ V (Fin 2)]
    {X Y Z Q₁ Q₂ : P} (hXY : X ≠ Y) (hZY : Z ≠ Y) (hQ₁Y : Q₁ ≠ Y) (hQ₂Y : Q₂ ≠ Y)
    (h₁ : IsAngleBisectorPoint X Y Z Q₁) (h₂ : IsAngleBisectorPoint X Y Z Q₂) :
    Collinear ℝ ({Y, Q₁, Q₂} : Set P) := by
  have h0 := two_zsmul_oangle_eq_zero_of_isAngleBisectorPoint hXY hZY hQ₁Y hQ₂Y h₁ h₂
  rw [Set.insert_comm Y Q₁]
  exact oangle_eq_zero_or_eq_pi_iff_collinear.mp (Real.Angle.two_zsmul_eq_zero_iff.mp h0)

/-- **Triangle-bisector doubled-angle identity**: in $\triangle A O_1 B$, if $O_1$ lies on both
the angle bisector of $\measuredangle DAB$ and the angle bisector of $\measuredangle ABC$, then
$2 \measuredangle A O_1 B = \measuredangle DAB + \measuredangle ABC$. -/
theorem two_zsmul_oangle_eq_add_of_isAngleBisectorPoint [Module.Oriented ℝ V (Fin 2)]
    {A B C D O₁ : P} (hAB : A ≠ B) (hO₁A : O₁ ≠ A) (hO₁B : O₁ ≠ B)
    (hDA : D ≠ A) (hCB : C ≠ B)
    (hA : IsAngleBisectorPoint D A B O₁) (hB : IsAngleBisectorPoint A B C O₁) :
    (2 : ℤ) • ∡ A O₁ B = ∡ D A B + ∡ A B C := by
  have htri : ∡ A O₁ B + ∡ O₁ B A + ∡ B A O₁ = ↑Real.pi :=
    oangle_add_oangle_add_oangle_eq_pi hO₁A hO₁B.symm hAB
  have h2 : (2 : ℤ) • ∡ A O₁ B + (2 : ℤ) • ∡ O₁ B A + (2 : ℤ) • ∡ B A O₁ = 0 := by
    rw [← smul_add, ← smul_add, htri, Real.Angle.two_zsmul_coe_pi]
  have h2A : (2 : ℤ) • ∡ B A O₁ = -∡ D A B := by
    rw [oangle_rev O₁ A B, smul_neg, hA.two_zsmul_oangle_right hDA hO₁A hAB.symm]
  have h2B : (2 : ℤ) • ∡ O₁ B A = -∡ A B C := by
    rw [oangle_rev A B O₁, smul_neg, hB.two_zsmul_oangle_left hAB hO₁B hCB]
  rw [h2A, h2B] at h2
  calc
    (2 : ℤ) • ∡ A O₁ B
        = ((2 : ℤ) • ∡ A O₁ B + -∡ A B C + -∡ D A B) + (∡ D A B + ∡ A B C) := by abel
    _ = 0 + (∡ D A B + ∡ A B C) := by rw [h2]
    _ = ∡ D A B + ∡ A B C := zero_add _

/-- **Transfer along the bisector lines**: if $O_1$ and $O_4$ lie on the angle bisector of
$\measuredangle DAB$, and $O_1$ and $O_2$ lie on the angle bisector of $\measuredangle ABC$, then
$2 \measuredangle O_4 O_1 O_2 = \measuredangle DAB + \measuredangle ABC$. -/
theorem two_zsmul_oangle_bisector_intersection [Module.Oriented ℝ V (Fin 2)]
    {A B C D O₁ O₂ O₄ : P}
    (hAB : A ≠ B) (hBC : B ≠ C) (hDA : D ≠ A)
    (hO₁A : O₁ ≠ A) (hO₁B : O₁ ≠ B) (hO₁O₂ : O₁ ≠ O₂) (hO₁O₄ : O₁ ≠ O₄)
    (hO₂B : O₂ ≠ B) (hO₄A : O₄ ≠ A)
    (hO₁A_bis : IsAngleBisectorPoint D A B O₁) (hO₁B_bis : IsAngleBisectorPoint A B C O₁)
    (hO₄A_bis : IsAngleBisectorPoint D A B O₄) (hO₂B_bis : IsAngleBisectorPoint A B C O₂) :
    (2 : ℤ) • ∡ O₄ O₁ O₂ = ∡ D A B + ∡ A B C := by
  have hcolA : Collinear ℝ ({A, O₁, O₄} : Set P) :=
    collinear_of_isAngleBisectorPoint hDA hAB.symm hO₁A hO₄A hO₁A_bis hO₄A_bis
  have hcolB : Collinear ℝ ({B, O₁, O₂} : Set P) :=
    collinear_of_isAngleBisectorPoint hAB hBC.symm hO₁B hO₂B hO₁B_bis hO₂B_bis
  calc
    (2 : ℤ) • ∡ O₄ O₁ O₂
        = (2 : ℤ) • ∡ A O₁ O₂ :=
          (hcolA.two_zsmul_oangle_eq_left hO₁A.symm hO₁O₄.symm).symm
    _ = (2 : ℤ) • ∡ A O₁ B :=
          (hcolB.two_zsmul_oangle_eq_right hO₁B.symm hO₁O₂.symm).symm
    _ = ∡ D A B + ∡ A B C :=
          two_zsmul_oangle_eq_add_of_isAngleBisectorPoint hAB hO₁A hO₁B hDA hBC.symm
            hO₁A_bis hO₁B_bis

/-- **Oriented angle equality for the angle-bisector quadrilateral $O_1 O_2 O_3 O_4$**: if
$O_1, O_2, O_3, O_4$ are the four intersection points of adjacent internal angle bisectors of
quadrilateral $ABCD$ (with $O_1$ on the bisectors at $A$ and $B$, $O_2$ on those at $B$ and $C$,
$O_3$ on those at $C$ and $D$, and $O_4$ on those at $D$ and $A$), then
$2 \measuredangle O_2 O_1 O_4 = 2 \measuredangle O_2 O_3 O_4$. -/
theorem angleBisector_quad_two_zsmul_oangle_eq [Module.Oriented ℝ V (Fin 2)]
    {A B C D O₁ O₂ O₃ O₄ : P}
    (hAB : A ≠ B) (hBC : B ≠ C) (hCD : C ≠ D) (hDA : D ≠ A) (hAC : A ≠ C)
    (hO₁A : O₁ ≠ A) (hO₁B : O₁ ≠ B) (hO₁O₂ : O₁ ≠ O₂) (hO₁O₄ : O₁ ≠ O₄)
    (hO₃C : O₃ ≠ C) (hO₃D : O₃ ≠ D) (hO₃O₂ : O₃ ≠ O₂) (hO₃O₄ : O₃ ≠ O₄)
    (hO₂B : O₂ ≠ B) (hO₂C : O₂ ≠ C) (hO₄A : O₄ ≠ A) (hO₄D : O₄ ≠ D)
    (hO₁A_bis : IsAngleBisectorPoint D A B O₁) (hO₁B_bis : IsAngleBisectorPoint A B C O₁)
    (hO₂B_bis : IsAngleBisectorPoint A B C O₂) (hO₂C_bis : IsAngleBisectorPoint B C D O₂)
    (hO₃C_bis : IsAngleBisectorPoint B C D O₃) (hO₃D_bis : IsAngleBisectorPoint C D A O₃)
    (hO₄D_bis : IsAngleBisectorPoint C D A O₄) (hO₄A_bis : IsAngleBisectorPoint D A B O₄) :
    (2 : ℤ) • ∡ O₂ O₁ O₄ = (2 : ℤ) • ∡ O₂ O₃ O₄ := by
  have hO₁ : (2 : ℤ) • ∡ O₄ O₁ O₂ = ∡ D A B + ∡ A B C :=
    two_zsmul_oangle_bisector_intersection hAB hBC hDA hO₁A hO₁B hO₁O₂ hO₁O₄ hO₂B hO₄A
      hO₁A_bis hO₁B_bis hO₄A_bis hO₂B_bis
  have hO₃ : (2 : ℤ) • ∡ O₂ O₃ O₄ = ∡ B C D + ∡ C D A :=
    two_zsmul_oangle_bisector_intersection hCD hDA hBC hO₃C hO₃D hO₃O₄ hO₃O₂ hO₄D hO₂C
      hO₃C_bis hO₃D_bis hO₂C_bis hO₄D_bis
  have hq := quad_oangle_sum_eq_zero hAB hBC hCD hDA hAC
  have hsum : (2 : ℤ) • ∡ O₄ O₁ O₂ + (2 : ℤ) • ∡ O₂ O₃ O₄ = 0 := by
    rw [hO₁, hO₃, ← add_assoc, hq]
  rw [oangle_rev O₂ O₁ O₄, smul_neg, neg_add_eq_zero] at hsum
  exact hsum

/-- **Cosphericality of the angle-bisector intersections $O_1, O_2, O_3, O_4$**: when
$O_1, O_2, O_3, O_4$ are the intersections of adjacent internal angle bisectors of quadrilateral
$ABCD$ and $\{O_2, O_1, O_4\}$ is not collinear, the four points $\{O_1, O_2, O_3, O_4\}$ are
cospherical. -/
theorem angleBisector_quad_cospherical [Module.Oriented ℝ V (Fin 2)]
    {A B C D O₁ O₂ O₃ O₄ : P}
    (hAB : A ≠ B) (hBC : B ≠ C) (hCD : C ≠ D) (hDA : D ≠ A) (hAC : A ≠ C)
    (hO₁A : O₁ ≠ A) (hO₁B : O₁ ≠ B) (hO₁O₂ : O₁ ≠ O₂) (hO₁O₄ : O₁ ≠ O₄)
    (hO₃C : O₃ ≠ C) (hO₃D : O₃ ≠ D) (hO₃O₂ : O₃ ≠ O₂) (hO₃O₄ : O₃ ≠ O₄)
    (hO₂B : O₂ ≠ B) (hO₂C : O₂ ≠ C) (hO₄A : O₄ ≠ A) (hO₄D : O₄ ≠ D)
    (hO₁A_bis : IsAngleBisectorPoint D A B O₁) (hO₁B_bis : IsAngleBisectorPoint A B C O₁)
    (hO₂B_bis : IsAngleBisectorPoint A B C O₂) (hO₂C_bis : IsAngleBisectorPoint B C D O₂)
    (hO₃C_bis : IsAngleBisectorPoint B C D O₃) (hO₃D_bis : IsAngleBisectorPoint C D A O₃)
    (hO₄D_bis : IsAngleBisectorPoint C D A O₄) (hO₄A_bis : IsAngleBisectorPoint D A B O₄)
    (hn : ¬Collinear ℝ ({O₂, O₁, O₄} : Set P)) :
    Cospherical ({O₁, O₂, O₃, O₄} : Set P) := by
  rw [Set.insert_comm O₁ O₂]
  exact cospherical_of_two_zsmul_oangle_eq_of_not_collinear
    (angleBisector_quad_two_zsmul_oangle_eq hAB hBC hCD hDA hAC hO₁A hO₁B hO₁O₂ hO₁O₄
      hO₃C hO₃D hO₃O₂ hO₃O₄ hO₂B hO₂C hO₄A hO₄D
      hO₁A_bis hO₁B_bis hO₂B_bis hO₂C_bis hO₃C_bis hO₃D_bis hO₄D_bis hO₄A_bis) hn

/-- **Concyclicity of the angle-bisector intersections $O_1, O_2, O_3, O_4$**: when
$O_1, O_2, O_3, O_4$ are the intersections of adjacent internal angle bisectors of quadrilateral
$ABCD$ and $\{O_2, O_1, O_4\}$ is not collinear, the four points $\{O_1, O_2, O_3, O_4\}$ are
concyclic. -/
theorem angleBisector_quad_concyclic [Module.Oriented ℝ V (Fin 2)]
    {A B C D O₁ O₂ O₃ O₄ : P}
    (hAB : A ≠ B) (hBC : B ≠ C) (hCD : C ≠ D) (hDA : D ≠ A) (hAC : A ≠ C)
    (hO₁A : O₁ ≠ A) (hO₁B : O₁ ≠ B) (hO₁O₂ : O₁ ≠ O₂) (hO₁O₄ : O₁ ≠ O₄)
    (hO₃C : O₃ ≠ C) (hO₃D : O₃ ≠ D) (hO₃O₂ : O₃ ≠ O₂) (hO₃O₄ : O₃ ≠ O₄)
    (hO₂B : O₂ ≠ B) (hO₂C : O₂ ≠ C) (hO₄A : O₄ ≠ A) (hO₄D : O₄ ≠ D)
    (hO₁A_bis : IsAngleBisectorPoint D A B O₁) (hO₁B_bis : IsAngleBisectorPoint A B C O₁)
    (hO₂B_bis : IsAngleBisectorPoint A B C O₂) (hO₂C_bis : IsAngleBisectorPoint B C D O₂)
    (hO₃C_bis : IsAngleBisectorPoint B C D O₃) (hO₃D_bis : IsAngleBisectorPoint C D A O₃)
    (hO₄D_bis : IsAngleBisectorPoint C D A O₄) (hO₄A_bis : IsAngleBisectorPoint D A B O₄)
    (hn : ¬Collinear ℝ ({O₂, O₁, O₄} : Set P)) :
    Concyclic ({O₁, O₂, O₃, O₄} : Set P) := by
  rw [Set.insert_comm O₁ O₂]
  exact concyclic_of_two_zsmul_oangle_eq_of_not_collinear
    (angleBisector_quad_two_zsmul_oangle_eq hAB hBC hCD hDA hAC hO₁A hO₁B hO₁O₂ hO₁O₄
      hO₃C hO₃D hO₃O₂ hO₃O₄ hO₂B hO₂C hO₄A hO₄D
      hO₁A_bis hO₁B_bis hO₂B_bis hO₂C_bis hO₃C_bis hO₃D_bis hO₄D_bis hO₄A_bis) hn

/-- The four adjacent internal angle-bisector intersection points $O_1, O_2, O_3, O_4$ of the
axis-aligned rectangle $[0, a] \times [0, b]$ in `EuclideanSpace ℝ (Fin 2)`:
$O_1 = (a/2, a/2)$, $O_2 = (a - b/2, b/2)$, $O_3 = (a/2, b - a/2)$, and $O_4 = (b/2, b/2)$. -/
noncomputable def quadAngleBisectorIntersection (a b : ℝ) :
    Polygon (EuclideanSpace ℝ (Fin 2)) 4 :=
  ⟨![!₂[a / 2, a / 2], !₂[a - b / 2, b / 2], !₂[a / 2, b - a / 2], !₂[b / 2, b / 2]]⟩

/-- Definitional unfolding of `quadAngleBisectorIntersection`. -/
theorem quadAngleBisectorIntersection_def (a b : ℝ) :
    quadAngleBisectorIntersection a b =
      ⟨![!₂[a / 2, a / 2], !₂[a - b / 2, b / 2],
        !₂[a / 2, b - a / 2], !₂[b / 2, b / 2]]⟩ := by rfl

/-- In the undeformed square ($a = b$), all four angle-bisector intersections
`quadAngleBisectorIntersection a a i` coincide with the square center $(a/2, a/2)$. -/
theorem quadAngleBisectorIntersection_self (a : ℝ) (i : Fin 4) :
    quadAngleBisectorIntersection a a i = !₂[a / 2, a / 2] := by
  fin_cases i <;>
    · ext j
      fin_cases j <;>
        simp only [quadAngleBisectorIntersection_def, Fin.zero_eta, Fin.mk_one,
          Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, sub_half]

/-- For any rectangle dimensions $a, b \in \mathbb{R}$, the four angle-bisector intersections
`quadAngleBisectorIntersection a b` are cospherical, lying on the circle centered at $(a/2, b/2)$ of
radius $|a - b| / 2$. -/
theorem isCospherical_quadAngleBisectorIntersection (a b : ℝ) :
    (quadAngleBisectorIntersection a b).IsCospherical := by
  refine ⟨!₂[a / 2, b / 2], |a - b| / 2, ?_⟩
  rintro p ⟨i, rfl⟩
  have hsq : dist (quadAngleBisectorIntersection a b i) !₂[a / 2, b / 2] ^ 2 =
      (|a - b| / 2) ^ 2 := by
    rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, div_pow, sq_abs]
    fin_cases i <;>
      · simp only [quadAngleBisectorIntersection_def, Fin.zero_eta, Fin.mk_one,
          Fin.reduceFinMk, Fin.isValue, PiLp.sub_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val]
        ring
  exact (sq_eq_sq₀ dist_nonneg (by positivity)).mp hsq

/-- Non-rectangular, non-parallelogram isosceles trapezoid in `EuclideanSpace ℝ (Fin 2)` with
vertices $A = (0, 0), B = (10, 0), C = (7, 4), D = (3, 4)$, serving as a concrete non-vacuity
witness for `angleBisector_quad_concyclic`. -/
noncomputable def bisectorTrapezoid : Polygon (EuclideanSpace ℝ (Fin 2)) 4 :=
  ⟨![!₂[0, 0], !₂[10, 0], !₂[7, 4], !₂[3, 4]]⟩

/-- Definitional unfolding of `bisectorTrapezoid`. -/
theorem bisectorTrapezoid_def :
    bisectorTrapezoid = ⟨![!₂[0, 0], !₂[10, 0], !₂[7, 4], !₂[3, 4]]⟩ := by rfl

/-- Vertex `0` of `bisectorTrapezoid` is $(0, 0)$. -/
@[simp]
theorem bisectorTrapezoid_zero : bisectorTrapezoid 0 = !₂[0, 0] := by rfl

/-- Vertex `1` of `bisectorTrapezoid` is $(10, 0)$. -/
@[simp]
theorem bisectorTrapezoid_one : bisectorTrapezoid 1 = !₂[10, 0] := by rfl

/-- Vertex `2` of `bisectorTrapezoid` is $(7, 4)$. -/
@[simp]
theorem bisectorTrapezoid_two : bisectorTrapezoid 2 = !₂[7, 4] := by rfl

/-- Vertex `3` of `bisectorTrapezoid` is $(3, 4)$. -/
@[simp]
theorem bisectorTrapezoid_three : bisectorTrapezoid 3 = !₂[3, 4] := by rfl

/-- The four adjacent internal angle-bisector intersections
$O_1 = (5, 5/2), O_2 = (6, 2), O_3 = (5, 0), O_4 = (4, 2)$ of `bisectorTrapezoid`, lying on the
circle centered at $(5, 5/4)$ of radius $5/4$. -/
noncomputable def bisectorTrapezoidIntersections : Polygon (EuclideanSpace ℝ (Fin 2)) 4 :=
  ⟨![!₂[5, 5 / 2], !₂[6, 2], !₂[5, 0], !₂[4, 2]]⟩

/-- Definitional unfolding of `bisectorTrapezoidIntersections`. -/
theorem bisectorTrapezoidIntersections_def :
    bisectorTrapezoidIntersections =
      ⟨![!₂[5, 5 / 2], !₂[6, 2], !₂[5, 0], !₂[4, 2]]⟩ := by rfl

/-- Bisector intersection `0` ($O_1$) of `bisectorTrapezoid` is $(5, 5/2)$. -/
@[simp]
theorem bisectorTrapezoidIntersections_zero :
    bisectorTrapezoidIntersections 0 = !₂[5, 5 / 2] := by rfl

/-- Bisector intersection `1` ($O_2$) of `bisectorTrapezoid` is $(6, 2)$. -/
@[simp]
theorem bisectorTrapezoidIntersections_one :
    bisectorTrapezoidIntersections 1 = !₂[6, 2] := by rfl

/-- Bisector intersection `2` ($O_3$) of `bisectorTrapezoid` is $(5, 0)$. -/
@[simp]
theorem bisectorTrapezoidIntersections_two :
    bisectorTrapezoidIntersections 2 = !₂[5, 0] := by rfl

/-- Bisector intersection `3` ($O_4$) of `bisectorTrapezoid` is $(4, 2)$. -/
@[simp]
theorem bisectorTrapezoidIntersections_three :
    bisectorTrapezoidIntersections 3 = !₂[4, 2] := by rfl

/-- `bisectorTrapezoid` is not a parallelogram (and hence not a rectangle), since its base vector
$B -_{\mathrm{v}} A = (10, 0)$ differs from its top edge vector $C -_{\mathrm{v}} D = (4, 0)$. -/
theorem bisectorTrapezoid_not_parallelogram :
    bisectorTrapezoid 1 -ᵥ bisectorTrapezoid 0 ≠
      bisectorTrapezoid 2 -ᵥ bisectorTrapezoid 3 := by
  intro h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
  simp only [bisectorTrapezoid_zero, bisectorTrapezoid_one, bisectorTrapezoid_two,
    bisectorTrapezoid_three, vsub_eq_sub, PiLp.sub_apply, Matrix.cons_val_zero] at h0
  norm_num at h0

private lemma stdPlaneOrientation_kahler_apply (u v : EuclideanSpace ℝ (Fin 2)) :
    stdPlaneOrientation.kahler u v =
      ((u 0 * v 0 + u 1 * v 1 : ℝ) : ℂ) +
        ((u 0 * v 1 - u 1 * v 0 : ℝ) : ℂ) * Complex.I := by
  rw [Orientation.kahler_apply_apply, PiLp.inner_apply, Fin.sum_univ_two,
    stdPlaneOrientation_areaForm_apply]
  simp only [RCLike.inner_apply, conj_trivial, Complex.real_smul]
  push_cast
  ring

private lemma isAngleBisectorPoint_of_kahler_eq_mul [Module.Oriented ℝ V (Fin 2)]
    {X Y Z Q : P} {r : ℝ} (hr : 0 < r)
    (hk : (Module.Oriented.positiveOrientation (R := ℝ) (M := V) (ι := Fin 2)).kahler
        (X -ᵥ Y) (Q -ᵥ Y) =
      (r : ℂ) * (Module.Oriented.positiveOrientation (R := ℝ) (M := V) (ι := Fin 2)).kahler
        (Q -ᵥ Y) (Z -ᵥ Y)) :
    IsAngleBisectorPoint X Y Z Q := by
  rw [isAngleBisectorPoint_iff, oangle, oangle, Orientation.oangle, Orientation.oangle, hk,
    Complex.arg_real_mul _ hr]

private lemma euclideanPlane_ne_of_coord_zero {p q : EuclideanSpace ℝ (Fin 2)}
    (h : p 0 ≠ q 0) : p ≠ q :=
  fun hpq ↦ h (congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hpq)

/-- **Non-vacuity witness for `angleBisector_quad_concyclic`**: on the non-rectangular,
non-parallelogram isosceles trapezoid $A = (0, 0), B = (10, 0), C = (7, 4), D = (3, 4)$ in
`EuclideanSpace ℝ (Fin 2)` equipped with `stdPlaneOrientation`, all distinctness, internal
angle-bisector, and non-collinearity hypotheses of `angleBisector_quad_concyclic` hold jointly for
$O_1 = (5, 5/2), O_2 = (6, 2), O_3 = (5, 0), O_4 = (4, 2)$, and `angleBisector_quad_concyclic`
yields concyclicity of $\{O_1, O_2, O_3, O_4\}$. -/
theorem bisectorTrapezoid_angleBisector_concyclic :
    let _ : Module.Oriented ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 2) := ⟨stdPlaneOrientation⟩
    let A := bisectorTrapezoid 0
    let B := bisectorTrapezoid 1
    let C := bisectorTrapezoid 2
    let D := bisectorTrapezoid 3
    let O₁ := bisectorTrapezoidIntersections 0
    let O₂ := bisectorTrapezoidIntersections 1
    let O₃ := bisectorTrapezoidIntersections 2
    let O₄ := bisectorTrapezoidIntersections 3
    (A ≠ B ∧ B ≠ C ∧ C ≠ D ∧ D ≠ A ∧ A ≠ C) ∧
    (O₁ ≠ A ∧ O₁ ≠ B ∧ O₁ ≠ O₂ ∧ O₁ ≠ O₄ ∧
      O₃ ≠ C ∧ O₃ ≠ D ∧ O₃ ≠ O₂ ∧ O₃ ≠ O₄ ∧
      O₂ ≠ B ∧ O₂ ≠ C ∧ O₄ ≠ A ∧ O₄ ≠ D) ∧
    (IsAngleBisectorPoint D A B O₁ ∧ IsAngleBisectorPoint A B C O₁ ∧
      IsAngleBisectorPoint A B C O₂ ∧ IsAngleBisectorPoint B C D O₂ ∧
      IsAngleBisectorPoint B C D O₃ ∧ IsAngleBisectorPoint C D A O₃ ∧
      IsAngleBisectorPoint C D A O₄ ∧ IsAngleBisectorPoint D A B O₄) ∧
    ¬Collinear ℝ ({O₂, O₁, O₄} : Set (EuclideanSpace ℝ (Fin 2))) ∧
    Concyclic ({O₁, O₂, O₃, O₄} : Set (EuclideanSpace ℝ (Fin 2))) := by
  let _ : Module.Oriented ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 2) := ⟨stdPlaneOrientation⟩
  set A := bisectorTrapezoid 0
  set B := bisectorTrapezoid 1
  set C := bisectorTrapezoid 2
  set D := bisectorTrapezoid 3
  set O₁ := bisectorTrapezoidIntersections 0
  set O₂ := bisectorTrapezoidIntersections 1
  set O₃ := bisectorTrapezoidIntersections 2
  set O₄ := bisectorTrapezoidIntersections 3
  have hAB : A ≠ B := euclideanPlane_ne_of_coord_zero (by simp [A, B])
  have hBC : B ≠ C := euclideanPlane_ne_of_coord_zero (by simp [B, C])
  have hCD : C ≠ D := euclideanPlane_ne_of_coord_zero (by simp [C, D])
  have hDA : D ≠ A := euclideanPlane_ne_of_coord_zero (by simp [D, A])
  have hAC : A ≠ C := euclideanPlane_ne_of_coord_zero (by simp [A, C])
  have hO₁A : O₁ ≠ A := euclideanPlane_ne_of_coord_zero (by simp [O₁, A])
  have hO₁B : O₁ ≠ B := euclideanPlane_ne_of_coord_zero (by simp [O₁, B])
  have hO₁O₂ : O₁ ≠ O₂ := euclideanPlane_ne_of_coord_zero (by simp [O₁, O₂])
  have hO₁O₄ : O₁ ≠ O₄ := euclideanPlane_ne_of_coord_zero (by simp [O₁, O₄])
  have hO₃C : O₃ ≠ C := euclideanPlane_ne_of_coord_zero (by simp [O₃, C])
  have hO₃D : O₃ ≠ D := euclideanPlane_ne_of_coord_zero (by simp [O₃, D])
  have hO₃O₂ : O₃ ≠ O₂ := euclideanPlane_ne_of_coord_zero (by simp [O₃, O₂])
  have hO₃O₄ : O₃ ≠ O₄ := euclideanPlane_ne_of_coord_zero (by simp [O₃, O₄])
  have hO₂B : O₂ ≠ B := euclideanPlane_ne_of_coord_zero (by simp [O₂, B])
  have hO₂C : O₂ ≠ C := euclideanPlane_ne_of_coord_zero (by simp [O₂, C])
  have hO₄A : O₄ ≠ A := euclideanPlane_ne_of_coord_zero (by simp [O₄, A])
  have hO₄D : O₄ ≠ D := euclideanPlane_ne_of_coord_zero (by simp [O₄, D])
  have hO₁A_bis : IsAngleBisectorPoint D A B O₁ := by
    apply isAngleBisectorPoint_of_kahler_eq_mul (r := 1 / 2) (by norm_num)
    change stdPlaneOrientation.kahler (D -ᵥ A) (O₁ -ᵥ A) =
      ((1 / 2 : ℝ) : ℂ) * stdPlaneOrientation.kahler (O₁ -ᵥ A) (B -ᵥ A)
    rw [stdPlaneOrientation_kahler_apply, stdPlaneOrientation_kahler_apply]
    apply Complex.ext <;> simp [A, B, D, O₁, vsub_eq_sub] <;> norm_num
  have hO₁B_bis : IsAngleBisectorPoint A B C O₁ := by
    apply isAngleBisectorPoint_of_kahler_eq_mul (r := 2) (by norm_num)
    change stdPlaneOrientation.kahler (A -ᵥ B) (O₁ -ᵥ B) =
      ((2 : ℝ) : ℂ) * stdPlaneOrientation.kahler (O₁ -ᵥ B) (C -ᵥ B)
    rw [stdPlaneOrientation_kahler_apply, stdPlaneOrientation_kahler_apply]
    apply Complex.ext <;> simp [A, B, C, O₁, vsub_eq_sub] <;> norm_num
  have hO₂B_bis : IsAngleBisectorPoint A B C O₂ := by
    apply isAngleBisectorPoint_of_kahler_eq_mul (r := 2) (by norm_num)
    change stdPlaneOrientation.kahler (A -ᵥ B) (O₂ -ᵥ B) =
      ((2 : ℝ) : ℂ) * stdPlaneOrientation.kahler (O₂ -ᵥ B) (C -ᵥ B)
    rw [stdPlaneOrientation_kahler_apply, stdPlaneOrientation_kahler_apply]
    apply Complex.ext <;> simp [A, B, C, O₂, vsub_eq_sub] <;> norm_num
  have hO₂C_bis : IsAngleBisectorPoint B C D O₂ := by
    apply isAngleBisectorPoint_of_kahler_eq_mul (r := 5 / 4) (by norm_num)
    change stdPlaneOrientation.kahler (B -ᵥ C) (O₂ -ᵥ C) =
      ((5 / 4 : ℝ) : ℂ) * stdPlaneOrientation.kahler (O₂ -ᵥ C) (D -ᵥ C)
    rw [stdPlaneOrientation_kahler_apply, stdPlaneOrientation_kahler_apply]
    apply Complex.ext <;> simp [B, C, D, O₂, vsub_eq_sub] <;> norm_num
  have hO₃C_bis : IsAngleBisectorPoint B C D O₃ := by
    apply isAngleBisectorPoint_of_kahler_eq_mul (r := 5 / 4) (by norm_num)
    change stdPlaneOrientation.kahler (B -ᵥ C) (O₃ -ᵥ C) =
      ((5 / 4 : ℝ) : ℂ) * stdPlaneOrientation.kahler (O₃ -ᵥ C) (D -ᵥ C)
    rw [stdPlaneOrientation_kahler_apply, stdPlaneOrientation_kahler_apply]
    apply Complex.ext <;> simp [B, C, D, O₃, vsub_eq_sub] <;> norm_num
  have hO₃D_bis : IsAngleBisectorPoint C D A O₃ := by
    apply isAngleBisectorPoint_of_kahler_eq_mul (r := 4 / 5) (by norm_num)
    change stdPlaneOrientation.kahler (C -ᵥ D) (O₃ -ᵥ D) =
      ((4 / 5 : ℝ) : ℂ) * stdPlaneOrientation.kahler (O₃ -ᵥ D) (A -ᵥ D)
    rw [stdPlaneOrientation_kahler_apply, stdPlaneOrientation_kahler_apply]
    apply Complex.ext <;> simp [A, C, D, O₃, vsub_eq_sub] <;> norm_num
  have hO₄D_bis : IsAngleBisectorPoint C D A O₄ := by
    apply isAngleBisectorPoint_of_kahler_eq_mul (r := 4 / 5) (by norm_num)
    change stdPlaneOrientation.kahler (C -ᵥ D) (O₄ -ᵥ D) =
      ((4 / 5 : ℝ) : ℂ) * stdPlaneOrientation.kahler (O₄ -ᵥ D) (A -ᵥ D)
    rw [stdPlaneOrientation_kahler_apply, stdPlaneOrientation_kahler_apply]
    apply Complex.ext <;> simp [A, C, D, O₄, vsub_eq_sub] <;> norm_num
  have hO₄A_bis : IsAngleBisectorPoint D A B O₄ := by
    apply isAngleBisectorPoint_of_kahler_eq_mul (r := 1 / 2) (by norm_num)
    change stdPlaneOrientation.kahler (D -ᵥ A) (O₄ -ᵥ A) =
      ((1 / 2 : ℝ) : ℂ) * stdPlaneOrientation.kahler (O₄ -ᵥ A) (B -ᵥ A)
    rw [stdPlaneOrientation_kahler_apply, stdPlaneOrientation_kahler_apply]
    apply Complex.ext <;> simp [A, B, D, O₄, vsub_eq_sub] <;> norm_num
  have hn : ¬Collinear ℝ ({O₂, O₁, O₄} : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [← affineIndependent_iff_not_collinear_set,
      ← stdPlaneOrientation.areaForm_ne_zero_iff_affineIndependent,
      stdPlaneOrientation_areaForm_apply]
    simp only [O₁, O₂, O₄, bisectorTrapezoidIntersections_zero, bisectorTrapezoidIntersections_one,
      bisectorTrapezoidIntersections_three, vsub_eq_sub, PiLp.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    norm_num
  have hconc : Concyclic ({O₁, O₂, O₃, O₄} : Set (EuclideanSpace ℝ (Fin 2))) :=
    angleBisector_quad_concyclic hAB hBC hCD hDA hAC hO₁A hO₁B hO₁O₂ hO₁O₄
      hO₃C hO₃D hO₃O₂ hO₃O₄ hO₂B hO₂C hO₄A hO₄D
      hO₁A_bis hO₁B_bis hO₂B_bis hO₂C_bis hO₃C_bis hO₃D_bis hO₄D_bis hO₄A_bis hn
  exact ⟨⟨hAB, hBC, hCD, hDA, hAC⟩,
    ⟨hO₁A, hO₁B, hO₁O₂, hO₁O₄, hO₃C, hO₃D, hO₃O₂, hO₃O₄, hO₂B, hO₂C, hO₄A, hO₄D⟩,
    ⟨hO₁A_bis, hO₁B_bis, hO₂B_bis, hO₂C_bis, hO₃C_bis, hO₃D_bis, hO₄D_bis, hO₄A_bis⟩,
    hn, hconc⟩

/-- The four angle-bisector intersections `bisectorTrapezoidIntersections` of `bisectorTrapezoid`
lie explicitly on the circle centered at $(5, 5/4)$ of radius $5/4$. -/
theorem isCospherical_bisectorTrapezoidIntersections :
    bisectorTrapezoidIntersections.IsCospherical := by
  refine ⟨!₂[5, 5 / 4], 5 / 4, ?_⟩
  rintro p ⟨i, rfl⟩
  have hsq : dist (bisectorTrapezoidIntersections i) !₂[5, 5 / 4] ^ 2 = (5 / 4 : ℝ) ^ 2 := by
    rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    fin_cases i <;>
      · simp only [bisectorTrapezoidIntersections_def, Fin.zero_eta, Fin.mk_one,
          Fin.reduceFinMk, Fin.isValue, PiLp.sub_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val]
        norm_num
  exact (sq_eq_sq₀ dist_nonneg (by positivity)).mp hsq

end Papers.arxiv_1908_05084
