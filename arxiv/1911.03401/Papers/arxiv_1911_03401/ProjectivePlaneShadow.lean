module

public import Mathlib.LinearAlgebra.Projectivization.Constructions
public import Papers.arxiv_1911_03401.CosetGeometry
public import PaperLib.Combinatorics.PlanarIncidence.BeckExt

/-!
# Projective Line Geometry, Affine Chart Dictionary, and Line Shadows

Develops projective line incidence, cross-product line spans and intersections, contragredient
projective transformations, the affine-to-projective plane dictionary between `F × F` and
`ℙ F (Fin 3 → F)`, affine line shadows `lineShadow`, and Cartesian-product shadow lower bounds
(`2 ≤ card`) together with coordinate-swap reflection symmetry.

## Main declarations

All declarations live in `namespace Papers.arxiv_1911_03401`:

- **Projective lines, intersections, and shadows**:
  - `projLineSet`, `mem_projLineSet_iff`, `exists_mem_projLineSet_ne`.
  - `projLineThrough`, `projLineInter`, `projLineThrough_mk`, `projLineThrough_comm`,
    `orthogonal_left_projLineThrough`, `orthogonal_right_projLineThrough`,
    `eq_projLineThrough_of_orthogonal`, `projLineInter_comm`, `orthogonal_projLineInter_left`,
    `orthogonal_projLineInter_right`, `eq_projLineInter_of_orthogonal`.
  - `spannedProjLines`, `projShadow`: spanned projective lines and projective shadow `L(P) ∩ l`
    (`mem_spannedProjLines_iff`, `mem_projShadow_iff`, `projLineInter_mem_projShadow`).
- **Projective transformations and affine-plane dictionary**:
  - `projEquiv`, `dualLinearEquiv`, `orthogonal_projEquiv_dualLinearEquiv_iff`,
    `projEquiv_projLineInter`, `dualLinearEquiv_projLineThrough`,
    `spannedProjLines_map_projEquiv`, `projShadow_map_projEquiv`, `card_projShadow_map_projEquiv`,
    `ncard_orthogonal_map_projEquiv`.
  - `yAxisProjLine`, `infProjLine`, `yAxisProjLine_ne_infProjLine`,
    `projLineInter_yAxisProjLine_infProjLine`, `exists_linearEquiv_map_lines_eq`.
  - `affinePlaneToProj`, `affineLineToProj`: standard affine chart embedding of points and
    `1`-dimensional affine lines of `F × F` into `ℙ F (Fin 3 → F)` (`affineLineToProj_def`,
    `affineLineToProj_verticalLine`, `affineLineToProj_nonVerticalLine`,
    `affineLineToProj_ne_infProjLine`, `affineLineToProj_injOn`,
    `exists_affineLineToProj_eq_of_ne_inf`, `orthogonal_affinePlaneToProj_affineLineToProj_iff`,
    `orthogonal_projLineInter_yAxis_inf_affineLineToProj_iff`,
    `projLineThrough_affinePlaneToProj`).
- **Affine line shadows and reflection symmetry**:
  - `lineShadow`, `lineShadow_def`, `mem_lineShadow_iff`, `lineShadow_empty`,
    `lineShadow_singleton`, `lineShadow_mono`.
  - `card_lineShadow_le_card_projShadow`, `card_projShadow_le_card_lineShadow_add_one`,
    `two_le_card_lineShadow_cartesian`.
  - `swapAffineEquiv`, `map_swapAffineEquiv_eq_self_iff`.

## Source correspondence

- Supports Section 2 (lines 170–200) and Section 3 (lines 401–440) of Giorgis Petridis,
  Oliver Roche-Newton, Misha Rudnev, and Audie Warren, *An Energy Bound in the Affine Group*
  (`main.tex`), providing the projective-affine shadow machinery
  used in `Papers/arxiv_1911_03401/LineShadows.lean`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1911_03401

open scoped LinearAlgebra.Projectivization Matrix Affine

/-! ### 1. Projective Lines, Spanned Lines, Intersections, and Shadows on `ℙ F (Fin 3 → F)` -/

section ProjectiveSection

open Projectivization

section ProjectivePlane

variable {F : Type*} [Field F]

/-- The set of projective points lying on the projective line represented in dual homogeneous
coordinates by `l : ℙ F (Fin 3 → F)`. -/
def projLineSet (l : ℙ F (Fin 3 → F)) : Set (ℙ F (Fin 3 → F)) :=
  {p | p.orthogonal l}

/-- Definitional expansion of `projLineSet`. -/
theorem projLineSet_def (l : ℙ F (Fin 3 → F)) :
    projLineSet l = {p | p.orthogonal l} := by rfl

@[simp, grind =]
theorem mem_projLineSet_iff (l p : ℙ F (Fin 3 → F)) :
    p ∈ projLineSet l ↔ p.orthogonal l := by rfl

private noncomputable def dotProductLinear (w : Fin 3 → F) : (Fin 3 → F) →ₗ[F] F where
  toFun v := v ⬝ᵥ w
  map_add' _ _ := add_dotProduct _ _ _
  map_smul' _ _ := smul_dotProduct _ _ _

/-- Every projective line in `ℙ F (Fin 3 → F)` contains a point distinct from `p`. -/
theorem exists_mem_projLineSet_ne (l p : ℙ F (Fin 3 → F)) :
    ∃ q : ℙ F (Fin 3 → F), q ∈ projLineSet l ∧ q ≠ p := by
  let φ : (Fin 3 → F) →ₗ[F] F := dotProductLinear l.rep
  obtain ⟨i, hi⟩ := Function.ne_iff.mp l.rep_ne_zero
  have htop : LinearMap.range φ = ⊤ := by
    refine LinearMap.range_eq_top.mpr fun r ↦ ⟨(r * (l.rep i)⁻¹) • Pi.single i 1, ?_⟩
    change ((r * (l.rep i)⁻¹) • (Pi.single i 1 : Fin 3 → F)) ⬝ᵥ l.rep = r
    rw [smul_dotProduct, dotProduct_comm, dotProduct_single, mul_one, smul_eq_mul, mul_assoc,
      inv_mul_cancel₀ hi, mul_one]
  have hrk := LinearMap.finrank_range_add_finrank_ker φ
  rw [htop, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at hrk
  have hker_dim : Module.finrank F (LinearMap.ker φ) = 2 := by omega
  have hnot_le : ¬ LinearMap.ker φ ≤ p.submodule := by
    intro hle
    have hmono := Submodule.finrank_mono hle
    rw [hker_dim, p.finrank_submodule] at hmono
    omega
  obtain ⟨w, hw_ker, hw_not⟩ := IsConcreteLE.not_le_iff_exists.mp hnot_le
  have hw0 : w ≠ 0 := fun h0 ↦ hw_not (h0 ▸ p.submodule.zero_mem)
  refine ⟨mk F w hw0, ?_, ?_⟩
  · rw [mem_projLineSet_iff, ← l.mk_rep, orthogonal_mk hw0 l.rep_ne_zero]; exact hw_ker
  · intro heq
    rw [← p.mk_rep, mk_eq_mk_iff' F w p.rep hw0 p.rep_ne_zero, ← Submodule.mem_span_singleton,
      ← submodule_eq] at heq
    exact hw_not heq

/-- The dual coordinates of the unique projective line passing through two distinct points `p ≠ q`
in `ℙ F (Fin 3 → F)`. -/
noncomputable def projLineThrough {p q : ℙ F (Fin 3 → F)} (hpq : p ≠ q) : ℙ F (Fin 3 → F) :=
  mk F (p.rep ⨯₃ q.rep)
    (mt (mk_eq_mk_iff_crossProduct_eq_zero p.rep_ne_zero q.rep_ne_zero).mpr
      (by simpa only [mk_rep] using hpq))

/-- Definitional expansion of `projLineThrough`. -/
theorem projLineThrough_def {p q : ℙ F (Fin 3 → F)} (hpq : p ≠ q) :
    projLineThrough hpq = mk F (p.rep ⨯₃ q.rep)
      (mt (mk_eq_mk_iff_crossProduct_eq_zero p.rep_ne_zero q.rep_ne_zero).mpr
        (by simpa only [mk_rep] using hpq)) := by rfl

private lemma projLineThrough_eq_cross [DecidableEq F] {p q : ℙ F (Fin 3 → F)} (hpq : p ≠ q) :
    projLineThrough hpq = cross p q := by
  conv_rhs => rw [← p.mk_rep, ← q.mk_rep]
  rw [cross_mk_of_ne p.rep_ne_zero q.rep_ne_zero (by simpa only [mk_rep] using hpq)]
  rfl

/-- Homogeneous-coordinate evaluation of `projLineThrough`. -/
theorem projLineThrough_mk {v w : Fin 3 → F} (hv : v ≠ 0) (hw : w ≠ 0)
    (h : mk F v hv ≠ mk F w hw) :
    projLineThrough h =
      mk F (v ⨯₃ w) (mt (mk_eq_mk_iff_crossProduct_eq_zero hv hw).mpr h) := by
  classical rw [projLineThrough_eq_cross, cross_mk_of_ne hv hw h]

/-- Symmetry of `projLineThrough` in its two points. -/
theorem projLineThrough_comm {p q : ℙ F (Fin 3 → F)} (hpq : p ≠ q) :
    projLineThrough hpq = projLineThrough hpq.symm := by
  classical rw [projLineThrough_eq_cross, projLineThrough_eq_cross, cross_comm]

/-- The first point `p` lies on `projLineThrough hpq`. -/
theorem orthogonal_left_projLineThrough {p q : ℙ F (Fin 3 → F)} (hpq : p ≠ q) :
    p.orthogonal (projLineThrough hpq) := by
  classical rw [projLineThrough_eq_cross]; exact orthogonal_cross_left hpq

/-- The second point `q` lies on `projLineThrough hpq`. -/
theorem orthogonal_right_projLineThrough {p q : ℙ F (Fin 3 → F)} (hpq : p ≠ q) :
    q.orthogonal (projLineThrough hpq) := by
  classical rw [projLineThrough_eq_cross]; exact orthogonal_cross_right hpq

/-- Uniqueness of the projective line passing through two distinct points `p ≠ q` in
`ℙ F (Fin 3 → F)`. -/
theorem eq_projLineThrough_of_orthogonal {p q l : ℙ F (Fin 3 → F)} (hpq : p ≠ q)
    (hp : p.orthogonal l) (hq : q.orthogonal l) : l = projLineThrough hpq := by
  have hp' : p.rep ⬝ᵥ l.rep = 0 := by
    rw [← orthogonal_mk p.rep_ne_zero l.rep_ne_zero, mk_rep, mk_rep]; exact hp
  have hq' : q.rep ⬝ᵥ l.rep = 0 := by
    rw [← orthogonal_mk q.rep_ne_zero l.rep_ne_zero, mk_rep, mk_rep]; exact hq
  have hcross : (p.rep ⨯₃ q.rep) ⨯₃ l.rep = 0 := by
    rw [cross_cross_eq_smul_sub_smul, hp', hq', zero_smul, zero_smul, sub_zero]
  rw [← l.mk_rep, projLineThrough_def, eq_comm, mk_eq_mk_iff_crossProduct_eq_zero]
  exact hcross

/-- The unique intersection point of two distinct projective lines `ℓ₁ ≠ ℓ₂` in
`ℙ F (Fin 3 → F)`. -/
noncomputable def projLineInter {ℓ₁ ℓ₂ : ℙ F (Fin 3 → F)} (hne : ℓ₁ ≠ ℓ₂) : ℙ F (Fin 3 → F) :=
  projLineThrough hne

/-- Definitional expansion of `projLineInter`. -/
theorem projLineInter_def {ℓ₁ ℓ₂ : ℙ F (Fin 3 → F)} (hne : ℓ₁ ≠ ℓ₂) :
    projLineInter hne = projLineThrough hne := by rfl

/-- Symmetry of `projLineInter` in its two lines. -/
theorem projLineInter_comm {ℓ₁ ℓ₂ : ℙ F (Fin 3 → F)} (hne : ℓ₁ ≠ ℓ₂) :
    projLineInter hne = projLineInter hne.symm :=
  projLineThrough_comm hne

/-- The intersection point `projLineInter hne` lies on the first line `ℓ₁`. -/
theorem orthogonal_projLineInter_left {ℓ₁ ℓ₂ : ℙ F (Fin 3 → F)} (hne : ℓ₁ ≠ ℓ₂) :
    (projLineInter hne).orthogonal ℓ₁ :=
  orthogonal_comm.mp (orthogonal_left_projLineThrough hne)

/-- The intersection point `projLineInter hne` lies on the second line `ℓ₂`. -/
theorem orthogonal_projLineInter_right {ℓ₁ ℓ₂ : ℙ F (Fin 3 → F)} (hne : ℓ₁ ≠ ℓ₂) :
    (projLineInter hne).orthogonal ℓ₂ :=
  orthogonal_comm.mp (orthogonal_right_projLineThrough hne)

/-- Uniqueness of the intersection point of two distinct projective lines `ℓ₁ ≠ ℓ₂`. -/
theorem eq_projLineInter_of_orthogonal {ℓ₁ ℓ₂ p : ℙ F (Fin 3 → F)} (hne : ℓ₁ ≠ ℓ₂)
    (h₁ : p.orthogonal ℓ₁) (h₂ : p.orthogonal ℓ₂) : p = projLineInter hne :=
  eq_projLineThrough_of_orthogonal hne (orthogonal_comm.mpr h₁) (orthogonal_comm.mpr h₂)

/-- The finite set of projective lines spanned by pairs of distinct points of `P`. -/
noncomputable def spannedProjLines (P : Finset (ℙ F (Fin 3 → F))) :
    Finset (ℙ F (Fin 3 → F)) := by
  classical exact P.offDiag.image fun pq ↦ cross pq.1 pq.2

/-- Definitional expansion of `spannedProjLines`. -/
theorem spannedProjLines_def [DecidableEq F] [DecidableEq (ℙ F (Fin 3 → F))]
    (P : Finset (ℙ F (Fin 3 → F))) :
    spannedProjLines P = P.offDiag.image fun pq ↦ cross pq.1 pq.2 := by
  unfold spannedProjLines; ext ℓ; simp only [Finset.mem_image]
  exact ⟨fun ⟨pq, hpq, h⟩ ↦ ⟨pq, hpq, by convert h⟩,
    fun ⟨pq, hpq, h⟩ ↦ ⟨pq, hpq, by convert h⟩⟩

@[simp, grind =]
theorem mem_spannedProjLines_iff {P : Finset (ℙ F (Fin 3 → F))} {ℓ : ℙ F (Fin 3 → F)} :
    ℓ ∈ spannedProjLines P ↔
      ∃ p ∈ P, ∃ q ∈ P, ∃ hpq : p ≠ q, projLineThrough hpq = ℓ := by
  classical
  rw [spannedProjLines_def, Finset.mem_image]
  constructor
  · rintro ⟨⟨p, q⟩, hpq, rfl⟩
    obtain ⟨hp, hq, hne⟩ := Finset.mem_offDiag.mp hpq
    exact ⟨p, hp, q, hq, hne, projLineThrough_eq_cross hne⟩
  · rintro ⟨p, hp, q, hq, hne, rfl⟩
    exact ⟨(p, q), Finset.mem_offDiag.mpr ⟨hp, hq, hne⟩, (projLineThrough_eq_cross hne).symm⟩

@[simp, grind =]
theorem spannedProjLines_empty : spannedProjLines (∅ : Finset (ℙ F (Fin 3 → F))) = ∅ := by
  ext ℓ; simp

@[simp, grind =]
theorem spannedProjLines_singleton (p : ℙ F (Fin 3 → F)) :
    spannedProjLines ({p} : Finset (ℙ F (Fin 3 → F))) = ∅ := by
  ext ℓ; simp

/-- Monotonicity of `spannedProjLines` under point-set inclusion. -/
theorem spannedProjLines_mono {P₁ P₂ : Finset (ℙ F (Fin 3 → F))} (h : P₁ ⊆ P₂) :
    spannedProjLines P₁ ⊆ spannedProjLines P₂ := fun _ hℓ ↦ by
  obtain ⟨p, hp, q, hq, hpq, rfl⟩ := mem_spannedProjLines_iff.mp hℓ
  exact mem_spannedProjLines_iff.mpr ⟨p, h hp, q, h hq, hpq, rfl⟩

/-- Any two distinct points in `P` span a line in `spannedProjLines P`. -/
theorem projLineThrough_mem_spannedProjLines {P : Finset (ℙ F (Fin 3 → F))}
    {p q : ℙ F (Fin 3 → F)} (hp : p ∈ P) (hq : q ∈ P) (hpq : p ≠ q) :
    projLineThrough hpq ∈ spannedProjLines P :=
  mem_spannedProjLines_iff.mpr ⟨p, hp, q, hq, hpq, rfl⟩

/-- The shadow `L(P) ∩ l` of a finite point set `P ⊆ ℙ F (Fin 3 → F)` on a projective line `l`:
the finite set of points on `l` where `l` meets lines in `spannedProjLines P` distinct from `l`. -/
noncomputable def projShadow (P : Finset (ℙ F (Fin 3 → F))) (l : ℙ F (Fin 3 → F)) :
    Finset (ℙ F (Fin 3 → F)) := by
  classical exact ((spannedProjLines P).filter (· ≠ l)).image fun ℓ ↦ cross ℓ l

/-- Definitional expansion of `projShadow`. -/
theorem projShadow_def [DecidableEq F] [DecidableEq (ℙ F (Fin 3 → F))]
    (P : Finset (ℙ F (Fin 3 → F))) (l : ℙ F (Fin 3 → F)) :
    projShadow P l = ((spannedProjLines P).filter (· ≠ l)).image fun ℓ ↦ cross ℓ l := by
  unfold projShadow; ext x; simp only [Finset.mem_image, Finset.mem_filter]
  exact ⟨fun ⟨ℓ, hℓ, h⟩ ↦ ⟨ℓ, hℓ, by convert h⟩,
    fun ⟨ℓ, hℓ, h⟩ ↦ ⟨ℓ, hℓ, by convert h⟩⟩

@[simp, grind =]
theorem mem_projShadow_iff {P : Finset (ℙ F (Fin 3 → F))} {l x : ℙ F (Fin 3 → F)} :
    x ∈ projShadow P l ↔
      x.orthogonal l ∧ ∃ ℓ ∈ spannedProjLines P, ℓ ≠ l ∧ x.orthogonal ℓ := by
  classical
  rw [projShadow_def, Finset.mem_image]
  constructor
  · rintro ⟨ℓ, hℓ, rfl⟩
    rw [Finset.mem_filter] at hℓ
    exact ⟨cross_orthogonal_right hℓ.2, ℓ, hℓ.1, hℓ.2, cross_orthogonal_left hℓ.2⟩
  · rintro ⟨hxl, ℓ, hℓ, hne, hxℓ⟩
    refine ⟨ℓ, Finset.mem_filter.mpr ⟨hℓ, hne⟩, ?_⟩
    rw [← projLineThrough_eq_cross hne, ← projLineInter_def]
    exact (eq_projLineInter_of_orthogonal hne hxℓ hxl).symm

@[simp, grind =]
theorem projShadow_empty (l : ℙ F (Fin 3 → F)) :
    projShadow (∅ : Finset (ℙ F (Fin 3 → F))) l = ∅ := by
  ext x; simp

@[simp, grind =]
theorem projShadow_singleton (p l : ℙ F (Fin 3 → F)) :
    projShadow ({p} : Finset (ℙ F (Fin 3 → F))) l = ∅ := by
  ext x; simp

/-- Monotonicity of `projShadow` in the point set `P`. -/
theorem projShadow_mono {P₁ P₂ : Finset (ℙ F (Fin 3 → F))} (h : P₁ ⊆ P₂)
    (l : ℙ F (Fin 3 → F)) : projShadow P₁ l ⊆ projShadow P₂ l := fun _ hx ↦ by
  rw [mem_projShadow_iff] at hx ⊢
  obtain ⟨hxl, ℓ, hℓ, hne, hxℓ⟩ := hx
  exact ⟨hxl, ℓ, spannedProjLines_mono h hℓ, hne, hxℓ⟩

/-- The intersection point of a spanned line `ℓ ≠ l` with `l` belongs to `projShadow P l`. -/
theorem projLineInter_mem_projShadow {P : Finset (ℙ F (Fin 3 → F))} {l ℓ : ℙ F (Fin 3 → F)}
    (hℓ : ℓ ∈ spannedProjLines P) (hne : ℓ ≠ l) :
    projLineInter hne ∈ projShadow P l :=
  mem_projShadow_iff.mpr
    ⟨orthogonal_projLineInter_right hne, ℓ, hℓ, hne, orthogonal_projLineInter_left hne⟩

end ProjectivePlane

/-! ### 2. Projective Transformations and the Affine Plane Dictionary -/

section ProjectiveTransport

variable {F : Type*} [Field F]

/-- Projective automorphism of `ℙ F V` induced by a linear equivalence `T : V ≃ₗ[F] V`. -/
def projEquiv {V : Type*} [AddCommGroup V] [Module F V] (T : V ≃ₗ[F] V) : ℙ F V ≃ ℙ F V where
  toFun := map T.toLinearMap T.injective
  invFun := map T.symm.toLinearMap T.symm.injective
  left_inv x := by
    have h := congrFun (map_comp T.toLinearMap T.injective T.symm.toLinearMap T.symm.injective) x
    simpa [T.symm_comp] using h.symm
  right_inv x := by
    have h := congrFun (map_comp T.symm.toLinearMap T.symm.injective T.toLinearMap T.injective) x
    simpa [T.comp_symm] using h.symm

/-- Definitional expansion of `projEquiv`. -/
theorem projEquiv_def {V : Type*} [AddCommGroup V] [Module F V] (T : V ≃ₗ[F] V) :
    (projEquiv T : ℙ F V → ℙ F V) = map T.toLinearMap T.injective := by rfl

@[simp, grind =]
theorem projEquiv_apply {V : Type*} [AddCommGroup V] [Module F V] (T : V ≃ₗ[F] V)
    (v : V) (hv : v ≠ 0) :
    projEquiv T (mk F v hv) = mk F (T v) (map_zero T.toLinearMap ▸ T.injective.ne hv) := by rfl

@[simp, grind =]
theorem projEquiv_symm {V : Type*} [AddCommGroup V] [Module F V] (T : V ≃ₗ[F] V) :
    (projEquiv T).symm = projEquiv T.symm := by rfl

/-- Adjoint identity for the coordinate-wise transpose pairing on `Fin 3 → F`. -/
theorem dotProduct_transpose_fn (L : (Fin 3 → F) →ₗ[F] (Fin 3 → F))
    (v w : Fin 3 → F) : (v ⬝ᵥ fun j ↦ L (Pi.single j 1) ⬝ᵥ w) = L v ⬝ᵥ w := by
  have hv : v = ∑ j : Fin 3, v j • (Pi.single j 1 : Fin 3 → F) := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  calc (v ⬝ᵥ fun j ↦ L (Pi.single j 1) ⬝ᵥ w)
      = ∑ j : Fin 3, v j * (L (Pi.single j 1) ⬝ᵥ w) := rfl
    _ = (∑ j : Fin 3, v j • L (Pi.single j 1)) ⬝ᵥ w := by
        simp [sum_dotProduct, smul_dotProduct, smul_eq_mul]
    _ = L (∑ j : Fin 3, v j • (Pi.single j 1 : Fin 3 → F)) ⬝ᵥ w := by
        rw [map_sum]; simp [map_smul]
    _ = L v ⬝ᵥ w := by rw [← hv]

/-- Contragredient (inverse-transpose) linear equivalence on `Fin 3 → F` preserving the dot-product
orthogonality pairing with `T`. -/
def dualLinearEquiv (T : (Fin 3 → F) ≃ₗ[F] (Fin 3 → F)) :
    (Fin 3 → F) ≃ₗ[F] (Fin 3 → F) where
  toFun w j := T.symm.toLinearMap (Pi.single j 1) ⬝ᵥ w
  invFun w j := T.toLinearMap (Pi.single j 1) ⬝ᵥ w
  left_inv w := by
    ext j
    have h := dotProduct_transpose_fn T.toLinearMap (Pi.single j 1)
      (fun k ↦ T.symm.toLinearMap (Pi.single k 1) ⬝ᵥ w)
    rw [dotProduct_transpose_fn T.symm.toLinearMap] at h
    simpa [dotProduct_comm, dotProduct_single] using h
  right_inv w := by
    ext j
    have h := dotProduct_transpose_fn T.symm.toLinearMap (Pi.single j 1)
      (fun k ↦ T.toLinearMap (Pi.single k 1) ⬝ᵥ w)
    rw [dotProduct_transpose_fn T.toLinearMap] at h
    simpa [dotProduct_comm, dotProduct_single] using h
  map_add' w₁ w₂ := by ext j; exact dotProduct_add _ w₁ w₂
  map_smul' c w := by ext j; exact dotProduct_smul c _ w

/-- Definitional expansion of `dualLinearEquiv`. -/
theorem dualLinearEquiv_def (T : (Fin 3 → F) ≃ₗ[F] (Fin 3 → F)) (v w : Fin 3 → F) :
    v ⬝ᵥ dualLinearEquiv T w = T.symm v ⬝ᵥ w :=
  dotProduct_transpose_fn T.symm.toLinearMap v w

/-- Projective transformations preserve orthogonality via `dualLinearEquiv`. -/
@[simp, grind =]
theorem orthogonal_projEquiv_dualLinearEquiv_iff (T : (Fin 3 → F) ≃ₗ[F] (Fin 3 → F))
    (p l : ℙ F (Fin 3 → F)) :
    (projEquiv T p).orthogonal (projEquiv (dualLinearEquiv T) l) ↔ p.orthogonal l := by
  induction p using ind with | h v hv =>
  induction l using ind with | h w hw =>
  rw [projEquiv_apply, projEquiv_apply, orthogonal_mk, orthogonal_mk, dualLinearEquiv_def,
    T.symm_apply_apply]

/-- Projective transformations preserve `projLineInter`. -/
theorem projEquiv_projLineInter (T : (Fin 3 → F) ≃ₗ[F] (Fin 3 → F))
    {ℓ₁ ℓ₂ : ℙ F (Fin 3 → F)} (hl : ℓ₁ ≠ ℓ₂) :
    projEquiv T (projLineInter hl) =
      projLineInter ((projEquiv (dualLinearEquiv T)).injective.ne hl) :=
  eq_projLineInter_of_orthogonal ((projEquiv (dualLinearEquiv T)).injective.ne hl)
    ((orthogonal_projEquiv_dualLinearEquiv_iff T _ _).mpr (orthogonal_projLineInter_left hl))
    ((orthogonal_projEquiv_dualLinearEquiv_iff T _ _).mpr (orthogonal_projLineInter_right hl))

/-- Projective transformations transport `projLineThrough` via `dualLinearEquiv`. -/
theorem dualLinearEquiv_projLineThrough (T : (Fin 3 → F) ≃ₗ[F] (Fin 3 → F))
    {p q : ℙ F (Fin 3 → F)} (hpq : p ≠ q) :
    projEquiv (dualLinearEquiv T) (projLineThrough hpq) =
      projLineThrough ((projEquiv T).injective.ne hpq) :=
  eq_projLineThrough_of_orthogonal ((projEquiv T).injective.ne hpq)
    ((orthogonal_projEquiv_dualLinearEquiv_iff T _ _).mpr (orthogonal_left_projLineThrough hpq))
    ((orthogonal_projEquiv_dualLinearEquiv_iff T _ _).mpr (orthogonal_right_projLineThrough hpq))

/-- Projective transformations transport `spannedProjLines` via `dualLinearEquiv`. -/
theorem spannedProjLines_map_projEquiv (T : (Fin 3 → F) ≃ₗ[F] (Fin 3 → F))
    (P : Finset (ℙ F (Fin 3 → F))) :
    spannedProjLines (P.map (projEquiv T).toEmbedding) =
      (spannedProjLines P).map (projEquiv (dualLinearEquiv T)).toEmbedding := by
  ext ℓ'
  simp only [mem_spannedProjLines_iff, Finset.mem_map, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, _, ⟨q, hq, rfl⟩, hne, rfl⟩
    have hpq : p ≠ q := fun h ↦ hne (congrArg (projEquiv T) h)
    exact ⟨projLineThrough hpq, ⟨p, hp, q, hq, hpq, rfl⟩, dualLinearEquiv_projLineThrough T hpq⟩
  · rintro ⟨_, ⟨p, hp, q, hq, hpq, rfl⟩, rfl⟩
    exact ⟨projEquiv T p, ⟨p, hp, rfl⟩, projEquiv T q, ⟨q, hq, rfl⟩,
      (projEquiv T).injective.ne hpq, (dualLinearEquiv_projLineThrough T hpq).symm⟩

/-- Projective transformations transport `projShadow` equivariantly. -/
theorem projShadow_map_projEquiv (T : (Fin 3 → F) ≃ₗ[F] (Fin 3 → F))
    (P : Finset (ℙ F (Fin 3 → F))) (l : ℙ F (Fin 3 → F)) :
    projShadow (P.map (projEquiv T).toEmbedding) (projEquiv (dualLinearEquiv T) l) =
      (projShadow P l).map (projEquiv T).toEmbedding := by
  ext x'
  simp only [mem_projShadow_iff, Finset.mem_map, Equiv.coe_toEmbedding,
    spannedProjLines_map_projEquiv]
  constructor
  · rintro ⟨hxl, _, ⟨ℓ, hℓ, rfl⟩, hne, hxℓ⟩
    refine ⟨(projEquiv T).symm x', ⟨?_, ℓ, hℓ, fun h ↦ hne (congrArg _ h), ?_⟩,
      (projEquiv T).apply_symm_apply x'⟩
    · rwa [← orthogonal_projEquiv_dualLinearEquiv_iff T, (projEquiv T).apply_symm_apply]
    · rwa [← orthogonal_projEquiv_dualLinearEquiv_iff T, (projEquiv T).apply_symm_apply]
  · rintro ⟨x, ⟨hxl, ℓ, hℓ, hne, hxℓ⟩, rfl⟩
    exact ⟨(orthogonal_projEquiv_dualLinearEquiv_iff T x l).mpr hxl,
      projEquiv (dualLinearEquiv T) ℓ, ⟨ℓ, hℓ, rfl⟩,
      (projEquiv (dualLinearEquiv T)).injective.ne hne,
      (orthogonal_projEquiv_dualLinearEquiv_iff T x ℓ).mpr hxℓ⟩

/-- Cardinality of `projShadow` is invariant under projective transformations. -/
theorem card_projShadow_map_projEquiv (T : (Fin 3 → F) ≃ₗ[F] (Fin 3 → F))
    (P : Finset (ℙ F (Fin 3 → F))) (l : ℙ F (Fin 3 → F)) :
    (projShadow (P.map (projEquiv T).toEmbedding) (projEquiv (dualLinearEquiv T) l)).card =
      (projShadow P l).card := by
  rw [projShadow_map_projEquiv, Finset.card_map]

/-- Line incidence counts are invariant under projective transformations. -/
theorem ncard_orthogonal_map_projEquiv (T : (Fin 3 → F) ≃ₗ[F] (Fin 3 → F))
    (P : Finset (ℙ F (Fin 3 → F))) (l : ℙ F (Fin 3 → F)) :
    {p : ℙ F (Fin 3 → F) | p ∈ P.map (projEquiv T).toEmbedding ∧
        p.orthogonal (projEquiv (dualLinearEquiv T) l)}.ncard =
      {p : ℙ F (Fin 3 → F) | p ∈ P ∧ p.orthogonal l}.ncard := by
  classical
  have h1 : {p : ℙ F (Fin 3 → F) | p ∈ P.map (projEquiv T).toEmbedding ∧
      p.orthogonal (projEquiv (dualLinearEquiv T) l)} =
      ↑((P.map (projEquiv T).toEmbedding).filter
        fun p ↦ p.orthogonal (projEquiv (dualLinearEquiv T) l)) := by ext p; simp
  have h2 : {p : ℙ F (Fin 3 → F) | p ∈ P ∧ p.orthogonal l} =
      ↑(P.filter fun p ↦ p.orthogonal l) := by ext p; simp
  rw [h1, h2, Set.ncard_coe_finset, Set.ncard_coe_finset]
  have hfilt : (P.map (projEquiv T).toEmbedding).filter
      (fun p ↦ p.orthogonal (projEquiv (dualLinearEquiv T) l)) =
      (P.filter fun p ↦ p.orthogonal l).map (projEquiv T).toEmbedding := by
    ext p'; simp only [Finset.mem_filter, Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨⟨p, hp, rfl⟩, h⟩
      exact ⟨p, ⟨hp, (orthogonal_projEquiv_dualLinearEquiv_iff T p l).mp h⟩, rfl⟩
    · rintro ⟨p, ⟨hp, h⟩, rfl⟩
      exact ⟨⟨p, hp, rfl⟩, (orthogonal_projEquiv_dualLinearEquiv_iff T p l).mpr h⟩
  rw [hfilt, Finset.card_map]

variable (F) in
/-- The projective `y`-axis `X₀ = 0` in `ℙ F (Fin 3 → F)`, represented as `[1 : 0 : 0]`. -/
def yAxisProjLine : ℙ F (Fin 3 → F) :=
  mk F ![1, 0, 0] fun h ↦ one_ne_zero (congrFun h 0)

/-- Definitional expansion of `yAxisProjLine`. -/
theorem yAxisProjLine_def :
    yAxisProjLine F = mk F ![1, 0, 0] fun h ↦ one_ne_zero (congrFun h 0) := by rfl

variable (F) in
/-- The line at infinity `X₂ = 0` in `ℙ F (Fin 3 → F)`, represented as `[0 : 0 : 1]`. -/
def infProjLine : ℙ F (Fin 3 → F) :=
  mk F ![0, 0, 1] fun h ↦ one_ne_zero (congrFun h 2)

/-- Definitional expansion of `infProjLine`. -/
theorem infProjLine_def :
    infProjLine F = mk F ![0, 0, 1] fun h ↦ one_ne_zero (congrFun h 2) := by rfl

/-- The projective `y`-axis and line at infinity are distinct. -/
theorem yAxisProjLine_ne_infProjLine : yAxisProjLine F ≠ infProjLine F := by
  intro h; obtain ⟨a, ha⟩ := (mk_eq_mk_iff' F _ _ _ _).mp h; simpa using congrFun ha 0

/-- The intersection of `yAxisProjLine F` and `infProjLine F` is `[0 : 1 : 0]`. -/
theorem projLineInter_yAxisProjLine_infProjLine :
    projLineInter (yAxisProjLine_ne_infProjLine (F := F)) =
      mk F ![0, 1, 0] (fun h ↦ one_ne_zero (congrFun h 1)) := by
  symm
  refine eq_projLineInter_of_orthogonal yAxisProjLine_ne_infProjLine ?_ ?_
  · rw [yAxisProjLine_def, orthogonal_mk]; simp [dotProduct, Fin.sum_univ_three]
  · rw [infProjLine_def, orthogonal_mk]; simp [dotProduct, Fin.sum_univ_three]

/-- Given any two distinct projective lines `l₁ ≠ l₂`, there exists a linear equivalence
`T : (Fin 3 → F) ≃ₗ[F] (Fin 3 → F)` whose dual projective map sends `l₁` to `yAxisProjLine F` and
`l₂` to `infProjLine F`. -/
theorem exists_linearEquiv_map_lines_eq {l₁ l₂ : ℙ F (Fin 3 → F)} (hl : l₁ ≠ l₂) :
    ∃ T : (Fin 3 → F) ≃ₗ[F] (Fin 3 → F),
      projEquiv (dualLinearEquiv T) l₁ = yAxisProjLine F ∧
      projEquiv (dualLinearEquiv T) l₂ = infProjLine F := by
  let q₀ := projLineInter hl
  obtain ⟨q₁, hq₁_mem, hq₁_ne⟩ := exists_mem_projLineSet_ne l₂ q₀
  obtain ⟨q₂, hq₂_mem, hq₂_ne⟩ := exists_mem_projLineSet_ne l₁ q₀
  rw [mem_projLineSet_iff] at hq₁_mem hq₂_mem
  have hrep_orth : ∀ a b : ℙ F (Fin 3 → F), a.orthogonal b ↔ a.rep ⬝ᵥ b.rep = 0 := fun a b ↦ by
    rw [← orthogonal_mk a.rep_ne_zero b.rep_ne_zero, mk_rep, mk_rep]
  have hq₁_not : q₁.rep ⬝ᵥ l₁.rep ≠ 0 := by
    rw [ne_eq, ← hrep_orth]; exact fun h ↦ hq₁_ne (eq_projLineInter_of_orthogonal hl h hq₁_mem)
  have hq₂_not : q₂.rep ⬝ᵥ l₂.rep ≠ 0 := by
    rw [ne_eq, ← hrep_orth]; exact fun h ↦ hq₂_ne (eq_projLineInter_of_orthogonal hl hq₂_mem h)
  let S : (Fin 3 → F) →ₗ[F] (Fin 3 → F) :=
    { toFun := fun c ↦ c 0 • q₁.rep + c 1 • q₀.rep + c 2 • q₂.rep
      map_add' := fun a b ↦ by simp only [Pi.add_apply, add_smul]; abel
      map_smul' := fun r a ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, smul_smul] }
  have hS_inj : Function.Injective S := by
    rw [injective_iff_map_eq_zero]; intro c hc
    have h1 : (c 0 • q₁.rep + c 1 • q₀.rep + c 2 • q₂.rep) ⬝ᵥ l₁.rep = 0 := by
      change (S c) ⬝ᵥ l₁.rep = 0; rw [hc, zero_dotProduct]
    have h2 : (c 0 • q₁.rep + c 1 • q₀.rep + c 2 • q₂.rep) ⬝ᵥ l₂.rep = 0 := by
      change (S c) ⬝ᵥ l₂.rep = 0; rw [hc, zero_dotProduct]
    simp only [add_dotProduct, smul_dotProduct, smul_eq_mul,
      (hrep_orth q₀ l₁).mp (orthogonal_projLineInter_left hl),
      (hrep_orth q₂ l₁).mp hq₂_mem, (hrep_orth q₁ l₂).mp hq₁_mem,
      (hrep_orth q₀ l₂).mp (orthogonal_projLineInter_right hl),
      mul_zero, add_zero, zero_add] at h1 h2
    have hc0 : c 0 = 0 := (mul_eq_zero.mp h1).resolve_right hq₁_not
    have hc2 : c 2 = 0 := (mul_eq_zero.mp h2).resolve_right hq₂_not
    have hc1 : c 1 = 0 :=
      (smul_eq_zero.mp (by simpa [S, hc0, hc2] using hc)).resolve_right q₀.rep_ne_zero
    ext i; fin_cases i <;> simp [hc0, hc1, hc2]
  let E := LinearEquiv.ofInjectiveEndo S hS_inj
  let T := E.symm
  have hT0 : T q₁.rep = (![1, 0, 0] : Fin 3 → F) := by
    apply E.injective; dsimp only [T]; rw [E.apply_symm_apply]
    dsimp only [E, LinearEquiv.coe_ofInjectiveEndo, S]; simp
  have hT1 : T q₀.rep = (![0, 1, 0] : Fin 3 → F) := by
    apply E.injective; dsimp only [T]; rw [E.apply_symm_apply]
    dsimp only [E, LinearEquiv.coe_ofInjectiveEndo, S]; simp
  have hT2 : T q₂.rep = (![0, 0, 1] : Fin 3 → F) := by
    apply E.injective; dsimp only [T]; rw [E.apply_symm_apply]
    dsimp only [E, LinearEquiv.coe_ofInjectiveEndo, S]; simp
  have hv0 : (![1, 0, 0] : Fin 3 → F) ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
  have hv1 : (![0, 1, 0] : Fin 3 → F) ≠ 0 := fun h ↦ one_ne_zero (congrFun h 1)
  have hv2 : (![0, 0, 1] : Fin 3 → F) ≠ 0 := fun h ↦ one_ne_zero (congrFun h 2)
  have hne01 : mk F (![0, 1, 0] : Fin 3 → F) hv1 ≠ mk F (![0, 0, 1] : Fin 3 → F) hv2 := by
    intro h; obtain ⟨a, ha⟩ := (mk_eq_mk_iff' F _ _ _ _).mp h; simpa using congrFun ha 1
  have hne10 : mk F (![0, 1, 0] : Fin 3 → F) hv1 ≠ mk F (![1, 0, 0] : Fin 3 → F) hv0 := by
    intro h; obtain ⟨a, ha⟩ := (mk_eq_mk_iff' F _ _ _ _).mp h; simpa using congrFun ha 1
  have hmap_orth : ∀ (q l : ℙ F (Fin 3 → F)) {v : Fin 3 → F} (hv : v ≠ 0),
      T q.rep = v → q.orthogonal l →
      (mk F v hv).orthogonal (projEquiv (dualLinearEquiv T) l) := fun q l v hv hT hql ↦ by
    have h' := (orthogonal_projEquiv_dualLinearEquiv_iff T q l).mpr hql
    rw [← q.mk_rep, projEquiv_apply] at h'; simpa only [hT] using h'
  refine ⟨T, ?_, ?_⟩
  · refine (eq_projLineThrough_of_orthogonal hne01
        (hmap_orth q₀ l₁ hv1 hT1 (orthogonal_projLineInter_left hl))
        (hmap_orth q₂ l₁ hv2 hT2 hq₂_mem)).trans
      (eq_projLineThrough_of_orthogonal hne01 ?_ ?_).symm <;>
      · rw [yAxisProjLine_def, orthogonal_mk]; simp [dotProduct, Fin.sum_univ_three]
  · refine (eq_projLineThrough_of_orthogonal hne10
        (hmap_orth q₀ l₂ hv1 hT1 (orthogonal_projLineInter_right hl))
        (hmap_orth q₁ l₂ hv0 hT0 hq₁_mem)).trans
      (eq_projLineThrough_of_orthogonal hne10 ?_ ?_).symm <;>
      · rw [infProjLine_def, orthogonal_mk]; simp [dotProduct, Fin.sum_univ_three]

variable (F) in
/-- Standard affine chart embedding `F × F ↪ ℙ F (Fin 3 → F)` sending `(x, y)` to `[x : y : 1]`. -/
def affinePlaneToProj : (F × F) ↪ ℙ F (Fin 3 → F) where
  toFun p := mk F ![p.1, p.2, 1] fun h ↦ one_ne_zero (congrFun h 2)
  inj' p q h := by
    obtain ⟨a, ha⟩ := (mk_eq_mk_iff' F _ _ _ _).mp h
    have ha2 : a = 1 := by simpa using congrFun ha 2
    exact Prod.ext (by simpa [ha2] using (congrFun ha 0).symm)
      (by simpa [ha2] using (congrFun ha 1).symm)

/-- Definitional expansion of `affinePlaneToProj`. -/
theorem affinePlaneToProj_def (p : F × F) :
    affinePlaneToProj F p = mk F ![p.1, p.2, 1] fun h ↦ one_ne_zero (congrFun h 2) := by rfl

/-- Evaluation of `affinePlaneToProj` in homogeneous coordinates. -/
theorem affinePlaneToProj_apply (p : F × F) :
    affinePlaneToProj F p = mk F ![p.1, p.2, 1] fun h ↦ one_ne_zero (congrFun h 2) := by rfl

/-- No point in the image of `affinePlaneToProj` lies on `infProjLine F`. -/
theorem not_orthogonal_infProjLine_affinePlaneToProj (p : F × F) :
    ¬ (affinePlaneToProj F p).orthogonal (infProjLine F) := by
  rw [affinePlaneToProj_apply, infProjLine_def, orthogonal_mk]
  simp [dotProduct, Fin.sum_univ_three]

/-- A point `affinePlaneToProj F p` lies on `yAxisProjLine F` if and only if `p.1 = 0`. -/
@[simp, grind =]
theorem orthogonal_yAxisProjLine_affinePlaneToProj_iff (p : F × F) :
    (affinePlaneToProj F p).orthogonal (yAxisProjLine F) ↔ p.1 = 0 := by
  rw [affinePlaneToProj_apply, yAxisProjLine_def, orthogonal_mk]
  simp [dotProduct, Fin.sum_univ_three]

/-- Every projective point off `infProjLine F` is of the form `affinePlaneToProj F p`. -/
theorem exists_affinePlaneToProj_eq_of_not_orthogonal_inf {q : ℙ F (Fin 3 → F)}
    (hq : ¬ q.orthogonal (infProjLine F)) :
    ∃ p : F × F, affinePlaneToProj F p = q := by
  induction q using ind with | h v hv =>
  rw [infProjLine_def, orthogonal_mk] at hq
  have hv2 : v 2 ≠ 0 := by simpa [dotProduct, Fin.sum_univ_three] using hq
  refine ⟨(v 0 / v 2, v 1 / v 2), ?_⟩
  rw [affinePlaneToProj_apply, mk_eq_mk_iff']
  exact ⟨(v 2)⁻¹, by ext i; fin_cases i <;> simp [div_eq_inv_mul, mul_comm, mul_inv_cancel₀ hv2]⟩

variable (F) in
/-- Projective completion of a `1`-dimensional affine line in `F × F`, sending `verticalLine c`
to `[1 : 0 : -c]` and `nonVerticalLine s b` to `[s : -1 : b]` (and defaulting to `infProjLine F`
for non-`1`-dimensional subspaces). -/
noncomputable def affineLineToProj (ℓ : AffineSubspace F (F × F)) : ℙ F (Fin 3 → F) := by
  classical
  exact if h : ∃ c : F, ℓ = verticalLine c then
    mk F ![1, 0, -(Classical.choose h)] fun h0 ↦ one_ne_zero (congrFun h0 0)
  else if h' : ∃ s b : F, ℓ = nonVerticalLine s b then
    mk F ![Classical.choose h', -1, Classical.choose (Classical.choose_spec h')]
      fun h0 ↦ one_ne_zero (neg_eq_zero.mp (congrFun h0 1))
  else infProjLine F

/-- Definitional expansion of `affineLineToProj`. -/
theorem affineLineToProj_def (ℓ : AffineSubspace F (F × F)) :
    affineLineToProj F ℓ = by
      classical
      exact if h : ∃ c : F, ℓ = verticalLine c then
        mk F ![1, 0, -(Classical.choose h)] fun h0 ↦ one_ne_zero (congrFun h0 0)
      else if h' : ∃ s b : F, ℓ = nonVerticalLine s b then
        mk F ![Classical.choose h', -1, Classical.choose (Classical.choose_spec h')]
          fun h0 ↦ one_ne_zero (neg_eq_zero.mp (congrFun h0 1))
      else infProjLine F := by rfl

@[simp, grind =]
theorem affineLineToProj_verticalLine (c : F) :
    affineLineToProj F (verticalLine c) =
      mk F ![1, 0, -c] fun h0 ↦ one_ne_zero (congrFun h0 0) := by
  classical
  unfold affineLineToProj; split_ifs with hv' _
  · have hc : Classical.choose hv' = c :=
      (verticalLine_inj.mp (Classical.choose_spec hv')).symm
    simp only [hc]
  · exact absurd ⟨c, rfl⟩ hv'
  · exact absurd ⟨c, rfl⟩ hv'

@[simp, grind =]
theorem affineLineToProj_nonVerticalLine (s b : F) :
    affineLineToProj F (nonVerticalLine s b) =
      mk F ![s, -1, b] fun h0 ↦ one_ne_zero (neg_eq_zero.mp (congrFun h0 1)) := by
  classical
  unfold affineLineToProj; split_ifs with hv' hnv'
  · exact absurd (Classical.choose_spec hv') (nonVerticalLine_ne_verticalLine s b _)
  · obtain ⟨hs, hb⟩ :=
      nonVerticalLine_inj.mp (Classical.choose_spec (Classical.choose_spec hnv'))
    rw [mk_eq_mk_iff']
    refine ⟨1, ?_⟩
    ext i; fin_cases i
    · simp only [Pi.smul_apply, smul_eq_mul, one_mul]
      exact hs
    · simp
    · simp only [Pi.smul_apply, smul_eq_mul, one_mul]
      exact hb
  · exact absurd ⟨s, b, rfl⟩ hnv'

/-- No `1`-dimensional affine line maps to `infProjLine F` under `affineLineToProj`. -/
theorem affineLineToProj_ne_infProjLine {ℓ : AffineSubspace F (F × F)}
    (hℓ : Module.finrank F ℓ.direction = 1) :
    affineLineToProj F ℓ ≠ infProjLine F := by
  rcases eq_verticalLine_or_nonVerticalLine_of_finrank_eq_one hℓ with
    ⟨c, rfl⟩ | ⟨s, b, rfl⟩
  · rw [affineLineToProj_verticalLine, infProjLine_def]
    intro h; obtain ⟨a, ha⟩ := (mk_eq_mk_iff' F _ _ _ _).mp h; simpa using congrFun ha 0
  · rw [affineLineToProj_nonVerticalLine, infProjLine_def]
    intro h; obtain ⟨a, ha⟩ := (mk_eq_mk_iff' F _ _ _ _).mp h; simpa using congrFun ha 1

/-- Injectivity of `affineLineToProj` on `1`-dimensional affine lines. -/
theorem affineLineToProj_injOn :
    Set.InjOn (affineLineToProj F)
      {ℓ : AffineSubspace F (F × F) | Module.finrank F ℓ.direction = 1} := by
  intro ℓ₁ h₁ ℓ₂ h₂ heq
  rcases eq_verticalLine_or_nonVerticalLine_of_finrank_eq_one h₁ with
    ⟨c₁, rfl⟩ | ⟨s₁, b₁, rfl⟩ <;>
  rcases eq_verticalLine_or_nonVerticalLine_of_finrank_eq_one h₂ with
    ⟨c₂, rfl⟩ | ⟨s₂, b₂, rfl⟩
  · rw [affineLineToProj_verticalLine, affineLineToProj_verticalLine, mk_eq_mk_iff'] at heq
    obtain ⟨a, ha⟩ := heq
    have ha0 : a = 1 := by simpa using congrFun ha 0
    have hc : c₁ = c₂ := neg_inj.mp (by simpa [ha0] using (congrFun ha 2).symm)
    rw [hc]
  · rw [affineLineToProj_verticalLine, affineLineToProj_nonVerticalLine, mk_eq_mk_iff] at heq
    obtain ⟨a, ha⟩ := heq
    have h1 := congrFun ha 1; simp [Units.smul_def] at h1
  · rw [affineLineToProj_nonVerticalLine, affineLineToProj_verticalLine, mk_eq_mk_iff] at heq
    obtain ⟨a, ha⟩ := heq
    have h1 := congrFun ha 1; simp at h1
  · rw [affineLineToProj_nonVerticalLine, affineLineToProj_nonVerticalLine, mk_eq_mk_iff'] at heq
    obtain ⟨a, ha⟩ := heq
    have ha1 : a = 1 := by simpa using congrFun ha 1
    have hs : s₁ = s₂ := by simpa [ha1] using (congrFun ha 0).symm
    have hb : b₁ = b₂ := by simpa [ha1] using (congrFun ha 2).symm
    rw [hs, hb]

/-- Every projective line `L ≠ infProjLine F` is `affineLineToProj F ℓ` for some `1`-dimensional
affine line `ℓ`. -/
theorem exists_affineLineToProj_eq_of_ne_inf {L : ℙ F (Fin 3 → F)} (hL : L ≠ infProjLine F) :
    ∃ ℓ : AffineSubspace F (F × F),
      Module.finrank F ℓ.direction = 1 ∧ affineLineToProj F ℓ = L := by
  induction L using ind with | h v hv =>
  have h12 : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
    by_contra! h0; apply hL; rw [infProjLine_def, mk_eq_mk_iff']
    exact ⟨v 2, by ext i; fin_cases i <;> simp [h0.1, h0.2]⟩
  by_cases hv1 : v 1 = 0
  · have hv0 : v 0 ≠ 0 := h12.resolve_right (not_not.mpr hv1)
    refine ⟨verticalLine (-(v 2 / v 0)),
      finrank_direction_verticalLine _, ?_⟩
    rw [affineLineToProj_verticalLine, mk_eq_mk_iff']
    exact ⟨(v 0)⁻¹, by
      ext i; fin_cases i <;> simp [hv1, div_eq_inv_mul, mul_comm, mul_inv_cancel₀ hv0]⟩
  · refine ⟨nonVerticalLine (-(v 0 / v 1)) (-(v 2 / v 1)),
      finrank_direction_nonVerticalLine _ _, ?_⟩
    rw [affineLineToProj_nonVerticalLine, mk_eq_mk_iff']
    exact ⟨-(v 1)⁻¹, by
      ext i; fin_cases i <;> simp [div_eq_inv_mul, mul_comm, neg_mul, mul_inv_cancel₀ hv1]⟩

/-- Point–line incidence equivalence between `F × F` and `ℙ F (Fin 3 → F)` under
`affinePlaneToProj` and `affineLineToProj`. -/
@[simp, grind =]
theorem orthogonal_affinePlaneToProj_affineLineToProj_iff {ℓ : AffineSubspace F (F × F)}
    (hℓ : Module.finrank F ℓ.direction = 1) (p : F × F) :
    (affinePlaneToProj F p).orthogonal (affineLineToProj F ℓ) ↔ p ∈ ℓ := by
  rcases eq_verticalLine_or_nonVerticalLine_of_finrank_eq_one hℓ with
    ⟨c, rfl⟩ | ⟨s, b, rfl⟩
  · rw [affinePlaneToProj_apply, affineLineToProj_verticalLine, orthogonal_mk,
      mem_verticalLine_iff]
    simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    constructor <;> intro h <;> linear_combination h
  · rw [affinePlaneToProj_apply, affineLineToProj_nonVerticalLine, orthogonal_mk,
      mem_nonVerticalLine_iff]
    simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    constructor <;> intro h <;> linear_combination -h

/-- A `1`-dimensional affine line `ℓ` passes through `yAxisProjLine ∩ infProjLine` in
`ℙ F (Fin 3 → F)` if and only if `ℓ` is vertical. -/
theorem orthogonal_projLineInter_yAxis_inf_affineLineToProj_iff {ℓ : AffineSubspace F (F × F)}
    (hℓ : Module.finrank F ℓ.direction = 1) :
    (projLineInter (yAxisProjLine_ne_infProjLine (F := F))).orthogonal (affineLineToProj F ℓ) ↔
      IsVerticalLine ℓ := by
  rw [projLineInter_yAxisProjLine_infProjLine]
  rcases eq_verticalLine_or_nonVerticalLine_of_finrank_eq_one hℓ with
    ⟨c, rfl⟩ | ⟨s, b, rfl⟩
  · rw [affineLineToProj_verticalLine, orthogonal_mk]; simp [dotProduct, Fin.sum_univ_three]
  · rw [affineLineToProj_nonVerticalLine, orthogonal_mk]; simp [dotProduct, Fin.sum_univ_three]

/-- The projective line spanned by two distinct affine points equals the projective completion of
their affine span. -/
theorem projLineThrough_affinePlaneToProj {p q : F × F} (hpq : p ≠ q) :
    projLineThrough ((affinePlaneToProj F).injective.ne hpq) =
      affineLineToProj F (affineSpan F ({p, q} : Set (F × F))) := by
  have hdim : Module.finrank F (affineSpan F ({p, q} : Set (F × F))).direction = 1 := by
    rw [_root_.direction_affineSpan, vectorSpan_pair]
    exact finrank_span_singleton (vsub_ne_zero.mpr hpq)
  symm
  refine eq_projLineThrough_of_orthogonal ((affinePlaneToProj F).injective.ne hpq) ?_ ?_ <;>
    rw [orthogonal_affinePlaneToProj_affineLineToProj_iff hdim] <;>
    exact _root_.subset_affineSpan F _ (by simp)

end ProjectiveTransport

end ProjectiveSection

/-! ### 3. Affine Line Shadows and Reflection Symmetry -/

section AffineShadowSection

open AffineSubspace

section LineShadow

variable (K : Type*) {V E : Type*} [DivisionRing K] [AddCommGroup V] [Module K V] [AddTorsor V E]

/-- The shadow `L(P) ∩ ℓ` of a finite point set `P` on an affine line `ℓ` (`finrank = 1`),
defined as the finite set of points on `ℓ` lying on some spanned line `m ∈ spannedLines K P`
distinct from `ℓ` (and `∅` if `Module.finrank K ℓ.direction ≠ 1`). -/
noncomputable def lineShadow (P : Finset E) (ℓ : AffineSubspace K E) : Finset E := by
  classical
  exact if hℓ : Module.finrank K ℓ.direction = 1 then
    have hfin : {q : E | q ∈ ℓ ∧ ∃ m ∈ spannedLines K P, m ≠ ℓ ∧ q ∈ m}.Finite := by
      have hsub : {q : E | q ∈ ℓ ∧ ∃ m ∈ spannedLines K P, m ≠ ℓ ∧ q ∈ m} =
          ⋃ m ∈ (spannedLines K P).filter (· ≠ ℓ), ((m : Set E) ∩ (ℓ : Set E)) := by
        ext q
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, SetLike.mem_coe,
          Finset.mem_filter]
        exact ⟨fun ⟨hq, m, hm, hne, hqm⟩ ↦ ⟨m, ⟨hm, hne⟩, hqm, hq⟩,
          fun ⟨m, ⟨hm, hne⟩, hqm, hq⟩ ↦ ⟨hq, m, hm, hne, hqm⟩⟩
      rw [hsub]
      refine (Finset.finite_toSet _).biUnion fun m hm ↦ ?_
      rw [Finset.mem_coe, Finset.mem_filter] at hm
      exact Set.Subsingleton.finite fun p hp q hq ↦ by
        by_contra hpq
        exact hm.2 (eq_of_mem_of_finrank_direction_eq_one
          (isAffineLine_of_mem_spannedLines hm.1).finrank_direction_eq_one
          hℓ hpq hp.1 hq.1 hp.2 hq.2)
    hfin.toFinset
  else ∅

/-- Definitional expansion of `lineShadow` on a `1`-dimensional affine line. -/
theorem lineShadow_def {P : Finset E} {ℓ : AffineSubspace K E}
    (hℓ : Module.finrank K ℓ.direction = 1) :
    (lineShadow K P ℓ : Set E) = {q : E | q ∈ ℓ ∧ ∃ m ∈ spannedLines K P, m ≠ ℓ ∧ q ∈ m} := by
  classical
  unfold lineShadow; split_ifs; rw [Set.Finite.coe_toFinset]

@[simp, grind =]
theorem mem_lineShadow_iff {P : Finset E} {ℓ : AffineSubspace K E}
    (hℓ : Module.finrank K ℓ.direction = 1) {q : E} :
    q ∈ lineShadow K P ℓ ↔ q ∈ ℓ ∧ ∃ m ∈ spannedLines K P, m ≠ ℓ ∧ q ∈ m := by
  rw [← Finset.mem_coe, lineShadow_def K hℓ]; rfl

@[simp, grind =]
theorem lineShadow_empty (ℓ : AffineSubspace K E) :
    lineShadow K (∅ : Finset E) ℓ = ∅ := by
  by_cases hℓ : Module.finrank K ℓ.direction = 1
  · ext q; rw [mem_lineShadow_iff K hℓ]; simp
  · unfold lineShadow; split_ifs; rfl

@[simp, grind =]
theorem lineShadow_singleton (p : E) (ℓ : AffineSubspace K E) :
    lineShadow K ({p} : Finset E) ℓ = ∅ := by
  by_cases hℓ : Module.finrank K ℓ.direction = 1
  · ext q; rw [mem_lineShadow_iff K hℓ]; simp
  · unfold lineShadow; split_ifs; rfl

/-- Monotonicity of `lineShadow` with respect to point-set inclusion. -/
theorem lineShadow_mono {P₁ P₂ : Finset E} (h : P₁ ⊆ P₂) (ℓ : AffineSubspace K E) :
    lineShadow K P₁ ℓ ⊆ lineShadow K P₂ ℓ := by
  by_cases hℓ : Module.finrank K ℓ.direction = 1
  · intro q hq; rw [mem_lineShadow_iff K hℓ] at hq ⊢
    exact ⟨hq.1, hq.2.imp fun _ hm ↦ ⟨spannedLines_mono h hm.1, hm.2⟩⟩
  · unfold lineShadow; split_ifs; exact Finset.Subset.refl _

end LineShadow

section AffineProjectiveShadowBridge

variable {F : Type*} [Field F]

/-- Every point of `lineShadow F P ℓ` maps injectively into `projShadow` of the projective
completion. -/
theorem card_lineShadow_le_card_projShadow (P : Finset (F × F))
    {ℓ : AffineSubspace F (F × F)} (hℓ : Module.finrank F ℓ.direction = 1) :
    (lineShadow F P ℓ).card ≤
      (projShadow (P.map (affinePlaneToProj F)) (affineLineToProj F ℓ)).card := by
  refine Finset.card_le_card_of_injOn (affinePlaneToProj F) (fun q hq ↦ ?_)
    (fun _ _ _ _ h ↦ (affinePlaneToProj F).injective h)
  rw [Finset.mem_coe, mem_lineShadow_iff F hℓ] at hq
  obtain ⟨hqℓ, m, hm_sp, hne, hqm⟩ := hq
  obtain ⟨p₁, hp₁, p₂, hp₂, hp₁₂, rfl⟩ := mem_spannedLines_iff.mp hm_sp
  have hm_dim : Module.finrank F (affineSpan F ({p₁, p₂} : Set (F × F))).direction = 1 :=
    (isAffineLine_of_mem_spannedLines hm_sp).finrank_direction_eq_one
  rw [Finset.mem_coe, mem_projShadow_iff]
  refine ⟨(orthogonal_affinePlaneToProj_affineLineToProj_iff hℓ q).mpr hqℓ,
    affineLineToProj F (affineSpan F ({p₁, p₂} : Set (F × F))), ?_, ?_, ?_⟩
  · rw [← projLineThrough_affinePlaneToProj hp₁₂]
    exact projLineThrough_mem_spannedProjLines
      (Finset.mem_map.mpr ⟨p₁, hp₁, rfl⟩) (Finset.mem_map.mpr ⟨p₂, hp₂, rfl⟩)
      ((affinePlaneToProj F).injective.ne hp₁₂)
  · exact fun heq ↦ hne (affineLineToProj_injOn hm_dim hℓ heq)
  · exact (orthogonal_affinePlaneToProj_affineLineToProj_iff hm_dim q).mpr hqm

/-- At most one point of `projShadow` (the point at infinity of `ℓ`) can lie outside the image of
`lineShadow F P ℓ`. -/
theorem card_projShadow_le_card_lineShadow_add_one (P : Finset (F × F))
    {ℓ : AffineSubspace F (F × F)} (hℓ : Module.finrank F ℓ.direction = 1) :
    (projShadow (P.map (affinePlaneToProj F))
      (affineLineToProj F ℓ)).card ≤ (lineShadow F P ℓ).card + 1 := by
  classical
  let qInf := projLineInter (affineLineToProj_ne_infProjLine (F := F) hℓ)
  have hsub : projShadow (P.map (affinePlaneToProj F)) (affineLineToProj F ℓ) ⊆
      insert qInf ((lineShadow F P ℓ).map (affinePlaneToProj F)) := by
    intro x hx; rw [mem_projShadow_iff] at hx
    obtain ⟨hxl, L, hL_sp, hL_ne, hxL⟩ := hx
    by_cases hx_inf : x.orthogonal (infProjLine F)
    · rw [Finset.mem_insert]
      exact Or.inl (eq_projLineInter_of_orthogonal
        (affineLineToProj_ne_infProjLine hℓ) hxl hx_inf)
    · rw [Finset.mem_insert]; right
      obtain ⟨q, rfl⟩ := exists_affinePlaneToProj_eq_of_not_orthogonal_inf hx_inf
      refine Finset.mem_map.mpr ⟨q, (mem_lineShadow_iff F hℓ).mpr ?_, rfl⟩
      refine ⟨(orthogonal_affinePlaneToProj_affineLineToProj_iff hℓ q).mp hxl, ?_⟩
      obtain ⟨p₁', hp₁', p₂', hp₂', hp₁₂, rfl⟩ := mem_spannedProjLines_iff.mp hL_sp
      obtain ⟨p₁, hp₁, rfl⟩ := Finset.mem_map.mp hp₁'
      obtain ⟨p₂, hp₂, rfl⟩ := Finset.mem_map.mp hp₂'
      have hp₁₂' : p₁ ≠ p₂ := fun h ↦ hp₁₂ (congrArg (affinePlaneToProj F) h)
      let m := affineSpan F ({p₁, p₂} : Set (F × F))
      have hm_dim : Module.finrank F m.direction = 1 := by
        rw [direction_affineSpan, vectorSpan_pair]
        exact finrank_span_singleton (vsub_ne_zero.mpr hp₁₂')
      rw [projLineThrough_affinePlaneToProj hp₁₂'] at hL_ne hxL
      exact ⟨m, mem_spannedLines_iff.mpr ⟨p₁, hp₁, p₂, hp₂, hp₁₂', rfl⟩,
        fun hm_eq ↦ hL_ne (hm_eq ▸ rfl),
        (orthogonal_affinePlaneToProj_affineLineToProj_iff hm_dim q).mp hxL⟩
  exact (Finset.card_le_card hsub).trans
    ((Finset.card_insert_le _ _).trans (by rw [Finset.card_map, add_comm]))

private lemma affineSpan_pair_eq_of_finrank_one {m : AffineSubspace F (F × F)}
    {a b : F × F} (hab : a ≠ b) (ha : a ∈ m) (hb : b ∈ m)
    (hm : Module.finrank F m.direction = 1) :
    affineSpan F ({a, b} : Set (F × F)) = m :=
  eq_of_mem_of_finrank_direction_eq_one
    (by rw [direction_affineSpan, vectorSpan_pair]
        exact finrank_span_singleton (vsub_ne_zero.mpr hab))
    hm hab (subset_affineSpan F _ (by simp)) (subset_affineSpan F _ (by simp)) ha hb

/-- Any Cartesian square `A ×ˢ A` with `2 ≤ A.card` casts a shadow of size at least `2` on every
`1`-dimensional affine line `ℓ`. -/
theorem two_le_card_lineShadow_cartesian {A : Finset F} (hA : 2 ≤ A.card)
    {ℓ : AffineSubspace F (F × F)} (hℓ : Module.finrank F ℓ.direction = 1) :
    2 ≤ (lineShadow F (A ×ˢ A) ℓ).card := by
  classical
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (Nat.lt_of_lt_of_le Nat.one_lt_two hA)
  rcases eq_verticalLine_or_nonVerticalLine_of_finrank_eq_one hℓ with ⟨c, rfl⟩ | ⟨s, d, rfl⟩
  · have hm : ∀ y ∈ A, nonVerticalLine 0 y ∈ spannedLines F (A ×ˢ A) := fun y hy ↦
      mem_spannedLines_iff.mpr ⟨(a, y), Finset.mk_mem_product ha hy,
        (b, y), Finset.mk_mem_product hb hy, fun h ↦ hab (congrArg Prod.fst h),
        (affineSpan_pair_eq_of_finrank_one (fun h ↦ hab (congrArg Prod.fst h))
          (by simp) (by simp) (finrank_direction_nonVerticalLine 0 y)).symm⟩
    have hsub : ({(c, a), (c, b)} : Finset (F × F)) ⊆
        lineShadow F (A ×ˢ A) (verticalLine c) := fun x hx ↦ by
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact (mem_lineShadow_iff F (finrank_direction_verticalLine c)).mpr
          ⟨by simp, nonVerticalLine 0 a, hm a ha, nonVerticalLine_ne_verticalLine 0 a c, by simp⟩
      · rw [Finset.mem_singleton.mp hx']
        exact (mem_lineShadow_iff F (finrank_direction_verticalLine c)).mpr
          ⟨by simp, nonVerticalLine 0 b, hm b hb, nonVerticalLine_ne_verticalLine 0 b c, by simp⟩
    exact (Finset.card_pair fun h ↦ hab (congrArg Prod.snd h)).symm.le.trans
      (Finset.card_le_card hsub)
  · have hm : ∀ x ∈ A, verticalLine x ∈ spannedLines F (A ×ˢ A) := fun x hx ↦
      mem_spannedLines_iff.mpr ⟨(x, a), Finset.mk_mem_product hx ha,
        (x, b), Finset.mk_mem_product hx hb, fun h ↦ hab (congrArg Prod.snd h),
        (affineSpan_pair_eq_of_finrank_one (fun h ↦ hab (congrArg Prod.snd h))
          (by simp) (by simp) (finrank_direction_verticalLine x)).symm⟩
    have hsub : ({(a, s * a + d), (b, s * b + d)} : Finset (F × F)) ⊆
        lineShadow F (A ×ˢ A) (nonVerticalLine s d) := fun x hx ↦ by
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact (mem_lineShadow_iff F (finrank_direction_nonVerticalLine s d)).mpr
          ⟨by simp, verticalLine a, hm a ha, verticalLine_ne_nonVerticalLine a s d, by simp⟩
      · rw [Finset.mem_singleton.mp hx']
        exact (mem_lineShadow_iff F (finrank_direction_nonVerticalLine s d)).mpr
          ⟨by simp, verticalLine b, hm b hb, verticalLine_ne_nonVerticalLine b s d, by simp⟩
    exact (Finset.card_pair fun h ↦ hab (congrArg Prod.fst h)).symm.le.trans
      (Finset.card_le_card hsub)

variable (F) in
/-- Coordinate-swap reflection `(x, y) ↦ (y, x)` across the diagonal `y = x` as an affine
automorphism of `F × F`. -/
def swapAffineEquiv : (F × F) ≃ᵃ[F] (F × F) :=
  LinearEquiv.toAffineEquiv
    { toFun := Prod.swap, invFun := Prod.swap,
      left_inv := Prod.swap_swap, right_inv := Prod.swap_swap,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

/-- Definitional expansion of `swapAffineEquiv`. -/
theorem swapAffineEquiv_def (p : F × F) : swapAffineEquiv F p = (p.2, p.1) := by rfl

@[simp, grind =]
theorem swapAffineEquiv_apply (p : F × F) : swapAffineEquiv F p = (p.2, p.1) := by rfl

/-- When `(2 : F) ≠ 0`, a `1`-dimensional affine line `ℓ` in `F × F` is fixed by the reflection
`(x, y) ↦ (y, x)` if and only if `ℓ` is `y = x` or `y = -x + k` for some `k : F`. -/
theorem map_swapAffineEquiv_eq_self_iff (h2 : (2 : F) ≠ 0) {ℓ : AffineSubspace F (F × F)}
    (hℓ : Module.finrank F ℓ.direction = 1) :
    ℓ.map (swapAffineEquiv F).toAffineMap = ℓ ↔
      ℓ = nonVerticalLine 1 0 ∨ ∃ k : F, ℓ = nonVerticalLine (-1) k := by
  have hmem_swap : ∀ (m : AffineSubspace F (F × F)) (p : F × F),
      p ∈ m.map (swapAffineEquiv F).toAffineMap ↔ (p.2, p.1) ∈ m := fun m p ↦ by
    simp only [mem_map, AffineEquiv.coe_toAffineMap, swapAffineEquiv_apply]
    exact ⟨fun ⟨q, hq, h⟩ ↦ by subst h; simpa using hq, fun h ↦ ⟨(p.2, p.1), h, rfl⟩⟩
  rcases eq_verticalLine_or_nonVerticalLine_of_finrank_eq_one hℓ with ⟨c, rfl⟩ | ⟨s, b, rfl⟩
  · have hmap : (verticalLine c).map (swapAffineEquiv F).toAffineMap = nonVerticalLine 0 c := by
      ext ⟨x, y⟩; rw [hmem_swap, mem_verticalLine_iff, mem_nonVerticalLine_iff]; simp
    rw [hmap]
    refine ⟨fun h ↦ absurd h (nonVerticalLine_ne_verticalLine 0 c c), ?_⟩
    rintro (h | ⟨k, h⟩) <;> exact absurd h (verticalLine_ne_nonVerticalLine c _ _)
  · by_cases hs0 : s = 0
    · subst hs0
      have hmap : (nonVerticalLine 0 b).map (swapAffineEquiv F).toAffineMap = verticalLine b := by
        ext ⟨x, y⟩; rw [hmem_swap, mem_nonVerticalLine_iff, mem_verticalLine_iff]; simp
      rw [hmap]
      refine ⟨fun h ↦ absurd h (verticalLine_ne_nonVerticalLine b 0 b), ?_⟩
      rintro (h | ⟨k, h⟩)
      · exact absurd (nonVerticalLine_inj.mp h).1 zero_ne_one
      · exact absurd (nonVerticalLine_inj.mp h).1 (by norm_num)
    · have hmap : (nonVerticalLine s b).map (swapAffineEquiv F).toAffineMap =
          nonVerticalLine s⁻¹ (-b / s) := by
        ext ⟨x, y⟩; rw [hmem_swap, mem_nonVerticalLine_iff, mem_nonVerticalLine_iff]; dsimp
        constructor <;> intro h
        · field_simp [hs0]; linear_combination -h
        · field_simp [hs0] at h; linear_combination -h
      rw [hmap, nonVerticalLine_inj, nonVerticalLine_inj]
      simp only [nonVerticalLine_inj]
      constructor
      · rintro ⟨hs_inv, hb_eq⟩
        have hsq : (s - 1) * (s + 1) = 0 := by
          have hs_sq : s * s = 1 := by
            calc s * s = s⁻¹ * s := by rw [hs_inv]
              _ = 1 := inv_mul_cancel₀ hs0
          linear_combination hs_sq
        rcases mul_eq_zero.mp hsq with h1 | hm1
        · have hs1 : s = 1 := sub_eq_zero.mp h1; subst hs1
          have hb0 : 2 * b = 0 := by simp only [div_one] at hb_eq; linear_combination -hb_eq
          exact Or.inl ⟨rfl, (mul_eq_zero.mp hb0).resolve_left h2⟩
        · exact Or.inr ⟨b, add_eq_zero_iff_eq_neg.mp hm1, rfl⟩
      · rintro (⟨rfl, rfl⟩ | ⟨k, rfl, rfl⟩) <;> simp

end AffineProjectiveShadowBridge

end AffineShadowSection

end Papers.arxiv_1911_03401
