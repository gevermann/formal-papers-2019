module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miguel Rodríguez Peña, "The Poincar\'e
   Problem for foliations on Compact Toric Orbifolds", arXiv:1904.12229v2,
   https://arxiv.org/abs/1904.12229. Original paper copyright (c) 2019-2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1904_12229.Foliations
public import TauCeti.Geometry.Toric.Algebraic.Fan.Product.Basic
public import TauCeti.Geometry.Toric.Algebraic.Fan.ProjectiveSpace.Basic

/-!
# Multiprojective Spaces, Cox Multigrading, Irrelevant Locus, and Radial Relations

This module formalizes multiprojective spaces `ℙ^{n_1} × ⋯ × ℙ^{n_r}` as complete regular toric
varieties in Cox homogeneous coordinates, together with `ℙ^n × ℙ^m` via `TauCeti.Toric.Fan.prod`,
the `ℤ^r` Weil divisor class-group isomorphism, multidegree nonnegativity, the Cox irrelevant
locus, factorwise radial derivations, and the `Fin r` `ℤ`-basis of integral ray relations.

## Main declarations

- `Papers.arxiv_1904_12229.projSpaceProdFan`, `Papers.arxiv_1904_12229.multiprojectiveFan`,
  `Papers.arxiv_1904_12229.multiprojectiveRayEquiv`,
  `Papers.arxiv_1904_12229.multiprojectiveClassGroupEquiv`,
  `Papers.arxiv_1904_12229.multiprojective_degree_nonneg`,
  `Papers.arxiv_1904_12229.mem_coxIrrelevantLocus_multiprojectiveFan_iff`,
  `Papers.arxiv_1904_12229.multiprojectiveRadialRelation`,
  `Papers.arxiv_1904_12229.multiprojectiveIntRayRelationBasis`.

## Formalization Notes

Compiled source `main.tex` (`arXiv:1904.12229v2`):
- Section 2.4, Example 2 (`Multiprojective spaces`, lines 455–475).
- Section 3.1, Example 2 (`Multiprojective spaces`, lines 622–636).
-/

public section

namespace Papers.arxiv_1904_12229

open TauCeti TauCeti.Toric

/-! ### 1. Binary Product Fan `ℙ^n × ℙ^m` and `r`-Fold Multiprojective Fan -/

section MultiprojectiveSpace

/-- The binary product fan of `ℙ^n × ℙ^m` built directly via `TauCeti.Toric.Fan.prod`. -/
noncomputable def projSpaceProdFan (n m : ℕ) :
    Fan (((Int.castAddHom ℝ).compLeft (Fin n)).prodMap ((Int.castAddHom ℝ).compLeft (Fin m))) :=
  Fan.prod
    (Fan.projectiveSpace (Pi.basisFun ℤ (Fin n)) (isIntegralLattice_intCast n))
    (Fan.projectiveSpace (Pi.basisFun ℤ (Fin m)) (isIntegralLattice_intCast m))

/-- Definitional unfolding of `projSpaceProdFan n m`. -/
theorem projSpaceProdFan_def (n m : ℕ) : projSpaceProdFan n m =
    Fan.prod (Fan.projectiveSpace (Pi.basisFun ℤ (Fin n)) (isIntegralLattice_intCast n))
      (Fan.projectiveSpace (Pi.basisFun ℤ (Fin m)) (isIntegralLattice_intCast m)) := by rfl

/-- `projSpaceProdFan n m` is complete. -/
theorem isComplete_projSpaceProdFan (n m : ℕ) : (projSpaceProdFan n m).IsComplete := by
  rw [projSpaceProdFan_def]
  exact Fan.IsComplete.prod _ _ (Fan.isComplete_projectiveSpace _ _)
    (Fan.isComplete_projectiveSpace _ _)

/-- `projSpaceProdFan n m` is regular (smooth). -/
theorem isRegular_projSpaceProdFan (n m : ℕ) : (projSpaceProdFan n m).IsRegular := by
  rw [projSpaceProdFan_def]
  exact Fan.IsRegular.prod _ _ (Fan.isRegular_projectiveSpace _ _)
    (Fan.isRegular_projectiveSpace _ _)

/-- `projSpaceProdFan n m` is simplicial. -/
theorem isSimplicial_projSpaceProdFan (n m : ℕ) : (projSpaceProdFan n m).IsSimplicial :=
  (isRegular_projSpaceProdFan n m).isSimplicial

/-- The cocharacter lattice `∏_{k : Fin r} (Fin (dims k) → ℤ)` of `ℙ^{n_1} × ⋯ × ℙ^{n_r}`. -/
abbrev MultiprojLattice {r : ℕ} (dims : Fin r → ℕ) : Type := ∀ k : Fin r, Fin (dims k) → ℤ

/-- The real vector space `∏_{k : Fin r} (Fin (dims k) → ℝ)` of `ℙ^{n_1} × ⋯ × ℙ^{n_r}`. -/
abbrev MultiprojSpace {r : ℕ} (dims : Fin r → ℕ) : Type := ∀ k : Fin r, Fin (dims k) → ℝ

/-- The standard integral lattice embedding `MultiprojLattice dims →+ MultiprojSpace dims`. -/
def multiprojLatticeMap {r : ℕ} (dims : Fin r → ℕ) :
    MultiprojLattice dims →+ MultiprojSpace dims where
  toFun x k j := (x k j : ℝ)
  map_zero' := by ext k j; simp
  map_add' _ _ := by ext k j; simp

/-- Evaluation of `multiprojLatticeMap dims` at `(k, j)`. -/
@[simp, grind =] theorem multiprojLatticeMap_apply {r : ℕ} (dims : Fin r → ℕ)
    (x : MultiprojLattice dims) (k : Fin r) (j : Fin (dims k)) :
    multiprojLatticeMap dims x k j = (x k j : ℝ) := by rfl

/-- `multiprojLatticeMap dims` is an integral lattice. -/
theorem isIntegralLattice_multiprojLatticeMap {r : ℕ} (dims : Fin r → ℕ) :
    IsIntegralLattice (multiprojLatticeMap dims) := by
  classical
  refine isIntegralLattice_of_basis (Pi.basis fun k : Fin r ↦ Pi.basisFun ℤ (Fin (dims k)))
    (Pi.basis fun k : Fin r ↦ Pi.basisFun ℝ (Fin (dims k))) fun p ↦ ?_
  ext k j; simp only [Pi.basis_apply, multiprojLatticeMap_apply]
  by_cases hk : k = p.1
  · subst hk; simp [Pi.single_apply, apply_ite]
  · simp [Pi.single_eq_of_ne hk]

/-- The `(k, j)`-th ray generator of `ℙ^{n_1} × ⋯ × ℙ^{n_r}`. -/
noncomputable def multiprojGenerator {r : ℕ} (dims : Fin r → ℕ)
    (p : (k : Fin r) × Option (Fin (dims k))) : MultiprojLattice dims :=
  Pi.single p.1 (projectiveSpaceGenerator (Pi.basisFun ℤ (Fin (dims p.1))) p.2)

/-- Definitional unfolding of `multiprojGenerator dims p`. -/
theorem multiprojGenerator_def {r : ℕ} (dims : Fin r → ℕ)
    (p : (k : Fin r) × Option (Fin (dims k))) : multiprojGenerator dims p =
      Pi.single p.1 (projectiveSpaceGenerator (Pi.basisFun ℤ (Fin (dims p.1))) p.2) := by rfl

/-- Within each factor `k`, the `dims k + 1` ray generators sum to `0`. -/
theorem sum_multiprojGenerator {r : ℕ} (dims : Fin r → ℕ) (k : Fin r) :
    ∑ j : Option (Fin (dims k)), multiprojGenerator dims ⟨k, j⟩ = 0 := by
  have hs : (∑ j : Option (Fin (dims k)), multiprojGenerator dims ⟨k, j⟩) =
      Pi.single k (∑ j, projectiveSpaceGenerator (Pi.basisFun ℤ (Fin (dims k))) j) := by
    ext k' l; rw [Finset.sum_apply, Finset.sum_apply]
    by_cases hk : k' = k
    · subst hk; simp [multiprojGenerator_def, Finset.sum_apply]
    · simp [multiprojGenerator_def, Pi.single_eq_of_ne hk]
  rw [hs, sum_projectiveSpaceGenerator, Pi.single_zero]

/-- Product cone in `MultiprojSpace dims` indexed by `S : ∀ k, Set (Option (Fin (dims k)))`. -/
noncomputable def multiprojCone {r : ℕ} (dims : Fin r → ℕ)
    (S : ∀ k : Fin r, Set (Option (Fin (dims k)))) : PointedCone ℝ (MultiprojSpace dims) :=
  PointedCone.hull ℝ {x | ∃ (k : Fin r) (j : Option (Fin (dims k))), j ∈ S k ∧
    multiprojLatticeMap dims (multiprojGenerator dims ⟨k, j⟩) = x}

/-- Definitional unfolding of `multiprojCone dims S`. -/
theorem multiprojCone_def {r : ℕ} (dims : Fin r → ℕ)
    (S : ∀ k : Fin r, Set (Option (Fin (dims k)))) : multiprojCone dims S = PointedCone.hull ℝ
      {x | ∃ (k : Fin r) (j : Option (Fin (dims k))), j ∈ S k ∧
        multiprojLatticeMap dims (multiprojGenerator dims ⟨k, j⟩) = x} := by rfl

private lemma multiprojLatticeMap_generator_apply {r : ℕ} (dims : Fin r → ℕ)
    (p : (k : Fin r) × Option (Fin (dims k))) (k : Fin r) :
    multiprojLatticeMap dims (multiprojGenerator dims p) k =
      if h : k = p.1 then h ▸ ((Int.castAddHom ℝ).compLeft (Fin (dims p.1))
        (projectiveSpaceGenerator (Pi.basisFun ℤ (Fin (dims p.1))) p.2)) else 0 := by
  ext j; by_cases h : k = p.1
  · subst h; simp [multiprojGenerator_def]
  · simp [multiprojGenerator_def, h]

/-- A point belongs to `multiprojCone dims S` iff each `k`-th component belongs to the `k`-th
projective space cone `projectiveSpaceCone _ _ (S k)`. -/
theorem mem_multiprojCone_iff {r : ℕ} (dims : Fin r → ℕ)
    (S : ∀ k : Fin r, Set (Option (Fin (dims k)))) {x : MultiprojSpace dims} :
    x ∈ multiprojCone dims S ↔ ∀ k : Fin r, x k ∈ projectiveSpaceCone
      (Pi.basisFun ℤ (Fin (dims k))) ((Int.castAddHom ℝ).compLeft (Fin (dims k))) (S k) := by
  classical
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · let C : PointedCone ℝ (MultiprojSpace dims) :=
      { carrier := {y | ∀ k : Fin r, y k ∈ projectiveSpaceCone (Pi.basisFun ℤ (Fin (dims k)))
          ((Int.castAddHom ℝ).compLeft (Fin (dims k))) (S k)}
        zero_mem' := fun _ ↦ Submodule.zero_mem _
        add_mem' := fun hy₁ hy₂ k ↦ Submodule.add_mem _ (hy₁ k) (hy₂ k)
        smul_mem' := fun c _ hy k ↦ Submodule.smul_mem _ c (hy k) }
    have hle : multiprojCone dims S ≤ C := by
      rw [multiprojCone_def, Submodule.span_le]
      rintro _ ⟨k₀, j, hj, rfl⟩ k
      rw [multiprojLatticeMap_generator_apply]
      by_cases hk : k = k₀
      · subst hk; simp only [↓reduceDIte, projectiveSpaceCone_def]
        exact PointedCone.subset_hull (Set.mem_image_of_mem _ (Set.mem_image_of_mem _ hj))
      · simp only [hk, ↓reduceDIte]; exact Submodule.zero_mem _
    exact hle hx
  · have hsum : x = ∑ k : Fin r, Pi.single k (x k) := by
      ext k j; rw [Finset.sum_apply, Finset.sum_apply, Finset.sum_eq_single k]
      · simp
      · intro k' _ hkk; simp [Pi.single_eq_of_ne hkk.symm]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    rw [hsum]; refine Submodule.sum_mem _ fun k _ ↦ ?_
    have hxk := hx k; rw [projectiveSpaceCone_def] at hxk
    refine Submodule.span_induction (fun y hy ↦ ?_) (by simp)
      (fun _ _ _ _ hy₁ hy₂ ↦ by rw [Pi.single_add]; exact Submodule.add_mem _ hy₁ hy₂)
      (fun c _ _ hy ↦ by rw [Pi.single_smul]; exact Submodule.smul_mem _ c hy) hxk
    obtain ⟨_, ⟨j, hj, rfl⟩, rfl⟩ := hy
    have hgen : Pi.single k (((Int.castAddHom ℝ).compLeft (Fin (dims k)))
        (projectiveSpaceGenerator (Pi.basisFun ℤ (Fin (dims k))) j)) =
        multiprojLatticeMap dims (multiprojGenerator dims ⟨k, j⟩) := by
      ext k' l; by_cases hk : k' = k
      · subst hk; simp [multiprojGenerator_def]
      · simp [multiprojGenerator_def, Pi.single_eq_of_ne hk]
    rw [hgen, multiprojCone_def]; exact PointedCone.subset_hull ⟨k, j, hj, rfl⟩

/-- Intersection of two cones of `multiprojectiveFan` is the cone of their componentwise
intersections. -/
theorem multiprojCone_inf {r : ℕ} (dims : Fin r → ℕ)
    {S T : ∀ k : Fin r, Set (Option (Fin (dims k)))}
    (_hS : ∀ k, S k ≠ Set.univ) (_hT : ∀ k, T k ≠ Set.univ) :
    multiprojCone dims S ⊓ multiprojCone dims T = multiprojCone dims (fun k ↦ S k ∩ T k) := by
  ext x; simp only [Submodule.mem_inf, mem_multiprojCone_iff, ← forall_and]
  exact forall_congr' fun k ↦ by
    rw [← projectiveSpaceCone_inf (Pi.basisFun ℤ (Fin (dims k)))
      ((isIntegralLattice_intCast (dims k)).linearIndependent_basis _)]; rfl

private lemma exists_basis_factor_projective {m : ℕ} (j₀ : Option (Fin m)) :
    ∃ (b : Module.Basis (Fin m) ℤ (Fin m → ℤ)) (g : Fin m → Option (Fin m)),
      (∀ l, projectiveSpaceGenerator (Pi.basisFun ℤ (Fin m)) (g l) = b l) ∧
        {j₀}ᶜ ⊆ Set.range g := by
  classical
  cases j₀ with
  | none =>
    refine ⟨Pi.basisFun ℤ (Fin m), some, fun _ ↦ projectiveSpaceGenerator_some _ _, fun s hs ↦ ?_⟩
    cases s with | none => exact absurd rfl hs | some l => exact ⟨l, rfl⟩
  | some l =>
    let u : Fin m → ℤ := Pi.single l 1 + ∑ s : Fin m, Pi.single s 1
    let L : (Fin m → ℤ) →ₗ[ℤ] (Fin m → ℤ) :=
      { toFun := fun v ↦ v - v l • u
        map_add' := fun _ _ ↦ by simp only [Pi.add_apply, add_smul]; abel
        map_smul' := fun _ _ ↦ by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_sub, mul_smul] }
    have hu_l : u l = 2 := by simp [u, Pi.single_apply, one_add_one_eq_two]
    have hinv : Function.Involutive L := fun v ↦ by
      ext s; simp only [L, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul, hu_l]; ring
    refine ⟨(Pi.basisFun ℤ (Fin m)).map (LinearEquiv.ofInvolutive L hinv),
      fun s ↦ if s = l then none else some s, fun s ↦ ?_, fun x hx ↦ ?_⟩
    · rw [Module.Basis.map_apply, LinearEquiv.coe_ofInvolutive]
      by_cases hs : s = l
      · subst hs; ext t
        simp [L, u, projectiveSpaceGenerator_none, Pi.basisFun_apply, Pi.single_apply,
          Finset.sum_apply]
      · simp only [hs, ↓reduceIte, projectiveSpaceGenerator_some]; ext t
        simp [L, Pi.basisFun_apply, Pi.single_eq_of_ne (Ne.symm hs)]
    · cases x with
      | none => exact ⟨l, by simp⟩
      | some s => exact ⟨s, by simp [show s ≠ l from fun h ↦ hx (by simp [h])]⟩

private lemma exists_multiproj_basis_of_proper {r : ℕ} (dims : Fin r → ℕ)
    {S : ∀ k : Fin r, Set (Option (Fin (dims k)))} (hS : ∀ k, S k ≠ Set.univ) :
    ∃ (B : Module.Basis ((k : Fin r) × Fin (dims k)) ℤ (MultiprojLattice dims))
      (g : ∀ k : Fin r, Fin (dims k) → Option (Fin (dims k))),
      ∀ (W : ∀ k : Fin r, Set (Option (Fin (dims k)))), (∀ k, W k ⊆ S k) →
        multiprojCone dims W = PointedCone.hull ℝ
          ((fun p ↦ multiprojLatticeMap dims (B p)) '' {p | g p.1 p.2 ∈ W p.1}) := by
  classical
  have hex (k : Fin r) : ∃ (b : Module.Basis (Fin (dims k)) ℤ (Fin (dims k) → ℤ))
      (g : Fin (dims k) → Option (Fin (dims k))),
      (∀ l, projectiveSpaceGenerator (Pi.basisFun ℤ (Fin (dims k))) (g l) = b l) ∧
        S k ⊆ Set.range g := by
    obtain ⟨j₀, hj₀⟩ := (Set.ne_univ_iff_exists_notMem (S k)).1 (hS k)
    obtain ⟨b, g, hbg, hg⟩ := exists_basis_factor_projective j₀
    exact ⟨b, g, hbg, fun s hs ↦ hg fun h ↦ hj₀ (Set.mem_singleton_iff.1 h ▸ hs)⟩
  choose b g hbg hg using hex
  refine ⟨Pi.basis b, g, fun W hWS ↦ ?_⟩
  rw [multiprojCone_def]; congr 1; ext x; simp only [Set.mem_ofPred_eq, Set.mem_image, Sigma.exists]
  refine ⟨fun ⟨k, j, hjW, h⟩ ↦ ?_, fun ⟨k, l, hlW, h⟩ ↦ ⟨k, g k l, hlW, ?_⟩⟩
  · obtain ⟨l, rfl⟩ := hg k (hWS k hjW)
    exact ⟨k, l, hjW, by simpa [Pi.basis_apply, multiprojGenerator_def, hbg] using h⟩
  · simpa [Pi.basis_apply, multiprojGenerator_def, hbg] using h

/-- Every cone of `multiprojectiveFan` (`∀ k, S k ≠ Set.univ`) is regular. -/
theorem isRegularCone_multiprojCone {r : ℕ} (dims : Fin r → ℕ)
    {S : ∀ k : Fin r, Set (Option (Fin (dims k)))} (hS : ∀ k, S k ≠ Set.univ) :
    IsRegularCone (multiprojLatticeMap dims) (multiprojCone dims S) := by
  obtain ⟨B, _, hcone⟩ := exists_multiproj_basis_of_proper dims hS
  rw [hcone S (fun _ ↦ Set.Subset.rfl), ← Set.image_image]
  exact isRegularCone_hull_image_basis (isIntegralLattice_multiprojLatticeMap dims) B _

/-- The `r`-fold multiprojective fan of `ℙ^{n_1} × ⋯ × ℙ^{n_r}`. -/
noncomputable def multiprojectiveFan {r : ℕ} (dims : Fin r → ℕ) :
    Fan (multiprojLatticeMap dims) where
  lattice := isIntegralLattice_multiprojLatticeMap dims
  cones := multiprojCone dims '' {S | ∀ k, S k ≠ Set.univ}
  finite_cones := Set.toFinite _
  isToricCone := by rintro _ ⟨S, hS, rfl⟩; exact (isRegularCone_multiprojCone dims hS).toIsToricCone
  mem_of_isFaceOf := by
    rintro _ τ ⟨S, hS, rfl⟩ hτ
    refine ⟨fun k ↦ {j | j ∈ S k ∧ multiprojLatticeMap dims (multiprojGenerator dims ⟨k, j⟩) ∈ τ},
      fun k ↦ (Set.ne_univ_iff_exists_notMem _).2 ?_, ?_⟩
    · obtain ⟨j₀, hj₀⟩ := (Set.ne_univ_iff_exists_notMem (S k)).1 (hS k)
      exact ⟨j₀, fun h ↦ hj₀ h.1⟩
    refine Eq.trans ?_ (hτ.eq_hull_inter_of_eq_hull (multiprojCone_def dims S)).symm
    rw [multiprojCone_def]; congr 1; ext x; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
    exact ⟨fun ⟨k, j, ⟨hjS, hjτ⟩, hjx⟩ ↦ ⟨⟨k, j, hjS, hjx⟩, hjx ▸ hjτ⟩,
      fun ⟨⟨k, j, hjS, hjx⟩, hxτ⟩ ↦ ⟨k, j, ⟨hjS, hjx.symm ▸ hxτ⟩, hjx⟩⟩
  inf_isFaceOf_left := by
    rintro _ _ ⟨S, hS, rfl⟩ ⟨T, hT, rfl⟩
    rw [multiprojCone_inf dims hS hT]
    obtain ⟨B, g, hcone⟩ := exists_multiproj_basis_of_proper dims hS
    rw [hcone (fun k ↦ S k ∩ T k) (fun _ ↦ Set.inter_subset_left), hcone S (fun _ ↦ Set.Subset.rfl)]
    let U : Set ((k : Fin r) × Fin (dims k)) := {p | g p.1 p.2 ∈ S p.1}
    have hli : LinearIndepOn ℝ (fun p ↦ multiprojLatticeMap dims (B p)) U :=
      ((isIntegralLattice_multiprojLatticeMap dims).linearIndependent_basis B).linearIndepOn _
    have h := PointedCone.isFaceOf_hull_image hli
      (C := PointedCone.hull ℝ ((fun p ↦ multiprojLatticeMap dims (B p)) '' U))
      (by rw [Set.image_eq_range]) {p : U | g p.1.1 p.1.2 ∈ S p.1.1 ∩ T p.1.1}
    convert h using 2; ext x
    simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists, U]
    exact ⟨fun ⟨p, hp, hpx⟩ ↦ ⟨p, hp.1, hp, hpx⟩, fun ⟨p, _, hp, hpx⟩ ↦ ⟨p, hp, hpx⟩⟩

/-- Membership in `(multiprojectiveFan dims).cones`. -/
@[simp, grind =] theorem mem_multiprojectiveFan_cones {r : ℕ} (dims : Fin r → ℕ)
    {σ : PointedCone ℝ (MultiprojSpace dims)} : σ ∈ (multiprojectiveFan dims).cones ↔
      ∃ S : ∀ k : Fin r, Set (Option (Fin (dims k))),
        (∀ k, S k ≠ Set.univ) ∧ multiprojCone dims S = σ := by rfl

/-- `multiprojectiveFan dims` is complete. -/
theorem isComplete_multiprojectiveFan {r : ℕ} (dims : Fin r → ℕ) :
    (multiprojectiveFan dims).IsComplete := by
  rw [Fan.isComplete_iff]; intro x
  have hex (k : Fin r) : ∃ S : Set (Option (Fin (dims k))), S ≠ Set.univ ∧
      x k ∈ projectiveSpaceCone (Pi.basisFun ℤ (Fin (dims k)))
        ((Int.castAddHom ℝ).compLeft (Fin (dims k))) S := by
    obtain ⟨σ, hσ, hxσ⟩ := (Fan.isComplete_iff _).1
      (Fan.isComplete_projectiveSpace (Pi.basisFun ℤ (Fin (dims k)))
        (isIntegralLattice_intCast (dims k))) (x k)
    obtain ⟨S, hS, rfl⟩ := (Fan.mem_projectiveSpace_cones _ _).1 hσ; exact ⟨S, hS, hxσ⟩
  choose S hS hxS using hex
  exact ⟨multiprojCone dims S, (mem_multiprojectiveFan_cones dims).2 ⟨S, hS, rfl⟩,
    (mem_multiprojCone_iff dims S).2 hxS⟩

/-- `multiprojectiveFan dims` is regular (smooth). -/
theorem isRegular_multiprojectiveFan {r : ℕ} (dims : Fin r → ℕ) :
    (multiprojectiveFan dims).IsRegular := by
  rw [Fan.isRegular_iff]; intro σ hσ
  obtain ⟨S, hS, rfl⟩ := (mem_multiprojectiveFan_cones dims).1 hσ
  exact isRegularCone_multiprojCone dims hS

/-- `multiprojectiveFan dims` is simplicial. -/
theorem isSimplicial_multiprojectiveFan {r : ℕ} (dims : Fin r → ℕ) :
    (multiprojectiveFan dims).IsSimplicial := (isRegular_multiprojectiveFan dims).isSimplicial

/-! ### 2. Ray Bijection and Primitive Ray Generators -/

/-- Every ray generator `multiprojGenerator dims ⟨k, j⟩` is primitive when `1 ≤ dims k`. -/
theorem isPrimitive_multiprojGenerator {r : ℕ} {dims : Fin r → ℕ}
    (hdims : ∀ k, 1 ≤ dims k) (p : (k : Fin r) × Option (Fin (dims k))) :
    IsPrimitive (multiprojGenerator dims p) := by
  rcases p with ⟨k, j⟩; cases j with
  | none =>
    let l₀ : Fin (dims k) := ⟨0, hdims k⟩
    refine isPrimitive_def.2 ⟨
      { toFun := fun x ↦ -x k l₀
        map_add' := fun _ _ ↦ by simp; ring
        map_smul' := fun _ _ ↦ by simp }, ?_⟩
    simp [multiprojGenerator_def, projectiveSpaceGenerator_none, l₀, Pi.basisFun_apply,
      Pi.single_apply, Finset.sum_apply]
  | some l =>
    refine isPrimitive_def.2 ⟨
      { toFun := fun x ↦ x k l
        map_add' := fun _ _ ↦ by simp
        map_smul' := fun _ _ ↦ by simp }, ?_⟩
    simp [multiprojGenerator_def, projectiveSpaceGenerator_some, Pi.basisFun_apply]

private theorem multiprojGenerator_injective {r : ℕ} {dims : Fin r → ℕ}
    (hdims : ∀ k, 1 ≤ dims k) : Function.Injective (multiprojGenerator dims) := by
  rintro ⟨k₁, j₁⟩ ⟨k₂, j₂⟩ h
  have hk : k₁ = k₂ := by
    by_contra hne
    apply (isPrimitive_multiprojGenerator hdims ⟨k₁, j₁⟩).ne_zero
    ext k l; by_cases hk1 : k = k₁
    · subst hk1; simpa [multiprojGenerator_def, Pi.single_eq_of_ne hne] using
        congrFun (congrFun h k) l
    · simp [multiprojGenerator_def, Pi.single_eq_of_ne hk1]
  subst hk; congr 1
  have h1 := congrFun h k₁; simp only [multiprojGenerator_def, Pi.single_eq_same] at h1
  cases j₁ with
  | none =>
    cases j₂ with
    | none => rfl
    | some l₂ =>
      have hl := congrFun h1 l₂
      simp [projectiveSpaceGenerator_none, projectiveSpaceGenerator_some, Pi.basisFun_apply,
        Finset.sum_apply, Pi.single_apply] at hl
  | some l₁ =>
    cases j₂ with
    | none =>
      have hl := congrFun h1 l₁
      simp [projectiveSpaceGenerator_none, projectiveSpaceGenerator_some, Pi.basisFun_apply,
        Finset.sum_apply, Pi.single_apply] at hl
    | some l₂ =>
      congr 1; by_cases h12 : l₁ = l₂
      · exact h12
      · have hl := congrFun h1 l₁
        simp [projectiveSpaceGenerator_some, Pi.basisFun_apply, Pi.single_eq_same,
          Pi.single_eq_of_ne h12] at hl

/-- The `(k, j)`-th ray of `multiprojectiveFan dims` when `∀ k, 1 ≤ dims k`. -/
noncomputable def multiprojectiveRay {r : ℕ} {dims : Fin r → ℕ}
    (hdims : ∀ k, 1 ≤ dims k) (p : (k : Fin r) × Option (Fin (dims k))) :
    (multiprojectiveFan dims).Ray :=
  let S : ∀ k : Fin r, Set (Option (Fin (dims k))) :=
    fun k ↦ {j | (⟨k, j⟩ : (i : Fin r) × Option (Fin (dims i))) = p}
  ⟨⟨PointedCone.hull ℝ {multiprojLatticeMap dims (multiprojGenerator dims p)},
    (mem_multiprojectiveFan_cones dims).2 ⟨S, fun k ↦ by
      refine (Set.ne_univ_iff_exists_notMem _).2 ?_
      by_cases hk : k = p.1
      · rcases p with ⟨k₀, j₀⟩; dsimp at hk; subst hk
        cases j₀ with
        | none => exact ⟨some ⟨0, hdims k⟩, fun h ↦ by cases h⟩
        | some _ => exact ⟨none, fun h ↦ by cases h⟩
      · exact ⟨none, fun h ↦ hk (congrArg Sigma.fst h)⟩, by
      rw [multiprojCone_def]; congr 1; ext x
      simp only [Set.mem_ofPred_eq, S, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, _, hjp, hx⟩ ↦
          hx ▸ congrArg (multiprojLatticeMap dims ∘ multiprojGenerator dims) hjp,
        fun hx ↦ ⟨p.1, p.2, rfl, hx.symm⟩⟩⟩⟩,
    PointedCone.finrank_span_coe_hull_singleton fun h0 ↦
      (isPrimitive_multiprojGenerator hdims p).ne_zero
        ((isIntegralLattice_multiprojLatticeMap dims).injective (by simpa using h0))⟩

/-- Cone underlying `multiprojectiveRay hdims p`. -/
@[simp, grind =] theorem toCone_multiprojectiveRay {r : ℕ} {dims : Fin r → ℕ}
    (hdims : ∀ k, 1 ≤ dims k) (p : (k : Fin r) × Option (Fin (dims k))) :
    (multiprojectiveRay hdims p).toCone.1 =
      PointedCone.hull ℝ {multiprojLatticeMap dims (multiprojGenerator dims p)} := by rfl

/-- Primitive ray generator of `multiprojectiveRay hdims p`. -/
@[simp, grind =] theorem rayGenerator_multiprojectiveRay {r : ℕ} {dims : Fin r → ℕ}
    (hdims : ∀ k, 1 ≤ dims k) (p : (k : Fin r) × Option (Fin (dims k))) :
    (multiprojectiveFan dims).rayGenerator (multiprojectiveRay hdims p) =
      multiprojGenerator dims p := by
  rw [Fan.rayGenerator_def]; symm
  refine (isPrimitiveGenerator_iff.2
    ⟨?_, isPrimitive_multiprojGenerator hdims p⟩).eq_primitiveGenerator
    (multiprojectiveFan dims).lattice
    ((multiprojectiveFan dims).isToricCone (multiprojectiveRay hdims p).toCone.2)
  change multiprojLatticeMap dims (multiprojGenerator dims p) ∈
    ((multiprojectiveRay hdims p).toToricRay (multiprojectiveFan dims)
      (multiprojectiveRay hdims p).toCone le_rfl).toPointedCone
  rw [Fan.Ray.toPointedCone_toToricRay, toCone_multiprojectiveRay]
  exact PointedCone.subset_hull (Set.mem_singleton _)

/-- Canonical bijection `((k : Fin r) × Option (Fin (dims k))) ≃ (multiprojectiveFan dims).Ray`. -/
noncomputable def multiprojectiveRayEquiv {r : ℕ} {dims : Fin r → ℕ}
    (hdims : ∀ k, 1 ≤ dims k) :
    ((k : Fin r) × Option (Fin (dims k))) ≃ (multiprojectiveFan dims).Ray :=
  Equiv.ofBijective (multiprojectiveRay hdims)
    ⟨fun p q hpq ↦ multiprojGenerator_injective hdims (by
        simpa only [rayGenerator_multiprojectiveRay] using
          congrArg (multiprojectiveFan dims).rayGenerator hpq),
      fun ρ ↦ by
        obtain ⟨S, _, hScone⟩ := (mem_multiprojectiveFan_cones dims).1 ρ.toCone.2
        have hex_ne : ∃ k : Fin r, (S k).Nonempty := by
          by_contra! hall
          have hemp : {x | ∃ (k : Fin r) (j : Option (Fin (dims k))), j ∈ S k ∧
              multiprojLatticeMap dims (multiprojGenerator dims ⟨k, j⟩) = x} = ∅ :=
            Set.eq_empty_iff_forall_notMem.2 fun _ ⟨k, j, hj, _⟩ ↦
              Set.not_nonempty_iff_eq_empty.2 (hall k) ⟨j, hj⟩
          exact (Fan.Ray.toCone_ne_bot _ ρ
            (by rw [← hScone, multiprojCone_def, hemp]; exact Submodule.span_empty)).elim
        obtain ⟨k₀, j₀, hj₀⟩ := hex_ne
        let v := multiprojLatticeMap dims (multiprojGenerator dims ⟨k₀, j₀⟩)
        have hv_mem : v ∈ ρ.toCone.1 := by
          rw [← hScone, multiprojCone_def]; exact PointedCone.subset_hull ⟨k₀, j₀, hj₀, rfl⟩
        have hv_ne : v ≠ 0 := fun h0 ↦
          (isPrimitive_multiprojGenerator hdims ⟨k₀, j₀⟩).ne_zero
            ((isIntegralLattice_multiprojLatticeMap dims).injective (by simpa [v] using h0))
        have heq := (ρ.toToricRay (multiprojectiveFan dims) ρ.toCone le_rfl).eq_hull_singleton
          (by rw [Fan.Ray.toPointedCone_toToricRay]
              exact ((multiprojectiveFan dims).isToricCone ρ.toCone.2).salient)
          (show v ∈ ((ρ.toToricRay (multiprojectiveFan dims) ρ.toCone le_rfl).toPointedCone) by
            rw [Fan.Ray.toPointedCone_toToricRay]; exact hv_mem) hv_ne
        rw [Fan.Ray.toPointedCone_toToricRay, ← toCone_multiprojectiveRay hdims ⟨k₀, j₀⟩] at heq
        exact ⟨⟨k₀, j₀⟩, Subtype.ext (Subtype.ext heq.symm)⟩⟩

/-- Cone underlying `multiprojectiveRayEquiv hdims p`. -/
@[simp, grind =] theorem toCone_multiprojectiveRayEquiv {r : ℕ} {dims : Fin r → ℕ}
    (hdims : ∀ k, 1 ≤ dims k) (p : (k : Fin r) × Option (Fin (dims k))) :
    (multiprojectiveRayEquiv hdims p).toCone.1 =
      PointedCone.hull ℝ {multiprojLatticeMap dims (multiprojGenerator dims p)} :=
  toCone_multiprojectiveRay hdims p

/-- The primitive ray generator of the `(k, j)`-th ray of `multiprojectiveFan dims`. -/
@[simp, grind =] theorem rayGenerator_multiprojectiveRayEquiv {r : ℕ} {dims : Fin r → ℕ}
    (hdims : ∀ k, 1 ≤ dims k) (p : (k : Fin r) × Option (Fin (dims k))) :
    (multiprojectiveFan dims).rayGenerator (multiprojectiveRayEquiv hdims p) =
      multiprojGenerator dims p := rayGenerator_multiprojectiveRay hdims p

/-! ### 3. Class-Group Isomorphism, Effective Multidegrees, and Irrelevant Locus -/

private noncomputable def multiprojectiveDegreeHom {r : ℕ} {dims : Fin r → ℕ}
    (hdims : ∀ k, 1 ≤ dims k) : ((multiprojectiveFan dims).Ray →₀ ℤ) →+ (Fin r → ℤ) where
  toFun D k := ∑ j : Option (Fin (dims k)), D (multiprojectiveRayEquiv hdims ⟨k, j⟩)
  map_zero' := by ext k; simp
  map_add' _ _ := by ext k; simp [Finset.sum_add_distrib]

/-- Class-group isomorphism `Cl(ℙ^{n_1} × ⋯ × ℙ^{n_r}) ≃+ ℤ^r` sending `[D_{k,j}] ↦ e_k`. -/
noncomputable def multiprojectiveClassGroupEquiv {r : ℕ} {dims : Fin r → ℕ}
    (hdims : ∀ k, 1 ≤ dims k) : (multiprojectiveFan dims).ToricClassGroup ≃+ (Fin r → ℤ) :=
  AddEquiv.ofBijective
    ((multiprojectiveFan dims).liftToricClassGroup (multiprojectiveDegreeHom hdims) fun m ↦ by
      ext k
      simp only [multiprojectiveDegreeHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
        Fan.principalDivisorHom_apply, rayGenerator_multiprojectiveRayEquiv, Pi.zero_apply]
      rw [← map_sum, sum_multiprojGenerator, map_zero])
    ⟨by
      rw [injective_iff_map_eq_zero]; intro c hc
      obtain ⟨D, rfl⟩ := (multiprojectiveFan dims).toToricClassGroup_surjective c
      rw [Fan.liftToricClassGroup_toToricClassGroup] at hc
      let m : MultiprojLattice dims →+ ℤ :=
        { toFun := fun x ↦ ∑ k, ∑ l, x k l * D (multiprojectiveRayEquiv hdims ⟨k, some l⟩)
          map_zero' := by simp
          map_add' := fun _ _ ↦ by simp [add_mul, Finset.sum_add_distrib] }
      rw [Fan.toToricClassGroup_eq_zero_iff]; refine ⟨m, Finsupp.ext fun ρ ↦ ?_⟩
      obtain ⟨⟨k, j⟩, rfl⟩ := (multiprojectiveRayEquiv hdims).surjective ρ
      rw [Fan.principalDivisorHom_apply, rayGenerator_multiprojectiveRayEquiv]
      cases j with
      | some l =>
        rw [multiprojGenerator_def, projectiveSpaceGenerator_some, Pi.basisFun_apply]
        dsimp only [m, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
        rw [Finset.sum_eq_single k]
        · rw [Pi.single_eq_same, Finset.sum_eq_single l]
          · simp
          · intro l' _ hll; simp [Pi.single_eq_of_ne hll]
          · intro hl; exact absurd (Finset.mem_univ l) hl
        · intro k' _ hkk; simp [Pi.single_eq_of_ne hkk]
        · intro hk; exact absurd (Finset.mem_univ k) hk
      | none =>
        have hsum_k : D (multiprojectiveRayEquiv hdims ⟨k, none⟩) +
            ∑ l, D (multiprojectiveRayEquiv hdims ⟨k, some l⟩) = 0 := by
          simpa [multiprojectiveDegreeHom, Fintype.sum_option] using congrFun hc k
        rw [multiprojGenerator_def, projectiveSpaceGenerator_none]
        dsimp only [m, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
        rw [Finset.sum_eq_single k]
        · simp only [Pi.single_eq_same, Pi.neg_apply, Finset.sum_apply, Pi.basisFun_apply,
            Pi.single_apply, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, neg_mul, one_mul,
            Finset.sum_neg_distrib]; linarith
        · intro k' _ hkk; simp [Pi.single_eq_of_ne hkk]
        · intro hk; exact absurd (Finset.mem_univ k) hk,
    fun w ↦ by
      refine ⟨(multiprojectiveFan dims).toToricClassGroup
        (∑ k, w k • (multiprojectiveFan dims).primeDivisor
          (multiprojectiveRayEquiv hdims ⟨k, none⟩)), ?_⟩
      rw [Fan.liftToricClassGroup_toToricClassGroup]; ext k
      dsimp only [multiprojectiveDegreeHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      rw [Fintype.sum_option]
      have h0 : (∑ l : Fin (dims k), (∑ k', w k' • (multiprojectiveFan dims).primeDivisor
          (multiprojectiveRayEquiv hdims ⟨k', none⟩))
          (multiprojectiveRayEquiv hdims ⟨k, some l⟩)) = 0 :=
        Finset.sum_eq_zero fun l _ ↦ by
          rw [Finset.sum_apply']
          exact Finset.sum_eq_zero fun k' _ ↦ by
            rw [Finsupp.smul_apply, Fan.primeDivisor_apply_of_ne _
              ((multiprojectiveRayEquiv hdims).injective.ne (fun h ↦ by cases h)), smul_zero]
      rw [h0, add_zero, Finset.sum_apply', Finset.sum_eq_single k]
      · simp
      · intro k' _ hkk
        rw [Finsupp.smul_apply, Fan.primeDivisor_apply_of_ne _
          ((multiprojectiveRayEquiv hdims).injective.ne
            (fun h ↦ hkk (congrArg Sigma.fst h).symm)), smul_zero]
      · intro hk; exact absurd (Finset.mem_univ k) hk⟩

/-- Action of `multiprojectiveClassGroupEquiv hdims` on a Weil divisor class `[D]`. -/
@[simp, grind =] theorem multiprojectiveClassGroupEquiv_toToricClassGroup
    {r : ℕ} {dims : Fin r → ℕ} (hdims : ∀ k, 1 ≤ dims k)
    (D : (multiprojectiveFan dims).Ray →₀ ℤ) :
    multiprojectiveClassGroupEquiv hdims ((multiprojectiveFan dims).toToricClassGroup D) =
      fun k ↦ ∑ j : Option (Fin (dims k)), D (multiprojectiveRayEquiv hdims ⟨k, j⟩) := by
  change (multiprojectiveFan dims).liftToricClassGroup (multiprojectiveDegreeHom hdims) _
    ((multiprojectiveFan dims).toToricClassGroup D) = _
  rw [Fan.liftToricClassGroup_toToricClassGroup]; rfl

/-- The `(k, j)`-th Cox coordinate variable has multidegree `Pi.single k 1` in `ℤ^r`. -/
@[grind =] theorem multiprojectiveClassGroupEquiv_coxRayWeight {r : ℕ} {dims : Fin r → ℕ}
    (hdims : ∀ k, 1 ≤ dims k) (k : Fin r) (j : Option (Fin (dims k))) :
    multiprojectiveClassGroupEquiv hdims
      ((multiprojectiveFan dims).coxRayWeight (multiprojectiveRayEquiv hdims ⟨k, j⟩)) =
      Pi.single k 1 := by
  rw [Fan.coxRayWeight_apply, multiprojectiveClassGroupEquiv_toToricClassGroup]; ext k'
  by_cases hk : k' = k
  · subst hk; rw [Pi.single_eq_same, Finset.sum_eq_single j]
    · simp
    · intro j' _ hjj
      exact Fan.primeDivisor_apply_of_ne _
        ((multiprojectiveRayEquiv hdims).injective.ne (by simp [hjj]))
    · intro hj; exact absurd (Finset.mem_univ j) hj
  · rw [Pi.single_eq_of_ne hk]
    exact Finset.sum_eq_zero fun j' _ ↦ Fan.primeDivisor_apply_of_ne _
      ((multiprojectiveRayEquiv hdims).injective.ne (fun h ↦ hk (congrArg Sigma.fst h)))

/-- Multidegree of a monomial exponent `b : (multiprojectiveFan dims).Ray →₀ ℕ` in `ℤ^r`. -/
@[grind =] theorem multiprojectiveClassGroupEquiv_coxDegreeHom {r : ℕ} {dims : Fin r → ℕ}
    (hdims : ∀ k, 1 ≤ dims k) (b : (multiprojectiveFan dims).Ray →₀ ℕ) :
    multiprojectiveClassGroupEquiv hdims ((multiprojectiveFan dims).coxDegreeHom b) =
      fun k ↦ ∑ j : Option (Fin (dims k)), (b (multiprojectiveRayEquiv hdims ⟨k, j⟩) : ℤ) := by
  rw [Fan.coxDegreeHom_apply, multiprojectiveClassGroupEquiv_toToricClassGroup]; ext k; simp

/-- Every nonzero `α`-homogeneous Cox polynomial on `ℙ^{n_1} × ⋯ × ℙ^{n_r}` has nonnegative
`k`-th multidegree component `0 ≤ multiprojectiveClassGroupEquiv hdims α k`. -/
theorem multiprojective_degree_nonneg {r : ℕ} {dims : Fin r → ℕ} (hdims : ∀ k, 1 ≤ dims k)
    (k : Fin r) {R : Type*} [CommSemiring R] {α : (multiprojectiveFan dims).ToricClassGroup}
    {P : (multiprojectiveFan dims).CoxRing R}
    (hP : P ∈ (multiprojectiveFan dims).coxHomogeneousSubmodule R α) (hP0 : P ≠ 0) :
    0 ≤ multiprojectiveClassGroupEquiv hdims α k := by
  obtain ⟨b, hb⟩ := MvPolynomial.support_nonempty.2 hP0
  rw [← (multiprojectiveFan dims).mem_coxHomogeneousSubmodule_iff.1 hP b hb,
    multiprojectiveClassGroupEquiv_coxDegreeHom]
  exact Finset.sum_nonneg fun _ _ ↦ (Nat.cast_nonneg _ : (0 : ℤ) ≤ _)

private theorem toCone_multiprojectiveRayEquiv_le_multiprojCone_iff {r : ℕ} {dims : Fin r → ℕ}
    (hdims : ∀ k, 1 ≤ dims k) {S : ∀ k : Fin r, Set (Option (Fin (dims k)))}
    (k : Fin r) (j : Option (Fin (dims k))) :
    (multiprojectiveRayEquiv hdims ⟨k, j⟩).toCone.1 ≤ multiprojCone dims S ↔ j ∈ S k := by
  rw [toCone_multiprojectiveRayEquiv, Submodule.span_le, Set.singleton_subset_iff]
  change multiprojLatticeMap dims (multiprojGenerator dims ⟨k, j⟩) ∈ multiprojCone dims S ↔ j ∈ S k
  rw [mem_multiprojCone_iff]; refine ⟨fun h ↦ ?_, fun hj k' ↦ ?_⟩
  · have hk := h k; rw [multiprojLatticeMap_generator_apply] at hk; simp only [↓reduceDIte] at hk
    have hle : projectiveSpaceCone (Pi.basisFun ℤ (Fin (dims k)))
        ((Int.castAddHom ℝ).compLeft (Fin (dims k))) {j} ≤
        projectiveSpaceCone (Pi.basisFun ℤ (Fin (dims k)))
          ((Int.castAddHom ℝ).compLeft (Fin (dims k))) (S k) := by
      rw [projectiveSpaceCone_def, Submodule.span_le]; rintro _ ⟨_, ⟨_, rfl, rfl⟩, rfl⟩; exact hk
    have hne : ({j} : Set (Option (Fin (dims k)))) ≠ Set.univ := by
      refine (Set.ne_univ_iff_exists_notMem _).2 ?_
      cases j with
      | none => exact ⟨some ⟨0, hdims k⟩, by simp⟩
      | some _ => exact ⟨none, by simp⟩
    exact ((projectiveSpaceCone_le_iff (Pi.basisFun ℤ (Fin (dims k)))
      ((isIntegralLattice_intCast (dims k)).linearIndependent_basis _) hne).1 hle) rfl
  · rw [multiprojLatticeMap_generator_apply]
    by_cases hk : k' = k
    · subst hk; simp only [↓reduceDIte, projectiveSpaceCone_def]
      exact PointedCone.subset_hull (Set.mem_image_of_mem _ (Set.mem_image_of_mem _ hj))
    · simp only [hk, ↓reduceDIte]; exact Submodule.zero_mem _

/-- A point `z` lies in the Cox irrelevant locus of `multiprojectiveFan dims` iff all homogeneous
coordinates on at least one projective factor `k : Fin r` vanish. -/
theorem mem_coxIrrelevantLocus_multiprojectiveFan_iff {r : ℕ} {dims : Fin r → ℕ}
    (hdims : ∀ k, 1 ≤ dims k) {K : Type*} [CommSemiring K] [NoZeroDivisors K] [Nontrivial K]
    {z : (multiprojectiveFan dims).Ray → K} :
    z ∈ (multiprojectiveFan dims).coxIrrelevantLocus K ↔
      ∃ k : Fin r, ∀ j : Option (Fin (dims k)), z (multiprojectiveRayEquiv hdims ⟨k, j⟩) = 0 := by
  rw [(multiprojectiveFan dims).mem_coxIrrelevantLocus_iff_forall_cone_exists_ray]
  refine ⟨fun hz ↦ ?_, fun ⟨k, hk⟩ ⟨σ, hσ⟩ ↦ ?_⟩
  · by_contra! hnot; choose j₀ hj₀ using hnot
    let S : ∀ k : Fin r, Set (Option (Fin (dims k))) := fun k ↦ {j₀ k}ᶜ
    have hS : ∀ k, S k ≠ Set.univ := fun k ↦
      (Set.ne_univ_iff_exists_notMem _).2 ⟨j₀ k, by simp [S]⟩
    obtain ⟨ρ, hρnot, hzρ⟩ := hz ⟨multiprojCone dims S,
      (mem_multiprojectiveFan_cones dims).2 ⟨S, hS, rfl⟩⟩
    obtain ⟨⟨k, j⟩, rfl⟩ := (multiprojectiveRayEquiv hdims).surjective ρ
    have hj_not : j ∉ S k := fun hjS ↦ hρnot
      ((toCone_multiprojectiveRayEquiv_le_multiprojCone_iff hdims k j).2 hjS)
    have hjeq : j = j₀ k := by simpa [S] using hj_not
    exact hj₀ k (hjeq ▸ hzρ)
  · obtain ⟨S, hS, rfl⟩ := (mem_multiprojectiveFan_cones dims).1 hσ
    obtain ⟨j, hj⟩ := (Set.ne_univ_iff_exists_notMem (S k)).1 (hS k)
    exact ⟨multiprojectiveRayEquiv hdims ⟨k, j⟩,
      fun hle ↦ hj ((toCone_multiprojectiveRayEquiv_le_multiprojCone_iff hdims k j).1 hle), hk j⟩

/-! ### 4. Radial Relations, Euler Weights, and Free `ℤ`-Basis -/

/-- The `k`-th factor integral ray relation on `multiprojectiveFan dims`. -/
noncomputable def multiprojectiveRadialRelation {r : ℕ} {dims : Fin r → ℕ}
    (hdims : ∀ k, 1 ≤ dims k) (k : Fin r) : (multiprojectiveFan dims).Ray → ℤ :=
  fun ρ ↦ if ((multiprojectiveRayEquiv hdims).symm ρ).1 = k then 1 else 0

/-- Evaluation of `multiprojectiveRadialRelation hdims k` at a ray `ρ`. -/
@[simp, grind =] theorem multiprojectiveRadialRelation_apply {r : ℕ} {dims : Fin r → ℕ}
    (hdims : ∀ k, 1 ≤ dims k) (k : Fin r) (ρ : (multiprojectiveFan dims).Ray) :
    multiprojectiveRadialRelation hdims k ρ =
      if ((multiprojectiveRayEquiv hdims).symm ρ).1 = k then 1 else 0 := by rfl

/-- `multiprojectiveRadialRelation hdims k` is an integral ray relation. -/
theorem isRayRelation_multiprojectiveRadialRelation {r : ℕ} {dims : Fin r → ℕ}
    (hdims : ∀ k, 1 ≤ dims k) (k : Fin r) :
    (multiprojectiveFan dims).IsRayRelation ℤ (multiprojectiveRadialRelation hdims k) := by
  rw [Fan.isRayRelation_int_iff]; dsimp only
  let _ := Fintype.ofFinite (multiprojectiveFan dims).Ray
  rw [← Equiv.sum_comp (multiprojectiveRayEquiv hdims), Fintype.sum_sigma, Finset.sum_eq_single k]
  · simp only [multiprojectiveRadialRelation_apply, Equiv.symm_apply_apply, ↓reduceIte, one_smul,
      rayGenerator_multiprojectiveRayEquiv]; exact sum_multiprojGenerator dims k
  · intro k' _ hkk; exact Finset.sum_eq_zero fun j _ ↦ by simp [hkk]
  · intro hk; exact absurd (Finset.mem_univ k) hk

/-- The `k`-th radial derivation `R_k = ∑_j z_{k,j} ∂_{z_{k,j}}` acts on `X ρ_{k',j}` by
`X ρ_{k',j}` if `k' = k` and `0` otherwise. -/
theorem radialDerivation_multiprojective_X {r : ℕ} {dims : Fin r → ℕ}
    (hdims : ∀ k, 1 ≤ dims k) (R : Type*) [CommRing R] (k k' : Fin r)
    (j : Option (Fin (dims k'))) :
    (multiprojectiveFan dims).radialDerivation
      (fun ρ ↦ (multiprojectiveRadialRelation hdims k ρ : R))
      (MvPolynomial.X (multiprojectiveRayEquiv hdims ⟨k', j⟩)) =
      if k' = k then MvPolynomial.X (multiprojectiveRayEquiv hdims ⟨k', j⟩) else 0 := by
  by_cases hk : k' = k <;> simp [hk]

/-- The Euler weight of `multiprojectiveRadialRelation hdims k` evaluates to the `k`-th component
of `multiprojectiveClassGroupEquiv hdims`. -/
@[simp, grind =] theorem eulerWeight_multiprojectiveRadialRelation {r : ℕ} {dims : Fin r → ℕ}
    (hdims : ∀ k, 1 ≤ dims k) (k : Fin r) (α : (multiprojectiveFan dims).ToricClassGroup) :
    (multiprojectiveFan dims).eulerWeight (multiprojectiveRadialRelation hdims k)
      (isRayRelation_multiprojectiveRadialRelation hdims k) α =
      multiprojectiveClassGroupEquiv hdims α k := by
  obtain ⟨D, rfl⟩ := (multiprojectiveFan dims).toToricClassGroup_surjective α
  let _ := Fintype.ofFinite (multiprojectiveFan dims).Ray
  rw [Fan.eulerWeight_toToricClassGroup,
    D.sum_fintype _ (fun ρ ↦ zero_smul ℤ (multiprojectiveRadialRelation hdims k ρ)),
    ← Equiv.sum_comp (multiprojectiveRayEquiv hdims), Fintype.sum_sigma, Finset.sum_eq_single k,
    multiprojectiveClassGroupEquiv_toToricClassGroup]
  · simp
  · intro k' _ hkk; exact Finset.sum_eq_zero fun j _ ↦ by simp [hkk]
  · intro hk; exact absurd (Finset.mem_univ k) hk

/-- Every integral ray relation on `multiprojectiveFan dims` is constant on each projective factor
`k : Fin r`. -/
theorem isRayRelation_multiprojectiveFan_eq_none {r : ℕ} {dims : Fin r → ℕ}
    (hdims : ∀ k, 1 ≤ dims k) {a : (multiprojectiveFan dims).Ray → ℤ}
    (ha : (multiprojectiveFan dims).IsRayRelation ℤ a) (k : Fin r) (j : Option (Fin (dims k))) :
    a (multiprojectiveRayEquiv hdims ⟨k, j⟩) = a (multiprojectiveRayEquiv hdims ⟨k, none⟩) := by
  cases j with
  | none => rfl
  | some l =>
    let _ := Fintype.ofFinite (multiprojectiveFan dims).Ray
    have h0 := (Fan.isRayRelation_int_iff (multiprojectiveFan dims) a).1 ha; dsimp only at h0
    rw [← Equiv.sum_comp (multiprojectiveRayEquiv hdims), Fintype.sum_sigma] at h0
    have hkl := congrFun (congrFun h0 k) l
    rw [Finset.sum_apply, Finset.sum_apply, Pi.zero_apply, Pi.zero_apply,
      Finset.sum_eq_single k] at hkl
    · rw [Fintype.sum_option, Pi.add_apply, Pi.add_apply, Finset.sum_apply, Finset.sum_apply,
        Finset.sum_eq_single l] at hkl
      · simp only [rayGenerator_multiprojectiveRayEquiv, multiprojGenerator_def, Pi.smul_apply,
          zsmul_eq_mul, Int.cast_id, Pi.single_eq_same, projectiveSpaceGenerator_none,
          projectiveSpaceGenerator_some, Pi.neg_apply, Finset.sum_apply, Pi.basisFun_apply,
          Pi.single_apply, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, mul_neg, mul_one] at hkl
        omega
      · intro l' _ hll
        simp [rayGenerator_multiprojectiveRayEquiv, multiprojGenerator_def,
          projectiveSpaceGenerator_some, Pi.basisFun_apply, Pi.single_eq_of_ne (Ne.symm hll)]
      · intro hl; exact absurd (Finset.mem_univ l) hl
    · intro k' _ hkk; rw [Finset.sum_apply, Finset.sum_apply]
      exact Finset.sum_eq_zero fun j' _ ↦ by
        simp [rayGenerator_multiprojectiveRayEquiv, multiprojGenerator_def,
          Pi.single_eq_of_ne (Ne.symm hkk)]
    · intro hk; exact absurd (Finset.mem_univ k) hk

/-- The canonical `Fin r`-indexed `ℤ`-basis of `(multiprojectiveFan dims).intRayRelationSubgroup`
given by the factorwise radial relations `multiprojectiveRadialRelation hdims k`. -/
noncomputable def multiprojectiveIntRayRelationBasis {r : ℕ} {dims : Fin r → ℕ}
    (hdims : ∀ k, 1 ≤ dims k) :
    Module.Basis (Fin r) ℤ (multiprojectiveFan dims).intRayRelationSubgroup :=
  let v : Fin r → (multiprojectiveFan dims).intRayRelationSubgroup := fun k ↦
    ⟨multiprojectiveRadialRelation hdims k, isRayRelation_multiprojectiveRadialRelation hdims k⟩
  have hli : LinearIndependent ℤ v := Fintype.linearIndependent_iff.2 fun c hc k ↦ by
    have hsub := congrArg (multiprojectiveFan dims).intRayRelationSubgroup.subtype hc
    rw [map_sum, map_zero] at hsub
    have hval := congrFun hsub (multiprojectiveRayEquiv hdims ⟨k, none⟩)
    rw [Finset.sum_apply, Pi.zero_apply, Finset.sum_eq_single k] at hval
    · simpa [v] using hval
    · intro k' _ hkk; simp [v, hkk.symm]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  Module.Basis.mk hli fun ⟨a, ha⟩ _ ↦ by
    have ha_eq : (⟨a, ha⟩ : (multiprojectiveFan dims).intRayRelationSubgroup) =
        ∑ k : Fin r, a (multiprojectiveRayEquiv hdims ⟨k, none⟩) • v k := by
      apply (multiprojectiveFan dims).intRayRelationSubgroup.subtype_injective; rw [map_sum]; ext ρ
      obtain ⟨⟨k, j⟩, rfl⟩ := (multiprojectiveRayEquiv hdims).surjective ρ
      rw [Finset.sum_apply, Finset.sum_eq_single k]
      · simp [v, isRayRelation_multiprojectiveFan_eq_none hdims ha k j]
      · intro k' _ hkk; simp [v, hkk.symm]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    rw [ha_eq]
    exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

/-- Coercion of `multiprojectiveIntRayRelationBasis hdims k` to `(multiprojectiveFan dims).Ray → ℤ`.
-/
@[simp, grind =] theorem coe_multiprojectiveIntRayRelationBasis_apply {r : ℕ} {dims : Fin r → ℕ}
    (hdims : ∀ k, 1 ≤ dims k) (k : Fin r) :
    (multiprojectiveIntRayRelationBasis hdims k : (multiprojectiveFan dims).Ray → ℤ) =
      multiprojectiveRadialRelation hdims k := by simp [multiprojectiveIntRayRelationBasis]

end MultiprojectiveSpace

end Papers.arxiv_1904_12229
