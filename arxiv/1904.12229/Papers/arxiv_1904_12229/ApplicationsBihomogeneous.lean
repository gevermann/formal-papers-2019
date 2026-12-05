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

public import Papers.arxiv_1904_12229.Multiprojective
public import Papers.arxiv_1904_12229.PoincareProblem

import TauCeti.RingTheory.Regular.RegularSequence
import TauCeti.RingTheory.Regular.Pair

/-!
# Bihomogeneous Foliation Examples on `ℙ¹ × ℙ¹`: Non-Strong Quasi-Smoothness and Sharpness

This module formalizes the two bihomogeneous foliation examples on `ℙ¹ × ℙ¹`
(`multiprojectiveFan ![1, 1]`) concluding Section 5 of `arXiv:1904.12229v2`, under standard Lean
axioms:
1. Example 5.4: a quasi-smooth but not strongly quasi-smooth hypersurface family instantiating
   Normal Form 2 and Poincaré Problem 2 (`deg(V)_k ≤ deg(ℱ)_k + 2`).
2. Example 5.5:
   - First foliation `ℱ₁`: `z_{1,0}^2 z_{2,1} ∂_{z_{1,0}} + z_{2,0}^2 z_{1,1} ∂_{z_{2,0}}`
     (bidegree `(1, 1)`) leaving `V = {z_{1,0}^n z_{2,0}^m = 0}` invariant (`deg(V)_k ≤ 3` iff
     `n ≤ 3 ∧ m ≤ 3`; non-quasi-smooth when `2 ≤ n, m`).
   - Second foliation `ℱ₂`: `m z_{1,0} ∂_{z_{1,0}} + n z_{2,0} ∂_{z_{2,0}}` (bidegree `(0, 0)`)
     leaving `V = {z_{1,0}^n z_{2,1}^m + z_{1,1}^n z_{2,0}^m = 0}` invariant (`deg(V)_k ≤ 2` iff
     `n ≤ 2 ∧ m ≤ 2`; non-quasi-smooth when `2 ≤ n, m`, and quasi-smooth yet not strongly
     quasi-smooth when `n = 1` and `2 ≤ m`).

## Main declarations
- `p1ProdDims_one_le`, `p1ProdRay10`, `p1ProdRay11`, `p1ProdRay20`, `p1ProdRay21`,
  `mem_coxIrrelevantLocus_p1Prod_iff`, `mem_radialModule_p1Prod_iff`.
- `exADegree`, `exAPoly`, `exAPoly_affineSingularLocus`, `isQuasiSmoothHypersurface_exAPoly`,
  `not_isStronglyQuasiSmoothHypersurface_exAPoly`, `exAVectorField1`, `exAVectorField2`,
  `exAVectorField`, `exAVectorField_notMem_radialModule`, `exAVectorField1_notMem_radialModule`,
  `exARayEmb`, `exAPoly_pderiv_isRegular`, `exA_normal_form_two_and_poincare_bound`.
- `exBVectorFieldDegree`, `exBVectorField`, `exBDegree`, `exBPoly`,
  `exBVectorField_notMem_radialModule`, `isFoliationInvariantHypersurface_exBPoly`,
  `exBPoly_affineSingularLocus`, `not_isQuasiSmoothHypersurface_exBPoly`, `exB_poincare_bound_iff`.
- `exB2VectorFieldDegree`, `exB2VectorField`, `exB2Poly`,
  `exB2Poly_mem_coxHomogeneousSubmodule`, `exB2VectorField_notMem_radialModule`,
  `isFoliationInvariantHypersurface_exB2Poly`, `isQuasiSmoothHypersurface_exB2Poly_one_left`,
  `not_isStronglyQuasiSmoothHypersurface_exB2Poly`, `not_isQuasiSmoothHypersurface_exB2Poly`,
  `exB2_poincare_bound_iff`.

## Formalization Notes
Compiled source `main.tex` (`arXiv:1904.12229v2`), Section 5,
Examples 5.4 and 5.5 (lines 1032–1074). Both parts formalize the staged `v2` formulas directly.
-/

public section

namespace Papers.arxiv_1904_12229

open TauCeti TauCeti.Toric

/-! ### 1. Homogeneous Coordinates and Radial Module on `ℙ¹ × ℙ¹` -/

section P1ProdSetup

private lemma fin2_or (k : Fin 2) : k = 0 ∨ k = 1 := by revert k; decide
private lemma fin4_or (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by revert i; decide

/-- Positivity of factor dimensions for `ℙ¹ × ℙ¹` (`![1, 1]`). -/
theorem p1ProdDims_one_le : ∀ k : Fin 2, 1 ≤ (![1, 1] : Fin 2 → ℕ) k := fun k ↦ by
  rcases fin2_or k with rfl | rfl <;> decide

/-- Ray `ρ_{1,0}` (`z_{1,0}`) of `multiprojectiveFan ![1, 1]`. -/
noncomputable def p1ProdRay10 : (multiprojectiveFan ![1, 1]).Ray :=
  multiprojectiveRayEquiv p1ProdDims_one_le ⟨0, none⟩
/-- Ray `ρ_{1,1}` (`z_{1,1}`) of `multiprojectiveFan ![1, 1]`. -/
noncomputable def p1ProdRay11 : (multiprojectiveFan ![1, 1]).Ray :=
  multiprojectiveRayEquiv p1ProdDims_one_le ⟨0, some ⟨0, by decide⟩⟩
/-- Ray `ρ_{2,0}` (`z_{2,0}`) of `multiprojectiveFan ![1, 1]`. -/
noncomputable def p1ProdRay20 : (multiprojectiveFan ![1, 1]).Ray :=
  multiprojectiveRayEquiv p1ProdDims_one_le ⟨1, none⟩
/-- Ray `ρ_{2,1}` (`z_{2,1}`) of `multiprojectiveFan ![1, 1]`. -/
noncomputable def p1ProdRay21 : (multiprojectiveFan ![1, 1]).Ray :=
  multiprojectiveRayEquiv p1ProdDims_one_le ⟨1, some ⟨0, by decide⟩⟩

theorem p1ProdRay10_def : p1ProdRay10 = multiprojectiveRayEquiv p1ProdDims_one_le ⟨0, none⟩ := by
  rfl
theorem p1ProdRay11_def :
    p1ProdRay11 = multiprojectiveRayEquiv p1ProdDims_one_le ⟨0, some ⟨0, by decide⟩⟩ := by rfl
theorem p1ProdRay20_def : p1ProdRay20 = multiprojectiveRayEquiv p1ProdDims_one_le ⟨1, none⟩ := by
  rfl
theorem p1ProdRay21_def :
    p1ProdRay21 = multiprojectiveRayEquiv p1ProdDims_one_le ⟨1, some ⟨0, by decide⟩⟩ := by rfl

private def p1ProdIdxEquiv : Fin 4 ≃ (k : Fin 2) × Option (Fin ((![1, 1] : Fin 2 → ℕ) k)) where
  toFun | 0 => ⟨0, none⟩ | 1 => ⟨0, some ⟨0, by decide⟩⟩ | 2 => ⟨1, none⟩
        | 3 => ⟨1, some ⟨0, by decide⟩⟩
  invFun | ⟨0, none⟩ => 0 | ⟨0, some _⟩ => 1 | ⟨1, none⟩ => 2 | ⟨1, some _⟩ => 3
  left_inv i := by rcases fin4_or i with rfl | rfl | rfl | rfl <;> rfl
  right_inv := fun ⟨k, j⟩ ↦ by
    rcases fin2_or k with rfl | rfl <;> cases j with
    | none => rfl
    | some l =>
      have hl : l = ⟨0, by decide⟩ := Fin.ext (Nat.lt_one_iff.1 l.2)
      subst hl; rfl

private noncomputable def p1ProdRayFin4 : Fin 4 ≃ (multiprojectiveFan ![1, 1]).Ray :=
  p1ProdIdxEquiv.trans (multiprojectiveRayEquiv p1ProdDims_one_le)

@[simp] private lemma p1ProdRayFin4_0 : p1ProdRayFin4 0 = p1ProdRay10 := rfl
@[simp] private lemma p1ProdRayFin4_1 : p1ProdRayFin4 1 = p1ProdRay11 := rfl
@[simp] private lemma p1ProdRayFin4_2 : p1ProdRayFin4 2 = p1ProdRay20 := rfl
@[simp] private lemma p1ProdRayFin4_3 : p1ProdRayFin4 3 = p1ProdRay21 := rfl
@[simp] private lemma p1ProdRayFin4_symm_10 : p1ProdRayFin4.symm p1ProdRay10 = 0 :=
  p1ProdRayFin4.symm_apply_eq.2 rfl
@[simp] private lemma p1ProdRayFin4_symm_11 : p1ProdRayFin4.symm p1ProdRay11 = 1 :=
  p1ProdRayFin4.symm_apply_eq.2 rfl
@[simp] private lemma p1ProdRayFin4_symm_20 : p1ProdRayFin4.symm p1ProdRay20 = 2 :=
  p1ProdRayFin4.symm_apply_eq.2 rfl
@[simp] private lemma p1ProdRayFin4_symm_21 : p1ProdRayFin4.symm p1ProdRay21 = 3 :=
  p1ProdRayFin4.symm_apply_eq.2 rfl

private lemma r10_ne_11 : p1ProdRay10 ≠ p1ProdRay11 :=
  fun h ↦ by have := congrArg p1ProdRayFin4.symm h; simp at this
private lemma r10_ne_20 : p1ProdRay10 ≠ p1ProdRay20 :=
  fun h ↦ by have := congrArg p1ProdRayFin4.symm h; simp at this
private lemma r10_ne_21 : p1ProdRay10 ≠ p1ProdRay21 :=
  fun h ↦ by have := congrArg p1ProdRayFin4.symm h; simp at this
private lemma r11_ne_20 : p1ProdRay11 ≠ p1ProdRay20 :=
  fun h ↦ by have := congrArg p1ProdRayFin4.symm h; simp at this
private lemma r11_ne_21 : p1ProdRay11 ≠ p1ProdRay21 :=
  fun h ↦ by have := congrArg p1ProdRayFin4.symm h; simp at this
private lemma r20_ne_21 : p1ProdRay20 ≠ p1ProdRay21 :=
  fun h ↦ by have := congrArg p1ProdRayFin4.symm h; simp at this

private theorem p1ProdRay_forall {P : (multiprojectiveFan ![1, 1]).Ray → Prop} :
    (∀ r, P r) ↔ P p1ProdRay10 ∧ P p1ProdRay11 ∧ P p1ProdRay20 ∧ P p1ProdRay21 :=
  ⟨fun h ↦ ⟨h _, h _, h _, h _⟩, fun ⟨h0, h1, h2, h3⟩ r ↦ by
    obtain ⟨i, rfl⟩ := p1ProdRayFin4.surjective r
    rcases fin4_or i with rfl | rfl | rfl | rfl <;> assumption⟩

/-- Irrelevant locus of `multiprojectiveFan ![1, 1]` over `ℂ`: `(z_{1,0} = z_{1,1} = 0)` or
`(z_{2,0} = z_{2,1} = 0)`. -/
theorem mem_coxIrrelevantLocus_p1Prod_iff {z : (multiprojectiveFan ![1, 1]).Ray → ℂ} :
    z ∈ (multiprojectiveFan ![1, 1]).coxIrrelevantLocus ℂ ↔
      (z p1ProdRay10 = 0 ∧ z p1ProdRay11 = 0) ∨ (z p1ProdRay20 = 0 ∧ z p1ProdRay21 = 0) := by
  rw [mem_coxIrrelevantLocus_multiprojectiveFan_iff p1ProdDims_one_le, Fin.exists_fin_two,
    p1ProdRay10_def, p1ProdRay11_def, p1ProdRay20_def, p1ProdRay21_def]
  refine or_congr ⟨fun h ↦ ⟨h none, h (some ⟨0, by decide⟩)⟩, ?_⟩
    ⟨fun h ↦ ⟨h none, h (some ⟨0, by decide⟩)⟩, ?_⟩
  · rintro ⟨h0, h1⟩ (_ | l); · exact h0
    rwa [show l = ⟨0, by decide⟩ from Fin.ext (Nat.lt_one_iff.1 l.2)]
  · rintro ⟨h0, h1⟩ (_ | l); · exact h0
    rwa [show l = ⟨0, by decide⟩ from Fin.ext (Nat.lt_one_iff.1 l.2)]

/-- Characterization of `(multiprojectiveFan ![1, 1]).radialModule ℂ` as the span of `R₀, R₁`. -/
theorem mem_radialModule_p1Prod_iff
    {D : Derivation ℂ ((multiprojectiveFan ![1, 1]).CoxRing ℂ)
      ((multiprojectiveFan ![1, 1]).CoxRing ℂ)} :
    D ∈ (multiprojectiveFan ![1, 1]).radialModule ℂ ↔
      ∃ g₀ g₁ : (multiprojectiveFan ![1, 1]).CoxRing ℂ,
        D = g₀ • (multiprojectiveFan ![1, 1]).radialDerivation
              (fun r ↦ (multiprojectiveRadialRelation p1ProdDims_one_le 0 r : ℂ)) +
            g₁ • (multiprojectiveFan ![1, 1]).radialDerivation
              (fun r ↦ (multiprojectiveRadialRelation p1ProdDims_one_le 1 r : ℂ)) := by
  let b := (multiprojectiveFan ![1, 1]).radialModuleBasis ℂ
    (multiprojectiveIntRayRelationBasis p1ProdDims_one_le)
  have hb (k : Fin 2) : (b k : Derivation ℂ ((multiprojectiveFan ![1, 1]).CoxRing ℂ) _) =
      (multiprojectiveFan ![1, 1]).radialDerivation
        (fun r ↦ (multiprojectiveRadialRelation p1ProdDims_one_le k r : ℂ)) := by simp [b]
  refine ⟨fun hD ↦ ⟨b.repr ⟨D, hD⟩ 0, b.repr ⟨D, hD⟩ 1, ?_⟩, ?_⟩
  · have hrepr := congrArg Subtype.val (b.sum_repr ⟨D, hD⟩).symm
    rwa [Fin.sum_univ_two, Submodule.coe_add, Submodule.coe_smul_of_tower,
      Submodule.coe_smul_of_tower, hb 0, hb 1] at hrepr
  · rintro ⟨g₀, g₁, rfl⟩; rw [← hb 0, ← hb 1]
    exact Submodule.add_mem _ (Submodule.smul_mem _ g₀ (b 0).2) (Submodule.smul_mem _ g₁ (b 1).2)

private theorem pow_mem_p1ProdHomogeneous {α : (multiprojectiveFan ![1, 1]).ToricClassGroup}
    {p : (multiprojectiveFan ![1, 1]).CoxRing ℂ}
    (hp : p ∈ (multiprojectiveFan ![1, 1]).coxHomogeneousSubmodule ℂ α) (m : ℕ) :
    p ^ m ∈ (multiprojectiveFan ![1, 1]).coxHomogeneousSubmodule ℂ (m • α) := by
  induction m with
  | zero =>
    rw [pow_zero, zero_nsmul]; simpa only [map_zero, ← MvPolynomial.one_def] using
      (multiprojectiveFan ![1, 1]).monomial_mem_coxHomogeneousSubmodule ℂ 0 1
  | succ m ih => rw [pow_succ, succ_nsmul]; exact SetLike.mul_mem_graded ih hp

private theorem X_mem_p1ProdHomogeneous (k : Fin 2) (j : Option (Fin ((![1, 1] : Fin 2 → ℕ) k))) :
    MvPolynomial.X (multiprojectiveRayEquiv p1ProdDims_one_le ⟨k, j⟩) ∈
      (multiprojectiveFan ![1, 1]).coxHomogeneousSubmodule ℂ
        ((multiprojectiveClassGroupEquiv p1ProdDims_one_le).symm (Pi.single k 1)) := by
  rw [(multiprojectiveClassGroupEquiv p1ProdDims_one_le).symm_apply_eq.2
    (multiprojectiveClassGroupEquiv_coxRayWeight p1ProdDims_one_le k j).symm,
    Fan.coxRayWeight_apply]
  exact (multiprojectiveFan ![1, 1]).X_mem_coxHomogeneousSubmodule ℂ _

private theorem monomial_bidegree_mem {p₁ p₂ q₁ q₂ : ℕ} :
    (MvPolynomial.X p1ProdRay10 ^ p₁ * MvPolynomial.X p1ProdRay11 ^ p₂ *
        MvPolynomial.X p1ProdRay20 ^ q₁ * MvPolynomial.X p1ProdRay21 ^ q₂ :
        (multiprojectiveFan ![1, 1]).CoxRing ℂ) ∈
      (multiprojectiveFan ![1, 1]).coxHomogeneousSubmodule ℂ
        ((multiprojectiveClassGroupEquiv p1ProdDims_one_le).symm
          ![(p₁ : ℤ) + (p₂ : ℤ), (q₁ : ℤ) + (q₂ : ℤ)]) := by
  rw [p1ProdRay10_def, p1ProdRay11_def, p1ProdRay20_def, p1ProdRay21_def]
  have hprod := SetLike.mul_mem_graded (SetLike.mul_mem_graded (SetLike.mul_mem_graded
    (pow_mem_p1ProdHomogeneous (X_mem_p1ProdHomogeneous 0 none) p₁)
    (pow_mem_p1ProdHomogeneous (X_mem_p1ProdHomogeneous 0 (some ⟨0, by decide⟩)) p₂))
    (pow_mem_p1ProdHomogeneous (X_mem_p1ProdHomogeneous 1 none) q₁))
    (pow_mem_p1ProdHomogeneous (X_mem_p1ProdHomogeneous 1 (some ⟨0, by decide⟩)) q₂)
  have hdeg : p₁ • (multiprojectiveClassGroupEquiv p1ProdDims_one_le).symm (Pi.single 0 1) +
      p₂ • (multiprojectiveClassGroupEquiv p1ProdDims_one_le).symm (Pi.single 0 1) +
      q₁ • (multiprojectiveClassGroupEquiv p1ProdDims_one_le).symm (Pi.single 1 1) +
      q₂ • (multiprojectiveClassGroupEquiv p1ProdDims_one_le).symm (Pi.single 1 1) =
      (multiprojectiveClassGroupEquiv p1ProdDims_one_le).symm
        ![(p₁ : ℤ) + (p₂ : ℤ), (q₁ : ℤ) + (q₂ : ℤ)] := by
    apply (multiprojectiveClassGroupEquiv p1ProdDims_one_le).injective
    simp only [map_add, map_nsmul, AddEquiv.apply_symm_apply]
    ext k; rcases fin2_or k with rfl | rfl <;> simp
  exact hdeg ▸ hprod

private theorem mem_bideg_of_eq {f : (multiprojectiveFan ![1, 1]).CoxRing ℂ}
    (p₁ p₂ q₁ q₂ : ℕ) {d₁ d₂ : ℤ}
    (hf : f = MvPolynomial.X p1ProdRay10 ^ p₁ * MvPolynomial.X p1ProdRay11 ^ p₂ *
      MvPolynomial.X p1ProdRay20 ^ q₁ * MvPolynomial.X p1ProdRay21 ^ q₂)
    (hd₁ : (p₁ : ℤ) + (p₂ : ℤ) = d₁) (hd₂ : (q₁ : ℤ) + (q₂ : ℤ) = d₂) :
    f ∈ (multiprojectiveFan ![1, 1]).coxHomogeneousSubmodule ℂ
      ((multiprojectiveClassGroupEquiv p1ProdDims_one_le).symm ![d₁, d₂]) := by
  rw [hf, ← hd₁, ← hd₂]; exact monomial_bidegree_mem

end P1ProdSetup

/-! ### 2. Non-Strongly-Quasi-Smooth Application of Normal Form 2 and Poincaré Problem 2 -/

section ExampleA

/-- Class-group bidegree `(1, α₁ + α₂)` on `ℙ¹ × ℙ¹`. -/
noncomputable def exADegree (α₁ α₂ : ℕ) : (multiprojectiveFan ![1, 1]).ToricClassGroup :=
  (multiprojectiveClassGroupEquiv p1ProdDims_one_le).symm ![1, (α₁ : ℤ) + (α₂ : ℤ)]
theorem exADegree_def (α₁ α₂ : ℕ) : exADegree α₁ α₂ =
    (multiprojectiveClassGroupEquiv p1ProdDims_one_le).symm ![1, (α₁ : ℤ) + (α₂ : ℤ)] := by rfl
@[simp] theorem multiprojectiveClassGroupEquiv_exADegree (α₁ α₂ : ℕ) :
    multiprojectiveClassGroupEquiv p1ProdDims_one_le (exADegree α₁ α₂) =
      ![1, (α₁ : ℤ) + (α₂ : ℤ)] :=
  (multiprojectiveClassGroupEquiv p1ProdDims_one_le).apply_symm_apply _

/-- Bihomogeneous polynomial
`z_{1,0} z_{2,0}^{α₁ + α₂} + z_{1,1} z_{2,1}^{α₁ + α₂} + z_{1,0} z_{2,0}^{α₁} z_{2,1}^{α₂}`. -/
noncomputable def exAPoly (α₁ α₂ : ℕ) : (multiprojectiveFan ![1, 1]).CoxRing ℂ :=
  MvPolynomial.X p1ProdRay10 * MvPolynomial.X p1ProdRay20 ^ (α₁ + α₂) +
    MvPolynomial.X p1ProdRay11 * MvPolynomial.X p1ProdRay21 ^ (α₁ + α₂) +
    MvPolynomial.X p1ProdRay10 * MvPolynomial.X p1ProdRay20 ^ α₁ * MvPolynomial.X p1ProdRay21 ^ α₂
theorem exAPoly_def (α₁ α₂ : ℕ) : exAPoly α₁ α₂ =
    MvPolynomial.X p1ProdRay10 * MvPolynomial.X p1ProdRay20 ^ (α₁ + α₂) +
      MvPolynomial.X p1ProdRay11 * MvPolynomial.X p1ProdRay21 ^ (α₁ + α₂) +
      MvPolynomial.X p1ProdRay10 * MvPolynomial.X p1ProdRay20 ^ α₁ *
        MvPolynomial.X p1ProdRay21 ^ α₂ := by rfl

/-- `exAPoly α₁ α₂` is homogeneous of bidegree `(1, α₁ + α₂)` (`exADegree α₁ α₂`). -/
theorem exAPoly_mem_coxHomogeneousSubmodule (α₁ α₂ : ℕ) :
    exAPoly α₁ α₂ ∈ (multiprojectiveFan ![1, 1]).coxHomogeneousSubmodule ℂ (exADegree α₁ α₂) := by
  rw [exAPoly_def, exADegree_def]
  exact Submodule.add_mem _
    (Submodule.add_mem _ (mem_bideg_of_eq 1 0 (α₁ + α₂) 0 (by ring) (by omega) (by omega))
      (mem_bideg_of_eq 0 1 0 (α₁ + α₂) (by ring) (by omega) (by omega)))
    (mem_bideg_of_eq 1 0 α₁ α₂ (by ring) (by omega) rfl)

theorem exAPoly_notMem_range_C (α₁ α₂ : ℕ) :
    exAPoly α₁ α₂ ∉ Set.range (MvPolynomial.C : ℂ → (multiprojectiveFan ![1, 1]).CoxRing ℂ) := by
  rintro ⟨c, hc⟩
  have h0 := congrArg (MvPolynomial.eval (0 : (multiprojectiveFan ![1, 1]).Ray → ℂ)) hc
  have h1 := congrArg (MvPolynomial.eval (fun _ ↦ (1 : ℂ))) hc
  simp only [exAPoly_def, MvPolynomial.eval_C, map_add, map_mul, map_pow, MvPolynomial.eval_X,
    Pi.zero_apply, zero_mul, add_zero, one_pow, mul_one] at h0 h1
  rw [h0] at h1; norm_num at h1

private theorem pderiv_exAPoly (α₁ α₂ : ℕ) :
    MvPolynomial.pderiv p1ProdRay10 (exAPoly α₁ α₂) =
      MvPolynomial.X p1ProdRay20 ^ (α₁ + α₂) +
        MvPolynomial.X p1ProdRay20 ^ α₁ * MvPolynomial.X p1ProdRay21 ^ α₂ ∧
    MvPolynomial.pderiv p1ProdRay11 (exAPoly α₁ α₂) = MvPolynomial.X p1ProdRay21 ^ (α₁ + α₂) ∧
    MvPolynomial.pderiv p1ProdRay20 (exAPoly α₁ α₂) =
      MvPolynomial.X p1ProdRay10 * (((α₁ + α₂ : ℕ) : (multiprojectiveFan ![1, 1]).CoxRing ℂ) *
          MvPolynomial.X p1ProdRay20 ^ (α₁ + α₂ - 1)) +
        MvPolynomial.X p1ProdRay10 *
          ((α₁ : (multiprojectiveFan ![1, 1]).CoxRing ℂ) * MvPolynomial.X p1ProdRay20 ^ (α₁ - 1)) *
          MvPolynomial.X p1ProdRay21 ^ α₂ ∧
    MvPolynomial.pderiv p1ProdRay21 (exAPoly α₁ α₂) =
      MvPolynomial.X p1ProdRay11 * (((α₁ + α₂ : ℕ) : (multiprojectiveFan ![1, 1]).CoxRing ℂ) *
          MvPolynomial.X p1ProdRay21 ^ (α₁ + α₂ - 1)) +
        MvPolynomial.X p1ProdRay10 * MvPolynomial.X p1ProdRay20 ^ α₁ *
          ((α₂ : (multiprojectiveFan ![1, 1]).CoxRing ℂ) *
            MvPolynomial.X p1ProdRay21 ^ (α₂ - 1)) := by
  rw [exAPoly_def]; refine ⟨?_, ?_, ?_, ?_⟩
  · simp [MvPolynomial.pderiv_X_of_ne r10_ne_11.symm, MvPolynomial.pderiv_X_of_ne r10_ne_20.symm,
      MvPolynomial.pderiv_X_of_ne r10_ne_21.symm]; ring
  · simp [MvPolynomial.pderiv_X_of_ne r10_ne_11, MvPolynomial.pderiv_X_of_ne r11_ne_20.symm,
      MvPolynomial.pderiv_X_of_ne r11_ne_21.symm]
  · simp [MvPolynomial.pderiv_X_of_ne r10_ne_20, MvPolynomial.pderiv_X_of_ne r11_ne_20,
      MvPolynomial.pderiv_X_of_ne r20_ne_21.symm]; ring
  · simp [MvPolynomial.pderiv_X_of_ne r10_ne_21, MvPolynomial.pderiv_X_of_ne r11_ne_21,
      MvPolynomial.pderiv_X_of_ne r20_ne_21]

/-- **Exact Affine Singular Locus of `exAPoly`**: for `1 ≤ α₁, α₂`, `Sing_aff(exAPoly α₁ α₂)`
equals `ℂ² × {0} = {z | z_{2,0} = 0 ∧ z_{2,1} = 0}`. -/
theorem exAPoly_affineSingularLocus {α₁ α₂ : ℕ} (hα₁ : 1 ≤ α₁) (hα₂ : 1 ≤ α₂) :
    {z : (multiprojectiveFan ![1, 1]).Ray → ℂ |
      MvPolynomial.eval z (exAPoly α₁ α₂) = 0 ∧
        ∀ r, MvPolynomial.eval z (MvPolynomial.pderiv r (exAPoly α₁ α₂)) = 0} =
      {z | z p1ProdRay20 = 0 ∧ z p1ProdRay21 = 0} := by
  obtain ⟨hp10, hp11, hp20, hp21⟩ := pderiv_exAPoly α₁ α₂
  ext z; simp only [Set.mem_ofPred_eq, p1ProdRay_forall, hp10, hp11, hp20, hp21]
  refine ⟨fun ⟨_, h10, h11, _, _⟩ ↦ ?_, fun ⟨hz20, hz21⟩ ↦ ?_⟩
  · simp only [map_pow, MvPolynomial.eval_X] at h11
    have hz21 : z p1ProdRay21 = 0 := eq_zero_of_pow_eq_zero h11
    simp only [map_add, map_mul, map_pow, MvPolynomial.eval_X, hz21,
      zero_pow (by omega : α₂ ≠ 0), mul_zero, add_zero] at h10
    exact ⟨eq_zero_of_pow_eq_zero h10, hz21⟩
  · have hsum_ne : α₁ + α₂ ≠ 0 := by omega
    have hsub_ne : α₁ + α₂ - 1 ≠ 0 := by omega
    exact ⟨by simp [exAPoly_def, hz20, hz21, zero_pow hsum_ne, zero_pow (by omega : α₂ ≠ 0)],
      by simp [hz20, hz21, zero_pow hsum_ne, zero_pow (by omega : α₂ ≠ 0)],
      by simp [hz21, zero_pow hsum_ne],
      by simp [hz20, hz21, zero_pow hsub_ne, zero_pow (by omega : α₂ ≠ 0)],
      by simp [hz20, hz21, zero_pow hsub_ne, zero_pow (by omega : α₁ ≠ 0)]⟩

/-- `{0} ⊂ Sing_aff(exAPoly α₁ α₂) ⊆ coxIrrelevantLocus ℂ`, so `exAPoly α₁ α₂` is quasi-smooth
on `ℙ¹ × ℙ¹` yet not strongly quasi-smooth. -/
theorem isQuasiSmoothHypersurface_exAPoly {α₁ α₂ : ℕ} (hα₁ : 1 ≤ α₁) (hα₂ : 1 ≤ α₂) :
    ({0} : Set ((multiprojectiveFan ![1, 1]).Ray → ℂ)) ⊂
      {z | MvPolynomial.eval z (exAPoly α₁ α₂) = 0 ∧
        ∀ r, MvPolynomial.eval z (MvPolynomial.pderiv r (exAPoly α₁ α₂)) = 0} ∧
    {z | MvPolynomial.eval z (exAPoly α₁ α₂) = 0 ∧
      ∀ r, MvPolynomial.eval z (MvPolynomial.pderiv r (exAPoly α₁ α₂)) = 0} ⊆
      (multiprojectiveFan ![1, 1]).coxIrrelevantLocus ℂ ∧
    IsQuasiSmoothHypersurface (multiprojectiveFan ![1, 1]) (exAPoly α₁ α₂) ∧
    ¬ IsStronglyQuasiSmoothHypersurface (multiprojectiveFan ![1, 1]) (exAPoly α₁ α₂) := by
  rw [exAPoly_affineSingularLocus hα₁ hα₂]
  have hsub_irrel : {z : (multiprojectiveFan ![1, 1]).Ray → ℂ |
      z p1ProdRay20 = 0 ∧ z p1ProdRay21 = 0} ⊆
      (multiprojectiveFan ![1, 1]).coxIrrelevantLocus ℂ := fun _ hz ↦
    mem_coxIrrelevantLocus_p1Prod_iff.2 (Or.inr hz)
  let z₀ : (multiprojectiveFan ![1, 1]).Ray → ℂ := ![1, 0, 0, 0] ∘ p1ProdRayFin4.symm
  have hz₀_ne : z₀ ≠ 0 := fun h ↦ one_ne_zero (α := ℂ) (by simpa [z₀] using congrFun h p1ProdRay10)
  have hz₀_mem : z₀ p1ProdRay20 = 0 ∧ z₀ p1ProdRay21 = 0 := ⟨by simp [z₀], by simp [z₀]⟩
  refine ⟨⟨fun z hz ↦ by rw [Set.mem_singleton_iff.1 hz]; simp,
      fun h ↦ hz₀_ne (Set.mem_singleton_iff.1 (h hz₀_mem))⟩, hsub_irrel, ?_, ?_⟩
  · rw [isQuasiSmoothHypersurface_def]; intro z hz hfz hp
    have hmem : z ∈ {w | MvPolynomial.eval w (exAPoly α₁ α₂) = 0 ∧
        ∀ r, MvPolynomial.eval w (MvPolynomial.pderiv r (exAPoly α₁ α₂)) = 0} := ⟨hfz, hp⟩
    rw [exAPoly_affineSingularLocus hα₁ hα₂] at hmem
    exact ((multiprojectiveFan ![1, 1]).mem_coxRegularOpen_iff.1 hz) (hsub_irrel hmem)
  · rw [isStronglyQuasiSmoothHypersurface_iff, not_not]
    have hz₀_sing : z₀ ∈ {w | MvPolynomial.eval w (exAPoly α₁ α₂) = 0 ∧
        ∀ r, MvPolynomial.eval w (MvPolynomial.pderiv r (exAPoly α₁ α₂)) = 0} := by
      rw [exAPoly_affineSingularLocus hα₁ hα₂]; exact hz₀_mem
    exact ⟨z₀, hz₀_ne, hz₀_sing.1, hz₀_sing.2⟩

/-- Explicit negated-strong-quasi-smoothness theorem for `exAPoly α₁ α₂`. -/
theorem not_isStronglyQuasiSmoothHypersurface_exAPoly {α₁ α₂ : ℕ} (hα₁ : 1 ≤ α₁) (hα₂ : 1 ≤ α₂) :
    ¬ IsStronglyQuasiSmoothHypersurface (multiprojectiveFan ![1, 1]) (exAPoly α₁ α₂) :=
  (isQuasiSmoothHypersurface_exAPoly hα₁ hα₂).2.2.2

/-- First factor component `X₁` of bidegree `(1, α₁ + α₂)` on `ℙ¹ × ℙ¹`. -/
noncomputable def exAVectorField1 (α₁ α₂ : ℕ) (c₁ : ℂ) :
    QuasiHomogeneousVectorField (multiprojectiveFan ![1, 1]) (exADegree α₁ α₂) where
  coeff r := match p1ProdRayFin4.symm r with
    | 0 => c₁ • (MvPolynomial.X p1ProdRay10 ^ 2 * MvPolynomial.X p1ProdRay21 ^ (α₁ + α₂))
    | 1 => -(c₁ • (MvPolynomial.X p1ProdRay10 ^ 2 * MvPolynomial.X p1ProdRay20 ^ α₁ *
        (MvPolynomial.X p1ProdRay20 ^ α₂ + MvPolynomial.X p1ProdRay21 ^ α₂)))
    | 2 => 0 | 3 => 0
  homogeneous r := by
    obtain ⟨i, rfl⟩ := p1ProdRayFin4.surjective r; simp only [Equiv.symm_apply_apply]
    have hw0 (j : Option (Fin ((![1, 1] : Fin 2 → ℕ) 0))) :
        exADegree α₁ α₂ + (multiprojectiveFan ![1, 1]).coxRayWeight
          (multiprojectiveRayEquiv p1ProdDims_one_le ⟨0, j⟩) =
        (multiprojectiveClassGroupEquiv p1ProdDims_one_le).symm ![2, (α₁ : ℤ) + (α₂ : ℤ)] := by
      apply (multiprojectiveClassGroupEquiv p1ProdDims_one_le).injective
      rw [map_add, multiprojectiveClassGroupEquiv_exADegree,
        multiprojectiveClassGroupEquiv_coxRayWeight, AddEquiv.apply_symm_apply]
      ext k; rcases fin2_or k with rfl | rfl <;> [simp [one_add_one_eq_two]; simp]
    rcases fin4_or i with rfl | rfl | rfl | rfl
    · rw [p1ProdRayFin4_0, show exADegree α₁ α₂ + _ = _ by rw [p1ProdRay10_def, hw0 none]]
      exact Submodule.smul_mem _ c₁
        (mem_bideg_of_eq 2 0 0 (α₁ + α₂) (by ring) (by omega) (by omega))
    · rw [p1ProdRayFin4_1, show exADegree α₁ α₂ + _ = _ by
        rw [p1ProdRay11_def, hw0 (some ⟨0, by decide⟩)]]
      refine Submodule.neg_mem _ (Submodule.smul_mem _ c₁ ?_); rw [mul_add]
      exact Submodule.add_mem _
        (mem_bideg_of_eq 2 0 (α₁ + α₂) 0 (by rw [pow_add]; ring) (by omega) (by omega))
        (mem_bideg_of_eq 2 0 α₁ α₂ (by ring) (by omega) rfl)
    · exact Submodule.zero_mem _
    · exact Submodule.zero_mem _

/-- Second factor component `X₂` of bidegree `(1, α₁ + α₂)` on `ℙ¹ × ℙ¹`. -/
noncomputable def exAVectorField2 (α₁ α₂ : ℕ) (hα₂ : 1 ≤ α₂) (c₂ : ℂ) :
    QuasiHomogeneousVectorField (multiprojectiveFan ![1, 1]) (exADegree α₁ α₂) where
  coeff r := match p1ProdRayFin4.symm r with
    | 0 => 0 | 1 => 0
    | 2 => c₂ • (MvPolynomial.X p1ProdRay20 ^ 2 * MvPolynomial.X p1ProdRay21 ^ (α₂ - 1) *
        ((α₂ : ℂ) • (MvPolynomial.X p1ProdRay10 * MvPolynomial.X p1ProdRay20 ^ α₁) +
          ((α₁ + α₂ : ℕ) : ℂ) • (MvPolynomial.X p1ProdRay11 * MvPolynomial.X p1ProdRay21 ^ α₁)))
    | 3 => -(c₂ • (MvPolynomial.X p1ProdRay20 ^ (α₁ + 1) *
        (((α₁ + α₂ : ℕ) : ℂ) • (MvPolynomial.X p1ProdRay10 * MvPolynomial.X p1ProdRay20 ^ α₂) +
          (α₁ : ℂ) • (MvPolynomial.X p1ProdRay10 * MvPolynomial.X p1ProdRay21 ^ α₂))))
  homogeneous r := by
    obtain ⟨i, rfl⟩ := p1ProdRayFin4.surjective r; simp only [Equiv.symm_apply_apply]
    have hw1 (j : Option (Fin ((![1, 1] : Fin 2 → ℕ) 1))) :
        exADegree α₁ α₂ + (multiprojectiveFan ![1, 1]).coxRayWeight
          (multiprojectiveRayEquiv p1ProdDims_one_le ⟨1, j⟩) =
        (multiprojectiveClassGroupEquiv p1ProdDims_one_le).symm
          ![1, (α₁ : ℤ) + (α₂ : ℤ) + 1] := by
      apply (multiprojectiveClassGroupEquiv p1ProdDims_one_le).injective
      rw [map_add, multiprojectiveClassGroupEquiv_exADegree,
        multiprojectiveClassGroupEquiv_coxRayWeight, AddEquiv.apply_symm_apply]
      ext k; rcases fin2_or k with rfl | rfl <;> simp
    rcases fin4_or i with rfl | rfl | rfl | rfl
    · exact Submodule.zero_mem _
    · exact Submodule.zero_mem _
    · rw [p1ProdRayFin4_2, show exADegree α₁ α₂ + _ = _ by rw [p1ProdRay20_def, hw1 none]]
      refine Submodule.smul_mem _ c₂ ?_; rw [mul_add, mul_smul_comm, mul_smul_comm]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _
          (mem_bideg_of_eq 1 0 (2 + α₁) (α₂ - 1) (by rw [pow_add]; ring) (by omega) (by omega)))
        (Submodule.smul_mem _ _
          (mem_bideg_of_eq 0 1 2 (α₂ - 1 + α₁) (by rw [pow_add]; ring) (by omega) (by omega)))
    · rw [p1ProdRayFin4_3, show exADegree α₁ α₂ + _ = _ by
        rw [p1ProdRay21_def, hw1 (some ⟨0, by decide⟩)]]
      refine Submodule.neg_mem _ (Submodule.smul_mem _ c₂ ?_)
      rw [mul_add, mul_smul_comm, mul_smul_comm]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _
          (mem_bideg_of_eq 1 0 (α₁ + 1 + α₂) 0 (by rw [pow_add]; ring) (by omega) (by omega)))
        (Submodule.smul_mem _ _
          (mem_bideg_of_eq 1 0 (α₁ + 1) α₂ (by ring) (by omega) (by omega)))

/-- Combined bidegree-`(1, α₁ + α₂)` vector field `X = X₁ + X₂` on `ℙ¹ × ℙ¹`. -/
noncomputable def exAVectorField (α₁ α₂ : ℕ) (hα₂ : 1 ≤ α₂) (c₁ c₂ : ℂ) :
    QuasiHomogeneousVectorField (multiprojectiveFan ![1, 1]) (exADegree α₁ α₂) :=
  exAVectorField1 α₁ α₂ c₁ + exAVectorField2 α₁ α₂ hα₂ c₂
theorem exAVectorField_def (α₁ α₂ : ℕ) (hα₂ : 1 ≤ α₂) (c₁ c₂ : ℂ) :
    exAVectorField α₁ α₂ hα₂ c₁ c₂ =
      exAVectorField1 α₁ α₂ c₁ + exAVectorField2 α₁ α₂ hα₂ c₂ := by rfl

private theorem p1Prod_toDerivation_apply {δ : (multiprojectiveFan ![1, 1]).ToricClassGroup}
    (X : QuasiHomogeneousVectorField (multiprojectiveFan ![1, 1]) δ)
    (f : (multiprojectiveFan ![1, 1]).CoxRing ℂ) :
    X.toDerivation f =
      X.coeff p1ProdRay10 * MvPolynomial.pderiv p1ProdRay10 f +
      X.coeff p1ProdRay11 * MvPolynomial.pderiv p1ProdRay11 f +
      X.coeff p1ProdRay20 * MvPolynomial.pderiv p1ProdRay20 f +
      X.coeff p1ProdRay21 * MvPolynomial.pderiv p1ProdRay21 f := by
  let _ := Fintype.ofFinite (multiprojectiveFan ![1, 1]).Ray
  rw [X.toDerivation_apply]; dsimp only
  rw [← Equiv.sum_comp p1ProdRayFin4, Fin.sum_univ_four]; simp [add_assoc]

/-- `X₁`, `X₂`, and `X = X₁ + X₂` annihilate `exAPoly α₁ α₂` and leave `{exAPoly α₁ α₂ = 0}`
invariant. -/
theorem exA_invariance (α₁ α₂ : ℕ) (hα₁ : 1 ≤ α₁) (hα₂ : 1 ≤ α₂) (c₁ c₂ : ℂ) :
    (exAVectorField1 α₁ α₂ c₁).toDerivation (exAPoly α₁ α₂) = 0 ∧
    (exAVectorField2 α₁ α₂ hα₂ c₂).toDerivation (exAPoly α₁ α₂) = 0 ∧
    (exAVectorField α₁ α₂ hα₂ c₁ c₂).toDerivation (exAPoly α₁ α₂) = 0 ∧
    IsFoliationInvariantHypersurface (multiprojectiveFan ![1, 1])
      (exAVectorField1 α₁ α₂ c₁) (exAPoly α₁ α₂) ∧
    IsFoliationInvariantHypersurface (multiprojectiveFan ![1, 1])
      (exAVectorField2 α₁ α₂ hα₂ c₂) (exAPoly α₁ α₂) ∧
    IsFoliationInvariantHypersurface (multiprojectiveFan ![1, 1])
      (exAVectorField α₁ α₂ hα₂ c₁ c₂) (exAPoly α₁ α₂) := by
  obtain ⟨hp10, hp11, hp20, hp21⟩ := pderiv_exAPoly α₁ α₂
  have h1 : (exAVectorField1 α₁ α₂ c₁).toDerivation (exAPoly α₁ α₂) = 0 := by
    rw [p1Prod_toDerivation_apply, hp10, hp11]
    simp only [exAVectorField1, p1ProdRayFin4_symm_10, p1ProdRayFin4_symm_11,
      p1ProdRayFin4_symm_20, p1ProdRayFin4_symm_21, Algebra.smul_def, MvPolynomial.algebraMap_eq,
      zero_mul, add_zero, pow_add]; ring
  have h2 : (exAVectorField2 α₁ α₂ hα₂ c₂).toDerivation (exAPoly α₁ α₂) = 0 := by
    rw [p1Prod_toDerivation_apply, hp20, hp21]
    simp only [exAVectorField2, p1ProdRayFin4_symm_10, p1ProdRayFin4_symm_11,
      p1ProdRayFin4_symm_20, p1ProdRayFin4_symm_21, Algebra.smul_def, MvPolynomial.algebraMap_eq,
      MvPolynomial.C_eq_natCast, zero_mul, zero_add]
    have hp20a : (MvPolynomial.X p1ProdRay20 : (multiprojectiveFan ![1, 1]).CoxRing ℂ) ^
        (α₁ + α₂ - 1) = MvPolynomial.X p1ProdRay20 ^ (α₁ - 1) * MvPolynomial.X p1ProdRay20 ^ α₂ :=
      by rw [← pow_add, show α₁ - 1 + α₂ = α₁ + α₂ - 1 by omega]
    have hp20b : (MvPolynomial.X p1ProdRay20 : (multiprojectiveFan ![1, 1]).CoxRing ℂ) ^
        (α₁ + 1) = MvPolynomial.X p1ProdRay20 ^ 2 * MvPolynomial.X p1ProdRay20 ^ (α₁ - 1) := by
      rw [← pow_add, show 2 + (α₁ - 1) = α₁ + 1 by omega]
    have hp21a : (MvPolynomial.X p1ProdRay21 : (multiprojectiveFan ![1, 1]).CoxRing ℂ) ^
        (α₁ + α₂ - 1) = MvPolynomial.X p1ProdRay21 ^ (α₂ - 1) * MvPolynomial.X p1ProdRay21 ^ α₁ :=
      by rw [← pow_add, show α₂ - 1 + α₁ = α₁ + α₂ - 1 by omega]
    rw [hp20a, hp20b, hp21a]; ring
  have h12 : (exAVectorField α₁ α₂ hα₂ c₁ c₂).toDerivation (exAPoly α₁ α₂) = 0 := by
    rw [exAVectorField_def, QuasiHomogeneousVectorField.toDerivation_add, add_apply, h1, h2,
      add_zero]
  exact ⟨h1, h2, h12,
    (isFoliationInvariantHypersurface_def _ _ _).2 ⟨0, by rw [h1, zero_mul]⟩,
    (isFoliationInvariantHypersurface_def _ _ _).2 ⟨0, by rw [h2, zero_mul]⟩,
    (isFoliationInvariantHypersurface_def _ _ _).2 ⟨0, by rw [h12, zero_mul]⟩⟩

/-- Whenever `(c₁, c₂) ≠ (0, 0)`, `(exAVectorField α₁ α₂ hα₂ c₁ c₂).toDerivation` does not
belong to `(multiprojectiveFan ![1, 1]).radialModule ℂ`. -/
theorem exAVectorField_notMem_radialModule {α₁ α₂ : ℕ} (hα₂ : 1 ≤ α₂)
    {c₁ c₂ : ℂ} (hc : (c₁, c₂) ≠ (0, 0)) :
    (exAVectorField α₁ α₂ hα₂ c₁ c₂).toDerivation ∉
      (multiprojectiveFan ![1, 1]).radialModule ℂ := by
  rw [mem_radialModule_p1Prod_iff]; rintro ⟨g₀, g₁, hg⟩
  let z : (multiprojectiveFan ![1, 1]).Ray → ℂ := ![1, 0, 1, 0] ∘ p1ProdRayFin4.symm
  have hz10 : z p1ProdRay10 = 1 := by simp [z]
  have hz11 : z p1ProdRay11 = 0 := by simp [z]
  have hz20 : z p1ProdRay20 = 1 := by simp [z]
  have hz21 : z p1ProdRay21 = 0 := by simp [z]
  by_cases hc₁ : c₁ ≠ 0
  · have hX11 := Derivation.congr_fun hg (MvPolynomial.X p1ProdRay11)
    rw [QuasiHomogeneousVectorField.toDerivation_X, add_apply, smul_apply, smul_apply,
      p1ProdRay11_def, radialDerivation_multiprojective_X, radialDerivation_multiprojective_X]
      at hX11
    have hev := congrArg (MvPolynomial.eval z) hX11
    simp only [exAVectorField_def, QuasiHomogeneousVectorField.add_coeff, exAVectorField1,
      exAVectorField2, ← p1ProdRay11_def, p1ProdRayFin4_symm_11, add_zero, Algebra.smul_def,
      MvPolynomial.algebraMap_eq, ↓reduceIte, show (0 : Fin 2) ≠ 1 by decide, map_neg, map_mul,
      map_add, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X, hz10, hz11, hz20, hz21,
      zero_pow (by omega : α₂ ≠ 0), one_pow, mul_one, mul_zero] at hev
    exact hc₁ (neg_eq_zero.1 hev)
  · push Not at hc₁; have hc₂ : c₂ ≠ 0 := fun hc₂ ↦ hc (Prod.ext hc₁ hc₂)
    have hX21 := Derivation.congr_fun hg (MvPolynomial.X p1ProdRay21)
    rw [QuasiHomogeneousVectorField.toDerivation_X, add_apply, smul_apply, smul_apply,
      p1ProdRay21_def, radialDerivation_multiprojective_X, radialDerivation_multiprojective_X]
      at hX21
    have hev := congrArg (MvPolynomial.eval z) hX21
    simp only [exAVectorField_def, QuasiHomogeneousVectorField.add_coeff, exAVectorField1,
      exAVectorField2, ← p1ProdRay21_def, p1ProdRayFin4_symm_21, zero_add, Algebra.smul_def,
      MvPolynomial.algebraMap_eq, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, map_neg, map_mul,
      map_add, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X, hz10, hz20, hz21,
      zero_pow (by omega : α₂ ≠ 0), one_pow, mul_one, one_mul, mul_zero, add_zero] at hev
    exact (mul_eq_zero.1 (neg_eq_zero.1 hev)).elim hc₂ (Nat.cast_ne_zero.2 (by omega))

/-- When `c₁ ≠ 0`, `(exAVectorField1 α₁ α₂ c₁).toDerivation ∉ radialModule ℂ`. -/
theorem exAVectorField1_notMem_radialModule {α₁ α₂ : ℕ} (hα₂ : 1 ≤ α₂)
    {c₁ : ℂ} (hc₁ : c₁ ≠ 0) :
    (exAVectorField1 α₁ α₂ c₁).toDerivation ∉ (multiprojectiveFan ![1, 1]).radialModule ℂ := by
  have heq : exAVectorField1 α₁ α₂ c₁ = exAVectorField α₁ α₂ hα₂ c₁ 0 := by
    apply QuasiHomogeneousVectorField.ext; funext r
    obtain ⟨i, rfl⟩ := p1ProdRayFin4.surjective r
    rcases fin4_or i with rfl | rfl | rfl | rfl <;> simp [exAVectorField_def, exAVectorField2]
  rw [heq]; exact exAVectorField_notMem_radialModule hα₂ (by simp [hc₁])

/-- Embedding `Fin 2 ↪ (multiprojectiveFan ![1, 1]).Ray` selecting `(ρ_{1,0}, ρ_{1,1})`. -/
noncomputable def exARayEmb : Fin 2 ↪ (multiprojectiveFan ![1, 1]).Ray where
  toFun := ![p1ProdRay10, p1ProdRay11]
  inj' j₁ j₂ h := by
    rcases fin2_or j₁ with rfl | rfl <;> rcases fin2_or j₂ with rfl | rfl <;>
      first | rfl | exact absurd h r10_ne_11 | exact absurd h r10_ne_11.symm
@[simp] theorem exARayEmb_zero : exARayEmb 0 = p1ProdRay10 := by rfl
@[simp] theorem exARayEmb_one : exARayEmb 1 = p1ProdRay11 := by rfl

private theorem dvd_X_of_aeval_update_zero {σ : Type*} [DecidableEq σ] (r : σ)
    {p : MvPolynomial σ ℂ}
    (hp : (MvPolynomial.aeval (Function.update MvPolynomial.X r (0 : MvPolynomial σ ℂ)) :
      MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial σ ℂ) p = 0) :
    ∃ q : MvPolynomial σ ℂ, p = MvPolynomial.X r * q := by
  let φ : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial σ ℂ :=
    MvPolynomial.aeval (Function.update MvPolynomial.X r 0)
  have hterm (d : σ →₀ ℕ) (c : ℂ) :
      φ (MvPolynomial.monomial d c) = if d r = 0 then MvPolynomial.monomial d c else 0 := by
    change MvPolynomial.aeval _ _ = _; rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
    by_cases hdr : d r = 0
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hdr).elim, MvPolynomial.monomial_eq]
      congr 1; refine Finsupp.prod_congr fun s hs ↦ ?_
      rw [Function.update_of_ne (fun hEq : s = r ↦ Finsupp.mem_support_iff.1 hs (by rwa [hEq]))]
    · rw [ite_eq_right_iff.mpr fun h ↦ (hdr h).elim, Finsupp.prod,
        Finset.prod_eq_zero (Finsupp.mem_support_iff.2 hdr), mul_zero]
      rw [Function.update_self, zero_pow hdr]
  have hcoeff_zero (d : σ →₀ ℕ) (hdr : d r = 0) : p.coeff d = 0 := by
    have heq := congrArg (fun f : MvPolynomial σ ℂ ↦ f.coeff d) hp
    change (φ p).coeff d = (0 : MvPolynomial σ ℂ).coeff d at heq
    rw [p.as_sum, map_sum, Finset.sum_congr rfl fun b _ ↦ hterm b (p.coeff b),
      MvPolynomial.coeff_sum, show (0 : MvPolynomial σ ℂ).coeff d = 0 from rfl,
      Finset.sum_eq_single d] at heq
    · simpa [hdr] using heq
    · intro b _ hbd; split_ifs <;> simp [MvPolynomial.coeff_monomial, hbd]
    · intro hd_not; simp [MvPolynomial.notMem_support_iff.1 hd_not]
  refine ⟨∑ d ∈ p.support, MvPolynomial.monomial (d - Finsupp.single r 1) (p.coeff d), ?_⟩
  conv_lhs => rw [p.as_sum]
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hdr : d r ≠ 0 := fun h0 ↦ MvPolynomial.mem_support_iff.1 hd (hcoeff_zero d h0)
  rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, add_comm,
    Finsupp.sub_add_single_one_cancel hdr]

private theorem pow_X_dvd_of_mul_eq {σ : Type*} [DecidableEq σ] (r : σ) {g₀ : MvPolynomial σ ℂ}
    (hg₀ : (MvPolynomial.aeval (Function.update MvPolynomial.X r (0 : MvPolynomial σ ℂ)) :
      MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial σ ℂ) g₀ ≠ 0) :
    ∀ (n : ℕ) {m c : MvPolynomial σ ℂ},
      g₀ * c = MvPolynomial.X r ^ n * m → ∃ q, c = MvPolynomial.X r ^ n * q
  | 0, _, c, _ => ⟨c, by simp⟩
  | n + 1, m, c, h => by
    let φ : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial σ ℂ :=
      MvPolynomial.aeval (Function.update MvPolynomial.X r 0)
    have hφ : φ g₀ * φ c = 0 := by
      have hev := congrArg φ h
      rw [map_mul, map_mul, map_pow, show φ (MvPolynomial.X r) = 0 by simp [φ]] at hev
      simpa [zero_pow (Nat.succ_ne_zero n)] using hev
    obtain ⟨c', rfl⟩ := dvd_X_of_aeval_update_zero r ((mul_eq_zero.1 hφ).resolve_left hg₀)
    have hcancel : g₀ * c' = MvPolynomial.X r ^ n * m :=
      mul_left_cancel₀ (MvPolynomial.X_ne_zero r) (by linear_combination h)
    obtain ⟨q, rfl⟩ := pow_X_dvd_of_mul_eq r hg₀ n hcancel
    exact ⟨q, by rw [pow_succ']; ring⟩

/-- **Regular Sequence Property of `[∂f/∂z_{1,0}, ∂f/∂z_{1,1}]`**: for `1 ≤ α₁, α₂`, the partial
derivatives `[∂f/∂z_{1,0}, ∂f/∂z_{1,1}]` of `exAPoly α₁ α₂` form a regular sequence. -/
theorem exAPoly_pderiv_isRegular {α₁ α₂ : ℕ} (hα₁ : 1 ≤ α₁) (hα₂ : 1 ≤ α₂) :
    RingTheory.Sequence.IsRegular ((multiprojectiveFan ![1, 1]).CoxRing ℂ)
      (List.ofFn fun j : Fin 2 ↦ MvPolynomial.pderiv (exARayEmb j) (exAPoly α₁ α₂)) := by
  classical
  obtain ⟨hp10, hp11, -, -⟩ := pderiv_exAPoly α₁ α₂
  let R := (multiprojectiveFan ![1, 1]).CoxRing ℂ
  let g₀ : R := MvPolynomial.pderiv p1ProdRay10 (exAPoly α₁ α₂)
  let g₁ : R := MvPolynomial.pderiv p1ProdRay11 (exAPoly α₁ α₂)
  have hlist : (List.ofFn fun j : Fin 2 ↦ MvPolynomial.pderiv (exARayEmb j) (exAPoly α₁ α₂)) =
      [g₀, g₁] := by simp [List.ofFn_succ, g₀, g₁]
  rw [hlist, RingTheory.Sequence.isRegular_iff]
  let φ : R →ₐ[ℂ] R := MvPolynomial.aeval (Function.update MvPolynomial.X p1ProdRay21 0)
  have hφg₀ : φ g₀ ≠ 0 := by
    have hφ_eq : φ g₀ = MvPolynomial.X p1ProdRay20 ^ (α₁ + α₂) := by
      dsimp only [g₀, φ]
      rw [hp10, map_add, map_mul, map_pow, map_pow, map_pow, MvPolynomial.aeval_X,
        MvPolynomial.aeval_X, Function.update_self, Function.update_of_ne r20_ne_21,
        zero_pow (by omega : α₂ ≠ 0), mul_zero, add_zero]
    rw [hφ_eq]; intro h0
    have hev := congrArg (MvPolynomial.eval (fun _ ↦ (1 : ℂ))) h0; simp at hev
  have hg₀_ne : g₀ ≠ 0 := fun h0 ↦ hφg₀ (by simp [h0])
  refine ⟨?_, ?_⟩
  · rw [RingTheory.Sequence.isWeaklyRegular_cons_iff,
      RingTheory.Sequence.isWeaklyRegular_singleton_iff]
    refine ⟨fun _ _ h ↦ mul_left_cancel₀ hg₀_ne h, ?_⟩
    rw [TauCeti.isSMulRegular_quotSMulTop_iff]; intro m c hmc
    simp only [smul_eq_mul, g₁, hp11] at hmc
    obtain ⟨q, rfl⟩ := pow_X_dvd_of_mul_eq p1ProdRay21 hφg₀ (α₁ + α₂) hmc
    have hm_eq : m = g₀ * q :=
      mul_left_cancel₀ (pow_ne_zero (α₁ + α₂) (MvPolynomial.X_ne_zero p1ProdRay21))
        (by linear_combination -hmc)
    exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).2 ⟨q, trivial, hm_eq.symm⟩
  · intro htop
    have h1_mem : (1 : R) ∈ Ideal.ofList [g₀, g₁] • (⊤ : Submodule R R) := htop ▸ Submodule.mem_top
    rw [Ideal.smul_eq_mul, Ideal.mul_top, Ideal.ofList_cons, Ideal.ofList_singleton,
      ← Ideal.span_union, Set.singleton_union, Ideal.mem_span_pair] at h1_mem
    obtain ⟨u, v, huv⟩ := h1_mem
    have hev := congrArg (MvPolynomial.eval (0 : (multiprojectiveFan ![1, 1]).Ray → ℂ)) huv
    simp [g₀, g₁, hp10, hp11, zero_pow (by omega : α₁ + α₂ ≠ 0),
      zero_pow (by omega : α₂ ≠ 0)] at hev

/-- **Joint Instantiation of Normal Form 2 and Poincaré Problem 2 for Example A**. -/
theorem exA_normal_form_two_and_poincare_bound {α₁ α₂ : ℕ} (hα₁ : 1 ≤ α₁) (hα₂ : 1 ≤ α₂)
    (c₁ c₂ : ℂ) :
    let a₀ : (multiprojectiveFan ![1, 1]).Ray → ℂ :=
      fun r ↦ (multiprojectiveRadialRelation p1ProdDims_one_le 0 r : ℂ)
    let ha₀ := (isRayRelation_multiprojectiveRadialRelation p1ProdDims_one_le 0).intCast ℂ
    (∀ r ∉ Set.range exARayEmb, a₀ r = 0) ∧
    (multiprojectiveFan ![1, 1]).eulerWeight a₀ ha₀ (exADegree α₁ α₂) = 1 ∧
    (∀ r ∉ Set.range exARayEmb, (exAVectorField1 α₁ α₂ c₁).coeff r = 0) ∧
    (∃ (g : (multiprojectiveFan ![1, 1]).CoxRing ℂ)
        (P : Fin 2 → Fin 2 → (multiprojectiveFan ![1, 1]).CoxRing ℂ),
      g ∈ (multiprojectiveFan ![1, 1]).coxHomogeneousSubmodule ℂ (exADegree α₁ α₂) ∧
      (exAVectorField1 α₁ α₂ c₁).toDerivation (exAPoly α₁ α₂) = g * exAPoly α₁ α₂ ∧
      (∀ j₁ j₂, P j₁ j₂ ∈ (multiprojectiveFan ![1, 1]).coxHomogeneousSubmodule ℂ
        (exADegree α₁ α₂ + (multiprojectiveFan ![1, 1]).coxRayWeight (exARayEmb j₁) +
          (multiprojectiveFan ![1, 1]).coxRayWeight (exARayEmb j₂) - exADegree α₁ α₂)) ∧
      (exAVectorField1 α₁ α₂ c₁).toDerivation =
        (∑ j₁ : Fin 2, ∑ j₂ ∈ Finset.univ.filter (j₁ < ·),
          P j₁ j₂ • koszulHamiltonianDerivation (exAPoly α₁ α₂)
            (exARayEmb j₁) (exARayEmb j₂)) +
        (((multiprojectiveFan ![1, 1]).eulerWeight a₀ ha₀ (exADegree α₁ α₂))⁻¹ • g) •
          (multiprojectiveFan ![1, 1]).radialDerivation a₀ ∧
      (exAVectorField α₁ α₂ hα₂ c₁ c₂).toDerivation =
        (exAVectorField1 α₁ α₂ c₁).toDerivation +
          (exAVectorField2 α₁ α₂ hα₂ c₂).toDerivation) ∧
    (c₁ ≠ 0 → ∀ k : Fin 2,
      multiprojectiveClassGroupEquiv p1ProdDims_one_le (exADegree α₁ α₂) k ≤
        multiprojectiveClassGroupEquiv p1ProdDims_one_le (exADegree α₁ α₂) k + 2) := by
  intro a₀ ha₀
  have ha_supp : ∀ r ∉ Set.range exARayEmb, a₀ r = 0 := fun r hr ↦ by
    obtain ⟨i, rfl⟩ := p1ProdRayFin4.surjective r
    rcases fin4_or i with rfl | rfl | rfl | rfl
    · exact (hr ⟨0, exARayEmb_zero⟩).elim
    · exact (hr ⟨1, exARayEmb_one⟩).elim
    · simp [a₀, p1ProdRay20_def]
    · simp [a₀, p1ProdRay21_def]
  have hw : (multiprojectiveFan ![1, 1]).eulerWeight a₀ ha₀ (exADegree α₁ α₂) = 1 := by
    rw [Fan.eulerWeight_intCast
        (ha := isRayRelation_multiprojectiveRadialRelation p1ProdDims_one_le 0),
      eulerWeight_multiprojectiveRadialRelation, multiprojectiveClassGroupEquiv_exADegree]; simp
  have hX₁_supp : ∀ r ∉ Set.range exARayEmb, (exAVectorField1 α₁ α₂ c₁).coeff r = 0 :=
    fun r hr ↦ by
      obtain ⟨i, rfl⟩ := p1ProdRayFin4.surjective r
      rcases fin4_or i with rfl | rfl | rfl | rfl
      · exact (hr ⟨0, exARayEmb_zero⟩).elim
      · exact (hr ⟨1, exARayEmb_one⟩).elim
      · simp [exAVectorField1]
      · simp [exAVectorField1]
  have hinv₁ := (exA_invariance α₁ α₂ hα₁ hα₂ c₁ c₂).2.2.2.1
  have hreg := exAPoly_pderiv_isRegular hα₁ hα₂
  have hnf := normal_form_two_of_isRegular exARayEmb
    (exAPoly_mem_coxHomogeneousSubmodule α₁ α₂) ha₀ ha_supp (by rw [hw]; exact one_ne_zero) hreg
    (exAVectorField_def α₁ α₂ hα₂ c₁ c₂) hX₁_supp hinv₁
  refine ⟨ha_supp, hw, hX₁_supp, hnf, fun hc₁ k ↦ ?_⟩
  let degk : (multiprojectiveFan ![1, 1]).ToricClassGroup →+ ℤ :=
    (Pi.evalAddMonoidHom (fun _ : Fin 2 ↦ ℤ) k).comp
      (multiprojectiveClassGroupEquiv p1ProdDims_one_le).toAddMonoidHom
  have hbound := poincare_problem_two_of_isRegular exARayEmb
    (exAPoly_mem_coxHomogeneousSubmodule α₁ α₂) ha₀ ha_supp (by rw [hw]; exact one_ne_zero)
    hX₁_supp hinv₁ (exAVectorField1_notMem_radialModule hα₂ hc₁) (le_rfl : 2 ≤ 2) hreg
    (degCoord := degk) (fun _ _ hP hP0 ↦ multiprojective_degree_nonneg p1ProdDims_one_le k hP hP0)
  have hsup_le : ((Finset.univ.filter fun p : Fin 2 × Fin 2 ↦ p.1 < p.2).sup'
      (orderedPairs_nonempty_of_two_le (le_rfl : 2 ≤ 2))
      fun p ↦ degk ((multiprojectiveFan ![1, 1]).coxRayWeight (exARayEmb p.1)) +
        degk ((multiprojectiveFan ![1, 1]).coxRayWeight (exARayEmb p.2))) ≤ 2 := by
    refine Finset.sup'_le _ _ fun p _ ↦ ?_
    have hd (j : Fin 2) : degk ((multiprojectiveFan ![1, 1]).coxRayWeight (exARayEmb j)) ≤ 1 := by
      dsimp [degk]
      rcases fin2_or j with rfl | rfl <;>
        [rw [exARayEmb_zero, p1ProdRay10_def, multiprojectiveClassGroupEquiv_coxRayWeight];
         rw [exARayEmb_one, p1ProdRay11_def, multiprojectiveClassGroupEquiv_coxRayWeight]] <;>
        (rcases fin2_or k with rfl | rfl <;> simp)
    have h1 := hd p.1; have h2 := hd p.2; omega
  dsimp [degk] at hbound hsup_le; omega

end ExampleA

/-! ### 3. Necessity of Quasi-Smoothness on `ℙ¹ × ℙ¹` -/

section ExampleB

/-- Bidegree `(1, 1)` in `(multiprojectiveFan ![1, 1]).ToricClassGroup`. -/
noncomputable def exBVectorFieldDegree : (multiprojectiveFan ![1, 1]).ToricClassGroup :=
  (multiprojectiveClassGroupEquiv p1ProdDims_one_le).symm ![1, 1]
theorem exBVectorFieldDegree_def :
    exBVectorFieldDegree = (multiprojectiveClassGroupEquiv p1ProdDims_one_le).symm ![1, 1] := by
  rfl
@[simp] theorem multiprojectiveClassGroupEquiv_exBVectorFieldDegree :
    multiprojectiveClassGroupEquiv p1ProdDims_one_le exBVectorFieldDegree = ![1, 1] :=
  (multiprojectiveClassGroupEquiv p1ProdDims_one_le).apply_symm_apply _

/-- Exponent-repaired bidegree-`(1, 1)` vector field
`X = z_{1,0}^2 z_{2,1} ∂_{z_{1,0}} + z_{2,0}^2 z_{1,1} ∂_{z_{2,0}}` on `ℙ¹ × ℙ¹`. -/
noncomputable def exBVectorField :
    QuasiHomogeneousVectorField (multiprojectiveFan ![1, 1]) exBVectorFieldDegree where
  coeff r := match p1ProdRayFin4.symm r with
    | 0 => MvPolynomial.X p1ProdRay10 ^ 2 * MvPolynomial.X p1ProdRay21
    | 1 => 0
    | 2 => MvPolynomial.X p1ProdRay20 ^ 2 * MvPolynomial.X p1ProdRay11
    | 3 => 0
  homogeneous r := by
    obtain ⟨i, rfl⟩ := p1ProdRayFin4.surjective r; simp only [Equiv.symm_apply_apply]
    rcases fin4_or i with rfl | rfl | rfl | rfl
    · have hw : exBVectorFieldDegree + (multiprojectiveFan ![1, 1]).coxRayWeight p1ProdRay10 =
          (multiprojectiveClassGroupEquiv p1ProdDims_one_le).symm ![2, 1] := by
        apply (multiprojectiveClassGroupEquiv p1ProdDims_one_le).injective
        rw [map_add, multiprojectiveClassGroupEquiv_exBVectorFieldDegree, p1ProdRay10_def,
          multiprojectiveClassGroupEquiv_coxRayWeight, AddEquiv.apply_symm_apply]
        ext k; rcases fin2_or k with rfl | rfl <;> [simp [one_add_one_eq_two]; simp]
      rw [p1ProdRayFin4_0, hw]; exact mem_bideg_of_eq 2 0 0 1 (by ring) (by omega) (by omega)
    · exact Submodule.zero_mem _
    · have hw : exBVectorFieldDegree + (multiprojectiveFan ![1, 1]).coxRayWeight p1ProdRay20 =
          (multiprojectiveClassGroupEquiv p1ProdDims_one_le).symm ![1, 2] := by
        apply (multiprojectiveClassGroupEquiv p1ProdDims_one_le).injective
        rw [map_add, multiprojectiveClassGroupEquiv_exBVectorFieldDegree, p1ProdRay20_def,
          multiprojectiveClassGroupEquiv_coxRayWeight, AddEquiv.apply_symm_apply]
        ext k; rcases fin2_or k with rfl | rfl <;> [simp; simp [one_add_one_eq_two]]
      rw [p1ProdRayFin4_2, hw]; exact mem_bideg_of_eq 0 1 2 0 (by ring) (by omega) (by omega)
    · exact Submodule.zero_mem _

/-- Bidegree `(α, β)` in `(multiprojectiveFan ![1, 1]).ToricClassGroup`. -/
noncomputable def exBDegree (α β : ℕ) : (multiprojectiveFan ![1, 1]).ToricClassGroup :=
  (multiprojectiveClassGroupEquiv p1ProdDims_one_le).symm ![(α : ℤ), (β : ℤ)]
theorem exBDegree_def (α β : ℕ) :
    exBDegree α β = (multiprojectiveClassGroupEquiv p1ProdDims_one_le).symm ![(α : ℤ), (β : ℤ)] :=
  by rfl
@[simp] theorem multiprojectiveClassGroupEquiv_exBDegree (α β : ℕ) :
    multiprojectiveClassGroupEquiv p1ProdDims_one_le (exBDegree α β) = ![(α : ℤ), (β : ℤ)] :=
  (multiprojectiveClassGroupEquiv p1ProdDims_one_le).apply_symm_apply _

/-- Non-quasi-smooth invariant monomial `z_{1,0}^α z_{2,0}^β` of bidegree `(α, β)` on `ℙ¹ × ℙ¹`. -/
noncomputable def exBPoly (α β : ℕ) : (multiprojectiveFan ![1, 1]).CoxRing ℂ :=
  MvPolynomial.X p1ProdRay10 ^ α * MvPolynomial.X p1ProdRay20 ^ β
theorem exBPoly_def (α β : ℕ) :
    exBPoly α β = MvPolynomial.X p1ProdRay10 ^ α * MvPolynomial.X p1ProdRay20 ^ β := by rfl

/-- `exBPoly α β` is homogeneous of bidegree `(α, β)`. -/
theorem exBPoly_mem_coxHomogeneousSubmodule (α β : ℕ) :
    exBPoly α β ∈ (multiprojectiveFan ![1, 1]).coxHomogeneousSubmodule ℂ (exBDegree α β) := by
  rw [exBPoly_def, exBDegree_def]; exact mem_bideg_of_eq α 0 β 0 (by ring) (by omega) (by omega)

/-- `exBVectorField.toDerivation` does not belong to `(multiprojectiveFan ![1, 1]).radialModule ℂ`.
-/
theorem exBVectorField_notMem_radialModule :
    exBVectorField.toDerivation ∉ (multiprojectiveFan ![1, 1]).radialModule ℂ := by
  rw [mem_radialModule_p1Prod_iff]; rintro ⟨g₀, g₁, hg⟩
  have h11 := Derivation.congr_fun hg (MvPolynomial.X p1ProdRay11)
  have h10 := Derivation.congr_fun hg (MvPolynomial.X p1ProdRay10)
  rw [QuasiHomogeneousVectorField.toDerivation_X, add_apply, smul_apply, smul_apply,
    p1ProdRay11_def, radialDerivation_multiprojective_X, radialDerivation_multiprojective_X] at h11
  rw [QuasiHomogeneousVectorField.toDerivation_X, add_apply, smul_apply, smul_apply,
    p1ProdRay10_def, radialDerivation_multiprojective_X, radialDerivation_multiprojective_X] at h10
  simp only [exBVectorField, ← p1ProdRay11_def, ← p1ProdRay10_def, p1ProdRayFin4_symm_11,
    p1ProdRayFin4_symm_10, ↓reduceIte, show (0 : Fin 2) ≠ 1 by decide, smul_eq_mul,
    mul_zero, add_zero] at h11 h10
  have hg₀ : g₀ = 0 := (mul_eq_zero.1 h11.symm).resolve_right (MvPolynomial.X_ne_zero _)
  rw [hg₀, zero_mul] at h10
  have hev := congrArg (MvPolynomial.eval (fun _ ↦ (1 : ℂ))) h10; simp at hev

/-- For `1 ≤ α, β`, `{exBPoly α β = 0}` is invariant under `exBVectorField`. -/
theorem isFoliationInvariantHypersurface_exBPoly {α β : ℕ} (hα : 1 ≤ α) (hβ : 1 ≤ β) :
    IsFoliationInvariantHypersurface (multiprojectiveFan ![1, 1]) exBVectorField (exBPoly α β) := by
  rw [isFoliationInvariantHypersurface_def]
  refine ⟨(α : ℂ) • (MvPolynomial.X p1ProdRay10 * MvPolynomial.X p1ProdRay21) +
    (β : ℂ) • (MvPolynomial.X p1ProdRay11 * MvPolynomial.X p1ProdRay20), ?_⟩
  rw [p1Prod_toDerivation_apply, exBPoly_def]
  simp only [exBVectorField, p1ProdRayFin4_symm_10, p1ProdRayFin4_symm_11, p1ProdRayFin4_symm_20,
    p1ProdRayFin4_symm_21, zero_mul, add_zero, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_pow,
    MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_X_of_ne r10_ne_20.symm,
    MvPolynomial.pderiv_X_of_ne r10_ne_20, Algebra.smul_def, MvPolynomial.algebraMap_eq,
    MvPolynomial.C_eq_natCast, mul_zero, mul_one, zero_add]
  have hpα : (MvPolynomial.X p1ProdRay10 : (multiprojectiveFan ![1, 1]).CoxRing ℂ) ^ 2 *
      MvPolynomial.X p1ProdRay10 ^ (α - 1) =
      MvPolynomial.X p1ProdRay10 * MvPolynomial.X p1ProdRay10 ^ α := by
    rw [← pow_add, ← pow_succ', show 2 + (α - 1) = α + 1 by omega]
  have hpβ : (MvPolynomial.X p1ProdRay20 : (multiprojectiveFan ![1, 1]).CoxRing ℂ) ^ 2 *
      MvPolynomial.X p1ProdRay20 ^ (β - 1) =
      MvPolynomial.X p1ProdRay20 * MvPolynomial.X p1ProdRay20 ^ β := by
    rw [← pow_add, ← pow_succ', show 2 + (β - 1) = β + 1 by omega]
  calc MvPolynomial.X p1ProdRay10 ^ 2 * MvPolynomial.X p1ProdRay21 *
        ((α : (multiprojectiveFan ![1, 1]).CoxRing ℂ) * MvPolynomial.X p1ProdRay10 ^ (α - 1) *
          MvPolynomial.X p1ProdRay20 ^ β) +
      MvPolynomial.X p1ProdRay20 ^ 2 * MvPolynomial.X p1ProdRay11 *
        (MvPolynomial.X p1ProdRay10 ^ α *
          ((β : (multiprojectiveFan ![1, 1]).CoxRing ℂ) * MvPolynomial.X p1ProdRay20 ^ (β - 1)))
      = (α : (multiprojectiveFan ![1, 1]).CoxRing ℂ) * MvPolynomial.X p1ProdRay21 *
          (MvPolynomial.X p1ProdRay10 ^ 2 * MvPolynomial.X p1ProdRay10 ^ (α - 1)) *
          MvPolynomial.X p1ProdRay20 ^ β +
        (β : (multiprojectiveFan ![1, 1]).CoxRing ℂ) * MvPolynomial.X p1ProdRay11 *
          MvPolynomial.X p1ProdRay10 ^ α *
          (MvPolynomial.X p1ProdRay20 ^ 2 * MvPolynomial.X p1ProdRay20 ^ (β - 1)) := by ring
    _ = _ := by rw [hpα, hpβ]; ring

/-- **Exact Affine Singular Locus of `exBPoly α β`** (`2 ≤ α, β`):
`{z | f(z) = 0 ∧ ∀ r, ∂_r f(z) = 0} = {z | z_{1,0} = 0 ∨ z_{2,0} = 0}`. -/
theorem exBPoly_affineSingularLocus {α β : ℕ} (hα : 2 ≤ α) (hβ : 2 ≤ β) :
    {z : (multiprojectiveFan ![1, 1]).Ray → ℂ |
      MvPolynomial.eval z (exBPoly α β) = 0 ∧
        ∀ r, MvPolynomial.eval z (MvPolynomial.pderiv r (exBPoly α β)) = 0} =
      {z | z p1ProdRay10 = 0 ∨ z p1ProdRay20 = 0} := by
  ext z; simp only [Set.mem_ofPred_eq, p1ProdRay_forall]
  refine ⟨fun ⟨hfz, _⟩ ↦ ?_, fun hor ↦ ?_⟩
  · simp only [exBPoly_def, map_mul, map_pow, MvPolynomial.eval_X] at hfz
    exact (mul_eq_zero.1 hfz).imp eq_zero_of_pow_eq_zero eq_zero_of_pow_eq_zero
  · have hp10 : MvPolynomial.pderiv p1ProdRay10 (exBPoly α β) =
        (α : (multiprojectiveFan ![1, 1]).CoxRing ℂ) *
          MvPolynomial.X p1ProdRay10 ^ (α - 1) * MvPolynomial.X p1ProdRay20 ^ β := by
      simp [exBPoly_def, MvPolynomial.pderiv_X_of_ne r10_ne_20.symm]; ring
    have hp11 : MvPolynomial.pderiv p1ProdRay11 (exBPoly α β) = 0 := by
      simp [exBPoly_def, MvPolynomial.pderiv_X_of_ne r10_ne_11,
        MvPolynomial.pderiv_X_of_ne r11_ne_20.symm]
    have hp20 : MvPolynomial.pderiv p1ProdRay20 (exBPoly α β) =
        MvPolynomial.X p1ProdRay10 ^ α *
          ((β : (multiprojectiveFan ![1, 1]).CoxRing ℂ) *
            MvPolynomial.X p1ProdRay20 ^ (β - 1)) := by
      simp [exBPoly_def, MvPolynomial.pderiv_X_of_ne r10_ne_20]
    have hp21 : MvPolynomial.pderiv p1ProdRay21 (exBPoly α β) = 0 := by
      simp [exBPoly_def, MvPolynomial.pderiv_X_of_ne r10_ne_21,
        MvPolynomial.pderiv_X_of_ne r20_ne_21]
    rw [hp10, hp11, hp20, hp21]
    rcases hor with hz10 | hz20
    · simp [exBPoly_def, hz10, zero_pow (by omega : α ≠ 0), zero_pow (by omega : α - 1 ≠ 0)]
    · simp [exBPoly_def, hz20, zero_pow (by omega : β ≠ 0), zero_pow (by omega : β - 1 ≠ 0)]

/-- For `2 ≤ α, β`, `coxIrrelevantLocus ℂ ⊂ Sing_aff(exBPoly α β)` and `exBPoly α β` is not
quasi-smooth on `ℙ¹ × ℙ¹`. -/
theorem not_isQuasiSmoothHypersurface_exBPoly {α β : ℕ} (hα : 2 ≤ α) (hβ : 2 ≤ β) :
    (multiprojectiveFan ![1, 1]).coxIrrelevantLocus ℂ ⊂
      {z | MvPolynomial.eval z (exBPoly α β) = 0 ∧
        ∀ r, MvPolynomial.eval z (MvPolynomial.pderiv r (exBPoly α β)) = 0} ∧
    ¬ IsQuasiSmoothHypersurface (multiprojectiveFan ![1, 1]) (exBPoly α β) := by
  let z₀ : (multiprojectiveFan ![1, 1]).Ray → ℂ := ![0, 1, 1, 1] ∘ p1ProdRayFin4.symm
  have hz₀_not_irrel : z₀ ∉ (multiprojectiveFan ![1, 1]).coxIrrelevantLocus ℂ := by
    rw [mem_coxIrrelevantLocus_p1Prod_iff]; simp [z₀]
  have hz₀_sing : z₀ ∈ {z | MvPolynomial.eval z (exBPoly α β) = 0 ∧
      ∀ r, MvPolynomial.eval z (MvPolynomial.pderiv r (exBPoly α β)) = 0} := by
    rw [exBPoly_affineSingularLocus hα hβ]; left; simp [z₀]
  refine ⟨⟨?_, fun h ↦ hz₀_not_irrel (h hz₀_sing)⟩, ?_⟩
  · rw [exBPoly_affineSingularLocus hα hβ]; rintro z hz
    rcases mem_coxIrrelevantLocus_p1Prod_iff.1 hz with ⟨h10, _⟩ | ⟨h20, _⟩
    · exact Or.inl h10
    · exact Or.inr h20
  · rw [isQuasiSmoothHypersurface_iff, not_not]
    exact ⟨z₀, (multiprojectiveFan ![1, 1]).mem_coxRegularOpen_iff.2 hz₀_not_irrel,
      hz₀_sing.1, hz₀_sing.2⟩

/-- **Poincaré Bound Validity Criterion for Example B**: `∀ k, deg(V)_k ≤ deg(ℱ)_k + 2` holds iff
`α ≤ 3 ∧ β ≤ 3` (valid at `(2, 2)`, violated at `(4, 2)`). -/
theorem exB_poincare_bound_iff (α β : ℕ) :
    ((∀ k : Fin 2, multiprojectiveClassGroupEquiv p1ProdDims_one_le (exBDegree α β) k ≤
        multiprojectiveClassGroupEquiv p1ProdDims_one_le exBVectorFieldDegree k + 2) ↔
      α ≤ 3 ∧ β ≤ 3) ∧
    (∀ k : Fin 2, multiprojectiveClassGroupEquiv p1ProdDims_one_le (exBDegree 2 2) k ≤
      multiprojectiveClassGroupEquiv p1ProdDims_one_le exBVectorFieldDegree k + 2) ∧
    ¬ (∀ k : Fin 2, multiprojectiveClassGroupEquiv p1ProdDims_one_le (exBDegree 4 2) k ≤
      multiprojectiveClassGroupEquiv p1ProdDims_one_le exBVectorFieldDegree k + 2) := by
  refine ⟨?_, by rw [Fin.forall_fin_two]; simp, by rw [Fin.forall_fin_two]; simp⟩
  rw [Fin.forall_fin_two]
  simp only [multiprojectiveClassGroupEquiv_exBDegree,
    multiprojectiveClassGroupEquiv_exBVectorFieldDegree, Matrix.cons_val_zero, Matrix.cons_val_one]
  omega

/-- Bidegree `(0, 0)` in `(multiprojectiveFan ![1, 1]).ToricClassGroup`. -/
noncomputable def exB2VectorFieldDegree : (multiprojectiveFan ![1, 1]).ToricClassGroup := 0
theorem exB2VectorFieldDegree_def : exB2VectorFieldDegree = 0 := by rfl
@[simp] theorem multiprojectiveClassGroupEquiv_exB2VectorFieldDegree :
    multiprojectiveClassGroupEquiv p1ProdDims_one_le exB2VectorFieldDegree = ![0, 0] := by
  rw [exB2VectorFieldDegree_def, map_zero]
  ext k; rcases fin2_or k with rfl | rfl <;> rfl

/-- Second bihomogeneous foliation vector field on `ℙ¹ × ℙ¹` (Example 5.5, `ℱ₂`):
`m z_{1,0} ∂_{z_{1,0}} + n z_{2,0} ∂_{z_{2,0}}` of bidegree `(0, 0)`. -/
noncomputable def exB2VectorField (m n : ℕ) :
    QuasiHomogeneousVectorField (multiprojectiveFan ![1, 1]) exB2VectorFieldDegree where
  coeff r := match p1ProdRayFin4.symm r with
    | 0 => (m : ℂ) • MvPolynomial.X p1ProdRay10
    | 1 => 0
    | 2 => (n : ℂ) • MvPolynomial.X p1ProdRay20
    | 3 => 0
  homogeneous r := by
    obtain ⟨i, rfl⟩ := p1ProdRayFin4.surjective r; simp only [Equiv.symm_apply_apply]
    rcases fin4_or i with rfl | rfl | rfl | rfl
    · rw [p1ProdRayFin4_0, exB2VectorFieldDegree_def, zero_add,
        (multiprojectiveFan ![1, 1]).coxRayWeight_apply]
      exact Submodule.smul_mem _ _ ((multiprojectiveFan ![1, 1]).X_mem_coxHomogeneousSubmodule ℂ _)
    · exact Submodule.zero_mem _
    · rw [p1ProdRayFin4_2, exB2VectorFieldDegree_def, zero_add,
        (multiprojectiveFan ![1, 1]).coxRayWeight_apply]
      exact Submodule.smul_mem _ _ ((multiprojectiveFan ![1, 1]).X_mem_coxHomogeneousSubmodule ℂ _)
    · exact Submodule.zero_mem _

/-- Invariant bihomogeneous polynomial `z_{1,0}^n z_{2,1}^m + z_{1,1}^n z_{2,0}^m` of bidegree
`(n, m)` for `ℱ₂` on `ℙ¹ × ℙ¹`. -/
noncomputable def exB2Poly (n m : ℕ) : (multiprojectiveFan ![1, 1]).CoxRing ℂ :=
  MvPolynomial.X p1ProdRay10 ^ n * MvPolynomial.X p1ProdRay21 ^ m +
    MvPolynomial.X p1ProdRay11 ^ n * MvPolynomial.X p1ProdRay20 ^ m
theorem exB2Poly_def (n m : ℕ) : exB2Poly n m =
    MvPolynomial.X p1ProdRay10 ^ n * MvPolynomial.X p1ProdRay21 ^ m +
      MvPolynomial.X p1ProdRay11 ^ n * MvPolynomial.X p1ProdRay20 ^ m := by rfl

/-- `exB2Poly n m` is homogeneous of bidegree `(n, m)`. -/
theorem exB2Poly_mem_coxHomogeneousSubmodule (n m : ℕ) :
    exB2Poly n m ∈ (multiprojectiveFan ![1, 1]).coxHomogeneousSubmodule ℂ (exBDegree n m) := by
  rw [exB2Poly_def, exBDegree_def]
  exact Submodule.add_mem _
    (mem_bideg_of_eq n 0 0 m (by ring) (by omega) (by omega))
    (mem_bideg_of_eq 0 n m 0 (by ring) (by omega) (by omega))

/-- For `1 ≤ m ∨ 1 ≤ n`, `(exB2VectorField m n).toDerivation` does not belong to
`(multiprojectiveFan ![1, 1]).radialModule ℂ`. -/
theorem exB2VectorField_notMem_radialModule {m n : ℕ} (hmn : 1 ≤ m ∨ 1 ≤ n) :
    (exB2VectorField m n).toDerivation ∉ (multiprojectiveFan ![1, 1]).radialModule ℂ := by
  rw [mem_radialModule_p1Prod_iff]; rintro ⟨g₀, g₁, hg⟩
  have check_factor0 (hm : 1 ≤ m) : False := by
    have h11 := Derivation.congr_fun hg (MvPolynomial.X p1ProdRay11)
    have h10 := Derivation.congr_fun hg (MvPolynomial.X p1ProdRay10)
    rw [QuasiHomogeneousVectorField.toDerivation_X, add_apply, smul_apply, smul_apply,
      p1ProdRay11_def, radialDerivation_multiprojective_X,
      radialDerivation_multiprojective_X] at h11
    rw [QuasiHomogeneousVectorField.toDerivation_X, add_apply, smul_apply, smul_apply,
      p1ProdRay10_def, radialDerivation_multiprojective_X,
      radialDerivation_multiprojective_X] at h10
    simp only [exB2VectorField, ← p1ProdRay11_def, ← p1ProdRay10_def, p1ProdRayFin4_symm_11,
      p1ProdRayFin4_symm_10, ↓reduceIte, show (0 : Fin 2) ≠ 1 by decide, smul_eq_mul,
      mul_zero, add_zero] at h11 h10
    have hg₀ : g₀ = 0 := (mul_eq_zero.1 h11.symm).resolve_right (MvPolynomial.X_ne_zero _)
    rw [hg₀, zero_mul] at h10
    have hev := congrArg (MvPolynomial.eval (fun _ ↦ (1 : ℂ))) h10
    simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul, MvPolynomial.eval_C,
      MvPolynomial.eval_X, mul_one, map_zero] at hev
    exact Nat.cast_ne_zero.2 (by omega : m ≠ 0) hev
  have check_factor1 (hn : 1 ≤ n) : False := by
    have h21 := Derivation.congr_fun hg (MvPolynomial.X p1ProdRay21)
    have h20 := Derivation.congr_fun hg (MvPolynomial.X p1ProdRay20)
    rw [QuasiHomogeneousVectorField.toDerivation_X, add_apply, smul_apply, smul_apply,
      p1ProdRay21_def, radialDerivation_multiprojective_X,
      radialDerivation_multiprojective_X] at h21
    rw [QuasiHomogeneousVectorField.toDerivation_X, add_apply, smul_apply, smul_apply,
      p1ProdRay20_def, radialDerivation_multiprojective_X,
      radialDerivation_multiprojective_X] at h20
    simp only [exB2VectorField, ← p1ProdRay21_def, ← p1ProdRay20_def, p1ProdRayFin4_symm_21,
      p1ProdRayFin4_symm_20, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, smul_eq_mul,
      mul_zero, zero_add] at h21 h20
    have hg₁ : g₁ = 0 := (mul_eq_zero.1 h21.symm).resolve_right (MvPolynomial.X_ne_zero _)
    rw [hg₁, zero_mul] at h20
    have hev := congrArg (MvPolynomial.eval (fun _ ↦ (1 : ℂ))) h20
    simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul, MvPolynomial.eval_C,
      MvPolynomial.eval_X, mul_one, map_zero] at hev
    exact Nat.cast_ne_zero.2 (by omega : n ≠ 0) hev
  exact hmn.elim check_factor0 check_factor1

/-- `{exB2Poly n m = 0}` is invariant under `exB2VectorField m n` (with eigenvalue `m * n`). -/
theorem isFoliationInvariantHypersurface_exB2Poly (m n : ℕ) :
    IsFoliationInvariantHypersurface (multiprojectiveFan ![1, 1])
      (exB2VectorField m n) (exB2Poly n m) := by
  rw [isFoliationInvariantHypersurface_def]
  refine ⟨MvPolynomial.C ((m * n : ℕ) : ℂ), ?_⟩
  rw [p1Prod_toDerivation_apply, exB2Poly_def]
  simp only [exB2VectorField, p1ProdRayFin4_symm_10, p1ProdRayFin4_symm_11, p1ProdRayFin4_symm_20,
    p1ProdRayFin4_symm_21, zero_mul, add_zero, map_add, MvPolynomial.pderiv_mul,
    MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_self,
    MvPolynomial.pderiv_X_of_ne r10_ne_20.symm, MvPolynomial.pderiv_X_of_ne r10_ne_21.symm,
    MvPolynomial.pderiv_X_of_ne r10_ne_11.symm, MvPolynomial.pderiv_X_of_ne r11_ne_20.symm,
    MvPolynomial.pderiv_X_of_ne r10_ne_20, MvPolynomial.pderiv_X_of_ne r20_ne_21,
    MvPolynomial.pderiv_X_of_ne r20_ne_21.symm, MvPolynomial.pderiv_X_of_ne r11_ne_20,
    Algebra.smul_def, MvPolynomial.algebraMap_eq, MvPolynomial.C_eq_natCast, mul_zero,
    mul_one, zero_add, Nat.cast_mul]
  have hxn : MvPolynomial.X p1ProdRay10 *
      ((n : (multiprojectiveFan ![1, 1]).CoxRing ℂ) * MvPolynomial.X p1ProdRay10 ^ (n - 1)) =
      (n : (multiprojectiveFan ![1, 1]).CoxRing ℂ) * MvPolynomial.X p1ProdRay10 ^ n := by
    cases n with
    | zero => simp
    | succ k => rw [Nat.succ_sub_one, pow_succ']; ring
  have hxm : MvPolynomial.X p1ProdRay20 *
      ((m : (multiprojectiveFan ![1, 1]).CoxRing ℂ) * MvPolynomial.X p1ProdRay20 ^ (m - 1)) =
      (m : (multiprojectiveFan ![1, 1]).CoxRing ℂ) * MvPolynomial.X p1ProdRay20 ^ m := by
    cases m with
    | zero => simp
    | succ k => rw [Nat.succ_sub_one, pow_succ']; ring
  calc (m : (multiprojectiveFan ![1, 1]).CoxRing ℂ) * MvPolynomial.X p1ProdRay10 *
        ((n : (multiprojectiveFan ![1, 1]).CoxRing ℂ) * MvPolynomial.X p1ProdRay10 ^ (n - 1) *
          MvPolynomial.X p1ProdRay21 ^ m) +
      (n : (multiprojectiveFan ![1, 1]).CoxRing ℂ) * MvPolynomial.X p1ProdRay20 *
        (MvPolynomial.X p1ProdRay11 ^ n *
          ((m : (multiprojectiveFan ![1, 1]).CoxRing ℂ) * MvPolynomial.X p1ProdRay20 ^ (m - 1)))
      = (m : (multiprojectiveFan ![1, 1]).CoxRing ℂ) *
          (MvPolynomial.X p1ProdRay10 * ((n : (multiprojectiveFan ![1, 1]).CoxRing ℂ) *
            MvPolynomial.X p1ProdRay10 ^ (n - 1))) * MvPolynomial.X p1ProdRay21 ^ m +
        (n : (multiprojectiveFan ![1, 1]).CoxRing ℂ) * MvPolynomial.X p1ProdRay11 ^ n *
          (MvPolynomial.X p1ProdRay20 * ((m : (multiprojectiveFan ![1, 1]).CoxRing ℂ) *
            MvPolynomial.X p1ProdRay20 ^ (m - 1))) := by ring
    _ = _ := by
      rw [hxn, hxm]; simp only [map_mul, MvPolynomial.C_eq_natCast]; ring

private theorem pderiv_exB2Poly (n m : ℕ) :
    MvPolynomial.pderiv p1ProdRay10 (exB2Poly n m) =
      (n : (multiprojectiveFan ![1, 1]).CoxRing ℂ) *
        MvPolynomial.X p1ProdRay10 ^ (n - 1) * MvPolynomial.X p1ProdRay21 ^ m ∧
    MvPolynomial.pderiv p1ProdRay11 (exB2Poly n m) =
      (n : (multiprojectiveFan ![1, 1]).CoxRing ℂ) *
        MvPolynomial.X p1ProdRay11 ^ (n - 1) * MvPolynomial.X p1ProdRay20 ^ m ∧
    MvPolynomial.pderiv p1ProdRay20 (exB2Poly n m) =
      MvPolynomial.X p1ProdRay11 ^ n *
        ((m : (multiprojectiveFan ![1, 1]).CoxRing ℂ) * MvPolynomial.X p1ProdRay20 ^ (m - 1)) ∧
    MvPolynomial.pderiv p1ProdRay21 (exB2Poly n m) =
      MvPolynomial.X p1ProdRay10 ^ n *
        ((m : (multiprojectiveFan ![1, 1]).CoxRing ℂ) * MvPolynomial.X p1ProdRay21 ^ (m - 1)) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [exB2Poly_def, MvPolynomial.pderiv_X_of_ne r10_ne_11,
      MvPolynomial.pderiv_X_of_ne r10_ne_11.symm, MvPolynomial.pderiv_X_of_ne r10_ne_20,
      MvPolynomial.pderiv_X_of_ne r10_ne_20.symm, MvPolynomial.pderiv_X_of_ne r10_ne_21,
      MvPolynomial.pderiv_X_of_ne r10_ne_21.symm, MvPolynomial.pderiv_X_of_ne r11_ne_20,
      MvPolynomial.pderiv_X_of_ne r11_ne_20.symm, MvPolynomial.pderiv_X_of_ne r11_ne_21,
      MvPolynomial.pderiv_X_of_ne r11_ne_21.symm, MvPolynomial.pderiv_X_of_ne r20_ne_21,
      MvPolynomial.pderiv_X_of_ne r20_ne_21.symm] <;> ring

/-- For `n = 1` and any `m`, `exB2Poly 1 m` is quasi-smooth on `ℙ¹ × ℙ¹`. -/
theorem isQuasiSmoothHypersurface_exB2Poly_one_left (m : ℕ) :
    IsQuasiSmoothHypersurface (multiprojectiveFan ![1, 1]) (exB2Poly 1 m) := by
  rw [isQuasiSmoothHypersurface_def]; intro z hz _ hp
  obtain ⟨hp10, hp11, -, -⟩ := pderiv_exB2Poly 1 m
  cases m with
  | zero =>
    have h0 := hp p1ProdRay10
    rw [hp10] at h0; simp at h0
  | succ k =>
    have h10 := hp p1ProdRay10; have h11 := hp p1ProdRay11
    rw [hp10] at h10; rw [hp11] at h11
    simp only [Nat.sub_self, pow_zero, Nat.cast_one, mul_one, one_mul, map_pow,
      MvPolynomial.eval_X] at h10 h11
    rw [Fan.mem_coxRegularOpen_iff, mem_coxIrrelevantLocus_p1Prod_iff] at hz
    exact hz (Or.inr ⟨eq_zero_of_pow_eq_zero h11, eq_zero_of_pow_eq_zero h10⟩)

/-- For `1 ≤ n` and `2 ≤ m`, `exB2Poly n m` is not strongly quasi-smooth (witnessed at
`(0, 1, 0, 0) ≠ 0`), even when `n = 1` where `exB2Poly 1 m` is quasi-smooth. -/
theorem not_isStronglyQuasiSmoothHypersurface_exB2Poly {n m : ℕ} (hn : 1 ≤ n) (hm : 2 ≤ m) :
    ¬ IsStronglyQuasiSmoothHypersurface (multiprojectiveFan ![1, 1]) (exB2Poly n m) := by
  let z₀ : (multiprojectiveFan ![1, 1]).Ray → ℂ := ![0, 1, 0, 0] ∘ p1ProdRayFin4.symm
  have hz₀_ne : z₀ ≠ 0 := fun h ↦ by simpa [z₀] using congrFun h p1ProdRay11
  rw [isStronglyQuasiSmoothHypersurface_iff, not_not]
  obtain ⟨hp10, hp11, hp20, hp21⟩ := pderiv_exB2Poly n m
  refine ⟨z₀, hz₀_ne, ?_, fun r ↦ ?_⟩
  · simp [exB2Poly_def, z₀, zero_pow (by omega : n ≠ 0), zero_pow (by omega : m ≠ 0)]
  · obtain ⟨i, rfl⟩ := p1ProdRayFin4.surjective r
    rcases fin4_or i with rfl | rfl | rfl | rfl
    · rw [p1ProdRayFin4_0, hp10]; simp [z₀, zero_pow (by omega : m ≠ 0)]
    · rw [p1ProdRayFin4_1, hp11]; simp [z₀, zero_pow (by omega : m ≠ 0)]
    · rw [p1ProdRayFin4_2, hp20]; simp [z₀, zero_pow (by omega : m - 1 ≠ 0)]
    · rw [p1ProdRayFin4_3, hp21]; simp [z₀, zero_pow (by omega : n ≠ 0),
        zero_pow (by omega : m - 1 ≠ 0)]

/-- For `2 ≤ n, m`, `coxIrrelevantLocus ℂ ⊂ Sing_aff(exB2Poly n m)` and `exB2Poly n m` is not
quasi-smooth on `ℙ¹ × ℙ¹`. -/
theorem not_isQuasiSmoothHypersurface_exB2Poly {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) :
    (multiprojectiveFan ![1, 1]).coxIrrelevantLocus ℂ ⊂
      {z | MvPolynomial.eval z (exB2Poly n m) = 0 ∧
        ∀ r, MvPolynomial.eval z (MvPolynomial.pderiv r (exB2Poly n m)) = 0} ∧
    ¬ IsQuasiSmoothHypersurface (multiprojectiveFan ![1, 1]) (exB2Poly n m) := by
  let z₀ : (multiprojectiveFan ![1, 1]).Ray → ℂ := ![0, 1, 0, 1] ∘ p1ProdRayFin4.symm
  have hz₀_not_irrel : z₀ ∉ (multiprojectiveFan ![1, 1]).coxIrrelevantLocus ℂ := by
    rw [mem_coxIrrelevantLocus_p1Prod_iff]; simp [z₀]
  obtain ⟨hp10, hp11, hp20, hp21⟩ := pderiv_exB2Poly n m
  have hz₀_sing : z₀ ∈ {z | MvPolynomial.eval z (exB2Poly n m) = 0 ∧
      ∀ r, MvPolynomial.eval z (MvPolynomial.pderiv r (exB2Poly n m)) = 0} := by
    refine ⟨by simp [exB2Poly_def, z₀, zero_pow (by omega : n ≠ 0), zero_pow (by omega : m ≠ 0)],
      fun r ↦ ?_⟩
    obtain ⟨i, rfl⟩ := p1ProdRayFin4.surjective r
    rcases fin4_or i with rfl | rfl | rfl | rfl
    · rw [p1ProdRayFin4_0, hp10]; simp [z₀, zero_pow (by omega : n - 1 ≠ 0)]
    · rw [p1ProdRayFin4_1, hp11]; simp [z₀, zero_pow (by omega : m ≠ 0)]
    · rw [p1ProdRayFin4_2, hp20]; simp [z₀, zero_pow (by omega : m - 1 ≠ 0)]
    · rw [p1ProdRayFin4_3, hp21]; simp [z₀, zero_pow (by omega : n ≠ 0)]
  refine ⟨⟨fun z hz ↦ ?_, fun h ↦ hz₀_not_irrel (h hz₀_sing)⟩, ?_⟩
  · simp only [Set.mem_ofPred_eq, p1ProdRay_forall, hp10, hp11, hp20, hp21]
    rcases mem_coxIrrelevantLocus_p1Prod_iff.1 hz with ⟨h10, h11⟩ | ⟨h20, h21⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [exB2Poly_def, h10, h11,
        zero_pow (by omega : n ≠ 0), zero_pow (by omega : n - 1 ≠ 0)]
    · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [exB2Poly_def, h20, h21,
        zero_pow (by omega : m ≠ 0), zero_pow (by omega : m - 1 ≠ 0)]
  · rw [isQuasiSmoothHypersurface_iff, not_not]
    exact ⟨z₀, (multiprojectiveFan ![1, 1]).mem_coxRegularOpen_iff.2 hz₀_not_irrel,
      hz₀_sing.1, hz₀_sing.2⟩

/-- **Poincaré Bound Validity Criterion for Example 5.5 (`ℱ₂`)**:
`∀ k, deg(V)_k ≤ deg(ℱ₂)_k + 2` holds iff `n ≤ 2 ∧ m ≤ 2` (valid at `(2, 2)`, violated at both
non-quasi-smooth `(3, 2)` and quasi-smooth-but-not-strongly-quasi-smooth `(1, 5)`). -/
theorem exB2_poincare_bound_iff (n m : ℕ) :
    ((∀ k : Fin 2, multiprojectiveClassGroupEquiv p1ProdDims_one_le (exBDegree n m) k ≤
        multiprojectiveClassGroupEquiv p1ProdDims_one_le exB2VectorFieldDegree k + 2) ↔
      n ≤ 2 ∧ m ≤ 2) ∧
    (∀ k : Fin 2, multiprojectiveClassGroupEquiv p1ProdDims_one_le (exBDegree 2 2) k ≤
      multiprojectiveClassGroupEquiv p1ProdDims_one_le exB2VectorFieldDegree k + 2) ∧
    ¬ (∀ k : Fin 2, multiprojectiveClassGroupEquiv p1ProdDims_one_le (exBDegree 3 2) k ≤
      multiprojectiveClassGroupEquiv p1ProdDims_one_le exB2VectorFieldDegree k + 2) ∧
    ¬ (∀ k : Fin 2, multiprojectiveClassGroupEquiv p1ProdDims_one_le (exBDegree 1 5) k ≤
      multiprojectiveClassGroupEquiv p1ProdDims_one_le exB2VectorFieldDegree k + 2) := by
  refine ⟨?_, by rw [Fin.forall_fin_two]; simp, by rw [Fin.forall_fin_two]; simp,
    by rw [Fin.forall_fin_two]; simp⟩
  rw [Fin.forall_fin_two]
  simp only [multiprojectiveClassGroupEquiv_exBDegree,
    multiprojectiveClassGroupEquiv_exB2VectorFieldDegree, Matrix.cons_val_zero, Matrix.cons_val_one]
  omega

end ExampleB

end Papers.arxiv_1904_12229
