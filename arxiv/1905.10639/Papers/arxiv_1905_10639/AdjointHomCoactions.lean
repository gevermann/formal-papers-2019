module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Serkan Karaçuha, "Covariant Differential
   Calculus Over Monoidal Hom-Hopf Algebras", arXiv:1905.10639v1,
   https://arxiv.org/abs/1905.10639. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.MonoidalHomHopf.Basic
public import PaperLib.Algebra.MonoidalHomHopf.Coalgebra
public import PaperLib.Algebra.MonoidalHomHopf.HomComodule
public import PaperLib.Algebra.MonoidalHomHopf.HomModule
public import PaperLib.Algebra.MonoidalHomHopf.Hopf

/-!
# Adjoint Right and Left Hom-Coactions

Adjoint right and left Hom-coactions on a monoidal Hom-Hopf algebra `(H, α)` from Section 5.2 of
Serkan Karaçuha, *Covariant Differential Calculus Over Monoidal Hom-Hopf Algebras*
(`arXiv:1905.10639v1`), over any commutative ring `R`:

- `adRightCoact`, `adRightCoact_eq`, `isHomMap_adRightCoact`, `hom_coassoc_adRightCoact`,
  `counit_adRightCoact`, `homRightComoduleAdjoint`.
- `adLeftCoact`, `adLeftCoact_eq`, `isHomMap_adLeftCoact`, `hom_coassoc_adLeftCoact`,
  `counit_adLeftCoact`, `homLeftComoduleAdjoint`.

## Source correspondence

- `main.tex` (`arXiv:1905.10639v1`), Lemma 5.5 (lines 659–694):
  `adRightCoact`, `adRightCoact_eq`, `isHomMap_adRightCoact`, `hom_coassoc_adRightCoact`,
  `counit_adRightCoact`, `homRightComoduleAdjoint`, `adLeftCoact`, `adLeftCoact_eq`,
  `isHomMap_adLeftCoact`, `hom_coassoc_adLeftCoact`, `counit_adLeftCoact`, `homLeftComoduleAdjoint`.

## Formalization notes

- **Lemma 5.5(2) (`main.tex:665`, repaired)**: The literal first formula
  `α(h₁₁) S(α⁻¹(h₂)) ⊗ α(h₁₂)` carries an extraneous `α` on `h₁₁` and does not agree with the
  second formula `α⁻¹(h₁) S(h₂₂) ⊗ α(h₂₁)`, nor satisfy Lemma 5.6(2) when `α ≠ id`. Here
  `adLeftCoact` is defined by the repaired formula `h₁₁ S(α⁻¹(h₂)) ⊗ α(h₁₂)`, which equals
  `α⁻¹(h₁) S(h₂₂) ⊗ α(h₂₁)` (`adLeftCoact_eq`) and defines a left Hom-coaction
  (`homLeftComoduleAdjoint`).
-/

public section

namespace Papers.arxiv_1905_10639

open MonoidalHom
open scoped TensorProduct

/-- Three-fold contraction defining `adRightCoact` on `(H ⊗ H) ⊗ H`. -/
@[expose] def adRightFromThree (R H : Type*) [CommRing R] [AddCommGroup H] [Module R H]
    [MonoidalHomHopfAlgebra R H] : (H ⊗[R] H) ⊗[R] H →ₗ[R] H ⊗[R] H :=
  (TensorProduct.map (twist (R := R) (M := H)).toLinearMap
    ((mul (R := R) (A := H)).comp (TensorProduct.map (antipode (R := R) (H := H))
      LinearMap.id))).comp <|
    (TensorProduct.assoc R H H H).toLinearMap.comp
      (TensorProduct.map (TensorProduct.comm R H H).toLinearMap LinearMap.id)

/-- Three-fold contraction defining `adLeftCoact` on `(H ⊗ H) ⊗ H`. -/
@[expose] def adLeftFromThree (R H : Type*) [CommRing R] [AddCommGroup H] [Module R H]
    [MonoidalHomHopfAlgebra R H] : (H ⊗[R] H) ⊗[R] H →ₗ[R] H ⊗[R] H :=
  (TensorProduct.map ((mul (R := R) (A := H)).comp
    (TensorProduct.map LinearMap.id (antipode (R := R) (H := H))))
    (twist (R := R) (M := H)).toLinearMap).comp <|
    (TensorProduct.assoc R H H H).symm.toLinearMap.comp <|
      (TensorProduct.map LinearMap.id (TensorProduct.comm R H H).toLinearMap).comp
        (TensorProduct.assoc R H H H).toLinearMap

/-- Lemma 5.5(1) (`main.tex:662`): the adjoint right Hom-coaction
`adRightCoact h = ∑ α(h₁₂) ⊗ S(h₁₁) α⁻¹(h₂)` on a monoidal Hom-Hopf algebra `(H, α)`. -/
def adRightCoact (R H : Type*) [CommRing R] [AddCommGroup H] [Module R H]
    [MonoidalHomHopfAlgebra R H] : H →ₗ[R] H ⊗[R] H :=
  (adRightFromThree R H).comp
    ((TensorProduct.map (comul (R := R) (C := H)) (twistInv (R := R) (M := H)).toLinearMap).comp
      (comul (R := R) (C := H)))

/-- Lemma 5.5(2) (repaired `main.tex:665`): the adjoint left Hom-coaction
`adLeftCoact h = ∑ h₁₁ S(α⁻¹(h₂)) ⊗ α(h₁₂)` on a monoidal Hom-Hopf algebra `(H, α)`.
This repairs the extraneous `α` on `h₁₁` in the first expression of `main.tex:665` so that it
matches the second expression `α⁻¹(h₁) S(h₂₂) ⊗ α(h₂₁)`, is Hom-coassociative, and satisfies
Lemma 5.6(2). -/
def adLeftCoact (R H : Type*) [CommRing R] [AddCommGroup H] [Module R H]
    [MonoidalHomHopfAlgebra R H] : H →ₗ[R] H ⊗[R] H :=
  (adLeftFromThree R H).comp
    ((TensorProduct.map (comul (R := R) (C := H)) (twistInv (R := R) (M := H)).toLinearMap).comp
      (comul (R := R) (C := H)))

section CoassociativityHelpers

variable {R H : Type*} [CommRing R] [AddCommGroup H] [Module R H] [MonoidalHomHopfAlgebra R H]

theorem adRightFromThree_tmul (a b c : H) :
    adRightFromThree R H ((a ⊗ₜ[R] b) ⊗ₜ[R] c) =
      twist (R := R) b ⊗ₜ[R] hmul R (antipode (R := R) a) c := by
  simp [adRightFromThree, ← hmul_def]

theorem adLeftFromThree_tmul (a b c : H) :
    adLeftFromThree R H ((a ⊗ₜ[R] b) ⊗ₜ[R] c) =
      hmul R a (antipode (R := R) c) ⊗ₜ[R] twist (R := R) b := by
  simp [adLeftFromThree, ← hmul_def]

theorem coassoc3_left (c : H) :
    (TensorProduct.map LinearMap.id (comul (R := R) (C := H))) (comul (R := R) c) =
      (TensorProduct.assoc R H H H)
        ((TensorProduct.map ((TensorProduct.map (twist (R := R) (M := H)).toLinearMap
          LinearMap.id).comp (comul (R := R) (C := H)))
          (twistInv (R := R) (M := H)).toLinearMap) (comul (R := R) c)) := by
  have h := congrArg (TensorProduct.map (twist (R := R) (M := H)).toLinearMap
    (LinearMap.id (R := R) (M := H ⊗[R] H))) (hom_coassoc_apply (R := R) (C := H) c)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h
  have hL (z : H ⊗[R] H) :
      TensorProduct.map (twist (R := R) (M := H)).toLinearMap LinearMap.id
        ((TensorProduct.map (twistInv (R := R) (M := H)).toLinearMap (comul (R := R))) z) =
        (TensorProduct.map LinearMap.id (comul (R := R))) z :=
    TensorProduct.inductionOn z (fun _ _ ↦ by simp)
      fun _ _ u v ↦ by simp only [map_add, u, v]
  have hR (z : H ⊗[R] H) :
      TensorProduct.map (twist (R := R) (M := H)).toLinearMap LinearMap.id
        ((TensorProduct.assoc R H H H) ((TensorProduct.map (comul (R := R))
          (twistInv (R := R) (M := H)).toLinearMap) z)) =
        (TensorProduct.assoc R H H H) ((TensorProduct.map ((TensorProduct.map
          (twist (R := R) (M := H)).toLinearMap LinearMap.id).comp (comul (R := R)))
          (twistInv (R := R) (M := H)).toLinearMap) z) := by
    induction z using TensorProduct.inductionOn with
    | tmul x _ =>
      simp only [TensorProduct.map_tmul, LinearMap.comp_apply, LinearEquiv.coe_coe]
      induction comul (R := R) (C := H) x using TensorProduct.inductionOn with
      | tmul _ _ => simp
      | add _ _ u v => simp only [TensorProduct.add_tmul, map_add, u, v]
    | add _ _ u v => simp only [map_add, u, v]
  rw [hL, hR] at h; exact h

theorem coassoc3_right (c : H) :
    (TensorProduct.assoc R H H H)
        ((TensorProduct.map (comul (R := R) (C := H)) LinearMap.id) (comul (R := R) c)) =
      (TensorProduct.map (twistInv (R := R) (M := H)).toLinearMap
        ((TensorProduct.map LinearMap.id (twist (R := R) (M := H)).toLinearMap).comp
          (comul (R := R) (C := H)))) (comul (R := R) c) := by
  have h := congrArg (TensorProduct.map (LinearMap.id (R := R) (M := H))
    (TensorProduct.map (LinearMap.id (R := R) (M := H)) (twist (R := R) (M := H)).toLinearMap))
    (hom_coassoc_apply (R := R) (C := H) c).symm
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h
  have hL (z : H ⊗[R] H) :
      TensorProduct.map LinearMap.id (TensorProduct.map LinearMap.id
        (twist (R := R) (M := H)).toLinearMap)
        ((TensorProduct.assoc R H H H) ((TensorProduct.map (comul (R := R))
          (twistInv (R := R) (M := H)).toLinearMap) z)) =
        (TensorProduct.assoc R H H H) ((TensorProduct.map (comul (R := R)) LinearMap.id) z) := by
    induction z using TensorProduct.inductionOn with
    | tmul x _ =>
      simp only [TensorProduct.map_tmul, LinearMap.id_apply, LinearEquiv.coe_coe]
      induction comul (R := R) (C := H) x using TensorProduct.inductionOn with
      | tmul _ _ => simp
      | add _ _ u v => simp only [TensorProduct.add_tmul, map_add, u, v]
    | add _ _ u v => simp only [map_add, u, v]
  have hR (z : H ⊗[R] H) :
      TensorProduct.map LinearMap.id (TensorProduct.map LinearMap.id
        (twist (R := R) (M := H)).toLinearMap)
        ((TensorProduct.map (twistInv (R := R) (M := H)).toLinearMap (comul (R := R))) z) =
        (TensorProduct.map (twistInv (R := R) (M := H)).toLinearMap
          ((TensorProduct.map LinearMap.id (twist (R := R) (M := H)).toLinearMap).comp
            (comul (R := R)))) z := by
    induction z using TensorProduct.inductionOn with
    | tmul _ y =>
      simp only [TensorProduct.map_tmul, LinearMap.comp_apply, LinearEquiv.coe_coe]
      induction comul (R := R) (C := H) y using TensorProduct.inductionOn with
      | tmul _ _ => simp
      | add _ _ u v => simp only [TensorProduct.tmul_add, map_add, u, v]
    | add _ _ u v => simp only [map_add, u, v]
  rw [hL, hR] at h; exact h

private lemma comul_twist_apply (x : H) :
    comul (R := R) (C := H) (twist (R := R) x) = twist (R := R) (comul (R := R) (C := H) x) :=
  (isHomMap_comul (R := R) (C := H)).map_twist x

private lemma comul_twistInv_apply (x : H) :
    comul (R := R) (C := H) (twistInv (R := R) x) =
      twistInv (R := R) (comul (R := R) (C := H) x) :=
  (isHomMap_comul (R := R) (C := H)).map_twistInv x

/-- 4-fold Hom-coassociativity identity used in adjoint coactions and Lemma 5.6. -/
theorem coiter4_eq (h : H) :
    (TensorProduct.assoc R H H (H ⊗[R] H))
        ((TensorProduct.map (comul (R := R) (C := H)) (comul (R := R) (C := H)))
          (comul (R := R) h)) =
      (TensorProduct.map LinearMap.id (TensorProduct.assoc R H H H).toLinearMap)
        ((TensorProduct.assoc R H (H ⊗[R] H) H)
          ((TensorProduct.map ((TensorProduct.map LinearMap.id
            ((TensorProduct.map (twist (R := R) (M := H)).toLinearMap
              (twist (R := R) (M := H)).toLinearMap).comp (comul (R := R) (C := H)))).comp
            (comul (R := R) (C := H))) (twistInv (R := R) (M := H)).toLinearMap)
            (comul (R := R) h))) := by
  let F1 : H ⊗[R] (H ⊗[R] H) →ₗ[R] H ⊗[R] (H ⊗[R] (H ⊗[R] H)) :=
    (TensorProduct.assoc R H H (H ⊗[R] H)).toLinearMap.comp
      (TensorProduct.map (comul (R := R) (C := H)) LinearMap.id)
  have h1 : (TensorProduct.assoc R H H (H ⊗[R] H))
      ((TensorProduct.map (comul (R := R)) (comul (R := R))) (comul (R := R) h)) =
      F1 ((TensorProduct.map LinearMap.id (comul (R := R))) (comul (R := R) h)) := by
    induction comul (R := R) (C := H) h using TensorProduct.inductionOn with
    | tmul _ _ => rfl | add _ _ u v => simp only [map_add, u, v]
  rw [h1, coassoc3_left h]
  let F2 : H ⊗[R] (H ⊗[R] H) →ₗ[R] H ⊗[R] (H ⊗[R] H) :=
    TensorProduct.map (twist (R := R) (M := H)).toLinearMap
      (TensorProduct.map (twist (R := R) (M := H)).toLinearMap LinearMap.id)
  have hstep (x y : H) :
      F1 ((TensorProduct.assoc R H H H) ((TensorProduct.map
        ((TensorProduct.map (twist (R := R) (M := H)).toLinearMap LinearMap.id).comp
          (comul (R := R))) (twistInv (R := R) (M := H)).toLinearMap) (x ⊗ₜ[R] y))) =
      (TensorProduct.map LinearMap.id (TensorProduct.assoc R H H H).toLinearMap)
        ((TensorProduct.assoc R H (H ⊗[R] H) H)
          ((F2 ((TensorProduct.assoc R H H H)
            ((TensorProduct.map (comul (R := R)) LinearMap.id) (comul (R := R) x)))) ⊗ₜ[R]
          twistInv (R := R) y)) := by
    simp only [TensorProduct.map_tmul, LinearMap.comp_apply, LinearEquiv.coe_coe]
    induction comul (R := R) (C := H) x using TensorProduct.inductionOn with
    | tmul a _ =>
      simp only [TensorProduct.map_tmul, LinearMap.id_apply, LinearEquiv.coe_coe,
        TensorProduct.assoc_tmul, F1, LinearMap.comp_apply, comul_twist_apply, F2]
      induction comul (R := R) (C := H) a using TensorProduct.inductionOn with
      | tmul _ _ => simp
      | add _ _ u v =>
        simp only [map_add, TensorProduct.add_tmul, u, v]
    | add _ _ u v => simp only [map_add, TensorProduct.add_tmul, u, v]
  induction comul (R := R) (C := H) h using TensorProduct.inductionOn with
  | tmul x y =>
    rw [hstep x y, coassoc3_right x]
    simp only [TensorProduct.map_tmul, LinearMap.comp_apply, LinearEquiv.coe_coe]
    induction comul (R := R) (C := H) x using TensorProduct.inductionOn with
    | tmul _ b =>
      simp only [TensorProduct.map_tmul, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearMap.id_apply]
      induction comul (R := R) (C := H) b using TensorProduct.inductionOn with
      | tmul _ _ => simp [F2]
      | add _ _ u v =>
        simp only [TensorProduct.tmul_add, map_add, TensorProduct.add_tmul, u, v]
    | add _ _ u v => simp only [map_add, TensorProduct.add_tmul, u, v]
  | add _ _ u v => simp only [map_add, u, v]

/-- 5-fold Hom-coassociativity identity used for both `hom_coassoc_adRightCoact` and
`hom_coassoc_adLeftCoact`:
`(h₁₁₁, h₁₁₂, h₁₂, h₂₁, h₂₂) = (α⁻¹(h₁₁), α(h₁₂₁₁), α²(h₁₂₁₂), α(h₁₂₂), α⁻¹(h₂))`. -/
private lemma coiter5_eq (h : H) :
    (TensorProduct.assoc R H H (H ⊗[R] (H ⊗[R] H)))
      ((TensorProduct.map (comul (R := R) (C := H)) LinearMap.id)
        ((TensorProduct.assoc R H H (H ⊗[R] H))
          ((TensorProduct.map (comul (R := R) (C := H)) (comul (R := R) (C := H)))
            (comul (R := R) h)))) =
    (TensorProduct.map (twistInv (R := R) (M := H)).toLinearMap
      ((TensorProduct.assoc R H H (H ⊗[R] H)).toLinearMap.comp
        (TensorProduct.map
          ((TensorProduct.map (twist (R := R) (M := H)).toLinearMap
            ((twist (R := R) (M := H)).toLinearMap.comp
              (twist (R := R) (M := H)).toLinearMap)).comp (comul (R := R) (C := H)))
          (TensorProduct.map (twist (R := R) (M := H)).toLinearMap LinearMap.id))))
      ((TensorProduct.map LinearMap.id (TensorProduct.assoc R H H H).toLinearMap)
        ((TensorProduct.assoc R H (H ⊗[R] H) H)
          ((TensorProduct.map ((TensorProduct.map LinearMap.id (comul (R := R) (C := H))).comp
            (comul (R := R) (C := H))) (twistInv (R := R) (M := H)).toLinearMap)
            (comul (R := R) h)))) := by
  let tw := (twist (R := R) (M := H)).toLinearMap
  let twi := (twistInv (R := R) (M := H)).toLinearMap
  let tw2 := tw.comp tw
  have h1 := congrArg ((TensorProduct.assoc R H H (H ⊗[R] (H ⊗[R] H))).toLinearMap.comp
    (TensorProduct.map (comul (R := R) (C := H)) LinearMap.id)) (coiter4_eq (R := R) h)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h1
  rw [h1]
  clear h1
  let L4 : H →ₗ[R] H ⊗[R] (H ⊗[R] (H ⊗[R] H)) :=
    (TensorProduct.assoc R H H (H ⊗[R] H)).toLinearMap.comp
      ((TensorProduct.map (comul (R := R)) ((TensorProduct.map tw tw).comp (comul (R := R)))).comp
        (comul (R := R)))
  let R4 : H →ₗ[R] H ⊗[R] (H ⊗[R] (H ⊗[R] H)) :=
    (TensorProduct.map twi
      ((TensorProduct.assoc R H H H).toLinearMap.comp
        (TensorProduct.map ((TensorProduct.map tw tw2).comp (comul (R := R))) tw))).comp
      ((TensorProduct.map LinearMap.id (comul (R := R))).comp (comul (R := R)))
  have h4 (x : H) : L4 x = R4 x := by
    let P1 : H ⊗[R] (H ⊗[R] H) →ₗ[R] H ⊗[R] (H ⊗[R] (H ⊗[R] H)) :=
      TensorProduct.map LinearMap.id (TensorProduct.map LinearMap.id
        ((TensorProduct.map tw tw).comp (comul (R := R))))
    have hL4 : L4 x = P1 ((TensorProduct.assoc R H H H)
        ((TensorProduct.map (comul (R := R)) LinearMap.id) (comul (R := R) x))) := by
      simp only [L4, LinearMap.comp_apply, LinearEquiv.coe_coe]
      induction comul (R := R) (C := H) x using TensorProduct.inductionOn with
      | tmul a b =>
        simp only [TensorProduct.map_tmul, LinearMap.comp_apply, LinearMap.id_apply]
        induction comul (R := R) (C := H) a using TensorProduct.inductionOn with
        | tmul _ _ =>
          simp only [TensorProduct.assoc_tmul, P1, TensorProduct.map_tmul, LinearMap.id_apply,
            LinearMap.comp_apply]
        | add _ _ u v => simp only [TensorProduct.add_tmul, map_add, u, v]
      | add _ _ u v => simp only [map_add, u, v]
    rw [hL4, coassoc3_right x]
    let Q : H ⊗[R] (H ⊗[R] H) →ₗ[R] H ⊗[R] (H ⊗[R] H) :=
      TensorProduct.map LinearMap.id (TensorProduct.map tw2 tw2)
    have hP1 : P1 ((TensorProduct.map twi
        ((TensorProduct.map LinearMap.id tw).comp (comul (R := R)))) (comul (R := R) x)) =
        (TensorProduct.map twi Q)
          ((TensorProduct.map LinearMap.id (TensorProduct.map LinearMap.id (comul (R := R))))
            ((TensorProduct.map LinearMap.id (comul (R := R))) (comul (R := R) x))) := by
      induction comul (R := R) (C := H) x using TensorProduct.inductionOn with
      | tmul a b =>
        simp only [TensorProduct.map_tmul, LinearMap.comp_apply, LinearMap.id_apply]
        induction comul (R := R) (C := H) b using TensorProduct.inductionOn with
        | tmul c d =>
          simp only [TensorProduct.map_tmul, LinearMap.comp_apply, LinearMap.id_apply, P1, Q, tw,
            LinearEquiv.coe_coe]
          rw [comul_twist_apply]
          induction comul (R := R) (C := H) d using TensorProduct.inductionOn with
          | tmul _ _ => simp [tw, tw2]
          | add _ _ u v => simp only [TensorProduct.tmul_add, map_add, u, v]
        | add _ _ u v => simp only [TensorProduct.tmul_add, map_add, u, v]
      | add _ _ u v => simp only [map_add, u, v]
    rw [hP1]
    simp only [R4, LinearMap.comp_apply]
    induction comul (R := R) (C := H) x using TensorProduct.inductionOn with
    | tmul a b =>
      simp only [TensorProduct.map_tmul, LinearMap.id_apply]
      rw [coassoc3_left b]
      induction comul (R := R) (C := H) b using TensorProduct.inductionOn with
      | tmul c d =>
        simp only [TensorProduct.map_tmul, LinearMap.comp_apply, LinearEquiv.coe_coe]
        induction comul (R := R) (C := H) c using TensorProduct.inductionOn with
        | tmul _ _ => simp [Q, tw2, tw, twi]
        | add _ _ u v => simp only [TensorProduct.add_tmul, map_add, TensorProduct.tmul_add, u, v]
      | add _ _ u v => simp only [map_add, TensorProduct.tmul_add, u, v]
    | add _ _ u v => simp only [map_add, u, v]
  let putLast : (H ⊗[R] (H ⊗[R] (H ⊗[R] H))) ⊗[R] H →ₗ[R]
      H ⊗[R] (H ⊗[R] (H ⊗[R] (H ⊗[R] H))) :=
    (TensorProduct.map LinearMap.id
      ((TensorProduct.map LinearMap.id (TensorProduct.assoc R H H H).toLinearMap).comp
        (TensorProduct.assoc R H (H ⊗[R] H) H).toLinearMap)).comp
      (TensorProduct.assoc R H (H ⊗[R] (H ⊗[R] H)) H).toLinearMap
  have hLHS : (TensorProduct.assoc R H H (H ⊗[R] (H ⊗[R] H)))
      ((TensorProduct.map (comul (R := R)) LinearMap.id)
        ((TensorProduct.map LinearMap.id (TensorProduct.assoc R H H H).toLinearMap)
          ((TensorProduct.assoc R H (H ⊗[R] H) H)
            ((TensorProduct.map ((TensorProduct.map LinearMap.id
              ((TensorProduct.map tw tw).comp (comul (R := R)))).comp (comul (R := R))) twi)
              (comul (R := R) h))))) =
      putLast ((TensorProduct.map L4 twi) (comul (R := R) h)) := by
    induction comul (R := R) (C := H) h using TensorProduct.inductionOn with
    | tmul x y =>
      simp only [TensorProduct.map_tmul, LinearMap.comp_apply, L4]
      induction comul (R := R) (C := H) x using TensorProduct.inductionOn with
      | tmul a b =>
        simp only [TensorProduct.map_tmul, LinearMap.comp_apply, LinearMap.id_apply]
        induction comul (R := R) (C := H) b using TensorProduct.inductionOn with
        | tmul _ _ =>
          simp only [TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.assoc_tmul]
          induction comul (R := R) (C := H) a using TensorProduct.inductionOn with
          | tmul _ _ => simp [putLast]
          | add _ _ u v => simp only [TensorProduct.add_tmul, map_add, u, v]
        | add _ _ u v =>
          simp only [TensorProduct.tmul_add, TensorProduct.add_tmul, map_add, u, v]
      | add _ _ u v => simp only [TensorProduct.add_tmul, map_add, u, v]
    | add _ _ u v => simp only [map_add, u, v]
  have hRHS : (TensorProduct.map twi
      ((TensorProduct.assoc R H H (H ⊗[R] H)).toLinearMap.comp
        (TensorProduct.map ((TensorProduct.map tw tw2).comp (comul (R := R)))
          (TensorProduct.map tw LinearMap.id))))
      ((TensorProduct.map LinearMap.id (TensorProduct.assoc R H H H).toLinearMap)
        ((TensorProduct.assoc R H (H ⊗[R] H) H)
          ((TensorProduct.map ((TensorProduct.map LinearMap.id (comul (R := R))).comp
            (comul (R := R))) twi) (comul (R := R) h)))) =
      putLast ((TensorProduct.map R4 twi) (comul (R := R) h)) := by
    induction comul (R := R) (C := H) h using TensorProduct.inductionOn with
    | tmul x y =>
      simp only [TensorProduct.map_tmul, LinearMap.comp_apply, R4]
      induction comul (R := R) (C := H) x using TensorProduct.inductionOn with
      | tmul a b =>
        simp only [TensorProduct.map_tmul, LinearMap.comp_apply, LinearMap.id_apply]
        induction comul (R := R) (C := H) b using TensorProduct.inductionOn with
        | tmul c d =>
          simp only [TensorProduct.map_tmul, LinearMap.comp_apply, LinearMap.id_apply,
            LinearEquiv.coe_coe, TensorProduct.assoc_tmul]
          induction comul (R := R) (C := H) c using TensorProduct.inductionOn with
          | tmul _ _ => simp [putLast]
          | add _ _ u v =>
            simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add, u, v]
        | add _ _ u v =>
          simp only [TensorProduct.tmul_add, TensorProduct.add_tmul, map_add, u, v]
      | add _ _ u v => simp only [TensorProduct.add_tmul, map_add, u, v]
    | add _ _ u v => simp only [map_add, u, v]
  have h4eq : L4 = R4 := LinearMap.ext h4
  rw [hLHS, hRHS, h4eq]

end CoassociativityHelpers

private def adRight5Raw (R H : Type*) [CommRing R] [AddCommGroup H] [Module R H]
    [MonoidalHomAlgebra R H] :
    H ⊗[R] (H ⊗[R] (H ⊗[R] (H ⊗[R] H))) →ₗ[R] H ⊗[R] (H ⊗[R] H) :=
  TensorProduct.lift (LinearMap.mk₂ R (fun a w ↦
    TensorProduct.lift (LinearMap.mk₂ R (fun b w' ↦
      TensorProduct.lift (LinearMap.mk₂ R (fun c w'' ↦
        TensorProduct.lift (LinearMap.mk₂ R (fun d e ↦
          c ⊗ₜ[R] (hmul R b d ⊗ₜ[R] hmul R a e))
          (fun _ _ _ ↦ by simp [hmul_add, TensorProduct.add_tmul, TensorProduct.tmul_add])
          (fun _ _ _ ↦ by simp [hmul_smul, TensorProduct.smul_tmul])
          (fun _ _ _ ↦ by simp [hmul_add, TensorProduct.tmul_add])
          (fun _ _ _ ↦ by simp [hmul_smul, TensorProduct.tmul_smul])) w'')
        (fun _ _ w'' ↦ by
          induction w'' using TensorProduct.inductionOn with
          | tmul _ _ => simp [TensorProduct.add_tmul]
          | add _ _ u v => simp only [map_add, u, v]; abel)
        (fun _ _ w'' ↦ by
          induction w'' using TensorProduct.inductionOn with
          | tmul _ _ => simp [TensorProduct.smul_tmul']
          | add _ _ u v => simp only [map_add, smul_add, u, v])
        (fun _ _ _ ↦ by simp [map_add])
        (fun _ _ _ ↦ by simp [map_smul])) w')
      (fun _ _ w' ↦ by
        induction w' using TensorProduct.inductionOn with
        | tmul _ w'' =>
          simp only [TensorProduct.lift.tmul, LinearMap.mk₂_apply]
          induction w'' using TensorProduct.inductionOn with
          | tmul _ _ => simp [add_hmul, TensorProduct.add_tmul, TensorProduct.tmul_add]
          | add _ _ u v => simp only [map_add, u, v]; abel
        | add _ _ u v => simp only [map_add, u, v]; abel)
      (fun _ _ w' ↦ by
        induction w' using TensorProduct.inductionOn with
        | tmul _ w'' =>
          simp only [TensorProduct.lift.tmul, LinearMap.mk₂_apply]
          induction w'' using TensorProduct.inductionOn with
          | tmul _ _ => simp [smul_hmul, TensorProduct.smul_tmul]
          | add _ _ u v => simp only [map_add, smul_add, u, v]
        | add _ _ u v => simp only [map_add, smul_add, u, v])
      (fun _ _ _ ↦ by simp [map_add])
      (fun _ _ _ ↦ by simp [map_smul])) w)
    (fun _ _ w ↦ by
      induction w using TensorProduct.inductionOn with
      | tmul _ w' =>
        simp only [TensorProduct.lift.tmul, LinearMap.mk₂_apply]
        induction w' using TensorProduct.inductionOn with
        | tmul _ w'' =>
          simp only [TensorProduct.lift.tmul, LinearMap.mk₂_apply]
          induction w'' using TensorProduct.inductionOn with
          | tmul _ _ => simp [add_hmul, TensorProduct.tmul_add]
          | add _ _ u v => simp only [map_add, u, v]; abel
        | add _ _ u v => simp only [map_add, u, v]; abel
      | add _ _ u v => simp only [map_add, u, v]; abel)
    (fun _ _ w ↦ by
      induction w using TensorProduct.inductionOn with
      | tmul _ w' =>
        simp only [TensorProduct.lift.tmul, LinearMap.mk₂_apply]
        induction w' using TensorProduct.inductionOn with
        | tmul _ w'' =>
          simp only [TensorProduct.lift.tmul, LinearMap.mk₂_apply]
          induction w'' using TensorProduct.inductionOn with
          | tmul _ _ => simp [smul_hmul, TensorProduct.tmul_smul]
          | add _ _ u v => simp only [map_add, smul_add, u, v]
        | add _ _ u v => simp only [map_add, smul_add, u, v]
      | add _ _ u v => simp only [map_add, smul_add, u, v])
    (fun _ _ _ ↦ by simp [map_add])
    (fun _ _ _ ↦ by simp [map_smul]))

private def adRight5 (R H : Type*) [CommRing R] [AddCommGroup H] [Module R H]
    [MonoidalHomHopfAlgebra R H] :
    H ⊗[R] (H ⊗[R] (H ⊗[R] (H ⊗[R] H))) →ₗ[R] H ⊗[R] (H ⊗[R] H) :=
  (adRight5Raw R H).comp
    (TensorProduct.map (antipode (R := R) (H := H))
      (TensorProduct.map (antipode (R := R) (H := H))
        (TensorProduct.map LinearMap.id
          (TensorProduct.map (twistInv (R := R) (M := H)).toLinearMap
            (twistInv (R := R) (M := H)).toLinearMap))))

private lemma adRight5_tmul {R H : Type*} [CommRing R] [AddCommGroup H] [Module R H]
    [MonoidalHomHopfAlgebra R H] (a b c d e : H) :
    adRight5 R H (a ⊗ₜ[R] (b ⊗ₜ[R] (c ⊗ₜ[R] (d ⊗ₜ[R] e)))) =
      c ⊗ₜ[R] (hmul R (antipode (R := R) b) (twistInv (R := R) d) ⊗ₜ[R]
        hmul R (antipode (R := R) a) (twistInv (R := R) e)) := by
  rfl

private def adLeft5Raw (R H : Type*) [CommRing R] [AddCommGroup H] [Module R H]
    [MonoidalHomAlgebra R H] :
    H ⊗[R] (H ⊗[R] (H ⊗[R] (H ⊗[R] H))) →ₗ[R] H ⊗[R] (H ⊗[R] H) :=
  TensorProduct.lift (LinearMap.mk₂ R (fun a w ↦
    TensorProduct.lift (LinearMap.mk₂ R (fun b w' ↦
      TensorProduct.lift (LinearMap.mk₂ R (fun c w'' ↦
        TensorProduct.lift (LinearMap.mk₂ R (fun d e ↦
          hmul R a e ⊗ₜ[R] (hmul R b d ⊗ₜ[R] c))
          (fun _ _ _ ↦ by simp [hmul_add, TensorProduct.add_tmul, TensorProduct.tmul_add])
          (fun _ _ _ ↦ by simp [hmul_smul, TensorProduct.smul_tmul, TensorProduct.tmul_smul])
          (fun _ _ _ ↦ by simp [hmul_add, TensorProduct.add_tmul])
          (fun _ _ _ ↦ by simp [hmul_smul, TensorProduct.smul_tmul])) w'')
        (fun _ _ w'' ↦ by
          induction w'' using TensorProduct.inductionOn with
          | tmul _ _ => simp [TensorProduct.tmul_add]
          | add _ _ u v => simp only [map_add, u, v]; abel)
        (fun _ _ w'' ↦ by
          induction w'' using TensorProduct.inductionOn with
          | tmul _ _ => simp [TensorProduct.tmul_smul]
          | add _ _ u v => simp only [map_add, smul_add, u, v])
        (fun _ _ _ ↦ by simp [map_add])
        (fun _ _ _ ↦ by simp [map_smul])) w')
      (fun _ _ w' ↦ by
        induction w' using TensorProduct.inductionOn with
        | tmul _ w'' =>
          simp only [TensorProduct.lift.tmul, LinearMap.mk₂_apply]
          induction w'' using TensorProduct.inductionOn with
          | tmul _ _ => simp [add_hmul, TensorProduct.add_tmul, TensorProduct.tmul_add]
          | add _ _ u v => simp only [map_add, u, v]; abel
        | add _ _ u v => simp only [map_add, u, v]; abel)
      (fun _ _ w' ↦ by
        induction w' using TensorProduct.inductionOn with
        | tmul _ w'' =>
          simp only [TensorProduct.lift.tmul, LinearMap.mk₂_apply]
          induction w'' using TensorProduct.inductionOn with
          | tmul _ _ => simp [smul_hmul, TensorProduct.smul_tmul, TensorProduct.tmul_smul]
          | add _ _ u v => simp only [map_add, smul_add, u, v]
        | add _ _ u v => simp only [map_add, smul_add, u, v])
      (fun _ _ _ ↦ by simp [map_add])
      (fun _ _ _ ↦ by simp [map_smul])) w)
    (fun _ _ w ↦ by
      induction w using TensorProduct.inductionOn with
      | tmul _ w' =>
        simp only [TensorProduct.lift.tmul, LinearMap.mk₂_apply]
        induction w' using TensorProduct.inductionOn with
        | tmul _ w'' =>
          simp only [TensorProduct.lift.tmul, LinearMap.mk₂_apply]
          induction w'' using TensorProduct.inductionOn with
          | tmul _ _ => simp [add_hmul, TensorProduct.add_tmul]
          | add _ _ u v => simp only [map_add, u, v]; abel
        | add _ _ u v => simp only [map_add, u, v]; abel
      | add _ _ u v => simp only [map_add, u, v]; abel)
    (fun _ _ w ↦ by
      induction w using TensorProduct.inductionOn with
      | tmul _ w' =>
        simp only [TensorProduct.lift.tmul, LinearMap.mk₂_apply]
        induction w' using TensorProduct.inductionOn with
        | tmul _ w'' =>
          simp only [TensorProduct.lift.tmul, LinearMap.mk₂_apply]
          induction w'' using TensorProduct.inductionOn with
          | tmul _ _ => simp [smul_hmul, TensorProduct.smul_tmul]
          | add _ _ u v => simp only [map_add, smul_add, u, v]
        | add _ _ u v => simp only [map_add, smul_add, u, v]
      | add _ _ u v => simp only [map_add, smul_add, u, v])
    (fun _ _ _ ↦ by simp [map_add])
    (fun _ _ _ ↦ by simp [map_smul]))

private def adLeft5 (R H : Type*) [CommRing R] [AddCommGroup H] [Module R H]
    [MonoidalHomHopfAlgebra R H] :
    H ⊗[R] (H ⊗[R] (H ⊗[R] (H ⊗[R] H))) →ₗ[R] H ⊗[R] (H ⊗[R] H) :=
  let st := (antipode (R := R) (H := H)).comp (twistInv (R := R) (M := H)).toLinearMap
  (adLeft5Raw R H).comp
    (TensorProduct.map LinearMap.id
      (TensorProduct.map LinearMap.id
        (TensorProduct.map LinearMap.id (TensorProduct.map st st))))

private lemma adLeft5_tmul {R H : Type*} [CommRing R] [AddCommGroup H] [Module R H]
    [MonoidalHomHopfAlgebra R H] (a b c d e : H) :
    adLeft5 R H (a ⊗ₜ[R] (b ⊗ₜ[R] (c ⊗ₜ[R] (d ⊗ₜ[R] e)))) =
      hmul R a (antipode (R := R) (twistInv (R := R) e)) ⊗ₜ[R]
        (hmul R b (antipode (R := R) (twistInv (R := R) d)) ⊗ₜ[R] c) := by
  rfl

section AdjointCoactionsAPI

variable {R H : Type*} [CommRing R] [AddCommGroup H] [Module R H] [MonoidalHomHopfAlgebra R H]

/-- Lemma 5.5(1) equality (`main.tex:662`):
`adRightCoact h = ∑ α(h₁₂) ⊗ S(h₁₁) α⁻¹(h₂) = ∑ α(h₂₁) ⊗ S(α⁻¹(h₁)) h₂₂`. -/
theorem adRightCoact_def (h : H) :
    adRightCoact R H h = adRightFromThree R H
      ((TensorProduct.map (comul (R := R) (C := H))
        (twistInv (R := R) (M := H)).toLinearMap) (comul (R := R) (C := H) h)) := by
  rfl

theorem adLeftCoact_def (h : H) :
    adLeftCoact R H h = adLeftFromThree R H
      ((TensorProduct.map (comul (R := R) (C := H))
        (twistInv (R := R) (M := H)).toLinearMap) (comul (R := R) (C := H) h)) := by
  rfl

theorem adRightCoact_eq (h : H) :
    adRightCoact R H h =
      ((adRightFromThree R H).comp (TensorProduct.assoc R H H H).symm.toLinearMap)
        ((TensorProduct.map (twistInv (R := R) (M := H)).toLinearMap (comul (R := R) (C := H)))
          (comul (R := R) h)) := by
  have hco := hom_coassoc_apply (R := R) (C := H) h
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hco
  rw [adRightCoact_def, LinearMap.comp_apply, LinearEquiv.coe_coe, hco,
    LinearEquiv.symm_apply_apply]

/-- Lemma 5.5(2) equality (repaired `main.tex:665`):
`adLeftCoact h = ∑ h₁₁ S(α⁻¹(h₂)) ⊗ α(h₁₂) = ∑ α⁻¹(h₁) S(h₂₂) ⊗ α(h₂₁)`. -/
theorem adLeftCoact_eq (h : H) :
    adLeftCoact R H h =
      ((adLeftFromThree R H).comp (TensorProduct.assoc R H H H).symm.toLinearMap)
        ((TensorProduct.map (twistInv (R := R) (M := H)).toLinearMap (comul (R := R) (C := H)))
          (comul (R := R) h)) := by
  have hco := hom_coassoc_apply (R := R) (C := H) h
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hco
  rw [adLeftCoact_def, LinearMap.comp_apply, LinearEquiv.coe_coe, hco, LinearEquiv.symm_apply_apply]

theorem isHomMap_adRightCoact : IsHomMap (adRightCoact R H) := by
  refine (isHomMap_iff _).mpr fun h ↦ ?_
  rw [adRightCoact_def, adRightCoact_def, comul_twist_apply]
  induction comul (R := R) (C := H) h using TensorProduct.inductionOn with
  | tmul h₁ _ =>
    simp only [twist_tmul, TensorProduct.map_tmul, LinearEquiv.coe_coe, comul_twist_apply]
    induction comul (R := R) (C := H) h₁ using TensorProduct.inductionOn with
    | tmul _ _ =>
      simp only [twist_tmul, adRightFromThree_tmul, antipode_twist_apply, twistInv_twist]
      rw [← hmul_twist, twist_twistInv]
    | add _ _ u v => simp only [map_add, TensorProduct.add_tmul, u, v]
  | add _ _ u v => simp only [map_add, u, v]

theorem adRightCoact_twist :
    (adRightCoact R H).comp (twist (R := R) (M := H)).toLinearMap =
      (TensorProduct.map (twist (R := R) (M := H)).toLinearMap
        (twist (R := R) (M := H)).toLinearMap).comp (adRightCoact R H) :=
  LinearMap.ext fun h ↦ by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      (isHomMap_adRightCoact (R := R) (H := H)).map_twist]
    induction adRightCoact R H h using TensorProduct.inductionOn with
    | tmul _ _ => rfl
    | add _ _ u v => simp only [map_add, u, v]

@[simp] theorem adRightCoact_twist_apply (h : H) :
    adRightCoact R H (twist (R := R) h) = twist (R := R) (adRightCoact R H h) :=
  isHomMap_adRightCoact.map_twist h

@[simp] theorem adRightCoact_one :
    adRightCoact R H (one (R := R) (A := H)) =
      one (R := R) (A := H) ⊗ₜ[R] one (R := R) (A := H) := by
  rw [adRightCoact_def]
  simp [comul_one_apply, adRightFromThree_tmul]

theorem counit_adRightCoact :
    (TensorProduct.rid R H).toLinearMap.comp
        ((TensorProduct.map LinearMap.id (counit (R := R) (C := H))).comp (adRightCoact R H)) =
      (twistInv (R := R) (M := H)).toLinearMap := by
  ext h
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, adRightCoact_def]
  have h1 (w : H ⊗[R] H) :
      (TensorProduct.rid R H) ((TensorProduct.map LinearMap.id (counit (R := R)))
        (adRightFromThree R H ((TensorProduct.map (comul (R := R)) (twistInv (R := R)).toLinearMap)
          w))) =
      (TensorProduct.rid R H) ((TensorProduct.map LinearMap.id (counit (R := R))) w) := by
    induction w using TensorProduct.inductionOn with
    | tmul a b =>
      simp only [TensorProduct.map_tmul, LinearEquiv.coe_coe, LinearMap.id_apply,
        TensorProduct.rid_tmul]
      have hl := DFunLike.congr_fun (MonoidalHomCoalgebra.counit_comul_left (R := R) (C := H)) a
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hl
      have hinner (ca : H ⊗[R] H) :
          (TensorProduct.rid R H) ((TensorProduct.map LinearMap.id (counit (R := R)))
            (adRightFromThree R H (ca ⊗ₜ[R] twistInv (R := R) b))) =
          counit (R := R) b • twist (R := R)
            ((TensorProduct.lid R H) ((TensorProduct.map (counit (R := R)) LinearMap.id) ca)) := by
        induction ca using TensorProduct.inductionOn with
        | tmul _ _ =>
          simp only [adRightFromThree_tmul, TensorProduct.map_tmul, LinearMap.id_apply,
            TensorProduct.rid_tmul, counit_hmul_apply, counit_antipode, counit_twistInv_apply,
            TensorProduct.lid_tmul, map_smul, mul_smul]
          rw [smul_comm]
        | add _ _ u v => simp only [TensorProduct.add_tmul, map_add, smul_add, u, v]
      rw [hinner (comul (R := R) a), hl, twist_twistInv]
    | add _ _ u v => simp only [map_add, u, v]
  have hr := DFunLike.congr_fun (MonoidalHomCoalgebra.counit_comul_right (R := R) (C := H)) h
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hr
  rw [h1 (comul (R := R) h), hr]

theorem hom_coassoc_adRightCoact :
    (TensorProduct.assoc R H H H).toLinearMap.comp
        ((TensorProduct.map (adRightCoact R H) (twistInv (R := R) (M := H)).toLinearMap).comp
          (adRightCoact R H)) =
      (TensorProduct.map (twistInv (R := R) (M := H)).toLinearMap (comul (R := R) (C := H))).comp
        (adRightCoact R H) := by
  ext h
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  have hRHS : (TensorProduct.map (twistInv (R := R) (M := H)).toLinearMap (comul (R := R)))
      (adRightCoact R H h) = adRight5 R H ((TensorProduct.assoc R H H (H ⊗[R] (H ⊗[R] H)))
        ((TensorProduct.map (comul (R := R)) LinearMap.id)
          ((TensorProduct.assoc R H H (H ⊗[R] H))
            ((TensorProduct.map (comul (R := R)) (comul (R := R))) (comul (R := R) h))))) := by
    rw [adRightCoact_def]
    induction comul (R := R) (C := H) h using TensorProduct.inductionOn with
    | tmul h₁ h₂ =>
      simp only [TensorProduct.map_tmul, LinearEquiv.coe_coe]
      induction comul (R := R) (C := H) h₁ using TensorProduct.inductionOn with
      | tmul h₁₁ _ =>
        simp only [TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.assoc_tmul,
          adRightFromThree_tmul, comul_hmul, comul_antipode, comul_twistInv_apply]
        induction comul (R := R) (C := H) h₁₁ using TensorProduct.inductionOn with
        | tmul _ _ => induction comul (R := R) (C := H) h₂ using TensorProduct.inductionOn with
          | tmul _ _ => simp [adRight5_tmul, hmul_tmul]
          | add _ _ u v => simp only [TensorProduct.tmul_add, map_add, hmul_add, u, v]
        | add _ _ u v =>
          simp only [TensorProduct.add_tmul, map_add, add_hmul, TensorProduct.tmul_add, u, v]
      | add _ _ u v => simp only [TensorProduct.add_tmul, map_add, u, v]
    | add _ _ u v => simp only [map_add, u, v]
  have hLHS : (TensorProduct.assoc R H H H) ((TensorProduct.map (adRightCoact R H)
      (twistInv (R := R) (M := H)).toLinearMap) (adRightCoact R H h)) =
      adRight5 R H ((TensorProduct.map (twistInv (R := R) (M := H)).toLinearMap
        ((TensorProduct.assoc R H H (H ⊗[R] H)).toLinearMap.comp
          (TensorProduct.map ((TensorProduct.map (twist (R := R) (M := H)).toLinearMap
            ((twist (R := R) (M := H)).toLinearMap.comp
              (twist (R := R) (M := H)).toLinearMap)).comp (comul (R := R)))
            (TensorProduct.map (twist (R := R) (M := H)).toLinearMap LinearMap.id))))
        ((TensorProduct.map LinearMap.id (TensorProduct.assoc R H H H).toLinearMap)
          ((TensorProduct.assoc R H (H ⊗[R] H) H)
            ((TensorProduct.map ((TensorProduct.map LinearMap.id (comul (R := R))).comp
              (comul (R := R))) (twistInv (R := R) (M := H)).toLinearMap)
              (comul (R := R) h))))) := by
    rw [adRightCoact_def]
    induction comul (R := R) (C := H) h using TensorProduct.inductionOn with
    | tmul h₁ h₂ =>
      simp only [TensorProduct.map_tmul, LinearEquiv.coe_coe, LinearMap.comp_apply]
      induction comul (R := R) (C := H) h₁ using TensorProduct.inductionOn with
      | tmul h₁₁ h₁₂ =>
        simp only [TensorProduct.map_tmul, LinearMap.id_apply, adRightFromThree_tmul,
          adRightCoact_def, comul_twist_apply]
        induction comul (R := R) (C := H) h₁₂ using TensorProduct.inductionOn with
        | tmul a _ =>
          simp only [twist_tmul, TensorProduct.map_tmul, LinearEquiv.coe_coe, LinearMap.comp_apply,
            LinearMap.id_apply, TensorProduct.assoc_tmul, comul_twist_apply, twistInv_twist]
          induction comul (R := R) (C := H) a using TensorProduct.inductionOn with
          | tmul _ _ =>
            simp only [TensorProduct.map_tmul, LinearMap.comp_apply, LinearEquiv.coe_coe,
              TensorProduct.assoc_tmul, adRightFromThree_tmul, adRight5_tmul, twist_tmul,
              antipode_twist_apply, antipode_twistInv_apply, twistInv_twist, ← hmul_twistInv]
          | add _ _ u v =>
            simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add, u, v]
        | add _ _ u v =>
          simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add, u, v]
      | add _ _ u v => simp only [TensorProduct.add_tmul, map_add, u, v]
    | add _ _ u v => simp only [map_add, u, v]
  rw [hLHS, hRHS, coiter5_eq h]

end AdjointCoactionsAPI

/-- Lemma 5.5(1): `H` with `adRightCoact` as a right `(H, α)`-Hom-comodule. Kept as an explicit
`def` (not a global `instance`) to avoid diamonds with `instHomRightComoduleSelf`. -/
@[instance_reducible]
def homRightComoduleAdjoint (R H : Type*) [CommRing R] [AddCommGroup H] [Module R H]
    [MonoidalHomHopfAlgebra R H] : HomRightComodule R H H where
  toHomModule := inferInstance
  coactRight := adRightCoact R H
  coactRight_twist := adRightCoact_twist
  hom_coassoc_right := hom_coassoc_adRightCoact
  counit_coactRight := counit_adRightCoact

section LeftAdjointCoactionsAPI

variable {R H : Type*} [CommRing R] [AddCommGroup H] [Module R H] [MonoidalHomHopfAlgebra R H]

theorem isHomMap_adLeftCoact : IsHomMap (adLeftCoact R H) := by
  refine (isHomMap_iff _).mpr fun h ↦ ?_
  rw [adLeftCoact_def, adLeftCoact_def, comul_twist_apply]
  induction comul (R := R) (C := H) h using TensorProduct.inductionOn with
  | tmul h₁ _ =>
    simp only [twist_tmul, TensorProduct.map_tmul, LinearEquiv.coe_coe, comul_twist_apply]
    induction comul (R := R) (C := H) h₁ using TensorProduct.inductionOn with
    | tmul _ _ =>
      simp only [twist_tmul, adLeftFromThree_tmul, antipode_twistInv_apply, twistInv_twist]
      rw [← hmul_twist, twist_twistInv]
    | add _ _ u v => simp only [map_add, TensorProduct.add_tmul, u, v]
  | add _ _ u v => simp only [map_add, u, v]

theorem adLeftCoact_twist :
    (adLeftCoact R H).comp (twist (R := R) (M := H)).toLinearMap =
      (TensorProduct.map (twist (R := R) (M := H)).toLinearMap
        (twist (R := R) (M := H)).toLinearMap).comp (adLeftCoact R H) :=
  LinearMap.ext fun h ↦ by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      (isHomMap_adLeftCoact (R := R) (H := H)).map_twist]
    induction adLeftCoact R H h using TensorProduct.inductionOn with
    | tmul _ _ => rfl
    | add _ _ u v => simp only [map_add, u, v]

@[simp] theorem adLeftCoact_twist_apply (h : H) :
    adLeftCoact R H (twist (R := R) h) = twist (R := R) (adLeftCoact R H h) :=
  isHomMap_adLeftCoact.map_twist h

theorem counit_adLeftCoact :
    (TensorProduct.lid R H).toLinearMap.comp
        ((TensorProduct.map (counit (R := R) (C := H)) LinearMap.id).comp (adLeftCoact R H)) =
      (twistInv (R := R) (M := H)).toLinearMap := by
  ext h
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, adLeftCoact_def]
  have h1 (w : H ⊗[R] H) :
      (TensorProduct.lid R H) ((TensorProduct.map (counit (R := R)) LinearMap.id)
        (adLeftFromThree R H ((TensorProduct.map (comul (R := R)) (twistInv (R := R)).toLinearMap)
          w))) =
      (TensorProduct.rid R H) ((TensorProduct.map LinearMap.id (counit (R := R))) w) := by
    induction w using TensorProduct.inductionOn with
    | tmul a b =>
      simp only [TensorProduct.map_tmul, LinearEquiv.coe_coe, LinearMap.id_apply,
        TensorProduct.rid_tmul]
      have hl := DFunLike.congr_fun (MonoidalHomCoalgebra.counit_comul_left (R := R) (C := H)) a
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hl
      have hinner (ca : H ⊗[R] H) :
          (TensorProduct.lid R H) ((TensorProduct.map (counit (R := R)) LinearMap.id)
            (adLeftFromThree R H (ca ⊗ₜ[R] twistInv (R := R) b))) =
          counit (R := R) b • twist (R := R)
            ((TensorProduct.lid R H) ((TensorProduct.map (counit (R := R)) LinearMap.id) ca)) := by
        induction ca using TensorProduct.inductionOn with
        | tmul _ _ =>
          simp only [adLeftFromThree_tmul, TensorProduct.map_tmul, LinearMap.id_apply,
            TensorProduct.lid_tmul, counit_hmul_apply, counit_antipode, counit_twistInv_apply,
            map_smul, mul_smul]
          rw [smul_comm]
        | add _ _ u v => simp only [TensorProduct.add_tmul, map_add, smul_add, u, v]
      rw [hinner (comul (R := R) a), hl, twist_twistInv]
    | add _ _ u v => simp only [map_add, u, v]
  have hr := DFunLike.congr_fun (MonoidalHomCoalgebra.counit_comul_right (R := R) (C := H)) h
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hr
  rw [h1 (comul (R := R) h), hr]

theorem hom_coassoc_adLeftCoact :
    (TensorProduct.map (twistInv (R := R) (M := H)).toLinearMap (adLeftCoact R H)).comp
        (adLeftCoact R H) =
      (TensorProduct.assoc R H H H).toLinearMap.comp
        ((TensorProduct.map (comul (R := R) (C := H)) (twistInv (R := R) (M := H)).toLinearMap).comp
          (adLeftCoact R H)) := by
  ext h
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  have hRHS : (TensorProduct.assoc R H H H) ((TensorProduct.map (comul (R := R))
      (twistInv (R := R) (M := H)).toLinearMap) (adLeftCoact R H h)) =
      adLeft5 R H ((TensorProduct.assoc R H H (H ⊗[R] (H ⊗[R] H)))
        ((TensorProduct.map (comul (R := R)) LinearMap.id)
          ((TensorProduct.assoc R H H (H ⊗[R] H))
            ((TensorProduct.map (comul (R := R)) (comul (R := R))) (comul (R := R) h))))) := by
    rw [adLeftCoact_def]
    induction comul (R := R) (C := H) h using TensorProduct.inductionOn with
    | tmul h₁ h₂ =>
      simp only [TensorProduct.map_tmul]
      induction comul (R := R) (C := H) h₁ using TensorProduct.inductionOn with
      | tmul h₁₁ _ =>
        simp only [TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.assoc_tmul,
          adLeftFromThree_tmul, comul_hmul, comul_antipode, comul_twistInv_apply,
          LinearEquiv.coe_coe]
        induction comul (R := R) (C := H) h₁₁ using TensorProduct.inductionOn with
        | tmul _ _ => induction comul (R := R) (C := H) h₂ using TensorProduct.inductionOn with
          | tmul _ _ =>
            simp only [LinearMap.comp_apply, twistInv_tmul, TensorProduct.comm_tmul,
              TensorProduct.map_tmul, LinearEquiv.coe_coe, hmul_tmul, TensorProduct.assoc_tmul,
              adLeft5_tmul, twistInv_twist]
          | add _ _ u v =>
            simp only [TensorProduct.tmul_add, TensorProduct.add_tmul, map_add, hmul_add, u, v]
        | add _ _ u v =>
          simp only [TensorProduct.add_tmul, map_add, add_hmul, u, v]
      | add _ _ u v => simp only [TensorProduct.add_tmul, map_add, u, v]
    | add _ _ u v => simp only [map_add, u, v]
  have hLHS : (TensorProduct.map (twistInv (R := R) (M := H)).toLinearMap (adLeftCoact R H))
      (adLeftCoact R H h) =
      adLeft5 R H ((TensorProduct.map (twistInv (R := R) (M := H)).toLinearMap
        ((TensorProduct.assoc R H H (H ⊗[R] H)).toLinearMap.comp
          (TensorProduct.map ((TensorProduct.map (twist (R := R) (M := H)).toLinearMap
            ((twist (R := R) (M := H)).toLinearMap.comp
              (twist (R := R) (M := H)).toLinearMap)).comp (comul (R := R)))
            (TensorProduct.map (twist (R := R) (M := H)).toLinearMap LinearMap.id))))
        ((TensorProduct.map LinearMap.id (TensorProduct.assoc R H H H).toLinearMap)
          ((TensorProduct.assoc R H (H ⊗[R] H) H)
            ((TensorProduct.map ((TensorProduct.map LinearMap.id (comul (R := R))).comp
              (comul (R := R))) (twistInv (R := R) (M := H)).toLinearMap)
              (comul (R := R) h))))) := by
    rw [adLeftCoact_def]
    induction comul (R := R) (C := H) h using TensorProduct.inductionOn with
    | tmul h₁ h₂ =>
      simp only [TensorProduct.map_tmul, LinearEquiv.coe_coe, LinearMap.comp_apply]
      induction comul (R := R) (C := H) h₁ using TensorProduct.inductionOn with
      | tmul h₁₁ h₁₂ =>
        simp only [TensorProduct.map_tmul, LinearMap.id_apply, adLeftFromThree_tmul,
          adLeftCoact_def, comul_twist_apply]
        induction comul (R := R) (C := H) h₁₂ using TensorProduct.inductionOn with
        | tmul a _ =>
          simp only [twist_tmul, TensorProduct.map_tmul, LinearEquiv.coe_coe, LinearMap.comp_apply,
            LinearMap.id_apply, TensorProduct.assoc_tmul, comul_twist_apply, twistInv_twist]
          induction comul (R := R) (C := H) a using TensorProduct.inductionOn with
          | tmul _ _ =>
            simp only [TensorProduct.map_tmul, LinearMap.comp_apply, LinearEquiv.coe_coe,
              TensorProduct.assoc_tmul, adLeftFromThree_tmul, adLeft5_tmul, twist_tmul,
              antipode_twistInv_apply, twistInv_twist, ← hmul_twistInv]
          | add _ _ u v =>
            simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add, u, v]
        | add _ _ u v =>
          simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add, u, v]
      | add _ _ u v => simp only [TensorProduct.add_tmul, map_add, u, v]
    | add _ _ u v => simp only [map_add, u, v]
  rw [hLHS, hRHS, coiter5_eq h]

end LeftAdjointCoactionsAPI

/-- Lemma 5.5(2) (repaired): `H` with `adLeftCoact` as a left `(H, α)`-Hom-comodule. Kept as an
explicit `def` (not a global `instance`) to avoid diamonds with `instHomLeftComoduleSelf`. -/
@[instance_reducible]
def homLeftComoduleAdjoint (R H : Type*) [CommRing R] [AddCommGroup H] [Module R H]
    [MonoidalHomHopfAlgebra R H] : HomLeftComodule R H H where
  toHomModule := inferInstance
  coactLeft := adLeftCoact R H
  coactLeft_twist := adLeftCoact_twist
  hom_coassoc_left := hom_coassoc_adLeftCoact
  counit_coactLeft := counit_adLeftCoact

end Papers.arxiv_1905_10639
