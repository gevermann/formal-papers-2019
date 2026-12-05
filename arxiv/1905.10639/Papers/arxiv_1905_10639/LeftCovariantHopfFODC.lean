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
public import Papers.arxiv_1905_10639.LeftCovariantFODC
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Left-Covariant Hom-FODC and Their Right Hom-Ideals

Section 4.1 ("Left-Covariant Hom-FODC and Their Right Hom-ideals") of Serkan Karaçuha, *Covariant
Differential Calculus Over Monoidal Hom-Hopf Algebras* (`arXiv:1905.10639v1`), over any commutative
ring `R`.
-/

public section

namespace Papers.arxiv_1905_10639

open MonoidalHom
open scoped TensorProduct

/-! ### 1. Left-covariant Hom-FODC over a monoidal Hom-Hopf algebra -/

/-- A left-covariant `(H, α)`-Hom-FODC over a monoidal Hom-Hopf algebra `(H, α)` is a
left-covariant Hom-FODC over `(H, α)` viewed as a left Hom-quantum space via `comul`. -/
abbrev LeftCovariantHopfFODC (R H Γ : Type*) [CommRing R] [AddCommGroup H] [Module R H]
    [MonoidalHomHopfAlgebra R H] [AddCommGroup Γ] [Module R Γ] : Type _ :=
  LeftCovariantHomFODC R H H Γ

/-- Predicate asserting that an `(H, α)`-Hom-FODC `(Γ, γ)` admits a left-covariant coaction over
`(H, α)`. -/
abbrev IsLeftCovariantHopfFODC (R H Γ : Type*) [CommRing R] [AddCommGroup H] [Module R H]
    [MonoidalHomHopfAlgebra R H] [AddCommGroup Γ] [Module R Γ] [HomModule R Γ]
    [HomFODC R H Γ] : Prop :=
  IsLeftCovariantHomFODC R H H Γ

section LeftCovariantHopfDefs
variable {R H Γ : Type*} [CommRing R] [AddCommGroup H] [Module R H] [MonoidalHomHopfAlgebra R H]
  [AddCommGroup Γ] [Module R Γ] [HomModule R Γ] [HomFODC R H Γ]

/-- Remark 4.2: an `(H, α)`-Hom-FODC `(Γ, γ)` is left-covariant iff there exists a Hom-linear
map `ϕ : Γ →ₗ[R] H ⊗[R] Γ` satisfying `ϕ(h · dg) = Δ(h) · (id ⊗ d)(Δ(g))`. -/
theorem isLeftCovariantHopfFODC_iff_exists_homMap :
    IsLeftCovariantHopfFODC R H Γ ↔
      ∃ ϕ : Γ →ₗ[R] H ⊗[R] Γ, IsHomMap ϕ ∧ ∀ h g : H,
        ϕ (hsmulLeft R h (diff (R := R) (Γ := Γ) g)) =
          hsmulLeft R (comul (R := R) (C := H) h)
            ((TensorProduct.map LinearMap.id (diff (R := R) (A := H) (Γ := Γ)))
              (comul (R := R) (C := H) g)) := by
  simpa [IsLeftCovariantHopfFODC, coactLeft_self] using
    (isLeftCovariantHomFODC_iff_exists_homMap (R := R) (H := H) (A := H) (Γ := Γ))

end LeftCovariantHopfDefs

/-! ### 3. Example 4.3: Universal Hom-FODC `Ω¹(H) = H ⊗ ker ε` -/

/-- The kernel `ker ε` of the counit `counit : H →ₗ[R] R` as a `Submodule R H`. -/
abbrev KerCounit (R H : Type*) [CommRing R] [AddCommGroup H] [Module R H]
    [MonoidalHomCoalgebra R H] : Submodule R H :=
  LinearMap.ker (counit (R := R) (C := H))

/-- The universal first-order differential calculus `Ω¹(H) = H ⊗[R] ker ε` over a monoidal
Hom-Hopf algebra `(H, α)`. -/
def UniversalHopfFODC (R H : Type*) [CommRing R] [AddCommGroup H] [Module R H]
    [MonoidalHomHopfAlgebra R H] : Type _ :=
  H ⊗[R] KerCounit R H

section UniversalHopfBasic
variable {R H : Type*} [CommRing R] [AddCommGroup H] [Module R H] [MonoidalHomHopfAlgebra R H]

instance instAddCommGroupUniversalHopfFODC : AddCommGroup (UniversalHopfFODC R H) :=
  inferInstanceAs (AddCommGroup (H ⊗[R] KerCounit R H))

instance instModuleUniversalHopfFODC : Module R (UniversalHopfFODC R H) :=
  inferInstanceAs (Module R (H ⊗[R] KerCounit R H))

end UniversalHopfBasic

/-- Canonical `R`-linear identification `UniversalHopfFODC R H ≃ₗ[R] H ⊗[R] KerCounit R H`. -/
def UniversalHopfFODC.toKerTensor (R H : Type*) [CommRing R] [AddCommGroup H] [Module R H]
    [MonoidalHomHopfAlgebra R H] : UniversalHopfFODC R H ≃ₗ[R] H ⊗[R] KerCounit R H :=
  LinearEquiv.refl R (H ⊗[R] KerCounit R H)

/-- Canonical `R`-linear identification `H ⊗[R] KerCounit R H ≃ₗ[R] UniversalHopfFODC R H`. -/
def UniversalHopfFODC.ofKerTensor (R H : Type*) [CommRing R] [AddCommGroup H] [Module R H]
    [MonoidalHomHopfAlgebra R H] : H ⊗[R] KerCounit R H ≃ₗ[R] UniversalHopfFODC R H :=
  LinearEquiv.refl R (H ⊗[R] KerCounit R H)

section UniversalHopfKerAPI
variable {R H : Type*} [CommRing R] [AddCommGroup H] [Module R H] [MonoidalHomHopfAlgebra R H]

@[simp] theorem UniversalHopfFODC.toKerTensor_ofKerTensor (z : H ⊗[R] KerCounit R H) :
    UniversalHopfFODC.toKerTensor R H (UniversalHopfFODC.ofKerTensor R H z) = z := by rfl
@[simp] theorem UniversalHopfFODC.ofKerTensor_toKerTensor (z : UniversalHopfFODC R H) :
    UniversalHopfFODC.ofKerTensor R H (UniversalHopfFODC.toKerTensor R H z) = z := by rfl

instance instHomModuleUniversalHopfFODC : HomModule R (UniversalHopfFODC R H) :=
  inferInstanceAs (HomModule R (H ⊗[R] KerCounit R H))

@[simp] theorem UniversalHopfFODC.twist_ofKerTensor (z : H ⊗[R] KerCounit R H) : twist (R := R)
    (UniversalHopfFODC.ofKerTensor R H z) = UniversalHopfFODC.ofKerTensor R H (twist (R := R) z) :=
  by rfl
@[simp] theorem UniversalHopfFODC.twistInv_ofKerTensor (z : H ⊗[R] KerCounit R H) :
    twistInv (R := R) (UniversalHopfFODC.ofKerTensor R H z) =
      UniversalHopfFODC.ofKerTensor R H (twistInv (R := R) z) := by rfl
@[simp] theorem UniversalHopfFODC.twist_toKerTensor (z : UniversalHopfFODC R H) : twist (R := R)
    (UniversalHopfFODC.toKerTensor R H z) = UniversalHopfFODC.toKerTensor R H (twist (R := R) z) :=
  by rfl
@[simp] theorem UniversalHopfFODC.twistInv_toKerTensor (z : UniversalHopfFODC R H) :
    twistInv (R := R) (UniversalHopfFODC.toKerTensor R H z) =
      UniversalHopfFODC.toKerTensor R H (twistInv (R := R) z) := by rfl

/-- Induction principle on `UniversalHopfFODC R H` via elementary tensors `g ⊗ₜ k`. -/
@[elab_as_elim] theorem UniversalHopfFODC.induction_on {motive : UniversalHopfFODC R H → Prop}
    (z : UniversalHopfFODC R H)
    (tmul : ∀ (g : H) (k : KerCounit R H), motive (UniversalHopfFODC.ofKerTensor R H (g ⊗ₜ[R] k)))
    (add : ∀ z₁ z₂, motive z₁ → motive z₂ → motive (z₁ + z₂)) : motive z :=
  TensorProduct.inductionOn (motive := fun t ↦ motive (UniversalHopfFODC.ofKerTensor R H t))
    (UniversalHopfFODC.toKerTensor R H z) tmul add

end UniversalHopfKerAPI

/-- Canonical generator `h ⊗ₜ ⟨bar R k, ...⟩` inside `UniversalHopfFODC R H`. -/
def univTmulBar (R : Type*) {H : Type*} [CommRing R] [AddCommGroup H] [Module R H]
    [MonoidalHomHopfAlgebra R H] (h k : H) : UniversalHopfFODC R H :=
  UniversalHopfFODC.ofKerTensor R H (h ⊗ₜ[R] ⟨bar R k, bar_mem_kerCounit k⟩)

/-- The universal left-invariant Maurer–Cartan form `ω(g) = 1_H ⊗ α⁻¹(ḡ)` in `Ω¹(H)`. -/
def univOmega (R H : Type*) [CommRing R] [AddCommGroup H] [Module R H]
    [MonoidalHomHopfAlgebra R H] (g : H) : UniversalHopfFODC R H :=
  univTmulBar R (one (R := R) (A := H)) (twistInv (R := R) g)

/-- Bundled `R`-linear form map `univOmegaMap : H →ₗ[R] UniversalHopfFODC R H`. -/
def univOmegaMap (R H : Type*) [CommRing R] [AddCommGroup H] [Module R H]
    [MonoidalHomHopfAlgebra R H] : H →ₗ[R] UniversalHopfFODC R H :=
  ((UniversalHopfFODC.ofKerTensor R H).toLinearMap.comp
    (TensorProduct.mk R H (KerCounit R H) (one (R := R) (A := H)))).comp
    (((barLinearMap R H).codRestrict (KerCounit R H) bar_mem_kerCounit).comp
      (twistInv (R := R) (M := H)).toLinearMap)

/-- Canonical `R`-linear embedding `Ω¹(H) →ₗ[R] H ⊗[R] H`. -/
def UniversalHopfFODC.toTensor (R H : Type*) [CommRing R] [AddCommGroup H] [Module R H]
    [MonoidalHomHopfAlgebra R H] : UniversalHopfFODC R H →ₗ[R] H ⊗[R] H :=
  (TensorProduct.map (LinearMap.id (R := R) (M := H)) (KerCounit R H).subtype).comp
    (UniversalHopfFODC.toKerTensor R H).toLinearMap

section UniversalToTensorAPI
variable {R H : Type*} [CommRing R] [AddCommGroup H] [Module R H] [MonoidalHomHopfAlgebra R H]

private lemma univ_toTensor_injective : Function.Injective (UniversalHopfFODC.toTensor R H) := by
  let leftInv : H ⊗[R] H →ₗ[R] UniversalHopfFODC R H :=
    (UniversalHopfFODC.ofKerTensor R H).toLinearMap.comp
      (TensorProduct.map LinearMap.id ((barLinearMap R H).codRestrict _ bar_mem_kerCounit))
  refine Function.LeftInverse.injective (g := leftInv) fun x ↦ ?_
  induction x using UniversalHopfFODC.induction_on with
  | tmul _ k =>
    simp only [leftInv, UniversalHopfFODC.toTensor, LinearMap.comp_apply, LinearEquiv.coe_coe,
      UniversalHopfFODC.toKerTensor_ofKerTensor, TensorProduct.map_tmul, LinearMap.id_apply,
      Submodule.subtype_apply]
    congr 2; exact Subtype.ext (bar_eq_self_of_counit_eq_zero (LinearMap.mem_ker.mp k.2))
  | add _ _ hu hv => simp only [map_add] at hu hv ⊢; rw [hu, hv]

@[simp] theorem UniversalHopfFODC.toTensor_ofKerTensor_tmul (g : H) (k : KerCounit R H) :
    UniversalHopfFODC.toTensor R H (UniversalHopfFODC.ofKerTensor R H (g ⊗ₜ[R] k)) =
      g ⊗ₜ[R] (k : H) := by rfl
@[simp] theorem UniversalHopfFODC.toTensor_twist (x : UniversalHopfFODC R H) :
    UniversalHopfFODC.toTensor R H (twist (R := R) x) =
      twist (R := R) (UniversalHopfFODC.toTensor R H x) := by
  induction x using UniversalHopfFODC.induction_on with
  | tmul _ _ => simp | add _ _ hu hv => simp only [map_add, hu, hv]
@[simp] theorem UniversalHopfFODC.toTensor_twistInv (x : UniversalHopfFODC R H) :
    UniversalHopfFODC.toTensor R H (twistInv (R := R) x) =
      twistInv (R := R) (UniversalHopfFODC.toTensor R H x) := by
  induction x using UniversalHopfFODC.induction_on with
  | tmul _ _ => simp | add _ _ hu hv => simp only [map_add, hu, hv]
@[simp] theorem UniversalHopfFODC.toTensor_univTmulBar (h k : H) :
    UniversalHopfFODC.toTensor R H (univTmulBar R h k) = h ⊗ₜ[R] bar R k := by rfl
@[simp] theorem UniversalHopfFODC.toTensor_univOmega (g : H) :
    UniversalHopfFODC.toTensor R H (univOmega R H g) =
      one (R := R) (A := H) ⊗ₜ[R] bar R (twistInv (R := R) g) := by rfl

end UniversalToTensorAPI

section UniversalOmegaAPI
variable {R H : Type*} [CommRing R] [AddCommGroup H] [Module R H] [MonoidalHomHopfAlgebra R H]

@[simp] theorem univOmegaMap_apply (g : H) : univOmegaMap R H g = univOmega R H g := by rfl
@[simp] theorem univOmega_zero : univOmega R H (0 : H) = 0 := map_zero (univOmegaMap R H)
@[simp] theorem univOmega_add (a b : H) :
    univOmega R H (a + b) = univOmega R H a + univOmega R H b := map_add (univOmegaMap R H) a b
@[simp] theorem univOmega_smul (r : R) (a : H) :
    univOmega R H (r • a) = r • univOmega R H a := map_smul (univOmegaMap R H) r a
@[simp] theorem univOmega_sub (a b : H) :
    univOmega R H (a - b) = univOmega R H a - univOmega R H b := map_sub (univOmegaMap R H) a b
@[simp] theorem univOmega_one : univOmega R H (one (R := R) (A := H)) = 0 := by
  apply univ_toTensor_injective; simp
@[simp] theorem univOmega_bar (g : H) : univOmega R H (bar R g) = univOmega R H g := by
  rw [bar_def, univOmega_sub, univOmega_smul, univOmega_one, smul_zero, sub_zero]
@[simp] theorem univOmega_twist (g : H) :
    univOmega R H (twist (R := R) g) = twist (R := R) (univOmega R H g) := by
  apply univ_toTensor_injective; simp
@[simp] theorem univOmega_twistInv (g : H) :
    univOmega R H (twistInv (R := R) g) = twistInv (R := R) (univOmega R H g) := by
  apply univ_toTensor_injective; simp

end UniversalOmegaAPI

/-- Left `H`-Hom-action map on `UniversalHopfFODC R H`. -/
def UniversalHopfFODC.leftAct (R H : Type*) [CommRing R] [AddCommGroup H] [Module R H]
    [MonoidalHomHopfAlgebra R H] :
    H ⊗[R] UniversalHopfFODC R H →ₗ[R] UniversalHopfFODC R H :=
  (UniversalHopfFODC.ofKerTensor R H).toLinearMap.comp <|
    (TensorProduct.map (mul (R := R) (A := H))
      (twist (R := R) (M := KerCounit R H)).toLinearMap).comp <|
      (TensorProduct.assoc R H H (KerCounit R H)).symm.toLinearMap.comp
        (TensorProduct.map (twistInv (R := R) (M := H)).toLinearMap
          (UniversalHopfFODC.toKerTensor R H).toLinearMap)

/-- Right `H`-Hom-action map on `UniversalHopfFODC R H`. -/
def UniversalHopfFODC.rightAct (R H : Type*) [CommRing R] [AddCommGroup H] [Module R H]
    [MonoidalHomHopfAlgebra R H] :
    UniversalHopfFODC R H ⊗[R] H →ₗ[R] UniversalHopfFODC R H :=
  let kerMulRightBilin : KerCounit R H →ₗ[R] H →ₗ[R] KerCounit R H := LinearMap.mk₂ R
    (fun k g ↦ ⟨hmul R (k : H) g, by
      rw [LinearMap.mem_ker, counit_hmul_apply, LinearMap.mem_ker.mp k.2, zero_mul]⟩)
    (fun _ _ _ ↦ Subtype.ext <| add_hmul _ _ _) (fun _ _ _ ↦ Subtype.ext <| smul_hmul _ _ _)
    (fun _ _ _ ↦ Subtype.ext <| hmul_add _ _ _) (fun _ _ _ ↦ Subtype.ext <| hmul_smul _ _ _)
  ((UniversalHopfFODC.ofKerTensor R H).toLinearMap.comp <|
    (TensorProduct.map (mul (R := R) (A := H)) (TensorProduct.lift kerMulRightBilin)).comp
      (TensorProduct.tensorTensorTensorComm R H (KerCounit R H) H H).toLinearMap).comp
    (TensorProduct.map (UniversalHopfFODC.toKerTensor R H).toLinearMap (comul (R := R) (C := H)))

section UniversalHopfBimoduleAPI
variable {R H : Type*} [CommRing R] [AddCommGroup H] [Module R H] [MonoidalHomHopfAlgebra R H]

private lemma univ_comul_twist (a : H) :
    comul (R := R) (C := H) (twist (R := R) a) = twist (R := R) (comul (R := R) (C := H) a) :=
  (isHomMap_comul (R := R) (C := H)).map_twist a

private lemma toTensor_leftAct (a : H) (x : UniversalHopfFODC R H) :
    UniversalHopfFODC.toTensor R H (UniversalHopfFODC.leftAct R H (a ⊗ₜ[R] x)) =
      hmul R (twistInv (R := R) a ⊗ₜ[R] one (R := R) (A := H))
        (UniversalHopfFODC.toTensor R H x) := by
  induction x using UniversalHopfFODC.induction_on with
  | tmul g k =>
    change hmul R (twistInv (R := R) a) g ⊗ₜ[R] twist (R := R) (k : H) =
      hmul R (twistInv (R := R) a) g ⊗ₜ[R] hmul R (one (R := R) (A := H)) (k : H)
    rw [one_hmul]
  | add _ _ hu hv => simp only [TensorProduct.tmul_add, map_add, hmul_add] at hu hv ⊢; rw [hu, hv]

private lemma toTensor_rightAct (x : UniversalHopfFODC R H) (b : H) :
    UniversalHopfFODC.toTensor R H (UniversalHopfFODC.rightAct R H (x ⊗ₜ[R] b)) =
      hmul R (UniversalHopfFODC.toTensor R H x) (comul (R := R) b) := by
  induction x using UniversalHopfFODC.induction_on with
  | tmul _ _ =>
    dsimp [UniversalHopfFODC.rightAct]
    induction comul (R := R) b using TensorProduct.inductionOn with
    | tmul _ _ => rfl
    | add _ _ hu hv => simp only [map_add, TensorProduct.tmul_add, hmul_add] at hu hv ⊢; rw [hu, hv]
  | add _ _ hu hv => simp only [TensorProduct.add_tmul, map_add, add_hmul] at hu hv ⊢; rw [hu, hv]

instance instHomLeftModuleUniversalHopfFODC : HomLeftModule R H (UniversalHopfFODC R H) where
  hlact := UniversalHopfFODC.leftAct R H
  hlact_twist a m := by
    apply univ_toTensor_injective
    simp only [UniversalHopfFODC.toTensor_twist, toTensor_leftAct, twistInv_twist]
    rw [← hmul_twist, twist_tmul, twist_twistInv, twist_one]
  hom_mul_hlact a b m := by
    apply univ_toTensor_injective
    simp only [toTensor_leftAct, UniversalHopfFODC.toTensor_twist, ← hmul_twistInv, twistInv_twist]
    simpa [← hmul_def] using (hom_assoc (R := R) (twistInv (R := R) a ⊗ₜ[R] one (R := R) (A := H))
      (twistInv (R := R) b ⊗ₜ[R] one (R := R) (A := H)) (UniversalHopfFODC.toTensor R H m)).symm
  one_hlact m := by
    apply univ_toTensor_injective
    rw [toTensor_leftAct, UniversalHopfFODC.toTensor_twist, twistInv_one, ← one_tensorProduct,
      one_hmul]

instance instHomRightModuleUniversalHopfFODC : HomRightModule R H (UniversalHopfFODC R H) where
  hract := UniversalHopfFODC.rightAct R H
  hract_twist m a := by
    apply univ_toTensor_injective
    simp only [toTensor_rightAct, UniversalHopfFODC.toTensor_twist, univ_comul_twist, hmul_twist]
  hom_hract_mul m a b := by
    apply univ_toTensor_injective
    simp only [toTensor_rightAct, UniversalHopfFODC.toTensor_twist, comul_hmul,
      univ_comul_twist, hom_assoc]
  hract_one m := by
    apply univ_toTensor_injective
    rw [toTensor_rightAct, comul_one_apply, ← one_tensorProduct, hmul_one,
      UniversalHopfFODC.toTensor_twist]

private lemma hlact_univ_eq (g : H) (x : UniversalHopfFODC R H) :
    hsmulLeft R g x = UniversalHopfFODC.leftAct R H (g ⊗ₜ[R] x) := by rw [hsmulLeft_def]; rfl
@[simp] theorem UniversalHopfFODC.toTensor_hsmulLeft (g : H) (x : UniversalHopfFODC R H) :
    UniversalHopfFODC.toTensor R H (hsmulLeft R g x) =
      hmul R (twistInv (R := R) g ⊗ₜ[R] one (R := R) (A := H))
        (UniversalHopfFODC.toTensor R H x) := by rw [hlact_univ_eq]; exact toTensor_leftAct g x
@[simp] theorem UniversalHopfFODC.toTensor_hsmulRight (x : UniversalHopfFODC R H) (g : H) :
    UniversalHopfFODC.toTensor R H (hsmulRight R x g) =
      hmul R (UniversalHopfFODC.toTensor R H x) (comul (R := R) g) := by
  rw [hsmulRight_def]; exact toTensor_rightAct x g

instance instHomBimoduleUniversalHopfFODC : HomBimodule R H H (UniversalHopfFODC R H) where
  hsmul_assoc a m b := by
    apply univ_toTensor_injective
    simp only [UniversalHopfFODC.toTensor_hsmulLeft, UniversalHopfFODC.toTensor_hsmulRight,
      univ_comul_twist, twistInv_twist]
    simpa [twist_tmul] using hom_assoc (R := R) (A := H ⊗[R] H)
      (twistInv (R := R) a ⊗ₜ[R] one (R := R) (A := H))
      (UniversalHopfFODC.toTensor R H m) (comul (R := R) b)

@[simp] theorem hsmulLeft_univOmega (g h : H) :
    hsmulLeft R g (univOmega R H h) = univTmulBar R g h := by
  apply univ_toTensor_injective; simp [one_hmul]
theorem hsmulLeft_hsmulLeft_univOmega (g' g h : H) :
    hsmulLeft R g' (hsmulLeft R g (univOmega R H h)) =
      hsmulLeft R (hmul R (twistInv (R := R) g') g) (univOmega R H (twist (R := R) h)) := by
  rw [hsmulLeft_hsmulLeft, univOmega_twist]
theorem hsmulRight_hsmulLeft_univOmega (g' h g : H) :
    hsmulRight R (hsmulLeft R g' (univOmega R H h)) g =
      (hlact (R := R)) ((TensorProduct.map ((mul (R := R)).comp (TensorProduct.mk R H H g'))
        ((univOmegaMap R H).comp ((mul (R := R)).comp (TensorProduct.mk R H H (bar R h)))))
        (comul (R := R) g)) := by
  apply univ_toTensor_injective
  simp only [UniversalHopfFODC.toTensor_hsmulRight, hsmulLeft_univOmega,
    UniversalHopfFODC.toTensor_univTmulBar]
  induction comul (R := R) g using TensorProduct.inductionOn with
  | tmul _ g₂ =>
    have hbar : bar R (hmul R (bar R h) g₂) = hmul R (bar R h) g₂ :=
      bar_eq_self_of_counit_eq_zero (by rw [counit_hmul_apply, counit_bar, zero_mul])
    simp only [hmul_tmul, TensorProduct.map_tmul, LinearMap.comp_apply, TensorProduct.mk_apply,
      hlact_tmul, UniversalHopfFODC.toTensor_hsmulLeft, ← hmul_def, univOmegaMap_apply,
      UniversalHopfFODC.toTensor_univOmega, hmul_one, bar_twistInv]
    rw [twist_twistInv, one_hmul_twistInv, hbar]
  | add _ _ hu hv => simp only [hmul_add, map_add, hu, hv]

end UniversalHopfBimoduleAPI

/-- Universal exterior derivative `d : H →ₗ[R] UniversalHopfFODC R H` given by
`h ↦ h₁ ⊗ₜ bar h₂ = h₁ · univOmega h₂`. -/
def univDiff (R H : Type*) [CommRing R] [AddCommGroup H] [Module R H]
    [MonoidalHomHopfAlgebra R H] : H →ₗ[R] UniversalHopfFODC R H :=
  ((UniversalHopfFODC.ofKerTensor R H).toLinearMap.comp
    (TensorProduct.map (LinearMap.id (R := R) (M := H))
      ((barLinearMap R H).codRestrict (KerCounit R H) bar_mem_kerCounit))).comp
    (comul (R := R) (C := H))

section UniversalHopfDiffAPI
variable {R H : Type*} [CommRing R] [AddCommGroup H] [Module R H] [MonoidalHomHopfAlgebra R H]

@[simp] theorem UniversalHopfFODC.toTensor_univDiff (h : H) :
    UniversalHopfFODC.toTensor R H (univDiff R H h) =
      (TensorProduct.map (LinearMap.id (R := R) (M := H)) (barLinearMap R H))
        (comul (R := R) (C := H) h) := by
  change UniversalHopfFODC.toTensor R H (UniversalHopfFODC.ofKerTensor R H (TensorProduct.map
    LinearMap.id ((barLinearMap R H).codRestrict _ bar_mem_kerCounit) (comul (R := R) h))) = _
  induction comul (R := R) (C := H) h using TensorProduct.inductionOn with
  | tmul _ _ => rfl | add _ _ hu hv => simp only [map_add, hu, hv]

theorem univDiff_eq_hlact_univOmega (h : H) :
    univDiff R H h = (hlact (R := R)) ((TensorProduct.map LinearMap.id (univOmegaMap R H))
      (comul (R := R) (C := H) h)) := by
  apply univ_toTensor_injective; rw [UniversalHopfFODC.toTensor_univDiff]
  induction comul (R := R) (C := H) h using TensorProduct.inductionOn with
  | tmul _ _ => simp [hlact_tmul] | add _ _ hu hv => simp only [map_add, hu, hv]

@[simp] theorem univDiff_twist (h : H) :
    univDiff R H (twist (R := R) h) = twist (R := R) (univDiff R H h) := by
  apply univ_toTensor_injective
  simp only [UniversalHopfFODC.toTensor_univDiff, UniversalHopfFODC.toTensor_twist,
    univ_comul_twist]
  induction comul (R := R) (C := H) h using TensorProduct.inductionOn with
  | tmul _ _ => simp | add _ _ hu hv => simp only [map_add, hu, hv]

theorem univDiff_hmul (g h : H) : univDiff R H (hmul R g h) =
    hsmulLeft R g (univDiff R H h) + hsmulRight R (univDiff R H g) h := by
  apply univ_toTensor_injective
  rw [map_add, UniversalHopfFODC.toTensor_univDiff, UniversalHopfFODC.toTensor_hsmulLeft,
    UniversalHopfFODC.toTensor_hsmulRight, UniversalHopfFODC.toTensor_univDiff,
    UniversalHopfFODC.toTensor_univDiff, comul_hmul]
  have hT (cg ch : H ⊗[R] H) :
      (TensorProduct.map (LinearMap.id (R := R) (M := H)) (barLinearMap R H)) (hmul R cg ch) =
        hmul R ((TensorProduct.rid R H ((TensorProduct.map LinearMap.id
          (counit (R := R))) cg)) ⊗ₜ[R] one (R := R) (A := H))
          ((TensorProduct.map LinearMap.id (barLinearMap R H)) ch) +
        hmul R ((TensorProduct.map LinearMap.id (barLinearMap R H)) cg) ch := by
    induction cg using TensorProduct.inductionOn with
    | tmul g₁ g₂ => induction ch using TensorProduct.inductionOn with
      | tmul h₁ h₂ =>
        have hb : bar R (hmul R g₂ h₂) =
            counit (R := R) g₂ • twist (R := R) (bar R h₂) + hmul R (bar R g₂) h₂ := by
          rw [bar_def, bar_def, bar_def, counit_hmul_apply, sub_hmul, smul_hmul, one_hmul,
            map_sub, map_smul, twist_one, smul_sub, mul_smul]; abel
        simp [hmul_tmul, hb, one_hmul, smul_hmul, TensorProduct.tmul_add,
          TensorProduct.smul_tmul, TensorProduct.tmul_smul]
      | add _ _ u v => simp only [hmul_add, map_add, u, v]; abel
    | add _ _ u v => simp only [add_hmul, map_add, TensorProduct.add_tmul, u, v]; abel
  have hr := DFunLike.congr_fun (MonoidalHomCoalgebra.counit_comul_right (R := R) (C := H)) g
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hr
  simpa [hr] using hT (comul (R := R) g) (comul (R := R) h)

theorem hlact_antipode_univDiff (h : H) : (hlact (R := R)) ((TensorProduct.map
    (antipode (R := R)) (univDiff R H)) (comul (R := R) (C := H) h)) = univOmega R H h := by
  apply univ_toTensor_injective; rw [UniversalHopfFODC.toTensor_univOmega]
  let mulS : H ⊗[R] H →ₗ[R] H :=
    (mul (R := R)).comp (TensorProduct.map (antipode (R := R)) LinearMap.id)
  let G : H ⊗[R] (H ⊗[R] H) →ₗ[R] H ⊗[R] H := (TensorProduct.map mulS
    ((twist (R := R) (M := H)).toLinearMap.comp (barLinearMap R H))).comp
    (TensorProduct.assoc R H H H).symm.toLinearMap
  have hL : UniversalHopfFODC.toTensor R H ((hlact (R := R)) ((TensorProduct.map
      (antipode (R := R)) (univDiff R H)) (comul (R := R) (C := H) h))) = G ((TensorProduct.map
      (twistInv (R := R)).toLinearMap (comul (R := R) (C := H))) (comul (R := R) h)) := by
    induction comul (R := R) (C := H) h using TensorProduct.inductionOn with
    | tmul _ h₂ =>
      simp only [TensorProduct.map_tmul, hlact_tmul, UniversalHopfFODC.toTensor_hsmulLeft,
        UniversalHopfFODC.toTensor_univDiff]
      induction comul (R := R) (C := H) h₂ using TensorProduct.inductionOn with
      | tmul _ _ => simp [G, mulS, hmul_tmul, one_hmul, ← hmul_def]
      | add _ _ u v => simp only [TensorProduct.tmul_add, map_add, hmul_add, u, v]
    | add _ _ u v => simp only [map_add, u, v]
  have hconv (cx : H ⊗[R] H) (y : H) : G ((TensorProduct.assoc R H H H)
      (cx ⊗ₜ[R] twistInv (R := R) y)) = mulS cx ⊗ₜ[R] bar R y := by
    induction cx using TensorProduct.inductionOn with
    | tmul _ _ => simp [G, mulS, ← hmul_def]
    | add _ _ u v => simp only [TensorProduct.add_tmul, map_add, u, v]
  have hR (w : H ⊗[R] H) : G ((TensorProduct.assoc R H H H) ((TensorProduct.map
      (comul (R := R) (C := H)) (twistInv (R := R) (M := H)).toLinearMap) w)) = one (R := R)
      (A := H) ⊗ₜ[R] bar R ((TensorProduct.lid R H) ((TensorProduct.map (counit (R := R))
      LinearMap.id) w)) := by
    induction w using TensorProduct.inductionOn with
    | tmul x y =>
      have hcu := DFunLike.congr_fun (convMul_antipode_id (R := R) (H := H)) x
      simp only [convMul_apply, convOne_apply] at hcu
      simp only [TensorProduct.map_tmul, LinearEquiv.coe_coe, TensorProduct.lid_tmul,
        LinearMap.id_apply]
      rw [hconv (comul (R := R) (C := H) x) y,
        show mulS (comul (R := R) (C := H) x) = counit (R := R) (C := H) x • one (R := R) from hcu]
      simp [TensorProduct.smul_tmul', TensorProduct.tmul_smul]
    | add _ _ u v => simp only [map_add, bar_add, TensorProduct.tmul_add, u, v]
  have hco := hom_coassoc_apply (R := R) h
  have hl := DFunLike.congr_fun (MonoidalHomCoalgebra.counit_comul_left (R := R) (C := H)) h
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hco hl
  rw [hL, hco, hR (comul (R := R) (C := H) h), hl]

theorem univ_span_eq_top : Submodule.span R {ω : UniversalHopfFODC R H | ∃ a b c : H,
    ω = hsmulRight R (hsmulLeft R a (univDiff R H b)) c} = ⊤ := by
  rw [eq_top_iff]; rintro z -
  induction z using UniversalHopfFODC.induction_on with
  | tmul g k =>
    have hgk : UniversalHopfFODC.ofKerTensor R H (g ⊗ₜ[R] k) =
        hsmulLeft R g (univOmega R H (k : H)) := by
      apply univ_toTensor_injective; simp [bar_eq_self_of_counit_eq_zero (LinearMap.mem_ker.mp k.2)]
    rw [hgk, ← hlact_antipode_univDiff (R := R) (k : H)]
    induction comul (R := R) (C := H) (k : H) using TensorProduct.inductionOn with
    | tmul k₁ _ =>
      simp only [TensorProduct.map_tmul, hlact_tmul]
      rw [hsmulLeft_hsmulLeft (R := R) (A := H) (M := UniversalHopfFODC R H),
        ← twist_twistInv (R := R) (hmul R (twistInv (R := R) g) (antipode (R := R) k₁)),
        twist_hsmulLeft, ← hsmulRight_one (R := R) (A := H)]
      exact Submodule.subset_span ⟨_, _, _, rfl⟩
    | add _ _ u v => simp only [map_add, hsmulLeft_add]; exact add_mem u v
  | add _ _ u v => exact add_mem u v

instance instHomFODCUniversalHopfFODC : HomFODC R H (UniversalHopfFODC R H) where
  diff := univDiff R H
  diff_hmul := univDiff_hmul
  diff_twist := univDiff_twist
  span_eq_top := univ_span_eq_top

@[simp] theorem diff_universalHopfFODC :
    diff (R := R) (A := H) (Γ := UniversalHopfFODC R H) = univDiff R H := rfl

end UniversalHopfDiffAPI

/-- Auxiliary left Hom-coaction map `Ω¹(H) →ₗ[R] H ⊗[R] Ω¹(H)`. -/
def UniversalHopfFODC.coactLeftMap (R H : Type*) [CommRing R] [AddCommGroup H] [Module R H]
    [MonoidalHomHopfAlgebra R H] : UniversalHopfFODC R H →ₗ[R] H ⊗[R] UniversalHopfFODC R H :=
  (TensorProduct.map (LinearMap.id (R := R) (M := H))
      (UniversalHopfFODC.ofKerTensor R H).toLinearMap).comp <|
    (TensorProduct.assoc R H H (KerCounit R H)).toLinearMap.comp <|
      (TensorProduct.map ((TensorProduct.map (twist (R := R) (M := H)).toLinearMap
          LinearMap.id).comp (comul (R := R) (C := H)))
        (twistInv (R := R) (M := KerCounit R H)).toLinearMap).comp
        (UniversalHopfFODC.toKerTensor R H).toLinearMap

section UniversalHopfLeftCovariantAPI
variable {R H : Type*} [CommRing R] [AddCommGroup H] [Module R H] [MonoidalHomHopfAlgebra R H]

/-- Left-covariance generator relation for `UniversalHopfFODC.coactLeftMap`. -/
theorem UniversalHopfFODC.coactLeftMap_hsmulLeft_diff (a b : H) :
    UniversalHopfFODC.coactLeftMap R H
        (hsmulLeft R a (diff (R := R) (Γ := UniversalHopfFODC R H) b)) =
      hsmulLeft R (coactLeft (R := R) (C := H) a)
        ((TensorProduct.map LinearMap.id (diff (R := R) (A := H) (Γ := UniversalHopfFODC R H)))
          (coactLeft (R := R) (C := H) b)) := by
  let barProj := (barLinearMap R H).codRestrict (KerCounit R H) bar_mem_kerCounit
  let P : (H ⊗[R] H) ⊗[R] (H ⊗[R] (H ⊗[R] H)) →ₗ[R] H ⊗[R] UniversalHopfFODC R H :=
    (TensorProduct.map (mul (R := R)) ((UniversalHopfFODC.ofKerTensor R H).toLinearMap.comp
      ((TensorProduct.map (mul (R := R)) LinearMap.id).comp
        (TensorProduct.assoc R H H (KerCounit R H)).symm.toLinearMap))).comp <|
      (TensorProduct.tensorTensorTensorComm R H H H (H ⊗[R] KerCounit R H)).toLinearMap.comp <|
        TensorProduct.map (TensorProduct.map LinearMap.id (twistInv (R := R) (M := H)).toLinearMap)
          (TensorProduct.map LinearMap.id (TensorProduct.map LinearMap.id barProj))
  let tw13 : H ⊗[R] (H ⊗[R] H) →ₗ[R] H ⊗[R] (H ⊗[R] H) :=
    TensorProduct.map (twist (R := R) (M := H)).toLinearMap
      (TensorProduct.map LinearMap.id (twist (R := R) (M := H)).toLinearMap)
  have hL : UniversalHopfFODC.coactLeftMap R H (hsmulLeft R a (univDiff R H b)) =
      P (comul (R := R) (C := H) a ⊗ₜ[R] tw13 ((TensorProduct.assoc R H H H).toLinearMap
        ((TensorProduct.map (comul (R := R) (C := H)) (twistInv (R := R)).toLinearMap)
          (comul (R := R) (C := H) b)))) := by
    change UniversalHopfFODC.coactLeftMap R H (hsmulLeft R a (UniversalHopfFODC.ofKerTensor R H
      ((TensorProduct.map LinearMap.id barProj) (comul (R := R) (C := H) b)))) = _
    generalize comul (R := R) (C := H) b = ch
    induction ch using TensorProduct.inductionOn with
    | tmul b₁ b₂ =>
      rw [TensorProduct.map_tmul, LinearMap.id_apply, hlact_univ_eq]
      change UniversalHopfFODC.coactLeftMap R H (UniversalHopfFODC.ofKerTensor R H
        (hmul R (twistInv (R := R) a) b₁ ⊗ₜ[R] twist (R := R) (barProj b₂))) = _
      have hta := DFunLike.congr_fun (comul_twistInv (R := R) (C := H)) a
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hta
      simp only [UniversalHopfFODC.coactLeftMap, LinearMap.comp_apply, LinearEquiv.coe_coe,
        UniversalHopfFODC.toKerTensor_ofKerTensor, TensorProduct.map_tmul, comul_hmul, hta]
      generalize comul (R := R) (C := H) a = ca; generalize comul (R := R) (C := H) b₁ = cb₁
      induction ca using TensorProduct.inductionOn with
      | tmul _ _ => induction cb₁ using TensorProduct.inductionOn with
        | tmul _ _ =>
          simp only [P, tw13, TensorProduct.map_tmul, LinearMap.comp_apply, LinearEquiv.coe_coe,
            LinearMap.id_apply, hmul_tmul, twist_twistInv, TensorProduct.assoc_tmul,
            TensorProduct.assoc_symm_tmul, TensorProduct.tensorTensorTensorComm_tmul, ← hmul_def]
          rw [← hmul_twist, twist_twistInv, twistInv_twist]
        | add _ _ u v =>
          simp only [hmul_add, TensorProduct.add_tmul, TensorProduct.tmul_add, map_add, u, v]
      | add _ _ u v => simp only [add_hmul, map_add, TensorProduct.add_tmul, u, v]
    | add _ _ u v => simp only [map_add, hsmulLeft_add, TensorProduct.tmul_add, u, v]
  have hR : hsmulLeft R (coactLeft (R := R) (C := H) a) ((TensorProduct.map LinearMap.id
      (univDiff R H)) (coactLeft (R := R) (C := H) b)) = P (comul (R := R) (C := H) a ⊗ₜ[R]
      tw13 ((TensorProduct.map (twistInv (R := R) (M := H)).toLinearMap (comul (R := R) (C := H)))
        (comul (R := R) (C := H) b))) := by
    simp only [coactLeft_self]
    generalize comul (R := R) (C := H) a = ca; generalize comul (R := R) (C := H) b = cb
    induction ca using TensorProduct.inductionOn with
    | tmul a₁ a₂ => induction cb using TensorProduct.inductionOn with
      | tmul b₁ b₂ =>
        simp only [TensorProduct.map_tmul, LinearMap.id_apply]
        change hsmulLeft R (a₁ ⊗ₜ[R] a₂) (b₁ ⊗ₜ[R] UniversalHopfFODC.ofKerTensor R H
          (TensorProduct.map LinearMap.id barProj (comul (R := R) (C := H) b₂))) = _
        induction comul (R := R) (C := H) b₂ using TensorProduct.inductionOn with
        | tmul _ y =>
          simp only [P, tw13, TensorProduct.map_tmul, LinearMap.id_apply, hsmulLeft_tmul,
            hsmulLeft_self, hlact_univ_eq, LinearMap.comp_apply, LinearEquiv.coe_coe,
            TensorProduct.tensorTensorTensorComm_tmul, TensorProduct.assoc_symm_tmul,
            twist_twistInv, ← hmul_def, UniversalHopfFODC.leftAct,
            UniversalHopfFODC.toKerTensor_ofKerTensor]
          congr 3; exact Subtype.ext (bar_twist y).symm
        | add _ _ u v => simp only [map_add, TensorProduct.tmul_add, hsmulLeft_add, u, v]
      | add _ _ u v => simp only [map_add, hsmulLeft_add, TensorProduct.tmul_add, u, v]
    | add _ _ u v => simp only [add_hsmulLeft, TensorProduct.add_tmul, map_add, u, v]
  have hco := hom_coassoc_apply (R := R) b
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hco
  simp only [diff_universalHopfFODC, hL, hR, LinearEquiv.coe_coe, hco]

instance instLeftCovariantHopfFODCUniversal :
    LeftCovariantHopfFODC R H (UniversalHopfFODC R H) :=
  LeftCovariantHomFODC.ofMap (UniversalHopfFODC.coactLeftMap R H)
    UniversalHopfFODC.coactLeftMap_hsmulLeft_diff

theorem coactLeft_universalHopfFODC_univOmega (g : H) :
    coactLeft (R := R) (C := H) (univOmega R H g) =
      one (R := R) (A := H) ⊗ₜ[R] univOmega R H (twistInv (R := R) g) := by
  change UniversalHopfFODC.coactLeftMap R H
      (univTmulBar R (one (R := R) (A := H)) (twistInv (R := R) g)) = _
  simp only [UniversalHopfFODC.coactLeftMap, univTmulBar, LinearMap.comp_apply, LinearEquiv.coe_coe,
    UniversalHopfFODC.toKerTensor_ofKerTensor, comul_one_apply, TensorProduct.map_tmul,
    LinearMap.id_apply, twist_one, TensorProduct.assoc_tmul]
  congr 1; apply congrArg (UniversalHopfFODC.ofKerTensor R H); congr 1; exact Subtype.ext (by simp)

theorem coactLeft_universalHopfFODC_univTmulBar (h g : H) :
    coactLeft (R := R) (C := H) (univTmulBar R h g) = hsmulLeft R (comul (R := R) (C := H) h)
      (one (R := R) (A := H) ⊗ₜ[R] univOmega R H (twistInv (R := R) g)) := by
  rw [← hsmulLeft_univOmega, coactLeft_hsmulLeft_apply, coactLeft_universalHopfFODC_univOmega,
    coactLeft_self]

end UniversalHopfLeftCovariantAPI

private def univStrip (R H : Type*) [CommRing R] [AddCommGroup H] [Module R H]
    [MonoidalHomHopfAlgebra R H] : UniversalHopfFODC R H →ₗ[R] H :=
  ((TensorProduct.lid R H).toLinearMap.comp
    (TensorProduct.map (counit (R := R) (C := H)) LinearMap.id)).comp
    (UniversalHopfFODC.toTensor R H)

section UniversalStripAPI
variable {R H : Type*} [CommRing R] [AddCommGroup H] [Module R H] [MonoidalHomHopfAlgebra R H]
private lemma univStrip_univTmulBar (g h : H) :
    univStrip R H (univTmulBar R g h) = counit (R := R) (C := H) g • bar R h := by simp [univStrip]
private lemma univStrip_univOmega (h : H) :
    univStrip R H (univOmega R H h) = bar R (twistInv (R := R) h) := by simp [univStrip]
end UniversalStripAPI

private def univMorphPullback (R H : Type*) [CommRing R] [AddCommGroup H] [Module R H]
    [MonoidalHomHopfAlgebra R H] : H ⊗[R] H →ₗ[R] H ⊗[R] H :=
  ((TensorProduct.map (mul (R := R) (A := H)) (LinearMap.id (R := R) (M := H))).comp
    (assoc R H H H).symm.toLinearMap).comp (TensorProduct.map (LinearMap.id (R := R) (M := H))
      ((TensorProduct.map (antipode (R := R) (H := H))
        (LinearMap.id (R := R) (M := H))).comp (comul (R := R) (C := H))))

section UniversalProperty
variable {R H Γ : Type*} [CommRing R] [AddCommGroup H] [Module R H] [MonoidalHomHopfAlgebra R H]
  [AddCommGroup Γ] [Module R Γ] [HomModule R Γ] [HomFODC R H Γ]

private def univMorphLeftAux : H ⊗[R] H →ₗ[R] Γ := (hlact (R := R) (A := H) (M := Γ)).comp
  (TensorProduct.map (LinearMap.id (R := R) (M := H)) (diff (R := R) (A := H) (Γ := Γ)))

private lemma univMorphPullback_tmul (a b : H) : univMorphPullback R H (a ⊗ₜ[R] b) =
    ((TensorProduct.map (mul (R := R) (A := H)) (LinearMap.id (R := R) (M := H))).comp
      (assoc R H H H).symm.toLinearMap) (a ⊗ₜ[R] ((TensorProduct.map (antipode (R := R))
        (LinearMap.id (R := R) (M := H))) (comul (R := R) (C := H) b))) := rfl

private lemma univMorphPullback_hsmulLeft_comul (g h : H) :
    univMorphPullback R H (hmul R (twistInv (R := R) g ⊗ₜ[R] one (R := R) (A := H))
        (comul (R := R) (C := H) h)) = g ⊗ₜ[R] h := by
  let leftU : H →ₗ[R] H :=
    (mul (R := R)).comp (TensorProduct.mk R H H (twistInv (R := R) (twistInv (R := R) g)))
  let tw2 := (twist (R := R) (M := H)).toLinearMap.comp (twist (R := R)).toLinearMap
  let K : H ⊗[R] (H ⊗[R] H) →ₗ[R] H ⊗[R] H := (TensorProduct.map (mul (R := R)) LinearMap.id).comp
    ((TensorProduct.assoc R H H H).symm.toLinearMap.comp (TensorProduct.map leftU
      (TensorProduct.map ((antipode (R := R) (H := H)).comp (twist (R := R)).toLinearMap) tw2)))
  have hLHS : univMorphPullback R H (hmul R (twistInv (R := R) g ⊗ₜ[R] one (R := R) (A := H))
      (comul (R := R) (C := H) h)) = K ((TensorProduct.map (twistInv (R := R)).toLinearMap
        (comul (R := R) (C := H))) (comul (R := R) (C := H) h)) := by
    induction comul (R := R) (C := H) h using TensorProduct.inductionOn with
    | tmul _ h₂ =>
      simp only [TensorProduct.map_tmul, LinearEquiv.coe_coe, hmul_tmul, one_hmul,
        univMorphPullback_tmul, LinearMap.comp_apply]
      have htw := DFunLike.congr_fun (MonoidalHomCoalgebra.comul_twist (R := R) (C := H)) h₂
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at htw; rw [htw]
      induction comul (R := R) (C := H) h₂ using TensorProduct.inductionOn with
      | tmul _ _ => simp only [K, leftU, tw2, TensorProduct.map_tmul, LinearMap.comp_apply,
          TensorProduct.mk_apply, assoc_symm_tmul, TensorProduct.assoc_symm_tmul, ← twistInv_def,
          LinearEquiv.coe_coe, LinearMap.id_apply, ← hmul_def, hmul_twistInv, antipode_twist_apply]
      | add _ _ u v => simp only [TensorProduct.tmul_add, map_add, u, v]
    | add _ _ u v => simp only [hmul_add, map_add, u, v]
  have hstep (v : H) (cu : H ⊗[R] H) : K ((TensorProduct.assoc R H H H)
      (cu ⊗ₜ[R] twistInv (R := R) v)) = hmul R (twistInv (R := R) g) ((mul (R := R))
        ((TensorProduct.map LinearMap.id (antipode (R := R))) cu)) ⊗ₜ[R] twist (R := R) v := by
    induction cu using TensorProduct.inductionOn with
    | tmul a b =>
      simp only [K, leftU, tw2, TensorProduct.assoc_tmul, LinearMap.comp_apply,
        LinearEquiv.coe_coe, TensorProduct.map_tmul, TensorProduct.mk_apply,
        TensorProduct.assoc_symm_tmul, LinearMap.id_apply, ← hmul_def, twist_twistInv,
        antipode_twist_apply]
      rw [← hom_assoc (twistInv (R := R) (twistInv (R := R) g)) a (antipode (R := R) b),
        twist_twistInv]
    | add _ _ u v => simp only [TensorProduct.add_tmul, map_add, hmul_add, u, v]
  have hR (w : H ⊗[R] H) : K ((TensorProduct.assoc R H H H) ((TensorProduct.map
      (comul (R := R) (C := H)) (twistInv (R := R) (M := H)).toLinearMap) w)) = g ⊗ₜ[R]
      twist (R := R) ((TensorProduct.lid R H) ((TensorProduct.map (counit (R := R)) LinearMap.id)
        w)) := by
    induction w using TensorProduct.inductionOn with
    | tmul u v =>
      have hcu := DFunLike.congr_fun (convMul_id_antipode (R := R) (H := H)) u
      simp only [convMul_apply, convOne_apply] at hcu
      simp only [TensorProduct.map_tmul, LinearEquiv.coe_coe, TensorProduct.lid_tmul,
        LinearMap.id_apply]
      rw [hstep v (comul (R := R) (C := H) u), hcu]; simp [TensorProduct.smul_tmul]
    | add _ _ u v => simp only [map_add, TensorProduct.tmul_add, u, v]
  have hco := hom_coassoc_apply (R := R) h
  have hl := DFunLike.congr_fun (MonoidalHomCoalgebra.counit_comul_left (R := R) (C := H)) h
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hco hl
  rw [hLHS, hco, hR (comul (R := R) (C := H) h), hl, twist_twistInv]

private lemma univMorphLeftAux_pullback_toTensor (g h : H) :
    univMorphLeftAux (R := R) (H := H) (Γ := Γ) (univMorphPullback R H
      (UniversalHopfFODC.toTensor R H
        (hsmulLeft R g (diff (R := R) (Γ := UniversalHopfFODC R H) h)))) =
      hsmulLeft R g (diff (R := R) (Γ := Γ) h) := by
  rw [UniversalHopfFODC.toTensor_hsmulLeft, diff_universalHopfFODC,
    UniversalHopfFODC.toTensor_univDiff]
  have hsplit (w : H ⊗[R] H) : hmul R (twistInv (R := R) g ⊗ₜ[R] one (R := R) (A := H))
      ((TensorProduct.map LinearMap.id (barLinearMap R H)) w) =
      hmul R (twistInv (R := R) g ⊗ₜ[R] one (R := R) (A := H)) w - hmul R (twistInv (R := R) g)
        ((TensorProduct.rid R H) ((TensorProduct.map LinearMap.id (counit (R := R))) w)) ⊗ₜ[R]
          one (R := R) (A := H) := by
    induction w using TensorProduct.inductionOn with
    | tmul _ _ =>
      simp [bar_def, hmul_sub, one_hmul, hmul_one, TensorProduct.tmul_sub, TensorProduct.smul_tmul]
    | add _ _ u v => simp only [map_add, hmul_add, u, v, TensorProduct.add_tmul]; abel
  have hr := DFunLike.congr_fun (MonoidalHomCoalgebra.counit_comul_right (R := R) (C := H)) h
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hr
  rw [hsplit (comul (R := R) (C := H) h), hr, map_sub, map_sub, univMorphPullback_hsmulLeft_comul]
  simp [univMorphLeftAux, univMorphPullback_tmul, comul_one_apply]

end UniversalProperty

/-- The universal morphism `ψ : UniversalHopfFODC R H →ₗ[R] Γ` sending `g · dh ↦ g · d_Γ h`
for any `(H, α)`-Hom-FODC `Γ`. -/
def universalHopfFODCMorphism (R H Γ : Type*) [CommRing R] [AddCommGroup H] [Module R H]
    [MonoidalHomHopfAlgebra R H] [AddCommGroup Γ] [Module R Γ] [HomModule R Γ] [HomFODC R H Γ] :
    UniversalHopfFODC R H →ₗ[R] Γ :=
  ((univMorphLeftAux (R := R) (H := H) (Γ := Γ)).comp (univMorphPullback R H)).comp
    (UniversalHopfFODC.toTensor R H)

section UniversalPropertyAPI
variable {R H Γ : Type*} [CommRing R] [AddCommGroup H] [Module R H] [MonoidalHomHopfAlgebra R H]
  [AddCommGroup Γ] [Module R Γ] [HomModule R Γ] [HomFODC R H Γ]

theorem universalHopfFODCMorphism_hsmulLeft_diff (g h : H) :
    universalHopfFODCMorphism R H Γ
        (hsmulLeft R g (diff (R := R) (Γ := UniversalHopfFODC R H) h)) =
      hsmulLeft R g (diff (R := R) (Γ := Γ) h) := univMorphLeftAux_pullback_toTensor g h

theorem universalHopfFODCMorphism_diff (h : H) :
    universalHopfFODCMorphism R H Γ (diff (R := R) (Γ := UniversalHopfFODC R H) h) =
      diff (R := R) (Γ := Γ) h := by
  have h1 := universalHopfFODCMorphism_hsmulLeft_diff (R := R) (H := H) (Γ := Γ)
    (one (R := R) (A := H)) (twistInv (R := R) h)
  simp only [diff_twistInv_apply, one_hsmulLeft_twistInv] at h1; exact h1

@[simp] theorem universalHopfFODCMorphism_univOmega (h : H) :
    universalHopfFODCMorphism R H Γ (univOmega R H h) = (hlact (R := R) (A := H) (M := Γ))
      ((TensorProduct.map (antipode (R := R)) (diff (R := R) (Γ := Γ))) (comul (R := R) h)) := by
  rw [← hlact_antipode_univDiff (R := R) h]
  induction comul (R := R) (C := H) h using TensorProduct.inductionOn with
  | tmul _ _ => simp only [TensorProduct.map_tmul, hlact_tmul, ← diff_universalHopfFODC,
      universalHopfFODCMorphism_hsmulLeft_diff]
  | add _ _ u v => simp only [map_add, u, v]

theorem universalHopfFODCMorphism_unique (f : UniversalHopfFODC R H →ₗ[R] Γ)
    (hf : ∀ g h : H, f (hsmulLeft R g (diff (R := R) (Γ := UniversalHopfFODC R H) h)) =
      hsmulLeft R g (diff (R := R) (Γ := Γ) h)) : f = universalHopfFODCMorphism R H Γ :=
  HomFODC.linearMap_ext (A := H) fun g h ↦ by rw [hf, universalHopfFODCMorphism_hsmulLeft_diff]

theorem isHomMap_universalHopfFODCMorphism : IsHomMap (universalHopfFODCMorphism R H Γ) :=
  (isHomMap_def _).mpr <| HomFODC.linearMap_ext (A := H) fun _ _ ↦ by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [← twist_hsmulLeft, ← diff_twist_apply, universalHopfFODCMorphism_hsmulLeft_diff,
      universalHopfFODCMorphism_hsmulLeft_diff, diff_twist_apply, twist_hsmulLeft]

theorem isHomBilinear_universalHopfFODCMorphism :
    IsHomBilinear R H H (universalHopfFODCMorphism R H Γ) :=
  (isHomBilinear_iff _).mpr ⟨isHomMap_universalHopfFODCMorphism,
    fun a x ↦ HomFODC.induction_on (R := R) (A := H) (Γ := UniversalHopfFODC R H)
      (p := fun x ↦ universalHopfFODCMorphism R H Γ (hsmulLeft R a x) =
        hsmulLeft R a (universalHopfFODCMorphism R H Γ x)) x (by simp)
      (fun _ _ ↦ by rw [hsmulLeft_hsmulLeft, ← diff_twist_apply,
        universalHopfFODCMorphism_hsmulLeft_diff, universalHopfFODCMorphism_hsmulLeft_diff,
        diff_twist_apply, ← hsmulLeft_hsmulLeft]) fun _ _ u v ↦ by
          simp only [hsmulLeft_add, map_add, u, v],
    fun x b ↦ HomFODC.induction_on (R := R) (A := H) (Γ := UniversalHopfFODC R H)
      (p := fun x ↦ universalHopfFODCMorphism R H Γ (hsmulRight R x b) =
        hsmulRight R (universalHopfFODCMorphism R H Γ x) b) x (by simp)
      (fun _ _ ↦ by rw [hsmulRight_hsmulLeft_diff, map_sub,
        universalHopfFODCMorphism_hsmulLeft_diff, universalHopfFODCMorphism_hsmulLeft_diff,
        universalHopfFODCMorphism_hsmulLeft_diff, ← hsmulRight_hsmulLeft_diff]) fun _ _ u v ↦ by
          simp only [add_hsmulRight, map_add, u, v]⟩

theorem universalHopfFODCMorphism_surjective :
    Function.Surjective (universalHopfFODCMorphism R H Γ) := fun y ↦
  HomFODC.induction_on (R := R) (A := H) (Γ := Γ)
    (p := fun y ↦ ∃ x, universalHopfFODCMorphism R H Γ x = y) y ⟨0, map_zero _⟩
    (fun g h ↦ ⟨hsmulLeft R g (diff (R := R) (Γ := UniversalHopfFODC R H) h),
      universalHopfFODCMorphism_hsmulLeft_diff g h⟩)
    fun _ _ ⟨x₁, h₁⟩ ⟨x₂, h₂⟩ ↦ ⟨x₁ + x₂, by rw [map_add, h₁, h₂]⟩

theorem isHomSubbimodule_ker_universalHopfFODCMorphism :
    IsHomSubbimodule R H H (LinearMap.ker (universalHopfFODCMorphism R H Γ)) :=
  isHomSubbimodule_ker isHomBilinear_universalHopfFODCMorphism

end UniversalPropertyAPI

section UniversalPropertyLeftCovariantAPI
variable {R H Γ : Type*} [CommRing R] [AddCommGroup H] [Module R H] [MonoidalHomHopfAlgebra R H]
  [AddCommGroup Γ] [Module R Γ] [LeftCovariantHopfFODC R H Γ]

theorem isHomLeftColinear_universalHopfFODCMorphism :
    IsHomLeftColinear R H (universalHopfFODCMorphism R H Γ) :=
  (isHomLeftColinear_iff _).mpr ⟨isHomMap_universalHopfFODCMorphism,
    HomFODC.linearMap_ext (A := H) fun g h ↦ by
      simp only [LinearMap.comp_apply, universalHopfFODCMorphism_hsmulLeft_diff,
        coactLeft_hsmulLeft_diff, coactLeft_self]
      generalize comul (R := R) (C := H) g = cg; generalize comul (R := R) (C := H) h = ch
      induction cg using TensorProduct.inductionOn with
      | tmul _ _ => induction ch using TensorProduct.inductionOn with
        | tmul _ _ => simp [hsmulLeft_tmul, universalHopfFODCMorphism_hsmulLeft_diff,
          -diff_universalHopfFODC]
        | add _ _ u v => simp only [map_add, hsmulLeft_add, u, v]
      | add _ _ u v => simp only [add_hsmulLeft, map_add, u, v]⟩

end UniversalPropertyLeftCovariantAPI

/-- Quotient `(H, H)`-Hom-bimodule isomorphism `Ω¹(H) ⧸ ker ψ ≃ₗ[R] Γ` establishing the
universal property of `UniversalHopfFODC R H`. -/
noncomputable def universalHopfFODCQuotEquiv (R H Γ : Type*) [CommRing R] [AddCommGroup H]
    [Module R H] [MonoidalHomHopfAlgebra R H] [AddCommGroup Γ] [Module R Γ] [HomModule R Γ]
    [HomFODC R H Γ] :
    (UniversalHopfFODC R H ⧸ LinearMap.ker (universalHopfFODCMorphism R H Γ)) ≃ₗ[R] Γ :=
  (universalHopfFODCMorphism R H Γ).quotKerEquivOfSurjective universalHopfFODCMorphism_surjective

section UniversalPropertyQuotAPI
variable {R H Γ : Type*} [CommRing R] [AddCommGroup H] [Module R H] [MonoidalHomHopfAlgebra R H]
  [AddCommGroup Γ] [Module R Γ] [HomModule R Γ] [HomFODC R H Γ]

@[simp] theorem universalHopfFODCQuotEquiv_mk (x : UniversalHopfFODC R H) :
    universalHopfFODCQuotEquiv R H Γ (Submodule.Quotient.mk x) =
      universalHopfFODCMorphism R H Γ x :=
  (universalHopfFODCMorphism R H Γ).quotKerEquivOfSurjective_apply_mk
    universalHopfFODCMorphism_surjective x

theorem isHomBilinear_universalHopfFODCQuotEquiv :
    let := isHomSubbimodule_ker_universalHopfFODCMorphism (R := R) (H := H) (Γ := Γ)
    IsHomBilinear R H H (universalHopfFODCQuotEquiv R H Γ).toLinearMap := by
  have := isHomSubbimodule_ker_universalHopfFODCMorphism (R := R) (H := H) (Γ := Γ)
  have hbil := isHomBilinear_universalHopfFODCMorphism (R := R) (H := H) (Γ := Γ)
  refine (isHomBilinear_iff _).mpr ⟨(isHomMap_iff _).mpr
    (fun q ↦ Submodule.Quotient.induction_on _ q fun x ↦ by
      simpa [universalHopfFODCQuotEquiv_mk] using hbil.isHomMap.map_twist x),
    fun a q ↦ Submodule.Quotient.induction_on _ q fun x ↦ by
      simpa [universalHopfFODCQuotEquiv_mk] using hbil.map_hsmulLeft a x,
    fun q b ↦ Submodule.Quotient.induction_on _ q fun x ↦ by
      simpa [universalHopfFODCQuotEquiv_mk] using hbil.map_hsmulRight x b⟩

theorem universalHopfFODCQuotEquiv_diff (h : H) :
    universalHopfFODCQuotEquiv R H Γ
        (Submodule.Quotient.mk (diff (R := R) (Γ := UniversalHopfFODC R H) h)) =
      diff (R := R) (Γ := Γ) h := universalHopfFODCMorphism_diff h

end UniversalPropertyQuotAPI

/-! ### 4. Ideal Hom-subbimodules and quotient left-covariant Hom-FODCs -/

/-- The `(H, H)`-Hom-subbimodule `N = H · ω(ℛ) ⊆ Ω¹(H)` generated by a submodule `ℛ ⊆ H`. -/
def idealSubbimodule (R H : Type*) [CommRing R] [AddCommGroup H] [Module R H]
    [MonoidalHomHopfAlgebra R H] (ℛ : Submodule R H) : Submodule R (UniversalHopfFODC R H) :=
  Submodule.span R {x | ∃ h r : H, r ∈ ℛ ∧ x = hsmulLeft R h (univOmega R H r)}

section IdealSubbimoduleAPI
variable {R H : Type*} [CommRing R] [AddCommGroup H] [Module R H] [MonoidalHomHopfAlgebra R H]

private lemma idealSubbimodule_map_mem {M : Type*} [AddCommGroup M] [Module R M]
    (f : UniversalHopfFODC R H →ₗ[R] M) (S : Submodule R M) {ℛ : Submodule R H}
    {x : UniversalHopfFODC R H} (hx : x ∈ idealSubbimodule R H ℛ)
    (hgen : ∀ h r : H, r ∈ ℛ → f (hsmulLeft R h (univOmega R H r)) ∈ S) : f x ∈ S :=
  Submodule.span_induction (fun _ ⟨h, r, hr, he⟩ ↦ he ▸ hgen h r hr) (by simp)
    (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact add_mem ha hb)
    (fun c _ _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ c ha) hx

/-- Generators `h · ω(r)` with `r ∈ ℛ` lie in `idealSubbimodule R H ℛ`. -/
theorem subset_idealSubbimodule {ℛ : Submodule R H} {h r : H} (hr : r ∈ ℛ) :
    hsmulLeft R h (univOmega R H r) ∈ idealSubbimodule R H ℛ :=
  Submodule.subset_span ⟨h, r, hr, rfl⟩

/-- Containment criterion for `idealSubbimodule R H ℛ ≤ S`. -/
theorem idealSubbimodule_le_iff {S : Submodule R (UniversalHopfFODC R H)} {ℛ : Submodule R H} :
    idealSubbimodule R H ℛ ≤ S ↔ ∀ h r : H, r ∈ ℛ → hsmulLeft R h (univOmega R H r) ∈ S :=
  ⟨fun hle _ _ hr ↦ hle (subset_idealSubbimodule hr),
    fun hgen _ hx ↦ idealSubbimodule_map_mem LinearMap.id S hx hgen⟩

theorem isHomSubmodule_idealSubbimodule (ℛ : Submodule R H) [IsHomSubmodule R ℛ] :
    IsHomSubmodule R (idealSubbimodule R H ℛ) where
  twist_mem' _ hx := idealSubbimodule_map_mem (twist (R := R)).toLinearMap _ hx fun h r hr ↦ by
    change twist (R := R) _ ∈ _; rw [← twist_hsmulLeft, ← univOmega_twist]
    exact Submodule.subset_span ⟨_, _, twist_mem hr, rfl⟩
  twistInv_mem' _ hx :=
    idealSubbimodule_map_mem (twistInv (R := R)).toLinearMap _ hx fun h r hr ↦ by
      change twistInv (R := R) _ ∈ _; rw [← twistInv_hsmulLeft, ← univOmega_twistInv]
      exact Submodule.subset_span ⟨_, _, twistInv_mem hr, rfl⟩

theorem isHomSubbimodule_idealSubbimodule (ℛ : Submodule R H) (hℛ : ℛ ≤ KerCounit R H)
    [IsRightHomIdeal R ℛ] : IsHomSubbimodule R H H (idealSubbimodule R H ℛ) where
  toIsHomSubmodule := isHomSubmodule_idealSubbimodule ℛ
  hsmulLeft_mem' a _ hx := by
    rw [hsmulLeft_def]
    exact idealSubbimodule_map_mem ((hlact (R := R)).comp (TensorProduct.mk R H _ a)) _ hx
      fun h r hr ↦ by
        simp only [LinearMap.comp_apply, TensorProduct.mk_apply, ← hsmulLeft_def,
          hsmulLeft_hsmulLeft_univOmega]
        exact Submodule.subset_span ⟨_, _, twist_mem hr, rfl⟩
  hsmulRight_mem' _ hx b := by
    rw [hsmulRight_def]
    exact idealSubbimodule_map_mem ((hract (R := R)).comp ((TensorProduct.mk R _ H).flip b)) _ hx
      fun h r hr ↦ by
        simp only [LinearMap.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply,
          ← hsmulRight_def, hsmulRight_hsmulLeft_univOmega,
          bar_eq_self_of_counit_eq_zero (LinearMap.mem_ker.mp (hℛ hr))]
        induction comul (R := R) (C := H) b using TensorProduct.inductionOn with
        | tmul b₁ b₂ =>
          simp only [TensorProduct.map_tmul, LinearMap.comp_apply, TensorProduct.mk_apply,
            univOmegaMap_apply, hlact_tmul]
          exact Submodule.subset_span ⟨hmul R h b₁, hmul R r b₂, hmul_mem_right hr b₂, rfl⟩
        | add _ _ u v => simp only [map_add]; exact add_mem u v

theorem isHomLeftSubcomodule_idealSubbimodule (ℛ : Submodule R H) [IsHomSubmodule R ℛ] :
    IsHomLeftSubcomodule R H (idealSubbimodule R H ℛ) :=
  have := isHomSubmodule_idealSubbimodule (R := R) (H := H) ℛ
  isHomLeftSubcomodule_of_coactLeft_mem_range _ fun _ hx ↦
    idealSubbimodule_map_mem (coactLeft (R := R) (C := H)) _ hx fun h r hr ↦ by
      rw [coactLeft_hsmulLeft_apply, coactLeft_universalHopfFODC_univOmega, coactLeft_self]
      induction comul (R := R) (C := H) h using TensorProduct.inductionOn with
      | tmul h₁ h₂ =>
        simp only [hsmulLeft_tmul, hsmulLeft_self]
        exact ⟨hmul R h₁ (one (R := R) (A := H)) ⊗ₜ[R] ⟨hsmulLeft R h₂ (univOmega R H
          (twistInv (R := R) r)), Submodule.subset_span ⟨_, _, twistInv_mem hr, rfl⟩⟩, rfl⟩
      | add _ _ u v => simp only [add_hsmulLeft]; exact add_mem u v

private lemma univStrip_mem_of_mem_idealSubbimodule (ℛ : Submodule R H) (hℛ : ℛ ≤ KerCounit R H)
    {x : UniversalHopfFODC R H} (hx : x ∈ idealSubbimodule R H ℛ) : univStrip R H x ∈ ℛ :=
  idealSubbimodule_map_mem (univStrip R H) ℛ hx fun _ r hr ↦ by
    rw [hsmulLeft_univOmega, univStrip_univTmulBar,
      bar_eq_self_of_counit_eq_zero (LinearMap.mem_ker.mp (hℛ hr))]
    exact Submodule.smul_mem ℛ _ hr

end IdealSubbimoduleAPI

/-- The quotient left-covariant Hom-FODC `Ω¹(H) ⧸ (H · ω(ℛ))` associated to a right Hom-ideal
`ℛ ≤ ker ε`. -/
def QuotientHopfFODC (R H : Type*) [CommRing R] [AddCommGroup H] [Module R H]
    [MonoidalHomHopfAlgebra R H] (ℛ : Submodule R H) (_hℛ : ℛ ≤ KerCounit R H)
    [_hIdeal : IsRightHomIdeal R ℛ] : Type _ :=
  UniversalHopfFODC R H ⧸ idealSubbimodule R H ℛ

section QuotientHopfFODCInsts
variable {R H : Type*} [CommRing R] [AddCommGroup H] [Module R H] [MonoidalHomHopfAlgebra R H]
  (ℛ : Submodule R H) (hℛ : ℛ ≤ KerCounit R H) [IsRightHomIdeal R ℛ]

instance instAddCommGroupQuotientHopfFODC : AddCommGroup (QuotientHopfFODC R H ℛ hℛ) :=
  inferInstanceAs (AddCommGroup (UniversalHopfFODC R H ⧸ idealSubbimodule R H ℛ))
instance instModuleQuotientHopfFODC : Module R (QuotientHopfFODC R H ℛ hℛ) :=
  inferInstanceAs (Module R (UniversalHopfFODC R H ⧸ idealSubbimodule R H ℛ))
instance instHomModuleQuotientHopfFODC : HomModule R (QuotientHopfFODC R H ℛ hℛ) :=
  have := isHomSubmodule_idealSubbimodule (R := R) (H := H) ℛ
  inferInstanceAs (HomModule R (UniversalHopfFODC R H ⧸ idealSubbimodule R H ℛ))
instance instHomBimoduleQuotientHopfFODC : HomBimodule R H H (QuotientHopfFODC R H ℛ hℛ) :=
  have := isHomSubbimodule_idealSubbimodule (R := R) (H := H) ℛ hℛ
  inferInstanceAs (HomBimodule R H H (UniversalHopfFODC R H ⧸ idealSubbimodule R H ℛ))
instance instHomLeftComoduleQuotientHopfFODC : HomLeftComodule R H (QuotientHopfFODC R H ℛ hℛ) :=
  have := isHomLeftSubcomodule_idealSubbimodule (R := R) (H := H) ℛ
  inferInstanceAs (HomLeftComodule R H (UniversalHopfFODC R H ⧸ idealSubbimodule R H ℛ))

end QuotientHopfFODCInsts

/-- The canonical quotient projection `Ω¹(H) →ₗ[R] QuotientHopfFODC R H ℛ hℛ`. -/
def QuotientHopfFODC.mkQ (R H : Type*) [CommRing R] [AddCommGroup H] [Module R H]
    [MonoidalHomHopfAlgebra R H] (ℛ : Submodule R H) (hℛ : ℛ ≤ KerCounit R H)
    [IsRightHomIdeal R ℛ] : UniversalHopfFODC R H →ₗ[R] QuotientHopfFODC R H ℛ hℛ :=
  (idealSubbimodule R H ℛ).mkQ

/-- Quotient class `QuotientHopfFODC.mk R H ℛ hℛ x` of `x : Ω¹(H)`. -/
def QuotientHopfFODC.mk (R H : Type*) [CommRing R] [AddCommGroup H] [Module R H]
    [MonoidalHomHopfAlgebra R H] (ℛ : Submodule R H) (hℛ : ℛ ≤ KerCounit R H)
    [IsRightHomIdeal R ℛ] (x : UniversalHopfFODC R H) : QuotientHopfFODC R H ℛ hℛ :=
  QuotientHopfFODC.mkQ R H ℛ hℛ x

section QuotientHopfFODCAPI
variable {R H : Type*} [CommRing R] [AddCommGroup H] [Module R H] [MonoidalHomHopfAlgebra R H]
  (ℛ : Submodule R H) (hℛ : ℛ ≤ KerCounit R H) [IsRightHomIdeal R ℛ]

@[simp] theorem QuotientHopfFODC.mkQ_apply (x : UniversalHopfFODC R H) :
    QuotientHopfFODC.mkQ R H ℛ hℛ x = QuotientHopfFODC.mk R H ℛ hℛ x := by rfl
theorem QuotientHopfFODC.mk_surjective : Function.Surjective (QuotientHopfFODC.mk R H ℛ hℛ) :=
  Submodule.Quotient.mk_surjective _
/-- Induction principle on `QuotientHopfFODC R H ℛ hℛ` via `QuotientHopfFODC.mk`. -/
@[elab_as_elim] theorem QuotientHopfFODC.induction_on {motive : QuotientHopfFODC R H ℛ hℛ → Prop}
    (q : QuotientHopfFODC R H ℛ hℛ) (mk : ∀ x, motive (QuotientHopfFODC.mk R H ℛ hℛ x)) :
    motive q := Submodule.Quotient.induction_on (p := idealSubbimodule R H ℛ) q mk
@[simp] theorem QuotientHopfFODC.mk_eq_zero (x : UniversalHopfFODC R H) :
    QuotientHopfFODC.mk R H ℛ hℛ x = 0 ↔ x ∈ idealSubbimodule R H ℛ :=
  Submodule.Quotient.mk_eq_zero _
/-- Universal descent of an `R`-linear map `UniversalHopfFODC R H →ₗ[R] M` vanishing on
`idealSubbimodule R H ℛ` to `QuotientHopfFODC R H ℛ hℛ`. -/
def QuotientHopfFODC.liftQ {M : Type*} [AddCommGroup M] [Module R M]
    (f : UniversalHopfFODC R H →ₗ[R] M) (hf : idealSubbimodule R H ℛ ≤ LinearMap.ker f) :
    QuotientHopfFODC R H ℛ hℛ →ₗ[R] M :=
  (idealSubbimodule R H ℛ).liftQ f hf
@[simp] theorem QuotientHopfFODC.liftQ_mk {M : Type*} [AddCommGroup M] [Module R M]
    (f : UniversalHopfFODC R H →ₗ[R] M) (hf : idealSubbimodule R H ℛ ≤ LinearMap.ker f)
    (x : UniversalHopfFODC R H) :
    QuotientHopfFODC.liftQ ℛ hℛ f hf (QuotientHopfFODC.mk R H ℛ hℛ x) = f x := by rfl
/-- Linear equivalence `QuotientHopfFODC R H ℛ hℛ ≃ₗ[R] M` induced by a surjection
`f : UniversalHopfFODC R H →ₗ[R] M` with `ker f = idealSubbimodule R H ℛ`. -/
noncomputable def QuotientHopfFODC.quotEquivOfEqKer {M : Type*} [AddCommGroup M] [Module R M]
    (f : UniversalHopfFODC R H →ₗ[R] M) (hf : Function.Surjective f)
    (hker : LinearMap.ker f = idealSubbimodule R H ℛ) :
    QuotientHopfFODC R H ℛ hℛ ≃ₗ[R] M :=
  (Submodule.quotEquivOfEq _ _ hker.symm).trans (f.quotKerEquivOfSurjective hf)
@[simp] theorem QuotientHopfFODC.quotEquivOfEqKer_mk {M : Type*} [AddCommGroup M] [Module R M]
    (f : UniversalHopfFODC R H →ₗ[R] M) (hf : Function.Surjective f)
    (hker : LinearMap.ker f = idealSubbimodule R H ℛ) (x : UniversalHopfFODC R H) :
    QuotientHopfFODC.quotEquivOfEqKer ℛ hℛ f hf hker (QuotientHopfFODC.mk R H ℛ hℛ x) = f x := by
  change (f.quotKerEquivOfSurjective hf)
    (Submodule.quotEquivOfEq (idealSubbimodule R H ℛ) (LinearMap.ker f) hker.symm
      (Submodule.Quotient.mk x)) = f x
  rw [Submodule.quotEquivOfEq_mk, f.quotKerEquivOfSurjective_apply_mk hf x]
@[simp] theorem QuotientHopfFODC.twist_mk (x : UniversalHopfFODC R H) : twist (R := R)
    (QuotientHopfFODC.mk R H ℛ hℛ x) = QuotientHopfFODC.mk R H ℛ hℛ (twist (R := R) x) := by rfl
@[simp] theorem QuotientHopfFODC.twistInv_mk (x : UniversalHopfFODC R H) : twistInv (R := R)
    (QuotientHopfFODC.mk R H ℛ hℛ x) = QuotientHopfFODC.mk R H ℛ hℛ (twistInv (R := R) x) := by
  rfl
@[simp] theorem QuotientHopfFODC.hsmulLeft_mk (a : H) (x : UniversalHopfFODC R H) : hsmulLeft R a
    (QuotientHopfFODC.mk R H ℛ hℛ x) = QuotientHopfFODC.mk R H ℛ hℛ (hsmulLeft R a x) :=
  have := (isHomSubbimodule_idealSubbimodule (R := R) (H := H) ℛ hℛ).toIsHomLeftSubmodule
  MonoidalHom.hsmulLeft_mk (idealSubbimodule R H ℛ) a x
@[simp] theorem QuotientHopfFODC.hsmulRight_mk (x : UniversalHopfFODC R H) (b : H) : hsmulRight R
    (QuotientHopfFODC.mk R H ℛ hℛ x) b = QuotientHopfFODC.mk R H ℛ hℛ (hsmulRight R x b) :=
  have := (isHomSubbimodule_idealSubbimodule (R := R) (H := H) ℛ hℛ).toIsHomRightSubmodule
  MonoidalHom.hsmulRight_mk (idealSubbimodule R H ℛ) x b
@[simp] theorem QuotientHopfFODC.coactLeft_mk (x : UniversalHopfFODC R H) :
    coactLeft (R := R) (C := H) (QuotientHopfFODC.mk R H ℛ hℛ x) =
      TensorProduct.map LinearMap.id (QuotientHopfFODC.mkQ R H ℛ hℛ)
        (coactLeft (R := R) (C := H) x) := by rfl
theorem QuotientHopfFODC.isHomBilinear_mkQ : IsHomBilinear R H H (QuotientHopfFODC.mkQ R H ℛ hℛ) :=
  have := isHomSubbimodule_idealSubbimodule (R := R) (H := H) ℛ hℛ
  MonoidalHom.isHomBilinear_mkQ (idealSubbimodule R H ℛ)
theorem QuotientHopfFODC.isHomLeftColinear_mkQ :
    IsHomLeftColinear R H (QuotientHopfFODC.mkQ R H ℛ hℛ) :=
  have := isHomLeftSubcomodule_idealSubbimodule (R := R) (H := H) ℛ
  MonoidalHom.isHomLeftColinear_mkQ (idealSubbimodule R H ℛ)

instance instHomFODCQuotientHopfFODC : HomFODC R H (QuotientHopfFODC R H ℛ hℛ) where
  diff := (QuotientHopfFODC.mkQ R H ℛ hℛ).comp (diff (R := R) (Γ := UniversalHopfFODC R H))
  diff_hmul a b := by
    simp only [LinearMap.comp_apply, diff_hmul_apply, map_add, QuotientHopfFODC.mkQ_apply,
      QuotientHopfFODC.hsmulLeft_mk, QuotientHopfFODC.hsmulRight_mk]
  diff_twist a := by simp only [LinearMap.comp_apply, diff_twist_apply, QuotientHopfFODC.mkQ_apply,
    QuotientHopfFODC.twist_mk]
  span_eq_top := by
    have htop : Submodule.map (QuotientHopfFODC.mkQ R H ℛ hℛ) ⊤ = ⊤ :=
      (Submodule.map_top (QuotientHopfFODC.mkQ R H ℛ hℛ)).trans
        (LinearMap.range_eq_top.mpr (QuotientHopfFODC.mk_surjective ℛ hℛ))
    rw [← HomFODC.span_eq_top (R := R) (A := H) (Γ := UniversalHopfFODC R H),
      Submodule.map_span] at htop
    refine eq_top_iff.mpr (htop ▸ Submodule.span_le.mpr ?_)
    rintro _ ⟨_, ⟨a, b, c, rfl⟩, rfl⟩
    exact Submodule.subset_span ⟨a, b, c, by simp⟩

@[simp] theorem QuotientHopfFODC.diff_apply (h : H) :
    diff (R := R) (Γ := QuotientHopfFODC R H ℛ hℛ) h =
      QuotientHopfFODC.mk R H ℛ hℛ (diff (R := R) (Γ := UniversalHopfFODC R H) h) := by rfl

instance instLeftCovariantHopfFODCQuotient :
    LeftCovariantHopfFODC R H (QuotientHopfFODC R H ℛ hℛ) where
  toHomLeftComodule := instHomLeftComoduleQuotientHopfFODC ℛ hℛ
  toHomFODC := instHomFODCQuotientHopfFODC ℛ hℛ
  coactLeft_bimul a b q := by
    induction q using QuotientHopfFODC.induction_on with | _ x =>
    have hmap := congrArg (TensorProduct.map (LinearMap.id (R := R) (M := H))
      (QuotientHopfFODC.mkQ R H ℛ hℛ)) (LeftCovariantHomFODC.coactLeft_bimul a b x)
    simp only [QuotientHopfFODC.hsmulLeft_mk, QuotientHopfFODC.hsmulRight_mk,
      QuotientHopfFODC.coactLeft_mk, hmap, coactLeft_self]
    generalize comul (R := R) (C := H) (twist (R := R) a) = ca
    generalize comul (R := R) (C := H) b = cb; generalize coactLeft (R := R) (C := H) x = cx
    induction ca using TensorProduct.inductionOn with
    | tmul _ _ => induction cb using TensorProduct.inductionOn with
      | tmul _ _ => induction cx using TensorProduct.inductionOn with
        | tmul _ _ => simp [hsmulLeft_tmul, hsmulRight_tmul]
        | add _ _ u v => simp only [add_hsmulRight, hsmulLeft_add, map_add, u, v]
      | add _ _ u v => simp only [hsmulRight_add, hsmulLeft_add, map_add, u, v]
    | add _ _ u v => simp only [add_hsmulLeft, map_add, u, v]
  coactLeft_diff a := by
    rw [QuotientHopfFODC.diff_apply, QuotientHopfFODC.coactLeft_mk, coactLeft_diff_apply]
    induction coactLeft (R := R) (C := H) a using TensorProduct.inductionOn with
    | tmul _ _ => rfl | add _ _ u v => simp only [map_add, u, v]

end QuotientHopfFODCAPI

end Papers.arxiv_1905_10639
