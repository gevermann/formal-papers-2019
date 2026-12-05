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

public import PaperLib.Algebra.MonoidalHomHopf.CovariantBimodule
public import Papers.arxiv_1905_10639.LeftCovariantHopfFODC
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Maurer–Cartan Form and Correspondence with Right Hom-Ideals

Remaining Section 4.1 content ("Left-Covariant Hom-FODC and Their Right Hom-ideals") of Serkan
Karaçuha, *Covariant Differential Calculus Over Monoidal Hom-Hopf Algebras* (`arXiv:1905.10639v1`),
over any commutative ring `R`:

1. **Left-covariant Hom-bimodule bridge and coinvariant projection**:
   `leftCovariantBimoduleOfHopfFODC`, `projLeftHopf`, `projLeftValHopf`, and the induced right
   `H`-Hom-module structure on `leftCoinvariants R H Γ`.
2. **Maurer–Cartan map `omega`** (`ω_Γ = P_L ∘ d`, eqs. (4.5)–(4.9)): Hom-linearity
   `isHomMap_omega`, formulas `omegaVal_eq_hlact_antipode_diff` and `diff_eq_hlact_omega`,
   coinvariant surjectivity `range_omega_eq_top`, left and (under bijective antipode) right spanning
   theorems `span_hsmulLeft_omegaVal_eq_top` and `span_omegaVal_hsmulRight_eq_top`, action
   identities `omega_hsmulRight`, `hsmulLeft_hsmulLeft_omegaVal`, `hsmulRight_hsmulLeft_omegaVal`,
   and the identification `omegaVal_universalHopfFODC` with `univOmega`.
3. **Associated right Hom-ideal `associatedRightHomIdeal`** (eq. (4.10)) and **Proposition 4.4**
   (`leftCovariantHopfFODC_rightHomIdeal_correspondence`): the bijection between right Hom-ideals
   contained in `ker counit` and left-covariant `(H, α)`-Hom-FODCs up to Hom-bilinear, left
   Hom-colinear, `diff`-preserving isomorphism (`quotientHopfFODCEquiv`).

## Source correspondence

- `main.tex` (`arXiv:1905.10639v1`), Section 4.1 (lines 393–427,
  483–526):
  - Lines 390–395: `leftCovariantBimoduleOfHopfFODC`, `projLeftValHopf`, `projLeftHopf`,
    `instHomRightModuleLeftCoinvariantsHopf`.
  - Lines 396–410 (eqs. (4.5)–(4.6)): `omega`, `omegaVal`, `isHomMap_omega`,
    `omegaVal_eq_hlact_antipode_diff`, `diff_eq_hlact_omega`, `range_omega_eq_top`,
    `span_hsmulLeft_omegaVal_eq_top`, `span_omegaVal_hsmulRight_eq_top` (using the section
    bijective-antipode hypothesis from line 379).
  - Lines 412–426 (eqs. (4.7)–(4.9)): `omega_hsmulRight`, `hsmulLeft_hsmulLeft_omegaVal`,
    `hsmulRight_hsmulLeft_omegaVal`, `omegaVal_universalHopfFODC`.
  - Lines 483–488 (eq. (4.10)): `associatedRightHomIdeal`, `associatedRightHomIdeal_le_kerCounit`,
    `mem_associatedRightHomIdeal_iff`, `isHomSubmodule_associatedRightHomIdeal`.
  - Proposition 4.4 (`\label{one-one-corresp-Hom-ideals}`, lines 490–525):
    `omegaVal_quotientHopfFODC`, `associatedRightHomIdeal_quotientHopfFODC`,
    `isRightHomIdeal_associatedRightHomIdeal`, `ker_universalHopfFODCMorphism_eq_idealSubbimodule`,
    `quotientHopfFODCEquiv`, `isHomBilinear_quotientHopfFODCEquiv`,
    `isHomLeftColinear_quotientHopfFODCEquiv`, `quotientHopfFODCEquiv_diff`,
    `leftCovariantHopfFODC_rightHomIdeal_correspondence`.

## Formalization notes

`span_omegaVal_hsmulRight_eq_top` explicitly carries the section assumption
`Function.Bijective (antipode (R := R) (H := H))` from `main.tex:379`; all remaining results in
lines 393–427 and 483–526 hold over any monoidal Hom-Hopf algebra without antipode bijectivity.
-/

public section

namespace Papers.arxiv_1905_10639

open MonoidalHom
open scoped TensorProduct

/-! ### 1. Left-covariant Hom-bimodule bridge and coinvariant projection -/

/-- Every left-covariant `(H, α)`-Hom-FODC is a left-covariant `(H, H)`-Hom-bimodule. Kept as an
explicit `def` (rather than a global `instance`) to avoid typeclass diamonds with `HomLeftComodule`
and `HomBimodule`. -/
@[expose, instance_reducible] def leftCovariantBimoduleOfHopfFODC (R H Γ : Type*) [CommRing R]
    [AddCommGroup H] [Module R H] [MonoidalHomHopfAlgebra R H] [AddCommGroup Γ] [Module R Γ]
    [LeftCovariantHopfFODC R H Γ] : LeftCovariantBimodule R H Γ where
  toHomLeftComodule := inferInstance
  toHomBimodule := inferInstance
  coactLeft_hsmulLeft h ρ := by rw [coactLeft_hsmulLeft_apply, coactLeft_self]
  coactLeft_hsmulRight ρ h := by rw [coactLeft_hsmulRight_apply, coactLeft_self]

/-- The `Γ`-valued left coinvariant projection `P_L = hlact ∘ (antipode ⊗ id) ∘ coactLeft` on a
left-covariant `(H, α)`-Hom-FODC. -/
@[expose] def projLeftValHopf (R H Γ : Type*) [CommRing R] [AddCommGroup H] [Module R H]
    [MonoidalHomHopfAlgebra R H] [AddCommGroup Γ] [Module R Γ] [LeftCovariantHopfFODC R H Γ] :
    Γ →ₗ[R] Γ :=
  @MonoidalHom.projLeftVal R H Γ _ _ _ _ _ _ (leftCovariantBimoduleOfHopfFODC R H Γ)

/-- The coinvariant-valued projection `P_L : Γ →ₗ[R] leftCoinvariants R H Γ` on a left-covariant
`(H, α)`-Hom-FODC. -/
@[expose] def projLeftHopf (R H Γ : Type*) [CommRing R] [AddCommGroup H] [Module R H]
    [MonoidalHomHopfAlgebra R H] [AddCommGroup Γ] [Module R Γ] [LeftCovariantHopfFODC R H Γ] :
    Γ →ₗ[R] leftCoinvariants R H Γ :=
  @MonoidalHom.projLeft R H Γ _ _ _ _ _ _ (leftCovariantBimoduleOfHopfFODC R H Γ)

section ProjLeftHopfAPI

variable {R H Γ : Type*} [CommRing R] [AddCommGroup H] [Module R H] [MonoidalHomHopfAlgebra R H]
  [AddCommGroup Γ] [Module R Γ] [LeftCovariantHopfFODC R H Γ]

/-- Definitional unfolding of `projLeftValHopf`. -/
theorem projLeftValHopf_def (ρ : Γ) :
    projLeftValHopf R H Γ ρ = (hlact (R := R) (A := H) (M := Γ))
      ((TensorProduct.map (antipode (R := R)) LinearMap.id)
        (coactLeft (R := R) (C := H) ρ)) :=
  @MonoidalHom.projLeftVal_def R H Γ _ _ _ _ _ _ (leftCovariantBimoduleOfHopfFODC R H Γ) ρ

@[simp] theorem coe_projLeftHopf (ρ : Γ) :
    ((projLeftHopf R H Γ ρ : leftCoinvariants R H Γ) : Γ) = projLeftValHopf R H Γ ρ :=
  @MonoidalHom.coe_projLeft R H Γ _ _ _ _ _ _ (leftCovariantBimoduleOfHopfFODC R H Γ) ρ

@[simp] theorem projLeftHopf_coe (u : leftCoinvariants R H Γ) :
    projLeftHopf R H Γ (u : Γ) = u :=
  @MonoidalHom.projLeft_coe R H Γ _ _ _ _ _ _ (leftCovariantBimoduleOfHopfFODC R H Γ) u

theorem isHomMap_projLeftValHopf : IsHomMap (projLeftValHopf R H Γ) :=
  @MonoidalHom.isHomMap_projLeftVal R H Γ _ _ _ _ _ _ (leftCovariantBimoduleOfHopfFODC R H Γ)

theorem isHomMap_projLeftHopf : IsHomMap (projLeftHopf R H Γ) :=
  @MonoidalHom.isHomMap_projLeft R H Γ _ _ _ _ _ _ (leftCovariantBimoduleOfHopfFODC R H Γ)

@[simp] theorem projLeftValHopf_twist (ρ : Γ) :
    projLeftValHopf R H Γ (twist (R := R) ρ) = twist (R := R) (projLeftValHopf R H Γ ρ) :=
  isHomMap_projLeftValHopf.map_twist ρ

@[simp] theorem projLeftValHopf_twistInv (ρ : Γ) :
    projLeftValHopf R H Γ (twistInv (R := R) ρ) = twistInv (R := R) (projLeftValHopf R H Γ ρ) :=
  isHomMap_projLeftValHopf.map_twistInv ρ

@[simp] theorem projLeftHopf_twist (ρ : Γ) :
    projLeftHopf R H Γ (twist (R := R) ρ) = twist (R := R) (projLeftHopf R H Γ ρ) :=
  isHomMap_projLeftHopf.map_twist ρ

@[simp] theorem projLeftHopf_twistInv (ρ : Γ) :
    projLeftHopf R H Γ (twistInv (R := R) ρ) = twistInv (R := R) (projLeftHopf R H Γ ρ) :=
  isHomMap_projLeftHopf.map_twistInv ρ

theorem projLeftValHopf_eq_self {ρ : Γ} (hρ : ρ ∈ leftCoinvariants R H Γ) :
    projLeftValHopf R H Γ ρ = ρ :=
  @MonoidalHom.projLeftVal_eq_self R H Γ _ _ _ _ _ _ (leftCovariantBimoduleOfHopfFODC R H Γ) ρ hρ

@[simp] theorem projLeftValHopf_hsmulLeft (h : H) (ρ : Γ) :
    projLeftValHopf R H Γ (hsmulLeft R h ρ) =
      counit (R := R) (C := H) h • twist (R := R) (projLeftValHopf R H Γ ρ) :=
  @MonoidalHom.projLeftVal_hsmulLeft R H Γ _ _ _ _ _ _ (leftCovariantBimoduleOfHopfFODC R H Γ) h ρ

@[simp] theorem projLeftHopf_hsmulLeft (h : H) (ρ : Γ) :
    projLeftHopf R H Γ (hsmulLeft R h ρ) =
      counit (R := R) (C := H) h • twist (R := R) (projLeftHopf R H Γ ρ) :=
  @MonoidalHom.projLeft_hsmulLeft R H Γ _ _ _ _ _ _ (leftCovariantBimoduleOfHopfFODC R H Γ) h ρ

@[simp] theorem reconstruct_left_hopf (ρ : Γ) :
    (hlact (R := R) (A := H) (M := Γ))
      ((TensorProduct.map LinearMap.id (projLeftValHopf R H Γ))
        (coactLeft (R := R) (C := H) ρ)) = ρ :=
  @MonoidalHom.reconstruct_left R H Γ _ _ _ _ _ _ (leftCovariantBimoduleOfHopfFODC R H Γ) ρ

theorem projLeftValHopf_mem_leftCoinvariants (ρ : Γ) :
    projLeftValHopf R H Γ ρ ∈ leftCoinvariants R H Γ :=
  @MonoidalHom.projLeftVal_mem_leftCoinvariants R H Γ _ _ _ _ _ _
    (leftCovariantBimoduleOfHopfFODC R H Γ) ρ

@[simp] theorem projLeftValHopf_projLeftValHopf_hsmulRight (ρ : Γ) (h : H) :
    projLeftValHopf R H Γ (hsmulRight R (projLeftValHopf R H Γ ρ) h) =
      projLeftValHopf R H Γ (hsmulRight R ρ h) :=
  @MonoidalHom.projLeftVal_projLeftVal_hsmulRight R H Γ _ _ _ _ _ _
    (leftCovariantBimoduleOfHopfFODC R H Γ) ρ h

/-- Induced right `H`-Hom-module structure (`u ◁ h = P_L(u · h)`) on `leftCoinvariants R H Γ`
for a left-covariant `(H, α)`-Hom-FODC. -/
instance instHomRightModuleLeftCoinvariantsHopf :
    HomRightModule R H (leftCoinvariants R H Γ) :=
  @MonoidalHom.instHomRightModuleLeftCoinvariants R H Γ _ _ _ _ _ _
    (leftCovariantBimoduleOfHopfFODC R H Γ)

@[simp] theorem coe_hsmulRight_leftCoinvariantsHopf (u : leftCoinvariants R H Γ) (h : H) :
    ((hsmulRight R u h : leftCoinvariants R H Γ) : Γ) =
      projLeftValHopf R H Γ (hsmulRight R (u : Γ) h) :=
  @MonoidalHom.coe_hsmulRight_leftCoinvariants R H Γ _ _ _ _ _ _
    (leftCovariantBimoduleOfHopfFODC R H Γ) u h

theorem projLeftHopf_hsmulRight (u : leftCoinvariants R H Γ) (h : H) :
    projLeftHopf R H Γ (hsmulRight R (u : Γ) h) = hsmulRight R u h :=
  Subtype.ext ((coe_projLeftHopf _).trans (coe_hsmulRight_leftCoinvariantsHopf u h).symm)

theorem coe_leftCoinvariants_hsmulRight_hopf (u : leftCoinvariants R H Γ) (g : H) :
    hsmulRight R (u : Γ) g = (hlact (R := R) (A := H) (M := Γ))
      ((TensorProduct.map (twist (R := R) (M := H)).toLinearMap
        ((leftCoinvariants R H Γ).subtype.comp ((hract (R := R)).comp
          (TensorProduct.mk R (leftCoinvariants R H Γ) H (twistInv (R := R) u)))))
        (comul (R := R) (C := H) g)) :=
  @MonoidalHom.coe_leftCoinvariants_hsmulRight R H Γ _ _ _ _ _ _
    (leftCovariantBimoduleOfHopfFODC R H Γ) u g

theorem hsmulRight_hsmulLeft_coe_leftCoinvariants_hopf (g' : H)
    (u : leftCoinvariants R H Γ) (g : H) :
    hsmulRight R (hsmulLeft R g' (u : Γ)) g = (hlact (R := R) (A := H) (M := Γ))
      ((TensorProduct.map ((mul (R := R)).comp (TensorProduct.mk R H H g'))
        ((leftCoinvariants R H Γ).subtype.comp ((hract (R := R)).comp
          (TensorProduct.mk R (leftCoinvariants R H Γ) H u))))
        (comul (R := R) (C := H) g)) :=
  @MonoidalHom.hsmulRight_hsmulLeft_coe_leftCoinvariants R H Γ _ _ _ _ _ _
    (leftCovariantBimoduleOfHopfFODC R H Γ) g' u g

end ProjLeftHopfAPI

/-! ### 2. Maurer–Cartan map `omega` and structural identities (eqs. (4.5)–(4.9)) -/

/-- The Maurer–Cartan form map `ω_Γ = P_L ∘ d : H →ₗ[R] leftCoinvariants R H Γ` of a
left-covariant `(H, α)`-Hom-FODC `(Γ, γ)`. -/
def omega (R H Γ : Type*) [CommRing R] [AddCommGroup H] [Module R H] [MonoidalHomHopfAlgebra R H]
    [AddCommGroup Γ] [Module R Γ] [LeftCovariantHopfFODC R H Γ] :
    H →ₗ[R] leftCoinvariants R H Γ :=
  (projLeftHopf R H Γ).comp (diff (R := R) (A := H) (Γ := Γ))

/-- The `Γ`-valued Maurer–Cartan map `ω_Γ : H →ₗ[R] Γ`. -/
def omegaVal (R H Γ : Type*) [CommRing R] [AddCommGroup H] [Module R H]
    [MonoidalHomHopfAlgebra R H] [AddCommGroup Γ] [Module R Γ] [LeftCovariantHopfFODC R H Γ] :
    H →ₗ[R] Γ :=
  (leftCoinvariants R H Γ).subtype.comp (omega R H Γ)

section OmegaAPI

variable {R H Γ : Type*} [CommRing R] [AddCommGroup H] [Module R H] [MonoidalHomHopfAlgebra R H]
  [AddCommGroup Γ] [Module R Γ] [LeftCovariantHopfFODC R H Γ]

theorem omega_def (h : H) :
    omega R H Γ h = projLeftHopf R H Γ (diff (R := R) (Γ := Γ) h) := by rfl

theorem omegaVal_def (h : H) :
    omegaVal R H Γ h = projLeftValHopf R H Γ (diff (R := R) (Γ := Γ) h) := by
  change ((projLeftHopf R H Γ (diff (R := R) (Γ := Γ) h) : leftCoinvariants R H Γ) : Γ) = _
  rw [coe_projLeftHopf]

@[simp] theorem coe_omega (h : H) :
    ((omega R H Γ h : leftCoinvariants R H Γ) : Γ) = omegaVal R H Γ h := by rfl

theorem omegaVal_mem_leftCoinvariants (h : H) : omegaVal R H Γ h ∈ leftCoinvariants R H Γ :=
  (omega R H Γ h).2

@[simp] theorem projLeftHopf_diff (h : H) :
    projLeftHopf R H Γ (diff (R := R) (Γ := Γ) h) = omega R H Γ h := by rfl

@[simp] theorem projLeftValHopf_diff (h : H) :
    projLeftValHopf R H Γ (diff (R := R) (Γ := Γ) h) = omegaVal R H Γ h :=
  (omegaVal_def h).symm

@[simp] theorem omega_one : omega R H Γ (one (R := R) (A := H)) = 0 := by
  simp [omega_def]

@[simp] theorem omegaVal_one : omegaVal R H Γ (one (R := R) (A := H)) = 0 := by
  simp [omegaVal_def]

@[simp] theorem omega_bar (h : H) : omega R H Γ (bar R h) = omega R H Γ h := by
  rw [bar_def, map_sub, map_smul, omega_one, smul_zero, sub_zero]

@[simp] theorem omegaVal_bar (h : H) : omegaVal R H Γ (bar R h) = omegaVal R H Γ h := by
  rw [bar_def, map_sub, map_smul, omegaVal_one, smul_zero, sub_zero]

/-- Hom-linearity `ω ∘ α = γ ∘ ω` of the Maurer–Cartan map (`main.tex:398`). -/
theorem isHomMap_omega : IsHomMap (omega R H Γ) :=
  isHomMap_projLeftHopf.comp isHomMap_diff

/-- Hom-linearity `ω_Γ ∘ α = γ ∘ ω_Γ` of the `Γ`-valued Maurer–Cartan map. -/
theorem isHomMap_omegaVal : IsHomMap (omegaVal R H Γ) :=
  (isHomMap_subtype _).comp isHomMap_omega

@[simp] theorem omega_twist (h : H) :
    omega R H Γ (twist (R := R) h) = twist (R := R) (omega R H Γ h) :=
  isHomMap_omega.map_twist h

@[simp] theorem omega_twistInv (h : H) :
    omega R H Γ (twistInv (R := R) h) = twistInv (R := R) (omega R H Γ h) :=
  isHomMap_omega.map_twistInv h

@[simp] theorem omegaVal_twist (h : H) :
    omegaVal R H Γ (twist (R := R) h) = twist (R := R) (omegaVal R H Γ h) :=
  isHomMap_omegaVal.map_twist h

@[simp] theorem omegaVal_twistInv (h : H) :
    omegaVal R H Γ (twistInv (R := R) h) = twistInv (R := R) (omegaVal R H Γ h) :=
  isHomMap_omegaVal.map_twistInv h

/-- Formula (4.5) (`main.tex:400`): `ω(h) = ∑ S(h₁) · dh₂`. -/
theorem omegaVal_eq_hlact_antipode_diff (h : H) :
    omegaVal R H Γ h = (hlact (R := R) (A := H) (M := Γ))
      ((TensorProduct.map (antipode (R := R)) (diff (R := R) (Γ := Γ)))
        (comul (R := R) (C := H) h)) := by
  rw [omegaVal_def, projLeftValHopf_def, coactLeft_diff_apply, coactLeft_self,
    ← LinearMap.comp_apply (TensorProduct.map _ _), ← TensorProduct.map_comp,
    LinearMap.id_comp, LinearMap.comp_id]

/-- Formula (4.6) (`main.tex:404`): `dh = ∑ h₁ · ω(h₂)`. -/
theorem diff_eq_hlact_omega (h : H) :
    diff (R := R) (Γ := Γ) h = (hlact (R := R) (A := H) (M := Γ))
      ((TensorProduct.map LinearMap.id (omegaVal R H Γ))
        (comul (R := R) (C := H) h)) := by
  have hrec := reconstruct_left_hopf (R := R) (H := H) (diff (R := R) (Γ := Γ) h)
  have hcomp : (projLeftValHopf R H Γ).comp (diff (R := R) (Γ := Γ)) = omegaVal R H Γ :=
    LinearMap.ext fun k ↦ (omegaVal_def k).symm
  rw [coactLeft_diff_apply, coactLeft_self, ← LinearMap.comp_apply (TensorProduct.map _ _),
    ← TensorProduct.map_comp, LinearMap.id_comp, hcomp] at hrec
  exact hrec.symm

/-- Surjectivity onto left coinvariants (`main.tex:406-410`): `ω(H) = ^{coH} Γ`. -/
theorem range_omega_eq_top : LinearMap.range (omega R H Γ) = ⊤ := by
  rw [eq_top_iff]
  rintro u -
  obtain ⟨n, a, b, hab⟩ := HomFODC.exists_fin_sum_eq (R := R) (A := H) (Γ := Γ) (u : Γ)
  refine ⟨∑ i : Fin n, counit (R := R) (C := H) (a i) • twist (R := R) (b i), ?_⟩
  rw [map_sum, ← projLeftHopf_coe (R := R) (H := H) u, hab, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, omega_twist, projLeftHopf_hsmulLeft, projLeftHopf_diff]

/-- Range of `omegaVal` inside `Γ` equals the submodule of left coinvariants
`leftCoinvariants R H Γ`. -/
theorem range_omegaVal_eq_leftCoinvariants :
    LinearMap.range (omegaVal R H Γ) = leftCoinvariants R H Γ := by
  ext x
  refine ⟨?_, fun hx ↦ ?_⟩
  · rintro ⟨h, rfl⟩
    exact omegaVal_mem_leftCoinvariants h
  · obtain ⟨h, hh⟩ := LinearMap.mem_range.mp
      ((range_omega_eq_top (R := R) (H := H) (Γ := Γ)).symm ▸
        Submodule.mem_top : (⟨x, hx⟩ : leftCoinvariants R H Γ) ∈ LinearMap.range (omega R H Γ))
    exact ⟨h, congrArg Subtype.val hh⟩

/-- Left spanning theorem (`main.tex:410`): `Γ = H · ω(H)`. -/
theorem span_hsmulLeft_omegaVal_eq_top :
    Submodule.span R {x : Γ | ∃ g h : H, x = hsmulLeft R g (omegaVal R H Γ h)} = ⊤ := by
  rw [eq_top_iff]
  rintro ρ -
  rw [← reconstruct_left_hopf (R := R) (H := H) ρ]
  induction coactLeft (R := R) (C := H) ρ using TensorProduct.inductionOn with
  | tmul g v =>
    obtain ⟨h, hh⟩ := LinearMap.mem_range.mp
      ((range_omega_eq_top (R := R) (H := H) (Γ := Γ)).symm ▸
        Submodule.mem_top : projLeftHopf R H Γ v ∈ LinearMap.range (omega R H Γ))
    have hval : projLeftValHopf R H Γ v = omegaVal R H Γ h := by
      rw [← coe_projLeftHopf, ← hh, coe_omega]
    simp only [TensorProduct.map_tmul, LinearMap.id_apply, hlact_tmul, hval]
    exact Submodule.subset_span ⟨g, h, rfl⟩
  | add _ _ hx hy => simp only [map_add]; exact add_mem hx hy

section BijectiveAntipodeSpan

private noncomputable def skewAntipode
    (hS : Function.Bijective (antipode (R := R) (H := H))) : H →ₗ[R] H :=
  (LinearEquiv.ofBijective (antipode (R := R) (H := H)) hS).symm.toLinearMap

private lemma antipode_skewAntipode
    (hS : Function.Bijective (antipode (R := R) (H := H))) (h : H) :
    antipode (R := R) (skewAntipode (R := R) (H := H) hS h) = h :=
  (LinearEquiv.ofBijective (antipode (R := R) (H := H)) hS).apply_symm_apply h

private lemma skewAntipode_twistInv
    (hS : Function.Bijective (antipode (R := R) (H := H))) (h : H) :
    skewAntipode (R := R) (H := H) hS (twistInv (R := R) h) =
      twistInv (R := R) (skewAntipode (R := R) (H := H) hS h) :=
  hS.1 (by simp [antipode_skewAntipode])

private lemma skewAntipode_mul_comul_left
    (hS : Function.Bijective (antipode (R := R) (H := H))) (h : H) :
    (mul (R := R)) ((TensorProduct.map (skewAntipode (R := R) (H := H) hS) LinearMap.id)
      ((TensorProduct.comm R H H) (comul (R := R) (C := H) h))) =
      counit (R := R) (C := H) h • one (R := R) (A := H) := by
  apply hS.1
  have h1 : antipode (R := R) ((mul (R := R))
      ((TensorProduct.map (skewAntipode (R := R) (H := H) hS) LinearMap.id)
      ((TensorProduct.comm R H H) (comul (R := R) (C := H) h)))) =
      (mul (R := R)) ((TensorProduct.map (antipode (R := R)) LinearMap.id)
        (comul (R := R) (C := H) h)) := by
    generalize comul (R := R) (C := H) h = ch
    induction ch using TensorProduct.inductionOn with
    | tmul _ _ => simp [← hmul_def, antipode_hmul, antipode_skewAntipode]
    | add _ _ hx hy => simp only [map_add, hx, hy]
  have hcu := DFunLike.congr_fun (convMul_antipode_id (R := R) (H := H)) h
  simp only [convMul_apply, convOne_apply] at hcu
  rw [h1, hcu, map_smul, antipode_one]

private lemma hsmulLeft_coe_leftCoinvariants_eq_sum_hsmulRight
    (hS : Function.Bijective (antipode (R := R) (H := H)))
    (g : H) (u : leftCoinvariants R H Γ) :
    hsmulLeft R g (u : Γ) = (hract (R := R) (A := H) (M := Γ))
      ((TensorProduct.comm R H Γ) ((TensorProduct.map (twist (R := R) (M := H)).toLinearMap
        (((leftCoinvariants R H Γ).subtype.comp ((hract (R := R)).comp
          (TensorProduct.mk R (leftCoinvariants R H Γ) H (twistInv (R := R) u)))).comp
          (skewAntipode (R := R) (H := H) hS)))
        (comul (R := R) (C := H) g))) := by
  let SInv := skewAntipode (R := R) (H := H) hS
  let actU : H →ₗ[R] Γ := (leftCoinvariants R H Γ).subtype.comp
    ((hract (R := R)).comp (TensorProduct.mk R _ H (twistInv (R := R) u)))
  let F : H ⊗[R] H →ₗ[R] Γ := (hract (R := R)).comp
    ((TensorProduct.comm R H Γ).toLinearMap.comp
      (TensorProduct.map (twist (R := R) (M := H)).toLinearMap (actU.comp SInv)))
  let G : H ⊗[R] (H ⊗[R] H) →ₗ[R] Γ := (hlact (R := R)).comp
    ((TensorProduct.map ((twist (R := R) (M := H)).toLinearMap.comp
      (twist (R := R) (M := H)).toLinearMap) actU).comp
      (TensorProduct.map LinearMap.id ((mul (R := R)).comp
        ((TensorProduct.map SInv LinearMap.id).comp (TensorProduct.comm R H H).toLinearMap))))
  have hFG (a b : H) : F (a ⊗ₜ[R] b) =
      G ((TensorProduct.assoc R H H H)
        ((TensorProduct.map comul (twistInv (R := R) (M := H)).toLinearMap) (a ⊗ₜ[R] b))) := by
    have hF : F (a ⊗ₜ[R] b) =
        hsmulRight R ((hsmulRight R (twistInv (R := R) u) (SInv b) :
          leftCoinvariants R H Γ) : Γ) (twist (R := R) a) := by
      simp [F, actU, hract_tmul]
    rw [hF, coe_leftCoinvariants_hsmulRight_hopf]
    have hca := DFunLike.congr_fun (MonoidalHomCoalgebra.comul_twist (R := R) (C := H)) a
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hca
    rw [hca]
    simp only [TensorProduct.map_tmul, LinearEquiv.coe_coe]
    generalize comul (R := R) (C := H) a = ca
    induction ca using TensorProduct.inductionOn with
    | tmul a₁ a₂ =>
      simp only [TensorProduct.assoc_tmul, TensorProduct.map_tmul, LinearMap.id_apply,
        LinearEquiv.coe_coe, TensorProduct.comm_tmul, LinearMap.comp_apply,
        Submodule.subtype_apply, TensorProduct.mk_apply, hract_tmul, hlact_tmul, G, actU, SInv,
        ← hmul_def]
      congr 1; apply congrArg Subtype.val
      rw [← twistInv_hsmulRight, hsmulRight_hsmulRight, twist_twistInv, ← skewAntipode_twistInv,
        twistInv_twist]
    | add _ _ hx hy =>
      simp only [TensorProduct.add_tmul, map_add] at hx hy ⊢
      rw [hx, hy]
  have hFG_all (w : H ⊗[R] H) : F w = G ((TensorProduct.assoc R H H H)
      ((TensorProduct.map comul (twistInv (R := R) (M := H)).toLinearMap) w)) := by
    induction w using TensorProduct.inductionOn with
    | tmul a b => exact hFG a b
    | add _ _ hx hy => simp only [map_add, hx, hy]
  have hG_eval (x : H) (cy : H ⊗[R] H) :
      G (x ⊗ₜ[R] cy) =
        hsmulLeft R (twist (R := R) (twist (R := R) x))
          (actU ((mul (R := R)) ((TensorProduct.map SInv LinearMap.id)
            ((TensorProduct.comm R H H) cy)))) := by
    induction cy using TensorProduct.inductionOn with
    | tmul y₁ y₂ => simp [G, SInv, hlact_tmul, ← hmul_def]
    | add _ _ hx hy =>
      simp only [TensorProduct.tmul_add, map_add, hsmulLeft_add] at hx hy ⊢
      rw [hx, hy]
  have hco := hom_coassoc_apply (R := R) (C := H) g
  have hr := DFunLike.congr_fun (MonoidalHomCoalgebra.counit_comul_right (R := R) (C := H)) g
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hco hr
  change _ = F (comul (R := R) (C := H) g)
  rw [hFG_all, ← hco]
  have hR (w : H ⊗[R] H) :
      G ((TensorProduct.map (twistInv (R := R) (M := H)).toLinearMap comul) w) =
      hsmulLeft R (twist (R := R) ((TensorProduct.rid R H) ((TensorProduct.map
        LinearMap.id (counit (R := R) (C := H))) w))) (u : Γ) := by
    induction w using TensorProduct.inductionOn with
    | tmul x y =>
      simp only [TensorProduct.map_tmul, LinearEquiv.coe_coe, LinearMap.id_apply,
        TensorProduct.rid_tmul]
      rw [hG_eval, skewAntipode_mul_comul_left hS y]
      simp [actU, hract_tmul]
    | add _ _ hx hy => simp only [map_add, ← add_hsmulLeft, hx, hy]
  rw [hR (comul (R := R) (C := H) g), hr, twist_twistInv]

end BijectiveAntipodeSpan

/-- Right spanning theorem (`main.tex:410`, under the section assumption of bijective antipode from
`main.tex:379`): `Γ = ω(H) · H`. -/
theorem span_omegaVal_hsmulRight_eq_top
    (hS : Function.Bijective (antipode (R := R) (H := H))) :
    Submodule.span R {x : Γ | ∃ h g : H, x = hsmulRight R (omegaVal R H Γ h) g} = ⊤ := by
  rw [eq_top_iff, ← span_hsmulLeft_omegaVal_eq_top (R := R) (H := H) (Γ := Γ), Submodule.span_le]
  rintro _ ⟨g, h, rfl⟩
  rw [← coe_omega, hsmulLeft_coe_leftCoinvariants_eq_sum_hsmulRight hS g (omega R H Γ h)]
  induction comul (R := R) (C := H) g using TensorProduct.inductionOn with
  | tmul g₁ g₂ =>
    simp only [TensorProduct.map_tmul, LinearEquiv.coe_coe, LinearMap.comp_apply,
      TensorProduct.mk_apply, hract_tmul, TensorProduct.comm_tmul, Submodule.subtype_apply]
    obtain ⟨k, hk⟩ := LinearMap.mem_range.mp
      ((range_omega_eq_top (R := R) (H := H) (Γ := Γ)).symm ▸ Submodule.mem_top :
        hsmulRight R (twistInv (R := R) (omega R H Γ h))
          (skewAntipode (R := R) (H := H) hS g₂) ∈ LinearMap.range (omega R H Γ))
    rw [← hk, coe_omega]
    exact Submodule.subset_span ⟨k, twist (R := R) g₁, rfl⟩
  | add _ _ hx hy => simp only [map_add]; exact add_mem hx hy

/-- Formula (4.7) (`main.tex:422`): `ω(h) ◁ g = ω(bar h * g)` inside `leftCoinvariants R H Γ`. -/
theorem omega_hsmulRight (h g : H) :
    hsmulRight R (omega R H Γ h) g = omega R H Γ (hmul R (bar R h) g) := by
  apply Subtype.ext
  rw [coe_hsmulRight_leftCoinvariantsHopf, coe_omega, coe_omega, omegaVal_def,
    projLeftValHopf_projLeftValHopf_hsmulRight]
  have hd : hsmulRight R (diff (R := R) (Γ := Γ) h) g =
      diff (R := R) (Γ := Γ) (hmul R h g) - hsmulLeft R h (diff (R := R) (Γ := Γ) g) :=
    eq_sub_of_add_eq' (diff_hmul_apply h g).symm
  rw [hd, map_sub, projLeftValHopf_hsmulLeft, projLeftValHopf_diff, projLeftValHopf_diff,
    ← omegaVal_twist, ← one_hmul g, ← map_smul (omegaVal R H Γ), ← map_sub (omegaVal R H Γ),
    ← smul_hmul, ← sub_hmul, ← bar_def]

/-- Formula (4.8) (`main.tex:424`): `g' · (g · ω(h)) = (α⁻¹(g') * g) · ω(α(h))`. -/
theorem hsmulLeft_hsmulLeft_omegaVal (g' g h : H) :
    hsmulLeft R g' (hsmulLeft R g (omegaVal R H Γ h)) =
      hsmulLeft R (hmul R (twistInv (R := R) g') g) (omegaVal R H Γ (twist (R := R) h)) := by
  rw [hsmulLeft_hsmulLeft, omegaVal_twist]

/-- Bimodule right action on `g' · ω(h)` via `ω(h) ◁ g₂` (`main.tex:425`, first equality of
eq. (4.9)): `(g' · ω(h)) · g = ∑ (g' g₁) · (ω(h) ◁ g₂)`. -/
theorem hsmulRight_hsmulLeft_omegaVal_eq_hsmulRight (g' h g : H) :
    hsmulRight R (hsmulLeft R g' (omegaVal R H Γ h)) g =
      (hlact (R := R)) ((TensorProduct.map ((mul (R := R)).comp (TensorProduct.mk R H H g'))
        ((leftCoinvariants R H Γ).subtype.comp ((hract (R := R)).comp
          (TensorProduct.mk R (leftCoinvariants R H Γ) H (omega R H Γ h)))))
        (comul (R := R) (C := H) g)) :=
  hsmulRight_hsmulLeft_coe_leftCoinvariants_hopf g' (omega R H Γ h) g

/-- Formula (4.9) (`main.tex:425`): `(g' · ω(h)) · g = ∑ (g' g₁) · ω(bar h * g₂)`. -/
theorem hsmulRight_hsmulLeft_omegaVal (g' h g : H) :
    hsmulRight R (hsmulLeft R g' (omegaVal R H Γ h)) g =
      (hlact (R := R)) ((TensorProduct.map ((mul (R := R)).comp (TensorProduct.mk R H H g'))
        ((omegaVal R H Γ).comp ((mul (R := R)).comp (TensorProduct.mk R H H (bar R h)))))
        (comul (R := R) (C := H) g)) := by
  rw [hsmulRight_hsmulLeft_omegaVal_eq_hsmulRight]
  induction comul (R := R) (C := H) g using TensorProduct.inductionOn with
  | tmul g₁ g₂ =>
    simp only [TensorProduct.map_tmul, LinearMap.comp_apply, TensorProduct.mk_apply,
      Submodule.subtype_apply, hract_tmul, omega_hsmulRight, coe_omega, ← hmul_def]
  | add _ _ hx hy => simp only [map_add, hx, hy]

/-- Universal property evaluation on `univOmega`: `ψ(ω_{Ω¹(H)}(h)) = ω_Γ(h)`. -/
theorem universalHopfFODCMorphism_univOmega_eq_omegaVal (h : H) :
    universalHopfFODCMorphism R H Γ (univOmega R H h) = omegaVal R H Γ h := by
  rw [universalHopfFODCMorphism_univOmega, ← omegaVal_eq_hlact_antipode_diff]

end OmegaAPI

section UniversalOmegaMatch

variable {R H : Type*} [CommRing R] [AddCommGroup H] [Module R H] [MonoidalHomHopfAlgebra R H]

/-- The abstract Maurer–Cartan form `omegaVal` on `UniversalHopfFODC R H` agrees with
`univOmega`. -/
@[simp] theorem omegaVal_universalHopfFODC (h : H) :
    omegaVal R H (UniversalHopfFODC R H) h = univOmega R H h := by
  rw [omegaVal_eq_hlact_antipode_diff, diff_universalHopfFODC, hlact_antipode_univDiff]

/-- Every element `univOmega R H h` is left coinvariant in `UniversalHopfFODC R H`. -/
theorem univOmega_mem_leftCoinvariants (h : H) :
    univOmega R H h ∈ leftCoinvariants R H (UniversalHopfFODC R H) := by
  rw [← omegaVal_universalHopfFODC]; exact omegaVal_mem_leftCoinvariants h

/-- Unfolded `Γ`-valued equality `(omega R H (UniversalHopfFODC R H) h : UniversalHopfFODC R H) =
univOmega R H h`. -/
theorem coe_omega_universalHopfFODC (h : H) :
    ((omega R H (UniversalHopfFODC R H) h :
      leftCoinvariants R H (UniversalHopfFODC R H)) : UniversalHopfFODC R H) = univOmega R H h :=
  omegaVal_universalHopfFODC h

end UniversalOmegaMatch

/-! ### 3. Associated right Hom-ideal and Proposition 4.4 -/

/-- The right Hom-ideal `ℛ_Γ = {h ∈ ker ε | ω_Γ(h) = 0}` associated to a left-covariant
`(H, α)`-Hom-FODC `(Γ, γ)` (`main.tex:485`, eq. (4.10)). -/
def associatedRightHomIdeal (R H Γ : Type*) [CommRing R] [AddCommGroup H] [Module R H]
    [MonoidalHomHopfAlgebra R H] [AddCommGroup Γ] [Module R Γ] [LeftCovariantHopfFODC R H Γ] :
    Submodule R H :=
  KerCounit R H ⊓ LinearMap.ker (omega R H Γ)

section AssociatedRightHomIdealAPI

variable {R H Γ : Type*} [CommRing R] [AddCommGroup H] [Module R H] [MonoidalHomHopfAlgebra R H]
  [AddCommGroup Γ] [Module R Γ] [LeftCovariantHopfFODC R H Γ]

theorem associatedRightHomIdeal_le_kerCounit :
    associatedRightHomIdeal R H Γ ≤ KerCounit R H :=
  inf_le_left

@[simp] theorem mem_associatedRightHomIdeal_iff (h : H) :
    h ∈ associatedRightHomIdeal R H Γ ↔
      counit (R := R) (C := H) h = 0 ∧ omega R H Γ h = 0 := by
  simp [associatedRightHomIdeal, LinearMap.mem_ker]

theorem mem_associatedRightHomIdeal_omegaVal_iff (h : H) :
    h ∈ associatedRightHomIdeal R H Γ ↔
      counit (R := R) (C := H) h = 0 ∧ omegaVal R H Γ h = 0 := by
  rw [mem_associatedRightHomIdeal_iff, ← Subtype.val_injective.eq_iff, coe_omega,
    ZeroMemClass.coe_zero]

theorem isHomSubmodule_associatedRightHomIdeal :
    IsHomSubmodule R (associatedRightHomIdeal R H Γ) where
  twist_mem' h hh := by
    rw [mem_associatedRightHomIdeal_iff] at hh ⊢
    exact ⟨by simp [hh.1], by simp [hh.2]⟩
  twistInv_mem' h hh := by
    rw [mem_associatedRightHomIdeal_iff] at hh ⊢
    exact ⟨by simp [hh.1], by simp [hh.2]⟩

/-- Proposition 4.4(2) (`main.tex:523`): `ℛ_Γ` is a right Hom-ideal of `(H, α)`. -/
instance isRightHomIdeal_associatedRightHomIdeal :
    IsRightHomIdeal R (associatedRightHomIdeal R H Γ) where
  toIsHomSubmodule := isHomSubmodule_associatedRightHomIdeal
  hmul_mem_right' h hh g := by
    rw [mem_associatedRightHomIdeal_iff] at hh ⊢
    refine ⟨by simp [hh.1], ?_⟩
    rw [← bar_eq_self_of_counit_eq_zero hh.1, ← omega_hsmulRight, hh.2, zero_hsmulRight]

end AssociatedRightHomIdealAPI

private def stripQuotient (R H : Type*) [CommRing R] [AddCommGroup H] [Module R H]
    [MonoidalHomHopfAlgebra R H] : UniversalHopfFODC R H →ₗ[R] H :=
  ((TensorProduct.lid R H).toLinearMap.comp
    (TensorProduct.map (counit (R := R) (C := H)) LinearMap.id)).comp
    (UniversalHopfFODC.toTensor R H)

section QuotientCorrespondencePart1

variable {R H : Type*} [CommRing R] [AddCommGroup H] [Module R H] [MonoidalHomHopfAlgebra R H]

private lemma stripQuotient_mem_of_mem_idealSubbimodule (ℛ : Submodule R H)
    (hℛ : ℛ ≤ KerCounit R H) {x : UniversalHopfFODC R H}
    (hx : x ∈ idealSubbimodule R H ℛ) : stripQuotient R H x ∈ ℛ :=
  (idealSubbimodule_le_iff.mpr fun g r hr ↦ by
    change stripQuotient R H (hsmulLeft R g (univOmega R H r)) ∈ ℛ
    rw [hsmulLeft_univOmega]
    change (TensorProduct.lid R H) ((TensorProduct.map (counit (R := R) (C := H)) LinearMap.id)
      (UniversalHopfFODC.toTensor R H (univTmulBar R g r))) ∈ ℛ
    simp only [UniversalHopfFODC.toTensor_univTmulBar, TensorProduct.map_tmul, LinearMap.id_apply,
      TensorProduct.lid_tmul, bar_eq_self_of_counit_eq_zero (LinearMap.mem_ker.mp (hℛ hr))]
    exact Submodule.smul_mem ℛ _ hr :
    idealSubbimodule R H ℛ ≤ ℛ.comap (stripQuotient R H)) hx

private lemma stripQuotient_univOmega (h : H) :
    stripQuotient R H (univOmega R H h) = bar R (twistInv (R := R) h) := by
  simp [stripQuotient]

variable (ℛ : Submodule R H) (hℛ : ℛ ≤ KerCounit R H) [IsRightHomIdeal R ℛ]

/-- Maurer–Cartan form on the quotient left-covariant Hom-FODC (`main.tex:515-520`). -/
@[simp] theorem omegaVal_quotientHopfFODC (h : H) :
    omegaVal R H (QuotientHopfFODC R H ℛ hℛ) h =
      QuotientHopfFODC.mk R H ℛ hℛ (univOmega R H h) := by
  rw [omegaVal_eq_hlact_antipode_diff, ← omegaVal_universalHopfFODC,
    omegaVal_eq_hlact_antipode_diff, diff_universalHopfFODC]
  induction comul (R := R) (C := H) h using TensorProduct.inductionOn with
  | tmul h₁ h₂ =>
    simp only [TensorProduct.map_tmul, hlact_tmul, QuotientHopfFODC.diff_apply,
      QuotientHopfFODC.hsmulLeft_mk, diff_universalHopfFODC]
  | add _ _ hx hy =>
    simp only [map_add, hx, hy, ← QuotientHopfFODC.mkQ_apply]

/-- Coinvariant projection formula on cosets of `QuotientHopfFODC` (`main.tex:516`):
`P_L(h · ω(g) + N) = ε(h) ω(α(g)) + N`. -/
theorem projLeftValHopf_quotientHopfFODC_mk (h g : H) :
    projLeftValHopf R H (QuotientHopfFODC R H ℛ hℛ)
        (QuotientHopfFODC.mk R H ℛ hℛ (hsmulLeft R h (univOmega R H g))) =
      counit (R := R) (C := H) h •
        QuotientHopfFODC.mk R H ℛ hℛ (univOmega R H (twist (R := R) g)) := by
  rw [← QuotientHopfFODC.hsmulLeft_mk, ← omegaVal_quotientHopfFODC, projLeftValHopf_hsmulLeft,
    projLeftValHopf_eq_self (omegaVal_mem_leftCoinvariants g), ← omegaVal_twist,
    omegaVal_quotientHopfFODC]

/-- Proposition 4.4(1) (`main.tex:519-521`): the right Hom-ideal associated to
`QuotientHopfFODC R H ℛ hℛ` equals `ℛ`. -/
theorem associatedRightHomIdeal_quotientHopfFODC :
    associatedRightHomIdeal R H (QuotientHopfFODC R H ℛ hℛ) = ℛ := by
  ext h
  rw [mem_associatedRightHomIdeal_omegaVal_iff, omegaVal_quotientHopfFODC,
    QuotientHopfFODC.mk_eq_zero]
  refine ⟨fun ⟨hc, hmem⟩ ↦ ?_, fun hr ↦ ⟨LinearMap.mem_ker.mp (hℛ hr), ?_⟩⟩
  · have hs : stripQuotient R H (univOmega R H h) ∈ ℛ :=
      stripQuotient_mem_of_mem_idealSubbimodule ℛ hℛ hmem
    rw [stripQuotient_univOmega, bar_eq_self_of_counit_eq_zero (by simpa using hc)] at hs
    simpa using twist_mem (R := R) hs
  · rw [← twist_twistInv (R := R) h, univOmega_twist, ← one_hsmulLeft (R := R) (A := H)]
    exact subset_idealSubbimodule (twistInv_mem (R := R) hr)

end QuotientCorrespondencePart1

section QuotientCorrespondencePart2

private lemma ker_id_tensorProduct_map_of_surjective {R H M N : Type*} [CommRing R]
    [AddCommGroup H] [Module R H] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {f : M →ₗ[R] N} (hf : Function.Surjective f)
    {z : H ⊗[R] M} (hz : TensorProduct.map (LinearMap.id : H →ₗ[R] H) f z = 0) :
    z ∈ LinearMap.range (TensorProduct.map (LinearMap.id : H →ₗ[R] H) (LinearMap.ker f).subtype) :=
  let I := LinearMap.ker f
  let S : Submodule R (H ⊗[R] M) :=
    LinearMap.range (TensorProduct.map (LinearMap.id : H →ₗ[R] H) I.subtype)
  let e : (M ⧸ I) ≃ₗ[R] N := f.quotKerEquivOfSurjective hf
  let mkQ_fun (h : H) : M ⧸ I →ₗ[R] (H ⊗[R] M) ⧸ S :=
    I.liftQ (S.mkQ.comp (TensorProduct.mk R H M h)) fun m hm ↦ by
      simp only [LinearMap.mem_ker, LinearMap.comp_apply, TensorProduct.mk_apply,
        Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact ⟨h ⊗ₜ[R] ⟨m, hm⟩, rfl⟩
  let inv₁ : H ⊗[R] (M ⧸ I) →ₗ[R] (H ⊗[R] M) ⧸ S := TensorProduct.lift
    { toFun := mkQ_fun
      map_add' := fun a b ↦ LinearMap.ext fun q ↦ Submodule.Quotient.induction_on I q fun m ↦ by
        change S.mkQ ((a + b) ⊗ₜ[R] m) = S.mkQ (a ⊗ₜ[R] m) + S.mkQ (b ⊗ₜ[R] m)
        rw [TensorProduct.add_tmul, map_add]
      map_smul' := fun c a ↦ LinearMap.ext fun q ↦ Submodule.Quotient.induction_on I q fun m ↦ by
        change S.mkQ ((c • a) ⊗ₜ[R] m) = c • S.mkQ (a ⊗ₜ[R] m)
        rw [TensorProduct.smul_tmul, TensorProduct.tmul_smul, map_smul] }
  let inv : H ⊗[R] N →ₗ[R] (H ⊗[R] M) ⧸ S :=
    inv₁.comp (TensorProduct.congr (LinearEquiv.refl R H) e.symm).toLinearMap
  have hinv (w : H ⊗[R] M) :
      inv (TensorProduct.map (LinearMap.id : H →ₗ[R] H) f w) = S.mkQ w := by
    induction w using TensorProduct.inductionOn with
    | tmul h m =>
      have he : e.symm (f m) = I.mkQ m := by
        apply e.injective
        rw [LinearEquiv.apply_symm_apply]
        exact (f.quotKerEquivOfSurjective_apply_mk hf m).symm
      simp only [inv, LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.map_tmul,
        LinearMap.id_apply, TensorProduct.congr_tmul, LinearEquiv.refl_apply, he, inv₁,
        TensorProduct.lift.tmul]
      rfl
    | add _ _ hx hy => simp only [map_add, hx, hy]
  (Submodule.Quotient.mk_eq_zero S).mp <| by
    have h0 := hinv z
    rw [hz, map_zero] at h0
    exact h0.symm

variable {R H Γ : Type*} [CommRing R] [AddCommGroup H] [Module R H] [MonoidalHomHopfAlgebra R H]
  [AddCommGroup Γ] [Module R Γ] [LeftCovariantHopfFODC R H Γ]

/-- Proposition 4.4(2): `ker (universalHopfFODCMorphism R H Γ) = H · ω(ℛ_Γ)`. -/
theorem ker_universalHopfFODCMorphism_eq_idealSubbimodule :
    LinearMap.ker (universalHopfFODCMorphism R H Γ) =
      idealSubbimodule R H (associatedRightHomIdeal R H Γ) := by
  refine le_antisymm (fun x hx ↦ ?_) (idealSubbimodule_le_iff.mpr ?_)
  · let Φ : H ⊗[R] leftCoinvariants R H Γ ≃ₗ[R] Γ :=
      @MonoidalHom.equivLeftCoinvariants R H Γ _ _ _ _ _ _
        (leftCovariantBimoduleOfHopfFODC R H Γ)
    let ωKer : KerCounit R H →ₗ[R] leftCoinvariants R H Γ :=
      (omega R H Γ).comp (KerCounit R H).subtype
    have hωKer_surj : Function.Surjective ωKer := fun u ↦ by
      obtain ⟨h, hh⟩ := LinearMap.mem_range.mp
        ((range_omega_eq_top (R := R) (H := H) (Γ := Γ)).symm ▸ Submodule.mem_top :
          u ∈ LinearMap.range (omega R H Γ))
      exact ⟨⟨bar R h, bar_mem_kerCounit h⟩, by simp [ωKer, hh]⟩
    have toTensor_inj : Function.Injective (UniversalHopfFODC.toTensor R H) := by
      let leftInv : H ⊗[R] H →ₗ[R] UniversalHopfFODC R H :=
        (UniversalHopfFODC.ofKerTensor R H).toLinearMap.comp
          (TensorProduct.map LinearMap.id ((barLinearMap R H).codRestrict _ bar_mem_kerCounit))
      exact Function.LeftInverse.injective (g := leftInv) fun w ↦ by
        induction w using UniversalHopfFODC.induction_on with
        | tmul _ m =>
          simp only [leftInv, LinearMap.comp_apply, LinearEquiv.coe_coe,
            UniversalHopfFODC.toTensor_ofKerTensor_tmul, TensorProduct.map_tmul,
            LinearMap.id_apply]
          congr 2; exact Subtype.ext (bar_eq_self_of_counit_eq_zero (LinearMap.mem_ker.mp m.2))
        | add _ _ u v => simp only [map_add] at u v ⊢; rw [u, v]
    have hψ (z : UniversalHopfFODC R H) :
        universalHopfFODCMorphism R H Γ z =
          Φ (TensorProduct.map LinearMap.id ωKer (UniversalHopfFODC.toKerTensor R H z)) := by
      induction z using UniversalHopfFODC.induction_on with
      | tmul g k =>
        have hkbar : bar R (k : H) = (k : H) :=
          bar_eq_self_of_counit_eq_zero (LinearMap.mem_ker.mp k.2)
        have hgk : UniversalHopfFODC.ofKerTensor R H (g ⊗ₜ[R] k) =
            hsmulLeft R g (univOmega R H (k : H)) :=
          toTensor_inj (by simp [hkbar])
        conv_lhs => rw [hgk]
        rw [isHomBilinear_universalHopfFODCMorphism.map_hsmulLeft,
          universalHopfFODCMorphism_univOmega_eq_omegaVal]
        dsimp [Φ, ωKer]
        rw [UniversalHopfFODC.toKerTensor_ofKerTensor, TensorProduct.map_tmul, LinearMap.id_apply,
          LinearMap.comp_apply, Submodule.subtype_apply,
          @MonoidalHom.equivLeftCoinvariants_tmul R H Γ _ _ _ _ _ _
            (leftCovariantBimoduleOfHopfFODC R H Γ), coe_omega]
      | add _ _ u v => simp only [map_add, u, v]
    have hx' : TensorProduct.map LinearMap.id ωKer (UniversalHopfFODC.toKerTensor R H x) = 0 :=
      Φ.injective (by rw [← hψ x, LinearMap.mem_ker.mp hx, map_zero])
    obtain ⟨y, hy⟩ := ker_id_tensorProduct_map_of_surjective hωKer_surj hx'
    have hx_eq : x = UniversalHopfFODC.ofKerTensor R H
        (TensorProduct.map (LinearMap.id : H →ₗ[R] H) (LinearMap.ker ωKer).subtype y) := by
      rw [hy, UniversalHopfFODC.ofKerTensor_toKerTensor]
    rw [hx_eq]
    clear hx' hy hx_eq
    induction y using TensorProduct.inductionOn with
    | tmul g k =>
      have hk_mem : ((k : KerCounit R H) : H) ∈ associatedRightHomIdeal R H Γ := by
        rw [mem_associatedRightHomIdeal_iff]
        exact ⟨LinearMap.mem_ker.mp k.1.2, LinearMap.mem_ker.mp k.2⟩
      have hkbar : bar R ((k : KerCounit R H) : H) = ((k : KerCounit R H) : H) :=
        bar_eq_self_of_counit_eq_zero (LinearMap.mem_ker.mp k.1.2)
      simp only [TensorProduct.map_tmul, LinearMap.id_apply, Submodule.subtype_apply]
      have hgen : UniversalHopfFODC.ofKerTensor R H (g ⊗ₜ[R] (k : KerCounit R H)) =
          hsmulLeft R g (univOmega R H ((k : KerCounit R H) : H)) :=
        toTensor_inj (by simp [hkbar])
      rw [hgen]
      exact subset_idealSubbimodule hk_mem
    | add _ _ u v => simp only [map_add]; exact add_mem u v
  · intro g r hr
    rw [LinearMap.mem_ker, isHomBilinear_universalHopfFODCMorphism.map_hsmulLeft,
      universalHopfFODCMorphism_univOmega_eq_omegaVal,
      ((mem_associatedRightHomIdeal_omegaVal_iff r).mp hr).2, hsmulLeft_zero]

end QuotientCorrespondencePart2

/-- Proposition 4.4(2): canonical isomorphism `Ω¹(H) ⧸ (H · ω(ℛ_Γ)) ≃ₗ[R] Γ` induced by
`universalHopfFODCMorphism R H Γ`. -/
noncomputable def quotientHopfFODCEquiv (R H Γ : Type*) [CommRing R] [AddCommGroup H]
    [Module R H] [MonoidalHomHopfAlgebra R H] [AddCommGroup Γ] [Module R Γ]
    [LeftCovariantHopfFODC R H Γ] :
    QuotientHopfFODC R H (associatedRightHomIdeal R H Γ)
      (associatedRightHomIdeal_le_kerCounit (R := R) (H := H) (Γ := Γ)) ≃ₗ[R] Γ :=
  QuotientHopfFODC.quotEquivOfEqKer (associatedRightHomIdeal R H Γ)
    (associatedRightHomIdeal_le_kerCounit (R := R) (H := H) (Γ := Γ))
    (universalHopfFODCMorphism R H Γ) universalHopfFODCMorphism_surjective
    ker_universalHopfFODCMorphism_eq_idealSubbimodule

section QuotientHopfFODCEquivAPI

variable {R H Γ : Type*} [CommRing R] [AddCommGroup H] [Module R H] [MonoidalHomHopfAlgebra R H]
  [AddCommGroup Γ] [Module R Γ] [LeftCovariantHopfFODC R H Γ]

@[simp] theorem quotientHopfFODCEquiv_mk (x : UniversalHopfFODC R H) :
    quotientHopfFODCEquiv R H Γ
        (QuotientHopfFODC.mk R H (associatedRightHomIdeal R H Γ)
          associatedRightHomIdeal_le_kerCounit x) =
      universalHopfFODCMorphism R H Γ x :=
  QuotientHopfFODC.quotEquivOfEqKer_mk _ _ _ _ _ x

/-- `quotientHopfFODCEquiv` is `(H, H)`-Hom-bilinear. -/
theorem isHomBilinear_quotientHopfFODCEquiv :
    IsHomBilinear R H H (quotientHopfFODCEquiv R H Γ).toLinearMap := by
  have hbil := isHomBilinear_universalHopfFODCMorphism (R := R) (H := H) (Γ := Γ)
  refine (isHomBilinear_iff _).mpr ⟨(isHomMap_iff _).mpr fun q ↦ ?_, fun a q ↦ ?_, fun q b ↦ ?_⟩
  · induction q using QuotientHopfFODC.induction_on with | mk x =>
    simp only [LinearEquiv.coe_coe]
    rw [QuotientHopfFODC.twist_mk, quotientHopfFODCEquiv_mk, quotientHopfFODCEquiv_mk,
      hbil.isHomMap.map_twist]
  · induction q using QuotientHopfFODC.induction_on with | mk x =>
    simp only [LinearEquiv.coe_coe]
    rw [QuotientHopfFODC.hsmulLeft_mk, quotientHopfFODCEquiv_mk, quotientHopfFODCEquiv_mk,
      hbil.map_hsmulLeft]
  · induction q using QuotientHopfFODC.induction_on with | mk x =>
    simp only [LinearEquiv.coe_coe]
    rw [QuotientHopfFODC.hsmulRight_mk, quotientHopfFODCEquiv_mk, quotientHopfFODCEquiv_mk,
      hbil.map_hsmulRight]

/-- `quotientHopfFODCEquiv` is left `H`-Hom-colinear. -/
theorem isHomLeftColinear_quotientHopfFODCEquiv :
    IsHomLeftColinear R H (quotientHopfFODCEquiv R H Γ).toLinearMap := by
  refine (isHomLeftColinear_iff _).mpr ⟨isHomBilinear_quotientHopfFODCEquiv.isHomMap, ?_⟩
  have hcomp :
      (quotientHopfFODCEquiv R H Γ).toLinearMap.comp
          (QuotientHopfFODC.mkQ R H (associatedRightHomIdeal R H Γ)
            associatedRightHomIdeal_le_kerCounit) =
        universalHopfFODCMorphism R H Γ :=
    LinearMap.ext fun y ↦ by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, QuotientHopfFODC.mkQ_apply,
        quotientHopfFODCEquiv_mk]
  ext q
  induction q using QuotientHopfFODC.induction_on with | mk x =>
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, quotientHopfFODCEquiv_mk,
    isHomLeftColinear_universalHopfFODCMorphism.map_coactLeft, QuotientHopfFODC.coactLeft_mk]
  rw [← LinearMap.comp_apply
      (TensorProduct.map LinearMap.id (quotientHopfFODCEquiv R H Γ).toLinearMap),
    ← TensorProduct.map_comp, LinearMap.id_comp, hcomp]

/-- `quotientHopfFODCEquiv` commutes with the exterior derivative `diff`. -/
theorem quotientHopfFODCEquiv_diff (h : H) :
    quotientHopfFODCEquiv R H Γ
        (diff (R := R) (Γ := QuotientHopfFODC R H (associatedRightHomIdeal R H Γ)
          associatedRightHomIdeal_le_kerCounit) h) =
      diff (R := R) (Γ := Γ) h := by
  rw [QuotientHopfFODC.diff_apply, quotientHopfFODCEquiv_mk, universalHopfFODCMorphism_diff]

end QuotientHopfFODCEquivAPI

/-- Proposition 4.4 (`one-one-corresp-Hom-ideals`, `main.tex:490-525`): bijective correspondence
between right Hom-ideals `ℛ ≤ ker counit` of `(H, α)` and left-covariant `(H, α)`-Hom-FODCs
`(Γ, γ)` up to `(H, H)`-Hom-bilinear, left `H`-Hom-colinear, `diff`-preserving isomorphism. -/
theorem leftCovariantHopfFODC_rightHomIdeal_correspondence.{uR, uH, uΓ}
    (R : Type uR) (H : Type uH) [CommRing R] [AddCommGroup H] [Module R H]
    [MonoidalHomHopfAlgebra R H] :
    (∀ (ℛ : Submodule R H) (hℛ : ℛ ≤ KerCounit R H) [IsRightHomIdeal R ℛ],
      IsLeftCovariantHopfFODC R H (QuotientHopfFODC R H ℛ hℛ) ∧
        associatedRightHomIdeal R H (QuotientHopfFODC R H ℛ hℛ) = ℛ) ∧
      (∀ {Γ : Type uΓ} [AddCommGroup Γ] [Module R Γ] [LeftCovariantHopfFODC R H Γ],
        IsRightHomIdeal R (associatedRightHomIdeal R H Γ) ∧
          ∃ e : QuotientHopfFODC R H (associatedRightHomIdeal R H Γ)
              (associatedRightHomIdeal_le_kerCounit (R := R) (H := H) (Γ := Γ)) ≃ₗ[R] Γ,
            IsHomBilinear R H H e.toLinearMap ∧
              IsHomLeftColinear R H e.toLinearMap ∧
              ∀ h : H, e (diff (R := R) h) = diff (R := R) h) := by
  refine ⟨fun ℛ hℛ _ ↦ ?_, fun {Γ} _ _ _ ↦ ?_⟩
  · exact ⟨LeftCovariantHomFODC.isLeftCovariantHomFODC,
      associatedRightHomIdeal_quotientHopfFODC ℛ hℛ⟩
  · exact ⟨isRightHomIdeal_associatedRightHomIdeal, quotientHopfFODCEquiv R H Γ,
      isHomBilinear_quotientHopfFODCEquiv, isHomLeftColinear_quotientHopfFODCEquiv,
      quotientHopfFODCEquiv_diff⟩

end Papers.arxiv_1905_10639
