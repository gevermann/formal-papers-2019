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
public import Papers.arxiv_1905_10639.HopfFODCCorrespondence
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Right-Covariant First-Order Differential Calculi

Section 5.1 ("Right-Covariant Hom-FODC") of Serkan Karaçuha, *Covariant Differential Calculus Over
Monoidal Hom-Hopf Algebras* (`arXiv:1905.10639v1`), over any commutative ring `R`:

1. **Right-covariant Hom-FODCs over right Hom-quantum spaces** (`RightCovariantHomFODC`,
   `IsRightCovariantHomFODC`, `coactRight_unique`, `RightCovariantHomFODC.ofMap`,
   `RightCovariantHomFODC.ofRelCond`, `rightCovariantHomFODC_tfae`).
2. **Right-covariant Hopf-FODCs and right-invariant forms** (`RightCovariantHopfFODC`,
   `IsRightCovariantHopfFODC`, `rightCovariantBimoduleOfHopfFODC`, `projRightValHopf`,
   `projRightHopf`, `eta`, `etaVal`, `etaVal_eq_hract_diff_antipode`, `diff_eq_hract_eta`,
   `range_eta_eq_top`, `eta_hsmulLeft`).

## Source correspondence

- `main.tex` (`arXiv:1905.10639v1`), Section 5.1 (lines 625–646):
  - Definition 5.1 (`\label{righ-covariant-Hom-FODC}`, lines 627–632):
    `RightCovariantHomFODC`, `IsRightCovariantHomFODC`, `coactRight_unique`,
    `RightCovariantHomFODC.ofMap`, `RightCovariantHomFODC.ofRelCond`,
    `rightCovariantHomFODC_tfae`.
  - Definition 5.2 (`\label{righ-covariant-Hom-FODC1}`, eq. (5.18), lines 635–646):
    `RightCovariantHopfFODC`, `IsRightCovariantHopfFODC`,
    `isRightCovariantHopfFODC_iff_exists_homMap`, `rightCovariantBimoduleOfHopfFODC`,
    `projRightValHopf`, `projRightHopf`, `eta`, `etaVal`, `etaVal_eq_hract_diff_antipode`,
    `diff_eq_hract_eta`, `range_eta_eq_top`, `span_etaVal_hsmulRight_eq_top`, `eta_hsmulLeft`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_1905_10639

open MonoidalHom
open scoped TensorProduct

/-! ### 1. Right-covariant Hom-FODCs over right Hom-quantum spaces -/

/-- A right-covariant first-order differential calculus (`RightCovariantHomFODC`) over a
`(H, β)`-Hom-comodule algebra `(A, α)` is an `(A, α)`-Hom-FODC `(Γ, γ)` with a right coaction
sharing the `HomModule` twist `γ`, satisfying bimodule covariance and right colinearity of
`diff`. -/
class RightCovariantHomFODC (R H A Γ : Type*) [CommRing R] [AddCommGroup H] [Module R H]
    [MonoidalHomBialgebra R H] [AddCommGroup A] [Module R A] [RightHomComoduleAlgebra R H A]
    [AddCommGroup Γ] [Module R Γ] extends HomRightComodule R H Γ, HomFODC R A Γ where
  /-- Bimodule covariance: `ϕ(α(a) · (ω · b)) = φ(α(a)) · (ϕ(ω) · φ(b))`. -/
  coactRight_bimul : ∀ (a b : A) (ω : Γ),
    coactRight (hsmulLeft R (HomModule.twist (R := R) a) (hsmulRight R ω b)) =
      hsmulLeft R (HomRightComodule.coactRight (R := R) (C := H) (HomModule.twist (R := R) a))
        (hsmulRight R (coactRight ω) (HomRightComodule.coactRight (R := R) (C := H) b))
  /-- Right colinearity of `diff`: `ϕ(da) = (d ⊗ id)(φ(a))`. -/
  coactRight_diff : ∀ (a : A), coactRight (diff a) =
    (TensorProduct.map diff LinearMap.id) (HomRightComodule.coactRight (R := R) (C := H) a)

/-- Predicate asserting that `(Γ, γ)` admits a right `(H, β)`-Hom-coaction making it
right-covariant over `(A, α)`. -/
def IsRightCovariantHomFODC (R H A Γ : Type*) [CommRing R] [AddCommGroup H] [Module R H]
    [MonoidalHomBialgebra R H] [AddCommGroup A] [Module R A] [RightHomComoduleAlgebra R H A]
    [AddCommGroup Γ] [Module R Γ] [mΓ : HomModule R Γ] [hΓ : HomFODC R A Γ] : Prop :=
  ∃ (c : RightCovariantHomFODC R H A Γ) (hm : c.toHomModule = mΓ), hm ▸ c.toHomFODC = hΓ

section RightCovariantAPI

variable {R H A Γ : Type*} [CommRing R] [AddCommGroup H] [Module R H] [MonoidalHomBialgebra R H]
  [AddCommGroup A] [Module R A] [RightHomComoduleAlgebra R H A] [AddCommGroup Γ] [Module R Γ]

/-- Unfolding equality for `IsRightCovariantHomFODC`. -/
theorem isRightCovariantHomFODC_def [mΓ : HomModule R Γ] [hΓ : HomFODC R A Γ] :
    IsRightCovariantHomFODC R H A Γ =
      ∃ (c : RightCovariantHomFODC R H A Γ) (hm : c.toHomModule = mΓ), hm ▸ c.toHomFODC = hΓ :=
  propext ⟨fun h ↦ h, fun h ↦ h⟩

@[simp] theorem isRightCovariantHomFODC_iff [mΓ : HomModule R Γ] [hΓ : HomFODC R A Γ] :
    IsRightCovariantHomFODC R H A Γ ↔
      ∃ (c : HomRightComodule R H Γ) (_ : c.toHomModule = mΓ),
        (∀ (a b : A) (ω : Γ), c.coactRight (hsmulLeft R (twist (R := R) a) (hsmulRight R ω b)) =
          hsmulLeft R (coactRight (R := R) (C := H) (twist (R := R) a))
            (hsmulRight R (c.coactRight ω) (coactRight (R := R) (C := H) b))) ∧
        (∀ a : A, c.coactRight (diff (R := R) (Γ := Γ) a) =
          (TensorProduct.map (diff (R := R) (A := A) (Γ := Γ)) LinearMap.id)
            (coactRight (R := R) (C := H) a)) := by
  refine ⟨fun ⟨c, hm, hf⟩ ↦ ?_, fun ⟨c, hmod, hbimul, hdiff⟩ ↦ ?_⟩
  · subst hm; subst hf; exact ⟨c.toHomRightComodule, rfl, c.coactRight_bimul, c.coactRight_diff⟩
  · subst hmod
    let inst : RightCovariantHomFODC R H A Γ :=
      { toHomRightComodule := c, toHomFODC := hΓ,
        coactRight_bimul := hbimul, coactRight_diff := hdiff }
    exact ⟨inst, rfl, rfl⟩

/-- Any `RightCovariantHomFODC` instance witnesses `IsRightCovariantHomFODC`. -/
theorem RightCovariantHomFODC.isRightCovariantHomFODC [RightCovariantHomFODC R H A Γ] :
    IsRightCovariantHomFODC R H A Γ := ⟨inferInstance, rfl, rfl⟩

/-- Uniqueness of the right Hom-coaction `ϕ : Γ →ₗ[R] Γ ⊗[R] H` on an `(A, α)`-Hom-FODC. -/
theorem coactRight_unique [HomModule R Γ] [HomFODC R A Γ] {ϕ₁ ϕ₂ : Γ →ₗ[R] Γ ⊗[R] H}
    (hhom₁ : IsHomMap ϕ₁)
    (hbimul₁ : ∀ (a b : A) (ω : Γ), ϕ₁ (hsmulLeft R (twist (R := R) a) (hsmulRight R ω b)) =
      hsmulLeft R (coactRight (R := R) (C := H) (twist (R := R) a))
        (hsmulRight R (ϕ₁ ω) (coactRight (R := R) (C := H) b)))
    (hdiff₁ : ∀ a : A, ϕ₁ (diff (R := R) (Γ := Γ) a) =
      (TensorProduct.map (diff (R := R) (A := A) (Γ := Γ)) LinearMap.id)
        (coactRight (R := R) (C := H) a))
    (hhom₂ : IsHomMap ϕ₂)
    (hbimul₂ : ∀ (a b : A) (ω : Γ), ϕ₂ (hsmulLeft R (twist (R := R) a) (hsmulRight R ω b)) =
      hsmulLeft R (coactRight (R := R) (C := H) (twist (R := R) a))
        (hsmulRight R (ϕ₂ ω) (coactRight (R := R) (C := H) b)))
    (hdiff₂ : ∀ a : A, ϕ₂ (diff (R := R) (Γ := Γ) a) =
      (TensorProduct.map (diff (R := R) (A := A) (Γ := Γ)) LinearMap.id)
        (coactRight (R := R) (C := H) a)) : ϕ₁ = ϕ₂ := by
  have hL₁ := ((coactRight_bimodule_compat_iff hhom₁).mp hbimul₁).1
  have hL₂ := ((coactRight_bimodule_compat_iff hhom₂).mp hbimul₂).1
  apply HomFODC.linearMap_ext (A := A); intro a b
  rw [hL₁, hdiff₁, hL₂, hdiff₂]

@[simp] theorem coactRight_diff_apply [RightCovariantHomFODC R H A Γ] (a : A) :
    coactRight (R := R) (C := H) (diff (R := R) (Γ := Γ) a) =
      (TensorProduct.map (diff (R := R) (A := A) (Γ := Γ)) LinearMap.id)
        (coactRight (R := R) (C := H) a) :=
  RightCovariantHomFODC.coactRight_diff a

/-- In a `RightCovariantHomFODC`, `diff : A →ₗ[R] Γ` is right `(H, β)`-colinear. -/
theorem isHomRightColinear_diff [RightCovariantHomFODC R H A Γ] :
    IsHomRightColinear R H (diff (R := R) (A := A) (Γ := Γ)) :=
  (isHomRightColinear_iff _).mpr ⟨isHomMap_diff, LinearMap.ext coactRight_diff_apply⟩

/-- Right-associated bimodule covariance `ϕ((a · ω) · α(b)) = (φ(a) · ϕ(ω)) · φ(α(b))`. -/
theorem coactRight_bimul_right [RightCovariantHomFODC R H A Γ] (a b : A) (ω : Γ) :
    coactRight (R := R) (C := H) (hsmulRight R (hsmulLeft R a ω) (twist (R := R) b)) =
      hsmulRight R (hsmulLeft R (coactRight (R := R) (C := H) a) (coactRight (R := R) (C := H) ω))
        (coactRight (R := R) (C := H) (twist (R := R) b)) := by
  rw [← hsmul_assoc_apply, RightCovariantHomFODC.coactRight_bimul (R := R) (H := H),
    coactRight_twist_apply, coactRight_twist_apply, hsmul_assoc_apply]

@[simp] theorem coactRight_hsmulLeft_apply [RightCovariantHomFODC R H A Γ] (a : A) (ω : Γ) :
    coactRight (R := R) (C := H) (hsmulLeft R a ω) =
      hsmulLeft R (coactRight (R := R) (C := H) a) (coactRight (R := R) (C := H) ω) :=
  ((coactRight_bimodule_compat_iff (isHomMap_coactRight (R := R) (C := H) (M := Γ))).mp
    (RightCovariantHomFODC.coactRight_bimul (R := R) (H := H))).1 a ω

@[simp] theorem coactRight_hsmulRight_apply [RightCovariantHomFODC R H A Γ] (ω : Γ) (b : A) :
    coactRight (R := R) (C := H) (hsmulRight R ω b) =
      hsmulRight R (coactRight (R := R) (C := H) ω) (coactRight (R := R) (C := H) b) :=
  ((coactRight_bimodule_compat_iff (isHomMap_coactRight (R := R) (C := H) (M := Γ))).mp
    (RightCovariantHomFODC.coactRight_bimul (R := R) (H := H))).2 ω b

/-- Formula for the right coaction on a generator `a · db` of a `RightCovariantHomFODC`. -/
theorem coactRight_hsmulLeft_diff [RightCovariantHomFODC R H A Γ] (a b : A) :
    coactRight (R := R) (C := H) (hsmulLeft R a (diff (R := R) (Γ := Γ) b)) =
      hsmulLeft R (coactRight (R := R) (C := H) a)
        ((TensorProduct.map (diff (R := R) (A := A) (Γ := Γ)) LinearMap.id)
          (coactRight (R := R) (C := H) b)) := by
  rw [coactRight_hsmulLeft_apply, coactRight_diff_apply]

end RightCovariantAPI

private abbrev diffTensorId (R H A Γ : Type*) [CommRing R] [AddCommGroup H] [Module R H]
    [AddCommGroup A] [Module R A] [MonoidalHomAlgebra R A]
    [AddCommGroup Γ] [Module R Γ] [HomModule R Γ] [HomFODC R A Γ] : A ⊗[R] H →ₗ[R] Γ ⊗[R] H :=
  TensorProduct.map (diff (R := R) (A := A) (Γ := Γ)) (LinearMap.id (R := R) (M := H))

private abbrev RightRelCondProp (R H A Γ : Type*) [CommRing R] [AddCommGroup H] [Module R H]
    [MonoidalHomBialgebra R H] [AddCommGroup A] [Module R A] [RightHomComoduleAlgebra R H A]
    [AddCommGroup Γ] [Module R Γ] [HomModule R Γ] [HomFODC R A Γ] : Prop :=
  ∀ (n : ℕ) (a b : Fin n → A),
    ∑ i : Fin n, hsmulLeft R (a i) (diff (R := R) (Γ := Γ) (b i)) = 0 →
    ∑ i : Fin n, hsmulLeft R (coactRight (R := R) (C := H) (a i))
      (diffTensorId R H A Γ (coactRight (R := R) (C := H) (b i))) = 0

section RightCovarianceCharacterization

variable {R H A Γ : Type*} [CommRing R] [AddCommGroup H] [Module R H] [MonoidalHomBialgebra R H]
  [AddCommGroup A] [Module R A] [RightHomComoduleAlgebra R H A]
  [AddCommGroup Γ] [Module R Γ] [mΓ : HomModule R Γ] [hΓ : HomFODC R A Γ]

private lemma leibniz_bimul_aux {B M : Type*} [AddCommGroup B] [Module R B] [MonoidalHomAlgebra R B]
    [AddCommGroup M] [Module R M] [HomModule R M] [HomBimodule R B B M]
    (d : B →ₗ[R] M) (hhom : IsHomMap d)
    (hd : ∀ x y : B, d (hmul R x y) = hsmulLeft R x (d y) + hsmulRight R (d x) y)
    (a a₁ b₁ b : B) :
    hsmulLeft R (twist (R := R) a) (hsmulRight R (hsmulLeft R a₁ (d b₁)) b) =
      hsmulLeft R (hmul R a (twist (R := R) a₁)) (d (hmul R (twist (R := R) b₁) b)) -
        hsmulLeft R (hmul R a (hmul R a₁ b₁)) (d (twist (R := R) b)) := by
  have h1 : hsmulRight R (hsmulLeft R a₁ (d b₁)) b =
      hsmulLeft R (twist (R := R) a₁) (d (hmul R b₁ (twistInv (R := R) b))) -
        hsmulLeft R (hmul R a₁ b₁) (d b) := by
    rw [hsmulRight_hsmulLeft, eq_sub_of_add_eq' (hd b₁ (twistInv (R := R) b)).symm, hsmulLeft_sub,
      ← hmul_hsmulLeft_twist, ← hhom.map_twist, twist_twistInv]
  rw [h1, hsmulLeft_sub, hsmulLeft_hsmulLeft, hsmulLeft_hsmulLeft, twistInv_twist,
    ← hhom.map_twist, ← hhom.map_twist, ← hmul_twist, twist_twistInv]

private lemma tensorMap_diff_id_hmul (u v : A ⊗[R] H) :
    diffTensorId R H A Γ (hmul R u v) =
      hsmulLeft R u (diffTensorId R H A Γ v) + hsmulRight R (diffTensorId R H A Γ u) v :=
  TensorProduct.inductionOn u (fun _ _ ↦ TensorProduct.inductionOn v
    (fun _ _ ↦ by
      simp [diffTensorId, diff_hmul_apply, TensorProduct.add_tmul, hsmulLeft_self, hsmulRight_self])
    fun _ _ hv₁ hv₂ ↦ by
      rw [hmul_add, map_add, map_add, hsmulLeft_add, hsmulRight_add, hv₁, hv₂, add_add_add_comm])
    fun _ _ hu₁ hu₂ ↦ by
      rw [add_hmul, map_add, map_add, add_hsmulLeft, add_hsmulRight, hu₁, hu₂, add_add_add_comm]

private lemma right_coassoc_step_one (ϕ : Γ →ₗ[R] Γ ⊗[R] H)
    (hϕ : ∀ a b : A, ϕ (hsmulLeft R a (diff (R := R) (Γ := Γ) b)) =
      hsmulLeft R (coactRight (R := R) (C := H) a)
        (diffTensorId R H A Γ (coactRight (R := R) (C := H) b))) (u v : A ⊗[R] H) :
    (TensorProduct.assoc R Γ H H) ((TensorProduct.map ϕ (twistInv (R := R) (M := H)).toLinearMap)
        (hsmulLeft R u (diffTensorId R H A Γ v))) =
      hsmulLeft R ((TensorProduct.assoc R A H H) ((TensorProduct.map (coactRight (R := R) (C := H))
          (twistInv (R := R) (M := H)).toLinearMap) u))
        ((TensorProduct.map (diff (R := R) (A := A) (Γ := Γ)) LinearMap.id)
          ((TensorProduct.assoc R A H H) ((TensorProduct.map (coactRight (R := R) (C := H))
            (twistInv (R := R) (M := H)).toLinearMap) v))) := by
  have hassoc (p : A ⊗[R] H) (q : Γ ⊗[R] H) (h₁ h₂ : H) :
      (TensorProduct.assoc R Γ H H) (hsmulLeft R p q ⊗ₜ[R] hmul R h₁ h₂) =
        hsmulLeft R ((TensorProduct.assoc R A H H) (p ⊗ₜ[R] h₁))
          ((TensorProduct.assoc R Γ H H) (q ⊗ₜ[R] h₂)) :=
    TensorProduct.inductionOn p (fun _ _ ↦ TensorProduct.inductionOn q
      (fun _ _ ↦ by simp [hsmulLeft_self])
      fun _ _ hq₁ hq₂ ↦ by
        simp only [hsmulLeft_add, TensorProduct.add_tmul, map_add, hq₁, hq₂])
      fun _ _ hp₁ hp₂ ↦ by
        simp only [add_hsmulLeft, TensorProduct.add_tmul, map_add, hp₁, hp₂]
  have hdiff (w : A ⊗[R] H) (h : H) :
      (TensorProduct.assoc R Γ H H)
          ((TensorProduct.map (diff (R := R) (A := A) (Γ := Γ)) LinearMap.id) w ⊗ₜ[R] h) =
        (TensorProduct.map (diff (R := R) (A := A) (Γ := Γ)) LinearMap.id)
          ((TensorProduct.assoc R A H H) (w ⊗ₜ[R] h)) :=
    TensorProduct.inductionOn w (fun _ _ ↦ by simp)
      fun _ _ hw₁ hw₂ ↦ by simp only [map_add, TensorProduct.add_tmul, hw₁, hw₂]
  exact TensorProduct.inductionOn u (fun _ _ ↦ TensorProduct.inductionOn v
    (fun _ _ ↦ by
      simp only [TensorProduct.map_tmul, LinearEquiv.coe_coe, LinearMap.id_apply, diffTensorId,
        hsmulLeft_tmul, hsmulLeft_self, hϕ, ← hmul_twistInv]
      rw [hassoc, hdiff])
    fun _ _ hv₁ hv₂ ↦ by simp only [map_add, hsmulLeft_add, hv₁, hv₂])
    fun _ _ hu₁ hu₂ ↦ by simp only [map_add, add_hsmulLeft, hu₁, hu₂]

private lemma right_coassoc_step_diff (v : A ⊗[R] H) :
    (TensorProduct.map (diff (R := R) (A := A) (Γ := Γ)) LinearMap.id)
      ((TensorProduct.map (twistInv (R := R) (M := A)).toLinearMap (comul (R := R) (C := H))) v) =
      (TensorProduct.map (twistInv (R := R) (M := Γ)).toLinearMap (comul (R := R) (C := H)))
        (diffTensorId R H A Γ v) :=
  TensorProduct.inductionOn v (fun _ _ ↦ by simp [diffTensorId])
    fun _ _ hv₁ hv₂ ↦ by simp only [map_add, hv₁, hv₂]

private lemma right_coassoc_step_combine (u : A ⊗[R] H) (w : Γ ⊗[R] H) :
    hsmulLeft R ((TensorProduct.map (twistInv (R := R) (M := A)).toLinearMap
        (comul (R := R) (C := H))) u)
      ((TensorProduct.map (twistInv (R := R) (M := Γ)).toLinearMap (comul (R := R) (C := H))) w) =
      (TensorProduct.map (twistInv (R := R) (M := Γ)).toLinearMap (comul (R := R) (C := H)))
        (hsmulLeft R u w) :=
  TensorProduct.inductionOn u (fun _ _ ↦ TensorProduct.inductionOn w
    (fun _ _ ↦ by
      simp only [TensorProduct.map_tmul, LinearEquiv.coe_coe, hsmulLeft_tmul, hsmulLeft_self,
        ← comul_hmul, twistInv_hsmulLeft])
    fun _ _ hw₁ hw₂ ↦ by simp only [map_add, hsmulLeft_add, hw₁, hw₂])
    fun _ _ hu₁ hu₂ ↦ by simp only [map_add, add_hsmulLeft, hu₁, hu₂]

private lemma counit_rid_hsmulLeft (u : A ⊗[R] H) (w : Γ ⊗[R] H) :
    (TensorProduct.rid R Γ) ((TensorProduct.map LinearMap.id (counit (R := R) (C := H)))
        (hsmulLeft R u w)) =
      hsmulLeft R
        ((TensorProduct.rid R A) ((TensorProduct.map LinearMap.id (counit (R := R) (C := H))) u))
        ((TensorProduct.rid R Γ)
          ((TensorProduct.map LinearMap.id (counit (R := R) (C := H))) w)) :=
  TensorProduct.inductionOn u (fun _ _ ↦ TensorProduct.inductionOn w
    (fun _ _ ↦ by
      simp only [hsmulLeft_tmul, hsmulLeft_self, TensorProduct.map_tmul, LinearMap.id_apply,
        TensorProduct.rid_tmul, counit_hmul_apply, mul_smul, smul_hsmulLeft, hsmulLeft_smul]
      rw [smul_comm])
    fun _ _ hw₁ hw₂ ↦ by simp only [hsmulLeft_add, map_add, hw₁, hw₂])
    fun _ _ hu₁ hu₂ ↦ by simp only [add_hsmulLeft, map_add, hu₁, hu₂]

private lemma counit_rid_diff (v : A ⊗[R] H) :
    (TensorProduct.rid R Γ)
        ((TensorProduct.map LinearMap.id (counit (R := R) (C := H))) (diffTensorId R H A Γ v)) =
      diff (R := R) (Γ := Γ) ((TensorProduct.rid R A)
        ((TensorProduct.map LinearMap.id (counit (R := R) (C := H))) v)) :=
  TensorProduct.inductionOn v (fun _ _ ↦ by simp [diffTensorId])
    fun _ _ hv₁ hv₂ ↦ by simp only [map_add, hv₁, hv₂]

/-- Construct a `RightCovariantHomFODC` from `ϕ : Γ →ₗ[R] Γ ⊗[R] H` satisfying
`ϕ(a · db) = φ(a) · (d ⊗ id)(φ(b))`. -/
@[expose, instance_reducible]
def RightCovariantHomFODC.ofMap (ϕ : Γ →ₗ[R] Γ ⊗[R] H)
    (hϕ : ∀ a b : A, ϕ (hsmulLeft R a (diff (R := R) (Γ := Γ) b)) =
      hsmulLeft R (coactRight (R := R) (C := H) a)
        ((TensorProduct.map (diff (R := R) (A := A) (Γ := Γ)) LinearMap.id)
          (coactRight (R := R) (C := H) b))) : RightCovariantHomFODC R H A Γ where
  toHomModule := mΓ
  toHomFODC := hΓ
  coactRight := ϕ
  coactRight_twist := by
    have hD : IsHomMap (diffTensorId R H A Γ) := isHomMap_diff.tensorMap isHomMap_id
    apply HomFODC.linearMap_ext (A := A); intro a b
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [← twist_hsmulLeft, ← diff_twist_apply, hϕ, coactRight_twist_apply, coactRight_twist_apply,
      ← diffTensorId, hD.map_twist, twist_hsmulLeft, ← hϕ]; rfl
  hom_coassoc_right := by
    apply HomFODC.linearMap_ext (A := A); intro a b
    have hca := hom_coassoc_right_apply (R := R) (C := H) a
    have hcb := hom_coassoc_right_apply (R := R) (C := H) b
    simp only [LinearEquiv.coe_coe] at hca hcb
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hϕ]
    rw [← diffTensorId, right_coassoc_step_one ϕ hϕ, hca, hcb]
    simp only [right_coassoc_step_diff, right_coassoc_step_combine]
  counit_coactRight := by
    apply HomFODC.linearMap_ext (A := A); intro a b
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hϕ]
    rw [counit_rid_hsmulLeft, ← diffTensorId, counit_rid_diff, counit_coactRight_apply,
      counit_coactRight_apply, diff_twistInv_apply, twistInv_hsmulLeft]
  coactRight_bimul a b ω := by
    have hD : IsHomMap (diffTensorId R H A Γ) := isHomMap_diff.tensorMap isHomMap_id
    refine HomFODC.induction_on (R := R) (A := A) (p := fun x ↦
      ϕ (hsmulLeft R (twist (R := R) a) (hsmulRight R x b)) =
        hsmulLeft R (coactRight (R := R) (C := H) (twist (R := R) a))
          (hsmulRight R (ϕ x) (coactRight (R := R) (C := H) b))) ω (by simp) (fun a₁ b₁ ↦ ?_)
      fun x y hx hy ↦ by simp only [add_hsmulRight, hsmulLeft_add, map_add, hx, hy]
    rw [leibniz_bimul_aux (diff (R := R) (A := A) (Γ := Γ)) isHomMap_diff HomFODC.diff_hmul,
      map_sub, hϕ, hϕ, coactRight_hmul, coactRight_hmul, coactRight_hmul, coactRight_hmul,
      coactRight_twist_apply, coactRight_twist_apply, coactRight_twist_apply, ← diffTensorId,
      ← leibniz_bimul_aux _ hD tensorMap_diff_id_hmul, ← coactRight_twist_apply, ← hϕ]
  coactRight_diff a := by
    have hD : IsHomMap (diffTensorId R H A Γ) := isHomMap_diff.tensorMap isHomMap_id
    conv_lhs => rw [show diff (R := R) (Γ := Γ) a = hsmulLeft R (one (R := R) (A := A))
      (diff (R := R) (Γ := Γ) (twistInv (R := R) a)) by
        rw [diff_twistInv_apply, one_hsmulLeft_twistInv]]
    rw [hϕ, coactRight_one, ← one_tensorProduct, coactRight_twistInv_apply, ← diffTensorId,
      hD.map_twistInv, one_hsmulLeft_twistInv]

@[simp] theorem RightCovariantHomFODC.ofMap_coactRight (ϕ : Γ →ₗ[R] Γ ⊗[R] H)
    (hϕ : ∀ a b : A, ϕ (hsmulLeft R a (diff (R := R) (Γ := Γ) b)) =
      hsmulLeft R (coactRight (R := R) (C := H) a)
        ((TensorProduct.map (diff (R := R) (A := A) (Γ := Γ)) LinearMap.id)
          (coactRight (R := R) (C := H) b))) :
    (RightCovariantHomFODC.ofMap ϕ hϕ).coactRight = ϕ := rfl

end RightCovarianceCharacterization

section GenProjRHelpers

variable (R A Γ : Type*) [CommRing R] [AddCommGroup A] [Module R A] [MonoidalHomAlgebra R A]
  [AddCommGroup Γ] [Module R Γ] [HomModule R Γ] [HomFODC R A Γ]

private def genProjR : A ⊗[R] A →ₗ[R] Γ :=
  TensorProduct.lift (LinearMap.mk₂ R (fun a b ↦ hsmulLeft R a (diff (R := R) (Γ := Γ) b))
    (fun a₁ a₂ b ↦ add_hsmulLeft a₁ a₂ (diff b)) (fun r a b ↦ smul_hsmulLeft r a (diff b))
    (fun a b₁ b₂ ↦ by rw [map_add, hsmulLeft_add]) (fun r a b ↦ by rw [map_smul, hsmulLeft_smul]))

private lemma genProjR_surjective :
    Function.Surjective (genProjR R A Γ) := fun ω ↦ by
  obtain ⟨n, a, b, rfl⟩ := HomFODC.exists_fin_sum_eq (R := R) (A := A) (Γ := Γ) ω
  exact ⟨∑ i : Fin n, a i ⊗ₜ[R] b i, by simp [genProjR, map_sum]⟩

end GenProjRHelpers

section RightCovarianceCharacterizationRel

variable {R H A Γ : Type*} [CommRing R] [AddCommGroup H] [Module R H] [MonoidalHomBialgebra R H]
  [AddCommGroup A] [Module R A] [RightHomComoduleAlgebra R H A]
  [AddCommGroup Γ] [Module R Γ] [mΓ : HomModule R Γ] [hΓ : HomFODC R A Γ]

private def genRightCoactTarget : A ⊗[R] A →ₗ[R] Γ ⊗[R] H :=
  TensorProduct.lift (LinearMap.mk₂ R
    (fun a b ↦ hsmulLeft R (coactRight (R := R) (C := H) a)
      (diffTensorId R H A Γ (coactRight (R := R) (C := H) b)))
    (fun a₁ a₂ b ↦ by rw [map_add, add_hsmulLeft]) (fun r a b ↦ by rw [map_smul, smul_hsmulLeft])
    (fun a b₁ b₂ ↦ by rw [map_add, map_add, hsmulLeft_add])
    (fun r a b ↦ by rw [map_smul, map_smul, hsmulLeft_smul]))

private lemma exists_fin_tmul_sum' {M : Type*} [AddCommGroup M] [Module R M] (z : M ⊗[R] M) :
    ∃ (n : ℕ) (a b : Fin n → M), z = ∑ i : Fin n, a i ⊗ₜ[R] b i :=
  TensorProduct.inductionOn z (fun a b ↦ ⟨1, fun _ ↦ a, fun _ ↦ b, by simp⟩)
    fun _ _ ⟨m, a₁, b₁, h₁⟩ ⟨n, a₂, b₂, h₂⟩ ↦ ⟨m + n, Fin.append a₁ a₂, Fin.append b₁ b₂, by
      rw [h₁, h₂, Fin.sum_univ_add]; simp [Fin.append_left, Fin.append_right]⟩

private noncomputable def rightCoactOfRelCond
    (hrel : RightRelCondProp R H A Γ) : Γ →ₗ[R] Γ ⊗[R] H :=
  have hker : LinearMap.ker (genProjR R A Γ) ≤
      LinearMap.ker (genRightCoactTarget (R := R) (H := H) (A := A) (Γ := Γ)) := fun z hz ↦ by
    obtain ⟨n, a, b, rfl⟩ := exists_fin_tmul_sum' (R := R) z
    rw [LinearMap.mem_ker, map_sum] at hz ⊢
    simp only [genProjR, genRightCoactTarget, TensorProduct.lift.tmul, LinearMap.mk₂_apply] at hz ⊢
    exact hrel n a b hz
  (Submodule.liftQ _ _ hker).comp
    ((genProjR R A Γ).quotKerEquivOfSurjective (genProjR_surjective R A Γ)).symm.toLinearMap

private lemma rightCoactOfRelCond_hsmulLeft_diff (hrel : RightRelCondProp R H A Γ) (a b : A) :
    rightCoactOfRelCond hrel (hsmulLeft R a (diff (R := R) (Γ := Γ) b)) =
      hsmulLeft R (coactRight (R := R) (C := H) a)
        (diffTensorId R H A Γ (coactRight (R := R) (C := H) b)) := by
  have hsymm :
      ((genProjR R A Γ).quotKerEquivOfSurjective (genProjR_surjective R A Γ)).symm
          (hsmulLeft R a (diff (R := R) (Γ := Γ) b)) =
        (LinearMap.ker (genProjR R A Γ)).mkQ (a ⊗ₜ[R] b) := by
    apply ((genProjR R A Γ).quotKerEquivOfSurjective (genProjR_surjective R A Γ)).injective
    rw [LinearEquiv.apply_symm_apply, Submodule.mkQ_apply,
      LinearMap.quotKerEquivOfSurjective_apply_mk]
    rfl
  rw [rightCoactOfRelCond, LinearMap.comp_apply, LinearEquiv.coe_coe, hsymm]
  rfl

/-- Construct a `RightCovariantHomFODC` from the finite-sum relation condition. -/
@[instance_reducible] noncomputable def RightCovariantHomFODC.ofRelCond
    (hrel : ∀ (n : ℕ) (a b : Fin n → A),
      ∑ i : Fin n, hsmulLeft R (a i) (diff (R := R) (Γ := Γ) (b i)) = 0 →
      ∑ i : Fin n, hsmulLeft R (coactRight (R := R) (C := H) (a i))
        ((TensorProduct.map (diff (R := R) (A := A) (Γ := Γ)) LinearMap.id)
          (coactRight (R := R) (C := H) (b i))) = 0) : RightCovariantHomFODC R H A Γ :=
  RightCovariantHomFODC.ofMap (rightCoactOfRelCond hrel) (rightCoactOfRelCond_hsmulLeft_diff hrel)

/-- Action of `RightCovariantHomFODC.ofRelCond` on generators `a · db`. -/
theorem RightCovariantHomFODC.ofRelCond_coactRight_hsmulLeft_diff
    (hrel : ∀ (n : ℕ) (a b : Fin n → A),
      ∑ i : Fin n, hsmulLeft R (a i) (diff (R := R) (Γ := Γ) (b i)) = 0 →
      ∑ i : Fin n, hsmulLeft R (coactRight (R := R) (C := H) (a i))
        ((TensorProduct.map (diff (R := R) (A := A) (Γ := Γ)) LinearMap.id)
          (coactRight (R := R) (C := H) (b i))) = 0) (a b : A) :
    (RightCovariantHomFODC.ofRelCond hrel).coactRight (hsmulLeft R a (diff (R := R) (Γ := Γ) b)) =
      hsmulLeft R (coactRight (R := R) (C := H) a) ((TensorProduct.map
        (diff (R := R) (A := A) (Γ := Γ)) LinearMap.id) (coactRight (R := R) (C := H) b)) :=
  rightCoactOfRelCond_hsmulLeft_diff hrel a b

/-- Three-way characterization of right-covariance of an `(A, α)`-Hom-FODC `(Γ, γ)`:
(1) `IsRightCovariantHomFODC`, (2) Hom-linear `ϕ` on `a · db`, (3) finite-sum relation condition. -/
theorem rightCovariantHomFODC_tfae : List.TFAE [IsRightCovariantHomFODC R H A Γ,
    ∃ ϕ : Γ →ₗ[R] Γ ⊗[R] H, IsHomMap ϕ ∧ ∀ a b : A,
      ϕ (hsmulLeft R a (diff (R := R) (Γ := Γ) b)) =
        hsmulLeft R (coactRight (R := R) (C := H) a) ((TensorProduct.map
          (diff (R := R) (A := A) (Γ := Γ)) LinearMap.id) (coactRight (R := R) (C := H) b)),
    ∀ (n : ℕ) (a b : Fin n → A),
      ∑ i : Fin n, hsmulLeft R (a i) (diff (R := R) (Γ := Γ) (b i)) = 0 →
      ∑ i : Fin n, hsmulLeft R (coactRight (R := R) (C := H) (a i)) ((TensorProduct.map
        (diff (R := R) (A := A) (Γ := Γ)) LinearMap.id) (coactRight (R := R) (C := H) (b i))) =
        0] := by
  refine List.tfae_of_cycle (List.isChain_cons_cons.mpr ⟨?_, List.isChain_cons_cons.mpr
    ⟨?_, List.isChain_singleton _⟩⟩) ?_
  · rintro ⟨c, rfl, rfl⟩; let _ := c
    exact ⟨coactRight (R := R) (C := H) (M := Γ), isHomMap_coactRight, coactRight_hsmulLeft_diff⟩
  · rintro ⟨ϕ, _, hϕ⟩ n a b hsum
    rw [← Finset.sum_congr rfl fun i _ ↦ hϕ (a i) (b i), ← map_sum ϕ, hsum, map_zero]
  · intro hrel; exact ⟨RightCovariantHomFODC.ofRelCond hrel, rfl, rfl⟩

/-- Right-covariance of a `HomFODC` iff existence of a Hom-linear `ϕ` on generators `a · db`. -/
theorem isRightCovariantHomFODC_iff_exists_homMap : IsRightCovariantHomFODC R H A Γ ↔
    ∃ ϕ : Γ →ₗ[R] Γ ⊗[R] H, IsHomMap ϕ ∧ ∀ a b : A,
      ϕ (hsmulLeft R a (diff (R := R) (Γ := Γ) b)) =
        hsmulLeft R (coactRight (R := R) (C := H) a) ((TensorProduct.map
          (diff (R := R) (A := A) (Γ := Γ)) LinearMap.id) (coactRight (R := R) (C := H) b)) :=
  (rightCovariantHomFODC_tfae (R := R) (H := H) (A := A) (Γ := Γ)).out 1 2

/-- Right-covariance of a `HomFODC` is equivalent to the finite-sum relation condition. -/
theorem isRightCovariantHomFODC_iff_sum_eq_zero : IsRightCovariantHomFODC R H A Γ ↔
    ∀ (n : ℕ) (a b : Fin n → A),
      ∑ i : Fin n, hsmulLeft R (a i) (diff (R := R) (Γ := Γ) (b i)) = 0 →
      ∑ i : Fin n, hsmulLeft R (coactRight (R := R) (C := H) (a i)) ((TensorProduct.map
        (diff (R := R) (A := A) (Γ := Γ)) LinearMap.id) (coactRight (R := R) (C := H) (b i))) =
        0 :=
  (rightCovariantHomFODC_tfae (R := R) (H := H) (A := A) (Γ := Γ)).out 1 3

end RightCovarianceCharacterizationRel

/-! ### 2. Right-covariant Hopf-FODCs and right-invariant forms (`eta`) -/

/-- A right-covariant `(H, α)`-Hom-FODC over a monoidal Hom-Hopf algebra `(H, α)` is a
right-covariant Hom-FODC over `(H, α)` viewed as a right Hom-quantum space via `comul`. -/
abbrev RightCovariantHopfFODC (R H Γ : Type*) [CommRing R] [AddCommGroup H] [Module R H]
    [MonoidalHomHopfAlgebra R H] [AddCommGroup Γ] [Module R Γ] : Type _ :=
  RightCovariantHomFODC R H H Γ

/-- Predicate asserting that an `(H, α)`-Hom-FODC `(Γ, γ)` admits a right-covariant coaction over
`(H, α)`. -/
abbrev IsRightCovariantHopfFODC (R H Γ : Type*) [CommRing R] [AddCommGroup H] [Module R H]
    [MonoidalHomHopfAlgebra R H] [AddCommGroup Γ] [Module R Γ] [HomModule R Γ]
    [HomFODC R H Γ] : Prop :=
  IsRightCovariantHomFODC R H H Γ

/-- Definition 5.2 (eq. (5.18)): an `(H, α)`-Hom-FODC `(Γ, γ)` is right-covariant iff there exists a
Hom-linear map `ϕ : Γ →ₗ[R] Γ ⊗[R] H` satisfying `ϕ(h · dg) = Δ(h) · (d ⊗ id)(Δ(g))`. -/
theorem isRightCovariantHopfFODC_iff_exists_homMap {R H Γ : Type*} [CommRing R] [AddCommGroup H]
    [Module R H] [MonoidalHomHopfAlgebra R H] [AddCommGroup Γ] [Module R Γ] [HomModule R Γ]
    [HomFODC R H Γ] :
    IsRightCovariantHopfFODC R H Γ ↔
      ∃ ϕ : Γ →ₗ[R] Γ ⊗[R] H, IsHomMap ϕ ∧ ∀ h g : H,
        ϕ (hsmulLeft R h (diff (R := R) (Γ := Γ) g)) =
          hsmulLeft R (comul (R := R) (C := H) h)
            ((TensorProduct.map (diff (R := R) (A := H) (Γ := Γ)) LinearMap.id)
              (comul (R := R) (C := H) g)) := by
  simpa [IsRightCovariantHopfFODC, coactRight_self] using
    (isRightCovariantHomFODC_iff_exists_homMap (R := R) (H := H) (A := H) (Γ := Γ))

/-- Every right-covariant `(H, α)`-Hom-FODC is a right-covariant `(H, H)`-Hom-bimodule. Kept as an
explicit `def` (rather than a global `instance`) to avoid typeclass diamonds. -/
@[expose, instance_reducible] def rightCovariantBimoduleOfHopfFODC (R H Γ : Type*) [CommRing R]
    [AddCommGroup H] [Module R H] [MonoidalHomHopfAlgebra R H] [AddCommGroup Γ] [Module R Γ]
    [RightCovariantHopfFODC R H Γ] : RightCovariantBimodule R H Γ where
  toHomRightComodule := inferInstance
  toHomBimodule := inferInstance
  coactRight_hsmulLeft h ρ := by rw [coactRight_hsmulLeft_apply, coactRight_self]
  coactRight_hsmulRight ρ h := by rw [coactRight_hsmulRight_apply, coactRight_self]

/-- The `Γ`-valued right coinvariant projection `P_R = hract ∘ (id ⊗ antipode) ∘ coactRight` on a
right-covariant `(H, α)`-Hom-FODC. -/
@[expose] def projRightValHopf (R H Γ : Type*) [CommRing R] [AddCommGroup H] [Module R H]
    [MonoidalHomHopfAlgebra R H] [AddCommGroup Γ] [Module R Γ] [RightCovariantHopfFODC R H Γ] :
    Γ →ₗ[R] Γ :=
  @MonoidalHom.projRightVal R H Γ _ _ _ _ _ _ (rightCovariantBimoduleOfHopfFODC R H Γ)

/-- The coinvariant-valued projection `P_R : Γ →ₗ[R] rightCoinvariants R H Γ` on a right-covariant
`(H, α)`-Hom-FODC. -/
@[expose] def projRightHopf (R H Γ : Type*) [CommRing R] [AddCommGroup H] [Module R H]
    [MonoidalHomHopfAlgebra R H] [AddCommGroup Γ] [Module R Γ] [RightCovariantHopfFODC R H Γ] :
    Γ →ₗ[R] rightCoinvariants R H Γ :=
  @MonoidalHom.projRight R H Γ _ _ _ _ _ _ (rightCovariantBimoduleOfHopfFODC R H Γ)

section ProjRightHopfAPI

variable {R H Γ : Type*} [CommRing R] [AddCommGroup H] [Module R H] [MonoidalHomHopfAlgebra R H]
  [AddCommGroup Γ] [Module R Γ] [RightCovariantHopfFODC R H Γ]

theorem projRightValHopf_def (ρ : Γ) :
    projRightValHopf R H Γ ρ = (hract (R := R) (A := H) (M := Γ))
      ((TensorProduct.map LinearMap.id (antipode (R := R)))
        (coactRight (R := R) (C := H) ρ)) :=
  @MonoidalHom.projRightVal_def R H Γ _ _ _ _ _ _ (rightCovariantBimoduleOfHopfFODC R H Γ) ρ

@[simp] theorem coe_projRightHopf (ρ : Γ) :
    ((projRightHopf R H Γ ρ : rightCoinvariants R H Γ) : Γ) = projRightValHopf R H Γ ρ :=
  @MonoidalHom.coe_projRight R H Γ _ _ _ _ _ _ (rightCovariantBimoduleOfHopfFODC R H Γ) ρ

@[simp] theorem projRightHopf_coe (v : rightCoinvariants R H Γ) :
    projRightHopf R H Γ (v : Γ) = v :=
  @MonoidalHom.projRight_coe R H Γ _ _ _ _ _ _ (rightCovariantBimoduleOfHopfFODC R H Γ) v

theorem isHomMap_projRightValHopf : IsHomMap (projRightValHopf R H Γ) :=
  @MonoidalHom.isHomMap_projRightVal R H Γ _ _ _ _ _ _ (rightCovariantBimoduleOfHopfFODC R H Γ)

theorem isHomMap_projRightHopf : IsHomMap (projRightHopf R H Γ) :=
  @MonoidalHom.isHomMap_projRight R H Γ _ _ _ _ _ _ (rightCovariantBimoduleOfHopfFODC R H Γ)

@[simp] theorem projRightValHopf_twist (ρ : Γ) :
    projRightValHopf R H Γ (twist (R := R) ρ) = twist (R := R) (projRightValHopf R H Γ ρ) :=
  isHomMap_projRightValHopf.map_twist ρ

@[simp] theorem projRightValHopf_twistInv (ρ : Γ) :
    projRightValHopf R H Γ (twistInv (R := R) ρ) = twistInv (R := R) (projRightValHopf R H Γ ρ) :=
  isHomMap_projRightValHopf.map_twistInv ρ

@[simp] theorem projRightHopf_twist (ρ : Γ) :
    projRightHopf R H Γ (twist (R := R) ρ) = twist (R := R) (projRightHopf R H Γ ρ) :=
  isHomMap_projRightHopf.map_twist ρ

@[simp] theorem projRightHopf_twistInv (ρ : Γ) :
    projRightHopf R H Γ (twistInv (R := R) ρ) = twistInv (R := R) (projRightHopf R H Γ ρ) :=
  isHomMap_projRightHopf.map_twistInv ρ

theorem projRightValHopf_eq_self {ρ : Γ} (hρ : ρ ∈ rightCoinvariants R H Γ) :
    projRightValHopf R H Γ ρ = ρ :=
  @MonoidalHom.projRightVal_eq_self R H Γ _ _ _ _ _ _ (rightCovariantBimoduleOfHopfFODC R H Γ) ρ hρ

@[simp] theorem projRightValHopf_hsmulRight (ρ : Γ) (h : H) :
    projRightValHopf R H Γ (hsmulRight R ρ h) =
      counit (R := R) (C := H) h • twist (R := R) (projRightValHopf R H Γ ρ) :=
  @MonoidalHom.projRightVal_hsmulRight R H Γ _ _ _ _ _ _
    (rightCovariantBimoduleOfHopfFODC R H Γ) ρ h

@[simp] theorem projRightHopf_hsmulRight (ρ : Γ) (h : H) :
    projRightHopf R H Γ (hsmulRight R ρ h) =
      counit (R := R) (C := H) h • twist (R := R) (projRightHopf R H Γ ρ) :=
  @MonoidalHom.projRight_hsmulRight R H Γ _ _ _ _ _ _
    (rightCovariantBimoduleOfHopfFODC R H Γ) ρ h

@[simp] theorem reconstruct_right_hopf (ρ : Γ) :
    (hract (R := R) (A := H) (M := Γ))
      ((TensorProduct.map (projRightValHopf R H Γ) LinearMap.id)
        (coactRight (R := R) (C := H) ρ)) = ρ :=
  @MonoidalHom.reconstruct_right R H Γ _ _ _ _ _ _ (rightCovariantBimoduleOfHopfFODC R H Γ) ρ

theorem projRightValHopf_mem_rightCoinvariants (ρ : Γ) :
    projRightValHopf R H Γ ρ ∈ rightCoinvariants R H Γ :=
  @MonoidalHom.projRightVal_mem_rightCoinvariants R H Γ _ _ _ _ _ _
    (rightCovariantBimoduleOfHopfFODC R H Γ) ρ

@[simp] theorem projRightValHopf_hsmulLeft_projRightValHopf (h : H) (ρ : Γ) :
    projRightValHopf R H Γ (hsmulLeft R h (projRightValHopf R H Γ ρ)) =
      projRightValHopf R H Γ (hsmulLeft R h ρ) :=
  @MonoidalHom.projRightVal_hsmulLeft_projRightVal R H Γ _ _ _ _ _ _
    (rightCovariantBimoduleOfHopfFODC R H Γ) h ρ

/-- Induced left `H`-Hom-module structure (`h ▷ v = P_R(h · v)`) on `rightCoinvariants R H Γ`
for a right-covariant `(H, α)`-Hom-FODC. -/
instance instHomLeftModuleRightCoinvariantsHopf :
    HomLeftModule R H (rightCoinvariants R H Γ) :=
  @MonoidalHom.instHomLeftModuleRightCoinvariants R H Γ _ _ _ _ _ _
    (rightCovariantBimoduleOfHopfFODC R H Γ)

@[simp] theorem coe_hsmulLeft_rightCoinvariantsHopf (h : H) (v : rightCoinvariants R H Γ) :
    ((hsmulLeft R h v : rightCoinvariants R H Γ) : Γ) =
      projRightValHopf R H Γ (hsmulLeft R h (v : Γ)) :=
  @MonoidalHom.coe_hsmulLeft_rightCoinvariants R H Γ _ _ _ _ _ _
    (rightCovariantBimoduleOfHopfFODC R H Γ) h v

end ProjRightHopfAPI

/-- The right-invariant form map `η_Γ = P_R ∘ d : H →ₗ[R] rightCoinvariants R H Γ` of a
right-covariant `(H, α)`-Hom-FODC `(Γ, γ)`. -/
def eta (R H Γ : Type*) [CommRing R] [AddCommGroup H] [Module R H] [MonoidalHomHopfAlgebra R H]
    [AddCommGroup Γ] [Module R Γ] [RightCovariantHopfFODC R H Γ] :
    H →ₗ[R] rightCoinvariants R H Γ :=
  (projRightHopf R H Γ).comp (diff (R := R) (A := H) (Γ := Γ))

/-- The `Γ`-valued right-invariant form map `η_Γ : H →ₗ[R] Γ`. -/
def etaVal (R H Γ : Type*) [CommRing R] [AddCommGroup H] [Module R H] [MonoidalHomHopfAlgebra R H]
    [AddCommGroup Γ] [Module R Γ] [RightCovariantHopfFODC R H Γ] : H →ₗ[R] Γ :=
  (rightCoinvariants R H Γ).subtype.comp (eta R H Γ)

section EtaAPI

variable {R H Γ : Type*} [CommRing R] [AddCommGroup H] [Module R H] [MonoidalHomHopfAlgebra R H]
  [AddCommGroup Γ] [Module R Γ] [RightCovariantHopfFODC R H Γ]

theorem eta_def (h : H) : eta R H Γ h = projRightHopf R H Γ (diff (R := R) (Γ := Γ) h) := by rfl

theorem etaVal_def (h : H) :
    etaVal R H Γ h = projRightValHopf R H Γ (diff (R := R) (Γ := Γ) h) := by
  change ((projRightHopf R H Γ (diff (R := R) (Γ := Γ) h) : rightCoinvariants R H Γ) : Γ) = _
  rw [coe_projRightHopf]

@[simp] theorem coe_eta (h : H) :
    ((eta R H Γ h : rightCoinvariants R H Γ) : Γ) = etaVal R H Γ h := by rfl

theorem etaVal_mem_rightCoinvariants (h : H) : etaVal R H Γ h ∈ rightCoinvariants R H Γ :=
  (eta R H Γ h).2

@[simp] theorem projRightHopf_diff (h : H) :
    projRightHopf R H Γ (diff (R := R) (Γ := Γ) h) = eta R H Γ h := by rfl

@[simp] theorem projRightValHopf_diff (h : H) :
    projRightValHopf R H Γ (diff (R := R) (Γ := Γ) h) = etaVal R H Γ h := (etaVal_def h).symm

@[simp] theorem eta_one : eta R H Γ (one (R := R) (A := H)) = 0 := by simp [eta_def]
@[simp] theorem etaVal_one : etaVal R H Γ (one (R := R) (A := H)) = 0 := by simp [etaVal_def]
@[simp] theorem eta_bar (h : H) : eta R H Γ (bar R h) = eta R H Γ h := by
  rw [bar_def, map_sub, map_smul, eta_one, smul_zero, sub_zero]
@[simp] theorem etaVal_bar (h : H) : etaVal R H Γ (bar R h) = etaVal R H Γ h := by
  rw [bar_def, map_sub, map_smul, etaVal_one, smul_zero, sub_zero]

theorem isHomMap_eta : IsHomMap (eta R H Γ) := isHomMap_projRightHopf.comp isHomMap_diff
theorem isHomMap_etaVal : IsHomMap (etaVal R H Γ) := (isHomMap_subtype _).comp isHomMap_eta

@[simp] theorem eta_twist (h : H) : eta R H Γ (twist (R := R) h) = twist (R := R) (eta R H Γ h) :=
  isHomMap_eta.map_twist h
@[simp] theorem eta_twistInv (h : H) :
    eta R H Γ (twistInv (R := R) h) = twistInv (R := R) (eta R H Γ h) :=
  isHomMap_eta.map_twistInv h
@[simp] theorem etaVal_twist (h : H) :
    etaVal R H Γ (twist (R := R) h) = twist (R := R) (etaVal R H Γ h) :=
  isHomMap_etaVal.map_twist h
@[simp] theorem etaVal_twistInv (h : H) :
    etaVal R H Γ (twistInv (R := R) h) = twistInv (R := R) (etaVal R H Γ h) :=
  isHomMap_etaVal.map_twistInv h

/-- Right-invariant Maurer–Cartan formula: `η(h) = ∑ dh₁ · S(h₂)`. -/
theorem etaVal_eq_hract_diff_antipode (h : H) :
    etaVal R H Γ h = (hract (R := R) (A := H) (M := Γ))
      ((TensorProduct.map (diff (R := R) (Γ := Γ)) (antipode (R := R)))
        (comul (R := R) (C := H) h)) := by
  rw [etaVal_def, projRightValHopf_def, coactRight_diff_apply, coactRight_self,
    ← LinearMap.comp_apply (TensorProduct.map _ _), ← TensorProduct.map_comp,
    LinearMap.id_comp, LinearMap.comp_id]

/-- Right-invariant reconstruction of `diff`: `dh = ∑ η(h₁) · h₂`. -/
theorem diff_eq_hract_eta (h : H) :
    diff (R := R) (Γ := Γ) h = (hract (R := R) (A := H) (M := Γ))
      ((TensorProduct.map (etaVal R H Γ) LinearMap.id) (comul (R := R) (C := H) h)) := by
  have hrec := reconstruct_right_hopf (R := R) (H := H) (diff (R := R) (Γ := Γ) h)
  have hcomp : (projRightValHopf R H Γ).comp (diff (R := R) (Γ := Γ)) = etaVal R H Γ :=
    LinearMap.ext fun k ↦ (etaVal_def k).symm
  rw [coactRight_diff_apply, coactRight_self, ← LinearMap.comp_apply (TensorProduct.map _ _),
    ← TensorProduct.map_comp, LinearMap.id_comp, hcomp] at hrec
  exact hrec.symm

/-- Surjectivity onto right coinvariants: `η(H) = Γ^{coH}`. -/
theorem range_eta_eq_top : LinearMap.range (eta R H Γ) = ⊤ := by
  rw [eq_top_iff]
  rintro v -
  have hmem : (v : Γ) ∈ Submodule.span R
      {ω : Γ | ∃ a b : H, ω = hsmulRight R (diff (R := R) (Γ := Γ) a) b} := by
    rw [span_diff_hsmulRight_eq_top]; trivial
  have hproj : projRightHopf R H Γ (v : Γ) ∈ LinearMap.range (eta R H Γ) := by
    refine Submodule.span_induction (fun _ ⟨a, b, hab⟩ ↦ ?_) (by simp)
      (fun _ _ _ _ hx hy ↦ by rw [map_add]; exact add_mem hx hy)
      (fun r _ _ hx ↦ by rw [map_smul]; exact Submodule.smul_mem _ r hx) hmem
    rw [hab, projRightHopf_hsmulRight, projRightHopf_diff, ← eta_twist, ← map_smul]
    exact ⟨counit (R := R) (C := H) b • twist (R := R) a, rfl⟩
  simpa using hproj

/-- Range of `etaVal` inside `Γ` equals `rightCoinvariants R H Γ`. -/
theorem range_etaVal_eq_rightCoinvariants :
    LinearMap.range (etaVal R H Γ) = rightCoinvariants R H Γ := by
  ext x
  refine ⟨?_, fun hx ↦ ?_⟩
  · rintro ⟨h, rfl⟩; exact etaVal_mem_rightCoinvariants h
  · obtain ⟨h, hh⟩ := LinearMap.mem_range.mp
      ((range_eta_eq_top (R := R) (H := H) (Γ := Γ)).symm ▸
        Submodule.mem_top : (⟨x, hx⟩ : rightCoinvariants R H Γ) ∈ LinearMap.range (eta R H Γ))
    exact ⟨h, congrArg Subtype.val hh⟩

/-- Right spanning theorem: `Γ = η(H) · H`. -/
theorem span_etaVal_hsmulRight_eq_top :
    Submodule.span R {x : Γ | ∃ h g : H, x = hsmulRight R (etaVal R H Γ h) g} = ⊤ := by
  rw [eq_top_iff]
  rintro ρ -
  rw [← reconstruct_right_hopf (R := R) (H := H) ρ]
  induction coactRight (R := R) (C := H) ρ using TensorProduct.inductionOn with
  | tmul v g =>
    obtain ⟨h, hh⟩ := LinearMap.mem_range.mp
      ((range_eta_eq_top (R := R) (H := H) (Γ := Γ)).symm ▸
        Submodule.mem_top : projRightHopf R H Γ v ∈ LinearMap.range (eta R H Γ))
    have hval : projRightValHopf R H Γ v = etaVal R H Γ h := by
      rw [← coe_projRightHopf, ← hh, coe_eta]
    simp only [TensorProduct.map_tmul, LinearMap.id_apply, hract_tmul, hval]
    exact Submodule.subset_span ⟨h, g, rfl⟩
  | add _ _ hx hy => simp only [map_add]; exact add_mem hx hy

/-- Induced left action on `eta`: `h ▷ η(g) = η(h * bar g)` inside `rightCoinvariants R H Γ`. -/
theorem eta_hsmulLeft (h g : H) :
    hsmulLeft R h (eta R H Γ g) = eta R H Γ (hmul R h (bar R g)) := by
  apply Subtype.ext
  rw [coe_hsmulLeft_rightCoinvariantsHopf, coe_eta, coe_eta, etaVal_def,
    projRightValHopf_hsmulLeft_projRightValHopf]
  have hd : hsmulLeft R h (diff (R := R) (Γ := Γ) g) =
      diff (R := R) (Γ := Γ) (hmul R h g) - hsmulRight R (diff (R := R) (Γ := Γ) h) g :=
    eq_sub_of_add_eq (diff_hmul_apply h g).symm
  rw [hd, map_sub, projRightValHopf_hsmulRight, projRightValHopf_diff, projRightValHopf_diff,
    ← etaVal_twist, ← hmul_one h, ← map_smul (etaVal R H Γ), ← map_sub (etaVal R H Γ),
    ← hmul_smul, ← hmul_sub, ← bar_def]

/-- Projected left action on `etaVal`: `P_R(h · η(g)) = η(h * bar g)`. -/
theorem etaVal_hsmulLeft (h g : H) :
    projRightValHopf R H Γ (hsmulLeft R h (etaVal R H Γ g)) =
      etaVal R H Γ (hmul R h (bar R g)) := by
  have h1 := congrArg Subtype.val (eta_hsmulLeft (R := R) (H := H) (Γ := Γ) h g)
  simpa only [coe_hsmulLeft_rightCoinvariantsHopf, coe_eta] using h1

end EtaAPI

end Papers.arxiv_1905_10639
