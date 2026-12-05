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

public import Papers.arxiv_1905_10639.AdjointHomCoactions
public import Papers.arxiv_1905_10639.RightCovariantFODC

/-!
# Bicovariant First-Order Differential Calculi

Section 5.2 ("Bicovariant Hom-FODC", Definitions 5.3–5.4 and Lemma 5.6) of Serkan Karaçuha,
*Covariant Differential Calculus Over Monoidal Hom-Hopf Algebras* (`arXiv:1905.10639v1`), over any
commutative ring `R`:

1. **Bicovariant Hopf-FODCs and bicovariant Hom-bimodule structure** (`BicovariantHopfFODC`,
   `IsBicovariantHopfFODC`, `coactLeft_coactRight_hopfFODC`, `bicovariantBimoduleOfHopfFODC`).
2. **Coactions on left- and right-invariant forms** (`coactRight_omegaVal`,
   `coactRightCoinvariants_omega`, `coactLeft_etaVal`, `coactLeftCoinvariants_eta`).

## Source correspondence

- `main.tex` (`arXiv:1905.10639v1`), Section 5.2 (lines 647–714):
  - Definition 5.3 & Remark 5.4 (lines 649–658): `BicovariantHopfFODC`, `IsBicovariantHopfFODC`,
    `coactLeft_coactRight_hopfFODC`, `bicovariantBimoduleOfHopfFODC`.
  - Lemma 5.6 (`\label{coactions-on-left-right-inv-forms}`, lines 697–714):
    `coactRight_omegaVal`, `coactRightCoinvariants_omega`, `coactLeft_etaVal`,
    `coactLeftCoinvariants_eta`.

## Formalization notes

- **Lemma 5.5(2) / Lemma 5.6(2) (`main.tex:665, 700`)**: `coactLeft_etaVal` uses the repaired
  adjoint left Hom-coaction `adLeftCoact` from `AdjointHomCoactions.lean`.
-/

public section

namespace Papers.arxiv_1905_10639

open MonoidalHom
open scoped TensorProduct

/-! ### 3. Bicovariant Hopf-FODCs and bicovariant Hom-bimodule structure -/

/-- A bicovariant `(H, α)`-Hom-FODC over a monoidal Hom-Hopf algebra `(H, α)` is an
`(H, α)`-Hom-FODC equipped with both left-covariant and right-covariant Hom-coactions sharing the
underlying `HomFODC` structure. -/
class BicovariantHopfFODC (R H Γ : Type*) [CommRing R] [AddCommGroup H] [Module R H]
    [MonoidalHomHopfAlgebra R H] [AddCommGroup Γ] [Module R Γ] where
  /-- Underlying left-covariant `(H, α)`-Hom-FODC structure. -/
  toLeftCovariantHopfFODC : LeftCovariantHopfFODC R H Γ
  /-- Right `H`-Hom-coaction map `Γ →ₗ[R] Γ ⊗[R] H`. -/
  coactRight : Γ →ₗ[R] Γ ⊗[R] H
  coactRight_twist : let _ := toLeftCovariantHopfFODC.toHomModule
    coactRight.comp (twist (R := R) (M := Γ)).toLinearMap =
      (TensorProduct.map (twist (R := R) (M := Γ)).toLinearMap
        (twist (R := R) (M := H)).toLinearMap).comp coactRight
  hom_coassoc_right : let _ := toLeftCovariantHopfFODC.toHomModule
    (TensorProduct.assoc R Γ H H).toLinearMap.comp
        ((TensorProduct.map coactRight (twistInv (R := R) (M := H)).toLinearMap).comp
          coactRight) =
      (TensorProduct.map (twistInv (R := R) (M := Γ)).toLinearMap (comul (R := R))).comp
        coactRight
  counit_coactRight : let _ := toLeftCovariantHopfFODC.toHomModule
    (TensorProduct.rid R Γ).toLinearMap.comp
        ((TensorProduct.map .id (counit (R := R) (C := H))).comp coactRight) =
      (twistInv (R := R) (M := Γ)).toLinearMap
  coactRight_bimul : let _ := toLeftCovariantHopfFODC
    ∀ (a b : H) (ω : Γ),
      coactRight (hsmulLeft R (twist (R := R) a) (hsmulRight R ω b)) =
        hsmulLeft R (HomRightComodule.coactRight (R := R) (C := H) (twist (R := R) a))
          (hsmulRight R (coactRight ω) (HomRightComodule.coactRight (R := R) (C := H) b))
  coactRight_diff : let _ := toLeftCovariantHopfFODC
    ∀ (a : H), coactRight (diff (R := R) (Γ := Γ) a) =
      (TensorProduct.map (diff (R := R) (A := H) (Γ := Γ)) LinearMap.id)
        (HomRightComodule.coactRight (R := R) (C := H) a)

section BicovariantCoercions

variable {R H Γ : Type*} {_ : CommRing R} {_ : AddCommGroup H} {_ : Module R H}
  {_ : MonoidalHomHopfAlgebra R H} {_ : AddCommGroup Γ} {_ : Module R Γ}

instance instLeftCovariantHopfFODCOfBicovariant [h : BicovariantHopfFODC R H Γ] :
    LeftCovariantHopfFODC R H Γ := h.toLeftCovariantHopfFODC

instance instRightCovariantHopfFODCOfBicovariant [h : BicovariantHopfFODC R H Γ] :
    RightCovariantHopfFODC R H Γ where
  toHomRightComodule :=
    { toHomModule := h.toLeftCovariantHopfFODC.toHomModule
      coactRight := h.coactRight
      coactRight_twist := h.coactRight_twist
      hom_coassoc_right := h.hom_coassoc_right
      counit_coactRight := h.counit_coactRight }
  toHomFODC := h.toLeftCovariantHopfFODC.toHomFODC
  coactRight_bimul := h.coactRight_bimul
  coactRight_diff := h.coactRight_diff

end BicovariantCoercions

/-- Predicate asserting that an `(H, α)`-Hom-FODC `(Γ, γ)` is bicovariant (both left- and
right-covariant). -/
def IsBicovariantHopfFODC (R H Γ : Type*) [CommRing R] [AddCommGroup H] [Module R H]
    [MonoidalHomHopfAlgebra R H] [AddCommGroup Γ] [Module R Γ] [HomModule R Γ]
    [HomFODC R H Γ] : Prop :=
  IsLeftCovariantHopfFODC R H Γ ∧ IsRightCovariantHopfFODC R H Γ

section BicovariantHopfAPI

variable {R H Γ : Type*} [CommRing R] [AddCommGroup H] [Module R H] [MonoidalHomHopfAlgebra R H]
  [AddCommGroup Γ] [Module R Γ]

theorem isBicovariantHopfFODC_def [HomModule R Γ] [HomFODC R H Γ] :
    IsBicovariantHopfFODC R H Γ =
      (IsLeftCovariantHopfFODC R H Γ ∧ IsRightCovariantHopfFODC R H Γ) := by
  rfl

@[simp] theorem isBicovariantHopfFODC_iff [HomModule R Γ] [HomFODC R H Γ] :
    IsBicovariantHopfFODC R H Γ ↔
      IsLeftCovariantHopfFODC R H Γ ∧ IsRightCovariantHopfFODC R H Γ := by
  rfl

/-- Combine a `LeftCovariantHopfFODC` with a compatible right coaction `ϕ : Γ →ₗ[R] Γ ⊗[R] H`
satisfying `ϕ(h · dg) = Δ(h) · (d ⊗ id)(Δ(g))` into a `BicovariantHopfFODC`. -/
@[expose, instance_reducible]
def BicovariantHopfFODC.ofRightMap [hL : LeftCovariantHopfFODC R H Γ]
    (ϕ : Γ →ₗ[R] Γ ⊗[R] H)
    (hϕ : ∀ h g : H, ϕ (hsmulLeft R h (diff (R := R) (Γ := Γ) g)) =
      hsmulLeft R (comul (R := R) (C := H) h)
        ((TensorProduct.map (diff (R := R) (A := H) (Γ := Γ)) LinearMap.id)
          (comul (R := R) (C := H) g))) : BicovariantHopfFODC R H Γ :=
  let hR : RightCovariantHopfFODC R H Γ :=
    RightCovariantHomFODC.ofMap ϕ (by simpa only [coactRight_self] using hϕ)
  { toLeftCovariantHopfFODC := hL
    coactRight := hR.coactRight
    coactRight_twist := hR.coactRight_twist
    hom_coassoc_right := hR.hom_coassoc_right
    counit_coactRight := hR.counit_coactRight
    coactRight_bimul := hR.coactRight_bimul
    coactRight_diff := hR.coactRight_diff }

/-- Combine compatible `LeftCovariantHopfFODC` and `RightCovariantHopfFODC` structures into a
`BicovariantHopfFODC`. -/
@[expose, instance_reducible]
def BicovariantHopfFODC.ofLeftRight [hL : LeftCovariantHopfFODC R H Γ]
    (hR : RightCovariantHopfFODC R H Γ) (hm : hR.toHomModule = hL.toHomModule)
    (hf : hm ▸ hR.toHomFODC = hL.toHomFODC) : BicovariantHopfFODC R H Γ :=
  BicovariantHopfFODC.ofRightMap hR.coactRight fun h g ↦ by
    have hco := @coactRight_hsmulLeft_diff R H H Γ _ _ _ _ _ _ _ _ _ hR h g
    rw [coactRight_self] at hco
    have hgen : ∀ {m₁ m₂ : HomModule R Γ} (hm' : m₁ = m₂)
        {f₁ : @HomFODC R H Γ _ _ _ _ _ _ m₁} {f₂ : @HomFODC R H Γ _ _ _ _ _ _ m₂},
        hm' ▸ f₁ = f₂ → ∀ (P : ∀ (m : HomModule R Γ), @HomFODC R H Γ _ _ _ _ _ _ m → Prop),
        P m₁ f₁ → P m₂ f₂ := by
      rintro m _ rfl f _ rfl P hP; exact hP
    exact hgen hm hf (fun m f ↦ by
      let _ : HomModule R Γ := m
      let _ : HomFODC R H Γ := f
      exact hR.coactRight (hsmulLeft R h (diff (R := R) (Γ := Γ) g)) =
        hsmulLeft R (comul (R := R) (C := H) h)
          ((TensorProduct.map (diff (R := R) (Γ := Γ)) LinearMap.id)
            (comul (R := R) (C := H) g))) hco

/-- Remark 5.4 (`main.tex:652-656`): in any bicovariant `(H, α)`-Hom-FODC, the left and right
Hom-coactions commute via the monoidal associator `assoc R H Γ H`. -/
theorem coactLeft_coactRight_hopfFODC [BicovariantHopfFODC R H Γ] (ω : Γ) :
    (TensorProduct.map LinearMap.id (coactRight (R := R) (C := H)))
        (coactLeft (R := R) (C := H) ω) =
      (assoc R H Γ H) ((TensorProduct.map (coactLeft (R := R) (C := H)) LinearMap.id)
        (coactRight (R := R) (C := H) ω)) := by
  let B : (H ⊗[R] (H ⊗[R] H)) →ₗ[R] (H ⊗[R] (H ⊗[R] H)) →ₗ[R] H ⊗[R] (Γ ⊗[R] H) :=
    TensorProduct.curry ((hlact (R := R) (A := H ⊗[R] (H ⊗[R] H)) (M := H ⊗[R] (Γ ⊗[R] H))).comp
      (TensorProduct.map LinearMap.id
        (TensorProduct.map LinearMap.id
          (TensorProduct.map (diff (R := R) (A := H) (Γ := Γ)) LinearMap.id))))
  have hB_tmul (a b c x y z : H) :
      B (a ⊗ₜ[R] (b ⊗ₜ[R] c)) (x ⊗ₜ[R] (y ⊗ₜ[R] z)) =
        hmul R a x ⊗ₜ[R] (hsmulLeft R b (diff (R := R) (Γ := Γ) y) ⊗ₜ[R] hmul R c z) := by
    simp [B, hlact_tmul, hsmulLeft_tmul, hsmulLeft_self]
  refine HomFODC.induction_on (R := R) (A := H) (p := fun ω ↦
    (TensorProduct.map LinearMap.id (coactRight (R := R) (C := H)))
        (coactLeft (R := R) (C := H) ω) =
      (assoc R H Γ H) ((TensorProduct.map (coactLeft (R := R) (C := H)) LinearMap.id)
        (coactRight (R := R) (C := H) ω))) ω (by simp) (fun h g ↦ ?_)
    fun x y hx hy ↦ by simp only [map_add, hx, hy]
  have hL : (TensorProduct.map LinearMap.id (coactRight (R := R) (C := H)))
        (coactLeft (R := R) (C := H) (hsmulLeft R h (diff (R := R) (Γ := Γ) g))) =
      B ((TensorProduct.map LinearMap.id (comul (R := R))) (comul (R := R) h))
        ((TensorProduct.map LinearMap.id (comul (R := R))) (comul (R := R) g)) := by
    rw [coactLeft_hsmulLeft_diff, coactLeft_self]
    generalize comul (R := R) (C := H) h = ch; generalize comul (R := R) (C := H) g = cg
    induction ch using TensorProduct.inductionOn with
    | tmul h₁ h₂ => induction cg using TensorProduct.inductionOn with
      | tmul g₁ g₂ =>
        simp only [TensorProduct.map_tmul, LinearMap.id_apply, hsmulLeft_tmul, hsmulLeft_self,
          coactRight_hsmulLeft_diff, coactRight_self]
        generalize comul (R := R) (C := H) h₂ = ch₂; generalize comul (R := R) (C := H) g₂ = cg₂
        induction ch₂ using TensorProduct.inductionOn with
        | tmul _ _ => induction cg₂ using TensorProduct.inductionOn with
          | tmul _ _ => simp [hB_tmul, hsmulLeft_self]
          | add _ _ u v =>
            simp only [map_add, hsmulLeft_add, TensorProduct.tmul_add, u, v]
        | add _ _ u v =>
          simp only [add_hsmulLeft, TensorProduct.tmul_add, map_add, LinearMap.add_apply, u, v]
      | add _ _ u v => simp only [map_add, hsmulLeft_add, u, v]
    | add _ _ u v => simp only [add_hsmulLeft, map_add, LinearMap.add_apply, u, v]
  have hR : (assoc R H Γ H) ((TensorProduct.map (coactLeft (R := R) (C := H)) LinearMap.id)
        (coactRight (R := R) (C := H) (hsmulLeft R h (diff (R := R) (Γ := Γ) g)))) =
      B ((assoc R H H H) ((TensorProduct.map (comul (R := R)) LinearMap.id) (comul (R := R) h)))
        ((assoc R H H H) ((TensorProduct.map (comul (R := R)) LinearMap.id) (comul (R := R) g))) :=
    by
    rw [coactRight_hsmulLeft_diff, coactRight_self]
    generalize comul (R := R) (C := H) h = ch; generalize comul (R := R) (C := H) g = cg
    induction ch using TensorProduct.inductionOn with
    | tmul h₁ h₂ => induction cg using TensorProduct.inductionOn with
      | tmul g₁ g₂ =>
        simp only [TensorProduct.map_tmul, LinearMap.id_apply, hsmulLeft_tmul, hsmulLeft_self,
          coactLeft_hsmulLeft_diff, coactLeft_self]
        generalize comul (R := R) (C := H) h₁ = ch₁; generalize comul (R := R) (C := H) g₁ = cg₁
        induction ch₁ using TensorProduct.inductionOn with
        | tmul _ _ => induction cg₁ using TensorProduct.inductionOn with
          | tmul _ _ =>
            simp [hB_tmul, assoc_tmul, ← twistInv_def, hsmulLeft_self, hmul_twist, hmul_twistInv]
          | add _ _ u v =>
            simp only [map_add, hsmulLeft_add, TensorProduct.add_tmul, u, v]
        | add _ _ u v =>
          simp only [add_hsmulLeft, TensorProduct.add_tmul, map_add, LinearMap.add_apply, u, v]
      | add _ _ u v => simp only [map_add, hsmulLeft_add, u, v]
    | add _ _ u v => simp only [add_hsmulLeft, map_add, LinearMap.add_apply, u, v]
  have hch := DFunLike.congr_fun (hom_coassoc_left_assoc (R := R) (C := H) (M := H)) h
  have hcg := DFunLike.congr_fun (hom_coassoc_left_assoc (R := R) (C := H) (M := H)) g
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, coactLeft_self] at hch hcg
  rw [hL, hR, hch, hcg]

end BicovariantHopfAPI

/-- Remark 5.4: every bicovariant `(H, α)`-Hom-FODC is a bicovariant `(H, H)`-Hom-bimodule. Kept as
an explicit `def` (rather than a global `instance`) to avoid typeclass diamonds. -/
@[expose, instance_reducible] def bicovariantBimoduleOfHopfFODC (R H Γ : Type*) [CommRing R]
    [AddCommGroup H] [Module R H] [MonoidalHomHopfAlgebra R H] [AddCommGroup Γ] [Module R Γ]
    [h : BicovariantHopfFODC R H Γ] : BicovariantBimodule R H Γ where
  toLeftCovariantBimodule := leftCovariantBimoduleOfHopfFODC R H Γ
  coactRight := h.coactRight
  coactRight_twist := h.coactRight_twist
  hom_coassoc_right := h.hom_coassoc_right
  counit_coactRight := h.counit_coactRight
  coactRight_hsmulLeft a ρ := by
    change coactRight (R := R) (C := H) (hsmulLeft R a ρ) = _
    rw [coactRight_hsmulLeft_apply, coactRight_self]; rfl
  coactRight_hsmulRight ρ a := by
    change coactRight (R := R) (C := H) (hsmulRight R ρ a) = _
    rw [coactRight_hsmulRight_apply, coactRight_self]; rfl
  coactLeft_coactRight := coactLeft_coactRight_hopfFODC

/-! ### 5. Lemma 5.6 and bicovariance of the universal Hopf-FODC `Ω¹(H)` -/

private def coactRightOmegaE (R H Γ : Type*) [CommRing R] [AddCommGroup H] [Module R H]
    [MonoidalHomHopfAlgebra R H] [AddCommGroup Γ] [Module R Γ] [HomModule R Γ] [HomFODC R H Γ] :
    H ⊗[R] (H ⊗[R] (H ⊗[R] H)) →ₗ[R] Γ ⊗[R] H :=
  (TensorProduct.map
    ((hlact (R := R) (A := H) (M := Γ)).comp
      (TensorProduct.map (antipode (R := R) (H := H)) (diff (R := R) (Γ := Γ))))
    ((mul (R := R) (A := H)).comp
      (TensorProduct.map (antipode (R := R) (H := H)) LinearMap.id))).comp
    ((TensorProduct.assoc R (H ⊗[R] H) H H).toLinearMap.comp
      ((TensorProduct.map (TensorProduct.comm R H (H ⊗[R] H)).toLinearMap LinearMap.id).comp
        ((TensorProduct.assoc R H (H ⊗[R] H) H).symm.toLinearMap.comp
          (TensorProduct.map LinearMap.id (TensorProduct.assoc R H H H).symm.toLinearMap))))

private lemma coactRightOmegaE_tmul (R H Γ : Type*) [CommRing R] [AddCommGroup H] [Module R H]
    [MonoidalHomHopfAlgebra R H] [AddCommGroup Γ] [Module R Γ] [HomModule R Γ] [HomFODC R H Γ]
    (a b c d : H) :
    coactRightOmegaE R H Γ (a ⊗ₜ[R] (b ⊗ₜ[R] (c ⊗ₜ[R] d))) =
      hsmulLeft R (antipode (R := R) b) (diff (R := R) (Γ := Γ) c) ⊗ₜ[R]
        hmul R (antipode (R := R) a) d := by
  simp [coactRightOmegaE, hlact_tmul, hmul_def]

private def coactLeftEtaE (R H Γ : Type*) [CommRing R] [AddCommGroup H] [Module R H]
    [MonoidalHomHopfAlgebra R H] [AddCommGroup Γ] [Module R Γ] [HomModule R Γ] [HomFODC R H Γ] :
    H ⊗[R] (H ⊗[R] (H ⊗[R] H)) →ₗ[R] H ⊗[R] Γ :=
  (TensorProduct.map
    ((mul (R := R) (A := H)).comp
      (TensorProduct.map LinearMap.id (antipode (R := R) (H := H))))
    ((hract (R := R) (A := H) (M := Γ)).comp
      (TensorProduct.map (diff (R := R) (Γ := Γ)) (antipode (R := R) (H := H))))).comp
    ((TensorProduct.assoc R H H (H ⊗[R] H)).symm.toLinearMap.comp
      ((TensorProduct.map LinearMap.id (TensorProduct.comm R (H ⊗[R] H) H).toLinearMap).comp
        (TensorProduct.map LinearMap.id (TensorProduct.assoc R H H H).symm.toLinearMap)))

private lemma coactLeftEtaE_tmul (R H Γ : Type*) [CommRing R] [AddCommGroup H] [Module R H]
    [MonoidalHomHopfAlgebra R H] [AddCommGroup Γ] [Module R Γ] [HomModule R Γ] [HomFODC R H Γ]
    (a b c d : H) :
    coactLeftEtaE R H Γ (a ⊗ₜ[R] (b ⊗ₜ[R] (c ⊗ₜ[R] d))) =
      hmul R a (antipode (R := R) d) ⊗ₜ[R]
        hsmulRight R (diff (R := R) (Γ := Γ) b) (antipode (R := R) c) := by
  simp [coactLeftEtaE, hract_tmul, hmul_def]

section Lemma56

variable {R H Γ : Type*} [CommRing R] [AddCommGroup H] [Module R H] [MonoidalHomHopfAlgebra R H]
  [AddCommGroup Γ] [Module R Γ] [BicovariantHopfFODC R H Γ]

/-- Lemma 5.6(1) (`main.tex:699`): `ϕ_R(ω(h)) = (ω ⊗ id)(adRightCoact h)`. -/
theorem coactRight_omegaVal (h : H) :
    coactRight (R := R) (C := H) (omegaVal R H Γ h) =
      (TensorProduct.map (omegaVal R H Γ) LinearMap.id) (adRightCoact R H h) := by
  have hL : coactRight (R := R) (C := H) (omegaVal R H Γ h) =
      coactRightOmegaE R H Γ ((TensorProduct.assoc R H H (H ⊗[R] H))
        ((TensorProduct.map (comul (R := R)) (comul (R := R))) (comul (R := R) h))) := by
    rw [omegaVal_eq_hlact_antipode_diff]
    induction comul (R := R) (C := H) h using TensorProduct.inductionOn with
    | tmul h₁ h₂ =>
      simp only [TensorProduct.map_tmul, hlact_tmul, coactRight_hsmulLeft_diff, coactRight_self,
        comul_antipode]
      induction comul (R := R) (C := H) h₁ using TensorProduct.inductionOn with
      | tmul _ _ => induction comul (R := R) (C := H) h₂ using TensorProduct.inductionOn with
        | tmul _ _ => simp [coactRightOmegaE_tmul, hsmulLeft_self]
        | add _ _ u v => simp only [map_add, hsmulLeft_add, TensorProduct.tmul_add, u, v]
      | add _ _ u v => simp only [map_add, add_hsmulLeft, TensorProduct.add_tmul, u, v]
    | add _ _ u v => simp only [map_add, u, v]
  have hR : (TensorProduct.map (omegaVal R H Γ) LinearMap.id) (adRightCoact R H h) =
      coactRightOmegaE R H Γ
        ((TensorProduct.map LinearMap.id (TensorProduct.assoc R H H H).toLinearMap)
        ((TensorProduct.assoc R H (H ⊗[R] H) H)
          ((TensorProduct.map ((TensorProduct.map LinearMap.id
            ((TensorProduct.map (twist (R := R) (M := H)).toLinearMap
              (twist (R := R) (M := H)).toLinearMap).comp (comul (R := R)))).comp (comul (R := R)))
            (twistInv (R := R) (M := H)).toLinearMap) (comul (R := R) h)))) := by
    rw [adRightCoact_def]
    induction comul (R := R) (C := H) h using TensorProduct.inductionOn with
    | tmul h₁ h₂ =>
      simp only [TensorProduct.map_tmul, LinearMap.comp_apply, LinearEquiv.coe_coe]
      induction comul (R := R) (C := H) h₁ using TensorProduct.inductionOn with
      | tmul _ h₁₂ =>
        simp only [TensorProduct.map_tmul, LinearMap.comp_apply, LinearMap.id_apply,
          adRightFromThree_tmul, omegaVal_eq_hlact_antipode_diff,
          (isHomMap_comul (R := R) (C := H)).map_twist]
        induction comul (R := R) (C := H) h₁₂ using TensorProduct.inductionOn with
        | tmul _ _ =>
          simp [coactRightOmegaE_tmul, hlact_tmul, twist_hsmulLeft]
        | add _ _ u v =>
          simp only [map_add, TensorProduct.add_tmul, TensorProduct.tmul_add, u, v]
      | add _ _ u v => simp only [TensorProduct.add_tmul, map_add, u, v]
    | add _ _ u v => simp only [map_add, u, v]
  rw [hL, hR, coiter4_eq h]

/-- Coinvariant-valued Lemma 5.6(1):
`coactRightCoinvariants (ω(h)) = (ω ⊗ id)(adRightCoact h)`. -/
theorem coactRightCoinvariants_omega (h : H) :
    @MonoidalHom.coactRightCoinvariants R H Γ _ _ _ _ _ _
        (bicovariantBimoduleOfHopfFODC R H Γ) (omega R H Γ h) =
      (TensorProduct.map (omega R H Γ) LinearMap.id) (adRightCoact R H h) := by
  let _ : BicovariantBimodule R H Γ := bicovariantBimoduleOfHopfFODC R H Γ
  have hsub := congrArg (TensorProduct.map (projLeft R H Γ) (LinearMap.id (R := R) (M := H)))
    (map_subtype_coactRightCoinvariants (R := R) (H := H) (M := Γ) (omega R H Γ h))
  have hproj_id : (projLeft R H Γ).comp (leftCoinvariants R H Γ).subtype = LinearMap.id :=
    LinearMap.ext fun u ↦ projLeft_coe u
  rw [← LinearMap.comp_apply (TensorProduct.map _ _), ← TensorProduct.map_comp, hproj_id,
    LinearMap.id_comp, TensorProduct.map_id, LinearMap.id_apply] at hsub
  change coactRightCoinvariants R H Γ (omega R H Γ h) = _
  rw [hsub, coe_omega, coactRight_omegaVal, ← LinearMap.comp_apply (TensorProduct.map _ _),
    ← TensorProduct.map_comp, LinearMap.id_comp]
  congr 2
  ext k
  simp only [LinearMap.comp_apply, ← coe_omega, projLeft_coe]

/-- Lemma 5.6(2) (`main.tex:700`, with repaired `adLeftCoact`):
`ϕ_L(η(h)) = (id ⊗ η)(adLeftCoact h)`. -/
theorem coactLeft_etaVal (h : H) :
    coactLeft (R := R) (C := H) (etaVal R H Γ h) =
      (TensorProduct.map LinearMap.id (etaVal R H Γ)) (adLeftCoact R H h) := by
  have hL : coactLeft (R := R) (C := H) (etaVal R H Γ h) =
      coactLeftEtaE R H Γ ((TensorProduct.assoc R H H (H ⊗[R] H))
        ((TensorProduct.map (comul (R := R)) (comul (R := R))) (comul (R := R) h))) := by
    rw [etaVal_eq_hract_diff_antipode]
    induction comul (R := R) (C := H) h using TensorProduct.inductionOn with
    | tmul h₁ h₂ =>
      simp only [TensorProduct.map_tmul, hract_tmul, coactLeft_hsmulRight_apply,
        coactLeft_diff_apply, coactLeft_self, comul_antipode]
      induction comul (R := R) (C := H) h₁ using TensorProduct.inductionOn with
      | tmul _ _ => induction comul (R := R) (C := H) h₂ using TensorProduct.inductionOn with
        | tmul _ _ => simp [coactLeftEtaE_tmul, hsmulRight_self]
        | add _ _ u v => simp only [map_add, hsmulRight_add, TensorProduct.tmul_add, u, v]
      | add _ _ u v => simp only [map_add, add_hsmulRight, TensorProduct.add_tmul, u, v]
    | add _ _ u v => simp only [map_add, u, v]
  have hR : (TensorProduct.map LinearMap.id (etaVal R H Γ)) (adLeftCoact R H h) =
      coactLeftEtaE R H Γ
        ((TensorProduct.map LinearMap.id (TensorProduct.assoc R H H H).toLinearMap)
        ((TensorProduct.assoc R H (H ⊗[R] H) H)
          ((TensorProduct.map ((TensorProduct.map LinearMap.id
            ((TensorProduct.map (twist (R := R) (M := H)).toLinearMap
              (twist (R := R) (M := H)).toLinearMap).comp (comul (R := R)))).comp (comul (R := R)))
            (twistInv (R := R) (M := H)).toLinearMap) (comul (R := R) h)))) := by
    rw [adLeftCoact_def]
    induction comul (R := R) (C := H) h using TensorProduct.inductionOn with
    | tmul h₁ h₂ =>
      simp only [TensorProduct.map_tmul, LinearMap.comp_apply, LinearEquiv.coe_coe]
      induction comul (R := R) (C := H) h₁ using TensorProduct.inductionOn with
      | tmul _ h₁₂ =>
        simp only [TensorProduct.map_tmul, LinearMap.comp_apply, LinearMap.id_apply,
          adLeftFromThree_tmul, etaVal_eq_hract_diff_antipode,
          (isHomMap_comul (R := R) (C := H)).map_twist]
        induction comul (R := R) (C := H) h₁₂ using TensorProduct.inductionOn with
        | tmul _ _ =>
          simp [coactLeftEtaE_tmul, hract_tmul, twist_hsmulRight]
        | add _ _ u v =>
          simp only [map_add, TensorProduct.add_tmul, TensorProduct.tmul_add, u, v]
      | add _ _ u v => simp only [TensorProduct.add_tmul, map_add, u, v]
    | add _ _ u v => simp only [map_add, u, v]
  rw [hL, hR, coiter4_eq h]

/-- Coinvariant-valued Lemma 5.6(2):
`coactLeftCoinvariants (η(h)) = (id ⊗ η)(adLeftCoact h)`. -/
theorem coactLeftCoinvariants_eta (h : H) :
    @MonoidalHom.coactLeftCoinvariants R H Γ _ _ _ _ _ _
        (bicovariantBimoduleOfHopfFODC R H Γ) (eta R H Γ h) =
      (TensorProduct.map LinearMap.id (eta R H Γ)) (adLeftCoact R H h) := by
  let _ : BicovariantBimodule R H Γ := bicovariantBimoduleOfHopfFODC R H Γ
  have hsub := congrArg (TensorProduct.map (LinearMap.id (R := R) (M := H)) (projRight R H Γ))
    (map_subtype_coactLeftCoinvariants (R := R) (H := H) (M := Γ) (eta R H Γ h))
  have hproj_id : (projRight R H Γ).comp (rightCoinvariants R H Γ).subtype = LinearMap.id :=
    LinearMap.ext fun u ↦ projRight_coe u
  rw [← LinearMap.comp_apply (TensorProduct.map _ _), ← TensorProduct.map_comp, LinearMap.id_comp,
    hproj_id, TensorProduct.map_id, LinearMap.id_apply] at hsub
  change coactLeftCoinvariants R H Γ (eta R H Γ h) = _
  rw [hsub, coe_eta, coactLeft_etaVal, ← LinearMap.comp_apply (TensorProduct.map _ _),
    ← TensorProduct.map_comp, LinearMap.id_comp]
  congr 2
  ext k
  simp only [LinearMap.comp_apply, ← coe_eta, projRight_coe]

end Lemma56

end Papers.arxiv_1905_10639
