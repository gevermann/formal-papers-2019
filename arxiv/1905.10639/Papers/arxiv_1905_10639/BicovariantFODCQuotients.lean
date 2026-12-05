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

public import Papers.arxiv_1905_10639.BicovariantFODC
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Bicovariance of `Ω¹(H)` and Quotient Characterization (Proposition 5.7)

Remainder of Section 5.2 of Serkan Karaçuha, *Covariant Differential Calculus Over Monoidal Hom-Hopf
Algebras* (`arXiv:1905.10639v1`), over any commutative ring `R`:

1. **Bicovariance of the universal Hopf-FODC `Ω¹(H)`**: `UniversalHopfFODC.coactRightMap`,
   `UniversalHopfFODC.coactRightMap_hsmulLeft_diff`, `instBicovariantHopfFODCUniversalHopfFODC`,
   `coactRight_universalHopfFODC_univOmega`.
2. **Characterization of bicovariant Hopf-FODCs via `adRightCoact`-invariance of `ℛ_Γ`
   (Proposition 5.7)**: `adRightCoact_mem_range_of_bicovariant`, `bicovariantHopfFODCQuotient`,
   `isRightCovariantHopfFODC_iff_adRightCoact_invariant`,
   `isBicovariantHopfFODC_iff_adRightCoact_invariant`.

## Source correspondence

- `main.tex` (`arXiv:1905.10639v1`), Section 5.2 (lines 715–719):
  - `instBicovariantHopfFODCUniversalHopfFODC`, `coactRight_universalHopfFODC_univOmega`,
    `adRightCoact_mem_range_of_bicovariant`, `bicovariantHopfFODCQuotient`,
    `isRightCovariantHopfFODC_iff_adRightCoact_invariant`,
    `isBicovariantHopfFODC_iff_adRightCoact_invariant`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_1905_10639

open MonoidalHom
open scoped TensorProduct

/-- Right Hom-coaction map `Ω¹(H) →ₗ[R] Ω¹(H) ⊗[R] H` sending `g ⊗ k ↦ Δ(g) · (ω ⊗ id)(Ad_R(k))`. -/
def UniversalHopfFODC.coactRightMap (R H : Type*) [CommRing R] [AddCommGroup H] [Module R H]
    [MonoidalHomHopfAlgebra R H] :
    UniversalHopfFODC R H →ₗ[R] UniversalHopfFODC R H ⊗[R] H :=
  ((hlact (R := R) (A := H ⊗[R] H) (M := UniversalHopfFODC R H ⊗[R] H)).comp
    (TensorProduct.map (comul (R := R) (C := H))
      ((TensorProduct.map (univOmegaMap R H) LinearMap.id).comp
        ((adRightCoact R H).comp (KerCounit R H).subtype)))).comp
    (UniversalHopfFODC.toKerTensor R H).toLinearMap

private def coactRightUnivDiffF (R H : Type*) [CommRing R] [AddCommGroup H] [Module R H]
    [MonoidalHomHopfAlgebra R H] :
    H ⊗[R] (H ⊗[R] (H ⊗[R] (H ⊗[R] H))) →ₗ[R] UniversalHopfFODC R H ⊗[R] H :=
  let swap3 : H ⊗[R] (H ⊗[R] H) →ₗ[R] H ⊗[R] (H ⊗[R] H) :=
    (TensorProduct.assoc R H H H).toLinearMap.comp
      ((TensorProduct.map (TensorProduct.comm R H H).toLinearMap LinearMap.id).comp
        (TensorProduct.assoc R H H H).symm.toLinearMap)
  let reorder : H ⊗[R] (H ⊗[R] (H ⊗[R] (H ⊗[R] H))) →ₗ[R]
      (H ⊗[R] H) ⊗[R] ((H ⊗[R] H) ⊗[R] H) :=
    (TensorProduct.assoc R H H ((H ⊗[R] H) ⊗[R] H)).symm.toLinearMap.comp
      ((TensorProduct.map LinearMap.id
        ((TensorProduct.map LinearMap.id (TensorProduct.assoc R H H H).symm.toLinearMap).comp
          ((TensorProduct.assoc R H H (H ⊗[R] H)).toLinearMap.comp
            ((TensorProduct.map (TensorProduct.comm R H H).toLinearMap LinearMap.id).comp
              (TensorProduct.assoc R H H (H ⊗[R] H)).symm.toLinearMap)))).comp
        (TensorProduct.map LinearMap.id (TensorProduct.map LinearMap.id swap3)))
  (TensorProduct.map
    ((hlact (R := R) (A := H) (M := UniversalHopfFODC R H)).comp
      (TensorProduct.map LinearMap.id
        ((univOmegaMap R H).comp (twist (R := R) (M := H)).toLinearMap)))
    ((mul (R := R) (A := H)).comp
      (TensorProduct.map
        ((mul (R := R) (A := H)).comp
          (TensorProduct.map (twistInv (R := R) (M := H)).toLinearMap
            (antipode (R := R) (H := H))))
        LinearMap.id))).comp reorder

private lemma coactRightUnivDiffF_tmul (R H : Type*) [CommRing R] [AddCommGroup H] [Module R H]
    [MonoidalHomHopfAlgebra R H] (a b' c d e : H) :
    coactRightUnivDiffF R H (a ⊗ₜ[R] (b' ⊗ₜ[R] (c ⊗ₜ[R] (d ⊗ₜ[R] e)))) =
      hsmulLeft R a (univOmega R H (twist (R := R) d)) ⊗ₜ[R]
        hmul R (hmul R (twistInv (R := R) b') (antipode (R := R) c)) e := by
  simp [coactRightUnivDiffF, hlact_tmul, hmul_def]

section UniversalBicovariantAPI

variable {R H : Type*} [CommRing R] [AddCommGroup H] [Module R H] [MonoidalHomHopfAlgebra R H]

private lemma univ_toTensor_injective : Function.Injective (UniversalHopfFODC.toTensor R H) := by
  let leftInv : H ⊗[R] H →ₗ[R] UniversalHopfFODC R H :=
    (UniversalHopfFODC.ofKerTensor R H).toLinearMap.comp
      (TensorProduct.map LinearMap.id ((barLinearMap R H).codRestrict _ bar_mem_kerCounit))
  refine Function.LeftInverse.injective (g := leftInv) fun x ↦ ?_
  induction x using UniversalHopfFODC.induction_on with
  | tmul g k =>
    simp only [leftInv, UniversalHopfFODC.toTensor_ofKerTensor_tmul, LinearMap.comp_apply,
      TensorProduct.map_tmul, LinearMap.id_apply, LinearEquiv.coe_coe]
    congr 2; ext
    exact bar_eq_self_of_counit_eq_zero (LinearMap.mem_ker.mp k.2)
  | add _ _ hx hy => simp only [map_add, hx, hy]

private lemma coactRightMap_univTmulBar (g h : H) :
    UniversalHopfFODC.coactRightMap R H (univTmulBar R g h) =
      hsmulLeft R (comul (R := R) (C := H) g)
        ((TensorProduct.map (univOmegaMap R H) LinearMap.id) (adRightCoact R H h)) := by
  have heq : univTmulBar R g h =
      UniversalHopfFODC.ofKerTensor R H (g ⊗ₜ[R] ⟨bar R h, bar_mem_kerCounit h⟩) := by
    apply univ_toTensor_injective; simp
  rw [heq]
  simp only [UniversalHopfFODC.coactRightMap, LinearMap.comp_apply, LinearEquiv.coe_coe,
    UniversalHopfFODC.toKerTensor_ofKerTensor, TensorProduct.map_tmul, Submodule.subtype_apply,
    hlact_tmul]
  rw [bar_def, map_sub, map_smul, adRightCoact_one, map_sub, map_smul, TensorProduct.map_tmul,
    univOmegaMap_apply, univOmega_one, TensorProduct.zero_tmul, smul_zero, sub_zero]

private lemma coactRightMap_univDiff (b : H) :
    UniversalHopfFODC.coactRightMap R H (univDiff R H b) =
      (TensorProduct.map (univDiff R H) LinearMap.id) (comul (R := R) (C := H) b) := by
  let tw := (twist (R := R) (M := H)).toLinearMap
  let twi := (twistInv (R := R) (M := H)).toLinearMap
  have hL : UniversalHopfFODC.coactRightMap R H (univDiff R H b) =
      coactRightUnivDiffF R H ((TensorProduct.map LinearMap.id (TensorProduct.map LinearMap.id
        (TensorProduct.assoc R H H H).toLinearMap))
        ((TensorProduct.assoc R H H ((H ⊗[R] H) ⊗[R] H))
          ((TensorProduct.map (comul (R := R))
            ((TensorProduct.map (comul (R := R)) LinearMap.id).comp (comul (R := R))))
            (comul (R := R) b)))) := by
    rw [univDiff_eq_hlact_univOmega]
    induction comul (R := R) (C := H) b using TensorProduct.inductionOn with
    | tmul b₁ b₂ =>
      simp only [TensorProduct.map_tmul, LinearMap.comp_apply, LinearMap.id_apply, hlact_tmul,
        univOmegaMap_apply, hsmulLeft_univOmega, coactRightMap_univTmulBar]
      rw [adRightCoact_def]
      induction comul (R := R) (C := H) b₁ using TensorProduct.inductionOn with
      | tmul x y => induction comul (R := R) (C := H) b₂ using TensorProduct.inductionOn with
        | tmul p q =>
          simp only [TensorProduct.map_tmul, LinearMap.id_apply, LinearEquiv.coe_coe]
          induction comul (R := R) (C := H) p using TensorProduct.inductionOn with
          | tmul r s =>
            simp only [adRightFromThree_tmul, TensorProduct.map_tmul, univOmegaMap_apply,
              LinearMap.id_apply, LinearEquiv.coe_coe, hsmulLeft_tmul, hsmulLeft_self,
              TensorProduct.assoc_tmul, coactRightUnivDiffF_tmul]
            congr 1
            simpa only [twist_twistInv] using
              hom_assoc (R := R) (twistInv (R := R) y) (antipode (R := R) r)
                (twistInv (R := R) q)
          | add _ _ u v =>
            simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add, hsmulLeft_add, u, v]
        | add _ _ u v =>
          simp only [TensorProduct.tmul_add, map_add, hsmulLeft_add, u, v]
      | add _ _ u v => simp only [TensorProduct.add_tmul, add_hsmulLeft, map_add, u, v]
    | add _ _ u v => simp only [map_add, u, v]
  let putTwib₂ : (H ⊗[R] (H ⊗[R] H)) ⊗[R] H →ₗ[R] H ⊗[R] (H ⊗[R] (H ⊗[R] H)) :=
    (TensorProduct.map LinearMap.id (TensorProduct.assoc R H H H).toLinearMap).comp
      (TensorProduct.assoc R H (H ⊗[R] H) H).toLinearMap
  have hput_tmul (a b' c d : H) :
      putTwib₂ ((a ⊗ₜ[R] (b' ⊗ₜ[R] c)) ⊗ₜ[R] d) = a ⊗ₜ[R] (b' ⊗ₜ[R] (c ⊗ₜ[R] d)) := rfl
  let f3 : H →ₗ[R] H ⊗[R] (H ⊗[R] H) :=
    (TensorProduct.map (tw.comp tw) (TensorProduct.map tw LinearMap.id)).comp
      ((TensorProduct.assoc R H H H).toLinearMap.comp
        ((TensorProduct.map (comul (R := R)) LinearMap.id).comp (comul (R := R))))
  have hf3_eq (y : H) :
      (TensorProduct.map tw (TensorProduct.map tw tw))
        ((TensorProduct.map LinearMap.id (comul (R := R))) (comul (R := R) y)) = f3 y := by
    rw [coassoc3_left y]
    dsimp only [f3, LinearMap.comp_apply]
    induction comul (R := R) (C := H) y using TensorProduct.inductionOn with
    | tmul y₁ y₂ =>
      simp only [TensorProduct.map_tmul, LinearMap.comp_apply, LinearEquiv.coe_coe]
      induction comul (R := R) (C := H) y₁ using TensorProduct.inductionOn with
      | tmul y₁₁ y₁₂ =>
        simp only [TensorProduct.map_tmul, LinearMap.comp_apply, LinearEquiv.coe_coe,
          LinearMap.id_apply, TensorProduct.assoc_tmul, tw, twist_twistInv]
      | add _ _ u v => simp only [TensorProduct.add_tmul, map_add, u, v]
    | add _ _ u v => simp only [map_add, u, v]
  have h5 : (TensorProduct.map LinearMap.id (TensorProduct.map LinearMap.id
        (TensorProduct.assoc R H H H).toLinearMap))
      ((TensorProduct.assoc R H H ((H ⊗[R] H) ⊗[R] H))
        ((TensorProduct.map (comul (R := R))
          ((TensorProduct.map (comul (R := R)) LinearMap.id).comp (comul (R := R))))
          (comul (R := R) b))) =
      (TensorProduct.map LinearMap.id putTwib₂)
        ((TensorProduct.assoc R H (H ⊗[R] (H ⊗[R] H)) H)
          ((TensorProduct.map ((TensorProduct.map LinearMap.id f3).comp (comul (R := R))) twi)
            (comul (R := R) b))) := by
    have h4 := congrArg (TensorProduct.map LinearMap.id (TensorProduct.map LinearMap.id
      ((TensorProduct.assoc R H H H).toLinearMap.comp
        (TensorProduct.map (comul (R := R) (C := H)) LinearMap.id)))) (coiter4_eq (R := R) b)
    have h4L : (TensorProduct.map LinearMap.id (TensorProduct.map LinearMap.id
        ((TensorProduct.assoc R H H H).toLinearMap.comp
          (TensorProduct.map (comul (R := R)) LinearMap.id))))
        ((TensorProduct.assoc R H H (H ⊗[R] H))
          ((TensorProduct.map (comul (R := R)) (comul (R := R))) (comul (R := R) b))) =
        (TensorProduct.map LinearMap.id (TensorProduct.map LinearMap.id
          (TensorProduct.assoc R H H H).toLinearMap))
        ((TensorProduct.assoc R H H ((H ⊗[R] H) ⊗[R] H))
          ((TensorProduct.map (comul (R := R))
            ((TensorProduct.map (comul (R := R)) LinearMap.id).comp (comul (R := R))))
            (comul (R := R) b))) := by
      induction comul (R := R) (C := H) b using TensorProduct.inductionOn with
      | tmul b₁ b₂ =>
        simp only [TensorProduct.map_tmul, LinearMap.comp_apply]
        induction comul (R := R) (C := H) b₁ using TensorProduct.inductionOn with
        | tmul _ _ => induction comul (R := R) (C := H) b₂ using TensorProduct.inductionOn with
          | tmul p _ =>
            simp only [TensorProduct.map_tmul, LinearMap.comp_apply, LinearMap.id_apply,
              TensorProduct.assoc_tmul]
          | add _ _ u v => simp only [TensorProduct.tmul_add, map_add, u, v]
        | add _ _ u v => simp only [TensorProduct.add_tmul, map_add, u, v]
      | add _ _ u v => simp only [map_add, u, v]
    rw [← h4L, h4]
    clear h4 h4L
    induction comul (R := R) (C := H) b using TensorProduct.inductionOn with
    | tmul b₁ b₂ =>
      simp only [TensorProduct.map_tmul, LinearMap.comp_apply, LinearEquiv.coe_coe]
      induction comul (R := R) (C := H) b₁ using TensorProduct.inductionOn with
      | tmul x y =>
        simp only [TensorProduct.map_tmul, LinearMap.comp_apply, LinearEquiv.coe_coe,
          LinearMap.id_apply, TensorProduct.assoc_tmul, ← hf3_eq y]
        induction comul (R := R) (C := H) y using TensorProduct.inductionOn with
        | tmul y₁ y₂ =>
          simp only [TensorProduct.map_tmul, LinearMap.id_apply]
          have hcw : comul (R := R) (C := H) (twist (R := R) y₂) =
              (TensorProduct.map tw tw) (comul (R := R) y₂) :=
            (isHomMap_comul (R := R) (C := H)).map_twist y₂
          rw [TensorProduct.assoc_tmul]
          simp only [TensorProduct.map_tmul, LinearMap.comp_apply, LinearMap.id_apply,
            LinearEquiv.coe_coe, hcw]
          induction comul (R := R) (C := H) y₂ using TensorProduct.inductionOn with
          | tmul _ _ => simp [hput_tmul, tw, twi]
          | add _ _ u v =>
            simp only [TensorProduct.tmul_add, TensorProduct.add_tmul, map_add, u, v]
        | add _ _ u v =>
          simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add, u, v]
      | add _ _ u v => simp only [TensorProduct.add_tmul, map_add, u, v]
    | add _ _ u v => simp only [map_add, u, v]
  rw [hL, h5]
  clear hL h5
  induction comul (R := R) (C := H) b using TensorProduct.inductionOn with
  | tmul b₁ b₂ =>
    simp only [TensorProduct.map_tmul, LinearMap.comp_apply, LinearMap.id_apply,
      univDiff_eq_hlact_univOmega]
    induction comul (R := R) (C := H) b₁ using TensorProduct.inductionOn with
    | tmul b₁₁ b₁₂ =>
      simp only [TensorProduct.map_tmul, LinearMap.id_apply,
        TensorProduct.assoc_tmul, hlact_tmul, univOmegaMap_apply]
      have hmid (w : H ⊗[R] H) :
          coactRightUnivDiffF R H (b₁₁ ⊗ₜ[R] putTwib₂ ((TensorProduct.map (tw.comp tw)
            (TensorProduct.map tw LinearMap.id)
              ((TensorProduct.assoc R H H H) ((TensorProduct.map (comul (R := R)) LinearMap.id) w)))
            ⊗ₜ[R] twi b₂)) =
          hsmulLeft R b₁₁ (univOmega R H (twist (R := R)
            ((TensorProduct.lid R H) ((TensorProduct.map (counit (R := R)) LinearMap.id) w)))) ⊗ₜ[R]
            b₂ := by
        induction w using TensorProduct.inductionOn with
        | tmul p q =>
          simp only [TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.lid_tmul]
          have hconv : (mul (R := R)) ((TensorProduct.map LinearMap.id (antipode (R := R)))
              (comul (R := R) p)) = counit (R := R) p • one (R := R) := by
            simpa only [convMul_apply, convOne_apply] using
              DFunLike.congr_fun (convMul_id_antipode (R := R) (H := H)) p
          have hcp (cp : H ⊗[R] H) :
              coactRightUnivDiffF R H (b₁₁ ⊗ₜ[R] putTwib₂ ((TensorProduct.map (tw.comp tw)
                (TensorProduct.map tw LinearMap.id) ((TensorProduct.assoc R H H H)
                  (cp ⊗ₜ[R] q))) ⊗ₜ[R] twi b₂)) =
              hsmulLeft R b₁₁ (univOmega R H (twist (R := R) q)) ⊗ₜ[R]
                hmul R (twist (R := R) ((mul (R := R))
                  ((TensorProduct.map LinearMap.id (antipode (R := R))) cp)))
                  (twistInv (R := R) b₂) := by
            induction cp using TensorProduct.inductionOn with
            | tmul _ _ =>
              simp [TensorProduct.assoc_tmul, hput_tmul, coactRightUnivDiffF_tmul, tw, twi,
                ← hmul_def, hmul_twist]
            | add _ _ u v =>
              simp only [TensorProduct.add_tmul, map_add, TensorProduct.tmul_add, add_hmul, u, v]
          rw [hcp (comul (R := R) p), hconv]
          simp [map_smul, smul_hmul, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
            hsmulLeft_smul]
        | add _ _ u v =>
          simp only [TensorProduct.add_tmul, map_add, TensorProduct.tmul_add, univOmega_add,
            hsmulLeft_add, u, v]
      have hl := DFunLike.congr_fun (MonoidalHomCoalgebra.counit_comul_left (R := R) (C := H)) b₁₂
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hl
      have h_eq := hmid (comul (R := R) b₁₂)
      simp only [f3, LinearMap.comp_apply] at h_eq ⊢
      rw [hl, twist_twistInv] at h_eq
      exact h_eq
    | add _ _ u v => simp only [TensorProduct.add_tmul, map_add, u, v]
  | add _ _ u v => simp only [map_add, u, v]

/-- Right-covariance generator relation for `UniversalHopfFODC.coactRightMap`. -/
theorem UniversalHopfFODC.coactRightMap_hsmulLeft_diff (a b : H) :
    UniversalHopfFODC.coactRightMap R H
        (hsmulLeft R a (diff (R := R) (Γ := UniversalHopfFODC R H) b)) =
      hsmulLeft R (comul (R := R) (C := H) a)
        ((TensorProduct.map (diff (R := R) (A := H) (Γ := UniversalHopfFODC R H)) LinearMap.id)
          (comul (R := R) (C := H) b)) := by
  rw [diff_universalHopfFODC, ← coactRightMap_univDiff b]
  have hact (x : UniversalHopfFODC R H) :
      UniversalHopfFODC.coactRightMap R H (hsmulLeft R a x) =
        hsmulLeft R (comul (R := R) (C := H) a) (UniversalHopfFODC.coactRightMap R H x) := by
    induction x using UniversalHopfFODC.induction_on with
    | tmul g k =>
      have hk : bar R (k : H) = (k : H) :=
        bar_eq_self_of_counit_eq_zero (LinearMap.mem_ker.mp k.2)
      have hgk : UniversalHopfFODC.ofKerTensor R H (g ⊗ₜ[R] k) = univTmulBar R g (k : H) := by
        apply univ_toTensor_injective; simp [hk]
      rw [hgk, ← hsmulLeft_univOmega, hsmulLeft_hsmulLeft_univOmega, hsmulLeft_univOmega,
        hsmulLeft_univOmega, coactRightMap_univTmulBar, coactRightMap_univTmulBar, comul_hmul,
        (isHomMap_comul (R := R) (C := H)).map_twistInv, adRightCoact_twist_apply]
      have hD : IsHomMap (TensorProduct.map (univOmegaMap R H) (LinearMap.id (R := R) (M := H))) :=
        ((isHomMap_iff _).mpr fun g ↦ by
          simp only [univOmegaMap_apply, univOmega_twist]).tensorMap isHomMap_id
      rw [hD.map_twist, ← hsmulLeft_hsmulLeft]
    | add _ _ u v => simp only [hsmulLeft_add, map_add, u, v]
  exact hact (univDiff R H b)

/-- The universal Hom-FODC `Ω¹(H)` is a bicovariant `(H, α)`-Hom-FODC (`main.tex:718`). -/
instance instBicovariantHopfFODCUniversalHopfFODC :
    BicovariantHopfFODC R H (UniversalHopfFODC R H) :=
  BicovariantHopfFODC.ofRightMap (UniversalHopfFODC.coactRightMap R H)
    UniversalHopfFODC.coactRightMap_hsmulLeft_diff

/-- Explicit right coaction on `univOmega R H h`: `ϕ_R(ω(h)) = (ω ⊗ id)(adRightCoact h)`. -/
theorem coactRight_universalHopfFODC_univOmega (h : H) :
    coactRight (R := R) (C := H) (univOmega R H h) =
      (TensorProduct.map (univOmegaMap R H) LinearMap.id) (adRightCoact R H h) := by
  rw [← omegaVal_universalHopfFODC, coactRight_omegaVal]
  congr 2; exact LinearMap.ext fun k ↦ by rw [omegaVal_universalHopfFODC, univOmegaMap_apply]

end UniversalBicovariantAPI

/-! ### 6. Proposition 5.7: Characterization of bicovariant Hopf-FODCs via `adRightCoact` -/

section Proposition57

private lemma ker_tensorProduct_map_id_of_surjective {R H M N : Type*} [CommRing R]
    [AddCommGroup H] [Module R H] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {f : M →ₗ[R] N} (hf : Function.Surjective f)
    {z : M ⊗[R] H} (hz : TensorProduct.map f (LinearMap.id : H →ₗ[R] H) z = 0) :
    z ∈ LinearMap.range (TensorProduct.map (LinearMap.ker f).subtype (LinearMap.id : H →ₗ[R] H)) :=
  let I := LinearMap.ker f
  let S : Submodule R (M ⊗[R] H) :=
    LinearMap.range (TensorProduct.map I.subtype (LinearMap.id : H →ₗ[R] H))
  let e : (M ⧸ I) ≃ₗ[R] N := f.quotKerEquivOfSurjective hf
  let mkQ_fun (h : H) : M ⧸ I →ₗ[R] (M ⊗[R] H) ⧸ S :=
    I.liftQ (S.mkQ.comp ((TensorProduct.mk R M H).flip h)) fun m hm ↦ by
      simp only [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.flip_apply,
        TensorProduct.mk_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact ⟨⟨m, hm⟩ ⊗ₜ[R] h, rfl⟩
  let inv₁ : (M ⧸ I) ⊗[R] H →ₗ[R] (M ⊗[R] H) ⧸ S := TensorProduct.lift
    { toFun := fun q ↦
        { toFun := fun h ↦ mkQ_fun h q
          map_add' := fun a b ↦ Submodule.Quotient.induction_on I q fun m ↦ by
            change S.mkQ (m ⊗ₜ[R] (a + b)) = S.mkQ (m ⊗ₜ[R] a) + S.mkQ (m ⊗ₜ[R] b)
            rw [TensorProduct.tmul_add, map_add]
          map_smul' := fun c a ↦ Submodule.Quotient.induction_on I q fun m ↦ by
            change S.mkQ (m ⊗ₜ[R] (c • a)) = c • S.mkQ (m ⊗ₜ[R] a)
            rw [TensorProduct.tmul_smul, map_smul] }
      map_add' := fun q₁ q₂ ↦ LinearMap.ext fun h ↦ map_add (mkQ_fun h) q₁ q₂
      map_smul' := fun c q ↦ LinearMap.ext fun h ↦ map_smul (mkQ_fun h) c q }
  let inv : N ⊗[R] H →ₗ[R] (M ⊗[R] H) ⧸ S :=
    inv₁.comp (TensorProduct.congr e.symm (LinearEquiv.refl R H)).toLinearMap
  have hinv (w : M ⊗[R] H) :
      inv (TensorProduct.map f (LinearMap.id : H →ₗ[R] H) w) = S.mkQ w := by
    induction w using TensorProduct.inductionOn with
    | tmul m h =>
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

variable {R H : Type*} [CommRing R] [AddCommGroup H] [Module R H] [MonoidalHomHopfAlgebra R H]

private lemma counit_adRightCoact_left (r : H) :
    (TensorProduct.lid R H) ((TensorProduct.map (counit (R := R) (C := H)) LinearMap.id)
      (adRightCoact R H r)) = counit (R := R) (C := H) r • one (R := R) (A := H) := by
  rw [adRightCoact_def]
  have h1 (w : H ⊗[R] H) :
      (TensorProduct.lid R H) ((TensorProduct.map (counit (R := R)) LinearMap.id)
        (adRightFromThree R H ((TensorProduct.map (comul (R := R))
          (twistInv (R := R) (M := H)).toLinearMap) w))) =
      twistInv (R := R) ((mul (R := R)) ((TensorProduct.map (antipode (R := R)) LinearMap.id) w)) :=
    by
    induction w using TensorProduct.inductionOn with
    | tmul a b =>
      simp only [TensorProduct.map_tmul, LinearEquiv.coe_coe, LinearMap.id_apply]
      have hr := DFunLike.congr_fun (MonoidalHomCoalgebra.counit_comul_right (R := R) (C := H)) a
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hr
      have hinner (ca : H ⊗[R] H) :
          (TensorProduct.lid R H) ((TensorProduct.map (counit (R := R)) LinearMap.id)
            (adRightFromThree R H (ca ⊗ₜ[R] twistInv (R := R) b))) =
          hmul R (antipode (R := R) ((TensorProduct.rid R H)
            ((TensorProduct.map LinearMap.id (counit (R := R))) ca))) (twistInv (R := R) b) := by
        induction ca using TensorProduct.inductionOn with
        | tmul _ _ =>
          simp [adRightFromThree_tmul, smul_hmul]
        | add _ _ u v => simp only [TensorProduct.add_tmul, map_add, add_hmul, u, v]
      rw [hinner (comul (R := R) a), hr, antipode_twistInv_apply, ← hmul_def, ← hmul_twistInv]
    | add _ _ u v => simp only [map_add, u, v]
  have hcu := DFunLike.congr_fun (convMul_antipode_id (R := R) (H := H)) r
  simp only [convMul_apply, convOne_apply] at hcu
  rw [h1 (comul (R := R) r), hcu, map_smul, twistInv_one]

private lemma adRightCoact_eq_bar_of_counit_eq_zero {r : H}
    (hr : counit (R := R) (C := H) r = 0) :
    (TensorProduct.map (barLinearMap R H) (LinearMap.id (R := R) (M := H))) (adRightCoact R H r) =
      adRightCoact R H r := by
  have hdiff (z : H ⊗[R] H) :
      (TensorProduct.map (barLinearMap R H) (LinearMap.id (R := R) (M := H))) z =
        z - one (R := R) (A := H) ⊗ₜ[R]
          ((TensorProduct.lid R H) ((TensorProduct.map (counit (R := R)) LinearMap.id) z)) := by
    induction z using TensorProduct.inductionOn with
    | tmul _ _ => simp [bar_def, TensorProduct.sub_tmul, TensorProduct.smul_tmul]
    | add _ _ u v => simp only [map_add, TensorProduct.tmul_add, u, v]; abel
  rw [hdiff, counit_adRightCoact_left, hr, zero_smul, TensorProduct.tmul_zero, sub_zero]

/-- Proposition 5.7 (forward direction): in a bicovariant `(H, α)`-Hom-FODC, the associated right
Hom-ideal `ℛ_Γ` is `adRightCoact`-invariant. -/
theorem adRightCoact_mem_range_of_bicovariant {Γ : Type*} [AddCommGroup Γ] [Module R Γ]
    [BicovariantHopfFODC R H Γ] {r : H} (hr : r ∈ associatedRightHomIdeal R H Γ) :
    adRightCoact R H r ∈
      LinearMap.range (TensorProduct.map (associatedRightHomIdeal R H Γ).subtype
        (LinearMap.id (R := R) (M := H))) := by
  have hrc : counit (R := R) (C := H) r = 0 := ((mem_associatedRightHomIdeal_iff r).mp hr).1
  have hrω : omega R H Γ r = 0 := ((mem_associatedRightHomIdeal_iff r).mp hr).2
  let ωKer : KerCounit R H →ₗ[R] leftCoinvariants R H Γ :=
    (omega R H Γ).comp (KerCounit R H).subtype
  have hωKer_surj : Function.Surjective ωKer := fun u ↦ by
    obtain ⟨h, hh⟩ := LinearMap.mem_range.mp
      ((range_omega_eq_top (R := R) (H := H) (Γ := Γ)).symm ▸ Submodule.mem_top :
        u ∈ LinearMap.range (omega R H Γ))
    exact ⟨⟨bar R h, bar_mem_kerCounit h⟩, by simp [ωKer, hh]⟩
  let barKer : H →ₗ[R] KerCounit R H := (barLinearMap R H).codRestrict _ bar_mem_kerCounit
  let w : KerCounit R H ⊗[R] H :=
    (TensorProduct.map barKer (LinearMap.id (R := R) (M := H))) (adRightCoact R H r)
  have hw_sub :
      (TensorProduct.map (KerCounit R H).subtype LinearMap.id) w = adRightCoact R H r := by
    dsimp [w]
    rw [← LinearMap.comp_apply (TensorProduct.map _ _), ← TensorProduct.map_comp, LinearMap.id_comp]
    exact adRightCoact_eq_bar_of_counit_eq_zero hrc
  have hw_zero : (TensorProduct.map ωKer (LinearMap.id (R := R) (M := H))) w = 0 := by
    dsimp [w]
    rw [← LinearMap.comp_apply (TensorProduct.map _ _), ← TensorProduct.map_comp, LinearMap.id_comp]
    have hcomp : ωKer.comp barKer = omega R H Γ := LinearMap.ext fun k ↦ by
      change omega R H Γ (bar R k) = omega R H Γ k
      rw [bar_def, map_sub, map_smul, omega_one, smul_zero, sub_zero]
    rw [hcomp, ← coactRightCoinvariants_omega, hrω, map_zero]
  obtain ⟨y, hy⟩ := ker_tensorProduct_map_id_of_surjective hωKer_surj hw_zero
  let incl : LinearMap.ker ωKer →ₗ[R] associatedRightHomIdeal R H Γ :=
    { toFun := fun k ↦ ⟨(k.1 : H), (mem_associatedRightHomIdeal_iff _).mpr
        ⟨LinearMap.mem_ker.mp k.1.2, LinearMap.mem_ker.mp k.2⟩⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  refine ⟨(TensorProduct.map incl LinearMap.id) y, ?_⟩
  rw [← hw_sub, ← hy, ← LinearMap.comp_apply (TensorProduct.map _ _),
    ← LinearMap.comp_apply (TensorProduct.map _ _), ← TensorProduct.map_comp,
    ← TensorProduct.map_comp, LinearMap.id_comp]
  rfl

/-- Proposition 5.7 (quotient construction): if a right Hom-ideal `ℛ ≤ ker ε` is
`adRightCoact`-invariant, then `QuotientHopfFODC R H ℛ hℛ` is a `BicovariantHopfFODC`. -/
@[instance_reducible] def bicovariantHopfFODCQuotient (ℛ : Submodule R H) (hℛ : ℛ ≤ KerCounit R H)
    [IsRightHomIdeal R ℛ]
    (hAd : ∀ r ∈ ℛ, adRightCoact R H r ∈
      LinearMap.range (TensorProduct.map ℛ.subtype (LinearMap.id (R := R) (M := H)))) :
    BicovariantHopfFODC R H (QuotientHopfFODC R H ℛ hℛ) := by
  let f : UniversalHopfFODC R H →ₗ[R] QuotientHopfFODC R H ℛ hℛ ⊗[R] H :=
    (TensorProduct.map (QuotientHopfFODC.mkQ R H ℛ hℛ) LinearMap.id).comp
      (coactRight (R := R) (C := H))
  have hker : idealSubbimodule R H ℛ ≤ LinearMap.ker f := by
    rw [idealSubbimodule_le_iff]
    intro h r hr
    rw [LinearMap.mem_ker]
    change (TensorProduct.map (QuotientHopfFODC.mkQ R H ℛ hℛ) LinearMap.id)
      (coactRight (R := R) (C := H) (hsmulLeft R h (univOmega R H r))) = 0
    rw [coactRight_hsmulLeft_apply, coactRight_self, coactRight_universalHopfFODC_univOmega]
    obtain ⟨y, hy⟩ := hAd r hr
    rw [← hy]
    clear hy
    induction comul (R := R) (C := H) h using TensorProduct.inductionOn with
    | tmul h₁ h₂ => induction y using TensorProduct.inductionOn with
      | tmul r' k =>
        simp only [TensorProduct.map_tmul, Submodule.subtype_apply, LinearMap.id_apply,
          univOmegaMap_apply, hsmulLeft_tmul, hsmulLeft_self, QuotientHopfFODC.mkQ_apply]
        rw [(QuotientHopfFODC.mk_eq_zero ℛ hℛ _).mpr (subset_idealSubbimodule r'.2),
          TensorProduct.zero_tmul]
      | add _ _ u v => simp only [map_add, hsmulLeft_add, u, v, add_zero]
    | add _ _ u v => simp only [add_hsmulLeft, map_add, u, v, add_zero]
  let ϕQ : QuotientHopfFODC R H ℛ hℛ →ₗ[R] QuotientHopfFODC R H ℛ hℛ ⊗[R] H :=
    QuotientHopfFODC.liftQ ℛ hℛ f hker
  refine BicovariantHopfFODC.ofRightMap ϕQ fun a b ↦ ?_
  rw [QuotientHopfFODC.diff_apply, QuotientHopfFODC.hsmulLeft_mk, QuotientHopfFODC.liftQ_mk]
  change (TensorProduct.map (QuotientHopfFODC.mkQ R H ℛ hℛ) LinearMap.id)
    (coactRight (R := R) (C := H) (hsmulLeft R a (diff (R := R) (Γ := UniversalHopfFODC R H) b))) =
      _
  rw [coactRight_hsmulLeft_diff, coactRight_self]
  generalize comul (R := R) (C := H) a = ca; generalize comul (R := R) (C := H) b = cb
  induction ca using TensorProduct.inductionOn with
  | tmul _ _ => induction cb using TensorProduct.inductionOn with
    | tmul _ _ => simp [hsmulLeft_self]
    | add _ _ u v => simp only [map_add, hsmulLeft_add, u, v]
  | add _ _ u v => simp only [add_hsmulLeft, map_add, u, v]

/-- Proposition 5.7 (`main.tex:716-719`): a left-covariant `(H, α)`-Hom-FODC `(Γ, γ)` is
right-covariant (equivalently bicovariant) iff its associated right Hom-ideal `ℛ_Γ` is
`adRightCoact`-invariant. -/
theorem isRightCovariantHopfFODC_iff_adRightCoact_invariant {Γ : Type*} [AddCommGroup Γ]
    [Module R Γ] [LeftCovariantHopfFODC R H Γ] :
    IsRightCovariantHopfFODC R H Γ ↔
      ∀ r ∈ associatedRightHomIdeal R H Γ,
        adRightCoact R H r ∈
          LinearMap.range (TensorProduct.map (associatedRightHomIdeal R H Γ).subtype
            (LinearMap.id (R := R) (M := H))) := by
  change IsRightCovariantHomFODC R H H Γ ↔ _
  rw [isRightCovariantHomFODC_def]
  refine ⟨fun ⟨hR, hm, hf⟩ r hr ↦ ?_, fun hAd ↦ ?_⟩
  · let _ : BicovariantHopfFODC R H Γ := BicovariantHopfFODC.ofLeftRight hR hm hf
    exact adRightCoact_mem_range_of_bicovariant hr
  · let ℛ := associatedRightHomIdeal R H Γ
    have hℛ := associatedRightHomIdeal_le_kerCounit (R := R) (H := H) (Γ := Γ)
    let _ : BicovariantHopfFODC R H (QuotientHopfFODC R H ℛ hℛ) :=
      bicovariantHopfFODCQuotient ℛ hℛ hAd
    let e := quotientHopfFODCEquiv R H Γ
    let ϕ : Γ →ₗ[R] Γ ⊗[R] H :=
      (TensorProduct.map e.toLinearMap LinearMap.id).comp
        ((coactRight (R := R) (C := H)).comp e.symm.toLinearMap)
    have hϕ (a b : H) : ϕ (hsmulLeft R a (diff (R := R) (Γ := Γ) b)) =
        hsmulLeft R (coactRight (R := R) (C := H) a)
          ((TensorProduct.map (diff (R := R) (A := H) (Γ := Γ)) LinearMap.id)
            (coactRight (R := R) (C := H) b)) := by
      have heq : e (hsmulLeft R a (diff (R := R) (Γ := QuotientHopfFODC R H ℛ hℛ) b)) =
          hsmulLeft R a (diff (R := R) (Γ := Γ) b) := by
        rw [← LinearEquiv.coe_coe, isHomBilinear_quotientHopfFODCEquiv.map_hsmulLeft,
          LinearEquiv.coe_coe, quotientHopfFODCEquiv_diff]
      have hsymm : e.symm (hsmulLeft R a (diff (R := R) (Γ := Γ) b)) =
          hsmulLeft R a (diff (R := R) (Γ := QuotientHopfFODC R H ℛ hℛ) b) := by
        rw [← heq, LinearEquiv.symm_apply_apply]
      simp only [ϕ, LinearMap.comp_apply, LinearEquiv.coe_coe, hsymm]
      rw [coactRight_hsmulLeft_diff, coactRight_self]
      generalize comul (R := R) (C := H) a = ca; generalize comul (R := R) (C := H) b = cb
      induction ca using TensorProduct.inductionOn with
      | tmul _ _ => induction cb using TensorProduct.inductionOn with
        | tmul _ _ =>
          simp only [TensorProduct.map_tmul, LinearMap.id_apply, hsmulLeft_tmul, hsmulLeft_self,
            LinearEquiv.coe_coe]
          rw [← LinearEquiv.coe_coe, isHomBilinear_quotientHopfFODCEquiv.map_hsmulLeft,
            LinearEquiv.coe_coe, quotientHopfFODCEquiv_diff]
        | add _ _ u v => simp only [map_add, hsmulLeft_add, u, v]
      | add _ _ u v => simp only [add_hsmulLeft, map_add, u, v]
    exact ⟨RightCovariantHomFODC.ofMap ϕ hϕ, rfl, rfl⟩

/-- Proposition 5.7 (bicovariant formulation): a left-covariant `(H, α)`-Hom-FODC `(Γ, γ)` is
bicovariant iff `ℛ_Γ` is `adRightCoact`-invariant. -/
theorem isBicovariantHopfFODC_iff_adRightCoact_invariant {Γ : Type*} [AddCommGroup Γ]
    [Module R Γ] [LeftCovariantHopfFODC R H Γ] :
    IsBicovariantHopfFODC R H Γ ↔
      ∀ r ∈ associatedRightHomIdeal R H Γ,
        adRightCoact R H r ∈
          LinearMap.range (TensorProduct.map (associatedRightHomIdeal R H Γ).subtype
            (LinearMap.id (R := R) (M := H))) := by
  rw [isBicovariantHopfFODC_iff,
    and_iff_right LeftCovariantHomFODC.isLeftCovariantHomFODC,
    isRightCovariantHopfFODC_iff_adRightCoact_invariant]

end Proposition57


end Papers.arxiv_1905_10639
