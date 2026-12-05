module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dan Burghelea, "Comparison between
   \"Parametrized homology via zigzag persistence\" and \"Refined homology in the presence of a
   real-valued continuous function\"", arXiv:1904.02626 (v2), https://arxiv.org/abs/1904.02626.
   Original paper copyright (c) 2019 Dan Burghelea, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5, see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author or
   licensors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Papers.arxiv_1904_02626.GradedHomology

import Mathlib.LinearAlgebra.Dimension.LinearMap
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Mayer–Vietoris Six-Term Diamond Exactness and Dimension Identities

This module defines the six-term Mayer–Vietoris diamond exactness predicate `MVDiamondExact`,
derives its linear-algebraic rank, kernel, and intersection dimension identities, and instantiates
it on open subspace covers in `ℤ`-graded singular homology (`subspaceMVDiamondExact`).

## Main declarations

* `MVDiamondExact`: six-term Mayer–Vietoris diamond exactness predicate on a degree-`r` square
  `(A, U, V, W)` and its degree-`(r - 1)` connecting homomorphism `δ : W →ₗ[k] A'`.
* `MVDiamondExact.finrank_A_add_finrank_W`,
  `MVDiamondExact.finrank_comap_inf_add_finrank_map_sup`,
  `MVDiamondExact.finrank_range_jU_inf_range_jV`,
  `MVDiamondExact.finrank_map_jU_inf_map_jV`,
  `MVDiamondExact.finrank_ker_jU_inf_add`,
  `MVDiamondExact.finrank_ker_jV_inf_add`: linear-algebra dimension identities implied by a
  Mayer–Vietoris diamond exact sequence.
* `subspaceMVDiamondExact`: instantiation of `MVDiamondExact` for two open subsets `U, V ⊆ X`
  covering `W = U ∪ V` in `zSingularHomology`.

## Source correspondence

* `arXiv:1904.02626v2`, Subsections 2.1–2.2 (`main.tex` lines
  182–193, 271–348): Mayer–Vietoris diamond exactness underlying zigzag persistence barcodes.
-/

public noncomputable section

namespace Papers.arxiv_1904_02626

open CategoryTheory
open scoped BigOperators

universe u

section DiamondExactness

/-- **Six-term Mayer–Vietoris diamond exactness predicate** on a square `(A, U, V, W)` in degree
`r` and a connecting homomorphism `δ : W →ₗ[k] A'` into degree `r - 1` flanked by `(iU', iV')`. -/
structure MVDiamondExact (k : Type u) [Field k]
    {A U V W A' U' V' : Type u}
    [AddCommGroup A] [Module k A] [AddCommGroup U] [Module k U]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    [AddCommGroup A'] [Module k A'] [AddCommGroup U'] [Module k U']
    [AddCommGroup V'] [Module k V']
    (iU : A →ₗ[k] U) (iV : A →ₗ[k] V)
    (jU : U →ₗ[k] W) (jV : V →ₗ[k] W)
    (δ : W →ₗ[k] A')
    (iU' : A' →ₗ[k] U') (iV' : A' →ₗ[k] V') where
  /-- Exactness at `U ⊕ V`: `jU u = jV v` iff `(u, v)` lifts to `A`. -/
  eq_iff_exists : ∀ (u : U) (v : V),
    jU u = jV v ↔ ∃ a : A, iU a = u ∧ iV a = v
  /-- Exactness at `W`: `ker δ = range jU ⊔ range jV`. -/
  ker_delta_eq_sup_range :
    LinearMap.ker δ = LinearMap.range jU ⊔ LinearMap.range jV
  /-- Exactness at `A'`: `range δ = ker iU' ⊓ ker iV'`. -/
  range_delta_eq_inf_ker :
    LinearMap.range δ = LinearMap.ker iU' ⊓ LinearMap.ker iV'

namespace MVDiamondExact

variable {k : Type u} [Field k] {A U V W A' U' V' : Type u}
  [AddCommGroup A] [Module k A] [AddCommGroup U] [Module k U]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  [AddCommGroup A'] [Module k A'] [AddCommGroup U'] [Module k U']
  [AddCommGroup V'] [Module k V']
  {iU : A →ₗ[k] U} {iV : A →ₗ[k] V}
  {jU : U →ₗ[k] W} {jV : V →ₗ[k] W}
  {δ : W →ₗ[k] A'} {iU' : A' →ₗ[k] U'} {iV' : A' →ₗ[k] V'}

/-- Dimension of `range δ` equals `dim (ker iU' ⊓ ker iV')`. -/
theorem finrank_range_delta (hMV : MVDiamondExact k iU iV jU jV δ iU' iV') :
    Module.finrank k ↥(LinearMap.range δ) =
      Module.finrank k ↥(LinearMap.ker iU' ⊓ LinearMap.ker iV') := by
  rw [hMV.range_delta_eq_inf_ker]

/-- Rank-nullity across the Mayer–Vietoris connecting homomorphism `δ : W →ₗ[k] A'`:
`dim W = dim (range jU ⊔ range jV) + dim (ker iU' ⊓ ker iV')`. -/
theorem finrank_W_eq [FiniteDimensional k W]
    (hMV : MVDiamondExact k iU iV jU jV δ iU' iV') :
    Module.finrank k W =
      Module.finrank k ↥(LinearMap.range jU ⊔ LinearMap.range jV) +
        Module.finrank k ↥(LinearMap.ker iU' ⊓ LinearMap.ker iV') := by
  have hrn := LinearMap.finrank_range_add_finrank_ker δ
  rw [hMV.ker_delta_eq_sup_range, hMV.range_delta_eq_inf_ker] at hrn
  omega

/-- Commutativity of the Mayer–Vietoris square: `jU (iU a) = jV (iV a)`. -/
theorem jU_comp_iU_eq_jV_comp_iV
    (hMV : MVDiamondExact k iU iV jU jV δ iU' iV') (a : A) :
    jU (iU a) = jV (iV a) :=
  (hMV.eq_iff_exists (iU a) (iV a)).mpr ⟨a, rfl, rfl⟩

/-- Intersection of the images of `jU` and `jV` in `W` equals `range (jU ∘ iU)`. -/
theorem range_jU_inf_range_jV_eq
    (hMV : MVDiamondExact k iU iV jU jV δ iU' iV') :
    LinearMap.range jU ⊓ LinearMap.range jV = LinearMap.range (jU.comp iU) := by
  ext w
  simp only [Submodule.mem_inf, LinearMap.mem_range, LinearMap.comp_apply]
  constructor
  · rintro ⟨⟨u, rfl⟩, ⟨v, hv⟩⟩
    obtain ⟨a, rfl, _⟩ := (hMV.eq_iff_exists u v).mp hv.symm
    exact ⟨a, rfl⟩
  · rintro ⟨a, rfl⟩
    exact ⟨⟨iU a, rfl⟩, ⟨iV a, (hMV.jU_comp_iU_eq_jV_comp_iV a).symm⟩⟩

/-- Dimension identity relating `A`, `W`, `U`, `V`, and the two common-kernel terms in the
Mayer–Vietoris diamond:
`dim A + dim W = dim U + dim V + dim (ker iU ⊓ ker iV) + dim (ker iU' ⊓ ker iV')`. -/
theorem finrank_A_add_finrank_W
    [FiniteDimensional k A] [FiniteDimensional k U] [FiniteDimensional k V] [FiniteDimensional k W]
    (hMV : MVDiamondExact k iU iV jU jV δ iU' iV') :
    Module.finrank k A + Module.finrank k W =
      Module.finrank k U + Module.finrank k V +
        Module.finrank k ↥(LinearMap.ker iU ⊓ LinearMap.ker iV) +
        Module.finrank k ↥(LinearMap.ker iU' ⊓ LinearMap.ker iV') := by
  let f : A →ₗ[k] U × V := iU.prod iV
  let g : U × V →ₗ[k] W := jU.comp (LinearMap.fst k U V) - jV.comp (LinearMap.snd k U V)
  have hker_f : LinearMap.ker f = LinearMap.ker iU ⊓ LinearMap.ker iV := by
    ext a; simp [f]
  have hker_g : LinearMap.ker g = LinearMap.range f := by
    ext ⟨u, v⟩
    simp only [g, f, LinearMap.mem_ker, LinearMap.mem_range, LinearMap.sub_apply,
      LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply, LinearMap.prod_apply,
      sub_eq_zero]
    rw [hMV.eq_iff_exists u v]
    simp [Prod.ext_iff]
  have hrange_g : LinearMap.range g = LinearMap.range jU ⊔ LinearMap.range jV := by
    apply le_antisymm
    · rw [LinearMap.range_le_iff_comap, eq_top_iff]
      rintro ⟨u, v⟩ _
      exact Submodule.sub_mem _
        (Submodule.mem_sup_left (LinearMap.mem_range.mpr ⟨u, rfl⟩))
        (Submodule.mem_sup_right (LinearMap.mem_range.mpr ⟨v, rfl⟩))
    · refine sup_le ?_ ?_
      · intro w hw; obtain ⟨u, rfl⟩ := hw; exact ⟨(u, (0 : V)), by simp [g]⟩
      · intro w hw; obtain ⟨v, rfl⟩ := hw; exact ⟨((0 : U), -v), by simp [g]⟩
  have hrn_f := LinearMap.finrank_range_add_finrank_ker f
  have hrn_g := LinearMap.finrank_range_add_finrank_ker g
  have hW := hMV.finrank_W_eq
  rw [hker_f] at hrn_f
  rw [hker_g, hrange_g] at hrn_g
  have hUV : Module.finrank k (U × V) = Module.finrank k U + Module.finrank k V :=
    Module.finrank_prod
  omega

/-- **Subspace pullback/pushout dimension identity** for any pair of submodules `SU ≤ U`,
`SV ≤ V`:
`dim (SU.comap iU ⊓ SV.comap iV) + dim (SU.map jU ⊔ SV.map jV) =
  dim SU + dim SV + dim (ker iU ⊓ ker iV)`. -/
theorem finrank_comap_inf_add_finrank_map_sup
    [FiniteDimensional k A] [FiniteDimensional k U] [FiniteDimensional k V]
    (hMV : MVDiamondExact k iU iV jU jV δ iU' iV')
    (SU : Submodule k U) (SV : Submodule k V) :
    Module.finrank k ↥(SU.comap iU ⊓ SV.comap iV) +
        Module.finrank k ↥(SU.map jU ⊔ SV.map jV) =
      Module.finrank k SU + Module.finrank k SV +
        Module.finrank k ↥(LinearMap.ker iU ⊓ LinearMap.ker iV) := by
  let f : ↥(SU.comap iU ⊓ SV.comap iV) →ₗ[k] ↥SU × ↥SV :=
    { toFun := fun a ↦ (⟨iU a.1, a.2.1⟩, ⟨iV a.1, a.2.2⟩)
      map_add' := fun a b ↦ Prod.ext (Subtype.ext (map_add _ _ _)) (Subtype.ext (map_add _ _ _))
      map_smul' := fun c a ↦
        Prod.ext (Subtype.ext (map_smul _ _ _)) (Subtype.ext (map_smul _ _ _)) }
  let g : ↥SU × ↥SV →ₗ[k] ↥(SU.map jU ⊔ SV.map jV) :=
    { toFun := fun p ↦ ⟨jU p.1.1 - jV p.2.1,
        Submodule.sub_mem _
          (Submodule.mem_sup_left ⟨p.1.1, p.1.2, rfl⟩)
          (Submodule.mem_sup_right ⟨p.2.1, p.2.2, rfl⟩)⟩
      map_add' := fun x y ↦ Subtype.ext <| by
        change jU (x.1.1 + y.1.1) - jV (x.2.1 + y.2.1) =
          (jU x.1.1 - jV x.2.1) + (jU y.1.1 - jV y.2.1)
        rw [map_add, map_add]; abel
      map_smul' := fun c x ↦ Subtype.ext <| by
        change jU (c • x.1.1) - jV (c • x.2.1) = c • (jU x.1.1 - jV x.2.1)
        rw [map_smul, map_smul, smul_sub] }
  have hker_f : LinearMap.ker f ≃ₗ[k] ↥(LinearMap.ker iU ⊓ LinearMap.ker iV) :=
    { toFun := fun a ↦ ⟨a.1.1,
        ⟨congrArg (fun p : ↥SU × ↥SV ↦ (p.1 : U)) a.2,
         congrArg (fun p : ↥SU × ↥SV ↦ (p.2 : V)) a.2⟩⟩
      invFun := fun a ↦ ⟨⟨a.1,
        by change iU a.1 ∈ SU; rw [a.2.1]; exact zero_mem _,
        by change iV a.1 ∈ SV; rw [a.2.2]; exact zero_mem _⟩,
        Prod.ext (Subtype.ext a.2.1) (Subtype.ext a.2.2)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hker_g : LinearMap.ker g = LinearMap.range f := by
    ext ⟨u, v⟩
    simp only [LinearMap.mem_ker, LinearMap.mem_range, Subtype.ext_iff, ZeroMemClass.coe_zero]
    constructor
    · intro huv
      have huv' : jU u.1 = jV v.1 := sub_eq_zero.mp huv
      obtain ⟨a, haU, haV⟩ := (hMV.eq_iff_exists u.1 v.1).mp huv'
      exact ⟨⟨a, by change iU a ∈ SU; rw [haU]; exact u.2,
        by change iV a ∈ SV; rw [haV]; exact v.2⟩, Prod.ext (Subtype.ext haU) (Subtype.ext haV)⟩
    · rintro ⟨a, ha⟩
      have ha1 : iU a.1 = u.1 := congrArg (fun p : ↥SU × ↥SV ↦ (p.1 : U)) ha
      have ha2 : iV a.1 = v.1 := congrArg (fun p : ↥SU × ↥SV ↦ (p.2 : V)) ha
      change jU u.1 - jV v.1 = 0
      rw [← ha1, ← ha2, sub_eq_zero]
      exact hMV.jU_comp_iU_eq_jV_comp_iV a.1
  have hsurj_g : Function.Surjective g := by
    rintro ⟨w, hw⟩
    rw [Submodule.mem_sup] at hw
    rcases hw with ⟨wU, ⟨u, hu, rfl⟩, wV, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨(⟨u, hu⟩, ⟨-v, neg_mem hv⟩), Subtype.ext (by simp [g, sub_neg_eq_add])⟩
  have hrange_g : LinearMap.range g = ⊤ := LinearMap.range_eq_top.mpr hsurj_g
  have hrn_f := LinearMap.finrank_range_add_finrank_ker f
  have hrn_g := LinearMap.finrank_range_add_finrank_ker g
  rw [hker_g, hrange_g, finrank_top] at hrn_g
  rw [hker_f.finrank_eq] at hrn_f
  have hprod : Module.finrank k (↥SU × ↥SV) = Module.finrank k SU + Module.finrank k SV :=
    Module.finrank_prod
  omega

/-- Dimension of the intersection of images `range jU ⊓ range jV` equals
`dim A - dim (ker (jU ∘ iU))`. -/
theorem finrank_range_jU_inf_range_jV [FiniteDimensional k A]
    (hMV : MVDiamondExact k iU iV jU jV δ iU' iV') :
    Module.finrank k ↥(LinearMap.range jU ⊓ LinearMap.range jV) =
      Module.finrank k A - Module.finrank k ↥(LinearMap.ker (jU.comp iU)) := by
  rw [hMV.range_jU_inf_range_jV_eq]
  have hrn := LinearMap.finrank_range_add_finrank_ker (jU.comp iU)
  omega

/-- Intersection of pushed-forward submodules `SU.map jU ⊓ SV.map jV` equals the pushforward
along `jU ∘ iU` of `SU.comap iU ⊓ SV.comap iV`. -/
theorem map_jU_inf_map_jV_eq
    (hMV : MVDiamondExact k iU iV jU jV δ iU' iV')
    (SU : Submodule k U) (SV : Submodule k V) :
    SU.map jU ⊓ SV.map jV = (SU.comap iU ⊓ SV.comap iV).map (jU.comp iU) := by
  ext w
  simp only [Submodule.mem_inf, Submodule.mem_map, Submodule.mem_comap, LinearMap.comp_apply]
  constructor
  · rintro ⟨⟨u, hu, rfl⟩, ⟨v, hv, hvj⟩⟩
    obtain ⟨a, rfl, rfl⟩ := (hMV.eq_iff_exists u v).mp hvj.symm
    exact ⟨a, ⟨hu, hv⟩, rfl⟩
  · rintro ⟨a, ⟨haU, haV⟩, rfl⟩
    exact ⟨⟨iU a, haU, rfl⟩, ⟨iV a, haV, (hMV.jU_comp_iU_eq_jV_comp_iV a).symm⟩⟩

private lemma finrank_surj_equiv_ker {X Y K : Type u}
    [AddCommGroup X] [Module k X] [FiniteDimensional k X]
    [AddCommGroup Y] [Module k Y]
    [AddCommGroup K] [Module k K]
    (φ : X →ₗ[k] Y) (hsurj : Function.Surjective φ) (heq : LinearMap.ker φ ≃ₗ[k] K) :
    Module.finrank k Y + Module.finrank k K = Module.finrank k X := by
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, heq.finrank_eq] at hrn
  exact hrn

/-- **Rank preservation across the diamond for pre-existing left/right submodules**:
for any `SU ≤ U`, `SV ≤ V`,
`dim (SU.map jU ⊓ SV.map jV) + dim (ker (jU ∘ iU) ⊓ SU.comap iU ⊓ SV.comap iV) =
  dim (SU.comap iU ⊓ SV.comap iV)`. -/
theorem finrank_map_jU_inf_map_jV [FiniteDimensional k A]
    (hMV : MVDiamondExact k iU iV jU jV δ iU' iV')
    (SU : Submodule k U) (SV : Submodule k V) :
    Module.finrank k ↥(SU.map jU ⊓ SV.map jV) +
        Module.finrank k ↥(LinearMap.ker (jU.comp iU) ⊓ (SU.comap iU ⊓ SV.comap iV)) =
      Module.finrank k ↥(SU.comap iU ⊓ SV.comap iV) := by
  rw [hMV.map_jU_inf_map_jV_eq SU SV]
  let φ := (jU.comp iU).domRestrict (SU.comap iU ⊓ SV.comap iV)
  have hrange : LinearMap.range φ = (SU.comap iU ⊓ SV.comap iV).map (jU.comp iU) := by
    ext w; simp [φ]
  let heq : LinearMap.ker φ ≃ₗ[k]
      ↥(LinearMap.ker (jU.comp iU) ⊓ (SU.comap iU ⊓ SV.comap iV)) :=
    LinearEquiv.ofBijective
      { toFun := fun a ↦ ⟨a.1.1, a.2, a.1.2⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      ⟨by rintro ⟨⟨a, _⟩, _⟩ ⟨⟨b, _⟩, _⟩ h; obtain rfl : a = b := Subtype.ext_iff.mp h; rfl,
       fun a ↦ ⟨⟨⟨a.1, a.2.2⟩, a.2.1⟩, rfl⟩⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  rw [hrange, heq.finrank_eq] at hrn
  exact hrn

/-- Characterization of `ker jU` inside `U`: `ker jU = (ker iV).map iU`. -/
theorem ker_jU_eq_map_iU_ker_iV
    (hMV : MVDiamondExact k iU iV jU jV δ iU' iV') :
    LinearMap.ker jU = (LinearMap.ker iV).map iU := by
  ext u
  simp only [LinearMap.mem_ker, Submodule.mem_map]
  rw [← map_zero jV, hMV.eq_iff_exists u 0]
  tauto

/-- Dual kernel characterization for `jV`: `ker jV = (ker iU).map iV`. -/
theorem ker_jV_eq_map_iV_ker_iU
    (hMV : MVDiamondExact k iU iV jU jV δ iU' iV') :
    LinearMap.ker jV = (LinearMap.ker iU).map iV := by
  ext v
  simp only [LinearMap.mem_ker, Submodule.mem_map]
  have h := hMV.eq_iff_exists 0 v
  simp only [map_zero] at h
  rw [eq_comm, h]

/-- **Exact kernel-image identity on the left half of the diamond**:
`dim (ker jU ⊓ TU) + dim (ker iU ⊓ ker iV) = dim (ker iV ⊓ TU.comap iU)`. -/
theorem finrank_ker_jU_inf_add
    [FiniteDimensional k A] [FiniteDimensional k U]
    (hMV : MVDiamondExact k iU iV jU jV δ iU' iV') (TU : Submodule k U) :
    Module.finrank k ↥(LinearMap.ker jU ⊓ TU) +
        Module.finrank k ↥(LinearMap.ker iU ⊓ LinearMap.ker iV) =
      Module.finrank k ↥(LinearMap.ker iV ⊓ TU.comap iU) := by
  let φ : ↥(LinearMap.ker iV ⊓ TU.comap iU) →ₗ[k] ↥(LinearMap.ker jU ⊓ TU) :=
    { toFun := fun a ↦ ⟨iU a.1, by
        rw [hMV.ker_jU_eq_map_iU_ker_iV]
        exact ⟨⟨a.1, a.2.1, rfl⟩, a.2.2⟩⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) }
  have hsurj : Function.Surjective φ := by
    rintro ⟨u, hu_ker, hu_TU⟩
    rw [hMV.ker_jU_eq_map_iU_ker_iV] at hu_ker
    rcases hu_ker with ⟨a, haV, rfl⟩
    exact ⟨⟨a, haV, hu_TU⟩, rfl⟩
  let heq : LinearMap.ker φ ≃ₗ[k] ↥(LinearMap.ker iU ⊓ LinearMap.ker iV) :=
    LinearEquiv.ofBijective
      { toFun := fun a ↦ ⟨a.1.1, Subtype.ext_iff.mp a.2, a.1.2.1⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      ⟨by rintro ⟨⟨a, _⟩, _⟩ ⟨⟨b, _⟩, _⟩ h; obtain rfl : a = b := Subtype.ext_iff.mp h; rfl,
       fun a ↦ ⟨⟨⟨a.1, a.2.2, by change iU a.1 ∈ TU; rw [a.2.1]; exact zero_mem _⟩,
         Subtype.ext a.2.1⟩, rfl⟩⟩
  exact finrank_surj_equiv_ker φ hsurj heq

/-- **Symmetric identity for `jV`**:
`dim (ker jV ⊓ TV) + dim (ker iU ⊓ ker iV) = dim (ker iU ⊓ TV.comap iV)`. -/
theorem finrank_ker_jV_inf_add
    [FiniteDimensional k A] [FiniteDimensional k V]
    (hMV : MVDiamondExact k iU iV jU jV δ iU' iV') (TV : Submodule k V) :
    Module.finrank k ↥(LinearMap.ker jV ⊓ TV) +
        Module.finrank k ↥(LinearMap.ker iU ⊓ LinearMap.ker iV) =
      Module.finrank k ↥(LinearMap.ker iU ⊓ TV.comap iV) := by
  let φ : ↥(LinearMap.ker iU ⊓ TV.comap iV) →ₗ[k] ↥(LinearMap.ker jV ⊓ TV) :=
    { toFun := fun a ↦ ⟨iV a.1, by
        rw [hMV.ker_jV_eq_map_iV_ker_iU]
        exact ⟨⟨a.1, a.2.1, rfl⟩, a.2.2⟩⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) }
  have hsurj : Function.Surjective φ := by
    rintro ⟨v, hv_ker, hv_TV⟩
    rw [hMV.ker_jV_eq_map_iV_ker_iU] at hv_ker
    rcases hv_ker with ⟨a, haU, rfl⟩
    exact ⟨⟨a, haU, hv_TV⟩, rfl⟩
  let heq : LinearMap.ker φ ≃ₗ[k] ↥(LinearMap.ker iU ⊓ LinearMap.ker iV) :=
    LinearEquiv.ofBijective
      { toFun := fun a ↦ ⟨a.1.1, a.1.2.1, Subtype.ext_iff.mp a.2⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      ⟨by rintro ⟨⟨a, _⟩, _⟩ ⟨⟨b, _⟩, _⟩ h; obtain rfl : a = b := Subtype.ext_iff.mp h; rfl,
       fun a ↦ ⟨⟨⟨a.1, a.2.1, by change iV a.1 ∈ TV; rw [a.2.2]; exact zero_mem _⟩,
         Subtype.ext a.2.2⟩, rfl⟩⟩
  exact finrank_surj_equiv_ker φ hsurj heq

/-- Nullity of a composition `jU ∘ φ` decomposed into the nullity of `φ` and
`dim (ker jU ⊓ range φ)`. -/
theorem finrank_ker_comp_eq_finrank_ker_inf_range_add
    {X₀ : Type u} [AddCommGroup X₀] [Module k X₀] [FiniteDimensional k X₀]
    (jU : U →ₗ[k] W) (φ : X₀ →ₗ[k] U) :
    Module.finrank k ↥(LinearMap.ker (jU.comp φ)) =
      Module.finrank k ↥(LinearMap.ker jU ⊓ LinearMap.range φ) +
        Module.finrank k ↥(LinearMap.ker φ) := by
  let ψ : ↥(LinearMap.ker (jU.comp φ)) →ₗ[k] ↥(LinearMap.ker jU ⊓ LinearMap.range φ) :=
    { toFun := fun x ↦ ⟨φ x.1, x.2, ⟨x.1, rfl⟩⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) }
  have hsurj : Function.Surjective ψ := by
    rintro ⟨u, hu_ker, ⟨x, rfl⟩⟩
    exact ⟨⟨x, hu_ker⟩, rfl⟩
  let heq : LinearMap.ker ψ ≃ₗ[k] ↥(LinearMap.ker φ) :=
    LinearEquiv.ofBijective
      { toFun := fun x ↦ ⟨x.1.1, Subtype.ext_iff.mp x.2⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      ⟨by rintro ⟨⟨a, _⟩, _⟩ ⟨⟨b, _⟩, _⟩ h; obtain rfl : a = b := Subtype.ext_iff.mp h; rfl,
       fun x ↦ ⟨⟨⟨x.1, by simp⟩, Subtype.ext x.2⟩, rfl⟩⟩
  exact (finrank_surj_equiv_ker ψ hsurj heq).symm

end MVDiamondExact

end DiamondExactness


/-- **Topological subspace Mayer–Vietoris diamond instance**: any two open subsets `U, V ⊆ X`
with `W = U ∪ V` satisfy `MVDiamondExact` across `zSingularHomology` in degrees `r` and
`r - 1`. -/
theorem subspaceMVDiamondExact (k : Type u) [Field k] {X : Type u} [TopologicalSpace X]
    {U V W : Set X} (hU : IsOpen U) (hV : IsOpen V) (hUVW : U ∪ V = W) (r : ℤ) :
    MVDiamondExact k
      (zSingularInclusion k Set.inter_subset_left r)
      (zSingularInclusion k Set.inter_subset_right r)
      (zSingularInclusion k (Set.subset_union_left.trans hUVW.subset) r)
      (zSingularInclusion k (Set.subset_union_right.trans hUVW.subset) r)
      (zMayerVietorisSubspaceDelta k hU hV hUVW r)
      (zSingularInclusion k Set.inter_subset_left (r - 1))
      (zSingularInclusion k Set.inter_subset_right (r - 1)) where
  eq_iff_exists := zMayerVietorisSubspace_eq_iff_exists_inter k hU hV hUVW r
  ker_delta_eq_sup_range := zMayerVietorisSubspace_ker_delta_eq_sup_range k hU hV hUVW r
  range_delta_eq_inf_ker := zMayerVietorisSubspace_range_delta_eq_inf_ker k hU hV hUVW r

end Papers.arxiv_1904_02626
