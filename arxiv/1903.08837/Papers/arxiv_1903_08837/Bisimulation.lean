module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nick Bezhanishvili, Jim de Groot, Yde
   Venema, "Coalgebraic Geometric Logic: Basic Theory", arXiv:1903.08837,
   https://arxiv.org/abs/1903.08837, DOI: https://doi.org/10.46298/LMCS-18(4:10)2022. Original
   paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1903_08837.StrongLiftings
public import Papers.arxiv_1903_08837.FinalModel
public import Papers.arxiv_1903_08837.MonotoneFunctor
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs

import Mathlib.Topology.Category.TopCat.Limits.Basic
import all Papers.arxiv_1903_08837.Defs

/-!
# Bisimulations, Compact Sober Equivalence, and Main Equivalences

Formalizes §8 (`L3193-3595`) of `cgl-lmcs-revision1.tex`
(`arXiv:1903.08837v7`, LMCS 18(4:10), 2022): Aczel–Mendler bisimulations, `B`-coherent pairs,
`Λ`-bisimulations and `Frm` pullback characterization, inclusions (`prop_lambis_me`,
`amBisimilar_to_lambdaBisimilar`, `prop_be_lambis`), complete lattice structure, `thm_ksob_me_be`
(`TwoFrame` `E₂`), `thm_me_be_lambis2`, `monSig` / `vietorisSig`, and `bisimulation_nonvac`.

## Main definitions

- `AMBisimulation`, `AMBisimilar`: Aczel–Mendler bisimulations (`L3211-3241`).
- `relProj₁`, `relProj₂`, `RelCoherent`, `coherentOpenPairSubframe`, `coherentPullback`:
  `B`-coherent pairs (`L3269-3273`) and pullback `P` in `Frm` (`L3299-3332`).
- `LambdaBisimulation`, `LambdaBisimilar`: `Λ`-bisimulations (`def-lambis`, `L3276-3294`).
- `TwoFormulaEquiv`, `TwoFrame`, `toTwoFrame`, `twoSpace`, `twoModel`: two-model frame `E₂`,
  `Z₂ = pt(E₂)`, and model `M₂` (`thm-ksob-me-be`, `L3558-3579`).

## Main results

- `AMBisimilar.behavEquiv_top`, `AMBisimilar.modalEquiv`: pushout implication and modal equiv.
- `coherentPullback_isPullback`, `relCoherent_iff_exists_pullback`,
  `lambdaBisim_mod_iff_pullback_eq`: `Frm` pullback characterization of `ch3-eq-lambis2`.
- `prop_lambis_me`, `amBisimilar_to_lambdaBisimilar`, `instCompleteLatticeLambdaBisimulation`,
  `prop_be_lambis`, `behavEquiv_to_lambdaBisimilar_compHaus`: inclusion chain (`L3336-3521`).
- `twoFrame_isCompactFrame`, `twoFrame_isSpatial`, `thm_ksob_me_be`, `thm_me_be_lambis2`,
  `monSig_isMonotoneExtendable`, `bisimulation_nonvac`: main equivalences and witness.

## Formalization notes

None.

## References

- N. Bezhanishvili, J. de Groot, Y. Venema, *Coalgebraic Geometric Logic: Basic Theory*,
  `arXiv:1903.08837v7`, LMCS 18(4:10), 2022, DOI: `10.46298/LMCS-18(4:10)2022`.
- M. Hennessy and R. Milner (1985); J. J. M. M. Rutten (2000); H. H. Hansen, C. Kupke, E. Pacuit
  (2009); Bakhtiari–Hansen (2017); de Groot–Hansen–Kurz (2020); J. de Groot (2018).
-/

public section

namespace Papers.arxiv_1903_08837

open CategoryTheory TopologicalSpace Locale

universe u u' v' u_Φ w v v₁ v₂ v₃ v₄

/-- Product frame instance on `L₁ × L₂`. -/
local instance instFrameProdOpens {L₁ L₂ : Type*} [Order.Frame L₁] [Order.Frame L₂] :
    Order.Frame (L₁ × L₂) :=
  Order.Frame.ofMinimalAxioms
    { inf_sSup_le_iSup_inf := fun a s ↦ ⟨by
        change a.1 ⊓ sSup (Prod.fst '' s) ≤ (⨆ b ∈ s, a ⊓ b).1
        rw [sSup_image, inf_iSup₂_eq]; exact iSup₂_le fun b hb ↦ by
          simpa only [Prod.fst_iSup, Prod.fst_inf] using le_iSup_of_le b
            (le_iSup (fun _ : b ∈ s ↦ a.1 ⊓ b.1) hb),
      by
        change a.2 ⊓ sSup (Prod.snd '' s) ≤ (⨆ b ∈ s, a ⊓ b).2
        rw [sSup_image, inf_iSup₂_eq]; exact iSup₂_le fun b hb ↦ by
          simpa only [Prod.snd_iSup, Prod.snd_inf] using le_iSup_of_le b
            (le_iSup (fun _ : b ∈ s ↦ a.2 ⊓ b.2) hb)⟩ }

/-! ### Aczel–Mendler bisimulations (§8, `L3211-3252`) -/

section AczelMendler

/-- An Aczel–Mendler bisimulation between two geometric `T`-models `X₁` and `X₂`: a coalgebra `B`
equipped with coalgebra projections into `X₁` and `X₂` embedding `U_Top(B)` into
`U_Top(X₁) × U_Top(X₂)` and preserving propositional valuations. -/
structure AMBisimulation {C : Type u'} [Category.{v'} C]
    {U_Top : C ⥤ TopCat.{u}} {T : C ⥤ C} {Φ : Type u_Φ}
    (X₁ X₂ : GeometricModel U_Top T Φ) : Type (max u' v') where
  /-- Underlying `T`-coalgebra `(B, β)` of the bisimulation. -/
  B : Endofunctor.Coalgebra T
  /-- Left projection coalgebra morphism `π : B ⟶ X₁`. -/
  proj₁ : B ⟶ X₁.coalg
  /-- Right projection coalgebra morphism `π' : B ⟶ X₂`. -/
  proj₂ : B ⟶ X₂.coalg
  /-- Injection witness realizing `B` as a subobject of `X₁ × X₂` on underlying sets. -/
  inj : Function.Injective (fun b : U_Top.obj B.V ↦
    (U_Top.map proj₁.f b, U_Top.map proj₂.f b))
  /-- Propositional valuation agreement along both projections. -/
  val_iff : ∀ (b : U_Top.obj B.V) (p : Φ),
    U_Top.map proj₁.f b ∈ X₁.val p ↔ U_Top.map proj₂.f b ∈ X₂.val p

/-- Two states `x₁` and `x₂` are Aczel–Mendler bisimilar (`x₁ ↔ x₂`) if they are linked by an
Aczel–Mendler bisimulation. -/
def AMBisimilar {C : Type u'} [Category.{v'} C]
    {U_Top : C ⥤ TopCat.{u}} {T : C ⥤ C} {Φ : Type u_Φ}
    {X₁ X₂ : GeometricModel U_Top T Φ}
    (x₁ : U_Top.obj X₁.coalg.V) (x₂ : U_Top.obj X₂.coalg.V) : Prop :=
  ∃ R : AMBisimulation X₁ X₂, ∃ b : U_Top.obj R.B.V,
    U_Top.map R.proj₁.f b = x₁ ∧ U_Top.map R.proj₂.f b = x₂

/-- Unfolding characterization of `AMBisimilar`. -/
theorem amBisimilar_iff {C : Type u'} [Category.{v'} C]
    {U_Top : C ⥤ TopCat.{u}} {T : C ⥤ C} {Φ : Type u_Φ}
    {X₁ X₂ : GeometricModel U_Top T Φ}
    (x₁ : U_Top.obj X₁.coalg.V) (x₂ : U_Top.obj X₂.coalg.V) :
    AMBisimilar x₁ x₂ ↔ ∃ R : AMBisimulation X₁ X₂, ∃ b : U_Top.obj R.B.V,
      U_Top.map R.proj₁.f b = x₁ ∧ U_Top.map R.proj₂.f b = x₂ := Iff.rfl

/-- Reflexivity of Aczel–Mendler bisimilarity. -/
theorem AMBisimilar.refl {C : Type u'} [Category.{v'} C]
    {U_Top : C ⥤ TopCat.{u}} {T : C ⥤ C} {Φ : Type u_Φ}
    {X : GeometricModel U_Top T Φ} (x : U_Top.obj X.coalg.V) : AMBisimilar x x :=
  ⟨{ B := X.coalg, proj₁ := 𝟙 _, proj₂ := 𝟙 _
     inj := fun _ _ h ↦ by simpa using congrArg Prod.fst h, val_iff := fun _ _ ↦ Iff.rfl },
   x, by simp⟩

/-- Symmetry of Aczel–Mendler bisimilarity. -/
theorem AMBisimilar.symm {C : Type u'} [Category.{v'} C]
    {U_Top : C ⥤ TopCat.{u}} {T : C ⥤ C} {Φ : Type u_Φ}
    {X₁ X₂ : GeometricModel U_Top T Φ} {x₁ : U_Top.obj X₁.coalg.V} {x₂ : U_Top.obj X₂.coalg.V}
    (h : AMBisimilar x₁ x₂) : AMBisimilar x₂ x₁ :=
  let ⟨R, b, hb₁, hb₂⟩ := h
  ⟨{ B := R.B, proj₁ := R.proj₂, proj₂ := R.proj₁
     inj := fun _ _ h' ↦ R.inj (Prod.ext (congrArg Prod.snd h') (congrArg Prod.fst h'))
     val_iff := fun c p ↦ (R.val_iff c p).symm }, b, hb₂, hb₁⟩

/-- Over `TopCat`, Aczel–Mendler bisimilarity implies behavioral equivalence via pushout in
`TopCat` and the induced coalgebra pushout. -/
theorem AMBisimilar.behavEquiv_top {T : TopCat.{u} ⥤ TopCat.{u}} {Φ : Type u_Φ}
    {X₁ X₂ : GeometricModel (𝟭 TopCat.{u}) T Φ}
    {x₁ : (𝟭 TopCat.{u}).obj X₁.coalg.V} {x₂ : (𝟭 TopCat.{u}).obj X₂.coalg.V}
    (h : AMBisimilar x₁ x₂) : BehavEquiv x₁ x₂ := by
  obtain ⟨R, b, hb₁, hb₂⟩ := h
  let P : TopCat.{u} := Limits.pushout R.proj₁.f R.proj₂.f
  let inl : X₁.coalg.V ⟶ P := Limits.pushout.inl R.proj₁.f R.proj₂.f
  let inr : X₂.coalg.V ⟶ P := Limits.pushout.inr R.proj₁.f R.proj₂.f
  have hcond : R.proj₁.f ≫ inl = R.proj₂.f ≫ inr := Limits.pushout.condition
  have hstr_cond : R.proj₁.f ≫ (X₁.coalg.str ≫ T.map inl) =
      R.proj₂.f ≫ (X₂.coalg.str ≫ T.map inr) := by
    rw [← Category.assoc, ← R.proj₁.h, Category.assoc, ← T.map_comp, hcond, T.map_comp,
      ← Category.assoc, R.proj₂.h, Category.assoc]
  let c₁ (p : Φ) : X₁.coalg.V ⟶ sierpinskiTop.{u} := TopCat.ofHom (charOpen.{u} (X₁.val p))
  let c₂ (p : Φ) : X₂.coalg.V ⟶ sierpinskiTop.{u} := TopCat.ofHom (charOpen.{u} (X₂.val p))
  have hc (p : Φ) : R.proj₁.f ≫ c₁ p = R.proj₂.f ≫ c₂ p :=
    TopCat.hom_ext <| ContinuousMap.ext fun z ↦ by
      refine Sierpinski.ext (ULift.down_injective (Bool.eq_iff_iff.mpr ?_))
      change (charOpen.{u} (X₁.val p) (R.proj₁.f z)).val.down = true ↔
        (charOpen.{u} (X₂.val p) (R.proj₂.f z)).val.down = true
      rw [charOpen_apply, charOpen_apply]; exact R.val_iff z p
  let cP (p : Φ) : P ⟶ sierpinskiTop.{u} := Limits.pushout.desc (c₁ p) (c₂ p) (hc p)
  let Y : GeometricModel (𝟭 TopCat.{u}) T Φ :=
    { coalg := { V := P, str := (Limits.pushout.desc (X₁.coalg.str ≫ T.map inl)
        (X₂.coalg.str ≫ T.map inr) hstr_cond) }
      val := fun p ↦ Opens.comap (cP p).hom sierpinskiTrue.{u} }
  refine ⟨Y,
    { toCoalgHom := { f := inl, h := (Limits.pushout.inl_desc _ _ _).symm }
      val_eq := fun p ↦ Opens.ext <| Set.ext fun z ↦ by
        have hl := congrArg (fun k : X₁.coalg.V ⟶ sierpinskiTop.{u} ↦ k z)
          (Limits.pushout.inl_desc (c₁ p) (c₂ p) (hc p))
        change (cP p (inl z)).val.down = true ↔ z ∈ X₁.val p
        rw [show cP p (inl z) = c₁ p z from hl]; exact charOpen_apply.{u, u} (X₁.val p) z },
    { toCoalgHom := { f := inr, h := (Limits.pushout.inr_desc _ _ _).symm }
      val_eq := fun p ↦ Opens.ext <| Set.ext fun z ↦ by
        have hr := congrArg (fun k : X₂.coalg.V ⟶ sierpinskiTop.{u} ↦ k z)
          (Limits.pushout.inr_desc (c₁ p) (c₂ p) (hc p))
        change (cP p (inr z)).val.down = true ↔ z ∈ X₂.val p
        rw [show cP p (inr z) = c₂ p z from hr]; exact charOpen_apply.{u, u} (X₂.val p) z },
    ?_⟩
  change inl x₁ = inr x₂; rw [← hb₁, ← hb₂]; exact congrArg (fun k : R.B.V ⟶ P ↦ k b) hcond

end AczelMendler

/-! ### `B`-Coherent pairs and `Λ`-bisimulations (`def-lambis`, Remark `L3269-3332`) -/

section LambdaBisimulationDef

/-- Direct image `B[a₁] = {x₂ | ∃ x₁ ∈ a₁, (x₁, x₂) ∈ B}` of a set along a relation `B`. -/
def relImage {X₁ : Type*} {X₂ : Type*} (B : Set (X₁ × X₂)) (a₁ : Set X₁) : Set X₂ :=
  {x₂ : X₂ | ∃ x₁ ∈ a₁, (x₁, x₂) ∈ B}

/-- Inverse image `B⁻¹[a₂] = {x₁ | ∃ x₂ ∈ a₂, (x₁, x₂) ∈ B}` of a set along a relation `B`. -/
def relPreimage {X₁ : Type*} {X₂ : Type*} (B : Set (X₁ × X₂)) (a₂ : Set X₂) : Set X₁ :=
  {x₁ : X₁ | ∃ x₂ ∈ a₂, (x₁, x₂) ∈ B}

@[simp] theorem mem_relImage {X₁ : Type*} {X₂ : Type*} (B : Set (X₁ × X₂)) (a₁ : Set X₁) (x₂ : X₂) :
    x₂ ∈ relImage B a₁ ↔ ∃ x₁ ∈ a₁, (x₁, x₂) ∈ B := by unfold relImage; exact Iff.rfl

@[simp] theorem mem_relPreimage {X₁ : Type*} {X₂ : Type*} (B : Set (X₁ × X₂)) (a₂ : Set X₂)
    (x₁ : X₁) : x₁ ∈ relPreimage B a₂ ↔ ∃ x₂ ∈ a₂, (x₁, x₂) ∈ B := by
  unfold relPreimage; exact Iff.rfl

/-- A pair `(a₁, a₂)` of subsets is `B`-coherent if every `B`-related pair `(x₁, x₂)` satisfies
`x₁ ∈ a₁ ↔ x₂ ∈ a₂`, equivalently `B[a₁] ⊆ a₂ ∧ B⁻¹[a₂] ⊆ a₁`. -/
def RelCoherent {X₁ : Type*} {X₂ : Type*} (B : Set (X₁ × X₂))
    (a₁ : Set X₁) (a₂ : Set X₂) : Prop :=
  ∀ x₁ x₂, (x₁, x₂) ∈ B → (x₁ ∈ a₁ ↔ x₂ ∈ a₂)

/-- Unfolding equation for `RelCoherent`. -/
theorem relCoherent_def {X₁ : Type*} {X₂ : Type*} (B : Set (X₁ × X₂))
    (a₁ : Set X₁) (a₂ : Set X₂) :
    RelCoherent B a₁ a₂ = (∀ x₁ x₂, (x₁, x₂) ∈ B → (x₁ ∈ a₁ ↔ x₂ ∈ a₂)) := by
  unfold RelCoherent; rfl

@[simp] theorem relCoherent_iff {X₁ : Type*} {X₂ : Type*} (B : Set (X₁ × X₂))
    (a₁ : Set X₁) (a₂ : Set X₂) :
    RelCoherent B a₁ a₂ ↔ ∀ x₁ x₂, (x₁, x₂) ∈ B → (x₁ ∈ a₁ ↔ x₂ ∈ a₂) := by
  unfold RelCoherent; exact Iff.rfl

/-- Characterization of `RelCoherent B a₁ a₂` via relational images `B[a₁] ⊆ a₂` and
`B⁻¹[a₂] ⊆ a₁`. -/
theorem relCoherent_iff_image_subset {X₁ : Type*} {X₂ : Type*} (B : Set (X₁ × X₂))
    (a₁ : Set X₁) (a₂ : Set X₂) :
    RelCoherent B a₁ a₂ ↔ relImage B a₁ ⊆ a₂ ∧ relPreimage B a₂ ⊆ a₁ :=
  ⟨fun h ↦ ⟨fun _ ⟨x₁, hx₁, hxB⟩ ↦ (h x₁ _ hxB).mp hx₁,
      fun _ ⟨x₂, hx₂, hxB⟩ ↦ (h _ x₂ hxB).mpr hx₂⟩,
   fun ⟨h₁, h₂⟩ x₁ x₂ hxB ↦ ⟨fun hx₁ ↦ h₁ ⟨x₁, hx₁, hxB⟩, fun hx₂ ↦ h₂ ⟨x₂, hx₂, hxB⟩⟩⟩

/-- Downward monotonicity of `RelCoherent` under inclusion of relations. -/
theorem RelCoherent.mono {X₁ : Type*} {X₂ : Type*} {B B' : Set (X₁ × X₂)}
    (hsub : B' ⊆ B) {a₁ : Set X₁} {a₂ : Set X₂} (h : RelCoherent B a₁ a₂) :
    RelCoherent B' a₁ a₂ :=
  fun x₁ x₂ hx ↦ h x₁ x₂ (hsub hx)

/-- Set-level preimage characterization of `B`-coherence on the relation subtype `B`. -/
theorem relCoherent_iff_preimage_eq {X₁ : Type*} {X₂ : Type*} (B : Set (X₁ × X₂))
    (a₁ : Set X₁) (a₂ : Set X₂) :
    RelCoherent B a₁ a₂ ↔ (fun b : B ↦ b.1.1) ⁻¹' a₁ = (fun b : B ↦ b.1.2) ⁻¹' a₂ :=
  ⟨fun h ↦ Set.ext fun ⟨⟨x₁, x₂⟩, hx⟩ ↦ h x₁ x₂ hx,
   fun h x₁ x₂ hx ↦ Set.ext_iff.mp h ⟨(x₁, x₂), hx⟩⟩

/-- Left continuous projection `π : B → X₁` from `B ⊆ X₁ × X₂` with the subspace topology. -/
@[reducible, expose] def relProj₁ {X₁ X₂ : Type*} [TopologicalSpace X₁] [TopologicalSpace X₂]
    (B : Set (X₁ × X₂)) : C(B, X₁) :=
  ⟨fun b ↦ b.1.1, continuous_fst.comp continuous_subtype_val⟩

/-- Right continuous projection `π' : B → X₂` from `B ⊆ X₁ × X₂` with the subspace topology. -/
@[reducible, expose] def relProj₂ {X₁ X₂ : Type*} [TopologicalSpace X₁] [TopologicalSpace X₂]
    (B : Set (X₁ × X₂)) : C(B, X₂) :=
  ⟨fun b ↦ b.1.2, continuous_snd.comp continuous_subtype_val⟩

/-- Remark (`L3311-3312`): with the subspace topology on `B ⊆ X₁ × X₂` and continuous projections
`π : B → X₁` and `π' : B → X₂`, a pair of opens `(a₁, a₂)` is `B`-coherent iff
`π⁻¹(a₁) = (π')⁻¹(a₂)`. -/
theorem relCoherent_iff_comap_eq {X₁ : Type*} {X₂ : Type*}
    [TopologicalSpace X₁] [TopologicalSpace X₂]
    (B : Set (X₁ × X₂)) (a₁ : Opens X₁) (a₂ : Opens X₂) :
    RelCoherent B (a₁ : Set X₁) (a₂ : Set X₂) ↔
      Opens.comap ⟨fun b : B ↦ b.1.1, continuous_fst.comp continuous_subtype_val⟩ a₁ =
        Opens.comap ⟨fun b : B ↦ b.1.2, continuous_snd.comp continuous_subtype_val⟩ a₂ := by
  rw [relCoherent_iff_preimage_eq]
  exact ⟨fun h ↦ Opens.ext h, fun h ↦ congrArg (fun u : Opens B ↦ (u : Set B)) h⟩

/-- A `Λ`-bisimulation between geometric `T`-models `X₁` and `X₂` (`def-lambis`). -/
@[ext] structure LambdaBisimulation {C : Type u'} [Category.{v'} C]
    {U_Top : C ⥤ TopCat.{u}} {T : C ⥤ C} {Φ : Type u_Φ}
    (Λ : GeometricModalSig.{u, u', v', w} U_Top T)
    (X₁ X₂ : GeometricModel U_Top T Φ) : Type u where
  /-- Underlying binary relation on states. -/
  rel : Set (U_Top.obj X₁.coalg.V × U_Top.obj X₂.coalg.V)
  /-- Valuation agreement for all `rel`-related pairs of states. -/
  val_iff : ∀ x₁ x₂, (x₁, x₂) ∈ rel → ∀ p : Φ, x₁ ∈ X₁.val p ↔ x₂ ∈ X₂.val p
  /-- Modal step condition (`ch3-eq-lambis2`) for all `rel`-coherent tuples of open sets. -/
  mod_iff : ∀ (op : Λ.Op)
    (a₁ : Fin (Λ.arity op) → Opens (U_Top.obj X₁.coalg.V))
    (a₂ : Fin (Λ.arity op) → Opens (U_Top.obj X₂.coalg.V)),
    (∀ i, RelCoherent rel (a₁ i : Set _) (a₂ i : Set _)) →
    ∀ x₁ x₂, (x₁, x₂) ∈ rel →
      (U_Top.map X₁.coalg.str x₁ ∈ (Λ.lifting op).app X₁.coalg.V a₁ ↔
        U_Top.map X₂.coalg.str x₂ ∈ (Λ.lifting op).app X₂.coalg.V a₂)

/-- `SetLike` instance viewing a `LambdaBisimulation` as a subset of pairs of states. -/
instance instSetLikeLambdaBisimulation {C : Type u'} [Category.{v'} C]
    {U_Top : C ⥤ TopCat.{u}} {T : C ⥤ C} {Φ : Type u_Φ}
    (Λ : GeometricModalSig.{u, u', v', w} U_Top T)
    (X₁ X₂ : GeometricModel U_Top T Φ) :
    SetLike (LambdaBisimulation Λ X₁ X₂) (U_Top.obj X₁.coalg.V × U_Top.obj X₂.coalg.V) where
  coe B := B.rel
  coe_injective _ _ h := LambdaBisimulation.ext h

@[simp] theorem mem_lambdaBisimulation_iff {C : Type u'} [Category.{v'} C]
    {U_Top : C ⥤ TopCat.{u}} {T : C ⥤ C} {Φ : Type u_Φ}
    {Λ : GeometricModalSig.{u, u', v', w} U_Top T}
    {X₁ X₂ : GeometricModel U_Top T Φ}
    (B : LambdaBisimulation Λ X₁ X₂) (p : U_Top.obj X₁.coalg.V × U_Top.obj X₂.coalg.V) :
    p ∈ B ↔ p ∈ B.rel := Iff.rfl

/-- Second part of Remark (`L3314-3331`): `ch3-eq-lambis2` holds for all `B`-coherent tuples
iff `Ωπ₁ ∘ Ωγ₁ ∘ λ₁(a₁) = Ωπ₂ ∘ Ωγ₂ ∘ λ₂(a₂)` whenever `Ωπ₁(a₁ i) = Ωπ₂(a₂ i)` for all `i`. -/
theorem lambdaBisim_mod_iff_comap_eq {C : Type u'} [Category.{v'} C]
    {U_Top : C ⥤ TopCat.{u}} {T : C ⥤ C} {Φ : Type u_Φ}
    (Λ : GeometricModalSig.{u, u', v', w} U_Top T) (X₁ X₂ : GeometricModel U_Top T Φ)
    (B : Set (U_Top.obj X₁.coalg.V × U_Top.obj X₂.coalg.V)) (op : Λ.Op) :
    let π₁ := relProj₁ B; let π₂ := relProj₂ B
    (∀ (a₁ : Fin (Λ.arity op) → Opens (U_Top.obj X₁.coalg.V))
      (a₂ : Fin (Λ.arity op) → Opens (U_Top.obj X₂.coalg.V)),
      (∀ i, RelCoherent B (a₁ i : Set _) (a₂ i : Set _)) →
      ∀ x₁ x₂, (x₁, x₂) ∈ B →
        (U_Top.map X₁.coalg.str x₁ ∈ (Λ.lifting op).app X₁.coalg.V a₁ ↔
          U_Top.map X₂.coalg.str x₂ ∈ (Λ.lifting op).app X₂.coalg.V a₂)) ↔
    (∀ (a₁ : Fin (Λ.arity op) → Opens (U_Top.obj X₁.coalg.V))
      (a₂ : Fin (Λ.arity op) → Opens (U_Top.obj X₂.coalg.V)),
      (∀ i, Opens.comap π₁ (a₁ i) = Opens.comap π₂ (a₂ i)) →
      Opens.comap π₁ (Opens.comap (U_Top.map X₁.coalg.str).hom
        ((Λ.lifting op).app X₁.coalg.V a₁)) =
      Opens.comap π₂ (Opens.comap (U_Top.map X₂.coalg.str).hom
        ((Λ.lifting op).app X₂.coalg.V a₂))) := by
  intro π₁ π₂
  refine ⟨fun h a₁ a₂ hcoh ↦ ?_, fun h a₁ a₂ hcoh x₁ x₂ hxB ↦ ?_⟩
  · ext ⟨⟨x₁, x₂⟩, hxB⟩
    exact h a₁ a₂ (fun i ↦ (relCoherent_iff_comap_eq B (a₁ i) (a₂ i)).mpr (hcoh i)) x₁ x₂ hxB
  · have heq := h a₁ a₂ (fun i ↦ (relCoherent_iff_comap_eq B (a₁ i) (a₂ i)).mp (hcoh i))
    exact Set.ext_iff.mp (congrArg (fun u : Opens B ↦ (u : Set B)) heq) ⟨(x₁, x₂), hxB⟩

/-- Subframe of `Opens X₁ × Opens X₂` consisting of all `B`-coherent open pairs `(a₁, a₂)`. -/
@[expose] noncomputable def coherentOpenPairSubframe {X₁ X₂ : Type u}
    [TopologicalSpace X₁] [TopologicalSpace X₂] (B : Set (X₁ × X₂)) :
    Subframe (Opens X₁ × Opens X₂) :=
  Subframe.ofSet {p : Opens X₁ × Opens X₂ |
    Opens.comap (relProj₁ B) p.1 = Opens.comap (relProj₂ B) p.2}
    ⟨by change Opens.comap (relProj₁ B) ⊤ = Opens.comap (relProj₂ B) ⊤; rw [map_top, map_top],
     fun _ _ ha hb ↦ by
       change Opens.comap (relProj₁ B) (_ ⊓ _) = Opens.comap (relProj₂ B) (_ ⊓ _)
       rw [map_inf, map_inf, ha, hb],
     fun U hU ↦ by
       change Opens.comap (relProj₁ B) (sSup (Prod.fst '' U)) =
         Opens.comap (relProj₂ B) (sSup (Prod.snd '' U))
       rw [map_sSup, map_sSup, ← Set.image_comp, ← Set.image_comp, sSup_image, sSup_image]
       exact iSup_congr fun p ↦ iSup_congr fun hp ↦ hU hp⟩

/-- Pullback `P` in `Frm` of `Opens X₁ --(opn π)--> Opens B <--(opn π')-- Opens X₂`
(`cgl-lmcs-revision1.tex:3314-3321`). -/
@[reducible, expose] noncomputable def coherentPullback {X₁ X₂ : Type u}
    [TopologicalSpace X₁] [TopologicalSpace X₂] (B : Set (X₁ × X₂)) : Frm.{u} :=
  Frm.of (coherentOpenPairSubframe B)

/-- Left pullback projection `p : P ⟶ Frm.of (Opens X₁)` in `Frm`. -/
noncomputable def coherentPullbackFst {X₁ X₂ : Type u}
    [TopologicalSpace X₁] [TopologicalSpace X₂] (B : Set (X₁ × X₂)) :
    coherentPullback B ⟶ Frm.of (Opens X₁) :=
  Frm.ofHom { toFun := fun u ↦ u.1.1, map_inf' := fun _ _ ↦ rfl, map_top' := rfl
              map_sSup' := fun S ↦ by
                change sSup (Prod.fst '' (Subtype.val '' S)) = _; rw [← Set.image_comp]; rfl }

/-- Right pullback projection `p' : P ⟶ Frm.of (Opens X₂)` in `Frm`. -/
noncomputable def coherentPullbackSnd {X₁ X₂ : Type u}
    [TopologicalSpace X₁] [TopologicalSpace X₂] (B : Set (X₁ × X₂)) :
    coherentPullback B ⟶ Frm.of (Opens X₂) :=
  Frm.ofHom { toFun := fun u ↦ u.1.2, map_inf' := fun _ _ ↦ rfl, map_top' := rfl
              map_sSup' := fun S ↦ by
                change sSup (Prod.snd '' (Subtype.val '' S)) = _; rw [← Set.image_comp]; rfl }

@[simp] theorem coherentPullbackFst_apply {X₁ X₂ : Type u}
    [TopologicalSpace X₁] [TopologicalSpace X₂] (B : Set (X₁ × X₂)) (u : coherentPullback B) :
    coherentPullbackFst B u = u.1.1 := by unfold coherentPullbackFst; rfl

@[simp] theorem coherentPullbackSnd_apply {X₁ X₂ : Type u}
    [TopologicalSpace X₁] [TopologicalSpace X₂] (B : Set (X₁ × X₂)) (u : coherentPullback B) :
    coherentPullbackSnd B u = u.1.2 := by unfold coherentPullbackSnd; rfl

/-- Remark (`L3314-3321`): `coherentPullback B` with `coherentPullbackFst B` and
`coherentPullbackSnd B` is a pullback in `Frm` of `Opens.comap π` and `Opens.comap π'`. -/
theorem coherentPullback_isPullback {X₁ X₂ : Type u}
    [TopologicalSpace X₁] [TopologicalSpace X₂] (B : Set (X₁ × X₂)) :
    IsPullback (coherentPullbackFst B) (coherentPullbackSnd B)
      (Frm.ofHom (Opens.comap (relProj₁ B))) (Frm.ofHom (Opens.comap (relProj₂ B))) :=
  IsPullback.of_isLimit (c := Limits.PullbackCone.mk (coherentPullbackFst B)
    (coherentPullbackSnd B) (Frm.ext fun u ↦ (Subframe.mem_ofSet _).mp u.2))
    (Limits.PullbackCone.IsLimit.mk _ (fun s ↦ Frm.ofHom
      { toFun := fun w ↦ ⟨(s.fst w, s.snd w), (Subframe.mem_ofSet _).mpr <| by
          have h := ConcreteCategory.congr_hom s.condition w
          rw [Frm.comp_apply, Frm.comp_apply, Frm.ofHom_apply, Frm.ofHom_apply] at h; exact h⟩
        map_inf' := fun a b ↦ Subtype.ext (Prod.ext (map_inf s.fst.hom a b)
          (map_inf s.snd.hom a b))
        map_top' := Subtype.ext (Prod.ext (map_top s.fst.hom) (map_top s.snd.hom))
        map_sSup' := fun U ↦ Subtype.ext <| Prod.ext
          (by change s.fst (sSup U) = sSup (Prod.fst '' (Subtype.val '' _))
              rw [← Set.image_comp, ← Set.image_comp, map_sSup, sSup_image, sSup_image]
              apply le_antisymm <;> exact iSup₂_le fun a h ↦ le_iSup₂_of_le a h le_rfl)
          (by change s.snd (sSup U) = sSup (Prod.snd '' (Subtype.val '' _))
              rw [← Set.image_comp, ← Set.image_comp, map_sSup, sSup_image, sSup_image]
              apply le_antisymm <;> exact iSup₂_le fun a h ↦ le_iSup₂_of_le a h le_rfl) })
      (fun _ ↦ Frm.ext fun _ ↦ by rw [Frm.comp_apply, coherentPullbackFst_apply]; rfl)
      (fun _ ↦ Frm.ext fun _ ↦ by rw [Frm.comp_apply, coherentPullbackSnd_apply]; rfl)
      fun _ m hm₁ hm₂ ↦ Frm.ext fun w ↦ Subtype.ext <| Prod.ext
        (by rw [Frm.ofHom_apply]; have h₁ := ConcreteCategory.congr_hom hm₁ w
            rw [Frm.comp_apply, coherentPullbackFst_apply] at h₁; exact h₁)
        (by rw [Frm.ofHom_apply]; have h₂ := ConcreteCategory.congr_hom hm₂ w
            rw [Frm.comp_apply, coherentPullbackSnd_apply] at h₂; exact h₂))

/-- Remark (`L3323-3324`): `B`-coherent pairs of opens are precisely `(p u, p' u)` for `u : P`. -/
theorem relCoherent_iff_exists_pullback {X₁ X₂ : Type u}
    [TopologicalSpace X₁] [TopologicalSpace X₂]
    (B : Set (X₁ × X₂)) (a₁ : Opens X₁) (a₂ : Opens X₂) :
    RelCoherent B (a₁ : Set X₁) (a₂ : Set X₂) ↔
      ∃ u : coherentPullback B, coherentPullbackFst B u = a₁ ∧ coherentPullbackSnd B u = a₂ := by
  rw [relCoherent_iff_comap_eq]
  exact ⟨fun h ↦ ⟨⟨(a₁, a₂), h⟩, coherentPullbackFst_apply _ _, coherentPullbackSnd_apply _ _⟩,
    fun ⟨u, h₁, h₂⟩ ↦ ((coherentPullbackFst_apply B u).symm.trans h₁) ▸
      ((coherentPullbackSnd_apply B u).symm.trans h₂) ▸ (Subframe.mem_ofSet _).mp u.2⟩

/-- Remark (`L3324-3331`): `ch3-eq-lambis2` holds for all `B`-coherent open tuples iff for every
`op : Λ.Op`, `opn π ∘ opn γ ∘ λ_X ∘ p^n = opn π' ∘ opn γ' ∘ λ_{X'} ∘ (p')^n`. -/
theorem lambdaBisim_mod_iff_pullback_eq {C : Type u'} [Category.{v'} C]
    {U_Top : C ⥤ TopCat.{u}} {T : C ⥤ C} {Φ : Type u_Φ}
    (Λ : GeometricModalSig.{u, u', v', w} U_Top T) (X₁ X₂ : GeometricModel U_Top T Φ)
    (B : Set (U_Top.obj X₁.coalg.V × U_Top.obj X₂.coalg.V)) :
    (∀ (op : Λ.Op)
      (a₁ : Fin (Λ.arity op) → Opens (U_Top.obj X₁.coalg.V))
      (a₂ : Fin (Λ.arity op) → Opens (U_Top.obj X₂.coalg.V)),
      (∀ i, RelCoherent B (a₁ i : Set _) (a₂ i : Set _)) →
      ∀ x₁ x₂, (x₁, x₂) ∈ B →
        (U_Top.map X₁.coalg.str x₁ ∈ (Λ.lifting op).app X₁.coalg.V a₁ ↔
          U_Top.map X₂.coalg.str x₂ ∈ (Λ.lifting op).app X₂.coalg.V a₂)) ↔
    (∀ (op : Λ.Op) (u : Fin (Λ.arity op) → coherentPullback B),
      (Opens.comap (relProj₁ B)).comp (Opens.comap (U_Top.map X₁.coalg.str).hom)
        ((Λ.lifting op).app X₁.coalg.V (fun i ↦ coherentPullbackFst B (u i))) =
      (Opens.comap (relProj₂ B)).comp (Opens.comap (U_Top.map X₂.coalg.str).hom)
        ((Λ.lifting op).app X₂.coalg.V (fun i ↦ coherentPullbackSnd B (u i)))) :=
  ⟨fun h op u ↦ by
     simpa only [FrameHom.comp_apply, coherentPullbackFst_apply, coherentPullbackSnd_apply] using
       (lambdaBisim_mod_iff_comap_eq Λ X₁ X₂ B op).mp (h op)
         (fun i ↦ coherentPullbackFst B (u i)) (fun i ↦ coherentPullbackSnd B (u i))
         fun i ↦ by rw [coherentPullbackFst_apply, coherentPullbackSnd_apply]
                    exact (Subframe.mem_ofSet _).mp (u i).2,
   fun h op ↦ (lambdaBisim_mod_iff_comap_eq Λ X₁ X₂ B op).mpr fun a₁ a₂ hcoh ↦ by
     have h₁ : (fun i ↦ coherentPullbackFst B ⟨(a₁ i, a₂ i), hcoh i⟩) = a₁ := funext fun _ ↦ rfl
     have h₂ : (fun i ↦ coherentPullbackSnd B ⟨(a₁ i, a₂ i), hcoh i⟩) = a₂ := funext fun _ ↦ rfl
     (conv_lhs => rw [← h₁]); (conv_rhs => rw [← h₂])
     simpa only [FrameHom.comp_apply] using h op fun i ↦ ⟨(a₁ i, a₂ i), hcoh i⟩⟩

/-- Two states `x₁` and `x₂` are `Λ`-bisimilar (`x₁ ↔_Λ x₂`) if there exists a `Λ`-bisimulation
linking them. -/
def LambdaBisimilar {C : Type u'} [Category.{v'} C]
    {U_Top : C ⥤ TopCat.{u}} {T : C ⥤ C} {Φ : Type u_Φ}
    (Λ : GeometricModalSig.{u, u', v', w} U_Top T)
    {X₁ X₂ : GeometricModel U_Top T Φ}
    (x₁ : U_Top.obj X₁.coalg.V) (x₂ : U_Top.obj X₂.coalg.V) : Prop :=
  ∃ B : LambdaBisimulation Λ X₁ X₂, (x₁, x₂) ∈ B.rel

/-- Unfolding characterization of `LambdaBisimilar`. -/
theorem lambdaBisimilar_iff {C : Type u'} [Category.{v'} C]
    {U_Top : C ⥤ TopCat.{u}} {T : C ⥤ C} {Φ : Type u_Φ}
    (Λ : GeometricModalSig.{u, u', v', w} U_Top T)
    {X₁ X₂ : GeometricModel U_Top T Φ}
    (x₁ : U_Top.obj X₁.coalg.V) (x₂ : U_Top.obj X₂.coalg.V) :
    LambdaBisimilar Λ x₁ x₂ ↔ ∃ B : LambdaBisimulation Λ X₁ X₂, (x₁, x₂) ∈ B.rel := Iff.rfl

end LambdaBisimulationDef

/-! ### Inclusions and complete lattice structure (§8, `L3336-3521`) -/

section InclusionsAndLattice

/-- Proposition `prop-lambis-me`: `Λ`-bisimilarity implies geometric modal equivalence. -/
theorem prop_lambis_me {C : Type u'} [Category.{v'} C]
    {U_Top : C ⥤ TopCat.{u}} {T : C ⥤ C} {Φ : Type u_Φ}
    (Λ : GeometricModalSig.{u, u', v', w} U_Top T)
    {X₁ X₂ : GeometricModel U_Top T Φ}
    {x₁ : U_Top.obj X₁.coalg.V} {x₂ : U_Top.obj X₂.coalg.V}
    (h : LambdaBisimilar Λ x₁ x₂) :
    ModalEquiv.{u, u', v', u_Φ, w, v} Λ x₁ x₂ := by
  obtain ⟨B, hB⟩ := h; intro φ; induction φ generalizing x₁ x₂ with
  | top => simp only [GML.models_iff, GML.eval_top, Opens.mem_top]
  | var p => exact B.val_iff x₁ x₂ hB p
  | and _ _ ih₁ ih₂ =>
    simp only [GML.models_iff, GML.eval_and, Opens.mem_inf]
    exact and_congr (ih₁ hB) (ih₂ hB)
  | or f ih =>
    simp only [GML.models_iff, GML.eval_or, Opens.mem_iSup]
    exact exists_congr fun i ↦ ih i hB
  | mod op args ih =>
    refine B.mod_iff op (fun i ↦ (args i).eval Λ X₁) (fun i ↦ (args i).eval Λ X₂) ?_ x₁ x₂ hB
    intro i _ _ huB; exact ih i huB

/-- Every Aczel–Mendler bisimulation induces a `Λ`-bisimulation without assuming monotonicity of
`Λ`, via preimage equality (`relCoherent_iff_comap_eq`) and naturality of `Λ`. -/
def AMBisimulation.toLambdaBisimulation {C : Type u'} [Category.{v'} C]
    {U_Top : C ⥤ TopCat.{u}} {T : C ⥤ C} {Φ : Type u_Φ}
    (Λ : GeometricModalSig.{u, u', v', w} U_Top T)
    {X₁ X₂ : GeometricModel U_Top T Φ}
    (R : AMBisimulation X₁ X₂) : LambdaBisimulation Λ X₁ X₂ where
  rel := Set.range (fun b : U_Top.obj R.B.V ↦ (U_Top.map R.proj₁.f b, U_Top.map R.proj₂.f b))
  val_iff := by rintro _ _ ⟨b, hb⟩ p; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hb; exact R.val_iff b p
  mod_iff := by
    rintro op a₁ a₂ hcoh _ _ ⟨b, hb⟩; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hb
    have hpre : (fun i ↦ Opens.comap (U_Top.map R.proj₁.f).hom (a₁ i)) =
        fun i ↦ Opens.comap (U_Top.map R.proj₂.f).hom (a₂ i) := funext fun i ↦ Opens.ext <|
      Set.ext fun b' ↦ hcoh i (U_Top.map R.proj₁.f b') (U_Top.map R.proj₂.f b') ⟨b', rfl⟩
    have hsq : ∀ {X : Endofunctor.Coalgebra T} (f : R.B ⟶ X),
        U_Top.map (T.map f.f) (U_Top.map R.B.str b) = U_Top.map X.str (U_Top.map f.f b) :=
      fun {X} f ↦ by
        change (U_Top.map R.B.str ≫ U_Top.map (T.map f.f)) b =
          (U_Top.map f.f ≫ U_Top.map X.str) b
        rw [← U_Top.map_comp, ← U_Top.map_comp, f.h]
    rw [← hsq R.proj₁, ← hsq R.proj₂]
    change U_Top.map R.B.str b ∈
        Opens.comap (U_Top.map (T.map R.proj₁.f)).hom ((Λ.lifting op).app X₁.coalg.V a₁) ↔
      U_Top.map R.B.str b ∈
        Opens.comap (U_Top.map (T.map R.proj₂.f)).hom ((Λ.lifting op).app X₂.coalg.V a₂)
    rw [← (Λ.lifting op).naturality R.proj₁.f a₁, ← (Λ.lifting op).naturality R.proj₂.f a₂, hpre]

/-- Aczel–Mendler bisimilarity implies `Λ`-bisimilarity (`Prop` L3453), proved without assuming
monotonicity of `Λ`. -/
theorem amBisimilar_to_lambdaBisimilar {C : Type u'} [Category.{v'} C]
    {U_Top : C ⥤ TopCat.{u}} {T : C ⥤ C} {Φ : Type u_Φ}
    (Λ : GeometricModalSig.{u, u', v', w} U_Top T)
    {X₁ X₂ : GeometricModel U_Top T Φ}
    {x₁ : U_Top.obj X₁.coalg.V} {x₂ : U_Top.obj X₂.coalg.V}
    (h : AMBisimilar x₁ x₂) : LambdaBisimilar Λ x₁ x₂ := by
  obtain ⟨R, b, hb₁, hb₂⟩ := h; exact ⟨R.toLambdaBisimulation Λ, b, by simp [hb₁, hb₂]⟩

/-- Aczel–Mendler bisimilarity implies modal equivalence (`L3352`). -/
theorem AMBisimilar.modalEquiv {C : Type u'} [Category.{v'} C]
    {U_Top : C ⥤ TopCat.{u}} {T : C ⥤ C} {Φ : Type u_Φ}
    (Λ : GeometricModalSig.{u, u', v', w} U_Top T)
    {X₁ X₂ : GeometricModel U_Top T Φ}
    {x₁ : U_Top.obj X₁.coalg.V} {x₂ : U_Top.obj X₂.coalg.V}
    (h : AMBisimilar x₁ x₂) :
    ModalEquiv.{u, u', v', u_Φ, w, v} Λ x₁ x₂ :=
  prop_lambis_me Λ (amBisimilar_to_lambdaBisimilar Λ h)

/-- Arbitrary union of `Λ`-bisimulations is a `Λ`-bisimulation (`Prop` L3518). -/
instance instCompleteLatticeLambdaBisimulation {C : Type u'} [Category.{v'} C]
    {U_Top : C ⥤ TopCat.{u}} {T : C ⥤ C} {Φ : Type u_Φ}
    (Λ : GeometricModalSig.{u, u', v', w} U_Top T) (X₁ X₂ : GeometricModel U_Top T Φ) :
    CompleteLattice (LambdaBisimulation Λ X₁ X₂) :=
  let _ := PartialOrder.ofSetLike (LambdaBisimulation Λ X₁ X₂)
  let _ : SupSet (LambdaBisimulation Λ X₁ X₂) := ⟨fun 𝒮 ↦
    { rel := ⋃ B ∈ 𝒮, B.rel
      val_iff := fun x₁ x₂ hx p ↦ by
        obtain ⟨B, _, hBx⟩ := Set.mem_iUnion₂.mp hx; exact B.val_iff x₁ x₂ hBx p
      mod_iff := fun op a₁ a₂ hcoh x₁ x₂ hx ↦ by
        obtain ⟨B, hB𝒮, hBx⟩ := Set.mem_iUnion₂.mp hx
        exact B.mod_iff op a₁ a₂ (fun i ↦ (hcoh i).mono (Set.subset_biUnion_of_mem hB𝒮))
          x₁ x₂ hBx }⟩
  { sup := fun B₁ B₂ ↦
      { rel := B₁.rel ∪ B₂.rel
        val_iff := fun x₁ x₂ hx p ↦ hx.elim (fun h ↦ B₁.val_iff x₁ x₂ h p)
          (fun h ↦ B₂.val_iff x₁ x₂ h p)
        mod_iff := fun op a₁ a₂ hcoh x₁ x₂ hx ↦ hx.elim
          (fun h ↦ B₁.mod_iff op a₁ a₂ (fun i ↦ (hcoh i).mono Set.subset_union_left) x₁ x₂ h)
          (fun h ↦ B₂.mod_iff op a₁ a₂ (fun i ↦ (hcoh i).mono Set.subset_union_right) x₁ x₂ h) }
    bot := { rel := ∅, val_iff := fun _ _ h ↦ h.elim, mod_iff := fun _ _ _ _ _ _ h ↦ h.elim }
    le_sup_left := fun _ _ ↦ Set.subset_union_left
    le_sup_right := fun _ _ ↦ Set.subset_union_right
    sup_le := fun _ _ _ h₁ h₂ ↦ Set.union_subset h₁ h₂
    bot_le := fun _ ↦ Set.empty_subset _
    __ := completeLatticeOfSup (LambdaBisimulation Λ X₁ X₂) fun 𝒮 ↦
      ⟨fun _ hB ↦ Set.subset_biUnion_of_mem hB, fun _ hB ↦ Set.iUnion₂_subset fun _ hB' ↦ hB hB'⟩ }

@[simp] theorem rel_bot_lambdaBisimulation {C : Type u'} [Category.{v'} C]
    {U_Top : C ⥤ TopCat.{u}} {T : C ⥤ C} {Φ : Type u_Φ}
    (Λ : GeometricModalSig.{u, u', v', w} U_Top T) (X₁ X₂ : GeometricModel U_Top T Φ) :
    (⊥ : LambdaBisimulation Λ X₁ X₂).rel = ∅ := rfl

@[simp] theorem rel_sup_lambdaBisimulation {C : Type u'} [Category.{v'} C]
    {U_Top : C ⥤ TopCat.{u}} {T : C ⥤ C} {Φ : Type u_Φ}
    {Λ : GeometricModalSig.{u, u', v', w} U_Top T} {X₁ X₂ : GeometricModel U_Top T Φ}
    (B₁ B₂ : LambdaBisimulation Λ X₁ X₂) :
    (B₁ ⊔ B₂).rel = B₁.rel ∪ B₂.rel := rfl

@[simp] theorem rel_sSup_lambdaBisimulation {C : Type u'} [Category.{v'} C]
    {U_Top : C ⥤ TopCat.{u}} {T : C ⥤ C} {Φ : Type u_Φ}
    {Λ : GeometricModalSig.{u, u', v', w} U_Top T} {X₁ X₂ : GeometricModel U_Top T Φ}
    (𝒮 : Set (LambdaBisimulation Λ X₁ X₂)) :
    (sSup 𝒮).rel = ⋃ B ∈ 𝒮, B.rel := rfl

/-- The top `Λ`-bisimulation relates exactly the `Λ`-bisimilar pairs of states. -/
theorem mem_top_lambdaBisimulation_iff {C : Type u'} [Category.{v'} C]
    {U_Top : C ⥤ TopCat.{u}} {T : C ⥤ C} {Φ : Type u_Φ}
    (Λ : GeometricModalSig.{u, u', v', w} U_Top T) {X₁ X₂ : GeometricModel U_Top T Φ}
    (x₁ : U_Top.obj X₁.coalg.V) (x₂ : U_Top.obj X₂.coalg.V) :
    (x₁, x₂) ∈ (⊤ : LambdaBisimulation Λ X₁ X₂).rel ↔ LambdaBisimilar Λ x₁ x₂ :=
  ⟨fun h ↦ ⟨⊤, h⟩, fun ⟨B, hB⟩ ↦ le_top (a := B) hB⟩

private lemma prop_be_lambis_dir {C : Type u'} [Category.{v'} C]
    {U_Top : C ⥤ TopCat.{u}} {T : C ⥤ C} {Φ : Type u_Φ}
    {Λ : GeometricModalSig.{u, u', v', w} U_Top T} (hME : Λ.IsMonotoneExtendable)
    {X₁ X₂ Y : GeometricModel U_Top T Φ} (f₁ : X₁ ⟶ Y) (f₂ : X₂ ⟶ Y) (op : Λ.Op)
    (a₁ : Fin (Λ.arity op) → Opens (U_Top.obj X₁.coalg.V))
    (a₂ : Fin (Λ.arity op) → Opens (U_Top.obj X₂.coalg.V))
    (hcoh : ∀ i, RelCoherent {p | U_Top.map f₁.toCoalgHom.f p.1 = U_Top.map f₂.toCoalgHom.f p.2}
      (a₁ i : Set _) (a₂ i : Set _))
    {u₁ : U_Top.obj X₁.coalg.V} {u₂ : U_Top.obj X₂.coalg.V}
    (hu : U_Top.map f₁.toCoalgHom.f u₁ = U_Top.map f₂.toCoalgHom.f u₂)
    (hmem : U_Top.map X₁.coalg.str u₁ ∈ (Λ.lifting op).app X₁.coalg.V a₁) :
    U_Top.map X₂.coalg.str u₂ ∈ (Λ.lifting op).app X₂.coalg.V a₂ := by
  obtain ⟨μ, hμ_mono, hμ_eq⟩ :=
    (OpenPredLifting.isMonotoneExtendable_iff _).mp
      ((GeometricModalSig.isMonotoneExtendable_iff Λ).mp hME op)
  let g₁ := U_Top.map f₁.toCoalgHom.f; let g₂ := U_Top.map f₂.toCoalgHom.f
  have hmem₁ : U_Top.map X₁.coalg.str u₁ ∈
      μ.app X₁.coalg.V (fun i ↦ (a₁ i : Set (U_Top.obj X₁.coalg.V))) := by
    rw [← μ.mem_toOpenPredLifting_app, hμ_eq]; exact hmem
  have hmem₂ : U_Top.map X₁.coalg.str u₁ ∈
      μ.app X₁.coalg.V (fun i ↦ g₁ ⁻¹' (g₁ '' (a₁ i : Set (U_Top.obj X₁.coalg.V)))) :=
    hμ_mono.mono X₁.coalg.V (fun i ↦ Set.subset_preimage_image g₁ _) hmem₁
  rw [μ.naturality f₁.toCoalgHom.f, Set.mem_preimage] at hmem₂
  have hsq : ∀ {A : GeometricModel U_Top T Φ} (f : A ⟶ Y) (u : U_Top.obj A.coalg.V),
      U_Top.map (T.map f.toCoalgHom.f) (U_Top.map A.coalg.str u) =
        U_Top.map Y.coalg.str (U_Top.map f.toCoalgHom.f u) := fun {A} f u ↦ by
    change (U_Top.map A.coalg.str ≫ U_Top.map (T.map f.toCoalgHom.f)) u =
      (U_Top.map f.toCoalgHom.f ≫ U_Top.map Y.coalg.str) u
    rw [← U_Top.map_comp, ← U_Top.map_comp, f.toCoalgHom.h]
  have hmem₃ : U_Top.map X₂.coalg.str u₂ ∈
      μ.app X₂.coalg.V (fun i ↦ g₂ ⁻¹' (g₁ '' (a₁ i : Set (U_Top.obj X₁.coalg.V)))) := by
    rw [μ.naturality f₂.toCoalgHom.f, Set.mem_preimage, hsq f₂ u₂, ← hu, ← hsq f₁ u₁]
    exact hmem₂
  have hmem₄ : U_Top.map X₂.coalg.str u₂ ∈
      μ.app X₂.coalg.V (fun i ↦ (a₂ i : Set (U_Top.obj X₂.coalg.V))) := by
    refine hμ_mono.mono X₂.coalg.V (fun i _ hx ↦ ?_) hmem₃
    obtain ⟨z₁, hz₁, hz⟩ := hx; exact (hcoh i z₁ _ hz).mp hz₁
  rw [← μ.mem_toOpenPredLifting_app, hμ_eq] at hmem₄; exact hmem₄

/-- Proposition `prop-be-lambis`: for a monotone extendable geometric modal signature `Λ`,
behavioral equivalence implies `Λ`-bisimilarity. -/
theorem prop_be_lambis {C : Type u'} [Category.{v'} C]
    {U_Top : C ⥤ TopCat.{u}} {T : C ⥤ C} {Φ : Type u_Φ}
    {Λ : GeometricModalSig.{u, u', v', w} U_Top T} (hME : Λ.IsMonotoneExtendable)
    {X₁ X₂ : GeometricModel U_Top T Φ}
    {x₁ : U_Top.obj X₁.coalg.V} {x₂ : U_Top.obj X₂.coalg.V}
    (h : BehavEquiv x₁ x₂) : LambdaBisimilar Λ x₁ x₂ := by
  obtain ⟨Y, f₁, f₂, hxy⟩ := h
  refine ⟨{ rel := {p | U_Top.map f₁.toCoalgHom.f p.1 = U_Top.map f₂.toCoalgHom.f p.2}
            val_iff := fun u₁ u₂ hu p ↦ by
              have h₁ := Set.ext_iff.mp (congrArg (fun s : Opens _ ↦ (s : Set _)) (f₁.val_eq p)) u₁
              have h₂ := Set.ext_iff.mp (congrArg (fun s : Opens _ ↦ (s : Set _)) (f₂.val_eq p)) u₂
              simp only [Opens.coe_comap, Set.mem_preimage, SetLike.mem_coe] at h₁ h₂
              rw [← h₁, ← h₂]; exact iff_of_eq (congrArg (· ∈ Y.val p) hu)
            mod_iff := fun op a₁ a₂ hcoh u₁ u₂ hu ↦
              ⟨prop_be_lambis_dir hME f₁ f₂ op a₁ a₂ hcoh hu,
                prop_be_lambis_dir hME f₂ f₁ op a₂ a₁
                  (fun i z₂ z₁ hz ↦ (hcoh i z₁ z₂ hz.symm).symm) hu.symm⟩ }, hxy⟩

/-- Remark (`L3517-3521`): on `CompHaus`, monotonicity of `Λ` alone implies behavioral equivalence
entails `Λ`-bisimilarity, via `GeometricModalSig.isMonotoneExtendable_of_isMonotone_compHaus`. -/
theorem behavEquiv_to_lambdaBisimilar_compHaus {T : CompHaus.{u} ⥤ CompHaus.{u}} {Φ : Type u_Φ}
    {Λ : GeometricModalSig.{u, u + 1, u, w} compHausToTop.{u} T} (hm : Λ.IsMonotone)
    {X₁ X₂ : GeometricModel compHausToTop.{u} T Φ}
    {x₁ : compHausToTop.obj X₁.coalg.V} {x₂ : compHausToTop.obj X₂.coalg.V}
    (h : BehavEquiv x₁ x₂) : LambdaBisimilar Λ x₁ x₂ :=
  prop_be_lambis (GeometricModalSig.isMonotoneExtendable_of_isMonotone_compHaus hm) h

end InclusionsAndLattice

/-! ### Compact sober equivalence via the two-model frame `E₂` (`thm-ksob-me-be`, `L3558-3579`) -/

section KSobEquivalence

/-- Two-model semantic equivalence `φ ≡₂ ψ` on `GML` formulas evaluated in fixed models `X₁`
and `X₂`. -/
def TwoFormulaEquiv {C : Type u'} [Category.{v'} C]
    {U_Top : C ⥤ TopCat.{u}} {T : C ⥤ C} {Φ : Type u_Φ}
    (Λ : GeometricModalSig.{u, u', v', w} U_Top T)
    (X₁ X₂ : GeometricModel U_Top T Φ)
    (φ ψ : GML.{u_Φ, w, v} Φ Λ.Op Λ.arity) : Prop :=
  φ.eval Λ X₁ = ψ.eval Λ X₁ ∧ φ.eval Λ X₂ = ψ.eval Λ X₂

private noncomputable def evalPairHom {C : Type u'} [Category.{v'} C]
    {U_Top : C ⥤ TopCat.{u}} {T : C ⥤ C} {Φ : Type u_Φ}
    (Λ : GeometricModalSig.{u, u', v', w} U_Top T)
    (X₁ X₂ : GeometricModel U_Top T Φ) :
    FrameHom (FinalFrame Φ Λ)
      (Opens (U_Top.obj X₁.coalg.V) × Opens (U_Top.obj X₂.coalg.V)) where
  toFun e := (FinalFrame.evalModelHom Φ Λ X₁ e, FinalFrame.evalModelHom Φ Λ X₂ e)
  map_inf' a b := Prod.ext (map_inf _ a b) (map_inf _ a b)
  map_top' := Prod.ext (map_top _) (map_top _)
  map_sSup' S := Prod.ext
    (by change FinalFrame.evalModelHom Φ Λ X₁ (sSup S) = sSup (Prod.fst '' _)
        rw [← Set.image_comp]; exact map_sSup (FinalFrame.evalModelHom Φ Λ X₁) S)
    (by change FinalFrame.evalModelHom Φ Λ X₂ (sSup S) = sSup (Prod.snd '' _)
        rw [← Set.image_comp]; exact map_sSup (FinalFrame.evalModelHom Φ Λ X₂) S)

/-- The two-model Lindenbaum–Tarski frame `E₂` of `GML(Φ, Λ)` modulo `≡₂`, realized as the
image subframe of `Opens (U_Top(X₁)) × Opens (U_Top(X₂))`. -/
noncomputable def TwoFrame {C : Type u'} [Category.{v'} C]
    {U_Top : C ⥤ TopCat.{u}} {T : C ⥤ C} {Φ : Type u_Φ}
    (Λ : GeometricModalSig.{u, u', v', w} U_Top T)
    (X₁ X₂ : GeometricModel U_Top T Φ) :
    Subframe (Opens (U_Top.obj X₁.coalg.V) × Opens (U_Top.obj X₂.coalg.V)) :=
  (evalPairHom Λ X₁ X₂).range

/-- Canonical subframe embedding `E₂ → Opens (U_Top(X₁)) × Opens (U_Top(X₂))` preserving `⊤`, `⊓`,
and arbitrary `sSup`. -/
noncomputable def twoFrameEmbed {C : Type u'} [Category.{v'} C]
    {U_Top : C ⥤ TopCat.{u}} {T : C ⥤ C} {Φ : Type u_Φ}
    (Λ : GeometricModalSig.{u, u', v', w} U_Top T)
    (X₁ X₂ : GeometricModel U_Top T Φ) :
    FrameHom (TwoFrame Λ X₁ X₂) (Opens (U_Top.obj X₁.coalg.V) × Opens (U_Top.obj X₂.coalg.V)) :=
  (TwoFrame Λ X₁ X₂).subtype

theorem twoFrameEmbed_injective {C : Type u'} [Category.{v'} C]
    {U_Top : C ⥤ TopCat.{u}} {T : C ⥤ C} {Φ : Type u_Φ}
    (Λ : GeometricModalSig.{u, u', v', w} U_Top T) (X₁ X₂ : GeometricModel U_Top T Φ) :
    Function.Injective (twoFrameEmbed Λ X₁ X₂) :=
  (TwoFrame Λ X₁ X₂).subtype_injective

private noncomputable def twoFrameProj₁ {C : Type u'} [Category.{v'} C]
    {U_Top : C ⥤ TopCat.{u}} {T : C ⥤ C} {Φ : Type u_Φ}
    (Λ : GeometricModalSig.{u, u', v', w} U_Top T) (X₁ X₂ : GeometricModel U_Top T Φ) :
    FrameHom (TwoFrame Λ X₁ X₂) (Opens (U_Top.obj X₁.coalg.V)) where
  toFun e := e.1.1; map_inf' _ _ := rfl; map_top' := rfl
  map_sSup' S := by change sSup (Prod.fst '' (Subtype.val '' S)) = _; rw [← Set.image_comp]; rfl

private noncomputable def twoFrameProj₂ {C : Type u'} [Category.{v'} C]
    {U_Top : C ⥤ TopCat.{u}} {T : C ⥤ C} {Φ : Type u_Φ}
    (Λ : GeometricModalSig.{u, u', v', w} U_Top T) (X₁ X₂ : GeometricModel U_Top T Φ) :
    FrameHom (TwoFrame Λ X₁ X₂) (Opens (U_Top.obj X₂.coalg.V)) where
  toFun e := e.1.2; map_inf' _ _ := rfl; map_top' := rfl
  map_sSup' S := by change sSup (Prod.snd '' (Subtype.val '' S)) = _; rw [← Set.image_comp]; rfl

/-- Quotient map sending a `GML` formula `φ` to its `≡₂`-class in `TwoFrame Λ X₁ X₂`. -/
noncomputable def toTwoFrame {C : Type u'} [Category.{v'} C]
    {U_Top : C ⥤ TopCat.{u}} {T : C ⥤ C} {Φ : Type u_Φ}
    {Λ : GeometricModalSig.{u, u', v', w} U_Top T} (hScott : Λ.IsScottCont)
    (X₁ X₂ : GeometricModel U_Top T Φ) (φ : GML.{u_Φ, w, v} Φ Λ.Op Λ.arity) : TwoFrame Λ X₁ X₂ :=
  (evalPairHom Λ X₁ X₂).rangeRestrict (toFinalFrame hScott φ)

@[simp] theorem toTwoFrame_coe {C : Type u'} [Category.{v'} C]
    {U_Top : C ⥤ TopCat.{u}} {T : C ⥤ C} {Φ : Type u_Φ}
    {Λ : GeometricModalSig.{u, u', v', w} U_Top T} (hScott : Λ.IsScottCont)
    (X₁ X₂ : GeometricModel U_Top T Φ) (φ : GML.{u_Φ, w, v} Φ Λ.Op Λ.arity) :
    ((toTwoFrame hScott X₁ X₂ φ : TwoFrame Λ X₁ X₂) :
      Opens (U_Top.obj X₁.coalg.V) × Opens (U_Top.obj X₂.coalg.V)) =
      (φ.eval Λ X₁, φ.eval Λ X₂) := by
  rw [toTwoFrame, FrameHom.coe_rangeRestrict]
  exact Prod.ext
    (by change FinalFrame.evalModelHom Φ Λ X₁ (toFinalFrame hScott φ) = _; simp)
    (by change FinalFrame.evalModelHom Φ Λ X₂ (toFinalFrame hScott φ) = _; simp)

theorem toTwoFrame_eq_iff {C : Type u'} [Category.{v'} C]
    {U_Top : C ⥤ TopCat.{u}} {T : C ⥤ C} {Φ : Type u_Φ}
    {Λ : GeometricModalSig.{u, u', v', w} U_Top T} (hScott : Λ.IsScottCont)
    (X₁ X₂ : GeometricModel U_Top T Φ) (φ ψ : GML.{u_Φ, w, v} Φ Λ.Op Λ.arity) :
    toTwoFrame hScott X₁ X₂ φ = toTwoFrame hScott X₁ X₂ ψ ↔ TwoFormulaEquiv Λ X₁ X₂ φ ψ := by
  rw [← Subtype.coe_inj, toTwoFrame_coe, toTwoFrame_coe, Prod.ext_iff]; rfl

private lemma toTwoFrame_top {C : Type u'} [Category.{v'} C]
    {U_Top : C ⥤ TopCat.{u}} {T : C ⥤ C} {Φ : Type u_Φ}
    {Λ : GeometricModalSig.{u, u', v', w} U_Top T} (hScott : Λ.IsScottCont)
    (X₁ X₂ : GeometricModel U_Top T Φ) :
    toTwoFrame hScott X₁ X₂ (.top : GML.{u_Φ, w, v} Φ Λ.Op Λ.arity) = ⊤ :=
  Subtype.ext (by rw [toTwoFrame_coe, GML.eval_top]; rfl)

private lemma toTwoFrame_and {C : Type u'} [Category.{v'} C]
    {U_Top : C ⥤ TopCat.{u}} {T : C ⥤ C} {Φ : Type u_Φ}
    {Λ : GeometricModalSig.{u, u', v', w} U_Top T} (hScott : Λ.IsScottCont)
    (X₁ X₂ : GeometricModel U_Top T Φ) (φ ψ : GML.{u_Φ, w, v} Φ Λ.Op Λ.arity) :
    toTwoFrame hScott X₁ X₂ (.and φ ψ) = toTwoFrame hScott X₁ X₂ φ ⊓ toTwoFrame hScott X₁ X₂ ψ :=
  Subtype.ext (by simp only [toTwoFrame_coe, GML.eval_and, Subframe.val_inf]; rfl)

private lemma toTwoFrame_or {C : Type u'} [Category.{v'} C]
    {U_Top : C ⥤ TopCat.{u}} {T : C ⥤ C} {Φ : Type u_Φ}
    {Λ : GeometricModalSig.{u, u', v', w} U_Top T} (hScott : Λ.IsScottCont)
    (X₁ X₂ : GeometricModel U_Top T Φ) {ι : Type v} (f : ι → GML.{u_Φ, w, v} Φ Λ.Op Λ.arity) :
    toTwoFrame hScott X₁ X₂ (.or f) = ⨆ i, toTwoFrame hScott X₁ X₂ (f i) := by
  apply Subtype.ext; rw [toTwoFrame_coe, GML.eval_or, GML.eval_or, Subframe.val_iSup]
  exact Prod.ext (by simp only [toTwoFrame_coe, Prod.fst_iSup])
    (by simp only [toTwoFrame_coe, Prod.snd_iSup])

private lemma cohEval₂_eq {C : Type u'} [Category.{v'} C]
    {U_Top : C ⥤ TopCat.{u}} {T : C ⥤ C} {Φ : Type u_Φ}
    (Λ : GeometricModalSig.{u, u', v', w} U_Top T)
    (X : GeometricModel U_Top T Φ) (c : CoherentGML Φ Λ.Op Λ.arity) :
    (c.toGML : GML.{u_Φ, w, v₁} Φ Λ.Op Λ.arity).eval Λ X =
      (c.toGML : GML.{u_Φ, w, v₂} Φ Λ.Op Λ.arity).eval Λ X := by
  induction c with
  | top => rfl
  | bot =>
    change (GML.bot : GML.{u_Φ, w, v₁} _ _ _).eval Λ X =
      (GML.bot : GML.{u_Φ, w, v₂} _ _ _).eval Λ X; simp only [GML.eval_bot]
  | var _ => rfl
  | and a b ih₁ ih₂ =>
    change (a.toGML.and b.toGML : GML.{u_Φ, w, v₁} _ _ _).eval Λ X =
      (a.toGML.and b.toGML : GML.{u_Φ, w, v₂} _ _ _).eval Λ X; simp only [GML.eval_and, ih₁, ih₂]
  | sup a b ih₁ ih₂ =>
    change (GML.sup a.toGML b.toGML : GML.{u_Φ, w, v₁} _ _ _).eval Λ X =
      (GML.sup a.toGML b.toGML : GML.{u_Φ, w, v₂} _ _ _).eval Λ X
    simp only [GML.eval_sup, ih₁, ih₂]
  | mod op args ih =>
    change (GML.mod op fun i ↦ (args i).toGML : GML.{u_Φ, w, v₁} _ _ _).eval Λ X =
      (GML.mod op fun i ↦ (args i).toGML : GML.{u_Φ, w, v₂} _ _ _).eval Λ X
    simp only [GML.eval_mod]; congr 2; funext i; exact ih i

private noncomputable def twoFrameRep {C : Type u'} [Category.{v'} C]
    {U_Top : C ⥤ TopCat.{u}} {T : C ⥤ C} {Φ : Type u_Φ}
    {Λ : GeometricModalSig.{u, u', v', w} U_Top T}
    {X₁ X₂ : GeometricModel U_Top T Φ} (w : TwoFrame Λ X₁ X₂) :
    GML.{u_Φ, w, max u_Φ w 0} Φ Λ.Op Λ.arity :=
  FinalFrame.rep ((FrameHom.rangeRestrict_surjective (evalPairHom Λ X₁ X₂) w).choose)

private lemma twoFrameRep_eval {C : Type u'} [Category.{v'} C]
    {U_Top : C ⥤ TopCat.{u}} {T : C ⥤ C} {Φ : Type u_Φ}
    {Λ : GeometricModalSig.{u, u', v', w} U_Top T} (hScott : Λ.IsScottCont)
    {X₁ X₂ : GeometricModel U_Top T Φ} (w : TwoFrame Λ X₁ X₂) :
    ((twoFrameRep w).eval Λ X₁, (twoFrameRep w).eval Λ X₂) =
      (w : Opens (U_Top.obj X₁.coalg.V) × Opens (U_Top.obj X₂.coalg.V)) := by
  let e := (FrameHom.rangeRestrict_surjective (evalPairHom Λ X₁ X₂) w).choose
  have he : (evalPairHom Λ X₁ X₂ e : _ × _) = (w : _ × _) := by
    rw [← FrameHom.coe_rangeRestrict]
    exact congrArg Subtype.val
      (FrameHom.rangeRestrict_surjective (evalPairHom Λ X₁ X₂) w).choose_spec
  have hev : ∀ X : GeometricModel U_Top T Φ,
      (twoFrameRep w).eval Λ X = FinalFrame.evalModelHom Φ Λ X e := fun X ↦ by
    rw [FinalFrame.evalModelHom_apply, ← evalModel_toFinalFrame hScott X (twoFrameRep w),
      twoFrameRep, toFinalFrame_rep]
  rw [hev X₁, hev X₂]; exact he

private lemma twoFrame_eq_biSup_coherent {C : Type u'} [Category.{v'} C]
    {U_Top : C ⥤ TopCat.{u}} {T : C ⥤ C} {Φ : Type u_Φ}
    {Λ : GeometricModalSig.{u, u', v', w} U_Top T}
    {X₁ X₂ : GeometricModel U_Top T Φ} (w : TwoFrame Λ X₁ X₂) :
    ∃ S : Set (CoherentGML Φ Λ.Op Λ.arity),
      (w : Opens (U_Top.obj X₁.coalg.V) × Opens (U_Top.obj X₂.coalg.V)) =
        (⨆ c ∈ S, (c.toGML : GML.{u_Φ, w, v} Φ Λ.Op Λ.arity).eval Λ X₁,
         ⨆ c ∈ S, (c.toGML : GML.{u_Φ, w, v} Φ Λ.Op Λ.arity).eval Λ X₂) := by
  let e := (FrameHom.rangeRestrict_surjective (evalPairHom Λ X₁ X₂) w).choose
  have he : (evalPairHom Λ X₁ X₂ e : _ × _) = (w : _ × _) := by
    rw [← FrameHom.coe_rangeRestrict]
    exact congrArg Subtype.val
      (FrameHom.rangeRestrict_surjective (evalPairHom Λ X₁ X₂) w).choose_spec
  have hpart : ∀ X : GeometricModel U_Top T Φ, FinalFrame.evalModelHom Φ Λ X e =
      ⨆ c ∈ (Quotient.out e).down, (c.toGML : GML.{u_Φ, w, v} Φ Λ.Op Λ.arity).eval Λ X := by
    intro X; rw [FinalFrame.evalModelHom_apply]
    conv_lhs => rw [← Quotient.out_eq e, FinalFrame.evalModel_mk]
    exact biSup_congr fun c _ ↦ cohEval₂_eq Λ X c
  refine ⟨(Quotient.out e).down, ?_⟩
  rw [← hpart X₁, ← hpart X₂]; exact he.symm

/-- If both `U_Top(X₁)` and `U_Top(X₂)` are compact topological spaces, then `TwoFrame Λ X₁ X₂`
is a compact frame (`Order.IsCompactFrame`). -/
theorem twoFrame_isCompactFrame {C : Type u'} [Category.{v'} C]
    {U_Top : C ⥤ TopCat.{u}} {T : C ⥤ C} {Φ : Type u_Φ}
    (Λ : GeometricModalSig.{u, u', v', w} U_Top T) (X₁ X₂ : GeometricModel U_Top T Φ)
    [CompactSpace (U_Top.obj X₁.coalg.V)] [CompactSpace (U_Top.obj X₂.coalg.V)] :
    Order.IsCompactFrame (TwoFrame Λ X₁ X₂) := by
  rw [Order.isCompactFrame_iff_exists_finset_sup_eq_top]
  intro S hS; classical
  have h1 : sSup ((twoFrameProj₁ Λ X₁ X₂) '' S) = ⊤ := by
    rw [← map_sSup (twoFrameProj₁ Λ X₁ X₂), hS, map_top]
  have h2 : sSup ((twoFrameProj₂ Λ X₁ X₂) '' S) = ⊤ := by
    rw [← map_sSup (twoFrameProj₂ Λ X₁ X₂), hS, map_top]
  obtain ⟨F₁, hF₁S, hF₁top⟩ := Order.isCompactFrame_iff_exists_finset_sup_eq_top.mp
    (Opens.isCompactFrame_iff_compactSpace.mpr inferInstance) _ h1
  obtain ⟨F₂, hF₂S, hF₂top⟩ := Order.isCompactFrame_iff_exists_finset_sup_eq_top.mp
    (Opens.isCompactFrame_iff_compactSpace.mpr inferInstance) _ h2
  choose g₁ hg₁ using fun u : F₁ ↦ hF₁S u.2; choose g₂ hg₂ using fun u : F₂ ↦ hF₂S u.2
  refine ⟨Finset.univ.image g₁ ∪ Finset.univ.image g₂, fun e he ↦ ?_, top_unique ?_⟩
  · rcases Finset.mem_union.mp he with h | h
    · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp h; exact (hg₁ u).1
    · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp h; exact (hg₂ u).1
  · exact ⟨hF₁top.symm.le.trans <| Finset.sup_le fun u hu ↦ (hg₁ ⟨u, hu⟩).2.symm.le.trans
        (Finset.le_sup (f := id)
          (Finset.mem_union_left _ (Finset.mem_image_of_mem g₁ (Finset.mem_univ _)))).1,
      hF₂top.symm.le.trans <| Finset.sup_le fun u hu ↦ (hg₂ ⟨u, hu⟩).2.symm.le.trans
        (Finset.le_sup (f := id)
          (Finset.mem_union_right _ (Finset.mem_image_of_mem g₂ (Finset.mem_univ _)))).2⟩

/-- Left evaluation point map `th₁ : U_Top(X₁) → Locale.PT (TwoFrame Λ X₁ X₂)`. -/
noncomputable def twoThPoint₁ {C : Type u'} [Category.{v'} C]
    {U_Top : C ⥤ TopCat.{u}} {T : C ⥤ C} {Φ : Type u_Φ}
    (Λ : GeometricModalSig.{u, u', v', w} U_Top T)
    (X₁ X₂ : GeometricModel U_Top T Φ) (x₁ : U_Top.obj X₁.coalg.V) :
    Locale.PT (TwoFrame Λ X₁ X₂) :=
  (Locale.localePointOfSpacePoint (U_Top.obj X₁.coalg.V) x₁).comp (twoFrameProj₁ Λ X₁ X₂)

/-- Right evaluation point map `th₂ : U_Top(X₂) → Locale.PT (TwoFrame Λ X₁ X₂)`. -/
noncomputable def twoThPoint₂ {C : Type u'} [Category.{v'} C]
    {U_Top : C ⥤ TopCat.{u}} {T : C ⥤ C} {Φ : Type u_Φ}
    (Λ : GeometricModalSig.{u, u', v', w} U_Top T)
    (X₁ X₂ : GeometricModel U_Top T Φ) (x₂ : U_Top.obj X₂.coalg.V) :
    Locale.PT (TwoFrame Λ X₁ X₂) :=
  (Locale.localePointOfSpacePoint (U_Top.obj X₂.coalg.V) x₂).comp (twoFrameProj₂ Λ X₁ X₂)

/-- `TwoFrame Λ X₁ X₂` is always spatial, separated by `twoThPoint₁` and `twoThPoint₂`. -/
theorem twoFrame_isSpatial {C : Type u'} [Category.{v'} C]
    {U_Top : C ⥤ TopCat.{u}} {T : C ⥤ C} {Φ : Type u_Φ}
    (Λ : GeometricModalSig.{u, u', v', w} U_Top T) (X₁ X₂ : GeometricModel U_Top T Φ) :
    Order.IsSpatial (TwoFrame Λ X₁ X₂) where
  exists_pt_of_not_le {u w} hnot := by
    by_cases h1 : u.1.1 ≤ w.1.1
    · have h2 : ¬ u.1.2 ≤ w.1.2 := fun h2 ↦ hnot ⟨h1, h2⟩
      rw [← SetLike.coe_subset_coe, Set.not_subset] at h2
      obtain ⟨x₂, hx₂u, hx₂w⟩ := h2; exact ⟨twoThPoint₂ Λ X₁ X₂ x₂, hx₂u, hx₂w⟩
    · rw [← SetLike.coe_subset_coe, Set.not_subset] at h1
      obtain ⟨x₁, hx₁u, hx₁w⟩ := h1; exact ⟨twoThPoint₁ Λ X₁ X₂ x₁, hx₁u, hx₁w⟩

/-- The compact sober space `Z₂ := pt(E₂)` in `KSobCat.{u}` associated to two models `X₁, X₂` over
`KSobCat.{u}`. -/
@[reducible, expose] noncomputable def twoSpace {T : KSobCat.{u} ⥤ KSobCat.{u}} {Φ : Type u_Φ}
    (Λ : GeometricModalSig.{u, u + 1, u, w} KSobProp.ι T)
    (X₁ X₂ : GeometricModel KSobProp.ι T Φ) : KSobCat.{u} :=
  let _ : CompactSpace (KSobProp.ι.obj X₁.coalg.V) := X₁.coalg.V.property.1
  let _ : CompactSpace (KSobProp.ι.obj X₂.coalg.V) := X₂.coalg.V.property.1
  let _ : Order.IsCompactFrame (TwoFrame Λ X₁ X₂) := twoFrame_isCompactFrame Λ X₁ X₂
  let _ : Order.IsSpatial (TwoFrame Λ X₁ X₂) := twoFrame_isSpatial Λ X₁ X₂
  ⟨TopCat.of (Locale.PT (TwoFrame Λ X₁ X₂)),
    Locale.PT.compactSpace_of_isCompactFrame_of_isSpatial, inferInstance, inferInstance⟩

private noncomputable def twoThMapOf {T : KSobCat.{u} ⥤ KSobCat.{u}} {Φ : Type u_Φ}
    (Λ : GeometricModalSig.{u, u + 1, u, w} KSobProp.ι T)
    (X₁ X₂ X : GeometricModel KSobProp.ι T Φ)
    (proj : FrameHom (TwoFrame Λ X₁ X₂) (Opens (KSobProp.ι.obj X.coalg.V))) :
    X.coalg.V ⟶ twoSpace Λ X₁ X₂ :=
  KSobProp.fullyFaithfulι.preimage (TopCat.ofHom
    ⟨fun x ↦ (Locale.localePointOfSpacePoint (KSobProp.ι.obj X.coalg.V) x).comp proj,
      continuous_def.mpr fun U hU ↦ by
        obtain ⟨e, rfl⟩ := (Locale.PT.isOpen_iff (TwoFrame Λ X₁ X₂) U).mp hU
        exact (proj e).isOpen⟩)

private lemma comap_twoThMapOf_spatial {T : KSobCat.{u} ⥤ KSobCat.{u}} {Φ : Type u_Φ}
    (Λ : GeometricModalSig.{u, u + 1, u, w} KSobProp.ι T)
    (X₁ X₂ X : GeometricModel KSobProp.ι T Φ)
    (proj : FrameHom (TwoFrame Λ X₁ X₂) (Opens (KSobProp.ι.obj X.coalg.V)))
    (e : TwoFrame Λ X₁ X₂) :
    Opens.comap (KSobProp.ι.map (twoThMapOf Λ X₁ X₂ X proj)).hom
      (Locale.spatialOpenHom (TwoFrame Λ X₁ X₂) e) = proj e := by
  ext x; rw [twoThMapOf, KSobProp.fullyFaithfulι.map_preimage]; rfl

private noncomputable def twoOpenGen {T : KSobCat.{u} ⥤ KSobCat.{u}} {Φ : Type u_Φ}
    (Λ : GeometricModalSig.{u, u + 1, u, w} KSobProp.ι T)
    (X₁ X₂ : GeometricModel KSobProp.ι T Φ)
    (p : Σ op : Λ.Op, Fin (Λ.arity op) → TwoFrame Λ X₁ X₂) :
    Opens (KSobProp.ι.obj (T.obj (twoSpace Λ X₁ X₂))) :=
  (Λ.lifting p.1).app (twoSpace Λ X₁ X₂)
    (fun r ↦ Locale.spatialOpenHom (TwoFrame Λ X₁ X₂) (p.2 r))

private noncomputable def twoElemGen {T : KSobCat.{u} ⥤ KSobCat.{u}} {Φ : Type u_Φ}
    {Λ : GeometricModalSig.{u, u + 1, u, w} KSobProp.ι T} (hScott : Λ.IsScottCont)
    (X₁ X₂ : GeometricModel KSobProp.ι T Φ)
    (p : Σ op : Λ.Op, Fin (Λ.arity op) → TwoFrame Λ X₁ X₂) : TwoFrame Λ X₁ X₂ :=
  toTwoFrame hScott X₁ X₂ (.mod p.1 (fun r ↦ twoFrameRep (p.2 r)))

private lemma frameHom_map_iInf_fin {L M : Type*} [Order.Frame L] [Order.Frame M]
    (f : FrameHom L M) {ι : Type*} [Finite ι] (g : ι → L) :
    f (⨅ i, g i) = ⨅ i, f (g i) := by
  have := Fintype.ofFinite ι
  have h1 : (⨅ i, g i) = Finset.univ.inf g :=
    le_antisymm (Finset.le_inf fun i _ ↦ iInf_le g i)
      (le_iInf fun i ↦ Finset.inf_le (Finset.mem_univ i))
  have h2 : (⨅ i, f (g i)) = Finset.univ.inf (fun i ↦ f (g i)) :=
    le_antisymm (Finset.le_inf fun i _ ↦ iInf_le (fun j ↦ f (g j)) i)
      (le_iInf fun i ↦ Finset.inf_le (Finset.mem_univ i))
  rw [h1, h2]; exact map_finset_inf f Finset.univ g

private lemma finset_inf_eq_iInf_sub {L : Type*} [CompleteLattice L] {α : Type*}
    (F : Finset α) (g : α → L) : F.inf g = ⨅ p : F, g p.1 :=
  le_antisymm (le_iInf fun p ↦ Finset.inf_le p.2)
    (Finset.le_inf fun p hp ↦ iInf_le (fun q : F ↦ g q.1) ⟨p, hp⟩)

private lemma lem_delta_weldef_proj {T : KSobCat.{u} ⥤ KSobCat.{u}} {Φ : Type u_Φ}
    {Λ : GeometricModalSig.{u, u + 1, u, w} KSobProp.ι T} (hScott : Λ.IsScottCont)
    (X₁ X₂ X : GeometricModel KSobProp.ι T Φ)
    (proj : FrameHom (TwoFrame Λ X₁ X₂) (Opens (KSobProp.ι.obj X.coalg.V)))
    (hrep : ∀ e : TwoFrame Λ X₁ X₂, (twoFrameRep e).eval Λ X = proj e)
    (hto : ∀ φ : GML.{u_Φ, w, max u_Φ w 0} Φ Λ.Op Λ.arity,
      proj (toTwoFrame hScott X₁ X₂ φ) = φ.eval Λ X)
    {I : Type v₁} {K : Type v₂} {J : I → Type v₃} [∀ i, Finite (J i)]
    {L : K → Type v₄} [∀ k, Finite (L k)]
    (pL : ∀ i, J i → Σ op : Λ.Op, Fin (Λ.arity op) → TwoFrame Λ X₁ X₂)
    (pR : ∀ k, L k → Σ op : Λ.Op, Fin (Λ.arity op) → TwoFrame Λ X₁ X₂)
    (hLe :
      (⨆ i : I, ⨅ j : J i, twoOpenGen Λ X₁ X₂ (pL i j)) ≤
      (⨆ k : K, ⨅ l : L k, twoOpenGen Λ X₁ X₂ (pR k l))) :
    proj (⨆ i : I, ⨅ j : J i, twoElemGen hScott X₁ X₂ (pL i j)) ≤
    proj (⨆ k : K, ⨅ l : L k, twoElemGen hScott X₁ X₂ (pR k l)) := by
  let th := twoThMapOf Λ X₁ X₂ X proj
  have hev : ∀ p : Σ op : Λ.Op, Fin (Λ.arity op) → TwoFrame Λ X₁ X₂,
      proj (twoElemGen hScott X₁ X₂ p) =
        Opens.comap (KSobProp.ι.map X.coalg.str).hom
          (Opens.comap (KSobProp.ι.map (T.map th)).hom (twoOpenGen Λ X₁ X₂ p)) := fun p ↦ by
    rw [twoElemGen, hto, GML.eval_mod, twoOpenGen, ← (Λ.lifting p.1).naturality th]
    congr 2; funext r; rw [comap_twoThMapOf_spatial, hrep]
  have hcom := OrderHomClass.mono (Opens.comap (KSobProp.ι.map X.coalg.str).hom)
    (OrderHomClass.mono (Opens.comap (KSobProp.ι.map (T.map th)).hom) hLe)
  rw [map_iSup, map_iSup, map_iSup, map_iSup] at hcom; rw [map_iSup, map_iSup]
  simp only [frameHom_map_iInf_fin] at hcom ⊢; simpa only [hev] using hcom

private lemma lem_delta_weldef_le_two {T : KSobCat.{u} ⥤ KSobCat.{u}} {Φ : Type u_Φ}
    {Λ : GeometricModalSig.{u, u + 1, u, w} KSobProp.ι T} (hScott : Λ.IsScottCont)
    (X₁ X₂ : GeometricModel KSobProp.ι T Φ)
    {I : Type v₁} {K : Type v₂} {J : I → Type v₃} [∀ i, Finite (J i)]
    {L : K → Type v₄} [∀ k, Finite (L k)]
    (pL : ∀ i, J i → Σ op : Λ.Op, Fin (Λ.arity op) → TwoFrame Λ X₁ X₂)
    (pR : ∀ k, L k → Σ op : Λ.Op, Fin (Λ.arity op) → TwoFrame Λ X₁ X₂)
    (hLe :
      (⨆ i : I, ⨅ j : J i, twoOpenGen Λ X₁ X₂ (pL i j)) ≤
      (⨆ k : K, ⨅ l : L k, twoOpenGen Λ X₁ X₂ (pR k l))) :
    (⨆ i : I, ⨅ j : J i, twoElemGen hScott X₁ X₂ (pL i j)) ≤
    (⨆ k : K, ⨅ l : L k, twoElemGen hScott X₁ X₂ (pR k l)) :=
  ⟨lem_delta_weldef_proj hScott X₁ X₂ X₁ (twoFrameProj₁ Λ X₁ X₂)
      (fun e ↦ congrArg Prod.fst (twoFrameRep_eval hScott e))
      (fun φ ↦ congrArg Prod.fst (toTwoFrame_coe hScott X₁ X₂ φ)) pL pR hLe,
   lem_delta_weldef_proj hScott X₁ X₂ X₂ (twoFrameProj₂ Λ X₁ X₂)
      (fun e ↦ congrArg Prod.snd (twoFrameRep_eval hScott e))
      (fun φ ↦ congrArg Prod.snd (toTwoFrame_coe hScott X₁ X₂ φ)) pL pR hLe⟩

private lemma lift_eq_twoOpenGen {T : KSobCat.{u} ⥤ KSobCat.{u}} {Φ : Type u_Φ}
    (Λ : GeometricModalSig.{u, u + 1, u, w} KSobProp.ι T)
    (X₁ X₂ : GeometricModel KSobProp.ι T Φ) (op : Λ.Op)
    (a : Fin (Λ.arity op) → Opens (KSobProp.ι.obj (twoSpace Λ X₁ X₂))) :
    ∃ e : Fin (Λ.arity op) → TwoFrame Λ X₁ X₂,
      (Λ.lifting op).app (twoSpace Λ X₁ X₂) a = twoOpenGen Λ X₁ X₂ ⟨op, e⟩ := by
  choose e he using fun r : Fin (Λ.arity op) ↦
    Locale.spatialOpenHom_surjective (L := TwoFrame Λ X₁ X₂) (a r)
  exact ⟨e, by
    rw [show a = fun r ↦ Locale.spatialOpenHom _ (e r) from funext fun r ↦ (he r).symm]
    rfl⟩

private lemma exists_finset_twoOpenGen {T : KSobCat.{u} ⥤ KSobCat.{u}} {Φ : Type u_Φ}
    (Λ : GeometricModalSig.{u, u + 1, u, w} KSobProp.ι T) (hChar : Λ.IsCharacteristic)
    (X₁ X₂ : GeometricModel KSobProp.ι T Φ)
    (U : Opens (KSobProp.ι.obj (T.obj (twoSpace Λ X₁ X₂)))) :
    ∀ x ∈ U, ∃ F : Finset (Σ op : Λ.Op, Fin (Λ.arity op) → TwoFrame Λ X₁ X₂),
      x ∈ F.inf (twoOpenGen Λ X₁ X₂) ∧ F.inf (twoOpenGen Λ X₁ X₂) ≤ U := by
  classical
  let S_sub : Set (Set (KSobProp.ι.obj (T.obj (twoSpace Λ X₁ X₂)))) :=
    {s | ∃ (op : Λ.Op) (a : Fin (Λ.arity op) → Opens (KSobProp.ι.obj (twoSpace Λ X₁ X₂))),
      s = ((Λ.lifting op).app (twoSpace Λ X₁ X₂) a : Set _)}
  let sU : Set (KSobProp.ι.obj (T.obj (twoSpace Λ X₁ X₂))) := U
  have hgen : TopologicalSpace.GenerateOpen S_sub sU := by
    have hU : IsOpen sU := U.isOpen; rw [hChar (twoSpace Λ X₁ X₂)] at hU; exact hU
  have hind : ∀ s : Set (KSobProp.ι.obj (T.obj (twoSpace Λ X₁ X₂))),
      TopologicalSpace.GenerateOpen S_sub s →
      ∀ x ∈ s, ∃ F : Finset (Σ op : Λ.Op, Fin (Λ.arity op) → TwoFrame Λ X₁ X₂),
        x ∈ F.inf (twoOpenGen Λ X₁ X₂) ∧
          ((F.inf (twoOpenGen Λ X₁ X₂) : Opens _) : Set _) ⊆ s := by
    intro s hs; induction hs with
    | basic _ hs =>
      obtain ⟨op, a, rfl⟩ := hs; obtain ⟨e, ha⟩ := lift_eq_twoOpenGen Λ X₁ X₂ op a
      intro x hx; rw [ha] at hx ⊢; exact ⟨{⟨op, e⟩}, by simpa using hx, by simp⟩
    | univ => intro x _; exact ⟨∅, by simp, Set.subset_univ _⟩
    | inter _ _ _ _ ih₁ ih₂ =>
      intro x ⟨hx₁, hx₂⟩; obtain ⟨F₁, hF₁, hs₁⟩ := ih₁ x hx₁; obtain ⟨F₂, hF₂, hs₂⟩ := ih₂ x hx₂
      refine ⟨F₁ ∪ F₂, by rw [Finset.inf_union]; exact ⟨hF₁, hF₂⟩, ?_⟩
      rw [Finset.inf_union]
      exact Set.subset_inter (SetLike.coe_subset_coe.mpr inf_le_left |>.trans hs₁)
        (SetLike.coe_subset_coe.mpr inf_le_right |>.trans hs₂)
    | sUnion 𝒮 _ ih =>
      intro x ⟨s, hs𝒮, hxs⟩; obtain ⟨F, hFx, hFsub⟩ := ih s hs𝒮 x hxs
      exact ⟨F, hFx, hFsub.trans (Set.subset_sUnion_of_mem hs𝒮)⟩
  intro x hx; obtain ⟨F, hFx, hFsub⟩ := hind sU hgen x hx
  exact ⟨F, hFx, SetLike.coe_subset_coe.mp hFsub⟩

private lemma open_eq_iSup_twoOpenGen {T : KSobCat.{u} ⥤ KSobCat.{u}} {Φ : Type u_Φ}
    (Λ : GeometricModalSig.{u, u + 1, u, w} KSobProp.ι T) (hChar : Λ.IsCharacteristic)
    (X₁ X₂ : GeometricModel KSobProp.ι T Φ)
    (U : Opens (KSobProp.ι.obj (T.obj (twoSpace Λ X₁ X₂)))) :
    U = ⨆ F : {F : Finset (Σ op : Λ.Op, Fin (Λ.arity op) → TwoFrame Λ X₁ X₂) //
        F.inf (twoOpenGen Λ X₁ X₂) ≤ U}, F.1.inf (twoOpenGen Λ X₁ X₂) := by
  refine le_antisymm (fun x hx ↦ ?_) (iSup_le fun F ↦ F.2)
  obtain ⟨F, hFx, hFU⟩ := exists_finset_twoOpenGen Λ hChar X₁ X₂ U x hx
  rw [Opens.mem_iSup]; exact ⟨⟨F, hFU⟩, hFx⟩

private noncomputable def twoDeltaHom {T : KSobCat.{u} ⥤ KSobCat.{u}} {Φ : Type u_Φ}
    {Λ : GeometricModalSig.{u, u + 1, u, w} KSobProp.ι T}
    (hScott : Λ.IsScottCont) (hChar : Λ.IsCharacteristic)
    (X₁ X₂ : GeometricModel KSobProp.ι T Φ) :
    FrameHom (Opens (KSobProp.ι.obj (T.obj (twoSpace Λ X₁ X₂)))) (TwoFrame Λ X₁ X₂) where
  toFun U := ⨆ F : {F : Finset (Σ op : Λ.Op, Fin (Λ.arity op) → TwoFrame Λ X₁ X₂) //
      F.inf (twoOpenGen Λ X₁ X₂) ≤ U}, F.1.inf (twoElemGen hScott X₁ X₂)
  map_top' := top_unique <| le_trans (by simp) (le_iSup
    (fun F : {F : Finset _ // F.inf (twoOpenGen Λ X₁ X₂) ≤ ⊤} ↦
      F.1.inf (twoElemGen hScott X₁ X₂)) ⟨∅, le_top⟩)
  map_inf' U V := by
    classical
    refine le_antisymm (le_inf
      (iSup_le fun F ↦ le_iSup (fun G : {G : Finset _ // G.inf (twoOpenGen Λ X₁ X₂) ≤ U} ↦
        G.1.inf (twoElemGen hScott X₁ X₂)) ⟨F.1, F.2.trans inf_le_left⟩)
      (iSup_le fun F ↦ le_iSup (fun G : {G : Finset _ // G.inf (twoOpenGen Λ X₁ X₂) ≤ V} ↦
        G.1.inf (twoElemGen hScott X₁ X₂)) ⟨F.1, F.2.trans inf_le_right⟩)) ?_
    rw [iSup_inf_eq]; refine iSup_le fun F₁ ↦ ?_; rw [inf_iSup_eq]; refine iSup_le fun F₂ ↦ ?_
    have hinf : (F₁.1 ∪ F₂.1).inf (twoOpenGen Λ X₁ X₂) ≤ U ⊓ V := by
      rw [Finset.inf_union]; exact inf_le_inf F₁.2 F₂.2
    simpa [Finset.inf_union] using le_iSup
      (fun G : {G : Finset _ // G.inf (twoOpenGen Λ X₁ X₂) ≤ U ⊓ V} ↦
        G.1.inf (twoElemGen hScott X₁ X₂)) ⟨F₁.1 ∪ F₂.1, hinf⟩
  map_sSup' 𝒮 := by
    have hmono : ∀ U V, U ≤ V →
        (⨆ F : {F : Finset _ // F.inf (twoOpenGen Λ X₁ X₂) ≤ U},
          F.1.inf (twoElemGen hScott X₁ X₂)) ≤
        (⨆ F : {F : Finset _ // F.inf (twoOpenGen Λ X₁ X₂) ≤ V},
          F.1.inf (twoElemGen hScott X₁ X₂)) := fun _ _ hUV ↦
      iSup_le fun F ↦ le_iSup (fun G : {G : Finset _ // G.inf (twoOpenGen Λ X₁ X₂) ≤ _} ↦
        G.1.inf (twoElemGen hScott X₁ X₂)) ⟨F.1, F.2.trans hUV⟩
    refine le_antisymm (iSup_le fun F ↦ ?_)
      (sSup_le fun _ ⟨U, hU, hEq⟩ ↦ hEq ▸ hmono U (sSup 𝒮) (le_sSup hU))
    let Idx := {p : Σ U : 𝒮, Finset (Σ op : Λ.Op, Fin (Λ.arity op) → TwoFrame Λ X₁ X₂) //
      p.2.inf (twoOpenGen Λ X₁ X₂) ≤ p.1.1}
    have hopen : (⨆ _ : PUnit.{1}, ⨅ p : F.1, twoOpenGen Λ X₁ X₂ p.1) ≤
        ⨆ q : Idx, ⨅ p : q.1.2, twoOpenGen Λ X₁ X₂ p.1 := by
      refine iSup_le fun _ ↦ ?_; rw [← finset_inf_eq_iInf_sub]
      refine F.2.trans (sSup_le fun U hU ↦ ?_); rw [open_eq_iSup_twoOpenGen Λ hChar X₁ X₂ U]
      refine iSup_le fun G ↦ ?_
      simpa [← finset_inf_eq_iInf_sub] using
        le_iSup (fun q : Idx ↦ ⨅ p : q.1.2, twoOpenGen Λ X₁ X₂ p.1) ⟨⟨⟨U, hU⟩, G.1⟩, G.2⟩
    have hwel := lem_delta_weldef_le_two hScott X₁ X₂
      (fun _ (p : F.1) ↦ p.1) (fun (q : Idx) (p : q.1.2) ↦ p.1) hopen
    rw [show F.1.inf (twoElemGen hScott X₁ X₂) =
        ⨆ _ : PUnit.{1}, ⨅ p : F.1, twoElemGen hScott X₁ X₂ p.1 from
      (finset_inf_eq_iInf_sub F.1 _).trans ciSup_const.symm]
    refine hwel.trans (iSup_le fun q ↦ ?_)
    rw [(finset_inf_eq_iInf_sub q.1.2 (twoElemGen hScott X₁ X₂)).symm]
    exact (le_iSup (fun G : {G : Finset _ // G.inf (twoOpenGen Λ X₁ X₂) ≤ q.1.1.1} ↦
      G.1.inf (twoElemGen hScott X₁ X₂)) ⟨q.1.2, q.2⟩).trans (le_sSup ⟨q.1.1.1, q.1.1.2, rfl⟩)

private lemma twoDeltaHom_twoOpenGen {T : KSobCat.{u} ⥤ KSobCat.{u}} {Φ : Type u_Φ}
    {Λ : GeometricModalSig.{u, u + 1, u, w} KSobProp.ι T}
    (hScott : Λ.IsScottCont) (hChar : Λ.IsCharacteristic)
    (X₁ X₂ : GeometricModel KSobProp.ι T Φ)
    (p : Σ op : Λ.Op, Fin (Λ.arity op) → TwoFrame Λ X₁ X₂) :
    twoDeltaHom hScott hChar X₁ X₂ (twoOpenGen Λ X₁ X₂ p) = twoElemGen hScott X₁ X₂ p := by
  refine le_antisymm (iSup_le fun F ↦ ?_) (le_trans (by simp) (le_iSup
    (fun F : {F : Finset _ // F.inf (twoOpenGen Λ X₁ X₂) ≤ twoOpenGen Λ X₁ X₂ p} ↦
      F.1.inf (twoElemGen hScott X₁ X₂)) ⟨{p}, by simp⟩))
  have hopen : (⨆ _ : PUnit.{1}, ⨅ q : F.1, twoOpenGen Λ X₁ X₂ q.1) ≤
      ⨆ _ : PUnit.{1}, ⨅ q : ({p} : Finset _), twoOpenGen Λ X₁ X₂ q.1 :=
    iSup_le fun _ ↦ le_trans (by
      rw [← finset_inf_eq_iInf_sub, ← finset_inf_eq_iInf_sub, Finset.inf_singleton]
      exact F.2) (le_iSup _ PUnit.unit)
  have hwel := lem_delta_weldef_le_two hScott X₁ X₂
    (fun _ (q : F.1) ↦ q.1) (fun _ (q : ({p} : Finset _)) ↦ q.1) hopen
  have h1 : (⨆ _ : PUnit.{1}, ⨅ q : F.1, twoElemGen hScott X₁ X₂ q.1) =
      F.1.inf (twoElemGen hScott X₁ X₂) := ciSup_const.trans (finset_inf_eq_iInf_sub F.1 _).symm
  have h2 : (⨆ _ : PUnit.{1}, ⨅ q : ({p} : Finset _), twoElemGen hScott X₁ X₂ q.1) =
      twoElemGen hScott X₁ X₂ p := by
        rw [← finset_inf_eq_iInf_sub, Finset.inf_singleton]; exact ciSup_const
  rwa [h1, h2] at hwel

/-- Coalgebra structure map `ζ₂ : Z₂ ⟶ T Z₂` induced by `k_{T Z₂}⁻¹ ∘ pt(δ₂)`. -/
noncomputable def twoCoalgStr {T : KSobCat.{u} ⥤ KSobCat.{u}} {Φ : Type u_Φ}
    {Λ : GeometricModalSig.{u, u + 1, u, w} KSobProp.ι T}
    (hScott : Λ.IsScottCont) (hChar : Λ.IsCharacteristic)
    (X₁ X₂ : GeometricModel KSobProp.ι T Φ) :
    twoSpace Λ X₁ X₂ ⟶ T.obj (twoSpace Λ X₁ X₂) :=
  let _ : T0Space (KSobProp.ι.obj (T.obj (twoSpace Λ X₁ X₂))) :=
    (T.obj (twoSpace Λ X₁ X₂)).property.2.1
  let _ : QuasiSober (KSobProp.ι.obj (T.obj (twoSpace Λ X₁ X₂))) :=
    (T.obj (twoSpace Λ X₁ X₂)).property.2.2
  KSobProp.fullyFaithfulι.preimage (TopCat.ofHom
    ⟨fun γ ↦ (Locale.homeomorphPTOpens (KSobProp.ι.obj (T.obj (twoSpace Λ X₁ X₂)))).symm
        (γ.comp (twoDeltaHom hScott hChar X₁ X₂)),
      (Locale.homeomorphPTOpens (KSobProp.ι.obj (T.obj (twoSpace Λ X₁ X₂)))).symm.continuous.comp
        (continuous_def.mpr fun S hS ↦ by
          obtain ⟨u, rfl⟩ := (Locale.PT.isOpen_iff _ S).mp hS
          exact ⟨twoDeltaHom hScott hChar X₁ X₂ u, rfl⟩)⟩)

private lemma mem_twoOpenGen_twoCoalgStr_iff {T : KSobCat.{u} ⥤ KSobCat.{u}} {Φ : Type u_Φ}
    {Λ : GeometricModalSig.{u, u + 1, u, w} KSobProp.ι T}
    (hScott : Λ.IsScottCont) (hChar : Λ.IsCharacteristic)
    (X₁ X₂ : GeometricModel KSobProp.ι T Φ) (γ : Locale.PT (TwoFrame Λ X₁ X₂))
    (op : Λ.Op) (e : Fin (Λ.arity op) → TwoFrame Λ X₁ X₂) :
    KSobProp.ι.map (twoCoalgStr hScott hChar X₁ X₂) γ ∈ twoOpenGen Λ X₁ X₂ ⟨op, e⟩ ↔
      γ (twoElemGen hScott X₁ X₂ ⟨op, e⟩) := by
  let _ : T0Space (KSobProp.ι.obj (T.obj (twoSpace Λ X₁ X₂))) :=
    (T.obj (twoSpace Λ X₁ X₂)).property.2.1
  let _ : QuasiSober (KSobProp.ι.obj (T.obj (twoSpace Λ X₁ X₂))) :=
    (T.obj (twoSpace Λ X₁ X₂)).property.2.2
  rw [twoCoalgStr, KSobProp.fullyFaithfulι.map_preimage]
  change (Locale.homeomorphPTOpens (KSobProp.ι.obj (T.obj (twoSpace Λ X₁ X₂)))).symm
      (γ.comp (twoDeltaHom hScott hChar X₁ X₂)) ∈ twoOpenGen Λ X₁ X₂ ⟨op, e⟩ ↔ _
  rw [Locale.mem_open_homeomorphPTOpens_symm_iff, FrameHom.comp_apply, twoDeltaHom_twoOpenGen]

/-- The compact sober geometric `T`-model `M₂` built on `Z₂ = pt(E₂)` for fixed `X₁, X₂`. -/
@[reducible, expose] noncomputable def twoModel {T : KSobCat.{u} ⥤ KSobCat.{u}} {Φ : Type u_Φ}
    {Λ : GeometricModalSig.{u, u + 1, u, w} KSobProp.ι T}
    (hScott : Λ.IsScottCont) (hChar : Λ.IsCharacteristic)
    (X₁ X₂ : GeometricModel KSobProp.ι T Φ) :
    GeometricModel KSobProp.ι T Φ where
  coalg := { V := twoSpace Λ X₁ X₂, str := twoCoalgStr hScott hChar X₁ X₂ }
  val p := Locale.spatialOpenHom (TwoFrame Λ X₁ X₂)
    (toTwoFrame hScott X₁ X₂ (.var p : GML.{u_Φ, w, max u_Φ w 0} Φ Λ.Op Λ.arity))

private lemma twoElemGen_toTwoFrame {T : KSobCat.{u} ⥤ KSobCat.{u}} {Φ : Type u_Φ}
    {Λ : GeometricModalSig.{u, u + 1, u, w} KSobProp.ι T} (hScott : Λ.IsScottCont)
    (X₁ X₂ : GeometricModel KSobProp.ι T Φ) (op : Λ.Op)
    (args : Fin (Λ.arity op) → GML.{u_Φ, w, v} Φ Λ.Op Λ.arity) :
    twoElemGen hScott X₁ X₂ ⟨op, fun r ↦ toTwoFrame hScott X₁ X₂ (args r)⟩ =
      toTwoFrame hScott X₁ X₂ (.mod op args) := by
  apply Subtype.ext; rw [twoElemGen, toTwoFrame_coe, toTwoFrame_coe, GML.eval_mod, GML.eval_mod]
  refine Prod.ext ?_ ?_
  · dsimp only; congr 2; funext r; exact (congrArg Prod.fst
      (twoFrameRep_eval hScott (toTwoFrame hScott X₁ X₂ (args r)))).trans
      (congrArg Prod.fst (toTwoFrame_coe hScott X₁ X₂ (args r)))
  · dsimp only; congr 2; funext r; exact (congrArg Prod.snd
      (twoFrameRep_eval hScott (toTwoFrame hScott X₁ X₂ (args r)))).trans
      (congrArg Prod.snd (toTwoFrame_coe hScott X₁ X₂ (args r)))

/-- Truth lemma for `twoModel`: `M₂, γ ⊩ φ` iff `γ([φ]₂)`. -/
theorem twoModel_models_iff {T : KSobCat.{u} ⥤ KSobCat.{u}} {Φ : Type u_Φ}
    {Λ : GeometricModalSig.{u, u + 1, u, w} KSobProp.ι T}
    (hScott : Λ.IsScottCont) (hChar : Λ.IsCharacteristic)
    (X₁ X₂ : GeometricModel KSobProp.ι T Φ) (γ : Locale.PT (TwoFrame Λ X₁ X₂))
    (φ : GML.{u_Φ, w, v} Φ Λ.Op Λ.arity) :
    φ.models Λ (twoModel hScott hChar X₁ X₂) γ ↔ γ (toTwoFrame hScott X₁ X₂ φ) := by
  induction φ generalizing γ with
  | top => rw [GML.models_iff, GML.eval_top, toTwoFrame_top, map_top]; trivial
  | var p =>
    rw [GML.models_iff, GML.eval_var]
    change γ ∈ Locale.spatialOpenHom (TwoFrame Λ X₁ X₂)
        (toTwoFrame hScott X₁ X₂ (.var p : GML.{u_Φ, w, max u_Φ w 0} Φ Λ.Op Λ.arity)) ↔ _
    rw [Locale.mem_spatialOpenHom_iff, show toTwoFrame hScott X₁ X₂
        (.var p : GML.{u_Φ, w, max u_Φ w 0} Φ Λ.Op Λ.arity) =
      toTwoFrame hScott X₁ X₂ (.var p : GML.{u_Φ, w, v} Φ Λ.Op Λ.arity) from
      Subtype.ext (by simp only [toTwoFrame_coe, GML.eval_var])]
  | and _ _ ih₁ ih₂ =>
    rw [GML.models_iff, GML.eval_and, Opens.mem_inf, toTwoFrame_and, map_inf]
    exact and_congr (ih₁ γ) (ih₂ γ)
  | or _ ih =>
    rw [GML.models_iff, GML.eval_or, Opens.mem_iSup, toTwoFrame_or, map_iSup, iSup_Prop_eq]
    exact exists_congr fun i ↦ ih i γ
  | mod op args ih =>
    have hargs : (fun r ↦ (args r).eval Λ (twoModel hScott hChar X₁ X₂)) =
        fun r ↦ Locale.spatialOpenHom (TwoFrame Λ X₁ X₂) (toTwoFrame hScott X₁ X₂ (args r)) :=
      funext fun r ↦ Opens.ext (Set.ext fun z ↦ ih r z)
    rw [GML.models_iff, GML.eval_mod, Opens.mem_comap, hargs]
    change KSobProp.ι.map (twoCoalgStr hScott hChar X₁ X₂) γ ∈
        twoOpenGen Λ X₁ X₂ ⟨op, fun r ↦ toTwoFrame hScott X₁ X₂ (args r)⟩ ↔ _
    rw [mem_twoOpenGen_twoCoalgStr_iff, twoElemGen_toTwoFrame]

private noncomputable def twoThHomOf {T : KSobCat.{u} ⥤ KSobCat.{u}} {Φ : Type u_Φ}
    {Λ : GeometricModalSig.{u, u + 1, u, w} KSobProp.ι T}
    (hScott : Λ.IsScottCont) (hChar : Λ.IsCharacteristic)
    (X₁ X₂ X : GeometricModel KSobProp.ι T Φ)
    (proj : FrameHom (TwoFrame Λ X₁ X₂) (Opens (KSobProp.ι.obj X.coalg.V)))
    (hrep : ∀ e : TwoFrame Λ X₁ X₂, (twoFrameRep e).eval Λ X = proj e)
    (hto : ∀ φ : GML.{u_Φ, w, max u_Φ w 0} Φ Λ.Op Λ.arity,
      proj (toTwoFrame hScott X₁ X₂ φ) = φ.eval Λ X) :
    X ⟶ twoModel hScott hChar X₁ X₂ where
  toCoalgHom :=
    { f := twoThMapOf Λ X₁ X₂ X proj
      h := KSobProp.fullyFaithfulι.map_injective (by
        let th := twoThMapOf Λ X₁ X₂ X proj
        change KSobProp.ι.map (X.coalg.str ≫ T.map th) =
          KSobProp.ι.map (th ≫ twoCoalgStr hScott hChar X₁ X₂)
        rw [Functor.map_comp, Functor.map_comp]; ext x
        apply (t0Space_iff_inseparable (KSobProp.ι.obj (T.obj (twoSpace Λ X₁ X₂)))).mp
          (T.obj (twoSpace Λ X₁ X₂)).property.2.1
        rw [inseparable_iff_forall_isOpen]; intro s hs; rw [hChar (twoSpace Λ X₁ X₂)] at hs
        induction hs with
        | basic _ hs' =>
          obtain ⟨op, a, rfl⟩ := hs'; obtain ⟨e, ha⟩ := lift_eq_twoOpenGen Λ X₁ X₂ op a; rw [ha]
          have h_lhs : (KSobProp.ι.map (T.map th)) (KSobProp.ι.map X.coalg.str x) ∈
                (twoOpenGen Λ X₁ X₂ ⟨op, e⟩ : Set _) ↔
              ((Locale.localePointOfSpacePoint (KSobProp.ι.obj X.coalg.V) x).comp proj)
                (twoElemGen hScott X₁ X₂ ⟨op, e⟩) := by
            change KSobProp.ι.map X.coalg.str x ∈
              Opens.comap (KSobProp.ι.map (T.map th)).hom (twoOpenGen Λ X₁ X₂ ⟨op, e⟩) ↔ _
            rw [twoOpenGen, ← (Λ.lifting op).naturality th]
            have hpre : (fun r ↦ Opens.comap (KSobProp.ι.map th).hom
                (Locale.spatialOpenHom (TwoFrame Λ X₁ X₂) (e r))) =
                fun r ↦ (twoFrameRep (e r)).eval Λ X :=
              funext fun r ↦ (comap_twoThMapOf_spatial Λ X₁ X₂ X proj (e r)).trans (hrep (e r)).symm
            rw [hpre]
            change x ∈ (GML.mod op fun r ↦ twoFrameRep (e r)).eval Λ X ↔
              x ∈ proj (twoElemGen hScott X₁ X₂ ⟨op, e⟩)
            rw [twoElemGen, hto]
          have hth : KSobProp.ι.map th x =
              (Locale.localePointOfSpacePoint (KSobProp.ι.obj X.coalg.V) x).comp proj := by
            dsimp only [th]; rw [twoThMapOf, KSobProp.fullyFaithfulι.map_preimage]; rfl
          change _ ↔ (KSobProp.ι.map (twoCoalgStr hScott hChar X₁ X₂))
            (KSobProp.ι.map th x) ∈ (twoOpenGen Λ X₁ X₂ ⟨op, e⟩ : Set _)
          rw [hth]; exact h_lhs.trans (mem_twoOpenGen_twoCoalgStr_iff hScott hChar X₁ X₂
            ((Locale.localePointOfSpacePoint _ x).comp proj) op e).symm
        | univ => simp
        | inter _ _ _ _ ih₁ ih₂ => exact and_congr ih₁ ih₂
        | sUnion _ _ ih => exact exists_congr fun t ↦ and_congr_right fun ht ↦ ih t ht) }
  val_eq p := by
    change Opens.comap (KSobProp.ι.map (twoThMapOf Λ X₁ X₂ X proj)).hom
        (Locale.spatialOpenHom (TwoFrame Λ X₁ X₂)
          (toTwoFrame hScott X₁ X₂ (.var p : GML.{u_Φ, w, max u_Φ w 0} Φ Λ.Op Λ.arity))) =
        X.val p
    rw [comap_twoThMapOf_spatial, hto]; rfl

/-- Theorem `thm-ksob-me-be`: for an endofunctor `T` on `KSobCat` and a Scott-continuous
characteristic geometric modal signature `Λ`, modal equivalence and behavioral equivalence
coincide across geometric `T`-models. -/
theorem thm_ksob_me_be {T : KSobCat.{u} ⥤ KSobCat.{u}} {Φ : Type u_Φ}
    (Λ : GeometricModalSig.{u, u + 1, u, w} KSobProp.ι T)
    (hScott : Λ.IsScottCont) (hChar : Λ.IsCharacteristic)
    {X₁ X₂ : GeometricModel KSobProp.ι T Φ}
    (x₁ : KSobProp.ι.obj X₁.coalg.V) (x₂ : KSobProp.ι.obj X₂.coalg.V) :
    ModalEquiv.{u, u + 1, u, u_Φ, w, v} Λ x₁ x₂ ↔ BehavEquiv x₁ x₂ := by
  refine ⟨fun hmod ↦ ?_, fun hbeh ↦ hbeh.modalEquiv Λ⟩
  refine ⟨twoModel hScott hChar X₁ X₂,
    twoThHomOf hScott hChar X₁ X₂ X₁ (twoFrameProj₁ Λ X₁ X₂)
      (fun e ↦ congrArg Prod.fst (twoFrameRep_eval hScott e))
      (fun φ ↦ congrArg Prod.fst (toTwoFrame_coe hScott X₁ X₂ φ)),
    twoThHomOf hScott hChar X₁ X₂ X₂ (twoFrameProj₂ Λ X₁ X₂)
      (fun e ↦ congrArg Prod.snd (twoFrameRep_eval hScott e))
      (fun φ ↦ congrArg Prod.snd (toTwoFrame_coe hScott X₁ X₂ φ)), ?_⟩
  change KSobProp.ι.map (twoThMapOf Λ X₁ X₂ X₁ (twoFrameProj₁ Λ X₁ X₂)) x₁ =
    KSobProp.ι.map (twoThMapOf Λ X₁ X₂ X₂ (twoFrameProj₂ Λ X₁ X₂)) x₂
  rw [twoThMapOf, twoThMapOf, KSobProp.fullyFaithfulι.map_preimage,
    KSobProp.fullyFaithfulι.map_preimage]
  apply FrameHom.ext; intro w
  obtain ⟨S, hS⟩ := twoFrame_eq_biSup_coherent.{u, u + 1, u, u_Φ, w, v} w
  refine propext ?_; change x₁ ∈ w.1.1 ↔ x₂ ∈ w.1.2
  rw [congrArg Prod.fst hS, congrArg Prod.snd hS]; simp only [Opens.mem_iSup]
  exact exists_congr fun c ↦ exists_congr fun _ ↦ hmod (c.toGML : GML.{u_Φ, w, v} Φ Λ.Op Λ.arity)

end KSobEquivalence

/-! ### Main summary theorem and `CompHaus` specializations (`thm-me-be-lambis2`, `L3583-3594`) -/

section MainSummary

/-- Theorem `thm-me-be-lambis2` (Part 1, `TopCat` preserving sobriety). -/
theorem thm_me_be_lambis2_top {T : TopCat.{max u_Φ w u} ⥤ TopCat.{max u_Φ w u}} {Φ : Type u_Φ}
    (Λ : GeometricModalSig.{max u_Φ w u, max u_Φ w u + 1, max u_Φ w u, w}
      (𝟭 TopCat.{max u_Φ w u}) T)
    (hSob : PreservesSobriety T) (hScott : Λ.IsScottCont) (hChar : Λ.IsCharacteristic)
    (hME : Λ.IsMonotoneExtendable) {X₁ X₂ : GeometricModel (𝟭 TopCat.{max u_Φ w u}) T Φ}
    (x₁ : X₁.coalg.V) (x₂ : X₂.coalg.V) :
    (LambdaBisimilar Λ x₁ x₂ ↔
        ModalEquiv.{max u_Φ w u, max u_Φ w u + 1, max u_Φ w u, u_Φ, w, v} Λ x₁ x₂) ∧
      (ModalEquiv.{max u_Φ w u, max u_Φ w u + 1, max u_Φ w u, u_Φ, w, v} Λ x₁ x₂ ↔
        BehavEquiv (U_Top := 𝟭 TopCat.{max u_Φ w u}) x₁ x₂) :=
  have hme := modalEquiv_iff_behavEquiv.{u_Φ, w, u, v} Φ Λ hSob hScott hChar x₁ x₂
  ⟨⟨prop_lambis_me Λ, fun hm ↦ prop_be_lambis hME (hme.mp hm)⟩, hme⟩

/-- Theorem `thm-me-be-lambis2` (Part 2, `Locale.SobCat`). -/
theorem thm_me_be_lambis2_sob {T : SobCat.{max u_Φ w u} ⥤ SobCat.{max u_Φ w u}} {Φ : Type u_Φ}
    (Λ : GeometricModalSig.{max u_Φ w u, max u_Φ w u + 1, max u_Φ w u, w} SobProp.ι T)
    (hScott : Λ.IsScottCont) (hChar : Λ.IsCharacteristic) (hME : Λ.IsMonotoneExtendable)
    {X₁ X₂ : GeometricModel SobProp.ι T Φ}
    (x₁ : SobProp.ι.obj X₁.coalg.V) (x₂ : SobProp.ι.obj X₂.coalg.V) :
    (LambdaBisimilar Λ x₁ x₂ ↔
        ModalEquiv.{max u_Φ w u, max u_Φ w u + 1, max u_Φ w u, u_Φ, w, v} Λ x₁ x₂) ∧
      (ModalEquiv.{max u_Φ w u, max u_Φ w u + 1, max u_Φ w u, u_Φ, w, v} Λ x₁ x₂ ↔
        BehavEquiv x₁ x₂) :=
  have hme := modalEquiv_iff_behavEquiv_sob.{u_Φ, w, u, v} Φ Λ hScott hChar x₁ x₂
  ⟨⟨prop_lambis_me Λ, fun hm ↦ prop_be_lambis hME (hme.mp hm)⟩, hme⟩

/-- Theorem `thm-me-be-lambis2` (Part 3, `Locale.KSobCat`). -/
theorem thm_me_be_lambis2_ksob {T : KSobCat.{u} ⥤ KSobCat.{u}} {Φ : Type u_Φ}
    (Λ : GeometricModalSig.{u, u + 1, u, w} KSobProp.ι T)
    (hScott : Λ.IsScottCont) (hChar : Λ.IsCharacteristic) (hME : Λ.IsMonotoneExtendable)
    {X₁ X₂ : GeometricModel KSobProp.ι T Φ}
    (x₁ : KSobProp.ι.obj X₁.coalg.V) (x₂ : KSobProp.ι.obj X₂.coalg.V) :
    (LambdaBisimilar Λ x₁ x₂ ↔ ModalEquiv.{u, u + 1, u, u_Φ, w, v} Λ x₁ x₂) ∧
      (ModalEquiv.{u, u + 1, u, u_Φ, w, v} Λ x₁ x₂ ↔ BehavEquiv x₁ x₂) :=
  have hme := thm_ksob_me_be Λ hScott hChar x₁ x₂
  ⟨⟨prop_lambis_me Λ, fun hm ↦ prop_be_lambis hME (hme.mp hm)⟩, hme⟩

/-- Theorem `thm-me-be-lambis2`: combined three-way equivalence between `Λ`-bisimilarity, modal
equivalence, and behavioral equivalence for `TopCat` (preserving sobriety), `SobCat`, and
`KSobCat`. -/
theorem thm_me_be_lambis2 (Φ : Type u_Φ) :
    (∀ (T : TopCat.{max u_Φ w u} ⥤ TopCat.{max u_Φ w u})
      (Λ : GeometricModalSig.{max u_Φ w u, max u_Φ w u + 1, max u_Φ w u, w}
        (𝟭 TopCat.{max u_Φ w u}) T),
      PreservesSobriety T → Λ.IsScottCont → Λ.IsCharacteristic → Λ.IsMonotoneExtendable →
      ∀ (X₁ X₂ : GeometricModel (𝟭 TopCat.{max u_Φ w u}) T Φ) (x₁ : X₁.coalg.V) (x₂ : X₂.coalg.V),
        (LambdaBisimilar Λ x₁ x₂ ↔
            ModalEquiv.{max u_Φ w u, max u_Φ w u + 1, max u_Φ w u, u_Φ, w, v} Λ x₁ x₂) ∧
          (ModalEquiv.{max u_Φ w u, max u_Φ w u + 1, max u_Φ w u, u_Φ, w, v} Λ x₁ x₂ ↔
            BehavEquiv (U_Top := 𝟭 TopCat.{max u_Φ w u}) x₁ x₂)) ∧
    (∀ (T : SobCat.{max u_Φ w u} ⥤ SobCat.{max u_Φ w u})
      (Λ : GeometricModalSig.{max u_Φ w u, max u_Φ w u + 1, max u_Φ w u, w} SobProp.ι T),
      Λ.IsScottCont → Λ.IsCharacteristic → Λ.IsMonotoneExtendable →
      ∀ (X₁ X₂ : GeometricModel SobProp.ι T Φ)
        (x₁ : SobProp.ι.obj X₁.coalg.V) (x₂ : SobProp.ι.obj X₂.coalg.V),
        (LambdaBisimilar Λ x₁ x₂ ↔
            ModalEquiv.{max u_Φ w u, max u_Φ w u + 1, max u_Φ w u, u_Φ, w, v} Λ x₁ x₂) ∧
          (ModalEquiv.{max u_Φ w u, max u_Φ w u + 1, max u_Φ w u, u_Φ, w, v} Λ x₁ x₂ ↔
            BehavEquiv x₁ x₂)) ∧
    (∀ (T : KSobCat.{u} ⥤ KSobCat.{u}) (Λ : GeometricModalSig.{u, u + 1, u, w} KSobProp.ι T),
      Λ.IsScottCont → Λ.IsCharacteristic → Λ.IsMonotoneExtendable →
      ∀ (X₁ X₂ : GeometricModel KSobProp.ι T Φ)
        (x₁ : KSobProp.ι.obj X₁.coalg.V) (x₂ : KSobProp.ι.obj X₂.coalg.V),
        (LambdaBisimilar Λ x₁ x₂ ↔ ModalEquiv.{u, u + 1, u, u_Φ, w, v} Λ x₁ x₂) ∧
          (ModalEquiv.{u, u + 1, u, u_Φ, w, v} Λ x₁ x₂ ↔ BehavEquiv x₁ x₂)) :=
  ⟨fun _ Λ hSob hSc hCh hME _ _ ↦ thm_me_be_lambis2_top.{u, u_Φ, w, v} Λ hSob hSc hCh hME,
   fun _ Λ hSc hCh hME _ _ ↦ thm_me_be_lambis2_sob.{u, u_Φ, w, v} Λ hSc hCh hME,
   fun _ Λ hSc hCh hME _ _ ↦ thm_me_be_lambis2_ksob.{u, u_Φ, w, v} Λ hSc hCh hME⟩

/-- The monotone neighbourhood signature `monSig` on `CompHaus` is monotone extendable (via
`GeometricModalSig.isMonotoneExtendable_of_isMonotone_compHaus`). -/
theorem monSig_isMonotoneExtendable : monSig.{u}.IsMonotoneExtendable :=
  GeometricModalSig.isMonotoneExtendable_of_isMonotone_compHaus monSig_isMonotone

/-- Over `CompHaus` with `monSig`, behavioral equivalence implies `monSig`-bisimilarity. -/
theorem behavEquiv_to_lambdaBisimilar_monSig {Φ : Type u_Φ}
    {X₁ X₂ : GeometricModel compHausToTop.{u} monNbhdFunctor.{u} Φ}
    {x₁ : compHausToTop.obj X₁.coalg.V} {x₂ : compHausToTop.obj X₂.coalg.V}
    (h : BehavEquiv x₁ x₂) : LambdaBisimilar monSig.{u} x₁ x₂ :=
  behavEquiv_to_lambdaBisimilar_compHaus monSig_isMonotone h

/-- Behavioral equivalence over `CompHaus` implies `vietorisSig`-bisimilarity. -/
theorem behavEquiv_to_lambdaBisimilar_vietorisSig {Φ : Type u_Φ}
    {X₁ X₂ : GeometricModel compHausToTop.{u} vietorisCompHaus.{u} Φ}
    {x₁ : compHausToTop.obj X₁.coalg.V} {x₂ : compHausToTop.obj X₂.coalg.V}
    (h : BehavEquiv x₁ x₂) : LambdaBisimilar vietorisSig.{u} x₁ x₂ :=
  behavEquiv_to_lambdaBisimilar_compHaus vietorisSig_isMonotone h

/-- Specialization of the equivalence implications on `CompHaus` to `monSig`. -/
theorem monSig_equiv_implications {Φ : Type u_Φ}
    {X₁ X₂ : GeometricModel compHausToTop.{u} monNbhdFunctor.{u} Φ}
    (x₁ : compHausToTop.obj X₁.coalg.V) (x₂ : compHausToTop.obj X₂.coalg.V) :
    (AMBisimilar x₁ x₂ → LambdaBisimilar monSig.{u} x₁ x₂) ∧
      (BehavEquiv x₁ x₂ → LambdaBisimilar monSig.{u} x₁ x₂) ∧
      (LambdaBisimilar monSig.{u} x₁ x₂ →
        ModalEquiv.{u, u + 1, u, u_Φ, 0, v} monSig.{u} x₁ x₂) :=
  ⟨amBisimilar_to_lambdaBisimilar monSig.{u}, behavEquiv_to_lambdaBisimilar_monSig,
   prop_lambis_me monSig.{u}⟩

/-- Specialization of the equivalence implications on `CompHaus` to `vietorisSig`. -/
theorem vietorisSig_equiv_implications {Φ : Type u_Φ}
    {X₁ X₂ : GeometricModel compHausToTop.{u} vietorisCompHaus.{u} Φ}
    (x₁ : compHausToTop.obj X₁.coalg.V) (x₂ : compHausToTop.obj X₂.coalg.V) :
    (AMBisimilar x₁ x₂ → LambdaBisimilar vietorisSig.{u} x₁ x₂) ∧
      (BehavEquiv x₁ x₂ → LambdaBisimilar vietorisSig.{u} x₁ x₂) ∧
      (LambdaBisimilar vietorisSig.{u} x₁ x₂ →
        ModalEquiv.{u, u + 1, u, u_Φ, 0, v} vietorisSig.{u} x₁ x₂) :=
  ⟨amBisimilar_to_lambdaBisimilar vietorisSig.{u}, behavEquiv_to_lambdaBisimilar_vietorisSig,
   prop_lambis_me vietorisSig.{u}⟩

@[reducible] private def idSigB {C : Type u'} [Category.{v'} C] (U_Top : C ⥤ TopCat.{u}) :
    GeometricModalSig.{u, u', v', 0} U_Top (𝟭 C) :=
  ⟨Unit, fun _ ↦ 1, fun _ ↦ ⟨fun _ a ↦ a 0, fun _ _ ↦ rfl⟩⟩

private lemma idSigB_isScottCont {C : Type u'} [Category.{v'} C] (U_Top : C ⥤ TopCat.{u}) :
    (idSigB U_Top).IsScottCont := fun _ i _ a A _ _ ↦ by
  rcases Fin.eq_zero i with rfl; dsimp only [idSigB]
  simp only [Function.update_self]; exact sSup_eq_iSup

private lemma idSigB_isCharacteristic {C : Type u'} [Category.{v'} C] (U_Top : C ⥤ TopCat.{u}) :
    (idSigB U_Top).IsCharacteristic := fun _ ↦
  TopologicalSpace.ext_iff.mpr fun s ↦
    ⟨fun hs ↦ TopologicalSpace.isOpen_generateFrom_of_mem ⟨(), fun _ ↦ ⟨s, hs⟩, rfl⟩, fun hs ↦ by
      induction hs with
      | basic _ h => rcases h with ⟨⟨⟩, a, rfl⟩; exact (a 0).isOpen
      | univ => exact isOpen_univ
      | inter _ _ _ _ h₁ h₂ => exact h₁.inter h₂
      | sUnion _ _ ih => exact isOpen_sUnion ih⟩

private lemma idSigB_isMonotoneExtendable {C : Type u'} [Category.{v'} C]
    (U_Top : C ⥤ TopCat.{u}) : (idSigB U_Top).IsMonotoneExtendable :=
  (GeometricModalSig.isMonotoneExtendable_iff _).mpr fun _ ↦
    (OpenPredLifting.isMonotoneExtendable_iff _).mpr ⟨⟨fun _ a ↦ a 0, fun _ _ ↦ rfl,
      fun _ a ↦ (a 0).isOpen⟩, (StrongOpenPredLifting.isMonotone_iff _).mpr fun _ _ _ h ↦ h 0,
      by ext _ _; rw [StrongOpenPredLifting.coe_toOpenPredLifting_app]⟩

/-- Non-vacuity witness for `thm_ksob_me_be`, `thm_me_be_lambis2_ksob`, and `LambdaBisimilar` on
`KSobCat.{0}`. -/
theorem bisimulation_nonvac :
    ∃ (Λ : GeometricModalSig.{0, 1, 0, 0} KSobProp.ι (𝟭 KSobCat.{0})),
      Λ.IsScottCont ∧ Λ.IsCharacteristic ∧ Λ.IsMonotoneExtendable ∧
      ∃ (M₁ M₂ : GeometricModel KSobProp.ι (𝟭 KSobCat.{0}) Unit)
        (x₁ y₁ : KSobProp.ι.obj M₁.coalg.V) (x₂ y₂ : KSobProp.ι.obj M₂.coalg.V),
        x₂ ≠ y₂ ∧ LambdaBisimilar Λ x₂ y₂ ∧ ModalEquiv.{0, 1, 0, 0, 0, 0} Λ x₂ y₂ ∧
        BehavEquiv x₂ y₂ ∧ ¬ LambdaBisimilar Λ x₁ y₁ := by
  let ksobT2 (α : Type) [TopologicalSpace α] [CompactSpace α] [T2Space α] : KSobCat.{0} :=
    ⟨TopCat.of α, inferInstance, inferInstance, Locale.quasiSober_of_t2Space⟩
  let M₁ : GeometricModel KSobProp.ι (𝟭 KSobCat.{0}) Unit :=
    ⟨⟨ksobT2 Bool, 𝟙 _⟩, fun _ ↦ ⟨{true}, (isOpen_discrete _ : IsOpen ({true} : Set Bool))⟩⟩
  let M₂ : GeometricModel KSobProp.ι (𝟭 KSobCat.{0}) Unit := ⟨⟨ksobT2 Bool, 𝟙 _⟩, fun _ ↦ ⊤⟩
  let M₀ : GeometricModel KSobProp.ι (𝟭 KSobCat.{0}) Unit := ⟨⟨ksobT2 PUnit, 𝟙 _⟩, fun _ ↦ ⊤⟩
  let q : M₂ ⟶ M₀ := ⟨⟨ObjectProperty.homMk
    (TopCat.ofHom ⟨fun _ ↦ PUnit.unit, continuous_const⟩), by simp [M₂, M₀]⟩, fun _ ↦ rfl⟩
  have hbeh : BehavEquiv (U_Top := KSobProp.ι) (X₁ := M₂) (X₂ := M₂) true false := ⟨M₀, q, q, rfl⟩
  have h3 := thm_me_be_lambis2_ksob.{0, 0, 0, 0} (idSigB KSobProp.ι) (idSigB_isScottCont _)
    (idSigB_isCharacteristic _) (idSigB_isMonotoneExtendable _) (X₁ := M₂) (X₂ := M₂) true false
  refine ⟨idSigB KSobProp.ι, idSigB_isScottCont _, idSigB_isCharacteristic _,
    idSigB_isMonotoneExtendable _, M₁, M₂, true, false, true, false, (fun h ↦ by cases h),
    h3.1.mpr (h3.2.mpr hbeh), h3.2.mpr hbeh, hbeh, (fun hbis ↦ by
      have hm := (prop_lambis_me (idSigB KSobProp.ι) hbis (.var () : GML.{0, 0, 0} _ _ _)).mp rfl
      change false = true at hm; cases hm)⟩

end MainSummary

end Papers.arxiv_1903_08837
