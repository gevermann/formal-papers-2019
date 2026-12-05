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
public import Papers.arxiv_1903_08837.MonotoneFunctor
public import Papers.arxiv_1903_08837.VietorisCompleteness
public import PaperLib.Order.Frame.Subframe
import all Papers.arxiv_1903_08837.Defs

/-!
# Topological Kupke–Kurz–Pattinson Lift of Set Functors and Predicate Liftings

Formalizes Section 6 (`sec:lift`, `L2163-2704`) of `cgl-lmcs-revision1.tex`
(`arXiv:1903.08837v7`, LMCS 18(4:10), 2022): `FdotFunctor`, `FddotFunctor`, `kkpLift` /
`kkpLiftSob`, lifted predicate liftings `liftedPredLifting` / `liftedSig` (`prop-lifted-pl`),
the compact Hausdorff monotone and Vietoris identifications (`exm-lift-monotone`, `exm-lift-viet`,
`exa:lift-pred-lift-mon`), the trivial-functor non-liftability counterexample (`L2496-2506`),
and a non-vacuity witness (`kkpLift_nonvac`).

## Main definitions

* `SetPredLifting.IsMonotoneIn`: coordinatewise monotonicity of set predicate liftings.
* `FdotObj`, `fdotGen`, `FdotMap`, `FdotFunctor`: subframe functor `Ḟ_Λ : TopCatᵒᵖ ⥤ Frm`
  (`def-Fdot`).
* `fddotRel`, `FddotObj`, `fddotMkHom`, `fddotLift`, `FddotMap`, `FddotFunctor`: quotient frame
  functor `F̂_Λ : TopCatᵒᵖ ⥤ Frm` (`def-Fddot`, `lem-ddF`).
* `kkpLift`, `kkpLiftSob`: KKP lift `T̂_Λ = pt ∘ F̂_Λ : TopCat ⥤ TopCat` and restriction to
  `Locale.SobCat` (`def-KKP-sob`).
* `liftedPredLifting`, `liftedSig`: lifted signature `Λ̂` (`def-lift-pred-lift`).
* `fddotMonOrderIso`, `kkpMonDualHomeo`, `kkpMonNatIso`: monotone neighbourhood specialization
  (`exm-lift-monotone`).
* `fddotVietOrderIso`, `kkpVietDualHomeo`, `kkpVietNatIso`: Vietoris specialization
  (`exm-lift-viet`).

## Main results

* `liftedSig_isCharacteristic`, `liftedPredLifting_isScottContIn`, `liftedPredLifting_isScottCont`,
  `liftedSig_isScottCont`: characteristicness and Scott-continuity (`prop-lifted-pl`).
* `kkpMonBox_eq`, `kkpMonDiamond_eq`, `kkpVietBox_eq`, `kkpVietDiamond_eq`: agreement of lifted
  modalities with monotone and Vietoris open predicate liftings (`exa:lift-pred-lift-mon`).
* `trivialTopFunctor_not_preserves_sobProp`, `trivialTopFunctor_not_natIso_kkpLift`:
  non-liftability of `trivialTopFunctor` (`L2496-2506`).
* `kkpLift_nonvac`: nontriviality and separation witness for `kkpLift` and `liftedSig`.

## Source correspondence

* `cgl-lmcs-revision1.tex` (`arXiv:1903.08837v7`, §6 `L2163-2704`):
  * `def-Fdot` (`L2198-2214`) & Lemma (`L2216-2237`): `FdotObj`, `fdotGen`, `FdotMap`,
    `FdotFunctor`.
  * `def-Fddot` (`L2239-2262`) & `lem-ddF` (`L2273-2302`): `fddotRel`, `FddotObj`, `fddotMkHom`,
    `fddotLift`, `FddotMap`, `FddotFunctor`.
  * `def-KKP-sob` (`L2308-2316`): `kkpLift`, `kkpLiftSob`.
  * `exm-lift-monotone` (`L2325-2485`): `fddotMonOrderIso`, `kkpMonDualHomeo`, `kkpMonNatIso`.
  * `exm-lift-viet` (`L2487-2494`): `fddotVietOrderIso`, `kkpVietDualHomeo`, `kkpVietNatIso`.
  * Trivial functor non-liftability (`L2496-2506`): `not_t0Space_indiscreteTwo`,
    `trivialTopFunctor_not_preserves_sobProp`, `trivialTopFunctor_not_natIso_kkpLift`.
  * `def-lift-pred-lift` (`L2517-2543`), Lemma (`L2545-2588`), & `prop-lifted-pl`
    (`L2593-2636`): `liftedPredLifting`, `liftedSig`, `liftedSig_isCharacteristic`,
    `liftedPredLifting_isScottContIn`, `liftedPredLifting_isScottCont`, `liftedSig_isScottCont`.
  * `exa:lift-pred-lift-mon` (`L2639-2668`) & Vietoris counterpart (`L2670-2675`):
    `kkpMonBox_eq`, `kkpMonDiamond_eq`, `kkpVietBox_eq`, `kkpVietDiamond_eq`.

## Formalization notes

None.

## References

* Nick Bezhanishvili, Jim de Groot, and Yde Venema, *Coalgebraic Geometric Logic: Basic Theory*,
  `arXiv:1903.08837v7`, LMCS 18(4:10), 2022, DOI: `10.46298/LMCS-18(4:10)2022`.
* C. Kupke, A. Kurz, and Y. Venema, *Stone coalgebras*, Theor. Comput. Sci. 327(1) (2004),
  109–134.
* C. Kupke, A. Kurz, and D. Pattinson, *Algebraic semantics for coalgebraic logics*,
  Electron. Notes Theor. Comput. Sci. 106 (2004), 219–241.
-/

public section

namespace Papers.arxiv_1903_08837

open CategoryTheory Order TopologicalSpace Locale

universe u v w

/-! ### Coordinatewise monotonicity and `FdotFunctor` (`def-Fdot`) -/

section FdotSection

/-- Monotonicity of a set predicate lifting in its `k`-th argument. -/
@[expose] def SetPredLifting.IsMonotoneIn {T : Type u ⥤ Type u} {n : ℕ}
    (pl : SetPredLifting T n) (k : Fin n) : Prop :=
  ∀ (X : Type u) (a : Fin n → Set X) (b : Set X),
    a k ⊆ b → pl.app X a ⊆ pl.app X (Function.update a k b)

theorem SetPredLifting.isMonotoneIn_iff {T : Type u ⥤ Type u} {n : ℕ}
    (pl : SetPredLifting T n) (k : Fin n) :
    pl.IsMonotoneIn k ↔ ∀ (X : Type u) (a : Fin n → Set X) (b : Set X),
      a k ⊆ b → pl.app X a ⊆ pl.app X (Function.update a k b) := Iff.rfl

/-- Global monotonicity of a set predicate lifting implies monotonicity in each coordinate. -/
theorem SetPredLifting.IsMonotone.isMonotoneIn {T : Type u ⥤ Type u} {n : ℕ}
    {pl : SetPredLifting T n} (hm : pl.IsMonotone) (k : Fin n) :
    pl.IsMonotoneIn k := by
  intro X a b hab
  refine hm X a (Function.update a k b) fun i ↦ ?_
  by_cases hi : i = k
  · subst hi; simp only [Function.update_self]; exact hab
  · simp only [Function.update_of_ne hi]; exact Set.Subset.rfl

private def preimageFrameHom {α β : Type*} (g : α → β) : FrameHom (Set β) (Set α) where
  toFun s := g ⁻¹' s
  map_inf' _ _ := rfl
  map_top' := rfl
  map_sSup' S := by ext x; simp

@[simp]
private theorem preimageFrameHom_apply {α β : Type*} (g : α → β) (s : Set β) :
    preimageFrameHom g s = g ⁻¹' s := rfl

variable {T : Type u ⥤ Type u} {I : Type w} {arity : I → ℕ}

/-- Generating subset `{ λ_X(a_1, ..., a_n) | λ ∈ Λ, a_j ∈ Ω X }` inside `Set (T.obj X)`. -/
@[expose] def fdotGens (pl : ∀ i : I, SetPredLifting T (arity i)) (X : TopCat.{u}) :
    Set (Set (T.obj X)) :=
  { S : Set (T.obj X) |
    ∃ (i : I) (a : Fin (arity i) → Opens X), S = (pl i).app X (fun k ↦ (a k : Set X)) }

/-- Subframe `Ḟ_Λ X` of `Set (T.obj X)` generated by predicate liftings of open sets. -/
@[expose] def FdotObj (pl : ∀ i : I, SetPredLifting T (arity i)) (X : TopCat.{u}) :
    Subframe (Set (T.obj X)) :=
  Subframe.closure (fdotGens pl X)

theorem FdotObj_def (pl : ∀ i : I, SetPredLifting T (arity i)) (X : TopCat.{u}) :
    FdotObj pl X = Subframe.closure (fdotGens pl X) := rfl

/-- Canonical generator `λ_X(a)` viewed as an element of `FdotObj pl X`. -/
@[expose] def fdotGen (pl : ∀ i : I, SetPredLifting T (arity i)) (X : TopCat.{u})
    (i : I) (a : Fin (arity i) → Opens X) : FdotObj pl X :=
  ⟨(pl i).app X (fun k ↦ (a k : Set X)), Subframe.mem_closure_of_mem ⟨i, a, rfl⟩⟩

@[simp]
theorem coe_fdotGen (pl : ∀ i : I, SetPredLifting T (arity i)) (X : TopCat.{u})
    (i : I) (a : Fin (arity i) → Opens X) :
    (fdotGen pl X i a : Set (T.obj X)) = (pl i).app X (fun k ↦ (a k : Set X)) := rfl

private lemma preimage_mem_fdotObj (pl : ∀ i : I, SetPredLifting T (arity i))
    {X Y : TopCat.{u}} (f : X ⟶ Y) {s : Set (T.obj Y)} (hs : s ∈ FdotObj pl Y) :
    T.map (TypeCat.ofHom ⇑f.hom) ⁻¹' s ∈ FdotObj pl X := by
  let g : T.obj X → T.obj Y := T.map (TypeCat.ofHom ⇑f.hom)
  let pre : FrameHom (Set (T.obj Y)) (Set (T.obj X)) := preimageFrameHom g
  change s ∈ (FdotObj pl X).comap pre
  refine (Subframe.closure_le (A := fdotGens pl Y) (S := (FdotObj pl X).comap pre)).mpr ?_ hs
  rintro _ ⟨i, a, rfl⟩
  rw [SetLike.mem_coe, Subframe.mem_comap, preimageFrameHom_apply]
  have hnat := ((pl i).naturality (TypeCat.ofHom ⇑f.hom) (fun k ↦ (a k : Set Y))).symm
  change g ⁻¹' (pl i).app Y (fun k ↦ (a k : Set Y)) =
    (pl i).app X (fun k ↦ ((Opens.comap f.hom (a k) : Opens X) : Set X)) at hnat
  rw [hnat]
  exact Subframe.mem_closure_of_mem ⟨i, fun k ↦ Opens.comap f.hom (a k), rfl⟩

/-- Contravariant morphism action `Ḟ_Λ f : Ḟ_Λ Y → Ḟ_Λ X` restricting `(T f)⁻¹`. -/
noncomputable def FdotMap (pl : ∀ i : I, SetPredLifting T (arity i))
    {X Y : TopCat.{u}} (f : X ⟶ Y) : FrameHom (FdotObj pl Y) (FdotObj pl X) where
  toFun u := ⟨T.map (TypeCat.ofHom ⇑f.hom) ⁻¹' (u : Set (T.obj Y)),
    preimage_mem_fdotObj pl f u.2⟩
  map_inf' _ _ := Subtype.ext rfl
  map_top' := Subtype.ext rfl
  map_sSup' U := Subtype.ext <| by
    change T.map (TypeCat.ofHom ⇑f.hom) ⁻¹' ((sSup U : FdotObj pl Y) : Set (T.obj Y)) =
      ((sSup ((fun (u : FdotObj pl Y) ↦
        ⟨T.map (TypeCat.ofHom ⇑f.hom) ⁻¹' (u : Set (T.obj Y)),
          preimage_mem_fdotObj pl f u.2⟩) '' U) : FdotObj pl X) : Set (T.obj X))
    rw [Subframe.val_sSup, Subframe.val_sSup]
    ext x
    simp only [Set.mem_preimage, Set.sSup_eq_sUnion, Set.mem_sUnion, Set.mem_image]
    exact ⟨fun ⟨_, ⟨u, hu, rfl⟩, hxu⟩ ↦
        ⟨_, ⟨⟨T.map (TypeCat.ofHom ⇑f.hom) ⁻¹' (u : Set (T.obj Y)),
          preimage_mem_fdotObj pl f u.2⟩, ⟨u, hu, rfl⟩, rfl⟩, hxu⟩,
      fun ⟨_, ⟨_, ⟨u, hu, rfl⟩, rfl⟩, hxu⟩ ↦ ⟨(u : Set (T.obj Y)), ⟨u, hu, rfl⟩, hxu⟩⟩

@[simp]
theorem coe_FdotMap_apply (pl : ∀ i : I, SetPredLifting T (arity i))
    {X Y : TopCat.{u}} (f : X ⟶ Y) (u : FdotObj pl Y) :
    (FdotMap pl f u : Set (T.obj X)) = T.map (TypeCat.ofHom ⇑f.hom) ⁻¹' (u : Set (T.obj Y)) := by
  dsimp [FdotMap]

@[simp]
theorem FdotMap_fdotGen (pl : ∀ i : I, SetPredLifting T (arity i))
    {X Y : TopCat.{u}} (f : X ⟶ Y) (i : I) (a : Fin (arity i) → Opens Y) :
    FdotMap pl f (fdotGen pl Y i a) = fdotGen pl X i (fun k ↦ Opens.comap f.hom (a k)) := by
  apply Subtype.ext
  rw [coe_FdotMap_apply, coe_fdotGen, coe_fdotGen]
  exact ((pl i).naturality (TypeCat.ofHom ⇑f.hom) (fun k ↦ (a k : Set Y))).symm

/-- Extensionality for frame homomorphisms out of `FdotObj pl X` on generators `fdotGen`. -/
theorem fdot_frameHom_ext {pl : ∀ i : I, SetPredLifting T (arity i)} {X : TopCat.{u}}
    {M : Type v} [Order.Frame M] {h₁ h₂ : FrameHom (FdotObj pl X) M}
    (h : ∀ i a, h₁ (fdotGen pl X i a) = h₂ (fdotGen pl X i a)) : h₁ = h₂ := by
  ext ⟨x, hx⟩
  change x ∈ Subframe.closure (fdotGens pl X) at hx
  induction hx using Subframe.closure_induction with
  | mem y hy => obtain ⟨i, a, rfl⟩ := hy; exact h i a
  | top => change h₁ ⊤ = h₂ ⊤; rw [map_top, map_top]
  | inf a b ha hb iha ihb =>
    change h₁ (⟨a, ha⟩ ⊓ ⟨b, hb⟩) = h₂ (⟨a, ha⟩ ⊓ ⟨b, hb⟩)
    rw [map_inf, map_inf, iha, ihb]
  | sSup_mem U hU ihU =>
    let U' : Set (FdotObj pl X) := { u : FdotObj pl X | (u : Set (T.obj X)) ∈ U }
    have hU' : (↑) '' U' = U := by
      ext z; exact ⟨fun ⟨u, hu, he⟩ ↦ he ▸ hu, fun hz ↦ ⟨⟨z, hU hz⟩, hz, rfl⟩⟩
    have heq : (⟨sSup U, (FdotObj pl X).sSup_mem hU⟩ : FdotObj pl X) = sSup U' :=
      Subtype.ext (by rw [Subframe.val_sSup, hU'])
    rw [heq, map_sSup, map_sSup]
    congr 1
    ext m
    exact ⟨by rintro ⟨u, hu, rfl⟩; exact ⟨u, hu, (ihU u.1 hu).symm⟩,
      by rintro ⟨u, hu, rfl⟩; exact ⟨u, hu, ihU u.1 hu⟩⟩

/-- The contravariant subframe functor `Ḟ_Λ : TopCatᵒᵖ ⥤ Frm` (`def-Fdot`). -/
@[expose] noncomputable def FdotFunctor (pl : ∀ i : I, SetPredLifting T (arity i)) :
    TopCat.{u}ᵒᵖ ⥤ Frm.{u} where
  obj X := Frm.of (FdotObj pl X.unop)
  map f := Frm.ofHom (FdotMap pl f.unop)
  map_id X := by
    apply Frm.hom_ext
    refine FrameHom.ext fun u ↦ Subtype.ext ?_
    rw [Frm.hom_id, Frm.hom_ofHom, FrameHom.id_apply, coe_FdotMap_apply]
    have hid : (TypeCat.ofHom ⇑(𝟙 X.unop : X.unop ⟶ X.unop).hom :
        (X.unop : Type u) ⟶ (X.unop : Type u)) = 𝟙 _ := rfl
    rw [hid, T.map_id]; rfl
  map_comp {X Y Z} f g := by
    apply Frm.hom_ext
    refine FrameHom.ext fun u ↦ Subtype.ext ?_
    rw [Frm.hom_comp, Frm.hom_ofHom, Frm.hom_ofHom, Frm.hom_ofHom, FrameHom.comp_apply,
      coe_FdotMap_apply, coe_FdotMap_apply, coe_FdotMap_apply]
    have hcomp : (TypeCat.ofHom ⇑(f ≫ g).unop.hom : (Z.unop : Type u) ⟶ (X.unop : Type u)) =
        TypeCat.ofHom ⇑g.unop.hom ≫ TypeCat.ofHom ⇑f.unop.hom := rfl
    rw [hcomp, T.map_comp]; rfl

end FdotSection

/-! ### Quotient frame `FddotObj` and functor `FddotFunctor` (`def-Fddot`, `lem-ddF`) -/

section FddotSection

variable {T : Type u ⥤ Type u} {I : Type w} {arity : I → ℕ}

/-- Generating Scott-continuity relation on `FdotObj pl X` for monotone coordinates
(`def-Fddot`). -/
@[expose] def fddotRel (pl : ∀ i : I, SetPredLifting T (arity i)) (X : TopCat.{u}) :
    Set (FdotObj pl X × FdotObj pl X) :=
  { p | ∃ (i : I) (k : Fin (arity i)) (_ : (pl i).IsMonotoneIn k)
      (a : Fin (arity i) → Opens X) (B : Set (Opens X))
      (_ : B.Nonempty) (_ : DirectedOn (· ≤ ·) B),
      p = (⨆ b ∈ B, fdotGen pl X i (Function.update a k b),
           fdotGen pl X i (Function.update a k (sSup B))) }

/-- Congruence closure of `fddotRel pl X` under all joins and finite meets. -/
@[expose] def fddotCongr (pl : ∀ i : I, SetPredLifting T (arity i)) (X : TopCat.{u}) :
    PaperLib.Order.SCongruence PaperLib.Order.SelectionFunction.all (FdotObj pl X) :=
  PaperLib.Order.SCongruence.closure (fddotRel pl X)

/-- The quotient frame `F̂_Λ X := Ḟ_Λ X / ~` (`def-Fddot`). -/
@[expose] def FddotObj (pl : ∀ i : I, SetPredLifting T (arity i)) (X : TopCat.{u}) : Type u :=
  (fddotCongr pl X).Quotient

/-- Full frame structure on `FddotObj pl X`. -/
noncomputable instance instOrderFrameFddotObj
    (pl : ∀ i : I, SetPredLifting T (arity i)) (X : TopCat.{u}) :
    Order.Frame (FddotObj pl X) :=
  let _ : DistribLattice (FddotObj pl X) :=
    PaperLib.Order.SCongruence.instDistribLatticeQuotient (fddotCongr pl X)
  let _ : BoundedOrder (FddotObj pl X) :=
    PaperLib.Order.SCongruence.instBoundedOrderQuotient (fddotCongr pl X)
  let _ : PaperLib.Order.PartialFrame PaperLib.Order.SelectionFunction.all (FddotObj pl X) :=
    PaperLib.Order.SCongruence.instPartialFrameQuotient (fddotCongr pl X)
  PaperLib.Order.PartialFrame.toFrameOfAll

/-- Canonical quotient frame homomorphism `q_X : Ḟ_Λ X → F̂_Λ X`. -/
@[expose] noncomputable def fddotMkHom
    (pl : ∀ i : I, SetPredLifting T (arity i)) (X : TopCat.{u}) :
    FrameHom (FdotObj pl X) (FddotObj pl X) where
  toFun :=
    let _ : DistribLattice (FddotObj pl X) :=
      PaperLib.Order.SCongruence.instDistribLatticeQuotient (fddotCongr pl X)
    let _ : BoundedOrder (FddotObj pl X) :=
      PaperLib.Order.SCongruence.instBoundedOrderQuotient (fddotCongr pl X)
    PaperLib.Order.SCongruence.mkHom (fddotCongr pl X)
  map_inf' _ _ := rfl
  map_top' := rfl
  map_sSup' B := by
    let _ : DistribLattice (FddotObj pl X) :=
      PaperLib.Order.SCongruence.instDistribLatticeQuotient (fddotCongr pl X)
    let _ : BoundedOrder (FddotObj pl X) :=
      PaperLib.Order.SCongruence.instBoundedOrderQuotient (fddotCongr pl X)
    let _ : PaperLib.Order.PartialFrame PaperLib.Order.SelectionFunction.all (FddotObj pl X) :=
      PaperLib.Order.SCongruence.instPartialFrameQuotient (fddotCongr pl X)
    have h1 := (PaperLib.Order.SCongruence.mkHom (fddotCongr pl X)).map_sJoin
      (PaperLib.Order.SelectionFunction.mem_all_selected B)
    rw [PaperLib.Order.PartialFrame.sJoin_eq_sSup] at h1
    exact h1

/-- Surjectivity of `fddotMkHom pl X`. -/
theorem fddotMkHom_surjective (pl : ∀ i : I, SetPredLifting T (arity i)) (X : TopCat.{u}) :
    Function.Surjective (fddotMkHom pl X) :=
  PaperLib.Order.SCongruence.mkHom_surjective (fddotCongr pl X)

/-- `fddotMkHom pl X` identifies every pair in `fddotRel pl X`. -/
theorem fddotMkHom_eq_of_mem {pl : ∀ i : I, SetPredLifting T (arity i)} {X : TopCat.{u}}
    {p : FdotObj pl X × FdotObj pl X} (hp : p ∈ fddotRel pl X) :
    fddotMkHom pl X p.1 = fddotMkHom pl X p.2 := by
  change (fddotCongr pl X).mkQuotient p.1 = (fddotCongr pl X).mkQuotient p.2
  rw [PaperLib.Order.SCongruence.mkQuotient_eq_iff]
  exact PaperLib.Order.SCongruence.subset_closure (fddotRel pl X) hp

/-- Cross-universe universal property of `FddotObj pl X` (`q_X` coequalizer). -/
noncomputable def fddotLift {pl : ∀ i : I, SetPredLifting T (arity i)} {X : TopCat.{u}}
    {M : Type v} [Order.Frame M] (f : FrameHom (FdotObj pl X) M)
    (hf : ∀ p ∈ fddotRel pl X, f p.1 = f p.2) :
    FrameHom (FddotObj pl X) M :=
  let hker : PaperLib.Order.SCongruence PaperLib.Order.SelectionFunction.all (FdotObj pl X) :=
    { carrier := { p : FdotObj pl X × FdotObj pl X | f p.1 = f p.2 }
      refl' := fun _ ↦ rfl
      symm' := Eq.symm
      trans' := Eq.trans
      inf' := fun h₁ h₂ ↦ by change f (_ ⊓ _) = f (_ ⊓ _); rw [map_inf, map_inf, h₁, h₂]
      sJoin' := fun {A} hA _ _ ↦ by
        change f (PaperLib.Order.PartialFrame.sJoin (Prod.fst '' A)) =
          f (PaperLib.Order.PartialFrame.sJoin (Prod.snd '' A))
        rw [PaperLib.Order.PartialFrame.sJoin_eq_sSup,
          PaperLib.Order.PartialFrame.sJoin_eq_sSup, map_sSup, map_sSup]
        congr 1
        ext z
        exact ⟨by rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩; exact ⟨p.2, ⟨p, hp, rfl⟩, (hA hp).symm⟩,
          by rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩; exact ⟨p.1, ⟨p, hp, rfl⟩, hA hp⟩⟩ }
  let θ := fddotCongr pl X
  let hθ : θ ≤ hker := PaperLib.Order.SCongruence.closure_min hf
  let g : FddotObj pl X → M :=
    Quotient.lift f fun _ _ h ↦ hθ (PaperLib.Order.SCongruence.mem_toSetoid.mp h)
  { toFun := g
    map_inf' := PaperLib.Order.SCongruence.Quotient.ind fun a ↦
      PaperLib.Order.SCongruence.Quotient.ind fun b ↦ map_inf f a b
    map_top' := map_top f
    map_sSup' := fun B ↦ by
      have hpre : fddotMkHom pl X '' (fddotMkHom pl X ⁻¹' B) = B :=
        Set.image_preimage_eq B (fddotMkHom_surjective pl X)
      have hsup : sSup B = fddotMkHom pl X (sSup (fddotMkHom pl X ⁻¹' B)) := by
        conv_lhs => rw [← hpre, ← map_sSup (fddotMkHom pl X)]
      rw [hsup]
      have hgmk : ∀ x : FdotObj pl X, g (fddotMkHom pl X x) = f x := fun _ ↦ rfl
      have himg : f '' (fddotMkHom pl X ⁻¹' B) = g '' B := by
        ext z
        refine ⟨by rintro ⟨x, hx, rfl⟩; exact ⟨fddotMkHom pl X x, hx, (hgmk x).symm⟩,
          fun ⟨q, hq, hqz⟩ ↦ by
            obtain ⟨x, rfl⟩ := fddotMkHom_surjective pl X q
            exact ⟨x, hq, hqz ▸ hgmk x⟩⟩
      rw [hgmk, map_sSup, himg] }

@[simp]
theorem fddotLift_mkHom {pl : ∀ i : I, SetPredLifting T (arity i)} {X : TopCat.{u}}
    {M : Type v} [Order.Frame M] (f : FrameHom (FdotObj pl X) M)
    (hf : ∀ p ∈ fddotRel pl X, f p.1 = f p.2) (x : FdotObj pl X) :
    fddotLift f hf (fddotMkHom pl X x) = f x := by
  dsimp [fddotLift]
  rfl

/-- Extensionality for frame homomorphisms out of `FddotObj pl X` on generators. -/
theorem fddot_frameHom_ext {pl : ∀ i : I, SetPredLifting T (arity i)} {X : TopCat.{u}}
    {M : Type v} [Order.Frame M] {h₁ h₂ : FrameHom (FddotObj pl X) M}
    (h : ∀ i a, h₁ (fddotMkHom pl X (fdotGen pl X i a)) =
      h₂ (fddotMkHom pl X (fdotGen pl X i a))) :
    h₁ = h₂ := by
  have hcomp : h₁.comp (fddotMkHom pl X) = h₂.comp (fddotMkHom pl X) := fdot_frameHom_ext h
  ext q
  obtain ⟨x, rfl⟩ := fddotMkHom_surjective pl X q
  exact DFunLike.congr_fun hcomp x

private lemma fdotMap_mem_fddotRel (pl : ∀ i : I, SetPredLifting T (arity i))
    {X Y : TopCat.{u}} (f : X ⟶ Y) {p : FdotObj pl Y × FdotObj pl Y}
    (hp : p ∈ fddotRel pl Y) :
    (FdotMap pl f p.1, FdotMap pl f p.2) ∈ fddotRel pl X := by
  classical
  rcases hp with ⟨i, k, hmono, a, B, hBne, hBdir, rfl⟩
  refine ⟨i, k, hmono, fun j ↦ Opens.comap f.hom (a j), Opens.comap f.hom '' B,
    hBne.image _, hBdir.mono_comp (OrderHomClass.mono (Opens.comap f.hom)), ?_⟩
  have hupdate : ∀ b : Opens Y,
      (fun j ↦ Opens.comap f.hom (Function.update a k b j)) =
        Function.update (fun j ↦ Opens.comap f.hom (a j)) k (Opens.comap f.hom b) := by
    intro b; funext j
    by_cases hj : j = k
    · subst hj; simp only [Function.update_self]
    · simp only [Function.update_of_ne hj]
  have hsSup : Opens.comap f.hom (sSup B) = sSup (Opens.comap f.hom '' B) := by
    rw [map_sSup (Opens.comap f.hom)]
  refine Prod.ext ?_ ?_
  · simp only [map_iSup, FdotMap_fdotGen, hupdate, iSup_image]
  · simp only [FdotMap_fdotGen, hupdate, hsSup]

/-- Contravariant morphism action `F̂_Λ f : F̂_Λ Y → F̂_Λ X` (`lem-ddF`). -/
noncomputable def FddotMap (pl : ∀ i : I, SetPredLifting T (arity i))
    {X Y : TopCat.{u}} (f : X ⟶ Y) : FrameHom (FddotObj pl Y) (FddotObj pl X) :=
  fddotLift ((fddotMkHom pl X).comp (FdotMap pl f)) fun _ hp ↦
    fddotMkHom_eq_of_mem (fdotMap_mem_fddotRel pl f hp)

@[simp]
theorem FddotMap_mkHom (pl : ∀ i : I, SetPredLifting T (arity i))
    {X Y : TopCat.{u}} (f : X ⟶ Y) (u : FdotObj pl Y) :
    FddotMap pl f (fddotMkHom pl Y u) = fddotMkHom pl X (FdotMap pl f u) := by
  dsimp [FddotMap]
  exact fddotLift_mkHom _ _ u

/-- The contravariant quotient frame functor `F̂_Λ : TopCatᵒᵖ ⥤ Frm` (`lem-ddF`). -/
@[expose] noncomputable def FddotFunctor (pl : ∀ i : I, SetPredLifting T (arity i)) :
    TopCat.{u}ᵒᵖ ⥤ Frm.{u} where
  obj X := Frm.of (FddotObj pl X.unop)
  map f := Frm.ofHom (FddotMap pl f.unop)
  map_id X := by
    apply Frm.hom_ext
    apply fddot_frameHom_ext
    intro i a
    rw [Frm.hom_id, Frm.hom_ofHom, FrameHom.id_apply, FddotMap_mkHom]
    refine congrArg (fddotMkHom pl X.unop) (Subtype.ext ?_)
    rw [coe_FdotMap_apply]
    have hid : (TypeCat.ofHom ⇑(𝟙 X.unop : X.unop ⟶ X.unop).hom :
        (X.unop : Type u) ⟶ (X.unop : Type u)) = 𝟙 _ := rfl
    rw [hid, T.map_id]; rfl
  map_comp {X Y Z} f g := by
    apply Frm.hom_ext
    apply fddot_frameHom_ext
    intro i a
    rw [Frm.hom_comp, Frm.hom_ofHom, Frm.hom_ofHom, Frm.hom_ofHom, FrameHom.comp_apply,
      FddotMap_mkHom, FddotMap_mkHom, FddotMap_mkHom]
    refine congrArg (fddotMkHom pl Z.unop) (Subtype.ext ?_)
    rw [coe_FdotMap_apply, coe_FdotMap_apply, coe_FdotMap_apply]
    have hcomp : (TypeCat.ofHom ⇑(f ≫ g).unop.hom : (Z.unop : Type u) ⟶ (X.unop : Type u)) =
        TypeCat.ofHom ⇑g.unop.hom ≫ TypeCat.ofHom ⇑f.unop.hom := rfl
    rw [hcomp, T.map_comp]; rfl

end FddotSection

/-! ### KKP lift `kkpLift` and lifted predicate liftings (`def-KKP-sob`, `def-lift-pred-lift`) -/

section KKPLiftAndLiftings

variable {T : Type u ⥤ Type u} {I : Type w} {arity : I → ℕ}

/-- The topological Kupke–Kurz–Pattinson lift `T̂_Λ = pt ∘ F̂_Λ : TopCat ⥤ TopCat`
(`def-KKP-sob`). -/
@[expose] noncomputable def kkpLift (pl : ∀ i : I, SetPredLifting T (arity i)) :
    TopCat.{u} ⥤ TopCat.{u} :=
  (FddotFunctor pl).rightOp ⋙ Locale.pt

theorem kkpLift_obj_coe (pl : ∀ i : I, SetPredLifting T (arity i)) (X : TopCat.{u}) :
    ((kkpLift pl).obj X : Type u) = Locale.PT (FddotObj pl X) := rfl

@[simp]
theorem kkpLift_map_apply (pl : ∀ i : I, SetPredLifting T (arity i))
    {X Y : TopCat.{u}} (f : X ⟶ Y) (p : Locale.PT (FddotObj pl X)) :
    (kkpLift pl).map f p = p.comp (FddotMap pl f) := rfl

/-- Every space in the image of `kkpLift` is `T₀`. -/
theorem kkpLift_t0Space (pl : ∀ i : I, SetPredLifting T (arity i)) (X : TopCat.{u}) :
    T0Space ((kkpLift pl).obj X) :=
  Locale.PT.instT0Space

/-- Every space in the image of `kkpLift` is quasi-sober. -/
theorem kkpLift_quasiSober (pl : ∀ i : I, SetPredLifting T (arity i)) (X : TopCat.{u}) :
    QuasiSober ((kkpLift pl).obj X) :=
  Locale.PT.instQuasiSober

/-- Every space in the image of `kkpLift` is sober (`Locale.SobProp`). -/
theorem kkpLift_mem_sobProp (pl : ∀ i : I, SetPredLifting T (arity i)) (X : TopCat.{u}) :
    Locale.SobProp ((kkpLift pl).obj X) :=
  ⟨kkpLift_t0Space pl X, kkpLift_quasiSober pl X⟩

/-- Restriction of `kkpLift pl` to an endofunctor on sober spaces `Locale.SobCat`
(`def-KKP-sob`). -/
@[expose] noncomputable def kkpLiftSob (pl : ∀ i : I, SetPredLifting T (arity i)) :
    Locale.SobCat.{u} ⥤ Locale.SobCat.{u} where
  obj X := ⟨(kkpLift pl).obj X.obj, kkpLift_t0Space pl X.obj, kkpLift_quasiSober pl X.obj⟩
  map f := ObjectProperty.homMk ((kkpLift pl).map f.hom)
  map_id X := by apply ObjectProperty.hom_ext; exact (kkpLift pl).map_id X.obj
  map_comp f g := by apply ObjectProperty.hom_ext; exact (kkpLift pl).map_comp f.hom g.hom

/-- Lifted open predicate lifting `λ̂` for `kkpLift pl` (`def-lift-pred-lift`). -/
noncomputable def liftedPredLifting (pl : ∀ i : I, SetPredLifting T (arity i)) (i : I) :
    OpenPredLifting (𝟭 TopCat.{u}) (kkpLift pl) (arity i) where
  app X a := Locale.spatialOpenHom (FddotObj pl X) (fddotMkHom pl X (fdotGen pl X i a))
  naturality {X Y} f a := by
    ext q
    change q (fddotMkHom pl X (fdotGen pl X i (fun k ↦ Opens.comap f.hom (a k)))) ↔
      q.comp (FddotMap pl f) (fddotMkHom pl Y (fdotGen pl Y i a))
    rw [FrameHom.comp_apply, FddotMap_mkHom, FdotMap_fdotGen]

@[simp]
theorem mem_liftedPredLifting_app (pl : ∀ i : I, SetPredLifting T (arity i)) (i : I)
    (X : TopCat.{u}) (a : Fin (arity i) → Opens X) (p : Locale.PT (FddotObj pl X)) :
    p ∈ (liftedPredLifting pl i).app X a ↔
      p (fddotMkHom pl X (fdotGen pl X i a)) := by
  dsimp [liftedPredLifting]
  rfl

/-- Lifted geometric modal signature `Λ̂` for `kkpLift pl` (`def-lift-pred-lift`). -/
@[expose] noncomputable def liftedSig (pl : ∀ i : I, SetPredLifting T (arity i)) :
    GeometricModalSig.{u, u + 1, u, w} (𝟭 TopCat.{u}) (kkpLift pl) where
  Op := I
  arity := arity
  lifting i := liftedPredLifting pl i

@[simp]
theorem liftedSig_lifting (pl : ∀ i : I, SetPredLifting T (arity i)) (i : I) :
    (liftedSig pl).lifting i = liftedPredLifting pl i := rfl

/-- `liftedSig pl` is characteristic for `kkpLift pl` (`prop-lifted-pl` item 1). -/
theorem liftedSig_isCharacteristic (pl : ∀ i : I, SetPredLifting T (arity i)) :
    (liftedSig pl).IsCharacteristic := by
  intro X
  let genSet : Set (Set (Locale.PT (FddotObj pl X))) :=
    { s | ∃ (i : I) (a : Fin (arity i) → Opens X),
      s = { p : Locale.PT (FddotObj pl X) | p (fddotMkHom pl X (fdotGen pl X i a)) } }
  change Locale.PT.instTopologicalSpace (L := FddotObj pl X) =
    TopologicalSpace.generateFrom
      { s : Set ((𝟭 TopCat.{u}).obj ((kkpLift pl).obj X)) |
        ∃ (op : I) (a : Fin (arity op) → Opens ((𝟭 TopCat.{u}).obj X)),
          s = ((liftedPredLifting pl op).app X a : Set _) }
  have hgen : TopologicalSpace.generateFrom
      { s : Set ((𝟭 TopCat.{u}).obj ((kkpLift pl).obj X)) |
        ∃ (op : I) (a : Fin (arity op) → Opens ((𝟭 TopCat.{u}).obj X)),
          s = ((liftedPredLifting pl op).app X a : Set _) } =
      TopologicalSpace.generateFrom genSet := by
    congr 1
  rw [hgen]
  refine le_antisymm (le_generateFrom fun s hs ↦ ?_) fun s hs ↦ ?_
  · obtain ⟨i, a, rfl⟩ := hs
    exact ((liftedPredLifting pl i).app X a).isOpen
  · obtain ⟨u, rfl⟩ := (Locale.PT.isOpen_iff (FddotObj pl X) s).mp hs
    obtain ⟨x, rfl⟩ := fddotMkHom_surjective pl X u
    clear hs
    rcases x with ⟨y, hy⟩
    change y ∈ Subframe.closure (fdotGens pl X) at hy
    induction hy using Subframe.closure_induction with
    | mem y hy =>
      obtain ⟨i, a, rfl⟩ := hy
      exact TopologicalSpace.isOpen_generateFrom_of_mem ⟨i, a, rfl⟩
    | top =>
      change @IsOpen (Locale.PT (FddotObj pl X)) (TopologicalSpace.generateFrom genSet)
        { p : Locale.PT (FddotObj pl X) | p (fddotMkHom pl X (⊤ : FdotObj pl X)) }
      have heq : { p : Locale.PT (FddotObj pl X) |
          p (fddotMkHom pl X (⊤ : FdotObj pl X)) } = Set.univ := by
        ext p; simp only [map_top, Set.mem_ofPred_eq, Set.mem_univ]
        exact ⟨fun _ ↦ trivial, fun _ ↦ trivial⟩
      rw [heq]; exact @isOpen_univ _ (TopologicalSpace.generateFrom genSet)
    | inf a b ha hb iha ihb =>
      let xa : FdotObj pl X := ⟨a, ha⟩
      let xb : FdotObj pl X := ⟨b, hb⟩
      change @IsOpen (Locale.PT (FddotObj pl X)) (TopologicalSpace.generateFrom genSet)
        { p : Locale.PT (FddotObj pl X) | p (fddotMkHom pl X (xa ⊓ xb)) }
      have heq : { p : Locale.PT (FddotObj pl X) |
          p (fddotMkHom pl X (xa ⊓ xb)) } =
          { p : Locale.PT (FddotObj pl X) | p (fddotMkHom pl X xa) } ∩
            { p : Locale.PT (FddotObj pl X) | p (fddotMkHom pl X xb) } := by
        ext p; simp only [map_inf, Set.mem_ofPred_eq, inf_Prop_eq, Set.mem_inter_iff]
      rw [heq]; exact @IsOpen.inter _ (TopologicalSpace.generateFrom genSet) _ _ iha ihb
    | sSup_mem U hU ihU =>
      have hU₀ : U ⊆ (FdotObj pl X : Set (Set (T.obj X))) := hU
      change @IsOpen (Locale.PT (FddotObj pl X)) (TopologicalSpace.generateFrom genSet)
        { p : Locale.PT (FddotObj pl X) |
          p (fddotMkHom pl X ⟨sSup U, (FdotObj pl X).sSup_mem hU₀⟩) }
      let U' : Set (FdotObj pl X) := { u : FdotObj pl X | (u : Set (T.obj X)) ∈ U }
      have hU' : (↑) '' U' = U := by
        ext z; exact ⟨fun ⟨u, hu, he⟩ ↦ he ▸ hu, fun hz ↦ ⟨⟨z, hU₀ hz⟩, hz, rfl⟩⟩
      have heq : (⟨sSup U, (FdotObj pl X).sSup_mem hU₀⟩ : FdotObj pl X) = sSup U' :=
        Subtype.ext (by rw [Subframe.val_sSup, hU'])
      have hopen : { p : Locale.PT (FddotObj pl X) |
          p (fddotMkHom pl X ⟨sSup U, (FdotObj pl X).sSup_mem hU₀⟩) } =
          ⋃ u : U, { p : Locale.PT (FddotObj pl X) | p (fddotMkHom pl X ⟨u.1, hU₀ u.2⟩) } := by
        rw [heq]
        ext p
        simp only [Set.mem_ofPred_eq, map_sSup, sSup_Prop_eq, Set.mem_image, Set.mem_iUnion]
        refine ⟨?_, ?_⟩
        · rintro ⟨_, ⟨_, ⟨u, hu, rfl⟩, rfl⟩, hp⟩
          exact ⟨⟨u.1, hu⟩, hp⟩
        · rintro ⟨⟨z, hz⟩, hp⟩
          exact ⟨_, ⟨_, ⟨⟨z, hU₀ hz⟩, hz, rfl⟩, rfl⟩, hp⟩
      rw [hopen]
      exact @isOpen_iUnion _ _ (TopologicalSpace.generateFrom genSet) _ fun u ↦ ihU u.1 u.2

/-- If `pl i` is monotone in coordinate `k`, then `liftedPredLifting pl i` is Scott-continuous in
coordinate `k` (`prop-lifted-pl` item 2). -/
theorem liftedPredLifting_isScottContIn (pl : ∀ i : I, SetPredLifting T (arity i))
    {i : I} {k : Fin (arity i)} (hm : (pl i).IsMonotoneIn k) :
    (liftedPredLifting pl i).IsScottContIn k := by
  intro X a B hBne hBdir
  have hrel : (⨆ b ∈ B, fdotGen pl X i (Function.update a k b),
      fdotGen pl X i (Function.update a k (sSup B))) ∈ fddotRel pl X :=
    ⟨i, k, hm, a, B, hBne, hBdir, rfl⟩
  have hq : fddotMkHom pl X (fdotGen pl X i (Function.update a k (sSup B))) =
      ⨆ b ∈ B, fddotMkHom pl X (fdotGen pl X i (Function.update a k b)) := by
    rw [← fddotMkHom_eq_of_mem hrel]; simp only [map_iSup]
  ext p
  rw [SetLike.mem_coe, SetLike.mem_coe]
  let q : Locale.PT (FddotObj pl X) := p
  have hlhs : p ∈ (liftedPredLifting pl i).app X (Function.update a k (sSup B)) ↔
      ∃ b ∈ B, q (fddotMkHom pl X (fdotGen pl X i (Function.update a k b))) := by
    change q (fddotMkHom pl X (fdotGen pl X i (Function.update a k (sSup B)))) ↔ _
    rw [hq]
    simp only [map_iSup, iSup_Prop_eq, exists_prop]
  rw [hlhs, Opens.mem_iSup]
  refine exists_congr fun b ↦ ?_
  rw [Opens.mem_iSup, exists_prop]
  exact Iff.rfl

/-- If `pl i` is monotone, then `liftedPredLifting pl i` is Scott-continuous (`prop-lifted-pl`). -/
theorem liftedPredLifting_isScottCont (pl : ∀ i : I, SetPredLifting T (arity i))
    {i : I} (hm : (pl i).IsMonotone) : (liftedPredLifting pl i).IsScottCont :=
  fun k ↦ liftedPredLifting_isScottContIn pl (hm.isMonotoneIn k)

/-- If every `pl i` is monotone, then `liftedSig pl` is Scott-continuous (`prop-lifted-pl`). -/
theorem liftedSig_isScottCont (pl : ∀ i : I, SetPredLifting T (arity i))
    (hm : ∀ i : I, (pl i).IsMonotone) : (liftedSig pl).IsScottCont :=
  fun i ↦ liftedPredLifting_isScottCont pl (hm i)

end KKPLiftAndLiftings

/-! ### Examples: monotone functor, Vietoris functor, and trivial functor (§6) -/

section Examples

private lemma fin1_update_zero {α : Type*} (a : Fin 1 → α) (b : α) :
    Function.update a 0 b = fun _ ↦ b := by
  funext j; rw [Fin.eq_zero j, Function.update_self]

private def orderIsoToFrameHom {L M : Type*} [CompleteLattice L] [CompleteLattice M]
    (e : L ≃o M) : FrameHom L M where
  toFun := e
  map_inf' _ _ := map_inf e _ _
  map_top' := map_top e
  map_sSup' _ := map_sSup e _

private def orderIsoOfFrameHoms {L M : Type*} [Order.Frame L] [Order.Frame M]
    (f : FrameHom L M) (g : FrameHom M L)
    (hfg : g.comp f = FrameHom.id L) (hgf : f.comp g = FrameHom.id M) :
    L ≃o M where
  toFun := f
  invFun := g
  left_inv := DFunLike.congr_fun hfg
  right_inv := DFunLike.congr_fun hgf
  map_rel_iff' {x y} :=
    ⟨fun h ↦ by
      have hx : g (f x) = x := DFunLike.congr_fun hfg x
      have hy : g (f y) = y := DFunLike.congr_fun hfg y
      calc x = g (f x) := hx.symm
        _ ≤ g (f y) := OrderHomClass.mono g h
        _ = y := hy,
     fun h ↦ OrderHomClass.mono f h⟩

private noncomputable def ptHomeoOfOrderIso {L M : Type u} [CompleteLattice L] [CompleteLattice M]
    (e : L ≃o M) : Locale.PT L ≃ₜ Locale.PT M where
  toFun p := p.comp (orderIsoToFrameHom e.symm)
  invFun q := q.comp (orderIsoToFrameHom e)
  left_inv p := FrameHom.ext fun x ↦ by simp only [FrameHom.comp_apply, orderIsoToFrameHom]; simp
  right_inv q := FrameHom.ext fun y ↦ by simp only [FrameHom.comp_apply, orderIsoToFrameHom]; simp
  continuous_toFun := continuous_def.mpr fun _ ⟨u, hu⟩ ↦ hu ▸ ⟨e.symm u, rfl⟩
  continuous_invFun := continuous_def.mpr fun _ ⟨u, hu⟩ ↦ hu ▸ ⟨e u, rfl⟩

private lemma fddotMkHom_gen_sSup_dir {T : Type u ⥤ Type u} {I : Type w}
    (pl : I → SetPredLifting T 1) (X : TopCat.{u}) (i : I)
    (hm : (pl i).IsMonotone) (A : Set (Opens X)) (hne : A.Nonempty)
    (hdir : DirectedOn (· ≤ ·) A) :
    fddotMkHom pl X (fdotGen pl X i (fun _ ↦ sSup A)) =
      ⨆ b ∈ A, fddotMkHom pl X (fdotGen pl X i (fun _ ↦ b)) := by
  have hrel : (⨆ b ∈ A, fdotGen pl X i (fun _ ↦ b),
      fdotGen pl X i (fun _ ↦ sSup A)) ∈ fddotRel pl X := by
    refine ⟨i, 0, hm.isMonotoneIn 0, fun _ ↦ ⊥, A, hne, hdir, ?_⟩
    simp_rw [fin1_update_zero]
  simpa only [map_iSup] using (fddotMkHom_eq_of_mem hrel).symm

private noncomputable def fdotPreimageOpensHom {T : Type u ⥤ Type u} {I : Type w} {arity : I → ℕ}
    (pl : ∀ i : I, SetPredLifting T (arity i)) (Y : TopCat.{u})
    {α : Type u} [TopologicalSpace α] (g : α → T.obj Y)
    (hg : ∀ (i : I) (a : Fin (arity i) → Opens Y),
      IsOpen (g ⁻¹' (pl i).app Y (fun k ↦ (a k : Set Y)))) :
    FrameHom (FdotObj pl Y) (Opens α) :=
  have hopen : ∀ s ∈ FdotObj pl Y, IsOpen (g ⁻¹' s) := by
    intro s hs
    change s ∈ Subframe.closure (fdotGens pl Y) at hs
    induction hs using Subframe.closure_induction with
    | mem _ hy => rcases hy with ⟨i, a, rfl⟩; exact hg i a
    | top => change IsOpen (g ⁻¹' Set.univ); rw [Set.preimage_univ]; exact isOpen_univ
    | inf _ _ _ _ iha ihb => exact iha.inter ihb
    | sSup_mem _ _ ih => rw [Set.sSup_eq_sUnion, Set.preimage_sUnion]; exact isOpen_biUnion ih
  { toFun := fun u ↦ ⟨g ⁻¹' (u : Set (T.obj Y)), hopen u.1 u.2⟩
    map_inf' := fun _ _ ↦ Opens.ext rfl
    map_top' := Opens.ext rfl
    map_sSup' := fun U ↦ Opens.ext <| by
      change g ⁻¹' ((sSup U : FdotObj pl Y) : Set (T.obj Y)) =
        ((sSup ((fun u : FdotObj pl Y ↦
          (⟨g ⁻¹' (u : Set (T.obj Y)), hopen u.1 u.2⟩ : Opens α)) '' U) : Opens α) : Set α)
      rw [Subframe.val_sSup, Opens.coe_sSup]
      ext x
      simp only [Set.mem_preimage, Set.sSup_eq_sUnion, Set.mem_sUnion, Set.mem_image,
        Set.mem_iUnion, exists_prop]
      exact ⟨fun ⟨_, ⟨u, hu, rfl⟩, hx⟩ ↦
          ⟨⟨g ⁻¹' (u : Set (T.obj Y)), hopen u.1 u.2⟩, ⟨u, hu, rfl⟩, hx⟩,
        fun ⟨_, ⟨u, hu, rfl⟩, hx⟩ ↦ ⟨(u : Set (T.obj Y)), ⟨u, hu, rfl⟩, hx⟩⟩ }

@[simp]
private lemma mem_fdotPreimageOpensHom {T : Type u ⥤ Type u} {I : Type w} {arity : I → ℕ}
    (pl : ∀ i : I, SetPredLifting T (arity i)) (Y : TopCat.{u})
    {α : Type u} [TopologicalSpace α] (g : α → T.obj Y)
    (hg : ∀ (i : I) (a : Fin (arity i) → Opens Y),
      IsOpen (g ⁻¹' (pl i).app Y (fun k ↦ (a k : Set Y))))
    (u : FdotObj pl Y) (x : α) :
    x ∈ fdotPreimageOpensHom pl Y g hg u ↔ g x ∈ (u : Set (T.obj Y)) := Iff.rfl

/-! #### Monotone neighbourhood functor (`exm-lift-monotone`, `exa:lift-pred-lift-mon`) -/

private noncomputable abbrev qMonBox (X : CompHaus.{u}) (a : Opens X) :
    FddotObj monSetLiftings.{u} (compHausToTop.obj X) :=
  fddotMkHom monSetLiftings (compHausToTop.obj X)
    (fdotGen monSetLiftings (compHausToTop.obj X) .box fun _ ↦ a)

private noncomputable abbrev qMonDia (X : CompHaus.{u}) (a : Opens X) :
    FddotObj monSetLiftings.{u} (compHausToTop.obj X) :=
  fddotMkHom monSetLiftings (compHausToTop.obj X)
    (fdotGen monSetLiftings (compHausToTop.obj X) .diamond fun _ ↦ a)

private noncomputable def monFrameToFddot (X : CompHaus.{u}) :
    FrameHom (MonFrame (Opens X)) (FddotObj monSetLiftings.{u} (compHausToTop.obj X)) :=
  MonFrame.lift (qMonBox X) (qMonDia X)
    (fun a x ↦ OrderHomClass.mono (fddotMkHom monSetLiftings (compHausToTop.obj X))
      fun (W : SetD X) hW ↦ W.mem_of_subset hW Set.inter_subset_left)
    (fun a x hax ↦ by
      rw [← map_inf (fddotMkHom monSetLiftings (compHausToTop.obj X)),
        ← map_bot (fddotMkHom monSetLiftings (compHausToTop.obj X))]
      refine congrArg (fddotMkHom _ _) (Subtype.ext ?_)
      ext (W : SetD X)
      refine ⟨fun ⟨ha, hnx⟩ ↦ hnx (W.mem_of_subset ha fun z hza hzx ↦ ?_), False.elim⟩
      exact (SetLike.ext_iff.mp hax z).mp ⟨hza, hzx⟩)
    (fun A hne hdir ↦ fddotMkHom_gen_sSup_dir monSetLiftings (compHausToTop.obj X)
      .box monSetBoxLifting_isMonotone.{u} A hne hdir)
    (fun a x ↦ OrderHomClass.mono (fddotMkHom monSetLiftings (compHausToTop.obj X))
      fun (W : SetD X) hW hax ↦
        hW (W.mem_of_subset hax (Set.compl_subset_compl.mpr Set.subset_union_left)))
    (fun a x hax ↦ by
      rw [← map_sup (fddotMkHom monSetLiftings (compHausToTop.obj X)),
        ← map_top (fddotMkHom monSetLiftings (compHausToTop.obj X))]
      refine congrArg (fddotMkHom _ _) (Subtype.ext ?_)
      ext (W : SetD X)
      refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
      by_cases hx : (x : Set X)ᶜ ∈ W
      · refine Or.inl (W.mem_of_subset hx fun z hzx ↦ ?_)
        exact (show z ∈ a ⊔ x from hax ▸ trivial).resolve_right hzx
      · exact Or.inr hx)
    (fun A hne hdir ↦ fddotMkHom_gen_sSup_dir monSetLiftings (compHausToTop.obj X)
      .diamond monSetDiamondLifting_isMonotone.{u} A hne hdir)

private lemma monFrameToFddot_box (X : CompHaus.{u}) (a : Opens X) :
    monFrameToFddot X (MonFrame.box a) = qMonBox X a := by
  dsimp [monFrameToFddot]; exact MonFrame.lift_box _ _ _ _ _ _ _ _ a

private lemma monFrameToFddot_diamond (X : CompHaus.{u}) (a : Opens X) :
    monFrameToFddot X (MonFrame.diamond a) = qMonDia X a := by
  dsimp [monFrameToFddot]; exact MonFrame.lift_diamond _ _ _ _ _ _ _ _ a

private def monNbhdToSetD {X : CompHaus.{u}} (W : MonNbhd X) :
    setDFunctor.obj (compHausToTop.obj X) :=
  MonNbhd.toSetD W

private noncomputable def fdotMonToOpens (X : CompHaus.{u}) :
    FrameHom (FdotObj monSetLiftings.{u} (compHausToTop.obj X)) (Opens (MonNbhd X)) :=
  fdotPreimageOpensHom monSetLiftings (compHausToTop.obj X) monNbhdToSetD fun op a ↦ by
    let b : Opens X := a 0
    cases op
    · have heq : monNbhdToSetD ⁻¹' (monSetLiftings .box).app (compHausToTop.obj X)
          (fun k ↦ (a k : Set (compHausToTop.obj X))) = dbox b := by
        ext W; change (b : Set X) ∈ W.toSetD ↔ (b : Set X) ∈ W
        exact MonNbhd.mem_toSetD W _
      rw [heq]; exact isOpen_dbox b
    · have heq : monNbhdToSetD ⁻¹' (monSetLiftings .diamond).app (compHausToTop.obj X)
          (fun k ↦ (a k : Set (compHausToTop.obj X))) = ddiamond b := by
        ext W; change (b : Set X)ᶜ ∉ W.toSetD ↔ (b : Set X)ᶜ ∉ W
        exact not_congr (MonNbhd.mem_toSetD W _)
      rw [heq]; exact isOpen_ddiamond b

private noncomputable def fddotMonToOpens (X : CompHaus.{u}) :
    FrameHom (FddotObj monSetLiftings.{u} (compHausToTop.obj X)) (Opens (MonNbhd X)) :=
  fddotLift (fdotMonToOpens X) fun _ hp ↦ by
    rcases hp with ⟨op, k, _, a, B, hBne, hBdir, rfl⟩
    rcases Fin.eq_zero k with rfl
    let B' : Set (Opens X) := B
    cases op
    · have hsc := monBoxLifting_isScottCont.{u} 0 X (fun _ ↦ ⊥) B' hBne hBdir
      ext W
      let W' : compHausToTop.obj (monNbhdFunctor.obj X) := W
      have hW := eq_iff_iff.mp (congrArg
        (fun u : Opens (compHausToTop.obj (monNbhdFunctor.obj X)) ↦ W' ∈ u) hsc)
      simp only [Opens.mem_iSup, exists_prop] at hW
      simp only [monBoxLifting_app, fin1_update_zero] at hW
      change ((sSup B' : Opens X) : Set X) ∈ W ↔ ∃ b ∈ B', (b : Set X) ∈ W at hW
      dsimp only [fdotMonToOpens]
      simp only [SetLike.mem_coe, map_iSup, Opens.mem_iSup, exists_prop,
        mem_fdotPreimageOpensHom, coe_fdotGen]
      change (∃ b ∈ B', (b : Set X) ∈ W.toSetD) ↔ ((sSup B' : Opens X) : Set X) ∈ W.toSetD
      simp only [MonNbhd.mem_toSetD]
      exact hW.symm
    · have hsc := monDiamondLifting_isScottCont.{u} 0 X (fun _ ↦ ⊥) B' hBne hBdir
      ext W
      let W' : compHausToTop.obj (monNbhdFunctor.obj X) := W
      have hW := eq_iff_iff.mp (congrArg
        (fun u : Opens (compHausToTop.obj (monNbhdFunctor.obj X)) ↦ W' ∈ u) hsc)
      simp only [Opens.mem_iSup, exists_prop] at hW
      simp only [monDiamondLifting_app, fin1_update_zero] at hW
      change ((sSup B' : Opens X) : Set X)ᶜ ∉ W ↔ ∃ b ∈ B', (b : Set X)ᶜ ∉ W at hW
      dsimp only [fdotMonToOpens]
      simp only [SetLike.mem_coe, map_iSup, Opens.mem_iSup, exists_prop,
        mem_fdotPreimageOpensHom, coe_fdotGen]
      change (∃ b ∈ B', (b : Set X)ᶜ ∉ W.toSetD) ↔ ((sSup B' : Opens X) : Set X)ᶜ ∉ W.toSetD
      simp only [MonNbhd.mem_toSetD]
      exact hW.symm

private lemma fddotMonToOpens_qBox (X : CompHaus.{u}) (a : Opens X) :
    fddotMonToOpens X (qMonBox X a) = dboxOpen a := by
  let a' : Opens (compHausToTop.obj X) := a
  change fddotLift (fdotMonToOpens X) _
      (fddotMkHom monSetLiftings (compHausToTop.obj X)
        (fdotGen monSetLiftings (compHausToTop.obj X) .box fun _ ↦ a')) = _
  rw [fddotLift_mkHom]
  ext W
  dsimp only [fdotMonToOpens]
  rw [SetLike.mem_coe, mem_fdotPreimageOpensHom, coe_fdotGen]
  change (a : Set X) ∈ W.toSetD ↔ (a : Set X) ∈ W
  exact MonNbhd.mem_toSetD W _

private lemma fddotMonToOpens_qDia (X : CompHaus.{u}) (a : Opens X) :
    fddotMonToOpens X (qMonDia X a) = ddiamondOpen a := by
  let a' : Opens (compHausToTop.obj X) := a
  change fddotLift (fdotMonToOpens X) _
      (fddotMkHom monSetLiftings (compHausToTop.obj X)
        (fdotGen monSetLiftings (compHausToTop.obj X) .diamond fun _ ↦ a')) = _
  rw [fddotLift_mkHom]
  ext W
  dsimp only [fdotMonToOpens]
  rw [SetLike.mem_coe, mem_fdotPreimageOpensHom, coe_fdotGen]
  change (a : Set X)ᶜ ∉ W.toSetD ↔ (a : Set X)ᶜ ∉ W
  exact not_congr (MonNbhd.mem_toSetD W _)

private noncomputable def fddotToMonFrame (X : CompHaus.{u}) :
    FrameHom (FddotObj monSetLiftings.{u} (compHausToTop.obj X)) (MonFrame (Opens X)) :=
  (eta X).inv.hom.comp (fddotMonToOpens X)

private lemma fddotMonOrderIso_left_inv (X : CompHaus.{u}) :
    (monFrameToFddot X).comp (fddotToMonFrame X) = FrameHom.id _ := by
  apply fddot_frameHom_ext
  intro op a
  rw [FrameHom.comp_apply, FrameHom.id_apply]
  let b : Opens X := a 0
  have ha : a = fun _ ↦ b := funext fun j ↦ congrArg a (Fin.eq_zero j)
  rw [ha]
  cases op
  · change monFrameToFddot X ((eta X).inv (fddotMonToOpens X (qMonBox X b))) = _
    rw [fddotMonToOpens_qBox, eta_inv_dboxOpen, monFrameToFddot_box]
  · change monFrameToFddot X ((eta X).inv (fddotMonToOpens X (qMonDia X b))) = _
    rw [fddotMonToOpens_qDia, eta_inv_ddiamondOpen, monFrameToFddot_diamond]

private lemma fddotMonOrderIso_right_inv (X : CompHaus.{u}) :
    (fddotToMonFrame X).comp (monFrameToFddot X) = FrameHom.id _ := by
  apply MonFrame.ext_hom <;> intro a <;> rw [FrameHom.comp_apply, FrameHom.id_apply]
  · change (eta X).inv (fddotMonToOpens X (monFrameToFddot X (MonFrame.box a))) = _
    rw [monFrameToFddot_box, fddotMonToOpens_qBox, eta_inv_dboxOpen]
  · change (eta X).inv (fddotMonToOpens X (monFrameToFddot X (MonFrame.diamond a))) = _
    rw [monFrameToFddot_diamond, fddotMonToOpens_qDia, eta_inv_ddiamondOpen]

/-- Order isomorphism `F̂_{λ^□, λ^◇} X ≃o M(Ω X)` for `X : CompHaus` (`exm-lift-monotone`). -/
noncomputable def fddotMonOrderIso (X : CompHaus.{u}) :
    FddotObj monSetLiftings.{u} (compHausToTop.obj X) ≃o MonFrame (Opens X) :=
  orderIsoOfFrameHoms (fddotToMonFrame X) (monFrameToFddot X)
    (fddotMonOrderIso_left_inv X) (fddotMonOrderIso_right_inv X)

@[simp]
theorem fddotMonOrderIso_box (X : CompHaus.{u}) (a : Opens X) :
    fddotMonOrderIso X (fddotMkHom monSetLiftings.{u} (compHausToTop.obj X)
      (fdotGen monSetLiftings.{u} (compHausToTop.obj X) .box fun _ ↦ a)) =
      MonFrame.box a := by
  dsimp [fddotMonOrderIso, orderIsoOfFrameHoms, fddotToMonFrame]
  change (eta X).inv (fddotMonToOpens X (qMonBox X a)) = MonFrame.box a
  rw [fddotMonToOpens_qBox, eta_inv_dboxOpen]

@[simp]
theorem fddotMonOrderIso_diamond (X : CompHaus.{u}) (a : Opens X) :
    fddotMonOrderIso X (fddotMkHom monSetLiftings.{u} (compHausToTop.obj X)
      (fdotGen monSetLiftings.{u} (compHausToTop.obj X) .diamond fun _ ↦ a)) =
      MonFrame.diamond a := by
  dsimp [fddotMonOrderIso, orderIsoOfFrameHoms, fddotToMonFrame]
  change (eta X).inv (fddotMonToOpens X (qMonDia X a)) = MonFrame.diamond a
  rw [fddotMonToOpens_qDia, eta_inv_ddiamondOpen]

@[simp]
theorem fddotMonOrderIso_symm_box (X : CompHaus.{u}) (a : Opens X) :
    (fddotMonOrderIso X).symm (MonFrame.box a) =
      fddotMkHom monSetLiftings.{u} (compHausToTop.obj X)
        (fdotGen monSetLiftings.{u} (compHausToTop.obj X) .box fun _ ↦ a) := by
  dsimp [fddotMonOrderIso, orderIsoOfFrameHoms]; exact monFrameToFddot_box X a

@[simp]
theorem fddotMonOrderIso_symm_diamond (X : CompHaus.{u}) (a : Opens X) :
    (fddotMonOrderIso X).symm (MonFrame.diamond a) =
      fddotMkHom monSetLiftings.{u} (compHausToTop.obj X)
        (fdotGen monSetLiftings.{u} (compHausToTop.obj X) .diamond fun _ ↦ a) := by
  dsimp [fddotMonOrderIso, orderIsoOfFrameHoms]; exact monFrameToFddot_diamond X a

/-- Objectwise homeomorphism `D̂ X ≃ₜ D_kh X` on compact Hausdorff spaces (`exm-lift-monotone`). -/
noncomputable def kkpMonDualHomeo (X : CompHaus.{u}) :
    Locale.PT (FddotObj monSetLiftings.{u} (compHausToTop.obj X)) ≃ₜ MonNbhd X :=
  (ptHomeoOfOrderIso (fddotMonOrderIso X)).trans (monDualHomeo X)

@[simp]
theorem kkpMonDualHomeo_symm_apply_apply (X : CompHaus.{u}) (W : MonNbhd X)
    (q : FddotObj monSetLiftings.{u} (compHausToTop.obj X)) :
    (kkpMonDualHomeo X).symm W q ↔ (monDualHomeo X).symm W (fddotMonOrderIso X q) := by
  dsimp [kkpMonDualHomeo, ptHomeoOfOrderIso, orderIsoToFrameHom]; rfl

private lemma theta_kkpMonDualHomeo (X : CompHaus.{u})
    (q : Locale.PT (FddotObj monSetLiftings.{u} (compHausToTop.obj X)))
    (g : MonFrame (Opens X)) :
    theta X (kkpMonDualHomeo X q) g ↔ q ((fddotMonOrderIso X).symm g) := by
  change theta X (monDualHomeo X (ptHomeoOfOrderIso (fddotMonOrderIso X) q)) g ↔
    q ((fddotMonOrderIso X).symm g)
  rw [monDualHomeo_apply, theta_zeta]
  rfl

/-- Natural isomorphism `kkpLift monSetLiftings ≅ monNbhdFunctor` on `CompHaus`
(`exm-lift-monotone`). -/
noncomputable def kkpMonNatIso :
    compHausToTop.{u} ⋙ kkpLift monSetLiftings.{u} ≅
      monNbhdFunctor.{u} ⋙ compHausToTop.{u} :=
  NatIso.ofComponents
    (fun X ↦ Locale.topCatIsoOfHomeo (X := (compHausToTop ⋙ kkpLift monSetLiftings.{u}).obj X)
      (Y := (monNbhdFunctor.{u} ⋙ compHausToTop.{u}).obj X) (kkpMonDualHomeo X))
    fun {X Y} f ↦ by
      apply ConcreteCategory.hom_ext
      intro (p : Locale.PT (FddotObj monSetLiftings.{u} (compHausToTop.obj X)))
      apply (monDualHomeo Y).symm.injective
      apply MonFrame.ext_hom
      · intro a
        let a' : Opens (compHausToTop.obj Y) := a
        change theta Y (kkpMonDualHomeo Y (p.comp (FddotMap monSetLiftings (compHausToTop.map f))))
            (MonFrame.box a) =
          theta Y (MonNbhd.map f.hom.hom (kkpMonDualHomeo X p)) (MonFrame.box a)
        apply propext
        rw [theta_kkpMonDualHomeo, FrameHom.comp_apply, fddotMonOrderIso_symm_box, FddotMap_mkHom]
        change p (fddotMkHom monSetLiftings (compHausToTop.obj X)
            (FdotMap monSetLiftings (compHausToTop.map f)
              (fdotGen monSetLiftings (compHausToTop.obj Y) .box fun _ ↦ a'))) ↔
          theta Y (MonNbhd.map f.hom.hom (kkpMonDualHomeo X p)) (MonFrame.box a)
        rw [FdotMap_fdotGen, theta_box, mem_monNbhd_map]
        change p (fddotMkHom monSetLiftings (compHausToTop.obj X)
            (fdotGen monSetLiftings (compHausToTop.obj X) .box fun _ ↦ Opens.comap f.hom.hom a)) ↔
          ((Opens.comap f.hom.hom a : Opens X) : Set X) ∈ kkpMonDualHomeo X p
        rw [← theta_box (X := X), theta_kkpMonDualHomeo, fddotMonOrderIso_symm_box]
      · intro a
        let a' : Opens (compHausToTop.obj Y) := a
        change theta Y (kkpMonDualHomeo Y (p.comp (FddotMap monSetLiftings (compHausToTop.map f))))
            (MonFrame.diamond a) =
          theta Y (MonNbhd.map f.hom.hom (kkpMonDualHomeo X p)) (MonFrame.diamond a)
        apply propext
        rw [theta_kkpMonDualHomeo, FrameHom.comp_apply, fddotMonOrderIso_symm_diamond,
          FddotMap_mkHom]
        change p (fddotMkHom monSetLiftings (compHausToTop.obj X)
            (FdotMap monSetLiftings (compHausToTop.map f)
              (fdotGen monSetLiftings (compHausToTop.obj Y) .diamond fun _ ↦ a'))) ↔
          theta Y (MonNbhd.map f.hom.hom (kkpMonDualHomeo X p)) (MonFrame.diamond a)
        rw [FdotMap_fdotGen, theta_diamond, mem_monNbhd_map]
        change p (fddotMkHom monSetLiftings (compHausToTop.obj X)
            (fdotGen monSetLiftings (compHausToTop.obj X) .diamond fun _ ↦
              Opens.comap f.hom.hom a)) ↔
          ((Opens.comap f.hom.hom a : Opens X) : Set X)ᶜ ∉ kkpMonDualHomeo X p
        rw [← theta_diamond (X := X), theta_kkpMonDualHomeo, fddotMonOrderIso_symm_diamond]

/-- Agreement of the lifted box lifting with `monBoxLifting` under `kkpMonDualHomeo`
(`exa:lift-pred-lift-mon`). -/
theorem kkpMonBox_eq (X : CompHaus.{u}) (a : Fin 1 → Opens X) :
    Opens.comap
      (⟨(kkpMonDualHomeo X).symm, (kkpMonDualHomeo X).symm.continuous⟩ :
        C(MonNbhd X, (kkpLift monSetLiftings.{u}).obj (compHausToTop.obj X)))
      ((liftedPredLifting monSetLiftings.{u} .box).app (compHausToTop.obj X) a) =
      monBoxLifting.app X a := by
  have ha : a = fun _ ↦ a 0 := funext fun j ↦ congrArg a (Fin.eq_zero j)
  rw [ha]
  ext W
  change (kkpMonDualHomeo X).symm W (qMonBox X (a 0)) ↔ W ∈ dboxOpen (a 0)
  rw [kkpMonDualHomeo_symm_apply_apply, monDualHomeo_symm_apply, fddotMonOrderIso_box,
    theta_box, mem_dboxOpen]

/-- Agreement of the lifted diamond lifting with `monDiamondLifting` under `kkpMonDualHomeo`
(`exa:lift-pred-lift-mon`). -/
theorem kkpMonDiamond_eq (X : CompHaus.{u}) (a : Fin 1 → Opens X) :
    Opens.comap
      (⟨(kkpMonDualHomeo X).symm, (kkpMonDualHomeo X).symm.continuous⟩ :
        C(MonNbhd X, (kkpLift monSetLiftings.{u}).obj (compHausToTop.obj X)))
      ((liftedPredLifting monSetLiftings.{u} .diamond).app (compHausToTop.obj X) a) =
      monDiamondLifting.app X a := by
  have ha : a = fun _ ↦ a 0 := funext fun j ↦ congrArg a (Fin.eq_zero j)
  rw [ha]
  ext W
  change (kkpMonDualHomeo X).symm W (qMonDia X (a 0)) ↔ W ∈ ddiamondOpen (a 0)
  rw [kkpMonDualHomeo_symm_apply_apply, monDualHomeo_symm_apply, fddotMonOrderIso_diamond,
    theta_diamond, mem_ddiamondOpen]

/-! #### Vietoris functor (`exm-lift-viet`, `exa:lift-pred-lift-viet`) -/

private noncomputable abbrev qVietBox (X : CompHaus.{u}) (a : Opens X) :
    FddotObj kripkeLiftings.{u} (compHausToTop.obj X) :=
  fddotMkHom kripkeLiftings (compHausToTop.obj X)
    (fdotGen kripkeLiftings (compHausToTop.obj X) .box fun _ ↦ a)

private noncomputable abbrev qVietDia (X : CompHaus.{u}) (a : Opens X) :
    FddotObj kripkeLiftings.{u} (compHausToTop.obj X) :=
  fddotMkHom kripkeLiftings (compHausToTop.obj X)
    (fdotGen kripkeLiftings (compHausToTop.obj X) .diamond fun _ ↦ a)

private noncomputable def vietFrameToFddot (X : CompHaus.{u}) :
    FrameHom (VietorisFrame (Opens X)) (FddotObj kripkeLiftings.{u} (compHausToTop.obj X)) :=
  VietorisFrame.lift (qVietBox X) (qVietDia X)
    (by
      rw [← map_top (fddotMkHom kripkeLiftings (compHausToTop.obj X))]
      exact OrderHomClass.mono _ fun (b : Set X) _ ↦ Set.subset_univ b)
    (fun x y ↦ by
      rw [← map_inf (fddotMkHom kripkeLiftings (compHausToTop.obj X))]
      exact OrderHomClass.mono _ fun (b : Set X) ⟨hx, hy⟩ ↦ Set.subset_inter hx hy)
    (fun x y hxy ↦ OrderHomClass.mono _ fun (b : Set X) hb ↦ Set.Subset.trans hb hxy)
    (fun x y ↦ by
      rw [← map_inf (fddotMkHom kripkeLiftings (compHausToTop.obj X))]
      exact OrderHomClass.mono _ fun (b : Set X) ⟨hbx, z, hzb, hzy⟩ ↦ ⟨z, hzb, hbx hzb, hzy⟩)
    (fun A hne hdir ↦ (fddotMkHom_gen_sSup_dir kripkeLiftings (compHausToTop.obj X)
      .box kripkeBoxLifting_isMonotone.{u} A hne hdir).le)
    (by
      rw [← map_bot (fddotMkHom kripkeLiftings (compHausToTop.obj X))]
      refine congrArg (fddotMkHom _ _) (Subtype.ext ?_)
      ext (b : Set X); change (b ∩ ∅).Nonempty ↔ False; simp)
    (fun x y ↦ by
      rw [← map_sup (fddotMkHom kripkeLiftings (compHausToTop.obj X))]
      exact OrderHomClass.mono _ fun (b : Set X) ⟨z, hzb, hz⟩ ↦
        hz.elim (fun hzx ↦ Or.inl ⟨z, hzb, hzx⟩) fun hzy ↦ Or.inr ⟨z, hzb, hzy⟩)
    (fun x y hxy ↦ OrderHomClass.mono _ fun (b : Set X) ⟨z, hzb, hzx⟩ ↦ ⟨z, hzb, hxy hzx⟩)
    (fun x y ↦ by
      rw [← map_sup (fddotMkHom kripkeLiftings (compHausToTop.obj X))]
      refine OrderHomClass.mono _ fun (b : Set X) hsub ↦ ?_
      classical
      by_cases hbx : b ⊆ (x : Set X)
      · exact Or.inl hbx
      · obtain ⟨z, hzb, hzx⟩ := Set.not_subset.mp hbx
        exact Or.inr ⟨z, hzb, (hsub hzb).resolve_left hzx⟩)
    (fun A hne hdir ↦ (fddotMkHom_gen_sSup_dir kripkeLiftings (compHausToTop.obj X)
      .diamond kripkeDiamondLifting_isMonotone.{u} A hne hdir).le)

private lemma vietFrameToFddot_box (X : CompHaus.{u}) (a : Opens X) :
    vietFrameToFddot X (VietorisFrame.box a) = qVietBox X a := by
  dsimp [vietFrameToFddot]; exact VietorisFrame.lift_box _ _ _ _ _ _ _ _ _ _ _ _ a

private lemma vietFrameToFddot_diamond (X : CompHaus.{u}) (a : Opens X) :
    vietFrameToFddot X (VietorisFrame.diamond a) = qVietDia X a := by
  dsimp [vietFrameToFddot]; exact VietorisFrame.lift_diamond _ _ _ _ _ _ _ _ _ _ _ _ a

private def compactsToPower {X : CompHaus.{u}} (K : Compacts X) :
    powerFunctor.obj (compHausToTop.obj X) :=
  (K : Set X)

private noncomputable def fdotVietToOpens (X : CompHaus.{u}) :
    FrameHom (FdotObj kripkeLiftings.{u} (compHausToTop.obj X)) (Opens (Compacts X)) :=
  fdotPreimageOpensHom kripkeLiftings (compHausToTop.obj X) compactsToPower fun op a ↦ by
    let b : Opens X := a 0
    cases op
    · change IsOpen { K : Compacts X | (K : Set X) ⊆ (b : Set X) }
      exact Compacts.isOpen_subsets_of_isOpen b.isOpen
    · change IsOpen { K : Compacts X | ((K : Set X) ∩ (b : Set X)).Nonempty }
      exact Compacts.isOpen_inter_nonempty_of_isOpen b.isOpen

private noncomputable def fddotVietToOpens (X : CompHaus.{u}) :
    FrameHom (FddotObj kripkeLiftings.{u} (compHausToTop.obj X)) (Opens (Compacts X)) :=
  fddotLift (fdotVietToOpens X) fun _ hp ↦ by
    rcases hp with ⟨op, k, _, a, B, hBne, hBdir, rfl⟩
    rcases Fin.eq_zero k with rfl
    let B' : Set (Opens X) := B
    cases op
    · have hsc := vietorisBoxLifting_isScottCont.{u} 0 X (fun _ ↦ ⊥) B' hBne hBdir
      ext K
      let K' : compHausToTop.obj (vietorisCompHaus.obj X) := K
      have hK := eq_iff_iff.mp (congrArg
        (fun u : Opens (compHausToTop.obj (vietorisCompHaus.obj X)) ↦ K' ∈ u) hsc)
      simp only [Opens.mem_iSup, exists_prop] at hK
      simp only [fin1_update_zero] at hK
      change (K : Set X) ⊆ ((sSup B' : Opens X) : Set X) ↔
        ∃ b ∈ B', (K : Set X) ⊆ (b : Set X) at hK
      dsimp only [fdotVietToOpens]
      simp only [SetLike.mem_coe, map_iSup, Opens.mem_iSup, exists_prop,
        mem_fdotPreimageOpensHom, coe_fdotGen]
      change (∃ b ∈ B', (K : Set X) ⊆ (b : Set X)) ↔
        (K : Set X) ⊆ ((sSup B' : Opens X) : Set X)
      exact hK.symm
    · have hsc := vietorisDiamondLifting_isScottCont.{u} 0 X (fun _ ↦ ⊥) B' hBne hBdir
      ext K
      let K' : compHausToTop.obj (vietorisCompHaus.obj X) := K
      have hK := eq_iff_iff.mp (congrArg
        (fun u : Opens (compHausToTop.obj (vietorisCompHaus.obj X)) ↦ K' ∈ u) hsc)
      simp only [Opens.mem_iSup, exists_prop] at hK
      simp only [fin1_update_zero] at hK
      change ((K : Set X) ∩ ((sSup B' : Opens X) : Set X)).Nonempty ↔
        ∃ b ∈ B', ((K : Set X) ∩ (b : Set X)).Nonempty at hK
      dsimp only [fdotVietToOpens]
      simp only [SetLike.mem_coe, map_iSup, Opens.mem_iSup, exists_prop,
        mem_fdotPreimageOpensHom, coe_fdotGen]
      change (∃ b ∈ B', ((K : Set X) ∩ (b : Set X)).Nonempty) ↔
        ((K : Set X) ∩ ((sSup B' : Opens X) : Set X)).Nonempty
      exact hK.symm

private lemma fddotVietToOpens_qBox (X : CompHaus.{u}) (a : Opens X) :
    fddotVietToOpens X (qVietBox X a) =
      ⟨{ K : Compacts X | (K : Set X) ⊆ a }, Compacts.isOpen_subsets_of_isOpen a.isOpen⟩ := by
  let a' : Opens (compHausToTop.obj X) := a
  change fddotLift (fdotVietToOpens X) _
      (fddotMkHom kripkeLiftings (compHausToTop.obj X)
        (fdotGen kripkeLiftings (compHausToTop.obj X) .box fun _ ↦ a')) = _
  rw [fddotLift_mkHom]
  ext K
  dsimp only [fdotVietToOpens]
  rw [SetLike.mem_coe, mem_fdotPreimageOpensHom, coe_fdotGen]
  rfl

private lemma fddotVietToOpens_qDia (X : CompHaus.{u}) (a : Opens X) :
    fddotVietToOpens X (qVietDia X a) =
      ⟨{ K : Compacts X | ((K : Set X) ∩ a).Nonempty },
        Compacts.isOpen_inter_nonempty_of_isOpen a.isOpen⟩ := by
  let a' : Opens (compHausToTop.obj X) := a
  change fddotLift (fdotVietToOpens X) _
      (fddotMkHom kripkeLiftings (compHausToTop.obj X)
        (fdotGen kripkeLiftings (compHausToTop.obj X) .diamond fun _ ↦ a')) = _
  rw [fddotLift_mkHom]
  ext K
  dsimp only [fdotVietToOpens]
  rw [SetLike.mem_coe, mem_fdotPreimageOpensHom, coe_fdotGen]
  rfl

private noncomputable def fddotToVietFrame (X : CompHaus.{u}) :
    FrameHom (FddotObj kripkeLiftings.{u} (compHausToTop.obj X)) (VietorisFrame (Opens X)) :=
  (vietorisEta X).inv.hom.comp (fddotVietToOpens X)

private lemma fddotVietOrderIso_left_inv (X : CompHaus.{u}) :
    (vietFrameToFddot X).comp (fddotToVietFrame X) = FrameHom.id _ := by
  apply fddot_frameHom_ext
  intro op a
  rw [FrameHom.comp_apply, FrameHom.id_apply]
  let b : Opens X := a 0
  have ha : a = fun _ ↦ b := funext fun j ↦ congrArg a (Fin.eq_zero j)
  rw [ha]
  cases op
  · change vietFrameToFddot X ((vietorisEta X).inv (fddotVietToOpens X (qVietBox X b))) = _
    rw [fddotVietToOpens_qBox, vietorisEta_inv_box, vietFrameToFddot_box]
  · change vietFrameToFddot X ((vietorisEta X).inv (fddotVietToOpens X (qVietDia X b))) = _
    rw [fddotVietToOpens_qDia, vietorisEta_inv_diamond, vietFrameToFddot_diamond]

private lemma fddotVietOrderIso_right_inv (X : CompHaus.{u}) :
    (fddotToVietFrame X).comp (vietFrameToFddot X) = FrameHom.id _ := by
  apply VietorisFrame.ext_hom <;> intro a <;> rw [FrameHom.comp_apply, FrameHom.id_apply]
  · change (vietorisEta X).inv (fddotVietToOpens X (vietFrameToFddot X (VietorisFrame.box a))) = _
    rw [vietFrameToFddot_box, fddotVietToOpens_qBox, vietorisEta_inv_box]
  · change (vietorisEta X).inv
      (fddotVietToOpens X (vietFrameToFddot X (VietorisFrame.diamond a))) = _
    rw [vietFrameToFddot_diamond, fddotVietToOpens_qDia, vietorisEta_inv_diamond]

/-- Order isomorphism `F̂_{λ^□, λ^◇} X ≃o V(Ω X)` for `X : CompHaus` (`exm-lift-viet`). -/
noncomputable def fddotVietOrderIso (X : CompHaus.{u}) :
    FddotObj kripkeLiftings.{u} (compHausToTop.obj X) ≃o VietorisFrame (Opens X) :=
  orderIsoOfFrameHoms (fddotToVietFrame X) (vietFrameToFddot X)
    (fddotVietOrderIso_left_inv X) (fddotVietOrderIso_right_inv X)

@[simp]
theorem fddotVietOrderIso_box (X : CompHaus.{u}) (a : Opens X) :
    fddotVietOrderIso X (fddotMkHom kripkeLiftings.{u} (compHausToTop.obj X)
      (fdotGen kripkeLiftings.{u} (compHausToTop.obj X) .box fun _ ↦ a)) =
      VietorisFrame.box a := by
  dsimp [fddotVietOrderIso, orderIsoOfFrameHoms, fddotToVietFrame]
  change (vietorisEta X).inv (fddotVietToOpens X (qVietBox X a)) = VietorisFrame.box a
  rw [fddotVietToOpens_qBox, vietorisEta_inv_box]

@[simp]
theorem fddotVietOrderIso_diamond (X : CompHaus.{u}) (a : Opens X) :
    fddotVietOrderIso X (fddotMkHom kripkeLiftings.{u} (compHausToTop.obj X)
      (fdotGen kripkeLiftings.{u} (compHausToTop.obj X) .diamond fun _ ↦ a)) =
      VietorisFrame.diamond a := by
  dsimp [fddotVietOrderIso, orderIsoOfFrameHoms, fddotToVietFrame]
  change (vietorisEta X).inv (fddotVietToOpens X (qVietDia X a)) = VietorisFrame.diamond a
  rw [fddotVietToOpens_qDia, vietorisEta_inv_diamond]

@[simp]
theorem fddotVietOrderIso_symm_box (X : CompHaus.{u}) (a : Opens X) :
    (fddotVietOrderIso X).symm (VietorisFrame.box a) =
      fddotMkHom kripkeLiftings.{u} (compHausToTop.obj X)
        (fdotGen kripkeLiftings.{u} (compHausToTop.obj X) .box fun _ ↦ a) := by
  dsimp [fddotVietOrderIso, orderIsoOfFrameHoms]; exact vietFrameToFddot_box X a

@[simp]
theorem fddotVietOrderIso_symm_diamond (X : CompHaus.{u}) (a : Opens X) :
    (fddotVietOrderIso X).symm (VietorisFrame.diamond a) =
      fddotMkHom kripkeLiftings.{u} (compHausToTop.obj X)
        (fdotGen kripkeLiftings.{u} (compHausToTop.obj X) .diamond fun _ ↦ a) := by
  dsimp [fddotVietOrderIso, orderIsoOfFrameHoms]; exact vietFrameToFddot_diamond X a

/-- Objectwise homeomorphism `P̂ X ≃ₜ Compacts X` on compact Hausdorff spaces (`exm-lift-viet`). -/
noncomputable def kkpVietDualHomeo (X : CompHaus.{u}) :
    Locale.PT (FddotObj kripkeLiftings.{u} (compHausToTop.obj X)) ≃ₜ Compacts X :=
  (ptHomeoOfOrderIso (fddotVietOrderIso X)).trans (vietorisDualHomeo X)

@[simp]
theorem kkpVietDualHomeo_symm_apply_apply (X : CompHaus.{u}) (K : Compacts X)
    (q : FddotObj kripkeLiftings.{u} (compHausToTop.obj X)) :
    (kkpVietDualHomeo X).symm K q ↔ (vietorisDualHomeo X).symm K (fddotVietOrderIso X q) := by
  dsimp [kkpVietDualHomeo, ptHomeoOfOrderIso, orderIsoToFrameHom]; rfl

private lemma vietTheta_kkpVietDualHomeo (X : CompHaus.{u})
    (q : Locale.PT (FddotObj kripkeLiftings.{u} (compHausToTop.obj X)))
    (g : VietorisFrame (Opens X)) :
    vietTheta X (kkpVietDualHomeo X q) g ↔ q ((fddotVietOrderIso X).symm g) := by
  change vietTheta X (vietorisDualHomeo X (ptHomeoOfOrderIso (fddotVietOrderIso X) q)) g ↔
    q ((fddotVietOrderIso X).symm g)
  rw [vietorisDualHomeo_apply, vietTheta_vietZeta]
  rfl

/-- Natural isomorphism `kkpLift kripkeLiftings ≅ vietorisCompHaus` on `CompHaus`
(`exm-lift-viet`). -/
noncomputable def kkpVietNatIso :
    compHausToTop.{u} ⋙ kkpLift kripkeLiftings.{u} ≅
      vietorisCompHaus.{u} ⋙ compHausToTop.{u} :=
  NatIso.ofComponents
    (fun X ↦ Locale.topCatIsoOfHomeo (X := (compHausToTop ⋙ kkpLift kripkeLiftings.{u}).obj X)
      (Y := (vietorisCompHaus.{u} ⋙ compHausToTop.{u}).obj X) (kkpVietDualHomeo X))
    fun {X Y} f ↦ by
      apply ConcreteCategory.hom_ext
      intro (p : Locale.PT (FddotObj kripkeLiftings.{u} (compHausToTop.obj X)))
      apply (vietorisDualHomeo Y).symm.injective
      apply VietorisFrame.ext_hom
      · intro a
        let a' : Opens (compHausToTop.obj Y) := a
        change vietTheta Y
            (kkpVietDualHomeo Y (p.comp (FddotMap kripkeLiftings (compHausToTop.map f))))
            (VietorisFrame.box a) =
          vietTheta Y (Compacts.map f f.hom.hom.continuous (kkpVietDualHomeo X p))
            (VietorisFrame.box a)
        apply propext
        rw [vietTheta_kkpVietDualHomeo, FrameHom.comp_apply, fddotVietOrderIso_symm_box,
          FddotMap_mkHom]
        change p (fddotMkHom kripkeLiftings (compHausToTop.obj X)
            (FdotMap kripkeLiftings (compHausToTop.map f)
              (fdotGen kripkeLiftings (compHausToTop.obj Y) .box fun _ ↦ a'))) ↔
          vietTheta Y (Compacts.map f f.hom.hom.continuous (kkpVietDualHomeo X p))
            (VietorisFrame.box a)
        rw [FdotMap_fdotGen, vietTheta_box, Compacts.coe_map, Set.image_subset_iff]
        change p (fddotMkHom kripkeLiftings (compHausToTop.obj X)
            (fdotGen kripkeLiftings (compHausToTop.obj X) .box fun _ ↦ Opens.comap f.hom.hom a)) ↔
          (kkpVietDualHomeo X p : Set X) ⊆ (Opens.comap f.hom.hom a : Opens X)
        rw [← vietTheta_box (X := X), vietTheta_kkpVietDualHomeo, fddotVietOrderIso_symm_box]
      · intro a
        let a' : Opens (compHausToTop.obj Y) := a
        change vietTheta Y
            (kkpVietDualHomeo Y (p.comp (FddotMap kripkeLiftings (compHausToTop.map f))))
            (VietorisFrame.diamond a) =
          vietTheta Y (Compacts.map f f.hom.hom.continuous (kkpVietDualHomeo X p))
            (VietorisFrame.diamond a)
        apply propext
        rw [vietTheta_kkpVietDualHomeo, FrameHom.comp_apply, fddotVietOrderIso_symm_diamond,
          FddotMap_mkHom]
        change p (fddotMkHom kripkeLiftings (compHausToTop.obj X)
            (FdotMap kripkeLiftings (compHausToTop.map f)
              (fdotGen kripkeLiftings (compHausToTop.obj Y) .diamond fun _ ↦ a'))) ↔
          vietTheta Y (Compacts.map f f.hom.hom.continuous (kkpVietDualHomeo X p))
            (VietorisFrame.diamond a)
        rw [FdotMap_fdotGen, vietTheta_diamond, Compacts.coe_map]
        have himg : ((⇑f '' (kkpVietDualHomeo X p : Set X)) ∩ a).Nonempty ↔
            ((kkpVietDualHomeo X p : Set X) ∩ (Opens.comap f.hom.hom a : Opens X)).Nonempty :=
          ⟨fun ⟨_, ⟨x, hxK, rfl⟩, hx⟩ ↦ ⟨x, hxK, hx⟩,
            fun ⟨x, hxK, hx⟩ ↦ ⟨f x, ⟨x, hxK, rfl⟩, hx⟩⟩
        rw [himg]
        change p (fddotMkHom kripkeLiftings (compHausToTop.obj X)
            (fdotGen kripkeLiftings (compHausToTop.obj X) .diamond fun _ ↦
              Opens.comap f.hom.hom a)) ↔
          ((kkpVietDualHomeo X p : Set X) ∩ (Opens.comap f.hom.hom a : Opens X)).Nonempty
        rw [← vietTheta_diamond (X := X), vietTheta_kkpVietDualHomeo,
          fddotVietOrderIso_symm_diamond]

/-- Agreement of the lifted box lifting with `vietorisBoxLifting` under `kkpVietDualHomeo`
(`exa:lift-pred-lift-viet`). -/
theorem kkpVietBox_eq (X : CompHaus.{u}) (a : Fin 1 → Opens X) :
    Opens.comap
      (⟨(kkpVietDualHomeo X).symm, (kkpVietDualHomeo X).symm.continuous⟩ :
        C(Compacts X, (kkpLift kripkeLiftings.{u}).obj (compHausToTop.obj X)))
      ((liftedPredLifting kripkeLiftings.{u} .box).app (compHausToTop.obj X) a) =
      vietorisBoxLifting.app X a := by
  have ha : a = fun _ ↦ a 0 := funext fun j ↦ congrArg a (Fin.eq_zero j)
  rw [ha]
  ext K
  change (kkpVietDualHomeo X).symm K (qVietBox X (a 0)) ↔ (K : Set X) ⊆ (a 0 : Set X)
  rw [kkpVietDualHomeo_symm_apply_apply, vietorisDualHomeo_symm_apply, fddotVietOrderIso_box,
    vietTheta_box]

/-- Agreement of the lifted diamond lifting with `vietorisDiamondLifting` under `kkpVietDualHomeo`
(`exa:lift-pred-lift-viet`). -/
theorem kkpVietDiamond_eq (X : CompHaus.{u}) (a : Fin 1 → Opens X) :
    Opens.comap
      (⟨(kkpVietDualHomeo X).symm, (kkpVietDualHomeo X).symm.continuous⟩ :
        C(Compacts X, (kkpLift kripkeLiftings.{u}).obj (compHausToTop.obj X)))
      ((liftedPredLifting kripkeLiftings.{u} .diamond).app (compHausToTop.obj X) a) =
      vietorisDiamondLifting.app X a := by
  have ha : a = fun _ ↦ a 0 := funext fun j ↦ congrArg a (Fin.eq_zero j)
  rw [ha]
  ext K
  change (kkpVietDualHomeo X).symm K (qVietDia X (a 0)) ↔
    ((K : Set X) ∩ (a 0 : Set X)).Nonempty
  rw [kkpVietDualHomeo_symm_apply_apply, vietorisDualHomeo_symm_apply, fddotVietOrderIso_diamond,
    vietTheta_diamond]

/-! #### Non-liftability of `trivialTopFunctor` (`cgl-lmcs-revision1.tex`, `L2496-2506`) -/

/-- `IndiscreteTwo` is not a `T₀` topological space. -/
theorem not_t0Space_indiscreteTwo : ¬ T0Space (IndiscreteTwo.{u}) := by
  intro ht0
  let x₀ : IndiscreteTwo.{u} := ⟨ULift.up false⟩
  let x₁ : IndiscreteTwo.{u} := ⟨ULift.up true⟩
  have hopen : ∀ s : Set (IndiscreteTwo.{u}), IsOpen s → s = ∅ ∨ s = Set.univ := by
    intro s hs
    change TopologicalSpace.GenerateOpen ∅ s at hs
    induction hs with
    | basic _ h => exact False.elim h
    | univ => exact Or.inr rfl
    | inter _ _ _ _ h₁ h₂ => rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;> simp
    | sUnion S _ ih =>
      by_cases h : Set.univ ∈ S
      · exact Or.inr (Set.eq_univ_of_univ_subset (Set.subset_sUnion_of_mem h))
      · exact Or.inl (Set.sUnion_eq_empty.mpr fun t ht ↦
          (ih t ht).resolve_right fun hu ↦ h (hu ▸ ht))
  have hinsep : Inseparable x₀ x₁ := by
    rw [inseparable_iff_forall_isOpen]
    intro s hs
    rcases hopen s hs with rfl | rfl <;> simp
  exact Bool.false_ne_true (congrArg (fun x : IndiscreteTwo.{u} ↦ x.val.down) hinsep.eq)

/-- `trivialTopFunctor` does not preserve sobriety (`L2496-2506`). -/
theorem trivialTopFunctor_not_preserves_sobProp :
    ¬ (∀ X : TopCat.{u}, Locale.SobProp X → Locale.SobProp (trivialTopFunctor.{u}.obj X)) := by
  intro hpres
  have h1 : Locale.SobProp (TopCat.of PUnit.{u + 1}) :=
    ⟨inferInstance, Locale.quasiSober_of_t2Space⟩
  exact not_t0Space_indiscreteTwo.{u} (hpres (TopCat.of PUnit.{u + 1}) h1).1

/-- `trivialTopFunctor` is not naturally isomorphic to any KKP lift `kkpLift pl`
(`L2496-2506`). -/
theorem trivialTopFunctor_not_natIso_kkpLift {T : Type u ⥤ Type u} {I : Type w} {arity : I → ℕ}
    (pl : ∀ i : I, SetPredLifting T (arity i)) :
    ¬ Nonempty (trivialTopFunctor.{u} ≅ kkpLift pl) := by
  rintro ⟨e⟩
  let h := TopCat.homeoOfIso (e.app (TopCat.of PUnit.{u + 1}))
  have _ : T0Space ((kkpLift pl).obj (TopCat.of PUnit.{u + 1})) :=
    kkpLift_t0Space pl (TopCat.of PUnit.{u + 1})
  exact not_t0Space_indiscreteTwo.{u} h.symm.t0Space

/-- Non-vacuity witness for `kkpLift`, `liftedPredLifting`, and `liftedSig`. -/
theorem kkpLift_nonvac :
    ∃ (X : CompHaus.{0})
      (p₁ p₂ : (kkpLift kripkeLiftings.{0}).obj (compHausToTop.obj X))
      (a : Fin 1 → Opens (compHausToTop.obj X)),
      p₁ ≠ p₂ ∧
      p₁ ∈ (liftedPredLifting kripkeLiftings.{0} .box).app (compHausToTop.obj X) a ∧
      p₂ ∉ (liftedPredLifting kripkeLiftings.{0} .box).app (compHausToTop.obj X) a ∧
      (liftedSig kripkeLiftings.{0}).IsCharacteristic ∧
      (liftedSig kripkeLiftings.{0}).IsScottCont := by
  let X : CompHaus.{0} := CompHaus.of Bool
  let K₁ : Compacts X := ⟨{true}, isCompact_singleton⟩
  let K₂ : Compacts X := ⊤
  let p₁ : (kkpLift kripkeLiftings.{0}).obj (compHausToTop.obj X) := (kkpVietDualHomeo X).symm K₁
  let p₂ : (kkpLift kripkeLiftings.{0}).obj (compHausToTop.obj X) := (kkpVietDualHomeo X).symm K₂
  let a₀ : Opens X := ⟨{true}, show IsOpen ({true} : Set Bool) from isOpen_discrete _⟩
  let a : Fin 1 → Opens (compHausToTop.obj X) := fun _ ↦ a₀
  have hp₁ : p₁ ∈ (liftedPredLifting kripkeLiftings.{0} .box).app (compHausToTop.obj X) a := by
    change (kkpVietDualHomeo X).symm K₁ (qVietBox X a₀)
    rw [kkpVietDualHomeo_symm_apply_apply, vietorisDualHomeo_symm_apply, fddotVietOrderIso_box,
      vietTheta_box]
    exact Set.Subset.rfl
  have hp₂ : p₂ ∉ (liftedPredLifting kripkeLiftings.{0} .box).app (compHausToTop.obj X) a := by
    intro hmem
    change (kkpVietDualHomeo X).symm K₂ (qVietBox X a₀) at hmem
    rw [kkpVietDualHomeo_symm_apply_apply, vietorisDualHomeo_symm_apply, fddotVietOrderIso_box,
      vietTheta_box] at hmem
    have hfalse : false ∈ ({true} : Set Bool) := hmem (Set.mem_univ false)
    exact Bool.false_ne_true hfalse
  have hm : ∀ i : KripkeOp, (kripkeLiftings.{0} i).IsMonotone
    | .box => kripkeBoxLifting_isMonotone
    | .diamond => kripkeDiamondLifting_isMonotone
  exact ⟨X, p₁, p₂, a, fun h ↦ hp₂ (h ▸ hp₁), hp₁, hp₂,
    liftedSig_isCharacteristic _, liftedSig_isScottCont _ hm⟩

end Examples

end Papers.arxiv_1903_08837
