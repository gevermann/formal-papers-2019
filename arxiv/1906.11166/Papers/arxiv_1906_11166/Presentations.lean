module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiri Adamek, "On free completely iterative
   algebras", arXiv:1906.11166, https://arxiv.org/abs/1906.11166. Original paper copyright (c)
   2019 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Equivalence
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Papers.arxiv_1906_11166.WorrellTerminal

import Mathlib.CategoryTheory.Filtered.Basic
import Mathlib.CategoryTheory.Limits.Types.Filtered
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod

/-!
# Presentations of Finitary Set Functors, Varieties, and Quotient Fixed Points (Section 4.1–4.7)

Formalization of Definition 4.1, Proposition 4.2,
Remark 4.3, Corollary 4.3, Remark 4.6,
Theorem 4.5, Remark 4.6, Lemma 4.7, and
Proposition 4.11 of `arXiv:1906.11166` ("On Free Completely Iterative
Algebras" by Jiří Adámek).

Includes a public compiling counterexample (`literalEpsEquations_not_equiv`) to the literal
nullary-context variable set `X = {x₁, …, xₙ, y₁, …, yₘ}` of Remark 4.3 (`main.tex:511`), together
with the repaired contextual `ε`-equations over arbitrary finite variable sets `ULift (Fin n)`.

## Main definitions

* `Papers.arxiv_1906_11166.Presentation`: a finitary signature `Σ` with a componentwise
  surjective natural transformation `ε : H_Σ ↠ F` (Definition 4.1).
* `Papers.arxiv_1906_11166.canonicalPresentation`: canonical presentation of any finitary `F`
  with `Σ_n = F (ULift (Fin n))` (Proposition 4.2 / Remark 4.3).
* `Papers.arxiv_1906_11166.EpsEquation`, `EpsVariety`: contextual `ε`-equations and the variety
  of `Σ`-algebras satisfying them (Proposition 4.2).
* `Papers.arxiv_1906_11166.EpsCong`, `epsInfCong`: the finite congruence `~` on `μ H_Σ`
  (Corollary 4.3) and the cut-wise congruence `~*` on `ν H_Σ` (Remark 4.6).
* `Papers.arxiv_1906_11166.kStar`: coalgebra-homomorphism section splitting `k̂ : ν H_Σ ↠ ν F`
  (Lemma 4.7).

## Main results

* `Papers.arxiv_1906_11166.hasPresentation_iff_finitary`: a set endofunctor has a presentation
  iff it is finitary (Proposition 4.2(1)).
* `Papers.arxiv_1906_11166.algEquivEpsVariety`: `Endofunctor.Algebra F ≌ EpsVariety P`
  (Proposition 4.2(2)).
* `Papers.arxiv_1906_11166.literalEpsEquations_not_equiv`: counterexample to the literal empty
  variable context `X = {x₁,…,yₘ}` for `n = m = 0` (`main.tex:511`).
* `Papers.arxiv_1906_11166.initAlgQuotIso`: `Quot (EpsCong P) ≅ μ F` as `F`-algebras
  (Corollary 4.3).
* `Papers.arxiv_1906_11166.kStar_comp_kHat`: `k̂ : ν H_Σ ↠ ν F` is a split epimorphism
  (Lemma 4.7).
* `Papers.arxiv_1906_11166.natTransTermOmega_comp_cutOp`: `r_n ∘ ε̂_ω = ε̂_ω ∘ r'_n`
  (Proposition 4.11).
* `Papers.arxiv_1906_11166.termCoalgQuotIso` and `isTerminal_termCoalgQuot`:
  `ν F ≅ ν H_Σ / ~*` as terminal `F`-coalgebras (Theorem 4.5).
-/

public section

namespace Papers.arxiv_1906_11166

open CategoryTheory Limits TypeCat Opposite

universe u

private lemma functor_map_comp_apply {F : Type u ⥤ Type u} {X Y Z : Type u}
    (f : X ⟶ Y) (g : Y ⟶ Z) (x : F.obj X) :
    F.map g (F.map f x) = F.map (f ≫ g) x := by
  rw [F.map_comp]; rfl

private lemma natTrans_naturality_apply {H F : Type u ⥤ Type u} (ε : H ⟶ F) {X Y : Type u}
    (f : X ⟶ Y) (x : H.obj X) :
    ε.app Y (H.map f x) = F.map f (ε.app X x) := by
  have h := ConcreteCategory.congr_hom (ε.naturality f) x
  simpa only [ConcreteCategory.comp_apply] using h

/-! ## Definition 4.1: Presentations of set functors -/

/-- Definition 4.1 (`\label{D:pres}`, `main.tex:493–496`): a presentation of a set endofunctor
`F : Type u ⥤ Type u` consists of a finitary signature `Σ` and a componentwise surjective natural
transformation `ε : H_Σ ↠ F`. -/
structure Presentation (F : Type u ⥤ Type u) where
  /-- The presenting finitary signature `Σ`. -/
  sig : Signature.{u}
  /-- The presenting natural transformation `ε : H_Σ ⟶ F`. -/
  eps : sig.functor ⟶ F
  /-- Each component `ε_X : H_Σ X → F X` is surjective (epic in `Type u`). -/
  surj : ∀ X : Type u, Function.Surjective (eps.app X)

/-! ## Proposition 4.2(1): Finitary iff presentable -/

/-- Canonical presentation of a finitary set endofunctor `F` via `Σ_n = F (ULift (Fin n))`
(Proposition 4.2 / Remark 4.3, `main.tex:503–505`). -/
def canonicalPresentation (F : Type u ⥤ Type u) [PreservesFilteredColimits F] :
    Presentation F where
  sig := { ops := fun n ↦ F.obj (ULift.{u} (Fin n)) }
  eps :=
    { app := fun X ↦ ↾fun t ↦ F.map (↾fun i : ULift.{u} (Fin t.1.1) ↦ t.2 i.down) t.1.2
      naturality := fun {X Y} f ↦ by
        apply ConcreteCategory.ext_apply
        intro ⟨⟨n, y⟩, g⟩
        change F.map (↾fun i : ULift.{u} (Fin n) ↦ f (g i.down)) y =
          F.map f (F.map (↾fun i : ULift.{u} (Fin n) ↦ g i.down) y)
        exact (functor_map_comp_apply (↾fun i : ULift.{u} (Fin n) ↦ g i.down) f y).symm }
  surj := fun X x ↦ by
    obtain ⟨S, y, hy⟩ := finitary_exists_finset F x
    let e : (S : Set X) ≃ ULift.{u} (Fin S.card) :=
      (Fintype.equivFin (S : Set X)).trans
        ((Equiv.cast (congrArg Fin (Fintype.card_coe S))).trans Equiv.ulift.symm)
    let y' : F.obj (ULift.{u} (Fin S.card)) := F.map (↾e) y
    let g : Fin S.card → X := fun i ↦ (e.symm (ULift.up i)).1
    refine ⟨⟨⟨S.card, y'⟩, g⟩, ?_⟩
    change F.map (↾fun i : ULift.{u} (Fin S.card) ↦ g i.down) (F.map (↾e) y) = x
    have hcomp : ((↾e) ≫ (↾fun i : ULift.{u} (Fin S.card) ↦ g i.down) :
        ↥(S : Set X) ⟶ X) = ↾Subtype.val := by
      apply ConcreteCategory.ext_apply
      intro s
      change (e.symm (ULift.up (e s).down)).1 = s.1
      rw [Equiv.symm_apply_apply]
    rw [functor_map_comp_apply, hcomp, hy]

/-- Finite helper: in a filtered category, merge finitely many pairs of elements of `D j` that
become equal in a colimit cocone `c`. -/
private lemma filtered_merge_pairs {J : Type u} [Category.{u} J] [IsFiltered J]
    {D : J ⥤ Type u} {c : Cocone D} (hc : IsColimit c) {j : J} :
    ∀ {m : ℕ} (a b : Fin m → D.obj j),
      (∀ i : Fin m, c.ι.app j (a i) = c.ι.app j (b i)) →
      ∃ (k : J) (f : j ⟶ k), ∀ i : Fin m, D.map f (a i) = D.map f (b i)
  | 0, _, _, _ => ⟨j, 𝟙 j, fun i ↦ Fin.elim0 i⟩
  | m + 1, a, b, h => by
    obtain ⟨k₀, f₀, hf₀⟩ := filtered_merge_pairs hc (fun i : Fin m ↦ a i.castSucc)
      (fun i : Fin m ↦ b i.castSucc) (fun i ↦ h i.castSucc)
    obtain ⟨k₁, f₁, hf₁⟩ := (Types.FilteredColimit.isColimit_eq_iff' hc
      (a (Fin.last m)) (b (Fin.last m))).mp (h (Fin.last m))
    let k₂ := IsFiltered.max k₀ k₁
    let u₁ : j ⟶ k₂ := f₀ ≫ IsFiltered.leftToMax k₀ k₁
    let u₂ : j ⟶ k₂ := f₁ ≫ IsFiltered.rightToMax k₀ k₁
    let k := IsFiltered.coeq u₁ u₂
    let e : k₂ ⟶ k := IsFiltered.coeqHom u₁ u₂
    refine ⟨k, u₁ ≫ e, fun i ↦ ?_⟩
    refine Fin.lastCases ?_ (fun r ↦ ?_) i
    · have hcoeq : u₁ ≫ e = u₂ ≫ e := IsFiltered.coeq_condition u₁ u₂
      rw [hcoeq]
      simp only [u₂, Category.assoc, Functor.map_comp, ConcreteCategory.comp_apply, hf₁]
    · simp only [u₁, Category.assoc, Functor.map_comp, ConcreteCategory.comp_apply, hf₀ r]

/-- Any set endofunctor admitting a presentation `ε : H_Σ ↠ F` is finitary
(Proposition 4.2(1), `main.tex:498–500`). -/
theorem preservesFilteredColimits_of_presentation {F : Type u ⥤ Type u} (P : Presentation F) :
    PreservesFilteredColimits F where
  preserves_filtered_colimits J _ _ :=
    { preservesColimit := fun {D} ↦
        { preserves := fun {c} hc ↦ by
            classical
            have := P.sig.preservesFilteredColimits
            have hcH : IsColimit (P.sig.functor.mapCocone c) :=
              isColimitOfPreserves P.sig.functor hc
            refine ⟨Types.FilteredColimit.isColimitOf' (D ⋙ F) (F.mapCocone c) ?_ ?_⟩
            · intro x
              obtain ⟨x', hx'⟩ := P.surj c.pt x
              obtain ⟨j, y', hy'⟩ := Types.jointly_surjective_of_isColimit hcH x'
              change P.sig.functor.map (c.ι.app j) y' = x' at hy'
              refine ⟨j, P.eps.app (D.obj j) y', ?_⟩
              change x = F.map (c.ι.app j) (P.eps.app (D.obj j) y')
              rw [← natTrans_naturality_apply P.eps (c.ι.app j) y', hy']
              exact hx'.symm
            · intro j y₁ y₂ hy
              change F.map (c.ι.app j) y₁ = F.map (c.ι.app j) y₂ at hy
              obtain ⟨t₁, ht₁⟩ := P.surj (D.obj j) y₁
              obtain ⟨t₂, ht₂⟩ := P.surj (D.obj j) y₂
              obtain ⟨⟨n₁, σ₁⟩, g₁⟩ := t₁
              obtain ⟨⟨n₂, σ₂⟩, g₂⟩ := t₂
              change Fin n₁ → D.obj j at g₁
              change Fin n₂ → D.obj j at g₂
              let t₁' : P.sig.functor.obj (D.obj j) := ⟨⟨n₁, σ₁⟩, g₁⟩
              let t₂' : P.sig.functor.obj (D.obj j) := ⟨⟨n₂, σ₂⟩, g₂⟩
              change P.eps.app (D.obj j) t₁' = y₁ at ht₁
              change P.eps.app (D.obj j) t₂' = y₂ at ht₂
              let all : Fin (n₁ + n₂) → D.obj j := Fin.addCases g₁ g₂
              let pairs : Finset (Fin (n₁ + n₂) × Fin (n₁ + n₂)) :=
                Finset.univ.filter (fun p ↦ c.ι.app j (all p.1) = c.ι.app j (all p.2))
              let eP : Fin pairs.card ≃ { p : Fin (n₁ + n₂) × Fin (n₁ + n₂) // p ∈ pairs } :=
                (Equiv.cast (congrArg Fin (Fintype.card_coe pairs).symm)).trans
                  (Fintype.equivFin { p : Fin (n₁ + n₂) × Fin (n₁ + n₂) // p ∈ pairs }).symm
              obtain ⟨k₀, f₀, hf₀⟩ := filtered_merge_pairs hc
                (fun i : Fin pairs.card ↦ all (eP i).1.1)
                (fun i : Fin pairs.card ↦ all (eP i).1.2)
                (fun i ↦ (Finset.mem_filter.mp (eP i).2).2)
              by_cases hne : 0 < n₁ + n₂
              · let T : Finset (D.obj k₀) :=
                  Finset.univ.image (fun i : Fin (n₁ + n₂) ↦ D.map f₀ (all i))
                have hTne : Nonempty (T : Set (D.obj k₀)) :=
                  ⟨⟨D.map f₀ (all ⟨0, hne⟩),
                    Finset.mem_image.mpr ⟨⟨0, hne⟩, Finset.mem_univ _, rfl⟩⟩⟩
                have hinjT : Function.Injective
                    (fun z : (T : Set (D.obj k₀)) ↦ c.ι.app k₀ z.1) := by
                  rintro ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩ heq
                  obtain ⟨i₁, -, rfl⟩ := Finset.mem_image.mp hz₁
                  obtain ⟨i₂, -, rfl⟩ := Finset.mem_image.mp hz₂
                  have hci : c.ι.app j (all i₁) = c.ι.app j (all i₂) := by
                    have hw₁ := ConcreteCategory.congr_hom (c.w f₀) (all i₁)
                    have hw₂ := ConcreteCategory.congr_hom (c.w f₀) (all i₂)
                    exact hw₁.symm.trans (heq.trans hw₂)
                  have hmem : (i₁, i₂) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hci⟩
                  let idx := eP.symm ⟨(i₁, i₂), hmem⟩
                  have hidx := hf₀ idx
                  have heqP : (eP idx).1 = (i₁, i₂) := by
                    simp only [idx, Equiv.apply_symm_apply]
                  rw [heqP] at hidx
                  exact Subtype.ext hidx
                let z₀ : (T : Set (D.obj k₀)) := Classical.choice hTne
                let r : c.pt ⟶ ↥(T : Set (D.obj k₀)) :=
                  ↾fun w ↦
                    if h : ∃ z : (T : Set (D.obj k₀)), c.ι.app k₀ z.1 = w then h.choose else z₀
                let incl : ↥(T : Set (D.obj k₀)) ⟶ D.obj k₀ := ↾Subtype.val
                have hret : incl ≫ c.ι.app k₀ ≫ r = 𝟙 ↥(T : Set (D.obj k₀)) := by
                  apply ConcreteCategory.ext_apply
                  intro z
                  have hex : ∃ z' : (T : Set (D.obj k₀)), c.ι.app k₀ z'.1 = c.ι.app k₀ z.1 :=
                    ⟨z, rfl⟩
                  change (if h : ∃ z' : (T : Set (D.obj k₀)), c.ι.app k₀ z'.1 = c.ι.app k₀ z.1 then
                    h.choose else z₀) = z
                  rw [dite_eq_left hex]
                  exact hinjT hex.choose_spec
                let u₁ : P.sig.functor.obj ↥(T : Set (D.obj k₀)) :=
                  ⟨⟨n₁, σ₁⟩, fun i : Fin n₁ ↦ ⟨D.map f₀ (g₁ i), Finset.mem_image.mpr
                    ⟨Fin.castAdd n₂ i, Finset.mem_univ _, by
                      dsimp only [all]; rw [Fin.addCases_left]⟩⟩⟩
                let u₂ : P.sig.functor.obj ↥(T : Set (D.obj k₀)) :=
                  ⟨⟨n₂, σ₂⟩, fun i : Fin n₂ ↦ ⟨D.map f₀ (g₂ i), Finset.mem_image.mpr
                    ⟨Fin.natAdd n₁ i, Finset.mem_univ _, by
                      dsimp only [all]; rw [Fin.addCases_right]⟩⟩⟩
                have hu₁ : P.sig.functor.map incl u₁ = P.sig.functor.map (D.map f₀) t₁' := rfl
                have hu₂ : P.sig.functor.map incl u₂ = P.sig.functor.map (D.map f₀) t₂' := rfl
                have himg₁ : F.map (incl ≫ c.ι.app k₀) (P.eps.app _ u₁) =
                    F.map (c.ι.app j) y₁ := by
                  rw [← functor_map_comp_apply, ← natTrans_naturality_apply P.eps incl u₁,
                    hu₁, natTrans_naturality_apply P.eps (D.map f₀) t₁', ht₁,
                    functor_map_comp_apply, c.w f₀]
                have himg₂ : F.map (incl ≫ c.ι.app k₀) (P.eps.app _ u₂) =
                    F.map (c.ι.app j) y₂ := by
                  rw [← functor_map_comp_apply, ← natTrans_naturality_apply P.eps incl u₂,
                    hu₂, natTrans_naturality_apply P.eps (D.map f₀) t₂', ht₂,
                    functor_map_comp_apply, c.w f₀]
                have heqT : P.eps.app _ u₁ = P.eps.app _ u₂ := by
                  have h1 := congrArg (F.map r) (himg₁.trans (hy.trans himg₂.symm))
                  rw [functor_map_comp_apply, functor_map_comp_apply, Category.assoc, hret,
                    F.map_id, ConcreteCategory.id_apply, ConcreteCategory.id_apply] at h1
                  exact h1
                refine ⟨k₀, f₀, ?_⟩
                change F.map (D.map f₀) y₁ = F.map (D.map f₀) y₂
                rw [← ht₁, ← ht₂, ← natTrans_naturality_apply P.eps (D.map f₀) t₁',
                  ← natTrans_naturality_apply P.eps (D.map f₀) t₂', ← hu₁, ← hu₂,
                  natTrans_naturality_apply P.eps incl u₁,
                  natTrans_naturality_apply P.eps incl u₂, heqT]
              · have hn₁ : n₁ = 0 := by omega
                have hn₂ : n₂ = 0 := by omega
                subst hn₁; subst hn₂
                let u₁ : P.sig.functor.obj PEmpty.{u + 1} := ⟨⟨0, σ₁⟩, Fin.elim0⟩
                let u₂ : P.sig.functor.obj PEmpty.{u + 1} := ⟨⟨0, σ₂⟩, Fin.elim0⟩
                have hu₁ : P.sig.functor.map (fromEmpty (D.obj j)) u₁ = t₁' :=
                  congrArg (PFunctor.Obj.mk (P := P.sig.toPFunctor) ⟨0, σ₁⟩)
                    (funext fun i ↦ Fin.elim0 i)
                have hu₂ : P.sig.functor.map (fromEmpty (D.obj j)) u₂ = t₂' :=
                  congrArg (PFunctor.Obj.mk (P := P.sig.toPFunctor) ⟨0, σ₂⟩)
                    (funext fun i ↦ Fin.elim0 i)
                by_cases hcne : Nonempty c.pt
                · obtain ⟨j', z', _⟩ :=
                    Types.jointly_surjective_of_isColimit hc (Classical.choice hcne)
                  let k := IsFiltered.max j j'
                  let f : j ⟶ k := IsFiltered.leftToMax j j'
                  let z₀ : D.obj k := D.map (IsFiltered.rightToMax j j') z'
                  let r : c.pt ⟶ D.obj k := ↾fun _ ↦ z₀
                  have hcomp_eq : fromEmpty (D.obj j) ≫ c.ι.app j ≫ r =
                      fromEmpty (D.obj j) ≫ D.map f :=
                    fromEmpty_eq _ _
                  have hy₁ : F.map (fromEmpty (D.obj j)) (P.eps.app PEmpty u₁) = y₁ := by
                    rw [← natTrans_naturality_apply P.eps (fromEmpty (D.obj j)) u₁, hu₁, ht₁]
                  have hy₂ : F.map (fromEmpty (D.obj j)) (P.eps.app PEmpty u₂) = y₂ := by
                    rw [← natTrans_naturality_apply P.eps (fromEmpty (D.obj j)) u₂, hu₂, ht₂]
                  refine ⟨k, f, ?_⟩
                  change F.map (D.map f) y₁ = F.map (D.map f) y₂
                  have h1 : F.map (D.map f) y₁ = F.map r (F.map (c.ι.app j) y₁) := by
                    rw [← hy₁, functor_map_comp_apply, functor_map_comp_apply,
                      functor_map_comp_apply, hcomp_eq]
                  have h2 : F.map (D.map f) y₂ = F.map r (F.map (c.ι.app j) y₂) := by
                    rw [← hy₂, functor_map_comp_apply, functor_map_comp_apply,
                      functor_map_comp_apply, hcomp_eq]
                  rw [h1, h2, hy]
                · have hEmpty : IsEmpty c.pt := not_nonempty_iff.mp hcne
                  have hEmptyJ : IsEmpty (D.obj j) := ⟨fun z ↦ hEmpty.elim (c.ι.app j z)⟩
                  let r : c.pt ⟶ D.obj j := ↾fun w ↦ hEmpty.elim w
                  have hret : c.ι.app j ≫ r = 𝟙 (D.obj j) := by
                    apply ConcreteCategory.ext_apply
                    intro z
                    exact hEmptyJ.elim z
                  refine ⟨j, 𝟙 j, ?_⟩
                  change F.map (D.map (𝟙 j)) y₁ = F.map (D.map (𝟙 j)) y₂
                  have h1 := congrArg (F.map r) hy
                  rw [functor_map_comp_apply, functor_map_comp_apply, hret, F.map_id,
                    ConcreteCategory.id_apply, ConcreteCategory.id_apply] at h1
                  rw [h1] } }

/-- Proposition 4.2(1) (`\label{P:pres}`, `main.tex:498–500`): a set endofunctor admits a
presentation if and only if it is finitary. -/
theorem hasPresentation_iff_finitary (F : Type u ⥤ Type u) :
    Nonempty (Presentation F) ↔ Nonempty (PreservesFilteredColimits F) :=
  ⟨fun ⟨P⟩ ↦ ⟨preservesFilteredColimits_of_presentation P⟩,
   fun ⟨_⟩ ↦ ⟨canonicalPresentation F⟩⟩

/-! ## Proposition 4.2(2): Contextual `ε`-equations and equivalence with `EpsVariety P` -/

/-- A contextual `ε`-equation for a presentation `P : Presentation F`: two flat `Σ`-terms
`lhs, rhs ∈ H_Σ (ULift (Fin n))` merged by `ε_{ULift (Fin n)}` (repaired Remark 4.3,
`main.tex:507–512`). Using arbitrary finite variable contexts `ULift (Fin n)` (including `n = 1`
for nullary terms) repairs the empty-context edge case `X = ∅` when `n = m = 0`. -/
structure EpsEquation {F : Type u ⥤ Type u} (P : Presentation F) where
  /-- Number of variables in the finite context `ULift (Fin arity)`. -/
  arity : ℕ
  /-- Left-hand flat `Σ`-term. -/
  lhs : P.sig.functor.obj (ULift.{u} (Fin arity))
  /-- Right-hand flat `Σ`-term. -/
  rhs : P.sig.functor.obj (ULift.{u} (Fin arity))
  /-- Validity in the presentation: `ε` merges `lhs` and `rhs`. -/
  sound : P.eps.app (ULift.{u} (Fin arity)) lhs = P.eps.app (ULift.{u} (Fin arity)) rhs

/-- Predicate asserting that an `H_Σ`-algebra `A` satisfies all contextual `ε`-equations of `P`. -/
@[expose]
def SatisfiesEpsEquations {F : Type u ⥤ Type u} (P : Presentation F)
    (A : Endofunctor.Algebra P.sig.functor) : Prop :=
  ∀ (e : EpsEquation P) (ρ : ULift.{u} (Fin e.arity) ⟶ A.a),
    A.str (P.sig.functor.map ρ e.lhs) = A.str (P.sig.functor.map ρ e.rhs)

/-- The variety of `Σ`-algebras satisfying all contextual `ε`-equations of `P`
(Proposition 4.2(2), `main.tex:499–512`). -/
abbrev EpsVariety {F : Type u ⥤ Type u} (P : Presentation F) : Type (u + 1) :=
  ObjectProperty.FullSubcategory (SatisfiesEpsEquations P)

/-- The canonical functor `Endofunctor.Algebra F ⥤ EpsVariety P` sending `(A, α)` to
`(A, α ∘ ε_A)` (`main.tex:511–512`). -/
abbrev algToVariety {F : Type u ⥤ Type u} (P : Presentation F) :
    Endofunctor.Algebra F ⥤ EpsVariety P where
  obj A :=
    ⟨{ a := A.a, str := P.eps.app A.a ≫ A.str }, fun e ρ ↦ by
      change A.str (P.eps.app A.a (P.sig.functor.map ρ e.lhs)) =
        A.str (P.eps.app A.a (P.sig.functor.map ρ e.rhs))
      rw [natTrans_naturality_apply P.eps ρ e.lhs, natTrans_naturality_apply P.eps ρ e.rhs,
        e.sound]⟩
  map {A B} φ :=
    ObjectProperty.homMk
      { f := φ.f
        h := by
          change P.sig.functor.map φ.f ≫ P.eps.app B.a ≫ B.str = (P.eps.app A.a ≫ A.str) ≫ φ.f
          rw [← Category.assoc, P.eps.naturality φ.f, Category.assoc, φ.h, Category.assoc] }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Key factorisation lemma: an `H_Σ`-algebra `B` satisfies all contextual `ε`-equations iff its
structure map `B.str` factors through `P.eps.app B.a`. -/
theorem satisfiesEpsEquations_iff_factors {F : Type u ⥤ Type u} (P : Presentation F)
    (B : Endofunctor.Algebra P.sig.functor) :
    SatisfiesEpsEquations P B ↔
      ∀ t₁ t₂ : P.sig.functor.obj B.a,
        P.eps.app B.a t₁ = P.eps.app B.a t₂ → B.str t₁ = B.str t₂ := by
  constructor
  · intro hB t₁ t₂ heq
    obtain ⟨⟨n₁, σ₁⟩, g₁⟩ := t₁
    obtain ⟨⟨n₂, σ₂⟩, g₂⟩ := t₂
    change Fin n₁ → B.a at g₁
    change Fin n₂ → B.a at g₂
    by_cases hBne : Nonempty B.a
    · classical
      let S : Finset B.a :=
        (Finset.univ.image g₁) ∪ (Finset.univ.image g₂) ∪ {Classical.choice hBne}
      have hSne : Nonempty (S : Set B.a) :=
        ⟨⟨Classical.choice hBne, Finset.mem_union_right _ (Finset.mem_singleton_self _)⟩⟩
      let eS : ULift.{u} (Fin S.card) ≃ (S : Set B.a) :=
        Equiv.ulift.trans ((Equiv.cast (congrArg Fin (Fintype.card_coe S).symm)).trans
          (Fintype.equivFin (S : Set B.a)).symm)
      let ρ : ULift.{u} (Fin S.card) ⟶ B.a := ↾fun i ↦ (eS i).1
      let r : B.a ⟶ ULift.{u} (Fin S.card) :=
        ↾fun b ↦ if hb : b ∈ S then eS.symm ⟨b, hb⟩ else eS.symm (Classical.choice hSne)
      have hret : ρ ≫ r = 𝟙 (ULift.{u} (Fin S.card)) := by
        apply ConcreteCategory.ext_apply
        intro i
        change (if hb : (eS i).1 ∈ S then eS.symm ⟨(eS i).1, hb⟩ else _) = i
        rw [dite_eq_left (Finset.mem_coe.mp (eS i).2)]
        exact eS.symm_apply_apply i
      let u₁ : P.sig.functor.obj (ULift.{u} (Fin S.card)) :=
        ⟨⟨n₁, σ₁⟩, fun i : Fin n₁ ↦ eS.symm ⟨g₁ i, Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))⟩⟩
      let u₂ : P.sig.functor.obj (ULift.{u} (Fin S.card)) :=
        ⟨⟨n₂, σ₂⟩, fun i : Fin n₂ ↦ eS.symm ⟨g₂ i, Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))⟩⟩
      have hu₁ : P.sig.functor.map ρ u₁ = ⟨⟨n₁, σ₁⟩, g₁⟩ := by
        refine congrArg (PFunctor.Obj.mk (P := P.sig.toPFunctor) ⟨n₁, σ₁⟩) (funext fun i ↦ ?_)
        change (eS (eS.symm ⟨g₁ i, _⟩)).1 = g₁ i
        rw [Equiv.apply_symm_apply]
      have hu₂ : P.sig.functor.map ρ u₂ = ⟨⟨n₂, σ₂⟩, g₂⟩ := by
        refine congrArg (PFunctor.Obj.mk (P := P.sig.toPFunctor) ⟨n₂, σ₂⟩) (funext fun i ↦ ?_)
        change (eS (eS.symm ⟨g₂ i, _⟩)).1 = g₂ i
        rw [Equiv.apply_symm_apply]
      have hsound : P.eps.app (ULift.{u} (Fin S.card)) u₁ =
          P.eps.app (ULift.{u} (Fin S.card)) u₂ := by
        have h3 : F.map ρ (P.eps.app _ u₁) = F.map ρ (P.eps.app _ u₂) := by
          rw [← natTrans_naturality_apply P.eps ρ u₁, ← natTrans_naturality_apply P.eps ρ u₂,
            hu₁, hu₂, heq]
        have h4 := congrArg (F.map r) h3
        rw [functor_map_comp_apply, functor_map_comp_apply, hret, F.map_id,
          ConcreteCategory.id_apply, ConcreteCategory.id_apply] at h4
        exact h4
      have hsat := hB ⟨S.card, u₁, u₂, hsound⟩ ρ
      rwa [hu₁, hu₂] at hsat
    · have hEmpty : IsEmpty B.a := not_nonempty_iff.mp hBne
      let ρ : ULift.{u} (Fin 0) ⟶ B.a := ↾fun i ↦ Fin.elim0 i.down
      let r : B.a ⟶ ULift.{u} (Fin 0) := ↾fun b ↦ hEmpty.elim b
      have hret : ρ ≫ r = 𝟙 (ULift.{u} (Fin 0)) := by
        apply ConcreteCategory.ext_apply
        intro i; exact Fin.elim0 i.down
      let u₁ : P.sig.functor.obj (ULift.{u} (Fin 0)) :=
        ⟨⟨n₁, σ₁⟩, fun i ↦ hEmpty.elim (g₁ i)⟩
      let u₂ : P.sig.functor.obj (ULift.{u} (Fin 0)) :=
        ⟨⟨n₂, σ₂⟩, fun i ↦ hEmpty.elim (g₂ i)⟩
      have hu₁ : P.sig.functor.map ρ u₁ = ⟨⟨n₁, σ₁⟩, g₁⟩ :=
        congrArg (PFunctor.Obj.mk (P := P.sig.toPFunctor) ⟨n₁, σ₁⟩)
          (funext fun i ↦ hEmpty.elim (g₁ i))
      have hu₂ : P.sig.functor.map ρ u₂ = ⟨⟨n₂, σ₂⟩, g₂⟩ :=
        congrArg (PFunctor.Obj.mk (P := P.sig.toPFunctor) ⟨n₂, σ₂⟩)
          (funext fun i ↦ hEmpty.elim (g₂ i))
      have hsound : P.eps.app (ULift.{u} (Fin 0)) u₁ = P.eps.app (ULift.{u} (Fin 0)) u₂ := by
        have h3 : F.map ρ (P.eps.app _ u₁) = F.map ρ (P.eps.app _ u₂) := by
          rw [← natTrans_naturality_apply P.eps ρ u₁, ← natTrans_naturality_apply P.eps ρ u₂,
            hu₁, hu₂, heq]
        have h4 := congrArg (F.map r) h3
        rw [functor_map_comp_apply, functor_map_comp_apply, hret, F.map_id,
          ConcreteCategory.id_apply, ConcreteCategory.id_apply] at h4
        exact h4
      have hsat := hB ⟨0, u₁, u₂, hsound⟩ ρ
      rwa [hu₁, hu₂] at hsat
  · intro hfac e ρ
    apply hfac
    rw [natTrans_naturality_apply P.eps ρ e.lhs, natTrans_naturality_apply P.eps ρ e.rhs, e.sound]

/-- Construct the `F`-algebra structure on an algebra `B` in `EpsVariety P`. -/
noncomputable abbrev varietyToAlgObj {F : Type u ⥤ Type u} (P : Presentation F)
    (B : EpsVariety P) : Endofunctor.Algebra F where
  a := B.obj.a
  str := ↾fun x ↦ B.obj.str (P.surj B.obj.a x).choose

theorem varietyToAlgObj_str {F : Type u ⥤ Type u} (P : Presentation F) (B : EpsVariety P) :
    P.eps.app B.obj.a ≫ (varietyToAlgObj P B).str = B.obj.str := by
  apply ConcreteCategory.ext_apply
  intro t
  change B.obj.str (P.surj B.obj.a (P.eps.app B.obj.a t)).choose = B.obj.str t
  exact (satisfiesEpsEquations_iff_factors P B.obj).mp B.property _ _
    (P.surj B.obj.a (P.eps.app B.obj.a t)).choose_spec

/-- Inverse functor `EpsVariety P ⥤ Endofunctor.Algebra F` (Proposition 4.2(2)). -/
noncomputable abbrev varietyToAlg {F : Type u ⥤ Type u} (P : Presentation F) :
    EpsVariety P ⥤ Endofunctor.Algebra F where
  obj := varietyToAlgObj P
  map {B₁ B₂} φ :=
    { f := φ.hom.f
      h := by
        apply ConcreteCategory.ext_apply
        intro x
        obtain ⟨t, rfl⟩ := P.surj B₁.obj.a x
        have h1 := ConcreteCategory.congr_hom (varietyToAlgObj_str P B₁) t
        have h2 := ConcreteCategory.congr_hom (varietyToAlgObj_str P B₂)
          (P.sig.functor.map φ.hom.f t)
        have hnat := natTrans_naturality_apply P.eps φ.hom.f t
        have hhom := ConcreteCategory.congr_hom φ.hom.h t
        simp only [ConcreteCategory.comp_apply] at h1 h2 hhom
        change (varietyToAlgObj P B₂).str (F.map φ.hom.f (P.eps.app B₁.obj.a t)) =
          φ.hom.f ((varietyToAlgObj P B₁).str (P.eps.app B₁.obj.a t))
        rw [← hnat]
        exact h2.trans (hhom.trans (congrArg φ.hom.f h1.symm)) }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Proposition 4.2(2) (`\label{P:pres}`, `main.tex:498–512`): the category of `F`-algebras is
equivalent to the variety `EpsVariety P` of `Σ`-algebras satisfying all contextual `ε`-equations. -/
noncomputable def algEquivEpsVariety {F : Type u ⥤ Type u} (P : Presentation F) :
    Endofunctor.Algebra F ≌ EpsVariety P where
  functor := algToVariety P
  inverse := varietyToAlg P
  unitIso := NatIso.ofComponents
    (fun A ↦
      { hom :=
          { f := 𝟙 A.a
            h := by
              change F.map (𝟙 A.a) ≫ (varietyToAlgObj P ((algToVariety P).obj A)).str =
                A.str ≫ 𝟙 A.a
              rw [F.map_id, Category.id_comp, Category.comp_id]
              apply ConcreteCategory.ext_apply
              intro x
              obtain ⟨t, rfl⟩ := P.surj A.a x
              simpa only [ConcreteCategory.comp_apply] using
                (ConcreteCategory.congr_hom
                  (varietyToAlgObj_str P ((algToVariety P).obj A)) t) }
        inv :=
          { f := 𝟙 A.a
            h := by
              change F.map (𝟙 A.a) ≫ A.str =
                (varietyToAlgObj P ((algToVariety P).obj A)).str ≫ 𝟙 A.a
              rw [F.map_id, Category.id_comp, Category.comp_id]
              apply ConcreteCategory.ext_apply
              intro x
              obtain ⟨t, rfl⟩ := P.surj A.a x
              simpa only [ConcreteCategory.comp_apply] using
                (ConcreteCategory.congr_hom
                  (varietyToAlgObj_str P ((algToVariety P).obj A)) t).symm } })
    (fun _ ↦ by ext; rfl)
  counitIso := NatIso.ofComponents
    (fun B ↦
      { hom := ObjectProperty.homMk
          { f := 𝟙 B.obj.a
            h := by
              change P.sig.functor.map (𝟙 B.obj.a) ≫ B.obj.str =
                (P.eps.app B.obj.a ≫ (varietyToAlgObj P B).str) ≫ 𝟙 B.obj.a
              rw [P.sig.functor.map_id, Category.id_comp, Category.comp_id]
              exact (varietyToAlgObj_str P B).symm }
        inv := ObjectProperty.homMk
          { f := 𝟙 B.obj.a
            h := by
              change P.sig.functor.map (𝟙 B.obj.a) ≫
                  (P.eps.app B.obj.a ≫ (varietyToAlgObj P B).str) =
                B.obj.str ≫ 𝟙 B.obj.a
              rw [P.sig.functor.map_id, Category.id_comp, Category.comp_id]
              exact varietyToAlgObj_str P B } })
    (fun _ ↦ by
      apply ObjectProperty.hom_ext
      ext
      rfl)

/-! ## Case-1 Counterexample to the literal nullary variable context (`main.tex:511`) -/

/-- Literal `ε`-equations of Remark 4.3 (`main.tex:511`), where the variable context is strictly
`X = Fin n ⊕ Fin m` (the variables occurring in `σ(x₁,…,xₙ)` and `τ(y₁,…,yₘ)`). When `n = m = 0`,
`X` is empty, missing identities that hold on all nonempty sets but fail on `∅`. -/
structure LiteralEpsEquation {F : Type ⥤ Type} (P : Presentation F) where
  /-- Arity `n` of the left-hand symbol. -/
  n : ℕ
  /-- Left-hand operation symbol `σ ∈ Σ_n`. -/
  σ : P.sig.ops n
  /-- Arity `m` of the right-hand symbol. -/
  m : ℕ
  /-- Right-hand operation symbol `τ ∈ Σ_m`. -/
  τ : P.sig.ops m
  /-- Merging in the literal variable set `X = Fin n ⊕ Fin m`. -/
  sound :
    P.eps.app (Fin n ⊕ Fin m) ⟨⟨n, σ⟩, Sum.inl⟩ =
      P.eps.app (Fin n ⊕ Fin m) ⟨⟨m, τ⟩, Sum.inr⟩

/-- Satisfaction of all literal `ε`-equations of Remark 4.3 (`main.tex:511`). -/
@[expose]
def SatisfiesLiteralEpsEquations {F : Type ⥤ Type} (P : Presentation F)
    (A : Endofunctor.Algebra P.sig.functor) : Prop :=
  ∀ (e : LiteralEpsEquation P) (ρ : (Fin e.n ⊕ Fin e.m) ⟶ A.a),
    A.str (P.sig.functor.map ρ ⟨⟨e.n, e.σ⟩, Sum.inl⟩) =
      A.str (P.sig.functor.map ρ ⟨⟨e.m, e.τ⟩, Sum.inr⟩)

/-- Counterexample functor `F(∅) ≃ Bool` and `F(X) ≃ PUnit` for nonempty `X`, realized cleanly
without casts as `Quot (fun _ _ : Bool ↦ Nonempty X)`. -/
private def nullaryCounterexampleFunctor : Type ⥤ Type where
  obj X := Quot (fun (_ _ : Bool) ↦ Nonempty X)
  map f := ↾Quot.lift (Quot.mk _) (fun _ _ ⟨x⟩ ↦ Quot.sound ⟨f x⟩)
  map_id _ := by
    apply ConcreteCategory.ext_apply
    exact Quot.ind fun _ ↦ rfl
  map_comp _ _ := by
    apply ConcreteCategory.ext_apply
    exact Quot.ind fun _ ↦ rfl

/-- The two-constant signature `Σ_0 = Bool`, `Σ_{n+1} = Empty`. -/
private abbrev twoConstSig : Signature.{0} where
  ops
    | 0 => Bool
    | _ + 1 => Empty

/-- Presentation `H_Σ ↠ nullaryCounterexampleFunctor` with `Σ_0 = Bool`, `Σ_{≥1} = ∅`. -/
private noncomputable def nullaryCounterexamplePresentation :
    Presentation nullaryCounterexampleFunctor where
  sig := twoConstSig
  eps :=
    { app := fun X ↦ ↾fun t ↦
        match t with
        | ⟨⟨0, b⟩, _⟩ => Quot.mk (fun _ _ ↦ Nonempty X) b
        | ⟨⟨_ + 1, e⟩, _⟩ => Empty.elim e
      naturality := fun {_ _} _ ↦ by
        apply ConcreteCategory.ext_apply
        intro ⟨⟨n, σ⟩, _⟩
        cases n with
        | zero => rfl
        | succ _ => exact Empty.elim σ }
  surj := fun _ y ↦ by
    obtain ⟨b, rfl⟩ := Quot.exists_rep y
    exact ⟨⟨⟨0, b⟩, Fin.elim0⟩, rfl⟩

/-- Case-1 Counterexample to the literal empty variable context `X = {x₁,…,yₘ}` of Remark 4.3
(`main.tex:511`): for the finitary functor `F(∅) ≃ Bool`, `F(X) ≃ PUnit` (`X ≠ ∅`) presented by
`Σ_0 = Bool`, `Σ_{≥1} = ∅`, every `F`-algebra has at most one constant interpretation (so every
`F`-algebra `A` satisfies `α(ε_A(false)) = α(ε_A(true))` whenever `A` is nonempty), whereas the
two-element `Σ`-algebra `Bool` satisfies all literal `ε`-equations yet fails contextual
`ε`-equations (hence is not in the essential image of `algToVariety`). -/
theorem literalEpsEquations_not_equiv :
    ∃ (F : Type ⥤ Type) (P : Presentation F) (B : Endofunctor.Algebra P.sig.functor),
      PreservesFilteredColimits F ∧
      SatisfiesLiteralEpsEquations P B ∧
      ¬ SatisfiesEpsEquations P B := by
  let F := nullaryCounterexampleFunctor
  let P := nullaryCounterexamplePresentation
  let B : Endofunctor.Algebra P.sig.functor :=
    { a := Bool
      str := ↾fun t ↦
        match t with
        | ⟨⟨0, b⟩, _⟩ => b
        | ⟨⟨_ + 1, e⟩, _⟩ => Empty.elim e }
  refine ⟨F, P, B, preservesFilteredColimits_of_presentation P, ?_, ?_⟩
  · intro e ρ
    rcases e with ⟨n, σ, m, τ, hsound⟩
    cases n with
    | succ _ => exact Empty.elim σ
    | zero =>
      cases m with
      | succ _ => exact Empty.elim τ
      | zero =>
        have hEmpty : ¬ Nonempty (Fin 0 ⊕ Fin 0) := by
          rintro (⟨i⟩ | ⟨i⟩) <;> exact Fin.elim0 i
        have hEq : σ = τ :=
          congrArg (Quot.lift id (fun _ _ h ↦ absurd h hEmpty)) hsound
        subst hEq
        rfl
  · intro hSat
    have hsound : P.eps.app (ULift.{0} (Fin 1)) ⟨⟨0, false⟩, Fin.elim0⟩ =
        P.eps.app (ULift.{0} (Fin 1)) ⟨⟨0, true⟩, Fin.elim0⟩ :=
      Quot.sound ⟨ULift.up 0⟩
    have hfalse_eq_true := hSat ⟨1, ⟨⟨0, false⟩, Fin.elim0⟩, ⟨⟨0, true⟩, Fin.elim0⟩, hsound⟩
      (↾fun _ ↦ false)
    exact Bool.false_ne_true hfalse_eq_true

/-! ## Corollary 4.3: Initial algebra as quotient `μ F ≅ μ H_Σ / ~` -/

/-- The congruence `~` on finite `Σ`-trees `PFunctor.W P.sig.toPFunctor` generated by all
contextual `ε`-equations of a presentation `P` (Corollary 4.3,
`main.tex:513–515`). -/
inductive EpsCong {F : Type u ⥤ Type u} (P : Presentation F) :
    PFunctor.W P.sig.toPFunctor → PFunctor.W P.sig.toPFunctor → Prop
  | refl (t) : EpsCong P t t
  | symm {t₁ t₂} : EpsCong P t₁ t₂ → EpsCong P t₂ t₁
  | trans {t₁ t₂ t₃} : EpsCong P t₁ t₂ → EpsCong P t₂ t₃ → EpsCong P t₁ t₃
  | congr (a : P.sig.toPFunctor.A) {f g : P.sig.toPFunctor.B a → PFunctor.W P.sig.toPFunctor} :
      (∀ i, EpsCong P (f i) (g i)) → EpsCong P (WType.mk a f) (WType.mk a g)
  | eq (e : EpsEquation P) (ρ : ULift.{u} (Fin e.arity) → PFunctor.W P.sig.toPFunctor) :
      EpsCong P
        (WType.mk e.lhs.1 (fun i ↦ ρ (e.lhs.2 i)))
        (WType.mk e.rhs.1 (fun i ↦ ρ (e.rhs.2 i)))

private lemma eqvGen_epsCong {F : Type u ⥤ Type u} {P : Presentation F}
    {s s' : PFunctor.W P.sig.toPFunctor} (h : Relation.EqvGen (EpsCong P) s s') :
    EpsCong P s s' := by
  induction h with
  | rel _ _ hrel => exact hrel
  | refl _ => exact EpsCong.refl _
  | symm _ _ _ ih => exact EpsCong.symm ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact EpsCong.trans ih₁ ih₂

/-- The canonical `H_Σ`-algebra homomorphism `W_Σ → μ F` induced by `P.eps`. -/
noncomputable def polyToInitAlg {F : Type u ⥤ Type u} (P : Presentation F) :
    PFunctor.W P.sig.toPFunctor ⟶ initialOmegaColimit F :=
  (polyInitIso P.sig).inv ≫ natTransInitOmega P.eps

theorem polyToInitAlg_eq {F : Type u ⥤ Type u} (P : Presentation F) :
    polyToInitAlg P = (polyInitIso P.sig).inv ≫ natTransInitOmega P.eps := by
  rfl

theorem polyToInitAlg_isAlgHom {F : Type u ⥤ Type u} [PreservesFilteredColimits F]
    (P : Presentation F) :
    P.sig.initAlg.str ≫ polyToInitAlg P =
      P.sig.functor.map (polyToInitAlg P) ≫ P.eps.app (initialOmegaColimit F) ≫
        initialOmegaStr F := by
  have := P.sig.preservesFilteredColimits
  let strW : P.sig.functor.obj P.sig.toPFunctor.W ⟶ P.sig.toPFunctor.W := P.sig.initAlg.str
  have h1 : strW ≫ (polyInitIso P.sig).inv =
      P.sig.functor.map (polyInitIso P.sig).inv ≫ initialOmegaStr P.sig.functor :=
    polyInitIso_inv_isAlgHom P.sig
  have h2 : initialOmegaStr P.sig.functor ≫ natTransInitOmega P.eps =
      P.sig.functor.map (natTransInitOmega P.eps) ≫ P.eps.app (initialOmegaColimit F) ≫
        initialOmegaStr F :=
    natTransInitOmega_isAlgHom P.eps
  change strW ≫ ((polyInitIso P.sig).inv ≫ natTransInitOmega P.eps) =
    (P.sig.functor.map ((polyInitIso P.sig).inv ≫ natTransInitOmega P.eps) ≫
      P.eps.app (initialOmegaColimit F)) ≫ initialOmegaStr F
  rw [← Category.assoc, h1, Category.assoc, h2, P.sig.functor.map_comp, Category.assoc]
  rfl

/-- The quotient `H_Σ`-algebra `μ H_Σ / ~` modulo `EpsCong P`. -/
noncomputable abbrev initQuotSigAlg {F : Type u ⥤ Type u} (P : Presentation F) :
    Endofunctor.Algebra P.sig.functor where
  a := Quot (EpsCong P)
  str := ↾fun ⟨a, g⟩ ↦
    Quot.mk (EpsCong P) (PFunctor.W.mk ⟨a, fun i ↦ (Quot.exists_rep (g i)).choose⟩)

theorem initQuotSigAlg_str_mk {F : Type u ⥤ Type u} (P : Presentation F)
    (a : P.sig.toPFunctor.A) (f : P.sig.toPFunctor.B a → PFunctor.W P.sig.toPFunctor) :
    (initQuotSigAlg P).str ⟨a, fun i ↦ Quot.mk (EpsCong P) (f i)⟩ =
      Quot.mk (EpsCong P) (WType.mk a f) := by
  apply Quot.sound
  apply EpsCong.congr
  intro i
  exact eqvGen_epsCong (Quot.eq.mp (Quot.exists_rep (Quot.mk (EpsCong P) (f i))).choose_spec)

theorem initQuotSigAlg_satisfies {F : Type u ⥤ Type u} (P : Presentation F) :
    SatisfiesEpsEquations P (initQuotSigAlg P) := by
  intro e ρ
  let ρ' : ULift.{u} (Fin e.arity) → PFunctor.W P.sig.toPFunctor :=
    fun i ↦ (Quot.exists_rep (ρ i)).choose
  have hρ : ∀ i, Quot.mk (EpsCong P) (ρ' i) = ρ i :=
    fun i ↦ (Quot.exists_rep (ρ i)).choose_spec
  have hL : (initQuotSigAlg P).str (P.sig.functor.map ρ e.lhs) =
      Quot.mk (EpsCong P) (WType.mk e.lhs.1 (fun i ↦ ρ' (e.lhs.2 i))) := by
    have : P.sig.functor.map ρ e.lhs = ⟨e.lhs.1, fun i ↦ Quot.mk (EpsCong P) (ρ' (e.lhs.2 i))⟩ :=
      congrArg (PFunctor.Obj.mk (P := P.sig.toPFunctor) e.lhs.1)
        (funext fun i ↦ (hρ (e.lhs.2 i)).symm)
    rw [this]
    exact initQuotSigAlg_str_mk P e.lhs.1 (fun i ↦ ρ' (e.lhs.2 i))
  have hR : (initQuotSigAlg P).str (P.sig.functor.map ρ e.rhs) =
      Quot.mk (EpsCong P) (WType.mk e.rhs.1 (fun i ↦ ρ' (e.rhs.2 i))) := by
    have : P.sig.functor.map ρ e.rhs = ⟨e.rhs.1, fun i ↦ Quot.mk (EpsCong P) (ρ' (e.rhs.2 i))⟩ :=
      congrArg (PFunctor.Obj.mk (P := P.sig.toPFunctor) e.rhs.1)
        (funext fun i ↦ (hρ (e.rhs.2 i)).symm)
    rw [this]
    exact initQuotSigAlg_str_mk P e.rhs.1 (fun i ↦ ρ' (e.rhs.2 i))
  rw [hL, hR]
  exact Quot.sound (EpsCong.eq e ρ')

/-- The quotient `F`-algebra `μ H_Σ / ~` obtained via `algEquivEpsVariety` (Corollary 4.3). -/
noncomputable abbrev initQuotAlg {F : Type u ⥤ Type u} (P : Presentation F) :
    Endofunctor.Algebra F :=
  (varietyToAlg P).obj ⟨initQuotSigAlg P, initQuotSigAlg_satisfies P⟩

/-- Corollary 4.3 (`\label{C:pres}`, `main.tex:513–515`): two finite `Σ`-trees are `EpsCong P`
congruent if and only if they have the same image under `polyToInitAlg P : μ H_Σ → μ F`. -/
theorem epsCong_iff_polyToInitAlg_eq {F : Type u ⥤ Type u} (P : Presentation F)
    (s s' : PFunctor.W P.sig.toPFunctor) :
    EpsCong P s s' ↔ polyToInitAlg P s = polyToInitAlg P s' := by
  have := preservesFilteredColimits_of_presentation P
  constructor
  · intro h
    induction h with
    | refl _ => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    | @congr a f g _ ih =>
      have hL := ConcreteCategory.congr_hom (polyToInitAlg_isAlgHom P) ⟨a, f⟩
      have hR := ConcreteCategory.congr_hom (polyToInitAlg_isAlgHom P) ⟨a, g⟩
      change (P.sig.initAlg.str ≫ polyToInitAlg P) ⟨a, f⟩ =
        (P.sig.initAlg.str ≫ polyToInitAlg P) ⟨a, g⟩
      rw [hL, hR]
      apply congrArg (P.eps.app (initialOmegaColimit F) ≫ initialOmegaStr F)
      exact congrArg (PFunctor.Obj.mk (P := P.sig.toPFunctor) a) (funext ih)
    | eq e ρ =>
      let B : Endofunctor.Algebra P.sig.functor :=
        ((algToVariety P).obj (initialOmegaAlg F)).obj
      have hB : SatisfiesEpsEquations P B := ((algToVariety P).obj (initialOmegaAlg F)).property
      have hL := ConcreteCategory.congr_hom (polyToInitAlg_isAlgHom P)
        ⟨e.lhs.1, fun i ↦ ρ (e.lhs.2 i)⟩
      have hR := ConcreteCategory.congr_hom (polyToInitAlg_isAlgHom P)
        ⟨e.rhs.1, fun i ↦ ρ (e.rhs.2 i)⟩
      change (P.sig.initAlg.str ≫ polyToInitAlg P) ⟨e.lhs.1, fun i ↦ ρ (e.lhs.2 i)⟩ =
        (P.sig.initAlg.str ≫ polyToInitAlg P) ⟨e.rhs.1, fun i ↦ ρ (e.rhs.2 i)⟩
      rw [hL, hR]
      exact hB e (↾fun i ↦ polyToInitAlg P (ρ i))
  · intro heq
    let uF : initialOmegaAlg F ⟶ initQuotAlg P :=
      (isInitial_initialOmegaAlg F).to (initQuotAlg P)
    let uFf : initialOmegaColimit F ⟶ Quot (EpsCong P) := uF.f
    let qHom : P.sig.initAlg ⟶ initQuotSigAlg P :=
      { f := ↾Quot.mk (EpsCong P)
        h := by
          apply ConcreteCategory.ext_apply
          intro ⟨a, f⟩
          exact initQuotSigAlg_str_mk P a f }
    let compHom : P.sig.initAlg ⟶ initQuotSigAlg P :=
      { f := polyToInitAlg P ≫ uFf
        h := by
          have h1 := polyToInitAlg_isAlgHom P
          have h2 : P.eps.app (Quot (EpsCong P)) ≫ (initQuotAlg P).str = (initQuotSigAlg P).str :=
            varietyToAlgObj_str P ⟨initQuotSigAlg P, initQuotSigAlg_satisfies P⟩
          have hu : F.map uFf ≫ (initQuotAlg P).str = initialOmegaStr F ≫ uFf := uF.h
          apply ConcreteCategory.ext_apply
          intro x
          have h1x := ConcreteCategory.congr_hom h1 x
          have h2x := ConcreteCategory.congr_hom h2 (P.sig.functor.map (polyToInitAlg P ≫ uFf) x)
          have hux := ConcreteCategory.congr_hom hu
            (P.eps.app (initialOmegaColimit F) (P.sig.functor.map (polyToInitAlg P) x))
          have hnat := natTrans_naturality_apply P.eps uFf (P.sig.functor.map (polyToInitAlg P) x)
          have hmap := functor_map_comp_apply (F := P.sig.functor) (polyToInitAlg P) uFf x
          exact h2x.symm.trans
            ((congrArg (initQuotAlg P).str
              ((congrArg (P.eps.app (Quot (EpsCong P))) hmap.symm).trans hnat)).trans
              (hux.trans (congrArg uFf h1x.symm))) }
    have huniq : compHom = qHom := P.sig.isInitialInitAlg.hom_ext compHom qHom
    have hq : Quot.mk (EpsCong P) s = Quot.mk (EpsCong P) s' := by
      have hs := ConcreteCategory.congr_hom (congrArg Endofunctor.Algebra.Hom.f huniq) s
      have hs' := ConcreteCategory.congr_hom (congrArg Endofunctor.Algebra.Hom.f huniq) s'
      exact hs.symm.trans ((congrArg uFf heq).trans hs')
    exact eqvGen_epsCong (Quot.eq.mp hq)

/-- Corollary 4.3 (`\label{C:pres}`, `main.tex:513–515`): the quotient `F`-algebra `μ H_Σ / ~`
is initial, hence isomorphic to `μ F`. -/
noncomputable def isInitial_initQuotAlg {F : Type u ⥤ Type u} (P : Presentation F) :
    IsInitial (initQuotAlg P) := by
  have := preservesFilteredColimits_of_presentation P
  let descFn : Quot (EpsCong P) ⟶ initialOmegaColimit F :=
    ↾Quot.lift (polyToInitAlg P) (fun _ _ h ↦ (epsCong_iff_polyToInitAlg_eq P _ _).mp h)
  let qToInit : initQuotAlg P ⟶ initialOmegaAlg F :=
    { f := descFn
      h := by
        apply ConcreteCategory.ext_apply
        intro x
        obtain ⟨t, rfl⟩ := P.surj (Quot (EpsCong P)) x
        obtain ⟨a, g⟩ := t
        let t' : P.sig.functor.obj (Quot (EpsCong P)) := ⟨a, g⟩
        have hstr := ConcreteCategory.congr_hom
          (varietyToAlgObj_str P ⟨initQuotSigAlg P, initQuotSigAlg_satisfies P⟩) t'
        let rep : P.sig.toPFunctor.B a → PFunctor.W P.sig.toPFunctor :=
          fun i ↦ (Quot.exists_rep (g i)).choose
        have hrep : ∀ i, Quot.mk (EpsCong P) (rep i) = g i :=
          fun i ↦ (Quot.exists_rep (g i)).choose_spec
        have hL : initialOmegaStr F (F.map descFn (P.eps.app (Quot (EpsCong P)) t')) =
            (P.sig.functor.map (polyToInitAlg P) ≫ P.eps.app (initialOmegaColimit F) ≫
              initialOmegaStr F) ⟨a, rep⟩ := by
          rw [← natTrans_naturality_apply P.eps descFn t']
          apply congrArg (P.eps.app (initialOmegaColimit F) ≫ initialOmegaStr F)
          exact congrArg (PFunctor.Obj.mk (P := P.sig.toPFunctor) a) (funext fun i ↦ by
            change descFn (g i) = polyToInitAlg P (rep i)
            rw [← hrep i]; rfl)
        have hR : descFn ((initQuotAlg P).str (P.eps.app (Quot (EpsCong P)) t')) =
            (P.sig.initAlg.str ≫ polyToInitAlg P) ⟨a, rep⟩ := by
          change descFn ((P.eps.app (Quot (EpsCong P)) ≫ (initQuotAlg P).str) t') = _
          rw [hstr]
          rfl
        change initialOmegaStr F (F.map descFn (P.eps.app (Quot (EpsCong P)) t')) =
          descFn ((initQuotAlg P).str (P.eps.app (Quot (EpsCong P)) t'))
        rw [hL, hR]
        exact (ConcreteCategory.congr_hom (polyToInitAlg_isAlgHom P) ⟨a, rep⟩).symm }
  let initToQ : initialOmegaAlg F ⟶ initQuotAlg P :=
    (isInitial_initialOmegaAlg F).to (initQuotAlg P)
  let initToQf : initialOmegaColimit F ⟶ Quot (EpsCong P) := initToQ.f
  have hcomp1 : initToQ ≫ qToInit = 𝟙 (initialOmegaAlg F) :=
    (isInitial_initialOmegaAlg F).hom_ext _ _
  have hcomp2 : qToInit ≫ initToQ = 𝟙 (initQuotAlg P) := by
    ext q
    obtain ⟨t, rfl⟩ := Quot.exists_rep q
    let qHom : P.sig.initAlg ⟶ initQuotSigAlg P :=
      { f := ↾Quot.mk (EpsCong P)
        h := by
          apply ConcreteCategory.ext_apply
          intro ⟨a, f⟩
          exact initQuotSigAlg_str_mk P a f }
    let compHom : P.sig.initAlg ⟶ initQuotSigAlg P :=
      { f := polyToInitAlg P ≫ initToQf
        h := by
          have h1 := polyToInitAlg_isAlgHom P
          have h2 : P.eps.app (Quot (EpsCong P)) ≫ (initQuotAlg P).str = (initQuotSigAlg P).str :=
            varietyToAlgObj_str P ⟨initQuotSigAlg P, initQuotSigAlg_satisfies P⟩
          have hu : F.map initToQf ≫ (initQuotAlg P).str = initialOmegaStr F ≫ initToQf := initToQ.h
          apply ConcreteCategory.ext_apply
          intro x
          have h1x := ConcreteCategory.congr_hom h1 x
          have h2x := ConcreteCategory.congr_hom h2
            (P.sig.functor.map (polyToInitAlg P ≫ initToQf) x)
          have hux := ConcreteCategory.congr_hom hu
            (P.eps.app (initialOmegaColimit F) (P.sig.functor.map (polyToInitAlg P) x))
          have hnat := natTrans_naturality_apply P.eps initToQf
            (P.sig.functor.map (polyToInitAlg P) x)
          have hmap := functor_map_comp_apply (F := P.sig.functor) (polyToInitAlg P) initToQf x
          exact h2x.symm.trans
            ((congrArg (initQuotAlg P).str
              ((congrArg (P.eps.app (Quot (EpsCong P))) hmap.symm).trans hnat)).trans
              (hux.trans (congrArg initToQf h1x.symm))) }
    exact ConcreteCategory.congr_hom
      (congrArg Endofunctor.Algebra.Hom.f (P.sig.isInitialInitAlg.hom_ext compHom qHom)) t
  exact IsInitial.ofIso (isInitial_initialOmegaAlg F)
    { hom := initToQ, inv := qToInit, hom_inv_id := hcomp1, inv_hom_id := hcomp2 }

/-- Corollary 4.3 (`\label{C:pres}`, `main.tex:513–515`): isomorphism of `F`-algebras
`μ H_Σ / ~ ≅ μ F`. -/
noncomputable def initAlgQuotIso {F : Type u ⥤ Type u} [PreservesFilteredColimits F]
    (P : Presentation F) : initQuotAlg P ≅ initialOmegaAlg F :=
  (isInitial_initQuotAlg P).uniqueUpToIso (isInitial_initialOmegaAlg F)

/-! ## Lemma 4.7: `k̂ : ν H_Σ ↠ ν F` is a split epimorphism -/

private noncomputable def splitSection {F : Type u ⥤ Type u} (P : Presentation F) :
    F.obj (terminalCoalgCarrier F) ⟶ P.sig.functor.obj (terminalCoalgCarrier F) :=
  ↾fun x ↦ (P.surj (terminalCoalgCarrier F) x).choose

private lemma splitSection_comp_eps {F : Type u ⥤ Type u} (P : Presentation F) :
    splitSection P ≫ P.eps.app (terminalCoalgCarrier F) = 𝟙 (F.obj (terminalCoalgCarrier F)) := by
  apply ConcreteCategory.ext_apply
  intro x
  exact (P.surj (terminalCoalgCarrier F) x).choose_spec

/-- The coalgebra-homomorphism section `k* : ν F ⟶ ν H_Σ` splitting `k̂`
(Lemma 4.7, `main.tex:562–574`). -/
noncomputable def kStar {F : Type u ⥤ Type u} [PreservesFilteredColimits F]
    (P : Presentation F) :
    terminalCoalgCarrier F ⟶ terminalCoalgCarrier P.sig.functor :=
  have := P.sig.preservesFilteredColimits
  ((isTerminal_terminalCoalg P.sig.functor).from
    { V := terminalCoalgCarrier F, str := terminalCoalgStr F ≫ splitSection P }).f

/-- Lemma 4.7 (`\label{L:split}`, `main.tex:562–574`): `k̂ ∘ k* = id_{ν F}`, so
`k̂ : ν H_Σ ⟶ ν F` is a split epimorphism. -/
theorem kStar_comp_kHat {F : Type u ⥤ Type u} [PreservesFilteredColimits F]
    (P : Presentation F) :
    kStar P ≫ kHat P.eps = 𝟙 (terminalCoalgCarrier F) := by
  have := P.sig.preservesFilteredColimits
  have hkStar : kStar P ≫ terminalCoalgStr P.sig.functor =
      terminalCoalgStr F ≫ splitSection P ≫ P.sig.functor.map (kStar P) := by
    have h := ((isTerminal_terminalCoalg P.sig.functor).from
      { V := terminalCoalgCarrier F, str := terminalCoalgStr F ≫ splitSection P }).h
    exact h.symm.trans (Category.assoc _ _ _)
  let endo : terminalCoalg F ⟶ terminalCoalg F :=
    { f := kStar P ≫ kHat P.eps
      h := by
        change terminalCoalgStr F ≫ F.map (kStar P ≫ kHat P.eps) =
          (kStar P ≫ kHat P.eps) ≫ terminalCoalgStr F
        symm
        calc (kStar P ≫ kHat P.eps) ≫ terminalCoalgStr F
            = kStar P ≫ kHat P.eps ≫ terminalCoalgStr F := Category.assoc _ _ _
          _ = kStar P ≫ terminalCoalgStr P.sig.functor ≫
                P.eps.app (terminalCoalgCarrier P.sig.functor) ≫ F.map (kHat P.eps) := by
              rw [kHat_isCoalgHom]
          _ = (kStar P ≫ terminalCoalgStr P.sig.functor) ≫
                P.eps.app (terminalCoalgCarrier P.sig.functor) ≫ F.map (kHat P.eps) := by
              simp only [Category.assoc]
          _ = terminalCoalgStr F ≫ splitSection P ≫
                (P.sig.functor.map (kStar P) ≫ P.eps.app (terminalCoalgCarrier P.sig.functor)) ≫
                F.map (kHat P.eps) := by
              rw [hkStar]; simp only [Category.assoc]
          _ = terminalCoalgStr F ≫ (splitSection P ≫ P.eps.app (terminalCoalgCarrier F)) ≫
                F.map (kStar P) ≫ F.map (kHat P.eps) := by
              rw [P.eps.naturality (kStar P)]; simp only [Category.assoc]
          _ = terminalCoalgStr F ≫ F.map (kStar P ≫ kHat P.eps) := by
              rw [splitSection_comp_eps P, Category.id_comp, F.map_comp] }
  exact congrArg Endofunctor.Coalgebra.Hom.f
    ((isTerminal_terminalCoalg F).hom_ext endo (𝟙 (terminalCoalg F)))

theorem kHat_surjective {F : Type u ⥤ Type u} [PreservesFilteredColimits F]
    (P : Presentation F) : Function.Surjective (kHat P.eps) :=
  fun y ↦ ⟨kStar P y, ConcreteCategory.congr_hom (kStar_comp_kHat P) y⟩

/-! ## Proposition 4.11: `r_n ∘ ε̂_ω = ε̂_ω ∘ r'_n` -/

/-- Proposition 4.11(1) (`main.tex:616–622`): `F^n u ∘ ε̃_n = ε̂_n ∘ H^n u`. -/
theorem natTransInitStep_comp_iterMap_u {H F : Type u ⥤ Type u} (ε : H ⟶ F) :
    ∀ n : ℕ,
      natTransInitStep ε n ≫ iterMap F n (fromEmpty PUnit) =
        iterMap H n (fromEmpty PUnit) ≫ natTransTermStep ε n
  | 0 => fromEmpty_eq _ _
  | n + 1 => by
    change (ε.app (iterObj H n PEmpty) ≫ F.map (natTransInitStep ε n)) ≫
        F.map (iterMap F n (fromEmpty PUnit)) =
      H.map (iterMap H n (fromEmpty PUnit)) ≫
        ε.app (iterObj H n PUnit) ≫ F.map (natTransTermStep ε n)
    rw [Category.assoc, ← F.map_comp, natTransInitStep_comp_iterMap_u ε n, F.map_comp,
      ← Category.assoc, ← ε.naturality, Category.assoc]

/-- Proposition 4.11(2) (`main.tex:625–642`): `ū ∘ ε̃_ω = ε̂_ω ∘ ū'`. -/
theorem natTransInitOmega_comp_uBar {H F : Type u ⥤ Type u} (ε : H ⟶ F) :
    natTransInitOmega ε ≫ uBar F = uBar H ≫ natTransTermOmega ε := by
  have hmain : ∀ (k n : ℕ),
      initIn H n ≫ (natTransInitOmega ε ≫ uBar F) ≫ termProj F (n + k) =
        initIn H n ≫ (uBar H ≫ natTransTermOmega ε) ≫ termProj F (n + k) := by
    intro k
    induction k with
    | zero =>
      intro n
      simp only [Nat.add_zero]
      calc initIn H n ≫ (natTransInitOmega ε ≫ uBar F) ≫ termProj F n
          = (initIn H n ≫ natTransInitOmega ε) ≫ uBar F ≫ termProj F n := by
            simp only [Category.assoc]
        _ = natTransInitStep ε n ≫ initIn F n ≫ uBar F ≫ termProj F n := by
            rw [initIn_comp_natTransInitOmega, Category.assoc]
        _ = natTransInitStep ε n ≫ iterMap F n (fromEmpty PUnit) := by
            rw [initIn_comp_uBar_comp_termProj]
        _ = iterMap H n (fromEmpty PUnit) ≫ natTransTermStep ε n :=
            natTransInitStep_comp_iterMap_u ε n
        _ = (initIn H n ≫ uBar H ≫ termProj H n) ≫ natTransTermStep ε n := by
            rw [initIn_comp_uBar_comp_termProj]
        _ = initIn H n ≫ (uBar H ≫ natTransTermOmega ε) ≫ termProj F n := by
            simp only [Category.assoc, natTransTermOmega_comp_termProj]
    | succ k ih =>
      intro n
      have hidx : n + (k + 1) = (n + 1) + k := by omega
      rw [hidx, ← initIn_step H n, Category.assoc, Category.assoc]
      exact congrArg (iterStep H (fromEmpty (H.obj PEmpty)) n ≫ ·) (ih (n + 1))
  apply limit.hom_ext
  intro m
  cases m with | op m =>
  apply colimit.hom_ext
  intro n
  by_cases hnm : n ≤ m
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
    exact hmain k n
  · have hmn : m ≤ n := le_of_not_ge hnm
    have hw : termProj F n ≫ termChainMap F hmn = termProj F m :=
      limit.w (terminalOmegaChain F) (homOfLE hmn).op
    have h0 := hmain 0 n
    simp only [Nat.add_zero] at h0
    calc initIn H n ≫ (natTransInitOmega ε ≫ uBar F) ≫ termProj F m
        = (initIn H n ≫ (natTransInitOmega ε ≫ uBar F) ≫ termProj F n) ≫ termChainMap F hmn := by
          rw [← hw]; simp only [Category.assoc]
      _ = (initIn H n ≫ (uBar H ≫ natTransTermOmega ε) ≫ termProj F n) ≫ termChainMap F hmn := by
          rw [h0]
      _ = initIn H n ≫ (uBar H ≫ natTransTermOmega ε) ≫ termProj F m := by
          rw [← hw]; simp only [Category.assoc]

/-- Proposition 4.11(3) (`main.tex:644–650`): `F^n p ∘ ε̂_n = ε̃_{n+1} ∘ H^n p'` for
`p = ε_∅(p')`. -/
theorem natTransTermStep_comp_iterMap_p {H F : Type u ⥤ Type u} (ε : H ⟶ F)
    (p' : H.obj PEmpty) :
    ∀ n : ℕ,
      natTransTermStep ε n ≫ iterStep F (pointHom (ε.app PEmpty p')) n =
        iterStep H (pointHom p') n ≫ natTransInitStep ε (n + 1)
  | 0 => by
    apply ConcreteCategory.ext_apply
    intro _
    change ε.app PEmpty p' = F.map (𝟙 PEmpty) (ε.app PEmpty p')
    rw [F.map_id, ConcreteCategory.id_apply]
  | n + 1 => by
    change (ε.app (iterObj H n PUnit) ≫ F.map (natTransTermStep ε n)) ≫
        F.map (iterStep F (pointHom (ε.app PEmpty p')) n) =
      H.map (iterStep H (pointHom p') n) ≫
        ε.app (iterObj H (n + 1) PEmpty) ≫ F.map (natTransInitStep ε (n + 1))
    rw [Category.assoc, ← F.map_comp, natTransTermStep_comp_iterMap_p ε p' n, F.map_comp,
      ← Category.assoc, ← ε.naturality, Category.assoc]

/-- Commutation of `cutToInit` (`∂_n : F^ω 1 → F^ω 0`) with `ε̂_ω` and `ε̃_ω`. -/
theorem natTransTermOmega_comp_cutToInit {H F : Type u ⥤ Type u} (ε : H ⟶ F)
    (p' : H.obj PEmpty) (n : ℕ) :
    natTransTermOmega ε ≫ cutToInit F (ε.app PEmpty p') n =
      cutToInit H p' n ≫ natTransInitOmega ε := by
  calc natTransTermOmega ε ≫ cutToInit F (ε.app PEmpty p') n
      = (natTransTermOmega ε ≫ termProj F n) ≫
          iterStep F (pointHom (ε.app PEmpty p')) n ≫ initIn F (n + 1) := by
        rw [cutToInit_eq]; simp only [Category.assoc]
    _ = termProj H n ≫ (natTransTermStep ε n ≫ iterStep F (pointHom (ε.app PEmpty p')) n) ≫
          initIn F (n + 1) := by
        rw [natTransTermOmega_comp_termProj, Category.assoc, Category.assoc]
    _ = termProj H n ≫ iterStep H (pointHom p') n ≫
          (natTransInitStep ε (n + 1) ≫ initIn F (n + 1)) := by
        rw [natTransTermStep_comp_iterMap_p ε p' n, Category.assoc]
    _ = cutToInit H p' n ≫ natTransInitOmega ε := by
        rw [← initIn_comp_natTransInitOmega, cutToInit_eq]
        simp only [Category.assoc]

/-- Proposition 4.11 (`\label{P:ideal}`, `main.tex:610–666`): `r_n ∘ ε̂_ω = ε̂_ω ∘ r'_n` for every
`n : ℕ` when `p = ε_∅(p')`. -/
theorem natTransTermOmega_comp_cutOp {H F : Type u ⥤ Type u} (ε : H ⟶ F)
    (p' : H.obj PEmpty) (n : ℕ) :
    natTransTermOmega ε ≫ cutOp F (ε.app PEmpty p') n =
      cutOp H p' n ≫ natTransTermOmega ε := by
  calc natTransTermOmega ε ≫ cutOp F (ε.app PEmpty p') n
      = (natTransTermOmega ε ≫ cutToInit F (ε.app PEmpty p') n) ≫ uBar F := by
        rw [cutOp_eq_cutToInit_comp_uBar, Category.assoc]
    _ = cutToInit H p' n ≫ natTransInitOmega ε ≫ uBar F := by
        rw [natTransTermOmega_comp_cutToInit, Category.assoc]
    _ = (cutToInit H p' n ≫ uBar H) ≫ natTransTermOmega ε := by
        rw [natTransInitOmega_comp_uBar, Category.assoc]
    _ = cutOp H p' n ≫ natTransTermOmega ε := by
        rw [← cutOp_eq_cutToInit_comp_uBar]

/-! ## Remark 4.6 & Theorem 4.5: `ν F ≅ ν H_Σ / ~*` -/

/-- Remark 4.6 (`\label{R:pres}`, `main.tex:525–531`): the congruence `~*` on `ν H_Σ = M_Σ`
defined by `s ~* s' ↔ ∀ n, ∂_n s ~ ∂_n s'`. -/
@[expose]
def epsInfCong {F : Type u ⥤ Type u} (P : Presentation F) (p' : P.sig.ops 0)
    (s s' : PFunctor.M P.sig.toPFunctor) : Prop :=
  ∀ n : ℕ, EpsCong P (cutW p' n s) (cutW p' n s')

/-- The canonical coalgebra homomorphism `q : M_Σ ⟶ ν F` corresponding to `k̂ : ν H_Σ ⟶ ν F`
(Remark 4.6, `main.tex:542–557`). -/
noncomputable def polyToTermCoalg {F : Type u ⥤ Type u} [PreservesFilteredColimits F]
    (P : Presentation F) :
    PFunctor.M P.sig.toPFunctor ⟶ terminalCoalgCarrier F :=
  have := P.sig.preservesFilteredColimits
  (polyTermCoalgIso P.sig).hom ≫ kHat P.eps

theorem polyToTermCoalg_eq {F : Type u ⥤ Type u} [PreservesFilteredColimits F]
    (P : Presentation F) :
    have := P.sig.preservesFilteredColimits
    polyToTermCoalg P = (polyTermCoalgIso P.sig).hom ≫ kHat P.eps := by
  rfl

theorem polyToTermCoalg_comp_termEmbed {F : Type u ⥤ Type u} [PreservesFilteredColimits F]
    (P : Presentation F) :
    polyToTermCoalg P ≫ termEmbed F =
      (polyTermIso P.sig).hom ≫ natTransTermOmega P.eps := by
  have := P.sig.preservesFilteredColimits
  rw [polyToTermCoalg, Category.assoc, kHat_comp_termEmbed, ← Category.assoc,
    polyTermCoalgIso_hom_comp_termEmbed]

theorem polyToTermCoalg_isCoalgHom {F : Type u ⥤ Type u} [PreservesFilteredColimits F]
    (P : Presentation F) :
    polyToTermCoalg P ≫ terminalCoalgStr F =
      P.sig.termCoalg.str ≫ P.eps.app (PFunctor.M P.sig.toPFunctor) ≫
        F.map (polyToTermCoalg P) := by
  have := P.sig.preservesFilteredColimits
  let strM : P.sig.toPFunctor.M ⟶ P.sig.functor.obj P.sig.toPFunctor.M := P.sig.termCoalg.str
  have h1 : (polyTermCoalgIso P.sig).hom ≫ terminalCoalgStr P.sig.functor =
      strM ≫ P.sig.functor.map (polyTermCoalgIso P.sig).hom :=
    polyTermCoalgIso_hom_isCoalgHom P.sig
  change ((polyTermCoalgIso P.sig).hom ≫ kHat P.eps) ≫ terminalCoalgStr F =
    strM ≫ P.eps.app (PFunctor.M P.sig.toPFunctor) ≫
      F.map ((polyTermCoalgIso P.sig).hom ≫ kHat P.eps)
  rw [Category.assoc, ← kHat_isCoalgHom, ← Category.assoc, h1,
    Category.assoc, ← Category.assoc (P.sig.functor.map _),
    P.eps.naturality (polyTermCoalgIso P.sig).hom, Category.assoc, F.map_comp]

theorem polyToTermCoalg_surjective {F : Type u ⥤ Type u} [PreservesFilteredColimits F]
    (P : Presentation F) : Function.Surjective (polyToTermCoalg P) := by
  have := P.sig.preservesFilteredColimits
  exact (kHat_surjective P).comp (polyTermCoalgIso P.sig).toEquiv.surjective

/-- The kernel equivalence of `polyToTermCoalg P : M_Σ ↠ ν F` is precisely `epsInfCong P p'`
(`~*`) (Theorem 4.5 / Theorem 4.12(3), `main.tex:534–539, 713`). -/
theorem epsInfCong_iff_polyToTermCoalg_eq {F : Type u ⥤ Type u} [PreservesFilteredColimits F]
    (P : Presentation F) (p' : P.sig.ops 0) (s s' : PFunctor.M P.sig.toPFunctor) :
    epsInfCong P p' s s' ↔ polyToTermCoalg P s = polyToTermCoalg P s' := by
  have := P.sig.preservesFilteredColimits
  have := P.sig.preservesOmegaOpLimits
  let pH := Signature.nullaryPoint p'
  let pF := P.eps.app PEmpty pH
  have hcut : ∀ (n : ℕ) (t : PFunctor.M P.sig.toPFunctor),
      cutOp F pF n (termEmbed F (polyToTermCoalg P t)) =
        uBar F (polyToInitAlg P (cutW p' n t)) := by
    intro n t
    have h1 := ConcreteCategory.congr_hom (polyToTermCoalg_comp_termEmbed P) t
    have h2 := ConcreteCategory.congr_hom (natTransTermOmega_comp_cutOp P.eps pH n)
      ((polyTermIso P.sig).hom t)
    have h3 := poly_cutOp_eq_cutM P.sig p' n t
    have h4 := ConcreteCategory.congr_hom (polyInitIso_inv_comp_uBar P.sig) (cutW p' n t)
    have h5 := ConcreteCategory.congr_hom (natTransInitOmega_comp_uBar P.eps)
      ((polyInitIso P.sig).inv (cutW p' n t))
    simp only [ConcreteCategory.comp_apply] at h1 h2 h4 h5
    calc cutOp F pF n (termEmbed F (polyToTermCoalg P t))
        = cutOp F pF n (natTransTermOmega P.eps ((polyTermIso P.sig).hom t)) := by rw [h1]
      _ = natTransTermOmega P.eps (cutOp P.sig.functor pH n ((polyTermIso P.sig).hom t)) := h2
      _ = natTransTermOmega P.eps ((polyTermIso P.sig).hom (cutM p' n t)) := by rw [h3]
      _ = natTransTermOmega P.eps
            ((polyTermIso P.sig).hom ((↾embedW P.sig) (cutW p' n t))) := rfl
      _ = natTransTermOmega P.eps (uBar P.sig.functor ((polyInitIso P.sig).inv (cutW p' n t))) := by
          rw [← h4]
      _ = uBar F (polyToInitAlg P (cutW p' n t)) := h5.symm
  constructor
  · intro h
    apply termEmbed_injective F
    apply (omegaLimitCutSystem F pF).ext_cut
    intro n
    change cutOp F pF n (termEmbed F (polyToTermCoalg P s)) =
      cutOp F pF n (termEmbed F (polyToTermCoalg P s'))
    rw [hcut n s, hcut n s', (epsCong_iff_polyToInitAlg_eq P _ _).mp (h n)]
  · intro heq n
    rw [epsCong_iff_polyToInitAlg_eq P]
    apply uBar_injective F
    rw [← hcut n s, ← hcut n s', heq]

/-- Carrier equivalence `Quot (epsInfCong P p') ≃ ν F` (Theorem 4.5). -/
noncomputable def termCoalgQuotEquiv {F : Type u ⥤ Type u} [PreservesFilteredColimits F]
    (P : Presentation F) (p' : P.sig.ops 0) :
    Quot (epsInfCong P p') ≃ terminalCoalgCarrier F :=
  Equiv.ofBijective
    (Quot.lift (polyToTermCoalg P) (fun _ _ h ↦ (epsInfCong_iff_polyToTermCoalg_eq P p' _ _).mp h))
    ⟨fun q₁ q₂ h ↦ by
      obtain ⟨s₁, rfl⟩ := Quot.exists_rep q₁
      obtain ⟨s₂, rfl⟩ := Quot.exists_rep q₂
      exact Quot.sound ((epsInfCong_iff_polyToTermCoalg_eq P p' s₁ s₂).mpr h),
     fun y ↦ by
      obtain ⟨s, rfl⟩ := polyToTermCoalg_surjective P y
      exact ⟨Quot.mk (epsInfCong P p') s, rfl⟩⟩

theorem termCoalgQuotEquiv_mk {F : Type u ⥤ Type u} [PreservesFilteredColimits F]
    (P : Presentation F) (p' : P.sig.ops 0) (s : PFunctor.M P.sig.toPFunctor) :
    termCoalgQuotEquiv P p' (Quot.mk (epsInfCong P p') s) = polyToTermCoalg P s := by
  rfl

/-- The quotient `F`-coalgebra `ν H_Σ / ~*` (Theorem 4.5, `main.tex:534–539`). -/
noncomputable abbrev termCoalgQuot {F : Type u ⥤ Type u} [PreservesFilteredColimits F]
    (P : Presentation F) (p' : P.sig.ops 0) : Endofunctor.Coalgebra F where
  V := Quot (epsInfCong P p')
  str :=
    (↾(termCoalgQuotEquiv P p')) ≫ terminalCoalgStr F ≫
      F.map (↾(termCoalgQuotEquiv P p').symm)

/-- Theorem 4.5 (`\label{T:term}`, `main.tex:534–539`): the quotient map
`Quot.mk (epsInfCong P p') : M_Σ → ν H_Σ / ~*` is an `F`-coalgebra homomorphism from
`(M_Σ, ε_{M_Σ} ∘ dest)` to `termCoalgQuot P p'`. -/
theorem termCoalgQuot_str_mk {F : Type u ⥤ Type u} [PreservesFilteredColimits F]
    (P : Presentation F) (p' : P.sig.ops 0) :
    (↾Quot.mk (epsInfCong P p')) ≫ (termCoalgQuot P p').str =
      P.sig.termCoalg.str ≫ P.eps.app (PFunctor.M P.sig.toPFunctor) ≫
        F.map (↾Quot.mk (epsInfCong P p')) := by
  have h1 : (↾Quot.mk (epsInfCong P p')) ≫ (↾(termCoalgQuotEquiv P p')) = polyToTermCoalg P := rfl
  have h2 : polyToTermCoalg P ≫ (↾(termCoalgQuotEquiv P p').symm) =
      (↾Quot.mk (epsInfCong P p')) := by
    apply ConcreteCategory.ext_apply
    intro s
    exact (termCoalgQuotEquiv P p').symm_apply_apply (Quot.mk (epsInfCong P p') s)
  let strM : P.sig.toPFunctor.M ⟶ P.sig.functor.obj P.sig.toPFunctor.M := P.sig.termCoalg.str
  have hcoalg : polyToTermCoalg P ≫ terminalCoalgStr F =
      strM ≫ P.eps.app (PFunctor.M P.sig.toPFunctor) ≫ F.map (polyToTermCoalg P) :=
    polyToTermCoalg_isCoalgHom P
  change (↾Quot.mk (epsInfCong P p')) ≫ (↾(termCoalgQuotEquiv P p')) ≫ terminalCoalgStr F ≫
      F.map (↾(termCoalgQuotEquiv P p').symm) =
    strM ≫ P.eps.app (PFunctor.M P.sig.toPFunctor) ≫ F.map (↾Quot.mk (epsInfCong P p'))
  rw [← Category.assoc, h1, ← Category.assoc, hcoalg, Category.assoc,
    Category.assoc, ← F.map_comp, h2]

/-- Theorem 4.5 (`\label{T:term}`, `main.tex:534–539`): isomorphism of `F`-coalgebras
`ν H_Σ / ~* ≅ ν F`. -/
noncomputable def termCoalgQuotIso {F : Type u ⥤ Type u} [PreservesFilteredColimits F]
    (P : Presentation F) (p' : P.sig.ops 0) :
    termCoalgQuot P p' ≅ terminalCoalg F where
  hom :=
    { f := ↾(termCoalgQuotEquiv P p')
      h := by
        have hcomp : (↾(termCoalgQuotEquiv P p').symm) ≫ (↾(termCoalgQuotEquiv P p')) =
            𝟙 (terminalCoalgCarrier F) := by
          apply ConcreteCategory.ext_apply
          intro y
          exact (termCoalgQuotEquiv P p').apply_symm_apply y
        change (↾(termCoalgQuotEquiv P p')) ≫ terminalCoalgStr F ≫
            F.map (↾(termCoalgQuotEquiv P p').symm) ≫ F.map (↾(termCoalgQuotEquiv P p')) =
          (↾(termCoalgQuotEquiv P p')) ≫ terminalCoalgStr F
        rw [← F.map_comp, hcomp, F.map_id, Category.comp_id] }
  inv :=
    { f := ↾(termCoalgQuotEquiv P p').symm
      h := by
        have hcomp : (↾(termCoalgQuotEquiv P p').symm) ≫ (↾(termCoalgQuotEquiv P p')) =
            𝟙 (terminalCoalgCarrier F) := by
          apply ConcreteCategory.ext_apply
          intro y
          exact (termCoalgQuotEquiv P p').apply_symm_apply y
        change terminalCoalgStr F ≫ F.map (↾(termCoalgQuotEquiv P p').symm) =
          (↾(termCoalgQuotEquiv P p').symm) ≫ (↾(termCoalgQuotEquiv P p')) ≫
            terminalCoalgStr F ≫ F.map (↾(termCoalgQuotEquiv P p').symm)
        rw [← Category.assoc, hcomp, Category.id_comp] }
  hom_inv_id := by
    ext q
    exact (termCoalgQuotEquiv P p').symm_apply_apply q
  inv_hom_id := by
    ext y
    exact (termCoalgQuotEquiv P p').apply_symm_apply y

/-- Theorem 4.5 (`\label{T:term}`, `main.tex:534–539`): the quotient coalgebra `ν H_Σ / ~*` is
terminal as an `F`-coalgebra. -/
noncomputable def isTerminal_termCoalgQuot {F : Type u ⥤ Type u} [PreservesFilteredColimits F]
    (P : Presentation F) (p' : P.sig.ops 0) : IsTerminal (termCoalgQuot P p') :=
  IsTerminal.ofIso (isTerminal_terminalCoalg F) (termCoalgQuotIso P p').symm

end Papers.arxiv_1906_11166
