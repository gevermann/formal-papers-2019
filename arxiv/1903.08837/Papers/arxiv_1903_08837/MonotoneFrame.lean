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

public import PaperLib.Order.Frame.PreframeCoverage
public import Papers.arxiv_1903_08837.Defs

/-!
# The Monotone Neighbourhood Functor on Frames and Compact Regular Frames

Formalizes Section 4.1 (`sec:mon`, `L1120-1355`) of
`cgl-lmcs-revision1.tex` (`arXiv:1903.08837v7`, LMCS 18(4:10),
2022): the monotone neighbourhood functor `monFrameFunctor` on `Frm` (`def-functor-M`),
preservation of frame regularity (`prop-M-pres-reg`), the equivalent join-semilattice
presentation `MonFramePrime` (`def:M-prime`, `lem:M-prime`), preservation of compactness
(`thm-M-cpt`) via the Johnstone--Vickers preframe coverage theorem, the restriction
`monKRFrmFunctor` to `Locale.KRFrmCat`, and counterexamples to the source generator condition
in `thm-M-cpt`.

## Main definitions

- `MonRel`, `monRel`, `MonFrame`, `MonFrame.box`, `MonFrame.diamond`, `MonFrame.lift`,
  `monFrameMap`, `monFrameFunctor`: presented monotone neighbourhood frame `M F` and its
  endofunctor on `Frm`.
- `MonPrimeRel`, `monPrimeRel`, `MonFramePrime`, `MonFramePrime.of`, `MonFramePrime.lift`,
  `monFrameEquivPrime`: join-semilattice presentation `M' F` and its order isomorphism with
  `MonFrame F`.
- `phiOrig`: generator predicate `∃ c ∈ γ, c ⊔ sSup δ = ⊤` from the proof of `thm-M-cpt` in
  `cgl-lmcs-revision1.tex` (`L1269-1275`).
- `monKRFrmFunctor`: restriction of `monFrameFunctor` to `Locale.KRFrmCat`.

## Main results

- `MonFrame.box_inf_le`, `MonFrame.box_inf_diamond_eq_bot`, `MonFrame.box_sSup_directed`,
  `MonFrame.diamond_le_sup`, `MonFrame.box_sup_diamond_eq_top`, `MonFrame.diamond_sSup_directed`,
  `MonFrame.lift_unique`: defining relations `(M₁)`–`(M₆)` and uniqueness in the universal
  property of `MonFrame F`.
- `MonFrame.instIsRegularFrame`: preservation of regularity by `MonFrame` (`prop-M-pres-reg`).
- `MonFramePrime.of_eq_top_of_exists`, `MonFramePrime.ext_hom`, `monFrameEquivPrime`: relation
  `(M'₅)` and isomorphism `MonFrame F ≃o MonFramePrime F` (`lem:M-prime`).
- `MonFrame.instIsCompactFrame`: preservation of compactness by `MonFrame` (`thm-M-cpt`), proved
  using the strengthened generator condition `∃ c ∈ γ, ∃ d ∈ δ, c ⊔ d = ⊤`.
- `erratum_phiOrig_empty_delta_counterexample`,
  `erratum_phiOrig_empty_delta_bool_counterexample`,
  `erratum_phiOrig_multi_delta_counterexample`: counterexamples on `Opens PUnit`, discrete
  `Opens Bool`, and discrete `Opens (Fin 3)` refuting the adjunction and `δ ≠ ∅` claims for
  `phiOrig` in `thm-M-cpt`.

## Source correspondence

- `cgl-lmcs-revision1.tex` (`arXiv:1903.08837v7`, §4.1,
  `L1120-1355`):
  - `def-functor-M` (`L1133-1156`; `eq-fun-M-1`–`eq-fun-M-6` at `L1138-1147`): `MonRel`,
    `MonFrame`, `MonFrame.box`, `MonFrame.diamond`, `MonFrame.lift`, `monFrameMap`,
    `monFrameFunctor`
  - `prop-M-pres-reg` (`L1162-1187`): `MonFrame.instIsRegularFrame`
  - `def:M-prime` (`L1203-1230`; `eq-fun-Mp-1`–`eq-fun-Mp-6` at `L1212-1226`): `MonPrimeRel`,
    `MonFramePrime`, `MonFramePrime.of`, `MonFramePrime.lift`
  - `lem:M-prime` (`L1234-1249`): `monFrameEquivPrime`
  - `thm-M-cpt` (`L1252-1345`; `L1269-1275`, `L1333-1341`): `MonFrame.instIsCompactFrame`,
    `phiOrig`, `erratum_phiOrig_empty_delta_counterexample`,
    `erratum_phiOrig_empty_delta_bool_counterexample`,
    `erratum_phiOrig_multi_delta_counterexample`
  - Restriction `M_{kr}` and locale remark (`L1347-1355`): `monKRFrmFunctor`

## Formalization notes

- In `cgl-lmcs-revision1.tex` (`arXiv:1903.08837v7`, proof of `thm-M-cpt`, `L1269-1275` and
  `L1333-1341`), the generator map `M' F → 2` is defined by `1` iff
  `∃ c ∈ γ, c ∨ (⋁ δ) = 1` (`phiOrig`), and `L1333-1341` asserts that `φ(γ, δ) = 1` implies
  `δ ≠ ∅` and `⊤_{M'F} = ({⊤_F}, δ) = ({c ∨ (⋁ δ)}, δ) ≤ ({c}, δ) ≤ (γ, δ)` (so
  `!(φ(γ, δ)) ≤ (γ, δ)`).
- Under the standing hypotheses of `thm-M-cpt`, `phiOrig ({⊤}, ∅)` holds with `δ = ∅` while
  `MonFramePrime.of ({⊤}, ∅) < ⊤` on `Opens PUnit` and discrete `Opens Bool`
  (`erratum_phiOrig_empty_delta_counterexample`,
  `erratum_phiOrig_empty_delta_bool_counterexample`). Even when `δ ≠ ∅` (`|δ| = 2`), taking
  `γ = {{0}}` and `δ = {{1}, {2}}` on discrete `Opens (Fin 3)` gives `phiOrig γ δ` while
  `MonFramePrime.of (γ, δ) < ⊤` (`erratum_phiOrig_multi_delta_counterexample`), so the
  adjunction inequality `!(φ(γ, δ)) ≤ (γ, δ)` still fails.
- Replacing the generator condition by `∃ c ∈ γ, ∃ d ∈ δ, c ⊔ d = ⊤` (`phi0`) preserves
  `(M'₁)`–`(M'₆)`, ensures `!(φ x) ≤ x` via `(M'₅)` (`phiPreframeHom_imp_top_le`), and gives the
  verified compactness proof `MonFrame.instIsCompactFrame`.

## References

- N. Bezhanishvili, J. de Groot, and Y. Venema, *Coalgebraic Geometric Logic: Basic Theory*,
  `arXiv:1903.08837v7`, LMCS 18(4:10), 2022, DOI: `10.46298/LMCS-18(4:10)2022`.
- P. T. Johnstone, *Stone Spaces*, Cambridge University Press, 1982.
- P. T. Johnstone, *Vietoris locales and localic semilattices*, in *Continuous Lattices and
  Their Applications*, Dekker, 1985, pp. 155–180.
- P. T. Johnstone and S. J. Vickers, *Preframe representations present*, in *Category Theory
  (Como 1990)*, Lecture Notes in Math. 1488, Springer, 1991, pp. 193–212.
- Y. Venema, S. J. Vickers, and J. Vosmaer, *Generalised powerlocales via relation lifting*,
  Math. Structures Comput. Sci. 23(1) (2013), 142–199.
-/

public section

namespace Papers.arxiv_1903_08837

open Order CategoryTheory TopologicalSpace

universe u v

/-! ### Helper for nonempty joins -/

private lemma biSup_sup_of_nonempty {L : Type*} {α : Type*} [CompleteLattice L]
    {A : Set α} (hA : A.Nonempty) (f : α → L) (z : L) :
    (⨆ a ∈ A, f a) ⊔ z = ⨆ a ∈ A, (f a ⊔ z) := by
  obtain ⟨a₀, ha₀⟩ := hA
  refine le_antisymm (sup_le ?_ ?_) ?_
  · exact iSup₂_le fun a ha ↦ le_sup_left.trans (le_biSup (fun x ↦ f x ⊔ z) ha)
  · exact le_sup_right.trans (le_biSup (fun x ↦ f x ⊔ z) ha₀)
  · exact iSup₂_le fun a ha ↦ sup_le_sup_right (le_biSup f ha) z

/-! ### Definition of `MonFrame` and `monFrameFunctor` -/

section MonFrameDef

/-- Generating relations `(M₁)`–`(M₆)` for the monotone neighbourhood frame `MonFrame F`. -/
inductive MonRel (F : Type u) [Order.Frame F] :
    FreeGenFrame (F ⊕ F) × FreeGenFrame (F ⊕ F) → Prop
  | box_inf (a b : F) :
      MonRel F (GenPresentedFrame.relOfLE (FreeGenFrame.of (.inl (a ⊓ b)))
        (FreeGenFrame.of (.inl a)))
  | box_inf_diamond_bot (a b : F) (hab : a ⊓ b = ⊥) :
      MonRel F (FreeGenFrame.of (.inl a) ⊓ FreeGenFrame.of (.inr b), ⊥)
  | box_sSup_dir (A : Set F) (hne : A.Nonempty) (hdir : DirectedOn (· ≤ ·) A) :
      MonRel F (FreeGenFrame.of (.inl (sSup A)), ⨆ a ∈ A, FreeGenFrame.of (.inl a))
  | diamond_sup (a b : F) :
      MonRel F (GenPresentedFrame.relOfLE (FreeGenFrame.of (.inr a))
        (FreeGenFrame.of (.inr (a ⊔ b))))
  | box_sup_diamond_top (a b : F) (hab : a ⊔ b = ⊤) :
      MonRel F (FreeGenFrame.of (.inl a) ⊔ FreeGenFrame.of (.inr b), ⊤)
  | diamond_sSup_dir (A : Set F) (hne : A.Nonempty) (hdir : DirectedOn (· ≤ ·) A) :
      MonRel F (FreeGenFrame.of (.inr (sSup A)), ⨆ a ∈ A, FreeGenFrame.of (.inr a))

/-- Relation set presenting `MonFrame F`. -/
def monRel (F : Type u) [Order.Frame F] :
    Set (FreeGenFrame (F ⊕ F) × FreeGenFrame (F ⊕ F)) :=
  {p | MonRel F p}

/-- The monotone neighbourhood frame `M F` presented by box and diamond generators over `F`
subject to relations `(M₁)`–`(M₆)`. -/
@[expose] def MonFrame (F : Type u) [Order.Frame F] : Type u :=
  GenPresentedFrame (F ⊕ F) (monRel F)

namespace MonFrame

variable {F : Type u} [Order.Frame F]

/-- Canonical frame instance on `MonFrame F`. -/
noncomputable instance instOrderFrame : Order.Frame (MonFrame F) :=
  GenPresentedFrame.instOrderFrame (monRel F)

/-- Box generator `□ a` in `MonFrame F`. -/
noncomputable def box (a : F) : MonFrame F :=
  GenPresentedFrame.of (monRel F) (.inl a)

/-- Diamond generator `◇ a` in `MonFrame F`. -/
noncomputable def diamond (a : F) : MonFrame F :=
  GenPresentedFrame.of (monRel F) (.inr a)

/-- Relation `(M₁)`: `□ (a ⊓ b) ≤ □ a`. -/
theorem box_inf_le (a b : F) : box (a ⊓ b) ≤ box a :=
  GenPresentedFrame.mkHom_le_of_relOfLE (MonRel.box_inf a b)

/-- Monotonicity of `MonFrame.box`. -/
theorem box_mono : Monotone (box (F := F)) := fun a b hab ↦ by
  have h : b ⊓ a = a := inf_of_le_right hab
  rw [← h]
  exact box_inf_le b a

/-- Relation `(M₂)`: `a ⊓ b = ⊥ → □ a ⊓ ◇ b = ⊥`. -/
theorem box_inf_diamond_eq_bot {a b : F} (hab : a ⊓ b = ⊥) : box a ⊓ diamond b = ⊥ := by
  have h := GenPresentedFrame.mkHom_eq_of_mem (R := monRel F) (MonRel.box_inf_diamond_bot a b hab)
  dsimp only at h
  rw [map_inf, map_bot] at h
  exact h

/-- Relation `(M₃)`: `□ (sSup A) = ⨆ a ∈ A, □ a` for nonempty directed `A`. -/
theorem box_sSup_directed {A : Set F} (hne : A.Nonempty) (hdir : DirectedOn (· ≤ ·) A) :
    box (sSup A) = ⨆ a ∈ A, box a := by
  have h := GenPresentedFrame.mkHom_eq_of_mem (R := monRel F) (MonRel.box_sSup_dir A hne hdir)
  rw [box, GenPresentedFrame.of_def]
  change (GenPresentedFrame.mkHom (monRel F) (FreeGenFrame.of (.inl (sSup A))) : MonFrame F) = _
  rw [h, map_iSup]
  exact iSup_congr fun a ↦ by rw [map_iSup]; rfl

/-- Relation `(M₄)`: `◇ a ≤ ◇ (a ⊔ b)`. -/
theorem diamond_le_sup (a b : F) : diamond a ≤ diamond (a ⊔ b) :=
  GenPresentedFrame.mkHom_le_of_relOfLE (MonRel.diamond_sup a b)

/-- Monotonicity of `MonFrame.diamond`. -/
theorem diamond_mono : Monotone (diamond (F := F)) := fun a b hab ↦ by
  have h : a ⊔ b = b := sup_of_le_right hab
  rw [← h]
  exact diamond_le_sup a b

/-- Relation `(M₅)`: `a ⊔ b = ⊤ → □ a ⊔ ◇ b = ⊤`. -/
theorem box_sup_diamond_eq_top {a b : F} (hab : a ⊔ b = ⊤) : box a ⊔ diamond b = ⊤ := by
  have h := GenPresentedFrame.mkHom_eq_of_mem (R := monRel F) (MonRel.box_sup_diamond_top a b hab)
  dsimp only at h
  rw [map_sup, map_top] at h
  exact h

/-- Relation `(M₆)`: `◇ (sSup A) = ⨆ a ∈ A, ◇ a` for nonempty directed `A`. -/
theorem diamond_sSup_directed {A : Set F} (hne : A.Nonempty) (hdir : DirectedOn (· ≤ ·) A) :
    diamond (sSup A) = ⨆ a ∈ A, diamond a := by
  have h := GenPresentedFrame.mkHom_eq_of_mem (R := monRel F) (MonRel.diamond_sSup_dir A hne hdir)
  rw [diamond, GenPresentedFrame.of_def]
  change (GenPresentedFrame.mkHom (monRel F) (FreeGenFrame.of (.inr (sSup A))) : MonFrame F) = _
  rw [h, map_iSup]
  exact iSup_congr fun a ↦ by rw [map_iSup]; rfl

/-- The box and diamond generators generate `MonFrame F` as a subframe. -/
theorem subframe_closure_eq_top :
    Subframe.closure (Set.range (box (F := F)) ∪ Set.range (diamond (F := F))) = ⊤ := by
  have hgen : Set.range (GenPresentedFrame.of (monRel F)) =
      Set.range (box (F := F)) ∪ Set.range (diamond (F := F)) := by
    ext x
    constructor
    · rintro ⟨a | a, rfl⟩
      · exact Or.inl ⟨a, rfl⟩
      · exact Or.inr ⟨a, rfl⟩
    · rintro (⟨a, rfl⟩ | ⟨a, rfl⟩)
      · exact ⟨.inl a, rfl⟩
      · exact ⟨.inr a, rfl⟩
  rw [← hgen]
  exact GenPresentedFrame.subframe_closure_range_of (monRel F)

/-- Structural induction on `MonFrame F` from `box`, `diamond`, `⊤`, `⊓`, and `sSup`. -/
theorem closure_induction {p : MonFrame F → Prop}
    (hbox : ∀ a, p (box a)) (hdiamond : ∀ a, p (diamond a)) (htop : p ⊤)
    (hinf : ∀ x y, p x → p y → p (x ⊓ y))
    (hsSup : ∀ U : Set (MonFrame F), (∀ u ∈ U, p u) → p (sSup U))
    (x : MonFrame F) : p x := by
  have hx : x ∈ Subframe.closure
      (Set.range (box (F := F)) ∪ Set.range (diamond (F := F))) := by
    rw [subframe_closure_eq_top]
    exact Subframe.mem_top x
  induction hx using Subframe.closure_induction with
  | mem y hy =>
    rcases hy with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · exact hbox a
    · exact hdiamond a
  | top => exact htop
  | inf x y _ _ ihx ihy => exact hinf x y ihx ihy
  | sSup_mem U hU ihU => exact hsSup U fun u hu ↦ ihU u hu

/-- Universal property of `MonFrame F`: any pair of assignments `(b, d) : F → M` satisfying
`(M₁)`–`(M₆)` extends uniquely to a frame homomorphism `MonFrame F → M`. -/
noncomputable def lift {M : Type v} [Order.Frame M] (b d : F → M)
    (h1 : ∀ a x, b (a ⊓ x) ≤ b a)
    (h2 : ∀ a x, a ⊓ x = ⊥ → b a ⊓ d x = ⊥)
    (h3 : ∀ A : Set F, A.Nonempty → DirectedOn (· ≤ ·) A → b (sSup A) = ⨆ a ∈ A, b a)
    (h4 : ∀ a x, d a ≤ d (a ⊔ x))
    (h5 : ∀ a x, a ⊔ x = ⊤ → b a ⊔ d x = ⊤)
    (h6 : ∀ A : Set F, A.Nonempty → DirectedOn (· ≤ ·) A → d (sSup A) = ⨆ a ∈ A, d a) :
    FrameHom (MonFrame F) M :=
  GenPresentedFrame.lift (monRel F) (Sum.elim b d) fun p hp ↦ by
    rcases hp with ⟨a, x⟩ | ⟨a, x, hax⟩ | ⟨A, hne, hdir⟩ |
      ⟨a, x⟩ | ⟨a, x, hax⟩ | ⟨A, hne, hdir⟩
    · rw [GenPresentedFrame.relOfLE_eq_iff]
      simpa using h1 a x
    · simpa using h2 a x hax
    · simpa [map_iSup] using h3 A hne hdir
    · rw [GenPresentedFrame.relOfLE_eq_iff]
      simpa using h4 a x
    · simpa using h5 a x hax
    · simpa [map_iSup] using h6 A hne hdir

@[simp]
theorem lift_box {M : Type v} [Order.Frame M] (b d : F → M)
    (h1 : ∀ a x, b (a ⊓ x) ≤ b a)
    (h2 : ∀ a x, a ⊓ x = ⊥ → b a ⊓ d x = ⊥)
    (h3 : ∀ A : Set F, A.Nonempty → DirectedOn (· ≤ ·) A → b (sSup A) = ⨆ a ∈ A, b a)
    (h4 : ∀ a x, d a ≤ d (a ⊔ x))
    (h5 : ∀ a x, a ⊔ x = ⊤ → b a ⊔ d x = ⊤)
    (h6 : ∀ A : Set F, A.Nonempty → DirectedOn (· ≤ ·) A → d (sSup A) = ⨆ a ∈ A, d a)
    (a : F) :
    lift b d h1 h2 h3 h4 h5 h6 (box a) = b a :=
  GenPresentedFrame.lift_of (monRel F) (Sum.elim b d) _ (.inl a)

@[simp]
theorem lift_diamond {M : Type v} [Order.Frame M] (b d : F → M)
    (h1 : ∀ a x, b (a ⊓ x) ≤ b a)
    (h2 : ∀ a x, a ⊓ x = ⊥ → b a ⊓ d x = ⊥)
    (h3 : ∀ A : Set F, A.Nonempty → DirectedOn (· ≤ ·) A → b (sSup A) = ⨆ a ∈ A, b a)
    (h4 : ∀ a x, d a ≤ d (a ⊔ x))
    (h5 : ∀ a x, a ⊔ x = ⊤ → b a ⊔ d x = ⊤)
    (h6 : ∀ A : Set F, A.Nonempty → DirectedOn (· ≤ ·) A → d (sSup A) = ⨆ a ∈ A, d a)
    (a : F) :
    lift b d h1 h2 h3 h4 h5 h6 (diamond a) = d a :=
  GenPresentedFrame.lift_of (monRel F) (Sum.elim b d) _ (.inr a)

/-- Extensionality for frame homomorphisms out of `MonFrame F` on `box` and `diamond`. -/
theorem ext_hom {M : Type v} [Order.Frame M] {h₁ h₂ : FrameHom (MonFrame F) M}
    (hb : ∀ a, h₁ (box a) = h₂ (box a)) (hd : ∀ a, h₁ (diamond a) = h₂ (diamond a)) :
    h₁ = h₂ :=
  GenPresentedFrame.frameHom_ext (Sum.rec hb hd)

/-- Uniqueness in the universal property of `MonFrame F`. -/
theorem lift_unique {M : Type v} [Order.Frame M] (b d : F → M)
    (h1 : ∀ a x, b (a ⊓ x) ≤ b a)
    (h2 : ∀ a x, a ⊓ x = ⊥ → b a ⊓ d x = ⊥)
    (h3 : ∀ A : Set F, A.Nonempty → DirectedOn (· ≤ ·) A → b (sSup A) = ⨆ a ∈ A, b a)
    (h4 : ∀ a x, d a ≤ d (a ⊔ x))
    (h5 : ∀ a x, a ⊔ x = ⊤ → b a ⊔ d x = ⊤)
    (h6 : ∀ A : Set F, A.Nonempty → DirectedOn (· ≤ ·) A → d (sSup A) = ⨆ a ∈ A, d a)
    (h : FrameHom (MonFrame F) M)
    (hb : ∀ a, h (box a) = b a) (hd : ∀ a, h (diamond a) = d a) :
    h = lift b d h1 h2 h3 h4 h5 h6 :=
  ext_hom (fun a ↦ by simp [hb a]) (fun a ↦ by simp [hd a])

end MonFrame

/-- Functorial action of `MonFrame` on a frame homomorphism `f : FrameHom F F'`. -/
noncomputable def monFrameMap {F : Type u} {F' : Type v} [Order.Frame F] [Order.Frame F']
    (f : FrameHom F F') : FrameHom (MonFrame F) (MonFrame F') :=
  MonFrame.lift (fun a ↦ MonFrame.box (f a)) (fun a ↦ MonFrame.diamond (f a))
    (fun a x ↦ by rw [map_inf]; exact MonFrame.box_inf_le (f a) (f x))
    (fun a x hax ↦ by
      apply MonFrame.box_inf_diamond_eq_bot
      rw [← map_inf, hax, map_bot])
    (fun A hne hdir ↦ by
      rw [map_sSup,
        MonFrame.box_sSup_directed (hne.image f) (hdir.mono_comp (OrderHomClass.mono f))]
      exact iSup_image)
    (fun a x ↦ by rw [map_sup]; exact MonFrame.diamond_le_sup (f a) (f x))
    (fun a x hax ↦ by
      apply MonFrame.box_sup_diamond_eq_top
      rw [← map_sup, hax, map_top])
    (fun A hne hdir ↦ by
      rw [map_sSup,
        MonFrame.diamond_sSup_directed (hne.image f) (hdir.mono_comp (OrderHomClass.mono f))]
      exact iSup_image)

@[simp]
theorem monFrameMap_box {F : Type u} {F' : Type v} [Order.Frame F] [Order.Frame F']
    (f : FrameHom F F') (a : F) :
    monFrameMap f (MonFrame.box a) = MonFrame.box (f a) :=
  MonFrame.lift_box _ _ _ _ _ _ _ _ a

@[simp]
theorem monFrameMap_diamond {F : Type u} {F' : Type v} [Order.Frame F] [Order.Frame F']
    (f : FrameHom F F') (a : F) :
    monFrameMap f (MonFrame.diamond a) = MonFrame.diamond (f a) :=
  MonFrame.lift_diamond _ _ _ _ _ _ _ _ a

/-- The monotone neighbourhood endofunctor `M : Frm.{u} ⥤ Frm.{u}`. -/
@[expose] noncomputable def monFrameFunctor : Frm.{u} ⥤ Frm.{u} where
  obj F := Frm.of (MonFrame F)
  map f := Frm.ofHom (monFrameMap f.hom)
  map_id F := by
    apply Frm.hom_ext
    apply MonFrame.ext_hom <;> intro a <;> simp
  map_comp f g := by
    apply Frm.hom_ext
    apply MonFrame.ext_hom <;> intro a <;> simp

@[simp]
theorem monFrameFunctor_obj (F : Frm.{u}) :
    monFrameFunctor.obj F = Frm.of (MonFrame F) := rfl

@[simp]
theorem monFrameFunctor_map {F G : Frm.{u}} (f : F ⟶ G) :
    monFrameFunctor.map f = Frm.ofHom (monFrameMap f.hom) := rfl

end MonFrameDef

/-! ### Regularity preservation (`prop-M-pres-reg`) -/

section Regularity

private lemma ratherBelow_box {F : Type u} [Order.Frame F] {a b : F}
    (h : Order.RatherBelow b a) :
    Order.RatherBelow (MonFrame.box b) (MonFrame.box a) := by
  rw [Order.ratherBelow_iff_exists]
  refine ⟨MonFrame.diamond bᶜ, ?_, ?_⟩
  · exact MonFrame.box_inf_diamond_eq_bot inf_compl_eq_bot
  · rw [sup_comm]
    exact MonFrame.box_sup_diamond_eq_top (sup_comm bᶜ a ▸ h)

private lemma ratherBelow_diamond {F : Type u} [Order.Frame F] {a b : F}
    (h : Order.RatherBelow b a) :
    Order.RatherBelow (MonFrame.diamond b) (MonFrame.diamond a) := by
  rw [Order.ratherBelow_iff_exists]
  refine ⟨MonFrame.box bᶜ, ?_, ?_⟩
  · rw [inf_comm]
    exact MonFrame.box_inf_diamond_eq_bot (inf_comm bᶜ b ▸ inf_compl_eq_bot)
  · exact MonFrame.box_sup_diamond_eq_top h

private lemma isRegularElement_box {F : Type u} [Order.Frame F] [Order.IsRegularFrame F]
    (a : F) : Order.IsRegularElement (MonFrame.box a) := by
  rw [Order.isRegularElement_iff]
  refine le_antisymm ?_ (sSup_le fun _ h ↦ h.le)
  let B : Set F := {b : F | Order.RatherBelow b a}
  have ha : a = sSup B := Order.IsRegularFrame.eq_sSup_ratherBelow a
  conv_lhs => rw [ha]
  rw [MonFrame.box_sSup_directed (Order.nonempty_ratherBelow a) (Order.directedOn_ratherBelow a)]
  exact iSup₂_le fun b hb ↦ le_sSup (ratherBelow_box hb)

private lemma isRegularElement_diamond {F : Type u} [Order.Frame F] [Order.IsRegularFrame F]
    (a : F) : Order.IsRegularElement (MonFrame.diamond a) := by
  rw [Order.isRegularElement_iff]
  refine le_antisymm ?_ (sSup_le fun _ h ↦ h.le)
  let B : Set F := {b : F | Order.RatherBelow b a}
  have ha : a = sSup B := Order.IsRegularFrame.eq_sSup_ratherBelow a
  conv_lhs => rw [ha]
  rw [MonFrame.diamond_sSup_directed (Order.nonempty_ratherBelow a)
    (Order.directedOn_ratherBelow a)]
  exact iSup₂_le fun b hb ↦ le_sSup (ratherBelow_diamond hb)

/-- Preservation of frame regularity by `MonFrame` (`prop-M-pres-reg`). -/
instance MonFrame.instIsRegularFrame {F : Type u} [Order.Frame F] [Order.IsRegularFrame F] :
    Order.IsRegularFrame (MonFrame F) := by
  rw [Order.isRegularFrame_iff_forall_isRegularElement]
  intro x
  induction x using MonFrame.closure_induction with
  | hbox a => exact isRegularElement_box a
  | hdiamond a => exact isRegularElement_diamond a
  | htop => exact Order.isRegularElement_top
  | hinf x y hx hy => exact hx.inf hy
  | hsSup U hU => exact Order.isRegularElement_sSup hU

end Regularity

/-! ### Alternative presentation `MonFramePrime` (`def:M-prime`, `lem:M-prime`) -/

section MonPrimePrivate

/-- Classical decidable equality instance for finite-set generators. -/
noncomputable local instance instDecEqMonPrime (α : Type u) : DecidableEq α :=
  Classical.decEq α

/-- Generating relations `(M'₁)`–`(M'₆)` on `FreeSupFrame (Finset F × Finset F)` for
`MonFramePrime F`. -/
inductive MonPrimeRel (F : Type u) [Order.Frame F] :
    FreeSupFrame (Finset F × Finset F) × FreeSupFrame (Finset F × Finset F) → Prop
  | box_inf (γ δ : Finset F) (a b : F) :
      MonPrimeRel F
        (FreeSupFrame.of (insert (a ⊓ b) γ, δ) ⊔ FreeSupFrame.of (insert a γ, δ),
         FreeSupFrame.of (insert a γ, δ))
  | box_inf_diamond_bot (γ δ : Finset F) (a b : F) (hab : a ⊓ b = ⊥) :
      MonPrimeRel F
        ((FreeSupFrame.of (insert a γ, δ) ⊓ FreeSupFrame.of (γ, insert b δ)) ⊔
           FreeSupFrame.of (γ, δ),
         FreeSupFrame.of (γ, δ))
  | box_sSup_dir (γ δ : Finset F) (A : Set F) (hne : A.Nonempty)
      (hdir : DirectedOn (· ≤ ·) A) :
      MonPrimeRel F
        (FreeSupFrame.of (insert (sSup A) γ, δ) ⊔ ⨆ a ∈ A, FreeSupFrame.of (insert a γ, δ),
         ⨆ a ∈ A, FreeSupFrame.of (insert a γ, δ))
  | diamond_sup (γ δ : Finset F) (a b : F) :
      MonPrimeRel F
        (FreeSupFrame.of (γ, insert a δ) ⊔ FreeSupFrame.of (γ, insert (a ⊔ b) δ),
         FreeSupFrame.of (γ, insert (a ⊔ b) δ))
  | box_sup_diamond_top (γ δ : Finset F) (a b : F) (hab : a ⊔ b = ⊤) :
      MonPrimeRel F (⊤, FreeSupFrame.of (insert a γ, insert b δ))
  | diamond_sSup_dir (γ δ : Finset F) (A : Set F) (hne : A.Nonempty)
      (hdir : DirectedOn (· ≤ ·) A) :
      MonPrimeRel F
        (FreeSupFrame.of (γ, insert (sSup A) δ) ⊔ ⨆ a ∈ A, FreeSupFrame.of (γ, insert a δ),
         ⨆ a ∈ A, FreeSupFrame.of (γ, insert a δ))

/-- Relation set presenting `MonFramePrime F`. -/
def monPrimeRel (F : Type u) [Order.Frame F] :
    Set (FreeSupFrame (Finset F × Finset F) × FreeSupFrame (Finset F × Finset F)) :=
  {p | MonPrimeRel F p}

/-- Join-semilattice frame presentation `M' F` generated by `Finset F × Finset F` modulo
`(M'₁)`–`(M'₆)`. -/
@[expose] def MonFramePrime (F : Type u) [Order.Frame F] : Type u :=
  PresentedSupFrame (Finset F × Finset F) (monPrimeRel F)

private noncomputable abbrev ofS {F : Type u} (γ δ : Finset F) :
    FreeSupFrame (Finset F × Finset F) :=
  FreeSupFrame.of (γ, δ)

private noncomputable abbrev relLE {S : Type u} [SemilatticeSup S] [OrderBot S]
    (x y : FreeSupFrame S) : FreeSupFrame S × FreeSupFrame S :=
  (x ⊔ y, y)

private lemma relLE_eq_iff {S : Type u} [SemilatticeSup S] [OrderBot S]
    {M : Type v} [Order.Frame M] (h : FrameHom (FreeSupFrame S) M) (x y : FreeSupFrame S) :
    h (relLE x y).1 = h (relLE x y).2 ↔ h x ≤ h y := by
  change h (x ⊔ y) = h y ↔ h x ≤ h y
  rw [map_sup, sup_eq_right]

namespace MonFramePrime

/-- Canonical frame instance on `MonFramePrime F`. -/
noncomputable instance instOrderFrame (F : Type u) [Order.Frame F] :
    Order.Frame (MonFramePrime F) :=
  PresentedSupFrame.instOrderFrame (monPrimeRel F)

/-- Canonical generator embedding `(γ, δ) ↦ [(γ, δ)]` into `MonFramePrime F`. -/
noncomputable def of {F : Type u} [Order.Frame F] (p : Finset F × Finset F) : MonFramePrime F :=
  PresentedSupFrame.of (monPrimeRel F) p

@[simp]
theorem of_bot {F : Type u} [Order.Frame F] : of (F := F) (∅, ∅) = ⊥ :=
  PresentedSupFrame.of_bot (monPrimeRel F)

private lemma of_union_classical {F : Type u} [Order.Frame F] (γ₁ γ₂ δ₁ δ₂ : Finset F) :
    of (γ₁ ∪ γ₂, δ₁ ∪ δ₂) = of (γ₁, δ₁) ⊔ of (γ₂, δ₂) :=
  PresentedSupFrame.of_sup (monPrimeRel F) (γ₁, δ₁) (γ₂, δ₂)

/-- `MonFramePrime.of` turns componentwise finite-set union into join. -/
theorem of_union {F : Type u} [Order.Frame F] [DecidableEq F]
    (γ₁ γ₂ δ₁ δ₂ : Finset F) :
    of (γ₁ ∪ γ₂, δ₁ ∪ δ₂) = of (γ₁, δ₁) ⊔ of (γ₂, δ₂) := by
  convert of_union_classical γ₁ γ₂ δ₁ δ₂ using 2
  exact Prod.ext (by ext; simp) (by ext; simp)

private lemma mkHom_le_of_relLE {F : Type u} [Order.Frame F]
    {x y : FreeSupFrame (Finset F × Finset F)} (h : MonPrimeRel F (relLE x y)) :
    (PresentedSupFrame.mkHom (monPrimeRel F) x : MonFramePrime F) ≤
      PresentedSupFrame.mkHom (monPrimeRel F) y :=
  (relLE_eq_iff (PresentedSupFrame.mkHom (monPrimeRel F)) x y).mp
    (PresentedSupFrame.mkHom_eq_of_mem (R := monPrimeRel F) h)

/-- Relation `(M'₅)` in `MonFramePrime F`: whenever `c ∈ γ`, `d ∈ δ`, and `c ⊔ d = ⊤`,
`of (γ, δ) = ⊤`. -/
theorem of_eq_top_of_exists {F : Type u} [Order.Frame F] {γ δ : Finset F}
    (h : ∃ c ∈ γ, ∃ d ∈ δ, c ⊔ d = ⊤) : of (γ, δ) = ⊤ := by
  obtain ⟨c, hc, d, hd, hcd⟩ := h
  have h1 := PresentedSupFrame.mkHom_eq_of_mem (R := monPrimeRel F)
    (MonPrimeRel.box_sup_diamond_top γ δ c d hcd)
  change (⊤ : MonFramePrime F) = of (insert c γ, insert d δ) at h1
  rw [Finset.insert_eq_of_mem hc, Finset.insert_eq_of_mem hd] at h1
  exact h1.symm

private lemma of_box_inf {F : Type u} [Order.Frame F] (γ δ : Finset F) (a b : F) :
    of (insert (a ⊓ b) γ, δ) ≤ of (insert a γ, δ) :=
  mkHom_le_of_relLE (MonPrimeRel.box_inf γ δ a b)

private lemma of_box_inf_diamond_bot {F : Type u} [Order.Frame F] (γ δ : Finset F)
    {a b : F} (hab : a ⊓ b = ⊥) :
    of (insert a γ, δ) ⊓ of (γ, insert b δ) ≤ of (γ, δ) := by
  have h := mkHom_le_of_relLE (MonPrimeRel.box_inf_diamond_bot γ δ a b hab)
  rwa [map_inf] at h

private lemma of_box_sSup_dir {F : Type u} [Order.Frame F] (γ δ : Finset F)
    {A : Set F} (hne : A.Nonempty) (hdir : DirectedOn (· ≤ ·) A) :
    of (insert (sSup A) γ, δ) ≤ ⨆ a ∈ A, of (insert a γ, δ) := by
  have h := mkHom_le_of_relLE (MonPrimeRel.box_sSup_dir γ δ A hne hdir)
  rw [map_iSup] at h
  exact h.trans (iSup_le fun a ↦ by
    rw [map_iSup]; exact iSup_le fun ha ↦ le_biSup (fun x ↦ of (insert x γ, δ)) ha)

private lemma of_diamond_sup {F : Type u} [Order.Frame F] (γ δ : Finset F) (a b : F) :
    of (γ, insert a δ) ≤ of (γ, insert (a ⊔ b) δ) :=
  mkHom_le_of_relLE (MonPrimeRel.diamond_sup γ δ a b)

private lemma of_diamond_sSup_dir {F : Type u} [Order.Frame F] (γ δ : Finset F)
    {A : Set F} (hne : A.Nonempty) (hdir : DirectedOn (· ≤ ·) A) :
    of (γ, insert (sSup A) δ) ≤ ⨆ a ∈ A, of (γ, insert a δ) := by
  have h := mkHom_le_of_relLE (MonPrimeRel.diamond_sSup_dir γ δ A hne hdir)
  rw [map_iSup] at h
  exact h.trans (iSup_le fun a ↦ by
    rw [map_iSup]; exact iSup_le fun ha ↦ le_biSup (fun x ↦ of (γ, insert x δ)) ha)

private lemma lift_respects {F : Type u} [Order.Frame F] {M : Type v} [Order.Frame M]
    (f : Finset F × Finset F → M)
    (hf_bot : f (∅, ∅) = ⊥)
    (hf_union : ∀ γ₁ γ₂ δ₁ δ₂, f (γ₁ ∪ γ₂, δ₁ ∪ δ₂) = f (γ₁, δ₁) ⊔ f (γ₂, δ₂))
    (h1 : ∀ γ δ a b, f (insert (a ⊓ b) γ, δ) ≤ f (insert a γ, δ))
    (h2 : ∀ γ δ a b, a ⊓ b = ⊥ → f (insert a γ, δ) ⊓ f (γ, insert b δ) ≤ f (γ, δ))
    (h3 : ∀ γ δ (A : Set F), A.Nonempty → DirectedOn (· ≤ ·) A →
      f (insert (sSup A) γ, δ) ≤ ⨆ a ∈ A, f (insert a γ, δ))
    (h4 : ∀ γ δ a b, f (γ, insert a δ) ≤ f (γ, insert (a ⊔ b) δ))
    (h5 : ∀ γ δ a b, a ⊔ b = ⊤ → ⊤ ≤ f (insert a γ, insert b δ))
    (h6 : ∀ γ δ (A : Set F), A.Nonempty → DirectedOn (· ≤ ·) A →
      f (γ, insert (sSup A) δ) ≤ ⨆ a ∈ A, f (γ, insert a δ)) :
    ∀ p ∈ monPrimeRel F,
      FreeSupFrame.lift f hf_bot (fun p q ↦ hf_union p.1 q.1 p.2 q.2) p.1 =
      FreeSupFrame.lift f hf_bot (fun p q ↦ hf_union p.1 q.1 p.2 q.2) p.2 := by
  intro p hp
  rcases hp with ⟨γ, δ, a, b⟩ | ⟨γ, δ, a, b, hab⟩ | ⟨γ, δ, A, hne, hdir⟩ |
    ⟨γ, δ, a, b⟩ | ⟨γ, δ, a, b, hab⟩ | ⟨γ, δ, A, hne, hdir⟩
  · change FreeSupFrame.lift f hf_bot _ (relLE _ _).1 =
      FreeSupFrame.lift f hf_bot _ (relLE _ _).2
    rw [relLE_eq_iff]; simp only [FreeSupFrame.lift_of]; exact h1 γ δ a b
  · change FreeSupFrame.lift f hf_bot _ (relLE _ _).1 =
      FreeSupFrame.lift f hf_bot _ (relLE _ _).2
    rw [relLE_eq_iff]; simp only [map_inf, FreeSupFrame.lift_of]; exact h2 γ δ a b hab
  · change FreeSupFrame.lift f hf_bot _ (relLE _ _).1 =
      FreeSupFrame.lift f hf_bot _ (relLE _ _).2
    rw [relLE_eq_iff]; simp only [map_iSup, FreeSupFrame.lift_of]; exact h3 γ δ A hne hdir
  · change FreeSupFrame.lift f hf_bot _ (relLE _ _).1 =
      FreeSupFrame.lift f hf_bot _ (relLE _ _).2
    rw [relLE_eq_iff]; simp only [FreeSupFrame.lift_of]; exact h4 γ δ a b
  · simp only [map_top, FreeSupFrame.lift_of]; exact (top_unique (h5 γ δ a b hab)).symm
  · change FreeSupFrame.lift f hf_bot _ (relLE _ _).1 =
      FreeSupFrame.lift f hf_bot _ (relLE _ _).2
    rw [relLE_eq_iff]; simp only [map_iSup, FreeSupFrame.lift_of]; exact h6 γ δ A hne hdir

/-- Universal frame property of `MonFramePrime F`. -/
noncomputable def lift {F : Type u} [Order.Frame F] {M : Type v} [Order.Frame M]
    (f : Finset F × Finset F → M)
    (hf_bot : f (∅, ∅) = ⊥)
    (hf_union : ∀ γ₁ γ₂ δ₁ δ₂, f (γ₁ ∪ γ₂, δ₁ ∪ δ₂) = f (γ₁, δ₁) ⊔ f (γ₂, δ₂))
    (h1 : ∀ γ δ a b, f (insert (a ⊓ b) γ, δ) ≤ f (insert a γ, δ))
    (h2 : ∀ γ δ a b, a ⊓ b = ⊥ → f (insert a γ, δ) ⊓ f (γ, insert b δ) ≤ f (γ, δ))
    (h3 : ∀ γ δ (A : Set F), A.Nonempty → DirectedOn (· ≤ ·) A →
      f (insert (sSup A) γ, δ) ≤ ⨆ a ∈ A, f (insert a γ, δ))
    (h4 : ∀ γ δ a b, f (γ, insert a δ) ≤ f (γ, insert (a ⊔ b) δ))
    (h5 : ∀ γ δ a b, a ⊔ b = ⊤ → ⊤ ≤ f (insert a γ, insert b δ))
    (h6 : ∀ γ δ (A : Set F), A.Nonempty → DirectedOn (· ≤ ·) A →
      f (γ, insert (sSup A) δ) ≤ ⨆ a ∈ A, f (γ, insert a δ)) :
    FrameHom (MonFramePrime F) M :=
  PresentedSupFrame.lift (monPrimeRel F) f hf_bot (fun p q ↦ hf_union p.1 q.1 p.2 q.2)
    (lift_respects f hf_bot hf_union h1 h2 h3 h4 h5 h6)

@[simp]
theorem lift_of {F : Type u} [Order.Frame F] {M : Type v} [Order.Frame M]
    (f : Finset F × Finset F → M)
    (hf_bot : f (∅, ∅) = ⊥)
    (hf_union : ∀ γ₁ γ₂ δ₁ δ₂, f (γ₁ ∪ γ₂, δ₁ ∪ δ₂) = f (γ₁, δ₁) ⊔ f (γ₂, δ₂))
    (h1 : ∀ γ δ a b, f (insert (a ⊓ b) γ, δ) ≤ f (insert a γ, δ))
    (h2 : ∀ γ δ a b, a ⊓ b = ⊥ → f (insert a γ, δ) ⊓ f (γ, insert b δ) ≤ f (γ, δ))
    (h3 : ∀ γ δ (A : Set F), A.Nonempty → DirectedOn (· ≤ ·) A →
      f (insert (sSup A) γ, δ) ≤ ⨆ a ∈ A, f (insert a γ, δ))
    (h4 : ∀ γ δ a b, f (γ, insert a δ) ≤ f (γ, insert (a ⊔ b) δ))
    (h5 : ∀ γ δ a b, a ⊔ b = ⊤ → ⊤ ≤ f (insert a γ, insert b δ))
    (h6 : ∀ γ δ (A : Set F), A.Nonempty → DirectedOn (· ≤ ·) A →
      f (γ, insert (sSup A) δ) ≤ ⨆ a ∈ A, f (γ, insert a δ))
    (p : Finset F × Finset F) :
    lift f hf_bot hf_union h1 h2 h3 h4 h5 h6 (of p) = f p :=
  PresentedSupFrame.lift_of (monPrimeRel F) f hf_bot (fun p q ↦ hf_union p.1 q.1 p.2 q.2)
    (lift_respects f hf_bot hf_union h1 h2 h3 h4 h5 h6) p

/-- Uniqueness of frame homomorphisms out of `MonFramePrime F` on generators. -/
theorem ext_hom {F : Type u} [Order.Frame F] {M : Type v} [Order.Frame M]
    {h₁ h₂ : FrameHom (MonFramePrime F) M} (h : ∀ p, h₁ (of p) = h₂ (of p)) : h₁ = h₂ := by
  have hf_bot : h₁ (of (∅, ∅)) = ⊥ := by rw [of_bot, map_bot]
  have hf_union : ∀ p q : Finset F × Finset F,
      h₁ (of (p ⊔ q)) = h₁ (of p) ⊔ h₁ (of q) := fun p q ↦ by
    change h₁ (of (p.1 ∪ q.1, p.2 ∪ q.2)) = h₁ (of p) ⊔ h₁ (of q)
    rw [of_union, map_sup]
  have href : ∀ r ∈ monPrimeRel F,
      FreeSupFrame.lift (fun s ↦ h₁ (of s)) hf_bot hf_union r.1 =
      FreeSupFrame.lift (fun s ↦ h₁ (of s)) hf_bot hf_union r.2 := fun r hr ↦ by
    have hm : h₁.comp (PresentedSupFrame.mkHom (monPrimeRel F)) =
        FreeSupFrame.lift (fun s ↦ h₁ (of s)) hf_bot hf_union :=
      FreeSupFrame.lift_unique _ _ _ _ fun _ ↦ rfl
    rw [← hm]
    exact congrArg h₁ (PresentedSupFrame.mkHom_eq_of_mem hr)
  have e1 := PresentedSupFrame.lift_unique (monPrimeRel F)
    (fun s ↦ h₁ (of s)) hf_bot hf_union href h₁ fun _ ↦ rfl
  have e2 := PresentedSupFrame.lift_unique (monPrimeRel F)
    (fun s ↦ h₁ (of s)) hf_bot hf_union href h₂ fun s ↦ (h s).symm
  exact e1.trans e2.symm

end MonFramePrime

private lemma monPrimeRel_stable (F : Type u) [Order.Frame F] :
    ∀ p ∈ monPrimeRel F, ∀ s : Finset F × Finset F,
      (p.1 ⊔ FreeSupFrame.of s, p.2 ⊔ FreeSupFrame.of s) ∈
        PreframeCongruence.closure (monPrimeRel F) := by
  rintro p hp ⟨γ', δ'⟩
  apply PreframeCongruence.subset_closure
  have hof : ∀ γ δ, ofS γ δ ⊔ FreeSupFrame.of (γ', δ') = ofS (γ ∪ γ') (δ ∪ δ') :=
    fun γ δ ↦ (FreeSupFrame.of_sup (γ, δ) (γ', δ')).symm
  rcases hp with ⟨γ, δ, a, b⟩ | ⟨γ, δ, a, b, hab⟩ | ⟨γ, δ, A, hne, hdir⟩ |
    ⟨γ, δ, a, b⟩ | ⟨γ, δ, a, b, hab⟩ | ⟨γ, δ, A, hne, hdir⟩
  · change (ofS (insert (a ⊓ b) γ) δ ⊔ ofS (insert a γ) δ ⊔ FreeSupFrame.of (γ', δ'),
      ofS (insert a γ) δ ⊔ FreeSupFrame.of (γ', δ')) ∈ monPrimeRel F
    rw [sup_sup_distrib_right, hof, hof, Finset.insert_union, Finset.insert_union]
    exact MonPrimeRel.box_inf (γ ∪ γ') (δ ∪ δ') a b
  · change ((ofS (insert a γ) δ ⊓ ofS γ (insert b δ)) ⊔ ofS γ δ ⊔ FreeSupFrame.of (γ', δ'),
      ofS γ δ ⊔ FreeSupFrame.of (γ', δ')) ∈ monPrimeRel F
    rw [sup_sup_distrib_right, sup_inf_right, hof, hof, hof,
      Finset.insert_union, Finset.insert_union]
    exact MonPrimeRel.box_inf_diamond_bot (γ ∪ γ') (δ ∪ δ') a b hab
  · change (ofS (insert (sSup A) γ) δ ⊔ (⨆ a ∈ A, ofS (insert a γ) δ) ⊔
        FreeSupFrame.of (γ', δ'),
      (⨆ a ∈ A, ofS (insert a γ) δ) ⊔ FreeSupFrame.of (γ', δ')) ∈ monPrimeRel F
    rw [sup_sup_distrib_right, biSup_sup_of_nonempty hne, hof, Finset.insert_union]
    simp_rw [hof, Finset.insert_union]
    exact MonPrimeRel.box_sSup_dir (γ ∪ γ') (δ ∪ δ') A hne hdir
  · change (ofS γ (insert a δ) ⊔ ofS γ (insert (a ⊔ b) δ) ⊔ FreeSupFrame.of (γ', δ'),
      ofS γ (insert (a ⊔ b) δ) ⊔ FreeSupFrame.of (γ', δ')) ∈ monPrimeRel F
    rw [sup_sup_distrib_right, hof, hof, Finset.insert_union, Finset.insert_union]
    exact MonPrimeRel.diamond_sup (γ ∪ γ') (δ ∪ δ') a b
  · change (⊤ ⊔ FreeSupFrame.of (γ', δ'),
        ofS (insert a γ) (insert b δ) ⊔ FreeSupFrame.of (γ', δ')) ∈ monPrimeRel F
    rw [top_sup_eq, hof, Finset.insert_union, Finset.insert_union]
    exact MonPrimeRel.box_sup_diamond_top (γ ∪ γ') (δ ∪ δ') a b hab
  · change (ofS γ (insert (sSup A) δ) ⊔ (⨆ a ∈ A, ofS γ (insert a δ)) ⊔
        FreeSupFrame.of (γ', δ'),
      (⨆ a ∈ A, ofS γ (insert a δ)) ⊔ FreeSupFrame.of (γ', δ')) ∈ monPrimeRel F
    rw [sup_sup_distrib_right, biSup_sup_of_nonempty hne, hof, Finset.insert_union]
    simp_rw [hof, Finset.insert_union]
    exact MonPrimeRel.diamond_sSup_dir (γ ∪ γ') (δ ∪ δ') A hne hdir

private noncomputable def monFrameToPrimeHom (F : Type u) [Order.Frame F] :
    FrameHom (MonFrame F) (MonFramePrime F) :=
  MonFrame.lift (fun a ↦ MonFramePrime.of ({a}, ∅)) (fun a ↦ MonFramePrime.of (∅, {a}))
    (fun a x ↦ MonFramePrime.of_box_inf ∅ ∅ a x)
    (fun a x hax ↦ le_bot_iff.mp <|
      (MonFramePrime.of_box_inf_diamond_bot ∅ ∅ hax).trans MonFramePrime.of_bot.le)
    (fun A hne hdir ↦ le_antisymm
      (MonFramePrime.of_box_sSup_dir ∅ ∅ hne hdir)
      (iSup₂_le fun a ha ↦ by
        have h := MonFramePrime.of_box_inf ∅ ∅ (sSup A) a
        rwa [inf_of_le_right (le_sSup ha)] at h))
    (fun a x ↦ MonFramePrime.of_diamond_sup ∅ ∅ a x)
    (fun a x hax ↦ by
      rw [← MonFramePrime.of_union, Finset.union_empty, Finset.empty_union]
      exact MonFramePrime.of_eq_top_of_exists ⟨a, Finset.mem_singleton_self a,
        x, Finset.mem_singleton_self x, hax⟩)
    (fun A hne hdir ↦ le_antisymm
      (MonFramePrime.of_diamond_sSup_dir ∅ ∅ hne hdir)
      (iSup₂_le fun a ha ↦ by
        have h := MonFramePrime.of_diamond_sup ∅ ∅ a (sSup A)
        rwa [sup_of_le_right (le_sSup ha)] at h))

private noncomputable def monPrimeToFrameHom (F : Type u) [Order.Frame F] :
    FrameHom (MonFramePrime F) (MonFrame F) :=
  MonFramePrime.lift
    (fun p ↦ p.1.sup MonFrame.box ⊔ p.2.sup MonFrame.diamond)
    (by simp)
    (fun γ₁ γ₂ δ₁ δ₂ ↦ by
      simp only [Finset.sup_union]
      exact sup_sup_sup_comm _ _ _ _)
    (fun γ δ a b ↦ by
      simp only [Finset.sup_insert]
      exact sup_le_sup_right (sup_le_sup_right (MonFrame.box_inf_le a b) _) _)
    (fun γ δ a b hab ↦ by
      simp only [Finset.sup_insert]
      let t := γ.sup MonFrame.box ⊔ δ.sup MonFrame.diamond
      calc (MonFrame.box a ⊔ γ.sup MonFrame.box ⊔ δ.sup MonFrame.diamond) ⊓
            (γ.sup MonFrame.box ⊔ (MonFrame.diamond b ⊔ δ.sup MonFrame.diamond))
        _ = (t ⊔ MonFrame.box a) ⊓ (t ⊔ MonFrame.diamond b) := by
            congr 1 <;> simp only [t] <;> ac_rfl
        _ = t ⊔ (MonFrame.box a ⊓ MonFrame.diamond b) := (sup_inf_left _ _ _).symm
        _ ≤ t := le_of_eq (by rw [MonFrame.box_inf_diamond_eq_bot hab, sup_bot_eq]))
    (fun γ δ A hne hdir ↦ by
      simp only [Finset.sup_insert]
      rw [MonFrame.box_sSup_directed hne hdir, sup_assoc, biSup_sup_of_nonempty hne]
      refine iSup₂_le fun a ha ↦ ?_
      rw [← sup_assoc]
      exact le_biSup (fun a ↦ MonFrame.box a ⊔ γ.sup MonFrame.box ⊔ δ.sup MonFrame.diamond) ha)
    (fun γ δ a b ↦ by
      simp only [Finset.sup_insert]
      exact sup_le_sup_left (sup_le_sup_right (MonFrame.diamond_le_sup a b) _) _)
    (fun γ δ a b hab ↦ by
      simp only [Finset.sup_insert]
      rw [← MonFrame.box_sup_diamond_eq_top hab]
      exact sup_le (le_sup_left.trans le_sup_left) (le_sup_left.trans le_sup_right))
    (fun γ δ A hne hdir ↦ by
      simp only [Finset.sup_insert]
      rw [MonFrame.diamond_sSup_directed hne hdir, sup_comm (γ.sup MonFrame.box),
        sup_assoc, biSup_sup_of_nonempty hne]
      refine iSup₂_le fun a ha ↦ ?_
      have hle : MonFrame.diamond a ⊔ (δ.sup MonFrame.diamond ⊔ γ.sup MonFrame.box) ≤
          γ.sup MonFrame.box ⊔ (MonFrame.diamond a ⊔ δ.sup MonFrame.diamond) :=
        le_of_eq (by ac_rfl)
      exact hle.trans (le_biSup
        (fun a ↦ γ.sup MonFrame.box ⊔ (MonFrame.diamond a ⊔ δ.sup MonFrame.diamond)) ha))

private lemma monFrameToPrimeHom_box (F : Type u) [Order.Frame F] (a : F) :
    monFrameToPrimeHom F (MonFrame.box a) = MonFramePrime.of ({a}, ∅) :=
  MonFrame.lift_box _ _ _ _ _ _ _ _ a

private lemma monFrameToPrimeHom_diamond (F : Type u) [Order.Frame F] (a : F) :
    monFrameToPrimeHom F (MonFrame.diamond a) = MonFramePrime.of (∅, {a}) :=
  MonFrame.lift_diamond _ _ _ _ _ _ _ _ a

private lemma monPrimeToFrameHom_of (F : Type u) [Order.Frame F] (p : Finset F × Finset F) :
    monPrimeToFrameHom F (MonFramePrime.of p) =
      p.1.sup MonFrame.box ⊔ p.2.sup MonFrame.diamond :=
  MonFramePrime.lift_of _ _ _ _ _ _ _ _ _ p

/-- Order isomorphism `MonFrame F ≃o MonFramePrime F` (`lem:M-prime`). -/
noncomputable def monFrameEquivPrime (F : Type u) [Order.Frame F] :
    MonFrame F ≃o MonFramePrime F :=
  let f := monFrameToPrimeHom F
  let g := monPrimeToFrameHom F
  have hgf : g.comp f = FrameHom.id (MonFrame F) := by
    apply MonFrame.ext_hom
    · intro a
      change g (f (MonFrame.box a)) = MonFrame.box a
      simp [f, g, monFrameToPrimeHom_box, monPrimeToFrameHom_of]
    · intro a
      change g (f (MonFrame.diamond a)) = MonFrame.diamond a
      simp [f, g, monFrameToPrimeHom_diamond, monPrimeToFrameHom_of]
  have hfg : f.comp g = FrameHom.id (MonFramePrime F) := by
    apply MonFramePrime.ext_hom
    rintro ⟨γ, δ⟩
    have hbox : f (γ.sup MonFrame.box) = MonFramePrime.of (γ, ∅) := by
      induction γ using Finset.induction_on with
      | empty => simp [map_bot]
      | insert a γ _ ih =>
        rw [Finset.sup_insert, map_sup, ih, show f (MonFrame.box a) = MonFramePrime.of ({a}, ∅)
          from monFrameToPrimeHom_box F a, ← MonFramePrime.of_union, Finset.singleton_union,
          Finset.empty_union]
    have hdia : f (δ.sup MonFrame.diamond) = MonFramePrime.of (∅, δ) := by
      induction δ using Finset.induction_on with
      | empty => simp [map_bot]
      | insert a δ _ ih =>
        rw [Finset.sup_insert, map_sup, ih, show f (MonFrame.diamond a) = MonFramePrime.of (∅, {a})
          from monFrameToPrimeHom_diamond F a, ← MonFramePrime.of_union, Finset.empty_union,
          Finset.singleton_union]
    change f (g (MonFramePrime.of (γ, δ))) = MonFramePrime.of (γ, δ)
    rw [show g (MonFramePrime.of (γ, δ)) = γ.sup MonFrame.box ⊔ δ.sup MonFrame.diamond
      from monPrimeToFrameHom_of F (γ, δ), map_sup, hbox, hdia, ← MonFramePrime.of_union,
      Finset.union_empty, Finset.empty_union]
  { toFun := f
    invFun := g
    left_inv := DFunLike.congr_fun hgf
    right_inv := DFunLike.congr_fun hfg
    map_rel_iff' {x y} :=
      ⟨fun hxy ↦ calc
          x = g (f x) := (DFunLike.congr_fun hgf x).symm
          _ ≤ g (f y) := OrderHomClass.mono g hxy
          _ = y := DFunLike.congr_fun hgf y,
       fun hxy ↦ OrderHomClass.mono f hxy⟩ }

@[simp]
theorem monFrameEquivPrime_box {F : Type u} [Order.Frame F] (a : F) :
    monFrameEquivPrime F (MonFrame.box a) = MonFramePrime.of ({a}, ∅) :=
  monFrameToPrimeHom_box F a

@[simp]
theorem monFrameEquivPrime_diamond {F : Type u} [Order.Frame F] (a : F) :
    monFrameEquivPrime F (MonFrame.diamond a) = MonFramePrime.of (∅, {a}) :=
  monFrameToPrimeHom_diamond F a

@[simp]
theorem monFrameEquivPrime_symm_of {F : Type u} [Order.Frame F] (γ δ : Finset F) :
    (monFrameEquivPrime F).symm (MonFramePrime.of (γ, δ)) =
      γ.sup MonFrame.box ⊔ δ.sup MonFrame.diamond :=
  monPrimeToFrameHom_of F (γ, δ)

/-! ### Compactness preservation (`thm-M-cpt`) -/

private def phi0 {F : Type u} [Order.Frame F] (p : Finset F × Finset F) : Prop :=
  ∃ c ∈ p.1, ∃ d ∈ p.2, c ⊔ d = ⊤

private lemma phi0_mono {F : Type u} [Order.Frame F] : Monotone (phi0 (F := F)) := by
  rintro ⟨γ₁, δ₁⟩ ⟨γ₂, δ₂⟩ ⟨hγ, hδ⟩ ⟨c, hc, d, hd, hcd⟩
  exact ⟨c, hγ hc, d, hδ hd, hcd⟩

private lemma ofS_mono {F : Type u} {γ₁ γ₂ δ₁ δ₂ : Finset F}
    (hγ : γ₁ ⊆ γ₂) (hδ : δ₁ ⊆ δ₂) : ofS γ₁ δ₁ ≤ ofS γ₂ δ₂ := by
  have h1 : γ₁ ∪ γ₂ = γ₂ := Finset.union_eq_right.mpr hγ
  have h2 : δ₁ ∪ δ₂ = δ₂ := Finset.union_eq_right.mpr hδ
  have hsup : ofS γ₁ δ₁ ⊔ ofS γ₂ δ₂ = ofS γ₂ δ₂ := by
    rw [← FreeSupFrame.of_sup (γ₁, δ₁) (γ₂, δ₂)]
    change ofS (γ₁ ∪ γ₂) (δ₁ ∪ δ₂) = ofS γ₂ δ₂
    rw [h1, h2]
  exact le_of_le_of_eq le_sup_left hsup

private lemma freeSupFrame_finset_sup_le {S : Type u} [SemilatticeSup S] [OrderBot S]
    {B : Set S} (G : Finset S) (hGB : (G : Set S) ⊆ B) :
    FreeSupFrame.of (G.sup id) ≤ ⨆ b ∈ B, FreeSupFrame.of b := by
  induction G using Finset.induction_on with
  | empty => simp
  | insert s G _ ih =>
    rw [Finset.sup_insert, id_eq, FreeSupFrame.of_sup]
    exact sup_le (le_biSup (fun x ↦ FreeSupFrame.of x) (hGB (Finset.mem_insert_self s G)))
      (ih (Set.Subset.trans (Finset.coe_subset.mpr (Finset.subset_insert s G)) hGB))

private lemma liftFreePreframe_biSup_of {S : Type u} [SemilatticeSup S] [OrderBot S]
    {M : Type v} [Order.Frame M] (f₀ : S → M) (hf₀ : Monotone f₀)
    {B : Set S} (hB : B.Nonempty) :
    PresentedSupFrame.liftFreePreframe f₀ hf₀ (⨆ b ∈ B, FreeSupFrame.of b) =
      ⨆ (G : Finset S) (_ : G.Nonempty) (_ : (G : Set S) ⊆ B), f₀ (G.sup id) := by
  let D : Set (FreeSupFrame S) :=
    {q | ∃ G : Finset S, G.Nonempty ∧ (G : Set S) ⊆ B ∧ q = FreeSupFrame.of (G.sup id)}
  obtain ⟨b₀, hb₀⟩ := hB
  have hD_ne : D.Nonempty := ⟨FreeSupFrame.of (({b₀} : Finset S).sup id), {b₀},
    Finset.singleton_nonempty b₀, by simpa using hb₀, rfl⟩
  have hD_dir : DirectedOn (· ≤ ·) D := by
    rintro _ ⟨G₁, hG₁ne, hG₁B, rfl⟩ _ ⟨G₂, hG₂ne, hG₂B, rfl⟩
    refine ⟨FreeSupFrame.of ((G₁ ∪ G₂).sup id),
      ⟨G₁ ∪ G₂, hG₁ne.mono Finset.subset_union_left, ?_, rfl⟩, ?_, ?_⟩
    · rw [Finset.coe_union]; exact Set.union_subset hG₁B hG₂B
    · rw [Finset.sup_union, FreeSupFrame.of_sup]; exact le_sup_left
    · rw [Finset.sup_union, FreeSupFrame.of_sup]; exact le_sup_right
  have hsSup : sSup D = ⨆ b ∈ B, FreeSupFrame.of b := by
    refine le_antisymm (sSup_le ?_) (iSup₂_le fun b hb ↦ ?_)
    · rintro _ ⟨G, _, hGB, rfl⟩
      exact freeSupFrame_finset_sup_le G hGB
    · exact le_sSup ⟨{b}, Finset.singleton_nonempty b, by simpa using hb, by simp⟩
  rw [← hsSup, (PresentedSupFrame.liftFreePreframe f₀ hf₀).map_directed_sSup hD_ne hD_dir]
  refine le_antisymm (sSup_le ?_) (iSup₂_le fun G hGne ↦ iSup_le fun hGB ↦ ?_)
  · rintro _ ⟨_, ⟨G, hGne, hGB, rfl⟩, rfl⟩
    rw [PresentedSupFrame.liftFreePreframe_of]
    exact le_iSup₂_of_le G hGne (le_iSup (fun _ ↦ f₀ (G.sup id)) hGB)
  · rw [← PresentedSupFrame.liftFreePreframe_of f₀ hf₀ (G.sup id)]
    exact le_sSup ⟨FreeSupFrame.of (G.sup id), ⟨G, hGne, hGB, rfl⟩, rfl⟩

private lemma finset_sup_prod_snd_eq {F : Type u} {G : Finset (Finset F × Finset F)}
    (hG : G.Nonempty) (δ : Finset F) (h : ∀ s ∈ G, s.2 = δ) :
    (G.sup id).2 = δ := by
  induction hG using Finset.Nonempty.cons_induction with
  | singleton s => simp [h s (Finset.mem_singleton_self s)]
  | cons s G hs hGne ih =>
    rw [Finset.sup_cons, id_eq]
    have hs2 : s.2 = δ := h s (Finset.mem_cons_self s G)
    have hG2 : (G.sup id).2 = δ := ih fun t ht ↦ h t (Finset.mem_cons_of_mem ht)
    change s.2 ∪ (G.sup id).2 = δ
    rw [hs2, hG2, Finset.union_self]

private lemma finset_sup_prod_fst_eq {F : Type u} {G : Finset (Finset F × Finset F)}
    (hG : G.Nonempty) (γ : Finset F) (h : ∀ s ∈ G, s.1 = γ) :
    (G.sup id).1 = γ := by
  induction hG using Finset.Nonempty.cons_induction with
  | singleton s => simp [h s (Finset.mem_singleton_self s)]
  | cons s G hs hGne ih =>
    rw [Finset.sup_cons, id_eq]
    have hs1 : s.1 = γ := h s (Finset.mem_cons_self s G)
    have hG1 : (G.sup id).1 = γ := ih fun t ht ↦ h t (Finset.mem_cons_of_mem ht)
    change s.1 ∪ (G.sup id).1 = γ
    rw [hs1, hG1, Finset.union_self]

private lemma mem_finset_sup_prod_fst {F : Type u} {G : Finset (Finset F × Finset F)} {c : F}
    (hc : c ∈ (G.sup id).1) : ∃ s ∈ G, c ∈ s.1 := by
  induction G using Finset.induction_on with
  | empty => simp at hc
  | insert s G _ ih =>
    rw [Finset.sup_insert, id_eq] at hc
    rcases Finset.mem_union.mp hc with hcs | hcG
    · exact ⟨s, Finset.mem_insert_self s G, hcs⟩
    · obtain ⟨t, htG, hct⟩ := ih hcG
      exact ⟨t, Finset.mem_insert_of_mem htG, hct⟩

private lemma mem_finset_sup_prod_snd {F : Type u} {G : Finset (Finset F × Finset F)} {d : F}
    (hd : d ∈ (G.sup id).2) : ∃ s ∈ G, d ∈ s.2 := by
  induction G using Finset.induction_on with
  | empty => simp at hd
  | insert s G _ ih =>
    rw [Finset.sup_insert, id_eq] at hd
    rcases Finset.mem_union.mp hd with hds | hdG
    · exact ⟨s, Finset.mem_insert_self s G, hds⟩
    · obtain ⟨t, htG, hdt⟩ := ih hdG
      exact ⟨t, Finset.mem_insert_of_mem htG, hdt⟩

private lemma exists_sup_eq_top_of_sSup_directed {F : Type u} [Order.Frame F]
    [Order.IsCompactFrame F] {A : Set F} (hne : A.Nonempty) (hdir : DirectedOn (· ≤ ·) A)
    {d : F} (hd : sSup A ⊔ d = ⊤) : ∃ a ∈ A, a ⊔ d = ⊤ := by
  let S : Set F := (· ⊔ d) '' A
  have hSne : S.Nonempty := hne.image _
  have hSdir : DirectedOn (· ≤ ·) S := hdir.mono_comp fun _ _ h ↦ sup_le_sup_right h d
  have hStop : ⊤ ≤ sSup S := by
    rw [← hd]
    obtain ⟨a₀, ha₀⟩ := hne
    exact sup_le (sSup_le fun a ha ↦ le_sup_left.trans (le_sSup ⟨a, ha, rfl⟩))
      (le_sup_right.trans (le_sSup ⟨a₀, ha₀, rfl⟩))
  have hcomp : IsCompactElement (⊤ : F) := Order.isCompactFrame_iff.mp inferInstance
  obtain ⟨_, ⟨a, ha, rfl⟩, ha_top⟩ := hcomp S (sSup S) hSne hSdir (isLUB_sSup S) hStop
  exact ⟨a, ha, top_unique ha_top⟩

private lemma exists_left_sup_eq_top_of_sSup_directed {F : Type u} [Order.Frame F]
    [Order.IsCompactFrame F] {A : Set F} (hne : A.Nonempty) (hdir : DirectedOn (· ≤ ·) A)
    {c : F} (hc : c ⊔ sSup A = ⊤) : ∃ a ∈ A, c ⊔ a = ⊤ := by
  rw [sup_comm] at hc
  obtain ⟨a, ha, h⟩ := exists_sup_eq_top_of_sSup_directed hne hdir hc
  exact ⟨a, ha, sup_comm a c ▸ h⟩

private lemma phi0_respects_monPrimeRel {F : Type u} [Order.Frame F] [Order.IsCompactFrame F] :
    ∀ p ∈ monPrimeRel F,
      PresentedSupFrame.liftFreePreframe (phi0 (F := F)) phi0_mono p.1 =
      PresentedSupFrame.liftFreePreframe (phi0 (F := F)) phi0_mono p.2 := by
  let ψ := PresentedSupFrame.liftFreePreframe (phi0 (F := F)) phi0_mono
  intro p hp
  rcases hp with ⟨γ, δ, a, b⟩ | ⟨γ, δ, a, b, hab⟩ | ⟨γ, δ, A, hne, hdir⟩ |
    ⟨γ, δ, a, b⟩ | ⟨γ, δ, a, b, hab⟩ | ⟨γ, δ, A, hne, hdir⟩
  · change ψ (FreeSupFrame.of (insert (a ⊓ b) γ, δ) ⊔ FreeSupFrame.of (insert a γ, δ)) =
      ψ (FreeSupFrame.of (insert a γ, δ))
    rw [← FreeSupFrame.of_sup, PresentedSupFrame.liftFreePreframe_of,
      PresentedSupFrame.liftFreePreframe_of]
    apply propext
    refine ⟨fun ⟨c, hc, d, hd, hcd⟩ ↦ ?_, fun ⟨c, hc, d, hd, hcd⟩ ↦ ?_⟩
    · simp only [Prod.fst_sup, Prod.snd_sup, Finset.union_self] at hc hd
      rcases Finset.mem_union.mp hc with hc1 | hc2
      · rcases Finset.mem_insert.mp hc1 with hcab | hcγ
        · rw [hcab] at hcd
          exact ⟨a, Finset.mem_insert_self a γ, d, hd,
            top_unique (hcd ▸ sup_le_sup_right inf_le_left d)⟩
        · exact ⟨c, Finset.mem_insert_of_mem hcγ, d, hd, hcd⟩
      · exact ⟨c, hc2, d, hd, hcd⟩
    · dsimp only [phi0]
      simp only [Prod.fst_sup, Prod.snd_sup, Finset.union_self]
      exact ⟨c, Finset.mem_union_right _ hc, d, hd, hcd⟩
  · change ψ ((ofS (insert a γ) δ ⊓ ofS γ (insert b δ)) ⊔ ofS γ δ) = ψ (ofS γ δ)
    have hle : ofS γ δ ≤ ofS (insert a γ) δ ⊓ ofS γ (insert b δ) :=
      le_inf (ofS_mono (Finset.subset_insert a γ) le_rfl)
        (ofS_mono le_rfl (Finset.subset_insert b δ))
    rw [sup_eq_left.mpr hle, map_inf,
      PresentedSupFrame.liftFreePreframe_of, PresentedSupFrame.liftFreePreframe_of,
      PresentedSupFrame.liftFreePreframe_of]
    apply propext
    refine ⟨fun ⟨⟨c₁, hc₁, d₁, hd₁, h1⟩, ⟨c₂, hc₂, d₂, hd₂, h2⟩⟩ ↦ ?_,
      fun ⟨c, hc, d, hd, h⟩ ↦ ⟨⟨c, Finset.mem_insert_of_mem hc, d, hd, h⟩,
        ⟨c, hc, d, Finset.mem_insert_of_mem hd, h⟩⟩⟩
    rcases Finset.mem_insert.mp hc₁ with hca | hc₁γ
    · rcases Finset.mem_insert.mp hd₂ with hdb | hd₂δ
      · rw [hca] at h1
        rw [hdb] at h2
        refine ⟨c₂, hc₂, d₁, hd₁, top_unique ?_⟩
        calc (⊤ : F) = (a ⊔ d₁) ⊓ (c₂ ⊔ b) := by rw [h1, h2, top_inf_eq]
          _ ≤ (c₂ ⊔ d₁ ⊔ a) ⊓ (c₂ ⊔ d₁ ⊔ b) :=
            inf_le_inf (sup_le le_sup_right (le_sup_right.trans le_sup_left))
              (sup_le (le_sup_left.trans le_sup_left) le_sup_right)
          _ = (c₂ ⊔ d₁) ⊔ (a ⊓ b) := (sup_inf_left _ _ _).symm
          _ = c₂ ⊔ d₁ := by rw [hab, sup_bot_eq]
      · exact ⟨c₂, hc₂, d₂, hd₂δ, h2⟩
    · exact ⟨c₁, hc₁γ, d₁, hd₁, h1⟩
  · let B₁ : Set (Finset F × Finset F) :=
      insert (insert (sSup A) γ, δ) ((fun a ↦ (insert a γ, δ)) '' A)
    let B₂ : Set (Finset F × Finset F) := (fun a ↦ (insert a γ, δ)) '' A
    have hB₁_ne : B₁.Nonempty := ⟨(insert (sSup A) γ, δ), Set.mem_insert _ _⟩
    have hB₂_ne : B₂.Nonempty := hne.image _
    have hL : ofS (insert (sSup A) γ) δ ⊔ ⨆ a ∈ A, ofS (insert a γ) δ =
        ⨆ s ∈ B₁, FreeSupFrame.of s := by
      simp only [B₁, iSup_insert, iSup_image]
    have hR : ⨆ a ∈ A, ofS (insert a γ) δ = ⨆ s ∈ B₂, FreeSupFrame.of s := by
      simp only [B₂, iSup_image]
    change ψ (ofS (insert (sSup A) γ) δ ⊔ ⨆ a ∈ A, ofS (insert a γ) δ) =
      ψ (⨆ a ∈ A, ofS (insert a γ) δ)
    rw [hL, hR, liftFreePreframe_biSup_of _ _ hB₁_ne, liftFreePreframe_biSup_of _ _ hB₂_ne]
    apply propext
    simp only [iSup_Prop_eq]
    refine ⟨?_, fun ⟨G, hGne, hGB, hphi⟩ ↦ ⟨G, hGne, hGB.trans (Set.subset_insert _ _), hphi⟩⟩
    rintro ⟨G, hGne, hGB, c, hc, d, hd, hcd⟩
    have hsnd : (G.sup id).2 = δ := finset_sup_prod_snd_eq hGne δ fun s hs ↦ by
      rcases hGB hs with rfl | ⟨_, _, rfl⟩ <;> rfl
    rw [hsnd] at hd
    obtain ⟨s, hsG, hcs⟩ := mem_finset_sup_prod_fst hc
    have hex : ∃ a ∈ A, phi0 (insert a γ, δ) := by
      rcases hGB hsG with rfl | ⟨a, haA, rfl⟩
      · rcases Finset.mem_insert.mp hcs with hcsup | hcγ
        · rw [hcsup] at hcd
          obtain ⟨a, haA, had⟩ := exists_sup_eq_top_of_sSup_directed hne hdir hcd
          exact ⟨a, haA, a, Finset.mem_insert_self a γ, d, hd, had⟩
        · obtain ⟨a₀, ha₀⟩ := hne
          exact ⟨a₀, ha₀, c, Finset.mem_insert_of_mem hcγ, d, hd, hcd⟩
      · exact ⟨a, haA, c, hcs, d, hd, hcd⟩
    obtain ⟨a, haA, hphi⟩ := hex
    exact ⟨{(insert a γ, δ)}, Finset.singleton_nonempty _,
      by simpa [B₂] using ⟨a, haA, rfl⟩, by simpa using hphi⟩
  · change ψ (FreeSupFrame.of (γ, insert a δ) ⊔ FreeSupFrame.of (γ, insert (a ⊔ b) δ)) =
      ψ (FreeSupFrame.of (γ, insert (a ⊔ b) δ))
    rw [← FreeSupFrame.of_sup, PresentedSupFrame.liftFreePreframe_of,
      PresentedSupFrame.liftFreePreframe_of]
    apply propext
    refine ⟨fun ⟨c, hc, d, hd, hcd⟩ ↦ ?_, fun ⟨c, hc, d, hd, hcd⟩ ↦ ?_⟩
    · simp only [Prod.fst_sup, Prod.snd_sup, Finset.union_self] at hc hd
      rcases Finset.mem_union.mp hd with hd1 | hd2
      · rcases Finset.mem_insert.mp hd1 with hda | hdδ
        · rw [hda] at hcd
          exact ⟨c, hc, a ⊔ b, Finset.mem_insert_self _ δ,
            top_unique (hcd ▸ sup_le_sup_left le_sup_left c)⟩
        · exact ⟨c, hc, d, Finset.mem_insert_of_mem hdδ, hcd⟩
      · exact ⟨c, hc, d, hd2, hcd⟩
    · dsimp only [phi0]
      simp only [Prod.fst_sup, Prod.snd_sup, Finset.union_self]
      exact ⟨c, hc, d, Finset.mem_union_right _ hd, hcd⟩
  · change ψ ⊤ = ψ (FreeSupFrame.of (insert a γ, insert b δ))
    rw [map_top, PresentedSupFrame.liftFreePreframe_of]
    exact propext ⟨fun _ ↦ ⟨a, Finset.mem_insert_self a γ, b, Finset.mem_insert_self b δ, hab⟩,
      fun _ ↦ trivial⟩
  · let B₁ : Set (Finset F × Finset F) :=
      insert (γ, insert (sSup A) δ) ((fun a ↦ (γ, insert a δ)) '' A)
    let B₂ : Set (Finset F × Finset F) := (fun a ↦ (γ, insert a δ)) '' A
    have hB₁_ne : B₁.Nonempty := ⟨(γ, insert (sSup A) δ), Set.mem_insert _ _⟩
    have hB₂_ne : B₂.Nonempty := hne.image _
    have hL : ofS γ (insert (sSup A) δ) ⊔ ⨆ a ∈ A, ofS γ (insert a δ) =
        ⨆ s ∈ B₁, FreeSupFrame.of s := by
      simp only [B₁, iSup_insert, iSup_image]
    have hR : ⨆ a ∈ A, ofS γ (insert a δ) = ⨆ s ∈ B₂, FreeSupFrame.of s := by
      simp only [B₂, iSup_image]
    change ψ (ofS γ (insert (sSup A) δ) ⊔ ⨆ a ∈ A, ofS γ (insert a δ)) =
      ψ (⨆ a ∈ A, ofS γ (insert a δ))
    rw [hL, hR, liftFreePreframe_biSup_of _ _ hB₁_ne, liftFreePreframe_biSup_of _ _ hB₂_ne]
    apply propext
    simp only [iSup_Prop_eq]
    refine ⟨?_, fun ⟨G, hGne, hGB, hphi⟩ ↦ ⟨G, hGne, hGB.trans (Set.subset_insert _ _), hphi⟩⟩
    rintro ⟨G, hGne, hGB, c, hc, d, hd, hcd⟩
    have hfst : (G.sup id).1 = γ := finset_sup_prod_fst_eq hGne γ fun s hs ↦ by
      rcases hGB hs with rfl | ⟨_, _, rfl⟩ <;> rfl
    rw [hfst] at hc
    obtain ⟨s, hsG, hds⟩ := mem_finset_sup_prod_snd hd
    have hex : ∃ a ∈ A, phi0 (γ, insert a δ) := by
      rcases hGB hsG with rfl | ⟨a, haA, rfl⟩
      · rcases Finset.mem_insert.mp hds with hdsup | hdδ
        · rw [hdsup] at hcd
          obtain ⟨a, haA, hca⟩ := exists_left_sup_eq_top_of_sSup_directed hne hdir hcd
          exact ⟨a, haA, c, hc, a, Finset.mem_insert_self a δ, hca⟩
        · obtain ⟨a₀, ha₀⟩ := hne
          exact ⟨a₀, ha₀, c, hc, d, Finset.mem_insert_of_mem hdδ, hcd⟩
      · exact ⟨a, haA, c, hc, d, hds, hcd⟩
    obtain ⟨a, haA, hphi⟩ := hex
    exact ⟨{(γ, insert a δ)}, Finset.singleton_nonempty _,
      by simpa [B₂] using ⟨a, haA, rfl⟩, by simpa using hphi⟩

private noncomputable def phiPreframeHom (F : Type u) [Order.Frame F] [Order.IsCompactFrame F] :
    Order.PreframeMorphism (MonFramePrime F) Prop :=
  PresentedSupFrame.liftPreframe (monPrimeRel F) (monPrimeRel_stable F)
    (phi0 (F := F)) phi0_mono phi0_respects_monPrimeRel

private lemma phiPreframeHom_of {F : Type u} [Order.Frame F] [Order.IsCompactFrame F]
    (p : Finset F × Finset F) :
    phiPreframeHom F (MonFramePrime.of p) = phi0 p :=
  PresentedSupFrame.liftPreframe_of (monPrimeRel F) (monPrimeRel_stable F)
    (phi0 (F := F)) phi0_mono phi0_respects_monPrimeRel p

private lemma phiPreframeHom_imp_top_le {F : Type u} [Order.Frame F] [Order.IsCompactFrame F]
    {x : MonFramePrime F} (hx : phiPreframeHom F x) : ⊤ ≤ x := by
  let φ := phiPreframeHom F
  let mkHomR := PresentedSupFrame.mkHom (monPrimeRel F)
  obtain ⟨I, rfl⟩ := PresentedSupFrame.mkHom_surjective (monPrimeRel F) x
  let k : Order.PreframeMorphism (FreeSupFrame (Finset F × Finset F)) Prop :=
    φ.comp mkHomR.toPreframeMorphism
  let D : Set (FreeSupFrame (Finset F × Finset F)) :=
    (Order.Ideal.principal : FreeBoundedDistrib (Finset F × Finset F) →
      FreeSupFrame (Finset F × Finset F)) '' (I : Set (FreeBoundedDistrib (Finset F × Finset F)))
  have hD_ne : D.Nonempty := ⟨Order.Ideal.principal ⊥, ⊥, I.bot_mem, rfl⟩
  have hD_dir : DirectedOn (· ≤ ·) D := by
    rintro _ ⟨d₁, hd₁, rfl⟩ _ ⟨d₂, hd₂, rfl⟩
    exact ⟨Order.Ideal.principal (d₁ ⊔ d₂), ⟨d₁ ⊔ d₂, Order.Ideal.sup_mem hd₁ hd₂, rfl⟩,
      by simp [le_sup_left], by simp [le_sup_right]⟩
  have hI_sup : sSup D = I := le_antisymm
    (sSup_le fun _ ⟨d, hd, heq⟩ ↦ heq ▸ Order.Ideal.principal_le_iff.mpr hd)
    fun d hd ↦ Order.Ideal.principal_le_iff.mp (le_sSup ⟨d, hd, rfl⟩)
  have hkI : k I := hx
  rw [← hI_sup, k.map_directed_sSup hD_ne hD_dir, sSup_Prop_eq] at hkI
  obtain ⟨_, ⟨_, ⟨d, hdI, rfl⟩, rfl⟩, hkd⟩ := hkI
  induction d using FreeBoundedDistrib.ind with
  | h K =>
    rw [FreeSupFrame.principal_mkFinset_eq_finset_inf] at hkd
    have hK_top : ∀ s ∈ K, phi0 s := by
      intro s hs
      have hle : K.inf FreeSupFrame.of ≤ FreeSupFrame.of s := Finset.inf_le hs
      have hks : k (FreeSupFrame.of s) := (OrderHomClass.mono k hle) hkd
      change φ (MonFramePrime.of s) at hks
      rwa [phiPreframeHom_of] at hks
    have hK_one : K.inf (fun s ↦ MonFramePrime.of s) = (⊤ : MonFramePrime F) := by
      rw [← Finset.inf_top (s := K)]
      exact Finset.inf_congr rfl fun s hs ↦ MonFramePrime.of_eq_top_of_exists (hK_top s hs)
    have hprinc : Order.Ideal.principal (FreeBoundedDistrib.mkFinset K) ≤ I :=
      Order.Ideal.principal_le_iff.mpr hdI
    have hm_le : (mkHomR (Order.Ideal.principal (FreeBoundedDistrib.mkFinset K)) :
        MonFramePrime F) ≤ mkHomR I :=
      OrderHomClass.mono mkHomR hprinc
    rw [FreeSupFrame.principal_mkFinset_eq_finset_inf, map_finset_inf] at hm_le
    change K.inf (fun s ↦ MonFramePrime.of s) ≤ mkHomR I at hm_le
    rwa [hK_one] at hm_le

private lemma isCompactFrame_monFramePrime {F : Type u} [Order.Frame F] [Order.IsCompactFrame F] :
    Order.IsCompactFrame (MonFramePrime F) := by
  rw [Order.isCompactFrame_iff]
  intro D u hne hdir hlub hu
  have hD : sSup D = ⊤ := top_unique (hlub.sSup_eq ▸ hu)
  have hphi : phiPreframeHom F (sSup D) := by rw [hD, map_top]; trivial
  rw [(phiPreframeHom F).map_directed_sSup hne hdir, sSup_Prop_eq] at hphi
  obtain ⟨_, ⟨x, hxD, rfl⟩, hxphi⟩ := hphi
  exact ⟨x, hxD, phiPreframeHom_imp_top_le hxphi⟩

end MonPrimePrivate

/-- Preservation of frame compactness by `MonFrame` (`thm-M-cpt`). -/
instance MonFrame.instIsCompactFrame {F : Type u} [Order.Frame F] [Order.IsCompactFrame F] :
    Order.IsCompactFrame (MonFrame F) :=
  let _ : Order.IsCompactFrame (MonFramePrime F) := isCompactFrame_monFramePrime
  Order.IsCompactFrame.of_orderIso (monFrameEquivPrime F).symm

/-! ### Counterexamples to the source generator condition `phiOrig` (`thm-M-cpt`) -/

section PhiOrigCounterexamples

/-- The generator predicate `∃ c ∈ γ, c ⊔ sSup δ = ⊤` from the proof of `thm-M-cpt` in
`cgl-lmcs-revision1.tex` (`L1269-1275`). -/
def phiOrig {F : Type*} [Order.Frame F] (γ δ : Finset F) : Prop :=
  ∃ c ∈ γ, c ⊔ sSup (δ : Set F) = ⊤

/-- Unfolding characterization of `phiOrig`. -/
theorem phiOrig_iff {F : Type*} [Order.Frame F] (γ δ : Finset F) :
    phiOrig γ δ ↔ ∃ c ∈ γ, c ⊔ sSup (δ : Set F) = ⊤ := Iff.rfl

private lemma of_singleton_top_empty_lt_top (X : Type u) [TopologicalSpace X] :
    MonFramePrime.of ({⊤}, ∅) < (⊤ : MonFramePrime (Opens X)) := by
  refine lt_top_iff_ne_top.mpr fun heq ↦ ?_
  let h : FrameHom (MonFrame (Opens X)) Prop :=
    MonFrame.lift (fun _ ↦ False) (fun _ ↦ True)
      (fun _ _ ↦ le_rfl)
      (fun _ _ _ ↦ by simp)
      (fun _ _ _ ↦ by simp)
      (fun _ _ ↦ le_rfl)
      (fun _ _ _ ↦ by simp)
      (fun _ hne _ ↦ by
        obtain ⟨a, ha⟩ := hne
        exact (eq_true (le_biSup (fun _ ↦ True) ha trivial)).symm)
  have h1 : h ((monFrameEquivPrime (Opens X)).symm (MonFramePrime.of ({⊤}, ∅))) = h ⊤ := by
    rw [heq, (monFrameEquivPrime (Opens X)).symm.map_top]
  rw [monFrameEquivPrime_symm_of, Finset.sup_singleton, Finset.sup_empty, sup_bot_eq,
    MonFrame.lift_box, map_top] at h1
  exact False.elim (h1.mpr trivial)

/-- Counterexample for empty `δ`: on the compact regular frame `Opens PUnit`,
`phiOrig {⊤} ∅` holds (contradicting `(in particular δ ≠ ∅)` at `L1334-1335`), yet
`MonFramePrime.of ({⊤}, ∅) < ⊤`. -/
theorem erratum_phiOrig_empty_delta_counterexample :
    Order.IsCompactFrame (Opens PUnit) ∧
      Order.IsRegularFrame (Opens PUnit) ∧
      phiOrig ({⊤} : Finset (Opens PUnit)) ∅ ∧
      MonFramePrime.of ({⊤}, ∅) < (⊤ : MonFramePrime (Opens PUnit)) :=
  ⟨TopologicalSpace.Opens.isCompactFrame_iff_compactSpace.mpr inferInstance,
    TopologicalSpace.Opens.isRegularFrame_iff_regularSpace.mpr inferInstance,
    ⟨⊤, Finset.mem_singleton_self ⊤, by simp⟩, of_singleton_top_empty_lt_top PUnit⟩

/-- Counterexample for empty `δ` on nontrivial `Bool`: on the discrete compact regular frame
`Opens Bool` (4 elements), `phiOrig {⊤} ∅` holds, yet `MonFramePrime.of ({⊤}, ∅) < ⊤`. -/
theorem erratum_phiOrig_empty_delta_bool_counterexample :
    Nontrivial Bool ∧
      Order.IsCompactFrame (Opens Bool) ∧
      Order.IsRegularFrame (Opens Bool) ∧
      phiOrig ({⊤} : Finset (Opens Bool)) ∅ ∧
      MonFramePrime.of ({⊤}, ∅) < (⊤ : MonFramePrime (Opens Bool)) :=
  ⟨inferInstance,
    TopologicalSpace.Opens.isCompactFrame_iff_compactSpace.mpr inferInstance,
    TopologicalSpace.Opens.isRegularFrame_iff_regularSpace.mpr inferInstance,
    ⟨⊤, Finset.mem_singleton_self ⊤, by simp⟩, of_singleton_top_empty_lt_top Bool⟩

/-- Counterexample for `|δ| = 2`: on the discrete compact regular frame `Opens (Fin 3)`, taking
`γ = {{0}}` and `δ = {{1}, {2}}` (so `δ ≠ ∅`), `phiOrig γ δ` holds, yet
`MonFramePrime.of (γ, δ) < ⊤`, refuting the adjunction inequality `!(φ(γ, δ)) ≤ (γ, δ)`. -/
theorem erratum_phiOrig_multi_delta_counterexample :
    let _ : TopologicalSpace (Fin 3) := ⊥
    let u0 : Opens (Fin 3) := ⟨{0}, isOpen_discrete _⟩
    let u1 : Opens (Fin 3) := ⟨{1}, isOpen_discrete _⟩
    let u2 : Opens (Fin 3) := ⟨{2}, isOpen_discrete _⟩
    have h12 : u1 ∉ ({u2} : Finset (Opens (Fin 3))) := fun h ↦ by
      have heq : u1 = u2 := Finset.mem_singleton.mp h
      have hmem : (1 : Fin 3) ∈ u2 := heq ▸ (Set.mem_singleton (1 : Fin 3))
      simp [u2] at hmem
    let γ : Finset (Opens (Fin 3)) := {u0}
    let δ : Finset (Opens (Fin 3)) := Finset.cons u1 {u2} h12
    Order.IsCompactFrame (Opens (Fin 3)) ∧
      Order.IsRegularFrame (Opens (Fin 3)) ∧
      phiOrig γ δ ∧
      MonFramePrime.of (γ, δ) < (⊤ : MonFramePrime (Opens (Fin 3))) := by
  let _ : TopologicalSpace (Fin 3) := ⊥
  let u0 : Opens (Fin 3) := ⟨{0}, isOpen_discrete _⟩
  let u1 : Opens (Fin 3) := ⟨{1}, isOpen_discrete _⟩
  let u2 : Opens (Fin 3) := ⟨{2}, isOpen_discrete _⟩
  have h12 : u1 ∉ ({u2} : Finset (Opens (Fin 3))) := fun h ↦ by
    have heq : u1 = u2 := Finset.mem_singleton.mp h
    have hmem : (1 : Fin 3) ∈ u2 := heq ▸ (Set.mem_singleton (1 : Fin 3))
    simp [u2] at hmem
  let γ : Finset (Opens (Fin 3)) := {u0}
  let δ : Finset (Opens (Fin 3)) := Finset.cons u1 {u2} h12
  refine ⟨TopologicalSpace.Opens.isCompactFrame_iff_compactSpace.mpr inferInstance,
    TopologicalSpace.Opens.isRegularFrame_iff_regularSpace.mpr inferInstance,
    ⟨u0, Finset.mem_singleton_self u0, ?_⟩, lt_top_iff_ne_top.mpr fun heq ↦ ?_⟩
  · apply Opens.ext
    ext i
    simp only [Opens.coe_sup, Opens.coe_top, Set.mem_univ, iff_true, Finset.coe_cons, sSup_insert]
    fin_cases i <;> simp [u0]
  · let W : Set (Fin 3) → Prop := fun U ↦
      ((0 : Fin 3) ∈ U ∧ (1 : Fin 3) ∈ U) ∨ ((0 : Fin 3) ∈ U ∧ (2 : Fin 3) ∈ U)
    have hW_mono : ∀ {U V : Set (Fin 3)}, U ⊆ V → W U → W V := by
      rintro U V hUV (⟨h0, h1⟩ | ⟨h0, h2⟩)
      · exact Or.inl ⟨hUV h0, hUV h1⟩
      · exact Or.inr ⟨hUV h0, hUV h2⟩
    let h : FrameHom (MonFrame (Opens (Fin 3))) Prop :=
      MonFrame.lift (fun U ↦ W (U : Set (Fin 3))) (fun U ↦ ¬ W (U : Set (Fin 3))ᶜ)
        (fun _ _ hUV ↦ hW_mono Set.inter_subset_left hUV)
        (fun U V hUV ↦ by
          apply eq_false
          rintro ⟨hWU, hnWV⟩
          have hsub : (U : Set (Fin 3)) ⊆ (V : Set (Fin 3))ᶜ := fun x hxU hxV ↦ by
            have hmem : x ∈ U ⊓ V := ⟨hxU, hxV⟩
            rw [hUV] at hmem
            exact hmem
          exact hnWV (hW_mono hsub hWU))
        (fun A _ hdir ↦ by
          apply propext
          refine ⟨fun hW ↦ ?_, ?_⟩
          · rcases hW with ⟨h0, h1⟩ | ⟨h0, h2⟩
            · obtain ⟨U₀, hU₀, h0U⟩ := Opens.mem_sSup.mp h0
              obtain ⟨U₁, hU₁, h1U⟩ := Opens.mem_sSup.mp h1
              obtain ⟨U, hUA, hU₀U, hU₁U⟩ := hdir U₀ hU₀ U₁ hU₁
              exact le_biSup (fun U : Opens (Fin 3) ↦ W (U : Set (Fin 3))) hUA
                (Or.inl ⟨hU₀U h0U, hU₁U h1U⟩)
            · obtain ⟨U₀, hU₀, h0U⟩ := Opens.mem_sSup.mp h0
              obtain ⟨U₂, hU₂, h2U⟩ := Opens.mem_sSup.mp h2
              obtain ⟨U, hUA, hU₀U, hU₂U⟩ := hdir U₀ hU₀ U₂ hU₂
              exact le_biSup (fun U : Opens (Fin 3) ↦ W (U : Set (Fin 3))) hUA
                (Or.inr ⟨hU₀U h0U, hU₂U h2U⟩)
          · simp only [iSup_Prop_eq]
            rintro ⟨U, hUA, hWU⟩
            exact hW_mono (SetLike.coe_subset_coe.mpr (le_sSup hUA)) hWU)
        (fun _ _ hU hV ↦ hU (hW_mono (Set.compl_subset_compl.mpr Set.subset_union_left) hV))
        (fun U V hUV ↦ by
          classical
          apply propext
          refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
          by_cases hV : W (V : Set (Fin 3))ᶜ
          · refine Or.inl (hW_mono (fun x hx ↦ ?_) hV)
            have hxUV : x ∈ U ⊔ V := by
              have : (U ⊔ V : Opens (Fin 3)) = ⊤ := hUV
              rw [this]; trivial
            exact hxUV.resolve_right hx
          · exact Or.inr hV)
        (fun A _ hdir ↦ by
          apply propext
          simp only [iSup_Prop_eq]
          refine ⟨fun hn ↦ ?_, fun ⟨U, hUA, hnU⟩ hW ↦
            hnU (hW_mono (Set.compl_subset_compl.mpr (SetLike.coe_subset_coe.mpr (le_sSup hUA)))
              hW)⟩
          by_contra! hall
          apply hn
          have h0 : (0 : Fin 3) ∉ (sSup A : Opens (Fin 3)) := by
            intro h0
            obtain ⟨U, hUA, h0U⟩ := Opens.mem_sSup.mp h0
            rcases hall U hUA with ⟨h0', _⟩ | ⟨h0', _⟩ <;> exact h0' h0U
          have h12not : ¬ ((1 : Fin 3) ∈ (sSup A : Opens (Fin 3)) ∧
              (2 : Fin 3) ∈ (sSup A : Opens (Fin 3))) := by
            rintro ⟨h1, h2⟩
            obtain ⟨U₁, hU₁, h1U⟩ := Opens.mem_sSup.mp h1
            obtain ⟨U₂, hU₂, h2U⟩ := Opens.mem_sSup.mp h2
            obtain ⟨U, hUA, hU₁U, hU₂U⟩ := hdir U₁ hU₁ U₂ hU₂
            rcases hall U hUA with ⟨_, h1'⟩ | ⟨_, h2'⟩
            · exact h1' (hU₁U h1U)
            · exact h2' (hU₂U h2U)
          rcases not_and_or.mp h12not with h1 | h2
          · exact Or.inl ⟨h0, h1⟩
          · exact Or.inr ⟨h0, h2⟩)
    have htop :
        h ((monFrameEquivPrime (Opens (Fin 3))).symm (MonFramePrime.of (γ, δ))) = h ⊤ := by
      rw [heq, (monFrameEquivPrime (Opens (Fin 3))).symm.map_top]
    rw [monFrameEquivPrime_symm_of, map_sup, map_top] at htop
    have hγf : h (γ.sup MonFrame.box) = False := by
      simp only [γ, Finset.sup_singleton]
      dsimp only [h]
      rw [MonFrame.lift_box]
      exact eq_false (fun hW ↦ by rcases hW with ⟨_, h⟩ | ⟨_, h⟩ <;> simp [u0] at h)
    have hδf : h (δ.sup MonFrame.diamond) = False := by
      simp only [δ, Finset.sup_cons, Finset.sup_singleton, map_sup]
      dsimp only [h]
      rw [MonFrame.lift_diamond, MonFrame.lift_diamond]
      have hu1 : (¬ W (u1 : Set (Fin 3))ᶜ) = False := eq_false (by simp [W, u1])
      have hu2 : (¬ W (u2 : Set (Fin 3))ᶜ) = False := eq_false (by simp [W, u2])
      simp [hu1, hu2]
    simp [hγf, hδf] at htop

end PhiOrigCounterexamples

/-! ### Restriction to compact regular frames `KRFrmCat` -/

section KRFrmRestriction

/-- Restriction of `monFrameFunctor` to the full subcategory `Locale.KRFrmCat` of compact regular
frames. -/
@[expose] noncomputable def monKRFrmFunctor : Locale.KRFrmCat.{u} ⥤ Locale.KRFrmCat.{u} where
  obj L :=
    let _ := L.property.1
    let _ := L.property.2
    ⟨monFrameFunctor.obj L.obj, MonFrame.instIsCompactFrame, MonFrame.instIsRegularFrame⟩
  map f := ObjectProperty.homMk (monFrameFunctor.map f.hom)
  map_id L := by
    apply ObjectProperty.hom_ext
    exact monFrameFunctor.map_id L.obj
  map_comp f g := by
    apply ObjectProperty.hom_ext
    exact monFrameFunctor.map_comp f.hom g.hom

@[simp]
theorem monKRFrmFunctor_obj_obj (L : Locale.KRFrmCat.{u}) :
    (monKRFrmFunctor.obj L).obj = Frm.of (MonFrame L.obj) := rfl

@[simp]
theorem monKRFrmFunctor_map_hom {L M : Locale.KRFrmCat.{u}} (f : L ⟶ M) :
    (monKRFrmFunctor.map f).hom = monFrameFunctor.map f.hom := rfl

-- Non-vacuity witness: `MonFrame (Opens Bool)` is a nontrivial compact regular frame.
example : Nontrivial (MonFrame (Opens Bool)) ∧
    Order.IsCompactFrame (MonFrame (Opens Bool)) ∧
    Order.IsRegularFrame (MonFrame (Opens Bool)) := by
  have hlt : MonFramePrime.of ({⊤}, ∅) < (⊤ : MonFramePrime (Opens Bool)) :=
    of_singleton_top_empty_lt_top Bool
  have hnt : Nontrivial (MonFrame (Opens Bool)) :=
    ⟨⟨(monFrameEquivPrime (Opens Bool)).symm (MonFramePrime.of ({⊤}, ∅)), ⊤, fun h ↦ by
      have heq : MonFramePrime.of ({⊤}, ∅) = (⊤ : MonFramePrime (Opens Bool)) := by
        simpa using congrArg (monFrameEquivPrime (Opens Bool)) h
      exact hlt.ne heq⟩⟩
  let _ : Order.IsCompactFrame (Opens Bool) :=
    TopologicalSpace.Opens.isCompactFrame_iff_compactSpace.mpr inferInstance
  let _ : Order.IsRegularFrame (Opens Bool) :=
    TopologicalSpace.Opens.isRegularFrame_iff_regularSpace.mpr inferInstance
  exact ⟨hnt, MonFrame.instIsCompactFrame, MonFrame.instIsRegularFrame⟩

end KRFrmRestriction

end Papers.arxiv_1903_08837
