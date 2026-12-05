module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiri Adamek, "On free completely iterative
   algebras", arXiv:1906.11166, https://arxiv.org/abs/1906.11166. Original paper copyright (c)
   2019 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1906_11166.TransfiniteInitial
public import Papers.arxiv_1906_11166.TransfiniteTerminal

/-!
# Transfinite Chain Transformations and Identification with `ω`-Chains (Lemma 3.6 & Remark 3.7)

Formalization of Lemma 3.6 (`\label{L:hat}`, `main.tex:339–412`) and Remark 3.7 (`\label{R:simple}`,
`main.tex:414–416`) of `arXiv:1906.11166` ("On Free Completely Iterative Algebras" by Jiří Adámek),
together with the canonical isomorphisms identifying the finite and `ω` stages of the global
transfinite chains `terminalChain F` and `initialChain F` with `terminalOmegaLimit F` (`F^ω 1`)
and `initialOmegaColimit F` (`F^ω 0`).

## Main definitions

* `Papers.arxiv_1906_11166.natTransTerminalChain`: unique natural transformation
  `ε̂ : terminalChain H ⟶ terminalChain F` induced by `ε : H ⟶ F` (Lemma 3.6(1)).
* `Papers.arxiv_1906_11166.natTransInitialChain`: unique natural transformation
  `ε̃ : initialChain H ⟶ initialChain F` induced by `ε : H ⟶ F` (Lemma 3.6(2)).
* `Papers.arxiv_1906_11166.terminalChain_omega_iso`: canonical isomorphism
  `F^ω 1 ≅ (terminalChain F).obj (op ω)`.
* `Papers.arxiv_1906_11166.initialChain_omega_iso`: canonical isomorphism
  `F^ω 0 ≅ (initialChain F).obj ω`.

## Main results

* `Papers.arxiv_1906_11166.existsUnique_natTransTerminalChain`: existence and uniqueness of
  `ε̂` on the full ordinal-indexed terminal-coalgebra chain (Lemma 3.6(1)).
* `Papers.arxiv_1906_11166.existsUnique_natTransInitialChain`: existence and uniqueness of
  `ε̃` on the full ordinal-indexed initial-algebra chain (Lemma 3.6(2)).
* `Papers.arxiv_1906_11166.natTransTerminalChain_omega`,
  `Papers.arxiv_1906_11166.natTransInitialChain_omega`: identification of `ε̂_ω` and `ε̃_ω`
  with `natTransTermOmega ε` and `natTransInitOmega ε` (Remark 3.7).
-/

public section

namespace Papers.arxiv_1906_11166

open CategoryTheory Limits Opposite

universe u

/-! ## Lemma 3.6(1): Induced transformation on the terminal-coalgebra chain -/

private structure TermLiftUpTo {H F : Type u ⥤ Type u} (ε : H ⟶ F) (α : Ordinal.{u}) where
  app : ∀ (β : Ordinal.{u}), β ≤ α →
    ((terminalChain H).obj (op β) ⟶ (terminalChain F).obj (op β))
  nat : ∀ {β γ : Ordinal.{u}} (hβγ : β ≤ γ) (hγ : γ ≤ α),
    (terminalChain H).map (homOfLE hβγ).op ≫ app β (hβγ.trans hγ) =
      app γ hγ ≫ (terminalChain F).map (homOfLE hβγ).op
  succ : ∀ (β : Ordinal.{u}) (h : β + 1 ≤ α),
    app (β + 1) h ≫ (terminalChainSuccIso F β).hom =
      (terminalChainSuccIso H β).hom ≫ ε.app ((terminalChain H).obj (op β)) ≫
        F.map (app β ((ord_le_add_one β).trans h))

private lemma termLiftUpTo_unique {H F : Type u ⥤ Type u} (ε : H ⟶ F) {α : Ordinal.{u}}
    (L₁ L₂ : TermLiftUpTo ε α) (β : Ordinal.{u}) (hβ : β ≤ α) :
    L₁.app β hβ = L₂.app β hβ := by
  induction β using Ordinal.limitRecOn with
  | zero =>
    apply (Iso.cancel_iso_hom_right _ _ (terminalChainZeroIso F)).mp
    exact toUnit_eq _ _
  | add_one δ ih =>
    apply (Iso.cancel_iso_hom_right _ _ (terminalChainSuccIso F δ)).mp
    rw [L₁.succ δ hβ, L₂.succ δ hβ, ih ((ord_le_add_one δ).trans hβ)]
  | limit l hl ih =>
    obtain ⟨hlim⟩ := terminalChain_isLimit_at F l hl
    apply hlim.hom_ext
    intro y
    have hle : y.unop.1 ≤ l := (Set.mem_Iio.mp y.unop.2).le
    change L₁.app l hβ ≫ (terminalChain F).map (homOfLE hle).op =
      L₂.app l hβ ≫ (terminalChain F).map (homOfLE hle).op
    rw [← L₁.nat hle hβ, ← L₂.nat hle hβ, ih y.unop.1 (Set.mem_Iio.mp y.unop.2) (hle.trans hβ)]

private def termLiftUpTo_restrict {H F : Type u ⥤ Type u} {ε : H ⟶ F} {α β : Ordinal.{u}}
    (L : TermLiftUpTo ε α) (h : β ≤ α) : TermLiftUpTo ε β where
  app γ hγ := L.app γ (hγ.trans h)
  nat h₁ h₂ := L.nat h₁ (h₂.trans h)
  succ γ hγ := L.succ γ (hγ.trans h)

private noncomputable def termLiftUpToZero {H F : Type u ⥤ Type u} (ε : H ⟶ F) :
    TermLiftUpTo ε 0 where
  app β hβ :=
    have h0 : β = 0 := le_antisymm hβ (OrderBot.bot_le _)
    eqToHom (congrArg (fun o ↦ (terminalChain H).obj (op o)) h0) ≫
      (terminalChainZeroIso H).hom ≫ (terminalChainZeroIso F).inv ≫
      eqToHom (congrArg (fun o ↦ (terminalChain F).obj (op o)) h0.symm)
  nat {β γ} hβγ hγ := by
    have hβ0 : β = 0 := le_antisymm (hβγ.trans hγ) (OrderBot.bot_le _)
    have hγ0 : γ = 0 := le_antisymm hγ (OrderBot.bot_le _)
    subst hβ0; subst hγ0
    have hid : (homOfLE (le_refl (0 : Ordinal.{u})) : (0 : Ordinal.{u}) ⟶ 0) = 𝟙 0 := rfl
    rw [hid, op_id, (terminalChain H).map_id, (terminalChain F).map_id,
      Category.id_comp, Category.comp_id]
  succ β h := absurd h (ord_not_add_one_le_zero β)

private noncomputable def termLiftUpToSucc {H F : Type u ⥤ Type u} (ε : H ⟶ F) {γ : Ordinal.{u}}
    (L : TermLiftUpTo ε γ) : TermLiftUpTo ε (γ + 1) := by
  let topMap : (terminalChain H).obj (op (γ + 1)) ⟶ (terminalChain F).obj (op (γ + 1)) :=
    (terminalChainSuccIso H γ).hom ≫ ε.app ((terminalChain H).obj (op γ)) ≫
      F.map (L.app γ (le_refl γ)) ≫ (terminalChainSuccIso F γ).inv
  have htop_nat : ∀ (β : Ordinal.{u}) (hβ : β ≤ γ),
      (terminalChain H).map (homOfLE (hβ.trans (ord_le_add_one γ))).op ≫ L.app β hβ =
        topMap ≫ (terminalChain F).map (homOfLE (hβ.trans (ord_le_add_one γ))).op := by
    intro β
    induction β using Ordinal.limitRecOn with
    | zero =>
      intro _
      apply (Iso.cancel_iso_hom_right _ _ (terminalChainZeroIso F)).mp
      exact toUnit_eq _ _
    | add_one δ _ =>
      intro hδ1
      have hδγ : δ ≤ γ := (ord_le_add_one δ).trans hδ1
      apply (Iso.cancel_iso_hom_right _ _ (terminalChainSuccIso F δ)).mp
      calc ((terminalChain H).map (homOfLE (hδ1.trans (ord_le_add_one γ))).op ≫ L.app (δ + 1) hδ1) ≫
              (terminalChainSuccIso F δ).hom
          = ((terminalChain H).map (homOfLE (ord_add_one_le hδγ)).op ≫
              (terminalChainSuccIso H δ).hom) ≫ ε.app ((terminalChain H).obj (op δ)) ≫
              F.map (L.app δ ((ord_le_add_one δ).trans hδ1)) := by
            rw [Category.assoc, L.succ δ hδ1, Category.assoc]
        _ = (terminalChainSuccIso H γ).hom ≫
              (H.map ((terminalChain H).map (homOfLE hδγ).op) ≫
                ε.app ((terminalChain H).obj (op δ))) ≫
              F.map (L.app δ ((ord_le_add_one δ).trans hδ1)) := by
            rw [terminalChain_map_succ H hδγ, Category.assoc, Category.assoc]
        _ = (terminalChainSuccIso H γ).hom ≫ ε.app ((terminalChain H).obj (op γ)) ≫
              F.map ((terminalChain H).map (homOfLE hδγ).op ≫
                L.app δ ((ord_le_add_one δ).trans hδ1)) := by
            rw [ε.naturality, Category.assoc, ← F.map_comp]
        _ = (terminalChainSuccIso H γ).hom ≫ ε.app ((terminalChain H).obj (op γ)) ≫
              F.map (L.app γ (le_refl γ) ≫ (terminalChain F).map (homOfLE hδγ).op) := by
            rw [L.nat hδγ (le_refl γ)]
        _ = (topMap ≫ (terminalChain F).map (homOfLE (ord_add_one_le hδγ)).op) ≫
              (terminalChainSuccIso F δ).hom := by
            rw [Category.assoc, terminalChain_map_succ F hδγ]
            simp only [topMap, F.map_comp, Category.assoc, Iso.inv_hom_id_assoc]
    | limit l hl ih =>
      intro hlγ
      obtain ⟨hlim⟩ := terminalChain_isLimit_at F l hl
      apply hlim.hom_ext
      intro y
      have hyl : y.unop.1 ≤ l := (Set.mem_Iio.mp y.unop.2).le
      have hyγ : y.unop.1 ≤ γ := hyl.trans hlγ
      change ((terminalChain H).map (homOfLE (hlγ.trans (ord_le_add_one γ))).op ≫ L.app l hlγ) ≫
          (terminalChain F).map (homOfLE hyl).op =
        (topMap ≫ (terminalChain F).map (homOfLE (hlγ.trans (ord_le_add_one γ))).op) ≫
          (terminalChain F).map (homOfLE hyl).op
      have hcompH : (terminalChain H).map (homOfLE (hlγ.trans (ord_le_add_one γ))).op ≫
            (terminalChain H).map (homOfLE hyl).op =
          (terminalChain H).map (homOfLE (hyγ.trans (ord_le_add_one γ))).op := by
        rw [← (terminalChain H).map_comp]; rfl
      have hcompF : (terminalChain F).map (homOfLE (hlγ.trans (ord_le_add_one γ))).op ≫
            (terminalChain F).map (homOfLE hyl).op =
          (terminalChain F).map (homOfLE (hyγ.trans (ord_le_add_one γ))).op := by
        rw [← (terminalChain F).map_comp]; rfl
      rw [Category.assoc, ← L.nat hyl hlγ, ← Category.assoc, hcompH,
        Category.assoc, hcompF, ih y.unop.1 (Set.mem_Iio.mp y.unop.2) hyγ]
  refine
    { app := fun β hβ ↦
        if h : β ≤ γ then L.app β h
        else
          have hEq : β = γ + 1 := le_antisymm hβ (ord_add_one_le_of_lt (lt_of_not_ge h))
          eqToHom (congrArg (fun o ↦ (terminalChain H).obj (op o)) hEq) ≫ topMap ≫
            eqToHom (congrArg (fun o ↦ (terminalChain F).obj (op o)) hEq.symm)
      nat := fun {β δ} hβδ hδ ↦ by
        by_cases hδγ : δ ≤ γ
        · have hβγ : β ≤ γ := hβδ.trans hδγ
          simp only [dite_eq_left hδγ, dite_eq_left hβγ]
          exact L.nat hβδ hδγ
        · have hEqδ : δ = γ + 1 := le_antisymm hδ (ord_add_one_le_of_lt (lt_of_not_ge hδγ))
          subst hEqδ
          by_cases hβγ : β ≤ γ
          · simp only [dite_eq_right hδγ, dite_eq_left hβγ, eqToHom_refl, Category.id_comp,
              Category.comp_id]
            exact htop_nat β hβγ
          · have hEqβ : β = γ + 1 := le_antisymm hβδ (ord_add_one_le_of_lt (lt_of_not_ge hβγ))
            subst hEqβ
            simp only [dite_eq_right hδγ, eqToHom_refl, Category.id_comp, Category.comp_id]
            have hid : (homOfLE (le_refl (γ + 1)) : γ + 1 ⟶ γ + 1) = 𝟙 (γ + 1) := rfl
            rw [hid, op_id, (terminalChain H).map_id, (terminalChain F).map_id,
              Category.id_comp, Category.comp_id]
      succ := fun β hβ ↦ by
        by_cases hβ1 : β + 1 ≤ γ
        · have hβγ : β ≤ γ := (ord_le_add_one β).trans hβ1
          simp only [dite_eq_left hβ1, dite_eq_left hβγ]
          exact L.succ β hβ1
        · have hβγ : β ≤ γ := ord_le_of_lt_add_one (ord_lt_of_add_one_le hβ)
          have hEq : β = γ := le_antisymm hβγ (by
            by_contra hlt; exact hβ1 (ord_add_one_le_of_lt (lt_of_not_ge hlt)))
          subst hEq
          simp only [dite_eq_right hβ1, dite_eq_left (le_refl β), eqToHom_refl, Category.id_comp,
            Category.comp_id, topMap, Category.assoc, Iso.inv_hom_id, Category.comp_id] }

private noncomputable def termLiftUpToLimit {H F : Type u ⥤ Type u} (ε : H ⟶ F) {l : Ordinal.{u}}
    (hl : Order.IsSuccLimit l) (prev : ∀ β < l, TermLiftUpTo ε β) : TermLiftUpTo ε l := by
  have hagree : ∀ {β γ : Ordinal.{u}} (hβγ : β ≤ γ) (hγ : γ < l),
      (prev γ hγ).app β hβγ = (prev β (lt_of_le_of_lt hβγ hγ)).app β (le_refl β) :=
    fun {β γ} hβγ hγ ↦ termLiftUpTo_unique ε (termLiftUpTo_restrict (prev γ hγ) hβγ)
      (prev β (lt_of_le_of_lt hβγ hγ)) _ (le_refl _)
  let coneTop : Cone ((OrderHom.Subtype.val (· < l)).monotone.functor.op ⋙ terminalChain F) :=
    { pt := (terminalChain H).obj (op l)
      π :=
        { app := fun x ↦
            (terminalChain H).map (homOfLE (Set.mem_Iio.mp x.unop.2).le).op ≫
              (prev x.unop.1 x.unop.2).app x.unop.1 (le_refl _)
          naturality := fun {x y} f ↦ by
            have hle : y.unop.1 ≤ x.unop.1 := leOfHom f.unop
            have hx : x.unop.1 < l := x.unop.2
            have hy : y.unop.1 < l := y.unop.2
            change 𝟙 _ ≫ (terminalChain H).map (homOfLE hy.le).op ≫
                (prev y.unop.1 hy).app y.unop.1 (le_refl _) =
              ((terminalChain H).map (homOfLE hx.le).op ≫
                (prev x.unop.1 hx).app x.unop.1 (le_refl _)) ≫
                (terminalChain F).map (homOfLE hle).op
            rw [Category.id_comp, Category.assoc, ← (prev x.unop.1 hx).nat hle (le_refl _),
              hagree hle hx, ← Category.assoc, ← (terminalChain H).map_comp]; rfl } }
  let hlim := Classical.choice (terminalChain_isLimit_at F l hl)
  let topMap : (terminalChain H).obj (op l) ⟶ (terminalChain F).obj (op l) := hlim.lift coneTop
  refine
    { app := fun β hβ ↦
        if h : β < l then (prev β h).app β (le_refl β)
        else
          have hEq : β = l := le_antisymm hβ (le_of_not_gt h)
          eqToHom (congrArg (fun o ↦ (terminalChain H).obj (op o)) hEq) ≫ topMap ≫
            eqToHom (congrArg (fun o ↦ (terminalChain F).obj (op o)) hEq.symm)
      nat := fun {β γ} hβγ hγ ↦ by
        by_cases hγl : γ < l
        · have hβl : β < l := lt_of_le_of_lt hβγ hγl
          simp only [dite_eq_left hγl, dite_eq_left hβl]
          rw [← hagree hβγ hγl]
          exact (prev γ hγl).nat hβγ (le_refl γ)
        · have hEqγ : γ = l := le_antisymm hγ (le_of_not_gt hγl)
          subst γ
          by_cases hβl : β < l
          · simp only [dite_eq_right hγl, dite_eq_left hβl, eqToHom_refl, Category.id_comp,
              Category.comp_id]
            exact (hlim.fac coneTop (op ⟨β, hβl⟩)).symm
          · have hEqβ : β = l := le_antisymm hβγ (le_of_not_gt hβl)
            subst β
            simp only [dite_eq_right hγl, eqToHom_refl, Category.id_comp, Category.comp_id]
            have hid : (homOfLE (le_refl l) : l ⟶ l) = 𝟙 l := rfl
            rw [hid, op_id, (terminalChain H).map_id, (terminalChain F).map_id,
              Category.id_comp, Category.comp_id]
      succ := fun β hβ ↦ by
        have hβ1 : β + 1 < l := ord_add_one_lt_of_le_limit hl hβ
        have hβl : β < l := lt_trans (ord_lt_add_one β) hβ1
        simp only [dite_eq_left hβ1, dite_eq_left hβl]
        rw [← hagree (ord_le_add_one β) hβ1]
        exact (prev (β + 1) hβ1).succ β (le_refl _) }

private noncomputable def termLiftUpToBuild {H F : Type u ⥤ Type u} (ε : H ⟶ F) (α : Ordinal.{u}) :
    TermLiftUpTo ε α :=
  Ordinal.limitRecOn α (termLiftUpToZero ε) (fun _ L ↦ termLiftUpToSucc ε L)
    (fun _ hl prev ↦ termLiftUpToLimit ε hl prev)

/-- Lemma 3.6(1) (`\label{L:hat}`, `main.tex:344`): natural transformation
`ε̂ : terminalChain H ⟶ terminalChain F` induced by `ε : H ⟶ F`. -/
noncomputable def natTransTerminalChain {H F : Type u ⥤ Type u} (ε : H ⟶ F) :
    terminalChain H ⟶ terminalChain F where
  app x := (termLiftUpToBuild ε x.unop).app x.unop (le_refl x.unop)
  naturality {x y} f := by
    have hle : y.unop ≤ x.unop := leOfHom f.unop
    have hagree : (termLiftUpToBuild ε x.unop).app y.unop hle =
        (termLiftUpToBuild ε y.unop).app y.unop (le_refl y.unop) :=
      termLiftUpTo_unique ε (termLiftUpTo_restrict (termLiftUpToBuild ε x.unop) hle)
        (termLiftUpToBuild ε y.unop) y.unop (le_refl y.unop)
    rw [← hagree]
    exact (termLiftUpToBuild ε x.unop).nat hle (le_refl x.unop)

/-- Lemma 3.6(1): successor recurrence
`ε̂_{β+1} = F ε̂_β ∘ ε_{H^β 1}` under `terminalChainSuccIso`. -/
theorem natTransTerminalChain_succ {H F : Type u ⥤ Type u} (ε : H ⟶ F) (β : Ordinal.{u}) :
    (natTransTerminalChain ε).app (op (β + 1)) ≫ (terminalChainSuccIso F β).hom =
      (terminalChainSuccIso H β).hom ≫ ε.app ((terminalChain H).obj (op β)) ≫
        F.map ((natTransTerminalChain ε).app (op β)) := by
  have hagree : (termLiftUpToBuild ε (β + 1)).app β (ord_le_add_one β) =
      (termLiftUpToBuild ε β).app β (le_refl β) :=
    termLiftUpTo_unique ε (termLiftUpTo_restrict (termLiftUpToBuild ε (β + 1)) (ord_le_add_one β))
      (termLiftUpToBuild ε β) β (le_refl β)
  change (termLiftUpToBuild ε (β + 1)).app (β + 1) (le_refl _) ≫ (terminalChainSuccIso F β).hom =
    (terminalChainSuccIso H β).hom ≫ ε.app ((terminalChain H).obj (op β)) ≫
      F.map ((termLiftUpToBuild ε β).app β (le_refl β))
  rw [← hagree]
  exact (termLiftUpToBuild ε (β + 1)).succ β (le_refl _)

/-- Lemma 3.6(1) (`\label{L:hat}`, `main.tex:339–412`): existence and uniqueness of `ε̂` on the
terminal-coalgebra chain. -/
theorem existsUnique_natTransTerminalChain {H F : Type u ⥤ Type u} (ε : H ⟶ F) :
    ∃! η : terminalChain H ⟶ terminalChain F,
      ∀ β : Ordinal.{u},
        η.app (op (β + 1)) ≫ (terminalChainSuccIso F β).hom =
          (terminalChainSuccIso H β).hom ≫ ε.app ((terminalChain H).obj (op β)) ≫
            F.map (η.app (op β)) := by
  refine ⟨natTransTerminalChain ε, natTransTerminalChain_succ ε, ?_⟩
  intro η hη
  apply NatTrans.ext
  funext x
  cases x with | op β =>
  induction β using Ordinal.limitRecOn with
  | zero =>
    apply (Iso.cancel_iso_hom_right _ _ (terminalChainZeroIso F)).mp
    exact toUnit_eq _ _
  | add_one δ ih =>
    apply (Iso.cancel_iso_hom_right _ _ (terminalChainSuccIso F δ)).mp
    rw [hη δ, natTransTerminalChain_succ ε δ, ih]
  | limit l hl ih =>
    obtain ⟨hlim⟩ := terminalChain_isLimit_at F l hl
    apply hlim.hom_ext
    intro y
    have hle : y.unop.1 ≤ l := (Set.mem_Iio.mp y.unop.2).le
    have h1 := η.naturality (homOfLE hle).op
    have h2 := (natTransTerminalChain ε).naturality (homOfLE hle).op
    change η.app (op l) ≫ (terminalChain F).map (homOfLE hle).op =
      (natTransTerminalChain ε).app (op l) ≫ (terminalChain F).map (homOfLE hle).op
    rw [← h1, ← h2, ih y.unop.1 (Set.mem_Iio.mp y.unop.2)]

/-! ## Lemma 3.6(2): Induced transformation on the initial-algebra chain -/

private structure InitLiftUpTo {H F : Type u ⥤ Type u} (ε : H ⟶ F) (α : Ordinal.{u}) where
  app : ∀ (β : Ordinal.{u}), β ≤ α →
    ((initialChain H).obj β ⟶ (initialChain F).obj β)
  nat : ∀ {β γ : Ordinal.{u}} (hβγ : β ≤ γ) (hγ : γ ≤ α),
    (initialChain H).map (homOfLE hβγ) ≫ app γ hγ =
      app β (hβγ.trans hγ) ≫ (initialChain F).map (homOfLE hβγ)
  succ : ∀ (β : Ordinal.{u}) (h : β + 1 ≤ α),
    app (β + 1) h ≫ (initialChainSuccIso F β).hom =
      (initialChainSuccIso H β).hom ≫ ε.app ((initialChain H).obj β) ≫
        F.map (app β ((ord_le_add_one β).trans h))

private lemma initLiftUpTo_unique {H F : Type u ⥤ Type u} (ε : H ⟶ F) {α : Ordinal.{u}}
    (L₁ L₂ : InitLiftUpTo ε α) (β : Ordinal.{u}) (hβ : β ≤ α) :
    L₁.app β hβ = L₂.app β hβ := by
  induction β using Ordinal.limitRecOn with
  | zero =>
    apply (Iso.cancel_iso_hom_left (initialChainZeroIso H).symm _ _).mp
    exact fromEmpty_eq _ _
  | add_one δ ih =>
    apply (Iso.cancel_iso_hom_right _ _ (initialChainSuccIso F δ)).mp
    rw [L₁.succ δ hβ, L₂.succ δ hβ, ih ((ord_le_add_one δ).trans hβ)]
  | limit l hl ih =>
    obtain ⟨hcolim⟩ := initialChain_isColimit_at H l hl
    apply hcolim.hom_ext
    intro y
    have hle : y.1 ≤ l := (Set.mem_Iio.mp y.2).le
    change (initialChain H).map (homOfLE hle) ≫ L₁.app l hβ =
      (initialChain H).map (homOfLE hle) ≫ L₂.app l hβ
    rw [L₁.nat hle hβ, L₂.nat hle hβ, ih y.1 (Set.mem_Iio.mp y.2) (hle.trans hβ)]

private def initLiftUpTo_restrict {H F : Type u ⥤ Type u} {ε : H ⟶ F} {α β : Ordinal.{u}}
    (L : InitLiftUpTo ε α) (h : β ≤ α) : InitLiftUpTo ε β where
  app γ hγ := L.app γ (hγ.trans h)
  nat h₁ h₂ := L.nat h₁ (h₂.trans h)
  succ γ hγ := L.succ γ (hγ.trans h)

private noncomputable def initLiftUpToZero {H F : Type u ⥤ Type u} (ε : H ⟶ F) :
    InitLiftUpTo ε 0 where
  app β hβ :=
    have h0 : β = 0 := le_antisymm hβ (OrderBot.bot_le _)
    eqToHom (congrArg (fun o ↦ (initialChain H).obj o) h0) ≫
      (initialChainZeroIso H).hom ≫ (initialChainZeroIso F).inv ≫
      eqToHom (congrArg (fun o ↦ (initialChain F).obj o) h0.symm)
  nat {β γ} hβγ hγ := by
    have hβ0 : β = 0 := le_antisymm (hβγ.trans hγ) (OrderBot.bot_le _)
    have hγ0 : γ = 0 := le_antisymm hγ (OrderBot.bot_le _)
    subst hβ0; subst hγ0
    have hid : (homOfLE (le_refl (0 : Ordinal.{u})) : (0 : Ordinal.{u}) ⟶ 0) = 𝟙 0 := rfl
    rw [hid, (initialChain H).map_id, (initialChain F).map_id, Category.id_comp, Category.comp_id]
  succ β h := absurd h (ord_not_add_one_le_zero β)

private noncomputable def initLiftUpToSucc {H F : Type u ⥤ Type u} (ε : H ⟶ F) {γ : Ordinal.{u}}
    (L : InitLiftUpTo ε γ) : InitLiftUpTo ε (γ + 1) := by
  let topMap : (initialChain H).obj (γ + 1) ⟶ (initialChain F).obj (γ + 1) :=
    (initialChainSuccIso H γ).hom ≫ ε.app ((initialChain H).obj γ) ≫
      F.map (L.app γ (le_refl γ)) ≫ (initialChainSuccIso F γ).inv
  have htop_nat : ∀ (β : Ordinal.{u}) (hβ : β ≤ γ),
      (initialChain H).map (homOfLE (hβ.trans (ord_le_add_one γ))) ≫ topMap =
        L.app β hβ ≫ (initialChain F).map (homOfLE (hβ.trans (ord_le_add_one γ))) := by
    intro β
    induction β using Ordinal.limitRecOn with
    | zero =>
      intro _
      apply (Iso.cancel_iso_hom_left (initialChainZeroIso H).symm _ _).mp
      exact fromEmpty_eq _ _
    | add_one δ _ =>
      intro hδ1
      have hδγ : δ ≤ γ := (ord_le_add_one δ).trans hδ1
      apply (Iso.cancel_iso_hom_right _ _ (initialChainSuccIso F γ)).mp
      calc ((initialChain H).map (homOfLE (ord_add_one_le hδγ)) ≫ topMap) ≫
              (initialChainSuccIso F γ).hom
          = ((initialChain H).map (homOfLE (ord_add_one_le hδγ)) ≫
              (initialChainSuccIso H γ).hom) ≫ ε.app ((initialChain H).obj γ) ≫
              F.map (L.app γ (le_refl γ)) := by
            simp only [topMap, Category.assoc, Iso.inv_hom_id, Category.comp_id]
        _ = (initialChainSuccIso H δ).hom ≫
              (H.map ((initialChain H).map (homOfLE hδγ)) ≫ ε.app ((initialChain H).obj γ)) ≫
              F.map (L.app γ (le_refl γ)) := by
            rw [initialChain_map_succ H hδγ, Category.assoc, Category.assoc]
        _ = (initialChainSuccIso H δ).hom ≫ ε.app ((initialChain H).obj δ) ≫
              F.map ((initialChain H).map (homOfLE hδγ) ≫ L.app γ (le_refl γ)) := by
            rw [ε.naturality, Category.assoc, ← F.map_comp]
        _ = (initialChainSuccIso H δ).hom ≫ ε.app ((initialChain H).obj δ) ≫
              F.map (L.app δ ((ord_le_add_one δ).trans hδ1) ≫
                (initialChain F).map (homOfLE hδγ)) := by
            rw [L.nat hδγ (le_refl γ)]
        _ = (L.app (δ + 1) hδ1 ≫ (initialChain F).map (homOfLE (ord_add_one_le hδγ))) ≫
              (initialChainSuccIso F γ).hom := by
            rw [Category.assoc, initialChain_map_succ F hδγ, ← Category.assoc (L.app (δ + 1) hδ1),
              L.succ δ hδ1, F.map_comp, Category.assoc, Category.assoc]
    | limit l hl ih =>
      intro hlγ
      obtain ⟨hcolim⟩ := initialChain_isColimit_at H l hl
      apply hcolim.hom_ext
      intro y
      have hyl : y.1 ≤ l := (Set.mem_Iio.mp y.2).le
      have hyγ : y.1 ≤ γ := hyl.trans hlγ
      change (initialChain H).map (homOfLE hyl) ≫
          ((initialChain H).map (homOfLE (hlγ.trans (ord_le_add_one γ))) ≫ topMap) =
        (initialChain H).map (homOfLE hyl) ≫
          (L.app l hlγ ≫ (initialChain F).map (homOfLE (hlγ.trans (ord_le_add_one γ))))
      have hcompH : (initialChain H).map (homOfLE hyl) ≫
            (initialChain H).map (homOfLE (hlγ.trans (ord_le_add_one γ))) =
          (initialChain H).map (homOfLE (hyγ.trans (ord_le_add_one γ))) := by
        rw [← (initialChain H).map_comp]; rfl
      have hcompF : (initialChain F).map (homOfLE hyl) ≫
            (initialChain F).map (homOfLE (hlγ.trans (ord_le_add_one γ))) =
          (initialChain F).map (homOfLE (hyγ.trans (ord_le_add_one γ))) := by
        rw [← (initialChain F).map_comp]; rfl
      rw [← Category.assoc ((initialChain H).map (homOfLE hyl)), hcompH,
        ← Category.assoc ((initialChain H).map (homOfLE hyl)), L.nat hyl hlγ,
        Category.assoc, hcompF, ih y.1 (Set.mem_Iio.mp y.2) hyγ]
  refine
    { app := fun β hβ ↦
        if h : β ≤ γ then L.app β h
        else
          have hEq : β = γ + 1 := le_antisymm hβ (ord_add_one_le_of_lt (lt_of_not_ge h))
          eqToHom (congrArg (fun o ↦ (initialChain H).obj o) hEq) ≫ topMap ≫
            eqToHom (congrArg (fun o ↦ (initialChain F).obj o) hEq.symm)
      nat := fun {β δ} hβδ hδ ↦ by
        by_cases hδγ : δ ≤ γ
        · have hβγ : β ≤ γ := hβδ.trans hδγ
          simp only [dite_eq_left hδγ, dite_eq_left hβγ]
          exact L.nat hβδ hδγ
        · have hEqδ : δ = γ + 1 := le_antisymm hδ (ord_add_one_le_of_lt (lt_of_not_ge hδγ))
          subst hEqδ
          by_cases hβγ : β ≤ γ
          · simp only [dite_eq_right hδγ, dite_eq_left hβγ, eqToHom_refl, Category.id_comp,
              Category.comp_id]
            exact htop_nat β hβγ
          · have hEqβ : β = γ + 1 := le_antisymm hβδ (ord_add_one_le_of_lt (lt_of_not_ge hβγ))
            subst hEqβ
            simp only [dite_eq_right hδγ, eqToHom_refl, Category.id_comp, Category.comp_id]
            have hid : (homOfLE (le_refl (γ + 1)) : γ + 1 ⟶ γ + 1) = 𝟙 (γ + 1) := rfl
            rw [hid, (initialChain H).map_id, (initialChain F).map_id,
              Category.id_comp, Category.comp_id]
      succ := fun β hβ ↦ by
        by_cases hβ1 : β + 1 ≤ γ
        · have hβγ : β ≤ γ := (ord_le_add_one β).trans hβ1
          simp only [dite_eq_left hβ1, dite_eq_left hβγ]
          exact L.succ β hβ1
        · have hβγ : β ≤ γ := ord_le_of_lt_add_one (ord_lt_of_add_one_le hβ)
          have hEq : β = γ := le_antisymm hβγ (by
            by_contra hlt; exact hβ1 (ord_add_one_le_of_lt (lt_of_not_ge hlt)))
          subst hEq
          simp only [dite_eq_right hβ1, dite_eq_left (le_refl β), eqToHom_refl, Category.id_comp,
            Category.comp_id, topMap, Category.assoc, Iso.inv_hom_id, Category.comp_id] }

private noncomputable def initLiftUpToLimit {H F : Type u ⥤ Type u} (ε : H ⟶ F) {l : Ordinal.{u}}
    (hl : Order.IsSuccLimit l) (prev : ∀ β < l, InitLiftUpTo ε β) : InitLiftUpTo ε l := by
  have hagree : ∀ {β γ : Ordinal.{u}} (hβγ : β ≤ γ) (hγ : γ < l),
      (prev γ hγ).app β hβγ = (prev β (lt_of_le_of_lt hβγ hγ)).app β (le_refl β) :=
    fun {β γ} hβγ hγ ↦ initLiftUpTo_unique ε (initLiftUpTo_restrict (prev γ hγ) hβγ)
      (prev β (lt_of_le_of_lt hβγ hγ)) _ (le_refl _)
  let coconeTop : Cocone ((OrderHom.Subtype.val (· < l)).monotone.functor ⋙ initialChain H) :=
    { pt := (initialChain F).obj l
      ι :=
        { app := fun x ↦
            (prev x.1 x.2).app x.1 (le_refl _) ≫
              (initialChain F).map (homOfLE (Set.mem_Iio.mp x.2).le)
          naturality := fun {x y} f ↦ by
            have hle : x.1 ≤ y.1 := leOfHom f
            have hx : x.1 < l := x.2
            have hy : y.1 < l := y.2
            change (initialChain H).map (homOfLE hle) ≫
                (prev y.1 hy).app y.1 (le_refl _) ≫ (initialChain F).map (homOfLE hy.le) =
              ((prev x.1 hx).app x.1 (le_refl _) ≫ (initialChain F).map (homOfLE hx.le)) ≫ 𝟙 _
            rw [Category.comp_id, ← Category.assoc, (prev y.1 hy).nat hle (le_refl _),
              hagree hle hy, Category.assoc, ← (initialChain F).map_comp]; rfl } }
  let hcolim := Classical.choice (initialChain_isColimit_at H l hl)
  let topMap : (initialChain H).obj l ⟶ (initialChain F).obj l := hcolim.desc coconeTop
  refine
    { app := fun β hβ ↦
        if h : β < l then (prev β h).app β (le_refl β)
        else
          have hEq : β = l := le_antisymm hβ (le_of_not_gt h)
          eqToHom (congrArg (fun o ↦ (initialChain H).obj o) hEq) ≫ topMap ≫
            eqToHom (congrArg (fun o ↦ (initialChain F).obj o) hEq.symm)
      nat := fun {β γ} hβγ hγ ↦ by
        by_cases hγl : γ < l
        · have hβl : β < l := lt_of_le_of_lt hβγ hγl
          simp only [dite_eq_left hγl, dite_eq_left hβl]
          rw [← hagree hβγ hγl]
          exact (prev γ hγl).nat hβγ (le_refl γ)
        · have hEqγ : γ = l := le_antisymm hγ (le_of_not_gt hγl)
          subst γ
          by_cases hβl : β < l
          · simp only [dite_eq_right hγl, dite_eq_left hβl, eqToHom_refl, Category.id_comp,
              Category.comp_id]
            exact hcolim.fac coconeTop ⟨β, hβl⟩
          · have hEqβ : β = l := le_antisymm hβγ (le_of_not_gt hβl)
            subst β
            simp only [dite_eq_right hγl, eqToHom_refl, Category.id_comp, Category.comp_id]
            have hid : (homOfLE (le_refl l) : l ⟶ l) = 𝟙 l := rfl
            rw [hid, (initialChain H).map_id, (initialChain F).map_id,
              Category.id_comp, Category.comp_id]
      succ := fun β hβ ↦ by
        have hβ1 : β + 1 < l := ord_add_one_lt_of_le_limit hl hβ
        have hβl : β < l := lt_trans (ord_lt_add_one β) hβ1
        simp only [dite_eq_left hβ1, dite_eq_left hβl]
        rw [← hagree (ord_le_add_one β) hβ1]
        exact (prev (β + 1) hβ1).succ β (le_refl _) }

private noncomputable def initLiftUpToBuild {H F : Type u ⥤ Type u} (ε : H ⟶ F) (α : Ordinal.{u}) :
    InitLiftUpTo ε α :=
  Ordinal.limitRecOn α (initLiftUpToZero ε) (fun _ L ↦ initLiftUpToSucc ε L)
    (fun _ hl prev ↦ initLiftUpToLimit ε hl prev)

/-- Lemma 3.6(2) (`\label{L:hat}`, `main.tex:352`): natural transformation
`ε̃ : initialChain H ⟶ initialChain F` induced by `ε : H ⟶ F`. -/
noncomputable def natTransInitialChain {H F : Type u ⥤ Type u} (ε : H ⟶ F) :
    initialChain H ⟶ initialChain F where
  app x := (initLiftUpToBuild ε x).app x (le_refl x)
  naturality {x y} f := by
    have hle : x ≤ y := leOfHom f
    have hagree : (initLiftUpToBuild ε y).app x hle =
        (initLiftUpToBuild ε x).app x (le_refl x) :=
      initLiftUpTo_unique ε (initLiftUpTo_restrict (initLiftUpToBuild ε y) hle)
        (initLiftUpToBuild ε x) x (le_refl x)
    rw [← hagree]
    exact (initLiftUpToBuild ε y).nat hle (le_refl y)

/-- Lemma 3.6(2): successor recurrence
`ε̃_{β+1} = F ε̃_β ∘ ε_{H^β 0}` under `initialChainSuccIso`. -/
theorem natTransInitialChain_succ {H F : Type u ⥤ Type u} (ε : H ⟶ F) (β : Ordinal.{u}) :
    (natTransInitialChain ε).app (β + 1) ≫ (initialChainSuccIso F β).hom =
      (initialChainSuccIso H β).hom ≫ ε.app ((initialChain H).obj β) ≫
        F.map ((natTransInitialChain ε).app β) := by
  have hagree : (initLiftUpToBuild ε (β + 1)).app β (ord_le_add_one β) =
      (initLiftUpToBuild ε β).app β (le_refl β) :=
    initLiftUpTo_unique ε (initLiftUpTo_restrict (initLiftUpToBuild ε (β + 1)) (ord_le_add_one β))
      (initLiftUpToBuild ε β) β (le_refl β)
  change (initLiftUpToBuild ε (β + 1)).app (β + 1) (le_refl _) ≫ (initialChainSuccIso F β).hom =
    (initialChainSuccIso H β).hom ≫ ε.app ((initialChain H).obj β) ≫
      F.map ((initLiftUpToBuild ε β).app β (le_refl β))
  rw [← hagree]
  exact (initLiftUpToBuild ε (β + 1)).succ β (le_refl _)

/-- Lemma 3.6(2) (`\label{L:hat}`, `main.tex:339–412`): existence and uniqueness of `ε̃` on the
initial-algebra chain. -/
theorem existsUnique_natTransInitialChain {H F : Type u ⥤ Type u} (ε : H ⟶ F) :
    ∃! η : initialChain H ⟶ initialChain F,
      ∀ β : Ordinal.{u},
        η.app (β + 1) ≫ (initialChainSuccIso F β).hom =
          (initialChainSuccIso H β).hom ≫ ε.app ((initialChain H).obj β) ≫
            F.map (η.app β) := by
  refine ⟨natTransInitialChain ε, natTransInitialChain_succ ε, ?_⟩
  intro η hη
  apply NatTrans.ext
  funext β
  induction β using Ordinal.limitRecOn with
  | zero =>
    apply (Iso.cancel_iso_hom_left (initialChainZeroIso H).symm _ _).mp
    exact fromEmpty_eq _ _
  | add_one δ ih =>
    apply (Iso.cancel_iso_hom_right _ _ (initialChainSuccIso F δ)).mp
    rw [hη δ, natTransInitialChain_succ ε δ, ih]
  | limit l hl ih =>
    obtain ⟨hcolim⟩ := initialChain_isColimit_at H l hl
    apply hcolim.hom_ext
    intro y
    have hle : y.1 ≤ l := (Set.mem_Iio.mp y.2).le
    have h1 := η.naturality (homOfLE hle)
    have h2 := (natTransInitialChain ε).naturality (homOfLE hle)
    change (initialChain H).map (homOfLE hle) ≫ η.app l =
      (initialChain H).map (homOfLE hle) ≫ (natTransInitialChain ε).app l
    rw [h1, h2, ih y.1 (Set.mem_Iio.mp y.2)]

/-! ## Identification of the `ω`-chains with stages `≤ ω` of the transfinite chains -/

/-- Embedding functor `ℕ ⥤ Set.Iio ω`. -/
abbrev natCastIio : ℕ ⥤ Set.Iio (Ordinal.omega0.{u}) where
  obj n := ⟨(n : Ordinal.{u}), Ordinal.natCast_lt_omega0 n⟩
  map f := homOfLE (Subtype.mk_le_mk.mpr (Nat.cast_le.mpr (leOfHom f)))

/-- Inverse functor `Set.Iio ω ⥤ ℕ`. -/
noncomputable abbrev iioToNat : Set.Iio (Ordinal.omega0.{u}) ⥤ ℕ where
  obj x := (Ordinal.lt_omega0.mp x.2).choose
  map {x y} f := homOfLE (by
    have hxy : x.1 ≤ y.1 := leOfHom f
    rw [(Ordinal.lt_omega0.mp x.2).choose_spec, (Ordinal.lt_omega0.mp y.2).choose_spec] at hxy
    exact Nat.cast_le.mp hxy)

/-- Equivalence between `ℕ` and the initial segment `Set.Iio ω` of ordinals below `ω`. -/
noncomputable abbrev natLtOmegaEquiv : ℕ ≌ Set.Iio (Ordinal.omega0.{u}) where
  functor := natCastIio
  inverse := iioToNat
  unitIso := NatIso.ofComponents
    (fun n ↦ eqToIso (Nat.cast_injective
      (Ordinal.lt_omega0.mp (Ordinal.natCast_lt_omega0 n)).choose_spec))
    (fun _ ↦ Subsingleton.elim _ _)
  counitIso := NatIso.ofComponents
    (fun x ↦ eqToIso (Subtype.ext (Ordinal.lt_omega0.mp x.2).choose_spec.symm))
    (fun _ ↦ Subsingleton.elim _ _)
  functor_unitIso_comp _ := Subsingleton.elim _ _

private lemma terminalChain_map_eqToHom (F : Type u ⥤ Type u)
    {a b c d : Ordinal.{u}} (hab : a ≤ b) (hcd : c ≤ d) (ha : a = c) (hb : b = d) :
    eqToHom (congrArg (fun o ↦ (terminalChain F).obj (op o)) hb.symm) ≫
        (terminalChain F).map (homOfLE hab).op ≫
        eqToHom (congrArg (fun o ↦ (terminalChain F).obj (op o)) ha) =
      (terminalChain F).map (homOfLE hcd).op := by
  subst ha; subst hb
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

private lemma initialChain_map_eqToHom (F : Type u ⥤ Type u)
    {a b c d : Ordinal.{u}} (hab : a ≤ b) (hcd : c ≤ d) (ha : a = c) (hb : b = d) :
    eqToHom (congrArg (fun o ↦ (initialChain F).obj o) ha.symm) ≫
        (initialChain F).map (homOfLE hab) ≫
        eqToHom (congrArg (fun o ↦ (initialChain F).obj o) hb) =
      (initialChain F).map (homOfLE hcd) := by
  subst ha; subst hb
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

private noncomputable def natCastSuccIsoTerm (F : Type u ⥤ Type u) (n : ℕ) :
    (terminalChain F).obj (op ((n + 1 : ℕ) : Ordinal.{u})) ≅
      (terminalChain F).obj (op ((n : Ordinal.{u}) + 1)) :=
  eqToIso (congrArg (fun o ↦ (terminalChain F).obj (op o)) (Nat.cast_succ n))

/-- Canonical isomorphism `F^n 1 ≅ (terminalChain F).obj (op n)` for each `n : ℕ`. -/
noncomputable def terminalChainNatIso (F : Type u ⥤ Type u) :
    ∀ n : ℕ, iterObj F n PUnit ≅ (terminalChain F).obj (op (n : Ordinal.{u}))
  | 0 => (terminalChainZeroIso F).symm ≪≫ eqToIso (by simp only [Nat.cast_zero])
  | n + 1 =>
    F.mapIso (terminalChainNatIso F n) ≪≫ (terminalChainSuccIso F (n : Ordinal.{u})).symm ≪≫
      (natCastSuccIsoTerm F n).symm

private lemma terminalChainNatIso_succ_hom (F : Type u ⥤ Type u) (n : ℕ) :
    (terminalChainNatIso F (n + 1)).hom =
      F.map (terminalChainNatIso F n).hom ≫ (terminalChainSuccIso F (n : Ordinal.{u})).inv ≫
        (natCastSuccIsoTerm F n).inv :=
  rfl

theorem terminalChainNatIso_step (F : Type u ⥤ Type u) :
    ∀ n : ℕ,
      (terminalChainNatIso F (n + 1)).hom ≫
          (terminalChain F).map (homOfLE (Nat.cast_le.mpr (Nat.le_succ n))).op =
        iterCoStep F (toUnit (F.obj PUnit)) n ≫ (terminalChainNatIso F n).hom
  | 0 => by
    apply (Iso.cancel_iso_inv_right _ _ (terminalChainNatIso F 0)).mp
    exact toUnit_eq _ _
  | n + 1 => by
    have hmap : (natCastSuccIsoTerm F (n + 1)).inv ≫
          (terminalChain F).map (homOfLE (Nat.cast_le.mpr (Nat.le_succ (n + 1)))).op ≫
          (natCastSuccIsoTerm F n).hom =
        (terminalChain F).map (homOfLE (ord_add_one_le (Nat.cast_le.mpr (Nat.le_succ n)))).op :=
      terminalChain_map_eqToHom F (Nat.cast_le.mpr (Nat.le_succ (n + 1)))
        (ord_add_one_le (Nat.cast_le.mpr (Nat.le_succ n))) (Nat.cast_succ n) (Nat.cast_succ (n + 1))
    apply (Iso.cancel_iso_hom_right _ _
      (natCastSuccIsoTerm F n ≪≫ terminalChainSuccIso F (n : Ordinal.{u}))).mp
    have hL : ((terminalChainNatIso F (n + 2)).hom ≫
            (terminalChain F).map (homOfLE (Nat.cast_le.mpr (Nat.le_succ (n + 1)))).op) ≫
            (natCastSuccIsoTerm F n ≪≫ terminalChainSuccIso F (n : Ordinal.{u})).hom =
          F.map (terminalChainNatIso F (n + 1)).hom ≫
            (terminalChainSuccIso F ((n + 1 : ℕ) : Ordinal.{u})).inv ≫
            ((natCastSuccIsoTerm F (n + 1)).inv ≫
              (terminalChain F).map (homOfLE (Nat.cast_le.mpr (Nat.le_succ (n + 1)))).op ≫
              (natCastSuccIsoTerm F n).hom) ≫ (terminalChainSuccIso F (n : Ordinal.{u})).hom := by
      rw [terminalChainNatIso_succ_hom F (n + 1)]
      rfl
    have hR : (iterCoStep F (toUnit (F.obj PUnit)) (n + 1) ≫
            (terminalChainNatIso F (n + 1)).hom) ≫
            (natCastSuccIsoTerm F n ≪≫ terminalChainSuccIso F (n : Ordinal.{u})).hom =
          F.map (iterCoStep F (toUnit (F.obj PUnit)) n ≫ (terminalChainNatIso F n).hom) := by
      change (F.map (iterCoStep F (toUnit (F.obj PUnit)) n) ≫
            F.map (terminalChainNatIso F n).hom ≫
            (terminalChainSuccIso F (n : Ordinal.{u})).inv ≫ (natCastSuccIsoTerm F n).inv) ≫
          (natCastSuccIsoTerm F n).hom ≫ (terminalChainSuccIso F (n : Ordinal.{u})).hom = _
      simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
      exact (F.map_comp _ _).symm
    rw [hL, hR, hmap, terminalChain_map_succ F (Nat.cast_le.mpr (Nat.le_succ n)),
      ← Category.assoc ((terminalChainSuccIso F _).inv), Iso.inv_hom_id, Category.id_comp,
      ← F.map_comp, terminalChainNatIso_step F n]

/-- Natural isomorphism between `terminalOmegaChain F` and the restriction of `terminalChain F`
along `natLtOmegaEquiv.functor.op`. -/
noncomputable def terminalChainNatNatIso (F : Type u ⥤ Type u) :
    terminalOmegaChain F ≅
      natLtOmegaEquiv.functor.op ⋙
        ((OrderHom.Subtype.val (· < Ordinal.omega0)).monotone.functor.op ⋙ terminalChain F) :=
  NatIso.ofComponents (fun x ↦ terminalChainNatIso F x.unop) (fun {x y} f ↦ by
    cases x with | op n =>
    cases y with | op m =>
    have hmn : m ≤ n := leOfHom f.unop
    change termChainMap F hmn ≫ (terminalChainNatIso F m).hom =
      (terminalChainNatIso F n).hom ≫ (terminalChain F).map (homOfLE (Nat.cast_le.mpr hmn)).op
    induction n with
    | zero =>
      obtain rfl : m = 0 := Nat.le_zero.mp hmn
      rw [termChainMap_refl, Category.id_comp]
      have hid : (homOfLE (Nat.cast_le.mpr (le_refl 0)) :
          ((0 : ℕ) : Ordinal.{u}) ⟶ ((0 : ℕ) : Ordinal.{u})) = 𝟙 _ := rfl
      rw [hid, op_id, (terminalChain F).map_id, Category.comp_id]
    | succ n ih =>
      rcases Nat.eq_or_lt_of_le hmn with rfl | hlt
      · rw [termChainMap_refl, Category.id_comp]
        have hid : (homOfLE (Nat.cast_le.mpr (le_refl (n + 1))) :
            (((n + 1 : ℕ) : Ordinal.{u})) ⟶ (((n + 1 : ℕ) : Ordinal.{u}))) = 𝟙 _ := rfl
        rw [hid, op_id, (terminalChain F).map_id, Category.comp_id]
      · have hle : m ≤ n := Nat.le_of_lt_succ hlt
        have hcomp : (terminalChain F).map (homOfLE (Nat.cast_le.mpr hmn)).op =
            (terminalChain F).map (homOfLE (Nat.cast_le.mpr (Nat.le_succ n))).op ≫
              (terminalChain F).map (homOfLE (Nat.cast_le.mpr hle)).op := by
          rw [← (terminalChain F).map_comp]; rfl
        rw [termChainMap_step F hle, Category.assoc, ih (homOfLE hle).op hle,
          ← Category.assoc, ← terminalChainNatIso_step F n, Category.assoc, ← hcomp])

/-- Canonical isomorphism `F^ω 1 ≅ (terminalChain F).obj (op ω)` identifying the `ω`-limit with
stage `ω` of the transfinite terminal-coalgebra chain. -/
noncomputable def terminalChain_omega_iso (F : Type u ⥤ Type u) :
    terminalOmegaLimit F ≅ (terminalChain F).obj (op Ordinal.omega0) :=
  let hlim := Classical.choice
    (terminalChain_isLimit_at F Ordinal.omega0 Ordinal.isSuccLimit_omega0)
  let hlimW := IsLimit.whiskerEquivalence hlim natLtOmegaEquiv.op
  let hlimP := (IsLimit.postcomposeInvEquiv (terminalChainNatNatIso F)
    (Cone.whisker natLtOmegaEquiv.functor.op (terminalChainConeAt F Ordinal.omega0))).invFun hlimW
  IsLimit.conePointUniqueUpToIso (limit.isLimit (terminalOmegaChain F)) hlimP

theorem terminalChain_omega_iso_proj (F : Type u ⥤ Type u) (n : ℕ) :
    (terminalChain_omega_iso F).hom ≫
        (terminalChain F).map (homOfLE (Ordinal.natCast_lt_omega0 n).le).op =
      termProj F n ≫ (terminalChainNatIso F n).hom := by
  have h := IsLimit.conePointUniqueUpToIso_hom_comp
    (limit.isLimit (terminalOmegaChain F))
    ((IsLimit.postcomposeInvEquiv (terminalChainNatNatIso F)
      (Cone.whisker natLtOmegaEquiv.functor.op (terminalChainConeAt F Ordinal.omega0))).invFun
      (IsLimit.whiskerEquivalence
        (Classical.choice (terminalChain_isLimit_at F Ordinal.omega0 Ordinal.isSuccLimit_omega0))
        natLtOmegaEquiv.op))
    (op n)
  have h' : (terminalChain_omega_iso F).hom ≫
      (terminalChain F).map (homOfLE (Ordinal.natCast_lt_omega0 n).le).op ≫
        (terminalChainNatIso F n).inv = termProj F n := h
  rw [← Category.assoc] at h'
  exact (Iso.comp_inv_eq (terminalChainNatIso F n)).mp h'

/-- Remark 3.7(1): `natTransTerminalChain ε` at finite stage `n` coincides
with `natTransTermStep ε n` under `terminalChainNatIso`. -/
theorem natTransTerminalChain_nat {H F : Type u ⥤ Type u} (ε : H ⟶ F) :
    ∀ n : ℕ,
      (terminalChainNatIso H n).hom ≫ (natTransTerminalChain ε).app (op (n : Ordinal.{u})) =
        natTransTermStep ε n ≫ (terminalChainNatIso F n).hom
  | 0 => by
    apply (Iso.cancel_iso_inv_right _ _ (terminalChainNatIso F 0)).mp
    exact toUnit_eq _ _
  | n + 1 => by
    have htr : (natCastSuccIsoTerm H n).inv ≫
          (natTransTerminalChain ε).app (op ((n + 1 : ℕ) : Ordinal.{u})) ≫
          (natCastSuccIsoTerm F n).hom =
        (natTransTerminalChain ε).app (op ((n : Ordinal.{u}) + 1)) := by
      have h : ∀ {a b : Ordinal.{u}} (hab : a = b),
          eqToHom (congrArg (fun o ↦ (terminalChain H).obj (op o)) hab.symm) ≫
            (natTransTerminalChain ε).app (op a) ≫
            eqToHom (congrArg (fun o ↦ (terminalChain F).obj (op o)) hab) =
          (natTransTerminalChain ε).app (op b) := by
        rintro a b rfl; simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      exact h (Nat.cast_succ n)
    apply (Iso.cancel_iso_hom_right _ _
      (natCastSuccIsoTerm F n ≪≫ terminalChainSuccIso F (n : Ordinal.{u}))).mp
    have hL : ((terminalChainNatIso H (n + 1)).hom ≫
            (natTransTerminalChain ε).app (op ((n + 1 : ℕ) : Ordinal.{u}))) ≫
            (natCastSuccIsoTerm F n ≪≫ terminalChainSuccIso F (n : Ordinal.{u})).hom =
          H.map (terminalChainNatIso H n).hom ≫
            (terminalChainSuccIso H (n : Ordinal.{u})).inv ≫
            ((natCastSuccIsoTerm H n).inv ≫
              (natTransTerminalChain ε).app (op ((n + 1 : ℕ) : Ordinal.{u})) ≫
              (natCastSuccIsoTerm F n).hom) ≫
            (terminalChainSuccIso F (n : Ordinal.{u})).hom := by
      rw [terminalChainNatIso_succ_hom H n]
      rfl
    have hR : (natTransTermStep ε (n + 1) ≫ (terminalChainNatIso F (n + 1)).hom) ≫
            (natCastSuccIsoTerm F n ≪≫ terminalChainSuccIso F (n : Ordinal.{u})).hom =
          ε.app (iterObj H n PUnit) ≫
            F.map (natTransTermStep ε n ≫ (terminalChainNatIso F n).hom) := by
      change ((ε.app (iterObj H n PUnit) ≫ F.map (natTransTermStep ε n)) ≫
            F.map (terminalChainNatIso F n).hom ≫
            (terminalChainSuccIso F (n : Ordinal.{u})).inv ≫ (natCastSuccIsoTerm F n).inv) ≫
          (natCastSuccIsoTerm F n).hom ≫ (terminalChainSuccIso F (n : Ordinal.{u})).hom = _
      simp only [F.map_comp, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
    rw [hL, hR, htr, natTransTerminalChain_succ ε (n : Ordinal.{u}),
      ← Category.assoc ((terminalChainSuccIso H _).inv), Iso.inv_hom_id, Category.id_comp,
      ← Category.assoc (H.map _), ε.naturality, Category.assoc, ← F.map_comp,
      natTransTerminalChain_nat ε n]

/-- Remark 3.7(1) (`\label{R:simple}`, `main.tex:414–416`): `ε̂_ω` on the transfinite
terminal-coalgebra chain coincides with `natTransTermOmega ε` under `terminalChain_omega_iso`. -/
theorem natTransTerminalChain_omega {H F : Type u ⥤ Type u} (ε : H ⟶ F) :
    (terminalChain_omega_iso H).hom ≫ (natTransTerminalChain ε).app (op Ordinal.omega0) =
      natTransTermOmega ε ≫ (terminalChain_omega_iso F).hom := by
  apply (Iso.cancel_iso_inv_right _ _ (terminalChain_omega_iso F)).mp
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  apply limit.hom_ext
  intro k
  cases k with | op n =>
  apply (Iso.cancel_iso_hom_right _ _ (terminalChainNatIso F n)).mp
  calc ((terminalChain_omega_iso H).hom ≫
          (natTransTerminalChain ε).app (op Ordinal.omega0) ≫
          (terminalChain_omega_iso F).inv) ≫ termProj F n ≫ (terminalChainNatIso F n).hom
      = (terminalChain_omega_iso H).hom ≫
          (natTransTerminalChain ε).app (op Ordinal.omega0) ≫
          ((terminalChain_omega_iso F).inv ≫ (terminalChain_omega_iso F).hom) ≫
          (terminalChain F).map (homOfLE (Ordinal.natCast_lt_omega0 n).le).op := by
        rw [← terminalChain_omega_iso_proj F n]
        simp only [Category.assoc]
    _ = (terminalChain_omega_iso H).hom ≫
          (terminalChain H).map (homOfLE (Ordinal.natCast_lt_omega0 n).le).op ≫
          (natTransTerminalChain ε).app (op (n : Ordinal.{u})) := by
        rw [Iso.inv_hom_id, Category.id_comp, ← (natTransTerminalChain ε).naturality]
    _ = termProj H n ≫ (terminalChainNatIso H n).hom ≫
          (natTransTerminalChain ε).app (op (n : Ordinal.{u})) := by
        rw [← Category.assoc, terminalChain_omega_iso_proj H n, Category.assoc]
    _ = (natTransTermOmega ε ≫ termProj F n) ≫ (terminalChainNatIso F n).hom := by
        rw [natTransTerminalChain_nat ε n, ← Category.assoc, ← natTransTermOmega_comp_termProj ε n]

/-! ## Dual: Identification of `initialOmegaColimit F` with `(initialChain F).obj ω` -/

private noncomputable def natCastSuccIsoInit (F : Type u ⥤ Type u) (n : ℕ) :
    (initialChain F).obj ((n + 1 : ℕ) : Ordinal.{u}) ≅
      (initialChain F).obj ((n : Ordinal.{u}) + 1) :=
  eqToIso (congrArg (fun o ↦ (initialChain F).obj o) (Nat.cast_succ n))

/-- Canonical isomorphism `F^n 0 ≅ (initialChain F).obj n` for each `n : ℕ`. -/
noncomputable def initialChainNatIso (F : Type u ⥤ Type u) :
    ∀ n : ℕ, iterObj F n PEmpty ≅ (initialChain F).obj (n : Ordinal.{u})
  | 0 => (initialChainZeroIso F).symm ≪≫ eqToIso (by simp only [Nat.cast_zero])
  | n + 1 =>
    F.mapIso (initialChainNatIso F n) ≪≫ (initialChainSuccIso F (n : Ordinal.{u})).symm ≪≫
      (natCastSuccIsoInit F n).symm

private lemma initialChainNatIso_succ_hom (F : Type u ⥤ Type u) (n : ℕ) :
    (initialChainNatIso F (n + 1)).hom =
      F.map (initialChainNatIso F n).hom ≫ (initialChainSuccIso F (n : Ordinal.{u})).inv ≫
        (natCastSuccIsoInit F n).inv :=
  rfl

theorem initialChainNatIso_step (F : Type u ⥤ Type u) :
    ∀ n : ℕ,
      (initialChainNatIso F n).hom ≫
          (initialChain F).map (homOfLE (Nat.cast_le.mpr (Nat.le_succ n))) =
        iterStep F (fromEmpty (F.obj PEmpty)) n ≫ (initialChainNatIso F (n + 1)).hom
  | 0 => fromEmpty_eq _ _
  | n + 1 => by
    have hmap : (natCastSuccIsoInit F n).inv ≫
          (initialChain F).map (homOfLE (Nat.cast_le.mpr (Nat.le_succ (n + 1)))) ≫
          (natCastSuccIsoInit F (n + 1)).hom =
        (initialChain F).map (homOfLE (ord_add_one_le (Nat.cast_le.mpr (Nat.le_succ n)))) :=
      initialChain_map_eqToHom F (Nat.cast_le.mpr (Nat.le_succ (n + 1)))
        (ord_add_one_le (Nat.cast_le.mpr (Nat.le_succ n))) (Nat.cast_succ n) (Nat.cast_succ (n + 1))
    apply (Iso.cancel_iso_hom_right _ _
      (natCastSuccIsoInit F (n + 1) ≪≫ initialChainSuccIso F ((n + 1 : ℕ) : Ordinal.{u}))).mp
    have hL : ((initialChainNatIso F (n + 1)).hom ≫
            (initialChain F).map (homOfLE (Nat.cast_le.mpr (Nat.le_succ (n + 1))))) ≫
            (natCastSuccIsoInit F (n + 1) ≪≫
              initialChainSuccIso F ((n + 1 : ℕ) : Ordinal.{u})).hom =
          F.map (initialChainNatIso F n).hom ≫
            (initialChainSuccIso F (n : Ordinal.{u})).inv ≫
            ((natCastSuccIsoInit F n).inv ≫
              (initialChain F).map (homOfLE (Nat.cast_le.mpr (Nat.le_succ (n + 1)))) ≫
              (natCastSuccIsoInit F (n + 1)).hom) ≫
            (initialChainSuccIso F ((n + 1 : ℕ) : Ordinal.{u})).hom := by
      rw [initialChainNatIso_succ_hom F n]
      rfl
    have hR : (iterStep F (fromEmpty (F.obj PEmpty)) (n + 1) ≫
            (initialChainNatIso F (n + 2)).hom) ≫
            (natCastSuccIsoInit F (n + 1) ≪≫
              initialChainSuccIso F ((n + 1 : ℕ) : Ordinal.{u})).hom =
          F.map (iterStep F (fromEmpty (F.obj PEmpty)) n ≫
            (initialChainNatIso F (n + 1)).hom) := by
      change (F.map (iterStep F (fromEmpty (F.obj PEmpty)) n) ≫
            F.map (initialChainNatIso F (n + 1)).hom ≫
            (initialChainSuccIso F ((n + 1 : ℕ) : Ordinal.{u})).inv ≫
            (natCastSuccIsoInit F (n + 1)).inv) ≫
          (natCastSuccIsoInit F (n + 1)).hom ≫
          (initialChainSuccIso F ((n + 1 : ℕ) : Ordinal.{u})).hom = _
      simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
      exact (F.map_comp _ _).symm
    rw [hL, hR, hmap, initialChain_map_succ F (Nat.cast_le.mpr (Nat.le_succ n)),
      ← Category.assoc ((initialChainSuccIso F _).inv), Iso.inv_hom_id, Category.id_comp,
      ← F.map_comp, initialChainNatIso_step F n]

/-- Natural isomorphism between `initialOmegaChain F` and the restriction of `initialChain F`
along `natLtOmegaEquiv.functor`. -/
noncomputable def initialChainNatNatIso (F : Type u ⥤ Type u) :
    initialOmegaChain F ≅
      natLtOmegaEquiv.functor ⋙
        ((OrderHom.Subtype.val (· < Ordinal.omega0)).monotone.functor ⋙ initialChain F) :=
  NatIso.ofComponents (fun n ↦ initialChainNatIso F n) (fun {n m} f ↦ by
    have hnm : n ≤ m := leOfHom f
    change initChainMap F hnm ≫ (initialChainNatIso F m).hom =
      (initialChainNatIso F n).hom ≫ (initialChain F).map (homOfLE (Nat.cast_le.mpr hnm))
    induction m with
    | zero =>
      obtain rfl : n = 0 := Nat.le_zero.mp hnm
      rw [initChainMap_refl, Category.id_comp]
      have hid : (homOfLE (Nat.cast_le.mpr (le_refl 0)) :
          ((0 : ℕ) : Ordinal.{u}) ⟶ ((0 : ℕ) : Ordinal.{u})) = 𝟙 _ := rfl
      rw [hid, (initialChain F).map_id, Category.comp_id]
    | succ m ih =>
      rcases Nat.eq_or_lt_of_le hnm with rfl | hlt
      · rw [initChainMap_refl, Category.id_comp]
        have hid : (homOfLE (Nat.cast_le.mpr (le_refl (m + 1))) :
            (((m + 1 : ℕ) : Ordinal.{u})) ⟶ (((m + 1 : ℕ) : Ordinal.{u}))) = 𝟙 _ := rfl
        rw [hid, (initialChain F).map_id, Category.comp_id]
      · have hle : n ≤ m := Nat.le_of_lt_succ hlt
        have hcomp : (initialChain F).map (homOfLE (Nat.cast_le.mpr hnm)) =
            (initialChain F).map (homOfLE (Nat.cast_le.mpr hle)) ≫
              (initialChain F).map (homOfLE (Nat.cast_le.mpr (Nat.le_succ m))) := by
          rw [← (initialChain F).map_comp]; rfl
        rw [initChainMap_step F hle, Category.assoc, ← initialChainNatIso_step F m,
          ← Category.assoc, ih (homOfLE hle) hle, Category.assoc, ← hcomp])

/-- Canonical isomorphism `F^ω 0 ≅ (initialChain F).obj ω` identifying the `ω`-colimit with
stage `ω` of the transfinite initial-algebra chain. -/
noncomputable def initialChain_omega_iso (F : Type u ⥤ Type u) :
    initialOmegaColimit F ≅ (initialChain F).obj Ordinal.omega0 :=
  let hcolim := Classical.choice
    (initialChain_isColimit_at F Ordinal.omega0 Ordinal.isSuccLimit_omega0)
  let hcolimW := IsColimit.whiskerEquivalence hcolim natLtOmegaEquiv
  let hcolimP := (IsColimit.precomposeHomEquiv (initialChainNatNatIso F)
    (Cocone.whisker natLtOmegaEquiv.functor (initialChainCoconeAt F Ordinal.omega0))).invFun hcolimW
  IsColimit.coconePointUniqueUpToIso (colimit.isColimit (initialOmegaChain F)) hcolimP

theorem initialChain_omega_iso_in (F : Type u ⥤ Type u) (n : ℕ) :
    initIn F n ≫ (initialChain_omega_iso F).hom =
      (initialChainNatIso F n).hom ≫
        (initialChain F).map (homOfLE (Ordinal.natCast_lt_omega0 n).le) := by
  have h := IsColimit.comp_coconePointUniqueUpToIso_hom
    (colimit.isColimit (initialOmegaChain F))
    ((IsColimit.precomposeHomEquiv (initialChainNatNatIso F)
      (Cocone.whisker natLtOmegaEquiv.functor (initialChainCoconeAt F Ordinal.omega0))).invFun
      (IsColimit.whiskerEquivalence
        (Classical.choice (initialChain_isColimit_at F Ordinal.omega0 Ordinal.isSuccLimit_omega0))
        natLtOmegaEquiv))
    n
  exact h

/-- Remark 3.7(2): `natTransInitialChain ε` at finite stage `n` coincides
with `natTransInitStep ε n` under `initialChainNatIso`. -/
theorem natTransInitialChain_nat {H F : Type u ⥤ Type u} (ε : H ⟶ F) :
    ∀ n : ℕ,
      (initialChainNatIso H n).hom ≫ (natTransInitialChain ε).app (n : Ordinal.{u}) =
        natTransInitStep ε n ≫ (initialChainNatIso F n).hom
  | 0 => fromEmpty_eq _ _
  | n + 1 => by
    have htr : (natCastSuccIsoInit H n).inv ≫
          (natTransInitialChain ε).app ((n + 1 : ℕ) : Ordinal.{u}) ≫
          (natCastSuccIsoInit F n).hom =
        (natTransInitialChain ε).app ((n : Ordinal.{u}) + 1) := by
      have h : ∀ {a b : Ordinal.{u}} (hab : a = b),
          eqToHom (congrArg (fun o ↦ (initialChain H).obj o) hab.symm) ≫
            (natTransInitialChain ε).app a ≫
            eqToHom (congrArg (fun o ↦ (initialChain F).obj o) hab) =
          (natTransInitialChain ε).app b := by
        rintro a b rfl; simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      exact h (Nat.cast_succ n)
    apply (Iso.cancel_iso_hom_right _ _
      (natCastSuccIsoInit F n ≪≫ initialChainSuccIso F (n : Ordinal.{u}))).mp
    have hL : ((initialChainNatIso H (n + 1)).hom ≫
            (natTransInitialChain ε).app ((n + 1 : ℕ) : Ordinal.{u})) ≫
            (natCastSuccIsoInit F n ≪≫ initialChainSuccIso F (n : Ordinal.{u})).hom =
          H.map (initialChainNatIso H n).hom ≫
            (initialChainSuccIso H (n : Ordinal.{u})).inv ≫
            ((natCastSuccIsoInit H n).inv ≫
              (natTransInitialChain ε).app ((n + 1 : ℕ) : Ordinal.{u}) ≫
              (natCastSuccIsoInit F n).hom) ≫
            (initialChainSuccIso F (n : Ordinal.{u})).hom := by
      rw [initialChainNatIso_succ_hom H n]
      rfl
    have hR : (natTransInitStep ε (n + 1) ≫ (initialChainNatIso F (n + 1)).hom) ≫
            (natCastSuccIsoInit F n ≪≫ initialChainSuccIso F (n : Ordinal.{u})).hom =
          ε.app (iterObj H n PEmpty) ≫
            F.map (natTransInitStep ε n ≫ (initialChainNatIso F n).hom) := by
      change ((ε.app (iterObj H n PEmpty) ≫ F.map (natTransInitStep ε n)) ≫
            F.map (initialChainNatIso F n).hom ≫
            (initialChainSuccIso F (n : Ordinal.{u})).inv ≫ (natCastSuccIsoInit F n).inv) ≫
          (natCastSuccIsoInit F n).hom ≫ (initialChainSuccIso F (n : Ordinal.{u})).hom = _
      simp only [F.map_comp, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
    rw [hL, hR, htr, natTransInitialChain_succ ε (n : Ordinal.{u}),
      ← Category.assoc ((initialChainSuccIso H _).inv), Iso.inv_hom_id, Category.id_comp,
      ← Category.assoc (H.map _), ε.naturality, Category.assoc, ← F.map_comp,
      natTransInitialChain_nat ε n]

/-- Remark 3.7(2) (`\label{R:simple}`, `main.tex:414–416`): `ε̃_ω` on the transfinite
initial-algebra chain coincides with `natTransInitOmega ε` under `initialChain_omega_iso`. -/
theorem natTransInitialChain_omega {H F : Type u ⥤ Type u} (ε : H ⟶ F) :
    (initialChain_omega_iso H).hom ≫ (natTransInitialChain ε).app Ordinal.omega0 =
      natTransInitOmega ε ≫ (initialChain_omega_iso F).hom := by
  apply colimit.hom_ext
  intro n
  calc initIn H n ≫ (initialChain_omega_iso H).hom ≫ (natTransInitialChain ε).app Ordinal.omega0
      = (initialChainNatIso H n).hom ≫
          (initialChain H).map (homOfLE (Ordinal.natCast_lt_omega0 n).le) ≫
          (natTransInitialChain ε).app Ordinal.omega0 := by
        rw [← Category.assoc, initialChain_omega_iso_in H n, Category.assoc]
    _ = ((initialChainNatIso H n).hom ≫ (natTransInitialChain ε).app (n : Ordinal.{u})) ≫
          (initialChain F).map (homOfLE (Ordinal.natCast_lt_omega0 n).le) := by
        rw [(natTransInitialChain ε).naturality, Category.assoc]
    _ = natTransInitStep ε n ≫ (initialChainNatIso F n).hom ≫
          (initialChain F).map (homOfLE (Ordinal.natCast_lt_omega0 n).le) := by
        rw [natTransInitialChain_nat ε n, Category.assoc]
    _ = initIn H n ≫ natTransInitOmega ε ≫ (initialChain_omega_iso F).hom := by
        rw [← initialChain_omega_iso_in F n, ← Category.assoc,
          ← initIn_comp_natTransInitOmega ε n, Category.assoc]

end Papers.arxiv_1906_11166
