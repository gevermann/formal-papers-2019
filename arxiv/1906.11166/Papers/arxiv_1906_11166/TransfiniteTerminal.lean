module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiri Adamek, "On free completely iterative
   algebras", arXiv:1906.11166, https://arxiv.org/abs/1906.11166. Original paper copyright (c)
   2019 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Limits.HasLimits
public import Mathlib.CategoryTheory.Limits.Types.Limits
public import Mathlib.SetTheory.Ordinal.Arithmetic
public import Papers.arxiv_1906_11166.WorrellTerminal

/-!
# Transfinite Terminal-Coalgebra Chain `F^α 1` (Notation 3.5)

Formalization of the full `Ordinal.{u}`-indexed terminal-coalgebra chain `F^α 1` (Notation 3.5
`\label{N:not}`) for `arXiv:1906.11166` ("On Free Completely Iterative Algebras" by Jiří Adámek).

## Main definitions

* `Papers.arxiv_1906_11166.terminalChain`: the full terminal-coalgebra chain
  `(Ordinal.{u})ᵒᵖ ⥤ Type u`.
* `Papers.arxiv_1906_11166.terminalChainZeroIso`, `terminalChainSuccIso`:
  canonical isomorphisms `F^0 1 ≅ 1` and `F^{α+1} 1 ≅ F(F^α 1)`.
* `Papers.arxiv_1906_11166.terminalChainConeAt`: limit cone at any ordinal `l`.

## Main results

* `Papers.arxiv_1906_11166.terminalChain_map_succ`: `t_{γ+1, β+1} = F t_{γ, β}` (Notation 3.5).
* `Papers.arxiv_1906_11166.terminalChain_isLimit_at`: limit property at every limit ordinal.
* Ordinal arithmetic helpers reused by `TransfiniteInitial` and `TransfiniteMaps`:
  `ord_le_add_one`, `ord_lt_add_one`, `ord_add_one_le`, `ord_add_one_le_of_lt`,
  `ord_le_of_lt_add_one`.
-/

public section

namespace Papers.arxiv_1906_11166

open CategoryTheory Limits TypeCat Opposite

universe u

/-! ## Ordinal order and smallness helpers -/

/-- For any ordinal `β`, `β ≤ β + 1`. -/
theorem ord_le_add_one (β : Ordinal.{u}) : β ≤ β + 1 :=
  Order.le_succ β

/-- For any ordinal `β`, `β < β + 1`. -/
theorem ord_lt_add_one (β : Ordinal.{u}) : β < β + 1 :=
  Order.lt_succ β

/-- Monotonicity of `+ 1` on ordinals. -/
theorem ord_add_one_le {β γ : Ordinal.{u}} (h : β ≤ γ) : β + 1 ≤ γ + 1 :=
  Order.succ_le_succ h

/-- No successor ordinal `β + 1` is `≤ 0`. -/
theorem ord_not_add_one_le_zero (β : Ordinal.{u}) : ¬ β + 1 ≤ 0 := fun h ↦
  not_lt_of_ge h (lt_of_le_of_lt (OrderBot.bot_le β) (Order.lt_succ β))

/-- Strict inequality `β < γ` implies `β + 1 ≤ γ` on ordinals. -/
theorem ord_add_one_le_of_lt {β γ : Ordinal.{u}} (h : β < γ) : β + 1 ≤ γ :=
  Order.succ_le_of_lt h

/-- `β < γ + 1` implies `β ≤ γ` on ordinals. -/
theorem ord_le_of_lt_add_one {β γ : Ordinal.{u}} (h : β < γ + 1) : β ≤ γ :=
  Order.le_of_lt_succ h

/-- `β + 1 ≤ γ` implies `β < γ` on ordinals. -/
theorem ord_lt_of_add_one_le {β γ : Ordinal.{u}} (h : β + 1 ≤ γ) : β < γ :=
  lt_of_lt_of_le (Order.lt_succ β) h

/-- For a limit ordinal `l`, `β + 1 ≤ l` implies `β + 1 < l`. -/
theorem ord_add_one_lt_of_le_limit {β l : Ordinal.{u}} (hl : Order.IsSuccLimit l)
    (h : β + 1 ≤ l) : β + 1 < l :=
  hl.succ_lt (ord_lt_of_add_one_le h)

/-- For a limit ordinal `l`, `l ≤ γ + 1` implies `l ≤ γ`. -/
theorem ord_le_of_limit_le_add_one {γ l : Ordinal.{u}} (hl : Order.IsSuccLimit l)
    (h : l ≤ γ + 1) : l ≤ γ :=
  ord_le_of_lt_add_one (lt_of_le_of_ne h (fun heq ↦
    (ord_add_one_lt_of_le_limit hl heq.ge).ne heq.symm))

private abbrev memIicSelf {α : Ordinal.{u}} : α ∈ Set.Iic α := le_refl α

private lemma map_eqToIso_inv_hom (F : Type u ⥤ Type u) {X Y : Type u} (h : X = Y) :
    F.map (eqToIso h).inv ≫ F.map (eqToIso h).hom = 𝟙 (F.obj Y) := by
  rw [← F.map_comp, Iso.inv_hom_id, F.map_id]

private lemma map_map_eqToIso_inv_hom (F : Type u ⥤ Type u) {X Y : Type u} (h : X = Y) :
    F.map (F.map (eqToIso h).inv) ≫ F.map (F.map (eqToIso h).hom) = 𝟙 (F.obj (F.obj Y)) := by
  rw [← F.map_comp, map_eqToIso_inv_hom, F.map_id]

private lemma small_Iio_op (α : Ordinal.{u}) : Small.{u} (Set.Iio α)ᵒᵖ :=
  small_map (Opposite.equivToOpposite (α := Set.Iio α)).symm

private lemma hasLimit_Iio_op {α : Ordinal.{u}} (G : (Set.Iio α)ᵒᵖ ⥤ Type u) : HasLimit G := by
  have : Small.{u} (Set.Iio α)ᵒᵖ := small_Iio_op α
  exact Types.hasLimit G

/-! ## Initial segments of the terminal-coalgebra chain -/

/-- Restriction of a contravariant diagram on `Set.Iic α` to `Set.Iio β` for `β ≤ α`. -/
abbrev restrictIioOp {α β : Ordinal.{u}} (D : (Set.Iic α)ᵒᵖ ⥤ Type u) (h : β ≤ α) :
    (Set.Iio β)ᵒᵖ ⥤ Type u where
  obj x := D.obj (op ⟨x.unop.1, (Set.mem_Iio.mp x.unop.2).le.trans h⟩)
  map f := D.map (homOfLE (leOfHom f.unop)).op
  map_id x := D.map_id (op ⟨x.unop.1, (Set.mem_Iio.mp x.unop.2).le.trans h⟩)
  map_comp _ _ := by rw [← D.map_comp]; rfl

/-- Cone with vertex `D.obj (op ⟨β, h⟩)` over `restrictIioOp D h`. -/
abbrev coneAt {α β : Ordinal.{u}} (D : (Set.Iic α)ᵒᵖ ⥤ Type u) (h : β ≤ α) :
    Cone (restrictIioOp D h) where
  pt := D.obj (op ⟨β, h⟩)
  π :=
    { app := fun x ↦ D.map (homOfLE (Set.mem_Iio.mp x.unop.2).le :
        (⟨x.unop.1, (Set.mem_Iio.mp x.unop.2).le.trans h⟩ : Set.Iic α) ⟶ ⟨β, h⟩).op
      naturality := fun {_ _} _ ↦ by
        change 𝟙 _ ≫ D.map _ = D.map _ ≫ D.map _
        rw [Category.id_comp, ← D.map_comp]
        rfl }

/-- Initial segment of the terminal-coalgebra chain of `F` up to ordinal `α`. -/
structure TermChainUpTo (F : Type u ⥤ Type u) (α : Ordinal.{u}) where
  /-- Underlying contravariant functor `(Set.Iic α)ᵒᵖ ⥤ Type u`. -/
  functor : (Set.Iic α)ᵒᵖ ⥤ Type u
  /-- Identification `F^0 1 ≅ 1`. -/
  isoZero : functor.obj (op ⟨0, OrderBot.bot_le α⟩) ≅ PUnit.{u + 1}
  /-- Identification `F^{β+1} 1 ≅ F(F^β 1)` for `β + 1 ≤ α`. -/
  isoSucc : ∀ (β : Ordinal.{u}) (h : β + 1 ≤ α),
    functor.obj (op ⟨β + 1, h⟩) ≅ F.obj (functor.obj (op ⟨β, (ord_le_add_one β).trans h⟩))
  /-- Natural family of connecting steps `t_{β+1, β} : F(F^β 1) ⟶ F^β 1` for all `β ≤ α`. -/
  step : functor ⋙ F ⟶ functor
  /-- Compatibility of `step` with `t_{β+1, β}` for `β + 1 ≤ α`. -/
  step_succ : ∀ (β : Ordinal.{u}) (h : β + 1 ≤ α),
    (isoSucc β h).hom ≫ step.app (op ⟨β, (ord_le_add_one β).trans h⟩) =
      functor.map (homOfLE (ord_le_add_one β) :
        (⟨β, (ord_le_add_one β).trans h⟩ : Set.Iic α) ⟶ ⟨β + 1, h⟩).op
  /-- Successor formula `step_{β+1} = F(step_β)` under `isoSucc`. -/
  step_at_succ : ∀ (β : Ordinal.{u}) (h : β + 1 ≤ α),
    step.app (op ⟨β + 1, h⟩) ≫ (isoSucc β h).hom =
      F.map (isoSucc β h).hom ≫ F.map (step.app (op ⟨β, (ord_le_add_one β).trans h⟩))
  /-- Limit condition at every limit ordinal `l ≤ α`. -/
  isLimit_at : ∀ (l : Ordinal.{u}) (hl : l ≤ α),
    Order.IsSuccLimit l → Nonempty (IsLimit (coneAt functor hl))

namespace TermChainUpTo

/-- Top object `F^α 1` of a chain up to `α`. -/
abbrev top {F : Type u ⥤ Type u} {α : Ordinal.{u}} (D : TermChainUpTo F α) : Type u :=
  D.functor.obj (op ⟨α, Set.mem_Iic.mpr (le_refl α)⟩)

/-- Functoriality at successors `t_{γ+1, β+1} = F t_{γ, β}` under `isoSucc`. -/
theorem map_succ {F : Type u ⥤ Type u} {α : Ordinal.{u}} (D : TermChainUpTo F α)
    {β γ : Ordinal.{u}} (hγ : γ + 1 ≤ α) (hβγ : β ≤ γ) :
    D.functor.map (homOfLE (ord_add_one_le hβγ) :
        (⟨β + 1, (ord_add_one_le hβγ).trans hγ⟩ : Set.Iic α) ⟶ ⟨γ + 1, hγ⟩).op ≫
      (D.isoSucc β ((ord_add_one_le hβγ).trans hγ)).hom =
    (D.isoSucc γ hγ).hom ≫
      F.map (D.functor.map (homOfLE hβγ :
        (⟨β, (ord_le_add_one β).trans ((ord_add_one_le hβγ).trans hγ)⟩ : Set.Iic α) ⟶
          ⟨γ, (ord_le_add_one γ).trans hγ⟩).op) := by
  rcases hβγ.eq_or_lt with rfl | hlt
  · simp only [homOfLE_refl, op_id, D.functor.map_id, F.map_id, Category.id_comp, Category.comp_id]
  · have hβ1γ : β + 1 ≤ γ := ord_add_one_le_of_lt hlt
    have hβ1α : β + 1 ≤ α := (ord_add_one_le hβγ).trans hγ
    have hγα : γ ≤ α := (ord_le_add_one γ).trans hγ
    have hβα : β ≤ α := (ord_le_add_one β).trans hβ1α
    have hcomp : D.functor.map (homOfLE (ord_add_one_le hβγ) :
          (⟨β + 1, hβ1α⟩ : Set.Iic α) ⟶ ⟨γ + 1, hγ⟩).op =
        D.functor.map (homOfLE (ord_le_add_one γ) : (⟨γ, hγα⟩ : Set.Iic α) ⟶ ⟨γ + 1, hγ⟩).op ≫
          D.functor.map (homOfLE hβ1γ : (⟨β + 1, hβ1α⟩ : Set.Iic α) ⟶ ⟨γ, hγα⟩).op := by
      rw [← D.functor.map_comp]; rfl
    have hcomp2 : D.functor.map (homOfLE hβγ : (⟨β, hβα⟩ : Set.Iic α) ⟶ ⟨γ, hγα⟩).op =
        D.functor.map (homOfLE hβ1γ : (⟨β + 1, hβ1α⟩ : Set.Iic α) ⟶ ⟨γ, hγα⟩).op ≫
          D.functor.map (homOfLE (ord_le_add_one β) :
            (⟨β, hβα⟩ : Set.Iic α) ⟶ ⟨β + 1, hβ1α⟩).op := by
      rw [← D.functor.map_comp]; rfl
    have hnat := D.step.naturality (homOfLE hβ1γ : (⟨β + 1, hβ1α⟩ : Set.Iic α) ⟶ ⟨γ, hγα⟩).op
    change F.map (D.functor.map (homOfLE hβ1γ : (⟨β + 1, hβ1α⟩ : Set.Iic α) ⟶ ⟨γ, hγα⟩).op) ≫
        D.step.app (op ⟨β + 1, hβ1α⟩) =
      D.step.app (op ⟨γ, hγα⟩) ≫
        D.functor.map (homOfLE hβ1γ : (⟨β + 1, hβ1α⟩ : Set.Iic α) ⟶ ⟨γ, hγα⟩).op at hnat
    calc D.functor.map (homOfLE (ord_add_one_le hβγ) :
            (⟨β + 1, hβ1α⟩ : Set.Iic α) ⟶ ⟨γ + 1, hγ⟩).op ≫ (D.isoSucc β hβ1α).hom
        = (D.isoSucc γ hγ).hom ≫
            (D.step.app (op ⟨γ, hγα⟩) ≫
              D.functor.map (homOfLE hβ1γ : (⟨β + 1, hβ1α⟩ : Set.Iic α) ⟶ ⟨γ, hγα⟩).op) ≫
            (D.isoSucc β hβ1α).hom := by
          rw [hcomp, ← D.step_succ γ hγ]; simp only [Category.assoc]
      _ = (D.isoSucc γ hγ).hom ≫
            F.map (D.functor.map (homOfLE hβ1γ : (⟨β + 1, hβ1α⟩ : Set.Iic α) ⟶ ⟨γ, hγα⟩).op) ≫
            D.step.app (op ⟨β + 1, hβ1α⟩) ≫ (D.isoSucc β hβ1α).hom := by
          rw [← hnat, Category.assoc]
      _ = (D.isoSucc γ hγ).hom ≫
            F.map (D.functor.map (homOfLE hβ1γ : (⟨β + 1, hβ1α⟩ : Set.Iic α) ⟶ ⟨γ, hγα⟩).op) ≫
            F.map (D.isoSucc β hβ1α).hom ≫ F.map (D.step.app (op ⟨β, hβα⟩)) := by
          rw [D.step_at_succ β hβ1α]
      _ = (D.isoSucc γ hγ).hom ≫
            F.map (D.functor.map (homOfLE hβ1γ : (⟨β + 1, hβ1α⟩ : Set.Iic α) ⟶ ⟨γ, hγα⟩).op ≫
              (D.isoSucc β hβ1α).hom ≫ D.step.app (op ⟨β, hβα⟩)) := by
          simp only [← F.map_comp]
      _ = (D.isoSucc γ hγ).hom ≫
            F.map (D.functor.map (homOfLE hβγ : (⟨β, hβα⟩ : Set.Iic α) ⟶ ⟨γ, hγα⟩).op) := by
          rw [D.step_succ β hβ1α, ← hcomp2]

/-- Restrict a `TermChainUpTo F α` to any `β ≤ α`. -/
abbrev restrict {F : Type u ⥤ Type u} {α β : Ordinal.{u}} (D : TermChainUpTo F α) (h : β ≤ α) :
    TermChainUpTo F β where
  functor :=
    { obj := fun x ↦ D.functor.obj (op ⟨x.unop.1, (Set.mem_Iic.mp x.unop.2).trans h⟩)
      map := fun f ↦ D.functor.map (homOfLE (leOfHom f.unop)).op
      map_id := fun x ↦ D.functor.map_id (op ⟨x.unop.1, (Set.mem_Iic.mp x.unop.2).trans h⟩)
      map_comp := fun _ _ ↦ by rw [← D.functor.map_comp]; rfl }
  isoZero := D.isoZero
  isoSucc γ hγ := D.isoSucc γ (hγ.trans h)
  step :=
    { app := fun x ↦ D.step.app (op ⟨x.unop.1, (Set.mem_Iic.mp x.unop.2).trans h⟩)
      naturality := fun {x y} f ↦ by
        exact D.step.naturality (homOfLE (leOfHom f.unop) :
          (⟨y.unop.1, (Set.mem_Iic.mp y.unop.2).trans h⟩ : Set.Iic α) ⟶
            ⟨x.unop.1, (Set.mem_Iic.mp x.unop.2).trans h⟩).op }
  step_succ γ hγ := D.step_succ γ (hγ.trans h)
  step_at_succ γ hγ := D.step_at_succ γ (hγ.trans h)
  isLimit_at l hl hlim := D.isLimit_at l (hl.trans h) hlim

/-- Predicate characterizing the Lemma 3.6(1) natural transformation on an initial segment. -/
@[expose]
def IsNatTransLift {H F : Type u ⥤ Type u} {α : Ordinal.{u}} (ε : H ⟶ F)
    (D₁ : TermChainUpTo H α) (D₂ : TermChainUpTo F α) (η : D₁.functor ⟶ D₂.functor) : Prop :=
  ∀ (β : Ordinal.{u}) (h : β + 1 ≤ α),
    η.app (op ⟨β + 1, h⟩) ≫ (D₂.isoSucc β h).hom =
      (D₁.isoSucc β h).hom ≫ ε.app (D₁.functor.obj (op ⟨β, (ord_le_add_one β).trans h⟩)) ≫
        F.map (η.app (op ⟨β, (ord_le_add_one β).trans h⟩))

/-- Uniqueness of Lemma 3.6(1) lifts on any initial segment `Set.Iic α`. -/
theorem natTransLift_unique {H F : Type u ⥤ Type u} {α : Ordinal.{u}} (ε : H ⟶ F)
    (D₁ : TermChainUpTo H α) (D₂ : TermChainUpTo F α) {η₁ η₂ : D₁.functor ⟶ D₂.functor}
    (h₁ : IsNatTransLift ε D₁ D₂ η₁) (h₂ : IsNatTransLift ε D₁ D₂ η₂) : η₁ = η₂ := by
  apply NatTrans.ext
  funext x
  cases x with | op x =>
  obtain ⟨β, hβα⟩ := x
  induction β using Ordinal.limitRecOn with
  | zero =>
    apply (Iso.cancel_iso_hom_right _ _ D₂.isoZero).mp
    exact toUnit_eq _ _
  | add_one δ ih =>
    apply (Iso.cancel_iso_hom_right _ _ (D₂.isoSucc δ hβα)).mp
    rw [h₁ δ hβα, h₂ δ hβα, ih ((ord_le_add_one δ).trans hβα)]
  | limit l hl ih =>
    obtain ⟨hlim⟩ := D₂.isLimit_at l hβα hl
    apply hlim.hom_ext
    intro y
    cases y with | op y =>
    have hy : y.1 ≤ α := (Set.mem_Iio.mp y.2).le.trans hβα
    have hnat₁ := η₁.naturality
      (homOfLE (Set.mem_Iio.mp y.2).le : (⟨y.1, hy⟩ : Set.Iic α) ⟶ ⟨l, hβα⟩).op
    have hnat₂ := η₂.naturality
      (homOfLE (Set.mem_Iio.mp y.2).le : (⟨y.1, hy⟩ : Set.Iic α) ⟶ ⟨l, hβα⟩).op
    change η₁.app (op ⟨l, hβα⟩) ≫
        D₂.functor.map (homOfLE (Set.mem_Iio.mp y.2).le : (⟨y.1, hy⟩ : Set.Iic α) ⟶ ⟨l, hβα⟩).op =
      η₂.app (op ⟨l, hβα⟩) ≫
        D₂.functor.map (homOfLE (Set.mem_Iio.mp y.2).le : (⟨y.1, hy⟩ : Set.Iic α) ⟶ ⟨l, hβα⟩).op
    rw [← hnat₁, ← hnat₂, ih y.1 (Set.mem_Iio.mp y.2) hy]

/-- Every Lemma 3.6(1) lift commutes with the `step` natural transformations. -/
theorem natTransLift_step {H F : Type u ⥤ Type u} {α : Ordinal.{u}} (ε : H ⟶ F)
    (D₁ : TermChainUpTo H α) (D₂ : TermChainUpTo F α) {η : D₁.functor ⟶ D₂.functor}
    (hη : IsNatTransLift ε D₁ D₂ η) (β : Ordinal.{u}) (hβ : β ≤ α) :
    ε.app (D₁.functor.obj (op ⟨β, hβ⟩)) ≫ F.map (η.app (op ⟨β, hβ⟩)) ≫ D₂.step.app (op ⟨β, hβ⟩) =
      D₁.step.app (op ⟨β, hβ⟩) ≫ η.app (op ⟨β, hβ⟩) := by
  induction β using Ordinal.limitRecOn with
  | zero =>
    apply (Iso.cancel_iso_hom_right _ _ D₂.isoZero).mp
    exact toUnit_eq _ _
  | add_one δ ih =>
    have hδ : δ ≤ α := (ord_le_add_one δ).trans hβ
    apply (Iso.cancel_iso_hom_right _ _ (D₂.isoSucc δ hβ)).mp
    have hL : (ε.app (D₁.functor.obj (op ⟨δ + 1, hβ⟩)) ≫ F.map (η.app (op ⟨δ + 1, hβ⟩)) ≫
          D₂.step.app (op ⟨δ + 1, hβ⟩)) ≫ (D₂.isoSucc δ hβ).hom =
        H.map (D₁.isoSucc δ hβ).hom ≫ H.map (D₁.step.app (op ⟨δ, hδ⟩)) ≫
          ε.app (D₁.functor.obj (op ⟨δ, hδ⟩)) ≫ F.map (η.app (op ⟨δ, hδ⟩)) := by
      calc (ε.app (D₁.functor.obj (op ⟨δ + 1, hβ⟩)) ≫ F.map (η.app (op ⟨δ + 1, hβ⟩)) ≫
              D₂.step.app (op ⟨δ + 1, hβ⟩)) ≫ (D₂.isoSucc δ hβ).hom
          = ε.app (D₁.functor.obj (op ⟨δ + 1, hβ⟩)) ≫ F.map (η.app (op ⟨δ + 1, hβ⟩)) ≫
              F.map (D₂.isoSucc δ hβ).hom ≫ F.map (D₂.step.app (op ⟨δ, hδ⟩)) := by
            simp only [Category.assoc, D₂.step_at_succ δ hβ]
        _ = ε.app (D₁.functor.obj (op ⟨δ + 1, hβ⟩)) ≫
              F.map (η.app (op ⟨δ + 1, hβ⟩) ≫ (D₂.isoSucc δ hβ).hom) ≫
              F.map (D₂.step.app (op ⟨δ, hδ⟩)) := by
            rw [← Category.assoc (F.map (η.app _)), ← F.map_comp]
        _ = ε.app (D₁.functor.obj (op ⟨δ + 1, hβ⟩)) ≫
              F.map (D₁.isoSucc δ hβ).hom ≫
              F.map (ε.app (D₁.functor.obj (op ⟨δ, hδ⟩)) ≫ F.map (η.app (op ⟨δ, hδ⟩)) ≫
                D₂.step.app (op ⟨δ, hδ⟩)) := by
            rw [hη δ hβ]; simp only [F.map_comp, Category.assoc]
        _ = H.map (D₁.isoSucc δ hβ).hom ≫ ε.app (H.obj (D₁.functor.obj (op ⟨δ, hδ⟩))) ≫
              F.map (D₁.step.app (op ⟨δ, hδ⟩) ≫ η.app (op ⟨δ, hδ⟩)) := by
            have hnatIso : H.map (D₁.isoSucc δ hβ).hom ≫
                ε.app (H.obj (D₁.functor.obj (op ⟨δ, hδ⟩))) =
                ε.app (D₁.functor.obj (op ⟨δ + 1, hβ⟩)) ≫ F.map (D₁.isoSucc δ hβ).hom :=
              ε.naturality (D₁.isoSucc δ hβ).hom
            rw [ih hδ, ← Category.assoc (ε.app _), ← hnatIso, Category.assoc]
        _ = H.map (D₁.isoSucc δ hβ).hom ≫ H.map (D₁.step.app (op ⟨δ, hδ⟩)) ≫
              ε.app (D₁.functor.obj (op ⟨δ, hδ⟩)) ≫ F.map (η.app (op ⟨δ, hδ⟩)) := by
            have hnat : H.map (D₁.step.app (op ⟨δ, hδ⟩)) ≫ ε.app (D₁.functor.obj (op ⟨δ, hδ⟩)) =
                ε.app (H.obj (D₁.functor.obj (op ⟨δ, hδ⟩))) ≫ F.map (D₁.step.app (op ⟨δ, hδ⟩)) :=
              ε.naturality (D₁.step.app (op ⟨δ, hδ⟩))
            rw [F.map_comp, ← Category.assoc (ε.app _), ← hnat, Category.assoc]
    have hR : (D₁.step.app (op ⟨δ + 1, hβ⟩) ≫ η.app (op ⟨δ + 1, hβ⟩)) ≫ (D₂.isoSucc δ hβ).hom =
        H.map (D₁.isoSucc δ hβ).hom ≫ H.map (D₁.step.app (op ⟨δ, hδ⟩)) ≫
          ε.app (D₁.functor.obj (op ⟨δ, hδ⟩)) ≫ F.map (η.app (op ⟨δ, hδ⟩)) := by
      rw [Category.assoc, hη δ hβ, ← Category.assoc, D₁.step_at_succ δ hβ, Category.assoc]
    exact hL.trans hR.symm
  | limit l hl ih =>
    obtain ⟨hlim⟩ := D₂.isLimit_at l hβ hl
    apply hlim.hom_ext
    intro y
    cases y with | op y =>
    have hy : y.1 ≤ α := (Set.mem_Iio.mp y.2).le.trans hβ
    have hyl : y.1 ≤ l := (Set.mem_Iio.mp y.2).le
    have hπ : (coneAt D₂.functor hβ).π.app (op y) =
        D₂.functor.map (homOfLE hyl : (⟨y.1, hy⟩ : Set.Iic α) ⟶ ⟨l, hβ⟩).op := rfl
    rw [hπ]
    have hL : (ε.app (D₁.functor.obj (op ⟨l, hβ⟩)) ≫ F.map (η.app (op ⟨l, hβ⟩)) ≫
          D₂.step.app (op ⟨l, hβ⟩)) ≫
          D₂.functor.map (homOfLE hyl : (⟨y.1, hy⟩ : Set.Iic α) ⟶ ⟨l, hβ⟩).op =
        H.map (D₁.functor.map (homOfLE hyl : (⟨y.1, hy⟩ : Set.Iic α) ⟶ ⟨l, hβ⟩).op) ≫
          D₁.step.app (op ⟨y.1, hy⟩) ≫ η.app (op ⟨y.1, hy⟩) := by
      have hnat2 := D₂.step.naturality (homOfLE hyl : (⟨y.1, hy⟩ : Set.Iic α) ⟶ ⟨l, hβ⟩).op
      change F.map (D₂.functor.map (homOfLE hyl : (⟨y.1, hy⟩ : Set.Iic α) ⟶ ⟨l, hβ⟩).op) ≫
          D₂.step.app (op ⟨y.1, hy⟩) =
        D₂.step.app (op ⟨l, hβ⟩) ≫
          D₂.functor.map (homOfLE hyl : (⟨y.1, hy⟩ : Set.Iic α) ⟶ ⟨l, hβ⟩).op at hnat2
      have hnatη := η.naturality (homOfLE hyl : (⟨y.1, hy⟩ : Set.Iic α) ⟶ ⟨l, hβ⟩).op
      calc (ε.app (D₁.functor.obj (op ⟨l, hβ⟩)) ≫ F.map (η.app (op ⟨l, hβ⟩)) ≫
              D₂.step.app (op ⟨l, hβ⟩)) ≫
              D₂.functor.map (homOfLE hyl : (⟨y.1, hy⟩ : Set.Iic α) ⟶ ⟨l, hβ⟩).op
          = ε.app (D₁.functor.obj (op ⟨l, hβ⟩)) ≫ F.map (η.app (op ⟨l, hβ⟩)) ≫
              F.map (D₂.functor.map (homOfLE hyl : (⟨y.1, hy⟩ : Set.Iic α) ⟶ ⟨l, hβ⟩).op) ≫
              D₂.step.app (op ⟨y.1, hy⟩) := by
            simp only [Category.assoc]; rw [← hnat2]
        _ = ε.app (D₁.functor.obj (op ⟨l, hβ⟩)) ≫
              F.map (D₁.functor.map (homOfLE hyl : (⟨y.1, hy⟩ : Set.Iic α) ⟶ ⟨l, hβ⟩).op ≫
                η.app (op ⟨y.1, hy⟩)) ≫ D₂.step.app (op ⟨y.1, hy⟩) := by
            rw [← Category.assoc (F.map (η.app _)), ← F.map_comp, ← hnatη]
        _ = H.map (D₁.functor.map (homOfLE hyl : (⟨y.1, hy⟩ : Set.Iic α) ⟶ ⟨l, hβ⟩).op) ≫
              ε.app (D₁.functor.obj (op ⟨y.1, hy⟩)) ≫ F.map (η.app (op ⟨y.1, hy⟩)) ≫
              D₂.step.app (op ⟨y.1, hy⟩) := by
            rw [F.map_comp, ← Category.assoc (ε.app _), ← Category.assoc (ε.app _),
              ← ε.naturality]
            simp only [Category.assoc]
        _ = H.map (D₁.functor.map (homOfLE hyl : (⟨y.1, hy⟩ : Set.Iic α) ⟶ ⟨l, hβ⟩).op) ≫
              D₁.step.app (op ⟨y.1, hy⟩) ≫ η.app (op ⟨y.1, hy⟩) := by
            rw [ih y.1 (Set.mem_Iio.mp y.2) hy]
    have hR : (D₁.step.app (op ⟨l, hβ⟩) ≫ η.app (op ⟨l, hβ⟩)) ≫
          D₂.functor.map (homOfLE hyl : (⟨y.1, hy⟩ : Set.Iic α) ⟶ ⟨l, hβ⟩).op =
        H.map (D₁.functor.map (homOfLE hyl : (⟨y.1, hy⟩ : Set.Iic α) ⟶ ⟨l, hβ⟩).op) ≫
          D₁.step.app (op ⟨y.1, hy⟩) ≫ η.app (op ⟨y.1, hy⟩) := by
      have hnat1 := D₁.step.naturality (homOfLE hyl : (⟨y.1, hy⟩ : Set.Iic α) ⟶ ⟨l, hβ⟩).op
      change H.map (D₁.functor.map (homOfLE hyl : (⟨y.1, hy⟩ : Set.Iic α) ⟶ ⟨l, hβ⟩).op) ≫
          D₁.step.app (op ⟨y.1, hy⟩) =
        D₁.step.app (op ⟨l, hβ⟩) ≫
          D₁.functor.map (homOfLE hyl : (⟨y.1, hy⟩ : Set.Iic α) ⟶ ⟨l, hβ⟩).op at hnat1
      rw [Category.assoc,
        ← η.naturality (homOfLE hyl : (⟨y.1, hy⟩ : Set.Iic α) ⟶ ⟨l, hβ⟩).op,
        ← Category.assoc, ← hnat1, Category.assoc]
    exact hL.trans hR.symm

/-- Existence of the Lemma 3.6(1) lift on any initial segment `Set.Iic α`. -/
noncomputable def natTransLift {H F : Type u ⥤ Type u} {α : Ordinal.{u}} (ε : H ⟶ F)
    (D₁ : TermChainUpTo H α) (D₂ : TermChainUpTo F α) :
    { η : D₁.functor ⟶ D₂.functor // IsNatTransLift ε D₁ D₂ η } := by
  induction α using Ordinal.limitRecOn with
  | zero =>
    refine ⟨{
      app := fun x ↦
        have hx : x.unop.1 = 0 := le_antisymm x.unop.2 (OrderBot.bot_le _)
        (D₁.functor.mapIso (eqToIso (by cases x with | op y => cases y; subst hx; rfl))).hom ≫
          D₁.isoZero.hom ≫ D₂.isoZero.inv ≫
          (D₂.functor.mapIso (eqToIso (by cases x with | op y => cases y; subst hx; rfl))).inv
      naturality := fun {x y} _ ↦ by
        have hx : x.unop.1 = 0 := le_antisymm x.unop.2 (OrderBot.bot_le _)
        have hy : y.unop.1 = 0 := le_antisymm y.unop.2 (OrderBot.bot_le _)
        cases x with | op x =>
        cases y with | op y =>
        cases x; cases y; subst hx hy
        simp only [eqToIso_refl, Functor.mapIso_refl, Iso.refl_hom, Iso.refl_inv,
          Category.id_comp, Category.comp_id]
        apply (Iso.cancel_iso_hom_right _ _ D₂.isoZero).mp
        exact toUnit_eq _ _ }, fun β h ↦ absurd h (ord_not_add_one_le_zero β)⟩
  | add_one γ ih =>
    have hγ : γ ≤ γ + 1 := ord_le_add_one γ
    obtain ⟨η₀, hη₀⟩ := ih (D₁.restrict hγ) (D₂.restrict hγ)
    let ηTop : D₁.top ⟶ D₂.top :=
      (D₁.isoSucc γ (le_refl _)).hom ≫ ε.app (D₁.functor.obj (op ⟨γ, hγ⟩)) ≫
        F.map (η₀.app (op ⟨γ, memIicSelf⟩)) ≫ (D₂.isoSucc γ (le_refl _)).inv
    let appFn : ∀ x : (Set.Iic (γ + 1))ᵒᵖ, D₁.functor.obj x ⟶ D₂.functor.obj x := fun x ↦
      if hx : x.unop.1 ≤ γ then
        η₀.app (op ⟨x.unop.1, hx⟩)
      else
        have hEq : x.unop.1 = γ + 1 := le_antisymm x.unop.2 (by
          by_contra hlt
          exact hx (ord_le_of_lt_add_one (lt_of_not_ge hlt)))
        (D₁.functor.mapIso (eqToIso (by
            cases x with | op y => cases y; exact congrArg op (Subtype.ext hEq)))).hom ≫
          ηTop ≫
          (D₂.functor.mapIso (eqToIso (by
            cases x with | op y => cases y; exact congrArg op (Subtype.ext hEq)))).inv
    have hstep : ηTop ≫ D₂.functor.map (homOfLE hγ).op =
        D₁.functor.map (homOfLE hγ).op ≫ η₀.app (op ⟨γ, memIicSelf⟩) := by
      have hst : ε.app (D₁.functor.obj (op ⟨γ, hγ⟩)) ≫
            F.map (η₀.app (op ⟨γ, memIicSelf⟩)) ≫ D₂.step.app (op ⟨γ, hγ⟩) =
          D₁.step.app (op ⟨γ, hγ⟩) ≫ η₀.app (op ⟨γ, memIicSelf⟩) :=
        natTransLift_step ε (D₁.restrict hγ) (D₂.restrict hγ) hη₀ γ (le_refl γ)
      have h2 := D₂.step_succ γ (le_refl (γ + 1))
      change (D₂.isoSucc γ (le_refl _)).hom ≫ D₂.step.app (op ⟨γ, hγ⟩) =
        D₂.functor.map (homOfLE hγ).op at h2
      have h1 := D₁.step_succ γ (le_refl (γ + 1))
      change (D₁.isoSucc γ (le_refl _)).hom ≫ D₁.step.app (op ⟨γ, hγ⟩) =
        D₁.functor.map (homOfLE hγ).op at h1
      calc ηTop ≫ D₂.functor.map (homOfLE hγ).op
          = (D₁.isoSucc γ (le_refl _)).hom ≫ ε.app (D₁.functor.obj (op ⟨γ, hγ⟩)) ≫
              F.map (η₀.app (op ⟨γ, memIicSelf⟩)) ≫
              ((D₂.isoSucc γ (le_refl _)).inv ≫ D₂.functor.map (homOfLE hγ).op) := by
            dsimp only [ηTop]
            simp only [Category.assoc]
        _ = (D₁.isoSucc γ (le_refl _)).hom ≫ ε.app (D₁.functor.obj (op ⟨γ, hγ⟩)) ≫
              F.map (η₀.app (op ⟨γ, memIicSelf⟩)) ≫ D₂.step.app (op ⟨γ, hγ⟩) := by
            rw [← h2, Iso.inv_hom_id_assoc]
        _ = (D₁.isoSucc γ (le_refl _)).hom ≫
              D₁.step.app (op ⟨γ, hγ⟩) ≫ η₀.app (op ⟨γ, memIicSelf⟩) := by
            rw [hst]
        _ = D₁.functor.map (homOfLE hγ).op ≫ η₀.app (op ⟨γ, memIicSelf⟩) := by
            rw [← Category.assoc, h1]
    refine ⟨{
      app := appFn
      naturality := fun {x y} f ↦ by
        have hle : y.unop.1 ≤ x.unop.1 := leOfHom f.unop
        by_cases hx : x.unop.1 ≤ γ
        · have hy : y.unop.1 ≤ γ := hle.trans hx
          change D₁.functor.map f ≫ appFn y = appFn x ≫ D₂.functor.map f
          dsimp only [appFn]; split_ifs
          exact η₀.naturality (homOfLE hle : (⟨y.unop.1, hy⟩ : Set.Iic γ) ⟶ ⟨x.unop.1, hx⟩).op
        · have hxEq : x.unop.1 = γ + 1 := le_antisymm x.unop.2 (by
            by_contra hlt
            exact hx (ord_le_of_lt_add_one (lt_of_not_ge hlt)))
          cases x with | op x =>
          cases x with | mk xv hxle =>
          dsimp only [unop_op] at hx hxEq
          obtain rfl : xv = γ + 1 := hxEq
          by_cases hy : y.unop.1 ≤ γ
          · change D₁.functor.map f ≫ appFn y = appFn (op ⟨γ + 1, hxle⟩) ≫ D₂.functor.map f
            dsimp only [appFn]; split_ifs
            simp only [eqToIso_refl, Functor.mapIso_refl, Iso.refl_hom, Iso.refl_inv,
              Category.id_comp, Category.comp_id]
            have hf1 : D₁.functor.map f =
                D₁.functor.map (homOfLE hγ).op ≫
                  (D₁.restrict hγ).functor.map
                    (homOfLE hy : (⟨y.unop.1, hy⟩ : Set.Iic γ) ⟶ ⟨γ, memIicSelf⟩).op := by
              change D₁.functor.map f = D₁.functor.map _ ≫ D₁.functor.map _
              rw [← D₁.functor.map_comp]; rfl
            have hf2 : D₂.functor.map f =
                D₂.functor.map (homOfLE hγ).op ≫
                  (D₂.restrict hγ).functor.map
                    (homOfLE hy : (⟨y.unop.1, hy⟩ : Set.Iic γ) ⟶ ⟨γ, memIicSelf⟩).op := by
              change D₂.functor.map f = D₂.functor.map _ ≫ D₂.functor.map _
              rw [← D₂.functor.map_comp]; rfl
            rw [hf1, hf2, Category.assoc,
              η₀.naturality (homOfLE hy : (⟨y.unop.1, hy⟩ : Set.Iic γ) ⟶ ⟨γ, memIicSelf⟩).op,
              ← Category.assoc, ← hstep, Category.assoc]
          · have hyEq : y.unop.1 = γ + 1 := le_antisymm y.unop.2 (by
              by_contra hlt
              exact hy (ord_le_of_lt_add_one (lt_of_not_ge hlt)))
            cases y with | op y =>
            cases y with | mk yv hyle =>
            dsimp only [unop_op] at hy hyEq
            obtain rfl : yv = γ + 1 := hyEq
            have hf : f = 𝟙 _ := Subsingleton.elim _ _
            rw [hf, D₁.functor.map_id, D₂.functor.map_id, Category.id_comp, Category.comp_id] },
      fun β hβ ↦ by
        have hβγ : β ≤ γ := ord_le_of_lt_add_one (ord_lt_of_add_one_le hβ)
        by_cases hβ1 : β + 1 ≤ γ
        · change appFn (op ⟨β + 1, hβ⟩) ≫ (D₂.isoSucc β hβ).hom =
            (D₁.isoSucc β hβ).hom ≫ ε.app _ ≫ F.map (appFn (op ⟨β, (ord_le_add_one β).trans hβ⟩))
          dsimp only [appFn]; split_ifs
          exact hη₀ β hβ1
        · have hEq : β = γ := le_antisymm hβγ (by
            by_contra hlt
            exact hβ1 (ord_add_one_le_of_lt (lt_of_not_ge hlt)))
          subst β
          change appFn (op ⟨γ + 1, hβ⟩) ≫ (D₂.isoSucc γ hβ).hom =
            (D₁.isoSucc γ hβ).hom ≫ ε.app _ ≫ F.map (appFn (op ⟨γ, (ord_le_add_one γ).trans hβ⟩))
          dsimp only [appFn]; split_ifs
          simp only [eqToIso_refl, Functor.mapIso_refl, Iso.refl_hom, Iso.refl_inv,
            Category.id_comp, Category.comp_id, ηTop, Category.assoc, Iso.inv_hom_id]⟩
  | limit l hl ih =>
    let seg : ∀ β (hβ : β < l),
        { η : (D₁.restrict hβ.le).functor ⟶ (D₂.restrict hβ.le).functor //
          IsNatTransLift ε (D₁.restrict hβ.le) (D₂.restrict hβ.le) η } :=
      fun β hβ ↦ ih β hβ (D₁.restrict hβ.le) (D₂.restrict hβ.le)
    have hcompat : ∀ {β₁ β₂ : Ordinal.{u}} (h1 : β₁ < l) (h2 : β₂ < l) (hle : β₁ ≤ β₂),
        (seg β₁ h1).1.app (op ⟨β₁, memIicSelf⟩) = (seg β₂ h2).1.app (op ⟨β₁, hle⟩) := by
      intro β₁ β₂ h1 h2 hle
      let rη : (D₁.restrict h1.le).functor ⟶ (D₂.restrict h1.le).functor :=
        { app := fun x ↦ (seg β₂ h2).1.app (op ⟨x.unop.1, (Set.mem_Iic.mp x.unop.2).trans hle⟩)
          naturality := fun {x y} f ↦
            (seg β₂ h2).1.naturality (homOfLE (leOfHom f.unop) :
              (⟨y.unop.1, (Set.mem_Iic.mp y.unop.2).trans hle⟩ : Set.Iic β₂) ⟶
                ⟨x.unop.1, (Set.mem_Iic.mp x.unop.2).trans hle⟩).op }
      have hr : IsNatTransLift ε (D₁.restrict h1.le) (D₂.restrict h1.le) rη :=
        fun γ hγ ↦ (seg β₂ h2).2 γ (hγ.trans hle)
      have heq := natTransLift_unique ε (D₁.restrict h1.le) (D₂.restrict h1.le) (seg β₁ h1).2 hr
      exact congrArg (fun τ : (D₁.restrict h1.le).functor ⟶ (D₂.restrict h1.le).functor ↦
        τ.app (op ⟨β₁, memIicSelf⟩)) heq
    let hlim := Classical.choice (D₂.isLimit_at l (le_refl l) hl)
    let cTop : Cone (restrictIioOp D₂.functor (le_refl l)) :=
      { pt := D₁.top
        π :=
          { app := fun x ↦
              D₁.functor.map (homOfLE (Set.mem_Iio.mp x.unop.2).le :
                  (⟨x.unop.1, (Set.mem_Iio.mp x.unop.2).le⟩ : Set.Iic l) ⟶ ⟨l, memIicSelf⟩).op ≫
                (seg x.unop.1 (Set.mem_Iio.mp x.unop.2)).1.app
                  (op ⟨x.unop.1, memIicSelf⟩)
            naturality := fun {x y} f ↦ by
              have hle : y.unop.1 ≤ x.unop.1 := leOfHom f.unop
              have hx : x.unop.1 < l := Set.mem_Iio.mp x.unop.2
              have hy : y.unop.1 < l := Set.mem_Iio.mp y.unop.2
              change 𝟙 _ ≫ D₁.functor.map (homOfLE hy.le :
                    (⟨y.unop.1, hy.le⟩ : Set.Iic l) ⟶ ⟨l, memIicSelf⟩).op ≫
                  (seg y.unop.1 hy).1.app (op ⟨y.unop.1, memIicSelf⟩) =
                (D₁.functor.map (homOfLE hx.le :
                    (⟨x.unop.1, hx.le⟩ : Set.Iic l) ⟶ ⟨l, memIicSelf⟩).op ≫
                  (seg x.unop.1 hx).1.app (op ⟨x.unop.1, memIicSelf⟩)) ≫
                  D₂.functor.map (homOfLE hle :
                    (⟨y.unop.1, hy.le⟩ : Set.Iic l) ⟶ ⟨x.unop.1, hx.le⟩).op
              have hnatx := (seg x.unop.1 hx).1.naturality
                (homOfLE hle : (⟨y.unop.1, hle⟩ : Set.Iic x.unop.1) ⟶
                  ⟨x.unop.1, memIicSelf⟩).op
              change D₁.functor.map (homOfLE hle :
                    (⟨y.unop.1, hy.le⟩ : Set.Iic l) ⟶ ⟨x.unop.1, hx.le⟩).op ≫
                  (seg x.unop.1 hx).1.app (op ⟨y.unop.1, hle⟩) =
                (seg x.unop.1 hx).1.app (op ⟨x.unop.1, memIicSelf⟩) ≫
                  D₂.functor.map (homOfLE hle :
                    (⟨y.unop.1, hy.le⟩ : Set.Iic l) ⟶ ⟨x.unop.1, hx.le⟩).op at hnatx
              rw [Category.id_comp, Category.assoc, ← hnatx, ← Category.assoc,
                ← hcompat hy hx hle, ← D₁.functor.map_comp]; rfl } }
    let ηTop : D₁.top ⟶ D₂.top := hlim.lift cTop
    let appFn : ∀ x : (Set.Iic l)ᵒᵖ, D₁.functor.obj x ⟶ D₂.functor.obj x := fun x ↦
      if hx : x.unop.1 < l then
        (seg x.unop.1 hx).1.app (op ⟨x.unop.1, memIicSelf⟩)
      else
        have hEq : x.unop.1 = l := le_antisymm x.unop.2 (le_of_not_gt hx)
        (D₁.functor.mapIso (eqToIso (by
            cases x with | op y => cases y; exact congrArg op (Subtype.ext hEq)))).hom ≫
          ηTop ≫
          (D₂.functor.mapIso (eqToIso (by
            cases x with | op y => cases y; exact congrArg op (Subtype.ext hEq)))).inv
    refine ⟨{
      app := appFn
      naturality := fun {x y} f ↦ by
        have hle : y.unop.1 ≤ x.unop.1 := leOfHom f.unop
        by_cases hx : x.unop.1 < l
        · have hy : y.unop.1 < l := lt_of_le_of_lt hle hx
          change D₁.functor.map f ≫ appFn y = appFn x ≫ D₂.functor.map f
          dsimp only [appFn]; split_ifs
          rw [hcompat hy hx hle]
          exact (seg x.unop.1 hx).1.naturality
            (homOfLE hle : (⟨y.unop.1, hle⟩ : Set.Iic x.unop.1) ⟶ ⟨x.unop.1, memIicSelf⟩).op
        · have hxEq : x.unop.1 = l := le_antisymm x.unop.2 (le_of_not_gt hx)
          cases x with | op x =>
          cases x with | mk xv hxle =>
          dsimp only [unop_op] at hx hxEq
          subst xv
          by_cases hy : y.unop.1 < l
          · change D₁.functor.map f ≫ appFn y = appFn (op ⟨l, hxle⟩) ≫ D₂.functor.map f
            dsimp only [appFn]; split_ifs
            simp only [eqToIso_refl, Functor.mapIso_refl, Iso.refl_hom, Iso.refl_inv,
              Category.id_comp, Category.comp_id]
            exact (hlim.fac cTop (op ⟨y.unop.1, hy⟩)).symm
          · have hyEq : y.unop.1 = l := le_antisymm y.unop.2 (le_of_not_gt hy)
            cases y with | op y =>
            cases y with | mk yv hyle =>
            dsimp only [unop_op] at hy hyEq
            subst yv
            have hf : f = 𝟙 _ := Subsingleton.elim _ _
            rw [hf, D₁.functor.map_id, D₂.functor.map_id, Category.id_comp, Category.comp_id] },
      fun β hβ ↦ by
        have hβ1 : β + 1 < l := ord_add_one_lt_of_le_limit hl hβ
        have hβl : β < l := lt_trans (ord_lt_add_one β) hβ1
        change appFn (op ⟨β + 1, hβ⟩) ≫ (D₂.isoSucc β hβ).hom =
          (D₁.isoSucc β hβ).hom ≫ ε.app _ ≫ F.map (appFn (op ⟨β, (ord_le_add_one β).trans hβ⟩))
        dsimp only [appFn]; split_ifs
        rw [hcompat hβl hβ1 (ord_le_add_one β)]
        exact (seg (β + 1) hβ1).2 β (le_refl _)⟩

/-- Unique isomorphism between any two `TermChainUpTo F α` chains. -/
@[expose]
noncomputable def uniqueIso {F : Type u ⥤ Type u} {α : Ordinal.{u}}
    (D₁ D₂ : TermChainUpTo F α) : D₁.functor ≅ D₂.functor where
  hom := (natTransLift (𝟙 F) D₁ D₂).1
  inv := (natTransLift (𝟙 F) D₂ D₁).1
  hom_inv_id := by
    apply natTransLift_unique (𝟙 F) D₁ D₁
    · intro β h
      simp only [NatTrans.comp_app, Category.assoc]
      rw [(natTransLift (𝟙 F) D₂ D₁).2 β h]
      simp only [NatTrans.id_app, Category.id_comp, ← Category.assoc]
      rw [(natTransLift (𝟙 F) D₁ D₂).2 β h]
      simp only [NatTrans.id_app, Category.id_comp, Category.assoc, ← F.map_comp]
    · intro β h
      simp only [NatTrans.id_app, Category.id_comp, F.map_id, Category.comp_id]
  inv_hom_id := by
    apply natTransLift_unique (𝟙 F) D₂ D₂
    · intro β h
      simp only [NatTrans.comp_app, Category.assoc]
      rw [(natTransLift (𝟙 F) D₁ D₂).2 β h]
      simp only [NatTrans.id_app, Category.id_comp, ← Category.assoc]
      rw [(natTransLift (𝟙 F) D₂ D₁).2 β h]
      simp only [NatTrans.id_app, Category.id_comp, Category.assoc, ← F.map_comp]
    · intro β h
      simp only [NatTrans.id_app, Category.id_comp, F.map_id, Category.comp_id]

theorem uniqueIso_refl {F : Type u ⥤ Type u} {α : Ordinal.{u}} (D : TermChainUpTo F α) :
    (uniqueIso D D).hom = 𝟙 D.functor := by
  apply natTransLift_unique (𝟙 F) D D (natTransLift (𝟙 F) D D).2
  intro β h
  simp only [NatTrans.id_app, Category.id_comp, F.map_id, Category.comp_id]

theorem uniqueIso_trans {F : Type u ⥤ Type u} {α : Ordinal.{u}}
    (D₁ D₂ D₃ : TermChainUpTo F α) :
    (uniqueIso D₁ D₂).hom ≫ (uniqueIso D₂ D₃).hom = (uniqueIso D₁ D₃).hom := by
  apply natTransLift_unique (𝟙 F) D₁ D₃ _ (natTransLift (𝟙 F) D₁ D₃).2
  intro β h
  simp only [NatTrans.comp_app, Category.assoc, uniqueIso]
  rw [(natTransLift (𝟙 F) D₂ D₃).2 β h]
  simp only [NatTrans.id_app, Category.id_comp, ← Category.assoc]
  rw [(natTransLift (𝟙 F) D₁ D₂).2 β h]
  simp only [NatTrans.id_app, Category.id_comp, Category.assoc, ← F.map_comp]

theorem uniqueIso_restrict_refl {F : Type u ⥤ Type u} {α : Ordinal.{u}}
    (D : TermChainUpTo F α) (β : Ordinal.{u}) (hβ : β ≤ α) :
    (uniqueIso (D.restrict (le_refl α)) D).hom.app (op ⟨β, hβ⟩) =
      𝟙 (D.functor.obj (op ⟨β, hβ⟩)) := by
  let idNat : (D.restrict (le_refl α)).functor ⟶ D.functor :=
    { app := fun x ↦ match x with
        | op ⟨γ, hγ⟩ => 𝟙 (D.functor.obj (op ⟨γ, hγ⟩))
      naturality := fun {x y} f ↦ by
        cases x with | op x =>
        cases y with | op y =>
        cases x; cases y
        change D.functor.map f ≫ 𝟙 _ = 𝟙 _ ≫ D.functor.map f
        rw [Category.comp_id, Category.id_comp] }
  have hid : IsNatTransLift (𝟙 F) (D.restrict (le_refl α)) D idNat := by
    intro γ hγ
    change 𝟙 _ ≫ (D.isoSucc γ hγ).hom = (D.isoSucc γ hγ).hom ≫ 𝟙 _ ≫ F.map (𝟙 _)
    rw [F.map_id, Category.id_comp, Category.id_comp, Category.comp_id]
  have heq := natTransLift_unique (𝟙 F) (D.restrict (le_refl α)) D
    (natTransLift (𝟙 F) (D.restrict (le_refl α)) D).2 hid
  exact congrArg (fun τ : (D.restrict (le_refl α)).functor ⟶ D.functor ↦ τ.app (op ⟨β, hβ⟩)) heq

theorem uniqueIso_restrict {F : Type u ⥤ Type u} {α β : Ordinal.{u}}
    (D₁ D₂ : TermChainUpTo F α) (h : β ≤ α) (γ : Ordinal.{u}) (hγ : γ ≤ β) :
    (uniqueIso (D₁.restrict h) (D₂.restrict h)).hom.app (op ⟨γ, hγ⟩) =
      (uniqueIso D₁ D₂).hom.app (op ⟨γ, hγ.trans h⟩) := by
  let rη : (D₁.restrict h).functor ⟶ (D₂.restrict h).functor :=
    { app := fun x ↦ (uniqueIso D₁ D₂).hom.app (op ⟨x.unop.1, (Set.mem_Iic.mp x.unop.2).trans h⟩)
      naturality := fun {x y} f ↦
        (uniqueIso D₁ D₂).hom.naturality (homOfLE (leOfHom f.unop) :
          (⟨y.unop.1, (Set.mem_Iic.mp y.unop.2).trans h⟩ : Set.Iic α) ⟶
            ⟨x.unop.1, (Set.mem_Iic.mp x.unop.2).trans h⟩).op }
  have hr : IsNatTransLift (𝟙 F) (D₁.restrict h) (D₂.restrict h) rη :=
    fun δ hδ ↦ (natTransLift (𝟙 F) D₁ D₂).2 δ (hδ.trans h)
  have heq := natTransLift_unique (𝟙 F) (D₁.restrict h) (D₂.restrict h)
    (natTransLift (𝟙 F) (D₁.restrict h) (D₂.restrict h)).2 hr
  exact congrArg (fun τ : (D₁.restrict h).functor ⟶ (D₂.restrict h).functor ↦
    τ.app (op ⟨γ, hγ⟩)) heq

theorem uniqueIso_step {F : Type u ⥤ Type u} {α : Ordinal.{u}}
    (D₁ D₂ : TermChainUpTo F α) (β : Ordinal.{u}) (hβ : β ≤ α) :
    F.map ((uniqueIso D₁ D₂).hom.app (op ⟨β, hβ⟩)) ≫ D₂.step.app (op ⟨β, hβ⟩) =
      D₁.step.app (op ⟨β, hβ⟩) ≫ (uniqueIso D₁ D₂).hom.app (op ⟨β, hβ⟩) := by
  have h := natTransLift_step (𝟙 F) D₁ D₂ (natTransLift (𝟙 F) D₁ D₂).2 β hβ
  simpa only [NatTrans.id_app, Category.id_comp, uniqueIso] using h

private lemma glue_map_comp {F : Type u ⥤ Type u} {α β γ : Ordinal.{u}}
    (Dα : TermChainUpTo F α) (Dβ : TermChainUpTo F β) (Dγ : TermChainUpTo F γ)
    (h1 : β ≤ α) (h2 : γ ≤ β) :
    Dα.functor.map (homOfLE (h2.trans h1) : (⟨γ, h2.trans h1⟩ : Set.Iic α) ⟶ ⟨α, memIicSelf⟩).op ≫
        (uniqueIso (Dα.restrict (h2.trans h1)) Dγ).hom.app (op ⟨γ, memIicSelf⟩) =
      (Dα.functor.map (homOfLE h1 : (⟨β, h1⟩ : Set.Iic α) ⟶ ⟨α, memIicSelf⟩).op ≫
        (uniqueIso (Dα.restrict h1) Dβ).hom.app (op ⟨β, memIicSelf⟩)) ≫
      (Dβ.functor.map (homOfLE h2 : (⟨γ, h2⟩ : Set.Iic β) ⟶ ⟨β, memIicSelf⟩).op ≫
        (uniqueIso (Dβ.restrict h2) Dγ).hom.app (op ⟨γ, memIicSelf⟩)) := by
  have hnat := (uniqueIso (Dα.restrict h1) Dβ).hom.naturality
    (homOfLE h2 : (⟨γ, h2⟩ : Set.Iic β) ⟶ ⟨β, memIicSelf⟩).op
  change Dα.functor.map (homOfLE h2 : (⟨γ, h2.trans h1⟩ : Set.Iic α) ⟶ ⟨β, h1⟩).op ≫
      (uniqueIso (Dα.restrict h1) Dβ).hom.app (op ⟨γ, h2⟩) =
    (uniqueIso (Dα.restrict h1) Dβ).hom.app (op ⟨β, memIicSelf⟩) ≫
      Dβ.functor.map (homOfLE h2 : (⟨γ, h2⟩ : Set.Iic β) ⟶ ⟨β, memIicSelf⟩).op at hnat
  have hres := uniqueIso_restrict (Dα.restrict h1) Dβ h2 γ (le_refl γ)
  have htr := congrArg (fun τ : ((Dα.restrict h1).restrict h2).functor ⟶ Dγ.functor ↦
    τ.app (op ⟨γ, memIicSelf⟩)) (uniqueIso_trans ((Dα.restrict h1).restrict h2) (Dβ.restrict h2) Dγ)
  change (uniqueIso ((Dα.restrict h1).restrict h2) (Dβ.restrict h2)).hom.app (op ⟨γ, memIicSelf⟩) ≫
      (uniqueIso (Dβ.restrict h2) Dγ).hom.app (op ⟨γ, memIicSelf⟩) =
    (uniqueIso (Dα.restrict (h2.trans h1)) Dγ).hom.app (op ⟨γ, memIicSelf⟩) at htr
  have hcomp : Dα.functor.map (homOfLE (h2.trans h1) :
        (⟨γ, h2.trans h1⟩ : Set.Iic α) ⟶ ⟨α, memIicSelf⟩).op =
      Dα.functor.map (homOfLE h1 : (⟨β, h1⟩ : Set.Iic α) ⟶ ⟨α, memIicSelf⟩).op ≫
        Dα.functor.map (homOfLE h2 : (⟨γ, h2.trans h1⟩ : Set.Iic α) ⟶ ⟨β, h1⟩).op := by
    rw [← Dα.functor.map_comp]; rfl
  rw [hcomp, ← htr, hres, Category.assoc]
  rw [← Category.assoc (Dα.functor.map (homOfLE h2 : (⟨γ, h2.trans h1⟩ : Set.Iic α) ⟶ ⟨β, h1⟩).op),
    hnat, Category.assoc, Category.assoc]

/-- Base case `α = 0` for `TermChainUpTo.build`. -/
private noncomputable def buildZero (F : Type u ⥤ Type u) : TermChainUpTo F 0 where
  functor :=
    { obj := fun _ ↦ PUnit.{u + 1}
      map := fun _ ↦ 𝟙 PUnit.{u + 1}
      map_id := fun _ ↦ rfl
      map_comp := fun _ _ ↦ rfl }
  isoZero := Iso.refl PUnit.{u + 1}
  isoSucc := fun β h ↦ absurd h (ord_not_add_one_le_zero β)
  step :=
    { app := fun _ ↦ toUnit (F.obj PUnit.{u + 1})
      naturality := fun {_ _} _ ↦ toUnit_eq _ _ }
  step_succ := fun β h ↦ absurd h (ord_not_add_one_le_zero β)
  step_at_succ := fun β h ↦ absurd h (ord_not_add_one_le_zero β)
  isLimit_at := fun _ hl hlim ↦ absurd (le_antisymm hl (OrderBot.bot_le _) ▸ hlim)
    Ordinal.not_isSuccLimit_zero

/-- Successor step `γ ↦ γ + 1` for `TermChainUpTo.build`. -/
private noncomputable def buildSucc (F : Type u ⥤ Type u) {γ : Ordinal.{u}}
    (D : TermChainUpTo F γ) : TermChainUpTo F (γ + 1) := by
    let objFn : (Set.Iic (γ + 1))ᵒᵖ → Type u := fun x ↦
      if hx : x.unop.1 ≤ γ then D.functor.obj (op ⟨x.unop.1, hx⟩) else F.obj D.top
    let mapFn : ∀ {x y : (Set.Iic (γ + 1))ᵒᵖ}, (x ⟶ y) → (objFn x ⟶ objFn y) := fun {x y} f ↦
      have hle : y.unop.1 ≤ x.unop.1 := leOfHom f.unop
      if hx : x.unop.1 ≤ γ then
        have hy : y.unop.1 ≤ γ := hle.trans hx
        (eqToIso (show objFn x = D.functor.obj (op ⟨x.unop.1, hx⟩) from dite_eq_left hx)).hom ≫
          D.functor.map (homOfLE hle : (⟨y.unop.1, hy⟩ : Set.Iic γ) ⟶ ⟨x.unop.1, hx⟩).op ≫
          (eqToIso (show objFn y = D.functor.obj (op ⟨y.unop.1, hy⟩) from dite_eq_left hy)).inv
      else if hy : y.unop.1 ≤ γ then
        (eqToIso (show objFn x = F.obj D.top from dite_eq_right hx)).hom ≫
          D.step.app (op ⟨γ, memIicSelf⟩) ≫
          D.functor.map (homOfLE hy : (⟨y.unop.1, hy⟩ : Set.Iic γ) ⟶ ⟨γ, memIicSelf⟩).op ≫
          (eqToIso (show objFn y = D.functor.obj (op ⟨y.unop.1, hy⟩) from dite_eq_left hy)).inv
      else
        (eqToIso (show objFn x = F.obj D.top from dite_eq_right hx)).hom ≫
          (eqToIso (show objFn y = F.obj D.top from dite_eq_right hy)).inv
    let stepFn : ∀ x : (Set.Iic (γ + 1))ᵒᵖ, F.obj (objFn x) ⟶ objFn x := fun x ↦
      if hx : x.unop.1 ≤ γ then
        (F.mapIso (eqToIso (show objFn x = D.functor.obj (op ⟨x.unop.1, hx⟩) from
            dite_eq_left hx))).hom ≫
          D.step.app (op ⟨x.unop.1, hx⟩) ≫
          (eqToIso (show objFn x = D.functor.obj (op ⟨x.unop.1, hx⟩) from dite_eq_left hx)).inv
      else
        (F.mapIso (eqToIso (show objFn x = F.obj D.top from dite_eq_right hx))).hom ≫
          F.map (D.step.app (op ⟨γ, memIicSelf⟩)) ≫
          (eqToIso (show objFn x = F.obj D.top from dite_eq_right hx)).inv
    let G : (Set.Iic (γ + 1))ᵒᵖ ⥤ Type u :=
      { obj := objFn
        map := mapFn
        map_id := fun x ↦ by
          by_cases hx : x.unop.1 ≤ γ
          · simp only [mapFn, dite_eq_left hx, homOfLE_refl, op_id, D.functor.map_id,
              Category.id_comp, Iso.hom_inv_id]
          · simp only [mapFn, dite_eq_right hx, Iso.hom_inv_id]
        map_comp := fun {x y z} f g ↦ by
          have h1 : y.unop.1 ≤ x.unop.1 := leOfHom f.unop
          have h2 : z.unop.1 ≤ y.unop.1 := leOfHom g.unop
          by_cases hx : x.unop.1 ≤ γ
          · have hy : y.unop.1 ≤ γ := h1.trans hx
            have hz : z.unop.1 ≤ γ := h2.trans hy
            simp only [mapFn, dite_eq_left hx, dite_eq_left hy,
              Category.assoc, Iso.inv_hom_id_assoc]
            rw [← Category.assoc (D.functor.map _), ← D.functor.map_comp]; rfl
          · by_cases hy : y.unop.1 ≤ γ
            · have hz : z.unop.1 ≤ γ := h2.trans hy
              simp only [mapFn, dite_eq_right hx, dite_eq_left hy, dite_eq_left hz,
                Category.assoc, Iso.inv_hom_id_assoc]
              rw [← Category.assoc (D.functor.map _), ← D.functor.map_comp]; rfl
            · by_cases hz : z.unop.1 ≤ γ
              · simp only [mapFn, dite_eq_right hx, dite_eq_right hy, dite_eq_left hz,
                  Category.assoc, Iso.inv_hom_id_assoc]
              · simp only [mapFn, dite_eq_right hx, dite_eq_right hy, dite_eq_right hz,
                  Category.assoc, Iso.inv_hom_id_assoc] }
    exact
      { functor := G
        isoZero :=
          eqToIso (show objFn (op ⟨0, OrderBot.bot_le (γ + 1)⟩) =
              D.functor.obj (op ⟨0, OrderBot.bot_le γ⟩) from dite_eq_left (OrderBot.bot_le γ)) ≪≫
            D.isoZero
        isoSucc := fun β hβ ↦
          have hβγ : β ≤ γ := ord_le_of_lt_add_one (ord_lt_of_add_one_le hβ)
          if hβ1 : β + 1 ≤ γ then
            eqToIso (show objFn (op ⟨β + 1, hβ⟩) = D.functor.obj (op ⟨β + 1, hβ1⟩) from
                dite_eq_left hβ1) ≪≫ D.isoSucc β hβ1 ≪≫
              (F.mapIso (eqToIso (show objFn (op ⟨β, (ord_le_add_one β).trans hβ⟩) =
                D.functor.obj (op ⟨β, hβγ⟩) from dite_eq_left hβγ))).symm
          else
            have hEq : β = γ := le_antisymm hβγ (by
              by_contra hlt
              exact hβ1 (ord_add_one_le_of_lt (lt_of_not_ge hlt)))
            eqToIso (show objFn (op ⟨β + 1, hβ⟩) = F.obj D.top from dite_eq_right hβ1) ≪≫
              F.mapIso (D.functor.mapIso (eqToIso (by subst hEq; rfl))) ≪≫
              (F.mapIso (eqToIso (show objFn (op ⟨β, (ord_le_add_one β).trans hβ⟩) =
                D.functor.obj (op ⟨β, hβγ⟩) from dite_eq_left hβγ))).symm
        step :=
          { app := stepFn
            naturality := fun {x y} f ↦ by
              have hle : y.unop.1 ≤ x.unop.1 := leOfHom f.unop
              by_cases hx : x.unop.1 ≤ γ
              · have hy : y.unop.1 ≤ γ := hle.trans hx
                change F.map (mapFn f) ≫ stepFn y = stepFn x ≫ mapFn f
                simp only [mapFn, stepFn, dite_eq_left hx, dite_eq_left hy, F.map_comp,
                  Functor.mapIso_hom, Category.assoc, Iso.inv_hom_id_assoc]
                rw [← Category.assoc (F.map (eqToIso (dite_eq_left hy)).inv),
                  map_eqToIso_inv_hom, Category.id_comp]
                have hnat := D.step.naturality
                  (homOfLE hle : (⟨y.unop.1, hy⟩ : Set.Iic γ) ⟶ ⟨x.unop.1, hx⟩).op
                change F.map (D.functor.map _) ≫ D.step.app _ =
                  D.step.app _ ≫ D.functor.map _ at hnat
                rw [← Category.assoc (F.map (D.functor.map _)), hnat, Category.assoc]
              · by_cases hy : y.unop.1 ≤ γ
                · change F.map (mapFn f) ≫ stepFn y = stepFn x ≫ mapFn f
                  simp only [mapFn, stepFn, dite_eq_right hx, dite_eq_left hy, F.map_comp,
                    Functor.mapIso_hom, Category.assoc, Iso.inv_hom_id_assoc]
                  rw [← Category.assoc (F.map (eqToIso (dite_eq_left hy)).inv),
                    map_eqToIso_inv_hom, Category.id_comp]
                  have hnat := D.step.naturality
                    (homOfLE hy : (⟨y.unop.1, hy⟩ : Set.Iic γ) ⟶ ⟨γ, memIicSelf⟩).op
                  change F.map (D.functor.map _) ≫ D.step.app _ =
                    D.step.app _ ≫ D.functor.map _ at hnat
                  rw [← Category.assoc (F.map (D.functor.map _)), hnat, Category.assoc]
                · change F.map (mapFn f) ≫ stepFn y = stepFn x ≫ mapFn f
                  simp only [mapFn, stepFn, dite_eq_right hx, dite_eq_right hy, F.map_comp,
                    Functor.mapIso_hom, Category.assoc, Iso.inv_hom_id_assoc]
                  rw [← Category.assoc (F.map (eqToIso (dite_eq_right hy)).inv),
                    map_eqToIso_inv_hom, Category.id_comp] }
        step_succ := fun β hβ ↦ by
          have hβγ : β ≤ γ := ord_le_of_lt_add_one (ord_lt_of_add_one_le hβ)
          by_cases hβ1 : β + 1 ≤ γ
          · simp only [dite_eq_left hβ1, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_inv,
              Functor.mapIso_hom, stepFn, mapFn, dite_eq_left hβγ, Category.assoc, G]
            rw [← Category.assoc (F.map (eqToIso (dite_eq_left hβγ)).inv), map_eqToIso_inv_hom,
              Category.id_comp, ← Category.assoc (D.isoSucc β hβ1).hom, D.step_succ β hβ1]
          · have hEq : β = γ := le_antisymm hβγ (by
              by_contra hlt
              exact hβ1 (ord_add_one_le_of_lt (lt_of_not_ge hlt)))
            subst hEq
            simp only [dite_eq_right hβ1, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_inv,
              Functor.mapIso_hom, eqToIso_refl, Functor.mapIso_refl, Iso.refl_hom,
              stepFn, mapFn, dite_eq_left (le_refl β), homOfLE_refl, op_id, D.functor.map_id,
              Category.id_comp, Category.assoc, G]
            rw [← Category.assoc (F.map (eqToIso (dite_eq_left (le_refl β))).inv),
              map_eqToIso_inv_hom, Category.id_comp]
        step_at_succ := fun β hβ ↦ by
          have hβγ : β ≤ γ := ord_le_of_lt_add_one (ord_lt_of_add_one_le hβ)
          by_cases hβ1 : β + 1 ≤ γ
          · simp only [dite_eq_left hβ1, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_inv,
              Functor.mapIso_hom, stepFn, dite_eq_left hβγ, Category.assoc, F.map_comp,
              Iso.inv_hom_id_assoc]
            rw [← Category.assoc (D.step.app _), D.step_at_succ β hβ1, Category.assoc,
              ← Category.assoc (F.map (F.map (eqToIso (dite_eq_left hβγ)).inv)),
              map_map_eqToIso_inv_hom, Category.id_comp]
          · have hEq : β = γ := le_antisymm hβγ (by
              by_contra hlt
              exact hβ1 (ord_add_one_le_of_lt (lt_of_not_ge hlt)))
            subst hEq
            simp only [dite_eq_right hβ1, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_inv,
              Functor.mapIso_hom, eqToIso_refl, Functor.mapIso_refl, Iso.refl_hom,
              stepFn, dite_eq_left (le_refl β), Category.id_comp, Category.assoc, F.map_comp,
              Iso.inv_hom_id_assoc]
            rw [← Category.assoc (F.map (F.map (eqToIso (dite_eq_left (le_refl β))).inv)),
              map_map_eqToIso_inv_hom, Category.id_comp]
        isLimit_at := fun l hl hlim ↦ by
          have hlγ : l ≤ γ := ord_le_of_limit_le_add_one hlim hl
          obtain ⟨hL⟩ := D.isLimit_at l hlγ hlim
          let natIso : restrictIioOp D.functor hlγ ≅ restrictIioOp G hl :=
            NatIso.ofComponents
              (fun x ↦
                have hx : x.unop.1 ≤ γ := (Set.mem_Iio.mp x.unop.2).le.trans hlγ
                (eqToIso (show objFn (op ⟨x.unop.1, (Set.mem_Iio.mp x.unop.2).le.trans hl⟩) =
                  D.functor.obj (op ⟨x.unop.1, hx⟩) from dite_eq_left hx)).symm)
              (fun {x y} f ↦ by
                have hx : x.unop.1 ≤ γ := (Set.mem_Iio.mp x.unop.2).le.trans hlγ
                dsimp only [restrictIioOp, G, Iso.symm_hom]
                simp only [mapFn, dite_eq_left hx, Iso.inv_hom_id_assoc]
                rfl)
          let coneIso : (Cone.postcompose natIso.inv).obj (coneAt G hl) ≅
              coneAt D.functor hlγ :=
            Cone.ext (eqToIso (show objFn (op ⟨l, hl⟩) = D.functor.obj (op ⟨l, hlγ⟩) from
                dite_eq_left hlγ)) (fun x ↦ by
              dsimp only [Cone.postcompose, coneAt, natIso, NatIso.ofComponents, Iso.symm, G]
              simp only [NatTrans.comp_app, mapFn, dite_eq_left hlγ, Category.assoc,
                Iso.inv_hom_id, Category.comp_id])
          exact ⟨(IsLimit.postcomposeInvEquiv natIso (coneAt G hl)).toFun
            (IsLimit.ofIsoLimit hL coneIso.symm)⟩ }

/-- Limit step for `TermChainUpTo.build`. -/
private noncomputable def buildLimit (F : Type u ⥤ Type u) {l : Ordinal.{u}}
    (hl : Order.IsSuccLimit l) (prev : ∀ β < l, TermChainUpTo F β) : TermChainUpTo F l := by
    let glued : (Set.Iio l)ᵒᵖ ⥤ Type u :=
      { obj := fun x ↦ (prev x.unop.1 (Set.mem_Iio.mp x.unop.2)).top
        map := fun {x y} f ↦
          have hle : y.unop.1 ≤ x.unop.1 := leOfHom f.unop
          (prev x.unop.1 (Set.mem_Iio.mp x.unop.2)).functor.map
              (homOfLE hle : (⟨y.unop.1, hle⟩ : Set.Iic x.unop.1) ⟶
                ⟨x.unop.1, memIicSelf⟩).op ≫
            (uniqueIso ((prev x.unop.1 (Set.mem_Iio.mp x.unop.2)).restrict hle)
              (prev y.unop.1 (Set.mem_Iio.mp y.unop.2))).hom.app
              (op ⟨y.unop.1, memIicSelf⟩)
        map_id := fun x ↦ by
          simp only [homOfLE_refl, op_id,
            (prev x.unop.1 (Set.mem_Iio.mp x.unop.2)).functor.map_id]
          rw [Category.id_comp]
          exact uniqueIso_restrict_refl (prev x.unop.1 (Set.mem_Iio.mp x.unop.2)) x.unop.1
            (le_refl _)
        map_comp := fun {x y z} f g ↦
          glue_map_comp (prev x.unop.1 (Set.mem_Iio.mp x.unop.2))
            (prev y.unop.1 (Set.mem_Iio.mp y.unop.2))
            (prev z.unop.1 (Set.mem_Iio.mp z.unop.2)) (leOfHom f.unop) (leOfHom g.unop) }
    have : HasLimit glued := hasLimit_Iio_op glued
    let objFn : (Set.Iic l)ᵒᵖ → Type u := fun x ↦
      if hx : x.unop.1 < l then glued.obj (op ⟨x.unop.1, hx⟩) else limit glued
    let mapFn : ∀ {x y : (Set.Iic l)ᵒᵖ}, (x ⟶ y) → (objFn x ⟶ objFn y) := fun {x y} f ↦
      have hle : y.unop.1 ≤ x.unop.1 := leOfHom f.unop
      if hx : x.unop.1 < l then
        have hy : y.unop.1 < l := lt_of_le_of_lt hle hx
        (eqToIso (show objFn x = glued.obj (op ⟨x.unop.1, hx⟩) from dite_eq_left hx)).hom ≫
          glued.map (homOfLE hle : (⟨y.unop.1, hy⟩ : Set.Iio l) ⟶ ⟨x.unop.1, hx⟩).op ≫
          (eqToIso (show objFn y = glued.obj (op ⟨y.unop.1, hy⟩) from dite_eq_left hy)).inv
      else if hy : y.unop.1 < l then
        (eqToIso (show objFn x = limit glued from dite_eq_right hx)).hom ≫
          limit.π glued (op ⟨y.unop.1, hy⟩) ≫
          (eqToIso (show objFn y = glued.obj (op ⟨y.unop.1, hy⟩) from dite_eq_left hy)).inv
      else
        (eqToIso (show objFn x = limit glued from dite_eq_right hx)).hom ≫
          (eqToIso (show objFn y = limit glued from dite_eq_right hy)).inv
    let G : (Set.Iic l)ᵒᵖ ⥤ Type u :=
      { obj := objFn
        map := mapFn
        map_id := fun x ↦ by
          by_cases hx : x.unop.1 < l
          · simp only [mapFn, dite_eq_left hx, homOfLE_refl, op_id, glued.map_id,
              Category.id_comp, Iso.hom_inv_id]
          · simp only [mapFn, dite_eq_right hx, Iso.hom_inv_id]
        map_comp := fun {x y z} f g ↦ by
          have h1 : y.unop.1 ≤ x.unop.1 := leOfHom f.unop
          have h2 : z.unop.1 ≤ y.unop.1 := leOfHom g.unop
          by_cases hx : x.unop.1 < l
          · have hy : y.unop.1 < l := lt_of_le_of_lt h1 hx
            have hz : z.unop.1 < l := lt_of_le_of_lt h2 hy
            simp only [mapFn, dite_eq_left hx, dite_eq_left hy, Category.assoc,
              Iso.inv_hom_id_assoc]
            rw [← Category.assoc (glued.map _), ← glued.map_comp]
          · by_cases hy : y.unop.1 < l
            · have hz : z.unop.1 < l := lt_of_le_of_lt h2 hy
              simp only [mapFn, dite_eq_right hx, dite_eq_left hy, dite_eq_left hz,
                Category.assoc, Iso.inv_hom_id_assoc]
              rw [← Category.assoc (limit.π glued _),
                limit.w glued (homOfLE h2 : (⟨z.unop.1, hz⟩ : Set.Iio l) ⟶ ⟨y.unop.1, hy⟩).op]
            · by_cases hz : z.unop.1 < l
              · simp only [mapFn, dite_eq_right hx, dite_eq_right hy, dite_eq_left hz,
                  Category.assoc, Iso.inv_hom_id_assoc]
              · simp only [mapFn, dite_eq_right hx, dite_eq_right hy, dite_eq_right hz,
                  Category.assoc, Iso.inv_hom_id_assoc] }
    have hstepGlued : ∀ {x y : (Set.Iio l)ᵒᵖ} (f : x ⟶ y),
        F.map (glued.map f) ≫
            (prev y.unop.1 (Set.mem_Iio.mp y.unop.2)).step.app (op ⟨y.unop.1, memIicSelf⟩) =
          (prev x.unop.1 (Set.mem_Iio.mp x.unop.2)).step.app (op ⟨x.unop.1, memIicSelf⟩) ≫
            glued.map f := by
      intro x y f
      have hle : y.unop.1 ≤ x.unop.1 := leOfHom f.unop
      let Dx := prev x.unop.1 (Set.mem_Iio.mp x.unop.2)
      let Dy := prev y.unop.1 (Set.mem_Iio.mp y.unop.2)
      have h1 := Dx.step.naturality
        (homOfLE hle : (⟨y.unop.1, hle⟩ : Set.Iic x.unop.1) ⟶ ⟨x.unop.1, memIicSelf⟩).op
      change F.map (Dx.functor.map (homOfLE hle :
            (⟨y.unop.1, hle⟩ : Set.Iic x.unop.1) ⟶ ⟨x.unop.1, memIicSelf⟩).op) ≫
          Dx.step.app (op ⟨y.unop.1, hle⟩) =
        Dx.step.app (op ⟨x.unop.1, memIicSelf⟩) ≫
          Dx.functor.map (homOfLE hle :
            (⟨y.unop.1, hle⟩ : Set.Iic x.unop.1) ⟶ ⟨x.unop.1, memIicSelf⟩).op at h1
      have h2 := uniqueIso_step (Dx.restrict hle) Dy y.unop.1 (le_refl _)
      change F.map ((uniqueIso (Dx.restrict hle) Dy).hom.app (op ⟨y.unop.1, memIicSelf⟩)) ≫
          Dy.step.app (op ⟨y.unop.1, memIicSelf⟩) =
        Dx.step.app (op ⟨y.unop.1, hle⟩) ≫
          (uniqueIso (Dx.restrict hle) Dy).hom.app (op ⟨y.unop.1, memIicSelf⟩) at h2
      change F.map (Dx.functor.map (homOfLE hle :
            (⟨y.unop.1, hle⟩ : Set.Iic x.unop.1) ⟶ ⟨x.unop.1, memIicSelf⟩).op ≫
          (uniqueIso (Dx.restrict hle) Dy).hom.app (op ⟨y.unop.1, memIicSelf⟩)) ≫
          Dy.step.app (op ⟨y.unop.1, memIicSelf⟩) =
        Dx.step.app (op ⟨x.unop.1, memIicSelf⟩) ≫ Dx.functor.map (homOfLE hle :
            (⟨y.unop.1, hle⟩ : Set.Iic x.unop.1) ⟶ ⟨x.unop.1, memIicSelf⟩).op ≫
          (uniqueIso (Dx.restrict hle) Dy).hom.app (op ⟨y.unop.1, memIicSelf⟩)
      rw [F.map_comp, Category.assoc, h2, ← Category.assoc, h1, Category.assoc]
    let stepTopCone : Cone glued :=
      { pt := F.obj (limit glued)
        π :=
          { app := fun x ↦
              F.map (limit.π glued x) ≫
                (prev x.unop.1 (Set.mem_Iio.mp x.unop.2)).step.app (op ⟨x.unop.1, memIicSelf⟩)
            naturality := fun {x y} f ↦ by
              change 𝟙 _ ≫ F.map (limit.π glued y) ≫ _ =
                (F.map (limit.π glued x) ≫ _) ≫ glued.map f
              rw [Category.id_comp, Category.assoc, ← hstepGlued f, ← Category.assoc,
                ← F.map_comp, limit.w glued f] } }
    let stepTop : F.obj (limit glued) ⟶ limit glued := limit.lift glued stepTopCone
    let stepFn : ∀ x : (Set.Iic l)ᵒᵖ, F.obj (objFn x) ⟶ objFn x := fun x ↦
      if hx : x.unop.1 < l then
        (F.mapIso (eqToIso (show objFn x = glued.obj (op ⟨x.unop.1, hx⟩) from
            dite_eq_left hx))).hom ≫
          (prev x.unop.1 hx).step.app (op ⟨x.unop.1, memIicSelf⟩) ≫
          (eqToIso (show objFn x = glued.obj (op ⟨x.unop.1, hx⟩) from dite_eq_left hx)).inv
      else
        (F.mapIso (eqToIso (show objFn x = limit glued from dite_eq_right hx))).hom ≫
          stepTop ≫
          (eqToIso (show objFn x = limit glued from dite_eq_right hx)).inv
    have h0l : 0 < l := pos_iff_ne_zero.mpr hl.ne_zero
    let isoSuccFn : ∀ (β : Ordinal.{u}) (hβ : β + 1 ≤ l),
        G.obj (op ⟨β + 1, hβ⟩) ≅ F.obj (G.obj (op ⟨β, (ord_le_add_one β).trans hβ⟩)) :=
      fun β hβ ↦
        have hβ1 : β + 1 < l := ord_add_one_lt_of_le_limit hl hβ
        have hβl : β < l := lt_trans (ord_lt_add_one β) hβ1
        let D1 := prev (β + 1) hβ1
        let D0 := prev β hβl
        eqToIso (show objFn (op ⟨β + 1, hβ⟩) = D1.top from dite_eq_left hβ1) ≪≫
          D1.isoSucc β (le_refl _) ≪≫
          F.mapIso ((uniqueIso (D1.restrict (ord_le_add_one β)) D0).app (op ⟨β, memIicSelf⟩)) ≪≫
          (F.mapIso (eqToIso (show objFn (op ⟨β, (ord_le_add_one β).trans hβ⟩) = D0.top from
            dite_eq_left hβl))).symm
    exact
      { functor := G
        isoZero := eqToIso (show objFn (op ⟨0, OrderBot.bot_le l⟩) = (prev 0 h0l).top from
            dite_eq_left h0l) ≪≫ (prev 0 h0l).isoZero
        isoSucc := isoSuccFn
        step :=
          { app := stepFn
            naturality := fun {x y} f ↦ by
              have hle : y.unop.1 ≤ x.unop.1 := leOfHom f.unop
              by_cases hx : x.unop.1 < l
              · have hy : y.unop.1 < l := lt_of_le_of_lt hle hx
                change F.map (mapFn f) ≫ stepFn y = stepFn x ≫ mapFn f
                simp only [mapFn, stepFn, dite_eq_left hx, dite_eq_left hy, F.map_comp,
                  Functor.mapIso_hom, Category.assoc, Iso.inv_hom_id_assoc]
                rw [← Category.assoc (F.map (eqToIso (dite_eq_left hy)).inv), map_eqToIso_inv_hom,
                  Category.id_comp, ← Category.assoc (F.map (glued.map _)),
                  hstepGlued (homOfLE hle : (⟨y.unop.1, hy⟩ : Set.Iio l) ⟶ ⟨x.unop.1, hx⟩).op,
                  Category.assoc]
              · by_cases hy : y.unop.1 < l
                · change F.map (mapFn f) ≫ stepFn y = stepFn x ≫ mapFn f
                  simp only [mapFn, stepFn, dite_eq_right hx, dite_eq_left hy, F.map_comp,
                    Functor.mapIso_hom, Category.assoc, Iso.inv_hom_id_assoc]
                  rw [← Category.assoc (F.map (eqToIso (dite_eq_left hy)).inv),
                    map_eqToIso_inv_hom, Category.id_comp]
                  have hfac : stepTop ≫ limit.π glued (op ⟨y.unop.1, hy⟩) =
                      F.map (limit.π glued (op ⟨y.unop.1, hy⟩)) ≫
                        (prev y.unop.1 hy).step.app (op ⟨y.unop.1, memIicSelf⟩) :=
                    limit.lift_π stepTopCone (op ⟨y.unop.1, hy⟩)
                  rw [← Category.assoc stepTop, hfac, Category.assoc]
                · change F.map (mapFn f) ≫ stepFn y = stepFn x ≫ mapFn f
                  simp only [mapFn, stepFn, dite_eq_right hx, dite_eq_right hy, F.map_comp,
                    Functor.mapIso_hom, Category.assoc, Iso.inv_hom_id_assoc]
                  rw [← Category.assoc (F.map (eqToIso (dite_eq_right hy)).inv),
                    map_eqToIso_inv_hom, Category.id_comp] }
        step_succ := fun β hβ ↦ by
          have hβ1 : β + 1 < l := ord_add_one_lt_of_le_limit hl hβ
          have hβl : β < l := lt_trans (ord_lt_add_one β) hβ1
          let D1 := prev (β + 1) hβ1
          let D0 := prev β hβl
          change (isoSuccFn β hβ).hom ≫ stepFn (op ⟨β, (ord_le_add_one β).trans hβ⟩) =
            mapFn (homOfLE (ord_le_add_one β)).op
          simp only [isoSuccFn, stepFn, mapFn, dite_eq_left hβ1, dite_eq_left hβl, Iso.trans_hom,
            Iso.symm_hom, Functor.mapIso_hom, Functor.mapIso_inv, Category.assoc]
          rw [← Category.assoc (F.map (eqToIso (dite_eq_left hβl)).inv), map_eqToIso_inv_hom,
            Category.id_comp]
          have hu := uniqueIso_step (D1.restrict (ord_le_add_one β)) D0 β (le_refl _)
          change F.map (((D1.restrict (ord_le_add_one β)).uniqueIso D0).app
              (op ⟨β, memIicSelf⟩)).hom ≫ D0.step.app (op ⟨β, memIicSelf⟩) =
            D1.step.app (op ⟨β, ord_le_add_one β⟩) ≫
              ((D1.restrict (ord_le_add_one β)).uniqueIso D0).hom.app (op ⟨β, memIicSelf⟩) at hu
          rw [← Category.assoc (F.map (((D1.restrict _).uniqueIso D0).app _).hom), hu,
            Category.assoc (D1.step.app _),
            ← Category.assoc ((prev (β + 1) hβ1).isoSucc β (le_refl _)).hom]
          have hst1 := D1.step_succ β (le_refl _)
          change ((prev (β + 1) hβ1).isoSucc β (le_refl _)).hom ≫ D1.step.app _ =
            D1.functor.map _ at hst1
          rw [hst1]
          simp only [Category.assoc, glued]; rfl
        step_at_succ := fun β hβ ↦ by
          have hβ1 : β + 1 < l := ord_add_one_lt_of_le_limit hl hβ
          have hβl : β < l := lt_trans (ord_lt_add_one β) hβ1
          let D1 := prev (β + 1) hβ1
          let D0 := prev β hβl
          change stepFn (op ⟨β + 1, hβ⟩) ≫ (isoSuccFn β hβ).hom =
            F.map (isoSuccFn β hβ).hom ≫ F.map (stepFn (op ⟨β, (ord_le_add_one β).trans hβ⟩))
          simp only [isoSuccFn, stepFn, dite_eq_left hβ1, dite_eq_left hβl, Iso.trans_hom,
            Iso.symm_hom, Functor.mapIso_hom, Functor.mapIso_inv, F.map_comp,
            Category.assoc, Iso.inv_hom_id_assoc]
          rw [← Category.assoc (F.map (F.map (eqToIso (dite_eq_left hβl)).inv)),
            map_map_eqToIso_inv_hom, Category.id_comp]
          have hu := uniqueIso_step (D1.restrict (ord_le_add_one β)) D0 β (le_refl _)
          have hst := D1.step_at_succ β (le_refl _)
          rw [← Category.assoc (D1.step.app _), hst, Category.assoc]
          have hhu : F.map (D1.step.app (op ⟨β, ord_le_add_one β⟩)) ≫
                F.map (((D1.restrict (ord_le_add_one β)).uniqueIso D0).app
                  (op ⟨β, memIicSelf⟩)).hom =
              F.map (F.map (((D1.restrict (ord_le_add_one β)).uniqueIso D0).app
                  (op ⟨β, memIicSelf⟩)).hom) ≫
                F.map (D0.step.app (op ⟨β, memIicSelf⟩)) := by
            rw [← F.map_comp, ← F.map_comp]
            exact congrArg F.map hu.symm
          rw [← Category.assoc (F.map (D1.step.app _)), hhu, Category.assoc]
        isLimit_at := fun m hm hmLim ↦ by
          by_cases hml : m < l
          · obtain ⟨hL⟩ := (prev m hml).isLimit_at m (le_refl m) hmLim
            let natIso : restrictIioOp (prev m hml).functor (le_refl m) ≅ restrictIioOp G hm :=
              NatIso.ofComponents
                (fun x ↦
                  let hx : x.unop.1 < l := lt_trans (Set.mem_Iio.mp x.unop.2) hml
                  ((uniqueIso ((prev m hml).restrict (Set.mem_Iio.mp x.unop.2).le)
                      (prev x.unop.1 hx)).app (op ⟨x.unop.1, memIicSelf⟩)) ≪≫
                    (eqToIso (show objFn (op ⟨x.unop.1, (Set.mem_Iio.mp x.unop.2).le.trans hm⟩) =
                      glued.obj (op ⟨x.unop.1, hx⟩) from dite_eq_left hx)).symm)
                (fun {x y} f ↦ by
                  have hle : y.unop.1 ≤ x.unop.1 := leOfHom f.unop
                  have hx : x.unop.1 < l := lt_trans (Set.mem_Iio.mp x.unop.2) hml
                  have hy : y.unop.1 < l := lt_trans (Set.mem_Iio.mp y.unop.2) hml
                  let Dm := prev m hml
                  let Dx := prev x.unop.1 hx
                  let Dy := prev y.unop.1 hy
                  dsimp only [restrictIioOp, G, Iso.trans_hom, Iso.symm_hom]
                  simp only [mapFn, dite_eq_left hx, Category.assoc,
                    Iso.inv_hom_id_assoc, glued]
                  have hnat :=
                    (uniqueIso (Dm.restrict (Set.mem_Iio.mp x.unop.2).le) Dx).hom.naturality
                      (homOfLE hle : (⟨y.unop.1, hle⟩ : Set.Iic x.unop.1) ⟶
                        ⟨x.unop.1, memIicSelf⟩).op
                  change Dm.functor.map (homOfLE hle :
                        (⟨y.unop.1, (Set.mem_Iio.mp y.unop.2).le⟩ : Set.Iic m) ⟶
                          ⟨x.unop.1, (Set.mem_Iio.mp x.unop.2).le⟩).op ≫
                      (uniqueIso (Dm.restrict (Set.mem_Iio.mp x.unop.2).le) Dx).hom.app
                        (op ⟨y.unop.1, hle⟩) =
                    (uniqueIso (Dm.restrict (Set.mem_Iio.mp x.unop.2).le) Dx).hom.app
                        (op ⟨x.unop.1, memIicSelf⟩) ≫
                      Dx.functor.map (homOfLE hle :
                        (⟨y.unop.1, hle⟩ : Set.Iic x.unop.1) ⟶ ⟨x.unop.1, memIicSelf⟩).op at hnat
                  have hres := uniqueIso_restrict (Dm.restrict (Set.mem_Iio.mp x.unop.2).le) Dx
                    hle y.unop.1 (le_refl _)
                  have htr := congrArg (fun τ : ((Dm.restrict (Set.mem_Iio.mp x.unop.2).le).restrict
                      hle).functor ⟶ Dy.functor ↦ τ.app (op ⟨y.unop.1, memIicSelf⟩))
                    (uniqueIso_trans ((Dm.restrict (Set.mem_Iio.mp x.unop.2).le).restrict hle)
                      (Dx.restrict hle) Dy)
                  change (uniqueIso ((Dm.restrict (Set.mem_Iio.mp x.unop.2).le).restrict hle)
                        (Dx.restrict hle)).hom.app (op ⟨y.unop.1, memIicSelf⟩) ≫
                      (uniqueIso (Dx.restrict hle) Dy).hom.app (op ⟨y.unop.1, memIicSelf⟩) =
                    (uniqueIso (Dm.restrict (Set.mem_Iio.mp y.unop.2).le) Dy).hom.app
                      (op ⟨y.unop.1, memIicSelf⟩) at htr
                  change Dm.functor.map (homOfLE hle :
                        (⟨y.unop.1, (Set.mem_Iio.mp y.unop.2).le⟩ : Set.Iic m) ⟶
                          ⟨x.unop.1, (Set.mem_Iio.mp x.unop.2).le⟩).op ≫
                      (uniqueIso (Dm.restrict (Set.mem_Iio.mp y.unop.2).le) Dy).hom.app
                        (op ⟨y.unop.1, memIicSelf⟩) ≫ _ =
                    (uniqueIso (Dm.restrict (Set.mem_Iio.mp x.unop.2).le) Dx).hom.app
                        (op ⟨x.unop.1, memIicSelf⟩) ≫
                      Dx.functor.map (homOfLE hle :
                        (⟨y.unop.1, hle⟩ : Set.Iic x.unop.1) ⟶ ⟨x.unop.1, memIicSelf⟩).op ≫
                      (uniqueIso (Dx.restrict hle) Dy).hom.app (op ⟨y.unop.1, memIicSelf⟩) ≫ _
                  rw [← Category.assoc ((uniqueIso (Dm.restrict (Set.mem_Iio.mp x.unop.2).le)
                      Dx).hom.app _), ← hnat, Category.assoc, ← htr, hres, Category.assoc])
            let coneIso : (Cone.postcompose natIso.inv).obj (coneAt G hm) ≅
                coneAt (prev m hml).functor (le_refl m) :=
              Cone.ext (eqToIso (show objFn (op ⟨m, hm⟩) = (prev m hml).top from
                  dite_eq_left hml)) (fun x ↦ by
                have hx : x.unop.1 < l := lt_trans (Set.mem_Iio.mp x.unop.2) hml
                dsimp only [Cone.postcompose, coneAt, natIso, NatIso.ofComponents, Iso.symm,
                  Iso.trans, G]
                simp only [NatTrans.comp_app, mapFn, dite_eq_left hml, Category.assoc,
                  Iso.inv_hom_id_assoc, glued]
                have hinv : (uniqueIso ((prev m hml).restrict (Set.mem_Iio.mp x.unop.2).le)
                      (prev x.unop.1 hx)).hom.app (op ⟨x.unop.1, memIicSelf⟩) ≫
                    ((uniqueIso ((prev m hml).restrict (Set.mem_Iio.mp x.unop.2).le)
                      (prev x.unop.1 hx)).app (op ⟨x.unop.1, memIicSelf⟩)).inv = 𝟙 _ :=
                  congrArg (fun τ : ((prev m hml).restrict (Set.mem_Iio.mp x.unop.2).le).functor ⟶
                      ((prev m hml).restrict (Set.mem_Iio.mp x.unop.2).le).functor ↦
                    τ.app (op ⟨x.unop.1, memIicSelf⟩)) (uniqueIso _ _).hom_inv_id
                rw [hinv, Category.comp_id])
            exact ⟨(IsLimit.postcomposeInvEquiv natIso (coneAt G hm)).toFun
              (IsLimit.ofIsoLimit hL coneIso.symm)⟩
          · obtain rfl : m = l := le_antisymm hm (le_of_not_gt hml)
            let natIso : glued ≅ restrictIioOp G (le_refl m) :=
              NatIso.ofComponents (fun x ↦
                (eqToIso (show objFn (op ⟨x.unop.1, (Set.mem_Iio.mp x.unop.2).le⟩) =
                  glued.obj x from dite_eq_left (Set.mem_Iio.mp x.unop.2))).symm)
                (fun {x y} f ↦ by
                  dsimp only [restrictIioOp, G, Iso.symm_hom]
                  simp only [mapFn, dite_eq_left (Set.mem_Iio.mp x.unop.2),
                    Iso.inv_hom_id_assoc]
                  rfl)
            let coneIso : (Cone.postcompose natIso.inv).obj (coneAt G (le_refl m)) ≅
                limit.cone glued :=
              Cone.ext (eqToIso (show objFn (op ⟨m, memIicSelf⟩) = limit glued from
                  dite_eq_right hml)) (fun x ↦ by
                dsimp only [Cone.postcompose, coneAt, natIso, NatIso.ofComponents, Iso.symm,
                  limit.cone, G]
                simp only [NatTrans.comp_app, mapFn, dite_eq_right hml,
                  dite_eq_left (Set.mem_Iio.mp x.unop.2),
                  Category.assoc, Iso.inv_hom_id, Category.comp_id]
                rfl)
            exact ⟨(IsLimit.postcomposeInvEquiv natIso (coneAt G (le_refl m))).toFun
              (IsLimit.ofIsoLimit (limit.isLimit glued) coneIso.symm)⟩ }

/-- Construct `TermChainUpTo F α` for every ordinal `α : Ordinal.{u}` by transfinite recursion. -/
noncomputable def build (F : Type u ⥤ Type u) (α : Ordinal.{u}) : TermChainUpTo F α :=
  Ordinal.limitRecOn α (buildZero F) (fun _ D ↦ buildSucc F D)
    (fun _ hl prev ↦ buildLimit F hl prev)

end TermChainUpTo

/-! ## Global terminal-coalgebra chain `terminalChain F` and Lemma 3.6(1) -/

/-- The global terminal-coalgebra chain `F^• 1 : (Ordinal.{u})ᵒᵖ ⥤ Type u` (Notation 3.5). -/
noncomputable def terminalChain (F : Type u ⥤ Type u) : (Ordinal.{u})ᵒᵖ ⥤ Type u where
  obj α := (TermChainUpTo.build F α.unop).top
  map {α β} f :=
    have hle : β.unop ≤ α.unop := leOfHom f.unop
    (TermChainUpTo.build F α.unop).functor.map
        (homOfLE hle : (⟨β.unop, hle⟩ : Set.Iic α.unop) ⟶ ⟨α.unop, memIicSelf⟩).op ≫
      (TermChainUpTo.uniqueIso ((TermChainUpTo.build F α.unop).restrict hle)
        (TermChainUpTo.build F β.unop)).hom.app (op ⟨β.unop, memIicSelf⟩)
  map_id α := by
    simp only [homOfLE_refl, op_id, (TermChainUpTo.build F α.unop).functor.map_id]
    rw [Category.id_comp]
    exact TermChainUpTo.uniqueIso_restrict_refl (TermChainUpTo.build F α.unop) α.unop (le_refl _)
  map_comp {α β γ} f g :=
    TermChainUpTo.glue_map_comp (TermChainUpTo.build F α.unop) (TermChainUpTo.build F β.unop)
      (TermChainUpTo.build F γ.unop) (leOfHom f.unop) (leOfHom g.unop)

/-- Identification `(terminalChain F).obj (op 0) ≅ 1` (Notation 3.5). -/
noncomputable def terminalChainZeroIso (F : Type u ⥤ Type u) :
    (terminalChain F).obj (op 0) ≅ PUnit.{u + 1} :=
  (TermChainUpTo.build F 0).isoZero

/-- Identification `(terminalChain F).obj (op (α + 1)) ≅ F((terminalChain F).obj (op α))`
(Notation 3.5). -/
noncomputable def terminalChainSuccIso (F : Type u ⥤ Type u) (α : Ordinal.{u}) :
    (terminalChain F).obj (op (α + 1)) ≅ F.obj ((terminalChain F).obj (op α)) :=
  (TermChainUpTo.build F (α + 1)).isoSucc α (le_refl _) ≪≫
    F.mapIso ((TermChainUpTo.uniqueIso
      ((TermChainUpTo.build F (α + 1)).restrict (ord_le_add_one α))
      (TermChainUpTo.build F α)).app (op ⟨α, memIicSelf⟩))

/-- Natural isomorphism between `TermChainUpTo.build F α` and the restriction of `terminalChain F`
to `(Set.Iic α)ᵒᵖ`. -/
noncomputable def terminalChainRestrictIso (F : Type u ⥤ Type u) (α : Ordinal.{u}) :
    (TermChainUpTo.build F α).functor ≅
      (OrderHom.Subtype.val (· ≤ α)).monotone.functor.op ⋙ terminalChain F :=
  NatIso.ofComponents
    (fun x ↦ (TermChainUpTo.uniqueIso ((TermChainUpTo.build F α).restrict x.unop.2)
      (TermChainUpTo.build F x.unop.1)).app (op ⟨x.unop.1, memIicSelf⟩))
    (fun {x y} f ↦ by
      have hle : y.unop.1 ≤ x.unop.1 := leOfHom f.unop
      let Dα := TermChainUpTo.build F α
      let Dx := TermChainUpTo.build F x.unop.1
      let Dy := TermChainUpTo.build F y.unop.1
      change Dα.functor.map f ≫
          (TermChainUpTo.uniqueIso (Dα.restrict y.unop.2) Dy).hom.app
            (op ⟨y.unop.1, memIicSelf⟩) =
        (TermChainUpTo.uniqueIso (Dα.restrict x.unop.2) Dx).hom.app
            (op ⟨x.unop.1, memIicSelf⟩) ≫
          Dx.functor.map (homOfLE hle :
            (⟨y.unop.1, hle⟩ : Set.Iic x.unop.1) ⟶ ⟨x.unop.1, memIicSelf⟩).op ≫
          (TermChainUpTo.uniqueIso (Dx.restrict hle) Dy).hom.app
            (op ⟨y.unop.1, memIicSelf⟩)
      have hnat := (TermChainUpTo.uniqueIso (Dα.restrict x.unop.2) Dx).hom.naturality
        (homOfLE hle : (⟨y.unop.1, hle⟩ : Set.Iic x.unop.1) ⟶ ⟨x.unop.1, memIicSelf⟩).op
      change Dα.functor.map f ≫
          (TermChainUpTo.uniqueIso (Dα.restrict x.unop.2) Dx).hom.app (op ⟨y.unop.1, hle⟩) =
        (TermChainUpTo.uniqueIso (Dα.restrict x.unop.2) Dx).hom.app (op ⟨x.unop.1, memIicSelf⟩) ≫
          Dx.functor.map (homOfLE hle :
            (⟨y.unop.1, hle⟩ : Set.Iic x.unop.1) ⟶ ⟨x.unop.1, memIicSelf⟩).op at hnat
      have hres := TermChainUpTo.uniqueIso_restrict (Dα.restrict x.unop.2) Dx hle y.unop.1
        (le_refl _)
      have htr := congrArg (fun τ : ((Dα.restrict x.unop.2).restrict hle).functor ⟶ Dy.functor ↦
        τ.app (op ⟨y.unop.1, memIicSelf⟩))
        (TermChainUpTo.uniqueIso_trans ((Dα.restrict x.unop.2).restrict hle) (Dx.restrict hle) Dy)
      change (TermChainUpTo.uniqueIso ((Dα.restrict x.unop.2).restrict hle)
            (Dx.restrict hle)).hom.app (op ⟨y.unop.1, memIicSelf⟩) ≫
          (TermChainUpTo.uniqueIso (Dx.restrict hle) Dy).hom.app (op ⟨y.unop.1, memIicSelf⟩) =
        (TermChainUpTo.uniqueIso (Dα.restrict y.unop.2) Dy).hom.app
          (op ⟨y.unop.1, memIicSelf⟩) at htr
      rw [← Category.assoc ((TermChainUpTo.uniqueIso (Dα.restrict x.unop.2) Dx).hom.app _),
        ← hnat, Category.assoc, ← hres, htr])

/-- Notation 3.5: successor functoriality `t_{γ+1, β+1} = F t_{γ, β}` under
`terminalChainSuccIso`. -/
theorem terminalChain_map_succ (F : Type u ⥤ Type u) {β γ : Ordinal.{u}} (hβγ : β ≤ γ) :
    (terminalChain F).map (homOfLE (ord_add_one_le hβγ)).op ≫ (terminalChainSuccIso F β).hom =
      (terminalChainSuccIso F γ).hom ≫ F.map ((terminalChain F).map (homOfLE hβγ).op) := by
  let D := TermChainUpTo.build F (γ + 1)
  have hD := D.map_succ (le_refl (γ + 1)) hβγ
  have htop : (terminalChainRestrictIso F (γ + 1)).hom.app (op ⟨γ + 1, memIicSelf⟩) =
      𝟙 ((terminalChain F).obj (op (γ + 1))) :=
    TermChainUpTo.uniqueIso_restrict_refl D (γ + 1) (le_refl _)
  have hnatIso := (terminalChainRestrictIso F (γ + 1)).hom.naturality
    (homOfLE (ord_add_one_le hβγ) :
      (⟨β + 1, ord_add_one_le hβγ⟩ : Set.Iic (γ + 1)) ⟶ ⟨γ + 1, memIicSelf⟩).op
  change D.functor.map (homOfLE (ord_add_one_le hβγ) :
        (⟨β + 1, ord_add_one_le hβγ⟩ : Set.Iic (γ + 1)) ⟶ ⟨γ + 1, memIicSelf⟩).op ≫
      (terminalChainRestrictIso F (γ + 1)).hom.app (op ⟨β + 1, ord_add_one_le hβγ⟩) =
    (terminalChainRestrictIso F (γ + 1)).hom.app (op ⟨γ + 1, memIicSelf⟩) ≫
      (terminalChain F).map (homOfLE (ord_add_one_le hβγ)).op at hnatIso
  rw [htop] at hnatIso
  replace hnatIso : D.functor.map (homOfLE (ord_add_one_le hβγ) :
        (⟨β + 1, ord_add_one_le hβγ⟩ : Set.Iic (γ + 1)) ⟶ ⟨γ + 1, memIicSelf⟩).op ≫
      (terminalChainRestrictIso F (γ + 1)).hom.app (op ⟨β + 1, ord_add_one_le hβγ⟩) =
    (terminalChain F).map (homOfLE (ord_add_one_le hβγ)).op :=
    hnatIso.trans (Category.id_comp _)
  have hnatIso0 := (terminalChainRestrictIso F (γ + 1)).hom.naturality
    (homOfLE hβγ : (⟨β, (ord_le_add_one β).trans (ord_add_one_le hβγ)⟩ : Set.Iic (γ + 1)) ⟶
      ⟨γ, ord_le_add_one γ⟩).op
  change D.functor.map (homOfLE hβγ :
        (⟨β, (ord_le_add_one β).trans (ord_add_one_le hβγ)⟩ : Set.Iic (γ + 1)) ⟶
          ⟨γ, ord_le_add_one γ⟩).op ≫
      (terminalChainRestrictIso F (γ + 1)).hom.app
        (op ⟨β, (ord_le_add_one β).trans (ord_add_one_le hβγ)⟩) =
    (terminalChainRestrictIso F (γ + 1)).hom.app (op ⟨γ, ord_le_add_one γ⟩) ≫
      (terminalChain F).map (homOfLE hβγ).op at hnatIso0
  have hβ1 : (terminalChainRestrictIso F (γ + 1)).hom.app (op ⟨β + 1, ord_add_one_le hβγ⟩) ≫
        (terminalChainSuccIso F β).hom =
      (D.isoSucc β (ord_add_one_le hβγ)).hom ≫
        F.map ((terminalChainRestrictIso F (γ + 1)).hom.app
          (op ⟨β, (ord_le_add_one β).trans (ord_add_one_le hβγ)⟩)) := by
    let Dβ1 := TermChainUpTo.build F (β + 1)
    let Dβ := TermChainUpTo.build F β
    have hu : (TermChainUpTo.uniqueIso (D.restrict (ord_add_one_le hβγ)) Dβ1).hom.app
          (op ⟨β + 1, memIicSelf⟩) ≫ (Dβ1.isoSucc β (le_refl _)).hom =
        (D.isoSucc β (ord_add_one_le hβγ)).hom ≫
          F.map ((TermChainUpTo.uniqueIso (D.restrict (ord_add_one_le hβγ)) Dβ1).hom.app
            (op ⟨β, ord_le_add_one β⟩)) := by
      have h := (TermChainUpTo.natTransLift (𝟙 F) (D.restrict (ord_add_one_le hβγ)) Dβ1).2
        β (le_refl _)
      simpa only [NatTrans.id_app, Category.id_comp, TermChainUpTo.uniqueIso] using h
    have hres := TermChainUpTo.uniqueIso_restrict (D.restrict (ord_add_one_le hβγ)) Dβ1
      (ord_le_add_one β) β (le_refl _)
    have htr := congrArg (fun τ : ((D.restrict (ord_add_one_le hβγ)).restrict
        (ord_le_add_one β)).functor ⟶ Dβ.functor ↦ τ.app (op ⟨β, memIicSelf⟩))
      (TermChainUpTo.uniqueIso_trans ((D.restrict (ord_add_one_le hβγ)).restrict
        (ord_le_add_one β)) (Dβ1.restrict (ord_le_add_one β)) Dβ)
    change (TermChainUpTo.uniqueIso (D.restrict (ord_add_one_le hβγ)) Dβ1).hom.app
        (op ⟨β + 1, memIicSelf⟩) ≫
        (Dβ1.isoSucc β (le_refl _)).hom ≫
        F.map ((TermChainUpTo.uniqueIso (Dβ1.restrict (ord_le_add_one β)) Dβ).hom.app
          (op ⟨β, memIicSelf⟩)) =
      (D.isoSucc β (ord_add_one_le hβγ)).hom ≫
        F.map ((TermChainUpTo.uniqueIso (D.restrict ((ord_le_add_one β).trans (ord_add_one_le hβγ)))
          Dβ).hom.app (op ⟨β, memIicSelf⟩))
    rw [← Category.assoc, hu, Category.assoc, ← F.map_comp, ← hres]
    exact congrArg (fun g ↦ (D.isoSucc β (ord_add_one_le hβγ)).hom ≫ F.map g) htr
  let f1 : D.functor.obj (op ⟨γ + 1, memIicSelf⟩) ⟶
      D.functor.obj (op ⟨β + 1, ord_add_one_le hβγ⟩) :=
    D.functor.map (homOfLE (ord_add_one_le hβγ) :
      (⟨β + 1, ord_add_one_le hβγ⟩ : Set.Iic (γ + 1)) ⟶ ⟨γ + 1, memIicSelf⟩).op
  let f0 : D.functor.obj (op ⟨γ, ord_le_add_one γ⟩) ⟶
      D.functor.obj (op ⟨β, (ord_le_add_one β).trans (ord_add_one_le hβγ)⟩) :=
    D.functor.map (homOfLE hβγ :
      (⟨β, (ord_le_add_one β).trans (ord_add_one_le hβγ)⟩ : Set.Iic (γ + 1)) ⟶
        ⟨γ, ord_le_add_one γ⟩).op
  let rβ1 : D.functor.obj (op ⟨β + 1, ord_add_one_le hβγ⟩) ⟶ (terminalChain F).obj (op (β + 1)) :=
    (terminalChainRestrictIso F (γ + 1)).hom.app (op ⟨β + 1, ord_add_one_le hβγ⟩)
  let rβ : D.functor.obj (op ⟨β, (ord_le_add_one β).trans (ord_add_one_le hβγ)⟩) ⟶
      (terminalChain F).obj (op β) :=
    (terminalChainRestrictIso F (γ + 1)).hom.app
      (op ⟨β, (ord_le_add_one β).trans (ord_add_one_le hβγ)⟩)
  let rγ : D.functor.obj (op ⟨γ, ord_le_add_one γ⟩) ⟶ (terminalChain F).obj (op γ) :=
    (terminalChainRestrictIso F (γ + 1)).hom.app (op ⟨γ, ord_le_add_one γ⟩)
  have s1 : (terminalChain F).map (homOfLE (ord_add_one_le hβγ)).op ≫
        (terminalChainSuccIso F β).hom =
      (f1 ≫ rβ1) ≫ (terminalChainSuccIso F β).hom :=
    congrArg (· ≫ (terminalChainSuccIso F β).hom) hnatIso.symm
  have s2 : (f1 ≫ rβ1) ≫ (terminalChainSuccIso F β).hom =
      f1 ≫ (D.isoSucc β (ord_add_one_le hβγ)).hom ≫ F.map rβ := by
    rw [Category.assoc]; exact congrArg (f1 ≫ ·) hβ1
  have s3 : f1 ≫ (D.isoSucc β (ord_add_one_le hβγ)).hom ≫ F.map rβ =
      (D.isoSucc γ (le_refl _)).hom ≫ F.map (f0 ≫ rβ) := by
    rw [← Category.assoc, hD, Category.assoc, ← F.map_comp]
  have s4 : (D.isoSucc γ (le_refl _)).hom ≫ F.map (f0 ≫ rβ) =
      (D.isoSucc γ (le_refl _)).hom ≫ F.map (rγ ≫ (terminalChain F).map (homOfLE hβγ).op) :=
    congrArg (fun g ↦ (D.isoSucc γ (le_refl _)).hom ≫ F.map g) hnatIso0
  have s5 : (D.isoSucc γ (le_refl _)).hom ≫ F.map (rγ ≫ (terminalChain F).map (homOfLE hβγ).op) =
      (terminalChainSuccIso F γ).hom ≫ F.map ((terminalChain F).map (homOfLE hβγ).op) := by
    rw [F.map_comp, ← Category.assoc]; rfl
  exact s1.trans (s2.trans (s3.trans (s4.trans s5)))

/-- The global limit cone at an ordinal `l` in `terminalChain F`. -/
@[expose]
noncomputable def terminalChainConeAt (F : Type u ⥤ Type u) (l : Ordinal.{u}) :
    Cone ((OrderHom.Subtype.val (· < l)).monotone.functor.op ⋙ terminalChain F) where
  pt := (terminalChain F).obj (op l)
  π :=
    { app := fun x ↦ (terminalChain F).map (homOfLE (Set.mem_Iio.mp x.unop.2).le).op
      naturality := fun {x y} f ↦ by
        change 𝟙 _ ≫ (terminalChain F).map (homOfLE (Set.mem_Iio.mp y.unop.2).le).op =
          (terminalChain F).map (homOfLE (Set.mem_Iio.mp x.unop.2).le).op ≫
            (terminalChain F).map (homOfLE (leOfHom f.unop)).op
        rw [Category.id_comp, ← (terminalChain F).map_comp]; rfl }

/-- Notation 3.5: at every limit ordinal `l`, `terminalChainConeAt F l` is a limit cone. -/
theorem terminalChain_isLimit_at (F : Type u ⥤ Type u) (l : Ordinal.{u})
    (hl : Order.IsSuccLimit l) : Nonempty (IsLimit (terminalChainConeAt F l)) := by
  let D := TermChainUpTo.build F l
  obtain ⟨hL⟩ := D.isLimit_at l (le_refl l) hl
  let natIso : restrictIioOp D.functor (le_refl l) ≅
      (OrderHom.Subtype.val (· < l)).monotone.functor.op ⋙ terminalChain F :=
    NatIso.ofComponents
      (fun x ↦ (terminalChainRestrictIso F l).app (op ⟨x.unop.1, (Set.mem_Iio.mp x.unop.2).le⟩))
      (fun {x y} f ↦ (terminalChainRestrictIso F l).hom.naturality
        (homOfLE (leOfHom f.unop) :
          (⟨y.unop.1, (Set.mem_Iio.mp y.unop.2).le⟩ : Set.Iic l) ⟶
            ⟨x.unop.1, (Set.mem_Iio.mp x.unop.2).le⟩).op)
  have htop : (terminalChainRestrictIso F l).hom.app (op ⟨l, memIicSelf⟩) =
      𝟙 ((terminalChain F).obj (op l)) :=
    TermChainUpTo.uniqueIso_restrict_refl D l (le_refl l)
  let coneIso : (Cone.postcompose natIso.inv).obj (terminalChainConeAt F l) ≅
      coneAt D.functor (le_refl l) :=
    Cone.ext (Iso.refl _) (fun x ↦ by
      have hx : x.unop.1 ≤ l := (Set.mem_Iio.mp x.unop.2).le
      have hnat := (terminalChainRestrictIso F l).hom.naturality
        (homOfLE hx : (⟨x.unop.1, hx⟩ : Set.Iic l) ⟶ ⟨l, memIicSelf⟩).op
      change D.functor.map (homOfLE hx).op ≫
          (terminalChainRestrictIso F l).hom.app (op ⟨x.unop.1, hx⟩) =
        (terminalChainRestrictIso F l).hom.app (op ⟨l, memIicSelf⟩) ≫
          (terminalChain F).map (homOfLE hx).op at hnat
      rw [htop] at hnat
      replace hnat : D.functor.map (homOfLE hx).op ≫
          (terminalChainRestrictIso F l).hom.app (op ⟨x.unop.1, hx⟩) =
        (terminalChain F).map (homOfLE hx).op :=
        hnat.trans (Category.id_comp _)
      have hinv : (terminalChainRestrictIso F l).hom.app (op ⟨x.unop.1, hx⟩) ≫
          (terminalChainRestrictIso F l).inv.app (op ⟨x.unop.1, hx⟩) = 𝟙 _ :=
        congrArg (fun τ : D.functor ⟶ D.functor ↦ τ.app (op ⟨x.unop.1, hx⟩))
          (terminalChainRestrictIso F l).hom_inv_id
      dsimp only [Cone.postcompose, terminalChainConeAt, coneAt, natIso, NatIso.ofComponents,
        Iso.refl]
      simp only [NatTrans.comp_app]
      have hstep : (D.functor.map (homOfLE hx : (⟨x.unop.1, hx⟩ : Set.Iic l) ⟶
              ⟨l, memIicSelf⟩).op ≫
            (terminalChainRestrictIso F l).hom.app (op ⟨x.unop.1, hx⟩)) ≫
          (terminalChainRestrictIso F l).inv.app (op ⟨x.unop.1, hx⟩) =
        D.functor.map (homOfLE hx : (⟨x.unop.1, hx⟩ : Set.Iic l) ⟶ ⟨l, memIicSelf⟩).op := by
        rw [Category.assoc, hinv, Category.comp_id]
      exact (congrArg (· ≫ (terminalChainRestrictIso F l).inv.app (op ⟨x.unop.1, hx⟩))
        hnat.symm).trans hstep)
  exact ⟨(IsLimit.postcomposeInvEquiv natIso (terminalChainConeAt F l)).toFun
    (IsLimit.ofIsoLimit hL coneIso.symm)⟩

end Papers.arxiv_1906_11166
