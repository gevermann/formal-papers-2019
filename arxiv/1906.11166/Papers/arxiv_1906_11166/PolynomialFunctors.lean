module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiri Adamek, "On free completely iterative
   algebras", arXiv:1906.11166, https://arxiv.org/abs/1906.11166. Original paper copyright (c)
   2019 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Endofunctor.Algebra
public import Mathlib.CategoryTheory.Limits.Preserves.Filtered
public import Mathlib.CategoryTheory.Limits.Preserves.Limits
public import Mathlib.Data.PFunctor.Univariate.M
public import Papers.arxiv_1906_11166.OrderCompletion

import Mathlib.CategoryTheory.Filtered.Basic
import Mathlib.CategoryTheory.Limits.Types.Filtered
import Mathlib.CategoryTheory.Limits.Types.Limits

/-!
# Polynomial Functors and Tree Cutting (Section 2)

Formalization of Section 2 of `arXiv:1906.11166` ("On Free Completely Iterative
Algebras" by Jiří Adámek): finitary signatures `Σ`, polynomial set functors `H_Σ`, finite
`Σ`-trees `Φ_Σ X = μ H_{Σ_X}` (via `PFunctor.W`), all `Σ`-trees `Ψ_Σ X = ν H_{Σ_X}` (via
`PFunctor.M`), cutting `∂_n`, the order by cutting, directed completeness, and conservative
completion.

## Main definitions

* `Papers.arxiv_1906_11166.Signature`: finitary signature `Σ = (Σ_n)_{n ∈ ℕ}`.
* `Papers.arxiv_1906_11166.Signature.functor`: polynomial set functor `H_Σ : Type u ⥤ Type u`.
* `Papers.arxiv_1906_11166.plusConst`: the set functor `F(-) + X`.
* `Papers.arxiv_1906_11166.PhiSigma` and `Papers.arxiv_1906_11166.PsiSigma`: finite and
  possibly infinite `Σ`-trees over `X` (Remark 2.1).
* `Papers.arxiv_1906_11166.cutW` and `Papers.arxiv_1906_11166.cutM`: tree cutting at height
  `n` relabelling height-`n` leaves by `p` (Notation 2.3).
* `Papers.arxiv_1906_11166.treeCutSystem`: the `CutSystem` of cutting on `PFunctor.M`.

## Main results

* `Papers.arxiv_1906_11166.Signature.isInitialInitAlg`: `PFunctor.W S.toPFunctor` is the
  initial `H_Σ`-algebra.
* `Papers.arxiv_1906_11166.Signature.isTerminalTermCoalg`: `PFunctor.M S.toPFunctor` is the
  terminal `H_Σ`-coalgebra.
* `Papers.arxiv_1906_11166.Signature.preservesFilteredColimits` and
  `Papers.arxiv_1906_11166.Signature.preservesOmegaOpLimits`: every polynomial functor `H_Σ`
  is bicontinuous.
* `Papers.arxiv_1906_11166.psiSigma_hasDirectedSups`: Corollary 2.7.
* `Papers.arxiv_1906_11166.psiSigma_isConservativeCompletion`: Remark 2.8(3).
-/

public section

namespace Papers.arxiv_1906_11166

open CategoryTheory Limits TypeCat

universe u v

/-- A finitary signature `Σ = (Σ_n)_{n ∈ ℕ}` in universe `u` (`main.tex:138`). -/
@[ext]
structure Signature where
  /-- The type of `n`-ary operation symbols. -/
  ops : ℕ → Type u

namespace Signature

/-- The Mathlib `PFunctor` associated to a finitary signature `S`. -/
@[expose]
def toPFunctor (S : Signature.{u}) : PFunctor.{u, 0} where
  A := (n : ℕ) × S.ops n
  B a := Fin a.1

/-- The polynomial set functor `H_Σ X = ∐_{n ∈ ℕ} Σ_n × X^n` (`main.tex:138–142`). -/
@[expose]
def functor (S : Signature.{u}) : Type u ⥤ Type u where
  obj X := S.toPFunctor.Obj X
  map f := ↾(S.toPFunctor.map f)
  map_id _ := by
    ext ⟨a, g⟩
    rfl
  map_comp _ _ := by
    ext ⟨a, h⟩
    rfl

/-- Equivalence between `H_Σ X` and the explicit coproduct `∐_{n : ℕ} Σ_n × (Fin n → X)`. -/
def functorObjEquiv (S : Signature.{u}) (X : Type u) :
    S.functor.obj X ≃ (n : ℕ) × (S.ops n × (Fin n → X)) where
  toFun x := ⟨x.1.1, x.1.2, x.2⟩
  invFun y := ⟨⟨y.1, y.2.1⟩, y.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The extended signature `Σ_X = Σ + X` obtained by adding `X` as nullary symbols
(Remark 2.1(1), `main.tex:147–150`). -/
@[expose]
def withVars (S : Signature.{u}) (X : Type u) : Signature.{u} where
  ops
    | 0 => S.ops 0 ⊕ X
    | n + 1 => S.ops (n + 1)

/-- The initial `H_Σ`-algebra `(W S.toPFunctor, W.mk)` of finite `Σ`-trees. -/
@[expose]
def initAlg (S : Signature.{u}) : Endofunctor.Algebra S.functor where
  a := PFunctor.W S.toPFunctor
  str := ↾PFunctor.W.mk

/-- The unique `H_Σ`-algebra homomorphism from `initAlg S` to any `H_Σ`-algebra `A`. -/
def initAlgTo (S : Signature.{u}) (A : Endofunctor.Algebra S.functor) :
    S.initAlg ⟶ A where
  f := ↾(WType.elim A.a (fun s ↦ A.str ⟨s.1, s.2⟩))
  h := by
    ext ⟨a, g⟩
    rfl

/-- `initAlg S` is the initial `H_Σ`-algebra (Remark 2.1(1)). -/
def isInitialInitAlg (S : Signature.{u}) : IsInitial S.initAlg :=
  IsInitial.ofUniqueHom (initAlgTo S) fun A m ↦ by
    ext t
    induction t with
    | mk a f ih =>
      have hm : A.str (S.functor.map m.f ⟨a, f⟩) = m.f (S.initAlg.str ⟨a, f⟩) :=
        ConcreteCategory.congr_hom m.h (⟨a, f⟩ : S.functor.obj S.initAlg.a)
      change m.f (S.initAlg.str ⟨a, f⟩) =
        A.str (PFunctor.Obj.mk (P := S.toPFunctor) a (fun i ↦ (initAlgTo S A).f (f i)))
      rw [← hm]
      congr 1
      exact congrArg (PFunctor.Obj.mk (P := S.toPFunctor) a) (funext ih)

/-- The terminal `H_Σ`-coalgebra `(M S.toPFunctor, M.dest)` of all `Σ`-trees. -/
@[expose]
def termCoalg (S : Signature.{u}) : Endofunctor.Coalgebra S.functor where
  V := PFunctor.M S.toPFunctor
  str := ↾PFunctor.M.dest

/-- The unique `H_Σ`-coalgebra homomorphism from any `H_Σ`-coalgebra `V` to `termCoalg S`. -/
def termCoalgFrom (S : Signature.{u}) (V : Endofunctor.Coalgebra S.functor) :
    V ⟶ S.termCoalg where
  f := ↾(PFunctor.M.corec (F := S.toPFunctor) (fun v ↦ V.str v))
  h := by
    ext v
    exact (PFunctor.M.dest_corec (P := S.toPFunctor) (fun w ↦ V.str w) v).symm

private lemma approx_eq_sCorec {P : PFunctor.{u, 0}} {X : Type u} (str : X → P.Obj X)
    (g : X → PFunctor.M P) (hg : ∀ x, PFunctor.M.dest (g x) = P.map g (str x)) :
    ∀ (n : ℕ) (x : X), (g x).approx n = PFunctor.Approx.sCorec str x n
  | 0, _ => PFunctor.Approx.cofixA_eq_zero _ _ _
  | n + 1, x => by
    have hdest := hg x
    have hmk : g x = PFunctor.M.mk (P.map g (str x)) := by
      rw [← hdest, PFunctor.M.mk_dest]
    rw [hmk]
    change PFunctor.Approx.CofixA.intro (str x).1 (fun i ↦ (g ((str x).2 i)).approx n) =
      PFunctor.Approx.CofixA.intro (str x).1 (fun i ↦ PFunctor.Approx.sCorec str ((str x).2 i) n)
    congr 1
    funext i
    exact approx_eq_sCorec str g hg n ((str x).2 i)

/-- `termCoalg S` is the terminal `H_Σ`-coalgebra (Remark 2.1(2)). -/
def isTerminalTermCoalg (S : Signature.{u}) : IsTerminal S.termCoalg :=
  IsTerminal.ofUniqueHom (termCoalgFrom S) fun V m ↦ by
    ext v
    apply PFunctor.M.ext'
    intro n
    have hg : ∀ x : V.V, PFunctor.M.dest (m.f x) = S.toPFunctor.map m.f (V.str x) :=
      fun x ↦ (ConcreteCategory.congr_hom m.h x).symm
    exact approx_eq_sCorec (P := S.toPFunctor) (fun w ↦ V.str w) m.f hg n v

/-- Finite helper: lift a finite tuple of objects into a common object of a filtered category. -/
private lemma filtered_upper_fin {J : Type u} [Category.{u} J] [IsFiltered J] :
    ∀ {n : ℕ} (j : Fin n → J), ∃ k : J, Nonempty (∀ i : Fin n, j i ⟶ k)
  | 0, _ => ⟨IsFiltered.nonempty.some, ⟨fun i ↦ Fin.elim0 i⟩⟩
  | n + 1, j => by
    obtain ⟨k₀, ⟨f₀⟩⟩ := filtered_upper_fin (fun i : Fin n ↦ j i.castSucc)
    let k := IsFiltered.max k₀ (j (Fin.last n))
    refine ⟨k, ⟨fun i ↦ Fin.lastCases (IsFiltered.rightToMax k₀ (j (Fin.last n)))
      (fun r ↦ f₀ r ≫ IsFiltered.leftToMax k₀ (j (Fin.last n))) i⟩⟩

/-- Finite helper: equalize finitely many pairs of morphisms out of `j` in a filtered category. -/
private lemma filtered_merge_fin {J : Type u} [Category.{u} J] [IsFiltered J] {D : J ⥤ Type u} :
    ∀ {n : ℕ} {j : J} (g₁ g₂ : Fin n → D.obj j)
      (_ : ∀ i : Fin n, ∃ (k : J) (f : j ⟶ k), D.map f (g₁ i) = D.map f (g₂ i)),
      ∃ (k : J) (f : j ⟶ k), ∀ i : Fin n, D.map f (g₁ i) = D.map f (g₂ i)
  | 0, j, _, _, _ => ⟨j, 𝟙 j, fun i ↦ Fin.elim0 i⟩
  | n + 1, j, g₁, g₂, h => by
    obtain ⟨k₀, f₀, hf₀⟩ := filtered_merge_fin (fun i : Fin n ↦ g₁ i.castSucc)
      (fun i : Fin n ↦ g₂ i.castSucc) (fun i ↦ h i.castSucc)
    obtain ⟨k₁, f₁, hf₁⟩ := h (Fin.last n)
    let k₂ := IsFiltered.max k₀ k₁
    let a : j ⟶ k₂ := f₀ ≫ IsFiltered.leftToMax k₀ k₁
    let b : j ⟶ k₂ := f₁ ≫ IsFiltered.rightToMax k₀ k₁
    let k := IsFiltered.coeq a b
    let e : k₂ ⟶ k := IsFiltered.coeqHom a b
    refine ⟨k, a ≫ e, fun i ↦ ?_⟩
    refine Fin.lastCases ?_ (fun r ↦ ?_) i
    · have hcoeq : a ≫ e = b ≫ e := IsFiltered.coeq_condition a b
      rw [hcoeq]
      simp only [b, Category.assoc, Functor.map_comp, ConcreteCategory.comp_apply, hf₁]
    · simp only [a, Category.assoc, Functor.map_comp, ConcreteCategory.comp_apply, hf₀ r]

/-- Every polynomial functor `H_Σ` is finitary (preserves all `u`-small filtered colimits). -/
instance preservesFilteredColimits (S : Signature.{u}) :
    PreservesFilteredColimits S.functor where
  preserves_filtered_colimits J _ _ :=
    ⟨fun {D} ↦
      ⟨fun {c} hc ↦
        ⟨Types.FilteredColimit.isColimitOf' (D ⋙ S.functor) (S.functor.mapCocone c)
          (fun x ↦ by
            obtain ⟨⟨n, σ⟩, g⟩ := x
            have hsurj : ∀ i : Fin n, ∃ j y, c.ι.app j y = g i :=
              fun i ↦ Types.jointly_surjective_of_isColimit hc (g i)
            choose j y hy using hsurj
            obtain ⟨k, ⟨fk⟩⟩ := filtered_upper_fin j
            refine ⟨k, ⟨⟨n, σ⟩, fun i ↦ D.map (fk i) (y i)⟩, ?_⟩
            change PFunctor.Obj.mk (P := S.toPFunctor) ⟨n, σ⟩ g =
              PFunctor.Obj.mk (P := S.toPFunctor) ⟨n, σ⟩
                (fun i : Fin n ↦ c.ι.app k (D.map (fk i) (y i)))
            refine congrArg (PFunctor.Obj.mk (P := S.toPFunctor) ⟨n, σ⟩) (funext fun i ↦ ?_)
            have hw := ConcreteCategory.congr_hom (c.w (fk i)) (y i)
            exact (hy i).symm.trans hw.symm)
          (fun j x y hxy ↦ by
            obtain ⟨a₁, g₁⟩ := x
            obtain ⟨a₂, g₂⟩ := y
            have ha : a₁ = a₂ := congrArg Sigma.fst hxy
            subst ha
            have hg : ∀ i : Fin a₁.1, c.ι.app j (g₁ i) = c.ι.app j (g₂ i) := fun i ↦
              congrFun (eq_of_heq (Sigma.mk.inj hxy).2) i
            have hpair : ∀ i : Fin a₁.1,
                ∃ (k : J) (f : j ⟶ k), D.map f (g₁ i) = D.map f (g₂ i) :=
              fun i ↦ (Types.FilteredColimit.isColimit_eq_iff' hc (g₁ i) (g₂ i)).mp (hg i)
            obtain ⟨k, f, hf⟩ := filtered_merge_fin g₁ g₂ hpair
            refine ⟨k, f, ?_⟩
            exact congrArg (PFunctor.Obj.mk a₁) (funext hf))⟩⟩⟩

/-- Every polynomial functor `H_Σ` preserves limits of `ℕᵒᵖ`-chains (hence is bicontinuous). -/
instance preservesOmegaOpLimits (S : Signature.{u}) :
    PreservesLimitsOfShape ℕᵒᵖ S.functor where
  preservesLimit {D} :=
    ⟨fun {c} hc ↦ by
      rw [Types.isLimit_iff]
      intro s hs
      have hfst : ∀ n : ℕ, (s (Opposite.op n)).1 = (s (Opposite.op 0)).1 := by
        intro n
        exact congrArg Sigma.fst (hs (homOfLE (Nat.zero_le n)).op)
      let a := (s (Opposite.op 0)).1
      let sec : Fin a.1 → D.sections := fun i ↦
        ⟨fun n ↦ (s n).2 (cast (congrArg (fun b : (k : ℕ) × S.ops k ↦ Fin b.1)
          (hfst n.unop).symm) i),
         fun {n m} f ↦ by
          have h1 : (D ⋙ S.functor).map f (s n) = s m := hs f
          have hcast : ∀ (b₁ b₂ : (k : ℕ) × S.ops k) (h₁ : b₁ = a) (h₂ : b₂ = a)
              (g₁ : Fin b₁.1 → D.obj n) (g₂ : Fin b₂.1 → D.obj m)
              (_ : (⟨b₁, fun r ↦ D.map f (g₁ r)⟩ : S.functor.obj (D.obj m)) = ⟨b₂, g₂⟩),
              D.map f (g₁ (cast (congrArg (fun b : (k : ℕ) × S.ops k ↦ Fin b.1) h₁.symm) i)) =
              g₂ (cast (congrArg (fun b : (k : ℕ) × S.ops k ↦ Fin b.1) h₂.symm) i) := by
            rintro b₁ _ rfl rfl g₁ g₂ heq
            exact congrFun (eq_of_heq (Sigma.mk.inj heq).2) i
          exact hcast _ _ (hfst n.unop) (hfst m.unop) (s n).2 (s m).2 h1⟩
      let g : Fin a.1 → c.pt := fun i ↦ (Types.isLimitEquivSections hc).symm (sec i)
      refine ⟨⟨a, g⟩, fun n ↦ ?_, fun y hy ↦ ?_⟩
      · apply Sigma.ext (hfst n.unop).symm
        have hproj : ∀ (b : (k : ℕ) × S.ops k) (hb : b = a) (q : Fin b.1 → D.obj n)
            (_ : ∀ i : Fin a.1, c.π.app n (g i) =
              q (cast (congrArg (fun d : (k : ℕ) × S.ops k ↦ Fin d.1) hb.symm) i)),
            HEq (fun i : Fin a.1 ↦ c.π.app n (g i)) q := by
          rintro _ rfl q hval
          exact heq_of_eq (funext hval)
        refine hproj (s n).1 (hfst n.unop) (s n).2 (fun i ↦ ?_)
        exact Types.isLimitEquivSections_symm_apply hc (sec i) n
      · obtain ⟨b, h⟩ := y
        have hba : b = a := congrArg Sigma.fst (hy (Opposite.op 0))
        subst hba
        refine congrArg (PFunctor.Obj.mk (P := S.toPFunctor) a) (funext fun i ↦ ?_)
        apply (Types.isLimitEquivSections hc).injective
        apply Subtype.ext
        funext n
        have hyn := hy n
        dsimp only [g]
        rw [Types.isLimitEquivSections_apply, Equiv.apply_symm_apply]
        have hfun : ∀ (b' : (k : ℕ) × S.ops k) (hb' : b' = a) (q : Fin b'.1 → D.obj n)
            (_ : (⟨a, fun r ↦ c.π.app n (h r)⟩ : S.functor.obj (D.obj n)) = ⟨b', q⟩),
            c.π.app n (h i) =
              q (cast (congrArg (fun d : (k : ℕ) × S.ops k ↦ Fin d.1) hb'.symm) i) := by
          rintro _ rfl q heq
          exact congrFun (eq_of_heq (Sigma.mk.inj heq).2) i
        exact hfun (s n).1 (hfst n.unop) (s n).2 hyn⟩

end Signature

/-- The endofunctor `F(-) + X` on `Type u` (`main.tex:167, 825`). -/
@[expose]
def plusConst (F : Type u ⥤ Type u) (X : Type u) : Type u ⥤ Type u where
  obj Y := F.obj Y ⊕ X
  map f := ↾(Sum.map (F.map f) id)
  map_id Y := by
    ext y
    cases y with
    | inl a =>
      change Sum.inl (F.map (𝟙 Y) a) = Sum.inl a
      rw [F.map_id]
      rfl
    | inr x => rfl
  map_comp f g := by
    ext y
    cases y with
    | inl a =>
      change Sum.inl (F.map (f ≫ g) a) = Sum.inl (F.map g (F.map f a))
      rw [F.map_comp]
      rfl
    | inr x => rfl

/-- Natural isomorphism `H_{Σ_X} ≅ H_Σ(-) + X` (Remark 2.1(2) & Remark 5.2(2)). -/
@[expose]
def Signature.withVarsFunctorIso (S : Signature.{u}) (X : Type u) :
    (S.withVars X).functor ≅ plusConst S.functor X :=
  NatIso.ofComponents
    (fun Y ↦
      { hom := ↾fun t ↦
          match t with
          | ⟨⟨0, Sum.inl σ⟩, g⟩ => Sum.inl ⟨⟨0, σ⟩, g⟩
          | ⟨⟨0, Sum.inr x⟩, _⟩ => Sum.inr x
          | ⟨⟨n + 1, σ⟩, g⟩ => Sum.inl ⟨⟨n + 1, σ⟩, g⟩
        inv := ↾fun s ↦
          match s with
          | Sum.inl ⟨⟨0, σ⟩, g⟩ => ⟨⟨0, Sum.inl σ⟩, g⟩
          | Sum.inl ⟨⟨n + 1, σ⟩, g⟩ => ⟨⟨n + 1, σ⟩, g⟩
          | Sum.inr x => ⟨⟨0, Sum.inr x⟩, Fin.elim0⟩
        hom_inv_id := by
          ext ⟨⟨n, σ⟩, g⟩
          cases n with
          | zero =>
            cases σ with
            | inl s => rfl
            | inr x =>
              exact congrArg (PFunctor.Obj.mk (P := (S.withVars X).toPFunctor) ⟨0, Sum.inr x⟩)
                (funext fun i ↦ Fin.elim0 i)
          | succ n => rfl
        inv_hom_id := by
          ext s
          rcases s with ⟨⟨n, σ⟩, g⟩ | x
          · cases n <;> rfl
          · rfl })
    (fun {Y Z} f ↦ by
      ext ⟨⟨n, σ⟩, g⟩
      cases n with
      | zero => cases σ <;> rfl
      | succ n => rfl)

/-- Finite `Σ`-trees over `X`: `Φ_Σ X = μ H_{Σ_X}` (Remark 2.1(1), `main.tex:154`). -/
@[expose]
def PhiSigma (S : Signature.{u}) (X : Type u) : Type u :=
  PFunctor.W (S.withVars X).toPFunctor

/-- All (finite and infinite) `Σ`-trees over `X`: `Ψ_Σ X = ν H_{Σ_X}` (Remark 2.1(2),
`main.tex:167`). -/
@[expose]
def PsiSigma (S : Signature.{u}) (X : Type u) : Type u :=
  PFunctor.M (S.withVars X).toPFunctor

/-- Canonical embedding of finite `Σ`-trees `μ H_Σ` into all `Σ`-trees `ν H_Σ`. -/
def embedW (S : Signature.{u}) : PFunctor.W S.toPFunctor → PFunctor.M S.toPFunctor :=
  WType.elim (PFunctor.M S.toPFunctor) (fun s ↦ PFunctor.M.mk ⟨s.1, s.2⟩)

theorem embedW_mk (S : Signature.{u}) (a : S.toPFunctor.A)
    (f : S.toPFunctor.B a → PFunctor.W S.toPFunctor) :
    embedW S (WType.mk a f) = PFunctor.M.mk ⟨a, fun i ↦ embedW S (f i)⟩ := by
  rfl

theorem dest_embedW (S : Signature.{u}) (t : PFunctor.W S.toPFunctor) :
    PFunctor.M.dest (embedW S t) = S.toPFunctor.map (embedW S) (PFunctor.W.dest t) := by
  cases t with
  | mk a f => rfl

theorem embedW_injective (S : Signature.{u}) : Function.Injective (embedW S) := by
  intro s t h
  induction s generalizing t with
  | mk a f ih =>
    cases t with
    | mk b g =>
      have h1 := PFunctor.M.mk_inj h
      have hab : a = b := congrArg Sigma.fst h1
      subst hab
      have hfg : ∀ i, embedW S (f i) = embedW S (g i) :=
        fun i ↦ congrFun (eq_of_heq (Sigma.mk.inj h1).2) i
      congr 1
      exact funext fun i ↦ ih i (hfg i)

/-- The singleton leaf tree labelled by a nullary symbol `p ∈ Σ_0`. -/
@[expose]
def leafW {S : Signature.{u}} (p : S.ops 0) : PFunctor.W S.toPFunctor :=
  WType.mk ⟨0, p⟩ Fin.elim0

/-- Explicit tree formula for `leafW p`. -/
theorem leafW_eq {S : Signature.{u}} (p : S.ops 0) :
    leafW p = WType.mk (β := S.toPFunctor.B) ⟨0, p⟩ Fin.elim0 :=
  rfl

/-- Cutting a `Σ`-tree `t ∈ ν H_Σ` at height `n`, relabelling height-`n` nodes by `p ∈ Σ_0`,
producing a finite `Σ`-tree in `μ H_Σ` (Notation 2.3, `main.tex:193–195`). -/
def cutW {S : Signature.{u}} (p : S.ops 0) :
    ℕ → PFunctor.M S.toPFunctor → PFunctor.W S.toPFunctor
  | 0, _ => leafW p
  | n + 1, t =>
    let d := PFunctor.M.dest t
    WType.mk d.1 (fun i ↦ cutW p n (d.2 i))

/-- Cutting a `Σ`-tree viewed as an endomap `∂_n : ν H_Σ → ν H_Σ`. -/
@[expose]
def cutM {S : Signature.{u}} (p : S.ops 0) (n : ℕ) (t : PFunctor.M S.toPFunctor) :
    PFunctor.M S.toPFunctor :=
  embedW S (cutW p n t)

theorem cutW_zero {S : Signature.{u}} (p : S.ops 0) (t : PFunctor.M S.toPFunctor) :
    cutW p 0 t = leafW p := by
  rfl

theorem cutW_succ {S : Signature.{u}} (p : S.ops 0) (n : ℕ) (t : PFunctor.M S.toPFunctor) :
    cutW p (n + 1) t =
      WType.mk (PFunctor.M.dest t).1 (fun i ↦ cutW p n ((PFunctor.M.dest t).2 i)) := by
  rfl

theorem cutM_zero {S : Signature.{u}} (p : S.ops 0) (t : PFunctor.M S.toPFunctor) :
    cutM p 0 t = embedW S (leafW p) := by
  rfl

theorem cutW_embedW_cutW {S : Signature.{u}} (p : S.ops 0) :
    ∀ (n m : ℕ) (t : PFunctor.M S.toPFunctor),
      cutW p n (cutM p m t) = cutW p (min n m) t
  | 0, _, _ => by rfl
  | _ + 1, 0, _ => by
    rw [Nat.min_zero, cutM_zero, cutW_succ, cutW_zero]
    change WType.mk (β := S.toPFunctor.B) ⟨0, p⟩ _ =
      WType.mk (β := S.toPFunctor.B) ⟨0, p⟩ Fin.elim0
    congr 1
    exact funext fun i ↦ Fin.elim0 i
  | n + 1, m + 1, t => by
    rw [Nat.succ_min_succ, cutM, cutW_succ, cutW_succ, embedW_mk, PFunctor.M.dest_mk]
    dsimp only [PFunctor.Obj.fst_mk, PFunctor.Obj.snd_mk]
    congr 1
    exact funext fun i ↦ cutW_embedW_cutW p n m ((PFunctor.M.dest t).2 i)

theorem cutM_cutM {S : Signature.{u}} (p : S.ops 0) (n m : ℕ) (t : PFunctor.M S.toPFunctor) :
    cutM p n (cutM p m t) = cutM p (min n m) t :=
  congrArg (embedW S) (cutW_embedW_cutW p n m t)

theorem approx_cutM_eq {S : Signature.{u}} (p : S.ops 0) :
    ∀ (n : ℕ) (t : PFunctor.M S.toPFunctor), (cutM p n t).approx n = t.approx n
  | 0, _ => PFunctor.Approx.cofixA_eq_zero _ _ _
  | n + 1, t => by
    have hmk : t = PFunctor.M.mk (PFunctor.M.dest t) := (PFunctor.M.mk_dest t).symm
    conv_rhs => rw [hmk]
    change PFunctor.Approx.CofixA.intro (PFunctor.M.dest t).1
        (fun i ↦ (cutM p n ((PFunctor.M.dest t).2 i)).approx n) =
      PFunctor.Approx.CofixA.intro (PFunctor.M.dest t).1
        (fun i ↦ ((PFunctor.M.dest t).2 i).approx n)
    congr 1
    exact funext fun i ↦ approx_cutM_eq p n ((PFunctor.M.dest t).2 i)

theorem cutW_eq_of_approx_eq {S : Signature.{u}} (p : S.ops 0) :
    ∀ {n : ℕ} {s t : PFunctor.M S.toPFunctor},
      s.approx n = t.approx n → cutW p n s = cutW p n t
  | 0, _, _, _ => by rfl
  | n + 1, s, t, h => by
    have hs : s = PFunctor.M.mk (PFunctor.M.dest s) := (PFunctor.M.mk_dest s).symm
    have ht : t = PFunctor.M.mk (PFunctor.M.dest t) := (PFunctor.M.mk_dest t).symm
    rw [hs, ht] at h
    have hintro : PFunctor.Approx.CofixA.intro (PFunctor.M.dest s).1
        (fun i ↦ ((PFunctor.M.dest s).2 i).approx n) =
      PFunctor.Approx.CofixA.intro (PFunctor.M.dest t).1
        (fun i ↦ ((PFunctor.M.dest t).2 i).approx n) := h
    have haux : ∀ (a b : S.toPFunctor.A) (f : Fin a.1 → PFunctor.M S.toPFunctor)
        (g : Fin b.1 → PFunctor.M S.toPFunctor)
        (heq : PFunctor.Approx.CofixA.intro a (fun i ↦ (f i).approx n) =
          PFunctor.Approx.CofixA.intro b (fun i ↦ (g i).approx n)),
        WType.mk a (fun i ↦ cutW p n (f i)) = WType.mk b (fun i ↦ cutW p n (g i)) := by
      intro a b f g heq
      have hab : a = b := congrArg PFunctor.Approx.head' heq
      subst hab
      have hch : ∀ i : Fin a.1, (f i).approx n = (g i).approx n := fun i ↦ by
        have := congrFun (eq_of_heq (by
          have h' : PFunctor.Approx.children'
              (PFunctor.Approx.CofixA.intro a (fun i ↦ (f i).approx n)) ≍
            PFunctor.Approx.children'
              (PFunctor.Approx.CofixA.intro a (fun i ↦ (g i).approx n)) := by
            rw [heq]
          exact h')) i
        exact this
      congr 1
      exact funext fun i ↦ cutW_eq_of_approx_eq p (hch i)
    exact haux _ _ _ _ hintro

theorem cutW_embedW_of_depth {S : Signature.{u}} (p : S.ops 0) :
    ∀ (t : PFunctor.W S.toPFunctor), ∃ n : ℕ, ∀ m ≥ n, cutW p m (embedW S t) = t
  | WType.mk ⟨k, σ⟩ f => by
    have hih : ∀ i : Fin k, ∃ n : ℕ, ∀ m ≥ n, cutW p m (embedW S (f i)) = f i :=
      fun i ↦ cutW_embedW_of_depth p (f i)
    choose N hN using hih
    let M := Finset.univ.sup N
    refine ⟨M + 1, fun m hm ↦ ?_⟩
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    change WType.mk (⟨k, σ⟩ : S.toPFunctor.A)
        (fun i : Fin k ↦ cutW p m' (embedW S (f i))) = WType.mk ⟨k, σ⟩ f
    congr 1
    exact funext fun i ↦ hN i m'
      (le_trans (Finset.le_sup (Finset.mem_univ i)) (Nat.le_of_succ_le_succ hm))

/-- The `CutSystem` of tree cutting on `PFunctor.M S.toPFunctor` (Notation 2.3 & Definition 2.4). -/
@[expose]
def treeCutSystem (S : Signature.{u}) (p : S.ops 0) :
    CutSystem (PFunctor.M S.toPFunctor) where
  cut := cutM p
  cut_cut := cutM_cutM p
  cut_zero_const _ _ := by rw [cutM_zero, cutM_zero]
  ext_cut {s t} h := by
    apply PFunctor.M.ext'
    intro n
    rw [← approx_cutM_eq p n s, ← approx_cutM_eq p n t, h n]
  exists_limit c hc := by
    let s : PFunctor.M S.toPFunctor :=
      { approx := fun n ↦ (c n).approx n
        consistent := fun n ↦ by
          change PFunctor.Approx.Agree ((c n).approx n) ((c (n + 1)).approx (n + 1))
          have h1 : (c n).approx n = (c (n + 1)).approx n := by
            rw [← hc n, approx_cutM_eq]
          rw [h1]
          exact (c (n + 1)).consistent n }
    refine ⟨s, fun n ↦ ?_⟩
    have h1 : cutW p n s = cutW p n (c n) := cutW_eq_of_approx_eq p rfl
    have h2 : cutM p n (c n) = c n := by
      rw [← hc n, cutM_cutM, min_self]
    calc cutM p n s = embedW S (cutW p n s) := rfl
      _ = embedW S (cutW p n (c n)) := congrArg (embedW S) h1
      _ = cutM p n (c n) := rfl
      _ = c n := h2
  nonempty := ⟨embedW S (leafW p)⟩

/-- Cut projection of `treeCutSystem S p`. -/
theorem treeCutSystem_cut (S : Signature.{u}) (p : S.ops 0) (n : ℕ)
    (t : PFunctor.M S.toPFunctor) :
    (treeCutSystem S p).cut n t = cutM p n t :=
  rfl

/-- Order by cutting on `PFunctor.M S.toPFunctor` (`\label{D:cut}`, `main.tex:197–204`). -/
@[instance_reducible]
noncomputable def treeCompletePartialOrder (S : Signature.{u}) (p : S.ops 0) :
    CompletePartialOrder (PFunctor.M S.toPFunctor) :=
  (treeCutSystem S p).completePartialOrder

/-- Induced order by cutting on finite trees `PFunctor.W S.toPFunctor` via `embedW S`. -/
@[expose, instance_reducible]
def finiteTreePartialOrder (S : Signature.{u}) (p : S.ops 0) :
    PartialOrder (PFunctor.W S.toPFunctor) :=
  @PartialOrder.lift (PFunctor.W S.toPFunctor) (PFunctor.M S.toPFunctor)
    (treeCutSystem S p).partialOrder (embedW S) (embedW_injective S)

/-- The order embedding `μ H_Σ ↪o ν H_Σ` under the order by cutting. -/
@[expose]
def embedWOrderEmbedding (S : Signature.{u}) (p : S.ops 0) :
    @OrderEmbedding (PFunctor.W S.toPFunctor) (PFunctor.M S.toPFunctor)
      (finiteTreePartialOrder S p).toLE (treeCutSystem S p).partialOrder.toLE where
  toFun := embedW S
  inj' := embedW_injective S
  map_rel_iff' := Iff.rfl

/-- Remark 2.6(a): every `Σ`-tree over `X` is the join of its cuttings. -/
theorem psiSigma_isLUB_cut (S : Signature.{u}) (X : Type u) (p : S.ops 0 ⊕ X)
    (s : PsiSigma S X) :
    @IsLUB (PsiSigma S X) (treeCutSystem (S.withVars X) p).partialOrder.toLE
      (Set.range (fun n ↦ cutM p n s)) s :=
  (treeCutSystem (S.withVars X) p).isLUB_cut s

/-- Remark 2.6(b): every strictly increasing sequence in `Ψ_Σ X` consists of
finite trees in `Φ_Σ X` and has a unique upper bound in `Ψ_Σ X`. -/
theorem psiSigma_strictMono_finite_and_unique_upperBound (S : Signature.{u}) (X : Type u)
    (p : S.ops 0 ⊕ X) {c : ℕ → PsiSigma S X}
    (hc : @StrictMono ℕ (PsiSigma S X) _
      (treeCutSystem (S.withVars X) p).partialOrder.toPreorder c) :
    (∀ k : ℕ, ∃ t : PhiSigma S X, embedW (S.withVars X) t = c k) ∧
      ∃! s : PsiSigma S X, ∀ k : ℕ, (treeCutSystem (S.withVars X) p).le (c k) s := by
  refine ⟨fun k ↦ ?_, (treeCutSystem (S.withVars X) p).existsUnique_upperBound_of_strictMono hc⟩
  obtain ⟨n, hn⟩ := (treeCutSystem (S.withVars X) p).strictMono_eq_cut hc k
  exact ⟨cutW p n (c k), hn.symm⟩

/-- Remark 2.6(c): in a directed set `A ⊆ Ψ_Σ X`, all strictly increasing
`ω`-chains in `A` have the same upper bound. -/
theorem psiSigma_directed_unique_chain_upperBound (S : Signature.{u}) (X : Type u)
    (p : S.ops 0 ⊕ X) {A : Set (PsiSigma S X)}
    (hA : @DirectedOn (PsiSigma S X) (treeCutSystem (S.withVars X) p).partialOrder.le A)
    {c₁ c₂ : ℕ → PsiSigma S X}
    (hc₁ : @StrictMono ℕ (PsiSigma S X) _
      (treeCutSystem (S.withVars X) p).partialOrder.toPreorder c₁)
    (hc₂ : @StrictMono ℕ (PsiSigma S X) _
      (treeCutSystem (S.withVars X) p).partialOrder.toPreorder c₂)
    (hmem₁ : ∀ n, c₁ n ∈ A) (hmem₂ : ∀ n, c₂ n ∈ A)
    {s₁ s₂ : PsiSigma S X}
    (hs₁ : ∀ n, (treeCutSystem (S.withVars X) p).le (c₁ n) s₁)
    (hs₂ : ∀ n, (treeCutSystem (S.withVars X) p).le (c₂ n) s₂) :
    s₁ = s₂ := by
  let cs := treeCutSystem (S.withVars X) p
  obtain ⟨s, hs⟩ := cs.hasDirectedSups A ⟨c₁ 0, hmem₁ 0⟩ hA
  have h1 := (cs.existsUnique_upperBound_of_strictMono hc₁).unique hs₁ (fun n ↦ hs.1 (hmem₁ n))
  have h2 := (cs.existsUnique_upperBound_of_strictMono hc₂).unique hs₂ (fun n ↦ hs.1 (hmem₂ n))
  exact h1.trans h2.symm

/-- Corollary 2.7 (`\label{C:psi}`, `main.tex:234–236`): `Ψ_Σ X` is a cpo (has directed joins). -/
theorem psiSigma_hasDirectedSups (S : Signature.{u}) (X : Type u) (p : S.ops 0 ⊕ X) :
    @HasDirectedSups (PsiSigma S X) (treeCutSystem (S.withVars X) p).partialOrder.toPreorder :=
  (treeCutSystem (S.withVars X) p).hasDirectedSups

/-- Remark 2.8(3) (`\label{R:ideal}`, `main.tex:255–257`): `Ψ_Σ X` is a conservative completion
of `Φ_Σ X`. -/
theorem psiSigma_isConservativeCompletion (S : Signature.{u}) (X : Type u) (p : S.ops 0 ⊕ X) :
    @IsConservativeCompletion.{u, v, u} (PhiSigma S X) (PsiSigma S X)
      (finiteTreePartialOrder (S.withVars X) p)
      (treeCutSystem (S.withVars X) p).partialOrder
      (embedWOrderEmbedding (S.withVars X) p) :=
  @CutSystem.isConservativeCompletion (PsiSigma S X) (treeCutSystem (S.withVars X) p)
    (PhiSigma S X) (finiteTreePartialOrder (S.withVars X) p)
    (embedWOrderEmbedding (S.withVars X) p) (fun n x ↦ ⟨cutW p n x, rfl⟩)

end Papers.arxiv_1906_11166
