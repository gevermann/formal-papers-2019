module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiri Adamek, "On free completely iterative
   algebras", arXiv:1906.11166, https://arxiv.org/abs/1906.11166. Original paper copyright (c)
   2019 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1906_11166.ApproxSolutions
public import Papers.arxiv_1906_11166.TransfiniteMaps

import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.TakeDrop

/-!
# Concrete Examples, Counterexamples, and Non-Degenerate Witnesses (Sections 2–5)

Formalizes the concrete functor examples of `arXiv:1906.11166` ("On Free Completely Iterative
Algebras" by Jiří Adámek), together with the Case-1 counterexamples and repairs for Example 2.5(1)
(`main.tex:210`) and Example 5.6(1) (`main.tex:854`), and the non-cpo theorem for the finite
powerset functor `P_f` (Example 5.15, `main.tex:983`):

* Examples 2.2(1), 2.5(1), 5.6(1)–(2), 5.13(1)–(2): `F X = A × X` (`Φ X ≃ A^* × X`,
  `Ψ X ≃ A^* × X + A^ω`) and `F = Id` (`Φ X ≃ ℕ × X`, `Ψ X ≃ ℕ × X + 1`), with repaired
  order-by-cutting characterizations (`u <+: v` and `n ≤ m`) and Case-1 counterexample theorems
  `ex2_5_1_literal_proper_prefix_false` and `ex5_6_1_literal_strict_lt_false`.
* Examples 2.2(2), 5.6(3), 5.13(4): `F X = List X` (`X^*`) and `F X = (I → X) × Bool` for finite
  `I` (deterministic automata).
* Examples 5.6(4), 5.13(3): bounded powerset functor `P_k` — presentation, finitariness, and
  `ℕᵒᵖ`-limit preservation (bicontinuity).
* Example 5.13(5): Aczel–Mendler functor `(-)_2^3` — presentation with `ε`-equations
  `σ₁(x,x) = σ₂(x,x) = σ₃(x,x)`, finitariness, and bicontinuity.
* Examples 3.3(2), 3.9, 4.4, 4.9, 5.15: finite powerset functor `P_f` — `List`-presentation,
  finitariness, failure of `ℕᵒᵖ`-limit preservation (`finPowerset_not_preservesOmegaOpLimits`),
  and proof that neither `ν P_f` nor `Ψ_{P_f} X` is a cpo (`finPowerset_termCoalg_not_cpo`,
  `finPowerset_psi_not_cpo`).

## Main results

* `Papers.arxiv_1906_11166.unaryPsi_le_iff` &
  `Papers.arxiv_1906_11166.ex2_5_1_literal_proper_prefix_false`: Example 2.5(1) repair &
  Case-1 counterexample.
* `Papers.arxiv_1906_11166.idPhi_lt_iff` &
  `Papers.arxiv_1906_11166.ex5_6_1_literal_strict_lt_false`: Example 5.6(1) repair & Case-1
  counterexample.
* `Papers.arxiv_1906_11166.boundedPowerset_preservesOmegaOpLimits`: `P_k` is bicontinuous.
* `Papers.arxiv_1906_11166.aczelMendler_preservesOmegaOpLimits`: `(-)_2^3` is bicontinuous.
* `Papers.arxiv_1906_11166.finPowerset_not_preservesOmegaOpLimits`,
  `Papers.arxiv_1906_11166.finPowerset_termCoalg_not_cpo`,
  `Papers.arxiv_1906_11166.finPowerset_psi_not_cpo`: `P_f` is finitary but not bicontinuous,
  and `ν P_f` and `Ψ_{P_f} X` fail to be cpos.
-/

public section

namespace Papers.arxiv_1906_11166

open CategoryTheory CategoryTheory.Limits

universe u

private lemma type_congr_hom_ex {A B : Type u} {f g : A ⟶ B} (h : f = g) (x : A) : f x = g x := by
  rw [h]

/-! ## Examples 2.2(1), 2.5(1), 5.6(1)–(2), 5.13(1)–(2): `F X = A × X` and `F = Id` -/

/-- Signature with a set `A` of unary operation symbols and no other operations
(Example 2.2(1), `main.tex:180`). -/
@[expose]
def unarySig (A : Type u) : Signature.{u} where
  ops
    | 1 => A
    | 0 => PEmpty
    | _ + 2 => PEmpty

/-- The set functor `A × -` (Example 2.2(1)). -/
@[expose]
def unaryFunctor (A : Type u) : Type u ⥤ Type u where
  obj X := A × X
  map f := ↾Prod.map id f
  map_id _ := by apply ConcreteCategory.ext_apply; intro ⟨_, _⟩; rfl
  map_comp _ _ := by apply ConcreteCategory.ext_apply; intro ⟨_, _⟩; rfl

/-- Natural isomorphism `H_{unarySig A} ≅ A × -`. -/
def unarySigIso (A : Type u) : (unarySig A).functor ≅ unaryFunctor A :=
  NatIso.ofComponents
    (fun Y ↦
      { hom := ↾fun ⟨⟨n, σ⟩, g⟩ ↦
          match n, σ, g with
          | 0, σ, _ => PEmpty.elim σ
          | 1, a, g => (a, g ⟨0, Nat.zero_lt_one⟩)
          | _ + 2, σ, _ => PEmpty.elim σ
        inv := ↾fun ⟨a, y⟩ ↦ ⟨⟨1, a⟩, fun _ ↦ y⟩
        hom_inv_id := by
          apply ConcreteCategory.ext_apply
          intro ⟨⟨n, σ⟩, g⟩
          cases n with
          | zero => exact PEmpty.elim σ
          | succ n =>
            cases n with
            | zero =>
              change (⟨⟨1, σ⟩, fun _ ↦ g ⟨0, Nat.zero_lt_one⟩⟩ :
                (unarySig A).functor.obj Y) = ⟨⟨1, σ⟩, g⟩
              congr 1
              funext i
              exact congrArg g (Fin.ext (Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp i.isLt)).symm)
            | succ _ => exact PEmpty.elim σ
        inv_hom_id := by
          apply ConcreteCategory.ext_apply
          intro ⟨_, _⟩
          rfl })
    (fun {Y Z} f ↦ by
      apply ConcreteCategory.ext_apply
      intro ⟨⟨n, σ⟩, g⟩
      cases n with
      | zero => exact PEmpty.elim σ
      | succ n =>
        cases n with
        | zero => rfl
        | succ _ => exact PEmpty.elim σ)

private abbrev unaryVar {A X : Type u} (x : X) : ((unarySig A).withVars X).ops 0 := Sum.inr x

private abbrev unaryHead0 {A X : Type u} (x : X) : ((unarySig A).withVars X).toPFunctor.A :=
  ⟨0, unaryVar x⟩

private abbrev unaryHead1 {A X : Type u} (a : A) : ((unarySig A).withVars X).toPFunctor.A :=
  ⟨1, a⟩

/-- Finite unary trees over `X`: `A^* × X` (Example 2.2(1), Example 5.6(2)). -/
def unaryPhiToList {A X : Type u} : PhiSigma (unarySig A) X → List A × X
  | WType.mk ⟨0, Sum.inl σ⟩ _ => PEmpty.elim σ
  | WType.mk ⟨0, Sum.inr x⟩ _ => ([], x)
  | WType.mk ⟨1, a⟩ f =>
      let r := unaryPhiToList (f ⟨0, Nat.zero_lt_one⟩)
      (a :: r.1, r.2)
  | WType.mk ⟨_ + 2, σ⟩ _ => PEmpty.elim σ

/-- Convert `(u, x) ∈ A^* × X` into a finite unary tree in `Φ_{unarySig A} X`. -/
def listToUnaryPhi {A X : Type u} : List A × X → PhiSigma (unarySig A) X
  | ([], x) => WType.mk (β := ((unarySig A).withVars X).toPFunctor.B) (unaryHead0 x) Fin.elim0
  | (a :: u, x) =>
      WType.mk (β := ((unarySig A).withVars X).toPFunctor.B) (unaryHead1 a)
        (fun _ ↦ listToUnaryPhi (u, x))

/-- Explicit equivalence `Φ_{unarySig A} X ≃ A^* × X` (Example 5.6(2), `main.tex:860`). -/
def unaryPhiEquiv (A X : Type u) : PhiSigma (unarySig A) X ≃ List A × X where
  toFun := unaryPhiToList
  invFun := listToUnaryPhi
  left_inv t := by
    induction t with
    | mk a f ih =>
      rcases a with ⟨n, σ⟩
      cases n with
      | zero =>
        cases σ with
        | inl e => exact PEmpty.elim e
        | inr x =>
          simp only [unaryPhiToList, listToUnaryPhi]
          congr 1; funext i; exact Fin.elim0 i
      | succ n =>
        cases n with
        | zero =>
          simp only [unaryPhiToList]
          rw [listToUnaryPhi.eq_def]
          dsimp only
          congr 1
          funext i
          rw [ih ⟨0, Nat.zero_lt_one⟩]
          exact congrArg f (Fin.ext (Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp i.isLt)).symm)
        | succ _ => exact PEmpty.elim σ
  right_inv := fun ⟨u, x⟩ ↦ by
    induction u with
    | nil => simp only [listToUnaryPhi, unaryPhiToList]
    | cons a u ih =>
      simp only [listToUnaryPhi, unaryPhiToList]
      rw [ih]

/-- Explicit `CutSystem` on `(List A × X) ⊕ (ℕ → A)` representing `Ψ_{A × -} X = A^* × X + A^ω`
with cutting at depth `n` relabelling by `p ∈ X` (Example 2.2(1) & Example 2.5(1)). -/
@[expose]
def unaryPsiCut {A X : Type u} (p : X) (n : ℕ) :
    (List A × X) ⊕ (ℕ → A) → (List A × X) ⊕ (ℕ → A)
  | Sum.inl (u, x) =>
      if u.length < n then Sum.inl (u, x) else Sum.inl (u.take n, p)
  | Sum.inr w => Sum.inl (List.ofFn (fun i : Fin n ↦ w i.val), p)

/-- Coalgebra structure on `(List A × X) ⊕ (ℕ → A)` for `(unarySig A).withVars X`. -/
@[expose]
def unaryPsiCoalg (A X : Type u) :
    Endofunctor.Coalgebra ((unarySig A).withVars X).functor where
  V := (List A × X) ⊕ (ℕ → A)
  str := ↾fun s ↦
    match s with
    | Sum.inl ([], x) => ⟨⟨0, Sum.inr x⟩, Fin.elim0⟩
    | Sum.inl (a :: u, x) => ⟨⟨1, a⟩, fun _ ↦ Sum.inl (u, x)⟩
    | Sum.inr w => ⟨⟨1, w 0⟩, fun _ ↦ Sum.inr (fun k ↦ w (k + 1))⟩

/-- Embed `(List A × X) ⊕ (ℕ → A)` into `PsiSigma (unarySig A) X = M_{Σ_X}` as the unique
coalgebra homomorphism from `unaryPsiCoalg A X`. -/
def unaryPsiFromSum (A X : Type u) :
    (List A × X) ⊕ (ℕ → A) → PsiSigma (unarySig A) X :=
  ((unarySig A).withVars X).termCoalgFrom (unaryPsiCoalg A X) |>.f

private lemma unaryPsiFromSum_dest {A X : Type u} (s : (List A × X) ⊕ (ℕ → A)) :
    PFunctor.M.dest (unaryPsiFromSum A X s) =
      ((unarySig A).withVars X).toPFunctor.map (unaryPsiFromSum A X)
        ((unaryPsiCoalg A X).str s) :=
  (type_congr_hom_ex (((unarySig A).withVars X).termCoalgFrom (unaryPsiCoalg A X)).h s).symm

private lemma cutW_unaryPsiFromSum {A X : Type u} (p : X) :
    ∀ (n : ℕ) (s : (List A × X) ⊕ (ℕ → A)),
      cutW (S := (unarySig A).withVars X) (unaryVar p) n
          (unaryPsiFromSum A X s : ((unarySig A).withVars X).toPFunctor.M) =
        match unaryPsiCut p n s with
        | Sum.inl (u, x) => listToUnaryPhi (u, x)
        | Sum.inr _ => leafW (S := (unarySig A).withVars X) (unaryVar p)
  | 0, Sum.inl (u, x) =>
    (cutW_zero (S := (unarySig A).withVars X) (unaryVar p) _).trans (by
      simp only [unaryPsiCut, Nat.not_lt_zero, ↓reduceIte, List.take_zero, leafW, listToUnaryPhi]
      rfl)
  | 0, Sum.inr w =>
    (cutW_zero (S := (unarySig A).withVars X) (unaryVar p) _).trans (by
      rw [leafW]; change WType.mk (unaryHead0 p) Fin.elim0 = listToUnaryPhi ([], p)
      simp only [listToUnaryPhi])
  | n + 1, Sum.inl ([], x) =>
    (cutW_succ (S := (unarySig A).withVars X) (unaryVar p) n _).trans (by
      rw [unaryPsiFromSum_dest]
      change WType.mk (unaryHead0 x) _ = listToUnaryPhi ([], x)
      simp only [listToUnaryPhi]
      congr 1; funext i; exact Fin.elim0 i)
  | n + 1, Sum.inl (a :: u, x) =>
    (cutW_succ (S := (unarySig A).withVars X) (unaryVar p) n _).trans (by
      rw [unaryPsiFromSum_dest]
      have ih := cutW_unaryPsiFromSum p n (Sum.inl (u, x))
      simp only [unaryPsiCut] at ih ⊢
      by_cases hlt : u.length < n
      · have hlt' : (a :: u).length < n + 1 := Nat.succ_lt_succ hlt
        simp only [hlt', ↓reduceIte, listToUnaryPhi]
        simp only [hlt, ↓reduceIte] at ih
        change WType.mk (unaryHead1 a) _ = WType.mk (unaryHead1 a) _
        congr 1; funext _; exact ih
      · have hlt' : ¬ (a :: u).length < n + 1 := fun h ↦ hlt (Nat.lt_of_succ_lt_succ h)
        simp only [hlt', ↓reduceIte, List.take_succ_cons, listToUnaryPhi]
        simp only [hlt, ↓reduceIte] at ih
        change WType.mk (unaryHead1 a) _ = WType.mk (unaryHead1 a) _
        congr 1; funext _; exact ih)
  | n + 1, Sum.inr w =>
    (cutW_succ (S := (unarySig A).withVars X) (unaryVar p) n _).trans (by
      rw [unaryPsiFromSum_dest]
      have ih := cutW_unaryPsiFromSum p n (Sum.inr (fun k ↦ w (k + 1)))
      simp only [unaryPsiCut] at ih ⊢
      change WType.mk (unaryHead1 (w 0))
          (fun _ ↦ cutW (S := (unarySig A).withVars X) (unaryVar p) n
            (unaryPsiFromSum A X (Sum.inr (fun k ↦ w (k + 1))))) =
        listToUnaryPhi (List.ofFn (fun i : Fin (n + 1) ↦ w i.val), p)
      rw [List.ofFn_succ]
      simp only [listToUnaryPhi]
      congr 1; funext _; exact ih)

private lemma unaryPsiFromSum_listToUnaryPhi {A X : Type u} (u : List A) (x : X) :
    unaryPsiFromSum A X (Sum.inl (u, x)) =
      embedW ((unarySig A).withVars X) (listToUnaryPhi (u, x)) := by
  induction u with
  | nil =>
    simp only [listToUnaryPhi]
    have h1 : unaryPsiFromSum A X (Sum.inl ([], x)) =
        PFunctor.M.mk (F := ((unarySig A).withVars X).toPFunctor) ⟨unaryHead0 x, Fin.elim0⟩ := by
      rw [← PFunctor.M.mk_dest (unaryPsiFromSum A X (Sum.inl ([], x))), unaryPsiFromSum_dest]
      congr 1
      refine Sigma.ext rfl (heq_of_eq (funext fun i ↦ Fin.elim0 i))
    have h2 := embedW_mk ((unarySig A).withVars X) (unaryHead0 x) Fin.elim0
    refine h1.trans ((congrArg PFunctor.M.mk ?_).trans h2.symm)
    exact Sigma.ext rfl (heq_of_eq (funext fun i ↦ Fin.elim0 i))
  | cons a u ih =>
    simp only [listToUnaryPhi]
    have h1 : unaryPsiFromSum A X (Sum.inl (a :: u, x)) =
        PFunctor.M.mk (F := ((unarySig A).withVars X).toPFunctor)
          ⟨unaryHead1 a, fun _ ↦ unaryPsiFromSum A X (Sum.inl (u, x))⟩ := by
      rw [← PFunctor.M.mk_dest (unaryPsiFromSum A X (Sum.inl (a :: u, x))), unaryPsiFromSum_dest]
      rfl
    have h2 := embedW_mk ((unarySig A).withVars X) (unaryHead1 a) (fun _ ↦ listToUnaryPhi (u, x))
    exact h1.trans ((congrArg (fun z ↦ PFunctor.M.mk (F := ((unarySig A).withVars X).toPFunctor)
      ⟨unaryHead1 a, fun _ ↦ z⟩) ih).trans h2.symm)

/-- Example 2.2(1) & Example 5.13(2) (`main.tex:182, 942`): bijection
`Ψ_{A × -} X ≃ (A^* × X) ⊕ (ℕ → A)`. -/
noncomputable def unaryPsiEquiv (A X : Type u) :
    PsiSigma (unarySig A) X ≃ (List A × X) ⊕ (ℕ → A) :=
  (Equiv.ofBijective (unaryPsiFromSum A X) ⟨by
    intro s₁ s₂ h
    rcases s₁ with ⟨u₁, x₁⟩ | w₁ <;> rcases s₂ with ⟨u₂, x₂⟩ | w₂
    · have hc := congrArg (cutW (S := (unarySig A).withVars X) (Sum.inr x₁)
        (max u₁.length u₂.length + 1)) h
      rw [cutW_unaryPsiFromSum, cutW_unaryPsiFromSum] at hc
      have hlt₁ : u₁.length < max u₁.length u₂.length + 1 :=
        Nat.lt_succ_of_le (le_max_left _ _)
      have hlt₂ : u₂.length < max u₁.length u₂.length + 1 :=
        Nat.lt_succ_of_le (le_max_right _ _)
      simp only [unaryPsiCut, hlt₁, hlt₂, ↓reduceIte] at hc
      exact congrArg Sum.inl ((unaryPhiEquiv A X).symm.injective hc)
    · have hc := congrArg (cutW (S := (unarySig A).withVars X) (Sum.inr x₁) (u₁.length + 1)) h
      rw [cutW_unaryPsiFromSum, cutW_unaryPsiFromSum] at hc
      have hlt₁ : u₁.length < u₁.length + 1 := Nat.lt_succ_self _
      simp only [unaryPsiCut, hlt₁, ↓reduceIte] at hc
      have heq := (unaryPhiEquiv A X).symm.injective hc
      have hlen := congrArg (fun p : List A × X ↦ p.1.length) heq
      simp only [List.length_ofFn] at hlen
      omega
    · have hc := congrArg (cutW (S := (unarySig A).withVars X) (Sum.inr x₂) (u₂.length + 1)) h
      rw [cutW_unaryPsiFromSum, cutW_unaryPsiFromSum] at hc
      have hlt₂ : u₂.length < u₂.length + 1 := Nat.lt_succ_self _
      simp only [unaryPsiCut, hlt₂, ↓reduceIte] at hc
      have heq := (unaryPhiEquiv A X).symm.injective hc
      have hlen := congrArg (fun p : List A × X ↦ p.1.length) heq
      simp only [List.length_ofFn] at hlen
      omega
    · refine congrArg Sum.inr (funext fun k ↦ ?_)
      have hne : ∀ m (t₁ t₂ : PsiSigma (unarySig A) X),
          t₁ = t₂ →
          ∀ (v₁ v₂ : ℕ → A),
            t₁ = unaryPsiFromSum A X (Sum.inr v₁) →
            t₂ = unaryPsiFromSum A X (Sum.inr v₂) → v₁ m = v₂ m := by
        intro m
        induction m with
        | zero =>
          intro t₁ t₂ ht v₁ v₂ h1 h2
          subst h1 h2
          have hd := congrArg (fun z ↦ (PFunctor.M.dest z).1) ht
          rw [unaryPsiFromSum_dest, unaryPsiFromSum_dest] at hd
          exact eq_of_heq (Sigma.mk.inj hd).2
        | succ m ih =>
          intro t₁ t₂ ht v₁ v₂ h1 h2
          subst h1 h2
          have hd := congrArg PFunctor.M.dest ht
          rw [unaryPsiFromSum_dest, unaryPsiFromSum_dest] at hd
          have hch := congrFun (eq_of_heq (Sigma.mk.inj hd).2) ⟨0, Nat.zero_lt_one⟩
          exact ih _ _ hch (fun r ↦ v₁ (r + 1)) (fun r ↦ v₂ (r + 1)) rfl rfl
      exact hne k _ _ h w₁ w₂ rfl rfl,
   by
    intro t
    by_cases hfin : ∃ t₀ : PhiSigma (unarySig A) X, embedW ((unarySig A).withVars X) t₀ = t
    · obtain ⟨t₀, rfl⟩ := hfin
      refine ⟨Sum.inl (unaryPhiEquiv A X t₀), ?_⟩
      rw [unaryPsiFromSum_listToUnaryPhi]
      exact congrArg (embedW ((unarySig A).withVars X)) ((unaryPhiEquiv A X).left_inv t₀)
    · have hstep : ∀ s : PsiSigma (unarySig A) X,
          (∀ t₀, embedW ((unarySig A).withVars X) t₀ ≠ s) →
          ∃ (a : A) (s' : PsiSigma (unarySig A) X),
            PFunctor.M.dest s = ⟨unaryHead1 a, fun _ ↦ s'⟩ ∧
            ∀ t₀, embedW ((unarySig A).withVars X) t₀ ≠ s' := by
        intro s hs
        cases hd : PFunctor.M.dest s with
        | mk head ch =>
          rcases head with ⟨n, σ⟩
          cases n with
          | zero =>
            cases σ with
            | inl e => exact PEmpty.elim e
            | inr x =>
              exfalso
              refine hs (WType.mk (unaryHead0 x) Fin.elim0) ?_
              have hmk := embedW_mk ((unarySig A).withVars X) (unaryHead0 x) Fin.elim0
              refine hmk.trans ((congrArg PFunctor.M.mk ?_).trans
                ((congrArg PFunctor.M.mk hd.symm).trans (PFunctor.M.mk_dest s)))
              exact Sigma.ext rfl (heq_of_eq (funext fun i ↦ Fin.elim0 i))
          | succ n =>
            cases n with
            | zero =>
              refine ⟨σ, ch ⟨0, Nat.zero_lt_one⟩, ?_, ?_⟩
              · congr 1
                funext i
                exact congrArg ch (Fin.ext (Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp i.isLt)))
              · intro t₀ ht₀
                refine hs (WType.mk (unaryHead1 σ) (fun _ ↦ t₀)) ?_
                have hmk := embedW_mk ((unarySig A).withVars X) (unaryHead1 σ) (fun _ ↦ t₀)
                refine hmk.trans ((congrArg PFunctor.M.mk ?_).trans
                  ((congrArg PFunctor.M.mk hd.symm).trans (PFunctor.M.mk_dest s)))
                refine Sigma.ext rfl (heq_of_eq (funext fun i ↦ ?_))
                rw [ht₀]
                exact congrArg ch
                  (Fin.ext (Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp i.isLt)).symm)
            | succ _ => exact PEmpty.elim σ
      have hnotfin : ∀ t₀, embedW ((unarySig A).withVars X) t₀ ≠ t := fun t₀ ht₀ ↦ hfin ⟨t₀, ht₀⟩
      let Sub := { s : PsiSigma (unarySig A) X // ∀ t₀, embedW ((unarySig A).withVars X) t₀ ≠ s }
      let next : Sub → Sub := fun s ↦
        ⟨(hstep s.1 s.2).choose_spec.choose, (hstep s.1 s.2).choose_spec.choose_spec.2⟩
      let seq : ℕ → Sub := fun k ↦ Nat.rec ⟨t, hnotfin⟩ (fun _ s ↦ next s) k
      let w : ℕ → A := fun k ↦ (hstep (seq k).1 (seq k).2).choose
      refine ⟨Sum.inr w, ?_⟩
      have hgen : ∀ (m : ℕ) (k : ℕ),
          (unaryPsiFromSum A X (Sum.inr (fun r ↦ w (k + r)))).approx m = (seq k).1.approx m := by
        intro m
        induction m with
        | zero => intro _; exact PFunctor.Approx.cofixA_eq_zero _ _ _
        | succ m ih =>
          intro k
          have h1 : unaryPsiFromSum A X (Sum.inr (fun r ↦ w (k + r))) =
              PFunctor.M.mk (F := ((unarySig A).withVars X).toPFunctor)
                ⟨unaryHead1 (w k),
                  fun _ ↦ unaryPsiFromSum A X (Sum.inr (fun r ↦ w (k + 1 + r)))⟩ := by
            rw [← PFunctor.M.mk_dest (unaryPsiFromSum A X _), unaryPsiFromSum_dest]
            change PFunctor.M.mk (F := ((unarySig A).withVars X).toPFunctor)
                ⟨unaryHead1 (w (k + 0)),
                  fun _ ↦ unaryPsiFromSum A X (Sum.inr (fun r ↦ w (k + (r + 1))))⟩ = _
            have h0 : w (k + 0) = w k := congrArg w (Nat.add_zero k)
            have hfun : (fun r : ℕ ↦ w (k + (r + 1))) = (fun r : ℕ ↦ w (k + 1 + r)) :=
              funext fun r ↦ show w (k + (r + 1)) = w (k + 1 + r) by
                rw [← Nat.add_assoc, Nat.add_right_comm]
            rw [h0, hfun]
          have h2 : (seq k).1 =
              PFunctor.M.mk (F := ((unarySig A).withVars X).toPFunctor)
                ⟨unaryHead1 (w k), fun _ ↦ (seq (k + 1)).1⟩ := by
            rw [← PFunctor.M.mk_dest (seq k).1]
            exact congrArg PFunctor.M.mk (hstep (seq k).1 (seq k).2).choose_spec.choose_spec.1
          rw [h1, h2]
          change PFunctor.Approx.CofixA.intro (unaryHead1 (w k)) (fun _ ↦ _) =
            PFunctor.Approx.CofixA.intro (unaryHead1 (w k)) (fun _ ↦ _)
          congr 1; funext _; exact ih (k + 1)
      apply PFunctor.M.ext'
      intro m
      have h0 := hgen m 0
      simp only [Nat.zero_add] at h0
      exact h0⟩).symm

/-- Repaired Example 2.5(1) & Example 5.6(2) (`\label{E:cut}`, `main.tex:208–212, 864`):
explicit characterization of the order by cutting on `Ψ_{A × -} X ≃ (A^* × X) ⊕ (ℕ → A)`.
In particular, on `A^* × X`, `(u, x) ≤ (v, y) ↔ (u, x) = (v, y) ∨ (u <+: v ∧ x = p)` (repairing
"proper prefix" in `main.tex:210` to non-strict prefix `u <+: v`). -/
theorem unaryPsi_le_iff {A X : Type u} (p : X) (s₁ s₂ : (List A × X) ⊕ (ℕ → A)) :
    (treeCutSystem ((unarySig A).withVars X) (Sum.inr p)).le
        (unaryPsiFromSum A X s₁) (unaryPsiFromSum A X s₂) ↔
      match s₁, s₂ with
      | Sum.inl (u, x), Sum.inl (v, y) => (u, x) = (v, y) ∨ (u <+: v ∧ x = p)
      | Sum.inl (u, x), Sum.inr w => (∀ i : Fin u.length, u[i] = w i.val) ∧ x = p
      | Sum.inr _, Sum.inl _ => False
      | Sum.inr w₁, Sum.inr w₂ => w₁ = w₂ := by
  have hinj : Function.Injective (unaryPsiFromSum A X) := (unaryPsiEquiv A X).symm.injective
  have hcut : ∀ (n : ℕ) (s : (List A × X) ⊕ (ℕ → A)),
      cutM (S := (unarySig A).withVars X) (Sum.inr p) n (unaryPsiFromSum A X s) =
        unaryPsiFromSum A X (unaryPsiCut p n s) := by
    intro n s
    change embedW ((unarySig A).withVars X)
      (cutW (S := (unarySig A).withVars X) (Sum.inr p) n (unaryPsiFromSum A X s)) = _
    rw [cutW_unaryPsiFromSum]
    cases hc : unaryPsiCut p n s with
    | inl uv => exact (unaryPsiFromSum_listToUnaryPhi uv.1 uv.2).symm
    | inr w =>
      cases s with
      | inl uv =>
        simp only [unaryPsiCut] at hc
        split_ifs at hc
      | inr w' => simp only [unaryPsiCut] at hc; cases hc
  change (unaryPsiFromSum A X s₁ = unaryPsiFromSum A X s₂ ∨
      ∃ n, unaryPsiFromSum A X s₁ = cutM (S := (unarySig A).withVars X) (unaryVar p) n
        (unaryPsiFromSum A X s₂)) ↔ _
  simp only [hcut]
  cases s₁ with
  | inl uv =>
    rcases uv with ⟨u, x⟩
    cases s₂ with
    | inl vy =>
      rcases vy with ⟨v, y⟩
      constructor
      · rintro (heq | ⟨n, hn⟩)
        · exact Or.inl (Sum.inl.inj (hinj heq))
        · have h := hinj hn
          simp only [unaryPsiCut] at h
          split_ifs at h with hlt
          · exact Or.inl (Sum.inl.inj h)
          · rcases Prod.mk.inj (Sum.inl.inj h) with ⟨hu, hx⟩
            exact Or.inr ⟨hu ▸ List.take_prefix n v, hx⟩
      · rintro (heq | ⟨hpref, rfl⟩)
        · rw [heq]; exact Or.inl rfl
        · refine Or.inr ⟨u.length, congrArg (unaryPsiFromSum A X) ?_⟩
          simp only [unaryPsiCut]
          obtain ⟨r, rfl⟩ := hpref
          have hnot : ¬ (u ++ r).length < u.length := by
            simp only [List.length_append]; omega
          simp only [hnot, ↓reduceIte, List.take_left]
    | inr w =>
      constructor
      · rintro (heq | ⟨n, hn⟩)
        · cases hinj heq
        · have h := Sum.inl.inj (hinj hn)
          rcases Prod.mk.inj h with ⟨hu, hx⟩
          refine ⟨fun i ↦ ?_, hx⟩
          have hi : i.val < n := by
            have hlen : u.length = n := by rw [hu, List.length_ofFn]
            exact hlen ▸ i.isLt
          have hget : u[i.val] = (List.ofFn (fun j : Fin n ↦ w j.val))[i.val]'(by
              rw [List.length_ofFn]; exact hi) := by
            subst hu; rfl
          change u[i.val] = w i.val
          simpa only [List.getElem_ofFn] using hget
      · rintro ⟨hpref, rfl⟩
        refine Or.inr ⟨u.length, congrArg (unaryPsiFromSum A X) ?_⟩
        simp only [unaryPsiCut]
        congr 1; congr 1
        apply List.ext_getElem
        · simp only [List.length_ofFn]
        · intro i hi₁ hi₂
          rw [List.getElem_ofFn]
          exact hpref ⟨i, hi₁⟩
  | inr w₁ =>
    cases s₂ with
    | inl vy =>
      constructor
      · rintro (heq | ⟨n, hn⟩)
        · cases hinj heq
        · have h := hinj hn
          simp only [unaryPsiCut] at h
          split_ifs at h
      · exact False.elim
    | inr w₂ =>
      constructor
      · rintro (heq | ⟨n, hn⟩)
        · exact Sum.inr.inj (hinj heq)
        · have h := hinj hn
          simp only [unaryPsiCut] at h
          cases h
      · rintro rfl; exact Or.inl rfl

/-- Case-1 counterexample refuting the literal "proper prefix" claim of Example 2.5(1)
(`\label{E:cut}`, `main.tex:210`): for `A = PUnit`, `X = Bool`, `p = false`,
`([], false) < ([], true)` holds in the cutting order (`∂_0 ([], true) = ([], false)`), yet `[]`
is NOT a proper prefix of `[]`. The repaired characterization (`unaryPsi_le_iff`) replaces
"proper prefix" by non-strict prefix `u <+: v`. -/
theorem ex2_5_1_literal_proper_prefix_false :
    let u : List PUnit := []
    let v : List PUnit := []
    let s₁ := unaryPsiFromSum PUnit Bool (Sum.inl (u, false))
    let s₂ := unaryPsiFromSum PUnit Bool (Sum.inl (v, true))
    (treeCutSystem ((unarySig PUnit).withVars Bool) (Sum.inr false)).partialOrder.lt s₁ s₂ ∧
      ¬ (u <+: v ∧ u ≠ v) := by
  refine ⟨⟨(unaryPsi_le_iff false _ _).mpr (Or.inr ⟨List.prefix_refl [], rfl⟩), ?_⟩,
    fun h ↦ h.2 rfl⟩
  intro hle
  rcases (unaryPsi_le_iff false _ _).mp hle with h | ⟨_, h⟩
  · cases (Prod.mk.inj h).2
  · cases h

/-- Order characterization for `F = Id` (`A = PUnit`, repaired Example 5.6(1), `main.tex:854`):
for distinct `(n, x), (m, y) ∈ ℕ × X`, `(n, x) < (m, y) ↔ n ≤ m ∧ x = p` (repairing literal
`n < m` to `n ≤ m`). -/
theorem idPhi_lt_iff {X : Type u} (p : X) (n m : ℕ) (x y : X) :
    let s₁ := unaryPsiFromSum PUnit.{u + 1} X (Sum.inl (List.replicate n PUnit.unit, x))
    let s₂ := unaryPsiFromSum PUnit.{u + 1} X (Sum.inl (List.replicate m PUnit.unit, y))
    (treeCutSystem ((unarySig PUnit.{u + 1}).withVars X) (Sum.inr p)).partialOrder.lt s₁ s₂ ↔
      (n, x) ≠ (m, y) ∧ n ≤ m ∧ x = p := by
  let u := List.replicate n PUnit.unit
  let v := List.replicate m PUnit.unit
  have hpref : u <+: v ↔ n ≤ m := by
    constructor
    · intro h
      have hl := h.length_le
      simpa only [u, v, List.length_replicate] using hl
    · intro hnm
      refine ⟨List.replicate (m - n) PUnit.unit, ?_⟩
      change List.replicate n PUnit.unit ++ List.replicate (m - n) PUnit.unit =
        List.replicate m PUnit.unit
      rw [← List.replicate_add, Nat.add_sub_of_le hnm]
  have heq_uv : (u, x) = (v, y) ↔ (n, x) = (m, y) := by
    constructor
    · intro h
      rcases Prod.mk.inj h with ⟨h1, h2⟩
      have hl := congrArg List.length h1
      simp only [u, v, List.length_replicate] at hl
      exact Prod.ext hl h2
    · intro h
      rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      rfl
  constructor
  · rintro ⟨hle, hnot⟩
    rcases (unaryPsi_le_iff p _ _).mp hle with h | ⟨hp, hx⟩
    · exfalso; apply hnot; rw [h]; exact (unaryPsi_le_iff p _ _).mpr (Or.inl rfl)
    · refine ⟨fun heq ↦ hnot ((unaryPsi_le_iff p _ _).mpr (Or.inl (heq_uv.mpr heq).symm)),
        hpref.mp hp, hx⟩
  · rintro ⟨hne, hnm, hx⟩
    subst hx
    refine ⟨(unaryPsi_le_iff x _ _).mpr (Or.inr ⟨hpref.mpr hnm, rfl⟩), ?_⟩
    intro hge
    rcases (unaryPsi_le_iff x _ _).mp hge with h | ⟨hp, hy⟩
    · exact hne (heq_uv.mp h.symm)
    · have hmn : m ≤ n := by
        have hl := hp.length_le
        simpa only [u, v, List.length_replicate] using hl
      exact hne (Prod.ext (le_antisymm hnm hmn) hy.symm)

/-- Case-1 counterexample refuting the literal strict inequality `n < m` of Example 5.6(1)
(`\label{E:P}`, `main.tex:854`): for `F = Id`, `X = Bool`, `p = false`, `(0, false) < (0, true)`
holds in `Φ X = ℕ × X`, yet `¬ (0 < 0)`. -/
theorem ex5_6_1_literal_strict_lt_false :
    let s₁ := unaryPsiFromSum PUnit Bool (Sum.inl (List.replicate 0 PUnit.unit, false))
    let s₂ := unaryPsiFromSum PUnit Bool (Sum.inl (List.replicate 0 PUnit.unit, true))
    (treeCutSystem ((unarySig PUnit).withVars Bool) (Sum.inr false)).partialOrder.lt s₁ s₂ ∧
      ¬ (0 < 0) := by
  refine ⟨(idPhi_lt_iff false 0 0 false true).mpr ⟨by decide, le_rfl, rfl⟩, Nat.lt_irrefl 0⟩

/-! ## Examples 2.2(2), 5.6(3), 5.13(4): `X^*` and deterministic automata `X^I × {0, 1}` -/

/-- Signature with one `n`-ary operation for every `n : ℕ`, giving `H_Σ X ≅ List X`
(Example 2.2(2) & Example 4.4). -/
@[expose]
def listSig : Signature.{u} where
  ops _ := PUnit.{u + 1}

/-- The list endofunctor `X ↦ List X` (`X^*`, Example 2.2(2)). -/
@[expose]
def listFunctor : Type u ⥤ Type u where
  obj X := List X
  map f := ↾List.map f
  map_id _ := by apply ConcreteCategory.ext_apply; intro l; exact List.map_id l
  map_comp f g := by
    apply ConcreteCategory.ext_apply; intro l
    change List.map (g ∘ f) l = List.map g (List.map f l)
    exact List.map_map.symm

/-- Natural isomorphism `listSig.functor ≅ listFunctor` (`H_Σ X ≅ X^*`). -/
def listSigIso : listSig.{u}.functor ≅ listFunctor.{u} :=
  NatIso.ofComponents
    (fun Y ↦
      { hom := ↾fun ⟨⟨n, _⟩, g⟩ ↦ List.ofFn (fun i : Fin n ↦ g i)
        inv := ↾fun (l : List Y) ↦ ⟨⟨l.length, PUnit.unit⟩, fun i ↦ l[i.val]'i.isLt⟩
        hom_inv_id := by
          apply ConcreteCategory.ext_apply
          intro ⟨⟨n, u⟩, g⟩
          cases u
          change (⟨⟨(List.ofFn (fun i : Fin n ↦ g i)).length, PUnit.unit⟩,
            fun i ↦ (List.ofFn (fun j : Fin n ↦ g j))[i.val]'i.isLt⟩ :
            listSig.{u}.functor.obj Y) = ⟨⟨n, PUnit.unit⟩, g⟩
          apply Sigma.ext
          · exact Sigma.ext List.length_ofFn (heq_of_eq rfl)
          · apply Function.hfunext
            · exact congrArg Fin List.length_ofFn
            · intro i j hij
              have hval : ∀ {m₁ m₂ : ℕ} (h : m₁ = m₂) (a : Fin m₁) (b : Fin m₂),
                  a ≍ b → a.val = b.val := by
                rintro m _ rfl a b hab
                exact congrArg Fin.val (eq_of_heq hab)
              have hi : i.val = j.val := hval List.length_ofFn i j hij
              have hget : (List.ofFn (fun k : Fin n ↦ g k))[i.val]'i.isLt = g j := by
                rw [List.getElem_ofFn]
                exact congrArg g (Fin.ext hi)
              exact heq_of_eq hget
        inv_hom_id := by
          apply ConcreteCategory.ext_apply
          intro (l : List Y)
          change List.ofFn (fun i : Fin l.length ↦ l[i.val]'i.isLt) = l
          exact List.ofFn_getElem })
    (fun {Y Z} f ↦ by
      apply ConcreteCategory.ext_apply
      intro ⟨⟨n, _⟩, g⟩
      change List.ofFn (fun i : Fin n ↦ f (g i)) =
        List.map f (List.ofFn (fun i : Fin n ↦ g i))
      rw [List.map_ofFn]
      rfl)

/-- Deterministic automata signature with two operations `{false, true}` of arity `|I|`
(Examples 5.6(3) & 5.13(4), `main.tex:868, 951`). -/
@[expose]
def automataSig (I : Type u) [Fintype I] : Signature.{u} where
  ops n := PLift (n = Fintype.card I) × ULift.{u} Bool

/-- Deterministic automata endofunctor `X ↦ (I → X) × Bool` (Examples 5.6(3) & 5.13(4)). -/
@[expose]
def automataFunctor (I : Type u) : Type u ⥤ Type u where
  obj X := (I → X) × Bool
  map f := ↾fun ⟨g, b⟩ ↦ (fun i ↦ f (g i), b)
  map_id _ := by apply ConcreteCategory.ext_apply; intro ⟨_, _⟩; rfl
  map_comp _ _ := by apply ConcreteCategory.ext_apply; intro ⟨_, _⟩; rfl

/-- Natural isomorphism `(automataSig I).functor ≅ automataFunctor I` for finite `I`. -/
noncomputable def automataSigIso (I : Type u) [Fintype I] :
    (automataSig I).functor ≅ automataFunctor I :=
  let e : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
  NatIso.ofComponents
    (fun Y ↦
      { hom := ↾fun ⟨⟨n, ⟨⟨hn⟩, ⟨b⟩⟩⟩, g⟩ ↦
          (fun i ↦ g (cast (congrArg Fin hn.symm) (e i)), b)
        inv := ↾fun ⟨h, b⟩ ↦
          ⟨⟨Fintype.card I, ⟨⟨rfl⟩, ⟨b⟩⟩⟩, fun j ↦ h (e.symm j)⟩
        hom_inv_id := by
          apply ConcreteCategory.ext_apply
          intro ⟨⟨n, ⟨⟨hn⟩, ⟨b⟩⟩⟩, g⟩
          subst hn
          change (⟨⟨Fintype.card I, ⟨⟨rfl⟩, ⟨b⟩⟩⟩,
            fun j : Fin (Fintype.card I) ↦ g (e (e.symm j))⟩ :
            (automataSig I).functor.obj Y) = _
          congr 1; funext j; exact congrArg g (e.apply_symm_apply j)
        inv_hom_id := by
          apply ConcreteCategory.ext_apply
          intro ⟨h, b⟩
          change (fun i ↦ h (e.symm (e i)), b) = (h, b)
          congr 1; funext i; rw [e.symm_apply_apply] })
    (fun {Y Z} f ↦ by
      apply ConcreteCategory.ext_apply
      intro ⟨⟨n, ⟨⟨hn⟩, ⟨b⟩⟩⟩, g⟩
      subst hn
      rfl)

/-! ## Examples 5.6(4) & 5.13(3): Bounded powerset functor `P_k` -/

/-- Bounded powerset functor `P_k X = { S : Finset X // S.card ≤ k }`
(Examples 5.6(4) & 5.13(3), `main.tex:871, 946`). -/
@[expose]
noncomputable def boundedPowerset (k : ℕ) : Type u ⥤ Type u where
  obj X := { S : Finset X // S.card ≤ k }
  map f := by
    classical
    exact ↾fun ⟨S, hS⟩ ↦ ⟨S.image f, Finset.card_image_le.trans hS⟩
  map_id _ := by
    classical
    apply ConcreteCategory.ext_apply
    intro ⟨S, _⟩
    apply Subtype.ext
    change S.image id = S
    exact Finset.image_id
  map_comp f g := by
    classical
    apply ConcreteCategory.ext_apply
    intro ⟨S, _⟩
    apply Subtype.ext
    change S.image (g ∘ f) = (S.image f).image g
    exact Finset.image_image.symm

/-- Signature with one `n`-ary operation for each `n ≤ k` (Example 5.6(4), `main.tex:873`). -/
@[expose]
def boundedPowersetSig (k : ℕ) : Signature.{u} where
  ops n := ULift.{u} (PLift (n ≤ k))

/-- Explicit presentation of `P_k` by `boundedPowersetSig k` (Example 5.6(4), `main.tex:873`). -/
noncomputable def boundedPowersetPresentation (k : ℕ) :
    Presentation (boundedPowerset.{u} k) where
  sig := boundedPowersetSig k
  eps :=
    { app := fun Y ↦ by
        classical
        exact ↾fun ⟨⟨n, ⟨⟨hn⟩⟩⟩, g⟩ ↦
          ⟨Finset.univ.image (fun i : Fin n ↦ g i),
            Finset.card_image_le.trans (by simpa only [Finset.card_fin] using hn)⟩
      naturality := fun {Y Z} f ↦ by
        classical
        apply ConcreteCategory.ext_apply
        intro ⟨⟨n, ⟨⟨hn⟩⟩⟩, g⟩
        apply Subtype.ext
        change Finset.univ.image (fun i : Fin n ↦ f (g i)) =
          (Finset.univ.image (fun i : Fin n ↦ g i)).image f
        rw [Finset.image_image]
        rfl }
  surj Y := fun ⟨S, hS⟩ ↦ by
    classical
    let e : Fin S.card ≃ ↥S := S.equivFin.symm
    refine ⟨⟨⟨S.card, ⟨⟨hS⟩⟩⟩, fun i ↦ (e i).1⟩, Subtype.ext ?_⟩
    apply Finset.ext
    intro x
    change x ∈ Finset.univ.image (fun i : Fin S.card ↦ (e i).1) ↔ x ∈ S
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩; exact (e i).2
    · intro hx; exact ⟨e.symm ⟨x, hx⟩, congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)⟩

/-- `P_k` is finitary (preserves filtered colimits). -/
instance boundedPowerset_preservesFilteredColimits (k : ℕ) :
    PreservesFilteredColimits (boundedPowerset.{u} k) :=
  preservesFilteredColimits_of_presentation (boundedPowersetPresentation k)

private lemma nat_monotone_bdd_stabilizes :
    ∀ (k : ℕ) (f : ℕ → ℕ), (∀ {m n}, m ≤ n → f m ≤ f n) → (∀ n, f n ≤ k) →
      ∃ N : ℕ, ∀ n ≥ N, f n = f N
  | 0, f, _, hbdd => ⟨0, fun n _ ↦ by have h1 := hbdd n; have h2 := hbdd 0; omega⟩
  | k + 1, f, hmono, hbdd => by
    by_cases hreach : ∃ N, f N = k + 1
    · obtain ⟨N, hN⟩ := hreach
      refine ⟨N, fun n hn ↦ ?_⟩
      have h1 := hmono hn
      have h2 := hbdd n
      omega
    · refine nat_monotone_bdd_stabilizes k f hmono (fun n ↦ ?_)
      have h1 := hbdd n
      have h2 : f n ≠ k + 1 := fun h ↦ hreach ⟨n, h⟩
      omega

/-- Example 5.13(3) (`main.tex:946`): the bounded powerset functor `P_k` preserves `ℕᵒᵖ`-limits
(hence is bicontinuous). -/
instance boundedPowerset_preservesOmegaOpLimits (k : ℕ) :
    PreservesLimitsOfShape ℕᵒᵖ (boundedPowerset.{u} k) where
  preservesLimit {D} :=
    ⟨fun {c} hc ↦ by
      classical
      rw [Types.isLimit_iff]
      intro s hs
      have hmono : ∀ {m n : ℕ}, m ≤ n →
          (s (Opposite.op m)).1.card ≤ (s (Opposite.op n)).1.card := by
        intro m n hmn
        have hfn := congrArg Subtype.val (hs (homOfLE hmn).op)
        change (s (Opposite.op n)).1.image (D.map (homOfLE hmn).op) = (s (Opposite.op m)).1 at hfn
        rw [← hfn]
        exact Finset.card_image_le
      have hstab : ∃ N : ℕ, ∀ n ≥ N,
          (s (Opposite.op n)).1.card = (s (Opposite.op N)).1.card :=
        nat_monotone_bdd_stabilizes k (fun n ↦ (s (Opposite.op n)).1.card)
          (fun h ↦ hmono h) (fun n ↦ (s (Opposite.op n)).2)
      obtain ⟨N, hN⟩ := hstab
      have hbij : ∀ {m n : ℕ} (hNm : N ≤ m) (hmn : m ≤ n),
          Set.InjOn (D.map (homOfLE hmn).op) (s (Opposite.op n)).1 := by
        intro m n hNm hmn
        have himg : (s (Opposite.op n)).1.image (D.map (homOfLE hmn).op) =
            (s (Opposite.op m)).1 :=
          congrArg Subtype.val (hs (homOfLE hmn).op)
        have hcard : ((s (Opposite.op n)).1.image (D.map (homOfLE hmn).op)).card =
            (s (Opposite.op n)).1.card := by
          rw [himg, hN m hNm, hN n (hNm.trans hmn)]
        exact Finset.injOn_of_card_image_eq hcard
      have hlift : ∀ (a : (s (Opposite.op N)).1) (n : ℕ) (hNn : N ≤ n),
          ∃! b ∈ (s (Opposite.op n)).1, D.map (homOfLE hNn).op b = a.1 := by
        intro a n hNn
        have himg : (s (Opposite.op n)).1.image (D.map (homOfLE hNn).op) =
            (s (Opposite.op N)).1 :=
          congrArg Subtype.val (hs (homOfLE hNn).op)
        have ha : a.1 ∈ (s (Opposite.op n)).1.image (D.map (homOfLE hNn).op) := himg.symm ▸ a.2
        obtain ⟨b, hb, hba⟩ := Finset.mem_image.mp ha
        exact ⟨b, ⟨hb, hba⟩, fun b' ⟨hb', hb'a⟩ ↦
          hbij le_rfl hNn hb' hb (hb'a.trans hba.symm)⟩
      let pt : (s (Opposite.op N)).1 → c.pt := fun a ↦
        (Types.isLimitEquivSections hc).symm
          ⟨fun m ↦
            if hNm : N ≤ m.unop then (hlift a m.unop hNm).choose
            else D.map (homOfLE (le_of_not_ge hNm)).op a.1,
           fun {m₁ m₂} g ↦ by
            have hle : m₂.unop ≤ m₁.unop := leOfHom g.unop
            by_cases h1 : N ≤ m₁.unop
            · by_cases h2 : N ≤ m₂.unop
              · simp only [dite_eq_left h1, dite_eq_left h2]
                have hb1 := (hlift a m₁.unop h1).choose_spec.1
                have hmem2 : D.map g (hlift a m₁.unop h1).choose ∈ (s m₂).1 := by
                  have himg : (s m₁).1.image (D.map g) = (s m₂).1 := congrArg Subtype.val (hs g)
                  rw [← himg]
                  exact Finset.mem_image_of_mem _ hb1.1
                have hmapN : D.map (homOfLE h2).op (D.map g (hlift a m₁.unop h1).choose) = a.1 := by
                  have hcomp : g ≫ (homOfLE h2).op = (homOfLE h1).op := rfl
                  have hfc := type_congr_hom_ex (D.map_comp g (homOfLE h2).op)
                    (hlift a m₁.unop h1).choose
                  rw [hcomp] at hfc
                  exact hfc.symm.trans hb1.2
                exact (hlift a m₂.unop h2).choose_spec.2 _ ⟨hmem2, hmapN⟩
              · simp only [dite_eq_left h1, dite_eq_right h2]
                have h2' : m₂.unop ≤ N := le_of_not_ge h2
                have hb1 := (hlift a m₁.unop h1).choose_spec.1
                have hcomp : (homOfLE h1).op ≫ (homOfLE h2').op = g := rfl
                have hfc := type_congr_hom_ex (D.map_comp (homOfLE h1).op (homOfLE h2').op)
                  (hlift a m₁.unop h1).choose
                rw [hcomp] at hfc
                exact hfc.trans (congrArg (D.map (homOfLE h2').op) hb1.2)
            · have h2 : ¬ N ≤ m₂.unop := fun h ↦ h1 (h.trans hle)
              simp only [dite_eq_right h1, dite_eq_right h2]
              have h1' : m₁.unop ≤ N := le_of_not_ge h1
              have h2' : m₂.unop ≤ N := le_of_not_ge h2
              have hcomp : (homOfLE h1').op ≫ g = (homOfLE h2').op := rfl
              have hfc := type_congr_hom_ex (D.map_comp (homOfLE h1').op g) a.1
              rw [hcomp] at hfc
              exact hfc.symm⟩
      have hpt_proj : ∀ (a : (s (Opposite.op N)).1) (m : ℕᵒᵖ),
          c.π.app m (pt a) =
            if hNm : N ≤ m.unop then (hlift a m.unop hNm).choose
            else D.map (homOfLE (le_of_not_ge hNm)).op a.1 := fun a m ↦
        Types.isLimitEquivSections_symm_apply hc _ m
      let T : Finset c.pt := Finset.univ.image pt
      have hT_card : T.card ≤ k :=
        Finset.card_image_le.trans (by simpa only [Finset.card_univ, Fintype.card_coe] using
          (s (Opposite.op N)).2)
      refine ⟨⟨T, hT_card⟩, fun m ↦ Subtype.ext ?_, fun ⟨T', hT'⟩ hT'eq ↦ Subtype.ext ?_⟩
      · change T.image (c.π.app m) = (s m).1
        ext b
        simp only [T, Finset.image_image, Finset.mem_image, Finset.mem_univ, true_and]
        by_cases hNm : N ≤ m.unop
        · constructor
          · rintro ⟨a, rfl⟩
            change c.π.app m (pt a) ∈ (s m).1
            rw [hpt_proj a m, dite_eq_left hNm]
            exact (hlift a m.unop hNm).choose_spec.1.1
          · intro hb
            have himg : (s m).1.image (D.map (homOfLE hNm).op) = (s (Opposite.op N)).1 :=
              congrArg Subtype.val (hs (homOfLE hNm).op)
            let a : (s (Opposite.op N)).1 :=
              ⟨D.map (homOfLE hNm).op b, himg ▸ Finset.mem_image_of_mem _ hb⟩
            refine ⟨a, ?_⟩
            change c.π.app m (pt a) = b
            rw [hpt_proj a m, dite_eq_left hNm]
            exact ((hlift a m.unop hNm).choose_spec.2 b ⟨hb, rfl⟩).symm
        · have hmN : m.unop ≤ N := le_of_not_ge hNm
          have himg : (s (Opposite.op N)).1.image (D.map (homOfLE hmN).op) = (s m).1 :=
            congrArg Subtype.val (hs (homOfLE hmN).op)
          constructor
          · rintro ⟨a, rfl⟩
            change c.π.app m (pt a) ∈ (s m).1
            rw [hpt_proj a m, dite_eq_right hNm, ← himg]
            exact Finset.mem_image_of_mem _ a.2
          · intro hb
            rw [← himg] at hb
            obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
            refine ⟨⟨a, ha⟩, ?_⟩
            change c.π.app m (pt ⟨a, ha⟩) = D.map (homOfLE hmN).op a
            rw [hpt_proj ⟨a, ha⟩ m, dite_eq_right hNm]
      · change T' = T
        have hproj' : ∀ m : ℕᵒᵖ, T'.image (c.π.app m) = (s m).1 :=
          fun m ↦ congrArg Subtype.val (hT'eq m)
        ext x
        simp only [T, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · intro hx
          have hxN : c.π.app (Opposite.op N) x ∈ (s (Opposite.op N)).1 :=
            hproj' (Opposite.op N) ▸ Finset.mem_image_of_mem _ hx
          let a : (s (Opposite.op N)).1 := ⟨c.π.app (Opposite.op N) x, hxN⟩
          refine ⟨a, ?_⟩
          apply (Types.isLimitEquivSections hc).injective
          apply Subtype.ext
          funext m
          rw [Types.isLimitEquivSections_apply, Types.isLimitEquivSections_apply, hpt_proj a m]
          by_cases hNm : N ≤ m.unop
          · rw [dite_eq_left hNm]
            have hxm : c.π.app m x ∈ (s m).1 := hproj' m ▸ Finset.mem_image_of_mem _ hx
            have hw := type_congr_hom_ex (c.w (homOfLE hNm).op) x
            exact ((hlift a m.unop hNm).choose_spec.2 (c.π.app m x) ⟨hxm, hw⟩).symm
          · rw [dite_eq_right hNm]
            exact type_congr_hom_ex (c.w (homOfLE (le_of_not_ge hNm)).op) x
        · rintro ⟨a, rfl⟩
          have haN : a.1 ∈ T'.image (c.π.app (Opposite.op N)) := (hproj' (Opposite.op N)).symm ▸ a.2
          obtain ⟨y, hy, hyN⟩ := Finset.mem_image.mp haN
          have hy_eq : pt a = y := by
            apply (Types.isLimitEquivSections hc).injective
            apply Subtype.ext
            funext m
            rw [Types.isLimitEquivSections_apply, Types.isLimitEquivSections_apply, hpt_proj a m]
            by_cases hNm : N ≤ m.unop
            · rw [dite_eq_left hNm]
              have hym : c.π.app m y ∈ (s m).1 := hproj' m ▸ Finset.mem_image_of_mem _ hy
              have hw := type_congr_hom_ex (c.w (homOfLE hNm).op) y
              exact ((hlift a m.unop hNm).choose_spec.2 (c.π.app m y) ⟨hym, hw.trans hyN⟩).symm
            · rw [dite_eq_right hNm, ← hyN]
              exact type_congr_hom_ex (c.w (homOfLE (le_of_not_ge hNm)).op) y
          rwa [hy_eq]⟩

/-! ## Example 5.13(5): Aczel–Mendler functor `(-)_2^3` -/

/-- Aczel–Mendler functor `X_2^3 = { (x₁, x₂, x₃) ∈ X³ | x₁ = x₂ ∨ x₂ = x₃ ∨ x₁ = x₃ }`
(Example 5.13(5), `main.tex:954–968`). -/
@[expose]
def aczelMendler : Type u ⥤ Type u where
  obj X := { t : X × X × X // t.1 = t.2.1 ∨ t.2.1 = t.2.2 ∨ t.1 = t.2.2 }
  map f := ↾fun ⟨⟨x, y, z⟩, h⟩ ↦
    ⟨⟨f x, f y, f z⟩, by
      dsimp only at h
      rcases h with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)⟩
  map_id _ := by apply ConcreteCategory.ext_apply; intro ⟨⟨_, _, _⟩, _⟩; rfl
  map_comp _ _ := by apply ConcreteCategory.ext_apply; intro ⟨⟨_, _, _⟩, _⟩; rfl

/-- Signature with three binary operations `{σ₁, σ₂, σ₃}` (`Fin 3`) for `(-)_2^3`
(Example 5.13(5), `main.tex:958–962`). -/
@[expose]
def aczelMendlerSig : Signature.{u} where
  ops
    | 2 => ULift.{u} (Fin 3)
    | 0 => PEmpty
    | 1 => PEmpty
    | _ + 3 => PEmpty

/-- Explicit presentation of `(-)_2^3` by three binary operations `σ₁(x,y) = (x,x,y)`,
`σ₂(x,y) = (x,y,y)`, `σ₃(x,y) = (x,y,x)` (Example 5.13(5), `main.tex:958–962`). -/
@[expose]
def aczelMendlerPresentation : Presentation aczelMendler.{u} where
  sig := aczelMendlerSig
  eps :=
    { app := fun Y ↦ ↾fun ⟨⟨n, σ⟩, g⟩ ↦
        match n, σ, g with
        | 0, σ, _ => PEmpty.elim σ
        | 1, σ, _ => PEmpty.elim σ
        | 2, ULift.up ⟨0, _⟩, g =>
            Subtype.mk (g ⟨0, Nat.zero_lt_two⟩, g ⟨0, Nat.zero_lt_two⟩, g ⟨1, Nat.one_lt_two⟩)
              (Or.inl rfl)
        | 2, ULift.up ⟨1, _⟩, g =>
            Subtype.mk (g ⟨0, Nat.zero_lt_two⟩, g ⟨1, Nat.one_lt_two⟩, g ⟨1, Nat.one_lt_two⟩)
              (Or.inr (Or.inl rfl))
        | 2, ULift.up ⟨2, _⟩, g =>
            Subtype.mk (g ⟨0, Nat.zero_lt_two⟩, g ⟨1, Nat.one_lt_two⟩, g ⟨0, Nat.zero_lt_two⟩)
              (Or.inr (Or.inr rfl))
        | _ + 3, σ, _ => PEmpty.elim σ
      naturality := fun {Y Z} f ↦ by
        apply ConcreteCategory.ext_apply
        intro ⟨⟨n, σ⟩, g⟩
        cases n with
        | zero => exact PEmpty.elim σ
        | succ n =>
          cases n with
          | zero => exact PEmpty.elim σ
          | succ n =>
            cases n with
            | zero =>
              rcases σ with ⟨⟨k, hk⟩⟩
              match k with
              | 0 => rfl
              | 1 => rfl
              | 2 => rfl
            | succ _ => exact PEmpty.elim σ }
  surj Y y := by
    rcases y with ⟨⟨x, y, z⟩, h⟩
    dsimp only at h
    rcases h with rfl | rfl | rfl
    · exact ⟨⟨⟨2, ULift.up ⟨0, by decide⟩⟩, fun i ↦ if i.val = 0 then x else z⟩, rfl⟩
    · exact ⟨⟨⟨2, ULift.up ⟨1, by decide⟩⟩, fun i ↦ if i.val = 0 then x else y⟩, rfl⟩
    · exact ⟨⟨⟨2, ULift.up ⟨2, by decide⟩⟩, fun i ↦ if i.val = 0 then x else y⟩, rfl⟩

/-- Example 5.13(5) (`main.tex:960`): the presentation satisfies the `ε`-equations
`σ₁(x, x) = σ₂(x, x) = σ₃(x, x)`. -/
theorem aczelMendler_eps_equations (Y : Type u) (x : Y) :
    aczelMendlerPresentation.eps.app Y
        ⟨⟨2, ULift.up ⟨0, by decide⟩⟩, fun _ ↦ x⟩ =
      aczelMendlerPresentation.eps.app Y
        ⟨⟨2, ULift.up ⟨1, by decide⟩⟩, fun _ ↦ x⟩ ∧
    aczelMendlerPresentation.eps.app Y
        ⟨⟨2, ULift.up ⟨1, by decide⟩⟩, fun _ ↦ x⟩ =
      aczelMendlerPresentation.eps.app Y
        ⟨⟨2, ULift.up ⟨2, by decide⟩⟩, fun _ ↦ x⟩ :=
  ⟨rfl, rfl⟩

/-- `(-)_2^3` is finitary (preserves filtered colimits). -/
instance aczelMendler_preservesFilteredColimits :
    PreservesFilteredColimits aczelMendler.{u} :=
  preservesFilteredColimits_of_presentation aczelMendlerPresentation

/-- Example 5.13(5) (`main.tex:958`): `(-)_2^3` preserves `ℕᵒᵖ`-limits (hence is bicontinuous). -/
instance aczelMendler_preservesOmegaOpLimits :
    PreservesLimitsOfShape ℕᵒᵖ aczelMendler.{u} where
  preservesLimit {D} :=
    ⟨fun {c} hc ↦ by
      rw [Types.isLimit_iff]
      intro s hs
      let s' : (n : ℕᵒᵖ) → { t : D.obj n × D.obj n × D.obj n //
          t.1 = t.2.1 ∨ t.2.1 = t.2.2 ∨ t.1 = t.2.2 } := s
      let sec₁ : D.sections :=
        ⟨fun n ↦ (s' n).1.1, fun {n m} f ↦ congrArg (fun z ↦ (Subtype.val z).1) (hs f)⟩
      let sec₂ : D.sections :=
        ⟨fun n ↦ (s' n).1.2.1, fun {n m} f ↦ congrArg (fun z ↦ (Subtype.val z).2.1) (hs f)⟩
      let sec₃ : D.sections :=
        ⟨fun n ↦ (s' n).1.2.2, fun {n m} f ↦ congrArg (fun z ↦ (Subtype.val z).2.2) (hs f)⟩
      let x₁ : c.pt := (Types.isLimitEquivSections hc).symm sec₁
      let x₂ : c.pt := (Types.isLimitEquivSections hc).symm sec₂
      let x₃ : c.pt := (Types.isLimitEquivSections hc).symm sec₃
      have hx₁ : ∀ n, c.π.app n x₁ = (s' n).1.1 :=
        Types.isLimitEquivSections_symm_apply hc sec₁
      have hx₂ : ∀ n, c.π.app n x₂ = (s' n).1.2.1 :=
        Types.isLimitEquivSections_symm_apply hc sec₂
      have hx₃ : ∀ n, c.π.app n x₃ = (s' n).1.2.2 :=
        Types.isLimitEquivSections_symm_apply hc sec₃
      have hrel : x₁ = x₂ ∨ x₂ = x₃ ∨ x₁ = x₃ := by
        by_contra hnone
        push Not at hnone
        rcases hnone with ⟨h12, h23, h13⟩
        have hevent : ∀ (p q : (n : ℕᵒᵖ) → D.obj n) (u v : c.pt),
            (∀ n, c.π.app n u = p n) → (∀ n, c.π.app n v = q n) →
            (∀ m n (hmn : m ≤ n), p (Opposite.op n) = q (Opposite.op n) →
              p (Opposite.op m) = q (Opposite.op m)) →
            u ≠ v → ∃ N, ∀ n ≥ N, p (Opposite.op n) ≠ q (Opposite.op n) := by
          intro p q u v hu hv hdown huv
          by_contra h; push Not at h
          apply huv
          apply (Types.isLimitEquivSections hc).injective
          apply Subtype.ext; funext m
          rw [Types.isLimitEquivSections_apply, Types.isLimitEquivSections_apply, hu, hv]
          obtain ⟨n, hmn, hn⟩ := h m.unop
          exact hdown m.unop n hmn hn
        have hd : ∀ (proj : ∀ Y, Y × Y × Y → Y),
            (∀ {Y Z} (f : Y → Z) t, proj Z (f t.1, f t.2.1, f t.2.2) = f (proj Y t)) →
            ∀ (proj' : ∀ Y, Y × Y × Y → Y),
            (∀ {Y Z} (f : Y → Z) t, proj' Z (f t.1, f t.2.1, f t.2.2) = f (proj' Y t)) →
            ∀ m n (hmn : m ≤ n),
              proj _ (s' (Opposite.op n)).1 = proj' _ (s' (Opposite.op n)).1 →
              proj _ (s' (Opposite.op m)).1 = proj' _ (s' (Opposite.op m)).1 := by
          intro p hp q hq m n hmn hn
          have hf := hs (homOfLE hmn).op
          have h1 := congrArg (fun z ↦ p _ (Subtype.val z)) hf
          have h2 := congrArg (fun z ↦ q _ (Subtype.val z)) hf
          exact h1.symm.trans ((hp _ _).trans ((congrArg (D.map (homOfLE hmn).op) hn).trans
            ((hq _ _).symm.trans h2)))
        obtain ⟨N₁, hN₁⟩ := hevent (fun n ↦ (s' n).1.1) (fun n ↦ (s' n).1.2.1) x₁ x₂ hx₁ hx₂
          (hd (fun _ t ↦ t.1) (fun _ _ ↦ rfl) (fun _ t ↦ t.2.1) (fun _ _ ↦ rfl)) h12
        obtain ⟨N₂, hN₂⟩ := hevent (fun n ↦ (s' n).1.2.1) (fun n ↦ (s' n).1.2.2) x₂ x₃ hx₂ hx₃
          (hd (fun _ t ↦ t.2.1) (fun _ _ ↦ rfl) (fun _ t ↦ t.2.2) (fun _ _ ↦ rfl)) h23
        obtain ⟨N₃, hN₃⟩ := hevent (fun n ↦ (s' n).1.1) (fun n ↦ (s' n).1.2.2) x₁ x₃ hx₁ hx₃
          (hd (fun _ t ↦ t.1) (fun _ _ ↦ rfl) (fun _ t ↦ t.2.2) (fun _ _ ↦ rfl)) h13
        let N := max N₁ (max N₂ N₃)
        rcases (s' (Opposite.op N)).2 with h | h | h
        · exact hN₁ N (le_max_left _ _) h
        · exact hN₂ N ((le_max_left _ _).trans (le_max_right _ _)) h
        · exact hN₃ N ((le_max_right _ _).trans (le_max_right _ _)) h
      refine ⟨Subtype.mk (x₁, x₂, x₃) hrel, fun n ↦ Subtype.ext ?_,
        fun y hy ↦ Subtype.ext ?_⟩
      · exact Prod.ext (hx₁ n) (Prod.ext (hx₂ n) (hx₃ n))
      · rcases y with ⟨⟨y₁, y₂, y₃⟩, _⟩
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · apply (Types.isLimitEquivSections hc).injective
          apply Subtype.ext; funext n
          rw [Types.isLimitEquivSections_apply, Types.isLimitEquivSections_apply, hx₁]
          exact congrArg (fun z ↦ (Subtype.val z).1) (hy n)
        · apply (Types.isLimitEquivSections hc).injective
          apply Subtype.ext; funext n
          rw [Types.isLimitEquivSections_apply, Types.isLimitEquivSections_apply, hx₂]
          exact congrArg (fun z ↦ (Subtype.val z).2.1) (hy n)
        · apply (Types.isLimitEquivSections hc).injective
          apply Subtype.ext; funext n
          rw [Types.isLimitEquivSections_apply, Types.isLimitEquivSections_apply, hx₃]
          exact congrArg (fun z ↦ (Subtype.val z).2.2) (hy n)⟩

/-! ## Examples 3.3(2), 3.9, 4.4, 4.9, 5.15: Finite powerset functor `P_f` -/

/-- The finite powerset functor `P_f : Type u ⥤ Type u` (`X ↦ Finset X`,
Examples 3.3(2), 3.9, 4.4, 4.9, 5.15). -/
@[expose]
noncomputable def finPowerset : Type u ⥤ Type u where
  obj X := Finset X
  map f := by
    classical
    exact ↾Finset.image f
  map_id _ := by
    classical
    apply ConcreteCategory.ext_apply; intro S; change S.image id = S; exact Finset.image_id
  map_comp f g := by
    classical
    apply ConcreteCategory.ext_apply; intro S
    change S.image (g ∘ f) = (S.image f).image g
    exact Finset.image_image.symm

/-- Example 4.4 (`\label{E:pres}`, `main.tex:517–522`): explicit presentation of `P_f` by
`listSig` (`H_Σ X ≅ X^*`, `(x₁, …, xₙ) ↦ {x₁, …, xₙ}`). -/
noncomputable def finPowersetPresentation : Presentation finPowerset.{u} where
  sig := listSig
  eps :=
    { app := fun _ ↦ by
        classical
        exact ↾fun ⟨⟨n, _⟩, g⟩ ↦ Finset.univ.image (fun i : Fin n ↦ g i)
      naturality := fun {_ _} f ↦ by
        classical
        apply ConcreteCategory.ext_apply
        intro ⟨⟨n, _⟩, g⟩
        change Finset.univ.image (fun i : Fin n ↦ f (g i)) =
          (Finset.univ.image (fun i : Fin n ↦ g i)).image f
        rw [Finset.image_image]; rfl }
  surj Y (S : Finset Y) := by
    classical
    let e : Fin S.card ≃ ↥S := S.equivFin.symm
    refine ⟨⟨⟨S.card, PUnit.unit⟩, fun i ↦ (e i).1⟩, ?_⟩
    apply Finset.ext
    intro x
    change x ∈ Finset.univ.image (fun i : Fin S.card ↦ (e i).1) ↔ x ∈ S
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩; exact (e i).2
    · intro hx; exact ⟨e.symm ⟨x, hx⟩, congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)⟩

/-- `P_f` is finitary (preserves filtered colimits). -/
instance finPowerset_preservesFilteredColimits :
    PreservesFilteredColimits finPowerset.{u} :=
  preservesFilteredColimits_of_presentation finPowersetPresentation

private noncomputable def pfProjChain : ∀ (n : ℕ), ℕ → iterObj finPowerset.{u} n PUnit
  | 0, _ => PUnit.unit
  | _ + 1, 0 => (∅ : Finset _)
  | n + 1, k + 1 => ({pfProjChain n k} : Finset _)

private lemma pfProjChain_ge : ∀ (n k : ℕ), n ≤ k → pfProjChain.{u} n k = pfProjChain.{u} n n
  | 0, _, _ => rfl
  | n + 1, k + 1, h => by
    change ({pfProjChain.{u} n k} : Finset _) = ({pfProjChain.{u} n n} : Finset _)
    rw [pfProjChain_ge n k (Nat.le_of_succ_le_succ h)]

private lemma pfProjChain_inj :
    ∀ (n i j : ℕ), i ≤ n → j ≤ n → pfProjChain.{u} n i = pfProjChain.{u} n j → i = j
  | 0, _, _, hi, hj, _ => by omega
  | n + 1, 0, 0, _, _, _ => rfl
  | n + 1, 0, j + 1, _, _, h => by
    change (∅ : Finset _) = ({pfProjChain.{u} n j} : Finset _) at h
    exact absurd h (Finset.singleton_ne_empty _).symm
  | n + 1, i + 1, 0, _, _, h => by
    change ({pfProjChain.{u} n i} : Finset _) = (∅ : Finset _) at h
    exact absurd h (Finset.singleton_ne_empty _)
  | n + 1, i + 1, j + 1, hi, hj, h => by
    change ({pfProjChain.{u} n i} : Finset _) = ({pfProjChain.{u} n j} : Finset _) at h
    have h' : pfProjChain.{u} n i = pfProjChain.{u} n j := Finset.singleton_injective h
    exact congrArg Nat.succ (pfProjChain_inj n i j (Nat.le_of_succ_le_succ hi)
      (Nat.le_of_succ_le_succ hj) h')

private lemma pfProjChain_compat :
    ∀ (n k : ℕ),
      iterCoStep finPowerset.{u} (toUnit (finPowerset.{u}.obj PUnit)) n
          (pfProjChain.{u} (n + 1) k) =
        pfProjChain.{u} n k
  | 0, _ => rfl
  | n + 1, 0 => by
    classical
    change (∅ : Finset _).image _ = (∅ : Finset _)
    exact Finset.image_empty _
  | n + 1, k + 1 => by
    classical
    change ({pfProjChain.{u} (n + 1) k} : Finset _).image
        (iterCoStep finPowerset.{u} (toUnit (finPowerset.{u}.obj PUnit)) n) =
      ({pfProjChain.{u} n k} : Finset _)
    rw [Finset.image_singleton, pfProjChain_compat n k]

private noncomputable def pfInfLevel : ∀ n : ℕ, iterObj finPowerset.{u} n PUnit
  | 0 => PUnit.unit
  | n + 1 => by
      classical
      exact Finset.univ.image (fun j : Fin (n + 1) ↦ pfProjChain.{u} n j.val)

private lemma pfInfLevel_card (n : ℕ) : (pfInfLevel.{u} (n + 1)).card = n + 1 := by
  classical
  change (Finset.univ.image (fun j : Fin (n + 1) ↦ pfProjChain.{u} n j.val)).card = n + 1
  rw [Finset.card_image_of_injective _ (fun a b hab ↦
    Fin.ext (pfProjChain_inj n a.val b.val (Nat.le_of_lt_succ a.isLt)
      (Nat.le_of_lt_succ b.isLt) hab))]
  exact Finset.card_fin (n + 1)

private lemma pfInfLevel_compat (n : ℕ) :
    iterCoStep finPowerset.{u} (toUnit (finPowerset.{u}.obj PUnit)) n (pfInfLevel.{u} (n + 1)) =
      pfInfLevel.{u} n := by
  classical
  cases n with
  | zero => rfl
  | succ n =>
    change (Finset.univ.image (fun j : Fin (n + 2) ↦ pfProjChain.{u} (n + 1) j.val)).image
        (iterCoStep finPowerset.{u} (toUnit (finPowerset.{u}.obj PUnit)) n) =
      Finset.univ.image (fun j : Fin (n + 1) ↦ pfProjChain.{u} n j.val)
    rw [Finset.image_image]
    ext y
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply, pfProjChain_compat]
    constructor
    · rintro ⟨j, rfl⟩
      by_cases hj : j.val ≤ n
      · exact ⟨⟨j.val, Nat.lt_succ_of_le hj⟩, rfl⟩
      · refine ⟨⟨n, Nat.lt_succ_self n⟩, ?_⟩
        exact (pfProjChain_ge n j.val (le_of_not_ge hj)).symm
    · rintro ⟨j, rfl⟩
      exact ⟨⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, rfl⟩

/-- The infinitely branching element `s_∞ ∈ P_f^ω 1` whose `n+1`-th projection is the
`(n+1)`-element set of linear chain trees of heights `0, …, n`. -/
noncomputable def finPowersetInfElement : terminalOmegaLimit finPowerset.{u} :=
  (Types.limitEquivSections (terminalOmegaChain finPowerset.{u})).symm
    ⟨fun k ↦ pfInfLevel.{u} k.unop, fun {n m} g ↦ by
      have hle : m.unop ≤ n.unop := leOfHom g.unop
      change termChainMap finPowerset.{u} hle (pfInfLevel.{u} n.unop) = pfInfLevel.{u} m.unop
      cases n with | op a =>
      cases m with | op b =>
      induction a with
      | zero =>
        obtain rfl : b = 0 := Nat.le_zero.mp hle
        rw [termChainMap_refl]; rfl
      | succ a ih =>
        rcases Nat.eq_or_lt_of_le hle with rfl | hlt
        · rw [termChainMap_refl]; rfl
        · have hba : b ≤ a := Nat.le_of_lt_succ hlt
          rw [termChainMap_step finPowerset.{u} hba]
          change termChainMap finPowerset.{u} hba
            (iterCoStep finPowerset.{u} (toUnit (finPowerset.{u}.obj PUnit)) a
              (pfInfLevel.{u} (a + 1))) = pfInfLevel.{u} b
          rw [pfInfLevel_compat]
          exact ih (homOfLE hba).op hba⟩

private lemma termProj_finPowersetInfElement (n : ℕ) :
    termProj finPowerset.{u} n finPowersetInfElement = pfInfLevel.{u} n :=
  Types.isLimitEquivSections_symm_apply (limit.isLimit _) _ (Opposite.op n)

/-- `s_∞ ∈ P_f^ω 1` is not in the image of `stepOmega finPowerset : P_f(P_f^ω 1) ⟶ P_f^ω 1`. -/
theorem finPowerset_stepOmega_not_surjective :
    finPowersetInfElement.{u} ∉ Set.range (stepOmega finPowerset.{u}) := by
  classical
  rintro ⟨T, hT⟩
  let n := T.card
  have h1 := type_congr_hom_ex (stepOmega_comp_termProj_succ finPowerset.{u} n) T
  have h2 : termProj finPowerset.{u} (n + 1) (stepOmega finPowerset.{u} T) =
      T.image (termProj finPowerset.{u} n) := h1
  rw [hT, termProj_finPowersetInfElement (n + 1)] at h2
  let A : Finset (iterObj finPowerset.{u} n PUnit) := pfInfLevel.{u} (n + 1)
  have hcard : A.card ≤ T.card := by
    change (pfInfLevel.{u} (n + 1)).card ≤ T.card
    rw [h2]; exact Finset.card_image_le
  have hAcard : A.card = n + 1 := pfInfLevel_card n
  omega

/-- Example 3.9: `P_f` does NOT preserve `ℕᵒᵖ`-limits (so `P_f` is finitary
but not bicontinuous). -/
theorem finPowerset_not_preservesOmegaOpLimits :
    ¬ PreservesLimitsOfShape ℕᵒᵖ finPowerset.{u} := by
  intro hpres
  have hIso : IsIso (stepOmega finPowerset.{u}) :=
    isIso_stepOmega_of_bicontinuous finPowerset.{u}
  have hsurj : Function.Surjective (stepOmega finPowerset.{u}) :=
    ((isIso_iff_bijective (stepOmega finPowerset.{u})).mp hIso).2
  exact finPowerset_stepOmega_not_surjective (hsurj finPowersetInfElement)

/-- `s_∞ ∈ P_f^ω 1` does not lie in `ν P_f` (the image of `termEmbed finPowerset`). -/
theorem finPowerset_termEmbed_not_surjective :
    finPowersetInfElement.{u} ∉ Set.range (termEmbed finPowerset.{u}) := by
  rintro ⟨x, hx⟩
  apply finPowerset_stepOmega_not_surjective
  refine ⟨finPowerset.map (termEmbed finPowerset) (terminalCoalgStr finPowerset x), ?_⟩
  have h1 := type_congr_hom_ex (stepOmegaOmega_comp_termEmbed finPowerset)
    (terminalCoalgStr finPowerset x)
  have h2 := type_congr_hom_ex (terminalCoalgStr_comp_stepOmegaOmega finPowerset) x
  change stepOmegaOmega finPowerset (terminalCoalgStr finPowerset x) = x at h2
  dsimp only [types_comp_apply] at h1
  rw [← h1, h2, hx]

/-- Example 5.15 (`main.tex:983`, `X = ∅` case): the terminal coalgebra `ν P_f` is NOT a cpo
under the order by cutting. -/
theorem finPowerset_termCoalg_not_cpo :
    ¬ @HasDirectedSups (terminalCoalgCarrier finPowerset.{u})
        (termCoalgPartialOrder finPowerset.{u} (∅ : Finset PEmpty)).toPreorder := by
  let p : finPowerset.{u}.obj PEmpty := (∅ : Finset PEmpty)
  let _ : PartialOrder (terminalCoalgCarrier finPowerset.{u}) :=
    termCoalgPartialOrder finPowerset.{u} p
  let _ : PartialOrder (terminalOmegaLimit finPowerset.{u}) :=
    (omegaLimitCutSystem finPowerset.{u} p).partialOrder
  intro hcpo
  let d : ℕ → terminalCoalgCarrier finPowerset.{u} :=
    fun n ↦ initToTerm finPowerset.{u} (cutToInit finPowerset.{u} p n finPowersetInfElement)
  have hd_emb : ∀ n, termEmbed finPowerset.{u} (d n) =
      cutOp finPowerset.{u} p n finPowersetInfElement := fun n ↦ by
    have h1 := type_congr_hom_ex (initToTerm_comp_termEmbed finPowerset.{u})
      (cutToInit finPowerset.{u} p n finPowersetInfElement)
    have h2 := type_congr_hom_ex (cutOp_eq_cutToInit_comp_uBar finPowerset.{u} p n)
      finPowersetInfElement
    exact h1.trans h2.symm
  have hd_mono : Monotone d := by
    intro i j hij
    change (omegaLimitCutSystem finPowerset.{u} p).le
      (termEmbed finPowerset.{u} (d i)) (termEmbed finPowerset.{u} (d j))
    rw [hd_emb i, hd_emb j]
    exact (omegaLimitCutSystem finPowerset.{u} p).cut_le_cut hij _
  have hd_dir : DirectedOn (· ≤ ·) (Set.range d) := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    exact ⟨d (max i j), ⟨max i j, rfl⟩, hd_mono (le_max_left i j), hd_mono (le_max_right i j)⟩
  obtain ⟨u, hu⟩ := hcpo (Set.range d) (Set.range_nonempty d) hd_dir
  have hcont : ScottContinuous (termCoalgOrderEmbedding finPowerset.{u} p) :=
    (termCoalg_isConservativeCompletion.{u, u} finPowerset.{u} p).2.1
  have hlub1 := hcont (Set.range_nonempty d) hd_dir hu
  have himg : (termCoalgOrderEmbedding finPowerset.{u} p) '' Set.range d =
      Set.range (fun n ↦ (omegaLimitCutSystem finPowerset.{u} p).cut n finPowersetInfElement) := by
    ext z
    simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]
    constructor
    · rintro ⟨n, rfl⟩; exact ⟨n, (hd_emb n).symm⟩
    · rintro ⟨n, rfl⟩; exact ⟨n, hd_emb n⟩
  rw [himg] at hlub1
  have hlub2 := (omegaLimitCutSystem finPowerset.{u} p).isLUB_cut finPowersetInfElement
  exact finPowerset_termEmbed_not_surjective ⟨u, hlub1.unique hlub2⟩

/-- Example 5.15 (`main.tex:983`): for any nonempty set `X` (`x₀ : X`), the free completely
iterative algebra `Ψ_{P_f} X` is NOT a cpo under the order by cutting. -/
theorem finPowerset_psi_not_cpo (X : Type u) (x₀ : X) :
    ¬ @HasDirectedSups (Psi finPowerset.{u} X)
        (PsiPartialOrder finPowerset.{u} X (Sum.inr x₀)).toPreorder := by
  classical
  let G := plusConst finPowerset.{u} X
  let p : G.obj PEmpty := Sum.inr x₀
  let inlNT : finPowerset.{u} ⟶ G :=
    { app := fun _ ↦ ↾Sum.inl
      naturality := fun {_ _} _ ↦ rfl }
  let sInfX : terminalOmegaLimit G := natTransTermOmega inlNT finPowersetInfElement
  have hnot_step : sInfX ∉ Set.range (stepOmega G) := by
    rintro ⟨T, hT⟩
    cases T with
    | inr x =>
      have h1 := type_congr_hom_ex (stepOmega_comp_termProj_succ G 0) (Sum.inr x)
      have h2 := type_congr_hom_ex (natTransTermOmega_comp_termProj inlNT 1) finPowersetInfElement
      have h3 : termProj G 1 sInfX = Sum.inr x := hT ▸ h1
      have h4 : termProj G 1 sInfX =
          natTransTermStep inlNT 1 (termProj finPowerset.{u} 1 finPowersetInfElement) := h2
      have hsum : Sum.inr x =
          Sum.inl (finPowerset.{u}.map (natTransTermStep inlNT 0)
            (termProj finPowerset.{u} 1 finPowersetInfElement)) := h3.symm.trans h4
      cases hsum
    | inl S =>
      let n := S.card
      have h1 := type_congr_hom_ex (stepOmega_comp_termProj_succ G n) (Sum.inl S)
      have h2 := type_congr_hom_ex (natTransTermOmega_comp_termProj inlNT (n + 1))
        finPowersetInfElement
      have h3 : termProj G (n + 1) sInfX = Sum.inl (S.image (termProj G n)) := hT ▸ h1
      have h4 : termProj G (n + 1) sInfX =
          Sum.inl ((pfInfLevel.{u} (n + 1)).image (natTransTermStep inlNT n)) := by
        refine h2.trans ?_
        change Sum.inl ((termProj finPowerset.{u} (n + 1) finPowersetInfElement).image
          (natTransTermStep inlNT n)) = _
        rw [termProj_finPowersetInfElement (n + 1)]
      let A : Finset (iterObj finPowerset.{u} n PUnit) := pfInfLevel.{u} (n + 1)
      have hset : A.image (natTransTermStep inlNT n) = S.image (termProj G n) :=
        Sum.inl.inj (h4.symm.trans h3)
      have hstep_inj : ∀ k, Function.Injective (natTransTermStep inlNT k) := by
        intro k
        induction k with
        | zero => exact Function.injective_id
        | succ k ih =>
          intro a b hab
          change Sum.inl (a.image (natTransTermStep inlNT k)) =
            Sum.inl (b.image (natTransTermStep inlNT k)) at hab
          have himg := Sum.inl.inj hab
          apply Finset.ext
          intro z
          constructor
          · intro hz
            have hmem : natTransTermStep inlNT k z ∈ b.image (natTransTermStep inlNT k) :=
              himg ▸ Finset.mem_image_of_mem _ hz
            obtain ⟨w, hw, hzw⟩ := Finset.mem_image.mp hmem
            exact (ih hzw) ▸ hw
          · intro hz
            have hmem : natTransTermStep inlNT k z ∈ a.image (natTransTermStep inlNT k) :=
              himg.symm ▸ Finset.mem_image_of_mem _ hz
            obtain ⟨w, hw, hzw⟩ := Finset.mem_image.mp hmem
            exact (ih hzw) ▸ hw
      have hcard : A.card ≤ S.card := by
        rw [← Finset.card_image_of_injective A (hstep_inj n), hset]
        exact Finset.card_image_le
      have hAcard : A.card = n + 1 := pfInfLevel_card n
      omega
  have hnot_emb : sInfX ∉ Set.range (termEmbed G) := by
    rintro ⟨u, hu⟩
    apply hnot_step
    refine ⟨G.map (termEmbed G) (terminalCoalgStr G u), ?_⟩
    have h1 := type_congr_hom_ex (stepOmegaOmega_comp_termEmbed G) (terminalCoalgStr G u)
    have h2 := type_congr_hom_ex (terminalCoalgStr_comp_stepOmegaOmega G) u
    change stepOmegaOmega G (terminalCoalgStr G u) = u at h2
    dsimp only [types_comp_apply] at h1
    rw [← h1, h2, hu]
  let _ : PartialOrder (Psi finPowerset.{u} X) := PsiPartialOrder finPowerset.{u} X p
  let _ : PartialOrder (terminalOmegaLimit G) := (omegaLimitCutSystem G p).partialOrder
  intro hcpo
  let d : ℕ → Psi finPowerset.{u} X :=
    fun n ↦ initToTerm G (cutToInit G p n sInfX)
  have hd_emb : ∀ n, termEmbed G (d n) = cutOp G p n sInfX := fun n ↦ by
    have h1 := type_congr_hom_ex (initToTerm_comp_termEmbed G) (cutToInit G p n sInfX)
    have h2 := type_congr_hom_ex (cutOp_eq_cutToInit_comp_uBar G p n) sInfX
    exact h1.trans h2.symm
  have hd_mono : Monotone d := by
    intro i j hij
    change (omegaLimitCutSystem G p).le (termEmbed G (d i)) (termEmbed G (d j))
    rw [hd_emb i, hd_emb j]
    exact (omegaLimitCutSystem G p).cut_le_cut hij _
  have hd_dir : DirectedOn (· ≤ ·) (Set.range d) := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    exact ⟨d (max i j), ⟨max i j, rfl⟩, hd_mono (le_max_left i j), hd_mono (le_max_right i j)⟩
  obtain ⟨u, hu⟩ := hcpo (Set.range d) (Set.range_nonempty d) hd_dir
  have hcont : ScottContinuous (termCoalgOrderEmbedding G p) :=
    (termCoalg_isConservativeCompletion.{u, u} G p).2.1
  have hlub1 := hcont (Set.range_nonempty d) hd_dir hu
  have himg : (termCoalgOrderEmbedding G p) '' Set.range d =
      Set.range (fun n ↦ (omegaLimitCutSystem G p).cut n sInfX) := by
    ext z
    simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]
    constructor
    · rintro ⟨n, rfl⟩; exact ⟨n, (hd_emb n).symm⟩
    · rintro ⟨n, rfl⟩; exact ⟨n, hd_emb n⟩
  rw [himg] at hlub1
  have hlub2 := (omegaLimitCutSystem G p).isLUB_cut sInfX
  exact hnot_emb ⟨u, hlub1.unique hlub2⟩

/-! ## Unconditional non-degenerate joint-hypothesis witnesses for headline theorems -/

/-- Non-degenerate witness instantiating Corollary 5.12 (bicontinuous `(-)_2^3`, `X = Bool`),
Corollary 5.14 (finitary non-bicontinuous `P_f`, `X = Bool`), and Corollary 6.6 on concrete
non-singleton types. -/
theorem headline_nondegenerate_witness :
    @IsConservativeCompletion.{0, 0, 0} (Phi aczelMendler.{0} Bool) (Psi aczelMendler.{0} Bool)
      (PhiPartialOrder aczelMendler.{0} Bool (Sum.inr false))
      (PsiPartialOrder aczelMendler.{0} Bool (Sum.inr false))
      (PhiToPsiOrderEmbedding aczelMendler.{0} Bool (Sum.inr false)) ∧
    @HasSameConservativeCompletion.{0, 0, 0} (Phi finPowerset.{0} Bool) (Psi finPowerset.{0} Bool)
      (PhiPartialOrder finPowerset.{0} Bool (Sum.inr false))
      (PsiPartialOrder finPowerset.{0} Bool (Sum.inr false)) ∧
    IsCompletelyIterative finPowerset.{0} (PsiAlg finPowerset.{0} Bool) :=
  ⟨PhiToPsi_isConservativeCompletion aczelMendler.{0} Bool false,
    Psi_hasSameConservativeCompletion_Phi finPowerset.{0} Bool false,
    PsiAlg_isCompletelyIterative finPowerset.{0} Bool⟩

end Papers.arxiv_1906_11166
