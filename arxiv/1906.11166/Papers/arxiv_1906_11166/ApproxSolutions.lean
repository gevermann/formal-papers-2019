module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiri Adamek, "On free completely iterative
   algebras", arXiv:1906.11166, https://arxiv.org/abs/1906.11166. Original paper copyright (c)
   2019 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1906_11166.FreeIterative

/-!
# Approximate Solutions of Recursive Equations (Section 6)

Formalizes Section 6 (`main.tex:990–1124`) of `arXiv:1906.11166` ("On Free Completely Iterative
Algebras" by Jiří Adámek):

* Definition 6.1: repaired `k`-th approximate solutions `approxSol` using
  `id + ∂_{k+1}` (matching Example 5.9, `main.tex:913`), together with the literal `main.tex:1013`
  definition `approxSolLiteral` using `id + ∂_k` and a public Case-1 counterexample theorem
  `approxSolLiteral_not_monotone_and_not_le_sol` proving that the literal diagram fails
  monotonicity and can produce approximations not bounded by the true solution.
* Examples 5.9 & 6.2: for polynomial functors `H_Σ` (and in fact
  for every finitary `F`), `approxSol F p e n = e† ≫ ∂_n`.
* Theorem 6.3 (`main.tex:1030–1090`): for every finitary set functor `F` with `p ∈ F 0` and every
  recursive equation `e : X ⟶ F X + ν F`, the sequence `(m ∘ e†_n)` is an `ω`-chain in `(ν F)^X`
  whose pointwise join is the unique solution `e†`, together with the presentation-lifting
  identities `e† = k̂ ∘ (e')†` and `e†_n = ε̃_ω ∘ (e')†_n`.
* Definition 6.4 & Corollary 6.5: approximate coalgebra
  homomorphisms `h_n : X ⟶ μ F` converge pointwise to the unique coalgebra homomorphism
  `X ⟶ ν F`.
* Corollary 6.6: for every finitary `F` and nonempty `Y`, solutions of
  recursive equations in `Ψ Y` are pointwise joins of the `ω`-chains of approximate solutions in
  `Φ Y`.

## Main definitions

* `Papers.arxiv_1906_11166.approxSol`: repaired approximate solutions `e†_k : X ⟶ μ F`.
* `Papers.arxiv_1906_11166.approxSolLiteral`: literal `main.tex:1013` recursion with `id + ∂_k`.
* `Papers.arxiv_1906_11166.approxHom`: approximate coalgebra homomorphisms `h_n : V ⟶ μ F`.
* `Papers.arxiv_1906_11166.approxSolPsi`: approximate solutions in `Φ Y` for equations in `Ψ Y`.

## Main results

* `Papers.arxiv_1906_11166.approxSolLiteral_not_monotone_and_not_le_sol`: Case-1 counterexample
  showing literal Definition 6.1 (`id + ∂_k`) fails monotonicity and boundedness by `e†`.
* `Papers.arxiv_1906_11166.approxSol_eq_sol_comp_termCutToInit`: `e†_n = ∂_n ∘ e†` (generalizing
  Examples 5.9 & 6.2).
* `Papers.arxiv_1906_11166.approxSol_monotone` & `Papers.arxiv_1906_11166.isLUB_approxSol`:
  Theorem 6.3.
* `Papers.arxiv_1906_11166.approxHom_monotone` & `Papers.arxiv_1906_11166.isLUB_approxHom`:
  Corollary 6.5.
* `Papers.arxiv_1906_11166.approxSolPsi_monotone` &
  `Papers.arxiv_1906_11166.isLUB_approxSolPsi`: Corollary 6.6.
-/

public section

namespace Papers.arxiv_1906_11166

open CategoryTheory CategoryTheory.Limits

universe u

private lemma type_congr_hom' {A B : Type u} {f g : A ⟶ B} (h : f = g) (x : A) : f x = g x := by
  rw [h]

/-! ## Definition 6.1 (repaired & literal) and Theorem 6.3 -/

/-- Repaired Definition 6.1 (`\label{D:appr}`, `main.tex:1004–1017`, repairing `id + ∂_k` to
`id + ∂_{k+1}` in line 1013 to match Example 5.9 line 913): the `k`-th approximate solution
`e†_k : X ⟶ μ F` of a recursive equation `e : X ⟶ F X + ν F`. -/
noncomputable def approxSol (F : Type u ⥤ Type u) [PreservesFilteredColimits F]
    (p : F.obj PEmpty) (e : RecursiveEquation F (terminalCoalgAsAlg F)) :
    ℕ → (e.vars ⟶ initialOmegaColimit F)
  | 0 => ↾fun _ ↦ initBot F p
  | k + 1 =>
      e.eq ≫
        (↾Sum.map (F.map (approxSol F p e k)) (termCutToInit F p (k + 1))) ≫
        (↾Sum.elim (initialOmegaStr F) id)

/-- Literal Definition 6.1 (`\label{D:appr}`, `main.tex:1013`): the literal diagram from the source
paper using `id + ∂_k` instead of `id + ∂_{k+1}`. -/
noncomputable def approxSolLiteral (F : Type u ⥤ Type u) [PreservesFilteredColimits F]
    (p : F.obj PEmpty) (e : RecursiveEquation F (terminalCoalgAsAlg F)) :
    ℕ → (e.vars ⟶ initialOmegaColimit F)
  | 0 => ↾fun _ ↦ initBot F p
  | k + 1 =>
      e.eq ≫
        (↾Sum.map (F.map (approxSolLiteral F p e k)) (termCutToInit F p k)) ≫
        (↾Sum.elim (initialOmegaStr F) id)

theorem approxSol_zero (F : Type u ⥤ Type u) [PreservesFilteredColimits F]
    (p : F.obj PEmpty) (e : RecursiveEquation F (terminalCoalgAsAlg F)) (x : e.vars) :
    approxSol F p e 0 x = initBot F p := by
  rfl

theorem approxSol_succ (F : Type u ⥤ Type u) [PreservesFilteredColimits F]
    (p : F.obj PEmpty) (e : RecursiveEquation F (terminalCoalgAsAlg F)) (k : ℕ) (x : e.vars) :
    approxSol F p e (k + 1) x =
      match e.eq x with
      | Sum.inl fy => initialOmegaStr F (F.map (approxSol F p e k) fy)
      | Sum.inr z => termCutToInit F p (k + 1) z := by
  change Sum.elim (initialOmegaStr F) id
      (Sum.map (F.map (approxSol F p e k)) (termCutToInit F p (k + 1)) (e.eq x)) = _
  cases e.eq x <;> rfl

theorem approxSolLiteral_zero (F : Type u ⥤ Type u) [PreservesFilteredColimits F]
    (p : F.obj PEmpty) (e : RecursiveEquation F (terminalCoalgAsAlg F)) (x : e.vars) :
    approxSolLiteral F p e 0 x = initBot F p := by
  rfl

theorem approxSolLiteral_succ (F : Type u ⥤ Type u) [PreservesFilteredColimits F]
    (p : F.obj PEmpty) (e : RecursiveEquation F (terminalCoalgAsAlg F)) (k : ℕ) (x : e.vars) :
    approxSolLiteral F p e (k + 1) x =
      match e.eq x with
      | Sum.inl fy => initialOmegaStr F (F.map (approxSolLiteral F p e k) fy)
      | Sum.inr z => termCutToInit F p k z := by
  change Sum.elim (initialOmegaStr F) id
      (Sum.map (F.map (approxSolLiteral F p e k)) (termCutToInit F p k) (e.eq x)) = _
  cases e.eq x <;> rfl

/-- Exact cutting identity generalizing Examples 5.9 & 6.2 (`\label{E:M}`,
`main.tex:909–914, 1025–1027`): for every finitary `F`, `p ∈ F 0`, and recursive equation
`e : X ⟶ F X + ν F` with unique solution `e†`, the `n`-th repaired approximate solution satisfies
`e†_n = ∂_n ∘ e†`. -/
theorem approxSol_eq_sol_comp_termCutToInit (F : Type u ⥤ Type u) [PreservesFilteredColimits F]
    (p : F.obj PEmpty) (e : RecursiveEquation F (terminalCoalgAsAlg F)) :
    ∀ n : ℕ,
      approxSol F p e n =
        (terminalCoalgAsAlg_isCompletelyIterative F).sol e ≫ termCutToInit F p n
  | 0 => by
    apply ConcreteCategory.ext_apply
    intro x
    exact (termCutToInit_zero F p _).symm
  | k + 1 => by
    let sol := (terminalCoalgAsAlg_isCompletelyIterative F).sol e
    have hsol := (isSolution_iff e sol).mp
      ((terminalCoalgAsAlg_isCompletelyIterative F).isSolution_sol e)
    have ih := approxSol_eq_sol_comp_termCutToInit F p e k
    apply ConcreteCategory.ext_apply
    intro x
    rw [approxSol_succ]
    have hx := hsol x
    cases he : e.eq x with
    | inl fy =>
      rw [he] at hx
      change sol x = stepOmegaOmega F (F.map sol fy) at hx
      change initialOmegaStr F (F.map (approxSol F p e k) fy) = termCutToInit F p (k + 1) (sol x)
      rw [hx]
      have hsucc := type_congr_hom' (termCutToInit_succ F p k) (stepOmegaOmega F (F.map sol fy))
      have hinv : terminalCoalgStr F (stepOmegaOmega F (F.map sol fy)) = F.map sol fy :=
        type_congr_hom' (stepOmegaOmega_comp_terminalCoalgStr F) (F.map sol fy)
      have hcomp : F.map (sol ≫ termCutToInit F p k) fy =
          F.map (termCutToInit F p k) (F.map sol fy) :=
        type_congr_hom' (F.map_comp sol (termCutToInit F p k)) fy
      rw [hsucc]
      change initialOmegaStr F (F.map (approxSol F p e k) fy) =
        initialOmegaStr F (F.map (termCutToInit F p k)
          (terminalCoalgStr F (stepOmegaOmega F (F.map sol fy))))
      rw [hinv]
      exact congrArg (initialOmegaStr F) ((congrArg (fun g ↦ F.map g fy) ih).trans hcomp)
    | inr z =>
      rw [he] at hx
      change termCutToInit F p (k + 1) z = termCutToInit F p (k + 1) (sol x)
      rw [hx]

/-- Example 6.2 (`\label{E:pol}`, `main.tex:1025–1027`): for a polynomial functor `H_Σ`,
the `n`-th approximate solution `e†_n` corresponds under `polyInitIso` and `polyTermCoalgIso`
to cutting the true tree solution `e†` at height `n`. -/
theorem approxSol_poly_eq_cutW (S : Signature.{u}) (p : S.ops 0)
    (e : RecursiveEquation S.functor (terminalCoalgAsAlg S.functor)) (n : ℕ) (x : e.vars) :
    have := S.preservesFilteredColimits
    (polyInitIso S).hom (approxSol S.functor (Signature.nullaryPoint p) e n x) =
      cutW p n ((polyTermCoalgIso S).inv
        ((terminalCoalgAsAlg_isCompletelyIterative S.functor).sol e x)) := by
  have := S.preservesFilteredColimits
  have h1 := type_congr_hom'
    (approxSol_eq_sol_comp_termCutToInit S.functor (Signature.nullaryPoint p) e n) x
  let sol := (terminalCoalgAsAlg_isCompletelyIterative S.functor).sol e
  let t : PFunctor.M S.toPFunctor := (polyTermCoalgIso S).inv (sol x)
  have ht : (polyTermCoalgIso S).hom t = sol x :=
    type_congr_hom' (polyTermCoalgIso S).inv_hom_id (sol x)
  have h2 := type_congr_hom' (poly_termCutToInit_eq_cutW S p n) t
  have h3 : termCutToInit S.functor (Signature.nullaryPoint p) n (sol x) =
      (polyInitIso S).inv (cutW p n t) := by
    rw [← ht]
    exact h2
  change (polyInitIso S).hom (approxSol S.functor (Signature.nullaryPoint p) e n x) = cutW p n t
  rw [h1]
  change (polyInitIso S).hom (termCutToInit S.functor (Signature.nullaryPoint p) n (sol x)) =
    cutW p n t
  rw [h3]
  exact type_congr_hom' (polyInitIso S).inv_hom_id (cutW p n t)

/-- Theorem 6.3(1) (`main.tex:1030–1032, 1084–1089`): the approximate solutions form a monotone
`ω`-chain `e†_0 ⊑ e†_1 ⊑ e†_2 ⊑ ⋯` in the pointwise poset `(ν F)^X`. -/
theorem approxSol_monotone (F : Type u ⥤ Type u) [PreservesFilteredColimits F]
    (p : F.obj PEmpty) (e : RecursiveEquation F (terminalCoalgAsAlg F)) :
    @Monotone ℕ (e.vars → terminalCoalgCarrier F) _
      (@Pi.partialOrder e.vars (fun _ ↦ terminalCoalgCarrier F)
        (fun _ ↦ termCoalgPartialOrder F p)).toPreorder
      (fun n x ↦ initToTerm F (approxSol F p e n x)) := by
  let _ : PartialOrder (initialOmegaColimit F) := initAlgPartialOrder F p
  let _ : PartialOrder (terminalCoalgCarrier F) := termCoalgPartialOrder F p
  intro n m hnm x
  have hn := type_congr_hom' (approxSol_eq_sol_comp_termCutToInit F p e n) x
  have hm := type_congr_hom' (approxSol_eq_sol_comp_termCutToInit F p e m) x
  change initToTerm F (approxSol F p e n x) ≤ initToTerm F (approxSol F p e m x)
  rw [hn, hm]
  exact (initToTermOrderEmbedding F p).monotone
    (termCutToInit_monotone_index F p _ hnm)

/-- Theorem 6.3(2) (`main.tex:1030–1032`): for every finitary set functor `F` with `p ∈ F 0` and
every recursive equation `e : X ⟶ F X + ν F`, the unique solution `e†` in `ν F` is the least upper
bound (join) of the `ω`-chain `(m ∘ e†_n)` in the pointwise poset `(ν F)^X`. -/
theorem isLUB_approxSol (F : Type u ⥤ Type u) [PreservesFilteredColimits F]
    (p : F.obj PEmpty) (e : RecursiveEquation F (terminalCoalgAsAlg F)) :
    @IsLUB (e.vars → terminalCoalgCarrier F)
      (@Pi.partialOrder e.vars (fun _ ↦ terminalCoalgCarrier F)
        (fun _ ↦ termCoalgPartialOrder F p)).toLE
      (Set.range (fun n (x : e.vars) ↦ initToTerm F (approxSol F p e n x)))
      (fun x ↦ (terminalCoalgAsAlg_isCompletelyIterative F).sol e x) := by
  let _ : PartialOrder (terminalCoalgCarrier F) := termCoalgPartialOrder F p
  let sol := (terminalCoalgAsAlg_isCompletelyIterative F).sol e
  refine ⟨?_, ?_⟩
  · rintro _ ⟨n, rfl⟩ x
    have hn := type_congr_hom' (approxSol_eq_sol_comp_termCutToInit F p e n) x
    change initToTerm F (approxSol F p e n x) ≤ sol x
    rw [hn]
    exact (isLUB_initToTerm_comp_termCutToInit F p (sol x)).1 ⟨n, rfl⟩
  · intro u hu x
    apply (isLUB_initToTerm_comp_termCutToInit F p (sol x)).2
    rintro _ ⟨n, rfl⟩
    have hn := type_congr_hom' (approxSol_eq_sol_comp_termCutToInit F p e n) x
    have hux : initToTerm F (approxSol F p e n x) ≤ u x := hu ⟨n, rfl⟩ x
    rwa [hn] at hux

/-- Presentation-lifting step (1) of Adámek's proof of Theorem 6.3 (`main.tex:1052–1065`):
if a recursive equation `e'` on `X` in `ν H_Σ` lifts `e` on `X` in `ν F` along `ε_X + k̂`, then
`e† = k̂ ∘ (e')†`. -/
theorem sol_eq_lifted_comp_kHat {F : Type u ⥤ Type u} [PreservesFilteredColimits F]
    (P : Presentation F) (X : Type u)
    (eqF : X ⟶ F.obj X ⊕ (terminalCoalgAsAlg F).a)
    (eqH : X ⟶ P.sig.functor.obj X ⊕ (terminalCoalgAsAlg P.sig.functor).a)
    (hlift : ∀ x : X, eqF x = Sum.map (P.eps.app X) (kHat P.eps) (eqH x)) :
    (terminalCoalgAsAlg_isCompletelyIterative F).sol ⟨X, eqF⟩ =
      (terminalCoalgAsAlg_isCompletelyIterative P.sig.functor).sol ⟨X, eqH⟩ ≫ kHat P.eps := by
  let e : RecursiveEquation F (terminalCoalgAsAlg F) := ⟨X, eqF⟩
  let e' : RecursiveEquation P.sig.functor (terminalCoalgAsAlg P.sig.functor) := ⟨X, eqH⟩
  let sol' := (terminalCoalgAsAlg_isCompletelyIterative P.sig.functor).sol e'
  have hsol' := (isSolution_iff e' sol').mp
    ((terminalCoalgAsAlg_isCompletelyIterative P.sig.functor).isSolution_sol e')
  symm
  apply (terminalCoalgAsAlg_isCompletelyIterative F).sol_unique e
    (sol := (sol' : X ⟶ terminalCoalgCarrier P.sig.functor) ≫ kHat P.eps)
  refine (isSolution_iff e _).mpr ?_
  intro x
  have hx := hsol' x
  have hlx := hlift x
  cases he' : eqH x with
  | inl fy =>
    dsimp only [e'] at hx
    rw [he'] at hx hlx
    change eqF x = Sum.inl (P.eps.app X fy) at hlx
    dsimp only [e]
    rw [hlx]
    have hk : kHat P.eps (stepOmegaOmega P.sig.functor (P.sig.functor.map sol' fy)) =
        stepOmegaOmega F (F.map (kHat P.eps)
          (P.eps.app (terminalCoalgCarrier P.sig.functor) (P.sig.functor.map sol' fy))) :=
      type_congr_hom' (kHat_isAlgHom P.eps) (P.sig.functor.map sol' fy)
    have hnat : P.eps.app (terminalCoalgCarrier P.sig.functor) (P.sig.functor.map sol' fy) =
        F.map sol' (P.eps.app X fy) :=
      type_congr_hom' (P.eps.naturality sol') fy
    have hcomp : F.map (sol' ≫ kHat P.eps) (P.eps.app X fy) =
        F.map (kHat P.eps) (F.map sol' (P.eps.app X fy)) :=
      type_congr_hom' (F.map_comp sol' (kHat P.eps)) (P.eps.app X fy)
    change kHat P.eps (sol' x) =
      stepOmegaOmega F (F.map (sol' ≫ kHat P.eps) (P.eps.app X fy))
    rw [hx]
    exact hk.trans ((congrArg (fun z ↦ stepOmegaOmega F (F.map (kHat P.eps) z)) hnat).trans
      (congrArg (stepOmegaOmega F) hcomp.symm))
  | inr z =>
    dsimp only [e'] at hx
    rw [he'] at hx hlx
    change eqF x = Sum.inr (kHat P.eps z) at hlx
    dsimp only [e]
    rw [hlx]
    change kHat P.eps (sol' x) = kHat P.eps z
    rw [hx]

/-- Presentation-lifting step (2) of Adámek's proof of Theorem 6.3 (`main.tex:1067–1082`):
if `e'` lifts `e` along `ε_X + k̂` and `p = ε_∅(p')`, then `e†_n = ε̃_ω ∘ (e')†_n`. -/
theorem approxSol_eq_lifted_comp_natTransInitOmega {F : Type u ⥤ Type u}
    [PreservesFilteredColimits F] (P : Presentation F) (p' : P.sig.ops 0) (X : Type u)
    (eqF : X ⟶ F.obj X ⊕ (terminalCoalgAsAlg F).a)
    (eqH : X ⟶ P.sig.functor.obj X ⊕ (terminalCoalgAsAlg P.sig.functor).a)
    (hlift : ∀ x : X, eqF x = Sum.map (P.eps.app X) (kHat P.eps) (eqH x))
    (n : ℕ) :
    approxSol F (P.eps.app PEmpty (Signature.nullaryPoint p')) ⟨X, eqF⟩ n =
      approxSol P.sig.functor (Signature.nullaryPoint p') ⟨X, eqH⟩ n ≫ natTransInitOmega P.eps := by
  let e : RecursiveEquation F (terminalCoalgAsAlg F) := ⟨X, eqF⟩
  let e' : RecursiveEquation P.sig.functor (terminalCoalgAsAlg P.sig.functor) := ⟨X, eqH⟩
  have h1 := approxSol_eq_sol_comp_termCutToInit F
    (P.eps.app PEmpty (Signature.nullaryPoint p')) e n
  have h2 := approxSol_eq_sol_comp_termCutToInit P.sig.functor (Signature.nullaryPoint p') e' n
  have h3 := sol_eq_lifted_comp_kHat P X eqF eqH hlift
  change approxSol F (P.eps.app PEmpty (Signature.nullaryPoint p')) e n =
    approxSol P.sig.functor (Signature.nullaryPoint p') e' n ≫ natTransInitOmega P.eps
  rw [h1, h2]
  apply ConcreteCategory.ext_apply
  intro x
  have h3x := type_congr_hom' h3 x
  have hk := type_congr_hom' (kHat_comp_termCutToInit P.eps (Signature.nullaryPoint p') n)
    ((terminalCoalgAsAlg_isCompletelyIterative P.sig.functor).sol e' x)
  change termCutToInit F (P.eps.app PEmpty (Signature.nullaryPoint p')) n
      ((terminalCoalgAsAlg_isCompletelyIterative F).sol e x) =
    natTransInitOmega P.eps
      (termCutToInit P.sig.functor (Signature.nullaryPoint p') n
        ((terminalCoalgAsAlg_isCompletelyIterative P.sig.functor).sol e' x))
  rw [h3x]
  exact hk

/-! ## Case-1 Counterexample to Literal Definition 6.1 (`id + ∂_k`, `main.tex:1013`) -/

/-- The finite signature `Σ` with one nullary symbol `p`, one unary symbol `σ`, and one binary
symbol `τ`, used to refute the literal `id + ∂_k` diagram of Definition 6.1 (`main.tex:1013`). -/
@[expose]
def def6_1CounterexampleSig : Signature.{0} where
  ops
    | 0 => PUnit
    | 1 => PUnit
    | 2 => PUnit
    | _ + 3 => PEmpty

private abbrev ceP : def6_1CounterexampleSig.ops 0 := PUnit.unit
private abbrev ceS : def6_1CounterexampleSig.ops 1 := PUnit.unit
private abbrev ceT : def6_1CounterexampleSig.ops 2 := PUnit.unit

private abbrev ceA0 : def6_1CounterexampleSig.toPFunctor.A := ⟨0, ceP⟩
private abbrev ceA1 : def6_1CounterexampleSig.toPFunctor.A := ⟨1, ceS⟩
private abbrev ceA2 : def6_1CounterexampleSig.toPFunctor.A := ⟨2, ceT⟩

private abbrev ceTreeP : PFunctor.W def6_1CounterexampleSig.toPFunctor :=
  leafW (S := def6_1CounterexampleSig) ceP

private abbrev ceTreeSP : PFunctor.W def6_1CounterexampleSig.toPFunctor :=
  WType.mk (β := def6_1CounterexampleSig.toPFunctor.B) ceA1 (fun _ ↦ ceTreeP)

private abbrev ceTreeTau (l r : PFunctor.W def6_1CounterexampleSig.toPFunctor) :
    PFunctor.W def6_1CounterexampleSig.toPFunctor :=
  WType.mk (β := def6_1CounterexampleSig.toPFunctor.B)
    ceA2 (fun i ↦ if i.val = 0 then l else r)

private abbrev ceTreeS (t : PFunctor.W def6_1CounterexampleSig.toPFunctor) :
    PFunctor.W def6_1CounterexampleSig.toPFunctor :=
  WType.mk (β := def6_1CounterexampleSig.toPFunctor.B) ceA1 (fun _ ↦ t)

/-- Counterexample recursive equation on `Fin 3` in `ν H_Σ`:
`x₀ = σ(p) ∈ ν H_Σ`, `x₁ = τ(x₀, x₂)`, `x₂ = σ(x₂)`. -/
noncomputable abbrev def6_1CounterexampleEq :
    RecursiveEquation def6_1CounterexampleSig.functor
      (terminalCoalgAsAlg def6_1CounterexampleSig.functor) where
  vars := Fin 3
  eq := ↾fun i ↦
    match i with
    | ⟨0, _⟩ => Sum.inr ((polyTermCoalgIso def6_1CounterexampleSig).hom
        (embedW def6_1CounterexampleSig
          (WType.mk (β := def6_1CounterexampleSig.toPFunctor.B)
            (⟨1, (PUnit.unit : def6_1CounterexampleSig.ops 1)⟩ :
              def6_1CounterexampleSig.toPFunctor.A)
            (fun _ ↦ leafW (S := def6_1CounterexampleSig) PUnit.unit))))
    | ⟨1, _⟩ => Sum.inl ⟨⟨2, (PUnit.unit : def6_1CounterexampleSig.ops 2)⟩,
        fun j ↦ if j.val = 0 then ⟨0, by decide⟩ else ⟨2, by decide⟩⟩
    | ⟨2, _⟩ => Sum.inl ⟨⟨1, (PUnit.unit : def6_1CounterexampleSig.ops 1)⟩,
        fun _ ↦ ⟨2, by decide⟩⟩

private lemma ce_polyInitIso_apply (a : def6_1CounterexampleSig.toPFunctor.A)
    (f : Fin a.1 → initialOmegaColimit def6_1CounterexampleSig.functor) :
    (polyInitIso def6_1CounterexampleSig).hom
        (initialOmegaStr def6_1CounterexampleSig.functor ⟨a, f⟩) =
      WType.mk a (fun i ↦ (polyInitIso def6_1CounterexampleSig).hom (f i)) := by
  have h1 := polyInitIso_inv_isAlgHom def6_1CounterexampleSig
  have h2 := type_congr_hom' h1
    ⟨a, fun i ↦ (polyInitIso def6_1CounterexampleSig).hom (f i)⟩
  have hcancel : def6_1CounterexampleSig.functor.map (polyInitIso def6_1CounterexampleSig).inv
      ⟨a, fun i ↦ (polyInitIso def6_1CounterexampleSig).hom (f i)⟩ = ⟨a, f⟩ := by
    change PFunctor.Obj.mk a (fun i ↦
      (polyInitIso def6_1CounterexampleSig).inv ((polyInitIso def6_1CounterexampleSig).hom (f i))) =
      PFunctor.Obj.mk a f
    congr 1
    funext i
    exact type_congr_hom' (polyInitIso def6_1CounterexampleSig).hom_inv_id (f i)
  have h3 : (polyInitIso def6_1CounterexampleSig).inv
        (WType.mk a (fun i ↦ (polyInitIso def6_1CounterexampleSig).hom (f i))) =
      initialOmegaStr def6_1CounterexampleSig.functor ⟨a, f⟩ := by
    rw [← hcancel]
    exact h2
  rw [← h3]
  exact type_congr_hom' (polyInitIso def6_1CounterexampleSig).inv_hom_id _

private lemma ce_polyInitIso_bot :
    (polyInitIso def6_1CounterexampleSig).hom
        (initBot def6_1CounterexampleSig.functor (Signature.nullaryPoint ceP)) =
      ceTreeP := by
  have h0 := type_congr_hom'
    (poly_termCutToInit_eq_cutW def6_1CounterexampleSig ceP 0)
    (embedW def6_1CounterexampleSig ceTreeP)
  change initBot def6_1CounterexampleSig.functor (Signature.nullaryPoint ceP) =
    (polyInitIso def6_1CounterexampleSig).inv
      (cutW ceP 0 (embedW def6_1CounterexampleSig ceTreeP)) at h0
  rw [cutW_zero] at h0
  rw [h0]
  exact type_congr_hom' (polyInitIso def6_1CounterexampleSig).inv_hom_id ceTreeP

private lemma ce_polyInitIso_cut (k : ℕ) (t : PFunctor.M def6_1CounterexampleSig.toPFunctor) :
    (polyInitIso def6_1CounterexampleSig).hom
        (termCutToInit def6_1CounterexampleSig.functor (Signature.nullaryPoint ceP) k
          ((polyTermCoalgIso def6_1CounterexampleSig).hom t)) =
      cutW ceP k t := by
  have h := type_congr_hom'
    (poly_termCutToInit_eq_cutW def6_1CounterexampleSig ceP k) t
  change (polyInitIso def6_1CounterexampleSig).hom
      (((polyTermCoalgIso def6_1CounterexampleSig).hom ≫
        termCutToInit def6_1CounterexampleSig.functor (Signature.nullaryPoint ceP) k) t) =
    cutW ceP k t
  rw [h]
  exact type_congr_hom' (polyInitIso def6_1CounterexampleSig).inv_hom_id (cutW ceP k t)

private lemma ce_not_le_of_left_p_and_left_sigma
    (r₁ r₂ : PFunctor.M def6_1CounterexampleSig.toPFunctor)
    (hr₁_head : (PFunctor.M.dest r₁).1 = ceA1)
    (t₂ : PFunctor.M def6_1CounterexampleSig.toPFunctor)
    (ht₂ : PFunctor.M.dest t₂ =
      ⟨ceA2, fun j ↦ if j.val = 0 then r₁ else r₂⟩) :
    ¬ (treeCutSystem def6_1CounterexampleSig ceP).le
        (embedW def6_1CounterexampleSig (ceTreeTau ceTreeP ceTreeSP)) t₂ := by
  have hne_01 : ceA0 ≠ ceA1 := by intro h; cases congrArg Sigma.fst h
  have hne_02 : ceA0 ≠ ceA2 := by intro h; cases congrArg Sigma.fst h
  rintro (heq | ⟨n, hn⟩)
  · have hdest := congrArg PFunctor.M.dest heq
    have hemb := embedW_mk def6_1CounterexampleSig ceA2
      (fun i : Fin 2 ↦ if i.val = 0 then ceTreeP else ceTreeSP)
    have hdest1 : (embedW def6_1CounterexampleSig (ceTreeTau ceTreeP ceTreeSP)).dest =
        ⟨ceA2, fun i : Fin 2 ↦
          embedW def6_1CounterexampleSig (if i.val = 0 then ceTreeP else ceTreeSP)⟩ :=
      (congrArg PFunctor.M.dest hemb).trans (PFunctor.M.dest_mk _)
    have hdest2 : (⟨ceA2, fun i : Fin 2 ↦
          embedW def6_1CounterexampleSig (if i.val = 0 then ceTreeP else ceTreeSP)⟩ :
          def6_1CounterexampleSig.toPFunctor.Obj _) =
        ⟨ceA2, fun j : Fin 2 ↦ if j.val = 0 then r₁ else r₂⟩ :=
      hdest1.symm.trans (hdest.trans ht₂)
    have hch : ∀ j : Fin 2,
        embedW def6_1CounterexampleSig (if j.val = 0 then ceTreeP else ceTreeSP) =
          (if j.val = 0 then r₁ else r₂) := fun j ↦
      congrFun (eq_of_heq (Sigma.mk.inj hdest2).2) j
    have h0 : embedW def6_1CounterexampleSig ceTreeP = r₁ := hch ⟨0, by decide⟩
    have hemb0 := embedW_mk def6_1CounterexampleSig ceA0 Fin.elim0
    have h0dest : ceA0 = (PFunctor.M.dest r₁).1 :=
      ((congrArg (fun z ↦ (PFunctor.M.dest z).1) hemb0).trans
        (congrArg Sigma.fst (PFunctor.M.dest_mk _))).symm.trans
        (congrArg (fun z ↦ (PFunctor.M.dest z).1) h0)
    rw [hr₁_head] at h0dest
    exact hne_01 h0dest
  · have hw : ceTreeTau ceTreeP ceTreeSP = cutW ceP n t₂ :=
      embedW_injective def6_1CounterexampleSig hn
    cases n with
    | zero =>
      rw [cutW_zero] at hw
      exact hne_02 (WType.mk.inj hw).1.symm
    | succ m =>
      cases m with
      | zero =>
        rw [cutW_succ, ht₂] at hw
        have hch : (if (⟨1, by decide⟩ : Fin 2).val = 0 then ceTreeP else ceTreeSP) =
            cutW ceP 0 (if (⟨1, by decide⟩ : Fin 2).val = 0 then r₁ else r₂) :=
          congrFun (eq_of_heq (WType.mk.inj hw).2) ⟨1, by decide⟩
        dsimp only [ceTreeSP] at hch
        rw [cutW_zero] at hch
        exact hne_01 (WType.mk.inj hch).1.symm
      | succ m =>
        rw [cutW_succ, ht₂] at hw
        have hch : (if (⟨0, by decide⟩ : Fin 2).val = 0 then ceTreeP else ceTreeSP) =
            cutW ceP (m + 1) (if (⟨0, by decide⟩ : Fin 2).val = 0 then r₁ else r₂) :=
          congrFun (eq_of_heq (WType.mk.inj hw).2) ⟨0, by decide⟩
        dsimp only [ceTreeP] at hch
        rw [leafW_eq, cutW_succ] at hch
        have harg := (WType.mk.inj hch).1
        change ceA0 = (PFunctor.M.dest r₁).1 at harg
        rw [hr₁_head] at harg
        exact hne_01 harg

/-- Case-1 counterexample theorem refuting the literal `id + ∂_k` diagram of Definition 6.1
(`\label{D:appr}`, `main.tex:1013`): for `def6_1CounterexampleSig` (`Σ₀ = {p}`, `Σ₁ = {σ}`,
`Σ₂ = {τ}`) and `def6_1CounterexampleEq` (`x₀ = σ(p)`, `x₁ = τ(x₀, x₂)`, `x₂ = σ(x₂)`), the
literal approximate solutions satisfy neither `m (e†_2 1) ≤ m (e†_3 1)` nor `m (e†_2 1) ≤ e† 1`.
Replacing `id + ∂_k` by `id + ∂_{k+1}` (`approxSol`) resolves this completely (`approxSol_monotone`,
`isLUB_approxSol`). -/
theorem approxSolLiteral_not_monotone_and_not_le_sol :
    let S := def6_1CounterexampleSig
    let pH := Signature.nullaryPoint (S := S) PUnit.unit
    let e := def6_1CounterexampleEq
    let L := approxSolLiteral S.functor pH e
    let sol := (terminalCoalgAsAlg_isCompletelyIterative S.functor).sol e
    ¬ (termCoalgPartialOrder S.functor pH).le
        (initToTerm S.functor (L 2 ⟨1, by decide⟩))
        (initToTerm S.functor (L 3 ⟨1, by decide⟩)) ∧
    ¬ (termCoalgPartialOrder S.functor pH).le
        (initToTerm S.functor (L 2 ⟨1, by decide⟩))
        (sol ⟨1, by decide⟩) := by
  let S := def6_1CounterexampleSig
  let pH := Signature.nullaryPoint (S := S) ceP
  let e := def6_1CounterexampleEq
  let L := approxSolLiteral S.functor pH e
  let sol := (terminalCoalgAsAlg_isCompletelyIterative S.functor).sol e
  let toW := (polyInitIso S).hom
  have hL0 : ∀ i : Fin 3, toW (L 0 i) = ceTreeP := fun _ ↦ ce_polyInitIso_bot
  have hL1_0 : toW (L 1 ⟨0, by decide⟩) = ceTreeP := by
    have hstep := approxSolLiteral_succ S.functor pH e 0 ⟨0, by decide⟩
    change toW (approxSolLiteral S.functor pH e 1 ⟨0, by decide⟩) = ceTreeP
    rw [hstep]
    change toW (termCutToInit S.functor pH 0 ((polyTermCoalgIso S).hom (embedW S ceTreeSP))) =
      ceTreeP
    exact (ce_polyInitIso_cut 0 (embedW S ceTreeSP)).trans (cutW_zero ceP _)
  have hL1_2 : toW (L 1 ⟨2, by decide⟩) = ceTreeSP := by
    have hstep := approxSolLiteral_succ S.functor pH e 0 ⟨2, by decide⟩
    change toW (approxSolLiteral S.functor pH e 1 ⟨2, by decide⟩) = ceTreeSP
    rw [hstep]
    refine (ce_polyInitIso_apply ceA1 (fun _ ↦ L 0 ⟨2, by decide⟩)).trans ?_
    congr 1; funext _; exact hL0 _
  have hL2_0 : toW (L 2 ⟨0, by decide⟩) = ceTreeSP := by
    have hstep := approxSolLiteral_succ S.functor pH e 1 ⟨0, by decide⟩
    change toW (approxSolLiteral S.functor pH e 2 ⟨0, by decide⟩) = ceTreeSP
    rw [hstep]
    change toW (termCutToInit S.functor pH 1 ((polyTermCoalgIso S).hom (embedW S ceTreeSP))) =
      ceTreeSP
    refine (ce_polyInitIso_cut 1 (embedW S ceTreeSP)).trans ?_
    have hembSP := embedW_mk def6_1CounterexampleSig ceA1 (fun _ : Fin 1 ↦ ceTreeP)
    have hdestSP : (embedW S ceTreeSP).dest = ⟨ceA1, fun _ ↦ embedW S ceTreeP⟩ :=
      (congrArg PFunctor.M.dest hembSP).trans (PFunctor.M.dest_mk _)
    rw [cutW_succ, hdestSP]
    congr 1; funext _; exact cutW_zero ceP _
  have hL2_1 : toW (L 2 ⟨1, by decide⟩) = ceTreeTau ceTreeP ceTreeSP := by
    have hstep := approxSolLiteral_succ S.functor pH e 1 ⟨1, by decide⟩
    change toW (approxSolLiteral S.functor pH e 2 ⟨1, by decide⟩) = _
    rw [hstep]
    refine (ce_polyInitIso_apply ceA2
      (fun j ↦ L 1 (if j.val = 0 then ⟨0, by decide⟩ else ⟨2, by decide⟩))).trans ?_
    dsimp only [ceTreeTau]
    congr 1; funext j
    rcases j with ⟨j, hj⟩
    match j with
    | 0 => exact hL1_0
    | 1 => exact hL1_2
  have hL2_2 : toW (L 2 ⟨2, by decide⟩) = ceTreeS ceTreeSP := by
    have hstep := approxSolLiteral_succ S.functor pH e 1 ⟨2, by decide⟩
    change toW (approxSolLiteral S.functor pH e 2 ⟨2, by decide⟩) = _
    rw [hstep]
    refine (ce_polyInitIso_apply ceA1 (fun _ ↦ L 1 ⟨2, by decide⟩)).trans ?_
    congr 1; funext _; exact hL1_2
  have hL3_1 : toW (L 3 ⟨1, by decide⟩) = ceTreeTau ceTreeSP (ceTreeS ceTreeSP) := by
    have hstep := approxSolLiteral_succ S.functor pH e 2 ⟨1, by decide⟩
    change toW (approxSolLiteral S.functor pH e 3 ⟨1, by decide⟩) = _
    rw [hstep]
    refine (ce_polyInitIso_apply ceA2
      (fun j ↦ L 2 (if j.val = 0 then ⟨0, by decide⟩ else ⟨2, by decide⟩))).trans ?_
    dsimp only [ceTreeTau]
    congr 1; funext j
    rcases j with ⟨j, hj⟩
    match j with
    | 0 => exact hL2_0
    | 1 => exact hL2_2
  have h_embed_init : ∀ x : initialOmegaColimit S.functor,
      termEmbed S.functor (initToTerm S.functor x) =
        (polyTermIso S).hom (embedW S (toW x)) := by
    intro x
    have h1 : termEmbed S.functor (initToTerm S.functor x) = uBar S.functor x :=
      type_congr_hom' (initToTerm_comp_termEmbed S.functor) x
    have h2 : uBar S.functor ((polyInitIso S).inv (toW x)) =
        (polyTermIso S).hom (embedW S (toW x)) :=
      type_congr_hom' (polyInitIso_inv_comp_uBar S) (toW x)
    have h3 : (polyInitIso S).inv (toW x) = x :=
      type_congr_hom' (polyInitIso S).hom_inv_id x
    exact h1.trans ((congrArg (uBar S.functor) h3.symm).trans h2)
  have h_poly_le : ∀ (s t : PFunctor.M S.toPFunctor),
      (omegaLimitCutSystem S.functor pH).le ((polyTermIso S).hom s) ((polyTermIso S).hom t) ↔
        (treeCutSystem S ceP).le s t := by
    intro s t
    simp only [CutSystem.le_iff, omegaLimitCutSystem_cut, treeCutSystem_cut]
    constructor
    · rintro (h | ⟨n, hn⟩)
      · exact Or.inl ((polyTermIso S).toEquiv.injective h)
      · refine Or.inr ⟨n, (polyTermIso S).toEquiv.injective ?_⟩
        exact hn.trans (poly_cutOp_eq_cutM S ceP n t)
    · rintro (rfl | ⟨n, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨n, (poly_cutOp_eq_cutM S ceP n t).symm⟩
  have h_le_iff : ∀ (x : initialOmegaColimit S.functor) (y : PFunctor.M S.toPFunctor),
      (termCoalgPartialOrder S.functor pH).le (initToTerm S.functor x)
        ((polyTermCoalgIso S).hom y) ↔
      (treeCutSystem S ceP).le (embedW S (toW x)) y := by
    intro x y
    change (omegaLimitCutSystem S.functor pH).le (termEmbed S.functor (initToTerm S.functor x))
        (termEmbed S.functor ((polyTermCoalgIso S).hom y)) ↔ _
    have hy : termEmbed S.functor ((polyTermCoalgIso S).hom y) = (polyTermIso S).hom y :=
      type_congr_hom' (polyTermCoalgIso_hom_comp_termEmbed S) y
    rw [h_embed_init x, hy]
    exact h_poly_le (embedW S (toW x)) y
  have h_le_init_iff : ∀ (x y : initialOmegaColimit S.functor),
      (termCoalgPartialOrder S.functor pH).le (initToTerm S.functor x) (initToTerm S.functor y) ↔
      (treeCutSystem S ceP).le (embedW S (toW x)) (embedW S (toW y)) := by
    intro x y
    change (omegaLimitCutSystem S.functor pH).le (termEmbed S.functor (initToTerm S.functor x))
        (termEmbed S.functor (initToTerm S.functor y)) ↔ _
    rw [h_embed_init x, h_embed_init y]
    exact h_poly_le (embedW S (toW x)) (embedW S (toW y))
  have hSP_head : (PFunctor.M.dest (embedW S ceTreeSP)).1 = ceA1 := by
    have hembSP := embedW_mk def6_1CounterexampleSig ceA1 (fun _ : Fin 1 ↦ ceTreeP)
    exact (congrArg (fun z ↦ (PFunctor.M.dest z).1) hembSP).trans
      (congrArg Sigma.fst (PFunctor.M.dest_mk _))
  constructor
  · rw [h_le_init_iff, hL2_1, hL3_1]
    refine ce_not_le_of_left_p_and_left_sigma (embedW S ceTreeSP) (embedW S (ceTreeS ceTreeSP))
      hSP_head (embedW S (ceTreeTau ceTreeSP (ceTreeS ceTreeSP))) ?_
    have hembT := embedW_mk def6_1CounterexampleSig ceA2
      (fun j : Fin 2 ↦ if j.val = 0 then ceTreeSP else ceTreeS ceTreeSP)
    refine (congrArg PFunctor.M.dest hembT).trans ((PFunctor.M.dest_mk _).trans ?_)
    congr 1; funext j; split_ifs <;> rfl
  · let sInf : PFunctor.M S.toPFunctor :=
      PFunctor.M.corec (F := S.toPFunctor) (fun _ : PUnit.{1} ↦ ⟨ceA1, fun _ ↦ PUnit.unit⟩)
        PUnit.unit
    let s1 : PFunctor.M S.toPFunctor :=
      PFunctor.M.mk ⟨ceA2, fun j ↦ if j.val = 0 then embedW S ceTreeSP else sInf⟩
    let sFun : Fin 3 ⟶ PFunctor.M S.toPFunctor := ↾fun i ↦
      match i with
      | ⟨0, _⟩ => embedW S ceTreeSP
      | ⟨1, _⟩ => s1
      | ⟨2, _⟩ => sInf
    have hsol_eq : sol = sFun ≫ (polyTermCoalgIso S).hom := by
      symm
      apply (terminalCoalgAsAlg_isCompletelyIterative S.functor).sol_unique e
        (sol := sFun ≫ (polyTermCoalgIso S).hom)
      refine (isSolution_iff e _).mpr ?_
      have halg : ∀ (t : PFunctor.M S.toPFunctor),
          (polyTermCoalgIso S).hom t =
            stepOmegaOmega S.functor
              (S.functor.map (polyTermCoalgIso S).hom (PFunctor.M.dest t)) := by
        intro t
        have h1 := type_congr_hom' (polyTermCoalgIso_hom_isCoalgHom S) t
        have h2 := type_congr_hom' (terminalCoalgStr_comp_stepOmegaOmega S.functor)
          ((polyTermCoalgIso S).hom t)
        change stepOmegaOmega S.functor (terminalCoalgStr S.functor ((polyTermCoalgIso S).hom t)) =
          (polyTermCoalgIso S).hom t at h2
        rw [← h2]
        exact congrArg (stepOmegaOmega S.functor) h1
      intro i
      match i with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ =>
        change (polyTermCoalgIso S).hom s1 =
          stepOmegaOmega S.functor (S.functor.map (sFun ≫ (polyTermCoalgIso S).hom)
            ⟨ceA2, fun j ↦ if j.val = 0 then ⟨0, by decide⟩ else ⟨2, by decide⟩⟩)
        rw [halg s1]
        congr 1
        rw [PFunctor.M.dest_mk]
        change PFunctor.Obj.mk ceA2 (fun j ↦ (polyTermCoalgIso S).hom
            (if j.val = 0 then embedW S ceTreeSP else sInf)) =
          PFunctor.Obj.mk ceA2 (fun j ↦ (polyTermCoalgIso S).hom
            (sFun (if j.val = 0 then ⟨0, by decide⟩ else ⟨2, by decide⟩)))
        congr 1; funext j; split_ifs <;> rfl
      | ⟨2, _⟩ =>
        change (polyTermCoalgIso S).hom sInf =
          stepOmegaOmega S.functor (S.functor.map (sFun ≫ (polyTermCoalgIso S).hom)
            ⟨ceA1, fun _ ↦ ⟨2, by decide⟩⟩)
        rw [halg sInf]
        congr 1
    have hsol1 : sol ⟨1, by decide⟩ = (polyTermCoalgIso S).hom s1 :=
      type_congr_hom' hsol_eq ⟨1, by decide⟩
    change ¬ (termCoalgPartialOrder S.functor pH).le (initToTerm S.functor (L 2 ⟨1, by decide⟩))
      (sol ⟨1, by decide⟩)
    rw [hsol1, h_le_iff, hL2_1]
    exact ce_not_le_of_left_p_and_left_sigma (embedW S ceTreeSP) sInf
      hSP_head s1 (PFunctor.M.dest_mk _)

/-! ## Definition 6.4 & Corollary 6.5: approximate coalgebra homomorphisms -/

/-- Definition 6.4 (`\label{D:hom}`, `main.tex:1093–1098`): the `n`-th approximate homomorphism
`h_n : C.V ⟶ μ F` of an `F`-coalgebra `C`. -/
noncomputable def approxHom (F : Type u ⥤ Type u) [PreservesFilteredColimits F]
    (p : F.obj PEmpty) (C : Endofunctor.Coalgebra F) : ℕ → (C.V ⟶ initialOmegaColimit F)
  | 0 => ↾fun _ ↦ initBot F p
  | n + 1 => C.str ≫ F.map (approxHom F p C n) ≫ initialOmegaStr F

/-- The recursive equation `e_C : C.V ⟶ F(C.V) + ν F` associated to an `F`-coalgebra `C`
(`main.tex:1106–1108`). -/
abbrev coalgEquation (F : Type u ⥤ Type u) (C : Endofunctor.Coalgebra F) :
    RecursiveEquation F (terminalCoalgAsAlg F) where
  vars := C.V
  eq := C.str ≫ (↾Sum.inl)

theorem approxHom_eq_approxSol (F : Type u ⥤ Type u) [PreservesFilteredColimits F]
    (p : F.obj PEmpty) (C : Endofunctor.Coalgebra F) :
    ∀ n : ℕ, approxHom F p C n = approxSol F p (coalgEquation F C) n
  | 0 => rfl
  | n + 1 => by
    have ih := approxHom_eq_approxSol F p C n
    apply ConcreteCategory.ext_apply
    intro x
    have hstep := approxSol_succ F p (coalgEquation F C) n x
    change initialOmegaStr F (F.map (approxHom F p C n) (C.str x)) =
      approxSol F p (coalgEquation F C) (n + 1) x
    rw [hstep]
    change initialOmegaStr F (F.map (approxHom F p C n) (C.str x)) =
      initialOmegaStr F (F.map (approxSol F p (coalgEquation F C) n) (C.str x))
    exact congrArg (fun g ↦ initialOmegaStr F (F.map g (C.str x))) ih

theorem coalgToTerm_eq_sol (F : Type u ⥤ Type u) [PreservesFilteredColimits F]
    (C : Endofunctor.Coalgebra F) :
    ((isTerminal_terminalCoalg F).from C).f =
      (terminalCoalgAsAlg_isCompletelyIterative F).sol (coalgEquation F C) := by
  let h := (isTerminal_terminalCoalg F).from C
  let hf : (coalgEquation F C).vars ⟶ (terminalCoalgAsAlg F).a := h.f
  apply (terminalCoalgAsAlg_isCompletelyIterative F).sol_unique (coalgEquation F C) (sol := hf)
  rw [isSolution_iff]
  intro x
  have hco := type_congr_hom' h.h x
  have hinv := type_congr_hom' (terminalCoalgStr_comp_stepOmegaOmega F) (h.f x)
  change stepOmegaOmega F (terminalCoalgStr F (h.f x)) = h.f x at hinv
  change h.f x = stepOmegaOmega F (F.map h.f (C.str x))
  rw [← hinv]
  exact congrArg (stepOmegaOmega F) hco.symm

/-- Corollary 6.5(1) (`\label{P:hom}`, `main.tex:1100–1113`): the approximate homomorphisms
`(m ∘ h_n)` form a monotone `ω`-chain in `(ν F)^{C.V}`. -/
theorem approxHom_monotone (F : Type u ⥤ Type u) [PreservesFilteredColimits F]
    (p : F.obj PEmpty) (C : Endofunctor.Coalgebra F) :
    @Monotone ℕ (C.V → terminalCoalgCarrier F) _
      (@Pi.partialOrder C.V (fun _ ↦ terminalCoalgCarrier F)
        (fun _ ↦ termCoalgPartialOrder F p)).toPreorder
      (fun n x ↦ initToTerm F (approxHom F p C n x)) := by
  have hfun : (fun n (x : C.V) ↦ initToTerm F (approxHom F p C n x)) =
      (fun n (x : (coalgEquation F C).vars) ↦
        initToTerm F (approxSol F p (coalgEquation F C) n x)) := by
    funext n x
    exact congrArg (initToTerm F) (type_congr_hom' (approxHom_eq_approxSol F p C n) x)
  rw [hfun]
  exact approxSol_monotone F p (coalgEquation F C)

/-- Corollary 6.5(2) (`\label{P:hom}`, `main.tex:1100–1113`): for every `F`-coalgebra `C`, the
unique coalgebra homomorphism `C ⟶ ν F` is the pointwise join of the `ω`-chain `(m ∘ h_n)` of
approximate homomorphisms in `(ν F)^{C.V}`. -/
theorem isLUB_approxHom (F : Type u ⥤ Type u) [PreservesFilteredColimits F]
    (p : F.obj PEmpty) (C : Endofunctor.Coalgebra F) :
    @IsLUB (C.V → terminalCoalgCarrier F)
      (@Pi.partialOrder C.V (fun _ ↦ terminalCoalgCarrier F)
        (fun _ ↦ termCoalgPartialOrder F p)).toLE
      (Set.range (fun n (x : C.V) ↦ initToTerm F (approxHom F p C n x)))
      (fun x ↦ ((isTerminal_terminalCoalg F).from C).f x) := by
  have hfun : (fun n (x : C.V) ↦ initToTerm F (approxHom F p C n x)) =
      (fun n (x : (coalgEquation F C).vars) ↦
        initToTerm F (approxSol F p (coalgEquation F C) n x)) := by
    funext n x
    exact congrArg (initToTerm F) (type_congr_hom' (approxHom_eq_approxSol F p C n) x)
  have hsol : (fun x : C.V ↦ ((isTerminal_terminalCoalg F).from C).f x) =
      (fun x : (coalgEquation F C).vars ↦
        (terminalCoalgAsAlg_isCompletelyIterative F).sol (coalgEquation F C) x) := by
    funext x
    exact type_congr_hom' (coalgToTerm_eq_sol F C) x
  rw [hfun, hsol]
  exact isLUB_approxSol F p (coalgEquation F C)

/-! ## Corollary 6.6: approximate solutions in free completely iterative algebras `Ψ Y` -/

/-- Lift a recursive equation in `PsiAlg F Y` to a recursive equation in
`terminalCoalgAsAlg (plusConst F Y)`. -/
abbrev RecursiveEquation.toPlusConst {F : Type u ⥤ Type u}
    {Y : Type u} (e : RecursiveEquation F (PsiAlg F Y)) :
    RecursiveEquation (plusConst F Y) (terminalCoalgAsAlg (plusConst F Y)) where
  vars := e.vars
  eq := e.eq ≫ (↾Sum.map Sum.inl id)

theorem isSolution_toPlusConst_iff {F : Type u ⥤ Type u}
    {Y : Type u} (e : RecursiveEquation F (PsiAlg F Y)) (sol : e.vars ⟶ Psi F Y) :
    IsSolution e.toPlusConst sol ↔ IsSolution e sol := by
  have h1 := isSolution_iff e.toPlusConst (sol : e.toPlusConst.vars ⟶
    (terminalCoalgAsAlg (plusConst F Y)).a)
  have h2 := isSolution_iff e sol
  refine h1.trans (Iff.trans ?_ h2.symm)
  constructor
  · intro h x
    have hx := h x
    cases he : e.eq x with
    | inl fy =>
      have hto : e.toPlusConst.eq x = Sum.inl (Sum.inl fy) := by
        change Sum.map Sum.inl id (e.eq x) = Sum.inl (Sum.inl fy)
        rw [he]; rfl
      rw [hto] at hx
      exact hx
    | inr z =>
      have hto : e.toPlusConst.eq x = Sum.inr z := by
        change Sum.map Sum.inl id (e.eq x) = Sum.inr z
        rw [he]; rfl
      rw [hto] at hx
      exact hx
  · intro h x
    have hx := h x
    cases he : e.eq x with
    | inl fy =>
      rw [he] at hx
      have hto : e.toPlusConst.eq x = Sum.inl (Sum.inl fy) := by
        change Sum.map Sum.inl id (e.eq x) = Sum.inl (Sum.inl fy)
        rw [he]; rfl
      rw [hto]
      exact hx
    | inr z =>
      rw [he] at hx
      have hto : e.toPlusConst.eq x = Sum.inr z := by
        change Sum.map Sum.inl id (e.eq x) = Sum.inr z
        rw [he]; rfl
      rw [hto]
      exact hx

/-- Approximate solutions `e†_k : X ⟶ Φ Y` in the free algebra `Φ Y` for a recursive equation
`e : X ⟶ F X + Ψ Y` in the free completely iterative algebra `Ψ Y` (Corollary 6.6,
`main.tex:1118–1123`). -/
noncomputable def approxSolPsi (F : Type u ⥤ Type u) [PreservesFilteredColimits F]
    (Y : Type u) (y₀ : Y) (e : RecursiveEquation F (PsiAlg F Y)) :
    ℕ → (e.vars ⟶ Phi F Y)
  | 0 => ↾fun _ ↦ initBot (plusConst F Y) (Sum.inr y₀)
  | k + 1 =>
      e.eq ≫
        (↾Sum.map (F.map (approxSolPsi F Y y₀ e k))
          (termCutToInit (plusConst F Y) (Sum.inr y₀) (k + 1))) ≫
        (↾Sum.elim (PhiAlg F Y).str id)

theorem approxSolPsi_eq_approxSol_toPlusConst (F : Type u ⥤ Type u) [PreservesFilteredColimits F]
    (Y : Type u) (y₀ : Y) (e : RecursiveEquation F (PsiAlg F Y)) :
    ∀ n : ℕ, approxSolPsi F Y y₀ e n = approxSol (plusConst F Y) (Sum.inr y₀) e.toPlusConst n
  | 0 => rfl
  | k + 1 => by
    let p : (plusConst F Y).obj PEmpty := Sum.inr y₀
    have ih := approxSolPsi_eq_approxSol_toPlusConst F Y y₀ e k
    apply ConcreteCategory.ext_apply
    intro x
    have hstep := approxSol_succ (plusConst F Y) p e.toPlusConst k x
    change Sum.elim (PhiAlg F Y).str id
        (Sum.map (F.map (approxSolPsi F Y y₀ e k))
          (termCutToInit (plusConst F Y) p (k + 1)) (e.eq x)) =
      approxSol (plusConst F Y) p e.toPlusConst (k + 1) x
    rw [hstep]
    cases he : e.eq x with
    | inl fy =>
      have hto : e.toPlusConst.eq x = Sum.inl (Sum.inl fy) := by
        change Sum.map Sum.inl id (e.eq x) = Sum.inl (Sum.inl fy)
        rw [he]; rfl
      rw [hto]
      change (PhiAlg F Y).str (F.map (approxSolPsi F Y y₀ e k) fy) =
        (PhiAlg F Y).str (F.map (approxSol (plusConst F Y) p e.toPlusConst k) fy)
      exact congrArg (fun g ↦ (PhiAlg F Y).str (F.map g fy)) ih
    | inr z =>
      have hto : e.toPlusConst.eq x = Sum.inr z := by
        change Sum.map Sum.inl id (e.eq x) = Sum.inr z
        rw [he]; rfl
      rw [hto]
      rfl

/-- Corollary 6.6(1) (`\label{C:appr}`, `main.tex:1118–1123`): for a finitary set functor `F`,
nonempty `Y` (`y₀ : Y`), and recursive equation `e : X ⟶ F X + Ψ Y`, the approximate solutions
form a monotone `ω`-chain in `(Ψ Y)^X`. -/
theorem approxSolPsi_monotone (F : Type u ⥤ Type u) [PreservesFilteredColimits F]
    (Y : Type u) (y₀ : Y) (e : RecursiveEquation F (PsiAlg F Y)) :
    @Monotone ℕ (e.vars → Psi F Y) _
      (@Pi.partialOrder e.vars (fun _ ↦ Psi F Y)
        (fun _ ↦ PsiPartialOrder F Y (Sum.inr y₀))).toPreorder
      (fun n x ↦ initToTerm (plusConst F Y) (approxSolPsi F Y y₀ e n x)) := by
  have hfun : (fun n (x : e.vars) ↦ initToTerm (plusConst F Y) (approxSolPsi F Y y₀ e n x)) =
      (fun n (x : e.toPlusConst.vars) ↦
        initToTerm (plusConst F Y) (approxSol (plusConst F Y) (Sum.inr y₀) e.toPlusConst n x)) := by
    funext n x
    exact congrArg (initToTerm (plusConst F Y))
      (type_congr_hom' (approxSolPsi_eq_approxSol_toPlusConst F Y y₀ e n) x)
  rw [hfun]
  exact approxSol_monotone (plusConst F Y) (Sum.inr y₀) e.toPlusConst

/-- Corollary 6.6(2) (`\label{C:appr}`, `main.tex:1118–1123`): for every finitary set functor `F`,
nonempty `Y` (`y₀ : Y`), and recursive equation `e : X ⟶ F X + Ψ Y`, the unique solution `e†` in
`Ψ Y` is the pointwise join of the `ω`-chain of approximate solutions in `Φ Y`. -/
theorem isLUB_approxSolPsi (F : Type u ⥤ Type u) [PreservesFilteredColimits F]
    (Y : Type u) (y₀ : Y) (e : RecursiveEquation F (PsiAlg F Y)) :
    @IsLUB (e.vars → Psi F Y)
      (@Pi.partialOrder e.vars (fun _ ↦ Psi F Y)
        (fun _ ↦ PsiPartialOrder F Y (Sum.inr y₀))).toLE
      (Set.range (fun n (x : e.vars) ↦ initToTerm (plusConst F Y) (approxSolPsi F Y y₀ e n x)))
      (fun x ↦ (PsiAlg_isCompletelyIterative F Y).sol e x) := by
  have hsol_eq : (PsiAlg_isCompletelyIterative F Y).sol e =
      (terminalCoalgAsAlg_isCompletelyIterative (plusConst F Y)).sol e.toPlusConst := by
    apply (terminalCoalgAsAlg_isCompletelyIterative (plusConst F Y)).sol_unique e.toPlusConst
    exact (isSolution_toPlusConst_iff e _).mpr ((PsiAlg_isCompletelyIterative F Y).isSolution_sol e)
  have hfun : (fun n (x : e.vars) ↦ initToTerm (plusConst F Y) (approxSolPsi F Y y₀ e n x)) =
      (fun n (x : e.toPlusConst.vars) ↦
        initToTerm (plusConst F Y) (approxSol (plusConst F Y) (Sum.inr y₀) e.toPlusConst n x)) := by
    funext n x
    exact congrArg (initToTerm (plusConst F Y))
      (type_congr_hom' (approxSolPsi_eq_approxSol_toPlusConst F Y y₀ e n) x)
  have hsol : (fun x : e.vars ↦ (PsiAlg_isCompletelyIterative F Y).sol e x) =
      (fun x : e.toPlusConst.vars ↦
        (terminalCoalgAsAlg_isCompletelyIterative (plusConst F Y)).sol e.toPlusConst x) := by
    funext x
    exact type_congr_hom' hsol_eq x
  rw [hfun, hsol]
  exact isLUB_approxSol (plusConst F Y) (Sum.inr y₀) e.toPlusConst

end Papers.arxiv_1906_11166
