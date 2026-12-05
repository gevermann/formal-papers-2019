module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stasys Jukna and Andrzej Lingas, "Lower Bounds
   for DeMorgan Circuits of Bounded Negation Width", lipics-stacs-2019-41, DOI:
   https://doi.org/10.4230/LIPIcs.STACS.2019.41. Original paper copyright (c) Stasys Jukna and
   Andrzej Lingas, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.lipics_stacs_2019_41.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Balancing Formulas Preserving Negation Width (Section 5)

This module formalizes Section 5 of Jukna and Lingas (STACS 2019):

- **Lemma 5.1**: Every constant-free monotone formula `F` of leaf size `s ≥ 1` has an equivalent
  constant-free monotone formula `F'` of depth at most `3 * ⌊log₂ s⌋ ≤ 3 * log₂ s` such that
  `T(F) ⊆ T(F')` (every term syntactically produced by `F` is also produced by `F'`).
- **Theorem 1.9**: Every constant-free DeMorgan formula `G` of leaf size `s ≥ 1` and negation
  width `w` computing a monotone Boolean function `f` has an equivalent constant-free DeMorgan
  formula `G'` of depth at most `3 * log₂ s` and the same negation width `w`.
-/

public section

namespace Papers.lipics_stacs_2019_41

open Cslib Cslib.Circuits

/-! ### Constant-Free Formulas and Monotone Terms -/

/-- A formula over `Monotone.signature` is constant-free if it uses only `.and` and `.or` gates
(no `.const` gates). -/
inductive FormulaIsConstFree {m : ℕ} : Formula Monotone.signature m → Prop
  | input (i : Fin m) : FormulaIsConstFree (.input i)
  | and {args : Fin 2 → Formula Monotone.signature m} :
      FormulaIsConstFree (args 0) → FormulaIsConstFree (args 1) →
      FormulaIsConstFree (.gate .and args)
  | or {args : Fin 2 → Formula Monotone.signature m} :
      FormulaIsConstFree (args 0) → FormulaIsConstFree (args 1) →
      FormulaIsConstFree (.gate .or args)

/-- Internal constant-free monotone formula tree over `m` variables. -/
private inductive CFMonFormula (m : ℕ) where
  | input (i : Fin m)
  | and (l r : CFMonFormula m)
  | or (l r : CFMonFormula m)

namespace CFMonFormula

variable {m : ℕ}

private def leafSize : CFMonFormula m → ℕ
  | .input _ => 1
  | .and l r => l.leafSize + r.leafSize
  | .or l r => l.leafSize + r.leafSize

private theorem leafSize_pos (F : CFMonFormula m) : 1 ≤ F.leafSize := by
  induction F with
  | input _ => exact le_rfl
  | and _ _ ihl ihr => simp only [leafSize]; omega
  | or _ _ ihl ihr => simp only [leafSize]; omega

private def depth : CFMonFormula m → ℕ
  | .input _ => 0
  | .and l r => max l.depth r.depth + 1
  | .or l r => max l.depth r.depth + 1

private def eval (F : CFMonFormula m) (x : BitString m) : Bool :=
  match F with
  | .input i => x i
  | .and l r => l.eval x && r.eval x
  | .or l r => l.eval x || r.eval x

private theorem eval_mono (F : CFMonFormula m) : Monotone F.eval := by
  intro x y hxy
  induction F with
  | input i => exact hxy i
  | and l r ihl ihr =>
    simp only [eval]
    cases hl : l.eval x <;> cases hr : r.eval x <;>
      cases hly : l.eval y <;> cases hry : r.eval y <;> simp_all
  | or l r ihl ihr =>
    simp only [eval]
    cases hl : l.eval x <;> cases hr : r.eval x <;>
      cases hly : l.eval y <;> cases hry : r.eval y <;> simp_all

/-- Set of positive terms (subsets of `Fin m`) syntactically produced by `F`. -/
private def posTerms : CFMonFormula m → Finset (Finset (Fin m))
  | .input i => {{i}}
  | .and l r => l.posTerms.biUnion fun s => r.posTerms.image fun t => s ∪ t
  | .or l r => l.posTerms ∪ r.posTerms

/-- Pairwise union product of sets of variable subsets. -/
private def setMul (A B : Finset (Finset (Fin m))) : Finset (Finset (Fin m)) :=
  A.biUnion fun s => B.image fun t => s ∪ t

private theorem mem_setMul {A B : Finset (Finset (Fin m))} {u : Finset (Fin m)} :
    u ∈ setMul A B ↔ ∃ s ∈ A, ∃ t ∈ B, s ∪ t = u := by
  simp [setMul]

private theorem setMul_mono {A₁ A₂ B₁ B₂ : Finset (Finset (Fin m))}
    (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂) : setMul A₁ B₁ ⊆ setMul A₂ B₂ := by
  intro u hu
  obtain ⟨s, hs, t, ht, rfl⟩ := mem_setMul.mp hu
  exact mem_setMul.mpr ⟨s, hA hs, t, hB ht, rfl⟩

private theorem setMul_union_left (A₁ A₂ B : Finset (Finset (Fin m))) :
    setMul (A₁ ∪ A₂) B = setMul A₁ B ∪ setMul A₂ B := by
  ext u
  simp only [mem_setMul, Finset.mem_union]
  constructor
  · rintro ⟨s, h1 | h2, t, ht, rfl⟩
    · exact Or.inl ⟨s, h1, t, ht, rfl⟩
    · exact Or.inr ⟨s, h2, t, ht, rfl⟩
  · rintro (⟨s, h1, t, ht, rfl⟩ | ⟨s, h2, t, ht, rfl⟩)
    · exact ⟨s, Or.inl h1, t, ht, rfl⟩
    · exact ⟨s, Or.inr h2, t, ht, rfl⟩

private theorem setMul_union_right (A B₁ B₂ : Finset (Finset (Fin m))) :
    setMul A (B₁ ∪ B₂) = setMul A B₁ ∪ setMul A B₂ := by
  ext u
  simp only [mem_setMul, Finset.mem_union]
  constructor
  · rintro ⟨s, hs, t, h1 | h2, rfl⟩
    · exact Or.inl ⟨s, hs, t, h1, rfl⟩
    · exact Or.inr ⟨s, hs, t, h2, rfl⟩
  · rintro (⟨s, hs, t, h1, rfl⟩ | ⟨s, hs, t, h2, rfl⟩)
    · exact ⟨s, hs, t, Or.inl h1, rfl⟩
    · exact ⟨s, hs, t, Or.inr h2, rfl⟩

private theorem setMul_assoc (A B C : Finset (Finset (Fin m))) :
    setMul (setMul A B) C = setMul A (setMul B C) := by
  ext u
  simp only [mem_setMul]
  constructor
  · rintro ⟨ab, ⟨a, ha, b, hb, rfl⟩, c, hc, rfl⟩
    exact ⟨a, ha, b ∪ c, ⟨b, hb, c, hc, rfl⟩, (Finset.union_assoc a b c).symm⟩
  · rintro ⟨a, ha, bc, ⟨b, hb, c, hc, rfl⟩, rfl⟩
    exact ⟨a ∪ b, ⟨a, ha, b, hb, rfl⟩, c, hc, Finset.union_assoc a b c⟩

private theorem setMul_comm (A B : Finset (Finset (Fin m))) :
    setMul A B = setMul B A := by
  ext u
  simp only [mem_setMul]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨b, hb, a, ha, Finset.union_comm b a⟩
  · rintro ⟨b, hb, a, ha, rfl⟩
    exact ⟨a, ha, b, hb, Finset.union_comm a b⟩

private theorem setMul_singleton_empty_left (A : Finset (Finset (Fin m))) :
    setMul {∅} A = A := by
  ext u
  simp [mem_setMul]

private theorem setMul_singleton_empty_right (A : Finset (Finset (Fin m))) :
    setMul A {∅} = A := by
  ext u
  simp [mem_setMul]

private theorem setMul_empty_left (A : Finset (Finset (Fin m))) :
    setMul ∅ A = ∅ := by
  ext u
  simp [mem_setMul]

private theorem setMul_empty_right (A : Finset (Finset (Fin m))) :
    setMul A ∅ = ∅ := by
  ext u
  simp [mem_setMul]

/-- Embed a `CFMonFormula m` into `Formula Monotone.signature m`. -/
private def toFormula : CFMonFormula m → Formula Monotone.signature m
  | .input i => .input i
  | .and l r => Monotone.and l.toFormula r.toFormula
  | .or l r => Monotone.or l.toFormula r.toFormula

private theorem toFormula_isConstFree (F : CFMonFormula m) : FormulaIsConstFree F.toFormula := by
  induction F with
  | input i => exact .input i
  | and l r ihl ihr => exact .and ihl ihr
  | or l r ihl ihr => exact .or ihl ihr

private theorem toFormula_leafSize (F : CFMonFormula m) : F.toFormula.leafSize = F.leafSize := by
  induction F with
  | input i => rfl
  | and l r ihl ihr =>
    simp [toFormula, Monotone.and, Fin.sum_univ_two, leafSize, ihl, ihr]
  | or l r ihl ihr =>
    simp [toFormula, Monotone.or, Fin.sum_univ_two, leafSize, ihl, ihr]

private theorem sup_univ_fin_two (g : Fin 2 → ℕ) :
    (Finset.univ : Finset (Fin 2)).sup g = max (g 0) (g 1) := by
  apply le_antisymm
  · refine Finset.sup_le fun j _ => ?_
    fin_cases j
    · exact le_max_left _ _
    · exact le_max_right _ _
  · exact max_le (Finset.le_sup (f := g) (Finset.mem_univ 0))
      (Finset.le_sup (f := g) (Finset.mem_univ 1))

private theorem toFormula_depth (F : CFMonFormula m) : F.toFormula.depth = F.depth := by
  induction F with
  | input i => rfl
  | and l r ihl ihr =>
    simp only [toFormula, Monotone.and, depth, Formula.depth_gate]
    rw [sup_univ_fin_two]
    simp [ihl, ihr]
  | or l r ihl ihr =>
    simp only [toFormula, Monotone.or, depth, Formula.depth_gate]
    rw [sup_univ_fin_two]
    simp [ihl, ihr]

private theorem toFormula_eval (F : CFMonFormula m) (x : BitString m) :
    F.toFormula.eval Monotone.interpretation x = F.eval x := by
  induction F with
  | input i => rfl
  | and l r ihl ihr => simp [toFormula, eval, ihl, ihr]
  | or l r ihl ihr => simp [toFormula, eval, ihl, ihr]

private theorem not_constFree_const {b : Bool}
    {args : Fin (Monotone.signature.Arity (.const b)) → Formula Monotone.signature m}
    (h : FormulaIsConstFree (.gate (.const b) args)) : False := by
  cases h

private theorem constFree_and_args
    {args : Fin (Monotone.signature.Arity .and) → Formula Monotone.signature m}
    (h : FormulaIsConstFree (.gate .and args)) :
    FormulaIsConstFree (args 0) ∧ FormulaIsConstFree (args 1) := by
  cases h with
  | and h0 h1 => exact ⟨h0, h1⟩

private theorem constFree_or_args
    {args : Fin (Monotone.signature.Arity .or) → Formula Monotone.signature m}
    (h : FormulaIsConstFree (.gate .or args)) :
    FormulaIsConstFree (args 0) ∧ FormulaIsConstFree (args 1) := by
  cases h with
  | or h0 h1 => exact ⟨h0, h1⟩

/-- Convert a constant-free `Formula Monotone.signature m` into `CFMonFormula m`. -/
private def ofFormula : (F : Formula Monotone.signature m) → FormulaIsConstFree F →
    CFMonFormula m
  | .input i, _ => .input i
  | .gate (.const _) _, h => (not_constFree_const h).elim
  | .gate .and args, h =>
    .and (ofFormula (args 0) (constFree_and_args h).1)
      (ofFormula (args 1) (constFree_and_args h).2)
  | .gate .or args, h =>
    .or (ofFormula (args 0) (constFree_or_args h).1)
      (ofFormula (args 1) (constFree_or_args h).2)

private theorem toFormula_ofFormula (F : Formula Monotone.signature m) (hF : FormulaIsConstFree F) :
    (ofFormula F hF).toFormula = F := by
  induction F with
  | input i => rfl
  | gate op args ih =>
    cases op with
    | const b => exact (not_constFree_const hF).elim
    | and =>
      simp only [ofFormula, toFormula, Monotone.and]
      congr 1
      funext j
      fin_cases j
      · exact ih 0 (constFree_and_args hF).1
      · exact ih 1 (constFree_and_args hF).2
    | or =>
      simp only [ofFormula, toFormula, Monotone.or]
      congr 1
      funext j
      fin_cases j
      · exact ih 0 (constFree_or_args hF).1
      · exact ih 1 (constFree_or_args hF).2

/-- Convert a subset of `Fin (n + n)` (literals) into a `Term n`. -/
private def subsetToTerm {n : ℕ} (s : Finset (Fin (n + n))) : Term n where
  pos := Finset.univ.filter fun i : Fin n => Fin.castAdd n i ∈ s
  neg := Finset.univ.filter fun i : Fin n => Fin.natAdd n i ∈ s

private theorem subsetToTerm_union {n : ℕ} (s t : Finset (Fin (n + n))) :
    subsetToTerm (s ∪ t) = (subsetToTerm s).mul (subsetToTerm t) := by
  ext i <;> simp [subsetToTerm, Term.mul_pos, Term.mul_neg]

private theorem subsetToTerm_posLit {n : ℕ} (i : Fin n) :
    subsetToTerm ({Fin.castAdd n i} : Finset (Fin (n + n))) = Term.posLit i := by
  ext j
  · simp [subsetToTerm, Term.posLit_pos]
  · simp only [subsetToTerm, Term.posLit_neg, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton, Finset.notMem_empty, iff_false]
    intro h
    have hval := congrArg Fin.val h
    simp only [Fin.val_natAdd, Fin.val_castAdd] at hval
    omega

private theorem subsetToTerm_negLit {n : ℕ} (i : Fin n) :
    subsetToTerm ({Fin.natAdd n i} : Finset (Fin (n + n))) = Term.negLit i := by
  ext j
  · simp only [subsetToTerm, Term.negLit_pos, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton, Finset.notMem_empty, iff_false]
    intro h
    have hval := congrArg Fin.val h
    simp only [Fin.val_natAdd, Fin.val_castAdd] at hval
    omega
  · simp only [subsetToTerm, Term.negLit_neg, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    constructor
    · intro h
      have hval := congrArg Fin.val h
      simp only [Fin.val_natAdd] at hval
      exact Fin.ext (by omega)
    · rintro rfl; rfl

private theorem producedTerms_toFormula_deMorgan {n : ℕ} (F : CFMonFormula (n + n)) :
    DeMorganFormula.producedTerms F.toFormula = F.posTerms.image subsetToTerm := by
  induction F with
  | input k =>
    refine Fin.addCases (fun i => ?_) (fun i => ?_) k
    · simp [toFormula, DeMorganFormula.producedTerms_eq, literalTerms_castAdd, posTerms,
        subsetToTerm_posLit]
    · simp only [toFormula, DeMorganFormula.producedTerms_eq, Formula.eval_input,
        literalTerms_natAdd, posTerms, Finset.image_singleton, subsetToTerm_negLit]
  | and l r ihl ihr =>
    ext t
    simp only [toFormula, Monotone.and, DeMorganFormula.producedTerms_eq, Formula.eval_gate,
      termInterpretation_and, Matrix.cons_val_zero, Matrix.cons_val_one, mem_termMul,
      posTerms, Finset.mem_image, Finset.mem_biUnion]
    rw [show l.toFormula.eval (termInterpretation n) (literalTerms n) =
        l.posTerms.image subsetToTerm from ihl,
      show r.toFormula.eval (termInterpretation n) (literalTerms n) =
        r.posTerms.image subsetToTerm from ihr]
    constructor
    · rintro ⟨t₁, ht₁, t₂, ht₂, rfl⟩
      obtain ⟨s₁, hs₁, rfl⟩ := Finset.mem_image.mp ht₁
      obtain ⟨s₂, hs₂, rfl⟩ := Finset.mem_image.mp ht₂
      exact ⟨s₁ ∪ s₂, ⟨s₁, hs₁, s₂, hs₂, rfl⟩, subsetToTerm_union s₁ s₂⟩
    · rintro ⟨u, ⟨s₁, hs₁, s₂, hs₂, rfl⟩, rfl⟩
      exact ⟨subsetToTerm s₁, Finset.mem_image.mpr ⟨s₁, hs₁, rfl⟩,
             subsetToTerm s₂, Finset.mem_image.mpr ⟨s₂, hs₂, rfl⟩,
             (subsetToTerm_union s₁ s₂).symm⟩
  | or l r ihl ihr =>
    simp only [toFormula, Monotone.or, DeMorganFormula.producedTerms_eq, Formula.eval_gate,
      termInterpretation_or, Matrix.cons_val_zero, Matrix.cons_val_one, posTerms,
      Finset.image_union]
    rw [show l.toFormula.eval (termInterpretation n) (literalTerms n) =
        l.posTerms.image subsetToTerm from ihl,
      show r.toFormula.eval (termInterpretation n) (literalTerms n) =
        r.posTerms.image subsetToTerm from ihr]

private theorem producedTerms_toFormula_monotone {n : ℕ} (F : CFMonFormula n) :
    F.toFormula.eval (termInterpretation n) (posLiteralTerms n) =
      F.posTerms.image Term.ofPos := by
  induction F with
  | input i =>
    have hlit : Term.posLit i = Term.ofPos {i} := by
      ext j <;> simp [Term.posLit_pos, Term.posLit_neg, Term.ofPos_pos, Term.ofPos_neg]
    simp [toFormula, posLiteralTerms_apply, posTerms, hlit]
  | and l r ihl ihr =>
    ext t
    simp only [toFormula, Monotone.and, Formula.eval_gate, termInterpretation_and,
      Matrix.cons_val_zero, Matrix.cons_val_one, mem_termMul, posTerms, Finset.mem_image,
      Finset.mem_biUnion, ihl, ihr]
    have hmul : ∀ s₁ s₂ : Finset (Fin n),
        (Term.ofPos s₁).mul (Term.ofPos s₂) = Term.ofPos (s₁ ∪ s₂) :=
      fun s₁ s₂ => by
        ext j <;> simp [Term.mul_pos, Term.mul_neg, Term.ofPos_pos, Term.ofPos_neg]
    constructor
    · rintro ⟨t₁, ⟨s₁, hs₁, rfl⟩, t₂, ⟨s₂, hs₂, rfl⟩, rfl⟩
      exact ⟨s₁ ∪ s₂, ⟨s₁, hs₁, s₂, hs₂, rfl⟩, (hmul s₁ s₂).symm⟩
    · rintro ⟨u, ⟨s₁, hs₁, s₂, hs₂, rfl⟩, rfl⟩
      exact ⟨Term.ofPos s₁, ⟨s₁, hs₁, rfl⟩, Term.ofPos s₂, ⟨s₂, hs₂, rfl⟩, hmul s₁ s₂⟩
  | or l r ihl ihr =>
    simp only [toFormula, Monotone.or, Formula.eval_gate, termInterpretation_or,
      Matrix.cons_val_zero, Matrix.cons_val_one, posTerms, Finset.image_union, ihl, ihr]

/-! ### Single-Hole Contexts and Balanced Splitting -/

/-- A single-hole monotone formula context (outside-in). -/
private inductive CFContext (m : ℕ) where
  | hole
  | andL (ctx : CFContext m) (r : CFMonFormula m)
  | andR (l : CFMonFormula m) (ctx : CFContext m)
  | orL (ctx : CFContext m) (r : CFMonFormula m)
  | orR (l : CFMonFormula m) (ctx : CFContext m)

private def CFContext.plug {m : ℕ} : CFContext m → CFMonFormula m → CFMonFormula m
  | .hole, H => H
  | .andL ctx r, H => (ctx.plug H).and r
  | .andR l ctx, H => l.and (ctx.plug H)
  | .orL ctx r, H => (ctx.plug H).or r
  | .orR l ctx, H => l.or (ctx.plug H)

private def CFContext.leafSize {m : ℕ} : CFContext m → ℕ
  | .hole => 0
  | .andL ctx r => ctx.leafSize + r.leafSize
  | .andR l ctx => l.leafSize + ctx.leafSize
  | .orL ctx r => ctx.leafSize + r.leafSize
  | .orR l ctx => l.leafSize + ctx.leafSize

private theorem CFContext.leafSize_plug {m : ℕ} (ctx : CFContext m) (H : CFMonFormula m) :
    (ctx.plug H).leafSize = ctx.leafSize + H.leafSize := by
  induction ctx with
  | hole => simp [plug, leafSize]
  | andL ctx r ih => simp [plug, leafSize, CFMonFormula.leafSize, ih]; omega
  | andR l ctx ih => simp [plug, leafSize, CFMonFormula.leafSize, ih]; omega
  | orL ctx r ih => simp [plug, leafSize, CFMonFormula.leafSize, ih]; omega
  | orR l ctx ih => simp [plug, leafSize, CFMonFormula.leafSize, ih]; omega

private def CFContext.evalAt {m : ℕ} (ctx : CFContext m) (b : Bool) (x : BitString m) : Bool :=
  match ctx with
  | .hole => b
  | .andL ctx r => ctx.evalAt b x && r.eval x
  | .andR l ctx => l.eval x && ctx.evalAt b x
  | .orL ctx r => ctx.evalAt b x || r.eval x
  | .orR l ctx => l.eval x || ctx.evalAt b x

private theorem CFContext.eval_plug {m : ℕ} (ctx : CFContext m) (H : CFMonFormula m)
    (x : BitString m) :
    (ctx.plug H).eval x = ((H.eval x && ctx.evalAt true x) || ctx.evalAt false x) := by
  induction ctx with
  | hole =>
    simp only [plug, evalAt]
    cases H.eval x <;> rfl
  | andL ctx r ih =>
    simp only [plug, eval, evalAt, ih]
    cases H.eval x <;> cases ctx.evalAt true x <;> cases ctx.evalAt false x <;> cases r.eval x <;>
      rfl
  | andR l ctx ih =>
    simp only [plug, eval, evalAt, ih]
    cases H.eval x <;> cases ctx.evalAt true x <;> cases ctx.evalAt false x <;> cases l.eval x <;>
      rfl
  | orL ctx r ih =>
    simp only [plug, eval, evalAt, ih]
    cases H.eval x <;> cases ctx.evalAt true x <;> cases ctx.evalAt false x <;> cases r.eval x <;>
      rfl
  | orR l ctx ih =>
    simp only [plug, eval, evalAt, ih]
    cases H.eval x <;> cases ctx.evalAt true x <;> cases ctx.evalAt false x <;> cases l.eval x <;>
      rfl

/-- Term decomposition `(Q, R)` of `ctx`: `T(ctx.plug H) = (T(H) * Q) ∪ R`. -/
private def CFContext.termsQ {m : ℕ} : CFContext m → Finset (Finset (Fin m))
  | .hole => {∅}
  | .andL ctx r => setMul ctx.termsQ r.posTerms
  | .andR l ctx => setMul l.posTerms ctx.termsQ
  | .orL ctx _ => ctx.termsQ
  | .orR _ ctx => ctx.termsQ

private def CFContext.termsR {m : ℕ} : CFContext m → Finset (Finset (Fin m))
  | .hole => ∅
  | .andL ctx r => setMul ctx.termsR r.posTerms
  | .andR l ctx => setMul l.posTerms ctx.termsR
  | .orL ctx r => ctx.termsR ∪ r.posTerms
  | .orR l ctx => l.posTerms ∪ ctx.termsR

private theorem CFContext.posTerms_plug {m : ℕ} (ctx : CFContext m) (H : CFMonFormula m) :
    (ctx.plug H).posTerms = setMul H.posTerms ctx.termsQ ∪ ctx.termsR := by
  induction ctx with
  | hole =>
    simp [plug, termsQ, termsR, setMul_singleton_empty_right]
  | andL ctx r ih =>
    change setMul (ctx.plug H).posTerms r.posTerms = _
    rw [ih, setMul_union_left, setMul_assoc]
    rfl
  | andR l ctx ih =>
    change setMul l.posTerms (ctx.plug H).posTerms = _
    rw [ih, setMul_union_right, ← setMul_assoc, setMul_comm l.posTerms H.posTerms, setMul_assoc]
    rfl
  | orL ctx r ih =>
    change (ctx.plug H).posTerms ∪ r.posTerms = _
    rw [ih, Finset.union_assoc]
    rfl
  | orR l ctx ih =>
    change l.posTerms ∪ (ctx.plug H).posTerms = _
    rw [ih, Finset.union_left_comm]
    rfl

/-- Result of substituting a constant into a context and simplifying constants away. -/
private inductive SimpCF (m : ℕ) where
  | const (b : Bool)
  | form (F : CFMonFormula m)

private def SimpCF.eval {m : ℕ} : SimpCF m → BitString m → Bool
  | .const b, _ => b
  | .form F, x => F.eval x

private def SimpCF.posTerms {m : ℕ} : SimpCF m → Finset (Finset (Fin m))
  | .const false => ∅
  | .const true => {∅}
  | .form F => F.posTerms

private def SimpCF.leafSize {m : ℕ} : SimpCF m → ℕ
  | .const _ => 0
  | .form F => F.leafSize

private def CFContext.substConst {m : ℕ} : CFContext m → Bool → SimpCF m
  | .hole, b => .const b
  | .andL ctx r, b =>
    match ctx.substConst b with
    | .const false => .const false
    | .const true => .form r
    | .form f => .form (f.and r)
  | .andR l ctx, b =>
    match ctx.substConst b with
    | .const false => .const false
    | .const true => .form l
    | .form f => .form (l.and f)
  | .orL ctx r, b =>
    match ctx.substConst b with
    | .const true => .const true
    | .const false => .form r
    | .form f => .form (f.or r)
  | .orR l ctx, b =>
    match ctx.substConst b with
    | .const true => .const true
    | .const false => .form l
    | .form f => .form (l.or f)

private theorem CFContext.substConst_eval {m : ℕ} (ctx : CFContext m) (b : Bool)
    (x : BitString m) : (ctx.substConst b).eval x = ctx.evalAt b x := by
  induction ctx with
  | hole => rfl
  | andL ctx r ih =>
    simp only [substConst, evalAt]
    rw [← ih]
    cases ctx.substConst b with
    | const c => cases c <;> simp [SimpCF.eval]
    | form f => simp [SimpCF.eval, CFMonFormula.eval]
  | andR l ctx ih =>
    simp only [substConst, evalAt]
    rw [← ih]
    cases ctx.substConst b with
    | const c => cases c <;> simp [SimpCF.eval]
    | form f => simp [SimpCF.eval, CFMonFormula.eval]
  | orL ctx r ih =>
    simp only [substConst, evalAt]
    rw [← ih]
    cases ctx.substConst b with
    | const c => cases c <;> simp [SimpCF.eval]
    | form f => simp [SimpCF.eval, CFMonFormula.eval]
  | orR l ctx ih =>
    simp only [substConst, evalAt]
    rw [← ih]
    cases ctx.substConst b with
    | const c => cases c <;> simp [SimpCF.eval]
    | form f => simp [SimpCF.eval, CFMonFormula.eval]

private theorem CFContext.substConst_leafSize_le {m : ℕ} (ctx : CFContext m) (b : Bool) :
    (ctx.substConst b).leafSize ≤ ctx.leafSize := by
  induction ctx with
  | hole => exact le_rfl
  | andL ctx r ih =>
    simp only [substConst, leafSize]
    cases h : ctx.substConst b with
    | const c =>
      cases c <;> simp [SimpCF.leafSize]
    | form f =>
      rw [h] at ih
      simp only [SimpCF.leafSize, CFMonFormula.leafSize] at ih ⊢
      omega
  | andR l ctx ih =>
    simp only [substConst, leafSize]
    cases h : ctx.substConst b with
    | const c =>
      cases c <;> simp [SimpCF.leafSize]
    | form f =>
      rw [h] at ih
      simp only [SimpCF.leafSize, CFMonFormula.leafSize] at ih ⊢
      omega
  | orL ctx r ih =>
    simp only [substConst, leafSize]
    cases h : ctx.substConst b with
    | const c =>
      cases c <;> simp [SimpCF.leafSize]
    | form f =>
      rw [h] at ih
      simp only [SimpCF.leafSize, CFMonFormula.leafSize] at ih ⊢
      omega
  | orR l ctx ih =>
    simp only [substConst, leafSize]
    cases h : ctx.substConst b with
    | const c =>
      cases c <;> simp [SimpCF.leafSize]
    | form f =>
      rw [h] at ih
      simp only [SimpCF.leafSize, CFMonFormula.leafSize] at ih ⊢
      omega

private theorem CFContext.substConst_true_ne_false {m : ℕ} (ctx : CFContext m) :
    ctx.substConst true ≠ .const false := by
  induction ctx with
  | hole => intro h; cases h
  | andL ctx r ih =>
    simp only [substConst]
    cases h : ctx.substConst true with
    | const c =>
      cases c
      · exact (ih h).elim
      · intro hc; cases hc
    | form f => intro hc; cases hc
  | andR l ctx ih =>
    simp only [substConst]
    cases h : ctx.substConst true with
    | const c =>
      cases c
      · exact (ih h).elim
      · intro hc; cases hc
    | form f => intro hc; cases hc
  | orL ctx r ih =>
    simp only [substConst]
    cases h : ctx.substConst true with
    | const c =>
      cases c
      · exact (ih h).elim
      · intro hc; cases hc
    | form f => intro hc; cases hc
  | orR l ctx ih =>
    simp only [substConst]
    cases h : ctx.substConst true with
    | const c =>
      cases c
      · exact (ih h).elim
      · intro hc; cases hc
    | form f => intro hc; cases hc

private theorem CFContext.substConst_false_ne_true {m : ℕ} (ctx : CFContext m) :
    ctx.substConst false ≠ .const true := by
  induction ctx with
  | hole => intro h; cases h
  | andL ctx r ih =>
    simp only [substConst]
    cases h : ctx.substConst false with
    | const c =>
      cases c
      · intro hc; cases hc
      · exact (ih h).elim
    | form f => intro hc; cases hc
  | andR l ctx ih =>
    simp only [substConst]
    cases h : ctx.substConst false with
    | const c =>
      cases c
      · intro hc; cases hc
      · exact (ih h).elim
    | form f => intro hc; cases hc
  | orL ctx r ih =>
    simp only [substConst]
    cases h : ctx.substConst false with
    | const c =>
      cases c
      · intro hc; cases hc
      · exact (ih h).elim
    | form f => intro hc; cases hc
  | orR l ctx ih =>
    simp only [substConst]
    cases h : ctx.substConst false with
    | const c =>
      cases c
      · intro hc; cases hc
      · exact (ih h).elim
    | form f => intro hc; cases hc

private theorem CFContext.termsQ_subset_substConst_true {m : ℕ} (ctx : CFContext m) :
    ctx.termsQ ⊆ (ctx.substConst true).posTerms := by
  induction ctx with
  | hole => exact Finset.Subset.rfl
  | andL ctx r ih =>
    simp only [termsQ, substConst]
    cases h : ctx.substConst true with
    | const c =>
      cases c
      · exact (ctx.substConst_true_ne_false h).elim
      · rw [h] at ih
        exact (setMul_mono ih Finset.Subset.rfl).trans (by simp [SimpCF.posTerms,
          setMul_singleton_empty_left])
    | form f =>
      rw [h] at ih
      exact setMul_mono ih Finset.Subset.rfl
  | andR l ctx ih =>
    simp only [termsQ, substConst]
    cases h : ctx.substConst true with
    | const c =>
      cases c
      · exact (ctx.substConst_true_ne_false h).elim
      · rw [h] at ih
        exact (setMul_mono Finset.Subset.rfl ih).trans (by simp [SimpCF.posTerms,
          setMul_singleton_empty_right])
    | form f =>
      rw [h] at ih
      exact setMul_mono Finset.Subset.rfl ih
  | orL ctx r ih =>
    simp only [termsQ, substConst]
    cases h : ctx.substConst true with
    | const c =>
      cases c
      · exact (ctx.substConst_true_ne_false h).elim
      · rw [h] at ih; exact ih
    | form f =>
      rw [h] at ih
      exact ih.trans Finset.subset_union_left
  | orR l ctx ih =>
    simp only [termsQ, substConst]
    cases h : ctx.substConst true with
    | const c =>
      cases c
      · exact (ctx.substConst_true_ne_false h).elim
      · rw [h] at ih; exact ih
    | form f =>
      rw [h] at ih
      exact ih.trans Finset.subset_union_right

private theorem CFContext.termsR_eq_substConst_false {m : ℕ} (ctx : CFContext m) :
    ctx.termsR = (ctx.substConst false).posTerms := by
  induction ctx with
  | hole => rfl
  | andL ctx r ih =>
    simp only [termsR, substConst]
    cases h : ctx.substConst false with
    | const c =>
      cases c
      · rw [h] at ih; simp [ih, SimpCF.posTerms, setMul_empty_left]
      · exact (ctx.substConst_false_ne_true h).elim
    | form f =>
      rw [h] at ih; exact congrArg (fun S => setMul S r.posTerms) ih
  | andR l ctx ih =>
    simp only [termsR, substConst]
    cases h : ctx.substConst false with
    | const c =>
      cases c
      · rw [h] at ih; simp [ih, SimpCF.posTerms, setMul_empty_right]
      · exact (ctx.substConst_false_ne_true h).elim
    | form f =>
      rw [h] at ih; exact congrArg (fun S => setMul l.posTerms S) ih
  | orL ctx r ih =>
    simp only [termsR, substConst]
    cases h : ctx.substConst false with
    | const c =>
      cases c
      · rw [h] at ih; simp [ih, SimpCF.posTerms]
      · exact (ctx.substConst_false_ne_true h).elim
    | form f =>
      rw [h] at ih; simp [ih, SimpCF.posTerms, posTerms]
  | orR l ctx ih =>
    simp only [termsR, substConst]
    cases h : ctx.substConst false with
    | const c =>
      cases c
      · rw [h] at ih; simp [ih, SimpCF.posTerms]
      · exact (ctx.substConst_false_ne_true h).elim
    | form f =>
      rw [h] at ih; simp [ih, SimpCF.posTerms, posTerms]

/-- Walking from the root toward the larger child yields a gate subformula `H` with
`s ≤ 2 * H.leafSize` whose two children each have at most `s / 2` leaves. -/
private theorem exists_balanced_split {m : ℕ} {s : ℕ} (hs : 2 ≤ s) :
    ∀ (F : CFMonFormula m), s ≤ 2 * F.leafSize → 2 ≤ F.leafSize →
      ∃ (ctx : CFContext m) (H : CFMonFormula m),
        ctx.plug H = F ∧
        s ≤ 2 * H.leafSize ∧
        (∃ (isAnd : Bool) (l r : CFMonFormula m),
          (H = if isAnd then l.and r else l.or r) ∧
          l.leafSize ≤ s / 2 ∧ r.leafSize ≤ s / 2) := by
  intro F
  induction F with
  | input _ =>
    intro _ h2
    simp [leafSize] at h2
  | and l r ihl ihr =>
    intro hF _
    by_cases hl : s / 2 < l.leafSize
    · obtain ⟨ctx, H, hplug, hH, hch⟩ := ihl (by omega) (by omega)
      exact ⟨.andL ctx r, H, by simp [CFContext.plug, hplug], hH, hch⟩
    · by_cases hr : s / 2 < r.leafSize
      · obtain ⟨ctx, H, hplug, hH, hch⟩ := ihr (by omega) (by omega)
        exact ⟨.andR l ctx, H, by simp [CFContext.plug, hplug], hH, hch⟩
      · exact ⟨.hole, l.and r, rfl, hF, ⟨true, l, r, rfl, by omega, by omega⟩⟩
  | or l r ihl ihr =>
    intro hF _
    by_cases hl : s / 2 < l.leafSize
    · obtain ⟨ctx, H, hplug, hH, hch⟩ := ihl (by omega) (by omega)
      exact ⟨.orL ctx r, H, by simp [CFContext.plug, hplug], hH, hch⟩
    · by_cases hr : s / 2 < r.leafSize
      · obtain ⟨ctx, H, hplug, hH, hch⟩ := ihr (by omega) (by omega)
        exact ⟨.orR l ctx, H, by simp [CFContext.plug, hplug], hH, hch⟩
      · exact ⟨.hole, l.or r, rfl, hF, ⟨false, l, r, rfl, by omega, by omega⟩⟩

/-- Strong induction version of Lemma 5.1 on `CFMonFormula`: depth `≤ 3 * Nat.log 2 F.leafSize`. -/
private theorem cf_balance {m : ℕ} (s : ℕ) :
    ∀ (F : CFMonFormula m), F.leafSize ≤ s →
      ∃ F' : CFMonFormula m,
        (∀ x, F'.eval x = F.eval x) ∧
        F'.depth ≤ 3 * Nat.log 2 F.leafSize ∧
        F.posTerms ⊆ F'.posTerms := by
  induction s using Nat.strongRecOn with
  | ind s ih =>
    intro F hFs
    by_cases h1 : F.leafSize ≤ 1
    · -- `F` has a single leaf, so `F = .input i` has depth 0
      cases F with
      | input i => exact ⟨.input i, fun _ => rfl, by simp [depth], Finset.Subset.rfl⟩
      | and l r =>
        have := l.leafSize_pos; have := r.leafSize_pos
        simp [leafSize] at h1; omega
      | or l r =>
        have := l.leafSize_pos; have := r.leafSize_pos
        simp [leafSize] at h1; omega
    · have hF2 : 2 ≤ F.leafSize := by omega
      have hlog_step : Nat.log 2 (F.leafSize / 2) + 1 = Nat.log 2 F.leafSize := by
        have h := Nat.log_div_base 2 F.leafSize
        have hpos : 1 ≤ Nat.log 2 F.leafSize := Nat.le_log_of_pow_le (by omega) (by simpa using hF2)
        omega
      obtain ⟨ctx, H, hplug, hH2, isAnd, l, r, hHdef, hl, hr⟩ :=
        exists_balanced_split (s := F.leafSize) hF2 F (by omega) hF2
      have hctx_le : ctx.leafSize ≤ F.leafSize / 2 := by
        have := ctx.leafSize_plug H
        rw [hplug] at this
        omega
      have hs_half_lt : F.leafSize / 2 < s := by omega
      -- Balance children `l`, `r` of `H`
      obtain ⟨l', hl'ev, hl'd, hl't⟩ := ih (F.leafSize / 2) hs_half_lt l hl
      obtain ⟨r', hr'ev, hr'd, hr't⟩ := ih (F.leafSize / 2) hs_half_lt r hr
      let H' : CFMonFormula m := if isAnd then l'.and r' else l'.or r'
      have hH'ev : ∀ x, H'.eval x = H.eval x := by
        intro x
        cases isAnd <;> simp [H', hHdef, eval, hl'ev, hr'ev]
      have hH'd : H'.depth ≤ 1 + 3 * Nat.log 2 (F.leafSize / 2) := by
        have hld : l'.depth ≤ 3 * Nat.log 2 (F.leafSize / 2) :=
          hl'd.trans (Nat.mul_le_mul_left 3 (Nat.log_mono_right hl))
        have hrd : r'.depth ≤ 3 * Nat.log 2 (F.leafSize / 2) :=
          hr'd.trans (Nat.mul_le_mul_left 3 (Nat.log_mono_right hr))
        cases isAnd <;> simp [H', depth] <;> omega
      have hH't : H.posTerms ⊆ H'.posTerms := by
        cases isAnd
        · simp only [H', hHdef, Bool.false_eq_true, ↓reduceIte, posTerms]
          exact Finset.union_subset_union hl't hr't
        · simp only [H', hHdef, ↓reduceIte, posTerms]
          exact setMul_mono hl't hr't
      -- Balance `F₁ = ctx.substConst true` and `F₀ = ctx.substConst false`
      have hF1_bal : ∃ S₁ : SimpCF m,
          (∀ x, S₁.eval x = ctx.evalAt true x) ∧
          (match S₁ with | .const _ => True | .form f => f.depth ≤ 3 * Nat.log 2 (F.leafSize / 2)) ∧
          ctx.termsQ ⊆ S₁.posTerms ∧ S₁ ≠ .const false := by
        cases h1c : ctx.substConst true with
        | const c =>
          cases c
          · exact (ctx.substConst_true_ne_false h1c).elim
          · refine ⟨.const true, fun x => ?_, trivial, ?_, by intro h; cases h⟩
            · rw [← h1c]; exact ctx.substConst_eval true x
            · rw [← h1c]; exact ctx.termsQ_subset_substConst_true
        | form f1 =>
          have hf1le : f1.leafSize ≤ F.leafSize / 2 := by
            have := ctx.substConst_leafSize_le true
            rw [h1c] at this
            exact this.trans hctx_le
          obtain ⟨f1', hf1'ev, hf1'd, hf1't⟩ := ih (F.leafSize / 2) hs_half_lt f1 hf1le
          refine ⟨.form f1', fun x => ?_,
            hf1'd.trans (Nat.mul_le_mul_left 3 (Nat.log_mono_right hf1le)), ?_, by intro h; cases h⟩
          · rw [SimpCF.eval, hf1'ev]
            have := ctx.substConst_eval true x
            rw [h1c] at this
            exact this
          · have hq := ctx.termsQ_subset_substConst_true
            rw [h1c] at hq
            exact hq.trans hf1't
      have hF0_bal : ∃ S₀ : SimpCF m,
          (∀ x, S₀.eval x = ctx.evalAt false x) ∧
          (match S₀ with | .const _ => True | .form f => f.depth ≤ 3 * Nat.log 2 (F.leafSize / 2)) ∧
          ctx.termsR ⊆ S₀.posTerms ∧ S₀ ≠ .const true := by
        cases h0c : ctx.substConst false with
        | const c =>
          cases c
          · refine ⟨.const false, fun x => ?_, trivial, ?_, by intro h; cases h⟩
            · rw [← h0c]; exact ctx.substConst_eval false x
            · rw [ctx.termsR_eq_substConst_false, h0c]
          · exact (ctx.substConst_false_ne_true h0c).elim
        | form f0 =>
          have hf0le : f0.leafSize ≤ F.leafSize / 2 := by
            have := ctx.substConst_leafSize_le false
            rw [h0c] at this
            exact this.trans hctx_le
          obtain ⟨f0', hf0'ev, hf0'd, hf0't⟩ := ih (F.leafSize / 2) hs_half_lt f0 hf0le
          refine ⟨.form f0', fun x => ?_,
            hf0'd.trans (Nat.mul_le_mul_left 3 (Nat.log_mono_right hf0le)), ?_, by intro h; cases h⟩
          · rw [SimpCF.eval, hf0'ev]
            have := ctx.substConst_eval false x
            rw [h0c] at this
            exact this
          · rw [ctx.termsR_eq_substConst_false, h0c]
            exact hf0't
      obtain ⟨S₁, hS1ev, hS1d, hS1t, hS1ne⟩ := hF1_bal
      obtain ⟨S₀, hS0ev, hS0d, hS0t, hS0ne⟩ := hF0_bal
      -- Combine `(H' ∧ S₁) ∨ S₀` without introducing constant gates
      have hF_terms : F.posTerms = setMul H.posTerms ctx.termsQ ∪ ctx.termsR := by
        rw [← hplug, ctx.posTerms_plug H]
      have hF_eval : ∀ x, F.eval x = ((H.eval x && ctx.evalAt true x) || ctx.evalAt false x) := by
        intro x; rw [← hplug, ctx.eval_plug H x]
      cases S₁ with
      | const b₁ =>
        cases b₁
        · exact (hS1ne rfl).elim
        · cases S₀ with
          | const b₀ =>
            cases b₀
            · refine ⟨H', fun x => ?_, by omega, ?_⟩
              · rw [hF_eval, hH'ev, ← hS1ev, ← hS0ev]; simp [SimpCF.eval]
              · rw [hF_terms]
                have hR0 : ctx.termsR = ∅ := Finset.subset_empty.mp hS0t
                rw [hR0, Finset.union_empty]
                exact (setMul_mono hH't hS1t).trans
                  (by simp [SimpCF.posTerms, setMul_singleton_empty_right])
            · exact (hS0ne rfl).elim
          | form f0' =>
            refine ⟨H'.or f0', fun x => ?_, by simp only [depth]; omega, ?_⟩
            · rw [hF_eval, eval, hH'ev, ← hS1ev, ← hS0ev]; simp [SimpCF.eval]
            · rw [hF_terms, posTerms]
              refine Finset.union_subset_union ?_ hS0t
              exact (setMul_mono hH't hS1t).trans
                (by simp [SimpCF.posTerms, setMul_singleton_empty_right])
      | form f1' =>
        cases S₀ with
        | const b₀ =>
          cases b₀
          · refine ⟨H'.and f1', fun x => ?_, by simp only [depth]; omega, ?_⟩
            · rw [hF_eval, eval, hH'ev, ← hS1ev, ← hS0ev]; simp [SimpCF.eval]
            · rw [hF_terms]
              have hR0 : ctx.termsR = ∅ := Finset.subset_empty.mp hS0t
              rw [hR0, Finset.union_empty]
              exact setMul_mono hH't hS1t
          · exact (hS0ne rfl).elim
        | form f0' =>
          refine ⟨(H'.and f1').or f0', fun x => ?_, by simp only [depth]; omega, ?_⟩
          · rw [hF_eval, eval, eval, hH'ev, ← hS1ev, ← hS0ev]; rfl
          · rw [hF_terms, posTerms]
            exact Finset.union_subset_union (setMul_mono hH't hS1t) hS0t

end CFMonFormula

private theorem nat_log_two_le_real_logb {s : ℕ} (hs : 1 ≤ s) :
    (Nat.log 2 s : ℝ) ≤ Real.logb 2 (s : ℝ) := by
  rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_natCast]
  exact_mod_cast Nat.pow_log_le_self 2 (by omega)

/-! ### Lemma 5.1 and Theorem 1.9 -/

/-- Lemma 5.1 (integer floor-log form): For every constant-free monotone formula `F` of leaf size
`s`, there is an equivalent constant-free monotone formula `F'` of depth at most
`3 * ⌊log₂ s⌋` such that `T(F) ⊆ T(F')`. -/
theorem lemma_5_1_nat {n : ℕ} (F : MonotoneFormula n) (hF : FormulaIsConstFree F) :
    ∃ F' : MonotoneFormula n,
      FormulaIsConstFree F' ∧
      (∀ x, F'.eval Monotone.interpretation x = F.eval Monotone.interpretation x) ∧
      F'.depth ≤ 3 * Nat.log 2 F.leafSize ∧
      F.eval (termInterpretation n) (posLiteralTerms n) ⊆
        F'.eval (termInterpretation n) (posLiteralTerms n) := by
  let G := CFMonFormula.ofFormula F hF
  have hGeq : G.toFormula = F := CFMonFormula.toFormula_ofFormula F hF
  obtain ⟨G', hG'ev, hG'd, hG't⟩ := CFMonFormula.cf_balance G.leafSize G le_rfl
  refine ⟨G'.toFormula, G'.toFormula_isConstFree, fun x => ?_, ?_, ?_⟩
  · rw [← hGeq, G'.toFormula_eval, G.toFormula_eval, hG'ev]
  · rw [G'.toFormula_depth, ← hGeq, G.toFormula_leafSize]
    exact hG'd
  · rw [← hGeq, G.producedTerms_toFormula_monotone, G'.producedTerms_toFormula_monotone]
    exact Finset.image_subset_image hG't

/-- Lemma 5.1: For every constant-free monotone formula `F` of size `s` (number of leaves),
there is an equivalent constant-free monotone formula `F'` of depth at most `3 * log₂ s` such
that `T(F) ⊆ T(F')`. -/
theorem lemma_5_1 {n : ℕ} (F : MonotoneFormula n) (hF : FormulaIsConstFree F) :
    ∃ F' : MonotoneFormula n,
      FormulaIsConstFree F' ∧
      (∀ x, F'.eval Monotone.interpretation x = F.eval Monotone.interpretation x) ∧
      (F'.depth : ℝ) ≤ 3 * Real.logb 2 (F.leafSize : ℝ) ∧
      F.eval (termInterpretation n) (posLiteralTerms n) ⊆
        F'.eval (termInterpretation n) (posLiteralTerms n) := by
  obtain ⟨F', hcf, hev, hd, ht⟩ := lemma_5_1_nat F hF
  have hpos : 1 ≤ F.leafSize := by
    have hGeq := CFMonFormula.toFormula_ofFormula F hF
    rw [← hGeq, CFMonFormula.toFormula_leafSize]
    exact CFMonFormula.leafSize_pos _
  refine ⟨F', hcf, hev, ?_, ht⟩
  calc (F'.depth : ℝ)
      ≤ (3 * Nat.log 2 F.leafSize : ℕ) := by exact_mod_cast hd
    _ = 3 * (Nat.log 2 F.leafSize : ℝ) := by push_cast; ring
    _ ≤ 3 * Real.logb 2 (F.leafSize : ℝ) := by linarith [nat_log_two_le_real_logb hpos]

/-- Theorem 1.9 (integer floor-log form): If a monotone Boolean function `f` is computed by a
constant-free DeMorgan formula `G` of leaf size `s` and negation width `w`, then `f` can be
computed by a constant-free DeMorgan formula `G'` of depth at most `3 * ⌊log₂ s⌋` and the same
negation width `w`. -/
theorem theorem_1_9_nat {n w : ℕ} {f : BooleanFunction n}
    {G : DeMorganFormula n} (hGcf : FormulaIsConstFree G)
    (hG : G.ComputesBool f) (hGw : G.HasNegWidth f w) :
    ∃ G' : DeMorganFormula n,
      FormulaIsConstFree G' ∧
      G'.ComputesBool f ∧
      G'.depth ≤ 3 * Nat.log 2 G.leafSize ∧
      G'.HasNegWidth f w := by
  let F := CFMonFormula.ofFormula G hGcf
  have hFeq : F.toFormula = G := CFMonFormula.toFormula_ofFormula G hGcf
  obtain ⟨F', hF'ev, hF'd, hF't⟩ := CFMonFormula.cf_balance F.leafSize F le_rfl
  refine ⟨F'.toFormula, F'.toFormula_isConstFree, fun x => ?_, ?_, ?_⟩
  · change F'.toFormula.eval Monotone.interpretation (dualInput x) = f x
    rw [F'.toFormula_eval, hF'ev, ← F.toFormula_eval, hFeq]
    exact hG x
  · rw [F'.toFormula_depth, ← hFeq, F.toFormula_leafSize]
    exact hF'd
  · intro p hp
    obtain ⟨t, htG, hext, hle⟩ := hGw p hp
    have hsub : G.producedTerms ⊆ DeMorganFormula.producedTerms F'.toFormula := by
      rw [← hFeq, F.producedTerms_toFormula_deMorgan, F'.producedTerms_toFormula_deMorgan]
      exact Finset.image_subset_image hF't
    exact ⟨t, hsub htG, hext, hle⟩

/-- Theorem 1.9: If a monotone Boolean function `f` can be computed by a constant-free DeMorgan
formula of size `s` (number of leaves) and negation width `w`, then `f` can also be computed by a
constant-free DeMorgan formula of depth at most `3 * log₂ s` and the same negation width `w`. -/
theorem theorem_1_9 {n w : ℕ} {f : BooleanFunction n}
    {G : DeMorganFormula n} (hGcf : FormulaIsConstFree G)
    (hG : G.ComputesBool f) (hGw : G.HasNegWidth f w) :
    ∃ G' : DeMorganFormula n,
      FormulaIsConstFree G' ∧
      G'.ComputesBool f ∧
      (G'.depth : ℝ) ≤ 3 * Real.logb 2 (G.leafSize : ℝ) ∧
      G'.HasNegWidth f w := by
  obtain ⟨G', hcf, hcomp, hd, hw⟩ := theorem_1_9_nat hGcf hG hGw
  have hpos : 1 ≤ G.leafSize := by
    have hFeq := CFMonFormula.toFormula_ofFormula G hGcf
    rw [← hFeq, CFMonFormula.toFormula_leafSize]
    exact CFMonFormula.leafSize_pos _
  refine ⟨G', hcf, hcomp, ?_, hw⟩
  calc (G'.depth : ℝ)
      ≤ (3 * Nat.log 2 G.leafSize : ℕ) := by exact_mod_cast hd
    _ = 3 * (Nat.log 2 G.leafSize : ℝ) := by push_cast; ring
    _ ≤ 3 * Real.logb 2 (G.leafSize : ℝ) := by linarith [nat_log_two_le_real_logb hpos]

end Papers.lipics_stacs_2019_41
