module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Lester, "Understanding the
   Expressive Power of Unhygienic Substitution in Metaprogramming via Combinatory Logic",
   arXiv:1910.03217, https://arxiv.org/abs/1910.03217. Original paper copyright (c) 2019 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Languages.CombinatoryLogic.Basic
public import Cslib.Languages.CombinatoryLogic.Confluence
public import Cslib.Languages.LambdaCalculus.Named.Untyped.Basic

import Mathlib.Data.List.Basic

/-!
# Kiselyov's Compositional Translation from de Bruijn `λ`-Terms to Combinatory Logic

Formalizes Kiselyov's compositional bracket-abstraction semantics of open de Bruijn `λ`-terms
into combinatory logic (`Cslib.SKI`), as presented in Section 2.2 (`main.tex:227-245`),
Section 3.2 (`main.tex:418-427`), and Section 4 (`main.tex:549-552`) of Martin Lester,
*Understanding the Expressive Power of Unhygienic Substitution in Metaprogramming via
Combinatory Logic* (`arXiv:1910.03217`).

## Main definitions

- `DBTerm`, `DBContext`: untyped de Bruijn `λ`-terms and single-hole contexts, with both
  term-tree node size (`DBTerm.nodeSize`) and de Bruijn size (`DBTerm.dbSize`, treating index
  `k` as `s^k z` of size `k + 1`, `main.tex:550`).
- `KisDen`: Kiselyov's compositional denotation domain (`closed`, `weak`, `need`) over
  `Cslib.SKI`, with `KisDen.depth` (unbound-variable height), `KisDen.toClosure`, and
  `KisDen.closeN`.
- `kiselyov`: compositional translation `DBTerm → KisDen`, and `openDenotation : DBTerm → SKI × ℕ`
  pairing the closure with its unbound-variable count (`main.tex:238-239, 418-426`).
- `namedToDB`: conversion from named `Cslib.LambdaCalculus.Named.Untyped.Term` to `DBTerm`
  relative to an explicit binder list.

## Main results

- `kiselyov_compositional`: semantic compositionality of `kiselyov` under arbitrary `DBContext`.
- `kiselyov_absIter_depth`: wrapping an open term `e` in `(kiselyov e).depth` outer lambdas yields
  the exact same `SKI` closure (`main.tex:238-239, 418-426`).
- `kiselyov_var_eval`, `kiselyov_app_eval`, `kiselyov_abs_eval`, `kiselyov_beta_eval`,
  `closeN_applyList_sound`: operational soundness in `Cslib.SKI`.
- `kiselyov_skiSize_linear_of_bounded_depth`: linear combinatory size bound under bounded
  free-variable depth (`main.tex:98-99, 126, 549-552`).
- `xyz_openDenotation_example`: concrete verification of Lester's `x y z` example
  (`main.tex:421-426`).
-/

public section

namespace Papers.arxiv_1910_03217

open Cslib Cslib.SKI
open Cslib.LambdaCalculus.Named.Untyped (Term)

/-! ### De Bruijn `λ`-terms, contexts, and size metrics (`main.tex:228-236, 547-552`) -/

/-- Untyped `λ`-terms represented with de Bruijn indices (`0` is the innermost bound variable). -/
inductive DBTerm : Type where
  /-- De Bruijn index `k` (representing `s^k z`). -/
  | var (k : ℕ) : DBTerm
  /-- Lambda abstraction binding index `0`. -/
  | abs (e : DBTerm) : DBTerm
  /-- Function application. -/
  | app (e₁ e₂ : DBTerm) : DBTerm
deriving DecidableEq, Repr

namespace DBTerm

/-- Term-tree node count where every variable has size `1` (`main.tex:547-548`). -/
def nodeSize : DBTerm → ℕ
  | .var _ => 1
  | .abs e => 1 + e.nodeSize
  | .app e₁ e₂ => 1 + e₁.nodeSize + e₂.nodeSize

@[simp] theorem nodeSize_var (k : ℕ) : (DBTerm.var k).nodeSize = 1 := by simp [nodeSize]
@[simp] theorem nodeSize_abs (e : DBTerm) : (DBTerm.abs e).nodeSize = 1 + e.nodeSize := by
  simp [nodeSize]
@[simp] theorem nodeSize_app (e₁ e₂ : DBTerm) :
    (DBTerm.app e₁ e₂).nodeSize = 1 + e₁.nodeSize + e₂.nodeSize := by simp [nodeSize]

/-- `nodeSize` is always at least `1`. -/
theorem one_le_nodeSize (e : DBTerm) : 1 ≤ e.nodeSize := by
  cases e <;> simp [nodeSize]
  omega

/-- Kiselyov's de Bruijn size metric treating index `k` (`s^k z`) as size `k + 1`
(`main.tex:549-552`). -/
def dbSize : DBTerm → ℕ
  | .var k => k + 1
  | .abs e => 1 + e.dbSize
  | .app e₁ e₂ => 1 + e₁.dbSize + e₂.dbSize

@[simp] theorem dbSize_var (k : ℕ) : (DBTerm.var k).dbSize = k + 1 := by simp [dbSize]
@[simp] theorem dbSize_abs (e : DBTerm) : (DBTerm.abs e).dbSize = 1 + e.dbSize := by simp [dbSize]
@[simp] theorem dbSize_app (e₁ e₂ : DBTerm) :
    (DBTerm.app e₁ e₂).dbSize = 1 + e₁.dbSize + e₂.dbSize := by simp [dbSize]

/-- The de Bruijn size metric dominates the standard node-count metric. -/
theorem nodeSize_le_dbSize (e : DBTerm) : e.nodeSize ≤ e.dbSize := by
  induction e with
  | var k => simp
  | abs e ih => simp only [nodeSize_abs, dbSize_abs]; omega
  | app e₁ e₂ ih₁ ih₂ => simp only [nodeSize_app, dbSize_app]; omega

/-- Wrap a de Bruijn term in `n` nested `λ`-abstractions. -/
def absIter : ℕ → DBTerm → DBTerm
  | 0, e => e
  | n + 1, e => .abs (absIter n e)

@[simp] theorem absIter_zero (e : DBTerm) : absIter 0 e = e := by simp [absIter]
@[simp] theorem absIter_succ (n : ℕ) (e : DBTerm) : absIter (n + 1) e = .abs (absIter n e) := by
  simp [absIter]

/-- Scope predicate: all free de Bruijn indices of `e` are strictly less than `n`. -/
def Scoped : ℕ → DBTerm → Prop
  | n, .var k => k < n
  | n, .abs e => e.Scoped (n + 1)
  | n, .app e₁ e₂ => e₁.Scoped n ∧ e₂.Scoped n

@[simp] theorem scoped_var (n k : ℕ) : (DBTerm.var k).Scoped n ↔ k < n := by simp [Scoped]
@[simp] theorem scoped_abs (n : ℕ) (e : DBTerm) :
    (DBTerm.abs e).Scoped n ↔ e.Scoped (n + 1) := by simp [Scoped]

/-- Scoping is monotone in the ambient context size. -/
theorem Scoped.mono {n m : ℕ} {e : DBTerm} (h : e.Scoped n) (hnm : n ≤ m) : e.Scoped m := by
  induction e generalizing n m with
  | var k => exact lt_of_lt_of_le h hnm
  | abs e ih => exact ih h (Nat.add_le_add_right hnm 1)
  | app e₁ e₂ ih₁ ih₂ => exact ⟨ih₁ h.1 hnm, ih₂ h.2 hnm⟩

/-- Maximum ambient scope depth needed anywhere in a de Bruijn term. -/
def maxScope : DBTerm → ℕ
  | .var k => k + 1
  | .abs e => e.maxScope
  | .app e₁ e₂ => max e₁.maxScope e₂.maxScope

@[simp] theorem maxScope_var (k : ℕ) : (DBTerm.var k).maxScope = k + 1 := by simp [maxScope]
@[simp] theorem maxScope_abs (e : DBTerm) : (DBTerm.abs e).maxScope = e.maxScope := by
  simp [maxScope]
@[simp] theorem maxScope_app (e₁ e₂ : DBTerm) :
    (DBTerm.app e₁ e₂).maxScope = max e₁.maxScope e₂.maxScope := by simp [maxScope]

/-- Single-hole contexts for de Bruijn `λ`-terms. -/
inductive Context : Type where
  /-- The hole `[·]`. -/
  | hole : Context
  /-- Context under a `λ`-abstraction. -/
  | abs (C : Context) : Context
  /-- Context in the left argument of an application. -/
  | appL (C : Context) (e : DBTerm) : Context
  /-- Context in the right argument of an application. -/
  | appR (e : DBTerm) (C : Context) : Context
deriving DecidableEq, Repr

/-- Plug a de Bruijn term into a single-hole context. -/
def Context.fill : Context → DBTerm → DBTerm
  | .hole, e => e
  | .abs C, e => .abs (C.fill e)
  | .appL C e₂, e => .app (C.fill e) e₂
  | .appR e₁ C, e => .app e₁ (C.fill e)

@[simp] theorem Context.fill_hole (e : DBTerm) : Context.hole.fill e = e := by simp [Context.fill]
@[simp] theorem Context.fill_abs (C : Context) (e : DBTerm) :
    (Context.abs C).fill e = .abs (C.fill e) := by simp [Context.fill]
@[simp] theorem Context.fill_appL (C : Context) (e₂ e : DBTerm) :
    (Context.appL C e₂).fill e = .app (C.fill e) e₂ := by simp [Context.fill]
@[simp] theorem Context.fill_appR (e₁ : DBTerm) (C : Context) (e : DBTerm) :
    (Context.appR e₁ C).fill e = .app e₁ (C.fill e) := by simp [Context.fill]

end DBTerm

/-! ### Kiselyov's compositional denotation domain (`main.tex:227-245, 418-427`) -/

/-- Kiselyov's compositional semantic domain for open `λ`-terms in combinatory logic (`Cslib.SKI`):
- `closed t`: closed combinator term `t` independent of ambient variables;
- `weak d`: ignores the innermost variable `x₀` and delegates to `d` on outer variables;
- `need d`: evaluates `d` on outer variables to a function and applies it to `x₀`. -/
inductive KisDen : Type where
  /-- Closed combinatory logic term. -/
  | closed (t : SKI) : KisDen
  /-- Weakened denotation ignoring the innermost variable. -/
  | weak (d : KisDen) : KisDen
  /-- Open denotation consuming the innermost variable. -/
  | need (d : KisDen) : KisDen
deriving DecidableEq, Repr

namespace KisDen

/-- Number of unbound (ambient) variables tracked by a `KisDen`. -/
def depth : KisDen → ℕ
  | .closed _ => 0
  | .weak d => d.depth + 1
  | .need d => d.depth + 1

@[simp] theorem depth_closed (t : SKI) : (KisDen.closed t).depth = 0 := by simp [depth]
@[simp] theorem depth_weak (d : KisDen) : (KisDen.weak d).depth = d.depth + 1 := by simp [depth]
@[simp] theorem depth_need (d : KisDen) : (KisDen.need d).depth = d.depth + 1 := by simp [depth]

/-- Number of ambient variables actively used (`need` layers) in a `KisDen`. -/
def usedVars : KisDen → ℕ
  | .closed _ => 0
  | .weak d => d.usedVars
  | .need d => d.usedVars + 1

@[simp] theorem usedVars_closed (t : SKI) : (KisDen.closed t).usedVars = 0 := by simp [usedVars]
@[simp] theorem usedVars_weak (d : KisDen) : (KisDen.weak d).usedVars = d.usedVars := by
  simp [usedVars]
@[simp] theorem usedVars_need (d : KisDen) : (KisDen.need d).usedVars = d.usedVars + 1 := by
  simp [usedVars]

/-- The number of actively used variables never exceeds `depth`. -/
theorem usedVars_le_depth (d : KisDen) : d.usedVars ≤ d.depth := by
  induction d with
  | closed _ => simp
  | weak d ih => simp only [usedVars_weak, depth_weak]; omega
  | need d ih => simp only [usedVars_need, depth_need]; omega

/-- Size of the underlying `Cslib.SKI` term carried by a `KisDen`. -/
def skiSize : KisDen → ℕ
  | .closed t => t.size
  | .weak d => d.skiSize
  | .need d => d.skiSize

@[simp] theorem skiSize_closed (t : SKI) : (KisDen.closed t).skiSize = t.size := by simp [skiSize]
@[simp] theorem skiSize_weak (d : KisDen) : (KisDen.weak d).skiSize = d.skiSize := by
  simp [skiSize]
@[simp] theorem skiSize_need (d : KisDen) : (KisDen.need d).skiSize = d.skiSize := by
  simp [skiSize]

/-- Evaluate a `KisDen` in an environment `env` (with innermost variable at the head). -/
def eval : KisDen → List SKI → SKI
  | .closed t, _ => t
  | .weak d, [] => d.eval []
  | .weak d, _ :: env => d.eval env
  | .need d, [] => d.eval [] ⬝ I
  | .need d, x :: env => d.eval env ⬝ x

@[simp] theorem eval_closed (t : SKI) (env : List SKI) : (KisDen.closed t).eval env = t := by
  simp [eval]
@[simp] theorem eval_weak_cons (d : KisDen) (x : SKI) (env : List SKI) :
    (KisDen.weak d).eval (x :: env) = d.eval env := by simp [eval]
@[simp] theorem eval_need_cons (d : KisDen) (x : SKI) (env : List SKI) :
    (KisDen.need d).eval (x :: env) = d.eval env ⬝ x := by simp [eval]

/-- Apply a closed combinator `c : SKI` compositionally to an open denotation `d`. -/
def mapClosed (c : SKI) : KisDen → KisDen
  | .closed t => .closed (c ⬝ t)
  | .weak d => .weak (mapClosed c d)
  | .need d => .need (mapClosed (B ⬝ c) d)

@[simp] theorem mapClosed_closed (c t : SKI) : mapClosed c (.closed t) = .closed (c ⬝ t) := by
  simp [mapClosed]
@[simp] theorem mapClosed_weak (c : SKI) (d : KisDen) :
    mapClosed c (.weak d) = .weak (mapClosed c d) := by simp [mapClosed]
@[simp] theorem mapClosed_need (c : SKI) (d : KisDen) :
    mapClosed c (.need d) = .need (mapClosed (B ⬝ c) d) := by simp [mapClosed]

/-- `mapClosed` preserves `depth`. -/
@[simp] theorem depth_mapClosed (c : SKI) (d : KisDen) : (mapClosed c d).depth = d.depth := by
  induction d generalizing c with
  | closed _ => simp
  | weak d ih => simp [ih]
  | need d ih => simp [ih]

/-- `mapClosed` preserves `usedVars`. -/
@[simp] theorem usedVars_mapClosed (c : SKI) (d : KisDen) :
    (mapClosed c d).usedVars = d.usedVars := by
  induction d generalizing c with
  | closed _ => simp
  | weak d ih => simp [ih]
  | need d ih => simp [ih]

/-- Exact combinator size of `mapClosed c d`. -/
theorem skiSize_mapClosed (c : SKI) (d : KisDen) :
    (mapClosed c d).skiSize = c.size + d.skiSize + B.size * d.usedVars := by
  induction d generalizing c with
  | closed t => simp [SKI.size]
  | weak d ih => simp [ih]
  | need d ih =>
    simp only [mapClosed_need, skiSize_need, ih, SKI.size, usedVars_need]
    ring

/-- Operational soundness of `mapClosed`: evaluating `mapClosed c d` reduces to `c ⬝ d.eval env`. -/
theorem eval_mapClosed_sound (c : SKI) (d : KisDen) (env : List SKI) :
    Relation.ReflTransGen SKI.Red ((mapClosed c d).eval env) (c ⬝ d.eval env) := by
  induction d generalizing c env with
  | closed t => exact Relation.ReflTransGen.refl
  | weak d ih =>
    cases env with
    | nil => exact ih c []
    | cons x rest => exact ih c rest
  | need d ih =>
    cases env with
    | nil =>
      exact Relation.ReflTransGen.trans
        (SKI.MRed.head I (ih (B ⬝ c) []))
        (SKI.B_def c (d.eval []) I)
    | cons x rest =>
      exact Relation.ReflTransGen.trans
        (SKI.MRed.head x (ih (B ⬝ c) rest))
        (SKI.B_def c (d.eval rest) x)

/-- Compositional weakening on `KisDen`. -/
def wk : KisDen → KisDen
  | .closed t => .closed t
  | d => .weak d

/-- Compositional `λ`-abstraction on `KisDen` (binds the innermost variable `x₀`). -/
def lam : KisDen → KisDen
  | .closed t => .closed (K ⬝ t)
  | .weak d => mapClosed K d
  | .need d => d

@[simp] theorem lam_closed (t : SKI) : lam (.closed t) = .closed (K ⬝ t) := by simp [lam]
@[simp] theorem lam_weak (d : KisDen) : lam (.weak d) = mapClosed K d := by simp [lam]
@[simp] theorem lam_need (d : KisDen) : lam (.need d) = d := by simp [lam]

/-- `lam` decreases `depth` by `1` (clamped at `0`). -/
@[simp] theorem depth_lam (d : KisDen) : (lam d).depth = d.depth - 1 := by
  cases d <;> simp

/-- `lam` never increases `usedVars`. -/
theorem usedVars_lam_le (d : KisDen) : (lam d).usedVars ≤ d.usedVars := by
  cases d <;> simp

/-- Combinator size bound for `lam`. -/
theorem skiSize_lam_le (d : KisDen) :
    (lam d).skiSize ≤ d.skiSize + 1 + B.size * d.usedVars := by
  cases d with
  | closed t => simp [SKI.size]; omega
  | weak d =>
    simp only [lam_weak, skiSize_mapClosed, SKI.size, skiSize_weak, usedVars_weak]
    omega
  | need d =>
    simp only [lam_need, skiSize_need]
    omega

/-- Operational soundness of `lam`: `(lam d).eval env ⬝ x ↠ d.eval (x :: env)`. -/
theorem eval_lam_sound (d : KisDen) (x : SKI) (env : List SKI) :
    Relation.ReflTransGen SKI.Red ((lam d).eval env ⬝ x) (d.eval (x :: env)) := by
  cases d with
  | closed t => exact SKI.MRed.K t x
  | weak d =>
    exact Relation.ReflTransGen.trans
      (SKI.MRed.head x (eval_mapClosed_sound K d env))
      (SKI.MRed.K (d.eval env) x)
  | need d => exact Relation.ReflTransGen.refl

/-- Compositional application on `KisDen` using the directors `B`, `C`, `S` (`main.tex:204-206`). -/
def app (d₁ d₂ : KisDen) : KisDen :=
  match d₁, d₂ with
  | .closed t₁, d₂ => mapClosed t₁ d₂
  | .weak d₁, .closed t₂ => .weak (app d₁ (.closed t₂))
  | .weak d₁, .weak d₂ => .weak (app d₁ d₂)
  | .weak d₁, .need d₂ => .need (app (mapClosed B d₁) d₂)
  | .need d₁, .closed t₂ => .need (app (mapClosed C d₁) (.closed t₂))
  | .need d₁, .weak d₂ => .need (app (mapClosed C d₁) d₂)
  | .need d₁, .need d₂ => .need (app (mapClosed S d₁) d₂)
termination_by d₁.depth + d₂.depth
decreasing_by all_goals (simp only [depth_weak, depth_need, depth_mapClosed]; omega)

/-- Depth of `app d₁ d₂` is `max d₁.depth d₂.depth`. -/
theorem depth_app (d₁ d₂ : KisDen) : (app d₁ d₂).depth = max d₁.depth d₂.depth := by
  match d₁, d₂ with
  | .closed t₁, d₂ => simp [app]
  | .weak d₁, .closed t₂ =>
    rw [app]; simp only [depth_weak, depth_closed]
    rw [depth_app d₁ (.closed t₂)]; simp
  | .weak d₁, .weak d₂ =>
    rw [app]; simp only [depth_weak]
    rw [depth_app d₁ d₂]; omega
  | .weak d₁, .need d₂ =>
    rw [app]; simp only [depth_need, depth_weak]
    rw [depth_app (mapClosed B d₁) d₂, depth_mapClosed]; omega
  | .need d₁, .closed t₂ =>
    rw [app]; simp only [depth_need, depth_closed]
    rw [depth_app (mapClosed C d₁) (.closed t₂), depth_mapClosed]; simp
  | .need d₁, .weak d₂ =>
    rw [app]; simp only [depth_need, depth_weak]
    rw [depth_app (mapClosed C d₁) d₂, depth_mapClosed]; omega
  | .need d₁, .need d₂ =>
    rw [app]; simp only [depth_need]
    rw [depth_app (mapClosed S d₁) d₂, depth_mapClosed]; omega
termination_by d₁.depth + d₂.depth
decreasing_by all_goals (simp only [depth_weak, depth_need, depth_mapClosed]; omega)

/-- Operational soundness of `app`: `(app d₁ d₂).eval env ↠ d₁.eval env ⬝ d₂.eval env`. -/
theorem eval_app_sound (d₁ d₂ : KisDen) (env : List SKI) :
    Relation.ReflTransGen SKI.Red ((app d₁ d₂).eval env) (d₁.eval env ⬝ d₂.eval env) := by
  match d₁, d₂ with
  | .closed t₁, d₂ =>
    rw [app]
    exact eval_mapClosed_sound t₁ d₂ env
  | .weak d₁, .closed t₂ =>
    rw [app]
    cases env with
    | nil => exact eval_app_sound d₁ (.closed t₂) []
    | cons x rest => exact eval_app_sound d₁ (.closed t₂) rest
  | .weak d₁, .weak d₂ =>
    rw [app]
    cases env with
    | nil => exact eval_app_sound d₁ d₂ []
    | cons x rest => exact eval_app_sound d₁ d₂ rest
  | .weak d₁, .need d₂ =>
    rw [app]
    cases env with
    | nil =>
      exact Relation.ReflTransGen.trans
        (SKI.MRed.head I
          (Relation.ReflTransGen.trans
            (eval_app_sound (mapClosed B d₁) d₂ [])
            (SKI.MRed.head (d₂.eval []) (eval_mapClosed_sound B d₁ []))))
        (SKI.B_def (d₁.eval []) (d₂.eval []) I)
    | cons x rest =>
      exact Relation.ReflTransGen.trans
        (SKI.MRed.head x
          (Relation.ReflTransGen.trans
            (eval_app_sound (mapClosed B d₁) d₂ rest)
            (SKI.MRed.head (d₂.eval rest) (eval_mapClosed_sound B d₁ rest))))
        (SKI.B_def (d₁.eval rest) (d₂.eval rest) x)
  | .need d₁, .closed t₂ =>
    rw [app]
    cases env with
    | nil =>
      exact Relation.ReflTransGen.trans
        (SKI.MRed.head I
          (Relation.ReflTransGen.trans
            (eval_app_sound (mapClosed C d₁) (.closed t₂) [])
            (SKI.MRed.head t₂ (eval_mapClosed_sound C d₁ []))))
        (SKI.C_def (d₁.eval []) t₂ I)
    | cons x rest =>
      exact Relation.ReflTransGen.trans
        (SKI.MRed.head x
          (Relation.ReflTransGen.trans
            (eval_app_sound (mapClosed C d₁) (.closed t₂) rest)
            (SKI.MRed.head t₂ (eval_mapClosed_sound C d₁ rest))))
        (SKI.C_def (d₁.eval rest) t₂ x)
  | .need d₁, .weak d₂ =>
    rw [app]
    cases env with
    | nil =>
      exact Relation.ReflTransGen.trans
        (SKI.MRed.head I
          (Relation.ReflTransGen.trans
            (eval_app_sound (mapClosed C d₁) d₂ [])
            (SKI.MRed.head (d₂.eval []) (eval_mapClosed_sound C d₁ []))))
        (SKI.C_def (d₁.eval []) (d₂.eval []) I)
    | cons x rest =>
      exact Relation.ReflTransGen.trans
        (SKI.MRed.head x
          (Relation.ReflTransGen.trans
            (eval_app_sound (mapClosed C d₁) d₂ rest)
            (SKI.MRed.head (d₂.eval rest) (eval_mapClosed_sound C d₁ rest))))
        (SKI.C_def (d₁.eval rest) (d₂.eval rest) x)
  | .need d₁, .need d₂ =>
    rw [app]
    cases env with
    | nil =>
      exact Relation.ReflTransGen.trans
        (SKI.MRed.head I
          (Relation.ReflTransGen.trans
            (eval_app_sound (mapClosed S d₁) d₂ [])
            (SKI.MRed.head (d₂.eval []) (eval_mapClosed_sound S d₁ []))))
        (SKI.MRed.S (d₁.eval []) (d₂.eval []) I)
    | cons x rest =>
      exact Relation.ReflTransGen.trans
        (SKI.MRed.head x
          (Relation.ReflTransGen.trans
            (eval_app_sound (mapClosed S d₁) d₂ rest)
            (SKI.MRed.head (d₂.eval rest) (eval_mapClosed_sound S d₁ rest))))
        (SKI.MRed.S (d₁.eval rest) (d₂.eval rest) x)
termination_by d₁.depth + d₂.depth
decreasing_by all_goals (simp only [depth_weak, depth_need, depth_mapClosed]; omega)

/-- Director combinator size constant `max (size B) (size C)` in `Cslib.SKI`. -/
def directorConst : ℕ := max B.size C.size

/-- Combinator size bound for `KisDen.app`. -/
theorem skiSize_app_le (d₁ d₂ : KisDen) :
    (app d₁ d₂).skiSize ≤
      d₁.skiSize + d₂.skiSize +
        directorConst * (d₁.usedVars + 1) * (d₁.usedVars + d₂.usedVars) := by
  have hB : B.size ≤ directorConst := le_max_left _ _
  have hC : C.size ≤ directorConst := le_max_right _ _
  have h1 : 1 ≤ directorConst := by
    have hBp : 1 ≤ B.size := by decide
    exact le_trans hBp hB
  match d₁, d₂ with
  | .closed t₁, d₂ =>
    rw [app, skiSize_mapClosed]
    simp only [skiSize_closed, usedVars_closed, zero_add, Nat.mul_one]
    have := Nat.mul_le_mul_right d₂.usedVars hB
    omega
  | .weak d₁, .closed t₂ =>
    rw [app, skiSize_weak]
    simpa only [skiSize_weak, usedVars_weak] using skiSize_app_le d₁ (.closed t₂)
  | .weak d₁, .weak d₂ =>
    rw [app, skiSize_weak]
    simpa only [skiSize_weak, usedVars_weak] using skiSize_app_le d₁ d₂
  | .weak d₁, .need d₂ =>
    rw [app, skiSize_need]
    have ih := skiSize_app_le (mapClosed B d₁) d₂
    rw [skiSize_mapClosed, usedVars_mapClosed] at ih
    simp only [skiSize_weak, skiSize_need, usedVars_weak, usedVars_need]
    have hstep : B.size + B.size * d₁.usedVars ≤ directorConst * (d₁.usedVars + 1) := by
      calc
        B.size + B.size * d₁.usedVars = B.size * (d₁.usedVars + 1) := by ring
        _ ≤ directorConst * (d₁.usedVars + 1) := Nat.mul_le_mul_right _ hB
    have hprod :
        directorConst * (d₁.usedVars + 1) +
            directorConst * (d₁.usedVars + 1) * (d₁.usedVars + d₂.usedVars) =
          directorConst * (d₁.usedVars + 1) * (d₁.usedVars + (d₂.usedVars + 1)) := by
      ring
    omega
  | .need d₁, .closed t₂ =>
    rw [app, skiSize_need]
    have ih := skiSize_app_le (mapClosed C d₁) (.closed t₂)
    rw [skiSize_mapClosed, usedVars_mapClosed] at ih
    simp only [skiSize_need, skiSize_closed, usedVars_need, usedVars_closed, add_zero] at ih ⊢
    have hstep : C.size + B.size * d₁.usedVars ≤ directorConst * (d₁.usedVars + 1) := by
      have hb := Nat.mul_le_mul_right d₁.usedVars hB
      have : directorConst + directorConst * d₁.usedVars =
          directorConst * (d₁.usedVars + 1) := by ring
      omega
    have hmono :
        directorConst * (d₁.usedVars + 1) * (d₁.usedVars + 1) ≤
          directorConst * (d₁.usedVars + 1 + 1) * (d₁.usedVars + 1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_succ _))
    have hprod :
        directorConst * (d₁.usedVars + 1) +
            directorConst * (d₁.usedVars + 1) * d₁.usedVars =
          directorConst * (d₁.usedVars + 1) * (d₁.usedVars + 1) := by
      ring
    omega
  | .need d₁, .weak d₂ =>
    rw [app, skiSize_need]
    have ih := skiSize_app_le (mapClosed C d₁) d₂
    rw [skiSize_mapClosed, usedVars_mapClosed] at ih
    simp only [skiSize_need, skiSize_weak, usedVars_need, usedVars_weak]
    have hstep : C.size + B.size * d₁.usedVars ≤ directorConst * (d₁.usedVars + 1) := by
      have hb := Nat.mul_le_mul_right d₁.usedVars hB
      have : directorConst + directorConst * d₁.usedVars =
          directorConst * (d₁.usedVars + 1) := by ring
      omega
    have hmono :
        directorConst * (d₁.usedVars + 1) * (d₁.usedVars + 1 + d₂.usedVars) ≤
          directorConst * (d₁.usedVars + 1 + 1) * (d₁.usedVars + 1 + d₂.usedVars) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_succ _))
    have hprod :
        directorConst * (d₁.usedVars + 1) +
            directorConst * (d₁.usedVars + 1) * (d₁.usedVars + d₂.usedVars) =
          directorConst * (d₁.usedVars + 1) * (d₁.usedVars + 1 + d₂.usedVars) := by
      ring
    omega
  | .need d₁, .need d₂ =>
    rw [app, skiSize_need]
    have ih := skiSize_app_le (mapClosed S d₁) d₂
    rw [skiSize_mapClosed, usedVars_mapClosed] at ih
    simp only [SKI.size, skiSize_need, usedVars_need] at ih ⊢
    have hstep : 1 + B.size * d₁.usedVars ≤ directorConst * (d₁.usedVars + 1) := by
      have hb := Nat.mul_le_mul_right d₁.usedVars hB
      have : directorConst + directorConst * d₁.usedVars =
          directorConst * (d₁.usedVars + 1) := by ring
      omega
    have hmono :
        directorConst * (d₁.usedVars + 1) * (d₁.usedVars + 1 + d₂.usedVars) ≤
          directorConst * (d₁.usedVars + 1 + 1) * (d₁.usedVars + 1 + (d₂.usedVars + 1)) := by
      apply Nat.mul_le_mul
      · exact Nat.mul_le_mul_left _ (Nat.le_succ _)
      · omega
    have hprod :
        directorConst * (d₁.usedVars + 1) +
            directorConst * (d₁.usedVars + 1) * (d₁.usedVars + d₂.usedVars) =
          directorConst * (d₁.usedVars + 1) * (d₁.usedVars + 1 + d₂.usedVars) := by
      ring
    omega
termination_by d₁.depth + d₂.depth
decreasing_by all_goals (simp only [depth_weak, depth_need, depth_mapClosed]; omega)

/-- Close a `KisDen` by abstracting all `d.depth` ambient variables (`main.tex:238-239`). -/
def toClosure (d : KisDen) : SKI :=
  match d with
  | .closed t => t
  | .weak d' => toClosure (mapClosed K d')
  | .need d' => toClosure d'
termination_by d.depth
decreasing_by all_goals (simp only [depth_weak, depth_need, depth_mapClosed]; omega)

@[simp] theorem toClosure_closed (t : SKI) : (KisDen.closed t).toClosure = t := by
  rw [toClosure]

@[simp] theorem toClosure_weak (d : KisDen) :
    (KisDen.weak d).toClosure = (mapClosed K d).toClosure := by
  rw [toClosure]

@[simp] theorem toClosure_need (d : KisDen) : (KisDen.need d).toClosure = d.toClosure := by
  rw [toClosure]

/-- Iterated `lam` of `d.depth` steps produces `.closed d.toClosure`. -/
theorem lam_iterate_depth (d : KisDen) : lam^[d.depth] d = .closed d.toClosure := by
  match d with
  | .closed t => simp
  | .weak d' =>
    rw [depth_weak, Function.iterate_succ_apply, lam_weak, toClosure_weak]
    have h := lam_iterate_depth (mapClosed K d')
    rwa [depth_mapClosed] at h
  | .need d' =>
    rw [depth_need, Function.iterate_succ_apply, lam_need, toClosure_need]
    exact lam_iterate_depth d'
termination_by d.depth
decreasing_by all_goals (simp only [depth_weak, depth_need, depth_mapClosed]; omega)

/-- Close a `KisDen` under an explicit number `n` of outer `λ`-abstractions. -/
def closeN (n : ℕ) (d : KisDen) : SKI :=
  (lam^[n] d).toClosure

/-- `toClosure` of `n`-fold `lam` equals `closeN n`. -/
theorem toClosure_lam_iterate (n : ℕ) (d : KisDen) : (lam^[n] d).toClosure = closeN n d := by
  simp [closeN]

/-- `closeN d.depth d` coincides with `d.toClosure`. -/
theorem closeN_depth (d : KisDen) : closeN d.depth d = d.toClosure := by
  simp [closeN, lam_iterate_depth]

/-- After `n ≥ d.depth` applications of `lam`, the depth is `0`. -/
theorem depth_lam_iterate_eq_zero {n : ℕ} {d : KisDen} (h : d.depth ≤ n) :
    (lam^[n] d).depth = 0 := by
  induction n generalizing d with
  | zero => simpa using Nat.eq_zero_of_le_zero h
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    apply ih
    rw [depth_lam]
    omega

/-- Any `KisDen` of depth `0` is `.closed d.toClosure`. -/
theorem eq_closed_of_depth_zero {d : KisDen} (h : d.depth = 0) : d = .closed d.toClosure := by
  cases d with
  | closed t => simp
  | weak _ => simp at h
  | need _ => simp at h

/-- Soundness of `closeN`: applying `closeN n d` to `env.reverse` (outermost argument first)
reduces in `Cslib.SKI` to `d.eval env` whenever `d.depth ≤ n = env.length`. -/
theorem closeN_applyList_sound {n : ℕ} {d : KisDen} {env : List SKI}
    (hd : d.depth ≤ n) (hlen : env.length = n) :
    Relation.ReflTransGen SKI.Red ((closeN n d).applyList env.reverse) (d.eval env) := by
  induction n generalizing d env with
  | zero =>
    cases env with
    | nil =>
      have h0 : d.depth = 0 := Nat.eq_zero_of_le_zero hd
      have hcl := eq_closed_of_depth_zero h0
      rw [hcl]
      simp only [List.reverse_nil, closeN, Function.iterate_zero, id_eq, toClosure_closed,
        applyList, List.foldl_nil, eval_closed]
      exact .refl
    | cons _ _ => simp at hlen
  | succ n ih =>
    cases env with
    | nil => simp at hlen
    | cons x rest =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      rw [List.reverse_cons, SKI.applyList_concat]
      have hclose : closeN (n + 1) d = closeN n (lam d) := by
        simp [closeN, Function.iterate_succ_apply]
      rw [hclose]
      have hd' : (lam d).depth ≤ n := by rw [depth_lam]; omega
      exact Relation.ReflTransGen.trans
        (SKI.MRed.head x (ih hd' hlen))
        (eval_lam_sound d x rest)

/-- Soundness of `toClosure`: applying `d.toClosure` to `env.reverse` (`env.length = d.depth`)
reduces in `Cslib.SKI` to `d.eval env`. -/
theorem toClosure_applyList_sound (d : KisDen) (env : List SKI) (hlen : env.length = d.depth) :
    Relation.ReflTransGen SKI.Red (d.toClosure.applyList env.reverse) (d.eval env) := by
  rw [← closeN_depth d]
  exact closeN_applyList_sound (le_refl d.depth) hlen

/-- Size bound for `toClosure d`. -/
theorem toClosure_size_le (d : KisDen) :
    d.toClosure.size ≤ d.skiSize + d.depth * (1 + B.size * d.usedVars) := by
  match d with
  | .closed t => simp
  | .weak d' =>
    rw [toClosure_weak]
    have ih := toClosure_size_le (mapClosed K d')
    rw [skiSize_mapClosed, depth_mapClosed, usedVars_mapClosed] at ih
    simp only [SKI.size, skiSize_weak, depth_weak, usedVars_weak] at ih ⊢
    have hmul : (d'.depth + 1) * (1 + B.size * d'.usedVars) =
        d'.depth * (1 + B.size * d'.usedVars) + (1 + B.size * d'.usedVars) := by ring
    omega
  | .need d' =>
    rw [toClosure_need]
    have ih := toClosure_size_le d'
    simp only [skiSize_need, depth_need, usedVars_need]
    have h1 : d'.depth * (1 + B.size * d'.usedVars) ≤
        (d'.depth + 1) * (1 + B.size * (d'.usedVars + 1)) := by
      apply Nat.mul_le_mul (Nat.le_succ _)
      have : B.size * d'.usedVars ≤ B.size * (d'.usedVars + 1) :=
        Nat.mul_le_mul_left _ (Nat.le_succ _)
      omega
    omega
termination_by d.depth
decreasing_by all_goals (simp only [depth_weak, depth_need, depth_mapClosed]; omega)

end KisDen

/-! ### Kiselyov's compositional translation `DBTerm → KisDen` (`main.tex:227-245, 418-427`) -/

/-- Kiselyov's denotation for de Bruijn index `k` (`s^k z`): `weak^k (need (closed I))`. -/
def kisVar : ℕ → KisDen
  | 0 => .need (.closed I)
  | k + 1 => .weak (kisVar k)

@[simp] theorem kisVar_zero : kisVar 0 = .need (.closed I) := by simp [kisVar]
@[simp] theorem kisVar_succ (k : ℕ) : kisVar (k + 1) = .weak (kisVar k) := by simp [kisVar]

@[simp] theorem depth_kisVar (k : ℕ) : (kisVar k).depth = k + 1 := by
  induction k with
  | zero => simp
  | succ k ih => simp [ih]

@[simp] theorem usedVars_kisVar (k : ℕ) : (kisVar k).usedVars = 1 := by
  induction k with
  | zero => simp
  | succ k ih => simp [ih]

@[simp] theorem skiSize_kisVar (k : ℕ) : (kisVar k).skiSize = 1 := by
  induction k with
  | zero => simp [SKI.size]
  | succ k ih => simp [ih]

/-- Kiselyov's compositional translation from untyped de Bruijn `λ`-terms to `KisDen`
(`main.tex:227-245`). -/
def kiselyov : DBTerm → KisDen
  | .var k => kisVar k
  | .abs e => KisDen.lam (kiselyov e)
  | .app e₁ e₂ => KisDen.app (kiselyov e₁) (kiselyov e₂)

@[simp] theorem kiselyov_var (k : ℕ) : kiselyov (.var k) = kisVar k := by simp [kiselyov]
@[simp] theorem kiselyov_abs (e : DBTerm) : kiselyov (.abs e) = KisDen.lam (kiselyov e) := by
  simp [kiselyov]
@[simp] theorem kiselyov_app (e₁ e₂ : DBTerm) :
    kiselyov (.app e₁ e₂) = KisDen.app (kiselyov e₁) (kiselyov e₂) := by simp [kiselyov]

/-- Paired open-term denotation `(closure, unbound_count)` (`main.tex:238-239, 418-426`). -/
def openDenotation (e : DBTerm) : SKI × ℕ :=
  ((kiselyov e).toClosure, (kiselyov e).depth)

/-- Semantic compositionality of `kiselyov` (`main.tex:227-236`):
replacing any subterm `e₁` by `e₂` with the same denotation in any context `C[·]` preserves the
denotation of the whole term `C[e]`. -/
theorem kiselyov_compositional (C : DBTerm.Context) {e₁ e₂ : DBTerm}
    (h : kiselyov e₁ = kiselyov e₂) :
    kiselyov (C.fill e₁) = kiselyov (C.fill e₂) := by
  induction C with
  | hole => exact h
  | abs C ih => simp only [DBTerm.Context.fill_abs, kiselyov_abs, ih]
  | appL C e ih => simp only [DBTerm.Context.fill_appL, kiselyov_app, ih]
  | appR e C ih => simp only [DBTerm.Context.fill_appR, kiselyov_app, ih]

/-- `kiselyov (absIter n e)` equals `KisDen.lam^[n] (kiselyov e)`. -/
theorem kiselyov_absIter (n : ℕ) (e : DBTerm) :
    kiselyov (DBTerm.absIter n e) = KisDen.lam^[n] (kiselyov e) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [DBTerm.absIter_succ, kiselyov_abs, ih, Function.iterate_succ_apply']

/-- Open-term closure theorem (`main.tex:238-239, 418-426`):
the `SKI` component of `openDenotation e` is literally the closed denotation of closing `e` under
`(kiselyov e).depth` outer `λ`-abstractions. -/
theorem kiselyov_absIter_depth (e : DBTerm) :
    kiselyov (DBTerm.absIter (kiselyov e).depth e) = .closed (openDenotation e).1 := by
  rw [kiselyov_absIter, KisDen.lam_iterate_depth]
  rfl

/-- Scoping implies `depth (kiselyov e) ≤ n`. -/
theorem depth_kiselyov_le_of_scoped {n : ℕ} {e : DBTerm} (h : e.Scoped n) :
    (kiselyov e).depth ≤ n := by
  induction e generalizing n with
  | var k => simp only [kiselyov_var, depth_kisVar]; exact h
  | abs e ih =>
    simp only [kiselyov_abs, KisDen.depth_lam]
    have := ih h
    omega
  | app e₁ e₂ ih₁ ih₂ =>
    simp only [kiselyov_app, KisDen.depth_app]
    exact max_le (ih₁ h.1) (ih₂ h.2)

/-- For any de Bruijn term `e`, `(kiselyov e).depth ≤ e.maxScope`. -/
theorem depth_kiselyov_le_maxScope (e : DBTerm) : (kiselyov e).depth ≤ e.maxScope := by
  induction e with
  | var k => simp
  | abs e ih =>
    simp only [kiselyov_abs, KisDen.depth_lam, DBTerm.maxScope_abs]
    omega
  | app e₁ e₂ ih₁ ih₂ =>
    simp only [kiselyov_app, KisDen.depth_app, DBTerm.maxScope_app]
    exact max_le_max ih₁ ih₂

/-- Operational soundness of `kisVar`: `(kiselyov (.var k)).eval env ↠ env[k]`. -/
theorem kiselyov_var_eval {k : ℕ} {env : List SKI} (hk : k < env.length) :
    Relation.ReflTransGen SKI.Red ((kiselyov (.var k)).eval env) env[k] := by
  induction k generalizing env with
  | zero =>
    cases env with
    | nil => simp at hk
    | cons x rest => simpa using SKI.MRed.I x
  | succ k ih =>
    cases env with
    | nil => simp at hk
    | cons x rest =>
      simp only [List.length_cons, Nat.add_lt_add_iff_right] at hk
      simpa using ih hk

/-- Operational soundness of `kiselyov` on applications. -/
theorem kiselyov_app_eval (e₁ e₂ : DBTerm) (env : List SKI) :
    Relation.ReflTransGen SKI.Red
      ((kiselyov (.app e₁ e₂)).eval env)
      ((kiselyov e₁).eval env ⬝ (kiselyov e₂).eval env) :=
  KisDen.eval_app_sound (kiselyov e₁) (kiselyov e₂) env

/-- Operational soundness of `kiselyov` on abstractions. -/
theorem kiselyov_abs_eval (e : DBTerm) (x : SKI) (env : List SKI) :
    Relation.ReflTransGen SKI.Red
      ((kiselyov (.abs e)).eval env ⬝ x)
      ((kiselyov e).eval (x :: env)) :=
  KisDen.eval_lam_sound (kiselyov e) x env

/-- β-reduction soundness of `kiselyov`: `(λ. e₁) e₂` evaluates in `Cslib.SKI` to evaluating `e₁`
with `(kiselyov e₂).eval env` prepended to the environment. -/
theorem kiselyov_beta_eval (e₁ e₂ : DBTerm) (env : List SKI) :
    Relation.ReflTransGen SKI.Red
      ((kiselyov (.app (.abs e₁) e₂)).eval env)
      ((kiselyov e₁).eval ((kiselyov e₂).eval env :: env)) :=
  Relation.ReflTransGen.trans
    (kiselyov_app_eval (.abs e₁) e₂ env)
    (kiselyov_abs_eval e₁ ((kiselyov e₂).eval env) env)

/-- Linear size bound for `kiselyov` under bounded active-variable depth (`main.tex:98-99, 126,
549-552`): if `e.maxScope ≤ D`, then `(kiselyov e).skiSize` is bounded linearly in `e.nodeSize`
(and hence also in `e.dbSize`). -/
theorem kiselyov_skiSize_linear_of_bounded_depth {D : ℕ} {e : DBTerm} (hD : e.maxScope ≤ D) :
    (kiselyov e).skiSize ≤
      (1 + 2 * KisDen.directorConst * (D + 1) * (D + 1)) * e.nodeSize := by
  set C := 1 + 2 * KisDen.directorConst * (D + 1) * (D + 1)
  induction e with
  | var k =>
    simp only [kiselyov_var, skiSize_kisVar, DBTerm.nodeSize_var, Nat.mul_one]
    omega
  | abs e ih =>
    have he : e.maxScope ≤ D := hD
    have ih' := ih he
    have hu : (kiselyov e).usedVars ≤ D :=
      le_trans (KisDen.usedVars_le_depth _) (le_trans (depth_kiselyov_le_maxScope e) he)
    have hlam := KisDen.skiSize_lam_le (kiselyov e)
    have hB : B.size ≤ KisDen.directorConst := le_max_left _ _
    have hstep : 1 + B.size * (kiselyov e).usedVars ≤ C := by
      have h1 : B.size * (kiselyov e).usedVars ≤ KisDen.directorConst * D :=
        Nat.mul_le_mul hB hu
      have hD2 : D ≤ 2 * (D + 1) * (D + 1) := by nlinarith
      have h2 : KisDen.directorConst * D ≤
          2 * KisDen.directorConst * (D + 1) * (D + 1) := by
        have hmul := Nat.mul_le_mul_left KisDen.directorConst hD2
        have hrew : KisDen.directorConst * (2 * (D + 1) * (D + 1)) =
            2 * KisDen.directorConst * (D + 1) * (D + 1) := by ring
        omega
      omega
    simp only [kiselyov_abs, DBTerm.nodeSize_abs]
    nlinarith
  | app e₁ e₂ ih₁ ih₂ =>
    simp only [DBTerm.maxScope_app, max_le_iff] at hD
    have ih₁' := ih₁ hD.1
    have ih₂' := ih₂ hD.2
    have hu₁ : (kiselyov e₁).usedVars ≤ D :=
      le_trans (KisDen.usedVars_le_depth _) (le_trans (depth_kiselyov_le_maxScope e₁) hD.1)
    have hu₂ : (kiselyov e₂).usedVars ≤ D :=
      le_trans (KisDen.usedVars_le_depth _) (le_trans (depth_kiselyov_le_maxScope e₂) hD.2)
    have happ := KisDen.skiSize_app_le (kiselyov e₁) (kiselyov e₂)
    have hstep :
        KisDen.directorConst * ((kiselyov e₁).usedVars + 1) *
            ((kiselyov e₁).usedVars + (kiselyov e₂).usedVars) ≤ C := by
      have h1 : (kiselyov e₁).usedVars + 1 ≤ D + 1 := Nat.add_le_add_right hu₁ 1
      have h2 : (kiselyov e₁).usedVars + (kiselyov e₂).usedVars ≤ 2 * (D + 1) := by omega
      have h3 :
          KisDen.directorConst * ((kiselyov e₁).usedVars + 1) *
              ((kiselyov e₁).usedVars + (kiselyov e₂).usedVars) ≤
            KisDen.directorConst * (D + 1) * (2 * (D + 1)) := by
        apply Nat.mul_le_mul
        · exact Nat.mul_le_mul_left _ h1
        · exact h2
      have h4 : KisDen.directorConst * (D + 1) * (2 * (D + 1)) =
          2 * KisDen.directorConst * (D + 1) * (D + 1) := by ring
      omega
    simp only [kiselyov_app, DBTerm.nodeSize_app]
    nlinarith

/-- Corollary: under bounded scope depth `D`, the closed `SKI` size of `(openDenotation e).1`
is also bounded linearly in `e.dbSize` (`main.tex:98-99, 549-552`). -/
theorem openDenotation_size_linear_of_bounded_depth {D : ℕ} {e : DBTerm} (hD : e.maxScope ≤ D) :
    (openDenotation e).1.size ≤
      (1 + 2 * KisDen.directorConst * (D + 1) * (D + 1) +
        D * (1 + B.size * D)) * e.dbSize := by
  have h1 := KisDen.toClosure_size_le (kiselyov e)
  have h2 := kiselyov_skiSize_linear_of_bounded_depth hD
  have hdepth : (kiselyov e).depth ≤ D :=
    le_trans (depth_kiselyov_le_maxScope e) hD
  have hused : (kiselyov e).usedVars ≤ D :=
    le_trans (KisDen.usedVars_le_depth _) hdepth
  have h3 : (kiselyov e).depth * (1 + B.size * (kiselyov e).usedVars) ≤
      D * (1 + B.size * D) := by
    apply Nat.mul_le_mul hdepth
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hused) 1
  have hnode : e.nodeSize ≤ e.dbSize := e.nodeSize_le_dbSize
  have hpos : 1 ≤ e.dbSize := le_trans e.one_le_nodeSize hnode
  have h2' : (kiselyov e).skiSize ≤
      (1 + 2 * KisDen.directorConst * (D + 1) * (D + 1)) * e.dbSize :=
    le_trans h2 (Nat.mul_le_mul_left _ hnode)
  have h3' : (kiselyov e).depth * (1 + B.size * (kiselyov e).usedVars) ≤
      D * (1 + B.size * D) * e.dbSize :=
    le_trans h3 (Nat.le_mul_of_pos_right _ hpos)
  change (kiselyov e).toClosure.size ≤ _
  rw [Nat.add_mul]
  omega

/-! ### Section 3.2 opening example: `x y z` in `λ x. λ y. λ z. x y z` (`main.tex:421-426`) -/

/-- The open de Bruijn term `x y z` inside `λ x. λ y. λ z. x y z` (`main.tex:422-426`):
`x = var 2`, `y = var 1`, `z = var 0`. -/
def xyzDB : DBTerm :=
  .app (.app (.var 2) (.var 1)) (.var 0)

/-- Verification of Lester's `x y z` open-denotation example (`main.tex:421-426`):
`openDenotation xyzDB` records `3` unbound variables, coincides with the closed denotation of
`λ x. λ y. λ z. x y z`, and reduces on any `[vx, vy, vz]` to `vx ⬝ vy ⬝ vz`. -/
theorem xyz_openDenotation_example (vx vy vz : SKI) :
    (openDenotation xyzDB).2 = 3 ∧
    kiselyov (DBTerm.absIter 3 xyzDB) = .closed (openDenotation xyzDB).1 ∧
    Relation.ReflTransGen SKI.Red
      ((openDenotation xyzDB).1.applyList [vx, vy, vz]) (vx ⬝ vy ⬝ vz) := by
  have hd : (kiselyov xyzDB).depth = 3 := by
    simp [xyzDB, KisDen.depth_app]
  refine ⟨hd, ?_, ?_⟩
  · simpa [hd] using kiselyov_absIter_depth xyzDB
  · have hcl := KisDen.toClosure_applyList_sound (kiselyov xyzDB) [vz, vy, vx]
      (by simp [hd])
    have hstep :
        Relation.ReflTransGen SKI.Red ((kiselyov xyzDB).eval [vz, vy, vx]) (vx ⬝ vy ⬝ vz) := by
      have h1 := kiselyov_app_eval (.app (.var 2) (.var 1)) (.var 0) [vz, vy, vx]
      have h2 := kiselyov_app_eval (.var 2) (.var 1) [vz, vy, vx]
      have hx : Relation.ReflTransGen SKI.Red ((kiselyov (.var 2)).eval [vz, vy, vx]) vx :=
        kiselyov_var_eval (k := 2) (env := [vz, vy, vx]) (by simp)
      have hy : Relation.ReflTransGen SKI.Red ((kiselyov (.var 1)).eval [vz, vy, vx]) vy :=
        kiselyov_var_eval (k := 1) (env := [vz, vy, vx]) (by simp)
      have hz : Relation.ReflTransGen SKI.Red ((kiselyov (.var 0)).eval [vz, vy, vx]) vz :=
        kiselyov_var_eval (k := 0) (env := [vz, vy, vx]) (by simp)
      exact Relation.ReflTransGen.trans h1
        (SKI.parallel_mRed
          (Relation.ReflTransGen.trans h2 (SKI.parallel_mRed hx hy))
          hz)
    simpa [openDenotation] using Relation.ReflTransGen.trans hcl hstep

/-! ### Converting named `λ`-terms (`Cslib`) to de Bruijn `DBTerm` -/

/-- Find the de Bruijn index of `x` in an innermost-first binder list `ctx`. -/
def lookupIndex {Var : Type*} [DecidableEq Var] (x : Var) : List Var → Option ℕ
  | [] => none
  | y :: rest => if x = y then some 0 else (lookupIndex x rest).map (· + 1)

@[simp] theorem lookupIndex_nil {Var : Type*} [DecidableEq Var] (x : Var) :
    lookupIndex x [] = none := by simp [lookupIndex]

@[simp] theorem lookupIndex_cons {Var : Type*} [DecidableEq Var] (x y : Var) (rest : List Var) :
    lookupIndex x (y :: rest) =
      if x = y then some 0 else (lookupIndex x rest).map (· + 1) := by simp [lookupIndex]

/-- If `x ∈ ctx`, `lookupIndex x ctx` returns `some k` with `k < ctx.length` and `ctx[k] = x`. -/
theorem lookupIndex_of_mem {Var : Type*} [DecidableEq Var] {x : Var} {ctx : List Var}
    (hx : x ∈ ctx) :
    ∃ k, lookupIndex x ctx = some k ∧ ∃ hk : k < ctx.length, ctx[k] = x := by
  induction ctx with
  | nil => cases hx
  | cons y rest ih =>
    by_cases hxy : x = y
    · subst hxy
      exact ⟨0, by simp [lookupIndex], ⟨Nat.zero_lt_succ _, rfl⟩⟩
    · have hx' : x ∈ rest := by
        cases hx with
        | head => exact (hxy rfl).elim
        | tail _ h => exact h
      obtain ⟨k, hk, hlt, hget⟩ := ih hx'
      refine ⟨k + 1, by simp [lookupIndex, hxy, hk], ⟨Nat.succ_lt_succ hlt, ?_⟩⟩
      simpa using hget

/-- Convert a named `λ`-term (`Cslib.LambdaCalculus.Named.Untyped.Term`) to a `DBTerm` under an
innermost-first binder list `ctx`. Returns `0` for out-of-scope free variables when totalized;
use `namedToDB_scoped` when `e.fv ⊆ ctx.toFinset`. -/
def namedToDB {Var : Type*} [DecidableEq Var] (ctx : List Var) : Term Var → DBTerm
  | .var x => .var ((lookupIndex x ctx).getD 0)
  | .abs x e => .abs (namedToDB (x :: ctx) e)
  | .app e₁ e₂ => .app (namedToDB ctx e₁) (namedToDB ctx e₂)

@[simp] theorem namedToDB_var {Var : Type*} [DecidableEq Var] (ctx : List Var) (x : Var) :
    namedToDB ctx (.var x) = .var ((lookupIndex x ctx).getD 0) := by simp [namedToDB]
@[simp] theorem namedToDB_abs {Var : Type*} [DecidableEq Var] (ctx : List Var) (x : Var)
    (e : Term Var) :
    namedToDB ctx (.abs x e) = .abs (namedToDB (x :: ctx) e) := by simp [namedToDB]
@[simp] theorem namedToDB_app {Var : Type*} [DecidableEq Var] (ctx : List Var)
    (e₁ e₂ : Term Var) :
    namedToDB ctx (.app e₁ e₂) = .app (namedToDB ctx e₁) (namedToDB ctx e₂) := by simp [namedToDB]

/-- If all free variables of `e` lie in `ctx`, then `namedToDB ctx e` is `ctx.length`-scoped. -/
theorem namedToDB_scoped {Var : Type*} [DecidableEq Var] {ctx : List Var} {e : Term Var}
    (h : ∀ x ∈ e.fv, x ∈ ctx) : (namedToDB ctx e).Scoped ctx.length := by
  induction e generalizing ctx with
  | var x =>
    have hx : x ∈ ctx := h x (by simp)
    obtain ⟨k, hk, hlt, _⟩ := lookupIndex_of_mem hx
    simpa [namedToDB, hk] using hlt
  | abs x e ih =>
    simp only [namedToDB_abs, DBTerm.scoped_abs]
    have hsub : ∀ y ∈ e.fv, y ∈ x :: ctx := by
      intro y hy
      by_cases hyx : y = x
      · subst hyx; exact List.mem_cons_self
      · exact List.mem_cons_of_mem x (h y (by simp [hy, hyx]))
    simpa [List.length_cons] using ih (ctx := x :: ctx) hsub
  | app e₁ e₂ ih₁ ih₂ =>
    exact ⟨ih₁ (fun x hx => h x (by simp [hx])), ih₂ (fun x hx => h x (by simp [hx]))⟩

/-- Closing a named `λ`-term by wrapping a list of outermost-first binders `vars` and converting
at the empty context equals `absIter vars.length` of `namedToDB vars.reverse e`. -/
theorem namedToDB_foldr_abs {Var : Type*} [DecidableEq Var] (vars ctx : List Var) (e : Term Var) :
    namedToDB ctx (vars.foldr Term.abs e) =
      DBTerm.absIter vars.length (namedToDB (vars.reverse ++ ctx) e) := by
  induction vars generalizing ctx with
  | nil => simp
  | cons x rest ih =>
    simp only [List.foldr_cons, namedToDB_abs, List.length_cons, DBTerm.absIter_succ,
      List.reverse_cons, List.append_assoc, List.singleton_append]
    exact congrArg DBTerm.abs (ih (x :: ctx))

end Papers.arxiv_1910_03217
