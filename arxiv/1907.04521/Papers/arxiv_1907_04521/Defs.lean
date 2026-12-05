module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan V. Latkin, "The complexity of the
   first-order theory of pure equality", arXiv:1907.04521, https://arxiv.org/abs/1907.04521,
   DOI: https://doi.org/10.32523/2077-9879-2022-13-1-44-68. Original paper copyright (c) 2019
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.Time
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.PolyTime
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Core Definitions, Boolean Syntax, and Turing Machine Models for `arXiv:1907.04521`

This module formalizes the foundational definitions, multi-tape and single-tape Turing machine
models, Boolean algebra formula syntax, evaluation semantics, free-variable sets, and
natural-language symbol lengths across Sections 1–3 of Ivan V. Latkin, *"The complexity of the
first-order theory of pure equality"* (`arXiv:1907.04521`):

* **Section 1 (`main.tex:48-55`)**: `iteratedExp` ($\exp_k(n)$) and `expStep` ($e(s) = 2^s$).
* **Section 2 (`main.tex:270-378`)**: inaccessible states and explicitly non-executable transitions
  (`IsInaccessibleState`, `IsExplicitlyNonExecutable`), iterative pruning to the irreducible clone
  (`irreducibleClone`, $r(P)$), monoclonality (`AreMonoclonal`), limit upper bounds for all
  polynomials (`IsLUBP`, ), and the generalized Fischer–Rabin simulation hypotheses
  (`FischerRabinCase`, `FischerRabinHyp`).
* **Section 3 (`main.tex:471-654`)**: first-order terms (`BATerm`) and formulas (`BAFormula`) in the
  signature $\langle \cap, \cup, C, 0, 1, \approx \rangle$ of the two-element Boolean algebra
  $\mathcal{B}$, exact natural-language symbol counts including decimal subscript lengths
  (`decDigitsLen`, `BAVar.symLen`, `BATerm.symLen`, `BAFormula.symLen`), free-variable sets
  (`BATerm.freeVars`, `BAFormula.freeVars`, `BAFormula.Closed`), lexicographic tuple order
  (`baTupleLt`), binary $\pm 1$ tuple circuits (`baIncTuple`, `baDecTuple`), and single-tape
  deterministic Turing machines (`TapeAlphabet`, `SingleInstr`, `SingleTapeTM`, `SingleTapeCfg`).
-/

public section

open Turing Turing.MultiTapeTM Cslib.Complexity

namespace Papers.arxiv_1907_04521

/-! ## Section 1: Iterated exponentials (`main.tex:48-55`) -/

/-- The `k`-iterated exponential `exp_k(n)` (`main.tex:48-51`): `exp_0(n) = 2 ^ n` and
`exp_{k+1}(n) = 2 ^ exp_k(n)`. -/
@[expose]
def iteratedExp : ℕ → ℕ → ℕ
  | 0, n => 2 ^ n
  | k + 1, n => 2 ^ iteratedExp k n

@[simp] theorem iteratedExp_zero (n : ℕ) : iteratedExp 0 n = 2 ^ n := by rfl
@[simp] theorem iteratedExp_succ (k n : ℕ) :
    iteratedExp (k + 1) n = 2 ^ iteratedExp k n := by rfl

/-- Base-2 exponential `e(s) = 2 ^ s` used for step and tape-zone counts across Sections 3–7
(`main.tex:641, 678, 695, 882, 1229`). -/
@[expose] def expStep (s : ℕ) : ℕ := 2 ^ s

@[simp] theorem expStep_zero : expStep 0 = 1 := by rfl
@[simp] theorem expStep_succ (s : ℕ) : expStep (s + 1) = expStep s + expStep s := by
  simp [expStep, Nat.pow_succ, Nat.mul_two]
theorem expStep_eq_pow (s : ℕ) : expStep s = 2 ^ s := by rfl
@[simp] theorem expStep_pos (s : ℕ) : 0 < expStep s := by rw [expStep]; positivity
theorem one_le_expStep (s : ℕ) : 1 ≤ expStep s := expStep_pos s

theorem expStep_lt_two_pow_succ (n : ℕ) : expStep n < 2 ^ (n + 1) := by
  have h : 0 < 2 ^ n := by positivity
  rw [expStep, Nat.pow_succ]; omega

/-! ## Section 2: Irreducible clones, monoclonality, LUBP, and Fischer–Rabin (`main.tex:270-378`) -/

/-- Unguarded literal predicate from Definition 1 (`main.tex:270-276`) omitting `b ≠ q₀`, recorded
for the Formalization Notes sharpness check when `q₀` has no incoming transitions. -/
@[expose]
def IsInaccessibleStateUnguarded (d : Universal.Desc) (b : ℕ) : Prop :=
  ∀ e ∈ d.table, e.2.state ≠ some b

/-- Non-initial state `b` is *inaccessible* in machine description `d` if `b ≠ d.q₀` and no
transition in `d.table` targets `some b` (Definition 1, `main.tex:270-276`, with the non-initial
guard `b ≠ d.q₀`). -/
@[expose]
def IsInaccessibleState (d : Universal.Desc) (b : ℕ) : Prop :=
  b ≠ d.q₀ ∧ ∀ e ∈ d.table, e.2.state ≠ some b

theorem isInaccessibleState_iff {d : Universal.Desc} {b : ℕ} :
    IsInaccessibleState d b ↔ b ≠ d.q₀ ∧ ∀ e ∈ d.table, e.2.state ≠ some b := by rfl

instance instDecidableIsInaccessibleState (d : Universal.Desc) (b : ℕ) :
    Decidable (IsInaccessibleState d b) :=
  inferInstanceAs (Decidable (b ≠ d.q₀ ∧ ∀ e ∈ d.table, e.2.state ≠ some b))

/-- A transition `e` in `d` is *explicitly non-executable* if its source state `e.1.state` is
inaccessible in `d` (Definition 1, `main.tex:270-276`). -/
@[expose]
def IsExplicitlyNonExecutable (d : Universal.Desc) (e : Universal.Key × Universal.Act) : Prop :=
  IsInaccessibleState d e.1.state

theorem isExplicitlyNonExecutable_iff {d : Universal.Desc} {e : Universal.Key × Universal.Act} :
    IsExplicitlyNonExecutable d e ↔ IsInaccessibleState d e.1.state := by rfl

instance instDecidableIsExplicitlyNonExecutable (d : Universal.Desc)
    (e : Universal.Key × Universal.Act) : Decidable (IsExplicitlyNonExecutable d e) :=
  instDecidableIsInaccessibleState d e.1.state

/-- One pass removing all explicitly non-executable transitions from `d` (`P ↦ P₁` in
`main.tex:286-296`). -/
@[expose]
def pruneNonExecutableStep (d : Universal.Desc) : Universal.Desc :=
  { d with table := d.table.filter fun e ↦ !decide (IsExplicitlyNonExecutable d e) }

@[simp] theorem pruneNonExecutableStep_tapes (d : Universal.Desc) :
    (pruneNonExecutableStep d).tapes = d.tapes := by rfl
@[simp] theorem pruneNonExecutableStep_q₀ (d : Universal.Desc) :
    (pruneNonExecutableStep d).q₀ = d.q₀ := by rfl
@[simp] theorem pruneNonExecutableStep_table (d : Universal.Desc) :
    (pruneNonExecutableStep d).table =
      d.table.filter fun e ↦ !decide (IsExplicitlyNonExecutable d e) := by rfl

theorem pruneNonExecutableStep_mk (tapes q₀ : ℕ) (table : List (Universal.Key × Universal.Act)) :
    pruneNonExecutableStep ⟨tapes, q₀, table⟩ =
      ⟨tapes, q₀, table.filter fun e ↦
        !decide (IsExplicitlyNonExecutable ⟨tapes, q₀, table⟩ e)⟩ := by rfl

/-- Bounded iteration of `pruneNonExecutableStep` terminating once no explicitly non-executable
transitions remain. -/
@[expose]
def irreducibleCloneAux : ℕ → Universal.Desc → Universal.Desc
  | 0, d => d
  | fuel + 1, d =>
    let d' := pruneNonExecutableStep d
    if d'.table.length < d.table.length then irreducibleCloneAux fuel d' else d

@[simp] theorem irreducibleCloneAux_zero (d : Universal.Desc) :
    irreducibleCloneAux 0 d = d := by rfl

theorem irreducibleCloneAux_succ (fuel : ℕ) (d : Universal.Desc) :
    irreducibleCloneAux (fuel + 1) d =
      if (pruneNonExecutableStep d).table.length < d.table.length then
        irreducibleCloneAux fuel (pruneNonExecutableStep d)
      else d := by rfl

/-- The *irreducible clone* `r(P)` obtained by iteratively removing explicitly non-executable
transitions until stabilization (`main.tex:295-298`). -/
@[expose]
def irreducibleClone (d : Universal.Desc) : Universal.Desc :=
  irreducibleCloneAux d.table.length d

theorem irreducibleClone_eq_aux (d : Universal.Desc) :
    irreducibleClone d = irreducibleCloneAux d.table.length d := by rfl

theorem irreducibleClone_eq_self_of_prune_eq {d : Universal.Desc}
    (h : pruneNonExecutableStep d = d) : irreducibleClone d = d := by
  rw [irreducibleClone]; generalize d.table.length = fuel
  cases fuel with
  | zero => rfl
  | succ f => rw [irreducibleCloneAux_succ, h]; simp

/-- Two Turing machine programs `P` and `T` are *monoclonal* if `r(P) = r(T)`
(`main.tex:299-302`). -/
@[expose]
def AreMonoclonal (d₁ d₂ : Universal.Desc) : Prop :=
  irreducibleClone d₁ = irreducibleClone d₂

/-- Characterization of `AreMonoclonal`. -/
theorem areMonoclonal_iff {d₁ d₂ : Universal.Desc} :
    AreMonoclonal d₁ d₂ ↔ irreducibleClone d₁ = irreducibleClone d₂ := by rfl

/-- Definition 2 (, `main.tex:317-322`): `F : ℕ → ℕ` is a *limit upper bound for the
class of all polynomials* (LUBP) if `F` is monotone nondecreasing on all sufficiently large inputs
and eventually strictly exceeds every univariate polynomial over `ℕ`. -/
@[expose]
def IsLUBP (F : ℕ → ℕ) : Prop :=
  (∃ n₀ : ℕ, ∀ m₁ m₂ : ℕ, n₀ ≤ m₁ → m₁ ≤ m₂ → F m₁ ≤ F m₂) ∧
    ∀ p : Polynomial ℕ, ∃ n₁ : ℕ, ∀ m : ℕ, n₁ ≤ m → p.eval m < F m

/-- Characterization of `IsLUBP`. -/
theorem isLUBP_iff {F : ℕ → ℕ} :
    IsLUBP F ↔
      (∃ n₀ : ℕ, ∀ m₁ m₂ : ℕ, n₀ ≤ m₁ → m₁ ≤ m₂ → F m₁ ≤ F m₂) ∧
        ∀ p : Polynomial ℕ, ∃ n₁ : ℕ, ∀ m : ℕ, n₁ ≤ m → p.eval m < F m := by rfl

/-- Machine description `d` accepts bit-string `X` within `t` steps under the universal multi-tape
semantics (`Hierarchy.lean` convention: halts within `t` steps with output `[eBit true]`). -/
@[expose]
def descAcceptsWithin (d : Universal.Desc) (X : List Bool) (t : ℕ) : Prop :=
  let r := Universal.universal (d, X.map Universal.eBit, t)
  r.2 = true ∧ r.1 = [Universal.eBit true]

instance instDecidableDescAcceptsWithin (d : Universal.Desc) (X : List Bool) (t : ℕ) :
    Decidable (descAcceptsWithin d X t) :=
  inferInstanceAs (Decidable (let r := Universal.universal (d, X.map Universal.eBit, t);
    r.2 = true ∧ r.1 = [Universal.eBit true]))

theorem descAcceptsWithin_iff {d : Universal.Desc} {X : List Bool} {t : ℕ} :
    descAcceptsWithin d X t ↔
      (Universal.universal (d, X.map Universal.eBit, t)).2 = true ∧
        (Universal.universal (d, X.map Universal.eBit, t)).1 = [Universal.eBit true] := by rfl

/-- Length-bound regime `(a)` vs. `(b)` in Condition `(iii)` of Proposition 1 (,
`main.tex:364-368`). -/
inductive FischerRabinCase where
  /-- Nonlinear polynomial blowup `|X| ≤ |c_O S(P,X)| ≤ D · |c_O P|^b · |X|^s`. -/
  | caseA (D b s : ℝ)
  /-- Linear blowup `|X| ≤ |c_O S(P,X)| ≤ D · (|c_O P| + |X|)`. -/
  | caseB (D : ℝ)

/-- Derived exponent `s₁` in Conclusion `(1)` of Proposition 1 (`main.tex:373-374`). -/
@[expose]
noncomputable def FischerRabinCase.s1 (c : FischerRabinCase) (δ : ℝ) : ℝ :=
  match c with
  | .caseA _ _ s => s + δ
  | .caseB _ => 1

@[simp] theorem FischerRabinCase.s1_caseA (D b s δ : ℝ) :
    (FischerRabinCase.caseA D b s).s1 δ = s + δ := by rfl
@[simp] theorem FischerRabinCase.s1_caseB (D δ : ℝ) :
    (FischerRabinCase.caseB D).s1 δ = 1 := by rfl

/-- Derived constant `D₁` in Conclusion `(1)` of Proposition 1 (`main.tex:373-374`). -/
@[expose]
noncomputable def FischerRabinCase.D1 (c : FischerRabinCase) (δ : ℝ) : ℝ :=
  match c with
  | .caseA D _ _ => D
  | .caseB D => D + δ

@[simp] theorem FischerRabinCase.D1_caseA (D b s δ : ℝ) :
    (FischerRabinCase.caseA D b s).D1 δ = D := by rfl
@[simp] theorem FischerRabinCase.D1_caseB (D δ : ℝ) :
    (FischerRabinCase.caseB D).D1 δ = D + δ := by rfl

/-- Hypotheses `(i)`–`(iii)` of Proposition 1 (, `main.tex:352-369`) for a language
`L : Set α` encoded via `encL : α ↪ List Bool`, a LUBP `F : ℕ → ℕ`, and a formula/word constructor
`S : Universal.Desc → List Bool → α`. -/
structure FischerRabinHyp {α : Type} (encL : α ↪ List Bool) (L : Set α) (F : ℕ → ℕ)
    (S : Universal.Desc → List Bool → α) (c : FischerRabinCase) : Prop where
  /-- `F` is a limit upper bound for all polynomials. -/
  lubp : IsLUBP F
  /-- Condition `(i)`: `c_O S(P, X)` is computable in polynomial time in `|X|` and `|c_O P|`. -/
  polyConstruct :
    ComputableInPolyTime (fun p : Universal.Desc × List Bool ↦ S p.1 p.2)
      (encPair Universal.eDesc encBits) encL
  /-- Condition `(ii)`: `S(P, X) ∈ L` iff `P` accepts `X` within `F(|X|)` steps. -/
  simulates : ∀ (P : Universal.Desc) (X : List Bool), S P X ∈ L ↔ descAcceptsWithin P X (F X.length)
  /-- Positivity and asymptotic length bounds of Condition `(iii)` (`main.tex:364-368`). -/
  lengthBound :
    match c with
    | .caseA D b s =>
      0 < D ∧ 0 < b ∧ 0 < s ∧
        ∃ N₀ : ℕ, ∀ (P : Universal.Desc) (X : List Bool), N₀ ≤ X.length →
          (X.length : ℝ) ≤ ((encL (S P X)).length : ℝ) ∧
            ((encL (S P X)).length : ℝ) ≤
              D * ((Universal.eDesc P).length : ℝ) ^ b * (X.length : ℝ) ^ s
    | .caseB D =>
      0 < D ∧
        ∃ N₀ : ℕ, ∀ (P : Universal.Desc) (X : List Bool), N₀ ≤ X.length →
          (X.length : ℝ) ≤ ((encL (S P X)).length : ℝ) ∧
            ((encL (S P X)).length : ℝ) ≤
              D * (((Universal.eDesc P).length : ℝ) + (X.length : ℝ))

/-! ## Section 3: Boolean algebra syntax, lengths, and single-tape machines (`main.tex:471-654`) -/

/-- Number of Arabic numerals required to write `m : ℕ` in base 10 (`⌊lg m⌋ + 1` for `m ≥ 1`, and
`1` for `"0"`, `main.tex:476, 1233-1238`). -/
@[expose]
def decDigitsLen (m : ℕ) : ℕ :=
  max 1 (Nat.digits 10 m).length

@[simp]
theorem decDigitsLen_zero : decDigitsLen 0 = 1 := by
  simp [decDigitsLen]

@[simp]
theorem decDigitsLen_one : decDigitsLen 1 = 1 := by
  decide

theorem one_le_decDigitsLen (m : ℕ) : 1 ≤ decDigitsLen m :=
  le_max_left 1 _

theorem digits10_length_le_decDigitsLen (m : ℕ) :
    (Nat.digits 10 m).length ≤ decDigitsLen m :=
  le_max_right 1 _

theorem decDigitsLen_of_digits_pos {m : ℕ} (h : 1 ≤ (Nat.digits 10 m).length) :
    decDigitsLen m = (Nat.digits 10 m).length :=
  max_eq_right h

theorem decDigitsLen_ten_mul {m : ℕ} (hm : 0 < m) :
    decDigitsLen (10 * m) = decDigitsLen m + 1 := by
  have h10 : 0 < 10 * m := by omega
  have hlenM : 1 ≤ (Nat.digits 10 m).length := by
    cases h : Nat.digits 10 m with
    | nil => simp [Nat.digits_eq_nil_iff_eq_zero] at h; omega
    | cons _ _ => simp
  rw [decDigitsLen, decDigitsLen, Nat.digits_of_two_le_of_pos (by decide) h10]
  simp only [Nat.mul_div_right m (by decide : 0 < 10), List.length_cons]
  omega

/-- The Latin variable families used in Sections 4–6 (`main.tex:475, 683, 703, 716, 769, 883,
1296`). -/
inductive BAVarKind where
  /-- Tape cell address bit `x_{t, j}`. -/
  | x
  /-- Scanned head position bit `z_{t, j}`. -/
  | z
  /-- Internal state bit `q_{t, m}`. -/
  | q
  /-- Scanned symbol code bit `d_{t, m}`. -/
  | d
  /-- Cell symbol code bit `f_{t, m}`. -/
  | f
  /-- Universally quantified head address bit `u_{k, j}`. -/
  | u
  /-- Universally quantified copy address bit `w_{k, j}`. -/
  | w
  /-- Existentially quantified copied symbol bit `g_{k, m}`. -/
  | g
  /-- Universally quantified retrieved symbol bit `h_{k, m}`. -/
  | h
  /-- Midpoint configuration tuple variable `v_{s, j}`. -/
  | v
  /-- Left universal configuration tuple variable `a_{s, j}`. -/
  | a
  /-- Right universal configuration tuple variable `b_{s, j}`. -/
  | b
  deriving DecidableEq, Inhabited

/-- A doubly-indexed object variable `ξ_{idx1, idx2}` in the natural language of Section 3.1
(`main.tex:475-476, 625-627`). -/
@[ext]
structure BAVar where
  /-- Variable letter (`x, z, q, d, f, u, w, g, h, v, a, b`). -/
  kind : BAVarKind
  /-- First subscript (step color `t`, instruction index `k`, or recursion level `s`). -/
  idx1 : ℕ
  /-- Second subscript (bit coordinate within the tuple). -/
  idx2 : ℕ
  deriving DecidableEq, Inhabited

/-- Exact natural-language symbol count of `v : BAVar`: 1 Latin letter + decimal digits of `idx1` +
1 comma + decimal digits of `idx2` (`main.tex:475-476, 630, 1233-1238`). -/
@[expose]
def BAVar.symLen (v : BAVar) : ℕ :=
  2 + decDigitsLen v.idx1 + decDigitsLen v.idx2

@[simp]
theorem BAVar.symLen_mk (kd : BAVarKind) (i1 i2 : ℕ) :
    (BAVar.mk kd i1 i2).symLen = 2 + decDigitsLen i1 + decDigitsLen i2 := by
  rfl

theorem BAVar.four_le_symLen (v : BAVar) : 4 ≤ v.symLen := by
  have h1 := one_le_decDigitsLen v.idx1
  have h2 := one_le_decDigitsLen v.idx2
  rw [BAVar.symLen]; omega

/-- Terms of the signature `⟨∩, ∪, C, 0, 1⟩` of Boolean algebras (`main.tex:473`). -/
inductive BATerm where
  /-- Object variable `v`. -/
  | var (v : BAVar)
  /-- Boolean constant `0`. -/
  | zero
  /-- Boolean constant `1`. -/
  | one
  /-- Boolean complement `C(t)`. -/
  | compl (t : BATerm)
  /-- Boolean meet `t₁ ∩ t₂`. -/
  | inter (t₁ t₂ : BATerm)
  /-- Boolean join `t₁ ∪ t₂`. -/
  | union (t₁ t₂ : BATerm)
  deriving DecidableEq, Inhabited

/-- Natural-language symbol count of a Boolean algebra term (including decimal subscripts). -/
@[expose]
def BATerm.symLen : BATerm → ℕ
  | .var v => v.symLen
  | .zero => 1
  | .one => 1
  | .compl t => t.symLen + 3
  | .inter t₁ t₂ => t₁.symLen + t₂.symLen + 3
  | .union t₁ t₂ => t₁.symLen + t₂.symLen + 3

@[simp] theorem BATerm.symLen_var (v : BAVar) : (BATerm.var v).symLen = v.symLen := by rfl
@[simp] theorem BATerm.symLen_zero : BATerm.zero.symLen = 1 := by rfl
@[simp] theorem BATerm.symLen_one : BATerm.one.symLen = 1 := by rfl
@[simp] theorem BATerm.symLen_compl (t : BATerm) : t.compl.symLen = t.symLen + 3 := by rfl
@[simp] theorem BATerm.symLen_inter (t₁ t₂ : BATerm) :
    (t₁.inter t₂).symLen = t₁.symLen + t₂.symLen + 3 := by rfl
@[simp] theorem BATerm.symLen_union (t₁ t₂ : BATerm) :
    (t₁.union t₂).symLen = t₁.symLen + t₂.symLen + 3 := by rfl

/-- Unindexed symbol count of a term (treating every variable occurrence as 1 symbol, as in Lemma 3
`main.tex:757-759`). -/
@[expose]
def BATerm.unindexedLen : BATerm → ℕ
  | .var _ => 1
  | .zero => 1
  | .one => 1
  | .compl t => t.unindexedLen + 3
  | .inter t₁ t₂ => t₁.unindexedLen + t₂.unindexedLen + 3
  | .union t₁ t₂ => t₁.unindexedLen + t₂.unindexedLen + 3

@[simp] theorem BATerm.unindexedLen_var (v : BAVar) : (BATerm.var v).unindexedLen = 1 := by rfl
@[simp] theorem BATerm.unindexedLen_zero : BATerm.zero.unindexedLen = 1 := by rfl
@[simp] theorem BATerm.unindexedLen_one : BATerm.one.unindexedLen = 1 := by rfl
@[simp] theorem BATerm.unindexedLen_compl (t : BATerm) :
    t.compl.unindexedLen = t.unindexedLen + 3 := by rfl
@[simp] theorem BATerm.unindexedLen_inter (t₁ t₂ : BATerm) :
    (t₁.inter t₂).unindexedLen = t₁.unindexedLen + t₂.unindexedLen + 3 := by rfl
@[simp] theorem BATerm.unindexedLen_union (t₁ t₂ : BATerm) :
    (t₁.union t₂).unindexedLen = t₁.unindexedLen + t₂.unindexedLen + 3 := by rfl

/-- Evaluation of `BATerm` in the two-element Boolean algebra `ℬ = Bool` (`main.tex:472`). -/
@[expose]
def BATerm.eval (env : BAVar → Bool) : BATerm → Bool
  | .var v => env v
  | .zero => false
  | .one => true
  | .compl t => !(t.eval env)
  | .inter t₁ t₂ => t₁.eval env && t₂.eval env
  | .union t₁ t₂ => t₁.eval env || t₂.eval env

@[simp] theorem BATerm.eval_var (env : BAVar → Bool) (v : BAVar) :
    (BATerm.var v).eval env = env v := by rfl
@[simp] theorem BATerm.eval_zero (env : BAVar → Bool) : BATerm.zero.eval env = false := by rfl
@[simp] theorem BATerm.eval_one (env : BAVar → Bool) : BATerm.one.eval env = true := by rfl
@[simp] theorem BATerm.eval_compl (env : BAVar → Bool) (t : BATerm) :
    t.compl.eval env = !(t.eval env) := by rfl
@[simp] theorem BATerm.eval_inter (env : BAVar → Bool) (t₁ t₂ : BATerm) :
    (t₁.inter t₂).eval env = (t₁.eval env && t₂.eval env) := by rfl
@[simp] theorem BATerm.eval_union (env : BAVar → Bool) (t₁ t₂ : BATerm) :
    (t₁.union t₂).eval env = (t₁.eval env || t₂.eval env) := by rfl

/-- Free object variables occurring in a Boolean algebra term `t : BATerm`. -/
@[expose]
def BATerm.freeVars : BATerm → Finset BAVar
  | .var v => {v}
  | .zero => ∅
  | .one => ∅
  | .compl t => t.freeVars
  | .inter t₁ t₂ => t₁.freeVars ∪ t₂.freeVars
  | .union t₁ t₂ => t₁.freeVars ∪ t₂.freeVars

@[simp] theorem BATerm.freeVars_var (v : BAVar) : (BATerm.var v).freeVars = {v} := by rfl
@[simp] theorem BATerm.freeVars_zero : BATerm.zero.freeVars = ∅ := by rfl
@[simp] theorem BATerm.freeVars_one : BATerm.one.freeVars = ∅ := by rfl
@[simp] theorem BATerm.freeVars_compl (t : BATerm) : t.compl.freeVars = t.freeVars := by rfl
@[simp] theorem BATerm.freeVars_inter (t₁ t₂ : BATerm) :
    (t₁.inter t₂).freeVars = t₁.freeVars ∪ t₂.freeVars := by rfl
@[simp] theorem BATerm.freeVars_union (t₁ t₂ : BATerm) :
    (t₁.union t₂).freeVars = t₁.freeVars ∪ t₂.freeVars := by rfl

theorem BATerm.eval_congr {t : BATerm} {env₁ env₂ : BAVar → Bool}
    (h : ∀ v ∈ t.freeVars, env₁ v = env₂ v) : t.eval env₁ = t.eval env₂ := by
  induction t with
  | var v => exact h v (by simp)
  | zero | one => rfl
  | compl t ih => simp [ih h]
  | inter t₁ t₂ ih₁ ih₂ =>
    simp [ih₁ fun v hv ↦ h v (Finset.mem_union_left _ hv),
      ih₂ fun v hv ↦ h v (Finset.mem_union_right _ hv)]
  | union t₁ t₂ ih₁ ih₂ =>
    simp [ih₁ fun v hv ↦ h v (Finset.mem_union_left _ hv),
      ih₂ fun v hv ↦ h v (Finset.mem_union_right _ hv)]

/-- First-order formulas in the signature `⟨∩, ∪, C, 0, 1, ≈⟩` of Boolean algebras
(`main.tex:473`). -/
inductive BAFormula where
  /-- Atomic equation `t₁ ≈ t₂`. -/
  | eq (t₁ t₂ : BATerm)
  /-- Negation `¬(φ)`. -/
  | neg (φ : BAFormula)
  /-- Conjunction `(φ ∧ ψ)`. -/
  | conj (φ ψ : BAFormula)
  /-- Disjunction `(φ ∨ ψ)`. -/
  | disj (φ ψ : BAFormula)
  /-- Implication `(φ → ψ)`. -/
  | imp (φ ψ : BAFormula)
  /-- Universal quantification `∀ v (φ)`. -/
  | all (v : BAVar) (φ : BAFormula)
  /-- Existential quantification `∃ v (φ)`. -/
  | ex (v : BAVar) (φ : BAFormula)
  deriving DecidableEq, Inhabited

/-- Natural-language symbol count of a Boolean algebra formula (`main.tex:472-479, 566-569`). -/
@[expose]
def BAFormula.symLen : BAFormula → ℕ
  | .eq t₁ t₂ => t₁.symLen + t₂.symLen + 1
  | .neg φ => φ.symLen + 3
  | .conj φ ψ => φ.symLen + ψ.symLen + 3
  | .disj φ ψ => φ.symLen + ψ.symLen + 3
  | .imp φ ψ => φ.symLen + ψ.symLen + 3
  | .all v φ => v.symLen + φ.symLen + 3
  | .ex v φ => v.symLen + φ.symLen + 3

@[simp] theorem BAFormula.symLen_eq (t₁ t₂ : BATerm) :
    (BAFormula.eq t₁ t₂).symLen = t₁.symLen + t₂.symLen + 1 := by rfl
@[simp] theorem BAFormula.symLen_neg (φ : BAFormula) : φ.neg.symLen = φ.symLen + 3 := by rfl
@[simp] theorem BAFormula.symLen_conj (φ ψ : BAFormula) :
    (φ.conj ψ).symLen = φ.symLen + ψ.symLen + 3 := by rfl
@[simp] theorem BAFormula.symLen_disj (φ ψ : BAFormula) :
    (φ.disj ψ).symLen = φ.symLen + ψ.symLen + 3 := by rfl
@[simp] theorem BAFormula.symLen_imp (φ ψ : BAFormula) :
    (φ.imp ψ).symLen = φ.symLen + ψ.symLen + 3 := by rfl
@[simp] theorem BAFormula.symLen_all (v : BAVar) (φ : BAFormula) :
    (BAFormula.all v φ).symLen = v.symLen + φ.symLen + 3 := by rfl
@[simp] theorem BAFormula.symLen_ex (v : BAVar) (φ : BAFormula) :
    (BAFormula.ex v φ).symLen = v.symLen + φ.symLen + 3 := by rfl

/-- Unindexed symbol count of a Boolean algebra formula (`main.tex:757-759`). -/
@[expose]
def BAFormula.unindexedLen : BAFormula → ℕ
  | .eq t₁ t₂ => t₁.unindexedLen + t₂.unindexedLen + 1
  | .neg φ => φ.unindexedLen + 3
  | .conj φ ψ => φ.unindexedLen + ψ.unindexedLen + 3
  | .disj φ ψ => φ.unindexedLen + ψ.unindexedLen + 3
  | .imp φ ψ => φ.unindexedLen + ψ.unindexedLen + 3
  | .all _ φ => φ.unindexedLen + 4
  | .ex _ φ => φ.unindexedLen + 4

@[simp] theorem BAFormula.unindexedLen_eq (t₁ t₂ : BATerm) :
    (BAFormula.eq t₁ t₂).unindexedLen = t₁.unindexedLen + t₂.unindexedLen + 1 := by rfl
@[simp] theorem BAFormula.unindexedLen_neg (φ : BAFormula) :
    φ.neg.unindexedLen = φ.unindexedLen + 3 := by rfl
@[simp] theorem BAFormula.unindexedLen_conj (φ ψ : BAFormula) :
    (φ.conj ψ).unindexedLen = φ.unindexedLen + ψ.unindexedLen + 3 := by rfl
@[simp] theorem BAFormula.unindexedLen_disj (φ ψ : BAFormula) :
    (φ.disj ψ).unindexedLen = φ.unindexedLen + ψ.unindexedLen + 3 := by rfl
@[simp] theorem BAFormula.unindexedLen_imp (φ ψ : BAFormula) :
    (φ.imp ψ).unindexedLen = φ.unindexedLen + ψ.unindexedLen + 3 := by rfl
@[simp] theorem BAFormula.unindexedLen_all (v : BAVar) (φ : BAFormula) :
    (BAFormula.all v φ).unindexedLen = φ.unindexedLen + 4 := by rfl
@[simp] theorem BAFormula.unindexedLen_ex (v : BAVar) (φ : BAFormula) :
    (BAFormula.ex v φ).unindexedLen = φ.unindexedLen + 4 := by rfl

/-- Satisfaction of `BAFormula` in the two-element Boolean algebra `ℬ = Bool`. -/
@[expose]
def BAFormula.Eval (env : BAVar → Bool) : BAFormula → Prop
  | .eq t₁ t₂ => t₁.eval env = t₂.eval env
  | .neg φ => ¬φ.Eval env
  | .conj φ ψ => φ.Eval env ∧ ψ.Eval env
  | .disj φ ψ => φ.Eval env ∨ ψ.Eval env
  | .imp φ ψ => φ.Eval env → ψ.Eval env
  | .all v φ => ∀ b : Bool, φ.Eval (Function.update env v b)
  | .ex v φ => ∃ b : Bool, φ.Eval (Function.update env v b)

@[simp] theorem BAFormula.eval_eq (env : BAVar → Bool) (t₁ t₂ : BATerm) :
    (BAFormula.eq t₁ t₂).Eval env ↔ t₁.eval env = t₂.eval env := by rfl
@[simp] theorem BAFormula.eval_neg (env : BAVar → Bool) (φ : BAFormula) :
    φ.neg.Eval env ↔ ¬φ.Eval env := by rfl
@[simp] theorem BAFormula.eval_conj (env : BAVar → Bool) (φ ψ : BAFormula) :
    (φ.conj ψ).Eval env ↔ φ.Eval env ∧ ψ.Eval env := by rfl
@[simp] theorem BAFormula.eval_disj (env : BAVar → Bool) (φ ψ : BAFormula) :
    (φ.disj ψ).Eval env ↔ φ.Eval env ∨ ψ.Eval env := by rfl
@[simp] theorem BAFormula.eval_imp (env : BAVar → Bool) (φ ψ : BAFormula) :
    (φ.imp ψ).Eval env ↔ (φ.Eval env → ψ.Eval env) := by rfl
@[simp] theorem BAFormula.eval_all (env : BAVar → Bool) (v : BAVar) (φ : BAFormula) :
    (BAFormula.all v φ).Eval env ↔ ∀ b : Bool, φ.Eval (Function.update env v b) := by rfl
@[simp] theorem BAFormula.eval_ex (env : BAVar → Bool) (v : BAVar) (φ : BAFormula) :
    (BAFormula.ex v φ).Eval env ↔ ∃ b : Bool, φ.Eval (Function.update env v b) := by rfl

/-- A formula `φ : BAFormula` is *identically true over `ℬ`* (equivalently `Th(ℬ) ⊨ φ`,
`main.tex:557, 956, 1066, 1140`) if it holds under every Boolean valuation `env : BAVar → Bool`. -/
@[expose]
def BAFormula.Valid (φ : BAFormula) : Prop :=
  ∀ env : BAVar → Bool, φ.Eval env

/-- Free object variables occurring in a Boolean algebra formula `φ : BAFormula`. -/
@[expose]
def BAFormula.freeVars : BAFormula → Finset BAVar
  | .eq t₁ t₂ => t₁.freeVars ∪ t₂.freeVars
  | .neg φ => φ.freeVars
  | .conj φ ψ => φ.freeVars ∪ ψ.freeVars
  | .disj φ ψ => φ.freeVars ∪ ψ.freeVars
  | .imp φ ψ => φ.freeVars ∪ ψ.freeVars
  | .all v φ => φ.freeVars.erase v
  | .ex v φ => φ.freeVars.erase v

@[simp] theorem BAFormula.freeVars_eq (t₁ t₂ : BATerm) :
    (BAFormula.eq t₁ t₂).freeVars = t₁.freeVars ∪ t₂.freeVars := by rfl
@[simp] theorem BAFormula.freeVars_neg (φ : BAFormula) : φ.neg.freeVars = φ.freeVars := by rfl
@[simp] theorem BAFormula.freeVars_conj (φ ψ : BAFormula) :
    (φ.conj ψ).freeVars = φ.freeVars ∪ ψ.freeVars := by rfl
@[simp] theorem BAFormula.freeVars_disj (φ ψ : BAFormula) :
    (φ.disj ψ).freeVars = φ.freeVars ∪ ψ.freeVars := by rfl
@[simp] theorem BAFormula.freeVars_imp (φ ψ : BAFormula) :
    (φ.imp ψ).freeVars = φ.freeVars ∪ ψ.freeVars := by rfl
@[simp] theorem BAFormula.freeVars_all (v : BAVar) (φ : BAFormula) :
    (BAFormula.all v φ).freeVars = φ.freeVars.erase v := by rfl
@[simp] theorem BAFormula.freeVars_ex (v : BAVar) (φ : BAFormula) :
    (BAFormula.ex v φ).freeVars = φ.freeVars.erase v := by rfl

/-- A `BAFormula` is *closed* (a sentence) when it has no free variables. -/
@[expose]
def BAFormula.Closed (φ : BAFormula) : Prop := φ.freeVars = ∅

theorem BAFormula.closed_iff {φ : BAFormula} : φ.Closed ↔ ∀ v, v ∉ φ.freeVars :=
  Finset.eq_empty_iff_forall_notMem

theorem BAFormula.eval_congr {φ : BAFormula} {env₁ env₂ : BAVar → Bool}
    (h : ∀ v ∈ φ.freeVars, env₁ v = env₂ v) : φ.Eval env₁ ↔ φ.Eval env₂ := by
  induction φ generalizing env₁ env₂ with
  | eq t₁ t₂ =>
    simp only [BAFormula.eval_eq]
    rw [BATerm.eval_congr fun v hv ↦ h v (Finset.mem_union_left _ hv),
      BATerm.eval_congr fun v hv ↦ h v (Finset.mem_union_right _ hv)]
  | neg φ ih => exact not_congr (ih h)
  | conj φ ψ ih₁ ih₂ =>
    exact and_congr (ih₁ fun v hv ↦ h v (Finset.mem_union_left _ hv))
      (ih₂ fun v hv ↦ h v (Finset.mem_union_right _ hv))
  | disj φ ψ ih₁ ih₂ =>
    exact or_congr (ih₁ fun v hv ↦ h v (Finset.mem_union_left _ hv))
      (ih₂ fun v hv ↦ h v (Finset.mem_union_right _ hv))
  | imp φ ψ ih₁ ih₂ =>
    exact imp_congr (ih₁ fun v hv ↦ h v (Finset.mem_union_left _ hv))
      (ih₂ fun v hv ↦ h v (Finset.mem_union_right _ hv))
  | all u φ ih =>
    refine forall_congr' fun b ↦ ih fun v hv ↦ ?_
    rcases eq_or_ne v u with rfl | hne
    · simp
    · simp [hne, h v (Finset.mem_erase.mpr ⟨hne, hv⟩)]
  | ex u φ ih =>
    refine exists_congr fun b ↦ ih fun v hv ↦ ?_
    rcases eq_or_ne v u with rfl | hne
    · simp
    · simp [hne, h v (Finset.mem_erase.mpr ⟨hne, hv⟩)]

/-- For a closed `BAFormula`, satisfaction under any single valuation coincides with `Valid`. -/
theorem BAFormula.eval_iff_valid_of_closed {φ : BAFormula} (hφ : φ.Closed) (env : BAVar → Bool) :
    φ.Eval env ↔ φ.Valid := by
  refine ⟨fun h env' ↦ (φ.eval_congr fun v hv ↦ ?_).mp h, fun h ↦ h env⟩
  rw [hφ] at hv
  exact absurd hv (Finset.notMem_empty v)

/-- Conjunction of a non-empty-defaulting list of `BAFormula`s (`0 ≈ 0` on `[]`). -/
@[expose]
def baBigConj : List BAFormula → BAFormula
  | [] => .eq .zero .zero
  | [φ] => φ
  | φ :: ψ :: rest => .conj φ (baBigConj (ψ :: rest))

@[simp] theorem baBigConj_nil : baBigConj [] = .eq .zero .zero := by rfl
@[simp] theorem baBigConj_singleton (φ : BAFormula) : baBigConj [φ] = φ := by rfl
@[simp] theorem baBigConj_cons_cons (φ ψ : BAFormula) (rest : List BAFormula) :
    baBigConj (φ :: ψ :: rest) = .conj φ (baBigConj (ψ :: rest)) := by rfl

theorem mem_freeVars_baBigConj {fs : List BAFormula} {v : BAVar}
    (hv : v ∈ (baBigConj fs).freeVars) : ∃ φ ∈ fs, v ∈ φ.freeVars := by
  induction fs with
  | nil => simp at hv
  | cons φ rest ih =>
    cases rest with
    | nil => exact ⟨φ, List.mem_singleton_self _, hv⟩
    | cons ψ tail =>
      simp only [baBigConj_cons_cons, BAFormula.freeVars_conj, Finset.mem_union] at hv
      rcases hv with hv | hv
      · exact ⟨φ, List.mem_cons_self .., hv⟩
      · obtain ⟨θ, hθ, hvθ⟩ := ih hv
        exact ⟨θ, List.mem_cons_of_mem _ hθ, hvθ⟩

/-- Universal closure over a list of `BAVar`s. -/
@[expose]
def baAlls (vs : List BAVar) (φ : BAFormula) : BAFormula :=
  vs.foldr .all φ

@[simp] theorem baAlls_nil (φ : BAFormula) : baAlls [] φ = φ := by rfl
@[simp] theorem baAlls_cons (v : BAVar) (vs : List BAVar) (φ : BAFormula) :
    baAlls (v :: vs) φ = .all v (baAlls vs φ) := by rfl

theorem baAlls_eq_foldl_reverse (vs : List BAVar) (φ : BAFormula) :
    baAlls vs φ = vs.reverse.foldl (fun acc v ↦ .all v acc) φ := by
  simp [baAlls]

theorem mem_freeVars_baAlls {vs : List BAVar} {φ : BAFormula} {v : BAVar} :
    v ∈ (baAlls vs φ).freeVars ↔ v ∈ φ.freeVars ∧ v ∉ vs := by
  induction vs with
  | nil => simp
  | cons u vs ih =>
    rw [baAlls_cons, BAFormula.freeVars_all, Finset.mem_erase, ih, List.mem_cons]
    tauto

/-- Existential closure over a list of `BAVar`s. -/
@[expose]
def baExs (vs : List BAVar) (φ : BAFormula) : BAFormula :=
  vs.foldr .ex φ

@[simp] theorem baExs_nil (φ : BAFormula) : baExs [] φ = φ := by rfl
@[simp] theorem baExs_cons (v : BAVar) (vs : List BAVar) (φ : BAFormula) :
    baExs (v :: vs) φ = .ex v (baExs vs φ) := by rfl

theorem baExs_eq_foldl_reverse (vs : List BAVar) (φ : BAFormula) :
    baExs vs φ = vs.reverse.foldl (fun acc v ↦ .ex v acc) φ := by
  simp [baExs]

theorem mem_freeVars_baExs {vs : List BAVar} {φ : BAFormula} {v : BAVar} :
    v ∈ (baExs vs φ).freeVars ↔ v ∈ φ.freeVars ∧ v ∉ vs := by
  induction vs with
  | nil => simp
  | cons u vs ih =>
    rw [baExs_cons, BAFormula.freeVars_ex, Finset.mem_erase, ih, List.mem_cons]
    tauto

/-- Constant term `0` or `1` from `b : Bool`. -/
@[expose]
def boolTerm (b : Bool) : BATerm :=
  if b then .one else .zero

@[simp] theorem boolTerm_true : boolTerm true = .one := by rfl
@[simp] theorem boolTerm_false : boolTerm false = .zero := by rfl

@[simp] theorem eval_boolTerm (env : BAVar → Bool) (b : Bool) : (boolTerm b).eval env = b := by
  cases b <;> rfl
@[simp] theorem symLen_boolTerm (b : Bool) : (boolTerm b).symLen = 1 := by cases b <;> rfl
@[simp] theorem unindexedLen_boolTerm (b : Bool) : (boolTerm b).unindexedLen = 1 := by
  cases b <;> rfl
@[simp] theorem freeVars_boolTerm (b : Bool) : (boolTerm b).freeVars = ∅ := by cases b <;> rfl

theorem notMem_freeVars_of_mem_map_boolTerm {bs : List Bool} {t : BATerm}
    (ht : t ∈ bs.map boolTerm) (v : BAVar) : v ∉ t.freeVars := by
  rw [List.mem_map] at ht; obtain ⟨b, _, rfl⟩ := ht; simp

/-- Tuple of variables `⟨ξ_{idx1, 0}, ..., ξ_{idx1, len - 1}⟩` (`main.tex:621-627`). -/
@[expose]
def varTuple (kind : BAVarKind) (idx1 len : ℕ) : List BAVar :=
  (List.range len).map fun j ↦ ⟨kind, idx1, j⟩

/-- Term list of a variable tuple. -/
@[expose]
def varTermTuple (kind : BAVarKind) (idx1 len : ℕ) : List BATerm :=
  (varTuple kind idx1 len).map .var

@[simp] theorem length_varTuple (kind : BAVarKind) (idx1 len : ℕ) :
    (varTuple kind idx1 len).length = len := by simp [varTuple]
@[simp] theorem varTuple_zero (kind : BAVarKind) (idx1 : ℕ) : varTuple kind idx1 0 = [] := by rfl
theorem varTuple_succ (kind : BAVarKind) (idx1 len : ℕ) :
    varTuple kind idx1 (len + 1) = varTuple kind idx1 len ++ [⟨kind, idx1, len⟩] := by
  simp [varTuple, List.range_succ]
@[simp] theorem varTuple_eq_nil_iff {kind : BAVarKind} {idx1 len : ℕ} :
    varTuple kind idx1 len = [] ↔ len = 0 := by
  rw [← List.length_eq_zero_iff, length_varTuple]
@[simp] theorem getElem_varTuple (kind : BAVarKind) (idx1 len j : ℕ)
    (hj : j < (varTuple kind idx1 len).length) :
    (varTuple kind idx1 len)[j] = ⟨kind, idx1, j⟩ := by simp [varTuple]

theorem mem_varTuple_iff {v : BAVar} {kind : BAVarKind} {idx1 len : ℕ} :
    v ∈ varTuple kind idx1 len ↔ v.kind = kind ∧ v.idx1 = idx1 ∧ v.idx2 < len := by
  simp only [varTuple, List.mem_map, List.mem_range]
  exact ⟨fun ⟨j, hj, h⟩ ↦ h ▸ ⟨rfl, rfl, hj⟩, fun ⟨hk, hi, hj⟩ ↦ ⟨v.idx2, hj, by ext <;> simp [hk,
    hi]⟩⟩

theorem nodup_varTuple (kind : BAVarKind) (idx1 len : ℕ) : (varTuple kind idx1 len).Nodup :=
  List.Nodup.map (fun _ _ h ↦ congrArg BAVar.idx2 h) List.nodup_range

@[simp] theorem map_var_varTuple (kind : BAVarKind) (idx1 len : ℕ) :
    (varTuple kind idx1 len).map BATerm.var = varTermTuple kind idx1 len := by rfl
@[simp] theorem length_varTermTuple (kind : BAVarKind) (idx1 len : ℕ) :
    (varTermTuple kind idx1 len).length = len := by
  rw [← map_var_varTuple, List.length_map, length_varTuple]
@[simp] theorem varTermTuple_zero (kind : BAVarKind) (idx1 : ℕ) :
    varTermTuple kind idx1 0 = [] := by rfl
@[simp] theorem varTermTuple_eq_nil_iff {kind : BAVarKind} {idx1 len : ℕ} :
    varTermTuple kind idx1 len = [] ↔ len = 0 := by
  rw [← List.length_eq_zero_iff, length_varTermTuple]

theorem mem_varTermTuple_iff {t : BATerm} {kind : BAVarKind} {idx1 len : ℕ} :
    t ∈ varTermTuple kind idx1 len ↔ ∃ j < len, t = .var ⟨kind, idx1, j⟩ := by
  rw [← map_var_varTuple, List.mem_map]
  simp only [mem_varTuple_iff]
  exact ⟨fun ⟨v, ⟨hk, hi, hj⟩, hv⟩ ↦ ⟨v.idx2, hj, by rw [← hv]; congr 1; ext <;> simp [hk, hi]⟩,
    fun ⟨j, hj, ht⟩ ↦ ⟨⟨kind, idx1, j⟩, ⟨rfl, rfl, hj⟩, ht.symm⟩⟩

theorem mem_varTuple_of_mem_varTermTuple {kind : BAVarKind} {idx1 len : ℕ} {t : BATerm}
    {v : BAVar} (ht : t ∈ varTermTuple kind idx1 len) (hv : v ∈ t.freeVars) :
    v ∈ varTuple kind idx1 len := by
  rw [varTermTuple, List.mem_map] at ht
  obtain ⟨w, hw, rfl⟩ := ht
  simp only [BATerm.freeVars_var, Finset.mem_singleton] at hv
  exact hv ▸ hw

theorem map_eval_varTermTuple_congr {kind : BAVarKind} {idx1 len : ℕ} {env₁ env₂ : BAVar → Bool}
    (h : ∀ j < len, env₁ ⟨kind, idx1, j⟩ = env₂ ⟨kind, idx1, j⟩) :
    (varTermTuple kind idx1 len).map (BATerm.eval env₁) =
      (varTermTuple kind idx1 len).map (BATerm.eval env₂) := by
  refine List.map_congr_left fun t ht ↦ ?_
  rw [mem_varTermTuple_iff] at ht
  obtain ⟨j, hj, rfl⟩ := ht
  exact h j hj

/-- Natural-language symbol length of a tuple of terms `⟨t₀, ..., t_m⟩` (`main.tex:629-631`: sum of
component lengths). -/
@[expose]
def tupleSymLen (ts : List BATerm) : ℕ :=
  (ts.map BATerm.symLen).sum

@[simp] theorem tupleSymLen_nil : tupleSymLen [] = 0 := by rfl
@[simp] theorem tupleSymLen_cons (t : BATerm) (ts : List BATerm) :
    tupleSymLen (t :: ts) = t.symLen + tupleSymLen ts := by
  simp [tupleSymLen]

@[simp] theorem tupleSymLen_append (xs ys : List BATerm) :
    tupleSymLen (xs ++ ys) = tupleSymLen xs + tupleSymLen ys := by
  simp [tupleSymLen, List.sum_append]

theorem tupleSymLen_varTermTuple_eq_sum (kd : BAVarKind) (id1 len : ℕ) :
    tupleSymLen (varTermTuple kd id1 len) =
      ((List.range len).map fun j ↦ 2 + decDigitsLen id1 + decDigitsLen j).sum := by
  simp only [tupleSymLen, varTermTuple, varTuple, List.map_map]
  rfl

@[simp]
theorem tupleSymLen_map_boolTerm (bs : List Bool) :
    tupleSymLen (bs.map boolTerm) = bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [ih]; omega

theorem symLen_baAlls (vs : List BAVar) (φ : BAFormula) :
    (baAlls vs φ).symLen = φ.symLen + tupleSymLen (vs.map .var) + 3 * vs.length := by
  induction vs with
  | nil => simp
  | cons v vs ih => simp [ih]; omega

theorem symLen_baExs (vs : List BAVar) (φ : BAFormula) :
    (baExs vs φ).symLen = φ.symLen + tupleSymLen (vs.map .var) + 3 * vs.length := by
  induction vs with
  | nil => simp
  | cons v vs ih => simp [ih]; omega

/-- Strict Boolean comparison `t₁ < t₂ ⇌ (t₁ ≈ 0 ∧ t₂ ≈ 1)` (`main.tex:612`). -/
@[expose]
def baLt (t₁ t₂ : BATerm) : BAFormula :=
  .conj (.eq t₁ .zero) (.eq t₂ .one)

@[simp]
theorem symLen_baLt (t₁ t₂ : BATerm) : (baLt t₁ t₂).symLen = t₁.symLen + t₂.symLen + 7 := by
  simp [baLt]; omega

@[simp]
theorem unindexedLen_baLt (t₁ t₂ : BATerm) :
    (baLt t₁ t₂).unindexedLen = t₁.unindexedLen + t₂.unindexedLen + 7 := by
  simp [baLt]; omega

@[simp]
theorem freeVars_baLt (t₁ t₂ : BATerm) :
    (baLt t₁ t₂).freeVars = t₁.freeVars ∪ t₂.freeVars := by
  simp [baLt]

theorem eval_baLt_iff {env : BAVar → Bool} {t₁ t₂ : BATerm} :
    (baLt t₁ t₂).Eval env ↔ t₁.eval env = false ∧ t₂.eval env = true := by
  simp [baLt]

/-- Lexicographic tuple comparison `⟨α₀, ..., α_n⟩ < ⟨β₀, ..., β_n⟩` (`main.tex:613-619`). -/
@[expose]
def baTupleLt : List BATerm → List BATerm → BAFormula
  | [], _ => .eq .zero .one
  | _, [] => .eq .zero .one
  | [a], [b] => baLt a b
  | a :: a' :: as, b :: b' :: bs =>
    .disj (baLt a b) (.conj (.eq a b) (baTupleLt (a' :: as) (b' :: bs)))
  | [a], b :: _ :: _ => baLt a b
  | a :: _ :: _, [b] => baLt a b

@[simp] theorem baTupleLt_nil_left (ys : List BATerm) : baTupleLt [] ys = .eq .zero .one := by rfl
@[simp] theorem baTupleLt_cons_nil (a : BATerm) (as : List BATerm) :
    baTupleLt (a :: as) [] = .eq .zero .one := by rfl
@[simp] theorem baTupleLt_singleton_singleton (a b : BATerm) :
    baTupleLt [a] [b] = baLt a b := by rfl
@[simp] theorem baTupleLt_cons_cons_cons_cons (a a' b b' : BATerm) (as bs : List BATerm) :
    baTupleLt (a :: a' :: as) (b :: b' :: bs) =
      .disj (baLt a b) (.conj (.eq a b) (baTupleLt (a' :: as) (b' :: bs))) := by rfl
@[simp] theorem baTupleLt_singleton_cons_cons (a b b' : BATerm) (bs : List BATerm) :
    baTupleLt [a] (b :: b' :: bs) = baLt a b := by rfl
@[simp] theorem baTupleLt_cons_cons_singleton (a a' b : BATerm) (as : List BATerm) :
    baTupleLt (a :: a' :: as) [b] = baLt a b := by rfl

theorem mem_freeVars_baTupleLt {xs ys : List BATerm} {v : BAVar}
    (hv : v ∈ (baTupleLt xs ys).freeVars) :
    (∃ t ∈ xs, v ∈ t.freeVars) ∨ ∃ t ∈ ys, v ∈ t.freeVars := by
  induction xs generalizing ys with
  | nil => simp at hv
  | cons a as ih =>
    cases ys with
    | nil => simp at hv
    | cons b bs =>
      cases as with
      | nil =>
        cases bs <;> simp only [baTupleLt_singleton_singleton, baTupleLt_singleton_cons_cons,
          freeVars_baLt, Finset.mem_union] at hv
        · exact hv.elim (fun h ↦ Or.inl ⟨a, by simp, h⟩) (fun h ↦ Or.inr ⟨b, by simp, h⟩)
        · exact hv.elim (fun h ↦ Or.inl ⟨a, by simp, h⟩) (fun h ↦ Or.inr ⟨b, by simp, h⟩)
      | cons a' as' =>
        cases bs with
        | nil =>
          simp only [baTupleLt_cons_cons_singleton, freeVars_baLt, Finset.mem_union] at hv
          exact hv.elim (fun h ↦ Or.inl ⟨a, by simp, h⟩) (fun h ↦ Or.inr ⟨b, by simp, h⟩)
        | cons b' bs' =>
          simp only [baTupleLt_cons_cons_cons_cons, BAFormula.freeVars_disj,
            BAFormula.freeVars_conj, BAFormula.freeVars_eq, freeVars_baLt, Finset.mem_union] at hv
          rcases hv with (ha | hb) | (ha | hb) | hrec
          · exact Or.inl ⟨a, by simp, ha⟩
          · exact Or.inr ⟨b, by simp, hb⟩
          · exact Or.inl ⟨a, by simp, ha⟩
          · exact Or.inr ⟨b, by simp, hb⟩
          · rcases ih hrec with ⟨t, ht, hvt⟩ | ⟨t, ht, hvt⟩
            · exact Or.inl ⟨t, List.mem_cons_of_mem _ ht, hvt⟩
            · exact Or.inr ⟨t, List.mem_cons_of_mem _ ht, hvt⟩

/-- System of equations `x̂ ≈ α̂` (`x₀ ≈ α₀ ∧ ... ∧ x_n ≈ α_n`, `main.tex:623-624`). -/
@[expose]
def baTupleEq (xs ys : List BATerm) : BAFormula :=
  baBigConj (List.zipWith .eq xs ys)

@[simp] theorem baTupleEq_nil_left (ys : List BATerm) :
    baTupleEq [] ys = .eq .zero .zero := by rfl
@[simp] theorem baTupleEq_nil_right (xs : List BATerm) :
    baTupleEq xs [] = .eq .zero .zero := by
  cases xs <;> rfl
@[simp] theorem baTupleEq_singleton (x y : BATerm) :
    baTupleEq [x] [y] = .eq x y := by rfl
@[simp] theorem baTupleEq_cons_cons_cons (x x' y y' : BATerm) (xs ys : List BATerm) :
    baTupleEq (x :: x' :: xs) (y :: y' :: ys) =
      .conj (.eq x y) (baTupleEq (x' :: xs) (y' :: ys)) := by rfl

theorem mem_freeVars_baTupleEq {xs ys : List BATerm} {v : BAVar}
    (hv : v ∈ (baTupleEq xs ys).freeVars) :
    (∃ t ∈ xs, v ∈ t.freeVars) ∨ ∃ t ∈ ys, v ∈ t.freeVars := by
  obtain ⟨φ, hφ, hvφ⟩ := mem_freeVars_baBigConj hv
  have hgo : ∀ {l₁ l₂ : List BATerm}, φ ∈ List.zipWith .eq l₁ l₂ →
      (∃ t ∈ l₁, v ∈ t.freeVars) ∨ ∃ t ∈ l₂, v ∈ t.freeVars := by
    intro l₁
    induction l₁ with
    | nil => intro _ h; simp at h
    | cons x xs ih =>
      intro l₂ h
      cases l₂ with
      | nil => simp at h
      | cons y ys =>
        simp only [List.zipWith_cons_cons, List.mem_cons] at h
        rcases h with rfl | h
        · simp only [BAFormula.freeVars_eq, Finset.mem_union] at hvφ
          rcases hvφ with hvx | hvy
          · exact Or.inl ⟨x, List.mem_cons_self .., hvx⟩
          · exact Or.inr ⟨y, List.mem_cons_self .., hvy⟩
        · rcases ih h with ⟨t, ht, hvt⟩ | ⟨t, ht, hvt⟩
          · exact Or.inl ⟨t, List.mem_cons_of_mem _ ht, hvt⟩
          · exact Or.inr ⟨t, List.mem_cons_of_mem _ ht, hvt⟩
  exact hgo hφ

/-- Symmetric difference `x ⊕ y ⇌ (x ∩ C(y)) ∪ (C(x) ∩ y)` (`main.tex:653`). -/
@[expose]
def baXor (x y : BATerm) : BATerm :=
  .union (.inter x (.compl y)) (.inter (.compl x) y)

@[simp]
theorem eval_baXor (env : BAVar → Bool) (x y : BATerm) :
    (baXor x y).eval env = xor (x.eval env) (y.eval env) := by
  simp only [baXor, BATerm.eval_union, BATerm.eval_inter, BATerm.eval_compl]
  cases x.eval env <;> cases y.eval env <;> rfl

@[simp]
theorem symLen_baXor (x y : BATerm) :
    (baXor x y).symLen = 2 * x.symLen + 2 * y.symLen + 15 := by
  simp [baXor]; omega

@[simp]
theorem unindexedLen_baXor (x y : BATerm) :
    (baXor x y).unindexedLen = 2 * x.unindexedLen + 2 * y.unindexedLen + 15 := by
  simp [baXor]; omega

@[simp]
theorem freeVars_baXor (x y : BATerm) : (baXor x y).freeVars = x.freeVars ∪ y.freeVars := by
  simp [baXor]

/-- Non-empty intersection `t₁ ∩ ... ∩ t_m` (`1` on `[]`). -/
@[expose]
def baBigInter : List BATerm → BATerm
  | [] => .one
  | [t] => t
  | t₁ :: t₂ :: rest => .inter t₁ (baBigInter (t₂ :: rest))

@[simp] theorem baBigInter_nil : baBigInter [] = .one := by rfl
@[simp] theorem baBigInter_singleton (t : BATerm) : baBigInter [t] = t := by rfl
@[simp] theorem baBigInter_cons_cons (t₁ t₂ : BATerm) (rest : List BATerm) :
    baBigInter (t₁ :: t₂ :: rest) = .inter t₁ (baBigInter (t₂ :: rest)) := by rfl

theorem mem_freeVars_baBigInter {ts : List BATerm} {v : BAVar}
    (hv : v ∈ (baBigInter ts).freeVars) : ∃ t ∈ ts, v ∈ t.freeVars := by
  induction ts with
  | nil => simp at hv
  | cons t rest ih =>
    cases rest with
    | nil => exact ⟨t, List.mem_singleton_self _, hv⟩
    | cons t₂ tail =>
      simp only [baBigInter_cons_cons, BATerm.freeVars_inter, Finset.mem_union] at hv
      rcases hv with hv | hv
      · exact ⟨t, List.mem_cons_self .., hv⟩
      · obtain ⟨u, hu, hvu⟩ := ih hv
        exact ⟨u, List.mem_cons_of_mem _ hu, hvu⟩

/-- Binary increment tuple `((γ̂) + 1)₂` (`main.tex:643-646`): bit `j` is
`γ_j ⊕ (γ_{j+1} · ... · γ_n)`, with least significant bit `γ_n ⊕ 1`. -/
@[expose]
def baIncTuple : List BATerm → List BATerm
  | [] => []
  | t :: ts => baXor t (baBigInter ts) :: baIncTuple ts

@[simp] theorem baIncTuple_nil : baIncTuple [] = [] := by rfl
@[simp] theorem baIncTuple_cons (t : BATerm) (ts : List BATerm) :
    baIncTuple (t :: ts) = baXor t (baBigInter ts) :: baIncTuple ts := by rfl

@[simp]
theorem length_baIncTuple (ts : List BATerm) : (baIncTuple ts).length = ts.length := by
  induction ts with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem mem_freeVars_baIncTuple {ts : List BATerm} {t : BATerm} {v : BAVar}
    (ht : t ∈ baIncTuple ts) (hv : v ∈ t.freeVars) : ∃ u ∈ ts, v ∈ u.freeVars := by
  induction ts with
  | nil => simp at ht
  | cons a rest ih =>
    simp only [baIncTuple_cons, List.mem_cons] at ht
    rcases ht with rfl | ht
    · simp only [freeVars_baXor, Finset.mem_union] at hv
      rcases hv with hva | hvrest
      · exact ⟨a, List.mem_cons_self .., hva⟩
      · obtain ⟨u, hu, hvu⟩ := mem_freeVars_baBigInter hvrest
        exact ⟨u, List.mem_cons_of_mem _ hu, hvu⟩
    · obtain ⟨u, hu, hvu⟩ := ih ht
      exact ⟨u, List.mem_cons_of_mem _ hu, hvu⟩

/-- Binary decrement tuple `((γ̂) - 1)₂` (`main.tex:647-650`): bit `j` is
`γ_j ⊕ (C γ_{j+1} · ... · C γ_n)`, with least significant bit `γ_n ⊕ 1`. -/
@[expose]
def baDecTuple : List BATerm → List BATerm
  | [] => []
  | t :: ts => baXor t (baBigInter (ts.map .compl)) :: baDecTuple ts

@[simp] theorem baDecTuple_nil : baDecTuple [] = [] := by rfl
@[simp] theorem baDecTuple_cons (t : BATerm) (ts : List BATerm) :
    baDecTuple (t :: ts) = baXor t (baBigInter (ts.map .compl)) :: baDecTuple ts := by rfl

@[simp]
theorem length_baDecTuple (ts : List BATerm) : (baDecTuple ts).length = ts.length := by
  induction ts with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem mem_freeVars_baDecTuple {ts : List BATerm} {t : BATerm} {v : BAVar}
    (ht : t ∈ baDecTuple ts) (hv : v ∈ t.freeVars) : ∃ u ∈ ts, v ∈ u.freeVars := by
  induction ts with
  | nil => simp at ht
  | cons a rest ih =>
    simp only [baDecTuple_cons, List.mem_cons] at ht
    rcases ht with rfl | ht
    · simp only [freeVars_baXor, Finset.mem_union] at hv
      rcases hv with hva | hvrest
      · exact ⟨a, List.mem_cons_self .., hva⟩
      · obtain ⟨w, hw, hvw⟩ := mem_freeVars_baBigInter hvrest
        rw [List.mem_map] at hw
        obtain ⟨u, hu, rfl⟩ := hw
        exact ⟨u, List.mem_cons_of_mem _ hu, hvw⟩
    · obtain ⟨u, hu, hvu⟩ := ih ht
      exact ⟨u, List.mem_cons_of_mem _ hu, hvu⟩

/-- Big-endian binary value of a bit list `bs : List Bool`: `∑ i, bs[i] · 2^(len - 1 - i)`. -/
@[expose]
def bitsToNat (bs : List Bool) : ℕ :=
  bs.foldl (fun acc b ↦ 2 * acc + if b then 1 else 0) 0

@[simp] theorem bitsToNat_nil : bitsToNat [] = 0 := by rfl
@[simp] theorem bitsToNat_singleton (b : Bool) : bitsToNat [b] = if b then 1 else 0 := by
  simp [bitsToNat]

private theorem foldl_bits_shift (acc : ℕ) (bs : List Bool) :
    bs.foldl (fun a b ↦ 2 * a + if b then 1 else 0) acc =
      acc * 2 ^ bs.length + bitsToNat bs := by
  induction bs generalizing acc with
  | nil => simp
  | cons b bs ih =>
    simp only [List.foldl_cons, List.length_cons, ih]
    have h0 := ih (if b then 1 else 0)
    simp only [bitsToNat, List.foldl_cons, Nat.mul_zero, Nat.zero_add, h0]
    rw [Nat.pow_succ]
    ring

theorem bitsToNat_cons (b : Bool) (bs : List Bool) :
    bitsToNat (b :: bs) = (if b then 1 else 0) * 2 ^ bs.length + bitsToNat bs := by
  simpa [bitsToNat] using foldl_bits_shift (if b then 1 else 0) bs

theorem bitsToNat_append (xs ys : List Bool) :
    bitsToNat (xs ++ ys) = bitsToNat xs * 2 ^ ys.length + bitsToNat ys := by
  induction xs with
  | nil => simp
  | cons b xs ih =>
    rw [List.cons_append, bitsToNat_cons, bitsToNat_cons, ih, List.length_append, Nat.pow_add]
    ring

/-- `len`-bit big-endian binary representation `(m)₂` of `m : ℕ` (`main.tex:637`). -/
@[expose]
def natToBits : ℕ → ℕ → List Bool
  | 0, _ => []
  | len + 1, m => decide ((m / 2 ^ len) % 2 = 1) :: natToBits len m

@[simp] theorem natToBits_zero (m : ℕ) : natToBits 0 m = [] := by rfl
@[simp] theorem natToBits_succ (len m : ℕ) :
    natToBits (len + 1) m = decide ((m / 2 ^ len) % 2 = 1) :: natToBits len m := by rfl

@[simp]
theorem length_natToBits (len m : ℕ) : (natToBits len m).length = len := by
  induction len with
  | zero => rfl
  | succ len ih => simp [ih]

/-- `len`-tuple of constant `0/1` terms representing `(m)₂`. -/
@[expose]
def natToTermTuple (len m : ℕ) : List BATerm :=
  (natToBits len m).map boolTerm

@[simp]
theorem length_natToTermTuple (len m : ℕ) : (natToTermTuple len m).length = len := by
  simp [natToTermTuple]

@[simp]
theorem tupleSymLen_natToTermTuple (len m : ℕ) : tupleSymLen (natToTermTuple len m) = len := by
  rw [natToTermTuple, tupleSymLen_map_boolTerm, length_natToBits]

@[simp]
theorem map_eval_natToTermTuple (env : BAVar → Bool) (len m : ℕ) :
    (natToTermTuple len m).map (BATerm.eval env) = natToBits len m := by
  simp [natToTermTuple, Function.comp_def]

theorem notMem_freeVars_of_mem_natToTermTuple {len m : ℕ} {t : BATerm}
    (ht : t ∈ natToTermTuple len m) (v : BAVar) : v ∉ t.freeVars :=
  notMem_freeVars_of_mem_map_boolTerm ht v

/-! ### Single-tape deterministic Turing machines of Section 3.1 (`main.tex:492-535`) -/

/-- Designated four-symbol structure of a tape alphabet `A` (`main.tex:493-496`). -/
structure TapeAlphabet (A : Type*) where
  /-- Blank symbol `Λ`. -/
  blank : A
  /-- Left-end start marker `⊳`. -/
  start : A
  /-- Numeral `0`. -/
  zeroSym : A
  /-- Numeral `1`. -/
  oneSym : A
  /-- `Λ ≠ ⊳`. -/
  blank_ne_start : blank ≠ start
  /-- `Λ ≠ 0`. -/
  blank_ne_zero : blank ≠ zeroSym
  /-- `Λ ≠ 1`. -/
  blank_ne_one : blank ≠ oneSym
  /-- `⊳ ≠ 0`. -/
  start_ne_zero : start ≠ zeroSym
  /-- `⊳ ≠ 1`. -/
  start_ne_one : start ≠ oneSym
  /-- `0 ≠ 1`. -/
  zero_ne_one : zeroSym ≠ oneSym

/-- Single-operand instruction action `β ∈ A ∪ {R, L}` (`main.tex:518-520`). -/
inductive SingleAct (A : Type*) where
  /-- Overwrite scanned cell with `a ∈ A` without moving the head. -/
  | write (a : A)
  /-- Move head one cell to the right (`R`). -/
  | moveR
  /-- Move head one cell to the left (`L`). -/
  | moveL
  deriving DecidableEq, Inhabited

/-- Single-operand Turing machine instruction `q_i α → q_j β` (`main.tex:517-518`). -/
@[ext]
structure SingleInstr (A : Type*) where
  /-- Current state index `i`. -/
  srcState : ℕ
  /-- Scanned tape symbol `α ∈ A`. -/
  readSym : A
  /-- Next state index `j`. -/
  dstState : ℕ
  /-- Single-operand action `β ∈ A ∪ {R, L}`. -/
  act : SingleAct A
  deriving DecidableEq, Inhabited

/-- Natural-language symbol length of one single-tape instruction `q_i α → q_j β,`
(`main.tex:536`). -/
@[expose]
def SingleInstr.symLen {A : Type*} (ins : SingleInstr A) : ℕ :=
  5 + decDigitsLen ins.srcState + decDigitsLen ins.dstState

@[simp]
theorem SingleInstr.symLen_mk {A : Type*} (s : ℕ) (r : A) (d : ℕ) (ac : SingleAct A) :
    (SingleInstr.mk s r d ac).symLen = 5 + decDigitsLen s + decDigitsLen d := by
  rfl

theorem SingleInstr.seven_le_symLen {A : Type*} (ins : SingleInstr A) : 7 ≤ ins.symLen := by
  have h1 := one_le_decDigitsLen ins.srcState
  have h2 := one_le_decDigitsLen ins.dstState
  rw [SingleInstr.symLen]; omega

/-- Natural-language symbol length `|P|` of a program `List (SingleInstr A)`. -/
@[expose]
def progSymLen {A : Type*} (instrs : List (SingleInstr A)) : ℕ :=
  (instrs.map SingleInstr.symLen).sum

@[simp] theorem progSymLen_nil {A : Type*} : progSymLen ([] : List (SingleInstr A)) = 0 := by rfl
@[simp] theorem progSymLen_cons {A : Type*} (ins : SingleInstr A) (rest : List (SingleInstr A)) :
    progSymLen (ins :: rest) = ins.symLen + progSymLen rest := by
  simp [progSymLen]

theorem seven_mul_length_le_progSymLen {A : Type*} (instrs : List (SingleInstr A)) :
    7 * instrs.length ≤ progSymLen instrs := by
  induction instrs with
  | nil => simp
  | cons ins rest ih =>
    have h7 := ins.seven_le_symLen
    simp only [List.length_cons, progSymLen_cons]
    omega

/-- Idle-run instructions `q_1 α → q_1 α` and `q_2 α → q_2 α` added at the start of Section 4
(`main.tex:669-673`). -/
@[expose]
def idleRunInstrs {A : Type*} (syms : List A) : List (SingleInstr A) :=
  (syms.map fun a ↦ ⟨1, a, 1, .write a⟩) ++ (syms.map fun a ↦ ⟨2, a, 2, .write a⟩)

@[simp]
theorem length_idleRunInstrs {A : Type*} (syms : List A) :
    (idleRunInstrs syms).length = 2 * syms.length := by
  simp [idleRunInstrs]; omega

theorem mem_idleRunInstrs_iff {A : Type*} {syms : List A} {ins : SingleInstr A} :
    ins ∈ idleRunInstrs syms ↔
      (∃ a ∈ syms, ins = ⟨1, a, 1, .write a⟩) ∨ ∃ a ∈ syms, ins = ⟨2, a, 2, .write a⟩ := by
  simp only [idleRunInstrs, List.mem_append, List.mem_map]
  constructor
  · rintro (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
    · exact Or.inl ⟨a, ha, rfl⟩
    · exact Or.inr ⟨a, ha, rfl⟩
  · rintro (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
    · exact Or.inl ⟨a, ha, rfl⟩
    · exact Or.inr ⟨a, ha, rfl⟩

/-- Maximum state index `U` occurring in `instrs` (at least `2` so `0, 1, 2 ≤ U`,
`main.tex:695`). -/
@[expose]
def maxStateIndex {A : Type*} (instrs : List (SingleInstr A)) : ℕ :=
  instrs.foldl (fun acc ins ↦ max acc (max ins.srcState ins.dstState)) 2

@[simp]
theorem maxStateIndex_nil {A : Type*} : maxStateIndex ([] : List (SingleInstr A)) = 2 := by
  rfl

private theorem foldl_maxState_max {A : Type*} (a b : ℕ) (l : List (SingleInstr A)) :
    l.foldl (fun acc ins ↦ max acc (max ins.srcState ins.dstState)) (max a b) =
      max a (l.foldl (fun acc ins ↦ max acc (max ins.srcState ins.dstState)) b) := by
  induction l generalizing a b with
  | nil => rfl
  | cons ins l ih =>
    simp only [List.foldl_cons]
    rw [show max (max a b) (max ins.srcState ins.dstState) =
      max a (max b (max ins.srcState ins.dstState)) by omega, ih]

@[simp]
theorem maxStateIndex_cons {A : Type*} (ins : SingleInstr A) (rest : List (SingleInstr A)) :
    maxStateIndex (ins :: rest) = max (max ins.srcState ins.dstState) (maxStateIndex rest) := by
  simp only [maxStateIndex, List.foldl_cons]
  rw [Nat.max_comm 2 (max ins.srcState ins.dstState), foldl_maxState_max]

theorem two_le_maxStateIndex {A : Type*} (instrs : List (SingleInstr A)) :
    2 ≤ maxStateIndex instrs := by
  induction instrs with
  | nil => simp
  | cons _ _ ih => simp only [maxStateIndex_cons]; omega

theorem le_maxStateIndex_of_mem {A : Type*} {instrs : List (SingleInstr A)} {ins : SingleInstr A}
    (h : ins ∈ instrs) :
    ins.srcState ≤ maxStateIndex instrs ∧ ins.dstState ≤ maxStateIndex instrs := by
  induction instrs with
  | nil => simp at h
  | cons hd tl ih =>
    simp only [List.mem_cons] at h
    rcases h with rfl | h
    · simp only [maxStateIndex_cons]; omega
    · obtain ⟨hs, hd'⟩ := ih h
      simp only [maxStateIndex_cons]; omega

/-- Well-formed single-tape deterministic Turing machine satisfying all standing agreements of
Sections 3.1 and 4.1 (`main.tex:492-535, 669-701`), bundled with its finite alphabet listing and
injective `(r + 1)`-bit inner symbol code `c : A → List Bool`. -/
structure SingleTapeTM (A : Type*) [DecidableEq A] where
  /-- Designated symbols `Λ, ⊳, 0, 1`. -/
  alph : TapeAlphabet A
  /-- Exhaustive duplicate-free list of the tape alphabet `A`. -/
  syms : List A
  /-- Every `a : A` appears in `syms`. -/
  mem_syms : ∀ a : A, a ∈ syms
  /-- `syms` has no duplicate entries. -/
  nodup_syms : syms.Nodup
  /-- Program instructions (prior to appending idle-run rules on `q₁, q₂`). -/
  instrs : List (SingleInstr A)
  /-- Non-empty program (`N - 2|A| ≠ 0`, `main.tex:875`). -/
  instrs_nonempty : instrs ≠ []
  /-- Determinism: at most one instruction in `instrs` matches `(q_i, α)`, and none starts in
  halting states `1` or `2` (which receive `idleRunInstrs`). -/
  deterministic :
    (∀ ins ∈ instrs, ins.srcState ≠ 1 ∧ ins.srcState ≠ 2) ∧
      ∀ i₁ ∈ instrs, ∀ i₂ ∈ instrs,
        i₁.srcState = i₂.srcState → i₁.readSym = i₂.readSym → i₁ = i₂
  /-- Start symbol `⊳` is neither written onto non-`⊳` cells nor erased, and left moves on `⊳` are
  absent (`main.tex:496-497, 530-532`). -/
  start_safe :
    ∀ ins ∈ instrs,
      (ins.readSym = alph.start → ins.act ≠ .moveL ∧ ∀ b, ins.act = .write b → b = alph.start) ∧
        (ins.readSym ≠ alph.start → ins.act ≠ .write alph.start)
  /-- No hanging non-halting states (`main.tex:526-534`). -/
  no_hanging :
    ∀ q : ℕ, (q = 0 ∨ ∃ ins ∈ instrs, ins.dstState = q) → q ≠ 1 → q ≠ 2 →
      ∀ a : A, ∃ ins ∈ instrs, ins.srcState = q ∧ ins.readSym = a
  /-- Bit parameter `r` so `(r + 1)`-bit tuples encode states and alphabet (`main.tex:692-698`). -/
  r : ℕ
  /-- Capacity bound `2 ^ (r + 1) ≥ |A| + U + 1` (`main.tex:695`). -/
  capacity : syms.length + maxStateIndex instrs + 1 ≤ 2 ^ (r + 1)
  /-- Inner symbol encoding `c : A → List Bool` into `(r + 1)`-bit tuples (`main.tex:697`). -/
  symCode : A → List Bool
  /-- Every `symCode a` has length `r + 1`. -/
  symCode_len : ∀ a : A, (symCode a).length = r + 1
  /-- `symCode` is injective on `A`. -/
  symCode_injective : Function.Injective symCode

/-- Full instruction list of `P` including the `2|A|` idle-run rules (`main.tex:669-673, 845`). -/
@[expose]
def SingleTapeTM.fullInstrs {A : Type*} [DecidableEq A] (P : SingleTapeTM A) :
    List (SingleInstr A) :=
  idleRunInstrs P.syms ++ P.instrs

@[simp]
theorem SingleTapeTM.length_fullInstrs {A : Type*} [DecidableEq A] (P : SingleTapeTM A) :
    P.fullInstrs.length = 2 * P.syms.length + P.instrs.length := by
  simp [SingleTapeTM.fullInstrs]

theorem SingleTapeTM.fullInstrs_ne_nil {A : Type*} [DecidableEq A] (P : SingleTapeTM A) :
    P.fullInstrs ≠ [] := by
  simp [SingleTapeTM.fullInstrs, P.instrs_nonempty]

theorem SingleTapeTM.length_instrs_le_fullInstrs {A : Type*} [DecidableEq A] (P : SingleTapeTM A) :
    P.instrs.length ≤ P.fullInstrs.length := by
  simp

theorem SingleTapeTM.mem_fullInstrs_iff {A : Type*} [DecidableEq A] {P : SingleTapeTM A}
    {ins : SingleInstr A} :
    ins ∈ P.fullInstrs ↔
      (∃ a ∈ P.syms, ins = ⟨1, a, 1, .write a⟩) ∨
        (∃ a ∈ P.syms, ins = ⟨2, a, 2, .write a⟩) ∨ ins ∈ P.instrs := by
  rw [SingleTapeTM.fullInstrs, List.mem_append, mem_idleRunInstrs_iff, or_assoc]

/-- Instantaneous tape configuration of a single-tape Turing machine
(`main.tex:510-515, 892-896`). -/
@[ext]
structure SingleTapeCfg (A : Type*) where
  /-- Current internal state index `i`. -/
  state : ℕ
  /-- Current head cell index `η`. -/
  head : ℕ
  /-- Tape contents `ε : ℕ → A`. -/
  tape : ℕ → A

/-- Initial tape configuration `K(0)` on input `X : List A` (`main.tex:510-514, 1243-1259`):
cell `0` holds `⊳`, cells `1 .. |X|` hold `X`, cells `> |X|` hold `Λ`, `head = 0`, `state = 0`. -/
@[expose]
def initSingleCfg {A : Type*} (alph : TapeAlphabet A) (X : List A) : SingleTapeCfg A where
  state := 0
  head := 0
  tape m :=
    if m = 0 then alph.start
    else if h : m - 1 < X.length then X[m - 1]
    else alph.blank

@[simp]
theorem initSingleCfg_state {A : Type*} (alph : TapeAlphabet A) (X : List A) :
    (initSingleCfg alph X).state = 0 := by rfl

@[simp]
theorem initSingleCfg_head {A : Type*} (alph : TapeAlphabet A) (X : List A) :
    (initSingleCfg alph X).head = 0 := by rfl

@[simp]
theorem initSingleCfg_tape {A : Type*} (alph : TapeAlphabet A) (X : List A) (m : ℕ) :
    (initSingleCfg alph X).tape m =
      if m = 0 then alph.start
      else if h : m - 1 < X.length then X[m - 1]
      else alph.blank := by rfl

/-- One step of `P` on `cfg` using `P.fullInstrs` (`main.tex:517-535, 669-673`). -/
@[expose]
def stepSingleCfg {A : Type*} [DecidableEq A] (P : SingleTapeTM A) (cfg : SingleTapeCfg A) :
    SingleTapeCfg A :=
  match P.fullInstrs.find?
      (fun ins ↦ ins.srcState == cfg.state && ins.readSym == cfg.tape cfg.head) with
  | none => cfg
  | some ins =>
    match ins.act with
    | .write b => { state := ins.dstState, head := cfg.head, tape :=
      Function.update cfg.tape cfg.head b }
    | .moveR => { state := ins.dstState, head := cfg.head + 1, tape := cfg.tape }
    | .moveL => { state := ins.dstState, head := cfg.head - 1, tape := cfg.tape }

theorem stepSingleCfg_of_find?_none {A : Type*} [DecidableEq A] {P : SingleTapeTM A}
    {cfg : SingleTapeCfg A}
    (h : P.fullInstrs.find?
      (fun ins ↦ ins.srcState == cfg.state && ins.readSym == cfg.tape cfg.head) = none) :
    stepSingleCfg P cfg = cfg := by
  simp [stepSingleCfg, h]

theorem stepSingleCfg_of_find?_some {A : Type*} [DecidableEq A] {P : SingleTapeTM A}
    {cfg : SingleTapeCfg A} {ins : SingleInstr A}
    (h : P.fullInstrs.find?
      (fun ins ↦ ins.srcState == cfg.state && ins.readSym == cfg.tape cfg.head) = some ins) :
    stepSingleCfg P cfg =
      match ins.act with
      | .write b => { state := ins.dstState, head := cfg.head, tape :=
        Function.update cfg.tape cfg.head b }
      | .moveR => { state := ins.dstState, head := cfg.head + 1, tape := cfg.tape }
      | .moveL => { state := ins.dstState, head := cfg.head - 1, tape := cfg.tape } := by
  simp [stepSingleCfg, h]

/-- Configuration `K(t)` after `t` steps of `P` on input `X`. -/
@[expose]
def runSingleCfg {A : Type*} [DecidableEq A] (P : SingleTapeTM A) (X : List A) (t : ℕ) :
    SingleTapeCfg A :=
  (stepSingleCfg P)^[t] (initSingleCfg P.alph X)

@[simp]
theorem runSingleCfg_zero {A : Type*} [DecidableEq A] (P : SingleTapeTM A) (X : List A) :
    runSingleCfg P X 0 = initSingleCfg P.alph X := by
  rfl

theorem runSingleCfg_succ {A : Type*} [DecidableEq A] (P : SingleTapeTM A) (X : List A) (t : ℕ) :
    runSingleCfg P X (t + 1) = stepSingleCfg P (runSingleCfg P X t) := by
  simp [runSingleCfg, Function.iterate_succ_apply']

/-- `P` accepts input `X` within `T` steps if `(runSingleCfg P X T).state = 1` (since `q₁` idles
once entered, `main.tex:669-673, 1227-1231`). -/
@[expose]
def singleAcceptsWithin {A : Type*} [DecidableEq A] (P : SingleTapeTM A) (X : List A) (T : ℕ) :
    Prop :=
  (runSingleCfg P X T).state = 1

theorem singleAcceptsWithin_iff {A : Type*} [DecidableEq A] {P : SingleTapeTM A} {X : List A}
    {T : ℕ} : singleAcceptsWithin P X T ↔ (runSingleCfg P X T).state = 1 := by
  rfl

end Papers.arxiv_1907_04521
