module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Grossack, "Extensions of Abelian
   Automata Groups", arXiv:1903.06997, https://arxiv.org/abs/1903.06997. Original paper
   copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.Automata.Transducers.Transducer
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.List.Infix
public import Mathlib.Logic.Relation

import Mathlib.Data.ZMod.Defs
import Mathlib.Tactic.FinCases

/-!
# Mealy Automata and Binary Rooted Tree Automorphisms

This module formalizes Section 1.1 (*Some Important Definitions*, `main.tex:117-344`) of
Chris Grossack, *Extensions of Abelian Automata Groups* (*Fractional Elements in Abelian Automata
Groups*, `arXiv:1903.06997`).

## Main definitions

* `Papers.arxiv_1903_06997.TreeAut`: automorphisms of the infinite rooted binary tree
  `List (Fin 2)` (length- and prefix-preserving bijections), forming a group under composition
  with parity (`TreeAut.isOdd`), 0- and 1-residuals (`TreeAut.res`), and action on Cantor space
  `ℕ → Fin 2` (`TreeAut.evalStream`).
* `Papers.arxiv_1903_06997.MealyAutomaton`: binary Mealy automata `(S, τ)` with finite-word
  evaluation `MealyAutomaton.evalWord`, infinite-word evaluation `MealyAutomaton.evalStream`,
  a `Cslib.Automata.Transducer` instance, invertibility (`MealyAutomaton.IsInvertible`),
  realization in `TreeAut` (`MealyAutomaton.eval`), and the generated automata group
  `MealyAutomaton.group`.
* `Papers.arxiv_1903_06997.MealyHom`: homomorphisms of Mealy automata preserving transitions.

## Main results

* `Papers.arxiv_1903_06997.TreeAut.ext_coind`: coinductive extensionality of tree automorphisms
  from parity and residuals.
* `Papers.arxiv_1903_06997.TreeAut.evalStream_injective`: two tree automorphisms agree on
  `ℕ → Fin 2` iff they agree on `List (Fin 2)`.
* `Papers.arxiv_1903_06997.MealyAutomaton.isAbelian_iff_sutner`: Sutner's residual
  characterization of abelian automata groups (`main.tex:330-334`).
* `Papers.arxiv_1903_06997.MealyAutomaton.isBoolean_iff_gamma_eq_one`: characterization of
  boolean abelian automata groups (`main.tex:333-334`).
* `Papers.arxiv_1903_06997.MealyAutomaton.abelian_res_mul_zero`,
  `Papers.arxiv_1903_06997.MealyAutomaton.abelian_res_mul_one`,
  `Papers.arxiv_1903_06997.MealyAutomaton.abelian_res_inv_zero`,
  `Papers.arxiv_1903_06997.MealyAutomaton.abelian_res_inv_one`: the residual addition and
  negation laws used in Theorem 1 (`main.tex:500-515`).
-/

public section

namespace Papers.arxiv_1903_06997

private theorem fin2_eq_zero_or_one (a : Fin 2) : a = 0 ∨ a = 1 := by
  match a with
  | ⟨0, _⟩ => exact Or.inl rfl
  | ⟨1, _⟩ => exact Or.inr rfl

/-- Flip a binary letter `a ∈ Fin 2` when `b = true`, and leave it unchanged when `b = false`. -/
@[expose] def flipIf (b : Bool) (a : Fin 2) : Fin 2 :=
  if b then a + 1 else a

@[simp] theorem flipIf_false (a : Fin 2) : flipIf false a = a := rfl

@[simp] theorem flipIf_true (a : Fin 2) : flipIf true a = a + 1 := rfl

@[simp] theorem flipIf_flipIf (b c : Bool) (a : Fin 2) :
    flipIf b (flipIf c a) = flipIf (xor b c) a := by
  cases b <;> cases c <;> fin_cases a <;> decide

theorem flipIf_self (b : Bool) (a : Fin 2) : flipIf b (flipIf b a) = a := by
  cases b <;> fin_cases a <;> decide

theorem flipIf_injective (b : Bool) : Function.Injective (flipIf b) := by
  intro x y h
  have := congrArg (flipIf b) h
  simpa only [flipIf_self] using this

theorem flipIf_eq_iff (b : Bool) (x y : Fin 2) : flipIf b x = y ↔ x = flipIf b y := by
  constructor <;> intro h
  · rw [← h, flipIf_self]
  · rw [h, flipIf_self]

/-- An automorphism of the infinite rooted binary tree `List (Fin 2)`, i.e., a length- and
prefix-preserving bijection of binary words. -/
structure TreeAut where
  /-- The underlying bijection on finite binary words. -/
  toEquiv : List (Fin 2) ≃ List (Fin 2)
  /-- Word lengths are preserved. -/
  length_apply : ∀ w, (toEquiv w).length = w.length
  /-- Prefix relations are preserved. -/
  prefix_apply : ∀ u v, toEquiv u <+: toEquiv (u ++ v)

namespace TreeAut

instance instEquivLike : EquivLike TreeAut (List (Fin 2)) (List (Fin 2)) where
  coe f := f.toEquiv
  inv f := f.toEquiv.symm
  left_inv f := f.toEquiv.left_inv
  right_inv f := f.toEquiv.right_inv
  coe_injective' f g h _ := by
    cases f
    cases g
    cases Equiv.coe_fn_injective h
    rfl

@[ext] theorem ext {f g : TreeAut} (h : ∀ w, f w = g w) : f = g :=
  DFunLike.ext f g h

@[simp] theorem coe_toEquiv (f : TreeAut) : ⇑f.toEquiv = ⇑f := by rfl

@[simp] theorem length_eq (f : TreeAut) (w : List (Fin 2)) : (f w).length = w.length :=
  f.length_apply w

@[simp] theorem map_nil (f : TreeAut) : f [] = [] :=
  List.eq_nil_of_length_eq_zero (by simpa only [List.length_nil] using f.length_eq [])

theorem prefix_map (f : TreeAut) (u v : List (Fin 2)) : f u <+: f (u ++ v) :=
  f.prefix_apply u v

theorem length_symm_eq (f : TreeAut) (w : List (Fin 2)) :
    (f.toEquiv.symm w).length = w.length := by
  have h := f.length_apply (f.toEquiv.symm w)
  simpa only [Equiv.apply_symm_apply] using h.symm

theorem prefix_symm_map (f : TreeAut) (u v : List (Fin 2)) :
    f.toEquiv.symm u <+: f.toEquiv.symm (u ++ v) := by
  set x := (f.toEquiv.symm (u ++ v)).take u.length
  have hx_pref : x <+: f.toEquiv.symm (u ++ v) := List.take_prefix _ _
  obtain ⟨t, ht⟩ := hx_pref
  have hfx_pref : f x <+: u ++ v := by
    have h : f x <+: f (x ++ t) := f.prefix_map x t
    rw [ht] at h
    simpa only [← coe_toEquiv, Equiv.apply_symm_apply] using h
  have hlen : u.length ≤ (f.toEquiv.symm (u ++ v)).length := by
    rw [f.length_symm_eq, List.length_append]
    exact Nat.le_add_right _ _
  have hfx_len : (f x).length = u.length := by
    rw [f.length_eq, List.length_take_of_le hlen]
  have hfx_eq : f x = u := by
    obtain ⟨r₁, hr₁⟩ := hfx_pref
    have htake : (u ++ v).take u.length = u := List.take_left
    rw [← hr₁, ← hfx_len, List.take_left] at htake
    exact htake
  have hx_eq : x = f.toEquiv.symm u := by
    apply f.toEquiv.injective
    simpa only [coe_toEquiv, Equiv.apply_symm_apply] using hfx_eq
  rw [← hx_eq]
  exact ⟨t, ht⟩

/-- Composition of binary tree automorphisms `(f * g) w = f (g w)`. -/
def comp (f g : TreeAut) : TreeAut where
  toEquiv := g.toEquiv.trans f.toEquiv
  length_apply w := by rw [Equiv.trans_apply, f.length_apply, g.length_apply]
  prefix_apply u v := by
    obtain ⟨t, ht⟩ := g.prefix_apply u v
    simpa only [Equiv.trans_apply, ht] using f.prefix_apply (g.toEquiv u) t

/-- Inverse of a binary tree automorphism. -/
def symm (f : TreeAut) : TreeAut where
  toEquiv := f.toEquiv.symm
  length_apply := f.length_symm_eq
  prefix_apply := f.prefix_symm_map

/-- Identity automorphism of the binary tree. -/
def id : TreeAut where
  toEquiv := Equiv.refl _
  length_apply _ := rfl
  prefix_apply u v := List.prefix_append u v

instance instGroup : Group TreeAut where
  one := TreeAut.id
  mul := TreeAut.comp
  inv := TreeAut.symm
  mul_assoc f g h := by apply TreeAut.ext; intro w; rfl
  one_mul f := by apply TreeAut.ext; intro w; rfl
  mul_one f := by apply TreeAut.ext; intro w; rfl
  inv_mul_cancel f := by
    apply TreeAut.ext
    intro w
    exact f.toEquiv.symm_apply_apply w

@[simp] theorem one_apply (w : List (Fin 2)) : (1 : TreeAut) w = w := by rfl

@[simp] theorem mul_apply (f g : TreeAut) (w : List (Fin 2)) : (f * g) w = f (g w) := by rfl

@[simp] theorem inv_apply (f : TreeAut) (w : List (Fin 2)) : f⁻¹ w = f.toEquiv.symm w := by rfl

theorem inv_apply_apply (f : TreeAut) (w : List (Fin 2)) : f⁻¹ (f w) = w := by
  exact f.toEquiv.symm_apply_apply w

theorem apply_inv_apply (f : TreeAut) (w : List (Fin 2)) : f (f⁻¹ w) = w := by
  exact f.toEquiv.apply_symm_apply w

/-- Parity of a tree automorphism: `true` if `f` flips the first bit (odd), `false` if even. -/
def isOdd (f : TreeAut) : Bool :=
  decide (f [0] = [1])

/-- Action of `f` on the first bit of a nonempty word. -/
def headBit (f : TreeAut) (a : Fin 2) : Fin 2 :=
  flipIf f.isOdd a

theorem headBit_eq_flipIf (f : TreeAut) (a : Fin 2) : f.headBit a = flipIf f.isOdd a := by rfl

private theorem apply_singleton_cases (f : TreeAut) :
    (f [0] = [0] ∧ f [1] = [1]) ∨ (f [0] = [1] ∧ f [1] = [0]) := by
  have h0 : (f [0]).length = 1 := f.length_eq [0]
  have h1 : (f [1]).length = 1 := f.length_eq [1]
  rcases List.length_eq_one_iff.mp h0 with ⟨a, ha⟩
  rcases List.length_eq_one_iff.mp h1 with ⟨b, hb⟩
  have hne : f [0] ≠ f [1] := fun h ↦ by
    have := f.toEquiv.injective h
    exact absurd this (by decide)
  rw [ha, hb] at hne
  fin_cases a <;> fin_cases b
  · exact absurd rfl hne
  · left; exact ⟨ha, hb⟩
  · right; exact ⟨ha, hb⟩
  · exact absurd rfl hne

theorem apply_singleton (f : TreeAut) (a : Fin 2) : f [a] = [f.headBit a] := by
  rcases f.apply_singleton_cases with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · have hodd : f.isOdd = false := by
      unfold isOdd
      rw [h0]
      decide
    unfold headBit
    rw [hodd, flipIf_false]
    rcases fin2_eq_zero_or_one a with rfl | rfl
    · exact h0
    · exact h1
  · have hodd : f.isOdd = true := by
      unfold isOdd
      rw [h0]
      decide
    unfold headBit
    rw [hodd, flipIf_true]
    rcases fin2_eq_zero_or_one a with rfl | rfl
    · exact h0
    · exact h1

theorem isOdd_eq_true_iff (f : TreeAut) : f.isOdd = true ↔ f [0] = [1] := by
  unfold isOdd
  exact decide_eq_true_iff

theorem isOdd_eq_false_iff (f : TreeAut) : f.isOdd = false ↔ f [0] = [0] := by
  rcases f.apply_singleton_cases with ⟨h0, _⟩ | ⟨h0, _⟩
  · constructor
    · intro _; exact h0
    · intro _; unfold isOdd; rw [h0]; decide
  · constructor
    · intro hf
      unfold isOdd at hf
      rw [h0] at hf
      exact absurd hf (by decide)
    · intro h0'
      rw [h0] at h0'
      exact absurd h0' (by decide)

theorem apply_cons_head (f : TreeAut) (a : Fin 2) (w : List (Fin 2)) :
    f (a :: w) = f.headBit a :: (f (a :: w)).tail := by
  have hp : f [a] <+: f ([a] ++ w) := f.prefix_map [a] w
  rw [f.apply_singleton a] at hp
  rcases hp with ⟨t, ht⟩
  simp only [List.singleton_append] at ht
  rw [← ht]
  rfl

@[simp] theorem isOdd_one : (1 : TreeAut).isOdd = false := by
  rw [isOdd_eq_false_iff, one_apply]

@[simp] theorem headBit_one (a : Fin 2) : (1 : TreeAut).headBit a = a := by
  simp [headBit]

@[simp] theorem isOdd_mul (f g : TreeAut) : (f * g).isOdd = xor f.isOdd g.isOdd := by
  have h1 : (f * g) [0] = [flipIf (xor f.isOdd g.isOdd) 0] := by
    rw [mul_apply, g.apply_singleton 0, f.apply_singleton (g.headBit 0)]
    simp [headBit]
  cases hf : f.isOdd <;> cases hg : g.isOdd <;> simp only [hf, hg] at h1 ⊢
  · exact (isOdd_eq_false_iff (f * g)).mpr h1
  · exact (isOdd_eq_true_iff (f * g)).mpr h1
  · exact (isOdd_eq_true_iff (f * g)).mpr h1
  · exact (isOdd_eq_false_iff (f * g)).mpr h1

@[simp] theorem headBit_mul (f g : TreeAut) (a : Fin 2) :
    (f * g).headBit a = f.headBit (g.headBit a) := by
  simp [headBit]

@[simp] theorem isOdd_inv (f : TreeAut) : f⁻¹.isOdd = f.isOdd := by
  have h : (f⁻¹ * f).isOdd = false := by rw [inv_mul_cancel, isOdd_one]
  rw [isOdd_mul] at h
  cases hf : f.isOdd <;> cases hi : f⁻¹.isOdd <;> simp_all

@[simp] theorem headBit_inv (f : TreeAut) (a : Fin 2) : f⁻¹.headBit a = f.headBit a := by
  simp [headBit]

@[simp] theorem headBit_headBit (f : TreeAut) (a : Fin 2) : f.headBit (f.headBit a) = a := by
  simp [headBit]

/-- The `a`-residual `∂_a f` of a binary tree automorphism `f`, satisfying
`f (a :: w) = f.headBit a :: (f.res a) w`. -/
def res (a : Fin 2) (f : TreeAut) : TreeAut where
  toEquiv :=
    { toFun := fun w ↦ (f (a :: w)).tail
      invFun := fun w ↦ (f⁻¹ (f.headBit a :: w)).tail
      left_inv := fun w ↦ by
        have h1 := f.apply_cons_head a w
        have h2 := f.inv_apply_apply (a :: w)
        rw [h1] at h2
        simpa only [List.tail_cons] using congrArg List.tail h2
      right_inv := fun w ↦ by
        have h1 := f⁻¹.apply_cons_head (f.headBit a) w
        rw [headBit_inv, headBit_headBit] at h1
        have h2 := f.apply_inv_apply (f.headBit a :: w)
        rw [h1] at h2
        simpa only [List.tail_cons] using congrArg List.tail h2 }
  length_apply w := by
    have h1 := f.apply_cons_head a w
    have h2 := f.length_eq (a :: w)
    rw [h1] at h2
    exact Nat.succ.inj h2
  prefix_apply u v := by
    have h := f.prefix_map (a :: u) v
    rw [f.apply_cons_head a u, List.cons_append, f.apply_cons_head a (u ++ v)] at h
    exact (List.cons_prefix_cons.mp h).2

theorem apply_cons (f : TreeAut) (a : Fin 2) (w : List (Fin 2)) :
    f (a :: w) = f.headBit a :: f.res a w :=
  f.apply_cons_head a w

theorem ext_res {f g : TreeAut} (hodd : f.isOdd = g.isOdd)
    (h0 : f.res 0 = g.res 0) (h1 : f.res 1 = g.res 1) : f = g := by
  ext w
  cases w with
  | nil => simp [map_nil]
  | cons a t =>
    rw [f.apply_cons a t, g.apply_cons a t]
    have hhd : f.headBit a = g.headBit a := by simp [headBit, hodd]
    rw [hhd]
    rcases fin2_eq_zero_or_one a with rfl | rfl
    · rw [h0]
    · rw [h1]

/-- Coinductive extensionality for binary tree automorphisms: any bisimulation on parity and
residuals is contained in equality. -/
theorem ext_coind (R : TreeAut → TreeAut → Prop)
    (hR : ∀ f g, R f g → f.isOdd = g.isOdd ∧ R (f.res 0) (g.res 0) ∧ R (f.res 1) (g.res 1))
    {f g : TreeAut} (hfg : R f g) : f = g := by
  have hlen : ∀ n : ℕ, ∀ f g : TreeAut, R f g → ∀ w : List (Fin 2), w.length = n → f w = g w := by
    intro n
    induction n with
    | zero =>
      intro f g _ w hw
      rw [List.eq_nil_of_length_eq_zero hw, map_nil, map_nil]
    | succ n ih =>
      intro f g hfg w hw
      cases w with
      | nil => simp at hw
      | cons a t =>
        obtain ⟨hodd, hr0, hr1⟩ := hR f g hfg
        rw [f.apply_cons a t, g.apply_cons a t]
        have hhd : f.headBit a = g.headBit a := by simp [headBit, hodd]
        have htlen : t.length = n := by simpa only [List.length_cons, Nat.succ.injEq] using hw
        rw [hhd]
        rcases fin2_eq_zero_or_one a with rfl | rfl
        · rw [ih _ _ hr0 t htlen]
        · rw [ih _ _ hr1 t htlen]
  apply TreeAut.ext
  intro w
  exact hlen w.length f g hfg w rfl

@[simp] theorem res_one (a : Fin 2) : (1 : TreeAut).res a = 1 := by
  apply TreeAut.ext
  intro w
  have h := (1 : TreeAut).apply_cons a w
  simpa only [one_apply, headBit_one, List.cons.injEq, true_and] using h.symm

@[simp] theorem res_mul (a : Fin 2) (f g : TreeAut) :
    (f * g).res a = f.res (g.headBit a) * g.res a := by
  apply TreeAut.ext
  intro w
  have h1 := (f * g).apply_cons a w
  rw [mul_apply, g.apply_cons a w, f.apply_cons (g.headBit a) (g.res a w), ← headBit_mul] at h1
  simpa only [mul_apply, List.cons.injEq, true_and] using h1.symm

@[simp] theorem res_inv (a : Fin 2) (f : TreeAut) :
    f⁻¹.res a = (f.res (f.headBit a))⁻¹ := by
  have h : (f⁻¹ * f).res (f.headBit a) = 1 := by rw [inv_mul_cancel, res_one]
  rw [res_mul, headBit_headBit] at h
  exact eq_inv_of_mul_eq_one_left h

/-- Action of a tree automorphism on infinite binary words `ℕ → Fin 2` (Cantor space `2^ω`). -/
def evalStreamAux : ℕ → TreeAut → (ℕ → Fin 2) → Fin 2
  | 0, f, w => f.headBit (w 0)
  | n + 1, f, w => evalStreamAux n (f.res (w 0)) (fun k ↦ w (k + 1))

/-- Evaluation of a tree automorphism as a function on infinite binary streams `2^ω`. -/
def evalStream (f : TreeAut) (w : ℕ → Fin 2) (n : ℕ) : Fin 2 :=
  evalStreamAux n f w

@[simp] theorem evalStream_zero (f : TreeAut) (w : ℕ → Fin 2) :
    f.evalStream w 0 = f.headBit (w 0) := by rfl

@[simp] theorem evalStream_succ (f : TreeAut) (w : ℕ → Fin 2) (n : ℕ) :
    f.evalStream w (n + 1) = (f.res (w 0)).evalStream (fun k ↦ w (k + 1)) n := by rfl

@[simp] theorem evalStream_one (w : ℕ → Fin 2) : (1 : TreeAut).evalStream w = w := by
  funext n
  induction n generalizing w with
  | zero => simp [evalStream_zero]
  | succ n ih => simp [evalStream_succ, ih]

theorem evalStream_mul (f g : TreeAut) (w : ℕ → Fin 2) :
    (f * g).evalStream w = f.evalStream (g.evalStream w) := by
  funext n
  induction n generalizing f g w with
  | zero => simp [evalStream_zero]
  | succ n ih =>
    simp only [evalStream_succ, res_mul, evalStream_zero]
    exact ih (f.res (g.headBit (w 0))) (g.res (w 0)) (fun k ↦ w (k + 1))

theorem evalStream_prefix (f : TreeAut) (w : ℕ → Fin 2) (n : ℕ) :
    List.ofFn (fun i : Fin n ↦ f.evalStream w i) = f (List.ofFn (fun i : Fin n ↦ w i)) := by
  induction n generalizing f w with
  | zero => simp [map_nil]
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ, f.apply_cons]
    simp only [Fin.val_zero, evalStream_zero, Fin.val_succ, evalStream_succ, List.cons.injEq,
      true_and]
    exact ih (f.res (w 0)) (fun k ↦ w (k + 1))

/-- Two binary tree automorphisms are equal iff they induce the same map on `2^ω`. -/
theorem evalStream_injective : Function.Injective TreeAut.evalStream := by
  intro f g h
  ext w
  let s : ℕ → Fin 2 := fun n ↦ w.getD n 0
  have hw : List.ofFn (fun i : Fin w.length ↦ s i) = w := by
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp [s, List.getD_eq_getElem?_getD]
  have hf := f.evalStream_prefix s w.length
  have hg := g.evalStream_prefix s w.length
  rw [hw] at hf hg
  rw [← hf, ← hg, h]

end TreeAut

/-- A binary Mealy automaton `A = (S, τ)` over the binary alphabet `Fin 2`. -/
@[ext]
structure MealyAutomaton (S : Type*) where
  /-- Transition function `τ : S × 2 → S × 2` sending `(s, a)` to `(∂_a s, s(a))`. -/
  trans : S → Fin 2 → S × Fin 2

namespace MealyAutomaton

variable {S T : Type*}

/-- The `a`-residual state `∂_a s` of state `s` in `A`. -/
def res (A : MealyAutomaton S) (a : Fin 2) (s : S) : S :=
  (A.trans s a).1

theorem res_eq (A : MealyAutomaton S) (a : Fin 2) (s : S) : A.res a s = (A.trans s a).1 := by rfl

/-- The output letter `s(a)` of state `s` on input bit `a`. -/
def out (A : MealyAutomaton S) (a : Fin 2) (s : S) : Fin 2 :=
  (A.trans s a).2

theorem out_eq (A : MealyAutomaton S) (a : Fin 2) (s : S) : A.out a s = (A.trans s a).2 := by rfl

/-- Evaluation of state `s` on finite binary words `2*` (`main.tex:135-137`). -/
def evalWord (A : MealyAutomaton S) : S → List (Fin 2) → List (Fin 2)
  | _, [] => []
  | s, a :: w => A.out a s :: A.evalWord (A.res a s) w

@[simp] theorem evalWord_nil (A : MealyAutomaton S) (s : S) : A.evalWord s [] = [] := by rfl

@[simp] theorem evalWord_cons (A : MealyAutomaton S) (s : S) (a : Fin 2) (w : List (Fin 2)) :
    A.evalWord s (a :: w) = A.out a s :: A.evalWord (A.res a s) w := by rfl

@[simp] theorem length_evalWord (A : MealyAutomaton S) (s : S) (w : List (Fin 2)) :
    (A.evalWord s w).length = w.length := by
  induction w generalizing s with
  | nil => rfl
  | cons a t ih => simp [ih]

theorem prefix_evalWord (A : MealyAutomaton S) (s : S) (u v : List (Fin 2)) :
    A.evalWord s u <+: A.evalWord s (u ++ v) := by
  induction u generalizing s with
  | nil => exact List.nil_prefix
  | cons a t ih =>
    simp only [List.cons_append, evalWord_cons, List.cons_prefix_cons, true_and]
    exact ih (A.res a s)

/-- Evaluation of state `s` on infinite binary words `2^ω`. -/
def evalStreamAux (A : MealyAutomaton S) : ℕ → S → (ℕ → Fin 2) → Fin 2
  | 0, s, w => A.out (w 0) s
  | n + 1, s, w => A.evalStreamAux n (A.res (w 0) s) (fun k ↦ w (k + 1))

/-- Action of state `s` on Cantor space `2^ω`. -/
def evalStream (A : MealyAutomaton S) (s : S) (w : ℕ → Fin 2) (n : ℕ) : Fin 2 :=
  A.evalStreamAux n s w

/-- Every pointed binary Mealy automaton `(A, s)` is a `Cslib.Automata.Transducer`. -/
instance instTransducer :
    Cslib.Automata.Transducer (MealyAutomaton S × S) (Fin 2) (Fin 2) where
  Translates p xs ys := p.1.evalWord p.2 xs = ys

/-- A binary Mealy automaton is invertible iff every state induces a bijection `Fin 2 → Fin 2`
on output bits. -/
def IsInvertible (A : MealyAutomaton S) : Prop :=
  ∀ s : S, Function.Bijective (fun a : Fin 2 ↦ A.out a s)

theorem isInvertible_iff (A : MealyAutomaton S) :
    A.IsInvertible ↔ ∀ s : S, Function.Bijective (fun a : Fin 2 ↦ A.out a s) :=
  Iff.rfl

/-- Whether state `s` flips input bit `0` to `1` (odd state). -/
def stateIsOdd (A : MealyAutomaton S) (s : S) : Bool :=
  decide (A.out 0 s = 1)

theorem stateIsOdd_eq_true_iff (A : MealyAutomaton S) (s : S) :
    A.stateIsOdd s = true ↔ A.out 0 s = 1 := by
  unfold stateIsOdd
  exact decide_eq_true_iff

theorem out_eq_flipIf (A : MealyAutomaton S) (hA : A.IsInvertible) (s : S) (a : Fin 2) :
    A.out a s = flipIf (A.stateIsOdd s) a := by
  have hinj := (hA s).1
  have hne : A.out 0 s ≠ A.out 1 s := fun h ↦ absurd (hinj h) (by decide)
  unfold stateIsOdd
  generalize h0 : A.out 0 s = x at hne ⊢
  generalize h1 : A.out 1 s = y at hne ⊢
  fin_cases x <;> fin_cases y <;> fin_cases a <;> simp_all

/-- Inverse output evaluation on finite words for an invertible Mealy automaton. -/
def evalWordInv (A : MealyAutomaton S) : S → List (Fin 2) → List (Fin 2)
  | _, [] => []
  | s, b :: w =>
    let a := flipIf (A.stateIsOdd s) b
    a :: A.evalWordInv (A.res a s) w

theorem evalWordInv_evalWord (A : MealyAutomaton S) (hA : A.IsInvertible)
    (s : S) (w : List (Fin 2)) :
    A.evalWordInv s (A.evalWord s w) = w := by
  induction w generalizing s with
  | nil => rfl
  | cons a t ih =>
    simp only [evalWord_cons, evalWordInv, A.out_eq_flipIf hA s a, flipIf_self]
    rw [ih (A.res a s)]

theorem evalWord_evalWordInv (A : MealyAutomaton S) (hA : A.IsInvertible)
    (s : S) (w : List (Fin 2)) :
    A.evalWord s (A.evalWordInv s w) = w := by
  induction w generalizing s with
  | nil => rfl
  | cons b t ih =>
    simp only [evalWordInv, evalWord_cons, A.out_eq_flipIf hA s (flipIf (A.stateIsOdd s) b),
      flipIf_self]
    rw [ih (A.res (flipIf (A.stateIsOdd s) b) s)]

/-- The binary tree automorphism `s̲ ∈ Aut(T_2)` computed by state `s` of an invertible Mealy
automaton `A`. -/
def eval (A : MealyAutomaton S) (hA : A.IsInvertible) (s : S) : TreeAut where
  toEquiv :=
    { toFun := A.evalWord s
      invFun := A.evalWordInv s
      left_inv := A.evalWordInv_evalWord hA s
      right_inv := A.evalWord_evalWordInv hA s }
  length_apply := A.length_evalWord s
  prefix_apply := A.prefix_evalWord s

@[simp] theorem eval_apply (A : MealyAutomaton S) (hA : A.IsInvertible) (s : S)
    (w : List (Fin 2)) : A.eval hA s w = A.evalWord s w := by rfl

@[simp] theorem eval_isOdd (A : MealyAutomaton S) (hA : A.IsInvertible) (s : S) :
    (A.eval hA s).isOdd = A.stateIsOdd s := by
  cases h : A.stateIsOdd s
  · rw [TreeAut.isOdd_eq_false_iff, eval_apply, evalWord_cons, evalWord_nil,
      A.out_eq_flipIf hA s 0, h]
    rfl
  · rw [TreeAut.isOdd_eq_true_iff, eval_apply, evalWord_cons, evalWord_nil,
      A.out_eq_flipIf hA s 0, h]
    rfl

@[simp] theorem eval_res (A : MealyAutomaton S) (hA : A.IsInvertible) (a : Fin 2) (s : S) :
    (A.eval hA s).res a = A.eval hA (A.res a s) := by
  apply TreeAut.ext
  intro w
  have h := (A.eval hA s).apply_cons a w
  simp only [eval_apply, evalWord_cons, List.cons.injEq] at h
  exact h.2.symm

theorem eval_evalStream (A : MealyAutomaton S) (hA : A.IsInvertible) (s : S) (w : ℕ → Fin 2) :
    (A.eval hA s).evalStream w = A.evalStream s w := by
  funext n
  induction n generalizing s w with
  | zero =>
    simp [TreeAut.evalStream_zero, TreeAut.headBit, evalStream, evalStreamAux,
      A.out_eq_flipIf hA s (w 0)]
  | succ n ih =>
    simp [TreeAut.evalStream_succ, evalStream, evalStreamAux, ih]

/-- The automata group `G(A) ≤ Aut(T_2)` generated by the states of an invertible Mealy
automaton `A`. -/
def group (A : MealyAutomaton S) (hA : A.IsInvertible) : Subgroup TreeAut :=
  Subgroup.closure (Set.range (A.eval hA))

theorem group_eq_closure (A : MealyAutomaton S) (hA : A.IsInvertible) :
    A.group hA = Subgroup.closure (Set.range (A.eval hA)) := by rfl

theorem eval_mem_group (A : MealyAutomaton S) (hA : A.IsInvertible) (s : S) :
    A.eval hA s ∈ A.group hA :=
  Subgroup.subset_closure ⟨s, rfl⟩

/-- The automata group `G(A)` is self-similar (closed under both residuals `∂_0` and `∂_1`). -/
theorem res_mem_group (A : MealyAutomaton S) (hA : A.IsInvertible) {f : TreeAut}
    (hf : f ∈ A.group hA) (a : Fin 2) : f.res a ∈ A.group hA := by
  have hpred : ∀ g ∈ A.group hA, ∀ b : Fin 2, g.res b ∈ A.group hA := by
    intro g hg
    refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hg
    · rintro _ ⟨s, rfl⟩ b
      rw [eval_res]
      exact A.eval_mem_group hA (A.res b s)
    · intro b
      rw [TreeAut.res_one]
      exact (A.group hA).one_mem
    · intro x y _ _ hx hy b
      rw [TreeAut.res_mul]
      exact (A.group hA).mul_mem (hx (y.headBit b)) (hy b)
    · intro x _ hx b
      rw [TreeAut.res_inv]
      exact (A.group hA).inv_mem (hx (x.headBit b))
  exact hpred f hf a

/-- A Mealy automaton is abelian iff its generated group `G(A)` is abelian (`main.tex:314-315`). -/
def IsAbelian (A : MealyAutomaton S) (hA : A.IsInvertible) : Prop :=
  ∀ f ∈ A.group hA, ∀ g ∈ A.group hA, f * g = g * f

theorem isAbelian_iff (A : MealyAutomaton S) (hA : A.IsInvertible) :
    A.IsAbelian hA ↔ ∀ f ∈ A.group hA, ∀ g ∈ A.group hA, f * g = g * f :=
  Iff.rfl

/-- A Mealy automaton is trivial iff `G(A) = {I}` (`main.tex:314-315`). -/
def IsTrivial (A : MealyAutomaton S) (hA : A.IsInvertible) : Prop :=
  A.group hA = ⊥

theorem isTrivial_iff (A : MealyAutomaton S) (hA : A.IsInvertible) :
    A.IsTrivial hA ↔ A.group hA = ⊥ :=
  Iff.rfl

/-- Reachability by 0- and 1-residuations in `A`. -/
def Reachable (A : MealyAutomaton S) : S → S → Prop :=
  Relation.ReflTransGen (fun s t ↦ A.res 0 s = t ∨ A.res 1 s = t)

/-- The residuation closure `A_s` of a state `s` in `A` (`main.tex:412-414`). -/
def resClosure (A : MealyAutomaton S) (s : S) : Set S :=
  {t | A.Reachable s t}

theorem mem_resClosure_iff (A : MealyAutomaton S) (s t : S) :
    t ∈ A.resClosure s ↔ A.Reachable s t :=
  Iff.rfl

theorem reachable_refl (A : MealyAutomaton S) (s : S) : A.Reachable s s :=
  Relation.ReflTransGen.refl

theorem reachable_step (A : MealyAutomaton S) (a : Fin 2) (s : S) :
    A.Reachable s (A.res a s) := by
  refine Relation.ReflTransGen.single ?_
  rcases fin2_eq_zero_or_one a with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem reachable_trans (A : MealyAutomaton S) {s t u : S} (h1 : A.Reachable s t)
    (h2 : A.Reachable t u) : A.Reachable s u :=
  Relation.ReflTransGen.trans h1 h2

theorem reachable_induction (A : MealyAutomaton S) {s : S} {P : S → Prop}
    (hbase : P s) (hstep : ∀ t, P t → ∀ a : Fin 2, P (A.res a t)) {t : S}
    (ht : A.Reachable s t) : P t := by
  induction ht with
  | refl => exact hbase
  | tail _ h ih =>
    rcases h with rfl | rfl
    · exact hstep _ ih 0
    · exact hstep _ ih 1

theorem mem_resClosure_self (A : MealyAutomaton S) (s : S) : s ∈ A.resClosure s :=
  Relation.ReflTransGen.refl

theorem res_mem_resClosure (A : MealyAutomaton S) {s t : S} (ht : t ∈ A.resClosure s)
    (a : Fin 2) : A.res a t ∈ A.resClosure s := by
  refine Relation.ReflTransGen.tail ht ?_
  rcases fin2_eq_zero_or_one a with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- A Mealy automaton is strongly connected iff every state can reach every other state by
residuations (`main.tex:770-771`). -/
def IsStronglyConnected (A : MealyAutomaton S) : Prop :=
  ∀ s t : S, A.Reachable s t

theorem isStronglyConnected_iff (A : MealyAutomaton S) :
    A.IsStronglyConnected ↔ ∀ s t : S, A.Reachable s t :=
  Iff.rfl

/-- Subautomaton induced on any residuation-closed subset `U ⊆ S`. -/
def restrict (A : MealyAutomaton S) (U : Set S)
    (hU : ∀ s ∈ U, ∀ a : Fin 2, A.res a s ∈ U) : MealyAutomaton U where
  trans s a := (⟨A.res a s.1, hU s.1 s.2 a⟩, A.out a s.1)

theorem restrict_isInvertible (A : MealyAutomaton S) (hA : A.IsInvertible) (U : Set S)
    (hU : ∀ s ∈ U, ∀ a : Fin 2, A.res a s ∈ U) : (A.restrict U hU).IsInvertible :=
  fun s ↦ hA s.1

theorem restrict_eval (A : MealyAutomaton S) (hA : A.IsInvertible) (U : Set S)
    (hU : ∀ s ∈ U, ∀ a : Fin 2, A.res a s ∈ U) (s : U) :
    (A.restrict U hU).eval (A.restrict_isInvertible hA U hU) s = A.eval hA s.1 := by
  refine TreeAut.ext_coind
    (fun f g ↦ ∃ t : U, f = (A.restrict U hU).eval (A.restrict_isInvertible hA U hU) t ∧
      g = A.eval hA t.1) ?_ ⟨s, rfl, rfl⟩
  rintro _ _ ⟨t, rfl, rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · simp only [eval_isOdd, stateIsOdd, restrict, out]; rfl
  · exact ⟨⟨A.res 0 t.1, hU t.1 t.2 0⟩, by simp [eval_res, restrict, res], by simp [eval_res]⟩
  · exact ⟨⟨A.res 1 t.1, hU t.1 t.2 1⟩, by simp [eval_res, restrict, res], by simp [eval_res]⟩

/-- If an invertible Mealy automaton has no odd states, its generated group is trivial
(`main.tex:494`). -/
theorem group_eq_bot_of_all_even (A : MealyAutomaton S) (hA : A.IsInvertible)
    (heven : ∀ s : S, A.stateIsOdd s = false) : A.IsTrivial hA := by
  have heval : ∀ s : S, A.eval hA s = 1 := by
    intro s
    refine TreeAut.ext_coind (fun f g ↦ (∃ t : S, f = A.eval hA t) ∧ g = 1) ?_ ⟨⟨s, rfl⟩, rfl⟩
    rintro _ _ ⟨⟨t, rfl⟩, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · simp [eval_isOdd, heven t]
    · exact ⟨⟨A.res 0 t, by simp [eval_res]⟩, by simp⟩
    · exact ⟨⟨A.res 1 t, by simp [eval_res]⟩, by simp⟩
  rw [IsTrivial, group, Subgroup.closure_eq_bot_iff]
  rintro _ ⟨s, rfl⟩
  exact Set.mem_singleton_iff.mpr (heval s)

/-- Any nontrivial invertible Mealy automaton has at least one odd state (`main.tex:493-495`). -/
theorem exists_odd_of_nontrivial (A : MealyAutomaton S) (hA : A.IsInvertible)
    (hnt : ¬ A.IsTrivial hA) : ∃ s : S, A.stateIsOdd s = true := by
  by_contra h
  push Not at h
  apply hnt
  exact A.group_eq_bot_of_all_even hA (fun s ↦ Bool.eq_false_iff.mpr (h s))

/-! ### Self-similar subgroups and Sutner's characterization of abelian automata groups -/

/-- A subgroup `G ≤ TreeAut` is self-similar if it is closed under `∂_0` and `∂_1`. -/
def IsSelfSimilar (G : Subgroup TreeAut) : Prop :=
  ∀ f ∈ G, ∀ a : Fin 2, f.res a ∈ G

theorem IsSelfSimilar.res_mem {G : Subgroup TreeAut} (hss : IsSelfSimilar G) {f : TreeAut}
    (hf : f ∈ G) (a : Fin 2) : f.res a ∈ G :=
  hss f hf a

theorem group_isSelfSimilar (A : MealyAutomaton S) (hA : A.IsInvertible) :
    IsSelfSimilar (A.group hA) :=
  fun _ hf a ↦ A.res_mem_group hA hf a

/-- In an abelian self-similar subgroup containing an odd element, every even element has equal
0- and 1-residuals (`main.tex:331`). -/
theorem abelian_res_eq_of_even {G : Subgroup TreeAut} (hss : IsSelfSimilar G)
    (hab : ∀ f ∈ G, ∀ g ∈ G, f * g = g * f) {o : TreeAut} (ho : o ∈ G) (hodd : o.isOdd = true)
    {f : TreeAut} (hf : f ∈ G) (heven : f.isOdd = false) :
    f.res 1 = f.res 0 := by
  have hcomm := hab f hf o ho
  have h0 := congrArg (TreeAut.res 0) hcomm
  simp only [TreeAut.res_mul, TreeAut.headBit, hodd, heven, flipIf_true, flipIf_false,
    Fin.zero_add] at h0
  have hcomm' := hab (o.res 0) (hss o ho 0) (f.res 0) (hss f hf 0)
  rw [hcomm'] at h0
  exact mul_right_cancel h0

/-- In an abelian self-similar subgroup, `∂_1 f * (∂_0 f)⁻¹` is independent of the odd element `f`
(`main.tex:332`). -/
theorem abelian_res_diff_eq_of_odd {G : Subgroup TreeAut} (hss : IsSelfSimilar G)
    (hab : ∀ f ∈ G, ∀ g ∈ G, f * g = g * f) {f g : TreeAut} (hf : f ∈ G) (hg : g ∈ G)
    (hfodd : f.isOdd = true) (hgodd : g.isOdd = true) :
    f.res 1 * (f.res 0)⁻¹ = g.res 1 * (g.res 0)⁻¹ := by
  have hcomm := hab f hf g hg
  have h0 := congrArg (TreeAut.res 0) hcomm
  simp only [TreeAut.res_mul, TreeAut.headBit, hfodd, hgodd, flipIf_true, Fin.zero_add] at h0
  have hfg0 : f.res 0 ∈ G := hss f hf 0
  have hgg0 : g.res 0 ∈ G := hss g hg 0
  have h1 : f.res 1 * g.res 0 * (f.res 0)⁻¹ = g.res 1 * f.res 0 * (f.res 0)⁻¹ :=
    congrArg (· * (f.res 0)⁻¹) h0
  have hrhs : g.res 1 * f.res 0 * (f.res 0)⁻¹ = g.res 1 := by
    rw [mul_assoc, mul_inv_cancel, mul_one]
  rw [hrhs] at h1
  have hc1 : g.res 0 * (f.res 0)⁻¹ = (f.res 0)⁻¹ * g.res 0 :=
    hab (g.res 0) hgg0 (f.res 0)⁻¹ (G.inv_mem hfg0)
  rw [mul_assoc, hc1, ← mul_assoc] at h1
  have h2 := congrArg (· * (g.res 0)⁻¹) h1
  simpa only [mul_assoc, mul_inv_cancel, mul_one] using h2

/-- Sutner's characterization (`main.tex:330-333`): a self-similar subgroup `G ≤ TreeAut` with an
odd element is abelian iff every even element satisfies `∂_1 f = ∂_0 f` and `∂_1 f * (∂_0 f)⁻¹`
is constant on odd elements. -/
theorem isAbelian_iff_sutner_selfSimilar {G : Subgroup TreeAut} (hss : IsSelfSimilar G)
    (hodd_ex : ∃ o ∈ G, o.isOdd = true) :
    (∀ f ∈ G, ∀ g ∈ G, f * g = g * f) ↔
      (∀ f ∈ G, f.isOdd = false → f.res 1 = f.res 0) ∧
      (∃ γ ∈ G, ∀ f ∈ G, f.isOdd = true → f.res 1 * (f.res 0)⁻¹ = γ) := by
  constructor
  · intro hab
    obtain ⟨o, ho, hodd⟩ := hodd_ex
    refine ⟨fun f hf hev ↦ abelian_res_eq_of_even hss hab ho hodd hf hev,
      o.res 1 * (o.res 0)⁻¹, G.mul_mem (hss o ho 1) (G.inv_mem (hss o ho 0)),
      fun f hf hfodd ↦ abelian_res_diff_eq_of_odd hss hab hf ho hfodd hodd⟩
  · rintro ⟨heven, γ, hγG, hodd⟩
    have hlen : ∀ n : ℕ, ∀ f ∈ G, ∀ g ∈ G, ∀ w : List (Fin 2), w.length = n →
        (f * g) w = (g * f) w := by
      intro n
      induction n with
      | zero =>
        intro f _ g _ w hw
        rw [List.eq_nil_of_length_eq_zero hw, TreeAut.map_nil, TreeAut.map_nil]
      | succ n ih =>
        intro f hf g hg w hw
        cases w with
        | nil => simp at hw
        | cons a t =>
          have htlen : t.length = n := by simpa only [List.length_cons, Nat.succ.injEq] using hw
          rw [(f * g).apply_cons a t, (g * f).apply_cons a t]
          have hhd : (f * g).headBit a = (g * f).headBit a := by
            simp [TreeAut.headBit, Bool.xor_comm]
          rw [hhd, TreeAut.res_mul, TreeAut.res_mul]
          congr 1
          cases hfodd : f.isOdd <;> cases hgodd : g.isOdd
          · simp only [TreeAut.headBit, hfodd, hgodd, flipIf_false]
            exact ih (f.res a) (hss f hf a) (g.res a) (hss g hg a) t htlen
          · simp only [TreeAut.headBit, hfodd, hgodd, flipIf_true, flipIf_false]
            have hfa : f.res (a + 1) = f.res a := by
              rcases fin2_eq_zero_or_one a with rfl | rfl
              · exact heven f hf hfodd
              · exact (heven f hf hfodd).symm
            rw [hfa]
            exact ih (f.res a) (hss f hf a) (g.res a) (hss g hg a) t htlen
          · simp only [TreeAut.headBit, hfodd, hgodd, flipIf_true, flipIf_false]
            have hga : g.res (a + 1) = g.res a := by
              rcases fin2_eq_zero_or_one a with rfl | rfl
              · exact heven g hg hgodd
              · exact (heven g hg hgodd).symm
            rw [hga]
            exact ih (f.res a) (hss f hf a) (g.res a) (hss g hg a) t htlen
          · simp only [TreeAut.headBit, hfodd, hgodd, flipIf_true]
            have hf1 : f.res 1 = γ * f.res 0 := eq_mul_of_mul_inv_eq (hodd f hf hfodd)
            have hg1 : g.res 1 = γ * g.res 0 := eq_mul_of_mul_inv_eq (hodd g hg hgodd)
            have hf0G : f.res 0 ∈ G := hss f hf 0
            have hg0G : g.res 0 ∈ G := hss g hg 0
            rcases fin2_eq_zero_or_one a with rfl | rfl
            · simp only [Fin.zero_add, hf1, hg1]
              calc ((γ * f.res 0) * g.res 0) t
                  = (γ * (f.res 0 * g.res 0)) t := by rw [mul_assoc]
                _ = (γ * (g.res 0 * f.res 0)) t := by
                    rw [TreeAut.mul_apply, ih (f.res 0) hf0G (g.res 0) hg0G t htlen,
                      ← TreeAut.mul_apply]
                _ = ((γ * g.res 0) * f.res 0) t := by rw [mul_assoc]
            · have h11 : (1 : Fin 2) + 1 = 0 := by decide
              rw [h11, hf1, hg1]
              calc (f.res 0 * (γ * g.res 0)) t
                  = ((γ * g.res 0) * f.res 0) t :=
                    ih (f.res 0) hf0G (γ * g.res 0) (G.mul_mem hγG hg0G) t htlen
                _ = (γ * (g.res 0 * f.res 0)) t := by rw [mul_assoc]
                _ = (γ * (f.res 0 * g.res 0)) t := by
                    rw [TreeAut.mul_apply, ih (g.res 0) hg0G (f.res 0) hf0G t htlen,
                      ← TreeAut.mul_apply]
                _ = ((γ * f.res 0) * g.res 0) t := by rw [mul_assoc]
                _ = (g.res 0 * (γ * f.res 0)) t :=
                    ih (γ * f.res 0) (G.mul_mem hγG hf0G) (g.res 0) hg0G t htlen
    intro f hf g hg
    apply TreeAut.ext
    intro w
    exact hlen w.length f hf g hg w rfl

/-- Sutner's characterization specialized to an invertible Mealy automaton with an odd state
(`main.tex:330-333`). -/
theorem isAbelian_iff_sutner (A : MealyAutomaton S) (hA : A.IsInvertible)
    (hodd_ex : ∃ s : S, A.stateIsOdd s = true) :
    A.IsAbelian hA ↔
      (∀ f ∈ A.group hA, f.isOdd = false → f.res 1 = f.res 0) ∧
      (∃ γ ∈ A.group hA, ∀ f ∈ A.group hA, f.isOdd = true → f.res 1 * (f.res 0)⁻¹ = γ) := by
  obtain ⟨s, hs⟩ := hodd_ex
  exact isAbelian_iff_sutner_selfSimilar (A.group_isSelfSimilar hA)
    ⟨A.eval hA s, A.eval_mem_group hA s, by simpa only [eval_isOdd] using hs⟩

/-- An abelian self-similar subgroup with an odd element is boolean (every element has order
dividing 2) iff `γ = 1` (`main.tex:333-334`). -/
theorem isBoolean_iff_gamma_eq_one {G : Subgroup TreeAut} (hss : IsSelfSimilar G)
    (hab : ∀ f ∈ G, ∀ g ∈ G, f * g = g * f) {o : TreeAut} (ho : o ∈ G) (hodd : o.isOdd = true) :
    (∀ f ∈ G, f * f = 1) ↔ o.res 1 * (o.res 0)⁻¹ = 1 := by
  constructor
  · intro hbool
    have h0 := congrArg (TreeAut.res 0) (hbool o ho)
    simp only [TreeAut.res_mul, TreeAut.res_one, TreeAut.headBit, hodd, flipIf_true,
      Fin.zero_add] at h0
    have h1 : o.res 1 = (o.res 0)⁻¹ := eq_inv_of_mul_eq_one_left h0
    have h2 : o.res 0 * o.res 0 = 1 := hbool (o.res 0) (hss o ho 0)
    have h3 : (o.res 0)⁻¹ = o.res 0 := inv_eq_of_mul_eq_one_right h2
    rw [h1, h3, h2]
  · intro hγ
    have heq : ∀ f ∈ G, f.res 1 = f.res 0 := by
      intro f hf
      cases hfodd : f.isOdd
      · exact abelian_res_eq_of_even hss hab ho hodd hf hfodd
      · have hd := abelian_res_diff_eq_of_odd hss hab hf ho hfodd hodd
        rw [hγ] at hd
        exact eq_of_mul_inv_eq_one hd
    intro f hf
    refine TreeAut.ext_coind (fun x y ↦ (∃ g ∈ G, x = g * g) ∧ y = 1) ?_ ⟨⟨f, hf, rfl⟩, rfl⟩
    rintro _ _ ⟨⟨g, hg, rfl⟩, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · simp
    · refine ⟨⟨g.res 0, hss g hg 0, ?_⟩, by simp⟩
      rw [TreeAut.res_mul]
      cases hgodd : g.isOdd
      · simp [TreeAut.headBit, hgodd]
      · simp [TreeAut.headBit, hgodd, heq g hg]
    · refine ⟨⟨g.res 0, hss g hg 0, ?_⟩, by simp⟩
      rw [TreeAut.res_mul]
      cases hgodd : g.isOdd
      · simp [TreeAut.headBit, hgodd, heq g hg]
      · simp [TreeAut.headBit, hgodd, heq g hg]

/-- In a non-boolean abelian automata group, an element is odd iff its 0- and 1-residuals are
distinct (`main.tex:517-518`). -/
theorem isOdd_iff_res_ne {G : Subgroup TreeAut} (hss : IsSelfSimilar G)
    (hab : ∀ f ∈ G, ∀ g ∈ G, f * g = g * f) {o : TreeAut} (ho : o ∈ G) (hodd : o.isOdd = true)
    (hγne : o.res 1 * (o.res 0)⁻¹ ≠ 1) {f : TreeAut} (hf : f ∈ G) :
    f.isOdd = true ↔ f.res 0 ≠ f.res 1 := by
  constructor
  · intro hfodd hEq
    have hd := abelian_res_diff_eq_of_odd hss hab hf ho hfodd hodd
    rw [hEq, mul_inv_cancel] at hd
    exact hγne hd.symm
  · intro hne
    cases hfodd : f.isOdd
    · exact absurd (abelian_res_eq_of_even hss hab ho hodd hf hfodd).symm hne
    · rfl

/-- Residual 0 of a product in an abelian automata group (`main.tex:500-504`). -/
theorem abelian_res_mul_zero {G : Subgroup TreeAut} (hss : IsSelfSimilar G)
    (hab : ∀ f ∈ G, ∀ g ∈ G, f * g = g * f) {o : TreeAut} (ho : o ∈ G) (hodd : o.isOdd = true)
    {f g : TreeAut} (hf : f ∈ G) (hg : g ∈ G) :
    (f * g).res 0 =
      if f.isOdd && g.isOdd then f.res 0 * g.res 1 else f.res 0 * g.res 0 := by
  rw [hab f hf g hg, TreeAut.res_mul]
  cases hfodd : f.isOdd <;> cases hgodd : g.isOdd
  · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, TreeAut.headBit, hfodd,
      flipIf_false]
    exact hab (g.res 0) (hss g hg 0) (f.res 0) (hss f hf 0)
  · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, TreeAut.headBit, hfodd,
      flipIf_false]
    exact hab (g.res 0) (hss g hg 0) (f.res 0) (hss f hf 0)
  · simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, TreeAut.headBit, hfodd,
      flipIf_true, Fin.zero_add, abelian_res_eq_of_even hss hab ho hodd hg hgodd]
    exact hab (g.res 0) (hss g hg 0) (f.res 0) (hss f hf 0)
  · simp only [Bool.and_self, ↓reduceIte, TreeAut.headBit, hfodd, flipIf_true, Fin.zero_add]
    exact hab (g.res 1) (hss g hg 1) (f.res 0) (hss f hf 0)

/-- Residual 1 of a product in an abelian automata group (`main.tex:505-509`). -/
theorem abelian_res_mul_one {G : Subgroup TreeAut} (hss : IsSelfSimilar G)
    (hab : ∀ f ∈ G, ∀ g ∈ G, f * g = g * f) {o : TreeAut} (ho : o ∈ G) (hodd : o.isOdd = true)
    {f g : TreeAut} (hf : f ∈ G) (hg : g ∈ G) :
    (f * g).res 1 =
      if f.isOdd && g.isOdd then f.res 1 * g.res 0 else f.res 1 * g.res 1 := by
  rw [hab f hf g hg, TreeAut.res_mul]
  have h11 : (1 : Fin 2) + 1 = 0 := by decide
  cases hfodd : f.isOdd <;> cases hgodd : g.isOdd
  · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, TreeAut.headBit, hfodd,
      flipIf_false]
    exact hab (g.res 1) (hss g hg 1) (f.res 1) (hss f hf 1)
  · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, TreeAut.headBit, hfodd,
      flipIf_false]
    exact hab (g.res 1) (hss g hg 1) (f.res 1) (hss f hf 1)
  · simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, TreeAut.headBit, hfodd,
      flipIf_true, h11, ← abelian_res_eq_of_even hss hab ho hodd hg hgodd]
    exact hab (g.res 1) (hss g hg 1) (f.res 1) (hss f hf 1)
  · simp only [Bool.and_self, ↓reduceIte, TreeAut.headBit, hfodd, flipIf_true, h11]
    exact hab (g.res 0) (hss g hg 0) (f.res 1) (hss f hf 1)

/-- Residual 0 of an inverse in an abelian automata group (`main.tex:510-512`). -/
theorem abelian_res_inv_zero {G : Subgroup TreeAut} (hss : IsSelfSimilar G)
    (hab : ∀ f ∈ G, ∀ g ∈ G, f * g = g * f) {o : TreeAut} (ho : o ∈ G) (hodd : o.isOdd = true)
    {f : TreeAut} (hf : f ∈ G) :
    f⁻¹.res 0 = (f.res 1)⁻¹ := by
  rw [TreeAut.res_inv]
  cases hfodd : f.isOdd
  · simp [TreeAut.headBit, hfodd, abelian_res_eq_of_even hss hab ho hodd hf hfodd]
  · simp [TreeAut.headBit, hfodd]

/-- Residual 1 of an inverse in an abelian automata group (`main.tex:513-515`). -/
theorem abelian_res_inv_one {G : Subgroup TreeAut} (hss : IsSelfSimilar G)
    (hab : ∀ f ∈ G, ∀ g ∈ G, f * g = g * f) {o : TreeAut} (ho : o ∈ G) (hodd : o.isOdd = true)
    {f : TreeAut} (hf : f ∈ G) :
    f⁻¹.res 1 = (f.res 0)⁻¹ := by
  rw [TreeAut.res_inv]
  have h11 : (1 : Fin 2) + 1 = 0 := by decide
  cases hfodd : f.isOdd
  · simp [TreeAut.headBit, hfodd, abelian_res_eq_of_even hss hab ho hodd hf hfodd]
  · simp [TreeAut.headBit, hfodd, h11]

end MealyAutomaton

/-- A homomorphism of binary Mealy automata preserving residuals and output letters. -/
@[ext]
structure MealyHom {S T : Type*} (A : MealyAutomaton S) (B : MealyAutomaton T) where
  /-- The underlying map on state sets. -/
  toFun : S → T
  /-- Residuals are preserved. -/
  map_res : ∀ a s, toFun (A.res a s) = B.res a (toFun s)
  /-- Output bits are preserved. -/
  map_out : ∀ a s, A.out a s = B.out a (toFun s)

namespace MealyHom

variable {S T : Type*} {A : MealyAutomaton S} {B : MealyAutomaton T}

instance instFunLike : FunLike (MealyHom A B) S T where
  coe φ := φ.toFun
  coe_injective _ _ h := MealyHom.ext h

@[simp] theorem coe_mk (f : S → T) (hr ho) :
    ⇑(MealyHom.mk (A := A) (B := B) f hr ho) = f := by rfl

theorem map_res_apply (φ : MealyHom A B) (a : Fin 2) (s : S) :
    φ (A.res a s) = B.res a (φ s) :=
  φ.map_res a s

theorem map_out_apply (φ : MealyHom A B) (a : Fin 2) (s : S) :
    A.out a s = B.out a (φ s) :=
  φ.map_out a s

theorem evalWord_eq (φ : MealyHom A B) (s : S) (w : List (Fin 2)) :
    B.evalWord (φ s) w = A.evalWord s w := by
  induction w generalizing s with
  | nil => rfl
  | cons a t ih =>
    rw [MealyAutomaton.evalWord_cons, MealyAutomaton.evalWord_cons, ← φ.map_out_apply a s,
      ← φ.map_res_apply a s, ih (A.res a s)]

/-- Any homomorphism of invertible Mealy automata preserves the induced tree automorphisms
(`main.tex:674-676`). -/
theorem eval_eq (φ : MealyHom A B) (hA : A.IsInvertible) (hB : B.IsInvertible) (s : S) :
    B.eval hB (φ s) = A.eval hA s := by
  apply TreeAut.ext
  intro w
  exact φ.evalWord_eq s w

theorem reachable_map (φ : MealyHom A B) {s t : S} (h : A.Reachable s t) :
    B.Reachable (φ s) (φ t) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    refine Relation.ReflTransGen.tail ih ?_
    rcases hstep with h0 | h1
    · left; rw [← φ.map_res_apply, h0]
    · right; rw [← φ.map_res_apply, h1]

end MealyHom

end Papers.arxiv_1903_06997
