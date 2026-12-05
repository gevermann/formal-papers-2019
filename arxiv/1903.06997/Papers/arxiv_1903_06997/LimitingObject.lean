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

public import Mathlib.Algebra.Colimit.Module
public import Mathlib.RingTheory.Localization.Defs
public import Papers.arxiv_1903_06997.PrincipalAutomaton

import Mathlib.GroupTheory.MonoidLocalization.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Limiting Object `G̃` and Backward Path Polynomials

This module formalizes Section 3.2 (*Limiting Object*, `main.tex:848-880`) and Section 4
(*Conclusion*: the Strongly Connected Component Conjecture and backward path polynomials,
`main.tex:905-939`) of Chris Grossack, *Extensions of Abelian Automata Groups*
(`arXiv:1903.06997`).

## Main definitions

* `Papers.arxiv_1903_06997.LimitingGroup`: the colimit `G̃ = lim_{p} p⁻¹ · G`, realized
  canonically as `Localization (oddSubmonoid A)` (`main.tex:858-873`).
* `Papers.arxiv_1903_06997.toLimiting` and `Papers.arxiv_1903_06997.limitingAutomaton`: the
  canonical embeddings `p⁻¹ · G ↪ G̃` and the unique compatible Mealy automaton structure on `G̃`
  (`main.tex:861-878`).
* `Papers.arxiv_1903_06997.OddDivIndex` and
  `Papers.arxiv_1903_06997.directLimitEquivLimiting`: explicit `AddEquiv` identifying
  `AddCommGroup.DirectLimit` over the divisibility preorder on odd denominators with
  `LimitingGroup A` (`main.tex:858-861`).
* `Papers.arxiv_1903_06997.PathStep` and `Papers.arxiv_1903_06997.pathPoly`: backward path
  polynomials `P_w ∈ ℤ[X]` (`main.tex:916-921`).
* `Papers.arxiv_1903_06997.StronglyConnectedComponentConjecture`: the open Strongly Connected
  Component Conjecture for principal automata (`main.tex:635-638`, `main.tex:907-910`).

## Main results

* `Papers.arxiv_1903_06997.limitingRes_unique`: uniqueness of the compatible residuation
  structure on `G̃` (`main.tex:861-862`).
* `Papers.arxiv_1903_06997.limitingEval_injective` and
  `Papers.arxiv_1903_06997.limiting_unique_position`: every state and automaton has a unique
  position in `G̃` (`main.tex:852-854`).
* `Papers.arxiv_1903_06997.limiting_universal_property`: universal colimit property of `G̃`
  in `AddCommGroup` (`main.tex:858-861`).
* `Papers.arxiv_1903_06997.pathPoly_reaches_e1` and
  `Papers.arxiv_1903_06997.neg_delta_reaches_delta_of_pathPoly_eq_neg_one`: every backward
  path polynomial is everywhere well-defined and realizes a path to `δ` (`main.tex:913-935`).
* `Papers.arxiv_1903_06997.sausage_not_neg_e1_reachable` and
  `Papers.arxiv_1903_06997.plus_half_pathPoly_eq_neg_one`: exact contrast between
  `χ(x) = x^m - 1/2` (two nonzero SCCs, `main.tex:637`) and `χ(x) = x^m + 1/2` (single nonzero
  SCC via `P_{0…01}(x) = x^m + 1 ≡ -1 mod (x^m + 2)`).
-/

public section

namespace Papers.arxiv_1903_06997

open Polynomial

variable {m : ℕ} [NeZero m]

/-! ### The limiting group `G̃ = Localization (oddSubmonoid A)` -/

/-- The limiting abelian group `G̃ = lim_p p⁻¹ · G` (`main.tex:858-873`), canonically realized as
the localization of `ℤ[x] / (χ*)` at the submonoid of odd-constant-term classes. -/
abbrev LimitingGroup (A : HalfIntCompanion m) : Type :=
  Localization (oddSubmonoid A)

private theorem loc_r_eq {A : HalfIntCompanion m} {a c : A.QuotRing} {b d : oddSubmonoid A}
    (hr : Localization.r (oddSubmonoid A) (a, b) (c, d)) :
    (d : A.QuotRing) * a = (b : A.QuotRing) * c := by
  have hmk : Localization.mk a b = Localization.mk c d := Localization.mk_eq_mk_iff.mpr hr
  have hr' : ∃ u : oddSubmonoid A, (u : A.QuotRing) * ((d : A.QuotRing) * a) =
      (u : A.QuotRing) * ((b : A.QuotRing) * c) := by
    obtain ⟨u, hu⟩ := Localization.r_iff_exists.mp hr
    exact ⟨u, by linear_combination hu⟩
  obtain ⟨u, hu⟩ := hr'
  exact mul_left_cancel₀ (oddSubmonoid_ne_zero A u.2) hu

/-- Canonical inclusion `p⁻¹ · G →+ G̃` sending `v ↦ [v / p]` (`main.tex:867-873`). -/
noncomputable def toLimiting (A : HalfIntCompanion m) (p : oddSubmonoid A) :
    (Fin m → ℤ) →+ LimitingGroup A where
  toFun v := Localization.mk (A.vecEquivQuot v) p
  map_zero' := by
    rw [map_zero]
    exact Localization.mk_zero p
  map_add' v w := by
    rw [map_add, ← Localization.add_mk_self]

theorem toLimiting_apply (A : HalfIntCompanion m) (p : oddSubmonoid A) (v : Fin m → ℤ) :
    toLimiting A p v = Localization.mk (A.vecEquivQuot v) p := by
  rfl

/-- Fraction-equivalence law `[v / p] = [(q · v) / (p q)]` (`main.tex:870-871`). -/
theorem toLimiting_qmul (A : HalfIntCompanion m) {p q : oddSubmonoid A} {r : A.QuotRing}
    (hrp : r * p.1 = q.1) (v : Fin m → ℤ) :
    toLimiting A q (A.qmul r v) = toLimiting A p v := by
  rw [toLimiting_apply, toLimiting_apply, A.vecEquivQuot_qmul, Localization.mk_eq_mk_iff,
    Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [Submonoid.coe_one, one_mul]
  rw [← hrp]
  ring

/-- Explicit addition formula `[v / p] + [w / q] = [(q · v + p · w) / (p q)]`
(`main.tex:872-873`). -/
theorem toLimiting_add_eq (A : HalfIntCompanion m) (p q : oddSubmonoid A) (v w : Fin m → ℤ) :
    toLimiting A p v + toLimiting A q w =
      toLimiting A (p * q) (A.qmul q.1 v + A.qmul p.1 w) := by
  rw [toLimiting_apply, toLimiting_apply, toLimiting_apply, Localization.add_mk, map_add,
    A.vecEquivQuot_qmul, A.vecEquivQuot_qmul]
  congr 1
  ring

theorem toLimiting_injective (A : HalfIntCompanion m) (p : oddSubmonoid A) :
    Function.Injective (toLimiting A p) := by
  intro v w hvw
  rw [toLimiting_apply, toLimiting_apply, Localization.mk_eq_mk_iff] at hvw
  have hmul := loc_r_eq hvw
  exact A.vecEquivQuot.injective (mul_left_cancel₀ (oddSubmonoid_ne_zero A p.2) hmul)

/-! ### Unique compatible residuation and Mealy automaton structure on `G̃` -/

/-- Well-defined residuation `∂_a [v / p] = [∂_a v / p]` on `G̃` (`main.tex:874-878`). -/
noncomputable def limitingRes (A : HalfIntCompanion m) (a : Fin 2) :
    LimitingGroup A → LimitingGroup A :=
  fun z ↦ Localization.liftOn z
    (fun x p ↦ toLimiting A p ((fracExtQ A p.1).res a (A.vecEquivQuot.symm x)))
    (by
      intro x y p q hr
      have hmul : q.1 * x = p.1 * y := loc_r_eq hr
      have hv_eq : A.qmul q.1 (A.vecEquivQuot.symm x) = A.qmul p.1 (A.vecEquivQuot.symm y) := by
        apply A.vecEquivQuot.injective
        rw [A.vecEquivQuot_qmul, A.vecEquivQuot_qmul, LinearEquiv.apply_symm_apply,
          LinearEquiv.apply_symm_apply, hmul]
      have h1 : toLimiting A (p * q)
          ((fracExtQ A (p * q).1).res a (A.qmul q.1 (A.vecEquivQuot.symm x))) =
          toLimiting A p ((fracExtQ A p.1).res a (A.vecEquivQuot.symm x)) := by
        have hhom := (phiMealyHom A p.2 (p * q).2 (mul_comm q.1 p.1)).map_res a
          (A.vecEquivQuot.symm x)
        change phiMealyHom A p.2 (p * q).2 (mul_comm q.1 p.1)
            ((fracExtQ A p.1).res a (A.vecEquivQuot.symm x)) =
          (fracExtQ A (p * q).1).res a (phiMealyHom A p.2 (p * q).2 (mul_comm q.1 p.1)
            (A.vecEquivQuot.symm x)) at hhom
        rw [phiMealyHom_apply, phiMealyHom_apply] at hhom
        rw [← hhom, toLimiting_qmul A (p := p) (q := p * q) (r := q.1) (mul_comm q.1 p.1)]
      have h2 : toLimiting A (p * q)
          ((fracExtQ A (p * q).1).res a (A.qmul p.1 (A.vecEquivQuot.symm y))) =
          toLimiting A q ((fracExtQ A q.1).res a (A.vecEquivQuot.symm y)) := by
        have hhom := (phiMealyHom A q.2 (p * q).2 rfl).map_res a (A.vecEquivQuot.symm y)
        change phiMealyHom A q.2 (p * q).2 rfl ((fracExtQ A q.1).res a (A.vecEquivQuot.symm y)) =
          (fracExtQ A (p * q).1).res a (phiMealyHom A q.2 (p * q).2 rfl
            (A.vecEquivQuot.symm y)) at hhom
        rw [phiMealyHom_apply, phiMealyHom_apply] at hhom
        rw [← hhom, toLimiting_qmul A (p := q) (q := p * q) (r := p.1) rfl]
      rw [← h1, hv_eq, h2])

/-- Well-defined output bit function on `G̃`. -/
noncomputable def limitingOut (A : HalfIntCompanion m) (a : Fin 2) :
    LimitingGroup A → Fin 2 :=
  fun z ↦ Localization.liftOn z
    (fun x p ↦ (fracExtQ A p.1).out a (A.vecEquivQuot.symm x))
    (by
      intro x y p q hr
      have hmul : q.1 * x = p.1 * y := loc_r_eq hr
      have hv_eq : A.qmul q.1 (A.vecEquivQuot.symm x) = A.qmul p.1 (A.vecEquivQuot.symm y) := by
        apply A.vecEquivQuot.injective
        rw [A.vecEquivQuot_qmul, A.vecEquivQuot_qmul, LinearEquiv.apply_symm_apply,
          LinearEquiv.apply_symm_apply, hmul]
      have h1 := (phiMealyHom A p.2 (p * q).2 (mul_comm q.1 p.1)).map_out a
        (A.vecEquivQuot.symm x)
      have h2 := (phiMealyHom A q.2 (p * q).2 rfl).map_out a (A.vecEquivQuot.symm y)
      change (fracExtQ A p.1).out a (A.vecEquivQuot.symm x) =
        (fracExtQ A (p * q).1).out a (phiMealyHom A p.2 (p * q).2 (mul_comm q.1 p.1)
          (A.vecEquivQuot.symm x)) at h1
      change (fracExtQ A q.1).out a (A.vecEquivQuot.symm y) =
        (fracExtQ A (p * q).1).out a (phiMealyHom A q.2 (p * q).2 rfl
          (A.vecEquivQuot.symm y)) at h2
      rw [phiMealyHom_apply] at h1 h2
      rw [h1, hv_eq, ← h2])

@[simp] theorem limitingRes_toLimiting (A : HalfIntCompanion m) (a : Fin 2)
    (p : oddSubmonoid A) (v : Fin m → ℤ) :
    limitingRes A a (toLimiting A p v) = toLimiting A p ((fracExtQ A p.1).res a v) := by
  unfold limitingRes
  rw [toLimiting_apply, Localization.liftOn_mk, LinearEquiv.symm_apply_apply]

@[simp] theorem limitingOut_toLimiting (A : HalfIntCompanion m) (a : Fin 2)
    (p : oddSubmonoid A) (v : Fin m → ℤ) :
    limitingOut A a (toLimiting A p v) = (fracExtQ A p.1).out a v := by
  unfold limitingOut
  rw [toLimiting_apply, Localization.liftOn_mk, LinearEquiv.symm_apply_apply]

/-- Uniqueness of the residuation structure on `G̃` compatible with all `p⁻¹ · G`
(`main.tex:861-862`). -/
theorem limitingRes_unique (A : HalfIntCompanion m)
    (res' : Fin 2 → LimitingGroup A → LimitingGroup A)
    (hcompat : ∀ a p v, res' a (toLimiting A p v) = toLimiting A p ((fracExtQ A p.1).res a v)) :
    res' = limitingRes A := by
  funext a z
  refine Localization.induction_on z fun ⟨x, p⟩ ↦ ?_
  have hx : Localization.mk x p = toLimiting A p (A.vecEquivQuot.symm x) := by
    rw [toLimiting_apply, LinearEquiv.apply_symm_apply]
  rw [hx, hcompat, limitingRes_toLimiting]

/-- The limiting Mealy automaton on `G̃` (`main.tex:861-878`). -/
noncomputable def limitingAutomaton (A : HalfIntCompanion m) :
    MealyAutomaton (LimitingGroup A) where
  trans z a := (limitingRes A a z, limitingOut A a z)

theorem limitingAutomaton_res (A : HalfIntCompanion m) (a : Fin 2) (z : LimitingGroup A) :
    (limitingAutomaton A).res a z = limitingRes A a z := by
  rw [MealyAutomaton.res_eq]
  rfl

theorem limitingAutomaton_out (A : HalfIntCompanion m) (a : Fin 2) (z : LimitingGroup A) :
    (limitingAutomaton A).out a z = limitingOut A a z := by
  rw [MealyAutomaton.out_eq]
  rfl

theorem limitingAutomaton_isInvertible (A : HalfIntCompanion m) :
    (limitingAutomaton A).IsInvertible := by
  rw [MealyAutomaton.isInvertible_iff]
  intro z
  refine Localization.induction_on z fun ⟨x, p⟩ ↦ ?_
  have hx : Localization.mk x p = toLimiting A p (A.vecEquivQuot.symm x) := by
    rw [toLimiting_apply, LinearEquiv.apply_symm_apply]
  have hfun : (fun a : Fin 2 ↦ (limitingAutomaton A).out a (Localization.mk x p)) =
      (fun a : Fin 2 ↦ (fracExtQ A p.1).out a (A.vecEquivQuot.symm x)) := by
    funext a
    rw [limitingAutomaton_out, hx, limitingOut_toLimiting]
  rw [hfun]
  exact ((MealyAutomaton.isInvertible_iff _).mp (fracExtQ_isInvertible A p.1))
    (A.vecEquivQuot.symm x)

/-- Canonical Mealy automaton embedding `p⁻¹ · G ↪ G̃`. -/
noncomputable def toLimitingMealyHom (A : HalfIntCompanion m) (p : oddSubmonoid A) :
    MealyHom (fracExtQ A p.1) (limitingAutomaton A) where
  toFun := toLimiting A p
  map_res a v := by
    rw [limitingAutomaton_res, limitingRes_toLimiting]
  map_out a v := by
    rw [limitingAutomaton_out, limitingOut_toLimiting]

/-- The tree automorphism computed by a state `z ∈ G̃`. -/
noncomputable def limitingEval (A : HalfIntCompanion m) (z : LimitingGroup A) : TreeAut :=
  (limitingAutomaton A).eval (limitingAutomaton_isInvertible A) z

theorem limitingEval_toLimiting (A : HalfIntCompanion m) (p : oddSubmonoid A) (v : Fin m → ℤ) :
    limitingEval A (toLimiting A p v) = completeEval A (A.vecEquivQuot.symm p.1) v := by
  unfold limitingEval
  rw [← fracExtQ_eval_eq A p.1 v]
  exact (toLimitingMealyHom A p).eval_eq (fracExtQ_isInvertible A p.1)
    (limitingAutomaton_isInvertible A) v

theorem limitingEval_zero (A : HalfIntCompanion m) : limitingEval A 0 = 1 := by
  have h0 : (0 : LimitingGroup A) = toLimiting A 1 0 := (map_zero (toLimiting A 1)).symm
  rw [h0, limitingEval_toLimiting, completeEval_zero]

theorem limitingEval_add (A : HalfIntCompanion m) (z₁ z₂ : LimitingGroup A) :
    limitingEval A (z₁ + z₂) = limitingEval A z₁ * limitingEval A z₂ := by
  refine Localization.induction_on₂ z₁ z₂ fun ⟨x, p⟩ ⟨y, q⟩ ↦ ?_
  have hx : Localization.mk x p = toLimiting A p (A.vecEquivQuot.symm x) := by
    rw [toLimiting_apply, LinearEquiv.apply_symm_apply]
  have hy : Localization.mk y q = toLimiting A q (A.vecEquivQuot.symm y) := by
    rw [toLimiting_apply, LinearEquiv.apply_symm_apply]
  rw [hx, hy, toLimiting_add_eq, limitingEval_toLimiting, limitingEval_toLimiting,
    limitingEval_toLimiting, completeEval_add A (odd_vec_of_mem_oddSubmonoid A (p * q).2),
    completeEval_qmul A p.2 (p * q).2 (mul_comm q.1 p.1),
    completeEval_qmul A q.2 (p * q).2 rfl]

theorem limitingEval_neg (A : HalfIntCompanion m) (z : LimitingGroup A) :
    limitingEval A (-z) = (limitingEval A z)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← limitingEval_add, neg_add_cancel, limitingEval_zero]

/-- `limitingEval A : G̃ → Aut(T_2)` is injective: every tree automorphism in `G̃` occupies a
unique position (`main.tex:852-854`). -/
theorem limitingEval_injective (A : HalfIntCompanion m) :
    Function.Injective (limitingEval A) := by
  intro z₁ z₂ h
  refine Localization.induction_on₂ z₁ z₂ (fun ⟨x, p⟩ ⟨y, q⟩ h ↦ ?_) h
  have hx : Localization.mk x p = toLimiting A p (A.vecEquivQuot.symm x) := by
    rw [toLimiting_apply, LinearEquiv.apply_symm_apply]
  have hy : Localization.mk y q = toLimiting A q (A.vecEquivQuot.symm y) := by
    rw [toLimiting_apply, LinearEquiv.apply_symm_apply]
  rw [hx, hy] at h ⊢
  rw [limitingEval_toLimiting, limitingEval_toLimiting,
    ← completeEval_qmul A p.2 (p * q).2 (mul_comm q.1 p.1),
    ← completeEval_qmul A q.2 (p * q).2 rfl] at h
  have hv := completeEval_injective A (odd_vec_of_mem_oddSubmonoid A (p * q).2) h
  rw [← toLimiting_qmul A (p := p) (q := p * q) (r := q.1) (mul_comm q.1 p.1),
    ← toLimiting_qmul A (p := q) (q := p * q) (r := p.1) rfl, hv]

/-- Unique positioning of automata in `G̃` (`main.tex:852-854`): any two Mealy homomorphisms from
an invertible automaton `M` into `G̃` are identical. -/
theorem limiting_unique_position {S : Type*} (M : MealyAutomaton S) (hM : M.IsInvertible)
    (A : HalfIntCompanion m) (φ₁ φ₂ : MealyHom M (limitingAutomaton A)) :
    φ₁ = φ₂ := by
  ext s
  apply limitingEval_injective A
  change (limitingAutomaton A).eval (limitingAutomaton_isInvertible A) (φ₁ s) =
    (limitingAutomaton A).eval (limitingAutomaton_isInvertible A) (φ₂ s)
  rw [φ₁.eval_eq hM (limitingAutomaton_isInvertible A) s,
    φ₂.eval_eq hM (limitingAutomaton_isInvertible A) s]

/-! ### Universal colimit property and `AddCommGroup.DirectLimit` equivalence -/

/-- Universal colimit property of `G̃ = lim_p p⁻¹ · G` in `AddCommGroup` (`main.tex:858-861`). -/
theorem limiting_universal_property (A : HalfIntCompanion m) {B : Type*} [AddCommGroup B]
    (f : (p : oddSubmonoid A) → (Fin m → ℤ) →+ B)
    (hcompat : ∀ (p q : oddSubmonoid A) (r : A.QuotRing) (_ : r * p.1 = q.1) (v : Fin m → ℤ),
      f q (A.qmul r v) = f p v) :
    ∃! F : LimitingGroup A →+ B, ∀ (p : oddSubmonoid A) (v : Fin m → ℤ),
      F (toLimiting A p v) = f p v := by
  let toFun : LimitingGroup A → B := fun z ↦
    Localization.liftOn z (fun x p ↦ f p (A.vecEquivQuot.symm x)) (by
      intro x y p q hr
      have hmul : q.1 * x = p.1 * y := loc_r_eq hr
      have hv_eq : A.qmul q.1 (A.vecEquivQuot.symm x) = A.qmul p.1 (A.vecEquivQuot.symm y) := by
        apply A.vecEquivQuot.injective
        rw [A.vecEquivQuot_qmul, A.vecEquivQuot_qmul, LinearEquiv.apply_symm_apply,
          LinearEquiv.apply_symm_apply, hmul]
      rw [← hcompat p (p * q) q.1 (mul_comm q.1 p.1), hv_eq, hcompat q (p * q) p.1 rfl])
  have htoFun_mk : ∀ (p : oddSubmonoid A) (v : Fin m → ℤ),
      toFun (toLimiting A p v) = f p v := fun p v ↦ by
    change Localization.liftOn (Localization.mk (A.vecEquivQuot v) p) _ _ = f p v
    rw [Localization.liftOn_mk, LinearEquiv.symm_apply_apply]
  let F : LimitingGroup A →+ B :=
    { toFun := toFun
      map_zero' := by
        have h0 : (0 : LimitingGroup A) = toLimiting A 1 0 := (map_zero (toLimiting A 1)).symm
        rw [h0, htoFun_mk, map_zero]
      map_add' := fun z₁ z₂ ↦ by
        refine Localization.induction_on₂ z₁ z₂ fun ⟨x, p⟩ ⟨y, q⟩ ↦ ?_
        have hx : Localization.mk x p = toLimiting A p (A.vecEquivQuot.symm x) := by
          rw [toLimiting_apply, LinearEquiv.apply_symm_apply]
        have hy : Localization.mk y q = toLimiting A q (A.vecEquivQuot.symm y) := by
          rw [toLimiting_apply, LinearEquiv.apply_symm_apply]
        rw [hx, hy, toLimiting_add_eq, htoFun_mk, htoFun_mk, htoFun_mk, map_add,
          hcompat p (p * q) q.1 (mul_comm q.1 p.1), hcompat q (p * q) p.1 rfl] }
  refine ⟨F, fun p v ↦ htoFun_mk p v, fun G hG ↦ ?_⟩
  ext z
  refine Localization.induction_on z fun ⟨x, p⟩ ↦ ?_
  have hx : Localization.mk x p = toLimiting A p (A.vecEquivQuot.symm x) := by
    rw [toLimiting_apply, LinearEquiv.apply_symm_apply]
  rw [hx, hG p (A.vecEquivQuot.symm x)]
  exact (htoFun_mk p (A.vecEquivQuot.symm x)).symm

/-- Divisibility-preordered index type of odd-constant-term denominators in `ℤ[x] / (χ*)`
(`main.tex:859-860`). -/
@[ext]
structure OddDivIndex (A : HalfIntCompanion m) where
  /-- Underlying denominator in `oddSubmonoid A`. -/
  val : oddSubmonoid A

instance (A : HalfIntCompanion m) : Preorder (OddDivIndex A) where
  le p q := ∃ r : A.QuotRing, r * p.val.1 = q.val.1
  le_refl p := ⟨1, one_mul _⟩
  le_trans p q s hpq hqs := by
    obtain ⟨r₁, hr₁⟩ := hpq
    obtain ⟨r₂, hr₂⟩ := hqs
    exact ⟨r₂ * r₁, by rw [mul_assoc, hr₁, hr₂]⟩

instance (A : HalfIntCompanion m) : Nonempty (OddDivIndex A) :=
  ⟨⟨1⟩⟩

instance (A : HalfIntCompanion m) : IsDirectedOrder (OddDivIndex A) where
  directed p q := ⟨⟨p.val * q.val⟩, ⟨q.val.1, mul_comm _ _⟩, ⟨p.val.1, rfl⟩⟩

/-- Transition homomorphisms `p⁻¹ · G →+ q⁻¹ · G` in the directed system for `G̃`. -/
noncomputable def oddDivTransition (A : HalfIntCompanion m) (p q : OddDivIndex A) (h : p ≤ q) :
    (Fin m → ℤ) →+ (Fin m → ℤ) :=
  phiHom A h.choose

/-- Explicit `AddEquiv` identifying Mathlib's `AddCommGroup.DirectLimit` over the divisibility
preorder on odd denominators with `LimitingGroup A` (`main.tex:858-873`). -/
noncomputable def directLimitEquivLimiting (A : HalfIntCompanion m)
    [DecidableEq (OddDivIndex A)] :
    AddCommGroup.DirectLimit (fun _ : OddDivIndex A ↦ (Fin m → ℤ)) (oddDivTransition A) ≃+
      LimitingGroup A := by
  let G := fun _ : OddDivIndex A ↦ (Fin m → ℤ)
  let f := oddDivTransition A
  let fwd : AddCommGroup.DirectLimit G f →+ LimitingGroup A :=
    AddCommGroup.DirectLimit.lift G f (LimitingGroup A) (fun p ↦ toLimiting A p.val)
      (fun p q h v ↦ by
        change toLimiting A q.val (phiHom A h.choose v) = toLimiting A p.val v
        rw [phiHom_apply]
        exact toLimiting_qmul A h.choose_spec v)
  have hbwd := limiting_universal_property A (B := AddCommGroup.DirectLimit G f)
    (fun p ↦ AddCommGroup.DirectLimit.of G f ⟨p⟩)
    (fun p q r hrp v ↦ by
      have hle : (⟨p⟩ : OddDivIndex A) ≤ ⟨q⟩ := ⟨r, hrp⟩
      have hr_eq : hle.choose = r := by
        have h1 : hle.choose * p.1 = r * p.1 := hle.choose_spec.trans hrp.symm
        exact mul_right_cancel₀ (oddSubmonoid_ne_zero A p.2) h1
      have htrans : f ⟨p⟩ ⟨q⟩ hle v = A.qmul r v := by
        change phiHom A hle.choose v = A.qmul r v
        rw [phiHom_apply, hr_eq]
      rw [← htrans]
      exact AddCommGroup.DirectLimit.of_f (G := G) (f := f) hle v)
  let bwd : LimitingGroup A →+ AddCommGroup.DirectLimit G f := hbwd.choose
  have hbwd_spec : ∀ p v, bwd (toLimiting A p v) = AddCommGroup.DirectLimit.of G f ⟨p⟩ v :=
    hbwd.choose_spec.1
  have hleft : bwd.comp fwd = AddMonoidHom.id _ := by
    apply AddCommGroup.DirectLimit.hom_ext
    intro p
    refine AddMonoidHom.ext fun v ↦ ?_
    simp only [AddMonoidHom.comp_apply, AddMonoidHom.id_apply]
    rw [AddCommGroup.DirectLimit.lift_of]
    exact hbwd_spec p.val v
  have hright : fwd.comp bwd = AddMonoidHom.id _ := by
    refine AddMonoidHom.ext fun z ↦ ?_
    refine Localization.induction_on z fun ⟨x, p⟩ ↦ ?_
    have hx : Localization.mk x p = toLimiting A p (A.vecEquivQuot.symm x) := by
      rw [toLimiting_apply, LinearEquiv.apply_symm_apply]
    simp only [AddMonoidHom.comp_apply, AddMonoidHom.id_apply, hx, hbwd_spec]
    exact AddCommGroup.DirectLimit.lift_of (G := G) (f := f) (P := LimitingGroup A)
      (g := fun q ↦ toLimiting A q.val) _ ⟨p⟩ (A.vecEquivQuot.symm x)
  exact
    { toFun := fwd
      invFun := bwd
      left_inv := fun z ↦ DFunLike.congr_fun hleft z
      right_inv := fun z ↦ DFunLike.congr_fun hright z
      map_add' := fwd.map_add }

/-! ### Section 4: Backward Path Polynomials and the SCC Conjecture -/

/-- Alphabet `{0, 1, 1̄}` for backward path polynomials (`main.tex:916-921`). -/
inductive PathStep : Type
  | zero
  | plusOne
  | negOne
  deriving DecidableEq, Repr

/-- Single backward transition step on polynomials (`main.tex:918-920`). -/
noncomputable def pathPolyStep (p : ℤ[X]) : PathStep → ℤ[X]
  | .zero => X * p
  | .plusOne => X * p + 1
  | .negOne => X * p - 1

/-- Backward path polynomial `P_w(x) ∈ ℤ[X]` (`main.tex:916-921`):
`P_ε = 1`, `P_{w0} = x P_w`, `P_{w1} = x P_w + 1`, `P_{w1̄} = x P_w - 1`. -/
noncomputable def pathPoly (w : List PathStep) : ℤ[X] :=
  w.foldl pathPolyStep 1

@[simp] theorem pathPoly_nil : pathPoly [] = 1 := by
  rfl

theorem pathPoly_concat_zero (w : List PathStep) :
    pathPoly (w ++ [.zero]) = X * pathPoly w := by
  simp [pathPoly, pathPolyStep]

theorem pathPoly_concat_plusOne (w : List PathStep) :
    pathPoly (w ++ [.plusOne]) = X * pathPoly w + 1 := by
  simp [pathPoly, pathPolyStep]

theorem pathPoly_concat_negOne (w : List PathStep) :
    pathPoly (w ++ [.negOne]) = X * pathPoly w - 1 := by
  simp [pathPoly, pathPolyStep]

/-- Every backward path polynomial `P_w` is everywhere well-defined and produces a directed path
in `C(A, e₁)` from `P_w · e₁` to `e₁` (`main.tex:913-932`). -/
theorem pathPoly_reaches_e1 (A : HalfIntCompanion m) (w : List PathStep) :
    (completeAutomaton A (stdBasisOne m)).Reachable
      (A.vecEquivQuot.symm (AdjoinRoot.mk A.invCharPoly (pathPoly w))) (stdBasisOne m) := by
  induction w using List.reverseRecOn with
  | nil =>
    rw [pathPoly_nil, map_one]
    have h1 : A.vecEquivQuot.symm (1 : A.QuotRing) = stdBasisOne m := by
      apply A.vecEquivQuot.injective
      rw [LinearEquiv.apply_symm_apply, A.vecEquivQuot_e1]
    rw [h1]
    exact (completeAutomaton A (stdBasisOne m)).reachable_refl (stdBasisOne m)
  | append_singleton w s ih =>
    set u : Fin m → ℤ := A.vecEquivQuot.symm (AdjoinRoot.mk A.invCharPoly (pathPoly w))
    have hX : A.vecEquivQuot.symm (AdjoinRoot.mk A.invCharPoly (X * pathPoly w)) =
        A.invMatrix.mulVec u := by
      apply A.vecEquivQuot.injective
      rw [LinearEquiv.apply_symm_apply, map_mul, A.vecEquivQuot_invMatrix_mulVec]
      change A.quotX * AdjoinRoot.mk A.invCharPoly (pathPoly w) = A.quotX * A.vecEquivQuot u
      rw [LinearEquiv.apply_symm_apply]
    have hXu_even : Even ((A.invMatrix.mulVec u) 0) := by
      rw [A.even_zero_iff_ev0Mod2_eq_zero, A.vecEquivQuot_invMatrix_mulVec, map_mul,
        A.ev0Mod2_quotX, zero_mul]
    have he1_symm : A.vecEquivQuot.symm (1 : A.QuotRing) = stdBasisOne m := by
      apply A.vecEquivQuot.injective
      rw [LinearEquiv.apply_symm_apply, A.vecEquivQuot_e1]
    cases s with
    | zero =>
      rw [pathPoly_concat_zero, hX]
      have hstep : (completeAutomaton A (stdBasisOne m)).res 0 (A.invMatrix.mulVec u) = u := by
        rw [completeAutomaton_res_zero_even A (stdBasisOne m) _ hXu_even,
          A.halfMul_invMatrix_mulVec]
      refine (completeAutomaton A (stdBasisOne m)).reachable_trans ?_ ih
      have hr := (completeAutomaton A (stdBasisOne m)).reachable_step 0 (A.invMatrix.mulVec u)
      rwa [hstep] at hr
    | plusOne =>
      rw [pathPoly_concat_plusOne, map_add, map_one, map_add, hX, he1_symm]
      have hodd : Odd ((A.invMatrix.mulVec u + stdBasisOne m) 0) :=
        hXu_even.add_odd (stdBasisOne_odd m)
      have hstep :
          (completeAutomaton A (stdBasisOne m)).res 0 (A.invMatrix.mulVec u + stdBasisOne m) =
            u := by
        rw [completeAutomaton_res_zero_odd A (stdBasisOne m) _ hodd, add_sub_cancel_right,
          A.halfMul_invMatrix_mulVec]
      refine (completeAutomaton A (stdBasisOne m)).reachable_trans ?_ ih
      have hr := (completeAutomaton A (stdBasisOne m)).reachable_step 0
        (A.invMatrix.mulVec u + stdBasisOne m)
      rwa [hstep] at hr
    | negOne =>
      rw [pathPoly_concat_negOne, map_sub, map_one, map_sub, hX, he1_symm]
      have hodd : Odd ((A.invMatrix.mulVec u - stdBasisOne m) 0) :=
        hXu_even.sub_odd (stdBasisOne_odd m)
      have hstep :
          (completeAutomaton A (stdBasisOne m)).res 1 (A.invMatrix.mulVec u - stdBasisOne m) =
            u := by
        rw [completeAutomaton_res_one_odd A (stdBasisOne m) _ hodd, sub_add_cancel,
          A.halfMul_invMatrix_mulVec]
      refine (completeAutomaton A (stdBasisOne m)).reachable_trans ?_ ih
      have hr := (completeAutomaton A (stdBasisOne m)).reachable_step 1
        (A.invMatrix.mulVec u - stdBasisOne m)
      rwa [hstep] at hr

/-- If some backward path polynomial `P_w` is congruent to `-1` mod `χ*`, then `-δ` reaches `δ`
and the principal automaton coincides with `A_{e₁}` (`main.tex:934-935`, `main.tex:455-457`). -/
theorem neg_delta_reaches_delta_of_pathPoly_eq_neg_one (A : HalfIntCompanion m)
    (w : List PathStep) (hw : AdjoinRoot.mk A.invCharPoly (pathPoly w) = -1) :
    (completeAutomaton A (stdBasisOne m)).Reachable (-stdBasisOne m) (stdBasisOne m) ∧
      principalStates A = (completeAutomaton A (stdBasisOne m)).resClosure (stdBasisOne m) := by
  have hneg1 : A.vecEquivQuot.symm (-1 : A.QuotRing) = -stdBasisOne m := by
    apply A.vecEquivQuot.injective
    rw [LinearEquiv.apply_symm_apply, map_neg, A.vecEquivQuot_e1]
  have hreach : (completeAutomaton A (stdBasisOne m)).Reachable (-stdBasisOne m) (stdBasisOne m) :=
    by
      have h := pathPoly_reaches_e1 A w
      rwa [hw, hneg1] at h
  refine ⟨hreach, ?_⟩
  have hrev : (completeAutomaton A (stdBasisOne m)).Reachable (stdBasisOne m) (-stdBasisOne m) := by
    have h1 : stdBasisOne m ∈ (completeAutomaton A (stdBasisOne m)).resClosure (-stdBasisOne m) :=
      (MealyAutomaton.mem_resClosure_iff _ _ _).mpr hreach
    have h2 : -(-stdBasisOne m) ∈
        (completeAutomaton A (stdBasisOne m)).resClosure (-stdBasisOne m) := by
      simpa only [neg_neg] using h1
    exact (MealyAutomaton.mem_resClosure_iff _ _ _).mp
      ((neg_mem_resClosure_neg_iff A (stdBasisOne_odd m) (stdBasisOne m) (-stdBasisOne m)).mp h2)
  ext v
  rw [mem_principalStates_iff]
  constructor
  · rintro (h | h)
    · exact h
    · exact (MealyAutomaton.mem_resClosure_iff _ _ _).mpr
        ((completeAutomaton A (stdBasisOne m)).reachable_trans hrev
          ((MealyAutomaton.mem_resClosure_iff _ _ _).mp h))
  · exact Or.inl

/-- The open **Strongly Connected Component Conjecture** (`main.tex:635-638`, `main.tex:907-910`):
whenever `χ(x) ≠ x^m - 1/2` (i.e. outside the sausage automata family), every two nonzero states
of the principal automaton `P(A)` are mutually reachable. -/
def StronglyConnectedComponentConjecture : Prop :=
  ∀ (m : ℕ) [NeZero m] (A : HalfIntCompanion m),
    A.chi ≠ X ^ m - C (1 / 2 : ℚ) →
    ∀ u ∈ principalStates A, ∀ v ∈ principalStates A, u ≠ 0 → v ≠ 0 →
      (completeAutomaton A (stdBasisOne m)).Reachable u v

/-! ### Exact contrast between `χ(x) = x^m - 1/2` and `χ(x) = x^m + 1/2` -/

/-- For any sausage companion matrix (`g = (-1, 0, …, 0)`, so `χ(x) = x^m - 1/2`, `main.tex:637`),
every state reachable from `e₁` has nonnegative coordinates; hence `-e₁` is not reachable from
`e₁`, `P(A)` has two disjoint nonzero components, and no backward path polynomial satisfies
`P_w ≡ -1 (mod χ*)`. -/
theorem sausage_not_neg_e1_reachable (A : HalfIntCompanion m)
    (hg : A.g = Pi.single (0 : Fin m) (-1)) :
    ¬ (completeAutomaton A (stdBasisOne m)).Reachable (stdBasisOne m) (-stdBasisOne m) ∧
      ∀ w : List PathStep, AdjoinRoot.mk A.invCharPoly (pathPoly w) ≠ -1 := by
  have hnonneg : ∀ v ∈ (completeAutomaton A (stdBasisOne m)).resClosure (stdBasisOne m),
      ∀ i : Fin m, 0 ≤ v i := by
    intro v hv
    rw [MealyAutomaton.mem_resClosure_iff] at hv
    refine (completeAutomaton A (stdBasisOne m)).reachable_induction
      (P := fun x ↦ ∀ i : Fin m, 0 ≤ x i) (fun i ↦ ?_) (fun t ht a i ↦ ?_) hv
    · by_cases hi : i = 0
      · simp [hi]
      · simp [hi]
    · have hhalf_nonneg : ∀ u : Fin m → ℤ, (∀ j, 0 ≤ u j) → 0 ≤ A.halfMul u i := by
        intro u hu
        rw [A.halfMul_apply, hg]
        have h1 : 0 ≤ -((Pi.single (0 : Fin m) (-1 : ℤ) : Fin m → ℤ)
            ⟨m - 1 - i.1, by omega⟩) * (u 0 / 2) := by
          have hdiv : 0 ≤ u 0 / 2 := Int.ediv_nonneg (hu 0) (by decide)
          by_cases h0 : (⟨m - 1 - i.1, by omega⟩ : Fin m) = 0
          · rw [h0, Pi.single_eq_same]; linarith
          · rw [Pi.single_eq_of_ne h0]; simp
        have h2 : 0 ≤ if h : i.1 + 1 < m then u ⟨i.1 + 1, h⟩ else 0 := by
          split_ifs with h
          · exact hu _
          · exact le_refl 0
        linarith
      rcases Int.even_or_odd (t 0) with ht0 | ht0
      · fin_cases a
        · change 0 ≤ (completeAutomaton A (stdBasisOne m)).res 0 t i
          rw [completeAutomaton_res_zero_even A (stdBasisOne m) t ht0]
          exact hhalf_nonneg t ht
        · change 0 ≤ (completeAutomaton A (stdBasisOne m)).res 1 t i
          rw [completeAutomaton_res_one_even A (stdBasisOne m) t ht0]
          exact hhalf_nonneg t ht
      · have ht0_pos : 1 ≤ t 0 := by
          obtain ⟨k, hk⟩ := ht0
          have := ht 0
          omega
        fin_cases a
        · change 0 ≤ (completeAutomaton A (stdBasisOne m)).res 0 t i
          rw [completeAutomaton_res_zero_odd A (stdBasisOne m) t ht0]
          refine hhalf_nonneg (t - stdBasisOne m) fun j ↦ ?_
          by_cases hj : j = 0
          · simp [hj]; omega
          · simp [hj, ht j]
        · change 0 ≤ (completeAutomaton A (stdBasisOne m)).res 1 t i
          rw [completeAutomaton_res_one_odd A (stdBasisOne m) t ht0]
          refine hhalf_nonneg (t + stdBasisOne m) fun j ↦ ?_
          by_cases hj : j = 0
          · simp [hj]; omega
          · simp [hj, ht j]
  have hnot : ¬ (completeAutomaton A (stdBasisOne m)).Reachable (stdBasisOne m) (-stdBasisOne m) :=
    by
      intro hreach
      have h0 := hnonneg (-stdBasisOne m)
        ((MealyAutomaton.mem_resClosure_iff _ _ _).mpr hreach) 0
      simp at h0
  refine ⟨hnot, fun w hw ↦ hnot ?_⟩
  have hreach := (neg_delta_reaches_delta_of_pathPoly_eq_neg_one A w hw).1
  have h1 : stdBasisOne m ∈ (completeAutomaton A (stdBasisOne m)).resClosure (-stdBasisOne m) :=
    (MealyAutomaton.mem_resClosure_iff _ _ _).mpr hreach
  have h2 : -(-stdBasisOne m) ∈
      (completeAutomaton A (stdBasisOne m)).resClosure (-stdBasisOne m) := by
    simpa only [neg_neg] using h1
  exact (MealyAutomaton.mem_resClosure_iff _ _ _).mp
    ((neg_mem_resClosure_neg_iff A (stdBasisOne_odd m) (stdBasisOne m) (-stdBasisOne m)).mp h2)

/-- For the positive-sign polynomial `χ(x) = x^m + 1/2` (`g = (1, 0, …, 0)`, so `χ*(x) = x^m + 2`),
the backward path polynomial `P_{0^(m-1) 1}(x) = x^m + 1` is congruent to `-1` mod `χ*`, so `-δ`
does reach `δ` and `P(A) = A_{e₁}` (noting the sign typo between `main.tex:637` and
`main.tex:910,937`). -/
theorem plus_half_pathPoly_eq_neg_one (A : HalfIntCompanion m)
    (hg : A.g = Pi.single (0 : Fin m) 1) :
    let w : List PathStep := List.replicate (m - 1) .zero ++ [.plusOne]
    pathPoly w = X ^ m + 1 ∧
      AdjoinRoot.mk A.invCharPoly (pathPoly w) = -1 ∧
      (completeAutomaton A (stdBasisOne m)).Reachable (-stdBasisOne m) (stdBasisOne m) := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hrep : ∀ k : ℕ, pathPoly (List.replicate k .zero) = X ^ k := by
    intro k
    induction k with
    | zero => simp [pathPoly]
    | succ k ih =>
      rw [List.replicate_succ', pathPoly_concat_zero, ih, pow_succ']
  have hpw : pathPoly (List.replicate (m - 1) .zero ++ [.plusOne]) = X ^ m + 1 := by
    rw [pathPoly_concat_plusOne, hrep (m - 1), ← pow_succ']
    have hsub : m - 1 + 1 = m := by omega
    rw [hsub]
  have hinv_eq : A.invCharPoly = X ^ m + C 2 := by
    ext k
    rw [A.invCharPoly_coeff k, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C]
    by_cases hkm : k = m
    · rw [hkm, ite_eq_left rfl, ite_eq_left rfl, ite_eq_right hm.ne', add_zero]
    · rw [ite_eq_right hkm, ite_eq_right hkm, zero_add]
      by_cases hk0 : k = 0
      · rw [hk0, ite_eq_left rfl, ite_eq_left rfl, hg, Pi.single_eq_same, mul_one]
      · rw [ite_eq_right hk0, ite_eq_right hk0]
        by_cases hklt : 1 ≤ k ∧ k < m
        · rw [dite_eq_left hklt, hg]
          have hne0 : (⟨m - k, by omega⟩ : Fin m) ≠ 0 := fun h ↦ by
            have := congrArg Fin.val h; dsimp at this; omega
          rw [Pi.single_eq_of_ne hne0, mul_zero]
        · rw [dite_eq_right hklt]
  have hmk : AdjoinRoot.mk A.invCharPoly (pathPoly (List.replicate (m - 1) .zero ++ [.plusOne])) =
      -1 := by
    rw [hpw]
    have hsub : (X ^ m + 1 : ℤ[X]) = A.invCharPoly - 1 := by
      rw [hinv_eq]
      have hC2 : (C (2 : ℤ) : ℤ[X]) = 1 + 1 := by rw [← map_one C, ← map_add]; norm_num
      rw [hC2]
      ring
    rw [hsub, map_sub, AdjoinRoot.mk_self, map_one, zero_sub]
  exact ⟨hpw, hmk, (neg_delta_reaches_delta_of_pathPoly_eq_neg_one A _ hmk).1⟩

end Papers.arxiv_1903_06997
