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

public import Mathlib.Algebra.Group.Submonoid.Defs
public import Papers.arxiv_1903_06997.CompleteAutomaton

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-!
# Fractional Extensions and Theorem 2

This module formalizes Section 2 (*Fractional Extensions*, `main.tex:641-749`) of Chris Grossack,
*Extensions of Abelian Automata Groups* (`arXiv:1903.06997`), culminating in **Theorem 2**
(`main.tex:679-684`).

## Main definitions

* `Papers.arxiv_1903_06997.oddSubmonoid`: the multiplicative submonoid `S ⊆ ℤ[x] / (χ*)` of
  classes with odd constant term.
* `Papers.arxiv_1903_06997.fracExtQ` and `Papers.arxiv_1903_06997.fracExt`: the fractional
  extension `p⁻¹ · G = C(A, p · e₁)` (`main.tex:657-666`).
* `Papers.arxiv_1903_06997.phiHom` and `Papers.arxiv_1903_06997.phiMealyHom`: the canonical
  scaling map `φ_r : v ↦ r · v` as both an additive/module homomorphism and a Mealy automaton
  homomorphism `p⁻¹ · G → q⁻¹ · G` whenever `r p = q` in `ℤ[x] / (χ*)`.

## Main results

* `Papers.arxiv_1903_06997.theorem_two` (`main.tex:679-684`): if `r p = q` in `ℤ[x] / (χ*)`
  (with `p, q` having odd constant terms), then `φ_r : v ↦ r · v` is a canonical injective
  `ℤ[x]`-linear residuation-preserving embedding `p⁻¹ · G ↪ q⁻¹ · G` preserving all tree
  automorphisms; if `r` is a unit in `ℤ[x] / (χ*)`, then `φ_r` is a residuation-preserving
  isomorphism with inverse `φ_{r⁻¹}`; if `r` is not a unit, then `G(p⁻¹ · G) < G(q⁻¹ · G)`.
* `Papers.arxiv_1903_06997.fracExt_embedding_from_base` (`main.tex:667-672`): canonical
  embedding `G ↪ p⁻¹ · G`, which is proper whenever `p` is not a unit in `ℤ[x] / (χ*)`.
-/

public section

namespace Papers.arxiv_1903_06997

open Polynomial

variable {m : ℕ} [NeZero m]

/-- The multiplicative submonoid of `ℤ[x] / (χ*)` consisting of classes with odd constant term
(`main.tex:657-665`, `main.tex:860`). -/
noncomputable def oddSubmonoid (A : HalfIntCompanion m) : Submonoid A.QuotRing where
  carrier := {r : A.QuotRing | A.ev0Mod2 r = 1}
  one_mem' := map_one A.ev0Mod2
  mul_mem' ha hb := by
    change A.ev0Mod2 (_ * _) = 1
    rw [map_mul, ha, hb, mul_one]

theorem mem_oddSubmonoid_iff (A : HalfIntCompanion m) (r : A.QuotRing) :
    r ∈ oddSubmonoid A ↔ A.ev0Mod2 r = 1 :=
  Iff.rfl

theorem oddSubmonoid_ne_zero (A : HalfIntCompanion m) {r : A.QuotRing}
    (hr : r ∈ oddSubmonoid A) : r ≠ 0 := by
  intro h
  have h1 : A.ev0Mod2 r = 1 := hr
  rw [h, map_zero] at h1
  exact absurd h1 (by decide)

theorem odd_vec_of_mem_oddSubmonoid (A : HalfIntCompanion m) {p : A.QuotRing}
    (hp : p ∈ oddSubmonoid A) : Odd ((A.vecEquivQuot.symm p) 0) := by
  rw [A.odd_zero_iff_ev0Mod2_eq_one, LinearEquiv.apply_symm_apply]
  exact hp

theorem mem_oddSubmonoid_mk_iff (A : HalfIntCompanion m) (p : ℤ[X]) :
    AdjoinRoot.mk A.invCharPoly p ∈ oddSubmonoid A ↔ Odd (p.coeff 0) := by
  rw [mem_oddSubmonoid_iff, HalfIntCompanion.ev0Mod2_mk]
  constructor
  · intro h
    have hne : ¬ Even (p.coeff 0) := by
      rintro ⟨k, hk⟩
      rw [hk] at h
      push_cast at h
      have h2 : (2 : ZMod 2) = 0 := by decide
      have : (k : ZMod 2) + (k : ZMod 2) = 0 := by
        rw [← two_mul, h2, zero_mul]
      rw [this] at h
      exact absurd h (by decide)
    exact Int.not_even_iff_odd.mp hne
  · rintro ⟨k, hk⟩
    rw [hk]
    push_cast
    have h2 : (2 : ZMod 2) = 0 := by decide
    simp [h2]

theorem mem_oddSubmonoid_of_mul_mem (A : HalfIntCompanion m) {r p q : A.QuotRing}
    (hp : p ∈ oddSubmonoid A) (hq : q ∈ oddSubmonoid A) (hrp : r * p = q) :
    r ∈ oddSubmonoid A := by
  rw [mem_oddSubmonoid_iff] at hp hq ⊢
  have h := congrArg A.ev0Mod2 hrp
  rw [map_mul, hp, hq, mul_one] at h
  exact h

theorem inv_mem_oddSubmonoid_of_isUnit (A : HalfIntCompanion m) {r : A.QuotRing}
    (hr : r ∈ oddSubmonoid A) (hu : IsUnit r) :
    ((hu.unit⁻¹ : A.QuotRingˣ) : A.QuotRing) ∈ oddSubmonoid A := by
  exact mem_oddSubmonoid_of_mul_mem A hr (oddSubmonoid A).one_mem hu.unit.inv_val

/-- The fractional extension `p⁻¹ · G = C(A, p · e₁)` indexed by a class `p ∈ ℤ[x] / (χ*)`
(`main.tex:657-666`). -/
noncomputable def fracExtQ (A : HalfIntCompanion m) (p : A.QuotRing) :
    MealyAutomaton (Fin m → ℤ) :=
  completeAutomaton A (A.vecEquivQuot.symm p)

/-- The fractional extension `p⁻¹ · G = C(A, p · e₁)` indexed by a polynomial `p ∈ ℤ[X]`
(`main.tex:657-666`). -/
noncomputable def fracExt (A : HalfIntCompanion m) (p : ℤ[X]) :
    MealyAutomaton (Fin m → ℤ) :=
  fracExtQ A (AdjoinRoot.mk A.invCharPoly p)

theorem fracExtQ_isInvertible (A : HalfIntCompanion m) (p : A.QuotRing) :
    (fracExtQ A p).IsInvertible :=
  completeAutomaton_isInvertible A (A.vecEquivQuot.symm p)

theorem fracExt_isInvertible (A : HalfIntCompanion m) (p : ℤ[X]) :
    (fracExt A p).IsInvertible :=
  fracExtQ_isInvertible A (AdjoinRoot.mk A.invCharPoly p)

theorem fracExtQ_one (A : HalfIntCompanion m) :
    fracExtQ A 1 = completeAutomaton A (stdBasisOne m) := by
  rw [fracExtQ, A.vecEquivQuot_symm_one]

theorem fracExtQ_eval_eq (A : HalfIntCompanion m) (p : A.QuotRing) (v : Fin m → ℤ) :
    (fracExtQ A p).eval (fracExtQ_isInvertible A p) v =
      completeEval A (A.vecEquivQuot.symm p) v := by
  rw [← completeAutomaton_eval_eq]
  rfl

theorem fracExtQ_eq (A : HalfIntCompanion m) (p : A.QuotRing) :
    fracExtQ A p = completeAutomaton A (A.vecEquivQuot.symm p) := by
  rfl

theorem fracExtQ_group_eq (A : HalfIntCompanion m) (p : A.QuotRing) :
    (fracExtQ A p).group (fracExtQ_isInvertible A p) =
      (completeAutomaton A (A.vecEquivQuot.symm p)).group
        (completeAutomaton_isInvertible A (A.vecEquivQuot.symm p)) := by
  rfl

/-- The `ℤ[x]`-module endomorphism `φ_r : v ↦ r · v` on `ℤ^m` (`main.tex:682`). -/
noncomputable def phiHom (A : HalfIntCompanion m) (r : A.QuotRing) :
    (Fin m → ℤ) →+ (Fin m → ℤ) where
  toFun v := A.qmul r v
  map_zero' := A.qmul_zero r
  map_add' v w := A.qmul_add r v w

@[simp] theorem phiHom_apply (A : HalfIntCompanion m) (r : A.QuotRing) (v : Fin m → ℤ) :
    phiHom A r v = A.qmul r v := by rfl

theorem phiHom_comm_qmul (A : HalfIntCompanion m) (r s : A.QuotRing) (v : Fin m → ℤ) :
    phiHom A r (A.qmul s v) = A.qmul s (phiHom A r v) := by
  simp only [phiHom_apply, ← A.qmul_mul, mul_comm r s]

theorem phiHom_injective (A : HalfIntCompanion m) {r : A.QuotRing} (hr : r ≠ 0) :
    Function.Injective (phiHom A r) := by
  intro v w h
  apply A.vecEquivQuot.injective
  have hq := congrArg A.vecEquivQuot h
  simp only [phiHom_apply, HalfIntCompanion.vecEquivQuot_qmul] at hq
  exact mul_left_cancel₀ hr hq

/-- Whenever `r * p = q` in `ℤ[x] / (χ*)` with `p, q` odd, `φ_r : v ↦ r · v` is a Mealy automaton
homomorphism `p⁻¹ · G → q⁻¹ · G` (`main.tex:679-708`). -/
noncomputable def phiMealyHom (A : HalfIntCompanion m) {p q r : A.QuotRing}
    (hp : p ∈ oddSubmonoid A) (hq : q ∈ oddSubmonoid A) (hrp : r * p = q) :
    MealyHom (fracExtQ A p) (fracExtQ A q) where
  toFun v := A.qmul r v
  map_res a v := by
    have hr : r ∈ oddSubmonoid A := mem_oddSubmonoid_of_mul_mem A hp hq hrp
    have hpar : Even ((A.qmul r v) 0) ↔ Even (v 0) := A.qmul_parity r hr v
    have hqe : A.qmul r (A.vecEquivQuot.symm p) = A.vecEquivQuot.symm q := by
      apply A.vecEquivQuot.injective
      rw [HalfIntCompanion.vecEquivQuot_qmul, LinearEquiv.apply_symm_apply,
        LinearEquiv.apply_symm_apply, hrp]
    have hpe_odd : Odd ((A.vecEquivQuot.symm p) 0) := odd_vec_of_mem_oddSubmonoid A hp
    rcases Int.even_or_odd (v 0) with hv | hv
    · have hrv : Even ((A.qmul r v) 0) := hpar.mpr hv
      match a with
      | ⟨0, _⟩ =>
        change A.qmul r ((completeAutomaton A _).res 0 v) =
          (completeAutomaton A _).res 0 (A.qmul r v)
        rw [completeAutomaton_res_zero_even A _ v hv,
          completeAutomaton_res_zero_even A _ (A.qmul r v) hrv, A.halfMul_qmul r hv]
      | ⟨1, _⟩ =>
        change A.qmul r ((completeAutomaton A _).res 1 v) =
          (completeAutomaton A _).res 1 (A.qmul r v)
        rw [completeAutomaton_res_one_even A _ v hv,
          completeAutomaton_res_one_even A _ (A.qmul r v) hrv, A.halfMul_qmul r hv]
    · have hrv : Odd ((A.qmul r v) 0) := by
        rw [← Int.not_even_iff_odd, hpar, Int.not_even_iff_odd]
        exact hv
      match a with
      | ⟨0, _⟩ =>
        change A.qmul r ((completeAutomaton A _).res 0 v) =
          (completeAutomaton A _).res 0 (A.qmul r v)
        have hsub_ev : Even ((v - A.vecEquivQuot.symm p) 0) := hv.sub_odd hpe_odd
        rw [completeAutomaton_res_zero_odd A _ v hv,
          completeAutomaton_res_zero_odd A _ (A.qmul r v) hrv, ← hqe, ← A.qmul_sub,
          A.halfMul_qmul r hsub_ev]
      | ⟨1, _⟩ =>
        change A.qmul r ((completeAutomaton A _).res 1 v) =
          (completeAutomaton A _).res 1 (A.qmul r v)
        have hadd_ev : Even ((v + A.vecEquivQuot.symm p) 0) := hv.add_odd hpe_odd
        rw [completeAutomaton_res_one_odd A _ v hv,
          completeAutomaton_res_one_odd A _ (A.qmul r v) hrv, ← hqe, ← A.qmul_add,
          A.halfMul_qmul r hadd_ev]
  map_out a v := by
    have hr : r ∈ oddSubmonoid A := mem_oddSubmonoid_of_mul_mem A hp hq hrp
    have hpar : Even ((A.qmul r v) 0) ↔ Even (v 0) := A.qmul_parity r hr v
    rcases Int.even_or_odd (v 0) with hv | hv
    · have hrv : Even ((A.qmul r v) 0) := hpar.mpr hv
      change (completeAutomaton A _).out a v = (completeAutomaton A _).out a (A.qmul r v)
      rw [completeAutomaton_out_even A _ v hv a, completeAutomaton_out_even A _ (A.qmul r v) hrv a]
    · have hrv : Odd ((A.qmul r v) 0) := by
        rw [← Int.not_even_iff_odd, hpar, Int.not_even_iff_odd]
        exact hv
      change (completeAutomaton A _).out a v = (completeAutomaton A _).out a (A.qmul r v)
      rw [completeAutomaton_out_odd A _ v hv a, completeAutomaton_out_odd A _ (A.qmul r v) hrv a]

@[simp] theorem phiMealyHom_apply (A : HalfIntCompanion m) {p q r : A.QuotRing}
    (hp : p ∈ oddSubmonoid A) (hq : q ∈ oddSubmonoid A) (hrp : r * p = q) (v : Fin m → ℤ) :
    phiMealyHom A hp hq hrp v = A.qmul r v := by rfl

/-- `φ_r` preserves the tree automorphism computed by each state (`main.tex:674-677`,
`main.tex:712-713`). -/
theorem completeEval_qmul (A : HalfIntCompanion m) {p q r : A.QuotRing}
    (hp : p ∈ oddSubmonoid A) (hq : q ∈ oddSubmonoid A) (hrp : r * p = q) (v : Fin m → ℤ) :
    completeEval A (A.vecEquivQuot.symm q) (A.qmul r v) =
      completeEval A (A.vecEquivQuot.symm p) v := by
  rw [← completeAutomaton_eval_eq, ← completeAutomaton_eval_eq]
  exact (phiMealyHom A hp hq hrp).eval_eq
    (fracExtQ_isInvertible A p) (fracExtQ_isInvertible A q) v

/-- Subgroup inclusion `G(p⁻¹ · G) ≤ G(q⁻¹ · G)` whenever `r * p = q` in `ℤ[x] / (χ*)`. -/
theorem fracExtQ_group_le (A : HalfIntCompanion m) {p q r : A.QuotRing}
    (hp : p ∈ oddSubmonoid A) (hq : q ∈ oddSubmonoid A) (hrp : r * p = q) :
    (fracExtQ A p).group (fracExtQ_isInvertible A p) ≤
      (fracExtQ A q).group (fracExtQ_isInvertible A q) := by
  rw [MealyAutomaton.group_eq_closure, Subgroup.closure_le]
  rintro _ ⟨v, rfl⟩
  have heq : (fracExtQ A p).eval (fracExtQ_isInvertible A p) v =
      (fracExtQ A q).eval (fracExtQ_isInvertible A q) (A.qmul r v) := by
    change (completeAutomaton A _).eval (completeAutomaton_isInvertible A _) v =
      (completeAutomaton A _).eval (completeAutomaton_isInvertible A _) (A.qmul r v)
    rw [completeAutomaton_eval_eq, completeAutomaton_eval_eq]
    exact (completeEval_qmul A hp hq hrp v).symm
  rw [heq]
  exact (fracExtQ A q).eval_mem_group (fracExtQ_isInvertible A q) (A.qmul r v)

/-- If `r` is not a unit in `ℤ[x] / (χ*)`, then `φ_r` is not surjective and
`G(p⁻¹ · G) < G(q⁻¹ · G)` (`main.tex:670-672`). -/
theorem fracExtQ_group_lt_of_not_isUnit (A : HalfIntCompanion m) {p q r : A.QuotRing}
    (hp : p ∈ oddSubmonoid A) (hq : q ∈ oddSubmonoid A) (hrp : r * p = q)
    (hnu : ¬ IsUnit r) :
    (fracExtQ A p).group (fracExtQ_isInvertible A p) <
      (fracExtQ A q).group (fracExtQ_isInvertible A q) := by
  refine lt_of_le_of_ne (fracExtQ_group_le A hp hq hrp) ?_
  intro heq
  have hmem : completeEval A (A.vecEquivQuot.symm q) (stdBasisOne m) ∈
      (fracExtQ A p).group (fracExtQ_isInvertible A p) := by
    rw [heq]
    exact completeEval_mem_group A (A.vecEquivQuot.symm q) (stdBasisOne m)
  have hrange : completeEval A (A.vecEquivQuot.symm q) (stdBasisOne m) ∈
      Set.range (completeEval A (A.vecEquivQuot.symm p)) := by
    rw [← completeAutomaton_group_eq_range A (odd_vec_of_mem_oddSubmonoid A hp)]
    exact hmem
  obtain ⟨v, hv⟩ := hrange
  rw [← completeEval_qmul A hp hq hrp v] at hv
  have hveq : A.qmul r v = stdBasisOne m :=
    completeEval_injective A (odd_vec_of_mem_oddSubmonoid A hq) hv
  have hqeq : r * A.vecEquivQuot v = 1 := by
    have := congrArg A.vecEquivQuot hveq
    simpa only [HalfIntCompanion.vecEquivQuot_qmul, HalfIntCompanion.vecEquivQuot_e1] using this
  exact hnu ⟨⟨r, A.vecEquivQuot v, hqeq, mul_comm r (A.vecEquivQuot v) ▸ hqeq⟩, rfl⟩

/-- **Theorem 2** (`main.tex:679-684`): If `r p = q` in `ℤ[x] / (χ*)` with `p, q ∈ ℤ[X]` having
odd constant terms, then `φ_r : v ↦ r · v` is a canonical injective `ℤ[x]`-module and Mealy
automaton homomorphism `p⁻¹ · G ↪ q⁻¹ · G` preserving tree automorphisms. Moreover:
1. If the class of `r` is a unit in `ℤ[x] / (χ*)`, then `φ_r` is a residuation-preserving
   isomorphism `p⁻¹ · G ≃ q⁻¹ · G` with inverse `φ_{r⁻¹}`, and `G(p⁻¹ · G) = G(q⁻¹ · G)`.
2. If the class of `r` is not a unit in `ℤ[x] / (χ*)`, then `G(p⁻¹ · G) < G(q⁻¹ · G)`. -/
theorem theorem_two (A : HalfIntCompanion m) (r p q : ℤ[X])
    (hp : Odd (p.coeff 0)) (hq : Odd (q.coeff 0))
    (hrp : AdjoinRoot.mk A.invCharPoly (r * p) = AdjoinRoot.mk A.invCharPoly q) :
    let r' := AdjoinRoot.mk A.invCharPoly r
    let p' := AdjoinRoot.mk A.invCharPoly p
    let q' := AdjoinRoot.mk A.invCharPoly q
    let hp' : p' ∈ oddSubmonoid A := (mem_oddSubmonoid_mk_iff A p).mpr hp
    let hq' : q' ∈ oddSubmonoid A := (mem_oddSubmonoid_mk_iff A q).mpr hq
    let hrp' : r' * p' = q' := by simpa only [map_mul] using hrp
    Function.Injective (phiMealyHom A hp' hq' hrp') ∧
    (∀ v w, phiMealyHom A hp' hq' hrp' (v + w) =
      phiMealyHom A hp' hq' hrp' v + phiMealyHom A hp' hq' hrp' w) ∧
    (∀ s v, phiMealyHom A hp' hq' hrp' (A.qmul s v) =
      A.qmul s (phiMealyHom A hp' hq' hrp' v)) ∧
    ((fracExt A p).group (fracExt_isInvertible A p) ≤
      (fracExt A q).group (fracExt_isInvertible A q)) ∧
    (∀ hu : IsUnit r',
      let rInv : A.QuotRing := (hu.unit⁻¹ : A.QuotRingˣ)
      have hinv : rInv * q' = p' := by
        have h1 : ((hu.unit⁻¹ : A.QuotRingˣ) : A.QuotRing) * r' = 1 :=
          (congrArg (((hu.unit⁻¹ : A.QuotRingˣ) : A.QuotRing) * ·) hu.unit_spec.symm).trans
            hu.unit.inv_val
        rw [← hrp', ← mul_assoc]
        change ((hu.unit⁻¹ : A.QuotRingˣ) : A.QuotRing) * r' * p' = p'
        rw [h1, one_mul]
      (∀ v, phiMealyHom A hq' hp' hinv (phiMealyHom A hp' hq' hrp' v) = v) ∧
      (∀ v, phiMealyHom A hp' hq' hrp' (phiMealyHom A hq' hp' hinv v) = v) ∧
      (fracExt A p).group (fracExt_isInvertible A p) =
        (fracExt A q).group (fracExt_isInvertible A q)) ∧
    (¬ IsUnit r' →
      (fracExt A p).group (fracExt_isInvertible A p) <
        (fracExt A q).group (fracExt_isInvertible A q)) := by
  intro r' p' q' hp' hq' hrp'
  have hr' : r' ∈ oddSubmonoid A := mem_oddSubmonoid_of_mul_mem A hp' hq' hrp'
  have hr_ne : r' ≠ 0 := oddSubmonoid_ne_zero A hr'
  refine ⟨phiHom_injective A hr_ne, fun v w ↦ A.qmul_add r' v w,
    fun s v ↦ phiHom_comm_qmul A r' s v, fracExtQ_group_le A hp' hq' hrp', ?_,
    fun hnu ↦ fracExtQ_group_lt_of_not_isUnit A hp' hq' hrp' hnu⟩
  intro hu rInv hinv
  have hL : rInv * r' = 1 :=
    (congrArg (((hu.unit⁻¹ : A.QuotRingˣ) : A.QuotRing) * ·) hu.unit_spec.symm).trans
      hu.unit.inv_val
  have hR : r' * rInv = 1 :=
    (congrArg (· * ((hu.unit⁻¹ : A.QuotRingˣ) : A.QuotRing)) hu.unit_spec.symm).trans
      hu.unit.val_inv
  refine ⟨fun v ↦ ?_, fun v ↦ ?_, ?_⟩
  · simp only [phiMealyHom_apply, ← A.qmul_mul, hL, A.qmul_one]
  · simp only [phiMealyHom_apply, ← A.qmul_mul, hR, A.qmul_one]
  · exact le_antisymm (fracExtQ_group_le A hp' hq' hrp') (fracExtQ_group_le A hq' hp' hinv)

/-- Specialization of Theorem 2 (`main.tex:667-672`): for any polynomial `p ∈ ℤ[X]` with odd
constant term, `G = C(A, e₁)` embeds canonically into `p⁻¹ · G` via `v ↦ p · v`, and the
embedding is proper whenever `p` is not a unit in `ℤ[x] / (χ*)`. -/
theorem fracExt_embedding_from_base (A : HalfIntCompanion m) (p : ℤ[X]) (hp : Odd (p.coeff 0)) :
    (completeAutomaton A (stdBasisOne m)).group
      (completeAutomaton_isInvertible A (stdBasisOne m)) ≤
      (fracExt A p).group (fracExt_isInvertible A p) ∧
    (¬ IsUnit (AdjoinRoot.mk A.invCharPoly p) →
      (completeAutomaton A (stdBasisOne m)).group
        (completeAutomaton_isInvertible A (stdBasisOne m)) <
        (fracExt A p).group (fracExt_isInvertible A p)) := by
  have hp' : AdjoinRoot.mk A.invCharPoly p ∈ oddSubmonoid A :=
    (mem_oddSubmonoid_mk_iff A p).mpr hp
  have h1 : (1 : A.QuotRing) ∈ oddSubmonoid A := (oddSubmonoid A).one_mem
  have hmul : AdjoinRoot.mk A.invCharPoly p * (1 : A.QuotRing) = AdjoinRoot.mk A.invCharPoly p :=
    mul_one _
  have hle := fracExtQ_group_le A h1 hp' hmul
  have hlt : ¬ IsUnit (AdjoinRoot.mk A.invCharPoly p) →
      (fracExtQ A 1).group (fracExtQ_isInvertible A 1) <
        (fracExt A p).group (fracExt_isInvertible A p) :=
    fun hnu ↦ fracExtQ_group_lt_of_not_isUnit A h1 hp' hmul hnu
  have heq : (fracExtQ A 1).group (fracExtQ_isInvertible A 1) =
      (completeAutomaton A (stdBasisOne m)).group
        (completeAutomaton_isInvertible A (stdBasisOne m)) := by
    congr 1
    exact fracExtQ_one A
  rw [heq] at hle hlt
  exact ⟨hle, hlt⟩

end Papers.arxiv_1903_06997
