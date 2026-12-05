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

public import Papers.arxiv_1903_06997.FractionalExtensions

import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Principal Automata and Theorem 1

This module formalizes Section 1.3 (*Principal Automata*, `main.tex:448-535`) and the group
identification `G = G(P) = G(C(A, e₁))` (`main.tex:642`) of Chris Grossack, *Extensions of Abelian
Automata Groups* (`arXiv:1903.06997`), culminating in an unconditional proof of **Theorem 1**
(`main.tex:476-478`).

## Main definitions

* `Papers.arxiv_1903_06997.delta`: the distinguished tree automorphism `δ` located at
  `e₁ ∈ C(A, e₁)` (`main.tex:458-460`).
* `Papers.arxiv_1903_06997.gamma`: the commutator-like residual `γ = ∂₁ δ = ∂₁ f - ∂₀ f`
  depending only on `A` (`main.tex:481-487`).
* `Papers.arxiv_1903_06997.principalStates` and
  `Papers.arxiv_1903_06997.principalAutomaton`: the principal automaton
  `P(A) = A_{e₁} ∪ A_{-e₁} ⊆ C(A, e₁)` (`main.tex:452-454`).

## Main results

* `Papers.arxiv_1903_06997.delta_located_at_e`: `δ` is located at `e ∈ C(A, e)` for every odd
  `e` (`main.tex:463`).
* `Papers.arxiv_1903_06997.gamma_eq_res_one_mul_res_zero_inv`: for every odd `e` and odd state
  `v ∈ C(A, e)`, `∂₁ v · (∂₀ v)⁻¹ = γ` (`main.tex:481-487`).
* `Papers.arxiv_1903_06997.resClosed_addSubgroup_invMatrix_and_e`: every nonzero
  residuation-closed additive subgroup `K ≤ ℤ^m` of `C(A, e)` is invariant under `A⁻¹` and
  contains `e`.
* `Papers.arxiv_1903_06997.principalAutomaton_group_eq_complete_e1`:
  `G(P(A)) = G(C(A, e₁))` (`main.tex:642`).
* `Papers.arxiv_1903_06997.sutner_resClosure_group_eq_of_reachable`: whenever `w` transitions
  into a nonzero state `v` in `C(A, e)`, `G(A_w) = G(A_v)` (`main.tex:525-527`).
* `Papers.arxiv_1903_06997.theorem_one`: for every nontrivial invertible automaton `M` with
  `G(M) ≤ G(C(A, e))` (in particular whenever `G(M) = G(C(A, e))`), `G(P(A)) ≤ G(M)`
  (`main.tex:476-478`).
-/

public section

namespace Papers.arxiv_1903_06997

open Polynomial

variable {m : ℕ} [NeZero m]

/-! ### The distinguished elements `δ` and `γ` -/

/-- The distinguished tree automorphism `δ` located at `e₁ ∈ C(A, e₁)` (`main.tex:458-460`). -/
noncomputable def delta (A : HalfIntCompanion m) : TreeAut :=
  completeEval A (stdBasisOne m) (stdBasisOne m)

/-- The invariant residual `γ = ∂₁ δ` (`main.tex:481-487`). -/
noncomputable def gamma (A : HalfIntCompanion m) : TreeAut :=
  (delta A).res 1

theorem delta_isOdd (A : HalfIntCompanion m) : (delta A).isOdd = true := by
  unfold delta
  exact (completeEval_isOdd_eq_true A (stdBasisOne m) (stdBasisOne m)).mpr (stdBasisOne_odd m)

theorem delta_ne_one (A : HalfIntCompanion m) : delta A ≠ 1 := by
  intro h
  have ho := delta_isOdd A
  rw [h, TreeAut.isOdd_one] at ho
  exact Bool.false_ne_true ho

theorem delta_res_zero (A : HalfIntCompanion m) : (delta A).res 0 = 1 := by
  unfold delta
  rw [completeEval_res, completeAutomaton_res_zero_odd A (stdBasisOne m) (stdBasisOne m)
    (stdBasisOne_odd m), sub_self, A.halfMul_zero, completeEval_zero]

theorem delta_res_one (A : HalfIntCompanion m) : (delta A).res 1 = gamma A := by
  rfl

/-- `δ` is located at `e ∈ C(A, e)` for every odd `e ∈ ℤ^m` (`main.tex:463`). -/
theorem delta_located_at_e (A : HalfIntCompanion m) {e : Fin m → ℤ} (he : Odd (e 0)) :
    completeEval A e e = delta A := by
  let q : A.QuotRing := A.vecEquivQuot e
  have h1 : (1 : A.QuotRing) ∈ oddSubmonoid A := (oddSubmonoid A).one_mem
  have hq : q ∈ oddSubmonoid A :=
    (mem_oddSubmonoid_iff A q).mpr ((A.odd_zero_iff_ev0Mod2_eq_one e).mp he)
  have hmul : q * 1 = q := mul_one q
  have hsymm : A.vecEquivQuot.symm q = e := A.vecEquivQuot.symm_apply_apply e
  have hsymm1 : A.vecEquivQuot.symm (1 : A.QuotRing) = stdBasisOne m := by
    apply A.vecEquivQuot.injective
    rw [LinearEquiv.apply_symm_apply, A.vecEquivQuot_e1]
  have hqe : A.qmul q (stdBasisOne m) = e := by
    rw [A.qmul_e1, hsymm]
  have h := completeEval_qmul A h1 hq hmul (stdBasisOne m)
  rw [hsymm, hsymm1, hqe] at h
  exact h

theorem gamma_eq_completeEval (A : HalfIntCompanion m) {e : Fin m → ℤ} (he : Odd (e 0)) :
    gamma A = completeEval A e (A.halfMul (2 • e)) := by
  unfold gamma
  rw [← delta_located_at_e A he, completeEval_res, completeAutomaton_res_one_odd A e e he,
    two_smul]

/-- For any odd `e` and any odd state `v ∈ C(A, e)`, `∂₁ v · (∂₀ v)⁻¹ = γ` (`main.tex:481-487`). -/
theorem gamma_eq_res_one_mul_res_zero_inv (A : HalfIntCompanion m) {e : Fin m → ℤ}
    (he : Odd (e 0)) {v : Fin m → ℤ} (hv : Odd (v 0)) :
    (completeEval A e v).res 1 * ((completeEval A e v).res 0)⁻¹ = gamma A := by
  have hadd : Even ((v + e) 0) := hv.add_odd he
  have hsub : Even ((v - e) 0) := hv.sub_odd he
  rw [completeEval_res, completeEval_res, completeAutomaton_res_one_odd A e v hv,
    completeAutomaton_res_zero_odd A e v hv, ← completeEval_sub A he, gamma_eq_completeEval A he]
  congr 1
  rw [sub_eq_add_neg, ← A.halfMul_neg hsub, ← A.halfMul_add hadd hsub.neg]
  congr 1
  ext i
  simp
  ring

/-! ### Negation symmetry and the principal automaton `P(A)` -/

private theorem fin2_eq_zero_or_one (a : Fin 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> simp

theorem completeAutomaton_res_neg_even (A : HalfIntCompanion m) (e : Fin m → ℤ)
    {v : Fin m → ℤ} (hv : Even (v 0)) (a : Fin 2) :
    (completeAutomaton A e).res a (-v) = -((completeAutomaton A e).res a v) := by
  rcases fin2_eq_zero_or_one a with rfl | rfl
  · rw [completeAutomaton_res_zero_even A e (-v) hv.neg,
      completeAutomaton_res_zero_even A e v hv, A.halfMul_neg hv]
  · rw [completeAutomaton_res_one_even A e (-v) hv.neg,
      completeAutomaton_res_one_even A e v hv, A.halfMul_neg hv]

theorem completeAutomaton_res_neg_odd_zero (A : HalfIntCompanion m) {e : Fin m → ℤ}
    (he : Odd (e 0)) {v : Fin m → ℤ} (hv : Odd (v 0)) :
    (completeAutomaton A e).res 0 (-v) = -((completeAutomaton A e).res 1 v) := by
  rw [completeAutomaton_res_zero_odd A e (-v) hv.neg,
    completeAutomaton_res_one_odd A e v hv, ← A.halfMul_neg (hv.add_odd he)]
  congr 1
  abel

theorem completeAutomaton_res_neg_odd_one (A : HalfIntCompanion m) {e : Fin m → ℤ}
    (he : Odd (e 0)) {v : Fin m → ℤ} (hv : Odd (v 0)) :
    (completeAutomaton A e).res 1 (-v) = -((completeAutomaton A e).res 0 v) := by
  rw [completeAutomaton_res_one_odd A e (-v) hv.neg,
    completeAutomaton_res_zero_odd A e v hv, ← A.halfMul_neg (hv.sub_odd he)]
  congr 1
  abel

/-- Every state in `A_{-u}` is the negation of a state in `A_u` (`main.tex:530-531`). -/
theorem neg_mem_resClosure_neg_iff (A : HalfIntCompanion m) {e : Fin m → ℤ}
    (he : Odd (e 0)) (u v : Fin m → ℤ) :
    -v ∈ (completeAutomaton A e).resClosure (-u) ↔
      v ∈ (completeAutomaton A e).resClosure u := by
  have hdir : ∀ x y : Fin m → ℤ,
      y ∈ (completeAutomaton A e).resClosure x →
        -y ∈ (completeAutomaton A e).resClosure (-x) := by
    intro x y hy
    rw [MealyAutomaton.mem_resClosure_iff] at hy
    refine (completeAutomaton A e).reachable_induction
      (P := fun y ↦ -y ∈ (completeAutomaton A e).resClosure (-x))
      ((completeAutomaton A e).mem_resClosure_self (-x)) ?_ hy
    intro t ht a
    rcases Int.even_or_odd (t 0) with ht0 | ht0
    · rw [← completeAutomaton_res_neg_even A e ht0 a]
      exact (completeAutomaton A e).res_mem_resClosure ht a
    · rcases fin2_eq_zero_or_one a with rfl | rfl
      · rw [← completeAutomaton_res_neg_odd_one A he ht0]
        exact (completeAutomaton A e).res_mem_resClosure ht 1
      · rw [← completeAutomaton_res_neg_odd_zero A he ht0]
        exact (completeAutomaton A e).res_mem_resClosure ht 0
  constructor
  · intro h
    have h' := hdir (-u) (-v) h
    simpa only [neg_neg] using h'
  · exact hdir u v

/-- The state set of the principal automaton `P(A) = A_{e₁} ∪ A_{-e₁} ⊆ C(A, e₁)`
(`main.tex:453-454`). -/
noncomputable def principalStates (A : HalfIntCompanion m) : Set (Fin m → ℤ) :=
  (completeAutomaton A (stdBasisOne m)).resClosure (stdBasisOne m) ∪
    (completeAutomaton A (stdBasisOne m)).resClosure (-stdBasisOne m)

theorem mem_principalStates_iff (A : HalfIntCompanion m) (v : Fin m → ℤ) :
    v ∈ principalStates A ↔
      v ∈ (completeAutomaton A (stdBasisOne m)).resClosure (stdBasisOne m) ∨
        v ∈ (completeAutomaton A (stdBasisOne m)).resClosure (-stdBasisOne m) :=
  Iff.rfl

theorem principalStates_closed (A : HalfIntCompanion m) :
    ∀ v ∈ principalStates A, ∀ a : Fin 2,
      (completeAutomaton A (stdBasisOne m)).res a v ∈ principalStates A := by
  intro v hv a
  rcases hv with h1 | h2
  · exact Or.inl ((completeAutomaton A (stdBasisOne m)).res_mem_resClosure h1 a)
  · exact Or.inr ((completeAutomaton A (stdBasisOne m)).res_mem_resClosure h2 a)

/-- The principal automaton `P(A) = A_{e₁} ∪ A_{-e₁}` restricted from `C(A, e₁)`
(`main.tex:452-454`). -/
noncomputable def principalAutomaton (A : HalfIntCompanion m) :
    MealyAutomaton (principalStates A) :=
  (completeAutomaton A (stdBasisOne m)).restrict (principalStates A) (principalStates_closed A)

theorem principalAutomaton_isInvertible (A : HalfIntCompanion m) :
    (principalAutomaton A).IsInvertible :=
  (completeAutomaton A (stdBasisOne m)).restrict_isInvertible
    (completeAutomaton_isInvertible A (stdBasisOne m)) (principalStates A)
    (principalStates_closed A)

theorem principalAutomaton_eval (A : HalfIntCompanion m) (v : principalStates A) :
    (principalAutomaton A).eval (principalAutomaton_isInvertible A) v =
      completeEval A (stdBasisOne m) v.1 := by
  rw [← completeAutomaton_eval_eq]
  exact (completeAutomaton A (stdBasisOne m)).restrict_eval
    (completeAutomaton_isInvertible A (stdBasisOne m)) (principalStates A)
    (principalStates_closed A) v

/-- The restricted subautomaton `A_v ⊆ C(A, e)` generated by a state `v`. -/
noncomputable def resClosureAutomaton (A : HalfIntCompanion m) (e v : Fin m → ℤ) :
    MealyAutomaton ((completeAutomaton A e).resClosure v) :=
  (completeAutomaton A e).restrict ((completeAutomaton A e).resClosure v)
    (fun _ hs a ↦ (completeAutomaton A e).res_mem_resClosure hs a)

theorem resClosureAutomaton_isInvertible (A : HalfIntCompanion m) (e v : Fin m → ℤ) :
    (resClosureAutomaton A e v).IsInvertible :=
  (completeAutomaton A e).restrict_isInvertible (completeAutomaton_isInvertible A e) _ _

theorem resClosureAutomaton_eval (A : HalfIntCompanion m) (e v : Fin m → ℤ)
    (s : (completeAutomaton A e).resClosure v) :
    (resClosureAutomaton A e v).eval (resClosureAutomaton_isInvertible A e v) s =
      completeEval A e s.1 := by
  rw [← completeAutomaton_eval_eq]
  exact (completeAutomaton A e).restrict_eval (completeAutomaton_isInvertible A e) _ _ s

/-! ### Subgroup rigidity: base case `e₁` via the left shift -/

private def leftShiftVec (v : Fin m → ℤ) : Fin m → ℤ :=
  fun i ↦ if h : i.1 + 1 < m then v ⟨i.1 + 1, h⟩ else 0

omit [NeZero m] in
private theorem leftShiftVec_apply (v : Fin m → ℤ) (i : Fin m) :
    leftShiftVec v i = if h : i.1 + 1 < m then v ⟨i.1 + 1, h⟩ else 0 := by
  rfl

omit [NeZero m] in
private theorem leftShiftVec_iter (v : Fin m → ℤ) (r : ℕ) (i : Fin m) :
    (leftShiftVec^[r] v) i = if h : i.1 + r < m then v ⟨i.1 + r, h⟩ else 0 := by
  induction r generalizing i with
  | zero =>
    simp [i.2]
  | succ r ih =>
    rw [Function.iterate_succ_apply', leftShiftVec_apply]
    by_cases hi : i.1 + 1 < m
    · rw [dite_eq_left hi, ih ⟨i.1 + 1, hi⟩]
      by_cases hir : i.1 + 1 + r < m
      · have hir' : i.1 + (r + 1) < m := by omega
        rw [dite_eq_left hir, dite_eq_left hir']
        congr 1; ext; dsimp; omega
      · have hir' : ¬ (i.1 + (r + 1) < m) := by omega
        rw [dite_eq_right hir, dite_eq_right hir']
    · have hir' : ¬ (i.1 + (r + 1) < m) := by omega
      rw [dite_eq_right hi, dite_eq_right hir']

private theorem halfMul_sub_zero_smul_e1 (A : HalfIntCompanion m) (v : Fin m → ℤ) :
    A.halfMul (v - v 0 • stdBasisOne m) = leftShiftVec v := by
  ext i
  rw [A.halfMul_apply, leftShiftVec_apply]
  have h0 : (v - v 0 • stdBasisOne m) 0 = 0 := by simp
  rw [h0, Int.zero_ediv, mul_zero, zero_add]
  by_cases hi : i.1 + 1 < m
  · rw [dite_eq_left hi, dite_eq_left hi]
    have hne : (⟨i.1 + 1, hi⟩ : Fin m) ≠ 0 := fun h ↦ by
      have := congrArg Fin.val h; simp at this
    simp [hne]
  · rw [dite_eq_right hi, dite_eq_right hi]

/-- Any additive subgroup `H ≤ ℤ^m` containing `e₁` and closed under `A.halfMul` on even vectors
equals `⊤` (`ℤ^m`). -/
theorem resClosed_e1_eq_top (A : HalfIntCompanion m) (H : AddSubgroup (Fin m → ℤ))
    (he1 : stdBasisOne m ∈ H)
    (hhalf : ∀ v ∈ H, Even (v 0) → A.halfMul v ∈ H) :
    H = ⊤ := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hshift : ∀ w ∈ H, leftShiftVec w ∈ H := by
    intro w hw
    have hw' : w - w 0 • stdBasisOne m ∈ H := H.sub_mem hw (H.zsmul_mem he1 (w 0))
    have hev : Even ((w - w 0 • stdBasisOne m) 0) := by
      refine ⟨0, ?_⟩
      simp
    rw [← halfMul_sub_zero_smul_e1 A w]
    exact hhalf _ hw' hev
  have hshift_iter : ∀ r : ℕ, ∀ w ∈ H, leftShiftVec^[r] w ∈ H := by
    intro r
    induction r with
    | zero => intro w hw; simpa using hw
    | succ r ih =>
      intro w hw
      rw [Function.iterate_succ_apply']
      exact hshift _ (ih w hw)
  let v₁ : Fin m → ℤ := A.halfMul (2 • stdBasisOne m)
  have hv₁ : v₁ ∈ H := by
    have h2e1 : (2 : ℕ) • stdBasisOne m ∈ H := H.nsmul_mem he1 2
    have hev2 : Even (((2 : ℕ) • stdBasisOne m) 0) := ⟨1, by simp⟩
    exact hhalf _ h2e1 hev2
  have hv₁_last : v₁ ⟨m - 1, by omega⟩ = -A.g 0 := by
    unfold v₁
    rw [A.halfMul_apply]
    have h0 : ((2 : ℕ) • stdBasisOne m) 0 = 2 := by simp
    have hnot : ¬ (m - 1 + 1 < m) := by omega
    have hsub : (⟨m - 1 - (m - 1), by omega⟩ : Fin m) = 0 := by ext; dsimp; omega
    rw [h0, show (2 : ℤ) / 2 = 1 by decide, mul_one, dite_eq_right hnot, add_zero, hsub]
  have hbasis : ∀ k : ℕ, (hk : k < m) → Pi.single (⟨k, hk⟩ : Fin m) (1 : ℤ) ∈ H := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro hk
      let u : Fin m → ℤ := leftShiftVec^[m - 1 - k] v₁
      have hu : u ∈ H := hshift_iter (m - 1 - k) v₁ hv₁
      have huk : u ⟨k, hk⟩ = -A.g 0 := by
        unfold u
        rw [leftShiftVec_iter]
        have hlt : k + (m - 1 - k) < m := by omega
        rw [dite_eq_left hlt]
        have hidx : (⟨k + (m - 1 - k), hlt⟩ : Fin m) = ⟨m - 1, by omega⟩ := by
          ext; dsimp; omega
        rw [hidx, hv₁_last]
      have hugt : ∀ i : Fin m, k < i.1 → u i = 0 := by
        intro i hi
        unfold u
        rw [leftShiftVec_iter]
        have hnot : ¬ (i.1 + (m - 1 - k) < m) := by omega
        rw [dite_eq_right hnot]
      let w : Fin m → ℤ := (-A.g 0) • u
      have hw : w ∈ H := H.zsmul_mem hu (-A.g 0)
      let tail : Fin m → ℤ :=
        ∑ j : Fin m, if h : j.1 < k then w j • Pi.single j (1 : ℤ) else 0
      have htail : tail ∈ H := by
        refine H.sum_mem fun j _ ↦ ?_
        by_cases hj : j.1 < k
        · rw [dite_eq_left hj]
          exact H.zsmul_mem (ih j.1 hj j.2) (w j)
        · rw [dite_eq_right hj]
          exact H.zero_mem
      have heq : w - tail = Pi.single (⟨k, hk⟩ : Fin m) (1 : ℤ) := by
        ext i
        have htail_i : tail i = if i.1 < k then w i else 0 := by
          unfold tail
          rw [Finset.sum_apply, Finset.sum_eq_single i]
          · by_cases hi : i.1 < k
            · rw [dite_eq_left hi, ite_eq_left hi]
              simp
            · rw [dite_eq_right hi, ite_eq_right hi]
              rfl
          · intro j _ hji
            by_cases hj : j.1 < k
            · rw [dite_eq_left hj]
              simp [Pi.single_eq_of_ne (Ne.symm hji)]
            · rw [dite_eq_right hj]
              rfl
          · intro hi; exact absurd (Finset.mem_univ i) hi
        rw [Pi.sub_apply, htail_i]
        by_cases hilt : i.1 < k
        · have hne : i ≠ ⟨k, hk⟩ := fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
          rw [ite_eq_left hilt, sub_self, Pi.single_eq_of_ne hne]
        · rw [ite_eq_right hilt, sub_zero]
          by_cases hieq : i.1 = k
          · have hi_eq : i = ⟨k, hk⟩ := Fin.ext hieq
            rw [hi_eq, Pi.single_eq_same]
            change (-A.g 0) * u ⟨k, hk⟩ = 1
            rw [huk]
            have hsq := A.g0_sq
            linarith
          · have higt : k < i.1 := by omega
            have hne : i ≠ ⟨k, hk⟩ := fun h ↦ hieq (congrArg Fin.val h)
            rw [Pi.single_eq_of_ne hne]
            change (-A.g 0) * u i = 0
            rw [hugt i higt, mul_zero]
      rw [← heq]
      exact H.sub_mem hw htail
  rw [eq_top_iff]
  intro v _
  have hv_sum : v = ∑ k : Fin m, v k • Pi.single k (1 : ℤ) := by
    ext i
    rw [Finset.sum_apply, Finset.sum_eq_single i]
    · simp
    · intro k _ hki
      simp [Pi.single_eq_of_ne (Ne.symm hki)]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hv_sum]
  exact H.sum_mem fun k _ ↦ H.zsmul_mem (hbasis k.1 k.2) (v k)

/-! ### Subgroup rigidity: general odd `e` via finite index -/

private noncomputable def twiceHalfMulHom (A : HalfIntCompanion m) :
    (Fin m → ℤ) →+ (Fin m → ℤ) where
  toFun v := A.halfMul (2 • v)
  map_zero' := by simp [A.halfMul_zero]
  map_add' v w := by
    rw [smul_add, A.halfMul_add ⟨v 0, by simp [two_mul]⟩ ⟨w 0, by simp [two_mul]⟩]

private theorem twiceHalfMulHom_cast (A : HalfIntCompanion m) (v : Fin m → ℤ) :
    (fun i ↦ (twiceHalfMulHom A v i : ℚ)) =
      ((2 : ℚ) • A.toMatrix).mulVec (fun i ↦ (v i : ℚ)) := by
  have hev : Even ((2 • v) 0) := ⟨v 0, by simp [two_mul]⟩
  have h1 := A.halfMul_cast_eq_toMatrix_mulVec hev
  change (fun i ↦ (A.halfMul (2 • v) i : ℚ)) = _
  rw [h1]
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul, Pi.smul_apply,
    nsmul_eq_mul, Nat.cast_ofNat, Int.cast_mul, Int.cast_ofNat]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private theorem twiceHalfMulHom_iter_cast (A : HalfIntCompanion m) (j : ℕ) (v : Fin m → ℤ) :
    (fun i ↦ (((twiceHalfMulHom A)^[j] v) i : ℚ)) =
      (((2 : ℚ) • A.toMatrix) ^ j).mulVec (fun i ↦ (v i : ℚ)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', twiceHalfMulHom_cast, ih, Matrix.mulVec_mulVec, pow_succ']

private theorem aeval_chi_toMatrix (A : HalfIntCompanion m) :
    Polynomial.aeval A.toMatrix A.chi = 0 := by
  rw [← A.toMatrix_charpoly]
  exact Matrix.aeval_self_charpoly A.toMatrix

/-- Any nonzero `AddSubgroup K ≤ ℤ^m` closed under `v ↦ A.halfMul (2 • v)` has finite index in
`ℤ^m`. -/
private theorem finiteIndex_of_twiceHalfMul_closed (A : HalfIntCompanion m)
    (K : AddSubgroup (Fin m → ℤ)) (hne : ∃ v₀ ∈ K, v₀ ≠ 0)
    (hclosed : ∀ v ∈ K, twiceHalfMulHom A v ∈ K) :
    K.FiniteIndex := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  obtain ⟨v₀, hv₀K, hv₀ne⟩ := hne
  have hiter_mem : ∀ j : ℕ, (twiceHalfMulHom A)^[j] v₀ ∈ K := by
    intro j
    induction j with
    | zero => simpa using hv₀K
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact hclosed _ ih
  let M : Matrix (Fin m) (Fin m) ℤ := Matrix.of fun i j ↦ ((twiceHalfMulHom A)^[j.1] v₀) i
  have hdet_ne : M.det ≠ 0 := by
    intro hdet0
    have hdetQ : (M.map (Int.castRingHom ℚ)).det = 0 := by
      change ((Int.castRingHom ℚ).mapMatrix M).det = 0
      rw [← RingHom.map_det, hdet0, map_zero]
    obtain ⟨c, hcne, hMc⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetQ
    let P : ℚ[X] := ∑ j : Fin m, C (c j * (2 : ℚ) ^ (j : ℕ)) * X ^ (j : ℕ)
    have hP_coeff : ∀ j : Fin m, P.coeff (j : ℕ) = c j * (2 : ℚ) ^ (j : ℕ) := by
      intro j
      unfold P
      rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single j]
      · rw [Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl]
      · intro k _ hkj
        rw [Polynomial.coeff_C_mul_X_pow]
        have hne' : (j : ℕ) ≠ (k : ℕ) := fun h ↦ hkj (Fin.ext h.symm)
        rw [ite_eq_right hne']
      · intro hj; exact absurd (Finset.mem_univ j) hj
    have hP_ne : P ≠ 0 := by
      intro hP0
      apply hcne
      ext j
      have hj := hP_coeff j
      rw [hP0, Polynomial.coeff_zero] at hj
      have h2ne : (2 : ℚ) ^ (j : ℕ) ≠ 0 := pow_ne_zero _ two_ne_zero
      exact (mul_eq_zero.mp hj.symm).resolve_right h2ne
    have hP_deg : P.natDegree < m := by
      by_contra hge
      push Not at hge
      have hlc : P.coeff P.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP_ne
      apply hlc
      unfold P
      rw [Polynomial.finsetSum_coeff]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hne' : P.natDegree ≠ (j : ℕ) := by have := j.2; omega
      rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right hne']
    have hnot_dvd : ¬ A.chi ∣ P := by
      intro hdvd
      have hle := Polynomial.natDegree_le_of_dvd hdvd hP_ne
      rw [A.chi_natDegree] at hle
      omega
    have hcop : IsCoprime A.chi P := A.irreducible_chi.coprime_iff_not_dvd.mpr hnot_dvd
    obtain ⟨r, s, hrs⟩ := hcop
    have haeval_P_mulVec : (Polynomial.aeval A.toMatrix P).mulVec (fun i ↦ (v₀ i : ℚ)) = 0 := by
      unfold P
      rw [map_sum]
      ext i
      simp only [Matrix.sum_mulVec, Finset.sum_apply, Pi.zero_apply]
      have hterm : ∀ j : Fin m,
          ((Polynomial.aeval A.toMatrix (C (c j * (2 : ℚ) ^ (j : ℕ)) * X ^ (j : ℕ))).mulVec
            (fun i ↦ (v₀ i : ℚ))) i =
          (M.map (Int.castRingHom ℚ) i j) * c j := by
        intro j
        rw [map_mul, aeval_C, map_pow, aeval_X, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul,
          one_mul, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
        have hMij : M.map (Int.castRingHom ℚ) i j =
            (((2 : ℚ) • A.toMatrix) ^ (j : ℕ)).mulVec (fun i ↦ (v₀ i : ℚ)) i := by
          have := congrFun (twiceHalfMulHom_iter_cast A j.1 v₀) i
          simpa [M] using this
        rw [hMij, smul_pow, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
        ring
      simp_rw [hterm]
      have hi := congrFun hMc i
      simpa [Matrix.mulVec, dotProduct] using hi
    have hmul_one : Polynomial.aeval A.toMatrix s * Polynomial.aeval A.toMatrix P = 1 := by
      have h := congrArg (Polynomial.aeval A.toMatrix) hrs
      rw [map_add, map_mul, map_mul, map_one, aeval_chi_toMatrix A, mul_zero, zero_add] at h
      exact h
    have hv₀Q : (fun i ↦ (v₀ i : ℚ)) = 0 := by
      calc (fun i ↦ (v₀ i : ℚ))
          = (1 : Matrix (Fin m) (Fin m) ℚ).mulVec (fun i ↦ (v₀ i : ℚ)) :=
            (Matrix.one_mulVec _).symm
        _ = (Polynomial.aeval A.toMatrix s * Polynomial.aeval A.toMatrix P).mulVec
              (fun i ↦ (v₀ i : ℚ)) := by rw [hmul_one]
        _ = (Polynomial.aeval A.toMatrix s).mulVec
              ((Polynomial.aeval A.toMatrix P).mulVec (fun i ↦ (v₀ i : ℚ))) :=
            (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [haeval_P_mulVec, Matrix.mulVec_zero]
    apply hv₀ne
    ext i
    exact Int.cast_injective (congrFun hv₀Q i)
  have hd_mem : ∀ w : Fin m → ℤ, M.det • w ∈ K := by
    intro w
    have hmul : M.mulVec (M.adjugate.mulVec w) = M.det • w := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [← hmul]
    have hsum : M.mulVec (M.adjugate.mulVec w) =
        ∑ j : Fin m, (M.adjugate.mulVec w j) • ((twiceHalfMulHom A)^[j.1] v₀) := by
      ext i
      simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, M,
        Matrix.of_apply]
      refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    rw [hsum]
    exact K.sum_mem fun j _ ↦ K.zsmul_mem (hiter_mem j.1) (M.adjugate.mulVec w j)
  let n : ℕ := M.det.natAbs
  have hn_pos : 0 < n := Int.natAbs_pos.mpr hdet_ne
  have hn_mem : ∀ w : Fin m → ℤ, (n : ℤ) • w ∈ K := by
    intro w
    rcases Int.natAbs_eq M.det with hpos | hneg
    · rw [← hpos]; exact hd_mem w
    · have hn_eq : (n : ℤ) = -M.det := by
        change (M.det.natAbs : ℤ) = -M.det
        linarith
      have h1 : (n : ℤ) • w = -(M.det • w) := by
        ext i
        simp only [Pi.smul_apply, smul_eq_mul, Pi.neg_apply, hn_eq]
        ring
      rw [h1]
      exact K.neg_mem (hd_mem w)
  have hfin : Finite ((Fin m → ℤ) ⧸ K) := by
    let φ : (Fin m → Fin n) → (Fin m → ℤ) ⧸ K :=
      fun r ↦ QuotientAddGroup.mk (fun i ↦ (r i : ℤ))
    refine Finite.of_surjective φ ?_
    intro q
    obtain ⟨w, rfl⟩ := QuotientAddGroup.mk_surjective q
    have hn_zpos : (0 : ℤ) < (n : ℤ) := Int.natCast_pos.mpr hn_pos
    let r : Fin m → Fin n := fun i ↦
      ⟨(w i % (n : ℤ)).toNat, by
        have hlt : w i % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos (w i) hn_zpos
        have hnn : 0 ≤ w i % (n : ℤ) := Int.emod_nonneg (w i) (ne_of_gt hn_zpos)
        omega⟩
    refine ⟨r, ?_⟩
    change QuotientAddGroup.mk (fun i ↦ (r i : ℤ)) = QuotientAddGroup.mk w
    rw [QuotientAddGroup.eq]
    have hdiff : -(fun i ↦ (r i : ℤ)) + w = (n : ℤ) • (fun i ↦ w i / (n : ℤ)) := by
      ext i
      have hnn : 0 ≤ w i % (n : ℤ) := Int.emod_nonneg (w i) (ne_of_gt hn_zpos)
      have hr : (r i : ℤ) = w i % (n : ℤ) := Int.toNat_of_nonneg hnn
      have hdiv := Int.mul_ediv_add_emod (w i) (n : ℤ)
      simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, hr]
      linarith
    rw [hdiff]
    exact hn_mem _
  exact AddSubgroup.finiteIndex_of_finite_quotient

/-- **Subgroup Rigidity**: Every nonzero residuation-closed additive subgroup `K ≤ ℤ^m` of
`C(A, e)` (for any odd `e`) is invariant under `A⁻¹` and contains `e`. -/
theorem resClosed_addSubgroup_invMatrix_and_e (A : HalfIntCompanion m) {e : Fin m → ℤ}
    (he : Odd (e 0)) (K : AddSubgroup (Fin m → ℤ)) (hne : K ≠ ⊥)
    (hres : ∀ a : Fin 2, ∀ v ∈ K, (completeAutomaton A e).res a v ∈ K) :
    (∀ w ∈ K, A.invMatrix.mulVec w ∈ K) ∧ e ∈ K := by
  have hhalf_mem : ∀ v ∈ K, Even (v 0) → A.halfMul v ∈ K := by
    intro v hv hev
    rw [← completeAutomaton_res_zero_even A e v hev]
    exact hres 0 v hv
  have hex_ne : ∃ v₀ ∈ K, v₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hne
    rw [eq_bot_iff]
    intro v hv
    exact hall v hv
  have hodd : ∃ u ∈ K, Odd (u 0) := by
    by_contra hno
    push Not at hno
    obtain ⟨v₀, hv₀K, hv₀ne⟩ := hex_ne
    have hall_even : ∀ v ∈ K, Even (v 0) := fun v hv ↦ hno v hv
    have hdvd : ∀ k : ℕ, ∃ y ∈ K, A.vecEquivQuot v₀ = A.quotX ^ k * A.vecEquivQuot y := by
      intro k
      induction k with
      | zero => exact ⟨v₀, hv₀K, by simp⟩
      | succ k ih =>
        obtain ⟨y, hyK, hyq⟩ := ih
        have hy_ev : Even (y 0) := hall_even y hyK
        refine ⟨A.halfMul y, hhalf_mem y hyK hy_ev, ?_⟩
        rw [hyq, pow_succ, mul_assoc, A.quotX_mul_vecEquivQuot_halfMul hy_ev]
    have hqx : A.vecEquivQuot v₀ = 0 :=
      A.eq_zero_of_forall_quotX_pow_dvd fun k ↦ by
        obtain ⟨y, _, hy⟩ := hdvd k
        exact ⟨A.vecEquivQuot y, hy⟩
    exact hv₀ne (A.vecEquivQuot.injective (by simpa only [map_zero] using hqx))
  obtain ⟨u, huK, hu_odd⟩ := hodd
  have hfin : K.FiniteIndex :=
    finiteIndex_of_twiceHalfMul_closed A K hex_ne fun v hv ↦
      hhalf_mem (2 • v) (K.nsmul_mem hv 2) ⟨v 0, by simp [two_mul]⟩
  let invHom : (Fin m → ℤ) →+ (Fin m → ℤ) :=
    { toFun := A.invMatrix.mulVec
      map_zero' := Matrix.mulVec_zero _
      map_add' := Matrix.mulVec_add _ }
  let E : AddSubgroup (Fin m → ℤ) := invHom.range
  have hmemE : ∀ v : Fin m → ℤ, v ∈ E ↔ Even (v 0) := by
    intro v
    constructor
    · rintro ⟨w, rfl⟩
      rw [A.even_zero_iff_ev0Mod2_eq_zero]
      change A.ev0Mod2 (A.vecEquivQuot (A.invMatrix.mulVec w)) = 0
      rw [A.vecEquivQuot_invMatrix_mulVec, map_mul, A.ev0Mod2_quotX, zero_mul]
    · intro hv
      exact ⟨A.halfMul v, A.invMatrix_mulVec_halfMul hv⟩
  have hE_idx : E.index = 2 := by
    rw [AddSubgroup.index_eq_two_iff_exists_notMem_and]
    refine ⟨stdBasisOne m, ?_, fun b ↦ ?_⟩
    · rw [hmemE]; exact Int.not_even_iff_odd.mpr (stdBasisOne_odd m)
    · rcases Int.even_or_odd (b 0) with hb | hb
      · exact Or.inr ((hmemE b).mpr hb)
      · exact Or.inl ((hmemE (b + stdBasisOne m)).mpr (hb.add_odd (stdBasisOne_odd m)))
  have hKE_relK : (K ⊓ E).relIndex K = 2 := by
    rw [AddSubgroup.relIndex_eq_two_iff_exists_notMem_and]
    refine ⟨u, huK, ?_, fun b hb ↦ ?_⟩
    · intro h
      exact (Int.not_even_iff_odd.mpr hu_odd) ((hmemE u).mp h.2)
    · rcases Int.even_or_odd (b 0) with hb0 | hb0
      · exact Or.inr ⟨hb, (hmemE b).mpr hb0⟩
      · exact Or.inl ⟨K.add_mem hb huK, (hmemE (b + u)).mpr (hb0.add_odd hu_odd)⟩
  let K' : AddSubgroup (Fin m → ℤ) := K.comap invHom
  have hK'_le : K' ≤ K := by
    intro w hw
    have hwK : A.invMatrix.mulVec w ∈ K := hw
    have hwE : Even ((A.invMatrix.mulVec w) 0) := (hmemE _).mp ⟨w, rfl⟩
    have := hhalf_mem (A.invMatrix.mulVec w) hwK hwE
    rwa [A.halfMul_invMatrix_mulVec] at this
  have hK'_idx : K'.index = K.index := by
    have h1 : K'.index = K.relIndex E := AddSubgroup.index_comap K invHom
    have h2 : (K ⊓ E).relIndex E = K.relIndex E := AddSubgroup.inf_relIndex_right K E
    have h3 : (K ⊓ E).relIndex E * E.index = (K ⊓ E).index :=
      AddSubgroup.relIndex_mul_index inf_le_right
    have h4 : (K ⊓ E).relIndex K * K.index = (K ⊓ E).index :=
      AddSubgroup.relIndex_mul_index inf_le_left
    have hmul : K'.index * 2 = 2 * K.index := by
      calc K'.index * 2 = K.relIndex E * E.index := by rw [h1, hE_idx]
        _ = (K ⊓ E).relIndex E * E.index := by rw [h2]
        _ = (K ⊓ E).index := h3
        _ = (K ⊓ E).relIndex K * K.index := h4.symm
        _ = 2 * K.index := by rw [hKE_relK]
    omega
  have hK'_eq : K' = K :=
    AddSubgroup.eq_of_index_dvd_index hK'_le (hK'_idx ▸ dvd_refl _)
  have hinv_mem : ∀ w ∈ K, A.invMatrix.mulVec w ∈ K := by
    intro w hw
    rw [← hK'_eq] at hw
    exact hw
  have he_mem : e ∈ K := by
    have hres0 : A.halfMul (u - e) ∈ K := by
      rw [← completeAutomaton_res_zero_odd A e u hu_odd]
      exact hres 0 u huK
    have hue_ev : Even ((u - e) 0) := hu_odd.sub_odd he
    have hsub : u - e ∈ K := by
      rw [← A.invMatrix_mulVec_halfMul hue_ev]
      exact hinv_mem _ hres0
    have heq : e = u - (u - e) := by abel
    rw [heq]
    exact K.sub_mem huK hsub
  exact ⟨hinv_mem, he_mem⟩

/-! ### Group identifications and Theorem 1 -/

/-- For any nonzero state `v ∈ C(A, e₁)`, the residuation closure `A_v` generates all of
`G(C(A, e₁))`. -/
theorem resClosure_group_eq_complete_e1 (A : HalfIntCompanion m) {v : Fin m → ℤ} (hv : v ≠ 0) :
    (resClosureAutomaton A (stdBasisOne m) v).group
      (resClosureAutomaton_isInvertible A (stdBasisOne m) v) =
      (completeAutomaton A (stdBasisOne m)).group
        (completeAutomaton_isInvertible A (stdBasisOne m)) := by
  let Mv := resClosureAutomaton A (stdBasisOne m) v
  let hMv := resClosureAutomaton_isInvertible A (stdBasisOne m) v
  have hle : Mv.group hMv ≤
      (completeAutomaton A (stdBasisOne m)).group
        (completeAutomaton_isInvertible A (stdBasisOne m)) := by
    rw [MealyAutomaton.group_eq_closure, Subgroup.closure_le]
    rintro _ ⟨s, rfl⟩
    rw [resClosureAutomaton_eval]
    exact completeEval_mem_group A (stdBasisOne m) s.1
  refine le_antisymm hle ?_
  let K : AddSubgroup (Fin m → ℤ) :=
    { carrier := {w : Fin m → ℤ | completeEval A (stdBasisOne m) w ∈ Mv.group hMv}
      zero_mem' := by
        change completeEval A (stdBasisOne m) 0 ∈ Mv.group hMv
        rw [completeEval_zero]
        exact (Mv.group hMv).one_mem
      add_mem' := fun {x y} hx hy ↦ by
        change completeEval A (stdBasisOne m) (x + y) ∈ Mv.group hMv
        rw [completeEval_add A (stdBasisOne_odd m) x y]
        exact (Mv.group hMv).mul_mem hx hy
      neg_mem' := fun {x} hx ↦ by
        change completeEval A (stdBasisOne m) (-x) ∈ Mv.group hMv
        rw [completeEval_neg A (stdBasisOne_odd m) x]
        exact (Mv.group hMv).inv_mem hx }
  have hvK : v ∈ K := by
    change completeEval A (stdBasisOne m) v ∈ Mv.group hMv
    have hvmem : v ∈ (completeAutomaton A (stdBasisOne m)).resClosure v :=
      (completeAutomaton A (stdBasisOne m)).mem_resClosure_self v
    rw [← resClosureAutomaton_eval A (stdBasisOne m) v ⟨v, hvmem⟩]
    exact Mv.eval_mem_group hMv ⟨v, hvmem⟩
  have hKne : K ≠ ⊥ := fun hbot ↦ hv (by rw [hbot] at hvK; exact hvK)
  have hKres : ∀ a : Fin 2, ∀ w ∈ K, (completeAutomaton A (stdBasisOne m)).res a w ∈ K := by
    intro a w hw
    change completeEval A (stdBasisOne m) ((completeAutomaton A (stdBasisOne m)).res a w) ∈
      Mv.group hMv
    rw [← completeEval_res]
    exact (Mv.group_isSelfSimilar hMv).res_mem hw a
  have he1K : stdBasisOne m ∈ K :=
    (resClosed_addSubgroup_invMatrix_and_e A (stdBasisOne_odd m) K hKne hKres).2
  have hKtop : K = ⊤ :=
    resClosed_e1_eq_top A K he1K fun w hw hew ↦ by
      rw [← completeAutomaton_res_zero_even A (stdBasisOne m) w hew]
      exact hKres 0 w hw
  rw [MealyAutomaton.group_eq_closure, Subgroup.closure_le]
  rintro _ ⟨w, rfl⟩
  rw [completeAutomaton_eval_eq]
  have hwK : w ∈ K := by rw [hKtop]; trivial
  exact hwK

/-- The principal automaton generates the entire complete automaton group `G(C(A, e₁))`
(`main.tex:642`). -/
theorem principalAutomaton_group_eq_complete_e1 (A : HalfIntCompanion m) :
    (principalAutomaton A).group (principalAutomaton_isInvertible A) =
      (completeAutomaton A (stdBasisOne m)).group
        (completeAutomaton_isInvertible A (stdBasisOne m)) := by
  have hle : (principalAutomaton A).group (principalAutomaton_isInvertible A) ≤
      (completeAutomaton A (stdBasisOne m)).group
        (completeAutomaton_isInvertible A (stdBasisOne m)) := by
    rw [MealyAutomaton.group_eq_closure, Subgroup.closure_le]
    rintro _ ⟨v, rfl⟩
    rw [principalAutomaton_eval]
    exact completeEval_mem_group A (stdBasisOne m) v.1
  have hge :
      (resClosureAutomaton A (stdBasisOne m) (stdBasisOne m)).group
        (resClosureAutomaton_isInvertible A (stdBasisOne m) (stdBasisOne m)) ≤
        (principalAutomaton A).group (principalAutomaton_isInvertible A) := by
    rw [MealyAutomaton.group_eq_closure, Subgroup.closure_le]
    rintro _ ⟨v, rfl⟩
    have hv : v.1 ∈ principalStates A := Or.inl v.2
    rw [resClosureAutomaton_eval, ← principalAutomaton_eval A ⟨v.1, hv⟩]
    exact (principalAutomaton A).eval_mem_group (principalAutomaton_isInvertible A) ⟨v.1, hv⟩
  have he1_ne : stdBasisOne m ≠ 0 := by
    intro h
    have := congrFun h 0
    simp at this
  rw [resClosure_group_eq_complete_e1 A he1_ne] at hge
  exact le_antisymm hle hge

/-- The residuation closure of `γ = ∂₁ δ` generates `G(P(A))` (`main.tex:525-533`). -/
theorem gamma_resClosure_group_eq_principal (A : HalfIntCompanion m) :
    let vγ := A.halfMul (2 • stdBasisOne m)
    (resClosureAutomaton A (stdBasisOne m) vγ).group
      (resClosureAutomaton_isInvertible A (stdBasisOne m) vγ) =
      (principalAutomaton A).group (principalAutomaton_isInvertible A) := by
  intro vγ
  have hvγ_ne : vγ ≠ 0 := by
    intro h
    have h0 := congrArg A.invMatrix.mulVec h
    rw [A.invMatrix_mulVec_halfMul ⟨1, by simp⟩, Matrix.mulVec_zero] at h0
    have h00 := congrFun h0 0
    simp at h00
  rw [resClosure_group_eq_complete_e1 A hvγ_ne, principalAutomaton_group_eq_complete_e1]

/-- Sutner's theorem (`main.tex:525-527`): if `w` transitions to a nonzero state `v` in `C(A, e)`,
then `G(A_w) = G(A_v)`. -/
theorem sutner_resClosure_group_eq_of_reachable (A : HalfIntCompanion m) {e : Fin m → ℤ}
    (he : Odd (e 0)) {w v : Fin m → ℤ} (hv : v ≠ 0)
    (hreach : (completeAutomaton A e).Reachable w v) :
    (resClosureAutomaton A e w).group (resClosureAutomaton_isInvertible A e w) =
      (resClosureAutomaton A e v).group (resClosureAutomaton_isInvertible A e v) := by
  let Mw := resClosureAutomaton A e w
  let hMw := resClosureAutomaton_isInvertible A e w
  let Mv := resClosureAutomaton A e v
  let hMv := resClosureAutomaton_isInvertible A e v
  have hge : Mv.group hMv ≤ Mw.group hMw := by
    rw [MealyAutomaton.group_eq_closure, Subgroup.closure_le]
    rintro _ ⟨s, rfl⟩
    have hsw : s.1 ∈ (completeAutomaton A e).resClosure w :=
      (MealyAutomaton.mem_resClosure_iff _ _ _).mpr
        ((completeAutomaton A e).reachable_trans hreach
          ((MealyAutomaton.mem_resClosure_iff _ _ _).mp s.2))
    rw [resClosureAutomaton_eval, ← resClosureAutomaton_eval A e w ⟨s.1, hsw⟩]
    exact Mw.eval_mem_group hMw ⟨s.1, hsw⟩
  refine le_antisymm ?_ hge
  let K : AddSubgroup (Fin m → ℤ) :=
    { carrier := {x : Fin m → ℤ | completeEval A e x ∈ Mv.group hMv}
      zero_mem' := by
        change completeEval A e 0 ∈ Mv.group hMv
        rw [completeEval_zero]
        exact (Mv.group hMv).one_mem
      add_mem' := fun {x y} hx hy ↦ by
        change completeEval A e (x + y) ∈ Mv.group hMv
        rw [completeEval_add A he x y]
        exact (Mv.group hMv).mul_mem hx hy
      neg_mem' := fun {x} hx ↦ by
        change completeEval A e (-x) ∈ Mv.group hMv
        rw [completeEval_neg A he x]
        exact (Mv.group hMv).inv_mem hx }
  have hvK : v ∈ K := by
    change completeEval A e v ∈ Mv.group hMv
    have hvmem : v ∈ (completeAutomaton A e).resClosure v :=
      (completeAutomaton A e).mem_resClosure_self v
    rw [← resClosureAutomaton_eval A e v ⟨v, hvmem⟩]
    exact Mv.eval_mem_group hMv ⟨v, hvmem⟩
  have hKne : K ≠ ⊥ := fun hbot ↦ hv (by rw [hbot] at hvK; exact hvK)
  have hKres : ∀ a : Fin 2, ∀ x ∈ K, (completeAutomaton A e).res a x ∈ K := by
    intro a x hx
    change completeEval A e ((completeAutomaton A e).res a x) ∈ Mv.group hMv
    rw [← completeEval_res]
    exact (Mv.group_isSelfSimilar hMv).res_mem hx a
  obtain ⟨hinvK, heK⟩ := resClosed_addSubgroup_invMatrix_and_e A he K hKne hKres
  have h1step : ∀ y : Fin m → ℤ, ∀ a : Fin 2, (completeAutomaton A e).res a y ∈ K → y ∈ K := by
    intro y a hres_y
    rcases Int.even_or_odd (y 0) with hy0 | hy0
    · have hyz : A.halfMul y ∈ K := by
        rcases fin2_eq_zero_or_one a with rfl | rfl
        · rwa [completeAutomaton_res_zero_even A e y hy0] at hres_y
        · rwa [completeAutomaton_res_one_even A e y hy0] at hres_y
      rw [← A.invMatrix_mulVec_halfMul hy0]
      exact hinvK _ hyz
    · rcases fin2_eq_zero_or_one a with rfl | rfl
      · rw [completeAutomaton_res_zero_odd A e y hy0] at hres_y
        have hsub : y - e ∈ K := by
          have hyev : Even ((y - e) 0) := hy0.sub_odd he
          rw [← A.invMatrix_mulVec_halfMul hyev]
          exact hinvK _ hres_y
        have : y = (y - e) + e := by abel
        rw [this]
        exact K.add_mem hsub heK
      · rw [completeAutomaton_res_one_odd A e y hy0] at hres_y
        have hadd : y + e ∈ K := by
          have hyev : Even ((y + e) 0) := hy0.add_odd he
          rw [← A.invMatrix_mulVec_halfMul hyev]
          exact hinvK _ hres_y
        have : y = (y + e) - e := by abel
        rw [this]
        exact K.sub_mem hadd heK
  have hwK : w ∈ K :=
    (completeAutomaton A e).reachable_induction (P := fun z ↦ z ∈ K → w ∈ K) id
      (fun t ih a hres_t ↦ ih (h1step t a hres_t)) hreach hvK
  have hclK : ∀ s ∈ (completeAutomaton A e).resClosure w, s ∈ K := by
    intro s hs
    rw [MealyAutomaton.mem_resClosure_iff] at hs
    exact (completeAutomaton A e).reachable_induction hwK (fun t ht a ↦ hKres a t ht) hs
  rw [MealyAutomaton.group_eq_closure, Subgroup.closure_le]
  rintro _ ⟨s, rfl⟩
  rw [resClosureAutomaton_eval]
  exact hclK s.1 s.2

/-- **Theorem 1** (`main.tex:476-478`): For any nontrivial invertible Mealy automaton `M` whose
group lies inside `G(C(A, e))` (for any odd `e ∈ ℤ^m`), `G(P(A)) ≤ G(M)`. In particular, every
state of the principal automaton `P(A)` belongs to `G(M)`. -/
theorem theorem_one {S : Type*} (M : MealyAutomaton S) (hM : M.IsInvertible)
    (hne : ¬ M.IsTrivial hM) (A : HalfIntCompanion m) (e : Fin m → ℤ) (he : Odd (e 0))
    (hle : M.group hM ≤ (completeAutomaton A e).group (completeAutomaton_isInvertible A e)) :
    (principalAutomaton A).group (principalAutomaton_isInvertible A) ≤ M.group hM := by
  let K : AddSubgroup (Fin m → ℤ) :=
    { carrier := {w : Fin m → ℤ | completeEval A e w ∈ M.group hM}
      zero_mem' := by
        change completeEval A e 0 ∈ M.group hM
        rw [completeEval_zero]
        exact (M.group hM).one_mem
      add_mem' := fun {x y} hx hy ↦ by
        change completeEval A e (x + y) ∈ M.group hM
        rw [completeEval_add A he x y]
        exact (M.group hM).mul_mem hx hy
      neg_mem' := fun {x} hx ↦ by
        change completeEval A e (-x) ∈ M.group hM
        rw [completeEval_neg A he x]
        exact (M.group hM).inv_mem hx }
  have hKne : K ≠ ⊥ := by
    intro hbot
    apply hne
    rw [MealyAutomaton.isTrivial_iff, eq_bot_iff]
    intro f hf
    have hfrange : f ∈ Set.range (completeEval A e) := by
      rw [← completeAutomaton_group_eq_range A he]
      exact hle hf
    obtain ⟨w, rfl⟩ := hfrange
    have hwK : w ∈ K := hf
    rw [hbot] at hwK
    have hw0 : w = 0 := hwK
    rw [hw0, completeEval_zero]
    rfl
  have hKres : ∀ a : Fin 2, ∀ w ∈ K, (completeAutomaton A e).res a w ∈ K := by
    intro a w hw
    change completeEval A e ((completeAutomaton A e).res a w) ∈ M.group hM
    rw [← completeEval_res]
    exact (M.group_isSelfSimilar hM).res_mem hw a
  have heK : e ∈ K := (resClosed_addSubgroup_invMatrix_and_e A he K hKne hKres).2
  have hdelta : delta A ∈ M.group hM := by
    rw [← delta_located_at_e A he]
    exact heK
  have hneg_delta : (delta A)⁻¹ ∈ M.group hM := (M.group hM).inv_mem hdelta
  have hreach_mem : ∀ u : Fin m → ℤ, completeEval A (stdBasisOne m) u ∈ M.group hM →
      ∀ v ∈ (completeAutomaton A (stdBasisOne m)).resClosure u,
        completeEval A (stdBasisOne m) v ∈ M.group hM := by
    intro u hu v hv
    rw [MealyAutomaton.mem_resClosure_iff] at hv
    refine (completeAutomaton A (stdBasisOne m)).reachable_induction
      (P := fun v ↦ completeEval A (stdBasisOne m) v ∈ M.group hM) hu ?_ hv
    intro t ht a
    rw [← completeEval_res]
    exact (M.group_isSelfSimilar hM).res_mem ht a
  rw [MealyAutomaton.group_eq_closure, Subgroup.closure_le]
  rintro _ ⟨v, rfl⟩
  rw [principalAutomaton_eval]
  rcases v.2 with h1 | h2
  · exact hreach_mem (stdBasisOne m) hdelta v.1 h1
  · have hnd : completeEval A (stdBasisOne m) (-stdBasisOne m) ∈ M.group hM := by
      rw [completeEval_neg A (stdBasisOne_odd m)]
      exact hneg_delta
    exact hreach_mem (-stdBasisOne m) hnd v.1 h2

/-- Corollary of Theorem 1: if `M` has associated complete automaton `C(A, e)` (i.e.,
`G(M) = G(C(A, e))`), then `M` is automatically nontrivial and `G(P(A)) ≤ G(M)`. -/
theorem theorem_one_of_associated {S : Type*} (M : MealyAutomaton S) (hM : M.IsInvertible)
    (A : HalfIntCompanion m) (e : Fin m → ℤ) (he : Odd (e 0))
    (heq : M.group hM = (completeAutomaton A e).group (completeAutomaton_isInvertible A e)) :
    (principalAutomaton A).group (principalAutomaton_isInvertible A) ≤ M.group hM := by
  have hne : ¬ M.IsTrivial hM := by
    intro htriv
    rw [MealyAutomaton.isTrivial_iff, heq] at htriv
    have hmem : delta A ∈ (completeAutomaton A e).group (completeAutomaton_isInvertible A e) := by
      rw [← delta_located_at_e A he]
      exact completeEval_mem_group A e e
    rw [htriv] at hmem
    exact delta_ne_one A hmem
  exact theorem_one M hM hne A e he (le_of_eq heq)

end Papers.arxiv_1903_06997
