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

public import Papers.arxiv_1903_06997.PrincipalAutomaton

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Worked Paper Examples (`Fig. 1`, `Fig. 2`, `A_2^3`, and `P(A)`)

This module formalizes all concrete automata examples in Chris Grossack, *Extensions of Abelian
Automata Groups* (`arXiv:1903.06997`):

* **Figure 1** (`main.tex:90-115`, `main.tex:317-319`): the 2-state lamplighter automaton
  `(α, β)` and the proof that it is non-abelian.
* **Figure 2, Section 1.4, and Section 3.1** (`main.tex:140-290`, `main.tex:536-640`,
  `main.tex:809-847`): the 3-state abelian automaton `A_2^3`, its word action `f̲(0110) = 1100`,
  its half-integral companion matrix `A = [[-1, 1], [-1/2, 0]]`, its location at
  `e₁ ∈ (3 + 2x)⁻¹ · G = C(A, (3, 2))` via the cycle equation `e = A⁻²(A² - I)e₁ = (3, 2)`,
  the identity `f - f₁ = δ`, and the exact 7-state principal automaton `P(A)`.

## Main definitions

* `Papers.arxiv_1903_06997.LamplighterState` and
  `Papers.arxiv_1903_06997.lamplighterAutomaton`: the 2-state automaton of Figure 1.
* `Papers.arxiv_1903_06997.A32State` and `Papers.arxiv_1903_06997.a32Automaton`: the
  3-state abelian automaton `A_2^3` of Figure 2 and Sections 1.4 and 3.1.
* `Papers.arxiv_1903_06997.companionA32`: the `HalfIntCompanion 2` with `g = (1, 2)` and
  `A = [[-1, 1], [-1/2, 0]]`.

## Main results

* `Papers.arxiv_1903_06997.lamplighterAutomaton_not_isAbelian`: Figure 1 is not abelian.
* `Papers.arxiv_1903_06997.a32_evalWord_0110`: Figure 2 word computation `f̲(0110) = 1100`.
* `Papers.arxiv_1903_06997.a32_located_at_e1`: `A_2^3` is located at `e₁ ∈ C(A, (3, 2))`.
* `Papers.arxiv_1903_06997.a32_cycle_eq`: `A⁻² (A² - I) e₁ = (3, 2)` (`main.tex:842-844`).
* `Papers.arxiv_1903_06997.a32_f_sub_f1_eq_delta`: `f̲ · f₁̲⁻¹ = δ` (`main.tex:620-630`).
* `Papers.arxiv_1903_06997.companionA32_principalStates_eq`: exact 7-state classification of
  `P(A)` (`main.tex:568-634`).
-/

public section

namespace Papers.arxiv_1903_06997

open Polynomial

private theorem fin2_eq_zero_or_one (a : Fin 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> simp

/-! ### Figure 1: The 2-state lamplighter automaton -/

/-- State set `{α, β}` of the lamplighter automaton in Figure 1 (`main.tex:90-115`). -/
inductive LamplighterState : Type
  | alpha
  | beta
  deriving DecidableEq, Repr

/-- The 2-state lamplighter automaton of Figure 1 (`main.tex:90-115`). -/
def lamplighterAutomaton : MealyAutomaton LamplighterState where
  trans
    | .alpha, ⟨0, _⟩ => (.beta, 1)
    | .alpha, ⟨1, _⟩ => (.alpha, 0)
    | .beta, ⟨0, _⟩ => (.beta, 0)
    | .beta, ⟨1, _⟩ => (.alpha, 1)

theorem lamplighterAutomaton_isInvertible : lamplighterAutomaton.IsInvertible := by
  rw [MealyAutomaton.isInvertible_iff]
  intro s
  cases s with
  | alpha =>
    refine ⟨fun a b h ↦ ?_, fun b ↦ ?_⟩
    · rcases fin2_eq_zero_or_one a with rfl | rfl <;>
        rcases fin2_eq_zero_or_one b with rfl | rfl <;>
        simp_all [MealyAutomaton.out_eq, lamplighterAutomaton]
    · rcases fin2_eq_zero_or_one b with rfl | rfl
      · exact ⟨1, by dsimp only; rw [MealyAutomaton.out_eq]; rfl⟩
      · exact ⟨0, by dsimp only; rw [MealyAutomaton.out_eq]; rfl⟩
  | beta =>
    refine ⟨fun a b h ↦ ?_, fun b ↦ ?_⟩
    · rcases fin2_eq_zero_or_one a with rfl | rfl <;>
        rcases fin2_eq_zero_or_one b with rfl | rfl <;>
        simp_all [MealyAutomaton.out_eq, lamplighterAutomaton]
    · rcases fin2_eq_zero_or_one b with rfl | rfl
      · exact ⟨0, by dsimp only; rw [MealyAutomaton.out_eq]; rfl⟩
      · exact ⟨1, by dsimp only; rw [MealyAutomaton.out_eq]; rfl⟩

/-- Figure 1 is non-abelian because its even state `β` has distinct residuals `∂₀ β = β ≠ α = ∂₁ β`
(`main.tex:317-319`). -/
theorem lamplighterAutomaton_not_isAbelian :
    ¬ lamplighterAutomaton.IsAbelian lamplighterAutomaton_isInvertible := by
  intro hab
  have hα_odd : lamplighterAutomaton.stateIsOdd .alpha = true := by
    rw [MealyAutomaton.stateIsOdd_eq_true_iff, MealyAutomaton.out_eq]
    rfl
  have hβ_even : lamplighterAutomaton.stateIsOdd .beta = false := by
    rw [← Bool.not_eq_true, MealyAutomaton.stateIsOdd_eq_true_iff, MealyAutomaton.out_eq]
    decide
  have hβ_mem : lamplighterAutomaton.eval lamplighterAutomaton_isInvertible .beta ∈
      lamplighterAutomaton.group lamplighterAutomaton_isInvertible :=
    lamplighterAutomaton.eval_mem_group lamplighterAutomaton_isInvertible .beta
  have hres_eq := ((lamplighterAutomaton.isAbelian_iff_sutner
    lamplighterAutomaton_isInvertible ⟨.alpha, hα_odd⟩).mp hab).1 _ hβ_mem
    (by rw [MealyAutomaton.eval_isOdd, hβ_even])
  have hodd := congrArg TreeAut.isOdd hres_eq
  rw [MealyAutomaton.eval_res, MealyAutomaton.eval_res, MealyAutomaton.eval_isOdd,
    MealyAutomaton.eval_isOdd] at hodd
  have h0 : lamplighterAutomaton.res 0 .beta = .beta := by rw [MealyAutomaton.res_eq]; rfl
  have h1 : lamplighterAutomaton.res 1 .beta = .alpha := by rw [MealyAutomaton.res_eq]; rfl
  rw [h0, h1, hα_odd, hβ_even] at hodd
  exact Bool.false_ne_true hodd.symm

/-! ### Figure 2, Section 1.4, and Section 3.1: The automaton `A_2^3` and `P(A)` -/

/-- State set `{f, f₀, f₁}` of the 3-state automaton `A_2^3` (`main.tex:140-290`,
`main.tex:537-562`, `main.tex:810-830`). -/
inductive A32State : Type
  | f
  | f0
  | f1
  deriving DecidableEq, Repr

/-- The 3-state abelian automaton `A_2^3` (`main.tex:537-562`). -/
def a32Automaton : MealyAutomaton A32State where
  trans
    | .f, ⟨0, _⟩ => (.f0, 1)
    | .f, ⟨1, _⟩ => (.f1, 0)
    | .f0, a => (.f, a)
    | .f1, a => (.f0, a)

theorem a32Automaton_isInvertible : a32Automaton.IsInvertible := by
  rw [MealyAutomaton.isInvertible_iff]
  intro s
  cases s with
  | f =>
    refine ⟨fun a b h ↦ ?_, fun b ↦ ?_⟩
    · rcases fin2_eq_zero_or_one a with rfl | rfl <;>
        rcases fin2_eq_zero_or_one b with rfl | rfl <;>
        simp_all [MealyAutomaton.out_eq, a32Automaton]
    · rcases fin2_eq_zero_or_one b with rfl | rfl
      · exact ⟨1, by dsimp only; rw [MealyAutomaton.out_eq]; rfl⟩
      · exact ⟨0, by dsimp only; rw [MealyAutomaton.out_eq]; rfl⟩
  | f0 =>
    refine ⟨fun a b h ↦ ?_, fun b ↦ ⟨b, by dsimp only; rw [MealyAutomaton.out_eq]; rfl⟩⟩
    dsimp only at h
    rw [MealyAutomaton.out_eq, MealyAutomaton.out_eq] at h
    exact h
  | f1 =>
    refine ⟨fun a b h ↦ ?_, fun b ↦ ⟨b, by dsimp only; rw [MealyAutomaton.out_eq]; rfl⟩⟩
    dsimp only at h
    rw [MealyAutomaton.out_eq, MealyAutomaton.out_eq] at h
    exact h

/-- Figure 2 (`main.tex:140-290`): explicit word computation `f̲(0110) = 1100`. -/
theorem a32_evalWord_0110 :
    a32Automaton.evalWord .f [0, 1, 1, 0] = [1, 1, 0, 0] := by
  simp only [MealyAutomaton.evalWord_cons, MealyAutomaton.evalWord_nil, MealyAutomaton.out_eq,
    MealyAutomaton.res_eq]
  rfl

private theorem chiPoly_a32_eq :
    chiPoly (![1, 2] : Fin 2 → ℤ) = X ^ 2 + X + C (1 / 2 : ℚ) := by
  rw [chiPoly_eq]
  rw [Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Fin.val_zero, pow_zero, mul_one, Fin.val_one, pow_one, Int.cast_one, Int.cast_ofNat]
  have hhalf : C (1 / 2 : ℚ) * (1 + C (2 : ℚ) * X) = C (1 / 2 : ℚ) + X := by
    rw [mul_add, mul_one, ← mul_assoc, ← map_mul]
    norm_num
  rw [map_one, hhalf]
  ring

private theorem irreducible_chi_a32 : Irreducible (chiPoly (![1, 2] : Fin 2 → ℤ)) := by
  rw [chiPoly_a32_eq]
  set p : ℚ[X] := X ^ 2 + X + C (1 / 2 : ℚ)
  have hp_deg : p.natDegree = 2 := by
    have h1 : (X ^ 2 + X : ℚ[X]).natDegree = 2 := by
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
      · exact Polynomial.natDegree_X_pow 2
      · rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]; omega
    rw [show p = (X ^ 2 + X) + C (1 / 2 : ℚ) from rfl,
      Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · exact h1
    · rw [Polynomial.natDegree_C, h1]; omega
  have hp_ne : p ≠ 0 := by
    intro h
    rw [h, Polynomial.natDegree_zero] at hp_deg
    omega
  have hp_nu : ¬ IsUnit p := by
    intro hu
    have := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  refine ⟨hp_nu, fun a b hab ↦ ?_⟩
  have ha0 : a ≠ 0 := fun h ↦ hp_ne (by rw [hab, h, zero_mul])
  have hb0 : b ≠ 0 := fun h ↦ hp_ne (by rw [hab, h, mul_zero])
  have hsum : a.natDegree + b.natDegree = 2 := by
    rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hp_deg]
  have hno_deg1 : ∀ q : ℚ[X], q ∣ p → q.natDegree ≠ 1 := by
    intro q hq hd1
    have hroot : ∃ r : ℚ, q.eval r = 0 := by
      set c₁ : ℚ := q.leadingCoeff
      set c₀ : ℚ := q.coeff 0
      have hlc : c₁ ≠ 0 :=
        Polynomial.leadingCoeff_ne_zero.mpr
          (fun h ↦ by rw [h, Polynomial.natDegree_zero] at hd1; omega)
      refine ⟨-c₀ / c₁, ?_⟩
      have hqeq : q = C c₁ * X + C c₀ := by
        ext k
        rw [Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
        rcases k with _ | _ | k
        · simp [c₀]
        · simp [c₁, Polynomial.leadingCoeff, hd1]
        · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, add_zero]
          have hgt : q.natDegree < k + 2 := by omega
          exact Polynomial.coeff_eq_zero_of_natDegree_lt hgt
      rw [hqeq, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        Polynomial.eval_C]
      field_simp [hlc]
      ring
    obtain ⟨r, hr⟩ := hroot
    obtain ⟨s, hs⟩ := hq
    have hpr : p.eval r = 0 := by rw [hs, Polynomial.eval_mul, hr, zero_mul]
    have hquad : r ^ 2 + r + 1 / 2 = 0 := by
      simpa [p] using hpr
    nlinarith [sq_nonneg (r + 1 / 2)]
  by_cases ha : a.natDegree = 0
  · left
    exact Polynomial.isUnit_iff_degree_eq_zero.mpr
      ((Polynomial.degree_eq_natDegree ha0).trans (by rw [ha]; rfl))
  · by_cases hb : b.natDegree = 0
    · right
      exact Polynomial.isUnit_iff_degree_eq_zero.mpr
        ((Polynomial.degree_eq_natDegree hb0).trans (by rw [hb]; rfl))
    · exfalso
      have ha1 : a.natDegree = 1 := by omega
      exact hno_deg1 a ⟨b, hab⟩ ha1

/-- The half-integral companion matrix `A = [[-1, 1], [-1/2, 0]]` of `A_2^3`
(`main.tex:619`, `main.tex:836`). -/
noncomputable def companionA32 : HalfIntCompanion 2 where
  g := ![1, 2]
  g0_sq := by decide
  irreducible_chi := irreducible_chi_a32

theorem companionA32_toMatrix :
    companionA32.toMatrix = Matrix.of ![![(-1 : ℚ), 1], ![-1 / 2, 0]] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [HalfIntCompanion.toMatrix_apply, companionA32]

theorem companionA32_invMatrix :
    companionA32.invMatrix = Matrix.of ![![(0 : ℤ), -2], ![1, -2]] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [HalfIntCompanion.invMatrix_apply, companionA32]

/-- The cycle equation of Section 3.1 (`main.tex:838-844`):
`e = A⁻² (A² - I) e₁ = (3, 2)`. -/
theorem a32_cycle_eq :
    ((companionA32.invMatrix.map (Int.castRingHom ℚ)) ^ 2 *
      (companionA32.toMatrix ^ 2 - 1)).mulVec (fun i ↦ (stdBasisOne 2 i : ℚ)) =
      ![(3 : ℚ), 2] := by
  rw [companionA32_toMatrix, companionA32_invMatrix]
  ext i
  fin_cases i <;>
    simp [pow_two, Matrix.mul_apply, Matrix.mulVec, dotProduct,
      Matrix.sub_apply, Matrix.one_apply] <;> norm_num

/-- Explicit embedding `A_2^3 → C(A, (3, 2))` sending `f ↦ (1, 0)`, `f₀ ↦ (0, 1)`,
`f₁ ↦ (-2, -2)` (`main.tex:621-629`, `main.tex:844-846`). -/
noncomputable def a32Embed : MealyHom a32Automaton (completeAutomaton companionA32 ![3, 2]) where
  toFun
    | .f => ![1, 0]
    | .f0 => ![0, 1]
    | .f1 => ![-2, -2]
  map_res a s := by
    have hhalf_m2m2 : companionA32.halfMul ![-2, -2] = ![0, 1] := by
      ext i; fin_cases i <;> simp [HalfIntCompanion.halfMul_apply, companionA32]
    have hhalf_42 : companionA32.halfMul ![4, 2] = ![-2, -2] := by
      ext i; fin_cases i <;> simp [HalfIntCompanion.halfMul_apply, companionA32]
    have hhalf_01 : companionA32.halfMul ![0, 1] = ![1, 0] := by
      ext i; fin_cases i <;> simp [HalfIntCompanion.halfMul_apply, companionA32]
    cases s with
    | f =>
      have hf_odd : Odd ((![1, 0] : Fin 2 → ℤ) 0) := ⟨0, by decide⟩
      rcases fin2_eq_zero_or_one a with rfl | rfl
      · have hr : a32Automaton.res 0 .f = .f0 := by rw [MealyAutomaton.res_eq]; rfl
        rw [hr, completeAutomaton_res_zero_odd companionA32 ![3, 2] ![1, 0] hf_odd]
        have hsub : (![1, 0] : Fin 2 → ℤ) - ![3, 2] = ![-2, -2] := by ext i; fin_cases i <;> decide
        rw [hsub, hhalf_m2m2]
      · have hr : a32Automaton.res 1 .f = .f1 := by rw [MealyAutomaton.res_eq]; rfl
        rw [hr, completeAutomaton_res_one_odd companionA32 ![3, 2] ![1, 0] hf_odd]
        have hadd : (![1, 0] : Fin 2 → ℤ) + ![3, 2] = ![4, 2] := by ext i; fin_cases i <;> decide
        rw [hadd, hhalf_42]
    | f0 =>
      have hf0_ev : Even ((![0, 1] : Fin 2 → ℤ) 0) := ⟨0, by decide⟩
      rcases fin2_eq_zero_or_one a with rfl | rfl
      · have hr : a32Automaton.res 0 .f0 = .f := by rw [MealyAutomaton.res_eq]; rfl
        rw [hr, completeAutomaton_res_zero_even companionA32 ![3, 2] ![0, 1] hf0_ev, hhalf_01]
      · have hr : a32Automaton.res 1 .f0 = .f := by rw [MealyAutomaton.res_eq]; rfl
        rw [hr, completeAutomaton_res_one_even companionA32 ![3, 2] ![0, 1] hf0_ev, hhalf_01]
    | f1 =>
      have hf1_ev : Even ((![-2, -2] : Fin 2 → ℤ) 0) := ⟨-1, by decide⟩
      rcases fin2_eq_zero_or_one a with rfl | rfl
      · have hr : a32Automaton.res 0 .f1 = .f0 := by rw [MealyAutomaton.res_eq]; rfl
        rw [hr, completeAutomaton_res_zero_even companionA32 ![3, 2] ![-2, -2] hf1_ev, hhalf_m2m2]
      · have hr : a32Automaton.res 1 .f1 = .f0 := by rw [MealyAutomaton.res_eq]; rfl
        rw [hr, completeAutomaton_res_one_even companionA32 ![3, 2] ![-2, -2] hf1_ev, hhalf_m2m2]
  map_out a s := by
    cases s with
    | f =>
      have hf_odd : Odd ((![1, 0] : Fin 2 → ℤ) 0) := ⟨0, by decide⟩
      rcases fin2_eq_zero_or_one a with rfl | rfl
      · rw [completeAutomaton_out_odd companionA32 ![3, 2] ![1, 0] hf_odd, MealyAutomaton.out_eq]
        rfl
      · rw [completeAutomaton_out_odd companionA32 ![3, 2] ![1, 0] hf_odd, MealyAutomaton.out_eq]
        rfl
    | f0 =>
      have hf0_ev : Even ((![0, 1] : Fin 2 → ℤ) 0) := ⟨0, by decide⟩
      rw [completeAutomaton_out_even companionA32 ![3, 2] ![0, 1] hf0_ev, MealyAutomaton.out_eq]
      rfl
    | f1 =>
      have hf1_ev : Even ((![-2, -2] : Fin 2 → ℤ) 0) := ⟨-1, by decide⟩
      rw [completeAutomaton_out_even companionA32 ![3, 2] ![-2, -2] hf1_ev, MealyAutomaton.out_eq]
      rfl

/-- `A_2^3` is located at `e₁ = (1, 0)` in `C(A, (3, 2)) = (3 + 2x)⁻¹ · G`
(`main.tex:621-622`, `main.tex:844-846`). -/
theorem a32_located_at_e1 :
    AutomatonLocatedAt a32Automaton a32Automaton_isInvertible companionA32 ![3, 2]
      (stdBasisOne 2) := by
  have he : Odd ((![3, 2] : Fin 2 → ℤ) 0) := ⟨1, by decide⟩
  have he1_eq : stdBasisOne 2 = ![1, 0] := by ext i; fin_cases i <;> decide
  have heval : ∀ s : A32State,
      a32Automaton.eval a32Automaton_isInvertible s =
        completeEval companionA32 ![3, 2] (a32Embed s) := fun s ↦ by
    rw [← completeAutomaton_eval_eq]
    exact (a32Embed.eval_eq a32Automaton_isInvertible
      (completeAutomaton_isInvertible companionA32 ![3, 2]) s).symm
  have hres_f0 : (completeAutomaton companionA32 ![3, 2]).res 0 ![1, 0] = ![0, 1] := by
    have h := a32Embed.map_res 0 .f
    have hr : a32Automaton.res 0 .f = .f0 := by rw [MealyAutomaton.res_eq]; rfl
    rw [hr] at h
    exact h.symm
  have hres_f1 : (completeAutomaton companionA32 ![3, 2]).res 1 ![1, 0] = ![-2, -2] := by
    have h := a32Embed.map_res 1 .f
    have hr : a32Automaton.res 1 .f = .f1 := by rw [MealyAutomaton.res_eq]; rfl
    rw [hr] at h
    exact h.symm
  have hres_01 : ∀ a : Fin 2, (completeAutomaton companionA32 ![3, 2]).res a ![0, 1] = ![1, 0] := by
    intro a
    have h := a32Embed.map_res a .f0
    have hr : a32Automaton.res a .f0 = .f := by rw [MealyAutomaton.res_eq]; rfl
    rw [hr] at h
    exact h.symm
  have hres_m2 : ∀ a : Fin 2,
      (completeAutomaton companionA32 ![3, 2]).res a ![-2, -2] = ![0, 1] := by
    intro a
    have h := a32Embed.map_res a .f1
    have hr : a32Automaton.res a .f1 = .f0 := by rw [MealyAutomaton.res_eq]; rfl
    rw [hr] at h
    exact h.symm
  have hcl : (completeAutomaton companionA32 ![3, 2]).resClosure ![1, 0] =
      {![1, 0], ![0, 1], ![-2, -2]} := by
    ext v
    rw [MealyAutomaton.mem_resClosure_iff]
    constructor
    · intro h
      refine (completeAutomaton companionA32 ![3, 2]).reachable_induction
        (P := fun x ↦ x ∈ ({![1, 0], ![0, 1], ![-2, -2]} : Set (Fin 2 → ℤ)))
        (Or.inl rfl) ?_ h
      intro t ht a
      rcases ht with rfl | rfl | rfl
      · rcases fin2_eq_zero_or_one a with rfl | rfl
        · rw [hres_f0]; exact Or.inr (Or.inl rfl)
        · rw [hres_f1]; exact Or.inr (Or.inr rfl)
      · rw [hres_01 a]; exact Or.inl rfl
      · rw [hres_m2 a]; exact Or.inr (Or.inl rfl)
    · rintro (rfl | rfl | rfl)
      · exact (completeAutomaton companionA32 ![3, 2]).reachable_refl _
      · have hr := (completeAutomaton companionA32 ![3, 2]).reachable_step 0 ![1, 0]
        rwa [hres_f0] at hr
      · have hr := (completeAutomaton companionA32 ![3, 2]).reachable_step 1 ![1, 0]
        rwa [hres_f1] at hr
  rw [automatonLocatedAt_iff]
  constructor
  · refine le_antisymm ?_ ?_
    · rw [MealyAutomaton.group_eq_closure, Subgroup.closure_le]
      rintro _ ⟨s, rfl⟩
      rw [heval s]
      exact completeEval_mem_group companionA32 ![3, 2] (a32Embed s)
    · rw [MealyAutomaton.group_eq_closure, Subgroup.closure_le]
      rintro _ ⟨v, rfl⟩
      rw [completeAutomaton_eval_eq]
      have hv : v = v 0 • ![1, 0] + v 1 • ![0, 1] := by
        ext i; fin_cases i <;> simp
      have h10 : completeEval companionA32 ![3, 2] ![1, 0] ∈
          a32Automaton.group a32Automaton_isInvertible := by
        rw [← show a32Embed .f = ![1, 0] from rfl, ← heval .f]
        exact a32Automaton.eval_mem_group a32Automaton_isInvertible .f
      have h01 : completeEval companionA32 ![3, 2] ![0, 1] ∈
          a32Automaton.group a32Automaton_isInvertible := by
        rw [← show a32Embed .f0 = ![0, 1] from rfl, ← heval .f0]
        exact a32Automaton.eval_mem_group a32Automaton_isInvertible .f0
      have hzpow : ∀ (k : ℤ) (w : Fin 2 → ℤ),
          completeEval companionA32 ![3, 2] w ∈ a32Automaton.group a32Automaton_isInvertible →
          completeEval companionA32 ![3, 2] (k • w) ∈
            a32Automaton.group a32Automaton_isInvertible := by
        intro k w hw
        have hhom := map_zsmul (completeEvalHom companionA32 he) k w
        simp only [completeEvalHom_apply] at hhom
        have heq : completeEval companionA32 ![3, 2] (k • w) =
            (completeEval companionA32 ![3, 2] w) ^ k :=
          congrArg Additive.toMul hhom
        rw [heq]
        exact (a32Automaton.group a32Automaton_isInvertible).zpow_mem hw k
      rw [hv, completeEval_add companionA32 he]
      exact (a32Automaton.group a32Automaton_isInvertible).mul_mem
        (hzpow (v 0) ![1, 0] h10) (hzpow (v 1) ![0, 1] h01)
  · rw [he1_eq, hcl]
    ext g
    constructor
    · rintro ⟨s, rfl⟩
      rw [heval s]
      cases s with
      | f => exact ⟨![1, 0], Or.inl rfl, rfl⟩
      | f0 => exact ⟨![0, 1], Or.inr (Or.inl rfl), rfl⟩
      | f1 => exact ⟨![-2, -2], Or.inr (Or.inr rfl), rfl⟩
    · rintro ⟨v, (rfl | rfl | rfl), rfl⟩
      · exact ⟨.f, heval .f⟩
      · exact ⟨.f0, heval .f0⟩
      · exact ⟨.f1, heval .f1⟩

/-- In `A_2^3`, `f - f₁ = δ` (located at `(3, 2) ∈ C(A, (3, 2))`, `main.tex:620-630`). -/
theorem a32_f_sub_f1_eq_delta :
    a32Automaton.eval a32Automaton_isInvertible .f *
      (a32Automaton.eval a32Automaton_isInvertible .f1)⁻¹ = delta companionA32 := by
  have he : Odd ((![3, 2] : Fin 2 → ℤ) 0) := ⟨1, by decide⟩
  have hf : a32Automaton.eval a32Automaton_isInvertible .f =
      completeEval companionA32 ![3, 2] ![1, 0] := by
    rw [← completeAutomaton_eval_eq]
    exact (a32Embed.eval_eq a32Automaton_isInvertible
      (completeAutomaton_isInvertible companionA32 ![3, 2]) .f).symm
  have hf1 : a32Automaton.eval a32Automaton_isInvertible .f1 =
      completeEval companionA32 ![3, 2] ![-2, -2] := by
    rw [← completeAutomaton_eval_eq]
    exact (a32Embed.eval_eq a32Automaton_isInvertible
      (completeAutomaton_isInvertible companionA32 ![3, 2]) .f1).symm
  have hsub : (![1, 0] : Fin 2 → ℤ) - ![-2, -2] = ![3, 2] := by ext i; fin_cases i <;> decide
  rw [hf, hf1, ← completeEval_sub companionA32 he, hsub, delta_located_at_e companionA32 he]

/-- Exact 7-state classification of the principal machine `P(A)` for `A = [[-1, 1], [-1/2, 0]]`,
verifying both `P(A) = A_{e₁}` and that all 6 nonzero states form a single strongly connected
component (`main.tex:568-634`). -/
theorem companionA32_principalStates_eq :
    principalStates companionA32 =
      {![0, 0], ![1, 0], ![-2, -1], ![1, 1], ![-1, -1], ![-1, 0], ![2, 1]} ∧
    principalStates companionA32 =
      (completeAutomaton companionA32 (stdBasisOne 2)).resClosure (stdBasisOne 2) := by
  have he1 : stdBasisOne 2 = ![1, 0] := by ext i; fin_cases i <;> decide
  have hne1 : -stdBasisOne 2 = ![-1, 0] := by ext i; fin_cases i <;> decide
  have h00_0 : (completeAutomaton companionA32 (stdBasisOne 2)).res 0 ![0, 0] = ![0, 0] := by
    rw [completeAutomaton_res_zero_even companionA32 _ ![0, 0] ⟨0, by decide⟩]
    ext i; fin_cases i <;> simp [HalfIntCompanion.halfMul_apply, companionA32]
  have h00_1 : (completeAutomaton companionA32 (stdBasisOne 2)).res 1 ![0, 0] = ![0, 0] := by
    rw [completeAutomaton_res_one_even companionA32 _ ![0, 0] ⟨0, by decide⟩]
    ext i; fin_cases i <;> simp [HalfIntCompanion.halfMul_apply, companionA32]
  have h10_0 : (completeAutomaton companionA32 (stdBasisOne 2)).res 0 ![1, 0] = ![0, 0] := by
    rw [completeAutomaton_res_zero_odd companionA32 _ ![1, 0] ⟨0, by decide⟩, he1]
    ext i; fin_cases i <;> simp [HalfIntCompanion.halfMul_apply, companionA32]
  have h10_1 : (completeAutomaton companionA32 (stdBasisOne 2)).res 1 ![1, 0] = ![-2, -1] := by
    rw [completeAutomaton_res_one_odd companionA32 _ ![1, 0] ⟨0, by decide⟩, he1]
    ext i; fin_cases i <;> simp [HalfIntCompanion.halfMul_apply, companionA32]
  have hm21_0 : (completeAutomaton companionA32 (stdBasisOne 2)).res 0 ![-2, -1] = ![1, 1] := by
    rw [completeAutomaton_res_zero_even companionA32 _ ![-2, -1] ⟨-1, by decide⟩]
    ext i; fin_cases i <;> simp [HalfIntCompanion.halfMul_apply, companionA32]
  have hm21_1 : (completeAutomaton companionA32 (stdBasisOne 2)).res 1 ![-2, -1] = ![1, 1] := by
    rw [completeAutomaton_res_one_even companionA32 _ ![-2, -1] ⟨-1, by decide⟩]
    ext i; fin_cases i <;> simp [HalfIntCompanion.halfMul_apply, companionA32]
  have h11_0 : (completeAutomaton companionA32 (stdBasisOne 2)).res 0 ![1, 1] = ![1, 0] := by
    rw [completeAutomaton_res_zero_odd companionA32 _ ![1, 1] ⟨0, by decide⟩, he1]
    ext i; fin_cases i <;> simp [HalfIntCompanion.halfMul_apply, companionA32]
  have h11_1 : (completeAutomaton companionA32 (stdBasisOne 2)).res 1 ![1, 1] = ![-1, -1] := by
    rw [completeAutomaton_res_one_odd companionA32 _ ![1, 1] ⟨0, by decide⟩, he1]
    ext i; fin_cases i <;> simp [HalfIntCompanion.halfMul_apply, companionA32]
  have hm11_0 : (completeAutomaton companionA32 (stdBasisOne 2)).res 0 ![-1, -1] = ![1, 1] := by
    rw [completeAutomaton_res_zero_odd companionA32 _ ![-1, -1] ⟨-1, by decide⟩, he1]
    ext i; fin_cases i <;> simp [HalfIntCompanion.halfMul_apply, companionA32]
  have hm11_1 : (completeAutomaton companionA32 (stdBasisOne 2)).res 1 ![-1, -1] = ![-1, 0] := by
    rw [completeAutomaton_res_one_odd companionA32 _ ![-1, -1] ⟨-1, by decide⟩, he1]
    ext i; fin_cases i <;> simp [HalfIntCompanion.halfMul_apply, companionA32]
  have hm10_0 : (completeAutomaton companionA32 (stdBasisOne 2)).res 0 ![-1, 0] = ![2, 1] := by
    rw [completeAutomaton_res_zero_odd companionA32 _ ![-1, 0] ⟨-1, by decide⟩, he1]
    ext i; fin_cases i <;> simp [HalfIntCompanion.halfMul_apply, companionA32]
  have hm10_1 : (completeAutomaton companionA32 (stdBasisOne 2)).res 1 ![-1, 0] = ![0, 0] := by
    rw [completeAutomaton_res_one_odd companionA32 _ ![-1, 0] ⟨-1, by decide⟩, he1]
    ext i; fin_cases i <;> simp [HalfIntCompanion.halfMul_apply, companionA32]
  have h21_0 : (completeAutomaton companionA32 (stdBasisOne 2)).res 0 ![2, 1] = ![-1, -1] := by
    rw [completeAutomaton_res_zero_even companionA32 _ ![2, 1] ⟨1, by decide⟩]
    ext i; fin_cases i <;> simp [HalfIntCompanion.halfMul_apply, companionA32]
  have h21_1 : (completeAutomaton companionA32 (stdBasisOne 2)).res 1 ![2, 1] = ![-1, -1] := by
    rw [completeAutomaton_res_one_even companionA32 _ ![2, 1] ⟨1, by decide⟩]
    ext i; fin_cases i <;> simp [HalfIntCompanion.halfMul_apply, companionA32]
  set C := completeAutomaton companionA32 (stdBasisOne 2)
  set S : Set (Fin 2 → ℤ) :=
    {![0, 0], ![1, 0], ![-2, -1], ![1, 1], ![-1, -1], ![-1, 0], ![2, 1]}
  have hstep : ∀ (x y : Fin 2 → ℤ) (a : Fin 2), C.res a x = y → C.Reachable x y := by
    intro x y a h; have hr := C.reachable_step a x; rwa [h] at hr
  have r10_00 : C.Reachable ![1, 0] ![0, 0] := hstep _ _ 0 h10_0
  have r10_m21 : C.Reachable ![1, 0] ![-2, -1] := hstep _ _ 1 h10_1
  have r10_11 : C.Reachable ![1, 0] ![1, 1] := C.reachable_trans r10_m21 (hstep _ _ 0 hm21_0)
  have r10_m11 : C.Reachable ![1, 0] ![-1, -1] := C.reachable_trans r10_11 (hstep _ _ 1 h11_1)
  have r10_m10 : C.Reachable ![1, 0] ![-1, 0] := C.reachable_trans r10_m11 (hstep _ _ 1 hm11_1)
  have r10_21 : C.Reachable ![1, 0] ![2, 1] := C.reachable_trans r10_m10 (hstep _ _ 0 hm10_0)
  have hS_closed : ∀ t ∈ S, ∀ a : Fin 2, C.res a t ∈ S := by
    intro t ht a
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases fin2_eq_zero_or_one a with rfl | rfl
    · rw [h00_0]; exact Or.inl rfl
    · rw [h00_1]; exact Or.inl rfl
    · rw [h10_0]; exact Or.inl rfl
    · rw [h10_1]; exact Or.inr (Or.inr (Or.inl rfl))
    · rw [hm21_0]; exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · rw [hm21_1]; exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · rw [h11_0]; exact Or.inr (Or.inl rfl)
    · rw [h11_1]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · rw [hm11_0]; exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · rw [hm11_1]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    · rw [hm10_0]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
    · rw [hm10_1]; exact Or.inl rfl
    · rw [h21_0]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · rw [h21_1]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have hcl_e1 : C.resClosure (stdBasisOne 2) = S := by
    ext v
    rw [MealyAutomaton.mem_resClosure_iff, he1]
    constructor
    · intro h
      exact C.reachable_induction (P := fun x ↦ x ∈ S) (Or.inr (Or.inl rfl)) hS_closed h
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact r10_00
      · exact C.reachable_refl _
      · exact r10_m21
      · exact r10_11
      · exact r10_m11
      · exact r10_m10
      · exact r10_21
  have hP_eq : principalStates companionA32 = C.resClosure (stdBasisOne 2) := by
    ext v
    rw [mem_principalStates_iff]
    constructor
    · rintro (h | h)
      · exact h
      · rw [MealyAutomaton.mem_resClosure_iff] at h ⊢
        rw [he1]
        rw [hne1] at h
        exact C.reachable_trans r10_m10 h
    · exact Or.inl
  exact ⟨hP_eq.trans hcl_e1, hP_eq⟩

end Papers.arxiv_1903_06997
