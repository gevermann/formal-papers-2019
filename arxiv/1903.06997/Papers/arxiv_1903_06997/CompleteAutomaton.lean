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

public import Papers.arxiv_1903_06997.HalfIntCompanion
public import Papers.arxiv_1903_06997.MealyAutomata

import Mathlib.Tactic.Abel

/-!
# The Complete Automaton `C(A, e)`

This module formalizes the complete automaton `C(A, e) = (ℤ^m, τ_{A,e})` from Section 1.2
(*The Complete Automaton*, `main.tex:345-447`) of Chris Grossack, *Extensions of Abelian Automata
Groups* (`arXiv:1903.06997`).

## Main definitions

* `Papers.arxiv_1903_06997.completeAutomaton`: the complete automaton `C(A, e) = (ℤ^m, τ_{A,e})`
  (`main.tex:356-410`).
* `Papers.arxiv_1903_06997.completeEval`: realization of states `v ∈ C(A, e)` as tree
  automorphisms `v̲ ∈ TreeAut`.
* `Papers.arxiv_1903_06997.completeEvalHom`: additive group homomorphism
  `ℤ^m →+ Additive TreeAut`.
* `Papers.arxiv_1903_06997.AutomatonLocatedAt`: predicate asserting that an invertible automaton
  is located at `v ∈ C(A, e)` (`main.tex:410-416`).
* `Papers.arxiv_1903_06997.AutomatonAnchoredAt`: predicate asserting that an automaton embeds
  via a Mealy homomorphism into `C(A, e)` with some state mapped to `v` (`main.tex:791-792`).

## Main results

* `Papers.arxiv_1903_06997.completeEval_add` and
  `Papers.arxiv_1903_06997.completeEval_injective`: `v ↦ v̲` embeds `ℤ^m` faithfully as
  an abelian subgroup of `TreeAut`.
* `Papers.arxiv_1903_06997.residuated_hom_eval_eq`: any parity- and residuation-preserving map
  into `C(A, e)` preserves the underlying tree automorphisms.
-/

public section

namespace Papers.arxiv_1903_06997

variable {m : ℕ} [NeZero m]

/-- The complete automaton `C(A, e) = (ℤ^m, τ_{A,e})` (`main.tex:356-410`), where `e ∈ ℤ^m` is an
odd residuation vector. -/
noncomputable def completeAutomaton (A : HalfIntCompanion m) (e : Fin m → ℤ) :
    MealyAutomaton (Fin m → ℤ) where
  trans v a := by
    classical
    exact if a = 0 then
      if Even (v 0) then (A.halfMul v, 0) else (A.halfMul (v - e), 1)
    else
      if Even (v 0) then (A.halfMul v, 1) else (A.halfMul (v + e), 0)

theorem completeAutomaton_res_zero_even (A : HalfIntCompanion m) (e v : Fin m → ℤ)
    (hv : Even (v 0)) : (completeAutomaton A e).res 0 v = A.halfMul v := by
  classical
  rw [MealyAutomaton.res_eq]
  simp [completeAutomaton, hv]

theorem completeAutomaton_res_one_even (A : HalfIntCompanion m) (e v : Fin m → ℤ)
    (hv : Even (v 0)) : (completeAutomaton A e).res 1 v = A.halfMul v := by
  classical
  rw [MealyAutomaton.res_eq]
  simp [completeAutomaton, hv]

theorem completeAutomaton_res_zero_odd (A : HalfIntCompanion m) (e v : Fin m → ℤ)
    (hv : Odd (v 0)) : (completeAutomaton A e).res 0 v = A.halfMul (v - e) := by
  classical
  have hne : ¬ Even (v 0) := Int.not_even_iff_odd.mpr hv
  rw [MealyAutomaton.res_eq]
  simp [completeAutomaton, hne]

theorem completeAutomaton_res_one_odd (A : HalfIntCompanion m) (e v : Fin m → ℤ)
    (hv : Odd (v 0)) : (completeAutomaton A e).res 1 v = A.halfMul (v + e) := by
  classical
  have hne : ¬ Even (v 0) := Int.not_even_iff_odd.mpr hv
  rw [MealyAutomaton.res_eq]
  simp [completeAutomaton, hne]

theorem completeAutomaton_out_even (A : HalfIntCompanion m) (e v : Fin m → ℤ)
    (hv : Even (v 0)) (a : Fin 2) : (completeAutomaton A e).out a v = a := by
  classical
  rw [MealyAutomaton.out_eq]
  match a with
  | ⟨0, _⟩ => simp [completeAutomaton, hv]
  | ⟨1, _⟩ => simp [completeAutomaton, hv]

theorem completeAutomaton_out_odd (A : HalfIntCompanion m) (e v : Fin m → ℤ)
    (hv : Odd (v 0)) (a : Fin 2) : (completeAutomaton A e).out a v = a + 1 := by
  classical
  have hne : ¬ Even (v 0) := Int.not_even_iff_odd.mpr hv
  rw [MealyAutomaton.out_eq]
  match a with
  | ⟨0, _⟩ => simp [completeAutomaton, hne]
  | ⟨1, _⟩ => simp [completeAutomaton, hne]

theorem completeAutomaton_isInvertible (A : HalfIntCompanion m) (e : Fin m → ℤ) :
    (completeAutomaton A e).IsInvertible := by
  rw [MealyAutomaton.isInvertible_iff]
  intro v
  rcases Int.even_or_odd (v 0) with hv | hv
  · have hf : (fun a : Fin 2 ↦ (completeAutomaton A e).out a v) = id := by
      funext a; exact completeAutomaton_out_even A e v hv a
    rw [hf]
    exact Function.bijective_id
  · have hf : (fun a : Fin 2 ↦ (completeAutomaton A e).out a v) = flipIf true := by
      funext a; exact completeAutomaton_out_odd A e v hv a
    rw [hf]
    exact ⟨flipIf_injective true, fun b ↦ ⟨flipIf true b, flipIf_self true b⟩⟩

theorem completeAutomaton_stateIsOdd_iff (A : HalfIntCompanion m) (e v : Fin m → ℤ) :
    (completeAutomaton A e).stateIsOdd v = true ↔ Odd (v 0) := by
  rw [MealyAutomaton.stateIsOdd_eq_true_iff]
  rcases Int.even_or_odd (v 0) with hv | hv
  · rw [completeAutomaton_out_even A e v hv 0]
    exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h (Int.not_odd_iff_even.mpr hv)⟩
  · rw [completeAutomaton_out_odd A e v hv 0]
    exact ⟨fun _ ↦ hv, fun _ ↦ rfl⟩

/-- The tree automorphism `v̲ ∈ Aut(T_2)` computed by state `v ∈ C(A, e)`. -/
noncomputable def completeEval (A : HalfIntCompanion m) (e : Fin m → ℤ) (v : Fin m → ℤ) :
    TreeAut :=
  (completeAutomaton A e).eval (completeAutomaton_isInvertible A e) v

theorem completeAutomaton_eval_eq (A : HalfIntCompanion m) (e v : Fin m → ℤ) :
    (completeAutomaton A e).eval (completeAutomaton_isInvertible A e) v = completeEval A e v := by
  rfl

theorem completeEval_mem_group (A : HalfIntCompanion m) (e v : Fin m → ℤ) :
    completeEval A e v ∈ (completeAutomaton A e).group (completeAutomaton_isInvertible A e) :=
  (completeAutomaton A e).eval_mem_group (completeAutomaton_isInvertible A e) v

@[simp] theorem completeEval_isOdd_eq_true (A : HalfIntCompanion m) (e v : Fin m → ℤ) :
    (completeEval A e v).isOdd = true ↔ Odd (v 0) := by
  rw [completeEval, MealyAutomaton.eval_isOdd, completeAutomaton_stateIsOdd_iff]

theorem completeEval_isOdd_eq_false (A : HalfIntCompanion m) (e v : Fin m → ℤ) :
    (completeEval A e v).isOdd = false ↔ Even (v 0) := by
  rw [← Bool.not_eq_true, completeEval_isOdd_eq_true, Int.not_odd_iff_even]

@[simp] theorem completeEval_res (A : HalfIntCompanion m) (e : Fin m → ℤ) (a : Fin 2)
    (v : Fin m → ℤ) :
    (completeEval A e v).res a = completeEval A e ((completeAutomaton A e).res a v) :=
  (completeAutomaton A e).eval_res (completeAutomaton_isInvertible A e) a v

theorem completeEval_zero (A : HalfIntCompanion m) (e : Fin m → ℤ) :
    completeEval A e 0 = 1 := by
  refine TreeAut.ext_coind (fun f g ↦ f = completeEval A e 0 ∧ g = 1) ?_ ⟨rfl, rfl⟩
  rintro _ _ ⟨rfl, rfl⟩
  have h0 : Even ((0 : Fin m → ℤ) 0) := ⟨0, rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [TreeAut.isOdd_one, (completeEval_isOdd_eq_false A e 0).mpr h0]
  · exact ⟨by rw [completeEval_res, completeAutomaton_res_zero_even A e 0 h0, A.halfMul_zero],
      TreeAut.res_one 0⟩
  · exact ⟨by rw [completeEval_res, completeAutomaton_res_one_even A e 0 h0, A.halfMul_zero],
      TreeAut.res_one 1⟩

/-- The evaluation map `v ↦ v̲` on `C(A, e)` is a group homomorphism `ℤ^m → TreeAut` whenever
`e` is odd (`main.tex:393-410`). -/
theorem completeEval_add (A : HalfIntCompanion m) {e : Fin m → ℤ} (he : Odd (e 0))
    (v w : Fin m → ℤ) :
    completeEval A e (v + w) = completeEval A e v * completeEval A e w := by
  refine TreeAut.ext_coind
    (fun f g ↦ ∃ x y : Fin m → ℤ, f = completeEval A e (x + y) ∧
      g = completeEval A e x * completeEval A e y) ?_ ⟨v, w, rfl, rfl⟩
  rintro _ _ ⟨x, y, rfl, rfl⟩
  rcases Int.even_or_odd (x 0) with hx | hx <;> rcases Int.even_or_odd (y 0) with hy | hy
  · have hxy : Even ((x + y) 0) := hx.add hy
    have hxo : (completeEval A e x).isOdd = false := (completeEval_isOdd_eq_false A e x).mpr hx
    have hyo : (completeEval A e y).isOdd = false := (completeEval_isOdd_eq_false A e y).mpr hy
    have hxyo : (completeEval A e (x + y)).isOdd = false :=
      (completeEval_isOdd_eq_false A e (x + y)).mpr hxy
    refine ⟨by simp [hxo, hyo, hxyo], ?_, ?_⟩
    · refine ⟨A.halfMul x, A.halfMul y, ?_, ?_⟩
      · rw [completeEval_res, completeAutomaton_res_zero_even A e (x + y) hxy, A.halfMul_add hx hy]
      · rw [TreeAut.res_mul, TreeAut.headBit_eq_flipIf, hyo, flipIf_false, completeEval_res,
          completeEval_res, completeAutomaton_res_zero_even A e x hx,
          completeAutomaton_res_zero_even A e y hy]
    · refine ⟨A.halfMul x, A.halfMul y, ?_, ?_⟩
      · rw [completeEval_res, completeAutomaton_res_one_even A e (x + y) hxy, A.halfMul_add hx hy]
      · rw [TreeAut.res_mul, TreeAut.headBit_eq_flipIf, hyo, flipIf_false, completeEval_res,
          completeEval_res, completeAutomaton_res_one_even A e x hx,
          completeAutomaton_res_one_even A e y hy]
  · have hxy : Odd ((x + y) 0) := hx.add_odd hy
    have hye_sub : Even ((y - e) 0) := hy.sub_odd he
    have hye_add : Even ((y + e) 0) := hy.add_odd he
    have hxo : (completeEval A e x).isOdd = false := (completeEval_isOdd_eq_false A e x).mpr hx
    have hyo : (completeEval A e y).isOdd = true := (completeEval_isOdd_eq_true A e y).mpr hy
    have hxyo : (completeEval A e (x + y)).isOdd = true :=
      (completeEval_isOdd_eq_true A e (x + y)).mpr hxy
    refine ⟨by simp [hxo, hyo, hxyo], ?_, ?_⟩
    · refine ⟨A.halfMul x, A.halfMul (y - e), ?_, ?_⟩
      · rw [completeEval_res, completeAutomaton_res_zero_odd A e (x + y) hxy,
          show x + y - e = x + (y - e) by abel, A.halfMul_add hx hye_sub]
      · rw [TreeAut.res_mul, TreeAut.headBit_eq_flipIf, hyo, flipIf_true, Fin.zero_add,
          completeEval_res, completeEval_res, completeAutomaton_res_one_even A e x hx,
          completeAutomaton_res_zero_odd A e y hy]
    · refine ⟨A.halfMul x, A.halfMul (y + e), ?_, ?_⟩
      · rw [completeEval_res, completeAutomaton_res_one_odd A e (x + y) hxy,
          show x + y + e = x + (y + e) by abel, A.halfMul_add hx hye_add]
      · have h11 : (1 : Fin 2) + 1 = 0 := by decide
        rw [TreeAut.res_mul, TreeAut.headBit_eq_flipIf, hyo, flipIf_true, h11, completeEval_res,
          completeEval_res, completeAutomaton_res_zero_even A e x hx,
          completeAutomaton_res_one_odd A e y hy]
  · have hxy : Odd ((x + y) 0) := hx.add_even hy
    have hxe_sub : Even ((x - e) 0) := hx.sub_odd he
    have hxe_add : Even ((x + e) 0) := hx.add_odd he
    have hxo : (completeEval A e x).isOdd = true := (completeEval_isOdd_eq_true A e x).mpr hx
    have hyo : (completeEval A e y).isOdd = false := (completeEval_isOdd_eq_false A e y).mpr hy
    have hxyo : (completeEval A e (x + y)).isOdd = true :=
      (completeEval_isOdd_eq_true A e (x + y)).mpr hxy
    refine ⟨by simp [hxo, hyo, hxyo], ?_, ?_⟩
    · refine ⟨A.halfMul (x - e), A.halfMul y, ?_, ?_⟩
      · rw [completeEval_res, completeAutomaton_res_zero_odd A e (x + y) hxy,
          show x + y - e = (x - e) + y by abel, A.halfMul_add hxe_sub hy]
      · rw [TreeAut.res_mul, TreeAut.headBit_eq_flipIf, hyo, flipIf_false, completeEval_res,
          completeEval_res, completeAutomaton_res_zero_odd A e x hx,
          completeAutomaton_res_zero_even A e y hy]
    · refine ⟨A.halfMul (x + e), A.halfMul y, ?_, ?_⟩
      · rw [completeEval_res, completeAutomaton_res_one_odd A e (x + y) hxy,
          show x + y + e = (x + e) + y by abel, A.halfMul_add hxe_add hy]
      · rw [TreeAut.res_mul, TreeAut.headBit_eq_flipIf, hyo, flipIf_false, completeEval_res,
          completeEval_res, completeAutomaton_res_one_odd A e x hx,
          completeAutomaton_res_one_even A e y hy]
  · have hxy : Even ((x + y) 0) := hx.add_odd hy
    have hxe_add : Even ((x + e) 0) := hx.add_odd he
    have hye_sub : Even ((y - e) 0) := hy.sub_odd he
    have hxe_sub : Even ((x - e) 0) := hx.sub_odd he
    have hye_add : Even ((y + e) 0) := hy.add_odd he
    have hxo : (completeEval A e x).isOdd = true := (completeEval_isOdd_eq_true A e x).mpr hx
    have hyo : (completeEval A e y).isOdd = true := (completeEval_isOdd_eq_true A e y).mpr hy
    have hxyo : (completeEval A e (x + y)).isOdd = false :=
      (completeEval_isOdd_eq_false A e (x + y)).mpr hxy
    refine ⟨by simp [hxo, hyo, hxyo], ?_, ?_⟩
    · refine ⟨A.halfMul (x + e), A.halfMul (y - e), ?_, ?_⟩
      · rw [completeEval_res, completeAutomaton_res_zero_even A e (x + y) hxy,
          show x + y = (x + e) + (y - e) by abel, A.halfMul_add hxe_add hye_sub]
      · rw [TreeAut.res_mul, TreeAut.headBit_eq_flipIf, hyo, flipIf_true, Fin.zero_add,
          completeEval_res, completeEval_res, completeAutomaton_res_one_odd A e x hx,
          completeAutomaton_res_zero_odd A e y hy]
    · refine ⟨A.halfMul (x - e), A.halfMul (y + e), ?_, ?_⟩
      · rw [completeEval_res, completeAutomaton_res_one_even A e (x + y) hxy,
          show x + y = (x - e) + (y + e) by abel, A.halfMul_add hxe_sub hye_add]
      · have h11 : (1 : Fin 2) + 1 = 0 := by decide
        rw [TreeAut.res_mul, TreeAut.headBit_eq_flipIf, hyo, flipIf_true, h11, completeEval_res,
          completeEval_res, completeAutomaton_res_zero_odd A e x hx,
          completeAutomaton_res_one_odd A e y hy]

theorem completeEval_neg (A : HalfIntCompanion m) {e : Fin m → ℤ} (he : Odd (e 0))
    (v : Fin m → ℤ) :
    completeEval A e (-v) = (completeEval A e v)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← completeEval_add A he (-v) v, neg_add_cancel, completeEval_zero]

theorem completeEval_sub (A : HalfIntCompanion m) {e : Fin m → ℤ} (he : Odd (e 0))
    (v w : Fin m → ℤ) :
    completeEval A e (v - w) = completeEval A e v * (completeEval A e w)⁻¹ := by
  rw [sub_eq_add_neg, completeEval_add A he v (-w), completeEval_neg A he w]

/-- Every state of `C(A, e)` computes a distinct tree automorphism (`main.tex:410-427`). -/
theorem completeEval_injective (A : HalfIntCompanion m) {e : Fin m → ℤ} (he : Odd (e 0)) :
    Function.Injective (completeEval A e) := by
  intro v w hvw
  suffices h0 : ∀ u : Fin m → ℤ, completeEval A e u = 1 → u = 0 by
    have hsub : completeEval A e (v - w) = 1 := by
      rw [completeEval_sub A he v w, hvw, mul_inv_cancel]
    exact sub_eq_zero.mp (h0 (v - w) hsub)
  intro u hu
  have hdvd : ∀ k : ℕ, ∃ y : Fin m → ℤ,
      A.vecEquivQuot u = A.quotX ^ k * A.vecEquivQuot y ∧ completeEval A e y = 1 := by
    intro k
    induction k with
    | zero => exact ⟨u, by simp, hu⟩
    | succ k ih =>
      obtain ⟨y, hyq, hy1⟩ := ih
      have hyv : Even (y 0) := by
        rw [← completeEval_isOdd_eq_false A e y, hy1, TreeAut.isOdd_one]
      refine ⟨A.halfMul y, ?_, ?_⟩
      · rw [hyq, pow_succ, mul_assoc, A.quotX_mul_vecEquivQuot_halfMul hyv]
      · have hr := congrArg (TreeAut.res 0) hy1
        rw [completeEval_res, completeAutomaton_res_zero_even A e y hyv, TreeAut.res_one] at hr
        exact hr
  have hqx : A.vecEquivQuot u = 0 :=
    A.eq_zero_of_forall_quotX_pow_dvd fun k ↦ by
      obtain ⟨y, hy, _⟩ := hdvd k
      exact ⟨A.vecEquivQuot y, hy⟩
  exact A.vecEquivQuot.injective (by simpa only [map_zero] using hqx)

/-- The complete automaton group `G(C(A, e))` equals the range of `completeEval A e`. -/
theorem completeAutomaton_group_eq_range (A : HalfIntCompanion m) {e : Fin m → ℤ}
    (he : Odd (e 0)) :
    ((completeAutomaton A e).group (completeAutomaton_isInvertible A e) : Set TreeAut) =
      Set.range (completeEval A e) := by
  ext f
  constructor
  · intro hf
    rw [SetLike.mem_coe, MealyAutomaton.group_eq_closure] at hf
    refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hf
    · rintro _ ⟨v, rfl⟩; exact ⟨v, rfl⟩
    · exact ⟨0, completeEval_zero A e⟩
    · rintro _ _ _ _ ⟨v, rfl⟩ ⟨w, rfl⟩
      exact ⟨v + w, completeEval_add A he v w⟩
    · rintro _ _ ⟨v, rfl⟩
      exact ⟨-v, completeEval_neg A he v⟩
  · rintro ⟨v, rfl⟩
    exact (completeAutomaton A e).eval_mem_group (completeAutomaton_isInvertible A e) v

/-- `C(A, e)` is an abelian Mealy automaton. -/
theorem completeAutomaton_isAbelian (A : HalfIntCompanion m) {e : Fin m → ℤ} (he : Odd (e 0)) :
    (completeAutomaton A e).IsAbelian (completeAutomaton_isInvertible A e) := by
  rw [MealyAutomaton.isAbelian_iff]
  intro f hf g hg
  have hf' : f ∈ Set.range (completeEval A e) := by
    rw [← completeAutomaton_group_eq_range A he]; exact hf
  have hg' : g ∈ Set.range (completeEval A e) := by
    rw [← completeAutomaton_group_eq_range A he]; exact hg
  obtain ⟨v, rfl⟩ := hf'
  obtain ⟨w, rfl⟩ := hg'
  rw [← completeEval_add A he v w, add_comm, completeEval_add A he w v]

/-- Group homomorphism `ℤ^m →+ Additive TreeAut` realizing `C(A, e)`. -/
noncomputable def completeEvalHom (A : HalfIntCompanion m) {e : Fin m → ℤ} (he : Odd (e 0)) :
    (Fin m → ℤ) →+ Additive TreeAut where
  toFun v := Additive.ofMul (completeEval A e v)
  map_zero' := by simp [completeEval_zero]
  map_add' v w := by
    change Additive.ofMul (completeEval A e (v + w)) =
      Additive.ofMul (completeEval A e v * completeEval A e w)
    rw [completeEval_add A he v w]

@[simp] theorem completeEvalHom_apply (A : HalfIntCompanion m) {e : Fin m → ℤ} (he : Odd (e 0))
    (v : Fin m → ℤ) :
    completeEvalHom A he v = Additive.ofMul (completeEval A e v) := by
  rfl

/-- Any parity- and residuation-preserving map `ψ` from a self-similar subgroup `G ≤ TreeAut`
into `C(A, e)` automatically satisfies `completeEval A e (ψ f) = f` (`main.tex:674-677`). -/
theorem residuated_hom_eval_eq (A : HalfIntCompanion m) (e : Fin m → ℤ)
    {G : Subgroup TreeAut} (hss : MealyAutomaton.IsSelfSimilar G)
    (ψ : TreeAut → (Fin m → ℤ))
    (hodd : ∀ f ∈ G, (completeAutomaton A e).stateIsOdd (ψ f) = f.isOdd)
    (hres : ∀ f ∈ G, ∀ a : Fin 2, (completeAutomaton A e).res a (ψ f) = ψ (f.res a))
    {f : TreeAut} (hf : f ∈ G) :
    completeEval A e (ψ f) = f := by
  refine TreeAut.ext_coind
    (fun x y ↦ ∃ g ∈ G, x = completeEval A e (ψ g) ∧ y = g) ?_ ⟨f, hf, rfl, rfl⟩
  rintro x y ⟨g, hg, hx, hy⟩
  rw [hx, hy]
  refine ⟨?_, ?_, ?_⟩
  · rw [completeEval, MealyAutomaton.eval_isOdd, hodd g hg]
  · refine ⟨g.res 0, hss.res_mem hg 0, ?_, rfl⟩
    rw [completeEval_res, hres g hg 0]
  · refine ⟨g.res 1, hss.res_mem hg 1, ?_, rfl⟩
    rw [completeEval_res, hres g hg 1]

/-- An invertible Mealy automaton `M` is *located at* `v ∈ C(A, e)` iff `G(M) = G(C(A, e))` and
the states of `M` realize precisely the residuation closure `A_v ⊆ C(A, e)`
(`main.tex:410-416`). -/
def AutomatonLocatedAt {S : Type*} (M : MealyAutomaton S) (hM : M.IsInvertible)
    (A : HalfIntCompanion m) (e v : Fin m → ℤ) : Prop :=
  M.group hM = (completeAutomaton A e).group (completeAutomaton_isInvertible A e) ∧
    Set.range (M.eval hM) = completeEval A e '' (completeAutomaton A e).resClosure v

theorem automatonLocatedAt_iff {S : Type*} (M : MealyAutomaton S) (hM : M.IsInvertible)
    (A : HalfIntCompanion m) (e v : Fin m → ℤ) :
    AutomatonLocatedAt M hM A e v ↔
      M.group hM = (completeAutomaton A e).group (completeAutomaton_isInvertible A e) ∧
        Set.range (M.eval hM) = completeEval A e '' (completeAutomaton A e).resClosure v :=
  Iff.rfl

/-- A weaker notion of subautomaton embedding anchored at `v ∈ C(A, e)` (`main.tex:791-792`):
there is a Mealy homomorphism `φ : M → C(A, e)` sending some state `s` of `M` to `v`. -/
def AutomatonAnchoredAt {S : Type*} (M : MealyAutomaton S) (A : HalfIntCompanion m)
    (e v : Fin m → ℤ) : Prop :=
  ∃ (φ : MealyHom M (completeAutomaton A e)) (s : S), φ s = v

theorem automatonAnchoredAt_iff {S : Type*} (M : MealyAutomaton S) (A : HalfIntCompanion m)
    (e v : Fin m → ℤ) :
    AutomatonAnchoredAt M A e v ↔
      ∃ (φ : MealyHom M (completeAutomaton A e)) (s : S), φ s = v :=
  Iff.rfl

/-- If `M` is located at `v ∈ C(A, e)` and `e` is odd, then `M` embeds into `C(A, e)` with some
state anchored at `v`. -/
theorem AutomatonLocatedAt.anchoredAt {S : Type*} {M : MealyAutomaton S} {hM : M.IsInvertible}
    {A : HalfIntCompanion m} {e v : Fin m → ℤ} (he : Odd (e 0))
    (hloc : AutomatonLocatedAt M hM A e v) :
    AutomatonAnchoredAt M A e v := by
  classical
  have hrange : ∀ s : S, ∃ w : Fin m → ℤ, completeEval A e w = M.eval hM s := by
    intro s
    have hs : M.eval hM s ∈ Set.range (M.eval hM) := ⟨s, rfl⟩
    rw [hloc.2] at hs
    obtain ⟨w, _, hw⟩ := hs
    exact ⟨w, hw⟩
  let f : S → (Fin m → ℤ) := fun s ↦ (hrange s).choose
  have hf : ∀ s : S, completeEval A e (f s) = M.eval hM s := fun s ↦ (hrange s).choose_spec
  let hφ : MealyHom M (completeAutomaton A e) :=
    { toFun := f
      map_res := fun a s ↦ by
        apply completeEval_injective A he
        rw [← completeEval_res, hf s, MealyAutomaton.eval_res, hf (M.res a s)]
      map_out := fun a s ↦ by
        rw [M.out_eq_flipIf hM s a,
          (completeAutomaton A e).out_eq_flipIf (completeAutomaton_isInvertible A e) (f s) a]
        have hodd : (completeAutomaton A e).stateIsOdd (f s) = M.stateIsOdd s := by
          rw [← MealyAutomaton.eval_isOdd (completeAutomaton A e)
            (completeAutomaton_isInvertible A e) (f s), ← completeEval, hf s,
            MealyAutomaton.eval_isOdd]
        rw [hodd] }
  have hvmem : completeEval A e v ∈ Set.range (M.eval hM) := by
    rw [hloc.2]
    exact ⟨v, (completeAutomaton A e).mem_resClosure_self v, rfl⟩
  obtain ⟨s, hs⟩ := hvmem
  refine ⟨hφ, s, ?_⟩
  apply completeEval_injective A he
  rw [show hφ s = f s from rfl, hf s, hs]

end Papers.arxiv_1903_06997
