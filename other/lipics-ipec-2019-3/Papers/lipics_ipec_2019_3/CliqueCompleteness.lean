module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Bläser and Christian Engels,
   "Parameterized Valiant's Classes", lipics-ipec-2019-3, DOI:
   https://doi.org/10.4230/LIPIcs.IPEC.2019.3. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_ipec_2019_3.CliqueAndRper
public import Papers.lipics_ipec_2019_3.OracleLinearComb
import CslibFrontier.Computability.Circuit.Unfolding
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.List.OfFn

/-!
# Section 7: `VW[1]`-Completeness of `Clique` under `≤_c^{fpt}`

Formalizes Section 7 of Bläser (IPEC 2019): the parameterized clique family `(Clique_{n, k})` is
`VW[1]`-complete under fpt-c-reductions (`≤_c^{fpt}`) over every commutative ring `K` (without any
characteristic or division assumption):
- `cliqueFamily_isVWHardC`: every `g ∈ VW[1]` fpt-c-reduces to `cliqueFamily K`, proved via
  formula unfolding of weft-1 constant-depth circuits into sums of products of weft-0 subformulas
  followed by a division-free interval-profile encoding into `K'`-partite weighted cliques.
- `cliqueFamily_isVWCompleteC`: `IsVWCompleteC 1 (cliqueFamily K)`.
-/

public section

namespace Papers.lipics_ipec_2019_3

open Cslib Cslib.Circuits Cslib.Circuits.Arithmetic MvPolynomial

universe u

/-! ### Weft-1 formula normal form and weft-0 evaluation circuits -/

section WeftOneNormalForm

variable {K : Type u} [CommSemiring K]

private noncomputable def formulaPoly {m : ℕ} (F : Formula (unboundedArithSignature K) m) :
    MvPolynomial (Fin m) K :=
  F.eval (unboundedArithInterpWith (K := K) C) X

private theorem list_sum_flatMap {α β R : Type*} [AddCommMonoid R] (l : List α)
    (f : α → List β) (g : β → R) :
    ((l.flatMap f).map g).sum = (l.map fun a => ((f a).map g).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

private theorem list_sum_mul_left {R : Type*} [Semiring R] (a : R) (l : List R) :
    a * l.sum = (l.map (a * ·)).sum := by
  induction l with
  | nil => simp
  | cons b l ih => simp [mul_add, ih]

private theorem list_sum_mul_right {R : Type*} [Semiring R] (l : List R) (a : R) :
    l.sum * a = (l.map (· * a)).sum := by
  induction l with
  | nil => simp
  | cons b l ih => simp [add_mul, ih]

omit [CommSemiring K] in
/-- Every gate in an unbounded circuit `c` has fan-in at most `unboundedSize c`. -/
private theorem circuit_fanInAtMost_unboundedSize {m p : ℕ}
    (c : Circuit (unboundedArithSignature K) m p) :
    c.FanInAtMost (unboundedSize c) := by
  have hprog : ∀ {g : ℕ} (prog : Program (unboundedArithSignature K) m g) (B : ℕ),
      (∑ idx : Fin g, ((prog.lines idx).op.arity + 1)) ≤ B → prog.FanInAtMost B := by
    intro g prog
    induction prog with
    | empty => intro _ _; trivial
    | gate prog line ih =>
      intro B hB
      rw [Fin.sum_univ_castSucc] at hB
      simp only [Program.lines_gate_castSucc, Program.lines_gate_last] at hB
      refine ⟨ih B (Nat.le_trans (Nat.le_add_right _ _) hB), ?_⟩
      change line.op.arity ≤ B
      have h1 : line.op.arity + 1 ≤ B := Nat.le_trans (Nat.le_add_left _ _) hB
      omega
  exact hprog c.program (unboundedSize c) le_rfl

omit [CommSemiring K] in
/-- A weft-0 formula has fan-in at most `2` at every gate. -/
private theorem fanInAtMost_two_of_weft_zero {m : ℕ}
    {F : Formula (unboundedArithSignature K) m}
    (hw : F.depthWith (largeGateCost (unboundedArithSignature K)) = 0) :
    F.FanInAtMost 2 := by
  induction F with
  | input _ => trivial
  | gate op args ih =>
    simp only [Formula.depthWith_gate] at hw
    have hcost0 : largeGateCost (unboundedArithSignature K) op = 0 :=
      Nat.eq_zero_of_add_eq_zero_left hw
    have hsup0 : (Finset.univ.sup fun j =>
        (args j).depthWith (largeGateCost (unboundedArithSignature K))) = 0 :=
      Nat.eq_zero_of_add_eq_zero_right hw
    have harity : (unboundedArithSignature K).Arity op ≤ 2 := by
      unfold largeGateCost at hcost0
      by_contra hgt
      have : 2 < (unboundedArithSignature K).Arity op := by omega
      simp [this] at hcost0
    refine ⟨harity, fun j => ih j ?_⟩
    have hle := Finset.le_sup (f := fun j =>
      (args j).depthWith (largeGateCost (unboundedArithSignature K))) (Finset.mem_univ j)
    omega

/-- Normal form for weft-1 formulas: every formula `F` of weft `≤ 1` and fan-in `≤ M` equals a
sum of at most `(M + 2) ^ (2 ^ F.depth)` products, each of at most `2 ^ F.depth * (M + 1)` weft-0
subformulas of depth `≤ F.depth`. -/
private theorem exists_weftOne_sum_prod {m M : ℕ}
    (F : Formula (unboundedArithSignature K) m)
    (hw : F.depthWith (largeGateCost (unboundedArithSignature K)) ≤ 1)
    (hf : F.FanInAtMost M) :
    ∃ terms : List (List (Formula (unboundedArithSignature K) m)),
      (terms.map fun t => (t.map formulaPoly).prod).sum = formulaPoly F ∧
      terms.length ≤ (M + 2) ^ (2 ^ F.depth) ∧
      ∀ t ∈ terms, t.length ≤ 2 ^ F.depth * (M + 1) ∧
        ∀ ψ ∈ t, ψ.FanInAtMost 2 ∧ ψ.depth ≤ F.depth := by
  induction F with
  | input i =>
    refine ⟨[[.input i]], by simp [formulaPoly], ?_, ?_⟩
    · simp only [List.length_singleton, Formula.depth_input, pow_zero, pow_one]; omega
    · intro t ht
      simp only [List.mem_singleton] at ht; subst ht
      refine ⟨by simp, fun ψ hψ => ?_⟩
      simp only [List.mem_singleton] at hψ; subst hψ
      exact ⟨trivial, le_rfl⟩
  | gate op args ih =>
    have hFdepth : ∀ j, (args j).depth + 1 ≤ (Formula.gate op args).depth := fun j => by
      simp only [Formula.depth_gate]
      exact Nat.add_le_add_right
        (Finset.le_sup (f := fun j => (args j).depth) (Finset.mem_univ j)) 1
    set D := Finset.univ.sup fun j => (args j).depth with hD_def
    have hdepth_eq : (Formula.gate op args).depth = D + 1 := rfl
    have hw_gate : (Finset.univ.sup fun j =>
        (args j).depthWith (largeGateCost (unboundedArithSignature K))) +
        largeGateCost (unboundedArithSignature K) op ≤ 1 := by
      simpa only [Formula.depthWith_gate] using hw
    obtain ⟨hopM, hargsM⟩ := hf
    cases op with
    | const a =>
      refine ⟨[[Formula.gate (σ := unboundedArithSignature K) (.const a) args]],
        by simp [formulaPoly], ?_, ?_⟩
      · simp only [List.length_singleton]
        exact Nat.one_le_pow _ _ (by omega)
      · intro t ht
        simp only [List.mem_singleton] at ht; subst ht
        refine ⟨?_, fun ψ hψ => ?_⟩
        · simp only [List.length_singleton]
          rw [hdepth_eq]
          have h1 : 1 ≤ 2 ^ (D + 1) := Nat.one_le_pow _ _ (by omega)
          nlinarith
        · simp only [List.mem_singleton] at hψ; subst hψ
          exact ⟨⟨by change 0 ≤ 2; omega, fun j => j.elim0⟩, le_rfl⟩
    | add r =>
      by_cases hr : r ≤ 2
      · have hchild : ∀ j : Fin r, ∃ terms : List (List (Formula (unboundedArithSignature K) m)),
            (terms.map fun t => (t.map formulaPoly).prod).sum = formulaPoly (args j) ∧
            terms.length ≤ (M + 2) ^ (2 ^ (args j).depth) ∧
            ∀ t ∈ terms, t.length ≤ 2 ^ (args j).depth * (M + 1) ∧
              ∀ ψ ∈ t, ψ.FanInAtMost 2 ∧ ψ.depth ≤ (args j).depth := fun j =>
          ih j (le_trans (Finset.le_sup (f := fun j =>
            (args j).depthWith (largeGateCost (unboundedArithSignature K))) (Finset.mem_univ j))
            (by omega)) (hargsM j)
        choose cterms hcEval hcLen hcMem using hchild
        let terms := (List.finRange r).flatMap cterms
        refine ⟨terms, ?_, ?_, ?_⟩
        · dsimp only [terms]
          rw [list_sum_flatMap]
          simp only [formulaPoly, Formula.eval_gate, unboundedArithInterpWith_add]
          rw [← Fin.sum_univ_def]
          exact Finset.sum_congr rfl fun j _ => hcEval j
        · have hlen_flat : terms.length = ∑ j : Fin r, (cterms j).length := by
            simp only [terms, List.length_flatMap, Fin.sum_univ_def]
          rw [hlen_flat, hdepth_eq, pow_succ, mul_two, pow_add]
          calc ∑ j : Fin r, (cterms j).length
              ≤ ∑ j : Fin r, (M + 2) ^ (2 ^ D) := Finset.sum_le_sum fun j _ =>
                (hcLen j).trans (Nat.pow_le_pow_right (by omega)
                  (Nat.pow_le_pow_right (by omega)
                    (Finset.le_sup (f := fun j => (args j).depth) (Finset.mem_univ j))))
            _ = r * (M + 2) ^ (2 ^ D) := by simp
            _ ≤ (M + 2) ^ (2 ^ D) * (M + 2) ^ (2 ^ D) := by
                have h2le : r ≤ (M + 2) ^ (2 ^ D) := by
                  have h1 : 1 ≤ 2 ^ D := Nat.one_le_pow _ _ (by omega)
                  calc r ≤ M + 2 := by omega
                    _ = (M + 2) ^ 1 := (pow_one _).symm
                    _ ≤ (M + 2) ^ (2 ^ D) := Nat.pow_le_pow_right (by omega) h1
                exact Nat.mul_le_mul_right _ h2le
        · intro t ht
          simp only [terms, List.mem_flatMap, List.mem_finRange, true_and] at ht
          obtain ⟨j, htj⟩ := ht
          obtain ⟨htlen, htψ⟩ := hcMem j t htj
          have hdj : (args j).depth ≤ D + 1 := by
            have := Finset.le_sup (f := fun j => (args j).depth) (Finset.mem_univ j); omega
          rw [hdepth_eq]
          refine ⟨htlen.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hdj)),
            fun ψ hψ => ?_⟩
          exact ⟨(htψ ψ hψ).1, (htψ ψ hψ).2.trans hdj⟩
      · have hcost1 : largeGateCost (unboundedArithSignature K) (UnboundedArithOp.add r) = 1 := by
          unfold largeGateCost
          change (if 2 < r then 1 else 0) = 1
          simp [show 2 < r by omega]
        let terms : List (List (Formula (unboundedArithSignature K) m)) :=
          (List.finRange r).map fun j => [args j]
        refine ⟨terms, ?_, ?_, ?_⟩
        · simp only [terms, List.map_map, Function.comp_def, List.map_singleton,
            List.prod_singleton, formulaPoly, Formula.eval_gate, unboundedArithInterpWith_add]
          rw [← Fin.sum_univ_def]
        · simp only [terms, List.length_map, List.length_finRange]
          rw [hdepth_eq]
          have hrM : r ≤ M := hopM
          have h1 : 1 ≤ 2 ^ (D + 1) := Nat.one_le_pow _ _ (by omega)
          calc r ≤ M + 2 := by omega
            _ = (M + 2) ^ 1 := (pow_one _).symm
            _ ≤ (M + 2) ^ (2 ^ (D + 1)) := Nat.pow_le_pow_right (by omega) h1
        · intro t ht
          simp only [terms, List.mem_map, List.mem_finRange, true_and] at ht
          obtain ⟨j, rfl⟩ := ht
          have hwj : (args j).depthWith (largeGateCost (unboundedArithSignature K)) = 0 := by
            have hle := Finset.le_sup (f := fun j =>
              (args j).depthWith (largeGateCost (unboundedArithSignature K))) (Finset.mem_univ j)
            omega
          refine ⟨?_, fun ψ hψ => ?_⟩
          · simp only [List.length_singleton]
            rw [hdepth_eq]
            have h1 : 1 ≤ 2 ^ (D + 1) := Nat.one_le_pow _ _ (by omega)
            nlinarith
          · simp only [List.mem_singleton] at hψ; subst hψ
            exact ⟨fanInAtMost_two_of_weft_zero hwj, by have := hFdepth j; omega⟩
    | mul r =>
      by_cases hr : r ≤ 2
      · have hr012 : r = 0 ∨ r = 1 ∨ r = 2 := by omega
        rcases hr012 with rfl | rfl | rfl
        · refine ⟨[[]], by simp [formulaPoly], ?_, ?_⟩
          · simp only [List.length_singleton]; exact Nat.one_le_pow _ _ (by omega)
          · intro t ht
            simp only [List.mem_singleton] at ht; subst ht
            exact ⟨by simp, fun _ h => nomatch h⟩
        · have hw0 : (args 0).depthWith (largeGateCost (unboundedArithSignature K)) ≤ 1 :=
            le_trans (Finset.le_sup (f := fun j =>
              (args j).depthWith (largeGateCost (unboundedArithSignature K))) (Finset.mem_univ 0))
              (by omega)
          obtain ⟨terms, hEval, hLen, hMem⟩ := ih 0 hw0 (hargsM 0)
          have hd0 : (args 0).depth ≤ D + 1 := by
            have := Finset.le_sup (f := fun j => (args j).depth) (Finset.mem_univ 0); omega
          rw [hdepth_eq]
          refine ⟨terms, ?_, hLen.trans (Nat.pow_le_pow_right (by omega)
            (Nat.pow_le_pow_right (by omega) hd0)), fun t ht => ?_⟩
          · simpa [formulaPoly] using hEval
          · obtain ⟨htl, htψ⟩ := hMem t ht
            exact ⟨htl.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hd0)),
              fun ψ hψ => ⟨(htψ ψ hψ).1, (htψ ψ hψ).2.trans hd0⟩⟩
        · have hwj : ∀ j : Fin 2,
              (args j).depthWith (largeGateCost (unboundedArithSignature K)) ≤ 1 := fun j =>
            le_trans (Finset.le_sup (f := fun j =>
              (args j).depthWith (largeGateCost (unboundedArithSignature K))) (Finset.mem_univ j))
              (by omega)
          obtain ⟨t0, hEval0, hLen0, hMem0⟩ := ih 0 (hwj 0) (hargsM 0)
          obtain ⟨t1, hEval1, hLen1, hMem1⟩ := ih 1 (hwj 1) (hargsM 1)
          let terms := t0.flatMap fun a => t1.map fun b => a ++ b
          refine ⟨terms, ?_, ?_, ?_⟩
          · have hdist : (terms.map fun t => (t.map formulaPoly).prod).sum =
                ((t0.map fun a => (a.map formulaPoly).prod).sum) *
                ((t1.map fun b => (b.map formulaPoly).prod).sum) := by
              dsimp only [terms]
              rw [list_sum_flatMap, list_sum_mul_right, List.map_map]
              congr 1
              refine List.map_congr_left fun a _ => ?_
              simp only [Function.comp_def, List.map_map, List.map_append, List.prod_append]
              rw [list_sum_mul_left, List.map_map]
              rfl
            rw [hdist, hEval0, hEval1]
            simp [formulaPoly, Fin.prod_univ_two]
          · have hlen : terms.length = t0.length * t1.length := by
              simp [terms, List.length_flatMap]
            rw [hlen, hdepth_eq, pow_succ, mul_two, pow_add]
            have hle0 : (args 0).depth ≤ D :=
              Finset.le_sup (f := fun j => (args j).depth) (Finset.mem_univ 0)
            have hle1 : (args 1).depth ≤ D :=
              Finset.le_sup (f := fun j => (args j).depth) (Finset.mem_univ 1)
            exact Nat.mul_le_mul
              (hLen0.trans (Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by omega) hle0)))
              (hLen1.trans (Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by omega) hle1)))
          · intro t ht
            simp only [terms, List.mem_flatMap, List.mem_map] at ht
            obtain ⟨a, ha, b, hb, rfl⟩ := ht
            obtain ⟨haLen, haψ⟩ := hMem0 a ha
            obtain ⟨hbLen, hbψ⟩ := hMem1 b hb
            have hle0 : (args 0).depth ≤ D :=
              Finset.le_sup (f := fun j => (args j).depth) (Finset.mem_univ 0)
            have hle1 : (args 1).depth ≤ D :=
              Finset.le_sup (f := fun j => (args j).depth) (Finset.mem_univ 1)
            refine ⟨?_, fun ψ hψ => ?_⟩
            · rw [List.length_append, hdepth_eq, pow_succ, mul_two, add_mul]
              exact Nat.add_le_add
                (haLen.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hle0)))
                (hbLen.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hle1)))
            · rcases List.mem_append.mp hψ with h | h
              · exact ⟨(haψ ψ h).1, (haψ ψ h).2.trans (by omega)⟩
              · exact ⟨(hbψ ψ h).1, (hbψ ψ h).2.trans (by omega)⟩
      · have hcost1 : largeGateCost (unboundedArithSignature K) (UnboundedArithOp.mul r) = 1 := by
          unfold largeGateCost
          change (if 2 < r then 1 else 0) = 1
          simp [show 2 < r by omega]
        let terms : List (List (Formula (unboundedArithSignature K) m)) := [List.ofFn args]
        refine ⟨terms, ?_, ?_, ?_⟩
        · simp only [terms, List.map_singleton, List.sum_singleton, List.map_ofFn,
            Function.comp_def, formulaPoly, Formula.eval_gate, unboundedArithInterpWith_mul]
          rw [List.prod_ofFn]
        · simp only [terms, List.length_singleton]
          exact Nat.one_le_pow _ _ (by omega)
        · intro t ht
          simp only [terms, List.mem_singleton] at ht; subst ht
          refine ⟨?_, fun ψ hψ => ?_⟩
          · rw [List.length_ofFn, hdepth_eq]
            have hrM : r ≤ M := hopM
            have h1 : 1 ≤ 2 ^ (D + 1) := Nat.one_le_pow _ _ (by omega)
            nlinarith
          · rw [List.mem_ofFn] at hψ
            obtain ⟨j, rfl⟩ := hψ
            have hwj : (args j).depthWith (largeGateCost (unboundedArithSignature K)) = 0 := by
              have hle := Finset.le_sup (f := fun j =>
                (args j).depthWith (largeGateCost (unboundedArithSignature K))) (Finset.mem_univ j)
              omega
            exact ⟨fanInAtMost_two_of_weft_zero hwj, by have := hFdepth j; omega⟩

/-- The list of `Y`-variable indices (shifted by `P`) appearing at leaves of a formula on
`Fin (P + Q)`. -/
private def formulaYVars (P Q : ℕ) : Formula (unboundedArithSignature K) (P + Q) → List (Fin Q)
  | .input i =>
    if h : P ≤ i.val then [⟨i.val - P, by omega⟩] else []
  | .gate _ args =>
    (List.finRange _).flatMap fun j => formulaYVars P Q (args j)

omit [CommSemiring K] in
private theorem length_formulaYVars_le_leafSize (P Q : ℕ)
    (F : Formula (unboundedArithSignature K) (P + Q)) :
    (formulaYVars P Q F).length ≤ F.leafSize := by
  induction F with
  | input i =>
    unfold formulaYVars
    split_ifs <;> simp
  | gate op args ih =>
    simp only [formulaYVars, List.length_flatMap, Formula.leafSize_gate]
    rw [← Fin.sum_univ_def]
    exact Finset.sum_le_sum fun j _ => ih j

private theorem projection_formulaPoly_eq_of_agree {P Q : ℕ}
    (F : Formula (unboundedArithSignature K) (P + Q))
    {e₁ e₂ : Fin Q → Bool}
    (hagree : ∀ j ∈ formulaYVars P Q F, e₁ j = e₂ j) :
    projection (booleanAssignment e₁) (formulaPoly F) =
      projection (booleanAssignment e₂) (formulaPoly F) := by
  induction F with
  | input i =>
    simp only [formulaPoly, Formula.eval_input, projection, aeval_X]
    by_cases h : i.val < P
    · have hi : i = Fin.castAdd Q ⟨i.val, h⟩ := Fin.ext rfl
      rw [hi]
      simp only [booleanAssignment, Fin.append_left, Sum.elim_inl]
    · have hge : P ≤ i.val := by omega
      let j : Fin Q := ⟨i.val - P, by omega⟩
      have hi : i = Fin.natAdd P j := Fin.ext (by simp [j]; omega)
      have hjmem : j ∈ formulaYVars P Q
          (.input i : Formula (unboundedArithSignature K) (P + Q)) := by
        simp [formulaYVars, hge, j]
      rw [hi]
      simp only [booleanAssignment, Fin.append_right, Sum.elim_inr, hagree j hjmem]
  | gate op args ih =>
    cases op with
    | const a =>
      simp [formulaPoly]
    | add r =>
      simp only [formulaPoly, Formula.eval_gate, unboundedArithInterpWith_add, map_sum]
      refine Finset.sum_congr rfl fun idx _ => ih idx fun j hj => hagree j ?_
      simp only [formulaYVars, List.mem_flatMap, List.mem_finRange, true_and]
      exact ⟨idx, hj⟩
    | mul r =>
      simp only [formulaPoly, Formula.eval_gate, unboundedArithInterpWith_mul, map_prod]
      refine Finset.prod_congr rfl fun idx _ => ih idx fun j hj => hagree j ?_
      simp only [formulaYVars, List.mem_flatMap, List.mem_finRange, true_and]
      exact ⟨idx, hj⟩

private theorem computedWithin_projection_formulaPoly {P Q : ℕ}
    (F : Formula (unboundedArithSignature K) (P + Q))
    (hF : F.FanInAtMost 2) (α : Fin Q → Bool) :
    ComputedWithin (projection (booleanAssignment α) (formulaPoly F)) (2 * F.size + 1) := by
  induction F with
  | input i =>
    simp only [formulaPoly, Formula.eval_input, Formula.size_input, mul_zero, zero_add,
      projection, aeval_X]
    by_cases h : i.val < P
    · have hi : i = Fin.castAdd Q ⟨i.val, h⟩ := Fin.ext rfl
      rw [hi]
      simp only [booleanAssignment, Fin.append_left, Sum.elim_inl]
      exact computedWithin_X _
    · have hge : P ≤ i.val := by omega
      let j : Fin Q := ⟨i.val - P, by omega⟩
      have hi : i = Fin.natAdd P j := Fin.ext (by simp [j]; omega)
      rw [hi]
      simp only [booleanAssignment, Fin.append_right, Sum.elim_inr]
      exact computedWithin_C _
  | gate op args ih =>
    obtain ⟨hop, hargs⟩ := hF
    cases op with
    | const a =>
      simp only [formulaPoly, Formula.eval_gate, unboundedArithInterpWith_const, projection,
        aeval_C]
      exact (computedWithin_C a).mono (by simp)
    | add r =>
      have hr : r = 0 ∨ r = 1 ∨ r = 2 := by
        change r ≤ 2 at hop; omega
      rcases hr with rfl | rfl | rfl
      · simp only [formulaPoly, Formula.eval_gate, unboundedArithInterpWith_add,
          Finset.univ_eq_empty, Finset.sum_empty, map_zero]
        rw [← map_zero (C : K →+* MvPolynomial (Fin P) K)]
        exact (computedWithin_C 0).mono (by simp)
      · simp only [formulaPoly, Formula.eval_gate, unboundedArithInterpWith_add, Fin.sum_univ_one]
        exact (ih 0 (hargs 0)).mono (by simp [Formula.size_gate])
      · simp only [formulaPoly, Formula.eval_gate, unboundedArithInterpWith_add, Fin.sum_univ_two,
          map_add]
        exact ((ih 0 (hargs 0)).add (ih 1 (hargs 1))).mono (by
          simp only [Formula.size_gate, Fin.sum_univ_two]; omega)
    | mul r =>
      have hr : r = 0 ∨ r = 1 ∨ r = 2 := by
        change r ≤ 2 at hop; omega
      rcases hr with rfl | rfl | rfl
      · simp only [formulaPoly, Formula.eval_gate, unboundedArithInterpWith_mul,
          Finset.univ_eq_empty, Finset.prod_empty, map_one]
        rw [← map_one (C : K →+* MvPolynomial (Fin P) K)]
        exact (computedWithin_C 1).mono (by simp)
      · simp only [formulaPoly, Formula.eval_gate, unboundedArithInterpWith_mul, Fin.prod_univ_one]
        exact (ih 0 (hargs 0)).mono (by simp [Formula.size_gate])
      · simp only [formulaPoly, Formula.eval_gate, unboundedArithInterpWith_mul, Fin.prod_univ_two,
          map_mul]
        exact ((ih 0 (hargs 0)).mul (ih 1 (hargs 1))).mono (by
          simp only [Formula.size_gate, Fin.sum_univ_two]; omega)

private theorem exists_circuit_of_computedWithin {m s : ℕ} {P : MvPolynomial (Fin m) K}
    (h : ComputedWithin P s) :
    ∃ c : Circuit (arithSignature K) m 1, c.polynomial 0 = P ∧ c.size ≤ s := by
  obtain ⟨r, x, c, hsz, hc⟩ := h
  refine ⟨c.mapInputs x, ?_, (Nat.le_add_left _ _).trans hsz⟩
  rw [Circuit.polynomial, Circuit.eval_mapInputs, ← Circuit.rename_polynomial, hc]

private theorem computedWithin_list_prod {σ : Type*} {B : ℕ}
    (l : List (MvPolynomial σ K)) (hl : ∀ p ∈ l, ComputedWithin p B) :
    ComputedWithin l.prod (l.length * (B + 1) + 1) := by
  induction l with
  | nil =>
    simpa using computedWithin_C (σ := σ) (1 : K)
  | cons p ps ih =>
    have hp := hl p (List.mem_cons_self ..)
    have hps := ih fun q hq => hl q (List.mem_cons_of_mem p hq)
    rw [List.prod_cons]
    exact (hp.mul hps).mono (by simp only [List.length_cons, Nat.succ_mul]; omega)

end WeftOneNormalForm

/-! ### Division-free interval-profile encoding into `K'`-partite weighted cliques -/

section IntervalProfile

/-- The slot of `v : Fin Q` relative to a strictly increasing tuple `u : Fin k → Fin Q`. -/
private def slotOf {Q k : ℕ} (u : Fin k → Fin Q) (v : Fin Q) : Fin (2 * k + 1) :=
  let cLt := (Finset.univ.filter fun j : Fin k => u j < v).card
  if h : ∃ j : Fin k, u j = v then
    ⟨2 * cLt + 1, by
      obtain ⟨j₀, hj₀⟩ := h
      have hsub : (Finset.univ.filter fun j : Fin k => u j < v) ⊆ Finset.univ.erase j₀ := by
        intro j hj
        rw [Finset.mem_erase]
        refine ⟨fun heq => ?_, Finset.mem_univ _⟩
        have hlt := (Finset.mem_filter.mp hj).2
        rw [heq, hj₀] at hlt
        exact lt_irrefl _ hlt
      have hcard : cLt ≤ k - 1 := by
        have h1 := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ, Fintype.card_fin] at h1
        exact h1
      have hk : 1 ≤ k := Nat.pos_of_ne_zero fun hk0 => by subst hk0; exact j₀.elim0
      omega⟩
  else
    ⟨2 * cLt, by
      have hcard : cLt ≤ k := by
        calc cLt ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_univ _
          _ = k := by simp
      omega⟩

/-- Local boundary condition checking that `v` falls into slot `s : Fin (2 * k + 1)` relative to
`u : Fin k → Fin Q`. -/
private def slotMatches {Q k : ℕ} (u : Fin k → Fin Q) (v : Fin Q) (s : Fin (2 * k + 1)) : Prop :=
  if hodd : s.val % 2 = 1 then
    u ⟨s.val / 2, by omega⟩ = v
  else
    (∀ h1 : 0 < s.val / 2, u ⟨s.val / 2 - 1, by omega⟩ < v) ∧
    (∀ h2 : s.val / 2 < k, v < u ⟨s.val / 2, h2⟩)

private theorem slotMatches_iff_eq_slotOf {Q k : ℕ} {u : Fin k → Fin Q} (hu : StrictMono u)
    (v : Fin Q) (s : Fin (2 * k + 1)) :
    slotMatches u v s ↔ s = slotOf u v := by
  have hcard_lt : ∀ m : ℕ, m ≤ k →
      (Finset.univ.filter fun j : Fin k => j.val < m).card = m := by
    intro m hm
    let emb : Fin m ↪ Fin k :=
      ⟨fun i => ⟨i.val, lt_of_lt_of_le i.isLt hm⟩,
       fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
    have hbij : (Finset.univ.filter fun j : Fin k => j.val < m) =
        (Finset.univ : Finset (Fin m)).map emb := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb]
      constructor
      · intro hj; exact ⟨⟨j.val, hj⟩, Fin.ext rfl⟩
      · rintro ⟨i, rfl⟩; exact i.isLt
    rw [hbij, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  constructor
  · intro hm
    unfold slotMatches at hm
    unfold slotOf
    by_cases hodd : s.val % 2 = 1
    · rw [dite_eq_left_of_eq_true (eq_true hodd)] at hm
      have hex : ∃ j : Fin k, u j = v := ⟨⟨s.val / 2, by omega⟩, hm⟩
      rw [dite_eq_left_of_eq_true (eq_true hex)]
      have hflt : (Finset.univ.filter fun j : Fin k => u j < v) =
          (Finset.univ.filter fun j : Fin k => j.val < s.val / 2) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← hm, hu.lt_iff_lt]; rfl
      apply Fin.ext
      simp only [hflt, hcard_lt (s.val / 2) (by omega)]
      omega
    · rw [dite_eq_right_of_eq_false (eq_false hodd)] at hm
      obtain ⟨hL, hR⟩ := hm
      have hno : ¬ ∃ j : Fin k, u j = v := by
        rintro ⟨j, hj⟩
        by_cases hjlt : j.val < s.val / 2
        · have h1 : 0 < s.val / 2 := by omega
          have hle : j ≤ ⟨s.val / 2 - 1, by omega⟩ := by change j.val ≤ s.val / 2 - 1; omega
          have hlt := lt_of_le_of_lt (hu.monotone hle) (hL h1)
          rw [hj] at hlt; exact lt_irrefl _ hlt
        · have h2 : s.val / 2 < k := by omega
          have hle : ⟨s.val / 2, h2⟩ ≤ j := by change s.val / 2 ≤ j.val; omega
          have hlt := lt_of_lt_of_le (hR h2) (hu.monotone hle)
          rw [hj] at hlt; exact lt_irrefl _ hlt
      rw [dite_eq_right_of_eq_false (eq_false hno)]
      have hflt : (Finset.univ.filter fun j : Fin k => u j < v) =
          (Finset.univ.filter fun j : Fin k => j.val < s.val / 2) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hj
          by_contra hge
          have h2 : s.val / 2 < k := by omega
          have hle : ⟨s.val / 2, h2⟩ ≤ j := by change s.val / 2 ≤ j.val; omega
          exact lt_asymm hj (lt_of_lt_of_le (hR h2) (hu.monotone hle))
        · intro hj
          have h1 : 0 < s.val / 2 := by omega
          have hle : j ≤ ⟨s.val / 2 - 1, by omega⟩ := by change j.val ≤ s.val / 2 - 1; omega
          exact lt_of_le_of_lt (hu.monotone hle) (hL h1)
      apply Fin.ext
      simp only [hflt, hcard_lt (s.val / 2) (by omega)]
      omega
  · rintro rfl
    unfold slotMatches slotOf
    by_cases hex : ∃ j : Fin k, u j = v
    · rw [dite_eq_left_of_eq_true (eq_true hex)]
      obtain ⟨j₀, hj₀⟩ := hex
      have hflt : (Finset.univ.filter fun j : Fin k => u j < v) =
          (Finset.univ.filter fun j : Fin k => j.val < j₀.val) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← hj₀, hu.lt_iff_lt]; rfl
      have hc : (Finset.univ.filter fun j : Fin k => u j < v).card = j₀.val := by
        rw [hflt, hcard_lt j₀.val (le_of_lt j₀.isLt)]
      have hodd : (2 * (Finset.univ.filter fun j : Fin k => u j < v).card + 1) % 2 = 1 := by omega
      rw [dite_eq_left_of_eq_true (eq_true hodd)]
      have heq : (⟨(2 * (Finset.univ.filter fun j : Fin k => u j < v).card + 1) / 2, by omega⟩ :
          Fin k) = j₀ := Fin.ext (by dsimp only; rw [hc]; omega)
      rw [heq, hj₀]
    · set c := (Finset.univ.filter fun j : Fin k => u j < v).card with hc_def
      rw [dite_eq_right_of_eq_false (eq_false hex)]
      have hev : ¬ ((2 * c) % 2 = 1) := by omega
      rw [dite_eq_right_of_eq_false (eq_false hev)]
      have hbelow : ∀ j : Fin k, j.val < c → u j < v := by
        intro j hj
        by_contra hnot
        have hvlt : v < u j := lt_of_le_of_ne (not_lt.mp hnot) fun h => hex ⟨j, h.symm⟩
        have hsub : (Finset.univ.filter fun i : Fin k => u i < v) ⊆
            (Finset.univ.filter fun i : Fin k => i.val < j.val) := by
          intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          exact hu.lt_iff_lt.mp (lt_trans hi hvlt)
        have hle := Finset.card_le_card hsub
        rw [hcard_lt j.val (le_of_lt j.isLt)] at hle
        omega
      have habove : ∀ j : Fin k, c ≤ j.val → v < u j := by
        intro j hj
        by_contra hnot
        have hult : u j < v := lt_of_le_of_ne (not_lt.mp hnot) fun h => hex ⟨j, h⟩
        have hsub : (Finset.univ.filter fun i : Fin k => i.val < j.val + 1) ⊆
            (Finset.univ.filter fun i : Fin k => u i < v) := by
          intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          have hle : i ≤ j := by change i.val ≤ j.val; omega
          exact lt_of_le_of_lt (hu.monotone hle) hult
        have hle := Finset.card_le_card hsub
        rw [hcard_lt (j.val + 1) (Nat.succ_le_of_lt j.isLt)] at hle
        omega
      refine ⟨fun h1 => hbelow _
          (by change (2 * c) / 2 - 1 < c; change 0 < (2 * c) / 2 at h1; omega),
        fun h2 => habove _ (by change c ≤ (2 * c) / 2; omega)⟩

/-- The `≤ 2` indices in `Fin k` consulted by `slotMatches` for slot `s`. -/
private def slotDeps (k : ℕ) (s : Fin (2 * k + 1)) : Finset (Fin k) :=
  if hodd : s.val % 2 = 1 then
    {⟨s.val / 2, by omega⟩}
  else
    (if h1 : 0 < s.val / 2 then {⟨s.val / 2 - 1, by omega⟩} else ∅) ∪
    (if h2 : s.val / 2 < k then {⟨s.val / 2, h2⟩} else ∅)

private theorem card_slotDeps_le (k : ℕ) (s : Fin (2 * k + 1)) : (slotDeps k s).card ≤ 2 := by
  unfold slotDeps
  by_cases hodd : s.val % 2 = 1
  · rw [dite_eq_left_of_eq_true (eq_true hodd), Finset.card_singleton]; omega
  · rw [dite_eq_right_of_eq_false (eq_false hodd)]
    refine (Finset.card_union_le _ _).trans ?_
    have h1 : (if h : 0 < s.val / 2 then ({⟨s.val / 2 - 1, by omega⟩} : Finset (Fin k))
        else ∅).card ≤ 1 := by
      split_ifs <;> simp
    have h2 : (if h : s.val / 2 < k then ({⟨s.val / 2, h⟩} : Finset (Fin k))
        else ∅).card ≤ 1 := by
      split_ifs <;> simp
    omega

/-- Interval profile for a list of at most `L` `Y`-variables relative to `k` chosen coordinates. -/
private abbrev Prof (k L : ℕ) : Type := Σ r : Fin (L + 1), Fin r.val → Fin (2 * k + 1)

private theorem card_Prof_le (k L : ℕ) :
    Fintype.card (Prof k L) ≤ (L + 1) * (2 * k + 1) ^ L := by
  rw [Fintype.card_sigma]
  calc ∑ r : Fin (L + 1), Fintype.card (Fin r.val → Fin (2 * k + 1))
      = ∑ r : Fin (L + 1), (2 * k + 1) ^ r.val :=
        Finset.sum_congr rfl fun r _ => by simp
    _ ≤ ∑ _r : Fin (L + 1), (2 * k + 1) ^ L :=
        Finset.sum_le_sum fun r _ => Nat.pow_le_pow_right (by omega) (Nat.le_of_lt_succ r.isLt)
    _ = (L + 1) * (2 * k + 1) ^ L := by simp

/-- The dependency set `deps(c) ⊆ Fin k` of a profile `c : Prof k L` has size `≤ 2 * L`. -/
private def profDeps {k L : ℕ} (c : Prof k L) : Finset (Fin k) :=
  Finset.univ.biUnion fun a => slotDeps k (c.2 a)

private theorem card_profDeps_le {k L : ℕ} (c : Prof k L) : (profDeps c).card ≤ 2 * L := by
  calc (profDeps c).card
      ≤ ∑ a : Fin c.1.val, (slotDeps k (c.2 a)).card := Finset.card_biUnion_le
    _ ≤ ∑ _a : Fin c.1.val, 2 := Finset.sum_le_sum fun a _ => card_slotDeps_le k (c.2 a)
    _ = c.1.val * 2 := by simp
    _ ≤ 2 * L := by have := Nat.le_of_lt_succ c.1.isLt; omega

private theorem mem_slotDeps_odd {k : ℕ} (s : Fin (2 * k + 1)) (hodd : s.val % 2 = 1) :
    ⟨s.val / 2, by omega⟩ ∈ slotDeps k s := by
  unfold slotDeps
  rw [dite_eq_left_of_eq_true (eq_true hodd)]
  exact Finset.mem_singleton_self _

private theorem mem_slotDeps_even_left {k : ℕ} (s : Fin (2 * k + 1))
    (hodd : ¬ s.val % 2 = 1) (h1 : 0 < s.val / 2) :
    ⟨s.val / 2 - 1, by omega⟩ ∈ slotDeps k s := by
  unfold slotDeps
  rw [dite_eq_right_of_eq_false (eq_false hodd)]
  exact Finset.mem_union_left _ (by rw [dite_eq_left_of_eq_true (eq_true h1)]; simp)

private theorem mem_slotDeps_even_right {k : ℕ} (s : Fin (2 * k + 1))
    (hodd : ¬ s.val % 2 = 1) (h2 : s.val / 2 < k) :
    ⟨s.val / 2, h2⟩ ∈ slotDeps k s := by
  unfold slotDeps
  rw [dite_eq_right_of_eq_false (eq_false hodd)]
  exact Finset.mem_union_right _ (by rw [dite_eq_left_of_eq_true (eq_true h2)]; simp)

/-- Check whether `v : Fin Q` matches slot `c.2 a` using only the partial assignment
`z : profDeps c → Fin Q`. -/
private def slotMatchesPartial {Q k L : ℕ} (c : Prof k L) (z : profDeps c → Fin Q)
    (a : Fin c.1.val) (v : Fin Q) : Prop :=
  if hodd : (c.2 a).val % 2 = 1 then
    z ⟨⟨(c.2 a).val / 2, by omega⟩,
      Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, mem_slotDeps_odd (c.2 a) hodd⟩⟩ = v
  else
    (∀ h1 : 0 < (c.2 a).val / 2,
      z ⟨⟨(c.2 a).val / 2 - 1, by omega⟩,
        Finset.mem_biUnion.mpr
          ⟨a, Finset.mem_univ _, mem_slotDeps_even_left (c.2 a) hodd h1⟩⟩ < v) ∧
    (∀ h2 : (c.2 a).val / 2 < k,
      v < z ⟨⟨(c.2 a).val / 2, h2⟩,
        Finset.mem_biUnion.mpr
          ⟨a, Finset.mem_univ _, mem_slotDeps_even_right (c.2 a) hodd h2⟩⟩)

/-- Check whether a list `vs : List (Fin Q)` has profile `c` under partial assignment `z`. -/
private def profMatchesPartial {Q k L : ℕ} (c : Prof k L) (z : profDeps c → Fin Q)
    (vs : List (Fin Q)) : Prop :=
  ∃ hlen : vs.length = c.1.val,
    ∀ a : Fin c.1.val, slotMatchesPartial c z a (vs.get ⟨a.val, by omega⟩)

private theorem profMatchesPartial_restrict_iff {Q k L : ℕ} {u : Fin k → Fin Q}
    (hu : StrictMono u) (c : Prof k L) (vs : List (Fin Q)) (hvs : vs.length ≤ L) :
    profMatchesPartial c (fun j => u j.1) vs ↔
      c = ⟨⟨vs.length, Nat.lt_succ_of_le hvs⟩, fun a => slotOf u (vs.get a)⟩ := by
  have hslot : ∀ (a : Fin c.1.val) (v : Fin Q),
      slotMatchesPartial c (fun j => u j.1) a v ↔ slotMatches u v (c.2 a) := fun a v => by
    unfold slotMatchesPartial slotMatches
    by_cases hodd : (c.2 a).val % 2 = 1 <;> simp [hodd]
  constructor
  · rintro ⟨hlen, hmatch⟩
    have h1 : c.1 = ⟨vs.length, Nat.lt_succ_of_le hvs⟩ := Fin.ext hlen.symm
    rcases c with ⟨r, f⟩
    dsimp only at h1 hlen hmatch
    subst h1
    congr 1
    funext a
    exact (slotMatches_iff_eq_slotOf hu _ _).mp ((hslot a _).mp (hmatch a))
  · rintro rfl
    refine ⟨rfl, fun a => (hslot a _).mpr ?_⟩
    exact (slotMatches_iff_eq_slotOf hu _ _).mpr rfl

/-- Boolean assignment on `Fin Q` induced by a list `vs` and profile `c`. -/
private def profBool {Q k L : ℕ} (vs : List (Fin Q)) (c : Prof k L) (j : Fin Q) : Bool :=
  decide (∃ a : Fin c.1.val, ∃ ha : a.val < vs.length,
    vs.get ⟨a.val, ha⟩ = j ∧ (c.2 a).val % 2 = 1)

/-- Boolean vector of length `Q` with support `Set.range u`. -/
private def vecOfTuple {Q k : ℕ} (u : Fin k → Fin Q) : Fin Q → Bool :=
  fun j => decide (∃ i : Fin k, u i = j)

private theorem profBool_eq_vecOfTuple {Q k L : ℕ} {u : Fin k → Fin Q} (hu : StrictMono u)
    (vs : List (Fin Q)) (hvs : vs.length ≤ L) (j : Fin Q) (hj : j ∈ vs) :
    profBool vs ⟨⟨vs.length, Nat.lt_succ_of_le hvs⟩, fun a => slotOf u (vs.get a)⟩ j =
      vecOfTuple u j := by
  unfold profBool vecOfTuple
  rw [decide_eq_decide]
  constructor
  · rintro ⟨a, ha, rfl, hodd⟩
    have hm := (slotMatches_iff_eq_slotOf hu (vs.get ⟨a.val, ha⟩)
      (slotOf u (vs.get a))).mpr rfl
    unfold slotMatches at hm
    dsimp only at hodd
    rw [dite_eq_left_of_eq_true (eq_true hodd)] at hm
    exact ⟨⟨(slotOf u (vs.get a)).val / 2, by omega⟩, hm⟩
  · rintro ⟨i, hi⟩
    rw [List.mem_iff_get] at hj
    obtain ⟨a, ha⟩ := hj
    refine ⟨a, a.isLt, ha, ?_⟩
    dsimp only
    rw [ha]
    unfold slotOf
    have hex : ∃ idx : Fin k, u idx = j := ⟨i, hi⟩
    rw [dite_eq_left_of_eq_true (eq_true hex)]
    simp

/-- Bijection between strictly increasing tuples `u : Fin k → Fin Q` and `weightKVectors Q k`. -/
private theorem sum_weightKVectors_eq_sum_strictMono {R : Type*} [AddCommMonoid R]
    (Q k : ℕ) (f : (Fin Q → Bool) → R) :
    ∑ e ∈ weightKVectors Q k, f e =
      ∑ u ∈ (Finset.univ : Finset (Fin k → Fin Q)).filter StrictMono, f (vecOfTuple u) := by
  classical
  symm
  refine Finset.sum_bij (fun u _ => vecOfTuple u) ?_ ?_ ?_ fun _ _ => rfl
  · intro u hu
    have hsm : StrictMono u := (Finset.mem_filter.mp hu).2
    simp only [mem_weightKVectors_iff, vecOfTuple, decide_eq_true_eq]
    have himg : (Finset.univ.filter fun j : Fin Q => ∃ i : Fin k, u i = j) =
        Finset.univ.image u := by
      ext j; simp
    rw [himg, Finset.card_image_of_injective _ hsm.injective, Finset.card_univ, Fintype.card_fin]
  · intro u₁ hu₁ u₂ hu₂ heq
    have hsm₁ : StrictMono u₁ := (Finset.mem_filter.mp hu₁).2
    have hsm₂ : StrictMono u₂ := (Finset.mem_filter.mp hu₂).2
    have hset : Finset.univ.image u₁ = Finset.univ.image u₂ := by
      ext j
      have hj := congrFun heq j
      simpa only [vecOfTuple, decide_eq_decide, Finset.mem_image, Finset.mem_univ, true_and]
        using hj
    have horder : ∀ a : Fin k, u₁ a = u₂ a := by
      intro a
      have hcnt : ∀ (u : Fin k → Fin Q), StrictMono u → ∀ x : Fin k,
          ((Finset.univ.image u).filter fun y => y < u x).card = x.val := by
        intro u hsm x
        have hflt : ((Finset.univ.image u).filter fun y => y < u x) =
            (Finset.univ.filter fun i : Fin k => i.val < x.val).image u := by
          ext y
          simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨⟨i, rfl⟩, hlt⟩; exact ⟨i, hsm.lt_iff_lt.mp hlt, rfl⟩
          · rintro ⟨i, hlt, rfl⟩; exact ⟨⟨i, rfl⟩, hsm hlt⟩
        rw [hflt, Finset.card_image_of_injective _ hsm.injective]
        let emb : Fin x.val ↪ Fin k :=
          ⟨fun t => ⟨t.val, lt_trans t.isLt x.isLt⟩,
           fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
        have hbij : (Finset.univ.filter fun i : Fin k => i.val < x.val) =
            (Finset.univ : Finset (Fin x.val)).map emb := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb]
          constructor
          · intro hi; exact ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
          · rintro ⟨t, rfl⟩; exact t.isLt
        rw [hbij, Finset.card_map, Finset.card_univ, Fintype.card_fin]
      have hmem : u₁ a ∈ Finset.univ.image u₂ := by
        rw [← hset]; exact Finset.mem_image_of_mem _ (Finset.mem_univ a)
      obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hmem
      have hab : b.val = a.val := by
        have h1 := hcnt u₁ hsm₁ a
        have h2 := hcnt u₂ hsm₂ b
        rw [← hset, hb] at h2
        omega
      rw [← hb, show b = a from Fin.ext hab]
    exact funext horder
  · intro e he
    simp only [mem_weightKVectors_iff] at he
    let S : Finset (Fin Q) := Finset.univ.filter fun j => e j = true
    have hScard : S.card = k := he
    let emb : Fin k ↪o Fin Q := S.orderEmbOfFin hScard
    refine ⟨emb, Finset.mem_filter.mpr ⟨Finset.mem_univ _, emb.strictMono⟩, ?_⟩
    funext j
    simp only [vecOfTuple, emb]
    by_cases hj : e j = true
    · have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
      rw [hj, decide_eq_true_eq]
      have hr : j ∈ Set.range (S.orderEmbOfFin hScard) := by
        rw [Finset.range_orderEmbOfFin]; exact hjS
      exact hr
    · have hjS : j ∉ S := fun h => hj (Finset.mem_filter.mp h).2
      have hbf : e j = false := Bool.eq_false_iff.mpr hj
      rw [hbf, decide_eq_false_iff_not]
      intro hr
      have hr' : j ∈ Set.range (S.orderEmbOfFin hScard) := hr
      rw [Finset.range_orderEmbOfFin] at hr'
      exact hjS hr'

/-- Vertex type of the `(k + |Prof k L|)`-partite weighted clique encoding. -/
private abbrev CliqueVert (Q k L : ℕ) : Type :=
  (Fin k × Fin Q) ⊕ (Σ c : Prof k L, profDeps c → Fin Q)

/-- Part index of a vertex in `Fin k ⊕ Prof k L`. -/
private def vertPart {Q k L : ℕ} : CliqueVert Q k L → Fin k ⊕ Prof k L
  | .inl (j, _) => .inl j
  | .inr ⟨c, _⟩ => .inr c

/-- Edge compatibility predicate between two vertices in the `(k + |Prof k L|)`-partite graph. -/
private def vertCompat {Q k L : ℕ} : CliqueVert Q k L → CliqueVert Q k L → Prop
  | .inl (j₁, v₁), .inl (j₂, v₂) => (j₁ < j₂ ∧ v₁ < v₂) ∨ (j₂ < j₁ ∧ v₂ < v₁)
  | .inl (j, v), .inr ⟨c, z⟩ => ∀ hj : j ∈ profDeps c, z ⟨j, hj⟩ = v
  | .inr ⟨c, z⟩, .inl (j, v) => ∀ hj : j ∈ profDeps c, z ⟨j, hj⟩ = v
  | .inr ⟨c₁, _⟩, .inr ⟨c₂, _⟩ => c₁ ≠ c₂

private theorem vertCompat_symm {Q k L : ℕ} {x y : CliqueVert Q k L}
    (h : vertCompat x y) : vertCompat y x := by
  cases x with
  | inl a => cases y with | inl b => exact h.symm | inr b => exact h
  | inr a => cases y with | inl b => exact h | inr b => exact h.symm

private theorem vertCompat_ne_part {Q k L : ℕ} {x y : CliqueVert Q k L}
    (h : vertCompat x y) : vertPart x ≠ vertPart y := by
  cases x with
  | inl a =>
    cases y with
    | inl b =>
      simp only [vertPart, ne_eq, Sum.inl.injEq]
      rcases h with ⟨hlt, _⟩ | ⟨hlt, _⟩
      · exact ne_of_lt hlt
      · exact ne_of_gt hlt
    | inr b => simp [vertPart]
  | inr a =>
    cases y with
    | inl b => simp [vertPart]
    | inr b => simp only [vertPart, ne_eq, Sum.inr.injEq]; exact h

private theorem card_CliqueVert_le (Q k L : ℕ) :
    Fintype.card (CliqueVert Q k L) ≤
      (k + (L + 1) * (2 * k + 1) ^ L) * (Q + 1) ^ (2 * L + 1) := by
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_sigma]
  have hQpow : Q ≤ (Q + 1) ^ (2 * L + 1) := by
    calc Q ≤ Q + 1 := Nat.le_succ Q
      _ = (Q + 1) ^ 1 := (pow_one _).symm
      _ ≤ (Q + 1) ^ (2 * L + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have h1 : k * Q ≤ k * (Q + 1) ^ (2 * L + 1) := Nat.mul_le_mul_left k hQpow
  have h2 : ∑ c : Prof k L, Fintype.card (profDeps c → Fin Q) ≤
      (L + 1) * (2 * k + 1) ^ L * (Q + 1) ^ (2 * L + 1) := by
    calc ∑ c : Prof k L, Fintype.card (profDeps c → Fin Q)
        = ∑ c : Prof k L, Q ^ (profDeps c).card :=
          Finset.sum_congr rfl fun c _ => by simp
      _ ≤ ∑ _c : Prof k L, (Q + 1) ^ (2 * L + 1) := Finset.sum_le_sum fun c _ => by
          calc Q ^ (profDeps c).card
              ≤ (Q + 1) ^ (profDeps c).card := Nat.pow_le_pow_left (Nat.le_succ Q) _
            _ ≤ (Q + 1) ^ (2 * L + 1) :=
                Nat.pow_le_pow_right (by omega) ((card_profDeps_le c).trans (by omega))
      _ = Fintype.card (Prof k L) * (Q + 1) ^ (2 * L + 1) := by simp
      _ ≤ (L + 1) * (2 * k + 1) ^ L * (Q + 1) ^ (2 * L + 1) :=
          Nat.mul_le_mul_right _ (card_Prof_le k L)
  rw [add_mul]
  exact Nat.add_le_add h1 h2

private theorem prod_filter_prof_eq {α β R : Type*} [Fintype β] [DecidableEq β] [CommMonoid R]
    (t : List α) (profOf : α → β) (f : β → α → R) :
    (∏ c : β, ((t.filter fun ψ => decide (c = profOf ψ)).map (f c)).prod) =
      (t.map fun ψ => f (profOf ψ) ψ).prod := by
  induction t with
  | nil => simp
  | cons a l ih =>
    simp only [List.filter_cons, List.map_cons, List.prod_cons]
    have hstep : ∀ c : β,
        ((if decide (c = profOf a) = true then a :: l.filter (fun ψ => decide (c = profOf ψ))
          else l.filter (fun ψ => decide (c = profOf ψ))).map (f c)).prod =
        (if c = profOf a then f c a else 1) *
          ((l.filter fun ψ => decide (c = profOf ψ)).map (f c)).prod := fun c => by
      by_cases hc : c = profOf a <;> simp [hc]
    simp_rw [hstep, Finset.prod_mul_distrib, ih]
    congr 1
    rw [Finset.prod_ite_eq']
    simp

/-- For a single product term `t` of weft-0 subformulas of depth `≤ d`,
`weightKBooleanSum Q k ((t.map formulaPoly).prod)` equals a substitution into `cliquePoly K N K'`
with every substituted polynomial computed by a small circuit. -/
private theorem exists_clique_subst_of_prod {K : Type u} [CommRing K] {P Q k d : ℕ}
    (t : List (Formula (unboundedArithSignature K) (P + Q)))
    (ht : ∀ ψ ∈ t, ψ.FanInAtMost 2 ∧ ψ.depth ≤ d) :
    let L := 2 ^ d
    let N := Fintype.card (CliqueVert Q k L)
    let K' := k + Fintype.card (Prof k L)
    ∃ h : Fin (N + N * N) → MvPolynomial (Fin P) K,
      aeval h (cliquePoly K N K') = weightKBooleanSum Q k ((t.map formulaPoly).prod) ∧
      ∀ idx : Fin (N + N * N),
        ComputedWithin (h idx) (t.length * (2 * L + 2) + 1) := by
  classical
  intro L N K'
  let eV : CliqueVert Q k L ≃ Fin N := Fintype.equivFin (CliqueVert Q k L)
  have hYlen : ∀ ψ ∈ t, (formulaYVars P Q ψ).length ≤ L := fun ψ hψ =>
    (length_formulaYVars_le_leafSize P Q ψ).trans
      ((Formula.leafSize_le_pow_depth (ht ψ hψ).1).trans
        (Nat.pow_le_pow_right (by omega) (ht ψ hψ).2))
  let vWeight : CliqueVert Q k L → MvPolynomial (Fin P) K
    | .inl _ => 1
    | .inr ⟨c, z⟩ =>
        ((t.filter fun ψ => decide (profMatchesPartial c z (formulaYVars P Q ψ))).map fun ψ =>
          projection (booleanAssignment (profBool (formulaYVars P Q ψ) c)) (formulaPoly ψ)).prod
  let h : Fin (N + N * N) → MvPolynomial (Fin P) K :=
    Fin.append (fun i => vWeight (eV.symm i))
      (fun p => if vertCompat (eV.symm (finProdFinEquiv.symm p).1)
          (eV.symm (finProdFinEquiv.symm p).2) then 1 else 0)
  refine ⟨h, ?_, ?_⟩
  · have hEdgeEval : ∀ C : Finset (Fin N),
        (∏ p ∈ (upperPairs N).filter (fun p => p.1 ∈ C ∧ p.2 ∈ C),
          aeval h (edgeVar (K := K) N p.1 p.2)) =
        if ∀ a ∈ C, ∀ b ∈ C, a ≠ b → vertCompat (eV.symm a) (eV.symm b) then 1 else 0 := by
      intro C
      have heach : ∀ p : Fin N × Fin N,
          aeval h (edgeVar (K := K) N p.1 p.2) =
            if vertCompat (eV.symm p.1) (eV.symm p.2) then 1 else 0 := fun p => by
        simp only [edgeVar_eq, aeval_X, h, Fin.append_right, Equiv.symm_apply_apply]
      simp_rw [heach]
      by_cases hC : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → vertCompat (eV.symm a) (eV.symm b)
      · rw [ite_eq_left_iff.mpr fun hc => absurd hC hc]
        refine Finset.prod_eq_one fun p hp => ?_
        have hlt : p.1 < p.2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
        have ⟨h1, h2⟩ := (Finset.mem_filter.mp hp).2
        rw [ite_eq_left_iff.mpr fun hn => absurd (hC p.1 h1 p.2 h2 (ne_of_lt hlt)) hn]
      · rw [ite_eq_right_iff.mpr fun hc => absurd hc hC]
        push Not at hC
        obtain ⟨a, ha, b, hb, hab, hnc⟩ := hC
        rcases lt_or_gt_of_ne hab with hlt | hgt
        · refine Finset.prod_eq_zero (Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ (a, b), hlt⟩, ha, hb⟩) ?_
          exact ite_eq_right_iff.mpr fun hc => absurd hc hnc
        · refine Finset.prod_eq_zero (Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ (b, a), hgt⟩, hb, ha⟩) ?_
          exact ite_eq_right_iff.mpr fun hc => absurd (vertCompat_symm hc) hnc
    have hVertEval : ∀ C : Finset (Fin N),
        (∏ i ∈ C, aeval h (vertVar (K := K) N i)) = ∏ i ∈ C, vWeight (eV.symm i) := fun C =>
      Finset.prod_congr rfl fun i _ => by simp [vertVar_eq, h, Fin.append_left]
    rw [cliquePoly_eq_sum, map_sum]
    simp_rw [map_mul, map_prod, hEdgeEval, hVertEval]
    have hfilter_sum :
        (∑ C ∈ (Finset.univ : Finset (Fin N)).powersetCard K',
          (if ∀ a ∈ C, ∀ b ∈ C, a ≠ b → vertCompat (eV.symm a) (eV.symm b) then
            (1 : MvPolynomial (Fin P) K) else 0) *
          ∏ i ∈ C, vWeight (eV.symm i)) =
        ∑ C ∈ ((Finset.univ : Finset (Fin N)).powersetCard K').filter
            (fun C => ∀ a ∈ C, ∀ b ∈ C, a ≠ b → vertCompat (eV.symm a) (eV.symm b)),
          ∏ i ∈ C, vWeight (eV.symm i) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun C _ => by split_ifs <;> simp
    rw [hfilter_sum]
    let cliqueOf (u : Fin k → Fin Q) : Finset (Fin N) :=
      (Finset.univ.image fun j : Fin k => eV (.inl (j, u j))) ∪
      (Finset.univ.image fun c : Prof k L => eV (.inr ⟨c, fun j => u j.1⟩))
    have hdisj : ∀ u : Fin k → Fin Q,
        Disjoint (Finset.univ.image fun j : Fin k => eV (.inl (j, u j)))
          (Finset.univ.image fun c : Prof k L => eV (.inr ⟨c, fun j => u j.1⟩)) := fun u => by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx1
      obtain ⟨c, _, heq⟩ := Finset.mem_image.mp hx2
      have := eV.injective heq
      cases this
    have hcard_cliqueOf : ∀ u : Fin k → Fin Q, (cliqueOf u).card = K' := fun u => by
      rw [Finset.card_union_of_disjoint (hdisj u)]
      have h1 : (Finset.univ.image fun j : Fin k => eV (.inl (j, u j))).card = k := by
        rw [Finset.card_image_of_injective]
        · simp
        · intro a b hab
          exact (Prod.mk.inj (Sum.inl.inj (eV.injective hab))).1
      have h2 : (Finset.univ.image fun c : Prof k L => eV (.inr ⟨c, fun j => u j.1⟩)).card =
          Fintype.card (Prof k L) := by
        rw [Finset.card_image_of_injective]
        · simp
        · intro a b hab
          have := Sum.inr.inj (eV.injective hab)
          exact congrArg Sigma.fst this
      rw [h1, h2]
    rw [weightKBooleanSum_eq_sum, sum_weightKVectors_eq_sum_strictMono]
    symm
    refine Finset.sum_bij (fun u _ => cliqueOf u) ?_ ?_ ?_ ?_
    · intro u hu
      have hsm : StrictMono u := (Finset.mem_filter.mp hu).2
      rw [Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨Finset.subset_univ _, hcard_cliqueOf u⟩, fun a ha b hb hab => ?_⟩
      simp only [cliqueOf, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at ha hb
      rcases ha with ⟨j₁, rfl⟩ | ⟨c₁, rfl⟩ <;> rcases hb with ⟨j₂, rfl⟩ | ⟨c₂, rfl⟩
      · simp only [Equiv.symm_apply_apply, vertCompat]
        have hne : j₁ ≠ j₂ := fun h => hab (by subst h; rfl)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Or.inl ⟨hlt, hsm hlt⟩
        · exact Or.inr ⟨hgt, hsm hgt⟩
      · simp only [Equiv.symm_apply_apply, vertCompat]
        intro _; trivial
      · simp only [Equiv.symm_apply_apply, vertCompat]
        intro _; trivial
      · simp only [Equiv.symm_apply_apply, vertCompat]
        intro hc; subst hc; exact hab rfl
    · intro u₁ _ u₂ _ heq
      funext j
      have hmem : eV (.inl (j, u₁ j)) ∈ cliqueOf u₂ := by
        rw [← heq]
        exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
      simp only [cliqueOf, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hmem
      rcases hmem with ⟨j', hj'⟩ | ⟨c', hc'⟩
      · have hpair := Prod.mk.inj (Sum.inl.inj (eV.injective hj'))
        cases hpair.1
        exact hpair.2.symm
      · have := eV.injective hc'
        cases this
    · intro C hC
      rw [Finset.mem_filter, Finset.mem_powersetCard] at hC
      obtain ⟨⟨_, hCcard⟩, hCcompat⟩ := hC
      have hinjPart : Set.InjOn (fun i : Fin N => vertPart (eV.symm i)) C := by
        intro a ha b hb hpeq
        by_contra hab
        exact vertCompat_ne_part (hCcompat a ha b hb hab) hpeq
      have himg_eq : C.image (fun i : Fin N => vertPart (eV.symm i)) = Finset.univ := by
        refine Finset.eq_univ_of_card _ ?_
        rw [Finset.card_image_of_injOn hinjPart, hCcard, Fintype.card_sum, Fintype.card_fin]
      have hpart_ex : ∀ p : Fin k ⊕ Prof k L, ∃ i ∈ C, vertPart (eV.symm i) = p := fun p => by
        have hp : p ∈ C.image (fun i : Fin N => vertPart (eV.symm i)) := by
          rw [himg_eq]; exact Finset.mem_univ p
        exact Finset.mem_image.mp hp
      have hUex : ∀ j : Fin k, ∃ v : Fin Q, eV (.inl (j, v)) ∈ C := fun j => by
        obtain ⟨i, hiC, hip⟩ := hpart_ex (.inl j)
        cases hx : eV.symm i with
        | inl p =>
          rw [hx] at hip
          simp only [vertPart, Sum.inl.injEq] at hip
          subst hip
          refine ⟨p.2, ?_⟩
          have : eV (.inl (p.1, p.2)) = i := by
            have := congrArg eV hx; simpa using this.symm
          rwa [this]
        | inr q => rw [hx] at hip; simp [vertPart] at hip
      choose u huC using hUex
      have hsm : StrictMono u := by
        intro j₁ j₂ hlt
        have hne : eV (.inl (j₁, u j₁)) ≠ eV (.inl (j₂, u j₂)) := fun h => by
          have := (Prod.mk.inj (Sum.inl.inj (eV.injective h))).1
          subst this; exact lt_irrefl _ hlt
        have hc := hCcompat _ (huC j₁) _ (huC j₂) hne
        simp only [Equiv.symm_apply_apply, vertCompat] at hc
        rcases hc with ⟨_, hv⟩ | ⟨hgt, _⟩
        · exact hv
        · exact absurd (lt_trans hlt hgt) (lt_irrefl _)
      refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsm⟩, ?_⟩
      refine (Finset.eq_of_subset_of_card_le ?_ (by rw [hcard_cliqueOf u, hCcard])).symm
      intro i hiC
      simp only [cliqueOf, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      cases hx : eV.symm i with
      | inl p =>
        left
        refine ⟨p.1, ?_⟩
        have hip : vertPart (eV.symm i) = vertPart (eV.symm (eV (.inl (p.1, u p.1)))) := by
          rw [hx]; simp [vertPart]
        exact (hinjPart hiC (huC p.1) hip).symm
      | inr q =>
        rcases q with ⟨c, z⟩
        right
        refine ⟨c, ?_⟩
        have hz : z = fun j => u j.1 := by
          funext ⟨j, hj⟩
          have hne : eV (.inl (j, u j)) ≠ i := fun h => by
            rw [← h, Equiv.symm_apply_apply] at hx; cases hx
          have hc := hCcompat _ (huC j) i hiC hne
          rw [Equiv.symm_apply_apply, hx] at hc
          exact hc hj
        subst hz
        have := congrArg eV hx
        simpa using this.symm
    · intro u hu
      have hsm : StrictMono u := (Finset.mem_filter.mp hu).2
      rw [Finset.prod_union (hdisj u)]
      have h1 : ∏ i ∈ Finset.univ.image (fun j : Fin k => eV (.inl (j, u j))),
          vWeight (eV.symm i) = 1 := by
        refine Finset.prod_eq_one fun i hi => ?_
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
        simp [vWeight]
      rw [h1, one_mul]
      rw [Finset.prod_image (fun a _ b _ h => congrArg Sigma.fst (Sum.inr.inj (eV.injective h)))]
      simp only [Equiv.symm_apply_apply, vWeight]
      let profOf : Formula (unboundedArithSignature K) (P + Q) → Prof k L := fun ψ =>
        if h : (formulaYVars P Q ψ).length ≤ L then
          ⟨⟨(formulaYVars P Q ψ).length, Nat.lt_succ_of_le h⟩,
            fun a => slotOf u ((formulaYVars P Q ψ).get a)⟩
        else ⟨⟨0, Nat.zero_lt_succ L⟩, Fin.elim0⟩
      have hcongr : ∀ c : Prof k L,
          ((t.filter fun ψ => decide (profMatchesPartial c (fun j => u j.1)
              (formulaYVars P Q ψ))).map fun ψ =>
            projection (booleanAssignment (profBool (formulaYVars P Q ψ) c))
              (formulaPoly ψ)).prod =
          ((t.filter fun ψ => decide (c = profOf ψ)).map fun ψ =>
            projection (booleanAssignment (profBool (formulaYVars P Q ψ) c))
              (formulaPoly ψ)).prod := by
        intro c
        congr 2
        refine List.filter_congr fun ψ hψ => ?_
        rw [decide_eq_decide]
        have hlen := hYlen ψ hψ
        simp only [profOf, dite_eq_left_of_eq_true (eq_true hlen)]
        exact profMatchesPartial_restrict_iff hsm c (formulaYVars P Q ψ) hlen
      simp_rw [hcongr]
      rw [prod_filter_prof_eq t profOf
        (fun c ψ => projection (booleanAssignment (profBool (formulaYVars P Q ψ) c))
          (formulaPoly ψ))]
      rw [map_list_prod, List.map_map]
      congr 1
      refine List.map_congr_left fun ψ hψ => ?_
      have hlen := hYlen ψ hψ
      simp only [Function.comp_def, profOf, dite_eq_left_of_eq_true (eq_true hlen)]
      exact (projection_formulaPoly_eq_of_agree ψ fun j hj =>
        profBool_eq_vecOfTuple hsm (formulaYVars P Q ψ) hlen j hj).symm
  · intro idx
    induction idx using Fin.addCases with
    | left i =>
      simp only [h, Fin.append_left]
      cases hx : eV.symm i with
      | inl _ =>
        simp only [vWeight]
        rw [← map_one (C : K →+* MvPolynomial (Fin P) K)]
        exact (computedWithin_C 1).mono (by omega)
      | inr q =>
        rcases q with ⟨c, z⟩
        simp only [vWeight]
        let filt := t.filter fun ψ => decide (profMatchesPartial c z (formulaYVars P Q ψ))
        have hfilt_len : filt.length ≤ t.length := List.length_filter_le ..
        have hcw_elem : ∀ p ∈ filt.map (fun ψ =>
            projection (booleanAssignment (profBool (formulaYVars P Q ψ) c)) (formulaPoly ψ)),
            ComputedWithin p (2 * L + 1) := by
          intro p hp
          obtain ⟨ψ, hψf, rfl⟩ := List.mem_map.mp hp
          have hψ : ψ ∈ t := (List.mem_filter.mp hψf).1
          have hsz : ψ.size < L :=
            (Formula.size_lt_pow_depth (ht ψ hψ).1 le_rfl).trans_le
              (Nat.pow_le_pow_right (by omega) (ht ψ hψ).2)
          exact (computedWithin_projection_formulaPoly ψ (ht ψ hψ).1 _).mono (by omega)
        have hcw := computedWithin_list_prod _ hcw_elem
        rw [List.length_map] at hcw
        exact hcw.mono (Nat.add_le_add_right (Nat.mul_le_mul_right _ hfilt_len) 1)
    | right p =>
      simp only [h, Fin.append_right]
      split_ifs
      · rw [← map_one (C : K →+* MvPolynomial (Fin P) K)]
        exact (computedWithin_C 1).mono (by omega)
      · rw [← map_zero (C : K →+* MvPolynomial (Fin P) K)]
        exact (computedWithin_C 0).mono (by omega)

end IntervalProfile

/-! ### Main Section 7 Theorems: `VW[1]`-hardness and completeness of `Clique` -/

section CliqueCompleteness

variable {K : Type u} [CommRing K]

/-- Every weight-`k` Boolean sum of a constant-depth weft-`≤ 1` polynomial-size unbounded
arithmetic circuit family fpt-c-reduces to `cliqueFamily K`. -/
private theorem weightKSumFamily_isFptCReduction_clique {p q : ℕ → ℕ} {d : ℕ}
    (c : ∀ n, Circuit (unboundedArithSignature K) (p n + q n) 1)
    (hq : PolynomiallyBounded q)
    (hsize : PolynomiallyBounded fun n => unboundedSize (c n))
    (hdepth : ∀ n, (c n).depth ≤ d)
    (hweft : ∀ n, (c n).weft ≤ 1) :
    IsFptCReduction (weightKSumFamily p q fun n => unboundedPolynomial (c n) 0)
      (cliqueFamily K) := by
  classical
  let L : ℕ := 2 ^ d
  have hclVars : PolynomiallyBounded (cliqueFamily K).vars :=
    PolynomiallyBounded.id.add (PolynomiallyBounded.id.mul PolynomiallyBounded.id)
  let qBound : ℕ → ℕ := fun n => (q n + 1) ^ (2 * L + 1)
  have hqBound : PolynomiallyBounded qBound :=
    (hq.add (PolynomiallyBounded.const 1)).pow (2 * L + 1)
  let sBound : ℕ → ℕ := fun k => k + (L + 1) * (2 * k + 1) ^ L
  let tBound : ℕ → ℕ := fun k => k + (L + 1) * (2 * k + 1) ^ L
  let bTerms : ℕ → ℕ → ℕ := fun n _ => (unboundedSize (c n) + 2) ^ L
  have hbTerms : FptBounded bTerms :=
    FptBounded.of_poly ((hsize.add (PolynomiallyBounded.const 2)).pow L)
  let bSize : ℕ → ℕ → ℕ := fun n _ =>
    (L * (unboundedSize (c n) + 1)) * (2 * L + 2) + 1
  have hbSize : FptBounded bSize :=
    FptBounded.of_poly
      ((((PolynomiallyBounded.const L).mul
        (hsize.add (PolynomiallyBounded.const 1))).mul
        (PolynomiallyBounded.const (2 * L + 2))).add (PolynomiallyBounded.const 1))
  refine isFptCReduction_of_linearComb hclVars qBound sBound tBound hqBound
    bTerms bSize hbTerms hbSize fun n k => ?_
  let F : Formula (unboundedArithSignature K) (p n + q n) := (c n).toFormula 0
  have hFpoly : formulaPoly F = unboundedPolynomial (c n) 0 :=
    (c n).eval_toFormula 0 (unboundedArithInterpWith C) X
  have hFdepth : F.depth ≤ d := ((c n).depth_toFormula_le 0).trans (hdepth n)
  have hFweft : F.depthWith (largeGateCost (unboundedArithSignature K)) ≤ 1 :=
    ((c n).depthWith_toFormula_le 0 _).trans (hweft n)
  have hFfan : F.FanInAtMost (unboundedSize (c n)) :=
    (c n).fanInAtMost_toFormula 0 (circuit_fanInAtMost_unboundedSize (c n))
  obtain ⟨terms, hTermsEval, hTermsLen, hTermsMem⟩ := exists_weftOne_sum_prod F hFweft hFfan
  let N := Fintype.card (CliqueVert (q n) k L)
  let K' := k + Fintype.card (Prof k L)
  have hNle : N ≤ qBound n * sBound k := by
    rw [mul_comm]
    exact card_CliqueVert_le (q n) k L
  have hK'le : K' ≤ tBound k := Nat.add_le_add_left (card_Prof_le k L) k
  have hEach : ∀ idx : Fin terms.length,
      ∃ h : Fin (N + N * N) → MvPolynomial (Fin (p n)) K,
        aeval h (cliquePoly K N K') =
          weightKBooleanSum (q n) k (((terms.get idx).map formulaPoly).prod) ∧
        ∀ j : Fin (N + N * N),
          ∃ circ : Circuit (arithSignature K) (p n) 1,
            circ.polynomial 0 = h j ∧ circ.size ≤ bSize n k := fun idx => by
    have htmem := hTermsMem (terms.get idx) (List.get_mem terms idx)
    have htψ : ∀ ψ ∈ terms.get idx, ψ.FanInAtMost 2 ∧ ψ.depth ≤ d := fun ψ hψ =>
      ⟨(htmem.2 ψ hψ).1, (htmem.2 ψ hψ).2.trans hFdepth⟩
    obtain ⟨h, hEval, hCW⟩ := exists_clique_subst_of_prod (K := K) (terms.get idx) htψ
    refine ⟨h, hEval, fun j => ?_⟩
    have htlen : (terms.get idx).length ≤ L * (unboundedSize (c n) + 1) :=
      htmem.1.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hFdepth))
    have hcw' : ComputedWithin (h j) (bSize n k) :=
      (hCW j).mono (Nat.add_le_add_right (Nat.mul_le_mul_right _ htlen) 1)
    exact exists_circuit_of_computedWithin hcw'
  choose hs hEval hCirc using hEach
  refine ⟨terms.length, hTermsLen.trans (Nat.pow_le_pow_right (by omega)
    (Nat.pow_le_pow_right (by omega) hFdepth)),
    fun _ => (1 : K), fun _ => N, fun _ => K', hs, fun _ => hNle, fun _ => hK'le, hCirc, ?_⟩
  change weightKBooleanSum (q n) k (unboundedPolynomial (c n) 0) =
    ∑ idx : Fin terms.length, (C (1 : K) : MvPolynomial (Fin (p n)) K) *
      aeval (hs idx) (cliquePoly K N K')
  simp_rw [map_one, one_mul, hEval]
  rw [← hFpoly, ← hTermsEval]
  simp_rw [weightKBooleanSum_eq_sum]
  have hmap : ∀ e : Fin (q n) → Bool,
      projection (booleanAssignment e) (terms.map fun t => (t.map formulaPoly).prod).sum =
        ∑ idx : Fin terms.length,
          projection (booleanAssignment e) (((terms.get idx).map formulaPoly).prod) := fun e => by
    rw [map_list_sum, List.map_map, ← List.sum_ofFn]
    congr 1
    exact List.ext_get (by simp) (by simp)
  simp_rw [hmap]
  exact Finset.sum_comm

/-- **Section 7 (Hardness)**: Over every commutative ring `K`, `cliqueFamily K` is `VW[1]`-hard
under fpt-c-reductions (`≤_c^{fpt}`). -/
theorem cliqueFamily_isVWHardC : IsVWHardC 1 (cliqueFamily K) := by
  intro g hg
  obtain ⟨_, p, q, d, c, hp, hq, hsize, _, hdepth, hweft, hsubst⟩ := hg
  have h1 : IsFptCReduction g (weightKSumFamily p q fun n => unboundedPolynomial (c n) 0) :=
    hsubst.to_isFptCReduction hp
  have h2 : IsFptCReduction (weightKSumFamily p q fun n => unboundedPolynomial (c n) 0)
      (cliqueFamily K) :=
    weightKSumFamily_isFptCReduction_clique c hq hsize hdepth hweft
  exact h1.trans h2

/-- **Section 7 (Completeness)**: Over every commutative ring `K`, `cliqueFamily K` is
`VW[1]`-complete under fpt-c-reductions (`≤_c^{fpt}`). -/
theorem cliqueFamily_isVWCompleteC : IsVWCompleteC 1 (cliqueFamily K) :=
  ⟨cliqueFamily_mem_VW_one, cliqueFamily_isVWHardC⟩

end CliqueCompleteness

end Papers.lipics_ipec_2019_3
