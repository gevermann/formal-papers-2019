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

public import Papers.lipics_stacs_2019_41.DeMorganAdapters
public import CslibFrontier.Computability.Circuit.BipartiteMatching
public import CslibFrontier.Computability.Circuit.Boolean.PopulationCount
import CslibFrontier.Computability.Circuit.Monotone.BipartiteMatching.Asymptotic
import CslibFrontier.Computability.Complexity.Problems.BipartitePerfectMatching.Membership
import CslibFrontier.Computability.Circuit.Boolean.PolynomialTime
import CslibFrontier.Computability.Circuit.Boolean.PPoly
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Motivating Upper and Separation Bounds (Appendix A.1 and Appendix A.3)

This module formalizes:

1. **Example A.1 (`orPerm`, `example_a_1`)**: The monotone Boolean function `OR_{r²} Per_m` on
   `r ^ 2 * m ^ 2` variables has super-polynomial monotone circuit complexity
   `2 ^ ((Nat.log 2 m / 16) ^ 2)` (via Razborov's lower bound for `bipartitePerfectMatching`),
   yet admits a polynomial-size DeMorgan circuit of negation width at most `m ^ 2` (via
   `BipartitePerfectMatching ∈ P ⊆ P/poly`, `booleanToDeMorgan`, `embedDeMorgan`, and
   `orListDeMorgan`).
2. **Claim A.5 (`claim_a_5`)**: For all `n, k : ℕ`, the threshold function `Th_k^n`
   (`Cslib.Circuits.threshold n k`) is computed by a DeMorgan circuit of linear size `O(n + 1)`
   and negation width at most `k ^ 3`.
-/

public section

namespace Papers.lipics_stacs_2019_41

open Cslib Cslib.Circuits Cslib.Circuits.Monotone Finset

/-! ### Part 1: Example A.1 — Disjoint OR of Logical Permanents (`OR_{r²} Per_m`) -/

section ExampleA1

/-- The monotone Boolean function `OR_{r²} Per_m` on `r * r * (m * m)` variables: accepts if and
only if at least one of the `r ^ 2` disjoint `m × m` submatrices has a perfect matching. -/
@[expose] def orPerm (r m : ℕ) : BooleanFunction (r * r * (m * m)) :=
  fun x => decide (∃ b : Fin (r * r),
    bipartitePerfectMatching m (fun e => x (finProdFinEquiv (b, e))) = true)

theorem monotone_orPerm (r m : ℕ) : Monotone (orPerm r m) := by
  intro x y hxy
  simp only [orPerm, Bool.le_iff_imp, decide_eq_true_eq]
  rintro ⟨b, hb⟩
  refine ⟨b, Bool.eq_true_of_true_le ?_⟩
  rw [← hb]
  exact monotone_bipartitePerfectMatching fun e => hxy (finProdFinEquiv (b, e))

/-- Helper: on the all-false `m × m` bipartite graph (`1 ≤ m`), there is no perfect matching. -/
private theorem bipartitePerfectMatching_false {m : ℕ} (hm : 1 ≤ m) :
    bipartitePerfectMatching m (fun _ => false) = false := by
  rw [Bool.eq_false_iff, ne_eq, bipartitePerfectMatching_eq_true_iff]
  rintro ⟨σ, hσ⟩
  have h0 := hσ ⟨0, hm⟩
  simp [BipartiteMatching.graph] at h0

/-- **Example A.1 (Appendix A.1)**: There exists a universal constant `d : ℕ` such that for all
`r, m : ℕ`:
1. (**Monotone lower bound**, Razborov): If `1 ≤ r` and `320 ≤ Nat.log 2 m`, then every monotone
   circuit computing `orPerm r m` has size at least `2 ^ ((Nat.log 2 m / 16) ^ 2)`.
2. (**Bounded-negation-width DeMorgan upper bound**): `orPerm r m` is computed by a DeMorgan
   circuit of negation width at most `m * m` and size at most
   `r * r * (2 * d * (m * m + 1) ^ d + 4) + 1` (polynomial in `r` and `m`). -/
theorem example_a_1 :
    ∃ d : ℕ, ∀ r m : ℕ,
      (1 ≤ r → 320 ≤ Nat.log 2 m →
        ∀ M : MonotoneCircuit (r * r * (m * m)) 1,
          M.Computes Monotone.interpretation (single (orPerm r m)) →
          2 ^ ((Nat.log 2 m / 16) ^ 2) ≤ M.size) ∧
      (∃ C : DeMorganCircuit (r * r * (m * m)) 1,
        C.size ≤ r * r * (2 * d * (m * m + 1) ^ d + 4) + 1 ∧
        C.ComputesBool (orPerm r m) ∧
        C.HasNegWidth (orPerm r m) (m * m)) := by
  have hPPoly : Cslib.Complexity.BipartitePerfectMatching ∈ Boolean.PPoly :=
    Boolean.mem_PPolyOn_encBits_iff.mp
      (Boolean.P_subset_PPolyOn Cslib.Complexity.BipartitePerfectMatching.mem_P)
  obtain ⟨d, hSIZE⟩ := Boolean.mem_PPoly_iff_exists_mem_SIZE.mp hPPoly
  refine ⟨d, fun r m => ⟨?_, ?_⟩⟩
  · intro hr hm M hM
    have hr2 : 0 < r * r := Nat.mul_pos hr hr
    have hm1 : 1 ≤ m := by
      by_contra h
      have hm0 : m = 0 := by omega
      subst hm0
      simp at hm
    let restrictAdapter : Circuit Monotone.signature (m * m) (r * r * (m * m)) :=
      (Circuit.wiring Monotone.signature fun idx : Fin (r * r * (m * m)) =>
        let p := finProdFinEquiv.symm idx
        if p.1.1 = 0 then Fin.castAdd 1 p.2 else Fin.natAdd (m * m) 0).comp
        ((Circuit.id Monotone.signature (m * m)).append
          (Circuit.oneGate (Op.const false) Fin.elim0))
    let M' : MonotoneCircuit (m * m) 1 := M.comp restrictAdapter
    have hM'_size : M'.size = M.size + 1 := by
      simp only [M', restrictAdapter, Circuit.size_comp, Circuit.size_wiring,
        Circuit.size_append, Circuit.size_oneGate]
      omega
    have hM'_comp : M'.Computes Monotone.interpretation (single (bipartitePerfectMatching m)) := by
      intro y
      funext o
      rw [Fin.eq_zero o]
      have hM_ev := congrFun (hM (restrictAdapter.eval Monotone.interpretation y)) 0
      dsimp only [M']
      rw [Circuit.eval_comp, hM_ev, Cslib.Circuits.single_apply, Cslib.Circuits.single_apply]
      dsimp only [orPerm]
      rw [Bool.eq_iff_iff, decide_eq_true_eq]
      have hrad : ∀ (b : Fin (r * r)) (e : Fin (m * m)),
          restrictAdapter.eval Monotone.interpretation y (finProdFinEquiv (b, e)) =
            if b.1 = 0 then y e else false := by
        intro b e
        simp only [restrictAdapter, Circuit.eval_comp, Circuit.eval_wiring, Circuit.eval_append,
          Function.comp_apply, Function.comp_id, Equiv.symm_apply_apply]
        split_ifs
        · simp [Fin.append_left]
        · simp [Fin.append_right, Circuit.eval_oneGate, Monotone.interpretation]
      constructor
      · rintro ⟨b, hb⟩
        by_cases hb0 : b.1 = 0
        · have heq : (fun e => restrictAdapter.eval Monotone.interpretation y
              (finProdFinEquiv (b, e))) = y := funext fun e => by simp [hrad, hb0]
          rwa [heq] at hb
        · have heq : (fun e => restrictAdapter.eval Monotone.interpretation y
              (finProdFinEquiv (b, e))) = fun _ => false :=
            funext fun e => by simp [hrad, hb0]
          rw [heq, bipartitePerfectMatching_false hm1] at hb
          cases hb
      · intro hy
        refine ⟨⟨0, hr2⟩, ?_⟩
        have heq : (fun e => restrictAdapter.eval Monotone.interpretation y
            (finProdFinEquiv (⟨0, hr2⟩, e))) = y := funext fun e => by rw [hrad]; simp
        rwa [heq]
    have hlb := two_pow_sq_lt_size_of_computes_bipartitePerfectMatching hm hM'_comp
    omega
  · have hcomp_le : complexity Boolean.interpretation
        (single (bipartitePerfectMatching m)) ≤ d * (m * m + 1) ^ d := by
      have h := hSIZE (m * m)
      rwa [Cslib.Complexity.BipartitePerfectMatching.slice_mul_self] at h
    obtain ⟨B, hBcomp, hBsize⟩ :=
      exists_computes_size_eq_complexity (I := Boolean.interpretation)
        (f := single (bipartitePerfectMatching m))
    have hB_le : B.size ≤ d * (m * m + 1) ^ d := hBsize.le.trans hcomp_le
    let D : DeMorganCircuit (m * m) 1 := booleanToDeMorgan B
    let copy (b : Fin (r * r)) : DeMorganCircuit (r * r * (m * m)) 1 :=
      embedDeMorgan (fun e : Fin (m * m) => some (finProdFinEquiv (b, e))) D
    let C : DeMorganCircuit (r * r * (m * m)) 1 := orListDeMorgan (List.ofFn copy)
    have hC_eval : C.ComputesBool (orPerm r m) := by
      intro x
      simp only [DeMorganCircuit.evalBool_eq, C, eval_orListDeMorgan, orPerm]
      rw [Bool.eq_iff_iff, List.any_eq_true, decide_eq_true_eq]
      simp only [List.mem_ofFn, exists_exists_eq_and]
      refine exists_congr fun b => ?_
      simp only [copy, eval_embedDeMorgan, Option.elim_some, D, eval_booleanToDeMorgan]
      have hBe := congrFun (hBcomp fun e => x (finProdFinEquiv (b, e))) 0
      simpa [Cslib.Circuits.single_apply] using congrArg (· = true) hBe
    refine ⟨C, ?_, hC_eval, ?_⟩
    · have hsz := size_orListDeMorgan_le (List.ofFn copy)
      have hcopy_sz : ∀ b : Fin (r * r), (copy b).size = 2 * B.size + 3 := fun b => by
        simp only [copy, size_embedDeMorgan, D, size_booleanToDeMorgan]
      have hsum : ((List.ofFn copy).map Circuit.size).sum = r * r * (2 * B.size + 3) := by
        rw [List.map_ofFn, List.sum_ofFn]
        simp [hcopy_sz]
      rw [hsum, List.length_ofFn, mul_one] at hsz
      have hmul : r * r * (2 * B.size + 3) + r * r ≤ r * r * (2 * d * (m * m + 1) ^ d + 4) := by
        have hstep : 2 * B.size + 4 ≤ 2 * d * (m * m + 1) ^ d + 4 := by
          rw [show 2 * d * (m * m + 1) ^ d = 2 * (d * (m * m + 1) ^ d) by ring]
          omega
        calc r * r * (2 * B.size + 3) + r * r = r * r * (2 * B.size + 4) := by ring
          _ ≤ r * r * (2 * d * (m * m + 1) ^ d + 4) := Nat.mul_le_mul_left _ hstep
      dsimp only [C]
      omega
    · refine DeMorganCircuit.hasNegWidth_of_forall_nonzero hC_eval fun t ht _ => ?_
      obtain ⟨L, hL, htL⟩ := mem_producedTermsAt_orListDeMorgan (List.ofFn copy) 0 ht
      rw [List.mem_ofFn] at hL
      obtain ⟨b, rfl⟩ := hL
      exact negCount_le_of_mem_producedTermsAt_embedDeMorgan _ D 0 htL

end ExampleA1

/-! ### Part 2: Claim A.5 — Linear-Size Circuits for `Th_k^n` of Negation Width `k ^ 3` -/

section ClaimA5

/-- Pack `k` single-output Boolean circuits on `N` inputs into one `k`-output Boolean circuit. -/
private def packBoolSingle {N : ℕ} :
    ∀ {k : ℕ}, (Fin k → Circuit Boolean.signature N 1) → Circuit Boolean.signature N k
  | 0, _ => Circuit.wiring Boolean.signature Fin.elim0
  | k + 1, gs =>
    (Circuit.wiring Boolean.signature fun i : Fin (k + 1) =>
      Fin.cases (Fin.castAdd k 0) (Fin.natAdd 1) i).comp
      ((gs 0).append (packBoolSingle fun i => gs i.succ))

private theorem size_packBoolSingle {N : ℕ} :
    ∀ {k : ℕ} (gs : Fin k → Circuit Boolean.signature N 1),
      (packBoolSingle gs).size = ∑ i : Fin k, (gs i).size
  | 0, _ => by simp [packBoolSingle]
  | k + 1, gs => by
    simp only [packBoolSingle, Circuit.size_comp, Circuit.size_wiring, Circuit.size_append,
      size_packBoolSingle, Fin.sum_univ_succ]
    omega

private theorem eval_packBoolSingle {N : ℕ} :
    ∀ {k : ℕ} (gs : Fin k → Circuit Boolean.signature N 1) (x : BitString N) (i : Fin k),
      (packBoolSingle gs).eval Boolean.interpretation x i =
        (gs i).eval Boolean.interpretation x 0
  | 0, _, _, i => i.elim0
  | k + 1, gs, x, i => by
    simp only [packBoolSingle, Circuit.eval_comp, Circuit.eval_wiring, Circuit.eval_append,
      Function.comp_apply]
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [Fin.append_left]
    · simp only [Fin.cases_succ, Fin.append_right]
      exact eval_packBoolSingle (fun r => gs r.succ) x j

/-- Elementary inequality `k * k + 1 ≤ 2 ^ (2 * k)` for `1 ≤ k`, yielding
`Nat.clog 2 (k * k + 1) ≤ 2 * k`. -/
private theorem sq_add_one_le_two_pow_two_mul : ∀ k : ℕ, 1 ≤ k → k * k + 1 ≤ 2 ^ (2 * k)
  | 0, hk => by omega
  | 1, _ => by norm_num
  | k + 2, _ => by
    have ih := sq_add_one_le_two_pow_two_mul (k + 1) (by omega)
    have hpow : 2 ^ (2 * (k + 2)) = 4 * 2 ^ (2 * (k + 1)) := by
      rw [show 2 * (k + 2) = 2 * (k + 1) + 2 by omega, pow_add]; ring
    have hquad : (k + 2) * (k + 2) + 1 ≤ 4 * ((k + 1) * (k + 1) + 1) := by nlinarith
    omega

/-- Simultaneous Boolean circuit computing `Th_1^{k²}, ..., Th_k^{k²}` (indexed by `r : Fin k`,
outputting `threshold (k * k) (r.1 + 1)`) using a single `populationCountCircuit (k * k)` followed
by `k` comparators. -/
private def blockThreshPos (k : ℕ) : Circuit Boolean.signature (k * k) k :=
  let s := k * k
  let w := Nat.clog 2 (s + 1) + 1
  let cmp (r : Fin k) : Circuit Boolean.signature w 1 :=
    have hlt : r.1 + 1 < 2 ^ w := by
      have hr : r.1 + 1 ≤ s := by
        have : r.1 + 1 ≤ k := r.isLt
        have : k ≤ k * k := Nat.le_mul_self k
        omega
      exact (Nat.lt_succ_of_le hr).trans_le
        ((Nat.le_pow_clog Nat.one_lt_two (s + 1)).trans
          (Nat.pow_le_pow_right (by omega : 1 ≤ (2 : ℕ)) (Nat.le_succ _)))
    (Boolean.leCircuit w).comp
      ((Boolean.wordConstCircuit w ((BitString.equivFin w).symm ⟨r.1 + 1, hlt⟩)).append
        (Circuit.id Boolean.signature w))
  (packBoolSingle cmp).comp (Boolean.populationCountCircuit s)

private theorem size_blockThreshPos_le (k : ℕ) (hk : 1 ≤ k) :
    (blockThreshPos k).size ≤ 945 * (k * k) := by
  have hclog : Nat.clog 2 (k * k + 1) ≤ 2 * k :=
    Nat.clog_le_of_le_pow (sq_add_one_le_two_pow_two_mul k hk)
  set w := Nat.clog 2 (k * k + 1) + 1
  have hw : w ≤ 2 * k + 1 := by omega
  have hpop := Boolean.size_populationCountCircuit_le (k * k)
  have hsz : (blockThreshPos k).size ≤
      k * (5 * w + 3) + (Boolean.populationCountCircuit (k * k)).size := by
    simp only [blockThreshPos, Circuit.size_comp, size_packBoolSingle]
    rw [Nat.add_comm]
    refine Nat.add_le_add_right ?_ _
    calc ∑ r : Fin k, _
        ≤ ∑ _r : Fin k, (5 * w + 3) := Finset.sum_le_sum fun r _ => by
          simp only [Circuit.size_append, Circuit.size_wiring,
            Boolean.size_leCircuit, Boolean.size_wordConstCircuit]
          omega
      _ = k * (5 * w + 3) := by simp
  have hk_mul : k * (5 * w + 3) ≤ k * (5 * (2 * k + 1) + 3) :=
    Nat.mul_le_mul_left k (by omega)
  have hs1 : 1 ≤ k * k := Nat.mul_pos hk hk
  have hk_le_s : k ≤ k * k := Nat.le_mul_self k
  nlinarith

private theorem eval_blockThreshPos (k : ℕ) (x : BitString (k * k)) (r : Fin k) :
    (blockThreshPos k).eval Boolean.interpretation x r = threshold (k * k) (r.1 + 1) x := by
  simp only [blockThreshPos, Circuit.eval_comp, eval_packBoolSingle, Circuit.eval_append,
    Boolean.eval_wordConstCircuit, Boolean.eval_leCircuit, Circuit.eval_wiring,
    Function.comp_id, threshold, Equiv.apply_symm_apply, Fin.le_iff_val_le_val,
    Boolean.val_eval_populationCountCircuit]

/-- Helper: one DP coordinate `P_l ∨ ⋁_{r=1}^{m} (P_{l - r} ∧ Q_r)` on inputs
`(P_0, ..., P_k)` and `(Q_1, ..., Q_k)`, parameterized by `m ≤ l ≤ k`. -/
private def dpCoordLoop (k l : ℕ) (hl : l ≤ k) :
    (m : ℕ) → m ≤ l → Circuit Monotone.signature ((k + 1) + k) 1
  | 0, _ => Circuit.wiring Monotone.signature fun _ : Fin 1 =>
      Fin.castAdd k ⟨l, Nat.lt_succ_of_le hl⟩
  | m + 1, hm =>
    let pair : Circuit Monotone.signature ((k + 1) + k) 1 :=
      (Circuit.oneGate Op.and (fun i : Fin 2 => i)).comp
        (Circuit.wiring Monotone.signature fun i : Fin 2 =>
          if i = 0 then Fin.castAdd k ⟨l - (m + 1), by omega⟩
          else Fin.natAdd (k + 1) ⟨m, by omega⟩)
    (Circuit.oneGate Op.or (fun i : Fin 2 => i)).comp
      ((dpCoordLoop k l hl m (by omega)).append pair)

private theorem size_dpCoordLoop (k l : ℕ) (hl : l ≤ k) :
    ∀ (m : ℕ) (hm : m ≤ l), (dpCoordLoop k l hl m hm).size = 2 * m
  | 0, _ => by simp [dpCoordLoop]
  | m + 1, hm => by
    simp only [dpCoordLoop, Circuit.size_comp, Circuit.size_oneGate, Circuit.size_append,
      Circuit.size_wiring, size_dpCoordLoop k l hl m (by omega)]
    omega

private theorem eval_dpCoordLoop_bool (k l : ℕ) (hl : l ≤ k)
    (p : Fin (k + 1) → Bool) (q : Fin k → Bool) :
    ∀ (m : ℕ) (hm : m ≤ l),
      (dpCoordLoop k l hl m hm).eval Monotone.interpretation (Fin.append p q) 0 = true ↔
        (p ⟨l, Nat.lt_succ_of_le hl⟩ = true ∨
          ∃ (r : ℕ) (hr : 1 ≤ r ∧ r ≤ m),
            p ⟨l - r, by omega⟩ = true ∧ q ⟨r - 1, by omega⟩ = true)
  | 0, _ => by
    simp only [dpCoordLoop, Circuit.eval_wiring, Function.comp_apply, Fin.append_left]
    constructor
    · exact Or.inl
    · rintro (h | ⟨r, ⟨hr1, hr0⟩, _⟩)
      · exact h
      · omega
  | m + 1, hm => by
    simp only [dpCoordLoop, Circuit.eval_comp, Circuit.eval_oneGate, Circuit.eval_append,
      Circuit.eval_wiring, Monotone.interpretation]
    rw [show (0 : Fin (1 + 1)) = Fin.castAdd 1 0 from rfl,
      show (1 : Fin (1 + 1)) = Fin.natAdd 1 0 from rfl,
      Fin.append_left, Fin.append_right]
    have hpair :
        (Circuit.oneGate Op.and (fun i : Fin 2 => i)).eval Monotone.interpretation
          (Fin.append p q ∘ fun i : Fin 2 =>
            if i = Fin.castAdd 1 0 then Fin.castAdd k ⟨l - (m + 1), by omega⟩
            else Fin.natAdd (k + 1) ⟨m, by omega⟩) 0 =
        (p ⟨l - (m + 1), by omega⟩ && q ⟨m, by omega⟩) := by
      simp only [Circuit.eval_oneGate, Monotone.interpretation, Function.comp_apply]
      have h0 : ((0 : Fin 2) = Fin.castAdd 1 0) = True := by decide
      have h1 : ((1 : Fin 2) = Fin.castAdd 1 0) = False := by decide
      simp only [h0, h1, ↓reduceIte, Fin.append_left, Fin.append_right]
    rw [Bool.or_eq_true, eval_dpCoordLoop_bool k l hl p q m (by omega), hpair, Bool.and_eq_true]
    constructor
    · rintro ((hp | ⟨r, ⟨hr1, hrm⟩, hpr, hqr⟩) | ⟨hpm, hqm⟩)
      · exact Or.inl hp
      · exact Or.inr ⟨r, ⟨hr1, by omega⟩, hpr, hqr⟩
      · exact Or.inr ⟨m + 1, ⟨by omega, le_rfl⟩, hpm, hqm⟩
    · rintro (hp | ⟨r, ⟨hr1, hrm⟩, hpr, hqr⟩)
      · exact Or.inl (Or.inl hp)
      · by_cases hreq : r = m + 1
        · subst hreq
          exact Or.inr ⟨hpr, hqr⟩
        · exact Or.inl (Or.inr ⟨r, ⟨hr1, by omega⟩, hpr, hqr⟩)

private theorem negCount_eval_dpCoordLoop_terms {n s : ℕ} (k l : ℕ) (hl : l ≤ k)
    (pT : Fin (k + 1) → Finset (Term n)) (qT : Fin k → Finset (Term n))
    (hpT : ∀ i : Fin (k + 1), ∀ t ∈ pT i, t.negCount ≤ i.1 * s)
    (hqT : ∀ r : Fin k, ∀ t ∈ qT r, t.negCount ≤ s) :
    ∀ (m : ℕ) (hm : m ≤ l) (t : Term n),
      t ∈ (dpCoordLoop k l hl m hm).eval (termInterpretation n) (Fin.append pT qT) 0 →
        t.negCount ≤ l * s
  | 0, _, t, ht => by
    simp only [dpCoordLoop, Circuit.eval_wiring, Function.comp_apply, Fin.append_left] at ht
    exact hpT ⟨l, Nat.lt_succ_of_le hl⟩ t ht
  | m + 1, hm, t, ht => by
    simp only [dpCoordLoop, Circuit.eval_comp, Circuit.eval_oneGate, Circuit.eval_append,
      Circuit.eval_wiring, termInterpretation, Finset.mem_union] at ht
    rw [show (0 : Fin (1 + 1)) = Fin.castAdd 1 0 from rfl,
      show (1 : Fin (1 + 1)) = Fin.natAdd 1 0 from rfl,
      Fin.append_left, Fin.append_right] at ht
    rcases ht with hprev | hpair
    · exact negCount_eval_dpCoordLoop_terms k l hl pT qT hpT hqT m (by omega) t hprev
    · simp only [Circuit.eval_oneGate, termInterpretation, mem_termMul,
        Function.comp_apply] at hpair
      obtain ⟨t₁, ht₁, t₂, ht₂, rfl⟩ := hpair
      have h0 : ((0 : Fin 2) = Fin.castAdd 1 0) = True := by decide
      have h1_eq : ((1 : Fin 2) = Fin.castAdd 1 0) = False := by decide
      simp only [h0, ↓reduceIte, Fin.append_left] at ht₁
      simp only [h1_eq, ↓reduceIte, Fin.append_right] at ht₂
      have h1 := hpT ⟨l - (m + 1), by omega⟩ t₁ ht₁
      dsimp only at h1
      have h2 := hqT ⟨m, by omega⟩ t₂ ht₂
      have hmul : (t₁.mul t₂).negCount ≤ t₁.negCount + t₂.negCount := Finset.card_union_le _ _
      have hle : (l - (m + 1)) * s + s ≤ l * s := by
        have : (l - (m + 1)) + 1 ≤ l := by omega
        calc (l - (m + 1)) * s + s = ((l - (m + 1)) + 1) * s := by ring
          _ ≤ l * s := Nat.mul_le_mul_right s this
      omega

/-- Pack `k` single-output monotone circuits on `N` inputs into one `k`-output monotone circuit. -/
private def packMonoSingle {N : ℕ} :
    ∀ {k : ℕ}, (Fin k → Circuit Monotone.signature N 1) → Circuit Monotone.signature N k
  | 0, _ => Circuit.wiring Monotone.signature Fin.elim0
  | k + 1, gs =>
    (Circuit.wiring Monotone.signature fun i : Fin (k + 1) =>
      Fin.cases (Fin.castAdd k 0) (Fin.natAdd 1) i).comp
      ((gs 0).append (packMonoSingle fun i => gs i.succ))

private theorem size_packMonoSingle {N : ℕ} :
    ∀ {k : ℕ} (gs : Fin k → Circuit Monotone.signature N 1),
      (packMonoSingle gs).size = ∑ i : Fin k, (gs i).size
  | 0, _ => by simp [packMonoSingle]
  | k + 1, gs => by
    simp only [packMonoSingle, Circuit.size_comp, Circuit.size_wiring, Circuit.size_append,
      size_packMonoSingle, Fin.sum_univ_succ]
    omega

private theorem eval_packMonoSingle {N : ℕ} {U : Type*}
    (I : Interpretation Monotone.signature U) :
    ∀ {k : ℕ} (gs : Fin k → Circuit Monotone.signature N 1) (inp : Fin N → U) (i : Fin k),
      (packMonoSingle gs).eval I inp i = (gs i).eval I inp 0
  | 0, _, _, i => i.elim0
  | k + 1, gs, inp, i => by
    simp only [packMonoSingle, Circuit.eval_comp, Circuit.eval_wiring, Circuit.eval_append,
      Function.comp_apply]
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [Fin.append_left]
    · simp only [Fin.cases_succ, Fin.append_right]
      exact eval_packMonoSingle I (fun r => gs r.succ) inp j

/-- One monotone DP transition layer `(P_0..P_k, Q_1..Q_k) ↦ (P'_0..P'_k)` of size `≤ 2 * k * k`. -/
private def dpStepLayer (k : ℕ) : Circuit Monotone.signature ((k + 1) + k) (k + 1) :=
  packMonoSingle fun l : Fin (k + 1) => dpCoordLoop k l.1 (Nat.lt_succ_iff.mp l.isLt) l.1 le_rfl

private theorem size_dpStepLayer_le (k : ℕ) : (dpStepLayer k).size ≤ 2 * k * k := by
  simp only [dpStepLayer, size_packMonoSingle, size_dpCoordLoop]
  have hsum : ∑ l : Fin (k + 1), 2 * l.1 = k * (k + 1) := by
    rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun i => i) (k + 1)]
    have htri := Finset.sum_range_id_mul_two (k + 1)
    have hmul : 2 * ∑ i ∈ Finset.range (k + 1), i = (k + 1) * k := by
      rw [mul_comm, htri]; simp
    linarith
  rw [hsum]
  cases k with
  | zero => simp
  | succ k' => nlinarith

/-- Initial DP state `P^0`: `P_0^0 = true`, `P_{l+1}^0 = false` (size 2, zero negated literals). -/
private def dpInit (n k : ℕ) : DeMorganCircuit n (k + 1) :=
  (Circuit.wiring Monotone.signature fun l : Fin (k + 1) =>
    if l.1 = 0 then Fin.castAdd 1 0 else Fin.natAdd 1 0).comp
    ((Circuit.oneGate (Op.const true) Fin.elim0).append
      (Circuit.oneGate (Op.const false) Fin.elim0))

private theorem size_dpInit (n k : ℕ) : (dpInit n k).size = 2 := by
  simp [dpInit]

private theorem eval_dpInit_bool (n k : ℕ) (x : BitString n) (l : Fin (k + 1)) :
    (dpInit n k).eval Monotone.interpretation (dualInput x) l = decide (l.1 = 0) := by
  simp only [dpInit, Circuit.eval_comp, Circuit.eval_wiring, Circuit.eval_append,
    Function.comp_apply]
  split_ifs with h0
  · rw [Fin.append_left]
    simp [Circuit.eval_oneGate, Monotone.interpretation, h0]
  · rw [Fin.append_right]
    simp [Circuit.eval_oneGate, Monotone.interpretation, h0]

private theorem negCount_dpInit_terms (n k s : ℕ) (l : Fin (k + 1)) (t : Term n)
    (ht : t ∈ (dpInit n k).producedTermsAt l) : t.negCount ≤ l.1 * s := by
  rw [DeMorganCircuit.producedTermsAt_eq] at ht
  simp only [dpInit, Circuit.eval_comp, Circuit.eval_wiring, Circuit.eval_append,
    Function.comp_apply] at ht
  split_ifs at ht with h0
  · rw [Fin.append_left] at ht
    simp only [Circuit.eval_oneGate, termInterpretation_const_true, Finset.mem_singleton] at ht
    subst ht
    simp [Term.negCount_eq, Term.one_neg]
  · rw [Fin.append_right] at ht
    simp [Circuit.eval_oneGate, termInterpretation_const_false] at ht

/-- Recursive DP circuit after processing the first `j` blocks of length `s = k * k`. -/
private def dpCirc (n k : ℕ) (Q : ℕ → DeMorganCircuit n k) :
    ℕ → DeMorganCircuit n (k + 1)
  | 0 => dpInit n k
  | j + 1 => (dpStepLayer k).comp ((dpCirc n k Q j).append (Q j))

/-- Prefix Hamming weight of `x : BitString n` on indices `< j * s`. -/
private def prefixWeight {n : ℕ} (s : ℕ) (x : BitString n) (j : ℕ) : ℕ :=
  (Finset.univ.filter fun i : Fin n => i.1 < j * s ∧ x i = true).card

/-- **Claim A.5 (Appendix A.3)**: There exists a universal constant `c : ℕ` such that for ALL
`n, k : ℕ`, the threshold function `Th_k^n` (`Cslib.Circuits.threshold n k`) is computed by a
DeMorgan circuit of linear size `≤ c * (n + 1)` and negation width at most `k ^ 3`. -/
theorem claim_a_5 :
    ∃ c : ℕ, ∀ (n k : ℕ),
      ∃ C : DeMorganCircuit n 1,
        C.size ≤ c * (n + 1) ∧
        C.ComputesBool (threshold n k) ∧
        C.HasNegWidth (threshold n k) (k ^ 3) := by
  refine ⟨3800, fun n k => ?_⟩
  by_cases hk0 : k = 0
  · subst hk0
    let C : DeMorganCircuit n 1 := Circuit.oneGate (Op.const true) Fin.elim0
    have hC : C.ComputesBool (threshold n 0) := fun x => by
      simp [DeMorganCircuit.evalBool_eq, C, Circuit.eval_oneGate, Monotone.interpretation,
        threshold]
    refine ⟨C, by simp [C]; omega, hC,
      DeMorganCircuit.hasNegWidth_of_forall_nonzero hC fun t ht _ => ?_⟩
    simp only [DeMorganCircuit.producedTerms_eq, DeMorganCircuit.producedTermsAt_eq, C,
      Circuit.eval_oneGate, termInterpretation_const_true, Finset.mem_singleton] at ht
    subst ht
    simp [Term.negCount_eq, Term.one_neg]
  · have hk : 1 ≤ k := by omega
    by_cases hsmall : n < k * k
    · let C : DeMorganCircuit n 1 := booleanToDeMorgan (Boolean.linearThresholdCircuit n k)
      have hC : C.ComputesBool (threshold n k) := fun x => by
        simp only [DeMorganCircuit.evalBool_eq, C, eval_booleanToDeMorgan]
        exact congrFun (Boolean.eval_linearThresholdCircuit n k x) 0
      refine ⟨C, ?_, hC, DeMorganCircuit.hasNegWidth_of_forall_nonzero hC fun t _ _ => ?_⟩
      · have hsz := Boolean.size_linearThresholdCircuit_le n k
        simp only [C, size_booleanToDeMorgan]
        omega
      · have hle : t.negCount ≤ n := by
          simpa [Term.negCount_eq] using Finset.card_le_univ t.neg
        have hk3 : k * k ≤ k ^ 3 := by
          calc k * k = k * k * 1 := by ring
            _ ≤ k * k * k := Nat.mul_le_mul_left _ hk
            _ = k ^ 3 := by ring
        omega
    · push Not at hsmall
      set s : ℕ := k * k
      have hs : 1 ≤ s := Nat.mul_pos hk hk
      set m : ℕ := (n + s - 1) / s
      have hm_ge : n ≤ m * s := by
        have hmod := Nat.div_add_mod (n + s - 1) s
        have hlt := Nat.mod_lt (n + s - 1) hs
        have hmul : s * m = m * s := Nat.mul_comm s m
        have hdiv : s * m + (n + s - 1) % s = n + s - 1 := hmod
        omega
      have hm_le : m * s ≤ 2 * n := by
        have hmul : m * s ≤ n + s - 1 := Nat.div_mul_le_self (n + s - 1) s
        omega
      let Dblk : DeMorganCircuit s k := booleanToDeMorgan (blockThreshPos k)
      let blockMap (j : ℕ) : Fin s → Option (Fin n) := fun i =>
        if h : j * s + i.1 < n then some ⟨j * s + i.1, h⟩ else none
      let Q (j : ℕ) : DeMorganCircuit n k := embedDeMorgan (blockMap j) Dblk
      let DP : DeMorganCircuit n (k + 1) := dpCirc n k Q m
      let C : DeMorganCircuit n 1 :=
        (Circuit.wiring Monotone.signature fun _ : Fin 1 =>
          (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1))).comp DP
      have hQ_sz : ∀ j, (Q j).size ≤ 1893 * s := fun j => by
        have hbt := size_blockThreshPos_le k hk
        simp only [Q, size_embedDeMorgan, Dblk, size_booleanToDeMorgan]
        omega
      have hDP_sz : ∀ j, (dpCirc n k Q j).size ≤ 2 + j * (1895 * s) := by
        intro j
        induction j with
        | zero => simp [dpCirc, size_dpInit]
        | succ j ih =>
          simp only [dpCirc, Circuit.size_comp, Circuit.size_append]
          have h1 := size_dpStepLayer_le k
          have h2 := hQ_sz j
          have hstep : 2 * k * k = 2 * s := by dsimp only [s]; ring
          nlinarith
      have hQ_eval : ∀ (j : ℕ) (x : BitString n) (r : Fin k),
          (Q j).eval Monotone.interpretation (dualInput x) r =
            decide (r.1 + 1 ≤
              (Finset.univ.filter fun i : Fin n =>
                j * s ≤ i.1 ∧ i.1 < (j + 1) * s ∧ x i = true).card) := by
        intro j x r
        simp only [Q, eval_embedDeMorgan, Dblk, eval_booleanToDeMorgan, eval_blockThreshPos,
          threshold]
        congr 1
        simp only [BitString.weight]
        have hbij :
            (Finset.univ.filter fun i : Fin s => (blockMap j i).elim false x = true).card =
            (Finset.univ.filter fun i : Fin n =>
              j * s ≤ i.1 ∧ i.1 < (j + 1) * s ∧ x i = true).card := by
          refine Finset.card_bij
            (fun (i : Fin s) (hi : i ∈ Finset.univ.filter fun i : Fin s =>
              (blockMap j i).elim false x = true) =>
              (⟨j * s + i.1, by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, blockMap] at hi
                by_contra hge
                simp [hge] at hi⟩ : Fin n))
            ?_ ?_ ?_
          · intro i hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, blockMap] at hi ⊢
            split_ifs at hi with hlt
            · refine ⟨Nat.le_add_right _ _, ?_, hi⟩
              have := i.isLt
              rw [add_mul, one_mul]; omega
            · simp at hi
          · intro i₁ _ i₂ _ heq
            apply Fin.ext
            have hv := congrArg Fin.val heq
            dsimp only at hv
            omega
          · intro u hu
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
            have hlt_s : u.1 - j * s < s := by rw [add_mul, one_mul] at hu; omega
            refine ⟨⟨u.1 - j * s, hlt_s⟩, ?_, Fin.ext (by dsimp only; omega)⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, blockMap]
            have hsum : j * s + (u.1 - j * s) = u.1 := by omega
            have hlt_n : j * s + (u.1 - j * s) < n := by have := u.isLt; omega
            simp only [hlt_n, ↓reduceDIte, Option.elim_some]
            have hfin : (⟨j * s + (u.1 - j * s), hlt_n⟩ : Fin n) = u := Fin.ext hsum
            rw [hfin]
            exact hu.2.2
        rw [hbij]
      have hDP_eval : ∀ (j : ℕ) (x : BitString n) (l : Fin (k + 1)),
          (dpCirc n k Q j).eval Monotone.interpretation (dualInput x) l =
            decide (l.1 ≤ prefixWeight s x j) := by
        intro j
        induction j with
        | zero =>
          intro x l
          simp only [dpCirc, eval_dpInit_bool, prefixWeight, zero_mul, Nat.not_lt_zero, false_and,
            Finset.filter_false, Finset.card_empty, Nat.le_zero]
        | succ j ih =>
          intro x l
          simp only [dpCirc, Circuit.eval_comp, Circuit.eval_append, dpStepLayer]
          rw [eval_packMonoSingle, Bool.eq_iff_iff, eval_dpCoordLoop_bool, decide_eq_true_eq]
          set A := prefixWeight s x j
          set B := (Finset.univ.filter fun i : Fin n =>
            j * s ≤ i.1 ∧ i.1 < (j + 1) * s ∧ x i = true).card
          have hAB : prefixWeight s x (j + 1) = A + B := by
            simp only [prefixWeight, A, B]
            rw [← Finset.card_union_of_disjoint]
            · congr 1
              ext i
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
              have hjs : j * s ≤ (j + 1) * s := by rw [add_mul, one_mul]; omega
              constructor
              · intro ⟨hlt, hx⟩
                by_cases h : i.1 < j * s
                · exact Or.inl ⟨h, hx⟩
                · exact Or.inr ⟨by omega, hlt, hx⟩
              · rintro (⟨h, hx⟩ | ⟨_, h, hx⟩)
                · exact ⟨h.trans_le hjs, hx⟩
                · exact ⟨h, hx⟩
            · rw [Finset.disjoint_left]
              intro i h1 h2
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
              omega
          rw [hAB]
          simp only [ih, hQ_eval, decide_eq_true_eq]
          constructor
          · rintro (hlA | ⟨r, ⟨hr1, hrl⟩, hpr, hqr⟩)
            · omega
            · omega
          · intro hlAB
            by_cases hlA : l.1 ≤ A
            · exact Or.inl hlA
            · refine Or.inr ⟨l.1 - A, ⟨by omega, by omega⟩, by omega, ?_⟩
              have : l.1 - A - 1 + 1 = l.1 - A := by omega
              omega
      have hDP_neg : ∀ (j : ℕ) (l : Fin (k + 1)) (t : Term n),
          t ∈ (dpCirc n k Q j).producedTermsAt l → t.negCount ≤ l.1 * s := by
        intro j
        induction j with
        | zero => exact negCount_dpInit_terms n k s
        | succ j ih =>
          intro l t ht
          rw [DeMorganCircuit.producedTermsAt_eq] at ht
          simp only [dpCirc, Circuit.eval_comp, Circuit.eval_append, dpStepLayer] at ht
          rw [eval_packMonoSingle] at ht
          exact negCount_eval_dpCoordLoop_terms k l.1 (Nat.lt_succ_iff.mp l.isLt)
            (fun i => (dpCirc n k Q j).producedTermsAt i)
            (fun r => (Q j).producedTermsAt r)
            ih
            (fun r t' ht' => negCount_le_of_mem_producedTermsAt_embedDeMorgan _ Dblk r ht')
            l.1 le_rfl t ht
      have hC_eval : C.ComputesBool (threshold n k) := fun x => by
        have hpw : prefixWeight s x m = BitString.weight x := by
          simp only [prefixWeight, BitString.weight]
          congr 1
          ext i
          simp [i.isLt.trans_le hm_ge]
        simp only [DeMorganCircuit.evalBool_eq, C, Circuit.eval_comp, Circuit.eval_wiring,
          Function.comp_apply, DP, hDP_eval, threshold, hpw]
      refine ⟨C, ?_, hC_eval,
        DeMorganCircuit.hasNegWidth_of_forall_nonzero hC_eval fun t ht _ => ?_⟩
      · have hsz := hDP_sz m
        simp only [C, Circuit.size_comp, Circuit.size_wiring, DP]
        have hmul : m * (1895 * s) = 1895 * (m * s) := by ring
        omega
      · rw [DeMorganCircuit.producedTerms_eq, DeMorganCircuit.producedTermsAt_eq] at ht
        simp only [C, Circuit.eval_comp, Circuit.eval_wiring, Function.comp_apply, DP] at ht
        have hle := hDP_neg m ⟨k, Nat.lt_succ_self k⟩ t ht
        dsimp only at hle
        have hk3 : k * s = k ^ 3 := by dsimp only [s]; ring
        omega

end ClaimA5

end Papers.lipics_stacs_2019_41
