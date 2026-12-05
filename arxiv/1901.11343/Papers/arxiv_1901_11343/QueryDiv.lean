module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Elsholtz, Clemens Heuberger,
   Daniel Krenn, "Algorithmic counting of nonequivalent compact Huffman codes", arXiv:1901.11343
   (v4), https://arxiv.org/abs/1901.11343, DOI: https://doi.org/10.1007/s00200-022-00593-0.
   Original paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.Query.Arith.Defs
public import CslibFrontier.Algorithms.Lean.Query.Arith.FFT.Defs
public import CslibFrontier.Algorithms.Lean.Query.Arith.Karatsuba.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_1901_11343.GeneratingFunction

import CslibFrontier.Algorithms.Lean.Query.Arith.FFT.Correctness
import CslibFrontier.Algorithms.Lean.Query.Arith.FFT.Cost
import CslibFrontier.Algorithms.Lean.Query.Arith.Karatsuba.Correctness
import CslibFrontier.Algorithms.Lean.Query.Arith.Karatsuba.Cost
import CslibFrontier.Algorithms.Lean.Query.Arith.Lemmas
import CslibFrontier.Algorithms.Lean.Query.FreeM.MOfFn
import CslibFrontier.Foundations.Data.Polynomial.CoeffList
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Constructive Arithmetic-Query Power Series Division and Coefficient Extraction

This module formalizes Section 2 (`unit-fractions-calc-time.tex:420-441`) and Algorithm 1
(`pseudocode.tex`) as constructive, representation-polymorphic programs in `Cslib`'s arithmetic
query monad `Cslib.FreeM (Cslib.Query.ArithQuery α)` under standard Lean axioms:

* `newtonInvProg`, `divSeriesProg`: Newton–Raphson truncated power series inversion and division
  using only `[Zero α] [One α]`, parameterized by any dyadic truncated polynomial multiplier
  `mulPow2`.
* `eval_divSeriesProg_eq`: under `Cslib.Query.ArithQuery.honest` on any commutative ring `α`,
  `divSeriesProg` computes the exact first `2 ^ K` coefficients of `ψ * invOfUnit φ 1`.
* `countQueries_divSeriesProg_le`: **von zur Gathen–Gerhard Theorem 9.4**
  (`unit-fractions-calc-time.tex:434-439`) proved as an exact `Cslib.FreeM.countQueries` theorem:
  for any superadditive multiplication bound `m` (`2 * m k ≤ m (k + 1)`), `divSeriesProg` makes at
  most `4 * m K + 2 ^ K` arithmetic queries under *every* oracle.
* `extractCoeffsProg`: full Algorithm 1 coefficient extractor in `Cslib.FreeM (ArithQuery α)`,
  instantiated end-to-end with:
  - `Cslib.Query.fftMul` (`extractCoeffsFFTProg` over `ℂ`), achieving `O(N (log N)^2)` actual
    `Cslib.FreeM.countQueries` ring operations (`extractCoeffsFFTProg_spec`), and
  - `Cslib.Query.Karatsuba.mulFit` (`extractCoeffsKaratsubaProg` directly over `ℤ`), achieving
    `O(N ^ (log₂ 3) * log N)` integer ring operations without roots of unity
    (`extractCoeffsKaratsubaProg_spec`).
-/

public section

namespace Papers.arxiv_1901_11343

open Asymptotics Filter

/-! ### 1. Dyadic truncated polynomial multiplication in `Cslib.FreeM (ArithQuery α)` -/

/-- Specification that a family of arithmetic-query programs `mulPow2 k` computes the low `2 ^ k`
coefficients of the Cauchy product of two degree-`< 2 ^ k` inputs under the honest ring oracle. -/
def IsTruncMulProg {α : Type} [CommRing α]
    (mulPow2 : (k : ℕ) → (Fin (2 ^ k) → α) → (Fin (2 ^ k) → α) →
      Cslib.FreeM (Cslib.Query.ArithQuery α) (Fin (2 ^ k) → α)) : Prop :=
  ∀ (k : ℕ) (a b : Fin (2 ^ k) → α) (i : Fin (2 ^ k)),
    ((mulPow2 k a b).eval Cslib.Query.ArithQuery.honest) i =
      ∑ j : Fin (i.val + 1),
        a ⟨j.val, by have := j.isLt; have := i.isLt; omega⟩ *
          b ⟨i.val - j.val, by have := i.isLt; omega⟩

/-- Pointwise vector addition in `Cslib.FreeM (ArithQuery α)` (`2 ^ k` addition queries). -/
def vecAddPow2 {α : Type} (k : ℕ) (a b : Fin (2 ^ k) → α) :
    Cslib.FreeM (Cslib.Query.ArithQuery α) (Fin (2 ^ k) → α) := do
  let v ← List.Vector.mOfFn fun i : Fin (2 ^ k) ↦ Cslib.Query.ArithQuery.doAdd (a i) (b i)
  return v.get

/-- Pointwise vector subtraction in `Cslib.FreeM (ArithQuery α)` (`2 ^ k` subtraction queries). -/
def vecSubPow2 {α : Type} (k : ℕ) (a b : Fin (2 ^ k) → α) :
    Cslib.FreeM (Cslib.Query.ArithQuery α) (Fin (2 ^ k) → α) := do
  let v ← List.Vector.mOfFn fun i : Fin (2 ^ k) ↦ Cslib.Query.ArithQuery.doSub (a i) (b i)
  return v.get

private lemma eval_honest_doAdd {α : Type} [Add α] [Sub α] [Mul α] (a b : α) :
    (Cslib.Query.ArithQuery.doAdd a b).eval Cslib.Query.ArithQuery.honest = a + b :=
  rfl

private lemma eval_honest_doSub {α : Type} [Add α] [Sub α] [Mul α] (a b : α) :
    (Cslib.Query.ArithQuery.doSub a b).eval Cslib.Query.ArithQuery.honest = a - b :=
  rfl

private lemma cost_unit_doAdd {α : Type}
    (oracle : {ι : Type} → Cslib.Query.ArithQuery α ι → ι) (a b : α) :
    (Cslib.Query.ArithQuery.doAdd a b).cost oracle (fun _ ↦ (1 : ℕ)) = 1 :=
  rfl

private lemma cost_unit_doSub {α : Type}
    (oracle : {ι : Type} → Cslib.Query.ArithQuery α ι → ι) (a b : α) :
    (Cslib.Query.ArithQuery.doSub a b).cost oracle (fun _ ↦ (1 : ℕ)) = 1 :=
  rfl

private lemma eval_vecAddPow2 {α : Type} [CommRing α] (k : ℕ) (a b : Fin (2 ^ k) → α)
    (i : Fin (2 ^ k)) :
    ((vecAddPow2 k a b).eval Cslib.Query.ArithQuery.honest) i = a i + b i := by
  simp only [vecAddPow2, Cslib.FreeM.eval_bind, Cslib.FreeM.eval_pure, Cslib.FreeM.eval_mOfFn,
    List.Vector.get_ofFn, eval_honest_doAdd]

private lemma eval_vecSubPow2 {α : Type} [CommRing α] (k : ℕ) (a b : Fin (2 ^ k) → α)
    (i : Fin (2 ^ k)) :
    ((vecSubPow2 k a b).eval Cslib.Query.ArithQuery.honest) i = a i - b i := by
  simp only [vecSubPow2, Cslib.FreeM.eval_bind, Cslib.FreeM.eval_pure, Cslib.FreeM.eval_mOfFn,
    List.Vector.get_ofFn, eval_honest_doSub]

private lemma countQueries_vecAddPow2 {α : Type}
    (oracle : {ι : Type} → Cslib.Query.ArithQuery α ι → ι) (k : ℕ) (a b : Fin (2 ^ k) → α) :
    (vecAddPow2 k a b).countQueries oracle = 2 ^ k := by
  rw [Cslib.FreeM.countQueries_eq_cost_one]
  simp only [vecAddPow2, Cslib.FreeM.cost_bind, Cslib.FreeM.cost_pure, Cslib.FreeM.cost_mOfFn,
    cost_unit_doAdd, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
    add_zero]

private lemma countQueries_vecSubPow2 {α : Type}
    (oracle : {ι : Type} → Cslib.Query.ArithQuery α ι → ι) (k : ℕ) (a b : Fin (2 ^ k) → α) :
    (vecSubPow2 k a b).countQueries oracle = 2 ^ k := by
  rw [Cslib.FreeM.countQueries_eq_cost_one]
  simp only [vecSubPow2, Cslib.FreeM.cost_bind, Cslib.FreeM.cost_pure, Cslib.FreeM.cost_mOfFn,
    cost_unit_doSub, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
    add_zero]

/-! ### 2. Newton–Raphson inversion and division (`Theorem 9.4` of von zur Gathen & Gerhard) -/

/-- Constructive Newton–Raphson power series inversion in `Cslib.FreeM (ArithQuery α)`, using only
`[Zero α] [One α]` (`unit-fractions-calc-time.tex:433-440`). At step `k → k + 1`, only the upper
`2 ^ k` coefficients of `φ * g` are multiplied by `-g`, using one `mulPow2 (k + 1)`, one
`mulPow2 k`, and `2 ^ k` negations. -/
def newtonInvProg {α : Type} [Zero α] [One α]
    (mulPow2 : (k : ℕ) → (Fin (2 ^ k) → α) → (Fin (2 ^ k) → α) →
      Cslib.FreeM (Cslib.Query.ArithQuery α) (Fin (2 ^ k) → α)) :
    (k : ℕ) → (Fin (2 ^ k) → α) →
      Cslib.FreeM (Cslib.Query.ArithQuery α) (Fin (2 ^ k) → α)
  | 0, _ => pure (fun _ ↦ 1)
  | k + 1, φ => do
    let φLow : Fin (2 ^ k) → α := fun i ↦
      φ ⟨i.val, lt_trans i.isLt (Nat.pow_lt_pow_right Nat.one_lt_two (Nat.lt_succ_self k))⟩
    let g ← newtonInvProg mulPow2 k φLow
    let gPad : Fin (2 ^ (k + 1)) → α := fun i ↦
      if h : i.val < 2 ^ k then g ⟨i.val, h⟩ else 0
    let p ← mulPow2 (k + 1) φ gPad
    let pHigh : Fin (2 ^ k) → α := fun j ↦
      p ⟨2 ^ k + j.val, by
        have := j.isLt
        have : 2 ^ (k + 1) = 2 ^ k * 2 := pow_succ 2 k
        omega⟩
    let qHigh ← mulPow2 k g pHigh
    let negQ ← List.Vector.mOfFn fun j : Fin (2 ^ k) ↦
      Cslib.Query.ArithQuery.doSub (0 : α) (qHigh j)
    return fun i : Fin (2 ^ (k + 1)) ↦
      if h : i.val < 2 ^ k then g ⟨i.val, h⟩
      else negQ.get ⟨i.val - 2 ^ k, by
        have hi : i.val < 2 ^ k * 2 := by simpa only [pow_succ] using i.isLt
        omega⟩

/-- Constructive truncated power series division `ψ / φ mod X ^ (2 ^ K)` in
`Cslib.FreeM (ArithQuery α)` (`unit-fractions-calc-time.tex:433-440`). -/
def divSeriesProg {α : Type} [Zero α] [One α]
    (mulPow2 : (k : ℕ) → (Fin (2 ^ k) → α) → (Fin (2 ^ k) → α) →
      Cslib.FreeM (Cslib.Query.ArithQuery α) (Fin (2 ^ k) → α))
    (K : ℕ) (ψ φ : Fin (2 ^ K) → α) :
    Cslib.FreeM (Cslib.Query.ArithQuery α) (Fin (2 ^ K) → α) := do
  let inv ← newtonInvProg mulPow2 K φ
  mulPow2 K ψ inv

/-- Honest evaluation of `newtonInvProg` agrees with `PowerSeries.invOfUnit φSeries 1` on all
coefficients `< 2 ^ K` whenever `constantCoeff φSeries = 1`. -/
theorem eval_newtonInvProg_eq {α : Type} [CommRing α]
    {mulPow2 : (k : ℕ) → (Fin (2 ^ k) → α) → (Fin (2 ^ k) → α) →
      Cslib.FreeM (Cslib.Query.ArithQuery α) (Fin (2 ^ k) → α)}
    (hmul : IsTruncMulProg mulPow2) {φSeries : _root_.PowerSeries α}
    (hφ₀ : _root_.PowerSeries.constantCoeff φSeries = 1) :
    ∀ (K : ℕ) (φ : Fin (2 ^ K) → α),
      (∀ i : Fin (2 ^ K), φ i = _root_.PowerSeries.coeff i.val φSeries) →
      ∀ i : Fin (2 ^ K),
        ((newtonInvProg mulPow2 K φ).eval Cslib.Query.ArithQuery.honest) i =
          _root_.PowerSeries.coeff i.val (_root_.PowerSeries.invOfUnit φSeries 1)
  | 0, φ, _, i => by
    have hi0 : i.val = 0 := by have := i.isLt; omega
    simp only [newtonInvProg, Cslib.FreeM.eval_pure, hi0,
      _root_.PowerSeries.coeff_zero_eq_constantCoeff_apply,
      _root_.PowerSeries.constantCoeff_invOfUnit, inv_one, Units.val_one]
  | k + 1, φ, hφ, i => by
    have hφ_unit : _root_.PowerSeries.constantCoeff φSeries = ↑(1 : αˣ) := hφ₀
    have hlt_pow : ∀ n < 2 ^ k, n < 2 ^ (k + 1) := fun n hn ↦
      lt_trans hn (Nat.pow_lt_pow_right Nat.one_lt_two (Nat.lt_succ_self k))
    let φLow : Fin (2 ^ k) → α := fun j ↦ φ ⟨j.val, hlt_pow j.val j.isLt⟩
    have hφLow : ∀ j : Fin (2 ^ k), φLow j = _root_.PowerSeries.coeff j.val φSeries :=
      fun j ↦ hφ ⟨j.val, hlt_pow j.val j.isLt⟩
    set g := (newtonInvProg mulPow2 k φLow).eval Cslib.Query.ArithQuery.honest
    have hg_ih : ∀ j : Fin (2 ^ k),
        g j = _root_.PowerSeries.coeff j.val (_root_.PowerSeries.invOfUnit φSeries 1) :=
      eval_newtonInvProg_eq hmul hφ₀ k φLow hφLow
    set G : _root_.PowerSeries α :=
      _root_.PowerSeries.mk fun n ↦ if h : n < 2 ^ k then g ⟨n, h⟩ else 0
    have hG_coeff : ∀ n, _root_.PowerSeries.coeff n G =
        if h : n < 2 ^ k then g ⟨n, h⟩ else 0 :=
      fun n ↦ _root_.PowerSeries.coeff_mk n _
    have hres_low : ∀ n < 2 ^ k, _root_.PowerSeries.coeff n (1 - φSeries * G) = 0 := by
      intro n hn
      have hG_agree : _root_.PowerSeries.coeff n (φSeries * G) =
          _root_.PowerSeries.coeff n (φSeries * _root_.PowerSeries.invOfUnit φSeries 1) := by
        rw [_root_.PowerSeries.coeff_mul, _root_.PowerSeries.coeff_mul]
        refine Finset.sum_congr rfl fun ⟨a, b⟩ hab ↦ ?_
        rw [Finset.mem_antidiagonal] at hab
        have hb : b < 2 ^ k := by omega
        rw [hG_coeff, dite_eq_left hb, hg_ih ⟨b, hb⟩]
      rw [map_sub, hG_agree, mul_comm φSeries, _root_.PowerSeries.invOfUnit_mul _ 1 hφ_unit,
        sub_self]
    set nextG : _root_.PowerSeries α := G + G * (1 - φSeries * G)
    have hstep_inv : ∀ n < 2 ^ (k + 1),
        _root_.PowerSeries.coeff n nextG =
          _root_.PowerSeries.coeff n (_root_.PowerSeries.invOfUnit φSeries 1) := by
      intro n hn
      have hsq : 1 - φSeries * nextG = (1 - φSeries * G) ^ 2 := by dsimp only [nextG]; ring
      have hdiff : _root_.PowerSeries.invOfUnit φSeries 1 - nextG =
          _root_.PowerSeries.invOfUnit φSeries 1 * (1 - φSeries * nextG) := by
        rw [mul_sub, mul_one, ← mul_assoc, _root_.PowerSeries.invOfUnit_mul _ 1 hφ_unit, one_mul]
      have hzero : _root_.PowerSeries.coeff n
          (_root_.PowerSeries.invOfUnit φSeries 1 - nextG) = 0 := by
        rw [hdiff, hsq, sq, _root_.PowerSeries.coeff_mul]
        apply Finset.sum_eq_zero
        rintro ⟨a, b⟩ hab
        rw [Finset.mem_antidiagonal] at hab
        rw [_root_.PowerSeries.coeff_mul]
        have hinner : (∑ x ∈ Finset.antidiagonal b,
            _root_.PowerSeries.coeff x.1 (1 - φSeries * G) *
              _root_.PowerSeries.coeff x.2 (1 - φSeries * G)) = 0 := by
          apply Finset.sum_eq_zero
          rintro ⟨c, d⟩ hcd
          rw [Finset.mem_antidiagonal] at hcd
          have h2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; ring
          by_cases hc : c < 2 ^ k
          · rw [hres_low c hc, zero_mul]
          · rw [hres_low d (by omega), mul_zero]
        rw [hinner, mul_zero]
      rw [map_sub, sub_eq_zero] at hzero
      exact hzero.symm
    rw [← hstep_inv i.val i.isLt]
    let gPad : Fin (2 ^ (k + 1)) → α := fun m ↦
      if h : m.val < 2 ^ k then g ⟨m.val, h⟩ else 0
    set p := (mulPow2 (k + 1) φ gPad).eval Cslib.Query.ArithQuery.honest
    have hp_eq : ∀ m : Fin (2 ^ (k + 1)),
        p m = _root_.PowerSeries.coeff m.val (φSeries * G) := by
      intro m
      dsimp only [p]
      rw [hmul (k + 1) φ gPad m, _root_.PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun a b ↦ _root_.PowerSeries.coeff a φSeries * _root_.PowerSeries.coeff b G),
        ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [hφ ⟨a.val, by have := a.isLt; have := m.isLt; omega⟩]
      congr 1
      simp only [gPad, hG_coeff]
    let pHigh : Fin (2 ^ k) → α := fun j ↦
      p ⟨2 ^ k + j.val, by
        have := j.isLt
        have : 2 ^ (k + 1) = 2 ^ k * 2 := pow_succ 2 k
        omega⟩
    set qHigh := (mulPow2 k g pHigh).eval Cslib.Query.ArithQuery.honest
    simp only [newtonInvProg, Cslib.FreeM.eval_bind, Cslib.FreeM.eval_pure,
      Cslib.FreeM.eval_mOfFn, List.Vector.get_ofFn, eval_honest_doSub, zero_sub]
    change (if h : i.val < 2 ^ k then g ⟨i.val, h⟩ else -qHigh ⟨i.val - 2 ^ k, _⟩) =
      _root_.PowerSeries.coeff i.val (G + G * (1 - φSeries * G))
    rw [map_add]
    split_ifs with hi_lt
    · have hzero : _root_.PowerSeries.coeff i.val (G * (1 - φSeries * G)) = 0 := by
        rw [_root_.PowerSeries.coeff_mul]
        apply Finset.sum_eq_zero
        rintro ⟨a, b⟩ hab
        rw [Finset.mem_antidiagonal] at hab
        rw [hres_low b (by omega), mul_zero]
      rw [hzero, add_zero, hG_coeff, dite_eq_left hi_lt]
    · have hG0 : _root_.PowerSeries.coeff i.val G = 0 := by
        rw [hG_coeff, dite_eq_right hi_lt]
      rw [hG0, zero_add]
      set r := i.val - 2 ^ k
      have hr_lt : r < 2 ^ k := by
        have hi : i.val < 2 ^ k * 2 := by simpa only [pow_succ] using i.isLt
        omega
      have hq : qHigh ⟨r, hr_lt⟩ =
          ∑ a ∈ Finset.range (r + 1),
            (if h : a < 2 ^ k then g ⟨a, h⟩ else 0) *
              (if h : r - a < 2 ^ k then pHigh ⟨r - a, h⟩ else 0) := by
        dsimp only [qHigh]
        rw [hmul k g pHigh ⟨r, hr_lt⟩, ← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        have ha1 : a.val < 2 ^ k := by have := a.isLt; omega
        have ha2 : r - a.val < 2 ^ k := by omega
        rw [dite_eq_left ha1, dite_eq_left ha2]
      rw [hq, _root_.PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun a b ↦ _root_.PowerSeries.coeff a G * _root_.PowerSeries.coeff b (1 - φSeries * G))]
      have hsub : r + 1 ≤ i.val + 1 := by omega
      rw [← Finset.sum_subset (Finset.range_mono hsub)]
      · rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun a ha ↦ ?_
        rw [Finset.mem_range] at ha
        have ha_lt : a < 2 ^ k := by omega
        have hra_lt : r - a < 2 ^ k := by omega
        have hb_eq : i.val - a = 2 ^ k + (r - a) := by omega
        have hb_lt : 2 ^ k + (r - a) < 2 ^ (k + 1) := by
          have : 2 ^ (k + 1) = 2 ^ k * 2 := pow_succ 2 k
          omega
        rw [dite_eq_left ha_lt, dite_eq_left hra_lt, hG_coeff, dite_eq_left ha_lt, hb_eq, map_sub,
          _root_.PowerSeries.coeff_one,
          ite_eq_right (by have := Nat.one_le_two_pow (n := k); omega),
          zero_sub, ← hp_eq ⟨2 ^ k + (r - a), hb_lt⟩]
        dsimp only [pHigh]
        ring
      · intro a ha_all ha_not
        rw [Finset.mem_range] at ha_all ha_not
        by_cases ha_lt : a < 2 ^ k
        · rw [hres_low (i.val - a) (by omega), mul_zero]
        · rw [hG_coeff, dite_eq_right ha_lt, zero_mul]

/-- **Honest Evaluation of `divSeriesProg`**: under `Cslib.Query.ArithQuery.honest`,
`divSeriesProg` computes the exact first `2 ^ K` coefficients of
`ψSeries * PowerSeries.invOfUnit φSeries 1`. -/
theorem eval_divSeriesProg_eq {α : Type} [CommRing α]
    {mulPow2 : (k : ℕ) → (Fin (2 ^ k) → α) → (Fin (2 ^ k) → α) →
      Cslib.FreeM (Cslib.Query.ArithQuery α) (Fin (2 ^ k) → α)}
    (hmul : IsTruncMulProg mulPow2) {ψSeries φSeries : _root_.PowerSeries α}
    (hφ₀ : _root_.PowerSeries.constantCoeff φSeries = 1)
    (K : ℕ) (ψ φ : Fin (2 ^ K) → α)
    (hψ : ∀ i : Fin (2 ^ K), ψ i = _root_.PowerSeries.coeff i.val ψSeries)
    (hφ : ∀ i : Fin (2 ^ K), φ i = _root_.PowerSeries.coeff i.val φSeries)
    (i : Fin (2 ^ K)) :
    ((divSeriesProg mulPow2 K ψ φ).eval Cslib.Query.ArithQuery.honest) i =
      _root_.PowerSeries.coeff i.val (ψSeries * _root_.PowerSeries.invOfUnit φSeries 1) := by
  simp only [divSeriesProg, Cslib.FreeM.eval_bind]
  rw [hmul K ψ _ i, _root_.PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ _root_.PowerSeries.coeff a ψSeries *
        _root_.PowerSeries.coeff b (_root_.PowerSeries.invOfUnit φSeries 1)),
    ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hψ ⟨j.val, by have := j.isLt; have := i.isLt; omega⟩,
    eval_newtonInvProg_eq hmul hφ₀ K φ hφ ⟨i.val - j.val, by have := i.isLt; omega⟩]

/-- **Von zur Gathen & Gerhard Theorem 9.4 (Inversion Query Bound)**: for any superadditive
multiplication cost bound `m` (`2 * m k ≤ m (k + 1)`), `newtonInvProg` makes at most
`3 * m K + (2 ^ K - 1)` arithmetic queries under *every* oracle. -/
theorem countQueries_newtonInvProg_le {α : Type} [Zero α] [One α]
    (oracle : {ι : Type} → Cslib.Query.ArithQuery α ι → ι)
    {mulPow2 : (k : ℕ) → (Fin (2 ^ k) → α) → (Fin (2 ^ k) → α) →
      Cslib.FreeM (Cslib.Query.ArithQuery α) (Fin (2 ^ k) → α)}
    {m : ℕ → ℕ}
    (hm_bound : ∀ k a b, (mulPow2 k a b).countQueries oracle ≤ m k)
    (hm_super : ∀ k, 2 * m k ≤ m (k + 1)) :
    ∀ (K : ℕ) (φ : Fin (2 ^ K) → α),
      (newtonInvProg mulPow2 K φ).countQueries oracle ≤ 3 * m K + (2 ^ K - 1)
  | 0, _ => by simp only [newtonInvProg, Cslib.FreeM.countQueries_pure, zero_le]
  | k + 1, φ => by
    let φLow : Fin (2 ^ k) → α := fun i ↦
      φ ⟨i.val, lt_trans i.isLt (Nat.pow_lt_pow_right Nat.one_lt_two (Nat.lt_succ_self k))⟩
    let g := (newtonInvProg mulPow2 k φLow).eval oracle
    let gPad : Fin (2 ^ (k + 1)) → α := fun i ↦
      if h : i.val < 2 ^ k then g ⟨i.val, h⟩ else 0
    let p := (mulPow2 (k + 1) φ gPad).eval oracle
    let pHigh : Fin (2 ^ k) → α := fun j ↦
      p ⟨2 ^ k + j.val, by
        have := j.isLt
        have : 2 ^ (k + 1) = 2 ^ k * 2 := pow_succ 2 k
        omega⟩
    let qHigh := (mulPow2 k g pHigh).eval oracle
    simp only [newtonInvProg, Cslib.FreeM.countQueries_bind, Cslib.FreeM.countQueries_pure,
      add_zero]
    have hneg : (List.Vector.mOfFn fun j : Fin (2 ^ k) ↦
        Cslib.Query.ArithQuery.doSub (0 : α) (qHigh j)).countQueries oracle = 2 ^ k := by
      rw [Cslib.FreeM.countQueries_eq_cost_one, Cslib.FreeM.cost_mOfFn]
      simp only [cost_unit_doSub, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, mul_one]
    change (newtonInvProg mulPow2 k φLow).countQueries oracle +
      ((mulPow2 (k + 1) φ gPad).countQueries oracle +
        ((mulPow2 k g pHigh).countQueries oracle +
          (List.Vector.mOfFn fun j : Fin (2 ^ k) ↦
            Cslib.Query.ArithQuery.doSub (0 : α) (qHigh j)).countQueries oracle)) ≤
      3 * m (k + 1) + (2 ^ (k + 1) - 1)
    rw [hneg]
    have hih := countQueries_newtonInvProg_le oracle hm_bound hm_super k φLow
    have hm1 := hm_bound (k + 1) φ gPad
    have hm0 := hm_bound k g pHigh
    have hsup := hm_super k
    have h2k : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have h2k_succ : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
    omega

/-- **Von zur Gathen & Gerhard Theorem 9.4 (`unit-fractions-calc-time.tex:434-439`)**: for any
superadditive multiplication cost bound `m` (`2 * m k ≤ m (k + 1)`), `divSeriesProg` makes at most
`4 * m K + 2 ^ K` arithmetic queries under *every* oracle. -/
theorem countQueries_divSeriesProg_le {α : Type} [Zero α] [One α]
    (oracle : {ι : Type} → Cslib.Query.ArithQuery α ι → ι)
    {mulPow2 : (k : ℕ) → (Fin (2 ^ k) → α) → (Fin (2 ^ k) → α) →
      Cslib.FreeM (Cslib.Query.ArithQuery α) (Fin (2 ^ k) → α)}
    {m : ℕ → ℕ}
    (hm_bound : ∀ k a b, (mulPow2 k a b).countQueries oracle ≤ m k)
    (hm_super : ∀ k, 2 * m k ≤ m (k + 1))
    (K : ℕ) (ψ φ : Fin (2 ^ K) → α) :
    (divSeriesProg mulPow2 K ψ φ).countQueries oracle ≤ 4 * m K + 2 ^ K := by
  simp only [divSeriesProg, Cslib.FreeM.countQueries_bind]
  have hinv := countQueries_newtonInvProg_le oracle hm_bound hm_super K φ
  have hmul := hm_bound K ψ ((newtonInvProg mulPow2 K φ).eval oracle)
  have h2K : 1 ≤ 2 ^ K := Nat.one_le_two_pow
  omega

/-! ### 3. Algorithm 1 as a `Cslib.FreeM (ArithQuery α)` program -/

private def oneVecPow2 {α : Type} [Zero α] [One α] (K : ℕ) : Fin (2 ^ K) → α :=
  fun i ↦ if i.val = 0 then 1 else 0

private def geomFactorVecPow2 {α : Type} [Zero α] [One α] (K h : ℕ) : Fin (2 ^ K) → α :=
  fun i ↦ if 1 ≤ i.val ∧ h ∣ i.val then 1 else 0

private def shiftVecPow2 {α : Type} [Zero α] (K s : ℕ) (a : Fin (2 ^ K) → α) :
    Fin (2 ^ K) → α :=
  fun i ↦ if h : s ≤ i.val then a ⟨i.val - s, by omega⟩ else 0

/-- Outer loop of Algorithm 1 (`pseudocode.tex:6-23`) in `Cslib.FreeM (ArithQuery α)`, computing
`(prod_j, num_j, den_j)` truncated to `2 ^ K`. -/
def buildNumDenProg {α : Type} [Zero α] [One α]
    (mulPow2 : (k : ℕ) → (Fin (2 ^ k) → α) → (Fin (2 ^ k) → α) →
      Cslib.FreeM (Cslib.Query.ArithQuery α) (Fin (2 ^ k) → α))
    (t K : ℕ) :
    ℕ → Cslib.FreeM (Cslib.Query.ArithQuery α)
      ((Fin (2 ^ K) → α) × (Fin (2 ^ K) → α) × (Fin (2 ^ K) → α))
  | 0 => pure (oneVecPow2 K, oneVecPow2 K, oneVecPow2 K)
  | j + 1 => do
    let (prod, num, den) ← buildNumDenProg mulPow2 t K j
    let h := hp t (j + 1)
    let newProd ← mulPow2 K prod (geomFactorVecPow2 K h)
    let shifted := shiftVecPow2 K h newProd
    if (j + 1) % 2 = 0 then
      let den' ← vecAddPow2 K den newProd
      let num' ← vecAddPow2 K num shifted
      return (newProd, num', den')
    else
      let den' ← vecSubPow2 K den newProd
      let num' ← vecSubPow2 K num shifted
      return (newProd, num', den')

/-- Full Algorithm 1 (`pseudocode.tex`) in `Cslib.FreeM (ArithQuery α)`, using only
`[Zero α] [One α]`. -/
def extractCoeffsProg {α : Type} [Zero α] [One α]
    (mulPow2 : (k : ℕ) → (Fin (2 ^ k) → α) → (Fin (2 ^ k) → α) →
      Cslib.FreeM (Cslib.Query.ArithQuery α) (Fin (2 ^ k) → α))
    (t N : ℕ) :
    Cslib.FreeM (Cslib.Query.ArithQuery α) (Fin N → α) := do
  let K := Nat.clog 2 (max N 1)
  let J := truncIndex t N
  let (_, num, den) ← buildNumDenProg mulPow2 t K J
  let quot ← divSeriesProg mulPow2 K num den
  return fun i : Fin N ↦
    quot ⟨i.val, lt_of_lt_of_le i.isLt
      (le_trans (le_max_left N 1) (Nat.le_pow_clog (by decide) (max N 1)))⟩

private lemma eval_buildNumDenProg {α : Type} [CommRing α]
    {mulPow2 : (k : ℕ) → (Fin (2 ^ k) → α) → (Fin (2 ^ k) → α) →
      Cslib.FreeM (Cslib.Query.ArithQuery α) (Fin (2 ^ k) → α)}
    (hmul : IsTruncMulProg mulPow2) (t K : ℕ) :
    ∀ (j : ℕ),
      let res := (buildNumDenProg mulPow2 t K j).eval Cslib.Query.ArithQuery.honest
      (∀ i : Fin (2 ^ K),
        res.1 i = (_root_.PowerSeries.coeff (R := ℤ) i.val (shiftedGeomProdSeries t j) : α)) ∧
      (∀ i : Fin (2 ^ K),
        res.2.1 i = (_root_.PowerSeries.coeff (R := ℤ) i.val (huffmanNumPartial t j) : α)) ∧
      (∀ i : Fin (2 ^ K),
        res.2.2 i = (_root_.PowerSeries.coeff (R := ℤ) i.val (huffmanDenPartial t j) : α))
  | 0 => by
    refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
    · simp only [buildNumDenProg, Cslib.FreeM.eval_pure, oneVecPow2, shiftedGeomProdSeries_zero,
        _root_.PowerSeries.coeff_one]
      split_ifs <;> simp
    · simp only [buildNumDenProg, Cslib.FreeM.eval_pure, oneVecPow2, huffmanNumPartial_zero,
        _root_.PowerSeries.coeff_one]
      split_ifs <;> simp
    · simp only [buildNumDenProg, Cslib.FreeM.eval_pure, oneVecPow2, huffmanDenPartial_zero,
        _root_.PowerSeries.coeff_one]
      split_ifs <;> simp
  | j + 1 => by
    rcases eval_buildNumDenProg hmul t K j with ⟨hprod_j, hnum_j, hden_j⟩
    set prev := (buildNumDenProg mulPow2 t K j).eval Cslib.Query.ArithQuery.honest
    set h := hp t (j + 1)
    set newProd := (mulPow2 K prev.1 (geomFactorVecPow2 K h)).eval Cslib.Query.ArithQuery.honest
    have hnewProd : ∀ i : Fin (2 ^ K),
        newProd i =
          (_root_.PowerSeries.coeff (R := ℤ) i.val (shiftedGeomProdSeries t (j + 1)) : α) := by
      intro i
      dsimp only [newProd]
      rw [hmul K prev.1 (geomFactorVecPow2 K h) i, shiftedGeomProdSeries_succ,
        _root_.PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun a b ↦ _root_.PowerSeries.coeff a (shiftedGeomProdSeries t j) *
            _root_.PowerSeries.coeff b (shiftedGeomSeries h)),
        Int.cast_sum, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Int.cast_mul, hprod_j ⟨a.val, by have := a.isLt; have := i.isLt; omega⟩]
      congr 1
      simp only [geomFactorVecPow2, coeff_shiftedGeomSeries]
      split_ifs <;> simp
    have hshifted : ∀ i : Fin (2 ^ K),
        shiftVecPow2 K h newProd i =
          (_root_.PowerSeries.coeff (R := ℤ) i.val
            ((_root_.PowerSeries.X : _root_.PowerSeries ℤ) ^ h *
              shiftedGeomProdSeries t (j + 1)) : α) := by
      intro i
      simp only [shiftVecPow2]
      split_ifs with hle
      · rw [hnewProd ⟨i.val - h, by omega⟩]
        congr 1
        conv_rhs => rw [show i.val = (i.val - h) + h by omega, mul_comm,
          _root_.PowerSeries.coeff_mul_X_pow]
      · symm
        have h0 : _root_.PowerSeries.coeff i.val
            ((_root_.PowerSeries.X : _root_.PowerSeries ℤ) ^ h *
              shiftedGeomProdSeries t (j + 1)) = 0 := by
          rw [_root_.PowerSeries.coeff_mul]
          apply Finset.sum_eq_zero
          rintro ⟨a, b⟩ hab
          rw [Finset.mem_antidiagonal] at hab
          rw [_root_.PowerSeries.coeff_X_pow, ite_eq_right (by omega : a ≠ h), zero_mul]
        rw [h0, Int.cast_zero]
    simp only [buildNumDenProg, Cslib.FreeM.eval_bind]
    by_cases heven : (j + 1) % 2 = 0
    · obtain ⟨m, hm⟩ : ∃ m, j + 1 = 2 * m := ⟨(j + 1) / 2, by omega⟩
      have hsign : (-1 : _root_.PowerSeries ℤ) ^ (j + 1) = 1 := by
        rw [hm, pow_mul, neg_one_sq, one_pow]
      simp only [ite_eq_left heven, Cslib.FreeM.eval_bind, Cslib.FreeM.eval_pure]
      refine ⟨hnewProd, fun i ↦ ?_, fun i ↦ ?_⟩
      · rw [eval_vecAddPow2, hnum_j i, hshifted i, huffmanNumPartial_succ,
          map_add, Int.cast_add, hsign, one_mul]
      · rw [eval_vecAddPow2, hden_j i]
        change _ + newProd i = _
        rw [hnewProd i, huffmanDenPartial_succ, map_add, Int.cast_add, hsign, one_mul]
    · obtain ⟨m, hm⟩ : ∃ m, j + 1 = 2 * m + 1 := ⟨(j + 1) / 2, by omega⟩
      have hsign : (-1 : _root_.PowerSeries ℤ) ^ (j + 1) = -1 := by
        rw [hm, pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul]
      simp only [ite_eq_right heven, Cslib.FreeM.eval_bind, Cslib.FreeM.eval_pure]
      refine ⟨hnewProd, fun i ↦ ?_, fun i ↦ ?_⟩
      · rw [eval_vecSubPow2, hnum_j i, hshifted i, huffmanNumPartial_succ,
          map_add, hsign, neg_one_mul, neg_mul, map_neg, Int.cast_add, Int.cast_neg, sub_eq_add_neg]
      · rw [eval_vecSubPow2, hden_j i]
        change _ - newProd i = _
        rw [hnewProd i, huffmanDenPartial_succ,
          map_add, hsign, neg_one_mul, map_neg, Int.cast_add, Int.cast_neg, sub_eq_add_neg]

/-- **Honest Evaluation of `extractCoeffsProg`**: in any commutative ring `α`, `extractCoeffsProg`
evaluates under `Cslib.Query.ArithQuery.honest` to the exact vector `i ↦ (gSeq t i.val : α)`. -/
theorem eval_extractCoeffsProg {α : Type} [CommRing α]
    {mulPow2 : (k : ℕ) → (Fin (2 ^ k) → α) → (Fin (2 ^ k) → α) →
      Cslib.FreeM (Cslib.Query.ArithQuery α) (Fin (2 ^ k) → α)}
    (hmul : IsTruncMulProg mulPow2) {t : ℕ} (ht : 2 ≤ t) (N : ℕ) (i : Fin N) :
    ((extractCoeffsProg mulPow2 t N).eval Cslib.Query.ArithQuery.honest) i =
      (gSeq t i.val : α) := by
  have ht1 : 1 ≤ t := by omega
  set K := Nat.clog 2 (max N 1)
  set J := truncIndex t N
  let castHom : ℤ →+* α := Int.castRingHom α
  set numα : _root_.PowerSeries α := _root_.PowerSeries.map castHom (huffmanNumPartial t J)
  set denα : _root_.PowerSeries α := _root_.PowerSeries.map castHom (huffmanDenPartial t J)
  have hden₀ : _root_.PowerSeries.constantCoeff denα = 1 := by
    dsimp only [denα]
    rw [← _root_.PowerSeries.coeff_zero_eq_constantCoeff_apply,
      _root_.PowerSeries.coeff_map,
      _root_.PowerSeries.coeff_zero_eq_constantCoeff_apply,
      constantCoeff_huffmanDenPartial_eq_one ht1 J, map_one]
  rcases eval_buildNumDenProg hmul t K J with ⟨_, hnum_eval, hden_eval⟩
  have hnum_coeff : ∀ m : Fin (2 ^ K),
      ((buildNumDenProg mulPow2 t K J).eval Cslib.Query.ArithQuery.honest).2.1 m =
        _root_.PowerSeries.coeff m.val numα := fun m ↦ by
    rw [hnum_eval m, _root_.PowerSeries.coeff_map]; rfl
  have hden_coeff : ∀ m : Fin (2 ^ K),
      ((buildNumDenProg mulPow2 t K J).eval Cslib.Query.ArithQuery.honest).2.2 m =
        _root_.PowerSeries.coeff m.val denα := fun m ↦ by
    rw [hden_eval m, _root_.PowerSeries.coeff_map]; rfl
  have hinv_map : _root_.PowerSeries.invOfUnit denα 1 =
      _root_.PowerSeries.map castHom (_root_.PowerSeries.invOfUnit (huffmanDenPartial t J) 1) := by
    have hmul1 : denα * _root_.PowerSeries.map castHom
        (_root_.PowerSeries.invOfUnit (huffmanDenPartial t J) 1) = 1 := by
      dsimp only [denα]
      rw [← map_mul, mul_comm (huffmanDenPartial t J),
        _root_.PowerSeries.invOfUnit_mul _ 1 (constantCoeff_huffmanDenPartial_eq_one ht1 J),
        map_one]
    calc _root_.PowerSeries.invOfUnit denα 1
        = _root_.PowerSeries.invOfUnit denα 1 *
            (denα * _root_.PowerSeries.map castHom
              (_root_.PowerSeries.invOfUnit (huffmanDenPartial t J) 1)) := by
            rw [hmul1, mul_one]
      _ = (_root_.PowerSeries.invOfUnit denα 1 * denα) *
            _root_.PowerSeries.map castHom
              (_root_.PowerSeries.invOfUnit (huffmanDenPartial t J) 1) := (mul_assoc _ _ _).symm
      _ = _root_.PowerSeries.map castHom
            (_root_.PowerSeries.invOfUnit (huffmanDenPartial t J) 1) := by
            rw [_root_.PowerSeries.invOfUnit_mul _ 1 hden₀, one_mul]
  simp only [extractCoeffsProg, Cslib.FreeM.eval_bind, Cslib.FreeM.eval_pure]
  have hi_K : i.val < 2 ^ K :=
    lt_of_lt_of_le i.isLt (le_trans (le_max_left N 1) (Nat.le_pow_clog (by decide) (max N 1)))
  let loopVal := (buildNumDenProg mulPow2 t K J).eval Cslib.Query.ArithQuery.honest
  rw [eval_divSeriesProg_eq hmul hden₀ K loopVal.2.1 loopVal.2.2 hnum_coeff hden_coeff
      ⟨i.val, hi_K⟩, hinv_map]
  dsimp only [numα]
  rw [← map_mul, _root_.PowerSeries.coeff_map]
  have hdiv := gSeq_eq_coeff_divSeriesPoly ht (le_rfl : truncIndex t N ≤ J) (n := i.val)
  rw [PaperLib.PowerSeries.coeff_divSeriesPoly_eq
    (constantCoeff_huffmanDenPartial_eq_one ht1 J) N i.val,
    ite_eq_left i.isLt, ite_eq_left i.isLt] at hdiv
  rw [hdiv]
  simp only [castHom, Int.coe_castRingHom, Int.cast_natCast]

/-- **Query Complexity of `extractCoeffsProg`**: under *every* oracle, `extractCoeffsProg` makes at
most `(J + 4) * m K + (2 * J + 1) * 2 ^ K` arithmetic queries (`K = ⌈log₂ (max N 1)⌉`,
`J = truncIndex t N`). -/
theorem countQueries_extractCoeffsProg_le {α : Type} [Zero α] [One α]
    (oracle : {ι : Type} → Cslib.Query.ArithQuery α ι → ι)
    {mulPow2 : (k : ℕ) → (Fin (2 ^ k) → α) → (Fin (2 ^ k) → α) →
      Cslib.FreeM (Cslib.Query.ArithQuery α) (Fin (2 ^ k) → α)}
    {m : ℕ → ℕ}
    (hm_bound : ∀ k a b, (mulPow2 k a b).countQueries oracle ≤ m k)
    (hm_super : ∀ k, 2 * m k ≤ m (k + 1))
    (t N : ℕ) :
    let K := Nat.clog 2 (max N 1)
    let J := truncIndex t N
    (extractCoeffsProg mulPow2 t N).countQueries oracle ≤
      (J + 4) * m K + (2 * J + 1) * 2 ^ K := by
  intro K J
  have hloop : ∀ j : ℕ,
      (buildNumDenProg mulPow2 t K j).countQueries oracle ≤ j * (m K + 2 * 2 ^ K) := by
    intro j
    induction j with
    | zero => simp only [buildNumDenProg, Cslib.FreeM.countQueries_pure, zero_mul, le_refl]
    | succ j ih =>
      let prev := (buildNumDenProg mulPow2 t K j).eval oracle
      simp only [buildNumDenProg, Cslib.FreeM.countQueries_bind]
      have hmK := hm_bound K prev.1 (geomFactorVecPow2 K (hp t (j + 1)))
      split_ifs
      · simp only [Cslib.FreeM.countQueries_bind, Cslib.FreeM.countQueries_pure,
          countQueries_vecAddPow2, add_zero]
        nlinarith
      · simp only [Cslib.FreeM.countQueries_bind, Cslib.FreeM.countQueries_pure,
          countQueries_vecSubPow2, add_zero]
        nlinarith
  let loopVal := (buildNumDenProg mulPow2 t K J).eval oracle
  simp only [extractCoeffsProg, Cslib.FreeM.countQueries_bind, Cslib.FreeM.countQueries_pure,
    add_zero]
  have hl := hloop J
  have hd := countQueries_divSeriesProg_le oracle hm_bound hm_super K loopVal.2.1 loopVal.2.2
  nlinarith

/-! ### 4. Instantiations with `Cslib.Query.fftMul` and `Cslib.Query.Karatsuba.mulFit` -/

/-- Dyadic truncated multiplication via zero-padded `Cslib.Query.fftMul`. -/
def fftTruncMul {α : Type} [Zero α] [One α] (ω nInv : ℕ → α) (k : ℕ)
    (a b : Fin (2 ^ k) → α) :
    Cslib.FreeM (Cslib.Query.ArithQuery α) (Fin (2 ^ k) → α) := do
  let aPad : Fin (2 ^ (k + 1)) → α := fun i ↦ if h : i.val < 2 ^ k then a ⟨i.val, h⟩ else 0
  let bPad : Fin (2 ^ (k + 1)) → α := fun i ↦ if h : i.val < 2 ^ k then b ⟨i.val, h⟩ else 0
  let prod ← Cslib.Query.fftMul k (ω k) (nInv k) aPad bPad
  return fun i : Fin (2 ^ k) ↦
    prod ⟨i.val, lt_trans i.isLt (Nat.pow_lt_pow_right Nat.one_lt_two (Nat.lt_succ_self k))⟩

/-- Exact query cost bound for `fftTruncMul k`: `9 * 2 ^ k * (k + 1) + 5 * 2 ^ k - 1`. -/
def fftTruncMulCost (k : ℕ) : ℕ :=
  3 * (2 ^ k * (k + 1)) + 4 * 2 ^ k + (2 ^ k - 1) + 3 * (2 ^ (k + 1) * (k + 1))

private lemma countQueries_fftTruncMul {α : Type} [Zero α] [One α]
    (oracle : {ι : Type} → Cslib.Query.ArithQuery α ι → ι) (ω nInv : ℕ → α) (k : ℕ)
    (a b : Fin (2 ^ k) → α) :
    (fftTruncMul ω nInv k a b).countQueries oracle = fftTruncMulCost k := by
  simp only [fftTruncMul, Cslib.FreeM.countQueries_bind, Cslib.FreeM.countQueries_pure, add_zero,
    Cslib.Query.countQueries_fftMul, fftTruncMulCost]

private lemma fftTruncMulCost_super (k : ℕ) :
    2 * fftTruncMulCost k ≤ fftTruncMulCost (k + 1) := by
  unfold fftTruncMulCost
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
  have h3 : 2 ^ (k + 1 + 1) = 4 * 2 ^ k := by rw [pow_succ, pow_succ]; ring
  rw [h3, h2]
  set P := 2 ^ k
  have hs1 : P - 1 + 1 = P := Nat.sub_add_cancel h1
  have hs2 : 2 * P - 1 + 1 = 2 * P := Nat.sub_add_cancel (by omega)
  nlinarith

private lemma isTruncMulProg_fftTruncMul {α : Type} [CommRing α] {ω nInv : ℕ → α}
    (hω : ∀ k, (ω k) ^ (2 ^ k) = -1)
    (hn : ∀ k, (nInv k) * (2 : α) ^ (k + 1) = 1) :
    IsTruncMulProg (fftTruncMul ω nInv) := by
  intro k a b i
  let P : Polynomial α := Polynomial.ofCoeffList (List.ofFn a)
  let Q : Polynomial α := Polynomial.ofCoeffList (List.ofFn b)
  have hdeg : P.natDegree + Q.natDegree < 2 ^ (k + 1) := by
    have hP : P.natDegree ≤ 2 ^ k - 1 := by
      simpa only [P, List.length_ofFn] using Polynomial.natDegree_ofCoeffList_le (List.ofFn a)
    have hQ : Q.natDegree ≤ 2 ^ k - 1 := by
      simpa only [Q, List.length_ofFn] using Polynomial.natDegree_ofCoeffList_le (List.ofFn b)
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
    omega
  have hPadP : (fun m : Fin (2 ^ (k + 1)) ↦ if h : m.val < 2 ^ k then a ⟨m.val, h⟩ else 0) =
      fun m : Fin (2 ^ (k + 1)) ↦ P.coeff m.val := by
    funext m
    dsimp only [P]
    rw [Polynomial.coeff_ofCoeffList]
    by_cases hm : m.val < 2 ^ k
    · rw [dite_eq_left hm, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by simp only [List.length_ofFn]; exact hm),
        Option.getD_some, List.getElem_ofFn]
    · rw [dite_eq_right hm, List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (by simp only [List.length_ofFn]; omega), Option.getD_none]
  have hPadQ : (fun m : Fin (2 ^ (k + 1)) ↦ if h : m.val < 2 ^ k then b ⟨m.val, h⟩ else 0) =
      fun m : Fin (2 ^ (k + 1)) ↦ Q.coeff m.val := by
    funext m
    dsimp only [Q]
    rw [Polynomial.coeff_ofCoeffList]
    by_cases hm : m.val < 2 ^ k
    · rw [dite_eq_left hm, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by simp only [List.length_ofFn]; exact hm),
        Option.getD_some, List.getElem_ofFn]
    · rw [dite_eq_right hm, List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (by simp only [List.length_ofFn]; omega), Option.getD_none]
  simp only [fftTruncMul, Cslib.FreeM.eval_bind, Cslib.FreeM.eval_pure, hPadP, hPadQ]
  rw [Cslib.Query.eval_fftMul_coeff (hω k) (hn k) hdeg]
  dsimp only
  rw [Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y ↦ P.coeff x * Q.coeff y),
    ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj_lt : j.val < 2 ^ k := by have := j.isLt; have := i.isLt; omega
  have hij_lt : i.val - j.val < 2 ^ k := by have := i.isLt; omega
  have hlt1 : 2 ^ k < 2 ^ (k + 1) := Nat.pow_lt_pow_right Nat.one_lt_two (Nat.lt_succ_self k)
  have hPj : P.coeff j.val = a ⟨j.val, hj_lt⟩ := by
    have := congrFun hPadP ⟨j.val, lt_trans hj_lt hlt1⟩
    simpa only [dite_eq_left hj_lt] using this.symm
  have hQij : Q.coeff (i.val - j.val) = b ⟨i.val - j.val, hij_lt⟩ := by
    have := congrFun hPadQ ⟨i.val - j.val, lt_trans hij_lt hlt1⟩
    simpa only [dite_eq_left hij_lt] using this.symm
  rw [hPj, hQij]

/-- Concrete complex primitive `2 ^ (k + 1)`-th root of unity `exp(π i / 2 ^ k)`. -/
noncomputable def fftRootComplex (k : ℕ) : ℂ :=
  Complex.exp (↑Real.pi * Complex.I / (2 : ℂ) ^ k)

/-- Concrete complex inverse length `(2 ^ (k + 1))⁻¹`. -/
noncomputable def fftInvLenComplex (k : ℕ) : ℂ :=
  ((2 : ℂ) ^ (k + 1))⁻¹

/-- End-to-end `Cslib.FreeM (ArithQuery ℂ)` program for Algorithm 1 instantiated with
`Cslib.Query.fftMul` (`CslibFrontier.Algorithms.Lean.Query.Arith.FFT`). -/
noncomputable def extractCoeffsFFTProg (t N : ℕ) :
    Cslib.FreeM (Cslib.Query.ArithQuery ℂ) (Fin N → ℂ) :=
  extractCoeffsProg (fftTruncMul fftRootComplex fftInvLenComplex) t N

/-- **End-to-End FFT Query Program Correctness & `O(N (log N)^2)` Complexity**:
`extractCoeffsFFTProg t N` evaluates to `i ↦ (g_t(i) : ℂ)` under `honest` and makes
`O(N (log N)^2)` queries under *every* oracle. -/
theorem extractCoeffsFFTProg_spec {t : ℕ} (ht : 2 ≤ t) :
    (∀ N : ℕ, ∀ i : Fin N,
      ((extractCoeffsFFTProg t N).eval Cslib.Query.ArithQuery.honest) i =
        (gSeq t i.val : ℂ)) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ oracle : {ι : Type} → Cslib.Query.ArithQuery ℂ ι → ι,
        ((extractCoeffsFFTProg t N).countQueries oracle : ℝ) ≤
          C * ((N : ℝ) * (Real.log (N : ℝ)) ^ 2)) := by
  have hω : ∀ k, (fftRootComplex k) ^ (2 ^ k) = -1 := by
    intro k
    unfold fftRootComplex
    rw [← Complex.exp_nat_mul]
    have hne : (2 : ℂ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
    have hcast : ((2 ^ k : ℕ) : ℂ) = (2 : ℂ) ^ k := by push_cast; rfl
    rw [hcast, mul_div_cancel₀ _ hne, Complex.exp_pi_mul_I]
  have hn : ∀ k, (fftInvLenComplex k) * (2 : ℂ) ^ (k + 1) = 1 := by
    intro k
    unfold fftInvLenComplex
    exact inv_mul_cancel₀ (pow_ne_zero (k + 1) (by norm_num))
  refine ⟨fun N i ↦ eval_extractCoeffsProg (isTruncMulProg_fftTruncMul hω hn) ht N i, ?_⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogt : 0 < Real.log (t : ℝ) := Real.log_pos (by exact_mod_cast ht)
  set A : ℝ := 1 / Real.log (t : ℝ) + 6 / Real.log 2
  set B : ℝ := 3 / Real.log 2
  set C : ℝ := 28 * A * B + 2 * (2 * A + 1) / Real.log 2
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, Filter.eventually_atTop.mpr ⟨2, fun N hN oracle ↦ ?_⟩⟩
  have hq := countQueries_extractCoeffsProg_le oracle
    (m := fftTruncMulCost)
    (fun k a b ↦ le_of_eq (countQueries_fftTruncMul oracle fftRootComplex fftInvLenComplex k a b))
    fftTruncMulCost_super t N
  set K := Nat.clog 2 (max N 1)
  set J := truncIndex t N
  have hmax : max N 1 = N := Nat.max_eq_left (by omega)
  have hK_eq : K = Nat.clog 2 N := by dsimp only [K]; rw [hmax]
  have h2K_le : 2 ^ K ≤ 2 * N := by
    rw [hK_eq]
    have hK_pos : 1 ≤ Nat.clog 2 N :=
      Nat.succ_le_iff.mpr (Nat.clog_pos (by decide) (by omega))
    have hlt : 2 ^ (Nat.clog 2 N - 1) < N := by
      by_contra hge
      push Not at hge
      have := (Nat.clog_le_iff_le_pow (by decide)).mpr hge
      omega
    have hpow : 2 ^ Nat.clog 2 N = 2 * 2 ^ (Nat.clog 2 N - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hK_pos, pow_succ']
    omega
  have hmK_le : fftTruncMulCost K ≤ 14 * 2 ^ K * (K + 1) := by
    unfold fftTruncMulCost
    have h1 : 1 ≤ 2 ^ K := Nat.one_le_two_pow
    have h2 : 2 ^ (K + 1) = 2 * 2 ^ K := by rw [pow_succ]; ring
    rw [h2]
    set P := 2 ^ K
    have hs1 : P - 1 + 1 = P := Nat.sub_add_cancel h1
    nlinarith
  have htot_nat : (extractCoeffsFFTProg t N).countQueries oracle ≤
      14 * (J + 4) * 2 ^ K * (K + 1) + (2 * J + 1) * 2 ^ K := by
    unfold extractCoeffsFFTProg
    calc (extractCoeffsProg (fftTruncMul fftRootComplex fftInvLenComplex) t N).countQueries oracle
        ≤ (J + 4) * fftTruncMulCost K + (2 * J + 1) * 2 ^ K := hq
      _ ≤ (J + 4) * (14 * 2 ^ K * (K + 1)) + (2 * J + 1) * 2 ^ K := by gcongr
      _ = 14 * (J + 4) * 2 ^ K * (K + 1) + (2 * J + 1) * 2 ^ K := by ring
  have hlogN_ge : Real.log 2 ≤ Real.log (N : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hN)
  have hJ_real : ((J + 4 : ℕ) : ℝ) ≤ A * Real.log (N : ℝ) := by
    have habs := (abs_le.mp (abs_truncIndex_sub_logb_le_two ht (by omega : 1 ≤ N))).2
    rw [Real.logb] at habs
    have h6 : (6 : ℝ) ≤ (6 / Real.log 2) * Real.log (N : ℝ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
      linarith
    have hexp_A : A * Real.log (N : ℝ) =
        Real.log (N : ℝ) / Real.log (t : ℝ) + (6 / Real.log 2) * Real.log (N : ℝ) := by
      dsimp only [A]; ring
    push_cast
    rw [hexp_A]
    dsimp only [J]
    linarith
  have h2J1_real : ((2 * J + 1 : ℕ) : ℝ) ≤ (2 * A + 1) * Real.log (N : ℝ) := by
    have hJ4 : (J : ℝ) + 4 ≤ A * Real.log (N : ℝ) := by exact_mod_cast hJ_real
    have hlogN_pos : 0 < Real.log (N : ℝ) := lt_of_lt_of_le hlog2 hlogN_ge
    have hexp_2A : (2 * A + 1) * Real.log (N : ℝ) =
        2 * (A * Real.log (N : ℝ)) + Real.log (N : ℝ) := by ring
    push_cast
    rw [hexp_2A]
    linarith
  have hK1_real : ((K + 1 : ℕ) : ℝ) ≤ B * Real.log (N : ℝ) := by
    have hpow_lt : ((2 ^ (K - 1) : ℕ) : ℝ) ≤ (N : ℝ) := by
      rw [hK_eq]
      have hK_pos : 1 ≤ Nat.clog 2 N :=
        Nat.succ_le_iff.mpr (Nat.clog_pos (by decide) (by omega))
      have hlt : 2 ^ (Nat.clog 2 N - 1) < N := by
        by_contra hge
        push Not at hge
        have := (Nat.clog_le_iff_le_pow (by decide)).mpr hge
        omega
      exact_mod_cast le_of_lt hlt
    have hK_pos : 1 ≤ K := by
      rw [hK_eq]
      exact Nat.succ_le_iff.mpr (Nat.clog_pos (by decide) (by omega))
    have hlogK : ((K - 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log (N : ℝ) := by
      have := Real.log_le_log (by positivity) hpow_lt
      rwa [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at this
    rw [Nat.cast_sub hK_pos, Nat.cast_one] at hlogK
    have hdiv : (K : ℝ) - 1 ≤ Real.log (N : ℝ) / Real.log 2 := (le_div_iff₀ hlog2).mpr hlogK
    have h2_le : (2 : ℝ) ≤ (2 / Real.log 2) * Real.log (N : ℝ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
      linarith
    push_cast
    dsimp only [B]
    have : Real.log (N : ℝ) / Real.log 2 + (2 / Real.log 2) * Real.log (N : ℝ) =
        (3 / Real.log 2) * Real.log (N : ℝ) := by ring
    linarith
  have h2K_real : ((2 ^ K : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast h2K_le
  have htot_real : ((extractCoeffsFFTProg t N).countQueries oracle : ℝ) ≤
      14 * ((J + 4 : ℕ) : ℝ) * ((2 ^ K : ℕ) : ℝ) * ((K + 1 : ℕ) : ℝ) +
        ((2 * J + 1 : ℕ) : ℝ) * ((2 ^ K : ℕ) : ℝ) := by
    exact_mod_cast htot_nat
  have hterm1 : 14 * ((J + 4 : ℕ) : ℝ) * ((2 ^ K : ℕ) : ℝ) * ((K + 1 : ℕ) : ℝ) ≤
      (28 * A * B) * ((N : ℝ) * (Real.log (N : ℝ)) ^ 2) := by
    calc 14 * ((J + 4 : ℕ) : ℝ) * ((2 ^ K : ℕ) : ℝ) * ((K + 1 : ℕ) : ℝ)
        ≤ 14 * (A * Real.log (N : ℝ)) * (2 * (N : ℝ)) * (B * Real.log (N : ℝ)) := by
          gcongr
      _ = (28 * A * B) * ((N : ℝ) * (Real.log (N : ℝ)) ^ 2) := by ring
  have hterm2 : ((2 * J + 1 : ℕ) : ℝ) * ((2 ^ K : ℕ) : ℝ) ≤
      (2 * (2 * A + 1) / Real.log 2) * ((N : ℝ) * (Real.log (N : ℝ)) ^ 2) := by
    have h1_log : (1 : ℝ) ≤ Real.log (N : ℝ) / Real.log 2 := (one_le_div hlog2).mpr hlogN_ge
    calc ((2 * J + 1 : ℕ) : ℝ) * ((2 ^ K : ℕ) : ℝ)
        ≤ ((2 * A + 1) * Real.log (N : ℝ)) * (2 * (N : ℝ)) * 1 := by
          rw [mul_one]; gcongr
      _ ≤ ((2 * A + 1) * Real.log (N : ℝ)) * (2 * (N : ℝ)) *
            (Real.log (N : ℝ) / Real.log 2) := by gcongr
      _ = (2 * (2 * A + 1) / Real.log 2) * ((N : ℝ) * (Real.log (N : ℝ)) ^ 2) := by ring
  dsimp only [C]
  rw [add_mul]
  linarith

/-- Dyadic truncated multiplication directly over any ring (including `ℤ`) via
`Cslib.Query.Karatsuba.mulFit`. -/
def karatsubaTruncMul {α : Type} [Zero α] (k : ℕ) (a b : Fin (2 ^ k) → α) :
    Cslib.FreeM (Cslib.Query.ArithQuery α) (Fin (2 ^ k) → α) := do
  let prod ← Cslib.Query.Karatsuba.mulFit (2 ^ k) (List.ofFn a) (List.ofFn b)
  return fun i : Fin (2 ^ k) ↦ prod.getD i.val 0

/-- Exact query cost bound for `karatsubaTruncMul k`: `9 * 3 ^ k`. -/
def karatsubaTruncMulCost (k : ℕ) : ℕ :=
  9 * 3 ^ k

private lemma countQueries_karatsubaTruncMul_le {α : Type} [Zero α]
    (oracle : {ι : Type} → Cslib.Query.ArithQuery α ι → ι) (k : ℕ) (a b : Fin (2 ^ k) → α) :
    (karatsubaTruncMul k a b).countQueries oracle ≤ karatsubaTruncMulCost k := by
  unfold karatsubaTruncMul
  rw [Cslib.FreeM.countQueries_bind, Cslib.FreeM.countQueries_pure, add_zero]
  simp only [Cslib.Query.ArithQuery.countQueries_eq_cost_weight_one,
    Cslib.Query.Karatsuba.cost_mulFit, one_mul]
  unfold karatsubaTruncMulCost
  have h1 := Cslib.Query.Karatsuba.mulCount_two_pow k
  have h2 := Cslib.Query.Karatsuba.addCount_two_pow k
  have h3 : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by decide)
  omega

private lemma karatsubaTruncMulCost_super (k : ℕ) :
    2 * karatsubaTruncMulCost k ≤ karatsubaTruncMulCost (k + 1) := by
  unfold karatsubaTruncMulCost
  rw [pow_succ]
  omega

private lemma isTruncMulProg_karatsubaTruncMul {α : Type} [CommRing α] :
    IsTruncMulProg (karatsubaTruncMul (α := α)) := by
  intro k a b i
  simp only [karatsubaTruncMul, Cslib.FreeM.eval_bind, Cslib.FreeM.eval_pure]
  set prod := (Cslib.Query.Karatsuba.mulFit (2 ^ k) (List.ofFn a) (List.ofFn b)).eval
    Cslib.Query.ArithQuery.honest
  rw [← Polynomial.coeff_ofCoeffList, Cslib.Query.Karatsuba.ofCoeffList_eval_mulFit,
    Polynomial.ofCoeffList_takeD_of_length_le (by simp only [List.length_ofFn]; exact le_rfl),
    Polynomial.ofCoeffList_takeD_of_length_le (by simp only [List.length_ofFn]; exact le_rfl),
    Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun x y ↦ (Polynomial.ofCoeffList (List.ofFn a)).coeff x *
        (Polynomial.ofCoeffList (List.ofFn b)).coeff y),
    ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj_lt : j.val < 2 ^ k := by have := j.isLt; have := i.isLt; omega
  have hij_lt : i.val - j.val < 2 ^ k := by have := i.isLt; omega
  rw [Polynomial.coeff_ofCoeffList, Polynomial.coeff_ofCoeffList,
    List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by simp only [List.length_ofFn]; exact hj_lt),
    Option.getD_some, List.getElem_ofFn,
    List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by simp only [List.length_ofFn]; exact hij_lt),
    Option.getD_some, List.getElem_ofFn]

/-- End-to-end `Cslib.FreeM (ArithQuery ℤ)` program for Algorithm 1 directly over `ℤ` via
`Cslib.Query.Karatsuba.mulFit` (subquadratic `O(N ^ (log₂ 3) * log N)` integer ring operations,
requiring zero roots of unity). -/
def extractCoeffsKaratsubaProg (t N : ℕ) :
    Cslib.FreeM (Cslib.Query.ArithQuery ℤ) (Fin N → ℤ) :=
  extractCoeffsProg karatsubaTruncMul t N

/-- **End-to-End Integer Karatsuba Query Program Correctness & `O(N ^ (log₂ 3) * log N)`
Complexity**: `extractCoeffsKaratsubaProg t N` evaluates directly over `ℤ` to
`i ↦ (gSeq t i.val : ℤ)` and makes `O(N ^ (log₂ 3) * log N)` integer ring queries under *every*
oracle. -/
theorem extractCoeffsKaratsubaProg_spec {t : ℕ} (ht : 2 ≤ t) :
    (∀ N : ℕ, ∀ i : Fin N,
      ((extractCoeffsKaratsubaProg t N).eval Cslib.Query.ArithQuery.honest) i =
        (gSeq t i.val : ℤ)) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ oracle : {ι : Type} → Cslib.Query.ArithQuery ℤ ι → ι,
        ((extractCoeffsKaratsubaProg t N).countQueries oracle : ℝ) ≤
          C * ((N : ℝ) ^ Real.logb 2 3 * Real.log (N : ℝ))) := by
  refine ⟨fun N i ↦ by
      have := eval_extractCoeffsProg (isTruncMulProg_karatsubaTruncMul (α := ℤ)) ht N i
      exact this,
    ?_⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogt : 0 < Real.log (t : ℝ) := Real.log_pos (by exact_mod_cast ht)
  set A : ℝ := 1 / Real.log (t : ℝ) + 6 / Real.log 2
  set C : ℝ := 27 * A + 2 * (2 * A + 1)
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, Filter.eventually_atTop.mpr ⟨2, fun N hN oracle ↦ ?_⟩⟩
  have hq := countQueries_extractCoeffsProg_le oracle
    (m := karatsubaTruncMulCost)
    (countQueries_karatsubaTruncMul_le oracle)
    karatsubaTruncMulCost_super t N
  set K := Nat.clog 2 (max N 1)
  set J := truncIndex t N
  have hmax : max N 1 = N := Nat.max_eq_left (by omega)
  have hK_eq : K = Nat.clog 2 N := by dsimp only [K]; rw [hmax]
  have hlogN_ge : Real.log 2 ≤ Real.log (N : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hN)
  have hJ_real : ((J + 4 : ℕ) : ℝ) ≤ A * Real.log (N : ℝ) := by
    have habs := (abs_le.mp (abs_truncIndex_sub_logb_le_two ht (by omega : 1 ≤ N))).2
    rw [Real.logb] at habs
    have h6 : (6 : ℝ) ≤ (6 / Real.log 2) * Real.log (N : ℝ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
      linarith
    have hexp_A : A * Real.log (N : ℝ) =
        Real.log (N : ℝ) / Real.log (t : ℝ) + (6 / Real.log 2) * Real.log (N : ℝ) := by
      dsimp only [A]; ring
    push_cast
    rw [hexp_A]
    dsimp only [J]
    linarith
  have h2J1_real : ((2 * J + 1 : ℕ) : ℝ) ≤ (2 * A + 1) * Real.log (N : ℝ) := by
    have hJ4 : (J : ℝ) + 4 ≤ A * Real.log (N : ℝ) := by exact_mod_cast hJ_real
    have hlogN_pos : 0 < Real.log (N : ℝ) := lt_of_lt_of_le hlog2 hlogN_ge
    have hexp_2A : (2 * A + 1) * Real.log (N : ℝ) =
        2 * (A * Real.log (N : ℝ)) + Real.log (N : ℝ) := by ring
    push_cast
    rw [hexp_2A]
    linarith
  have h3K_le : ((3 ^ K : ℕ) : ℝ) ≤ 3 * (N : ℝ) ^ Real.logb 2 3 := by
    rw [hK_eq]
    simpa using (Nat.pow_clog_two_le_mul_rpow_logb (a := 3) (by norm_num) (by omega : N ≠ 0))
  have h2K_le : ((2 ^ K : ℕ) : ℝ) ≤ 2 * (N : ℝ) ^ Real.logb 2 3 := by
    have hK_pos : 1 ≤ Nat.clog 2 N :=
      Nat.succ_le_iff.mpr (Nat.clog_pos (by decide) (by omega))
    have hlt : 2 ^ (Nat.clog 2 N - 1) < N := by
      by_contra hge
      push Not at hge
      have := (Nat.clog_le_iff_le_pow (by decide)).mpr hge
      omega
    have hpow : 2 ^ K ≤ 2 * N := by
      rw [hK_eq]
      have : 2 ^ Nat.clog 2 N = 2 * 2 ^ (Nat.clog 2 N - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hK_pos, pow_succ']
      omega
    have hexp_ge1 : (1 : ℝ) ≤ Real.logb 2 3 :=
      (Real.le_logb_iff_rpow_le (by norm_num) (by norm_num)).mpr (by norm_num)
    have hN_le_rpow : (N : ℝ) ≤ (N : ℝ) ^ Real.logb 2 3 := by
      conv_lhs => rw [← Real.rpow_one (N : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) hexp_ge1
    have h2K_N : ((2 ^ K : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hpow
    linarith
  have hq_real : ((extractCoeffsKaratsubaProg t N).countQueries oracle : ℝ) ≤
      9 * ((J + 4 : ℕ) : ℝ) * ((3 ^ K : ℕ) : ℝ) +
        ((2 * J + 1 : ℕ) : ℝ) * ((2 ^ K : ℕ) : ℝ) := by
    have hq' : (extractCoeffsKaratsubaProg t N).countQueries oracle ≤
        9 * (J + 4) * 3 ^ K + (2 * J + 1) * 2 ^ K := by
      unfold extractCoeffsKaratsubaProg
      unfold karatsubaTruncMulCost at hq
      linarith
    exact_mod_cast hq'
  calc ((extractCoeffsKaratsubaProg t N).countQueries oracle : ℝ)
      ≤ 9 * ((J + 4 : ℕ) : ℝ) * ((3 ^ K : ℕ) : ℝ) +
          ((2 * J + 1 : ℕ) : ℝ) * ((2 ^ K : ℕ) : ℝ) := hq_real
    _ ≤ 9 * (A * Real.log (N : ℝ)) * (3 * (N : ℝ) ^ Real.logb 2 3) +
          ((2 * A + 1) * Real.log (N : ℝ)) * (2 * (N : ℝ) ^ Real.logb 2 3) := by gcongr
    _ = C * ((N : ℝ) ^ Real.logb 2 3 * Real.log (N : ℝ)) := by dsimp only [C]; ring

end Papers.arxiv_1901_11343
