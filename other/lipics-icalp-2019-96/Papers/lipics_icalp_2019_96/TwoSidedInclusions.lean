module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Watson, "Amplification with One NP
   Oracle Query", lipics-icalp-2019-96, DOI: https://doi.org/10.4230/LIPIcs.ICALP.2019.96.
   Original paper copyright (c) the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.lipics_icalp_2019_96.Defs

import CslibFrontier.Computability.Complexity.Classes.Oracle.Closure
import CslibFrontier.Computability.Complexity.Classes.Oracle.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Pi
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Foundations.Data.BitString.List
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.lipics_icalp_2019_96.Sampling
import Papers.lipics_icalp_2019_96.TwoSidedWindows

/-!
# Two-Sided Error Amplification Inclusions (Theorem 1(i) and Theorem 1(ii))

Formalizes the relativizing inclusions of Section 3.1 of Thomas Watson, *Amplification with One NP
Oracle Query* (LIPIcs ICALP 2019, DOI `10.4230/LIPIcs.ICALP.2019.96`):

- **Theorem 1(i)** (`theorem1_i_relativized`, `theorem1_i`): for odd `k` and odd `q` with
  `1 ≤ q ≤ k`, `BPP_{> 1/(k+1)}^{NP[1], A} ⊆ BPP_{q/k >}^{NP||[q], A}`.
- **Theorem 1(ii)** (`theorem1_ii_relativized`, `theorem1_ii`): for even `k` and any `1 ≤ q ≤ k`
  (both even `q` and odd `q`), `BPP_{> 1/(k+1)}^{NP[1], A} ⊆ BPP_{q/k >}^{NP||[q], A}`.

## Main results

* `Papers.«lipics-icalp-2019-96».theorem1_i_relativized`, `theorem1_i`
* `Papers.«lipics-icalp-2019-96».theorem1_ii_relativized`, `theorem1_ii`
-/

public section

namespace Papers.lipics_icalp_2019_96

open Cslib Cslib.Complexity Turing.MultiTapeTM

/-! ### Exact Integer Threshold Arithmetic and Unary Division by Two -/

/-- Exact unary threshold `⌈(pos - neg) / 2⌉₊ = ((pos - neg) + 1) / 2` used to express real
inequalities `(2 * c - n) / (2 * m) ≥ mark` as unary `NP` threshold queries. -/
private def ceilHalfSub (pos neg : ℕ) : ℕ :=
  (pos - neg + 1) / 2

private theorem ceilHalfSub_le_iff_real (pos neg c : ℕ) :
    ceilHalfSub pos neg ≤ c ↔ (pos : ℝ) - (neg : ℝ) ≤ 2 * (c : ℝ) := by
  have hint : ceilHalfSub pos neg ≤ c ↔ (pos : ℤ) - (neg : ℤ) ≤ 2 * (c : ℤ) := by
    unfold ceilHalfSub
    omega
  rw [hint]
  exact_mod_cast Iff.rfl

private theorem foldl_div2_step (n : ℕ) :
    (List.replicate n true).foldl
        (fun acc : ℕ × Bool => fun _ : Bool =>
          if acc.2 then (acc.1 + 1, false) else (acc.1, true))
        (0, false) = (n / 2, decide (n % 2 = 1)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ', List.foldl_append, ih, List.foldl_cons, List.foldl_nil]
    by_cases h : n % 2 = 1
    · simp only [h, decide_true, ↓reduceIte, Prod.mk.injEq]
      refine ⟨by omega, ?_⟩
      exact (decide_eq_false (by omega)).symm
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq]
      refine ⟨by omega, ?_⟩
      exact (decide_eq_true (by omega)).symm

private theorem computableInPolyTime_unary_div2 :
    ComputableInPolyTime (fun n : ℕ => n / 2) encUnary encUnary := by
  let step : (ℕ × Bool) → Bool → ℕ × Bool := fun acc _ =>
    if acc.2 then (acc.1 + 1, false) else (acc.1, true)
  have hstep : ComputableInPolyTime (fun p : (ℕ × Bool) × Bool => step p.1 p.2)
      (encPair (encPair encUnary encBool) encBool) (encPair encUnary encBool) := by
    have hacc : ComputableInPolyTime (fun p : (ℕ × Bool) × Bool => p.1)
        (encPair (encPair encUnary encBool) encBool) (encPair encUnary encBool) :=
      ComputableInPolyTime.fst _ _
    have h1 : ComputableInPolyTime (fun p : (ℕ × Bool) × Bool => p.1.1)
        (encPair (encPair encUnary encBool) encBool) encUnary :=
      (ComputableInPolyTime.fst encUnary encBool).comp hacc
    have h2 : ComputableInPolyTime (fun p : (ℕ × Bool) × Bool => p.1.2)
        (encPair (encPair encUnary encBool) encBool) encBool :=
      (ComputableInPolyTime.snd encUnary encBool).comp hacc
    have htrue : ComputableInPolyTime (fun p : (ℕ × Bool) × Bool => (p.1.1 + 1, false))
        (encPair (encPair encUnary encBool) encBool) (encPair encUnary encBool) :=
      (ComputableInPolyTime.unary_add' h1 (ComputableInPolyTime.const 1)).prod
        (ComputableInPolyTime.const false)
    have hfalse : ComputableInPolyTime (fun p : (ℕ × Bool) × Bool => (p.1.1, true))
        (encPair (encPair encUnary encBool) encBool) (encPair encUnary encBool) :=
      h1.prod (ComputableInPolyTime.const true)
    exact ComputableInPolyTime.ite' h2 htrue hfalse
  have hlist : ComputableInPolyTime (fun n : ℕ => List.replicate n true) encUnary encBits :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hBpoly : PolyBounded (fun n : ℕ => (encUnary n).length) (fun n : ℕ => 2 * n + 8) := by
    have hcomp : ComputableInPolyTime (fun n : ℕ => 2 * n + 8) encUnary encUnary :=
      ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2)
          ComputableInPolyTime.id')
        (ComputableInPolyTime.const 8)
    simpa [encUnary_apply] using hcomp.polyBounded_length
  have hfold : ComputableInPolyTime
      (fun n : ℕ => (List.replicate n true).foldl step (0, false))
      encUnary (encPair encUnary encBool) := by
    refine ComputableInPolyTime.foldl' (encA := encBool) (encB := encPair encUnary encBool)
      (encL := encBits) (list := fun n : ℕ => List.replicate n true)
      (init := fun _ => (0, false)) (step := step) hlist (ComputableInPolyTime.const _)
      hstep (B := fun n => 2 * n + 8) hBpoly fun n i _ => ?_
    have htake : (List.replicate n true).take i = List.replicate (min i n) true := by
      simp [List.take_replicate]
    rw [htake, foldl_div2_step]
    have hlen_bool : ∀ b : Bool, (encBool b).length ≤ 4 := fun b => by cases b <;> decide
    rw [length_encPair, encUnary_apply, List.length_replicate]
    have hmin : min i n / 2 ≤ n := by omega
    have hbool := hlen_bool (decide (min i n % 2 = 1))
    dsimp only
    omega
  have hres := (ComputableInPolyTime.fst encUnary encBool).comp hfold
  convert hres using 1
  funext n
  simp [step, foldl_div2_step]

private theorem computableInPolyTime_ceilHalfSub {α : Type} {encIn : α ↪ List Bool}
    {pos neg : α → ℕ}
    (hpos : ComputableInPolyTime pos encIn encUnary)
    (hneg : ComputableInPolyTime neg encIn encUnary) :
    ComputableInPolyTime (fun a => ceilHalfSub (pos a) (neg a)) encIn encUnary :=
  computableInPolyTime_unary_div2.comp
    (ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_sub' hpos hneg) (ComputableInPolyTime.const 1))

/-! ### Empirical Sample Accounting Helpers -/

private theorem card_filter_getElem_eq_countP {α : Type*} (l : List α) (p : α → Bool) :
    (Finset.univ.filter fun j : Fin l.length => p l[j] = true).card = l.countP p := by
  conv_rhs => rw [← List.ofFn_getElem (xs := l)]
  rw [List.countP_ofFn]
  rfl

private theorem card_filter_map_filter_ofFn {m : ℕ} {α β : Type*} (g : Fin m → α)
    (P : α → Bool) (f : α → β) (Q : β → Bool) :
    (Finset.univ.filter fun j : Fin (((List.ofFn g).filter P).map f).length =>
      Q (((List.ofFn g).filter P).map f)[j] = true).card =
      (Finset.univ.filter fun i : Fin m => P (g i) = true ∧ Q (f (g i)) = true).card := by
  rw [card_filter_getElem_eq_countP, List.countP_map, List.countP_filter, List.countP_ofFn]
  congr 1
  ext i
  simp [and_comm]

private theorem length_filter_ofFn {m : ℕ} {α : Type*} (g : Fin m → α) (P : α → Bool) :
    ((List.ofFn g).filter P).length =
      (Finset.univ.filter fun i : Fin m => P (g i) = true).card := by
  rw [← List.countP_eq_length_filter, List.countP_ofFn]

/-! ### Unified Two-Sided Sampling and Amplification Driver -/

/-- Input tuple passed to a pure polynomial-time two-sided window builder:
`(M₀, zsA, zsB, swapped, windowCoins)`. -/
private abbrev WinInput : Type :=
  ℕ × List (List Bool) × List (List Bool) × Bool × List Bool

private abbrev encWinInput : WinInput ↪ List Bool :=
  encPair encUnary (encPair (encList encBits) (encPair (encList encBits) (encPair encBool encBits)))

/-- Unified Hoeffding + constant-elimination + modulo-sampling amplification driver for
Theorem 1(i) and Theorem 1(ii). Given a pure polynomial-time `q`-query window builder `buildWin`
that achieves at least `(1/2 + q/(2k)) * 2^t - 2*k` correct window-coin strings on every good
sample (with `nB ≤ nA` after the WLOG swap), produces a `BPP_{q/k - 2^{-n^d}}^{NP||[q], A}`
algorithm for `L`. -/
private theorem twoSided_sample_amplify {A L : Set (List Bool)} {k q : ℕ}
    (hq1 : 1 ≤ q) (hqk : q ≤ k)
    (hL : L ∈ BPPNPAboveWithOracle A 1 (1 / ((k : ℝ) + 1))) (d : ℕ)
    (buildWin : WinInput → QueryPlan q Bool)
    (hbuildWin : ComputableInPolyTime buildWin encWinInput (encQueryPlan q encBool))
    (hgoodWin : ∀ (L'' : Set (List Bool)) [DecidablePred (· ∈ L'')]
      (M₀ t : ℕ) (zsA zsB : List (List Bool)) (swapped ans : Bool),
      1 ≤ M₀ → zsA.length + zsB.length = 2 * (k + 1) * M₀ → zsB.length ≤ zsA.length →
      let m : ℝ := (2 * (k + 1) * M₀ : ℕ)
      let Δ : ℝ := 1 / (2 * ((k : ℝ) + 1))
      let cA : ℕ := (Finset.univ.filter fun j : Fin zsA.length => zsA[j] ∈ L'').card
      let cB : ℕ := (Finset.univ.filter fun j : Fin zsB.length => zsB[j] ∈ L'').card
      let a' : ℝ := (2 * (cA : ℝ) - (zsA.length : ℝ)) / (2 * m)
      let b' : ℝ := (2 * (cB : ℝ) - (zsB.length : ℝ)) / (2 * m)
      let ans' : Bool := if swapped then !ans else ans
      (if ans' then a' - b' > Δ else b' - a' > Δ) →
      ((1 : ℝ) / 2 + (q : ℝ) / (2 * (k : ℝ))) * (2 : ℝ) ^ t - (2 * k : ℝ) ≤
        ((Finset.univ.filter fun u : BitString t =>
          evalQueryPlan (thresholdNPBits L'')
            (buildWin (M₀, zsA, zsB, swapped, List.ofFn u)) = ans).card : ℝ)) :
    L ∈ BPPNPWithOracle A q (fun n => (q : ℝ) / (k : ℝ) - ((2 : ℝ) ^ (n ^ d))⁻¹) := by
  classical
  rw [mem_BPPNPAboveWithOracle_iff] at hL
  obtain ⟨c, N₀, hL⟩ := hL
  rw [mem_BPPNPWithOracle_iff] at hL
  obtain ⟨r, M, L', hM, hL', hdec⟩ := hL
  let N₁ : ℕ := max N₀ 1
  refine mem_BPPNPWithOracle_of_ge N₁ (fun n _ => ?_) ?_
  · have hqkR : (q : ℝ) / (k : ℝ) ≤ 1 := by
      have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      rw [div_le_one hkpos]
      exact_mod_cast hqk
    have hinv : (0 : ℝ) ≤ ((2 : ℝ) ^ (n ^ d))⁻¹ := by positivity
    linarith
  let M₀Poly : Polynomial ℕ := Polynomial.C 4 * Polynomial.X ^ (2 * c) *
    (Polynomial.X ^ d + Polynomial.C 3)
  let mPoly : Polynomial ℕ := Polynomial.C (2 * (k + 1)) * M₀Poly
  let tPoly : Polynomial ℕ := Polynomial.X ^ d + Polynomial.C (2 * k + 3)
  let rNew : Polynomial ℕ := mPoly * r + tPoly
  let L'' : Set (List Bool) := padNP L'
  have hL'' : L'' ∈ NPWithOracle A encBits := padNP_mem_NPWithOracle hL'
  have hThr : thresholdNPBits L'' ∈ NPWithOracle A encBits := thresholdNPBits_mem_NPWithOracle hL''
  let mkPairs : List Bool × List Bool → List (List Bool × List Bool) := fun p =>
    let n := p.1.length
    let m := mPoly.eval n
    let rn := r.eval n
    (BitString.listRows m rn (p.2.take (m * rn))).map (fun s => (p.1, s))
  let postPlan : (List Bool × List Bool) × List (QueryPlan 1 Bool) → QueryPlan q Bool :=
    fun ⟨p, plans⟩ =>
      let n := p.1.length
      let M₀ := M₀Poly.eval n
      let m := mPoly.eval n
      let rn := r.eval n
      let u := p.2.drop (m * rn)
      let zsId := (plans.filter fun pl => pl.2 (fun _ => true)).map fun pl => pl.1 0
      let zsNeg := (plans.filter fun pl => !(pl.2 (fun _ => true))).map fun pl => pl.1 0
      let swapped := decide (zsId.length < zsNeg.length)
      let zsA := if swapped then zsNeg else zsId
      let zsB := if swapped then zsId else zsNeg
      buildWin (M₀, zsA, zsB, swapped, u)
  let MNew : List Bool × List Bool → QueryPlan q Bool := fun p =>
    postPlan (p, (mkPairs p).map (fun q' => elimConstPlanBool (M q')))
  have hmkPairs : ComputableInPolyTime mkPairs
      (encPair encBits encBits) (encList (encPair encBits encBits)) := by
    have hx : ComputableInPolyTime (fun p : List Bool × List Bool => p.1)
        (encPair encBits encBits) encBits := ComputableInPolyTime.fst _ _
    have hc : ComputableInPolyTime (fun p : List Bool × List Bool => p.2)
        (encPair encBits encBits) encBits := ComputableInPolyTime.snd _ _
    have hn : ComputableInPolyTime (fun p : List Bool × List Bool => p.1.length)
        (encPair encBits encBits) encUnary :=
      ComputableInPolyTime.length_bits.comp hx
    have hm : ComputableInPolyTime (fun p : List Bool × List Bool => mPoly.eval p.1.length)
        (encPair encBits encBits) encUnary :=
      (ComputableInPolyTime.unary_eval mPoly).comp hn
    have hrn : ComputableInPolyTime (fun p : List Bool × List Bool => r.eval p.1.length)
        (encPair encBits encBits) encUnary :=
      (ComputableInPolyTime.unary_eval r).comp hn
    have htake : ComputableInPolyTime
        (fun p : List Bool × List Bool => p.2.take (mPoly.eval p.1.length * r.eval p.1.length))
        (encPair encBits encBits) encBits :=
      ComputableInPolyTime.bitsTakeWithInput hc (ComputableInPolyTime.unary_mul' hm hrn)
    have hrows : ComputableInPolyTime
        (fun p : List Bool × List Bool =>
          BitString.listRows (mPoly.eval p.1.length) (r.eval p.1.length)
            (p.2.take (mPoly.eval p.1.length * r.eval p.1.length)))
        (encPair encBits encBits) (encList encBits) :=
      ComputableInPolyTime.bitsRowsWithInput hm hrn htake
    refine ComputableInPolyTime.mapWithInput hrows ?_
    exact (hx.comp (ComputableInPolyTime.fst _ _)).prod (ComputableInPolyTime.snd _ _)
  have hpostPlan : ComputableInPolyTime postPlan
      (encPair (encPair encBits encBits) (encList (encQueryPlan 1 encBool)))
      (encQueryPlan q encBool) := by
    let encIn := encPair (encPair encBits encBits) (encList (encQueryPlan 1 encBool))
    have hp : ComputableInPolyTime
        (fun z : (List Bool × List Bool) × List (QueryPlan 1 Bool) => z.1)
        encIn (encPair encBits encBits) := ComputableInPolyTime.fst _ _
    have hplans : ComputableInPolyTime
        (fun z : (List Bool × List Bool) × List (QueryPlan 1 Bool) => z.2)
        encIn (encList (encQueryPlan 1 encBool)) := ComputableInPolyTime.snd _ _
    have hn : ComputableInPolyTime
        (fun z : (List Bool × List Bool) × List (QueryPlan 1 Bool) => z.1.1.length)
        encIn encUnary :=
      ComputableInPolyTime.length_bits.comp ((ComputableInPolyTime.fst _ _).comp hp)
    have hM₀ : ComputableInPolyTime
        (fun z : (List Bool × List Bool) × List (QueryPlan 1 Bool) => M₀Poly.eval z.1.1.length)
        encIn encUnary := (ComputableInPolyTime.unary_eval M₀Poly).comp hn
    have hmr : ComputableInPolyTime
        (fun z : (List Bool × List Bool) × List (QueryPlan 1 Bool) =>
          mPoly.eval z.1.1.length * r.eval z.1.1.length)
        encIn encUnary :=
      ComputableInPolyTime.unary_mul'
        ((ComputableInPolyTime.unary_eval mPoly).comp hn)
        ((ComputableInPolyTime.unary_eval r).comp hn)
    have hu : ComputableInPolyTime
        (fun z : (List Bool × List Bool) × List (QueryPlan 1 Bool) =>
          z.1.2.drop (mPoly.eval z.1.1.length * r.eval z.1.1.length))
        encIn encBits :=
      ComputableInPolyTime.bitsDropWithInput ((ComputableInPolyTime.snd _ _).comp hp) hmr
    have hisId : ComputableInPolyTime (fun pl : QueryPlan 1 Bool => pl.2 (fun _ => true))
        (encQueryPlan 1 encBool) encBool :=
      (ComputableInPolyTime.pi_apply encBool (fun _ : Fin 1 => true)).comp
        (ComputableInPolyTime.snd _ _)
    have hnotId : ComputableInPolyTime (fun pl : QueryPlan 1 Bool => !(pl.2 (fun _ => true)))
        (encQueryPlan 1 encBool) encBool := by fun_prop
    have hq0 : ComputableInPolyTime (fun pl : QueryPlan 1 Bool => pl.1 0)
        (encQueryPlan 1 encBool) encBits :=
      (ComputableInPolyTime.pi_apply encBits 0).comp (ComputableInPolyTime.fst _ _)
    have hzsId : ComputableInPolyTime
        (fun z : (List Bool × List Bool) × List (QueryPlan 1 Bool) =>
          (z.2.filter fun pl => pl.2 (fun _ => true)).map fun pl => pl.1 0)
        encIn (encList encBits) :=
      ComputableInPolyTime.mapWith (encP := encBool)
        (hq0.comp (ComputableInPolyTime.snd encBool (encQueryPlan 1 encBool)))
        (ComputableInPolyTime.const (encOut := encBool) true)
        ((ComputableInPolyTime.filter hisId).comp hplans)
    have hzsNeg : ComputableInPolyTime
        (fun z : (List Bool × List Bool) × List (QueryPlan 1 Bool) =>
          (z.2.filter fun pl => !(pl.2 (fun _ => true))).map fun pl => pl.1 0)
        encIn (encList encBits) :=
      ComputableInPolyTime.mapWith (encP := encBool)
        (hq0.comp (ComputableInPolyTime.snd encBool (encQueryPlan 1 encBool)))
        (ComputableInPolyTime.const (encOut := encBool) true)
        ((ComputableInPolyTime.filter hnotId).comp hplans)
    have hswapped : ComputableInPolyTime
        (fun z : (List Bool × List Bool) × List (QueryPlan 1 Bool) =>
          decide (((z.2.filter fun pl => pl.2 (fun _ => true)).map fun pl => pl.1 0).length <
            ((z.2.filter fun pl => !(pl.2 (fun _ => true))).map fun pl => pl.1 0).length))
        encIn encBool :=
      ComputableInPolyTime.unary_lt'
        ((ComputableInPolyTime.length_list encBits).comp hzsId)
        ((ComputableInPolyTime.length_list encBits).comp hzsNeg)
    have hzsA : ComputableInPolyTime
        (fun z : (List Bool × List Bool) × List (QueryPlan 1 Bool) =>
          if decide (((z.2.filter fun pl => pl.2 (fun _ => true)).map fun pl => pl.1 0).length <
              ((z.2.filter fun pl => !(pl.2 (fun _ => true))).map fun pl => pl.1 0).length)
          then (z.2.filter fun pl => !(pl.2 (fun _ => true))).map fun pl => pl.1 0
          else (z.2.filter fun pl => pl.2 (fun _ => true)).map fun pl => pl.1 0)
        encIn (encList encBits) :=
      ComputableInPolyTime.ite' hswapped hzsNeg hzsId
    have hzsB : ComputableInPolyTime
        (fun z : (List Bool × List Bool) × List (QueryPlan 1 Bool) =>
          if decide (((z.2.filter fun pl => pl.2 (fun _ => true)).map fun pl => pl.1 0).length <
              ((z.2.filter fun pl => !(pl.2 (fun _ => true))).map fun pl => pl.1 0).length)
          then (z.2.filter fun pl => pl.2 (fun _ => true)).map fun pl => pl.1 0
          else (z.2.filter fun pl => !(pl.2 (fun _ => true))).map fun pl => pl.1 0)
        encIn (encList encBits) :=
      ComputableInPolyTime.ite' hswapped hzsId hzsNeg
    exact hbuildWin.comp (hM₀.prod (hzsA.prod (hzsB.prod (hswapped.prod hu))))
  have hMNew : ComputableInPolyTimeWithOracle A MNew (encPair encBits encBits)
      (encQueryPlan q encBool) := by
    have hstep : ComputableInPolyTimeWithOracle A (fun q' => elimConstPlanBool (M q'))
        (encPair encBits encBits) (encQueryPlan 1 encBool) :=
      hM.map computableInPolyTime_elimConstPlanBool
    have hmap : ComputableInPolyTimeWithOracle A
        (fun p => (mkPairs p).map (fun q' => elimConstPlanBool (M q')))
        (encPair encBits encBits) (encList (encQueryPlan 1 encBool)) :=
      ComputableInPolyTimeWithOracle.mapListWithInput ([], [])
        (fun _ => [], fun _ => false) hmkPairs (hstep.preprocess (ComputableInPolyTime.snd _ _))
    exact hmap.map_with (g := fun a b => postPlan (a, b)) hpostPlan
  refine ⟨rNew, MNew, thresholdNPBits L'', hMNew, hThr, fun x hxlen => ?_⟩
  let n := x.length
  have hn1 : 1 ≤ n := le_trans (le_max_right N₀ 1) hxlen
  have hnN₀ : N₀ ≤ n := le_trans (le_max_left N₀ 1) hxlen
  let M₀ := M₀Poly.eval n
  let m := mPoly.eval n
  let rn := r.eval n
  let tn := tPoly.eval n
  have hM₀_eq : M₀ = 4 * n ^ (2 * c) * (n ^ d + 3) := by
    simp [M₀, M₀Poly]
  have hm_eq : m = 2 * (k + 1) * M₀ := by
    simp [m, mPoly, M₀]
  have htn_eq : tn = n ^ d + 2 * k + 3 := by
    simp [tn, tPoly]; omega
  have hrNew_eq : rNew.eval n = m * rn + tn := by
    simp [rNew, m, rn, tn]
  have hM₀_pos : 1 ≤ M₀ := by
    have hpow1 : 1 ≤ n ^ (2 * c) := Nat.one_le_pow _ _ hn1
    have h3 : 1 ≤ n ^ d + 3 := by omega
    rw [hM₀_eq]
    nlinarith
  have hm_pos : 0 < m := by rw [hm_eq]; positivity
  let ans : Bool := decide (x ∈ L)
  let score : BitString rn → ℝ := fun s =>
    if bppCorrect M L' L (x, List.ofFn s) then 1 else 0
  have hscore_range : ∀ s₁ s₂ : BitString rn, |score s₁ - score s₂| ≤ 1 := by
    intro s₁ s₂; dsimp only [score]; split_ifs <;> norm_num
  have hscore_sum : (∑ s : BitString rn, score s) =
      (acceptCount (bppCorrect M L' L) x rn : ℝ) := by
    simp only [score, Finset.sum_boole, acceptCount]
  let Δ : ℝ := 1 / (2 * ((k : ℝ) + 1))
  let δ : ℝ := (1 / 4) * ((n : ℝ) ^ c)⁻¹
  have hnR_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  have htrue_ge : 1 / 2 + Δ + 2 * δ ≤ (∑ s : BitString rn, score s) / (2 : ℝ) ^ rn := by
    rw [hscore_sum]
    have hd := hdec x
    have hnotlt : ¬ n < N₀ := by omega
    simp only [n, hnotlt, ↓reduceIte] at hd
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ rn := by positivity
    rw [le_div_iff₀ h2pos]
    have hlhs : 1 / 2 + Δ + 2 * δ = (1 : ℝ) / 2 + (1 / 2) * (1 / ((k : ℝ) + 1) +
        ((n : ℝ) ^ c)⁻¹) := by
      dsimp only [Δ, δ]; field_simp; ring
    rw [hlhs]
    exact hd
  -- Concentration bound on bad samples
  let badSample : BitString (m * rn) → Prop := fun y =>
    δ ≤ |(∑ i : Fin m, score (BitString.block y i)) / (m : ℝ) -
      (∑ s : BitString rn, score s) / (2 : ℝ) ^ rn|
  have hbad_le : ((Finset.univ.filter badSample).card : ℝ) ≤
      (2 : ℝ) ^ (m * rn) * ((1 / 4) * ((2 : ℝ) ^ (n ^ d))⁻¹) := by
    have hhoeff := card_filter_block_abs_sub_ge m rn hm_pos score (C := 1) (δ := δ)
      zero_lt_one hδ_pos.le hscore_range
    have hexp_arg : -(((n ^ d + 3 : ℕ) : ℝ)) ≥ -2 * (m : ℝ) * δ ^ 2 / 1 ^ 2 := by
      have hm_ge : (8 : ℝ) * ((n : ℝ) ^ c) ^ 2 * ((n ^ d : ℝ) + 3) ≤ (m : ℝ) := by
        have hnat : 8 * n ^ (2 * c) * (n ^ d + 3) ≤ m := by
          rw [hm_eq, hM₀_eq]
          have h1 : 1 ≤ k + 1 := by omega
          nlinarith
        have hcast : ((8 * n ^ (2 * c) * (n ^ d + 3) : ℕ) : ℝ) ≤ (m : ℝ) := by
          exact_mod_cast hnat
        push_cast at hcast
        rw [show (n : ℝ) ^ (2 * c) = ((n : ℝ) ^ c) ^ 2 by rw [mul_comm, pow_mul]] at hcast
        exact hcast
      have hnc_ne : ((n : ℝ) ^ c) ^ 2 ≠ 0 := by positivity
      have hcalc : -2 * (m : ℝ) * δ ^ 2 / 1 ^ 2 = -((m : ℝ) / (8 * ((n : ℝ) ^ c) ^ 2)) := by
        dsimp only [δ]; field_simp; norm_num
      rw [hcalc, ge_iff_le, neg_le_neg_iff]
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 8 * ((n : ℝ) ^ c) ^ 2)]
      push_cast
      linarith
    have hexp_le : 2 * Real.exp (-2 * (m : ℝ) * δ ^ 2 / 1 ^ 2) ≤
        (1 / 4) * ((2 : ℝ) ^ (n ^ d))⁻¹ := by
      have h1 : Real.exp (-2 * (m : ℝ) * δ ^ 2 / 1 ^ 2) ≤ Real.exp (-((n ^ d + 3 : ℕ) : ℝ)) :=
        Real.exp_le_exp.mpr hexp_arg
      have h2 := exp_neg_le_two_pow_inv (n ^ d + 3)
      have h3 : ((2 : ℝ) ^ (n ^ d + 3))⁻¹ = (1 / 8) * ((2 : ℝ) ^ (n ^ d))⁻¹ := by
        rw [pow_add]; norm_num
      linarith
    exact hhoeff.trans (mul_le_mul_of_nonneg_left hexp_le (by positivity))
  -- For every good sample, apply `hgoodWin` to bound the inner count over `u : BitString tn`
  have hgood_inner : ∀ y : BitString (m * rn), ¬ badSample y →
      ((1 : ℝ) / 2 + (q : ℝ) / (2 * (k : ℝ))) * (2 : ℝ) ^ tn - (2 * k : ℝ) ≤
        ((Finset.univ.filter fun u : BitString tn =>
          bppCorrect MNew (thresholdNPBits L'') L
            (x, List.ofFn (Fin.append y u)) = true).card : ℝ) := by
    intro y hy_good
    have hy_lt : |(∑ i : Fin m, score (BitString.block y i)) / (m : ℝ) -
        (∑ s : BitString rn, score s) / (2 : ℝ) ^ rn| < δ := not_le.mp hy_good
    have hemp_gt : 1 / 2 + Δ < (∑ i : Fin m, score (BitString.block y i)) / (m : ℝ) := by
      have hsub := (abs_lt.mp hy_lt).1
      linarith
    -- Unfold `MNew (x, List.ofFn (Fin.append y u))` to `buildWin (M₀, zsA, zsB, swapped, ...)`
    let g : Fin m → QueryPlan 1 Bool := fun i =>
      elimConstPlanBool (M (x, List.ofFn (BitString.block y i)))
    let isId : QueryPlan 1 Bool → Bool := fun pl => pl.2 (fun _ => true)
    let zsId : List (List Bool) := ((List.ofFn g).filter isId).map fun pl => pl.1 0
    let zsNeg : List (List Bool) := ((List.ofFn g).filter fun pl => !(isId pl)).map fun pl => pl.1 0
    let swapped : Bool := decide (zsId.length < zsNeg.length)
    let zsA : List (List Bool) := if swapped then zsNeg else zsId
    let zsB : List (List Bool) := if swapped then zsId else zsNeg
    have hMNew_eq : ∀ u : BitString tn,
        MNew (x, List.ofFn (Fin.append y u)) =
          buildWin (M₀, zsA, zsB, swapped, List.ofFn u) := by
      intro u
      have htake := take_ofFn_fin_append y u
      have hdrop := drop_ofFn_fin_append y u
      have hrows : BitString.listRows m rn (List.ofFn (Fin.append y u) |>.take (m * rn)) =
          List.ofFn (fun i : Fin m => List.ofFn (BitString.block y i)) := by
        rw [htake, BitString.listRows_ofFn]
      have hplans : (mkPairs (x, List.ofFn (Fin.append y u))).map
          (fun q' => elimConstPlanBool (M q')) = List.ofFn g := by
        simp only [mkPairs, n, m, rn, hrows, List.map_ofFn, Function.comp_def, g]
      simp only [MNew, postPlan, n, M₀, m, rn, hplans, hdrop, zsId, zsNeg, isId, swapped, zsA, zsB]
    have hlen_id : zsId.length = (Finset.univ.filter fun i : Fin m => isId (g i) = true).card := by
      simp only [zsId, List.length_map, length_filter_ofFn]
    have hlen_neg : zsNeg.length =
        (Finset.univ.filter fun i : Fin m => isId (g i) = false).card := by
      simp only [zsNeg, List.length_map, length_filter_ofFn, Bool.not_eq_true']
    have hlen_sum : zsId.length + zsNeg.length = m := by
      rw [hlen_id, hlen_neg]
      have h := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin m))) (fun i => isId (g i) = true)
      simpa [Bool.not_eq_true, Fintype.card_fin] using h
    have hc_id : (Finset.univ.filter fun j : Fin zsId.length => zsId[j] ∈ L'').card =
        (Finset.univ.filter fun i : Fin m => isId (g i) = true ∧ (g i).1 0 ∈ L'').card := by
      simpa [zsId, decide_eq_true_eq] using
        card_filter_map_filter_ofFn g isId (fun pl => pl.1 0) (fun z => decide (z ∈ L''))
    have hc_neg : (Finset.univ.filter fun j : Fin zsNeg.length => zsNeg[j] ∈ L'').card =
        (Finset.univ.filter fun i : Fin m => isId (g i) = false ∧ (g i).1 0 ∈ L'').card := by
      simpa [zsNeg, decide_eq_true_eq, Bool.not_eq_true'] using
        card_filter_map_filter_ofFn g (fun pl => !(isId pl)) (fun pl => pl.1 0)
          (fun z => decide (z ∈ L''))
    -- Express empirical output-true count via `c_id + (n_neg - c_neg)`
    have heval_g : ∀ i : Fin m,
        evalQueryPlan L' (M (x, List.ofFn (BitString.block y i))) =
          if isId (g i) then decide ((g i).1 0 ∈ L'') else !(decide ((g i).1 0 ∈ L'')) := by
      intro i
      rw [← evalQueryPlan_elimConstPlanBool L']
      change evalQueryPlan L'' (g i) = _
      rw [evalQueryPlan_eq L'']
      have hfn : (fun j : Fin 1 => decide ((g i).1 j ∈ L'')) =
          fun _ => decide ((g i).1 0 ∈ L'') :=
        funext fun j => by rw [Subsingleton.elim j 0]
      rw [hfn]
      have hnc := elimConstPlanBool_nonconst (M (x, List.ofFn (BitString.block y i)))
      change (g i).2 (fun _ => false) = !((g i).2 (fun _ => true)) at hnc
      cases hid : isId (g i) <;> cases hmem : decide ((g i).1 0 ∈ L'')
      · simp only [isId] at hid; rw [hid] at hnc; simpa using hnc
      · simp only [isId] at hid; exact hid
      · simp only [isId] at hid; rw [hid] at hnc; simpa using hnc
      · simp only [isId] at hid; exact hid
    let cId := (Finset.univ.filter fun j : Fin zsId.length => zsId[j] ∈ L'').card
    let cNeg := (Finset.univ.filter fun j : Fin zsNeg.length => zsNeg[j] ∈ L'').card
    have htrue_cnt : (Finset.univ.filter fun i : Fin m =>
        evalQueryPlan L' (M (x, List.ofFn (BitString.block y i))) = true).card =
        cId + (zsNeg.length - cNeg) := by
      let S1 := Finset.univ.filter fun i : Fin m => isId (g i) = true ∧ (g i).1 0 ∈ L''
      let S2 := Finset.univ.filter fun i : Fin m => isId (g i) = false ∧ (g i).1 0 ∉ L''
      have hsplit : (Finset.univ.filter fun i : Fin m =>
          evalQueryPlan L' (M (x, List.ofFn (BitString.block y i))) = true) = S1 ∪ S2 := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, S1, S2,
          heval_g i]
        cases isId (g i) <;> simp
      have hdisj : Disjoint S1 S2 := by
        rw [Finset.disjoint_left]; intro i h1 h2
        simp only [S1, S2, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        rw [h1.1] at h2; cases h2.1
      have hS2 : S2.card + cNeg = zsNeg.length := by
        dsimp only [cNeg]
        rw [hc_neg, hlen_neg]
        have hdisj' : Disjoint S2
            (Finset.univ.filter fun i : Fin m => isId (g i) = false ∧ (g i).1 0 ∈ L'') := by
          rw [Finset.disjoint_left]; intro i h1 h2
          simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          exact h1.2 h2.2
        rw [← Finset.card_union_of_disjoint hdisj']
        congr 1; ext i; simp only [S2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and]
        by_cases hmem : (g i).1 0 ∈ L'' <;> simp [hmem]
      rw [hsplit, Finset.card_union_of_disjoint hdisj, ← hc_id]
      omega
    have hscore_eq : (∑ i : Fin m, score (BitString.block y i)) =
        ((Finset.univ.filter fun i : Fin m =>
          evalQueryPlan L' (M (x, List.ofFn (BitString.block y i))) = ans).card : ℝ) := by
      simp only [score, Finset.sum_boole, bppCorrect_eq_true_iff, ans]
    have hcNeg_le : cNeg ≤ zsNeg.length := by
      dsimp only [cNeg]
      simpa [Fintype.card_fin] using Finset.card_filter_le (Finset.univ : Finset (Fin zsNeg.length))
        (fun j => zsNeg[j] ∈ L'')
    have hdiff_id_neg :
        let a0 : ℝ := (2 * (cId : ℝ) - (zsId.length : ℝ)) / (2 * (m : ℝ))
        let b0 : ℝ := (2 * (cNeg : ℝ) - (zsNeg.length : ℝ)) / (2 * (m : ℝ))
        if ans then a0 - b0 > Δ else b0 - a0 > Δ := by
      have hmR_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
      have hsumR : (zsId.length : ℝ) + (zsNeg.length : ℝ) = (m : ℝ) := by exact_mod_cast hlen_sum
      have htrue_cntR : ((Finset.univ.filter fun i : Fin m =>
          evalQueryPlan L' (M (x, List.ofFn (BitString.block y i))) = true).card : ℝ) =
          (cId : ℝ) + ((zsNeg.length : ℝ) - (cNeg : ℝ)) := by
        rw [htrue_cnt, Nat.cast_add, Nat.cast_sub hcNeg_le]
      cases hans : ans
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hcompl : (Finset.univ.filter fun i : Fin m =>
            evalQueryPlan L' (M (x, List.ofFn (BitString.block y i))) = true).card +
            (Finset.univ.filter fun i : Fin m =>
              evalQueryPlan L' (M (x, List.ofFn (BitString.block y i))) = false).card = m := by
          have h := Finset.card_filter_add_card_filter_not
            (s := (Finset.univ : Finset (Fin m)))
            (fun i => evalQueryPlan L' (M (x, List.ofFn (BitString.block y i))) = true)
          simpa [Bool.not_eq_true, Fintype.card_fin] using h
        have hcomplR : ((Finset.univ.filter fun i : Fin m =>
            evalQueryPlan L' (M (x, List.ofFn (BitString.block y i))) = true).card : ℝ) +
            ((Finset.univ.filter fun i : Fin m =>
              evalQueryPlan L' (M (x, List.ofFn (BitString.block y i))) = false).card : ℝ) =
            (m : ℝ) := by exact_mod_cast hcompl
        rw [hscore_eq, hans] at hemp_gt
        have heq : (2 * (cNeg : ℝ) - (zsNeg.length : ℝ)) / (2 * (m : ℝ)) -
            (2 * (cId : ℝ) - (zsId.length : ℝ)) / (2 * (m : ℝ)) =
            ((Finset.univ.filter fun i : Fin m =>
              evalQueryPlan L' (M (x, List.ofFn (BitString.block y i))) = false).card : ℝ) /
              (m : ℝ) - 1 / 2 := by
          have hfalseR : ((Finset.univ.filter fun i : Fin m =>
              evalQueryPlan L' (M (x, List.ofFn (BitString.block y i))) = false).card : ℝ) =
              (m : ℝ) - ((cId : ℝ) + ((zsNeg.length : ℝ) - (cNeg : ℝ))) := by linarith
          rw [hfalseR]; field_simp; linarith
        linarith
      · simp only [↓reduceIte]
        rw [hscore_eq, hans] at hemp_gt
        have heq : (2 * (cId : ℝ) - (zsId.length : ℝ)) / (2 * (m : ℝ)) -
            (2 * (cNeg : ℝ) - (zsNeg.length : ℝ)) / (2 * (m : ℝ)) =
            ((Finset.univ.filter fun i : Fin m =>
              evalQueryPlan L' (M (x, List.ofFn (BitString.block y i))) = true).card : ℝ) /
              (m : ℝ) - 1 / 2 := by
          rw [htrue_cntR]; field_simp; linarith
        linarith
    have hzs_sum : zsA.length + zsB.length = 2 * (k + 1) * M₀ := by
      dsimp only [zsA, zsB]; split_ifs <;> omega
    have hzs_le : zsB.length ≤ zsA.length := by
      dsimp only [zsA, zsB, swapped]
      split_ifs with h <;> simp only [decide_eq_true_eq] at h <;> omega
    have hwin : ((1 : ℝ) / 2 + (q : ℝ) / (2 * (k : ℝ))) * (2 : ℝ) ^ tn - (2 * k : ℝ) ≤
        ((Finset.univ.filter fun u : BitString tn =>
          evalQueryPlan (thresholdNPBits L'')
            (buildWin (M₀, zsA, zsB, swapped, List.ofFn u)) = ans).card : ℝ) := by
      by_cases hswap : zsId.length < zsNeg.length
      · have hsw : swapped = true := decide_eq_true hswap
        have hA : zsA = zsNeg := by simp [zsA, hsw]
        have hB : zsB = zsId := by simp [zsB, hsw]
        rw [hsw, hA, hB]
        refine hgoodWin L'' M₀ tn zsNeg zsId true ans hM₀_pos (by omega) (by omega) ?_
        cases hans : ans
        · simp only [hans, Bool.false_eq_true, ↓reduceIte] at hdiff_id_neg
          simp only [Bool.not_false, ↓reduceIte, ← hm_eq]
          exact hdiff_id_neg
        · simp only [hans, ↓reduceIte] at hdiff_id_neg
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, ← hm_eq]
          exact hdiff_id_neg
      · have hsw : swapped = false := decide_eq_false hswap
        have hA : zsA = zsId := by simp [zsA, hsw]
        have hB : zsB = zsNeg := by simp [zsB, hsw]
        rw [hsw, hA, hB]
        refine hgoodWin L'' M₀ tn zsId zsNeg false ans hM₀_pos (by omega) (by omega) ?_
        cases hans : ans
        · simp only [hans, Bool.false_eq_true, ↓reduceIte] at hdiff_id_neg
          simp only [Bool.false_eq_true, ↓reduceIte, ← hm_eq]
          exact hdiff_id_neg
        · simp only [hans, ↓reduceIte] at hdiff_id_neg
          simp only [Bool.false_eq_true, ↓reduceIte, ← hm_eq]
          exact hdiff_id_neg
    refine hwin.trans_eq ?_
    congr 1
    congr 1
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, bppCorrect_eq_true_iff, hMNew_eq u,
      ans]
  -- Combine good samples with modulo-sampling error bound
  have hacc_eq : acceptCount (bppCorrect MNew (thresholdNPBits L'') L) x (rNew.eval n) =
      ∑ y : BitString (m * rn),
        (Finset.univ.filter fun u : BitString tn =>
          bppCorrect MNew (thresholdNPBits L'') L (x, List.ofFn (Fin.append y u)) = true).card := by
    rw [acceptCount, hrNew_eq]
    have hbij := card_filter_bitString_add (m * rn) tn
      (fun y u => bppCorrect MNew (thresholdNPBits L'') L (x, List.ofFn (Fin.append y u)) = true)
    refine Eq.trans ?_ hbij
    congr 1
    ext s
    have hsf : Fin.append (fun i : Fin (m * rn) => s (Fin.castAdd tn i))
        (fun j : Fin tn => s (Fin.natAdd (m * rn) j)) = s := by
      funext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simp [Fin.append_left]
      · simp [Fin.append_right]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hsf]
  rw [show x.length = n from rfl, hacc_eq, hrNew_eq]
  have hsum_ge :
      (((Finset.univ.filter fun y : BitString (m * rn) => ¬ badSample y).card : ℝ)) *
        (((1 : ℝ) / 2 + (q : ℝ) / (2 * (k : ℝ))) * (2 : ℝ) ^ tn - (2 * k : ℝ)) ≤
      ((∑ y : BitString (m * rn),
        (Finset.univ.filter fun u : BitString tn =>
          bppCorrect MNew (thresholdNPBits L'') L
            (x, List.ofFn (Fin.append y u)) = true).card : ℕ) : ℝ) := by
    push_cast
    calc ((Finset.univ.filter fun y : BitString (m * rn) => ¬ badSample y).card : ℝ) *
            (((1 : ℝ) / 2 + (q : ℝ) / (2 * (k : ℝ))) * (2 : ℝ) ^ tn - (2 * k : ℝ))
        = ∑ _ ∈ Finset.univ.filter (fun y : BitString (m * rn) => ¬ badSample y),
            (((1 : ℝ) / 2 + (q : ℝ) / (2 * (k : ℝ))) * (2 : ℝ) ^ tn - (2 * k : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ y ∈ Finset.univ.filter (fun y : BitString (m * rn) => ¬ badSample y),
            ((Finset.univ.filter fun u : BitString tn =>
              bppCorrect MNew (thresholdNPBits L'') L
                (x, List.ofFn (Fin.append y u)) = true).card : ℝ) :=
            Finset.sum_le_sum fun y hy => hgood_inner y (Finset.mem_filter.mp hy).2
      _ ≤ ∑ y : BitString (m * rn),
            ((Finset.univ.filter fun u : BitString tn =>
              bppCorrect MNew (thresholdNPBits L'') L
                (x, List.ofFn (Fin.append y u)) = true).card : ℝ) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.cast_nonneg _
  have hgood_card : (2 : ℝ) ^ (m * rn) * (1 - (1 / 4) * ((2 : ℝ) ^ (n ^ d))⁻¹) ≤
      ((Finset.univ.filter fun y : BitString (m * rn) => ¬ badSample y).card : ℝ) := by
    have hcompl := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (BitString (m * rn)))) badSample
    have hcomplR : ((Finset.univ.filter badSample).card : ℝ) +
        ((Finset.univ.filter fun y : BitString (m * rn) => ¬ badSample y).card : ℝ) =
        (2 : ℝ) ^ (m * rn) := by
      have htot : (Finset.univ : Finset (BitString (m * rn))).card = 2 ^ (m * rn) := by
        simp [Fintype.card_bool, Fintype.card_fin]
      rw [htot] at hcompl
      exact_mod_cast hcompl
    linarith
  have hmod_err : (2 * k : ℝ) ≤ (1 / 4) * ((2 : ℝ) ^ (n ^ d))⁻¹ * (2 : ℝ) ^ tn := by
    have hpow_nat : 8 * k ≤ 2 ^ (2 * k + 3) := by
      have h2k : ∀ j : ℕ, j ≤ 2 ^ (2 * j) := by
        intro j
        induction j with
        | zero => simp
        | succ j ih =>
          rw [show 2 * (j + 1) = 2 * j + 2 by omega, pow_add]
          have h1 : 1 ≤ 2 ^ (2 * j) := Nat.one_le_pow _ _ (by decide)
          have h4 : 2 ^ 2 = 4 := by decide
          omega
      have hk2 := h2k k
      rw [pow_add]
      have : 2 ^ 3 = 8 := by decide
      omega
    have hpowR : (8 * k : ℝ) ≤ (2 : ℝ) ^ (2 * k + 3) := by exact_mod_cast hpow_nat
    have htn_pow : (2 : ℝ) ^ tn = (2 : ℝ) ^ (n ^ d) * (2 : ℝ) ^ (2 * k + 3) := by
      rw [htn_eq, show n ^ d + 2 * k + 3 = n ^ d + (2 * k + 3) by omega, pow_add]
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (n ^ d) := by positivity
    rw [htn_pow]
    have hcancel : ((2 : ℝ) ^ (n ^ d))⁻¹ * ((2 : ℝ) ^ (n ^ d) * (2 : ℝ) ^ (2 * k + 3)) =
        (2 : ℝ) ^ (2 * k + 3) := by field_simp
    rw [mul_assoc, hcancel]
    linarith
  have hp0_le1 : (1 : ℝ) / 2 + (q : ℝ) / (2 * (k : ℝ)) ≤ 1 := by
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hqkR : (q : ℝ) ≤ (k : ℝ) := by exact_mod_cast hqk
    rw [show (q : ℝ) / (2 * (k : ℝ)) = ((q : ℝ) / (k : ℝ)) / 2 by ring]
    have : (q : ℝ) / (k : ℝ) ≤ 1 := (div_le_one hkpos).mpr hqkR
    linarith
  have hinner_nonneg :
      0 ≤ ((1 : ℝ) / 2 + (q : ℝ) / (2 * (k : ℝ))) * (2 : ℝ) ^ tn - (2 * k : ℝ) := by
    have h2tn_pos : (0 : ℝ) ≤ (2 : ℝ) ^ tn := by positivity
    have hinv_le1 : ((2 : ℝ) ^ (n ^ d))⁻¹ ≤ 1 := by
      exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
    have hqnonneg : (0 : ℝ) ≤ (q : ℝ) / (2 * (k : ℝ)) := by positivity
    nlinarith
  have hmul := mul_le_mul_of_nonneg_right hgood_card hinner_nonneg
  have hfinal_alg :
      ((1 : ℝ) / 2 + (1 / 2) * ((q : ℝ) / (k : ℝ) - ((2 : ℝ) ^ (n ^ d))⁻¹)) *
        (2 : ℝ) ^ (m * rn + tn) ≤
      (2 : ℝ) ^ (m * rn) * (1 - (1 / 4) * ((2 : ℝ) ^ (n ^ d))⁻¹) *
        (((1 : ℝ) / 2 + (q : ℝ) / (2 * (k : ℝ))) * (2 : ℝ) ^ tn - (2 * k : ℝ)) := by
    rw [pow_add]
    have h2mr : (0 : ℝ) ≤ (2 : ℝ) ^ (m * rn) := by positivity
    have h2tn : (0 : ℝ) ≤ (2 : ℝ) ^ tn := by positivity
    have hε1 : (0 : ℝ) ≤ (1 / 4) * ((2 : ℝ) ^ (n ^ d))⁻¹ := by positivity
    have h1m : 0 ≤ 1 - (1 / 4) * ((2 : ℝ) ^ (n ^ d))⁻¹ := by
      have : ((2 : ℝ) ^ (n ^ d))⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
      linarith
    have hstep1 : (1 - (1 / 4) * ((2 : ℝ) ^ (n ^ d))⁻¹) *
        (((1 : ℝ) / 2 + (q : ℝ) / (2 * (k : ℝ))) * (2 : ℝ) ^ tn -
          (1 / 4) * ((2 : ℝ) ^ (n ^ d))⁻¹ * (2 : ℝ) ^ tn) ≤
        (1 - (1 / 4) * ((2 : ℝ) ^ (n ^ d))⁻¹) *
          (((1 : ℝ) / 2 + (q : ℝ) / (2 * (k : ℝ))) * (2 : ℝ) ^ tn - (2 * k : ℝ)) :=
      mul_le_mul_of_nonneg_left (by linarith) h1m
    have hstep2 : ((1 : ℝ) / 2 + (1 / 2) * ((q : ℝ) / (k : ℝ) - ((2 : ℝ) ^ (n ^ d))⁻¹)) *
        (2 : ℝ) ^ tn ≤
        (1 - (1 / 4) * ((2 : ℝ) ^ (n ^ d))⁻¹) *
          (((1 : ℝ) / 2 + (q : ℝ) / (2 * (k : ℝ))) * (2 : ℝ) ^ tn -
            (1 / 4) * ((2 : ℝ) ^ (n ^ d))⁻¹ * (2 : ℝ) ^ tn) := by
      have hfactor : (1 - (1 / 4) * ((2 : ℝ) ^ (n ^ d))⁻¹) *
          (((1 : ℝ) / 2 + (q : ℝ) / (2 * (k : ℝ))) * (2 : ℝ) ^ tn -
            (1 / 4) * ((2 : ℝ) ^ (n ^ d))⁻¹ * (2 : ℝ) ^ tn) =
          (((1 : ℝ) / 2 + (q : ℝ) / (2 * (k : ℝ))) -
            (1 / 4) * ((2 : ℝ) ^ (n ^ d))⁻¹ *
              (1 + ((1 : ℝ) / 2 + (q : ℝ) / (2 * (k : ℝ))) -
                (1 / 4) * ((2 : ℝ) ^ (n ^ d))⁻¹)) * (2 : ℝ) ^ tn := by ring
      rw [hfactor]
      refine mul_le_mul_of_nonneg_right ?_ h2tn
      have hlhs : (1 : ℝ) / 2 + (1 / 2) * ((q : ℝ) / (k : ℝ) - ((2 : ℝ) ^ (n ^ d))⁻¹) =
          ((1 : ℝ) / 2 + (q : ℝ) / (2 * (k : ℝ))) - (1 / 2) * ((2 : ℝ) ^ (n ^ d))⁻¹ := by ring
      rw [hlhs]
      have hinv_nn : (0 : ℝ) ≤ ((2 : ℝ) ^ (n ^ d))⁻¹ := by positivity
      have hfac_le : 1 + ((1 : ℝ) / 2 + (q : ℝ) / (2 * (k : ℝ))) -
          (1 / 4) * ((2 : ℝ) ^ (n ^ d))⁻¹ ≤ 2 := by linarith only [hp0_le1, hinv_nn]
      nlinarith only [hinv_nn, hfac_le]
    have hcomb := hstep2.trans hstep1
    have hmul2 := mul_le_mul_of_nonneg_left hcomb h2mr
    linarith only [hmul2]
  exact (hfinal_alg.trans hmul).trans hsum_ge

/-! ### Reusable Polytime QueryPlan Builder from Window Parameters -/

/-- Build a `q`-query nonadaptive plan from `(zsA, zsB, swapped)` and per-slot `isA_at` and
`thresh_at` functions. -/
private def mkThresholdPlan {q : ℕ} (hq1 : 1 ≤ q)
    (zsA zsB : List (List Bool)) (swapped : Bool)
    (isA_at : Fin q → Bool) (thresh_at : Fin q → ℕ) : QueryPlan q Bool :=
  (fun s : Fin q => encThresholdQuery (if isA_at s then zsA else zsB, thresh_at s),
   fun ans =>
     let res := altEval (isA_at ⟨0, hq1⟩) ans
     if swapped then !res else res)

private theorem computableInPolyTime_mkThresholdPlan {q : ℕ} (hq1 : 1 ≤ q)
    {isA_at : WinInput → Fin q → Bool} {thresh_at : WinInput → Fin q → ℕ}
    (hisA : ∀ s : Fin q, ComputableInPolyTime (fun w => isA_at w s) encWinInput encBool)
    (hthresh : ∀ s : Fin q, ComputableInPolyTime (fun w => thresh_at w s) encWinInput encUnary) :
    ComputableInPolyTime
      (fun w : WinInput => mkThresholdPlan hq1 w.2.1 w.2.2.1 w.2.2.2.1 (isA_at w) (thresh_at w))
      encWinInput (encQueryPlan q encBool) := by
  have hzsA : ComputableInPolyTime (fun w : WinInput => w.2.1) encWinInput (encList encBits) :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
  have hzsB : ComputableInPolyTime (fun w : WinInput => w.2.2.1) encWinInput (encList encBits) :=
    (ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))
  have hswapped : ComputableInPolyTime (fun w : WinInput => w.2.2.2.1) encWinInput encBool :=
    (ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)))
  refine (ComputableInPolyTime.pi fun s => ?_).prod (ComputableInPolyTime.pi fun ans => ?_)
  · have hlist : ComputableInPolyTime (fun w : WinInput => if isA_at w s then w.2.1 else w.2.2.1)
        encWinInput (encList encBits) :=
      ComputableInPolyTime.ite' (hisA s) hzsA hzsB
    exact (ComputableInPolyTime.of_eq (encIn := encThresholdQuery) (encOut := encBits)
      fun _ => rfl).comp (hlist.prod (hthresh s))
  · let evalFin : Bool × Bool → Bool := fun p =>
      let res := altEval p.1 ans
      if p.2 then !res else res
    exact (ComputableInPolyTime.of_finite evalFin).comp ((hisA ⟨0, hq1⟩).prod hswapped)

private theorem evalQueryPlan_mkThresholdPlan {q : ℕ} (hq1 : 1 ≤ q)
    (L'' : Set (List Bool)) [DecidablePred (· ∈ L'')]
    (zsA zsB : List (List Bool)) (swapped : Bool)
    (isA_at : Fin q → Bool) (thresh_at : Fin q → ℕ) :
    evalQueryPlan (thresholdNPBits L'')
      (mkThresholdPlan hq1 zsA zsB swapped isA_at thresh_at) =
      let res := altEval (isA_at ⟨0, hq1⟩) (fun s =>
        if isA_at s then
          decide (thresh_at s ≤ (Finset.univ.filter fun j : Fin zsA.length => zsA[j] ∈ L'').card)
        else
          decide (thresh_at s ≤ (Finset.univ.filter fun j : Fin zsB.length => zsB[j] ∈ L'').card))
      if swapped then !res else res := by
  classical
  rw [evalQueryPlan_eq (thresholdNPBits L'')]
  dsimp only [mkThresholdPlan]
  refine congrArg (fun res => if swapped then !res else res)
    (congrArg (altEval (isA_at ⟨0, hq1⟩)) (funext fun s => ?_))
  have hbool : ∀ b : Bool, b = false ∨ b = true := by decide
  rcases hbool (isA_at s) with h | h
  · simp only [h, Bool.false_eq_true, ↓reduceIte, decide_eq_decide]
    exact encThresholdQuery_mem_thresholdNPBits L'' zsB (thresh_at s)
  · simp only [h, ↓reduceIte, decide_eq_decide]
    exact encThresholdQuery_mem_thresholdNPBits L'' zsA (thresh_at s)

private theorem winInput_M₀ :
    ComputableInPolyTime (fun w : WinInput => w.1) encWinInput encUnary :=
  ComputableInPolyTime.fst _ _

private theorem winInput_nA :
    ComputableInPolyTime (fun w : WinInput => w.2.1.length) encWinInput encUnary :=
  (ComputableInPolyTime.length_list encBits).comp
    ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _))

private theorem winInput_nB :
    ComputableInPolyTime (fun w : WinInput => w.2.2.1.length) encWinInput encUnary :=
  (ComputableInPolyTime.length_list encBits).comp
    ((ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)))

private theorem winInput_u :
    ComputableInPolyTime (fun w : WinInput => w.2.2.2.2) encWinInput encBits :=
  (ComputableInPolyTime.snd _ _).comp
    ((ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)))

private theorem ceilHalfSub_side_eq (nSide cSide addVal subVal : ℕ) {m mark : ℝ} (hm : 0 < m)
    (hmark : mark * (2 * m) = (addVal : ℝ) - (subVal : ℝ)) :
    decide (ceilHalfSub (nSide + addVal) subVal ≤ cSide) =
      decide ((2 * (cSide : ℝ) - (nSide : ℝ)) / (2 * m) ≥ mark) := by
  rw [decide_eq_decide, ceilHalfSub_le_iff_real, ge_iff_le, le_div_iff₀ (by positivity), hmark]
  push_cast
  constructor <;> intro h <;> linarith

private theorem empirical_ab_bounds {k M₀ : ℕ} (hM₀ : 0 < M₀) (zsA zsB : List (List Bool))
    (L'' : Set (List Bool)) [DecidablePred (· ∈ L'')]
    (hsum : zsA.length + zsB.length = 2 * (k + 1) * M₀) :
    let m : ℝ := ((2 * (k + 1) * M₀ : ℕ) : ℝ)
    let Δ : ℝ := 1 / (2 * ((k : ℝ) + 1))
    let cA : ℕ := (Finset.univ.filter fun j : Fin zsA.length => zsA[j.val] ∈ L'').card
    let cB : ℕ := (Finset.univ.filter fun j : Fin zsB.length => zsB[j.val] ∈ L'').card
    let a' : ℝ := (2 * (cA : ℝ) - (zsA.length : ℝ)) / (2 * m)
    let b' : ℝ := (2 * (cB : ℝ) - (zsB.length : ℝ)) / (2 * m)
    let α : ℝ := (zsA.length : ℝ) / (2 * m)
    let β : ℝ := (zsB.length : ℝ) / (2 * m)
    0 < m ∧ 0 < Δ ∧ 2 * m * Δ = (2 * M₀ : ℕ) ∧ α + β = ((k : ℝ) + 1) * Δ ∧
      -α ≤ a' ∧ a' ≤ α ∧ -β ≤ b' ∧ b' ≤ β := by
  intro m Δ cA cB a' b' α β
  have hm_pos : (0 : ℝ) < m := by
    dsimp only [m]; exact_mod_cast (by positivity : 0 < 2 * (k + 1) * M₀)
  have hΔ_pos : 0 < Δ := by dsimp only [Δ]; positivity
  refine ⟨hm_pos, hΔ_pos, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [m, Δ]; push_cast; field_simp
  · have hsumR : (zsA.length : ℝ) + (zsB.length : ℝ) = m := by dsimp only [m]; exact_mod_cast hsum
    dsimp only [α, β, Δ]; field_simp; linarith
  · dsimp only [α, a']; rw [← neg_div, div_le_div_iff_of_pos_right (by positivity)]
    have : (0 : ℝ) ≤ (cA : ℝ) := Nat.cast_nonneg _; linarith
  · dsimp only [α, a']; rw [div_le_div_iff_of_pos_right (by positivity)]
    have hcA_le : (cA : ℝ) ≤ (zsA.length : ℝ) := by
      exact_mod_cast (Finset.card_filter_le _ _).trans_eq (by simp [Fintype.card_fin])
    linarith
  · dsimp only [β, b']; rw [← neg_div, div_le_div_iff_of_pos_right (by positivity)]
    have : (0 : ℝ) ≤ (cB : ℝ) := Nat.cast_nonneg _; linarith
  · dsimp only [β, b']; rw [div_le_div_iff_of_pos_right (by positivity)]
    have hcB_le : (cB : ℝ) ≤ (zsB.length : ℝ) := by
      exact_mod_cast (Finset.card_filter_le _ _).trans_eq (by simp [Fintype.card_fin])
    linarith

/-! ### Theorem 1(i): Odd `k` and Odd `q` -/

/-- **Theorem 1(i)** (relativized, Section 3.1.1 & 3.1.3): for odd `k` and odd `q` with
`1 ≤ q ≤ k` and any oracle `A`, `BPP_{> 1/(k+1)}^{NP[1], A} ⊆ BPP_{q/k >}^{NP||[q], A}`. -/
theorem theorem1_i_relativized (A : Set (List Bool)) (k q : ℕ)
    (hk : Odd k) (hq : Odd q) (hq1 : 1 ≤ q) (hqk : q ≤ k) :
    BPPNPAboveWithOracle A 1 (1 / ((k : ℝ) + 1)) ⊆
      BPPNPBelowWithOracle A q ((q : ℝ) / (k : ℝ)) := by
  intro L hL
  rw [mem_BPPNPBelowWithOracle_iff]
  intro d
  have hkpos : 0 < k := by omega
  let isA_at : WinInput → Fin q → Bool := fun w s =>
    let i := sampleMod k hkpos w.2.2.2.2
    decide (cyclicWinIdx k q (i.val + 1) s.val % 2 = 1)
  let thresh_at : WinInput → Fin q → ℕ := fun w s =>
    let M₀ := w.1
    let nA := w.2.1.length
    let nB := w.2.2.1.length
    let i := sampleMod k hkpos w.2.2.2.2
    let idx := cyclicWinIdx k q (i.val + 1) s.val
    let nSide := if decide (idx % 2 = 1) then nA else nB
    ceilHalfSub (nSide + 2 * M₀ * idx) (2 * M₀ * ((k + 1) / 2))
  let buildWin : WinInput → QueryPlan q Bool := fun w =>
    mkThresholdPlan hq1 w.2.1 w.2.2.1 w.2.2.2.1 (isA_at w) (thresh_at w)
  have hbuildWin : ComputableInPolyTime buildWin encWinInput (encQueryPlan q encBool) := by
    have hmod : ComputableInPolyTime (fun w : WinInput => sampleMod k hkpos w.2.2.2.2)
        encWinInput (encFinite (Fin k)) := (computableInPolyTime_sampleMod k hkpos).comp winInput_u
    have h2M₀ := ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) winInput_M₀
    refine computableInPolyTime_mkThresholdPlan hq1 (fun s => ?_) (fun s => ?_)
    · exact (ComputableInPolyTime.of_finite fun i : Fin k =>
        decide (cyclicWinIdx k q (i.val + 1) s.val % 2 = 1)).comp hmod
    · have hidx := (ComputableInPolyTime.of_finite (encOut := encUnary) fun i : Fin k =>
        cyclicWinIdx k q (i.val + 1) s.val).comp hmod
      have hcond := (ComputableInPolyTime.of_finite (encOut := encBool) fun i : Fin k =>
        decide (cyclicWinIdx k q (i.val + 1) s.val % 2 = 1)).comp hmod
      exact computableInPolyTime_ceilHalfSub
        (ComputableInPolyTime.unary_add' (ComputableInPolyTime.ite' hcond winInput_nA winInput_nB)
          (ComputableInPolyTime.unary_mul' h2M₀ hidx))
        (ComputableInPolyTime.unary_mul' h2M₀ (ComputableInPolyTime.const ((k + 1) / 2)))
  refine twoSided_sample_amplify hq1 hqk hL d buildWin hbuildWin ?_
  intro L'' _ M₀ t zsA zsB swapped ans hM₀ hsum hle m Δ cA cB a' b' ans' hgap
  obtain ⟨hm_pos, hΔ_pos, _, _, _, _, hb_lo, hb_hi⟩ := empirical_ab_bounds hM₀ zsA zsB L'' hsum
  change (0 : ℝ) < m at hm_pos
  let β : ℝ := (zsB.length : ℝ) / (2 * m)
  have hβ_le : β ≤ (((k + 1) / 2 : ℕ) : ℝ) * Δ := by
    have hk_odd : k % 2 = 1 := Nat.odd_iff.mp hk
    have hdivR : 2 * (((k + 1) / 2 : ℕ) : ℝ) = (k : ℝ) + 1 := by
      exact_mod_cast (by omega : 2 * ((k + 1) / 2) = k + 1)
    have hnB_le : 2 * (zsB.length : ℝ) ≤ m := by
      dsimp only [m]; exact_mod_cast (by omega : 2 * zsB.length ≤ 2 * (k + 1) * M₀)
    dsimp only [β, Δ]
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * m)]
    have h2 : (((k + 1) / 2 : ℕ) : ℝ) * (1 / (2 * ((k : ℝ) + 1))) * (2 * m) = m / 2 := by
      field_simp; linarith
    linarith
  have hcnt := odd_k_odd_q_window_count k q hk hq hq1 hqk hΔ_pos hb_lo hb_hi hβ_le ans' hgap
  let good : Fin k → Prop := fun i =>
    let t₀ := decide (cyclicWinIdx k q (i.val + 1) 0 % 2 = 1)
    let evalAns : Fin q → Bool := fun s =>
      let idx := cyclicWinIdx k q (i.val + 1) s.val
      let γ : ℝ := ((idx : ℝ) - (((k + 1) / 2 : ℕ) : ℝ)) * Δ
      if idx % 2 = 1 then decide (a' ≥ γ) else decide (b' ≥ γ)
    altEval t₀ evalAns = ans'
  have hmod_ge := card_filter_sampleMod_good_ge k hkpos t good
  have h2mΔ : 2 * m * Δ = (2 * M₀ : ℕ) := by dsimp only [m, Δ]; push_cast; field_simp
  have heval_eq : ∀ u : BitString t,
      (evalQueryPlan (thresholdNPBits L'') (buildWin (M₀, zsA, zsB, swapped, List.ofFn u)) = ans) ↔
        good (sampleMod k hkpos (List.ofFn u)) := by
    intro u
    rw [evalQueryPlan_mkThresholdPlan hq1 L'' zsA zsB swapped]
    have hswap_iff : ∀ res : Bool, ((if swapped then !res else res) = ans) ↔ res = ans' := by
      intro res; cases swapped <;> cases ans <;> cases res <;> simp [ans']
    rw [hswap_iff]
    dsimp only [good, isA_at, thresh_at]
    refine iff_of_eq (congrArg (· = ans') (congrArg (altEval _) (funext fun s => ?_)))
    let idx := cyclicWinIdx k q ((sampleMod k hkpos (List.ofFn u)).val + 1) s.val
    have hmul : ((idx : ℝ) - (((k + 1) / 2 : ℕ) : ℝ)) * Δ * (2 * m) =
        ((2 * M₀ * idx : ℕ) : ℝ) - ((2 * M₀ * ((k + 1) / 2) : ℕ) : ℝ) := by
      push_cast
      calc ((idx : ℝ) - (((k + 1) / 2 : ℕ) : ℝ)) * Δ * (2 * m)
          = ((idx : ℝ) - (((k + 1) / 2 : ℕ) : ℝ)) * (2 * m * Δ) := by ring
        _ = ((idx : ℝ) - (((k + 1) / 2 : ℕ) : ℝ)) * (2 * (M₀ : ℝ)) := by rw [h2mΔ]; push_cast; rfl
        _ = 2 * (M₀ : ℝ) * (idx : ℝ) - 2 * (M₀ : ℝ) * (((k + 1) / 2 : ℕ) : ℝ) := by ring
    change (if decide (idx % 2 = 1) then
        decide (ceilHalfSub ((if decide (idx % 2 = 1) then zsA.length else zsB.length) +
          2 * M₀ * idx) (2 * M₀ * ((k + 1) / 2)) ≤ cA)
      else decide (ceilHalfSub ((if decide (idx % 2 = 1) then zsA.length else zsB.length) +
          2 * M₀ * idx) (2 * M₀ * ((k + 1) / 2)) ≤ cB)) =
      (if idx % 2 = 1 then decide (a' ≥ ((idx : ℝ) - (((k + 1) / 2 : ℕ) : ℝ)) * Δ)
       else decide (b' ≥ ((idx : ℝ) - (((k + 1) / 2 : ℕ) : ℝ)) * Δ))
    by_cases hpar : idx % 2 = 1
    · simp only [hpar, decide_true, ↓reduceIte]
      exact ceilHalfSub_side_eq zsA.length cA (2 * M₀ * idx) (2 * M₀ * ((k + 1) / 2)) hm_pos hmul
    · simp only [hpar, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact ceilHalfSub_side_eq zsB.length cB (2 * M₀ * idx) (2 * M₀ * ((k + 1) / 2)) hm_pos hmul
  have hcard_eq : (Finset.univ.filter fun u : BitString t =>
      evalQueryPlan (thresholdNPBits L'')
        (buildWin (M₀, zsA, zsB, swapped, List.ofFn u)) = ans).card =
      (Finset.univ.filter fun u : BitString t => good (sampleMod k hkpos (List.ofFn u))).card := by
    congr 1; ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, heval_eq u]
  rw [hcard_eq]
  have hcntR : ((1 : ℝ) / 2 + (q : ℝ) / (2 * (k : ℝ))) ≤
      ((Finset.univ.filter good).card : ℝ) / (k : ℝ) := by
    have hk_odd : k % 2 = 1 := Nat.odd_iff.mp hk
    have hq_odd : q % 2 = 1 := Nat.odd_iff.mp hq
    have h2divR : 2 * (((k + q) / 2 : ℕ) : ℝ) = (k : ℝ) + (q : ℝ) := by
      exact_mod_cast (by omega : 2 * ((k + q) / 2) = k + q)
    have hcnt' : (((k + q) / 2 : ℕ) : ℝ) ≤ ((Finset.univ.filter good).card : ℝ) :=
      Nat.cast_le.mpr hcnt
    rw [le_div_iff₀ (Nat.cast_pos.mpr hkpos)]
    have hlhs : ((1 : ℝ) / 2 + (q : ℝ) / (2 * (k : ℝ))) * (k : ℝ) = ((k : ℝ) + (q : ℝ)) / 2 := by
      field_simp
    linarith
  have hmul := mul_le_mul_of_nonneg_right hcntR (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ t)
  have hk_le : (k : ℝ) ≤ (2 * k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
  linarith

/-- **Theorem 1(i)** (unrelativized): for odd `k` and odd `q` with `1 ≤ q ≤ k`,
`BPP_{> 1/(k+1)}^{NP[1]} ⊆ BPP_{q/k >}^{NP||[q]}`. -/
theorem theorem1_i (k q : ℕ) (hk : Odd k) (hq : Odd q) (hq1 : 1 ≤ q) (hqk : q ≤ k) :
    BPPNPAbove 1 (1 / ((k : ℝ) + 1)) ⊆ BPPNPBelow q ((q : ℝ) / (k : ℝ)) :=
  theorem1_i_relativized ∅ k q hk hq hq1 hqk

/-! ### Theorem 1(ii): Even `k` (Both Even `q` and Odd `q`) -/

private theorem theorem1_ii_even_q_relativized (A : Set (List Bool)) (k q : ℕ)
    (hk : Even k) (hq : Even q) (hq1 : 1 ≤ q) (hqk : q ≤ k) :
    BPPNPAboveWithOracle A 1 (1 / ((k : ℝ) + 1)) ⊆
      BPPNPBelowWithOracle A q ((q : ℝ) / (k : ℝ)) := by
  intro L hL
  rw [mem_BPPNPBelowWithOracle_iff]
  intro d
  have hkpos : 0 < k := by omega
  let isA_at : WinInput → Fin q → Bool := fun w s =>
    let i := sampleMod k hkpos w.2.2.2.2
    decide (cyclicWinIdx k q (i.val + 1) s.val % 2 = 1)
  let thresh_at : WinInput → Fin q → ℕ := fun w s =>
    let M₀ := w.1
    let nA := w.2.1.length
    let nB := w.2.2.1.length
    let i := sampleMod k hkpos w.2.2.2.2
    let idx := cyclicWinIdx k q (i.val + 1) s.val
    let nSide := if decide (idx % 2 = 1) then nA else nB
    ceilHalfSub (nSide + 2 * M₀ * idx) nB
  let buildWin : WinInput → QueryPlan q Bool := fun w =>
    mkThresholdPlan hq1 w.2.1 w.2.2.1 w.2.2.2.1 (isA_at w) (thresh_at w)
  have hbuildWin : ComputableInPolyTime buildWin encWinInput (encQueryPlan q encBool) := by
    have hmod : ComputableInPolyTime (fun w : WinInput => sampleMod k hkpos w.2.2.2.2)
        encWinInput (encFinite (Fin k)) := (computableInPolyTime_sampleMod k hkpos).comp winInput_u
    have h2M₀ := ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) winInput_M₀
    refine computableInPolyTime_mkThresholdPlan hq1 (fun s => ?_) (fun s => ?_)
    · exact (ComputableInPolyTime.of_finite fun i : Fin k =>
        decide (cyclicWinIdx k q (i.val + 1) s.val % 2 = 1)).comp hmod
    · have hidx := (ComputableInPolyTime.of_finite (encOut := encUnary) fun i : Fin k =>
        cyclicWinIdx k q (i.val + 1) s.val).comp hmod
      have hcond := (ComputableInPolyTime.of_finite (encOut := encBool) fun i : Fin k =>
        decide (cyclicWinIdx k q (i.val + 1) s.val % 2 = 1)).comp hmod
      exact computableInPolyTime_ceilHalfSub
        (ComputableInPolyTime.unary_add' (ComputableInPolyTime.ite' hcond winInput_nA winInput_nB)
          (ComputableInPolyTime.unary_mul' h2M₀ hidx))
        winInput_nB
  refine twoSided_sample_amplify hq1 hqk hL d buildWin hbuildWin ?_
  intro L'' _ M₀ t zsA zsB swapped ans hM₀ hsum hle m Δ cA cB a' b' ans' hgap
  obtain ⟨hm_pos, hΔ_pos, h2mΔ, hαβ_sum, _, ha_hi, hb_lo, _⟩ :=
    empirical_ab_bounds hM₀ zsA zsB L'' hsum
  change (0 : ℝ) < m at hm_pos
  let α : ℝ := (zsA.length : ℝ) / (2 * m)
  let β : ℝ := (zsB.length : ℝ) / (2 * m)
  have hcnt := even_k_even_q_window_count k q hk hq hq1 hqk hΔ_pos hαβ_sum ha_hi hb_lo ans' hgap
  let good : Fin k → Prop := fun i =>
    let t₀ := decide (cyclicWinIdx k q (i.val + 1) 0 % 2 = 1)
    let evalAns : Fin q → Bool := fun s =>
      let idx := cyclicWinIdx k q (i.val + 1) s.val
      let ζ : ℝ := -β + (idx : ℝ) * Δ
      if idx % 2 = 1 then decide (a' ≥ ζ) else decide (b' ≥ ζ)
    altEval t₀ evalAns = ans'
  have hmod_ge := card_filter_sampleMod_good_ge k hkpos t good
  have heval_eq : ∀ u : BitString t,
      (evalQueryPlan (thresholdNPBits L'') (buildWin (M₀, zsA, zsB, swapped, List.ofFn u)) = ans) ↔
        good (sampleMod k hkpos (List.ofFn u)) := by
    intro u
    rw [evalQueryPlan_mkThresholdPlan hq1 L'' zsA zsB swapped]
    have hswap_iff : ∀ res : Bool, ((if swapped then !res else res) = ans) ↔ res = ans' := by
      intro res; cases swapped <;> cases ans <;> cases res <;> simp [ans']
    rw [hswap_iff]
    dsimp only [good, isA_at, thresh_at]
    refine iff_of_eq (congrArg (· = ans') (congrArg (altEval _) (funext fun s => ?_)))
    let idx := cyclicWinIdx k q ((sampleMod k hkpos (List.ofFn u)).val + 1) s.val
    have hmul : (-β + (idx : ℝ) * Δ) * (2 * m) =
        ((2 * M₀ * idx : ℕ) : ℝ) - (zsB.length : ℝ) := by
      dsimp only [β]; push_cast
      have h1 : -((zsB.length : ℝ) / (2 * m)) * (2 * m) = -(zsB.length : ℝ) := by field_simp
      have h2 : (idx : ℝ) * Δ * (2 * m) = 2 * (M₀ : ℝ) * (idx : ℝ) := by
        calc (idx : ℝ) * Δ * (2 * m) = (idx : ℝ) * (2 * m * Δ) := by ring
          _ = (idx : ℝ) * (2 * (M₀ : ℝ)) := by rw [h2mΔ]; push_cast; rfl
          _ = 2 * (M₀ : ℝ) * (idx : ℝ) := by ring
      linarith
    change (if decide (idx % 2 = 1) then
        decide (ceilHalfSub ((if decide (idx % 2 = 1) then zsA.length else zsB.length) +
          2 * M₀ * idx) zsB.length ≤ cA)
      else decide (ceilHalfSub ((if decide (idx % 2 = 1) then zsA.length else zsB.length) +
          2 * M₀ * idx) zsB.length ≤ cB)) =
      (if idx % 2 = 1 then decide (a' ≥ -β + (idx : ℝ) * Δ)
       else decide (b' ≥ -β + (idx : ℝ) * Δ))
    by_cases hpar : idx % 2 = 1
    · simp only [hpar, decide_true, ↓reduceIte]
      exact ceilHalfSub_side_eq zsA.length cA (2 * M₀ * idx) zsB.length hm_pos hmul
    · simp only [hpar, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact ceilHalfSub_side_eq zsB.length cB (2 * M₀ * idx) zsB.length hm_pos hmul
  have hcard_eq : (Finset.univ.filter fun u : BitString t =>
      evalQueryPlan (thresholdNPBits L'')
        (buildWin (M₀, zsA, zsB, swapped, List.ofFn u)) = ans).card =
      (Finset.univ.filter fun u : BitString t => good (sampleMod k hkpos (List.ofFn u))).card := by
    congr 1; ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, heval_eq u]
  rw [hcard_eq]
  have hcntR : ((1 : ℝ) / 2 + (q : ℝ) / (2 * (k : ℝ))) ≤
      ((Finset.univ.filter good).card : ℝ) / (k : ℝ) := by
    have hk_ev : k % 2 = 0 := Nat.even_iff.mp hk
    have hq_ev : q % 2 = 0 := Nat.even_iff.mp hq
    have h2divR : 2 * (((k + q) / 2 : ℕ) : ℝ) = (k : ℝ) + (q : ℝ) := by
      exact_mod_cast (by omega : 2 * ((k + q) / 2) = k + q)
    have hcnt' : (((k + q) / 2 : ℕ) : ℝ) ≤ ((Finset.univ.filter good).card : ℝ) :=
      Nat.cast_le.mpr hcnt
    rw [le_div_iff₀ (Nat.cast_pos.mpr hkpos)]
    have hlhs : ((1 : ℝ) / 2 + (q : ℝ) / (2 * (k : ℝ))) * (k : ℝ) = ((k : ℝ) + (q : ℝ)) / 2 := by
      field_simp
    linarith
  have hmul := mul_le_mul_of_nonneg_right hcntR (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ t)
  have hk_le : (k : ℝ) ≤ (2 * k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
  linarith

private theorem theorem1_ii_odd_q_relativized (A : Set (List Bool)) (k q : ℕ)
    (hk : Even k) (hq : Odd q) (hq1 : 1 ≤ q) (hqk : q ≤ k) :
    BPPNPAboveWithOracle A 1 (1 / ((k : ℝ) + 1)) ⊆
      BPPNPBelowWithOracle A q ((q : ℝ) / (k : ℝ)) := by
  intro L hL
  rw [mem_BPPNPBelowWithOracle_iff]
  intro d
  have hk_ev : k % 2 = 0 := Nat.even_iff.mp hk
  have hq_odd : q % 2 = 1 := Nat.odd_iff.mp hq
  have hq_lt : q < k := by omega
  have hkm1_pos : 0 < k - 1 := by omega
  have h2k_pos : 0 < 2 * k := by omega
  have hkpos : 0 < k := by omega
  let toCross : Fin (2 * k) → Bool × Fin k := fun j =>
    (decide (k ≤ j.val), ⟨j.val % k, Nat.mod_lt _ hkpos⟩)
  let useCase1 : WinInput → Bool := fun w => decide (w.2.2.1.length + 2 * w.1 ≤ w.2.1.length)
  let isA_at : WinInput → Fin q → Bool := fun w s =>
    if useCase1 w then
      let i := sampleMod (k - 1) hkm1_pos w.2.2.2.2
      decide (cyclicWinIdx (k - 1) q (i.val + 1) s.val % 2 = 1)
    else
      let wc := toCross (sampleMod (2 * k) h2k_pos w.2.2.2.2)
      crossWinIsA (crossWinEntry k q wc.1 (wc.2.val + 1) s.val)
  let thresh_at : WinInput → Fin q → ℕ := fun w s =>
    let M₀ := w.1
    let nA := w.2.1.length
    let nB := w.2.2.1.length
    if useCase1 w then
      let i := sampleMod (k - 1) hkm1_pos w.2.2.2.2
      let idx := cyclicWinIdx (k - 1) q (i.val + 1) s.val
      let nSide := if decide (idx % 2 = 1) then nA else nB
      ceilHalfSub (nSide + 2 * M₀ * idx) (2 * M₀ * (k / 2))
    else
      let wc := toCross (sampleMod (2 * k) h2k_pos w.2.2.2.2)
      let e := crossWinEntry k q wc.1 (wc.2.val + 1) s.val
      let nSide := if crossWinIsA e then nA else nB
      let nBase := if e.1 then nA else nB
      ceilHalfSub (nSide + 2 * M₀ * e.2) nBase
  let buildWin : WinInput → QueryPlan q Bool := fun w =>
    mkThresholdPlan hq1 w.2.1 w.2.2.1 w.2.2.2.1 (isA_at w) (thresh_at w)
  have hbuildWin : ComputableInPolyTime buildWin encWinInput (encQueryPlan q encBool) := by
    have h2M₀ := ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) winInput_M₀
    have huse1 : ComputableInPolyTime useCase1 encWinInput encBool :=
      ComputableInPolyTime.unary_le' (ComputableInPolyTime.unary_add' winInput_nB h2M₀) winInput_nA
    have hmod1 := (computableInPolyTime_sampleMod (k - 1) hkm1_pos).comp winInput_u
    have hmod2 := (computableInPolyTime_sampleMod (2 * k) h2k_pos).comp winInput_u
    refine computableInPolyTime_mkThresholdPlan hq1 (fun s => ?_) (fun s => ?_)
    · have hbr1 := (ComputableInPolyTime.of_finite (encOut := encBool) fun i : Fin (k - 1) =>
        decide (cyclicWinIdx (k - 1) q (i.val + 1) s.val % 2 = 1)).comp hmod1
      have hbr2 := (ComputableInPolyTime.of_finite (encOut := encBool) fun j : Fin (2 * k) =>
        let wc := toCross j
        crossWinIsA (crossWinEntry k q wc.1 (wc.2.val + 1) s.val)).comp hmod2
      exact ComputableInPolyTime.ite' huse1 hbr1 hbr2
    · have hidx1 := (ComputableInPolyTime.of_finite (encOut := encUnary) fun i : Fin (k - 1) =>
        cyclicWinIdx (k - 1) q (i.val + 1) s.val).comp hmod1
      have hcond1 := (ComputableInPolyTime.of_finite (encOut := encBool) fun i : Fin (k - 1) =>
        decide (cyclicWinIdx (k - 1) q (i.val + 1) s.val % 2 = 1)).comp hmod1
      have hthr1 := computableInPolyTime_ceilHalfSub
        (ComputableInPolyTime.unary_add' (ComputableInPolyTime.ite' hcond1 winInput_nA winInput_nB)
          (ComputableInPolyTime.unary_mul' h2M₀ hidx1))
        (ComputableInPolyTime.unary_mul' h2M₀ (ComputableInPolyTime.const (k / 2)))
      have he2 := (ComputableInPolyTime.of_finite (encOut := encUnary) fun j : Fin (2 * k) =>
        let wc := toCross j
        (crossWinEntry k q wc.1 (wc.2.val + 1) s.val).2).comp hmod2
      have hisA2 := (ComputableInPolyTime.of_finite (encOut := encBool) fun j : Fin (2 * k) =>
        let wc := toCross j
        crossWinIsA (crossWinEntry k q wc.1 (wc.2.val + 1) s.val)).comp hmod2
      have he1 := (ComputableInPolyTime.of_finite (encOut := encBool) fun j : Fin (2 * k) =>
        let wc := toCross j
        (crossWinEntry k q wc.1 (wc.2.val + 1) s.val).1).comp hmod2
      have hthr2 := computableInPolyTime_ceilHalfSub
        (ComputableInPolyTime.unary_add' (ComputableInPolyTime.ite' hisA2 winInput_nA winInput_nB)
          (ComputableInPolyTime.unary_mul' h2M₀ he2))
        (ComputableInPolyTime.ite' he1 winInput_nA winInput_nB)
      exact ComputableInPolyTime.ite' huse1 hthr1 hthr2
  refine twoSided_sample_amplify hq1 hqk hL d buildWin hbuildWin ?_
  intro L'' _ M₀ t zsA zsB swapped ans hM₀ hsum hle m Δ cA cB a' b' ans' hgap
  obtain ⟨hm_pos, hΔ_pos, h2mΔ, hαβ_sum, ha_lo, ha_hi, hb_lo, hb_hi⟩ :=
    empirical_ab_bounds hM₀ zsA zsB L'' hsum
  change (0 : ℝ) < m at hm_pos
  let α : ℝ := (zsA.length : ℝ) / (2 * m)
  let β : ℝ := (zsB.length : ℝ) / (2 * m)
  by_cases hcase1 : zsB.length + 2 * M₀ ≤ zsA.length
  · -- Case 1: `α - β ≥ Δ`, reduce to `odd_k_odd_q_window_count (k - 1) q`
    have hkm1_odd : Odd (k - 1) := Nat.odd_iff.mpr (by omega)
    have hβ_le : β ≤ (((k - 1 + 1) / 2 : ℕ) : ℝ) * Δ := by
      have hdiv : 2 * ((k - 1 + 1) / 2) = k := by omega
      have hdivR : 2 * (((k - 1 + 1) / 2 : ℕ) : ℝ) = (k : ℝ) := by exact_mod_cast hdiv
      have hnB_le : zsB.length ≤ k * M₀ := by nlinarith
      have hnBR : (zsB.length : ℝ) ≤ (k : ℝ) * (M₀ : ℝ) := by exact_mod_cast hnB_le
      dsimp only [β, Δ]
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * m)]
      have hmul : (((k - 1 + 1) / 2 : ℕ) : ℝ) * (1 / (2 * ((k : ℝ) + 1))) * (2 * m) =
          (k : ℝ) * (M₀ : ℝ) := by
        calc (((k - 1 + 1) / 2 : ℕ) : ℝ) * (1 / (2 * ((k : ℝ) + 1))) * (2 * m)
            = (((k - 1 + 1) / 2 : ℕ) : ℝ) * (2 * m * Δ) := by dsimp only [Δ]; ring
          _ = (((k - 1 + 1) / 2 : ℕ) : ℝ) * (2 * (M₀ : ℝ)) := by rw [h2mΔ]; push_cast; rfl
          _ = (k : ℝ) * (M₀ : ℝ) := by nlinarith [hdivR]
      linarith
    have hcnt := odd_k_odd_q_window_count (k - 1) q hkm1_odd hq hq1 (by omega) hΔ_pos
      hb_lo hb_hi hβ_le ans' hgap
    let good : Fin (k - 1) → Prop := fun i =>
      let t₀ := decide (cyclicWinIdx (k - 1) q (i.val + 1) 0 % 2 = 1)
      let evalAns : Fin q → Bool := fun s =>
        let idx := cyclicWinIdx (k - 1) q (i.val + 1) s.val
        let γ : ℝ := ((idx : ℝ) - (((k - 1 + 1) / 2 : ℕ) : ℝ)) * Δ
        if idx % 2 = 1 then decide (a' ≥ γ) else decide (b' ≥ γ)
      altEval t₀ evalAns = ans'
    have hmod_ge := card_filter_sampleMod_good_ge (k - 1) hkm1_pos t good
    have heval_eq : ∀ u : BitString t,
        (evalQueryPlan (thresholdNPBits L'')
          (buildWin (M₀, zsA, zsB, swapped, List.ofFn u)) = ans) ↔
          good (sampleMod (k - 1) hkm1_pos (List.ofFn u)) := by
      intro u
      rw [evalQueryPlan_mkThresholdPlan hq1 L'' zsA zsB swapped]
      have hswap_iff : ∀ res : Bool, ((if swapped then !res else res) = ans) ↔ res = ans' := by
        intro res; cases swapped <;> cases ans <;> cases res <;> simp [ans']
      rw [hswap_iff]
      dsimp only [good, isA_at, thresh_at, useCase1]
      simp only [hcase1, decide_true, ↓reduceIte]
      have hk1eq : (k - 1 + 1) / 2 = k / 2 := by omega
      refine iff_of_eq (congrArg (· = ans') (congrArg (altEval _) (funext fun s => ?_)))
      let idx := cyclicWinIdx (k - 1) q ((sampleMod (k - 1) hkm1_pos (List.ofFn u)).val + 1) s.val
      have hmul : ((idx : ℝ) - (((k - 1 + 1) / 2 : ℕ) : ℝ)) * Δ * (2 * m) =
          ((2 * M₀ * idx : ℕ) : ℝ) - ((2 * M₀ * (k / 2) : ℕ) : ℝ) := by
        rw [hk1eq]; push_cast
        calc ((idx : ℝ) - ((k / 2 : ℕ) : ℝ)) * Δ * (2 * m)
            = ((idx : ℝ) - ((k / 2 : ℕ) : ℝ)) * (2 * m * Δ) := by ring
          _ = ((idx : ℝ) - ((k / 2 : ℕ) : ℝ)) * (2 * (M₀ : ℝ)) := by rw [h2mΔ]; push_cast; rfl
          _ = 2 * (M₀ : ℝ) * (idx : ℝ) - 2 * (M₀ : ℝ) * ((k / 2 : ℕ) : ℝ) := by ring
      change (if decide (idx % 2 = 1) then
          decide (ceilHalfSub ((if decide (idx % 2 = 1) then zsA.length else zsB.length) +
            2 * M₀ * idx) (2 * M₀ * (k / 2)) ≤ cA)
        else decide (ceilHalfSub ((if decide (idx % 2 = 1) then zsA.length else zsB.length) +
            2 * M₀ * idx) (2 * M₀ * (k / 2)) ≤ cB)) =
        (if idx % 2 = 1 then decide (a' ≥ ((idx : ℝ) - (((k - 1 + 1) / 2 : ℕ) : ℝ)) * Δ)
         else decide (b' ≥ ((idx : ℝ) - (((k - 1 + 1) / 2 : ℕ) : ℝ)) * Δ))
      by_cases hpar : idx % 2 = 1
      · simp only [hpar, decide_true, ↓reduceIte]
        exact ceilHalfSub_side_eq zsA.length cA (2 * M₀ * idx) (2 * M₀ * (k / 2)) hm_pos hmul
      · simp only [hpar, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact ceilHalfSub_side_eq zsB.length cB (2 * M₀ * idx) (2 * M₀ * (k / 2)) hm_pos hmul
    have hcard_eq : (Finset.univ.filter fun u : BitString t =>
        evalQueryPlan (thresholdNPBits L'')
          (buildWin (M₀, zsA, zsB, swapped, List.ofFn u)) = ans).card =
        (Finset.univ.filter fun u : BitString t =>
          good (sampleMod (k - 1) hkm1_pos (List.ofFn u))).card := by
      congr 1; ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, heval_eq u]
    rw [hcard_eq]
    have hcntR : ((1 : ℝ) / 2 + (q : ℝ) / (2 * (k : ℝ))) ≤
        ((Finset.univ.filter good).card : ℝ) / ((k - 1 : ℕ) : ℝ) := by
      have h2div : 2 * ((k - 1 + q) / 2) = k - 1 + q := by omega
      have h2divR : 2 * (((k - 1 + q) / 2 : ℕ) : ℝ) = ((k - 1 : ℕ) : ℝ) + (q : ℝ) := by
        exact_mod_cast h2div
      have hcnt' : (((k - 1 + q) / 2 : ℕ) : ℝ) ≤ ((Finset.univ.filter good).card : ℝ) :=
        Nat.cast_le.mpr hcnt
      have hkm1R : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hkm1_pos
      have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hkpos
      have hle_k : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Nat.sub_le k 1)
      rw [le_div_iff₀ hkm1R]
      have hstep : (q : ℝ) / (2 * (k : ℝ)) * ((k - 1 : ℕ) : ℝ) ≤ (q : ℝ) / 2 := by
        rw [show (q : ℝ) / (2 * (k : ℝ)) * ((k - 1 : ℕ) : ℝ) =
            (q : ℝ) / 2 * (((k - 1 : ℕ) : ℝ) / (k : ℝ)) by ring]
        have hfrac : ((k - 1 : ℕ) : ℝ) / (k : ℝ) ≤ 1 := (div_le_one hkR).mpr hle_k
        have hqnn : (0 : ℝ) ≤ (q : ℝ) / 2 := by positivity
        nlinarith
      linarith
    have hmul := mul_le_mul_of_nonneg_right hcntR (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ t)
    have hkm1_le : ((k - 1 : ℕ) : ℝ) ≤ (2 * k : ℝ) := by
      have : k - 1 ≤ 2 * k := by omega
      exact_mod_cast this
    linarith
  · -- Case 2: `0 ≤ α - β < Δ`, use `even_k_odd_q_close_window_count`
    have hαβ_le : β ≤ α := by
      dsimp only [α, β]; exact div_le_div_of_nonneg_right (by exact_mod_cast hle) (by positivity)
    have hclose : α - β < Δ := by
      have hlt_nat : zsA.length < zsB.length + 2 * M₀ := Nat.lt_of_not_ge hcase1
      have hltR : (zsA.length : ℝ) - (zsB.length : ℝ) < (2 * M₀ : ℕ) := by
        have : (zsA.length : ℝ) < (zsB.length : ℝ) + ((2 * M₀ : ℕ) : ℝ) := by exact_mod_cast hlt_nat
        linarith
      dsimp only [α, β]
      rw [← sub_div, div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * m), mul_comm Δ, h2mΔ]
      exact hltR
    have hcnt := even_k_odd_q_close_window_count k q hk hq hq1 hq_lt hΔ_pos hαβ_sum hαβ_le hclose
      ha_lo ha_hi hb_lo hb_hi ans' hgap
    let goodCross : Bool × Fin k → Prop := fun w =>
      let t₀ := crossWinIsA (crossWinEntry k q w.1 (w.2.val + 1) 0)
      let evalAns : Fin q → Bool := fun s =>
        let e := crossWinEntry k q w.1 (w.2.val + 1) s.val
        let mark : ℝ := (if e.1 then -α else -β) + (e.2 : ℝ) * Δ
        if crossWinIsA e then decide (a' ≥ mark) else decide (b' ≥ mark)
      altEval t₀ evalAns = ans'
    let good : Fin (2 * k) → Prop := fun j => goodCross (toCross j)
    have htoCross_bij : Function.Bijective toCross := by
      refine ⟨fun j₁ j₂ h => ?_, fun ⟨b, i⟩ => ?_⟩
      · have h1 := congrArg Prod.fst h
        have h2 := congrArg (fun p => p.2.val) h
        dsimp only [toCross] at h1 h2
        by_cases hj1 : k ≤ j₁.val <;> by_cases hj2 : k ≤ j₂.val
        · have hm1 : j₁.val % k = j₁.val - k := by
            calc j₁.val % k = (k + (j₁.val - k)) % k := by congr 1; omega
              _ = (j₁.val - k) % k := Nat.add_mod_left k (j₁.val - k)
              _ = j₁.val - k := Nat.mod_eq_of_lt (by omega)
          have hm2 : j₂.val % k = j₂.val - k := by
            calc j₂.val % k = (k + (j₂.val - k)) % k := by congr 1; omega
              _ = (j₂.val - k) % k := Nat.add_mod_left k (j₂.val - k)
              _ = j₂.val - k := Nat.mod_eq_of_lt (by omega)
          ext; omega
        · simp [hj1, hj2] at h1
        · simp [hj1, hj2] at h1
        · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h2
          ext; exact h2
      · cases b
        · refine ⟨⟨i.val, by omega⟩, Prod.ext ?_ (Fin.ext ?_)⟩
          · dsimp only [toCross]; exact decide_eq_false (by omega)
          · dsimp only [toCross]; exact Nat.mod_eq_of_lt i.isLt
        · refine ⟨⟨k + i.val, by omega⟩, Prod.ext ?_ (Fin.ext ?_)⟩
          · dsimp only [toCross]; exact decide_eq_true (by omega)
          · dsimp only [toCross]; rw [Nat.add_mod_left, Nat.mod_eq_of_lt i.isLt]
    have hgood_card_eq : (Finset.univ.filter good).card = (Finset.univ.filter goodCross).card := by
      let e := Equiv.ofBijective toCross htoCross_bij
      refine Finset.card_bij (fun j _ => e j) (fun j hj => ?_) (fun _ _ _ _ h => e.injective h)
        (fun w hw => ⟨e.symm w, ?_, e.apply_symm_apply w⟩)
      · simpa only [Finset.mem_filter, Finset.mem_univ, true_and, good, e,
          Equiv.ofBijective_apply] using hj
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, good] at hw ⊢
        have happ : toCross (e.symm w) = w := e.apply_symm_apply w
        rwa [happ]
    have hmod_ge := card_filter_sampleMod_good_ge (2 * k) h2k_pos t good
    have heval_eq : ∀ u : BitString t,
        (evalQueryPlan (thresholdNPBits L'')
          (buildWin (M₀, zsA, zsB, swapped, List.ofFn u)) = ans) ↔
          good (sampleMod (2 * k) h2k_pos (List.ofFn u)) := by
      intro u
      rw [evalQueryPlan_mkThresholdPlan hq1 L'' zsA zsB swapped]
      have hswap_iff : ∀ res : Bool, ((if swapped then !res else res) = ans) ↔ res = ans' := by
        intro res; cases swapped <;> cases ans <;> cases res <;> simp [ans']
      rw [hswap_iff]
      dsimp only [good, goodCross, isA_at, thresh_at, useCase1]
      simp only [hcase1, decide_false, Bool.false_eq_true, ↓reduceIte]
      refine iff_of_eq (congrArg (· = ans') (congrArg (altEval _) (funext fun s => ?_)))
      let wc := toCross (sampleMod (2 * k) h2k_pos (List.ofFn u))
      let e := crossWinEntry k q wc.1 (wc.2.val + 1) s.val
      have hmul : ((if e.1 then -α else -β) + (e.2 : ℝ) * Δ) * (2 * m) =
          ((2 * M₀ * e.2 : ℕ) : ℝ) - ((if e.1 then zsA.length else zsB.length : ℕ) : ℝ) := by
        push_cast
        have h2 : (e.2 : ℝ) * Δ * (2 * m) = 2 * (M₀ : ℝ) * (e.2 : ℝ) := by
          calc (e.2 : ℝ) * Δ * (2 * m) = (e.2 : ℝ) * (2 * m * Δ) := by ring
            _ = (e.2 : ℝ) * (2 * (M₀ : ℝ)) := by rw [h2mΔ]; push_cast; rfl
            _ = 2 * (M₀ : ℝ) * (e.2 : ℝ) := by ring
        cases e.1
        · simp only [Bool.false_eq_true, ↓reduceIte]
          dsimp only [β]
          have h1 : -((zsB.length : ℝ) / (2 * m)) * (2 * m) = -(zsB.length : ℝ) := by field_simp
          linarith
        · simp only [↓reduceIte]
          dsimp only [α]
          have h1 : -((zsA.length : ℝ) / (2 * m)) * (2 * m) = -(zsA.length : ℝ) := by field_simp
          linarith
      change (if crossWinIsA e then
          decide (ceilHalfSub ((if crossWinIsA e then zsA.length else zsB.length) + 2 * M₀ * e.2)
            (if e.1 then zsA.length else zsB.length) ≤ cA)
        else decide (ceilHalfSub ((if crossWinIsA e then zsA.length else zsB.length) + 2 * M₀ * e.2)
            (if e.1 then zsA.length else zsB.length) ≤ cB)) =
        (if crossWinIsA e then decide (a' ≥ (if e.1 then -α else -β) + (e.2 : ℝ) * Δ)
         else decide (b' ≥ (if e.1 then -α else -β) + (e.2 : ℝ) * Δ))
      have hbool : ∀ b : Bool, b = false ∨ b = true := by decide
      rcases hbool (crossWinIsA e) with hisA | hisA
      · simp only [hisA, Bool.false_eq_true, ↓reduceIte]
        exact ceilHalfSub_side_eq zsB.length cB (2 * M₀ * e.2)
          (if e.1 then zsA.length else zsB.length) hm_pos hmul
      · simp only [hisA, ↓reduceIte]
        exact ceilHalfSub_side_eq zsA.length cA (2 * M₀ * e.2)
          (if e.1 then zsA.length else zsB.length) hm_pos hmul
    have hcard_eq : (Finset.univ.filter fun u : BitString t =>
        evalQueryPlan (thresholdNPBits L'')
          (buildWin (M₀, zsA, zsB, swapped, List.ofFn u)) = ans).card =
        (Finset.univ.filter fun u : BitString t =>
          good (sampleMod (2 * k) h2k_pos (List.ofFn u))).card := by
      congr 1; ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, heval_eq u]
    rw [hcard_eq]
    have hcntR : ((1 : ℝ) / 2 + (q : ℝ) / (2 * (k : ℝ))) ≤
        ((Finset.univ.filter good).card : ℝ) / ((2 * k : ℕ) : ℝ) := by
      rw [hgood_card_eq]
      have hcnt' : ((k + q : ℕ) : ℝ) ≤ ((Finset.univ.filter goodCross).card : ℝ) :=
        Nat.cast_le.mpr hcnt
      have h2kR : (0 : ℝ) < ((2 * k : ℕ) : ℝ) := Nat.cast_pos.mpr h2k_pos
      rw [le_div_iff₀ h2kR]
      push_cast at hcnt' ⊢
      have hlhs : ((1 : ℝ) / 2 + (q : ℝ) / (2 * (k : ℝ))) * (2 * (k : ℝ)) = (k : ℝ) + (q : ℝ) := by
        field_simp
      linarith
    have hmul := mul_le_mul_of_nonneg_right hcntR (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ t)
    push_cast at hmod_ge hmul
    linarith

/-- **Theorem 1(ii)** (relativized, Section 3.1.2 & 3.1.3): for even `k` and any `1 ≤ q ≤ k` and
any oracle `A`, `BPP_{> 1/(k+1)}^{NP[1], A} ⊆ BPP_{q/k >}^{NP||[q], A}`. -/
theorem theorem1_ii_relativized (A : Set (List Bool)) (k q : ℕ)
    (hk : Even k) (hq1 : 1 ≤ q) (hqk : q ≤ k) :
    BPPNPAboveWithOracle A 1 (1 / ((k : ℝ) + 1)) ⊆
      BPPNPBelowWithOracle A q ((q : ℝ) / (k : ℝ)) := by
  rcases Nat.even_or_odd q with hq | hq
  · exact theorem1_ii_even_q_relativized A k q hk hq hq1 hqk
  · exact theorem1_ii_odd_q_relativized A k q hk hq hq1 hqk

/-- **Theorem 1(ii)** (unrelativized): for even `k` and any `1 ≤ q ≤ k`,
`BPP_{> 1/(k+1)}^{NP[1]} ⊆ BPP_{q/k >}^{NP||[q]}`. -/
theorem theorem1_ii (k q : ℕ) (hk : Even k) (hq1 : 1 ≤ q) (hqk : q ≤ k) :
    BPPNPAbove 1 (1 / ((k : ℝ) + 1)) ⊆ BPPNPBelow q ((q : ℝ) / (k : ℝ)) :=
  theorem1_ii_relativized ∅ k q hk hq1 hqk

end Papers.lipics_icalp_2019_96
