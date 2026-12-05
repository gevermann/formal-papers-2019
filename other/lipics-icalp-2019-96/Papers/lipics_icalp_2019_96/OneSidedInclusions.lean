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
public import Papers.lipics_icalp_2019_96.Sampling

import CslibFrontier.Computability.Complexity.Classes.Oracle.Closure
import CslibFrontier.Computability.Complexity.Classes.Oracle.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Pi
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Foundations.Data.BitString.List
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One-Sided Error Amplification Inclusions (Theorem 3)

Formalizes the relativizing inclusions of Theorem 3 (Section 5 and full version [6]) of Thomas
Watson, *Amplification with One NP Oracle Query* (LIPIcs ICALP 2019,
DOI `10.4230/LIPIcs.ICALP.2019.96`):

- `RP_{>1/2}^{NP[1], A} ⊆ RP_{1>}^{NP[1], A}` (`theorem3_rp_gt_half_relativized`,
  `theorem3_rp_gt_half`)
- `RP_{>0}^{NP[1], A} ⊆ RP_{1>}^{NP||[2], A}` (`theorem3_rp_gt_zero_two_queries_relativized`,
  `theorem3_rp_gt_zero_two_queries`)
- Witness-guessing boost (`theorem3_rp_gt_zero_half_boost_relativized`): for every
  `L ∈ RP_{>0}^{NP[1], A}`, there exists `e : ℕ` with `L ∈ RP_{1/2 + 2^{-n^e}}^{NP[1], A}`,
  yielding both `RP_{>0}^{NP[1], A} ⊆ RP_{1/2}^{NP[1], A}` (`theorem3_rp_gt_zero_half_relativized`,
  `theorem3_rp_gt_zero_half`) and the `q = 3` boost of Theorem 2(i).

## Main results

* `Papers.«lipics-icalp-2019-96».theorem3_rp_gt_half_relativized`, `theorem3_rp_gt_half`
* `Papers.«lipics-icalp-2019-96».theorem3_rp_gt_zero_two_queries_relativized`,
  `theorem3_rp_gt_zero_two_queries`
* `Papers.«lipics-icalp-2019-96».theorem3_rp_gt_zero_half_boost_relativized`
* `Papers.«lipics-icalp-2019-96».theorem3_rp_gt_zero_half_relativized`, `theorem3_rp_gt_zero_half`
-/

public section

namespace Papers.lipics_icalp_2019_96

open Cslib Cslib.Complexity Turing.MultiTapeTM

/-! ### Reusable Oracle-Composition and Polynomial Helpers -/

/-- Sequential composition of two `ComputableInPolyTimeWithOracle A` functions, threading the
original input to the second stage. -/
theorem ComputableInPolyTimeWithOracle.bind_with {α β γ : Type} {A : Set (List Bool)}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {encC : γ ↪ List Bool}
    {f : α → β} {g : α → β → γ}
    (hf : ComputableInPolyTimeWithOracle A f encA encB)
    (hg : ComputableInPolyTimeWithOracle A (fun p : α × β => g p.1 p.2) (encPair encA encB) encC) :
    ComputableInPolyTimeWithOracle A (fun a => g a (f a)) encA encC := by
  obtain ⟨first, hfirst, hfirst_eq⟩ := hf
  obtain ⟨second, hsecond, hsecond_eq⟩ := hg
  refine ⟨fun a => first a >>= fun b => second (a, b), ?_, fun a => ?_⟩
  · simpa only [OracleComp.interpret_bind] using hfirst.bind_with hsecond
  · simp only [OracleComp.interpret_bind, hfirst_eq, hsecond_eq]
    rfl

/-- Every `Polynomial ℕ` is bounded by `n ^ e` for some exponent `e` on all `n ≥ 2`. -/
theorem exists_pow_ge_poly (P : Polynomial ℕ) :
    ∃ e : ℕ, ∀ n : ℕ, 2 ≤ n → P.eval n ≤ n ^ e := by
  have hle : ∀ n : ℕ, 1 ≤ n → P.eval n ≤ P.eval 1 * n ^ P.natDegree := by
    intro n hn
    rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
    simp only [one_pow, mul_one, Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    have hi_le : i ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn hi_le)
  let C : ℕ := P.eval 1 + 1
  refine ⟨C + P.natDegree, fun n hn => ?_⟩
  have h1 := hle n (by omega)
  have hC : P.eval 1 ≤ 2 ^ C := by
    have hlt : C < 2 ^ C := Nat.lt_two_pow_self
    omega
  have h2n : 2 ^ C ≤ n ^ C := Nat.pow_le_pow_left hn C
  calc P.eval n ≤ P.eval 1 * n ^ P.natDegree := h1
    _ ≤ n ^ C * n ^ P.natDegree := Nat.mul_le_mul_right _ (hC.trans h2n)
    _ = n ^ (C + P.natDegree) := (pow_add n C P.natDegree).symm

/-- For a constant-eliminated 1-query Boolean plan, `evalQueryPlan (padNP L')` equals `z ∈ L''`
when `isId` holds and `z ∉ L''` otherwise. -/
private theorem evalQueryPlan_elimConstPlanBool_eq (L' : Set (List Bool))
    (plan : QueryPlan 1 Bool) [DecidablePred (· ∈ padNP L')] :
    let pl := elimConstPlanBool plan
    evalQueryPlan L' plan =
      if pl.2 (fun _ => true) then decide (pl.1 0 ∈ padNP L')
      else !(decide (pl.1 0 ∈ padNP L')) := by
  intro pl
  rw [← evalQueryPlan_elimConstPlanBool L' plan, evalQueryPlan_eq (padNP L')]
  have hfn : (fun j : Fin 1 => decide (pl.1 j ∈ padNP L')) = fun _ => decide (pl.1 0 ∈ padNP L') :=
    funext fun j => by rw [Subsingleton.elim j 0]
  rw [hfn]
  have hnc := elimConstPlanBool_nonconst plan
  change pl.2 (fun _ => false) = !(pl.2 (fun _ => true)) at hnc
  cases hid : pl.2 (fun _ => true) <;> cases hmem : decide (pl.1 0 ∈ padNP L')
  · rw [hid] at hnc; simpa using hnc
  · exact hid
  · rw [hid] at hnc; simpa using hnc
  · exact hid

/-- Dyadic bias test on a bit string `u`: `true` iff `u` starts with `true` and has at least one
`true` bit in its tail. On `BitString (E + 2)`, holds on exactly `2 ^ (E + 1) - 1` strings. -/
private def dyadicBiasTest (u : List Bool) : Bool :=
  if u.headD false then u.tail.foldl (· || ·) false else false

private theorem computableInPolyTime_dyadicBiasTest :
    ComputableInPolyTime dyadicBiasTest encBits encBool := by
  have hhead : ComputableInPolyTime (fun u : List Bool => u.headD false) encBits encBool := by
    fun_prop
  have htail : ComputableInPolyTime (fun u : List Bool => u.tail) encBits encBits := by
    fun_prop
  have hfold : ComputableInPolyTime (fun u : List Bool => u.tail.foldl (· || ·) false)
      encBits encBool :=
    ComputableInPolyTime.bitsFoldlWithInput (· || ·) htail (ComputableInPolyTime.const false)
  exact ComputableInPolyTime.ite' hhead hfold (ComputableInPolyTime.const false)

private theorem foldl_or_eq_true_iff (bs : List Bool) :
    bs.foldl (· || ·) false = true ↔ ∃ b ∈ bs, b = true := by
  have haux : ∀ (l : List Bool) (acc : Bool),
      l.foldl (· || ·) acc = true ↔ acc = true ∨ ∃ b ∈ l, b = true := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons x xs ih =>
      intro acc
      simp only [List.foldl_cons, ih, Bool.or_eq_true, List.mem_cons, exists_eq_or_imp]
      tauto
  simpa using haux bs false

private theorem dyadicBiasTest_ofFn_iff {E : ℕ} (u : BitString (E + 2)) :
    dyadicBiasTest (List.ofFn u) = true ↔
      u 0 = true ∧ ∃ j : Fin (E + 1), u j.succ = true := by
  have hof : List.ofFn u = u 0 :: List.ofFn (fun j : Fin (E + 1) => u j.succ) :=
    List.ofFn_succ (f := u)
  rw [dyadicBiasTest, hof, List.headD_cons, List.tail_cons]
  cases hu0 : u 0
  · simp
  · simp only [↓reduceIte, true_and, foldl_or_eq_true_iff]
    constructor
    · rintro ⟨b, hb, hb_eq⟩
      subst hb_eq
      exact List.mem_ofFn.mp hb
    · rintro ⟨j, hj⟩
      exact ⟨u j.succ, List.mem_ofFn.mpr ⟨j, rfl⟩, hj⟩

private theorem card_filter_dyadicBiasTest (E : ℕ) :
    (Finset.univ.filter fun u : BitString (E + 2) =>
      dyadicBiasTest (List.ofFn u) = true).card = 2 ^ (E + 1) - 1 := by
  let S := Finset.univ.filter fun u : BitString (E + 2) => u 0 = true
  let u₀ : BitString (E + 2) := fun i => decide (i.val = 0)
  have hu₀_mem : u₀ ∈ S := by simp [S, u₀]
  have hS_card : S.card = 2 ^ (E + 1) := by
    let e : {u : BitString (E + 2) // u 0 = true} ≃ BitString (E + 1) :=
      { toFun := fun u j => u.1 j.succ
        invFun := fun v => ⟨Fin.cons true v, by simp⟩
        left_inv := fun ⟨u, hu⟩ => Subtype.ext (funext fun i =>
          Fin.cases (by simpa using hu.symm) (fun _ => rfl) i)
        right_inv := fun v => funext fun _ => rfl }
    rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin]
  have hEq : (Finset.univ.filter fun u : BitString (E + 2) =>
      dyadicBiasTest (List.ofFn u) = true) = S.erase u₀ := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, S,
      dyadicBiasTest_ofFn_iff]
    constructor
    · rintro ⟨h0, j, hj⟩
      refine ⟨?_, h0⟩
      intro heq
      have := congrFun heq j.succ
      simp [u₀, hj] at this
    · rintro ⟨hne, h0⟩
      refine ⟨h0, ?_⟩
      by_contra hall
      push Not at hall
      apply hne
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [u₀, h0]
      · have hj := hall j
        cases hu : u j.succ
        · simp [u₀]
        · exact absurd hu hj
  rw [hEq, Finset.card_erase_of_mem hu₀_mem, hS_card]

private theorem card_filter_dyadicBiasTest_false (E : ℕ) :
    (Finset.univ.filter fun u : BitString (E + 2) =>
      dyadicBiasTest (List.ofFn u) = false).card = 2 ^ (E + 1) + 1 := by
  have htot := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (BitString (E + 2))))
    (fun u => dyadicBiasTest (List.ofFn u) = true)
  simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    Bool.not_eq_true, card_filter_dyadicBiasTest] at htot
  have h2 : 2 ^ (E + 2) = 2 * 2 ^ (E + 1) := by rw [pow_succ']
  have h1 : 1 ≤ 2 ^ (E + 1) := Nat.one_le_pow _ _ (by decide)
  omega

private theorem computableInPolyTime_extractIdQueries :
    ComputableInPolyTime
      (fun plans : List (QueryPlan 1 Bool) =>
        (plans.filter fun pl => pl.2 (fun _ => true)).map fun pl => pl.1 0)
      (encList (encQueryPlan 1 encBool)) (encList encBits) := by
  have hisId : ComputableInPolyTime (fun pl : QueryPlan 1 Bool => pl.2 (fun _ => true))
      (encQueryPlan 1 encBool) encBool :=
    (ComputableInPolyTime.pi_apply encBool (fun _ : Fin 1 => true)).comp
      (ComputableInPolyTime.snd _ _)
  have hq0 : ComputableInPolyTime (fun pl : QueryPlan 1 Bool => pl.1 0)
      (encQueryPlan 1 encBool) encBits :=
    (ComputableInPolyTime.pi_apply encBits 0).comp (ComputableInPolyTime.fst _ _)
  exact ComputableInPolyTime.mapWith (encP := encBool)
    (hq0.comp (ComputableInPolyTime.snd encBool (encQueryPlan 1 encBool)))
    (ComputableInPolyTime.const (encOut := encBool) true)
    (ComputableInPolyTime.filter hisId)

private theorem computableInPolyTime_extractNegQueries :
    ComputableInPolyTime
      (fun plans : List (QueryPlan 1 Bool) =>
        (plans.filter fun pl => !(pl.2 (fun _ => true))).map fun pl => pl.1 0)
      (encList (encQueryPlan 1 encBool)) (encList encBits) := by
  have hisId : ComputableInPolyTime (fun pl : QueryPlan 1 Bool => pl.2 (fun _ => true))
      (encQueryPlan 1 encBool) encBool :=
    (ComputableInPolyTime.pi_apply encBool (fun _ : Fin 1 => true)).comp
      (ComputableInPolyTime.snd _ _)
  have hnotId : ComputableInPolyTime (fun pl : QueryPlan 1 Bool => !(pl.2 (fun _ => true)))
      (encQueryPlan 1 encBool) encBool := by fun_prop
  have hq0 : ComputableInPolyTime (fun pl : QueryPlan 1 Bool => pl.1 0)
      (encQueryPlan 1 encBool) encBits :=
    (ComputableInPolyTime.pi_apply encBits 0).comp (ComputableInPolyTime.fst _ _)
  exact ComputableInPolyTime.mapWith (encP := encBool)
    (hq0.comp (ComputableInPolyTime.snd encBool (encQueryPlan 1 encBool)))
    (ComputableInPolyTime.const (encOut := encBool) true)
    (ComputableInPolyTime.filter hnotId)

private theorem card_filter_bitString_cast {a b : ℕ} (h : a = b) (P : List Bool → Prop)
    [DecidablePred P] :
    (Finset.univ.filter fun s : BitString a => P (List.ofFn s)).card =
      (Finset.univ.filter fun y : BitString b => P (List.ofFn y)).card := by
  subst h; rfl

private theorem list_ofFn_cast_eq {a b : ℕ} (h : a = b) (s : BitString a) :
    List.ofFn s = List.ofFn (fun i : Fin b => s (Fin.cast h.symm i)) := by
  subst h; rfl

private theorem computableInPolyTime_mkPairs (mPoly r : Polynomial ℕ) :
    ComputableInPolyTime
      (fun p : List Bool × List Bool =>
        (BitString.listRows (mPoly.eval p.1.length) (r.eval p.1.length) p.2).map
          (fun s => (p.1, s)))
      (encPair encBits encBits) (encList (encPair encBits encBits)) := by
  have hx : ComputableInPolyTime (fun p : List Bool × List Bool => p.1)
      (encPair encBits encBits) encBits := ComputableInPolyTime.fst _ _
  have hc : ComputableInPolyTime (fun p : List Bool × List Bool => p.2)
      (encPair encBits encBits) encBits := ComputableInPolyTime.snd _ _
  have hn := ComputableInPolyTime.length_bits.comp hx
  have hrows := ComputableInPolyTime.bitsRowsWithInput
    ((ComputableInPolyTime.unary_eval mPoly).comp hn)
    ((ComputableInPolyTime.unary_eval r).comp hn) hc
  exact ComputableInPolyTime.mapWithInput hrows
    ((hx.comp (ComputableInPolyTime.fst _ _)).prod (ComputableInPolyTime.snd _ _))

/-! ### Theorem 3(a): `RP_{>1/2}^{NP[1], A} ⊆ RP_{1>}^{NP[1], A}` -/

/-- **Theorem 3 (part 1, relativized)**: `RP_{>1/2}^{NP[1], A} ⊆ RP_{1>}^{NP[1], A}`. -/
theorem theorem3_rp_gt_half_relativized (A : Set (List Bool)) :
    RPNPAboveWithOracle A 1 (1 / 2) ⊆ RPNPBelowWithOracle A 1 1 := by
  classical
  intro L hL
  rw [mem_RPNPBelowWithOracle_iff]
  intro d
  rw [mem_RPNPAboveWithOracle_iff] at hL
  obtain ⟨c, N₀, hL⟩ := hL
  rw [mem_RPNPWithOracle_iff] at hL
  obtain ⟨r, M, L', hM, hL', hdec⟩ := hL
  let N₁ : ℕ := max N₀ 1
  refine mem_RPNPWithOracle_of_ge N₁ (fun n _ => by
    have : (0 : ℝ) ≤ ((2 : ℝ) ^ (n ^ d))⁻¹ := by positivity
    linarith) ?_
  let mPoly : Polynomial ℕ := Polynomial.C 4 * Polynomial.X ^ (2 * c) *
    (Polynomial.X ^ d + Polynomial.C 3)
  let rNew : Polynomial ℕ := mPoly * r
  let L'' : Set (List Bool) := padNP L'
  have hThr : thresholdNPBits L'' ∈ NPWithOracle A encBits :=
    thresholdNPBits_mem_NPWithOracle (padNP_mem_NPWithOracle hL')
  let mkPairs : List Bool × List Bool → List (List Bool × List Bool) := fun p =>
    let n := p.1.length
    (BitString.listRows (mPoly.eval n) (r.eval n) p.2).map (fun s => (p.1, s))
  let postPlan : List (QueryPlan 1 Bool) → QueryPlan 1 Bool := fun plans =>
    let zsId := (plans.filter fun pl => pl.2 (fun _ => true)).map fun pl => pl.1 0
    let zsNeg := (plans.filter fun pl => !(pl.2 (fun _ => true))).map fun pl => pl.1 0
    if decide (zsNeg.length ≤ zsId.length) then
      (fun _ => encThresholdQuery (zsId, 1), fun ans => ans 0)
    else
      (fun _ => encThresholdQuery (zsNeg, zsNeg.length), fun ans => !(ans 0))
  let MNew : List Bool × List Bool → QueryPlan 1 Bool := fun p =>
    postPlan ((mkPairs p).map (fun q' => elimConstPlanBool (M q')))
  have hmkPairs : ComputableInPolyTime mkPairs
      (encPair encBits encBits) (encList (encPair encBits encBits)) :=
    computableInPolyTime_mkPairs mPoly r
  have hpostPlan : ComputableInPolyTime postPlan
      (encList (encQueryPlan 1 encBool)) (encQueryPlan 1 encBool) := by
    let encIn := encList (encQueryPlan 1 encBool)
    have hzsId := computableInPolyTime_extractIdQueries
    have hzsNeg := computableInPolyTime_extractNegQueries
    have hcond := ComputableInPolyTime.unary_le'
      ((ComputableInPolyTime.length_list encBits).comp hzsNeg)
      ((ComputableInPolyTime.length_list encBits).comp hzsId)
    have hbr1 : ComputableInPolyTime
        (fun plans : List (QueryPlan 1 Bool) =>
          let zsId := (plans.filter fun pl => pl.2 (fun _ => true)).map fun pl => pl.1 0
          ((fun _ : Fin 1 => encThresholdQuery (zsId, 1)), fun ans : Fin 1 → Bool => ans 0))
        encIn (encQueryPlan 1 encBool) := by
      refine (ComputableInPolyTime.pi fun _ => ?_).prod (ComputableInPolyTime.const _)
      exact (ComputableInPolyTime.of_eq (encIn := encThresholdQuery) (encOut := encBits)
        fun _ => rfl).comp (hzsId.prod (ComputableInPolyTime.const 1))
    have hbr2 : ComputableInPolyTime
        (fun plans : List (QueryPlan 1 Bool) =>
          let zsNeg := (plans.filter fun pl => !(pl.2 (fun _ => true))).map fun pl => pl.1 0
          ((fun _ : Fin 1 => encThresholdQuery (zsNeg, zsNeg.length)),
            fun ans : Fin 1 → Bool => !(ans 0)))
        encIn (encQueryPlan 1 encBool) := by
      refine (ComputableInPolyTime.pi fun _ => ?_).prod (ComputableInPolyTime.const _)
      exact (ComputableInPolyTime.of_eq (encIn := encThresholdQuery) (encOut := encBits)
        fun _ => rfl).comp (hzsNeg.prod ((ComputableInPolyTime.length_list encBits).comp hzsNeg))
    exact ComputableInPolyTime.ite' hcond hbr1 hbr2
  have hMNew : ComputableInPolyTimeWithOracle A MNew (encPair encBits encBits)
      (encQueryPlan 1 encBool) := by
    have hstep := hM.map computableInPolyTime_elimConstPlanBool
    have hmap : ComputableInPolyTimeWithOracle A
        (fun p => (mkPairs p).map fun q => elimConstPlanBool (M q))
        (encPair encBits encBits) (encList (encQueryPlan 1 encBool)) :=
      ComputableInPolyTimeWithOracle.mapListWithInput ([], [])
        (fun _ => [], fun _ => false) hmkPairs
        (hstep.preprocess (ComputableInPolyTime.snd _ _))
    exact hmap.map hpostPlan
  refine ⟨rNew, MNew, thresholdNPBits L'', hMNew, hThr, fun x hxlen => ?_⟩
  let n := x.length
  let m := mPoly.eval n
  let rn := r.eval n
  have hn1 : 1 ≤ n := le_trans (le_max_right N₀ 1) hxlen
  have hnN₀ : N₀ ≤ n := le_trans (le_max_left N₀ 1) hxlen
  have hm_eq : m = 4 * n ^ (2 * c) * (n ^ d + 3) := by simp [m, mPoly]
  have hrNew_eq : rNew.eval n = m * rn := by simp [rNew, m, rn]
  have hm_pos : 0 < m := by
    have h1 : 1 ≤ n ^ (2 * c) := Nat.one_le_pow _ _ hn1
    have h3 : 1 ≤ n ^ d + 3 := by omega
    rw [hm_eq]; nlinarith
  have hMNew_plans : ∀ y : BitString (m * rn),
      let g : Fin m → QueryPlan 1 Bool := fun i =>
        elimConstPlanBool (M (x, List.ofFn (BitString.block y i)))
      MNew (x, List.ofFn y) = postPlan (List.ofFn g) := by
    intro y
    simp only [MNew, mkPairs, n, m, rn, BitString.listRows_ofFn, List.map_ofFn, Function.comp_def]
  refine ⟨fun hxNot s => ?_, fun hxMem => ?_⟩
  · let y : BitString (m * rn) := fun i => s (Fin.cast hrNew_eq.symm i)
    have hs_eq : List.ofFn s = List.ofFn y := by
      apply List.ext_getElem (by simp only [List.length_ofFn]; exact hrNew_eq)
      intro i hi₁ hi₂
      simp [y]
    rw [hs_eq, hMNew_plans y]
    let g : Fin m → QueryPlan 1 Bool := fun i =>
      elimConstPlanBool (M (x, List.ofFn (BitString.block y i)))
    have hzero : ∀ i : Fin m,
        (if (g i).2 (fun _ => true) then decide ((g i).1 0 ∈ L'')
         else !(decide ((g i).1 0 ∈ L''))) = false := by
      intro i
      have h0 := (hdec x).1 hxNot (BitString.block y i)
      rwa [evalQueryPlan_elimConstPlanBool_eq L'] at h0
    let zsId := ((List.ofFn g).filter fun pl => pl.2 (fun _ => true)).map fun pl => pl.1 0
    let zsNeg := ((List.ofFn g).filter fun pl => !(pl.2 (fun _ => true))).map fun pl => pl.1 0
    change evalQueryPlan (thresholdNPBits L'')
      (if decide (zsNeg.length ≤ zsId.length) then
        (fun _ => encThresholdQuery (zsId, 1), fun ans => ans 0)
       else (fun _ => encThresholdQuery (zsNeg, zsNeg.length), fun ans => !(ans 0))) = false
    split_ifs with hle
    · rw [evalQueryPlan_eq (thresholdNPBits L'')]
      change decide (encThresholdQuery (zsId, 1) ∈ thresholdNPBits L'') = false
      rw [decide_eq_false_iff_not, encThresholdQuery_one_mem_iff]
      rintro ⟨z, hz, hzL⟩
      simp only [zsId, List.mem_map, List.mem_filter, List.mem_ofFn] at hz
      obtain ⟨pl, ⟨⟨i, rfl⟩, hid⟩, rfl⟩ := hz
      have hi := hzero i
      simp [hid, hzL] at hi
    · rw [evalQueryPlan_eq (thresholdNPBits L'')]
      change (!decide (encThresholdQuery (zsNeg, zsNeg.length) ∈ thresholdNPBits L'')) = false
      rw [Bool.not_eq_false', decide_eq_true_eq, encThresholdQuery_mem_thresholdNPBits]
      have hall : ∀ j : Fin zsNeg.length, zsNeg[j] ∈ L'' := by
        intro j
        have hmem : zsNeg[j] ∈ zsNeg := List.getElem_mem j.isLt
        simp only [zsNeg, List.mem_map, List.mem_filter, List.mem_ofFn, Bool.not_eq_true'] at hmem
        obtain ⟨pl, ⟨⟨i, rfl⟩, hneg⟩, heq⟩ := hmem
        have hi := hzero i
        simp only [hneg, Bool.false_eq_true, ↓reduceIte, Bool.not_eq_false',
          decide_eq_true_eq] at hi
        rwa [← heq]
      have hcard : (Finset.univ.filter fun j : Fin zsNeg.length => zsNeg[j] ∈ L'').card =
          zsNeg.length := by
        rw [Finset.filter_true_of_mem fun j _ => hall j, Finset.card_univ, Fintype.card_fin]
      omega
  · -- Completeness (`x ∈ L`): Hoeffding bound guarantees empirical accept count `> m / 2`
    let score : BitString rn → ℝ := fun s =>
      if evalQueryPlan L' (M (x, List.ofFn s)) then 1 else 0
    have hscore_range : ∀ s₁ s₂ : BitString rn, |score s₁ - score s₂| ≤ 1 := by
      intro s₁ s₂; dsimp only [score]; split_ifs <;> norm_num
    have hscore_sum : (∑ s : BitString rn, score s) =
        (acceptCount (fun p => evalQueryPlan L' (M p)) x rn : ℝ) := by
      simp only [score, Finset.sum_boole, acceptCount]
    let δ : ℝ := (1 / 2) * ((n : ℝ) ^ c)⁻¹
    have hnR_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
    have htrue_ge : 1 / 2 + 2 * δ ≤ (∑ s : BitString rn, score s) / (2 : ℝ) ^ rn := by
      rw [hscore_sum]
      have hd := (hdec x).2 hxMem
      have hnotlt : ¬ n < N₀ := by omega
      simp only [n, hnotlt, ↓reduceIte] at hd
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ rn)]
      have hlhs : 1 / 2 + 2 * δ = 1 / 2 + ((n : ℝ) ^ c)⁻¹ := by dsimp only [δ]; ring
      rw [hlhs]
      exact hd
    let badSample : BitString (m * rn) → Prop := fun y =>
      δ ≤ |(∑ i : Fin m, score (BitString.block y i)) / (m : ℝ) -
        (∑ s : BitString rn, score s) / (2 : ℝ) ^ rn|
    have hbad_le : ((Finset.univ.filter badSample).card : ℝ) ≤
        (2 : ℝ) ^ (m * rn) * ((2 : ℝ) ^ (n ^ d))⁻¹ := by
      have hhoeff := card_filter_block_abs_sub_ge m rn hm_pos score (C := 1) (δ := δ)
        zero_lt_one hδ_pos.le hscore_range
      have hexp_arg : -((n ^ d + 3 : ℕ) : ℝ) ≥ -2 * (m : ℝ) * δ ^ 2 / 1 ^ 2 := by
        have hmR : (m : ℝ) = 4 * ((n : ℝ) ^ c) ^ 2 * ((n ^ d : ℝ) + 3) := by
          have : (m : ℝ) = ((4 * n ^ (2 * c) * (n ^ d + 3) : ℕ) : ℝ) := by exact_mod_cast hm_eq
          push_cast at this
          rwa [show (n : ℝ) ^ (2 * c) = ((n : ℝ) ^ c) ^ 2 by rw [mul_comm, pow_mul]] at this
        have hnc_ne : ((n : ℝ) ^ c) ^ 2 ≠ 0 := by positivity
        have hcalc : -2 * (m : ℝ) * δ ^ 2 / 1 ^ 2 = -(2 * ((n ^ d : ℝ) + 3)) := by
          rw [hmR]; dsimp only [δ]; field_simp; ring
        rw [hcalc, ge_iff_le, neg_le_neg_iff]
        push_cast
        have : (0 : ℝ) ≤ (n : ℝ) ^ d := by positivity
        linarith
      have h1 : Real.exp (-2 * (m : ℝ) * δ ^ 2 / 1 ^ 2) ≤ Real.exp (-((n ^ d + 3 : ℕ) : ℝ)) :=
        Real.exp_le_exp.mpr hexp_arg
      have h2 := exp_neg_le_two_pow_inv (n ^ d + 3)
      have h3 : ((2 : ℝ) ^ (n ^ d + 3))⁻¹ = (1 / 8) * ((2 : ℝ) ^ (n ^ d))⁻¹ := by
        rw [pow_add]; norm_num
      have h2e : 2 * Real.exp (-2 * (m : ℝ) * δ ^ 2 / 1 ^ 2) ≤ ((2 : ℝ) ^ (n ^ d))⁻¹ := by
        have : (0 : ℝ) ≤ ((2 : ℝ) ^ (n ^ d))⁻¹ := by positivity
        linarith
      exact hhoeff.trans (mul_le_mul_of_nonneg_left h2e (by positivity))
    -- Every good sample makes `MNew` accept!
    have hgood_acc : ∀ y : BitString (m * rn), ¬ badSample y →
        evalQueryPlan (thresholdNPBits L'') (MNew (x, List.ofFn y)) = true := by
      intro y hy_good
      have hy_lt : |(∑ i : Fin m, score (BitString.block y i)) / (m : ℝ) -
          (∑ s : BitString rn, score s) / (2 : ℝ) ^ rn| < δ := not_le.mp hy_good
      have hemp_gt : 1 / 2 < (∑ i : Fin m, score (BitString.block y i)) / (m : ℝ) := by
        linarith [(abs_lt.mp hy_lt).1]
      have hsum_eq : (∑ i : Fin m, score (BitString.block y i)) =
          ((Finset.univ.filter fun i : Fin m =>
            evalQueryPlan L' (M (x, List.ofFn (BitString.block y i))) = true).card : ℝ) := by
        simp only [score, Finset.sum_boole]
      have hcnt_gt : m < 2 * (Finset.univ.filter fun i : Fin m =>
          evalQueryPlan L' (M (x, List.ofFn (BitString.block y i))) = true).card := by
        rw [hsum_eq, lt_div_iff₀ (Nat.cast_pos.mpr hm_pos)] at hemp_gt
        have : (m : ℝ) < 2 * ((Finset.univ.filter fun i : Fin m =>
            evalQueryPlan L' (M (x, List.ofFn (BitString.block y i))) = true).card : ℝ) := by
          linarith
        exact_mod_cast this
      rw [hMNew_plans y]
      let g : Fin m → QueryPlan 1 Bool := fun i =>
        elimConstPlanBool (M (x, List.ofFn (BitString.block y i)))
      let zsId := ((List.ofFn g).filter fun pl => pl.2 (fun _ => true)).map fun pl => pl.1 0
      let zsNeg := ((List.ofFn g).filter fun pl => !(pl.2 (fun _ => true))).map fun pl => pl.1 0
      have hlen_id : zsId.length =
          (Finset.univ.filter fun i : Fin m => (g i).2 (fun _ => true) = true).card := by
        simp only [zsId, List.length_map, ← List.countP_eq_length_filter, List.countP_ofFn]
      have hlen_neg : zsNeg.length =
          (Finset.univ.filter fun i : Fin m => (g i).2 (fun _ => true) = false).card := by
        simp only [zsNeg, List.length_map, ← List.countP_eq_length_filter, List.countP_ofFn,
          Bool.not_eq_true']
      have hlen_sum : zsId.length + zsNeg.length = m := by
        rw [hlen_id, hlen_neg]
        have h := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin m))) (fun i => (g i).2 (fun _ => true) = true)
        simpa [Bool.not_eq_true, Fintype.card_fin] using h
      change evalQueryPlan (thresholdNPBits L'')
        (if decide (zsNeg.length ≤ zsId.length) then
          (fun _ => encThresholdQuery (zsId, 1), fun ans => ans 0)
         else (fun _ => encThresholdQuery (zsNeg, zsNeg.length), fun ans => !(ans 0))) = true
      split_ifs with hle
      · rw [evalQueryPlan_eq (thresholdNPBits L'')]
        change decide (encThresholdQuery (zsId, 1) ∈ thresholdNPBits L'') = true
        rw [decide_eq_true_eq, encThresholdQuery_one_mem_iff]
        by_contra hnone
        push Not at hnone
        -- Then every accepting `i` must have `isId = false`!
        have hsub : (Finset.univ.filter fun i : Fin m =>
            evalQueryPlan L' (M (x, List.ofFn (BitString.block y i))) = true) ⊆
            (Finset.univ.filter fun i : Fin m => (g i).2 (fun _ => true) = false) := by
          intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          rw [evalQueryPlan_elimConstPlanBool_eq L'] at hi
          cases hid : (g i).2 (fun _ => true)
          · rfl
          · dsimp only [g, L''] at hid
            simp only [hid, ↓reduceIte, decide_eq_true_eq] at hi
            have hzmem : (g i).1 0 ∈ zsId := by
              simp only [zsId, List.mem_map, List.mem_filter, List.mem_ofFn]
              exact ⟨g i, ⟨⟨i, rfl⟩, hid⟩, rfl⟩
            exact absurd hi (hnone _ hzmem)
        have hle_neg := Finset.card_le_card hsub
        rw [← hlen_neg] at hle_neg
        have hle' : zsNeg.length ≤ zsId.length := of_decide_eq_true hle
        omega
      · rw [evalQueryPlan_eq (thresholdNPBits L'')]
        change (!decide (encThresholdQuery (zsNeg, zsNeg.length) ∈ thresholdNPBits L'')) = true
        rw [Bool.not_eq_true', decide_eq_false_iff_not, encThresholdQuery_mem_thresholdNPBits]
        intro hall
        have hall_mem : ∀ z ∈ zsNeg, z ∈ L'' := by
          intro z hz
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hz
          by_contra hnot
          have hsub : (Finset.univ.filter fun idx : Fin zsNeg.length => zsNeg[idx] ∈ L'') ⊆
              Finset.univ.erase ⟨j, hj⟩ := by
            intro idx hidx
            simp only [Finset.mem_erase, Finset.mem_univ, and_true]
            intro heq
            have := (Finset.mem_filter.mp hidx).2
            rw [heq] at this
            exact hnot this
          have hlt := (Finset.card_le_card hsub).trans_eq (by
            rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin])
          change zsNeg.length ≤
            (Finset.univ.filter fun idx : Fin zsNeg.length => zsNeg[idx] ∈ L'').card at hall
          omega
        have hsub : (Finset.univ.filter fun i : Fin m =>
            evalQueryPlan L' (M (x, List.ofFn (BitString.block y i))) = true) ⊆
            (Finset.univ.filter fun i : Fin m => (g i).2 (fun _ => true) = true) := by
          intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          rw [evalQueryPlan_elimConstPlanBool_eq L'] at hi
          cases hid : (g i).2 (fun _ => true)
          · dsimp only [g, L''] at hid
            simp only [hid, Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true',
              decide_eq_false_iff_not] at hi
            have hzmem : (g i).1 0 ∈ zsNeg := by
              simp only [zsNeg, List.mem_map, List.mem_filter, List.mem_ofFn, Bool.not_eq_true']
              exact ⟨g i, ⟨⟨i, rfl⟩, hid⟩, rfl⟩
            exact absurd (hall_mem _ hzmem) hi
          · rfl
        have hle_id := Finset.card_le_card hsub
        rw [← hlen_id] at hle_id
        have hlt_id : zsId.length < zsNeg.length := by
          simp only [decide_eq_true_eq] at hle; omega
        omega
    -- Translate good-sample count to `acceptCount`
    have hacc_eq : acceptCount (fun p => evalQueryPlan (thresholdNPBits L'') (MNew p)) x
        (rNew.eval n) = (Finset.univ.filter fun y : BitString (m * rn) =>
        evalQueryPlan (thresholdNPBits L'') (MNew (x, List.ofFn y)) = true).card :=
      card_filter_bitString_cast hrNew_eq (fun bs =>
        evalQueryPlan (thresholdNPBits L'') (MNew (x, bs)) = true)
    have hgood_sub : (Finset.univ.filter fun y : BitString (m * rn) => ¬ badSample y).card ≤
        (Finset.univ.filter fun y : BitString (m * rn) =>
          evalQueryPlan (thresholdNPBits L'') (MNew (x, List.ofFn y)) = true).card :=
      Finset.card_le_card fun y hy => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        exact hgood_acc y hy
    have hcompl := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (BitString (m * rn)))) badSample
    have hcomplR : ((Finset.univ.filter badSample).card : ℝ) +
        ((Finset.univ.filter fun y : BitString (m * rn) => ¬ badSample y).card : ℝ) =
        (2 : ℝ) ^ (m * rn) := by
      have htot : (Finset.univ : Finset (BitString (m * rn))).card = 2 ^ (m * rn) := by
        simp [Fintype.card_bool, Fintype.card_fin]
      rw [htot] at hcompl; exact_mod_cast hcompl
    rw [show x.length = n from rfl, hacc_eq, hrNew_eq]
    have hgood_subR : ((Finset.univ.filter fun y : BitString (m * rn) => ¬ badSample y).card : ℝ) ≤
        ((Finset.univ.filter fun y : BitString (m * rn) =>
          evalQueryPlan (thresholdNPBits L'') (MNew (x, List.ofFn y)) = true).card : ℝ) :=
      Nat.cast_le.mpr hgood_sub
    linarith

/-- **Theorem 3 (part 1, unrelativized)**: `RP_{>1/2}^{NP[1]} ⊆ RP_{1>}^{NP[1]}`. -/
theorem theorem3_rp_gt_half : RPNPAbove 1 (1 / 2) ⊆ RPNPBelow 1 1 :=
  theorem3_rp_gt_half_relativized ∅

/-! ### Theorem 3(b): `RP_{>0}^{NP[1], A} ⊆ RP_{1>}^{NP||[2], A}` -/

/-- **Theorem 3 (part 2, relativized)**: `RP_{>0}^{NP[1], A} ⊆ RP_{1>}^{NP||[2], A}`. -/
theorem theorem3_rp_gt_zero_two_queries_relativized (A : Set (List Bool)) :
    RPNPAboveWithOracle A 1 0 ⊆ RPNPBelowWithOracle A 2 1 := by
  classical
  intro L hL
  rw [mem_RPNPBelowWithOracle_iff]
  intro d
  rw [mem_RPNPAboveWithOracle_iff] at hL
  obtain ⟨c, N₀, hL⟩ := hL
  rw [mem_RPNPWithOracle_iff] at hL
  obtain ⟨r, M, L', hM, hL', hdec⟩ := hL
  let N₁ : ℕ := max N₀ 1
  refine mem_RPNPWithOracle_of_ge N₁ (fun n _ => by
    have : (0 : ℝ) ≤ ((2 : ℝ) ^ (n ^ d))⁻¹ := by positivity
    linarith) ?_
  let mPoly : Polynomial ℕ := Polynomial.X ^ c * (Polynomial.X ^ d + Polynomial.C 2)
  let rNew : Polynomial ℕ := mPoly * r
  let L'' : Set (List Bool) := padNP L'
  have hThr : thresholdNPBits L'' ∈ NPWithOracle A encBits :=
    thresholdNPBits_mem_NPWithOracle (padNP_mem_NPWithOracle hL')
  let mkPairs : List Bool × List Bool → List (List Bool × List Bool) := fun p =>
    let n := p.1.length
    (BitString.listRows (mPoly.eval n) (r.eval n) p.2).map (fun s => (p.1, s))
  let postPlan : List (QueryPlan 1 Bool) → QueryPlan 2 Bool := fun plans =>
    let zsId := (plans.filter fun pl => pl.2 (fun _ => true)).map fun pl => pl.1 0
    let zsNeg := (plans.filter fun pl => !(pl.2 (fun _ => true))).map fun pl => pl.1 0
    (fun i : Fin 2 =>
      if i.val = 0 then encThresholdQuery (zsId, 1)
      else encThresholdQuery (zsNeg, zsNeg.length),
     fun ans => ans 0 || !(ans 1))
  let MNew : List Bool × List Bool → QueryPlan 2 Bool := fun p =>
    postPlan ((mkPairs p).map (fun q' => elimConstPlanBool (M q')))
  have hmkPairs : ComputableInPolyTime mkPairs
      (encPair encBits encBits) (encList (encPair encBits encBits)) :=
    computableInPolyTime_mkPairs mPoly r
  have hpostPlan : ComputableInPolyTime postPlan
      (encList (encQueryPlan 1 encBool)) (encQueryPlan 2 encBool) := by
    have hzsId := computableInPolyTime_extractIdQueries
    have hzsNeg := computableInPolyTime_extractNegQueries
    refine (ComputableInPolyTime.pi fun i => ?_).prod (ComputableInPolyTime.const _)
    fin_cases i
    · exact (ComputableInPolyTime.of_eq (encIn := encThresholdQuery) (encOut := encBits)
        fun _ => rfl).comp (hzsId.prod (ComputableInPolyTime.const 1))
    · exact (ComputableInPolyTime.of_eq (encIn := encThresholdQuery) (encOut := encBits)
        fun _ => rfl).comp (hzsNeg.prod ((ComputableInPolyTime.length_list encBits).comp hzsNeg))
  have hMNew : ComputableInPolyTimeWithOracle A MNew (encPair encBits encBits)
      (encQueryPlan 2 encBool) := by
    have hstep := hM.map computableInPolyTime_elimConstPlanBool
    have hmap : ComputableInPolyTimeWithOracle A
        (fun p => (mkPairs p).map fun q => elimConstPlanBool (M q))
        (encPair encBits encBits) (encList (encQueryPlan 1 encBool)) :=
      ComputableInPolyTimeWithOracle.mapListWithInput ([], [])
        (fun _ => [], fun _ => false) hmkPairs
        (hstep.preprocess (ComputableInPolyTime.snd _ _))
    exact hmap.map hpostPlan
  refine ⟨rNew, MNew, thresholdNPBits L'', hMNew, hThr, fun x hxlen => ?_⟩
  let n := x.length
  let m := mPoly.eval n
  let rn := r.eval n
  have hn1 : 1 ≤ n := le_trans (le_max_right N₀ 1) hxlen
  have hnN₀ : N₀ ≤ n := le_trans (le_max_left N₀ 1) hxlen
  have hm_eq : m = n ^ c * (n ^ d + 2) := by simp [m, mPoly]
  have hrNew_eq : rNew.eval n = m * rn := by simp [rNew, m, rn]
  have hMNew_plans : ∀ y : BitString (m * rn),
      let g : Fin m → QueryPlan 1 Bool := fun i =>
        elimConstPlanBool (M (x, List.ofFn (BitString.block y i)))
      MNew (x, List.ofFn y) = postPlan (List.ofFn g) := by
    intro y
    simp only [MNew, mkPairs, n, m, rn, BitString.listRows_ofFn, List.map_ofFn, Function.comp_def]
  have heval_iff : ∀ y : BitString (m * rn),
      evalQueryPlan (thresholdNPBits L'') (MNew (x, List.ofFn y)) = true ↔
        ∃ i : Fin m, evalQueryPlan L' (M (x, List.ofFn (BitString.block y i))) = true := by
    intro y
    rw [hMNew_plans y, evalQueryPlan_eq (thresholdNPBits L'')]
    let g : Fin m → QueryPlan 1 Bool := fun i =>
      elimConstPlanBool (M (x, List.ofFn (BitString.block y i)))
    let zsId := ((List.ofFn g).filter fun pl => pl.2 (fun _ => true)).map fun pl => pl.1 0
    let zsNeg := ((List.ofFn g).filter fun pl => !(pl.2 (fun _ => true))).map fun pl => pl.1 0
    change (decide (encThresholdQuery (zsId, 1) ∈ thresholdNPBits L'') ||
      !(decide (encThresholdQuery (zsNeg, zsNeg.length) ∈ thresholdNPBits L''))) = true ↔ _
    rw [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not,
      encThresholdQuery_one_mem_iff, encThresholdQuery_mem_thresholdNPBits]
    have hnot_all : ¬ zsNeg.length ≤
        (Finset.univ.filter fun j : Fin zsNeg.length => zsNeg[j] ∈ L'').card ↔
        ∃ z ∈ zsNeg, z ∉ L'' := by
      constructor
      · intro hnot
        by_contra hall
        push Not at hall
        apply hnot
        rw [Finset.filter_true_of_mem fun j _ => hall _ (List.getElem_mem j.isLt),
          Finset.card_univ, Fintype.card_fin]
      · rintro ⟨z, hz, hnot⟩ hle
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hz
        have hsub : (Finset.univ.filter fun idx : Fin zsNeg.length => zsNeg[idx] ∈ L'') ⊆
            Finset.univ.erase ⟨j, hj⟩ := by
          intro idx hidx
          simp only [Finset.mem_erase, Finset.mem_univ, and_true]
          intro heq
          have := (Finset.mem_filter.mp hidx).2
          rw [heq] at this
          exact hnot this
        have hlt := (Finset.card_le_card hsub).trans_eq (by
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin])
        omega
    rw [hnot_all]
    constructor
    · rintro (⟨z, hz, hzL⟩ | ⟨z, hz, hzL⟩)
      · simp only [zsId, List.mem_map, List.mem_filter, List.mem_ofFn] at hz
        obtain ⟨pl, ⟨⟨i, rfl⟩, hid⟩, rfl⟩ := hz
        refine ⟨i, ?_⟩
        rw [evalQueryPlan_elimConstPlanBool_eq L']
        dsimp only [g, L''] at hid hzL
        simp [hid, hzL]
      · simp only [zsNeg, List.mem_map, List.mem_filter, List.mem_ofFn, Bool.not_eq_true'] at hz
        obtain ⟨pl, ⟨⟨i, rfl⟩, hneg⟩, rfl⟩ := hz
        refine ⟨i, ?_⟩
        rw [evalQueryPlan_elimConstPlanBool_eq L']
        dsimp only [g, L''] at hneg hzL
        simp [hneg, hzL]
    · rintro ⟨i, hi⟩
      rw [evalQueryPlan_elimConstPlanBool_eq L'] at hi
      cases hid : (g i).2 (fun _ => true)
      · right
        dsimp only [g, L''] at hid
        simp only [hid, Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true',
          decide_eq_false_iff_not] at hi
        exact ⟨(g i).1 0, by
          simp only [zsNeg, List.mem_map, List.mem_filter, List.mem_ofFn, Bool.not_eq_true']
          exact ⟨g i, ⟨⟨i, rfl⟩, hid⟩, rfl⟩, hi⟩
      · left
        dsimp only [g, L''] at hid
        simp only [hid, ↓reduceIte, decide_eq_true_eq] at hi
        exact ⟨(g i).1 0, by
          simp only [zsId, List.mem_map, List.mem_filter, List.mem_ofFn]
          exact ⟨g i, ⟨⟨i, rfl⟩, hid⟩, rfl⟩, hi⟩
  refine ⟨fun hxNot s => ?_, fun hxMem => ?_⟩
  · let y : BitString (m * rn) := fun i => s (Fin.cast hrNew_eq.symm i)
    have hs_eq : List.ofFn s = List.ofFn y := by
      apply List.ext_getElem (by simp only [List.length_ofFn]; exact hrNew_eq)
      intro i _ _; simp [y]
    rw [hs_eq]
    by_contra hne
    have htrue : evalQueryPlan (thresholdNPBits L'') (MNew (x, List.ofFn y)) = true :=
      Bool.eq_true_of_not_eq_false hne
    obtain ⟨i, hi⟩ := (heval_iff y).mp htrue
    have h0 := (hdec x).1 hxNot (BitString.block y i)
    simp [hi] at h0
  · let P : BitString rn → Prop := fun s => evalQueryPlan L' (M (x, List.ofFn s)) = true
    have hp : ((n : ℝ) ^ c)⁻¹ * (2 : ℝ) ^ rn ≤ ((Finset.univ.filter P).card : ℝ) := by
      have hd := (hdec x).2 hxMem
      have hnotlt : ¬ n < N₀ := by omega
      simp only [n, hnotlt, ↓reduceIte, zero_add, acceptCount] at hd
      exact hd
    have hfail := card_filter_block_all_not_le m rn P hp
    have hexp_le : Real.exp (-((n : ℝ) ^ c)⁻¹ * (m : ℝ)) ≤ ((2 : ℝ) ^ (n ^ d))⁻¹ := by
      have hmR : (m : ℝ) = (n : ℝ) ^ c * ((n ^ d : ℝ) + 2) := by
        have : (m : ℝ) = ((n ^ c * (n ^ d + 2) : ℕ) : ℝ) := by exact_mod_cast hm_eq
        push_cast at this; exact this
      have hn_ne : (n : ℝ) ^ c ≠ 0 := by
        have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
        positivity
      have harg : -((n : ℝ) ^ c)⁻¹ * (m : ℝ) = -((n ^ d + 2 : ℕ) : ℝ) := by
        rw [hmR]; push_cast; field_simp
      rw [harg]
      have h1 := exp_neg_le_two_pow_inv (n ^ d + 2)
      have h2 : ((2 : ℝ) ^ (n ^ d + 2))⁻¹ ≤ ((2 : ℝ) ^ (n ^ d))⁻¹ := by
        refine inv_anti₀ (by positivity) ?_
        exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : n ^ d ≤ n ^ d + 2)
      exact h1.trans h2
    have hfail_le : ((Finset.univ.filter fun y : BitString (m * rn) =>
        ∀ i : Fin m, ¬ P (BitString.block y i)).card : ℝ) ≤
        (2 : ℝ) ^ (m * rn) * ((2 : ℝ) ^ (n ^ d))⁻¹ :=
      hfail.trans (mul_le_mul_of_nonneg_left hexp_le (by positivity))
    have hacc_eq : acceptCount (fun p => evalQueryPlan (thresholdNPBits L'') (MNew p)) x
        (rNew.eval n) = (Finset.univ.filter fun y : BitString (m * rn) =>
        ∃ i : Fin m, P (BitString.block y i)).card := by
      rw [acceptCount, card_filter_bitString_cast hrNew_eq
        (fun bs => evalQueryPlan (thresholdNPBits L'') (MNew (x, bs)) = true)]
      congr 1; ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, heval_iff y, P]
    have hcompl := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (BitString (m * rn))))
      (fun y => ∃ i : Fin m, P (BitString.block y i))
    have hcomplR : ((Finset.univ.filter fun y : BitString (m * rn) =>
          ∃ i : Fin m, P (BitString.block y i)).card : ℝ) +
        ((Finset.univ.filter fun y : BitString (m * rn) =>
          ∀ i : Fin m, ¬ P (BitString.block y i)).card : ℝ) = (2 : ℝ) ^ (m * rn) := by
      have htot : (Finset.univ : Finset (BitString (m * rn))).card = 2 ^ (m * rn) := by
        simp [Fintype.card_bool, Fintype.card_fin]
      rw [htot] at hcompl
      push Not at hcompl
      exact_mod_cast hcompl
    rw [show x.length = n from rfl, hacc_eq, hrNew_eq]
    linarith

/-- **Theorem 3 (part 2, unrelativized)**: `RP_{>0}^{NP[1]} ⊆ RP_{1>}^{NP||[2]}`. -/
theorem theorem3_rp_gt_zero_two_queries : RPNPAbove 1 0 ⊆ RPNPBelow 2 1 :=
  theorem3_rp_gt_zero_two_queries_relativized ∅

/-! ### Theorem 3(c): Witness-Guessing Boost for `RP_{>0}^{NP[1], A}` -/

/-- **Theorem 3 (part 3, strengthened full-version boost, relativized)**: every language in
`RP_{>0}^{NP[1], A}` lies in `RP_{1/2 + 2^{-(n^e + 1)}}^{NP[1], A}` for some constant `e : ℕ`
depending on `L` (used both for `RP_{>0}^{NP[1]} ⊆ RP_{1/2}^{NP[1]}` and for Theorem 2(i)
at `q = 3`). -/
theorem theorem3_rp_gt_zero_half_boost_relativized (A : Set (List Bool)) {L : Set (List Bool)}
    (hL : L ∈ RPNPAboveWithOracle A 1 0) :
    ∃ e : ℕ, L ∈ RPNPWithOracle A 1 (fun n => 1 / 2 + ((2 : ℝ) ^ (n ^ e + 1))⁻¹) := by
  classical
  rw [mem_RPNPAboveWithOracle_iff] at hL
  obtain ⟨c, N₀, hL⟩ := hL
  rw [mem_RPNPWithOracle_iff] at hL
  obtain ⟨r, M, L', hM, hL', hdec⟩ := hL
  let L'' : Set (List Bool) := padNP L'
  have hL'' : L'' ∈ NPWithOracle A encBits := padNP_mem_NPWithOracle hL'
  obtain ⟨p'', V'', hV'', hL''_spec⟩ := padNP_mem_NPWithOracle hL'
  let M₁ : List Bool × List Bool → QueryPlan 1 Bool := fun p => elimConstPlanBool (M p)
  have hM₁ : ComputableInPolyTimeWithOracle A M₁ (encPair encBits encBits)
      (encQueryPlan 1 encBool) := hM.map computableInPolyTime_elimConstPlanBool
  have hM₁q : ComputableInPolyTimeWithOracle A (fun p : List Bool × List Bool => (M₁ p).1 0)
      (encPair encBits encBits) encBits :=
    hM₁.map ((ComputableInPolyTime.pi_apply encBits 0).comp (ComputableInPolyTime.fst _ _))
  obtain ⟨cB, dB, hBbound⟩ := ComputableInPolyTimeWithOracle.exists_output_length_bound hM₁q
  let BPoly : Polynomial ℕ :=
    Polynomial.C cB * (Polynomial.C 2 * Polynomial.X + r + Polynomial.C 3) ^ dB
  have hquery_len : ∀ (x : List Bool) (s : BitString (r.eval x.length)),
      ((M₁ (x, List.ofFn s)).1 0).length ≤ BPoly.eval x.length := by
    intro x s
    have hb := hBbound (x, List.ofFn s)
    simp only [encBits, Function.Embedding.refl_apply, length_encPair, List.length_ofFn] at hb
    have hbase : 2 * x.length + 1 + r.eval x.length + 1 ≤
        2 * x.length + r.eval x.length + 3 := by omega
    have hpow := Nat.mul_le_mul_left cB (Nat.pow_le_pow_left hbase dB)
    refine hb.trans (hpow.trans_eq ?_)
    simp [BPoly]
  let WPoly : Polynomial ℕ := p''.comp BPoly
  let EPoly : Polynomial ℕ := r + WPoly
  obtain ⟨e, he⟩ := exists_pow_ge_poly (EPoly + Polynomial.C 4)
  refine ⟨e, ?_⟩
  let N₁ : ℕ := max N₀ 2
  refine mem_RPNPWithOracle_of_ge N₁ (fun n _ => ?_) ?_
  · have h2le : (2 : ℝ) ≤ (2 : ℝ) ^ (n ^ e + 1) := by
      have : 2 ^ 1 ≤ 2 ^ (n ^ e + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      exact_mod_cast this
    have hinv : ((2 : ℝ) ^ (n ^ e + 1))⁻¹ ≤ 1 / 2 := by
      rw [inv_le_comm₀ (by positivity) (by positivity)]
      norm_num; linarith
    linarith
  -- Witness-guessing verifier `hit (x, ew)` for `L_existsId ∈ NP^A`
  let hit : List Bool × List Bool → Bool := fun p =>
    let x := p.1
    let ew := p.2
    let rn := r.eval x.length
    let pl := M₁ (x, ew.take rn)
    if pl.2 (fun _ => true) then V'' (pl.1 0, (ew.drop rn).take (p''.eval (pl.1 0).length))
    else false
  have hhit : ComputableInPolyTimeWithOracle A hit (encPair encBits encBits) encBool := by
    have harg1 : ComputableInPolyTime
        (fun p : List Bool × List Bool => (p.1, p.2.take (r.eval p.1.length)))
        (encPair encBits encBits) (encPair encBits encBits) := by
      have hx : ComputableInPolyTime (fun p : List Bool × List Bool => p.1)
          (encPair encBits encBits) encBits := ComputableInPolyTime.fst _ _
      have hrn :=
        (ComputableInPolyTime.unary_eval r).comp (ComputableInPolyTime.length_bits.comp hx)
      exact hx.prod (ComputableInPolyTime.bitsTakeWithInput (ComputableInPolyTime.snd _ _) hrn)
    have hstep1 : ComputableInPolyTimeWithOracle A
        (fun p : List Bool × List Bool => M₁ (p.1, p.2.take (r.eval p.1.length)))
        (encPair encBits encBits) (encQueryPlan 1 encBool) := hM₁.preprocess harg1
    have hstep2 : ComputableInPolyTimeWithOracle A
        (fun pair : (List Bool × List Bool) × QueryPlan 1 Bool =>
          let x := pair.1.1
          let ew := pair.1.2
          let pl := pair.2
          if pl.2 (fun _ => true) then
            V'' (pl.1 0, (ew.drop (r.eval x.length)).take (p''.eval (pl.1 0).length))
          else false)
        (encPair (encPair encBits encBits) (encQueryPlan 1 encBool)) encBool := by
      let encP := encPair (encPair encBits encBits) (encQueryPlan 1 encBool)
      have hpl : ComputableInPolyTime (fun pair : (List Bool × List Bool) × QueryPlan 1 Bool =>
          pair.2) encP (encQueryPlan 1 encBool) := ComputableInPolyTime.snd _ _
      have hx : ComputableInPolyTime (fun pair : (List Bool × List Bool) × QueryPlan 1 Bool =>
          pair.1.1) encP encBits :=
        (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
      have hew : ComputableInPolyTime (fun pair : (List Bool × List Bool) × QueryPlan 1 Bool =>
          pair.1.2) encP encBits :=
        (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
      have hz : ComputableInPolyTime (fun pair : (List Bool × List Bool) × QueryPlan 1 Bool =>
          pair.2.1 0) encP encBits :=
        ((ComputableInPolyTime.pi_apply encBits 0).comp (ComputableInPolyTime.fst _ _)).comp hpl
      have hrn :=
        (ComputableInPolyTime.unary_eval r).comp (ComputableInPolyTime.length_bits.comp hx)
      have hdrop := ComputableInPolyTime.bitsDropWithInput hew hrn
      have hwlen := (ComputableInPolyTime.unary_eval p'').comp
        (ComputableInPolyTime.length_bits.comp hz)
      have hVarg : ComputableInPolyTime
          (fun pair : (List Bool × List Bool) × QueryPlan 1 Bool =>
            (pair.2.1 0, (pair.1.2.drop (r.eval pair.1.1.length)).take
              (p''.eval (pair.2.1 0).length)))
          encP (encPair encBits encBits) :=
        hz.prod (ComputableInPolyTime.bitsTakeWithInput hdrop hwlen)
      have hVrun := hV''.preprocess hVarg
      have hid : ComputableInPolyTime (fun pair : (List Bool × List Bool) × QueryPlan 1 Bool =>
          pair.2.2 (fun _ => true)) encP encBool :=
        ((ComputableInPolyTime.pi_apply encBool (fun _ : Fin 1 => true)).comp
          (ComputableInPolyTime.snd _ _)).comp hpl
      exact hVrun.map_with (g := fun pair res => if pair.2.2 (fun _ => true) then res else false)
        (ComputableInPolyTime.ite' (hid.comp (ComputableInPolyTime.fst encP encBool))
          (ComputableInPolyTime.snd encP encBool) (ComputableInPolyTime.const false))
    exact ComputableInPolyTimeWithOracle.bind_with
      (f := fun p : List Bool × List Bool => M₁ (p.1, p.2.take (r.eval p.1.length)))
      (g := fun (p : List Bool × List Bool) (pl : QueryPlan 1 Bool) =>
        if pl.2 (fun _ => true) then
          V'' (pl.1 0, (p.2.drop (r.eval p.1.length)).take (p''.eval (pl.1 0).length))
        else false)
      hstep1 hstep2
  let L_existsId : Set (List Bool) :=
    {x | ∃ ew : List Bool, ew.length = EPoly.eval x.length ∧ hit (x, ew) = true}
  have hL_existsId : L_existsId ∈ NPWithOracle A encBits :=
    ⟨EPoly, hit, hhit, fun _ => Iff.rfl⟩
  let L_ora : Set (List Bool) := taggedUnionNP L_existsId (thresholdNPBits L'')
  have hL_ora : L_ora ∈ NPWithOracle A encBits :=
    taggedUnionNP_mem_NPWithOracle hL_existsId (thresholdNPBits_mem_NPWithOracle hL'')
  have hhit_iff : ∀ (x ew : List Bool), hit (x, ew) = true ↔
      (M₁ (x, ew.take (r.eval x.length))).2 (fun _ => true) = true ∧
      V'' ((M₁ (x, ew.take (r.eval x.length))).1 0,
        (ew.drop (r.eval x.length)).take
          (p''.eval ((M₁ (x, ew.take (r.eval x.length))).1 0).length)) = true := by
    intro x ew
    dsimp only [hit]
    cases (M₁ (x, ew.take (r.eval x.length))).2 (fun _ => true) <;> simp
  have hexistsId_iff : ∀ x : List Bool, x ∈ L_existsId ↔
      ∃ s : BitString (r.eval x.length),
        (M₁ (x, List.ofFn s)).2 (fun _ => true) = true ∧ (M₁ (x, List.ofFn s)).1 0 ∈ L'' := by
    intro x
    have hE_eq : EPoly.eval x.length = r.eval x.length + WPoly.eval x.length := by simp [EPoly]
    constructor
    · rintro ⟨ew, hew, hht⟩
      obtain ⟨hid, hV⟩ := (hhit_iff x ew).mp hht
      have htlen : (ew.take (r.eval x.length)).length = r.eval x.length := by
        rw [List.length_take]; omega
      let s : BitString (r.eval x.length) := fun i => (ew.take (r.eval x.length))[i]'(by omega)
      have hs_eq : List.ofFn s = ew.take (r.eval x.length) := by
        apply List.ext_getElem (by simp [htlen]); intro i _ _; simp [s]
      have hqlen : ((M₁ (x, ew.take (r.eval x.length))).1 0).length ≤ BPoly.eval x.length := by
        rw [← hs_eq]; exact hquery_len x s
      have hp''le : p''.eval ((M₁ (x, ew.take (r.eval x.length))).1 0).length ≤
          WPoly.eval x.length := by
        simpa [WPoly, Polynomial.eval_comp] using poly_eval_mono p'' hqlen
      have hdroplen : (ew.drop (r.eval x.length)).length = WPoly.eval x.length := by
        rw [List.length_drop]; omega
      refine ⟨s, by rwa [hs_eq], ?_⟩
      rw [hL''_spec]
      refine ⟨(ew.drop (r.eval x.length)).take (p''.eval ((M₁ (x, List.ofFn s)).1 0).length),
        by
          simp only [encBits, Function.Embedding.refl_apply, List.length_take, hdroplen, hs_eq]
          exact Nat.min_eq_left hp''le,
        by rw [hs_eq]; exact hV⟩
    · rintro ⟨s, hid, hmem⟩
      rw [hL''_spec] at hmem
      obtain ⟨u, huLen, hVu⟩ := hmem
      simp only [encBits, Function.Embedding.refl_apply] at huLen
      have hp''le : p''.eval ((M₁ (x, List.ofFn s)).1 0).length ≤ WPoly.eval x.length := by
        simpa [WPoly, Polynomial.eval_comp] using poly_eval_mono p'' (hquery_len x s)
      let ew : List Bool := List.ofFn s ++ u ++
        List.replicate (WPoly.eval x.length - p''.eval ((M₁ (x, List.ofFn s)).1 0).length) false
      refine ⟨ew, ?_, ?_⟩
      · simp only [ew, List.length_append, List.length_ofFn, List.length_replicate, huLen]
        omega
      · have hlen_s : (List.ofFn s).length = r.eval x.length := List.length_ofFn
        have htake : ew.take (r.eval x.length) = List.ofFn s := by
          simp only [ew, List.append_assoc,
            List.take_append_of_le_length (by omega : r.eval x.length ≤ (List.ofFn s).length),
            List.take_of_length_le (by omega : (List.ofFn s).length ≤ r.eval x.length)]
        have hdrop : ew.drop (r.eval x.length) = u ++
            List.replicate (WPoly.eval x.length - p''.eval ((M₁ (x, List.ofFn s)).1 0).length)
              false := by
          simp only [ew, List.append_assoc,
            List.drop_append_of_le_length (by omega : r.eval x.length ≤ (List.ofFn s).length),
            List.drop_of_length_le (by omega : (List.ofFn s).length ≤ r.eval x.length),
            List.nil_append]
        have hwtake :
            (ew.drop (r.eval x.length)).take (p''.eval ((M₁ (x, List.ofFn s)).1 0).length) = u := by
          rw [hdrop, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
        exact (hhit_iff x ew).mpr ⟨by rwa [htake], by rw [htake, hwtake]; exact hVu⟩
  have hhit_sound : ∀ (x : List Bool) (ew : List Bool),
      ew.length = EPoly.eval x.length → hit (x, ew) = true → x ∈ L := by
    intro x ew hew hht
    obtain ⟨s, hid, hw_in⟩ := (hexistsId_iff x).mp ⟨ew, hew, hht⟩
    by_contra hxNot
    have h0 := (hdec x).1 hxNot s
    rw [evalQueryPlan_elimConstPlanBool_eq L'] at h0
    change (if (M₁ (x, List.ofFn s)).2 (fun _ => true) then decide ((M₁ (x, List.ofFn s)).1 0 ∈ L'')
      else !(decide ((M₁ (x, List.ofFn s)).1 0 ∈ L''))) = false at h0
    simp only [hid, ↓reduceIte, decide_eq_false_iff_not] at h0
    exact h0 hw_in
  -- Define boosted 1-query algorithm `MNew`
  let mPoly : Polynomial ℕ := Polynomial.X ^ c * (EPoly + Polynomial.C 6)
  let tPoly : Polynomial ℕ := EPoly + Polynomial.C 2
  let rNew : Polynomial ℕ := (EPoly + tPoly) + mPoly * r
  let mkPairs : List Bool × List Bool → List (List Bool × List Bool) := fun p =>
    let n := p.1.length
    let E := EPoly.eval n
    let tn := tPoly.eval n
    (BitString.listRows (mPoly.eval n) (r.eval n) (p.2.drop (E + tn))).map (fun s => (p.1, s))
  let postPlan : (List Bool × List Bool) × (Bool × List (QueryPlan 1 Bool)) → QueryPlan 1 Bool :=
    fun ⟨p, ⟨h, plans⟩⟩ =>
      let n := p.1.length
      let E := EPoly.eval n
      let tn := tPoly.eval n
      if h then
        (fun _ => [], fun _ => true)
      else if dyadicBiasTest ((p.2.drop E).take tn) then
        (fun _ => false :: p.1, fun ans => ans 0)
      else
        let zsNeg := (plans.filter fun pl => !(pl.2 (fun _ => true))).map fun pl => pl.1 0
        (fun _ => true :: encThresholdQuery (zsNeg, zsNeg.length), fun ans => !(ans 0))
  let MNew : List Bool × List Bool → QueryPlan 1 Bool := fun p =>
    postPlan (p, (hit (p.1, p.2.take (EPoly.eval p.1.length)), (mkPairs p).map M₁))
  have hmkPairs : ComputableInPolyTime mkPairs
      (encPair encBits encBits) (encList (encPair encBits encBits)) := by
    have hx := ComputableInPolyTime.fst encBits encBits
    have hn := ComputableInPolyTime.length_bits.comp hx
    have hdrop := ComputableInPolyTime.bitsDropWithInput (ComputableInPolyTime.snd encBits encBits)
      (ComputableInPolyTime.unary_add' ((ComputableInPolyTime.unary_eval EPoly).comp hn)
        ((ComputableInPolyTime.unary_eval tPoly).comp hn))
    exact (computableInPolyTime_mkPairs mPoly r).comp (hx.prod hdrop)
  have hpostPlan : ComputableInPolyTime postPlan
      (encPair (encPair encBits encBits) (encPair encBool (encList (encQueryPlan 1 encBool))))
      (encQueryPlan 1 encBool) := by
    let encIn := encPair (encPair encBits encBits)
      (encPair encBool (encList (encQueryPlan 1 encBool)))
    have hp : ComputableInPolyTime
        (fun z : (List Bool × List Bool) × (Bool × List (QueryPlan 1 Bool)) => z.1)
        encIn (encPair encBits encBits) := ComputableInPolyTime.fst _ _
    have hx := (ComputableInPolyTime.fst encBits encBits).comp hp
    have hc := (ComputableInPolyTime.snd encBits encBits).comp hp
    have hh : ComputableInPolyTime
        (fun z : (List Bool × List Bool) × (Bool × List (QueryPlan 1 Bool)) => z.2.1)
        encIn encBool := (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
    have hplans : ComputableInPolyTime
        (fun z : (List Bool × List Bool) × (Bool × List (QueryPlan 1 Bool)) => z.2.2)
        encIn (encList (encQueryPlan 1 encBool)) :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
    have hn := ComputableInPolyTime.length_bits.comp hx
    have hu := ComputableInPolyTime.bitsTakeWithInput
      (ComputableInPolyTime.bitsDropWithInput hc ((ComputableInPolyTime.unary_eval EPoly).comp hn))
      ((ComputableInPolyTime.unary_eval tPoly).comp hn)
    have hbias := computableInPolyTime_dyadicBiasTest.comp hu
    have hzsNeg := computableInPolyTime_extractNegQueries.comp hplans
    have hbr1 : ComputableInPolyTime
        (fun _ : (List Bool × List Bool) × (Bool × List (QueryPlan 1 Bool)) =>
          ((fun _ : Fin 1 => ([] : List Bool)), fun _ : Fin 1 → Bool => true))
        encIn (encQueryPlan 1 encBool) := ComputableInPolyTime.const _
    have hbr2 : ComputableInPolyTime
        (fun z : (List Bool × List Bool) × (Bool × List (QueryPlan 1 Bool)) =>
          ((fun _ : Fin 1 => false :: z.1.1), fun ans : Fin 1 → Bool => ans 0))
        encIn (encQueryPlan 1 encBool) :=
      (ComputableInPolyTime.pi fun _ =>
        ComputableInPolyTime.bitsAppend (ComputableInPolyTime.const [false]) hx).prod
        (ComputableInPolyTime.const _)
    have hbr3 : ComputableInPolyTime
        (fun z : (List Bool × List Bool) × (Bool × List (QueryPlan 1 Bool)) =>
          let zsNeg := (z.2.2.filter fun pl => !(pl.2 (fun _ => true))).map fun pl => pl.1 0
          ((fun _ : Fin 1 => true :: encThresholdQuery (zsNeg, zsNeg.length)),
            fun ans : Fin 1 → Bool => !(ans 0)))
        encIn (encQueryPlan 1 encBool) := by
      refine (ComputableInPolyTime.pi fun _ => ?_).prod (ComputableInPolyTime.const _)
      have hq := (ComputableInPolyTime.of_eq (encIn := encThresholdQuery) (encOut := encBits)
        fun _ => rfl).comp (hzsNeg.prod ((ComputableInPolyTime.length_list encBits).comp hzsNeg))
      exact ComputableInPolyTime.bitsAppend (ComputableInPolyTime.const [true]) hq
    exact ComputableInPolyTime.ite' hh hbr1 (ComputableInPolyTime.ite' hbias hbr2 hbr3)
  have hMNew : ComputableInPolyTimeWithOracle A MNew (encPair encBits encBits)
      (encQueryPlan 1 encBool) := by
    have hhit_run : ComputableInPolyTimeWithOracle A
        (fun p : List Bool × List Bool => hit (p.1, p.2.take (EPoly.eval p.1.length)))
        (encPair encBits encBits) encBool := by
      have hx : ComputableInPolyTime (fun p : List Bool × List Bool => p.1)
          (encPair encBits encBits) encBits := ComputableInPolyTime.fst _ _
      have hE := (ComputableInPolyTime.unary_eval EPoly).comp
        (ComputableInPolyTime.length_bits.comp hx)
      exact hhit.preprocess (hx.prod (ComputableInPolyTime.bitsTakeWithInput
        (ComputableInPolyTime.snd _ _) hE))
    have hmap : ComputableInPolyTimeWithOracle A (fun p => (mkPairs p).map M₁)
        (encPair encBits encBits) (encList (encQueryPlan 1 encBool)) :=
      ComputableInPolyTimeWithOracle.mapListWithInput ([], [])
        (fun _ => [], fun _ => false) hmkPairs (hM₁.preprocess (ComputableInPolyTime.snd _ _))
    exact (hhit_run.prod hmap).map_with (g := fun p res => postPlan (p, res)) hpostPlan
  refine ⟨rNew, MNew, L_ora, hMNew, hL_ora, fun x hxlen => ?_⟩
  let n := x.length
  let E := EPoly.eval n
  let tn := tPoly.eval n
  let m := mPoly.eval n
  let rn := r.eval n
  have hn2 : 2 ≤ n := le_trans (le_max_right N₀ 2) hxlen
  have hnN₀ : N₀ ≤ n := le_trans (le_max_left N₀ 2) hxlen
  have htn_eq : tn = E + 2 := by simp [tn, tPoly, E]
  have hm_eq : m = n ^ c * (E + 6) := by simp [m, mPoly, E]
  have hrNew_eq : rNew.eval n = (E + (E + 2)) + m * rn := by
    simp [rNew, E, tPoly, m, rn]
  have he_n : E + 4 ≤ n ^ e := by
    have := he n hn2
    simpa [E] using this
  -- Characterize evaluation on split coins `(ew, u, samp)`
  have heval_split : ∀ (ew : BitString E) (u : BitString (E + 2)) (samp : BitString (m * rn)),
      let coins := Fin.append (Fin.append ew u) samp
      let g : Fin m → QueryPlan 1 Bool := fun i => M₁ (x, List.ofFn (BitString.block samp i))
      evalQueryPlan L_ora (MNew (x, List.ofFn coins)) =
        if hit (x, List.ofFn ew) then true
        else if dyadicBiasTest (List.ofFn u) then decide (x ∈ L_existsId)
        else decide (∃ i : Fin m, (g i).2 (fun _ => true) = false ∧ (g i).1 0 ∉ L'') := by
    intro ew u samp
    have htakeE : (List.ofFn (Fin.append (Fin.append ew u) samp)).take E = List.ofFn ew := by
      rw [List.ofFn_fin_append, List.ofFn_fin_append, List.append_assoc,
        List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
    have hdropE_take : ((List.ofFn (Fin.append (Fin.append ew u) samp)).drop E).take tn =
        List.ofFn u := by
      rw [htn_eq, List.ofFn_fin_append, List.ofFn_fin_append, List.append_assoc,
        List.drop_append_of_le_length (by simp), List.drop_of_length_le (by simp), List.nil_append,
        List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
    have hdropEt : (List.ofFn (Fin.append (Fin.append ew u) samp)).drop (E + tn) =
        List.ofFn samp := by
      rw [htn_eq, drop_ofFn_fin_append]
    have hplans : (mkPairs (x, List.ofFn (Fin.append (Fin.append ew u) samp))).map M₁ =
        List.ofFn (fun i : Fin m => M₁ (x, List.ofFn (BitString.block samp i))) := by
      simp only [mkPairs, n, E, tn, m, rn, hdropEt, BitString.listRows_ofFn, List.map_ofFn,
        Function.comp_def]
    simp only [MNew, postPlan, n, E, tn, htakeE, hdropE_take, hplans]
    cases hht : hit (x, List.ofFn ew)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases hbi : dyadicBiasTest (List.ofFn u)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [evalQueryPlan_eq L_ora]
        let g : Fin m → QueryPlan 1 Bool := fun i => M₁ (x, List.ofFn (BitString.block samp i))
        let zsNeg := ((List.ofFn g).filter fun pl => !(pl.2 (fun _ => true))).map fun pl => pl.1 0
        change (!decide ((true :: encThresholdQuery (zsNeg, zsNeg.length)) ∈ L_ora)) = _
        rw [Bool.eq_iff_iff, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
        simp only [L_ora, mem_taggedUnionNP_true, encThresholdQuery_mem_thresholdNPBits]
        constructor
        · intro hnot
          have hex : ∃ z ∈ zsNeg, z ∉ L'' := by
            by_contra hall; push Not at hall
            apply hnot
            rw [Finset.filter_true_of_mem fun j _ => hall _ (List.getElem_mem j.isLt),
              Finset.card_univ, Fintype.card_fin]
          obtain ⟨z, hz, hzL⟩ := hex
          simp only [zsNeg, List.mem_map, List.mem_filter, List.mem_ofFn, Bool.not_eq_true'] at hz
          obtain ⟨pl, ⟨⟨i, rfl⟩, hneg⟩, rfl⟩ := hz
          exact ⟨i, hneg, hzL⟩
        · rintro ⟨i, hneg, hzL⟩ hle
          have hzmem : (g i).1 0 ∈ zsNeg := by
            simp only [zsNeg, List.mem_map, List.mem_filter, List.mem_ofFn, Bool.not_eq_true']
            exact ⟨g i, ⟨⟨i, rfl⟩, hneg⟩, rfl⟩
          obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.mp hzmem
          have hsub : (Finset.univ.filter fun idx : Fin zsNeg.length => zsNeg[idx] ∈ L'') ⊆
              Finset.univ.erase ⟨j, hj⟩ := by
            intro idx hidx
            simp only [Finset.mem_erase, Finset.mem_univ, and_true]
            intro heq
            have hmem := (Finset.mem_filter.mp hidx).2
            rw [heq] at hmem
            exact hzL (hj_eq ▸ hmem)
          have hlt := (Finset.card_le_card hsub).trans_eq (by
            rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin])
          omega
      · simp only [↓reduceIte]
        rw [evalQueryPlan_eq L_ora]
        change decide ((false :: x) ∈ L_ora) = _
        simp [L_ora]
    · simp only [↓reduceIte, evalQueryPlan_const]
  refine ⟨fun hxNot s => ?_, fun hxMem => ?_⟩
  · -- Zero false positives (`x ∉ L`)
    let s' : BitString ((E + (E + 2)) + m * rn) := fun i => s (Fin.cast hrNew_eq.symm i)
    let ew : BitString E := fun i => s' (Fin.castAdd (m * rn) (Fin.castAdd (E + 2) i))
    let u : BitString (E + 2) := fun j => s' (Fin.castAdd (m * rn) (Fin.natAdd E j))
    let samp : BitString (m * rn) := fun k => s' (Fin.natAdd (E + (E + 2)) k)
    have hsapp : Fin.append (Fin.append ew u) samp = s' := by
      funext i
      refine Fin.addCases (fun a => ?_) (fun b => ?_) i
      · refine Fin.addCases (fun c => ?_) (fun d => ?_) a
        · simp [Fin.append_left, ew]
        · simp [Fin.append_left, Fin.append_right, u]
      · simp [Fin.append_right, samp]
    have hs_eq : List.ofFn s = List.ofFn (Fin.append (Fin.append ew u) samp) := by
      rw [hsapp]
      apply List.ext_getElem (by simp only [List.length_ofFn]; exact hrNew_eq)
      intro i _ _; simp [s']
    rw [hs_eq, heval_split ew u samp]
    have hhtF : hit (x, List.ofFn ew) = false := by
      by_contra hne
      have htr : hit (x, List.ofFn ew) = true := Bool.eq_true_of_not_eq_false hne
      exact hxNot (hhit_sound x (List.ofFn ew) (by simp only [List.length_ofFn]; rfl) htr)
    have hexF : x ∉ L_existsId := fun ⟨ew', hew', htr⟩ => hxNot (hhit_sound x ew' hew' htr)
    have hnegF : ¬ ∃ i : Fin m,
        (M₁ (x, List.ofFn (BitString.block samp i))).2 (fun _ => true) = false ∧
        (M₁ (x, List.ofFn (BitString.block samp i))).1 0 ∉ L'' := by
      rintro ⟨i, hneg, hzL⟩
      have h0 := (hdec x).1 hxNot (BitString.block samp i)
      rw [evalQueryPlan_elimConstPlanBool_eq L'] at h0
      change (if (M₁ (x, List.ofFn (BitString.block samp i))).2 (fun _ => true)
        then decide ((M₁ (x, List.ofFn (BitString.block samp i))).1 0 ∈ L'')
        else !(decide ((M₁ (x, List.ofFn (BitString.block samp i))).1 0 ∈ L''))) = false at h0
      simp [hneg, hzL] at h0
    simp only [hhtF, Bool.false_eq_true, ↓reduceIte, hexF, hnegF, decide_false]
    split_ifs <;> rfl
  · -- Completeness (`x ∈ L`, `n ≥ max N₀ 2`): split on `x ∈ L_existsId`
    let goodCnt (ew : BitString E) (u : BitString (E + 2)) : ℕ :=
      (Finset.univ.filter fun samp : BitString (m * rn) =>
        evalQueryPlan L_ora
          (MNew (x, List.ofFn (Fin.append (Fin.append ew u) samp))) = true).card
    have hacc_sum : acceptCount (fun p => evalQueryPlan L_ora (MNew p)) x (rNew.eval n) =
        ∑ ew : BitString E, ∑ u : BitString (E + 2), goodCnt ew u := by
      rw [acceptCount, card_filter_bitString_cast hrNew_eq
        (fun bs => evalQueryPlan L_ora (MNew (x, bs)) = true)]
      have h1 := card_filter_bitString_add (E + (E + 2)) (m * rn)
        (fun a samp => evalQueryPlan L_ora (MNew (x, List.ofFn (Fin.append a samp))) = true)
      have h1_eq : (Finset.univ.filter fun s : BitString ((E + (E + 2)) + m * rn) =>
          evalQueryPlan L_ora (MNew (x, List.ofFn s)) = true).card =
          ∑ a : BitString (E + (E + 2)), (Finset.univ.filter fun samp : BitString (m * rn) =>
            evalQueryPlan L_ora (MNew (x, List.ofFn (Fin.append a samp))) = true).card := by
        refine Eq.trans ?_ h1
        congr 1; ext s
        have hsf : Fin.append (fun i => s (Fin.castAdd (m * rn) i))
            (fun j => s (Fin.natAdd (E + (E + 2)) j)) = s := by
          funext i; refine Fin.addCases (fun _ => by simp [Fin.append_left])
            (fun _ => by simp [Fin.append_right]) i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hsf]
      rw [h1_eq]
      let eSplit : BitString (E + (E + 2)) ≃ BitString E × BitString (E + 2) :=
        { toFun := fun a => (fun i => a (Fin.castAdd (E + 2) i), fun j => a (Fin.natAdd E j))
          invFun := fun p => Fin.append p.1 p.2
          left_inv := fun a => funext fun i => Fin.addCases
            (fun _ => by simp [Fin.append_left]) (fun _ => by simp [Fin.append_right]) i
          right_inv := fun ⟨ew, u⟩ => by ext i <;> simp [Fin.append_left, Fin.append_right] }
      rw [Fintype.sum_equiv eSplit _ (fun p => goodCnt p.1 p.2)
        (fun a => by
          have : Fin.append (eSplit a).1 (eSplit a).2 = a := eSplit.left_inv a
          simp only [goodCnt, this]), Fintype.sum_prod_type]
    have hpow_ne : ((2 : ℝ) ^ (n ^ e + 1))⁻¹ ≤ ((2 : ℝ) ^ (E + 3))⁻¹ := by
      refine inv_anti₀ (by positivity) ?_
      exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : E + 3 ≤ n ^ e + 1)
    rw [show x.length = n from rfl, hacc_sum, hrNew_eq]
    by_cases hEx : x ∈ L_existsId
    · -- Case 1: `x ∈ L_existsId` (witness-guessing succeeds with prob `≥ 2^{-E}`)
      have hExMem : x ∈ L_existsId := hEx
      obtain ⟨ew0, hew0Len, hht0⟩ := hEx
      change ew0.length = E at hew0Len
      let ewStar : BitString E := fun i => ew0[i]'(by omega)
      have hewStar : hit (x, List.ofFn ewStar) = true := by
        have : List.ofFn ewStar = ew0 :=
          List.ext_getElem (by simp only [List.length_ofFn, hew0Len]) fun i _ _ => by simp [ewStar]
        rwa [this]
      let Hset := Finset.univ.filter fun ew : BitString E => hit (x, List.ofFn ew) = true
      have hH_pos : 1 ≤ Hset.card := Finset.card_pos.mpr ⟨ewStar, by simp [Hset, hewStar]⟩
      have hH_le : Hset.card ≤ 2 ^ E := by
        simpa [Fintype.card_bool, Fintype.card_fin] using Finset.card_filter_le
          (Finset.univ : Finset (BitString E)) (fun ew => hit (x, List.ofFn ew) = true)
      have hterm_hit : ∀ ew ∈ Hset, ∑ u : BitString (E + 2), goodCnt ew u =
          2 ^ (E + 2) * 2 ^ (m * rn) := by
        intro ew hew
        have hht := (Finset.mem_filter.mp hew).2
        have h1 : ∀ u : BitString (E + 2), goodCnt ew u = 2 ^ (m * rn) := by
          intro u
          dsimp only [goodCnt]
          have : (Finset.univ.filter fun samp : BitString (m * rn) =>
              evalQueryPlan L_ora
                (MNew (x, List.ofFn (Fin.append (Fin.append ew u) samp))) = true) =
              Finset.univ := by
            ext samp
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
            rw [heval_split ew u samp, hht]; simp
          rw [this, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
        simp [h1, Fintype.card_bool, Fintype.card_fin]
      have hterm_miss : ∀ ew : BitString E, ew ∉ Hset →
          (2 ^ (E + 1) - 1) * 2 ^ (m * rn) ≤ ∑ u : BitString (E + 2), goodCnt ew u := by
        intro ew hew
        have hht : hit (x, List.ofFn ew) = false := by
          have : ¬ hit (x, List.ofFn ew) = true := by simpa [Hset] using hew
          exact Bool.eq_false_iff.mpr this
        let Ugood := Finset.univ.filter fun u : BitString (E + 2) =>
          dyadicBiasTest (List.ofFn u) = true
        calc (2 ^ (E + 1) - 1) * 2 ^ (m * rn)
            = Ugood.card * 2 ^ (m * rn) := by rw [card_filter_dyadicBiasTest E]
          _ = ∑ _ ∈ Ugood, 2 ^ (m * rn) := by rw [Finset.sum_const, smul_eq_mul]
          _ = ∑ u ∈ Ugood, goodCnt ew u := by
              refine Finset.sum_congr rfl fun u hu => ?_
              have hbi := (Finset.mem_filter.mp hu).2
              dsimp only [goodCnt]
              have : (Finset.univ.filter fun samp : BitString (m * rn) =>
                  evalQueryPlan L_ora
                    (MNew (x, List.ofFn (Fin.append (Fin.append ew u) samp))) = true) =
                  Finset.univ := by
                ext samp
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
                rw [heval_split ew u samp, hht, hbi]; simp [hExMem]
              rw [this, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
          _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      have hnat_ge :
          (Hset.card * 2 ^ (E + 2) + (2 ^ E - Hset.card) * (2 ^ (E + 1) - 1)) * 2 ^ (m * rn) ≤
          ∑ ew : BitString E, ∑ u : BitString (E + 2), goodCnt ew u := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun ew => ew ∈ Hset)]
        have hpart1 : ∑ ew ∈ Finset.univ.filter (fun ew : BitString E => ew ∈ Hset),
            ∑ u : BitString (E + 2), goodCnt ew u = Hset.card * (2 ^ (E + 2) * 2 ^ (m * rn)) := by
          rw [Finset.sum_congr rfl fun ew hew => hterm_hit ew (Finset.mem_filter.mp hew).2,
            Finset.sum_const, smul_eq_mul, Finset.filter_mem_eq_inter, Finset.univ_inter]
        have hpart2 : (2 ^ E - Hset.card) * ((2 ^ (E + 1) - 1) * 2 ^ (m * rn)) ≤
            ∑ ew ∈ Finset.univ.filter (fun ew : BitString E => ew ∉ Hset),
              ∑ u : BitString (E + 2), goodCnt ew u := by
          have hcard_c : (Finset.univ.filter fun ew : BitString E => ew ∉ Hset).card =
              2 ^ E - Hset.card := by
            have h := Finset.card_filter_add_card_filter_not
              (s := (Finset.univ : Finset (BitString E))) (fun ew => ew ∈ Hset)
            rw [Finset.filter_mem_eq_inter, Finset.univ_inter] at h
            simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h
            omega
          calc (2 ^ E - Hset.card) * ((2 ^ (E + 1) - 1) * 2 ^ (m * rn))
              = ∑ _ ∈ Finset.univ.filter (fun ew : BitString E => ew ∉ Hset),
                  ((2 ^ (E + 1) - 1) * 2 ^ (m * rn)) := by
                  rw [Finset.sum_const, smul_eq_mul, hcard_c]
            _ ≤ _ := Finset.sum_le_sum fun ew hew => hterm_miss ew (Finset.mem_filter.mp hew).2
        have hlhs_eq :
            (Hset.card * 2 ^ (E + 2) + (2 ^ E - Hset.card) * (2 ^ (E + 1) - 1)) * 2 ^ (m * rn) =
            Hset.card * (2 ^ (E + 2) * 2 ^ (m * rn)) +
            (2 ^ E - Hset.card) * ((2 ^ (E + 1) - 1) * 2 ^ (m * rn)) := by ring
        rw [hlhs_eq, hpart1]
        exact Nat.add_le_add_left hpart2 _
      have h1le2 : 1 ≤ 2 ^ (E + 1) := Nat.one_le_pow _ _ (by decide)
      have hcast_ge : ((Hset.card : ℝ) * (2 : ℝ) ^ (E + 2) +
            ((2 : ℝ) ^ E - (Hset.card : ℝ)) * ((2 : ℝ) ^ (E + 1) - 1)) * (2 : ℝ) ^ (m * rn) ≤
          ((∑ ew : BitString E, ∑ u : BitString (E + 2), goodCnt ew u : ℕ) : ℝ) := by
        have h := Nat.cast_le (α := ℝ).mpr hnat_ge
        simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_sub hH_le, Nat.cast_sub h1le2,
          Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using h
      have hcore : ((1 : ℝ) / 2 + ((2 : ℝ) ^ (E + 3))⁻¹) * (2 : ℝ) ^ (E + (E + 2)) ≤
          (Hset.card : ℝ) * (2 : ℝ) ^ (E + 2) +
            ((2 : ℝ) ^ E - (Hset.card : ℝ)) * ((2 : ℝ) ^ (E + 1) - 1) := by
        have hH1 : (1 : ℝ) ≤ (Hset.card : ℝ) := by exact_mod_cast hH_pos
        have h2E2 : (2 : ℝ) ^ (E + 2) = 2 * (2 : ℝ) ^ (E + 1) := by rw [pow_succ']
        have h2E1 : (2 : ℝ) ^ (E + 1) = 2 * (2 : ℝ) ^ E := by rw [pow_succ']
        have h2E3 : (2 : ℝ) ^ (E + 3) = 8 * (2 : ℝ) ^ E := by rw [pow_add]; norm_num; ring
        have h2pos : (0 : ℝ) < (2 : ℝ) ^ E := by positivity
        have hpow_tot : (2 : ℝ) ^ (E + (E + 2)) = 4 * (2 : ℝ) ^ E * (2 : ℝ) ^ E := by
          rw [pow_add, pow_add]; norm_num; ring
        rw [hpow_tot, h2E3, h2E2, h2E1]
        have hlhs : (1 / 2 + (8 * (2 : ℝ) ^ E)⁻¹) * (4 * (2 : ℝ) ^ E * (2 : ℝ) ^ E) =
            2 * (2 : ℝ) ^ E * (2 : ℝ) ^ E + (1 / 2) * (2 : ℝ) ^ E := by field_simp; ring
        rw [hlhs]
        nlinarith [hH1, h2pos]
      have hstep : (1 / 2 + ((2 : ℝ) ^ (n ^ e + 1))⁻¹) * (2 : ℝ) ^ (E + (E + 2) + m * rn) ≤
          ((Hset.card : ℝ) * (2 : ℝ) ^ (E + 2) +
            ((2 : ℝ) ^ E - (Hset.card : ℝ)) * ((2 : ℝ) ^ (E + 1) - 1)) * (2 : ℝ) ^ (m * rn) := by
        rw [pow_add (2 : ℝ) (E + (E + 2)) (m * rn), ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have hmon := mul_le_mul_of_nonneg_right (add_le_add (le_refl (1 / 2 : ℝ)) hpow_ne)
          (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (E + (E + 2)))
        exact hmon.trans hcore
      exact hstep.trans hcast_ge
    · -- Case 2: `x ∉ L_existsId` (all accepting seeds of `M` are `neg`; sampling succeeds w.h.p.)
      have hht_all_false : ∀ ew : BitString E, hit (x, List.ofFn ew) = false := by
        intro ew
        by_contra hne
        have htr : hit (x, List.ofFn ew) = true := Bool.eq_true_of_not_eq_false hne
        exact hEx ⟨List.ofFn ew, by simp only [List.length_ofFn]; rfl, htr⟩
      let P : BitString rn → Prop := fun s =>
        (M₁ (x, List.ofFn s)).2 (fun _ => true) = false ∧ (M₁ (x, List.ofFn s)).1 0 ∉ L''
      have hP_iff : ∀ s : BitString rn, P s ↔ evalQueryPlan L' (M (x, List.ofFn s)) = true := by
        intro s
        rw [evalQueryPlan_elimConstPlanBool_eq L']
        change P s ↔ (if (M₁ (x, List.ofFn s)).2 (fun _ => true)
          then decide ((M₁ (x, List.ofFn s)).1 0 ∈ L'')
          else !(decide ((M₁ (x, List.ofFn s)).1 0 ∈ L''))) = true
        cases hid : (M₁ (x, List.ofFn s)).2 (fun _ => true)
        · simp [P, hid]
        · simp only [P, hid, Bool.true_eq_false, false_and, ↓reduceIte, decide_eq_true_eq,
            false_iff]
          intro hmem
          exact hEx ((hexistsId_iff x).mpr ⟨s, hid, hmem⟩)
      have hp : ((n : ℝ) ^ c)⁻¹ * (2 : ℝ) ^ rn ≤ ((Finset.univ.filter P).card : ℝ) := by
        have hd := (hdec x).2 hxMem
        have hnotlt : ¬ n < N₀ := by omega
        simp only [n, hnotlt, ↓reduceIte, zero_add, acceptCount] at hd
        have hceq : (Finset.univ.filter P).card =
            (Finset.univ.filter fun s : BitString rn =>
              evalQueryPlan L' (M (x, List.ofFn s)) = true).card := by
          congr 1; ext s; simp [hP_iff s]
        rw [hceq]; exact hd
      have hfail := card_filter_block_all_not_le m rn P hp
      have hexp_le : Real.exp (-((n : ℝ) ^ c)⁻¹ * (m : ℝ)) ≤ ((2 : ℝ) ^ (E + 6))⁻¹ := by
        have hmR : (m : ℝ) = (n : ℝ) ^ c * ((E : ℝ) + 6) := by
          have : (m : ℝ) = ((n ^ c * (E + 6) : ℕ) : ℝ) := by exact_mod_cast hm_eq
          push_cast at this; exact this
        have hn_ne : (n : ℝ) ^ c ≠ 0 := by
          have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
          positivity
        have harg : -((n : ℝ) ^ c)⁻¹ * (m : ℝ) = -((E + 6 : ℕ) : ℝ) := by
          rw [hmR]; push_cast; field_simp
        rw [harg]; exact exp_neg_le_two_pow_inv (E + 6)
      let Sgood := Finset.univ.filter fun samp : BitString (m * rn) =>
        ∃ i : Fin m, P (BitString.block samp i)
      have hSgood_ge : (2 : ℝ) ^ (m * rn) * (1 - ((2 : ℝ) ^ (E + 6))⁻¹) ≤ (Sgood.card : ℝ) := by
        have hfail_le : ((Finset.univ.filter fun samp : BitString (m * rn) =>
            ∀ i : Fin m, ¬ P (BitString.block samp i)).card : ℝ) ≤
            (2 : ℝ) ^ (m * rn) * ((2 : ℝ) ^ (E + 6))⁻¹ :=
          hfail.trans (mul_le_mul_of_nonneg_left hexp_le (by positivity))
        have hcompl := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (BitString (m * rn))))
          (fun samp => ∃ i : Fin m, P (BitString.block samp i))
        have hcomplR : (Sgood.card : ℝ) +
            ((Finset.univ.filter fun samp : BitString (m * rn) =>
              ∀ i : Fin m, ¬ P (BitString.block samp i)).card : ℝ) = (2 : ℝ) ^ (m * rn) := by
          have htot : (Finset.univ : Finset (BitString (m * rn))).card = 2 ^ (m * rn) := by
            simp [Fintype.card_bool, Fintype.card_fin]
          rw [htot] at hcompl; push Not at hcompl; exact_mod_cast hcompl
        linarith
      have hsum_ge : 2 ^ E * (2 ^ (E + 1) + 1) * Sgood.card ≤
          ∑ ew : BitString E, ∑ u : BitString (E + 2), goodCnt ew u := by
        let Ufalse := Finset.univ.filter fun u : BitString (E + 2) =>
          dyadicBiasTest (List.ofFn u) = false
        have hinner : ∀ ew : BitString E, (2 ^ (E + 1) + 1) * Sgood.card ≤
            ∑ u : BitString (E + 2), goodCnt ew u := by
          intro ew
          calc (2 ^ (E + 1) + 1) * Sgood.card
              = Ufalse.card * Sgood.card := by rw [card_filter_dyadicBiasTest_false E]
            _ = ∑ _ ∈ Ufalse, Sgood.card := by rw [Finset.sum_const, smul_eq_mul]
            _ ≤ ∑ u ∈ Ufalse, goodCnt ew u := by
                refine Finset.sum_le_sum fun u hu => Finset.card_le_card fun samp hsamp => ?_
                have hbi := (Finset.mem_filter.mp hu).2
                have hsP := (Finset.mem_filter.mp hsamp).2
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, heval_split ew u samp,
                  hht_all_false ew, hbi, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
                exact hsP
            _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
        calc 2 ^ E * (2 ^ (E + 1) + 1) * Sgood.card
            = ∑ _ : BitString E, ((2 ^ (E + 1) + 1) * Sgood.card) := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
                  Fintype.card_fin, smul_eq_mul, mul_assoc]
          _ ≤ _ := Finset.sum_le_sum fun ew _ => hinner ew
      have hcast_ge : (2 : ℝ) ^ E * ((2 : ℝ) ^ (E + 1) + 1) * (Sgood.card : ℝ) ≤
          ((∑ ew : BitString E, ∑ u : BitString (E + 2), goodCnt ew u : ℕ) : ℝ) := by
        have h := Nat.cast_le (α := ℝ).mpr hsum_ge
        simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using h
      have hmul := mul_le_mul_of_nonneg_left hSgood_ge
        (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ E * ((2 : ℝ) ^ (E + 1) + 1))
      have hcore : (1 / 2 + ((2 : ℝ) ^ (E + 3))⁻¹) * (2 : ℝ) ^ (E + (E + 2) + m * rn) ≤
          (2 : ℝ) ^ E * ((2 : ℝ) ^ (E + 1) + 1) *
            ((2 : ℝ) ^ (m * rn) * (1 - ((2 : ℝ) ^ (E + 6))⁻¹)) := by
        rw [pow_add (2 : ℝ) (E + (E + 2)) (m * rn)]
        have h2mr : (0 : ℝ) ≤ (2 : ℝ) ^ (m * rn) := by positivity
        suffices h : (1 / 2 + ((2 : ℝ) ^ (E + 3))⁻¹) * (2 : ℝ) ^ (E + (E + 2)) ≤
            (2 : ℝ) ^ E * ((2 : ℝ) ^ (E + 1) + 1) * (1 - ((2 : ℝ) ^ (E + 6))⁻¹) by
          have hm := mul_le_mul_of_nonneg_right h h2mr
          linarith only [hm]
        have h2pos : (0 : ℝ) < (2 : ℝ) ^ E := by positivity
        have h2E1 : (2 : ℝ) ^ (E + 1) = 2 * (2 : ℝ) ^ E := by rw [pow_succ']
        have h2E3 : (2 : ℝ) ^ (E + 3) = 8 * (2 : ℝ) ^ E := by rw [pow_add]; norm_num; ring
        have h2E6 : (2 : ℝ) ^ (E + 6) = 64 * (2 : ℝ) ^ E := by rw [pow_add]; norm_num; ring
        have hpow_tot : (2 : ℝ) ^ (E + (E + 2)) = 4 * (2 : ℝ) ^ E * (2 : ℝ) ^ E := by
          rw [pow_add, pow_add]; norm_num; ring
        rw [hpow_tot, h2E1, h2E3, h2E6]
        have hlhs : (1 / 2 + (8 * (2 : ℝ) ^ E)⁻¹) * (4 * (2 : ℝ) ^ E * (2 : ℝ) ^ E) =
            2 * (2 : ℝ) ^ E * (2 : ℝ) ^ E + (1 / 2) * (2 : ℝ) ^ E := by field_simp; ring
        have hrhs : (2 : ℝ) ^ E * (2 * (2 : ℝ) ^ E + 1) * (1 - (64 * (2 : ℝ) ^ E)⁻¹) =
            2 * (2 : ℝ) ^ E * (2 : ℝ) ^ E + (31 / 32) * (2 : ℝ) ^ E - 1 / 64 := by field_simp; ring
        rw [hlhs, hrhs]
        have h1le : (1 : ℝ) ≤ (2 : ℝ) ^ E := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
        linarith only [h1le]
      have hmon := mul_le_mul_of_nonneg_right (add_le_add (le_refl (1 / 2 : ℝ)) hpow_ne)
        (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (E + (E + 2) + m * rn))
      exact (hmon.trans hcore).trans (hmul.trans hcast_ge)

/-- **Theorem 3 (part 3, relativized)**: `RP_{>0}^{NP[1], A} ⊆ RP_{1/2}^{NP[1], A}`. -/
theorem theorem3_rp_gt_zero_half_relativized (A : Set (List Bool)) :
    RPNPAboveWithOracle A 1 0 ⊆ RPNPWithOracle A 1 (fun _ => 1 / 2) := by
  intro L hL
  obtain ⟨e, he⟩ := theorem3_rp_gt_zero_half_boost_relativized A hL
  exact RPNPWithOracle_mono (fun n => by
    have : (0 : ℝ) ≤ ((2 : ℝ) ^ (n ^ e + 1))⁻¹ := by positivity
    linarith) he

/-- **Theorem 3 (part 3, unrelativized)**: `RP_{>0}^{NP[1]} ⊆ RP_{1/2}^{NP[1]}`. -/
theorem theorem3_rp_gt_zero_half : RPNPAbove 1 0 ⊆ RPNP 1 (fun _ => 1 / 2) :=
  theorem3_rp_gt_zero_half_relativized ∅

end Papers.lipics_icalp_2019_96
