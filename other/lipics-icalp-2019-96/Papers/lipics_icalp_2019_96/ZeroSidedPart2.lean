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
import Papers.lipics_icalp_2019_96.Sampling
import Papers.lipics_icalp_2019_96.ZeroSidedInclusions
import CslibFrontier.Computability.Complexity.Classes.Oracle.Closure
import CslibFrontier.Computability.Complexity.Classes.Oracle.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Pi
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Foundations.Data.BitString.List
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Zero-Sided Error Amplification Inclusions: `k ≤ 3` (Theorem 2(ii))

This module formalizes Theorem 2(ii) (Section 4.1.2 of Watson, ICALP 2019):
for integers `1 ≤ q ≤ k ≤ 3`, `ZPP_{>1/(k+1)}^{NP[1], A} ⊆ ZPP_{q/k>}^{NP||[q], A}`.
-/

namespace Papers.lipics_icalp_2019_96

open Cslib Cslib.Complexity Turing.MultiTapeTM

private theorem card_filter_bitString_cast {a b : ℕ} (h : a = b) (P : List Bool → Prop)
    [DecidablePred P] :
    (Finset.univ.filter fun s : BitString a => P (List.ofFn s)).card =
      (Finset.univ.filter fun y : BitString b => P (List.ofFn y)).card := by
  subst h; rfl

private theorem computableInPolyTime_selectP {α : Type} {enc : α ↪ List Bool}
    {k : ℕ} (hk1 : 1 ≤ k) (hk3 : k ≤ 3) {c00 c01 c10 c11 : α → ℕ}
    (hc00 : ComputableInPolyTime c00 enc encUnary)
    (hc01 : ComputableInPolyTime c01 enc encUnary)
    (hc10 : ComputableInPolyTime c10 enc encUnary)
    (hc11 : ComputableInPolyTime c11 enc encUnary) :
    ComputableInPolyTime (fun p => selectP k (c00 p) (c01 p) (c10 p) (c11 p))
      enc (encList (encPair encBool encBool)) := by
  have h0 := ComputableInPolyTime.unary_add' hc00 hc10
  have h1 := ComputableInPolyTime.unary_add' hc01 hc11
  have htot := ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_add' hc00 hc01) hc10) hc11
  have h3_0 := ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 3) h0
  have h3_1 := ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 3) h1
  have hk_cases : k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hk_cases with rfl | rfl | rfl
  · have hres : ComputableInPolyTime _ enc (encList (encPair encBool encBool)) :=
      ComputableInPolyTime.ite' (ComputableInPolyTime.unary_le' h0 h1)
        (ComputableInPolyTime.ite' (ComputableInPolyTime.unary_le' hc01 hc11)
          (ComputableInPolyTime.const [(true, true)])
          (ComputableInPolyTime.const [(false, true)]))
        (ComputableInPolyTime.ite' (ComputableInPolyTime.unary_le' hc00 hc10)
          (ComputableInPolyTime.const [(true, false)])
          (ComputableInPolyTime.const [(false, false)]))
    refine hres.of_enc_eq fun p => congrArg _ ?_
    rw [selectP_one]; simp only [decide_eq_true_eq]; split_ifs <;> rfl
  · have hres : ComputableInPolyTime _ enc (encList (encPair encBool encBool)) :=
      ComputableInPolyTime.ite' (ComputableInPolyTime.unary_le' h3_0 htot)
        (ComputableInPolyTime.const [(false, true), (true, true)])
        (ComputableInPolyTime.ite' (ComputableInPolyTime.unary_le' h3_1 htot)
          (ComputableInPolyTime.const [(false, false), (true, false)])
          (ComputableInPolyTime.ite' (ComputableInPolyTime.unary_le' hc00 hc10)
            (ComputableInPolyTime.ite' (ComputableInPolyTime.unary_le' hc01 hc11)
              (ComputableInPolyTime.const [(true, false), (true, true)])
              (ComputableInPolyTime.const [(true, false), (false, true)]))
            (ComputableInPolyTime.ite' (ComputableInPolyTime.unary_le' hc01 hc11)
              (ComputableInPolyTime.const [(false, false), (true, true)])
              (ComputableInPolyTime.const [(false, false), (false, true)]))))
    refine hres.of_enc_eq fun p => congrArg _ ?_
    rw [selectP_two]; simp only [decide_eq_true_eq]; split_ifs <;> rfl
  · simp only [selectP_three]
    have h00_min := ComputableInPolyTime.ite' (ComputableInPolyTime.unary_le' hc00 hc01)
      (ComputableInPolyTime.ite' (ComputableInPolyTime.unary_le' hc00 hc10)
        (ComputableInPolyTime.unary_le' hc00 hc11) (ComputableInPolyTime.const false))
      (ComputableInPolyTime.const false)
    have h01_min := ComputableInPolyTime.ite' (ComputableInPolyTime.unary_le' hc01 hc10)
      (ComputableInPolyTime.unary_le' hc01 hc11) (ComputableInPolyTime.const false)
    have hres : ComputableInPolyTime _ enc (encList (encPair encBool encBool)) :=
      ComputableInPolyTime.ite' h00_min
        (ComputableInPolyTime.const [(false, true), (true, false), (true, true)])
        (ComputableInPolyTime.ite' h01_min
          (ComputableInPolyTime.const [(false, false), (true, false), (true, true)])
          (ComputableInPolyTime.ite' (ComputableInPolyTime.unary_le' hc10 hc11)
            (ComputableInPolyTime.const [(false, false), (false, true), (true, true)])
            (ComputableInPolyTime.const [(false, false), (false, true), (true, false)])))
    refine hres.of_enc_eq fun p => congrArg _ ?_
    cases decide (c00 p ≤ c01 p) <;> cases decide (c00 p ≤ c10 p) <;>
      cases decide (c00 p ≤ c11 p) <;> cases decide (c01 p ≤ c10 p) <;>
      cases decide (c01 p ≤ c11 p) <;> rfl

private theorem zppPart2_core_arith {q k e : ℕ} (hkpos : 0 < k) (hqk : q ≤ k) (hk3 : k ≤ 3) :
    ((q : ℝ) / (k : ℝ) - ((2 : ℝ) ^ e)⁻¹) * (2 : ℝ) ^ (e + 5) ≤
      (1 - ((2 : ℝ) ^ (e + 4))⁻¹) * ((q : ℝ) / (k : ℝ) * (2 : ℝ) ^ (e + 5) - (k : ℝ)) := by
  have h2tn_eq : (2 : ℝ) ^ (e + 5) = 32 * (2 : ℝ) ^ e := by rw [pow_add]; norm_num; ring
  have h2nd4 : (2 : ℝ) ^ (e + 4) = 16 * (2 : ℝ) ^ e := by rw [pow_add]; norm_num; ring
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ e := by positivity
  have hqk_le : (q : ℝ) / (k : ℝ) ≤ 1 := (div_le_one (Nat.cast_pos.mpr hkpos)).mpr
    (Nat.cast_le.mpr hqk)
  have hqk_nn : (0 : ℝ) ≤ (q : ℝ) / (k : ℝ) := by positivity
  have hk_le : (k : ℝ) ≤ 3 := Nat.cast_le.mpr hk3
  rw [h2tn_eq, h2nd4]
  have hinv1 : ((2 : ℝ) ^ e)⁻¹ * (32 * (2 : ℝ) ^ e) = 32 := by field_simp
  have hinv2 : (16 * (2 : ℝ) ^ e)⁻¹ * (32 * (2 : ℝ) ^ e) = 2 := by field_simp; norm_num
  have hnonneg3 : (0 : ℝ) ≤ (16 * (2 : ℝ) ^ e)⁻¹ * (k : ℝ) := by positivity
  nlinarith only [hinv1, hinv2, hqk_le, hqk_nn, hk_le, hnonneg3, h2pos]

private def zppPart2QueryForAB (plans : List (QueryPlan 1 (Option Bool))) (ab : Bool × Bool) :
    List Bool :=
  let zs := (plans.filter fun pl => !isFullPlanOpt pl && (typeOfPlanOpt pl == ab)).map fun pl =>
    pl.1 0
  if ab.1 then true :: encThresholdQuery (zs, 1)
  else true :: encThresholdQuery (zs, zs.length)

private def zppPart2CntOf (plans : List (QueryPlan 1 (Option Bool))) (ab : Bool × Bool) : ℕ :=
  (plans.filter fun pl => !isFullPlanOpt pl && (typeOfPlanOpt pl == ab)).length

private def zppPart2PostPlan {q k : ℕ} (hq1 : 1 ≤ q) :
    List (QueryPlan 1 (Option Bool)) × Fin k → QueryPlan q (Option Bool) :=
  fun ⟨plans, j⟩ =>
    match plans.find? (fun pl => isFullPlanOpt pl) with
    | some pl =>
      (fun _ => false :: pl.1 0, fun ans => pl.2 (fun _ => ans ⟨0, hq1⟩))
    | none =>
      let P := selectP k (zppPart2CntOf plans (false, false)) (zppPart2CntOf plans (false, true))
        (zppPart2CntOf plans (true, false)) (zppPart2CntOf plans (true, true))
      let Q : Fin q → Bool × Bool := fun i => P.getD ((j.val + i.val) % k) (false, false)
      (fun i => zppPart2QueryForAB plans (Q i),
        fun ans =>
          match (List.finRange q).find? (fun i => ans i == (Q i).1) with
          | some i => some (Q i).2
          | none => none)

private theorem computableInPolyTime_zppPart2PostPlan {q k : ℕ}
    (hq1 : 1 ≤ q) (hqk : q ≤ k) (hk3 : k ≤ 3) :
    ComputableInPolyTime (zppPart2PostPlan (k := k) hq1)
      (encPair (encList (encQueryPlan 1 (encOption encBool))) (encFinite (Fin k)))
      (encQueryPlan q (encOption encBool)) := by
  let encPlans := encList (encQueryPlan 1 (encOption encBool))
  let encIn := encPair encPlans (encFinite (Fin k))
  have hplans : ComputableInPolyTime
      (fun p : List (QueryPlan 1 (Option Bool)) × Fin k => p.1) encIn encPlans :=
    ComputableInPolyTime.fst _ _
  have hj : ComputableInPolyTime
      (fun p : List (QueryPlan 1 (Option Bool)) × Fin k => p.2) encIn (encFinite (Fin k)) :=
    ComputableInPolyTime.snd _ _
  have hfind : ComputableInPolyTime
      (fun p : List (QueryPlan 1 (Option Bool)) × Fin k =>
        p.1.find? (fun pl => isFullPlanOpt pl))
      encIn (encOption (encQueryPlan 1 (encOption encBool))) :=
    ComputableInPolyTime.findWithInput hplans
      (computableInPolyTime_isFullPlanOpt.comp (ComputableInPolyTime.snd _ _))
  have hhasFull : ComputableInPolyTime
      (fun p : List (QueryPlan 1 (Option Bool)) × Fin k =>
        (p.1.find? (fun pl => isFullPlanOpt pl)).isSome) encIn encBool :=
    ComputableInPolyTime.optionIsSome hfind
  let dfltPlan : QueryPlan 1 (Option Bool) := (fun _ => [], fun _ => none)
  have hfullPlan : ComputableInPolyTime
      (fun p : List (QueryPlan 1 (Option Bool)) × Fin k =>
        (p.1.find? (fun pl => isFullPlanOpt pl)).getD dfltPlan)
      encIn (encQueryPlan 1 (encOption encBool)) :=
    ComputableInPolyTime.optionGetDWithInput hfind (ComputableInPolyTime.const dfltPlan)
  have hbrFull : ComputableInPolyTime
      (fun p : List (QueryPlan 1 (Option Bool)) × Fin k =>
        let pl := (p.1.find? (fun pl => isFullPlanOpt pl)).getD dfltPlan
        ((fun _ : Fin q => false :: pl.1 0),
          fun ans : Fin q → Bool => pl.2 (fun _ => ans ⟨0, hq1⟩)))
      encIn (encQueryPlan q (encOption encBool)) := by
    refine (ComputableInPolyTime.pi fun _ => ?_).prod (ComputableInPolyTime.pi fun ans => ?_)
    · have hq0 : ComputableInPolyTime
          (fun p : List (QueryPlan 1 (Option Bool)) × Fin k =>
            ((p.1.find? (fun pl => isFullPlanOpt pl)).getD dfltPlan).1 0) encIn encBits :=
        ((ComputableInPolyTime.pi_apply encBits 0).comp (ComputableInPolyTime.fst _ _)).comp
          hfullPlan
      exact ComputableInPolyTime.bitsAppend (ComputableInPolyTime.const [false]) hq0
    · exact ((ComputableInPolyTime.pi_apply (encOption encBool) (fun _ => ans ⟨0, hq1⟩)).comp
        (ComputableInPolyTime.snd _ _)).comp hfullPlan
  have hqAB : ∀ ab : Bool × Bool, ComputableInPolyTime
      (fun p : List (QueryPlan 1 (Option Bool)) × Fin k => zppPart2QueryForAB p.1 ab)
      encIn encBits := by
    intro ab
    have hzs := (computableInPolyTime_extractABQueries ab).comp hplans
    cases ha : ab.1
    · have hq := (ComputableInPolyTime.of_eq (encIn := encThresholdQuery) (encOut := encBits)
        fun _ => rfl).comp (hzs.prod ((ComputableInPolyTime.length_list encBits).comp hzs))
      simpa [zppPart2QueryForAB, ha] using
        ComputableInPolyTime.bitsAppend (ComputableInPolyTime.const [true]) hq
    · have hq := (ComputableInPolyTime.of_eq (encIn := encThresholdQuery) (encOut := encBits)
        fun _ => rfl).comp (hzs.prod (ComputableInPolyTime.const 1))
      simpa [zppPart2QueryForAB, ha] using
        ComputableInPolyTime.bitsAppend (ComputableInPolyTime.const [true]) hq
  have hcnt : ∀ ab : Bool × Bool, ComputableInPolyTime
      (fun p : List (QueryPlan 1 (Option Bool)) × Fin k => zppPart2CntOf p.1 ab)
      encIn encUnary := by
    intro ab
    have hzs := (computableInPolyTime_extractABQueries ab).comp hplans
    have hlen := (ComputableInPolyTime.length_list encBits).comp hzs
    exact hlen.of_enc_eq fun p => by simp [zppPart2CntOf, List.length_map]
  have hP : ComputableInPolyTime
      (fun p : List (QueryPlan 1 (Option Bool)) × Fin k =>
        selectP k (zppPart2CntOf p.1 (false, false)) (zppPart2CntOf p.1 (false, true))
          (zppPart2CntOf p.1 (true, false)) (zppPart2CntOf p.1 (true, true)))
      encIn (encList (encPair encBool encBool)) :=
    computableInPolyTime_selectP (by omega) hk3 (hcnt (false, false)) (hcnt (false, true))
      (hcnt (true, false)) (hcnt (true, true))
  have hQi : ∀ i : Fin q, ComputableInPolyTime
      (fun p : List (QueryPlan 1 (Option Bool)) × Fin k =>
        (selectP k (zppPart2CntOf p.1 (false, false)) (zppPart2CntOf p.1 (false, true))
          (zppPart2CntOf p.1 (true, false)) (zppPart2CntOf p.1 (true, true))).getD
          ((p.2.val + i.val) % k) (false, false))
      encIn (encPair encBool encBool) := by
    intro i
    have hidx : ComputableInPolyTime
        (fun p : List (QueryPlan 1 (Option Bool)) × Fin k => (p.2.val + i.val) % k)
        encIn encUnary :=
      (ComputableInPolyTime.of_finite (encIn := encFinite (Fin k)) (encOut := encUnary)
        fun j : Fin k => (j.val + i.val) % k).comp hj
    exact ComputableInPolyTime.listGetDWithInput hP hidx (false, false)
  have hQfun : ComputableInPolyTime
      (fun p : List (QueryPlan 1 (Option Bool)) × Fin k => fun i : Fin q =>
        (selectP k (zppPart2CntOf p.1 (false, false)) (zppPart2CntOf p.1 (false, true))
          (zppPart2CntOf p.1 (true, false)) (zppPart2CntOf p.1 (true, true))).getD
          ((p.2.val + i.val) % k) (false, false))
      encIn (encPi (encPair encBool encBool)) :=
    ComputableInPolyTime.pi hQi
  have hbrNonFull : ComputableInPolyTime
      (fun p : List (QueryPlan 1 (Option Bool)) × Fin k =>
        let P := selectP k (zppPart2CntOf p.1 (false, false)) (zppPart2CntOf p.1 (false, true))
          (zppPart2CntOf p.1 (true, false)) (zppPart2CntOf p.1 (true, true))
        let Q : Fin q → Bool × Bool := fun i => P.getD ((p.2.val + i.val) % k) (false, false)
        ((fun i : Fin q => zppPart2QueryForAB p.1 (Q i)),
          fun ans : Fin q → Bool =>
            match (List.finRange q).find? (fun i => ans i == (Q i).1) with
            | some i => some (Q i).2
            | none => none))
      encIn (encQueryPlan q (encOption encBool)) := by
    refine (ComputableInPolyTime.pi fun i => ?_).prod (ComputableInPolyTime.pi fun ans => ?_)
    · have hq00 := hqAB (false, false)
      have hq01 := hqAB (false, true)
      have hq10 := hqAB (true, false)
      have hq11 := hqAB (true, true)
      have ha := (ComputableInPolyTime.fst encBool encBool).comp (hQi i)
      have hb := (ComputableInPolyTime.snd encBool encBool).comp (hQi i)
      have hite := ComputableInPolyTime.ite' ha
        (ComputableInPolyTime.ite' hb hq11 hq10)
        (ComputableInPolyTime.ite' hb hq01 hq00)
      refine hite.of_enc_eq fun p => congrArg _ ?_
      dsimp only [Function.comp_apply]
      have h4 : ∀ ab : Bool × Bool, zppPart2QueryForAB p.1 ab =
          if ab.1 = true then
            (if ab.2 = true then zppPart2QueryForAB p.1 (true, true)
             else zppPart2QueryForAB p.1 (true, false))
          else
            (if ab.2 = true then zppPart2QueryForAB p.1 (false, true)
             else zppPart2QueryForAB p.1 (false, false)) :=
        fun ⟨a, b⟩ => by cases a <;> cases b <;> rfl
      exact h4 _
    · exact (ComputableInPolyTime.of_finite (encIn := encPi (encPair encBool encBool))
        (encOut := encOption encBool) fun Q : Fin q → Bool × Bool =>
          match (List.finRange q).find? (fun i => ans i == (Q i).1) with
          | some i => some (Q i).2
          | none => none).comp hQfun
  have hite := ComputableInPolyTime.ite' hhasFull hbrFull hbrNonFull
  refine hite.of_enc_eq fun ⟨plans, j⟩ => congrArg _ ?_
  dsimp only [zppPart2PostPlan]
  cases h : plans.find? (fun pl => isFullPlanOpt pl) <;> simp

private theorem zppPart2_factor_nonneg {q k e : ℕ}
    (hq1 : 1 ≤ q) (hkpos : 0 < k) (hk3 : k ≤ 3) :
    (0 : ℝ) ≤ (q : ℝ) / (k : ℝ) * (2 : ℝ) ^ (e + 5) - (k : ℝ) := by
  have h1 : (1 : ℝ) / 3 ≤ (q : ℝ) / (k : ℝ) := by
    rw [div_le_div_iff₀ (by norm_num) (Nat.cast_pos.mpr hkpos)]
    have : (k : ℝ) ≤ 3 * (q : ℝ) := by exact_mod_cast (by omega : k ≤ 3 * q)
    linarith
  have h2tn : (32 : ℝ) ≤ (2 : ℝ) ^ (e + 5) := by
    have : 2 ^ 5 ≤ 2 ^ (e + 5) := Nat.pow_le_pow_right (by decide) (by omega)
    exact_mod_cast this
  have hkR : (k : ℝ) ≤ 3 := Nat.cast_le.mpr hk3
  nlinarith only [h1, h2tn, hkR]

private theorem zppPart2_good_inner {q k m rn tn : ℕ}
    (hq1 : 1 ≤ q) (hqk : q ≤ k) (hk3 : k ≤ 3) (hkpos : 0 < k)
    (L L' : Set (List Bool)) (M : List Bool × List Bool → QueryPlan 1 (Option Bool))
    (MNew : List Bool × List Bool → QueryPlan q (Option Bool))
    (x : List Bool)
    (hdec_zero : ∀ (s : BitString rn) (b : Bool),
      evalQueryPlan L' (M (x, List.ofFn s)) = some b → (b = true ↔ x ∈ L))
    (y : BitString (m * rn))
    (hH_gt : m < (k + 1) * (Finset.univ.filter fun i : Fin m =>
      (evalQueryPlan L' (M (x, List.ofFn (BitString.block y i)))).isSome = true).card)
    (hMNew_split : ∀ u : BitString tn,
      let g : Fin m → QueryPlan 1 (Option Bool) := fun i =>
        elimConstPlanOpt (M (x, List.ofFn (BitString.block y i)))
      MNew (x, List.ofFn (Fin.append y u)) =
        zppPart2PostPlan hq1 (List.ofFn g, sampleMod k hkpos (List.ofFn u)))
    (hqueryAB_iff : ∀ ab : Bool × Bool,
      let g : Fin m → QueryPlan 1 (Option Bool) := fun i =>
        elimConstPlanOpt (M (x, List.ofFn (BitString.block y i)))
      (zppPart2QueryForAB (List.ofFn g) ab ∈
          taggedUnionNP (padNP L') (thresholdNPBits (padNP L')) ↔ ab.1 = true) ↔
        ∃ i : Fin m, isFullPlanOpt (g i) = false ∧ typeOfPlanOpt (g i) = ab ∧
          evalQueryPlan L' (M (x, List.ofFn (BitString.block y i))) = some ab.2) :
    (q : ℝ) / (k : ℝ) * (2 : ℝ) ^ tn - (k : ℝ) ≤
      ((Finset.univ.filter fun u : BitString tn =>
        (evalQueryPlan (taggedUnionNP (padNP L') (thresholdNPBits (padNP L')))
          (MNew (x, List.ofFn (Fin.append y u)))).isSome = true).card : ℝ) := by
  classical
  let L_ora := taggedUnionNP (padNP L') (thresholdNPBits (padNP L'))
  let L'' := padNP L'
  let g : Fin m → QueryPlan 1 (Option Bool) := fun i =>
    elimConstPlanOpt (M (x, List.ofFn (BitString.block y i)))
  cases hfind : (List.ofFn g).find? (fun pl => isFullPlanOpt pl) with
  | some pl =>
    have hfull := List.find?_some hfind
    have hall_some : ∀ u : BitString tn,
        (evalQueryPlan L_ora (MNew (x, List.ofFn (Fin.append y u)))).isSome = true := by
      intro u
      rw [hMNew_split u]
      dsimp only [zppPart2PostPlan]
      rw [hfind, evalQueryPlan_eq L_ora]
      change (pl.2 (fun _ => decide ((false :: pl.1 0) ∈ L_ora))).isSome = true
      rw [isFullPlanOpt_eq_true_iff] at hfull
      cases decide ((false :: pl.1 0) ∈ L_ora)
      · exact hfull.1
      · exact hfull.2
    have hcard : (Finset.univ.filter fun u : BitString tn =>
        (evalQueryPlan L_ora (MNew (x, List.ofFn (Fin.append y u)))).isSome = true).card =
        2 ^ tn := by
      rw [Finset.filter_true_of_mem fun u _ => hall_some u, Finset.card_univ, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin]
    rw [hcard]; push_cast
    have hqle : (q : ℝ) / (k : ℝ) ≤ 1 := (div_le_one (Nat.cast_pos.mpr hkpos)).mpr
      (Nat.cast_le.mpr hqk)
    have h2pos : (0 : ℝ) ≤ (2 : ℝ) ^ tn := by positivity
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := by positivity
    nlinarith only [hqle, h2pos, hk0]
  | none =>
    have hnone_full : ∀ i : Fin m, isFullPlanOpt (g i) = false := by
      intro i
      have hmem : g i ∈ List.ofFn g := List.mem_ofFn.mpr ⟨i, rfl⟩
      exact Bool.eq_false_iff.mpr (List.find?_eq_none.mp hfind (g i) hmem)
    let nAB (ab : Bool × Bool) : ℕ := zppPart2CntOf (List.ofFn g) ab
    have hnAB_eq : ∀ ab : Bool × Bool, nAB ab =
        (Finset.univ.filter fun i : Fin m => typeOfPlanOpt (g i) = ab).card := by
      intro ab
      simp only [nAB, zppPart2CntOf, ← List.countP_eq_length_filter, List.countP_ofFn]
      congr 1; ext i; simp [hnone_full i]
    have hsum_n : nAB (false, false) + nAB (false, true) +
        nAB (true, false) + nAB (true, true) = m := by
      rw [hnAB_eq, hnAB_eq, hnAB_eq, hnAB_eq]
      have h1 := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin m))) (fun i => (typeOfPlanOpt (g i)).1 = false)
      have h2 := Finset.card_filter_add_card_filter_not
        (s := Finset.univ.filter fun i : Fin m => (typeOfPlanOpt (g i)).1 = false)
        (fun i => (typeOfPlanOpt (g i)).2 = false)
      have h3 := Finset.card_filter_add_card_filter_not
        (s := Finset.univ.filter fun i : Fin m => ¬ (typeOfPlanOpt (g i)).1 = false)
        (fun i => (typeOfPlanOpt (g i)).2 = false)
      simp only [Finset.card_univ, Fintype.card_fin, Finset.filter_filter] at h1 h2 h3
      have heq00 : (Finset.univ.filter fun i : Fin m => typeOfPlanOpt (g i) = (false, false)) =
          Finset.univ.filter fun i : Fin m =>
            (typeOfPlanOpt (g i)).1 = false ∧ (typeOfPlanOpt (g i)).2 = false := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.ext_iff]
      have heq01 : (Finset.univ.filter fun i : Fin m => typeOfPlanOpt (g i) = (false, true)) =
          Finset.univ.filter fun i : Fin m =>
            (typeOfPlanOpt (g i)).1 = false ∧ ¬ (typeOfPlanOpt (g i)).2 = false := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.ext_iff, Bool.not_eq_false]
      have heq10 : (Finset.univ.filter fun i : Fin m => typeOfPlanOpt (g i) = (true, false)) =
          Finset.univ.filter fun i : Fin m =>
            ¬ (typeOfPlanOpt (g i)).1 = false ∧ (typeOfPlanOpt (g i)).2 = false := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.ext_iff, Bool.not_eq_false]
      have heq11 : (Finset.univ.filter fun i : Fin m => typeOfPlanOpt (g i) = (true, true)) =
          Finset.univ.filter fun i : Fin m =>
            ¬ (typeOfPlanOpt (g i)).1 = false ∧ ¬ (typeOfPlanOpt (g i)).2 = false := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.ext_iff, Bool.not_eq_false]
      rw [heq00, heq01, heq10, heq11]; omega
    let b : Bool := decide (x ∈ L)
    let H0 := (Finset.univ.filter fun i : Fin m =>
      typeOfPlanOpt (g i) = (false, b) ∧
      evalQueryPlan L' (M (x, List.ofFn (BitString.block y i))) = some b).card
    let H1 := (Finset.univ.filter fun i : Fin m =>
      typeOfPlanOpt (g i) = (true, b) ∧
      evalQueryPlan L' (M (x, List.ofFn (BitString.block y i))) = some b).card
    have hH0_le : H0 ≤ if b then nAB (false, true) else nAB (false, false) := by
      cases hb : b <;> simp only [hb, Bool.false_eq_true, ↓reduceIte, hnAB_eq, H0] <;>
        exact Finset.card_le_card fun i hi => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi.1
    have hH1_le : H1 ≤ if b then nAB (true, true) else nAB (true, false) := by
      cases hb : b <;> simp only [hb, Bool.false_eq_true, ↓reduceIte, hnAB_eq, H1] <;>
        exact Finset.card_le_card fun i hi => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi.1
    have hH_eq : (Finset.univ.filter fun i : Fin m =>
        (evalQueryPlan L' (M (x, List.ofFn (BitString.block y i)))).isSome = true).card =
        H0 + H1 := by
      have hsub : (Finset.univ.filter fun i : Fin m =>
          (evalQueryPlan L' (M (x, List.ofFn (BitString.block y i)))).isSome = true) =
          (Finset.univ.filter fun i : Fin m =>
            typeOfPlanOpt (g i) = (false, b) ∧
            evalQueryPlan L' (M (x, List.ofFn (BitString.block y i))) = some b) ∪
          (Finset.univ.filter fun i : Fin m =>
            typeOfPlanOpt (g i) = (true, b) ∧
            evalQueryPlan L' (M (x, List.ofFn (BitString.block y i))) = some b) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Option.isSome_iff_exists]
        constructor
        · rintro ⟨b', hb'⟩
          have hb'_eq : b' = b :=
            Bool.eq_iff_iff.mpr ((hdec_zero (BitString.block y i) b' hb').trans
              decide_eq_true_iff.symm)
          subst hb'_eq
          have hty2 : (typeOfPlanOpt (g i)).2 = b := by
            have := hb'
            rw [← evalQueryPlan_elimConstPlanOpt L',
              evalQueryPlan_nonFull_eq_some_iff L'' (g i) (elimConstPlanOpt_nonconst _)
                (hnone_full i)] at this
            exact this.1
          cases hty1 : (typeOfPlanOpt (g i)).1
          · left; exact ⟨Prod.ext hty1 hty2, hb'⟩
          · right; exact ⟨Prod.ext hty1 hty2, hb'⟩
        · rintro (⟨_, hb'⟩ | ⟨_, hb'⟩) <;> exact ⟨b, hb'⟩
      rw [hsub, Finset.card_union_of_disjoint]
      rw [Finset.disjoint_left]
      intro i hi₁ hi₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
      have := hi₁.1.symm.trans hi₂.1
      simp at this
    have hgt' : nAB (false, false) + nAB (false, true) + nAB (true, false) + nAB (true, true) <
        (k + 1) * (H0 + H1) := by rw [hsum_n, ← hH_eq]; exact hH_gt
    have hk1 : 1 ≤ k := le_trans hq1 hqk
    obtain ⟨abStar, habStar_mem, habStar_pos⟩ :=
      selectP_hit hk1 hk3 (nAB (false, false)) (nAB (false, true))
        (nAB (true, false)) (nAB (true, true)) H0 H1 b hH0_le hH1_le hgt'
    let P := selectP k (nAB (false, false)) (nAB (false, true))
      (nAB (true, false)) (nAB (true, true))
    have hPlen : P.length = k := selectP_length hk1 hk3 (nAB (false, false)) (nAB (false, true))
      (nAB (true, false)) (nAB (true, true))
    obtain ⟨idxNat, hidxLt, hidx_eq⟩ := List.mem_iff_getElem.mp habStar_mem
    let idx : Fin k := ⟨idxNat, hPlen ▸ hidxLt⟩
    have habStar_yes : decide (zppPart2QueryForAB (List.ofFn g) abStar ∈ L_ora) = abStar.1 := by
      rw [Bool.eq_iff_iff, decide_eq_true_eq]
      refine (hqueryAB_iff abStar).mpr ?_
      rcases habStar_pos with ⟨rfl, hpos⟩ | ⟨rfl, hpos⟩
      · obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact ⟨i, hnone_full i, hi.1, hi.2⟩
      · obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact ⟨i, hnone_full i, hi.1, hi.2⟩
    let goodJ : Fin k → Prop := fun j => ∃ i : Fin q, (j.val + i.val) % k = idx.val
    have hgoodJ_card : (Finset.univ.filter goodJ).card = q := card_cyclic_window_hit hqk idx
    have hsm := card_filter_sampleMod_good_ge k hkpos tn goodJ
    rw [hgoodJ_card] at hsm
    refine hsm.trans (Nat.cast_le.mpr (Finset.card_le_card fun u hu => ?_))
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    obtain ⟨i₀, hi₀⟩ := hu
    rw [hMNew_split u]
    dsimp only [zppPart2PostPlan]
    rw [hfind, evalQueryPlan_eq L_ora]
    let Q : Fin q → Bool × Bool := fun i =>
      P.getD (((sampleMod k hkpos (List.ofFn u)).val + i.val) % k) (false, false)
    have hQi₀ : Q i₀ = abStar := by
      dsimp only [Q]
      rw [hi₀, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidxLt, Option.getD_some,
        hidx_eq]
    change (match (List.finRange q).find?
        (fun i => decide (zppPart2QueryForAB (List.ofFn g) (Q i) ∈ L_ora) == (Q i).1) with
      | some i => some (Q i).2
      | none => none).isSome = true
    cases hqf : (List.finRange q).find?
        (fun i => decide (zppPart2QueryForAB (List.ofFn g) (Q i) ∈ L_ora) == (Q i).1) with
    | some i => rfl
    | none =>
      have hno := List.find?_eq_none.mp hqf i₀ (List.mem_finRange i₀)
      simp only [hQi₀, habStar_yes, beq_self_eq_true, not_true_eq_false] at hno

public section

/-- **Theorem 2(ii) (relativized)**: For `1 ≤ q ≤ k ≤ 3`,
`ZPP_{>1/(k+1)}^{NP[1], A} ⊆ ZPP_{q/k>}^{NP||[q], A}`. -/
theorem theorem2_ii_relativized (A : Set (List Bool)) {q k : ℕ}
    (hq1 : 1 ≤ q) (hqk : q ≤ k) (hk3 : k ≤ 3) :
    ZPPNPAboveWithOracle A 1 (1 / ((k : ℝ) + 1)) ⊆
      ZPPNPBelowWithOracle A q ((q : ℝ) / (k : ℝ)) := by
  classical
  have hkpos : 0 < k := lt_of_lt_of_le (by omega : 0 < q) hqk
  intro L hL
  rw [mem_ZPPNPBelowWithOracle_iff]
  intro d
  rw [mem_ZPPNPAboveWithOracle_iff] at hL
  obtain ⟨c, N₀, hL⟩ := hL
  rw [mem_ZPPNPWithOracle_iff] at hL
  obtain ⟨r, M, L', hM, hL', hdec⟩ := hL
  let N₁ : ℕ := max N₀ 1
  refine mem_ZPPNPWithOracle_of_ge N₁ (fun n _ => ?_) ?_
  · have hqle : (q : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hqk
    have hkRpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hkpos
    have hdiv : (q : ℝ) / (k : ℝ) ≤ 1 := (div_le_one hkRpos).mpr hqle
    have hinv : (0 : ℝ) ≤ ((2 : ℝ) ^ (n ^ d))⁻¹ := by positivity
    linarith
  let L'' : Set (List Bool) := padNP L'
  let L_ora : Set (List Bool) := taggedUnionNP L'' (thresholdNPBits L'')
  have hL_ora : L_ora ∈ NPWithOracle A encBits :=
    taggedUnionNP_mem_NPWithOracle (padNP_mem_NPWithOracle hL')
      (thresholdNPBits_mem_NPWithOracle (padNP_mem_NPWithOracle hL'))
  let mPoly : Polynomial ℕ :=
    Polynomial.C 64 * Polynomial.X ^ (2 * c) * (Polynomial.X ^ d + Polynomial.C 5)
  let tPoly : Polynomial ℕ := Polynomial.X ^ d + Polynomial.C 5
  let rNew : Polynomial ℕ := mPoly * r + tPoly
  let mkPairs : List Bool × List Bool → List (List Bool × List Bool) := fun p =>
    let n := p.1.length
    (BitString.listRows (mPoly.eval n) (r.eval n)
      (p.2.take (mPoly.eval n * r.eval n))).map (fun s => (p.1, s))
  let queryForAB := zppPart2QueryForAB
  let cntOf := zppPart2CntOf
  let postPlan : List (QueryPlan 1 (Option Bool)) × Fin k → QueryPlan q (Option Bool) :=
    zppPart2PostPlan hq1
  let MNew : List Bool × List Bool → QueryPlan q (Option Bool) := fun p =>
    let n := p.1.length
    let j := sampleMod k hkpos ((p.2.drop (mPoly.eval n * r.eval n)).take (tPoly.eval n))
    postPlan ((mkPairs p).map (fun q' => elimConstPlanOpt (M q')), j)
  have hmkPairs : ComputableInPolyTime mkPairs
      (encPair encBits encBits) (encList (encPair encBits encBits)) := by
    have hx : ComputableInPolyTime (fun p : List Bool × List Bool => p.1)
        (encPair encBits encBits) encBits := ComputableInPolyTime.fst _ _
    have hc : ComputableInPolyTime (fun p : List Bool × List Bool => p.2)
        (encPair encBits encBits) encBits := ComputableInPolyTime.snd _ _
    have hn := ComputableInPolyTime.length_bits.comp hx
    have hm' := (ComputableInPolyTime.unary_eval mPoly).comp hn
    have hr' := (ComputableInPolyTime.unary_eval r).comp hn
    have htake := ComputableInPolyTime.bitsTakeWithInput hc
      (ComputableInPolyTime.unary_mul' hm' hr')
    have hrows := ComputableInPolyTime.bitsRowsWithInput hm' hr' htake
    exact ComputableInPolyTime.mapWithInput hrows
      ((hx.comp (ComputableInPolyTime.fst _ _)).prod (ComputableInPolyTime.snd _ _))
  have hpostPlan : ComputableInPolyTime postPlan
      (encPair (encList (encQueryPlan 1 (encOption encBool))) (encFinite (Fin k)))
      (encQueryPlan q (encOption encBool)) :=
    computableInPolyTime_zppPart2PostPlan hq1 hqk hk3
  have hMNew : ComputableInPolyTimeWithOracle A MNew (encPair encBits encBits)
      (encQueryPlan q (encOption encBool)) := by
    have hx : ComputableInPolyTime (fun p : List Bool × List Bool => p.1)
        (encPair encBits encBits) encBits := ComputableInPolyTime.fst _ _
    have hc : ComputableInPolyTime (fun p : List Bool × List Bool => p.2)
        (encPair encBits encBits) encBits := ComputableInPolyTime.snd _ _
    have hn := ComputableInPolyTime.length_bits.comp hx
    have hstep := hM.map computableInPolyTime_elimConstPlanOpt
    have hmap : ComputableInPolyTimeWithOracle A
        (fun p => (mkPairs p).map fun q' => elimConstPlanOpt (M q'))
        (encPair encBits encBits) (encList (encQueryPlan 1 (encOption encBool))) :=
      ComputableInPolyTimeWithOracle.mapListWithInput ([], [])
        (fun _ => [], fun _ => none) hmkPairs
        (hstep.preprocess (ComputableInPolyTime.snd _ _))
    have hmr := ComputableInPolyTime.unary_mul'
      ((ComputableInPolyTime.unary_eval mPoly).comp hn)
      ((ComputableInPolyTime.unary_eval r).comp hn)
    have ht := (ComputableInPolyTime.unary_eval tPoly).comp hn
    have hu := ComputableInPolyTime.bitsTakeWithInput
      (ComputableInPolyTime.bitsDropWithInput hc hmr) ht
    have hj : ComputableInPolyTime
        (fun p : List Bool × List Bool =>
          sampleMod k hkpos ((p.2.drop (mPoly.eval p.1.length * r.eval p.1.length)).take
            (tPoly.eval p.1.length)))
        (encPair encBits encBits) (encFinite (Fin k)) :=
      ((computableInPolyTime_sampleMod k hkpos).comp hu).of_enc_eq fun _ => rfl
    have hpostPair : ComputableInPolyTime
        (fun pair : (List Bool × List Bool) × List (QueryPlan 1 (Option Bool)) =>
          postPlan (pair.2,
            sampleMod k hkpos ((pair.1.2.drop
              (mPoly.eval pair.1.1.length * r.eval pair.1.1.length)).take
                (tPoly.eval pair.1.1.length))))
        (encPair (encPair encBits encBits) (encList (encQueryPlan 1 (encOption encBool))))
        (encQueryPlan q (encOption encBool)) :=
      (hpostPlan.comp ((ComputableInPolyTime.snd _ _).prod
        (hj.comp (ComputableInPolyTime.fst _ _)))).of_enc_eq fun _ => rfl
    exact hmap.map_with (g := fun p plans => postPlan (plans,
        sampleMod k hkpos ((p.2.drop (mPoly.eval p.1.length * r.eval p.1.length)).take
          (tPoly.eval p.1.length))))
      hpostPair
  refine ⟨rNew, MNew, L_ora, hMNew, hL_ora, fun x hxlen => ?_⟩
  let n := x.length
  let m := mPoly.eval n
  let rn := r.eval n
  let tn := tPoly.eval n
  have hn1 : 1 ≤ n := le_trans (le_max_right N₀ 1) hxlen
  have hnN₀ : N₀ ≤ n := le_trans (le_max_left N₀ 1) hxlen
  have hm_eq : m = 64 * n ^ (2 * c) * (n ^ d + 5) := by simp [m, mPoly]
  have htn_eq : tn = n ^ d + 5 := by simp [tn, tPoly]
  have hrNew_eq : rNew.eval n = m * rn + tn := by simp [rNew, m, rn, tn]
  have hm_pos : 0 < m := by
    have h1 : 1 ≤ n ^ (2 * c) := Nat.one_le_pow _ _ hn1
    have h5 : 1 ≤ n ^ d + 5 := by omega
    rw [hm_eq]; nlinarith
  have hMNew_split : ∀ (y : BitString (m * rn)) (u : BitString tn),
      let g : Fin m → QueryPlan 1 (Option Bool) := fun i =>
        elimConstPlanOpt (M (x, List.ofFn (BitString.block y i)))
      MNew (x, List.ofFn (Fin.append y u)) =
        postPlan (List.ofFn g, sampleMod k hkpos (List.ofFn u)) := by
    intro y u
    have htake : (List.ofFn (Fin.append y u)).take (m * rn) = List.ofFn y :=
      take_ofFn_fin_append y u
    have hdrop : ((List.ofFn (Fin.append y u)).drop (m * rn)).take tn = List.ofFn u := by
      rw [drop_ofFn_fin_append, List.take_of_length_le (by simp)]
    simp only [MNew, mkPairs, n, m, rn, tn, htake, hdrop, BitString.listRows_ofFn, List.map_ofFn,
      Function.comp_def]
  have hqueryAB_iff : ∀ (y : BitString (m * rn)) (ab : Bool × Bool),
      let g : Fin m → QueryPlan 1 (Option Bool) := fun i =>
        elimConstPlanOpt (M (x, List.ofFn (BitString.block y i)))
      (decide (queryForAB (List.ofFn g) ab ∈ L_ora) = ab.1) ↔
        ∃ i : Fin m, isFullPlanOpt (g i) = false ∧ typeOfPlanOpt (g i) = ab ∧
          evalQueryPlan L' (M (x, List.ofFn (BitString.block y i))) = some ab.2 := by
    intro y ab
    let g : Fin m → QueryPlan 1 (Option Bool) := fun i =>
      elimConstPlanOpt (M (x, List.ofFn (BitString.block y i)))
    let zs := ((List.ofFn g).filter fun pl => !isFullPlanOpt pl && (typeOfPlanOpt pl == ab)).map
      fun pl => pl.1 0
    cases ha : ab.1
    · simp only [queryForAB, zppPart2QueryForAB, ha, Bool.false_eq_true, ↓reduceIte,
        decide_eq_false_iff_not, L_ora, mem_taggedUnionNP_true,
        encThresholdQuery_mem_thresholdNPBits]
      constructor
      · intro hnot
        have hex : ∃ z ∈ zs, z ∉ L'' := by
          by_contra hall; push Not at hall
          apply hnot
          rw [Finset.filter_true_of_mem fun idx _ => hall _ (List.getElem_mem idx.isLt),
            Finset.card_univ, Fintype.card_fin]
        obtain ⟨z, hz, hzL⟩ := hex
        simp only [zs, List.mem_map, List.mem_filter, List.mem_ofFn, Bool.and_eq_true,
          Bool.not_eq_true', beq_iff_eq] at hz
        obtain ⟨pl, ⟨⟨i, rfl⟩, hnf, hty⟩, rfl⟩ := hz
        refine ⟨i, hnf, hty, ?_⟩
        rw [← evalQueryPlan_elimConstPlanOpt L', evalQueryPlan_nonFull_eq_some_iff L'' (g i)
          (elimConstPlanOpt_nonconst _) hnf]
        exact ⟨by rw [hty], by rw [hty, ha, decide_eq_false_iff_not]; exact hzL⟩
      · rintro ⟨i, hnf, hty, heval⟩ hle
        rw [← evalQueryPlan_elimConstPlanOpt L', evalQueryPlan_nonFull_eq_some_iff L'' (g i)
          (elimConstPlanOpt_nonconst _) hnf] at heval
        have hzL : (g i).1 0 ∉ L'' := by
          have := heval.2; rw [hty, ha, decide_eq_false_iff_not] at this; exact this
        have hzmem : (g i).1 0 ∈ zs := by
          simp only [zs, List.mem_map, List.mem_filter, List.mem_ofFn, Bool.and_eq_true,
            Bool.not_eq_true', beq_iff_eq]
          exact ⟨g i, ⟨⟨i, rfl⟩, hnf, hty⟩, rfl⟩
        obtain ⟨idx, hidx, hidx_eq⟩ := List.mem_iff_getElem.mp hzmem
        have hsub : (Finset.univ.filter fun j : Fin zs.length => zs[j] ∈ L'') ⊆
            Finset.univ.erase ⟨idx, hidx⟩ := by
          intro j hj
          simp only [Finset.mem_erase, Finset.mem_univ, and_true]
          intro heq
          have hmem := (Finset.mem_filter.mp hj).2
          rw [heq] at hmem
          exact hzL (hidx_eq ▸ hmem)
        have hlt := (Finset.card_le_card hsub).trans_eq (by
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin])
        change zs.length ≤ (Finset.univ.filter fun j : Fin zs.length => zs[j] ∈ L'').card at hle
        omega
    · simp only [queryForAB, zppPart2QueryForAB, ha, ↓reduceIte, decide_eq_true_eq, L_ora,
        mem_taggedUnionNP_true, encThresholdQuery_one_mem_iff]
      constructor
      · rintro ⟨z, hz, hzL⟩
        simp only [List.mem_map, List.mem_filter, List.mem_ofFn, Bool.and_eq_true,
          Bool.not_eq_true', beq_iff_eq] at hz
        obtain ⟨pl, ⟨⟨i, rfl⟩, hnf, hty⟩, rfl⟩ := hz
        refine ⟨i, hnf, hty, ?_⟩
        rw [← evalQueryPlan_elimConstPlanOpt L', evalQueryPlan_nonFull_eq_some_iff L'' (g i)
          (elimConstPlanOpt_nonconst _) hnf]
        exact ⟨by rw [hty], by rw [hty, ha, decide_eq_true_eq]; exact hzL⟩
      · rintro ⟨i, hnf, hty, heval⟩
        rw [← evalQueryPlan_elimConstPlanOpt L', evalQueryPlan_nonFull_eq_some_iff L'' (g i)
          (elimConstPlanOpt_nonconst _) hnf] at heval
        have hzL : (g i).1 0 ∈ L'' := by
          have := heval.2; rw [hty, ha, decide_eq_true_eq] at this; exact this
        refine ⟨(g i).1 0, ?_, hzL⟩
        simp only [List.mem_map, List.mem_filter, List.mem_ofFn, Bool.and_eq_true,
          Bool.not_eq_true', beq_iff_eq]
        exact ⟨g i, ⟨⟨i, rfl⟩, hnf, hty⟩, rfl⟩
  -- Part 1: Zero-sided error on ALL coin strings
  refine ⟨fun s b hb => ?_, ?_⟩
  · let s' : BitString (m * rn + tn) := fun i => s (Fin.cast hrNew_eq.symm i)
    let y : BitString (m * rn) := fun i => s' (Fin.castAdd tn i)
    let u : BitString tn := fun j => s' (Fin.natAdd (m * rn) j)
    have hsapp : Fin.append y u = s' := funext fun i =>
      Fin.addCases (fun _ => by simp [Fin.append_left, y])
        (fun _ => by simp [Fin.append_right, u]) i
    have hs_eq : List.ofFn s = List.ofFn (Fin.append y u) := by
      rw [hsapp]; exact List.ext_getElem (by simp only [List.length_ofFn]; exact hrNew_eq)
        fun _ _ _ => by simp [s']
    rw [hs_eq, hMNew_split y u] at hb
    let g : Fin m → QueryPlan 1 (Option Bool) := fun i =>
      elimConstPlanOpt (M (x, List.ofFn (BitString.block y i)))
    dsimp only [postPlan, zppPart2PostPlan] at hb
    cases hfind : (List.ofFn g).find? (fun pl => isFullPlanOpt pl) with
    | some pl =>
      rw [hfind] at hb
      have hmem : pl ∈ List.ofFn g := List.mem_of_find?_eq_some hfind
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hmem
      rw [evalQueryPlan_eq L_ora] at hb
      change (g i).2 (fun _ => decide ((false :: (g i).1 0) ∈ L_ora)) = some b at hb
      simp only [L_ora, mem_taggedUnionNP_false] at hb
      have heval : evalQueryPlan L' (M (x, List.ofFn (BitString.block y i))) = some b := by
        rw [← evalQueryPlan_elimConstPlanOpt L', evalQueryPlan_eq L'']
        have hfn : (fun j : Fin 1 => decide ((g i).1 j ∈ L'')) =
            fun _ => decide ((g i).1 0 ∈ L'') :=
          funext fun j => congrArg (fun l => decide ((g i).1 l ∈ L'')) (Subsingleton.elim j 0)
        rw [hfn]; exact hb
      exact (hdec x).1 (BitString.block y i) b heval
    | none =>
      rw [hfind, evalQueryPlan_eq L_ora] at hb
      let P := selectP k (cntOf (List.ofFn g) (false, false)) (cntOf (List.ofFn g) (false, true))
        (cntOf (List.ofFn g) (true, false)) (cntOf (List.ofFn g) (true, true))
      let Q : Fin q → Bool × Bool := fun i =>
        P.getD (((sampleMod k hkpos (List.ofFn u)).val + i.val) % k) (false, false)
      change (match (List.finRange q).find?
          (fun i => decide (queryForAB (List.ofFn g) (Q i) ∈ L_ora) == (Q i).1) with
        | some i => some (Q i).2
        | none => none) = some b at hb
      cases hf : (List.finRange q).find?
          (fun i => decide (queryForAB (List.ofFn g) (Q i) ∈ L_ora) == (Q i).1) with
      | none => simp [hf] at hb
      | some idx =>
        rw [hf, Option.some.injEq] at hb
        have hpred := List.find?_some hf
        simp only [beq_iff_eq] at hpred
        obtain ⟨i, _, _, heval⟩ := (hqueryAB_iff y (Q idx)).mp hpred
        rw [hb] at heval
        exact (hdec x).1 (BitString.block y i) b heval
  -- Part 2: Completeness (`isSome` rate `≥ q / k - 2^{-n^d}`)
  · let score : BitString rn → ℝ := fun s =>
      if (evalQueryPlan L' (M (x, List.ofFn s))).isSome then 1 else 0
    have hscore_range : ∀ s₁ s₂ : BitString rn, |score s₁ - score s₂| ≤ 1 := by
      intro s₁ s₂; dsimp only [score]; split_ifs <;> norm_num
    have hscore_sum : (∑ s : BitString rn, score s) =
        (acceptCount (fun p => (evalQueryPlan L' (M p)).isSome) x rn : ℝ) := by
      dsimp only [score]; rw [Finset.sum_boole]; rfl
    let δ : ℝ := (1 / 2) * ((n : ℝ) ^ c)⁻¹
    have hnR_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
    have htrue_ge : 1 / ((k : ℝ) + 1) + 2 * δ ≤ (∑ s : BitString rn, score s) / (2 : ℝ) ^ rn := by
      rw [hscore_sum]
      have hd := (hdec x).2
      have hnotlt : ¬ n < N₀ := by omega
      simp only [n, hnotlt, ↓reduceIte] at hd
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ rn)]
      have hlhs : 1 / ((k : ℝ) + 1) + 2 * δ = 1 / ((k : ℝ) + 1) + ((n : ℝ) ^ c)⁻¹ := by
        dsimp only [δ]; ring
      rw [hlhs]; exact hd
    let badSample : BitString (m * rn) → Prop := fun y =>
      δ ≤ |(∑ i : Fin m, score (BitString.block y i)) / (m : ℝ) -
        (∑ s : BitString rn, score s) / (2 : ℝ) ^ rn|
    have hbad_le : ((Finset.univ.filter badSample).card : ℝ) ≤
        (2 : ℝ) ^ (m * rn) * ((2 : ℝ) ^ (n ^ d + 4))⁻¹ := by
      have hhoeff := card_filter_block_abs_sub_ge m rn hm_pos score (C := 1) (δ := δ)
        zero_lt_one hδ_pos.le hscore_range
      have hexp_arg : -((n ^ d + 5 : ℕ) : ℝ) ≥ -2 * (m : ℝ) * δ ^ 2 / 1 ^ 2 := by
        have hmR : (m : ℝ) = 64 * ((n : ℝ) ^ c) ^ 2 * ((n ^ d : ℝ) + 5) := by
          have : (m : ℝ) = ((64 * n ^ (2 * c) * (n ^ d + 5) : ℕ) : ℝ) := by exact_mod_cast hm_eq
          push_cast at this
          rwa [show (n : ℝ) ^ (2 * c) = ((n : ℝ) ^ c) ^ 2 by rw [mul_comm, pow_mul]] at this
        have hnc_ne : ((n : ℝ) ^ c) ^ 2 ≠ 0 := by positivity
        have hcalc : -2 * (m : ℝ) * δ ^ 2 / 1 ^ 2 = -(32 * ((n ^ d : ℝ) + 5)) := by
          rw [hmR]; dsimp only [δ]; field_simp; ring
        rw [hcalc, ge_iff_le, neg_le_neg_iff]
        push_cast
        have : (0 : ℝ) ≤ (n : ℝ) ^ d := by positivity
        linarith
      have h1 := Real.exp_le_exp.mpr hexp_arg
      have h2 := exp_neg_le_two_pow_inv (n ^ d + 5)
      have h2e : 2 * Real.exp (-2 * (m : ℝ) * δ ^ 2 / 1 ^ 2) ≤ ((2 : ℝ) ^ (n ^ d + 4))⁻¹ := by
        have hpow : ((2 : ℝ) ^ (n ^ d + 5))⁻¹ = (1 / 2) * ((2 : ℝ) ^ (n ^ d + 4))⁻¹ := by
          rw [show n ^ d + 5 = (n ^ d + 4) + 1 by omega, pow_succ']; ring
        linarith
      exact hhoeff.trans (mul_le_mul_of_nonneg_left h2e (by positivity))
    have hgood_inner : ∀ y : BitString (m * rn), ¬ badSample y →
        (q : ℝ) / (k : ℝ) * (2 : ℝ) ^ tn - (k : ℝ) ≤
          ((Finset.univ.filter fun u : BitString tn =>
            (evalQueryPlan L_ora (MNew (x, List.ofFn (Fin.append y u)))).isSome = true).card :
              ℝ) := by
      intro y hy_good
      have hy_lt : |(∑ i : Fin m, score (BitString.block y i)) / (m : ℝ) -
          (∑ s : BitString rn, score s) / (2 : ℝ) ^ rn| < δ := not_le.mp hy_good
      have hemp_gt : 1 / ((k : ℝ) + 1) < (∑ i : Fin m, score (BitString.block y i)) / (m : ℝ) := by
        linarith [(abs_lt.mp hy_lt).1]
      have hsum_eq : (∑ i : Fin m, score (BitString.block y i)) =
          ((Finset.univ.filter fun i : Fin m =>
            (evalQueryPlan L' (M (x, List.ofFn (BitString.block y i)))).isSome = true).card :
              ℝ) := by
        simp only [score, Finset.sum_boole]
      have hH_gt : m < (k + 1) * (Finset.univ.filter fun i : Fin m =>
          (evalQueryPlan L' (M (x, List.ofFn (BitString.block y i)))).isSome = true).card := by
        rw [hsum_eq, lt_div_iff₀ (Nat.cast_pos.mpr hm_pos), div_mul_eq_mul_div,
          div_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)] at hemp_gt
        have : (m : ℝ) < (((k + 1) * (Finset.univ.filter fun i : Fin m =>
            (evalQueryPlan L' (M (x, List.ofFn (BitString.block y i)))).isSome = true).card :
              ℕ) : ℝ) := by push_cast; linarith
        exact_mod_cast this
      exact zppPart2_good_inner hq1 hqk hk3 hkpos L L' M MNew x (hdec x).1 y hH_gt
        (hMNew_split y) fun ab => by
          have h := hqueryAB_iff y ab
          dsimp only [queryForAB, L_ora, L''] at h ⊢
          rwa [Bool.eq_iff_iff, decide_eq_true_eq] at h
    have hacc_eq : acceptCount (fun p => (evalQueryPlan L_ora (MNew p)).isSome) x (rNew.eval n) =
        ∑ y : BitString (m * rn),
          (Finset.univ.filter fun u : BitString tn =>
            (evalQueryPlan L_ora (MNew (x, List.ofFn (Fin.append y u)))).isSome = true).card := by
      rw [acceptCount, card_filter_bitString_cast hrNew_eq
        (fun bs => (evalQueryPlan L_ora (MNew (x, bs))).isSome = true)]
      have hsplit := card_filter_bitString_add (m * rn) tn
        (fun y u => (evalQueryPlan L_ora (MNew (x, List.ofFn (Fin.append y u)))).isSome = true)
      refine Eq.trans ?_ hsplit
      congr 1; ext s
      have hsf : Fin.append (fun i => s (Fin.castAdd tn i)) (fun j => s (Fin.natAdd (m * rn) j)) =
          s := funext fun i => Fin.addCases (fun _ => by simp [Fin.append_left])
        (fun _ => by simp [Fin.append_right]) i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hsf]
    change ((q : ℝ) / (k : ℝ) - ((2 : ℝ) ^ (n ^ d))⁻¹) * (2 : ℝ) ^ (rNew.eval n) ≤
      (acceptCount (fun p => (evalQueryPlan L_ora (MNew p)).isSome) x (rNew.eval n) : ℝ)
    rw [hacc_eq, hrNew_eq, pow_add]
    let Sgood := Finset.univ.filter fun y : BitString (m * rn) => ¬ badSample y
    have hSgood_ge : (2 : ℝ) ^ (m * rn) * (1 - ((2 : ℝ) ^ (n ^ d + 4))⁻¹) ≤ (Sgood.card : ℝ) := by
      have hcompl := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (BitString (m * rn)))) badSample
      have hcomplR : ((Finset.univ.filter badSample).card : ℝ) + (Sgood.card : ℝ) =
          (2 : ℝ) ^ (m * rn) := by
        have htot : (Finset.univ : Finset (BitString (m * rn))).card = 2 ^ (m * rn) := by
          simp [Fintype.card_bool, Fintype.card_fin]
        rw [htot] at hcompl; exact_mod_cast hcompl
      linarith only [hbad_le, hcomplR]
    have hsum_ge : (Sgood.card : ℝ) * ((q : ℝ) / (k : ℝ) * (2 : ℝ) ^ tn - (k : ℝ)) ≤
        ((∑ y : BitString (m * rn), (Finset.univ.filter fun u : BitString tn =>
          (evalQueryPlan L_ora (MNew (x, List.ofFn (Fin.append y u)))).isSome = true).card :
            ℕ) : ℝ) := by
      rw [Nat.cast_sum]
      calc (Sgood.card : ℝ) * ((q : ℝ) / (k : ℝ) * (2 : ℝ) ^ tn - (k : ℝ))
          = ∑ _ ∈ Sgood, ((q : ℝ) / (k : ℝ) * (2 : ℝ) ^ tn - (k : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ y ∈ Sgood, ((Finset.univ.filter fun u : BitString tn =>
              (evalQueryPlan L_ora (MNew (x, List.ofFn (Fin.append y u)))).isSome = true).card :
                ℝ) :=
            Finset.sum_le_sum fun y hy => hgood_inner y (Finset.mem_filter.mp hy).2
        _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.cast_nonneg _
    have hfactor_nonneg : (0 : ℝ) ≤ (q : ℝ) / (k : ℝ) * (2 : ℝ) ^ tn - (k : ℝ) := by
      rw [htn_eq]; exact zppPart2_factor_nonneg hq1 hkpos hk3
    have hstep1 := mul_le_mul_of_nonneg_right hSgood_ge hfactor_nonneg
    refine le_trans ?_ (hstep1.trans hsum_ge)
    have hcore : ((q : ℝ) / (k : ℝ) - ((2 : ℝ) ^ (n ^ d))⁻¹) * (2 : ℝ) ^ tn ≤
        (1 - ((2 : ℝ) ^ (n ^ d + 4))⁻¹) * ((q : ℝ) / (k : ℝ) * (2 : ℝ) ^ tn - (k : ℝ)) := by
      rw [htn_eq]; exact zppPart2_core_arith hkpos hqk hk3
    have hmul := mul_le_mul_of_nonneg_left hcore
      (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (m * rn))
    linarith only [hmul]

/-- **Theorem 2(ii) (unrelativized)**: For `1 ≤ q ≤ k ≤ 3`,
`ZPP_{>1/(k+1)}^{NP[1]} ⊆ ZPP_{q/k>}^{NP||[q]}`. -/
theorem theorem2_ii {q k : ℕ} (hq1 : 1 ≤ q) (hqk : q ≤ k) (hk3 : k ≤ 3) :
    ZPPNPAbove 1 (1 / ((k : ℝ) + 1)) ⊆ ZPPNPBelow q ((q : ℝ) / (k : ℝ)) :=
  theorem2_ii_relativized ∅ hq1 hqk hk3

end

end Papers.lipics_icalp_2019_96
