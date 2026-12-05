/-
Copyright (c) 2026 Google DeepMind. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arkadev Chattopadhyay, Yuval Filmus, Sajin
   Koroth, Or Meir, Toniann Pitassi, "Query-To-Communication Lifting for BPP Using Inner
   Product", lipics-icalp-2019-35, DOI: https://doi.org/10.4230/LIPIcs.ICALP.2019.35. Original
   paper copyright (c) the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.StatisticalDistance
public import Papers.lipics_icalp_2019_35.Defs
public import Papers.lipics_icalp_2019_35.CouplingAux
public import Papers.lipics_icalp_2019_35.RandomizedSim

import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Auxiliary Randomized Coupling Primitives

This module provides the weight-decomposition coupling primitives, partition maximal coupling,
and base-case / prefix coupling lemmas supporting the randomized coupling proofs in
`RandomizedCoupling.lean`.
-/

public section

namespace Papers.lipics_icalp_2019_35

open Cslib Cslib.BitString Cslib.Probability
open scoped BigOperators Cslib.Probability.PMF ENNReal Finset

/-- A pair of Alice/Bob inputs `(x, y) ∈ ({0,1}^b)^n × ({0,1}^b)^n`. -/
abbrev Pair (n b : ℕ) : Type := (Fin n → BitString b) × (Fin n → BitString b)

/-- Nonemptiness of `G⁻¹(z) ∩ (st.𝒳 × st.𝒴)` for any `ρ`-structured state consistent with `z`. -/
theorem statePreimageNonempty {n b : ℕ} (hn : 2 ≤ n)
    (hb : (40000 : ℝ) * Real.logb 2 n ≤ (b : ℝ))
    (st : SimState n b) (z : Fin n → Bool) (hz : IsConsistent st.ρ z) :
    (gadgetPreimage st.𝒳 st.𝒴 z).Nonempty :=
  gadgetPreimage_nonempty_of_sum_dense hn hb st.𝒳 st.𝒴 st.h𝒳 st.h𝒴 st.ρ (by norm_num)
    st.hStruct.X_dense st.hStruct.Y_dense
    (fun x hx y hy => st.hStruct.fixed_eq x
      ((Cslib.Probability.PMF.mem_support_uniformOfFinset_iff _ _).mpr hx) y
      ((Cslib.Probability.PMF.mem_support_uniformOfFinset_iff _ _).mpr hy))
    z hz

/-! ### 1. Weight-decomposition coupling primitives -/

/-- Converting a uniform fiber weight decomposition into explicit `PMF.filter` conditional
uniformity on the event `{ω | ω.1 = false ∧ ω.2.1 = some a}`. -/
theorem filter_map_snd_eq_of_uniformFiber {α β : Type*}
    (γ : PMF (Bool × Option α × β)) (a : α) (U : PMF β)
    (hfib : ∀ p, γ (false, some a, p) =
      γ.toOuterMeasure {ω | ω.1 = false ∧ ω.2.1 = some a} * U p)
    (hpos : ∃ ω ∈ {ω : Bool × Option α × β | ω.1 = false ∧ ω.2.1 = some a}, ω ∈ γ.support) :
    (γ.filter {ω | ω.1 = false ∧ ω.2.1 = some a} hpos).map (fun ω => ω.2.2) = U := by
  classical
  let S : Set (Bool × Option α × β) := {ω | ω.1 = false ∧ ω.2.1 = some a}
  have hS_ne_top : γ.toOuterMeasure S ≠ ⊤ := Cslib.Probability.PMF.toOuterMeasure_ne_top γ S
  have hS_ne_zero : γ.toOuterMeasure S ≠ 0 := by
    obtain ⟨ω₀, hω₀S, hω₀supp⟩ := hpos
    intro h0
    have hle : γ ω₀ ≤ γ.toOuterMeasure S := by
      rw [← _root_.PMF.toOuterMeasure_apply_singleton]
      exact γ.toOuterMeasure.mono (Set.singleton_subset_iff.mpr hω₀S)
    rw [h0, nonpos_iff_eq_zero] at hle
    exact (PMF.mem_support_iff γ ω₀).mp hω₀supp hle
  have htsum_eq : (∑' ω', S.indicator (⇑γ) ω') = γ.toOuterMeasure S :=
    (PMF.toOuterMeasure_apply γ S).symm
  ext p
  rw [PMF.map_apply, tsum_eq_single (false, some a, p)]
  · simp only [↓reduceIte, PMF.filter_apply]
    change S.indicator (⇑γ) (false, some a, p) * (∑' ω', S.indicator (⇑γ) ω')⁻¹ = U p
    rw [htsum_eq, Set.indicator_of_mem (show (false, some a, p) ∈ S from ⟨rfl, rfl⟩), hfib p,
      mul_comm (γ.toOuterMeasure S), mul_assoc, ENNReal.mul_inv_cancel hS_ne_zero hS_ne_top,
      mul_one]
  · intro ω hω
    by_cases hp : p = ω.2.2
    · simp only [hp, ↓reduceIte, PMF.filter_apply]
      have hnotS : ω ∉ S := by
        rintro ⟨h1, h2⟩; rcases ω with ⟨b, o, q⟩
        exact hω (Prod.ext h1 (Prod.ext h2 hp.symm))
      change S.indicator (⇑γ) ω * _ = 0
      rw [Set.indicator_of_notMem hnotS, zero_mul]
    · simp only [hp, ↓reduceIte]

private theorem toOuterMeasure_le_one {α : Type*} (p : PMF α) (s : Set α) :
    p.toOuterMeasure s ≤ 1 := by
  calc p.toOuterMeasure s ≤ p.toOuterMeasure Set.univ := p.toOuterMeasure.mono (Set.subset_univ s)
    _ = 1 := by rw [PMF.toOuterMeasure_apply]; simp [p.tsum_coe]

/-- Union bound on real-valued outer-measure probabilities of a `PMF`. -/
theorem toOuterMeasure_union_toReal_le {α : Type*} (p : PMF α) (s t : Set α) :
    (p.toOuterMeasure (s ∪ t)).toReal ≤
      (p.toOuterMeasure s).toReal + (p.toOuterMeasure t).toReal := by
  have h1 := MeasureTheory.measure_union_le (μ := p.toOuterMeasure) s t
  have hne_s := Cslib.Probability.PMF.toOuterMeasure_ne_top p s
  have hne_t := Cslib.Probability.PMF.toOuterMeasure_ne_top p t
  calc (p.toOuterMeasure (s ∪ t)).toReal
      ≤ (p.toOuterMeasure s + p.toOuterMeasure t).toReal :=
        ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hne_s, hne_t⟩) h1
    _ = (p.toOuterMeasure s).toReal + (p.toOuterMeasure t).toReal :=
        ENNReal.toReal_add hne_s hne_t

private theorem toOuterMeasure_toReal_le_add_dist {α : Type*} [Fintype α]
    (p q : PMF α) (s : Set α) :
    (p.toOuterMeasure s).toReal ≤ (q.toOuterMeasure s).toReal + dist p q := by
  classical
  rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal,
    Cslib.Probability.PMF.toOuterMeasure_apply_toReal,
    Cslib.Probability.PMF.dist_eq_sum_filter_lt]
  have hsub : (∑ a : α, if a ∈ s then (p a).toReal else 0) -
      (∑ a : α, if a ∈ s then (q a).toReal else 0) ≤
      ∑ a with (q a).toReal < (p a).toReal, ((p a).toReal - (q a).toReal) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_filter]
    refine Finset.sum_le_sum fun a _ => ?_
    by_cases hs : a ∈ s <;> by_cases hlt : (q a).toReal < (p a).toReal <;> simp [hs, hlt] <;>
      linarith
  linarith

/-- Expressing the weight of a good fiber `{ω | ω.1 = false ∧ ω.2.1 = a}` as a `tsum`. -/
theorem fiberWeight_eq_tsum {α β : Type*}
    (γ : PMF (Bool × α × β)) (a : α) :
    γ.toOuterMeasure {ω | ω.1 = false ∧ ω.2.1 = a} = ∑' p : β, γ (false, a, p) := by
  let S : Set (Bool × α × β) := {ω | ω.1 = false ∧ ω.2.1 = a}
  change γ.toOuterMeasure S = _
  rw [PMF.toOuterMeasure_apply, tsum_prod (f := fun b x => S.indicator (⇑γ) (b, x))]
  have hinner (b : Bool) :
      (∑' x : α × β, S.indicator (⇑γ) (b, x)) =
        ∑' a' : α, ∑' p : β, S.indicator (⇑γ) (b, a', p) :=
    tsum_prod (f := fun a' p => S.indicator (⇑γ) (b, a', p))
  simp_rw [hinner]
  rw [tsum_eq_single false]
  · rw [tsum_eq_single a]
    · refine tsum_congr fun p => Set.indicator_of_mem (show (false, a, p) ∈ S from ⟨rfl, rfl⟩) _
    · intro a' ha'
      exact tsum_eq_zero_iff.mpr fun p =>
        Set.indicator_of_notMem (fun (h : (false, a', p) ∈ S) => ha' h.2) _
  · intro b hb
    exact tsum_eq_zero_iff.mpr fun a' => tsum_eq_zero_iff.mpr fun p =>
      Set.indicator_of_notMem (fun (h : (b, a', p) ∈ S) => hb h.1) _

/-- Recovering the fiber weight `c` from a factorization `γ (false, a, p) = c * U p`. -/
theorem fiberWeight_eq_of_mul {α β : Type*}
    (γ : PMF (Bool × α × β)) (a : α) (c : ENNReal) (U : PMF β)
    (h : ∀ p, γ (false, a, p) = c * U p) :
    γ.toOuterMeasure {ω | ω.1 = false ∧ ω.2.1 = a} = c := by
  rw [fiberWeight_eq_tsum]
  simp_rw [h, ENNReal.tsum_mul_left, U.tsum_coe, mul_one]

/-- Weight-decomposition monadic composition of a coupling `γ₁` with a continuation family `κ`. -/
theorem coupleBind_exists {α β γs : Type*}
    (γ₁ : PMF (Bool × α × γs)) (P₁ : α → Prop) [DecidablePred P₁] (fiber₁ : ∀ a, P₁ a → PMF γs)
    (hsupp₁ : ∀ a p, γ₁ (false, a, p) ≠ 0 → P₁ a)
    (hfib₁ : ∀ a (ha : P₁ a) p, γ₁ (false, a, p) =
      γ₁.toOuterMeasure {ω | ω.1 = false ∧ ω.2.1 = a} * fiber₁ a ha p)
    (μ₂ : α → PMF β) {ε₂ : ℝ} (hε₂ : 0 ≤ ε₂)
    (κ : ∀ a, P₁ a → PMF (Bool × β × γs))
    (hκ_fst : ∀ a (ha : P₁ a), (κ a ha).map (fun ω => ω.2.1) = μ₂ a)
    (hκ_snd : ∀ a (ha : P₁ a), (κ a ha).map (fun ω => ω.2.2) = fiber₁ a ha)
    (hκ_bad : ∀ a (ha : P₁ a), ((κ a ha).toOuterMeasure {ω | ω.1 = true}).toReal ≤ ε₂) :
    ∃ γ : PMF (Bool × β × γs),
      γ.map (fun ω => ω.2.1) = (γ₁.map (fun ω => ω.2.1)).bind μ₂ ∧
      γ.map (fun ω => ω.2.2) = γ₁.map (fun ω => ω.2.2) ∧
      (γ.toOuterMeasure {ω | ω.1 = true}).toReal ≤
        (γ₁.toOuterMeasure {ω | ω.1 = true}).toReal + ε₂ ∧
      (∀ b p, γ (false, b, p) = ∑' a : α,
        if ha : P₁ a then
          γ₁.toOuterMeasure {ω | ω.1 = false ∧ ω.2.1 = a} * κ a ha (false, b, p)
        else 0) := by
  let step : Bool × α × γs → PMF (Bool × β × γs)
    | (true, a, p) => (μ₂ a).map fun b => (true, b, p)
    | (false, a, p) => if ha : P₁ a then κ a ha else (μ₂ a).map fun b => (true, b, p)
  let γ : PMF (Bool × β × γs) := γ₁.bind step
  have hzero₁ : ∀ a p, ¬ P₁ a → γ₁ (false, a, p) = 0 :=
    fun a p hna => by_contra fun hne => hna (hsupp₁ a p hne)
  refine ⟨γ, ?_, ?_, ?_, ?_⟩
  · rw [PMF.map_bind, PMF.bind_map]
    refine congrArg (γ₁.bind ·) (funext fun ⟨fl, a, p⟩ => ?_)
    cases fl with
    | true => simp only [step, PMF.map_comp, Function.comp_def]; exact PMF.map_id (μ₂ a)
    | false =>
      dsimp only [step]
      split_ifs with ha
      · exact hκ_fst a ha
      · simp only [PMF.map_comp, Function.comp_def]; exact PMF.map_id (μ₂ a)
  · ext p
    rw [PMF.map_bind, PMF.bind_apply,
      tsum_prod (f := fun fl x => γ₁ (fl, x) * ((step (fl, x)).map (·.2.2)) p), tsum_bool]
    have hstep_snd : ∀ fl a q, ((step (fl, a, q)).map (fun ω => ω.2.2)) p =
        match fl with
        | true => (PMF.pure q) p
        | false => if ha : P₁ a then fiber₁ a ha p else (PMF.pure q) p := by
      intro fl a q
      cases fl with
      | true =>
        simp only [step, PMF.map_comp, Function.comp_def]
        exact DFunLike.congr_fun (PMF.map_const (μ₂ a) q) p
      | false =>
        dsimp only [step]
        split_ifs with ha
        · rw [hκ_snd a ha]
        · simp only [PMF.map_comp, Function.comp_def]
          exact DFunLike.congr_fun (PMF.map_const (μ₂ a) q) p
    have hfalse :
        (∑' x : α × γs, γ₁ (false, x) * ((step (false, x)).map (·.2.2)) p) =
          ∑' a : α, γ₁ (false, a, p) := by
      rw [tsum_prod (f := fun a q => γ₁ (false, a, q) * ((step (false, a, q)).map (·.2.2)) p)]
      refine tsum_congr fun a => ?_
      simp_rw [hstep_snd]
      by_cases ha : P₁ a
      · simp only [ha, ↓reduceDIte]
        rw [ENNReal.tsum_mul_right, ← fiberWeight_eq_tsum γ₁ a, ← hfib₁ a ha p]
      · simp only [ha, ↓reduceDIte, hzero₁ a p ha]
        exact tsum_eq_zero_iff.mpr fun q => by rw [hzero₁ a q ha, zero_mul]
    have htrue :
        (∑' x : α × γs, γ₁ (true, x) * ((step (true, x)).map (·.2.2)) p) =
          ∑' a : α, γ₁ (true, a, p) := by
      rw [tsum_prod (f := fun a q => γ₁ (true, a, q) * ((step (true, a, q)).map (·.2.2)) p)]
      refine tsum_congr fun a => ?_
      simp_rw [hstep_snd]
      rw [tsum_eq_single p]
      · simp [PMF.pure_apply]
      · intro q hq; simp [PMF.pure_apply, hq.symm]
    classical
    rw [hfalse, htrue, PMF.map_apply,
      tsum_prod (f := fun fl x => if p = (fl, x).2.2 then γ₁ (fl, x) else 0), tsum_bool]
    congr 1
    · rw [tsum_prod (f := fun a q => if p = q then γ₁ (false, a, q) else 0)]
      refine tsum_congr fun a => ?_; rw [tsum_eq_single p]; · simp
      · intro q hq; simp [hq.symm]
    · rw [tsum_prod (f := fun a q => if p = q then γ₁ (true, a, q) else 0)]
      refine tsum_congr fun a => ?_; rw [tsum_eq_single p]; · simp
      · intro q hq; simp [hq.symm]
  · have hκ_enn : ∀ a (ha : P₁ a),
        (κ a ha).toOuterMeasure {ω | ω.1 = true} ≤ ENNReal.ofReal ε₂ := fun a ha => by
      rw [← ENNReal.ofReal_toReal (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)]
      exact ENNReal.ofReal_le_ofReal (hκ_bad a ha)
    have hstep_le : ∀ ω₁ : Bool × α × γs,
        γ₁ ω₁ * (step ω₁).toOuterMeasure {ω | ω.1 = true} ≤
          (if ω₁.1 = true then γ₁ ω₁ else 0) +
            (if ω₁.1 = false then γ₁ ω₁ else 0) * ENNReal.ofReal ε₂ := by
      rintro ⟨fl, a, q⟩
      cases fl with
      | true =>
        have h1 : ((μ₂ a).map fun b => (true, b, q)).toOuterMeasure {ω | ω.1 = true} = 1 := by
          rw [PMF.toOuterMeasure_map_apply]
          have huniv : (fun b : β => (true, b, q)) ⁻¹' {ω : Bool × β × γs | ω.1 = true} =
              Set.univ := Set.eq_univ_of_forall fun _ => rfl
          rw [huniv, PMF.toOuterMeasure_apply]; simp [(μ₂ a).tsum_coe]
        simp [step, h1]
      | false =>
        dsimp only [step]
        by_cases ha : P₁ a
        · simp only [ha, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte, zero_add]
          gcongr; exact hκ_enn a ha
        · simp [hzero₁ a q ha]
    have hle_enn : γ.toOuterMeasure {ω | ω.1 = true} ≤
        γ₁.toOuterMeasure {ω | ω.1 = true} + ENNReal.ofReal ε₂ := by
      rw [PMF.toOuterMeasure_bind_apply]
      calc ∑' ω₁, γ₁ ω₁ * (step ω₁).toOuterMeasure {ω | ω.1 = true}
          ≤ ∑' ω₁, ((if ω₁.1 = true then γ₁ ω₁ else 0) +
              (if ω₁.1 = false then γ₁ ω₁ else 0) * ENNReal.ofReal ε₂) := tsum_le_tsum hstep_le
        _ = (∑' ω₁, if ω₁.1 = true then γ₁ ω₁ else 0) +
              (∑' ω₁, if ω₁.1 = false then γ₁ ω₁ else 0) * ENNReal.ofReal ε₂ := by
            rw [tsum_add, ENNReal.tsum_mul_right]
        _ = γ₁.toOuterMeasure {ω | ω.1 = true} +
              γ₁.toOuterMeasure {ω | ω.1 = false} * ENNReal.ofReal ε₂ := by
            congr 1
            · rw [PMF.toOuterMeasure_apply]; refine tsum_congr fun ω₁ => by
                by_cases h : ω₁.1 = true <;> simp [h]
            · congr 1; rw [PMF.toOuterMeasure_apply]; refine tsum_congr fun ω₁ => by
                by_cases h : ω₁.1 = false <;> simp [h]
        _ ≤ γ₁.toOuterMeasure {ω | ω.1 = true} + 1 * ENNReal.ofReal ε₂ := by
            gcongr; exact toOuterMeasure_le_one γ₁ _
        _ = γ₁.toOuterMeasure {ω | ω.1 = true} + ENNReal.ofReal ε₂ := by rw [one_mul]
    have hne1 := Cslib.Probability.PMF.toOuterMeasure_ne_top γ₁ {ω | ω.1 = true}
    have hne2 : ENNReal.ofReal ε₂ ≠ ⊤ := ENNReal.ofReal_ne_top
    calc (γ.toOuterMeasure {ω | ω.1 = true}).toReal
        ≤ (γ₁.toOuterMeasure {ω | ω.1 = true} + ENNReal.ofReal ε₂).toReal :=
          ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hne1, hne2⟩) hle_enn
      _ = (γ₁.toOuterMeasure {ω | ω.1 = true}).toReal + ε₂ := by
          rw [ENNReal.toReal_add hne1 hne2, ENNReal.toReal_ofReal hε₂]
  · intro b p
    rw [PMF.bind_apply, tsum_prod (f := fun fl x => γ₁ (fl, x) * step (fl, x) (false, b, p)),
      tsum_bool]
    have htrue : (∑' x : α × γs, γ₁ (true, x) * step (true, x) (false, b, p)) = 0 :=
      tsum_eq_zero_iff.mpr fun ⟨a, q⟩ => by
        have h0 : ((μ₂ a).map fun b' => (true, b', q)) (false, b, p) = 0 := by
          rw [PMF.map_apply]; exact tsum_eq_zero_iff.mpr fun _ => by simp
        simp [step, h0]
    rw [htrue, add_zero, tsum_prod (f :=
      fun a q => γ₁ (false, a, q) * step (false, a, q) (false, b, p))]
    refine tsum_congr fun a => ?_
    by_cases ha : P₁ a
    · simp only [step, ha, ↓reduceDIte]
      rw [ENNReal.tsum_mul_right, ← fiberWeight_eq_tsum γ₁ a]
    · simp only [step, ha, ↓reduceDIte]
      exact tsum_eq_zero_iff.mpr fun q => by rw [hzero₁ a q ha, zero_mul]

/-- Deriving uniform fiber equations and support transfer from the `coupleBind_exists` formula. -/
theorem uniformFiber_of_tsum_formula {α β γs : Type*}
    {γ₁ : PMF (Bool × α × γs)} {γ : PMF (Bool × β × γs)} {P₁ : α → Prop}
    [DecidablePred P₁] {κ : ∀ a, P₁ a → PMF (Bool × β × γs)}
    (hform : ∀ b p, γ (false, b, p) = ∑' a : α,
      if ha : P₁ a then γ₁.toOuterMeasure {ω | ω.1 = false ∧ ω.2.1 = a} * κ a ha (false, b, p)
      else 0)
    (P₂ : β → Prop) (fiber₂ : ∀ b, P₂ b → PMF γs)
    (hκ_supp : ∀ a (ha : P₁ a) b p, κ a ha (false, b, p) ≠ 0 → P₂ b)
    (hκ_fib : ∀ a (ha : P₁ a) b (hb : P₂ b) p, κ a ha (false, b, p) =
      (κ a ha).toOuterMeasure {ω | ω.1 = false ∧ ω.2.1 = b} * fiber₂ b hb p) :
    (∀ b p, γ (false, b, p) ≠ 0 → ∃ (a : α) (ha : P₁ a), κ a ha (false, b, p) ≠ 0) ∧
    (∀ b p, γ (false, b, p) ≠ 0 → P₂ b) ∧
    (∀ b (hb : P₂ b) p, γ (false, b, p) =
      γ.toOuterMeasure {ω | ω.1 = false ∧ ω.2.1 = b} * fiber₂ b hb p) := by
  have hne_ex : ∀ b p, γ (false, b, p) ≠ 0 → ∃ (a : α) (ha : P₁ a), κ a ha (false, b, p) ≠ 0 := by
    intro b p hne
    rw [hform b p] at hne
    have hex : ∃ a : α, (if ha : P₁ a then
        γ₁.toOuterMeasure {ω | ω.1 = false ∧ ω.2.1 = a} * κ a ha (false, b, p) else 0) ≠ 0 := by
      by_contra hall; push Not at hall; exact hne (tsum_eq_zero_iff.mpr hall)
    obtain ⟨a, ha_ne⟩ := hex
    by_cases ha : P₁ a
    · simp only [ha, ↓reduceDIte, mul_ne_zero_iff] at ha_ne
      exact ⟨a, ha, ha_ne.2⟩
    · simp [ha] at ha_ne
  refine ⟨hne_ex, fun b p hne => ?_, fun b hb p => ?_⟩
  · obtain ⟨a, ha, hκne⟩ := hne_ex b p hne
    exact hκ_supp a ha b p hκne
  · let c : ENNReal := ∑' a : α, if ha : P₁ a then
      γ₁.toOuterMeasure {ω | ω.1 = false ∧ ω.2.1 = a} *
        (κ a ha).toOuterMeasure {ω | ω.1 = false ∧ ω.2.1 = b} else 0
    have hmul : ∀ q : γs, γ (false, b, q) = c * fiber₂ b hb q := fun q => by
      rw [hform b q]; dsimp only [c]; rw [← ENNReal.tsum_mul_right]
      refine tsum_congr fun a => ?_
      by_cases ha : P₁ a
      · simp only [ha, ↓reduceDIte, hκ_fib a ha b hb q, mul_assoc]
      · simp only [ha, ↓reduceDIte, zero_mul]
    rw [fiberWeight_eq_of_mul γ b c (fiber₂ b hb) hmul]; exact hmul p

private theorem uniformOfFinset_gadgetPreimage_map_swap {n b : ℕ}
    (𝒳 𝒴 : Finset (Fin n → BitString b)) (z : Fin n → Bool)
    (h1 : (gadgetPreimage 𝒳 𝒴 z).Nonempty) (h2 : (gadgetPreimage 𝒴 𝒳 z).Nonempty) :
    (PMF.uniformOfFinset (gadgetPreimage 𝒳 𝒴 z) h1).map Prod.swap =
      PMF.uniformOfFinset (gadgetPreimage 𝒴 𝒳 z) h2 := by
  ext p
  rw [PMF.map_apply]
  have hcard_eq : (gadgetPreimage 𝒳 𝒴 z).card = (gadgetPreimage 𝒴 𝒳 z).card := by
    refine Finset.card_bij (fun q _ => q.swap) ?_ ?_ ?_
    · intro q hq; rw [mem_gadgetPreimage] at hq ⊢
      refine ⟨hq.2.1, hq.1, ?_⟩; rw [← hq.2.2]; funext i; simp [gadgetN_apply, dotProduct_comm]
    · intro _ _ _ _ h12; exact Prod.swap_injective h12
    · intro q hq; rw [mem_gadgetPreimage] at hq
      refine ⟨q.swap, ?_, Prod.swap_swap q⟩; rw [mem_gadgetPreimage]
      refine ⟨hq.2.1, hq.1, ?_⟩; rw [← hq.2.2]; funext i; simp [gadgetN_apply, dotProduct_comm]
  have hmem_iff : p.swap ∈ gadgetPreimage 𝒳 𝒴 z ↔ p ∈ gadgetPreimage 𝒴 𝒳 z := by
    simp only [mem_gadgetPreimage, Prod.fst_swap, Prod.snd_swap]
    have hdot : gadgetN n b p.2 p.1 = gadgetN n b p.1 p.2 := by
      funext i; simp [gadgetN_apply, dotProduct_comm]
    rw [hdot]; tauto
  rw [tsum_eq_single p.swap]
  · simp [Cslib.Probability.PMF.uniformOfFinset_apply, hcard_eq, hmem_iff]
  · intro q hq
    have hpq : p ≠ q.swap := fun h => hq (by rw [h, Prod.swap_swap])
    simp only [hpq, ↓reduceIte]

/-- Conditionally swap the Alice/Bob components of an input pair. -/
def swapIf {n b : ℕ} (swapped : Bool) (p : Pair n b) : Pair n b :=
  if swapped then p.swap else p

private theorem swapIf_involutive {n b : ℕ} (swapped : Bool) (p : Pair n b) :
    swapIf swapped (swapIf swapped p) = p := by
  cases swapped <;> simp [swapIf]

/-- Pushing the uniform distribution on a gadget preimage through `swapIf`. -/
theorem uniformOfFinset_gadgetPreimage_map_swapIf {n b : ℕ} (swapped : Bool)
    (𝒳 𝒴 : Finset (Fin n → BitString b)) (z : Fin n → Bool)
    (h1 : (gadgetPreimage 𝒳 𝒴 z).Nonempty)
    (h2 : (gadgetPreimage (if swapped then 𝒴 else 𝒳) (if swapped then 𝒳 else 𝒴) z).Nonempty) :
    (PMF.uniformOfFinset (gadgetPreimage 𝒳 𝒴 z) h1).map (swapIf swapped) =
      PMF.uniformOfFinset
        (gadgetPreimage (if swapped then 𝒴 else 𝒳) (if swapped then 𝒳 else 𝒴) z) h2 := by
  cases swapped with
  | false =>
    have hf : swapIf (n := n) (b := b) false = id := funext fun _ => rfl
    simp only [Bool.false_eq_true, ↓reduceIte, hf]; exact PMF.map_id _
  | true =>
    have hf : swapIf (n := n) (b := b) true = Prod.swap := funext fun _ => rfl
    simp only [↓reduceIte, hf]; exact uniformOfFinset_gadgetPreimage_map_swap 𝒳 𝒴 z h1 h2

private theorem map_swapIf_apply {n b : ℕ} (swapped : Bool) (U : PMF (Pair n b)) (p : Pair n b) :
    (U.map (swapIf swapped)) p = U (swapIf swapped p) := by
  rw [PMF.map_apply, tsum_eq_single (swapIf swapped p)]
  · simp [swapIf_involutive]
  · intro q hq
    have hne : p ≠ swapIf swapped q := fun h => hq (by rw [h, swapIf_involutive])
    simp only [hne, ↓reduceIte]

private theorem map_coupling_swapIf {n b : ℕ} {α : Type*} (swapped : Bool)
    (γ : PMF (Bool × α × Pair n b)) (P : α → Prop) (fiber : ∀ a, P a → PMF (Pair n b))
    (hsupp : ∀ a q, γ (false, a, q) ≠ 0 → P a)
    (hfib : ∀ a (ha : P a) q, γ (false, a, q) =
      γ.toOuterMeasure {ω | ω.1 = false ∧ ω.2.1 = a} * fiber a ha q) :
    let γ' := γ.map fun ω => (ω.1, ω.2.1, swapIf swapped ω.2.2)
    (∀ a p, γ' (false, a, p) = γ (false, a, swapIf swapped p)) ∧
    (∀ a p, γ' (false, a, p) ≠ 0 → P a) ∧
    (∀ a (ha : P a) p, γ' (false, a, p) =
      γ'.toOuterMeasure {ω | ω.1 = false ∧ ω.2.1 = a} * ((fiber a ha).map (swapIf swapped)) p) := by
  intro γ'
  have hpt : ∀ a q, γ' (false, a, q) = γ (false, a, swapIf swapped q) := by
    intro a q
    rw [PMF.map_apply, tsum_eq_single (false, a, swapIf swapped q)]
    · simp [swapIf_involutive]
    · intro ⟨fl, a', r⟩ hne
      have heq : (false, a, q) ≠ (fl, a', swapIf swapped r) := by
        intro h
        have h1 : fl = false := (congrArg Prod.fst h).symm
        have h2 : a' = a := (congrArg (fun w => w.2.1) h).symm
        have h3 : q = swapIf swapped r := congrArg (fun w => w.2.2) h
        exact hne (Prod.ext h1 (Prod.ext h2 (by rw [h3, swapIf_involutive])))
      simp only [heq, ↓reduceIte]
  refine ⟨hpt, fun a p hne => hsupp a (swapIf swapped p) (hpt a p ▸ hne), fun a ha p => ?_⟩
  have hmul : ∀ q, γ' (false, a, q) =
      γ.toOuterMeasure {ω | ω.1 = false ∧ ω.2.1 = a} * ((fiber a ha).map (swapIf swapped)) q :=
    fun q => by rw [hpt a q, hfib a ha (swapIf swapped q), map_swapIf_apply]
  rw [fiberWeight_eq_of_mul γ' a _ ((fiber a ha).map (swapIf swapped)) hmul]
  exact hmul p

private theorem subset_filter_coupling {γs : Type*}
    {A B : Finset γs} (hA : A.Nonempty) (hB : B.Nonempty) (hAB : A ⊆ B) :
    ∃ γ : PMF (Bool × Unit × γs),
      γ.map (fun ω => ω.2.1) = PMF.pure () ∧
      γ.map (fun ω => ω.2.2) = PMF.uniformOfFinset B hB ∧
      (γ.toOuterMeasure {ω | ω.1 = true}).toReal =
        ((PMF.uniformOfFinset B hB).toOuterMeasure {p | p ∉ A}).toReal ∧
      (∀ p, γ (false, (), p) =
        γ.toOuterMeasure {ω | ω.1 = false ∧ ω.2.1 = ()} *
          PMF.uniformOfFinset A hA p) := by
  classical
  set U_B := PMF.uniformOfFinset B hB
  set U_A := PMF.uniformOfFinset A hA
  let γ : PMF (Bool × Unit × γs) := U_B.map fun p => (decide (p ∉ A), (), p)
  refine ⟨γ, ?_, ?_, ?_, ?_⟩
  · rw [PMF.map_comp]; exact PMF.map_const U_B ()
  · rw [PMF.map_comp]; exact PMF.map_id U_B
  · rw [PMF.toOuterMeasure_map_apply]; congr 2; ext p; simp
  · have hmul : ∀ p : γs, γ (false, (), p) =
        ((A.card : ENNReal) * (B.card : ENNReal)⁻¹) * U_A p := by
      intro p
      rw [PMF.map_apply, tsum_eq_single p]
      · by_cases hpA : p ∈ A
        · have hpB : p ∈ B := hAB hpA
          have hA_ne : (A.card : ENNReal) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hA).ne'
          simp only [hpA, not_true_eq_false, decide_false, ↓reduceIte,
            Cslib.Probability.PMF.uniformOfFinset_apply, hpB, U_B, U_A]
          rw [mul_comm (A.card : ENNReal), mul_assoc,
            ENNReal.mul_inv_cancel hA_ne (ENNReal.natCast_ne_top _), mul_one]
        · simp [hpA, U_A, Cslib.Probability.PMF.uniformOfFinset_apply]
      · intro q hq
        have hne : (false, (), p) ≠ (decide (q ∉ A), (), q) :=
          fun h => hq (congrArg (fun x => x.2.2) h).symm
        simp only [hne, ↓reduceIte]
    rw [fiberWeight_eq_of_mul γ () ((A.card : ENNReal) * (B.card : ENNReal)⁻¹) U_A hmul]
    exact hmul

/-- Maximal coupling of a finite-index distribution `p` with the uniform distribution on a
partitioned finite set `B`, decomposing the good event into uniform fibers. -/
theorem partition_maximal_coupling {ι γs : Type*} [Fintype ι] [DecidableEq ι]
    (p : PMF ι) (B : Finset γs) (hB : B.Nonempty) (f : γs → ι) (badIdx : ι → Prop) :
    ∃ γ : PMF (Bool × ι × γs),
      γ.map (fun ω => ω.2.1) = p ∧
      γ.map (fun ω => ω.2.2) = PMF.uniformOfFinset B hB ∧
      (γ.toOuterMeasure {ω | ω.1 = true}).toReal ≤
        dist p ((PMF.uniformOfFinset B hB).map f) + (p.toOuterMeasure {i | badIdx i}).toReal ∧
      (∀ i q, γ (false, i, q) ≠ 0 →
        ¬ badIdx i ∧ (B.filter fun x => f x = i).Nonempty) ∧
      (∀ i (h : ¬ badIdx i ∧ (B.filter fun x => f x = i).Nonempty) q, γ (false, i, q) =
        γ.toOuterMeasure {ω | ω.1 = false ∧ ω.2.1 = i} *
          PMF.uniformOfFinset (B.filter fun x => f x = i) h.2 q) := by
  set U_B := PMF.uniformOfFinset B hB
  set q_idx : PMF ι := U_B.map f
  let fib : ι → Finset γs := fun j => B.filter fun x => f x = j
  obtain ⟨γ_idx, hfst, hsnd, hdis⟩ := exists_maximal_coupling p q_idx
  have hq_zero : ∀ j, ¬ (fib j).Nonempty → q_idx j = 0 := fun j hne => by
    rw [PMF.map_apply]
    refine tsum_eq_zero_iff.mpr fun x => ?_
    by_cases hxB : x ∈ B
    · have hfx : j ≠ f x := fun h => hne ⟨x, Finset.mem_filter.mpr ⟨hxB, h.symm⟩⟩
      simp only [hfx, ↓reduceIte]
    · simp [U_B, Cslib.Probability.PMF.uniformOfFinset_apply, hxB]
  have hidx_zero : ∀ i j, ¬ (fib j).Nonempty → γ_idx (i, j) = 0 := fun i j hne => by
    have hle : γ_idx (i, j) ≤ q_idx j := by
      rw [← hsnd, PMF.map_apply]
      simpa using le_tsum (fun ab : ι × ι =>
        @ite ℝ≥0∞ (j = ab.2) (Classical.propDecidable _) (γ_idx ab) 0) (i, j)
    rw [hq_zero j hne, nonpos_iff_eq_zero] at hle; exact hle
  have ⟨x₀, _⟩ := hB
  let lift : ι × ι → PMF (Bool × ι × γs) := fun ij =>
    if h : (fib ij.2).Nonempty then
      (PMF.uniformOfFinset (fib ij.2) h).map fun x =>
        (@decide (ij.1 ≠ ij.2 ∨ badIdx ij.1) (Classical.propDecidable _), ij.1, x)
    else PMF.pure (true, ij.1, x₀)
  let γ : PMF (Bool × ι × γs) := γ_idx.bind lift
  refine ⟨γ, ?_, ?_, ?_, ?_, ?_⟩
  · rw [PMF.map_bind]
    have hlift_fst : ∀ ij : ι × ι, (lift ij).map (fun ω => ω.2.1) = PMF.pure ij.1 := fun ij => by
      dsimp only [lift]; split_ifs with h
      · rw [PMF.map_comp]; exact PMF.map_const _ ij.1
      · simp
    simp_rw [hlift_fst]; exact hfst
  · classical
    ext x
    rw [PMF.map_bind, PMF.bind_apply,
      tsum_prod (f := fun i j => γ_idx (i, j) * ((lift (i, j)).map (·.2.2)) x), tsum_comm]
    have hinner : ∀ j : ι,
        (∑' i : ι, γ_idx (i, j) * ((lift (i, j)).map (·.2.2)) x) =
          if x ∈ fib j then U_B x else 0 := by
      intro j
      by_cases hne : (fib j).Nonempty
      · have hlift_snd : ∀ i : ι, ((lift (i, j)).map (·.2.2)) x =
            PMF.uniformOfFinset (fib j) hne x := fun i => by
          simp only [lift, hne, ↓reduceDIte, PMF.map_comp, Function.comp_def]
          exact DFunLike.congr_fun (PMF.map_id _) x
        simp_rw [hlift_snd, ENNReal.tsum_mul_right]
        have hcol : (∑' i : ι, γ_idx (i, j)) = q_idx j := by
          rw [← hsnd, PMF.map_apply,
            tsum_prod (f := fun i j' =>
              @ite ℝ≥0∞ (j = j') (Classical.propDecidable _) (γ_idx (i, j')) 0),
            tsum_comm]
          symm; rw [tsum_eq_single j]
          · refine tsum_congr fun i => by simp
          · intro j' hj'; exact tsum_eq_zero_iff.mpr fun i => by simp [hj'.symm]
        have hqj : q_idx j = ((fib j).card : ENNReal) * (B.card : ENNReal)⁻¹ := by
          rw [← _root_.PMF.toOuterMeasure_apply_singleton, _root_.PMF.toOuterMeasure_map_apply,
            PMF.toOuterMeasure_apply]
          have hfin : (∑' y : γs, Set.indicator (f ⁻¹' {j}) (⇑U_B) y) =
              ∑ _y ∈ fib j, (B.card : ENNReal)⁻¹ := by
            rw [tsum_eq_sum (s := fib j)]
            · refine Finset.sum_congr rfl fun y hy => ?_
              have hyB := (Finset.mem_filter.mp hy).1
              have hfy := (Finset.mem_filter.mp hy).2
              rw [Set.indicator_of_mem (show y ∈ f ⁻¹' {j} from hfy)]
              simp [U_B, Cslib.Probability.PMF.uniformOfFinset_apply, hyB]
            · intro y hy
              by_cases hyB : y ∈ B
              · exact Set.indicator_of_notMem (fun h => hy (Finset.mem_filter.mpr ⟨hyB, h⟩)) _
              · by_cases hfy : y ∈ f ⁻¹' {j}
                · rw [Set.indicator_of_mem hfy]; simp [U_B,
                  Cslib.Probability.PMF.uniformOfFinset_apply, hyB]
                · exact Set.indicator_of_notMem hfy _
          rw [hfin, Finset.sum_const, nsmul_eq_mul]
        rw [hcol, hqj]
        by_cases hxf : x ∈ fib j
        · have hxB := (Finset.mem_filter.mp hxf).1
          have hcard_ne : ((fib j).card : ENNReal) ≠ 0 := by
            exact_mod_cast (Finset.card_pos.mpr hne).ne'
          simp only [hxf, ↓reduceIte, Cslib.Probability.PMF.uniformOfFinset_apply, hxB, U_B]
          rw [mul_comm ((fib j).card : ENNReal), mul_assoc,
            ENNReal.mul_inv_cancel hcard_ne (ENNReal.natCast_ne_top _), mul_one]
        · simp [hxf, Cslib.Probability.PMF.uniformOfFinset_apply]
      · have hnot : x ∉ fib j := fun hx => hne ⟨x, hx⟩
        simp only [hnot, ↓reduceIte]
        exact tsum_eq_zero_iff.mpr fun i => by rw [hidx_zero i j hne, zero_mul]
    simp_rw [hinner]
    rw [tsum_eq_single (f x)]
    · by_cases hxB : x ∈ B
      · have hmem : x ∈ fib (f x) := Finset.mem_filter.mpr ⟨hxB, rfl⟩
        simp only [hmem, ↓reduceIte]
      · have hnot : x ∉ fib (f x) := fun h => hxB (Finset.mem_filter.mp h).1
        simp only [hnot, ↓reduceIte, U_B, Cslib.Probability.PMF.uniformOfFinset_apply, hxB]
    · intro j hj
      have hnot : x ∉ fib j := fun h => hj (Finset.mem_filter.mp h).2.symm
      simp only [hnot, ↓reduceIte]
  · have hbad_eq : γ.toOuterMeasure {ω | ω.1 = true} =
        γ_idx.toOuterMeasure ({ij | ij.1 ≠ ij.2} ∪ {ij | badIdx ij.1}) := by
      rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_apply]
      refine tsum_congr fun ij => ?_
      by_cases hne : (fib ij.2).Nonempty
      · simp only [lift, hne, ↓reduceDIte, PMF.toOuterMeasure_map_apply]
        by_cases hbad : ij.1 ≠ ij.2 ∨ badIdx ij.1
        · have huniv : (fun x : γs =>
              (@decide (ij.1 ≠ ij.2 ∨ badIdx ij.1) (Classical.propDecidable _), ij.1, x)) ⁻¹'
              {ω | ω.1 = true} = Set.univ := Set.eq_univ_of_forall fun _ => by simp [hbad]
          have hmem : ij ∈ ({ij : ι × ι | ij.1 ≠ ij.2} ∪ {ij | badIdx ij.1}) := hbad
          rw [huniv, PMF.toOuterMeasure_apply, Set.indicator_of_mem hmem]
          simp only [Set.indicator_univ, (PMF.uniformOfFinset (fib ij.2) hne).tsum_coe, mul_one]
        · have hempty : (fun x : γs =>
              (@decide (ij.1 ≠ ij.2 ∨ badIdx ij.1) (Classical.propDecidable _), ij.1, x)) ⁻¹'
              {ω | ω.1 = true} = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun _ => by simp [hbad]
          have hnot : ij ∉ ({ij : ι × ι | ij.1 ≠ ij.2} ∪ {ij | badIdx ij.1}) := hbad
          rw [hempty, Set.indicator_of_notMem hnot]; simp
      · rw [hidx_zero ij.1 ij.2 hne, zero_mul]
        by_cases hmem : ij ∈ ({ij : ι × ι | ij.1 ≠ ij.2} ∪ {ij | badIdx ij.1})
        · simp [Set.indicator_of_mem hmem, hidx_zero ij.1 ij.2 hne]
        · simp [Set.indicator_of_notMem hmem]
    rw [hbad_eq]
    calc (γ_idx.toOuterMeasure ({ij | ij.1 ≠ ij.2} ∪ {ij | badIdx ij.1})).toReal
        ≤ (γ_idx.toOuterMeasure {ij | ij.1 ≠ ij.2}).toReal +
            (γ_idx.toOuterMeasure {ij | badIdx ij.1}).toReal :=
          toOuterMeasure_union_toReal_le γ_idx _ _
      _ = dist p q_idx + (p.toOuterMeasure {i | badIdx i}).toReal := by
          rw [hdis, ← hfst, PMF.toOuterMeasure_map_apply]; rfl
  · intro i x hne
    by_contra hnot
    apply hne
    rw [PMF.bind_apply]
    refine tsum_eq_zero_iff.mpr fun ⟨i', j'⟩ => ?_
    by_cases hne' : (fib j').Nonempty
    · simp only [lift, hne', ↓reduceDIte, PMF.map_apply]
      rw [tsum_eq_zero_iff.mpr fun z => ?_, mul_zero]
      have hne'' : (false, i, x) ≠
          (@decide (i' ≠ j' ∨ badIdx i') (Classical.propDecidable _), i', z) := by
        intro heq
        have h1 : @decide (i' ≠ j' ∨ badIdx i') (Classical.propDecidable _) = false :=
          (congrArg Prod.fst heq).symm
        have h2 : i' = i := (congrArg (fun w => w.2.1) heq).symm
        rw [decide_eq_false_iff_not, not_or, not_not] at h1
        subst h2; rw [← h1.1] at hne'; exact hnot ⟨h1.2, hne'⟩
      simp only [hne'', ↓reduceIte]
    · rw [hidx_zero i' j' hne', zero_mul]
  · intro i h x
    have hi : (fib i).Nonempty := h.2
    have hmul : ∀ y : γs, γ (false, i, y) =
        γ_idx (i, i) * PMF.uniformOfFinset (fib i) hi y := fun y => by
      rw [PMF.bind_apply, tsum_eq_single (i, i)]
      · simp only [lift, hi, ↓reduceDIte, ne_eq, not_true_eq_false, h.1, or_self, decide_false]
        rw [PMF.map_apply, tsum_eq_single y]
        · simp
        · intro z hz
          have hne : (false, i, y) ≠ (false, i, z) :=
            fun heq => hz (congrArg (fun w => w.2.2) heq).symm
          simp only [hne, ↓reduceIte]
      · intro ⟨i', j'⟩ hij
        by_cases hne : (fib j').Nonempty
        · simp only [lift, hne, ↓reduceDIte, PMF.map_apply]
          rw [tsum_eq_zero_iff.mpr fun z => ?_, mul_zero]
          have hne' : (false, i, y) ≠
              (@decide (i' ≠ j' ∨ badIdx i') (Classical.propDecidable _), i', z) := by
            intro heq
            have h1 : @decide (i' ≠ j' ∨ badIdx i') (Classical.propDecidable _) = false :=
              (congrArg Prod.fst heq).symm
            have h2 : i' = i := (congrArg (fun w => w.2.1) heq).symm
            rw [decide_eq_false_iff_not, not_or, not_not] at h1
            exact hij (Prod.ext h2 (h1.1.symm.trans h2))
          simp only [hne', ↓reduceIte]
        · rw [hidx_zero i' j' hne, zero_mul]
    rw [fiberWeight_eq_of_mul γ i (γ_idx (i, i)) (PMF.uniformOfFinset (fib i) hi) hmul]
    exact hmul x

/-! ### 2. Base-case and prefix coupling lemmas for `restoreLoop` -/

private theorem not_isEtaBadOn_empty' {n b : ℕ} (η : ℝ) (Y : PMF (Fin n → BitString b))
    (α : Fin n → BitString b) : ¬ IsEtaBadOn η ∅ Y α := by
  rw [isEtaBadOn_iff]; rintro ⟨I, hI, σ, hbad⟩
  have hI0 : I = ∅ := Finset.subset_empty.mp hI; subst hI0
  rcases hbad with hprob | ⟨hE, hnot⟩
  · have hEv : gadgetEvent (∅ : Finset (Fin n)) α σ = Set.univ :=
      Set.eq_univ_of_forall fun _ i => False.elim (Finset.notMem_empty i.1 i.2)
    have huniv : Y.toOuterMeasure Set.univ = 1 := by
      rw [PMF.toOuterMeasure_apply]; simp only [Set.indicator_univ]; exact Y.tsum_coe
    rw [hEv, huniv, ENNReal.toReal_one] at hprob
    simp only [Finset.card_empty, CharP.cast_eq_zero, zero_add] at hprob; norm_num at hprob
  · apply hnot; rw [isDeltaDenseCoords_iff]; intro J hJ
    have hJ0 : J = ∅ := Finset.subset_empty.mp (hJ.trans (by simp)); subst hJ0
    simpa using PMF.minEntropy_nonneg _

/-- Every distribution is trivially `δ`-dense on the empty coordinate set. -/
theorem isDeltaDenseOn_empty' {n b : ℕ} {δ : ℝ} (X : PMF (Fin n → BitString b)) :
    IsDeltaDenseOn b δ ∅ X := by
  rw [isDeltaDenseOn_iff]; intro I hI
  rw [Finset.subset_empty.mp hI]; simpa using PMF.minEntropy_nonneg _

/-- Restricting a consistent partial assignment by fixing coordinates to match `z` stays
consistent with `z`. -/
theorem isConsistent_assign_restrict {n : ℕ} {ρ : Restriction n} {z : Fin n → Bool}
    (hz : IsConsistent ρ z) (I : Finset (Fin n)) :
    IsConsistent (ρ.assign I (fun j => if _ : j ∈ I then z j else false)) z := by
  rw [isConsistent_iff] at hz ⊢
  intro j v hv
  by_cases hj : j ∈ I
  · have hassign : (ρ.assign I (fun j => if _ : j ∈ I then z j else false)) j = some (z j) := by
      simp [hj]
    rw [hassign] at hv; exact Option.some.inj hv
  · rw [PartialAssignment.assign_of_notMem hj] at hv; exact hz j v hv

/-- When all `x ∈ P` agree with `α` on `I`, restricting `𝒴` to inner-product matches with `α` on
`I` does not change `gadgetPreimage P 𝒴 z`. -/
theorem gadgetPreimage_eq_filter_of_fixed {n b : ℕ}
    {P 𝒴 : Finset (Fin n → BitString b)} {I : Finset (Fin n)} {α : Fin n → BitString b}
    (hfixed : ∀ x ∈ P, ∀ j ∈ I, x j = α j) (z : Fin n → Bool) :
    gadgetPreimage P 𝒴 z =
      gadgetPreimage P
        (𝒴.filter fun y => ∀ j : I, innerProdGadget b (α j.1) (y j.1) = z j.1) z := by
  ext ⟨x, y⟩; simp only [mem_gadgetPreimage, Finset.mem_filter]
  constructor
  · rintro ⟨hx, hy, hg⟩; refine ⟨hx, ⟨hy, fun j => ?_⟩, hg⟩
    rw [← hfixed x hx j.1 j.2]; exact congrFun hg j.1
  · rintro ⟨hx, ⟨hy, _⟩, hg⟩; exact ⟨hx, hy, hg⟩

private theorem piecePMF_tailProb_lt_le {n b : ℕ} {F : Finset (Fin n)}
    {𝒳' : Finset (Fin n → BitString b)} (h𝒳' : 𝒳'.Nonempty)
    {pieces : List (ProjDensityPiece n b F)} (hpieces : IsProjDensityPartition F 𝒳' pieces)
    (hlen : 0 < pieces.length) {τ_tail : ℝ} (hτ_tail : 0 ≤ τ_tail) :
    (((PMF.uniformOfFinset 𝒳' h𝒳').map (pieceOf pieces hlen)).toOuterMeasure
      {i | tailProb pieces 𝒳' i < τ_tail}).toReal ≤ τ_tail := by
  classical
  set S : Finset (Fin pieces.length) := Finset.univ.filter fun i => tailProb pieces 𝒳' i < τ_tail
  have hpiece_val : ∀ i : Fin pieces.length,
      (((PMF.uniformOfFinset 𝒳' h𝒳').map (pieceOf pieces hlen)) i).toReal =
        ((pieces[i]).part.card : ℝ) / (𝒳'.card : ℝ) := fun i => by
    rw [← _root_.PMF.toOuterMeasure_apply_singleton, _root_.PMF.toOuterMeasure_map_apply,
      Cslib.Probability.PMF.toOuterMeasure_uniformOfFinset_toReal]
    have hfilt : 𝒳'.filter (fun x => x ∈ pieceOf pieces hlen ⁻¹' {i}) = (pieces[i]).part := by
      ext x; simp only [Finset.mem_filter, Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hx, hpi⟩; exact (pieceOf_eq_iff hpieces hlen hx i).mp hpi
      · intro hxi; have hx := hpieces.part_subset i hxi
        exact ⟨hx, (pieceOf_eq_iff hpieces hlen hx i).mpr hxi⟩
    rw [hfilt]
  rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal, ← Finset.sum_filter]
  by_cases hS : S.Nonempty
  · obtain ⟨i₀, hi₀S, hi₀min⟩ := Finset.exists_min_image S id hS
    have hsub : S ⊆ Finset.univ.filter (fun j : Fin pieces.length => i₀ ≤ j) :=
      fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ j, hi₀min j hj⟩
    have hsum_le :
        ∑ i ∈ S, (((PMF.uniformOfFinset 𝒳' h𝒳').map (pieceOf pieces hlen)) i).toReal ≤
          tailProb pieces 𝒳' i₀ := by
      simp_rw [hpiece_val]
      have htail : tailProb pieces 𝒳' i₀ =
          (∑ j : Fin pieces.length with i₀ ≤ j, ((pieces[j]).part.card : ℝ)) / (𝒳'.card : ℝ) :=
        rfl
      rw [htail, Finset.sum_div]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    exact hsum_le.trans (Finset.mem_filter.mp hi₀S).2.le
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    have hfilt_eq : Finset.univ.filter (fun i => i ∈ {j | tailProb pieces 𝒳' j < τ_tail}) = S := by
      ext i; simp [S]
    rw [hfilt_eq, hS, Finset.sum_empty]; exact hτ_tail

private theorem step1_filter_bad_le {n b : ℕ} (hn : 2 ≤ n)
    (hb : (40000 : ℝ) * Real.logb 2 n ≤ (b : ℝ)) (ρ : Restriction n)
    {𝒳 𝒴 𝒳' : Finset (Fin n → BitString b)} (h𝒳 : 𝒳.Nonempty) (h𝒴 : 𝒴.Nonempty)
    (hX : IsDeltaDenseOn b 0.44 (freeCoords ρ) (PMF.uniformOfFinset 𝒳 h𝒳))
    (hY : IsDeltaDenseOn b 0.9 (freeCoords ρ) (PMF.uniformOfFinset 𝒴 h𝒴))
    (hfix : ∀ x ∈ 𝒳, ∀ y ∈ 𝒴, ∀ i ∈ fixCoords ρ, ∀ v : Bool,
      ρ i = some v → innerProdGadget b (x i) (y i) = v)
    (z : Fin n → Bool) (hz : IsConsistent ρ z)
    (hPre_unsw : (gadgetPreimage 𝒳 𝒴 z).Nonempty)
    (h𝒳'_mem : ∀ x, x ∈ 𝒳' ↔ x ∈ 𝒳 ∧
      ¬ IsEtaBadOn (0.9 / 2.01) (freeCoords ρ) (PMF.uniformOfFinset 𝒴 h𝒴) x)
    (hbadX : ((PMF.uniformOfFinset 𝒳 h𝒳).toOuterMeasure
      {x | IsEtaBadOn (0.9 / 2.01) (freeCoords ρ) (PMF.uniformOfFinset 𝒴 h𝒴) x}).toReal ≤
      (2 : ℝ) ^ (-((0.01 : ℝ) * b))) :
    ((PMF.uniformOfFinset (gadgetPreimage 𝒳 𝒴 z) hPre_unsw).toOuterMeasure
      {p | p ∉ gadgetPreimage 𝒳' 𝒴 z}).toReal ≤
      2 * (2 : ℝ) ^ (-((0.01 : ℝ) * b)) := by
  classical
  set badPred := fun x => IsEtaBadOn (0.9 / 2.01) (freeCoords ρ) (PMF.uniformOfFinset 𝒴 h𝒴) x
  set U := PMF.uniformOfFinset (gadgetPreimage 𝒳 𝒴 z) hPre_unsw
  have hset_eq : U.toOuterMeasure {p | p ∉ gadgetPreimage 𝒳' 𝒴 z} =
      (U.map Prod.fst).toOuterMeasure {x | badPred x} := by
    rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
    refine tsum_congr fun p => ?_
    by_cases hp : p ∈ gadgetPreimage 𝒳 𝒴 z
    · have hiff : p ∉ gadgetPreimage 𝒳' 𝒴 z ↔ badPred p.1 := by
        rw [mem_gadgetPreimage] at hp ⊢
        simp only [h𝒳'_mem, hp.1, hp.2.1, hp.2.2, true_and, and_true, not_not, badPred]
      by_cases hb' : badPred p.1
      · rw [Set.indicator_of_mem (hiff.mpr hb'), Set.indicator_of_mem hb']
      · rw [Set.indicator_of_notMem (fun h => hb' (hiff.mp h)), Set.indicator_of_notMem hb']
    · have h0 : U p = 0 := by simp [U, Cslib.Probability.PMF.uniformOfFinset_apply, hp]
      by_cases h1 : p ∉ gadgetPreimage 𝒳' 𝒴 z <;> by_cases h2 : badPred p.1
      · rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2, h0]
      · rw [Set.indicator_of_mem h1, Set.indicator_of_notMem h2, h0]
      · rw [Set.indicator_of_notMem h1, Set.indicator_of_mem h2, h0]
      · rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
  have hmarg : dist (U.map Prod.fst) (PMF.uniformOfFinset 𝒳 h𝒳) ≤ (2 : ℝ) ^ (-((0.01 : ℝ) * b)) :=
    (uniformMarginals_dist_le_rpow_of_sum_dense hn hb 𝒳 𝒴 h𝒳 h𝒴 ρ
      (by norm_num) hX hY hfix z hz hPre_unsw).1
  rw [hset_eq]
  have htri := toOuterMeasure_toReal_le_add_dist (U.map Prod.fst)
    (PMF.uniformOfFinset 𝒳 h𝒳) {x | badPred x}
  linarith

/-- Trivial zero-error coupling for a deterministic leaf state `some st'`. -/
theorem pure_state_coupling {n b : ℕ} (hn : 2 ≤ n)
    (hb : (40000 : ℝ) * Real.logb 2 n ≤ (b : ℝ))
    (z : Fin n → Bool) (st' : SimState n b) (hz' : IsConsistent st'.ρ z)
    (U : PMF (Pair n b))
    (hU : U = PMF.uniformOfFinset (gadgetPreimage st'.𝒳 st'.𝒴 z)
      (statePreimageNonempty hn hb st' z hz')) :
    let γ : PMF (Bool × Option (SimState n b) × Pair n b) := U.map fun p => (false, some st', p)
    γ.map (fun ω => ω.2.1) = PMF.pure (some st') ∧
    γ.map (fun ω => ω.2.2) = U ∧
    (γ.toOuterMeasure {ω | ω.1 = true}).toReal = 0 ∧
    (∀ p, γ (false, none, p) = 0) ∧
    (∀ st'' p, γ (false, some st'', p) ≠ 0 → st'' = st') ∧
    (∀ st'' (hz'' : IsConsistent st''.ρ z) p, γ (false, some st'', p) =
      γ.toOuterMeasure {ω | ω.1 = false ∧ ω.2.1 = some st''} *
        PMF.uniformOfFinset (gadgetPreimage st''.𝒳 st''.𝒴 z)
          (statePreimageNonempty hn hb st'' z hz'') p) := by
  intro γ
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [PMF.map_comp]; exact PMF.map_const U (some st')
  · rw [PMF.map_comp]; exact PMF.map_id U
  · rw [PMF.toOuterMeasure_map_apply]
    have hempty : (fun p : Pair n b => (false, some st', p)) ⁻¹' {ω | ω.1 = true} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun _ => by simp
    rw [hempty, MeasureTheory.measure_empty, ENNReal.toReal_zero]
  · intro p; rw [PMF.map_apply]; exact tsum_eq_zero_iff.mpr fun _ => by simp
  · intro st'' p hne
    by_contra hne'
    rw [PMF.map_apply] at hne
    exact hne (tsum_eq_zero_iff.mpr fun r => by
      have : (false, some st'', p) ≠ (false, some st', r) :=
        fun h => hne' (Option.some.inj (congrArg (fun w => w.2.1) h))
      simp only [this, ↓reduceIte])
  · intro st'' hz'' p
    by_cases hst : st'' = st'
    · subst st''
      have hmul : ∀ q, γ (false, some st', q) =
          1 * PMF.uniformOfFinset (gadgetPreimage st'.𝒳 st'.𝒴 z)
            (statePreimageNonempty hn hb st' z hz'') q := fun q => by
        rw [one_mul, ← hU, PMF.map_apply, tsum_eq_single q]
        · simp
        · intro r hr
          have hne : (false, some st', q) ≠ (false, some st', r) :=
            fun h => hr (congrArg (fun w => w.2.2) h).symm
          simp only [hne, ↓reduceIte]
      rw [fiberWeight_eq_of_mul γ (some st') 1 _ hmul]; exact hmul p
    · have h0 : ∀ q, γ (false, some st'', q) = 0 := fun q => by
        rw [PMF.map_apply]
        exact tsum_eq_zero_iff.mpr fun r => by
          have hne : (false, some st'', q) ≠ (false, some st', r) :=
            fun h => hst (Option.some.inj (congrArg (fun w => w.2.1) h))
          simp only [hne, ↓reduceIte]
      rw [h0 p, fiberWeight_eq_tsum γ (some st'')]; simp [h0]

/-- Base-case coupling for `restoreLoop` when the filtered set `𝒳'` is already `0.9`-dense. -/
theorem restoreLoop_case1_coupling {n b : ℕ} (hn : 2 ≤ n)
    (hb : (40000 : ℝ) * Real.logb 2 n ≤ (b : ℝ)) {τ_tail : ℝ} (hτ_tail : 0 ≤ τ_tail)
    (swapped : Bool) (ρ : Restriction n)
    {𝒳 𝒴 𝒳' : Finset (Fin n → BitString b)} (h𝒳 : 𝒳.Nonempty) (h𝒴 : 𝒴.Nonempty)
    (hX : IsDeltaDenseOn b 0.44 (freeCoords ρ) (PMF.uniformOfFinset 𝒳 h𝒳))
    (hY : IsDeltaDenseOn b 0.9 (freeCoords ρ) (PMF.uniformOfFinset 𝒴 h𝒴))
    (hfix : ∀ x ∈ 𝒳, ∀ y ∈ 𝒴, ∀ i ∈ fixCoords ρ, ∀ v : Bool,
      ρ i = some v → innerProdGadget b (x i) (y i) = v)
    (z : Fin n → Bool) (hz : IsConsistent ρ z)
    (hPre : (gadgetPreimage (if swapped then 𝒴 else 𝒳) (if swapped then 𝒳 else 𝒴) z).Nonempty)
    (h𝒳'_mem : ∀ x, x ∈ 𝒳' ↔ x ∈ 𝒳 ∧
      ¬ IsEtaBadOn (0.9 / 2.01) (freeCoords ρ) (PMF.uniformOfFinset 𝒴 h𝒴) x)
    (h𝒳' : 𝒳'.Nonempty)
    (hbadX : ((PMF.uniformOfFinset 𝒳 h𝒳).toOuterMeasure
      {x | IsEtaBadOn (0.9 / 2.01) (freeCoords ρ) (PMF.uniformOfFinset 𝒴 h𝒴) x}).toReal ≤
      (2 : ℝ) ^ (-((0.01 : ℝ) * b)))
    (hdenseX : IsDeltaDenseOn b 0.9 (freeCoords ρ) (PMF.uniformOfFinset 𝒳' h𝒳'))
    (hfix' : ∀ x ∈ 𝒳',
      ∀ y ∈ 𝒴, ∀ i ∈ fixCoords ρ, ∀ v : Bool, ρ i = some v → innerProdGadget b (x i) (y i) = v) :
    let st' := mkSimState swapped ρ 𝒳' 𝒴 h𝒳' h𝒴 hdenseX hY hfix'
    ∃ γ : PMF (Bool × Option (SimState n b) × Pair n b),
      γ.map (fun ω => ω.2.1) = PMF.pure (some st') ∧
      γ.map (fun ω => ω.2.2) =
        PMF.uniformOfFinset
          (gadgetPreimage (if swapped then 𝒴 else 𝒳) (if swapped then 𝒳 else 𝒴) z) hPre ∧
      (γ.toOuterMeasure {ω | ω.1 = true}).toReal ≤
        ((freeCoords ρ).card : ℝ) * (3 * (2 : ℝ) ^ (-((0.01 : ℝ) * b)) + τ_tail) ∧
      (∀ p, γ (false, none, p) = 0) ∧
      (∀ st'' p, γ (false, some st'', p) ≠ 0 →
        IsConsistent st''.ρ z ∧
        st''.𝒳 ⊆ (if swapped then 𝒴 else 𝒳) ∧
        st''.𝒴 ⊆ (if swapped then 𝒳 else 𝒴)) ∧
      (∀ st'' (hz'' : IsConsistent st''.ρ z) p, γ (false, some st'', p) =
        γ.toOuterMeasure {ω | ω.1 = false ∧ ω.2.1 = some st''} *
          PMF.uniformOfFinset (gadgetPreimage st''.𝒳 st''.𝒴 z)
            (statePreimageNonempty hn hb st'' z hz'') p) := by
  classical
  intro st'
  have h𝒳'_sub : 𝒳' ⊆ 𝒳 := fun x hx => (h𝒳'_mem x).mp hx |>.1
  have hst'_ρ : st'.ρ = ρ := by cases swapped <;> rfl
  have hst'_𝒳 : st'.𝒳 = if swapped then 𝒴 else 𝒳' := by cases swapped <;> rfl
  have hst'_𝒴 : st'.𝒴 = if swapped then 𝒳' else 𝒴 := by cases swapped <;> rfl
  have hPre_unsw : (gadgetPreimage 𝒳 𝒴 z).Nonempty :=
    gadgetPreimage_nonempty_of_sum_dense hn hb 𝒳 𝒴 h𝒳 h𝒴 ρ (by norm_num) hX hY hfix z hz
  have hPre'_unsw : (gadgetPreimage 𝒳' 𝒴 z).Nonempty :=
    gadgetPreimage_nonempty_of_sum_dense hn hb 𝒳' 𝒴 h𝒳' h𝒴 ρ (by norm_num) hdenseX hY hfix' z hz
  have hsub_pre : gadgetPreimage 𝒳' 𝒴 z ⊆ gadgetPreimage 𝒳 𝒴 z :=
    fun p hp => by rw [mem_gadgetPreimage] at hp ⊢; exact ⟨h𝒳'_sub hp.1, hp.2.1, hp.2.2⟩
  obtain ⟨γ₀, _, hγ₀_snd, hγ₀_bad, hγ₀_fib⟩ :=
    subset_filter_coupling hPre'_unsw hPre_unsw hsub_pre
  let γ_pre : PMF (Bool × Option (SimState n b) × Pair n b) :=
    γ₀.map fun ω => (ω.1, some st', ω.2.2)
  let γ : PMF (Bool × Option (SimState n b) × Pair n b) :=
    γ_pre.map fun ω => (ω.1, ω.2.1, swapIf swapped ω.2.2)
  have hγ_pre_supp : ∀ opt q, γ_pre (false, opt, q) ≠ 0 → opt = some st' := by
    intro opt q hne; by_contra hopt; rw [PMF.map_apply] at hne
    exact hne (tsum_eq_zero_iff.mpr fun ω => by
      have heq : (false, opt, q) ≠ (ω.1, some st', ω.2.2) :=
        fun h => hopt (congrArg (fun w => w.2.1) h)
      simp only [heq, ↓reduceIte])
  have hγ_pre_fib : ∀ opt (_ : opt = some st') q, γ_pre (false, opt, q) =
      γ_pre.toOuterMeasure {ω | ω.1 = false ∧ ω.2.1 = opt} *
        PMF.uniformOfFinset (gadgetPreimage 𝒳' 𝒴 z) hPre'_unsw q := by
    intro opt hopt q; subst opt
    have hmul : ∀ r, γ_pre (false, some st', r) =
        γ₀.toOuterMeasure {ω | ω.1 = false ∧ ω.2.1 = ()} *
          PMF.uniformOfFinset (gadgetPreimage 𝒳' 𝒴 z) hPre'_unsw r := fun r => by
      rw [PMF.map_apply, tsum_eq_single (false, (), r)]
      · simp only [↓reduceIte, hγ₀_fib r]
      · intro ⟨fl, u, r'⟩ hne
        have heq : (false, some st', r) ≠ (fl, some st', r') := fun h =>
          hne (Prod.ext (congrArg Prod.fst h).symm
            (Prod.ext (Subsingleton.elim _ _) (congrArg (fun w => w.2.2) h).symm))
        simp only [heq, ↓reduceIte]
    rw [fiberWeight_eq_of_mul γ_pre (some st') _ _ hmul]; exact hmul q
  obtain ⟨_, hγ_supp, hγ_fib⟩ := map_coupling_swapIf swapped γ_pre (fun opt => opt = some st')
    (fun _ _ => PMF.uniformOfFinset (gadgetPreimage 𝒳' 𝒴 z) hPre'_unsw) hγ_pre_supp hγ_pre_fib
  refine ⟨γ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [PMF.map_comp, PMF.map_comp]; exact PMF.map_const γ₀ (some st')
  · rw [PMF.map_comp]
    have hcomp : ((fun ω : Bool × Option (SimState n b) × Pair n b => ω.2.2) ∘
        fun ω : Bool × Option (SimState n b) × Pair n b => (ω.1, ω.2.1, swapIf swapped ω.2.2)) =
        swapIf swapped ∘ (fun ω : Bool × Option (SimState n b) × Pair n b => ω.2.2) := rfl
    have h1 : γ_pre.map (fun ω => ω.2.2) = γ₀.map (fun ω => ω.2.2) := by
      rw [PMF.map_comp]; rfl
    rw [hcomp, ← PMF.map_comp, h1, hγ₀_snd]
    exact uniformOfFinset_gadgetPreimage_map_swapIf swapped 𝒳 𝒴 z hPre_unsw hPre
  · have hbad_eq : (γ.toOuterMeasure {ω | ω.1 = true}).toReal =
        ((PMF.uniformOfFinset (gadgetPreimage 𝒳 𝒴 z) hPre_unsw).toOuterMeasure
          {p | p ∉ gadgetPreimage 𝒳' 𝒴 z}).toReal := by
      rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply]; exact hγ₀_bad
    rw [hbad_eq]
    by_cases hfree0 : freeCoords ρ = ∅
    · have h𝒳'_eq : 𝒳' = 𝒳 := by
        ext x; rw [h𝒳'_mem, and_iff_left_iff_imp]; intro _
        rw [hfree0]
        exact not_isEtaBadOn_empty' (0.9 / 2.01) (PMF.uniformOfFinset 𝒴 h𝒴) x
      have hzero : ((PMF.uniformOfFinset (gadgetPreimage 𝒳 𝒴 z) hPre_unsw).toOuterMeasure
          {p | p ∉ gadgetPreimage 𝒳' 𝒴 z}).toReal = 0 := by
        rw [h𝒳'_eq, PMF.toOuterMeasure_apply]
        have h0 : (∑' p, Set.indicator {p | p ∉ gadgetPreimage 𝒳 𝒴 z}
            (⇑(PMF.uniformOfFinset (gadgetPreimage 𝒳 𝒴 z) hPre_unsw)) p) = 0 :=
          tsum_eq_zero_iff.mpr fun p => by
            by_cases hp : p ∈ gadgetPreimage 𝒳 𝒴 z
            · exact Set.indicator_of_notMem (not_not.mpr hp) _
            · rw [Set.indicator_of_mem hp]
              simp only [Cslib.Probability.PMF.uniformOfFinset_apply, hp, ↓reduceIte]
        rw [h0, ENNReal.toReal_zero]
      rw [hzero, hfree0, Finset.card_empty, Nat.cast_zero, zero_mul]
    · have hcard1 : (1 : ℝ) ≤ (freeCoords ρ).card := by
        exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hfree0)
      have h2le := step1_filter_bad_le hn hb ρ h𝒳 h𝒴 hX hY hfix z hz hPre_unsw h𝒳'_mem hbadX
      have hpos3 : 0 ≤ 3 * (2 : ℝ) ^ (-((0.01 : ℝ) * b)) + τ_tail := by positivity
      nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (-((0.01 : ℝ) * b))]
  · intro p; by_contra hne; exact nomatch hγ_supp none p hne
  · intro st'' p hne
    have hst : st'' = st' := Option.some.inj (hγ_supp (some st'') p hne)
    subst st''
    refine ⟨hst'_ρ ▸ hz, ?_, ?_⟩
    · cases swapped
      · rw [hst'_𝒳]; simp only [Bool.false_eq_true, ↓reduceIte, h𝒳'_sub]
      · rw [hst'_𝒳]; simp only [↓reduceIte, Finset.Subset.rfl]
    · cases swapped
      · rw [hst'_𝒴]; simp only [Bool.false_eq_true, ↓reduceIte, Finset.Subset.rfl]
      · rw [hst'_𝒴]; simp only [↓reduceIte, h𝒳'_sub]
  · intro st'' hz'' p
    by_cases hst : st'' = st'
    · subst st''
      rw [hγ_fib (some st') rfl p]
      congr 1
      have hUmap := uniformOfFinset_gadgetPreimage_map_swapIf swapped 𝒳' 𝒴 z hPre'_unsw
        (by rw [← hst'_𝒳, ← hst'_𝒴]; exact statePreimageNonempty hn hb st' z hz'')
      rw [hUmap]
      exact DFunLike.congr_fun (by congr 1; rw [hst'_𝒳, hst'_𝒴]) p
    · have h0 : ∀ q, γ (false, some st'', q) = 0 := fun q => by
        by_contra hne; exact hst (Option.some.inj (hγ_supp (some st'') q hne))
      rw [h0 p, fiberWeight_eq_tsum γ (some st'')]; simp only [h0, tsum_zero, zero_mul]

/-- Prefix coupling for the recursive branch of `restoreLoop`, coupling the piece index with
`Unif(G⁻¹(z) ∩ (𝒳_A × 𝒴_B))` and producing uniform piece fibers on the good event. -/
theorem restoreLoop_case2_prefix_coupling {n b : ℕ} (hn : 2 ≤ n)
    (hb : (40000 : ℝ) * Real.logb 2 n ≤ (b : ℝ)) {τ_tail : ℝ} (hτ_tail : 0 ≤ τ_tail)
    (swapped : Bool) (ρ : Restriction n)
    {𝒳 𝒴 𝒳' : Finset (Fin n → BitString b)} (h𝒳 : 𝒳.Nonempty) (h𝒴 : 𝒴.Nonempty)
    (hX : IsDeltaDenseOn b 0.44 (freeCoords ρ) (PMF.uniformOfFinset 𝒳 h𝒳))
    (hY : IsDeltaDenseOn b 0.9 (freeCoords ρ) (PMF.uniformOfFinset 𝒴 h𝒴))
    (hfix : ∀ x ∈ 𝒳, ∀ y ∈ 𝒴, ∀ i ∈ fixCoords ρ, ∀ v : Bool,
      ρ i = some v → innerProdGadget b (x i) (y i) = v)
    (z : Fin n → Bool) (hz : IsConsistent ρ z)
    (hPre : (gadgetPreimage (if swapped then 𝒴 else 𝒳) (if swapped then 𝒳 else 𝒴) z).Nonempty)
    (h𝒳'_mem : ∀ x, x ∈ 𝒳' ↔ x ∈ 𝒳 ∧
      ¬ IsEtaBadOn (0.9 / 2.01) (freeCoords ρ) (PMF.uniformOfFinset 𝒴 h𝒴) x)
    (h𝒳' : 𝒳'.Nonempty)
    (hbadX : ((PMF.uniformOfFinset 𝒳 h𝒳).toOuterMeasure
      {x | IsEtaBadOn (0.9 / 2.01) (freeCoords ρ) (PMF.uniformOfFinset 𝒴 h𝒴) x}).toReal ≤
      (2 : ℝ) ^ (-((0.01 : ℝ) * b)))
    (hX'_dense : IsDeltaDenseOn b 0.43 (freeCoords ρ) (PMF.uniformOfFinset 𝒳' h𝒳'))
    (hfix' : ∀ x ∈ 𝒳',
      ∀ y ∈ 𝒴, ∀ i ∈ fixCoords ρ, ∀ v : Bool, ρ i = some v → innerProdGadget b (x i) (y i) = v)
    {pieces : List (ProjDensityPiece n b (freeCoords ρ))}
    (hpieces : IsProjDensityPartition (freeCoords ρ) 𝒳' pieces)
    (hlen : 0 < pieces.length) :
    let P_good : Fin pieces.length → Prop :=
      fun i => ¬ tailProb pieces 𝒳' i < τ_tail ∧ (gadgetPreimage (pieces[i]).part 𝒴 z).Nonempty
    ∃ γ₂ : PMF (Bool × Fin pieces.length × Pair n b),
      γ₂.map (fun ω => ω.2.1) = (PMF.uniformOfFinset 𝒳' h𝒳').map (pieceOf pieces hlen) ∧
      γ₂.map (fun ω => ω.2.2) =
        PMF.uniformOfFinset
          (gadgetPreimage (if swapped then 𝒴 else 𝒳) (if swapped then 𝒳 else 𝒴) z) hPre ∧
      (γ₂.toOuterMeasure {ω | ω.1 = true}).toReal ≤ 3 * (2 : ℝ) ^ (-((0.01 : ℝ) * b)) + τ_tail ∧
      (∀ i p, γ₂ (false, i, p) ≠ 0 → P_good i) ∧
      (∀ i (hi : P_good i) p, γ₂ (false, i, p) =
        γ₂.toOuterMeasure {ω | ω.1 = false ∧ ω.2.1 = i} *
          ((PMF.uniformOfFinset (gadgetPreimage (pieces[i]).part 𝒴 z) hi.2).map
            (swapIf swapped)) p) := by
  classical
  intro P_good
  set piecePMF := (PMF.uniformOfFinset 𝒳' h𝒳').map (pieceOf pieces hlen)
  have h𝒳'_sub : 𝒳' ⊆ 𝒳 := fun x hx => (h𝒳'_mem x).mp hx |>.1
  have hPre_unsw : (gadgetPreimage 𝒳 𝒴 z).Nonempty :=
    gadgetPreimage_nonempty_of_sum_dense hn hb 𝒳 𝒴 h𝒳 h𝒴 ρ (by norm_num) hX hY hfix z hz
  have hPre'_unsw : (gadgetPreimage 𝒳' 𝒴 z).Nonempty :=
    gadgetPreimage_nonempty_of_sum_dense hn hb 𝒳' 𝒴 h𝒳' h𝒴 ρ (by norm_num) hX'_dense hY hfix' z
      hz
  have hsub_pre : gadgetPreimage 𝒳' 𝒴 z ⊆ gadgetPreimage 𝒳 𝒴 z :=
    fun p hp => by rw [mem_gadgetPreimage] at hp ⊢; exact ⟨h𝒳'_sub hp.1, hp.2.1, hp.2.2⟩
  obtain ⟨γ₁, hγ₁_fst, hγ₁_snd, hγ₁_bad_eq, hγ₁_fib⟩ :=
    subset_filter_coupling hPre'_unsw hPre_unsw hsub_pre
  have hγ₁_bad_le : (γ₁.toOuterMeasure {ω | ω.1 = true}).toReal ≤
      2 * (2 : ℝ) ^ (-((0.01 : ℝ) * b)) :=
    hγ₁_bad_eq ▸ step1_filter_bad_le hn hb ρ h𝒳 h𝒴 hX hY hfix z hz hPre_unsw h𝒳'_mem hbadX
  have : Nonempty (Fin pieces.length) := ⟨⟨0, hlen⟩⟩
  let fPiece : Pair n b → Fin pieces.length := fun p => pieceOf pieces hlen p.1
  let badTail : Fin pieces.length → Prop := fun i => tailProb pieces 𝒳' i < τ_tail
  obtain ⟨γ_pc, hpc_fst, hpc_snd, hpc_bad, hpc_supp, hpc_fib⟩ :=
    partition_maximal_coupling piecePMF (gadgetPreimage 𝒳' 𝒴 z) hPre'_unsw fPiece badTail
  have hpc_bad_le : (γ_pc.toOuterMeasure {ω | ω.1 = true}).toReal ≤
      (2 : ℝ) ^ (-((0.01 : ℝ) * b)) + τ_tail := by
    have hdist_le :
        dist piecePMF ((PMF.uniformOfFinset (gadgetPreimage 𝒳' 𝒴 z) hPre'_unsw).map fPiece) ≤
          (2 : ℝ) ^ (-((0.01 : ℝ) * b)) := by
      have hmap_eq : (PMF.uniformOfFinset (gadgetPreimage 𝒳' 𝒴 z) hPre'_unsw).map fPiece =
          ((PMF.uniformOfFinset (gadgetPreimage 𝒳' 𝒴 z) hPre'_unsw).map Prod.fst).map
            (pieceOf pieces hlen) := by rw [PMF.map_comp]; rfl
      rw [hmap_eq]
      have hdp := Cslib.Probability.PMF.dist_map_le (PMF.uniformOfFinset 𝒳' h𝒳')
        ((PMF.uniformOfFinset (gadgetPreimage 𝒳' 𝒴 z) hPre'_unsw).map Prod.fst)
        (pieceOf pieces hlen)
      have hmarg := (uniformMarginals_dist_le_rpow_of_sum_dense hn hb 𝒳' 𝒴 h𝒳' h𝒴 ρ
        (by norm_num) hX'_dense hY hfix' z hz hPre'_unsw).1
      rw [dist_comm] at hmarg; exact hdp.trans hmarg
    have htail_le : (piecePMF.toOuterMeasure {i | badTail i}).toReal ≤ τ_tail :=
      piecePMF_tailProb_lt_le h𝒳' hpieces hlen hτ_tail
    linarith
  have hfib_eq : ∀ i : Fin pieces.length,
      (gadgetPreimage 𝒳' 𝒴 z).filter (fun p => fPiece p = i) =
        gadgetPreimage (pieces[i]).part 𝒴 z := by
    intro i; ext p; simp only [Finset.mem_filter, mem_gadgetPreimage, fPiece]
    constructor
    · rintro ⟨⟨hp1, hp2, hpg⟩, hpi⟩; exact ⟨(pieceOf_eq_iff hpieces hlen hp1 i).mp hpi, hp2, hpg⟩
    · rintro ⟨hpi, hp2, hpg⟩; have hp1 := hpieces.part_subset i hpi
      exact ⟨⟨hp1, hp2, hpg⟩, (pieceOf_eq_iff hpieces hlen hp1 i).mpr hpi⟩
  obtain ⟨γ₂_unsw, h2u_fst, h2u_snd, h2u_bad, h2u_form⟩ :=
    coupleBind_exists γ₁ (fun _ => True)
      (fun _ _ => PMF.uniformOfFinset (gadgetPreimage 𝒳' 𝒴 z) hPre'_unsw)
      (fun _ _ _ => trivial) (fun u _ p => by cases u; exact hγ₁_fib p)
      (fun _ => piecePMF) (by positivity) (fun _ _ => γ_pc)
      (fun _ _ => hpc_fst) (fun _ _ => hpc_snd) (fun _ _ => hpc_bad_le)
  obtain ⟨_, h2u_supp, h2u_fib⟩ := uniformFiber_of_tsum_formula h2u_form P_good
    (fun j hj => PMF.uniformOfFinset (gadgetPreimage (pieces[j]).part 𝒴 z) hj.2)
    (fun _ _ j q hne => by
      have h := hpc_supp j q hne; exact ⟨h.1, hfib_eq j ▸ h.2⟩)
    (fun _ _ j hj q => by
      have h := hpc_fib j ⟨hj.1, (hfib_eq j).symm ▸ hj.2⟩ q
      simpa only [hfib_eq j] using h)
  let γ₂ : PMF (Bool × Fin pieces.length × Pair n b) :=
    γ₂_unsw.map fun ω => (ω.1, ω.2.1, swapIf swapped ω.2.2)
  obtain ⟨_, hγ₂_supp, hγ₂_fib⟩ := map_coupling_swapIf swapped γ₂_unsw P_good
    (fun j hj => PMF.uniformOfFinset (gadgetPreimage (pieces[j]).part 𝒴 z) hj.2) h2u_supp h2u_fib
  refine ⟨γ₂, ?_, ?_, ?_, hγ₂_supp, hγ₂_fib⟩
  · rw [PMF.map_comp]; change γ₂_unsw.map (fun ω => ω.2.1) = piecePMF
    rw [h2u_fst, hγ₁_fst, PMF.pure_bind]
  · rw [PMF.map_comp]
    have hcomp : ((fun ω : Bool × Fin pieces.length × Pair n b => ω.2.2) ∘
        fun ω : Bool × Fin pieces.length × Pair n b => (ω.1, ω.2.1, swapIf swapped ω.2.2)) =
        swapIf swapped ∘ (fun ω : Bool × Fin pieces.length × Pair n b => ω.2.2) := rfl
    rw [hcomp, ← PMF.map_comp, h2u_snd, hγ₁_snd]
    exact uniformOfFinset_gadgetPreimage_map_swapIf swapped 𝒳 𝒴 z hPre_unsw hPre
  · have hmap_bad : γ₂.toOuterMeasure {ω | ω.1 = true} =
        γ₂_unsw.toOuterMeasure {ω | ω.1 = true} := by rw [PMF.toOuterMeasure_map_apply]; rfl
    rw [hmap_bad]; linarith

end Papers.lipics_icalp_2019_35
