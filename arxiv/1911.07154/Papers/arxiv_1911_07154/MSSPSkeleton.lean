module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yasamin Nazari, "Sparse Hopsets in
   Congested Clique", arXiv:1911.07154, https://arxiv.org/abs/1911.07154. Original paper
   copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.Product
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_1911_07154.NearestSquaring

import CslibFrontier.Probability.Chernoff
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hitting-Set Sampling and `(8 / 7)^r` Skeleton Stretch Analysis for `lem:MSSP`

This module establishes the probabilistic hitting-set concentration and combinatorial skeleton
stretch analysis supporting Lemma `lem:MSSP` (`main.tex:179-181`, Censor-Hillel et al. 2019) in
Yasamin Nazari, *Sparse Hopsets in Congested Clique* (`arXiv:1911.07154`):

* `coinPMF` & `msspHittingPMF`: independent Bernoulli vertex-sampling distribution over `V → Bool`
  built via `Cslib.Probability.PMF.pi`.
* `msspHittingPMF_good`: Chernoff + union bound (`CslibFrontier.Probability.Chernoff`) showing
  `|A| ≤ C_A * ⌊√n⌋` and hitting of every `topM (d_G v) ⌊√n⌋` of size `⌊√n⌋` with probability at
  least `1 - n^{-c}`.
* `skelGraph`, `skelWeight`, `skelDist`: exact shortest-path metric on the `|A'| × |A'|` skeleton
  matrix.
* `greedy_three_hop_jump`, `skeleton_apsp_stretch`, `mssp_estimate_stretch`: the `(8 / 7)^r`
  inductive stretch proof establishing `(1 + ε)`-approximation for every `(u, s)` with `s ∈ A'`.

## Main definitions

* `coinPMF`, `msspMu`, `msspBatchFactor`, `msspHittingPMF`, `hitSet`, `GoodHitting`.
* `skelGraph`, `skelWeight`, `skelDist`.
* `msspScaleCount`, `msspEpsPrime`, `msspHopBound`.

## Main results

* `msspHittingPMF_good`: hitting-set concentration bound `≤ n^{-c}`.
* `greedy_three_hop_jump`: `≤ 3 k + 2` hops in `G₁` across any `A'`-avoiding path segment.
* `skeleton_apsp_stretch`: `(1 + ε')^r` stretch on pairs at distance `≤ (8 / 7)^r`.
* `mssp_estimate_stretch`: `(1 + ε)`-stretch of the MSSP distance estimator.
-/

public section

open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_1911_07154

universe u

/-! ### Non-Deprecated Bernoulli Coin `PMF` and Hitting-Set Concentration -/

/-- A biased Boolean coin `PMF Bool` returning `true` with probability `p ≤ 1` and `false` with
probability `1 - p`. -/
noncomputable def coinPMF (p : ℝ≥0) (hp : p ≤ 1) : PMF Bool :=
  ⟨fun b ↦ if b then (p : ℝ≥0∞) else 1 - (p : ℝ≥0∞), by
    convert hasSum_fintype (fun b : Bool ↦ if b then (p : ℝ≥0∞) else 1 - (p : ℝ≥0∞))
    rw [Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true]
    exact (add_tsub_cancel_of_le (by exact_mod_cast hp)).symm⟩

theorem coinPMF_true (p : ℝ≥0) (hp : p ≤ 1) : coinPMF p hp true = (p : ℝ≥0∞) := by
  change (if true then (p : ℝ≥0∞) else 1 - (p : ℝ≥0∞)) = (p : ℝ≥0∞)
  simp

theorem coinPMF_false (p : ℝ≥0) (hp : p ≤ 1) : coinPMF p hp false = 1 - (p : ℝ≥0∞) := by
  change (if false then (p : ℝ≥0∞) else 1 - (p : ℝ≥0∞)) = 1 - (p : ℝ≥0∞)
  simp

/-- Threshold parameter `μ₀ = 6 * ((c + 2) * log n + 1)` governing hitting-set sampling. -/
noncomputable def msspMu (n : ℕ) (c : ℝ) : ℝ :=
  6 * ((c + 2) * Real.log (n : ℝ) + 1)

/-- Hitting-set batch multiplier `C_A = ⌈8 * μ₀⌉ = O(c * log n)`. -/
noncomputable def msspBatchFactor (n : ℕ) (c : ℝ) : ℕ :=
  Nat.ceil (8 * msspMu n c)

private theorem msspMu_pos {n : ℕ} (hn2 : 2 ≤ n) {c : ℝ} (hc : 1 ≤ c) : 0 < msspMu n c := by
  unfold msspMu
  have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  nlinarith

/-- Independent Bernoulli vertex-sampling distribution `PMF (V → Bool)` for Lemma `lem:MSSP`. -/
noncomputable def msspHittingPMF (V : Type u) [Fintype V] (hn2 : 2 ≤ Fintype.card V)
    (c : ℝ) (hc : 1 ≤ c) : PMF (V → Bool) :=
  let n := Fintype.card V
  let m := Nat.sqrt n
  let pR : ℝ := min 1 (msspMu n c / (m : ℝ))
  have hp0 : 0 ≤ pR := le_min zero_le_one (div_nonneg (msspMu_pos hn2 hc).le (Nat.cast_nonneg m))
  have hp1 : (⟨pR, hp0⟩ : ℝ≥0) ≤ 1 := by
    change pR ≤ 1
    exact min_le_left _ _
  Cslib.Probability.PMF.pi (fun _ : V ↦ coinPMF ⟨pR, hp0⟩ hp1)

/-- The sampled vertex subset `A(o) = {v | o v = true}`. -/
def hitSet {V : Type u} [Fintype V] (o : V → Bool) : Finset V :=
  Finset.univ.filter fun v ↦ o v = true

theorem mem_hitSet_iff {V : Type u} [Fintype V] {o : V → Bool} {v : V} :
    v ∈ hitSet o ↔ o v = true := by
  simp [hitSet]

/-- Good hitting-set event: `|A(o)| ≤ C_A * ⌊√n⌋` and `A(o)` intersects `topM (d_G v) ⌊√n⌋` for
every vertex `v` whose connected component has at least `⌊√n⌋` vertices. -/
def GoodHitting {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (w : Sym2 V → ℝ)
    (c : ℝ) (o : V → Bool) : Prop :=
  let n := Fintype.card V
  let m := Nat.sqrt n
  (hitSet o).card ≤ msspBatchFactor n c * m ∧
    ∀ v : V, m ≤ (Finset.univ.filter fun y : V ↦ graphDist G w v y < ⊤).card →
      (hitSet o ∩ topM (graphDist G w v) m).Nonempty

theorem GoodHitting.card_le {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {w : Sym2 V → ℝ} {c : ℝ} {o : V → Bool} (h : GoodHitting G w c o) :
    (hitSet o).card ≤ msspBatchFactor (Fintype.card V) c * Nat.sqrt (Fintype.card V) := by
  exact h.1

theorem GoodHitting.hits_topM {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {w : Sym2 V → ℝ} {c : ℝ} {o : V → Bool} (h : GoodHitting G w c o) {v : V}
    (hv : Nat.sqrt (Fintype.card V) ≤
      (Finset.univ.filter fun y : V ↦ graphDist G w v y < ⊤).card) :
    (hitSet o ∩ topM (graphDist G w v) (Nat.sqrt (Fintype.card V))).Nonempty := by
  exact h.2 v hv

private theorem pmf_toOuterMeasure_toReal_union_le {α : Type*} (μ : PMF α) (s t : Set α) :
    (μ.toOuterMeasure (s ∪ t)).toReal ≤
      (μ.toOuterMeasure s).toReal + (μ.toOuterMeasure t).toReal :=
  ENNReal.toReal_le_add (MeasureTheory.measure_union_le s t)
    (Cslib.Probability.PMF.toOuterMeasure_ne_top μ s)
    (Cslib.Probability.PMF.toOuterMeasure_ne_top μ t)

private theorem pmf_toOuterMeasure_toReal_biUnion_le {α ι : Type*} (μ : PMF α)
    (I : Finset ι) (f : ι → Set α) :
    (μ.toOuterMeasure (⋃ i ∈ I, f i)).toReal ≤ ∑ i ∈ I, (μ.toOuterMeasure (f i)).toReal := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (pmf_toOuterMeasure_toReal_union_le μ (f a) (⋃ i ∈ s, f i)).trans
      (add_le_add le_rfl ih)

/-- **Hitting Set Concentration (`CslibFrontier.Probability.Chernoff`)**:
Under `msspHittingPMF V hn2 c hc`, the bad event `¬ GoodHitting G w c o` occurs with probability
at most `n^{-c}`. -/
theorem msspHittingPMF_good {V : Type u} [Fintype V] [DecidableEq V] (hn2 : 2 ≤ Fintype.card V)
    (G : SimpleGraph V) (w : Sym2 V → ℝ) {c : ℝ} (hc : 1 ≤ c) :
    ((msspHittingPMF V hn2 c hc).toOuterMeasure {o | ¬ GoodHitting G w c o}).toReal ≤
      (Fintype.card V : ℝ) ^ (-c) := by
  classical
  let n := Fintype.card V
  let m := Nat.sqrt n
  have hn1 : 1 ≤ n := by omega
  have hm : 0 < m := Nat.sqrt_pos.mpr hn1
  have hm_real : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_nonneg : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
  have hμ_pos : 0 < msspMu n c := msspMu_pos hn2 hc
  have hn4_nat : n ≤ 4 * (m * m) := by
    have hlt := Nat.lt_succ_sqrt n
    nlinarith
  let pR : ℝ := min 1 (msspMu n c / (m : ℝ))
  have hp0 : 0 ≤ pR := le_min zero_le_one (div_nonneg hμ_pos.le hm_real.le)
  let pNN : ℝ≥0 := ⟨pR, hp0⟩
  have hp1 : pNN ≤ 1 := by change pR ≤ 1; exact min_le_left _ _
  let q : V → PMF Bool := fun _ ↦ coinPMF pNN hp1
  have hpmf_eq : msspHittingPMF V hn2 c hc = Cslib.Probability.PMF.pi q := rfl
  rw [hpmf_eq]
  by_cases hcap : 1 ≤ msspMu n c / (m : ℝ)
  · have hpR1 : pR = 1 := min_eq_left hcap
    have hbad_zero : (Cslib.Probability.PMF.pi q).toOuterMeasure {o | ¬ GoodHitting G w c o} =
      0 := by
      rw [PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
      intro o ho_supp ho_bad
      have hall : ∀ v : V, o v = true := by
        intro v
        have hne0 : q v (o v) ≠ 0 := by
          rw [PMF.mem_support_iff] at ho_supp
          intro h0
          apply ho_supp
          rw [Cslib.Probability.PMF.pi_apply]
          exact Finset.prod_eq_zero (Finset.mem_univ v) h0
        cases hov : o v with
        | true => rfl
        | false =>
          rw [hov] at hne0
          have hq0 : q v false = 0 := by
            change coinPMF pNN hp1 false = 0
            rw [coinPMF_false]
            have h1 : pNN = 1 := Subtype.ext hpR1
            rw [h1]; simp
          exact (hne0 hq0).elim
      apply ho_bad
      have hhit : hitSet o = Finset.univ := by ext v; simp [hitSet, hall v]
      refine ⟨?_, fun v hv ↦ ?_⟩
      · rw [hhit, Finset.card_univ]
        have hm_le_μ : (m : ℝ) ≤ msspMu n c := by
          have := (le_div_iff₀ hm_real).mp hcap; linarith
        have hreal : (n : ℝ) ≤ (msspBatchFactor n c * m : ℕ) := by
          push_cast
          have h1 : (n : ℝ) ≤ 4 * ((m : ℝ) * (m : ℝ)) := by exact_mod_cast hn4_nat
          have h2 : (8 * msspMu n c : ℝ) ≤ (msspBatchFactor n c : ℝ) := Nat.le_ceil _
          nlinarith
        exact_mod_cast hreal
      · rw [hhit, Finset.univ_inter, ← Finset.card_pos, card_topM_eq_min]
        exact lt_min (by exact hm) (lt_of_lt_of_le (by exact hm) hv)
    rw [hbad_zero, ENNReal.toReal_zero]
    exact Real.rpow_nonneg hn_pos.le _
  · have hlt1 : msspMu n c / (m : ℝ) < 1 := lt_of_not_ge hcap
    have hpR_eq : pR = msspMu n c / (m : ℝ) := min_eq_right hlt1.le
    have hbern_mean : ∀ (v : V), ∑ b : Bool, (q v b).toReal * (if b then (1 : ℝ) else 0) = pR := by
      intro v
      rw [Fintype.sum_bool]
      simp only [↓reduceIte, Bool.false_eq_true, mul_one, mul_zero, add_zero]
      change (coinPMF pNN hp1 true).toReal = pR
      rw [coinPMF_true, ENNReal.coe_toReal]
      rfl
    let Esize : Set (V → Bool) := {o | msspBatchFactor n c * m < (hitSet o).card}
    let Ehit : V → Set (V → Bool) := fun v ↦
      {o | m ≤ (Finset.univ.filter fun y : V ↦ graphDist G w v y < ⊤).card ∧
        hitSet o ∩ topM (graphDist G w v) m = ∅}
    have hsub : {o | ¬ GoodHitting G w c o} ⊆ Esize ∪ ⋃ v ∈ (Finset.univ : Finset V), Ehit v := by
      intro o ho
      by_cases hsz : (hitSet o).card ≤ msspBatchFactor n c * m
      · right
        have hnot : ¬ ∀ v : V, m ≤ (Finset.univ.filter fun y : V ↦ graphDist G w v y < ⊤).card →
            (hitSet o ∩ topM (graphDist G w v) m).Nonempty := fun h ↦ ho ⟨hsz, h⟩
        push Not at hnot
        rcases hnot with ⟨v, hv, hemp⟩
        exact Set.mem_biUnion (Finset.mem_univ v) ⟨hv, hemp⟩
      · exact Or.inl (Nat.lt_of_not_le hsz)
    have hEsize : ((Cslib.Probability.PMF.pi q).toOuterMeasure Esize).toReal ≤
        (n : ℝ) ^ (-(c + 1)) := by
      let score : V → Bool → ℝ := fun _ b ↦ if b then 1 else 0
      have hscore : ∀ v a, a ∈ (q v).support → score v a ∈ Set.Icc 0 1 := by
        intro v a _; by_cases ha : a <;> simp [score, ha]
      have hmean : ∑ v : V, ∑ a : Bool, (q v a).toReal * score v a ≤ (n : ℝ) * pR := by
        simp_rw [score, hbern_mean]; simp [n]
      have hsub_sz : Esize ⊆ {o | (1 + 1 : ℝ) * ((n : ℝ) * pR) ≤ ∑ v : V, score v (o v)} := by
        intro o ho
        change (1 + 1 : ℝ) * ((n : ℝ) * pR) ≤ ∑ v : V, score v (o v)
        have hcard_sum : ((hitSet o).card : ℝ) = ∑ v : V, score v (o v) := by
          simp only [hitSet, score, Finset.card_filter, Nat.cast_sum]
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          cases o v <;> simp
        rw [← hcard_sum]
        have hn4 : (n : ℝ) ≤ 4 * ((m : ℝ) * (m : ℝ)) := by exact_mod_cast hn4_nat
        have h2np : (1 + 1 : ℝ) * ((n : ℝ) * pR) ≤ 8 * msspMu n c * (m : ℝ) := by
          rw [hpR_eq]
          have h1 : (n : ℝ) * (msspMu n c / (m : ℝ)) ≤ 4 * (m : ℝ) * msspMu n c := by
            rw [mul_div_assoc', div_le_iff₀ hm_real]
            nlinarith
          nlinarith
        have hceil : 8 * msspMu n c ≤ (msspBatchFactor n c : ℝ) := Nat.le_ceil _
        have hho : ((msspBatchFactor n c * m : ℕ) : ℝ) < ((hitSet o).card : ℝ) := by
          exact_mod_cast ho
        push_cast at hho
        nlinarith
      have hch := Cslib.Probability.PMF.pi_sum_ge_one_add_mul_of_le_one q score hscore hmean
        zero_le_one le_rfl
      refine (Cslib.Probability.PMF.toOuterMeasure_toReal_mono _ hsub_sz).trans (hch.trans ?_)
      rw [Real.rpow_def_of_pos hn_pos]
      refine Real.exp_le_exp.mpr ?_
      have hnp_ge : msspMu n c ≤ (n : ℝ) * pR := by
        rw [hpR_eq, mul_div_assoc', le_div_iff₀ hm_real]
        have hm_le_n : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sqrt_le_self n
        nlinarith
      unfold msspMu at hnp_ge
      nlinarith
    have hEhit : ∀ v : V, ((Cslib.Probability.PMF.pi q).toOuterMeasure (Ehit v)).toReal ≤
        (n : ℝ) ^ (-(c + 2)) := by
      intro v
      by_cases hmv : m ≤ (Finset.univ.filter fun y : V ↦ graphDist G w v y < ⊤).card
      · let T := topM (graphDist G w v) m
        have hTcard : T.card = m := by
          rw [card_topM_eq_min]; exact min_eq_left hmv
        let score : V → Bool → ℝ := fun x b ↦ if x ∈ T ∧ b = true then 1 else 0
        have hscore : ∀ x a, a ∈ (q x).support → score x a ∈ Set.Icc 0 1 := by
          intro x a _; by_cases h : x ∈ T ∧ a = true <;> simp [score, h]
        have hmean : msspMu n c ≤ ∑ x : V, ∑ a : Bool, (q x a).toReal * score x a := by
          have hinner : ∀ x : V, ∑ a : Bool, (q x a).toReal * score x a =
              if x ∈ T then pR else 0 := by
            intro x
            by_cases hx : x ∈ T
            · simp only [hx, true_and, score, ↓reduceIte]; exact hbern_mean x
            · simp [hx, score]
          simp_rw [hinner]
          rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, hTcard,
            hpR_eq, mul_div_cancel₀ _ hm_real.ne']
        have hsub_hit : Ehit v ⊆ {o | ∑ x : V, score x (o x) ≤ (1 - 1 : ℝ) * msspMu n c} := by
          intro o ho
          change ∑ x : V, score x (o x) ≤ (1 - 1 : ℝ) * msspMu n c
          have hzero : ∑ x : V, score x (o x) = 0 := by
            refine Finset.sum_eq_zero fun x _ ↦ ?_
            by_cases h : x ∈ T ∧ o x = true
            · exfalso
              have hmem : x ∈ hitSet o ∩ T :=
                Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ x, h.2⟩, h.1⟩
              rw [ho.2] at hmem
              exact Finset.notMem_empty x hmem
            · simp [score, h]
          rw [hzero]; norm_num
        have hch := Cslib.Probability.PMF.pi_sum_le_one_sub_mul q score hscore hmean zero_le_one
        refine (Cslib.Probability.PMF.toOuterMeasure_toReal_mono _ hsub_hit).trans (hch.trans ?_)
        rw [Real.rpow_def_of_pos hn_pos]
        refine Real.exp_le_exp.mpr ?_
        unfold msspMu
        nlinarith
      · have hemp : Ehit v = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun _ h ↦ hmv h.1
        rw [hemp]
        simp [Real.rpow_nonneg hn_pos.le]
    have hcomb : ((Cslib.Probability.PMF.pi q).toOuterMeasure {o | ¬ GoodHitting G w c o}).toReal ≤
        (n : ℝ) ^ (-(c + 1)) + (n : ℝ) * (n : ℝ) ^ (-(c + 2)) := by
      refine (Cslib.Probability.PMF.toOuterMeasure_toReal_mono _ hsub).trans ?_
      refine (pmf_toOuterMeasure_toReal_union_le _ _ _).trans ?_
      refine add_le_add hEsize ?_
      refine (pmf_toOuterMeasure_toReal_biUnion_le _ Finset.univ Ehit).trans ?_
      calc ∑ v : V, ((Cslib.Probability.PMF.pi q).toOuterMeasure (Ehit v)).toReal
          ≤ ∑ _v : V, (n : ℝ) ^ (-(c + 2)) := Finset.sum_le_sum fun v _ ↦ hEhit v
        _ = (n : ℝ) * (n : ℝ) ^ (-(c + 2)) := by simp [n]
    refine hcomb.trans ?_
    have hmul1 : (n : ℝ) * (n : ℝ) ^ (-(c + 2)) = (n : ℝ) ^ (-(c + 1)) := by
      rw [← Real.rpow_one_add' hn_pos.le (by linarith : (1 : ℝ) + -(c + 2) ≠ 0)]
      ring_nf
    have hmul2 : (n : ℝ) ^ (-(c + 1)) = (n : ℝ) ^ (-c) * (n : ℝ)⁻¹ := by
      rw [← Real.rpow_neg_one (n : ℝ), ← Real.rpow_add hn_pos]
      ring_nf
    have hn2_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    have hinv : (2 : ℝ) * (n : ℝ)⁻¹ ≤ 1 := by
      rw [mul_inv_le_iff₀ hn_pos]; linarith
    have hpow0 : 0 ≤ (n : ℝ) ^ (-c) := Real.rpow_nonneg hn_pos.le _
    rw [hmul1, ← two_mul, hmul2]
    nlinarith

/-! ### Skeleton Graph Distance and `(8 / 7)^r` Inductive Stretch Analysis -/

/-- The undirected skeleton graph on an index type `α` induced by finite entries of a distance
matrix `M : α → α → ℝ≥0∞`. -/
noncomputable def skelGraph {α : Type*} (M : α → α → ℝ≥0∞) : SimpleGraph α where
  Adj a b := a ≠ b ∧ M a b < ⊤ ∧ M b a < ⊤
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Symmetric edge weight on `skelGraph M` taking `min (M a b) (M b a)`. -/
noncomputable def skelWeight {α : Type*} (M : α → α → ℝ≥0∞) : Sym2 α → ℝ :=
  Sym2.lift ⟨fun a b ↦ (min (M a b) (M b a)).toReal, fun a b ↦ by
    dsimp only; rw [min_comm]⟩

/-- Exact all-pairs shortest-path metric on the skeleton graph induced by `M`. -/
noncomputable def skelDist {α : Type*} (M : α → α → ℝ≥0∞) (a b : α) : ℝ≥0∞ :=
  graphDist (skelGraph M) (skelWeight M) a b

theorem skelGraph_adj_iff {α : Type*} {M : α → α → ℝ≥0∞} {a b : α} :
    (skelGraph M).Adj a b ↔ a ≠ b ∧ M a b < ⊤ ∧ M b a < ⊤ := by
  exact Iff.rfl

theorem skelWeight_mk {α : Type*} (M : α → α → ℝ≥0∞) (a b : α) :
    skelWeight M s(a, b) = (min (M a b) (M b a)).toReal := by
  unfold skelWeight; simp only [Sym2.lift_mk]

theorem skelDist_eq_graphDist {α : Type*} (M : α → α → ℝ≥0∞) (a b : α) :
    skelDist M a b = graphDist (skelGraph M) (skelWeight M) a b := by
  rfl

theorem skelWeight_nonneg {α : Type*} (M : α → α → ℝ≥0∞) ⦃a b : α⦄ (_ : (skelGraph M).Adj a b) :
    0 ≤ skelWeight M s(a, b) := by
  unfold skelWeight; simp only [Sym2.lift_mk]; exact ENNReal.toReal_nonneg

theorem skelDist_le_entry {α : Type*} {M : α → α → ℝ≥0∞} (hsym : ∀ a b, M a b = M b a)
    (a b : α) : skelDist M a b ≤ M a b := by
  by_cases hab : a = b
  · subst hab; simp [skelDist]
  · by_cases hfin : M a b < ⊤
    · have hadj : (skelGraph M).Adj a b := ⟨hab, hfin, hsym a b ▸ hfin⟩
      refine (graphDist_adj_le (G := skelGraph M) (w := skelWeight M) hadj).trans ?_
      unfold skelWeight
      simp only [Sym2.lift_mk, hsym b a, min_self, ENNReal.ofReal_toReal hfin.ne, le_rfl]
    · have htop : M a b = ⊤ := top_unique (le_of_not_gt hfin)
      rw [htop]; exact le_top

theorem skelDist_triangle {α : Type*} (M : α → α → ℝ≥0∞) (a b c : α) :
    skelDist M a c ≤ skelDist M a b + skelDist M b c :=
  graphDist_triangle (skelWeight_nonneg M) a b c

theorem graphDist_le_skelDist {V : Type u} {G : SimpleGraph V} {w : Sym2 V → ℝ}
    (hw : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w s(a, b))
    {α : Type*} [Finite α] (f : α → V) {M : α → α → ℝ≥0∞}
    (hM : ∀ x y, graphDist G w (f x) (f y) ≤ M x y) (a b : α) :
    graphDist G w (f a) (f b) ≤ skelDist M a b := by
  have hwalk : ∀ {x y : α} (p : (skelGraph M).Walk x y),
      graphDist G w (f x) (f y) ≤ ENNReal.ofReal (SimpleGraph.walkLength (skelWeight M) p) := by
    intro x y p
    induction p with
    | nil => simp
    | cons hadj q ih =>
      rename_i x y z
      rw [SimpleGraph.walkLength_cons,
        ENNReal.ofReal_add (skelWeight_nonneg M hadj)
          (SimpleGraph.walkLength_nonneg _ (skelWeight_nonneg M) q)]
      refine (graphDist_triangle hw (f x) (f y) (f z)).trans (add_le_add ?_ ih)
      unfold skelWeight
      simp only [Sym2.lift_mk]
      have hfin : min (M x y) (M y x) ≠ ⊤ := (lt_of_le_of_lt (min_le_left _ _) hadj.2.1).ne
      rw [ENNReal.ofReal_toReal hfin]
      exact le_min (hM x y) (graphDist_comm G w (f x) (f y) ▸ hM y x)
  unfold skelDist
  by_cases hr : (skelGraph M).Reachable a b
  · obtain ⟨p, -, hpeq⟩ := exists_isPath_eq_graphDist (skelWeight_nonneg M) hr
    rw [← hpeq]
    exact hwalk p
  · rw [graphDist_eq_top_of_not_reachable hr]; exact le_top

private theorem walk_first_crossing {V : Type u} {G : SimpleGraph V} {w : Sym2 V → ℝ}
    {u v : V} (p : G.Walk u v) : ∀ {δ : ℝ}, 0 < δ → δ ≤ SimpleGraph.walkLength w p →
      ∃ (z z' : V) (p₁ : G.Walk u z) (hadj : G.Adj z z') (p₂ : G.Walk z' v),
        p = p₁.append (.cons hadj p₂) ∧
        SimpleGraph.walkLength w p₁ < δ ∧
        δ ≤ SimpleGraph.walkLength w p₁ + w s(z, z') := by
  induction p with
  | nil => intro δ hδ hle; simp at hle; linarith
  | cons hadj q ih =>
    rename_i a b c
    intro δ hδ hle
    rw [SimpleGraph.walkLength_cons] at hle
    by_cases h1 : δ ≤ w s(a, b)
    · exact ⟨a, b, .nil, hadj, q, rfl, by simpa using hδ, by simpa using h1⟩
    · have hδ' : 0 < δ - w s(a, b) := by linarith
      obtain ⟨z, z', q₁, hadj', q₂, hq, hlt, hge⟩ := ih hδ' (by linarith)
      refine ⟨z, z', .cons hadj q₁, hadj', q₂, by simp [hq], ?_, ?_⟩
      · rw [SimpleGraph.walkLength_cons]; linarith
      · rw [SimpleGraph.walkLength_cons]; linarith

private theorem support_dropLast_subset_of_append {V : Type u} {G : SimpleGraph V}
    {u z z' v : V} (p₁ : G.Walk u z) (hadj : G.Adj z z') (p₂ : G.Walk z' v) :
    ∀ x ∈ p₂.support.dropLast, x ∈ (p₁.append (.cons hadj p₂)).support.dropLast := by
  intro x hx
  have hsup : (p₁.append (.cons hadj p₂)).support = p₁.support ++ p₂.support := by
    rw [SimpleGraph.Walk.support_append, SimpleGraph.Walk.support_cons]
    rfl
  rw [hsup, List.dropLast_append_of_ne_nil (SimpleGraph.Walk.support_ne_nil p₂)]
  exact List.mem_append_right _ hx

private theorem start_mem_support_dropLast_of_length_pos {V : Type u} {G : SimpleGraph V}
    {u v : V} (p : G.Walk u v) (hpos : 0 < p.length) : u ∈ p.support.dropLast := by
  cases p with
  | nil => simp at hpos
  | cons hadj q =>
    rw [SimpleGraph.Walk.support_cons,
      List.dropLast_cons_of_ne_nil (SimpleGraph.Walk.support_ne_nil q)]
    exact List.mem_cons_self

private theorem walk_cons_of_pos {V : Type u} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (h : 0 < p.length) :
    ∃ (b : V) (hadj : G.Adj u b) (q : G.Walk b v), p = .cons hadj q := by
  cases p with
  | nil => simp at h
  | cons hadj q => exact ⟨_, hadj, q, rfl⟩

/-- **Greedy 3-Hop Jump Lemma**: along any walk `p : G.Walk u v` whose non-terminal vertices are
all strictly farther than `δ > 0` from `A'`, if `walkLength w p < (k + 1) * δ`, then `v` is
reached from `u` in `≤ 3 * k + 2` hops in `(G₁, w₁)` with distance `≤ walkLength w p`. -/
theorem greedy_three_hop_jump {V : Type u}
    {G G₁ : SimpleGraph V} {w w₁ : Sym2 V → ℝ}
    (hw : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w s(a, b))
    (hG : G ≤ G₁) (hw₁0 : ∀ ⦃a b : V⦄, G₁.Adj a b → 0 ≤ w₁ s(a, b))
    (hw₁le : ∀ ⦃a b : V⦄, G.Adj a b → w₁ s(a, b) ≤ w s(a, b))
    (A' : Finset V)
    (htwo : ∀ x y : V, graphDist G w x y < ⊤ →
      (∀ a ∈ A', graphDist G w x y < graphDist G w x a) →
      hopDist G₁ w₁ 2 x y = graphDist G w x y)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ (k : ℕ) {u v : V} (p : G.Walk u v),
      (∀ x ∈ p.support.dropLast, ∀ a ∈ A', ENNReal.ofReal δ < graphDist G w x a) →
      SimpleGraph.walkLength w p < ((k + 1 : ℕ) : ℝ) * δ →
      hopDist G₁ w₁ (3 * k + 2) u v ≤ ENNReal.ofReal (SimpleGraph.walkLength w p) := by
  intro k
  induction k with
  | zero =>
    intro u v p hfar hlt
    simp only [Nat.cast_one, one_mul, Nat.mul_zero, zero_add] at hlt ⊢
    by_cases hlen : p.length = 0
    · have huv : u = v := SimpleGraph.Walk.eq_of_length_eq_zero hlen
      subst huv; simp
    · have hu : u ∈ p.support.dropLast :=
        start_mem_support_dropLast_of_length_pos p (Nat.pos_of_ne_zero hlen)
      have hd_le : graphDist G w u v ≤ ENNReal.ofReal (SimpleGraph.walkLength w p) :=
        graphDist_le_of_walk p
      have hlt_e : ENNReal.ofReal (SimpleGraph.walkLength w p) < ENNReal.ofReal δ :=
        (ENNReal.ofReal_lt_ofReal_iff hδ).mpr hlt
      have h2 := htwo u v (lt_of_le_of_lt hd_le ENNReal.ofReal_lt_top) fun a ha ↦
        lt_of_le_of_lt hd_le (lt_trans hlt_e (hfar u hu a ha))
      exact h2.le.trans hd_le
  | succ k ih =>
    intro u v p hfar hlt
    by_cases hsmall : SimpleGraph.walkLength w p < δ
    · have h0 := ih p hfar (lt_of_lt_of_le hsmall
        (le_mul_of_one_le_left hδ.le (by exact_mod_cast Nat.succ_pos k)))
      exact (hopDist_anti_hops (by omega) u v).trans h0
    · obtain ⟨z, z', p₁, hadj, p₂, hp_eq, hp₁_lt, hcross⟩ :=
        walk_first_crossing p hδ (le_of_not_gt hsmall)
      have hlen_split : SimpleGraph.walkLength w p =
          SimpleGraph.walkLength w p₁ + w s(z, z') + SimpleGraph.walkLength w p₂ := by
        rw [hp_eq, SimpleGraph.walkLength_append, SimpleGraph.walkLength_cons]; ring
      have hp₂_lt : SimpleGraph.walkLength w p₂ < ((k + 1 : ℕ) : ℝ) * δ := by
        have hk2 : ((k + 1 + 1 : ℕ) : ℝ) * δ = ((k + 1 : ℕ) : ℝ) * δ + δ := by push_cast; ring
        linarith
      have hfar₂ : ∀ x ∈ p₂.support.dropLast, ∀ a ∈ A', ENNReal.ofReal δ < graphDist G w x a :=
        fun x hx ↦ hfar x (hp_eq ▸ support_dropLast_subset_of_append p₁ hadj p₂ x hx)
      have hp_pos : 0 < p.length := by
        rw [hp_eq, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons]; omega
      have hu_dl : u ∈ p.support.dropLast := start_mem_support_dropLast_of_length_pos p hp_pos
      have hstep1 : hopDist G₁ w₁ 2 u z ≤ ENNReal.ofReal (SimpleGraph.walkLength w p₁) := by
        have hd_le : graphDist G w u z ≤ ENNReal.ofReal (SimpleGraph.walkLength w p₁) :=
          graphDist_le_of_walk p₁
        have hlt_e : ENNReal.ofReal (SimpleGraph.walkLength w p₁) < ENNReal.ofReal δ :=
          (ENNReal.ofReal_lt_ofReal_iff hδ).mpr hp₁_lt
        have h2 := htwo u z (lt_of_le_of_lt hd_le ENNReal.ofReal_lt_top) fun a ha ↦
          lt_of_le_of_lt hd_le (lt_trans hlt_e (hfar u hu_dl a ha))
        exact h2.le.trans hd_le
      have hstep2 : hopDist G₁ w₁ 1 z z' ≤ ENNReal.ofReal (w s(z, z')) :=
        (hopDist_adj_le (ℓ := 1) le_rfl (hG hadj)).trans (ENNReal.ofReal_le_ofReal (hw₁le hadj))
      have hstep3 : hopDist G₁ w₁ (3 * k + 2) z' v ≤
          ENNReal.ofReal (SimpleGraph.walkLength w p₂) := ih p₂ hfar₂ hp₂_lt
      calc hopDist G₁ w₁ (3 * (k + 1) + 2) u v
          = hopDist G₁ w₁ ((2 + 1) + (3 * k + 2)) u v := by congr 1; omega
        _ ≤ hopDist G₁ w₁ (2 + 1) u z' + hopDist G₁ w₁ (3 * k + 2) z' v :=
            hopDist_triangle_add hw₁0 (2 + 1) (3 * k + 2) u z' v
        _ ≤ (hopDist G₁ w₁ 2 u z + hopDist G₁ w₁ 1 z z') + hopDist G₁ w₁ (3 * k + 2) z' v :=
            add_le_add (hopDist_triangle_add hw₁0 2 1 u z z') le_rfl
        _ ≤ (ENNReal.ofReal (SimpleGraph.walkLength w p₁) + ENNReal.ofReal (w s(z, z'))) +
              ENNReal.ofReal (SimpleGraph.walkLength w p₂) :=
            add_le_add (add_le_add hstep1 hstep2) hstep3
        _ = ENNReal.ofReal (SimpleGraph.walkLength w p) := by
            rw [← ENNReal.ofReal_add (SimpleGraph.walkLength_nonneg w hw p₁) (hw hadj),
              ← ENNReal.ofReal_add (add_nonneg (SimpleGraph.walkLength_nonneg w hw p₁) (hw hadj))
                (SimpleGraph.walkLength_nonneg w hw p₂), ← hlen_split]

private theorem walk_split_at_idx {V : Type u} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) : ∀ k ≤ p.length,
      ∃ (p₁ : G.Walk u (p.getVert k)) (p₂ : G.Walk (p.getVert k) v),
        p₁.length = k ∧ p₂.length = p.length - k ∧ p = p₁.append p₂ ∧
        (∀ j ≤ k, p₁.getVert j = p.getVert j) ∧
        (∀ j ≤ p.length - k, p₂.getVert j = p.getVert (k + j)) := by
  induction p with
  | nil =>
    intro k hk
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
    subst hk0
    exact ⟨.nil, .nil, rfl, rfl, rfl, fun j hj ↦ by simp [Nat.eq_zero_of_le_zero hj],
      fun j hj ↦ by simp [Nat.eq_zero_of_le_zero hj]⟩
  | cons hadj q ih =>
    intro k hk
    cases k with
    | zero =>
      refine ⟨.nil, .cons hadj q, rfl, (Nat.sub_zero _).symm, rfl, fun j hj ↦ ?_,
        fun j _ ↦ ?_⟩
      · have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj; subst hj0; rfl
      · exact congrArg (SimpleGraph.Walk.cons hadj q).getVert (Nat.zero_add j).symm
    | succ k' =>
      have hk' : k' ≤ q.length := by simp at hk; omega
      obtain ⟨q₁, q₂, h1, h2, heq, hg1, hg2⟩ := ih k' hk'
      refine ⟨.cons hadj q₁, q₂, by simp [h1], ?_, by simp [heq], fun j hj ↦ ?_, fun j hj ↦ ?_⟩
      · exact h2.trans (by rw [SimpleGraph.Walk.length_cons]; omega)
      · cases j with
        | zero => rfl
        | succ j' => simpa using hg1 j' (by omega)
      · have hsub : (SimpleGraph.Walk.cons hadj q).length - (k' + 1) = q.length - k' := by
          simp only [SimpleGraph.Walk.length_cons]; omega
        rw [show k' + 1 + j = (k' + j) + 1 by omega]
        simpa using hg2 j (hsub ▸ hj)

private theorem mem_support_dropLast_iff_getVert {V : Type u} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (x : V) :
    x ∈ p.support.dropLast → ∃ t < p.length, p.getVert t = x := by
  intro hx
  obtain ⟨t, ht, hget⟩ := List.getElem_of_mem hx
  have hlen : p.support.dropLast.length = p.length := by
    rw [List.length_dropLast, SimpleGraph.Walk.length_support]; omega
  have ht_lt : t < p.length := hlen ▸ ht
  refine ⟨t, ht_lt, ?_⟩
  rw [← SimpleGraph.Walk.support_getElem_eq_getVert p
    (by rw [SimpleGraph.Walk.length_support]; omega)]
  rw [← hget, List.getElem_dropLast ht]

/-- Given a hitting set `A'` intersecting `topM (d_G v) m` whenever `v`'s component has size `≥ m`,
there exists a closest vertex `aStar ∈ A'` achieving exact 2-hop distance in `(G₁, w₁)`. -/
private theorem exists_closest_two_hop {V : Type u} [Fintype V] [DecidableEq V]
    {G G₁ : SimpleGraph V} {w w₁ : Sym2 V → ℝ} {m : ℕ}
    (htop2 : ∀ u v : V, v ∈ topM (graphDist G w u) m →
      hopDist G₁ w₁ 2 u v = graphDist G w u v)
    (A' : Finset V)
    (hhit : ∀ v : V, m ≤ (Finset.univ.filter fun y : V ↦ graphDist G w v y < ⊤).card →
      (A' ∩ topM (graphDist G w v) m).Nonempty)
    (v : V) {b : ℝ≥0∞} (hb : b < ⊤) (hex : ∃ a ∈ A', graphDist G w v a ≤ b) :
    ∃ a ∈ A', graphDist G w v a ≤ b ∧ hopDist G₁ w₁ 2 v a = graphDist G w v a := by
  classical
  have hne : A'.Nonempty := by rcases hex with ⟨a, ha, _⟩; exact ⟨a, ha⟩
  obtain ⟨aStar, haStar, hmin⟩ := Finset.exists_min_image A' (distRank (graphDist G w v)) hne
  have hle_all : ∀ a ∈ A', graphDist G w v aStar ≤ graphDist G w v a := by
    intro a ha
    have hr := hmin a ha
    rcases distLt_trichotomous (graphDist G w v) aStar a with hlt | rfl | hgt
    · exact le_of_distLt hlt
    · exact le_rfl
    · exact absurd (distRank_lt_of_distLt hgt) (not_lt_of_ge hr)
  obtain ⟨a₀, ha₀, hda₀⟩ := hex
  have hdaStar : graphDist G w v aStar ≤ b := (hle_all a₀ ha₀).trans hda₀
  have hfin : graphDist G w v aStar < ⊤ := lt_of_le_of_lt hdaStar hb
  have hmem_top : aStar ∈ topM (graphDist G w v) m := by
    by_cases hmv : m ≤ (Finset.univ.filter fun y : V ↦ graphDist G w v y < ⊤).card
    · obtain ⟨a₁, ha₁⟩ := hhit v hmv
      rw [Finset.mem_inter] at ha₁
      rw [mem_topM_iff]
      exact ⟨hfin, lt_of_le_of_lt (hmin a₁ ha₁.1) (mem_topM_iff.mp ha₁.2).2⟩
    · refine mem_topM_of_le_card hfin ?_
      have hsub : (Finset.univ.filter fun y : V ↦ graphDist G w v y ≤ graphDist G w v aStar) ⊆
          (Finset.univ.filter fun y : V ↦ graphDist G w v y < ⊤) := by
        intro y hy
        rw [Finset.mem_filter] at hy ⊢
        exact ⟨Finset.mem_univ y, lt_of_le_of_lt hy.2 hfin⟩
      exact (Finset.card_le_card hsub).trans (by omega)
  exact ⟨aStar, haStar, hdaStar, htop2 v aStar hmem_top⟩

private theorem two_hop_of_lt_dist_hit {V : Type u} [Fintype V] [DecidableEq V]
    {G G₁ : SimpleGraph V} {w w₁ : Sym2 V → ℝ} {m : ℕ}
    (htop2 : ∀ u v : V, v ∈ topM (graphDist G w u) m →
      hopDist G₁ w₁ 2 u v = graphDist G w u v)
    (A' : Finset V)
    (hhit : ∀ v : V, m ≤ (Finset.univ.filter fun y : V ↦ graphDist G w v y < ⊤).card →
      (A' ∩ topM (graphDist G w v) m).Nonempty)
    (x y : V) (hfin : graphDist G w x y < ⊤)
    (hlt : ∀ a ∈ A', graphDist G w x y < graphDist G w x a) :
    hopDist G₁ w₁ 2 x y = graphDist G w x y := by
  classical
  refine htop2 x y ?_
  by_cases hmx : m ≤ (Finset.univ.filter fun z : V ↦ graphDist G w x z < ⊤).card
  · obtain ⟨a, ha⟩ := hhit x hmx
    rw [Finset.mem_inter] at ha
    rw [mem_topM_iff]
    have hlt_ya : distLt (graphDist G w x) y a := by
      rcases distLt_trichotomous (graphDist G w x) y a with hlt' | rfl | hgt
      · exact hlt'
      · exact absurd (hlt y ha.1) (lt_irrefl _)
      · exact absurd (le_of_distLt hgt) (not_le_of_gt (hlt a ha.1))
    exact ⟨hfin, lt_trans (distRank_lt_of_distLt hlt_ya) (mem_topM_iff.mp ha.2).2⟩
  · refine mem_topM_of_le_card hfin ?_
    have hsub : (Finset.univ.filter fun z : V ↦ graphDist G w x z ≤ graphDist G w x y) ⊆
        (Finset.univ.filter fun z : V ↦ graphDist G w x z < ⊤) := by
      intro z hz
      rw [Finset.mem_filter] at hz ⊢
      exact ⟨Finset.mem_univ z, lt_of_le_of_lt hz.2 hfin⟩
    exact (Finset.card_le_card hsub).trans (by omega)

/-- **`(8 / 7)^r` Inductive Skeleton Stretch Bound**:
For every `r : ℕ` and every `a₁, a₂ ∈ A'` with `d_G(a₁, a₂) ≤ (8 / 7)^r`, the exact skeleton
distance `skelDist` on `A'` with hop-`h` edge weights (`h = 3 * ⌈4 / ε'⌉ + 8`, `0 < ε' ≤ 1 / 2`)
satisfies `skelDist a₁ a₂ ≤ (1 + ε')^r * d_G(a₁, a₂)`. -/
theorem skeleton_apsp_stretch {V : Type u} [Fintype V] [DecidableEq V]
    {G G₁ : SimpleGraph V} {w w₁ : Sym2 V → ℝ}
    (hu : IsUnitLowerBounded G w)
    (hG : G ≤ G₁) (hw₁0 : ∀ ⦃a b : V⦄, G₁.Adj a b → 0 ≤ w₁ s(a, b))
    (hw₁le : ∀ ⦃a b : V⦄, G.Adj a b → w₁ s(a, b) ≤ w s(a, b))
    {m : ℕ}
    (htop2 : ∀ u v : V, v ∈ topM (graphDist G w u) m →
      hopDist G₁ w₁ 2 u v = graphDist G w u v)
    (A' : Finset V)
    (hhit : ∀ v : V, m ≤ (Finset.univ.filter fun y : V ↦ graphDist G w v y < ⊤).card →
      (A' ∩ topM (graphDist G w v) m).Nonempty)
    {ε' : ℝ} (hε'0 : 0 < ε') (hε'half : ε' ≤ 1 / 2)
    {α : Type*} (f : α → V) (hsurj : ∀ a ∈ A', ∃ i : α, f i = a)
    {M : α → α → ℝ≥0∞}
    (hM_eq : ∀ i j, M i j = hopDist G₁ w₁ (3 * Nat.ceil (4 / ε') + 8) (f i) (f j)) :
    ∀ (r : ℕ) (i₁ i₂ : α), f i₁ ∈ A' → f i₂ ∈ A' →
      graphDist G w (f i₁) (f i₂) ≤ ENNReal.ofReal ((8 / 7 : ℝ) ^ r) →
      skelDist M i₁ i₂ ≤ ENNReal.ofReal ((1 + ε') ^ r) * graphDist G w (f i₁) (f i₂) := by
  classical
  have hw0 : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w s(a, b) := fun a b h ↦ by linarith [hu h]
  let h := 3 * Nat.ceil (4 / ε') + 8
  have hMsym : ∀ i j, M i j = M j i := fun i j ↦ by
    rw [hM_eq i j, hM_eq j i, hopDist_comm]
  have htwo := two_hop_of_lt_dist_hit htop2 A' hhit
  intro r
  induction r with
  | zero =>
    intro i₁ i₂ _ _ hd
    simp only [pow_zero, ENNReal.ofReal_one, one_mul] at hd ⊢
    have hle1 : hopDist G w 1 (f i₁) (f i₂) = graphDist G w (f i₁) (f i₂) :=
      hopDist_eq_graphDist_of_unit_lower hu (by simpa using hd)
    calc skelDist M i₁ i₂ ≤ M i₁ i₂ := skelDist_le_entry hMsym i₁ i₂
      _ = hopDist G₁ w₁ h (f i₁) (f i₂) := hM_eq i₁ i₂
      _ ≤ hopDist G₁ w₁ 1 (f i₁) (f i₂) := hopDist_anti_hops (by omega) _ _
      _ ≤ hopDist G w 1 (f i₁) (f i₂) := hopDist_mono_graph hG hw₁le 1 _ _
      _ = graphDist G w (f i₁) (f i₂) := hle1
  | succ r ih =>
    intro i₁ i₂ hi₁ hi₂ hd
    let a₁ := f i₁
    let a₂ := f i₂
    by_cases heq : a₁ = a₂
    · have hM0 : M i₁ i₂ = 0 := by
        rw [hM_eq i₁ i₂]; change hopDist G₁ w₁ h a₁ a₂ = 0; rw [heq, hopDist_self]
      calc skelDist M i₁ i₂ ≤ M i₁ i₂ := skelDist_le_entry hMsym i₁ i₂
        _ = 0 := hM0
        _ ≤ _ := zero_le
    · have hfin : graphDist G w a₁ a₂ < ⊤ := lt_of_le_of_lt hd ENNReal.ofReal_lt_top
      have hreach : G.Reachable a₁ a₂ := by
        by_contra hnr; exact hfin.ne (graphDist_eq_top_of_not_reachable hnr)
      obtain ⟨p, -, hpeq⟩ := exists_isPath_eq_graphDist hw0 hreach
      let D : ℝ := SimpleGraph.walkLength w p
      have hD_pos : 0 < D := by
        have hp_pos : 1 ≤ p.length := by
          by_contra h0
          exact heq (SimpleGraph.Walk.eq_of_length_eq_zero (p := p) (by omega))
        have h1 : (1 : ℝ) ≤ (p.length : ℝ) := by exact_mod_cast hp_pos
        linarith [walk_length_le_walkLength_of_unit hu p]
      have hD_le_pow : D ≤ (8 / 7 : ℝ) ^ (r + 1) := by
        have h1 : ENNReal.ofReal D ≤ ENNReal.ofReal ((8 / 7 : ℝ) ^ (r + 1)) := by
          rw [show ENNReal.ofReal D = graphDist G w a₁ a₂ from hpeq]; exact hd
        exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1
      let δ : ℝ := (ε' / 4) * D
      have hδ_pos : 0 < δ := by positivity
      have hp_add : ∀ k ≤ p.length,
          graphDist G w a₁ (p.getVert k) + graphDist G w (p.getVert k) a₂ = ENNReal.ofReal D := by
        intro k hk
        obtain ⟨p₁, p₂, _, _, hp12, _, _⟩ := walk_split_at_idx p k hk
        have h1 := graphDist_le_of_walk (w := w) p₁
        have h2 := graphDist_le_of_walk (w := w) p₂
        have hsum : ENNReal.ofReal (SimpleGraph.walkLength w p₁) +
            ENNReal.ofReal (SimpleGraph.walkLength w p₂) = ENNReal.ofReal D := by
          rw [← ENNReal.ofReal_add (SimpleGraph.walkLength_nonneg w hw0 p₁)
            (SimpleGraph.walkLength_nonneg w hw0 p₂), ← SimpleGraph.walkLength_append, ← hp12]
        exact le_antisymm (hsum ▸ add_le_add h1 h2)
          (hpeq ▸ graphDist_triangle hw0 a₁ (p.getVert k) a₂)
      have hp_sub_eq : ∀ {j₁ j₂ : ℕ} (_ : j₁ ≤ j₂) (_ : j₂ ≤ p.length)
          (q : G.Walk (p.getVert j₁) (p.getVert j₂)),
          (∃ (pL : G.Walk a₁ (p.getVert j₁)) (pR : G.Walk (p.getVert j₂) a₂),
            p = (pL.append q).append pR) →
          ENNReal.ofReal (SimpleGraph.walkLength w q) =
            graphDist G w (p.getVert j₁) (p.getVert j₂) ∧
          graphDist G w a₁ (p.getVert j₁) + graphDist G w (p.getVert j₁) (p.getVert j₂) +
            graphDist G w (p.getVert j₂) a₂ = ENNReal.ofReal D := by
        intro j₁ j₂ _ _ q ⟨pL, pR, hpe⟩
        have hsum : ENNReal.ofReal (SimpleGraph.walkLength w pL) +
            ENNReal.ofReal (SimpleGraph.walkLength w q) +
            ENNReal.ofReal (SimpleGraph.walkLength w pR) = ENNReal.ofReal D := by
          rw [← ENNReal.ofReal_add (SimpleGraph.walkLength_nonneg w hw0 pL)
            (SimpleGraph.walkLength_nonneg w hw0 q),
            ← ENNReal.ofReal_add (add_nonneg (SimpleGraph.walkLength_nonneg w hw0 pL)
              (SimpleGraph.walkLength_nonneg w hw0 q)) (SimpleGraph.walkLength_nonneg w hw0 pR),
            ← SimpleGraph.walkLength_append, ← SimpleGraph.walkLength_append, ← hpe]
        have hL := graphDist_le_of_walk (w := w) pL
        have hQ := graphDist_le_of_walk (w := w) q
        have hR := graphDist_le_of_walk (w := w) pR
        have htri : ENNReal.ofReal D ≤ graphDist G w a₁ (p.getVert j₁) +
            graphDist G w (p.getVert j₁) (p.getVert j₂) + graphDist G w (p.getVert j₂) a₂ := by
          rw [hpeq]
          exact (graphDist_triangle hw0 a₁ (p.getVert j₂) a₂).trans
            (add_le_add (graphDist_triangle hw0 a₁ (p.getVert j₁) (p.getVert j₂)) le_rfl)
        have htot_eq : graphDist G w a₁ (p.getVert j₁) +
            graphDist G w (p.getVert j₁) (p.getVert j₂) + graphDist G w (p.getVert j₂) a₂ =
            ENNReal.ofReal D :=
          le_antisymm (hsum ▸ add_le_add (add_le_add hL hQ) hR) htri
        have hq_eq : ENNReal.ofReal (SimpleGraph.walkLength w q) =
            graphDist G w (p.getVert j₁) (p.getVert j₂) := by
          by_contra hne
          have hlt := lt_of_le_of_ne hQ (Ne.symm hne)
          have hLfin : graphDist G w a₁ (p.getVert j₁) ≠ ⊤ :=
            (lt_of_le_of_lt hL ENNReal.ofReal_lt_top).ne
          have hRfin : graphDist G w (p.getVert j₂) a₂ ≠ ⊤ :=
            (lt_of_le_of_lt hR ENNReal.ofReal_lt_top).ne
          have h1 : graphDist G w a₁ (p.getVert j₁) + graphDist G w (p.getVert j₁) (p.getVert j₂) <
              ENNReal.ofReal (SimpleGraph.walkLength w pL) +
                ENNReal.ofReal (SimpleGraph.walkLength w q) :=
            lt_of_lt_of_le (ENNReal.add_lt_add_left hLfin hlt) (add_le_add hL le_rfl)
          have h2 : graphDist G w a₁ (p.getVert j₁) +
              graphDist G w (p.getVert j₁) (p.getVert j₂) + graphDist G w (p.getVert j₂) a₂ <
              ENNReal.ofReal D := by
            rw [← hsum]
            exact lt_of_lt_of_le (ENNReal.add_lt_add_right hRfin h1) (add_le_add le_rfl hR)
          exact not_lt_of_ge htri h2
        exact ⟨hq_eq, htot_eq⟩
      have h78 : (7 / 8 : ℝ) * D ≤ (8 / 7 : ℝ) ^ r := by
        have : (8 / 7 : ℝ) ^ (r + 1) = (8 / 7 : ℝ) * (8 / 7 : ℝ) ^ r := by ring
        linarith
      by_cases hmid : ∃ k ≤ p.length,
          ENNReal.ofReal (D / 4) ≤ graphDist G w a₁ (p.getVert k) ∧
          graphDist G w a₁ (p.getVert k) ≤ ENNReal.ofReal (3 * D / 4) ∧
          ∃ a ∈ A', graphDist G w (p.getVert k) a ≤ ENNReal.ofReal δ
      · rcases hmid with ⟨k, hk, hlo, hhi, a, ha, hda⟩
        obtain ⟨j, hj⟩ := hsurj a ha
        have hda1 : graphDist G w a₁ a ≤ ENNReal.ofReal ((7 / 8 : ℝ) * D) := by
          calc graphDist G w a₁ a
              ≤ graphDist G w a₁ (p.getVert k) + graphDist G w (p.getVert k) a :=
                graphDist_triangle hw0 a₁ (p.getVert k) a
            _ ≤ ENNReal.ofReal (3 * D / 4) + ENNReal.ofReal δ := add_le_add hhi hda
            _ = ENNReal.ofReal (3 * D / 4 + δ) :=
                (ENNReal.ofReal_add (by positivity) hδ_pos.le).symm
            _ ≤ ENNReal.ofReal ((7 / 8 : ℝ) * D) :=
                ENNReal.ofReal_le_ofReal (by dsimp only [δ]; nlinarith)
        have hd2_le : graphDist G w (p.getVert k) a₂ ≤ ENNReal.ofReal (3 * D / 4) := by
          have hsum := hp_add k hk
          have hfin_k : graphDist G w a₁ (p.getVert k) ≠ ⊤ :=
            (lt_of_le_of_lt hhi ENNReal.ofReal_lt_top).ne
          have hfin_2 : graphDist G w (p.getVert k) a₂ ≠ ⊤ := by
            intro ht; rw [ht, add_top] at hsum; exact ENNReal.ofReal_ne_top hsum.symm
          have hreal : (graphDist G w a₁ (p.getVert k)).toReal +
              (graphDist G w (p.getVert k) a₂).toReal = D := by
            rw [← ENNReal.toReal_add hfin_k hfin_2, hsum, ENNReal.toReal_ofReal hD_pos.le]
          have hlo_r : D / 4 ≤ (graphDist G w a₁ (p.getVert k)).toReal := by
            rw [← ENNReal.toReal_ofReal (by positivity : 0 ≤ D / 4)]
            exact (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hfin_k).mpr hlo
          rw [← ENNReal.ofReal_toReal hfin_2]
          exact ENNReal.ofReal_le_ofReal (by linarith)
        have hda2 : graphDist G w a a₂ ≤ ENNReal.ofReal ((7 / 8 : ℝ) * D) := by
          calc graphDist G w a a₂
              ≤ graphDist G w a (p.getVert k) + graphDist G w (p.getVert k) a₂ :=
                graphDist_triangle hw0 a (p.getVert k) a₂
            _ ≤ ENNReal.ofReal δ + ENNReal.ofReal (3 * D / 4) :=
                add_le_add (graphDist_comm G w a (p.getVert k) ▸ hda) hd2_le
            _ = ENNReal.ofReal (δ + 3 * D / 4) :=
                (ENNReal.ofReal_add hδ_pos.le (by positivity)).symm
            _ ≤ ENNReal.ofReal ((7 / 8 : ℝ) * D) :=
                ENNReal.ofReal_le_ofReal (by dsimp only [δ]; nlinarith)
        have hih1 := ih i₁ j hi₁ (hj.symm ▸ ha)
          (hj.symm ▸ hda1.trans (ENNReal.ofReal_le_ofReal h78))
        have hih2 := ih j i₂ (hj.symm ▸ ha) hi₂
          (hj.symm ▸ hda2.trans (ENNReal.ofReal_le_ofReal h78))
        rw [hj] at hih1 hih2
        have hsum_tri : graphDist G w a₁ a + graphDist G w a a₂ ≤
            ENNReal.ofReal (1 + ε') * ENNReal.ofReal D := by
          calc graphDist G w a₁ a + graphDist G w a a₂
              ≤ (graphDist G w a₁ (p.getVert k) + graphDist G w (p.getVert k) a) +
                (graphDist G w a (p.getVert k) + graphDist G w (p.getVert k) a₂) :=
                add_le_add (graphDist_triangle hw0 _ _ _) (graphDist_triangle hw0 _ _ _)
            _ = (graphDist G w a₁ (p.getVert k) + graphDist G w (p.getVert k) a₂) +
                (graphDist G w (p.getVert k) a + graphDist G w (p.getVert k) a) := by
                rw [graphDist_comm G w a (p.getVert k)]; ring
            _ ≤ ENNReal.ofReal D + (ENNReal.ofReal δ + ENNReal.ofReal δ) := by
                rw [hp_add k hk]; exact add_le_add le_rfl (add_le_add hda hda)
            _ = ENNReal.ofReal (D + 2 * δ) := by
                rw [← ENNReal.ofReal_add hδ_pos.le hδ_pos.le,
                  ← ENNReal.ofReal_add hD_pos.le (by positivity)]; ring_nf
            _ ≤ ENNReal.ofReal ((1 + ε') * D) :=
                ENNReal.ofReal_le_ofReal (by dsimp only [δ]; nlinarith)
            _ = ENNReal.ofReal (1 + ε') * ENNReal.ofReal D :=
                ENNReal.ofReal_mul (by linarith)
        calc skelDist M i₁ i₂
            ≤ skelDist M i₁ j + skelDist M j i₂ := skelDist_triangle M i₁ j i₂
          _ ≤ ENNReal.ofReal ((1 + ε') ^ r) * graphDist G w a₁ a +
              ENNReal.ofReal ((1 + ε') ^ r) * graphDist G w a a₂ := add_le_add hih1 hih2
          _ = ENNReal.ofReal ((1 + ε') ^ r) * (graphDist G w a₁ a + graphDist G w a a₂) :=
              (mul_add _ _ _).symm
          _ ≤ ENNReal.ofReal ((1 + ε') ^ r) * (ENNReal.ofReal (1 + ε') * ENNReal.ofReal D) := by
              gcongr
          _ = ENNReal.ofReal ((1 + ε') ^ (r + 1)) * graphDist G w a₁ a₂ := by
              rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← pow_succ, hpeq]
      · push Not at hmid
        let Sleft : Finset ℕ := (Finset.range (p.length + 1)).filter fun k ↦
          graphDist G w a₁ (p.getVert k) < ENNReal.ofReal (D / 4) ∧
          ∃ a ∈ A', graphDist G w (p.getVert k) a ≤ ENNReal.ofReal δ
        have h0_mem : 0 ∈ Sleft := by
          rw [Finset.mem_filter, Finset.mem_range]
          refine ⟨Nat.zero_lt_succ _, ?_, a₁, hi₁, ?_⟩
          · simp only [SimpleGraph.Walk.getVert_zero, graphDist_self]
            exact ENNReal.ofReal_pos.mpr (by positivity)
          · simp
        let k₁ : ℕ := Sleft.max' ⟨0, h0_mem⟩
        have hk₁_mem : k₁ ∈ Sleft := Finset.max'_mem Sleft ⟨0, h0_mem⟩
        have hk₁_le : k₁ ≤ p.length :=
          Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hk₁_mem).1)
        have hk₁_lt : graphDist G w a₁ (p.getVert k₁) < ENNReal.ofReal (D / 4) :=
          (Finset.mem_filter.mp hk₁_mem).2.1
        have hk₁_ex : ∃ a ∈ A', graphDist G w (p.getVert k₁) a ≤ ENNReal.ofReal δ :=
          (Finset.mem_filter.mp hk₁_mem).2.2
        let Sright : Finset ℕ := (Finset.range (p.length + 1)).filter fun k ↦
          k₁ < k ∧ ∃ a ∈ A', graphDist G w (p.getVert k) a ≤ ENNReal.ofReal δ
        have hL_gt : k₁ < p.length := by
          by_contra hge
          have heqL : k₁ = p.length := le_antisymm hk₁_le (le_of_not_gt hge)
          rw [heqL, SimpleGraph.Walk.getVert_length, ← hpeq] at hk₁_lt
          have hlt' := (ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < D / 4)).mp hk₁_lt
          linarith
        have hL_mem : p.length ∈ Sright := by
          rw [Finset.mem_filter, Finset.mem_range]
          exact ⟨Nat.lt_succ_self _, hL_gt, a₂, hi₂, by simp⟩
        let k₂ : ℕ := Sright.min' ⟨p.length, hL_mem⟩
        have hk₂_mem : k₂ ∈ Sright := Finset.min'_mem Sright ⟨p.length, hL_mem⟩
        have hk₂_le : k₂ ≤ p.length :=
          Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hk₂_mem).1)
        have hk₁_lt_k₂ : k₁ < k₂ := (Finset.mem_filter.mp hk₂_mem).2.1
        have hk₂_ex : ∃ a ∈ A', graphDist G w (p.getVert k₂) a ≤ ENNReal.ofReal δ :=
          (Finset.mem_filter.mp hk₂_mem).2.2
        have hk₂_gt : ENNReal.ofReal (3 * D / 4) < graphDist G w a₁ (p.getVert k₂) := by
          have hnot_lt : ¬ graphDist G w a₁ (p.getVert k₂) < ENNReal.ofReal (D / 4) := by
            intro hlt
            have hmem : k₂ ∈ Sleft := Finset.mem_filter.mpr
              ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hk₂_le), hlt, hk₂_ex⟩
            exact not_le_of_gt hk₁_lt_k₂ (Finset.le_max' Sleft k₂ hmem)
          have hge_q : ENNReal.ofReal (D / 4) ≤ graphDist G w a₁ (p.getVert k₂) :=
            le_of_not_gt hnot_lt
          by_contra hle34
          rcases hk₂_ex with ⟨a, ha, hda⟩
          exact not_le_of_gt (hmid k₂ hk₂_le hge_q (le_of_not_gt hle34) a ha) hda
        have hk₂_to_a₂ : graphDist G w (p.getVert k₂) a₂ ≤ ENNReal.ofReal (D / 4) := by
          have hsum := hp_add k₂ hk₂_le
          have hfin1 : graphDist G w a₁ (p.getVert k₂) ≠ ⊤ := by
            intro ht; rw [ht, top_add] at hsum; exact ENNReal.ofReal_ne_top hsum.symm
          have hfin2 : graphDist G w (p.getVert k₂) a₂ ≠ ⊤ := by
            intro ht; rw [ht, add_top] at hsum; exact ENNReal.ofReal_ne_top hsum.symm
          have hreal : (graphDist G w a₁ (p.getVert k₂)).toReal +
              (graphDist G w (p.getVert k₂) a₂).toReal = D := by
            rw [← ENNReal.toReal_add hfin1 hfin2, hsum, ENNReal.toReal_ofReal hD_pos.le]
          have h34_r : 3 * D / 4 ≤ (graphDist G w a₁ (p.getVert k₂)).toReal := by
            rw [← ENNReal.toReal_ofReal (by positivity : 0 ≤ 3 * D / 4)]
            exact (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hfin1).mpr hk₂_gt.le
          rw [← ENNReal.ofReal_toReal hfin2]
          exact ENNReal.ofReal_le_ofReal (by linarith)
        have hinterior_far : ∀ t, k₁ < t → t < k₂ →
            ∀ a ∈ A', ENNReal.ofReal δ < graphDist G w (p.getVert t) a := by
          intro t ht1 ht2 a ha
          by_contra hle
          have hmem : t ∈ Sright := Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (ht2.le.trans hk₂_le)),
              ht1, a, ha, le_of_not_gt hle⟩
          exact not_le_of_gt ht2 (Finset.min'_le Sright t hmem)
        obtain ⟨a₁', ha₁', hda₁', h2a₁'⟩ :=
          exists_closest_two_hop htop2 A' hhit (p.getVert k₁) ENNReal.ofReal_lt_top hk₁_ex
        obtain ⟨a₂', ha₂', hda₂', h2a₂'⟩ :=
          exists_closest_two_hop htop2 A' hhit (p.getVert k₂) ENNReal.ofReal_lt_top hk₂_ex
        obtain ⟨j₁, hj₁⟩ := hsurj a₁' ha₁'
        obtain ⟨j₂, hj₂⟩ := hsurj a₂' ha₂'
        obtain ⟨pL, pRest, _, _, hp1, _, hgRest⟩ := walk_split_at_idx p k₁ hk₁_le
        have hlenRest : pRest.length = p.length - k₁ := by
          have := congrArg SimpleGraph.Walk.length hp1
          rw [SimpleGraph.Walk.length_append] at this; omega
        obtain ⟨q0, pR0, hq0_len, _, hp2, hqg0, _⟩ :=
          walk_split_at_idx pRest (k₂ - k₁) (by omega)
        have hv2 : pRest.getVert (k₂ - k₁) = p.getVert k₂ := by
          rw [hgRest (k₂ - k₁) (by omega), show k₁ + (k₂ - k₁) = k₂ by omega]
        let q : G.Walk (p.getVert k₁) (p.getVert k₂) := q0.copy rfl hv2
        let pR : G.Walk (p.getVert k₂) a₂ := pR0.copy hv2 rfl
        have hp_triple : p = (pL.append q).append pR := by
          have : pRest = q.append pR := by
            dsimp only [q, pR]; rw [SimpleGraph.Walk.append_copy_copy]; simpa using hp2
          rw [← SimpleGraph.Walk.append_assoc, ← this, ← hp1]
        obtain ⟨hq_eq, htot_eq⟩ := hp_sub_eq hk₁_lt_k₂.le hk₂_le q ⟨pL, pR, hp_triple⟩
        have hq_hops : hopDist G₁ w₁ (3 * Nat.ceil (4 / ε') + 4) (p.getVert k₁) (p.getVert k₂) ≤
            graphDist G w (p.getVert k₁) (p.getVert k₂) := by
          rw [← hq_eq]
          have hqlen : q.length = k₂ - k₁ := by
            dsimp only [q]; rw [SimpleGraph.Walk.length_copy, hq0_len]
          obtain ⟨w_first, hadj_first, qtail, hq_cases⟩ := walk_cons_of_pos q (by omega)
          have hfar_tail : ∀ x ∈ qtail.support.dropLast,
              ∀ a ∈ A', ENNReal.ofReal δ < graphDist G w x a := by
            intro x hx
            obtain ⟨t, ht, hget⟩ := mem_support_dropLast_iff_getVert qtail x hx
            have hqtlen : qtail.length + 1 = k₂ - k₁ := by
              have := congrArg SimpleGraph.Walk.length hq_cases
              rw [hqlen, SimpleGraph.Walk.length_cons] at this; exact this.symm
            have hx_eq : x = p.getVert (k₁ + (t + 1)) := by
              rw [← hget]
              have hg1 : q.getVert (t + 1) = qtail.getVert t := by rw [hq_cases]; rfl
              rw [← hg1]
              dsimp only [q]
              rw [SimpleGraph.Walk.getVert_copy, hqg0 (t + 1) (by omega),
                hgRest (t + 1) (by omega)]
            rw [hx_eq]
            exact hinterior_far (k₁ + (t + 1)) (by omega) (by omega)
          have htail_lt : SimpleGraph.walkLength w qtail <
              ((Nat.ceil (4 / ε') + 1 : ℕ) : ℝ) * δ := by
            have hq_le_D : SimpleGraph.walkLength w q ≤ D := by
              have h1 : ENNReal.ofReal (SimpleGraph.walkLength w q) ≤ ENNReal.ofReal D := by
                rw [hq_eq, ← htot_eq]
                exact (le_add_left le_rfl).trans le_self_add
              exact (ENNReal.ofReal_le_ofReal_iff hD_pos.le).mp h1
            have hqt_le : SimpleGraph.walkLength w qtail ≤ D := by
              have : SimpleGraph.walkLength w q = w s(p.getVert k₁, w_first) +
                  SimpleGraph.walkLength w qtail := by
                rw [hq_cases, SimpleGraph.walkLength_cons]
              linarith [hw0 hadj_first]
            have hceil : 4 / ε' ≤ (Nat.ceil (4 / ε') : ℝ) := Nat.le_ceil _
            have hD_le_c : D ≤ (Nat.ceil (4 / ε') : ℝ) * δ := by
              have hmul : (4 / ε') * δ ≤ (Nat.ceil (4 / ε') : ℝ) * δ :=
                mul_le_mul_of_nonneg_right hceil hδ_pos.le
              have heqD : (4 / ε') * δ = D := by dsimp only [δ]; field_simp
              linarith
            push_cast
            linarith
          have hjump := greedy_three_hop_jump hw0 hG hw₁0 hw₁le A' htwo hδ_pos
            (Nat.ceil (4 / ε')) qtail hfar_tail htail_lt
          have hfirst : hopDist G₁ w₁ 1 (p.getVert k₁) w_first ≤
              ENNReal.ofReal (w s(p.getVert k₁, w_first)) :=
            (hopDist_adj_le (ℓ := 1) le_rfl (hG hadj_first)).trans
              (ENNReal.ofReal_le_ofReal (hw₁le hadj_first))
          calc hopDist G₁ w₁ (3 * Nat.ceil (4 / ε') + 4) (p.getVert k₁) (p.getVert k₂)
              ≤ hopDist G₁ w₁ (1 + (3 * Nat.ceil (4 / ε') + 2)) (p.getVert k₁) (p.getVert k₂) :=
                hopDist_anti_hops (by omega) _ _
            _ ≤ hopDist G₁ w₁ 1 (p.getVert k₁) w_first +
                hopDist G₁ w₁ (3 * Nat.ceil (4 / ε') + 2) w_first (p.getVert k₂) :=
                hopDist_triangle_add hw₁0 1 _ _ _ _
            _ ≤ ENNReal.ofReal (w s(p.getVert k₁, w_first)) +
                ENNReal.ofReal (SimpleGraph.walkLength w qtail) := add_le_add hfirst hjump
            _ = ENNReal.ofReal (SimpleGraph.walkLength w q) := by
                rw [hq_cases, SimpleGraph.walkLength_cons,
                  ENNReal.ofReal_add (hw0 hadj_first)
                    (SimpleGraph.walkLength_nonneg w hw0 qtail)]
        have hmid_skel : skelDist M j₁ j₂ ≤
            ENNReal.ofReal δ + graphDist G w (p.getVert k₁) (p.getVert k₂) + ENNReal.ofReal δ := by
          calc skelDist M j₁ j₂ ≤ M j₁ j₂ := skelDist_le_entry hMsym j₁ j₂
            _ = hopDist G₁ w₁ h a₁' a₂' := by rw [hM_eq j₁ j₂, hj₁, hj₂]
            _ = hopDist G₁ w₁ (2 + ((3 * Nat.ceil (4 / ε') + 4) + 2)) a₁' a₂' := by congr 1; omega
            _ ≤ hopDist G₁ w₁ 2 a₁' (p.getVert k₁) +
                hopDist G₁ w₁ ((3 * Nat.ceil (4 / ε') + 4) + 2) (p.getVert k₁) a₂' :=
                hopDist_triangle_add hw₁0 2 _ _ _ _
            _ ≤ hopDist G₁ w₁ 2 a₁' (p.getVert k₁) +
                (hopDist G₁ w₁ (3 * Nat.ceil (4 / ε') + 4) (p.getVert k₁) (p.getVert k₂) +
                 hopDist G₁ w₁ 2 (p.getVert k₂) a₂') :=
                add_le_add le_rfl (hopDist_triangle_add hw₁0 _ 2 _ _ _)
            _ ≤ ENNReal.ofReal δ + (graphDist G w (p.getVert k₁) (p.getVert k₂) +
              ENNReal.ofReal δ) := by
                rw [hopDist_comm G₁ w₁ 2 a₁' (p.getVert k₁), h2a₁', h2a₂']
                exact add_le_add hda₁' (add_le_add hq_hops hda₂')
            _ = _ := by rw [add_assoc]
        have hd_out1 : graphDist G w a₁ a₁' ≤ ENNReal.ofReal ((7 / 8 : ℝ) * D) := by
          calc graphDist G w a₁ a₁'
              ≤ graphDist G w a₁ (p.getVert k₁) + graphDist G w (p.getVert k₁) a₁' :=
                graphDist_triangle hw0 _ _ _
            _ ≤ ENNReal.ofReal (D / 4) + ENNReal.ofReal δ := add_le_add hk₁_lt.le hda₁'
            _ = ENNReal.ofReal (D / 4 + δ) := (ENNReal.ofReal_add (by positivity) hδ_pos.le).symm
            _ ≤ ENNReal.ofReal ((7 / 8 : ℝ) * D) :=
                ENNReal.ofReal_le_ofReal (by dsimp only [δ]; nlinarith)
        have hd_out2 : graphDist G w a₂' a₂ ≤ ENNReal.ofReal ((7 / 8 : ℝ) * D) := by
          calc graphDist G w a₂' a₂
              ≤ graphDist G w a₂' (p.getVert k₂) + graphDist G w (p.getVert k₂) a₂ :=
                graphDist_triangle hw0 _ _ _
            _ ≤ ENNReal.ofReal δ + ENNReal.ofReal (D / 4) :=
                add_le_add (graphDist_comm G w a₂' (p.getVert k₂) ▸ hda₂') hk₂_to_a₂
            _ = ENNReal.ofReal (δ + D / 4) := (ENNReal.ofReal_add hδ_pos.le (by positivity)).symm
            _ ≤ ENNReal.ofReal ((7 / 8 : ℝ) * D) :=
                ENNReal.ofReal_le_ofReal (by dsimp only [δ]; nlinarith)
        have hih1 := ih i₁ j₁ hi₁ (hj₁.symm ▸ ha₁')
          (hj₁.symm ▸ hd_out1.trans (ENNReal.ofReal_le_ofReal h78))
        have hih2 := ih j₂ i₂ (hj₂.symm ▸ ha₂') hi₂
          (hj₂.symm ▸ hd_out2.trans (ENNReal.ofReal_le_ofReal h78))
        rw [hj₁] at hih1; rw [hj₂] at hih2
        have hpow_ge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal ((1 + ε') ^ r) := by
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (one_le_pow₀ (by linarith))
        have hmid_scaled : skelDist M j₁ j₂ ≤ ENNReal.ofReal ((1 + ε') ^ r) *
            (ENNReal.ofReal δ + graphDist G w (p.getVert k₁) (p.getVert k₂) +
              ENNReal.ofReal δ) := by
          calc skelDist M j₁ j₂
              ≤ 1 * (ENNReal.ofReal δ + graphDist G w (p.getVert k₁) (p.getVert k₂) +
                  ENNReal.ofReal δ) := by rw [one_mul]; exact hmid_skel
            _ ≤ _ := by gcongr
        have hsum3 : graphDist G w a₁ a₁' +
            (ENNReal.ofReal δ + graphDist G w (p.getVert k₁) (p.getVert k₂) + ENNReal.ofReal δ) +
            graphDist G w a₂' a₂ ≤ ENNReal.ofReal (1 + ε') * ENNReal.ofReal D := by
          calc graphDist G w a₁ a₁' +
                (ENNReal.ofReal δ + graphDist G w (p.getVert k₁) (p.getVert k₂) +
                  ENNReal.ofReal δ) +
                graphDist G w a₂' a₂
              ≤ (graphDist G w a₁ (p.getVert k₁) + ENNReal.ofReal δ) +
                (ENNReal.ofReal δ + graphDist G w (p.getVert k₁) (p.getVert k₂) +
                  ENNReal.ofReal δ) +
                (ENNReal.ofReal δ + graphDist G w (p.getVert k₂) a₂) :=
                add_le_add (add_le_add
                  ((graphDist_triangle hw0 _ _ _).trans (add_le_add le_rfl hda₁')) le_rfl)
                  ((graphDist_triangle hw0 _ _ _).trans
                    (add_le_add (graphDist_comm G w a₂' (p.getVert k₂) ▸ hda₂') le_rfl))
            _ = (graphDist G w a₁ (p.getVert k₁) + graphDist G w (p.getVert k₁) (p.getVert k₂) +
                  graphDist G w (p.getVert k₂) a₂) +
                (ENNReal.ofReal δ + ENNReal.ofReal δ + ENNReal.ofReal δ + ENNReal.ofReal δ) := by
                ring
            _ = ENNReal.ofReal D + ENNReal.ofReal (4 * δ) := by
                rw [htot_eq, ← ENNReal.ofReal_add hδ_pos.le hδ_pos.le,
                  ← ENNReal.ofReal_add (by positivity) hδ_pos.le,
                  ← ENNReal.ofReal_add (by positivity) hδ_pos.le]
                congr 2; ring
            _ = ENNReal.ofReal (1 + ε') * ENNReal.ofReal D := by
                rw [← ENNReal.ofReal_add hD_pos.le (by positivity),
                  ← ENNReal.ofReal_mul (by linarith)]
                congr 1; dsimp only [δ]; ring
        calc skelDist M i₁ i₂
            ≤ skelDist M i₁ j₁ + skelDist M j₁ i₂ := skelDist_triangle M i₁ j₁ i₂
          _ ≤ skelDist M i₁ j₁ + (skelDist M j₁ j₂ + skelDist M j₂ i₂) :=
              add_le_add le_rfl (skelDist_triangle M j₁ j₂ i₂)
          _ = (skelDist M i₁ j₁ + skelDist M j₁ j₂) + skelDist M j₂ i₂ := (add_assoc _ _ _).symm
          _ ≤ ENNReal.ofReal ((1 + ε') ^ r) *
                (graphDist G w a₁ a₁' +
                  (ENNReal.ofReal δ + graphDist G w (p.getVert k₁) (p.getVert k₂) +
                    ENNReal.ofReal δ) +
                  graphDist G w a₂' a₂) := by
              rw [mul_add, mul_add]
              exact add_le_add (add_le_add hih1 hmid_scaled) hih2
          _ ≤ ENNReal.ofReal ((1 + ε') ^ r) * (ENNReal.ofReal (1 + ε') * ENNReal.ofReal D) := by
              gcongr
          _ = ENNReal.ofReal ((1 + ε') ^ (r + 1)) * graphDist G w a₁ a₂ := by
              rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← pow_succ, hpeq]

private theorem one_add_pow_le_one_add_two_mul {x : ℝ} {N : ℕ}
    (hx : 0 ≤ x) (hNx : (N : ℝ) * x ≤ 1 / 2) :
    (1 + x) ^ N ≤ 1 + 2 * (N : ℝ) * x := by
  have h1 : (1 + x) ^ N ≤ Real.exp ((N : ℝ) * x) := by
    calc (1 + x) ^ N ≤ (Real.exp x) ^ N :=
          pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp x]) N
      _ = Real.exp ((N : ℝ) * x) := (Real.exp_nat_mul x N).symm
  have h2 : Real.exp ((N : ℝ) * x) ≤ 1 + 2 * (N : ℝ) * x := by
    set t := (N : ℝ) * x
    have ht0 : 0 ≤ t := by positivity
    have ht1 : 0 < 1 - t := by linarith
    have hexp_neg : 1 - t ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
    have hinv : Real.exp t ≤ (1 - t)⁻¹ := by
      rw [← inv_inv (Real.exp t), ← Real.exp_neg]
      exact inv_anti₀ ht1 hexp_neg
    refine hinv.trans ?_
    rw [inv_le_iff_one_le_mul₀ ht1]
    nlinarith
  exact h1.trans h2

private theorem two_mul_card_Wmax_le_pow {n : ℕ} (hn1 : 1 ≤ n) {Wmax : ℝ} (hW : 1 ≤ Wmax) :
    2 * (n : ℝ) * Wmax ≤ (8 / 7 : ℝ) ^ (8 * Nat.ceil (Real.log (2 * (n : ℝ) * Wmax))) := by
  have hpos : 0 < 2 * (n : ℝ) * Wmax := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    nlinarith
  set k := Nat.ceil (Real.log (2 * (n : ℝ) * Wmax))
  have hlog : Real.log (2 * (n : ℝ) * Wmax) ≤ (k : ℝ) := Nat.le_ceil _
  have he8 : Real.exp 1 ≤ (8 / 7 : ℝ) ^ 8 := by
    have h1 := Real.exp_one_lt_d9
    norm_num at h1 ⊢
    linarith
  calc 2 * (n : ℝ) * Wmax = Real.exp (Real.log (2 * (n : ℝ) * Wmax)) :=
        (Real.exp_log hpos).symm
    _ ≤ Real.exp (k : ℝ) := Real.exp_le_exp.mpr hlog
    _ = (Real.exp 1) ^ k := by rw [← Real.exp_nat_mul, mul_one]
    _ ≤ ((8 / 7 : ℝ) ^ 8) ^ k := pow_le_pow_left₀ (Real.exp_pos 1).le he8 k
    _ = (8 / 7 : ℝ) ^ (8 * k) := by rw [← pow_mul]

/-- Number of `(8 / 7)` distance scales `R_max = 8 * ⌈log (2 * n * Wmax)⌉`. -/
noncomputable def msspScaleCount (n : ℕ) (Wmax : ℝ) : ℕ :=
  8 * Nat.ceil (Real.log (2 * (n : ℝ) * Wmax))

/-- Internal per-scale stretch parameter `ε' = min (1 / 2) (ε / (2 * (R_max + 1)))`. -/
noncomputable def msspEpsPrime (n : ℕ) (Wmax ε : ℝ) : ℝ :=
  min (1 / 2) (ε / (2 * ((msspScaleCount n Wmax + 1 : ℕ) : ℝ)))

/-- Hop bound `h = 3 * ⌈4 / ε'⌉ + 8 = O((log (n * Wmax)) / ε)` for Phase 2 Source Detection. -/
noncomputable def msspHopBound (n : ℕ) (Wmax ε : ℝ) : ℕ :=
  3 * Nat.ceil (4 / msspEpsPrime n Wmax ε) + 8

/-- **Full MSSP Estimator Stretch Bound**: for any vertex `u : V` and any source `s ∈ S ⊆ A'`,
`min (d_{G₁}^h(u, s)) (⨅ a ∈ A', d_{G₁}^h(u, a) + skelDist(a, s))` lies in
`[d_G(u, s), (1 + ε) * d_G(u, s)]`. -/
theorem mssp_estimate_stretch {V : Type u} [Fintype V] [DecidableEq V]
    {G G₁ : SimpleGraph V} {w w₁ : Sym2 V → ℝ} {Wmax : ℝ}
    (hu : IsUnitLowerBounded G w) (hW : 1 ≤ Wmax)
    (hWmax : ∀ ⦃a b : V⦄, G.Adj a b → w s(a, b) ≤ Wmax)
    (hG : G ≤ G₁) (hw₁0 : ∀ ⦃a b : V⦄, G₁.Adj a b → 0 ≤ w₁ s(a, b))
    (hw₁le : ∀ ⦃a b : V⦄, G.Adj a b → w₁ s(a, b) ≤ w s(a, b))
    (hG₁_ge : ∀ ℓ a b, graphDist G w a b ≤ hopDist G₁ w₁ ℓ a b)
    {m : ℕ}
    (htop2 : ∀ u v : V, v ∈ topM (graphDist G w u) m →
      hopDist G₁ w₁ 2 u v = graphDist G w u v)
    (A' : Finset V)
    (hhit : ∀ v : V, m ≤ (Finset.univ.filter fun y : V ↦ graphDist G w v y < ⊤).card →
      (A' ∩ topM (graphDist G w v) m).Nonempty)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {α : Type*} [Finite α] (f : α → V) (hfA : ∀ i, f i ∈ A') (hsurj : ∀ a ∈ A', ∃ i : α, f i = a)
    {M : α → α → ℝ≥0∞}
    (hM_eq : ∀ i j, M i j = hopDist G₁ w₁ (msspHopBound (Fintype.card V) Wmax ε) (f i) (f j))
    (u : V) (isrc : α) :
    let h := msspHopBound (Fintype.card V) Wmax ε
    let est := min (hopDist G₁ w₁ h u (f isrc))
      (⨅ i : α, hopDist G₁ w₁ h u (f i) + skelDist M i isrc)
    graphDist G w u (f isrc) ≤ est ∧
      est ≤ ENNReal.ofReal (1 + ε) * graphDist G w u (f isrc) := by
  classical
  intro h est
  let n := Fintype.card V
  have hn1 : 1 ≤ n := Fintype.card_pos_iff.mpr ⟨u⟩
  have hw0 : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w s(a, b) := fun a b h ↦ by linarith [hu h]
  let Rmax := msspScaleCount n Wmax
  let ε' := msspEpsPrime n Wmax ε
  have hε'0 : 0 < ε' := by
    unfold ε' msspEpsPrime
    refine lt_min (by norm_num) (div_pos hε0 ?_)
    have : (0 : ℝ) < ((Rmax + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
    linarith
  have hε'half : ε' ≤ 1 / 2 := min_le_left _ _
  have hε'bound : ((Rmax + 1 : ℕ) : ℝ) * ε' ≤ ε / 2 := by
    have hle : ε' ≤ ε / (2 * ((Rmax + 1 : ℕ) : ℝ)) := min_le_right _ _
    have hpos : (0 : ℝ) < ((Rmax + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
    have := (le_div_iff₀ (by positivity : 0 < 2 * ((Rmax + 1 : ℕ) : ℝ))).mp hle
    linarith
  have hpow_le : (1 + ε') ^ (Rmax + 1) ≤ 1 + ε := by
    have h1 := one_add_pow_le_one_add_two_mul hε'0.le (by linarith : ((Rmax + 1 : ℕ) : ℝ) * ε' ≤
      1 / 2)
    linarith
  refine ⟨?_, ?_⟩
  · refine le_min (hG₁_ge h u (f isrc)) (le_iInf fun i ↦ ?_)
    have hM_ge : ∀ x y, graphDist G w (f x) (f y) ≤ M x y := fun x y ↦
      hM_eq x y ▸ hG₁_ge h (f x) (f y)
    exact (graphDist_triangle hw0 u (f i) (f isrc)).trans
      (add_le_add (hG₁_ge h u (f i)) (graphDist_le_skelDist hw0 f hM_ge i isrc))
  · by_cases hreach : G.Reachable u (f isrc)
    · by_cases hus : u = f isrc
      · dsimp only [est]
        rw [hus, graphDist_self]
        exact (min_le_left _ _).trans (by rw [hopDist_self]; exact zero_le)
      · obtain ⟨p, hp, hpeq⟩ := exists_isPath_eq_graphDist hw0 hreach
        let D : ℝ := SimpleGraph.walkLength w p
        have hD_pos : 0 < D := by
          have hp_pos : 1 ≤ p.length := by
            by_contra h0
            exact hus (SimpleGraph.Walk.eq_of_length_eq_zero (p := p) (by omega))
          have h1 : (1 : ℝ) ≤ (p.length : ℝ) := by exact_mod_cast hp_pos
          linarith [walk_length_le_walkLength_of_unit hu p]
        have hD_le_nW : D ≤ (n : ℝ) * Wmax := by
          have hlen_le : ∀ {x y : V} (q : G.Walk x y),
              SimpleGraph.walkLength w q ≤ (q.length : ℝ) * Wmax := by
            intro x y q
            induction q with
            | nil => simp
            | cons hadj q' ih =>
              simp only [SimpleGraph.walkLength_cons, SimpleGraph.Walk.length_cons, Nat.cast_add,
                Nat.cast_one]
              linarith [hWmax hadj]
          have hplen : (p.length : ℝ) ≤ (n : ℝ) := by exact_mod_cast hp.length_lt.le
          exact (hlen_le p).trans (mul_le_mul_of_nonneg_right hplen (by linarith))
        let δ : ℝ := (ε' / 4) * D
        have hδ_pos : 0 < δ := by positivity
        let Sclose : Finset ℕ := (Finset.range (p.length + 1)).filter fun k ↦
          ∃ a ∈ A', graphDist G w (p.getVert k) a ≤ ENNReal.ofReal δ
        have hL_mem : p.length ∈ Sclose := by
          rw [Finset.mem_filter, Finset.mem_range]
          exact ⟨Nat.lt_succ_self _, f isrc, hfA isrc, by simp⟩
        let jStar : ℕ := Sclose.min' ⟨p.length, hL_mem⟩
        have hjStar_mem : jStar ∈ Sclose := Finset.min'_mem Sclose ⟨p.length, hL_mem⟩
        have hjStar_le : jStar ≤ p.length :=
          Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hjStar_mem).1)
        have hjStar_ex : ∃ a ∈ A', graphDist G w (p.getVert jStar) a ≤ ENNReal.ofReal δ :=
          (Finset.mem_filter.mp hjStar_mem).2
        obtain ⟨aStar, haStar, hdaStar, h2aStar⟩ :=
          exists_closest_two_hop htop2 A' hhit (p.getVert jStar) ENNReal.ofReal_lt_top hjStar_ex
        obtain ⟨ia, hia⟩ := hsurj aStar haStar
        obtain ⟨p₁, p₂, hp1_len, _, hp12, hg1, _⟩ := walk_split_at_idx p jStar hjStar_le
        have hsum_p : graphDist G w u (p.getVert jStar) + graphDist G w (p.getVert jStar) (f isrc) =
            ENNReal.ofReal D := by
          have h1 := graphDist_le_of_walk (w := w) p₁
          have h2 := graphDist_le_of_walk (w := w) p₂
          have hs : ENNReal.ofReal (SimpleGraph.walkLength w p₁) +
              ENNReal.ofReal (SimpleGraph.walkLength w p₂) = ENNReal.ofReal D := by
            rw [← ENNReal.ofReal_add (SimpleGraph.walkLength_nonneg w hw0 p₁)
              (SimpleGraph.walkLength_nonneg w hw0 p₂), ← SimpleGraph.walkLength_append, ← hp12]
          exact le_antisymm (hs ▸ add_le_add h1 h2)
            (hpeq ▸ graphDist_triangle hw0 u (p.getVert jStar) (f isrc))
        have hp1_eq : ENNReal.ofReal (SimpleGraph.walkLength w p₁) =
            graphDist G w u (p.getVert jStar) := by
          have h1 := graphDist_le_of_walk (w := w) p₁
          have h2 := graphDist_le_of_walk (w := w) p₂
          have hs : ENNReal.ofReal (SimpleGraph.walkLength w p₁) +
              ENNReal.ofReal (SimpleGraph.walkLength w p₂) = ENNReal.ofReal D := by
            rw [← ENNReal.ofReal_add (SimpleGraph.walkLength_nonneg w hw0 p₁)
              (SimpleGraph.walkLength_nonneg w hw0 p₂), ← SimpleGraph.walkLength_append, ← hp12]
          by_contra hne
          have hlt := lt_of_le_of_ne h1 (Ne.symm hne)
          have hfin2 : graphDist G w (p.getVert jStar) (f isrc) ≠ ⊤ :=
            (lt_of_le_of_lt h2 ENNReal.ofReal_lt_top).ne
          have hstrict := lt_of_lt_of_le (ENNReal.add_lt_add_right hfin2 hlt) (add_le_add le_rfl h2)
          rw [hsum_p, hs] at hstrict
          exact lt_irrefl _ hstrict
        have hu_to_aStar : hopDist G₁ w₁ h u aStar ≤
            graphDist G w u (p.getVert jStar) + ENNReal.ofReal δ := by
          have hfar₁ : ∀ x ∈ p₁.support.dropLast, ∀ a ∈ A',
            ENNReal.ofReal δ < graphDist G w x a := by
            intro x hx a ha
            obtain ⟨t, ht, hget⟩ := mem_support_dropLast_iff_getVert p₁ x hx
            have htx : p.getVert t = x := (hg1 t (hp1_len ▸ ht.le)).symm.trans hget
            rw [← htx]
            by_contra hle
            have hmem : t ∈ Sclose := Finset.mem_filter.mpr
              ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (by omega)), a, ha, le_of_not_gt hle⟩
            have ht' : t < jStar := hp1_len ▸ ht
            exact not_le_of_gt ht' (Finset.min'_le Sclose t hmem)
          have hp1_lt : SimpleGraph.walkLength w p₁ < ((Nat.ceil (4 / ε') + 1 : ℕ) : ℝ) * δ := by
            have hp1_le_D : SimpleGraph.walkLength w p₁ ≤ D := by
              have hlen_app : D = SimpleGraph.walkLength w p₁ + SimpleGraph.walkLength w p₂ := by
                dsimp only [D]
                rw [← SimpleGraph.walkLength_append]
                exact congrArg (SimpleGraph.walkLength w) hp12
              linarith [SimpleGraph.walkLength_nonneg w hw0 p₂]
            have hceil : 4 / ε' ≤ (Nat.ceil (4 / ε') : ℝ) := Nat.le_ceil _
            have hD_le_c : D ≤ (Nat.ceil (4 / ε') : ℝ) * δ := by
              have hmul : (4 / ε') * δ ≤ (Nat.ceil (4 / ε') : ℝ) * δ :=
                mul_le_mul_of_nonneg_right hceil hδ_pos.le
              have heqD : (4 / ε') * δ = D := by dsimp only [δ]; field_simp
              linarith
            push_cast; linarith
          have htwo := two_hop_of_lt_dist_hit htop2 A' hhit
          have hjump := greedy_three_hop_jump hw0 hG hw₁0 hw₁le A' htwo hδ_pos
            (Nat.ceil (4 / ε')) p₁ hfar₁ hp1_lt
          calc hopDist G₁ w₁ h u aStar
              ≤ hopDist G₁ w₁ ((3 * Nat.ceil (4 / ε') + 2) + 2) u aStar :=
                hopDist_anti_hops (by dsimp only [h, msspHopBound, ε', n]; omega) _ _
            _ ≤ hopDist G₁ w₁ (3 * Nat.ceil (4 / ε') + 2) u (p.getVert jStar) +
                hopDist G₁ w₁ 2 (p.getVert jStar) aStar :=
                hopDist_triangle_add hw₁0 _ 2 _ _ _
            _ ≤ ENNReal.ofReal (SimpleGraph.walkLength w p₁) + ENNReal.ofReal δ :=
                add_le_add hjump (h2aStar.le.trans hdaStar)
            _ = graphDist G w u (p.getVert jStar) + ENNReal.ofReal δ := by rw [hp1_eq]
        have hda_src_le : graphDist G w aStar (f isrc) ≤ ENNReal.ofReal ((8 / 7 : ℝ) ^ Rmax) := by
          calc graphDist G w aStar (f isrc)
              ≤ graphDist G w aStar (p.getVert jStar) + graphDist G w (p.getVert jStar) (f isrc) :=
                graphDist_triangle hw0 _ _ _
            _ ≤ ENNReal.ofReal δ + ENNReal.ofReal D :=
                add_le_add (graphDist_comm G w aStar (p.getVert jStar) ▸ hdaStar)
                  (hsum_p ▸ le_add_self)
            _ = ENNReal.ofReal (δ + D) := (ENNReal.ofReal_add hδ_pos.le hD_pos.le).symm
            _ ≤ ENNReal.ofReal (2 * (n : ℝ) * Wmax) :=
                ENNReal.ofReal_le_ofReal (by dsimp only [δ]; nlinarith)
            _ ≤ ENNReal.ofReal ((8 / 7 : ℝ) ^ Rmax) :=
                ENNReal.ofReal_le_ofReal (two_mul_card_Wmax_le_pow hn1 hW)
        have hskel := skeleton_apsp_stretch hu hG hw₁0 hw₁le htop2 A' hhit hε'0 hε'half f hsurj
          hM_eq Rmax ia isrc (hia.symm ▸ haStar) (hfA isrc) (hia.symm ▸ hda_src_le)
        rw [hia] at hskel
        have hpow_ge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal ((1 + ε') ^ Rmax) := by
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (one_le_pow₀ (by linarith))
        have hu_scaled : graphDist G w u (p.getVert jStar) + ENNReal.ofReal δ ≤
            ENNReal.ofReal ((1 + ε') ^ Rmax) *
              (graphDist G w u (p.getVert jStar) + ENNReal.ofReal δ) := by
          calc graphDist G w u (p.getVert jStar) + ENNReal.ofReal δ
              = 1 * (graphDist G w u (p.getVert jStar) + ENNReal.ofReal δ) := (one_mul _).symm
            _ ≤ _ := by gcongr
        have htri_aStar : graphDist G w aStar (f isrc) ≤
            ENNReal.ofReal δ + graphDist G w (p.getVert jStar) (f isrc) :=
          (graphDist_triangle hw0 _ _ _).trans
            (add_le_add (graphDist_comm G w aStar (p.getVert jStar) ▸ hdaStar) le_rfl)
        have hinner_sum : (graphDist G w u (p.getVert jStar) +
              graphDist G w (p.getVert jStar) (f isrc)) +
              (ENNReal.ofReal δ + ENNReal.ofReal δ) ≤
            ENNReal.ofReal (1 + ε') * ENNReal.ofReal D := by
          rw [hsum_p, ← ENNReal.ofReal_add hδ_pos.le hδ_pos.le,
            ← ENNReal.ofReal_add hD_pos.le (by positivity), ← ENNReal.ofReal_mul (by linarith)]
          exact ENNReal.ofReal_le_ofReal (by dsimp only [δ]; nlinarith)
        calc est ≤ hopDist G₁ w₁ h u (f ia) + skelDist M ia isrc :=
              (min_le_right _ _).trans (iInf_le _ ia)
          _ = hopDist G₁ w₁ h u aStar + skelDist M ia isrc := by rw [hia]
          _ ≤ (graphDist G w u (p.getVert jStar) + ENNReal.ofReal δ) +
              ENNReal.ofReal ((1 + ε') ^ Rmax) * graphDist G w aStar (f isrc) :=
              add_le_add hu_to_aStar hskel
          _ ≤ ENNReal.ofReal ((1 + ε') ^ Rmax) *
                (graphDist G w u (p.getVert jStar) + ENNReal.ofReal δ) +
              ENNReal.ofReal ((1 + ε') ^ Rmax) *
                (ENNReal.ofReal δ + graphDist G w (p.getVert jStar) (f isrc)) := by
              refine add_le_add hu_scaled ?_
              gcongr
          _ = ENNReal.ofReal ((1 + ε') ^ Rmax) *
                ((graphDist G w u (p.getVert jStar) + graphDist G w (p.getVert jStar) (f isrc)) +
                 (ENNReal.ofReal δ + ENNReal.ofReal δ)) := by ring
          _ ≤ ENNReal.ofReal ((1 + ε') ^ Rmax) * (ENNReal.ofReal (1 + ε') * ENNReal.ofReal D) := by
              gcongr
          _ = ENNReal.ofReal ((1 + ε') ^ (Rmax + 1)) * graphDist G w u (f isrc) := by
              rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← pow_succ, hpeq]
          _ ≤ ENNReal.ofReal (1 + ε) * graphDist G w u (f isrc) := by
              gcongr
    · rw [graphDist_eq_top_of_not_reachable hreach,
        ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by linarith)).ne']
      exact le_top

end Papers.arxiv_1911_07154
