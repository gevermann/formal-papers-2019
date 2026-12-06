module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pavlina Jordanova, "Tails and
   probabilities for p-outside values", arXiv:1902.03810, https://arxiv.org/abs/1902.03810.
   Original paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.ConvexOrder.Increasing
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Probability.Distributions.Pareto
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_1902_03810.Defs
public import Papers.arxiv_1902_03810.OrderStatisticLaws

import Papers.arxiv_1902_03810.AsymptoticFences
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Beta.Reflection
import TauCeti.Probability.Distributions.Beta.Uniform
import TauCeti.Probability.Distributions.Dirichlet.Aggregation
import TauCeti.Probability.Distributions.Dirichlet.Basic
import TauCeti.Probability.Distributions.Dirichlet.Spacing
import TauCeti.Probability.Distributions.Dirichlet.StickBreaking.Basic
import TauCeti.Probability.Distributions.OrderStatistic.Basic
import TauCeti.Probability.Distributions.OrderStatistic.Joint
import TauCeti.Probability.Distributions.Pareto.Basic
import TauCeti.Probability.Distributions.Pareto.Quantile
import TauCeti.Probability.Distributions.Uniform.Basic

/-!
# Outside-Value Count Distributions, Order-Statistic Moments, and Pareto Fence Unbiasedness

Deterministic bounds and Beta double-integral PMFs for out-of-sample and within-sample $p$-outside
counts at $p = i / (i + j)$ ($n = i + j - 1$, $1 \le i < j$), order-statistic $r$-th moment
formulas, and asymptotic unbiasedness of central empirical fences for Pareto laws, under standard
Lean axioms.

## Main declarations

* `rightOutsideCount_div_add_le`, `leftOutsideCount_div_add_le`: deterministic upper bounds `i - 1`.
* `measureReal_outOfSample_rightOutside_eq_double_integral`,
  `measureReal_outOfSample_leftOutside_eq_double_integral`: out-of-sample $\mathrm{Binomial}(n)$
  Beta double-integral PMFs.
* `measureReal_rightOutsideCount_eq_double_integral`,
  `measureReal_leftOutsideCount_eq_double_integral`: within-sample $\mathrm{Binomial}(i - 1)$
  Beta double-integral PMFs.
* `integrable_rpow_orderStatistic_iff`, `integral_rpow_orderStatistic_eq_betaPDFReal`,
  `integral_rpow_orderStatistic_eq_cdf`: integrability and moment formulas for
  $\mathbb{E}[X_{(m, n)}^r]$.
* `tendsto_integral_empiricalLeftFence_paretoMeasure`,
  `tendsto_integral_empiricalRightFence_paretoMeasure`: Pareto fence asymptotic unbiasedness.

## Source correspondence

Section 4 (lines 928–960) of Pavlina Jordanova, *Tails and probabilities for $p$-outside values*
(`arXiv:1902.03810`): Lemma 1 part `vii)` and Remark 3.
-/

public section
noncomputable section
namespace Papers.arxiv_1902_03810

open Filter MeasureTheory ProbabilityTheory Real Set Topology TauCeti TauCeti.Probability
open scoped ENNReal

/-! ### 1. Deterministic Bounds on Within-Sample Outside-Value Counts -/
section DeterministicBounds
private lemma card_range_fin {n : ℕ} (P : ℝ → Prop) [DecidablePred P] (x : ℕ → ℝ) :
    ((Finset.range n).filter fun m ↦ P (x m)).card =
      (Finset.univ.filter fun m : Fin n ↦ P (x m)).card :=
  Finset.card_bij (fun m hm ↦ ⟨m, Finset.mem_range.mp (Finset.mem_filter.mp hm).1⟩)
    (fun _ hm ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hm).2⟩)
    (fun _ _ _ _ h ↦ congrArg Fin.val h) fun k hk ↦
      ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr k.isLt, (Finset.mem_filter.mp hk).2⟩, rfl⟩
private lemma mono_os {n : ℕ} (y : Fin n → ℝ) : Monotone fun k : Fin n ↦ orderStatistic k y :=
  fun _ _ hab ↦ by simpa only [sortTuple_apply] using monotone_sortTuple n y hab

/-- Deterministic upper bound on sample right $p$-outside counts at $p = i / (i + j)$ and
$n = i + j - 1$ (`1 ≤ i < j`): at most `i - 1` observations exceed the empirical right fence. -/
theorem rightOutsideCount_div_add_le (x : ℕ → ℝ) {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) :
    rightOutsideCount x ((i : ℝ) / ((i : ℝ) + (j : ℝ))) (i + j - 1) ≤ i - 1 := by
  let n := i + j - 1; let y : Fin n → ℝ := fun m ↦ x m; let p₀ := (i : ℝ) / ((i : ℝ) + (j : ℝ))
  have hmono : orderStatistic ⟨i - 1, by omega⟩ y ≤ orderStatistic ⟨j - 1, by omega⟩ y :=
    mono_os y (Fin.mk_le_mk.mpr (by omega))
  have hR : orderStatistic ⟨j - 1, by omega⟩ y ≤ empiricalRightFence x n p₀ := by
    rw [empiricalRightFence_div_add_eq x hi hij, seqOrderStatistic_of_mem x
      ⟨Nat.zero_lt_of_lt hij, by omega⟩, seqOrderStatistic_of_mem x ⟨hi, by omega⟩]
    have : (0 : ℝ) ≤ (j : ℝ) / (i : ℝ) := by positivity
    nlinarith
  have hj_le : j ≤ (Finset.univ.filter fun m : Fin n ↦ y m ≤ empiricalRightFence x n p₀).card := by
    have hcard : j - 1 < (Finset.univ.filter fun m : Fin n ↦
        y m ≤ orderStatistic ⟨j - 1, by omega⟩ y).card :=
      (orderStatistic_le_iff ⟨j - 1, by omega⟩ y _).mp le_rfl
    have hlt := lt_of_lt_of_le hcard (Finset.card_le_card fun m hm ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ m, (Finset.mem_filter.mp hm).2.trans hR⟩); omega
  rw [rightOutsideCount_def, card_range_fin (empiricalRightFence x n p₀ < ·) x]
  have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    (p := fun m : Fin n ↦ empiricalRightFence x n p₀ < y m)
  simp only [not_lt, Finset.card_univ, Fintype.card_fin] at hpart
  rw [Finset.filter_congr (q := fun m : Fin n ↦ empiricalRightFence x n p₀ < y m)
    fun _ _ ↦ Iff.rfl]; omega

/-- Deterministic upper bound on sample left $p$-outside counts at $p = i / (i + j)$ and
$n = i + j - 1$ (`1 ≤ i < j`): at most `i - 1` observations fall below the empirical left fence. -/
theorem leftOutsideCount_div_add_le (x : ℕ → ℝ) {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) :
    leftOutsideCount x ((i : ℝ) / ((i : ℝ) + (j : ℝ))) (i + j - 1) ≤ i - 1 := by
  let n := i + j - 1; let y : Fin n → ℝ := fun m ↦ x m; let p₀ := (i : ℝ) / ((i : ℝ) + (j : ℝ))
  have hmono : orderStatistic ⟨i - 1, by omega⟩ y ≤ orderStatistic ⟨j - 1, by omega⟩ y :=
    mono_os y (Fin.mk_le_mk.mpr (by omega))
  have hL : empiricalLeftFence x n p₀ ≤ orderStatistic ⟨i - 1, by omega⟩ y := by
    rw [empiricalLeftFence_div_add_eq x hi hij, seqOrderStatistic_of_mem x ⟨hi, by omega⟩,
      seqOrderStatistic_of_mem x ⟨Nat.zero_lt_of_lt hij, by omega⟩]
    have : (0 : ℝ) ≤ (j : ℝ) / (i : ℝ) := by positivity
    nlinarith
  rw [leftOutsideCount_def, card_range_fin (· < empiricalLeftFence x n p₀) x]
  refine le_of_not_gt fun hgt ↦ ((orderStatistic_lt_iff ⟨i - 1, by omega⟩ y _).mpr
    (lt_of_lt_of_le hgt (Finset.card_le_card
      (t := Finset.univ.filter fun m : Fin n ↦ y m < orderStatistic ⟨i - 1, by omega⟩ y)
      fun m hm ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ m, (Finset.mem_filter.mp hm).2.trans_le hL⟩))).false
end DeterministicBounds

/-! ### 2. Out-of-Sample Binomial Double-Integral PMFs -/
section OutOfSamplePMFs

/-- Classical decidability for `IsRightOutsideValue`. -/
local instance instDecidableIsRightOutsideValue (x : ℕ → ℝ) (n : ℕ) (p y : ℝ) :
    Decidable (IsRightOutsideValue x n p y) := Classical.propDecidable _

/-- Classical decidability for `IsLeftOutsideValue`. -/
local instance instDecidableIsLeftOutsideValue (x : ℕ → ℝ) (n : ℕ) (p y : ℝ) :
    Decidable (IsLeftOutsideValue x n p y) := Classical.propDecidable _

private def padFin {n : ℕ} (v : Fin n → ℝ) (s : ℕ) : ℝ := if hs : s < n then v ⟨s, hs⟩ else 0
private lemma meas_padFin (n : ℕ) : Measurable (@padFin n) := Measurable.of_eval fun s ↦ by
  by_cases hs : s < n <;> simp [padFin, hs, measurable_pi_apply, measurable_const]
private lemma map_fin_pi {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {μ : Measure ℝ}
    [IsProbabilityMeasure P] {Z : ℕ → Ω → ℝ}
    (hind : iIndepFun Z P) (hlaw : ∀ m, HasLaw (Z m) μ P) (n : ℕ) :
    P.map (fun ω (s : Fin n) ↦ Z s ω) = Measure.pi fun _ : Fin n ↦ μ :=
  ((iIndepFun_iff_map_fun_eq_pi_map (f := fun (s : Fin n) ω ↦ Z s ω)
    fun s ↦ (hlaw s).aemeasurable).mp (hind.precomp Fin.val_injective)).trans
    (by congr 1; funext s; exact (hlaw s).map_eq)
private lemma pi_card_pmf {ν : Measure ℝ} [IsProbabilityMeasure ν] {S : Set ℝ}
    [DecidablePred (· ∈ S)] (hS : MeasurableSet S) {m k : ℕ} :
    (Measure.pi fun _ : Fin m ↦ ν).real
      {w : Fin m → ℝ | (Finset.univ.filter fun r : Fin m ↦ w r ∈ S).card = k} =
      (m.choose k : ℝ) * (ν.real S) ^ k * (1 - ν.real S) ^ (m - k) := by
  let cyl (A : Finset (Fin m)) : Set (Fin m → ℝ) := univ.pi fun r ↦ if r ∈ A then S else Sᶜ
  have hpart : {w : Fin m → ℝ | (Finset.univ.filter fun r : Fin m ↦ w r ∈ S).card = k} =
      ⋃ A ∈ (Finset.univ : Finset (Fin m)).powersetCard k, cyl A := by
    ext w; simp only [mem_ofPred_eq, mem_iUnion, Finset.mem_powersetCard, Finset.subset_univ,
      true_and, cyl, mem_univ_pi]
    refine ⟨fun hw ↦ ⟨Finset.univ.filter fun r ↦ w r ∈ S, hw, fun r ↦ by
      by_cases hr : w r ∈ S <;> simp [hr]⟩, fun ⟨A, hA, hw⟩ ↦ ?_⟩
    rw [show (Finset.univ.filter fun r : Fin m ↦ w r ∈ S) = A by
      ext r; specialize hw r; by_cases hr : r ∈ A <;> simp_all, hA]
  have hdisj : PairwiseDisjoint ↑((Finset.univ : Finset (Fin m)).powersetCard k) cyl :=
    fun A₁ _ A₂ _ hne ↦ disjoint_left.mpr fun w hw1 hw2 ↦ hne (Finset.ext fun r ↦ by
      have h1 := hw1 r (mem_univ r); have h2 := hw2 r (mem_univ r)
      by_cases hr1 : r ∈ A₁ <;> by_cases hr2 : r ∈ A₂ <;> simp_all)
  rw [hpart, measureReal_biUnion_finset hdisj fun _ _ ↦
    MeasurableSet.univ_pi fun _ ↦ by split_ifs; exacts [hS, hS.compl]]
  have hterm (A : Finset (Fin m)) (hA : A ∈ (Finset.univ : Finset (Fin m)).powersetCard k) :
      (Measure.pi fun _ : Fin m ↦ ν).real (cyl A) = (ν.real S) ^ k * (1 - ν.real S) ^ (m - k) := by
    rw [measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]; simp_rw [← measureReal_def]
    rw [← Finset.prod_sdiff (Finset.subset_univ A), Finset.prod_congr rfl (s₁ := Finset.univ \ A)
      (fun r hr ↦ by rw [ite_eq_right_iff.mpr fun h ↦ ((Finset.mem_sdiff.mp hr).2 h).elim,
        probReal_compl_eq_one_sub hS]), Finset.prod_congr rfl (s₁ := A) (fun r hr ↦ by
      rw [ite_eq_left_iff.mpr fun h ↦ (h hr).elim]), Finset.prod_const, Finset.prod_const,
      Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, Fintype.card_fin,
      (Finset.mem_powersetCard.mp hA).2, mul_comm]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
private lemma measSet_card_eq {α : Type*} [MeasurableSpace α] {m k : ℕ} {R_rel : α → ℝ → Prop}
    [∀ a x, Decidable (R_rel a x)] (hR : MeasurableSet {p : α × ℝ | R_rel p.1 p.2}) :
    MeasurableSet {q : α × (Fin m → ℝ) |
      (Finset.univ.filter fun r : Fin m ↦ R_rel q.1 (q.2 r)).card = k} := by
  change MeasurableSet ((fun q : α × (Fin m → ℝ) ↦
    (Finset.univ.filter fun r : Fin m ↦ R_rel q.1 (q.2 r)).card) ⁻¹' {k})
  rw [show (fun q : α × (Fin m → ℝ) ↦
      (Finset.univ.filter fun r : Fin m ↦ R_rel q.1 (q.2 r)).card) =
      fun q ↦ ∑ r : Fin m, if R_rel q.1 (q.2 r) then 1 else 0 by ext q; rw [Finset.sum_boole]; simp]
  exact (Finset.measurable_sum Finset.univ fun r _ ↦ Measurable.ite (hR.preimage
    (measurable_fst.prodMk ((measurable_pi_apply r).comp measurable_snd))) measurable_const
    measurable_const) (measurableSet_singleton k)
private lemma seqOS_congr {x x' : ℕ → ℝ} {n m : ℕ} (h : ∀ s < n, x s = x' s) :
    seqOrderStatistic x n m = seqOrderStatistic x' n m := by
  by_cases hm : 1 ≤ m ∧ m ≤ n
  · rw [seqOrderStatistic_of_mem x hm, seqOrderStatistic_of_mem x' hm]
    congr 1; ext ⟨s, hs⟩; exact h s hs
  · rw [seqOrderStatistic_of_not_mem x hm, seqOrderStatistic_of_not_mem x' hm]
private abbrev betaProd (i j : ℕ) : Measure (ℝ × ℝ) :=
  (betaMeasure (j : ℝ) (i : ℝ)).prod (betaMeasure (i : ℝ) ((j - i : ℕ) : ℝ))
private lemma betaProd_binom_pmf {β : Type*} [MeasurableSpace β] {ν : Measure β}
    [IsProbabilityMeasure ν] {i j d k : ℕ} (hi : 1 ≤ i) (hij : i < j) {S : Set ((ℝ × ℝ) × β)}
    (hS : MeasurableSet S) {prob_xy : ℝ → ℝ → ℝ}
    (hprob_meas : Measurable fun p : ℝ × ℝ ↦ prob_xy p.1 p.2)
    (hbounds : ∀ x ∈ Ioo (0 : ℝ) 1, ∀ y ∈ Ioo (0 : ℝ) 1, 0 ≤ prob_xy x y ∧ prob_xy x y ≤ 1)
    (hslice : ∀ x ∈ Ioo (0 : ℝ) 1, ∀ y ∈ Ioo (0 : ℝ) 1, ν.real {b | ((x, y), b) ∈ S} =
      (d.choose k : ℝ) * (prob_xy x y) ^ k * (1 - prob_xy x y) ^ (d - k)) :
    ((betaProd i j).prod ν).real S = (d.choose k : ℝ) * ∫ x in Ioo (0 : ℝ) 1,
      ∫ y in Ioo (0 : ℝ) 1, (prob_xy x y) ^ k * (1 - prob_xy x y) ^ (d - k) *
        betaPDFReal (j : ℝ) (i : ℝ) x * betaPDFReal (i : ℝ) ((j - i : ℕ) : ℝ) y := by
  have hj0 : (0 : ℝ) < j := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hij)
  have hi0 : (0 : ℝ) < i := Nat.cast_pos.mpr hi
  have hji0 : (0 : ℝ) < ((j - i : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hij)
  let _ := isProbabilityMeasureBeta hj0 hi0; let _ := isProbabilityMeasureBeta hi0 hji0
  have hae_Ioo : ∀ᵐ p ∂betaProd i j, p.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2 ∈ Ioo (0 : ℝ) 1 := by
    have h1 : (betaMeasure (j : ℝ) (i : ℝ)) (Ioo (0 : ℝ) 1)ᶜ = 0 :=
      ae_iff.mp (ae_mem_Ioo_betaMeasure (j : ℝ) (i : ℝ))
    have h2 : (betaMeasure (i : ℝ) ((j - i : ℕ) : ℝ)) (Ioo (0 : ℝ) 1)ᶜ = 0 :=
      ae_iff.mp (ae_mem_Ioo_betaMeasure (i : ℝ) ((j - i : ℕ) : ℝ))
    refine ae_iff.mpr (measure_mono_null (fun p hp ↦ show p ∈ (Ioo (0 : ℝ) 1)ᶜ ×ˢ univ ∪
        univ ×ˢ (Ioo (0 : ℝ) 1)ᶜ by by_contra h; exact hp ⟨not_not.mp fun c1 ↦ h (Or.inl ⟨c1,
          trivial⟩), not_not.mp fun c2 ↦ h (Or.inr ⟨trivial, c2⟩)⟩) (measure_union_null
      (by rw [Measure.prod_prod, h1, zero_mul]) (by rw [Measure.prod_prod, h2, mul_zero])))
  have hprod_eq : ((betaProd i j).prod ν).real S = ∫ p, ν.real {b | (p, b) ∈ S} ∂betaProd i j := by
    rw [← integral_indicator_one hS,
      integral_prod (S.indicator (1 : (ℝ × ℝ) × β → ℝ)) ((integrable_const 1).indicator hS)]
    refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
    have hSp : MeasurableSet {b : β | (p, b) ∈ S} := hS.preimage measurable_prodMk_left
    have hind : (fun b : β ↦ S.indicator (1 : (ℝ × ℝ) × β → ℝ) (p, b)) =
        {b | (p, b) ∈ S}.indicator (1 : β → ℝ) := by ext b; by_cases hb : (p, b) ∈ S <;> simp [hb]
    dsimp only; rw [hind, integral_indicator_one hSp]
  have hae : (fun p : ℝ × ℝ ↦ ν.real {b | (p, b) ∈ S}) =ᵐ[betaProd i j] fun p ↦
      (d.choose k : ℝ) * ((prob_xy p.1 p.2) ^ k * (1 - prob_xy p.1 p.2) ^ (d - k)) := by
    filter_upwards [hae_Ioo] with p ⟨hx, hy⟩; rw [hslice p.1 hx p.2 hy, mul_assoc]
  let f (p : ℝ × ℝ) := (prob_xy p.1 p.2) ^ k * (1 - prob_xy p.1 p.2) ^ (d - k)
  have hint : Integrable f (betaProd i j) := by
    refine Integrable.of_bound (by fun_prop : Measurable f).aestronglyMeasurable 1 ?_
    filter_upwards [hae_Ioo] with p ⟨hx, hy⟩; obtain ⟨h0, h1⟩ := hbounds p.1 hx p.2 hy
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg h0 k) (pow_nonneg (by linarith) _))]
    exact (mul_le_mul (pow_le_one₀ h0 h1) (pow_le_one₀ (by linarith) (by linarith))
      (pow_nonneg (by linarith) _) zero_le_one).trans_eq (one_mul 1)
  rw [hprod_eq, integral_congr_ae hae, integral_const_mul, integral_prod f hint,
    integral_betaMeasure_eq hj0 hi0]
  have houter (x : ℝ) : betaPDFReal (j : ℝ) (i : ℝ) x • ∫ y, f (x, y) ∂betaMeasure (i : ℝ)
      ((j - i : ℕ) : ℝ) = (Ioo (0 : ℝ) 1).indicator (fun x ↦ ∫ y in Ioo (0 : ℝ) 1,
        f (x, y) * betaPDFReal (j : ℝ) (i : ℝ) x * betaPDFReal (i : ℝ) ((j - i : ℕ) : ℝ) y) x := by
    by_cases hx : x ∈ Ioo (0 : ℝ) 1
    · have hin : (fun y ↦ betaPDFReal (j : ℝ) (i : ℝ) x * (betaPDFReal (i : ℝ) ((j - i : ℕ) : ℝ) y
          • f (x, y))) = (Ioo (0 : ℝ) 1).indicator fun y ↦
            f (x, y) * betaPDFReal (j : ℝ) (i : ℝ) x * betaPDFReal (i : ℝ) ((j - i : ℕ) : ℝ) y := by
        ext y; by_cases hy : y ∈ Ioo (0 : ℝ) 1
        · simp [indicator_of_mem hy, smul_eq_mul]; ring
        · simp [indicator_of_notMem hy, show betaPDFReal (i : ℝ) ((j - i : ℕ) : ℝ) y = 0 from
            ite_eq_right_iff.mpr fun h ↦ (hy ⟨h.1, h.2⟩).elim]
      rw [indicator_of_mem hx, integral_betaMeasure_eq hi0 hji0, smul_eq_mul, ← integral_const_mul,
        hin, integral_indicator measurableSet_Ioo]
    · simp [indicator_of_notMem hx, show betaPDFReal (j : ℝ) (i : ℝ) x = 0 from
        ite_eq_right_iff.mpr fun h ↦ (hx ⟨h.1, h.2⟩).elim]
  simp_rw [houter, integral_indicator measurableSet_Ioo]; dsimp only [f]
private lemma outOfSample_pmf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {X Y : ℕ → Ω → ℝ} (hindY : iIndepFun Y P) {i j : ℕ} (k : ℕ)
    (hXY : IndepFun (fun ω (m : Fin (i + j - 1)) ↦ X m ω)
      (fun ω (m : Fin (i + j - 1)) ↦ Y m ω) P)
    (hlawX : ∀ m, HasLaw (X m) μ P) (hlawY : ∀ m, HasLaw (Y m) μ P) (hi : 1 ≤ i) (hij : i < j)
    {F_emp : (ℕ → ℝ) → ℝ} (hF_meas : Measurable F_emp)
    (hF_fin : ∀ x x' : ℕ → ℝ, (∀ m < i + j - 1, x m = x' m) → F_emp x = F_emp x')
    {g : ℝ → ℝ → ℝ} (hg : Measurable fun p : ℝ × ℝ ↦ g p.1 p.2)
    (hF_law : HasLaw (fun ω ↦ F_emp (fun m ↦ X m ω))
      (((betaMeasure (i : ℝ) ((j - i : ℕ) : ℝ)).prod (betaMeasure (j : ℝ) (i : ℝ))).map
        (fun z ↦ g z.2 z.1)) P)
    {R_rel : ℝ → ℝ → Prop} [∀ a b, Decidable (R_rel a b)]
    (hR_meas : MeasurableSet {p : ℝ × ℝ | R_rel p.1 p.2}) {q_prob : ℝ → ℝ}
    (hq_meas : Measurable q_prob) (hq_eq : ∀ r, μ.real {t | R_rel r t} = q_prob r) :
    P.real {ω | ((Finset.range (i + j - 1)).filter fun m ↦
        R_rel (F_emp (fun s ↦ X s ω)) (Y m ω)).card = k} =
      ((i + j - 1).choose k : ℝ) * ∫ x in Ioo (0 : ℝ) 1, ∫ y in Ioo (0 : ℝ) 1,
        (q_prob (g x y)) ^ k * (1 - q_prob (g x y)) ^ (i + j - 1 - k) *
          betaPDFReal (j : ℝ) (i : ℝ) x * betaPDFReal (i : ℝ) ((j - i : ℕ) : ℝ) y := by
  let _ : IsProbabilityMeasure P := (hlawX 0).isProbabilityMeasure_iff.mpr inferInstance
  let n := i + j - 1; let Xv : Ω → Fin n → ℝ := fun ω m ↦ X m ω
  let Yv : Ω → Fin n → ℝ := fun ω m ↦ Y m ω
  have hmYv : AEMeasurable Yv P := AEMeasurable.of_eval fun m ↦ (hlawY m).aemeasurable
  have hind_FY : IndepFun (fun ω ↦ F_emp (fun m ↦ X m ω)) Yv P := by
    rw [show (fun ω ↦ F_emp (fun m ↦ X m ω)) = (F_emp ∘ padFin) ∘ Xv from
      funext fun _ ↦ hF_fin _ _ fun m hm ↦ by simp [padFin, Xv, n, hm]]
    exact hXY.comp (hF_meas.comp (meas_padFin n)) measurable_id
  have hprod := (indepFun_iff_map_prod_eq_prod_map_map hF_law.aemeasurable hmYv).mp hind_FY
  rw [hF_law.map_eq, map_fin_pi hindY hlawY n] at hprod
  let E : Set (ℝ × (Fin n → ℝ)) :=
    {q | (Finset.univ.filter fun m : Fin n ↦ R_rel q.1 (q.2 m)).card = k}
  have hE_meas : MeasurableSet E := measSet_card_eq hR_meas
  have hev : {ω | ((Finset.range n).filter fun m ↦ R_rel (F_emp (fun s ↦ X s ω))
      (Y m ω)).card = k} = (fun ω ↦ (F_emp (fun s ↦ X s ω), Yv ω)) ⁻¹' E := by
    ext ω; simp only [mem_ofPred_eq, mem_preimage, E,
      card_range_fin (fun t ↦ R_rel (F_emp (fun s ↦ X s ω)) t) (fun m ↦ Y m ω), Yv]
  let _ := isProbabilityMeasureBeta (Nat.cast_pos.mpr (Nat.zero_lt_of_lt hij) : (0 : ℝ) < j)
    (Nat.cast_pos.mpr hi : (0 : ℝ) < i)
  let _ := isProbabilityMeasureBeta (Nat.cast_pos.mpr hi : (0 : ℝ) < i)
    (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hij) : (0 : ℝ) < ((j - i : ℕ) : ℝ))
  have hmap_g : (((betaMeasure (i : ℝ) ((j - i : ℕ) : ℝ)).prod
      (betaMeasure (j : ℝ) (i : ℝ))).map fun z ↦ g z.2 z.1) = (betaProd i j).map fun p ↦
      g p.1 p.2 := by
    rw [← Measure.prod_swap (μ := betaMeasure (j : ℝ) (i : ℝ)),
      show (fun z : ℝ × ℝ ↦ g z.2 z.1) = (fun p : ℝ × ℝ ↦ g p.1 p.2) ∘ Prod.swap from rfl,
      Measure.map_map (hg.comp measurable_swap) measurable_swap]; rfl
  let π_Y := Measure.pi fun _ : Fin n ↦ μ
  have hprod_map : ((betaProd i j).map fun p ↦ g p.1 p.2).prod π_Y =
      ((betaProd i j).prod π_Y).map (Prod.map (fun p ↦ g p.1 p.2) id) := by
    simpa [Measure.map_id] using Measure.map_prod_map (betaProd i j) π_Y hg measurable_id
  rw [hev, ← map_measureReal_apply_of_aemeasurable (hF_law.aemeasurable.prodMk hmYv) hE_meas,
    hprod, hmap_g, hprod_map, map_measureReal_apply (hg.prodMap measurable_id) hE_meas]
  refine betaProd_binom_pmf hi hij (hE_meas.preimage (hg.prodMap measurable_id)) (hq_meas.comp hg)
    (fun _ _ _ _ ↦ by rw [← hq_eq]; exact ⟨measureReal_nonneg,
      (measureReal_mono (subset_univ _)).trans_eq probReal_univ⟩) fun x _ y _ ↦ ?_
  have hS_meas : MeasurableSet {t : ℝ | R_rel (g x y) t} :=
    hR_meas.preimage (measurable_const.prodMk measurable_id)
  let _ : DecidablePred (· ∈ {t : ℝ | R_rel (g x y) t}) :=
    fun t ↦ inferInstanceAs (Decidable (R_rel (g x y) t))
  change π_Y.real {w : Fin n → ℝ |
    (Finset.univ.filter fun m : Fin n ↦ w m ∈ {t | R_rel (g x y) t}).card = k} = _
  rw [pi_card_pmf hS_meas, hq_eq]

/-- Exact $\mathrm{Binomial}(i + j - 1)$ Beta double-integral probability mass function for the
number of right $p$-outside values among `i + j - 1` independent fresh observations `Y` tested
against the empirical `i / (i + j)`-right fence of `X` (`1 ≤ i < j`). -/
theorem measureReal_outOfSample_rightOutside_eq_double_integral
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {X Y : ℕ → Ω → ℝ} (hindX : iIndepFun X P) (hindY : iIndepFun Y P) {i j k : ℕ}
    (hXY : IndepFun (fun ω (m : Fin (i + j - 1)) ↦ X m ω)
      (fun ω (m : Fin (i + j - 1)) ↦ Y m ω) P)
    (hlawX : ∀ m, HasLaw (X m) μ P) (hlawY : ∀ m, HasLaw (Y m) μ P)
    (hi : 1 ≤ i) (hij : i < j) :
    let rFence := fun x y : ℝ ↦
      (1 + (j : ℝ) / (i : ℝ)) * survivalQuantile μ (x * y) -
        ((j : ℝ) / (i : ℝ)) * survivalQuantile μ x
    P.real {ω | ((Finset.range (i + j - 1)).filter fun m ↦
        IsRightOutsideValue (fun s ↦ X s ω) (i + j - 1)
          ((i : ℝ) / ((i : ℝ) + (j : ℝ))) (Y m ω)).card = k} =
      ((i + j - 1).choose k : ℝ) *
        ∫ x in Ioo (0 : ℝ) 1, ∫ y in Ioo (0 : ℝ) 1,
          (1 - cdf μ (rFence x y)) ^ k * (cdf μ (rFence x y)) ^ (i + j - 1 - k) *
            betaPDFReal (j : ℝ) (i : ℝ) x * betaPDFReal (i : ℝ) ((j - i : ℕ) : ℝ) y := by
  intro rFence
  have hprob (r : ℝ) : μ.real {t : ℝ | r < t} = 1 - cdf μ r := by
    change μ.real (Ioi r) = 1 - cdf μ r
    rw [cdf_eq_real, ← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic]
  have h := outOfSample_pmf hindY k hXY hlawX hlawY hi hij
    (F_emp := fun x ↦ empiricalRightFence x (i + j - 1) ((i : ℝ) / ((i : ℝ) + (j : ℝ))))
    (measurable_empiricalRightFence _ _) (fun _ _ hxx' ↦ by simp only [empiricalRightFence_def,
      empiricalQuantile_def, seqOS_congr hxx']) (g := rFence) (by dsimp [rFence]; fun_prop)
    (by simpa only [rFence, mul_comm] using hasLaw_empiricalRightFence_div_add hindX hlawX hi hij)
    (R_rel := (· < ·)) (measurableSet_lt measurable_fst measurable_snd)
    (q_prob := fun r ↦ 1 - cdf μ r) (measurable_const.sub (monotone_cdf μ).measurable) hprob
  simp only [isRightOutsideValue_iff]; rw [h]; congr 1
  exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦
    setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by ring

/-- Exact $\mathrm{Binomial}(i + j - 1)$ Beta double-integral probability mass function for the
number of left $p$-outside values among `i + j - 1` independent fresh observations `Y` tested
against the empirical `i / (i + j)`-left fence of `X` when `cdf μ` is continuous (`1 ≤ i < j`). -/
theorem measureReal_outOfSample_leftOutside_eq_double_integral
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hcont : Continuous (cdf μ))
    {X Y : ℕ → Ω → ℝ} (hindX : iIndepFun X P) (hindY : iIndepFun Y P) {i j k : ℕ}
    (hXY : IndepFun (fun ω (m : Fin (i + j - 1)) ↦ X m ω)
      (fun ω (m : Fin (i + j - 1)) ↦ Y m ω) P)
    (hlawX : ∀ m, HasLaw (X m) μ P) (hlawY : ∀ m, HasLaw (Y m) μ P)
    (hi : 1 ≤ i) (hij : i < j) :
    let lFence := fun x y : ℝ ↦
      (1 + (j : ℝ) / (i : ℝ)) * survivalQuantile μ x -
        ((j : ℝ) / (i : ℝ)) * survivalQuantile μ (x * y)
    P.real {ω | ((Finset.range (i + j - 1)).filter fun m ↦
        IsLeftOutsideValue (fun s ↦ X s ω) (i + j - 1)
          ((i : ℝ) / ((i : ℝ) + (j : ℝ))) (Y m ω)).card = k} =
      ((i + j - 1).choose k : ℝ) *
        ∫ x in Ioo (0 : ℝ) 1, ∫ y in Ioo (0 : ℝ) 1,
          (cdf μ (lFence x y)) ^ k * (1 - cdf μ (lFence x y)) ^ (i + j - 1 - k) *
            betaPDFReal (j : ℝ) (i : ℝ) x * betaPDFReal (i : ℝ) ((j - i : ℕ) : ℝ) y := by
  intro lFence
  have hprob (l : ℝ) : μ.real {t : ℝ | t < l} = cdf μ l := by
    change μ.real (Iio l) = cdf μ l; rw [cdf_eq_real, measureReal_congr (Iio_ae_eq_Iic'
      ((Measure.continuousAt_cdf_iff μ l).mp hcont.continuousAt))]
  simpa only [isLeftOutsideValue_iff] using outOfSample_pmf hindY k hXY hlawX hlawY hi hij
    (F_emp := fun x ↦ empiricalLeftFence x (i + j - 1) ((i : ℝ) / ((i : ℝ) + (j : ℝ))))
    (measurable_empiricalLeftFence _ _) (fun _ _ hxx' ↦ by simp only [empiricalLeftFence_def,
      empiricalQuantile_def, seqOS_congr hxx']) (g := lFence) (by dsimp [lFence]; fun_prop)
    (by simpa only [lFence, mul_comm] using hasLaw_empiricalLeftFence_div_add hindX hlawX hi hij)
    (R_rel := fun l t ↦ t < l) (measurableSet_lt measurable_snd measurable_fst)
    (q_prob := cdf μ) (monotone_cdf μ).measurable hprob
end OutOfSamplePMFs

/-! ### 3. Within-Sample Binomial-(i - 1) Double-Integral PMFs -/

section WithinSamplePMFs

private abbrev unif01 : Measure ℝ := uniformMeasure (0 : ℝ) 1
private abbrev unifPi (n : ℕ) : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ unif01
private abbrev gPair (p : ℝ × ℝ) : ℝ × ℝ := (1 - p.1 * p.2, 1 - p.1)
private lemma ae_strictMono_unifPi (n : ℕ) : ∀ᵐ u ∂unifPi n,
    StrictMono (fun k : Fin n ↦ orderStatistic k u) ∧
      ∀ k : Fin n, orderStatistic k u ∈ Ioo (0 : ℝ) 1 := by
  let f (u : Fin n → ℝ) : EuclideanSpace ℝ (Fin (n + 1)) :=
    (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm (tupleSpacings 0 1 (fun k ↦ orderStatistic k u))
  have hf : Measurable f := (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm.continuous.measurable.comp
    ((measurable_tupleSpacings 0 1).comp (Measurable.of_eval fun k ↦ measurable_orderStatistic k))
  have hae_dir : ∀ᵐ x ∂dirichletMeasure (fun _ : Fin (n + 1) ↦ (1 : ℝ)), ∀ r, 0 < x r :=
    ae_pos_dirichletMeasure
  rw [← map_tupleSpacings_orderStatistics_pi_uniformMeasure n] at hae_dir
  have hae := (ae_map_iff hf.aemeasurable (show MeasurableSet
      {x : EuclideanSpace ℝ (Fin (n + 1)) | ∀ r, 0 < x r} by
    rw [show {x : EuclideanSpace ℝ (Fin (n + 1)) | ∀ r, 0 < x r} = ⋂ r, {x | 0 < x r} by ext; simp]
    exact MeasurableSet.iInter fun r ↦ measurableSet_lt measurable_const
      ((measurable_pi_apply r).comp
      (EuclideanSpace.equiv (Fin (n + 1)) ℝ).continuous.measurable))).mp hae_dir
  filter_upwards [hae] with u hu
  obtain ⟨hsm, h0, h1, _⟩ := (tupleSpacings_pos_iff (0 : ℝ) 1 _).mp hu
  exact ⟨hsm, fun k ↦ ⟨h0 k, h1 k⟩⟩
private lemma map_rev_unifPi (n : ℕ) :
    (unifPi n).map (fun u (k : Fin n) ↦ 1 - u k) = unifPi n := by
  rw [Measure.pi_map_pi fun _ ↦ (by fun_prop : Measurable fun t : ℝ ↦ 1 - t).aemeasurable]
  congr 1; funext _; rw [unif01, ← betaMeasure_one_one, betaMeasure_map_one_sub]
private lemma os_one_sub {n : ℕ} (u : Fin n → ℝ) (k : Fin n) :
    orderStatistic k (fun m ↦ 1 - u m) = 1 - orderStatistic k.rev u := by
  have hy : Monotone (fun r : Fin n ↦ 1 - orderStatistic r.rev u) := fun _ _ hab ↦
    sub_le_sub_left (mono_os u (Fin.rev_le_rev.mpr hab)) 1
  rw [← orderStatistic_comp_perm k (fun m ↦ 1 - u m) (Fin.revPerm.trans (Tuple.sort u)), show
      ((fun m ↦ 1 - u m) ∘ ⇑(Fin.revPerm.trans (Tuple.sort u))) =
        fun r ↦ 1 - orderStatistic r.rev u by ext r; simp [orderStatistic_def]]
  exact le_antisymm ((orderStatistic_le_iff _ _ _).mpr (lt_of_lt_of_le (by simp)
    (Finset.card_le_card fun _ hr ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      hy (Finset.mem_Iic.mp hr)⟩))) (not_lt.mp fun hlt ↦ absurd (lt_of_lt_of_le
    ((orderStatistic_lt_iff _ _ _).mp hlt) (Finset.card_le_card (t := Finset.Iio k) fun _ hr ↦
      Finset.mem_Iio.mpr (lt_of_not_ge fun hge ↦ (Finset.mem_filter.mp hr).2.not_ge (hy hge))))
    (by simp))
private def upperExtract (i j : ℕ) (_ : 1 ≤ i) (_ : i < j) (u : Fin (i + j - 1) → ℝ) :
    (ℝ × ℝ) × (Fin (i - 1) → ℝ) :=
  ((orderStatistic ⟨j - 1, by omega⟩ u, orderStatistic ⟨i - 1, by omega⟩ u), fun r : Fin (i - 1) ↦
    (orderStatistic ⟨j + r, by omega⟩ u - orderStatistic ⟨j - 1, by omega⟩ u) /
      (1 - orderStatistic ⟨j - 1, by omega⟩ u))
private def lowerExtract (i j : ℕ) (_ : 1 ≤ i) (_ : i < j) (u : Fin (i + j - 1) → ℝ) :
    (ℝ × ℝ) × (Fin (i - 1) → ℝ) :=
  ((orderStatistic ⟨j - 1, by omega⟩ u, orderStatistic ⟨i - 1, by omega⟩ u),
    fun r : Fin (i - 1) ↦ orderStatistic ⟨r, by omega⟩ u / orderStatistic ⟨i - 1, by omega⟩ u)
private lemma meas_upperExtract {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) :
    Measurable (upperExtract i j hi hij) :=
  ((measurable_orderStatistic _).prodMk (measurable_orderStatistic _)).prodMk (Measurable.of_eval
    fun _ ↦ ((measurable_orderStatistic _).sub (measurable_orderStatistic _)).div
      (measurable_const.sub (measurable_orderStatistic _)))
private lemma meas_lowerExtract {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) :
    Measurable (lowerExtract i j hi hij) :=
  ((measurable_orderStatistic _).prodMk (measurable_orderStatistic _)).prodMk (Measurable.of_eval
    fun _ ↦ (measurable_orderStatistic _).div (measurable_orderStatistic _))
private lemma map_upperExtract {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) :
    (unifPi (i + j - 1)).map (upperExtract i j hi hij) = ((betaProd i j).map gPair).prod
      ((unifPi (i - 1)).map fun w (r : Fin (i - 1)) ↦ orderStatistic r w) := by
  let n := i + j - 1; let m := i - 1; have hi0 : (0 : ℝ) < i := Nat.cast_pos.mpr hi
  have hj0 : (0 : ℝ) < j := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hij)
  have hji0 : (0 : ℝ) < ((j - i : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hij)
  let _ := isProbabilityMeasureBeta hi0 hj0; let _ := isProbabilityMeasureBeta hji0 hi0
  let _ := isProbabilityMeasureBeta hj0 hi0; let _ := isProbabilityMeasureBeta hi0 hji0
  let _ := isProbabilityMeasure_dirichletMeasure (fun _ : Fin (m + 1) ↦ one_pos)
  let lbl (k : Fin (n + 1)) : Option (Option (Fin (m + 1))) :=
    if (k : ℕ) < i then none else if (k : ℕ) < j then some none else
      some (some ⟨(k : ℕ) - j, by omega⟩)
  let qi : Fin n := ⟨i - 1, by omega⟩; let qj : Fin n := ⟨j - 1, by omega⟩
  have sum_Ioc (sp : Fin (n + 1) → ℝ) {a b : Fin (n + 1)} (hab : a ≤ b) :
      ∑ k ∈ Finset.Ioc a b, sp k = (∑ k ∈ Finset.Iic b, sp k) - ∑ k ∈ Finset.Iic a, sp k := by
    rw [← Finset.Iic_union_Ioc_eq_Iic hab, Finset.sum_union (Finset.disjoint_left.mpr fun _ h1 h2 ↦
      (Finset.mem_Ioc.mp h2).1.not_ge (Finset.mem_Iic.mp h1))]; ring
  have hset_none :
      (Finset.univ.filter fun k : Fin (n + 1) ↦ lbl k = none) = Finset.Iic qi.castSucc :=
    by ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic, Fin.le_def,
      Fin.val_castSucc, lbl, qi]; split_ifs <;> simp <;> omega
  have hset_snone : (Finset.univ.filter fun k : Fin (n + 1) ↦ lbl k = some none) =
      Finset.Ioc qi.castSucc qj.castSucc := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ioc, Fin.lt_def,
      Fin.le_def, Fin.val_castSucc, lbl, qi, qj]; split_ifs <;> simp <;> omega
  have hset_ssome (t : Fin (m + 1)) :
      (Finset.univ.filter fun k : Fin (n + 1) ↦ lbl k = some (some t)) = {⟨j + t, by omega⟩} := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, lbl]
    split_ifs with h1 h2
    · exact ⟨by simp, fun hk ↦ by subst hk; dsimp at h1; omega⟩
    · exact ⟨by simp, fun hk ↦ by subst hk; dsimp at h2; omega⟩
    · simp only [Option.some.injEq, Fin.ext_iff]; omega
  have hsurj : Function.Surjective lbl := by
    rintro (_ | _ | t)
    · exact ⟨⟨0, by omega⟩, by simp [lbl, show 0 < i by omega]⟩
    · exact ⟨⟨i, by omega⟩, by simp [lbl, hij]⟩
    · exact ⟨⟨j + t, by omega⟩, by simp [lbl, show ¬ (j + (t : ℕ) < i) by omega,
        show ¬ (j + (t : ℕ) < j) by omega]⟩
  let a : Option (Option (Fin (m + 1))) → ℝ :=
    fun c ↦ c.elim (i : ℝ) fun d ↦ d.elim ((j - i : ℕ) : ℝ) fun _ ↦ 1
  have ha_pos : ∀ c, 0 < a c := by rintro (_ | _ | _) <;> simp [a, hi0, hji0]
  have hfib_sum : (fun c ↦ ∑ k : Fin (n + 1) with lbl k = c, (1 : ℝ)) = a := by
    ext (_ | _ | t)
    · rw [hset_none, Finset.sum_const, Fin.card_Iic, Fin.val_castSucc, nsmul_eq_mul, mul_one]
      simp only [qi, a, Option.elim_none]; exact_mod_cast Nat.sub_add_cancel hi
    · rw [hset_snone, Finset.sum_const, Fin.card_Ioc, Fin.val_castSucc, Fin.val_castSucc,
        nsmul_eq_mul, mul_one]; simp only [qi, qj, a, Option.elim_some, Option.elim_none]
      exact_mod_cast (show (j - 1) - (i - 1) = j - i by omega)
    · rw [hset_ssome t, Finset.sum_singleton]; rfl
  let _ : Nonempty (Option (Fin (m + 1))) := ⟨none⟩
  let _ := isProbabilityMeasure_dirichletMeasure fun c ↦ ha_pos (some c)
  have hsum1 : (∑ c : Option (Fin (m + 1)), a (some c)) = (j : ℝ) := by
    rw [Fintype.sum_option]; simp only [a, Option.elim_none, Option.elim_some, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    exact_mod_cast (show (j - i) + (m + 1) = j by omega)
  have hsum2 : (∑ t : Fin (m + 1), a (some (some t))) = (i : ℝ) := by
    simp only [a, Option.elim_some, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]; exact_mod_cast Nat.sub_add_cancel hi
  let ps (d : EuclideanSpace ℝ (Fin (m + 1))) (r : Fin m) : ℝ := ∑ t ∈ Finset.Iic r.castSucc, d t
  have hps_meas : Measurable ps := Measurable.of_eval fun _ ↦ Finset.measurable_sum _ fun t _ ↦
    (measurable_pi_apply t).comp (EuclideanSpace.equiv (Fin (m + 1)) ℝ).continuous.measurable
  let pairMap (z : ℝ × ℝ) : ℝ × ℝ := (z.1 + (1 - z.1) * z.2, z.1)
  let totalMap (z : ℝ × (ℝ × EuclideanSpace ℝ (Fin (m + 1)))) : (ℝ × ℝ) × (Fin m → ℝ) :=
    (pairMap (z.1, z.2.1), ps z.2.2)
  have htot_meas : Measurable totalMap :=
    ((by fun_prop : Measurable pairMap).comp (measurable_fst.prodMk
      (measurable_fst.comp measurable_snd))).prodMk
      (hps_meas.comp (measurable_snd.comp measurable_snd))
  have hagg := congrArg (Measure.map (euclideanFiberSum lbl))
    (map_tupleSpacings_orderStatistics_pi_uniformMeasure n)
  rw [Measure.map_map (measurable_euclideanFiberSum lbl) (by fun_prop),
    map_euclideanFiberSum_dirichletMeasure hsurj (fun _ ↦ zero_lt_one), hfib_sum] at hagg
  have hsp1 := congrArg (Measure.map dirichletStickSplit) hagg
  rw [Measure.map_map measurable_dirichletStickSplit (by fun_prop),
    map_dirichletStickSplit_dirichletMeasure ha_pos, hsum1] at hsp1
  have hsp2 := congrArg (Measure.map (Prod.map id dirichletStickSplit)) hsp1
  rw [Measure.map_map (measurable_id.prodMap measurable_dirichletStickSplit) (by fun_prop),
    ← Measure.map_prod_map _ _ measurable_id measurable_dirichletStickSplit, Measure.map_id,
    map_dirichletStickSplit_dirichletMeasure (fun c ↦ ha_pos (some c)), hsum2] at hsp2
  have htot := congrArg (Measure.map totalMap) hsp2
  rw [Measure.map_map htot_meas (by fun_prop)] at htot
  change _ = ((betaMeasure (i : ℝ) (j : ℝ)).prod ((betaMeasure ((j - i : ℕ) : ℝ) (i : ℝ)).prod
    (dirichletMeasure fun _ : Fin (m + 1) ↦ 1))).map totalMap at htot
  rw [← Measure.prodAssoc_prod, Measure.map_map htot_meas MeasurableEquiv.prodAssoc.measurable,
    show totalMap ∘ ⇑MeasurableEquiv.prodAssoc = Prod.map pairMap ps from rfl,
    ← Measure.map_prod_map _ _ (by fun_prop : Measurable pairMap) hps_meas] at htot
  have hm1 : Measurable (fun x : ℝ ↦ 1 - x) := by fun_prop
  have hp1 : ((betaMeasure (i : ℝ) (j : ℝ)).prod (betaMeasure ((j - i : ℕ) : ℝ) (i : ℝ))).map
      pairMap = (betaProd i j).map gPair := by
    rw [show (betaMeasure (i : ℝ) (j : ℝ)).prod (betaMeasure ((j - i : ℕ) : ℝ) (i : ℝ)) =
        (betaProd i j).map (Prod.map (fun x ↦ 1 - x) (fun x ↦ 1 - x)) by
      rw [← Measure.map_prod_map _ _ hm1 hm1, betaMeasure_map_one_sub, betaMeasure_map_one_sub],
      Measure.map_map (by fun_prop : Measurable pairMap) (hm1.prodMap hm1)]
    exact Measure.map_congr (Eventually.of_forall fun p ↦
      Prod.ext (by dsimp [pairMap, gPair]; ring) (by dsimp [pairMap, gPair]))
  have hp2 : (dirichletMeasure fun _ : Fin (m + 1) ↦ (1 : ℝ)).map ps =
      (unifPi m).map (fun w (r : Fin m) ↦ orderStatistic r w) := by
    rw [← map_tupleSpacings_orderStatistics_pi_uniformMeasure m,
      Measure.map_map hps_meas (by fun_prop)]
    exact Measure.map_congr (Eventually.of_forall fun w ↦ funext fun r ↦ by
      simpa [ps, sub_zero, Fin.snoc_castSucc] using
        sum_Iic_tupleSpacings (0 : ℝ) 1 (fun t ↦ orderStatistic t w) r.castSucc)
  rw [hp1, hp2] at htot; rw [← htot]; refine Measure.map_congr ?_
  filter_upwards [ae_strictMono_unifPi n] with u ⟨_, hu⟩
  set s : Fin n → ℝ := fun k ↦ orderStatistic k u; let sp : Fin (n + 1) → ℝ := tupleSpacings 0 1 s
  have hsp_Iic (k : Fin n) : ∑ t ∈ Finset.Iic k.castSucc, sp t = s k := by
    simpa [sp, sub_zero, Fin.snoc_castSucc] using sum_Iic_tupleSpacings (0 : ℝ) 1 s k.castSucc
  let fib := euclideanFiberSum lbl ((EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm sp)
  have hfib_none : fib none = s qi := by
    rw [euclideanFiberSum_apply]; change (∑ k with lbl k = none, sp k) = _; rw [hset_none, hsp_Iic]
  have hfib_snone : fib (some none) = s qj - s qi := by
    rw [euclideanFiberSum_apply]; change (∑ k with lbl k = some none, sp k) = s qj - s qi
    rw [hset_snone, sum_Ioc sp (Fin.castSucc_le_castSucc_iff.mpr (Fin.mk_le_mk.mpr (by omega))),
      hsp_Iic, hsp_Iic]
  have hfib_ssome (t : Fin (m + 1)) : fib (some (some t)) = sp ⟨j + t, by omega⟩ := by
    rw [euclideanFiberSum_apply]; change (∑ k with lbl k = some (some t), sp k) = _
    rw [hset_ssome t, Finset.sum_singleton]
  have hsum_some : ∑ c : Option (Fin (m + 1)), fib (some c) = 1 - s qi := by
    have htot_f : ∑ c : Option (Option (Fin (m + 1))), fib c = 1 := by
      simp_rw [fib, euclideanFiberSum_apply]
      exact (Finset.sum_fiberwise Finset.univ lbl sp).trans (by simp [sp, sub_zero])
    rw [Fintype.sum_option, hfib_none] at htot_f; linarith
  have h1sqi : 1 - s qi ≠ 0 := sub_ne_zero.mpr (hu qi).2.ne'
  have himg (b : Fin (m + 1)) :
      Finset.image (fun t : Fin (m + 1) ↦ (⟨j + t, by omega⟩ : Fin (n + 1))) (Finset.Iic b) =
        Finset.Ioc qj.castSucc ⟨j + b, by omega⟩ := by
    ext k; simp only [Finset.mem_image, Finset.mem_Iic, Finset.mem_Ioc, Fin.lt_def, Fin.le_def,
      Fin.val_castSucc, qj]
    exact ⟨fun ⟨t, ht, hk⟩ ↦ by subst hk; change (t : ℕ) ≤ (b : ℕ) at ht; dsimp; omega,
      fun ⟨_, _⟩ ↦ ⟨⟨(k : ℕ) - j, by omega⟩, by change (k : ℕ) - j ≤ (b : ℕ); omega,
        Fin.ext (by dsimp; omega)⟩⟩
  have hinj : Set.InjOn (fun t : Fin (m + 1) ↦ (⟨j + t, by omega⟩ : Fin (n + 1))) Set.univ :=
    fun _ _ _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
  have htail_sum : (∑ t : Fin (m + 1), sp ⟨j + t, by omega⟩) = 1 - s qj := by
    rw [show (Finset.univ : Finset (Fin (m + 1))) = Finset.Iic (Fin.last m) by
        ext; simp [Fin.le_last],
      ← Finset.sum_image (hinj.mono (subset_univ _)), himg (Fin.last m),
      show (⟨j + ↑(Fin.last m), by omega⟩ : Fin (n + 1)) = Fin.last n by ext; dsimp; omega,
      sum_Ioc sp (Fin.le_last _), show ∑ t ∈ Finset.Iic (Fin.last n), sp t = 1 by
        simpa [sp, sub_zero] using sum_Iic_tupleSpacings (0 : ℝ) 1 s (Fin.last n), hsp_Iic]
  dsimp only [upperExtract, Function.comp_apply, totalMap, pairMap, ps]
  rw [Prod.map_fst, id_eq, dirichletStickSplit_fst, Prod.map_snd, dirichletStickSplit_fst,
    dirichletStickSplit_snd, dirichletNormalize_apply, hfib_none, hfib_snone, hsum_some]
  refine Prod.ext (Prod.ext (by field_simp [h1sqi]; ring) rfl) (funext fun r ↦ ?_)
  change (s ⟨j + r, by omega⟩ - s qj) / (1 - s qj) = ∑ t ∈ Finset.Iic r.castSucc,
    (dirichletStickSplit (dirichletNormalize fun c ↦ fib (some c))).2 t
  rw [dirichletStickSplit_snd, show (fun t : Fin (m + 1) ↦
      dirichletNormalize (fun c ↦ fib (some c)) (some t)) =
      fun t : Fin (m + 1) ↦ (1 - s qi)⁻¹ * sp ⟨j + t, by omega⟩ by
    ext t; rw [dirichletNormalize_apply, hfib_ssome t, hsum_some, div_eq_inv_mul],
    dirichletNormalize_const_mul (inv_ne_zero h1sqi)]
  simp_rw [dirichletNormalize_apply, htail_sum]
  rw [← Finset.sum_div, ← Finset.sum_image (hinj.mono (subset_univ _)), himg r.castSucc,
    show (⟨j + ↑r.castSucc, by omega⟩ : Fin (n + 1)) = (⟨j + r, by omega⟩ : Fin n).castSucc from
      rfl,
    sum_Ioc sp (Fin.castSucc_le_castSucc_iff.mpr (Fin.mk_le_mk.mpr (by omega))), hsp_Iic, hsp_Iic]
private lemma map_lowerExtract {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) :
    (unifPi (i + j - 1)).map (lowerExtract i j hi hij) = ((betaProd i j).map gPair).prod
      ((unifPi (i - 1)).map fun w (r : Fin (i - 1)) ↦ orderStatistic r w) := by
  let n := i + j - 1; let m := i - 1
  let _ := isProbabilityMeasureBeta (Nat.cast_pos.mpr (Nat.zero_lt_of_lt hij) : (0 : ℝ) < j)
    (Nat.cast_pos.mpr hi : (0 : ℝ) < i)
  let _ := isProbabilityMeasureBeta (Nat.cast_pos.mpr hi : (0 : ℝ) < i)
    (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hij) : (0 : ℝ) < ((j - i : ℕ) : ℝ))
  have hm_rev : Measurable (fun u : Fin n → ℝ ↦ fun k : Fin n ↦ 1 - u k) := Measurable.of_eval
    fun k ↦ (by fun_prop : Measurable fun x : ℝ ↦ 1 - x).comp (measurable_pi_apply k)
  let flipPair (p : ℝ × ℝ) : ℝ × ℝ := (1 - p.2, 1 - p.1)
  let flipVec (v : Fin m → ℝ) (r : Fin m) : ℝ := 1 - v r.rev
  have hm_fp : Measurable flipPair := by fun_prop
  have hm_fv : Measurable flipVec := Measurable.of_eval fun r ↦
    (by fun_prop : Measurable fun x : ℝ ↦ 1 - x).comp (measurable_pi_apply r.rev)
  have hcomp_ae : lowerExtract i j hi hij ∘ (fun u k ↦ 1 - u k) =ᵐ[unifPi n]
      (Prod.map flipPair flipVec) ∘ upperExtract i j hi hij := by
    filter_upwards [ae_strictMono_unifPi n] with u ⟨_, hu⟩
    have h1j : 1 - orderStatistic ⟨j - 1, by omega⟩ u ≠ 0 :=
      sub_ne_zero.mpr (hu ⟨j - 1, by omega⟩).2.ne'
    have hrev_j : (⟨j - 1, by omega⟩ : Fin n).rev = ⟨i - 1, by omega⟩ := by
      ext; dsimp [Fin.rev]; omega
    have hrev_i : (⟨i - 1, by omega⟩ : Fin n).rev = ⟨j - 1, by omega⟩ := by
      ext; dsimp [Fin.rev]; omega
    refine Prod.ext ?_ (funext fun r ↦ ?_)
    · dsimp only [Function.comp_apply, lowerExtract, upperExtract, Prod.map_apply, flipPair]
      rw [os_one_sub, os_one_sub, hrev_j, hrev_i]
    · have hrev_r : (⟨(r : ℕ), by omega⟩ : Fin n).rev = ⟨j + r.rev, by omega⟩ := by
        ext; dsimp [Fin.rev]; omega
      change orderStatistic ⟨(r : ℕ), by omega⟩ (fun k ↦ 1 - u k) /
          orderStatistic ⟨i - 1, by omega⟩ (fun k ↦ 1 - u k) = 1 - (orderStatistic ⟨j + r.rev,
          by omega⟩ u - orderStatistic ⟨j - 1, by omega⟩ u) /
          (1 - orderStatistic ⟨j - 1, by omega⟩ u)
      rw [os_one_sub, os_one_sub, hrev_r, hrev_i]; field_simp [h1j]; ring
  rw [← map_rev_unifPi n, Measure.map_map (meas_lowerExtract hi hij) hm_rev,
    Measure.map_congr hcomp_ae, ← Measure.map_map (hm_fp.prodMap hm_fv) (meas_upperExtract hi hij),
    map_upperExtract hi hij, ← Measure.map_prod_map _ _ hm_fp hm_fv]
  congr 1
  · let pairOS (u : Fin n → ℝ) : ℝ × ℝ :=
      (orderStatistic ⟨j - 1, by omega⟩ u, orderStatistic ⟨i - 1, by omega⟩ u)
    have hm_pair : Measurable pairOS :=
      (measurable_orderStatistic _).prodMk (measurable_orderStatistic _)
    have h1 := congrArg (Measure.map Prod.fst) (map_upperExtract hi hij)
    rw [Measure.map_map measurable_fst (meas_upperExtract hi hij), Measure.map_fst_prod,
      measure_univ, one_smul] at h1; change (unifPi n).map pairOS = _ at h1
    have h2 : (unifPi n).map pairOS = ((betaProd i j).map gPair).map flipPair := by
      rw [← map_rev_unifPi n, Measure.map_map hm_pair hm_rev, show pairOS ∘ (fun u (k : Fin n) ↦
        1 - u k) = flipPair ∘ pairOS by ext u <;> simp only [Function.comp_apply, pairOS, flipPair,
        os_one_sub] <;> (congr 2; ext; dsimp [Fin.rev]; omega), ← Measure.map_map hm_fp hm_pair, h1]
    exact h2.symm.trans h1
  · let sortVec (w : Fin m → ℝ) (r : Fin m) : ℝ := orderStatistic r w
    have hm_sv : Measurable sortVec := Measurable.of_eval fun _ ↦ measurable_orderStatistic _
    have hm_rev_m : Measurable (fun w : Fin m → ℝ ↦ fun k : Fin m ↦ 1 - w k) := Measurable.of_eval
      fun k ↦ (by fun_prop : Measurable fun x : ℝ ↦ 1 - x).comp (measurable_pi_apply k)
    change ((unifPi m).map sortVec).map flipVec = (unifPi m).map sortVec
    rw [Measure.map_map hm_fv hm_sv]
    conv_rhs => rw [← map_rev_unifPi m, Measure.map_map hm_sv hm_rev_m]
    exact Measure.map_congr (Eventually.of_forall fun w ↦ funext fun r ↦ by
      dsimp only [Function.comp_apply, sortVec, flipVec]; rw [os_one_sub])
private lemma withinSample_pmf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} (hindX : iIndepFun X P) (hlawX : ∀ m, HasLaw (X m) μ P)
    {i j k : ℕ} (hi : 1 ≤ i) (hij : i < j) {countFn : (ℕ → ℝ) → ℕ}
    (hcount_meas : Measurable countFn)
    (hcount_fin : ∀ x x' : ℕ → ℝ, (∀ s < i + j - 1, x s = x' s) → countFn x = countFn x')
    {extract : (Fin (i + j - 1) → ℝ) → (ℝ × ℝ) × (Fin (i - 1) → ℝ)} (hm_ext : Measurable extract)
    (hlaw_ext : (unifPi (i + j - 1)).map extract =
      ((betaProd i j).map gPair).prod ((unifPi (i - 1)).map fun w r ↦ orderStatistic r w))
    {R_q : (ℝ × ℝ) → ℝ → Prop} [∀ a b, Decidable (R_q a b)]
    (hRq_meas : MeasurableSet {p : (ℝ × ℝ) × ℝ | R_q p.1 p.2})
    (hcount_eq : ∀ u : Fin (i + j - 1) → ℝ, StrictMono (fun a ↦ orderStatistic a u) →
      (∀ a, orderStatistic a u ∈ Ioo (0 : ℝ) 1) → countFn (padFin (fun s ↦ μ.quantile (u s))) =
        (Finset.univ.filter fun r : Fin (i - 1) ↦ R_q (extract u).1 ((extract u).2 r)).card)
    {prob_xy : ℝ → ℝ → ℝ} (hprob_meas : Measurable fun p : ℝ × ℝ ↦ prob_xy p.1 p.2)
    (hprob_bounds : ∀ x ∈ Ioo (0 : ℝ) 1, ∀ y ∈ Ioo (0 : ℝ) 1, 0 ≤ prob_xy x y ∧ prob_xy x y ≤ 1)
    (hslice : ∀ x ∈ Ioo (0 : ℝ) 1, ∀ y ∈ Ioo (0 : ℝ) 1,
      (unifPi (i - 1)).real {w | (Finset.univ.filter fun r : Fin (i - 1) ↦
          R_q (1 - x * y, 1 - x) (w r)).card = k} =
        ((i - 1).choose k : ℝ) * (prob_xy x y) ^ k * (1 - prob_xy x y) ^ (i - 1 - k)) :
    P.real {ω | countFn (fun s ↦ X s ω) = k} =
      ((i - 1).choose k : ℝ) * ∫ x in Ioo (0 : ℝ) 1, ∫ y in Ioo (0 : ℝ) 1,
        (prob_xy x y) ^ k * (1 - prob_xy x y) ^ (i - 1 - k) *
          betaPDFReal (j : ℝ) (i : ℝ) x * betaPDFReal (i : ℝ) ((j - i : ℕ) : ℝ) y := by
  let _ : IsProbabilityMeasure P := (hlawX 0).isProbabilityMeasure_iff.mpr inferInstance
  let n := i + j - 1; let m := i - 1; let Xv : Ω → Fin n → ℝ := fun ω s ↦ X s ω
  let S_v : Set (Fin n → ℝ) := (countFn ∘ padFin) ⁻¹' {k}
  have hSv_meas : MeasurableSet S_v :=
    (hcount_meas.comp (meas_padFin n)) (measurableSet_singleton k)
  have hev_ω : {ω | countFn (fun s ↦ X s ω) = k} = Xv ⁻¹' S_v := by
    ext ω; simp only [mem_ofPred_eq, mem_preimage, S_v, Function.comp_apply, mem_singleton_iff]
    rw [hcount_fin (fun s ↦ X s ω) (padFin (Xv ω)) fun s hs ↦ by simp [padFin, Xv, n, hs]]
  let qMap (u : Fin n → ℝ) (s : Fin n) : ℝ := μ.quantile (u s)
  have hpi_X : P.map Xv = (unifPi n).map qMap := by
    rw [map_fin_pi hindX hlawX n,
      Measure.pi_map_pi fun _ ↦ (Measure.measurable_quantile μ).aemeasurable]
    congr 1; funext _; rw [unif01, uniformMeasure_eq_smul]
    simp only [sub_zero, ENNReal.ofReal_one, inv_one, one_smul, ← restrict_Ioo_eq_restrict_Ioc,
      Measure.map_quantile_volume_Ioo μ]
  let E : Set ((ℝ × ℝ) × (Fin m → ℝ)) :=
    {q | (Finset.univ.filter fun r : Fin m ↦ R_q q.1 (q.2 r)).card = k}
  have hE_meas : MeasurableSet E := measSet_card_eq hRq_meas
  have hae_eq : (qMap ⁻¹' S_v : Set (Fin n → ℝ)) =ᵐ[unifPi n] extract ⁻¹' E := by
    filter_upwards [ae_strictMono_unifPi n] with u ⟨hsm, hu_os⟩
    change countFn (padFin (qMap u)) = k ↔
      (Finset.univ.filter fun r : Fin m ↦ R_q (extract u).1 ((extract u).2 r)).card = k
    rw [hcount_eq u hsm hu_os]
  let _ := isProbabilityMeasureBeta (Nat.cast_pos.mpr (Nat.zero_lt_of_lt hij) : (0 : ℝ) < j)
    (Nat.cast_pos.mpr hi : (0 : ℝ) < i)
  let _ := isProbabilityMeasureBeta (Nat.cast_pos.mpr hi : (0 : ℝ) < i)
    (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hij) : (0 : ℝ) < ((j - i : ℕ) : ℝ))
  let sortVec (w : Fin m → ℝ) (r : Fin m) : ℝ := orderStatistic r w
  have hm_sv : Measurable sortVec := Measurable.of_eval fun _ ↦ measurable_orderStatistic _
  have hmXv : AEMeasurable Xv P := AEMeasurable.of_eval fun s ↦ (hlawX s).aemeasurable
  have hmq : Measurable qMap := Measurable.of_eval fun s ↦
    (Measure.measurable_quantile μ).comp (measurable_pi_apply s)
  have hmgp : Measurable gPair := by fun_prop
  have hmgs : Measurable (Prod.map gPair sortVec) := hmgp.prodMap hm_sv
  rw [hev_ω, show P.real (Xv ⁻¹' S_v) = (P.map Xv).real S_v from
      (map_measureReal_apply_of_aemeasurable hmXv hSv_meas).symm,
    hpi_X, show ((unifPi n).map qMap).real S_v = (unifPi n).real (qMap ⁻¹' S_v) from
      map_measureReal_apply hmq hSv_meas,
    measureReal_congr hae_eq, ← map_measureReal_apply hm_ext hE_meas, hlaw_ext,
    Measure.map_prod_map (betaProd i j) (unifPi m) hmgp hm_sv,
    map_measureReal_apply hmgs hE_meas]
  refine betaProd_binom_pmf hi hij (hE_meas.preimage hmgs)
    hprob_meas hprob_bounds fun x hx y hy ↦ ?_
  have hcf (w : Fin m → ℝ) : (Finset.univ.filter fun r : Fin m ↦ R_q (gPair (x, y))
      (sortVec w r)).card =
      (Finset.univ.filter fun r : Fin m ↦ R_q (1 - x * y, 1 - x) (w r)).card :=
    Finset.card_bij (fun r _ ↦ Tuple.sort w r) (fun _ hr ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      by simpa [sortVec, orderStatistic_def, gPair] using (Finset.mem_filter.mp hr).2⟩)
      (fun _ _ _ _ h ↦ (Tuple.sort w).injective h) fun s hs ↦ ⟨(Tuple.sort w).symm s,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simpa [sortVec, orderStatistic_def, gPair] using (Finset.mem_filter.mp hs).2⟩,
        (Tuple.sort w).apply_symm_apply s⟩
  rw [show {w : Fin m → ℝ | ((x, y), w) ∈ Prod.map gPair sortVec ⁻¹' E} = {w | (Finset.univ.filter
      fun r : Fin m ↦ R_q (1 - x * y, 1 - x) (w r)).card = k} by ext w; simp [E, hcf w],
    hslice x hx y hy]
private lemma card_padFin_quantile_filter {μ : Measure ℝ} {n : ℕ} (u : Fin n → ℝ)
    (P : ℝ → Prop) [DecidablePred P] :
    ((Finset.range n).filter fun s ↦ P (padFin (fun r : Fin n ↦ μ.quantile (u r)) s)).card =
      (Finset.univ.filter fun a : Fin n ↦ P (μ.quantile (orderStatistic a u))).card := by
  rw [card_range_fin P]; refine Finset.card_bij (fun (s : Fin n) _ ↦ (Tuple.sort u).symm s)
    (fun s hs ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
    (fun _ _ _ _ h ↦ (Tuple.sort u).symm.injective h) (fun a ha ↦ ⟨Tuple.sort u a,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, (Tuple.sort u).symm_apply_apply a⟩)
  · have hm := (Finset.mem_filter.mp hs).2; simp only [padFin, s.isLt, ↓reduceDIte] at hm
    rwa [orderStatistic_def, Equiv.apply_symm_apply]
  · have hm := (Finset.mem_filter.mp ha).2; simp only [padFin, Fin.isLt, ↓reduceDIte]
    rwa [orderStatistic_def] at hm
private lemma padFin_seqOS_q {μ : Measure ℝ} {n s : ℕ} {u : Fin n → ℝ}
    (hu_os : ∀ a : Fin n, orderStatistic a u ∈ Ioo (0 : ℝ) 1) (hs1 : 1 ≤ s) (hsn : s ≤ n) :
    seqOrderStatistic (padFin (fun r : Fin n ↦ μ.quantile (u r))) n s =
      μ.quantile (orderStatistic ⟨s - 1, by omega⟩ u) := by
  rw [seqOrderStatistic_of_mem _ ⟨hs1, hsn⟩, show (fun r : Fin n ↦
      padFin (fun t : Fin n ↦ μ.quantile (u t)) r) = fun r ↦ μ.quantile (u r) from
      funext fun r ↦ by simp [padFin, r.isLt]]
  exact orderStatistic_comp_of_monotoneOn μ.quantile μ.monotoneOn_quantile
    (fun r ↦ by simpa [orderStatistic_def] using hu_os ((Tuple.sort u).symm r)) _

/-- Exact within-sample $\mathrm{Binomial}(i - 1)$ Beta double-integral probability mass function
for the number $n_R(i / (i + j), i + j - 1)$ of sample right $p$-outside values (`1 ≤ i < j`). -/
theorem measureReal_rightOutsideCount_eq_double_integral
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} (hindX : iIndepFun X P) (hlawX : ∀ m, HasLaw (X m) μ P)
    {i j k : ℕ} (hi : 1 ≤ i) (hij : i < j) :
    let rFence := fun x y : ℝ ↦
      (1 + (j : ℝ) / (i : ℝ)) * survivalQuantile μ (x * y) -
        ((j : ℝ) / (i : ℝ)) * survivalQuantile μ x
    P.real {ω | rightOutsideCount (fun m ↦ X m ω)
        ((i : ℝ) / ((i : ℝ) + (j : ℝ))) (i + j - 1) = k} =
      ((i - 1).choose k : ℝ) *
        ∫ x in Ioo (0 : ℝ) 1, ∫ y in Ioo (0 : ℝ) 1,
          ((1 - cdf μ (rFence x y)) / (x * y)) ^ k *
            (1 - (1 - cdf μ (rFence x y)) / (x * y)) ^ (i - 1 - k) *
            betaPDFReal (j : ℝ) (i : ℝ) x * betaPDFReal (i : ℝ) ((j - i : ℕ) : ℝ) y := by
  intro rFence; let n := i + j - 1; let m := i - 1; let p₀ := (i : ℝ) / ((i : ℝ) + (j : ℝ))
  let rfPair (p : ℝ × ℝ) : ℝ :=
    (1 + (j : ℝ) / (i : ℝ)) * μ.quantile p.1 - ((j : ℝ) / (i : ℝ)) * μ.quantile p.2
  have hrf_meas : Measurable rfPair :=
    (measurable_const.mul ((Measure.measurable_quantile μ).comp measurable_fst)).sub
      (measurable_const.mul ((Measure.measurable_quantile μ).comp measurable_snd))
  have hprob_bounds (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) (y : ℝ) (hy : y ∈ Ioo (0 : ℝ) 1) :
      0 ≤ (1 - cdf μ (rFence x y)) / (x * y) ∧ (1 - cdf μ (rFence x y)) / (x * y) ≤ 1 := by
    have hxy0 : 0 < x * y := mul_pos hx.1 hy.1
    have hxy1 : x * y < 1 := by nlinarith [hx.1, hx.2, hy.1, hy.2]
    have hq_le := μ.monotoneOn_quantile ⟨sub_pos.mpr hx.2, sub_lt_self 1 hx.1⟩
      ⟨sub_pos.mpr hxy1, sub_lt_self 1 hxy0⟩ (by nlinarith [hx.1, hy.2])
    have hR_ge : μ.quantile (1 - x * y) ≤ rFence x y := by
      dsimp [rFence]; simp only [survivalQuantile_apply]
      have : (0 : ℝ) ≤ (j : ℝ) / (i : ℝ) := by positivity
      nlinarith
    have hcdf_ge := (Measure.le_cdf_quantile μ (sub_lt_self 1 hxy0)).trans (monotone_cdf μ hR_ge)
    exact ⟨div_nonneg (sub_nonneg.mpr (cdf_le_one μ _)) hxy0.le,
      (div_le_one hxy0).mpr (by linarith)⟩
  refine withinSample_pmf hindX hlawX hi hij (countFn := fun x ↦ rightOutsideCount x p₀ n)
    (by fun_prop) (fun x x' hxx' ↦ by
      rw [rightOutsideCount_def, rightOutsideCount_def, show empiricalRightFence x n p₀ =
        empiricalRightFence x' n p₀ by simp only [empiricalRightFence_def, empiricalQuantile_def,
          n, seqOS_congr hxx']]
      exact congrArg Finset.card
        (Finset.filter_congr fun s hs ↦ by rw [hxx' s (Finset.mem_range.mp hs)]))
    (extract := upperExtract i j hi hij) (meas_upperExtract hi hij) (map_upperExtract hi hij)
    (R_q := fun p t ↦ cdf μ (rfPair p) < p.1 + (1 - p.1) * t)
    (measurableSet_lt (((monotone_cdf μ).measurable.comp hrf_meas).comp measurable_fst)
      ((measurable_fst.comp measurable_fst).add
        ((measurable_const.sub (measurable_fst.comp measurable_fst)).mul measurable_snd)))
    (fun u _ hu_os ↦ ?_) (prob_xy := fun x y ↦ (1 - cdf μ (rFence x y)) / (x * y))
    ((measurable_const.sub ((monotone_cdf μ).measurable.comp (by dsimp [rFence]; fun_prop))).div
      (measurable_fst.mul measurable_snd)) hprob_bounds (fun x hx y hy ↦ ?_)
  · let uj := orderStatistic ⟨j - 1, by omega⟩ u
    let rf_u := rfPair (uj, orderStatistic ⟨i - 1, by omega⟩ u)
    have hR_eq : empiricalRightFence (padFin (fun s : Fin n ↦ μ.quantile (u s))) n p₀ = rf_u := by
      rw [empiricalRightFence_div_add_eq _ hi hij, padFin_seqOS_q hu_os (Nat.zero_lt_of_lt hij)
        (by omega), padFin_seqOS_q hu_os hi (by omega)]
    have hqj_le_R : μ.quantile uj ≤ rf_u := by
      have hmq := μ.monotoneOn_quantile (hu_os ⟨i - 1, by omega⟩) (hu_os ⟨j - 1, by omega⟩)
        (mono_os u (Fin.mk_le_mk.mpr (by omega : i - 1 ≤ j - 1)))
      dsimp [rf_u, rfPair, uj]; have : (0 : ℝ) ≤ (j : ℝ) / (i : ℝ) := by positivity
      nlinarith
    have h1j : 1 - uj ≠ 0 := sub_ne_zero.mpr (hu_os ⟨j - 1, by omega⟩).2.ne'
    have hcancel (b : Fin n) : uj + (1 - uj) * ((orderStatistic b u - uj) / (1 - uj)) =
        orderStatistic b u := by field_simp [h1j]; ring
    dsimp only [upperExtract]
    rw [rightOutsideCount_def, hR_eq, card_padFin_quantile_filter u (rf_u < ·)]
    refine (Finset.card_bij (fun (r : Fin m) _ ↦ (⟨j + r, by omega⟩ : Fin n)) ?_
      (fun _ _ _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)) ?_).symm
    · intro r hr; have hlt := (Finset.mem_filter.mp hr).2
      rw [hcancel ⟨j + r, by omega⟩, ← Measure.lt_quantile_iff μ (hu_os _).1 (hu_os _).2] at hlt
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
    · intro a ha; have hlt := (Finset.mem_filter.mp ha).2
      have haj : j ≤ (a : ℕ) := by
        by_contra hlt_j; linarith [hqj_le_R, μ.monotoneOn_quantile (hu_os a)
          (hu_os ⟨j - 1, by omega⟩) (mono_os u (Fin.mk_le_mk.mpr (by omega)))]
      refine ⟨⟨(a : ℕ) - j, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        Fin.ext (by dsimp; omega)⟩
      dsimp only
      rw [show (⟨j + ((a : ℕ) - j), by omega⟩ : Fin n) = a from Fin.ext (by dsimp; omega),
        hcancel a]
      exact (Measure.lt_quantile_iff μ (hu_os a).1 (hu_os a).2).mp hlt
  · have hxy0 : 0 < x * y := mul_pos hx.1 hy.1
    obtain ⟨hb0, hb1⟩ := hprob_bounds x hx y hy; let c := 1 - (1 - cdf μ (rFence x y)) / (x * y)
    have hset : {w : Fin (i - 1) → ℝ | (Finset.univ.filter fun r : Fin (i - 1) ↦
        cdf μ (rfPair (1 - x * y, 1 - x)) < (1 - x * y) + (1 - (1 - x * y)) * w r).card = k} =
        {w | (Finset.univ.filter fun r : Fin (i - 1) ↦ w r ∈ Ioi c).card = k} := by
      ext w; simp only [mem_ofPred_eq,
        show rfPair (1 - x * y, 1 - x) = rFence x y by simp [rfPair, rFence]]
      suffices (Finset.univ.filter fun r : Fin (i - 1) ↦ cdf μ (rFence x y) < 1 - x * y +
          (1 - (1 - x * y)) * w r) = Finset.univ.filter fun r : Fin (i - 1) ↦ w r ∈ Ioi c by
        rw [this]
      refine Finset.filter_congr fun r _ ↦ ?_
      rw [mem_Ioi, show (1 : ℝ) - (1 - x * y) = x * y by ring, show c = (cdf μ (rFence x y) -
        (1 - x * y)) / (x * y) by dsimp [c]; rw [one_sub_div hxy0.ne']; congr 1; ring,
        div_lt_iff₀ hxy0]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    rw [hset, pi_card_pmf measurableSet_Ioi, show unif01.real (Ioi c) = 1 - c by
      rw [unif01, ← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, ← cdf_eq_real,
        cdf_uniformMeasure zero_lt_one]; split_ifs <;> linarith]; dsimp [c]; ring

/-- Exact within-sample $\mathrm{Binomial}(i - 1)$ Beta double-integral probability mass function
for the number $n_L(i / (i + j), i + j - 1)$ of sample left $p$-outside values when `cdf μ` is
continuous (`1 ≤ i < j`). -/
theorem measureReal_leftOutsideCount_eq_double_integral
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hcont : Continuous (cdf μ))
    {X : ℕ → Ω → ℝ} (hindX : iIndepFun X P) (hlawX : ∀ m, HasLaw (X m) μ P)
    {i j k : ℕ} (hi : 1 ≤ i) (hij : i < j) :
    let lFence := fun x y : ℝ ↦
      (1 + (j : ℝ) / (i : ℝ)) * survivalQuantile μ x -
        ((j : ℝ) / (i : ℝ)) * survivalQuantile μ (x * y)
    P.real {ω | leftOutsideCount (fun m ↦ X m ω)
        ((i : ℝ) / ((i : ℝ) + (j : ℝ))) (i + j - 1) = k} =
      ((i - 1).choose k : ℝ) *
        ∫ x in Ioo (0 : ℝ) 1, ∫ y in Ioo (0 : ℝ) 1,
          (cdf μ (lFence x y) / (1 - x)) ^ k *
            (1 - cdf μ (lFence x y) / (1 - x)) ^ (i - 1 - k) *
            betaPDFReal (j : ℝ) (i : ℝ) x * betaPDFReal (i : ℝ) ((j - i : ℕ) : ℝ) y := by
  intro lFence; let n := i + j - 1; let m := i - 1; let p₀ := (i : ℝ) / ((i : ℝ) + (j : ℝ))
  let lfPair (p : ℝ × ℝ) : ℝ :=
    (1 + (j : ℝ) / (i : ℝ)) * μ.quantile p.2 - ((j : ℝ) / (i : ℝ)) * μ.quantile p.1
  have hlf_meas : Measurable lfPair :=
    (measurable_const.mul ((Measure.measurable_quantile μ).comp measurable_snd)).sub
      (measurable_const.mul ((Measure.measurable_quantile μ).comp measurable_fst))
  have hprob_bounds (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) (y : ℝ) (hy : y ∈ Ioo (0 : ℝ) 1) :
      0 ≤ cdf μ (lFence x y) / (1 - x) ∧ cdf μ (lFence x y) / (1 - x) ≤ 1 := by
    have h1x0 : 0 < 1 - x := sub_pos.mpr hx.2; have h1x1 : 1 - x < 1 := sub_lt_self 1 hx.1
    have hxy0 : 0 < x * y := mul_pos hx.1 hy.1
    have hxy1 : x * y < 1 := by nlinarith [hx.1, hx.2, hy.1, hy.2]
    have hq_le := μ.monotoneOn_quantile ⟨sub_pos.mpr hx.2, h1x1⟩
      ⟨sub_pos.mpr hxy1, sub_lt_self 1 hxy0⟩ (by nlinarith [hx.1, hy.2])
    have hL_le : lFence x y ≤ μ.quantile (1 - x) := by
      dsimp [lFence]; simp only [survivalQuantile_apply]
      have : (0 : ℝ) ≤ (j : ℝ) / (i : ℝ) := by positivity
      nlinarith
    exact ⟨div_nonneg (cdf_nonneg μ _) h1x0.le, (div_le_one h1x0).mpr
      ((monotone_cdf μ hL_le).trans_eq (Measure.cdf_quantile μ hcont h1x0 h1x1))⟩
  refine withinSample_pmf hindX hlawX hi hij (countFn := fun x ↦ leftOutsideCount x p₀ n)
    (by fun_prop) (fun x x' hxx' ↦ by
      rw [leftOutsideCount_def, leftOutsideCount_def, show empiricalLeftFence x n p₀ =
        empiricalLeftFence x' n p₀ by simp only [empiricalLeftFence_def, empiricalQuantile_def,
          n, seqOS_congr hxx']]
      exact congrArg Finset.card
        (Finset.filter_congr fun s hs ↦ by rw [hxx' s (Finset.mem_range.mp hs)]))
    (extract := lowerExtract i j hi hij) (meas_lowerExtract hi hij) (map_lowerExtract hi hij)
    (R_q := fun p t ↦ μ.quantile (p.2 * t) < lfPair p)
    (measurableSet_lt ((Measure.measurable_quantile μ).comp
      ((measurable_snd.comp measurable_fst).mul measurable_snd)) (hlf_meas.comp measurable_fst))
    (fun u _ hu_os ↦ ?_) (prob_xy := fun x y ↦ cdf μ (lFence x y) / (1 - x))
    (((monotone_cdf μ).measurable.comp (by dsimp [lFence]; fun_prop)).div
      (measurable_const.sub measurable_fst)) hprob_bounds (fun x hx y hy ↦ ?_)
  · let lf_u := lfPair (orderStatistic ⟨j - 1, by omega⟩ u, orderStatistic ⟨i - 1, by omega⟩ u)
    have hL_eq : empiricalLeftFence (padFin (fun s : Fin n ↦ μ.quantile (u s))) n p₀ = lf_u := by
      rw [empiricalLeftFence_div_add_eq _ hi hij, padFin_seqOS_q hu_os hi (by omega),
        padFin_seqOS_q hu_os (Nat.zero_lt_of_lt hij) (by omega)]
    have hL_le_qi : lf_u ≤ μ.quantile (orderStatistic ⟨i - 1, by omega⟩ u) := by
      have hmq := μ.monotoneOn_quantile (hu_os ⟨i - 1, by omega⟩) (hu_os ⟨j - 1, by omega⟩)
        (mono_os u (Fin.mk_le_mk.mpr (by omega : i - 1 ≤ j - 1)))
      dsimp [lf_u, lfPair]; have : (0 : ℝ) ≤ (j : ℝ) / (i : ℝ) := by positivity
      nlinarith
    have hui_ne : orderStatistic ⟨i - 1, by omega⟩ u ≠ 0 := (hu_os ⟨i - 1, by omega⟩).1.ne'
    dsimp only [lowerExtract]
    rw [leftOutsideCount_def, hL_eq, card_padFin_quantile_filter u (· < lf_u)]
    refine (Finset.card_bij (fun (r : Fin m) _ ↦ (⟨r, by omega⟩ : Fin n)) ?_
      (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h)) ?_).symm
    · intro r hr; have hlt := (Finset.mem_filter.mp hr).2; rw [mul_div_cancel₀ _ hui_ne] at hlt
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
    · intro a ha; have hlt := (Finset.mem_filter.mp ha).2
      have ha_lt : (a : ℕ) < m := by
        by_contra hge; linarith [hL_le_qi, μ.monotoneOn_quantile (hu_os ⟨i - 1, by omega⟩)
          (hu_os a) (mono_os u (Fin.mk_le_mk.mpr (by dsimp [m] at hge; omega)))]
      refine ⟨⟨a, ha_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      dsimp only; rw [mul_div_cancel₀ _ hui_ne]; exact hlt
  · have h1x0 : 0 < 1 - x := sub_pos.mpr hx.2; have h1x1 : 1 - x < 1 := sub_lt_self 1 hx.1
    obtain ⟨hb0, hb1⟩ := hprob_bounds x hx y hy; let c := cdf μ (lFence x y) / (1 - x)
    have hae_ne : ∀ᵐ w ∂unifPi (i - 1), ∀ r : Fin (i - 1), w r ∈ Ioo (0 : ℝ) 1 ∧ w r ≠ c := by
      let _ := isProbabilityMeasure_uniformMeasure (zero_lt_one : (0 : ℝ) < 1)
      refine ae_all_iff.mpr fun r ↦ (Measure.tendsto_eval_ae_ae
        (μ := fun _ : Fin (i - 1) ↦ unif01) (i := r)).eventually
        (p := fun t ↦ t ∈ Ioo (0 : ℝ) 1 ∧ t ≠ c) ?_
      rw [unif01, uniformMeasure_eq_smul]
      simp only [sub_zero, ENNReal.ofReal_one, inv_one, one_smul, ← restrict_Ioo_eq_restrict_Ioc]
      have hne : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) 1)), t ≠ c := ae_iff.mpr (by
        rw [Measure.restrict_apply' measurableSet_Ioo]
        exact measure_mono_null (inter_subset_left.trans fun _ hx ↦ by simpa using hx)
          (measure_singleton c))
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hne] with t ht1 ht2 using ⟨ht1, ht2⟩
    have hae_w : ({w : Fin (i - 1) → ℝ | (Finset.univ.filter fun r : Fin (i - 1) ↦
        μ.quantile ((1 - x) * w r) < lfPair (1 - x * y, 1 - x)).card = k} :
        Set (Fin (i - 1) → ℝ)) =ᵐ[unifPi (i - 1)]
        {w | (Finset.univ.filter fun r : Fin (i - 1) ↦ w r ∈ Iio c).card = k} := by
      filter_upwards [hae_ne] with w hw
      rw [show (Finset.univ.filter fun r : Fin (i - 1) ↦
          μ.quantile ((1 - x) * w r) < lfPair (1 - x * y, 1 - x)) =
        Finset.univ.filter fun r : Fin (i - 1) ↦ w r ∈ Iio c from Finset.filter_congr fun r _ ↦ ?_]
      obtain ⟨hwr_Ioo, hwr_ne⟩ := hw r
      have hprod_Ioo : (1 - x) * w r ∈ Ioo (0 : ℝ) 1 :=
        ⟨mul_pos h1x0 hwr_Ioo.1, by nlinarith [h1x1, hwr_Ioo.1, hwr_Ioo.2]⟩
      have hne_cdf : (1 - x) * w r ≠ cdf μ (lFence x y) := fun heq ↦
        hwr_ne (by dsimp [c]; rw [← heq, mul_div_cancel_left₀ _ h1x0.ne'])
      have hq_iff :
          μ.quantile ((1 - x) * w r) < lFence x y ↔ (1 - x) * w r < cdf μ (lFence x y) := by
        refine ⟨fun h ↦ lt_of_le_of_ne ((Measure.le_cdf_quantile μ hprod_Ioo.2).trans
          (monotone_cdf μ h.le)) hne_cdf, fun h ↦ ?_⟩
        obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont.continuousAt
          ((cdf μ (lFence x y) - (1 - x) * w r) / 2) (by linarith)
        have hclose : |cdf μ (lFence x y - δ / 2) - cdf μ (lFence x y)| <
            (cdf μ (lFence x y) - (1 - x) * w r) / 2 := by
          simpa [Real.dist_eq] using hball (by rw [Real.dist_eq, show lFence x y - δ / 2 -
            lFence x y = -(δ / 2) by ring, abs_neg, abs_of_pos (half_pos hδ)]; linarith)
        calc μ.quantile ((1 - x) * w r) ≤ lFence x y - δ / 2 :=
            (Measure.quantile_le_iff μ hprod_Ioo.1 hprod_Ioo.2).mpr
              (by linarith [(abs_lt.mp hclose).1])
          _ < lFence x y := by linarith
      rw [show lfPair (1 - x * y, 1 - x) = lFence x y by simp [lfPair, lFence], hq_iff, mem_Iio]
      dsimp [c]; exact ⟨fun h ↦ (lt_div_iff₀ h1x0).mpr (by linarith),
        fun h ↦ by have := (lt_div_iff₀ h1x0).mp h; linarith⟩
    rw [measureReal_congr hae_w, pi_card_pmf (ν := unif01) measurableSet_Iio, unif01,
      measureReal_def,
      uniformMeasure_Iio zero_lt_one hb1, sub_zero, sub_zero, div_one, ENNReal.toReal_ofReal hb0]

end WithinSamplePMFs

/-! ### 4. Order-Statistic Moments and Pareto Empirical Fence Unbiasedness -/

section OrderStatisticMomentsAndPareto

private lemma inv_beta_os {m n : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n) :
    1 / beta (m : ℝ) ((n - m + 1 : ℕ) : ℝ) =
      (n.factorial : ℝ) / (((m - 1).factorial : ℝ) * ((n - m).factorial : ℝ)) := by
  have hbeta (a b : ℕ) : beta ((a + 1 : ℕ) : ℝ) ((b + 1 : ℕ) : ℝ) =
      (a.factorial : ℝ) * (b.factorial : ℝ) / ((a + b + 1).factorial : ℝ) := by
    induction a with
    | zero =>
      rw [Nat.zero_add, Nat.cast_one, Nat.factorial_zero, Nat.cast_one, one_mul, Nat.zero_add,
        beta_one_left (by positivity), Nat.factorial_succ, Nat.cast_mul]
      have hb0 : ((b : ℕ).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero b)
      have hb1 : ((b + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hb0, hb1]
    | succ a ih =>
      have ha1 : ((a + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hab : ((a + 1 : ℕ) : ℝ) + ((b + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      rw [show ((a + 1 + 1 : ℕ) : ℝ) = ((a + 1 : ℕ) : ℝ) + 1 by push_cast; ring,
        beta_add_one_left ha1 hab, ih, show a + 1 + b + 1 = (a + b + 1) + 1 by omega,
        Nat.factorial_succ (a + b + 1), Nat.factorial_succ a]
      have hf1 : ((a + b + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hf2 : ((a + b + 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
      push_cast; field_simp [ha1, hab, hf1, hf2]; ring
  rw [show (m : ℝ) = ((m - 1 + 1 : ℕ) : ℝ) by rw [Nat.sub_add_cancel hm1], hbeta (m - 1) (n - m),
    show m - 1 + (n - m) + 1 = n by omega, one_div_div]
private lemma map_os_beta_q (μ : Measure ℝ) [IsProbabilityMeasure μ] {m n : ℕ} (hm1 : 1 ≤ m)
    (hmn : m ≤ n) : (Measure.pi fun _ : Fin n ↦ μ).map (orderStatistic ⟨m - 1, by omega⟩) =
      (betaMeasure (m : ℝ) ((n - m + 1 : ℕ) : ℝ)).map μ.quantile := by
  rw [map_orderStatistic_pi_eq_map_betaMeasure_quantile]
  have h1 : (((⟨m - 1, by omega⟩ : Fin n) : ℕ) : ℝ) + 1 = (m : ℝ) := by
    change ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ); exact_mod_cast Nat.sub_add_cancel hm1
  have h2 : (n : ℝ) - (((⟨m - 1, by omega⟩ : Fin n) : ℕ) : ℝ) = ((n - m + 1 : ℕ) : ℝ) := by
    change (n : ℝ) - ((m - 1 : ℕ) : ℝ) = ((n - m + 1 : ℕ) : ℝ)
    have : (n : ℝ) = ((m - 1 : ℕ) : ℝ) + ((n - m + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : n = (m - 1) + (n - m + 1))
    linarith
  rw [h1, h2]

/-- Integrability characterization for the $r$-th power of the `m`-th order statistic (`1 ≤ m ≤ n`)
when `cdf μ` is continuous: $X_{(m, n)}^r$ is Bochner-integrable if and only if
$x \mapsto x^r F(x)^{m - 1} (1 - F(x))^{n - m}$ is Bochner-integrable with respect to `μ`. -/
theorem integrable_rpow_orderStatistic_iff (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hcont : Continuous (cdf μ)) {m n : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n) (r : ℝ) :
    Integrable (fun ω : Fin n → ℝ ↦ (orderStatistic ⟨m - 1, by omega⟩ ω) ^ r)
      (Measure.pi fun _ : Fin n ↦ μ) ↔
      Integrable (fun x : ℝ ↦ x ^ r * (cdf μ x) ^ (m - 1) * (1 - cdf μ x) ^ (n - m)) μ := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have hnm_pos : (0 : ℝ) < ((n - m + 1 : ℕ) : ℝ) := by positivity
  have hm_rpow : Measurable (fun x : ℝ ↦ x ^ r) := measurable_id.pow_const r
  change Integrable ((fun x : ℝ ↦ x ^ r) ∘ orderStatistic ⟨m - 1, by omega⟩) _ ↔ _
  rw [← integrable_map_measure hm_rpow.aestronglyMeasurable
      (measurable_orderStatistic _).aemeasurable, map_os_beta_q μ hm1 hmn,
    integrable_map_measure hm_rpow.aestronglyMeasurable
      (Measure.measurable_quantile μ).aemeasurable, integrable_betaMeasure_iff hm_pos hnm_pos]
  let c : ℝ := 1 / beta (m : ℝ) ((n - m + 1 : ℕ) : ℝ)
  have hc_ne : c ≠ 0 := by
    dsimp [c]; rw [inv_beta_os hm1 hmn]
    exact div_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)) (mul_ne_zero
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))
  rw [show (fun u : ℝ ↦
      betaPDFReal (m : ℝ) ((n - m + 1 : ℕ) : ℝ) u • ((fun x : ℝ ↦ x ^ r) ∘ μ.quantile) u) =
      (Ioo (0 : ℝ) 1).indicator
        (fun u ↦ c * ((μ.quantile u) ^ r * u ^ (m - 1) * (1 - u) ^ (n - m))) by
    ext u; by_cases hu : u ∈ Ioo (0 : ℝ) 1
    · dsimp only [Function.comp_apply]
      rw [indicator_of_mem hu, smul_eq_mul, betaPDFReal,
        ite_eq_left_iff.mpr fun h ↦ (h ⟨hu.1, hu.2⟩).elim,
        show (m : ℝ) - 1 = ((m - 1 : ℕ) : ℝ) by rw [Nat.cast_sub hm1, Nat.cast_one],
        show ((n - m + 1 : ℕ) : ℝ) - 1 = ((n - m : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_natCast, Real.rpow_natCast]; dsimp [c]; ring
    · rw [indicator_of_notMem hu, show betaPDFReal (m : ℝ) ((n - m + 1 : ℕ) : ℝ) u = 0 from
        ite_eq_right_iff.mpr fun h ↦ (hu ⟨h.1, h.2⟩).elim, zero_smul],
    integrable_indicator_iff measurableSet_Ioo,
    show (IntegrableOn (fun u : ℝ ↦ c * ((μ.quantile u) ^ r * u ^ (m - 1) * (1 - u) ^ (n - m)))
      (Ioo 0 1) volume ↔ IntegrableOn (fun u : ℝ ↦ (μ.quantile u) ^ r * u ^ (m - 1) *
        (1 - u) ^ (n - m)) (Ioo 0 1) volume) from
      ⟨fun h ↦ IntegrableOn.congr_fun (h.const_mul c⁻¹) (fun _ _ ↦ by field_simp [hc_ne])
        measurableSet_Ioo, fun h ↦ h.const_mul c⟩]
  let h_cdf (x : ℝ) := x ^ r * (cdf μ x) ^ (m - 1) * (1 - cdf μ x) ^ (n - m)
  have hm_hcdf : Measurable h_cdf := ((measurable_id.pow_const r).mul
    ((monotone_cdf μ).measurable.pow_const (m - 1))).mul
    ((measurable_const.sub (monotone_cdf μ).measurable).pow_const (n - m))
  rw [show Integrable h_cdf μ ↔ Integrable h_cdf ((volume.restrict (Ioo (0 : ℝ) 1)).map μ.quantile)
      by rw [Measure.map_quantile_volume_Ioo μ],
    integrable_map_measure hm_hcdf.aestronglyMeasurable
      (Measure.measurable_quantile μ).aemeasurable]
  exact integrableOn_congr_fun (fun u hu ↦ by
    dsimp [h_cdf]; rw [Measure.cdf_quantile μ hcont hu.1 hu.2]) measurableSet_Ioo

/-- Quantile–Beta integral formula for the $r$-th moment of the `m`-th order statistic (`1 ≤ m ≤ n`)
of an i.i.d. sample of size `n` from any real probability measure `μ`. -/
theorem integral_rpow_orderStatistic_eq_betaPDFReal (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {m n : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n) (r : ℝ) :
    ∫ ω, (orderStatistic ⟨m - 1, by omega⟩ ω) ^ r ∂(Measure.pi fun _ : Fin n ↦ μ) =
      ∫ u in Ioo (0 : ℝ) 1, (μ.quantile u) ^ r *
        ((Nat.factorial n : ℝ) / ((Nat.factorial (m - 1) : ℝ) * (Nat.factorial (n - m) : ℝ))) *
        u ^ (m - 1) * (1 - u) ^ (n - m) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have hnm_pos : (0 : ℝ) < ((n - m + 1 : ℕ) : ℝ) := by positivity
  have hm_rpow : Measurable (fun x : ℝ ↦ x ^ r) := measurable_id.pow_const r
  calc ∫ ω, (orderStatistic ⟨m - 1, by omega⟩ ω) ^ r ∂(Measure.pi fun _ : Fin n ↦ μ)
      = ∫ u, (μ.quantile u) ^ r ∂betaMeasure (m : ℝ) ((n - m + 1 : ℕ) : ℝ) := by
        rw [← integral_map (measurable_orderStatistic _).aemeasurable hm_rpow.aestronglyMeasurable,
          map_os_beta_q μ hm1 hmn,
          integral_map (Measure.measurable_quantile μ).aemeasurable hm_rpow.aestronglyMeasurable]
    _ = (1 / beta (m : ℝ) ((n - m + 1 : ℕ) : ℝ)) • ∫ u in Ioo (0 : ℝ) 1,
          (u ^ ((m : ℝ) - 1) * (1 - u) ^ (((n - m + 1 : ℕ) : ℝ) - 1)) • (μ.quantile u) ^ r :=
        integral_betaMeasure_eq_one_div_beta_smul hm_pos hnm_pos _
    _ = _ := by
        rw [inv_beta_os hm1 hmn, smul_eq_mul, ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
        rw [smul_eq_mul,
          show (m : ℝ) - 1 = ((m - 1 : ℕ) : ℝ) by rw [Nat.cast_sub hm1, Nat.cast_one],
          show ((n - m + 1 : ℕ) : ℝ) - 1 = ((n - m : ℕ) : ℝ) by push_cast; ring,
          Real.rpow_natCast, Real.rpow_natCast]; ring

/-- Cumulative-distribution integral formula for the $r$-th moment of the `m`-th order statistic
(`1 ≤ m ≤ n`) of an i.i.d. sample of size `n` from a real probability law `μ` with continuous CDF:
$\mathbb{E}[X_{(m, n)}^r] = \frac{n!}{(m - 1)! (n - m)!} \int x^r F(x)^{m - 1} (1 - F(x))^{n - m}
\, d\mu(x)$. -/
theorem integral_rpow_orderStatistic_eq_cdf (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hcont : Continuous (cdf μ)) {m n : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n) (r : ℝ) :
    ∫ ω, (orderStatistic ⟨m - 1, by omega⟩ ω) ^ r ∂(Measure.pi fun _ : Fin n ↦ μ) =
      ((Nat.factorial n : ℝ) / ((Nat.factorial (m - 1) : ℝ) * (Nat.factorial (n - m) : ℝ))) *
        ∫ x, x ^ r * (cdf μ x) ^ (m - 1) * (1 - cdf μ x) ^ (n - m) ∂μ := by
  rw [integral_rpow_orderStatistic_eq_betaPDFReal μ hm1 hmn r]
  let h_cdf (x : ℝ) := x ^ r * (cdf μ x) ^ (m - 1) * (1 - cdf μ x) ^ (n - m)
  have hm_hcdf : Measurable h_cdf := ((measurable_id.pow_const r).mul
    ((monotone_cdf μ).measurable.pow_const (m - 1))).mul
    ((measurable_const.sub (monotone_cdf μ).measurable).pow_const (n - m))
  change _ = _ * ∫ x, h_cdf x ∂μ
  rw [show ∫ x, h_cdf x ∂μ = ∫ x, h_cdf x ∂((volume.restrict (Ioo (0 : ℝ) 1)).map μ.quantile) by
      rw [Measure.map_quantile_volume_Ioo μ],
    integral_map (Measure.measurable_quantile μ).aemeasurable hm_hcdf.aestronglyMeasurable,
    ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by
    dsimp [h_cdf]; rw [Measure.cdf_quantile μ hcont hu.1 hu.2]; ring
private lemma pareto_fence_conds {δ α : ℝ} (hδ : 0 < δ) (hα : 0 < α) {s : ℕ} (hs : 1 ≤ s) :
    let q1 := (paretoMeasure δ α).quantile (1 / ((s : ℝ) + 1))
    let q2 := (paretoMeasure δ α).quantile ((s : ℝ) / ((s : ℝ) + 1))
    (0 < α * δ ^ α * q1 ^ (-α - 1) ∧
      HasDerivAt (cdf (paretoMeasure δ α)) (α * δ ^ α * q1 ^ (-α - 1)) q1) ∧
    (0 < α * δ ^ α * q2 ^ (-α - 1) ∧
      HasDerivAt (cdf (paretoMeasure δ α)) (α * δ ^ α * q2 ^ (-α - 1)) q2) ∧
    (∃ r : ℝ, 0 < r ∧ Integrable (fun x ↦ |x| ^ r) (paretoMeasure δ α)) := by
  have hderiv {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) : let q := (paretoMeasure δ α).quantile u
      0 < α * δ ^ α * q ^ (-α - 1) ∧
        HasDerivAt (cdf (paretoMeasure δ α)) (α * δ ^ α * q ^ (-α - 1)) q := by
    intro q; have h1u0 : 0 < 1 - u := sub_pos.mpr hu.2
    have hrpow_gt1 : 1 < (1 - u) ^ (-1 / α) := by
      rw [show -1 / α = -(1 / α) by ring, Real.rpow_neg h1u0.le]
      exact (one_lt_inv₀ (Real.rpow_pos_of_pos h1u0 _)).mpr
        (Real.rpow_lt_one h1u0.le (sub_lt_self 1 hu.1) (one_div_pos.mpr hα))
    have hδ_lt_q : δ < q := by rw [show q = _ from quantile_paretoMeasure hδ hα hu]; nlinarith
    have hq_pos : 0 < q := hδ.trans hδ_lt_q
    refine ⟨by positivity, (((Real.hasDerivAt_rpow_const (x := q) (p := -α) (Or.inl hq_pos.ne')
      |>.const_mul (δ ^ α)).const_sub 1).congr_deriv (by ring)).congr_of_eventuallyEq ?_⟩
    filter_upwards [Ioi_mem_nhds hδ_lt_q] with y (hy : δ < y)
    have hy_pos : 0 < y := hδ.trans hy
    rw [cdf_paretoMeasure_eq hδ hα, ite_eq_right_iff.mpr fun h ↦ (not_lt.mpr hy.le h).elim,
      Real.div_rpow hδ.le hy_pos.le, div_eq_mul_inv, ← Real.rpow_neg hy_pos.le]
  have hs1 : (1 : ℝ) ≤ s := Nat.one_le_cast.mpr hs
  refine ⟨hderiv ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith)⟩,
    hderiv ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith)⟩,
    ⟨α / 2, half_pos hα, ((integrable_rpow_paretoMeasure_iff hδ hα (α / 2)).mpr
      (by linarith)).congr ?_⟩⟩
  filter_upwards [ae_paretoMeasure_mem_Ici δ α] with x hx using by
    rw [abs_of_nonneg (hδ.le.trans hx)]

/-- Asymptotic unbiasedness of the empirical left fence $L_{(s + 1) k - 1}(X, \frac{1}{s + 1})$
for i.i.d. `paretoMeasure δ α` random variables (`δ > 0`, `α > 0`, `1 ≤ s`). -/
theorem tendsto_integral_empiricalLeftFence_paretoMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℝ} {δ α : ℝ} (hδ : 0 < δ) (hα : 0 < α)
    {s : ℕ} (hs : 1 ≤ s) (hindep : iIndepFun X P)
    (hlaw : ∀ m, HasLaw (X m) (paretoMeasure δ α) P) :
    Tendsto (fun k : ℕ ↦
      ∫ ω, empiricalLeftFence (fun m ↦ X m ω) ((s + 1) * k - 1) (1 / ((s : ℝ) + 1)) ∂P)
      atTop (𝓝 (leftFence (paretoMeasure δ α) (1 / ((s : ℝ) + 1)))) := by
  let _ := isProbabilityMeasure_paretoMeasure hδ hα
  obtain ⟨⟨hc0, hc⟩, ⟨hd0, hd⟩, hmom⟩ := pareto_fence_conds hδ hα hs
  exact tendsto_integral_empiricalLeftFence hs hc0 hd0 hc hd hmom hindep hlaw

/-- Asymptotic unbiasedness of the empirical right fence $R_{(s + 1) k - 1}(X, \frac{1}{s + 1})$
for i.i.d. `paretoMeasure δ α` random variables (`δ > 0`, `α > 0`, `1 ≤ s`). -/
theorem tendsto_integral_empiricalRightFence_paretoMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℝ} {δ α : ℝ} (hδ : 0 < δ) (hα : 0 < α)
    {s : ℕ} (hs : 1 ≤ s) (hindep : iIndepFun X P)
    (hlaw : ∀ m, HasLaw (X m) (paretoMeasure δ α) P) :
    Tendsto (fun k : ℕ ↦
      ∫ ω, empiricalRightFence (fun m ↦ X m ω) ((s + 1) * k - 1) (1 / ((s : ℝ) + 1)) ∂P)
      atTop (𝓝 (rightFence (paretoMeasure δ α) (1 / ((s : ℝ) + 1)))) := by
  let _ := isProbabilityMeasure_paretoMeasure hδ hα
  obtain ⟨⟨hc0, hc⟩, ⟨hd0, hd⟩, hmom⟩ := pareto_fence_conds hδ hα hs
  exact tendsto_integral_empiricalRightFence hs hc0 hd0 hc hd hmom hindep hlaw

end OrderStatisticMomentsAndPareto
end Papers.arxiv_1902_03810
