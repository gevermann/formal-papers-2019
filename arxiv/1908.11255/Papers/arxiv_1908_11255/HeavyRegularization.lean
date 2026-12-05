module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vishesh Jain, "Quantitative invertibility of random matrices: a combinatorial perspective",
arXiv:1908.11255v3 (2021-09-03), https://arxiv.org/abs/1908.11255, published in Discrete Analysis
2021:10 (doi:10.19086/da.27994, published 2021-09-06). Original paper copyright (c) 2019-2021
Vishesh Jain, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_1908_11255.Defs
public import Papers.arxiv_1908_11255.FourierAntiConc
public import Papers.arxiv_1908_11255.PermConcentration

import PaperLib.Probability.Concentration.MultiplicativeChernoff
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Perm
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Heavy-Tailed Row Regularization and Conditioned Lévy Concentration

Good-row events, conditioned Lévy concentration of `ℓ_∞`-close complex vectors via symmetric-group
exchangeability, Chernoff row regularization for i.i.d. centered unit-variance complex random
matrices, conditional row independence on exact good-row index sets, and Frobenius/operator norm
Markov tail bounds for Vishesh Jain, *Quantitative invertibility of random matrices: a
combinatorial perspective* (`arXiv:1908.11255v3`), under standard Lean axioms.

## Main declarations

* `goodVecSet`, `goodRowEvent`, `measureReal_compl_goodRowEvent_le`, `measureReal_goodRowEvent_ge`:
  the good-row vector set `𝒢_ε` (`∑ ‖w_i‖² ≤ n^{1+2ε}` and `‖∑ w_i‖ ≤ n^{1/2+ε}`) and second-moment
  Markov tail bounds (`P(𝒢_εᶜ) ≤ 2 n^{-2ε}`).
* `condGoodLevyConc`, `vecLevyConc_cond_goodRowEvent_eq_condGoodLevyConc`,
  `vecLevyConc_cond_goodRowEvent_add_ge_sub`, `condGoodLevyConc_add_ge_sub`,
  `condGoodLevyConc_ge_of_norm_sub_le`:
  conditioned Lévy concentration `ρ_{r, ξ | 𝒢_ε}` and `ℓ_∞`-approximation inequality via uniform
  permutation concentration.
* `goodRowsFinset`, `regRowsEvent`, `regRowsExactEvent`, `measureReal_compl_regRowsEvent_le`,
  `iIndepFun_rows_cond_regRowsExactEvent`, `indepFun_row_rest_cond_regRowsExactEvent`,
  `vecLevyConc_row_cond_regRowsExactEvent_eq`:
  matrix row regularization event `ℛ_ε`, Chernoff bound `P(ℛ_εᶜ) ≤ 2 exp(-n^{1-ε}/4)`, and
  conditional row mutual independence and law characterization on `ℛ_{ε, I}`.
* `l2_opNorm_sq_le_sum_norm_sq`, `measureReal_opNorm_ge_le_inv`, `opNormBoundEvent`,
  `measureReal_compl_opNormBoundEvent_le`:
  Frobenius upper bound on spectral operator norm and Markov tail bound `P(‖N‖ ≥ √L n) ≤ L⁻¹`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:1908.11255v3`):
- Proposition 4.1: `goodVecSet`, `goodRowEvent`,
  `measureReal_compl_goodRowEvent_le`, `measureReal_goodRowEvent_ge`, `condGoodLevyConc`,
  `vecLevyConc_cond_goodRowEvent_add_ge_sub`, `condGoodLevyConc_add_ge_sub`,
  `condGoodLevyConc_ge_of_norm_sub_le`.
- Lemma 4.5: `goodRowsFinset`, `regRowsEvent`, `regRowsExactEvent`,
  `measureReal_compl_regRowsEvent_le`, `iIndepFun_rows_cond_regRowsExactEvent`,
  `indepFun_row_rest_cond_regRowsExactEvent`, `vecLevyConc_row_cond_regRowsExactEvent_eq`.
- Lemma 4.6: `l2_opNorm_sq_le_sum_norm_sq`,
  `measureReal_opNorm_ge_le_inv_of_unitSecondMoment`, `measureReal_opNorm_ge_le_inv`,
  `opNormBoundEvent`, `measureReal_compl_opNormBoundEvent_le`.

-/

public section
noncomputable section

open Finset Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_1908_11255

open ProbabilityTheory

/-! ### 1. Good-Row Event `𝒢_ε` and Second-Moment Markov Bounds -/

section GoodRowEvent

private lemma integrable_sum_aux {Ω ι E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {P : Measure Ω} (s : Finset ι) {f : ι → Ω → E} (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    have hcons : (fun ω ↦ ∑ i ∈ Finset.cons a s ha, f i ω) =
        fun ω ↦ f a ω + ∑ i ∈ s, f i ω := funext fun _ ↦ Finset.sum_cons _
    rw [hcons]
    exact (hf a (mem_cons_self a s)).add (ih fun i hi ↦ hf i (mem_cons_of_mem hi))

private lemma integral_sum_aux {Ω ι E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {P : Measure Ω} (s : Finset ι) {f : ι → Ω → E}
    (hf : ∀ i ∈ s, Integrable (f i) P) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂P = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    have hrest := integrable_sum_aux s fun i hi ↦ hf i (mem_cons_of_mem hi)
    have hcons : (fun ω ↦ ∑ i ∈ Finset.cons a s ha, f i ω) =
        fun ω ↦ f a ω + ∑ i ∈ s, f i ω := funext fun _ ↦ Finset.sum_cons _
    rw [hcons, Finset.sum_cons, integral_add (hf a (mem_cons_self a s)) hrest,
      ih fun i hi ↦ hf i (mem_cons_of_mem hi)]

private lemma cast_pos_of_rpow_ge {n : ℕ} {e c : ℝ} (he : 0 < e) (hc : 0 < c)
    (h : c ≤ (n : ℝ) ^ e) : (0 : ℝ) < (n : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Nat.cast_zero, Real.zero_rpow he.ne'] at h
    linarith
  · exact Nat.cast_pos.mpr hn

/-- The deterministic good-row vector set in `ℂ^n` at exponent `ε`: vectors `w : Fin n → ℂ`
satisfying `∑ i, ‖w i‖² ≤ n^{1 + 2ε}` and `‖∑ i, w i‖ ≤ n^{1/2 + ε}`. -/
def goodVecSet (n : ℕ) (ε : ℝ) : Set (Fin n → ℂ) :=
  {w : Fin n → ℂ |
    (∑ i : Fin n, ‖w i‖ ^ 2) ≤ (n : ℝ) ^ (1 + 2 * ε) ∧
    ‖∑ i : Fin n, w i‖ ≤ (n : ℝ) ^ ((1 : ℝ) / 2 + ε)}

/-- Definitional expansion of `goodVecSet`. -/
theorem goodVecSet_def (n : ℕ) (ε : ℝ) :
    goodVecSet n ε =
      {w : Fin n → ℂ |
        (∑ i : Fin n, ‖w i‖ ^ 2) ≤ (n : ℝ) ^ (1 + 2 * ε) ∧
        ‖∑ i : Fin n, w i‖ ≤ (n : ℝ) ^ ((1 : ℝ) / 2 + ε)} := by rfl

@[simp, grind =]
theorem mem_goodVecSet {n : ℕ} {ε : ℝ} {w : Fin n → ℂ} :
    w ∈ goodVecSet n ε ↔
      (∑ i : Fin n, ‖w i‖ ^ 2) ≤ (n : ℝ) ^ (1 + 2 * ε) ∧
      ‖∑ i : Fin n, w i‖ ≤ (n : ℝ) ^ ((1 : ℝ) / 2 + ε) :=
  Iff.rfl

/-- `goodVecSet n ε` is Borel measurable in `Fin n → ℂ`. -/
theorem measurableSet_goodVecSet (n : ℕ) (ε : ℝ) : MeasurableSet (goodVecSet n ε) := by
  have h1 : MeasurableSet {w : Fin n → ℂ | (∑ i : Fin n, ‖w i‖ ^ 2) ≤ (n : ℝ) ^ (1 + 2 * ε)} :=
    (isClosed_le (by fun_prop) continuous_const).measurableSet
  have h2 : MeasurableSet {w : Fin n → ℂ | ‖∑ i : Fin n, w i‖ ≤ (n : ℝ) ^ ((1 : ℝ) / 2 + ε)} :=
    (isClosed_le (by fun_prop) continuous_const).measurableSet
  exact h1.inter h2

/-- Membership in `goodVecSet n ε` is invariant under permuting coordinates. -/
theorem mem_goodVecSet_comp_perm {n : ℕ} {ε : ℝ} {w : Fin n → ℂ} (π : Equiv.Perm (Fin n)) :
    (fun i ↦ w (π i)) ∈ goodVecSet n ε ↔ w ∈ goodVecSet n ε := by
  simp only [mem_goodVecSet, Equiv.sum_comp π (fun i ↦ ‖w i‖ ^ 2), Equiv.sum_comp π w]

/-- Coordinate permutation leaves `goodVecSet n ε` invariant under preimage. -/
theorem preimage_comp_perm_goodVecSet (n : ℕ) (ε : ℝ) (π : Equiv.Perm (Fin n)) :
    (fun (w : Fin n → ℂ) i ↦ w (π i)) ⁻¹' goodVecSet n ε = goodVecSet n ε := by
  ext w; exact mem_goodVecSet_comp_perm π

/-- The good-row event `𝒢_ε` for a random complex vector `ξ : Fin n → Ω → ℂ`. -/
def goodRowEvent {Ω : Type*} {n : ℕ} (ξ : Fin n → Ω → ℂ) (ε : ℝ) : Set Ω :=
  {ω | (fun i ↦ ξ i ω) ∈ goodVecSet n ε}

/-- Definitional expansion of `goodRowEvent`. -/
theorem goodRowEvent_def {Ω : Type*} {n : ℕ} (ξ : Fin n → Ω → ℂ) (ε : ℝ) :
    goodRowEvent ξ ε = {ω | (fun i ↦ ξ i ω) ∈ goodVecSet n ε} := by rfl

@[simp, grind =]
theorem mem_goodRowEvent {Ω : Type*} {n : ℕ} {ξ : Fin n → Ω → ℂ} {ε : ℝ} {ω : Ω} :
    ω ∈ goodRowEvent ξ ε ↔
      (∑ i : Fin n, ‖ξ i ω‖ ^ 2) ≤ (n : ℝ) ^ (1 + 2 * ε) ∧
      ‖∑ i : Fin n, ξ i ω‖ ≤ (n : ℝ) ^ ((1 : ℝ) / 2 + ε) :=
  Iff.rfl

/-- `goodRowEvent ξ ε` is measurable whenever all coordinates `ξ i` are measurable. -/
theorem measurableSet_goodRowEvent {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {ξ : Fin n → Ω → ℂ} (hmeas : ∀ i, Measurable (ξ i)) (ε : ℝ) :
    MeasurableSet (goodRowEvent ξ ε) :=
  (measurableSet_goodVecSet n ε).preimage (measurable_pi_iff.mpr hmeas)

private lemma integrable_coord_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure ℂ} (hμ : IsCenteredUnitVarComplexLaw μ) {X : Ω → ℂ} (hX : Measurable X)
    (hlaw : HasLaw X μ P) :
    Integrable X P ∧ Integrable (fun ω ↦ ‖X ω‖ ^ 2) P ∧
      (∫ ω, X ω ∂P = 0) ∧ (∫ ω, ‖X ω‖ ^ 2 ∂P = 1) := by
  rcases (isCenteredUnitVarComplexLaw_def μ).mp hμ with ⟨hprob_μ, hint2_μ, hmean_μ, hvar_μ⟩
  have hint_id : Integrable (fun z : ℂ ↦ z) μ := by
    refine Integrable.mono' (g := fun z : ℂ ↦ 1 + ‖z‖ ^ 2) ((integrable_const 1).add hint2_μ)
      aestronglyMeasurable_id (Filter.Eventually.of_forall fun z ↦ ?_)
    nlinarith [sq_nonneg (‖z‖ - 1), norm_nonneg z]
  have hintX : Integrable X P := by
    have hmap : Integrable (fun z : ℂ ↦ z) (P.map X) := by rwa [hlaw.map_eq]
    exact (integrable_map_measure hmap.aestronglyMeasurable hX.aemeasurable).mp hmap
  have hintX2 : Integrable (fun ω ↦ ‖X ω‖ ^ 2) P := by
    have hmap : Integrable (fun z : ℂ ↦ ‖z‖ ^ 2) (P.map X) := by rwa [hlaw.map_eq]
    exact (integrable_map_measure hmap.aestronglyMeasurable hX.aemeasurable).mp hmap
  have hmean : ∫ ω, X ω ∂P = 0 := by
    have hae : AEStronglyMeasurable (fun z : ℂ ↦ z) (P.map X) := by
      rw [hlaw.map_eq]; exact hint_id.aestronglyMeasurable
    rw [← integral_map hX.aemeasurable hae, hlaw.map_eq, hmean_μ]
  have hvar : ∫ ω, ‖X ω‖ ^ 2 ∂P = 1 := by
    have hae : AEStronglyMeasurable (fun z : ℂ ↦ ‖z‖ ^ 2) (P.map X) := by
      rw [hlaw.map_eq]; exact hint2_μ.aestronglyMeasurable
    rw [← integral_map hX.aemeasurable hae, hlaw.map_eq, hvar_μ]
  exact ⟨hintX, hintX2, hmean, hvar⟩

/-- Expected squared Euclidean norm of a vector of `n` centered unit-variance complex coordinates
equals `n`. -/
theorem integral_sum_norm_sq_eq_natCast {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure ℂ} (hμ : IsCenteredUnitVarComplexLaw μ) {n : ℕ} {ξ : Fin n → Ω → ℂ}
    (hmeas : ∀ i, Measurable (ξ i)) (hlaw : ∀ i, HasLaw (ξ i) μ P) :
    ∫ ω, (∑ i : Fin n, ‖ξ i ω‖ ^ 2) ∂P = (n : ℝ) := by
  have hcoord := fun i ↦ integrable_coord_of_hasLaw hμ (hmeas i) (hlaw i)
  rw [integral_sum_aux Finset.univ fun i _ ↦ (hcoord i).2.1]
  simp_rw [(hcoord _).2.2.2]
  simp

/-- Expected squared norm of the sum of `n` independent centered unit-variance complex random
variables equals `n`. -/
theorem integral_norm_sum_sq_eq_natCast {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure ℂ} (hμ : IsCenteredUnitVarComplexLaw μ) {n : ℕ}
    {ξ : Fin n → Ω → ℂ} (hmeas : ∀ i, Measurable (ξ i)) (hind : iIndepFun ξ P)
    (hlaw : ∀ i, HasLaw (ξ i) μ P) :
    ∫ ω, ‖∑ i : Fin n, ξ i ω‖ ^ 2 ∂P = (n : ℝ) := by
  have hcoord := fun i ↦ integrable_coord_of_hasLaw hμ (hmeas i) (hlaw i)
  have hre_int : ∀ i, Integrable (fun ω ↦ (ξ i ω).re) P :=
    fun i ↦ Complex.reCLM.integrable_comp (hcoord i).1
  have him_int : ∀ i, Integrable (fun ω ↦ (ξ i ω).im) P :=
    fun i ↦ Complex.imCLM.integrable_comp (hcoord i).1
  have hre_zero : ∀ i, ∫ ω, (ξ i ω).re ∂P = 0 := fun i ↦ by
    simpa [(hcoord i).2.2.1] using Complex.reCLM.integral_comp_comm (hcoord i).1
  have him_zero : ∀ i, ∫ ω, (ξ i ω).im ∂P = 0 := fun i ↦ by
    simpa [(hcoord i).2.2.1] using Complex.imCLM.integral_comp_comm (hcoord i).1
  have hexpand : ∀ ω : Ω, ‖∑ i : Fin n, ξ i ω‖ ^ 2 =
      ∑ i : Fin n, ∑ j : Fin n, ((ξ i ω).re * (ξ j ω).re + (ξ i ω).im * (ξ j ω).im) := fun ω ↦ by
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.re_sum, Complex.im_sum,
      Finset.sum_mul_sum, Finset.sum_mul_sum]
    simp_rw [← Finset.sum_add_distrib]
  simp_rw [hexpand]
  have hpair_int : ∀ i j : Fin n,
      Integrable (fun ω ↦ (ξ i ω).re * (ξ j ω).re + (ξ i ω).im * (ξ j ω).im) P := fun i j ↦ by
    by_cases hij : i = j
    · subst hij
      have heq : (fun ω ↦ (ξ i ω).re * (ξ i ω).re + (ξ i ω).im * (ξ i ω).im) =
          fun ω ↦ ‖ξ i ω‖ ^ 2 := funext fun ω ↦ by rw [Complex.sq_norm, Complex.normSq_apply]
      rw [heq]; exact (hcoord i).2.1
    · have hind_re : IndepFun (fun ω ↦ (ξ i ω).re) (fun ω ↦ (ξ j ω).re) P :=
        (hind.indepFun hij).comp Complex.measurable_re Complex.measurable_re
      have hind_im : IndepFun (fun ω ↦ (ξ i ω).im) (fun ω ↦ (ξ j ω).im) P :=
        (hind.indepFun hij).comp Complex.measurable_im Complex.measurable_im
      exact (hind_re.integrable_mul (hre_int i) (hre_int j)).add
        (hind_im.integrable_mul (him_int i) (him_int j))
  rw [integral_sum_aux Finset.univ fun i _ ↦ integrable_sum_aux Finset.univ fun j _ ↦ hpair_int i j]
  have hinner : ∀ i : Fin n,
      ∫ ω, (∑ j : Fin n, ((ξ i ω).re * (ξ j ω).re + (ξ i ω).im * (ξ j ω).im)) ∂P = 1 := fun i ↦ by
    rw [integral_sum_aux Finset.univ fun j _ ↦ hpair_int i j]
    have hterm : ∀ j : Fin n,
        ∫ ω, ((ξ i ω).re * (ξ j ω).re + (ξ i ω).im * (ξ j ω).im) ∂P =
          if i = j then 1 else 0 := fun j ↦ by
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte]
        have heq : (fun ω ↦ (ξ i ω).re * (ξ i ω).re + (ξ i ω).im * (ξ i ω).im) =
            fun ω ↦ ‖ξ i ω‖ ^ 2 := funext fun ω ↦ by rw [Complex.sq_norm, Complex.normSq_apply]
        rw [heq]; exact (hcoord i).2.2.2
      · simp only [hij, ↓reduceIte]
        have hind_re : IndepFun (fun ω ↦ (ξ i ω).re) (fun ω ↦ (ξ j ω).re) P :=
          (hind.indepFun hij).comp Complex.measurable_re Complex.measurable_re
        have hind_im : IndepFun (fun ω ↦ (ξ i ω).im) (fun ω ↦ (ξ j ω).im) P :=
          (hind.indepFun hij).comp Complex.measurable_im Complex.measurable_im
        have hmul_re := hind_re.integral_mul_eq_mul_integral
          (hre_int i).aestronglyMeasurable (hre_int j).aestronglyMeasurable
        have hmul_im := hind_im.integral_mul_eq_mul_integral
          (him_int i).aestronglyMeasurable (him_int j).aestronglyMeasurable
        change ∫ ω, (((fun ω ↦ (ξ i ω).re) * (fun ω ↦ (ξ j ω).re)) ω +
            ((fun ω ↦ (ξ i ω).im) * (fun ω ↦ (ξ j ω).im)) ω) ∂P = 0
        rw [integral_add (hind_re.integrable_mul (hre_int i) (hre_int j))
          (hind_im.integrable_mul (him_int i) (him_int j)),
          hmul_re, hmul_im, hre_zero i, him_zero i, zero_mul, zero_add, zero_mul]
    simp_rw [hterm]; simp
  simp_rw [hinner]; simp

private lemma markov_rpow_tail_of_integral_eq_natCast {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} (hn : n ≠ 0) {f : Ω → ℝ}
    (hf_nn : ∀ ω, 0 ≤ f ω) (hf_int : Integrable f P) (hf_exp : ∫ ω, f ω ∂P = (n : ℝ)) (ε : ℝ) :
    P.real {ω | (n : ℝ) ^ (1 + 2 * ε) ≤ f ω} ≤ (n : ℝ) ^ (-2 * ε) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hc_pos : 0 < (n : ℝ) ^ (1 + 2 * ε) := Real.rpow_pos_of_pos hn_pos _
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall hf_nn) hf_int
    ((n : ℝ) ^ (1 + 2 * ε))
  rw [hf_exp] at hmarkov
  have hpow : (n : ℝ) / (n : ℝ) ^ (1 + 2 * ε) = (n : ℝ) ^ (-2 * ε) := by
    calc (n : ℝ) / (n : ℝ) ^ (1 + 2 * ε)
        = (n : ℝ) ^ (1 : ℝ) / (n : ℝ) ^ (1 + 2 * ε) := by rw [Real.rpow_one]
      _ = (n : ℝ) ^ (1 - (1 + 2 * ε)) := (Real.rpow_sub hn_pos 1 (1 + 2 * ε)).symm
      _ = (n : ℝ) ^ (-2 * ε) := by ring_nf
  exact ((le_div_iff₀' hc_pos).mpr hmarkov).trans_eq hpow

/-- Markov upper bound on the upper tail of `∑ i, ‖ξ i‖²` beyond `n^{1 + 2ε}`. -/
theorem measureReal_sum_norm_sq_gt_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : Measure ℂ} (hμ : IsCenteredUnitVarComplexLaw μ) {n : ℕ}
    {ξ : Fin n → Ω → ℂ} (hmeas : ∀ i, Measurable (ξ i)) (hlaw : ∀ i, HasLaw (ξ i) μ P)
    {ε : ℝ} (hε : 0 < ε) :
    P.real {ω | (n : ℝ) ^ (1 + 2 * ε) < ∑ i : Fin n, ‖ξ i ω‖ ^ 2} ≤
      (n : ℝ) ^ (-2 * ε) := by
  rcases eq_or_ne n 0 with rfl | hn
  · have hempty : {ω : Ω | ((0 : ℕ) : ℝ) ^ (1 + 2 * ε) < ∑ i : Fin 0, ‖ξ i ω‖ ^ 2} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt, Nat.cast_zero,
        Finset.univ_eq_empty, Finset.sum_empty]
      rw [Real.zero_rpow (by linarith)]
    rw [hempty, measureReal_empty]; exact Real.rpow_nonneg (Nat.cast_nonneg 0) _
  · have hcoord := fun i ↦ integrable_coord_of_hasLaw hμ (hmeas i) (hlaw i)
    have hsub : {ω | (n : ℝ) ^ (1 + 2 * ε) < ∑ i : Fin n, ‖ξ i ω‖ ^ 2} ⊆
        {ω | (n : ℝ) ^ (1 + 2 * ε) ≤ ∑ i : Fin n, ‖ξ i ω‖ ^ 2} := fun _ hω ↦ by
      simp only [Set.mem_ofPred_eq] at hω ⊢; exact hω.le
    exact (measureReal_mono hsub).trans (markov_rpow_tail_of_integral_eq_natCast hn
      (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (integrable_sum_aux Finset.univ fun i _ ↦ (hcoord i).2.1)
      (integral_sum_norm_sq_eq_natCast hμ hmeas hlaw) ε)

/-- Markov upper bound on the upper tail of `‖∑ i, ξ i‖` beyond `n^{1/2 + ε}`. -/
theorem measureReal_norm_sum_gt_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : Measure ℂ} (hμ : IsCenteredUnitVarComplexLaw μ) {n : ℕ}
    {ξ : Fin n → Ω → ℂ} (hmeas : ∀ i, Measurable (ξ i)) (hind : iIndepFun ξ P)
    (hlaw : ∀ i, HasLaw (ξ i) μ P) {ε : ℝ} (hε : 0 < ε) :
    P.real {ω | (n : ℝ) ^ ((1 : ℝ) / 2 + ε) < ‖∑ i : Fin n, ξ i ω‖} ≤
      (n : ℝ) ^ (-2 * ε) := by
  rcases eq_or_ne n 0 with rfl | hn
  · have hempty : {ω : Ω | ((0 : ℕ) : ℝ) ^ ((1 : ℝ) / 2 + ε) < ‖∑ i : Fin 0, ξ i ω‖} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt, Nat.cast_zero,
        Finset.univ_eq_empty, Finset.sum_empty, norm_zero]
      rw [Real.zero_rpow (by linarith)]
    rw [hempty, measureReal_empty]; exact Real.rpow_nonneg (Nat.cast_nonneg 0) _
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hcoord := fun i ↦ integrable_coord_of_hasLaw hμ (hmeas i) (hlaw i)
    have hint_sum := integrable_sum_aux Finset.univ fun i _ ↦ (hcoord i).1
    have hint_sq : Integrable (fun ω ↦ ‖∑ i : Fin n, ξ i ω‖ ^ 2) P := by
      refine Integrable.mono' (g := fun ω ↦ (n : ℝ) * ∑ i : Fin n, ‖ξ i ω‖ ^ 2)
        ((integrable_sum_aux Finset.univ fun i _ ↦ (hcoord i).2.1).const_mul _)
        (hint_sum.norm.aestronglyMeasurable.pow 2) (Filter.Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      calc ‖∑ i : Fin n, ξ i ω‖ ^ 2
          ≤ (∑ i : Fin n, (1 : ℝ) * ‖ξ i ω‖) ^ 2 := by
            simpa using pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
        _ ≤ (∑ _i : Fin n, (1 : ℝ) ^ 2) * ∑ i : Fin n, ‖ξ i ω‖ ^ 2 :=
            Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
        _ = (n : ℝ) * ∑ i : Fin n, ‖ξ i ω‖ ^ 2 := by simp
    have hsub : {ω | (n : ℝ) ^ ((1 : ℝ) / 2 + ε) < ‖∑ i : Fin n, ξ i ω‖} ⊆
        {ω | (n : ℝ) ^ (1 + 2 * ε) ≤ ‖∑ i : Fin n, ξ i ω‖ ^ 2} := fun ω hω ↦ by
      simp only [Set.mem_ofPred_eq] at hω ⊢
      have hsq : ((n : ℝ) ^ ((1 : ℝ) / 2 + ε)) ^ 2 = (n : ℝ) ^ (1 + 2 * ε) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; congr 1; norm_num; ring
      rw [← hsq]
      exact pow_le_pow_left₀ (Real.rpow_nonneg hn_pos.le _) hω.le 2
    exact (measureReal_mono hsub).trans (markov_rpow_tail_of_integral_eq_natCast hn
      (fun _ ↦ sq_nonneg _) hint_sq (integral_norm_sum_sq_eq_natCast hμ hmeas hind hlaw) ε)

/-- Markov union bound on the bad-row complement event `(goodRowEvent ξ ε)ᶜ`:
`P.real (goodRowEvent ξ ε)ᶜ ≤ 2 * n^{-2ε}`. -/
theorem measureReal_compl_goodRowEvent_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : Measure ℂ} (hμ : IsCenteredUnitVarComplexLaw μ) {n : ℕ}
    {ξ : Fin n → Ω → ℂ} (hmeas : ∀ i, Measurable (ξ i)) (hind : iIndepFun ξ P)
    (hlaw : ∀ i, HasLaw (ξ i) μ P) {ε : ℝ} (hε : 0 < ε) :
    P.real (goodRowEvent ξ ε)ᶜ ≤ 2 * (n : ℝ) ^ (-2 * ε) := by
  have hsub : (goodRowEvent ξ ε)ᶜ ⊆
      {ω | (n : ℝ) ^ (1 + 2 * ε) < ∑ i : Fin n, ‖ξ i ω‖ ^ 2} ∪
      {ω | (n : ℝ) ^ ((1 : ℝ) / 2 + ε) < ‖∑ i : Fin n, ξ i ω‖} := fun ω hω ↦ by
    simp only [Set.mem_compl_iff, mem_goodRowEvent, not_and_or, not_le] at hω
    exact hω
  calc P.real (goodRowEvent ξ ε)ᶜ
      ≤ P.real {ω | (n : ℝ) ^ (1 + 2 * ε) < ∑ i : Fin n, ‖ξ i ω‖ ^ 2} +
          P.real {ω | (n : ℝ) ^ ((1 : ℝ) / 2 + ε) < ‖∑ i : Fin n, ξ i ω‖} :=
        (measureReal_mono hsub).trans (measureReal_union_le _ _)
    _ ≤ (n : ℝ) ^ (-2 * ε) + (n : ℝ) ^ (-2 * ε) :=
        add_le_add (measureReal_sum_norm_sq_gt_le hμ hmeas hlaw hε)
          (measureReal_norm_sum_gt_le hμ hmeas hind hlaw hε)
    _ = 2 * (n : ℝ) ^ (-2 * ε) := by ring

/-- Lower bound on the good-row probability: `1 - 2 * n^{-2ε} ≤ P.real (goodRowEvent ξ ε)`. -/
theorem measureReal_goodRowEvent_ge {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : Measure ℂ} (hμ : IsCenteredUnitVarComplexLaw μ) {n : ℕ}
    {ξ : Fin n → Ω → ℂ} (hmeas : ∀ i, Measurable (ξ i)) (hind : iIndepFun ξ P)
    (hlaw : ∀ i, HasLaw (ξ i) μ P) {ε : ℝ} (hε : 0 < ε) :
    1 - 2 * (n : ℝ) ^ (-2 * ε) ≤ P.real (goodRowEvent ξ ε) := by
  linarith [probReal_compl_eq_one_sub (μ := P) (measurableSet_goodRowEvent hmeas ε),
    measureReal_compl_goodRowEvent_le hμ hmeas hind hlaw hε]

/-- Product-measure upper bound on `(goodVecSet n ε)ᶜ` under `Measure.pi (fun _ : Fin n ↦ μ)`. -/
theorem measureReal_compl_goodVecSet_le {μ : Measure ℂ} (hμ : IsCenteredUnitVarComplexLaw μ)
    (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    (Measure.pi fun _ : Fin n ↦ μ).real (goodVecSet n ε)ᶜ ≤ 2 * (n : ℝ) ^ (-2 * ε) := by
  have : IsProbabilityMeasure μ := ((isCenteredUnitVarComplexLaw_def μ).mp hμ).1
  have hlaw : ∀ i : Fin n, HasLaw (fun ω : Fin n → ℂ ↦ ω i) μ
      (Measure.pi fun _ : Fin n ↦ μ) := fun i ↦
    { aemeasurable := (measurable_pi_apply i).aemeasurable
      map_eq := (measurePreserving_eval (fun _ : Fin n ↦ μ) i).map_eq }
  exact measureReal_compl_goodRowEvent_le hμ measurable_pi_apply
    (iIndepFun_pi fun _ ↦ aemeasurable_id) hlaw hε

/-- Product-measure lower bound on `goodVecSet n ε` under `Measure.pi (fun _ : Fin n ↦ μ)`. -/
theorem measureReal_goodVecSet_ge {μ : Measure ℂ} (hμ : IsCenteredUnitVarComplexLaw μ)
    (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    1 - 2 * (n : ℝ) ^ (-2 * ε) ≤ (Measure.pi fun _ : Fin n ↦ μ).real (goodVecSet n ε) := by
  have : IsProbabilityMeasure μ := ((isCenteredUnitVarComplexLaw_def μ).mp hμ).1
  linarith [probReal_compl_eq_one_sub (μ := Measure.pi fun _ : Fin n ↦ μ)
    (measurableSet_goodVecSet n ε), measureReal_compl_goodVecSet_le hμ n hε]

/-- Whenever `4 < n^{2ε}`, the good-row vector set has product measure strictly exceeding `1/2`. -/
theorem one_half_lt_measureReal_goodVecSet {μ : Measure ℂ} (hμ : IsCenteredUnitVarComplexLaw μ)
    {n : ℕ} {ε : ℝ} (hε : 0 < ε) (hn : 4 < (n : ℝ) ^ (2 * ε)) :
    (1 : ℝ) / 2 < (Measure.pi fun _ : Fin n ↦ μ).real (goodVecSet n ε) := by
  have hn0 := cast_pos_of_rpow_ge (by positivity) (by norm_num) hn.le
  have hinv : (n : ℝ) ^ (-2 * ε) < 1 / 4 := by
    rw [show -2 * ε = -(2 * ε) by ring, Real.rpow_neg hn0.le, show (1 : ℝ) / 4 = 4⁻¹ by norm_num]
    exact inv_strictAnti₀ (by norm_num) hn
  linarith [measureReal_goodVecSet_ge hμ n hε]

/-- Whenever `2 < n^{2ε}`, `goodRowEvent ξ ε` has nonzero probability. -/
theorem measure_goodRowEvent_ne_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : Measure ℂ} (hμ : IsCenteredUnitVarComplexLaw μ) {n : ℕ}
    {ξ : Fin n → Ω → ℂ} (hmeas : ∀ i, Measurable (ξ i)) (hind : iIndepFun ξ P)
    (hlaw : ∀ i, HasLaw (ξ i) μ P) {ε : ℝ} (hε : 0 < ε) (hn : 2 < (n : ℝ) ^ (2 * ε)) :
    P (goodRowEvent ξ ε) ≠ 0 := by
  have hn0 := cast_pos_of_rpow_ge (by positivity) (by norm_num) hn.le
  have hinv : (n : ℝ) ^ (-2 * ε) < 1 / 2 := by
    rw [show -2 * ε = -(2 * ε) by ring, Real.rpow_neg hn0.le, show (1 : ℝ) / 2 = 2⁻¹ by norm_num]
    exact inv_strictAnti₀ (by norm_num) hn
  have hpos : 0 < P.real (goodRowEvent ξ ε) := by
    linarith [measureReal_goodRowEvent_ge hμ hmeas hind hlaw hε]
  intro h0; simp [measureReal_def, h0] at hpos

end GoodRowEvent

/-! ### 2. Conditioned Lévy Concentration and `ℓ_∞`-Close Vectors -/

section ConditionedLevyConcentration

private lemma map_cond_preimage {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : Measure Ω) {f : Ω → Ω'} (hf : Measurable f) {s : Set Ω'} (hs : MeasurableSet s) :
    (μ[|f ⁻¹' s]).map f = (μ.map f)[|s] := by
  ext t ht
  rw [Measure.map_apply hf ht, cond_apply (hs.preimage hf), cond_apply hs,
    Measure.map_apply hf hs, ← Set.preimage_inter, Measure.map_apply hf (hs.inter ht)]

private lemma vecLevyConc_map_eq {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (v : Fin n → ℂ)
    {Φ : Ω → Fin n → ℂ} (hΦ : Measurable Φ) (Q : Measure Ω) (r : ℝ) :
    vecLevyConc v (fun i ω ↦ Φ ω i) Q r = vecLevyConc v (fun i w ↦ w i) (Q.map Φ) r := by
  rw [vecLevyConc_def, vecLevyConc_def, complexLevyConc_def, complexLevyConc_def]
  congr 1; funext x
  let S : Set (Fin n → ℂ) := {w | ‖∑ i, v i * w i - x‖ ≤ r}
  have hS : MeasurableSet S := (isClosed_le (by fun_prop) continuous_const).measurableSet
  have hpre : {ω | ‖∑ i, v i * Φ ω i - x‖ ≤ r} = Φ ⁻¹' S := rfl
  rw [measureReal_def, measureReal_def, hpre, Measure.map_apply hΦ hS]

private lemma vecLevyConc_le_one_of_zero_or_prob {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (v : Fin n → ℂ) (ξ : Fin n → Ω → ℂ) (Q : Measure Ω) [IsZeroOrProbabilityMeasure Q]
    (r : ℝ) : vecLevyConc v ξ Q r ≤ 1 := by
  rcases eq_zero_or_isProbabilityMeasure Q with rfl | hprob
  · rw [vecLevyConc_def, complexLevyConc_def]; exact ciSup_le fun _ ↦ by simp
  · exact vecLevyConc_le_one v ξ Q r

/-- Law-level conditioned Lévy concentration `ρ_{r, ξ | 𝒢_ε}(v)` with respect to the product
measure `Measure.pi (fun _ : Fin n ↦ μ)` conditioned on `goodVecSet n ε`. -/
def condGoodLevyConc {n : ℕ} (v : Fin n → ℂ) (μ : Measure ℂ) (ε r : ℝ) : ℝ :=
  vecLevyConc v (fun j ω ↦ ω j) ((Measure.pi fun _ : Fin n ↦ μ)[|goodVecSet n ε]) r

/-- Definitional expansion of `condGoodLevyConc`. -/
theorem condGoodLevyConc_def {n : ℕ} (v : Fin n → ℂ) (μ : Measure ℂ) (ε r : ℝ) :
    condGoodLevyConc v μ ε r =
      vecLevyConc v (fun j ω ↦ ω j) ((Measure.pi fun _ : Fin n ↦ μ)[|goodVecSet n ε]) r := by rfl

/-- `condGoodLevyConc v μ ε r` is always nonnegative. -/
theorem condGoodLevyConc_nonneg {n : ℕ} (v : Fin n → ℂ) (μ : Measure ℂ) (ε r : ℝ) :
    0 ≤ condGoodLevyConc v μ ε r :=
  vecLevyConc_nonneg _ _ _ _

/-- `condGoodLevyConc v μ ε r ≤ 1` for every measure `μ`. -/
theorem condGoodLevyConc_le_one {n : ℕ} (v : Fin n → ℂ) (μ : Measure ℂ) (ε r : ℝ) :
    condGoodLevyConc v μ ε r ≤ 1 :=
  vecLevyConc_le_one_of_zero_or_prob _ _ _ _

/-- `condGoodLevyConc v μ ε r` is monotone in the radius `r`. -/
theorem condGoodLevyConc_mono {n : ℕ} (v : Fin n → ℂ) (μ : Measure ℂ) (ε : ℝ)
    {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    condGoodLevyConc v μ ε r₁ ≤ condGoodLevyConc v μ ε r₂ :=
  vecLevyConc_mono _ _ _ hr

/-- Nonzero complex scaling rescales the radius of `condGoodLevyConc` by `‖c‖⁻¹`. -/
theorem condGoodLevyConc_smul {n : ℕ} (v : Fin n → ℂ) (μ : Measure ℂ) {c : ℂ} (hc : c ≠ 0)
    (ε r : ℝ) :
    condGoodLevyConc (c • v) μ ε r = condGoodLevyConc v μ ε (r / ‖c‖) :=
  vecLevyConc_smul _ _ _ hc r

/-- Covering inequality for `condGoodLevyConc`: for `0 < r ≤ R`,
`condGoodLevyConc v μ ε R ≤ 16 * (R / r)^2 * condGoodLevyConc v μ ε r`. -/
theorem condGoodLevyConc_le_sixteen_mul_sq {n : ℕ} (v : Fin n → ℂ) (μ : Measure ℂ) (ε : ℝ)
    {R r : ℝ} (hRr : r ≤ R) (hr : 0 < r) :
    condGoodLevyConc v μ ε R ≤ 16 * (R / r) ^ 2 * condGoodLevyConc v μ ε r :=
  vecLevyConc_le_sixteen_mul_sq _ _ _ hRr hr

/-- Fine covering inequality for `condGoodLevyConc`: for `R : ℝ` and `0 < r`,
`condGoodLevyConc v μ ε R ≤ (⌈2 * R / r⌉ + 1)^2 * condGoodLevyConc v μ ε r`. -/
theorem condGoodLevyConc_le_ceil_sq_mul {n : ℕ} (v : Fin n → ℂ) (μ : Measure ℂ) (ε R : ℝ)
    {r : ℝ} (hr : 0 < r) :
    condGoodLevyConc v μ ε R ≤
      ((Nat.ceil (2 * R / r) + 1 : ℕ) : ℝ) ^ 2 * condGoodLevyConc v μ ε r := by
  rw [condGoodLevyConc_def, condGoodLevyConc_def, vecLevyConc_def, vecLevyConc_def]
  exact complexLevyConc_le_ceil_sq_mul _ _ R hr

/-- Conditioning comparison between `condGoodLevyConc` and `lawLevyConc`:
`(Measure.pi ...).real (goodVecSet n ε) * condGoodLevyConc v μ ε r ≤ lawLevyConc v μ r`. -/
theorem measureReal_goodVecSet_mul_condGoodLevyConc_le_lawLevyConc {n : ℕ} (v : Fin n → ℂ)
    (μ : Measure ℂ) [IsProbabilityMeasure μ] (ε r : ℝ) :
    (Measure.pi fun _ : Fin n ↦ μ).real (goodVecSet n ε) * condGoodLevyConc v μ ε r ≤
      lawLevyConc v μ r := by
  rw [condGoodLevyConc_def, lawLevyConc_def, ← vecLevyConc_def]
  exact vecLevyConc_ge_cond_mul v (fun j ω ↦ ω j) (Measure.pi fun _ : Fin n ↦ μ)
    (goodVecSet n ε) r

/-- Whenever `4 ≤ n^{2ε}`, `condGoodLevyConc v μ ε r ≤ 2 * lawLevyConc v μ r`. -/
theorem condGoodLevyConc_le_two_mul_lawLevyConc {n : ℕ} (v : Fin n → ℂ) {μ : Measure ℂ}
    (hμ : IsCenteredUnitVarComplexLaw μ) {ε : ℝ} (hε : 0 < ε) (hn : 4 ≤ (n : ℝ) ^ (2 * ε))
    (r : ℝ) :
    condGoodLevyConc v μ ε r ≤ 2 * lawLevyConc v μ r := by
  have : IsProbabilityMeasure μ := ((isCenteredUnitVarComplexLaw_def μ).mp hμ).1
  have hn0 := cast_pos_of_rpow_ge (by positivity) (by norm_num) hn
  have hinv : (n : ℝ) ^ (-2 * ε) ≤ 1 / 4 := by
    rw [show -2 * ε = -(2 * ε) by ring, Real.rpow_neg hn0.le, one_div]
    exact inv_anti₀ (by norm_num) hn
  have hge : (1 : ℝ) / 2 ≤ (Measure.pi fun _ : Fin n ↦ μ).real (goodVecSet n ε) := by
    linarith [measureReal_goodVecSet_ge hμ n hε]
  have hmul := mul_le_mul_of_nonneg_right hge (condGoodLevyConc_nonneg v μ ε r)
  linarith [measureReal_goodVecSet_mul_condGoodLevyConc_le_lawLevyConc v μ ε r]

/-- For any random vector `ξ` with mutually independent coordinates of law `μ`, the Lévy
concentration of `ξ` conditioned on `goodRowEvent ξ ε` equals `condGoodLevyConc v μ ε r`. -/
theorem vecLevyConc_cond_goodRowEvent_eq_condGoodLevyConc {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} (v : Fin n → ℂ) {ξ : Fin n → Ω → ℂ}
    {μ : Measure ℂ} (hmeas : ∀ i, Measurable (ξ i)) (hind : iIndepFun ξ P)
    (hlaw : ∀ i, HasLaw (ξ i) μ P) (ε r : ℝ) :
    vecLevyConc v ξ (P[|goodRowEvent ξ ε]) r = condGoodLevyConc v μ ε r := by
  let Φ : Ω → Fin n → ℂ := fun ω i ↦ ξ i ω
  have hΦ : Measurable Φ := measurable_pi_iff.mpr hmeas
  have hmap : P.map Φ = Measure.pi fun _ : Fin n ↦ μ := by
    rw [hind.map_fun_eq_pi_map fun i ↦ (hmeas i).aemeasurable]
    congr 1; funext i; exact (hlaw i).map_eq
  rw [vecLevyConc_map_eq v hΦ (P[|goodRowEvent ξ ε]) r,
    show goodRowEvent ξ ε = Φ ⁻¹' goodVecSet n ε from rfl,
    map_cond_preimage P hΦ (measurableSet_goodVecSet n ε), hmap, condGoodLevyConc_def]

private lemma perm_linearForm_swapped_tail_le_sixteen {n : ℕ} (v w : Fin n → ℂ)
    (hv : v ≠ 0) (hw : w ≠ 0) {t : ℝ} (ht : ‖∑ j : Fin n, w j‖ ≤ t) :
    (#(Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
        2 * t * ‖v‖ ≤ ‖∑ i : Fin n, v i * w (π i)‖) : ℝ) / (Nat.factorial n : ℝ) ≤
      4 * Real.exp (-t ^ 2 / (16 * ∑ j : Fin n, ‖w j‖ ^ 2)) := by
  classical
  have hcard :
      #(Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
          2 * t * ‖v‖ ≤ ‖∑ i : Fin n, v i * w (π i)‖) =
      #(Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
          2 * t * ‖v‖ ≤ ‖permLinearForm v w π‖) := by
    refine Finset.card_bij (fun π _ ↦ π⁻¹) (fun π hπ ↦ ?_) (fun _ _ _ _ h ↦ inv_injective h)
      fun σ hσ ↦ ⟨σ⁻¹, ?_, inv_inv σ⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
      rwa [permLinearForm_symm] at hπ
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      rwa [permLinearForm_symm, inv_inv]
  rw [hcard]
  exact perm_linearForm_tail_le_sixteen v w hv hw ht

private lemma map_perm_pi_eq {n : ℕ} (μ : Measure ℂ) [IsProbabilityMeasure μ]
    (π : Equiv.Perm (Fin n)) :
    (Measure.pi fun _ : Fin n ↦ μ).map (fun (w : Fin n → ℂ) i ↦ w (π i)) =
      Measure.pi fun _ : Fin n ↦ μ := by
  have hmeas : Measurable (fun (w : Fin n → ℂ) i ↦ w (π i)) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (π i)
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  have hpre : (fun (w : Fin n → ℂ) i ↦ w (π i)) ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun j : Fin n ↦ s (π⁻¹ j)) := by
    ext w; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies]
    exact ⟨fun h j ↦ by simpa using h (π⁻¹ j), fun h i ↦ by simpa using h (π i)⟩
  rw [hpre, Measure.pi_pi]
  exact Equiv.prod_comp π⁻¹ (fun i ↦ μ (s i))

private lemma cond_goodVecSet_norm_sum_ge_le {n : ℕ} (hn : 1 ≤ n) (μ : Measure ℂ)
    [IsProbabilityMeasure μ] (ε : ℝ) {d : Fin n → ℂ} (hd : d ≠ 0) {t : ℝ}
    (ht : (n : ℝ) ^ ((1 : ℝ) / 2 + ε) ≤ t) :
    ((Measure.pi fun _ : Fin n ↦ μ)[|goodVecSet n ε]).real
        {w : Fin n → ℂ | 2 * t * ‖d‖ ≤ ‖∑ i : Fin n, d i * w i‖} ≤
      4 * Real.exp (-t ^ 2 / (64 * (n : ℝ) ^ (1 + 2 * ε))) := by
  classical
  let ν : Measure (Fin n → ℂ) := Measure.pi fun _ : Fin n ↦ μ
  let G : Set (Fin n → ℂ) := goodVecSet n ε
  let B : ℝ := 4 * Real.exp (-t ^ 2 / (64 * (n : ℝ) ^ (1 + 2 * ε)))
  by_cases hG0 : ν G = 0
  · rw [cond_eq_zero_of_meas_eq_zero hG0, measureReal_zero]; positivity
  · have hG_meas : MeasurableSet G := measurableSet_goodVecSet n ε
    let S : Set (Fin n → ℂ) := {w | 2 * t * ‖d‖ ≤ ‖∑ i : Fin n, d i * w i‖}
    have hE_meas : MeasurableSet (G ∩ S) :=
      hG_meas.inter (isClosed_le continuous_const (by fun_prop)).measurableSet
    let T : Equiv.Perm (Fin n) → (Fin n → ℂ) → (Fin n → ℂ) := fun π w i ↦ w (π i)
    have hT_meas : ∀ π, Measurable (T π) :=
      fun π ↦ measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (π i)
    have hν_inv : ∀ π, ν.real (T π ⁻¹' (G ∩ S)) = ν.real (G ∩ S) := fun π ↦ by
      rw [measureReal_def, measureReal_def, ← Measure.map_apply (hT_meas π) hE_meas,
        map_perm_pi_eq μ π]
    have hind_int : ∀ π, Integrable ((T π ⁻¹' (G ∩ S)).indicator (fun _ ↦ (1 : ℝ))) ν :=
      fun π ↦ (integrable_const (1 : ℝ)).indicator (hE_meas.preimage (hT_meas π))
    have hG_int : Integrable (G.indicator (fun _ ↦ (Nat.factorial n : ℝ) * B)) ν :=
      (integrable_const _).indicator hG_meas
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have ht_pos : 0 < t := (Real.rpow_pos_of_pos hn_pos _).trans_le ht
    have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd
    have hfac_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    have hpt : ∀ w : Fin n → ℂ,
        (∑ π : Equiv.Perm (Fin n), (T π ⁻¹' (G ∩ S)).indicator (fun _ ↦ (1 : ℝ)) w) ≤
          G.indicator (fun _ ↦ (Nat.factorial n : ℝ) * B) w := fun w ↦ by
      by_cases hwG : w ∈ G
      · rw [Set.indicator_of_mem hwG]
        have hsum_eq :
            (∑ π : Equiv.Perm (Fin n), (T π ⁻¹' (G ∩ S)).indicator (fun _ ↦ (1 : ℝ)) w) =
              (#(Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
                2 * t * ‖d‖ ≤ ‖∑ i : Fin n, d i * w (π i)‖) : ℝ) := by
          rw [Finset.card_filter, Nat.cast_sum]
          refine Finset.sum_congr rfl fun π _ ↦ ?_
          by_cases hp : 2 * t * ‖d‖ ≤ ‖∑ i : Fin n, d i * w (π i)‖
          · have hm : w ∈ T π ⁻¹' (G ∩ S) := ⟨(mem_goodVecSet_comp_perm π).mpr hwG, hp⟩
            rw [Set.indicator_of_mem hm]; simp only [hp, ↓reduceIte, Nat.cast_one]
          · have hm : w ∉ T π ⁻¹' (G ∩ S) := fun h ↦ hp h.2
            rw [Set.indicator_of_notMem hm]; simp only [hp, ↓reduceIte, Nat.cast_zero]
        rw [hsum_eq]
        by_cases hw0 : w = 0
        · subst hw0
          have hempty : (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
              2 * t * ‖d‖ ≤ ‖∑ i : Fin n, d i * (0 : Fin n → ℂ) (π i)‖) = ∅ := by
            rw [Finset.filter_eq_empty_iff]; intro _ _
            simp only [Pi.zero_apply, mul_zero, sum_const_zero, norm_zero, not_le]; positivity
          rw [hempty, Finset.card_empty, Nat.cast_zero]; positivity
        · have hw_tail := perm_linearForm_swapped_tail_le_sixteen d w hd hw0 (hwG.2.trans ht)
          obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hw0
          have hsum_pos : 0 < ∑ j : Fin n, ‖w j‖ ^ 2 :=
            Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
              ⟨j₀, Finset.mem_univ j₀, sq_pos_of_pos (norm_pos_iff.mpr hj₀)⟩
          have hden_le : 16 * ∑ j : Fin n, ‖w j‖ ^ 2 ≤ 64 * (n : ℝ) ^ (1 + 2 * ε) := by
            linarith [hwG.1, Real.rpow_pos_of_pos hn_pos (1 + 2 * ε)]
          have hexp_le : 4 * Real.exp (-t ^ 2 / (16 * ∑ j : Fin n, ‖w j‖ ^ 2)) ≤ B := by
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
            rw [neg_div, neg_div, neg_le_neg_iff]
            exact div_le_div_of_nonneg_left (sq_nonneg t) (by positivity) hden_le
          exact (div_le_iff₀' hfac_pos).mp (hw_tail.trans hexp_le)
      · rw [Set.indicator_of_notMem hwG]
        have h0 : (∑ π : Equiv.Perm (Fin n),
            (T π ⁻¹' (G ∩ S)).indicator (fun _ ↦ (1 : ℝ)) w) = 0 :=
          Finset.sum_eq_zero fun π _ ↦
            Set.indicator_of_notMem (fun (hm : w ∈ T π ⁻¹' (G ∩ S)) ↦
              hwG ((mem_goodVecSet_comp_perm π).mp hm.1)) (fun _ ↦ (1 : ℝ))
        rw [h0]
    have hint_le := integral_mono (integrable_sum_aux Finset.univ fun π _ ↦ hind_int π) hG_int hpt
    rw [integral_sum_aux Finset.univ fun π _ ↦ hind_int π] at hint_le
    have hlhs : (∑ π : Equiv.Perm (Fin n),
        ∫ w, (T π ⁻¹' (G ∩ S)).indicator (fun _ ↦ (1 : ℝ)) w ∂ν) =
          (Nat.factorial n : ℝ) * ν.real (G ∩ S) := by
      have hterm : ∀ π,
          ∫ w, (T π ⁻¹' (G ∩ S)).indicator (fun _ ↦ (1 : ℝ)) w ∂ν = ν.real (G ∩ S) := fun π ↦ by
        rw [integral_indicator_const _ (hE_meas.preimage (hT_meas π)), smul_eq_mul, mul_one,
          hν_inv π]
      simp_rw [hterm]
      simp [Finset.sum_const, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    have hrhs : ∫ w, G.indicator (fun _ ↦ (Nat.factorial n : ℝ) * B) w ∂ν =
        (Nat.factorial n : ℝ) * (B * ν.real G) := by
      rw [integral_indicator_const _ hG_meas, smul_eq_mul]; ring
    rw [hlhs, hrhs] at hint_le
    have hG_pos : 0 < ν.real G := ENNReal.toReal_pos hG0 (measure_ne_top ν G)
    rw [measureReal_def, cond_apply hG_meas, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ← measureReal_def, ← measureReal_def, ← div_eq_inv_mul, div_le_iff₀ hG_pos]
    exact le_of_mul_le_mul_left hint_le hfac_pos

/-- Law-level conditioned Lévy concentration approximation for `ℓ_∞`-close complex vectors:
for every `a, b : Fin n → ℂ`, `r₁ : ℝ`, and `0 ≤ t`, with `r₂ = 2 * t * ‖a - b‖`,
`condGoodLevyConc a μ ε r₁ - 4 * exp(-r₂² / (256 * n^{1 + 2ε} * ‖a - b‖²)) ≤
condGoodLevyConc b μ ε (r₁ + r₂)`. -/
theorem condGoodLevyConc_add_ge_sub {n : ℕ} (μ : Measure ℂ) [IsProbabilityMeasure μ]
    (ε : ℝ) (a b : Fin n → ℂ) (r₁ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    condGoodLevyConc a μ ε r₁ -
        4 * Real.exp (-(2 * t * ‖a - b‖) ^ 2 /
          (256 * (n : ℝ) ^ (1 + 2 * ε) * ‖a - b‖ ^ 2)) ≤
      condGoodLevyConc b μ ε (r₁ + 2 * t * ‖a - b‖) := by
  by_cases hab : a = b
  · subst hab
    simp only [sub_self, norm_zero, mul_zero, zero_pow two_ne_zero, neg_zero, zero_div,
      Real.exp_zero, mul_one, add_zero]
    linarith
  · have hn_pos_nat : 1 ≤ n := by
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · exact (hab (Subsingleton.elim a b)).elim
      · exact hpos
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos_nat
    have hd_ne : a - b ≠ 0 := sub_ne_zero.mpr hab
    have hd_pos : 0 < ‖a - b‖ := norm_pos_iff.mpr hd_ne
    have hpow_pos : 0 < (n : ℝ) ^ (1 + 2 * ε) := Real.rpow_pos_of_pos hn_pos _
    have hexp_eq : -(2 * t * ‖a - b‖) ^ 2 / (256 * (n : ℝ) ^ (1 + 2 * ε) * ‖a - b‖ ^ 2) =
        -t ^ 2 / (64 * (n : ℝ) ^ (1 + 2 * ε)) := by
      have hd2 : ‖a - b‖ ^ 2 ≠ 0 := pow_ne_zero 2 hd_pos.ne'
      field_simp [hpow_pos.ne', hd2]; ring
    rw [hexp_eq]
    by_cases ht_big : (n : ℝ) ^ ((1 : ℝ) / 2 + ε) ≤ t
    · let Q : Measure (Fin n → ℂ) := (Measure.pi fun _ : Fin n ↦ μ)[|goodVecSet n ε]
      let r₂ : ℝ := 2 * t * ‖a - b‖
      let B : ℝ := 4 * Real.exp (-t ^ 2 / (64 * (n : ℝ) ^ (1 + 2 * ε)))
      have htail : Q.real {w : Fin n → ℂ | r₂ ≤ ‖∑ i : Fin n, (a i - b i) * w i‖} ≤ B :=
        cond_goodVecSet_norm_sum_ge_le hn_pos_nat μ ε hd_ne ht_big
      suffices hle : condGoodLevyConc a μ ε r₁ ≤ condGoodLevyConc b μ ε (r₁ + r₂) + B by linarith
      rw [condGoodLevyConc_def, condGoodLevyConc_def, vecLevyConc_def, vecLevyConc_def]
      refine complexLevyConc_le_of_forall fun x ↦ ?_
      have hsub : {w : Fin n → ℂ | ‖∑ i, a i * w i - x‖ ≤ r₁} ⊆
          {w : Fin n → ℂ | ‖∑ i, b i * w i - x‖ ≤ r₁ + r₂} ∪
          {w : Fin n → ℂ | r₂ ≤ ‖∑ i, (a i - b i) * w i‖} := fun w hw ↦ by
        simp only [Set.mem_ofPred_eq, Set.mem_union] at hw ⊢
        by_cases hdiff : r₂ ≤ ‖∑ i, (a i - b i) * w i‖
        · exact Or.inr hdiff
        · left; push Not at hdiff
          have hid : ∑ i, b i * w i - x =
              (∑ i, a i * w i - x) - ∑ i, (a i - b i) * w i := by
            simp only [sub_mul, Finset.sum_sub_distrib]; ring
          rw [hid]
          exact (norm_sub_le _ _).trans (add_le_add hw hdiff.le)
      exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
        (add_le_add
          (measureReal_norm_sub_le_complexLevyConc (fun w ↦ ∑ i, b i * w i) Q (r₁ + r₂) x) htail))
    · push Not at ht_big
      have ht_sq : t ^ 2 ≤ (n : ℝ) ^ (1 + 2 * ε) := by
        have hsq : ((n : ℝ) ^ ((1 : ℝ) / 2 + ε)) ^ 2 = (n : ℝ) ^ (1 + 2 * ε) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; congr 1; norm_num; ring
        rw [← hsq]; exact pow_le_pow_left₀ ht ht_big.le 2
      have hdiv_le : t ^ 2 / (64 * (n : ℝ) ^ (1 + 2 * ε)) ≤ 1 / 64 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      have h1 : (-1 : ℝ) / 64 ≤ -t ^ 2 / (64 * (n : ℝ) ^ (1 + 2 * ε)) := by
        rw [neg_div, neg_div, neg_le_neg_iff]; exact hdiv_le
      have h2 := Real.add_one_le_exp ((-1 : ℝ) / 64)
      have h3 := Real.exp_le_exp.mpr h1
      linarith [condGoodLevyConc_le_one a μ ε r₁,
        condGoodLevyConc_nonneg b μ ε (r₁ + 2 * t * ‖a - b‖)]

/-- Conditioned Lévy concentration approximation for `ℓ_∞`-close complex vectors with respect to
any i.i.d. complex random vector `ξ`: for every `a, b : Fin n → ℂ`, `r₁ : ℝ`, and `0 ≤ t`, with
`r₂ = 2 * t * ‖a - b‖`, `vecLevyConc a ξ (P[|goodRowEvent ξ ε]) r₁ -
4 * exp(-r₂² / (256 * n^{1 + 2ε} * ‖a - b‖²)) ≤
vecLevyConc b ξ (P[|goodRowEvent ξ ε]) (r₁ + r₂)`. -/
theorem vecLevyConc_cond_goodRowEvent_add_ge_sub {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {ξ : Fin n → Ω → ℂ} {μ : Measure ℂ}
    (hmeas : ∀ i, Measurable (ξ i)) (hind : iIndepFun ξ P) (hlaw : ∀ i, HasLaw (ξ i) μ P)
    (ε : ℝ) (a b : Fin n → ℂ) (r₁ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    vecLevyConc a ξ (P[|goodRowEvent ξ ε]) r₁ -
        4 * Real.exp (-(2 * t * ‖a - b‖) ^ 2 /
          (256 * (n : ℝ) ^ (1 + 2 * ε) * ‖a - b‖ ^ 2)) ≤
      vecLevyConc b ξ (P[|goodRowEvent ξ ε]) (r₁ + 2 * t * ‖a - b‖) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain rfl : a = b := Subsingleton.elim a b
    simp only [sub_self, norm_zero, mul_zero, zero_pow two_ne_zero, neg_zero, zero_div,
      Real.exp_zero, mul_one, add_zero]; linarith
  · have : IsProbabilityMeasure μ := ((hlaw ⟨0, hn⟩).isProbabilityMeasure_iff).mp ‹_›
    rw [vecLevyConc_cond_goodRowEvent_eq_condGoodLevyConc a hmeas hind hlaw,
      vecLevyConc_cond_goodRowEvent_eq_condGoodLevyConc b hmeas hind hlaw]
    exact condGoodLevyConc_add_ge_sub μ ε a b r₁ ht

/-- Upper-bound `ℓ_∞`-distance corollary for `condGoodLevyConc`: whenever `‖a - b‖ ≤ δ` and
`0 ≤ r₂`,
`condGoodLevyConc a μ ε r₁ - 4 * exp(-r₂² / (256 * n^{1 + 2ε} * δ²)) ≤
condGoodLevyConc b μ ε (r₁ + r₂)`. -/
theorem condGoodLevyConc_ge_of_norm_sub_le {n : ℕ} (μ : Measure ℂ) [IsProbabilityMeasure μ]
    (ε : ℝ) {a b : Fin n → ℂ} {δ : ℝ} (hab : ‖a - b‖ ≤ δ) (r₁ : ℝ) {r₂ : ℝ} (hr₂ : 0 ≤ r₂) :
    condGoodLevyConc a μ ε r₁ -
        4 * Real.exp (-r₂ ^ 2 / (256 * (n : ℝ) ^ (1 + 2 * ε) * δ ^ 2)) ≤
      condGoodLevyConc b μ ε (r₁ + r₂) := by
  by_cases heq : a = b
  · subst heq
    have hexp_nn : 0 ≤ 4 * Real.exp (-r₂ ^ 2 / (256 * (n : ℝ) ^ (1 + 2 * ε) * δ ^ 2)) := by
      positivity
    linarith [condGoodLevyConc_mono a μ ε (by linarith : r₁ ≤ r₁ + r₂)]
  · have hn_pos : (0 : ℝ) < (n : ℝ) := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · exact (heq (Subsingleton.elim a b)).elim
      · exact Nat.cast_pos.mpr hn
    have hd_pos : 0 < ‖a - b‖ := norm_pos_iff.mpr (sub_ne_zero.mpr heq)
    let t : ℝ := r₂ / (2 * ‖a - b‖)
    have hbase := condGoodLevyConc_add_ge_sub μ ε a b r₁ (div_nonneg hr₂ (by positivity) : 0 ≤ t)
    have hr₂_eq : 2 * t * ‖a - b‖ = r₂ := by dsimp only [t]; field_simp [hd_pos.ne']
    rw [hr₂_eq] at hbase
    have hpow_pos : 0 < (n : ℝ) ^ (1 + 2 * ε) := Real.rpow_pos_of_pos hn_pos _
    have hden_le : 256 * (n : ℝ) ^ (1 + 2 * ε) * ‖a - b‖ ^ 2 ≤
        256 * (n : ℝ) ^ (1 + 2 * ε) * δ ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd_pos.le hab 2) (by positivity)
    have hexp_le :
        4 * Real.exp (-r₂ ^ 2 / (256 * (n : ℝ) ^ (1 + 2 * ε) * ‖a - b‖ ^ 2)) ≤
          4 * Real.exp (-r₂ ^ 2 / (256 * (n : ℝ) ^ (1 + 2 * ε) * δ ^ 2)) := by
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
      rw [neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left (sq_nonneg r₂) (by positivity) hden_le
    linarith

/-- Rearranged upper-bound `ℓ_∞`-distance corollary for `condGoodLevyConc`. -/
theorem condGoodLevyConc_le_add_of_norm_sub_le {n : ℕ} (μ : Measure ℂ) [IsProbabilityMeasure μ]
    (ε : ℝ) {a b : Fin n → ℂ} {δ : ℝ} (hab : ‖a - b‖ ≤ δ) (r₁ : ℝ) {r₂ : ℝ} (hr₂ : 0 ≤ r₂) :
    condGoodLevyConc a μ ε r₁ ≤
      condGoodLevyConc b μ ε (r₁ + r₂) +
        4 * Real.exp (-r₂ ^ 2 / (256 * (n : ℝ) ^ (1 + 2 * ε) * δ ^ 2)) := by
  linarith [condGoodLevyConc_ge_of_norm_sub_le μ ε hab r₁ hr₂]

/-- Random-vector form of `condGoodLevyConc_ge_of_norm_sub_le` for `P[|goodRowEvent ξ ε]`. -/
theorem vecLevyConc_cond_goodRowEvent_ge_of_norm_sub_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {ξ : Fin n → Ω → ℂ} {μ : Measure ℂ}
    (hmeas : ∀ i, Measurable (ξ i)) (hind : iIndepFun ξ P) (hlaw : ∀ i, HasLaw (ξ i) μ P)
    (ε : ℝ) {a b : Fin n → ℂ} {δ : ℝ} (hab : ‖a - b‖ ≤ δ) (r₁ : ℝ) {r₂ : ℝ} (hr₂ : 0 ≤ r₂) :
    vecLevyConc a ξ (P[|goodRowEvent ξ ε]) r₁ -
        4 * Real.exp (-r₂ ^ 2 / (256 * (n : ℝ) ^ (1 + 2 * ε) * δ ^ 2)) ≤
      vecLevyConc b ξ (P[|goodRowEvent ξ ε]) (r₁ + r₂) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain rfl : a = b := Subsingleton.elim a b
    have hexp_nn : 0 ≤ 4 * Real.exp (-r₂ ^ 2 / (256 * (0 : ℝ) ^ (1 + 2 * ε) * δ ^ 2)) := by
      positivity
    linarith [vecLevyConc_mono a ξ (P[|goodRowEvent ξ ε]) (by linarith : r₁ ≤ r₁ + r₂)]
  · have : IsProbabilityMeasure μ := ((hlaw ⟨0, hn⟩).isProbabilityMeasure_iff).mp ‹_›
    rw [vecLevyConc_cond_goodRowEvent_eq_condGoodLevyConc a hmeas hind hlaw,
      vecLevyConc_cond_goodRowEvent_eq_condGoodLevyConc b hmeas hind hlaw]
    exact condGoodLevyConc_ge_of_norm_sub_le μ ε hab r₁ hr₂

end ConditionedLevyConcentration

/-! ### 3. Row Regularization `ℛ_ε` and Conditional Row Structure on `ℛ_{ε, I}` -/

section RowRegularization

/-- Subset of row indices `i : Fin n` of a complex matrix `A` whose `i`-th row lies in
`goodVecSet n ε`. -/
def goodRowsFinset {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (ε : ℝ) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun i ↦ (fun j ↦ A i j) ∈ goodVecSet n ε

/-- Definitional characterization of `goodRowsFinset`. -/
theorem goodRowsFinset_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (ε : ℝ) :
    ∀ i : Fin n, i ∈ goodRowsFinset A ε ↔ (fun j ↦ A i j) ∈ goodVecSet n ε := fun i ↦ by
  classical simp [goodRowsFinset]

@[simp, grind =]
theorem mem_goodRowsFinset {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} {ε : ℝ} {i : Fin n} :
    i ∈ goodRowsFinset A ε ↔ (fun j ↦ A i j) ∈ goodVecSet n ε :=
  goodRowsFinset_def A ε i

/-- Matrix row-regularization event `ℛ_ε`: at most `2 * n^{1 - ε}` rows fail `goodVecSet n ε`. -/
def regRowsEvent {Ω : Type*} {n : ℕ} (N : Ω → Matrix (Fin n) (Fin n) ℂ) (ε : ℝ) : Set Ω :=
  {ω | ((goodRowsFinset (N ω) ε)ᶜ.card : ℝ) ≤ 2 * (n : ℝ) ^ (1 - ε)}

/-- Definitional expansion of `regRowsEvent`. -/
theorem regRowsEvent_def {Ω : Type*} {n : ℕ} (N : Ω → Matrix (Fin n) (Fin n) ℂ) (ε : ℝ) :
    regRowsEvent N ε =
      {ω | ((goodRowsFinset (N ω) ε)ᶜ.card : ℝ) ≤ 2 * (n : ℝ) ^ (1 - ε)} := by rfl

@[simp, grind =]
theorem mem_regRowsEvent {Ω : Type*} {n : ℕ} {N : Ω → Matrix (Fin n) (Fin n) ℂ} {ε : ℝ}
    {ω : Ω} :
    ω ∈ regRowsEvent N ε ↔
      ((goodRowsFinset (N ω) ε)ᶜ.card : ℝ) ≤ 2 * (n : ℝ) ^ (1 - ε) :=
  Iff.rfl

/-- Exact good-row index event `ℛ_{ε, I}` where the good rows of `N ω` equal `I`. -/
def regRowsExactEvent {Ω : Type*} {n : ℕ} (N : Ω → Matrix (Fin n) (Fin n) ℂ) (ε : ℝ)
    (I : Finset (Fin n)) : Set Ω :=
  {ω | goodRowsFinset (N ω) ε = I}

/-- Definitional expansion of `regRowsExactEvent`. -/
theorem regRowsExactEvent_def {Ω : Type*} {n : ℕ} (N : Ω → Matrix (Fin n) (Fin n) ℂ) (ε : ℝ)
    (I : Finset (Fin n)) :
    regRowsExactEvent N ε I = {ω | goodRowsFinset (N ω) ε = I} := by rfl

@[simp, grind =]
theorem mem_regRowsExactEvent {Ω : Type*} {n : ℕ} {N : Ω → Matrix (Fin n) (Fin n) ℂ} {ε : ℝ}
    {I : Finset (Fin n)} {ω : Ω} :
    ω ∈ regRowsExactEvent N ε I ↔ goodRowsFinset (N ω) ε = I :=
  Iff.rfl

/-- `regRowsExactEvent N ε I` is a product intersection of row events across `i : Fin n`. -/
theorem regRowsExactEvent_eq_iInter {Ω : Type*} {n : ℕ} (N : Ω → Matrix (Fin n) (Fin n) ℂ)
    (ε : ℝ) (I : Finset (Fin n)) :
    regRowsExactEvent N ε I =
      ⋂ i : Fin n,
        if i ∈ I then goodRowEvent (fun j ω ↦ N ω i j) ε
        else (goodRowEvent (fun j ω ↦ N ω i j) ε)ᶜ := by
  ext ω
  simp only [mem_regRowsExactEvent, Finset.ext_iff, mem_goodRowsFinset, Set.mem_iInter]
  refine ⟨fun h i ↦ ?_, fun h i ↦ ?_⟩
  · by_cases hi : i ∈ I
    · simp only [hi, ↓reduceIte, goodRowEvent_def, Set.mem_ofPred_eq]; exact (h i).mpr hi
    · simp only [hi, ↓reduceIte, Set.mem_compl_iff, goodRowEvent_def, Set.mem_ofPred_eq]
      exact mt (h i).mp hi
  · specialize h i
    by_cases hi : i ∈ I
    · simp only [hi, ↓reduceIte, goodRowEvent_def, Set.mem_ofPred_eq] at h
      exact ⟨fun _ ↦ hi, fun _ ↦ h⟩
    · simp only [hi, ↓reduceIte, Set.mem_compl_iff, goodRowEvent_def, Set.mem_ofPred_eq] at h
      exact ⟨fun hg ↦ (h hg).elim, fun hiI ↦ (hi hiI).elim⟩

/-- `regRowsExactEvent N ε I` is measurable when all entries of `N` are measurable. -/
theorem measurableSet_regRowsExactEvent {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {N : Ω → Matrix (Fin n) (Fin n) ℂ} (hmeas : ∀ i j, Measurable fun ω ↦ N ω i j) (ε : ℝ)
    (I : Finset (Fin n)) :
    MeasurableSet (regRowsExactEvent N ε I) := by
  rw [regRowsExactEvent_eq_iInter]
  refine MeasurableSet.iInter fun i ↦ ?_
  by_cases hi : i ∈ I <;> simp only [hi, ↓reduceIte]
  · exact measurableSet_goodRowEvent (fun j ↦ hmeas i j) ε
  · exact (measurableSet_goodRowEvent (fun j ↦ hmeas i j) ε).compl

/-- Distinct index sets `I` yield disjoint `regRowsExactEvent N ε I` strata. -/
theorem pairwiseDisjoint_regRowsExactEvent {Ω : Type*} {n : ℕ}
    (N : Ω → Matrix (Fin n) (Fin n) ℂ) (ε : ℝ) (𝒜 : Set (Finset (Fin n))) :
    𝒜.PairwiseDisjoint (regRowsExactEvent N ε) :=
  fun _ _ _ _ hIJ ↦ Set.disjoint_left.mpr fun _ hI hJ ↦ hIJ (hI.symm.trans hJ)

/-- Disjoint partition of `regRowsEvent N ε` into `regRowsExactEvent N ε I` over all `I` with
`|Iᶜ| ≤ 2 * n^{1 - ε}`. -/
theorem regRowsEvent_eq_biUnion_regRowsExactEvent {Ω : Type*} {n : ℕ}
    (N : Ω → Matrix (Fin n) (Fin n) ℂ) (ε : ℝ) :
    regRowsEvent N ε =
      ⋃ I ∈ (Finset.univ.filter fun I : Finset (Fin n) ↦
          (Iᶜ.card : ℝ) ≤ 2 * (n : ℝ) ^ (1 - ε)),
        regRowsExactEvent N ε I := by
  ext ω; simp [regRowsEvent_def, regRowsExactEvent_def]

/-- `regRowsEvent N ε` is measurable when all entries of `N` are measurable. -/
theorem measurableSet_regRowsEvent {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {N : Ω → Matrix (Fin n) (Fin n) ℂ} (hmeas : ∀ i j, Measurable fun ω ↦ N ω i j) (ε : ℝ) :
    MeasurableSet (regRowsEvent N ε) := by
  rw [regRowsEvent_eq_biUnion_regRowsExactEvent]
  exact Finset.measurableSet_biUnion _ fun I _ ↦ measurableSet_regRowsExactEvent hmeas ε I

/-- Chernoff bound on the complement of `regRowsEvent N ε`: for any i.i.d. complex random matrix
`N` with centered unit-variance law `μ` and `0 < ε < 1/2`,
`P.real (regRowsEvent N ε)ᶜ ≤ 2 * exp(-n^{1 - ε} / 4)`. -/
theorem measureReal_compl_regRowsEvent_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {N : Ω → Matrix (Fin n) (Fin n) ℂ} {μ : Measure ℂ}
    (hμ : IsCenteredUnitVarComplexLaw μ) (hN : IsIIDComplexMatrix N μ P)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < (1 : ℝ) / 2) :
    P.real (regRowsEvent N ε)ᶜ ≤ 2 * Real.exp (-(n : ℝ) ^ (1 - ε) / 4) := by
  rw [isIIDComplexMatrix_iff] at hN
  by_cases hn_small : (n : ℝ) ^ ε ≤ 2
  · have hempty : (regRowsEvent N ε)ᶜ = ∅ := by
      ext ω
      simp only [Set.mem_compl_iff, mem_regRowsEvent, Set.mem_empty_iff_false, iff_false, not_not]
      rcases eq_or_ne n 0 with rfl | hn0
      · rw [Finset.eq_empty_of_isEmpty (goodRowsFinset (N ω) ε)ᶜ, Finset.card_empty, Nat.cast_zero,
          Real.zero_rpow (by linarith), mul_zero]
      · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
        have hn_le : (n : ℝ) ≤ 2 * (n : ℝ) ^ (1 - ε) := by
          calc (n : ℝ)
              = (n : ℝ) ^ (ε + (1 - ε)) := by rw [add_sub_cancel, Real.rpow_one]
            _ = (n : ℝ) ^ ε * (n : ℝ) ^ (1 - ε) := Real.rpow_add hn_pos _ _
            _ ≤ 2 * (n : ℝ) ^ (1 - ε) :=
                mul_le_mul_of_nonneg_right hn_small (Real.rpow_nonneg hn_pos.le _)
        have hcard_le : ((goodRowsFinset (N ω) ε)ᶜ.card : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
        exact hcard_le.trans hn_le
    rw [hempty, measureReal_empty]; positivity
  · push Not at hn_small
    have hn_pos := cast_pos_of_rpow_ge hε0 zero_lt_two hn_small.le
    let g : (Fin n → ℂ) → ℝ := (goodVecSet n ε)ᶜ.indicator (fun _ ↦ (1 : ℝ))
    have hg_meas : Measurable g :=
      measurable_const.indicator (measurableSet_goodVecSet n ε).compl
    let X : Fin n → Ω → ℝ := fun i ω ↦ g (fun j ↦ N ω i j)
    have hX_indep : iIndepFun X P :=
      (isIIDComplexMatrix_iff.mpr hN).iIndepFun_rows.comp (fun _ ↦ g) (fun _ ↦ hg_meas)
    have hX_meas : ∀ i ∈ (Finset.univ : Finset (Fin n)), AEMeasurable (X i) P := fun i _ ↦
      (hg_meas.comp (measurable_pi_iff.mpr fun j ↦ hN.1 i j)).aemeasurable
    have hX_01 : ∀ i ∈ (Finset.univ : Finset (Fin n)), ∀ᵐ ω ∂P, X i ω ∈ Set.Icc (0 : ℝ) 1 :=
      fun i _ ↦ Filter.Eventually.of_forall fun ω ↦ by
        dsimp only [X, g]; by_cases hw : (fun j ↦ N ω i j) ∈ (goodVecSet n ε)ᶜ <;> simp [hw]
    have hX_mean : ∀ i : Fin n, ∫ ω, X i ω ∂P ≤ (n : ℝ) ^ (-ε) := fun i ↦ by
      have hrow_meas : MeasurableSet (goodRowEvent (fun j ω ↦ N ω i j) ε)ᶜ :=
        (measurableSet_goodRowEvent (fun j ↦ hN.1 i j) ε).compl
      change ∫ ω, (goodRowEvent (fun j ω ↦ N ω i j) ε)ᶜ.indicator (fun _ ↦ (1 : ℝ)) ω ∂P ≤ _
      rw [integral_indicator_const _ hrow_meas, smul_eq_mul, mul_one]
      have hbad := measureReal_compl_goodRowEvent_le hμ (fun j ↦ hN.1 i j)
        ((isIIDComplexMatrix_iff.mpr hN).iIndepFun_row i) (fun j ↦ hN.2.2 i j) hε0
      have h2ne : 2 * (n : ℝ) ^ (-ε) ≤ 1 := by
        rw [Real.rpow_neg hn_pos.le, ← div_eq_mul_inv, div_le_one (by positivity)]
        exact hn_small.le
      have hsplit : (n : ℝ) ^ (-2 * ε) = (n : ℝ) ^ (-ε) * (n : ℝ) ^ (-ε) := by
        rw [← Real.rpow_add hn_pos]; congr 1; ring
      refine hbad.trans ?_
      calc 2 * (n : ℝ) ^ (-2 * ε)
          = (2 * (n : ℝ) ^ (-ε)) * (n : ℝ) ^ (-ε) := by rw [hsplit]; ring
        _ ≤ 1 * (n : ℝ) ^ (-ε) := mul_le_mul_of_nonneg_right h2ne (Real.rpow_nonneg hn_pos.le _)
        _ = (n : ℝ) ^ (-ε) := one_mul _
    have hsum_mean : ∑ i : Fin n, ∫ ω, X i ω ∂P ≤ (n : ℝ) ^ (1 - ε) := by
      calc ∑ i : Fin n, ∫ ω, X i ω ∂P
          ≤ ∑ _i : Fin n, (n : ℝ) ^ (-ε) := Finset.sum_le_sum fun i _ ↦ hX_mean i
        _ = (n : ℝ) * (n : ℝ) ^ (-ε) := by simp [Finset.sum_const, nsmul_eq_mul]
        _ = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-ε) := by rw [Real.rpow_one]
        _ = (n : ℝ) ^ (1 + -ε) := (Real.rpow_add hn_pos 1 (-ε)).symm
        _ = (n : ℝ) ^ (1 - ε) := by ring_nf
    have hmgf := hX_indep.mgf_sum_le_exp_mul_exp_sub_one hX_meas hX_01 (Real.log 2)
    rw [Real.exp_log zero_lt_two, show (2 : ℝ) - 1 = 1 by norm_num, mul_one] at hmgf
    have hmgf_le : ∫ ω, Real.exp (Real.log 2 * ∑ i : Fin n, X i ω) ∂P ≤
        Real.exp ((n : ℝ) ^ (1 - ε)) :=
      hmgf.trans (Real.exp_le_exp.mpr hsum_mean)
    have hint_exp := hX_indep.integrable_exp_mul_sum_of_ae_mem_Icc hX_meas hX_01 (Real.log 2)
    have hsum_X : ∀ ω : Ω, ∑ i : Fin n, X i ω = ((goodRowsFinset (N ω) ε)ᶜ.card : ℝ) := fun ω ↦ by
      classical
      have hcard : (goodRowsFinset (N ω) ε)ᶜ =
          Finset.univ.filter (fun i : Fin n ↦ (fun j ↦ N ω i j) ∉ goodVecSet n ε) := by
        ext i; simp
      rw [hcard, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [X, g]; by_cases hi : (fun j ↦ N ω i j) ∈ goodVecSet n ε <;> simp [hi]
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    let c : ℝ := Real.exp (Real.log 2 * (2 * (n : ℝ) ^ (1 - ε)))
    have hsub : (regRowsEvent N ε)ᶜ ⊆
        {ω | c ≤ Real.exp (Real.log 2 * ∑ i : Fin n, X i ω)} := fun ω hω ↦ by
      simp only [Set.mem_compl_iff, mem_regRowsEvent, not_le] at hω
      simp only [Set.mem_ofPred_eq, c, ← hsum_X ω] at hω ⊢
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω.le hlog2_pos.le)
    have hmarkov := mul_meas_ge_le_integral_of_nonneg
      (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le) hint_exp c
    have htail1 : P.real (regRowsEvent N ε)ᶜ ≤ Real.exp ((n : ℝ) ^ (1 - ε)) / c :=
      (measureReal_mono hsub).trans ((le_div_iff₀' (Real.exp_pos _)).mpr (hmarkov.trans hmgf_le))
    have hrate : Real.exp ((n : ℝ) ^ (1 - ε)) / c ≤ Real.exp (-(n : ℝ) ^ (1 - ε) / 4) := by
      dsimp only [c]; rw [← Real.exp_sub]; refine Real.exp_le_exp.mpr ?_
      have h1e_nn : 0 ≤ (n : ℝ) ^ (1 - ε) := Real.rpow_nonneg hn_pos.le _
      have hlog : (5 : ℝ) / 8 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      nlinarith
    linarith [htail1.trans hrate, Real.exp_pos (-(n : ℝ) ^ (1 - ε) / 4)]

private lemma prod_inv_ennreal {ι : Type*} (s : Finset ι) (f : ι → ℝ≥0∞)
    (h0 : ∀ i ∈ s, f i ≠ 0) (htop : ∀ i ∈ s, f i ≠ ⊤) :
    (∏ i ∈ s, f i)⁻¹ = ∏ i ∈ s, (f i)⁻¹ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      ENNReal.mul_inv (Or.inl (h0 a (mem_insert_self a s)))
        (Or.inl (htop a (mem_insert_self a s))),
      ih (fun i hi ↦ h0 i (mem_insert_of_mem hi)) (fun i hi ↦ htop i (mem_insert_of_mem hi))]

private lemma cond_pi_univ_pi {ι α : Type*} [Fintype ι] [MeasurableSpace α]
    (ν : ι → Measure α) [∀ i, IsFiniteMeasure (ν i)] (S : ι → Set α)
    (hS : ∀ i, MeasurableSet (S i)) (hpos : (Measure.pi ν) (Set.univ.pi S) ≠ 0) :
    (Measure.pi ν)[|Set.univ.pi S] = Measure.pi (fun i ↦ (ν i)[|S i]) := by
  have hprod_ne : (∏ i : ι, ν i (S i)) ≠ 0 := by rwa [Measure.pi_pi] at hpos
  have hi_ne : ∀ i : ι, ν i (S i) ≠ 0 := fun i ↦
    (Finset.prod_ne_zero_iff.mp hprod_ne) i (Finset.mem_univ i)
  have hprob : ∀ i : ι, IsProbabilityMeasure ((ν i)[|S i]) :=
    fun i ↦ cond_isProbabilityMeasure (hi_ne i)
  refine (Measure.pi_eq fun T hT ↦ ?_).symm
  have hinter : Set.univ.pi S ∩ Set.univ.pi T = Set.univ.pi (fun i ↦ S i ∩ T i) := by
    ext x; simp [forall_and]
  rw [cond_apply (MeasurableSet.univ_pi hS), hinter, Measure.pi_pi, Measure.pi_pi,
    prod_inv_ennreal Finset.univ (fun i ↦ ν i (S i)) (fun i _ ↦ hi_ne i)
      (fun i _ ↦ measure_ne_top (ν i) (S i)),
    ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ (cond_apply (hS i) (ν i) (T i)).symm

private lemma map_rows_cond_regRowsExactEvent {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {N : Ω → Matrix (Fin n) (Fin n) ℂ} {μ : Measure ℂ}
    (hN : IsIIDComplexMatrix N μ P) (ε : ℝ) (I : Finset (Fin n))
    (hpos : P (regRowsExactEvent N ε I) ≠ 0) :
    (P[|regRowsExactEvent N ε I]).map (fun ω i j ↦ N ω i j) =
      Measure.pi (fun i : Fin n ↦
        (Measure.pi fun _ : Fin n ↦ μ)[|if i ∈ I then goodVecSet n ε else (goodVecSet n ε)ᶜ]) := by
  let Ψ : Ω → Fin n → Fin n → ℂ := fun ω i j ↦ N ω i j
  let S : Fin n → Set (Fin n → ℂ) :=
    fun i ↦ if i ∈ I then goodVecSet n ε else (goodVecSet n ε)ᶜ
  have hN' := (isIIDComplexMatrix_iff).mp hN
  have hΨ_meas : Measurable Ψ :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ hN'.1 i j
  have hS_meas : ∀ i : Fin n, MeasurableSet (S i) := fun i ↦ by
    dsimp only [S]; split_ifs
    · exact measurableSet_goodVecSet n ε
    · exact (measurableSet_goodVecSet n ε).compl
  have hpre : regRowsExactEvent N ε I = Ψ ⁻¹' Set.univ.pi S := by
    ext ω; rw [regRowsExactEvent_eq_iInter, Set.mem_iInter, Set.mem_preimage, Set.mem_univ_pi]
    refine forall_congr' fun i ↦ ?_; dsimp only [S, Ψ]; split_ifs <;> rfl
  have hmap_Ψ : P.map Ψ = Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : Fin n ↦ μ := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [hN.iIndepFun_rows.map_fun_eq_pi_map fun i ↦ Fin.elim0 i]
      congr 1; funext i; exact Fin.elim0 i
    · have hmeas_row : ∀ i : Fin n, Measurable fun ω j ↦ N ω i j :=
        fun i ↦ measurable_pi_iff.mpr fun j ↦ hN'.1 i j
      rw [hN.iIndepFun_rows.map_fun_eq_pi_map fun i ↦ (hmeas_row i).aemeasurable]
      congr 1; funext i
      rw [(hN.iIndepFun_row i).map_fun_eq_pi_map fun j ↦ (hN'.1 i j).aemeasurable]
      congr 1; funext j; exact (hN'.2.2 i j).map_eq
  have : IsFiniteMeasure (Measure.pi fun _ : Fin n ↦ μ) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have : ∀ i : Fin 0, IsFiniteMeasure ((fun _ : Fin 0 ↦ μ) i) := fun i ↦ Fin.elim0 i
      infer_instance
    · have : IsProbabilityMeasure μ := ((hN'.2.2 ⟨0, hn⟩ ⟨0, hn⟩).isProbabilityMeasure_iff).mp ‹_›
      infer_instance
  have hpi_pos : (Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : Fin n ↦ μ)
      (Set.univ.pi S) ≠ 0 := by
    rw [← hmap_Ψ, Measure.map_apply hΨ_meas (MeasurableSet.univ_pi hS_meas), ← hpre]
    exact hpos
  rw [hpre, map_cond_preimage P hΨ_meas (MeasurableSet.univ_pi hS_meas), hmap_Ψ]
  exact cond_pi_univ_pi (fun _ : Fin n ↦ Measure.pi fun _ : Fin n ↦ μ) S hS_meas hpi_pos

private lemma hasLaw_row_cond_regRowsExactEvent_all {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {N : Ω → Matrix (Fin n) (Fin n) ℂ}
    {μ : Measure ℂ} (hN : IsIIDComplexMatrix N μ P) (ε : ℝ) (I : Finset (Fin n))
    (hpos : P (regRowsExactEvent N ε I) ≠ 0) (i : Fin n) :
    HasLaw (fun ω j ↦ N ω i j)
      ((Measure.pi fun _ : Fin n ↦ μ)[|if i ∈ I then goodVecSet n ε else (goodVecSet n ε)ᶜ])
      (P[|regRowsExactEvent N ε I]) := by
  have : IsProbabilityMeasure (P[|regRowsExactEvent N ε I]) := cond_isProbabilityMeasure hpos
  have hmap := map_rows_cond_regRowsExactEvent hN ε I hpos
  let μ_cond : Fin n → Measure (Fin n → ℂ) :=
    fun k ↦ (Measure.pi fun _ : Fin n ↦ μ)[|if k ∈ I then goodVecSet n ε else (goodVecSet n ε)ᶜ]
  have hΨ_meas : Measurable (fun ω (a : Fin n) (b : Fin n) ↦ N ω a b) :=
    measurable_pi_iff.mpr fun a ↦ measurable_pi_iff.mpr fun b ↦ (isIIDComplexMatrix_iff.mp hN).1 a b
  have hprob_each : ∀ k : Fin n, IsProbabilityMeasure (μ_cond k) := fun k ↦ by
    rcases eq_zero_or_isProbabilityMeasure (μ_cond k) with h0 | hp
    · exfalso
      have huniv : (Set.univ : Set (Fin n → Fin n → ℂ)) = Set.univ.pi (fun _ ↦ Set.univ) := by
        ext x; simp
      have hu : (Measure.pi μ_cond) Set.univ = 0 := by
        rw [huniv, Measure.pi_pi]; exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [h0])
      have h1 : ((P[|regRowsExactEvent N ε I]).map (fun ω a b ↦ N ω a b)) Set.univ = 1 := by
        rw [Measure.map_apply hΨ_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]
      rw [hmap] at h1; exact one_ne_zero (h1.symm.trans hu)
    · exact hp
  have hmeas_row : Measurable fun ω j ↦ N ω i j :=
    measurable_pi_iff.mpr fun j ↦ (isIIDComplexMatrix_iff.mp hN).1 i j
  refine { aemeasurable := hmeas_row.aemeasurable, map_eq := ?_ }
  have heval : ((P[|regRowsExactEvent N ε I]).map (fun ω a b ↦ N ω a b)).map (Function.eval i) =
      (P[|regRowsExactEvent N ε I]).map (fun ω j ↦ N ω i j) :=
    Measure.map_map (measurable_pi_apply i) hΨ_meas
  rw [← heval, hmap, (measurePreserving_eval μ_cond i).map_eq]

/-- Conditioned on `regRowsExactEvent N ε I` (of positive probability), the rows of an i.i.d.
complex random matrix `N` remain mutually independent. -/
theorem iIndepFun_rows_cond_regRowsExactEvent {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {N : Ω → Matrix (Fin n) (Fin n) ℂ} {μ : Measure ℂ}
    (hN : IsIIDComplexMatrix N μ P) (ε : ℝ) (I : Finset (Fin n))
    (hpos : P (regRowsExactEvent N ε I) ≠ 0) :
    iIndepFun (fun i : Fin n ↦ fun ω j ↦ N ω i j) (P[|regRowsExactEvent N ε I]) := by
  have : IsProbabilityMeasure (P[|regRowsExactEvent N ε I]) := cond_isProbabilityMeasure hpos
  have hmeas_row : ∀ i : Fin n, Measurable fun ω j ↦ N ω i j :=
    fun i ↦ measurable_pi_iff.mpr fun j ↦ (isIIDComplexMatrix_iff.mp hN).1 i j
  rw [iIndepFun_iff_map_fun_eq_pi_map fun i ↦ (hmeas_row i).aemeasurable,
    map_rows_cond_regRowsExactEvent hN ε I hpos]
  congr 1; funext i
  exact (hasLaw_row_cond_regRowsExactEvent_all hN ε I hpos i).map_eq.symm

/-- Conditioned on `regRowsExactEvent N ε I` (of positive probability), each row `i ∈ I` has law
`(Measure.pi fun _ : Fin n ↦ μ)[|goodVecSet n ε]`. -/
theorem hasLaw_row_cond_regRowsExactEvent {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {N : Ω → Matrix (Fin n) (Fin n) ℂ} {μ : Measure ℂ}
    (hN : IsIIDComplexMatrix N μ P) (ε : ℝ) {I : Finset (Fin n)}
    (hpos : P (regRowsExactEvent N ε I) ≠ 0) {i : Fin n} (hi : i ∈ I) :
    HasLaw (fun ω j ↦ N ω i j) ((Measure.pi fun _ : Fin n ↦ μ)[|goodVecSet n ε])
      (P[|regRowsExactEvent N ε I]) := by
  simpa only [hi, ↓reduceIte] using hasLaw_row_cond_regRowsExactEvent_all hN ε I hpos i

/-- Conditioned on `regRowsExactEvent N ε I` (of positive probability), row `i` is independent of
all remaining rows `{j // j ≠ i}`. -/
theorem indepFun_row_rest_cond_regRowsExactEvent {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {N : Ω → Matrix (Fin n) (Fin n) ℂ}
    {μ : Measure ℂ} (hN : IsIIDComplexMatrix N μ P) (ε : ℝ) (I : Finset (Fin n))
    (hpos : P (regRowsExactEvent N ε I) ≠ 0) (i : Fin n) :
    IndepFun (fun ω k ↦ N ω i k)
      (fun ω (j : {j : Fin n // j ≠ i}) k ↦ N ω j.1 k)
      (P[|regRowsExactEvent N ε I]) := by
  classical
  have : IsProbabilityMeasure (P[|regRowsExactEvent N ε I]) := cond_isProbabilityMeasure hpos
  have hind := iIndepFun_rows_cond_regRowsExactEvent hN ε I hpos
  have hmeas_row : ∀ a : Fin n, Measurable fun ω k ↦ N ω a k :=
    fun a ↦ measurable_pi_iff.mpr fun k ↦ (isIIDComplexMatrix_iff.mp hN).1 a k
  have hfin := hind.indepFun_finset ({i} : Finset (Fin n)) ({i} : Finset (Fin n))ᶜ
    disjoint_compl_right hmeas_row
  let f₁ : (↥({i} : Finset (Fin n)) → Fin n → ℂ) → (Fin n → ℂ) :=
    fun g ↦ g ⟨i, Finset.mem_singleton_self i⟩
  let f₂ : (↥(({i} : Finset (Fin n))ᶜ) → Fin n → ℂ) →
      ({j : Fin n // j ≠ i} → Fin n → ℂ) :=
    fun g j ↦ g ⟨j.1, Finset.mem_compl.mpr (Finset.notMem_singleton.mpr j.2)⟩
  have hf₁ : Measurable f₁ := measurable_pi_apply _
  have hf₂ : Measurable f₂ := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
  exact hfin.comp hf₁ hf₂

/-- Conditioned on `regRowsExactEvent N ε I` (of positive probability), for every `i ∈ I`, the
Lévy concentration of row `i` along `v` equals `condGoodLevyConc v μ ε r`. -/
theorem vecLevyConc_row_cond_regRowsExactEvent_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {N : Ω → Matrix (Fin n) (Fin n) ℂ}
    {μ : Measure ℂ} (hN : IsIIDComplexMatrix N μ P) (ε : ℝ) {I : Finset (Fin n)}
    (hpos : P (regRowsExactEvent N ε I) ≠ 0) {i : Fin n} (hi : i ∈ I) (v : Fin n → ℂ)
    (r : ℝ) :
    vecLevyConc v (fun k ω ↦ N ω i k) (P[|regRowsExactEvent N ε I]) r =
      condGoodLevyConc v μ ε r := by
  have hlaw := hasLaw_row_cond_regRowsExactEvent hN ε hpos hi
  have hmeas_row : Measurable fun ω k ↦ N ω i k :=
    measurable_pi_iff.mpr fun k ↦ (isIIDComplexMatrix_iff.mp hN).1 i k
  rw [vecLevyConc_map_eq v hmeas_row (P[|regRowsExactEvent N ε I]) r, hlaw.map_eq,
    condGoodLevyConc_def]

/-- Product anti-concentration bound on a subset `S ⊆ I` of good rows of `M + N`: conditioned on
`regRowsExactEvent N ε I` (`P(...) ≠ 0`), the probability that `‖((M + N ω) *ᵥ v) i‖ ≤ r` holds
simultaneously for all `i ∈ S` is at most `(condGoodLevyConc v μ ε r) ^ S.card`. -/
theorem cond_regRowsExactEvent_forall_row_mulVec_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {N : Ω → Matrix (Fin n) (Fin n) ℂ}
    {μ : Measure ℂ} (hN : IsIIDComplexMatrix N μ P) (M : Matrix (Fin n) (Fin n) ℂ)
    (ε : ℝ) {I S : Finset (Fin n)} (hSI : S ⊆ I) (hpos : P (regRowsExactEvent N ε I) ≠ 0)
    (v : Fin n → ℂ) (r : ℝ) :
    (P[|regRowsExactEvent N ε I]).real
        {ω | ∀ i ∈ S, ‖((M + N ω) *ᵥ v) i‖ ≤ r} ≤
      condGoodLevyConc v μ ε r ^ S.card := by
  classical
  let Q : Measure Ω := P[|regRowsExactEvent N ε I]
  have : IsProbabilityMeasure Q := cond_isProbabilityMeasure hpos
  have hind := iIndepFun_rows_cond_regRowsExactEvent hN ε I hpos
  let A : Fin n → Set Ω := fun i ↦ {ω | ‖((M + N ω) *ᵥ v) i‖ ≤ r}
  have hmeas_row : ∀ i : Fin n, Measurable fun ω j ↦ N ω i j :=
    fun i ↦ measurable_pi_iff.mpr fun j ↦ (isIIDComplexMatrix_iff.mp hN).1 i j
  have hA_eq_pre : ∀ i : Fin n, A i = (fun ω j ↦ N ω i j) ⁻¹'
      {w : Fin n → ℂ | ‖∑ j, v j * w j - (-(M *ᵥ v) i)‖ ≤ r} := fun i ↦ by
    ext ω
    simp only [A, Set.mem_ofPred_eq, Set.mem_preimage]
    have hlhs : ((M + N ω) *ᵥ v) i = ∑ j : Fin n, v j * N ω i j - (-(M *ᵥ v) i) := by
      rw [Matrix.add_mulVec, Pi.add_apply, Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
      have hcomm : ∑ j : Fin n, N ω i j * v j = ∑ j : Fin n, v j * N ω i j :=
        Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
      rw [hcomm, sub_neg_eq_add, add_comm]
    rw [hlhs]
  have hclosed : ∀ i : Fin n,
      MeasurableSet {w : Fin n → ℂ | ‖∑ j, v j * w j - (-(M *ᵥ v) i)‖ ≤ r} := fun _ ↦
    (isClosed_le (by fun_prop) continuous_const).measurableSet
  have hA_indep : iIndepSet A Q := by
    refine hind.iIndepSets'.iIndepSet_of_mem (fun i ↦ ?_)
      (fun i ↦ by rw [hA_eq_pre i]; exact (hclosed i).preimage (hmeas_row i))
    rw [Set.mem_ofPred_eq, MeasurableSpace.measurableSet_comap]
    exact ⟨_, hclosed i, (hA_eq_pre i).symm⟩
  have hset : {ω | ∀ i ∈ S, ‖((M + N ω) *ᵥ v) i‖ ≤ r} = ⋂ i ∈ S, A i := by ext ω; simp [A]
  rw [hset, measureReal_def, hA_indep.meas_biInter S, ENNReal.toReal_prod]
  have hterm : ∀ i ∈ S, (Q (A i)).toReal ≤ condGoodLevyConc v μ ε r := fun i hiS ↦ by
    change Q.real (A i) ≤ condGoodLevyConc v μ ε r
    rw [← vecLevyConc_row_cond_regRowsExactEvent_eq hN ε hpos (hSI hiS) v r, vecLevyConc_def]
    have hA_ball : A i = {ω | ‖∑ k, v k * N ω i k - (-(M *ᵥ v) i)‖ ≤ r} := by
      ext ω; simpa [Set.mem_preimage] using Set.ext_iff.mp (hA_eq_pre i) ω
    rw [hA_ball]
    exact measureReal_norm_sub_le_complexLevyConc _ Q r (-(M *ᵥ v) i)
  exact (Finset.prod_le_prod₀ (fun _ _ ↦ ENNReal.toReal_nonneg) hterm).trans_eq
    (Finset.prod_const _)

/-- Law-of-total-probability upper bound on `P.real (E ∩ regRowsEvent N ε)` across good-row
strata `regRowsExactEvent N ε I` (requiring no measurability assumption on `E`). -/
theorem measureReal_inter_regRowsEvent_le_of_cond {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {N : Ω → Matrix (Fin n) (Fin n) ℂ}
    (hmeas : ∀ i j, Measurable fun ω ↦ N ω i j) (ε : ℝ) (E : Set Ω) {b : ℝ} (hb : 0 ≤ b)
    (hcond : ∀ I : Finset (Fin n), (Iᶜ.card : ℝ) ≤ 2 * (n : ℝ) ^ (1 - ε) →
      P (regRowsExactEvent N ε I) ≠ 0 → (P[|regRowsExactEvent N ε I]).real E ≤ b) :
    P.real (E ∩ regRowsEvent N ε) ≤ b := by
  let ℱ : Finset (Finset (Fin n)) :=
    Finset.univ.filter fun I : Finset (Fin n) ↦ (Iᶜ.card : ℝ) ≤ 2 * (n : ℝ) ^ (1 - ε)
  have hpart : E ∩ regRowsEvent N ε = ⋃ I ∈ ℱ, (regRowsExactEvent N ε I ∩ E) := by
    dsimp only [ℱ]
    rw [regRowsEvent_eq_biUnion_regRowsExactEvent, Set.inter_iUnion₂]
    simp_rw [Set.inter_comm E]
  have hterm : ∀ I ∈ ℱ, P.real (regRowsExactEvent N ε I ∩ E) ≤
      b * P.real (regRowsExactEvent N ε I) := fun I hI ↦ by
    have hI_card : (Iᶜ.card : ℝ) ≤ 2 * (n : ℝ) ^ (1 - ε) := (Finset.mem_filter.mp hI).2
    have hI_meas := measurableSet_regRowsExactEvent hmeas ε I
    by_cases hpos : P (regRowsExactEvent N ε I) = 0
    · simp [measureReal_def, measure_mono_null Set.inter_subset_left hpos, hpos]
    · rw [measureReal_def, ← cond_mul_eq_inter hI_meas E P, ENNReal.toReal_mul,
        ← measureReal_def, ← measureReal_def]
      exact mul_le_mul_of_nonneg_right (hcond I hI_card hpos) measureReal_nonneg
  have hsum_prob : ∑ I ∈ ℱ, P.real (regRowsExactEvent N ε I) = P.real (regRowsEvent N ε) := by
    dsimp only [ℱ]
    rw [regRowsEvent_eq_biUnion_regRowsExactEvent,
      measureReal_biUnion_finset (pairwiseDisjoint_regRowsExactEvent N ε _)
        fun I _ ↦ measurableSet_regRowsExactEvent hmeas ε I]
  calc P.real (E ∩ regRowsEvent N ε)
      = P.real (⋃ I ∈ ℱ, (regRowsExactEvent N ε I ∩ E)) := by rw [hpart]
    _ ≤ ∑ I ∈ ℱ, P.real (regRowsExactEvent N ε I ∩ E) := measureReal_biUnion_finset_le ℱ _
    _ ≤ ∑ I ∈ ℱ, b * P.real (regRowsExactEvent N ε I) := Finset.sum_le_sum hterm
    _ = b * P.real (regRowsEvent N ε) := by rw [← Finset.mul_sum, hsum_prob]
    _ ≤ b * 1 := mul_le_mul_of_nonneg_left
        ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ) hb
    _ = b := mul_one b

/-- Combined row-regularization total-probability bound: if
`(P[|regRowsExactEvent N ε I]).real E ≤ b` for every good index set `I` with
`|Iᶜ| ≤ 2 * n^{1 - ε}`, then `P.real E ≤ b + 2 * exp(-n^{1 - ε} / 4)`. -/
theorem measureReal_le_add_exp_of_cond_regRowsExactEvent {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {N : Ω → Matrix (Fin n) (Fin n) ℂ}
    {μ : Measure ℂ} (hμ : IsCenteredUnitVarComplexLaw μ) (hN : IsIIDComplexMatrix N μ P)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < (1 : ℝ) / 2) (E : Set Ω) {b : ℝ} (hb : 0 ≤ b)
    (hcond : ∀ I : Finset (Fin n), (Iᶜ.card : ℝ) ≤ 2 * (n : ℝ) ^ (1 - ε) →
      P (regRowsExactEvent N ε I) ≠ 0 → (P[|regRowsExactEvent N ε I]).real E ≤ b) :
    P.real E ≤ b + 2 * Real.exp (-(n : ℝ) ^ (1 - ε) / 4) := by
  have hsub : E ⊆ (E ∩ regRowsEvent N ε) ∪ (regRowsEvent N ε)ᶜ := fun ω hω ↦ by
    by_cases hr : ω ∈ regRowsEvent N ε
    · exact Or.inl ⟨hω, hr⟩
    · exact Or.inr hr
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (add_le_add
    (measureReal_inter_regRowsEvent_le_of_cond (isIIDComplexMatrix_iff.mp hN).1 ε E hb hcond)
    (measureReal_compl_regRowsEvent_le hμ hN hε0 hε1)))

end RowRegularization

/-! ### 4. Frobenius Bound and Operator Norm Tail (`𝒪_β`) -/

section OperatorNormTail

/-- The squared Euclidean spectral operator norm of a complex matrix is bounded above by its
squared Frobenius norm `∑ i, ∑ j, ‖A i j‖²`. -/
theorem l2_opNorm_sq_le_sum_norm_sq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) :
    ‖A‖ ^ 2 ≤ ∑ i : Fin m, ∑ j : Fin n, ‖A i j‖ ^ 2 := by
  let F : ℝ := ∑ i : Fin m, ∑ j : Fin n, ‖A i j‖ ^ 2
  have hF_nn : 0 ≤ F := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hop : ‖A‖ ≤ Real.sqrt F := by
    change ‖A.toEuclideanLin.toContinuousLinearMap‖ ≤ Real.sqrt F
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg F) fun x ↦ ?_
    have hx_sq : ‖A.toEuclideanLin x‖ ^ 2 ≤ F * ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      have hrow : ∀ i : Fin m,
          ‖(A.toEuclideanLin x) i‖ ^ 2 ≤
            (∑ j : Fin n, ‖A i j‖ ^ 2) * ∑ j : Fin n, ‖x j‖ ^ 2 := fun i ↦ by
        have happly : (A.toEuclideanLin x) i = ∑ j : Fin n, A i j * x j := by
          simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
        rw [happly]
        calc ‖∑ j : Fin n, A i j * x j‖ ^ 2
            ≤ (∑ j : Fin n, ‖A i j * x j‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
          _ = (∑ j : Fin n, ‖A i j‖ * ‖x j‖) ^ 2 := by simp_rw [norm_mul]
          _ ≤ (∑ j : Fin n, ‖A i j‖ ^ 2) * ∑ j : Fin n, ‖x j‖ ^ 2 :=
              Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
      exact (Finset.sum_le_sum fun i _ ↦ hrow i).trans_eq (Finset.sum_mul _ _ _).symm
    calc ‖A.toEuclideanLin x‖
        = Real.sqrt (‖A.toEuclideanLin x‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (F * ‖x‖ ^ 2) := Real.sqrt_le_sqrt hx_sq
      _ = Real.sqrt F * ‖x‖ := by rw [Real.sqrt_mul hF_nn, Real.sqrt_sq (norm_nonneg x)]
  exact (pow_le_pow_left₀ (norm_nonneg A) hop 2).trans_eq (Real.sq_sqrt hF_nn)

/-- Markov upper bound on the spectral operator norm of an `n × n` complex random matrix (`n ≥ 1`)
whose entries each have second moment `1`: for any `1 ≤ L`,
`P.real {ω | √L * n ≤ ‖N ω‖} ≤ L⁻¹`. -/
theorem measureReal_opNorm_ge_le_inv_of_unitSecondMoment {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} [NeZero n]
    {N : Ω → Matrix (Fin n) (Fin n) ℂ}
    (hint : ∀ i j, Integrable (fun ω ↦ ‖N ω i j‖ ^ 2) P)
    (hvar : ∀ i j, ∫ ω, ‖N ω i j‖ ^ 2 ∂P = 1) {L : ℝ} (hL : 1 ≤ L) :
    P.real {ω | Real.sqrt L * (n : ℝ) ≤ ‖N ω‖} ≤ L⁻¹ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hL_pos : 0 < L := zero_lt_one.trans_le hL
  have hc_pos : 0 < L * (n : ℝ) ^ 2 := by positivity
  let F : Ω → ℝ := fun ω ↦ ∑ i : Fin n, ∑ j : Fin n, ‖N ω i j‖ ^ 2
  have hF_int : Integrable F P :=
    integrable_sum_aux Finset.univ fun i _ ↦ integrable_sum_aux Finset.univ fun j _ ↦ hint i j
  have hF_exp : ∫ ω, F ω ∂P = (n : ℝ) ^ 2 := by
    dsimp only [F]
    rw [integral_sum_aux Finset.univ fun i _ ↦ integrable_sum_aux Finset.univ fun j _ ↦ hint i j]
    have hrow : ∀ i : Fin n, ∫ ω, (∑ j : Fin n, ‖N ω i j‖ ^ 2) ∂P = (n : ℝ) := fun i ↦ by
      rw [integral_sum_aux Finset.univ fun j _ ↦ hint i j]; simp_rw [hvar i]; simp
    simp_rw [hrow]; simp [sq]
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun _ ↦
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    hF_int (L * (n : ℝ) ^ 2)
  rw [hF_exp] at hmarkov
  have hsub : {ω | Real.sqrt L * (n : ℝ) ≤ ‖N ω‖} ⊆ {ω | L * (n : ℝ) ^ 2 ≤ F ω} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have hsq : L * (n : ℝ) ^ 2 ≤ ‖N ω‖ ^ 2 := by
      calc L * (n : ℝ) ^ 2
          = (Real.sqrt L * (n : ℝ)) ^ 2 := by rw [mul_pow, Real.sq_sqrt hL_pos.le]
        _ ≤ ‖N ω‖ ^ 2 := pow_le_pow_left₀ (by positivity) hω 2
    exact hsq.trans (l2_opNorm_sq_le_sum_norm_sq (N ω))
  exact (measureReal_mono hsub).trans
    (((le_div_iff₀' hc_pos).mpr hmarkov).trans_eq (by field_simp [hn_pos.ne', hL_pos.ne']))

/-- Markov upper bound on the spectral operator norm of an `n × n` i.i.d. centered unit-variance
complex random matrix (`n ≥ 1`): for any `1 ≤ L`, `P.real {ω | √L * n ≤ ‖N ω‖} ≤ L⁻¹`. -/
theorem measureReal_opNorm_ge_le_inv {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} [NeZero n] {N : Ω → Matrix (Fin n) (Fin n) ℂ}
    {μ : Measure ℂ} (hμ : IsCenteredUnitVarComplexLaw μ) (hN : IsIIDComplexMatrix N μ P)
    {L : ℝ} (hL : 1 ≤ L) :
    P.real {ω | Real.sqrt L * (n : ℝ) ≤ ‖N ω‖} ≤ L⁻¹ := by
  rw [isIIDComplexMatrix_iff] at hN
  have hcoord := fun i j ↦ integrable_coord_of_hasLaw hμ (hN.1 i j) (hN.2.2 i j)
  exact measureReal_opNorm_ge_le_inv_of_unitSecondMoment
    (fun i j ↦ (hcoord i j).2.1) (fun i j ↦ (hcoord i j).2.2.2) hL

/-- Operator-norm bound event `𝒪_β := {ω | ‖N ω‖ ≤ β^{-1/2} * n}`. -/
def opNormBoundEvent {Ω : Type*} {n : ℕ} (N : Ω → Matrix (Fin n) (Fin n) ℂ) (β : ℝ) : Set Ω :=
  {ω | ‖N ω‖ ≤ β ^ (-(1 : ℝ) / 2) * (n : ℝ)}

/-- Definitional expansion of `opNormBoundEvent`. -/
theorem opNormBoundEvent_def {Ω : Type*} {n : ℕ} (N : Ω → Matrix (Fin n) (Fin n) ℂ) (β : ℝ) :
    opNormBoundEvent N β = {ω | ‖N ω‖ ≤ β ^ (-(1 : ℝ) / 2) * (n : ℝ)} := by rfl

@[simp, grind =]
theorem mem_opNormBoundEvent {Ω : Type*} {n : ℕ} {N : Ω → Matrix (Fin n) (Fin n) ℂ} {β : ℝ}
    {ω : Ω} :
    ω ∈ opNormBoundEvent N β ↔ ‖N ω‖ ≤ β ^ (-(1 : ℝ) / 2) * (n : ℝ) :=
  Iff.rfl

/-- `opNormBoundEvent N β` is measurable whenever all entries of `N` are measurable. -/
theorem measurableSet_opNormBoundEvent {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {N : Ω → Matrix (Fin n) (Fin n) ℂ} (hmeas : ∀ i j, Measurable fun ω ↦ N ω i j) (β : ℝ) :
    MeasurableSet (opNormBoundEvent N β) :=
  (isClosed_le continuous_norm continuous_const).measurableSet.preimage
    (Matrix.measurable_iff.mpr hmeas)

/-- For `n ≥ 1` and `0 < β ≤ 1`, the complement of `opNormBoundEvent N β` has probability at most
`β`. -/
theorem measureReal_compl_opNormBoundEvent_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} [NeZero n] {N : Ω → Matrix (Fin n) (Fin n) ℂ}
    {μ : Measure ℂ} (hμ : IsCenteredUnitVarComplexLaw μ) (hN : IsIIDComplexMatrix N μ P)
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    P.real (opNormBoundEvent N β)ᶜ ≤ β := by
  have hsqrt : Real.sqrt β⁻¹ = β ^ (-(1 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, Real.inv_rpow hβ0.le, ← Real.rpow_neg hβ0.le]; congr 1; ring
  have hsub : (opNormBoundEvent N β)ᶜ ⊆ {ω | Real.sqrt β⁻¹ * (n : ℝ) ≤ ‖N ω‖} := fun ω hω ↦ by
    simp only [Set.mem_compl_iff, mem_opNormBoundEvent, not_le] at hω
    simp only [Set.mem_ofPred_eq, hsqrt]; exact hω.le
  exact (measureReal_mono hsub).trans
    ((measureReal_opNorm_ge_le_inv hμ hN ((one_le_inv₀ hβ0).mpr hβ1)).trans_eq (inv_inv β))

end OperatorNormTail

end Papers.arxiv_1908_11255
