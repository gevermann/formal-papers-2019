module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sylvain Billiard, Maxime Derex,
   Ludovic Maisonneuve, and Thomas Rey, "Convergence of knowledge in a cultural evolution
   model with population structure, random social learning and credibility biases",
   arXiv:1911.05482 (v1), https://arxiv.org/abs/1911.05482. Original paper copyright (c) 2019
   the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Papers.arxiv_1911_05482.MainResult

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Kernel.Composition.CompProd
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-!
# Zero-Initial-Distance Counterexample for Theorem 2 (`d(k^0, ℳ_ℱ) = 0`)

This file formalizes a concrete counterexample showing why the multiplicative bound in Theorem 2
(Section 3.5 of `arXiv:1911.05482v1`) requires `0 < d(k^0, ℳ_ℱ)`: when `k^0 ∈ ℳ_ℱ`, the threshold
parameter `η = α_*^{2t} d(k^0, ℳ_ℱ)^2 / N` vanishes (`η = 0`), and on `Lip_1([0, 1], [0, 1])`
under Lebesgue measure `ρ_E`, `d(k^1, ℳ_ℱ) > 0` holds with probability `1` for every finite
sample size `m ≥ 1`.

## Main declarations

* `Papers.arxiv_1911_05482.errataLipUnitSet`: `1`-Lipschitz functions `[0, 1] → [0, 1]`, a
  nonempty compact convex hypothesis set in `C(unitInterval, ℝ)`.
* `Papers.arxiv_1911_05482.errataTent`: tent function `x ↦ min 1 (min_j |x - e_j|)` vanishing
  at every sample point `(S j).1`.
* `Papers.arxiv_1911_05482.errataZeroLabelSelector`: Borel-measurable empirical target selector
  on `errataLipUnitSet` returning `errataTent` whenever all sample labels vanish.
* `Papers.arxiv_1911_05482.errata_main_theorem_zero_initial_distance_counterexample`: proof that
  for `N = 2`, `Γ ≡ 1 > 0`, `c_min = 1 > 0`, and `k^0 = (0, 0) ∈ ℳ_ℱ`, we have
  `d(k^0, ℳ_ℱ) = 0` yet `P {ω | d(ω 1, ℳ_ℱ) ≤ A * α_*^1 * d(k^0, ℳ_ℱ)} = 0` for every
  `m ≥ 1` and every `α_*, A : ℝ`.

## Source correspondence

Documents the `d(k^0, ℳ_ℱ) = 0` degeneracy in Theorem 2 (Section 3.5, eq. (3.10) of
`arXiv:1911.05482v1`).

## Formalization notes

* In Section 3.5 (Theorem 2), setting `η = α_*^{2t} d(k^0, ℳ_ℱ)^2 / N` gives `η = 0` whenever
  `k^0 ∈ ℳ_ℱ`, for which eq. (3.10) divides by zero, and on non-atomic non-unique-ERM families
  such as `Lip_1([0, 1], [0, 1])`, `d(k^1, ℳ_ℱ) > 0` holds almost surely for every `m ≥ 1`.
  Requiring `0 < consensusDist ρ_E ℱ k0` in `Papers.arxiv_1911_05482.main_theorem` (or using the
  unconditional additive form `Papers.arxiv_1911_05482.main_theorem_additive` with tolerance
  `ε > 0`) resolves this edge case.
-/

@[expose] public section

open scoped ENNReal NNReal BigOperators Matrix Topology BoundedContinuousFunction ProbabilityTheory
open Filter MeasureTheory ProbabilityTheory

namespace Papers.arxiv_1911_05482

/-! ### 1. Compact convex hypothesis space and tent empirical target selector -/

/-- `1`-Lipschitz functions `[0, 1] → [0, 1]`, a nonempty compact convex hypothesis space in
`C(unitInterval, ℝ)`. -/
def errataLipUnitSet : Set C(unitInterval, ℝ) :=
  {f | LipschitzWith 1 f ∧ ∀ x, f x ∈ Set.Icc (0 : ℝ) 1}

lemma errataLipUnitSet_nonempty : errataLipUnitSet.Nonempty :=
  ⟨0, (LipschitzWith.const 0).weaken zero_le_one, fun _ ↦ ⟨le_rfl, zero_le_one⟩⟩

lemma errataLipUnitSet_convex : Convex ℝ errataLipUnitSet := by
  rintro f hf g hg a b ha hb hab
  refine ⟨?_, fun x ↦ convex_Icc (0 : ℝ) 1 (hf.2 x) (hg.2 x) ha hb hab⟩
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq]
  have h1 : dist (f x) (f y) ≤ dist x y := by
    simpa [NNReal.coe_one, one_mul] using hf.1.dist_le_mul x y
  have h2 : dist (g x) (g y) ≤ dist x y := by
    simpa [NNReal.coe_one, one_mul] using hg.1.dist_le_mul x y
  rw [Real.dist_eq] at h1 h2
  have hsplit : (a • f + b • g) x - (a • f + b • g) y =
      a * (f x - f y) + b * (g x - g y) := by
    simp [smul_eq_mul]
    ring
  rw [hsplit]
  calc
    |a * (f x - f y) + b * (g x - g y)|
      ≤ |a * (f x - f y)| + |b * (g x - g y)| := abs_add_le _ _
    _ = a * |f x - f y| + b * |g x - g y| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * dist x y + b * dist x y :=
        add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
    _ = (a + b) * dist x y := by ring
    _ = dist x y := by rw [hab, one_mul]

lemma errataLipUnitSet_isCompact : IsCompact errataLipUnitSet := by
  let e := ContinuousMap.equivBoundedOfCompact (α := unitInterval) (β := ℝ)
  let A : Set (unitInterval →ᵇ ℝ) := e '' errataLipUnitSet
  have heval : ∀ x : unitInterval, Continuous (fun f : unitInterval →ᵇ ℝ ↦ f x) := fun x ↦
    (continuous_apply x).comp BoundedContinuousFunction.continuous_coe
  have hA_closed : IsClosed A := by
    have heq : A =
        (⋂ (x : unitInterval) (y : unitInterval),
          {f : unitInterval →ᵇ ℝ | dist (f x) (f y) ≤ dist x y}) ∩
        (⋂ x : unitInterval, {f : unitInterval →ᵇ ℝ | f x ∈ Set.Icc (0 : ℝ) 1}) := by
      ext f
      simp only [A, Set.mem_image, errataLipUnitSet, Set.mem_ofPred_eq, Set.mem_inter_iff,
        Set.mem_iInter, LipschitzWith, ENNReal.coe_one, one_mul, edist_dist]
      refine ⟨?_, ?_⟩
      · rintro ⟨g, ⟨hg1, hg2⟩, rfl⟩
        refine ⟨fun x y ↦ ?_, fun x ↦ hg2 x⟩
        exact (ENNReal.ofReal_le_ofReal_iff dist_nonneg).mp (hg1 x y)
      · rintro ⟨h1, h2⟩
        refine ⟨e.symm f, ⟨fun x y ↦ ?_, fun x ↦ h2 x⟩, e.apply_symm_apply f⟩
        exact (ENNReal.ofReal_le_ofReal_iff dist_nonneg).mpr (h1 x y)
    rw [heq]
    refine IsClosed.inter
      (isClosed_iInter fun x ↦ isClosed_iInter fun y ↦
        isClosed_le ((heval x).dist (heval y)) continuous_const)
      (isClosed_iInter fun x ↦ isClosed_Icc.preimage (heval x))
  have hA_comp : IsCompact A :=
    BoundedContinuousFunction.arzela_ascoli₂ (Set.Icc (0 : ℝ) 1) isCompact_Icc A hA_closed
      (fun f x hf ↦ by
        rcases hf with ⟨g, hg, rfl⟩
        exact hg.2 x)
      (fun x ↦ Metric.equicontinuousAt_iff.mpr fun ε hε ↦ ⟨ε, hε, fun y hyx ⟨f, hf⟩ ↦ by
        rcases hf with ⟨g, hg, rfl⟩
        rw [dist_comm] at hyx
        have hle : dist (g x) (g y) ≤ dist x y := by
          simpa [NNReal.coe_one, one_mul] using hg.1.dist_le_mul x y
        exact hle.trans_lt hyx⟩)
  have himg : e.symm '' A = errataLipUnitSet := by
    ext g
    simp [A]
  have hsymm_cont : Continuous e.symm :=
    Metric.continuous_iff.mpr fun _ ε hε ↦ ⟨ε, hε, fun {_} hfg ↦ hfg⟩
  rw [← himg]
  exact hA_comp.image hsymm_cont

/-- Constant `1 / 2` likelihood landscape on `unitInterval × ℝ`. -/
noncomputable def errataHalfLikelihood : LikelihoodLandscape unitInterval ℝ where
  toFun _ _ := 1 / 2
  mem_Icc _ _ := ⟨by norm_num, by norm_num⟩
  at_zero _ := rfl

lemma measurable_errataHalfLikelihood :
    Measurable (Function.uncurry errataHalfLikelihood.toFun) :=
  measurable_const

lemma errataTent_lipschitz {m : ℕ} (hm : 0 < m) (S : Fin m → unitInterval × ℝ) :
    LipschitzWith 1 (fun x : unitInterval ↦
      min 1 (Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩)
        fun j : Fin m ↦ dist x (S j).1)) := by
  have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq]
  set ix : ℝ := Finset.univ.inf' hne fun j : Fin m ↦ dist x (S j).1
  set iy : ℝ := Finset.univ.inf' hne fun j : Fin m ↦ dist y (S j).1
  have hxy : ix - iy ≤ dist x y := by
    rw [sub_le_iff_le_add]
    have hinf_le : ix - dist x y ≤ iy := by
      refine Finset.le_inf' hne (fun j : Fin m ↦ dist y (S j).1) fun j _ ↦ ?_
      have h1 : ix ≤ dist x (S j).1 := Finset.inf'_le _ (Finset.mem_univ j)
      have h2 : dist x (S j).1 ≤ dist x y + dist y (S j).1 := dist_triangle _ _ _
      linarith
    linarith
  have hyx : iy - ix ≤ dist x y := by
    rw [sub_le_iff_le_add]
    have hinf_le : iy - dist x y ≤ ix := by
      refine Finset.le_inf' hne (fun j : Fin m ↦ dist x (S j).1) fun j _ ↦ ?_
      have h1 : iy ≤ dist y (S j).1 := Finset.inf'_le _ (Finset.mem_univ j)
      have h2 : dist y (S j).1 ≤ dist x y + dist x (S j).1 := by
        simpa [dist_comm y x] using dist_triangle y x (S j).1
      linarith
    linarith
  rw [abs_le]
  constructor
  · by_cases hx1 : (1 : ℝ) ≤ ix
    · rw [min_eq_left hx1]
      have hy_le : min (1 : ℝ) iy ≤ 1 := min_le_left _ _
      linarith [dist_nonneg (x := x) (y := y)]
    · have hx1' : ix < 1 := lt_of_not_ge hx1
      rw [min_eq_right hx1'.le]
      have hy_le : min (1 : ℝ) iy ≤ iy := min_le_right _ _
      linarith
  · by_cases hy1 : (1 : ℝ) ≤ iy
    · rw [min_eq_left hy1]
      have hx_le : min (1 : ℝ) ix ≤ 1 := min_le_left _ _
      linarith [dist_nonneg (x := x) (y := y)]
    · have hy1' : iy < 1 := lt_of_not_ge hy1
      rw [min_eq_right hy1'.le]
      have hx_le : min (1 : ℝ) ix ≤ ix := min_le_right _ _
      linarith

/-- Tent function `x ↦ min 1 (min_{j} |x - e_j|)` vanishing at all sample points `(S j).1` while
remaining in `errataLipUnitSet`. -/
noncomputable def errataTent {m : ℕ} (hm : 0 < m) (S : Fin m → unitInterval × ℝ) :
    C(unitInterval, ℝ) where
  toFun x :=
    min 1 (Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩)
      fun j : Fin m ↦ dist x (S j).1)
  continuous_toFun := (errataTent_lipschitz hm S).continuous

lemma errataTent_mem {m : ℕ} (hm : 0 < m) (S : Fin m → unitInterval × ℝ) :
    errataTent hm S ∈ errataLipUnitSet := by
  have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩
  refine ⟨errataTent_lipschitz hm S, fun x ↦ ⟨?_, min_le_left _ _⟩⟩
  exact le_min zero_le_one (Finset.le_inf' hne _ fun _ _ ↦ dist_nonneg)

lemma errataTent_apply_sample {m : ℕ} (hm : 0 < m) (S : Fin m → unitInterval × ℝ) (j : Fin m) :
    errataTent hm S (S j).1 = 0 := by
  have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩
  have hle : (Finset.univ.inf' hne fun l : Fin m ↦ dist (S j).1 (S l).1) ≤ 0 := by
    have h1 := Finset.inf'_le (f := fun l : Fin m ↦ dist (S j).1 (S l).1) (Finset.mem_univ j)
    rw [dist_self] at h1
    exact h1
  have hge : 0 ≤ Finset.univ.inf' hne fun l : Fin m ↦ dist (S j).1 (S l).1 :=
    Finset.le_inf' hne _ fun _ _ ↦ dist_nonneg
  have heq0 : (Finset.univ.inf' hne fun l : Fin m ↦ dist (S j).1 (S l).1) = 0 :=
    le_antisymm hle hge
  change min 1 (Finset.univ.inf' hne fun l : Fin m ↦ dist (S j).1 (S l).1) = 0
  rw [heq0]
  norm_num

private lemma continuous_errataTent {m : ℕ} (hm : 0 < m) : Continuous (errataTent hm) := by
  rw [Metric.continuous_iff]
  intro S ε hε
  refine ⟨ε, hε, fun {S'} hS' ↦ ?_⟩
  rw [ContinuousMap.dist_lt_iff hε]
  intro x
  have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩
  set ix : ℝ := Finset.univ.inf' hne fun j : Fin m ↦ dist x (S j).1
  set iy : ℝ := Finset.univ.inf' hne fun j : Fin m ↦ dist x (S' j).1
  have hj_le : ∀ j : Fin m, dist (S j).1 (S' j).1 < ε := fun j ↦ by
    rw [dist_comm (S j).1 (S' j).1]
    exact (le_max_left _ _).trans_lt ((dist_le_pi_dist S' S j).trans_lt hS')
  have hxy : ix - iy < ε := by
    rcases Finset.exists_mem_eq_inf' hne (fun j : Fin m ↦ dist x (S' j).1) with ⟨j, _, hj_eq⟩
    have hix : ix ≤ dist x (S j).1 := Finset.inf'_le _ (Finset.mem_univ j)
    have htri : dist x (S j).1 ≤ dist x (S' j).1 + dist (S' j).1 (S j).1 := dist_triangle _ _ _
    rw [dist_comm (S' j).1 (S j).1] at htri
    linarith [hj_le j]
  have hyx : iy - ix < ε := by
    rcases Finset.exists_mem_eq_inf' hne (fun j : Fin m ↦ dist x (S j).1) with ⟨j, _, hj_eq⟩
    have hiy : iy ≤ dist x (S' j).1 := Finset.inf'_le _ (Finset.mem_univ j)
    have htri : dist x (S' j).1 ≤ dist x (S j).1 + dist (S j).1 (S' j).1 := dist_triangle _ _ _
    linarith [hj_le j]
  rw [Real.dist_eq]
  change |min (1 : ℝ) iy - min (1 : ℝ) ix| < ε
  rw [abs_lt]
  constructor
  · by_cases hy1 : (1 : ℝ) ≤ iy
    · rw [min_eq_left hy1]
      have hx_le : min (1 : ℝ) ix ≤ 1 := min_le_left _ _
      linarith
    · have hy1' : iy < 1 := lt_of_not_ge hy1
      rw [min_eq_right hy1'.le]
      have hx_le : min (1 : ℝ) ix ≤ ix := min_le_right _ _
      linarith
  · by_cases hx1 : (1 : ℝ) ≤ ix
    · rw [min_eq_left hx1]
      have hy_le : min (1 : ℝ) iy ≤ 1 := min_le_left _ _
      linarith
    · have hx1' : ix < 1 := lt_of_not_ge hx1
      rw [min_eq_right hx1'.le]
      have hy_le : min (1 : ℝ) iy ≤ iy := min_le_right _ _
      linarith

/-- Measurable empirical target selector on `errataLipUnitSet` returning `errataTent hm S` whenever
all sample labels vanish, and `ermSelector` otherwise. -/
noncomputable def errataZeroLabelSelector {m : ℕ} (hm : 0 < m)
    (S : Fin m → unitInterval × ℝ) : C(unitInterval, ℝ) :=
  @ite _ (∀ j : Fin m, (S j).2 = 0) (Classical.propDecidable _)
    (errataTent hm S)
    (ermSelector errataLipUnitSet_nonempty errataLipUnitSet_isCompact m S)

lemma measurable_errataZeroLabelSelector {m : ℕ} (hm : 0 < m) :
    Measurable (errataZeroLabelSelector hm) := by
  have hset : MeasurableSet {S : Fin m → unitInterval × ℝ | ∀ j : Fin m, (S j).2 = 0} := by
    have heq : {S : Fin m → unitInterval × ℝ | ∀ j : Fin m, (S j).2 = 0} =
        ⋂ j : Fin m, (fun S : Fin m → unitInterval × ℝ ↦ (S j).2) ⁻¹' {0} := by
      ext S; simp
    rw [heq]
    exact MeasurableSet.iInter fun j ↦
      (measurable_snd.comp (measurable_pi_apply j)) (measurableSet_singleton 0)
  exact Measurable.ite hset (continuous_errataTent hm).measurable
    (measurable_ermSelector errataLipUnitSet_nonempty errataLipUnitSet_isCompact m)

lemma errataZeroLabelSelector_isEmpiricalTarget {m : ℕ} (hm : 0 < m)
    (S : Fin m → unitInterval × ℝ) :
    IsEmpiricalTarget S errataLipUnitSet (errataZeroLabelSelector hm S) := by
  unfold errataZeroLabelSelector
  split_ifs with hz
  · refine ⟨errataTent_mem hm S, fun g _ ↦ ?_⟩
    have h0 : empiricalError S (errataTent hm S) = 0 := by
      rw [empiricalError_def]
      have hsum : ∑ j : Fin m, ‖errataTent hm S (S j).1 - (S j).2‖ ^ 2 = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by simp [errataTent_apply_sample hm S j, hz j]
      simp only [hsum, mul_zero]
    rw [h0]
    exact empiricalError_nonneg S g
  · exact ermSelector_isEmpiricalTarget errataLipUnitSet_nonempty errataLipUnitSet_isCompact m S

/-! ### 2. Zero-initial-distance counterexample to `th:main` -/

private lemma errataTent_ne_of_not_mem {m : ℕ} (hm : 0 < m)
    (x0 x1 : Fin m → unitInterval)
    (hnot : x1 ⟨0, hm⟩ ∉ Finset.univ.image x0) :
    errataTent hm (fun j ↦ (x0 j, (0 : ℝ))) ≠ errataTent hm (fun j ↦ (x1 j, (0 : ℝ))) := by
  intro heq
  have hval1 : errataTent hm (fun j ↦ (x1 j, (0 : ℝ))) (x1 ⟨0, hm⟩) = 0 :=
    errataTent_apply_sample hm (fun j ↦ (x1 j, (0 : ℝ))) ⟨0, hm⟩
  have hval0 : 0 < errataTent hm (fun j ↦ (x0 j, (0 : ℝ))) (x1 ⟨0, hm⟩) := by
    have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
      Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩
    change 0 < min (1 : ℝ) (Finset.univ.inf' hne fun j : Fin m ↦ dist (x1 ⟨0, hm⟩) (x0 j))
    refine lt_min zero_lt_one ?_
    rw [Finset.lt_inf'_iff]
    intro j _
    refine dist_pos.mpr fun hxj ↦ hnot ?_
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hxj.symm⟩
  have hsame := congrFun (congrArg DFunLike.coe heq) (x1 ⟨0, hm⟩)
  linarith

private lemma consensusDist_errataLipUnitSet_pos_of_ne {f0 f1 : C(unitInterval, ℝ)}
    (hf0 : f0 ∈ errataLipUnitSet) (hf1 : f1 ∈ errataLipUnitSet) (hne : f0 ≠ f1) :
    0 < consensusDist volume errataLipUnitSet ![f0, f1] := by
  have hpos_nn : 0 ≤ consensusDist volume errataLipUnitSet ![f0, f1] := by
    rw [consensusDist_eq_profileOscillation volume (by norm_num : 0 < 2) errataLipUnitSet_convex
      (fun i ↦ by fin_cases i <;> assumption)]
    exact Real.sqrt_nonneg _
  refine lt_of_le_of_ne hpos_nn (Ne.symm fun h0 ↦ hne ?_)
  rw [consensusDist_eq_profileOscillation volume (by norm_num : 0 < 2) errataLipUnitSet_convex
    (fun i ↦ by fin_cases i <;> assumption), profileOscillation_def] at h0
  have hint_nn : 0 ≤ ∫ e : unitInterval, vecSpan (fun i : Fin 2 ↦ ![f0, f1] i e) ^ 2 ∂volume :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hint0 : ∫ e : unitInterval, vecSpan (fun i : Fin 2 ↦ ![f0, f1] i e) ^ 2 ∂volume = 0 := by
    have hsq := congrArg (fun x : ℝ ↦ x ^ 2) h0
    simpa [Real.sq_sqrt hint_nn] using hsq
  have hcont : Continuous (fun e : unitInterval ↦ vecSpan (fun i : Fin 2 ↦ ![f0, f1] i e) ^ 2) :=
    (continuous_vecSpan.comp (continuous_pi fun i ↦ (![f0, f1] i).continuous)).pow 2
  have hae : (fun e : unitInterval ↦ vecSpan (fun i : Fin 2 ↦ ![f0, f1] i e) ^ 2) =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) (hcont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))).mp hint0
  have hall_eq : ∀ e : unitInterval, vecSpan (fun i : Fin 2 ↦ ![f0, f1] i e) ^ 2 = 0 := by
    intro e0
    by_contra hne0
    have hg_pos : 0 < vecSpan (fun i : Fin 2 ↦ ![f0, f1] i e0) ^ 2 :=
      lt_of_le_of_ne (sq_nonneg _) (Ne.symm hne0)
    set c : ℝ := (vecSpan (fun i : Fin 2 ↦ ![f0, f1] i e0) ^ 2) / 2
    have hc_pos : 0 < c := half_pos hg_pos
    have hopen : IsOpen {e : unitInterval | c < vecSpan (fun i : Fin 2 ↦ ![f0, f1] i e) ^ 2} :=
      isOpen_lt continuous_const hcont
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hopen e0 (half_lt_self hg_pos)
    set a : ℝ := max 0 ((e0 : ℝ) - r / 2)
    set b : ℝ := min 1 ((e0 : ℝ) + r / 2)
    have ha0 : 0 ≤ a := le_max_left _ _
    have hb1 : b ≤ 1 := min_le_left _ _
    have hab : a < b := by
      have he0_0 : (0 : ℝ) ≤ e0 := e0.2.1
      have he0_1 : (e0 : ℝ) ≤ 1 := e0.2.2
      dsimp only [a, b]
      rw [max_lt_iff, lt_min_iff, lt_min_iff]
      exact ⟨⟨zero_lt_one, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    have hsub_ball : Set.Icc a b ⊆ Subtype.val '' Metric.ball e0 r := by
      intro x hx
      have hx01 : x ∈ Set.Icc (0 : ℝ) 1 := ⟨ha0.trans hx.1, hx.2.trans hb1⟩
      refine ⟨⟨x, hx01⟩, ?_, rfl⟩
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
      have hxa : (e0 : ℝ) - r / 2 ≤ x := (le_max_right _ _).trans hx.1
      have hxb : x ≤ (e0 : ℝ) + r / 2 := hx.2.trans (min_le_right _ _)
      constructor <;> linarith
    have hvol_pos : 0 < (volume : Measure unitInterval) (Metric.ball e0 r) := by
      rw [unitInterval.volume_def, Measure.comap_apply Subtype.val Subtype.coe_injective
        (fun s hs ↦ MeasurableSet.subtype_image measurableSet_Icc hs) _
        Metric.isOpen_ball.measurableSet]
      refine lt_of_lt_of_le ?_ (measure_mono hsub_ball)
      rw [Real.volume_Icc, ENNReal.ofReal_pos]
      linarith
    have hae_ne :
        ¬ ((fun e : unitInterval ↦ vecSpan (fun i : Fin 2 ↦ ![f0, f1] i e) ^ 2) =ᵐ[volume] 0) := by
      intro hae0
      have hnull : (volume : Measure unitInterval)
          {e : unitInterval | vecSpan (fun i : Fin 2 ↦ ![f0, f1] i e) ^ 2 ≠ 0} = 0 :=
        ae_iff.mp hae0
      have hball_sub : Metric.ball e0 r ⊆
          {e : unitInterval | vecSpan (fun i : Fin 2 ↦ ![f0, f1] i e) ^ 2 ≠ 0} := fun e he ↦
        ne_of_gt (hc_pos.trans (hr_sub he))
      exact hvol_pos.ne' (measure_mono_null hball_sub hnull)
    exact hae_ne hae
  ext e
  have hvs0 : vecSpan (fun i : Fin 2 ↦ ![f0, f1] i e) = 0 :=
    sq_eq_zero_iff.mp (hall_eq e)
  have hle : dist (f0 e) (f1 e) ≤ vecSpan (fun i : Fin 2 ↦ ![f0, f1] i e) := by
    have h01 := norm_sub_le_vecSpan (fun i : Fin 2 ↦ ![f0, f1] i e) 0 1
    simpa [Real.dist_eq] using h01
  have hd0 : dist (f0 e) (f1 e) = 0 := le_antisymm (hle.trans_eq hvs0) dist_nonneg
  exact dist_eq_zero.mp hd0

/-- **Counterexample to `th:main` when `d(k^0, ℳ_ℱ) = 0` (Section 3.5)**:
on `ℰ = [0, 1]`, `V = ℝ`, `ρ_E = μ_E = volume`, `N = 2`, `Γ ≡ 1 > 0`, `c_min = 1 > 0`, and
`ℱ = errataLipUnitSet` (`1`-Lipschitz maps `[0, 1] → [0, 1]`), the zero consensus profile
`k^0 = (0, 0)` satisfies `d(k^0, ℳ_ℱ) = 0`, yet for every `m ≥ 1` and every `α_*, A ≥ 0`,
`P {ω | d(ω 1, ℳ_ℱ) ≤ A * α_*^1 * d(k^0, ℳ_ℱ)} = 0`. -/
theorem errata_main_theorem_zero_initial_distance_counterexample :
    let Γ : Matrix (Fin 2) (Fin 2) ℝ := fun _ _ ↦ 1
    let k0 : Fin 2 → C(unitInterval, ℝ) := fun _ ↦ 0
    (∀ i, k0 i ∈ errataLipUnitSet) ∧
      consensusDist volume errataLipUnitSet k0 = 0 ∧
      ∀ {m : ℕ} (hm : 0 < m) (α_star A : ℝ),
        (socialLearningTrajMeasure volume volume (fun _ ↦ 0) measurable_const
          errataHalfLikelihood measurable_errataHalfLikelihood (by norm_num : 0 < 2) Γ
          (fun _ _ ↦ zero_le_one) 1 m
          (errataZeroLabelSelector hm) (measurable_errataZeroLabelSelector hm) k0).real
          {ω | consensusDist volume errataLipUnitSet (ω 1) ≤
            A * α_star ^ 1 * consensusDist volume errataLipUnitSet k0} = 0 := by
  intro Γ k0
  have hk0_mem : ∀ i, k0 i ∈ errataLipUnitSet := fun _ ↦
    ⟨(LipschitzWith.const 0).weaken zero_le_one, fun _ ↦ ⟨le_rfl, zero_le_one⟩⟩
  have hd0 : consensusDist volume errataLipUnitSet k0 = 0 := by
    refine le_antisymm ?_ ?_
    · exact (consensusDist_le_profileDist volume k0
        (const_mem_sharedKnowledgeContSet (hk0_mem 0) 2)).trans_eq (profileDist_self volume k0)
    · rw [consensusDist_eq_profileOscillation volume (by norm_num : 0 < 2)
        errataLipUnitSet_convex hk0_mem]
      exact Real.sqrt_nonneg _
  refine ⟨hk0_mem, hd0, fun {m} hm α_star A ↦ ?_⟩
  rw [hd0, mul_zero]
  set P := socialLearningTrajMeasure volume volume (fun _ ↦ 0) measurable_const
    errataHalfLikelihood measurable_errataHalfLikelihood (by norm_num : 0 < 2) Γ
    (fun _ _ ↦ zero_le_one) 1 m
    (errataZeroLabelSelector hm) (measurable_errataZeroLabelSelector hm) k0
  let _ : ∀ n : ℕ, IsMarkovKernel
      (socialLearningHistoryKernel volume volume (fun _ ↦ 0) measurable_const
        errataHalfLikelihood measurable_errataHalfLikelihood Γ 1 m
        (errataZeroLabelSelector hm) (measurable_errataZeroLabelSelector hm) n) :=
    isMarkovKernel_socialLearningHistoryKernel volume volume (fun _ ↦ 0) measurable_const
      errataHalfLikelihood measurable_errataHalfLikelihood (by norm_num : 0 < 2) Γ
      (fun _ _ ↦ zero_le_one) 1 m
      (errataZeroLabelSelector hm) (measurable_errataZeroLabelSelector hm)
  have _ : IsMarkovKernel
      (socialLearningStepKernel volume volume (fun _ ↦ 0) measurable_const
        errataHalfLikelihood measurable_errataHalfLikelihood Γ 1 m
        (errataZeroLabelSelector hm) (measurable_errataZeroLabelSelector hm)) :=
    isMarkovKernel_socialLearningStepKernel volume volume (fun _ ↦ 0) measurable_const
      errataHalfLikelihood measurable_errataHalfLikelihood (by norm_num : 0 < 2) Γ
      (fun _ _ ↦ zero_le_one) 1 m
      (errataZeroLabelSelector hm) (measurable_errataZeroLabelSelector hm)
  set B : Set (Fin 2 → C(unitInterval, ℝ)) :=
    {k' | consensusDist volume errataLipUnitSet k' ≤ 0}
  have hB_meas : MeasurableSet B :=
    measurableSet_le (measurable_consensusDist volume errataLipUnitSet_nonempty) measurable_const
  have hmap1 : P.map (fun ω ↦ ω 1) =
      socialLearningStepKernel volume volume (fun _ ↦ 0) measurable_const
        errataHalfLikelihood measurable_errataHalfLikelihood Γ 1 m
        (errataZeroLabelSelector hm) (measurable_errataZeroLabelSelector hm) k0 := by
    ext E hE
    have hcomp : P.map (fun ω ↦ (Preorder.frestrictLe 0 ω, ω 1)) =
        P.map (Preorder.frestrictLe 0) ⊗ₘ
          socialLearningHistoryKernel volume volume (fun _ ↦ 0) measurable_const
            errataHalfLikelihood measurable_errataHalfLikelihood Γ 1 m
            (errataZeroLabelSelector hm) (measurable_errataZeroLabelSelector hm) 0 := by
      dsimp only [P]
      rw [socialLearningTrajMeasure_def]
      exact Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure.symm
    have h1 : P.map (fun ω ↦ ω 1) E =
        (P.map (fun ω ↦ (Preorder.frestrictLe 0 ω, ω 1))) (Set.univ ×ˢ E) := by
      rw [Measure.map_apply (measurable_pi_apply 1) hE,
        Measure.map_apply ((Preorder.measurable_frestrictLe 0).prodMk (measurable_pi_apply 1))
          (MeasurableSet.univ.prod hE)]
      congr 1
      ext ω
      simp
    have _ : IsProbabilityMeasure (P.map (Preorder.frestrictLe 0)) := inferInstance
    rw [h1, hcomp, Measure.compProd_apply (MeasurableSet.univ.prod hE)]
    have hslice : ∀ h : Π _ : Finset.Iic 0, Fin 2 → C(unitInterval, ℝ),
        Prod.mk h ⁻¹' (Set.univ ×ˢ E) = E := fun _ ↦ by ext k'; simp
    simp_rw [hslice, socialLearningHistoryKernel_apply]
    have hproj :
        (P.map (Preorder.frestrictLe 0)).map
            (fun h : Π _ : Finset.Iic 0, Fin 2 → C(unitInterval, ℝ) ↦
              h ⟨0, Finset.mem_Iic.mpr le_rfl⟩) =
          Measure.dirac k0 := by
      have hmap_comp :
          (P.map (Preorder.frestrictLe 0)).map
            (fun h : Π _ : Finset.Iic 0, Fin 2 → C(unitInterval, ℝ) ↦
              h ⟨0, Finset.mem_Iic.mpr le_rfl⟩) =
          P.map (fun ω : ℕ → Fin 2 → C(unitInterval, ℝ) ↦ ω 0) :=
        Measure.map_map (measurable_pi_apply (⟨0, Finset.mem_Iic.mpr le_rfl⟩ : Finset.Iic 0))
          (Preorder.measurable_frestrictLe 0)
      rw [hmap_comp]
      exact socialLearningTrajMeasure_map_zero volume volume (fun _ ↦ 0) measurable_const
        errataHalfLikelihood measurable_errataHalfLikelihood (by norm_num : 0 < 2) Γ
        (fun _ _ ↦ zero_le_one) 1 m
        (errataZeroLabelSelector hm) (measurable_errataZeroLabelSelector hm) k0
    have hstep_meas : Measurable (fun k : Fin 2 → C(unitInterval, ℝ) ↦
        (socialLearningStepKernel volume volume (fun _ ↦ 0) measurable_const
          errataHalfLikelihood measurable_errataHalfLikelihood Γ 1 m
          (errataZeroLabelSelector hm) (measurable_errataZeroLabelSelector hm) k) E) :=
      Kernel.measurable_coe _ hE
    have hπ0 : Measurable
        (fun h : Π _ : Finset.Iic 0, Fin 2 → C(unitInterval, ℝ) ↦
          h ⟨0, Finset.mem_Iic.mpr le_rfl⟩) :=
      measurable_pi_apply (⟨0, Finset.mem_Iic.mpr le_rfl⟩ : Finset.Iic 0)
    have hlin := lintegral_map (μ := P.map (Preorder.frestrictLe 0)) hstep_meas hπ0
    rw [← hlin, hproj, lintegral_dirac' _ hstep_meas]
  have hmeas_k0 : ∀ i : Fin 2,
      socialLearningMeasureKernel volume volume (fun _ ↦ 0) measurable_const
        errataHalfLikelihood measurable_errataHalfLikelihood Γ 1 i k0 =
      (volume : Measure unitInterval).map (fun e : unitInterval ↦ (e, (0 : ℝ))) := by
    intro i
    rw [socialLearningMeasureKernel_apply, socialLearningMeasure_def]
    have hterm : ∀ j : Fin 2,
        ((volume : Measure unitInterval).map fun e : unitInterval ↦
          (e, (k0 j : unitInterval → ℝ) e)) =
        (volume : Measure unitInterval).map (fun e : unitInterval ↦ (e, (0 : ℝ))) := fun _ ↦ rfl
    simp_rw [hterm, ← Finset.sum_smul]
    have hsto_mem :
        socialLearningMatrix Γ
          (credibilityMatrix volume (fun _ ↦ 0) errataHalfLikelihood
            (fun l ↦ (k0 l : unitInterval → ℝ)) 1) ∈ Matrix.rowStochastic ℝ (Fin 2) :=
      socialLearningMatrix_mem_rowStochastic (by norm_num : 0 < 2)
        (fun _ _ ↦ zero_le_one)
        (fun a b ↦ (rawCredibility_nonneg _ _ _ _ a b).trans (le_max_left _ _))
    have hsto := Matrix.mem_rowStochastic_iff_sum.mp hsto_mem
    have hsum1 : ∑ j : Fin 2,
        ENNReal.ofReal (socialLearningMatrix Γ
          (credibilityMatrix volume (fun _ ↦ 0) errataHalfLikelihood
            (fun l ↦ (k0 l : unitInterval → ℝ)) 1) i j) = 1 := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ hsto.1 i j), hsto.2 i, ENNReal.ofReal_one]
    rw [hsum1, one_smul]
  have hstep_B :
      (socialLearningStepKernel volume volume (fun _ ↦ 0) measurable_const
        errataHalfLikelihood measurable_errataHalfLikelihood Γ 1 m
        (errataZeroLabelSelector hm) (measurable_errataZeroLabelSelector hm) k0) B = 0 := by
    rw [socialLearningStepKernel_apply volume volume (fun _ ↦ 0) measurable_const
      errataHalfLikelihood measurable_errataHalfLikelihood (by norm_num : 0 < 2) Γ
      (fun _ _ ↦ zero_le_one) 1 m
      (errataZeroLabelSelector hm) (measurable_errataZeroLabelSelector hm) k0]
    have hmx_meas :
        Measurable (fun x : Fin m → unitInterval ↦ fun j : Fin m ↦ (x j, (0 : ℝ))) :=
      measurable_pi_iff.mpr fun j ↦ (measurable_pi_apply j).prodMk measurable_const
    have hm_emb : Measurable (fun X : Fin 2 → Fin m → unitInterval ↦
        fun i : Fin 2 ↦ errataZeroLabelSelector hm (fun j ↦ (X i j, (0 : ℝ)))) :=
      measurable_pi_iff.mpr fun i ↦
        (measurable_errataZeroLabelSelector hm).comp (hmx_meas.comp (measurable_pi_apply i))
    have hpi_eq :
        (Measure.pi fun i : Fin 2 ↦
          (Measure.pi fun _ : Fin m ↦
            socialLearningMeasure
              (socialLearningMatrix Γ
                (credibilityMatrix volume (fun _ ↦ 0) errataHalfLikelihood
                  (fun l ↦ (k0 l : unitInterval → ℝ)) 1))
              volume (fun l ↦ (k0 l : unitInterval → ℝ)) i).map
            (errataZeroLabelSelector hm)) =
        (Measure.pi fun _ : Fin 2 ↦
          Measure.pi fun _ : Fin m ↦ (volume : Measure unitInterval)).map
            (fun X : Fin 2 → Fin m → unitInterval ↦
              fun i : Fin 2 ↦ errataZeroLabelSelector hm (fun j ↦ (X i j, (0 : ℝ)))) := by
      have hmeas_i : ∀ i : Fin 2,
          socialLearningMeasure
            (socialLearningMatrix Γ
              (credibilityMatrix volume (fun _ ↦ 0) errataHalfLikelihood
                (fun l ↦ (k0 l : unitInterval → ℝ)) 1))
            volume (fun l ↦ (k0 l : unitInterval → ℝ)) i =
          (volume : Measure unitInterval).map (fun e : unitInterval ↦ (e, (0 : ℝ))) :=
        hmeas_k0
      simp_rw [hmeas_i]
      refine Measure.pi_eq fun s hs ↦ ?_
      rw [Measure.map_apply hm_emb (MeasurableSet.univ_pi hs)]
      have hpre :
          (fun X : Fin 2 → Fin m → unitInterval ↦
              fun i : Fin 2 ↦ errataZeroLabelSelector hm (fun j ↦ (X i j, (0 : ℝ)))) ⁻¹'
            (Set.univ.pi s) =
          Set.univ.pi fun i : Fin 2 ↦
            {x : Fin m → unitInterval |
              errataZeroLabelSelector hm (fun j ↦ (x j, (0 : ℝ))) ∈ s i} := by
        ext X; simp
      rw [hpre, Measure.pi_pi]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [Measure.map_apply (measurable_errataZeroLabelSelector hm) (hs i)]
      have hinner_pi :
          (Measure.pi fun _ : Fin m ↦
            (volume : Measure unitInterval).map (fun e : unitInterval ↦ (e, (0 : ℝ)))) =
          (Measure.pi fun _ : Fin m ↦ (volume : Measure unitInterval)).map
            (fun x : Fin m → unitInterval ↦ fun j : Fin m ↦ (x j, (0 : ℝ))) := by
        refine Measure.pi_eq fun t ht ↦ ?_
        rw [Measure.map_apply hmx_meas (MeasurableSet.univ_pi ht)]
        have hpre_x :
            (fun x : Fin m → unitInterval ↦ fun j : Fin m ↦ (x j, (0 : ℝ))) ⁻¹' (Set.univ.pi t) =
              Set.univ.pi fun j : Fin m ↦ (fun e : unitInterval ↦ (e, (0 : ℝ))) ⁻¹' t j := by
          ext x; simp
        rw [hpre_x, Measure.pi_pi]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        exact (Measure.map_apply (measurable_id.prodMk measurable_const) (ht j)).symm
      rw [hinner_pi, Measure.map_apply hmx_meas
        ((measurable_errataZeroLabelSelector hm) (hs i))]
      rfl
    rw [hpi_eq, Measure.map_apply hm_emb hB_meas]
    let badX : Set (Fin 2 → Fin m → unitInterval) :=
      {X | X 1 ⟨0, hm⟩ ∈ Finset.univ.image (X 0)}
    have hbadX_meas : MeasurableSet badX := by
      have heq : badX = ⋃ j : Fin m,
          {X : Fin 2 → Fin m → unitInterval | X 1 ⟨0, hm⟩ = X 0 j} := by
        ext X
        simp [badX, eq_comm]
      rw [heq]
      exact MeasurableSet.iUnion fun j ↦
        measurableSet_eq_fun
          ((measurable_pi_apply (⟨0, hm⟩ : Fin m)).comp (measurable_pi_apply 1))
          ((measurable_pi_apply j).comp (measurable_pi_apply 0))
    have hsub_bad :
        (fun X : Fin 2 → Fin m → unitInterval ↦
            fun i : Fin 2 ↦ errataZeroLabelSelector hm (fun j ↦ (X i j, (0 : ℝ)))) ⁻¹' B ⊆
          badX := by
      intro X hX
      by_contra hnot
      have hsel : ∀ i : Fin 2,
          errataZeroLabelSelector hm (fun j ↦ (X i j, (0 : ℝ))) =
            errataTent hm (fun j ↦ (X i j, (0 : ℝ))) := fun i ↦ by
        simp [errataZeroLabelSelector]
      have hne_tent := errataTent_ne_of_not_mem hm (X 0) (X 1) hnot
      have hpos := consensusDist_errataLipUnitSet_pos_of_ne
        (errataTent_mem hm _) (errataTent_mem hm _) hne_tent
      have hprof_eq :
          (fun i : Fin 2 ↦ errataTent hm (fun j ↦ (X i j, (0 : ℝ)))) =
            ![errataTent hm (fun j ↦ (X 0 j, (0 : ℝ))),
              errataTent hm (fun j ↦ (X 1 j, (0 : ℝ)))] := by
        ext i; fin_cases i <;> rfl
      have hX' : consensusDist volume errataLipUnitSet
          ![errataTent hm (fun j ↦ (X 0 j, (0 : ℝ))),
            errataTent hm (fun j ↦ (X 1 j, (0 : ℝ)))] ≤ 0 := by
        simpa [B, hsel, hprof_eq] using hX
      linarith
    refine measure_mono_null hsub_bad ?_
    have hm_pair : Measurable
        (fun p : (Fin m → unitInterval) × (Fin m → unitInterval) ↦ ![p.1, p.2]) :=
      measurable_pi_iff.mpr fun i ↦ by fin_cases i <;> [exact measurable_fst; exact measurable_snd]
    have hsplit :
        (Measure.pi fun _ : Fin 2 ↦
          Measure.pi fun _ : Fin m ↦ (volume : Measure unitInterval)) =
        ((Measure.pi fun _ : Fin m ↦ (volume : Measure unitInterval)).prod
          (Measure.pi fun _ : Fin m ↦ (volume : Measure unitInterval))).map
            (fun p : (Fin m → unitInterval) × (Fin m → unitInterval) ↦ ![p.1, p.2]) := by
      refine Measure.pi_eq fun s hs ↦ ?_
      rw [Measure.map_apply hm_pair (MeasurableSet.univ_pi hs)]
      have hpre_p :
          (fun p : (Fin m → unitInterval) × (Fin m → unitInterval) ↦ ![p.1, p.2]) ⁻¹'
            (Set.univ.pi s) = s 0 ×ˢ s 1 := by
        ext p
        simp [Fin.forall_fin_two]
      rw [hpre_p, Measure.prod_prod, Fin.prod_univ_two]
    rw [hsplit, Measure.map_apply hm_pair hbadX_meas]
    refine (Measure.measure_prod_null (hm_pair hbadX_meas)).mpr (ae_of_all _ fun x0 ↦ ?_)
    dsimp only
    have hslice_x0 :
        Prod.mk x0 ⁻¹'
          ((fun p : (Fin m → unitInterval) × (Fin m → unitInterval) ↦ ![p.1, p.2]) ⁻¹' badX) =
        (fun x1 : Fin m → unitInterval ↦ x1 ⟨0, hm⟩) ⁻¹'
          (Finset.univ.image x0 : Set unitInterval) := by
      ext x1; simp [badX]
    rw [hslice_x0, ← Measure.map_apply (measurable_pi_apply (⟨0, hm⟩ : Fin m))
      (Finset.finite_toSet (Finset.univ.image x0)).measurableSet]
    have hmarg :
        (Measure.pi fun _ : Fin m ↦ (volume : Measure unitInterval)).map
          (fun x1 : Fin m → unitInterval ↦ x1 ⟨0, hm⟩) = (volume : Measure unitInterval) :=
      (measurePreserving_eval (fun _ : Fin m ↦ (volume : Measure unitInterval)) ⟨0, hm⟩).map_eq
    rw [hmarg]
    exact (Finset.finite_toSet _).measure_zero volume
  rw [measureReal_def]
  have hpre_B :
      {ω : ℕ → Fin 2 → C(unitInterval, ℝ) | consensusDist volume errataLipUnitSet (ω 1) ≤ 0} =
        (fun ω ↦ ω 1) ⁻¹' B := rfl
  rw [hpre_B, ← Measure.map_apply (measurable_pi_apply 1) hB_meas, hmap1, hstep_B,
    ENNReal.toReal_zero]

end Papers.arxiv_1911_05482
