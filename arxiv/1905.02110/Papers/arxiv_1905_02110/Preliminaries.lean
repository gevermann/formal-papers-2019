module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shima Bab Hadiashar, Ashwin Nayak, "On the
   Entanglement Cost of One-Shot Compression", arXiv:1905.02110,
   https://arxiv.org/abs/1905.02110, DOI: https://doi.org/10.22331/q-2020-06-25-286. Original
   paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1905_02110.Defs

import CslibFrontier.Foundations.LinearAlgebra.Matrix.PolarDecomposition
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import CslibFrontier.Foundations.Quantum.DensityMatrix.PartialTracePairing
import CslibFrontier.Foundations.Quantum.POVM.Density
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.MetricSpace.CoveringNumbers

/-!
# Preliminaries: $\epsilon$-Nets, Holevo–Helstrom, Fuchs–van de Graaf, and Stinespring Dilation

Proves the Section 2 preliminary results and the Choi–Kraus–Stinespring dilation theorem for
`arXiv:1905.02110` strictly under standard Lean axioms:

* `prop_2_1_epsilon_net` (Proposition 2.1): existence of an
  $\epsilon$-dense subset of `Sphere(ℂ^m)` of cardinality at most `(4 / ε) ^ (2 * m)` (proved via
  the sharper Milman–Schechtman bound `(1 + 2 / ε) ^ (2 * m)` using volume packing).
* `prop_2_3_holevo_helstrom` (Proposition 2.3): Holevo–Helstrom
  characterization of trace norm via measurement operators `0 ≤ M ≤ 1`.
* `prop_2_4_fuchs_van_de_graaf` (Proposition 2.4): Fuchs–van de Graaf
  inequalities relating trace distance and purified distance.
* `traceNorm_sub_le_two_mul_purifiedDistance_subnormalized`: sub-normalized upper Fuchs–van de
  Graaf inequality `‖τ - τ'‖_tr ≤ 2 * P(τ, τ')` for normalized `τ` and sub-normalized `τ'`.
* `QuantumChannel.exists_kraus_repr`, `QuantumChannel.exists_stinespring_isometry`, and
  `QuantumChannel.exists_stinespring_unitary`: Choi–Kraus representation and Stinespring dilation.
-/

public section

namespace Papers.arxiv_1905_02110

open Matrix Cslib.Quantum MeasureTheory
open scoped ComplexOrder ENNReal NNReal Kronecker MatrixOrder

/-! ### Proposition 2.1: $\epsilon$-Nets on the Complex Unit Sphere -/

/-- Stronger Milman–Schechtman volume-packing bound: for any `ε > 0` and finite `ι` with
`m = Fintype.card ι`, the unit sphere in `EuclideanSpace ℂ ι` has an `ε`-dense finite subset `N`
of cardinality `|N| ≤ (1 + 2 / ε) ^ (2 * m)`. -/
theorem exists_sphere_epsilon_net_sharp {ι : Type*} [Fintype ι]
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : Finset (EuclideanSpace ℂ ι),
      (∀ u ∈ N, ‖u‖ = 1) ∧
      (∀ w : EuclideanSpace ℂ ι, ‖w‖ = 1 → ∃ u ∈ N, ‖w - u‖ ≤ ε) ∧
      (N.card : ℝ) ≤ (1 + 2 / ε) ^ (2 * Fintype.card ι) := by
  classical
  let S : Set (EuclideanSpace ℂ ι) := {w | ‖w‖ = 1}
  by_cases hcard : Fintype.card ι = 0
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hcard
    refine ⟨∅, by simp, ?_, by simp⟩
    intro w hw
    have hw0 : w = 0 := by ext i; exact isEmptyElim i
    rw [hw0, norm_zero] at hw
    norm_num at hw
  have hpos_card : 0 < Fintype.card ι := Nat.pos_of_ne_zero hcard
  have : Nonempty ι := Fintype.card_pos_iff.mp hpos_card
  have : Nontrivial (EuclideanSpace ℂ ι) := by
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    refine ⟨⟨0, EuclideanSpace.single i₀ 1, ?_⟩⟩
    intro h0
    have := congrArg (fun v : EuclideanSpace ℂ ι ↦ v.ofLp i₀) h0
    simp at this
  have hS_comp : IsCompact S := by
    simpa [S, Metric.sphere, dist_zero_right] using isCompact_sphere (0 : EuclideanSpace ℂ ι) 1
  let εNN : ℝ≥0 := ⟨ε, le_of_lt hε⟩
  let ε2NN : ℝ≥0 := ⟨ε / 2, by positivity⟩
  have h2ε : (2 : ℝ≥0) * ε2NN = εNN := by
    apply Subtype.ext; change (2 : ℝ) * (ε / 2) = ε; ring
  have hpack_ne_top : Metric.packingNumber εNN S ≠ ⊤ := by
    obtain ⟨F, hF_fin, hF_cov⟩ := (Metric.totallyBounded_iff.mp hS_comp.totallyBounded)
      (ε / 2) (by positivity)
    have hcov : Metric.IsCover ε2NN S F := by
      intro x hx
      have hx' := hF_cov hx
      simp only [Set.mem_iUnion, exists_prop] at hx'
      obtain ⟨y, hyF, hxy⟩ := hx'
      refine ⟨y, hyF, ?_⟩
      change edist x y ≤ (ε2NN : ℝ≥0∞)
      rw [edist_dist]
      have hle : dist x y ≤ (ε2NN : ℝ) := le_of_lt (Metric.mem_ball.mp hxy)
      exact (ENNReal.ofReal_le_ofReal hle).trans_eq ENNReal.ofReal_coe_nnreal
    have h1 : Metric.packingNumber εNN S ≤ F.encard := by
      rw [← h2ε]
      exact (Metric.packingNumber_two_mul_le_externalCoveringNumber ε2NN S).trans
        hcov.externalCoveringNumber_le_encard
    exact ne_top_of_le_ne_top (Set.encard_lt_top_iff.mpr hF_fin).ne h1
  let C := Metric.maximalSeparatedSet εNN S
  have hC_sub : C ⊆ S := Metric.maximalSeparatedSet_subset
  have hC_sep : Metric.IsSeparated εNN C := Metric.isSeparated_maximalSeparatedSet
  have hC_cov : Metric.IsCover εNN S C := Metric.isCover_maximalSeparatedSet hpack_ne_top
  have hC_fin : C.Finite := by
    rw [← Set.encard_lt_top_iff]
    exact lt_of_le_of_lt (Metric.encard_maximalSeparatedSet hpack_ne_top ▸ le_rfl)
      (lt_top_iff_ne_top.mpr hpack_ne_top)
  let N : Finset (EuclideanSpace ℂ ι) := hC_fin.toFinset
  refine ⟨N, ?_, ?_, ?_⟩
  · intro u hu
    exact hC_sub (hC_fin.mem_toFinset.mp hu)
  · intro w hw
    obtain ⟨u, huC, hdu⟩ := hC_cov hw
    refine ⟨u, hC_fin.mem_toFinset.mpr huC, ?_⟩
    rw [← dist_eq_norm]
    have hdu' : edist w u ≤ (εNN : ℝ≥0∞) := hdu
    rw [edist_dist] at hdu'
    have hcoe : (εNN : ℝ≥0∞) = ENNReal.ofReal ε := ENNReal.ofReal_coe_nnreal.symm
    rw [hcoe, ENNReal.ofReal_le_ofReal_iff (le_of_lt hε)] at hdu'
    exact hdu'
  · -- Volume packing argument with additive Haar measure on `EuclideanSpace ℂ ι`.
    let _ : MeasurableSpace (EuclideanSpace ℂ ι) := borel (EuclideanSpace ℂ ι)
    have _ : BorelSpace (EuclideanSpace ℂ ι) := ⟨rfl⟩
    let μ : Measure (EuclideanSpace ℂ ι) := Measure.addHaar
    have hdisj : Set.PairwiseDisjoint (N : Set (EuclideanSpace ℂ ι))
        (fun u ↦ Metric.ball u (ε / 2)) := by
      intro u hu v hv huv
      rw [Function.onFun, Set.disjoint_left]
      intro z hzu hzv
      have hdist : dist u v ≤ dist z u + dist z v := by
        rw [dist_comm z u]
        exact dist_triangle u z v
      have hlt : dist u v < ε := by
        have h1 : dist z u < ε / 2 := Metric.mem_ball.mp hzu
        have h2 : dist z v < ε / 2 := Metric.mem_ball.mp hzv
        linarith
      have hgt : ε < dist u v := by
        have hsep : (εNN : ℝ≥0∞) < edist u v :=
          hC_sep (hC_fin.mem_toFinset.mp hu) (hC_fin.mem_toFinset.mp hv) huv
        rw [edist_dist] at hsep
        have hcoe : (εNN : ℝ≥0∞) = ENNReal.ofReal ε := ENNReal.ofReal_coe_nnreal.symm
        rw [hcoe] at hsep
        by_contra hle
        push Not at hle
        exact not_lt_of_ge (ENNReal.ofReal_le_ofReal hle) hsep
      linarith
    have hsub_union : (⋃ u ∈ N, Metric.ball u (ε / 2)) ⊆ Metric.ball (0 : EuclideanSpace ℂ ι)
        (1 + ε / 2) := by
      intro z hz
      simp only [Set.mem_iUnion, exists_prop] at hz
      obtain ⟨u, huN, hzu⟩ := hz
      have hu1 : ‖u‖ = 1 := hC_sub (hC_fin.mem_toFinset.mp huN)
      rw [Metric.mem_ball, dist_zero_right]
      have h1 : dist z u < ε / 2 := Metric.mem_ball.mp hzu
      rw [dist_eq_norm] at h1
      calc ‖z‖ = ‖(z - u) + u‖ := by abel_nf
        _ ≤ ‖z - u‖ + ‖u‖ := norm_add_le _ _
        _ < ε / 2 + 1 := by linarith
        _ = 1 + ε / 2 := by ring
    have hfinrank : Module.finrank ℝ (EuclideanSpace ℂ ι) = 2 * Fintype.card ι := by
      rw [← Module.finrank_mul_finrank ℝ ℂ (EuclideanSpace ℂ ι),
        finrank_euclideanSpace, Complex.finrank_real_complex]
    have hvol_le : (N.card : ℝ≥0∞) * μ (Metric.ball (0 : EuclideanSpace ℂ ι) (ε / 2)) ≤
        μ (Metric.ball (0 : EuclideanSpace ℂ ι) (1 + ε / 2)) := by
      calc (N.card : ℝ≥0∞) * μ (Metric.ball (0 : EuclideanSpace ℂ ι) (ε / 2))
          = ∑ u ∈ N, μ (Metric.ball u (ε / 2)) := by
            simp_rw [Measure.addHaar_ball_center μ _ (ε / 2)]
            simp [Finset.sum_const, nsmul_eq_mul]
        _ = μ (⋃ u ∈ N, Metric.ball u (ε / 2)) :=
            (measure_biUnion_finset hdisj (fun _ _ ↦ measurableSet_ball)).symm
        _ ≤ μ (Metric.ball (0 : EuclideanSpace ℂ ι) (1 + ε / 2)) :=
            measure_mono hsub_union
    rw [Measure.addHaar_ball_of_pos μ 0 (by positivity : 0 < ε / 2),
      Measure.addHaar_ball_of_pos μ 0 (by positivity : 0 < 1 + ε / 2), hfinrank] at hvol_le
    have hB1_pos : μ (Metric.ball (0 : EuclideanSpace ℂ ι) 1) ≠ 0 :=
      (Metric.measure_ball_pos μ 0 one_pos).ne'
    have hB1_top : μ (Metric.ball (0 : EuclideanSpace ℂ ι) 1) ≠ ⊤ :=
      (MeasureTheory.measure_ball_lt_top (μ := μ)).ne
    have hmul_le : (N.card : ℝ≥0∞) * ENNReal.ofReal ((ε / 2) ^ (2 * Fintype.card ι)) ≤
        ENNReal.ofReal ((1 + ε / 2) ^ (2 * Fintype.card ι)) := by
      have h1 : ((N.card : ℝ≥0∞) * ENNReal.ofReal ((ε / 2) ^ (2 * Fintype.card ι))) *
          μ (Metric.ball (0 : EuclideanSpace ℂ ι) 1) ≤
          ENNReal.ofReal ((1 + ε / 2) ^ (2 * Fintype.card ι)) *
          μ (Metric.ball (0 : EuclideanSpace ℂ ι) 1) := by
        simpa [mul_assoc] using hvol_le
      exact (ENNReal.mul_le_mul_iff_left hB1_pos hB1_top).mp h1
    have hN_coe : (N.card : ℝ≥0∞) = ENNReal.ofReal (N.card : ℝ) :=
      (ENNReal.ofReal_natCast N.card).symm
    rw [hN_coe, ← ENNReal.ofReal_mul (Nat.cast_nonneg N.card),
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at hmul_le
    have hdiv : (1 + ε / 2) / (ε / 2) = 1 + 2 / ε := by field_simp [hε.ne']; ring
    rw [← le_div_iff₀ (by positivity : 0 < (ε / 2) ^ (2 * Fintype.card ι)),
      ← div_pow, hdiv] at hmul_le
    exact hmul_le

/-- **Proposition 2.1** (`\label{Fact-epsilon-net}`, Matoušek 2002, Lemma 13.1.1):
For any `ε ∈ (0, 1]` and positive integer `m`, the unit sphere of `ℂ^m` has an `ε`-dense subset `N`
of size `|N| ≤ (4 / ε) ^ (2 * m)`. -/
theorem prop_2_1_epsilon_net {m : ℕ} (_hm : 0 < m) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ N : Finset (EuclideanSpace ℂ (Fin m)),
      (∀ u ∈ N, ‖u‖ = 1) ∧
      (∀ w : EuclideanSpace ℂ (Fin m), ‖w‖ = 1 → ∃ u ∈ N, ‖w - u‖ ≤ ε) ∧
      (N.card : ℝ) ≤ (4 / ε) ^ (2 * m) := by
  obtain ⟨N, hN_unit, hN_cov, hN_card⟩ :=
    exists_sphere_epsilon_net_sharp (ι := Fin m) hε0
  refine ⟨N, hN_unit, hN_cov, ?_⟩
  rw [Fintype.card_fin] at hN_card
  have hle : 1 + 2 / ε ≤ 4 / ε := by
    have h1 : 1 ≤ 2 / ε := by
      rw [le_div_iff₀ hε0, one_mul]
      linarith
    have hadd : 2 / ε + 2 / ε = 4 / ε := by ring
    linarith
  exact hN_card.trans (pow_le_pow_left₀ (by positivity) hle _)

/-! ### Proposition 2.3: Holevo–Helstrom Theorem -/

private lemma isMeasurementOp_of_povm_bool {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : POVM Bool ι) (b : Bool) : IsMeasurementOp (M.effect b) := by
  refine IsMeasurementOp.mk (M.posSemidef b) ?_
  have hsum : M.effect false + M.effect true = 1 := by
    have := M.sum_effect
    simpa [Fintype.sum_bool, add_comm] using this
  have hsub : 1 - M.effect b = M.effect (!b) := by
    cases b <;> simp [← hsum]
  rw [Matrix.le_iff, hsub]
  exact M.posSemidef (!b)

private noncomputable def povmOfMeasurementOp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (hM : IsMeasurementOp M) : POVM Bool ι where
  effect b := if b then M else 1 - M
  posSemidef b := by
    cases b
    · simpa using hM.one_sub_posSemidef
    · simpa using hM.posSemidef
  sum_effect := by simp

/-- **Proposition 2.3 (Holevo–Helstrom Theorem)**:
For any pair of quantum states `ρ, σ ∈ D(ℂ^ι)`,
`‖ρ - σ‖_tr = 2 * max { |(M * ρ).trace - (M * σ).trace| : M is a measurement operator }`. -/
theorem prop_2_3_holevo_helstrom {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ σ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) :
    (∀ M : Matrix ι ι ℂ, IsMeasurementOp M →
      2 * ‖(M * ρ).trace - (M * σ).trace‖ ≤ (ρ - σ).traceNorm) ∧
    ∃ M : Matrix ι ι ℂ, IsMeasurementOp M ∧
      2 * ‖(M * ρ).trace - (M * σ).trace‖ = (ρ - σ).traceNorm := by
  have htr_eq : ρ.trace.re = σ.trace.re := by rw [hρ.trace_eq_one, hσ.trace_eq_one]
  have hΔ : (ρ - σ).IsHermitian := hρ.posSemidef.isHermitian.sub hσ.posSemidef.isHermitian
  constructor
  · intro M hM
    let P : POVM Bool ι := povmOfMeasurementOp M hM
    have hprob := P.abs_sum_densityProb_sub_le_traceDistance {true} hρ hσ
    have htrue : P.densityProb ρ true = (M * ρ).trace.re := rfl
    have htrue' : P.densityProb σ true = (M * σ).trace.re := rfl
    have him : ((M * ρ).trace - (M * σ).trace).im = 0 := by
      have h1 : (M * ρ).trace.im = 0 :=
        (RCLike.nonneg_iff.mp (hM.posSemidef.trace_mul_nonneg hρ.posSemidef)).2
      have h2 : (M * σ).trace.im = 0 :=
        (RCLike.nonneg_iff.mp (hM.posSemidef.trace_mul_nonneg hσ.posSemidef)).2
      simp [h1, h2]
    have hnorm_eq : ‖(M * ρ).trace - (M * σ).trace‖ = |(M * ρ).trace.re - (M * σ).trace.re| := by
      rw [Complex.norm_def, Complex.normSq_apply, him, mul_zero, add_zero, ← sq,
        Real.sqrt_sq_eq_abs, Complex.sub_re]
    simp only [Finset.sum_singleton, htrue, htrue', traceDistance] at hprob
    rw [hnorm_eq]
    linarith
  · let P := helstromPOVM hΔ
    let M := P.effect false
    have hM : IsMeasurementOp M := isMeasurementOp_of_povm_bool P false
    refine ⟨M, hM, ?_⟩
    have hsub := helstromPOVM_densityProb_sub_false hΔ htr_eq
    have him : ((M * ρ).trace - (M * σ).trace).im = 0 := by
      have h1 : (M * ρ).trace.im = 0 :=
        (RCLike.nonneg_iff.mp (hM.posSemidef.trace_mul_nonneg hρ.posSemidef)).2
      have h2 : (M * σ).trace.im = 0 :=
        (RCLike.nonneg_iff.mp (hM.posSemidef.trace_mul_nonneg hσ.posSemidef)).2
      simp [h1, h2]
    have hnorm_eq : ‖(M * ρ).trace - (M * σ).trace‖ = |(M * ρ).trace.re - (M * σ).trace.re| := by
      rw [Complex.norm_def, Complex.normSq_apply, him, mul_zero, add_zero, ← sq,
        Real.sqrt_sq_eq_abs, Complex.sub_re]
    have htd_nonneg : 0 ≤ traceDistance ρ σ := traceDistance_nonneg ρ σ
    change (M * ρ).trace.re - (M * σ).trace.re = traceDistance ρ σ at hsub
    rw [hnorm_eq, hsub, abs_of_nonneg htd_nonneg, traceDistance]
    ring

/-- Measurement-operator corollary of Holevo–Helstrom (Eq. (3.2)): for any measurement operator
`M` and quantum states `ρ, σ`, `|Tr(M ρ) - Tr(M σ)| ≤ (1 / 2) ‖ρ - σ‖_tr`. -/
theorem abs_trace_mul_sub_le_half_traceNorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ σ M : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ)
    (hM : IsMeasurementOp M) :
    ‖(M * ρ).trace - (M * σ).trace‖ ≤ (ρ - σ).traceNorm / 2 := by
  have h := (prop_2_3_holevo_helstrom hρ hσ).1 M hM
  linarith

/-! ### Proposition 2.4: Fuchs–van de Graaf Inequalities (Normalized and Sub-normalized) -/

private lemma rootFidelity_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ σ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) :
    rootFidelity ρ σ ≤ 1 := by
  let P := CFC.sqrt ρ
  let Q := CFC.sqrt σ
  have hP : Pᴴ = P := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)).isHermitian.eq
  have hQ : Qᴴ = Q := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg σ)).isHermitian.eq
  have hPP : P * Pᴴ = ρ := by rw [hP]; exact CFC.sqrt_mul_sqrt_self ρ hρ.posSemidef.nonneg
  have hQQ : Q * Qᴴ = σ := by rw [hQ]; exact CFC.sqrt_mul_sqrt_self σ hσ.posSemidef.nonneg
  obtain ⟨U, hU, hF, _⟩ := Matrix.traceNorm_eq_max_re_trace (P * Q)
  change (Uᴴ * (P * Q)).trace.re = rootFidelity ρ σ at hF
  rw [← hF]
  let a : EuclideanSpace ℂ (ι × ι) := WithLp.toLp 2 fun ij ↦ (U * Qᴴ) ij.1 ij.2
  let b : EuclideanSpace ℂ (ι × ι) := WithLp.toLp 2 fun ij ↦ P ij.1 ij.2
  have ha_sq : ‖a‖ ^ 2 = 1 := by
    have hUU : Uᴴ * U = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff').mp hU
    have htr : ((U * Qᴴ)ᴴ * (U * Qᴴ)).trace = σ.trace := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
        ← Matrix.mul_assoc Uᴴ U, hUU, Matrix.one_mul, hQQ]
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    have hsum : (∑ ij : ι × ι, ‖(U * Qᴴ) ij.1 ij.2‖ ^ 2) =
        (((U * Qᴴ)ᴴ * (U * Qᴴ)).trace).re := by
      simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re,
        Complex.normSq_eq_norm_sq]
    rw [hsum, htr, hσ.trace_eq_one, Complex.one_re]
  have hb_sq : ‖b‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    have hsum : (∑ ij : ι × ι, ‖P ij.1 ij.2‖ ^ 2) = ((Pᴴ * P).trace).re := by
      simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re,
        Complex.normSq_eq_norm_sq]
    have hPP' : Pᴴ * P = ρ := by rw [hP]; exact CFC.sqrt_mul_sqrt_self ρ hρ.posSemidef.nonneg
    rw [hsum, hPP', hρ.trace_eq_one, Complex.one_re]
  have ha1 : ‖a‖ = 1 := by nlinarith [norm_nonneg a]
  have hb1 : ‖b‖ = 1 := by nlinarith [norm_nonneg b]
  have hinner : (@inner ℂ _ _ a b).re = (Uᴴ * (P * Q)).trace.re := by
    have h1 : @inner ℂ _ _ a b = (Uᴴ * (P * Q)).trace := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, a, b,
        Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fintype.sum_prod_type]
      calc ∑ i : ι, ∑ j : ι, P i j * star (∑ k : ι, U i k * star (Q j k))
          = ∑ i : ι, ∑ j : ι, ∑ k : ι, P i j * (star (U i k) * Q j k) := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            rw [star_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ by rw [star_mul, star_star, mul_comm (Q j k)]
        _ = ∑ i : ι, ∑ k : ι, ∑ j : ι, P i j * (star (U i k) * Q j k) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ k : ι, ∑ i : ι, ∑ j : ι, star (U i k) * (P i j * Q j k) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦
              Finset.sum_congr rfl fun j _ ↦ by ring
        _ = ∑ k : ι, ∑ i : ι, star (U i k) * ∑ j : ι, P i j * Q j k := by
            refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦
              (Finset.mul_sum _ _ _).symm
    rw [h1]
  have hcs := re_inner_le_norm (𝕜 := ℂ) a b
  change (@inner ℂ _ _ a b).re ≤ ‖a‖ * ‖b‖ at hcs
  rw [hinner, ha1, hb1, mul_one] at hcs
  exact hcs

/-- **Proposition 2.4 (Fuchs–van de Graaf Inequalities)**:
For any pair of quantum states `ρ, σ ∈ D(ℂ^ι)`,
`1 - √(1 - P(ρ, σ)²) ≤ (1/2) ‖ρ - σ‖_tr ≤ P(ρ, σ)`. -/
theorem prop_2_4_fuchs_van_de_graaf {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ σ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) :
    1 - Real.sqrt (1 - purifiedDistance ρ σ ^ 2) ≤ (ρ - σ).traceNorm / 2 ∧
    (ρ - σ).traceNorm / 2 ≤ purifiedDistance ρ σ := by
  have hF_eq : subnormalizedFidelity ρ σ = rootFidelity ρ σ :=
    subnormalizedFidelity_eq_rootFidelity_of_isDensityMatrix hρ
  have hF_nonneg : 0 ≤ rootFidelity ρ σ := by
    unfold rootFidelity
    exact Matrix.traceNorm_nonneg _
  have hF_le_one : rootFidelity ρ σ ≤ 1 := rootFidelity_le_one hρ hσ
  have hP_sq : purifiedDistance ρ σ ^ 2 = 1 - rootFidelity ρ σ ^ 2 := by
    rw [purifiedDistance_eq, hF_eq, Real.sq_sqrt (by nlinarith)]
  have hsqrt_eq : Real.sqrt (1 - purifiedDistance ρ σ ^ 2) = rootFidelity ρ σ := by
    rw [hP_sq, sub_sub_cancel, Real.sqrt_sq hF_nonneg]
  rw [hsqrt_eq]
  refine ⟨one_sub_rootFidelity_le_traceDistance hρ hσ, ?_⟩
  have hup := traceDistance_le_sqrt_one_sub_rootFidelity_sq hρ hσ
  rw [purifiedDistance_eq, hF_eq]
  exact hup

/-- Sub-normalized upper Fuchs–van de Graaf inequality: if `τ` is a normalized density matrix and
`τ'` is a sub-normalized state (`τ' ≥ 0`, `Tr τ' ≤ 1`), then `‖τ - τ'‖_tr ≤ 2 * P(τ, τ')`.
Proved by embedding `τ ↦ τ ⊕ 0` and `τ' ↦ τ' ⊕ (1 - Tr τ')` into normalized density matrices on
`ι ⊕ Unit`. -/
theorem traceNorm_sub_le_two_mul_purifiedDistance_subnormalized
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {τ τ' : Matrix ι ι ℂ} (hτ : IsDensityMatrix τ) (hτ' : IsSubnormalizedState τ') :
    (τ - τ').traceNorm ≤ 2 * purifiedDistance τ τ' := by
  let r : ℝ := 1 - τ'.trace.re
  have hr_nonneg : 0 ≤ r := sub_nonneg.mpr hτ'.trace_re_le_one
  let τHat : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℂ := Matrix.fromBlocks τ 0 0 0
  let τ'Hat : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℂ :=
    Matrix.fromBlocks τ' 0 0 (Matrix.of fun _ _ ↦ (r : ℂ))
  have hτ'_tr_im : τ'.trace.im = 0 := (RCLike.nonneg_iff.mp hτ'.posSemidef.trace_nonneg).2
  have hτHat : IsDensityMatrix τHat := by
    refine ⟨?_, ?_⟩
    · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨?_, fun v ↦ ?_⟩
      · ext p q
        cases p <;> cases q <;>
          simp [τHat, Matrix.conjTranspose_apply, hτ.posSemidef.isHermitian.apply]
      · have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hτ.posSemidef).2 (fun i ↦ v (.inl i))
        simpa [τHat, dotProduct, Matrix.mulVec, Matrix.fromBlocks_apply₁₁,
          Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
          Fintype.sum_sum_type] using h
    · simp only [τHat, Matrix.trace, Matrix.diag_apply, Fintype.sum_sum_type,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
        Finset.sum_const_zero, add_zero]
      exact hτ.trace_eq_one
  have hτ'Hat : IsDensityMatrix τ'Hat := by
    refine ⟨?_, ?_⟩
    · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨?_, fun v ↦ ?_⟩
      · ext p q
        cases p <;> cases q <;>
          simp [τ'Hat, Matrix.conjTranspose_apply, hτ'.posSemidef.isHermitian.apply]
      · have h1 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hτ'.posSemidef).2
          (fun i ↦ v (.inl i))
        have h2 : (0 : ℂ) ≤ star (v (.inr ())) * ((r : ℂ) * v (.inr ())) := by
          rw [← mul_assoc, mul_comm (star _), mul_assoc]
          have hsq : (0 : ℂ) ≤ star (v (.inr ())) * v (.inr ()) := by
            rw [Complex.star_def, mul_comm, Complex.mul_conj]
            exact_mod_cast Complex.normSq_nonneg (v (.inr ()))
          have hrC : (0 : ℂ) ≤ (r : ℂ) := by exact_mod_cast hr_nonneg
          simpa only [mul_assoc] using mul_nonneg hrC hsq
        have hsum := add_nonneg h1 h2
        simpa [τ'Hat, dotProduct, Matrix.mulVec, Matrix.fromBlocks_apply₁₁,
          Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
          Fintype.sum_sum_type] using hsum
    · simp only [τ'Hat, Matrix.trace, Matrix.diag_apply, Fintype.sum_sum_type,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂, Fintype.sum_unique, Matrix.of_apply,
        r]
      apply Complex.ext
      · simp
      · simpa [Matrix.trace, Matrix.diag_apply] using hτ'_tr_im
  -- `‖τ - τ'‖_tr ≤ ‖τHat - τ'Hat‖_tr` by padding a maximizing unitary `U` on `ι` with `-1`.
  have htr_le : (τ - τ').traceNorm ≤ (τHat - τ'Hat).traceNorm := by
    obtain ⟨U, hU, hU_eq, _⟩ := Matrix.traceNorm_eq_max_re_trace (τ - τ')
    rw [← hU_eq]
    let W' : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℂ := Matrix.fromBlocks U 0 0 (-1)
    have hW' : W' ∈ Matrix.unitaryGroup (ι ⊕ Unit) ℂ := by
      have hUU : U * Uᴴ = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff).mp hU
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
      ext p q
      cases p <;> cases q
      · rename_i i j
        have := congrFun (congrFun hUU i) j
        simpa [W', Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_sum_type,
          Matrix.one_apply] using this
      · simp [W', Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_sum_type]
      · simp [W', Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_sum_type]
      · simp [W', Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_sum_type]
    have htr_W' : (W'ᴴ * (τHat - τ'Hat)).trace.re = (Uᴴ * (τ - τ')).trace.re + r := by
      simp [W', τHat, τ'Hat, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Fintype.sum_sum_type]
    have hle_W' := Matrix.re_trace_conjTranspose_mul_le_traceNorm (τHat - τ'Hat) W' hW'
    linarith
  -- Relate `rootFidelity τHat τ'Hat` to `rootFidelity τ τ'`.
  have hF_eq : rootFidelity τHat τ'Hat = rootFidelity τ τ' := by
    unfold rootFidelity
    have hsq1 : CFC.sqrt τHat = Matrix.fromBlocks (CFC.sqrt τ) 0 0 0 := by
      have hpsd : (Matrix.fromBlocks (CFC.sqrt τ) (0 : Matrix ι Unit ℂ) 0 0).PosSemidef := by
        have hS : (CFC.sqrt τ).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg τ)
        rw [Matrix.posSemidef_iff_dotProduct_mulVec]
        refine ⟨?_, fun v ↦ ?_⟩
        · ext p q; cases p <;> cases q <;>
            simp [Matrix.conjTranspose_apply, hS.isHermitian.apply]
        · simpa [dotProduct, Matrix.mulVec, Fintype.sum_sum_type] using
            (Matrix.posSemidef_iff_dotProduct_mulVec.mp hS).2 (fun i ↦ v (.inl i))
      have hmul : Matrix.fromBlocks (CFC.sqrt τ) (0 : Matrix ι Unit ℂ) 0 0 *
          Matrix.fromBlocks (CFC.sqrt τ) 0 0 0 = τHat := by
        rw [Matrix.fromBlocks_multiply, CFC.sqrt_mul_sqrt_self τ hτ.posSemidef.nonneg]
        simp [τHat]
      exact (CFC.sqrt_eq_iff τHat _ hτHat.posSemidef.nonneg hpsd.nonneg).mpr hmul
    have hsq2 : CFC.sqrt τ'Hat = Matrix.fromBlocks (CFC.sqrt τ') 0 0
        (Matrix.of fun _ _ ↦ (Real.sqrt r : ℂ)) := by
      have hpsd : (Matrix.fromBlocks (CFC.sqrt τ') (0 : Matrix ι Unit ℂ) 0
          (Matrix.of fun _ _ ↦ (Real.sqrt r : ℂ))).PosSemidef := by
        have hS : (CFC.sqrt τ').PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg τ')
        rw [Matrix.posSemidef_iff_dotProduct_mulVec]
        refine ⟨?_, fun v ↦ ?_⟩
        · ext p q; cases p <;> cases q <;>
            simp [Matrix.conjTranspose_apply, hS.isHermitian.apply]
        · have h1 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hS).2 (fun i ↦ v (.inl i))
          have h2 : (0 : ℂ) ≤ star (v (.inr ())) * ((Real.sqrt r : ℂ) * v (.inr ())) := by
            rw [← mul_assoc, mul_comm (star _), mul_assoc]
            have hsq : (0 : ℂ) ≤ star (v (.inr ())) * v (.inr ()) := by
              rw [Complex.star_def, mul_comm, Complex.mul_conj]
              exact_mod_cast Complex.normSq_nonneg (v (.inr ()))
            have hrC : (0 : ℂ) ≤ (Real.sqrt r : ℂ) := by exact_mod_cast Real.sqrt_nonneg r
            simpa only [mul_assoc] using mul_nonneg hrC hsq
          simpa [dotProduct, Matrix.mulVec, Fintype.sum_sum_type] using add_nonneg h1 h2
      have hmul : Matrix.fromBlocks (CFC.sqrt τ') (0 : Matrix ι Unit ℂ) 0
          (Matrix.of fun _ _ ↦ (Real.sqrt r : ℂ)) *
          Matrix.fromBlocks (CFC.sqrt τ') 0 0 (Matrix.of fun _ _ ↦ (Real.sqrt r : ℂ)) = τ'Hat := by
        rw [Matrix.fromBlocks_multiply, CFC.sqrt_mul_sqrt_self τ' hτ'.posSemidef.nonneg]
        simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, τ'Hat]
        congr 1
        ext _ _
        simp only [Matrix.mul_apply, Fintype.sum_unique, Matrix.of_apply]
        exact_mod_cast Real.mul_self_sqrt hr_nonneg
      exact (CFC.sqrt_eq_iff τ'Hat _ hτ'Hat.posSemidef.nonneg hpsd.nonneg).mpr hmul
    rw [hsq1, hsq2, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero]
    set A := CFC.sqrt τ * CFC.sqrt τ'
    have hblock_tn : (Matrix.fromBlocks A (0 : Matrix ι Unit ℂ)
        (0 : Matrix Unit ι ℂ) (0 : Matrix Unit Unit ℂ)).traceNorm = A.traceNorm := by
      obtain ⟨U, hU, hU_eq, _⟩ := Matrix.traceNorm_eq_max_re_trace A
      apply le_antisymm
      · obtain ⟨W, hW, hW_eq, _⟩ :=
          Matrix.traceNorm_eq_max_re_trace (Matrix.fromBlocks A (0 : Matrix ι Unit ℂ) 0 0)
        rw [← hW_eq]
        let W₁₁ : Matrix ι ι ℂ := Matrix.of fun i j ↦ W (.inl i) (.inl j)
        have hW₁₁_op : ∀ v : EuclideanSpace ℂ ι, ‖W₁₁.toEuclideanLin v‖ ≤ ‖v‖ := by
          intro v
          have hW_norm : ∀ u : EuclideanSpace ℂ (ι ⊕ Unit), ‖W.toEuclideanLin u‖ = ‖u‖ :=
            (Matrix.mem_unitaryGroup_iff_forall_norm_toEuclideanCLM W).mp hW
          let u : EuclideanSpace ℂ (ι ⊕ Unit) := WithLp.toLp 2 (fun p ↦
            match p with | .inl i => v.ofLp i | .inr _ => 0)
          have hu : ‖u‖ = ‖v‖ := by
            simp only [EuclideanSpace.norm_eq, u, Fintype.sum_sum_type, Fintype.sum_unique,
              norm_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero]
          have hle_u : ‖W₁₁.toEuclideanLin v‖ ≤ ‖W.toEuclideanLin u‖ := by
            simp only [EuclideanSpace.norm_eq, Fintype.sum_sum_type]
            refine Real.sqrt_le_sqrt ?_
            have hsub : ∀ i : ι, (W₁₁.toEuclideanLin v).ofLp i =
                (W.toEuclideanLin u).ofLp (.inl i) := by
              intro i
              simp [W₁₁, u, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
                Fintype.sum_sum_type]
            simp_rw [hsub]
            exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          exact hle_u.trans_eq ((hW_norm u).trans hu)
        obtain ⟨U₀, hU₀, hpol⟩ := Matrix.exists_unitary_polar A
        set S := CFC.sqrt (Aᴴ * A)
        have hS : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
        have hS_tr : S.trace.re = A.traceNorm := rfl
        have hW_tr : (Wᴴ * Matrix.fromBlocks A (0 : Matrix ι Unit ℂ) 0 0).trace.re =
            (W₁₁ᴴ * A).trace.re := by
          simp [W₁₁, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
            Fintype.sum_sum_type]
        rw [hW_tr]
        conv_lhs => rw [← hpol, ← Matrix.mul_assoc]
        have hS_herm := hS.isHermitian
        let R := W₁₁ᴴ * U₀
        have hdiag_S : S = (hS_herm.eigenvectorUnitary : Matrix ι ι ℂ) *
            Matrix.diagonal (fun i ↦ (hS_herm.eigenvalues i : ℂ)) *
            (hS_herm.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ := by
          simpa [Matrix.star_eq_conjTranspose, Function.comp_def] using hS_herm.spectral_theorem
        have htr_RS : (R * S).trace.re =
            ∑ i : ι, hS_herm.eigenvalues i *
              (((hS_herm.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ * R *
                (hS_herm.eigenvectorUnitary : Matrix ι ι ℂ)) i i).re := by
          nth_rw 1 [hdiag_S]
          rw [← Matrix.mul_assoc, Matrix.trace_mul_cycle, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
          simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum, Matrix.mul_diagonal,
            Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
          refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
        have hS_tr_re : S.trace.re = ∑ i : ι, hS_herm.eigenvalues i := by
          rw [hS_herm.trace_eq_sum_eigenvalues]
          simp
        rw [htr_RS, ← hS_tr, hS_tr_re]
        let E : Matrix ι ι ℂ := hS_herm.eigenvectorUnitary
        have hE_unit : E ∈ Matrix.unitaryGroup ι ℂ := hS_herm.eigenvectorUnitary.2
        have hdiag_le : ∀ i : ι, ((Eᴴ * R * E) i i).re ≤ 1 := by
          intro i
          let eᵢ : EuclideanSpace ℂ ι := EuclideanSpace.single i 1
          have heᵢ : ‖eᵢ‖ = 1 := by simp [eᵢ]
          let x : EuclideanSpace ℂ ι := (U₀ * E).toEuclideanLin eᵢ
          let y : EuclideanSpace ℂ ι := (W₁₁ * E).toEuclideanLin eᵢ
          have hx : ‖x‖ = 1 := by
            have hU₀E : U₀ * E ∈ Matrix.unitaryGroup ι ℂ := Submonoid.mul_mem _ hU₀ hE_unit
            have hnorm := (Matrix.mem_unitaryGroup_iff_forall_norm_toEuclideanCLM _).mp hU₀E eᵢ
            change ‖x‖ = ‖eᵢ‖ at hnorm
            exact hnorm.trans heᵢ
          have hy : ‖y‖ ≤ 1 := by
            have hE_norm : ‖E.toEuclideanLin eᵢ‖ = ‖eᵢ‖ :=
              (Matrix.mem_unitaryGroup_iff_forall_norm_toEuclideanCLM E).mp hE_unit eᵢ
            calc ‖y‖ = ‖W₁₁.toEuclideanLin (E.toEuclideanLin eᵢ)‖ := by
                  simp [y, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
              _ ≤ ‖E.toEuclideanLin eᵢ‖ := hW₁₁_op _
              _ = 1 := hE_norm.trans heᵢ
          have hinner : @inner ℂ _ _ y x = (Eᴴ * R * E) i i := by
            have h1 : @inner ℂ _ _ y x =
                @inner ℂ _ _ eᵢ (((W₁₁ * E)ᴴ * (U₀ * E)).toEuclideanLin eᵢ) := by
              simp only [x, y]
              rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
              congr 1
              ext a
              simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
            have hmat : (W₁₁ * E)ᴴ * (U₀ * E) = Eᴴ * R * E := by
              simp only [R, Matrix.conjTranspose_mul, Matrix.mul_assoc]
            rw [h1, hmat]
            simp only [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply,
              Matrix.mulVec, dotProduct, eᵢ]
            have hsingle : ∀ a : ι, (EuclideanSpace.single i (1 : ℂ)).ofLp a =
                if a = i then 1 else 0 := fun a ↦ by simp [PiLp.single_apply]
            simp_rw [hsingle]
            rw [Finset.sum_eq_single i]
            · simp
            · intro j _ hj; simp [hj]
            · intro hi; exact absurd (Finset.mem_univ i) hi
          rw [← hinner]
          have hcs := re_inner_le_norm (𝕜 := ℂ) y x
          change (@inner ℂ _ _ y x).re ≤ ‖y‖ * ‖x‖ at hcs
          rw [hx, mul_one] at hcs
          exact hcs.trans hy
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hlam : 0 ≤ hS_herm.eigenvalues i := hS.eigenvalues_nonneg i
        nlinarith [hdiag_le i]
      · let W : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℂ := Matrix.fromBlocks U 0 0 1
        have hW : W ∈ Matrix.unitaryGroup (ι ⊕ Unit) ℂ := by
          have hUU : U * Uᴴ = 1 := by
            simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff).mp hU
          rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
          ext p q
          cases p <;> cases q
          · rename_i i j
            have := congrFun (congrFun hUU i) j
            simpa [W, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_sum_type,
              Matrix.one_apply] using this
          · simp [W, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_sum_type]
          · simp [W, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_sum_type]
          · simp [W, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_sum_type]
        have htr_W : (Wᴴ * Matrix.fromBlocks A (0 : Matrix ι Unit ℂ) 0 0).trace.re =
            (Uᴴ * A).trace.re := by
          simp [W, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
            Fintype.sum_sum_type]
        rw [← hU_eq, ← htr_W]
        exact Matrix.re_trace_conjTranspose_mul_le_traceNorm _ W hW
    exact hblock_tn
  have hup := traceDistance_le_sqrt_one_sub_rootFidelity_sq hτHat hτ'Hat
  have hP_eq : purifiedDistance τ τ' = Real.sqrt (1 - rootFidelity τ τ' ^ 2) := by
    rw [purifiedDistance_eq, subnormalizedFidelity_eq_rootFidelity_of_isDensityMatrix hτ]
  rw [hP_eq, ← hF_eq]
  rw [traceDistance] at hup
  linarith

/-! ### Choi–Kraus Representation and Stinespring Unitary Dilation -/

/-- The Choi matrix `J(Ψ) = ∑_{a,b} E_{ab} ⊗ Ψ(E_{ab})` of a linear map
`Ψ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ` on `ι × κ`. -/
noncomputable def choiMatrix {ι κ : Type*} [DecidableEq ι]
    (Ψ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) : Matrix (ι × κ) (ι × κ) ℂ :=
  Matrix.of fun p q ↦ Ψ (Matrix.single p.1 q.1 (1 : ℂ)) p.2 q.2

/-- **Choi's Theorem (PSD of Choi Matrix)**: The Choi matrix of a quantum channel is positive
semidefinite. -/
theorem QuantumChannel.choiMatrix_posSemidef {d m : ℕ} (Ψ : QuantumChannel (Fin d) (Fin m)) :
    (choiMatrix Ψ.toLinearMap).PosSemidef := by
  let Ω : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
    Matrix.of fun p q ↦ if p.1 = p.2 ∧ q.1 = q.2 then (1 : ℂ) else 0
  have hΩ : Ω.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v ↦ ?_⟩
    · ext p q
      simp only [Ω, Matrix.conjTranspose_apply, Matrix.of_apply]
      by_cases hp : p.1 = p.2 <;> by_cases hq : q.1 = q.2 <;> simp [hp, hq]
    · have hsum : star v ⬝ᵥ Ω *ᵥ v =
          star (∑ i : Fin d, v (i, i)) * (∑ i : Fin d, v (i, i)) := by
        simp only [dotProduct, Matrix.mulVec, Ω, Matrix.of_apply, Fintype.sum_prod_type]
        rw [star_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_eq_single i]
        · congr 1
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_eq_single j]
          · simp
          · intro j' _ hj'; simp [Ne.symm hj']
          · intro hj; exact absurd (Finset.mem_univ j) hj
        · intro i' _ hi'
          have h0 : ∑ j : Fin d, ∑ j' : Fin d,
              (if i = i' ∧ j = j' then (1 : ℂ) else 0) * v (j, j') = 0 :=
            Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun j' _ ↦ by
              simp [Ne.symm hi']
          rw [h0, mul_zero]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rw [hsum, Complex.star_def, mul_comm, Complex.mul_conj]
      exact_mod_cast Complex.normSq_nonneg _
  have hcp := Ψ.completely_positive d Ω hΩ
  have hEq : (Matrix.of fun (p q : Fin d × Fin m) ↦
      Ψ.toLinearMap (Matrix.of fun a b ↦ Ω (p.1, a) (q.1, b)) p.2 q.2) =
      choiMatrix Ψ.toLinearMap := by
    ext p q
    simp only [choiMatrix, Matrix.of_apply]
    have hmat : (Matrix.of fun a b ↦ Ω (p.1, a) (q.1, b)) = Matrix.single p.1 q.1 (1 : ℂ) := by
      ext a b
      simp [Ω, Matrix.single, eq_comm]
    rw [hmat]
  rw [← hEq]
  exact hcp

/-- **Choi–Kraus Representation**: Every quantum channel `Ψ : L(ℂ^d) → L(ℂ^m)` admits a Kraus
representation `Ψ(X) = ∑_{r : Fin d × Fin m} K_r X K_rᴴ` with `∑_r K_rᴴ K_r = 1`. -/
theorem QuantumChannel.exists_kraus_repr {d m : ℕ} (Ψ : QuantumChannel (Fin d) (Fin m)) :
    ∃ K : (Fin d × Fin m) → Matrix (Fin m) (Fin d) ℂ,
      (∀ X : Matrix (Fin d) (Fin d) ℂ, Ψ X = ∑ r, K r * X * (K r)ᴴ) ∧
      ∑ r, (K r)ᴴ * K r = 1 := by
  have hJ := Ψ.choiMatrix_posSemidef
  have hJherm := hJ.isHermitian
  let U : Matrix (Fin d × Fin m) (Fin d × Fin m) ℂ := hJherm.eigenvectorUnitary
  let lam : (Fin d × Fin m) → ℝ := hJherm.eigenvalues
  have hlam : ∀ r, 0 ≤ lam r := hJ.eigenvalues_nonneg
  let K : (Fin d × Fin m) → Matrix (Fin m) (Fin d) ℂ := fun r ↦
    Matrix.of fun b a ↦ (Real.sqrt (lam r) : ℂ) * U (a, b) r
  have hspec_mat : choiMatrix Ψ.toLinearMap =
      U * Matrix.diagonal (fun r ↦ (lam r : ℂ)) * Uᴴ := by
    simpa [U, lam, Matrix.star_eq_conjTranspose, Function.comp_def] using hJherm.spectral_theorem
  have hJ_eq : ∀ a a' : Fin d, ∀ b b' : Fin m,
      Ψ (Matrix.single a a' (1 : ℂ)) b b' = ∑ r, K r b a * star (K r b' a') := by
    intro a a' b b'
    have hspec := congrFun (congrFun hspec_mat (a, b)) (a', b')
    change Ψ (Matrix.single a a' (1 : ℂ)) b b' =
      (U * Matrix.diagonal (fun r ↦ (lam r : ℂ)) * Uᴴ) (a, b) (a', b') at hspec
    rw [hspec, Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, K, Matrix.of_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hsq : ((Real.sqrt (lam r) : ℂ) * star (Real.sqrt (lam r) : ℂ)) = (lam r : ℂ) := by
      simp only [Complex.star_def, Complex.conj_ofReal]
      exact_mod_cast Real.mul_self_sqrt (hlam r)
    calc U (a, b) r * (lam r : ℂ) * star (U (a', b') r)
        = ((Real.sqrt (lam r) : ℂ) * star (Real.sqrt (lam r) : ℂ)) * U (a, b) r *
            star (U (a', b') r) := by rw [hsq]; ring
      _ = (Real.sqrt (lam r) : ℂ) * U (a, b) r *
            star ((Real.sqrt (lam r) : ℂ) * U (a', b') r) := by rw [star_mul]; ring
  refine ⟨K, ?_, ?_⟩
  · intro X
    have hX : X = ∑ a : Fin d, ∑ a' : Fin d, X a a' • Matrix.single a a' (1 : ℂ) := by
      ext i j
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single, Matrix.of_apply]
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single j]
        · simp
        · intro j' _ hj'; simp [hj']
        · intro hj; exact absurd (Finset.mem_univ j) hj
      · intro i' _ hi'
        refine Finset.sum_eq_zero fun j' _ ↦ ?_
        simp [hi']
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hmap : Ψ X = ∑ a : Fin d, ∑ a' : Fin d, X a a' • Ψ (Matrix.single a a' (1 : ℂ)) := by
      conv_lhs => rw [hX]
      simp only [← QuantumChannel.toLinearMap_apply, map_sum]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun a' _ ↦
        Ψ.toLinearMap.map_smul _ _
    rw [hmap]
    ext b b'
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      Matrix.conjTranspose_apply]
    have hterm : ∀ a a' : Fin d,
        X a a' * Ψ (Matrix.single a a' (1 : ℂ)) b b' =
          ∑ r, K r b a * X a a' * star (K r b' a') := by
      intro a a'
      rw [hJ_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ by ring
    have hinner_eq : ∀ a : Fin d,
        ∑ a' : Fin d, X a a' * Ψ (Matrix.single a a' (1 : ℂ)) b b' =
          ∑ a' : Fin d, ∑ r, K r b a * X a a' * star (K r b' a') :=
      fun a ↦ Finset.sum_congr rfl fun a' _ ↦ hterm a a'
    rw [Finset.sum_congr rfl fun a _ ↦ hinner_eq a]
    calc ∑ a : Fin d, ∑ a' : Fin d, ∑ r, K r b a * X a a' * star (K r b' a')
        = ∑ a : Fin d, ∑ r, ∑ a' : Fin d, K r b a * X a a' * star (K r b' a') :=
          Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
      _ = ∑ r, ∑ a : Fin d, ∑ a' : Fin d, K r b a * X a a' * star (K r b' a') :=
          Finset.sum_comm
      _ = ∑ r, ∑ a' : Fin d, ∑ a : Fin d, K r b a * X a a' * star (K r b' a') :=
          Finset.sum_congr rfl fun r _ ↦ Finset.sum_comm
      _ = ∑ r, ∑ a' : Fin d, (∑ a : Fin d, K r b a * X a a') * star (K r b' a') :=
          Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun a' _ ↦
            (Finset.sum_mul _ _ _).symm
  · ext a a'
    have htr := Ψ.trace_map (Matrix.single a' a (1 : ℂ))
    have htr_rhs : (Matrix.single a' a (1 : ℂ)).trace = (1 : Matrix (Fin d) (Fin d) ℂ) a a' := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.single, Matrix.of_apply, Matrix.one_apply]
      by_cases ha : a = a'
      · subst ha; simp
      · have h0 : ∑ x : Fin d, (if a' = x ∧ a = x then (1 : ℂ) else 0) = 0 :=
          Finset.sum_eq_zero fun x _ ↦ by
            by_cases h1 : a' = x
            · subst h1; simp [ha]
            · simp [h1]
        rw [h0]
        simp [ha]
    rw [htr_rhs] at htr
    rw [← htr]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.sum_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply]
    simp_rw [hJ_eq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

/-- **Stinespring Isometry Dilation**: Every quantum channel `Ψ : L(ℂ^d) → L(ℂ^m)` admits an
isometry `V : ℂ^d → ℂ^m ⊗ ℂ^{d*m}` such that `Ψ(ω) = Tr_{ℂ^{d*m}}(V ω Vᴴ)`. -/
theorem QuantumChannel.exists_stinespring_isometry {d m : ℕ}
    (Ψ : QuantumChannel (Fin d) (Fin m)) :
    ∃ V : Matrix (Fin m × (Fin d × Fin m)) (Fin d) ℂ,
      Vᴴ * V = 1 ∧
      ∀ ω : Matrix (Fin d) (Fin d) ℂ,
        Ψ ω = partialTraceRight (densityConj V ω) := by
  obtain ⟨K, hK_map, hK_tp⟩ := Ψ.exists_kraus_repr
  let V : Matrix (Fin m × (Fin d × Fin m)) (Fin d) ℂ :=
    Matrix.of fun p a ↦ K p.2 p.1 a
  refine ⟨V, ?_, ?_⟩
  · ext a a'
    rw [← hK_tp]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.sum_apply, V, Matrix.of_apply,
      Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
  · intro ω
    rw [hK_map ω]
    ext b b'
    simp only [partialTraceRight_apply, densityConj_apply, Matrix.sum_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, V, Matrix.of_apply]

/-- The permutation equivalence `(Fin m × (Fin d × Fin m)) ≃ (Fin d × (Fin m × Fin m))` used in
the unitary Stinespring dilation. -/
def stinespringEquiv (d m : ℕ) : (Fin m × (Fin d × Fin m)) ≃ (Fin d × (Fin m × Fin m)) where
  toFun p := (p.2.1, (p.1, p.2.2))
  invFun q := (q.2.1, (q.1, q.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- **Stinespring Unitary Dilation** (Watrous 2018, Corollary 2.27; used in Theorem 3.3):
Every quantum channel `Ψ : L(ℂ^d) → L(ℂ^m)` (`m > 0`) admits a unitary operator
`U ∈ U(ℂ^m ⊗ ℂ^d ⊗ ℂ^m)` and a fixed pure state `|0̄⟩ ∈ Sphere(ℂ^m ⊗ ℂ^m)` such that
`Ψ(ω) = Tr_{ℂ^d ⊗ ℂ^m}(U (ω ⊗ |0̄⟩⟨0̄|) Uᴴ)` for all `ω : Matrix (Fin d) (Fin d) ℂ`. -/
theorem QuantumChannel.exists_stinespring_unitary {d m : ℕ} (hm : 0 < m)
    (Ψ : QuantumChannel (Fin d) (Fin m)) :
    ∃ (U : Matrix.unitaryGroup (Fin m × (Fin d × Fin m)) ℂ)
      (φ₀ : EuclideanSpace ℂ (Fin m × Fin m)),
      ‖φ₀‖ = 1 ∧
      ∀ ω : Matrix (Fin d) (Fin d) ℂ,
        Ψ ω = partialTraceRight
          (densityConj (U : Matrix (Fin m × (Fin d × Fin m)) (Fin m × (Fin d × Fin m)) ℂ)
            (Matrix.reindex (stinespringEquiv d m).symm (stinespringEquiv d m).symm
              (ω ⊗ₖ pureState φ₀))) := by
  obtain ⟨V, hV_iso, hV_eq⟩ := Ψ.exists_stinespring_isometry
  let i₀ : Fin m := ⟨0, hm⟩
  let φ₀ : EuclideanSpace ℂ (Fin m × Fin m) := EuclideanSpace.single (i₀, i₀) 1
  have hφ₀ : ‖φ₀‖ = 1 := by simp [φ₀]
  let J : Matrix (Fin m × (Fin d × Fin m)) (Fin d) ℂ :=
    Matrix.of fun p a ↦ if p = (i₀, (a, i₀)) then (1 : ℂ) else 0
  have hJ_iso : Jᴴ * J = 1 := by
    ext a a'
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, J, Matrix.of_apply, Matrix.one_apply]
    have h1 : ∀ p : Fin m × (Fin d × Fin m),
        star (if p = (i₀, (a, i₀)) then (1 : ℂ) else 0) *
          (if p = (i₀, (a', i₀)) then (1 : ℂ) else 0) =
        if p = (i₀, (a, i₀)) then (if a = a' then (1 : ℂ) else 0) else 0 := by
      intro p
      by_cases hp : p = (i₀, (a, i₀))
      · subst hp
        by_cases ha : a = a'
        · subst ha; simp
        · simp [ha, Prod.ext_iff]
      · simp [hp]
    simp_rw [h1]
    simp
  have hJ_eq : Jᴴ * J = Vᴴ * V := hJ_iso.trans hV_iso.symm
  obtain ⟨Umat, hUmat, hUJ⟩ := Matrix.exists_unitary_mul_eq_of_conjTranspose_mul_eq J V hJ_eq
  refine ⟨⟨Umat, hUmat⟩, φ₀, hφ₀, ?_⟩
  intro ω
  rw [hV_eq ω, ← hUJ]
  congr 1
  rw [densityConj_mul]
  congr 1
  ext p q
  simp only [densityConj_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply, pureState_apply, φ₀, PiLp.single_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply, J, Matrix.of_apply,
    Equiv.symm_symm]
  have hst : ∀ z : Fin m × (Fin d × Fin m),
      stinespringEquiv d m z = (z.2.1, (z.1, z.2.2)) := fun _ ↦ rfl
  simp only [hst]
  by_cases h : p.1 = i₀ ∧ p.2.2 = i₀ ∧ q.1 = i₀ ∧ q.2.2 = i₀
  · rcases h with ⟨hp1, hp2, hq1, hq2⟩
    have hsum : ∑ x : Fin d,
        (∑ a : Fin d, (if p = (i₀, (a, i₀)) then (1 : ℂ) else 0) * ω a x) *
          star (if q = (i₀, (x, i₀)) then (1 : ℂ) else 0) = ω p.2.1 q.2.1 := by
      rw [Finset.sum_eq_single q.2.1]
      · have hqeq : q = (i₀, (q.2.1, i₀)) := Prod.ext hq1 (Prod.ext rfl hq2)
        have hq1_if : (if q = (i₀, (q.2.1, i₀)) then (1 : ℂ) else 0) = 1 := by
          rw [← hqeq]; simp
        rw [hq1_if, star_one, mul_one]
        rw [Finset.sum_eq_single p.2.1]
        · have hpeq : p = (i₀, (p.2.1, i₀)) := Prod.ext hp1 (Prod.ext rfl hp2)
          have hp1_if : (if p = (i₀, (p.2.1, i₀)) then (1 : ℂ) else 0) = 1 := by
            rw [← hpeq]; simp
          rw [hp1_if, one_mul]
        · intro a _ ha
          have hne : p ≠ (i₀, (a, i₀)) := fun he ↦ ha (congrArg (fun z ↦ z.2.1) he).symm
          simp [hne]
        · intro hp'; exact absurd (Finset.mem_univ _) hp'
      · intro x _ hx
        have hne : q ≠ (i₀, (x, i₀)) := fun he ↦ hx (congrArg (fun z ↦ z.2.1) he).symm
        simp [hne]
      · intro hq'; exact absurd (Finset.mem_univ _) hq'
    rw [hsum, hp1, hp2, hq1, hq2]
    simp
  · have hsum : ∑ x : Fin d,
        (∑ a : Fin d, (if p = (i₀, (a, i₀)) then (1 : ℂ) else 0) * ω a x) *
          star (if q = (i₀, (x, i₀)) then (1 : ℂ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      by_cases hq : q = (i₀, (x, i₀))
      · have hq1 : q.1 = i₀ := congrArg Prod.fst hq
        have hq2 : q.2.2 = i₀ := congrArg (fun z ↦ z.2.2) hq
        have hp_not : ¬(p.1 = i₀ ∧ p.2.2 = i₀) := fun hp ↦ h ⟨hp.1, hp.2, hq1, hq2⟩
        have h0 : ∑ a : Fin d, (if p = (i₀, (a, i₀)) then (1 : ℂ) else 0) * ω a x = 0 :=
          Finset.sum_eq_zero fun a _ ↦ by
            have hne : p ≠ (i₀, (a, i₀)) := fun he ↦
              hp_not ⟨congrArg Prod.fst he, congrArg (fun z ↦ z.2.2) he⟩
            simp [hne]
        rw [h0, zero_mul]
      · simp [hq]
    rw [hsum]
    by_cases hp : (p.1, p.2.2) = (i₀, i₀)
    · have hq_ne : (q.1, q.2.2) ≠ (i₀, i₀) := fun hq ↦
        h ⟨congrArg Prod.fst hp, congrArg Prod.snd hp, congrArg Prod.fst hq, congrArg Prod.snd hq⟩
      simp [hq_ne]
    · simp [hp]

end Papers.arxiv_1905_02110
