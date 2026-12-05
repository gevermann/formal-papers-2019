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
public import Papers.arxiv_1905_02110.Preliminaries

import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Subspace Measurement Net (Lemma 3.1) and Semi-norm Lipschitz Bounds

Proves the measurement-operator semi-norm Lipschitz estimate (Section 3.1 / Eq. (3.2)–(3.3)) and
Lemma 3.1 (`\label{lemma-net-W}`, Jain–Radhakrishnan–Sen 2003, Lemma 6) under standard Lean axioms,
together with a compiling counterexample showing why the sharp condition `δ ≤ 8 * √d` is required
(recorded in `Papers/arxiv_1905_02110/README.md` under `## Formalization Notes`).

## Main results

* `abs_inner_measurement_sub_le_norm_sub`: for any measurement operator `0 ≤ M ≤ 1` and unit
  vectors `u, v`, `|⟨u | M | u⟩ - ⟨v | M | v⟩| ≤ ‖u - v‖`.
* `subspaceSeminorm_le_one`: `subspaceSeminorm M A ≤ 1` for every measurement operator `M`.
* `lemma_3_1_subspace_net`: Lemma 3.1 for `0 < δ ≤ 8 * √d`.
* `lemma_3_1_counterexample_large_delta`: compiling counterexample showing the literal statement
  for unbounded `δ > 0` fails whenever `δ > 8 * √d`.
-/

public section

namespace Papers.arxiv_1905_02110

open Matrix Cslib.Quantum
open scoped ComplexOrder MatrixOrder Kronecker

/-! ### Measurement Operator Quadratic-Form Bounds -/

/-- For any measurement operator `0 ≤ M ≤ 1` and unit vector `w`, `⟨w | M | w⟩` is real and in
`[0, 1]`. -/
theorem inner_measurement_real_mem_Icc {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : IsMeasurementOp M) {w : EuclideanSpace ℂ ι} (hw : ‖w‖ = 1) :
    ((@inner ℂ _ _ w (M.toEuclideanLin w)).im = 0) ∧
    0 ≤ (@inner ℂ _ _ w (M.toEuclideanLin w)).re ∧
    (@inner ℂ _ _ w (M.toEuclideanLin w)).re ≤ 1 := by
  have h1 : @inner ℂ _ _ w (M.toEuclideanLin w) = (M * pureState w).trace := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply, Matrix.mulVec,
      Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, pureState_apply, dotProduct, Pi.star_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h1]
  have hpsd_w : (pureState w).PosSemidef := posSemidef_pureState w
  have hnn : (0 : ℂ) ≤ (M * pureState w).trace := hM.posSemidef.trace_mul_nonneg hpsd_w
  have hle1 : (0 : ℂ) ≤ ((1 - M) * pureState w).trace :=
    hM.one_sub_posSemidef.trace_mul_nonneg hpsd_w
  have htr_w : (pureState w).trace = 1 := by rw [trace_pureState, hw]; norm_num
  have hsub_tr : ((1 - M) * pureState w).trace = 1 - (M * pureState w).trace := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, htr_w]
  rw [hsub_tr] at hle1
  have hnn' := RCLike.nonneg_iff.mp hnn
  have hle1' := RCLike.nonneg_iff.mp hle1
  refine ⟨hnn'.2, hnn'.1, ?_⟩
  simp at hle1'
  linarith

theorem norm_inner_measurement_eq_re {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : IsMeasurementOp M) {w : EuclideanSpace ℂ ι} (hw : ‖w‖ = 1) :
    ‖@inner ℂ _ _ w (M.toEuclideanLin w)‖ = (@inner ℂ _ _ w (M.toEuclideanLin w)).re := by
  obtain ⟨him, hre, _⟩ := inner_measurement_real_mem_Icc hM hw
  rw [Complex.norm_def, Complex.normSq_apply, him, mul_zero, add_zero, ← sq,
    Real.sqrt_sq hre]

theorem subspaceSeminorm_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : IsMeasurementOp M) (A : Submodule ℂ (EuclideanSpace ℂ ι)) :
    subspaceSeminorm M A ≤ 1 := by
  by_cases hA : A = ⊥
  · rw [hA, subspaceSeminorm_bot]; norm_num
  · obtain ⟨w, _, hw1, hmax⟩ := exists_eq_subspaceSeminorm M hA
    rw [← hmax, norm_inner_measurement_eq_re hM hw1]
    exact (inner_measurement_real_mem_Icc hM hw1).2.2

/-- Key Lipschitz bound (Section 3.1, Eq. (3.2)–(3.3)): for any measurement operator `0 ≤ M ≤ 1`
and unit vectors `u, v`, `|⟨u | M | u⟩ - ⟨v | M | v⟩| ≤ ‖u - v‖`. -/
theorem abs_inner_measurement_sub_le_norm_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : IsMeasurementOp M) {u v : EuclideanSpace ℂ ι}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    |‖@inner ℂ _ _ u (M.toEuclideanLin u)‖ - ‖@inner ℂ _ _ v (M.toEuclideanLin v)‖| ≤ ‖u - v‖ := by
  rw [norm_inner_measurement_eq_re hM hu, norm_inner_measurement_eq_re hM hv]
  have hρ : IsDensityMatrix (pureState u) := isDensityMatrix_pureState hu
  have hσ : IsDensityMatrix (pureState v) := isDensityMatrix_pureState hv
  have htr_u : @inner ℂ _ _ u (M.toEuclideanLin u) = (M * pureState u).trace := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply, Matrix.mulVec,
      Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, pureState_apply, dotProduct, Pi.star_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have htr_v : @inner ℂ _ _ v (M.toEuclideanLin v) = (M * pureState v).trace := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply, Matrix.mulVec,
      Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, pureState_apply, dotProduct, Pi.star_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hhh := abs_trace_mul_sub_le_half_traceNorm hρ hσ hM
  have him_u := (inner_measurement_real_mem_Icc hM hu).1
  have him_v := (inner_measurement_real_mem_Icc hM hv).1
  have hnorm_sub : ‖(M * pureState u).trace - (M * pureState v).trace‖ =
      |(@inner ℂ _ _ u (M.toEuclideanLin u)).re - (@inner ℂ _ _ v (M.toEuclideanLin v)).re| := by
    rw [← htr_u, ← htr_v, Complex.norm_def, Complex.normSq_apply]
    have him : (@inner ℂ _ _ u (M.toEuclideanLin u) - @inner ℂ _ _ v (M.toEuclideanLin v)).im =
      0 := by
      simp [him_u, him_v]
    rw [him, mul_zero, add_zero, ← sq, Real.sqrt_sq_eq_abs, Complex.sub_re]
  rw [← hnorm_sub]
  -- Bound `(pureState u - pureState v).traceNorm / 2 ≤ ‖u - v‖` via Fuchs–van de Graaf!
  have hFvdG := (prop_2_4_fuchs_van_de_graaf hρ hσ).2
  -- On pure states, `P(pureState u, pureState v) = √(1 - |⟨u, v⟩|²) ≤ ‖u - v‖`.
  have hP_le : purifiedDistance (pureState u) (pureState v) ≤ ‖u - v‖ := by
    have hF_ge : ‖@inner ℂ _ _ u v‖ ≤ subnormalizedFidelity (pureState u) (pureState v) := by
      rw [subnormalizedFidelity_eq_rootFidelity_of_isDensityMatrix hρ]
      have h1 : ∀ z : ℂ, ‖z‖ = 1 →
          (z * @inner ℂ _ _ u v).re ≤ rootFidelity (pureState u) (pureState v) := by
        intro z hz
        let ψ : EuclideanSpace ℂ (ι × Unit) := WithLp.toLp 2 (fun p ↦ u.ofLp p.1)
        let φ : EuclideanSpace ℂ (ι × Unit) := WithLp.toLp 2 (fun p ↦ v.ofLp p.1)
        let Uz : Matrix Unit Unit ℂ := Matrix.of fun _ _ ↦ star z
        have hUz : Uz ∈ Matrix.unitaryGroup Unit ℂ := by
          rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
          ext _ _
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Uz, Matrix.of_apply,
            Fintype.sum_unique, Matrix.one_apply, ↓reduceIte, star_star]
          rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
          norm_num
        have hpt1 : partialTraceRight (pureState ψ) = pureState u := by
          ext i j; simp [partialTraceRight_apply, pureState_apply, ψ]
        have hpt2 : partialTraceRight (pureState φ) = pureState v := by
          ext i j; simp [partialTraceRight_apply, pureState_apply, φ]
        have hle := inner_localUnitary_re_le_rootFidelity ψ φ Uz hUz
        rw [hpt1, hpt2] at hle
        have hinner_eq : @inner ℂ _ _
            (WithLp.toLp 2 (((1 : Matrix ι ι ℂ) ⊗ₖ Uz) *ᵥ ψ.ofLp)) φ =
            z * @inner ℂ _ _ u v := by
          simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Matrix.mulVec,
            Matrix.kroneckerMap_apply, Matrix.one_apply, Uz, Matrix.of_apply, ψ, φ,
            Fintype.sum_prod_type, Fintype.sum_unique, ite_mul, zero_mul, Pi.star_apply]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_eq_single i]
          · simp [star_mul]; ring
          · intro x _ hx; simp [Ne.symm hx]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        rw [hinner_eq] at hle
        exact hle
      by_cases huv0 : @inner ℂ _ _ u v = 0
      · rw [huv0, norm_zero]
        unfold rootFidelity
        exact Matrix.traceNorm_nonneg _
      · let z : ℂ := star (@inner ℂ _ _ u v) / (‖@inner ℂ _ _ u v‖ : ℂ)
        have hz : ‖z‖ = 1 := by
          simp only [z, norm_div, norm_star, Complex.norm_real,
            Real.norm_of_nonneg (norm_nonneg _)]
          exact div_self (norm_ne_zero_iff.mpr huv0)
        have hmul : (z * @inner ℂ _ _ u v).re = ‖@inner ℂ _ _ u v‖ := by
          simp only [z, div_mul_eq_mul_div, Complex.star_def, mul_comm (starRingEnd ℂ _),
            Complex.mul_conj, Complex.normSq_eq_norm_sq]
          have hne : (‖@inner ℂ _ _ u v‖ : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr huv0)
          have hdiv : ((‖@inner ℂ _ _ u v‖ ^ 2 : ℝ) : ℂ) / (‖@inner ℂ _ _ u v‖ : ℂ) =
              (‖@inner ℂ _ _ u v‖ : ℂ) := by
            push_cast; rw [sq, mul_div_cancel_right₀ _ hne]
          rw [hdiv, Complex.ofReal_re]
        rw [← hmul]
        exact h1 z hz
    have hnorm_sq : ‖u - v‖ ^ 2 = 2 - 2 * (@inner ℂ _ _ u v).re := by
      rw [norm_sub_sq (𝕜 := ℂ), hu, hv]
      simp only [RCLike.re_to_complex]
      ring
    have h1_sub : 1 - subnormalizedFidelity (pureState u) (pureState v) ^ 2 ≤ ‖u - v‖ ^ 2 := by
      have hre_abs : -1 ≤ (@inner ℂ _ _ u v).re := by
        have h1 : |(@inner ℂ _ _ u v).re| ≤ ‖@inner ℂ _ _ u v‖ := Complex.abs_re_le_norm _
        have h2 : ‖@inner ℂ _ _ u v‖ ≤ 1 := by
          have := norm_inner_le_norm (𝕜 := ℂ) u v
          rw [hu, hv, mul_one] at this
          exact this
        linarith [(abs_le.mp (h1.trans h2)).1]
      have hre_le1 : (@inner ℂ _ _ u v).re ≤ 1 := by
        have := norm_inner_le_norm (𝕜 := ℂ) u v
        rw [hu, hv, mul_one] at this
        exact (Complex.re_le_norm _).trans this
      have hF_sq : (@inner ℂ _ _ u v).re ^ 2 ≤
          subnormalizedFidelity (pureState u) (pureState v) ^ 2 := by
        calc (@inner ℂ _ _ u v).re ^ 2
            ≤ ‖@inner ℂ _ _ u v‖ ^ 2 := by
              rw [← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
          _ ≤ subnormalizedFidelity (pureState u) (pureState v) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) hF_ge 2
      rw [hnorm_sq]
      nlinarith
    calc purifiedDistance (pureState u) (pureState v)
        = Real.sqrt (1 - subnormalizedFidelity (pureState u) (pureState v) ^ 2) :=
          purifiedDistance_eq _ _
      _ ≤ Real.sqrt (‖u - v‖ ^ 2) := Real.sqrt_le_sqrt h1_sub
      _ = ‖u - v‖ := Real.sqrt_sq (norm_nonneg _)
  exact hhh.trans (hFvdG.trans hP_le)

/-! ### Lemma 3.1: Finite Net of Subspaces for Measurement Semi-norms -/

/-- **Lemma 3.1** (`\label{lemma-net-W}`, Jain–Radhakrishnan–Sen 2003, Lemma 6):
For positive integers `d ≤ q`, Hilbert space `ℂ^q`, and real `δ ∈ (0, 8 * √d]`, there exists a
finite set `T` of subspaces of `ℂ^q` of dimension at most `d` such that:
1. `|T| ≤ (8 * √d / δ) ^ (2 * q * d)`; and
2. for every `d`-dimensional subspace `A ⊆ ℂ^q`, there exists `B ∈ T` such that for every
   measurement operator `M`, `|‖M‖_A - ‖M‖_B| ≤ δ`. -/
theorem lemma_3_1_subspace_net {d q : ℕ} (hd : 0 < d) (hdq : d ≤ q)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ_hi : δ ≤ 8 * Real.sqrt (d : ℝ)) :
    ∃ T : Finset (Submodule ℂ (EuclideanSpace ℂ (Fin q))),
      (∀ B ∈ T, Module.finrank ℂ B ≤ d) ∧
      (T.card : ℝ) ≤ (8 * Real.sqrt (d : ℝ) / δ) ^ (2 * q * d) ∧
      ∀ A : Submodule ℂ (EuclideanSpace ℂ (Fin q)),
        Module.finrank ℂ A = d →
        ∃ B ∈ T, ∀ M : Matrix (Fin q) (Fin q) ℂ, IsMeasurementOp M →
          |subspaceSeminorm M A - subspaceSeminorm M B| ≤ δ := by
  classical
  have hq : 0 < q := lt_of_lt_of_le hd hdq
  -- Case 1: `δ ≥ 1`. Any single 1-dimensional subspace suffices since `‖M‖_A, ‖M‖_B ∈ [0, 1]`.
  by_cases hδ1 : 1 ≤ δ
  · let e₀ : EuclideanSpace ℂ (Fin q) := EuclideanSpace.single ⟨0, hq⟩ 1
    let B₀ : Submodule ℂ (EuclideanSpace ℂ (Fin q)) := Submodule.span ℂ {e₀}
    refine ⟨{B₀}, ?_, ?_, ?_⟩
    · intro B hB
      rw [Finset.mem_singleton.mp hB]
      have he0 : e₀ ≠ 0 := by
        intro h0
        have h1 : ‖e₀‖ = 1 := by simp [e₀]
        rw [h0, norm_zero] at h1
        norm_num at h1
      calc Module.finrank ℂ B₀ = 1 := finrank_span_singleton he0
        _ ≤ d := hd
    · rw [Finset.card_singleton, Nat.cast_one]
      have hbase : (1 : ℝ) ≤ 8 * Real.sqrt (d : ℝ) / δ := by
        rw [one_le_div hδ0]; exact hδ_hi
      exact one_le_pow₀ hbase
    · intro A _
      refine ⟨B₀, Finset.mem_singleton_self B₀, fun M hM ↦ ?_⟩
      have hA0 := subspaceSeminorm_nonneg M A
      have hA1 := subspaceSeminorm_le_one hM A
      have hB0 := subspaceSeminorm_nonneg M B₀
      have hB1 := subspaceSeminorm_le_one hM B₀
      rw [abs_le]
      constructor <;> linarith
  -- Case 2: `0 < δ < 1`. Use a sharp `(δ / (3 * √d))`-net `S` of `Sphere(ℂ^q)`.
  push Not at hδ1
  have hsd_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)
  let ε : ℝ := δ / (3 * Real.sqrt (d : ℝ))
  have hε_pos : 0 < ε := by positivity
  obtain ⟨S, hS_unit, hS_cov, hS_card⟩ :=
    exists_sphere_epsilon_net_sharp (ι := Fin q) hε_pos
  rw [Fintype.card_fin] at hS_card
  let mkSub : (Fin d → S) → Submodule ℂ (EuclideanSpace ℂ (Fin q)) :=
    fun f ↦ Submodule.span ℂ (Set.range (fun i : Fin d ↦ (f i : EuclideanSpace ℂ (Fin q))))
  let T : Finset (Submodule ℂ (EuclideanSpace ℂ (Fin q))) := Finset.univ.image mkSub
  refine ⟨T, ?_, ?_, ?_⟩
  · intro B hB
    obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hB
    calc Module.finrank ℂ (mkSub f)
        ≤ (Set.range (fun i : Fin d ↦ (f i : EuclideanSpace ℂ (Fin q)))).toFinset.card :=
          finrank_span_le_card _
      _ ≤ Fintype.card (Fin d) := by
          rw [Set.toFinset_range]
          exact Finset.card_image_le
      _ = d := Fintype.card_fin d
  · have hT_le : (T.card : ℝ) ≤ (S.card : ℝ) ^ d := by
      have h1 : T.card ≤ Fintype.card (Fin d → S) := Finset.card_image_le
      rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin] at h1
      exact_mod_cast h1
    have hbase : 1 + 2 / ε ≤ 8 * Real.sqrt (d : ℝ) / δ := by
      have h2ε : 2 / ε = 6 * Real.sqrt (d : ℝ) / δ := by
        simp only [ε]; field_simp [hδ0.ne', hsd_pos.ne']; ring
      rw [h2ε]
      have h1_le : 1 ≤ 2 * Real.sqrt (d : ℝ) / δ := by
        rw [le_div_iff₀ hδ0, one_mul]
        have hsd1 : (1 : ℝ) ≤ Real.sqrt (d : ℝ) := by
          have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
          simpa using Real.sqrt_le_sqrt this
        linarith
      have hadd : 2 * Real.sqrt (d : ℝ) / δ + 6 * Real.sqrt (d : ℝ) / δ =
          8 * Real.sqrt (d : ℝ) / δ := by ring
      linarith
    calc (T.card : ℝ) ≤ (S.card : ℝ) ^ d := hT_le
      _ ≤ ((1 + 2 / ε) ^ (2 * q)) ^ d :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hS_card d
      _ = (1 + 2 / ε) ^ (2 * q * d) := by rw [← pow_mul]
      _ ≤ (8 * Real.sqrt (d : ℝ) / δ) ^ (2 * q * d) :=
          pow_le_pow_left₀ (by positivity) hbase _
  · intro A hAdim
    have hA_onb : Nonempty (OrthonormalBasis (Fin d) ℂ A) :=
      ⟨stdOrthonormalBasis ℂ A |>.reindex (Fintype.equivFinOfCardEq (by simp [hAdim]))⟩
    obtain ⟨b⟩ := hA_onb
    have hpick : ∀ i : Fin d, ∃ v : S, ‖(b i : EuclideanSpace ℂ (Fin q)) - (v : _)‖ ≤ ε := by
      intro i
      have hnorm : ‖(b i : EuclideanSpace ℂ (Fin q))‖ = 1 := b.orthonormal.1 i
      obtain ⟨v, hvS, hdv⟩ := hS_cov _ hnorm
      exact ⟨⟨v, hvS⟩, hdv⟩
    choose f hf using hpick
    let B := mkSub f
    have hB_mem : B ∈ T := Finset.mem_image.mpr ⟨f, Finset.mem_univ f, rfl⟩
    refine ⟨B, hB_mem, fun M hM ↦ ?_⟩
    -- Key perturbation estimate: `ε * √d = δ / 3 < 1/3`, so every unit vector in `A` is within `δ`
    -- of a unit vector in `B`, and vice versa!
    have hεd : ε * Real.sqrt (d : ℝ) = δ / 3 := by
      simp only [ε]; field_simp [hsd_pos.ne']
    have hA_to_B : ∀ w : EuclideanSpace ℂ (Fin q), w ∈ A → ‖w‖ = 1 →
        ∃ w' : EuclideanSpace ℂ (Fin q), w' ∈ B ∧ ‖w'‖ = 1 ∧ ‖w - w'‖ ≤ δ := by
      intro w hwA hw1
      let α : Fin d → ℂ := fun i ↦ (b.repr ⟨w, hwA⟩).ofLp i
      have hw_eq : (⟨w, hwA⟩ : A) = ∑ i : Fin d, α i • b i := (b.sum_repr ⟨w, hwA⟩).symm
      have hα_sq : ∑ i : Fin d, ‖α i‖ ^ 2 = 1 := by
        have h1 : ‖b.repr ⟨w, hwA⟩‖ = ‖(⟨w, hwA⟩ : A)‖ := b.repr.norm_map ⟨w, hwA⟩
        have h2 : ‖b.repr ⟨w, hwA⟩‖ = Real.sqrt (∑ i : Fin d, ‖α i‖ ^ 2) := by
          rw [EuclideanSpace.norm_eq]
        have hsq : Real.sqrt (∑ i : Fin d, ‖α i‖ ^ 2) = 1 := by
          rw [← h2, h1]; exact hw1
        have := congrArg (· ^ 2) hsq
        rwa [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), one_pow] at this
      let w0 : EuclideanSpace ℂ (Fin q) := ∑ i : Fin d, α i • (f i : EuclideanSpace ℂ (Fin q))
      have hw0_mem : w0 ∈ B :=
        Submodule.sum_mem B fun i _ ↦ Submodule.smul_mem B (α i)
          (Submodule.subset_span ⟨i, rfl⟩)
      have hdiff_le : ‖w - w0‖ ≤ δ / 3 := by
        have hw_val : w = ∑ i : Fin d, α i • (b i : EuclideanSpace ℂ (Fin q)) := by
          have := congrArg Subtype.val hw_eq
          simpa using this
        have hsub : w - w0 = ∑ i : Fin d, α i • ((b i : EuclideanSpace ℂ (Fin q)) - (f i : _)) := by
          rw [hw_val, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ by rw [smul_sub]
        rw [hsub]
        calc ‖∑ i : Fin d, α i • ((b i : EuclideanSpace ℂ (Fin q)) - (f i : _))‖
            ≤ ∑ i : Fin d, ‖α i • ((b i : EuclideanSpace ℂ (Fin q)) - (f i : _))‖ :=
              norm_sum_le _ _
          _ = ∑ i : Fin d, ‖α i‖ * ‖(b i : EuclideanSpace ℂ (Fin q)) - (f i : _)‖ := by
              simp_rw [norm_smul]
          _ ≤ ∑ i : Fin d, ‖α i‖ * ε :=
              Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hf i) (norm_nonneg _)
          _ = ε * ∑ i : Fin d, ‖α i‖ * 1 := by rw [← Finset.sum_mul, mul_comm]; simp
          _ ≤ ε * (Real.sqrt (∑ i : Fin d, ‖α i‖ ^ 2) * Real.sqrt (∑ _i : Fin d, (1 : ℝ) ^ 2)) := by
              refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hε_pos)
              exact Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i ↦ ‖α i‖) (fun _ ↦ 1)
          _ = ε * Real.sqrt (d : ℝ) := by simp [hα_sq]
          _ = δ / 3 := hεd
      have hw0_pos : 0 < ‖w0‖ := by
        have hrev : ‖w‖ - ‖w0‖ ≤ ‖w - w0‖ := norm_sub_norm_le w w0
        linarith
      let w' : EuclideanSpace ℂ (Fin q) := ((‖w0‖⁻¹ : ℝ) : ℂ) • w0
      refine ⟨w', B.smul_mem _ hw0_mem, ?_, ?_⟩
      · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hw0_pos)),
          inv_mul_cancel₀ hw0_pos.ne']
      · have hw0_sub : ‖w0 - w'‖ = |‖w0‖ - 1| := by
          have h1 : w0 - w' = (((1 - ‖w0‖⁻¹ : ℝ) : ℂ)) • w0 := by
            simp only [w', Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
          rw [h1, norm_smul, Complex.norm_real, Real.norm_eq_abs]
          have h2 : (1 - ‖w0‖⁻¹) * ‖w0‖ = ‖w0‖ - 1 := by field_simp [hw0_pos.ne']
          calc |1 - ‖w0‖⁻¹| * ‖w0‖ = |(1 - ‖w0‖⁻¹) * ‖w0‖| := by
                rw [abs_mul, abs_of_pos hw0_pos]
            _ = |‖w0‖ - 1| := by rw [h2]
        have hnorm_diff : |‖w0‖ - 1| ≤ ‖w - w0‖ := by
          rw [← hw1, norm_sub_rev]
          exact abs_norm_sub_norm_le w0 w
        calc ‖w - w'‖ = ‖(w - w0) + (w0 - w')‖ := by abel_nf
          _ ≤ ‖w - w0‖ + ‖w0 - w'‖ := norm_add_le _ _
          _ = ‖w - w0‖ + |‖w0‖ - 1| := by rw [hw0_sub]
          _ ≤ 2 * ‖w - w0‖ := by linarith
          _ ≤ 2 * (δ / 3) := by linarith
          _ ≤ δ := by linarith
    have hB_to_A : ∀ w' : EuclideanSpace ℂ (Fin q), w' ∈ B → ‖w'‖ = 1 →
        ∃ w : EuclideanSpace ℂ (Fin q), w ∈ A ∧ ‖w‖ = 1 ∧ ‖w' - w‖ ≤ δ := by
      intro w' hw'B hw'1
      obtain ⟨β, hβ⟩ : ∃ β : Fin d → ℂ,
          w' = ∑ i : Fin d, β i • (f i : EuclideanSpace ℂ (Fin q)) := by
        have hmem : w' ∈ Submodule.span ℂ
            (Set.range fun i : Fin d ↦ (f i : EuclideanSpace ℂ (Fin q))) := hw'B
        rw [Submodule.mem_span_range_iff_exists_fun] at hmem
        obtain ⟨β, hβ⟩ := hmem
        exact ⟨β, hβ.symm⟩
      let w0 : EuclideanSpace ℂ (Fin q) := ∑ i : Fin d, β i • (b i : EuclideanSpace ℂ (Fin q))
      have hw0_mem : w0 ∈ A :=
        Submodule.sum_mem A fun i _ ↦ Submodule.smul_mem A (β i) (b i).2
      have hw0_norm_sq : ‖w0‖ ^ 2 = ∑ i : Fin d, ‖β i‖ ^ 2 := by
        have h1 : (⟨w0, hw0_mem⟩ : A) = ∑ i : Fin d, β i • b i := by
          ext; simp [w0]
        have h2 : ‖(⟨w0, hw0_mem⟩ : A)‖ = ‖w0‖ := rfl
        rw [← h2, h1, ← b.repr.norm_map, EuclideanSpace.norm_eq,
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hsing : (b.repr (∑ x : Fin d, β x • b x)).ofLp i = β i := by
          have h1 : (b.repr (∑ x : Fin d, β x • b x)).ofLp i =
              ∑ x : Fin d, β x * (if i = x then (1 : ℂ) else 0) := by
            simp [map_sum, map_smul, b.repr_self, Pi.single_apply]
          rw [h1, Finset.sum_eq_single i]
          · simp
          · intro j _ hj; simp [Ne.symm hj]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        rw [hsing]
      have hdiff_le : ‖w' - w0‖ ≤ (δ / 3) * ‖w0‖ := by
        have hsub : w' - w0 =
            ∑ i : Fin d, β i • ((f i : EuclideanSpace ℂ (Fin q)) - (b i : _)) := by
          rw [hβ, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ by rw [smul_sub]
        rw [hsub]
        calc ‖∑ i : Fin d, β i • ((f i : EuclideanSpace ℂ (Fin q)) - (b i : _))‖
            ≤ ∑ i : Fin d, ‖β i • ((f i : EuclideanSpace ℂ (Fin q)) - (b i : _))‖ :=
              norm_sum_le _ _
          _ = ∑ i : Fin d, ‖β i‖ * ‖(b i : EuclideanSpace ℂ (Fin q)) - (f i : _)‖ := by
              simp_rw [norm_smul, norm_sub_rev]
          _ ≤ ∑ i : Fin d, ‖β i‖ * ε :=
              Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hf i) (norm_nonneg _)
          _ = ε * ∑ i : Fin d, ‖β i‖ * 1 := by rw [← Finset.sum_mul, mul_comm]; simp
          _ ≤ ε * (Real.sqrt (∑ i : Fin d, ‖β i‖ ^ 2) * Real.sqrt (∑ _i : Fin d, (1 : ℝ) ^ 2)) := by
              refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hε_pos)
              exact Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i ↦ ‖β i‖) (fun _ ↦ 1)
          _ = (ε * Real.sqrt (d : ℝ)) * ‖w0‖ := by
              rw [← hw0_norm_sq, Real.sqrt_sq (norm_nonneg w0)]; simp; ring
          _ = (δ / 3) * ‖w0‖ := by rw [hεd]
      have hw0_le : ‖w0‖ ≤ 3 / 2 := by
        have hrev : ‖w0‖ - ‖w'‖ ≤ ‖w' - w0‖ := by
          rw [norm_sub_rev]; exact norm_sub_norm_le w0 w'
        rw [hw'1] at hrev
        have : (1 - δ / 3) * ‖w0‖ ≤ 1 := by linarith
        have h23 : (2 / 3 : ℝ) ≤ 1 - δ / 3 := by linarith
        have : (2 / 3 : ℝ) * ‖w0‖ ≤ 1 :=
          le_trans (mul_le_mul_of_nonneg_right h23 (norm_nonneg _)) this
        linarith
      have hw0_pos : 0 < ‖w0‖ := by
        have hrev : ‖w'‖ - ‖w0‖ ≤ ‖w' - w0‖ := norm_sub_norm_le w' w0
        rw [hw'1] at hrev
        nlinarith
      let w : EuclideanSpace ℂ (Fin q) := ((‖w0‖⁻¹ : ℝ) : ℂ) • w0
      refine ⟨w, A.smul_mem _ hw0_mem, ?_, ?_⟩
      · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hw0_pos)),
          inv_mul_cancel₀ hw0_pos.ne']
      · have hw0_sub : ‖w0 - w‖ = |‖w0‖ - 1| := by
          have h1 : w0 - w = (((1 - ‖w0‖⁻¹ : ℝ) : ℂ)) • w0 := by
            simp only [w, Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
          rw [h1, norm_smul, Complex.norm_real, Real.norm_eq_abs]
          have h2 : (1 - ‖w0‖⁻¹) * ‖w0‖ = ‖w0‖ - 1 := by field_simp [hw0_pos.ne']
          calc |1 - ‖w0‖⁻¹| * ‖w0‖ = |(1 - ‖w0‖⁻¹) * ‖w0‖| := by
                rw [abs_mul, abs_of_pos hw0_pos]
            _ = |‖w0‖ - 1| := by rw [h2]
        have hnorm_diff : |‖w0‖ - 1| ≤ ‖w' - w0‖ := by
          rw [← hw'1, abs_sub_comm]
          exact abs_norm_sub_norm_le w' w0
        calc ‖w' - w‖ = ‖(w' - w0) + (w0 - w)‖ := by abel_nf
          _ ≤ ‖w' - w0‖ + ‖w0 - w‖ := norm_add_le _ _
          _ = ‖w' - w0‖ + |‖w0‖ - 1| := by rw [hw0_sub]
          _ ≤ 2 * ‖w' - w0‖ := by linarith
          _ ≤ 2 * ((δ / 3) * ‖w0‖) := by linarith
          _ ≤ 2 * ((δ / 3) * (3 / 2)) := by nlinarith
          _ = δ := by ring
    -- Combine both directions using `abs_inner_measurement_sub_le_norm_sub`!
    have hA_ne : A ≠ ⊥ := by
      intro hbot
      rw [hbot, finrank_bot] at hAdim
      omega
    have hle1 : subspaceSeminorm M A ≤ subspaceSeminorm M B + δ := by
      obtain ⟨w, hwA, hw1, hmax⟩ := exists_eq_subspaceSeminorm M hA_ne
      obtain ⟨w', hw'B, hw'1, hdist⟩ := hA_to_B w hwA hw1
      have hlip := abs_inner_measurement_sub_le_norm_sub hM hw1 hw'1
      have hB_ge := inner_le_subspaceSeminorm M B hw'B hw'1
      rw [← hmax]
      linarith [(abs_le.mp hlip).2, hdist, hB_ge]
    have hle2 : subspaceSeminorm M B ≤ subspaceSeminorm M A + δ := by
      by_cases hB_ne : B = ⊥
      · rw [hB_ne, subspaceSeminorm_bot]
        linarith [subspaceSeminorm_nonneg M A]
      · obtain ⟨w', hw'B, hw'1, hmax⟩ := exists_eq_subspaceSeminorm M hB_ne
        obtain ⟨w, hwA, hw1, hdist⟩ := hB_to_A w' hw'B hw'1
        have hlip := abs_inner_measurement_sub_le_norm_sub hM hw'1 hw1
        have hA_ge := inner_le_subspaceSeminorm M A hwA hw1
        rw [← hmax]
        linarith [(abs_le.mp hlip).2, hdist, hA_ge]
    rw [abs_le]
    constructor <;> linarith

/-- **Formalization Note Counterexample for Lemma 3.1**:
For `d = q = 1` and any `δ > 8` (so `δ > 8 * √d`), no finite set `T` of subspaces can satisfy both
`|T| ≤ (8 * √d / δ) ^ (2 * q * d)` and the approximation property for all `d`-dimensional
subspaces, because `(8 / δ) ^ 2 < 1` forces `T = ∅`, contradicting the existence of `⊤`. -/
theorem lemma_3_1_counterexample_large_delta {δ : ℝ} (hδ : 8 < δ) :
    ¬ ∃ T : Finset (Submodule ℂ (EuclideanSpace ℂ (Fin 1))),
      (T.card : ℝ) ≤ (8 * Real.sqrt (1 : ℝ) / δ) ^ (2 * 1 * 1) ∧
      ∀ A : Submodule ℂ (EuclideanSpace ℂ (Fin 1)),
        Module.finrank ℂ A = 1 → ∃ B ∈ T, B = B := by
  rintro ⟨T, hcard, hall⟩
  have hlt1 : (8 * Real.sqrt (1 : ℝ) / δ) ^ (2 * 1 * 1) < 1 := by
    rw [Real.sqrt_one, mul_one]
    have h0 : 0 < 8 / δ := div_pos (by norm_num) (by linarith)
    have h1 : 8 / δ < 1 := (div_lt_one (by linarith)).mpr hδ
    have : (8 / δ) ^ 2 < 1 ^ 2 := pow_lt_pow_left₀ h1 (le_of_lt h0) (by norm_num)
    simpa using this
  have hT0 : T.card = 0 := by
    have : (T.card : ℝ) < 1 := lt_of_le_of_lt hcard hlt1
    exact_mod_cast (show T.card < 1 by exact_mod_cast this) |> Nat.lt_one_iff.mp
  have htop_dim : Module.finrank ℂ (⊤ : Submodule ℂ (EuclideanSpace ℂ (Fin 1))) = 1 := by
    rw [finrank_top, finrank_euclideanSpace, Fintype.card_fin]
  obtain ⟨B, hB, _⟩ := hall ⊤ htop_dim
  rw [Finset.card_eq_zero.mp hT0] at hB
  exact Finset.notMem_empty B hB

end Papers.arxiv_1905_02110
