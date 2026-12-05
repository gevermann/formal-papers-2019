module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnold Filtser, Lee-Ad Gottlieb, Robert
   Krauthgamer, "Labelings vs. Embeddings: On Distributed Representations of Distances",
   arXiv:1907.06857, https://arxiv.org/abs/1907.06857. Original paper copyright (c) 2019 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1907_06857.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.GramFactorization

/-!
# Isometric Embedding of Finite $\ell_p$ Subsets into Squared Euclidean Space ($p \in [1, 2]$)

Proves the classical Schoenberg–Deza–Laurent embedding cited in Theorem 3.1 of `arXiv:1907.06857`:
for any `p ∈ [1, 2]`, every finite subset of $\ell_p^d$ embeds isometrically into squared
Euclidean space, i.e., there exists `φ : Fin n → EuclideanSpace ℝ (Fin n)` with
`‖φ i - φ j‖ ^ 2 = dist (x i) (x j)` for all `i, j`.

The proof is completely unconditional under standard Lean axioms via:
1. The cosine fractional-power integral `|a|^p = C_p ∫₀^∞ (1 - cos(t a)) t^(-1-p) dt` for
   `p ∈ (0, 2)`, showing `‖x_i - x_j‖_p^p` is conditionally negative definite (CND).
2. Schoenberg's Gram factorization (`TauCeti.Analysis.Matrix.GramFactorization`), realizing any
   CND distance as squared Euclidean distance `‖ψ_i - ψ_j‖_2^2`.
3. Power-series positivity of the Gaussian kernel `exp(-s ‖ψ_i - ψ_j‖_2^2)` via `Fintype.sum_pow`.
4. The Laplace fractional-power integral `r^α = C'_α ∫₀^∞ (1 - exp(-s r)) s^(-1-α) ds` for
   `α = 1 / p ∈ (0, 1)`, showing `‖x_i - x_j‖_p` is CND and applying Gram factorization again.

## Main results

* `Papers.arxiv_1907_06857.exists_euclidean_sq_dist_eq_lp_dist`: finite $\ell_p \hookrightarrow
  L_2^2$ embedding for all `p ∈ [1, 2]`.
-/

public section

namespace Papers.arxiv_1907_06857

open MeasureTheory Set
open scoped ENNReal BigOperators

private lemma one_sub_cos_nonneg (u : ℝ) : 0 ≤ 1 - Real.cos u := by
  linarith [Real.cos_le_one u]

private lemma one_sub_cos_le_sq_div_two (u : ℝ) : 1 - Real.cos u ≤ u ^ 2 / 2 := by
  have hcos : Real.cos u = 1 - 2 * (Real.sin (u / 2)) ^ 2 := by
    have h := Real.cos_two_mul (u / 2)
    have h2 : 2 * (u / 2) = u := by ring
    rw [h2] at h
    have hsc := Real.sin_sq_add_cos_sq (u / 2)
    linarith
  have hsin : |Real.sin (u / 2)| ≤ |u / 2| := Real.abs_sin_le_abs
  have hsq : (Real.sin (u / 2)) ^ 2 ≤ (u / 2) ^ 2 := by
    rw [← sq_abs (Real.sin (u / 2)), ← sq_abs (u / 2)]
    exact pow_le_pow_left₀ (abs_nonneg _) hsin 2
  nlinarith

private lemma integrableOn_one_sub_cos_mul_rpow {p : ℝ} (hp0 : 0 < p) (hp2 : p < 2) (a : ℝ) :
    IntegrableOn (fun t : ℝ ↦ (1 - Real.cos (t * a)) * t ^ (-1 - p)) (Ioi 0) := by
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ (1 - Real.cos (t * a)) * t ^ (-1 - p))
      (volume.restrict (Ioi 0)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    intro t ht
    have ht0 : t ≠ 0 := ne_of_gt ht
    exact ((continuousAt_const.sub (Real.continuous_cos.continuousAt.comp
      (continuousAt_id.mul continuousAt_const))).mul
      (Real.continuousAt_rpow_const t (-1 - p) (Or.inl ht0))).continuousWithinAt
  have hIoc : IntegrableOn (fun t : ℝ ↦ (1 - Real.cos (t * a)) * t ^ (-1 - p)) (Ioc 0 1) := by
    have hdom : IntegrableOn (fun t : ℝ ↦ (a ^ 2 / 2) * t ^ (1 - p)) (Ioc 0 1) := by
      have hr : IntervalIntegrable (fun t : ℝ ↦ t ^ (1 - p)) volume 0 1 :=
        intervalIntegral.intervalIntegrable_rpow' (by linarith)
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hr |>.const_mul _
    refine hdom.mono' (hmeas.mono_set Ioc_subset_Ioi_self) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht0 : 0 < t := ht.1
    rw [Real.norm_of_nonneg (mul_nonneg (one_sub_cos_nonneg _) (Real.rpow_nonneg ht0.le _))]
    calc (1 - Real.cos (t * a)) * t ^ (-1 - p)
        ≤ ((t * a) ^ 2 / 2) * t ^ (-1 - p) :=
          mul_le_mul_of_nonneg_right (one_sub_cos_le_sq_div_two (t * a))
            (Real.rpow_nonneg ht0.le _)
      _ = (a ^ 2 / 2) * (t ^ (2 : ℝ) * t ^ (-1 - p)) := by rw [Real.rpow_two]; ring
      _ = (a ^ 2 / 2) * t ^ (1 - p) := by rw [← Real.rpow_add ht0]; congr 2; ring
  have hIoi1 : IntegrableOn (fun t : ℝ ↦ (1 - Real.cos (t * a)) * t ^ (-1 - p)) (Ioi 1) := by
    have hdom : IntegrableOn (fun t : ℝ ↦ (2 : ℝ) * t ^ (-1 - p)) (Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul 2
    refine hdom.mono' (hmeas.mono_set (Ioi_subset_Ioi zero_le_one)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := lt_trans zero_lt_one ht
    rw [Real.norm_of_nonneg (mul_nonneg (one_sub_cos_nonneg _) (Real.rpow_nonneg ht0.le _))]
    have hle2 : 1 - Real.cos (t * a) ≤ 2 := by linarith [Real.neg_one_le_cos (t * a)]
    exact mul_le_mul_of_nonneg_right hle2 (Real.rpow_nonneg ht0.le _)
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  exact hIoc.union hIoi1

private lemma cosine_rpow_integral {p : ℝ} (hp0 : 0 < p) (hp2 : p < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : ℝ,
      IntegrableOn (fun t : ℝ ↦ (1 - Real.cos (t * a)) * t ^ (-1 - p)) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), (1 - Real.cos (t * a)) * t ^ (-1 - p) = C * |a| ^ p := by
  let g : ℝ → ℝ := fun u ↦ (1 - Real.cos u) * u ^ (-1 - p)
  have hg_int : IntegrableOn g (Ioi 0) := by
    simpa only [g, mul_one] using integrableOn_one_sub_cos_mul_rpow hp0 hp2 1
  let C : ℝ := ∫ u in Ioi (0 : ℝ), g u
  have hC_pos : 0 < C := by
    have hnonneg : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] g := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      exact mul_nonneg (one_sub_cos_nonneg u) (Real.rpow_nonneg (le_of_lt hu) _)
    rw [setIntegral_pos_iff_support_of_nonneg_ae hnonneg hg_int]
    have hsub : Ioo (1 : ℝ) (3 / 2) ⊆ Function.support g ∩ Ioi 0 := by
      intro u hu
      have hu0 : 0 < u := lt_trans zero_lt_one hu.1
      have hcos_lt : Real.cos u < 1 := by
        have hpi : (3 / 2 : ℝ) < Real.pi := by linarith [Real.two_le_pi]
        have hlt : Real.cos u < Real.cos 0 :=
          Real.strictAntiOn_cos (Set.mem_Icc.mpr ⟨le_rfl, Real.pi_pos.le⟩)
            (Set.mem_Icc.mpr ⟨hu0.le, (lt_trans hu.2 hpi).le⟩) hu0
        simpa using hlt
      refine ⟨?_, hu0⟩
      simp only [Function.mem_support, g, ne_eq]
      exact mul_ne_zero (by linarith) (Real.rpow_pos_of_pos hu0 _).ne'
    calc (0 : ℝ≥0∞) < volume (Ioo (1 : ℝ) (3 / 2)) := by
          rw [Real.volume_Ioo]; norm_num
      _ ≤ volume (Function.support g ∩ Ioi 0) := measure_mono hsub
  refine ⟨C, hC_pos, fun a ↦ ⟨integrableOn_one_sub_cos_mul_rpow hp0 hp2 a, ?_⟩⟩
  by_cases ha : a = 0
  · subst ha
    have hzero : (fun t : ℝ ↦ (1 - Real.cos (t * 0)) * t ^ (-1 - p)) = fun _ ↦ 0 := by
      funext t; simp
    rw [hzero, abs_zero, Real.zero_rpow hp0.ne', mul_zero, integral_zero]
  · have habs : 0 < |a| := abs_pos.mpr ha
    have hpoint : ∀ t ∈ Ioi (0 : ℝ),
        (1 - Real.cos (t * a)) * t ^ (-1 - p) = |a| ^ (1 + p) * g (|a| * t) := by
      intro t ht
      have hcos_eq : Real.cos (t * a) = Real.cos (|a| * t) := by
        rcases lt_or_gt_of_ne ha with hneg | hpos
        · rw [abs_of_neg hneg]
          have : t * a = -(-a * t) := by ring
          rw [this, Real.cos_neg]
        · rw [abs_of_pos hpos, mul_comm]
      dsimp only [g]
      rw [hcos_eq, Real.mul_rpow habs.le (le_of_lt ht)]
      have hpow : |a| ^ (1 + p) * |a| ^ (-1 - p) = 1 := by
        rw [← Real.rpow_add habs]
        have : (1 + p) + (-1 - p) = 0 := by ring
        rw [this, Real.rpow_zero]
      calc (1 - Real.cos (|a| * t)) * t ^ (-1 - p)
          = (|a| ^ (1 + p) * |a| ^ (-1 - p)) * ((1 - Real.cos (|a| * t)) * t ^ (-1 - p)) := by
            rw [hpow, one_mul]
        _ = |a| ^ (1 + p) * ((1 - Real.cos (|a| * t)) * (|a| ^ (-1 - p) * t ^ (-1 - p))) := by
            ring
    rw [setIntegral_congr_fun measurableSet_Ioi hpoint, integral_const_mul,
      integral_comp_mul_left_Ioi g 0 habs, mul_zero, smul_eq_mul]
    have hpow2 : |a| ^ (1 + p) * |a|⁻¹ = |a| ^ p := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add habs]
      congr 1; ring
    calc |a| ^ (1 + p) * (|a|⁻¹ * C) = C * (|a| ^ (1 + p) * |a|⁻¹) := by ring
      _ = C * |a| ^ p := by rw [hpow2]

private lemma integrableOn_one_sub_exp_mul_rpow {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {r : ℝ}
    (hr : 0 ≤ r) :
    IntegrableOn (fun s : ℝ ↦ (1 - Real.exp (-s * r)) * s ^ (-1 - α)) (Ioi 0) := by
  have hnonneg : ∀ s : ℝ, 0 < s → 0 ≤ (1 - Real.exp (-s * r)) * s ^ (-1 - α) := fun s hs ↦
    mul_nonneg (by linarith [Real.exp_le_one_iff.mpr (by nlinarith : -s * r ≤ 0)])
      (Real.rpow_nonneg hs.le _)
  have hmeas : AEStronglyMeasurable (fun s : ℝ ↦ (1 - Real.exp (-s * r)) * s ^ (-1 - α))
      (volume.restrict (Ioi 0)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    intro s hs
    have hs0 : s ≠ 0 := ne_of_gt hs
    exact ((continuousAt_const.sub (Real.continuous_exp.continuousAt.comp
      (continuousAt_neg.mul continuousAt_const))).mul
      (Real.continuousAt_rpow_const s (-1 - α) (Or.inl hs0))).continuousWithinAt
  have hIoc : IntegrableOn (fun s : ℝ ↦ (1 - Real.exp (-s * r)) * s ^ (-1 - α)) (Ioc 0 1) := by
    have hdom : IntegrableOn (fun s : ℝ ↦ r * s ^ (-α)) (Ioc 0 1) := by
      have h1 : IntervalIntegrable (fun s : ℝ ↦ s ^ (-α)) volume 0 1 :=
        intervalIntegral.intervalIntegrable_rpow' (by linarith)
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp h1 |>.const_mul r
    refine hdom.mono' (hmeas.mono_set Ioc_subset_Ioi_self) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hs0 : 0 < s := hs.1
    rw [Real.norm_of_nonneg (hnonneg s hs0)]
    have h1 : 1 - Real.exp (-s * r) ≤ s * r := by linarith [Real.add_one_le_exp (-s * r)]
    calc (1 - Real.exp (-s * r)) * s ^ (-1 - α)
        ≤ (s * r) * s ^ (-1 - α) := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hs0.le _)
      _ = r * (s ^ (1 : ℝ) * s ^ (-1 - α)) := by rw [Real.rpow_one]; ring
      _ = r * s ^ (-α) := by rw [← Real.rpow_add hs0]; congr 2; ring
  have hIoi1 : IntegrableOn (fun s : ℝ ↦ (1 - Real.exp (-s * r)) * s ^ (-1 - α)) (Ioi 1) := by
    have hdom : IntegrableOn (fun s : ℝ ↦ s ^ (-1 - α)) (Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
    refine hdom.mono' (hmeas.mono_set (Ioi_subset_Ioi zero_le_one)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs0 : 0 < s := lt_trans zero_lt_one hs
    rw [Real.norm_of_nonneg (hnonneg s hs0)]
    have h1 : 1 - Real.exp (-s * r) ≤ 1 := by linarith [Real.exp_pos (-s * r)]
    calc (1 - Real.exp (-s * r)) * s ^ (-1 - α)
        ≤ 1 * s ^ (-1 - α) := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hs0.le _)
      _ = s ^ (-1 - α) := one_mul _
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  exact hIoc.union hIoi1

private lemma exp_rpow_integral {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 0 ≤ r →
      IntegrableOn (fun s : ℝ ↦ (1 - Real.exp (-s * r)) * s ^ (-1 - α)) (Ioi 0) ∧
      ∫ s in Ioi (0 : ℝ), (1 - Real.exp (-s * r)) * s ^ (-1 - α) = C * r ^ α := by
  let g : ℝ → ℝ := fun u ↦ (1 - Real.exp (-u)) * u ^ (-1 - α)
  have hg_nonneg : ∀ u : ℝ, 0 < u → 0 ≤ g u := fun u hu ↦
    mul_nonneg (by linarith [Real.exp_le_one_iff.mpr (by linarith : -u ≤ 0)])
      (Real.rpow_nonneg hu.le _)
  have hg_int : IntegrableOn g (Ioi 0) := by
    simpa only [g, mul_one] using integrableOn_one_sub_exp_mul_rpow hα0 hα1 zero_le_one
  let C : ℝ := ∫ u in Ioi (0 : ℝ), g u
  have hC_pos : 0 < C := by
    have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] g := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      exact hg_nonneg u hu
    rw [setIntegral_pos_iff_support_of_nonneg_ae hnn hg_int]
    have hsub : Ioo (1 : ℝ) 2 ⊆ Function.support g ∩ Ioi 0 := by
      intro u hu
      have hu0 : 0 < u := lt_trans zero_lt_one hu.1
      have hexp_lt : Real.exp (-u) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      refine ⟨?_, hu0⟩
      simp only [Function.mem_support, g, ne_eq]
      exact mul_ne_zero (by linarith) (Real.rpow_pos_of_pos hu0 _).ne'
    calc (0 : ℝ≥0∞) < volume (Ioo (1 : ℝ) 2) := by
          rw [Real.volume_Ioo]; norm_num
      _ ≤ volume (Function.support g ∩ Ioi 0) := measure_mono hsub
  refine ⟨C, hC_pos, fun r hr ↦ ⟨integrableOn_one_sub_exp_mul_rpow hα0 hα1 hr, ?_⟩⟩
  rcases eq_or_lt_of_le hr with rfl | hrpos
  · have hzero : (fun s : ℝ ↦ (1 - Real.exp (-s * 0)) * s ^ (-1 - α)) = fun _ ↦ 0 := by
      funext s; simp
    rw [hzero, Real.zero_rpow hα0.ne', mul_zero, integral_zero]
  · have hpoint : ∀ s ∈ Ioi (0 : ℝ),
        (1 - Real.exp (-s * r)) * s ^ (-1 - α) = r ^ (1 + α) * g (r * s) := by
      intro s hs
      dsimp only [g]
      have harg : -s * r = -(r * s) := by ring
      rw [harg, Real.mul_rpow hrpos.le (le_of_lt hs)]
      have hpow : r ^ (1 + α) * r ^ (-1 - α) = 1 := by
        rw [← Real.rpow_add hrpos]
        have : (1 + α) + (-1 - α) = 0 := by ring
        rw [this, Real.rpow_zero]
      calc (1 - Real.exp (-(r * s))) * s ^ (-1 - α)
          = (r ^ (1 + α) * r ^ (-1 - α)) * ((1 - Real.exp (-(r * s))) * s ^ (-1 - α)) := by
            rw [hpow, one_mul]
        _ = r ^ (1 + α) * ((1 - Real.exp (-(r * s))) * (r ^ (-1 - α) * s ^ (-1 - α))) := by
            ring
    rw [setIntegral_congr_fun measurableSet_Ioi hpoint, integral_const_mul,
      integral_comp_mul_left_Ioi g 0 hrpos, mul_zero, smul_eq_mul]
    have hpow2 : r ^ (1 + α) * r⁻¹ = r ^ α := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hrpos]
      congr 1; ring
    calc r ^ (1 + α) * (r⁻¹ * C) = C * (r ^ (1 + α) * r⁻¹) := by ring
      _ = C * r ^ α := by rw [hpow2]

/-- **Schoenberg Gram realization**: any symmetric, zero-diagonal, conditionally negative definite
kernel `D` on `Fin n` is realized as squared Euclidean distances in `EuclideanSpace ℝ (Fin n)`. -/
private lemma exists_euclidean_of_cnd {n : ℕ} (D : Fin n → Fin n → ℝ)
    (hsym : ∀ i j, D i j = D j i) (hdiag : ∀ i, D i i = 0)
    (hcnd : ∀ c : Fin n → ℝ, ∑ i, c i = 0 → ∑ i, ∑ j, c i * c j * D i j ≤ 0) :
    ∃ ψ : Fin n → EuclideanSpace ℝ (Fin n), ∀ i j, ‖ψ i - ψ j‖ ^ 2 = D i j := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i⟩
  let i₀ : Fin n := ⟨0, hn⟩
  let G : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ (D i i₀ + D j i₀ - D i j) / 2
  have hG_herm : G.IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, G, Matrix.of_apply, hsym j i]
    ring
  have hG_psd : G.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hG_herm, fun v ↦ ?_⟩
    let S : ℝ := ∑ l : Fin n, v l
    let w : Fin n → ℝ := fun k ↦ v k - if k = i₀ then S else 0
    have hw_sum : ∑ k : Fin n, w k = 0 := by
      simp [w, Finset.sum_sub_distrib, S]
    have hquad : star v ⬝ᵥ G.mulVec v = -(1 / 2 : ℝ) * ∑ i, ∑ j, w i * w j * D i j := by
      have hlhs : star v ⬝ᵥ G.mulVec v =
          ∑ i : Fin n, ∑ j : Fin n, v i * v j * ((D i i₀ + D j i₀ - D i j) / 2) := by
        simp only [dotProduct, Matrix.mulVec, star_trivial, G, Matrix.of_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      have hrhs : ∑ i : Fin n, ∑ j : Fin n, w i * w j * D i j =
          (∑ i, ∑ j, v i * v j * D i j) - 2 * S * (∑ i, v i * D i i₀) := by
        have h1 : ∀ i j : Fin n, w i * w j * D i j =
            v i * v j * D i j -
            v i * (if j = i₀ then S else 0) * D i j -
            (if i = i₀ then S else 0) * v j * D i j +
            (if i = i₀ then S else 0) * (if j = i₀ then S else 0) * D i j := fun i j ↦ by
          dsimp only [w]; ring
        simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib]
        have ht1 : ∑ i : Fin n, ∑ j : Fin n, v i * (if j = i₀ then S else 0) * D i j =
            S * ∑ i : Fin n, v i * D i i₀ := by
          have : ∀ i : Fin n, ∑ j : Fin n, v i * (if j = i₀ then S else 0) * D i j =
              S * (v i * D i i₀) := fun i ↦ by
            simp only [mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
              ↓reduceIte]
            ring
          simp_rw [this, ← Finset.mul_sum]
        have ht2 : ∑ i : Fin n, ∑ j : Fin n, (if i = i₀ then S else 0) * v j * D i j =
            S * ∑ i : Fin n, v i * D i i₀ := by
          rw [Finset.sum_comm]
          have : ∀ j : Fin n, ∑ i : Fin n, (if i = i₀ then S else 0) * v j * D i j =
              S * (v j * D j i₀) := fun j ↦ by
            simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
              hsym i₀ j]
            ring
          simp_rw [this, ← Finset.mul_sum]
        have ht3 : ∑ i : Fin n, ∑ j : Fin n,
            (if i = i₀ then S else 0) * (if j = i₀ then S else 0) * D i j = 0 := by
          simp [hdiag i₀]
        rw [ht1, ht2, ht3]; ring
      have hlhs2 : ∑ i : Fin n, ∑ j : Fin n, v i * v j * ((D i i₀ + D j i₀ - D i j) / 2) =
          S * (∑ i, v i * D i i₀) - (1 / 2) * ∑ i, ∑ j, v i * v j * D i j := by
        have hsplit : ∀ i j : Fin n,
            v i * v j * ((D i i₀ + D j i₀ - D i j) / 2) =
            (1 / 2) * ((v i * D i i₀) * v j) + (1 / 2) * (v i * (v j * D j i₀)) -
            (1 / 2) * (v i * v j * D i j) := fun i j ↦ by ring
        simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
          ← Finset.sum_mul]
        dsimp only [S]
        ring
      rw [hlhs, hlhs2, hrhs]; ring
    rw [hquad]
    have hle := hcnd w hw_sum
    linarith
  obtain ⟨A, hA⟩ := Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mp hG_psd
  refine ⟨fun i ↦ WithLp.toLp 2 (fun k : Fin n ↦ A k i), fun i j ↦ ?_⟩
  have hG_entry : ∀ a b : Fin n, G a b = ∑ k : Fin n, A k a * A k b := fun a b ↦ by
    have := congrFun (congrFun hA a) b
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using this
  rw [EuclideanSpace.norm_sq_eq]
  simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  have hexp : ∑ k : Fin n, (A k i - A k j) ^ 2 =
      (∑ k, A k i * A k i) + (∑ k, A k j * A k j) - 2 * ∑ k, A k i * A k j := by
    have : ∀ k : Fin n, (A k i - A k j) ^ 2 = A k i * A k i + A k j * A k j - 2 * (A k i * A k j) :=
      fun k ↦ by ring
    simp_rw [this, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hexp, ← hG_entry i i, ← hG_entry j j, ← hG_entry i j]
  simp only [G, Matrix.of_apply, hdiag i, hdiag j]
  ring

/-- The Gaussian kernel `exp (-s * ‖ψ i - ψ j‖ ^ 2)` is positive semidefinite for `s ≥ 0`. -/
private lemma exp_neg_sq_norm_psd {n m : ℕ} (ψ : Fin n → EuclideanSpace ℝ (Fin m))
    {s : ℝ} (hs : 0 ≤ s) (v : Fin n → ℝ) :
    0 ≤ ∑ i : Fin n, ∑ j : Fin n, v i * v j * Real.exp (-s * ‖ψ i - ψ j‖ ^ 2) := by
  let w : Fin n → ℝ := fun i ↦ v i * Real.exp (-s * ‖ψ i‖ ^ 2)
  have hfactor : ∀ i j : Fin n,
      v i * v j * Real.exp (-s * ‖ψ i - ψ j‖ ^ 2) =
      w i * w j * Real.exp (2 * s * ∑ r : Fin m, ψ i r * ψ j r) := by
    intro i j
    have hnorm : ‖ψ i - ψ j‖ ^ 2 = ‖ψ i‖ ^ 2 + ‖ψ j‖ ^ 2 - 2 * ∑ r : Fin m, ψ i r * ψ j r := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      have : ∀ r : Fin m, (ψ i r - ψ j r) ^ 2 = ψ i r ^ 2 + ψ j r ^ 2 - 2 * (ψ i r * ψ j r) :=
        fun r ↦ by ring
      simp_rw [this, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hnorm]
    dsimp only [w]
    have hexp_eq : Real.exp (-s * (‖ψ i‖ ^ 2 + ‖ψ j‖ ^ 2 - 2 * ∑ r : Fin m, ψ i r * ψ j r)) =
        Real.exp (-s * ‖ψ i‖ ^ 2) * Real.exp (-s * ‖ψ j‖ ^ 2) *
          Real.exp (2 * s * ∑ r : Fin m, ψ i r * ψ j r) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1; ring
    rw [hexp_eq]; ring
  simp_rw [hfactor]
  have hhasSum : HasSum
      (fun k : ℕ ↦ ∑ i : Fin n, ∑ j : Fin n,
        w i * w j * ((2 * s * ∑ r : Fin m, ψ i r * ψ j r) ^ k / (k.factorial : ℝ)))
      (∑ i : Fin n, ∑ j : Fin n, w i * w j * Real.exp (2 * s * ∑ r : Fin m, ψ i r * ψ j r)) := by
    refine hasSum_sum fun i _ ↦ hasSum_sum fun j _ ↦ ?_
    have h1 := NormedSpace.expSeries_div_hasSum_exp (2 * s * ∑ r : Fin m, ψ i r * ψ j r)
    rw [← Real.exp_eq_exp_ℝ] at h1
    exact h1.mul_left (w i * w j)
  refine hhasSum.nonneg fun k ↦ ?_
  have hterm : ∑ i : Fin n, ∑ j : Fin n,
      w i * w j * ((2 * s * ∑ r : Fin m, ψ i r * ψ j r) ^ k / (k.factorial : ℝ)) =
      ((2 * s) ^ k / (k.factorial : ℝ)) *
        ∑ p : Fin k → Fin m, (∑ i : Fin n, w i * ∏ t : Fin k, ψ i (p t)) ^ 2 := by
    have hpull : ∀ i j : Fin n,
        w i * w j * ((2 * s * ∑ r : Fin m, ψ i r * ψ j r) ^ k / (k.factorial : ℝ)) =
        ((2 * s) ^ k / (k.factorial : ℝ)) *
          (w i * w j * (∑ r : Fin m, ψ i r * ψ j r) ^ k) := fun i j ↦ by
      rw [mul_pow]; ring
    simp_rw [hpull, ← Finset.mul_sum]
    congr 1
    have hexpand : ∀ i j : Fin n,
        w i * w j * (∑ r : Fin m, ψ i r * ψ j r) ^ k =
        ∑ p : Fin k → Fin m, (w i * ∏ t : Fin k, ψ i (p t)) * (w j * ∏ t : Fin k, ψ j (p t)) := by
      intro i j
      rw [Fintype.sum_pow, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.prod_mul_distrib]
      ring
    simp_rw [hexpand]
    calc ∑ i : Fin n, ∑ j : Fin n,
          ∑ p : Fin k → Fin m, (w i * ∏ t : Fin k, ψ i (p t)) * (w j * ∏ t : Fin k, ψ j (p t))
        = ∑ i : Fin n, ∑ p : Fin k → Fin m, ∑ j : Fin n,
            (w i * ∏ t : Fin k, ψ i (p t)) * (w j * ∏ t : Fin k, ψ j (p t)) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
      _ = ∑ p : Fin k → Fin m, ∑ i : Fin n, ∑ j : Fin n,
            (w i * ∏ t : Fin k, ψ i (p t)) * (w j * ∏ t : Fin k, ψ j (p t)) := Finset.sum_comm
      _ = ∑ p : Fin k → Fin m, (∑ i : Fin n, w i * ∏ t : Fin k, ψ i (p t)) ^ 2 := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
  rw [hterm]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun p _ ↦ sq_nonneg _)

/-- **Finite $\ell_p \hookrightarrow L_2^2$ snowflake embedding (`p ∈ [1, 2]`)**: any `n` points in
`LpSpace (ENNReal.ofReal p) d` admit a map `φ : Fin n → EuclideanSpace ℝ (Fin n)` with
`‖φ i - φ j‖ ^ 2 = dist (x i) (x j)` for all `i, j`. -/
theorem exists_euclidean_sq_dist_eq_lp_dist {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) {d n : ℕ}
    (x : Fin n → LpSpace (ENNReal.ofReal p) d) :
    ∃ φ : Fin n → EuclideanSpace ℝ (Fin n), ∀ i j : Fin n,
      ‖φ i - φ j‖ ^ 2 = dist (x i) (x j) := by
  have hp0 : 0 < p := by linarith
  have hfact : Fact (1 ≤ ENNReal.ofReal p) := ⟨by rwa [ENNReal.one_le_ofReal]⟩
  have htoReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp0.le
  -- Step 1: `D i j := (dist (x i) (x j)) ^ p` equals `∑ k, |x i k - x j k| ^ p` and is CND.
  let D : Fin n → Fin n → ℝ := fun i j ↦ (dist (x i) (x j)) ^ p
  have hD_eq : ∀ i j : Fin n, D i j = ∑ k : Fin d, |x i k - x j k| ^ p := by
    intro i j
    dsimp only [D]
    rw [dist_eq_norm, PiLp.norm_eq_sum (by rw [htoReal]; exact hp0), htoReal]
    have hsum_nn : 0 ≤ ∑ k : Fin d, ‖(x i - x j) k‖ ^ p :=
      Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (norm_nonneg _) p
    rw [← Real.rpow_mul hsum_nn, one_div_mul_cancel hp0.ne', Real.rpow_one]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [PiLp.sub_apply, Real.norm_eq_abs]
  have hD_cnd : ∀ c : Fin n → ℝ, ∑ i, c i = 0 → ∑ i, ∑ j, c i * c j * D i j ≤ 0 := by
    intro c hc
    have hcoord_cnd : ∀ k : Fin d, ∑ i, ∑ j, c i * c j * |x i k - x j k| ^ p ≤ 0 := by
      intro k
      rcases eq_or_lt_of_le hp2 with rfl | hp_lt2
      · have hsq : ∑ i, ∑ j, c i * c j * |x i k - x j k| ^ (2 : ℝ) =
            -2 * (∑ i, c i * x i k) ^ 2 := by
          have hexp : ∀ i j : Fin n,
              c i * c j * |x i k - x j k| ^ (2 : ℝ) =
              (c i * x i k ^ 2) * c j + c i * (c j * x j k ^ 2) -
              2 * ((c i * x i k) * (c j * x j k)) := fun i j ↦ by
            rw [Real.rpow_two, sq_abs]; ring
          simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
            ← Finset.sum_mul, hc, mul_zero, zero_mul]
          ring
        rw [hsq]
        nlinarith [sq_nonneg (∑ i, c i * x i k)]
      · obtain ⟨C, hC_pos, hC⟩ := cosine_rpow_integral hp0 hp_lt2
        suffices hmul : C * ∑ i, ∑ j, c i * c j * |x i k - x j k| ^ p ≤ 0 by
          exact nonpos_of_mul_nonpos_right hmul hC_pos
        have hrew : C * ∑ i, ∑ j, c i * c j * |x i k - x j k| ^ p =
            ∫ t in Ioi (0 : ℝ),
              ∑ i : Fin n, ∑ j : Fin n,
                c i * c j * ((1 - Real.cos (t * (x i k - x j k))) * t ^ (-1 - p)) := by
          rw [integral_finsetSum]
          · simp_rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [integral_finsetSum]
            · refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [integral_const_mul, (hC (x i k - x j k)).2]
              ring
            · intro j _
              exact (hC (x i k - x j k)).1.const_mul (c i * c j)
          · intro i _
            exact integrable_finsetSum _ fun j _ ↦ (hC (x i k - x j k)).1.const_mul (c i * c j)
        rw [hrew]
        refine setIntegral_nonpos measurableSet_Ioi fun t ht ↦ ?_
        have hpt : ∑ i : Fin n, ∑ j : Fin n,
            c i * c j * ((1 - Real.cos (t * (x i k - x j k))) * t ^ (-1 - p)) =
            t ^ (-1 - p) * (-(∑ i, c i * Real.cos (t * x i k)) ^ 2 -
              (∑ i, c i * Real.sin (t * x i k)) ^ 2) := by
          have hcos_sub : ∀ i j : Fin n,
              c i * c j * ((1 - Real.cos (t * (x i k - x j k))) * t ^ (-1 - p)) =
              t ^ (-1 - p) * (c i * c j -
                (c i * Real.cos (t * x i k)) * (c j * Real.cos (t * x j k)) -
                (c i * Real.sin (t * x i k)) * (c j * Real.sin (t * x j k))) := fun i j ↦ by
            have : t * (x i k - x j k) = t * x i k - t * x j k := by ring
            rw [this, Real.cos_sub]; ring
          simp_rw [hcos_sub, ← Finset.mul_sum]
          congr 1
          simp_rw [Finset.sum_sub_distrib]
          have h0 : ∑ i : Fin n, ∑ j : Fin n, c i * c j = 0 := by
            simp_rw [← Finset.mul_sum, hc, mul_zero, Finset.sum_const_zero]
          have h1 : ∑ i : Fin n, ∑ j : Fin n,
              (c i * Real.cos (t * x i k)) * (c j * Real.cos (t * x j k)) =
              (∑ i, c i * Real.cos (t * x i k)) ^ 2 := by
            rw [sq, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
          have h2 : ∑ i : Fin n, ∑ j : Fin n,
              (c i * Real.sin (t * x i k)) * (c j * Real.sin (t * x j k)) =
              (∑ i, c i * Real.sin (t * x i k)) ^ 2 := by
            rw [sq, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
          rw [h0, h1, h2]; ring
        rw [hpt]
        exact mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg (le_of_lt ht) _)
          (by nlinarith [sq_nonneg (∑ i, c i * Real.cos (t * x i k)),
            sq_nonneg (∑ i, c i * Real.sin (t * x i k))])
    have hsum_eq : ∑ i : Fin n, ∑ j : Fin n, c i * c j * D i j =
        ∑ k : Fin d, ∑ i : Fin n, ∑ j : Fin n, c i * c j * |x i k - x j k| ^ p := by
      simp_rw [hD_eq, Finset.mul_sum]
      calc ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin d, c i * c j * |x i k - x j k| ^ p
          = ∑ i : Fin n, ∑ k : Fin d, ∑ j : Fin n, c i * c j * |x i k - x j k| ^ p :=
            Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
        _ = ∑ k : Fin d, ∑ i : Fin n, ∑ j : Fin n, c i * c j * |x i k - x j k| ^ p :=
            Finset.sum_comm
    rw [hsum_eq]
    exact Finset.sum_nonpos fun k _ ↦ hcoord_cnd k
  -- Step 2: Realize `D i j = ‖ψ i - ψ j‖ ^ 2` via Schoenberg's Gram factorization.
  obtain ⟨ψ, hψ⟩ := exists_euclidean_of_cnd D
    (fun i j ↦ by simp only [D, dist_comm])
    (fun i ↦ by simp only [D, dist_self, Real.zero_rpow hp0.ne'])
    hD_cnd
  -- Step 3: If `p = 1`, `ψ` already satisfies `‖ψ i - ψ j‖ ^ 2 = dist (x i) (x j)`.
  rcases eq_or_lt_of_le hp1 with rfl | hp_gt1
  · refine ⟨ψ, fun i j ↦ ?_⟩
    simpa [D] using hψ i j
  -- Step 4: For `1 < p ≤ 2`, apply Laplace fractional-power integral with `α = 1 / p ∈ (0, 1)`.
  have hα0 : 0 < 1 / p := by positivity
  have hα1 : 1 / p < 1 := (div_lt_one hp0).mpr hp_gt1
  obtain ⟨C', hC'_pos, hC'⟩ := exp_rpow_integral hα0 hα1
  have hdist_eq : ∀ i j : Fin n, dist (x i) (x j) = (D i j) ^ (1 / p) := fun i j ↦ by
    dsimp only [D]
    rw [← Real.rpow_mul dist_nonneg, mul_one_div_cancel hp0.ne', Real.rpow_one]
  have hdist_cnd : ∀ c : Fin n → ℝ, ∑ i, c i = 0 →
      ∑ i, ∑ j, c i * c j * dist (x i) (x j) ≤ 0 := by
    intro c hc
    suffices hmul : C' * ∑ i, ∑ j, c i * c j * dist (x i) (x j) ≤ 0 by
      exact nonpos_of_mul_nonpos_right hmul hC'_pos
    have hD_nn : ∀ i j : Fin n, 0 ≤ D i j := fun i j ↦ Real.rpow_nonneg dist_nonneg p
    have hrew : C' * ∑ i, ∑ j, c i * c j * dist (x i) (x j) =
        ∫ s in Ioi (0 : ℝ),
          ∑ i : Fin n, ∑ j : Fin n,
            c i * c j * ((1 - Real.exp (-s * D i j)) * s ^ (-1 - 1 / p)) := by
      rw [integral_finsetSum]
      · simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [integral_finsetSum]
        · refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [integral_const_mul, (hC' (D i j) (hD_nn i j)).2, ← hdist_eq i j]
          ring
        · intro j _
          exact (hC' (D i j) (hD_nn i j)).1.const_mul (c i * c j)
      · intro i _
        exact integrable_finsetSum _ fun j _ ↦ (hC' (D i j) (hD_nn i j)).1.const_mul (c i * c j)
    rw [hrew]
    refine setIntegral_nonpos measurableSet_Ioi fun s hs ↦ ?_
    have hpt : ∑ i : Fin n, ∑ j : Fin n,
        c i * c j * ((1 - Real.exp (-s * D i j)) * s ^ (-1 - 1 / p)) =
        -(s ^ (-1 - 1 / p) * ∑ i : Fin n, ∑ j : Fin n,
          c i * c j * Real.exp (-s * ‖ψ i - ψ j‖ ^ 2)) := by
      have hexp : ∀ i j : Fin n,
          c i * c j * ((1 - Real.exp (-s * D i j)) * s ^ (-1 - 1 / p)) =
          s ^ (-1 - 1 / p) * (c i * c j - c i * c j * Real.exp (-s * ‖ψ i - ψ j‖ ^ 2)) := by
        intro i j; rw [hψ i j]; ring
      simp_rw [hexp, ← Finset.mul_sum, Finset.sum_sub_distrib]
      have h0 : ∑ i : Fin n, ∑ j : Fin n, c i * c j = 0 := by
        simp_rw [← Finset.mul_sum, hc, mul_zero, Finset.sum_const_zero]
      rw [h0, zero_sub, mul_neg]
    rw [hpt]
    exact neg_nonpos.mpr (mul_nonneg (Real.rpow_nonneg (le_of_lt hs) _)
      (exp_neg_sq_norm_psd ψ (le_of_lt hs) c))
  exact exists_euclidean_of_cnd (fun i j ↦ dist (x i) (x j))
    (fun i j ↦ dist_comm _ _) (fun i ↦ dist_self _) hdist_cnd

end Papers.arxiv_1907_06857
