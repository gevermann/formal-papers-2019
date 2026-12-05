module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dennis Wei, Karthikeyan Natesan Ramamurthy,
   Flavio du Pin Calmon, "Optimized Score Transformation for Consistent Fair Classification",
   Journal of Machine Learning Research 22 (2021) 1-78 / arXiv:1906.00066 (v3),
   https://arxiv.org/abs/1906.00066. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1906_00066.DualBounds
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.ProductMeasure

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Moments.Variance
import Mathlib.Topology.Metrizable.Basic

/-!
# Compact Uniform Law of Large Numbers and Convergence-in-Measure Helpers

This module provides convergence-in-measure algebra, unit-interval clamping, bounded sample
expectation bounds, kernel measurability, and a generic compact-parameter uniform law of large
numbers via $\varepsilon$-nets and Chebyshev's inequality on the product probability space
`P_r.prod (Measure.infinitePi fun _ ↦ P)`. Modeling the base-score estimator `rHat` over an
auxiliary probability space `(Ω_r, P_r)` independent of the ADMM sample `ℕ → Ω` represents a
pre-trained or sample-split base classifier (`20-1143.tex:346`).

## Main declarations

- `Papers.arxiv_1906_00066.clamp01`, `Papers.arxiv_1906_00066.continuous_clamp01`,
  `Papers.arxiv_1906_00066.clamp01_mem_Icc`, `Papers.arxiv_1906_00066.clamp01_eq_self`:
  unit-interval clamping on $[0, 1]$.
- `Papers.arxiv_1906_00066.tendstoInMeasure_zero_of_nonneg_le`,
  `Papers.arxiv_1906_00066.tendstoInMeasure_zero_const_mul`,
  `Papers.arxiv_1906_00066.tendstoInMeasure_zero_add`,
  `Papers.arxiv_1906_00066.tendstoInMeasure_zero_sum_abs_sub`,
  `Papers.arxiv_1906_00066.tendstoInMeasure_zero_fst`: convergence-in-measure closure rules.
- `Papers.arxiv_1906_00066.abs_empiricalExpectation_sub_integral_le_two_mul`,
  `Papers.arxiv_1906_00066.measurable_kernel_comp`,
  `Papers.arxiv_1906_00066.compact_grid_ulln_tendstoInMeasure`: generic compact-ball ULLN on
  `P_r.prod (Measure.infinitePi fun _ ↦ P)`.

## Source correspondence

Supports the asymptotic uniform law of large numbers (`20-1143.tex` Section 5.2 Lemma 10
`lem:dualConsistency1` and Appendix). (See `FiniteSampleDual.lean` for finite-sample Rademacher
bounds.)

## Formalization notes

Models `rHat` on an independent auxiliary space `(Ω_r, P_r)` (`20-1143.tex:571`); see
`README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_1906_00066

open Filter MeasureTheory Real Set
open scoped Topology ENNReal ProbabilityTheory

section MeasureHelpers

/-- Clamping a real scalar onto $[0, 1]$. -/
def clamp01 (r : ℝ) : ℝ :=
  max 0 (min 1 r)

/-- Continuity of `clamp01`. -/
lemma continuous_clamp01 : Continuous clamp01 :=
  continuous_const.max (continuous_const.min continuous_id)

/-- Range of `clamp01` is contained in $[0, 1]$. -/
lemma clamp01_mem_Icc (r : ℝ) : clamp01 r ∈ Icc 0 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- `clamp01` acts as the identity on $[0, 1]$. -/
lemma clamp01_eq_self {r : ℝ} (hr : r ∈ Icc 0 1) : clamp01 r = r := by
  rw [clamp01, min_eq_right hr.2, max_eq_right hr.1]

/-- Squeeze lemma for convergence in measure to `0` from `0 ≤ f ≤ g`. -/
lemma tendstoInMeasure_zero_of_nonneg_le {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {f g : ℕ → α → ℝ} (hf : ∀ n x, 0 ≤ f n x) (hle : ∀ n x, f n x ≤ g n x)
    (hg : TendstoInMeasure μ g atTop (fun _ ↦ 0)) :
    TendstoInMeasure μ f atTop (fun _ ↦ 0) := by
  rw [tendstoInMeasure_iff_norm] at hg ⊢
  intro η hη
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hg η hη)
    (fun _ ↦ zero_le) fun n ↦ measure_mono fun x hx ↦ ?_
  simp only [Set.mem_ofPred_eq, sub_zero, Real.norm_eq_abs] at hx ⊢
  rw [abs_of_nonneg (hf n x)] at hx
  exact (hx.trans (hle n x)).trans (le_abs_self _)

/-- Scalar multiplication preserves convergence in measure to `0`. -/
lemma tendstoInMeasure_zero_const_mul {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {C : ℝ} (hC : 0 ≤ C) {f : ℕ → α → ℝ}
    (hf : TendstoInMeasure μ f atTop (fun _ ↦ 0)) :
    TendstoInMeasure μ (fun n x ↦ C * f n x) atTop (fun _ ↦ 0) := by
  rw [tendstoInMeasure_iff_norm] at hf ⊢
  intro η hη
  rcases eq_or_lt_of_le hC with rfl | hC_pos
  · simp [hη.not_ge]
  · have heq : (fun n ↦ μ {x | η ≤ ‖C * f n x - 0‖}) =
        fun n ↦ μ {x | η / C ≤ ‖f n x - 0‖} := by
      ext1 n
      congr 1
      ext x
      simp only [Set.mem_ofPred_eq, sub_zero, Real.norm_eq_abs, abs_mul, abs_of_pos hC_pos,
        div_le_iff₀' hC_pos]
    rw [heq]
    exact hf (η / C) (div_pos hη hC_pos)

/-- Addition preserves convergence in measure to `0`. -/
lemma tendstoInMeasure_zero_add {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {f g : ℕ → α → ℝ}
    (hf : TendstoInMeasure μ f atTop (fun _ ↦ 0))
    (hg : TendstoInMeasure μ g atTop (fun _ ↦ 0)) :
    TendstoInMeasure μ (fun n x ↦ f n x + g n x) atTop (fun _ ↦ 0) := by
  rw [tendstoInMeasure_iff_norm] at hf hg ⊢
  intro η hη
  have hsum : Tendsto (fun n ↦ μ {x | η / 2 ≤ ‖f n x - 0‖} + μ {x | η / 2 ≤ ‖g n x - 0‖})
      atTop (𝓝 (0 + 0)) := (hf (η / 2) (half_pos hη)).add (hg (η / 2) (half_pos hη))
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ ↦ zero_le)
    fun n ↦ ?_
  have hsub : {x | η ≤ ‖f n x + g n x - 0‖} ⊆
      {x | η / 2 ≤ ‖f n x - 0‖} ∪ {x | η / 2 ≤ ‖g n x - 0‖} := by
    intro x hx
    simp only [mem_union, Set.mem_ofPred_eq, sub_zero, Real.norm_eq_abs] at hx ⊢
    by_contra! hboth
    linarith [abs_add_le (f n x) (g n x), hboth.1, hboth.2]
  exact (measure_mono hsub).trans (measure_union_le _ _)

/-- Finite $\ell_1$ sum of convergence-in-measure differences converges in measure to `0`. -/
lemma tendstoInMeasure_zero_sum_abs_sub {α κ : Type*} [MeasurableSpace α] [Fintype κ]
    (μ : Measure α) (f : κ → ℕ → α → ℝ) (g : κ → ℝ)
    (hf : ∀ k : κ, TendstoInMeasure μ (f k) atTop (fun _ ↦ g k)) :
    TendstoInMeasure μ (fun n x ↦ ∑ k : κ, |f k n x - g k|) atTop (fun _ ↦ 0) := by
  classical
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · rw [tendstoInMeasure_iff_norm]
    intro η hη
    simp [hη.not_ge]
  · rw [tendstoInMeasure_iff_norm]
    intro η hη
    have hcard_pos : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr Fintype.card_pos
    have hlim : Tendsto (fun n ↦ ∑ k : κ, μ {x | η / Fintype.card κ ≤ ‖f k n x - g k‖})
        atTop (𝓝 (∑ _k : κ, (0 : ℝ≥0∞))) :=
      tendsto_finsetSum Finset.univ fun k _ ↦
        (tendstoInMeasure_iff_norm.mp (hf k)) (η / Fintype.card κ) (div_pos hη hcard_pos)
    rw [Finset.sum_const_zero] at hlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ zero_le)
      fun n ↦ ?_
    have hsub : {x | η ≤ ‖(∑ k : κ, |f k n x - g k|) - 0‖} ⊆
        ⋃ k : κ, {x | η / Fintype.card κ ≤ ‖f k n x - g k‖} := by
      intro x hx
      simp only [mem_iUnion, Set.mem_ofPred_eq, sub_zero, Real.norm_eq_abs] at hx ⊢
      rw [abs_of_nonneg (Finset.sum_nonneg fun k _ ↦ abs_nonneg _)] at hx
      by_contra! hall
      have hsum_lt : ∑ k : κ, |f k n x - g k| < ∑ _k : κ, η / Fintype.card κ :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun k _ ↦ hall k
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_div_cancel₀ _ hcard_pos.ne'] at hsum_lt
      linarith
    exact (measure_mono hsub).trans ((measure_iUnion_le _).trans_eq (tsum_fintype _))

/-- Pulling convergence in measure to `0` back along the first coordinate of a product with a
probability measure. -/
lemma tendstoInMeasure_zero_fst {Ω_r Ω' : Type*} [MeasurableSpace Ω_r]
    [MeasurableSpace Ω'] (P_r : Measure Ω_r) (ν : Measure Ω') [IsProbabilityMeasure ν]
    {f : ℕ → Ω_r → ℝ} (hf : TendstoInMeasure P_r f atTop (fun _ ↦ 0)) :
    TendstoInMeasure (P_r.prod ν) (fun n p ↦ f n p.1) atTop (fun _ ↦ 0) := by
  rw [tendstoInMeasure_iff_norm] at hf ⊢
  intro η hη
  have heq : (fun n ↦ (P_r.prod ν) {p : Ω_r × Ω' | η ≤ ‖f n p.1 - 0‖}) =
      fun n ↦ P_r {ω_r | η ≤ ‖f n ω_r - 0‖} := by
    ext1 n
    have hset : {p : Ω_r × Ω' | η ≤ ‖f n p.1 - 0‖} =
        {ω_r : Ω_r | η ≤ ‖f n ω_r - 0‖} ×ˢ Set.univ := by
      ext p; simp
    rw [hset, Measure.prod_prod, measure_univ, mul_one]
  rw [heq]
  exact hf η hη

/-- Uniform `2 * B` bound on the difference between empirical and population expectations for any
measurable `f` bounded pointwise by `B ≥ 0`. -/
lemma abs_empiricalExpectation_sub_integral_le_two_mul
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {f : Ω → ℝ} (hm : Measurable f) {B : ℝ} (hB_nn : 0 ≤ B) (hB : ∀ ω, |f ω| ≤ B)
    (n : ℕ) (sample : ℕ → Ω) :
    |ProbabilityTheory.empiricalExpectation (fun i : Fin n ↦ sample i) f -
        ∫ ω, f ω ∂P| ≤ 2 * B := by
  have hemp : |ProbabilityTheory.empiricalExpectation (fun i : Fin n ↦ sample i) f| ≤ B := by
    rw [ProbabilityTheory.empiricalExpectation_def]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [hB_nn]
    · rw [Fintype.card_fin, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
      have hsum : ∑ i : Fin n, |f (sample i)| ≤ (n : ℝ) * B := by
        calc ∑ i : Fin n, |f (sample i)|
            ≤ ∑ _i : Fin n, B := Finset.sum_le_sum fun i _ ↦ hB (sample i)
          _ = (n : ℝ) * B := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      calc (n : ℝ)⁻¹ * |∑ i : Fin n, f (sample i)|
          ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, |f (sample i)| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
        _ ≤ (n : ℝ)⁻¹ * ((n : ℝ) * B) := mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = B := by field_simp [hn_pos.ne']
  have hexp : |∫ ω, f ω ∂P| ≤ B := by
    have hint : Integrable f P :=
      Integrable.of_bound hm.aestronglyMeasurable B
        (ae_of_all P fun ω ↦ by rw [Real.norm_eq_abs]; exact hB ω)
    calc |∫ ω, f ω ∂P| ≤ ∫ ω, |f ω| ∂P := abs_integral_le_integral_abs
      _ ≤ ∫ _ω : Ω, B ∂P := integral_mono hint.abs (integrable_const B) hB
      _ = B := by simp
  exact (abs_sub _ _).trans ((add_le_add hemp hexp).trans_eq (by ring))

end MeasureHelpers

section GenericCompactULLN

/-- Joint product measurability of a clamped kernel `φ_r (A ω) (clamp01 (rHat ω_r (X ω)))` on
`Ω_r × Ω` when `φ_r a` is continuous on `[0, 1]`. -/
lemma measurable_kernel_comp {𝒜 Ω Ω_r 𝒳 : Type*} [Finite 𝒜]
    [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜] [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [MeasurableSpace Ω_r] (φ_r : 𝒜 → ℝ → ℝ) (hcont : ∀ a, ContinuousOn (φ_r a) (Icc 0 1))
    {X : Ω → 𝒳} (hX : Measurable X) {A : Ω → 𝒜} (hA : Measurable A)
    {rHat : Ω_r → 𝒳 → ℝ} (hrHat_meas : Measurable (Function.uncurry rHat)) :
    Measurable (fun p : Ω_r × Ω ↦ φ_r (A p.2) (clamp01 (rHat p.1 (X p.2)))) := by
  classical
  let _ := Fintype.ofFinite 𝒜
  have hrewrite : (fun p : Ω_r × Ω ↦ φ_r (A p.2) (clamp01 (rHat p.1 (X p.2)))) =
      fun p : Ω_r × Ω ↦ ∑ a : 𝒜,
        (if A p.2 = a then (1 : ℝ) else 0) * φ_r a (clamp01 (rHat p.1 (X p.2))) := by
    ext ⟨ω_r, ω⟩
    simp
  rw [hrewrite]
  refine Finset.measurable_sum Finset.univ fun a _ ↦ Measurable.mul ?_ ?_
  · exact Measurable.ite ((hA.comp measurable_snd) (measurableSet_singleton a))
      measurable_const measurable_const
  · have hcont_clamp : Continuous (fun r : ℝ ↦ φ_r a (clamp01 r)) :=
      (hcont a).comp_continuous continuous_clamp01 clamp01_mem_Icc
    exact hcont_clamp.measurable.comp
      (hrHat_meas.comp (measurable_fst.prodMk (hX.comp measurable_snd)))

/-- Generic compact-parameter uniform law of large numbers in measure over `K ⊆ Θ` on
`P_r.prod (Measure.infinitePi fun _ ↦ P)` for uniformly bounded, Lipschitz kernels `φ`, where
`rHat n : Ω_r → 𝒳 → ℝ` is defined on an auxiliary space `(Ω_r, P_r)` independent of the ADMM
sample `ℕ → Ω` (modeling a pre-trained or sample-split base score estimator). -/
lemma compact_grid_ulln_tendstoInMeasure
    {Θ 𝒜 Ω Ω_r 𝒳 : Type*} [MetricSpace Θ] [Finite 𝒜]
    [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜] [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [MeasurableSpace Ω_r] {K : Set Θ} (hK : IsCompact K) (φ : Θ → 𝒜 → ℝ → ℝ)
    {B L : ℝ} (hB_nn : 0 ≤ B) (hB : ∀ θ ∈ K, ∀ a, ∀ r ∈ Icc 0 1, |φ θ a r| ≤ B)
    (hL_nn : 0 ≤ L)
    (hLip : ∀ θ₁ ∈ K, ∀ θ₂ ∈ K, ∀ a, ∀ r ∈ Icc 0 1, |φ θ₁ a r - φ θ₂ a r| ≤ L * dist θ₁ θ₂)
    (hcont_r : ∀ θ ∈ K, ∀ a, ContinuousOn (φ θ a) (Icc 0 1))
    (P : Measure Ω) [IsProbabilityMeasure P] (P_r : Measure Ω_r) [IsProbabilityMeasure P_r]
    {X : Ω → 𝒳} (hX : Measurable X) {A : Ω → 𝒜} (hA : Measurable A)
    {rHat : ℕ → Ω_r → 𝒳 → ℝ} (hrHat_meas : ∀ n, Measurable (Function.uncurry (rHat n)))
    (hrHat_mem : ∀ n ω_r x, rHat n ω_r x ∈ Icc 0 1) :
    TendstoInMeasure (P_r.prod (Measure.infinitePi fun _ : ℕ ↦ P))
      (fun n p ↦ sSup ((fun θ ↦
        |ProbabilityTheory.empiricalExpectation (fun i : Fin n ↦ p.2 i)
            (fun ω' ↦ φ θ (A ω') (rHat n p.1 (X ω'))) -
          ∫ ω', φ θ (A ω') (rHat n p.1 (X ω')) ∂P|) '' K))
      atTop (fun _ ↦ 0) := by
  let ν : Measure (ℕ → Ω) := Measure.infinitePi fun _ : ℕ ↦ P
  rcases K.eq_empty_or_nonempty with rfl | hK_ne
  · rw [tendstoInMeasure_iff_norm]
    intro η hη
    simp [hη.not_ge]
  obtain ⟨D, hDK, hD_count, hK_cl⟩ := hK.exists_countable_dense_subset
  have hD_ne : D.Nonempty := by
    obtain ⟨θ₀, hθ₀⟩ := hK_ne
    have hcl := hK_cl hθ₀
    rw [Metric.mem_closure_iff] at hcl
    obtain ⟨d, hd, _⟩ := hcl 1 one_pos
    exact ⟨d, hd⟩
  have : Countable D := hD_count.to_subtype
  have : Nonempty D := hD_ne.to_subtype
  let φc : Θ → 𝒜 → ℝ → ℝ := fun θ a r ↦ φ θ a (clamp01 r)
  have hφc_eq : ∀ n (ω_r : Ω_r) θ (ω' : Ω),
      φ θ (A ω') (rHat n ω_r (X ω')) = φc θ (A ω') (rHat n ω_r (X ω')) :=
    fun n ω_r θ ω' ↦ by dsimp [φc]; rw [clamp01_eq_self (hrHat_mem n ω_r (X ω'))]
  let Δ : ℕ → Ω_r × (ℕ → Ω) → Θ → ℝ := fun n p θ ↦
    |ProbabilityTheory.empiricalExpectation (fun i : Fin n ↦ p.2 i)
        (fun ω' ↦ φc θ (A ω') (rHat n p.1 (X ω'))) -
      ∫ ω', φc θ (A ω') (rHat n p.1 (X ω')) ∂P|
  have hΔ_bdd : ∀ n p, ∀ θ ∈ K, Δ n p θ ≤ 2 * B := fun n p θ hθ ↦ by
    have hm_ω : Measurable (fun ω' : Ω ↦ φc θ (A ω') (rHat n p.1 (X ω'))) :=
      (measurable_kernel_comp (φ θ) (hcont_r θ hθ) hX hA (hrHat_meas n)).comp
        (measurable_const.prodMk measurable_id)
    exact abs_empiricalExpectation_sub_integral_le_two_mul P hm_ω hB_nn
      (fun ω' ↦ hB θ hθ (A ω') _ (clamp01_mem_Icc _)) n p.2
  have hΔ_lip : ∀ n p, ∀ θ₁ ∈ K, ∀ θ₂ ∈ K, |Δ n p θ₁ - Δ n p θ₂| ≤ 2 * L * dist θ₁ θ₂ := by
    intro n p θ₁ hθ₁ θ₂ hθ₂
    have hemp_diff : |ProbabilityTheory.empiricalExpectation (fun i : Fin n ↦ p.2 i)
          (fun ω' ↦ φc θ₁ (A ω') (rHat n p.1 (X ω'))) -
        ProbabilityTheory.empiricalExpectation (fun i : Fin n ↦ p.2 i)
          (fun ω' ↦ φc θ₂ (A ω') (rHat n p.1 (X ω')))| ≤ L * dist θ₁ θ₂ := by
      simp_rw [ProbabilityTheory.empiricalExpectation_def]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [mul_nonneg hL_nn dist_nonneg]
      · rw [Fintype.card_fin, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
          abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
        have hsum_le : ∑ i : Fin n, |φc θ₁ (A (p.2 i)) (rHat n p.1 (X (p.2 i))) -
            φc θ₂ (A (p.2 i)) (rHat n p.1 (X (p.2 i)))| ≤ (n : ℝ) * (L * dist θ₁ θ₂) := by
          calc ∑ i : Fin n, |φc θ₁ (A (p.2 i)) (rHat n p.1 (X (p.2 i))) -
                φc θ₂ (A (p.2 i)) (rHat n p.1 (X (p.2 i)))|
              ≤ ∑ _i : Fin n, (L * dist θ₁ θ₂) := Finset.sum_le_sum fun i _ ↦
                hLip θ₁ hθ₁ θ₂ hθ₂ (A (p.2 i)) _ (clamp01_mem_Icc _)
            _ = (n : ℝ) * (L * dist θ₁ θ₂) := by
                rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
        calc (n : ℝ)⁻¹ * |∑ i : Fin n, (φc θ₁ (A (p.2 i)) (rHat n p.1 (X (p.2 i))) -
              φc θ₂ (A (p.2 i)) (rHat n p.1 (X (p.2 i))))|
            ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, |φc θ₁ (A (p.2 i)) (rHat n p.1 (X (p.2 i))) -
                φc θ₂ (A (p.2 i)) (rHat n p.1 (X (p.2 i)))| :=
              mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
          _ ≤ (n : ℝ)⁻¹ * ((n : ℝ) * (L * dist θ₁ θ₂)) :=
              mul_le_mul_of_nonneg_left hsum_le (by positivity)
          _ = L * dist θ₁ θ₂ := by field_simp [hn_pos.ne']
    have hexp_diff : |∫ ω', φc θ₁ (A ω') (rHat n p.1 (X ω')) ∂P -
        ∫ ω', φc θ₂ (A ω') (rHat n p.1 (X ω')) ∂P| ≤ L * dist θ₁ θ₂ := by
      have hm1 : Measurable (fun ω' : Ω ↦ φc θ₁ (A ω') (rHat n p.1 (X ω'))) :=
        (measurable_kernel_comp (φ θ₁) (hcont_r θ₁ hθ₁) hX hA (hrHat_meas n)).comp
          (measurable_const.prodMk measurable_id)
      have hm2 : Measurable (fun ω' : Ω ↦ φc θ₂ (A ω') (rHat n p.1 (X ω'))) :=
        (measurable_kernel_comp (φ θ₂) (hcont_r θ₂ hθ₂) hX hA (hrHat_meas n)).comp
          (measurable_const.prodMk measurable_id)
      have hint1 : Integrable (fun ω' : Ω ↦ φc θ₁ (A ω') (rHat n p.1 (X ω'))) P :=
        Integrable.of_bound hm1.aestronglyMeasurable B (ae_of_all P fun ω' ↦ by
          rw [Real.norm_eq_abs]; exact hB θ₁ hθ₁ (A ω') _ (clamp01_mem_Icc _))
      have hint2 : Integrable (fun ω' : Ω ↦ φc θ₂ (A ω') (rHat n p.1 (X ω'))) P :=
        Integrable.of_bound hm2.aestronglyMeasurable B (ae_of_all P fun ω' ↦ by
          rw [Real.norm_eq_abs]; exact hB θ₂ hθ₂ (A ω') _ (clamp01_mem_Icc _))
      rw [← integral_sub hint1 hint2]
      calc |∫ ω', (φc θ₁ (A ω') (rHat n p.1 (X ω')) -
              φc θ₂ (A ω') (rHat n p.1 (X ω'))) ∂P|
          ≤ ∫ ω', |φc θ₁ (A ω') (rHat n p.1 (X ω')) -
              φc θ₂ (A ω') (rHat n p.1 (X ω'))| ∂P := abs_integral_le_integral_abs
        _ ≤ ∫ _ω' : Ω, (L * dist θ₁ θ₂) ∂P :=
            integral_mono (hint1.sub hint2).abs (integrable_const _) fun ω' ↦
              hLip θ₁ hθ₁ θ₂ hθ₂ (A ω') _ (clamp01_mem_Icc _)
        _ = L * dist θ₁ θ₂ := by simp
    calc |Δ n p θ₁ - Δ n p θ₂|
        ≤ |(ProbabilityTheory.empiricalExpectation (fun i : Fin n ↦ p.2 i)
              (fun ω' ↦ φc θ₁ (A ω') (rHat n p.1 (X ω'))) -
            ∫ ω', φc θ₁ (A ω') (rHat n p.1 (X ω')) ∂P) -
            (ProbabilityTheory.empiricalExpectation (fun i : Fin n ↦ p.2 i)
              (fun ω' ↦ φc θ₂ (A ω') (rHat n p.1 (X ω'))) -
            ∫ ω', φc θ₂ (A ω') (rHat n p.1 (X ω')) ∂P)| := abs_abs_sub_abs_le _ _
      _ = |(ProbabilityTheory.empiricalExpectation (fun i : Fin n ↦ p.2 i)
              (fun ω' ↦ φc θ₁ (A ω') (rHat n p.1 (X ω'))) -
            ProbabilityTheory.empiricalExpectation (fun i : Fin n ↦ p.2 i)
              (fun ω' ↦ φc θ₂ (A ω') (rHat n p.1 (X ω')))) -
            (∫ ω', φc θ₁ (A ω') (rHat n p.1 (X ω')) ∂P -
              ∫ ω', φc θ₂ (A ω') (rHat n p.1 (X ω')) ∂P)| := by ring_nf
      _ ≤ |ProbabilityTheory.empiricalExpectation (fun i : Fin n ↦ p.2 i)
              (fun ω' ↦ φc θ₁ (A ω') (rHat n p.1 (X ω'))) -
            ProbabilityTheory.empiricalExpectation (fun i : Fin n ↦ p.2 i)
              (fun ω' ↦ φc θ₂ (A ω') (rHat n p.1 (X ω')))| +
            |∫ ω', φc θ₁ (A ω') (rHat n p.1 (X ω')) ∂P -
              ∫ ω', φc θ₂ (A ω') (rHat n p.1 (X ω')) ∂P| := abs_sub _ _
      _ ≤ L * dist θ₁ θ₂ + L * dist θ₁ θ₂ := add_le_add hemp_diff hexp_diff
      _ = 2 * L * dist θ₁ θ₂ := by ring
  have hΔ_meas : ∀ n, ∀ θ ∈ K, Measurable (fun p : Ω_r × (ℕ → Ω) ↦ Δ n p θ) := by
    intro n θ hθ
    have hm_prod : Measurable (fun q : Ω_r × Ω ↦ φc θ (A q.2) (rHat n q.1 (X q.2))) :=
      measurable_kernel_comp (φ θ) (hcont_r θ hθ) hX hA (hrHat_meas n)
    have hm_emp : Measurable (fun p : Ω_r × (ℕ → Ω) ↦
        ProbabilityTheory.empiricalExpectation (fun i : Fin n ↦ p.2 i)
          (fun ω' ↦ φc θ (A ω') (rHat n p.1 (X ω')))) := by
      simp_rw [ProbabilityTheory.empiricalExpectation_def]
      refine measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦ ?_)
      exact hm_prod.comp (measurable_fst.prodMk ((measurable_pi_apply (i : ℕ)).comp measurable_snd))
    have hm_exp : Measurable (fun p : Ω_r × (ℕ → Ω) ↦
        ∫ ω', φc θ (A ω') (rHat n p.1 (X ω')) ∂P) := by
      have hsm_int : StronglyMeasurable
          (fun ω_r : Ω_r ↦ ∫ ω', φc θ (A ω') (rHat n ω_r (X ω')) ∂P) :=
        (stronglyMeasurable_iff_measurable.mpr hm_prod).integral_prod_right
      exact hsm_int.measurable.comp measurable_fst
    exact continuous_abs.measurable.comp (hm_emp.sub hm_exp)
  have hsSup_eq_iSup : ∀ n p,
      sSup ((fun θ ↦ |ProbabilityTheory.empiricalExpectation (fun i : Fin n ↦ p.2 i)
          (fun ω' ↦ φ θ (A ω') (rHat n p.1 (X ω'))) -
        ∫ ω', φ θ (A ω') (rHat n p.1 (X ω')) ∂P|) '' K) =
      ⨆ d : D, Δ n p d.1 := by
    intro n p
    have hΔ_eq : ∀ θ, |ProbabilityTheory.empiricalExpectation (fun i : Fin n ↦ p.2 i)
          (fun ω' ↦ φ θ (A ω') (rHat n p.1 (X ω'))) -
        ∫ ω', φ θ (A ω') (rHat n p.1 (X ω')) ∂P| = Δ n p θ := by
      intro θ
      dsimp [Δ]
      simp_rw [hφc_eq n p.1 θ]
    simp_rw [hΔ_eq]
    have hbdd_D : BddAbove (Set.range fun d : D ↦ Δ n p d.1) :=
      ⟨2 * B, by rintro _ ⟨d, rfl⟩; exact hΔ_bdd n p d.1 (hDK d.2)⟩
    have hbdd_K : BddAbove (Δ n p '' K) :=
      ⟨2 * B, by rintro _ ⟨θ, hθ, rfl⟩; exact hΔ_bdd n p θ hθ⟩
    refine le_antisymm ?_ ?_
    · refine csSup_le (hK_ne.image (Δ n p)) ?_
      rintro _ ⟨θ, hθ, rfl⟩
      refine le_of_forall_pos_lt_add fun τ hτ ↦ ?_
      have hcl := Metric.mem_closure_iff.mp (hK_cl hθ) (τ / (2 * L + 1))
        (div_pos hτ (by positivity))
      obtain ⟨d, hd, hdist⟩ := hcl
      have hd_le : Δ n p d ≤ ⨆ d' : D, Δ n p d'.1 := le_ciSup hbdd_D ⟨d, hd⟩
      have hdiff_le : Δ n p θ - Δ n p d ≤ 2 * L * dist θ d :=
        (le_abs_self _).trans (hΔ_lip n p θ hθ d (hDK hd) |>.trans_eq (by ring))
      have hmul_lt : 2 * L * dist θ d < τ := by
        have h1 : 2 * L * dist θ d ≤ 2 * L * (τ / (2 * L + 1)) :=
          mul_le_mul_of_nonneg_left hdist.le (by positivity)
        have h2 : 2 * L * (τ / (2 * L + 1)) < τ := by
          rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
          nlinarith
        exact h1.trans_lt h2
      linarith
    · refine ciSup_le fun d ↦ le_csSup hbdd_K ⟨d.1, hDK d.2, rfl⟩
  rw [tendstoInMeasure_iff_norm]
  intro η hη
  let r0 : ℝ := η / (8 * L + 1)
  have hr0_pos : 0 < r0 := div_pos hη (by positivity)
  obtain ⟨G, hG_cover⟩ := hK.elim_finite_subcover (fun x : K ↦ Metric.ball x.1 r0)
    (fun _ ↦ Metric.isOpen_ball) fun θ hθ ↦
      Set.mem_iUnion.mpr ⟨⟨θ, hθ⟩, Metric.mem_ball_self hr0_pos⟩
  have hS_meas : ∀ n, Measurable (fun p : Ω_r × (ℕ → Ω) ↦ ⨆ d : D, Δ n p d.1) :=
    fun n ↦ Measurable.iSup fun d ↦ hΔ_meas n d.1 (hDK d.2)
  have hmain_le : ∀ n, 1 ≤ n →
      (P_r.prod ν) {p : Ω_r × (ℕ → Ω) | η ≤ ‖(⨆ d : D, Δ n p d.1) - 0‖} ≤
        (G.card : ℝ≥0∞) * ENNReal.ofReal (B ^ 2 / ((n : ℝ) * (η / 2) ^ 2)) := by
    intro n hn
    have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
    have hset_meas : MeasurableSet {p : Ω_r × (ℕ → Ω) | η ≤ ‖(⨆ d : D, Δ n p d.1) - 0‖} :=
      measurableSet_le measurable_const ((hS_meas n).sub measurable_const).norm
    rw [Measure.prod_apply hset_meas]
    have hslice : ∀ ω_r : Ω_r,
        ν (Prod.mk ω_r ⁻¹' {p : Ω_r × (ℕ → Ω) | η ≤ ‖(⨆ d : D, Δ n p d.1) - 0‖}) ≤
          (G.card : ℝ≥0∞) * ENNReal.ofReal (B ^ 2 / ((n : ℝ) * (η / 2) ^ 2)) := by
      intro ω_r
      have hsub_union :
          (Prod.mk ω_r ⁻¹' {p : Ω_r × (ℕ → Ω) | η ≤ ‖(⨆ d : D, Δ n p d.1) - 0‖}) ⊆
            ⋃ g ∈ G, {ω : ℕ → Ω | η / 2 ≤ Δ n (ω_r, ω) g.1} := by
        intro ω hω
        simp only [mem_preimage, Set.mem_ofPred_eq, sub_zero, Real.norm_eq_abs] at hω
        have hsup_nonneg : 0 ≤ ⨆ d : D, Δ n (ω_r, ω) d.1 :=
          le_ciSup_of_le ⟨2 * B, by rintro _ ⟨d, rfl⟩; exact hΔ_bdd n (ω_r, ω) d.1 (hDK d.2)⟩
            (Classical.arbitrary D) (abs_nonneg _)
        rw [abs_of_nonneg hsup_nonneg] at hω
        have hex_d : ∃ d : D, η * (3 / 4) < Δ n (ω_r, ω) d.1 := by
          by_contra! hall
          have hci : (⨆ d : D, Δ n (ω_r, ω) d.1) ≤ η * (3 / 4) := ciSup_le hall
          linarith
        obtain ⟨d, hd⟩ := hex_d
        have hd_cov := hG_cover (hDK d.2)
        simp only [mem_iUnion, exists_prop, Metric.mem_ball] at hd_cov
        obtain ⟨g, hgG, hdist_dg⟩ := hd_cov
        have hstep := hΔ_lip n (ω_r, ω) d.1 (hDK d.2) g.1 g.2
        have hdg_lt : 2 * L * dist d.1 g.1 < η / 4 := by
          have h1 : 2 * L * dist d.1 g.1 ≤ 2 * L * r0 :=
            mul_le_mul_of_nonneg_left hdist_dg.le (by positivity)
          have h2 : 2 * L * r0 < η / 4 := by
            dsimp [r0]
            rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by positivity)]
            nlinarith
          exact h1.trans_lt h2
        have hΔ_ge : η / 2 ≤ Δ n (ω_r, ω) g.1 := by
          have := (le_abs_self _).trans hstep
          linarith
        exact Set.mem_iUnion₂.mpr ⟨g, hgG, hΔ_ge⟩
      have hcoord_meas : ∀ i : Fin n, Measurable (fun ω : ℕ → Ω ↦ ω (i : ℕ)) :=
        fun i ↦ measurable_pi_apply (i : ℕ)
      have hcoord_map : ∀ i : Fin n, ν.map (fun ω : ℕ → Ω ↦ ω (i : ℕ)) = P :=
        fun i ↦ Measure.infinitePi_map_eval (fun _ ↦ P) (i : ℕ)
      have hcoord_indep : Pairwise fun i j : Fin n ↦
          (fun ω : ℕ → Ω ↦ ω (i : ℕ)) ⟂ᵢ[ν] (fun ω : ℕ → Ω ↦ ω (j : ℕ)) := by
        intro i j hij
        exact (ProbabilityTheory.iIndepFun_infinitePi fun _ ↦ measurable_id).indepFun
          (Fin.val_injective.ne hij)
      have hterm_le : ∀ g ∈ G,
          ν {ω : ℕ → Ω | η / 2 ≤ Δ n (ω_r, ω) g.1} ≤
            ENNReal.ofReal (B ^ 2 / ((n : ℝ) * (η / 2) ^ 2)) := by
        intro g _hgG
        have hgK : g.1 ∈ K := g.2
        let fg : Ω → ℝ := fun ω' ↦ φc g.1 (A ω') (rHat n ω_r (X ω'))
        have hfg_meas : Measurable fg :=
          (measurable_kernel_comp (φ g.1) (hcont_r g.1 hgK) hX hA (hrHat_meas n)).comp
            (measurable_const.prodMk measurable_id)
        have hfg_memLp : MemLp fg 2 P := MemLp.of_bound hfg_meas.aestronglyMeasurable B
          (ae_of_all P fun ω' ↦ by
            rw [Real.norm_eq_abs]; exact hB g.1 hgK (A ω') _ (clamp01_mem_Icc _))
        have hfg_int : Integrable fg P := hfg_memLp.integrable one_le_two
        have hemp_memLp : MemLp (fun ω : ℕ → Ω ↦
            ProbabilityTheory.empiricalExpectation (fun i : Fin n ↦ ω (i : ℕ)) fg) 2 ν :=
          ProbabilityTheory.memLp_empiricalExpectation hcoord_meas hcoord_map hfg_memLp
        have hemp_int : ∫ ω : ℕ → Ω,
            ProbabilityTheory.empiricalExpectation (fun i : Fin n ↦ ω (i : ℕ)) fg ∂ν =
            ∫ ω', fg ω' ∂P :=
          ProbabilityTheory.integral_empiricalExpectation hcoord_meas hcoord_map hfg_int
        have hemp_var : Var[fun ω : ℕ → Ω ↦
            ProbabilityTheory.empiricalExpectation (fun i : Fin n ↦ ω (i : ℕ)) fg; ν] =
            Var[fg; P] / (n : ℝ) := by
          simpa using ProbabilityTheory.variance_empiricalExpectation
            hcoord_meas hcoord_map hcoord_indep hfg_memLp
        have hfg_var : Var[fg; P] ≤ B ^ 2 := by
          have h := ProbabilityTheory.variance_le_sq_of_bounded (μ := P) (a := -B) (b := B)
            (ae_of_all P fun ω' ↦ abs_le.mp (hB g.1 hgK (A ω') _ (clamp01_mem_Icc _)))
            hfg_meas.aemeasurable
          simpa [sub_neg_eq_add] using h
        have hcheb := ProbabilityTheory.meas_ge_le_variance_div_sq hemp_memLp (half_pos hη)
        have hset_eq : {ω : ℕ → Ω | η / 2 ≤ Δ n (ω_r, ω) g.1} =
            {ω : ℕ → Ω | η / 2 ≤
              |ProbabilityTheory.empiricalExpectation (fun i : Fin n ↦ ω (i : ℕ)) fg -
                ν[fun ω' ↦ ProbabilityTheory.empiricalExpectation
                  (fun i : Fin n ↦ ω' (i : ℕ)) fg]|} := by
          ext ω
          simp only [Set.mem_ofPred_eq, hemp_int, Δ, fg]
        rw [hset_eq]
        refine hcheb.trans (ENNReal.ofReal_le_ofReal ?_)
        rw [hemp_var, div_div]
        exact div_le_div_of_nonneg_right hfg_var (by positivity)
      calc ν (Prod.mk ω_r ⁻¹' {p : Ω_r × (ℕ → Ω) | η ≤ ‖(⨆ d : D, Δ n p d.1) - 0‖})
          ≤ ν (⋃ g ∈ G, {ω : ℕ → Ω | η / 2 ≤ Δ n (ω_r, ω) g.1}) := measure_mono hsub_union
        _ ≤ ∑ g ∈ G, ν {ω : ℕ → Ω | η / 2 ≤ Δ n (ω_r, ω) g.1} := measure_biUnion_finset_le _ _
        _ ≤ ∑ _g ∈ G, ENNReal.ofReal (B ^ 2 / ((n : ℝ) * (η / 2) ^ 2)) :=
            Finset.sum_le_sum hterm_le
        _ = (G.card : ℝ≥0∞) * ENNReal.ofReal (B ^ 2 / ((n : ℝ) * (η / 2) ^ 2)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    calc ∫⁻ ω_r : Ω_r,
          ν (Prod.mk ω_r ⁻¹' {p : Ω_r × (ℕ → Ω) | η ≤ ‖(⨆ d : D, Δ n p d.1) - 0‖}) ∂P_r
        ≤ ∫⁻ _ω_r : Ω_r,
            (G.card : ℝ≥0∞) * ENNReal.ofReal (B ^ 2 / ((n : ℝ) * (η / 2) ^ 2)) ∂P_r :=
          lintegral_mono hslice
      _ = (G.card : ℝ≥0∞) * ENNReal.ofReal (B ^ 2 / ((n : ℝ) * (η / 2) ^ 2)) := by
          rw [lintegral_const, measure_univ, mul_one]
  have hRHS_lim : Tendsto (fun n : ℕ ↦
      (G.card : ℝ≥0∞) * ENNReal.ofReal (B ^ 2 / ((n : ℝ) * (η / 2) ^ 2))) atTop (𝓝 0) := by
    have hreal_lim : Tendsto (fun n : ℕ ↦ (G.card : ℝ) * (B ^ 2 / ((n : ℝ) * (η / 2) ^ 2)))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ ((G.card : ℝ) * B ^ 2 / (η / 2) ^ 2) * (n : ℝ)⁻¹) atTop
          (𝓝 (((G.card : ℝ) * B ^ 2 / (η / 2) ^ 2) * 0)) :=
        tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
      simp only [mul_zero] at h1
      refine h1.congr fun n ↦ by ring
    have henn_lim : Tendsto (fun n : ℕ ↦
        ENNReal.ofReal ((G.card : ℝ) * (B ^ 2 / ((n : ℝ) * (η / 2) ^ 2)))) atTop (𝓝 0) := by
      simpa [Function.comp_def, ENNReal.ofReal_zero] using
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal_lim
    refine henn_lim.congr fun n ↦ ?_
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  have hev_le : ∀ᶠ n in atTop,
      (P_r.prod ν) {p : Ω_r × (ℕ → Ω) | η ≤ ‖sSup ((fun θ ↦
        |ProbabilityTheory.empiricalExpectation (fun i : Fin n ↦ p.2 i)
            (fun ω' ↦ φ θ (A ω') (rHat n p.1 (X ω'))) -
          ∫ ω', φ θ (A ω') (rHat n p.1 (X ω')) ∂P|) '' K) - 0‖} ≤
        (G.card : ℝ≥0∞) * ENNReal.ofReal (B ^ 2 / ((n : ℝ) * (η / 2) ^ 2)) := by
    refine eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
    simp_rw [hsSup_eq_iSup n]
    exact hmain_le n hn
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hRHS_lim
    (Eventually.of_forall fun _ ↦ zero_le) hev_le

end GenericCompactULLN

end Papers.arxiv_1906_00066
