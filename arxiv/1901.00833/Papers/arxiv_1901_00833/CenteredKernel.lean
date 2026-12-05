module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcos Matabuena, "Energy distance and
   kernel mean embedding for two sample survival test", arXiv:1901.00833 (v1),
   https://arxiv.org/abs/1901.00833v1. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1901_00833.CensoredStatistics
public import Papers.arxiv_1901_00833.UncensoredStatistics

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Positivity
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Exponential.Support

/-!
# Centered Degenerate Kernels and Finite-Sample KM Centering Remainder

Formalization of Section 5.3.1 of Marcos Matabuena, *"Energy distance and kernel mean embedding for
two sample survival test"*, `arXiv:1901.00833v1`, proved in Lean under standard Lean axioms.

## Main declarations

- `centeredKernel`, `inner_kerFun_sub_meanEmbedding_eq_centeredKernel`,
  `posSemidef_centeredKernel_of_bounded`, `integral_centeredKernel_left`,
  `integral_centeredKernel_right`, `weightedMmdVStat_centeredKernel_eq`,
  `uncensoredMmdVStat_centeredKernel_eq`, `uncensoredMmdUStat_centeredKernel_eq`,
  `censoredMmdUStat_centeredKernel_sub_eq`, `abs_censoredMmdUStat_centeredKernel_sub_le`,
  `exists_continuous_posProb_fin3_censoredMmdUStat_centeredKernel_ne`: centered degenerate kernel
  $K^*$, RKHS inner-product representation, exact centering invariance for normalized $V$-statistics
  and equal-weight $U$-statistics, exact finite-sample unequal-KM-weight centering remainder
  formula and $O(\sum W_i^2)$ bound, and a continuous-law positive-probability discrepancy witness
  on `Fin 3`.

## Source correspondence

From `document.tex` (`arXiv:1901.00833v1`, Section 5.3.1,
lines 1065–1102):

- `centeredKernel`, `inner_kerFun_sub_meanEmbedding_eq_centeredKernel`,
  `posSemidef_centeredKernel_of_bounded`, `integral_centeredKernel_left`,
  `integral_centeredKernel_right`, `weightedMmdVStat_centeredKernel_eq`,
  `uncensoredMmdVStat_centeredKernel_eq`, `uncensoredMmdUStat_centeredKernel_eq`,
  `censoredMmdUStat_centeredKernel_sub_eq`, `abs_censoredMmdUStat_centeredKernel_sub_le`,
  `exists_continuous_posProb_fin3_censoredMmdUStat_centeredKernel_ne`.

## Formalization notes

- Section 5.3.1, lines 1076–1082: replacing $K$ by the centered degenerate kernel $K^*$ leaves
  equal-weight uncensored $U$-statistics (`uncensoredMmdUStat_centeredKernel_eq`) and normalized
  $V$-statistics (`weightedMmdVStat_centeredKernel_eq`) invariant, but for unequal Kaplan–Meier
  weights in the normalized censored $U$-statistic Eq. 26 it introduces the nonvanishing
  finite-sample remainder `censoredMmdUStat_centeredKernel_sub_eq` (demonstrated with positive
  probability under `expMeasure 1` in
  `exists_continuous_posProb_fin3_censoredMmdUStat_centeredKernel_ne`).
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace MatrixOrder

namespace Papers.arxiv_1901_00833

section CenteredKernel

/-- Centered kernel
$K^*(x, y) = K(x, y) - \mathbb{E}_\mu[K(x, X')] - \mathbb{E}_\mu[K(X, y)] +
\mathbb{E}_\mu[K(X, X')]$. -/
noncomputable def centeredKernel {V : Type*} [MeasurableSpace V] (K : V → V → ℝ) (μ : Measure V)
    (x y : V) : ℝ :=
  K x y - (∫ z, K x z ∂μ) - (∫ z, K z y ∂μ) + ∫ z, ∫ z', K z z' ∂μ ∂μ

theorem centeredKernel_def {V : Type*} [MeasurableSpace V] (K : V → V → ℝ) (μ : Measure V)
    (x y : V) :
    centeredKernel K μ x y =
      K x y - (∫ z, K x z ∂μ) - (∫ z, K z y ∂μ) + ∫ z, ∫ z', K z z' ∂μ ∂μ := by rfl

/-- Symmetry of `centeredKernel K μ` whenever `K` is symmetric. -/
theorem centeredKernel_symm {V : Type*} [MeasurableSpace V] {K : V → V → ℝ}
    (hK : ∀ x y, K x y = K y x) (μ : Measure V) (x y : V) :
    centeredKernel K μ x y = centeredKernel K μ y x := by
  rw [centeredKernel_def, centeredKernel_def, hK x y]
  have h1 : (∫ z, K y z ∂μ) = ∫ z, K z y ∂μ :=
    integral_congr_ae (ae_of_all _ fun z ↦ hK y z)
  have h2 : (∫ z, K z x ∂μ) = ∫ z, K x z ∂μ :=
    integral_congr_ae (ae_of_all _ fun z ↦ hK z x)
  rw [h1, h2]; ring

/-- **RKHS inner-product representation of the centered kernel**:
$\langle \Phi(x) - h_\mu, \Phi(y) - h_\mu \rangle_H = K^*(x, y)$ in any scalar real RKHS `H` with
kernel `K`. -/
theorem inner_kerFun_sub_meanEmbedding_eq_centeredKernel {V H : Type*} [MeasurableSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H V ℝ]
    {K : V → V → ℝ} (hK : ∀ x y, RKHS.kernel H x y 1 = K x y) {μ : Measure V}
    (hμ : Integrable (fun z ↦ RKHS.kerFun H z 1) μ) (x y : V) :
    ⟪RKHS.kerFun H x 1 - RKHS.meanEmbedding H μ,
        RKHS.kerFun H y 1 - RKHS.meanEmbedding H μ⟫ =
      centeredKernel K μ x y := by
  have hsymm : ∀ a b, K a b = K b a := fun a b ↦ by
    simpa using (TauCeti.posSemidef_of_scalar_rkhs_kernel_eq hK).1.isHermitian.apply b a
  have hker_xy : ⟪RKHS.kerFun H x 1, RKHS.kerFun H y 1⟫ = K x y :=
    (TauCeti.posSemidef_of_scalar_rkhs_kernel_eq hK).2 x y
  have hμ' : Integrable (RKHS.featureMap H) μ := hμ
  have hker_xμ : ⟪RKHS.kerFun H x 1, RKHS.meanEmbedding H μ⟫ = ∫ z, K x z ∂μ := by
    rw [RKHS.inner_meanEmbedding (RKHS.kerFun H x 1) hμ']
    exact integral_congr_ae (ae_of_all _ fun z ↦ by rw [RKHS.kerFun_apply, hK z x, hsymm z x])
  have hker_μy : ⟪RKHS.meanEmbedding H μ, RKHS.kerFun H y 1⟫ = ∫ z, K z y ∂μ := by
    rw [real_inner_comm, RKHS.inner_meanEmbedding (RKHS.kerFun H y 1) hμ']
    exact integral_congr_ae (ae_of_all _ fun z ↦ by rw [RKHS.kerFun_apply, hK z y])
  have hker_μμ : ⟪RKHS.meanEmbedding H μ, RKHS.meanEmbedding H μ⟫ =
      ∫ z, ∫ z', K z z' ∂μ ∂μ := by
    rw [RKHS.inner_meanEmbedding_eq_double_integral hμ' hμ']
    exact integral_congr_ae (ae_of_all _ fun z ↦ integral_congr_ae (ae_of_all _ fun z' ↦ by
      dsimp only; rw [hK z' z, hsymm z' z]))
  rw [inner_sub_left, inner_sub_right, inner_sub_right, hker_xy, hker_xμ, hker_μy, hker_μμ,
    centeredKernel_def]
  ring

/-- Positive semidefiniteness of `centeredKernel K μ` for any bounded continuous
positive-semidefinite kernel `K` and probability measure `μ`. -/
theorem posSemidef_centeredKernel_of_bounded {V : Type*} [TopologicalSpace V] [MeasurableSpace V]
    [BorelSpace V] [SecondCountableTopology V] {K : V → V → ℝ} (hK : Matrix.PosSemidef K)
    (hKc : Continuous (Function.uncurry K)) {C : ℝ} (hbound : ∀ x, K x x ≤ C) (μ : Measure V)
    [IsProbabilityMeasure μ] : Matrix.PosSemidef (centeredKernel K μ) := by
  let H := AronszajnRKHS K
  have hμ : Integrable (fun z ↦ RKHS.kerFun H z 1) μ :=
    integrable_kerFun_aronszajnRKHS_of_bounded hK hKc hbound μ
  have hsymm : ∀ x y, centeredKernel K μ x y = centeredKernel K μ y x :=
    centeredKernel_symm (fun x y ↦ by simpa using hK.isHermitian.apply y x) μ
  refine TauCeti.posSemidef_iff_finite_sum.{0, _, 0}.mpr ⟨fun x y ↦ by simp [hsymm x y], ?_⟩
  intro ι _ v c
  have hid : (∑ i : ι, ∑ j : ι, star (c i) * centeredKernel K μ (v i) (v j) * c j) =
      ‖∑ i : ι, c i • (RKHS.kerFun H (v i) 1 - RKHS.meanEmbedding H μ)‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_smul_left, real_inner_smul_right,
      inner_kerFun_sub_meanEmbedding_eq_centeredKernel (kernel_aronszajnRKHS hK) hμ]
    simp; ring
  rw [hid]; exact sq_nonneg _

/-- Left degeneracy of the centered kernel: $\int K^*(x, y)\,\mathrm{d}\mu(x) = 0$ for every
`y : V`. -/
theorem integral_centeredKernel_left {V : Type*} [MeasurableSpace V] {K : V → V → ℝ}
    {μ : Measure V} [IsProbabilityMeasure μ] (hKy : ∀ y, Integrable (fun x ↦ K x y) μ)
    (hK_prod : Integrable (Function.uncurry K) (μ.prod μ)) (y : V) :
    ∫ x, centeredKernel K μ x y ∂μ = 0 := by
  have h1 : Integrable (fun x ↦ ∫ z, K x z ∂μ) μ := hK_prod.integral_prod_left
  have hint_sub : Integrable (fun x ↦ K x y - ∫ z, K x z ∂μ) μ := (hKy y).sub h1
  have hint_sub2 : Integrable (fun x ↦ (K x y - ∫ z, K x z ∂μ) - ∫ z, K z y ∂μ) μ :=
    hint_sub.sub (integrable_const _)
  have hfun : (fun x ↦ centeredKernel K μ x y) =
      fun x ↦ (K x y - ∫ z, K x z ∂μ) - (∫ z, K z y ∂μ) + (∫ z, ∫ z', K z z' ∂μ ∂μ) := rfl
  rw [hfun, integral_add hint_sub2 (integrable_const _),
    integral_sub hint_sub (integrable_const _), integral_sub (hKy y) h1,
    integral_const, integral_const, probReal_univ, one_smul]
  ring

/-- Right degeneracy of the centered kernel: $\int K^*(x, y)\,\mathrm{d}\mu(y) = 0$ for every
`x : V`. -/
theorem integral_centeredKernel_right {V : Type*} [MeasurableSpace V] {K : V → V → ℝ}
    {μ : Measure V} [IsProbabilityMeasure μ] (hKx : ∀ x, Integrable (fun y ↦ K x y) μ)
    (hK_prod : Integrable (Function.uncurry K) (μ.prod μ)) (x : V) :
    ∫ y, centeredKernel K μ x y ∂μ = 0 := by
  have h2 : Integrable (fun y ↦ ∫ z, K z y ∂μ) μ := hK_prod.integral_prod_right
  have hint_sub : Integrable (fun y ↦ K x y - ∫ z, K x z ∂μ) μ :=
    (hKx x).sub (integrable_const _)
  have hint_sub2 : Integrable (fun y ↦ (K x y - ∫ z, K x z ∂μ) - ∫ z, K z y ∂μ) μ :=
    hint_sub.sub h2
  have hswap : (∫ a, ∫ z, K z a ∂μ ∂μ) = ∫ z, ∫ z', K z z' ∂μ ∂μ :=
    (integral_prod_symm (Function.uncurry K) hK_prod).symm.trans
      (integral_prod (Function.uncurry K) hK_prod)
  have hfun : (fun y ↦ centeredKernel K μ x y) =
      fun y ↦ (K x y - ∫ z, K x z ∂μ) - (∫ z, K z y ∂μ) + (∫ z, ∫ z', K z z' ∂μ ∂μ) := rfl
  rw [hfun, integral_add hint_sub2 (integrable_const _), integral_sub hint_sub h2,
    integral_sub (hKx x) (integrable_const _), integral_const, integral_const, probReal_univ,
    one_smul, hswap]
  ring

/-- **Exact centering invariance for any normalized weighted MMD $V$-statistic**: whenever `K` is
symmetric and $\sum_i W_{0i} = 1$, $\sum_j W_{1j} = 1$ (in particular, uncensored $V$-statistics
and normalized censored $V$-statistics), replacing `K` by `centeredKernel K μ` leaves the statistic
unchanged. -/
theorem weightedMmdVStat_centeredKernel_eq {V : Type*} [MeasurableSpace V] {n₀ n₁ : ℕ}
    {K : V → V → ℝ} (hK : ∀ x y, K x y = K y x) (μ : Measure V)
    (W₀ : Fin n₀ → ℝ) (W₁ : Fin n₁ → ℝ)
    (hW₀ : ∑ i : Fin n₀, W₀ i = 1) (hW₁ : ∑ j : Fin n₁, W₁ j = 1)
    (X₀ : Fin n₀ → V) (X₁ : Fin n₁ → V) :
    ((∑ i, ∑ j, W₀ i * W₀ j * centeredKernel K μ (X₀ i) (X₀ j)) +
        (∑ i, ∑ j, W₁ i * W₁ j * centeredKernel K μ (X₁ i) (X₁ j)) -
        2 * (∑ i, ∑ j, W₀ i * W₁ j * centeredKernel K μ (X₀ i) (X₁ j))) =
      ((∑ i, ∑ j, W₀ i * W₀ j * K (X₀ i) (X₀ j)) +
        (∑ i, ∑ j, W₁ i * W₁ j * K (X₁ i) (X₁ j)) -
        2 * (∑ i, ∑ j, W₀ i * W₁ j * K (X₀ i) (X₁ j))) := by
  let g : V → ℝ := fun x ↦ ∫ z, K x z ∂μ
  let c : ℝ := ∫ z, ∫ z', K z z' ∂μ ∂μ
  have hgR : ∀ y, (∫ z, K z y ∂μ) = g y := fun y ↦
    integral_congr_ae (ae_of_all _ fun z ↦ hK z y)
  have h1 : ∀ {m₀ m₁ : ℕ} (A : Fin m₀ → ℝ) (B : Fin m₁ → ℝ) (hA : ∑ i, A i = 1)
      (hB : ∑ j, B j = 1) (Y₀ : Fin m₀ → V) (Y₁ : Fin m₁ → V),
      (∑ i, ∑ j, A i * B j * centeredKernel K μ (Y₀ i) (Y₁ j)) =
        (∑ i, ∑ j, A i * B j * K (Y₀ i) (Y₁ j)) -
          (∑ i, A i * g (Y₀ i)) - (∑ j, B j * g (Y₁ j)) + c := by
    intro m₀ m₁ A B hA hB Y₀ Y₁
    have hexp : ∀ i j, A i * B j * centeredKernel K μ (Y₀ i) (Y₁ j) =
        A i * B j * K (Y₀ i) (Y₁ j) - B j * (A i * g (Y₀ i)) -
          A i * (B j * g (Y₁ j)) + A i * (B j * c) := fun i j ↦ by
      rw [centeredKernel_def, hgR (Y₁ j)]; dsimp [g, c]; ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hL : (∑ i : Fin m₀, ∑ j : Fin m₁, B j * (A i * g (Y₀ i))) = ∑ i, A i * g (Y₀ i) := by
      rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum]; rw [← Finset.sum_mul, hB, one_mul]
    have hR : (∑ i : Fin m₀, ∑ j : Fin m₁, A i * (B j * g (Y₁ j))) = ∑ j, B j * g (Y₁ j) := by
      simp_rw [← Finset.mul_sum]; rw [← Finset.sum_mul, hA, one_mul]
    have hC : (∑ i : Fin m₀, ∑ j : Fin m₁, A i * (B j * c)) = c := by
      simp_rw [← Finset.mul_sum]; rw [← Finset.sum_mul, hA, one_mul, ← Finset.sum_mul, hB, one_mul]
    rw [hL, hR, hC]
  rw [h1 W₀ W₀ hW₀ hW₀ X₀ X₀, h1 W₁ W₁ hW₁ hW₁ X₁ X₁, h1 W₀ W₁ hW₀ hW₁ X₀ X₁]
  ring

/-- **Exact centering invariance for uncensored MMD $V$-statistics** ($n_0, n_1 \ge 1$). -/
theorem uncensoredMmdVStat_centeredKernel_eq {V : Type*} [MeasurableSpace V] {n₀ n₁ : ℕ}
    (hn₀ : 0 < n₀) (hn₁ : 0 < n₁) {K : V → V → ℝ} (hK : ∀ x y, K x y = K y x) (μ : Measure V)
    (X₀ : Fin n₀ → V) (X₁ : Fin n₁ → V) :
    uncensoredMmdVStat (centeredKernel K μ) X₀ X₁ = uncensoredMmdVStat K X₀ X₁ := by
  have hn₀' : (n₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn₀.ne'
  have hn₁' : (n₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn₁.ne'
  have h0 : ∑ _i : Fin n₀, (1 / (n₀ : ℝ)) = 1 := by
    simp [Finset.sum_const, nsmul_eq_mul, hn₀']
  have h1 : ∑ _j : Fin n₁, (1 / (n₁ : ℝ)) = 1 := by
    simp [Finset.sum_const, nsmul_eq_mul, hn₁']
  have h := weightedMmdVStat_centeredKernel_eq hK μ
    (fun _ : Fin n₀ ↦ 1 / (n₀ : ℝ)) (fun _ : Fin n₁ ↦ 1 / (n₁ : ℝ)) h0 h1 X₀ X₁
  have hrewrite : ∀ {m₀ m₁ : ℕ} (f : V → V → ℝ) (Y₀ : Fin m₀ → V) (Y₁ : Fin m₁ → V),
      (∑ i : Fin m₀, ∑ j : Fin m₁, (1 / (m₀ : ℝ)) * (1 / (m₁ : ℝ)) * f (Y₀ i) (Y₁ j)) =
        (1 / ((m₀ : ℝ) * (m₁ : ℝ))) * ∑ i, ∑ j, f (Y₀ i) (Y₁ j) := by
    intro m₀ m₁ f Y₀ Y₁
    have hpt : ∀ i j, (1 / (m₀ : ℝ)) * (1 / (m₁ : ℝ)) * f (Y₀ i) (Y₁ j) =
        (1 / ((m₀ : ℝ) * (m₁ : ℝ))) * f (Y₀ i) (Y₁ j) := fun i j ↦ by ring
    simp_rw [hpt, ← Finset.mul_sum]
  rw [uncensoredMmdVStat_def, uncensoredMmdVStat_def]
  have hp0 := hrewrite (centeredKernel K μ) X₀ X₀
  have hp1 := hrewrite (centeredKernel K μ) X₁ X₁
  have hpc := hrewrite (centeredKernel K μ) X₀ X₁
  have hq0 := hrewrite K X₀ X₀
  have hq1 := hrewrite K X₁ X₁
  have hqc := hrewrite K X₀ X₁
  have hsq : ∀ m : ℕ, (m : ℝ) * (m : ℝ) = (m : ℝ) ^ 2 := fun m ↦ (sq (m : ℝ)).symm
  rw [hsq] at hp0 hp1 hq0 hq1
  rw [hp0, hp1, hpc, hq0, hq1, hqc] at h
  have h2 : ∀ (a b S : ℝ), 2 * (1 / (a * b) * S) = 2 / (a * b) * S := fun _ _ _ ↦ by ring
  rw [h2, h2] at h
  exact h

private lemma sum_offDiag_weighted_linear {m : ℕ} (W : Fin m → ℝ) (g : Fin m → ℝ) :
    (∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, W i * W j * g i) =
      (∑ i : Fin m, W i) * (∑ i : Fin m, W i * g i) - ∑ i : Fin m, (W i) ^ 2 * g i := by
  have hinner : ∀ i : Fin m, (∑ j ∈ Finset.univ.erase i, W i * W j * g i) =
      W i * g i * ((∑ j : Fin m, W j) - W i) := fun i ↦ by
    rw [← Finset.sum_erase_eq_sub (Finset.mem_univ i), Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [hinner, mul_sub]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
  congr 1
  · rw [mul_comm]
  · exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma sum_offDiag_weighted_symm {m : ℕ} (W : Fin m → ℝ) (g : Fin m → ℝ) :
    (∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, W i * W j * g j) =
      (∑ i : Fin m, W i) * (∑ i : Fin m, W i * g i) - ∑ i : Fin m, (W i) ^ 2 * g i := by
  have hinner : ∀ i : Fin m, (∑ j ∈ Finset.univ.erase i, W i * W j * g j) =
      W i * ((∑ j : Fin m, W j * g j) - W i * g i) := fun i ↦ by
    rw [← Finset.sum_erase_eq_sub (Finset.mem_univ i), Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [hinner, mul_sub]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma sum_offDiag_weighted_one {m : ℕ} (W : Fin m → ℝ) :
    (∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, W i * W j) =
      (∑ i : Fin m, W i) ^ 2 - ∑ i : Fin m, (W i) ^ 2 := by
  have h := sum_offDiag_weighted_linear W (fun _ ↦ 1)
  simpa only [mul_one, ← sq] using h

/-- **Exact unequal-weight centering remainder formula for `censoredMmdUStat`**:
for any symmetric kernel `K` and samples whose weight sums `S₀ = ∑ W₀`, `S₁ = ∑ W₁` and off-diagonal
denominators `S₀² - ∑ W₀²`, `S₁² - ∑ W₁²` are nonzero, replacing `K` by `centeredKernel K μ`
shifts `censoredMmdUStat` by the exact weighted discrepancy
$$\frac{2}{S_0(S_0^2 - Q_0)} \sum_{i} W_{0i}(S_0 W_{0i} - Q_0) g(X_{0i})
  + \frac{2}{S_1(S_1^2 - Q_1)} \sum_{j} W_{1j}(S_1 W_{1j} - Q_1) g(X_{1j}),$$
where $g(x) = \int K(x, z)\,\mathrm{d}\mu(z)$. -/
theorem censoredMmdUStat_centeredKernel_sub_eq {n₀ n₁ : ℕ} {K : ℝ → ℝ → ℝ}
    (hK : ∀ x y, K x y = K y x) (μ : Measure ℝ) (X₀ : Fin n₀ → ℝ) (δ₀ : Fin n₀ → Bool)
    (X₁ : Fin n₁ → ℝ) (δ₁ : Fin n₁ → Bool)
    (hS₀ : ∑ i : Fin n₀, kmWeight X₀ δ₀ i ≠ 0)
    (hS₁ : ∑ j : Fin n₁, kmWeight X₁ δ₁ j ≠ 0)
    (hD₀ : (∑ i : Fin n₀, kmWeight X₀ δ₀ i) ^ 2 - ∑ i : Fin n₀, (kmWeight X₀ δ₀ i) ^ 2 ≠ 0)
    (hD₁ : (∑ j : Fin n₁, kmWeight X₁ δ₁ j) ^ 2 - ∑ j : Fin n₁, (kmWeight X₁ δ₁ j) ^ 2 ≠ 0) :
    let W₀ := kmWeight X₀ δ₀
    let W₁ := kmWeight X₁ δ₁
    let S₀ := ∑ i : Fin n₀, W₀ i
    let S₁ := ∑ j : Fin n₁, W₁ j
    let Q₀ := ∑ i : Fin n₀, (W₀ i) ^ 2
    let Q₁ := ∑ j : Fin n₁, (W₁ j) ^ 2
    let g : ℝ → ℝ := fun x ↦ ∫ z, K x z ∂μ
    censoredMmdUStat (centeredKernel K μ) X₀ δ₀ X₁ δ₁ - censoredMmdUStat K X₀ δ₀ X₁ δ₁ =
      (2 / (S₀ * (S₀ ^ 2 - Q₀))) * (∑ i : Fin n₀, W₀ i * (S₀ * W₀ i - Q₀) * g (X₀ i)) +
        (2 / (S₁ * (S₁ ^ 2 - Q₁))) * (∑ j : Fin n₁, W₁ j * (S₁ * W₁ j - Q₁) * g (X₁ j)) := by
  intro W₀ W₁ S₀ S₁ Q₀ Q₁ g
  let c : ℝ := ∫ z, ∫ z', K z z' ∂μ ∂μ
  have hgR : ∀ y, (∫ z, K z y ∂μ) = g y := fun y ↦
    integral_congr_ae (ae_of_all _ fun z ↦ hK z y)
  have hc_eq : ∀ x y, centeredKernel K μ x y = K x y - g x - g y + c := fun x y ↦ by
    rw [centeredKernel_def, hgR y]
  have hgroup : ∀ {m : ℕ} (W : Fin m → ℝ) (Y : Fin m → ℝ)
      (_hS : ∑ i, W i ≠ 0) (hD : (∑ i, W i) ^ 2 - ∑ i, (W i) ^ 2 ≠ 0),
      let S := ∑ i, W i
      let Q := ∑ i, (W i) ^ 2
      (∑ i, ∑ j ∈ Finset.univ.erase i, W i * W j * centeredKernel K μ (Y i) (Y j)) /
          (∑ i, ∑ j ∈ Finset.univ.erase i, W i * W j) -
        (∑ i, ∑ j ∈ Finset.univ.erase i, W i * W j * K (Y i) (Y j)) /
          (∑ i, ∑ j ∈ Finset.univ.erase i, W i * W j) =
      -((2 / (S ^ 2 - Q)) * (S * (∑ i, W i * g (Y i)) - ∑ i, (W i) ^ 2 * g (Y i))) + c := by
    intro m W Y _hS hD S Q
    have hexp : ∀ i j, W i * W j * centeredKernel K μ (Y i) (Y j) =
        W i * W j * K (Y i) (Y j) - W i * W j * g (Y i) - W i * W j * g (Y j) +
          W i * W j * c := fun i j ↦ by
      rw [hc_eq]; ring
    have hnum : (∑ i, ∑ j ∈ Finset.univ.erase i, W i * W j * centeredKernel K μ (Y i) (Y j)) =
        (∑ i, ∑ j ∈ Finset.univ.erase i, W i * W j * K (Y i) (Y j)) -
          2 * (S * (∑ i, W i * g (Y i)) - ∑ i, (W i) ^ 2 * g (Y i)) +
          (S ^ 2 - Q) * c := by
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      rw [sum_offDiag_weighted_linear W (fun i ↦ g (Y i)),
        sum_offDiag_weighted_symm W (fun i ↦ g (Y i))]
      have hc_sum : (∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, W i * W j * c) = (S ^ 2 - Q) * c := by
        simp_rw [← Finset.sum_mul]; rw [sum_offDiag_weighted_one W]
      rw [hc_sum]; dsimp [S, Q]; ring
    rw [hnum, sum_offDiag_weighted_one W]
    have hD' : S ^ 2 - Q ≠ 0 := hD
    change _ / (S ^ 2 - Q) - _ / (S ^ 2 - Q) = _
    field_simp [hD']; ring
  have hcross_den : (∑ i : Fin n₀, ∑ j : Fin n₁, W₀ i * W₁ j) = S₀ * S₁ := by
    simp_rw [← Finset.mul_sum]; rw [← Finset.sum_mul]
  have hcross_num : (∑ i : Fin n₀, ∑ j : Fin n₁, W₀ i * W₁ j * centeredKernel K μ (X₀ i) (X₁ j)) =
      (∑ i : Fin n₀, ∑ j : Fin n₁, W₀ i * W₁ j * K (X₀ i) (X₁ j)) -
        S₁ * (∑ i : Fin n₀, W₀ i * g (X₀ i)) - S₀ * (∑ j : Fin n₁, W₁ j * g (X₁ j)) +
        S₀ * S₁ * c := by
    have hexp : ∀ i j, W₀ i * W₁ j * centeredKernel K μ (X₀ i) (X₁ j) =
        W₀ i * W₁ j * K (X₀ i) (X₁ j) - W₁ j * (W₀ i * g (X₀ i)) -
          W₀ i * (W₁ j * g (X₁ j)) + W₀ i * (W₁ j * c) := fun i j ↦ by
      rw [hc_eq]; ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have ht1 : (∑ i : Fin n₀, ∑ j : Fin n₁, W₁ j * (W₀ i * g (X₀ i))) =
        S₁ * ∑ i : Fin n₀, W₀ i * g (X₀ i) := by
      rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum]; rw [← Finset.sum_mul]
    have ht2 : (∑ i : Fin n₀, ∑ j : Fin n₁, W₀ i * (W₁ j * g (X₁ j))) =
        S₀ * ∑ j : Fin n₁, W₁ j * g (X₁ j) := by
      simp_rw [← Finset.mul_sum]; rw [← Finset.sum_mul]
    have ht3 : (∑ i : Fin n₀, ∑ j : Fin n₁, W₀ i * (W₁ j * c)) = S₀ * S₁ * c := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]; dsimp [S₀, S₁]; ring
    rw [ht1, ht2, ht3]
  have hcross : 2 * ((∑ i, ∑ j, W₀ i * W₁ j * centeredKernel K μ (X₀ i) (X₁ j)) /
        (∑ i, ∑ j, W₀ i * W₁ j)) -
      2 * ((∑ i, ∑ j, W₀ i * W₁ j * K (X₀ i) (X₁ j)) / (∑ i, ∑ j, W₀ i * W₁ j)) =
      -((2 / S₀) * (∑ i, W₀ i * g (X₀ i))) - (2 / S₁) * (∑ j, W₁ j * g (X₁ j)) + 2 * c := by
    rw [hcross_num, hcross_den]
    have hS₀' : S₀ ≠ 0 := hS₀
    have hS₁' : S₁ ≠ 0 := hS₁
    change 2 * ((_ - S₁ * (∑ i, W₀ i * g (X₀ i)) - S₀ * (∑ j, W₁ j * g (X₁ j)) +
        S₀ * S₁ * c) / (S₀ * S₁)) - 2 * (_ / (S₀ * S₁)) = _
    field_simp [hS₀', hS₁']; ring
  have hsum_combine : ∀ {m : ℕ} (W : Fin m → ℝ) (Y : Fin m → ℝ)
      (hS : ∑ i, W i ≠ 0) (hD : (∑ i, W i) ^ 2 - ∑ i, (W i) ^ 2 ≠ 0),
      let S := ∑ i, W i
      let Q := ∑ i, (W i) ^ 2
      (2 / S) * (∑ i, W i * g (Y i)) -
        (2 / (S ^ 2 - Q)) * (S * (∑ i, W i * g (Y i)) - ∑ i, (W i) ^ 2 * g (Y i)) =
      (2 / (S * (S ^ 2 - Q))) * (∑ i, W i * (S * W i - Q) * g (Y i)) := by
    intro m W Y hS hD S Q
    have hid : ∑ i, W i * (S * W i - Q) * g (Y i) =
        S * (∑ i, (W i) ^ 2 * g (Y i)) - Q * (∑ i, W i * g (Y i)) := by
      have hpt : ∀ i, W i * (S * W i - Q) * g (Y i) =
          S * ((W i) ^ 2 * g (Y i)) - Q * (W i * g (Y i)) := fun i ↦ by ring
      simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hid]
    have hS' : S ≠ 0 := hS
    have hD' : S ^ 2 - Q ≠ 0 := hD
    field_simp [hS', hD']; ring
  have hG0 := hgroup W₀ X₀ hS₀ hD₀
  have hG1 := hgroup W₁ X₁ hS₁ hD₁
  have hC0 := hsum_combine W₀ X₀ hS₀ hD₀
  have hC1 := hsum_combine W₁ X₁ hS₁ hD₁
  rw [censoredMmdUStat_def, censoredMmdUStat_def]
  change (_ + _ - _) - (_ + _ - _) = _
  linarith [hG0, hG1, hcross, hC0, hC1]

/-- **Exact centering invariance for equal-weight uncensored MMD $U$-statistics**
($n_0, n_1 \ge 2$): since equal weights $W_i = 1 / m$ satisfy
$S W_i - Q = (1) \cdot (1/m) - m \cdot (1/m)^2 = 0$, replacing `K` by `centeredKernel K μ` leaves
`uncensoredMmdUStat` strictly invariant. -/
theorem uncensoredMmdUStat_centeredKernel_eq {n₀ n₁ : ℕ} (hn₀ : 2 ≤ n₀) (hn₁ : 2 ≤ n₁)
    {K : ℝ → ℝ → ℝ} (hK : ∀ x y, K x y = K y x) (μ : Measure ℝ)
    (X₀ : Fin n₀ → ℝ) (X₁ : Fin n₁ → ℝ) :
    uncensoredMmdUStat (centeredKernel K μ) X₀ X₁ = uncensoredMmdUStat K X₀ X₁ := by
  let g : ℝ → ℝ := fun x ↦ ∫ z, K x z ∂μ
  let c : ℝ := ∫ z, ∫ z', K z z' ∂μ ∂μ
  have hgR : ∀ y, (∫ z, K z y ∂μ) = g y := fun y ↦
    integral_congr_ae (ae_of_all _ fun z ↦ hK z y)
  have hc_eq : ∀ x y, centeredKernel K μ x y = K x y - g x - g y + c := fun x y ↦ by
    rw [centeredKernel_def, hgR y]
  have hgroup : ∀ {m : ℕ} (hm : 2 ≤ m) (Y : Fin m → ℝ),
      (1 / ((m : ℝ) * ((m : ℝ) - 1))) *
          (∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, centeredKernel K μ (Y i) (Y j)) =
        (1 / ((m : ℝ) * ((m : ℝ) - 1))) *
          (∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, K (Y i) (Y j)) -
        (2 / (m : ℝ)) * (∑ i : Fin m, g (Y i)) + c := by
    intro m hm Y
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hm1 : (m : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ m := by exact_mod_cast hm
      linarith
    have hsum_linear : (∑ i : Fin m, ∑ _j ∈ Finset.univ.erase i, g (Y i)) =
        ((m : ℝ) - 1) * ∑ i : Fin m, g (Y i) := by
      have hcard : ∀ i : Fin m, ((Finset.univ.erase i).card : ℝ) = (m : ℝ) - 1 := fun i ↦ by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
          Nat.cast_sub (by omega), Nat.cast_one]
      simp_rw [Finset.sum_const, nsmul_eq_mul, hcard, ← Finset.mul_sum]
    have hsum_symm : (∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, g (Y j)) =
        ((m : ℝ) - 1) * ∑ i : Fin m, g (Y i) := by
      have h1 : ∀ i : Fin m, (∑ j ∈ Finset.univ.erase i, g (Y j)) =
          (∑ j : Fin m, g (Y j)) - g (Y i) := fun i ↦
        Finset.sum_erase_eq_sub (Finset.mem_univ i)
      simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      ring
    have hsum_const : (∑ i : Fin m, ∑ _j ∈ Finset.univ.erase i, c) =
        ((m : ℝ) * ((m : ℝ) - 1)) * c := by
      have hcard : ∀ i : Fin m, ((Finset.univ.erase i).card : ℝ) = (m : ℝ) - 1 := fun i ↦ by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
          Nat.cast_sub (by omega), Nat.cast_one]
      simp_rw [Finset.sum_const, nsmul_eq_mul, hcard, ← Finset.sum_mul, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hexp : (∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, centeredKernel K μ (Y i) (Y j)) =
        (∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, K (Y i) (Y j)) -
          (∑ i : Fin m, ∑ _j ∈ Finset.univ.erase i, g (Y i)) -
          (∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, g (Y j)) +
          (∑ i : Fin m, ∑ _j ∈ Finset.univ.erase i, c) := by
      simp_rw [hc_eq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [hexp, hsum_linear, hsum_symm, hsum_const]
    field_simp [hm0, hm1]; ring
  have hcross : (2 / ((n₀ : ℝ) * (n₁ : ℝ))) *
        (∑ i : Fin n₀, ∑ j : Fin n₁, centeredKernel K μ (X₀ i) (X₁ j)) =
      (2 / ((n₀ : ℝ) * (n₁ : ℝ))) * (∑ i : Fin n₀, ∑ j : Fin n₁, K (X₀ i) (X₁ j)) -
        (2 / (n₀ : ℝ)) * (∑ i : Fin n₀, g (X₀ i)) -
        (2 / (n₁ : ℝ)) * (∑ j : Fin n₁, g (X₁ j)) + 2 * c := by
    have hn₀0 : (n₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn₁0 : (n₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h1 : (∑ i : Fin n₀, ∑ _j : Fin n₁, g (X₀ i)) = (n₁ : ℝ) * ∑ i : Fin n₀, g (X₀ i) := by
      simp [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    have h2 : (∑ _i : Fin n₀, ∑ j : Fin n₁, g (X₁ j)) = (n₀ : ℝ) * ∑ j : Fin n₁, g (X₁ j) := by
      simp [Finset.sum_const, nsmul_eq_mul]
    have h3 : (∑ _i : Fin n₀, ∑ _j : Fin n₁, c) = ((n₀ : ℝ) * (n₁ : ℝ)) * c := by
      simp [Finset.sum_const, nsmul_eq_mul]; ring
    have hexp : (∑ i : Fin n₀, ∑ j : Fin n₁, centeredKernel K μ (X₀ i) (X₁ j)) =
        (∑ i : Fin n₀, ∑ j : Fin n₁, K (X₀ i) (X₁ j)) -
          (n₁ : ℝ) * (∑ i : Fin n₀, g (X₀ i)) - (n₀ : ℝ) * (∑ j : Fin n₁, g (X₁ j)) +
          ((n₀ : ℝ) * (n₁ : ℝ)) * c := by
      simp_rw [hc_eq, Finset.sum_add_distrib, Finset.sum_sub_distrib, h1, h2, h3]
    rw [hexp]; field_simp [hn₀0, hn₁0]
  rw [uncensoredMmdUStat_def, uncensoredMmdUStat_def, hgroup hn₀ X₀, hgroup hn₁ X₁, hcross]
  ring

private lemma abs_group_centering_rem_le {m : ℕ} (W : Fin m → ℝ) (hW : ∀ i, 0 ≤ W i)
    (g : ℝ → ℝ) (Y : Fin m → ℝ) {B : ℝ} (_hB : 0 ≤ B) (hg : ∀ i, |g (Y i)| ≤ B)
    (hQ : ∑ i : Fin m, (W i) ^ 2 < (∑ i : Fin m, W i) ^ 2) :
    let S := ∑ i : Fin m, W i
    let Q := ∑ i : Fin m, (W i) ^ 2
    |(2 / (S * (S ^ 2 - Q))) * (∑ i : Fin m, W i * (S * W i - Q) * g (Y i))| ≤
      4 * B * Q / (S ^ 2 - Q) := by
  intro S Q
  have hQ_nn : 0 ≤ Q := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ hW i
  have hS_pos : 0 < S := lt_of_le_of_ne hS_nn fun hS0 ↦ by
    nlinarith [show Q < S ^ 2 from hQ]
  have hD_pos : 0 < S ^ 2 - Q := sub_pos.mpr hQ
  have hsum_abs : ∑ i : Fin m, |W i * (S * W i - Q) * g (Y i)| ≤ 2 * B * S * Q := by
    calc ∑ i : Fin m, |W i * (S * W i - Q) * g (Y i)|
        ≤ ∑ i : Fin m, W i * (S * W i + Q) * B := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [abs_mul, abs_mul, abs_of_nonneg (hW i)]
          have h1 : |S * W i - Q| ≤ S * W i + Q :=
            (abs_sub _ _).trans
              (by rw [abs_of_nonneg (mul_nonneg hS_pos.le (hW i)), abs_of_nonneg hQ_nn])
          exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (hW i)) (hg i) (abs_nonneg _)
            (mul_nonneg (hW i) (add_nonneg (mul_nonneg hS_pos.le (hW i)) hQ_nn))
      _ = 2 * B * S * Q := by
          have hexp : ∀ i : Fin m, W i * (S * W i + Q) * B =
              B * S * (W i) ^ 2 + B * Q * W i := fun i ↦ by ring
          simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
          change B * S * Q + B * Q * S = 2 * B * S * Q
          ring
  rw [abs_mul, abs_of_pos (div_pos zero_lt_two (mul_pos hS_pos hD_pos))]
  calc (2 / (S * (S ^ 2 - Q))) * |∑ i, W i * (S * W i - Q) * g (Y i)|
      ≤ (2 / (S * (S ^ 2 - Q))) * ∑ i, |W i * (S * W i - Q) * g (Y i)| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ (2 / (S * (S ^ 2 - Q))) * (2 * B * S * Q) :=
        mul_le_mul_of_nonneg_left hsum_abs (by positivity)
    _ = 4 * B * Q / (S ^ 2 - Q) := by field_simp [hS_pos.ne', hD_pos.ne']; ring

/-- **Asymptotic $O(\sum W_i^2)$ upper bound on the unequal-weight centering remainder**: whenever a
symmetric kernel `K` is bounded by `|K x y| ≤ B` and the off-diagonal weight denominators are
strictly positive,
$|\hat{\gamma}_{K^*}^2 - \hat{\gamma}_K^2| \le \frac{4 B Q_0}{S_0^2 - Q_0} +
\frac{4 B Q_1}{S_1^2 - Q_1}$,
which converges in probability to `0` as $\sum W_{0i}^2, \sum W_{1j}^2 \xrightarrow{\mathbb{P}} 0$
and $S_0, S_1 \xrightarrow{\mathbb{P}} P'(\tau) > 0$. -/
theorem abs_censoredMmdUStat_centeredKernel_sub_le {n₀ n₁ : ℕ} {K : ℝ → ℝ → ℝ}
    (hK : ∀ x y, K x y = K y x) (μ : Measure ℝ) [IsProbabilityMeasure μ] {B : ℝ} (hB : 0 ≤ B)
    (hK_bound : ∀ x y, |K x y| ≤ B) (hK_int : ∀ x, Integrable (fun z ↦ K x z) μ)
    (X₀ : Fin n₀ → ℝ) (δ₀ : Fin n₀ → Bool) (X₁ : Fin n₁ → ℝ) (δ₁ : Fin n₁ → Bool)
    (hD₀ : ∑ i : Fin n₀, (kmWeight X₀ δ₀ i) ^ 2 < (∑ i : Fin n₀, kmWeight X₀ δ₀ i) ^ 2)
    (hD₁ : ∑ j : Fin n₁, (kmWeight X₁ δ₁ j) ^ 2 < (∑ j : Fin n₁, kmWeight X₁ δ₁ j) ^ 2) :
    let W₀ := kmWeight X₀ δ₀
    let W₁ := kmWeight X₁ δ₁
    let S₀ := ∑ i : Fin n₀, W₀ i
    let S₁ := ∑ j : Fin n₁, W₁ j
    let Q₀ := ∑ i : Fin n₀, (W₀ i) ^ 2
    let Q₁ := ∑ j : Fin n₁, (W₁ j) ^ 2
    |censoredMmdUStat (centeredKernel K μ) X₀ δ₀ X₁ δ₁ - censoredMmdUStat K X₀ δ₀ X₁ δ₁| ≤
      4 * B * Q₀ / (S₀ ^ 2 - Q₀) + 4 * B * Q₁ / (S₁ ^ 2 - Q₁) := by
  intro W₀ W₁ S₀ S₁ Q₀ Q₁
  have hQ₀_nn : 0 ≤ Q₀ := Finset.sum_nonneg fun i _ ↦ sq_nonneg (W₀ i)
  have hQ₁_nn : 0 ≤ Q₁ := Finset.sum_nonneg fun j _ ↦ sq_nonneg (W₁ j)
  have hS₀_pos : 0 < S₀ := lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ kmWeight_nonneg _ _ i)
    fun hS ↦ by nlinarith [show Q₀ < S₀ ^ 2 from hD₀]
  have hS₁_pos : 0 < S₁ := lt_of_le_of_ne (Finset.sum_nonneg fun j _ ↦ kmWeight_nonneg _ _ j)
    fun hS ↦ by nlinarith [show Q₁ < S₁ ^ 2 from hD₁]
  rw [censoredMmdUStat_centeredKernel_sub_eq hK μ X₀ δ₀ X₁ δ₁ hS₀_pos.ne' hS₁_pos.ne'
    (sub_pos.mpr hD₀).ne' (sub_pos.mpr hD₁).ne']
  have hg_bd : ∀ x, |∫ z, K x z ∂μ| ≤ B := fun x ↦ by
    calc |∫ z, K x z ∂μ|
        ≤ ∫ z, |K x z| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ _z, B ∂μ := integral_mono (hK_int x).abs (integrable_const B) (fun z ↦ hK_bound x z)
      _ = B := by rw [integral_const, probReal_univ, one_smul]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · exact abs_group_centering_rem_le W₀ (kmWeight_nonneg X₀ δ₀) (fun x ↦ ∫ z, K x z ∂μ) X₀ hB
      (fun i ↦ hg_bd (X₀ i)) hD₀
  · exact abs_group_centering_rem_le W₁ (kmWeight_nonneg X₁ δ₁) (fun x ↦ ∫ z, K x z ∂μ) X₁ hB
      (fun j ↦ hg_bd (X₁ j)) hD₁

private lemma exp_one_ge_five_halves : (5 / 2 : ℝ) ≤ Real.exp 1 := by
  have h := Real.sum_le_exp_of_nonneg (x := (1 : ℝ)) zero_le_one 3
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
    Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
    Nat.factorial_two, Nat.cast_ofNat] at h
  linarith

private lemma laplacian_expMeasure_g_lo {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 10) :
    (9 / 20 : ℝ) ≤ ∫ z, laplacianKernel 1 x z ∂(expMeasure 1) := by
  have _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  have hint_l : Integrable (fun z ↦ laplacianKernel 1 x z) (expMeasure 1) :=
    Integrable.of_bound
      ((continuous_laplacianKernel 1).comp
        (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      1 (ae_of_all _ fun z ↦ by
        rw [Real.norm_of_nonneg (laplacianKernel_nonneg 1 x z)]
        exact laplacianKernel_le_one zero_le_one x z)
  have hint_exp :
      Integrable (fun z : ℝ ↦ Real.exp (-1 / 10 : ℝ) * Real.exp ((-1) * z)) (expMeasure 1) :=
    ((TauCeti.Probability.integrable_exp_mul_expMeasure_iff (r := 1) (t := -1) one_pos).mpr
      (by norm_num)).const_mul _
  have hae : ∀ᵐ z ∂(expMeasure 1),
      Real.exp (-1 / 10 : ℝ) * Real.exp ((-1) * z) ≤ laplacianKernel 1 x z := by
    filter_upwards [TauCeti.Probability.ae_pos_expMeasure 1] with z hz
    rw [← Real.exp_add, laplacianKernel_def, neg_one_mul]
    refine Real.exp_le_exp.mpr ?_
    have htri : |x - z| ≤ 1 / 10 + z := by
      calc |x - z| ≤ |x| + |z| := abs_sub x z
        _ = x + z := by rw [abs_of_nonneg hx0, abs_of_pos hz]
        _ ≤ 1 / 10 + z := by linarith
    linarith
  have hmgf : (∫ z : ℝ, Real.exp ((-1 : ℝ) * z) ∂(expMeasure 1)) = 1 / 2 := by
    have h := TauCeti.Probability.mgf_id_expMeasure (r := 1) (t := -1) one_pos (by norm_num)
    rw [ProbabilityTheory.mgf] at h
    simpa using h.trans (by norm_num)
  have hexp_ge : (9 / 10 : ℝ) ≤ Real.exp (-1 / 10 : ℝ) := by
    linarith [Real.add_one_le_exp (-1 / 10 : ℝ)]
  calc (9 / 20 : ℝ) = (9 / 10 : ℝ) * (1 / 2 : ℝ) := by norm_num
    _ ≤ Real.exp (-1 / 10 : ℝ) * (1 / 2 : ℝ) := mul_le_mul_of_nonneg_right hexp_ge (by norm_num)
    _ = Real.exp (-1 / 10 : ℝ) * ∫ z : ℝ, Real.exp ((-1 : ℝ) * z) ∂(expMeasure 1) := by rw [hmgf]
    _ = ∫ z, Real.exp (-1 / 10 : ℝ) * Real.exp ((-1) * z) ∂(expMeasure 1) :=
        (integral_const_mul _ _).symm
    _ ≤ ∫ z, laplacianKernel 1 x z ∂(expMeasure 1) := integral_mono_ae hint_exp hint_l hae

private lemma laplacian_expMeasure_g_hi {x : ℝ} (hx4 : 4 ≤ x) :
    (∫ z, laplacianKernel 1 x z ∂(expMeasure 1)) ≤ 8 / 25 := by
  have _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  let I2 : Set ℝ := Set.Ioi 2
  have hint_l : Integrable (fun z ↦ laplacianKernel 1 x z) (expMeasure 1) :=
    Integrable.of_bound
      ((continuous_laplacianKernel 1).comp
        (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      1 (ae_of_all _ fun z ↦ by
        rw [Real.norm_of_nonneg (laplacianKernel_nonneg 1 x z)]
        exact laplacianKernel_le_one zero_le_one x z)
  have hexp2_le : Real.exp (-2 : ℝ) ≤ 4 / 25 := by
    have h2 : (25 / 4 : ℝ) ≤ Real.exp 2 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith [exp_one_ge_five_halves]
    rw [Real.exp_neg]
    exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
  have hae_bd : ∀ᵐ z ∂(expMeasure 1),
      laplacianKernel 1 x z ≤ Real.exp (-2 : ℝ) + I2.indicator 1 z := by
    filter_upwards [TauCeti.Probability.ae_pos_expMeasure 1] with z hz
    by_cases hz2 : 2 < z
    · rw [Set.indicator_of_mem hz2, Pi.one_apply]
      linarith [laplacianKernel_le_one zero_le_one x z, Real.exp_pos (-2 : ℝ)]
    · rw [Set.indicator_of_notMem hz2, add_zero, laplacianKernel_def]
      refine Real.exp_le_exp.mpr ?_
      have hdist : 2 ≤ |x - z| := by
        rw [abs_of_nonneg (by linarith)]; linarith
      linarith
  have hint_ind : Integrable (I2.indicator (1 : ℝ → ℝ)) (expMeasure 1) :=
    (integrable_const (1 : ℝ)).indicator measurableSet_Ioi
  have hint_rhs :
      Integrable (fun z ↦ Real.exp (-2 : ℝ) + I2.indicator (1 : ℝ → ℝ) z) (expMeasure 1) :=
    (integrable_const _).add hint_ind
  have hmeas_I2 : (expMeasure 1).real I2 = Real.exp (-2 : ℝ) := by
    rw [TauCeti.Probability.measureReal_Ioi_expMeasure one_pos 2, ite_eq_left (by norm_num)]
    norm_num
  calc (∫ z, laplacianKernel 1 x z ∂(expMeasure 1))
      ≤ ∫ z, (Real.exp (-2 : ℝ) + I2.indicator (1 : ℝ → ℝ) z) ∂(expMeasure 1) :=
        integral_mono_ae hint_l hint_rhs hae_bd
    _ = Real.exp (-2 : ℝ) + (expMeasure 1).real I2 := by
        rw [integral_add (integrable_const _) hint_ind,
          integral_const, probReal_univ, one_smul, integral_indicator_one measurableSet_Ioi]
    _ = 2 * Real.exp (-2 : ℝ) := by rw [hmeas_I2]; ring
    _ ≤ 2 * (4 / 25 : ℝ) := by linarith
    _ = 8 / 25 := by norm_num

private lemma expMeasure_one_Ioo_pos {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    0 < expMeasure 1 (Set.Ioo a b) := by
  have _ := isProbabilityMeasure_expMeasure one_pos
  have hIoc : expMeasure 1 (Set.Ioc a b) = expMeasure 1 (Set.Ioo a b) := by
    rw [← Set.Ioo_union_right hab,
      measure_union (Set.disjoint_singleton_right.mpr fun (h : b ∈ Set.Ioo a b) ↦ h.2.ne rfl)
        (measurableSet_singleton b), measure_singleton, add_zero]
  have hreal : 0 < (expMeasure 1).real (Set.Ioc a b) := by
    have hdisj : Disjoint (Set.Iic a) (Set.Ioc a b) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.1.not_ge h1
    have hunion : (expMeasure 1).real (Set.Iic a) + (expMeasure 1).real (Set.Ioc a b) =
        (expMeasure 1).real (Set.Iic b) := by
      rw [← measureReal_union hdisj measurableSet_Ioc, Set.Iic_union_Ioc_eq_Iic hab.le]
    have hc_a : (expMeasure 1).real (Set.Iic a) = 1 - Real.exp (-a) := by
      rw [← cdf_eq_real, cdf_expMeasure_eq one_pos a, ite_eq_left ha, one_mul]
    have hc_b : (expMeasure 1).real (Set.Iic b) = 1 - Real.exp (-b) := by
      rw [← cdf_eq_real, cdf_expMeasure_eq one_pos b, ite_eq_left (ha.trans hab.le), one_mul]
    linarith [Real.exp_lt_exp.mpr (neg_lt_neg hab)]
  rw [← hIoc]
  exact pos_iff_ne_zero.mpr fun h0 ↦ hreal.ne' (by rw [measureReal_def, h0, ENNReal.toReal_zero])

/-- **Continuous-law finite-sample centering discrepancy witness**:
under i.i.d. unit-exponential lifetimes and censoring ($P_0 = P_1 = Q_0 = Q_1 = \mathrm{Exp}(1)$)
with $n_0 = n_1 = 3$ and characteristic kernel $K = \mathrm{laplacianKernel}\ 1$, the event where
the centered normalized MMD $U$-statistic `censoredMmdUStat (centeredKernel K μ)` differs from
`censoredMmdUStat K` has strictly positive probability. -/
theorem exists_continuous_posProb_fin3_censoredMmdUStat_centeredKernel_ne :
    let P : Measure ℝ := expMeasure 1
    let Ω₀ := (Fin 3 → ℝ × ℝ) × (Fin 3 → ℝ × ℝ)
    let μ : Measure Ω₀ :=
      (Measure.pi fun _ : Fin 3 ↦ P.prod P).prod (Measure.pi fun _ : Fin 3 ↦ P.prod P)
    let K := laplacianKernel 1
    let P'' := censoredCondMeasure P P
    0 < μ.real {ω : Ω₀ |
      censoredMmdUStat (centeredKernel K P'')
          (fun i ↦ censoredTime (fun (r : Ω₀) ↦ (r.1 i).1) (fun (r : Ω₀) ↦ (r.1 i).2) ω)
          (fun i ↦ eventIndicator (fun (r : Ω₀) ↦ (r.1 i).1) (fun (r : Ω₀) ↦ (r.1 i).2) ω)
          (fun j ↦ censoredTime (fun (r : Ω₀) ↦ (r.2 j).1) (fun (r : Ω₀) ↦ (r.2 j).2) ω)
          (fun j ↦ eventIndicator (fun (r : Ω₀) ↦ (r.2 j).1) (fun (r : Ω₀) ↦ (r.2 j).2) ω) ≠
        censoredMmdUStat K
          (fun i ↦ censoredTime (fun (r : Ω₀) ↦ (r.1 i).1) (fun (r : Ω₀) ↦ (r.1 i).2) ω)
          (fun i ↦ eventIndicator (fun (r : Ω₀) ↦ (r.1 i).1) (fun (r : Ω₀) ↦ (r.1 i).2) ω)
          (fun j ↦ censoredTime (fun (r : Ω₀) ↦ (r.2 j).1) (fun (r : Ω₀) ↦ (r.2 j).2) ω)
          (fun j ↦ eventIndicator (fun (r : Ω₀) ↦ (r.2 j).1) (fun (r : Ω₀) ↦ (r.2 j).2) ω)} := by
  intro P Ω₀ μ K P''
  have _ : IsProbabilityMeasure P := isProbabilityMeasure_expMeasure one_pos
  have _ : IsProbabilityMeasure (P.prod P) := inferInstance
  have _ : IsProbabilityMeasure (Measure.pi fun _ : Fin 3 ↦ P.prod P) := inferInstance
  have _ : IsProbabilityMeasure μ := inferInstance
  have hP''_eq : P'' = P := by
    have hpos_univ : posObsSet P P = Set.univ := by
      ext x
      simp only [mem_posObsSet_iff, Set.mem_univ, iff_true, and_self]
      exact survivalFun_expMeasure_pos one_pos x
    rw [show P'' = censoredCondMeasure P P by rfl, censoredCondMeasure_def, hpos_univ,
      ProbabilityTheory.cond_univ]
  have hE₀ : ∀ (x₀ : Fin 3 → ℝ × ℝ) (x₁ : Fin 3 → ℝ × ℝ),
      (x₀ 0).1 ∈ Set.Ioo (0 : ℝ) (1 / 10) → (x₀ 0).2 ∈ Set.Ioo (1 / 10 : ℝ) (1 / 5) →
      (x₀ 1).1 ∈ Set.Ioo (2 : ℝ) 3 → (x₀ 1).2 ∈ Set.Ioo (1 : ℝ) 2 →
      (x₀ 2).1 ∈ Set.Ioo (4 : ℝ) 5 → (x₀ 2).2 ∈ Set.Ioo (5 : ℝ) 6 →
      (x₁ 0).1 ∈ Set.Ioo (0 : ℝ) 1 → (x₁ 0).2 ∈ Set.Ioo (1 : ℝ) 2 →
      (x₁ 1).1 ∈ Set.Ioo (2 : ℝ) 3 → (x₁ 1).2 ∈ Set.Ioo (3 : ℝ) 4 →
      (x₁ 2).1 ∈ Set.Ioo (4 : ℝ) 5 → (x₁ 2).2 ∈ Set.Ioo (5 : ℝ) 6 →
      censoredMmdUStat (centeredKernel K P'')
          (fun i ↦ min (x₀ i).1 (x₀ i).2) (fun i ↦ decide ((x₀ i).1 ≤ (x₀ i).2))
          (fun j ↦ min (x₁ j).1 (x₁ j).2) (fun j ↦ decide ((x₁ j).1 ≤ (x₁ j).2)) ≠
        censoredMmdUStat K
          (fun i ↦ min (x₀ i).1 (x₀ i).2) (fun i ↦ decide ((x₀ i).1 ≤ (x₀ i).2))
          (fun j ↦ min (x₁ j).1 (x₁ j).2) (fun j ↦ decide ((x₁ j).1 ≤ (x₁ j).2)) := by
    intro x₀ x₁ hx0a hx0b hx1a hx1b hx2a hx2b hy0a hy0b hy1a hy1b hy2a hy2b
    let X₀ : Fin 3 → ℝ := fun i ↦ min (x₀ i).1 (x₀ i).2
    let δ₀ : Fin 3 → Bool := fun i ↦ decide ((x₀ i).1 ≤ (x₀ i).2)
    let X₁ : Fin 3 → ℝ := fun j ↦ min (x₁ j).1 (x₁ j).2
    let δ₁ : Fin 3 → Bool := fun j ↦ decide ((x₁ j).1 ≤ (x₁ j).2)
    have hX₀_0 : X₀ 0 = (x₀ 0).1 := min_eq_left (by linarith [hx0a.2, hx0b.1])
    have hX₀_1 : X₀ 1 = (x₀ 1).2 := min_eq_right (by linarith [hx1a.1, hx1b.2])
    have hX₀_2 : X₀ 2 = (x₀ 2).1 := min_eq_left (by linarith [hx2a.2, hx2b.1])
    have hδ₀_0 : δ₀ 0 = true := decide_eq_true (by linarith [hx0a.2, hx0b.1])
    have hδ₀_1 : δ₀ 1 = false := decide_eq_false (by linarith [hx1a.1, hx1b.2])
    have hδ₀_2 : δ₀ 2 = true := decide_eq_true (by linarith [hx2a.2, hx2b.1])
    have hX₁_0 : X₁ 0 = (x₁ 0).1 := min_eq_left (by linarith [hy0a.2, hy0b.1])
    have hX₁_1 : X₁ 1 = (x₁ 1).1 := min_eq_left (by linarith [hy1a.2, hy1b.1])
    have hX₁_2 : X₁ 2 = (x₁ 2).1 := min_eq_left (by linarith [hy2a.2, hy2b.1])
    have hδ₁_0 : δ₁ 0 = true := decide_eq_true (by linarith [hy0a.2, hy0b.1])
    have hδ₁_1 : δ₁ 1 = true := decide_eq_true (by linarith [hy1a.2, hy1b.1])
    have hδ₁_2 : δ₁ 2 = true := decide_eq_true (by linarith [hy2a.2, hy2b.1])
    have hX₀_sm : StrictMono X₀ := Fin.strictMono_iff_lt_succ.mpr fun i ↦ by
      fin_cases i <;> dsimp
      · rw [hX₀_0, hX₀_1]; linarith [hx0a.2, hx1b.1]
      · rw [hX₀_1, hX₀_2]; linarith [hx1b.2, hx2a.1]
    have hW₀_0 : kmWeight X₀ δ₀ 0 = 1 / 3 := by
      rw [kmWeight_eq_stute_prod_of_strictMono hX₀_sm δ₀ 0, ite_eq_left hδ₀_0,
        show (Finset.univ.filter fun j : Fin 3 ↦ j < 0) = ∅ by decide, Finset.prod_empty]
      norm_num
    have hW₀_1 : kmWeight X₀ δ₀ 1 = 0 := kmWeight_of_eq_false hδ₀_1
    have hW₀_2 : kmWeight X₀ δ₀ 2 = 2 / 3 := by
      rw [kmWeight_eq_stute_prod_of_strictMono hX₀_sm δ₀ 2, ite_eq_left hδ₀_2,
        show (Finset.univ.filter fun j : Fin 3 ↦ j < 2) = {0, 1} by decide,
        Finset.prod_pair (by decide)]
      simp [hδ₀_0, hδ₀_1]; norm_num
    have hδ₁_true : δ₁ = fun _ ↦ true := by ext k; fin_cases k <;> assumption
    have hW₁_eq : ∀ j : Fin 3, kmWeight X₁ δ₁ j = 1 / 3 := fun j ↦ by
      rw [hδ₁_true, kmWeight_true, Fintype.card_fin]; norm_num
    have hS₀ : ∑ i : Fin 3, kmWeight X₀ δ₀ i = 1 := by
      rw [Fin.sum_univ_three, hW₀_0, hW₀_1, hW₀_2]; norm_num
    have hQ₀ : ∑ i : Fin 3, (kmWeight X₀ δ₀ i) ^ 2 = 5 / 9 := by
      rw [Fin.sum_univ_three, hW₀_0, hW₀_1, hW₀_2]; norm_num
    have hS₁ : ∑ j : Fin 3, kmWeight X₁ δ₁ j = 1 := by
      simp_rw [hW₁_eq, Fin.sum_univ_three]; norm_num
    have hQ₁ : ∑ j : Fin 3, (kmWeight X₁ δ₁ j) ^ 2 = 1 / 3 := by
      simp_rw [hW₁_eq, Fin.sum_univ_three]; norm_num
    have hsub := censoredMmdUStat_centeredKernel_sub_eq (laplacianKernel_symm 1) P'' X₀ δ₀ X₁ δ₁
      (by rw [hS₀]; norm_num) (by rw [hS₁]; norm_num)
      (by rw [hS₀, hQ₀]; norm_num) (by rw [hS₁, hQ₁]; norm_num)
    dsimp only at hsub
    have hrem1 : (∑ j : Fin 3, kmWeight X₁ δ₁ j *
        ((∑ k, kmWeight X₁ δ₁ k) * kmWeight X₁ δ₁ j - ∑ k, (kmWeight X₁ δ₁ k) ^ 2) *
          ∫ z, laplacianKernel 1 (X₁ j) z ∂P'') = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [hS₁, hQ₁, hW₁_eq j]; ring
    have hrem0 : (∑ i : Fin 3, kmWeight X₀ δ₀ i *
        ((∑ k, kmWeight X₀ δ₀ k) * kmWeight X₀ δ₀ i - ∑ k, (kmWeight X₀ δ₀ k) ^ 2) *
          ∫ z, laplacianKernel 1 (X₀ i) z ∂P'') =
        (2 / 27 : ℝ) * ((∫ z, laplacianKernel 1 (X₀ 2) z ∂P'') -
          ∫ z, laplacianKernel 1 (X₀ 0) z ∂P'') := by
      rw [Fin.sum_univ_three, hS₀, hQ₀, hW₀_0, hW₀_1, hW₀_2]; ring
    rw [hrem1, mul_zero, add_zero, hrem0, hS₀, hQ₀] at hsub
    have hlo : (9 / 20 : ℝ) ≤ ∫ z, laplacianKernel 1 (X₀ 0) z ∂P'' := by
      rw [hP''_eq, hX₀_0]; exact laplacian_expMeasure_g_lo hx0a.1.le hx0a.2.le
    have hhi : (∫ z, laplacianKernel 1 (X₀ 2) z ∂P'') ≤ 8 / 25 := by
      rw [hP''_eq, hX₀_2]; exact laplacian_expMeasure_g_hi (by linarith [hx2a.1])
    intro heq
    have heq' : censoredMmdUStat (centeredKernel (laplacianKernel 1) P'') X₀ δ₀ X₁ δ₁ -
        censoredMmdUStat (laplacianKernel 1) X₀ δ₀ X₁ δ₁ = 0 := sub_eq_zero.mpr heq
    rw [heq'] at hsub
    linarith
  have hrect : ∀ {a b c d : ℝ}, 0 ≤ a → a < b → 0 ≤ c → c < d →
      0 < (P.prod P) (Set.Ioo a b ×ˢ Set.Ioo c d) := fun ha hab hc hcd ↦ by
    rw [Measure.prod_prod]
    exact ENNReal.mul_pos (expMeasure_one_Ioo_pos ha hab).ne' (expMeasure_one_Ioo_pos hc hcd).ne'
  let T₀ : Fin 3 → Set (ℝ × ℝ) := ![
    Set.Ioo (0 : ℝ) (1 / 10) ×ˢ Set.Ioo (1 / 10) (1 / 5),
    Set.Ioo (2 : ℝ) 3 ×ˢ Set.Ioo 1 2,
    Set.Ioo (4 : ℝ) 5 ×ˢ Set.Ioo 5 6]
  let T₁ : Fin 3 → Set (ℝ × ℝ) := ![
    Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo 1 2,
    Set.Ioo (2 : ℝ) 3 ×ˢ Set.Ioo 3 4,
    Set.Ioo (4 : ℝ) 5 ×ˢ Set.Ioo 5 6]
  let S₀ : Set (Fin 3 → ℝ × ℝ) := Set.univ.pi T₀
  let S₁ : Set (Fin 3 → ℝ × ℝ) := Set.univ.pi T₁
  have hS₀_pos : 0 < (Measure.pi fun _ : Fin 3 ↦ P.prod P) S₀ := by
    rw [Measure.pi_pi, Fin.prod_univ_three]
    simp only [T₀, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    exact ENNReal.mul_pos (ENNReal.mul_pos
      (hrect le_rfl (by norm_num) (by norm_num) (by norm_num)).ne'
      (hrect (by norm_num) (by norm_num) (by norm_num) (by norm_num)).ne').ne'
      (hrect (by norm_num) (by norm_num) (by norm_num) (by norm_num)).ne'
  have hS₁_pos : 0 < (Measure.pi fun _ : Fin 3 ↦ P.prod P) S₁ := by
    rw [Measure.pi_pi, Fin.prod_univ_three]
    simp only [T₁, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    exact ENNReal.mul_pos (ENNReal.mul_pos
      (hrect le_rfl one_pos (by norm_num) (by norm_num)).ne'
      (hrect (by norm_num) (by norm_num) (by norm_num) (by norm_num)).ne').ne'
      (hrect (by norm_num) (by norm_num) (by norm_num) (by norm_num)).ne'
  have hsub : S₀ ×ˢ S₁ ⊆ {ω : Ω₀ |
      censoredMmdUStat (centeredKernel K P'')
          (fun i ↦ censoredTime (fun (r : Ω₀) ↦ (r.1 i).1) (fun (r : Ω₀) ↦ (r.1 i).2) ω)
          (fun i ↦ eventIndicator (fun (r : Ω₀) ↦ (r.1 i).1) (fun (r : Ω₀) ↦ (r.1 i).2) ω)
          (fun j ↦ censoredTime (fun (r : Ω₀) ↦ (r.2 j).1) (fun (r : Ω₀) ↦ (r.2 j).2) ω)
          (fun j ↦ eventIndicator (fun (r : Ω₀) ↦ (r.2 j).1) (fun (r : Ω₀) ↦ (r.2 j).2) ω) ≠
        censoredMmdUStat K
          (fun i ↦ censoredTime (fun (r : Ω₀) ↦ (r.1 i).1) (fun (r : Ω₀) ↦ (r.1 i).2) ω)
          (fun i ↦ eventIndicator (fun (r : Ω₀) ↦ (r.1 i).1) (fun (r : Ω₀) ↦ (r.1 i).2) ω)
          (fun j ↦ censoredTime (fun (r : Ω₀) ↦ (r.2 j).1) (fun (r : Ω₀) ↦ (r.2 j).2) ω)
          (fun j ↦ eventIndicator (fun (r : Ω₀) ↦ (r.2 j).1) (fun (r : Ω₀) ↦ (r.2 j).2) ω)} := by
    rintro ⟨x₀, x₁⟩ ⟨hx₀, hx₁⟩
    have hx₀0 := hx₀ 0 (Set.mem_univ 0)
    have hx₀1 := hx₀ 1 (Set.mem_univ 1)
    have hx₀2 := hx₀ 2 (Set.mem_univ 2)
    have hx₁0 := hx₁ 0 (Set.mem_univ 0)
    have hx₁1 := hx₁ 1 (Set.mem_univ 1)
    have hx₁2 := hx₁ 2 (Set.mem_univ 2)
    simp only [censoredTime_apply, eventIndicator_apply]
    exact hE₀ x₀ x₁ hx₀0.1 hx₀0.2 hx₀1.1 hx₀1.2 hx₀2.1 hx₀2.2
      hx₁0.1 hx₁0.2 hx₁1.1 hx₁1.2 hx₁2.1 hx₁2.2
  rw [measureReal_def, ENNReal.toReal_pos_iff]
  refine ⟨lt_of_lt_of_le ?_ (measure_mono hsub), measure_lt_top _ _⟩
  rw [Measure.prod_prod]
  exact ENNReal.mul_pos hS₀_pos.ne' hS₁_pos.ne'

end CenteredKernel

end Papers.arxiv_1901_00833
