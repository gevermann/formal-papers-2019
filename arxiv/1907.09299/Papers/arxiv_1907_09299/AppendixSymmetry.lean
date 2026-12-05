module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomonori Fukushima, Ryo Ikehata, Hironori
   Michihisa, "Thresholds for low regularity solutions to wave equations with structural
   damping", arXiv:1907.09299, https://arxiv.org/abs/1907.09299, DOI:
   https://doi.org/10.1016/j.jmaa.2020.124669. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1907_09299.AppendixBounds

import Mathlib.Analysis.Fourier.RiemannLebesgueLemma

/-!
# Radial Symmetry and Riemann–Lebesgue Lemmas on Closed Unit Balls

Odd-monomial reflection symmetry, mixed- and diagonal-coordinate isotropy on closed unit balls,
and the radial Riemann–Lebesgue oscillatory lower bounds used in the low-frequency analysis of
`main.tex` (`arXiv:1907.09299`).

## Main declarations

* `integral_closedBall_prod_pow_radial_eq_zero`,
  `integral_closedBall_coord_mul_coord_radial_eq_zero`,
  `integral_closedBall_sq_coord_radial_eq`: coordinate symmetry and diagonal isotropy for radial
  weights on $\overline{B}(0, R)$ and $\overline{B}(0, 1)$.
* `tendsto_integral_closedBall_radial_mul_cos`,
  `eventually_integral_closedBall_radial_mul_sin_sq_ge`,
  `eventually_integral_closedBall_radial_mul_cos_sq_ge`: radial Riemann–Lebesgue decay and
  eventual $\frac{1}{4}$-mass lower bounds for $\sin^2(R\|\eta\|)$ and $\cos^2(R\|\eta\|)$.

## Source correspondence

* `main.tex` (`arXiv:1907.09299v1`), Section 5 (proofs of
  Theorems 4.4 and 4.5).

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal FourierTransform Real

namespace Papers.arxiv_1907_09299

section SymmetryAndRiemannLebesgue

private lemma nontrivial_euclideanSpace {n : ℕ} (hn : 1 ≤ n) :
    Nontrivial (EuclideanSpace ℝ (Fin n)) :=
  Module.nontrivial_of_finrank_pos (R := ℝ) (M := EuclideanSpace ℝ (Fin n))
    (by simp only [finrank_euclideanSpace, Fintype.card_fin]; exact hn)

private def coordNegEquiv (n : ℕ) (i : Fin n) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearIsometryEquiv.piLpCongrRight 2 (𝕜 := ℝ) fun k ↦
    if k = i then
      { toFun x := -x, invFun x := -x, left_inv := neg_neg, right_inv := neg_neg,
        map_add' := neg_add, map_smul' c x := by simp, norm_map' := norm_neg }
    else LinearIsometryEquiv.refl ℝ ℝ

private lemma coordNegEquiv_apply {n : ℕ} (i : Fin n) (ξ : EuclideanSpace ℝ (Fin n)) (k : Fin n) :
    coordNegEquiv n i ξ k = if k = i then -ξ i else ξ k := by
  dsimp only [coordNegEquiv]
  rw [LinearIsometryEquiv.piLpCongrRight_apply]
  change (if k = i then _ else LinearIsometryEquiv.refl ℝ ℝ) (ξ k) = _
  split_ifs with h <;> [subst h; skip] <;> rfl

private lemma setIntegral_closedBall_eq_zero_of_coordNeg {n : ℕ} (i : Fin n) (R : ℝ)
    {F : EuclideanSpace ℝ (Fin n) → ℝ} (hodd : ∀ ξ, F (coordNegEquiv n i ξ) = -F ξ) :
    ∫ ξ in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R, F ξ = 0 := by
  let T := coordNegEquiv n i
  have hpre : T ⁻¹' Metric.closedBall 0 R = Metric.closedBall 0 R := by
    ext ξ
    exact mem_closedBall_zero_iff.trans (by rw [T.norm_map]; exact mem_closedBall_zero_iff.symm)
  have hcomp : ∫ ξ in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R, F (T ξ) =
      ∫ ξ in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R, F ξ := by
    have h1 := T.measurePreserving.setIntegral_preimage_emb
      T.toMeasurableEquiv.measurableEmbedding F (Metric.closedBall 0 R)
    change ∫ ξ in T ⁻¹' Metric.closedBall 0 R, F (T ξ) = _ at h1
    rw [hpre] at h1
    exact h1
  have hid : (fun ξ ↦ F (T ξ)) = fun ξ ↦ -F ξ := funext hodd
  rw [hid, integral_neg] at hcomp; linarith

/-- Odd-degree monomial radial symmetry on closed balls: if some coordinate exponent $\alpha_i$
is odd, then $\int_{\overline{B}(0, R)} (\prod_k \xi_k^{\alpha_k})\, g(\|\xi\|)\, d\xi = 0$. -/
theorem integral_closedBall_prod_pow_radial_eq_zero {n : ℕ} {α : Fin n → ℕ} {i : Fin n}
    (hodd : Odd (α i)) (R : ℝ) (g : ℝ → ℝ) :
    ∫ ξ in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R,
      (∏ k, ξ k ^ α k) * g ‖ξ‖ = 0 := by
  refine setIntegral_closedBall_eq_zero_of_coordNeg i R fun ξ ↦ ?_
  rw [(coordNegEquiv n i).norm_map ξ]
  have hprod : ∏ k, (coordNegEquiv n i ξ) k ^ α k = -∏ k, ξ k ^ α k := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), coordNegEquiv_apply i ξ i]
    simp only [↓reduceIte, hodd.neg_pow, neg_mul]
    congr 2
    exact Finset.prod_congr rfl fun k hk ↦ by
      rw [coordNegEquiv_apply i ξ k, ite_eq_right (fun h ↦ absurd h (Finset.ne_of_mem_erase hk))]
  rw [hprod, neg_mul]

/-- Mixed-coordinate radial orthogonality on the closed unit ball: for $i \ne j$,
$\int_{\overline{B}(0, 1)} \xi_i \xi_j g(\|\xi\|)\, d\xi = 0$. -/
theorem integral_closedBall_coord_mul_coord_radial_eq_zero {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (g : ℝ → ℝ) :
    ∫ ξ in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, ξ i * ξ j * g ‖ξ‖ = 0 := by
  refine setIntegral_closedBall_eq_zero_of_coordNeg i 1 fun ξ ↦ ?_
  rw [(coordNegEquiv n i).norm_map ξ, coordNegEquiv_apply i ξ i, coordNegEquiv_apply i ξ j]
  simp only [↓reduceIte, hij.symm]; ring

private lemma addHaar_coord_hyperplane_eq_zero {n : ℕ} (j : Fin n) :
    volume {ξ : EuclideanSpace ℝ (Fin n) | ξ j = 0} = 0 := by
  let H : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
    LinearMap.ker ((PiLp.proj 2 (fun _ : Fin n ↦ ℝ) j :
      EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ)
  have hne : H ≠ ⊤ := fun htop ↦ by
    have hmem : EuclideanSpace.single j (1 : ℝ) ∈ H := htop ▸ Submodule.mem_top
    simp [H] at hmem
  have hset : (H : Set (EuclideanSpace ℝ (Fin n))) = {ξ | ξ j = 0} := by ext ξ; rfl
  rw [← hset]; exact Measure.addHaar_submodule volume H hne

/-- Diagonal coordinate isotropy on the closed unit ball: for $n \ge 1$, $j \in \mathrm{Fin}\,n$,
and $g$ with $\|\xi\|^2 |g(\|\xi\|)| \in L^1(\overline{B}(0, 1))$,
$\int_{\overline{B}(0, 1)} \xi_j^2 g(\|\xi\|)\, d\xi =
\frac{1}{n} \int_{\overline{B}(0, 1)} \|\xi\|^2 g(\|\xi\|)\, d\xi$. -/
theorem integral_closedBall_sq_coord_radial_eq {n : ℕ} (hn : 1 ≤ n) (j : Fin n) (g : ℝ → ℝ)
    (hg : IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ‖ξ‖ ^ 2 * |g ‖ξ‖|)
      (Metric.closedBall 0 1) volume) :
    ∫ ξ in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, ξ j ^ 2 * g ‖ξ‖ =
      (n : ℝ)⁻¹ * ∫ ξ in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
        ‖ξ‖ ^ 2 * g ‖ξ‖ := by
  let E := EuclideanSpace ℝ (Fin n)
  let B : Set E := Metric.closedBall 0 1
  by_cases hasm : AEStronglyMeasurable (fun ξ : E ↦ ‖ξ‖ ^ 2 * g ‖ξ‖) (volume.restrict B)
  · have hnt : Nontrivial E := nontrivial_euclideanSpace hn
    have hae0 : ∀ᵐ ξ ∂(volume.restrict B), ξ ≠ 0 :=
      ae_restrict_of_ae (compl_mem_ae_iff.2 (measure_singleton 0))
    have hint_k : ∀ k : Fin n, IntegrableOn (fun ξ : E ↦ ξ k ^ 2 * g ‖ξ‖) B volume := fun k ↦ by
      have hasm_k : AEStronglyMeasurable (fun ξ : E ↦ ξ k ^ 2 * g ‖ξ‖) (volume.restrict B) := by
        have hfac : Measurable (fun ξ : E ↦ ξ k ^ 2 / ‖ξ‖ ^ 2) :=
          ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) k).measurable.pow_const 2).div
            (continuous_norm.measurable.pow_const 2)
        refine (hfac.aestronglyMeasurable.mul hasm).congr ?_
        filter_upwards [hae0] with ξ hξ0
        dsimp only [Pi.mul_apply]; field_simp [pow_ne_zero 2 (norm_ne_zero_iff.2 hξ0)]
      refine hg.mono' hasm_k (.of_forall fun ξ ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), ← sq_abs (ξ k)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _)
        (PiLp.norm_apply_le ξ k) 2) (abs_nonneg _)
    have hswap : ∀ k : Fin n, ∫ ξ in B, ξ k ^ 2 * g ‖ξ‖ = ∫ ξ in B, ξ j ^ 2 * g ‖ξ‖ :=
      fun k ↦ by
        let S : E ≃ₗᵢ[ℝ] E := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap j k)
        have hpre : S ⁻¹' B = B := by ext ξ; simp [B]
        have h1 := S.measurePreserving.setIntegral_preimage_emb
          S.toMeasurableEquiv.measurableEmbedding (fun ξ : E ↦ ξ j ^ 2 * g ‖ξ‖) B
        rw [hpre] at h1; rw [← h1]
        refine setIntegral_congr_fun measurableSet_closedBall fun ξ _ ↦ ?_
        have hS_apply : (S ξ) j = ξ k := by
          change ξ ((Equiv.swap j k).symm j) = ξ k; rw [Equiv.symm_swap, Equiv.swap_apply_left]
        rw [S.norm_map ξ, hS_apply]
    have hsum : (n : ℝ) * ∫ ξ in B, ξ j ^ 2 * g ‖ξ‖ = ∫ ξ in B, ‖ξ‖ ^ 2 * g ‖ξ‖ := by
      calc
        (n : ℝ) * ∫ ξ in B, ξ j ^ 2 * g ‖ξ‖
            = ∑ k : Fin n, ∫ ξ in B, ξ k ^ 2 * g ‖ξ‖ := by
              simp only [hswap, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = ∫ ξ in B, ∑ k : Fin n, ξ k ^ 2 * g ‖ξ‖ :=
            (integral_finsetSum Finset.univ fun k _ ↦ hint_k k).symm
        _ = ∫ ξ in B, ‖ξ‖ ^ 2 * g ‖ξ‖ := setIntegral_congr_fun measurableSet_closedBall
            fun ξ _ ↦ by rw [← Finset.sum_mul, EuclideanSpace.real_norm_sq_eq]
    exact (eq_inv_mul_iff_mul_eq₀ (Nat.cast_ne_zero.2 (by omega))).2 hsum
  · have hnot1 : ¬ IntegrableOn (fun ξ : E ↦ ξ j ^ 2 * g ‖ξ‖) B volume := by
      intro hint; apply hasm
      have hae_j : ∀ᵐ ξ ∂(volume.restrict B), ξ j ≠ 0 :=
        ae_restrict_of_ae (compl_mem_ae_iff.2 (addHaar_coord_hyperplane_eq_zero j))
      have hratio : Measurable (fun ξ : E ↦ ‖ξ‖ ^ 2 / ξ j ^ 2) :=
        (continuous_norm.measurable.pow_const 2).div
          ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) j).measurable.pow_const 2)
      refine (hratio.aestronglyMeasurable.mul hint.aestronglyMeasurable).congr ?_
      filter_upwards [hae_j] with ξ hξj
      dsimp only [Pi.mul_apply]; field_simp [pow_ne_zero 2 hξj]
    rw [integral_undef hnot1, integral_undef (fun h ↦ hasm h.aestronglyMeasurable), mul_zero]

/-- **Radial Riemann–Lebesgue lemma**: for $n \ge 1$ and $f : \mathbb{R} \to \mathbb{R}$ with
$\xi \mapsto f(\|\xi\|)$ integrable on $\overline{B}(0, 1)$,
$\int_{\overline{B}(0, 1)} f(\|\xi\|) \cos(R \|\xi\|)\, d\xi \to 0$ as $R \to \infty$. -/
theorem tendsto_integral_closedBall_radial_mul_cos {n : ℕ} (hn : 1 ≤ n) (f : ℝ → ℝ)
    (hf : IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin n) ↦ f ‖ξ‖)
      (Metric.closedBall 0 1) volume) :
    Tendsto
      (fun R : ℝ ↦ ∫ ξ in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
        f ‖ξ‖ * Real.cos (R * ‖ξ‖))
      atTop (𝓝 0) := by
  let h : ℝ → ℂ := (Set.Ioo (0 : ℝ) 1).indicator fun r ↦ ((r ^ (n - 1) * f r : ℝ) : ℂ)
  have hh_int : Integrable h volume := by
    rw [integrable_indicator_iff measurableSet_Ioo]
    exact ((integrableOn_closedBall_radial_iff hn 1 f).1 hf).ofReal
  have hfourier : Tendsto (fun R : ℝ ↦ (𝓕 h (R / (2 * Real.pi))).re) atTop (𝓝 0) :=
    (Complex.reCLM.continuous.tendsto 0).comp ((Real.zero_at_infty_fourier h).comp
      (atTop_le_cocompact.trans' (Tendsto.atTop_div_const (by positivity) tendsto_id)))
  have hω_eq : ∀ R : ℝ,
      ∫ ξ in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, f ‖ξ‖ * Real.cos (R * ‖ξ‖) =
        (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.real Set.univ *
          (𝓕 h (R / (2 * Real.pi))).re := fun R ↦ by
    rw [setIntegral_closedBall_radial hn 1 (fun r ↦ f r * Real.cos (R * r))]
    congr 1
    have hre_int : Integrable (fun r : ℝ ↦
        Complex.exp (-2 * Real.pi * (r : ℂ) * (R / (2 * Real.pi)) * Complex.I) * h r) volume := by
      refine hh_int.bdd_mul (c := 1) (by fun_prop) (.of_forall fun r ↦ ?_)
      rw [show (-2 * Real.pi * (r : ℂ) * (R / (2 * Real.pi)) * Complex.I : ℂ) =
        ((-2 * Real.pi * r * (R / (2 * Real.pi)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    have hrew : (𝓕 h (R / (2 * Real.pi))).re = (∫ r : ℝ,
        Complex.exp (-2 * Real.pi * (r : ℂ) * (R / (2 * Real.pi)) * Complex.I) * h r).re := by
      rw [Real.fourier_eq']; congr 2; ext r
      rw [smul_eq_mul, RCLike.inner_apply, conj_trivial]; congr 2; push_cast; ring
    have hire := integral_re hre_int
    simp only [RCLike.re_to_complex] at hire
    rw [hrew, ← hire]
    have hre_fn : (fun r : ℝ ↦
        (Complex.exp (-2 * Real.pi * (r : ℂ) * (R / (2 * Real.pi)) * Complex.I) * h r).re) =
        (Set.Ioo (0 : ℝ) 1).indicator (fun r ↦ r ^ (n - 1) * (f r * Real.cos (R * r))) := by
      ext r
      by_cases hr : r ∈ Set.Ioo (0 : ℝ) 1
      · have hexp_re : (Complex.exp (-2 * Real.pi * (r : ℂ) * (R / (2 * Real.pi)) *
            Complex.I)).re = Real.cos (R * r) := by
          rw [show (-2 * Real.pi * (r : ℂ) * (R / (2 * Real.pi)) * Complex.I : ℂ) =
            ((-(R * r) : ℝ) : ℂ) * Complex.I by push_cast; field_simp [Real.pi_ne_zero],
            Complex.exp_ofReal_mul_I_re, Real.cos_neg]
        simp only [h, Set.indicator_of_mem hr, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, mul_zero, sub_zero, hexp_re]
        ring
      · simp [h, Set.indicator_of_notMem hr]
    rw [hre_fn, integral_indicator measurableSet_Ioo]
  simp_rw [hω_eq]
  simpa only [mul_zero] using hfourier.const_mul _

private lemma eventually_integral_closedBall_radial_mul_trig_sq_ge {n : ℕ} (hn : 1 ≤ n)
    (f : ℝ → ℝ) (hf_pos : 0 < ∫ η in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, f ‖η‖)
    (s : ℝ) :
    ∀ᶠ R in atTop,
      (1 / 4 : ℝ) * (∫ η in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, f ‖η‖) ≤
        ∫ η in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
          f ‖η‖ * ((1 / 2 : ℝ) + s * (1 / 2 : ℝ) * Real.cos (2 * R * ‖η‖)) := by
  let B : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall 0 1
  have hf_int : IntegrableOn (fun η ↦ f ‖η‖) B volume := by
    by_contra hnot; rw [integral_undef hnot] at hf_pos; exact lt_irrefl 0 hf_pos
  have hcos_int : ∀ R : ℝ, IntegrableOn (fun η ↦ f ‖η‖ * Real.cos (2 * R * ‖η‖)) B volume :=
    fun R ↦ Integrable.mono hf_int (hf_int.aestronglyMeasurable.mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_norm)).aestronglyMeasurable)
      (.of_forall fun η ↦ by
        rw [norm_mul, Real.norm_eq_abs (Real.cos _)]
        exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _))
  have hid : ∀ R : ℝ,
      ∫ η in B, f ‖η‖ * ((1 / 2 : ℝ) + s * (1 / 2 : ℝ) * Real.cos (2 * R * ‖η‖)) =
        (1 / 2 : ℝ) * (∫ η in B, f ‖η‖) +
          (s * (1 / 2 : ℝ)) * (∫ η in B, f ‖η‖ * Real.cos (2 * R * ‖η‖)) := fun R ↦ by
    have hsplit : (fun η : EuclideanSpace ℝ (Fin n) ↦
        f ‖η‖ * ((1 / 2 : ℝ) + s * (1 / 2 : ℝ) * Real.cos (2 * R * ‖η‖))) =
        fun η ↦ (1 / 2 : ℝ) * f ‖η‖ + (s * (1 / 2 : ℝ)) * (f ‖η‖ * Real.cos (2 * R * ‖η‖)) := by
      ext η; ring
    rw [hsplit, integral_add (hf_int.const_mul _) ((hcos_int R).const_mul _),
      integral_const_mul, integral_const_mul]
  have htend : Tendsto
      (fun R : ℝ ↦ ∫ η in B, f ‖η‖ * ((1 / 2 : ℝ) + s * (1 / 2 : ℝ) * Real.cos (2 * R * ‖η‖)))
      atTop (𝓝 ((1 / 2 : ℝ) * ∫ η in B, f ‖η‖)) := by
    simp_rw [hid]
    have hcos := (tendsto_integral_closedBall_radial_mul_cos hn f hf_int).comp
      (Filter.Tendsto.const_mul_atTop zero_lt_two (tendsto_id : Tendsto id atTop atTop))
    simpa using tendsto_const_nhds.add (hcos.const_mul (s * (1 / 2 : ℝ)))
  exact (htend.eventually (Ici_mem_nhds (by linarith))).mono fun _ hR ↦ hR

/-- Eventual $\frac{1}{4}$-mass lower bound for radial weights multiplied by $\sin^2(R \|\eta\|)$
on $\overline{B}(0, 1)$, derived from `tendsto_integral_closedBall_radial_mul_cos`. -/
theorem eventually_integral_closedBall_radial_mul_sin_sq_ge {n : ℕ} (hn : 1 ≤ n) (f : ℝ → ℝ)
    (hf_pos : 0 < ∫ η in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, f ‖η‖) :
    ∀ᶠ R in atTop,
      (1 / 4 : ℝ) * (∫ η in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, f ‖η‖) ≤
        ∫ η in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
          f ‖η‖ * Real.sin (R * ‖η‖) ^ 2 := by
  refine (eventually_integral_closedBall_radial_mul_trig_sq_ge hn f hf_pos (-1)).mono
    fun R hR ↦ hR.trans_eq (setIntegral_congr_fun measurableSet_closedBall fun η _ ↦ ?_)
  rw [Real.sin_sq_eq_half_sub, ← mul_assoc]; ring

/-- Eventual $\frac{1}{4}$-mass lower bound for radial weights multiplied by $\cos^2(R \|\eta\|)$
on $\overline{B}(0, 1)$, derived from `tendsto_integral_closedBall_radial_mul_cos`. -/
theorem eventually_integral_closedBall_radial_mul_cos_sq_ge {n : ℕ} (hn : 1 ≤ n) (f : ℝ → ℝ)
    (hf_pos : 0 < ∫ η in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, f ‖η‖) :
    ∀ᶠ R in atTop,
      (1 / 4 : ℝ) * (∫ η in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, f ‖η‖) ≤
        ∫ η in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
          f ‖η‖ * Real.cos (R * ‖η‖) ^ 2 := by
  refine (eventually_integral_closedBall_radial_mul_trig_sq_ge hn f hf_pos 1).mono
    fun R hR ↦ hR.trans_eq (setIntegral_congr_fun measurableSet_closedBall fun η _ ↦ ?_)
  rw [Real.cos_sq, ← mul_assoc]; ring

end SymmetryAndRiemannLebesgue

end Papers.arxiv_1907_09299
