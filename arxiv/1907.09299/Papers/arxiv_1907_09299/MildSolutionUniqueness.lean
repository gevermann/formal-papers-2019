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

public import Papers.arxiv_1907_09299.InitialData
public import Papers.arxiv_1907_09299.MildSolutionExistence

import TauCeti.Analysis.Distribution.SchwartzSpace.LaplacianResolvent

/-!
# Uniqueness, Fourier Equivalence, and Non-Vacuity for Mild Solutions

Resolvent-smoothed Fourier energy uniqueness for genuine mild solutions of
$u_{tt} - \Delta u + \Delta^2 u_t = 0$ on $\mathbb{R}^n$, unique existence, almost-everywhere
Fourier characterization of every genuine mild solution, and Gaussian non-vacuity in all
dimensions.

## Main declarations

* `Papers.arxiv_1907_09299.isDampedWaveSolution_eq_mildWaveSol`: uniqueness of genuine mild
  solutions on $[0, \infty)$.
* `Papers.arxiv_1907_09299.existsUnique_isDampedWaveSolution`: unique existence in
  $C([0,\infty); H^1(\mathbb{R}^n)) \cap C^1([0,\infty); L^2(\mathbb{R}^n))$.
* `Papers.arxiv_1907_09299.bochnerPlancherelReal_ae_of_isDampedWaveSolution`: Fourier-multiplier
  formula `(3.1)` holds almost everywhere for every genuine mild solution.
* `Papers.arxiv_1907_09299.exists_isDampedWaveSolution_gaussian`: non-degenerate Gaussian mild
  solution in every dimension $n \in \mathbb{N}$.

## Source correspondence

* `main.tex` (`arXiv:1907.09299v1`), Sections 1 and 3 (Eq. (1.1),
  (1.2), and (3.1)).

## Formalization notes

None.
-/

public section

noncomputable section

open Filter FourierTransform MeasureTheory Topology
open scoped ENNReal InnerProductSpace Laplacian Real SchwartzMap

namespace Papers.arxiv_1907_09299

section Uniqueness

private lemma continuousOn_integral_lp_mul_schwartz_uniq {n : ℕ}
    {f : ℝ → Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))}
    (hf : ContinuousOn f (Set.Ici 0)) (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)) :
    ContinuousOn (fun s ↦ ∫ x, f s x * φ x) (Set.Ici 0) := by
  let φLp := φ.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))
  have h_eq : (fun s ↦ ∫ x, f s x * φ x) = fun s ↦ ⟪f s, φLp⟫_ℝ := by
    ext s; rw [L2.inner_def]; refine integral_congr_ae ((φ.coeFn_toLp 2 volume).mono fun x hx ↦ ?_)
    dsimp only; rw [Real.inner_apply, hx, mul_comm]
  rw [h_eq]; exact hf.inner continuousOn_const

private lemma bochnerFourier_ofReal_laplacianResolvent_add {n : ℕ}
    (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)) (ξ : EuclideanSpace ℝ (Fin n)) :
    ((1 + ‖ξ‖ ^ 2 : ℝ) : ℂ) *
        bochnerFourier (fun x ↦ (SchwartzMap.laplacianResolvent 1 φ x : ℂ)) ξ =
      bochnerFourier (fun x ↦ (φ x : ℂ)) ξ := by
  let ψ := SchwartzMap.laplacianResolvent 1 φ
  have hψ : -Δ ψ + (1 : ℝ) • ψ = φ :=
    SchwartzMap.neg_laplacian_laplacianResolvent_add_smul zero_lt_one φ
  have hfun : (fun x ↦ (φ x : ℂ)) = fun x ↦ (ψ x : ℂ) - ((Δ ψ) x : ℂ) := by
    ext x; have hx := congrArg (fun u : 𝓢(EuclideanSpace ℝ (Fin n), ℝ) ↦ u x) hψ
    simp only [add_apply, neg_apply, one_smul] at hx; rw [← hx]; push_cast; ring
  have hint (u : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)) : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) • (u x : ℂ)) volume := by
    refine (Complex.ofRealCLM.integrable_comp (u.integrable (μ := volume))).norm.mono' ?_
      (.of_forall fun x ↦ ?_)
    · exact ((Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).neg.mul
          continuous_const)).smul
          (Complex.continuous_ofReal.comp u.continuous)).aestronglyMeasurable
    · rw [smul_eq_mul, norm_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, one_mul,
        Complex.norm_real, Complex.ofRealCLM_apply, Complex.norm_real]
  have hsplit : bochnerFourier (fun x ↦ (φ x : ℂ)) ξ =
      bochnerFourier (fun x ↦ (ψ x : ℂ)) ξ - bochnerFourier (fun x ↦ ((Δ ψ) x : ℂ)) ξ := by
    rw [hfun, bochnerFourier_def, bochnerFourier_def, bochnerFourier_def]
    simp_rw [smul_sub]; rw [integral_sub (hint ψ) (hint (Δ ψ)), smul_sub]
  rw [hsplit, bochnerFourier_ofReal_laplacian ψ ξ]; push_cast; ring

private lemma bochnerFourier_ofReal_laplacianResolvent_sq {n : ℕ}
    (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)) (ξ : EuclideanSpace ℝ (Fin n)) :
    (((1 + ‖ξ‖ ^ 2) ^ 2 : ℝ) : ℂ) * bochnerFourier (fun x ↦
        (SchwartzMap.laplacianResolvent 1 (SchwartzMap.laplacianResolvent 1 φ) x : ℂ)) ξ =
      bochnerFourier (fun x ↦ (φ x : ℂ)) ξ := by
  have h1 := bochnerFourier_ofReal_laplacianResolvent_add φ ξ
  have h2 := bochnerFourier_ofReal_laplacianResolvent_add (SchwartzMap.laplacianResolvent 1 φ) ξ
  rw [← h1, ← h2]; push_cast; ring

private def resolventMulSymbol (n k : ℕ) (ξ : EuclideanSpace ℝ (Fin n)) : ℂ :=
  ((‖ξ‖ ^ k / (1 + ‖ξ‖ ^ 2) ^ 2 : ℝ) : ℂ)

private lemma norm_resolventMulSymbol_le {n k : ℕ} (hk : k ≤ 4) (ξ : EuclideanSpace ℝ (Fin n)) :
    ‖resolventMulSymbol n k ξ‖ ≤ 1 := by
  rw [resolventMulSymbol, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    div_le_one (by positivity)]
  rcases le_or_gt ‖ξ‖ 1 with hξ | hξ
  · exact (pow_le_one₀ (norm_nonneg ξ) hξ).trans (by nlinarith [sq_nonneg ‖ξ‖])
  · exact (pow_le_pow_right₀ hξ.le hk).trans <|
      (by ring : ‖ξ‖ ^ 4 = (‖ξ‖ ^ 2) ^ 2).symm ▸ pow_le_pow_left₀ (sq_nonneg _) (by linarith) 2

private lemma memLp_resolventMulSymbol_mul {n k : ℕ} (hk : k ≤ 4)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    MemLp (fun ξ ↦ resolventMulSymbol n k ξ * f ξ) 2 volume := by
  have hw : AEStronglyMeasurable (resolventMulSymbol n k) volume :=
    (Complex.continuous_ofReal.comp ((continuous_norm.pow k).div
      ((continuous_const.add (continuous_norm.pow 2)).pow 2)
      fun ξ ↦ ne_of_gt (by positivity : (0 : ℝ) < (1 + ‖ξ‖ ^ 2) ^ 2))).aestronglyMeasurable
  refine (Lp.memLp f).norm.mono' (hw.mul (Lp.aestronglyMeasurable f)) (.of_forall fun ξ ↦ ?_)
  rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (norm_resolventMulSymbol_le hk ξ)

private def resolventMulCLM (n k : ℕ) (hk : k ≤ 4) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (memLp_resolventMulSymbol_mul hk f).toLp _
      map_add' := fun f g ↦ by
        ext1; filter_upwards [(memLp_resolventMulSymbol_mul hk (f + g)).coeFn_toLp,
          (memLp_resolventMulSymbol_mul hk f).coeFn_toLp,
          (memLp_resolventMulSymbol_mul hk g).coeFn_toLp,
          Lp.coeFn_add ((memLp_resolventMulSymbol_mul hk f).toLp _)
            ((memLp_resolventMulSymbol_mul hk g).toLp _), Lp.coeFn_add f g]
          with ξ h1 h2 h3 h4 h5; rw [h1, h4, Pi.add_apply, h2, h3, h5, Pi.add_apply, mul_add]
      map_smul' := fun c f ↦ by
        ext1; filter_upwards [(memLp_resolventMulSymbol_mul hk (c • f)).coeFn_toLp,
          (memLp_resolventMulSymbol_mul hk f).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_resolventMulSymbol_mul hk f).toLp _), Lp.coeFn_smul c f]
          with ξ h1 h2 h3 h4
        rw [h1, RingHom.id_apply, h3, Pi.smul_apply, h2, h4, Pi.smul_apply, smul_eq_mul,
          smul_eq_mul, mul_left_comm] }
    1 fun f ↦ by
      rw [one_mul, LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_toLp, Lp.norm_def]
      refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) (eLpNorm_mono_ae
        (memLp_resolventMulSymbol_mul hk f).aestronglyMeasurable (.of_forall fun ξ ↦ ?_))
      rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (norm_resolventMulSymbol_le hk ξ)

private lemma coeFn_resolventMulCLM {n : ℕ} (k : ℕ) (hk : k ≤ 4)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    (⇑(resolventMulCLM n k hk f) : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      fun ξ ↦ resolventMulSymbol n k ξ * f ξ := (memLp_resolventMulSymbol_mul hk f).coeFn_toLp

private lemma inner_resolventMulCLM_eq {n a b c d : ℕ}
    (ha : a ≤ 4) (hb : b ≤ 4) (hc : c ≤ 4) (hd : d ≤ 4) (hab : a + b = c + d)
    (f g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    ⟪resolventMulCLM n a ha f, resolventMulCLM n b hb g⟫_ℂ =
      ⟪resolventMulCLM n c hc f, resolventMulCLM n d hd g⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [coeFn_resolventMulCLM a ha f, coeFn_resolventMulCLM b hb g,
    coeFn_resolventMulCLM c hc f, coeFn_resolventMulCLM d hd g] with ξ h1 h2 h3 h4
  rw [RCLike.inner_apply', RCLike.inner_apply', h1, h2, h3, h4]; dsimp only [resolventMulSymbol]
  rw [map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal]
  have hcplx := congrArg (fun r : ℝ ↦ (r : ℂ)) (show
      (‖ξ‖ ^ a / (1 + ‖ξ‖ ^ 2) ^ 2) * (‖ξ‖ ^ b / (1 + ‖ξ‖ ^ 2) ^ 2) =
      (‖ξ‖ ^ c / (1 + ‖ξ‖ ^ 2) ^ 2) * (‖ξ‖ ^ d / (1 + ‖ξ‖ ^ 2) ^ 2) by
    rw [div_mul_div_comm, div_mul_div_comm, ← pow_add ‖ξ‖ a b, ← pow_add ‖ξ‖ c d, hab])
  push_cast at hcplx
  calc ((‖ξ‖ ^ a / (1 + ‖ξ‖ ^ 2) ^ 2 : ℝ) : ℂ) * starRingEnd ℂ (f ξ) *
        (((‖ξ‖ ^ b / (1 + ‖ξ‖ ^ 2) ^ 2 : ℝ) : ℂ) * g ξ)
      = ((‖ξ‖ ^ a / (1 + ‖ξ‖ ^ 2) ^ 2 : ℝ) : ℂ) * ((‖ξ‖ ^ b / (1 + ‖ξ‖ ^ 2) ^ 2 : ℝ) : ℂ) *
          (starRingEnd ℂ (f ξ) * g ξ) := by ring
    _ = ((‖ξ‖ ^ c / (1 + ‖ξ‖ ^ 2) ^ 2 : ℝ) : ℂ) * ((‖ξ‖ ^ d / (1 + ‖ξ‖ ^ 2) ^ 2 : ℝ) : ℂ) *
          (starRingEnd ℂ (f ξ) * g ξ) := by push_cast; rw [hcplx]
    _ = _ := by ring

private lemma eq_zero_of_forall_inner_bochnerPlancherelReal_eq_zero {n : ℕ}
    {C : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))}
    (hC : ∀ φ : 𝓢(EuclideanSpace ℝ (Fin n), ℝ),
      ⟪bochnerPlancherelReal n (φ.toLp 2 volume), C⟫_ℂ = 0) : C = 0 := by
  let E := EuclideanSpace ℝ (Fin n)
  have h_real : ∀ f : Lp ℝ 2 (volume : Measure E), ⟪bochnerPlancherelReal n f, C⟫_ℂ = 0 := fun f ↦
    DenseRange.induction_on (p := fun f ↦ ⟪bochnerPlancherelReal n f, C⟫_ℂ = 0)
      (SchwartzMap.denseRange_toLpCLM (E := E) (F := ℝ) (p := 2) ENNReal.ofNat_ne_top) f
      (isClosed_eq ((continuous_id.inner continuous_const).comp
        (bochnerPlancherelReal n).continuous) continuous_const) fun φ ↦ hC φ
  let D : Lp ℂ 2 (volume : Measure E) := (Lp.bochnerPlancherelEquiv E ℂ).symm C
  have hD_real : ∀ f : Lp ℝ 2 (volume : Measure E),
      ⟪Complex.ofRealCLM.compLp f, D⟫_ℂ = 0 := fun f ↦ by
    have h1 := h_real f
    rwa [bochnerPlancherelReal_def, ← LinearIsometryEquiv.apply_symm_apply
      (Lp.bochnerPlancherelEquiv E ℂ) C, Lp.inner_bochnerPlancherelEquiv] at h1
  have hD_split : D = Complex.ofRealCLM.compLp (Complex.reCLM.compLp D) +
      Complex.I • Complex.ofRealCLM.compLp (Complex.imCLM.compLp D) := by
    ext1; filter_upwards [Lp.coeFn_add (Complex.ofRealCLM.compLp (Complex.reCLM.compLp D))
        (Complex.I • Complex.ofRealCLM.compLp (Complex.imCLM.compLp D)),
      Lp.coeFn_smul Complex.I (Complex.ofRealCLM.compLp (Complex.imCLM.compLp D)),
      Complex.ofRealCLM.coeFn_compLp (Complex.reCLM.compLp D), Complex.ofRealCLM.coeFn_compLp
        (Complex.imCLM.compLp D), Complex.reCLM.coeFn_compLp D, Complex.imCLM.coeFn_compLp D]
      with x ha hb hc hd he hf
    rw [ha, Pi.add_apply, hb, Pi.smul_apply, hc, hd, he, hf, Complex.ofRealCLM_apply,
      Complex.ofRealCLM_apply, Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul, mul_comm,
      Complex.re_add_im]
  have hDD : ⟪D, D⟫_ℂ = 0 := by
    nth_rw 1 [hD_split]; rw [inner_add_left, inner_smul_left, hD_real, hD_real, mul_zero, add_zero]
  rw [← (Lp.bochnerPlancherelEquiv E ℂ).apply_symm_apply C,
    show (Lp.bochnerPlancherelEquiv E ℂ).symm C = D from rfl, inner_self_eq_zero.1 hDD, map_zero]

private lemma resolvent_integral_eq_of_isDampedWaveSolution_zero {n : ℕ}
    {v v' : ℝ → Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))}
    (hv_cont : ContinuousOn v (Set.Ici 0)) (hv'_cont : ContinuousOn v' (Set.Ici 0))
    (hv_pde : ∀ (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)) (t : ℝ), 0 ≤ t →
      (∫ x, (v' t x - (0 : Lp ℝ 2 volume) x) * φ x) =
        ∫ s in (0 : ℝ)..t, ((∫ x, v s x * (Δ φ) x) - (∫ x, v' s x * (Δ (Δ φ)) x)))
    {t : ℝ} (ht : 0 ≤ t) :
    resolventMulCLM n 0 (by norm_num) (bochnerPlancherelReal n (v' t)) =
      ∫ s in (0 : ℝ)..t, (-resolventMulCLM n 2 (by norm_num) (bochnerPlancherelReal n (v s)) -
        resolventMulCLM n 4 (by norm_num) (bochnerPlancherelReal n (v' s))) := by
  let E := EuclideanSpace ℝ (Fin n)
  let g : ℝ → Lp ℂ 2 (volume : Measure E) := fun s ↦ bochnerPlancherelReal n (v s)
  let g' : ℝ → Lp ℂ 2 (volume : Measure E) := fun s ↦ bochnerPlancherelReal n (v' s)
  let M0 := resolventMulCLM n 0 (by norm_num); let M2 := resolventMulCLM n 2 (by norm_num)
  let M4 := resolventMulCLM n 4 (by norm_num)
  have hg_cont := (bochnerPlancherelReal n).continuous.comp_continuousOn hv_cont
  have hg'_cont := (bochnerPlancherelReal n).continuous.comp_continuousOn hv'_cont
  apply sub_eq_zero.1; apply eq_zero_of_forall_inner_bochnerPlancherelReal_eq_zero; intro φ
  let ψ := SchwartzMap.laplacianResolvent 1 (SchwartzMap.laplacianResolvent 1 φ)
  let φLp := bochnerPlancherelReal n (φ.toLp 2 volume)
  let ψLp := bochnerPlancherelReal n (ψ.toLp 2 volume)
  have hψ_mul : ∀ ξ, (((1 + ‖ξ‖ ^ 2) ^ 2 : ℝ) : ℂ) *
      bochnerFourier (fun x ↦ (ψ x : ℂ)) ξ = bochnerFourier (fun x ↦ (φ x : ℂ)) ξ :=
    fun ξ ↦ bochnerFourier_ofReal_laplacianResolvent_sq φ ξ
  have hLHS : ⟪φLp, M0 (g' t)⟫_ℂ = ⟪ψLp, g' t⟫_ℂ := by
    rw [L2.inner_def, L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [coeFn_bochnerPlancherelReal_schwartz φ, coeFn_bochnerPlancherelReal_schwartz ψ,
      coeFn_resolventMulCLM 0 (by norm_num) (g' t)] with ξ hφ hψ hM0
    rw [RCLike.inner_apply', RCLike.inner_apply', hM0, hψ, hφ, ← hψ_mul ξ]
    dsimp only [resolventMulSymbol]; rw [map_mul, pow_zero, one_div, Complex.conj_ofReal]
    have hd : (1 + (‖ξ‖ : ℂ) ^ 2) ≠ 0 := by
      exact_mod_cast (by positivity : (0 : ℝ) < 1 + ‖ξ‖ ^ 2).ne'
    push_cast; field_simp [hd]
  have hLHS_real : ⟪ψLp, g' t⟫_ℂ = ((∫ x, (v' t x - (0 : Lp ℝ 2 volume) x) * ψ x : ℝ) : ℂ) := by
    rw [integral_congr_ae (μ := volume) (by
      filter_upwards [Lp.coeFn_zero ℝ 2 volume] with x hx; rw [hx, Pi.zero_apply, sub_zero]),
      integral_mul_schwartz_eq_inner_bochnerPlancherelReal (v' t) ψ]
  have hRHS_pt (s : ℝ) : ⟪φLp, -M2 (g s) - M4 (g' s)⟫_ℂ =
      ((∫ x, v s x * (Δ ψ) x : ℝ) : ℂ) - ((∫ x, v' s x * (Δ (Δ ψ)) x : ℝ) : ℂ) := by
    rw [integral_mul_schwartz_eq_inner_bochnerPlancherelReal (v s) (Δ ψ),
      integral_mul_schwartz_eq_inner_bochnerPlancherelReal (v' s) (Δ (Δ ψ)), L2.inner_def,
      L2.inner_def, L2.inner_def,
      ← integral_sub (L2.integrable_inner _ _) (L2.integrable_inner _ _)]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_bochnerPlancherelReal_schwartz φ,
      coeFn_bochnerPlancherelReal_schwartz (Δ ψ), coeFn_bochnerPlancherelReal_schwartz (Δ (Δ ψ)),
      Lp.coeFn_sub (-M2 (g s)) (M4 (g' s)), Lp.coeFn_neg (M2 (g s)),
      coeFn_resolventMulCLM 2 (by norm_num) (g s), coeFn_resolventMulCLM 4 (by norm_num) (g' s)]
      with ξ hφ hΔ hΔΔ hs1 hs2 hM2 hM4
    rw [RCLike.inner_apply', RCLike.inner_apply', RCLike.inner_apply', hs1, Pi.sub_apply, hs2,
      Pi.neg_apply, hM2, hM4, hΔ, hΔΔ, bochnerFourier_ofReal_laplacian,
      bochnerFourier_ofReal_laplacian_laplacian]
    have hd : (((1 + ‖ξ‖ ^ 2) ^ 2 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (by positivity : ((1 + ‖ξ‖ ^ 2) ^ 2) ≠ 0)
    have hψ' : bochnerFourier (fun x ↦ (ψ x : ℂ)) ξ =
        (((1 + ‖ξ‖ ^ 2) ^ 2 : ℝ)⁻¹ : ℂ) * bochnerFourier (fun x ↦ (φ x : ℂ)) ξ := by
      rw [← hψ_mul ξ]; field_simp [hd]
    dsimp only [φLp, resolventMulSymbol] at hφ ⊢
    rw [hψ', ← hφ, map_mul, map_mul, map_mul, map_mul, map_neg, map_inv₀,
      Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_ofReal]
    push_cast at hd ⊢; field_simp [hd]; ring
  have h_int_Lp : IntervalIntegrable (fun s ↦ -M2 (g s) - M4 (g' s)) volume 0 t :=
    ((((M2.continuous.comp_continuousOn hg_cont).neg).sub (M4.continuous.comp_continuousOn
      hg'_cont)).mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc ht
  have h_int_real : IntervalIntegrable (fun s ↦
      (∫ x, v s x * (Δ ψ) x) - (∫ x, v' s x * (Δ (Δ ψ)) x)) volume 0 t :=
    (((continuousOn_integral_lp_mul_schwartz_uniq hv_cont (Δ ψ)).sub
      (continuousOn_integral_lp_mul_schwartz_uniq hv'_cont (Δ (Δ ψ)))).mono
      Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc ht
  rw [inner_sub_right, hLHS, hLHS_real]
  change _ - (innerSL ℂ φLp) (∫ s in (0 : ℝ)..t, (-M2 (g s) - M4 (g' s))) = 0
  rw [← ContinuousLinearMap.intervalIntegral_comp_comm (innerSL ℂ φLp) h_int_Lp]
  simp_rw [innerSL_apply_apply, hRHS_pt, ← Complex.ofReal_sub, ← Complex.ofRealCLM_apply]
  rw [Complex.ofRealCLM.intervalIntegral_comp_comm h_int_real]
  simp only [Complex.ofRealCLM_apply]; rw [hv_pde ψ t ht, sub_self]

private lemma hasDerivWithinAt_norm_sq_complex {n : ℕ}
    {f : ℝ → Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))}
    {f' : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))} {s : Set ℝ} {t : ℝ}
    (hf : HasDerivWithinAt f f' s t) :
    HasDerivWithinAt (fun r ↦ ‖f r‖ ^ 2) (2 * (⟪f t, f'⟫_ℂ).re) s t := by
  have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t (hf.inner ℂ hf)
  have h_norm : (fun r ↦ ‖f r‖ ^ 2) = Complex.reCLM ∘ fun r ↦ ⟪f r, f r⟫_ℂ := by
    ext r; simp [norm_sq_eq_re_inner (𝕜 := ℂ) (f r)]
  have h_der : Complex.reCLM (⟪f t, f'⟫_ℂ + ⟪f', f t⟫_ℂ) = 2 * (⟪f t, f'⟫_ℂ).re := by
    simp only [Complex.reCLM_apply, Complex.add_re, ← inner_conj_symm f' (f t), Complex.conj_re]
    ring
  rw [h_norm, ← h_der]; exact hre

private lemma eq_zero_of_isDampedWaveSolution_zero {n : ℕ}
    {v : ℝ → Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))}
    (hv : IsDampedWaveSolution n 0 0 v) : ∀ t ≥ 0, v t = 0 := by
  let E := EuclideanSpace ℝ (Fin n)
  obtain ⟨_, ⟨v', hv'_cont, hv_deriv, hv0, hv'0, hv_pde⟩⟩ := (isDampedWaveSolution_def n 0 0 v).1 hv
  let g : ℝ → Lp ℂ 2 (volume : Measure E) := fun t ↦ bochnerPlancherelReal n (v t)
  let g' : ℝ → Lp ℂ 2 (volume : Measure E) := fun t ↦ bochnerPlancherelReal n (v' t)
  let M0 := resolventMulCLM n 0 (by norm_num); let M1 := resolventMulCLM n 1 (by norm_num)
  let M2 := resolventMulCLM n 2 (by norm_num); let M4 := resolventMulCLM n 4 (by norm_num)
  have hg_cont := (bochnerPlancherelReal n).continuous.comp_continuousOn hv.continuousOn
  have hg'_cont := (bochnerPlancherelReal n).continuous.comp_continuousOn hv'_cont
  let energy : ℝ → ℝ := fun t ↦ ‖M0 (g' t)‖ ^ 2 + ‖M1 (g t)‖ ^ 2
  have hE0 : energy 0 = 0 := by simp [energy, g, g', hv0, hv'0]
  have hE_cont : ContinuousOn energy (Set.Ici 0) :=
    ((M0.continuous.comp_continuousOn hg'_cont).norm.pow 2).add
      ((M1.continuous.comp_continuousOn hg_cont).norm.pow 2)
  have hE_deriv : ∀ t ∈ interior (Set.Ici (0 : ℝ)),
      HasDerivWithinAt energy (-2 * ‖M2 (g' t)‖ ^ 2) (interior (Set.Ici (0 : ℝ))) t := by
    intro t ht_int; rw [interior_Ici] at ht_int ⊢; have ht0 : 0 ≤ t := ht_int.le
    have hF_cont : ContinuousOn (fun s ↦ -M2 (g s) - M4 (g' s)) (Set.Ici 0) :=
      ((M2.continuous.comp_continuousOn hg_cont).neg).sub (M4.continuous.comp_continuousOn hg'_cont)
    have hM0_deriv :
        HasDerivWithinAt (fun s ↦ M0 (g' s)) (-M2 (g t) - M4 (g' t)) (Set.Ioi 0) t := by
      have h_int_deriv := intervalIntegral.integral_hasDerivAt_right
        ((hF_cont.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc ht0)
        ((hF_cont.mono (Set.Ioi_subset_Ici le_rfl)).stronglyMeasurableAtFilter
          isOpen_Ioi t ht_int) (hF_cont.continuousAt (Ici_mem_nhds ht_int))
      have h_eqOn : Set.EqOn (fun s ↦ M0 (g' s))
          (fun s ↦ ∫ r in (0 : ℝ)..s, (-M2 (g r) - M4 (g' r))) (Set.Ioi 0) := fun s hs ↦
        resolvent_integral_eq_of_isDampedWaveSolution_zero hv.continuousOn hv'_cont hv_pde hs.le
      exact (h_int_deriv.hasDerivWithinAt).congr_of_eventuallyEq
        (eventually_nhdsWithin_of_forall h_eqOn) (h_eqOn ht_int)
    have hM1_deriv : HasDerivWithinAt (fun s ↦ M1 (g s)) (M1 (g' t)) (Set.Ioi 0) t := by
      let L := (M1.restrictScalars ℝ).comp (bochnerPlancherelReal n).toContinuousLinearMap
      exact (L.hasFDerivAt.comp_hasDerivWithinAt t (hv_deriv t ht0)).mono
        (Set.Ioi_subset_Ici le_rfl)
    have h_cross : (⟪M0 (g' t), M2 (g t)⟫_ℂ).re = (⟪M1 (g t), M1 (g' t)⟫_ℂ).re := by
      rw [inner_resolventMulCLM_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num : 0 + 2 = 1 + 1) (g' t) (g t), ← inner_conj_symm (M1 (g' t)) (M1 (g t)),
        Complex.conj_re]
    have h_diss : (⟪M0 (g' t), M4 (g' t)⟫_ℂ).re = ‖M2 (g' t)‖ ^ 2 := by
      rw [inner_resolventMulCLM_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num : 0 + 4 = 2 + 2) (g' t) (g' t)]
      exact (norm_sq_eq_re_inner (𝕜 := ℂ) (M2 (g' t))).symm
    have h_alg : 2 * (⟪M0 (g' t), -M2 (g t) - M4 (g' t)⟫_ℂ).re +
          2 * (⟪M1 (g t), M1 (g' t)⟫_ℂ).re = -2 * ‖M2 (g' t)‖ ^ 2 := by
      rw [inner_sub_right, inner_neg_right, Complex.sub_re, Complex.neg_re, h_cross, h_diss]; ring
    rw [← h_alg]; exact (hasDerivWithinAt_norm_sq_complex hM0_deriv).add
      (hasDerivWithinAt_norm_sq_complex hM1_deriv)
  have hE_anti : AntitoneOn energy (Set.Ici 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) hE_cont hE_deriv fun t _ ↦ by
      nlinarith [sq_nonneg ‖M2 (g' t)‖]
  have h_g'_zero : ∀ t ≥ 0, v' t = 0 := fun t ht ↦ by
    have hEt0 : energy t = 0 := le_antisymm ((hE_anti le_rfl ht ht).trans_eq hE0)
      (by dsimp only [energy]; positivity)
    have hM0_zero : M0 (g' t) = 0 := norm_eq_zero.1 <| sq_eq_zero_iff.1 <|
      le_antisymm (by dsimp only [energy] at hEt0; linarith [sq_nonneg ‖M1 (g t)‖]) (sq_nonneg _)
    have hg'_zero : g' t = 0 := by
      ext1; filter_upwards [coeFn_resolventMulCLM 0 (by norm_num) (g' t),
        show (⇑(M0 (g' t)) : E → ℂ) =ᵐ[volume] 0 by rw [hM0_zero]; exact Lp.coeFn_zero ℂ 2 volume,
        Lp.coeFn_zero ℂ 2 volume] with ξ hM0 h0 hz
      rw [hz, Pi.zero_apply]; exact (mul_eq_zero.1 (hM0.symm.trans h0)).resolve_left <| by
        dsimp only [resolventMulSymbol]; rw [pow_zero, one_div]
        exact Complex.ofReal_ne_zero.2 (inv_ne_zero (by positivity))
    exact (bochnerPlancherelReal n).injective (hg'_zero.trans (map_zero _).symm)
  intro t ht
  have h_const : ‖v t - v 0‖ ≤ 0 * ‖t - 0‖ :=
    (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s hs ↦ by have hd := hv_deriv s hs; rwa [h_g'_zero s hs] at hd)
      (fun _ _ ↦ by rw [norm_zero]) le_rfl ht
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero, hv0] at h_const; exact h_const

/-- Uniqueness of genuine mild solutions: if $u_0 \in H^1(\mathbb{R}^n)$ and $u$ is a genuine
mild solution of the structurally damped wave Cauchy problem with initial data $(u_0, u_1)$, then
for every $t \ge 0$, $u(t) = \mathrm{mildWaveSol}\ u_0\ u_1\ t$. -/
theorem isDampedWaveSolution_eq_mildWaveSol {n : ℕ}
    {u₀ u₁ : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))} (hu₀ : MemSobolevPaper n 1 u₀)
    {u : ℝ → Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))}
    (hu : IsDampedWaveSolution n u₀ u₁ u) : ∀ t ≥ 0, u t = mildWaveSol u₀ u₁ t := fun t ht ↦
  sub_eq_zero.1 (eq_zero_of_isDampedWaveSolution_zero
    (by simpa using hu.sub (isDampedWaveSolution_mildWaveSol (u₁ := u₁) hu₀)) t ht)

/-- Existence and uniqueness of the genuine mild solution on $[0, \infty)$ (extended by $0$ on
$(-\infty, 0)$) for any initial data
$(u_0, u_1) \in H^1(\mathbb{R}^n) \times L^2(\mathbb{R}^n)$. -/
theorem existsUnique_isDampedWaveSolution {n : ℕ}
    {u₀ u₁ : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))} (hu₀ : MemSobolevPaper n 1 u₀) :
    ∃! u : ℝ → Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))),
      IsDampedWaveSolution n u₀ u₁ u ∧ ∀ t < 0, u t = 0 := by
  have hneg : ∀ t < 0, mildWaveSol u₀ u₁ t = 0 := fun t ht ↦ by
    rw [mildWaveSol_def, waveFourierLp_def]; split_ifs with h0
    · exact absurd h0 (not_le.2 ht)
    · rw [map_zero]; exact (Complex.reCLM.compLpL 2 volume).map_zero
  refine ⟨mildWaveSol u₀ u₁, ⟨isDampedWaveSolution_mildWaveSol hu₀, hneg⟩, fun u ⟨hu, h0⟩ ↦
    funext fun t ↦ (le_or_gt 0 t).elim (isDampedWaveSolution_eq_mildWaveSol hu₀ hu t)
      fun ht ↦ by rw [h0 t ht, hneg t ht]⟩

/-- Fourier-side characterization of every genuine mild solution: if $u_0 \in H^1(\mathbb{R}^n)$
and $u$ is a genuine mild solution with initial data $(u_0, u_1)$, then for every $t \ge 0$,
$\widehat{u(t)}(\xi) = \mathrm{waveFourierSol}\ \widehat{u_0}\ \widehat{u_1}\ t\ \xi$ for almost
every $\xi \in \mathbb{R}^n$. -/
theorem bochnerPlancherelReal_ae_of_isDampedWaveSolution {n : ℕ}
    {u₀ u₁ : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))} (hu₀ : MemSobolevPaper n 1 u₀)
    {u : ℝ → Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))}
    (hu : IsDampedWaveSolution n u₀ u₁ u) {t : ℝ} (ht : 0 ≤ t) :
    (⇑(bochnerPlancherelReal n (u t)) : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      waveFourierSol (⇑(bochnerPlancherelReal n u₀)) (⇑(bochnerPlancherelReal n u₁)) t := by
  rw [isDampedWaveSolution_eq_mildWaveSol hu₀ hu t ht]
  exact bochnerPlancherelReal_mildWaveSol_ae u₀ u₁ ht

/-- Non-vacuity witness in every dimension $n \in \mathbb{N}$: the Gaussian initial pair
$(e^{-\|\cdot\|^2/2}, e^{-\|\cdot\|^2/2}) \in H^1(\mathbb{R}^n) \times L^2(\mathbb{R}^n)$
admits a non-degenerate genuine mild solution satisfying $u(0) \neq 0$ and agreeing with
`mildWaveSol` for all $t \ge 0$. -/
theorem exists_isDampedWaveSolution_gaussian (n : ℕ) :
    ∃ u : ℝ → Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))),
      IsDampedWaveSolution n (gaussianLp n) (gaussianLp n) u ∧
        u 0 ≠ 0 ∧ ∀ t ≥ 0, u t = mildWaveSol (gaussianLp n) (gaussianLp n) t := by
  refine ⟨mildWaveSol (gaussianLp n) (gaussianLp n),
    isDampedWaveSolution_mildWaveSol (memSobolevPaper_gaussian n zero_le_one), ?_, fun _ _ ↦ rfl⟩
  rw [mildWaveSol_zero]; intro h0
  have hpos := sobolevNorm_gaussian_pos n zero_le_one; rw [h0, sobolevNorm_zero] at hpos
  exact lt_irrefl 0 hpos

end Uniqueness

end Papers.arxiv_1907_09299
