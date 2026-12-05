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

public import Papers.arxiv_1907_09299.SobolevSpaces
public import Papers.arxiv_1907_09299.WaveKernels
public import TauCeti.Analysis.Distribution.SchwartzSpace.Deriv

/-!
# Mild-Solution Predicate, Evolution Operator, and Sobolev Propagation

Weak/mild-solution formulation on $\mathbb{R}^n$ (`EuclideanSpace ℝ (Fin n)`) for the structurally
damped wave Cauchy problem $u_{tt} - \Delta u + \Delta^2 u_t = 0$, $u(0) = u_0 \in H^1$,
$u_t(0) = u_1 \in L^2$, in
$C([0,\infty); H^1(\mathbb{R}^n)) \cap C^1([0,\infty); L^2(\mathbb{R}^n))$, together with the
Fourier-space and physical-space mild-solution operators and Sobolev regularity propagation
$H^{l+1} \times H^l \to H^{l+1}$.

## Main declarations

* `Papers.arxiv_1907_09299.IsDampedWaveSolution` (with `_def`/`_iff` API and linear subspace
  closure): genuine mild-solution predicate in $C([0,\infty); H^1) \cap C^1([0,\infty); L^2)$ with
  integrated weak PDE against Schwartz test functions.
* `Papers.arxiv_1907_09299.waveFourierLp`, `Papers.arxiv_1907_09299.mildWaveSol`:
  Fourier-space and physical-space mild solutions (`bochnerPlancherelReal_mildWaveSol`,
  `bochnerPlancherelReal_mildWaveSol_ae`, `mildWaveSol_zero`).
* `Papers.arxiv_1907_09299.memSobolevPaper_mildWaveSol`: Sobolev propagation
  $H^{l+1}(\mathbb{R}^n) \times H^l(\mathbb{R}^n) \to H^{l+1}(\mathbb{R}^n)$.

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

/-! ### 1. Genuine Mild-Solution Predicate and Linear Subspace API -/

section MildSolutionDef

/-- Genuine mild solution of the structurally damped wave Cauchy problem
$u_{tt} - \Delta u + \Delta^2 u_t = 0$ on $[0, \infty) \times \mathbb{R}^n$ with initial data
$(u_0, u_1)$, requiring $u \in C([0, \infty); H^1(\mathbb{R}^n)) \cap
C^1([0, \infty); L^2(\mathbb{R}^n))$ and the integrated weak PDE against real Schwartz test
functions $\varphi \in \mathcal{S}(\mathbb{R}^n; \mathbb{R})$. -/
def IsDampedWaveSolution (n : ℕ)
    (u₀ u₁ : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (u : ℝ → Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) : Prop :=
  (∃ uSob : ℝ → RealSobolevSpace n 1,
    ContinuousOn uSob (Set.Ici 0) ∧ ∀ t ≥ 0, (uSob t).toLp = u t) ∧
  (∃ u' : ℝ → Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))),
    ContinuousOn u' (Set.Ici 0) ∧ (∀ t ≥ 0, HasDerivWithinAt u (u' t) (Set.Ici 0) t) ∧
      u 0 = u₀ ∧ u' 0 = u₁ ∧ ∀ (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)) (t : ℝ), 0 ≤ t →
        (∫ x, (u' t x - u₁ x) * φ x) = ∫ s in (0 : ℝ)..t,
          ((∫ x, u s x * (Δ φ) x) - (∫ x, u' s x * (Δ (Δ φ)) x)))

/-- Definitional unfolding of `IsDampedWaveSolution`. -/
theorem isDampedWaveSolution_def (n : ℕ)
    (u₀ u₁ : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (u : ℝ → Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    IsDampedWaveSolution n u₀ u₁ u ↔
      (∃ uSob : ℝ → RealSobolevSpace n 1,
        ContinuousOn uSob (Set.Ici 0) ∧ ∀ t ≥ 0, (uSob t).toLp = u t) ∧
      (∃ u' : ℝ → Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))),
        ContinuousOn u' (Set.Ici 0) ∧ (∀ t ≥ 0, HasDerivWithinAt u (u' t) (Set.Ici 0) t) ∧
          u 0 = u₀ ∧ u' 0 = u₁ ∧ ∀ (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)) (t : ℝ), 0 ≤ t →
            (∫ x, (u' t x - u₁ x) * φ x) = ∫ s in (0 : ℝ)..t,
              ((∫ x, u s x * (Δ φ) x) - (∫ x, u' s x * (Δ (Δ φ)) x))) := by rfl

/-- Characterization of `IsDampedWaveSolution`. -/
@[grind =]
theorem isDampedWaveSolution_iff (n : ℕ)
    (u₀ u₁ : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (u : ℝ → Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    IsDampedWaveSolution n u₀ u₁ u ↔
      (∃ uSob : ℝ → RealSobolevSpace n 1,
        ContinuousOn uSob (Set.Ici 0) ∧ ∀ t ≥ 0, (uSob t).toLp = u t) ∧
      (∃ u' : ℝ → Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))),
        ContinuousOn u' (Set.Ici 0) ∧ (∀ t ≥ 0, HasDerivWithinAt u (u' t) (Set.Ici 0) t) ∧
          u 0 = u₀ ∧ u' 0 = u₁ ∧ ∀ (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)) (t : ℝ), 0 ≤ t →
            (∫ x, (u' t x - u₁ x) * φ x) = ∫ s in (0 : ℝ)..t,
              ((∫ x, u s x * (Δ φ) x) - (∫ x, u' s x * (Δ (Δ φ)) x))) := by rfl

variable {n : ℕ} {u₀ u₁ v₀ v₁ : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))}
  {u v : ℝ → Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))}

/-- Any genuine mild solution lies in $H^1(\mathbb{R}^n)$ at every $t \ge 0$. -/
theorem IsDampedWaveSolution.memSobolevPaper_one (hu : IsDampedWaveSolution n u₀ u₁ u)
    {t : ℝ} (ht : 0 ≤ t) : MemSobolevPaper n 1 (u t) := by
  obtain ⟨⟨uSob, _, huSob⟩, _⟩ := (isDampedWaveSolution_def n u₀ u₁ u).1 hu
  rw [← huSob t ht]; exact (uSob t).mem

/-- Any genuine mild solution has initial displacement $u_0 \in H^1(\mathbb{R}^n)$. -/
theorem IsDampedWaveSolution.memSobolevPaper_initial (hu : IsDampedWaveSolution n u₀ u₁ u) :
    MemSobolevPaper n 1 u₀ := by
  obtain ⟨_, ⟨_, _, _, hu0, _, _⟩⟩ := (isDampedWaveSolution_def n u₀ u₁ u).1 hu
  rw [← hu0]; exact hu.memSobolevPaper_one le_rfl

/-- Any genuine mild solution is continuous on $[0, \infty)$ in $L^2(\mathbb{R}^n)$. -/
theorem IsDampedWaveSolution.continuousOn (hu : IsDampedWaveSolution n u₀ u₁ u) :
    ContinuousOn u (Set.Ici 0) :=
  let ⟨_, ⟨_, _, hu_deriv, _, _, _⟩⟩ := (isDampedWaveSolution_def n u₀ u₁ u).1 hu
  fun t ht ↦ (hu_deriv t ht).continuousWithinAt

private lemma integrable_lp_mul_schwartz (f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)) : Integrable (fun x ↦ f x * φ x) volume := by
  refine (L2.integrable_inner f (φ.toLp 2 volume)).congr ?_
  filter_upwards [φ.coeFn_toLp 2 volume] with x hx; rw [Real.inner_apply, hx, mul_comm]

private lemma integral_sub_lp_mul_schwartz
    (f g : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)) :
    (∫ x, (f x - g x) * φ x) = (∫ x, f x * φ x) - (∫ x, g x * φ x) := by
  simp_rw [sub_mul]
  exact integral_sub (integrable_lp_mul_schwartz f φ) (integrable_lp_mul_schwartz g φ)

private lemma integral_add_lp_mul_schwartz
    (f g : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)) :
    (∫ x, (f + g) x * φ x) = (∫ x, f x * φ x) + (∫ x, g x * φ x) := by
  have hae : (fun x ↦ (f + g) x * φ x) =ᵐ[volume] fun x ↦ f x * φ x + g x * φ x := by
    filter_upwards [Lp.coeFn_add f g] with x hx; rw [hx, Pi.add_apply, add_mul]
  rw [integral_congr_ae hae]
  exact integral_add (integrable_lp_mul_schwartz f φ) (integrable_lp_mul_schwartz g φ)

private lemma integral_smul_lp_mul_schwartz (c : ℝ)
    (f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)) : (∫ x, (c • f) x * φ x) = c * (∫ x, f x * φ x) := by
  have hae : (fun x ↦ (c • f) x * φ x) =ᵐ[volume] fun x ↦ c * (f x * φ x) := by
    filter_upwards [Lp.coeFn_smul c f] with x hx; rw [hx, Pi.smul_apply, smul_eq_mul, mul_assoc]
  rw [integral_congr_ae hae, integral_const_mul]

private lemma continuousOn_integral_lp_mul_schwartz
    {f : ℝ → Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))}
    (hf : ContinuousOn f (Set.Ici 0)) (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)) :
    ContinuousOn (fun s ↦ ∫ x, f s x * φ x) (Set.Ici 0) := by
  let φLp := φ.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))
  have h_eq : (fun s ↦ ∫ x, f s x * φ x) = fun s ↦ ⟪f s, φLp⟫_ℝ := by
    ext s; rw [L2.inner_def]; refine integral_congr_ae ((φ.coeFn_toLp 2 volume).mono fun x hx ↦ ?_)
    dsimp only; rw [Real.inner_apply, hx, mul_comm]
  rw [h_eq]; exact hf.inner continuousOn_const

/-- The identically zero trajectory is a genuine mild solution for zero initial data. -/
@[simp]
theorem isDampedWaveSolution_zero (n : ℕ) :
    IsDampedWaveSolution n (0 : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) 0 0 := by
  rw [isDampedWaveSolution_def]
  refine ⟨⟨0, continuousOn_const, fun _ _ ↦ rfl⟩,
    ⟨0, continuousOn_const, fun t _ ↦ hasDerivWithinAt_const t _ 0, rfl, rfl, fun φ t _ ↦ ?_⟩⟩
  have h0 (ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)) :
      (∫ x, (0 : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) x * ψ x) = 0 := by
    rw [integral_congr_ae (μ := volume) (by
      filter_upwards [Lp.coeFn_zero ℝ 2 volume] with x hx; rw [hx, Pi.zero_apply, zero_mul]),
      integral_zero]
  simp only [Pi.zero_apply]; rw [integral_sub_lp_mul_schwartz, h0, h0, sub_self]; simp

/-- Closure of `IsDampedWaveSolution` under addition. -/
theorem IsDampedWaveSolution.add (hu : IsDampedWaveSolution n u₀ u₁ u)
    (hv : IsDampedWaveSolution n v₀ v₁ v) :
    IsDampedWaveSolution n (u₀ + v₀) (u₁ + v₁) (u + v) := by
  obtain ⟨⟨uSob, huSob_cont, huSob_eq⟩, ⟨u', hu'_cont, hu_deriv, hu0, hu'0, hu_pde⟩⟩ :=
    (isDampedWaveSolution_def n u₀ u₁ u).1 hu
  obtain ⟨⟨vSob, hvSob_cont, hvSob_eq⟩, ⟨v', hv'_cont, hv_deriv, hv0, hv'0, hv_pde⟩⟩ :=
    (isDampedWaveSolution_def n v₀ v₁ v).1 hv
  rw [isDampedWaveSolution_def]
  refine ⟨⟨uSob + vSob, huSob_cont.add hvSob_cont, fun t ht ↦ by
      simp [RealSobolevSpace.toLp_add, huSob_eq t ht, hvSob_eq t ht]⟩,
    ⟨u' + v', hu'_cont.add hv'_cont, fun t ht ↦ (hu_deriv t ht).add (hv_deriv t ht),
      by simp [hu0, hv0], by simp [hu'0, hv'0], fun φ t ht ↦ ?_⟩⟩
  have hL : (∫ x, ((u' + v') t x - (u₁ + v₁) x) * φ x) =
      (∫ x, (u' t x - u₁ x) * φ x) + (∫ x, (v' t x - v₁ x) * φ x) := by
    simp only [Pi.add_apply]; rw [integral_sub_lp_mul_schwartz, integral_add_lp_mul_schwartz,
      integral_add_lp_mul_schwartz, integral_sub_lp_mul_schwartz,
      integral_sub_lp_mul_schwartz]; ring
  have hRs (s : ℝ) : ((∫ x, (u + v) s x * (Δ φ) x) - (∫ x, (u' + v') s x * (Δ (Δ φ)) x)) =
      ((∫ x, u s x * (Δ φ) x) - (∫ x, u' s x * (Δ (Δ φ)) x)) +
      ((∫ x, v s x * (Δ φ) x) - (∫ x, v' s x * (Δ (Δ φ)) x)) := by
    simp only [Pi.add_apply]; rw [integral_add_lp_mul_schwartz, integral_add_lp_mul_schwartz]
    ring
  rw [hL]; simp_rw [hRs]; rw [intervalIntegral.integral_add]
  · rw [hu_pde φ t ht, hv_pde φ t ht]
  · exact (((continuousOn_integral_lp_mul_schwartz hu.continuousOn (Δ φ)).sub
      (continuousOn_integral_lp_mul_schwartz hu'_cont (Δ (Δ φ)))).mono
      Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc ht
  · exact (((continuousOn_integral_lp_mul_schwartz hv.continuousOn (Δ φ)).sub
      (continuousOn_integral_lp_mul_schwartz hv'_cont (Δ (Δ φ)))).mono
      Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc ht

/-- Closure of `IsDampedWaveSolution` under scalar multiplication by `ℝ`. -/
theorem IsDampedWaveSolution.smul (c : ℝ) (hu : IsDampedWaveSolution n u₀ u₁ u) :
    IsDampedWaveSolution n (c • u₀) (c • u₁) (c • u) := by
  obtain ⟨⟨uSob, huSob_cont, huSob_eq⟩, ⟨u', hu'_cont, hu_deriv, hu0, hu'0, hu_pde⟩⟩ :=
    (isDampedWaveSolution_def n u₀ u₁ u).1 hu
  rw [isDampedWaveSolution_def]
  refine ⟨⟨c • uSob, huSob_cont.const_smul c, fun t ht ↦ by
      simp [RealSobolevSpace.toLp_smul, huSob_eq t ht]⟩,
    ⟨c • u', hu'_cont.const_smul c, fun t ht ↦ (hu_deriv t ht).const_smul c,
      by simp [hu0], by simp [hu'0], fun φ t ht ↦ ?_⟩⟩
  have hL : (∫ x, ((c • u') t x - (c • u₁) x) * φ x) = c * (∫ x, (u' t x - u₁ x) * φ x) := by
    simp only [Pi.smul_apply]; rw [integral_sub_lp_mul_schwartz, integral_smul_lp_mul_schwartz,
      integral_smul_lp_mul_schwartz, integral_sub_lp_mul_schwartz]; ring
  have hRs (s : ℝ) : ((∫ x, (c • u) s x * (Δ φ) x) - (∫ x, (c • u') s x * (Δ (Δ φ)) x)) =
      c * ((∫ x, u s x * (Δ φ) x) - (∫ x, u' s x * (Δ (Δ φ)) x)) := by
    simp only [Pi.smul_apply]
    rw [integral_smul_lp_mul_schwartz, integral_smul_lp_mul_schwartz]; ring
  rw [hL]; simp_rw [hRs]; rw [intervalIntegral.integral_const_mul, hu_pde φ t ht]

/-- Closure of `IsDampedWaveSolution` under negation. -/
theorem IsDampedWaveSolution.neg (hu : IsDampedWaveSolution n u₀ u₁ u) :
    IsDampedWaveSolution n (-u₀) (-u₁) (-u) := by simpa only [neg_one_smul] using hu.smul (-1)

/-- Closure of `IsDampedWaveSolution` under subtraction. -/
theorem IsDampedWaveSolution.sub (hu : IsDampedWaveSolution n u₀ u₁ u)
    (hv : IsDampedWaveSolution n v₀ v₁ v) :
    IsDampedWaveSolution n (u₀ - v₀) (u₁ - v₁) (u - v) := by
  simpa only [sub_eq_add_neg] using hu.add hv.neg

end MildSolutionDef

/-! ### 2. Hermitian Reality Inversion and Evolution Operator Construction -/

section MildWaveConstruction

private lemma conj_bochnerPlancherelEquiv_symm {n : ℕ}
    (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    Complex.conjCLE.toContinuousLinearMap.compLpL 2 volume
        ((Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin n)) ℂ).symm g) =
      (Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin n)) ℂ).symm
        (Complex.conjCLE.toContinuousLinearMap.compLpL 2 volume
          (Lp.dilateLinearIsometryEquiv (EuclideanSpace ℝ (Fin n)) ℂ (-1) (by norm_num) g)) := by
  let E := EuclideanSpace ℝ (Fin n)
  let C : Lp ℂ 2 (volume : Measure E) →L[ℝ] Lp ℂ 2 (volume : Measure E) :=
    Complex.conjCLE.toContinuousLinearMap.compLpL 2 volume
  let D := Lp.dilateLinearIsometryEquiv E ℂ (-1) (by norm_num)
  refine DenseRange.induction_on (p := fun h ↦ C ((Lp.bochnerPlancherelEquiv E ℂ).symm h) =
      (Lp.bochnerPlancherelEquiv E ℂ).symm (C (D h)))
    (SchwartzMap.denseRange_toLpCLM (E := E) (F := ℂ) (p := 2) ENNReal.ofNat_ne_top) g
    (isClosed_eq (C.continuous.comp (Lp.bochnerPlancherelEquiv E ℂ).symm.continuous)
      ((Lp.bochnerPlancherelEquiv E ℂ).symm.continuous.comp (C.continuous.comp D.continuous)))
    fun φ ↦ ?_
  dsimp only [SchwartzMap.toLpCLM_apply]
  let φc : E → ℂ := fun ξ ↦ starRingEnd ℂ (φ (-ξ))
  have hφ₂ : MemLp (⇑φ) 2 volume := φ.memLp 2 volume
  have hφc_int : Integrable φc volume :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp (φ.integrable.comp_neg)
  have hφc₂ : MemLp φc 2 volume := Complex.conjCLE.toContinuousLinearMap.comp_memLp'
    (hφ₂.comp_measurePreserving (Measure.measurePreserving_neg volume))
  have hCD_eq : C (D (φ.toLp 2 volume)) = hφc₂.toLp φc := by
    ext1; have hqmp : QuasiMeasurePreserving (fun ξ : E ↦ (-1 : ℝ) • ξ) volume volume :=
      Measure.quasiMeasurePreserving_smul volume (by norm_num)
    filter_upwards [Complex.conjCLE.toContinuousLinearMap.coeFn_compLpL (p := 2) (μ := volume)
        (D (φ.toLp 2 volume)), Lp.coeFn_dilateLinearIsometryEquiv (-1) (by norm_num)
        (φ.toLp 2 volume), hqmp.ae_eq_comp (φ.coeFn_toLp 2 volume), hφc₂.coeFn_toLp]
      with ξ hx1 hx2 hx3 hx4
    have hsc : (|(-1 : ℝ)| ^ ((Module.finrank ℝ E : ℝ) / 2) : ℝ) = 1 := by simp
    change (C (D (φ.toLp 2 volume))) ξ = (hφc₂.toLp φc) ξ
    dsimp only [C, D] at hx1 ⊢; rw [hx1, ContinuousLinearEquiv.coe_coe, hx2, hsc, one_smul]
    dsimp only [Function.comp_apply] at hx3; rw [hx3, neg_one_smul, hx4]; simp [φc]
  ext1
  have hInv₁ := φ.integrable.coeFn_bochnerPlancherelEquiv_symm_toLp hφ₂
  rw [← Lp.ext ((φ.coeFn_toLp 2 volume).trans hφ₂.coeFn_toLp.symm)] at hInv₁; rw [hCD_eq]
  filter_upwards [Complex.conjCLE.toContinuousLinearMap.coeFn_compLpL (p := 2) (μ := volume)
      ((Lp.bochnerPlancherelEquiv E ℂ).symm (φ.toLp 2 volume)),
    hInv₁, hφc_int.coeFn_bochnerPlancherelEquiv_symm_toLp hφc₂] with x hxL hx1 hx2
  change (C ((Lp.bochnerPlancherelEquiv E ℂ).symm (φ.toLp 2 volume))) x =
    ((Lp.bochnerPlancherelEquiv E ℂ).symm (hφc₂.toLp φc)) x
  rw [hxL, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, hx1, hx2, bochnerFourierInv_def,
    bochnerFourierInv_def, Complex.real_smul, Complex.real_smul, map_mul, Complex.conj_ofReal,
    ← integral_conj]
  congr 1; rw [← integral_neg_eq_self]; refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  dsimp only [φc]; rw [smul_eq_mul, smul_eq_mul, map_mul, ← Complex.exp_conj]
  simp [inner_neg_left, Complex.conj_ofReal]

/-- If $g \in L^2(\mathbb{R}^n; \mathbb{C})$ satisfies Hermitian reflection symmetry
$g(-\xi) = \overline{g(\xi)}$ almost everywhere, then its inverse Bochner–Plancherel transform is
real-valued and `bochnerPlancherelReal` recovers $g$. -/
theorem bochnerPlancherelReal_reCLM_bochnerPlancherelEquiv_symm {n : ℕ}
    {g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))}
    (hg : (fun ξ : EuclideanSpace ℝ (Fin n) ↦ g (-ξ)) =ᵐ[volume] fun ξ ↦ starRingEnd ℂ (g ξ)) :
    bochnerPlancherelReal n (Complex.reCLM.compLp
      ((Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin n)) ℂ).symm g)) = g := by
  let E := EuclideanSpace ℝ (Fin n)
  let C : Lp ℂ 2 (volume : Measure E) →L[ℝ] Lp ℂ 2 (volume : Measure E) :=
    Complex.conjCLE.toContinuousLinearMap.compLpL 2 volume
  let F := (Lp.bochnerPlancherelEquiv E ℂ).symm g
  have hDg : Lp.dilateLinearIsometryEquiv E ℂ (-1) (by norm_num) g = C g := by
    ext1; filter_upwards [Lp.coeFn_dilateLinearIsometryEquiv (-1) (by norm_num) g,
      Complex.conjCLE.toContinuousLinearMap.coeFn_compLpL (p := 2) (μ := volume) g, hg]
      with ξ h1ξ h2ξ hgξ
    have hsc : (|(-1 : ℝ)| ^ ((Module.finrank ℝ E : ℝ) / 2) : ℝ) = 1 := by simp
    change (⇑(Lp.dilateLinearIsometryEquiv E ℂ (-1) (by norm_num) g)) ξ = (⇑(C g)) ξ
    rw [h1ξ, hsc, one_smul, neg_one_smul, h2ξ, ContinuousLinearEquiv.coe_coe,
      Complex.conjCLE_apply]; exact hgξ
  have hCCg : C (C g) = g := by
    ext1; filter_upwards [Complex.conjCLE.toContinuousLinearMap.coeFn_compLpL (p := 2)
        (μ := volume) (C g),
      Complex.conjCLE.toContinuousLinearMap.coeFn_compLpL (p := 2) (μ := volume) g]
      with ξ h1ξ h2ξ
    change (⇑(C (C g))) ξ = g ξ
    rw [h1ξ, h2ξ]; simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply,
      starRingEnd_self_apply]
  have hCF : C F = F := by
    change C ((Lp.bochnerPlancherelEquiv E ℂ).symm g) = (Lp.bochnerPlancherelEquiv E ℂ).symm g
    rw [conj_bochnerPlancherelEquiv_symm g]
    change (Lp.bochnerPlancherelEquiv E ℂ).symm (C (Lp.dilateLinearIsometryEquiv E ℂ (-1)
      (by norm_num) g)) = _; rw [hDg, hCCg]
  have hreal : Complex.ofRealCLM.compLp (Complex.reCLM.compLp F) = F := by
    ext1; have hCF_ae : (⇑(C F) : E → ℂ) =ᵐ[volume] ⇑F :=
      .of_forall (congrFun (congrArg (fun u : Lp ℂ 2 (volume : Measure E) ↦ (⇑u : E → ℂ)) hCF))
    filter_upwards [Complex.ofRealCLM.coeFn_compLp (Complex.reCLM.compLp F),
      Complex.reCLM.coeFn_compLp F,
      Complex.conjCLE.toContinuousLinearMap.coeFn_compLpL (p := 2) (μ := volume) F, hCF_ae]
      with x h1 h2 h3 h4
    rw [h1, h2, Complex.ofRealCLM_apply, Complex.reCLM_apply]
    have him : (starRingEnd ℂ (F x)).im = (F x).im := by
      rw [← Complex.conjCLE_apply, ← ContinuousLinearEquiv.coe_coe Complex.conjCLE, ← h3]
      exact congrArg Complex.im h4
    rw [Complex.conj_im] at him; exact Complex.ext rfl (by rw [Complex.ofReal_im]; linarith)
  rw [bochnerPlancherelReal_def, hreal, LinearIsometryEquiv.apply_symm_apply]

/-- Hermitian reflection symmetry of real-even linear combinations of `bochnerPlancherelReal`
transforms. -/
theorem bochnerPlancherelReal_even_comb {n : ℕ}
    {g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))}
    (u₀ u₁ : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    {c₀ c₁ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hc₀ : ∀ ξ, c₀ (-ξ) = c₀ ξ) (hc₁ : ∀ ξ, c₁ (-ξ) = c₁ ξ)
    (hg : (⇑g : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume] fun ξ ↦
      (c₀ ξ : ℂ) * (bochnerPlancherelReal n u₀) ξ + (c₁ ξ : ℂ) * (bochnerPlancherelReal n u₁) ξ) :
    (fun ξ : EuclideanSpace ℝ (Fin n) ↦ g (-ξ)) =ᵐ[volume] fun ξ ↦ starRingEnd ℂ (g ξ) := by
  have hqmp : QuasiMeasurePreserving (fun ξ : EuclideanSpace ℝ (Fin n) ↦ -ξ) volume volume :=
    (Measure.measurePreserving_neg volume).quasiMeasurePreserving
  filter_upwards [hg, hqmp.ae_eq_comp hg, bochnerPlancherelReal_neg_ae u₀,
    bochnerPlancherelReal_neg_ae u₁] with ξ hξ hnegξ hn0 hn1
  dsimp only [Function.comp_apply] at hnegξ
  rw [hnegξ, hξ, hc₀ ξ, hc₁ ξ, hn0, hn1, map_add, map_mul, map_mul,
    Complex.conj_ofReal, Complex.conj_ofReal]

private lemma continuous_waveKernel₀_freq {n : ℕ} (t : ℝ) :
    Continuous (fun ξ : EuclideanSpace ℝ (Fin n) ↦ waveKernel₀ t ξ) := by
  simpa only [Function.comp_def, id_eq] using
    (continuous_waveKernel₀ : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
      waveKernel₀ p.1 p.2).comp (continuous_const.prodMk continuous_id)

private lemma continuous_waveKernel₁_freq {n : ℕ} (t : ℝ) :
    Continuous (fun ξ : EuclideanSpace ℝ (Fin n) ↦ waveKernel₁ t ξ) := by
  simpa only [Function.comp_def, id_eq] using
    (continuous_waveKernel₁ : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
      waveKernel₁ p.1 p.2).comp (continuous_const.prodMk continuous_id)

private lemma norm_realCoeff_comb_le {c₀ c₁ M : ℝ} {a b : ℂ} (hc₀ : |c₀| ≤ M) (hc₁ : |c₁| ≤ M) :
    ‖(c₀ : ℂ) * a + (c₁ : ℂ) * b‖ ≤ M * (‖a‖ + ‖b‖) := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  linarith [mul_le_mul_of_nonneg_right hc₀ (norm_nonneg a),
    mul_le_mul_of_nonneg_right hc₁ (norm_nonneg b)]

private lemma aestronglyMeasurable_realCoeff_comb {n : ℕ}
    (u₀ u₁ : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    {c₀ c₁ : EuclideanSpace ℝ (Fin n) → ℝ} (hc₀ : Continuous c₀) (hc₁ : Continuous c₁) :
    AEStronglyMeasurable (fun ξ ↦ (c₀ ξ : ℂ) * (bochnerPlancherelReal n u₀) ξ +
      (c₁ ξ : ℂ) * (bochnerPlancherelReal n u₁) ξ) volume :=
  ((Complex.continuous_ofReal.comp hc₀).aestronglyMeasurable.mul
    (Lp.aestronglyMeasurable (bochnerPlancherelReal n u₀))).add
    ((Complex.continuous_ofReal.comp hc₁).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable (bochnerPlancherelReal n u₁)))

private lemma memLp_realCoeff_comb {n : ℕ}
    (u₀ u₁ : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    {c₀ c₁ : EuclideanSpace ℝ (Fin n) → ℝ} (hc₀ : Continuous c₀) (hc₁ : Continuous c₁)
    {M : ℝ} (hc₀_bd : ∀ ξ, |c₀ ξ| ≤ M) (hc₁_bd : ∀ ξ, |c₁ ξ| ≤ M) :
    MemLp (fun ξ ↦ (c₀ ξ : ℂ) * (bochnerPlancherelReal n u₀) ξ +
      (c₁ ξ : ℂ) * (bochnerPlancherelReal n u₁) ξ) 2 volume :=
  (((Lp.memLp (bochnerPlancherelReal n u₀)).norm.add
    (Lp.memLp (bochnerPlancherelReal n u₁)).norm).const_mul M).mono'
    (aestronglyMeasurable_realCoeff_comb u₀ u₁ hc₀ hc₁)
    (.of_forall fun ξ ↦ norm_realCoeff_comb_le (hc₀_bd ξ) (hc₁_bd ξ))

/-- Square-integrability of `waveFourierSol` on $\mathbb{R}^n$ for every $t \ge 0$. -/
theorem memLp_waveFourierSol {n : ℕ} {t : ℝ} (ht : 0 ≤ t)
    (u₀ u₁ : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    MemLp (waveFourierSol (⇑(bochnerPlancherelReal n u₀)) (⇑(bochnerPlancherelReal n u₁)) t)
      2 volume := by
  rw [show waveFourierSol (⇑(bochnerPlancherelReal n u₀)) (⇑(bochnerPlancherelReal n u₁)) t =
      fun ξ ↦ ((waveKernel₀ t ξ + (‖ξ‖ ^ 4 / 2) * waveKernel₁ t ξ : ℝ) : ℂ) *
          (bochnerPlancherelReal n u₀) ξ + (waveKernel₁ t ξ : ℂ) * (bochnerPlancherelReal n u₁) ξ
      from funext fun ξ ↦ waveFourierSol_eq_add _ _ t ξ]
  have hk0 := continuous_waveKernel₀_freq (n := n) t
  have hk1 := continuous_waveKernel₁_freq (n := n) t
  exact memLp_realCoeff_comb u₀ u₁ (hk0.add (((continuous_norm.pow 4).div_const 2).mul hk1)) hk1
    (fun ξ ↦ (abs_waveKernel₀_add_global ht ξ).trans (by linarith))
    (fun ξ ↦ (le_mul_of_one_le_left (abs_nonneg _)
      (le_add_of_nonneg_right (norm_nonneg ξ))).trans
      (one_add_norm_mul_abs_waveKernel₁_global ht ξ))

/-- The Fourier-space mild solution in $L^2(\mathbb{R}^n; \mathbb{C})$ at time $t$ (equal to
`waveFourierSol (⇑(bochnerPlancherelReal n u₀)) (⇑(bochnerPlancherelReal n u₁)) t` for $t \ge 0$,
and $0$ for $t < 0$). -/
def waveFourierLp {n : ℕ} (u₀ u₁ : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) (t : ℝ) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  if ht : 0 ≤ t then (memLp_waveFourierSol ht u₀ u₁).toLp _ else 0

/-- Definitional unfolding of `waveFourierLp`. -/
theorem waveFourierLp_def {n : ℕ}
    (u₀ u₁ : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) (t : ℝ) :
    waveFourierLp u₀ u₁ t =
      if ht : 0 ≤ t then (memLp_waveFourierSol ht u₀ u₁).toLp _ else 0 := by rfl

/-- Almost-everywhere evaluation of `waveFourierLp` for $t \ge 0$. -/
theorem coeFn_waveFourierLp {n : ℕ}
    (u₀ u₁ : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) {t : ℝ} (ht : 0 ≤ t) :
    (⇑(waveFourierLp u₀ u₁ t) : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      waveFourierSol (⇑(bochnerPlancherelReal n u₀)) (⇑(bochnerPlancherelReal n u₁)) t := by
  rw [waveFourierLp_def]; split_ifs; exact (memLp_waveFourierSol ht u₀ u₁).coeFn_toLp

/-- At $t = 0$, `waveFourierLp u₀ u₁ 0 = bochnerPlancherelReal n u₀`. -/
@[simp]
theorem waveFourierLp_zero {n : ℕ}
    (u₀ u₁ : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    waveFourierLp u₀ u₁ 0 = bochnerPlancherelReal n u₀ := by
  ext1
  exact (coeFn_waveFourierLp u₀ u₁ le_rfl).trans (.of_forall fun ξ ↦ waveFourierSol_zero _ _ ξ)

/-- The physical-space mild solution $u(t)$ in $L^2(\mathbb{R}^n)$ for initial data $(u_0, u_1)$,
constructed via the inverse Bochner–Plancherel transform of `waveFourierLp` followed by real-part
projection (whose imaginary part vanishes almost everywhere by Hermitian symmetry). -/
def mildWaveSol {n : ℕ}
    (u₀ u₁ : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) (t : ℝ) :
    Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  Complex.reCLM.compLp
    ((Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin n)) ℂ).symm (waveFourierLp u₀ u₁ t))

/-- Definitional unfolding of `mildWaveSol`. -/
theorem mildWaveSol_def {n : ℕ}
    (u₀ u₁ : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) (t : ℝ) :
    mildWaveSol u₀ u₁ t = Complex.reCLM.compLp
      ((Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin n)) ℂ).symm (waveFourierLp u₀ u₁ t)) := by
  rfl

/-- The real Bochner–Plancherel transform of `mildWaveSol u₀ u₁ t` equals `waveFourierLp u₀ u₁ t`
for every $t \ge 0$. -/
theorem bochnerPlancherelReal_mildWaveSol {n : ℕ}
    (u₀ u₁ : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) {t : ℝ} (ht : 0 ≤ t) :
    bochnerPlancherelReal n (mildWaveSol u₀ u₁ t) = waveFourierLp u₀ u₁ t := by
  rw [mildWaveSol_def]
  refine bochnerPlancherelReal_reCLM_bochnerPlancherelEquiv_symm
    (bochnerPlancherelReal_even_comb u₀ u₁
      (c₀ := fun ξ ↦ waveKernel₀ t ξ + (‖ξ‖ ^ 4 / 2) * waveKernel₁ t ξ)
      (c₁ := fun ξ ↦ waveKernel₁ t ξ)
      (fun ξ ↦ by simp [waveKernel₀_def, waveKernel₁_def])
      (fun ξ ↦ by simp [waveKernel₁_def]) ?_)
  filter_upwards [coeFn_waveFourierLp u₀ u₁ ht] with ξ hξ; rw [hξ, waveFourierSol_eq_add]

/-- Almost-everywhere Fourier representation of `mildWaveSol`: for all $t \ge 0$,
$\widehat{u}(t, \xi) = E_0(t, \xi) \widehat{u_0}(\xi) +
E_1(t, \xi)((|\xi|^4/2)\widehat{u_0}(\xi) + \widehat{u_1}(\xi))$ for almost every $\xi$. -/
theorem bochnerPlancherelReal_mildWaveSol_ae {n : ℕ}
    (u₀ u₁ : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) {t : ℝ} (ht : 0 ≤ t) :
    (⇑(bochnerPlancherelReal n (mildWaveSol u₀ u₁ t)) : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      waveFourierSol (⇑(bochnerPlancherelReal n u₀)) (⇑(bochnerPlancherelReal n u₁)) t := by
  rw [bochnerPlancherelReal_mildWaveSol u₀ u₁ ht]; exact coeFn_waveFourierLp u₀ u₁ ht

/-- Initial condition of `mildWaveSol` at $t = 0$: `mildWaveSol u₀ u₁ 0 = u₀`. -/
@[simp]
theorem mildWaveSol_zero {n : ℕ}
    (u₀ u₁ : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) : mildWaveSol u₀ u₁ 0 = u₀ := by
  apply (bochnerPlancherelReal n).injective
  rw [bochnerPlancherelReal_mildWaveSol u₀ u₁ le_rfl, waveFourierLp_zero]

private lemma norm_add_sq_le_two {E : Type*} [NormedAddCommGroup E] (a b : E) :
    ‖a + b‖ ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  nlinarith [sq_nonneg (‖a‖ - ‖b‖), pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2]

private lemma one_add_rpow_mul_waveKernel₁_sq_le {n : ℕ} {l t : ℝ} (hl : 0 ≤ l) (ht : 0 ≤ t)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    (1 + ‖ξ‖ ^ (2 * (l + 1))) * |waveKernel₁ t ξ| ^ 2 ≤
      9 * (1 + t) ^ 2 * (1 + ‖ξ‖ ^ (2 * l)) := by
  have hk1_le : |waveKernel₁ t ξ| ≤ 3 * (1 + t) :=
    (le_mul_of_one_le_left (abs_nonneg _) (le_add_of_nonneg_right (norm_nonneg ξ))).trans
      (one_add_norm_mul_abs_waveKernel₁_global ht ξ)
  have hk1_sq : |waveKernel₁ t ξ| ^ 2 ≤ 9 * (1 + t) ^ 2 := by
    nlinarith [pow_le_pow_left₀ (abs_nonneg _) hk1_le 2]
  have hmain : ‖ξ‖ ^ (2 * (l + 1)) * |waveKernel₁ t ξ| ^ 2 ≤ 9 * (1 + t) ^ 2 * ‖ξ‖ ^ (2 * l) := by
    by_cases hξ : ‖ξ‖ = 0
    · rw [hξ, Real.zero_rpow (by linarith), zero_mul]
      exact mul_nonneg (by positivity) (Real.rpow_nonneg le_rfl _)
    · have hξ_pos : 0 < ‖ξ‖ := lt_of_le_of_ne (norm_nonneg ξ) (Ne.symm hξ)
      have hsplit : ‖ξ‖ ^ (2 * (l + 1)) = ‖ξ‖ ^ (2 * l) * ‖ξ‖ ^ 2 := by
        rw [show 2 * (l + 1) = 2 * l + (2 : ℕ) by push_cast; ring,
          Real.rpow_add hξ_pos, Real.rpow_natCast]
      have hterm : ‖ξ‖ ^ 2 * |waveKernel₁ t ξ| ^ 2 ≤ 9 * (1 + t) ^ 2 := by
        have h1 := mul_le_mul (norm_sq_mul_abs_waveKernel₁_global ht ξ) hk1_le
          (abs_nonneg _) (by positivity)
        nlinarith [sq_nonneg (1 + t)]
      rw [hsplit, mul_assoc]
      exact (mul_le_mul_of_nonneg_left hterm (Real.rpow_nonneg hξ_pos.le _)).trans_eq (by ring)
  linarith [hk1_sq, hmain]

/-- Pointwise Sobolev multiplier bound for `waveFourierSol` when $l \ge 0$ and $t \ge 0$. -/
theorem waveFourierSol_sobolev_pointwise_le {n : ℕ} {l t : ℝ} (hl : 0 ≤ l) (ht : 0 ≤ t)
    (u₀hat u₁hat : EuclideanSpace ℝ (Fin n) → ℂ) (ξ : EuclideanSpace ℝ (Fin n)) :
    (1 + ‖ξ‖ ^ (2 * (l + 1))) * ‖waveFourierSol u₀hat u₁hat t ξ‖ ^ 2 ≤
      2 * ((2 * (1 + t)) ^ 2 * ((1 + ‖ξ‖ ^ (2 * (l + 1))) * ‖u₀hat ξ‖ ^ 2) +
        9 * (1 + t) ^ 2 * ((1 + ‖ξ‖ ^ (2 * l)) * ‖u₁hat ξ‖ ^ 2)) := by
  rw [waveFourierSol_eq_add]
  have ha0 := pow_le_pow_left₀ (abs_nonneg _) (abs_waveKernel₀_add_global ht ξ) 2
  have hadd_sq := norm_add_sq_le_two
    (((waveKernel₀ t ξ + (‖ξ‖ ^ 4 / 2) * waveKernel₁ t ξ : ℝ) : ℂ) * u₀hat ξ)
    ((waveKernel₁ t ξ : ℂ) * u₁hat ξ)
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, mul_pow, mul_pow] at hadd_sq
  have hmul1 := mul_le_mul_of_nonneg_left hadd_sq (by positivity : 0 ≤ 1 + ‖ξ‖ ^ (2 * (l + 1)))
  nlinarith [mul_le_mul_of_nonneg_right ha0 (by positivity : 0 ≤ (1 + ‖ξ‖ ^ (2 * (l + 1))) *
      ‖u₀hat ξ‖ ^ 2),
    mul_le_mul_of_nonneg_right (one_add_rpow_mul_waveKernel₁_sq_le hl ht ξ) (sq_nonneg ‖u₁hat ξ‖)]

/-- Sobolev regularity propagation for the mild solution: if $l \ge 0$,
$u_0 \in H^{l+1}(\mathbb{R}^n)$, $u_1 \in H^l(\mathbb{R}^n)$, and $t \ge 0$, then
`mildWaveSol u₀ u₁ t` belongs to $H^{l+1}(\mathbb{R}^n)$. -/
theorem memSobolevPaper_mildWaveSol {n : ℕ} {l : ℝ} (hl : 0 ≤ l)
    {u₀ u₁ : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))}
    (hu₀ : MemSobolevPaper n (l + 1) u₀) (hu₁ : MemSobolevPaper n l u₁)
    {t : ℝ} (ht : 0 ≤ t) : MemSobolevPaper n (l + 1) (mildWaveSol u₀ u₁ t) := by
  let u₀hat := ⇑(bochnerPlancherelReal n u₀); let u₁hat := ⇑(bochnerPlancherelReal n u₁)
  rw [memSobolevPaper_def]
  refine Integrable.mono'
    (((((memSobolevPaper_def n (l + 1) u₀).1 hu₀).const_mul ((2 * (1 + t)) ^ 2)).add
      (((memSobolevPaper_def n l u₁).1 hu₁).const_mul (9 * (1 + t) ^ 2))).const_mul 2)
    (((measurable_const.add (continuous_norm.measurable.pow_const _)).aestronglyMeasurable).mul
      ((Lp.aestronglyMeasurable (bochnerPlancherelReal n (mildWaveSol u₀ u₁ t))).norm.pow 2)) ?_
  filter_upwards [bochnerPlancherelReal_mildWaveSol_ae u₀ u₁ ht] with ξ hξ
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (sq_nonneg _)), hξ]
  exact waveFourierSol_sobolev_pointwise_le hl ht u₀hat u₁hat ξ

end MildWaveConstruction

end Papers.arxiv_1907_09299
