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

/-!
# Initial-Data Norm $I^{l,\gamma}(u_0, u_1)$ and Gaussian Non-Vacuity Witnesses

Initial-data norm $I^{l,\gamma}(u_0, u_1) = \|u_0\|_{H^{l+1}} + \|u_1\|_{H^l} +
\|u_0\|_{1,\gamma} + \|u_1\|_{1,\gamma+1}$ (Section 2, item 8 of
`main.tex`, `arXiv:1907.09299`), together with multidimensional
Gaussian witnesses showing joint non-vacuity of the Sobolev and weighted-$L^1$ hypotheses.

## Main declarations

* `Papers.arxiv_1907_09299.dataNormI`: initial-data norm $I^{l,\gamma}(u_0, u_1)$ and its
  nonnegativity, domination, homogeneity, and triangle-inequality lemmas.
* `Papers.arxiv_1907_09299.gaussianLp`, `Papers.arxiv_1907_09299.bochnerFourier_gaussian`,
  `Papers.arxiv_1907_09299.exists_memSobolevPaper_memL1Weighted_pos`,
  `Papers.arxiv_1907_09299.exists_dataNormI_pos`: Gaussian non-vacuity witnesses in every
  dimension $n \in \mathbb{N}$.

## Source correspondence

* `main.tex` (`arXiv:1907.09299v1`), Section 2, Item 8.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter FourierTransform MeasureTheory Topology
open scoped ENNReal Real

namespace Papers.arxiv_1907_09299

/-! ### 1. Initial Data Norm $I^{l,\gamma}(u_0, u_1)$ -/

section DataNorm

variable {n : ℕ} {l γ : ℝ} {u₀ u₁ v₀ v₁ : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))}

/-- Combined Sobolev and weighted-$L^1$ initial-data norm:
$I^{l,\gamma}(u_0, u_1) = \|u_0\|_{H^{l+1}} + \|u_1\|_{H^l} + \|u_0\|_{1,\gamma}
+ \|u_1\|_{1,\gamma+1}$. -/
def dataNormI (n : ℕ) (l γ : ℝ)
    (u₀ u₁ : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) : ℝ :=
  sobolevNorm n (l + 1) u₀ + sobolevNorm n l u₁ +
    l1WeightedNorm n γ (⇑u₀) + l1WeightedNorm n (γ + 1) (⇑u₁)

/-- Definitional unfolding of `dataNormI`. -/
theorem dataNormI_def (n : ℕ) (l γ : ℝ)
    (u₀ u₁ : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    dataNormI n l γ u₀ u₁ =
      sobolevNorm n (l + 1) u₀ + sobolevNorm n l u₁ +
        l1WeightedNorm n γ (⇑u₀) + l1WeightedNorm n (γ + 1) (⇑u₁) := by rfl

/-- Nonnegativity of `dataNormI`. -/
theorem dataNormI_nonneg (n : ℕ) (l γ : ℝ)
    (u₀ u₁ : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    0 ≤ dataNormI n l γ u₀ u₁ := by
  rw [dataNormI_def]
  exact add_nonneg (add_nonneg (add_nonneg (sobolevNorm_nonneg n (l + 1) u₀)
    (sobolevNorm_nonneg n l u₁)) (l1WeightedNorm_nonneg n γ (⇑u₀)))
    (l1WeightedNorm_nonneg n (γ + 1) (⇑u₁))

/-- Upper bound on the component Sobolev norms by `dataNormI`. -/
theorem sobolevNorm_le_dataNormI (n : ℕ) (l γ : ℝ)
    (u₀ u₁ : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    sobolevNorm n (l + 1) u₀ ≤ dataNormI n l γ u₀ u₁ ∧
      sobolevNorm n l u₁ ≤ dataNormI n l γ u₀ u₁ := by
  have h1 := sobolevNorm_nonneg n (l + 1) u₀; have h2 := sobolevNorm_nonneg n l u₁
  have h3 := l1WeightedNorm_nonneg n γ (⇑u₀); have h4 := l1WeightedNorm_nonneg n (γ + 1) (⇑u₁)
  rw [dataNormI_def]; exact ⟨by linarith, by linarith⟩

/-- Upper bound on the component weighted $L^1$ norms by `dataNormI`. -/
theorem l1WeightedNorm_le_dataNormI (n : ℕ) (l γ : ℝ)
    (u₀ u₁ : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    l1WeightedNorm n γ (⇑u₀) ≤ dataNormI n l γ u₀ u₁ ∧
      l1WeightedNorm n (γ + 1) (⇑u₁) ≤ dataNormI n l γ u₀ u₁ := by
  have h1 := sobolevNorm_nonneg n (l + 1) u₀; have h2 := sobolevNorm_nonneg n l u₁
  have h3 := l1WeightedNorm_nonneg n γ (⇑u₀); have h4 := l1WeightedNorm_nonneg n (γ + 1) (⇑u₁)
  rw [dataNormI_def]; exact ⟨by linarith, by linarith⟩

/-- Upper bound on the $L^2$ norms of initial data by `dataNormI`. -/
theorem norm_le_dataNormI (hu₀ : MemSobolevPaper n (l + 1) u₀)
    (hu₁ : MemSobolevPaper n l u₁) (γ : ℝ) :
    ‖u₀‖ ≤ dataNormI n l γ u₀ u₁ ∧ ‖u₁‖ ≤ dataNormI n l γ u₀ u₁ :=
  ⟨(norm_toLp_le_sobolevNorm hu₀).trans (sobolevNorm_le_dataNormI n l γ u₀ u₁).1,
   (norm_toLp_le_sobolevNorm hu₁).trans (sobolevNorm_le_dataNormI n l γ u₀ u₁).2⟩

/-- The initial-data norm vanishes on `(0, 0)`. -/
@[simp] theorem dataNormI_zero (n : ℕ) (l γ : ℝ) :
    dataNormI n l γ (0 : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) 0 = 0 := by
  rw [dataNormI_def, sobolevNorm_zero, sobolevNorm_zero]
  simp_rw [l1WeightedNorm_congr_ae (Lp.coeFn_zero ℝ 2 volume)]; simp

/-- Negation invariance of `dataNormI`. -/
@[simp] theorem dataNormI_neg (n : ℕ) (l γ : ℝ)
    (u₀ u₁ : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    dataNormI n l γ (-u₀) (-u₁) = dataNormI n l γ u₀ u₁ := by
  rw [dataNormI_def, dataNormI_def, sobolevNorm_neg, sobolevNorm_neg,
    l1WeightedNorm_congr_ae (Lp.coeFn_neg u₀), l1WeightedNorm_neg,
    l1WeightedNorm_congr_ae (Lp.coeFn_neg u₁), l1WeightedNorm_neg]

/-- Absolute homogeneity of `dataNormI` under real scaling. -/
@[simp] theorem dataNormI_smul (n : ℕ) (l γ c : ℝ)
    (u₀ u₁ : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    dataNormI n l γ (c • u₀) (c • u₁) = |c| * dataNormI n l γ u₀ u₁ := by
  rw [dataNormI_def, dataNormI_def, sobolevNorm_smul, sobolevNorm_smul,
    l1WeightedNorm_congr_ae (Lp.coeFn_smul c u₀), l1WeightedNorm_smul,
    l1WeightedNorm_congr_ae (Lp.coeFn_smul c u₁), l1WeightedNorm_smul]; ring

/-- Triangle inequality for `dataNormI` on admissible initial-data pairs. -/
theorem dataNormI_add_le
    (hu₀ : MemSobolevPaper n (l + 1) u₀) (hv₀ : MemSobolevPaper n (l + 1) v₀)
    (hu₁ : MemSobolevPaper n l u₁) (hv₁ : MemSobolevPaper n l v₁)
    (hu₀_w : MemL1Weighted n γ (⇑u₀)) (hv₀_w : MemL1Weighted n γ (⇑v₀))
    (hu₁_w : MemL1Weighted n (γ + 1) (⇑u₁)) (hv₁_w : MemL1Weighted n (γ + 1) (⇑v₁)) :
    dataNormI n l γ (u₀ + v₀) (u₁ + v₁) ≤ dataNormI n l γ u₀ u₁ + dataNormI n l γ v₀ v₁ := by
  rw [dataNormI_def, dataNormI_def, dataNormI_def,
    l1WeightedNorm_congr_ae (Lp.coeFn_add u₀ v₀), l1WeightedNorm_congr_ae (Lp.coeFn_add u₁ v₁)]
  have h1 := sobolevNorm_add_le hu₀ hv₀; have h2 := sobolevNorm_add_le hu₁ hv₁
  have h3 := l1WeightedNorm_add_le hu₀_w hv₀_w; have h4 := l1WeightedNorm_add_le hu₁_w hv₁_w
  linarith

end DataNorm

/-! ### 2. Radial Gaussian Non-Vacuity Witnesses -/

section Witnesses

private lemma one_le_one_add_norm {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : 1 ≤ 1 + ‖x‖ :=
  le_add_of_nonneg_right (norm_nonneg x)

private lemma one_add_norm_pos {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : 0 < 1 + ‖x‖ :=
  lt_of_lt_of_le zero_lt_one (one_le_one_add_norm x)

private lemma gaussian_eq_wholeSpaceGaussian (n : ℕ) :
    (fun x : EuclideanSpace ℝ (Fin n) ↦ Real.exp (-(‖x‖ ^ 2) / 2)) =
      TauCeti.PDE.wholeSpaceGaussian (d := n) 1 (1 / 2) := by
  ext x; rw [TauCeti.PDE.wholeSpaceGaussian_apply]; ring_nf

private lemma memLp_two_gaussian (n : ℕ) :
    MemLp (fun x : EuclideanSpace ℝ (Fin n) ↦ Real.exp (-(‖x‖ ^ 2) / 2)) 2 volume := by
  rw [gaussian_eq_wholeSpaceGaussian n]
  exact TauCeti.PDE.memLp_two_wholeSpaceGaussian 1 (by norm_num)

/-- Weighted $L^{1,\gamma}(\mathbb{R}^n)$ membership of $x \mapsto e^{-\|x\|^2 / 2}$ for every
$\gamma \in \mathbb{R}$. -/
theorem memL1Weighted_gaussian (n : ℕ) (γ : ℝ) :
    MemL1Weighted n γ (fun x : EuclideanSpace ℝ (Fin n) ↦ Real.exp (-(‖x‖ ^ 2) / 2)) := by
  rw [memL1Weighted_iff_memWeightedL1, gaussian_eq_wholeSpaceGaussian n]
  exact TauCeti.PDE.memWeightedL1_wholeSpaceGaussian γ 1 (by norm_num)

/-- Strict positivity of `l1WeightedNorm` on the standard multidimensional Gaussian
for all $\gamma \ge 0$ and all dimensions $n \in \mathbb{N}$. -/
theorem l1WeightedNorm_gaussian_pos (n : ℕ) {γ : ℝ} (hγ : 0 ≤ γ) :
    0 < l1WeightedNorm n γ (fun x : EuclideanSpace ℝ (Fin n) ↦ Real.exp (-(‖x‖ ^ 2) / 2)) := by
  have hint_pos : 0 < ∫ x : EuclideanSpace ℝ (Fin n), Real.exp (-(‖x‖ ^ 2) / 2) := by
    rw [gaussian_eq_wholeSpaceGaussian n, TauCeti.PDE.integral_wholeSpaceGaussian 1 (by norm_num),
      one_mul]
    exact Real.rpow_pos_of_pos (div_pos Real.pi_pos (by norm_num)) _
  have hzero_eq :
      l1WeightedNorm n 0 (fun x : EuclideanSpace ℝ (Fin n) ↦ Real.exp (-(‖x‖ ^ 2) / 2)) =
        ∫ x : EuclideanSpace ℝ (Fin n), Real.exp (-(‖x‖ ^ 2) / 2) := by
    rw [l1WeightedNorm_zero_eq]
    exact integral_congr_ae (.of_forall fun x ↦ Real.norm_of_nonneg (Real.exp_nonneg _))
  have hmono := l1WeightedNorm_mono hγ (memL1Weighted_gaussian n γ)
  linarith

/-- Explicit Bochner–Fourier fixed-point identity for the standard multidimensional Gaussian:
$\mathcal{F}_{\mathrm{B}}(e^{-\|x\|^2/2})(\xi) = e^{-\|\xi\|^2/2}$ on $\mathbb{R}^n$. -/
theorem bochnerFourier_gaussian (n : ℕ) (ξ : EuclideanSpace ℝ (Fin n)) :
    bochnerFourier (fun x : EuclideanSpace ℝ (Fin n) ↦
      (Real.exp (-(‖x‖ ^ 2) / 2) : ℂ)) ξ =
      Complex.exp (-((‖ξ‖ ^ 2 : ℝ) : ℂ) / 2) := by
  rw [bochnerFourier_eq_smul_fourier]
  have hfun : (fun x : EuclideanSpace ℝ (Fin n) ↦ (Real.exp (-(‖x‖ ^ 2) / 2) : ℂ)) =
      fun x ↦ Complex.exp (-(1 / 2 : ℂ) * (‖x‖ : ℂ) ^ 2) := by
    ext x; rw [Complex.ofReal_exp]; congr 1; push_cast; ring
  rw [hfun, fourier_gaussian_innerProductSpace (V := EuclideanSpace ℝ (Fin n))
    (b := (1 / 2 : ℂ)) (by norm_num) ((2 * Real.pi)⁻¹ • ξ), finrank_euclideanSpace_fin]
  have hpi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hdiv : (Real.pi : ℂ) / (1 / 2 : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; field_simp
  have hnorm : ‖(2 * Real.pi)⁻¹ • ξ‖ ^ 2 = (2 * Real.pi)⁻¹ ^ 2 * ‖ξ‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 hpi_pos).le, mul_pow]
  have hexp : -(Real.pi : ℂ) ^ 2 * ((‖(2 * Real.pi)⁻¹ • ξ‖ : ℂ) ^ 2) / (1 / 2 : ℂ) =
      -((‖ξ‖ ^ 2 : ℝ) : ℂ) / 2 := by
    rw [← Complex.ofReal_pow (‖(2 * Real.pi)⁻¹ • ξ‖) 2, hnorm]; push_cast
    field_simp [Real.pi_ne_zero]
  have hsc : ((2 : ℂ) * Real.pi) ^ (-(n : ℂ) / 2) * ((2 : ℂ) * Real.pi) ^ ((n : ℂ) / 2) = 1 := by
    rw [← Complex.cpow_add _ _ (by norm_cast; positivity),
      show (-(n : ℂ) / 2) + (n : ℂ) / 2 = 0 by ring, Complex.cpow_zero]
  rw [hdiv, hexp, Complex.real_smul, ← mul_assoc, Complex.ofReal_cpow hpi_pos.le]
  push_cast; rw [hsc, one_mul]

/-- Standard multidimensional Gaussian $x \mapsto e^{-\|x\|^2/2}$ bundled in $L^2(\mathbb{R}^n)$. -/
def gaussianLp (n : ℕ) : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  (memLp_two_gaussian n).toLp (fun x : EuclideanSpace ℝ (Fin n) ↦ Real.exp (-(‖x‖ ^ 2) / 2))

/-- Almost-everywhere evaluation of `gaussianLp`. -/
theorem coeFn_gaussianLp (n : ℕ) :
    (⇑(gaussianLp n) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume]
      fun x ↦ Real.exp (-(‖x‖ ^ 2) / 2) :=
  (memLp_two_gaussian n).coeFn_toLp

/-- Sobolev membership of `gaussianLp n` in `MemSobolevPaper n p` for every $p \ge 0$. -/
theorem memSobolevPaper_gaussian (n : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    MemSobolevPaper n p (gaussianLp n) := by
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ Real.exp (-(‖x‖ ^ 2) / 2)
  have hg_int : Integrable (⇑(gaussianLp n)) volume :=
    ((memL1Weighted_gaussian n 0).integrable le_rfl).congr (coeFn_gaussianLp n).symm
  have hcongr : (fun x ↦ ((gaussianLp n) x : ℂ)) =ᵐ[volume] fun x ↦ (g x : ℂ) :=
    (coeFn_gaussianLp n).mono fun x hx ↦ by dsimp only; rw [hx]
  have hF : (⇑(bochnerPlancherelReal n (gaussianLp n)) : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      bochnerFourier (fun x ↦ (g x : ℂ)) :=
    (coeFn_bochnerPlancherelReal_of_integrable hg_int).trans (.of_forall fun ξ ↦ by
      rw [bochnerFourier_eq_smul_fourier, bochnerFourier_eq_smul_fourier,
        Real.fourier_congr_ae hcongr])
  have hintegrand :
      (fun ξ : EuclideanSpace ℝ (Fin n) ↦
        (1 + ‖ξ‖ ^ (2 * p)) * ‖(bochnerPlancherelReal n (gaussianLp n)) ξ‖ ^ 2) =ᵐ[volume]
        fun ξ : EuclideanSpace ℝ (Fin n) ↦
          (1 + ‖ξ‖ ^ (2 * p)) * Real.exp (-‖ξ‖ ^ 2) := by
    refine hF.mono fun ξ hξ ↦ ?_
    dsimp only; rw [hξ, bochnerFourier_gaussian]; congr 1
    rw [show -((‖ξ‖ ^ 2 : ℝ) : ℂ) / 2 = ((-‖ξ‖ ^ 2 / 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_exp_ofReal, ← Real.exp_nat_mul]
    congr 1; ring
  rw [memSobolevPaper_def, integrable_congr hintegrand]
  have hw_int : Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      (1 + ‖ξ‖) ^ (2 * p) * TauCeti.PDE.wholeSpaceGaussian (d := n) 1 1 ξ) volume :=
    (memL1Weighted_iff n (2 * p) _).1 ((memL1Weighted_iff_memWeightedL1 n (2 * p) _).2
      (TauCeti.PDE.memWeightedL1_wholeSpaceGaussian (d := n) (2 * p) 1 zero_lt_one))
  have hmeas : AEStronglyMeasurable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      (1 + ‖ξ‖ ^ (2 * p)) * Real.exp (-‖ξ‖ ^ 2)) volume :=
    ((measurable_const.add (continuous_norm.measurable.pow_const (2 * p))).mul
      (Real.continuous_exp.measurable.comp
        (continuous_norm.pow 2).neg.measurable)).aestronglyMeasurable
  refine (hw_int.norm.const_mul 2).mono' hmeas (.of_forall fun ξ ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (Real.exp_nonneg _)),
    TauCeti.PDE.wholeSpaceGaussian_apply, norm_mul, norm_mul,
    Real.norm_of_nonneg (Real.rpow_nonneg (one_add_norm_pos ξ).le (2 * p)), norm_one, one_mul,
    Real.norm_of_nonneg (Real.exp_nonneg _), neg_one_mul]
  have h1 : 1 ≤ (1 + ‖ξ‖) ^ (2 * p) := Real.one_le_rpow (one_le_one_add_norm ξ) (by positivity)
  have h2 : ‖ξ‖ ^ (2 * p) ≤ (1 + ‖ξ‖) ^ (2 * p) :=
    Real.rpow_le_rpow (norm_nonneg ξ) (le_add_of_nonneg_left zero_le_one) (by positivity)
  calc (1 + ‖ξ‖ ^ (2 * p)) * Real.exp (-‖ξ‖ ^ 2)
      ≤ (2 * (1 + ‖ξ‖) ^ (2 * p)) * Real.exp (-‖ξ‖ ^ 2) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _)
    _ = 2 * ((1 + ‖ξ‖) ^ (2 * p) * Real.exp (-‖ξ‖ ^ 2)) := by ring

/-- Strict positivity of `sobolevNorm` on `gaussianLp n` for all $p \ge 0$ and all
dimensions $n \in \mathbb{N}$. -/
theorem sobolevNorm_gaussian_pos (n : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    0 < sobolevNorm n p (gaussianLp n) := by
  have hne : gaussianLp n ≠ 0 := fun h0 ↦ by
    have hae := (coeFn_gaussianLp n).symm.trans (h0 ▸ Lp.coeFn_zero ℝ 2 volume)
    rw [gaussian_eq_wholeSpaceGaussian n] at hae
    exact TauCeti.PDE.not_ae_eq_zero_wholeSpaceGaussian one_ne_zero (by norm_num) hae
  exact (norm_pos_iff.2 hne).trans_le (norm_toLp_le_sobolevNorm (memSobolevPaper_gaussian n hp))

/-- Joint non-vacuity witness for `MemSobolevPaper` and `MemL1Weighted`
in every dimension $n \in \mathbb{N}$ and all orders $p \ge 0$, $\gamma \ge 0$. -/
theorem exists_memSobolevPaper_memL1Weighted_pos (n : ℕ) {p γ : ℝ} (hp : 0 ≤ p) (hγ : 0 ≤ γ) :
    ∃ f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))),
      MemSobolevPaper n p f ∧ MemL1Weighted n γ (⇑f) ∧
        0 < sobolevNorm n p f ∧ 0 < l1WeightedNorm n γ (⇑f) := by
  have hmem : MemL1Weighted n γ (⇑(gaussianLp n)) :=
    (memL1Weighted_gaussian n γ).congr_ae (coeFn_gaussianLp n).symm
  have hpos : 0 < l1WeightedNorm n γ (⇑(gaussianLp n)) := by
    rw [l1WeightedNorm_congr_ae (coeFn_gaussianLp n)]; exact l1WeightedNorm_gaussian_pos n hγ
  exact ⟨gaussianLp n, memSobolevPaper_gaussian n hp, hmem, sobolevNorm_gaussian_pos n hp, hpos⟩

/-- Joint non-vacuity witness for the initial-data norm `dataNormI` in every
dimension $n \in \mathbb{N}$ and all $l \ge 0$, $\gamma \ge 0$. -/
theorem exists_dataNormI_pos (n : ℕ) {l γ : ℝ} (hl : 0 ≤ l) (hγ : 0 ≤ γ) :
    ∃ u₀ u₁ : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))),
      MemSobolevPaper n (l + 1) u₀ ∧ MemSobolevPaper n l u₁ ∧
        MemL1Weighted n γ (⇑u₀) ∧ MemL1Weighted n (γ + 1) (⇑u₁) ∧
        0 < dataNormI n l γ u₀ u₁ := by
  obtain ⟨u₀, hu₀_s, hu₀_w, hu₀_spos, _⟩ :=
    exists_memSobolevPaper_memL1Weighted_pos n (by linarith : 0 ≤ l + 1) hγ
  obtain ⟨u₁, hu₁_s, hu₁_w, _, _⟩ :=
    exists_memSobolevPaper_memL1Weighted_pos n hl (by linarith : 0 ≤ γ + 1)
  exact ⟨u₀, u₁, hu₀_s, hu₁_s, hu₀_w, hu₁_w,
    hu₀_spos.trans_le (sobolevNorm_le_dataNormI n l γ u₀ u₁).1⟩

end Witnesses

end Papers.arxiv_1907_09299
