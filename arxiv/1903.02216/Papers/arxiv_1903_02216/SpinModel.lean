module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lê Văn Thành, Nguyen Ngoc Tu, "Error bounds
   in normal approximation for the squared-length of total spin in the mean field classical
   $N$-vector models", arXiv:1903.02216, https://arxiv.org/abs/1903.02216, DOI:
   https://doi.org/10.1214/19-ECP218. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.RatioDerivative
public import PaperLib.Probability.SteinMethod.ExchangeablePair.Defs
public import Papers.arxiv_1903_02216.VonMisesFisher
public import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Mean-Field Classical $N$-Vector Spin Model and Glauber Exchangeable Pair

Formalizes the configuration space $\Omega_n = (\mathbb{S}^{N-1})^n$, product measure $P_n$,
total spin $S_n$, mean-field Hamiltonian $H_n$, partition function $Z_{n,\beta}$, Gibbs measure
$P_{n,\beta}$, unique spontaneous magnetization $b > 0$ solving $x - \beta f(x) = 0$ for
$\beta > N$, rescaled squared-length fluctuation $W_n$, limiting variance $B^2 > 0$, and the
Glauber/heat-bath exchangeable pair $(W_n, W_n')$ together with single-site and two-site
von Mises–Fisher conditioning identities.

## Main declarations

* `Papers.arxiv_1903_02216.SpinConfig`, `Papers.arxiv_1903_02216.uniformSpinMeasure`,
  `Papers.arxiv_1903_02216.totalSpin`, `Papers.arxiv_1903_02216.hamiltonian`,
  `Papers.arxiv_1903_02216.partitionFunction`, `Papers.arxiv_1903_02216.gibbsMeasure`:
  mean-field classical $N$-vector model on $\Omega_n = (\mathbb{S}^{N-1})^n$.
* `Papers.arxiv_1903_02216.besselRatio`, `Papers.arxiv_1903_02216.existsUnique_spontaneousMag`,
  `Papers.arxiv_1903_02216.spontaneousMag`: modified Bessel ratio $f(x) = A_{N/2 - 1}(x)$ and
  unique positive solution $b > 0$ to $x - \beta f(x) = 0$ in the supercritical regime $\beta > N$.
* `Papers.arxiv_1903_02216.scaledSpinSqFluct`, `Papers.arxiv_1903_02216.asymptoticVariance`,
  `Papers.arxiv_1903_02216.asymptoticVariance_pos`: rescaled fluctuation $W_n$ and positivity
  of the limiting variance $B^2 > 0$.
* `Papers.arxiv_1903_02216.GibbsStepSpace`, `Papers.arxiv_1903_02216.gibbsStepMeasure`,
  `Papers.arxiv_1903_02216.gibbs_step_exchangeablePair`,
  `Papers.arxiv_1903_02216.integral_gibbsStepMeasure_eq`: Glauber/heat-bath exchangeable pair
  $(W_n, W_n')$ and single-site von Mises–Fisher disintegration.

## Source correspondence

* Section 1 (`main.tex`, lines 163–262):
  - Lines 163–178: `SpinConfig`, `uniformSpinMeasure`, `totalSpin`, `hamiltonian`,
    `partitionFunction`, `gibbsMeasure`.
  - , , , :
    `besselRatio`, `besselRatio_div_strictAnti`, `tendsto_besselRatio_div_zero`,
    `tendsto_besselRatio_div_atTop`, `existsUnique_spontaneousMag`, `spontaneousMag`.
  - , : `scaledSpinSqFluct`, `asymptoticVariance`,
    `asymptoticVariance_pos`.
  - : `GibbsStepSpace`, `gibbsStepMeasure`, `stepConfig`,
    `scaledSpinSqFluct'`, `gibbs_step_exchangeablePair`.
* Section 2:
  `cavitySpin`, `twoCavitySpin`, `twoSite_vmf_exchange_bound`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal InnerProductSpace NNReal Real Topology

namespace Papers.arxiv_1903_02216

/-! ### Configuration Space, Hamiltonian, and Gibbs Measure -/

section GibbsModel

/-- Spin configuration space $\Omega_n = (\mathbb{S}^{N-1})^n$ on $n$ complete-graph vertices. -/
abbrev SpinConfig (N n : ℕ) := Fin n → SpherePoint N

/-- Uniform product probability measure $P_n = \mu \times \cdots \times \mu$ on $\Omega_n$. -/
@[expose] def uniformSpinMeasure (N n : ℕ) : Measure (SpinConfig N n) :=
  Measure.pi fun _ : Fin n ↦ sphereUniformMeasure N

/-- Definitional unfolding of `uniformSpinMeasure`. -/
theorem uniformSpinMeasure_def (N n : ℕ) :
    uniformSpinMeasure N n = Measure.pi fun _ : Fin n ↦ sphereUniformMeasure N := rfl

instance instIsProbabilityMeasureUniformSpinMeasure (N n : ℕ) [NeZero N] :
    IsProbabilityMeasure (uniformSpinMeasure N n) := by
  rw [uniformSpinMeasure_def]
  infer_instance

/-- Total spin vector $S_n(\sigma) = \sum_{i=1}^n \sigma_i \in \mathbb{R}^N$. -/
@[expose] def totalSpin {N n : ℕ} (σ : SpinConfig N n) : VecN N :=
  ∑ i : Fin n, (σ i : VecN N)

/-- Definitional unfolding of `totalSpin`. -/
theorem totalSpin_def {N n : ℕ} (σ : SpinConfig N n) :
    totalSpin σ = ∑ i : Fin n, (σ i : VecN N) := rfl

/-- Total spin has Euclidean norm bounded by $n$: $\|S_n(\sigma)\| \le n$. -/
theorem norm_totalSpin_le {N n : ℕ} (σ : SpinConfig N n) :
    ‖totalSpin σ‖ ≤ (n : ℝ) := by
  rw [totalSpin_def]
  calc ‖∑ i : Fin n, (σ i : VecN N)‖
      ≤ ∑ i : Fin n, ‖(σ i : VecN N)‖ := norm_sum_le _ _
    _ = ∑ _i : Fin n, (1 : ℝ) :=
        Finset.sum_congr rfl fun i _ ↦ norm_eq_of_mem_sphere (σ i)
    _ = (n : ℝ) := by simp

/-- Continuity of `totalSpin`. -/
theorem continuous_totalSpin {N n : ℕ} : Continuous (@totalSpin N n) := by
  unfold totalSpin
  fun_prop

/-- Mean-field Hamiltonian
$H_n(\sigma) = -\frac{1}{2n} \sum_{i,j=1}^n \langle \sigma_i, \sigma_j \rangle$. -/
@[expose] def hamiltonian {N n : ℕ} (σ : SpinConfig N n) : ℝ :=
  -((2 * (n : ℝ))⁻¹) * ∑ i : Fin n, ∑ j : Fin n, ⟪(σ i : VecN N), (σ j : VecN N)⟫_ℝ

/-- Definitional unfolding of `hamiltonian`. -/
theorem hamiltonian_def {N n : ℕ} (σ : SpinConfig N n) :
    hamiltonian σ =
      -((2 * (n : ℝ))⁻¹) * ∑ i : Fin n, ∑ j : Fin n, ⟪(σ i : VecN N), (σ j : VecN N)⟫_ℝ := rfl

/-- Continuity of `hamiltonian`. -/
theorem continuous_hamiltonian {N n : ℕ} : Continuous (@hamiltonian N n) := by
  unfold hamiltonian
  fun_prop

/-- Identity $-\beta H_n(\sigma) = \frac{\beta}{2n} \|S_n(\sigma)\|^2$ for $n \ge 1$. -/
theorem neg_mul_hamiltonian_eq {N n : ℕ} (hn : 1 ≤ n) (β : ℝ) (σ : SpinConfig N n) :
    -β * hamiltonian σ = (β / (2 * (n : ℝ))) * ‖totalSpin σ‖ ^ 2 := by
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  have hsum : ∑ i : Fin n, ∑ j : Fin n, ⟪(σ i : VecN N), (σ j : VecN N)⟫_ℝ =
      ‖totalSpin σ‖ ^ 2 := by
    rw [totalSpin_def, ← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum]
  rw [hamiltonian_def, hsum]
  field_simp [hn_ne]

/-- Partition function $Z_{n,\beta} = \int_{\Omega_n} \exp(-\beta H_n(\sigma)) \, dP_n(\sigma)$. -/
@[expose] def partitionFunction (N n : ℕ) (β : ℝ) : ℝ :=
  ∫ σ : SpinConfig N n, Real.exp (-β * hamiltonian σ) ∂uniformSpinMeasure N n

/-- Definitional unfolding of `partitionFunction`. -/
theorem partitionFunction_def (N n : ℕ) (β : ℝ) :
    partitionFunction N n β =
      ∫ σ : SpinConfig N n, Real.exp (-β * hamiltonian σ) ∂uniformSpinMeasure N n := rfl

/-- Integrability of the Boltzmann weight $\sigma \mapsto \exp(-\beta H_n(\sigma))$ under $P_n$. -/
theorem integrable_exp_neg_mul_hamiltonian (N n : ℕ) [NeZero N] (β : ℝ) :
    Integrable (fun σ : SpinConfig N n ↦ Real.exp (-β * hamiltonian σ))
      (uniformSpinMeasure N n) :=
  (Real.continuous_exp.comp
    (continuous_const.mul continuous_hamiltonian)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- Positivity of the partition function $Z_{n,\beta} > 0$. -/
theorem partitionFunction_pos (N n : ℕ) [NeZero N] (β : ℝ) :
    0 < partitionFunction N n β := by
  rw [partitionFunction_def,
    integral_pos_iff_support_of_nonneg_ae
      (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
      (integrable_exp_neg_mul_hamiltonian N n β)]
  have hsupp :
      Function.support (fun σ : SpinConfig N n ↦ Real.exp (-β * hamiltonian σ)) = univ := by
    ext σ
    simp [(Real.exp_pos _).ne']
  rw [hsupp, measure_univ]
  exact zero_lt_one

/-- Gibbs probability measure
$dP_{n,\beta}(\sigma) = Z_{n,\beta}^{-1} \exp(-\beta H_n(\sigma)) \, dP_n(\sigma)$. -/
@[expose] def gibbsMeasure (N n : ℕ) (β : ℝ) : Measure (SpinConfig N n) :=
  (uniformSpinMeasure N n).withDensity fun σ ↦
    ENNReal.ofReal (Real.exp (-β * hamiltonian σ) / partitionFunction N n β)

/-- Definitional unfolding of `gibbsMeasure`. -/
theorem gibbsMeasure_def (N n : ℕ) (β : ℝ) :
    gibbsMeasure N n β = (uniformSpinMeasure N n).withDensity fun σ ↦
      ENNReal.ofReal (Real.exp (-β * hamiltonian σ) / partitionFunction N n β) := rfl

instance instIsProbabilityMeasureGibbsMeasure (N n : ℕ) [NeZero N] (β : ℝ) :
    IsProbabilityMeasure (gibbsMeasure N n β) where
  measure_univ := by
    have hZ : 0 < partitionFunction N n β := partitionFunction_pos N n β
    have hint : Integrable (fun σ : SpinConfig N n ↦
        Real.exp (-β * hamiltonian σ) / partitionFunction N n β) (uniformSpinMeasure N n) :=
      (integrable_exp_neg_mul_hamiltonian N n β).div_const _
    rw [gibbsMeasure_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ by positivity),
      integral_div, ← partitionFunction_def, div_self hZ.ne', ENNReal.ofReal_one]

/-- Integration against `gibbsMeasure N n β` rewrites as a normalized Boltzmann expectation
under $P_n$. -/
theorem integral_gibbsMeasure {N n : ℕ} [NeZero N] (β : ℝ) (g : SpinConfig N n → ℝ) :
    ∫ σ : SpinConfig N n, g σ ∂gibbsMeasure N n β =
      (∫ σ : SpinConfig N n, Real.exp (-β * hamiltonian σ) * g σ ∂uniformSpinMeasure N n) /
        partitionFunction N n β := by
  have hZ : 0 < partitionFunction N n β := partitionFunction_pos N n β
  have hmeas : Measurable fun σ : SpinConfig N n ↦
      ENNReal.ofReal (Real.exp (-β * hamiltonian σ) / partitionFunction N n β) :=
    ENNReal.measurable_ofReal.comp
      ((Real.continuous_exp.comp
        (continuous_const.mul continuous_hamiltonian)).div_const _).measurable
  rw [gibbsMeasure_def, integral_withDensity_eq_integral_toReal_smul
    hmeas (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hnn : ∀ σ : SpinConfig N n,
      0 ≤ Real.exp (-β * hamiltonian σ) / partitionFunction N n β := fun _ ↦ by positivity
  simp_rw [ENNReal.toReal_ofReal (hnn _), smul_eq_mul, div_mul_eq_mul_div, integral_div]

end GibbsModel

/-! ### Modified Bessel Ratio $f(x)$ and Spontaneous Magnetization $b > 0$ -/

section SpontaneousMagnetization

/-- Modified Bessel ratio $f(x) = I_{N/2}(x) / I_{N/2 - 1}(x)$. -/
@[expose] def besselRatio (N : ℕ) (x : ℝ) : ℝ :=
  Real.besselIRatio (besselOrder N) x

/-- Definitional unfolding of `besselRatio`. -/
theorem besselRatio_def (N : ℕ) (x : ℝ) :
    besselRatio N x = Real.besselIRatio (besselOrder N) x := rfl

/-- For $N \ge 2$, the modified Bessel order $\nu_N = N / 2 - 1$ satisfies $0 \le \nu_N$. -/
theorem besselOrder_nonneg {N : ℕ} (hN : 2 ≤ N) : 0 ≤ besselOrder N := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  rw [besselOrder_def]
  linarith

/-- Equation (1.2): $(f(x) / x)' < 0$ for all $x > 0$ and $N \ge 2$. -/
theorem deriv_besselRatio_div_neg {N : ℕ} (hN : 2 ≤ N) {x : ℝ} (hx : 0 < x) :
    deriv (fun t ↦ besselRatio N t / t) x < 0 := by
  have heq : (fun t ↦ besselRatio N t / t) =ᶠ[𝓝 x] Real.besselIRatioDiv (besselOrder N) := by
    filter_upwards [eventually_ne_nhds hx.ne'] with t ht
    exact (Real.besselIRatioDiv_eq_div (besselOrder N) ht).symm
  rw [heq.deriv_eq]
  exact Real.deriv_besselIRatioDiv_neg (besselOrder_nonneg hN) hx

/-- Strict anti-monotonicity of $x \mapsto f(x) / x$ on $(0, \infty)$ for $N \ge 2$. -/
theorem strictAntiOn_besselRatio_div_Ioi {N : ℕ} (hN : 2 ≤ N) :
    StrictAntiOn (fun x ↦ besselRatio N x / x) (Ioi 0) := by
  intro x hx y hy hxy
  dsimp only
  unfold besselRatio
  rw [← Real.besselIRatioDiv_eq_div (besselOrder N) (ne_of_gt hx),
    ← Real.besselIRatioDiv_eq_div (besselOrder N) (ne_of_gt hy)]
  exact Real.strictAntiOn_besselIRatioDiv_Ioi (besselOrder_nonneg hN) hx hy hxy

/-- Equation (1.3a): $\lim_{x \to 0^+} f(x) / x = 1 / N$. -/
theorem tendsto_besselRatio_div_zero {N : ℕ} (hN : 2 ≤ N) :
    Tendsto (fun x ↦ besselRatio N x / x) (𝓝[>] 0) (𝓝 ((N : ℝ)⁻¹)) := by
  have hν : -1 < besselOrder N := by linarith [besselOrder_nonneg hN]
  have hN_ne : (N : ℝ) ≠ 0 := by positivity
  have hval : (2 * (besselOrder N + 1))⁻¹ = (N : ℝ)⁻¹ := by
    rw [besselOrder_def]
    field_simp [hN_ne]
    ring
  have hcont : ContinuousAt (Real.besselIRatioDiv (besselOrder N)) 0 :=
    (Real.analyticAt_besselIRatioDiv hν 0).continuousAt
  rw [← hval, ← Real.besselIRatioDiv_zero hν]
  refine (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  unfold besselRatio
  exact Real.besselIRatioDiv_eq_div (besselOrder N) hx.ne'

/-- Equation (1.3b): $\lim_{x \to \infty} f(x) / x = 0$. -/
theorem tendsto_besselRatio_div_atTop {N : ℕ} (hN : 2 ≤ N) :
    Tendsto (fun x ↦ besselRatio N x / x) atTop (𝓝 0) := by
  have hν : -1 / 2 ≤ besselOrder N := by linarith [besselOrder_nonneg hN]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tendsto_inv_atTop_zero
    ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦
      div_nonneg (Real.besselIRatio_nonneg (by linarith) hx.le) hx.le)
    ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ ?_)
  rw [div_le_iff₀ hx]
  calc besselRatio N x ≤ 1 := (Real.besselIRatio_lt_one hν x).le
    _ = x⁻¹ * x := (inv_mul_cancel₀ hx.ne').symm

/-- Existence and uniqueness of $b > 0$ solving $x - \beta f(x) = 0$ for $\beta > N \ge 2$. -/
theorem existsUnique_spontaneousMag {N : ℕ} (hN : 2 ≤ N) {β : ℝ} (hβ : (N : ℝ) < β) :
    ∃! b : ℝ, 0 < b ∧ b - β * besselRatio N b = 0 := by
  have hν : 0 ≤ besselOrder N := besselOrder_nonneg hN
  have hν1 : -1 < besselOrder N := by linarith
  have hν2 : -1 / 2 ≤ besselOrder N := by linarith
  have hN_pos : (0 : ℝ) < N := by positivity
  have hβ_pos : 0 < β := hN_pos.trans hβ
  have hinv_lt : β⁻¹ < (N : ℝ)⁻¹ := inv_strictAnti₀ hN_pos hβ
  have hq0 : Real.besselIRatioDiv (besselOrder N) 0 = (N : ℝ)⁻¹ := by
    rw [Real.besselIRatioDiv_zero hν1, besselOrder_def]
    field_simp [hN_pos.ne']
    ring
  have hqβ : Real.besselIRatioDiv (besselOrder N) β < β⁻¹ := by
    rw [Real.besselIRatioDiv_eq_div (besselOrder N) hβ_pos.ne', ← one_div]
    exact div_lt_div_of_pos_right (Real.besselIRatio_lt_one hν2 β) hβ_pos
  have hcont : ContinuousOn (Real.besselIRatioDiv (besselOrder N)) (Icc 0 β) :=
    fun x _ ↦ (Real.analyticAt_besselIRatioDiv hν1 x).continuousAt.continuousWithinAt
  have hivt := intermediate_value_Icc' hβ_pos.le hcont
    ⟨hqβ.le, by rw [hq0]; exact hinv_lt.le⟩
  obtain ⟨b, hb_mem, hqb⟩ := hivt
  have hb_pos : 0 < b := by
    refine lt_of_le_of_ne hb_mem.1 ?_
    rintro rfl
    rw [hq0] at hqb
    exact hinv_lt.ne' hqb
  have hsol : b - β * besselRatio N b = 0 := by
    have h1 := Real.besselIRatioDiv_eq_div (besselOrder N) hb_pos.ne'
    rw [hqb] at h1
    have h2 : b = β * besselRatio N b := by
      unfold besselRatio
      calc b = β * (b * β⁻¹) := by field_simp [hβ_pos.ne']
        _ = β * (b * (Real.besselIRatio (besselOrder N) b / b)) := by rw [h1]
        _ = β * Real.besselIRatio (besselOrder N) b := by field_simp [hb_pos.ne']
    linarith
  refine ⟨b, ⟨hb_pos, hsol⟩, ?_⟩
  rintro b' ⟨hb'_pos, hb'_sol⟩
  have hqb' : Real.besselIRatioDiv (besselOrder N) b' = β⁻¹ := by
    have h1 := Real.besselIRatioDiv_eq_div (besselOrder N) hb'_pos.ne'
    rw [h1]
    have h2 : b' = β * Real.besselIRatio (besselOrder N) b' := by
      unfold besselRatio at hb'_sol
      linarith
    calc Real.besselIRatio (besselOrder N) b' / b'
        = Real.besselIRatio (besselOrder N) b' / (β * Real.besselIRatio (besselOrder N) b') := by
          congr 1
      _ = β⁻¹ := by
          have hf_pos : 0 < Real.besselIRatio (besselOrder N) b' :=
            Real.besselIRatio_pos hν1 hb'_pos
          field_simp [hβ_pos.ne', hf_pos.ne']
  exact (Real.strictAntiOn_besselIRatioDiv_Ici hν).injOn hb'_pos.le hb_pos.le (hqb'.trans hqb.symm)

/-- Unique strictly positive solution $b > 0$ to $x - \beta f(x) = 0$ for $\beta > N \ge 2$. -/
@[expose] def spontaneousMag {N : ℕ} (hN : 2 ≤ N) {β : ℝ} (hβ : (N : ℝ) < β) : ℝ :=
  Classical.choose (existsUnique_spontaneousMag hN hβ)

/-- Strict positivity $b > 0$ of `spontaneousMag`. -/
theorem spontaneousMag_pos {N : ℕ} (hN : 2 ≤ N) {β : ℝ} (hβ : (N : ℝ) < β) :
    0 < spontaneousMag hN hβ :=
  (Classical.choose_spec (existsUnique_spontaneousMag hN hβ)).1.1

/-- Fixed-point equation $b - \beta f(b) = 0$ for `spontaneousMag`. -/
theorem spontaneousMag_sub_eq_zero {N : ℕ} (hN : 2 ≤ N) {β : ℝ} (hβ : (N : ℝ) < β) :
    spontaneousMag hN hβ - β * besselRatio N (spontaneousMag hN hβ) = 0 :=
  (Classical.choose_spec (existsUnique_spontaneousMag hN hβ)).1.2

/-- Fixed-point equation $b = \beta f(b)$ for `spontaneousMag`. -/
theorem spontaneousMag_eq {N : ℕ} (hN : 2 ≤ N) {β : ℝ} (hβ : (N : ℝ) < β) :
    spontaneousMag hN hβ = β * besselRatio N (spontaneousMag hN hβ) :=
  sub_eq_zero.mp (spontaneousMag_sub_eq_zero hN hβ)

/-- Upper bound $b < \beta$ for `spontaneousMag`. -/
theorem spontaneousMag_lt_beta {N : ℕ} (hN : 2 ≤ N) {β : ℝ} (hβ : (N : ℝ) < β) :
    spontaneousMag hN hβ < β := by
  have hβ_pos : 0 < β := (by positivity : (0 : ℝ) < N).trans hβ
  have hν : -1 / 2 ≤ besselOrder N := by linarith [besselOrder_nonneg hN]
  rw [spontaneousMag_eq hN hβ]
  exact mul_lt_of_lt_one_right hβ_pos (Real.besselIRatio_lt_one hν _)

/-- Stability condition $0 < 1 - \beta f'(b)$ at the spontaneous magnetization $b > 0$. -/
theorem one_sub_beta_mul_deriv_besselRatio_pos {N : ℕ} (hN : 2 ≤ N) {β : ℝ} (hβ : (N : ℝ) < β) :
    0 < 1 - β * deriv (besselRatio N) (spontaneousMag hN hβ) := by
  set b := spontaneousMag hN hβ
  have hb : 0 < b := spontaneousMag_pos hN hβ
  have hβ_pos : 0 < β := (by positivity : (0 : ℝ) < N).trans hβ
  have hlt : deriv (besselRatio N) b < besselRatio N b / b :=
    Real.deriv_besselIRatio_lt_div (besselOrder_nonneg hN) hb
  have hfb : β * (besselRatio N b / b) = 1 := by
    have heq : b = β * besselRatio N b := spontaneousMag_eq hN hβ
    field_simp [hb.ne']
    linarith
  have hmul : β * deriv (besselRatio N) b < 1 := by
    calc β * deriv (besselRatio N) b < β * (besselRatio N b / b) :=
          mul_lt_mul_of_pos_left hlt hβ_pos
      _ = 1 := hfb
  linarith

end SpontaneousMagnetization

/-! ### Rescaled Fluctuation $W_n$ and Limiting Variance $B^2$ -/

section RescaledFluctuation

/-- Rescaled squared-length fluctuation of total spin:
$$W_n(\sigma) = \sqrt{n}\left(\frac{\beta^2}{n^2 b^2} \|S_n(\sigma)\|^2 - 1\right).$$ -/
@[expose] def scaledSpinSqFluct {N n : ℕ} (β b : ℝ) (σ : SpinConfig N n) : ℝ :=
  Real.sqrt n * ((β ^ 2 / ((n : ℝ) ^ 2 * b ^ 2)) * ‖totalSpin σ‖ ^ 2 - 1)

/-- Definitional unfolding of `scaledSpinSqFluct`. -/
theorem scaledSpinSqFluct_def {N n : ℕ} (β b : ℝ) (σ : SpinConfig N n) :
    scaledSpinSqFluct β b σ =
      Real.sqrt n * ((β ^ 2 / ((n : ℝ) ^ 2 * b ^ 2)) * ‖totalSpin σ‖ ^ 2 - 1) := rfl

/-- Continuity of `scaledSpinSqFluct β b`. -/
theorem continuous_scaledSpinSqFluct {N n : ℕ} (β b : ℝ) :
    Continuous (@scaledSpinSqFluct N n β b) := by
  unfold scaledSpinSqFluct
  have hc := continuous_totalSpin (N := N) (n := n)
  fun_prop

/-- Asymptotic variance $B^2$ of $W_n$:
$$B^2 = \frac{4\beta^2}{(1 - \beta f'(b)) b^2}\left[1 - \frac{(N-1)f(b)}{b} - f(b)^2\right].$$ -/
@[expose] def asymptoticVariance (N : ℕ) (β b : ℝ) : ℝ :=
  (4 * β ^ 2 / ((1 - β * deriv (besselRatio N) b) * b ^ 2)) *
    (1 - ((N : ℝ) - 1) * besselRatio N b / b - besselRatio N b ^ 2)

/-- Definitional unfolding of `asymptoticVariance`. -/
theorem asymptoticVariance_def (N : ℕ) (β b : ℝ) :
    asymptoticVariance N β b =
      (4 * β ^ 2 / ((1 - β * deriv (besselRatio N) b) * b ^ 2)) *
        (1 - ((N : ℝ) - 1) * besselRatio N b / b - besselRatio N b ^ 2) := rfl

/-- Riccati identity $1 - \frac{(N-1)f(x)}{x} - f(x)^2 = f'(x)$ for $N \ge 2$ and $x \ne 0$. -/
theorem one_sub_sub_besselRatio_sq_eq_deriv {N : ℕ} (hN : 2 ≤ N) {x : ℝ} (hx : x ≠ 0) :
    1 - ((N : ℝ) - 1) * besselRatio N x / x - besselRatio N x ^ 2 = deriv (besselRatio N) x := by
  have hν : -1 < besselOrder N := by linarith [besselOrder_nonneg hN]
  have hd : deriv (besselRatio N) x =
      1 - (2 * besselOrder N + 1) / x * Real.besselIRatio (besselOrder N) x -
        Real.besselIRatio (besselOrder N) x ^ 2 :=
    (Real.hasDerivAt_besselIRatio hν hx).deriv
  have hord : 2 * besselOrder N + 1 = (N : ℝ) - 1 := by
    rw [besselOrder_def]
    ring
  rw [hd, hord, besselRatio_def]
  ring

/-- Simplified expression $B^2 = \frac{4\beta^2 f'(b)}{(1 - \beta f'(b)) b^2}$ and strict positivity
$B^2 > 0$. -/
theorem asymptoticVariance_pos {N : ℕ} (hN : 2 ≤ N) {β : ℝ} (hβ : (N : ℝ) < β) :
    0 < asymptoticVariance N β (spontaneousMag hN hβ) := by
  set b := spontaneousMag hN hβ
  have hb : 0 < b := spontaneousMag_pos hN hβ
  have hβ_pos : 0 < β := (by positivity : (0 : ℝ) < N).trans hβ
  have hν : -1 / 2 ≤ besselOrder N := by linarith [besselOrder_nonneg hN]
  have hf'_pos : 0 < deriv (besselRatio N) b :=
    Real.deriv_besselIRatio_pos hν b
  have hstab : 0 < 1 - β * deriv (besselRatio N) b :=
    one_sub_beta_mul_deriv_besselRatio_pos hN hβ
  rw [asymptoticVariance_def, one_sub_sub_besselRatio_sq_eq_deriv hN hb.ne']
  positivity

end RescaledFluctuation

/-! ### Cavity Spins and Glauber Exchangeable Pair $(W_n, W_n')$ -/

section ExchangeablePair

/-- Single-site cavity spin $\sigma^{(i)} = S_n(\sigma) - \sigma_i$. -/
@[expose] def cavitySpin {N n : ℕ} (σ : SpinConfig N n) (i : Fin n) : VecN N :=
  totalSpin σ - (σ i : VecN N)

/-- Definitional unfolding of `cavitySpin`. -/
theorem cavitySpin_def {N n : ℕ} (σ : SpinConfig N n) (i : Fin n) :
    cavitySpin σ i = totalSpin σ - (σ i : VecN N) := rfl

/-- Two-site cavity spin $\sigma^{(i,j)} = S_n(\sigma) - \sigma_i - \sigma_j$. -/
@[expose] def twoCavitySpin {N n : ℕ} (σ : SpinConfig N n) (i j : Fin n) : VecN N :=
  totalSpin σ - (σ i : VecN N) - (σ j : VecN N)

/-- Definitional unfolding of `twoCavitySpin`. -/
theorem twoCavitySpin_def {N n : ℕ} (σ : SpinConfig N n) (i j : Fin n) :
    twoCavitySpin σ i j = totalSpin σ - (σ i : VecN N) - (σ j : VecN N) := rfl

/-- Decomposition of $\sigma^{(i)}$ as the sum over $j \ne i$. -/
theorem cavitySpin_eq_sum_erase {N n : ℕ} (σ : SpinConfig N n) (i : Fin n) :
    cavitySpin σ i = ∑ j ∈ Finset.univ.erase i, (σ j : VecN N) := by
  rw [cavitySpin, totalSpin_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    add_sub_cancel_left]

/-- Cavity spin norm bound $\|\sigma^{(i)}\| \le n$. -/
theorem norm_cavitySpin_le {N n : ℕ} (σ : SpinConfig N n) (i : Fin n) :
    ‖cavitySpin σ i‖ ≤ (n : ℝ) := by
  rw [cavitySpin_eq_sum_erase]
  calc ‖∑ j ∈ Finset.univ.erase i, (σ j : VecN N)‖
      ≤ ∑ j ∈ Finset.univ.erase i, ‖(σ j : VecN N)‖ := norm_sum_le _ _
    _ = ∑ _j ∈ Finset.univ.erase i, (1 : ℝ) :=
        Finset.sum_congr rfl fun j _ ↦ norm_eq_of_mem_sphere (σ j)
    _ ≤ ∑ _j : Fin n, (1 : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ ↦ zero_le_one
    _ = (n : ℝ) := by simp

/-- Difference bound $|\|\sigma^{(i)}\| - \|S_n(\sigma)\|| \le 1$. -/
theorem abs_norm_cavitySpin_sub_norm_totalSpin_le {N n : ℕ} (σ : SpinConfig N n) (i : Fin n) :
    |‖cavitySpin σ i‖ - ‖totalSpin σ‖| ≤ 1 := by
  calc |‖cavitySpin σ i‖ - ‖totalSpin σ‖|
      ≤ ‖cavitySpin σ i - totalSpin σ‖ := abs_norm_sub_norm_le _ _
    _ = ‖(σ i : VecN N)‖ := by
        dsimp only [cavitySpin]
        rw [sub_sub_cancel_left, norm_neg]
    _ = 1 := norm_eq_of_mem_sphere (σ i)

/-- Single-site spin update $\sigma' = \sigma[i \mapsto u]$. -/
@[expose] def stepConfig {N n : ℕ} (σ : SpinConfig N n) (i : Fin n) (u : SpherePoint N) :
    SpinConfig N n :=
  Function.update σ i u

/-- Definitional unfolding of `stepConfig`. -/
theorem stepConfig_def {N n : ℕ} (σ : SpinConfig N n) (i : Fin n) (u : SpherePoint N) :
    stepConfig σ i u = Function.update σ i u := rfl

/-- Cavity spin is invariant under single-site resampling at index $i$. -/
theorem cavitySpin_stepConfig {N n : ℕ} (σ : SpinConfig N n) (i : Fin n) (u : SpherePoint N) :
    cavitySpin (stepConfig σ i u) i = cavitySpin σ i := by
  rw [cavitySpin_eq_sum_erase, cavitySpin_eq_sum_erase]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hji : j ≠ i := (Finset.mem_erase.mp hj).1
  simp [stepConfig, hji]

/-- Total spin after single-site update: $S_n(\sigma[i \mapsto u]) = \sigma^{(i)} + u$. -/
theorem totalSpin_stepConfig {N n : ℕ} (σ : SpinConfig N n) (i : Fin n) (u : SpherePoint N) :
    totalSpin (stepConfig σ i u) = cavitySpin σ i + (u : VecN N) := by
  have h1 : totalSpin (stepConfig σ i u) - (u : VecN N) = cavitySpin σ i := by
    have heq : stepConfig σ i u i = u := by
      unfold stepConfig
      exact Function.update_self i u σ
    calc totalSpin (stepConfig σ i u) - (u : VecN N)
        = totalSpin (stepConfig σ i u) - (stepConfig σ i u i : VecN N) := by rw [heq]
      _ = cavitySpin (stepConfig σ i u) i := rfl
      _ = cavitySpin σ i := cavitySpin_stepConfig σ i u
  exact eq_add_of_sub_eq h1

/-- Quadratic Hamiltonian exchange identity for single-site resampling. -/
theorem neg_mul_hamiltonian_add_inner_symm {N n : ℕ} (hn : 1 ≤ n) (β : ℝ)
    (σ : SpinConfig N n) (i : Fin n) (u : SpherePoint N) :
    -β * hamiltonian σ + ⟪(u : VecN N), (β / (n : ℝ)) • cavitySpin σ i⟫_ℝ =
      -β * hamiltonian (stepConfig σ i u) +
        ⟪(σ i : VecN N), (β / (n : ℝ)) • cavitySpin (stepConfig σ i u) i⟫_ℝ := by
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  have hS : totalSpin σ = cavitySpin σ i + (σ i : VecN N) := by
    dsimp only [cavitySpin]; abel
  have hS' : totalSpin (stepConfig σ i u) = cavitySpin σ i + (u : VecN N) :=
    totalSpin_stepConfig σ i u
  rw [neg_mul_hamiltonian_eq hn β σ, neg_mul_hamiltonian_eq hn β (stepConfig σ i u),
    cavitySpin_stepConfig, hS, hS', norm_add_sq_real, norm_add_sq_real,
    norm_eq_of_mem_sphere (σ i), norm_eq_of_mem_sphere u,
    inner_smul_right, inner_smul_right,
    real_inner_comm (cavitySpin σ i) (σ i : VecN N),
    real_inner_comm (cavitySpin σ i) (u : VecN N)]
  field_simp [hn_ne]
  ring

/-- Augmented Glauber step sample space
$\Omega_n \times \{1, \dots, n\} \times \mathbb{S}^{N-1}$. -/
abbrev GibbsStepSpace (N n : ℕ) := SpinConfig N n × Fin n × SpherePoint N

/-- Uniform probability measure $\mathrm{Unif}(\{1, \dots, n\})$ on `Fin n`. -/
@[expose] def uniformIndexMeasure (n : ℕ) : Measure (Fin n) :=
  (n : ℝ≥0∞)⁻¹ • Measure.count

/-- Definitional unfolding of `uniformIndexMeasure`. -/
theorem uniformIndexMeasure_def (n : ℕ) :
    uniformIndexMeasure n = (n : ℝ≥0∞)⁻¹ • Measure.count := rfl

instance instIsProbabilityMeasureUniformIndexMeasure (n : ℕ) [NeZero n] :
    IsProbabilityMeasure (uniformIndexMeasure n) where
  measure_univ := by
    have hn0 : (n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    have hnt : (n : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top n
    rw [uniformIndexMeasure, smul_apply, smul_eq_mul, Measure.count_univ,
      ENat.card_eq_coe_fintype_card, Fintype.card_fin, ENat.toENNReal_coe,
      ENNReal.inv_mul_cancel hn0 hnt]

/-- Reference product probability measure
$P_n \otimes \mathrm{Unif}(\{1,\dots,n\}) \otimes \mu$. -/
@[expose] def gibbsStepBaseMeasure (N n : ℕ) : Measure (GibbsStepSpace N n) :=
  (uniformSpinMeasure N n).prod
    ((uniformIndexMeasure n).prod (sphereUniformMeasure N))

/-- Definitional unfolding of `gibbsStepBaseMeasure`. -/
theorem gibbsStepBaseMeasure_def (N n : ℕ) :
    gibbsStepBaseMeasure N n =
      (uniformSpinMeasure N n).prod
        ((uniformIndexMeasure n).prod (sphereUniformMeasure N)) := rfl

instance instIsProbabilityMeasureGibbsStepBaseMeasure (N n : ℕ) [NeZero N] [NeZero n] :
    IsProbabilityMeasure (gibbsStepBaseMeasure N n) := by
  dsimp only [gibbsStepBaseMeasure]
  infer_instance

/-- Joint density of the Glauber/heat-bath transition with respect to `gibbsStepBaseMeasure N n`. -/
@[expose] def gibbsStepDensity (N n : ℕ) (β : ℝ) (ω : GibbsStepSpace N n) : ℝ :=
  (Real.exp (-β * hamiltonian ω.1) / partitionFunction N n β) *
    (Real.exp ⟪(ω.2.2 : VecN N), (β / (n : ℝ)) • cavitySpin ω.1 ω.2.1⟫_ℝ /
      vmfPartition N ((β / (n : ℝ)) • cavitySpin ω.1 ω.2.1))

/-- Definitional unfolding of `gibbsStepDensity`. -/
theorem gibbsStepDensity_def (N n : ℕ) (β : ℝ) (ω : GibbsStepSpace N n) :
    gibbsStepDensity N n β ω =
      (Real.exp (-β * hamiltonian ω.1) / partitionFunction N n β) *
        (Real.exp ⟪(ω.2.2 : VecN N), (β / (n : ℝ)) • cavitySpin ω.1 ω.2.1⟫_ℝ /
          vmfPartition N ((β / (n : ℝ)) • cavitySpin ω.1 ω.2.1)) := rfl

/-- Augmented Glauber step probability measure $\mathbb{P}_{n,\beta}^{\mathrm{step}}$ on
`GibbsStepSpace N n`. -/
@[expose] def gibbsStepMeasure (N n : ℕ) (β : ℝ) : Measure (GibbsStepSpace N n) :=
  (gibbsStepBaseMeasure N n).withDensity fun ω ↦ ENNReal.ofReal (gibbsStepDensity N n β ω)

/-- Definitional unfolding of `gibbsStepMeasure`. -/
theorem gibbsStepMeasure_def (N n : ℕ) (β : ℝ) :
    gibbsStepMeasure N n β =
      (gibbsStepBaseMeasure N n).withDensity fun ω ↦
        ENNReal.ofReal (gibbsStepDensity N n β ω) := rfl

/-- Rescaled fluctuation $W_n(\sigma)$ lifted to the augmented Glauber step space. -/
@[expose] def scaledSpinSqFluctLift {N n : ℕ} (β b : ℝ) (ω : GibbsStepSpace N n) : ℝ :=
  scaledSpinSqFluct β b ω.1

/-- Definitional unfolding of `scaledSpinSqFluctLift`. -/
theorem scaledSpinSqFluctLift_def {N n : ℕ} (β b : ℝ) (ω : GibbsStepSpace N n) :
    scaledSpinSqFluctLift β b ω = scaledSpinSqFluct β b ω.1 := rfl

/-- Rescaled fluctuation $W_n'(\sigma, I, U) = W_n(\sigma[I \mapsto U])$ after one Glauber step. -/
@[expose] def scaledSpinSqFluctStep {N n : ℕ} (β b : ℝ) (ω : GibbsStepSpace N n) : ℝ :=
  scaledSpinSqFluct β b (stepConfig ω.1 ω.2.1 ω.2.2)

/-- Definitional unfolding of `scaledSpinSqFluctStep`. -/
theorem scaledSpinSqFluctStep_def {N n : ℕ} (β b : ℝ) (ω : GibbsStepSpace N n) :
    scaledSpinSqFluctStep β b ω = scaledSpinSqFluct β b (stepConfig ω.1 ω.2.1 ω.2.2) := rfl

/-- Continuity of `scaledSpinSqFluctStep β b`. -/
theorem continuous_scaledSpinSqFluctStep {N n : ℕ} (β b : ℝ) :
    Continuous (@scaledSpinSqFluctStep N n β b) := by
  have hstep_cont : Continuous fun ω : GibbsStepSpace N n ↦ stepConfig ω.1 ω.2.1 ω.2.2 := by
    refine continuous_pi fun j ↦ ?_
    have h1 : (fun ω : GibbsStepSpace N n ↦ stepConfig ω.1 ω.2.1 ω.2.2 j) =
        fun ω ↦ if j = ω.2.1 then ω.2.2 else ω.1 j := by
      ext ω; simp [stepConfig, Function.update_apply]
    rw [h1]
    refine continuous_iff_isClosed.mpr fun C hC ↦ ?_
    have heq : (fun ω : GibbsStepSpace N n ↦ if j = ω.2.1 then ω.2.2 else ω.1 j) ⁻¹' C =
        ⋃ i : Fin n, ({ω : GibbsStepSpace N n | ω.2.1 = i} ∩
          {ω : GibbsStepSpace N n | (if j = i then ω.2.2 else ω.1 j) ∈ C}) := by
      ext ω
      simp only [mem_preimage, mem_iUnion, mem_inter_iff, Set.mem_ofPred_eq]
      exact ⟨fun h ↦ ⟨ω.2.1, rfl, h⟩, fun ⟨i, hi, h⟩ ↦ hi ▸ h⟩
    rw [heq]
    refine isClosed_iUnion_of_finite fun i ↦ IsClosed.inter
      (isClosed_eq (continuous_fst.comp continuous_snd) continuous_const) ?_
    by_cases hji : j = i
    · simp only [hji, ↓reduceIte]; exact hC.preimage (continuous_snd.comp continuous_snd)
    · simp only [hji, ↓reduceIte]; exact hC.preimage ((continuous_apply j).comp continuous_fst)
  exact (continuous_scaledSpinSqFluct β b).comp hstep_cont

/-- Continuity of the conditional vMF partition function $v \mapsto Z_{\mathrm{vMF}}(v)$. -/
theorem continuous_vmfPartition (N : ℕ) [NeZero N] : Continuous (vmfPartition N) := by
  have hfn : vmfPartition N =
      fun v ↦ ∫ x : SpherePoint N, Real.exp ⟪(x : VecN N), v⟫_ℝ ∂sphereUniformMeasure N :=
    funext fun v ↦ vmfPartition_def N v
  rw [hfn]
  refine continuous_iff_continuousAt.mpr fun v₀ ↦ ?_
  refine continuousAt_of_dominated (bound := fun _ ↦ Real.exp (‖v₀‖ + 1)) ?_ ?_
    (integrable_const _) ?_
  · filter_upwards with v
    exact (Real.continuous_exp.comp
      (continuous_subtype_val.inner continuous_const)).aestronglyMeasurable
  · filter_upwards [Metric.ball_mem_nhds v₀ zero_lt_one] with v hv
    refine Eventually.of_forall fun x ↦ ?_
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
    have hv_le : ‖v‖ ≤ ‖v₀‖ + 1 := by
      have hd : ‖v - v₀‖ < 1 := by simpa [dist_eq_norm] using hv
      calc ‖v‖ = ‖(v - v₀) + v₀‖ := by abel_nf
        _ ≤ ‖v - v₀‖ + ‖v₀‖ := norm_add_le _ _
        _ ≤ ‖v₀‖ + 1 := by linarith
    calc ⟪(x : VecN N), v⟫_ℝ ≤ ‖(x : VecN N)‖ * ‖v‖ := real_inner_le_norm _ _
      _ = ‖v‖ := by rw [norm_eq_of_mem_sphere x, one_mul]
      _ ≤ ‖v₀‖ + 1 := hv_le
  · refine Eventually.of_forall fun x ↦ ?_
    exact (Real.continuous_exp.comp (continuous_const.inner continuous_id)).continuousAt

private lemma continuous_spinEval {N n : ℕ} :
    Continuous fun ω : GibbsStepSpace N n ↦ ω.1 ω.2.1 := by
  refine continuous_iff_isClosed.mpr fun C hC ↦ ?_
  have heq : (fun ω : GibbsStepSpace N n ↦ ω.1 ω.2.1) ⁻¹' C =
      ⋃ i : Fin n, ({ω : GibbsStepSpace N n | ω.2.1 = i} ∩
        {ω : GibbsStepSpace N n | ω.1 i ∈ C}) := by
    ext ω
    simp only [mem_preimage, mem_iUnion, mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨ω.2.1, rfl, h⟩, fun ⟨i, hi, h⟩ ↦ hi ▸ h⟩
  rw [heq]
  refine isClosed_iUnion_of_finite fun i ↦ IsClosed.inter
    (isClosed_eq (continuous_fst.comp continuous_snd) continuous_const)
    (hC.preimage ((continuous_apply i).comp continuous_fst))

/-- Continuity of `gibbsStepDensity N n β`. -/
theorem continuous_gibbsStepDensity (N n : ℕ) [NeZero N] (β : ℝ) :
    Continuous (gibbsStepDensity N n β) := by
  unfold gibbsStepDensity cavitySpin totalSpin
  have h1 : Continuous fun ω : GibbsStepSpace N n ↦
      Real.exp (-β * hamiltonian ω.1) / partitionFunction N n β :=
    ((Real.continuous_exp.comp
      (continuous_const.mul continuous_hamiltonian)).comp continuous_fst).div_const _
  have h2a : Continuous fun ω : GibbsStepSpace N n ↦ ∑ j : Fin n, (ω.1 j : VecN N) := by
    fun_prop
  have h2b : Continuous fun ω : GibbsStepSpace N n ↦ (ω.1 ω.2.1 : VecN N) :=
    continuous_subtype_val.comp continuous_spinEval
  have h2 : Continuous fun ω : GibbsStepSpace N n ↦
      (β / (n : ℝ)) • (∑ j : Fin n, (ω.1 j : VecN N) - (ω.1 ω.2.1 : VecN N)) :=
    (continuous_const (y := β / (n : ℝ))).smul (h2a.sub h2b)
  have h3 : Continuous fun ω : GibbsStepSpace N n ↦
      Real.exp ⟪(ω.2.2 : VecN N),
        (β / (n : ℝ)) • (∑ j : Fin n, (ω.1 j : VecN N) - (ω.1 ω.2.1 : VecN N))⟫_ℝ :=
    Real.continuous_exp.comp
      ((continuous_subtype_val.comp (continuous_snd.comp continuous_snd)).inner h2)
  have h4 : Continuous fun ω : GibbsStepSpace N n ↦
      vmfPartition N ((β / (n : ℝ)) • (∑ j : Fin n, (ω.1 j : VecN N) - (ω.1 ω.2.1 : VecN N))) :=
    (continuous_vmfPartition N).comp h2
  exact h1.mul (h3.div h4 fun ω ↦ (vmfPartition_pos N _).ne')

/-- Fubini disintegration of `gibbsStepMeasure N n β` into Gibbs expectation over $\sigma$,
uniform average over $i \in \{1,\dots,n\}$, and
$\mathrm{vMF}(\frac{\beta}{n}\sigma^{(i)})$ over $u$. -/
theorem integral_gibbsStepMeasure {N n : ℕ} [NeZero N] [NeZero n] (β : ℝ)
    {g : GibbsStepSpace N n → ℝ} (hg : Continuous g) :
    ∫ ω : GibbsStepSpace N n, g ω ∂gibbsStepMeasure N n β =
      ((n : ℝ))⁻¹ * ∑ i : Fin n, ∫ σ : SpinConfig N n,
        (∫ u : SpherePoint N, g (σ, i, u)
          ∂vmfMeasure N ((β / (n : ℝ)) • cavitySpin σ i)) ∂gibbsMeasure N n β := by
  have hdens_cont := continuous_gibbsStepDensity N n β
  have hdens_nn : ∀ ω, 0 ≤ gibbsStepDensity N n β ω := fun ω ↦ by
    dsimp only [gibbsStepDensity]
    have hZ := partitionFunction_pos N n β
    have hv := vmfPartition_pos N ((β / (n : ℝ)) • cavitySpin ω.1 ω.2.1)
    positivity
  have hprod_int : Integrable (fun ω : GibbsStepSpace N n ↦ gibbsStepDensity N n β ω * g ω)
      (gibbsStepBaseMeasure N n) :=
    (hdens_cont.mul hg).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change ∫ ω : GibbsStepSpace N n, g ω
      ∂((gibbsStepBaseMeasure N n).withDensity (ENNReal.ofReal ∘ gibbsStepDensity N n β)) = _
  rw [integral_withDensity_eq_integral_toReal_smul
    (ENNReal.measurable_ofReal.comp hdens_cont.measurable)
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  dsimp only [Function.comp_apply]
  simp_rw [ENNReal.toReal_ofReal (hdens_nn _), smul_eq_mul]
  rw [gibbsStepBaseMeasure, integral_prod _ hprod_int]
  have hinner_i : ∀ σ : SpinConfig N n,
      (∫ p : Fin n × SpherePoint N, gibbsStepDensity N n β (σ, p) * g (σ, p)
        ∂((uniformIndexMeasure n).prod (sphereUniformMeasure N))) =
      (Real.exp (-β * hamiltonian σ) / partitionFunction N n β) *
        (((n : ℝ))⁻¹ * ∑ i : Fin n, ∫ u : SpherePoint N, g (σ, i, u)
          ∂vmfMeasure N ((β / (n : ℝ)) • cavitySpin σ i)) := by
    intro σ
    have hi_int : Integrable (fun p : Fin n × SpherePoint N ↦
        gibbsStepDensity N n β (σ, p) * g (σ, p))
        ((uniformIndexMeasure n).prod (sphereUniformMeasure N)) :=
      ((hdens_cont.mul hg).comp
        (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    rw [integral_prod _ hi_int]
    have hunif : ∀ f : Fin n → ℝ,
        (∫ i : Fin n, f i ∂uniformIndexMeasure n) =
        ((n : ℝ))⁻¹ * ∑ i : Fin n, f i := by
      intro f
      rw [uniformIndexMeasure, integral_smul_measure, integral_count f,
        ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]
    rw [hunif]
    have hterm : ∀ i : Fin n,
        (∫ u : SpherePoint N, gibbsStepDensity N n β (σ, i, u) * g (σ, i, u)
          ∂sphereUniformMeasure N) =
        (Real.exp (-β * hamiltonian σ) / partitionFunction N n β) *
          (∫ u : SpherePoint N, g (σ, i, u) ∂vmfMeasure N ((β / (n : ℝ)) • cavitySpin σ i)) := by
      intro i
      rw [integral_vmfMeasure]
      dsimp only [gibbsStepDensity]
      have hcongr : (fun u : SpherePoint N ↦
          (Real.exp (-β * hamiltonian σ) / partitionFunction N n β) *
            (Real.exp ⟪(u : VecN N), (β / (n : ℝ)) • cavitySpin σ i⟫_ℝ /
              vmfPartition N ((β / (n : ℝ)) • cavitySpin σ i)) * g (σ, i, u)) =
          fun u : SpherePoint N ↦
            ((Real.exp (-β * hamiltonian σ) / partitionFunction N n β) /
              vmfPartition N ((β / (n : ℝ)) • cavitySpin σ i)) *
              (Real.exp ⟪(u : VecN N), (β / (n : ℝ)) • cavitySpin σ i⟫_ℝ * g (σ, i, u)) := by
        funext u; ring
      rw [hcongr, integral_const_mul]
      ring
    simp_rw [hterm, ← Finset.mul_sum]
    ring
  simp_rw [hinner_i]
  have houter : ∀ i : Fin n,
      (∫ σ : SpinConfig N n, (Real.exp (-β * hamiltonian σ) / partitionFunction N n β) *
        (∫ u : SpherePoint N, g (σ, i, u) ∂vmfMeasure N ((β / (n : ℝ)) • cavitySpin σ i))
        ∂uniformSpinMeasure N n) =
      ∫ σ : SpinConfig N n,
        (∫ u : SpherePoint N, g (σ, i, u) ∂vmfMeasure N ((β / (n : ℝ)) • cavitySpin σ i))
        ∂gibbsMeasure N n β := by
    intro i
    rw [integral_gibbsMeasure]
    have hcongr : (fun σ : SpinConfig N n ↦
        (Real.exp (-β * hamiltonian σ) / partitionFunction N n β) *
          (∫ u : SpherePoint N, g (σ, i, u) ∂vmfMeasure N ((β / (n : ℝ)) • cavitySpin σ i))) =
        fun σ : SpinConfig N n ↦
          (partitionFunction N n β)⁻¹ *
            (Real.exp (-β * hamiltonian σ) *
              (∫ u : SpherePoint N, g (σ, i, u)
                ∂vmfMeasure N ((β / (n : ℝ)) • cavitySpin σ i))) := by
      funext σ; ring
    rw [hcongr, integral_const_mul, ← div_eq_inv_mul]
  have hsum_int :
      (∫ σ : SpinConfig N n, (Real.exp (-β * hamiltonian σ) / partitionFunction N n β) *
        (((n : ℝ))⁻¹ * ∑ i : Fin n, ∫ u : SpherePoint N, g (σ, i, u)
          ∂vmfMeasure N ((β / (n : ℝ)) • cavitySpin σ i)) ∂uniformSpinMeasure N n) =
      ((n : ℝ))⁻¹ * ∑ i : Fin n,
        ∫ σ : SpinConfig N n, (Real.exp (-β * hamiltonian σ) / partitionFunction N n β) *
          (∫ u : SpherePoint N, g (σ, i, u)
            ∂vmfMeasure N ((β / (n : ℝ)) • cavitySpin σ i))
          ∂uniformSpinMeasure N n := by
    have hcongr : (fun σ : SpinConfig N n ↦
        (Real.exp (-β * hamiltonian σ) / partitionFunction N n β) *
          (((n : ℝ))⁻¹ * ∑ i : Fin n, ∫ u : SpherePoint N, g (σ, i, u)
            ∂vmfMeasure N ((β / (n : ℝ)) • cavitySpin σ i))) =
        fun σ : SpinConfig N n ↦
          ((n : ℝ))⁻¹ * ∑ i : Fin n,
            (Real.exp (-β * hamiltonian σ) / partitionFunction N n β) *
              (∫ u : SpherePoint N, g (σ, i, u)
                ∂vmfMeasure N ((β / (n : ℝ)) • cavitySpin σ i)) := by
      funext σ
      simp only [Finset.mul_sum, mul_left_comm]
    rw [hcongr, integral_const_mul]
    congr 1
    have hcav_cont : ∀ i : Fin n, Continuous fun σ : SpinConfig N n ↦
        (β / (n : ℝ)) • cavitySpin σ i := fun i ↦ by
      unfold cavitySpin
      exact Continuous.const_smul
        ((@continuous_totalSpin N n).sub (continuous_subtype_val.comp (continuous_apply i)))
        (β / (n : ℝ))
    have hcont_i : ∀ i : Fin n, Continuous fun σ : SpinConfig N n ↦
        ∫ u : SpherePoint N, g (σ, i, u) ∂vmfMeasure N ((β / (n : ℝ)) • cavitySpin σ i) := by
      intro i
      simp_rw [integral_vmfMeasure]
      refine Continuous.div ?_ ?_ fun σ ↦ (vmfPartition_pos N _).ne'
      · refine continuous_iff_continuousAt.mpr fun σ₀ ↦ ?_
        have hM : ∃ M : ℝ, ∀ ω : GibbsStepSpace N n, |g ω| ≤ M := by
          obtain ⟨M, hM⟩ := IsCompact.bddAbove_image isCompact_univ (hg.norm.continuousOn)
          exact ⟨max M 0, fun ω ↦ (le_max_left _ _).trans' (hM ⟨ω, mem_univ _, rfl⟩)⟩
        obtain ⟨M, hM⟩ := hM
        have hbound_c : ∃ C : ℝ, ∀ σ : SpinConfig N n,
            ‖(β / (n : ℝ)) • cavitySpin σ i‖ ≤ C :=
          ⟨|β / (n : ℝ)| * n, fun σ ↦ by
            rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left (norm_cavitySpin_le σ i) (abs_nonneg _)⟩
        obtain ⟨C, hC⟩ := hbound_c
        refine continuousAt_of_dominated (bound := fun _ ↦ Real.exp C * M) ?_ ?_
          (integrable_const _) ?_
        · filter_upwards with σ
          have h1 : Continuous fun u : SpherePoint N ↦
              Real.exp ⟪(u : VecN N), (β / (n : ℝ)) • cavitySpin σ i⟫_ℝ * g (σ, i, u) :=
            (Real.continuous_exp.comp (continuous_subtype_val.inner continuous_const)).mul
              (hg.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id)))
          exact h1.aestronglyMeasurable
        · filter_upwards with σ
          refine Eventually.of_forall fun u ↦ ?_
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          refine mul_le_mul ?_ (hM _) (abs_nonneg _) (Real.exp_pos _).le
          rw [Real.exp_le_exp]
          calc ⟪(u : VecN N), (β / (n : ℝ)) • cavitySpin σ i⟫_ℝ
              ≤ ‖(u : VecN N)‖ * ‖(β / (n : ℝ)) • cavitySpin σ i‖ := real_inner_le_norm _ _
            _ = ‖(β / (n : ℝ)) • cavitySpin σ i‖ := by rw [norm_eq_of_mem_sphere u, one_mul]
            _ ≤ C := hC σ
        · refine Eventually.of_forall fun u ↦ ?_
          exact ((Real.continuous_exp.comp (continuous_const.inner (hcav_cont i))).mul
            (hg.comp (continuous_id.prodMk continuous_const))).continuousAt
      · exact (continuous_vmfPartition N).comp (hcav_cont i)
    have hterm_cont : ∀ i : Fin n, Continuous fun σ : SpinConfig N n ↦
        (Real.exp (-β * hamiltonian σ) / partitionFunction N n β) *
          (∫ u : SpherePoint N, g (σ, i, u) ∂vmfMeasure N ((β / (n : ℝ)) • cavitySpin σ i)) :=
      fun i ↦
        ((Real.continuous_exp.comp (continuous_const.mul continuous_hamiltonian)).div_const _).mul
          (hcont_i i)
    have hcont_s : ∀ s : Finset (Fin n), Continuous fun σ : SpinConfig N n ↦
        ∑ i ∈ s,
          (Real.exp (-β * hamiltonian σ) / partitionFunction N n β) *
            (∫ u : SpherePoint N, g (σ, i, u) ∂vmfMeasure N ((β / (n : ℝ)) • cavitySpin σ i)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert a s ha ih =>
        have heq : (fun σ : SpinConfig N n ↦ ∑ i ∈ insert a s,
            (Real.exp (-β * hamiltonian σ) / partitionFunction N n β) *
              (∫ u : SpherePoint N, g (σ, i, u)
                ∂vmfMeasure N ((β / (n : ℝ)) • cavitySpin σ i))) =
            fun σ ↦ ((Real.exp (-β * hamiltonian σ) / partitionFunction N n β) *
              (∫ u : SpherePoint N, g (σ, a, u)
                ∂vmfMeasure N ((β / (n : ℝ)) • cavitySpin σ a))) +
              ∑ i ∈ s, (Real.exp (-β * hamiltonian σ) / partitionFunction N n β) *
                (∫ u : SpherePoint N, g (σ, i, u)
                  ∂vmfMeasure N ((β / (n : ℝ)) • cavitySpin σ i)) := by
          ext σ; exact Finset.sum_insert ha
        rw [heq]
        exact (hterm_cont a).add ih
    have hsum_s : ∀ s : Finset (Fin n),
        (∫ σ : SpinConfig N n, ∑ i ∈ s,
          (Real.exp (-β * hamiltonian σ) / partitionFunction N n β) *
            (∫ u : SpherePoint N, g (σ, i, u) ∂vmfMeasure N ((β / (n : ℝ)) • cavitySpin σ i))
          ∂uniformSpinMeasure N n) =
        ∑ i ∈ s, ∫ σ : SpinConfig N n,
          (Real.exp (-β * hamiltonian σ) / partitionFunction N n β) *
            (∫ u : SpherePoint N, g (σ, i, u) ∂vmfMeasure N ((β / (n : ℝ)) • cavitySpin σ i))
          ∂uniformSpinMeasure N n := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        have hint_a : Integrable (fun σ : SpinConfig N n ↦
            (Real.exp (-β * hamiltonian σ) / partitionFunction N n β) *
              (∫ u : SpherePoint N, g (σ, a, u)
                ∂vmfMeasure N ((β / (n : ℝ)) • cavitySpin σ a)))
            (uniformSpinMeasure N n) :=
          (hterm_cont a).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        have hint_s : Integrable (fun σ : SpinConfig N n ↦
            ∑ i ∈ s, (Real.exp (-β * hamiltonian σ) / partitionFunction N n β) *
              (∫ u : SpherePoint N, g (σ, i, u)
                ∂vmfMeasure N ((β / (n : ℝ)) • cavitySpin σ i)))
            (uniformSpinMeasure N n) :=
          (hcont_s s).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        rw [integral_add hint_a hint_s, ih]
    exact hsum_s Finset.univ
  rw [hsum_int]
  simp_rw [houter]

instance instIsProbabilityMeasureGibbsStepMeasure (N n : ℕ) [NeZero N] [NeZero n] (β : ℝ) :
    IsProbabilityMeasure (gibbsStepMeasure N n β) where
  measure_univ := by
    have h1 : ((gibbsStepMeasure N n β) univ).toReal =
        (gibbsStepMeasure N n β).real univ := rfl
    have h2 := integral_gibbsStepMeasure (N := N) (n := n) β (g := fun _ ↦ (1 : ℝ)) continuous_const
    simp only [integral_const, probReal_univ, smul_eq_mul, mul_one, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    rw [inv_mul_cancel₀ hn_ne] at h2
    exact (ENNReal.toReal_eq_one_iff _).mp (h1.trans h2)

/-- The first marginal of `gibbsStepMeasure N n β` is `gibbsMeasure N n β`. -/
theorem gibbsStepMeasure_map_fst (N n : ℕ) [NeZero N] [NeZero n] (β : ℝ) :
    (gibbsStepMeasure N n β).map Prod.fst = gibbsMeasure N n β := by
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply continuous_fst.measurable hs, gibbsStepMeasure, gibbsMeasure_def,
    withDensity_apply _ (continuous_fst.measurable hs),
    withDensity_apply _ hs]
  have hdens_cont := continuous_gibbsStepDensity N n β
  have hdens_nn : ∀ ω, 0 ≤ gibbsStepDensity N n β ω := fun ω ↦ by
    dsimp only [gibbsStepDensity]
    have hZ := partitionFunction_pos N n β
    have hv := vmfPartition_pos N ((β / (n : ℝ)) • cavitySpin ω.1 ω.2.1)
    positivity
  have hmeas_ind : Measurable fun ω : GibbsStepSpace N n ↦
      (Prod.fst ⁻¹' s).indicator (fun ω' ↦ ENNReal.ofReal (gibbsStepDensity N n β ω')) ω :=
    (ENNReal.measurable_ofReal.comp hdens_cont.measurable).indicator (continuous_fst.measurable hs)
  rw [← lintegral_indicator (continuous_fst.measurable hs),
    ← lintegral_indicator hs, gibbsStepBaseMeasure, lintegral_prod _ hmeas_ind.aemeasurable]
  refine lintegral_congr fun σ ↦ ?_
  by_cases hσ : σ ∈ s
  · have hmem_pre : ∀ p : Fin n × SpherePoint N, (σ, p) ∈ Prod.fst ⁻¹' s := fun _ ↦ hσ
    simp_rw [indicator_of_mem (hmem_pre _), indicator_of_mem hσ]
    have hmeas_p : Measurable fun p : Fin n × SpherePoint N ↦
        ENNReal.ofReal (gibbsStepDensity N n β (σ, p)) :=
      ENNReal.measurable_ofReal.comp
        (hdens_cont.measurable.comp (measurable_const.prodMk measurable_id))
    rw [lintegral_prod _ hmeas_p.aemeasurable]
    have hinner : ∀ i : Fin n,
        (∫⁻ u : SpherePoint N, ENNReal.ofReal (gibbsStepDensity N n β (σ, i, u))
          ∂sphereUniformMeasure N) =
        ENNReal.ofReal (Real.exp (-β * hamiltonian σ) / partitionFunction N n β) := by
      intro i
      have hv_pos : 0 < vmfPartition N ((β / (n : ℝ)) • cavitySpin σ i) := vmfPartition_pos N _
      have hint_u : Integrable (fun u : SpherePoint N ↦ gibbsStepDensity N n β (σ, i, u))
          (sphereUniformMeasure N) :=
        (hdens_cont.comp (continuous_const.prodMk
          (continuous_const.prodMk continuous_id))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      rw [← ofReal_integral_eq_lintegral_ofReal hint_u (Eventually.of_forall fun u ↦ hdens_nn _)]
      congr 1
      dsimp only [gibbsStepDensity]
      have hcongr : (fun u : SpherePoint N ↦
          (Real.exp (-β * hamiltonian σ) / partitionFunction N n β) *
            (Real.exp ⟪(u : VecN N), (β / (n : ℝ)) • cavitySpin σ i⟫_ℝ /
              vmfPartition N ((β / (n : ℝ)) • cavitySpin σ i))) =
          fun u : SpherePoint N ↦
            ((Real.exp (-β * hamiltonian σ) / partitionFunction N n β) /
              vmfPartition N ((β / (n : ℝ)) • cavitySpin σ i)) *
              Real.exp ⟪(u : VecN N), (β / (n : ℝ)) • cavitySpin σ i⟫_ℝ := by
        funext u; ring
      rw [hcongr, integral_const_mul, ← vmfPartition_def]
      field_simp [hv_pos.ne']
    simp_rw [hinner]
    rw [uniformIndexMeasure, lintegral_smul_measure, lintegral_count, tsum_fintype, smul_eq_mul,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hn_ne : (n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    have hn_top : (n : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top n
    rw [← mul_assoc, ENNReal.inv_mul_cancel hn_ne hn_top, one_mul]
  · have hnot_pre : ∀ p : Fin n × SpherePoint N, (σ, p) ∉ Prod.fst ⁻¹' s := fun _ hp ↦ hσ hp
    simp_rw [indicator_of_notMem (hnot_pre _), indicator_of_notMem hσ]
    simp

/-- Exchangeability of `(W_n, W_n')` under the Glauber step measure. -/
theorem gibbs_step_exchangeablePair {N n : ℕ} [NeZero N] [NeZero n] (β b : ℝ) :
    ProbabilityTheory.IsExchangeablePair (gibbsStepMeasure N n β)
      (@scaledSpinSqFluctLift N n β b) (@scaledSpinSqFluctStep N n β b) := by
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  let swapStep : GibbsStepSpace N n → GibbsStepSpace N n :=
    fun ω ↦ (stepConfig ω.1 ω.2.1 ω.2.2, ω.2.1, ω.1 ω.2.1)
  have hswap_cont : Continuous swapStep := by
    refine Continuous.prodMk ?_ ((continuous_fst.comp continuous_snd).prodMk continuous_spinEval)
    refine continuous_pi fun j ↦ ?_
    have h1 : (fun ω : GibbsStepSpace N n ↦ stepConfig ω.1 ω.2.1 ω.2.2 j) =
        fun ω ↦ if j = ω.2.1 then ω.2.2 else ω.1 j := by
      ext ω; simp [stepConfig, Function.update_apply]
    rw [h1]
    refine continuous_iff_isClosed.mpr fun C hC ↦ ?_
    have heq : (fun ω : GibbsStepSpace N n ↦ if j = ω.2.1 then ω.2.2 else ω.1 j) ⁻¹' C =
        ⋃ i : Fin n, ({ω : GibbsStepSpace N n | ω.2.1 = i} ∩
          {ω : GibbsStepSpace N n | (if j = i then ω.2.2 else ω.1 j) ∈ C}) := by
      ext ω
      simp only [mem_preimage, mem_iUnion, mem_inter_iff, Set.mem_ofPred_eq]
      constructor
      · intro h
        refine ⟨ω.2.1, rfl, ?_⟩
        by_cases hji : j = ω.2.1
        · simp only [hji, ↓reduceIte] at h ⊢; exact h
        · simp only [hji, ↓reduceIte] at h ⊢; exact h
      · rintro ⟨i, rfl, h⟩
        exact h
    rw [heq]
    refine isClosed_iUnion_of_finite fun i ↦ IsClosed.inter
      (isClosed_eq (continuous_fst.comp continuous_snd) continuous_const) ?_
    by_cases hji : j = i
    · simp only [hji, ↓reduceIte]
      exact hC.preimage (continuous_snd.comp continuous_snd)
    · simp only [hji, ↓reduceIte]
      exact hC.preimage ((continuous_apply j).comp continuous_fst)
  have hswap_invol : ∀ ω : GibbsStepSpace N n, swapStep (swapStep ω) = ω := by
    rintro ⟨σ, i, u⟩
    ext j
    · simp only [swapStep, stepConfig, Function.update_apply]
      split_ifs with hj
      · subst hj; rfl
      · rfl
    · rfl
    · simp [swapStep, stepConfig]
  have hswap_dens : ∀ ω : GibbsStepSpace N n,
      gibbsStepDensity N n β (swapStep ω) = gibbsStepDensity N n β ω := by
    rintro ⟨σ, i, u⟩
    dsimp only [swapStep, gibbsStepDensity]
    rw [cavitySpin_stepConfig]
    have h1 := neg_mul_hamiltonian_add_inner_symm hn β σ i u
    rw [cavitySpin_stepConfig] at h1
    have hexp : Real.exp (-β * hamiltonian (stepConfig σ i u)) *
        Real.exp ⟪(σ i : VecN N), (β / (n : ℝ)) • cavitySpin σ i⟫_ℝ =
        Real.exp (-β * hamiltonian σ) *
        Real.exp ⟪(u : VecN N), (β / (n : ℝ)) • cavitySpin σ i⟫_ℝ := by
      rw [← Real.exp_add, ← Real.exp_add, ← h1]
    calc (Real.exp (-β * hamiltonian (stepConfig σ i u)) / partitionFunction N n β) *
          (Real.exp ⟪(σ i : VecN N), (β / (n : ℝ)) • cavitySpin σ i⟫_ℝ /
            vmfPartition N ((β / (n : ℝ)) • cavitySpin σ i))
        = (Real.exp (-β * hamiltonian (stepConfig σ i u)) *
            Real.exp ⟪(σ i : VecN N), (β / (n : ℝ)) • cavitySpin σ i⟫_ℝ) /
            (partitionFunction N n β * vmfPartition N ((β / (n : ℝ)) • cavitySpin σ i)) := by
          ring
      _ = (Real.exp (-β * hamiltonian σ) *
            Real.exp ⟪(u : VecN N), (β / (n : ℝ)) • cavitySpin σ i⟫_ℝ) /
            (partitionFunction N n β * vmfPartition N ((β / (n : ℝ)) • cavitySpin σ i)) := by
          rw [hexp]
      _ = (Real.exp (-β * hamiltonian σ) / partitionFunction N n β) *
            (Real.exp ⟪(u : VecN N), (β / (n : ℝ)) • cavitySpin σ i⟫_ℝ /
              vmfPartition N ((β / (n : ℝ)) • cavitySpin σ i)) := by
          ring
  have hbase_mp :
      MeasurePreserving swapStep (gibbsStepBaseMeasure N n) (gibbsStepBaseMeasure N n) := by
    refine ⟨hswap_cont.measurable, ?_⟩
    refine Measure.ext fun s hs ↦ ?_
    rw [Measure.map_apply hswap_cont.measurable hs,
      ← lintegral_indicator_one (hswap_cont.measurable hs),
      ← lintegral_indicator_one hs, gibbsStepBaseMeasure]
    have hind_meas : Measurable (s.indicator (1 : GibbsStepSpace N n → ℝ≥0∞)) :=
      measurable_const.indicator hs
    have hind_swap_meas : Measurable ((swapStep ⁻¹' s).indicator (1 : GibbsStepSpace N n → ℝ≥0∞)) :=
      measurable_const.indicator (hswap_cont.measurable hs)
    have hind_swap_unc : AEMeasurable
        (Function.uncurry fun σ p ↦
          (swapStep ⁻¹' s).indicator (1 : GibbsStepSpace N n → ℝ≥0∞) (σ, p))
        ((uniformSpinMeasure N n).prod ((uniformIndexMeasure n).prod (sphereUniformMeasure N))) :=
      hind_swap_meas.aemeasurable
    have hind_unc : AEMeasurable
        (Function.uncurry fun σ p ↦ s.indicator (1 : GibbsStepSpace N n → ℝ≥0∞) (σ, p))
        ((uniformSpinMeasure N n).prod ((uniformIndexMeasure n).prod (sphereUniformMeasure N))) :=
      hind_meas.aemeasurable
    rw [lintegral_prod _ hind_swap_meas.aemeasurable, lintegral_prod _ hind_meas.aemeasurable,
      lintegral_lintegral_swap hind_swap_unc, lintegral_lintegral_swap hind_unc]
    have hmeas_iu1 : Measurable fun p : Fin n × SpherePoint N ↦
        ∫⁻ σ : SpinConfig N n, (swapStep ⁻¹' s).indicator 1 (σ, p) ∂uniformSpinMeasure N n :=
      hind_swap_meas.lintegral_prod_left'
    have hmeas_iu2 : Measurable fun p : Fin n × SpherePoint N ↦
        ∫⁻ σ : SpinConfig N n, s.indicator 1 (σ, p) ∂uniformSpinMeasure N n :=
      hind_meas.lintegral_prod_left'
    rw [lintegral_prod _ hmeas_iu1.aemeasurable, lintegral_prod _ hmeas_iu2.aemeasurable]
    refine lintegral_congr fun i ↦ ?_
    let μ_other : Measure ({j : Fin n // j ≠ i} → SpherePoint N) :=
      Measure.pi fun _ : {j : Fin n // j ≠ i} ↦ sphereUniformMeasure N
    have hsplit : MeasurePreserving (Equiv.piSplitAt i fun _ : Fin n ↦ SpherePoint N)
        (uniformSpinMeasure N n) ((sphereUniformMeasure N).prod μ_other) :=
      TauCeti.measurePreserving_piSplitAt (fun _ : Fin n ↦ sphereUniformMeasure N) i
    let e := Equiv.piSplitAt i fun _ : Fin n ↦ SpherePoint N
    have he_meas : Measurable e.symm :=
      (Homeomorph.piSplitAt (Y := fun _ : Fin n ↦ SpherePoint N)
        (i := i)).symm.continuous.measurable
    have hterm_eq : ∀ (t : Set (GibbsStepSpace N n)) (ht : MeasurableSet t),
        (∫⁻ u : SpherePoint N, ∫⁻ σ : SpinConfig N n,
          t.indicator (1 : GibbsStepSpace N n → ℝ≥0∞) (σ, i, u) ∂uniformSpinMeasure N n
          ∂sphereUniformMeasure N) =
        ∫⁻ u : SpherePoint N, ∫⁻ x : SpherePoint N, ∫⁻ σo : {j : Fin n // j ≠ i} → SpherePoint N,
          t.indicator (1 : GibbsStepSpace N n → ℝ≥0∞) (e.symm (x, σo), i, u)
          ∂μ_other ∂sphereUniformMeasure N ∂sphereUniformMeasure N := by
      intro t ht
      refine lintegral_congr fun u ↦ ?_
      have hfu : Measurable fun σ : SpinConfig N n ↦
          t.indicator (1 : GibbsStepSpace N n → ℝ≥0∞) (σ, i, u) :=
        (measurable_const.indicator ht).comp (measurable_id.prodMk measurable_const)
      have hmap_symm : Measure.map e.symm ((sphereUniformMeasure N).prod μ_other) =
          uniformSpinMeasure N n := by
        rw [← hsplit.map_eq, Measure.map_map he_meas hsplit.measurable, Equiv.symm_comp_self,
          Measure.map_id]
      rw [← hmap_symm, lintegral_map hfu he_meas]
      have hfu2 : Measurable fun q : SpherePoint N × ({j : Fin n // j ≠ i} → SpherePoint N) ↦
          t.indicator (1 : GibbsStepSpace N n → ℝ≥0∞) (e.symm q, i, u) :=
        hfu.comp he_meas
      rw [lintegral_prod _ hfu2.aemeasurable]
    rw [hterm_eq (swapStep ⁻¹' s) (hswap_cont.measurable hs), hterm_eq s hs]
    have hmeas_ux : AEMeasurable
        (Function.uncurry fun u x : SpherePoint N ↦ ∫⁻ σo : {j : Fin n // j ≠ i} → SpherePoint N,
          (swapStep ⁻¹' s).indicator (1 : GibbsStepSpace N n → ℝ≥0∞) (e.symm (x, σo), i, u)
          ∂μ_other)
        ((sphereUniformMeasure N).prod (sphereUniformMeasure N)) := by
      have h3 : Measurable fun q : (SpherePoint N × SpherePoint N) ×
          ({j : Fin n // j ≠ i} → SpherePoint N) ↦
          (swapStep ⁻¹' s).indicator (1 : GibbsStepSpace N n → ℝ≥0∞)
            (e.symm (q.1.2, q.2), i, q.1.1) :=
        (measurable_const.indicator (hswap_cont.measurable hs)).comp
          ((he_meas.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)).prodMk
            (measurable_const.prodMk (measurable_fst.comp measurable_fst)))
      exact h3.lintegral_prod_right'.aemeasurable
    rw [lintegral_lintegral_swap hmeas_ux]
    refine lintegral_congr fun x ↦ lintegral_congr fun u ↦ lintegral_congr fun σo ↦ ?_
    have hswap_e' : swapStep (e.symm (x, σo), i, u) = (e.symm (u, σo), i, x) := by
      dsimp only [swapStep, e, stepConfig]
      ext j
      · by_cases hj : j = i
        · subst hj; simp [Equiv.piSplitAt_symm_apply]
        · simp [Equiv.piSplitAt_symm_apply, hj]
      · rfl
      · simp [Equiv.piSplitAt_symm_apply]
    by_cases h : (e.symm (u, σo), i, x) ∈ s <;> simp [hswap_e', h]
  have hstep_mp : MeasurePreserving swapStep (gibbsStepMeasure N n β) (gibbsStepMeasure N n β) := by
    refine ⟨hswap_cont.measurable, ?_⟩
    refine Measure.ext fun s hs ↦ ?_
    rw [Measure.map_apply hswap_cont.measurable hs, gibbsStepMeasure,
      withDensity_apply _ (hswap_cont.measurable hs), withDensity_apply _ hs,
      ← lintegral_indicator (hswap_cont.measurable hs), ← lintegral_indicator hs]
    have hmeas_ind : Measurable fun ω : GibbsStepSpace N n ↦
        s.indicator (fun ω' ↦ ENNReal.ofReal (gibbsStepDensity N n β ω')) ω :=
      (ENNReal.measurable_ofReal.comp (continuous_gibbsStepDensity N n β).measurable).indicator hs
    calc ∫⁻ ω : GibbsStepSpace N n,
          (swapStep ⁻¹' s).indicator (fun ω' ↦ ENNReal.ofReal (gibbsStepDensity N n β ω')) ω
          ∂gibbsStepBaseMeasure N n
        = ∫⁻ ω : GibbsStepSpace N n,
            s.indicator (fun ω' ↦ ENNReal.ofReal (gibbsStepDensity N n β ω')) (swapStep ω)
            ∂gibbsStepBaseMeasure N n := by
          refine lintegral_congr fun ω ↦ ?_
          by_cases hω : swapStep ω ∈ s
          · have hω' : ω ∈ swapStep ⁻¹' s := hω
            rw [indicator_of_mem hω', indicator_of_mem hω, hswap_dens]
          · have hω' : ω ∉ swapStep ⁻¹' s := hω
            rw [indicator_of_notMem hω', indicator_of_notMem hω]
      _ = ∫⁻ ω : GibbsStepSpace N n,
            s.indicator (fun ω' ↦ ENNReal.ofReal (gibbsStepDensity N n β ω')) ω
            ∂((gibbsStepBaseMeasure N n).map swapStep) :=
          (lintegral_map hmeas_ind hswap_cont.measurable).symm
      _ = ∫⁻ ω : GibbsStepSpace N n,
            s.indicator (fun ω' ↦ ENNReal.ofReal (gibbsStepDensity N n β ω')) ω
            ∂gibbsStepBaseMeasure N n := by
          rw [hbase_mp.map_eq]
  have hW_meas : Measurable (@scaledSpinSqFluctLift N n β b) :=
    ((continuous_scaledSpinSqFluct β b).comp continuous_fst).measurable
  have hW'_meas : Measurable (@scaledSpinSqFluctStep N n β b) :=
    ((continuous_scaledSpinSqFluct β b).comp
      (continuous_fst.comp hswap_cont)).measurable
  rw [ProbabilityTheory.isExchangeablePair_iff]
  refine ⟨hW_meas, hW'_meas, ?_⟩
  have hpair_swap : (fun ω : GibbsStepSpace N n ↦
      (scaledSpinSqFluctStep β b ω, scaledSpinSqFluctLift β b ω)) =
      (fun ω : GibbsStepSpace N n ↦
        (scaledSpinSqFluctLift β b ω, scaledSpinSqFluctStep β b ω)) ∘ swapStep := by
    funext ω
    simp only [Function.comp_apply, scaledSpinSqFluctLift, scaledSpinSqFluctStep, swapStep]
    congr 1
    have h1 := congrArg Prod.fst (hswap_invol ω)
    exact congrArg (scaledSpinSqFluct β b) h1.symm
  rw [hpair_swap, ← Measure.map_map (hW_meas.prodMk hW'_meas) hswap_cont.measurable,
    hstep_mp.map_eq]

end ExchangeablePair

end Papers.arxiv_1903_02216


