module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yijin Pan, Cunhua Pan, Zhaohui Yang, Ming
   Chen, Jiangzhou Wang, "A Caching Strategy Towards Maximal D2D Assisted Offloading Gain",
   arXiv:1908.00786 (v1), https://arxiv.org/abs/1908.00786. Original paper copyright (c) 2019
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# D2D-Assisted Caching System Model and Performance Metrics

System parameters, trust-bias normalization, biased received power (BRP), signal-to-interference
ratio (SIR), interference integral constants, and closed-form D2D offloading performance metrics
for multi-group D2D-assisted content caching networks.

## Main declarations

- `Papers.arxiv_1908_00786.SystemParams`: multi-group D2D network parameter structure.
- `Papers.arxiv_1908_00786.normalizedTrustBias`: normalized group trust bias from verified
  transmissions.
- `Papers.arxiv_1908_00786.biasedReceivedPower`, `Papers.arxiv_1908_00786.receivedSIR`:
  biased received power and D2D signal-to-interference ratio.
- `Papers.arxiv_1908_00786.thetaI`, `Papers.arxiv_1908_00786.thetaB`: interference integral
  constants for co-channel D2D users and underlaid cellular base stations.
- `Papers.arxiv_1908_00786.assocProb`, `Papers.arxiv_1908_00786.activeRatio`,
  `Papers.arxiv_1908_00786.condSuccessProb`, `Papers.arxiv_1908_00786.d2dSuccessProb`,
  `Papers.arxiv_1908_00786.totalOffloadingGain`: analytical D2D association probability,
  active user ratio, conditional and overall D2D success probabilities, and offloading gain.

## Source correspondence

Formalizes Section II and Section III formulas from `arXiv:1908.00786v1`
(`2018_07_18_TMC_Version.tex`, lines 171–462):
- Trust bias normalization (Eq. (1), lines 221–224).
- Biased received power and SIR (Eqs. (2)–(3), lines 231–252).
- Total success probability and offloading gain (Eqs. (4)–(6), lines 275–289).
- Analytical expressions Proposition 1 (Eq. (7), line 297), Proposition 2 (Eq. (14),
  line 339), Proposition 3 (Eq. (21), line 377), and Eqs. (29)–(31) (lines 446–460).

## Formalization notes

None in this module; see `README.md` (`## Formalization Notes`) for intermediate algebraic notes
and domain restrictions in Sections III–IV.
-/

namespace Papers.arxiv_1908_00786

open MeasureTheory Set

public section

/-- System parameters of an `M`-group D2D-assisted caching network underlaid with cellular
downlinks (`arXiv:1908.00786v1`, Section II). -/
@[ext]
structure SystemParams (M : ℕ) where
  /-- Interested user density `λ_m > 0` in each group `m`. -/
  userDensity : Fin M → ℝ
  /-- Social trust bias `B_m > 0` in each group `m`, normalized so `∑ m, B_m = 1`. -/
  trustBias : Fin M → ℝ
  /-- D2D user transmit power `p_t > 0`. -/
  d2dPower : ℝ
  /-- Cellular base station transmit power `p_B > 0`. -/
  bsPower : ℝ
  /-- Cellular base station PPP density `λ_B ≥ 0`. -/
  bsDensity : ℝ
  /-- Path-loss exponent `α > 2` (ensuring convergence of spatial interference integrals). -/
  pathLossExp : ℝ
  /-- Maximum D2D cooperative transmission distance `R > 0`. -/
  maxDist : ℝ
  /-- Required D2D SIR threshold `γ_{th} > 0`. -/
  sirThreshold : ℝ
  /-- Positivity of interested user densities `λ_m > 0`. -/
  userDensity_pos : ∀ m, 0 < userDensity m
  /-- Positivity of group trust biases `B_m > 0`. -/
  trustBias_pos : ∀ m, 0 < trustBias m
  /-- Normalization of group trust biases `∑ m, B_m = 1`. -/
  sum_trustBias_eq_one : ∑ m, trustBias m = 1
  /-- Positivity of D2D transmit power `p_t > 0`. -/
  d2dPower_pos : 0 < d2dPower
  /-- Positivity of base station transmit power `p_B > 0`. -/
  bsPower_pos : 0 < bsPower
  /-- Nonnegativity of base station density `λ_B ≥ 0`. -/
  bsDensity_nonneg : 0 ≤ bsDensity
  /-- Path-loss exponent condition `α > 2`. -/
  two_lt_pathLossExp : 2 < pathLossExp
  /-- Positivity of maximum D2D distance `R > 0`. -/
  maxDist_pos : 0 < maxDist
  /-- Positivity of SIR threshold `γ_{th} > 0`. -/
  sirThreshold_pos : 0 < sirThreshold

/-- Normalized trust bias `B_m = N_m / ∑_k N_k` from average verified transmission counts `N`. -/
noncomputable def normalizedTrustBias {M : ℕ} (N : Fin M → ℝ) (m : Fin M) : ℝ :=
  N m / ∑ k, N k

theorem normalizedTrustBias_def {M : ℕ} (N : Fin M → ℝ) (m : Fin M) :
    normalizedTrustBias N m = N m / ∑ k, N k := by
  rw [normalizedTrustBias]

/-- Normalized trust biases sum to `1` whenever the total verified count is nonzero. -/
theorem sum_normalizedTrustBias_eq_one {M : ℕ} {N : Fin M → ℝ} (hsum : ∑ k, N k ≠ 0) :
    ∑ m, normalizedTrustBias N m = 1 := by
  simp only [normalizedTrustBias_def, ← Finset.sum_div]
  exact div_self hsum

/-- Normalized trust biases are strictly positive when all group counts `N_m` are positive. -/
theorem normalizedTrustBias_pos {M : ℕ} [NeZero M] {N : Fin M → ℝ}
    (hN : ∀ m, 0 < N m) (m : Fin M) : 0 < normalizedTrustBias N m := by
  rw [normalizedTrustBias_def]
  exact div_pos (hN m) (Finset.sum_pos (fun k _ => hN k) Finset.univ_nonempty)

/-- Biased received power `P_m(d) = p_t B_m d^{-α}` from a transmitter in group `m` at
distance `d`. -/
noncomputable def biasedReceivedPower (p_t B_m α d : ℝ) : ℝ :=
  p_t * B_m * d ^ (-α)

theorem biasedReceivedPower_def (p_t B_m α d : ℝ) :
    biasedReceivedPower p_t B_m α d = p_t * B_m * d ^ (-α) := by
  rw [biasedReceivedPower]

/-- Association selection equivalence: `P_m(d_m) > P_i(d_i)` if and only if
`d_i > (B_i / B_m)^{1/α} d_m` for positive powers, biases, exponent, and distances. -/
theorem biasedReceivedPower_gt_iff {p_t B_m B_i α d_m d_i : ℝ}
    (hpt : 0 < p_t) (hBm : 0 < B_m) (hBi : 0 < B_i)
    (hα : 0 < α) (hdm : 0 < d_m) (hdi : 0 < d_i) :
    biasedReceivedPower p_t B_i α d_i < biasedReceivedPower p_t B_m α d_m ↔
      (B_i / B_m) ^ ((1 : ℝ) / α) * d_m < d_i := by
  have h1 : biasedReceivedPower p_t B_i α d_i < biasedReceivedPower p_t B_m α d_m ↔
      B_i * d_m ^ α < B_m * d_i ^ α := by
    simp only [biasedReceivedPower_def, Real.rpow_neg hdi.le, Real.rpow_neg hdm.le,
      ← div_eq_mul_inv]
    have hdmα : 0 < d_m ^ α := Real.rpow_pos_of_pos hdm α
    have hdiα : 0 < d_i ^ α := Real.rpow_pos_of_pos hdi α
    have hmul_i : p_t * (B_i / d_i ^ α) = p_t * B_i / d_i ^ α := by ring
    have hmul_m : p_t * (B_m / d_m ^ α) = p_t * B_m / d_m ^ α := by ring
    constructor
    · intro h
      have h' : p_t * (B_i / d_i ^ α) < p_t * (B_m / d_m ^ α) := by linarith
      exact (div_lt_div_iff₀ hdiα hdmα).1 (lt_of_mul_lt_mul_left h' hpt.le)
    · intro h
      have h' : p_t * (B_i / d_i ^ α) < p_t * (B_m / d_m ^ α) :=
        mul_lt_mul_of_pos_left ((div_lt_div_iff₀ hdiα hdmα).2 h) hpt
      linarith
  rw [h1]
  have hαinv : 0 < (1 : ℝ) / α := div_pos zero_lt_one hα
  have hratio : 0 < B_i / B_m := div_pos hBi hBm
  constructor
  · intro h
    have h' : (B_i / B_m) * d_m ^ α < d_i ^ α := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ hBm]
      linarith
    have hpow := Real.rpow_lt_rpow (mul_nonneg hratio.le (Real.rpow_nonneg hdm.le α)) h' hαinv
    rw [Real.mul_rpow hratio.le (Real.rpow_nonneg hdm.le α),
      ← Real.rpow_mul hdm.le, ← Real.rpow_mul hdi.le, mul_one_div_cancel hα.ne',
      Real.rpow_one, Real.rpow_one] at hpow
    exact hpow
  · intro h
    have hpow := Real.rpow_lt_rpow
      (mul_nonneg (Real.rpow_nonneg hratio.le _) hdm.le) h hα
    rw [Real.mul_rpow (Real.rpow_nonneg hratio.le _) hdm.le,
      ← Real.rpow_mul hratio.le, one_div_mul_cancel hα.ne', Real.rpow_one] at hpow
    rw [div_mul_eq_mul_div, div_lt_iff₀ hBm] at hpow
    linarith

/-- Instantaneous received signal-to-interference ratio `SIR_m` when the serving transmitter
belongs to group `m` (`arXiv:1908.00786v1`, Eq. (3)). -/
noncomputable def receivedSIR (p_t p_B α h_m d_m I_ut I_bs : ℝ) : ℝ :=
  (p_t * h_m * d_m ^ (-α)) / (p_t * I_ut + p_B * I_bs)

theorem receivedSIR_def (p_t p_B α h_m d_m I_ut I_bs : ℝ) :
    receivedSIR p_t p_B α h_m d_m I_ut I_bs =
      (p_t * h_m * d_m ^ (-α)) / (p_t * I_ut + p_B * I_bs) := by
  rw [receivedSIR]

/-- SIR threshold event equivalence: `SIR_m > γ_{th}` if and only if
`|h_m|^2 > γ_{th} d_m^α (I_m + (p_B / p_t) Q)` (`arXiv:1908.00786v1`, Eq. (22), lines 388–389). -/
theorem receivedSIR_gt_iff {p_t p_B α h_m d_m I_ut I_bs γ_th : ℝ}
    (hpt : 0 < p_t) (hdm : 0 < d_m) (hden : 0 < p_t * I_ut + p_B * I_bs) :
    γ_th < receivedSIR p_t p_B α h_m d_m I_ut I_bs ↔
      γ_th * d_m ^ α * (I_ut + (p_B / p_t) * I_bs) < h_m := by
  rw [receivedSIR_def, lt_div_iff₀ hden, Real.rpow_neg hdm.le]
  have hdmα : 0 < d_m ^ α := Real.rpow_pos_of_pos hdm α
  have hmul : p_t * I_ut + p_B * I_bs = p_t * (I_ut + (p_B / p_t) * I_bs) := by
    field_simp [hpt.ne']
  rw [hmul]
  constructor
  · intro h
    have h1 : γ_th * (I_ut + (p_B / p_t) * I_bs) < h_m * (d_m ^ α)⁻¹ := by nlinarith
    rw [lt_mul_inv_iff₀ hdmα] at h1
    linarith
  · intro h
    have h1 : γ_th * (I_ut + (p_B / p_t) * I_bs) < h_m * (d_m ^ α)⁻¹ := by
      rw [lt_mul_inv_iff₀ hdmα]
      linarith
    nlinarith

/-- Co-channel D2D interference integral constant
`θ_I = γ_{th}^{2/α} ∫_{γ_{th}^{-2/α}}^∞ (1 + u^{α/2})^{-1} du`
(`arXiv:1908.00786v1`, Proposition 3, line 380). -/
noncomputable def thetaI (γ_th α : ℝ) : ℝ :=
  γ_th ^ ((2 : ℝ) / α) * ∫ u in Ioi (γ_th ^ (-(2 : ℝ) / α)), (1 + u ^ (α / 2))⁻¹

theorem thetaI_def (γ_th α : ℝ) :
    thetaI γ_th α =
      γ_th ^ ((2 : ℝ) / α) * ∫ u in Ioi (γ_th ^ (-(2 : ℝ) / α)), (1 + u ^ (α / 2))⁻¹ := by
  rw [thetaI]

/-- Cellular base station interference integral constant
`θ_B = (γ_{th} p_B / p_t)^{2/α} ∫_0^∞ (1 + u^{α/2})^{-1} du`
(`arXiv:1908.00786v1`, Proposition 3, line 380). -/
noncomputable def thetaB (γ_th p_B p_t α : ℝ) : ℝ :=
  (γ_th * (p_B / p_t)) ^ ((2 : ℝ) / α) * ∫ u in Ioi (0 : ℝ), (1 + u ^ (α / 2))⁻¹

theorem thetaB_def (γ_th p_B p_t α : ℝ) :
    thetaB γ_th p_B p_t α =
      (γ_th * (p_B / p_t)) ^ ((2 : ℝ) / α) * ∫ u in Ioi (0 : ℝ), (1 + u ^ (α / 2))⁻¹ := by
  rw [thetaB]

/-- Integrability of `u ↦ (1 + u^{α/2})^{-1}` on `(0, ∞)` whenever `α > 2`. -/
theorem integrableOn_inv_one_add_rpow {α : ℝ} (hα : 2 < α) :
    IntegrableOn (fun u : ℝ => (1 + u ^ (α / 2))⁻¹) (Ioi 0) volume := by
  have hp : 1 < α / 2 := by linarith
  have h1 : IntegrableOn (fun u : ℝ => (1 + u ^ (α / 2))⁻¹) (Ioc 0 1) volume := by
    refine (ContinuousOn.integrableOn_Icc ?_).mono_set Ioc_subset_Icc_self
    refine ContinuousOn.inv₀ (continuousOn_const.add ?_) ?_
    · exact ContinuousOn.rpow_const continuousOn_id (fun x hx => Or.inr (by linarith [hx.1]))
    · intro u hu
      have : 0 ≤ u ^ (α / 2) := Real.rpow_nonneg hu.1 _
      linarith
  have h2 : IntegrableOn (fun u : ℝ => (1 + u ^ (α / 2))⁻¹) (Ioi 1) volume := by
    refine (integrableOn_Ioi_rpow_of_lt (by linarith : -(α / 2) < -1) zero_lt_one).mono' ?_ ?_
    · refine Measurable.aestronglyMeasurable ?_
      exact ((measurable_id.pow_const (α / 2)).const_add 1).inv
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu1 : (1 : ℝ) < u := hu
      have hpos : 0 < u ^ (α / 2) := Real.rpow_pos_of_pos (zero_lt_one.trans hu1) _
      rw [Real.norm_of_nonneg (inv_nonneg.2 (by linarith))]
      rw [Real.rpow_neg (zero_lt_one.trans hu1).le]
      exact inv_anti₀ hpos (by linarith)
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  exact h1.union h2

/-- Strict positivity of the improper integral `∫_{a}^∞ (1 + u^{α/2})^{-1} du` for `a ≥ 0`
and `α > 2`. -/
theorem integral_Ioi_inv_one_add_rpow_pos {a α : ℝ} (ha : 0 ≤ a) (hα : 2 < α) :
    0 < ∫ u in Ioi a, (1 + u ^ (α / 2))⁻¹ := by
  have hint : IntegrableOn (fun u : ℝ => (1 + u ^ (α / 2))⁻¹) (Ioi a) volume :=
    (integrableOn_inv_one_add_rpow hα).mono_set (Ioi_subset_Ioi ha)
  rw [integral_pos_iff_support_of_nonneg_ae]
  · have hsub : Ioi a ⊆ Function.support (fun u : ℝ => (1 + u ^ (α / 2))⁻¹) := by
      intro u hu
      simp only [Function.mem_support, ne_eq, inv_eq_zero]
      have : 0 ≤ u ^ (α / 2) := Real.rpow_nonneg (ha.trans (le_of_lt hu)) _
      linarith
    rw [Measure.restrict_apply' measurableSet_Ioi, inter_eq_right.2 hsub]
    simp [Real.volume_Ioi]
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact inv_nonneg.2 (by linarith [Real.rpow_nonneg (ha.trans (le_of_lt hu)) (α / 2)])
  · exact hint

/-- Positivity of `thetaI γ_th α` for `γ_th > 0` and `α > 2`. -/
theorem thetaI_pos {γ_th α : ℝ} (hγ : 0 < γ_th) (hα : 2 < α) : 0 < thetaI γ_th α := by
  rw [thetaI_def]
  exact mul_pos (Real.rpow_pos_of_pos hγ _)
    (integral_Ioi_inv_one_add_rpow_pos (Real.rpow_nonneg hγ.le _) hα)

/-- Positivity of `thetaB γ_th p_B p_t α` for `γ_th > 0`, `p_B > 0`, `p_t > 0`, and `α > 2`. -/
theorem thetaB_pos {γ_th p_B p_t α : ℝ} (hγ : 0 < γ_th) (hpB : 0 < p_B) (hpt : 0 < p_t)
    (hα : 2 < α) : 0 < thetaB γ_th p_B p_t α := by
  rw [thetaB_def]
  exact mul_pos (Real.rpow_pos_of_pos (mul_pos hγ (div_pos hpB hpt)) _)
    (integral_Ioi_inv_one_add_rpow_pos le_rfl hα)

/-- Total caching density `x = ∑_{i=1}^M c_i`. -/
def totalCacheDensity {M : ℕ} (c : Fin M → ℝ) : ℝ :=
  ∑ i, c i

theorem totalCacheDensity_def {M : ℕ} (c : Fin M → ℝ) :
    totalCacheDensity c = ∑ i, c i := by
  rw [totalCacheDensity]

/-- Auxiliary function `f(t) = (1 - e^{-t}) / t` continuously extended by `f(0) = 1`
(`arXiv:1908.00786v1`, Eq. (30)). -/
noncomputable def successKernel (t : ℝ) : ℝ :=
  if t = 0 then 1 else (1 - Real.exp (-t)) / t

theorem successKernel_def (t : ℝ) :
    successKernel t = if t = 0 then 1 else (1 - Real.exp (-t)) / t := by
  rw [successKernel]

@[simp]
theorem successKernel_zero : successKernel 0 = 1 := by
  rw [successKernel_def]
  exact ite_eq_left rfl

theorem successKernel_of_ne_zero {t : ℝ} (ht : t ≠ 0) :
    successKernel t = (1 - Real.exp (-t)) / t := by
  rw [successKernel_def]
  exact ite_eq_right ht

namespace SystemParams

/-- Total interested user density `λ_0 = ∑_{m=1}^M λ_m` (`arXiv:1908.00786v1`, line 462). -/
def totalUserDensity {M : ℕ} (P : SystemParams M) : ℝ :=
  ∑ m, P.userDensity m

theorem totalUserDensity_def {M : ℕ} (P : SystemParams M) :
    P.totalUserDensity = ∑ m, P.userDensity m := by
  rw [totalUserDensity]

/-- Effective group weight `v_m = B_m^{2/α}` (`arXiv:1908.00786v1`, line 612). -/
noncomputable def biasWeight {M : ℕ} (P : SystemParams M) (m : Fin M) : ℝ :=
  P.trustBias m ^ ((2 : ℝ) / P.pathLossExp)

theorem biasWeight_def {M : ℕ} (P : SystemParams M) (m : Fin M) :
    P.biasWeight m = P.trustBias m ^ ((2 : ℝ) / P.pathLossExp) := by
  rw [biasWeight]

/-- Trust-weighted caching density `y = ∑_{i=1}^M v_i c_i` (`arXiv:1908.00786v1`, line 618). -/
noncomputable def weightedCacheDensity {M : ℕ} (P : SystemParams M) (c : Fin M → ℝ) : ℝ :=
  ∑ i, P.biasWeight i * c i

theorem weightedCacheDensity_def {M : ℕ} (P : SystemParams M) (c : Fin M → ℝ) :
    P.weightedCacheDensity c = ∑ i, P.biasWeight i * c i := by
  rw [weightedCacheDensity]

/-- Box feasibility predicate `0 ≤ c_m ≤ λ_m` for all groups `m` (`arXiv:1908.00786v1`,
Eq. (31b)). -/
def IsFeasibleCache {M : ℕ} (P : SystemParams M) (c : Fin M → ℝ) : Prop :=
  ∀ m, 0 ≤ c m ∧ c m ≤ P.userDensity m

theorem isFeasibleCache_iff {M : ℕ} (P : SystemParams M) (c : Fin M → ℝ) :
    P.IsFeasibleCache c ↔ ∀ m, 0 ≤ c m ∧ c m ≤ P.userDensity m := by
  rw [IsFeasibleCache]

/-- Probability `𝒫_m` that the serving UT belongs to group `m` within maximum D2D distance `R`
(`arXiv:1908.00786v1`, Proposition 1, Eq. (7)). -/
noncomputable def assocProb {M : ℕ} (P : SystemParams M) (c : Fin M → ℝ) (m : Fin M) : ℝ :=
  (P.biasWeight m * c m / P.weightedCacheDensity c) *
    (1 - Real.exp (-Real.pi * (P.biasWeight m)⁻¹ * P.weightedCacheDensity c * P.maxDist ^ 2))

theorem assocProb_def {M : ℕ} (P : SystemParams M) (c : Fin M → ℝ) (m : Fin M) :
    P.assocProb c m =
      (P.biasWeight m * c m / P.weightedCacheDensity c) *
        (1 - Real.exp
          (-Real.pi * (P.biasWeight m)⁻¹ * P.weightedCacheDensity c * P.maxDist ^ 2)) := by
  rw [assocProb]

/-- Ratio `ρ_m` of active transmitting UTs in group `m` (`arXiv:1908.00786v1`, Proposition 2,
Eq. (14)), using `TauCeti.lowerIncompleteGamma` for `Γ(a, b) = ∫_0^b t^{a-1} e^{-t} dt`. -/
noncomputable def activeRatio {M : ℕ} (P : SystemParams M) (c : Fin M → ℝ) (m : Fin M) : ℝ :=
  let urSum := ∑ k, (P.userDensity k - c k)
  let pm := P.assocProb c m
  1 - (1 + pm * urSum / ((7 / 2 : ℝ) * c m)) ^ (-(7 / 2 : ℝ)) *
    (TauCeti.lowerIncompleteGamma (7 / 2 : ℝ)
        ((urSum + (7 / 2 : ℝ) * c m / pm) * Real.pi * P.maxDist ^ 2) /
      TauCeti.lowerIncompleteGamma (7 / 2 : ℝ)
        (((7 / 2 : ℝ) * c m / pm) * Real.pi * P.maxDist ^ 2))

theorem activeRatio_def {M : ℕ} (P : SystemParams M) (c : Fin M → ℝ) (m : Fin M) :
    P.activeRatio c m =
      let urSum := ∑ k, (P.userDensity k - c k)
      let pm := P.assocProb c m
      1 - (1 + pm * urSum / ((7 / 2 : ℝ) * c m)) ^ (-(7 / 2 : ℝ)) *
        (TauCeti.lowerIncompleteGamma (7 / 2 : ℝ)
            ((urSum + (7 / 2 : ℝ) * c m / pm) * Real.pi * P.maxDist ^ 2) /
          TauCeti.lowerIncompleteGamma (7 / 2 : ℝ)
            (((7 / 2 : ℝ) * c m / pm) * Real.pi * P.maxDist ^ 2)) := by
  rw [activeRatio]

/-- Exponent parameter `φ_m` appearing in Proposition 3 (`arXiv:1908.00786v1`, line 379). -/
noncomputable def phiTerm {M : ℕ} (P : SystemParams M) (c : Fin M → ℝ) (m : Fin M) : ℝ :=
  Real.pi * P.maxDist ^ 2 *
    (∑ i, c i * (P.trustBias i / P.trustBias m) ^ ((2 : ℝ) / P.pathLossExp) +
      P.bsDensity * thetaB P.sirThreshold P.bsPower P.d2dPower P.pathLossExp +
      c m * P.activeRatio c m * thetaI P.sirThreshold P.pathLossExp)

theorem phiTerm_def {M : ℕ} (P : SystemParams M) (c : Fin M → ℝ) (m : Fin M) :
    P.phiTerm c m =
      Real.pi * P.maxDist ^ 2 *
        (∑ i, c i * (P.trustBias i / P.trustBias m) ^ ((2 : ℝ) / P.pathLossExp) +
          P.bsDensity * thetaB P.sirThreshold P.bsPower P.d2dPower P.pathLossExp +
          c m * P.activeRatio c m * thetaI P.sirThreshold P.pathLossExp) := by
  rw [phiTerm]

/-- Conditional D2D success probability `ℙ_m^{th}[SIR_m > γ_{th}]` when the serving UT is
from group `m` (`arXiv:1908.00786v1`, Proposition 3, Eq. (21)). -/
noncomputable def condSuccessProb {M : ℕ} (P : SystemParams M) (c : Fin M → ℝ) (m : Fin M) : ℝ :=
  (Real.pi * P.maxDist ^ 2 * c m / (P.assocProb c m * P.phiTerm c m)) *
    (1 - Real.exp (-P.phiTerm c m))

theorem condSuccessProb_def {M : ℕ} (P : SystemParams M) (c : Fin M → ℝ) (m : Fin M) :
    P.condSuccessProb c m =
      (Real.pi * P.maxDist ^ 2 * c m / (P.assocProb c m * P.phiTerm c m)) *
        (1 - Real.exp (-P.phiTerm c m)) := by
  rw [condSuccessProb]

/-- Total D2D success probability `ℙ_s = ∑_{m=1}^M 𝒫_m ℙ_m^{th}` (`arXiv:1908.00786v1`, Eq. (4)). -/
noncomputable def d2dSuccessProb {M : ℕ} (P : SystemParams M) (c : Fin M → ℝ) : ℝ :=
  ∑ m, P.assocProb c m * P.condSuccessProb c m

theorem d2dSuccessProb_def {M : ℕ} (P : SystemParams M) (c : Fin M → ℝ) :
    P.d2dSuccessProb c = ∑ m, P.assocProb c m * P.condSuccessProb c m := by
  rw [d2dSuccessProb]

/-- Group-`m` D2D-assisted offloading gain `𝒰_m = ℙ_s (λ_m - c_m)` (`arXiv:1908.00786v1`,
Eq. (5)). -/
noncomputable def groupOffloadingGain {M : ℕ} (P : SystemParams M) (c : Fin M → ℝ)
    (m : Fin M) : ℝ :=
  P.d2dSuccessProb c * (P.userDensity m - c m)

theorem groupOffloadingGain_def {M : ℕ} (P : SystemParams M) (c : Fin M → ℝ) (m : Fin M) :
    P.groupOffloadingGain c m = P.d2dSuccessProb c * (P.userDensity m - c m) := by
  rw [groupOffloadingGain]

/-- Total D2D-assisted offloading gain `𝒰 = ∑_{i=1}^M (λ_i - c_i) ℙ_s` (`arXiv:1908.00786v1`,
Eq. (6)). -/
noncomputable def totalOffloadingGain {M : ℕ} (P : SystemParams M) (c : Fin M → ℝ) : ℝ :=
  ∑ i, (P.userDensity i - c i) * P.d2dSuccessProb c

theorem totalOffloadingGain_def {M : ℕ} (P : SystemParams M) (c : Fin M → ℝ) :
    P.totalOffloadingGain c = ∑ i, (P.userDensity i - c i) * P.d2dSuccessProb c := by
  rw [totalOffloadingGain]

/-- Equivalent factored form `𝒰 = (λ_0 - ∑_i c_i) ℙ_s` (`arXiv:1908.00786v1`, Eq. (31a)). -/
theorem totalOffloadingGain_eq_sub_mul {M : ℕ} (P : SystemParams M) (c : Fin M → ℝ) :
    P.totalOffloadingGain c = (P.totalUserDensity - totalCacheDensity c) * P.d2dSuccessProb c := by
  rw [totalOffloadingGain_def, totalUserDensity_def, totalCacheDensity_def, ← Finset.sum_mul,
    Finset.sum_sub_distrib]

theorem biasWeight_pos {M : ℕ} (P : SystemParams M) (m : Fin M) : 0 < P.biasWeight m := by
  rw [biasWeight_def]
  exact Real.rpow_pos_of_pos (P.trustBias_pos m) _

theorem weightedCacheDensity_pos {M : ℕ} [NeZero M] (P : SystemParams M) {c : Fin M → ℝ}
    (hc : ∀ m, 0 < c m) : 0 < P.weightedCacheDensity c := by
  rw [weightedCacheDensity_def]
  exact Finset.sum_pos (fun m _ => mul_pos (P.biasWeight_pos m) (hc m)) Finset.univ_nonempty

theorem assocProb_pos {M : ℕ} [NeZero M] (P : SystemParams M) {c : Fin M → ℝ}
    (hc : ∀ m, 0 < c m) (m : Fin M) : 0 < P.assocProb c m := by
  rw [assocProb_def]
  have hy : 0 < P.weightedCacheDensity c := P.weightedCacheDensity_pos hc
  have hv : 0 < P.biasWeight m := P.biasWeight_pos m
  refine mul_pos (div_pos (mul_pos hv (hc m)) hy) ?_
  have hexp : -Real.pi * (P.biasWeight m)⁻¹ * P.weightedCacheDensity c * P.maxDist ^ 2 < 0 := by
    have hpi : 0 < Real.pi := Real.pi_pos
    have hR : 0 < P.maxDist ^ 2 := sq_pos_of_pos P.maxDist_pos
    have hinv : 0 < (P.biasWeight m)⁻¹ := inv_pos.2 hv
    nlinarith [mul_pos (mul_pos hpi hinv) (mul_pos hy hR)]
  linarith [Real.exp_lt_one_iff.2 hexp]

theorem assocProb_le_one {M : ℕ} [NeZero M] (P : SystemParams M) {c : Fin M → ℝ}
    (hc : ∀ m, 0 < c m) (m : Fin M) : P.assocProb c m ≤ 1 := by
  rw [assocProb_def]
  have hy : 0 < P.weightedCacheDensity c := P.weightedCacheDensity_pos hc
  have hv : 0 < P.biasWeight m := P.biasWeight_pos m
  have hterm : P.biasWeight m * c m ≤ P.weightedCacheDensity c := by
    rw [weightedCacheDensity_def]
    exact Finset.single_le_sum (fun i _ => mul_nonneg (P.biasWeight_pos i).le (hc i).le)
      (Finset.mem_univ m)
  have hfrac : P.biasWeight m * c m / P.weightedCacheDensity c ≤ 1 :=
    (div_le_one hy).2 hterm
  have hexp_nonneg : 0 ≤ Real.exp (-Real.pi * (P.biasWeight m)⁻¹ * P.weightedCacheDensity c *
      P.maxDist ^ 2) := Real.exp_nonneg _
  have hfactor : 1 - Real.exp (-Real.pi * (P.biasWeight m)⁻¹ * P.weightedCacheDensity c *
      P.maxDist ^ 2) ≤ 1 := by linarith
  have hfactor_nonneg : 0 ≤ 1 - Real.exp (-Real.pi * (P.biasWeight m)⁻¹ * P.weightedCacheDensity c *
      P.maxDist ^ 2) := by
    have hexp : -Real.pi * (P.biasWeight m)⁻¹ * P.weightedCacheDensity c * P.maxDist ^ 2 < 0 := by
      have hpi : 0 < Real.pi := Real.pi_pos
      have hR : 0 < P.maxDist ^ 2 := sq_pos_of_pos P.maxDist_pos
      have hinv : 0 < (P.biasWeight m)⁻¹ := inv_pos.2 hv
      nlinarith [mul_pos (mul_pos hpi hinv) (mul_pos hy hR)]
    linarith [Real.exp_lt_one_iff.2 hexp]
  nlinarith

private lemma lowerIncompleteGamma_eq_rpow_mul_integral {s x : ℝ} (hs : 0 < s) (hx : 0 < x) :
    TauCeti.lowerIncompleteGamma s x =
      x ^ s * ∫ u in (0 : ℝ)..1, u ^ (s - 1) * Real.exp (-(x * u)) := by
  rw [TauCeti.lowerIncompleteGamma_eq_integral hx.le]
  have hscale : ∫ t in (0 : ℝ)..x, t ^ (s - 1) * Real.exp (-t) =
      x * ∫ u in (0 : ℝ)..1, (x * u) ^ (s - 1) * Real.exp (-(x * u)) := by
    rw [← inv_mul_eq_iff_eq_mul₀ hx.ne']
    simpa [smul_eq_mul, mul_zero, mul_one] using
      (intervalIntegral.integral_comp_mul_left
        (fun t : ℝ => t ^ (s - 1) * Real.exp (-t)) hx.ne' (a := (0 : ℝ)) (b := (1 : ℝ))).symm
  rw [hscale]
  have hcongr : ∫ u in (0 : ℝ)..1, (x * u) ^ (s - 1) * Real.exp (-(x * u)) =
      x ^ (s - 1) * ∫ u in (0 : ℝ)..1, u ^ (s - 1) * Real.exp (-(x * u)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le zero_le_one] at hu
    rw [Real.mul_rpow hx.le hu.1]
    ring
  rw [hcongr, ← mul_assoc, ← Real.rpow_one_add' hx.le (by linarith : 1 + (s - 1) ≠ 0)]
  ring_nf

private lemma lowerIncompleteGamma_div_rpow_antitone {s a b : ℝ}
    (hs : 0 < s) (ha : 0 < a) (hab : a ≤ b) :
    b ^ (-s) * TauCeti.lowerIncompleteGamma s b ≤ a ^ (-s) * TauCeti.lowerIncompleteGamma s a := by
  have hb : 0 < b := ha.trans_le hab
  rw [lowerIncompleteGamma_eq_rpow_mul_integral hs ha,
    lowerIncompleteGamma_eq_rpow_mul_integral hs hb]
  rw [← mul_assoc (a ^ (-s)), ← Real.rpow_add ha, neg_add_cancel, Real.rpow_zero, one_mul,
    ← mul_assoc (b ^ (-s)), ← Real.rpow_add hb, neg_add_cancel, Real.rpow_zero, one_mul]
  refine intervalIntegral.integral_mono_ae_restrict zero_le_one ?_ ?_ ?_
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    refine ((TauCeti.intervalIntegrable_rpow_mul_exp_neg
      (by linarith : -1 < s - 1) 0 1).1.const_mul (Real.exp 1)).mono' ?_ ?_
    · refine Measurable.aestronglyMeasurable ?_
      exact (measurable_id.pow_const (s - 1)).mul
        (Real.measurable_exp.comp (measurable_id.const_mul b).neg)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hu.1.le _) (Real.exp_nonneg _))]
      have h1 : Real.exp (-(b * u)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [hu.1])
      have h2 : 1 ≤ Real.exp 1 * Real.exp (-u) := by
        rw [← Real.exp_add]
        exact Real.one_le_exp (by linarith [hu.2])
      calc u ^ (s - 1) * Real.exp (-(b * u))
          ≤ u ^ (s - 1) * (Real.exp 1 * Real.exp (-u)) :=
            mul_le_mul_of_nonneg_left (h1.trans h2) (Real.rpow_nonneg hu.1.le _)
        _ = Real.exp 1 * (u ^ (s - 1) * Real.exp (-u)) := by ring
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    refine ((TauCeti.intervalIntegrable_rpow_mul_exp_neg
      (by linarith : -1 < s - 1) 0 1).1.const_mul (Real.exp 1)).mono' ?_ ?_
    · refine Measurable.aestronglyMeasurable ?_
      exact (measurable_id.pow_const (s - 1)).mul
        (Real.measurable_exp.comp (measurable_id.const_mul a).neg)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hu.1.le _) (Real.exp_nonneg _))]
      have h1 : Real.exp (-(a * u)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [hu.1])
      have h2 : 1 ≤ Real.exp 1 * Real.exp (-u) := by
        rw [← Real.exp_add]
        exact Real.one_le_exp (by linarith [hu.2])
      calc u ^ (s - 1) * Real.exp (-(a * u))
          ≤ u ^ (s - 1) * (Real.exp 1 * Real.exp (-u)) :=
            mul_le_mul_of_nonneg_left (h1.trans h2) (Real.rpow_nonneg hu.1.le _)
        _ = Real.exp 1 * (u ^ (s - 1) * Real.exp (-u)) := by ring
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.2 (by nlinarith [hu.1])) (Real.rpow_nonneg hu.1 _)

theorem activeRatio_nonneg_and_lt_one {M : ℕ} [NeZero M] (P : SystemParams M) {c : Fin M → ℝ}
    (hc_pos : ∀ m, 0 < c m) (hc_le : ∀ m, c m ≤ P.userDensity m) (m : Fin M) :
    0 ≤ P.activeRatio c m ∧ P.activeRatio c m < 1 := by
  rw [activeRatio_def]
  dsimp only
  set urSum := ∑ k, (P.userDensity k - c k)
  set pm := P.assocProb c m
  have hur : 0 ≤ urSum := Finset.sum_nonneg (fun k _ => sub_nonneg.2 (hc_le k))
  have hpm : 0 < pm := P.assocProb_pos hc_pos m
  have hcm : 0 < c m := hc_pos m
  have hbase : 1 ≤ 1 + pm * urSum / ((7 / 2 : ℝ) * c m) := by
    have : 0 ≤ pm * urSum / ((7 / 2 : ℝ) * c m) :=
      div_nonneg (mul_nonneg hpm.le hur) (by positivity)
    linarith
  have hpow_pos : 0 < (1 + pm * urSum / ((7 / 2 : ℝ) * c m)) ^ (-(7 / 2 : ℝ)) :=
    Real.rpow_pos_of_pos (by linarith) _
  set a := ((7 / 2 : ℝ) * c m / pm) * Real.pi * P.maxDist ^ 2
  set b := (urSum + (7 / 2 : ℝ) * c m / pm) * Real.pi * P.maxDist ^ 2
  have ha : 0 < a := by
    have hpi : 0 < Real.pi := Real.pi_pos
    have hR : 0 < P.maxDist ^ 2 := sq_pos_of_pos P.maxDist_pos
    positivity
  have hab : a ≤ b := by
    have hpi : 0 < Real.pi := Real.pi_pos
    have hR : 0 < P.maxDist ^ 2 := sq_pos_of_pos P.maxDist_pos
    dsimp only [a, b]
    nlinarith [mul_pos hpi hR]
  have hgam_den_pos : 0 < TauCeti.lowerIncompleteGamma (7 / 2 : ℝ) a := by
    have hreg := TauCeti.regularizedGamma_pos (by norm_num : (0 : ℝ) < 7 / 2) ha
    rw [TauCeti.regularizedGamma_eq_div] at hreg
    exact (div_pos_iff.1 hreg).elim (fun h => h.1) (fun h => absurd h.2 (not_lt.2
      (Real.Gamma_pos_of_pos (by norm_num)).le))
  have hgam_num_pos : 0 < TauCeti.lowerIncompleteGamma (7 / 2 : ℝ) b := by
    have hreg := TauCeti.regularizedGamma_pos (by norm_num : (0 : ℝ) < 7 / 2) (ha.trans_le hab)
    rw [TauCeti.regularizedGamma_eq_div] at hreg
    exact (div_pos_iff.1 hreg).elim (fun h => h.1) (fun h => absurd h.2 (not_lt.2
      (Real.Gamma_pos_of_pos (by norm_num)).le))
  have hratio_pos : 0 < TauCeti.lowerIncompleteGamma (7 / 2 : ℝ) b /
      TauCeti.lowerIncompleteGamma (7 / 2 : ℝ) a := div_pos hgam_num_pos hgam_den_pos
  have hbase_eq : 1 + pm * urSum / ((7 / 2 : ℝ) * c m) = b / a := by
    dsimp only [a, b]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hR : P.maxDist ≠ 0 := P.maxDist_pos.ne'
    field_simp [hpm.ne', hcm.ne', hpi, hR]
    ring
  have hprod_le : (1 + pm * urSum / ((7 / 2 : ℝ) * c m)) ^ (-(7 / 2 : ℝ)) *
      (TauCeti.lowerIncompleteGamma (7 / 2 : ℝ) b /
        TauCeti.lowerIncompleteGamma (7 / 2 : ℝ) a) ≤ 1 := by
    rw [hbase_eq, Real.rpow_neg (div_nonneg (ha.trans_le hab).le ha.le),
      Real.div_rpow (ha.trans_le hab).le ha.le, inv_div]
    have hanti := lowerIncompleteGamma_div_rpow_antitone (by norm_num : (0 : ℝ) < 7 / 2) ha hab
    have ha_pow : 0 < a ^ (7 / 2 : ℝ) := Real.rpow_pos_of_pos ha _
    calc a ^ (7 / 2 : ℝ) / b ^ (7 / 2 : ℝ) *
          (TauCeti.lowerIncompleteGamma (7 / 2 : ℝ) b /
            TauCeti.lowerIncompleteGamma (7 / 2 : ℝ) a)
        = a ^ (7 / 2 : ℝ) * (b ^ (-(7 / 2 : ℝ)) * TauCeti.lowerIncompleteGamma (7 / 2 : ℝ) b) /
            TauCeti.lowerIncompleteGamma (7 / 2 : ℝ) a := by
          rw [Real.rpow_neg (ha.trans_le hab).le]
          ring
      _ ≤ a ^ (7 / 2 : ℝ) * (a ^ (-(7 / 2 : ℝ)) * TauCeti.lowerIncompleteGamma (7 / 2 : ℝ) a) /
            TauCeti.lowerIncompleteGamma (7 / 2 : ℝ) a := by
          gcongr
      _ = 1 := by
          rw [← mul_assoc, ← Real.rpow_add ha, add_neg_cancel, Real.rpow_zero, one_mul,
            div_self hgam_den_pos.ne']
  constructor
  · linarith
  · linarith [mul_pos hpow_pos hratio_pos]

theorem phiTerm_pos {M : ℕ} [NeZero M] (P : SystemParams M) {c : Fin M → ℝ}
    (hc_pos : ∀ m, 0 < c m) (hc_le : ∀ m, c m ≤ P.userDensity m) (m : Fin M) :
    0 < P.phiTerm c m := by
  rw [phiTerm_def]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hR : 0 < P.maxDist ^ 2 := sq_pos_of_pos P.maxDist_pos
  have hsum_pos : 0 < ∑ i, c i * (P.trustBias i / P.trustBias m) ^ ((2 : ℝ) / P.pathLossExp) := by
    refine Finset.sum_pos (fun i _ => ?_) Finset.univ_nonempty
    exact mul_pos (hc_pos i)
      (Real.rpow_pos_of_pos (div_pos (P.trustBias_pos i) (P.trustBias_pos m)) _)
  have hB_nonneg : 0 ≤ P.bsDensity * thetaB P.sirThreshold P.bsPower P.d2dPower P.pathLossExp :=
    mul_nonneg P.bsDensity_nonneg
      (thetaB_pos P.sirThreshold_pos P.bsPower_pos P.d2dPower_pos P.two_lt_pathLossExp).le
  have hI_nonneg : 0 ≤ c m * P.activeRatio c m * thetaI P.sirThreshold P.pathLossExp :=
    mul_nonneg (mul_nonneg (hc_pos m).le (P.activeRatio_nonneg_and_lt_one hc_pos hc_le m).1)
      (thetaI_pos P.sirThreshold_pos P.two_lt_pathLossExp).le
  exact mul_pos (mul_pos hpi hR) (by linarith)

/-- Factored form `ℙ_s = π R^2 ∑_{m=1}^M c_m f(φ_m)` (`arXiv:1908.00786v1`, Eq. (29)). -/
theorem d2dSuccessProb_eq_sum_successKernel {M : ℕ} [NeZero M] (P : SystemParams M) {c : Fin M → ℝ}
    (hc_pos : ∀ m, 0 < c m) (hc_le : ∀ m, c m ≤ P.userDensity m) :
    P.d2dSuccessProb c = Real.pi * P.maxDist ^ 2 * ∑ m, c m * successKernel (P.phiTerm c m) := by
  rw [d2dSuccessProb_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hpm : P.assocProb c m ≠ 0 := (P.assocProb_pos hc_pos m).ne'
  have hphi : P.phiTerm c m ≠ 0 := (P.phiTerm_pos hc_pos hc_le m).ne'
  rw [condSuccessProb_def, successKernel_of_ne_zero hphi]
  field_simp [hpm, hphi]

end SystemParams

/-- Intended-domain inhabitation witness (`M = 2`, matching `arXiv:1908.00786v1`, Fig. 5):
`λ = (0.02, 0.02)`, `B = (0.1, 0.9)`, `α = 3`, `R = 15`, `γ_{th} = 2`. -/
theorem exists_systemParams_fin2 :
    ∃ (P : SystemParams 2) (c : Fin 2 → ℝ),
      (∀ m, 0 < c m) ∧ P.IsFeasibleCache c ∧ 0 < P.totalOffloadingGain c := by
  let P : SystemParams 2 :=
    { userDensity := ![0.02, 0.02]
      trustBias := ![0.1, 0.9]
      d2dPower := 0.0316
      bsPower := 0.1
      bsDensity := 0.0001
      pathLossExp := 3
      maxDist := 15
      sirThreshold := 2
      userDensity_pos := by intro m; fin_cases m <;> norm_num
      trustBias_pos := by intro m; fin_cases m <;> norm_num
      sum_trustBias_eq_one := by simp [Fin.sum_univ_two]; norm_num
      d2dPower_pos := by norm_num
      bsPower_pos := by norm_num
      bsDensity_nonneg := by norm_num
      two_lt_pathLossExp := by norm_num
      maxDist_pos := by norm_num
      sirThreshold_pos := by norm_num }
  let c : Fin 2 → ℝ := ![0.01, 0.01]
  have hc_pos : ∀ m, 0 < c m := by intro m; fin_cases m <;> norm_num [c]
  have hc_feas : P.IsFeasibleCache c := by
    rw [SystemParams.isFeasibleCache_iff]
    intro m
    fin_cases m <;> constructor <;> norm_num [P, c]
  refine ⟨P, c, hc_pos, hc_feas, ?_⟩
  rw [P.totalOffloadingGain_eq_sub_mul, P.d2dSuccessProb_eq_sum_successKernel hc_pos
    (fun m => (hc_feas m).2)]
  have hsub : 0 < P.totalUserDensity - totalCacheDensity c := by
    simp [SystemParams.totalUserDensity_def, totalCacheDensity_def, Fin.sum_univ_two, P, c]
    norm_num
  have hsum_pos : 0 < ∑ m, c m * successKernel (P.phiTerm c m) := by
    refine Finset.sum_pos (fun m _ => ?_) Finset.univ_nonempty
    have hphi := P.phiTerm_pos hc_pos (fun k => (hc_feas k).2) m
    rw [successKernel_of_ne_zero hphi.ne']
    have hexp : Real.exp (-P.phiTerm c m) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    exact mul_pos (hc_pos m) (div_pos (by linarith) hphi)
  exact mul_pos hsub (mul_pos (mul_pos Real.pi_pos (sq_pos_of_pos P.maxDist_pos)) hsum_pos)

/-- Intended-domain inhabitation witness (`M = 3`, matching `arXiv:1908.00786v1`, Fig. 1):
`λ = (0.1, 0.1, 0.1)`, `B = (0.1, 0.3, 0.6)`, `c = (0.05, 0.09, 0.08)`, `α = 3`, `R = 15`. -/
theorem exists_systemParams_fin3 :
    ∃ (P : SystemParams 3) (c : Fin 3 → ℝ),
      (∀ m, 0 < c m) ∧ P.IsFeasibleCache c ∧ 0 < P.totalOffloadingGain c := by
  let P : SystemParams 3 :=
    { userDensity := ![0.1, 0.1, 0.1]
      trustBias := ![0.1, 0.3, 0.6]
      d2dPower := 0.0316
      bsPower := 0.1
      bsDensity := 0.0001
      pathLossExp := 3
      maxDist := 15
      sirThreshold := 2
      userDensity_pos := by intro m; fin_cases m <;> norm_num
      trustBias_pos := by intro m; fin_cases m <;> norm_num
      sum_trustBias_eq_one := by simp [Fin.sum_univ_three]; norm_num
      d2dPower_pos := by norm_num
      bsPower_pos := by norm_num
      bsDensity_nonneg := by norm_num
      two_lt_pathLossExp := by norm_num
      maxDist_pos := by norm_num
      sirThreshold_pos := by norm_num }
  let c : Fin 3 → ℝ := ![0.05, 0.09, 0.08]
  have hc_pos : ∀ m, 0 < c m := by intro m; fin_cases m <;> norm_num [c]
  have hc_feas : P.IsFeasibleCache c := by
    rw [SystemParams.isFeasibleCache_iff]
    intro m
    fin_cases m <;> constructor <;> norm_num [P, c]
  refine ⟨P, c, hc_pos, hc_feas, ?_⟩
  rw [P.totalOffloadingGain_eq_sub_mul, P.d2dSuccessProb_eq_sum_successKernel hc_pos
    (fun m => (hc_feas m).2)]
  have hsub : 0 < P.totalUserDensity - totalCacheDensity c := by
    simp [SystemParams.totalUserDensity_def, totalCacheDensity_def, Fin.sum_univ_three, P, c]
    norm_num
  have hsum_pos : 0 < ∑ m, c m * successKernel (P.phiTerm c m) := by
    refine Finset.sum_pos (fun m _ => ?_) Finset.univ_nonempty
    have hphi := P.phiTerm_pos hc_pos (fun k => (hc_feas k).2) m
    rw [successKernel_of_ne_zero hphi.ne']
    have hexp : Real.exp (-P.phiTerm c m) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    exact mul_pos (hc_pos m) (div_pos (by linarith) hphi)
  exact mul_pos hsub (mul_pos (mul_pos Real.pi_pos (sq_pos_of_pos P.maxDist_pos)) hsum_pos)

end

end Papers.arxiv_1908_00786
