module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elahe Sorouri, Madjid Eshaghi Gordji, Reza.
   Memarbashi, "An Analysis of a Fishing Model with Nonlinear Harvesting Function",
   arXiv:1905.05823, https://arxiv.org/abs/1905.05823. Original paper copyright (c) 2019 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.BernoulliVerhulst
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Population Dynamics and Equilibrium Harvesting with Quadratic Catch

Formalizes the dynamical systems analysis of the logistic fishery model with nonlinear harvesting
function `H = q * E * N ^ 2` from Section 2 ("Model formulation and basic properties") of
`arXiv:1905.05823`.

## Main declarations

- `Papers.arxiv_1905_05823.netGrowth`: logistic net growth `r * N * (1 - N / K)`.
- `Papers.arxiv_1905_05823.nonlinearHarvest`: quadratic harvest `q * E * N ^ 2`.
- `Papers.arxiv_1905_05823.harvestedField`: right-hand side `W - H` of the harvested logistic ODE.
- `Papers.arxiv_1905_05823.effectiveCapacity`: effective carrying capacity
  `K₀ = r * K / (r + q * E * K)`.
- `Papers.arxiv_1905_05823.subCapacitySol`, `Papers.arxiv_1905_05823.superCapacitySol`: exact
  closed-form separation-of-variables solution branches for `N(0) < K₀` and `N(0) > K₀`.
- `Papers.arxiv_1905_05823.harvestedField_eq_bernoulliVerhulstField`,
  `Papers.arxiv_1905_05823.deriv_harvestedField_zero`,
  `Papers.arxiv_1905_05823.deriv_harvestedField_effectiveCapacity`,
  `Papers.arxiv_1905_05823.hasDerivAt_log_ratio_of_hasDerivAt_harvestedField`,
  `Papers.arxiv_1905_05823.subCapacitySol_eq_bernoulliVerhulstSol`,
  `Papers.arxiv_1905_05823.superCapacitySol_eq_bernoulliVerhulstSol`,
  `Papers.arxiv_1905_05823.tendsto_subCapacitySol_atTop`,
  `Papers.arxiv_1905_05823.tendsto_superCapacitySol_atTop`,
  `Papers.arxiv_1905_05823.abs_bernoulliVerhulstSol_sub_effectiveCapacity_le`: equivalence with
  the Verhulst logistic equation `ODE.bernoulliVerhulstField _ _ 1`, equilibrium stability,
  separation-of-variables derivative identity, IVP uniqueness, and asymptotic convergence to `K₀`.
- `Papers.arxiv_1905_05823.eqHarvest`,
  `Papers.arxiv_1905_05823.eqBiomass_iff_harvest_eq_netGrowth`: equilibrium biomass and harvest
  curve (Equations (2.2)–(2.3)).
- `Papers.arxiv_1905_05823.errata_line126_deriv_effectiveCapacity_counterexample`: counterexample
  showing the missing factor `r` in the second numerator term of `df(K₀)/dN` in Section 2.

## Source correspondence

- `main.tex` (arXiv:1905.05823), Section 2 (,
  , , and surrounding prose).

## Formalization Notes

In `main.tex` (line 126), the derivative at `K₀` is printed as
`(-r^2 - q * E * K) / (r + q * E * K)` instead of `-r = (-r^2 - r * q * E * K) / (r + q * E * K)`;
the inequality `< 0` remains valid, and `errata_line126_deriv_effectiveCapacity_counterexample`
exhibits an explicit counterexample to the printed equality.
-/

public section

noncomputable section

open Filter Set
open scoped Topology

namespace Papers.arxiv_1905_05823

/-! ### 1. Net growth, nonlinear harvesting, and effective carrying capacity -/

/-- Logistic net biological growth `W = r * N * (1 - N / K)`. -/
@[expose] def netGrowth (r K N : ℝ) : ℝ := r * N * (1 - N / K)

/-- Definitional expansion of `netGrowth`. -/
theorem netGrowth_def (r K : ℝ) : netGrowth r K = fun N ↦ r * N * (1 - N / K) := rfl

/-- Pointwise evaluation of `netGrowth`. -/
@[simp, grind =]
theorem netGrowth_apply (r K N : ℝ) : netGrowth r K N = r * N * (1 - N / K) := rfl

/-- Quadratic nonlinear harvesting rate `H = q * E * N ^ 2`. -/
@[expose] def nonlinearHarvest (q E N : ℝ) : ℝ := q * E * N ^ 2

/-- Definitional expansion of `nonlinearHarvest`. -/
theorem nonlinearHarvest_def (q E : ℝ) : nonlinearHarvest q E = fun N ↦ q * E * N ^ 2 := rfl

/-- Pointwise evaluation of `nonlinearHarvest`. -/
@[simp, grind =]
theorem nonlinearHarvest_apply (q E N : ℝ) : nonlinearHarvest q E N = q * E * N ^ 2 := rfl

/-- Right-hand side `f(N) = r * N * (1 - N / K) - q * E * N ^ 2` of the population dynamics ODE. -/
@[expose] def harvestedField (r K q E N : ℝ) : ℝ := r * N * (1 - N / K) - q * E * N ^ 2

/-- Definitional expansion of `harvestedField`. -/
theorem harvestedField_def (r K q E : ℝ) :
    harvestedField r K q E = fun N ↦ r * N * (1 - N / K) - q * E * N ^ 2 := rfl

/-- Pointwise evaluation of `harvestedField`. -/
@[simp, grind =]
theorem harvestedField_apply (r K q E N : ℝ) :
    harvestedField r K q E N = r * N * (1 - N / K) - q * E * N ^ 2 := rfl

/-- Net growth minus harvest equals `harvestedField`. -/
theorem netGrowth_sub_nonlinearHarvest (r K q E N : ℝ) :
    netGrowth r K N - nonlinearHarvest q E N = harvestedField r K q E N := rfl

/-- Effective carrying capacity `K₀ = r * K / (r + q * E * K)` under quadratic harvesting. -/
@[expose] def effectiveCapacity (r K q E : ℝ) : ℝ := r * K / (r + q * E * K)

/-- Definitional expansion of `effectiveCapacity`. -/
theorem effectiveCapacity_def (r K q : ℝ) :
    effectiveCapacity r K q = fun E ↦ r * K / (r + q * E * K) := rfl

/-- Pointwise evaluation of `effectiveCapacity`. -/
@[simp, grind =]
theorem effectiveCapacity_apply (r K q E : ℝ) :
    effectiveCapacity r K q E = r * K / (r + q * E * K) := rfl

/-- Equilibrium harvest `H = q * E * (r * K / (r + q * E * K)) ^ 2` as a function of effort `E`. -/
@[expose] def eqHarvest (r K q E : ℝ) : ℝ := q * E * (r * K / (r + q * E * K)) ^ 2

/-- Definitional expansion of `eqHarvest`. -/
theorem eqHarvest_def (r K q : ℝ) :
    eqHarvest r K q = fun E ↦ q * E * (r * K / (r + q * E * K)) ^ 2 := rfl

/-- Pointwise evaluation of `eqHarvest`. -/
@[simp, grind =]
theorem eqHarvest_apply (r K q E : ℝ) :
    eqHarvest r K q E = q * E * (r * K / (r + q * E * K)) ^ 2 := rfl

/-- Positivity of `r + q * E * K` under standard model parameter bounds. -/
theorem add_mul_mul_pos {r K q E : ℝ} (hr : 0 < r) (hK : 0 < K) (hq : 0 ≤ q) (hE : 0 ≤ E) :
    0 < r + q * E * K := by
  have hqEK : 0 ≤ q * E * K := mul_nonneg (mul_nonneg hq hE) hK.le
  linarith

/-- The effective carrying capacity `K₀` is strictly positive whenever `r, K > 0` and
`q, E ≥ 0`. -/
theorem effectiveCapacity_pos {r K q E : ℝ} (hr : 0 < r) (hK : 0 < K) (hq : 0 ≤ q) (hE : 0 ≤ E) :
    0 < effectiveCapacity r K q E :=
  div_pos (mul_pos hr hK) (add_mul_mul_pos hr hK hq hE)

/-- The effective carrying capacity never exceeds the natural carrying capacity `K`. -/
theorem effectiveCapacity_le {r K q E : ℝ} (hr : 0 < r) (hK : 0 < K) (hq : 0 ≤ q) (hE : 0 ≤ E) :
    effectiveCapacity r K q E ≤ K := by
  rw [effectiveCapacity_apply, div_le_iff₀ (add_mul_mul_pos hr hK hq hE)]
  have hqEK : 0 ≤ q * E * K := mul_nonneg (mul_nonneg hq hE) hK.le
  nlinarith

/-- Rewriting the harvested logistic vector field `f(N) = r * N * (1 - N / K) - q * E * N ^ 2`
as the pure Verhulst logistic field `r * N * (1 - N / K₀)` with effective capacity `K₀`. -/
theorem harvestedField_eq_bernoulliVerhulstField {r K q E : ℝ}
    (hr : r ≠ 0) (hK : K ≠ 0) (N : ℝ) :
    harvestedField r K q E N =
      ODE.bernoulliVerhulstField r (effectiveCapacity r K q E) 1 N := by
  rw [harvestedField_apply, ODE.bernoulliVerhulstField_apply, effectiveCapacity_apply,
    Real.rpow_one]
  field_simp [hK, hr]
  ring

/-- The equilibria of `harvestedField r K q E` are precisely `N = 0` and
`N = effectiveCapacity r K q E`. -/
theorem harvestedField_eq_zero_iff {r K q E N : ℝ}
    (hr : 0 < r) (hK : 0 < K) (hq : 0 ≤ q) (hE : 0 ≤ E) :
    harvestedField r K q E N = 0 ↔ N = 0 ∨ N = effectiveCapacity r K q E := by
  have hK₀ : effectiveCapacity r K q E ≠ 0 := (effectiveCapacity_pos hr hK hq hE).ne'
  rw [harvestedField_eq_bernoulliVerhulstField hr.ne' hK.ne', ODE.bernoulliVerhulstField_apply,
    Real.rpow_one, mul_eq_zero, mul_eq_zero, or_iff_right hr.ne']
  constructor
  · rintro (rfl | hsub)
    · exact Or.inl rfl
    · right
      have hdiv : N / effectiveCapacity r K q E = 1 := by linarith
      exact (div_eq_one_iff_eq hK₀).mp hdiv
  · rintro (rfl | rfl)
    · exact Or.inl rfl
    · right
      rw [div_self hK₀, sub_self]

/-! ### 2. Linearized stability at the equilibria `0` and `K₀` -/

/-- Exact derivative of the vector field `f(N) = r * N * (1 - N / K) - q * E * N ^ 2`. -/
theorem hasDerivAt_harvestedField {r K q E : ℝ} (hK : K ≠ 0) (N : ℝ) :
    HasDerivAt (harvestedField r K q E) (r - 2 * (r * N / K) - 2 * q * E * N) N := by
  have hf : harvestedField r K q E = fun x ↦ r * x - (r / K + q * E) * x ^ 2 := by
    funext x
    rw [harvestedField_apply]
    field_simp [hK]
    ring
  rw [hf]
  have h1 : HasDerivAt (fun x : ℝ ↦ r * x) r N := by
    simpa using (hasDerivAt_id N).const_mul r
  have h2 : HasDerivAt (fun x : ℝ ↦ (r / K + q * E) * x ^ 2)
      ((r / K + q * E) * (2 * N)) N := by
    simpa using ((hasDerivAt_pow 2 N).const_mul (r / K + q * E))
  refine (h1.sub h2).congr_deriv ?_
  field_simp [hK]
  ring

/-- At the trivial equilibrium `N = 0`, `f'(0) = r > 0` (linearly unstable). -/
theorem deriv_harvestedField_zero {r K q E : ℝ} (hK : K ≠ 0) :
    deriv (harvestedField r K q E) 0 = r := by
  simpa using (hasDerivAt_harvestedField (r := r) (q := q) (E := E) hK 0).deriv

/-- At the nontrivial equilibrium `K₀ = r * K / (r + q * E * K)`, `f'(K₀) = -r`. -/
theorem deriv_harvestedField_effectiveCapacity {r K q E : ℝ}
    (hK : K ≠ 0) (hrq : r + q * E * K ≠ 0) :
    deriv (harvestedField r K q E) (effectiveCapacity r K q E) = -r := by
  rw [(hasDerivAt_harvestedField (r := r) (q := q) (E := E) hK (effectiveCapacity r K q E)).deriv,
    effectiveCapacity_apply]
  have hrq' : r + K * q * E ≠ 0 := by convert hrq using 1; ring
  field_simp [hK, hrq, hrq']
  ring

/-- Corrected rational expression for `f'(K₀)` and its strict negativity for `r > 0`. -/
theorem deriv_harvestedField_effectiveCapacity_eq_corrected {r K q E : ℝ}
    (hr : 0 < r) (hK : 0 < K) (hq : 0 ≤ q) (hE : 0 ≤ E) :
    deriv (harvestedField r K q E) (effectiveCapacity r K q E) =
        (-r ^ 2 - r * q * E * K) / (r + q * E * K) ∧
      deriv (harvestedField r K q E) (effectiveCapacity r K q E) < 0 := by
  have hrq : r + q * E * K ≠ 0 := (add_mul_mul_pos hr hK hq hE).ne'
  rw [deriv_harvestedField_effectiveCapacity hK.ne' hrq]
  refine ⟨?_, by linarith⟩
  field_simp [hrq]
  ring

/-- Counterexample showing that the printed formula `(-r^2 - q * E * K) / (r + q * E * K)` in
Section 2 (line 126 of `main.tex`) differs from `deriv (harvestedField r K q E) K₀` when
`r ≠ 1` and `q * E * K ≠ 0`. -/
theorem errata_line126_deriv_effectiveCapacity_counterexample :
    ∃ (r K q E : ℝ), 0 < r ∧ 0 < K ∧ 0 ≤ q ∧ 0 ≤ E ∧
      deriv (harvestedField r K q E) (effectiveCapacity r K q E) ≠
        (-r ^ 2 - q * E * K) / (r + q * E * K) := by
  refine ⟨2, 1, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [deriv_harvestedField_effectiveCapacity (by norm_num) (by norm_num)]
  norm_num

/-! ### 3. Separation of variables, exact solutions, and asymptotic stability -/

/-- Integration constant `B = N₀ / |K₀ - N₀|` from Section 2. -/
@[expose] def paperB (K₀ N₀ : ℝ) : ℝ := N₀ / |K₀ - N₀|

/-- Definitional expansion of `paperB`. -/
theorem paperB_def (K₀ : ℝ) : paperB K₀ = fun N₀ ↦ N₀ / |K₀ - N₀| := rfl

/-- Pointwise evaluation of `paperB`. -/
@[grind =]
theorem paperB_apply (K₀ N₀ : ℝ) : paperB K₀ N₀ = N₀ / |K₀ - N₀| := rfl

/-- Sub-capacity separation-of-variables solution branch
`N(t) = B * K₀ * exp (r * t) / (1 + B * exp (r * t))` for `N₀ < K₀`. -/
@[expose] def subCapacitySol (r K₀ N₀ t : ℝ) : ℝ :=
  paperB K₀ N₀ * K₀ * Real.exp (r * t) / (1 + paperB K₀ N₀ * Real.exp (r * t))

/-- Definitional expansion of `subCapacitySol`. -/
theorem subCapacitySol_def (r K₀ N₀ : ℝ) :
    subCapacitySol r K₀ N₀ =
      fun t ↦ paperB K₀ N₀ * K₀ * Real.exp (r * t) / (1 + paperB K₀ N₀ * Real.exp (r * t)) :=
  rfl

/-- Pointwise evaluation of `subCapacitySol`. -/
@[grind =]
theorem subCapacitySol_apply (r K₀ N₀ t : ℝ) :
    subCapacitySol r K₀ N₀ t =
      paperB K₀ N₀ * K₀ * Real.exp (r * t) / (1 + paperB K₀ N₀ * Real.exp (r * t)) :=
  rfl

/-- Super-capacity separation-of-variables solution branch
`N(t) = -B * K₀ * exp (r * t) / (1 - B * exp (r * t))` for `K₀ < N₀`. -/
@[expose] def superCapacitySol (r K₀ N₀ t : ℝ) : ℝ :=
  -paperB K₀ N₀ * K₀ * Real.exp (r * t) / (1 - paperB K₀ N₀ * Real.exp (r * t))

/-- Definitional expansion of `superCapacitySol`. -/
theorem superCapacitySol_def (r K₀ N₀ : ℝ) :
    superCapacitySol r K₀ N₀ =
      fun t ↦ -paperB K₀ N₀ * K₀ * Real.exp (r * t) / (1 - paperB K₀ N₀ * Real.exp (r * t)) :=
  rfl

/-- Pointwise evaluation of `superCapacitySol`. -/
@[grind =]
theorem superCapacitySol_apply (r K₀ N₀ t : ℝ) :
    superCapacitySol r K₀ N₀ t =
      -paperB K₀ N₀ * K₀ * Real.exp (r * t) / (1 - paperB K₀ N₀ * Real.exp (r * t)) :=
  rfl

/-- Separation-of-variables differential identity: for any positive solution `N` of the harvested
logistic ODE with `N(t) ≠ K₀`, `(d/dt) log (N(t) / |K₀ - N(t)|) = r`. -/
theorem hasDerivAt_log_ratio_of_hasDerivAt_harvestedField {r K q E : ℝ}
    (hr : r ≠ 0) (hK : K ≠ 0) (hrq : r + q * E * K ≠ 0) {N : ℝ → ℝ} {t : ℝ}
    (hN_pos : 0 < N t) (hN_ne : N t ≠ effectiveCapacity r K q E)
    (hN_deriv : HasDerivAt N (harvestedField r K q E (N t)) t) :
    HasDerivAt (fun s ↦ Real.log (N s / |effectiveCapacity r K q E - N s|)) r t := by
  set K₀ := effectiveCapacity r K q E
  have hlogN : HasDerivAt (fun s ↦ Real.log (N s)) (harvestedField r K q E (N t) / N t) t :=
    hN_deriv.log hN_pos.ne'
  have hdiff_ne : K₀ - N t ≠ 0 := sub_ne_zero.mpr hN_ne.symm
  have hsub_deriv : HasDerivAt (fun s ↦ K₀ - N s) (-harvestedField r K q E (N t)) t := by
    convert (hasDerivAt_const t K₀).sub hN_deriv using 1
    ring
  have hlogAbs : HasDerivAt (fun s ↦ Real.log |K₀ - N s|)
      (-harvestedField r K q E (N t) / (K₀ - N t)) t := by
    rcases lt_or_gt_of_ne hdiff_ne with hlt | hgt
    · have hev : (fun s ↦ Real.log |K₀ - N s|) =ᶠ[𝓝 t] fun s ↦ Real.log (-(K₀ - N s)) := by
        have hcont : ContinuousAt (fun s ↦ K₀ - N s) t := hsub_deriv.continuousAt
        filter_upwards [hcont.eventually (Iio_mem_nhds hlt)] with s hs
        rw [abs_of_neg hs]
      have hderiv_neg : HasDerivAt (fun s ↦ Real.log (-(K₀ - N s)))
          ((- -harvestedField r K q E (N t)) / (-(K₀ - N t))) t :=
        hsub_deriv.neg.log (neg_ne_zero.mpr hdiff_ne)
      refine (hderiv_neg.congr_of_eventuallyEq hev).congr_deriv ?_
      have hneg_ne : -(K₀ - N t) ≠ 0 := neg_ne_zero.mpr hdiff_ne
      field_simp [hdiff_ne, hneg_ne]
    · have hev : (fun s ↦ Real.log |K₀ - N s|) =ᶠ[𝓝 t] fun s ↦ Real.log (K₀ - N s) := by
        have hcont : ContinuousAt (fun s ↦ K₀ - N s) t := hsub_deriv.continuousAt
        filter_upwards [hcont.eventually (Ioi_mem_nhds hgt)] with s hs
        rw [abs_of_pos hs]
      exact (hsub_deriv.log hdiff_ne).congr_of_eventuallyEq hev
  have hev_log : (fun s ↦ Real.log (N s / |K₀ - N s|)) =ᶠ[𝓝 t]
      fun s ↦ Real.log (N s) - Real.log |K₀ - N s| := by
    have hcontN : ContinuousAt N t := hN_deriv.continuousAt
    have hcontD : ContinuousAt (fun s ↦ |K₀ - N s|) t := hsub_deriv.continuousAt.abs
    filter_upwards [hcontN.eventually (Ioi_mem_nhds hN_pos),
      hcontD.eventually (Ioi_mem_nhds (abs_pos.mpr hdiff_ne))] with s hsN hsD
    exact Real.log_div hsN.ne' hsD.ne'
  refine ((hlogN.sub hlogAbs).congr_of_eventuallyEq hev_log).congr_deriv ?_
  rw [harvestedField_eq_bernoulliVerhulstField hr hK, ODE.bernoulliVerhulstField_apply,
    Real.rpow_one]
  have hK₀ : effectiveCapacity r K q E ≠ 0 := div_ne_zero (mul_ne_zero hr hK) hrq
  have hdiff_ne' : effectiveCapacity r K q E - N t ≠ 0 := hdiff_ne
  change r * N t * (1 - N t / effectiveCapacity r K q E) / N t -
    -(r * N t * (1 - N t / effectiveCapacity r K q E)) / (effectiveCapacity r K q E - N t) = r
  field_simp [hN_pos.ne', hdiff_ne', hK₀]
  ring

/-- Equivalence between the sub-capacity separation-of-variables branch `subCapacitySol` and the
canonical `ODE.bernoulliVerhulstSol` trajectory (`θ = 1`, `t₀ = 0`) for `0 < K₀` and `N₀ < K₀`. -/
theorem subCapacitySol_eq_bernoulliVerhulstSol {r K₀ N₀ : ℝ}
    (hK₀ : 0 < K₀) (hN₀ : 0 ≤ N₀) (hN₀_lt : N₀ < K₀) (t : ℝ) :
    subCapacitySol r K₀ N₀ t = ODE.bernoulliVerhulstSol r K₀ 1 0 N₀ t := by
  have hdiff_pos : 0 < K₀ - N₀ := sub_pos.mpr hN₀_lt
  have hB : paperB K₀ N₀ = N₀ / (K₀ - N₀) := by
    rw [paperB_apply, abs_of_pos hdiff_pos]
  have hexp_pos : 0 < Real.exp (r * t) := Real.exp_pos _
  have hden_pos : 0 < 1 + N₀ / (K₀ - N₀) * Real.exp (r * t) := by positivity
  have hdenBV_pos : 0 < ODE.bernoulliVerhulstDenom r K₀ 1 0 N₀ t := by
    rw [ODE.bernoulliVerhulstDenom_eq_sub_add_mul_exp]
    have : 0 ≤ 1 - (N₀ / K₀) ^ (1 : ℝ) := by
      rw [Real.rpow_one, sub_nonneg, div_le_one hK₀]
      exact hN₀_lt.le
    have : 0 ≤ (N₀ / K₀) ^ (1 : ℝ) * Real.exp (r * 1 * (t - 0)) := by
      rw [Real.rpow_one]
      exact mul_nonneg (div_nonneg hN₀ hK₀.le) (Real.exp_nonneg _)
    linarith [show 0 < 1 - (N₀ / K₀) ^ (1 : ℝ) from by
      rw [Real.rpow_one, sub_pos, div_lt_one hK₀]; exact hN₀_lt]
  rw [subCapacitySol_apply, hB, ODE.bernoulliVerhulstSol_theta_one, sub_zero]
  rw [ODE.bernoulliVerhulstDenom_apply, Real.rpow_one, mul_one, sub_zero] at hdenBV_pos
  rw [div_eq_div_iff hden_pos.ne' hdenBV_pos.ne']
  field_simp [hK₀.ne', hdiff_pos.ne']
  ring

/-- Equivalence between the super-capacity separation-of-variables branch `superCapacitySol` and
`ODE.bernoulliVerhulstSol` (`θ = 1`, `t₀ = 0`) whenever `0 < K₀ < N₀` and `1 - B * exp (r * t) ≠ 0`
(in particular for all `t ≥ 0` when `r ≥ 0`). -/
theorem superCapacitySol_eq_bernoulliVerhulstSol {r K₀ N₀ t : ℝ}
    (hK₀ : 0 < K₀) (hN₀_gt : K₀ < N₀)
    (hden : 1 - paperB K₀ N₀ * Real.exp (r * t) ≠ 0) :
    superCapacitySol r K₀ N₀ t = ODE.bernoulliVerhulstSol r K₀ 1 0 N₀ t := by
  have hdiff_pos : 0 < N₀ - K₀ := sub_pos.mpr hN₀_gt
  have hB : paperB K₀ N₀ = N₀ / (N₀ - K₀) := by
    rw [paperB_apply, abs_of_neg (sub_neg.mpr hN₀_gt), neg_sub]
  have hdenBV_ne : 1 + N₀ / K₀ * (Real.exp (r * t) - 1) ≠ 0 := by
    intro hzero
    apply hden
    rw [hB]
    have heq : Real.exp (r * t) = (N₀ - K₀) / N₀ := by
      have hN₀_ne : N₀ ≠ 0 := (hK₀.trans hN₀_gt).ne'
      field_simp [hK₀.ne'] at hzero
      field_simp [hN₀_ne]
      linarith
    rw [heq]
    field_simp [(hK₀.trans hN₀_gt).ne', hdiff_pos.ne']
    ring
  rw [superCapacitySol_apply, ODE.bernoulliVerhulstSol_theta_one, sub_zero,
    div_eq_div_iff hden hdenBV_ne, hB]
  field_simp [hK₀.ne', hdiff_pos.ne']
  ring

/-- Nonvanishing of `1 - B * exp (r * t)` for all `t ≥ 0` when `0 < K₀ < N₀` and `0 ≤ r`. -/
theorem one_sub_paperB_mul_exp_ne_zero {r K₀ N₀ t : ℝ}
    (hr : 0 ≤ r) (hK₀ : 0 < K₀) (hN₀_gt : K₀ < N₀) (ht : 0 ≤ t) :
    1 - paperB K₀ N₀ * Real.exp (r * t) ≠ 0 := by
  have hdiff_pos : 0 < N₀ - K₀ := sub_pos.mpr hN₀_gt
  have hB_gt : 1 < paperB K₀ N₀ := by
    rw [paperB_apply, abs_of_neg (sub_neg.mpr hN₀_gt), neg_sub, one_lt_div hdiff_pos]
    linarith
  have hexp_ge : 1 ≤ Real.exp (r * t) := Real.one_le_exp (mul_nonneg hr ht)
  have hprod_gt : 1 < paperB K₀ N₀ * Real.exp (r * t) := by nlinarith
  linarith

/-- Initial value `subCapacitySol r K₀ N₀ 0 = N₀` when `0 ≤ N₀ < K₀`. -/
theorem subCapacitySol_zero {r K₀ N₀ : ℝ} (hK₀ : 0 < K₀) (hN₀ : 0 ≤ N₀) (hN₀_lt : N₀ < K₀) :
    subCapacitySol r K₀ N₀ 0 = N₀ := by
  rw [subCapacitySol_eq_bernoulliVerhulstSol hK₀ hN₀ hN₀_lt 0, ODE.bernoulliVerhulstSol_self]

/-- Initial value `superCapacitySol r K₀ N₀ 0 = N₀` when `0 < K₀ < N₀`. -/
theorem superCapacitySol_zero {r K₀ N₀ : ℝ} (hK₀ : 0 < K₀) (hN₀_gt : K₀ < N₀) :
    superCapacitySol r K₀ N₀ 0 = N₀ := by
  have hden : 1 - paperB K₀ N₀ * Real.exp (r * 0) ≠ 0 := by
    simpa using one_sub_paperB_mul_exp_ne_zero (le_rfl : (0 : ℝ) ≤ 0) hK₀ hN₀_gt le_rfl
  rw [superCapacitySol_eq_bernoulliVerhulstSol hK₀ hN₀_gt hden, ODE.bernoulliVerhulstSol_self]

/-- The sub-capacity formula `subCapacitySol` solves the harvested logistic ODE globally on `ℝ`. -/
theorem hasDerivAt_subCapacitySol {r K q E N₀ : ℝ}
    (hr : 0 < r) (hK : 0 < K) (hq : 0 ≤ q) (hE : 0 ≤ E)
    (hN₀ : 0 < N₀) (hN₀_lt : N₀ < effectiveCapacity r K q E) (t : ℝ) :
    HasDerivAt (subCapacitySol r (effectiveCapacity r K q E) N₀)
      (harvestedField r K q E (subCapacitySol r (effectiveCapacity r K q E) N₀ t)) t := by
  set K₀ := effectiveCapacity r K q E
  have hK₀ : 0 < K₀ := effectiveCapacity_pos hr hK hq hE
  have hfun : subCapacitySol r K₀ N₀ = ODE.bernoulliVerhulstSol r K₀ 1 0 N₀ := by
    funext s
    exact subCapacitySol_eq_bernoulliVerhulstSol hK₀ hN₀.le hN₀_lt s
  rw [hfun, harvestedField_eq_bernoulliVerhulstField hr.ne' hK.ne']
  exact ODE.isBernoulliVerhulstSol_of_le_carryingCapacity zero_lt_one hN₀ hN₀_lt.le t

/-- The super-capacity formula `superCapacitySol` solves the harvested logistic ODE at every
`t ≥ 0` (and in fact for every `t > 0` or `t = 0` when `0 < r`). -/
theorem hasDerivAt_superCapacitySol {r K q E N₀ t : ℝ}
    (hr : 0 < r) (hK : 0 < K) (hq : 0 ≤ q) (hE : 0 ≤ E)
    (hN₀_gt : effectiveCapacity r K q E < N₀) (ht : 0 ≤ t) :
    HasDerivAt (superCapacitySol r (effectiveCapacity r K q E) N₀)
      (harvestedField r K q E (superCapacitySol r (effectiveCapacity r K q E) N₀ t)) t := by
  set K₀ := effectiveCapacity r K q E
  have hK₀ : 0 < K₀ := effectiveCapacity_pos hr hK hq hE
  have hN₀ : 0 < N₀ := hK₀.trans hN₀_gt
  have hev : superCapacitySol r K₀ N₀ =ᶠ[𝓝 t] ODE.bernoulliVerhulstSol r K₀ 1 0 N₀ := by
    have hcont : ContinuousAt (fun s ↦ 1 - paperB K₀ N₀ * Real.exp (r * s)) t := by fun_prop
    have ht_ne : 1 - paperB K₀ N₀ * Real.exp (r * t) ≠ 0 :=
      one_sub_paperB_mul_exp_ne_zero hr.le hK₀ hN₀_gt ht
    filter_upwards [hcont.eventually_ne ht_ne] with s hs
    exact superCapacitySol_eq_bernoulliVerhulstSol hK₀ hN₀_gt hs
  have hsol_bv : HasDerivAt (ODE.bernoulliVerhulstSol r K₀ 1 0 N₀)
      (ODE.bernoulliVerhulstField r K₀ 1 (ODE.bernoulliVerhulstSol r K₀ 1 0 N₀ t)) t :=
    ODE.hasDerivAt_bernoulliVerhulstSol hK₀ hN₀ one_ne_zero
      (ODE.bernoulliVerhulstDenom_pos_of_le hr hK₀ zero_lt_one hN₀ ht)
  rw [superCapacitySol_eq_bernoulliVerhulstSol hK₀ hN₀_gt
    (one_sub_paperB_mul_exp_ne_zero hr.le hK₀ hN₀_gt ht),
    harvestedField_eq_bernoulliVerhulstField hr.ne' hK.ne']
  exact hsol_bv.congr_of_eventuallyEq hev

/-- Uniqueness on `[0, T]` for any positive forward solution `N` of the harvested logistic ODE. -/
theorem eqOn_bernoulliVerhulstSol_of_harvestedSolOn {r K q E N₀ T : ℝ} {N : ℝ → ℝ}
    (hr : 0 < r) (hK : 0 < K) (hq : 0 ≤ q) (hE : 0 ≤ E) (hN₀ : 0 < N₀) (hT : 0 ≤ T)
    (hsol : ∀ t ∈ Icc 0 T, HasDerivWithinAt N (harvestedField r K q E (N t)) (Icc 0 T) t)
    (hinit : N 0 = N₀) :
    EqOn N (ODE.bernoulliVerhulstSol r (effectiveCapacity r K q E) 1 0 N₀) (Icc 0 T) := by
  set K₀ := effectiveCapacity r K q E
  have hK₀ : 0 < K₀ := effectiveCapacity_pos hr hK hq hE
  have hbv : ODE.IsBernoulliVerhulstSolOn r K₀ 1 N (Icc 0 T) := by
    intro t ht
    rw [← harvestedField_eq_bernoulliVerhulstField hr.ne' hK.ne']
    exact hsol t ht
  exact (ODE.isBernoulliVerhulstSolOn_Icc_iff_eqOn hr hK₀ zero_lt_one hN₀ hT).mp ⟨hbv, hinit⟩

/-- Asymptotic convergence `lim_{t → +∞} subCapacitySol r K₀ N₀ t = K₀` for `0 < N₀ < K₀`. -/
theorem tendsto_subCapacitySol_atTop {r K₀ N₀ : ℝ}
    (hr : 0 < r) (hN₀ : 0 < N₀) (hN₀_lt : N₀ < K₀) :
    Tendsto (subCapacitySol r K₀ N₀) atTop (𝓝 K₀) := by
  have hK₀ : 0 < K₀ := hN₀.trans hN₀_lt
  have hfun : subCapacitySol r K₀ N₀ = ODE.bernoulliVerhulstSol r K₀ 1 0 N₀ := by
    funext t
    exact subCapacitySol_eq_bernoulliVerhulstSol hK₀ hN₀.le hN₀_lt t
  rw [hfun]
  exact ODE.tendsto_bernoulliVerhulstSol_atTop hr hK₀ zero_lt_one hN₀

/-- Asymptotic convergence `lim_{t → +∞} superCapacitySol r K₀ N₀ t = K₀` for `0 < K₀ < N₀`. -/
theorem tendsto_superCapacitySol_atTop {r K₀ N₀ : ℝ}
    (hr : 0 < r) (hK₀ : 0 < K₀) (hN₀_gt : K₀ < N₀) :
    Tendsto (superCapacitySol r K₀ N₀) atTop (𝓝 K₀) := by
  have hev : superCapacitySol r K₀ N₀ =ᶠ[atTop] ODE.bernoulliVerhulstSol r K₀ 1 0 N₀ := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact superCapacitySol_eq_bernoulliVerhulstSol hK₀ hN₀_gt
      (one_sub_paperB_mul_exp_ne_zero hr.le hK₀ hN₀_gt ht)
  exact (ODE.tendsto_bernoulliVerhulstSol_atTop hr hK₀ zero_lt_one (hK₀.trans hN₀_gt)).congr'
    hev.symm

/-- Exact discrepancy formula `N(t) - K₀ = (N₀ - K₀) / bernoulliVerhulstDenom r K₀ 1 0 N₀ t`. -/
theorem bernoulliVerhulstSol_sub_eq {r K₀ N₀ t : ℝ}
    (hK₀ : 0 < K₀) (hden : ODE.bernoulliVerhulstDenom r K₀ 1 0 N₀ t ≠ 0) :
    ODE.bernoulliVerhulstSol r K₀ 1 0 N₀ t - K₀ =
      (N₀ - K₀) / ODE.bernoulliVerhulstDenom r K₀ 1 0 N₀ t := by
  rw [ODE.bernoulliVerhulstSol_theta_one, sub_zero]
  rw [ODE.bernoulliVerhulstDenom_apply, Real.rpow_one, mul_one, sub_zero] at hden ⊢
  have hden' : K₀ + N₀ * (Real.exp (r * t) - 1) ≠ 0 := by
    intro h0
    apply hden
    field_simp [hK₀.ne']
    linarith
  field_simp [hK₀.ne', hden, hden']
  ring

/-- Lyapunov stability of `K₀` on `[0, ∞)`: `|N(t) - K₀| ≤ |N₀ - K₀|` for all `t ≥ 0` whenever
`0 < N₀`, with strict contraction when `r > 0`, `t > 0`, and `N₀ ≠ K₀`. -/
theorem abs_bernoulliVerhulstSol_sub_effectiveCapacity_le {r K₀ N₀ t : ℝ}
    (hr : 0 < r) (hK₀ : 0 < K₀) (hN₀ : 0 < N₀) (ht : 0 ≤ t) :
    |ODE.bernoulliVerhulstSol r K₀ 1 0 N₀ t - K₀| ≤ |N₀ - K₀| := by
  have h1 : 1 ≤ ODE.bernoulliVerhulstDenom r K₀ 1 0 N₀ t :=
    ODE.one_le_bernoulliVerhulstDenom_of_le hr hK₀ zero_lt_one hN₀ ht
  have hpos : 0 < ODE.bernoulliVerhulstDenom r K₀ 1 0 N₀ t := lt_of_lt_of_le zero_lt_one h1
  rw [bernoulliVerhulstSol_sub_eq hK₀ hpos.ne', abs_div, abs_of_pos hpos]
  exact div_le_self (abs_nonneg _) h1

/-! ### 4. Equilibrium biomass and harvest curve (Equations (2.2)–(2.3)) -/

/-- For positive population biomass `N > 0`, equilibrium `H = W` holds if and only if
`N = K₀ = r * K / (r + q * E * K)` (Equation (2.2)). -/
theorem eqBiomass_iff_harvest_eq_netGrowth {r K q E N : ℝ}
    (hr : 0 < r) (hK : 0 < K) (hq : 0 ≤ q) (hE : 0 ≤ E) (hN : 0 < N) :
    nonlinearHarvest q E N = netGrowth r K N ↔ N = effectiveCapacity r K q E := by
  have hsub : nonlinearHarvest q E N = netGrowth r K N ↔ harvestedField r K q E N = 0 := by
    rw [← netGrowth_sub_nonlinearHarvest, sub_eq_zero, eq_comm]
  rw [hsub, harvestedField_eq_zero_iff hr hK hq hE]
  exact or_iff_right hN.ne'

/-- Substituting equilibrium biomass `N = K₀` into `H = q * E * N ^ 2` gives the equilibrium
harvest curve `eqHarvest r K q E` (Equation (2.3)). -/
theorem nonlinearHarvest_at_effectiveCapacity {r K q E : ℝ} :
    nonlinearHarvest q E (effectiveCapacity r K q E) = eqHarvest r K q E := rfl

end Papers.arxiv_1905_05823

end
