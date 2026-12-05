module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Rosario Maggistro and Marta Zoppello,
"Optimal motion of a scallop: some case studies", arXiv:1903.00557 (v1),
https://arxiv.org/abs/1903.00557. Original paper copyright (c) 2019 Rosario Maggistro and
Marta Zoppello, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_1903_00557.Model

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Multi-Switching Cost Functional and Monotonicity Analysis

Formalization of the penalized $n$-switching optimal control cost functional $J^n(u, t)$, its
specializations to minimum-time and minimum-energy running costs, the infimum upper bound comparing
arbitrary $n$-switching strategies against single-switching strategies, uniform-partition
multi-switching reachability, explicit hydrodynamic lower bounds on total switching time, linear
divergence of the penalized cost as $n \to \infty$, strict monotonicity criteria for the
unpenalized and penalized uniform-partition costs under monotonicity of $V_1 - V_2$, and the
benchmark swimmer parameter analysis.

## Main declarations

* `Papers.«arxiv-1903.00557».singleSwitchCost`, `Papers.«arxiv-1903.00557».multiSwitchCost`:
  unpenalized single-switching integral
  cost $\int_0^T \ell_0(\theta(s), u(s), s)\,ds$ and penalized $n$-switching cost
  $J^n(u, t) = \sum_{i=1}^n \int_0^{t_i} \ell_0(\theta_i(s), u_i(s), s)\,ds + n$, with
  $n = 1$ reduction (`Papers.«arxiv-1903.00557».multiSwitchCost_one`,
  `Papers.«arxiv-1903.00557».multiSwitchCost_one_const`) and
  nonnegativity bounds (`Papers.«arxiv-1903.00557».natCast_le_multiSwitchCost`,
  `Papers.«arxiv-1903.00557».multiSwitchCost_nonneg`).
* `Papers.«arxiv-1903.00557».minTimeRunningCost`, `Papers.«arxiv-1903.00557».minEnergyRunningCost`:
  running costs $\ell_0 = 1$ and
  $\ell_0(\theta, u, s) = u^2$ and their closed-form evaluations under
  `Papers.«arxiv-1903.00557».multiSwitchCost`.
* `Papers.«arxiv-1903.00557».bddBelow_multiSwitchCost_set_of_nonneg`,
  `Papers.«arxiv-1903.00557».sInf_multiSwitchCost_le_sInf_singleSwitchCost_add_one`,
  `Papers.«arxiv-1903.00557».sInf_multiSwitchCost_le_sInf_one`,
  `Papers.«arxiv-1903.00557».sInf_multiSwitchCost_le_sInf_one_add_one`: unconditional
  lower-boundedness for
  nonnegative running costs and infimum upper bounds over $(n, u)$ under both the unpenalized and
  penalized readings of $J^1$, together with an explicit hydrodynamic trajectory witness
  (`Papers.«arxiv-1903.00557».isScallopMultiSwitchAdm`,
  `Papers.«arxiv-1903.00557».exists_isScallopMultiSwitchAdm_benchmark_one`).
* `Papers.«arxiv-1903.00557».existsUnique_uniformPartition_switchAngle`,
  `Papers.«arxiv-1903.00557».uniformPartitionMinTime`,
  `Papers.«arxiv-1903.00557».uniformPartitionPenalizedCost`: unique switching-angle solvability for
  $n$ uniform
  strokes realizing $\Delta x / n$ each, total bang-bang minimum time $n \cdot (2 |\theta_0 -
  \theta_1| / \varepsilon)$, and penalized cost $T(n) + n$.
* `Papers.«arxiv-1903.00557».uniformPartitionMinTime_ge_scallop`,
  `Papers.«arxiv-1903.00557».tendsto_uniformPartitionPenalizedCost_atTop`,
  `Papers.«arxiv-1903.00557».uniformPartitionPenalizedCost_one_lt_of_lt_natCast`: explicit
  hydrodynamic lower bound
  on uniform-partition minimum time independent of $n$, linear divergence $J^n \to +\infty$, and
  strict optimality $J^1 < J^n$ once $n > 1 + T_1$.
* `Papers.«arxiv-1903.00557».uniformPartitionMinTime_lt_of_strictAntiOn`,
  `Papers.«arxiv-1903.00557».uniformPartitionPenalizedCost_lt_of_strictAntiOn`,
  `Papers.«arxiv-1903.00557».uniformPartitionMinTime_gt_of_strictMonoOn`,
  `Papers.«arxiv-1903.00557».uniformPartitionMinTime_lt_of_neg_of_strictMonoOn`,
  `Papers.«arxiv-1903.00557».uniformPartitionMinTime_gt_of_neg_of_strictAntiOn`: exact strict
  monotonicity criteria
  for uniform-partition minimum time governed by monotonicity of $V_1 - V_2$.
* `Papers.«arxiv-1903.00557».scallopOneSwitchDisp_benchmark_lt_ten`,
  `Papers.«arxiv-1903.00557».two_lt_scallopOneSwitchDisp_benchmark_zero`,
  `Papers.«arxiv-1903.00557».existsUnique_uniformPartition_benchmark_ten`,
  `Papers.«arxiv-1903.00557».existsUnique_uniformPartition_benchmark_thirty`: rigorous bounds
  $2 < F_2(0) - F_1(0) < 10$ on the benchmark swimmer ($a = 10$, $\xi = 1$, $\eta = 2$, $m = 1$,
  $m_{11} = 10\pi$, $m_{22} = \pi / 10$, $\theta_0 = \pi / 6$), proving that $\Delta x = 10$ cannot
  be reached in a single stroke within $[0, \pi / 2]$ and is uniquely achieved by $n$ uniform
  strokes in $(0, \pi / 2)$ for every $n \ge 5$ (in particular $n = 30$).

## Source correspondence

* `IEEEletters2.tex` (`arXiv:1903.00557v1`):
  - Section IV.B, line 786 (multi-switching cost $J^n(u, t)$ and running costs $\ell_0 = 1$,
    $\ell_0 = u^2$): `Papers.«arxiv-1903.00557».multiSwitchCost`,
    `Papers.«arxiv-1903.00557».singleSwitchCost`,
    `Papers.«arxiv-1903.00557».minTimeRunningCost`,
    `Papers.«arxiv-1903.00557».minEnergyRunningCost`.
  - Section IV.B, Proposition 4 (`\label{n_min_time}`, lines 787–796):
    `Papers.«arxiv-1903.00557».sInf_multiSwitchCost_le_sInf_singleSwitchCost_add_one`,
    `Papers.«arxiv-1903.00557».sInf_multiSwitchCost_le_sInf_one`,
    `Papers.«arxiv-1903.00557».sInf_multiSwitchCost_le_sInf_one_add_one`.
  - Section IV.B, lines 797–805 (uniform $n$-subinterval partition, minimum time and quadratic
    energy costs, growth in $n$, and benchmark parameters with $\Delta x = 10$, $n = 30$):
    `Papers.«arxiv-1903.00557».existsUnique_uniformPartition_switchAngle`,
    `Papers.«arxiv-1903.00557».uniformPartitionMinTime`,
    `Papers.«arxiv-1903.00557».uniformPartitionPenalizedCost`,
    `Papers.«arxiv-1903.00557».uniformPartitionMinTime_ge_scallop`,
    `Papers.«arxiv-1903.00557».tendsto_uniformPartitionPenalizedCost_atTop`,
    `Papers.«arxiv-1903.00557».uniformPartitionMinTime_lt_of_strictAntiOn`,
    `Papers.«arxiv-1903.00557».uniformPartitionMinTime_gt_of_strictMonoOn`,
    `Papers.«arxiv-1903.00557».scallopOneSwitchDisp_benchmark_lt_ten`,
    `Papers.«arxiv-1903.00557».two_lt_scallopOneSwitchDisp_benchmark_zero`,
    `Papers.«arxiv-1903.00557».existsUnique_uniformPartition_benchmark_ten`.
  - See `README.md` (`## Formalization Notes`) for details on the two readings of $J^1$ in
    Proposition 4 and the benchmark single-stroke displacement bounds.
-/

@[expose] public section

open Filter MeasureTheory Set

namespace Papers.arxiv_1903_00557

/-! ### Multi-switching cost functional and running-cost specializations -/

/-- Unpenalized single-switching integral cost $\int_0^T \ell_0(\theta(s), u(s), s)\,ds$ along an
angle trajectory `θ` and control `u` on `[0, T]` with running cost `ℓ₀`. -/
noncomputable def singleSwitchCost (ℓ₀ : ℝ → ℝ → ℝ → ℝ) (θ u : ℝ → ℝ) (T : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..T, ℓ₀ (θ s) (u s) s

/-- Definitional expansion of `Papers.«arxiv-1903.00557».singleSwitchCost` as a function of the
horizon `T`. -/
theorem singleSwitchCost_def (ℓ₀ : ℝ → ℝ → ℝ → ℝ) (θ u : ℝ → ℝ) :
    singleSwitchCost ℓ₀ θ u = fun T ↦ ∫ s in (0 : ℝ)..T, ℓ₀ (θ s) (u s) s := rfl

@[simp, grind =]
theorem singleSwitchCost_apply (ℓ₀ : ℝ → ℝ → ℝ → ℝ) (θ u : ℝ → ℝ) (T : ℝ) :
    singleSwitchCost ℓ₀ θ u T = ∫ s in (0 : ℝ)..T, ℓ₀ (θ s) (u s) s := rfl

/-- At zero horizon `T = 0`, `Papers.«arxiv-1903.00557».singleSwitchCost` vanishes. -/
theorem singleSwitchCost_zero (ℓ₀ : ℝ → ℝ → ℝ → ℝ) (θ u : ℝ → ℝ) :
    singleSwitchCost ℓ₀ θ u 0 = 0 :=
  intervalIntegral.integral_same

/-- Nonnegativity of `Papers.«arxiv-1903.00557».singleSwitchCost` for nonnegative running costs on
`[0, T]` with
`0 ≤ T`. -/
theorem singleSwitchCost_nonneg {ℓ₀ : ℝ → ℝ → ℝ → ℝ} (hℓ : ∀ a b c, 0 ≤ ℓ₀ a b c)
    (θ u : ℝ → ℝ) {T : ℝ} (hT : 0 ≤ T) :
    0 ≤ singleSwitchCost ℓ₀ θ u T :=
  intervalIntegral.integral_nonneg hT fun s _ ↦ hℓ (θ s) (u s) s

/-- Penalized `n`-switching cost
$J^n(u, t) = \sum_{i=1}^n \int_0^{t_i} \ell_0(\theta_i(s), u_i(s), s)\,ds + n$
for a family of `n` single-switching subinterval trajectories with durations `t : Fin n → ℝ`,
angles `θ : Fin n → ℝ → ℝ`, controls `u : Fin n → ℝ → ℝ`, and running cost `ℓ₀`. -/
noncomputable def multiSwitchCost (ℓ₀ : ℝ → ℝ → ℝ → ℝ) (n : ℕ)
    (θ u : Fin n → ℝ → ℝ) (t : Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, ∫ s in (0 : ℝ)..(t i), ℓ₀ (θ i s) (u i s) s) + (n : ℝ)

/-- Definitional expansion of `Papers.«arxiv-1903.00557».multiSwitchCost`. -/
theorem multiSwitchCost_def (ℓ₀ : ℝ → ℝ → ℝ → ℝ) (n : ℕ) :
    multiSwitchCost ℓ₀ n = fun θ u t ↦
      (∑ i : Fin n, ∫ s in (0 : ℝ)..(t i), ℓ₀ (θ i s) (u i s) s) + (n : ℝ) := rfl

@[simp, grind =]
theorem multiSwitchCost_apply (ℓ₀ : ℝ → ℝ → ℝ → ℝ) (n : ℕ)
    (θ u : Fin n → ℝ → ℝ) (t : Fin n → ℝ) :
    multiSwitchCost ℓ₀ n θ u t =
      (∑ i : Fin n, ∫ s in (0 : ℝ)..(t i), ℓ₀ (θ i s) (u i s) s) + (n : ℝ) := rfl

/-- Decomposition of `Papers.«arxiv-1903.00557».multiSwitchCost` as the sum of subinterval
`Papers.«arxiv-1903.00557».singleSwitchCost` terms plus the switching-count penalty `n`. -/
theorem multiSwitchCost_eq_sum_singleSwitchCost (ℓ₀ : ℝ → ℝ → ℝ → ℝ) (n : ℕ)
    (θ u : Fin n → ℝ → ℝ) (t : Fin n → ℝ) :
    multiSwitchCost ℓ₀ n θ u t =
      (∑ i : Fin n, singleSwitchCost ℓ₀ (θ i) (u i) (t i)) + (n : ℝ) := rfl

/-- For `n = 0` switchings, `Papers.«arxiv-1903.00557».multiSwitchCost` vanishes. -/
theorem multiSwitchCost_zero (ℓ₀ : ℝ → ℝ → ℝ → ℝ)
    (θ u : Fin 0 → ℝ → ℝ) (t : Fin 0 → ℝ) :
    multiSwitchCost ℓ₀ 0 θ u t = 0 := by simp [multiSwitchCost_apply]

/-- For `n = 1` switching, `Papers.«arxiv-1903.00557».multiSwitchCost` equals the single-switching
integral cost on
subinterval `0` plus `1`. -/
theorem multiSwitchCost_one (ℓ₀ : ℝ → ℝ → ℝ → ℝ)
    (θ u : Fin 1 → ℝ → ℝ) (t : Fin 1 → ℝ) :
    multiSwitchCost ℓ₀ 1 θ u t = singleSwitchCost ℓ₀ (θ 0) (u 0) (t 0) + 1 := by
  simp [multiSwitchCost_apply, singleSwitchCost_apply]

/-- Evaluating `Papers.«arxiv-1903.00557».multiSwitchCost` at `n = 1` on constant singleton families
recovers
`Papers.«arxiv-1903.00557».singleSwitchCost ℓ₀ θ u T + 1`. -/
theorem multiSwitchCost_one_const (ℓ₀ : ℝ → ℝ → ℝ → ℝ) (θ u : ℝ → ℝ) (T : ℝ) :
    multiSwitchCost ℓ₀ 1 (fun _ ↦ θ) (fun _ ↦ u) (fun _ ↦ T) =
      singleSwitchCost ℓ₀ θ u T + 1 :=
  multiSwitchCost_one ℓ₀ (fun _ ↦ θ) (fun _ ↦ u) (fun _ ↦ T)

/-- When the running cost `ℓ₀` and all subinterval durations `t i` are nonnegative,
`Papers.«arxiv-1903.00557».multiSwitchCost` is bounded below by the switching count `(n : ℝ)`. -/
theorem natCast_le_multiSwitchCost {ℓ₀ : ℝ → ℝ → ℝ → ℝ} (hℓ : ∀ a b c, 0 ≤ ℓ₀ a b c)
    {n : ℕ} (θ u : Fin n → ℝ → ℝ) {t : Fin n → ℝ} (ht : ∀ i, 0 ≤ t i) :
    (n : ℝ) ≤ multiSwitchCost ℓ₀ n θ u t := by
  rw [multiSwitchCost_eq_sum_singleSwitchCost]
  have hsum : 0 ≤ ∑ i : Fin n, singleSwitchCost ℓ₀ (θ i) (u i) (t i) :=
    Finset.sum_nonneg fun i _ ↦ singleSwitchCost_nonneg hℓ (θ i) (u i) (ht i)
  linarith

/-- Nonnegativity of `Papers.«arxiv-1903.00557».multiSwitchCost` when `ℓ₀` and all subinterval
durations `t i` are
nonnegative. -/
theorem multiSwitchCost_nonneg {ℓ₀ : ℝ → ℝ → ℝ → ℝ} (hℓ : ∀ a b c, 0 ≤ ℓ₀ a b c)
    {n : ℕ} (θ u : Fin n → ℝ → ℝ) {t : Fin n → ℝ} (ht : ∀ i, 0 ≤ t i) :
    0 ≤ multiSwitchCost ℓ₀ n θ u t :=
  (Nat.cast_nonneg n).trans (natCast_le_multiSwitchCost hℓ θ u ht)

/-- Constant running cost $\ell_0(\theta, u, s) = 1$ for the minimum-time problem. -/
def minTimeRunningCost (_ _ _ : ℝ) : ℝ := 1

/-- Definitional expansion of `Papers.«arxiv-1903.00557».minTimeRunningCost`. -/
theorem minTimeRunningCost_def : minTimeRunningCost = fun _ _ _ ↦ (1 : ℝ) := rfl

@[simp, grind =]
theorem minTimeRunningCost_apply (θ u s : ℝ) : minTimeRunningCost θ u s = 1 := rfl

/-- `Papers.«arxiv-1903.00557».minTimeRunningCost` is everywhere nonnegative. -/
theorem minTimeRunningCost_nonneg (θ u s : ℝ) : 0 ≤ minTimeRunningCost θ u s := by simp

/-- Under `Papers.«arxiv-1903.00557».minTimeRunningCost`,
`Papers.«arxiv-1903.00557».singleSwitchCost` equals the duration `T`. -/
theorem singleSwitchCost_minTimeRunningCost (θ u : ℝ → ℝ) (T : ℝ) :
    singleSwitchCost minTimeRunningCost θ u T = T := by simp

/-- Under `Papers.«arxiv-1903.00557».minTimeRunningCost`,
`Papers.«arxiv-1903.00557».multiSwitchCost` equals total subinterval time
`∑ i, t i` plus `n`. -/
theorem multiSwitchCost_minTimeRunningCost (n : ℕ) (θ u : Fin n → ℝ → ℝ) (t : Fin n → ℝ) :
    multiSwitchCost minTimeRunningCost n θ u t = (∑ i : Fin n, t i) + (n : ℝ) := by simp

/-- Quadratic control running cost $\ell_0(\theta, u, s) = u^2$ for the minimum-energy problem. -/
def minEnergyRunningCost (_ u _ : ℝ) : ℝ := u ^ 2

/-- Definitional expansion of `Papers.«arxiv-1903.00557».minEnergyRunningCost`. -/
theorem minEnergyRunningCost_def : minEnergyRunningCost = fun _ u _ ↦ u ^ 2 := rfl

@[simp, grind =]
theorem minEnergyRunningCost_apply (θ u s : ℝ) : minEnergyRunningCost θ u s = u ^ 2 := rfl

/-- `Papers.«arxiv-1903.00557».minEnergyRunningCost` is everywhere nonnegative. -/
theorem minEnergyRunningCost_nonneg (θ u s : ℝ) : 0 ≤ minEnergyRunningCost θ u s := sq_nonneg u

/-- Under `Papers.«arxiv-1903.00557».minEnergyRunningCost`,
`Papers.«arxiv-1903.00557».singleSwitchCost` equals the $L^2$ control
energy $\int_0^T u(s)^2\,ds$. -/
theorem singleSwitchCost_minEnergyRunningCost (θ u : ℝ → ℝ) (T : ℝ) :
    singleSwitchCost minEnergyRunningCost θ u T = ∫ s in (0 : ℝ)..T, u s ^ 2 := by simp

/-- Under `Papers.«arxiv-1903.00557».minEnergyRunningCost`,
`Papers.«arxiv-1903.00557».multiSwitchCost` equals the sum of subinterval
$L^2$ control energies plus `n`. -/
theorem multiSwitchCost_minEnergyRunningCost (n : ℕ) (θ u : Fin n → ℝ → ℝ) (t : Fin n → ℝ) :
    multiSwitchCost minEnergyRunningCost n θ u t =
      (∑ i : Fin n, ∫ s in (0 : ℝ)..(t i), u i s ^ 2) + (n : ℝ) := by simp

/-! ### Infimum upper bounds over `(n, u)` and hydrodynamic admissibility -/

/-- Whenever the running cost `ℓ₀` is nonnegative and every admissible tuple has nonnegative
subinterval durations, the set of realized `Papers.«arxiv-1903.00557».multiSwitchCost` values over
`n : ℕ+` is
bounded below by `0`. -/
theorem bddBelow_multiSwitchCost_set_of_nonneg {ℓ₀ : ℝ → ℝ → ℝ → ℝ}
    (hℓ : ∀ a b c, 0 ≤ ℓ₀ a b c)
    {Adm : (n : ℕ+) → (Fin n → ℝ → ℝ) → (Fin n → ℝ → ℝ) → (Fin n → ℝ) → Prop}
    (ht : ∀ (n : ℕ+) (θ u : Fin n → ℝ → ℝ) (t : Fin n → ℝ), Adm n θ u t → ∀ i, 0 ≤ t i) :
    BddBelow {c | ∃ (n : ℕ+) (θ u : Fin n → ℝ → ℝ) (t : Fin n → ℝ),
      Adm n θ u t ∧ c = multiSwitchCost ℓ₀ n θ u t} := by
  refine ⟨0, ?_⟩
  rintro c ⟨n, θ, u, t, hadm, rfl⟩
  exact multiSwitchCost_nonneg hℓ θ u (ht n θ u t hadm)

/-- Lower-boundedness of the admissible `Papers.«arxiv-1903.00557».multiSwitchCost` set for
`Papers.«arxiv-1903.00557».minTimeRunningCost` whenever admissible durations are nonnegative. -/
theorem bddBelow_multiSwitchCost_minTimeRunningCost
    {Adm : (n : ℕ+) → (Fin n → ℝ → ℝ) → (Fin n → ℝ → ℝ) → (Fin n → ℝ) → Prop}
    (ht : ∀ (n : ℕ+) (θ u : Fin n → ℝ → ℝ) (t : Fin n → ℝ), Adm n θ u t → ∀ i, 0 ≤ t i) :
    BddBelow {c | ∃ (n : ℕ+) (θ u : Fin n → ℝ → ℝ) (t : Fin n → ℝ),
      Adm n θ u t ∧ c = multiSwitchCost minTimeRunningCost n θ u t} :=
  bddBelow_multiSwitchCost_set_of_nonneg minTimeRunningCost_nonneg ht

/-- Lower-boundedness of the admissible `Papers.«arxiv-1903.00557».multiSwitchCost` set for
`Papers.«arxiv-1903.00557».minEnergyRunningCost` whenever admissible durations are nonnegative. -/
theorem bddBelow_multiSwitchCost_minEnergyRunningCost
    {Adm : (n : ℕ+) → (Fin n → ℝ → ℝ) → (Fin n → ℝ → ℝ) → (Fin n → ℝ) → Prop}
    (ht : ∀ (n : ℕ+) (θ u : Fin n → ℝ → ℝ) (t : Fin n → ℝ), Adm n θ u t → ∀ i, 0 ≤ t i) :
    BddBelow {c | ∃ (n : ℕ+) (θ u : Fin n → ℝ → ℝ) (t : Fin n → ℝ),
      Adm n θ u t ∧ c = multiSwitchCost minEnergyRunningCost n θ u t} :=
  bddBelow_multiSwitchCost_set_of_nonneg minEnergyRunningCost_nonneg ht

/-- **Multi-switching infimum upper bound (unpenalized single-switching `J^1`).** For any family of
admissible multi-switching trajectories `Adm`, the infimum of
`Papers.«arxiv-1903.00557».multiSwitchCost` over all
switching counts `n : ℕ+` and admissible trajectories is at most the infimum of
`Papers.«arxiv-1903.00557».singleSwitchCost ℓ₀ θ u T + 1` over `1`-switching admissible
trajectories. -/
theorem sInf_multiSwitchCost_le_sInf_singleSwitchCost_add_one
    (ℓ₀ : ℝ → ℝ → ℝ → ℝ)
    (Adm : (n : ℕ+) → (Fin n → ℝ → ℝ) → (Fin n → ℝ → ℝ) → (Fin n → ℝ) → Prop)
    (hbdd : BddBelow {c | ∃ (n : ℕ+) (θ u : Fin n → ℝ → ℝ) (t : Fin n → ℝ),
      Adm n θ u t ∧ c = multiSwitchCost ℓ₀ n θ u t})
    (hne : ∃ (θ u : ℝ → ℝ) (T : ℝ), Adm 1 (fun _ ↦ θ) (fun _ ↦ u) (fun _ ↦ T)) :
    sInf {c | ∃ (n : ℕ+) (θ u : Fin n → ℝ → ℝ) (t : Fin n → ℝ),
      Adm n θ u t ∧ c = multiSwitchCost ℓ₀ n θ u t} ≤
      sInf {c | ∃ (θ u : ℝ → ℝ) (T : ℝ),
        Adm 1 (fun _ ↦ θ) (fun _ ↦ u) (fun _ ↦ T) ∧ c = singleSwitchCost ℓ₀ θ u T + 1} := by
  rcases hne with ⟨θ₀, u₀, T₀, hadm₀⟩
  refine csInf_le_csInf hbdd ⟨singleSwitchCost ℓ₀ θ₀ u₀ T₀ + 1, θ₀, u₀, T₀, hadm₀, rfl⟩ ?_
  rintro c ⟨θ, u, T, hadm, rfl⟩
  exact ⟨1, fun _ ↦ θ, fun _ ↦ u, fun _ ↦ T, hadm, (multiSwitchCost_one_const ℓ₀ θ u T).symm⟩

/-- Specialization of
`Papers.«arxiv-1903.00557».sInf_multiSwitchCost_le_sInf_singleSwitchCost_add_one` to
nonnegative running costs and nonnegative subinterval durations, discharging `BddBelow`
automatically. -/
theorem sInf_multiSwitchCost_le_sInf_singleSwitchCost_add_one_of_nonneg
    {ℓ₀ : ℝ → ℝ → ℝ → ℝ} (hℓ : ∀ a b c, 0 ≤ ℓ₀ a b c)
    {Adm : (n : ℕ+) → (Fin n → ℝ → ℝ) → (Fin n → ℝ → ℝ) → (Fin n → ℝ) → Prop}
    (ht : ∀ (n : ℕ+) (θ u : Fin n → ℝ → ℝ) (t : Fin n → ℝ), Adm n θ u t → ∀ i, 0 ≤ t i)
    (hne : ∃ (θ u : ℝ → ℝ) (T : ℝ), Adm 1 (fun _ ↦ θ) (fun _ ↦ u) (fun _ ↦ T)) :
    sInf {c | ∃ (n : ℕ+) (θ u : Fin n → ℝ → ℝ) (t : Fin n → ℝ),
      Adm n θ u t ∧ c = multiSwitchCost ℓ₀ n θ u t} ≤
      sInf {c | ∃ (θ u : ℝ → ℝ) (T : ℝ),
        Adm 1 (fun _ ↦ θ) (fun _ ↦ u) (fun _ ↦ T) ∧ c = singleSwitchCost ℓ₀ θ u T + 1} :=
  sInf_multiSwitchCost_le_sInf_singleSwitchCost_add_one ℓ₀ Adm
    (bddBelow_multiSwitchCost_set_of_nonneg hℓ ht) hne

/-- **Multi-switching infimum upper bound (`J^1` as `multiSwitchCost ℓ₀ 1`).** Restricting `n : ℕ+`
to `n = 1` shows that the infimum of `Papers.«arxiv-1903.00557».multiSwitchCost` over all `(n, θ, u,
t)` is at most
the infimum of `Papers.«arxiv-1903.00557».multiSwitchCost ℓ₀ 1` over `1`-switching admissible
trajectories. -/
theorem sInf_multiSwitchCost_le_sInf_one
    (ℓ₀ : ℝ → ℝ → ℝ → ℝ)
    (Adm : (n : ℕ+) → (Fin n → ℝ → ℝ) → (Fin n → ℝ → ℝ) → (Fin n → ℝ) → Prop)
    (hbdd : BddBelow {c | ∃ (n : ℕ+) (θ u : Fin n → ℝ → ℝ) (t : Fin n → ℝ),
      Adm n θ u t ∧ c = multiSwitchCost ℓ₀ n θ u t})
    (hne : ∃ (θ u : Fin 1 → ℝ → ℝ) (t : Fin 1 → ℝ), Adm 1 θ u t) :
    sInf {c | ∃ (n : ℕ+) (θ u : Fin n → ℝ → ℝ) (t : Fin n → ℝ),
      Adm n θ u t ∧ c = multiSwitchCost ℓ₀ n θ u t} ≤
      sInf {c | ∃ (θ u : Fin 1 → ℝ → ℝ) (t : Fin 1 → ℝ),
        Adm 1 θ u t ∧ c = multiSwitchCost ℓ₀ 1 θ u t} := by
  rcases hne with ⟨θ₀, u₀, t₀, hadm₀⟩
  refine csInf_le_csInf hbdd ⟨multiSwitchCost ℓ₀ 1 θ₀ u₀ t₀, θ₀, u₀, t₀, hadm₀, rfl⟩ ?_
  rintro c ⟨θ, u, t, hadm, rfl⟩
  exact ⟨1, θ, u, t, hadm, rfl⟩

/-- **Multi-switching infimum upper bound (`J^1 + 1` with `J^1 = multiSwitchCost ℓ₀ 1`).** Even if
`J^1` already includes the unit switching penalty, the infimum of
`Papers.«arxiv-1903.00557».multiSwitchCost` over
all `n : ℕ+` is bounded above by the infimum of `Papers.«arxiv-1903.00557».multiSwitchCost ℓ₀ 1 θ u
t + 1`. -/
theorem sInf_multiSwitchCost_le_sInf_one_add_one
    (ℓ₀ : ℝ → ℝ → ℝ → ℝ)
    (Adm : (n : ℕ+) → (Fin n → ℝ → ℝ) → (Fin n → ℝ → ℝ) → (Fin n → ℝ) → Prop)
    (hbdd : BddBelow {c | ∃ (n : ℕ+) (θ u : Fin n → ℝ → ℝ) (t : Fin n → ℝ),
      Adm n θ u t ∧ c = multiSwitchCost ℓ₀ n θ u t})
    (hne : ∃ (θ u : Fin 1 → ℝ → ℝ) (t : Fin 1 → ℝ), Adm 1 θ u t) :
    sInf {c | ∃ (n : ℕ+) (θ u : Fin n → ℝ → ℝ) (t : Fin n → ℝ),
      Adm n θ u t ∧ c = multiSwitchCost ℓ₀ n θ u t} ≤
      sInf {c | ∃ (θ u : Fin 1 → ℝ → ℝ) (t : Fin 1 → ℝ),
        Adm 1 θ u t ∧ c = multiSwitchCost ℓ₀ 1 θ u t + 1} := by
  have hle := sInf_multiSwitchCost_le_sInf_one ℓ₀ Adm hbdd hne
  have hbdd₁ : BddBelow {c | ∃ (θ u : Fin 1 → ℝ → ℝ) (t : Fin 1 → ℝ),
      Adm 1 θ u t ∧ c = multiSwitchCost ℓ₀ 1 θ u t} := by
    refine hbdd.mono ?_
    rintro c ⟨θ, u, t, hadm, hc⟩
    exact ⟨1, θ, u, t, hadm, hc⟩
  rcases hne with ⟨θ₀, u₀, t₀, hadm₀⟩
  refine hle.trans (le_csInf ⟨multiSwitchCost ℓ₀ 1 θ₀ u₀ t₀ + 1, θ₀, u₀, t₀, hadm₀, rfl⟩ ?_)
  rintro c ⟨θ, u, t, hadm, rfl⟩
  have hmem : multiSwitchCost ℓ₀ 1 θ u t ∈
      {c | ∃ (θ u : Fin 1 → ℝ → ℝ) (t : Fin 1 → ℝ),
        Adm 1 θ u t ∧ c = multiSwitchCost ℓ₀ 1 θ u t} := ⟨θ, u, t, hadm, rfl⟩
  linarith [csInf_le hbdd₁ hmem]

/-- Admissibility predicate for an `n`-switching scallop control tuple `(θ, u, t)` with control
bound `ε`, initial/final angle `θ₀`, and prescribed net horizontal displacement `Δx`: each stroke
`i : Fin n` is driven by an $L^1$ control bounded by `ε` on `[0, t i]`, switches once at some
instant `t₁ i ∈ [0, t i]` from ideal to viscous fluid dynamics at an angle in `(0, π / 2)`, returns
to `θ₀`, and the `n` subinterval displacements sum to `Δx`. -/
def isScallopMultiSwitchAdm (a ξ η m m₁₁ m₂₂ ε θ₀ Δx : ℝ) (n : ℕ+)
    (θ u : Fin n → ℝ → ℝ) (t : Fin n → ℝ) : Prop :=
  ∃ t₁ : Fin n → ℝ,
    (∀ i, 0 ≤ t₁ i ∧ t₁ i ≤ t i ∧
      IntervalIntegrable (u i) volume 0 (t i) ∧
      (∀ s ∈ Icc 0 (t i), |u i s| ≤ ε) ∧
      (∀ s ∈ Icc 0 (t i), θ i s = θ₀ + ∫ r in (0 : ℝ)..s, u i r) ∧
      θ i (t₁ i) ∈ Ioo 0 (Real.pi / 2) ∧
      θ i (t i) = θ₀) ∧
    (∑ i : Fin n,
      ((∫ s in (0 : ℝ)..(t₁ i), scallopIdealVel a m m₁₁ m₂₂ (θ i s) * u i s) +
        (∫ s in (t₁ i)..(t i), scallopViscousVel a ξ η (θ i s) * u i s))) = Δx

/-- Definitional equation for `Papers.«arxiv-1903.00557».isScallopMultiSwitchAdm`. -/
theorem isScallopMultiSwitchAdm_def (a ξ η m m₁₁ m₂₂ ε θ₀ Δx : ℝ) (n : ℕ+)
    (θ u : Fin n → ℝ → ℝ) (t : Fin n → ℝ) :
    isScallopMultiSwitchAdm a ξ η m m₁₁ m₂₂ ε θ₀ Δx n θ u t =
      ∃ t₁ : Fin n → ℝ,
        (∀ i, 0 ≤ t₁ i ∧ t₁ i ≤ t i ∧ IntervalIntegrable (u i) volume 0 (t i) ∧
          (∀ s ∈ Icc 0 (t i), |u i s| ≤ ε) ∧
          (∀ s ∈ Icc 0 (t i), θ i s = θ₀ + ∫ r in (0 : ℝ)..s, u i r) ∧
          θ i (t₁ i) ∈ Ioo 0 (Real.pi / 2) ∧ θ i (t i) = θ₀) ∧
        (∑ i : Fin n,
          ((∫ s in (0 : ℝ)..(t₁ i), scallopIdealVel a m m₁₁ m₂₂ (θ i s) * u i s) +
            (∫ s in (t₁ i)..(t i), scallopViscousVel a ξ η (θ i s) * u i s))) = Δx := rfl

@[simp, grind =]
theorem isScallopMultiSwitchAdm_iff (a ξ η m m₁₁ m₂₂ ε θ₀ Δx : ℝ) (n : ℕ+)
    (θ u : Fin n → ℝ → ℝ) (t : Fin n → ℝ) :
    isScallopMultiSwitchAdm a ξ η m m₁₁ m₂₂ ε θ₀ Δx n θ u t ↔
      ∃ t₁ : Fin n → ℝ,
        (∀ i, 0 ≤ t₁ i ∧ t₁ i ≤ t i ∧ IntervalIntegrable (u i) volume 0 (t i) ∧
          (∀ s ∈ Icc 0 (t i), |u i s| ≤ ε) ∧
          (∀ s ∈ Icc 0 (t i), θ i s = θ₀ + ∫ r in (0 : ℝ)..s, u i r) ∧
          θ i (t₁ i) ∈ Ioo 0 (Real.pi / 2) ∧ θ i (t i) = θ₀) ∧
        (∑ i : Fin n,
          ((∫ s in (0 : ℝ)..(t₁ i), scallopIdealVel a m m₁₁ m₂₂ (θ i s) * u i s) +
            (∫ s in (t₁ i)..(t i), scallopViscousVel a ξ η (θ i s) * u i s))) = Δx := Iff.rfl

/-- Every tuple satisfying `Papers.«arxiv-1903.00557».isScallopMultiSwitchAdm` has nonnegative
stroke durations. -/
theorem nonneg_of_isScallopMultiSwitchAdm {a ξ η m m₁₁ m₂₂ ε θ₀ Δx : ℝ} {n : ℕ+}
    {θ u : Fin n → ℝ → ℝ} {t : Fin n → ℝ}
    (hadm : isScallopMultiSwitchAdm a ξ η m m₁₁ m₂₂ ε θ₀ Δx n θ u t) (i : Fin n) :
    0 ≤ t i := by
  rcases hadm with ⟨t₁, hsub, _⟩
  exact (hsub i).1.trans (hsub i).2.1

/-! ### Uniform-partition reachability, minimum time, lower bounds, and monotonicity -/

/-- **Uniform-partition multi-switching reachability.** In the viscous-dominant drag regime
`ξ * (m + m₂₂) < η * (m + m₁₁)` with `0 < n`, any total target displacement `Δx` whose per-stroke
share `Δx / n` lies in `(F₂(π / 2) - F₁(π / 2), F₂(0) - F₁(0))` is realized across `n` identical
strokes by a unique switching angle `θ₁ ∈ (0, π / 2)`. -/
theorem existsUnique_uniformPartition_switchAngle {a ξ η m m₁₁ m₂₂ : ℝ}
    (ha : 0 < a) (hξ : 0 < ξ) (hη : 0 < η) (hm : 0 < m) (hm₁₁ : 0 ≤ m₁₁) (hm₂₂ : 0 ≤ m₂₂)
    (hregime : ξ * (m + m₂₂) < η * (m + m₁₁)) (θ₀ : ℝ) {n : ℕ} (hn : 0 < n) {Δx : ℝ}
    (hΔx : Δx / (n : ℝ) ∈ Ioo (scallopOneSwitchDisp a ξ η m m₁₁ m₂₂ θ₀ (Real.pi / 2))
      (scallopOneSwitchDisp a ξ η m m₁₁ m₂₂ θ₀ 0)) :
    ∃! θ₁, θ₁ ∈ Ioo 0 (Real.pi / 2) ∧
      (n : ℝ) * scallopOneSwitchDisp a ξ η m m₁₁ m₂₂ θ₀ θ₁ = Δx := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  obtain ⟨θ₁, ⟨hθ₁, hval⟩, huniq⟩ :=
    existsUnique_scallopOneSwitchDisp_eq ha hξ hη hm hm₁₁ hm₂₂ hregime θ₀ hΔx
  refine ⟨θ₁, ⟨hθ₁, by rw [hval, mul_div_cancel₀ _ hn_ne]⟩,
    fun θ₂ ⟨hθ₂, hval₂⟩ ↦ huniq θ₂ ⟨hθ₂, ?_⟩⟩
  rw [eq_div_iff hn_ne, mul_comm, hval₂]

/-- Total minimum time `n * (2 * |θ₀ - θ₁| / ε)` across `n` identical bang-bang single-switching
strokes between initial angle `θ₀` and switching angle `θ₁` with control bound `ε`. -/
noncomputable def uniformPartitionMinTime (ε θ₀ : ℝ) (n : ℕ) (θ₁ : ℝ) : ℝ :=
  (n : ℝ) * (2 * |θ₀ - θ₁| / ε)

/-- Definitional expansion of `Papers.«arxiv-1903.00557».uniformPartitionMinTime`. -/
theorem uniformPartitionMinTime_def (ε θ₀ : ℝ) (n : ℕ) :
    uniformPartitionMinTime ε θ₀ n = fun θ₁ ↦ (n : ℝ) * (2 * |θ₀ - θ₁| / ε) := rfl

@[simp, grind =]
theorem uniformPartitionMinTime_apply (ε θ₀ : ℝ) (n : ℕ) (θ₁ : ℝ) :
    uniformPartitionMinTime ε θ₀ n θ₁ = (n : ℝ) * (2 * |θ₀ - θ₁| / ε) := rfl

/-- Zero strokes require zero `Papers.«arxiv-1903.00557».uniformPartitionMinTime`. -/
theorem uniformPartitionMinTime_zero (ε θ₀ θ₁ : ℝ) :
    uniformPartitionMinTime ε θ₀ 0 θ₁ = 0 := by simp

/-- Single-stroke specialization of `Papers.«arxiv-1903.00557».uniformPartitionMinTime`. -/
theorem uniformPartitionMinTime_one (ε θ₀ θ₁ : ℝ) :
    uniformPartitionMinTime ε θ₀ 1 θ₁ = 2 * |θ₀ - θ₁| / ε := by simp

/-- When `θ₁ = θ₀`, `Papers.«arxiv-1903.00557».uniformPartitionMinTime` vanishes. -/
theorem uniformPartitionMinTime_self (ε θ₀ : ℝ) (n : ℕ) :
    uniformPartitionMinTime ε θ₀ n θ₀ = 0 := by simp

/-- Nonnegativity of `Papers.«arxiv-1903.00557».uniformPartitionMinTime` for positive control bound
`0 < ε`. -/
theorem uniformPartitionMinTime_nonneg {ε : ℝ} (hε : 0 < ε) (θ₀ : ℝ) (n : ℕ) (θ₁ : ℝ) :
    0 ≤ uniformPartitionMinTime ε θ₀ n θ₁ := by
  rw [uniformPartitionMinTime_apply]; positivity

/-- Penalized `n`-switching minimum-time cost `J^n = n * (2 * |θ₀ - θ₁| / ε) + n` for a uniform
partition into `n` identical bang-bang strokes. -/
noncomputable def uniformPartitionPenalizedCost (ε θ₀ : ℝ) (n : ℕ) (θ₁ : ℝ) : ℝ :=
  uniformPartitionMinTime ε θ₀ n θ₁ + (n : ℝ)

/-- Definitional expansion of `Papers.«arxiv-1903.00557».uniformPartitionPenalizedCost`. -/
theorem uniformPartitionPenalizedCost_def (ε θ₀ : ℝ) (n : ℕ) :
    uniformPartitionPenalizedCost ε θ₀ n =
      fun θ₁ ↦ uniformPartitionMinTime ε θ₀ n θ₁ + (n : ℝ) := rfl

@[simp, grind =]
theorem uniformPartitionPenalizedCost_apply (ε θ₀ : ℝ) (n : ℕ) (θ₁ : ℝ) :
    uniformPartitionPenalizedCost ε θ₀ n θ₁ =
      (n : ℝ) * (2 * |θ₀ - θ₁| / ε) + (n : ℝ) := rfl

/-- Exact bridge between `Papers.«arxiv-1903.00557».multiSwitchCost` under
`Papers.«arxiv-1903.00557».minTimeRunningCost` with uniform
bang-bang stroke durations `2 * |θ₀ - θ₁| / ε` and
`Papers.«arxiv-1903.00557».uniformPartitionPenalizedCost`. -/
theorem multiSwitchCost_minTimeRunningCost_uniform (ε θ₀ : ℝ) (n : ℕ)
    (θ u : Fin n → ℝ → ℝ) (θ₁ : ℝ) :
    multiSwitchCost minTimeRunningCost n θ u (fun _ ↦ 2 * |θ₀ - θ₁| / ε) =
      uniformPartitionPenalizedCost ε θ₀ n θ₁ := by simp

/-- Exact bridge between `Papers.«arxiv-1903.00557».multiSwitchCost` under
`Papers.«arxiv-1903.00557».minEnergyRunningCost` along
bang-bang controls satisfying `u_i(s)^2 = ε^2` and
`Papers.«arxiv-1903.00557».uniformPartitionMinTime`. -/
theorem multiSwitchCost_minEnergyRunningCost_bangBang (ε θ₀ : ℝ) (n : ℕ)
    (θ u : Fin n → ℝ → ℝ) (θ₁ : ℝ) (hu : ∀ i s, u i s ^ 2 = ε ^ 2) :
    multiSwitchCost minEnergyRunningCost n θ u (fun _ ↦ 2 * |θ₀ - θ₁| / ε) =
      ε ^ 2 * uniformPartitionMinTime ε θ₀ n θ₁ + (n : ℝ) := by
  simp only [multiSwitchCost_apply, minEnergyRunningCost_apply, hu,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, uniformPartitionMinTime_apply]
  ring

/-- For `0 < ε`, `Papers.«arxiv-1903.00557».uniformPartitionPenalizedCost` is bounded below by `(n :
ℝ)`. -/
theorem natCast_le_uniformPartitionPenalizedCost {ε : ℝ} (hε : 0 < ε) (θ₀ : ℝ)
    (n : ℕ) (θ₁ : ℝ) :
    (n : ℝ) ≤ uniformPartitionPenalizedCost ε θ₀ n θ₁ := by
  have hnn := uniformPartitionMinTime_nonneg hε θ₀ n θ₁
  rw [uniformPartitionPenalizedCost_apply]
  rw [uniformPartitionMinTime_apply] at hnn
  linarith

/-- **Hydrodynamic lower bound on uniform-partition minimum time.** When `0 < a`, `0 < ξ`,
`0 < η`, `0 < m`, `0 ≤ m₁₁`, `0 ≤ m₂₂`, and `0 < ε`, whenever `n` uniform strokes with switching
angle `θ₁` achieve net displacement `Δx`, `Papers.«arxiv-1903.00557».uniformPartitionMinTime` is
bounded below
independently of `n` and `θ₁` by `2 * |Δx| / (ε * (a * η / min ξ η + a * (m + m₂₂) / m))`. -/
theorem uniformPartitionMinTime_ge_scallop {a ξ η m m₁₁ m₂₂ ε : ℝ}
    (ha : 0 < a) (hξ : 0 < ξ) (hη : 0 < η) (hm : 0 < m) (hm₁₁ : 0 ≤ m₁₁) (hm₂₂ : 0 ≤ m₂₂)
    (hε : 0 < ε) (θ₀ : ℝ) {n : ℕ} {θ₁ Δx : ℝ}
    (hΔx : (n : ℝ) * scallopOneSwitchDisp a ξ η m m₁₁ m₂₂ θ₀ θ₁ = Δx) :
    2 * |Δx| / (ε * (a * η / min ξ η + a * (m + m₂₂) / m)) ≤
      uniformPartitionMinTime ε θ₀ n θ₁ := by
  let M : ℝ := a * η / min ξ η + a * (m + m₂₂) / m
  have hM₁ : 0 < a * η / min ξ η := div_pos (mul_pos ha hη) (lt_min hξ hη)
  have hM₂ : 0 < a * (m + m₂₂) / m := div_pos (mul_pos ha (by linarith)) hm
  have hM : 0 < M := add_pos hM₁ hM₂
  have hdisp_le : |scallopOneSwitchDisp a ξ η m m₁₁ m₂₂ θ₀ θ₁| ≤ M * |θ₀ - θ₁| := by
    rw [scallopOneSwitchDisp_eq_integral_sub a hξ hη hm hm₁₁ hm₂₂ θ₀ θ₁, ← Real.norm_eq_abs]
    have hbound : ∀ s ∈ uIoc θ₀ θ₁,
        ‖scallopIdealVel a m m₁₁ m₂₂ s - scallopViscousVel a ξ η s‖ ≤ M := fun s _ ↦ by
      have hv₁ := abs_scallopViscousVel_le a hξ hη s
      have hv₂ := abs_scallopIdealVel_le a hm hm₁₁ hm₂₂ s
      rw [abs_of_pos ha] at hv₁ hv₂
      rw [Real.norm_eq_abs]
      exact (abs_sub _ _).trans (by dsimp [M]; linarith)
    calc
      ‖∫ s in θ₀..θ₁, (scallopIdealVel a m m₁₁ m₂₂ s - scallopViscousVel a ξ η s)‖ ≤
          M * |θ₁ - θ₀| := intervalIntegral.norm_integral_le_of_norm_le_const hbound
      _ = M * |θ₀ - θ₁| := by rw [abs_sub_comm]
  have hΔx_le : |Δx| ≤ (n : ℝ) * (M * |θ₀ - θ₁|) := by
    rw [← hΔx, abs_mul, Nat.abs_cast]
    exact mul_le_mul_of_nonneg_left hdisp_le (Nat.cast_nonneg n)
  rw [uniformPartitionMinTime_apply, div_le_iff₀ (mul_pos hε hM)]
  have hcalc : (n : ℝ) * (2 * |θ₀ - θ₁| / ε) * (ε * M) = 2 * ((n : ℝ) * (M * |θ₀ - θ₁|)) := by
    field_simp [hε.ne']
  linarith

/-- **Linear divergence of penalized uniform-partition cost.** For any `0 < ε` and any sequence of
switching angles `θ₁ : ℕ → ℝ`, `Papers.«arxiv-1903.00557».uniformPartitionPenalizedCost ε θ₀ n (θ₁
n)` diverges to
`+∞` as `n → ∞`. -/
theorem tendsto_uniformPartitionPenalizedCost_atTop {ε : ℝ} (hε : 0 < ε) (θ₀ : ℝ)
    (θ₁ : ℕ → ℝ) :
    Tendsto (fun n ↦ uniformPartitionPenalizedCost ε θ₀ n (θ₁ n)) atTop atTop :=
  tendsto_atTop_mono (fun n ↦ natCast_le_uniformPartitionPenalizedCost hε θ₀ n (θ₁ n))
    tendsto_natCast_atTop_atTop

/-- **Strict single-switching optimality for large `n`.** Whenever `n` exceeds
`1 + uniformPartitionMinTime ε θ₀ 1 θ₁_one`, the penalized `n`-switching cost strictly exceeds the
penalized `1`-switching cost regardless of the `n`-switching angle `θ₁_n`. -/
theorem uniformPartitionPenalizedCost_one_lt_of_lt_natCast {ε : ℝ} (hε : 0 < ε) (θ₀ θ₁_one θ₁_n : ℝ)
    {n : ℕ} (hn : 1 + uniformPartitionMinTime ε θ₀ 1 θ₁_one < (n : ℝ)) :
    uniformPartitionPenalizedCost ε θ₀ 1 θ₁_one <
      uniformPartitionPenalizedCost ε θ₀ n θ₁_n := by
  have hle := natCast_le_uniformPartitionPenalizedCost hε θ₀ n θ₁_n
  have h1 : uniformPartitionPenalizedCost ε θ₀ 1 θ₁_one =
      1 + uniformPartitionMinTime ε θ₀ 1 θ₁_one := by
    simp [uniformPartitionPenalizedCost_apply, uniformPartitionMinTime_apply, add_comm]
  linarith

/-- When `θ₁_n ≠ θ₀` and `0 < n`, even the non-strict threshold
`1 + uniformPartitionMinTime ε θ₀ 1 θ₁_one ≤ n` forces strict inequality `J^1 < J^n`. -/
theorem uniformPartitionPenalizedCost_one_lt_of_le_natCast {ε : ℝ} (hε : 0 < ε)
    {θ₀ θ₁_one θ₁_n : ℝ} (hne : θ₁_n ≠ θ₀) {n : ℕ} (hn_pos : 0 < n)
    (hn : 1 + uniformPartitionMinTime ε θ₀ 1 θ₁_one ≤ (n : ℝ)) :
    uniformPartitionPenalizedCost ε θ₀ 1 θ₁_one <
      uniformPartitionPenalizedCost ε θ₀ n θ₁_n := by
  have hpos : 0 < uniformPartitionMinTime ε θ₀ n θ₁_n := by
    rw [uniformPartitionMinTime_apply]
    have habs : 0 < |θ₀ - θ₁_n| := abs_pos.mpr (sub_ne_zero.mpr hne.symm)
    have hn_cast : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
    positivity
  have h1 : uniformPartitionPenalizedCost ε θ₀ 1 θ₁_one =
      1 + uniformPartitionMinTime ε θ₀ 1 θ₁_one := by
    simp [uniformPartitionPenalizedCost_apply, uniformPartitionMinTime_apply, add_comm]
  have hn_eq : uniformPartitionPenalizedCost ε θ₀ n θ₁_n =
      uniformPartitionMinTime ε θ₀ n θ₁_n + (n : ℝ) := rfl
  linarith

private lemma avg_integral_lt_of_strictMonoOn {g : ℝ → ℝ} {x y z : ℝ}
    (hxy : x < y) (hyz : y < z) (hcont : ContinuousOn g (Icc x z))
    (hmono : StrictMonoOn g (Icc x z)) :
    (∫ s in x..y, g s) / (y - x) < (∫ s in x..z, g s) / (z - x) ∧
      (∫ s in x..z, g s) / (z - x) < (∫ s in y..z, g s) / (z - y) := by
  have hxz : x < z := hxy.trans hyz
  have hc_xy : ContinuousOn g (Icc x y) := hcont.mono (Icc_subset_Icc_right hyz.le)
  have hc_yz : ContinuousOn g (Icc y z) := hcont.mono (Icc_subset_Icc_left hxy.le)
  have hI₁ : (∫ s in x..y, g s) < (y - x) * g y := by
    have hlt := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hxy
      hc_xy continuousOn_const
      (fun s hs ↦ hmono.monotoneOn ⟨hs.1.le, hs.2.trans hyz.le⟩ ⟨hxy.le, hyz.le⟩ hs.2)
      ⟨x, ⟨le_rfl, hxy.le⟩, hmono ⟨le_rfl, hxz.le⟩ ⟨hxy.le, hyz.le⟩ hxy⟩
    simpa only [intervalIntegral.integral_const, smul_eq_mul] using hlt
  have hI₂ : (z - y) * g y < ∫ s in y..z, g s := by
    have hlt := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hyz
      continuousOn_const hc_yz
      (fun s hs ↦ hmono.monotoneOn ⟨hxy.le, hyz.le⟩ ⟨hxy.le.trans hs.1.le, hs.2⟩ hs.1.le)
      ⟨z, ⟨hyz.le, le_rfl⟩, hmono ⟨hxy.le, hyz.le⟩ ⟨hxz.le, le_rfl⟩ hyz⟩
    simpa only [intervalIntegral.integral_const, smul_eq_mul] using hlt
  have hadj : (∫ s in x..y, g s) + (∫ s in y..z, g s) = ∫ s in x..z, g s :=
    intervalIntegral.integral_add_adjacent_intervals
      (hc_xy.intervalIntegrable_of_Icc hxy.le) (hc_yz.intervalIntegrable_of_Icc hyz.le)
  have hyx_pos : 0 < y - x := sub_pos.mpr hxy
  have hzy_pos : 0 < z - y := sub_pos.mpr hyz
  have hzx_pos : 0 < z - x := sub_pos.mpr hxz
  have hcross : (∫ s in x..y, g s) * (z - y) < (y - x) * ∫ s in y..z, g s := calc
    (∫ s in x..y, g s) * (z - y) < ((y - x) * g y) * (z - y) :=
      mul_lt_mul_of_pos_right hI₁ hzy_pos
    _ = (y - x) * ((z - y) * g y) := by ring
    _ < (y - x) * ∫ s in y..z, g s := mul_lt_mul_of_pos_left hI₂ hyx_pos
  refine ⟨(div_lt_div_iff₀ hyx_pos hzx_pos).mpr ?_, (div_lt_div_iff₀ hzx_pos hzy_pos).mpr ?_⟩
  · rw [← hadj]; nlinarith
  · rw [← hadj]; nlinarith

private lemma switchAngle_order_of_pos {a ξ η m m₁₁ m₂₂ : ℝ}
    (ha : 0 < a) (hξ : 0 < ξ) (hη : 0 < η) (hm : 0 < m) (hm₁₁ : 0 ≤ m₁₁) (hm₂₂ : 0 ≤ m₂₂)
    (hregime : ξ * (m + m₂₂) < η * (m + m₁₁))
    {θ₀ θ_k θ_n Δx : ℝ} (hθ₀ : θ₀ ∈ Icc 0 (Real.pi / 2))
    (hθ_k : θ_k ∈ Icc 0 (Real.pi / 2)) (hθ_n : θ_n ∈ Icc 0 (Real.pi / 2))
    {k n : ℕ} (hk : 0 < k) (hkn : k < n) (hΔx : 0 < Δx)
    (hk_eq : (k : ℝ) * scallopOneSwitchDisp a ξ η m m₁₁ m₂₂ θ₀ θ_k = Δx)
    (hn_eq : (n : ℝ) * scallopOneSwitchDisp a ξ η m m₁₁ m₂₂ θ₀ θ_n = Δx) :
    θ_k < θ_n ∧ θ_n < θ₀ ∧
      (∫ s in θ_k..θ₀, (scallopViscousVel a ξ η s - scallopIdealVel a m m₁₁ m₂₂ s)) =
        Δx / (k : ℝ) ∧
      (∫ s in θ_n..θ₀, (scallopViscousVel a ξ η s - scallopIdealVel a m m₁₁ m₂₂ s)) =
        Δx / (n : ℝ) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (hk.trans hkn)
  have hdisp_k : scallopOneSwitchDisp a ξ η m m₁₁ m₂₂ θ₀ θ_k = Δx / k := by
    rw [eq_div_iff hk_pos.ne', mul_comm, hk_eq]
  have hdisp_n : scallopOneSwitchDisp a ξ η m m₁₁ m₂₂ θ₀ θ_n = Δx / n := by
    rw [eq_div_iff hn_pos.ne', mul_comm, hn_eq]
  have hθ_n_lt : θ_n < θ₀ :=
    (scallopOneSwitchDisp_pos_iff ha hξ hη hm hm₁₁ hm₂₂ hregime hθ₀ hθ_n).mp
      (hdisp_n ▸ div_pos hΔx hn_pos)
  have hdisp_lt : scallopOneSwitchDisp a ξ η m m₁₁ m₂₂ θ₀ θ_n <
      scallopOneSwitchDisp a ξ η m m₁₁ m₂₂ θ₀ θ_k :=
    hdisp_n.symm ▸ hdisp_k.symm ▸ div_lt_div_of_pos_left hΔx hk_pos (Nat.cast_lt.mpr hkn)
  have hanti_disp := strictAntiOn_scallopOneSwitchDisp_Icc ha hξ hη hm hm₁₁ hm₂₂ hregime θ₀
  have hθ_k_lt_n : θ_k < θ_n :=
    not_le.mp fun hle ↦ (hanti_disp.antitoneOn hθ_n hθ_k hle).not_gt hdisp_lt
  have hint_eq : ∀ θ,
      (∫ s in θ..θ₀, (scallopViscousVel a ξ η s - scallopIdealVel a m m₁₁ m₂₂ s)) =
        scallopOneSwitchDisp a ξ η m m₁₁ m₂₂ θ₀ θ := fun θ ↦ by
    rw [scallopOneSwitchDisp_eq_integral_sub a hξ hη hm hm₁₁ hm₂₂ θ₀ θ,
      intervalIntegral.integral_symm, ← intervalIntegral.integral_neg]
    congr 1; ext s; ring
  exact ⟨hθ_k_lt_n, hθ_n_lt, (hint_eq θ_k).trans hdisp_k, (hint_eq θ_n).trans hdisp_n⟩

private lemma switchAngle_order_of_neg {a ξ η m m₁₁ m₂₂ : ℝ}
    (ha : 0 < a) (hξ : 0 < ξ) (hη : 0 < η) (hm : 0 < m) (hm₁₁ : 0 ≤ m₁₁) (hm₂₂ : 0 ≤ m₂₂)
    (hregime : ξ * (m + m₂₂) < η * (m + m₁₁))
    {θ₀ θ_k θ_n Δx : ℝ} (hθ₀ : θ₀ ∈ Icc 0 (Real.pi / 2))
    (hθ_k : θ_k ∈ Icc 0 (Real.pi / 2)) (hθ_n : θ_n ∈ Icc 0 (Real.pi / 2))
    {k n : ℕ} (hk : 0 < k) (hkn : k < n) (hΔx : Δx < 0)
    (hk_eq : (k : ℝ) * scallopOneSwitchDisp a ξ η m m₁₁ m₂₂ θ₀ θ_k = Δx)
    (hn_eq : (n : ℝ) * scallopOneSwitchDisp a ξ η m m₁₁ m₂₂ θ₀ θ_n = Δx) :
    θ₀ < θ_n ∧ θ_n < θ_k ∧
      (∫ s in θ₀..θ_k, (scallopViscousVel a ξ η s - scallopIdealVel a m m₁₁ m₂₂ s)) =
        (-Δx) / (k : ℝ) ∧
      (∫ s in θ₀..θ_n, (scallopViscousVel a ξ η s - scallopIdealVel a m m₁₁ m₂₂ s)) =
        (-Δx) / (n : ℝ) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (hk.trans hkn)
  have hdisp_k : scallopOneSwitchDisp a ξ η m m₁₁ m₂₂ θ₀ θ_k = Δx / k := by
    rw [eq_div_iff hk_pos.ne', mul_comm, hk_eq]
  have hdisp_n : scallopOneSwitchDisp a ξ η m m₁₁ m₂₂ θ₀ θ_n = Δx / n := by
    rw [eq_div_iff hn_pos.ne', mul_comm, hn_eq]
  have hθ₀_lt_n : θ₀ < θ_n :=
    (scallopOneSwitchDisp_neg_iff ha hξ hη hm hm₁₁ hm₂₂ hregime hθ₀ hθ_n).mp
      (hdisp_n ▸ div_neg_of_neg_of_pos hΔx hn_pos)
  have hdisp_lt : scallopOneSwitchDisp a ξ η m m₁₁ m₂₂ θ₀ θ_k <
      scallopOneSwitchDisp a ξ η m m₁₁ m₂₂ θ₀ θ_n := by
    rw [hdisp_k, hdisp_n]
    have hneg_lt := div_lt_div_of_pos_left (neg_pos.mpr hΔx) hk_pos (Nat.cast_lt.mpr hkn)
    rwa [neg_div, neg_div, neg_lt_neg_iff] at hneg_lt
  have hanti_disp := strictAntiOn_scallopOneSwitchDisp_Icc ha hξ hη hm hm₁₁ hm₂₂ hregime θ₀
  have hθ_n_lt_k : θ_n < θ_k :=
    not_le.mp fun hle ↦ (hanti_disp.antitoneOn hθ_k hθ_n hle).not_gt hdisp_lt
  have hint_eq : ∀ θ,
      (∫ s in θ₀..θ, (scallopViscousVel a ξ η s - scallopIdealVel a m m₁₁ m₂₂ s)) =
        -scallopOneSwitchDisp a ξ η m m₁₁ m₂₂ θ₀ θ := fun θ ↦ by
    rw [scallopOneSwitchDisp_eq_integral_sub a hξ hη hm hm₁₁ hm₂₂ θ₀ θ,
      ← intervalIntegral.integral_neg]
    congr 1; ext s; ring
  exact ⟨hθ₀_lt_n, hθ_n_lt_k, by rw [hint_eq θ_k, hdisp_k, neg_div],
    by rw [hint_eq θ_n, hdisp_n, neg_div]⟩

private lemma minTime_lt_of_avg_gt {ε Δ : ℝ} (hε : 0 < ε) (hΔ : 0 < Δ)
    {k n : ℕ} (hk : 0 < k) (hn : 0 < n) {d_k d_n : ℝ} (hdk : 0 < d_k) (hdn : 0 < d_n)
    (havg : (Δ / (n : ℝ)) / d_n < (Δ / (k : ℝ)) / d_k) :
    (k : ℝ) * (2 * d_k / ε) < (n : ℝ) * (2 * d_n / ε) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [div_lt_div_iff₀ hdn hdk, div_mul_eq_mul_div, div_mul_eq_mul_div,
    div_lt_div_iff₀ hn_pos hk_pos] at havg
  have hcore : (k : ℝ) * d_k < (n : ℝ) * d_n := by
    nlinarith [show Δ * d_k * k < Δ * d_n * n from havg]
  have hscale₁ : (k : ℝ) * (2 * d_k / ε) = (2 / ε) * ((k : ℝ) * d_k) := by ring
  have hscale₂ : (n : ℝ) * (2 * d_n / ε) = (2 / ε) * ((n : ℝ) * d_n) := by ring
  rw [hscale₁, hscale₂]
  exact mul_lt_mul_of_pos_left hcore (by positivity)

/-- **Strict growth of uniform-partition minimum time (`Δx > 0`, decreasing `V₁ - V₂`).** When
`0 < Δx` and `V₁ - V₂` is strictly decreasing on `[θ_k, θ₀]`, splitting `Δx` into `n > k > 0`
uniform strokes strictly increases `Papers.«arxiv-1903.00557».uniformPartitionMinTime`. -/
theorem uniformPartitionMinTime_lt_of_strictAntiOn {a ξ η m m₁₁ m₂₂ ε : ℝ}
    (ha : 0 < a) (hξ : 0 < ξ) (hη : 0 < η) (hm : 0 < m) (hm₁₁ : 0 ≤ m₁₁) (hm₂₂ : 0 ≤ m₂₂)
    (hregime : ξ * (m + m₂₂) < η * (m + m₁₁)) (hε : 0 < ε)
    {θ₀ θ_k θ_n Δx : ℝ} (hθ₀ : θ₀ ∈ Icc 0 (Real.pi / 2))
    (hθ_k : θ_k ∈ Icc 0 (Real.pi / 2)) (hθ_n : θ_n ∈ Icc 0 (Real.pi / 2))
    {k n : ℕ} (hk : 0 < k) (hkn : k < n) (hΔx : 0 < Δx)
    (hk_eq : (k : ℝ) * scallopOneSwitchDisp a ξ η m m₁₁ m₂₂ θ₀ θ_k = Δx)
    (hn_eq : (n : ℝ) * scallopOneSwitchDisp a ξ η m m₁₁ m₂₂ θ₀ θ_n = Δx)
    (hanti : StrictAntiOn (fun s ↦ scallopViscousVel a ξ η s - scallopIdealVel a m m₁₁ m₂₂ s)
      (Icc θ_k θ₀)) :
    uniformPartitionMinTime ε θ₀ k θ_k < uniformPartitionMinTime ε θ₀ n θ_n := by
  obtain ⟨hθ_k_lt_n, hθ_n_lt, hint_k, hint_n⟩ :=
    switchAngle_order_of_pos ha hξ hη hm hm₁₁ hm₂₂ hregime hθ₀ hθ_k hθ_n hk hkn hΔx hk_eq hn_eq
  have hg_cont : Continuous (fun s ↦ scallopViscousVel a ξ η s - scallopIdealVel a m m₁₁ m₂₂ s) :=
    (continuous_scallopViscousVel a hξ hη).sub (continuous_scallopIdealVel a hm hm₁₁ hm₂₂)
  have havg := (avg_integral_lt_of_strictMonoOn hθ_k_lt_n hθ_n_lt
    hg_cont.neg.continuousOn hanti.neg).2
  simp only [Pi.neg_apply, intervalIntegral.integral_neg, neg_div, neg_lt_neg_iff,
    hint_k, hint_n] at havg
  have hdk : 0 < θ₀ - θ_k := sub_pos.mpr (hθ_k_lt_n.trans hθ_n_lt)
  have hdn : 0 < θ₀ - θ_n := sub_pos.mpr hθ_n_lt
  rw [uniformPartitionMinTime_apply, uniformPartitionMinTime_apply, abs_of_pos hdk, abs_of_pos hdn]
  exact minTime_lt_of_avg_gt hε hΔx hk (hk.trans hkn) hdk hdn havg

/-- When `0 < Δx` and `V₁ - V₂` is strictly decreasing on `[θ_k, θ₀]`, the penalized cost
`Papers.«arxiv-1903.00557».uniformPartitionPenalizedCost` is also strictly increasing in the stroke
count. -/
theorem uniformPartitionPenalizedCost_lt_of_strictAntiOn {a ξ η m m₁₁ m₂₂ ε : ℝ}
    (ha : 0 < a) (hξ : 0 < ξ) (hη : 0 < η) (hm : 0 < m) (hm₁₁ : 0 ≤ m₁₁) (hm₂₂ : 0 ≤ m₂₂)
    (hregime : ξ * (m + m₂₂) < η * (m + m₁₁)) (hε : 0 < ε)
    {θ₀ θ_k θ_n Δx : ℝ} (hθ₀ : θ₀ ∈ Icc 0 (Real.pi / 2))
    (hθ_k : θ_k ∈ Icc 0 (Real.pi / 2)) (hθ_n : θ_n ∈ Icc 0 (Real.pi / 2))
    {k n : ℕ} (hk : 0 < k) (hkn : k < n) (hΔx : 0 < Δx)
    (hk_eq : (k : ℝ) * scallopOneSwitchDisp a ξ η m m₁₁ m₂₂ θ₀ θ_k = Δx)
    (hn_eq : (n : ℝ) * scallopOneSwitchDisp a ξ η m m₁₁ m₂₂ θ₀ θ_n = Δx)
    (hanti : StrictAntiOn (fun s ↦ scallopViscousVel a ξ η s - scallopIdealVel a m m₁₁ m₂₂ s)
      (Icc θ_k θ₀)) :
    uniformPartitionPenalizedCost ε θ₀ k θ_k < uniformPartitionPenalizedCost ε θ₀ n θ_n :=
  add_lt_add
    (uniformPartitionMinTime_lt_of_strictAntiOn ha hξ hη hm hm₁₁ hm₂₂ hregime hε
      hθ₀ hθ_k hθ_n hk hkn hΔx hk_eq hn_eq hanti)
    (Nat.cast_lt.mpr hkn)

/-- **Strict decrease of unpenalized uniform-partition minimum time (`Δx > 0`, increasing
`V₁ - V₂`).** When `0 < Δx` and `V₁ - V₂` is strictly increasing on `[θ_k, θ₀]`, splitting `Δx`
into `n > k > 0` uniform strokes strictly decreases
`Papers.«arxiv-1903.00557».uniformPartitionMinTime`,
concentrating strokes closer to `θ₀` where `V₁ - V₂` is larger. -/
theorem uniformPartitionMinTime_gt_of_strictMonoOn {a ξ η m m₁₁ m₂₂ ε : ℝ}
    (ha : 0 < a) (hξ : 0 < ξ) (hη : 0 < η) (hm : 0 < m) (hm₁₁ : 0 ≤ m₁₁) (hm₂₂ : 0 ≤ m₂₂)
    (hregime : ξ * (m + m₂₂) < η * (m + m₁₁)) (hε : 0 < ε)
    {θ₀ θ_k θ_n Δx : ℝ} (hθ₀ : θ₀ ∈ Icc 0 (Real.pi / 2))
    (hθ_k : θ_k ∈ Icc 0 (Real.pi / 2)) (hθ_n : θ_n ∈ Icc 0 (Real.pi / 2))
    {k n : ℕ} (hk : 0 < k) (hkn : k < n) (hΔx : 0 < Δx)
    (hk_eq : (k : ℝ) * scallopOneSwitchDisp a ξ η m m₁₁ m₂₂ θ₀ θ_k = Δx)
    (hn_eq : (n : ℝ) * scallopOneSwitchDisp a ξ η m m₁₁ m₂₂ θ₀ θ_n = Δx)
    (hmono : StrictMonoOn (fun s ↦ scallopViscousVel a ξ η s - scallopIdealVel a m m₁₁ m₂₂ s)
      (Icc θ_k θ₀)) :
    uniformPartitionMinTime ε θ₀ n θ_n < uniformPartitionMinTime ε θ₀ k θ_k := by
  obtain ⟨hθ_k_lt_n, hθ_n_lt, hint_k, hint_n⟩ :=
    switchAngle_order_of_pos ha hξ hη hm hm₁₁ hm₂₂ hregime hθ₀ hθ_k hθ_n hk hkn hΔx hk_eq hn_eq
  have hg_cont : Continuous (fun s ↦ scallopViscousVel a ξ η s - scallopIdealVel a m m₁₁ m₂₂ s) :=
    (continuous_scallopViscousVel a hξ hη).sub (continuous_scallopIdealVel a hm hm₁₁ hm₂₂)
  have havg := (avg_integral_lt_of_strictMonoOn hθ_k_lt_n hθ_n_lt hg_cont.continuousOn hmono).2
  rw [hint_k, hint_n] at havg
  have hdk : 0 < θ₀ - θ_k := sub_pos.mpr (hθ_k_lt_n.trans hθ_n_lt)
  have hdn : 0 < θ₀ - θ_n := sub_pos.mpr hθ_n_lt
  rw [uniformPartitionMinTime_apply, uniformPartitionMinTime_apply, abs_of_pos hdk, abs_of_pos hdn]
  exact minTime_lt_of_avg_gt hε hΔx (hk.trans hkn) hk hdn hdk havg

/-- **Strict growth of uniform-partition minimum time (`Δx < 0`, increasing `V₁ - V₂`).** For
backward target displacement `Δx < 0` (where `θ₀ < θ_n < θ_k`), if `V₁ - V₂` is strictly increasing
on `[θ₀, θ_k]`, then `Papers.«arxiv-1903.00557».uniformPartitionMinTime` strictly increases with the
stroke count. -/
theorem uniformPartitionMinTime_lt_of_neg_of_strictMonoOn {a ξ η m m₁₁ m₂₂ ε : ℝ}
    (ha : 0 < a) (hξ : 0 < ξ) (hη : 0 < η) (hm : 0 < m) (hm₁₁ : 0 ≤ m₁₁) (hm₂₂ : 0 ≤ m₂₂)
    (hregime : ξ * (m + m₂₂) < η * (m + m₁₁)) (hε : 0 < ε)
    {θ₀ θ_k θ_n Δx : ℝ} (hθ₀ : θ₀ ∈ Icc 0 (Real.pi / 2))
    (hθ_k : θ_k ∈ Icc 0 (Real.pi / 2)) (hθ_n : θ_n ∈ Icc 0 (Real.pi / 2))
    {k n : ℕ} (hk : 0 < k) (hkn : k < n) (hΔx : Δx < 0)
    (hk_eq : (k : ℝ) * scallopOneSwitchDisp a ξ η m m₁₁ m₂₂ θ₀ θ_k = Δx)
    (hn_eq : (n : ℝ) * scallopOneSwitchDisp a ξ η m m₁₁ m₂₂ θ₀ θ_n = Δx)
    (hmono : StrictMonoOn (fun s ↦ scallopViscousVel a ξ η s - scallopIdealVel a m m₁₁ m₂₂ s)
      (Icc θ₀ θ_k)) :
    uniformPartitionMinTime ε θ₀ k θ_k < uniformPartitionMinTime ε θ₀ n θ_n := by
  obtain ⟨hθ₀_lt_n, hθ_n_lt_k, hint_k, hint_n⟩ :=
    switchAngle_order_of_neg ha hξ hη hm hm₁₁ hm₂₂ hregime hθ₀ hθ_k hθ_n hk hkn hΔx hk_eq hn_eq
  have hg_cont : Continuous (fun s ↦ scallopViscousVel a ξ η s - scallopIdealVel a m m₁₁ m₂₂ s) :=
    (continuous_scallopViscousVel a hξ hη).sub (continuous_scallopIdealVel a hm hm₁₁ hm₂₂)
  have havg := (avg_integral_lt_of_strictMonoOn hθ₀_lt_n hθ_n_lt_k hg_cont.continuousOn hmono).1
  rw [hint_n, hint_k] at havg
  have hdk : 0 < θ_k - θ₀ := sub_pos.mpr (hθ₀_lt_n.trans hθ_n_lt_k)
  have hdn : 0 < θ_n - θ₀ := sub_pos.mpr hθ₀_lt_n
  rw [uniformPartitionMinTime_apply, uniformPartitionMinTime_apply,
    abs_sub_comm θ₀ θ_k, abs_sub_comm θ₀ θ_n, abs_of_pos hdk, abs_of_pos hdn]
  exact minTime_lt_of_avg_gt hε (neg_pos.mpr hΔx) hk (hk.trans hkn) hdk hdn havg

/-- **Strict decrease of unpenalized uniform-partition minimum time (`Δx < 0`, decreasing
`V₁ - V₂`).** For backward target displacement `Δx < 0`, if `V₁ - V₂` is strictly decreasing on
`[θ₀, θ_k]`, then `Papers.«arxiv-1903.00557».uniformPartitionMinTime` strictly decreases with the
stroke count. -/
theorem uniformPartitionMinTime_gt_of_neg_of_strictAntiOn {a ξ η m m₁₁ m₂₂ ε : ℝ}
    (ha : 0 < a) (hξ : 0 < ξ) (hη : 0 < η) (hm : 0 < m) (hm₁₁ : 0 ≤ m₁₁) (hm₂₂ : 0 ≤ m₂₂)
    (hregime : ξ * (m + m₂₂) < η * (m + m₁₁)) (hε : 0 < ε)
    {θ₀ θ_k θ_n Δx : ℝ} (hθ₀ : θ₀ ∈ Icc 0 (Real.pi / 2))
    (hθ_k : θ_k ∈ Icc 0 (Real.pi / 2)) (hθ_n : θ_n ∈ Icc 0 (Real.pi / 2))
    {k n : ℕ} (hk : 0 < k) (hkn : k < n) (hΔx : Δx < 0)
    (hk_eq : (k : ℝ) * scallopOneSwitchDisp a ξ η m m₁₁ m₂₂ θ₀ θ_k = Δx)
    (hn_eq : (n : ℝ) * scallopOneSwitchDisp a ξ η m m₁₁ m₂₂ θ₀ θ_n = Δx)
    (hanti : StrictAntiOn (fun s ↦ scallopViscousVel a ξ η s - scallopIdealVel a m m₁₁ m₂₂ s)
      (Icc θ₀ θ_k)) :
    uniformPartitionMinTime ε θ₀ n θ_n < uniformPartitionMinTime ε θ₀ k θ_k := by
  obtain ⟨hθ₀_lt_n, hθ_n_lt_k, hint_k, hint_n⟩ :=
    switchAngle_order_of_neg ha hξ hη hm hm₁₁ hm₂₂ hregime hθ₀ hθ_k hθ_n hk hkn hΔx hk_eq hn_eq
  have hg_cont : Continuous (fun s ↦ scallopViscousVel a ξ η s - scallopIdealVel a m m₁₁ m₂₂ s) :=
    (continuous_scallopViscousVel a hξ hη).sub (continuous_scallopIdealVel a hm hm₁₁ hm₂₂)
  have havg := (avg_integral_lt_of_strictMonoOn hθ₀_lt_n hθ_n_lt_k
    hg_cont.neg.continuousOn hanti.neg).1
  simp only [Pi.neg_apply, intervalIntegral.integral_neg, neg_div, neg_lt_neg_iff] at havg
  rw [hint_k, hint_n] at havg
  have hdk : 0 < θ_k - θ₀ := sub_pos.mpr (hθ₀_lt_n.trans hθ_n_lt_k)
  have hdn : 0 < θ_n - θ₀ := sub_pos.mpr hθ₀_lt_n
  rw [uniformPartitionMinTime_apply, uniformPartitionMinTime_apply,
    abs_sub_comm θ₀ θ_k, abs_sub_comm θ₀ θ_n, abs_of_pos hdk, abs_of_pos hdn]
  exact minTime_lt_of_avg_gt hε (neg_pos.mpr hΔx) (hk.trans hkn) hk hdn hdk havg

/-! ### Benchmark swimmer bounds and multi-switching reachability of `Δx = 10` -/

private lemma benchmark_velDiff_bounds {s : ℝ} (hs : s ∈ Icc 0 (Real.pi / 6)) :
    15 * Real.sin s ≤
      scallopViscousVel 10 1 2 s - scallopIdealVel 10 1 (10 * Real.pi) (Real.pi / 10) s ∧
      scallopViscousVel 10 1 2 s - scallopIdealVel 10 1 (10 * Real.pi) (Real.pi / 10) s ≤
        20 * Real.sin s := by
  have hpi3 : 3 < Real.pi := Real.pi_gt_three
  have hsin_nn : 0 ≤ Real.sin s :=
    Real.sin_nonneg_of_nonneg_of_le_pi hs.1 (by linarith [hs.2])
  have hsin_le : Real.sin s ≤ 1 / 2 := by
    rw [← Real.sin_pi_div_six]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [hs.1]) (by linarith [hs.2]) hs.2
  have hcos_ge : Real.sqrt 3 / 2 ≤ Real.cos s := by
    rw [← Real.cos_pi_div_six]
    exact Real.cos_le_cos_of_nonneg_of_le_pi hs.1 (by linarith [hs.2]) hs.2
  have hsin_sq : Real.sin s ^ 2 ≤ 1 / 4 := by nlinarith
  have hcos_sq : 3 / 4 ≤ Real.cos s ^ 2 := by
    have hsq : (Real.sqrt 3 / 2) ^ 2 ≤ Real.cos s ^ 2 :=
      sq_le_sq' (by linarith [Real.sqrt_nonneg 3]) hcos_ge
    have hval : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    linarith
  have hd₁_eq : 1 * Real.cos s ^ 2 + 2 * Real.sin s ^ 2 = 1 + Real.sin s ^ 2 := by
    linear_combination Real.cos_sq_add_sin_sq s
  have hd₁_pos : 0 < 1 + Real.sin s ^ 2 := by positivity
  have hv₁_lo : 16 * Real.sin s ≤ scallopViscousVel 10 1 2 s := by
    rw [scallopViscousVel_def, hd₁_eq, le_div_iff₀ hd₁_pos]
    nlinarith
  have hv₁_hi : scallopViscousVel 10 1 2 s ≤ 20 * Real.sin s := by
    rw [scallopViscousVel_def, hd₁_eq, div_le_iff₀ hd₁_pos]
    nlinarith [sq_nonneg (Real.sin s)]
  have hd₂_ge : 1 + 15 / 2 * Real.pi ≤
      1 + 10 * Real.pi * Real.cos s ^ 2 + Real.pi / 10 * Real.sin s ^ 2 := by
    have hps : 0 ≤ Real.pi / 10 * Real.sin s ^ 2 := by positivity
    nlinarith
  have hd₂_pos : 0 < 1 + 10 * Real.pi * Real.cos s ^ 2 + Real.pi / 10 * Real.sin s ^ 2 := by
    linarith
  have hv₂_nn : 0 ≤ scallopIdealVel 10 1 (10 * Real.pi) (Real.pi / 10) s := by
    rw [scallopIdealVel_eq_div]
    exact div_nonneg (by nlinarith) hd₂_pos.le
  have hv₂_hi : scallopIdealVel 10 1 (10 * Real.pi) (Real.pi / 10) s ≤ Real.sin s := by
    rw [scallopIdealVel_eq_div, div_le_iff₀ hd₂_pos]
    have hcoef : 10 * (1 + Real.pi / 10) ≤
        1 + 10 * Real.pi * Real.cos s ^ 2 + Real.pi / 10 * Real.sin s ^ 2 := by linarith
    nlinarith
  exact ⟨by linarith, by linarith⟩

private lemma benchmark_zero_disp_eq_integral :
    scallopOneSwitchDisp 10 1 2 1 (10 * Real.pi) (Real.pi / 10) (Real.pi / 6) 0 =
      ∫ s in (0 : ℝ)..(Real.pi / 6),
        (scallopViscousVel 10 1 2 s - scallopIdealVel 10 1 (10 * Real.pi) (Real.pi / 10) s) := by
  rw [scallopOneSwitchDisp_eq_integral_sub 10 (by norm_num) (by norm_num) (by norm_num)
      (by positivity) (by positivity) (Real.pi / 6) 0,
    intervalIntegral.integral_symm, ← intervalIntegral.integral_neg]
  congr 1; ext s; ring

private lemma benchmark_velDiff_intervalIntegrable :
    IntervalIntegrable
      (fun s ↦ scallopViscousVel 10 1 2 s - scallopIdealVel 10 1 (10 * Real.pi) (Real.pi / 10) s)
      volume 0 (Real.pi / 6) := by
  have hc₁ := continuous_scallopViscousVel 10 (ξ := 1) (η := 2) (by norm_num) (by norm_num)
  have hc₂ := continuous_scallopIdealVel 10 (m := 1) (m₁₁ := 10 * Real.pi) (m₂₂ := Real.pi / 10)
    (by norm_num) (by positivity) (by positivity)
  exact (hc₁.sub hc₂).intervalIntegrable 0 (Real.pi / 6)

/-- **Benchmark single-stroke displacement upper bound.** For the benchmark swimmer parameters
`a = 10`, `ξ = 1`, `η = 2`, `m = 1`, `m₁₁ = 10 * π`, `m₂₂ = π / 10`, `θ₀ = π / 6`, every
switching angle `θ₁ ∈ [0, π / 2]` yields one-switching net displacement strictly less than `10`;
hence reaching `Δx = 10` on `(0, π / 2)` requires multiple switchings. -/
theorem scallopOneSwitchDisp_benchmark_lt_ten {θ₁ : ℝ} (hθ₁ : θ₁ ∈ Icc 0 (Real.pi / 2)) :
    scallopOneSwitchDisp 10 1 2 1 (10 * Real.pi) (Real.pi / 10) (Real.pi / 6) θ₁ < 10 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hanti := strictAntiOn_scallopOneSwitchDisp_Icc (a := 10) (ξ := 1) (η := 2) (m := 1)
    (m₁₁ := 10 * Real.pi) (m₂₂ := Real.pi / 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by positivity) (by positivity)
    (by linarith) (Real.pi / 6)
  have hle_zero : scallopOneSwitchDisp 10 1 2 1 (10 * Real.pi) (Real.pi / 10) (Real.pi / 6) θ₁ ≤
      scallopOneSwitchDisp 10 1 2 1 (10 * Real.pi) (Real.pi / 10) (Real.pi / 6) 0 :=
    hanti.antitoneOn ⟨le_rfl, by positivity⟩ hθ₁ hθ₁.1
  have hzero_eq := benchmark_zero_disp_eq_integral
  have hsin_int : IntervalIntegrable (fun s ↦ 20 * Real.sin s) volume 0 (Real.pi / 6) :=
    (continuous_const.mul Real.continuous_sin).intervalIntegrable 0 (Real.pi / 6)
  have hint_le : (∫ s in (0 : ℝ)..(Real.pi / 6),
      (scallopViscousVel 10 1 2 s - scallopIdealVel 10 1 (10 * Real.pi) (Real.pi / 10) s)) ≤
      ∫ s in (0 : ℝ)..(Real.pi / 6), 20 * Real.sin s :=
    intervalIntegral.integral_mono_on (by positivity) benchmark_velDiff_intervalIntegrable hsin_int
      fun s hs ↦ (benchmark_velDiff_bounds hs).2
  have hsin_eval : (∫ s in (0 : ℝ)..(Real.pi / 6), 20 * Real.sin s) =
      20 * (1 - Real.sqrt 3 / 2) := by
    rw [intervalIntegral.integral_const_mul, integral_sin, Real.cos_zero, Real.cos_pi_div_six]
  have hsqrt3 : (1 : ℝ) < Real.sqrt 3 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

/-- **Benchmark maximum single-stroke displacement lower bound.** At `θ₁ = 0`, the benchmark
swimmer achieves net forward displacement strictly exceeding `2` (`2 < F₂(0) - F₁(0)`). -/
theorem two_lt_scallopOneSwitchDisp_benchmark_zero :
    2 < scallopOneSwitchDisp 10 1 2 1 (10 * Real.pi) (Real.pi / 10) (Real.pi / 6) 0 := by
  have hzero_eq := benchmark_zero_disp_eq_integral
  have hsin_int : IntervalIntegrable (fun s ↦ 15 * Real.sin s) volume 0 (Real.pi / 6) :=
    (continuous_const.mul Real.continuous_sin).intervalIntegrable 0 (Real.pi / 6)
  have hint_ge : (∫ s in (0 : ℝ)..(Real.pi / 6), 15 * Real.sin s) ≤
      ∫ s in (0 : ℝ)..(Real.pi / 6),
        (scallopViscousVel 10 1 2 s - scallopIdealVel 10 1 (10 * Real.pi) (Real.pi / 10) s) :=
    intervalIntegral.integral_mono_on (by positivity) hsin_int benchmark_velDiff_intervalIntegrable
      fun s hs ↦ (benchmark_velDiff_bounds hs).1
  have hsin_eval : (∫ s in (0 : ℝ)..(Real.pi / 6), 15 * Real.sin s) =
      15 * (1 - Real.sqrt 3 / 2) := by
    rw [intervalIntegral.integral_const_mul, integral_sin, Real.cos_zero, Real.cos_pi_div_six]
  have hsqrt_bound : 15 * Real.sqrt 3 < 26 := by
    have hsq : (15 * Real.sqrt 3) ^ 2 < 26 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    nlinarith [Real.sqrt_nonneg 3]
  linarith

/-- **Benchmark `n`-switching uniform-partition reachability for `Δx = 10`.** For every `n ≥ 5`,
there exists a unique switching angle `θ₁ ∈ (0, π / 2)` at which each stroke of the benchmark
swimmer realizes `10 / n`, so `n` identical strokes achieve total displacement `Δx = 10`. -/
theorem existsUnique_uniformPartition_benchmark_ten {n : ℕ} (hn : 5 ≤ n) :
    ∃! θ₁, θ₁ ∈ Ioo 0 (Real.pi / 2) ∧
      (n : ℝ) * scallopOneSwitchDisp 10 1 2 1 (10 * Real.pi) (Real.pi / 10) (Real.pi / 6) θ₁ =
        10 := by
  have hn_pos : 0 < n := by omega
  have hn_cast : (5 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  refine existsUnique_uniformPartition_switchAngle (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by positivity) (by positivity) (by linarith [Real.pi_pos])
    (Real.pi / 6) hn_pos ⟨?_, ?_⟩
  · exact scallopOneSwitchDisp_benchmark_pi_div_two_neg.trans (by positivity)
  · calc
      10 / (n : ℝ) ≤ 10 / 5 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hn_cast
      _ = 2 := by norm_num
      _ < scallopOneSwitchDisp 10 1 2 1 (10 * Real.pi) (Real.pi / 10) (Real.pi / 6) 0 :=
        two_lt_scallopOneSwitchDisp_benchmark_zero

/-- Specialization of `Papers.«arxiv-1903.00557».existsUnique_uniformPartition_benchmark_ten` to `n
= 30` strokes,
matching the numerical benchmark stroke count. -/
theorem existsUnique_uniformPartition_benchmark_thirty :
    ∃! θ₁, θ₁ ∈ Ioo 0 (Real.pi / 2) ∧
      (30 : ℝ) * scallopOneSwitchDisp 10 1 2 1 (10 * Real.pi) (Real.pi / 10) (Real.pi / 6) θ₁ =
        10 :=
  existsUnique_uniformPartition_benchmark_ten (by decide)

/-- **Explicit single-switching admissibility witness on the benchmark swimmer.** On the benchmark
swimmer (`a = 10`, `ξ = 1`, `η = 2`, `m = 1`, `m₁₁ = 10 * π`, `m₂₂ = π / 10`, `θ₀ = π / 6`,
`ε = 1`) with reachable single-stroke target displacement `Δx = 1`, there exists an explicit smooth
`1`-switching trajectory satisfying `Papers.«arxiv-1903.00557».isScallopMultiSwitchAdm`, so all
hypotheses of
`Papers.«arxiv-1903.00557».sInf_multiSwitchCost_le_sInf_singleSwitchCost_add_one` hold
simultaneously. -/
theorem exists_isScallopMultiSwitchAdm_benchmark_one :
    ∃ (θ u : ℝ → ℝ) (T : ℝ),
      isScallopMultiSwitchAdm 10 1 2 1 (10 * Real.pi) (Real.pi / 10) 1 (Real.pi / 6) 1 1
        (fun _ ↦ θ) (fun _ ↦ u) (fun _ ↦ T) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hmem : (1 : ℝ) ∈ Ioo
      (scallopOneSwitchDisp 10 1 2 1 (10 * Real.pi) (Real.pi / 10) (Real.pi / 6) (Real.pi / 2))
      (scallopOneSwitchDisp 10 1 2 1 (10 * Real.pi) (Real.pi / 10) (Real.pi / 6) 0) :=
    ⟨scallopOneSwitchDisp_benchmark_pi_div_two_neg.trans (by norm_num),
      (by norm_num : (1 : ℝ) < 2).trans two_lt_scallopOneSwitchDisp_benchmark_zero⟩
  obtain ⟨⟨θ₁, ⟨hθ₁, hdisp⟩, _⟩, hsign⟩ := existsUnique_scallopOneSwitchDisp_eq_and_sign
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by positivity) (by positivity)
    ⟨by positivity, by linarith⟩ (by linarith) hmem
  have hlt : θ₁ < Real.pi / 6 := ((hsign θ₁ hθ₁ hdisp).1).mp (by norm_num)
  let Δθ : ℝ := Real.pi / 6 - θ₁
  have hΔθ_pos : 0 < Δθ := sub_pos.mpr hlt
  have hΔθ_le : Δθ ≤ 1 := by dsimp [Δθ]; linarith [hθ₁.1]
  let u : ℝ → ℝ := fun s ↦ -Δθ * Real.cos s
  let θ : ℝ → ℝ := fun s ↦ Real.pi / 6 - Δθ * Real.sin s
  have hu_int : IntervalIntegrable u volume 0 Real.pi :=
    (continuous_const.mul Real.continuous_cos).intervalIntegrable 0 Real.pi
  have hθ_int : ∀ s : ℝ, θ s = Real.pi / 6 + ∫ r in (0 : ℝ)..s, u r := fun s ↦ by
    dsimp [θ, u]
    rw [intervalIntegral.integral_const_mul, integral_cos, Real.sin_zero, sub_zero]
    ring
  have hθ_t₁ : θ (Real.pi / 2) = θ₁ := by
    dsimp [θ, Δθ]; rw [Real.sin_pi_div_two]; ring
  have hθ_T : θ Real.pi = Real.pi / 6 := by
    dsimp [θ]; rw [Real.sin_pi]; ring
  refine ⟨θ, u, Real.pi, fun _ ↦ Real.pi / 2, fun _ ↦ ⟨by positivity, by linarith, hu_int,
    fun s _ ↦ ?_, fun s _ ↦ hθ_int s, ?_, hθ_T⟩, ?_⟩
  · dsimp [u]
    rw [abs_mul, abs_neg, abs_of_pos hΔθ_pos]
    exact (mul_le_of_le_one_right hΔθ_pos.le (Real.abs_cos_le_one s)).trans hΔθ_le
  · simpa only [hθ_t₁] using hθ₁
  · change ∑ _i : Fin 1,
        ((∫ s in (0 : ℝ)..(Real.pi / 2),
            scallopIdealVel 10 1 (10 * Real.pi) (Real.pi / 10) (θ s) * u s) +
          (∫ s in (Real.pi / 2)..Real.pi, scallopViscousVel 10 1 2 (θ s) * u s)) = 1
    rw [Fin.sum_univ_one]
    exact (scallopOneSwitchDisp_eq_add_integrals 10 (by norm_num) (by norm_num) (by norm_num)
      (by positivity) (by positivity) (by positivity) (by linarith) hu_int
      (fun s _ ↦ hθ_int s) hθ_t₁ hθ_T).trans hdisp

end Papers.arxiv_1903_00557
