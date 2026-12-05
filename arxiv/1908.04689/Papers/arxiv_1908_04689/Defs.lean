module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhaohui Yang, Cunhua Pan, Jiancao Hou,
   Mohammad Shikh-Bahaei, "Efficient Resource Allocation for Mobile-Edge Computing Networks with
   NOMA: Completion Time and Energy Minimization", arXiv:1908.04689 (v1),
   https://arxiv.org/abs/1908.04689. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# System Model and Optimization Formulations for NOMA-Enabled Mobile-Edge Computing

This module defines the multi-group uplink non-orthogonal multiple access (NOMA) mobile-edge
computing (MEC) system model, energy and latency expressions, and optimization problem formulations
studied in `arXiv:1908.04689v1` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1908_04689.MECNetwork`: physical parameters of the multi-group NOMA-MEC network.
- `Papers.arxiv_1908_04689.MECNetwork.IsValid`: standing physical positivity, sorted within-group
  channel gains, and tradeoff-weight bounds.
- `Papers.arxiv_1908_04689.localEnergy`, `Papers.arxiv_1908_04689.localTime`,
  `Papers.arxiv_1908_04689.shannonRate`, `Papers.arxiv_1908_04689.dataRate`,
  `Papers.arxiv_1908_04689.offloadEnergy`, `Papers.arxiv_1908_04689.offloadTime`: local computing,
  NOMA-TDMA transmission, and edge offloading quantities.
- `Papers.arxiv_1908_04689.OriginalPoint`, `Papers.arxiv_1908_04689.IsOriginalFeasible`,
  `Papers.arxiv_1908_04689.originalObjective`: original resource allocation problem.
- `Papers.arxiv_1908_04689.TransformedPoint`, `Papers.arxiv_1908_04689.IsTransformedFeasible`,
  `Papers.arxiv_1908_04689.transformedObjective`: transformed problem with `τ_i = x_i * t_i` and
  successive interference cancellation (SIC) sum-rate constraints.
- `Papers.arxiv_1908_04689.IsSubproblemTauFTFeasible`,
  `Papers.arxiv_1908_04689.IsSubproblemDXPFeasible`: alternating block subproblems.
- `Papers.arxiv_1908_04689.IsTimeFeasibleTP`, `Papers.arxiv_1908_04689.IsTimeFeasibleXF`,
  `Papers.arxiv_1908_04689.bisectionStep`: completion-time minimization feasibility sets, NOMA
  power demand map, and bisection bracket update.
- `Papers.arxiv_1908_04689.InfiniteCloudPoint`,
  `Papers.arxiv_1908_04689.IsInfiniteCloudFeasible`,
  `Papers.arxiv_1908_04689.infiniteCloudObjective`: infinite edge cloud capacity convex
  formulation.

## Source correspondence

- `NOMA_MEC_long_arxiv.tex` (`arXiv:1908.04689v1`), Section II (Eqs. (1)–(9), Problem (10)),
  Section III-A (Problems (11), (13), (17)), Section III-B (Eq. (18), Sets (19)–(20),
  Eqs. (21)–(22), Algorithm 2), and Section III-C (Problem (25)).
- See `README.md` (`## Formalization Notes`) for index-limit and pseudocode notes.
-/

public section

namespace Papers.arxiv_1908_04689

open Finset

/-! ### Multi-group NOMA-MEC network parameters -/

/-- Physical parameters of an uplink NOMA-enabled mobile-edge computing network with `N` TDMA
groups and `M i` NOMA users in group `i`. -/
@[ext]
structure MECNetwork (N : ℕ) (M : Fin N → ℕ) where
  /-- Input task data size `R_{ij}` (in bits) of user `j` in group `i`. -/
  inputBits : ∀ i : Fin N, Fin (M i) → ℝ
  /-- Required CPU cycles per bit `C_{ij}` at user `j` in group `i`. -/
  cyclesPerBit : ∀ i : Fin N, Fin (M i) → ℝ
  /-- Local energy consumption per CPU cycle `Q_{ij}` at user `j` in group `i`. -/
  energyPerCycle : ∀ i : Fin N, Fin (M i) → ℝ
  /-- Local CPU computation capacity `F_{ij}` (cycles/s) of user `j` in group `i`. -/
  localCap : ∀ i : Fin N, Fin (M i) → ℝ
  /-- System bandwidth `B` (Hz). -/
  bandwidth : ℝ
  /-- Additive white Gaussian noise power spectral density `σ²` (W/Hz). -/
  noisePSD : ℝ
  /-- Uplink channel gain `h_{ij}` between user `j` in group `i` and the base station. -/
  channelGain : ∀ i : Fin N, Fin (M i) → ℝ
  /-- Edge cloud total CPU computation capacity `F` (cycles/s). -/
  cloudCap : ℝ
  /-- Maximal uplink transmission power `P_{ij}` (W) of user `j` in group `i`. -/
  maxPower : ∀ i : Fin N, Fin (M i) → ℝ
  /-- Weight parameter `ω ∈ [0, 1]` trading off completion time against total energy. -/
  omega : ℝ

/-- Standing physical validity conditions on an `MECNetwork`: positive bandwidth, noise density,
channel gains, CPU cycles per bit, local and cloud capacities, nonnegative input sizes, local
energy per cycle, and power budgets, within-group sorted channel gains `h_{i1} ≥ ⋯ ≥ h_{i,M_i}`,
and tradeoff weight `ω ∈ [0, 1]`. -/
structure MECNetwork.IsValid {N : ℕ} {M : Fin N → ℕ} (net : MECNetwork N M) : Prop where
  /-- System bandwidth `B > 0`. -/
  bandwidth_pos : 0 < net.bandwidth
  /-- Noise power spectral density `σ² > 0`. -/
  noisePSD_pos : 0 < net.noisePSD
  /-- Every user requires positive CPU cycles per bit `C_{ij} > 0`. -/
  cyclesPerBit_pos : ∀ (i : Fin N) (j : Fin (M i)), 0 < net.cyclesPerBit i j
  /-- Every user has positive local CPU capacity `F_{ij} > 0`. -/
  localCap_pos : ∀ (i : Fin N) (j : Fin (M i)), 0 < net.localCap i j
  /-- Edge cloud capacity is positive `F > 0`. -/
  cloudCap_pos : 0 < net.cloudCap
  /-- Uplink channel gains are positive `h_{ij} > 0`. -/
  channelGain_pos : ∀ (i : Fin N) (j : Fin (M i)), 0 < net.channelGain i j
  /-- Within each group `i`, users are ordered from strongest to weakest channel gain:
  `j ≤ l → h_{il} ≤ h_{ij}`. -/
  channelGain_antitone : ∀ i : Fin N, Antitone (net.channelGain i)
  /-- Input data sizes are nonnegative `R_{ij} ≥ 0`. -/
  inputBits_nonneg : ∀ (i : Fin N) (j : Fin (M i)), 0 ≤ net.inputBits i j
  /-- Local energy per CPU cycle is nonnegative `Q_{ij} ≥ 0`. -/
  energyPerCycle_nonneg : ∀ (i : Fin N) (j : Fin (M i)), 0 ≤ net.energyPerCycle i j
  /-- Maximal transmit power budgets are nonnegative `P_{ij} ≥ 0`. -/
  maxPower_nonneg : ∀ (i : Fin N) (j : Fin (M i)), 0 ≤ net.maxPower i j
  /-- Tradeoff weight satisfies `0 ≤ ω`. -/
  omega_nonneg : 0 ≤ net.omega
  /-- Tradeoff weight satisfies `ω ≤ 1`. -/
  omega_le_one : net.omega ≤ 1

/-- Thermal noise power `σ² B` across the network bandwidth. -/
def MECNetwork.noisePower {N : ℕ} {M : Fin N → ℕ} (net : MECNetwork N M) : ℝ :=
  net.noisePSD * net.bandwidth

theorem MECNetwork.noisePower_def {N : ℕ} {M : Fin N → ℕ} (net : MECNetwork N M) :
    net.noisePower = net.noisePSD * net.bandwidth := by rfl

@[simp, grind =]
theorem MECNetwork.noisePower_eq {N : ℕ} {M : Fin N → ℕ} (net : MECNetwork N M) :
    net.noisePower = net.noisePSD * net.bandwidth := by rfl

/-- Under `net.IsValid`, the total noise power `σ² B` is strictly positive. -/
theorem MECNetwork.IsValid.noisePower_pos {N : ℕ} {M : Fin N → ℕ} {net : MECNetwork N M}
    (h : net.IsValid) : 0 < net.noisePower := by
  rw [MECNetwork.noisePower_eq]
  exact mul_pos h.noisePSD_pos h.bandwidth_pos

/-! ### Local computing, NOMA-TDMA transmission, and offloading quantities -/

/-- Local computation energy `E_{ij}^{\mathrm{Loc}} = C_{ij} Q_{ij} (R_{ij} - d_{ij})` at user `j`
in group `i`. -/
def localEnergy {N : ℕ} {M : Fin N → ℕ} (net : MECNetwork N M)
    (d : ∀ i : Fin N, Fin (M i) → ℝ) (i : Fin N) (j : Fin (M i)) : ℝ :=
  net.cyclesPerBit i j * net.energyPerCycle i j * (net.inputBits i j - d i j)

theorem localEnergy_def {N : ℕ} {M : Fin N → ℕ} (net : MECNetwork N M)
    (d : ∀ i : Fin N, Fin (M i) → ℝ) :
    localEnergy net d =
      fun i j ↦ net.cyclesPerBit i j * net.energyPerCycle i j * (net.inputBits i j - d i j) := by
  rfl

@[simp, grind =]
theorem localEnergy_apply {N : ℕ} {M : Fin N → ℕ} (net : MECNetwork N M)
    (d : ∀ i : Fin N, Fin (M i) → ℝ) (i : Fin N) (j : Fin (M i)) :
    localEnergy net d i j =
      net.cyclesPerBit i j * net.energyPerCycle i j * (net.inputBits i j - d i j) := by rfl

/-- Local processing latency `T_{ij}^{\mathrm{Loc}} = C_{ij} (R_{ij} - d_{ij}) / F_{ij}` at user `j`
in group `i`. -/
noncomputable def localTime {N : ℕ} {M : Fin N → ℕ} (net : MECNetwork N M)
    (d : ∀ i : Fin N, Fin (M i) → ℝ) (i : Fin N) (j : Fin (M i)) : ℝ :=
  net.cyclesPerBit i j * (net.inputBits i j - d i j) / net.localCap i j

theorem localTime_def {N : ℕ} {M : Fin N → ℕ} (net : MECNetwork N M)
    (d : ∀ i : Fin N, Fin (M i) → ℝ) :
    localTime net d =
      fun i j ↦ net.cyclesPerBit i j * (net.inputBits i j - d i j) / net.localCap i j := by rfl

@[simp, grind =]
theorem localTime_apply {N : ℕ} {M : Fin N → ℕ} (net : MECNetwork N M)
    (d : ∀ i : Fin N, Fin (M i) → ℝ) (i : Fin N) (j : Fin (M i)) :
    localTime net d i j =
      net.cyclesPerBit i j * (net.inputBits i j - d i j) / net.localCap i j := by rfl

/-- Tail interference `∑_{l > j} p_{il} h_{il}` experienced by user `j` in group `i` after SIC
cancels stronger users `l < j`. -/
def tailInterference {N : ℕ} {M : Fin N → ℕ} (net : MECNetwork N M)
    (p : ∀ i : Fin N, Fin (M i) → ℝ) (i : Fin N) (j : Fin (M i)) : ℝ :=
  ∑ l ∈ univ.filter (j < ·), p i l * net.channelGain i l

theorem tailInterference_def {N : ℕ} {M : Fin N → ℕ} (net : MECNetwork N M)
    (p : ∀ i : Fin N, Fin (M i) → ℝ) :
    tailInterference net p =
      fun i j ↦ ∑ l ∈ univ.filter (j < ·), p i l * net.channelGain i l := by rfl

@[simp, grind =]
theorem tailInterference_apply {N : ℕ} {M : Fin N → ℕ} (net : MECNetwork N M)
    (p : ∀ i : Fin N, Fin (M i) → ℝ) (i : Fin N) (j : Fin (M i)) :
    tailInterference net p i j =
      ∑ l ∈ univ.filter (j < ·), p i l * net.channelGain i l := by rfl

/-- Tail received power `∑_{l ≥ j} p_{il} h_{il}` of users `j, …, M_i` in group `i`. -/
def tailSignalPower {N : ℕ} {M : Fin N → ℕ} (net : MECNetwork N M)
    (p : ∀ i : Fin N, Fin (M i) → ℝ) (i : Fin N) (j : Fin (M i)) : ℝ :=
  ∑ l ∈ univ.filter (j ≤ ·), p i l * net.channelGain i l

theorem tailSignalPower_def {N : ℕ} {M : Fin N → ℕ} (net : MECNetwork N M)
    (p : ∀ i : Fin N, Fin (M i) → ℝ) :
    tailSignalPower net p =
      fun i j ↦ ∑ l ∈ univ.filter (j ≤ ·), p i l * net.channelGain i l := by rfl

@[simp, grind =]
theorem tailSignalPower_apply {N : ℕ} {M : Fin N → ℕ} (net : MECNetwork N M)
    (p : ∀ i : Fin N, Fin (M i) → ℝ) (i : Fin N) (j : Fin (M i)) :
    tailSignalPower net p i j =
      ∑ l ∈ univ.filter (j ≤ ·), p i l * net.channelGain i l := by rfl

/-- Tail offloaded data `∑_{l ≥ j} d_{il}` of users `j, …, M_i` in group `i`. -/
def tailData {N : ℕ} {M : Fin N → ℕ}
    (d : ∀ i : Fin N, Fin (M i) → ℝ) (i : Fin N) (j : Fin (M i)) : ℝ :=
  ∑ l ∈ univ.filter (j ≤ ·), d i l

theorem tailData_def {N : ℕ} {M : Fin N → ℕ} (d : ∀ i : Fin N, Fin (M i) → ℝ) :
    tailData d = fun i j ↦ ∑ l ∈ univ.filter (j ≤ ·), d i l := by rfl

@[simp, grind =]
theorem tailData_apply {N : ℕ} {M : Fin N → ℕ}
    (d : ∀ i : Fin N, Fin (M i) → ℝ) (i : Fin N) (j : Fin (M i)) :
    tailData d i j = ∑ l ∈ univ.filter (j ≤ ·), d i l := by rfl

/-- Within-group NOMA Shannon rate
`\bar r_{ij} = B \log_2(1 + p_{ij} h_{ij} / (σ² B + ∑_{l > j} p_{il} h_{il}))` of user `j` in
group `i` under SIC decoding order `1, …, M_i`. -/
noncomputable def shannonRate {N : ℕ} {M : Fin N → ℕ} (net : MECNetwork N M)
    (p : ∀ i : Fin N, Fin (M i) → ℝ) (i : Fin N) (j : Fin (M i)) : ℝ :=
  net.bandwidth * Real.logb 2
    (1 + p i j * net.channelGain i j / (net.noisePower + tailInterference net p i j))

theorem shannonRate_def {N : ℕ} {M : Fin N → ℕ} (net : MECNetwork N M)
    (p : ∀ i : Fin N, Fin (M i) → ℝ) :
    shannonRate net p = fun i j ↦ net.bandwidth * Real.logb 2
      (1 + p i j * net.channelGain i j / (net.noisePower + tailInterference net p i j)) := by rfl

@[simp, grind =]
theorem shannonRate_apply {N : ℕ} {M : Fin N → ℕ} (net : MECNetwork N M)
    (p : ∀ i : Fin N, Fin (M i) → ℝ) (i : Fin N) (j : Fin (M i)) :
    shannonRate net p i j = net.bandwidth * Real.logb 2
      (1 + p i j * net.channelGain i j / (net.noisePower + tailInterference net p i j)) := by rfl

/-- Effective TDMA-NOMA data rate `r_{ij} = x_i \bar r_{ij}` of user `j` in group `i`. -/
noncomputable def dataRate {N : ℕ} {M : Fin N → ℕ} (net : MECNetwork N M)
    (x : Fin N → ℝ) (p : ∀ i : Fin N, Fin (M i) → ℝ) (i : Fin N) (j : Fin (M i)) : ℝ :=
  x i * shannonRate net p i j

theorem dataRate_def {N : ℕ} {M : Fin N → ℕ} (net : MECNetwork N M)
    (x : Fin N → ℝ) (p : ∀ i : Fin N, Fin (M i) → ℝ) :
    dataRate net x p = fun i j ↦ x i * shannonRate net p i j := by rfl

@[simp, grind =]
theorem dataRate_apply {N : ℕ} {M : Fin N → ℕ} (net : MECNetwork N M)
    (x : Fin N → ℝ) (p : ∀ i : Fin N, Fin (M i) → ℝ) (i : Fin N) (j : Fin (M i)) :
    dataRate net x p i j = x i * shannonRate net p i j := by rfl

/-- Uplink transmission energy `E_{ij}^{\mathrm{Off}} = p_{ij} x_i t_i` of user `j` in group `i`. -/
def offloadEnergy {N : ℕ} {M : Fin N → ℕ}
    (x t : Fin N → ℝ) (p : ∀ i : Fin N, Fin (M i) → ℝ) (i : Fin N) (j : Fin (M i)) : ℝ :=
  p i j * x i * t i

theorem offloadEnergy_def {N : ℕ} {M : Fin N → ℕ}
    (x t : Fin N → ℝ) (p : ∀ i : Fin N, Fin (M i) → ℝ) :
    offloadEnergy x t p = fun i j ↦ p i j * x i * t i := by rfl

@[simp, grind =]
theorem offloadEnergy_apply {N : ℕ} {M : Fin N → ℕ}
    (x t : Fin N → ℝ) (p : ∀ i : Fin N, Fin (M i) → ℝ) (i : Fin N) (j : Fin (M i)) :
    offloadEnergy x t p i j = p i j * x i * t i := by rfl

/-- Offloading completion time `T_{ij}^{\mathrm{Off}} = t_i + C_{ij} d_{ij} / f_{ij}` for user `j`
in group `i`. -/
noncomputable def offloadTime {N : ℕ} {M : Fin N → ℕ} (net : MECNetwork N M)
    (d f : ∀ i : Fin N, Fin (M i) → ℝ) (t : Fin N → ℝ) (i : Fin N) (j : Fin (M i)) : ℝ :=
  t i + net.cyclesPerBit i j * d i j / f i j

theorem offloadTime_def {N : ℕ} {M : Fin N → ℕ} (net : MECNetwork N M)
    (d f : ∀ i : Fin N, Fin (M i) → ℝ) (t : Fin N → ℝ) :
    offloadTime net d f t = fun i j ↦ t i + net.cyclesPerBit i j * d i j / f i j := by rfl

@[simp, grind =]
theorem offloadTime_apply {N : ℕ} {M : Fin N → ℕ} (net : MECNetwork N M)
    (d f : ∀ i : Fin N, Fin (M i) → ℝ) (t : Fin N → ℝ) (i : Fin N) (j : Fin (M i)) :
    offloadTime net d f t i j = t i + net.cyclesPerBit i j * d i j / f i j := by rfl

/-- SIC tail sum-rate capacity `B \log_2(1 + ∑_{l ≥ j} p_{il} h_{il} / (σ² B))` for users
`j, …, M_i` in group `i`. -/
noncomputable def tailSumRate {N : ℕ} {M : Fin N → ℕ} (net : MECNetwork N M)
    (p : ∀ i : Fin N, Fin (M i) → ℝ) (i : Fin N) (j : Fin (M i)) : ℝ :=
  net.bandwidth * Real.logb 2 (1 + tailSignalPower net p i j / net.noisePower)

theorem tailSumRate_def {N : ℕ} {M : Fin N → ℕ} (net : MECNetwork N M)
    (p : ∀ i : Fin N, Fin (M i) → ℝ) :
    tailSumRate net p = fun i j ↦
      net.bandwidth * Real.logb 2 (1 + tailSignalPower net p i j / net.noisePower) := by rfl

@[simp, grind =]
theorem tailSumRate_apply {N : ℕ} {M : Fin N → ℕ} (net : MECNetwork N M)
    (p : ∀ i : Fin N, Fin (M i) → ℝ) (i : Fin N) (j : Fin (M i)) :
    tailSumRate net p i j =
      net.bandwidth * Real.logb 2 (1 + tailSignalPower net p i j / net.noisePower) := by rfl

/-! ### Original and Transformed Resource Allocation Problems -/

/-- Decision tuple `(d, x, t, f, p, T)` for the original resource allocation problem. -/
@[ext]
structure OriginalPoint (N : ℕ) (M : Fin N → ℕ) where
  /-- Offloaded data bits `d_{ij}`. -/
  d : ∀ i : Fin N, Fin (M i) → ℝ
  /-- Group TDMA time-sharing fractions `x_i`. -/
  x : Fin N → ℝ
  /-- Group transmission durations `t_i`. -/
  t : Fin N → ℝ
  /-- Edge cloud CPU capacity allocations `f_{ij}`. -/
  f : ∀ i : Fin N, Fin (M i) → ℝ
  /-- User uplink transmission powers `p_{ij}`. -/
  p : ∀ i : Fin N, Fin (M i) → ℝ
  /-- Overall task completion time `T`. -/
  T : ℝ

/-- Objective function of the original resource allocation problem:
`ω T + (1 - ω) ∑_i ∑_j (p_{ij} x_i t_i + C_{ij} Q_{ij} (R_{ij} - d_{ij}))`. -/
def originalObjective {N : ℕ} {M : Fin N → ℕ} (net : MECNetwork N M)
    (pt : OriginalPoint N M) : ℝ :=
  net.omega * pt.T + (1 - net.omega) *
    ∑ i : Fin N, ∑ j : Fin (M i),
      (offloadEnergy pt.x pt.t pt.p i j + localEnergy net pt.d i j)

theorem originalObjective_def {N : ℕ} {M : Fin N → ℕ} (net : MECNetwork N M)
    (pt : OriginalPoint N M) :
    originalObjective net pt =
      net.omega * pt.T + (1 - net.omega) *
        ∑ i : Fin N, ∑ j : Fin (M i),
          (offloadEnergy pt.x pt.t pt.p i j + localEnergy net pt.d i j) := by rfl

@[simp, grind =]
theorem originalObjective_apply {N : ℕ} {M : Fin N → ℕ} (net : MECNetwork N M)
    (pt : OriginalPoint N M) :
    originalObjective net pt =
      net.omega * pt.T + (1 - net.omega) *
        ∑ i : Fin N, ∑ j : Fin (M i),
          (pt.p i j * pt.x i * pt.t i +
            net.cyclesPerBit i j * net.energyPerCycle i j * (net.inputBits i j - pt.d i j)) := by
  rfl

/-- Feasibility of `pt = (d, x, t, f, p, T)` for the original resource allocation problem.
Division in `C_{ij} d_{ij} / f_{ij}` is guarded by requiring `f_{ij} = 0 → d_{ij} = 0` so that zero
cloud allocation is allowed only when zero bits are offloaded, avoiding Lean's `x / 0 = 0` junk
value when `d_{ij} > 0`. -/
structure IsOriginalFeasible {N : ℕ} {M : Fin N → ℕ} (net : MECNetwork N M)
    (pt : OriginalPoint N M) : Prop where
  /-- Local execution latency bound `C_{ij} (R_{ij} - d_{ij}) / F_{ij} ≤ T`. -/
  local_latency : ∀ (i : Fin N) (j : Fin (M i)), localTime net pt.d i j ≤ pt.T
  /-- Offloading latency bound `t_i + C_{ij} d_{ij} / f_{ij} ≤ T`. -/
  offload_latency : ∀ (i : Fin N) (j : Fin (M i)), offloadTime net pt.d pt.f pt.t i j ≤ pt.T
  /-- Guard against `d_{ij} / 0 = 0`: positive offloaded data requires positive cloud CPU. -/
  cloud_zero_guard : ∀ (i : Fin N) (j : Fin (M i)), pt.f i j = 0 → pt.d i j = 0
  /-- Uploaded data equality `B x_i t_i \log_2(1 + SINR_{ij}) = d_{ij}`. -/
  rate_eq : ∀ (i : Fin N) (j : Fin (M i)), pt.t i * dataRate net pt.x pt.p i j = pt.d i j
  /-- TDMA time-sharing normalization `∑_i x_i = 1`. -/
  sum_x : ∑ i : Fin N, pt.x i = 1
  /-- Edge cloud CPU capacity budget `∑_i ∑_j f_{ij} ≤ F`. -/
  sum_f_le : ∑ i : Fin N, ∑ j : Fin (M i), pt.f i j ≤ net.cloudCap
  /-- Power nonnegativity `0 ≤ p_{ij}`. -/
  p_nonneg : ∀ (i : Fin N) (j : Fin (M i)), 0 ≤ pt.p i j
  /-- Maximal transmit power cap `p_{ij} ≤ P_{ij}`. -/
  p_le_max : ∀ (i : Fin N) (j : Fin (M i)), pt.p i j ≤ net.maxPower i j
  /-- Offloaded data nonnegativity `0 ≤ d_{ij}`. -/
  d_nonneg : ∀ (i : Fin N) (j : Fin (M i)), 0 ≤ pt.d i j
  /-- Offloaded data upper bound `d_{ij} ≤ R_{ij}`. -/
  d_le_input : ∀ (i : Fin N) (j : Fin (M i)), pt.d i j ≤ net.inputBits i j
  /-- Time-sharing fraction nonnegativity `0 ≤ x_i`. -/
  x_nonneg : ∀ i : Fin N, 0 ≤ pt.x i
  /-- Transmission time nonnegativity `0 ≤ t_i`. -/
  t_nonneg : ∀ i : Fin N, 0 ≤ pt.t i
  /-- Cloud CPU allocation nonnegativity `0 ≤ f_{ij}`. -/
  f_nonneg : ∀ (i : Fin N) (j : Fin (M i)), 0 ≤ pt.f i j

/-- Feasible set of the original resource allocation problem. -/
def originalFeasibleSet {N : ℕ} {M : Fin N → ℕ} (net : MECNetwork N M) :
    Set (OriginalPoint N M) :=
  {pt | IsOriginalFeasible net pt}

theorem originalFeasibleSet_def {N : ℕ} {M : Fin N → ℕ} (net : MECNetwork N M) :
    originalFeasibleSet net = {pt | IsOriginalFeasible net pt} := by rfl

@[simp, grind =]
theorem mem_originalFeasibleSet_iff {N : ℕ} {M : Fin N → ℕ} (net : MECNetwork N M)
    (pt : OriginalPoint N M) :
    pt ∈ originalFeasibleSet net ↔ IsOriginalFeasible net pt := by rfl

/-- Decision tuple `(d, x, τ, f, p, T)` for the transformed resource allocation problem with
effective transmission time `τ_i = x_i t_i`. -/
@[ext]
structure TransformedPoint (N : ℕ) (M : Fin N → ℕ) where
  /-- Offloaded data bits `d_{ij}`. -/
  d : ∀ i : Fin N, Fin (M i) → ℝ
  /-- Group TDMA time-sharing fractions `x_i`. -/
  x : Fin N → ℝ
  /-- Effective group transmission durations `τ_i`. -/
  tau : Fin N → ℝ
  /-- Edge cloud CPU capacity allocations `f_{ij}`. -/
  f : ∀ i : Fin N, Fin (M i) → ℝ
  /-- User uplink transmission powers `p_{ij}`. -/
  p : ∀ i : Fin N, Fin (M i) → ℝ
  /-- Overall task completion time `T`. -/
  T : ℝ

/-- Objective function of the transformed resource allocation problem:
`ω T + (1 - ω) ∑_i ∑_j (p_{ij} τ_i + C_{ij} Q_{ij} (R_{ij} - d_{ij}))`. -/
def transformedObjective {N : ℕ} {M : Fin N → ℕ} (net : MECNetwork N M)
    (pt : TransformedPoint N M) : ℝ :=
  net.omega * pt.T + (1 - net.omega) *
    ∑ i : Fin N, ∑ j : Fin (M i),
      (pt.p i j * pt.tau i + localEnergy net pt.d i j)

theorem transformedObjective_def {N : ℕ} {M : Fin N → ℕ} (net : MECNetwork N M)
    (pt : TransformedPoint N M) :
    transformedObjective net pt =
      net.omega * pt.T + (1 - net.omega) *
        ∑ i : Fin N, ∑ j : Fin (M i),
          (pt.p i j * pt.tau i + localEnergy net pt.d i j) := by rfl

@[simp, grind =]
theorem transformedObjective_apply {N : ℕ} {M : Fin N → ℕ} (net : MECNetwork N M)
    (pt : TransformedPoint N M) :
    transformedObjective net pt =
      net.omega * pt.T + (1 - net.omega) *
        ∑ i : Fin N, ∑ j : Fin (M i),
          (pt.p i j * pt.tau i +
            net.cyclesPerBit i j * net.energyPerCycle i j * (net.inputBits i j - pt.d i j)) := by
  rfl

/-- Feasibility of `pt = (d, x, τ, f, p, T)` for the transformed resource allocation problem with
relaxed SIC tail sum-rate inequalities `B τ_i \log_2(1 + ∑_{l ≥ j} p_{il} h_{il} / (σ² B)) ≥
∑_{l ≥ j} d_{il}`, guarded against `τ_i / 0` and `d_{ij} / 0` junk values. -/
structure IsTransformedFeasible {N : ℕ} {M : Fin N → ℕ} (net : MECNetwork N M)
    (pt : TransformedPoint N M) : Prop where
  /-- Local execution latency bound `C_{ij} (R_{ij} - d_{ij}) / F_{ij} ≤ T`. -/
  local_latency : ∀ (i : Fin N) (j : Fin (M i)), localTime net pt.d i j ≤ pt.T
  /-- Offloading latency bound `τ_i / x_i + C_{ij} d_{ij} / f_{ij} ≤ T`. -/
  offload_latency : ∀ (i : Fin N) (j : Fin (M i)),
    pt.tau i / pt.x i + net.cyclesPerBit i j * pt.d i j / pt.f i j ≤ pt.T
  /-- Guard against `τ_i / 0 = 0`: vanishing time-sharing `x_i = 0` forces `τ_i = 0`. -/
  time_zero_guard : ∀ i : Fin N, pt.x i = 0 → pt.tau i = 0
  /-- Guard against `d_{ij} / 0 = 0`: vanishing cloud CPU `f_{ij} = 0` forces `d_{ij} = 0`. -/
  cloud_zero_guard : ∀ (i : Fin N) (j : Fin (M i)), pt.f i j = 0 → pt.d i j = 0
  /-- Relaxed SIC tail sum-rate inequality
  `B τ_i \log_2(1 + ∑_{l ≥ j} p_{il} h_{il} / (σ² B)) ≥ ∑_{l ≥ j} d_{il}`. -/
  tail_rate_ge : ∀ (i : Fin N) (j : Fin (M i)),
    tailData pt.d i j ≤ pt.tau i * tailSumRate net pt.p i j
  /-- TDMA time-sharing normalization `∑_i x_i = 1`. -/
  sum_x : ∑ i : Fin N, pt.x i = 1
  /-- Edge cloud CPU capacity budget `∑_i ∑_j f_{ij} ≤ F`. -/
  sum_f_le : ∑ i : Fin N, ∑ j : Fin (M i), pt.f i j ≤ net.cloudCap
  /-- Power nonnegativity `0 ≤ p_{ij}`. -/
  p_nonneg : ∀ (i : Fin N) (j : Fin (M i)), 0 ≤ pt.p i j
  /-- Maximal transmit power cap `p_{ij} ≤ P_{ij}`. -/
  p_le_max : ∀ (i : Fin N) (j : Fin (M i)), pt.p i j ≤ net.maxPower i j
  /-- Offloaded data nonnegativity `0 ≤ d_{ij}`. -/
  d_nonneg : ∀ (i : Fin N) (j : Fin (M i)), 0 ≤ pt.d i j
  /-- Offloaded data upper bound `d_{ij} ≤ R_{ij}`. -/
  d_le_input : ∀ (i : Fin N) (j : Fin (M i)), pt.d i j ≤ net.inputBits i j
  /-- Time-sharing fraction nonnegativity `0 ≤ x_i`. -/
  x_nonneg : ∀ i : Fin N, 0 ≤ pt.x i
  /-- Effective transmission time nonnegativity `0 ≤ τ_i`. -/
  tau_nonneg : ∀ i : Fin N, 0 ≤ pt.tau i
  /-- Cloud CPU allocation nonnegativity `0 ≤ f_{ij}`. -/
  f_nonneg : ∀ (i : Fin N) (j : Fin (M i)), 0 ≤ pt.f i j

/-- Equality-constrained counterpart of `IsTransformedFeasible` with exact SIC tail sum-rate
equalities `B τ_i \log_2(1 + ∑_{l ≥ j} p_{il} h_{il} / (σ² B)) = ∑_{l ≥ j} d_{il}`. -/
def IsTransformedEqFeasible {N : ℕ} {M : Fin N → ℕ} (net : MECNetwork N M)
    (pt : TransformedPoint N M) : Prop :=
  IsTransformedFeasible net pt ∧
    ∀ (i : Fin N) (j : Fin (M i)), pt.tau i * tailSumRate net pt.p i j = tailData pt.d i j

theorem isTransformedEqFeasible_def {N : ℕ} {M : Fin N → ℕ} (net : MECNetwork N M)
    (pt : TransformedPoint N M) :
    IsTransformedEqFeasible net pt =
      (IsTransformedFeasible net pt ∧
        ∀ (i : Fin N) (j : Fin (M i)),
          pt.tau i * tailSumRate net pt.p i j = tailData pt.d i j) := by rfl

@[simp, grind =]
theorem isTransformedEqFeasible_iff {N : ℕ} {M : Fin N → ℕ} (net : MECNetwork N M)
    (pt : TransformedPoint N M) :
    IsTransformedEqFeasible net pt ↔
      IsTransformedFeasible net pt ∧
        ∀ (i : Fin N) (j : Fin (M i)),
          pt.tau i * tailSumRate net pt.p i j = tailData pt.d i j := by rfl

/-- Feasible set of the transformed resource allocation problem. -/
def transformedFeasibleSet {N : ℕ} {M : Fin N → ℕ} (net : MECNetwork N M) :
    Set (TransformedPoint N M) :=
  {pt | IsTransformedFeasible net pt}

theorem transformedFeasibleSet_def {N : ℕ} {M : Fin N → ℕ} (net : MECNetwork N M) :
    transformedFeasibleSet net = {pt | IsTransformedFeasible net pt} := by rfl

@[simp, grind =]
theorem mem_transformedFeasibleSet_iff {N : ℕ} {M : Fin N → ℕ} (net : MECNetwork N M)
    (pt : TransformedPoint N M) :
    pt ∈ transformedFeasibleSet net ↔ IsTransformedFeasible net pt := by rfl

/-! ### Alternating Optimization Subproblems -/

/-- Minimal group effective transmission time `T_i` with floor `0`:
`\max_{j} (∑_{l ≥ j} d_{il}) / (B \log_2(1 + ∑_{l ≥ j} p_{il} h_{il} / (σ² B)))`. -/
noncomputable def minGroupTau {N : ℕ} {M : Fin N → ℕ} (net : MECNetwork N M)
    (d p : ∀ i : Fin N, Fin (M i) → ℝ) (i : Fin N) : ℝ :=
  univ.fold max 0 (fun j : Fin (M i) ↦ tailData d i j / tailSumRate net p i j)

theorem minGroupTau_def {N : ℕ} {M : Fin N → ℕ} (net : MECNetwork N M)
    (d p : ∀ i : Fin N, Fin (M i) → ℝ) :
    minGroupTau net d p =
      fun i ↦ univ.fold max 0 (fun j : Fin (M i) ↦ tailData d i j / tailSumRate net p i j) := by
  rfl

@[simp, grind =]
theorem minGroupTau_apply {N : ℕ} {M : Fin N → ℕ} (net : MECNetwork N M)
    (d p : ∀ i : Fin N, Fin (M i) → ℝ) (i : Fin N) :
    minGroupTau net d p i =
      univ.fold max 0 (fun j : Fin (M i) ↦ tailData d i j / tailSumRate net p i j) := by rfl

/-- Maximal local execution time `\bar T = \max_{i, j} C_{ij} (R_{ij} - d_{ij}) / F_{ij}` with
floor `0`. -/
noncomputable def maxLocalLatency {N : ℕ} {M : Fin N → ℕ} (net : MECNetwork N M)
    (d : ∀ i : Fin N, Fin (M i) → ℝ) : ℝ :=
  univ.fold max 0 (fun i : Fin N ↦ univ.fold max 0 (fun j : Fin (M i) ↦ localTime net d i j))

theorem maxLocalLatency_def {N : ℕ} {M : Fin N → ℕ} (net : MECNetwork N M)
    (d : ∀ i : Fin N, Fin (M i) → ℝ) :
    maxLocalLatency net d =
      univ.fold max 0 (fun i : Fin N ↦
        univ.fold max 0 (fun j : Fin (M i) ↦ localTime net d i j)) := by rfl

/-- Objective `ω T + (1 - ω) ∑_i ∑_j p_{ij} τ_i` of the `(τ, f, T)` block subproblem at fixed
`(d, x, p)`. -/
def subproblemTauFTObjective {N : ℕ} {M : Fin N → ℕ} (net : MECNetwork N M)
    (p : ∀ i : Fin N, Fin (M i) → ℝ) (tau : Fin N → ℝ) (T : ℝ) : ℝ :=
  net.omega * T + (1 - net.omega) * ∑ i : Fin N, ∑ j : Fin (M i), p i j * tau i

theorem subproblemTauFTObjective_def {N : ℕ} {M : Fin N → ℕ} (net : MECNetwork N M)
    (p : ∀ i : Fin N, Fin (M i) → ℝ) :
    subproblemTauFTObjective net p =
      fun tau T ↦ net.omega * T + (1 - net.omega) * ∑ i : Fin N, ∑ j : Fin (M i), p i j * tau i :=
  by rfl

@[simp, grind =]
theorem subproblemTauFTObjective_apply {N : ℕ} {M : Fin N → ℕ} (net : MECNetwork N M)
    (p : ∀ i : Fin N, Fin (M i) → ℝ) (tau : Fin N → ℝ) (T : ℝ) :
    subproblemTauFTObjective net p tau T =
      net.omega * T + (1 - net.omega) * ∑ i : Fin N, ∑ j : Fin (M i), p i j * tau i := by rfl

/-- Feasibility of `(τ, f, T)` for the `(τ, f, T)` block subproblem at fixed `(d, x, p)`. -/
structure IsSubproblemTauFTFeasible {N : ℕ} {M : Fin N → ℕ} (net : MECNetwork N M)
    (d : ∀ i : Fin N, Fin (M i) → ℝ) (x : Fin N → ℝ) (p : ∀ i : Fin N, Fin (M i) → ℝ)
    (tau : Fin N → ℝ) (f : ∀ i : Fin N, Fin (M i) → ℝ) (T : ℝ) : Prop where
  /-- Offloading latency constraint `τ_i / x_i + C_{ij} d_{ij} / f_{ij} ≤ T`. -/
  offload_latency : ∀ (i : Fin N) (j : Fin (M i)),
    tau i / x i + net.cyclesPerBit i j * d i j / f i j ≤ T
  /-- Guard against `τ_i / 0 = 0`. -/
  time_zero_guard : ∀ i : Fin N, x i = 0 → tau i = 0
  /-- Guard against `d_{ij} / 0 = 0`. -/
  cloud_zero_guard : ∀ (i : Fin N) (j : Fin (M i)), f i j = 0 → d i j = 0
  /-- Edge cloud CPU budget `∑_i ∑_j f_{ij} ≤ F`. -/
  sum_f_le : ∑ i : Fin N, ∑ j : Fin (M i), f i j ≤ net.cloudCap
  /-- Minimal effective transmission time bound `T_i ≤ τ_i`. -/
  tau_ge : ∀ i : Fin N, minGroupTau net d p i ≤ tau i
  /-- Guard against `(tailData d i j) / 0 = 0` in `minGroupTau`. -/
  rate_zero_guard : ∀ (i : Fin N) (j : Fin (M i)),
    tailSumRate net p i j = 0 → tailData d i j = 0
  /-- Nonnegative cloud CPU allocation `0 ≤ f_{ij}`. -/
  f_nonneg : ∀ (i : Fin N) (j : Fin (M i)), 0 ≤ f i j
  /-- Minimal local completion time bound `\bar T ≤ T`. -/
  T_ge : maxLocalLatency net d ≤ T

/-- Minimal required offloaded data `D_{ij} = \max((C_{ij} R_{ij} - T F_{ij}) / C_{ij}, 0)` to meet
completion time `T` at user `(i, j)`. -/
noncomputable def minOffloadData {N : ℕ} {M : Fin N → ℕ} (net : MECNetwork N M)
    (T : ℝ) (i : Fin N) (j : Fin (M i)) : ℝ :=
  max ((net.cyclesPerBit i j * net.inputBits i j - T * net.localCap i j) / net.cyclesPerBit i j) 0

theorem minOffloadData_def {N : ℕ} {M : Fin N → ℕ} (net : MECNetwork N M) (T : ℝ) :
    minOffloadData net T = fun i j ↦
      max ((net.cyclesPerBit i j * net.inputBits i j - T * net.localCap i j) /
        net.cyclesPerBit i j) 0 := by rfl

@[simp, grind =]
theorem minOffloadData_apply {N : ℕ} {M : Fin N → ℕ} (net : MECNetwork N M)
    (T : ℝ) (i : Fin N) (j : Fin (M i)) :
    minOffloadData net T i j =
      max ((net.cyclesPerBit i j * net.inputBits i j - T * net.localCap i j) /
        net.cyclesPerBit i j) 0 := by rfl

/-- Total energy objective `∑_i ∑_j (p_{ij} τ_i + C_{ij} Q_{ij} (R_{ij} - d_{ij}))` of the
`(d, x, p)` block subproblem at fixed `(τ, f, T)`. -/
def subproblemDXPObjective {N : ℕ} {M : Fin N → ℕ} (net : MECNetwork N M)
    (tau : Fin N → ℝ) (d : ∀ i : Fin N, Fin (M i) → ℝ)
    (p : ∀ i : Fin N, Fin (M i) → ℝ) : ℝ :=
  ∑ i : Fin N, ∑ j : Fin (M i), (p i j * tau i + localEnergy net d i j)

theorem subproblemDXPObjective_def {N : ℕ} {M : Fin N → ℕ} (net : MECNetwork N M)
    (tau : Fin N → ℝ) :
    subproblemDXPObjective net tau =
      fun d p ↦ ∑ i : Fin N, ∑ j : Fin (M i), (p i j * tau i + localEnergy net d i j) := by rfl

@[simp, grind =]
theorem subproblemDXPObjective_apply {N : ℕ} {M : Fin N → ℕ} (net : MECNetwork N M)
    (tau : Fin N → ℝ) (d : ∀ i : Fin N, Fin (M i) → ℝ)
    (p : ∀ i : Fin N, Fin (M i) → ℝ) :
    subproblemDXPObjective net tau d p =
      ∑ i : Fin N, ∑ j : Fin (M i),
        (p i j * tau i +
          net.cyclesPerBit i j * net.energyPerCycle i j * (net.inputBits i j - d i j)) := by rfl

/-- Feasibility of `(d, x, p)` for the `(d, x, p)` block subproblem at fixed `(τ, f, T)`. -/
structure IsSubproblemDXPFeasible {N : ℕ} {M : Fin N → ℕ} (net : MECNetwork N M)
    (tau : Fin N → ℝ) (f : ∀ i : Fin N, Fin (M i) → ℝ) (T : ℝ)
    (d : ∀ i : Fin N, Fin (M i) → ℝ) (x : Fin N → ℝ)
    (p : ∀ i : Fin N, Fin (M i) → ℝ) : Prop where
  /-- Offloading latency constraint `τ_i / x_i + C_{ij} d_{ij} / f_{ij} ≤ T`. -/
  offload_latency : ∀ (i : Fin N) (j : Fin (M i)),
    tau i / x i + net.cyclesPerBit i j * d i j / f i j ≤ T
  /-- Guard against `τ_i / 0 = 0`. -/
  time_zero_guard : ∀ i : Fin N, x i = 0 → tau i = 0
  /-- Guard against `d_{ij} / 0 = 0`. -/
  cloud_zero_guard : ∀ (i : Fin N) (j : Fin (M i)), f i j = 0 → d i j = 0
  /-- SIC tail sum-rate inequality. -/
  tail_rate_ge : ∀ (i : Fin N) (j : Fin (M i)),
    tailData d i j ≤ tau i * tailSumRate net p i j
  /-- TDMA time-sharing normalization `∑_i x_i = 1`. -/
  sum_x : ∑ i : Fin N, x i = 1
  /-- Nonnegative power `0 ≤ p_{ij}`. -/
  p_nonneg : ∀ (i : Fin N) (j : Fin (M i)), 0 ≤ p i j
  /-- Maximal power cap `p_{ij} ≤ P_{ij}`. -/
  p_le_max : ∀ (i : Fin N) (j : Fin (M i)), p i j ≤ net.maxPower i j
  /-- Minimal offloaded data bound `D_{ij} ≤ d_{ij}`. -/
  d_ge_min : ∀ (i : Fin N) (j : Fin (M i)), minOffloadData net T i j ≤ d i j
  /-- Maximal offloaded data bound `d_{ij} ≤ R_{ij}`. -/
  d_le_input : ∀ (i : Fin N) (j : Fin (M i)), d i j ≤ net.inputBits i j
  /-- Time-sharing fraction nonnegativity `0 ≤ x_i`. -/
  x_nonneg : ∀ i : Fin N, 0 ≤ x i

/-! ### Completion Time Minimization (`ω = 1`) and Reduced Convex Feasibility -/

/-- Recursive NOMA power expression `p_{ij}` as a function of positive effective transmission time
`τ > 0` for fixed target offloaded bits `D`. -/
noncomputable def nomaRequiredPower {N : ℕ} {M : Fin N → ℕ} (net : MECNetwork N M)
    (D : ∀ i : Fin N, Fin (M i) → ℝ) (i : Fin N) (j : Fin (M i)) (tau : ℝ) : ℝ :=
  (1 / net.channelGain i j) *
    ((2 : ℝ) ^ (D i j / (net.bandwidth * tau)) - 1) *
    ((∑ l ∈ univ.filter (j < ·),
        (2 : ℝ) ^ ((∑ k ∈ univ.filter (fun k ↦ j < k ∧ k < l), D i k) / (net.bandwidth * tau)) *
          ((2 : ℝ) ^ (D i l / (net.bandwidth * tau)) - 1) * net.noisePower) +
      net.noisePower)

theorem nomaRequiredPower_def {N : ℕ} {M : Fin N → ℕ} (net : MECNetwork N M)
    (D : ∀ i : Fin N, Fin (M i) → ℝ) (i : Fin N) (j : Fin (M i)) :
    nomaRequiredPower net D i j = fun tau ↦
      (1 / net.channelGain i j) *
        ((2 : ℝ) ^ (D i j / (net.bandwidth * tau)) - 1) *
        ((∑ l ∈ univ.filter (j < ·),
            (2 : ℝ) ^ ((∑ k ∈ univ.filter (fun k ↦ j < k ∧ k < l), D i k) /
              (net.bandwidth * tau)) *
              ((2 : ℝ) ^ (D i l / (net.bandwidth * tau)) - 1) * net.noisePower) +
          net.noisePower) := by rfl

@[simp, grind =]
theorem nomaRequiredPower_apply {N : ℕ} {M : Fin N → ℕ} (net : MECNetwork N M)
    (D : ∀ i : Fin N, Fin (M i) → ℝ) (i : Fin N) (j : Fin (M i)) (tau : ℝ) :
    nomaRequiredPower net D i j tau =
      (1 / net.channelGain i j) *
        ((2 : ℝ) ^ (D i j / (net.bandwidth * tau)) - 1) *
        ((∑ l ∈ univ.filter (j < ·),
            (2 : ℝ) ^ ((∑ k ∈ univ.filter (fun k ↦ j < k ∧ k < l), D i k) /
              (net.bandwidth * tau)) *
              ((2 : ℝ) ^ (D i l / (net.bandwidth * tau)) - 1) * net.noisePower) +
          net.noisePower) := by rfl

/-- Feasibility of `(x, t, f, p)` for the fixed-`T` nonconvex completion-time feasibility set with
minimal offloaded bits `D_{ij} = minOffloadData net T i j`. -/
structure IsTimeFeasibleTP {N : ℕ} {M : Fin N → ℕ} (net : MECNetwork N M) (T : ℝ)
    (x t : Fin N → ℝ) (f p : ∀ i : Fin N, Fin (M i) → ℝ) : Prop where
  /-- Offloading latency bound `t_i + C_{ij} D_{ij} / f_{ij} ≤ T`. -/
  offload_latency : ∀ (i : Fin N) (j : Fin (M i)),
    t i + net.cyclesPerBit i j * minOffloadData net T i j / f i j ≤ T
  /-- Guard against `D_{ij} / 0 = 0`: vanishing `f_{ij} = 0` requires `D_{ij} = 0`. -/
  cloud_zero_guard : ∀ (i : Fin N) (j : Fin (M i)),
    f i j = 0 → minOffloadData net T i j = 0
  /-- Exact NOMA rate demand `B x_i t_i \log_2(1 + SINR_{ij}) = D_{ij}`. -/
  rate_eq : ∀ (i : Fin N) (j : Fin (M i)),
    t i * dataRate net x p i j = minOffloadData net T i j
  /-- TDMA time-sharing normalization `∑_i x_i = 1`. -/
  sum_x : ∑ i : Fin N, x i = 1
  /-- Edge cloud CPU budget `∑_i ∑_j f_{ij} ≤ F`. -/
  sum_f_le : ∑ i : Fin N, ∑ j : Fin (M i), f i j ≤ net.cloudCap
  /-- Nonnegative power `0 ≤ p_{ij}`. -/
  p_nonneg : ∀ (i : Fin N) (j : Fin (M i)), 0 ≤ p i j
  /-- Maximal power cap `p_{ij} ≤ P_{ij}`. -/
  p_le_max : ∀ (i : Fin N) (j : Fin (M i)), p i j ≤ net.maxPower i j
  /-- Nonnegative time-sharing `0 ≤ x_i`. -/
  x_nonneg : ∀ i : Fin N, 0 ≤ x i
  /-- Nonnegative transmission time `0 ≤ t_i`. -/
  t_nonneg : ∀ i : Fin N, 0 ≤ t i
  /-- Nonnegative cloud CPU allocation `0 ≤ f_{ij}`. -/
  f_nonneg : ∀ (i : Fin N) (j : Fin (M i)), 0 ≤ f i j

/-- Feasibility of `(x, f)` for the reduced convex completion-time feasibility set parameterized by
minimal group effective transmission times `\bar T_i ≥ 0`. -/
structure IsTimeFeasibleXF {N : ℕ} {M : Fin N → ℕ} (net : MECNetwork N M) (T : ℝ)
    (barT : Fin N → ℝ) (x : Fin N → ℝ) (f : ∀ i : Fin N, Fin (M i) → ℝ) : Prop where
  /-- Reduced offloading latency bound `\bar T_i / x_i + C_{ij} D_{ij} / f_{ij} ≤ T`. -/
  offload_latency : ∀ (i : Fin N) (j : Fin (M i)),
    barT i / x i + net.cyclesPerBit i j * minOffloadData net T i j / f i j ≤ T
  /-- Guard against `\bar T_i / 0 = 0`: vanishing `x_i = 0` requires `\bar T_i = 0`. -/
  time_zero_guard : ∀ i : Fin N, x i = 0 → barT i = 0
  /-- Guard against `D_{ij} / 0 = 0`: vanishing `f_{ij} = 0` requires `D_{ij} = 0`. -/
  cloud_zero_guard : ∀ (i : Fin N) (j : Fin (M i)),
    f i j = 0 → minOffloadData net T i j = 0
  /-- TDMA time-sharing normalization `∑_i x_i = 1`. -/
  sum_x : ∑ i : Fin N, x i = 1
  /-- Edge cloud CPU budget `∑_i ∑_j f_{ij} ≤ F`. -/
  sum_f_le : ∑ i : Fin N, ∑ j : Fin (M i), f i j ≤ net.cloudCap
  /-- Nonnegative time-sharing `0 ≤ x_i`. -/
  x_nonneg : ∀ i : Fin N, 0 ≤ x i
  /-- Nonnegative cloud CPU allocation `0 ≤ f_{ij}`. -/
  f_nonneg : ∀ (i : Fin N) (j : Fin (M i)), 0 ≤ f i j

/-- Upper bisection bracket `T_{\max} = \max_{i, j} C_{ij} R_{ij} / F_{ij}` (with floor `0`) for
completion-time minimization with `ω = 1`. -/
noncomputable def maxPureLocalTime {N : ℕ} {M : Fin N → ℕ} (net : MECNetwork N M) : ℝ :=
  univ.fold max 0 (fun i : Fin N ↦
    univ.fold max 0 (fun j : Fin (M i) ↦
      net.cyclesPerBit i j * net.inputBits i j / net.localCap i j))

theorem maxPureLocalTime_def {N : ℕ} {M : Fin N → ℕ} (net : MECNetwork N M) :
    maxPureLocalTime net =
      univ.fold max 0 (fun i : Fin N ↦
        univ.fold max 0 (fun j : Fin (M i) ↦
          net.cyclesPerBit i j * net.inputBits i j / net.localCap i j)) := by rfl

/-- Single bisection bracket update `(T_{\min}, T_{\max}) ↦ (T_{\min}', T_{\max}')` with respect to
a feasibility predicate `Feas : ℝ → Prop`: tests `T_{\mathrm{mid}} = (T_{\min} + T_{\max}) / 2` and
returns `(T_{\min}, T_{\mathrm{mid}})` when feasible and `(T_{\mathrm{mid}}, T_{\max})`
otherwise. -/
noncomputable def bisectionStep (Feas : ℝ → Prop) (ab : ℝ × ℝ) : ℝ × ℝ :=
  by
    classical
    let mid := (ab.1 + ab.2) / 2
    exact if Feas mid then (ab.1, mid) else (mid, ab.2)

theorem bisectionStep_of_feas {Feas : ℝ → Prop} {ab : ℝ × ℝ}
    (h : Feas ((ab.1 + ab.2) / 2)) :
    bisectionStep Feas ab = (ab.1, (ab.1 + ab.2) / 2) := by
  classical
  unfold bisectionStep
  exact ite_eq_left_iff.mpr fun hnot ↦ absurd h hnot

theorem bisectionStep_of_not_feas {Feas : ℝ → Prop} {ab : ℝ × ℝ}
    (h : ¬ Feas ((ab.1 + ab.2) / 2)) :
    bisectionStep Feas ab = ((ab.1 + ab.2) / 2, ab.2) := by
  classical
  unfold bisectionStep
  exact ite_eq_right_iff.mpr fun hyes ↦ absurd hyes h

/-- Iterated bisection bracket sequence starting at `(a₀, b₀)`. -/
noncomputable def bisectionIter (Feas : ℝ → Prop) (a₀ b₀ : ℝ) : ℕ → ℝ × ℝ
  | 0 => (a₀, b₀)
  | k + 1 => bisectionStep Feas (bisectionIter Feas a₀ b₀ k)

@[simp, grind =]
theorem bisectionIter_zero (Feas : ℝ → Prop) (a₀ b₀ : ℝ) :
    bisectionIter Feas a₀ b₀ 0 = (a₀, b₀) := by rfl

@[simp, grind =]
theorem bisectionIter_succ (Feas : ℝ → Prop) (a₀ b₀ : ℝ) (k : ℕ) :
    bisectionIter Feas a₀ b₀ (k + 1) = bisectionStep Feas (bisectionIter Feas a₀ b₀ k) := by rfl

/-! ### Infinite Edge Cloud Capacity Formulation -/

/-- Decision tuple `(d, τ, q, T)` for the infinite edge cloud capacity convex formulation, where
`q_{ij} = τ_i p_{ij}` represents transmission energy. -/
@[ext]
structure InfiniteCloudPoint (N : ℕ) (M : Fin N → ℕ) where
  /-- Offloaded data bits `d_{ij}`. -/
  d : ∀ i : Fin N, Fin (M i) → ℝ
  /-- Effective group transmission durations `τ_i`. -/
  tau : Fin N → ℝ
  /-- User transmission energies `q_{ij}`. -/
  q : ∀ i : Fin N, Fin (M i) → ℝ
  /-- Overall completion time `T`. -/
  T : ℝ

/-- Perspective rate-time throughput expression for the infinite edge cloud capacity formulation:
`B τ_i \log_2(1 + (∑_{l ≥ j} q_{il} h_{il}) / (σ² B τ_i))` for `τ_i > 0`, and `0` for `τ_i ≤ 0`. -/
noncomputable def perspectiveThroughput {N : ℕ} {M : Fin N → ℕ} (net : MECNetwork N M)
    (tau : Fin N → ℝ) (q : ∀ i : Fin N, Fin (M i) → ℝ) (i : Fin N) (j : Fin (M i)) : ℝ :=
  if 0 < tau i then
    net.bandwidth * tau i *
      Real.logb 2 (1 + tailSignalPower net q i j / (net.noisePower * tau i))
  else 0

theorem perspectiveThroughput_def {N : ℕ} {M : Fin N → ℕ} (net : MECNetwork N M)
    (tau : Fin N → ℝ) (q : ∀ i : Fin N, Fin (M i) → ℝ) :
    perspectiveThroughput net tau q = fun i j ↦
      if 0 < tau i then
        net.bandwidth * tau i *
          Real.logb 2 (1 + tailSignalPower net q i j / (net.noisePower * tau i))
      else 0 := by rfl

@[simp, grind =]
theorem perspectiveThroughput_of_pos {N : ℕ} {M : Fin N → ℕ} (net : MECNetwork N M)
    {tau : Fin N → ℝ} (q : ∀ i : Fin N, Fin (M i) → ℝ) {i : Fin N} (htau : 0 < tau i)
    (j : Fin (M i)) :
    perspectiveThroughput net tau q i j =
      net.bandwidth * tau i *
        Real.logb 2 (1 + tailSignalPower net q i j / (net.noisePower * tau i)) := by
  unfold perspectiveThroughput
  exact ite_eq_left_iff.mpr fun h ↦ absurd htau h

@[simp, grind =]
theorem perspectiveThroughput_of_nonpos {N : ℕ} {M : Fin N → ℕ} (net : MECNetwork N M)
    {tau : Fin N → ℝ} (q : ∀ i : Fin N, Fin (M i) → ℝ) {i : Fin N} (htau : tau i ≤ 0)
    (j : Fin (M i)) :
    perspectiveThroughput net tau q i j = 0 := by
  unfold perspectiveThroughput
  exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr htau)

/-- Objective function of the infinite edge cloud capacity formulation:
`ω T + (1 - ω) ∑_i ∑_j (q_{ij} + C_{ij} Q_{ij} (R_{ij} - d_{ij}))`. -/
def infiniteCloudObjective {N : ℕ} {M : Fin N → ℕ} (net : MECNetwork N M)
    (pt : InfiniteCloudPoint N M) : ℝ :=
  net.omega * pt.T + (1 - net.omega) *
    ∑ i : Fin N, ∑ j : Fin (M i), (pt.q i j + localEnergy net pt.d i j)

theorem infiniteCloudObjective_def {N : ℕ} {M : Fin N → ℕ} (net : MECNetwork N M)
    (pt : InfiniteCloudPoint N M) :
    infiniteCloudObjective net pt =
      net.omega * pt.T + (1 - net.omega) *
        ∑ i : Fin N, ∑ j : Fin (M i), (pt.q i j + localEnergy net pt.d i j) := by rfl

@[simp, grind =]
theorem infiniteCloudObjective_apply {N : ℕ} {M : Fin N → ℕ} (net : MECNetwork N M)
    (pt : InfiniteCloudPoint N M) :
    infiniteCloudObjective net pt =
      net.omega * pt.T + (1 - net.omega) *
        ∑ i : Fin N, ∑ j : Fin (M i),
          (pt.q i j +
            net.cyclesPerBit i j * net.energyPerCycle i j * (net.inputBits i j - pt.d i j)) := by
  rfl

/-- Feasibility of `(d, τ, q, T)` for the infinite edge cloud capacity convex formulation. -/
structure IsInfiniteCloudFeasible {N : ℕ} {M : Fin N → ℕ} (net : MECNetwork N M)
    (pt : InfiniteCloudPoint N M) : Prop where
  /-- Perspective SIC tail throughput bound. -/
  throughput_ge : ∀ (i : Fin N) (j : Fin (M i)),
    tailData pt.d i j ≤ perspectiveThroughput net pt.tau pt.q i j
  /-- Total effective transmission time bound `∑_i τ_i ≤ T`. -/
  sum_tau_le : ∑ i : Fin N, pt.tau i ≤ pt.T
  /-- Energy-power cap `q_{ij} ≤ P_{ij} τ_i`. -/
  q_le_max : ∀ (i : Fin N) (j : Fin (M i)), pt.q i j ≤ net.maxPower i j * pt.tau i
  /-- Minimal offloaded data bound `D_{ij} ≤ d_{ij}` (local latency + `0 ≤ d_{ij}`). -/
  d_ge_min : ∀ (i : Fin N) (j : Fin (M i)), minOffloadData net pt.T i j ≤ pt.d i j
  /-- Maximal offloaded data bound `d_{ij} ≤ R_{ij}`. -/
  d_le_input : ∀ (i : Fin N) (j : Fin (M i)), pt.d i j ≤ net.inputBits i j
  /-- Nonnegative effective transmission time `0 ≤ τ_i`. -/
  tau_nonneg : ∀ i : Fin N, 0 ≤ pt.tau i
  /-- Nonnegative transmission energy `0 ≤ q_{ij}`. -/
  q_nonneg : ∀ (i : Fin N) (j : Fin (M i)), 0 ≤ pt.q i j

/-- Transformed resource allocation feasibility under infinite edge cloud capacity, neglecting edge
computation latency `C_{ij} d_{ij} / f_{ij}` so the offloading latency and cloud budget constraints
reduce to `τ_i ≤ T x_i`. -/
structure IsInfiniteCloudTransformedFeasible {N : ℕ} {M : Fin N → ℕ} (net : MECNetwork N M)
    (d : ∀ i : Fin N, Fin (M i) → ℝ) (x tau : Fin N → ℝ)
    (p : ∀ i : Fin N, Fin (M i) → ℝ) (T : ℝ) : Prop where
  /-- Local latency bound `C_{ij} (R_{ij} - d_{ij}) / F_{ij} ≤ T`. -/
  local_latency : ∀ (i : Fin N) (j : Fin (M i)), localTime net d i j ≤ T
  /-- Neglecting edge computation time gives `τ_i ≤ T x_i`. -/
  tau_le_T_mul_x : ∀ i : Fin N, tau i ≤ T * x i
  /-- SIC tail sum-rate inequality. -/
  tail_rate_ge : ∀ (i : Fin N) (j : Fin (M i)),
    tailData d i j ≤ tau i * tailSumRate net p i j
  /-- Time-sharing normalization `∑_i x_i = 1`. -/
  sum_x : ∑ i : Fin N, x i = 1
  /-- Power nonnegativity `0 ≤ p_{ij}`. -/
  p_nonneg : ∀ (i : Fin N) (j : Fin (M i)), 0 ≤ p i j
  /-- Maximal power cap `p_{ij} ≤ P_{ij}`. -/
  p_le_max : ∀ (i : Fin N) (j : Fin (M i)), p i j ≤ net.maxPower i j
  /-- Offloaded data nonnegativity `0 ≤ d_{ij}`. -/
  d_nonneg : ∀ (i : Fin N) (j : Fin (M i)), 0 ≤ d i j
  /-- Offloaded data upper bound `d_{ij} ≤ R_{ij}`. -/
  d_le_input : ∀ (i : Fin N) (j : Fin (M i)), d i j ≤ net.inputBits i j
  /-- Nonnegative time-sharing `0 ≤ x_i`. -/
  x_nonneg : ∀ i : Fin N, 0 ≤ x i
  /-- Nonnegative effective transmission time `0 ≤ τ_i`. -/
  tau_nonneg : ∀ i : Fin N, 0 ≤ tau i

end Papers.arxiv_1908_04689
