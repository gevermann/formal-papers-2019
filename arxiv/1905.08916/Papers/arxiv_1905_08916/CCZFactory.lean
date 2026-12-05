module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Craig Gidney, Austin G. Fowler, "Flexible
   layout of surface code computations using AutoCCZ states", arXiv:1905.08916,
   https://arxiv.org/abs/1905.08916. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# CCZ Magic State Factory Depths, Rates, Bottlenecks, and Parallelism Scaling

Formalizes the resource and rate analysis of Section 4 (`sec:ccz-factory`, `main.tex:288-394`)
and Table 1 (`tbl:assumptions`, `main.tex:124-167`) of Craig Gidney and Austin G. Fowler,
*"Flexible layout of surface code computations using AutoCCZ states"* (`arXiv:1905.08916`).

## Main definitions

* `Papers.arxiv_1905_08916.cczFactoryDepth`, `t1FactoryDepth`: improved level-2 CCZ factory
  depth `5 d₂` (`main.tex:343, 367`) and level-1 T factory depth `5.75 d₁` (`main.tex:355, 371`).
* `Papers.arxiv_1905_08916.level2Rate`, `level1Rate`, `factoryRate`: level-2 and level-1
  production rates (with 6 level-1 T factories supplying 8 T states per CCZ, `main.tex:381-386`).
* `Papers.arxiv_1905_08916.reactionRate`, `requiredFactories`: reaction-limited consumption
  rate and minimum number of parallel CCZ factories (`main.tex:388-390`).
* `Papers.arxiv_1905_08916.cczFactoryLogicalPatches`, `physicalQubitsPerTile`: factory
  footprint model (`fig:ccz-footprint`, `main.tex:329, 392-393`).

## Main results

* `Papers.arxiv_1905_08916.level2Rate_le_level1Rate_iff`: exact bottleneck characterization
  `level2Rate d₂ tCycle ≤ level1Rate d₁ tCycle ↔ 23 * d₁ ≤ 15 * d₂`.
* `Papers.arxiv_1905_08916.paper_level2_limiting`, `paper_requiredFactories`: at `d₁ = 17`,
  `d₂ = 27`, `tCycle = 1 μs`, `tReact = 10 μs`, level 2 is the limiting factor (`≈ 7.4 kHz` vs
  `≈ 7.7 kHz`), requiring `⌈100 / (200/27)⌉ = 14` parallel CCZ factories (`main.tex:383-390`).
* `Papers.arxiv_1905_08916.table1_cycleTime_decrease10x`, `table1_cycleTime_increase10x`,
  `table1_reactionTime_decrease10x`, `table1_reactionTime_increase10x`,
  `table1_errorRate_decrease10x`: exact verification of every factory-count entry (`2`, `7`,
  `135`) in Table 1 (`tbl:assumptions`, `main.tex:124-167`).
* `Papers.arxiv_1905_08916.paper_two_threads_exceed_five_million`: footprint of 14 factories
  (`2,634,240 ≈ 2.6M` physical qubits) and two parallel threads exceeding `5,000,000` physical
  qubits (`main.tex:67, 392-393`).
-/

public section

namespace Papers.arxiv_1905_08916

/-! ### Factory Depth Improvements (`main.tex:319, 343, 355, 367, 371`) -/

/-- Previous level-2 CCZ factory depth `5.5 d₂` surface code cycles (`main.tex:367`). -/
noncomputable def oldCCZFactoryDepth (d₂ : ℕ) : ℝ :=
  (11 / 2 : ℝ) * d₂

/-- Depth reduction `0.5 d₂` achieved by overlapped T-state injection
(`fig:t-inject-overlap`, `main.tex:319, 367`). -/
noncomputable def tInjectOverlapSaving (d₂ : ℕ) : ℝ :=
  (1 / 2 : ℝ) * d₂

/-- Improved level-2 CCZ factory depth `5 d₂` surface code cycles
(`fig:ccz-factory`, `main.tex:343, 367`). -/
def cczFactoryDepth (d₂ : ℕ) : ℝ :=
  5 * d₂

/-- Overlapped T injection reduces the CCZ factory depth from `5.5 d₂` to `5 d₂`
(`main.tex:319, 367`). -/
theorem cczFactoryDepth_eq_sub (d₂ : ℕ) :
    cczFactoryDepth d₂ = oldCCZFactoryDepth d₂ - tInjectOverlapSaving d₂ := by
  unfold cczFactoryDepth oldCCZFactoryDepth tInjectOverlapSaving
  ring

/-- Previous level-1 T factory depth `6.25 d₁` surface code cycles (`main.tex:371`). -/
noncomputable def oldT1FactoryDepth (d₁ : ℕ) : ℝ :=
  (25 / 4 : ℝ) * d₁

/-- Improved level-1 T factory depth `5.75 d₁` surface code cycles
(`fig:t1-factory`, `main.tex:355, 371`). -/
noncomputable def t1FactoryDepth (d₁ : ℕ) : ℝ :=
  (23 / 4 : ℝ) * d₁

/-- Overlapped T injection and improved interleaving reduce the level-1 T factory depth from
`6.25 d₁` to `5.75 d₁` (`main.tex:369-371`). -/
theorem t1FactoryDepth_eq_sub (d₁ : ℕ) :
    t1FactoryDepth d₁ = oldT1FactoryDepth d₁ - (1 / 2 : ℝ) * d₁ := by
  unfold t1FactoryDepth oldT1FactoryDepth
  ring

/-! ### Level-1 and Level-2 Production Rates & Bottleneck (`main.tex:381-386`) -/

/-- Level-2 CCZ production period `5 · d₂ · tCycle` (`main.tex:382-383`). -/
def level2Period (d₂ : ℕ) (tCycle : ℝ) : ℝ :=
  cczFactoryDepth d₂ * tCycle

/-- Level-2 CCZ production rate `(5 · d₂ · tCycle)⁻¹` (`main.tex:383`). -/
noncomputable def level2Rate (d₂ : ℕ) (tCycle : ℝ) : ℝ :=
  (level2Period d₂ tCycle)⁻¹

/-- Level-1 CCZ production period `5.75 · d₁ · tCycle · (8 / 6)` with six level-1 T factories
supplying eight T states per CCZ (`main.tex:384-385`). -/
noncomputable def level1Period (d₁ : ℕ) (tCycle : ℝ) : ℝ :=
  t1FactoryDepth d₁ * tCycle * (8 / 6 : ℝ)

/-- Level-1 CCZ production rate `(5.75 · d₁ · tCycle · 8 / 6)⁻¹` (`main.tex:385`). -/
noncomputable def level1Rate (d₁ : ℕ) (tCycle : ℝ) : ℝ :=
  (level1Period d₁ tCycle)⁻¹

/-- Overall production rate of the CCZ factory, limited by the slower of level 1 and level 2
(`main.tex:362, 381-386`). -/
noncomputable def factoryRate (d₁ d₂ : ℕ) (tCycle : ℝ) : ℝ :=
  min (level1Rate d₁ tCycle) (level2Rate d₂ tCycle)

/-- Simplified form of the level-1 period: `(23 / 3) * d₁ * tCycle`. -/
theorem level1Period_eq (d₁ : ℕ) (tCycle : ℝ) :
    level1Period d₁ tCycle = (23 / 3 : ℝ) * d₁ * tCycle := by
  unfold level1Period t1FactoryDepth
  ring

/-- Simplified form of the level-2 period: `5 * d₂ * tCycle`. -/
theorem level2Period_eq (d₂ : ℕ) (tCycle : ℝ) :
    level2Period d₂ tCycle = 5 * d₂ * tCycle := by
  unfold level2Period cczFactoryDepth
  ring

/-- Positivity of `level1Period` for positive `d₁` and `tCycle`. -/
theorem level1Period_pos {d₁ : ℕ} {tCycle : ℝ} (hd₁ : 0 < d₁) (htc : 0 < tCycle) :
    0 < level1Period d₁ tCycle := by
  rw [level1Period_eq]
  positivity

/-- Positivity of `level2Period` for positive `d₂` and `tCycle`. -/
theorem level2Period_pos {d₂ : ℕ} {tCycle : ℝ} (hd₂ : 0 < d₂) (htc : 0 < tCycle) :
    0 < level2Period d₂ tCycle := by
  rw [level2Period_eq]
  positivity

/-- Exact bottleneck criterion: the level-2 stage limits factory throughput if and only if
`23 * d₁ ≤ 15 * d₂` (`main.tex:362, 381-386`). -/
theorem level2Rate_le_level1Rate_iff {d₁ d₂ : ℕ} {tCycle : ℝ}
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (htc : 0 < tCycle) :
    level2Rate d₂ tCycle ≤ level1Rate d₁ tCycle ↔ 23 * d₁ ≤ 15 * d₂ := by
  rw [level2Rate, level1Rate, inv_le_inv₀ (level2Period_pos hd₂ htc) (level1Period_pos hd₁ htc),
    level1Period_eq, level2Period_eq]
  constructor
  · intro h
    have hmul : (23 / 3 : ℝ) * (d₁ : ℝ) ≤ 5 * (d₂ : ℝ) := by nlinarith
    have hreal : (23 * d₁ : ℝ) ≤ (15 * d₂ : ℝ) := by linarith
    exact_mod_cast hreal
  · intro h
    have hreal : (23 * d₁ : ℝ) ≤ (15 * d₂ : ℝ) := by exact_mod_cast h
    nlinarith

/-- Strict bottleneck criterion: level 2 is strictly slower than level 1 iff `23 * d₁ < 15 * d₂`. -/
theorem level2Rate_lt_level1Rate_iff {d₁ d₂ : ℕ} {tCycle : ℝ}
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (htc : 0 < tCycle) :
    level2Rate d₂ tCycle < level1Rate d₁ tCycle ↔ 23 * d₁ < 15 * d₂ := by
  rw [level2Rate, level1Rate, inv_lt_inv₀ (level2Period_pos hd₂ htc) (level1Period_pos hd₁ htc),
    level1Period_eq, level2Period_eq]
  constructor
  · intro h
    have hmul : (23 / 3 : ℝ) * (d₁ : ℝ) < 5 * (d₂ : ℝ) := by nlinarith
    have hreal : (23 * d₁ : ℝ) < (15 * d₂ : ℝ) := by linarith
    exact_mod_cast hreal
  · intro h
    have hreal : (23 * d₁ : ℝ) < (15 * d₂ : ℝ) := by exact_mod_cast h
    nlinarith

/-- When `23 * d₁ ≤ 15 * d₂`, the overall factory rate equals the level-2 rate. -/
theorem factoryRate_eq_level2Rate {d₁ d₂ : ℕ} {tCycle : ℝ}
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (htc : 0 < tCycle) (h : 23 * d₁ ≤ 15 * d₂) :
    factoryRate d₁ d₂ tCycle = level2Rate d₂ tCycle :=
  min_eq_right ((level2Rate_le_level1Rate_iff hd₁ hd₂ htc).mpr h)

/-! ### Reaction-Limited Consumption & Parallel Factories (`main.tex:388-390`) -/

/-- Classical reaction-limited CCZ consumption rate `tReact⁻¹` (`main.tex:388-389`). -/
noncomputable def reactionRate (tReact : ℝ) : ℝ :=
  tReact⁻¹

/-- Number of parallel CCZ factories required to sustain reaction-limited consumption
`⌈reactionRate / factoryRate⌉` (`main.tex:390`). -/
noncomputable def requiredFactories (d₁ d₂ : ℕ) (tCycle tReact : ℝ) : ℕ :=
  ⌈reactionRate tReact / factoryRate d₁ d₂ tCycle⌉₊

/-- The ratio `reactionRate / factoryRate` simplifies to the maximum of the two stage periods
divided by the reaction time. -/
theorem reactionRate_div_factoryRate {d₁ d₂ : ℕ} {tCycle tReact : ℝ}
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (htc : 0 < tCycle) :
    reactionRate tReact / factoryRate d₁ d₂ tCycle =
      max (level1Period d₁ tCycle) (level2Period d₂ tCycle) / tReact := by
  have hp1 := level1Period_pos hd₁ htc
  have hp2 := level2Period_pos hd₂ htc
  rw [reactionRate, factoryRate, level1Rate, level2Rate, div_eq_mul_inv, div_eq_mul_inv]
  rcases le_total (level1Period d₁ tCycle) (level2Period d₂ tCycle) with h | h
  · have hinv : (level2Period d₂ tCycle)⁻¹ ≤ (level1Period d₁ tCycle)⁻¹ :=
      (inv_le_inv₀ hp2 hp1).mpr h
    rw [min_eq_right hinv, max_eq_right h, inv_inv, mul_comm]
  · have hinv : (level1Period d₁ tCycle)⁻¹ ≤ (level2Period d₂ tCycle)⁻¹ :=
      (inv_le_inv₀ hp1 hp2).mpr h
    rw [min_eq_left hinv, max_eq_left h, inv_inv, mul_comm]

/-! ### Paper Baseline Instantiation (`d₁ = 17`, `d₂ = 27`, `tCycle = 1 μs`, `tReact = 10 μs`) -/

/-- Baseline surface code cycle time `1 μs = 10⁻⁶ s` (`tbl:assumptions`, `main.tex:121, 378`). -/
noncomputable def paperCycleTime : ℝ :=
  (10 : ℝ)⁻¹ ^ 6

/-- Baseline classical control reaction time `10 μs = 10⁻⁵ s`
(`tbl:assumptions`, `main.tex:121, 378`). -/
noncomputable def paperReactionTime : ℝ :=
  (10 : ℝ)⁻¹ ^ 5

/-- Explicit rational value of `paperCycleTime` (`1 / 1000000` s). -/
theorem paperCycleTime_eq : paperCycleTime = 1 / 1000000 := by
  unfold paperCycleTime
  norm_num

/-- Explicit rational value of `paperReactionTime` (`1 / 100000` s). -/
theorem paperReactionTime_eq : paperReactionTime = 1 / 100000 := by
  unfold paperReactionTime
  norm_num

/-- Exact level-2 production rate at `d₂ = 27`, `tCycle = 1 μs`: `200000 / 27` Hz (`≈ 7.4 kHz`,
`main.tex:383`). -/
theorem paper_level2Rate_eq : level2Rate 27 paperCycleTime = 200000 / 27 := by
  unfold level2Rate level2Period cczFactoryDepth paperCycleTime
  norm_num

/-- Numerical bracket `7407 Hz < level2Rate 27 (1 μs) < 7408 Hz` (`≈ 7.4 kHz`, `main.tex:383`). -/
theorem paper_level2Rate_bounds :
    7407 < level2Rate 27 paperCycleTime ∧ level2Rate 27 paperCycleTime < 7408 := by
  rw [paper_level2Rate_eq]
  constructor <;> norm_num

/-- Exact level-1 production rate at `d₁ = 17`, `tCycle = 1 μs`: `3000000 / 391` Hz (`≈ 7.7 kHz`,
`main.tex:385`). -/
theorem paper_level1Rate_eq : level1Rate 17 paperCycleTime = 3000000 / 391 := by
  unfold level1Rate level1Period t1FactoryDepth paperCycleTime
  norm_num

/-- Numerical bracket `7672 Hz < level1Rate 17 (1 μs) < 7673 Hz` (`≈ 7.7 kHz`, `main.tex:385`). -/
theorem paper_level1Rate_bounds :
    7672 < level1Rate 17 paperCycleTime ∧ level1Rate 17 paperCycleTime < 7673 := by
  rw [paper_level1Rate_eq]
  constructor <;> norm_num

/-- At `d₁ = 17, d₂ = 27`, the level-2 code distance is strictly the limiting factor
(`main.tex:386`). -/
theorem paper_level2_limiting :
    level2Rate 27 paperCycleTime < level1Rate 17 paperCycleTime := by
  rw [level2Rate_lt_level1Rate_iff (by norm_num) (by norm_num) (by unfold paperCycleTime; norm_num)]
  norm_num

/-- At `tReact = 10 μs`, the reaction-limited CCZ consumption rate is `100 kHz`
(`main.tex:389`). -/
theorem paper_reactionRate_eq : reactionRate paperReactionTime = 100000 := by
  unfold reactionRate paperReactionTime
  norm_num

/-- Under the baseline physical assumptions (`d₁ = 17, d₂ = 27, tCycle = 1 μs, tReact = 10 μs`),
a reaction-limited computation requires `⌈13.5⌉ = 14` parallel CCZ factories (`main.tex:390`). -/
theorem paper_requiredFactories :
    requiredFactories 17 27 paperCycleTime paperReactionTime = 14 := by
  unfold requiredFactories
  rw [reactionRate_div_factoryRate (by norm_num) (by norm_num) (by unfold paperCycleTime; norm_num)]
  have hmax : max (level1Period 17 paperCycleTime) (level2Period 27 paperCycleTime) /
      paperReactionTime = 27 / 2 := by
    unfold level1Period level2Period t1FactoryDepth cczFactoryDepth paperCycleTime paperReactionTime
    norm_num
  rw [hmax, Nat.ceil_eq_iff (by norm_num)]
  norm_num

/-! ### Table 1 Parameter-Scaling Entries (`tbl:assumptions`, `main.tex:124-167`) -/

/-- Table 1 (`main.tex:144`): a 10× decrease in surface code cycle time (`0.1 μs`) makes
computation reaction-limited at `2` CCZ factories. -/
theorem table1_cycleTime_decrease10x :
    requiredFactories 17 27 (paperCycleTime / 10) paperReactionTime = 2 := by
  unfold requiredFactories
  rw [reactionRate_div_factoryRate (by norm_num) (by norm_num)
    (by unfold paperCycleTime; norm_num)]
  have hmax : max (level1Period 17 (paperCycleTime / 10)) (level2Period 27 (paperCycleTime / 10)) /
      paperReactionTime = 27 / 20 := by
    unfold level1Period level2Period t1FactoryDepth cczFactoryDepth paperCycleTime paperReactionTime
    norm_num
  rw [hmax, Nat.ceil_eq_iff (by norm_num)]
  norm_num

/-- Table 1 (`main.tex:145`): a 10× increase in surface code cycle time (`10 μs`) makes
computation reaction-limited at `135` CCZ factories. -/
theorem table1_cycleTime_increase10x :
    requiredFactories 17 27 (paperCycleTime * 10) paperReactionTime = 135 := by
  unfold requiredFactories
  rw [reactionRate_div_factoryRate (by norm_num) (by norm_num)
    (by unfold paperCycleTime; norm_num)]
  have hmax : max (level1Period 17 (paperCycleTime * 10)) (level2Period 27 (paperCycleTime * 10)) /
      paperReactionTime = 135 := by
    unfold level1Period level2Period t1FactoryDepth cczFactoryDepth paperCycleTime paperReactionTime
    norm_num
  rw [hmax, Nat.ceil_eq_iff (by norm_num)]
  norm_num

/-- Table 1 (`main.tex:153`): a 10× decrease in reaction time (`1 μs`) makes computation
reaction-limited at `135` CCZ factories. -/
theorem table1_reactionTime_decrease10x :
    requiredFactories 17 27 paperCycleTime (paperReactionTime / 10) = 135 := by
  unfold requiredFactories
  rw [reactionRate_div_factoryRate (by norm_num) (by norm_num)
    (by unfold paperCycleTime; norm_num)]
  have hmax : max (level1Period 17 paperCycleTime) (level2Period 27 paperCycleTime) /
      (paperReactionTime / 10) = 135 := by
    unfold level1Period level2Period t1FactoryDepth cczFactoryDepth paperCycleTime paperReactionTime
    norm_num
  rw [hmax, Nat.ceil_eq_iff (by norm_num)]
  norm_num

/-- Table 1 (`main.tex:154`): a 10× increase in reaction time (`100 μs`) makes computation
reaction-limited at `2` CCZ factories. -/
theorem table1_reactionTime_increase10x :
    requiredFactories 17 27 paperCycleTime (paperReactionTime * 10) = 2 := by
  unfold requiredFactories
  rw [reactionRate_div_factoryRate (by norm_num) (by norm_num)
    (by unfold paperCycleTime; norm_num)]
  have hmax : max (level1Period 17 paperCycleTime) (level2Period 27 paperCycleTime) /
      (paperReactionTime * 10) = 27 / 20 := by
    unfold level1Period level2Period t1FactoryDepth cczFactoryDepth paperCycleTime paperReactionTime
    norm_num
  rw [hmax, Nat.ceil_eq_iff (by norm_num)]
  norm_num

/-- Table 1 (`main.tex:131, 135`): a 10× decrease in physical gate error rate halves the required
code distances (reducing area `d²` by 4× and halving factory depth), making computation
reaction-limited at `⌈13.5 / 2⌉ = 7` CCZ factories. -/
theorem table1_errorRate_decrease10x :
    ⌈(level2Period 27 paperCycleTime / 2) / paperReactionTime⌉₊ = 7 ∧
      requiredFactories 9 14 paperCycleTime paperReactionTime = 7 := by
  constructor
  · have h : (level2Period 27 paperCycleTime / 2) / paperReactionTime = 27 / 4 := by
      unfold level2Period cczFactoryDepth paperCycleTime paperReactionTime
      norm_num
    rw [h, Nat.ceil_eq_iff (by norm_num)]
    norm_num
  · unfold requiredFactories
    rw [reactionRate_div_factoryRate (by norm_num) (by norm_num)
      (by unfold paperCycleTime; norm_num)]
    have hmax : max (level1Period 9 paperCycleTime) (level2Period 14 paperCycleTime) /
        paperReactionTime = 7 := by
      unfold level1Period level2Period t1FactoryDepth cczFactoryDepth paperCycleTime
        paperReactionTime
      norm_num
    rw [hmax, Nat.ceil_eq_iff (by norm_num)]
    norm_num

/-! ### Factory Footprint and 5M-Qubit Parallelism Threshold (`main.tex:67, 329, 392-393`) -/

/-- Logical qubit patch footprint of one CCZ factory: a `15 × 8` rectangular grid of distance-`d₂`
logical patches (`fig:ccz-footprint`, `main.tex:329`). -/
def cczFactoryLogicalPatches : ℕ :=
  15 * 8

/-- Physical qubit count per distance-`d` logical surface-code tile (including boundary ancillas),
`2 * (d + 1)²`. -/
def physicalQubitsPerTile (d : ℕ) : ℕ :=
  2 * (d + 1) ^ 2

/-- Combined physical qubit footprint of `k` CCZ factories at level-2 distance `d₂`. -/
def multiFactoryPhysicalQubits (k d₂ : ℕ) : ℕ :=
  k * cczFactoryLogicalPatches * physicalQubitsPerTile d₂

/-- Exact footprint of 14 CCZ factories at `d₂ = 27`: `2,634,240` physical qubits
(`≈ 2.6 million`, `main.tex:392`), so two parallel threads of 14 factories require `5,268,480 > 5M`
physical qubits before counting data and routing qubits (`main.tex:67, 393`). -/
theorem paper_footprint_and_five_million_threshold :
    multiFactoryPhysicalQubits 14 27 = 2634240 ∧
      5000000 < 2 * multiFactoryPhysicalQubits 14 27 := by
  unfold multiFactoryPhysicalQubits cczFactoryLogicalPatches physicalQubitsPerTile
  norm_num

end Papers.arxiv_1905_08916
