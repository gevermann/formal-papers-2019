module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hassan Jafarzadeh, Cody Fleming, "Learning
   Model Predictive Control for Connected Autonomous Vehicles", arXiv:1908.02879v1,
   https://arxiv.org/abs/1908.02879. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1908_02879.PlatoonMPC
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Short Range LMPC under Uncertain Communication Channels

Formalization under standard Lean axioms of Section IV-B (`SR-LMPC with Uncertain Communication
Channel`, `lmpc_cavs.tex`, compiled lines 151–246; Eqs. (26)–(33)) of Hassan Jafarzadeh and Cody
Fleming, *Learning Model Predictive Control for Connected Autonomous Vehicles*
(`arXiv:1908.02879v1`):

1. **Packet delivery rate and delay quantization (`packetDeliveryTime`, `delayBucket`)**:
   inverse-PDR packet delivery time $\omega = 1 / \mathrm{PDR}$ with positivity, unit lower bound on
   $(0, 1]$, and antitonicity, together with discrete-time bucket quantization
   $j \cdot dt \le \omega < (j + 1) \cdot dt$ and uniqueness (`delayBucket_spec`,
   `delayBucket_unique`).
2. **Packet pruning and effective planning horizon (`latestPacketTime`, `effectiveHorizon`,
   `prunedPacket`)**: selection of the most recent received leader trajectory packet timestamp
   $t_m$, effective shrunken horizon $N_i(t) = N - (t - t_m) \le N$, and stale-state deletion
   mapping $[x^*(t_m \mid t_m), \dots, x^*(t_m + N \mid t_m)]$ to
   $[x^*(t \mid t_m), \dots, x^*(t_m + N \mid t_m)]$.
3. **Discounted communication cost and telescoping cost-to-go (`discountedDelayCost`,
   `commCostToGoSum`, `commCostToGoCorr`, `commCostToGoPrinted`)**: discounted communication delay
   objective $\sum_{k=0}^N \alpha^{N - k} \omega(k)$, exact telescoping equivalence of the
   corrected backward recurrence (`commCostToGoCorr_eq_sum`), exact residual formula for the
   printed backward recurrence (`commCostToGoPrinted_sub_sum_eq`), and strict overestimation
   (`commCostToGoSum_lt_commCostToGoPrinted`) for $0 < \alpha < 1$.
4. **Dead-zone obstacle exclusion and Branch-and-Bound complexity (`IsDeadZoneFree`,
   `deadZone_narrows_feasibleSet`, `fullHorizonBBWork`, `shortRangeBBWork`)**: time-varying
   communication dead-zone constraint $x_i(k \mid t) \notin \mathcal{O}_i^{\mathrm{d}_t}$ narrowing
   the admissible MPC control set, exact work ratio between short-range and full-horizon B&B
   sweeps, and uniform two-sided $\Theta(2^{LN})$ scaling bounds in the outer iteration count $L$.
5. **Non-degenerate channel and telescoping witness (`uncertainChannel_witness_nonempty`)**:
   jointly inhabited witness on a 4-state, 2-input kinematic bicycle platoon with positive delay,
   strictly shrunken horizon, strict cost-to-go gap, strict dead-zone narrowing, and positive
   Branch-and-Bound work bounds.

## Main declarations

- `Papers.arxiv_1908_02879.packetDeliveryTime`, `packetDeliveryTime_pos`,
  `one_le_packetDeliveryTime_of_le_one`, `packetDeliveryTime_antitone`.
- `Papers.arxiv_1908_02879.delayBucket`, `delayBucket_spec`, `delayBucket_unique`.
- `Papers.arxiv_1908_02879.latestPacketTime`, `latestPacketTime_le`,
  `Papers.arxiv_1908_02879.effectiveHorizon`, `effectiveHorizon_le`,
  `effectiveHorizon_add_eq`, `effectiveHorizon_eq_self`,
  `Papers.arxiv_1908_02879.prunedPacket`, `prunedPacket_zero_eq`, `prunedPacket_apply`.
- `Papers.arxiv_1908_02879.discountedDelayCost`, `discountedDelayCost_nonneg`,
  `discountedDelayCost_mono`, `discountedDelayCost_le_sum`.
- `Papers.arxiv_1908_02879.commCostToGoSum`, `Papers.arxiv_1908_02879.commCostToGoCorr`,
  `commCostToGoCorr_eq_sum`, `Papers.arxiv_1908_02879.commCostToGoPrinted`,
  `commCostToGoPrinted_sub_sum_eq`, `commCostToGoSum_lt_commCostToGoPrinted`.
- `Papers.arxiv_1908_02879.IsDeadZoneFree`, `deadZone_narrows_feasibleSet`,
  `Papers.arxiv_1908_02879.fullHorizonBBWork`, `Papers.arxiv_1908_02879.shortRangeBBWork`,
  `shortRangeBBWork_eq_ratio_mul_fullHorizonBBWork`, `shortRangeBBWork_le_fullHorizonBBWork_iff`,
  `fullHorizonBBWork_bounds_two_pow`, `shortRangeBBWork_bounds_two_pow`.
- `Papers.arxiv_1908_02879.uncertainChannel_witness_nonempty`.

## Source correspondence

Formalizes Section IV-B (`lmpc_cavs.tex`, compiled lines 151–246) of `arXiv:1908.02879v1`:
- Packet delivery rate and discrete delay quantization (lines 153–156): `packetDeliveryTime`,
  `delayBucket`.
- Most recent packet selection, stale-state pruning, and effective horizon (Eqs. (26)–(28)):
  `latestPacketTime`, `prunedPacket`, `effectiveHorizon`.
- Packet delivery time vector, discounted communication delay cost, and backward cost-to-go
  recurrence (Eqs. (29)–(31)): `discountedDelayCost`, `commCostToGoSum`, `commCostToGoCorr`,
  `commCostToGoPrinted`.
- Dynamic dead-zone obstacle avoidance and Branch-and-Bound complexity (Eqs. (32)–(33) and line
  245): `IsDeadZoneFree`, `deadZone_narrows_feasibleSet`, `fullHorizonBBWork`, `shortRangeBBWork`.

## Formalization notes

- **Backward cost-to-go recurrence exponent (Section IV-B, Eq. (31), `lmpc_cavs.tex`, lines
  219–226)**: In the backward recurrence for
  $q_i^{\ell}(x_i^{\ell}(k \mid t) \mid x_{i-1}^*(k \to N \mid t))$ at line 222, the sum over
  $j \in \{k + 1, \dots, t + N\}$ is printed with factor
  $(\alpha - 1)\alpha^{j - k}\omega_{i-1,i}(j)$ instead of
  $(\alpha - 1)\alpha^{j - k - 1}\omega_{i-1,i}(j)$. With the corrected exponent
  $\alpha^{j - k - 1}$ (`commCostToGoCorr`), the recurrence telescopes identically to the
  closed-form sum $\sum_{j=k}^{t+N}[\alpha^{j-k}\omega_{i-1,i}(j) + z_i(\dots)]$
  (`commCostToGoCorr_eq_sum`). With the literal printed exponent $\alpha^{j - k}$
  (`commCostToGoPrinted`), the recurrence differs from the closed-form sum by
  $(\alpha - 1)\sum_{j=k+1}^{t+N}(\alpha^{j-k} - 1)\omega_{i-1,i}(j)$
  (`commCostToGoPrinted_sub_sum_eq`), which is strictly positive whenever $0 < \alpha < 1$,
  $k < t + N$, $\omega \ge 0$, and $\omega(k + 1) > 0$ (`commCostToGoSum_lt_commCostToGoPrinted`).
-/

@[expose] public section

open Set
open scoped BigOperators

namespace Papers.arxiv_1908_02879

/-! ### Packet Delivery Rate and Delay Quantization -/

section DeliveryAndQuantization

/-- Estimated packet delivery time $\omega = 1 / \mathrm{PDR}$ from packet delivery rate
$\mathrm{PDR}$. -/
noncomputable def packetDeliveryTime (pdr : ℝ) : ℝ := 1 / pdr

/-- Definitional unfolding of `packetDeliveryTime`. -/
theorem packetDeliveryTime_def (pdr : ℝ) : packetDeliveryTime pdr = 1 / pdr := rfl

/-- Pointwise evaluation of `packetDeliveryTime`. -/
@[simp, grind =]
lemma packetDeliveryTime_apply (pdr : ℝ) : packetDeliveryTime pdr = 1 / pdr := rfl

/-- Strict positivity of `packetDeliveryTime pdr` whenever `0 < pdr`. -/
theorem packetDeliveryTime_pos {pdr : ℝ} (hpdr : 0 < pdr) : 0 < packetDeliveryTime pdr :=
  one_div_pos.mpr hpdr

/-- When `0 < pdr ≤ 1`, the estimated delivery time satisfies `1 ≤ packetDeliveryTime pdr`. -/
theorem one_le_packetDeliveryTime_of_le_one {pdr : ℝ} (hpdr : 0 < pdr) (hle : pdr ≤ 1) :
    1 ≤ packetDeliveryTime pdr :=
  one_le_one_div hpdr hle

/-- Antitonicity of `packetDeliveryTime` on `(0, ∞)`: higher packet delivery rate yields smaller
or equal delivery time. -/
theorem packetDeliveryTime_antitone {pdr₁ pdr₂ : ℝ} (hpdr₁ : 0 < pdr₁) (hle : pdr₁ ≤ pdr₂) :
    packetDeliveryTime pdr₂ ≤ packetDeliveryTime pdr₁ :=
  one_div_le_one_div_of_le hpdr₁ hle

/-- Discrete-time delay bucket $j = \lfloor \omega / dt \rfloor \in \mathbb{N}$ satisfying
$j \cdot dt \le \omega < (j + 1) \cdot dt$. -/
noncomputable def delayBucket (dt omega : ℝ) : ℕ := Nat.floor (omega / dt)

/-- Definitional unfolding of `delayBucket`. -/
theorem delayBucket_def (dt omega : ℝ) : delayBucket dt omega = Nat.floor (omega / dt) := rfl

/-- Pointwise evaluation of `delayBucket`. -/
@[simp, grind =]
lemma delayBucket_apply (dt omega : ℝ) : delayBucket dt omega = Nat.floor (omega / dt) := rfl

/-- Interval characterization of `delayBucket dt omega`: for `0 < dt` and `0 ≤ omega`,
`j * dt ≤ omega < (j + 1) * dt` where `j = delayBucket dt omega`. -/
theorem delayBucket_spec {dt omega : ℝ} (hdt : 0 < dt) (homega : 0 ≤ omega) :
    (delayBucket dt omega : ℝ) * dt ≤ omega ∧
      omega < ((delayBucket dt omega + 1 : ℕ) : ℝ) * dt := by
  rw [delayBucket_def]
  have hdiv : 0 ≤ omega / dt := div_nonneg homega hdt.le
  refine ⟨(le_div_iff₀ hdt).mp (Nat.floor_le hdiv), ?_⟩
  rw [Nat.cast_add, Nat.cast_one]
  exact (div_lt_iff₀ hdt).mp (Nat.lt_floor_add_one (omega / dt))

/-- Uniqueness of the discrete delay bucket `j : ℕ` satisfying
`(j : ℝ) * dt ≤ omega` and `omega < ((j + 1 : ℕ) : ℝ) * dt`. -/
theorem delayBucket_unique {dt omega : ℝ} {j : ℕ}
    (hlo : (j : ℝ) * dt ≤ omega) (hhi : omega < ((j + 1 : ℕ) : ℝ) * dt) :
    j = delayBucket dt omega := by
  have hlt_mul : (j : ℝ) * dt < ((j + 1 : ℕ) : ℝ) * dt := hlo.trans_lt hhi
  rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul] at hlt_mul
  have hdt : 0 < dt := by linarith
  have homega : 0 ≤ omega := (mul_nonneg (Nat.cast_nonneg j) hdt.le).trans hlo
  rw [delayBucket_def]
  symm
  refine (Nat.floor_eq_iff (div_nonneg homega hdt.le)).mpr ⟨(le_div_iff₀ hdt).mpr hlo, ?_⟩
  rw [Nat.cast_add, Nat.cast_one] at hhi
  exact (div_lt_iff₀ hdt).mpr hhi

/-- Equivalence characterizing `delayBucket dt omega = j` for `0 < dt` and `0 ≤ omega`. -/
theorem delayBucket_eq_iff {dt omega : ℝ} (hdt : 0 < dt) (homega : 0 ≤ omega) (j : ℕ) :
    delayBucket dt omega = j ↔
      (j : ℝ) * dt ≤ omega ∧ omega < ((j + 1 : ℕ) : ℝ) * dt :=
  ⟨fun h ↦ h ▸ delayBucket_spec hdt homega, fun ⟨hlo, hhi⟩ ↦ (delayBucket_unique hlo hhi).symm⟩

end DeliveryAndQuantization

/-! ### Packet Pruning and Effective Horizon -/

section PacketPruning

/-- Most recent packet timestamp $t_m = \max S$ from a nonempty finite set `timestamps` of
received packet timestamps. -/
def latestPacketTime (timestamps : Finset ℕ) (hNe : timestamps.Nonempty) : ℕ :=
  timestamps.max' hNe

/-- Definitional unfolding of `latestPacketTime`. -/
theorem latestPacketTime_def (timestamps : Finset ℕ) (hNe : timestamps.Nonempty) :
    latestPacketTime timestamps hNe = timestamps.max' hNe := rfl

/-- Pointwise evaluation of `latestPacketTime`. -/
@[simp, grind =]
lemma latestPacketTime_apply (timestamps : Finset ℕ) (hNe : timestamps.Nonempty) :
    latestPacketTime timestamps hNe = timestamps.max' hNe := rfl

/-- Membership of `latestPacketTime timestamps hNe` in `timestamps`. -/
theorem latestPacketTime_mem (timestamps : Finset ℕ) (hNe : timestamps.Nonempty) :
    latestPacketTime timestamps hNe ∈ timestamps :=
  Finset.max'_mem timestamps hNe

/-- Every timestamp in `timestamps` is bounded above by `latestPacketTime timestamps hNe`. -/
theorem le_latestPacketTime (timestamps : Finset ℕ) (hNe : timestamps.Nonempty)
    {s : ℕ} (hs : s ∈ timestamps) : s ≤ latestPacketTime timestamps hNe :=
  Finset.le_max' timestamps s hs

/-- If every received packet timestamp satisfies `s ≤ t`, then
`latestPacketTime timestamps hNe ≤ t`. -/
theorem latestPacketTime_le (timestamps : Finset ℕ) (hNe : timestamps.Nonempty)
    {t : ℕ} (ht : ∀ s ∈ timestamps, s ≤ t) : latestPacketTime timestamps hNe ≤ t :=
  Finset.max'_le timestamps hNe t ht

/-- Effective shrunken planning horizon $N_i(t) = N - (t - t_m)$ after pruning $t - t_m$ stale
states from a horizon-$N$ packet sent at timestamp $t_m$. -/
def effectiveHorizon (N t tm : ℕ) : ℕ := N - (t - tm)

/-- Definitional unfolding of `effectiveHorizon`. -/
theorem effectiveHorizon_def (N t tm : ℕ) : effectiveHorizon N t tm = N - (t - tm) := rfl

/-- Pointwise evaluation of `effectiveHorizon`. -/
@[simp, grind =]
lemma effectiveHorizon_apply (N t tm : ℕ) : effectiveHorizon N t tm = N - (t - tm) := rfl

/-- The effective horizon never exceeds the nominal horizon: $N_i(t) \le N$. -/
theorem effectiveHorizon_le (N t tm : ℕ) : effectiveHorizon N t tm ≤ N :=
  Nat.sub_le N (t - tm)

/-- Horizon partition identity: when $t - t_m \le N$, $N_i(t) + (t - t_m) = N$. -/
theorem effectiveHorizon_add_eq (N t tm : ℕ) (hle : t - tm ≤ N) :
    effectiveHorizon N t tm + (t - tm) = N :=
  Nat.sub_add_cancel hle

/-- Horizon time-shift identity: when $t_m \le t$ and $t \le t_m + N$,
$N_i(t) + t = t_m + N$. -/
theorem effectiveHorizon_add_time_eq (N t tm : ℕ) (htm : tm ≤ t) (ht : t ≤ tm + N) :
    effectiveHorizon N t tm + t = tm + N := by
  rw [effectiveHorizon_apply]; omega

/-- When the packet is current ($t_m = t$), the effective horizon equals the full horizon $N$. -/
theorem effectiveHorizon_eq_self (N t tm : ℕ) (htm : tm = t) :
    effectiveHorizon N t tm = N := by
  subst htm; simp [effectiveHorizon_apply]

/-- When $0 < N$ and $t_m \le t$, `effectiveHorizon N t tm = N` if and only if $t_m = t$. -/
theorem effectiveHorizon_eq_self_iff (N t tm : ℕ) (hN : 0 < N) (htm : tm ≤ t) :
    effectiveHorizon N t tm = N ↔ tm = t := by
  rw [effectiveHorizon_apply]; omega

/-- Pruned leader trajectory packet obtained by deleting the first $t - t_m$ stale states from
$[x^*(t_m \mid t_m), \dots, x^*(t_m + N \mid t_m)]$, leaving
$[x^*(t \mid t_m), \dots, x^*(t_m + N \mid t_m)]$ indexed by `Fin (effectiveHorizon N t tm + 1)`. -/
def prunedPacket {α : Type*} {N : ℕ} (pkt : Fin (N + 1) → α) (t tm : ℕ) (hle : t - tm ≤ N) :
    Fin (effectiveHorizon N t tm + 1) → α :=
  fun k ↦ pkt ⟨(t - tm) + k.val,
    Nat.lt_succ_of_le ((Nat.le_sub_iff_add_le' hle).mp (Nat.lt_succ_iff.mp k.isLt))⟩

/-- Definitional unfolding of `prunedPacket`. -/
theorem prunedPacket_def {α : Type*} {N : ℕ} (pkt : Fin (N + 1) → α) (t tm : ℕ)
    (hle : t - tm ≤ N) :
    prunedPacket pkt t tm hle = fun k ↦ pkt ⟨(t - tm) + k.val,
      Nat.lt_succ_of_le ((Nat.le_sub_iff_add_le' hle).mp (Nat.lt_succ_iff.mp k.isLt))⟩ := rfl

/-- Pointwise indexing formula for `prunedPacket`: step `k` of the pruned packet equals step
`(t - tm) + k` of the original packet. -/
@[simp, grind =]
lemma prunedPacket_apply {α : Type*} {N : ℕ} (pkt : Fin (N + 1) → α) (t tm : ℕ)
    (hle : t - tm ≤ N) (k : Fin (effectiveHorizon N t tm + 1)) :
    prunedPacket pkt t tm hle k = pkt ⟨(t - tm) + k.val,
      Nat.lt_succ_of_le ((Nat.le_sub_iff_add_le' hle).mp (Nat.lt_succ_iff.mp k.isLt))⟩ := rfl

/-- Initial state of `prunedPacket` at index `0` equals `pkt ⟨t - tm, _⟩`, corresponding to
$x_{i-1}^*(t \mid t_m)$ when $t_m \le t$. -/
theorem prunedPacket_zero_eq {α : Type*} {N : ℕ} (pkt : Fin (N + 1) → α) (t tm : ℕ)
    (hle : t - tm ≤ N) :
    prunedPacket pkt t tm hle 0 = pkt ⟨t - tm, Nat.lt_succ_of_le hle⟩ := by
  rw [prunedPacket_apply]; simp

/-- Terminal state of `prunedPacket` at `Fin.last (effectiveHorizon N t tm)` equals
`pkt (Fin.last N)`, corresponding to $x_{i-1}^*(t_m + N \mid t_m)$. -/
theorem prunedPacket_last_eq {α : Type*} {N : ℕ} (pkt : Fin (N + 1) → α) (t tm : ℕ)
    (hle : t - tm ≤ N) :
    prunedPacket pkt t tm hle (Fin.last (effectiveHorizon N t tm)) = pkt (Fin.last N) := by
  rw [prunedPacket_apply]
  congr 1; ext; dsimp only [Fin.val_last]
  rw [Nat.add_comm, effectiveHorizon_add_eq N t tm hle]

/-- Indexing of `prunedPacket` on a time-indexed prediction map `j ↦ xPred (tm + j)` when
$t_m \le t$: entry `k` evaluates `xPred (t + k)`. -/
theorem prunedPacket_apply_pred {α : Type*} {N : ℕ} (xPred : ℕ → α) (t tm : ℕ)
    (htm : tm ≤ t) (hle : t - tm ≤ N) (k : Fin (effectiveHorizon N t tm + 1)) :
    prunedPacket (fun j : Fin (N + 1) ↦ xPred (tm + j.val)) t tm hle k =
      xPred (t + k.val) := by
  rw [prunedPacket_apply]; dsimp only
  rw [← Nat.add_assoc, Nat.add_sub_of_le htm]

end PacketPruning

/-! ### Discounted Communication Cost and Telescoping Cost-to-Go -/

section DiscountedCommunicationCost

/-- Discounted communication delay cost over horizon `N`:
$\sum_{k=0}^{N} \alpha^{N - k} \omega(k)$. -/
def discountedDelayCost (N : ℕ) (alpha : ℝ) (omega : Fin (N + 1) → ℝ) : ℝ :=
  ∑ k : Fin (N + 1), alpha ^ (N - k.val) * omega k

/-- Definitional unfolding of `discountedDelayCost`. -/
theorem discountedDelayCost_def (N : ℕ) (alpha : ℝ) (omega : Fin (N + 1) → ℝ) :
    discountedDelayCost N alpha omega =
      ∑ k : Fin (N + 1), alpha ^ (N - k.val) * omega k := rfl

/-- Nonnegativity of `discountedDelayCost` when `0 ≤ alpha` and `0 ≤ omega k` for all `k`. -/
theorem discountedDelayCost_nonneg {N : ℕ} {alpha : ℝ} {omega : Fin (N + 1) → ℝ}
    (halpha : 0 ≤ alpha) (homega : ∀ k : Fin (N + 1), 0 ≤ omega k) :
    0 ≤ discountedDelayCost N alpha omega := by
  rw [discountedDelayCost_def]
  exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (pow_nonneg halpha _) (homega k)

/-- Monotonicity of `discountedDelayCost` in `omega` when `0 ≤ alpha`. -/
theorem discountedDelayCost_mono {N : ℕ} {alpha : ℝ} {omega₁ omega₂ : Fin (N + 1) → ℝ}
    (halpha : 0 ≤ alpha) (hle : ∀ k : Fin (N + 1), omega₁ k ≤ omega₂ k) :
    discountedDelayCost N alpha omega₁ ≤ discountedDelayCost N alpha omega₂ := by
  rw [discountedDelayCost_def, discountedDelayCost_def]
  exact Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hle k) (pow_nonneg halpha _)

/-- For `0 ≤ alpha ≤ 1` and `0 ≤ omega`, the discounted delay cost is bounded above by the
undiscounted sum `∑ k : Fin (N + 1), omega k`. -/
theorem discountedDelayCost_le_sum {N : ℕ} {alpha : ℝ} {omega : Fin (N + 1) → ℝ}
    (halpha0 : 0 ≤ alpha) (halpha1 : alpha ≤ 1) (homega : ∀ k : Fin (N + 1), 0 ≤ omega k) :
    discountedDelayCost N alpha omega ≤ ∑ k : Fin (N + 1), omega k := by
  rw [discountedDelayCost_def]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  calc alpha ^ (N - k.val) * omega k
      ≤ 1 * omega k :=
        mul_le_mul_of_nonneg_right (pow_le_one₀ halpha0 halpha1) (homega k)
    _ = omega k := one_mul (omega k)

/-- Closed-form communication-aware cost-to-go sum from step `k` to `N`:
$\sum_{j=k}^{N} (\alpha^{j - k} \omega(j) + z(j))$. -/
def commCostToGoSum (N : ℕ) (alpha : ℝ) (omega z : Fin (N + 1) → ℝ)
    (k : Fin (N + 1)) : ℝ :=
  ∑ j ∈ Finset.Icc k.val N,
    if h : j < N + 1 then alpha ^ (j - k.val) * omega ⟨j, h⟩ + z ⟨j, h⟩ else 0

/-- Definitional unfolding of `commCostToGoSum`. -/
theorem commCostToGoSum_def (N : ℕ) (alpha : ℝ) (omega z : Fin (N + 1) → ℝ)
    (k : Fin (N + 1)) :
    commCostToGoSum N alpha omega z k = ∑ j ∈ Finset.Icc k.val N,
      if h : j < N + 1 then alpha ^ (j - k.val) * omega ⟨j, h⟩ + z ⟨j, h⟩ else 0 := rfl

/-- Terminal value of `commCostToGoSum` at `Fin.last N`. -/
@[simp]
theorem commCostToGoSum_last (N : ℕ) (alpha : ℝ) (omega z : Fin (N + 1) → ℝ) :
    commCostToGoSum N alpha omega z (Fin.last N) = omega (Fin.last N) + z (Fin.last N) := by
  rw [commCostToGoSum_def, Fin.val_last, Finset.Icc_self, Finset.sum_singleton,
    dite_eq_left (Nat.lt_succ_self N)]
  simp [Fin.last]

private lemma commCostToGoSum_castSucc_sub_succ (N : ℕ) (alpha : ℝ)
    (omega z : Fin (N + 1) → ℝ) (k : Fin N) :
    commCostToGoSum N alpha omega z k.castSucc - commCostToGoSum N alpha omega z k.succ =
      z k.castSucc + omega k.castSucc +
        (alpha - 1) * ∑ j ∈ Finset.Icc (k.val + 1) N,
          if h : j < N + 1 then alpha ^ (j - k.val - 1) * omega ⟨j, h⟩ else 0 := by
  rw [commCostToGoSum_def, commCostToGoSum_def]
  have hk_le : k.val ≤ N := Nat.le_of_lt k.isLt
  have hIcc : Finset.Icc k.castSucc.val N = insert k.val (Finset.Icc (k.val + 1) N) := by
    rw [Fin.val_castSucc, ← Finset.insert_Icc_add_one_left_eq_Icc hk_le]
  rw [hIcc, Finset.sum_insert (by simp)]
  have hk_lt : k.val < N + 1 := Nat.lt_succ_of_lt k.isLt
  rw [dite_eq_left hk_lt, Fin.val_castSucc, Nat.sub_self, pow_zero, one_mul]
  have hhead : (⟨k.val, hk_lt⟩ : Fin (N + 1)) = k.castSucc := rfl
  rw [hhead, Fin.val_succ, add_sub_assoc, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have htail :
      (∑ j ∈ Finset.Icc (k.val + 1) N,
        ((if h : j < N + 1 then alpha ^ (j - k.val) * omega ⟨j, h⟩ + z ⟨j, h⟩ else 0) -
         (if h : j < N + 1 then alpha ^ (j - (k.val + 1)) * omega ⟨j, h⟩ + z ⟨j, h⟩ else 0))) =
      ∑ j ∈ Finset.Icc (k.val + 1) N,
        (alpha - 1) * (if h : j < N + 1 then alpha ^ (j - k.val - 1) * omega ⟨j, h⟩ else 0) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_mem := Finset.mem_Icc.mp hj
    have hj_lt : j < N + 1 := Nat.lt_succ_of_le hj_mem.2
    rw [dite_eq_left hj_lt, dite_eq_left hj_lt, dite_eq_left hj_lt]
    have hexp : j - k.val = (j - k.val - 1) + 1 := by omega
    have hexp2 : j - (k.val + 1) = j - k.val - 1 := by omega
    rw [hexp2]
    nth_rw 1 [hexp]
    rw [pow_succ]
    ring
  rw [htail]; ring

/-- Repaired backward cost-to-go recurrence with corrected discount exponent $\alpha^{j - k - 1}$:
$q(N) = \omega(N) + z(N)$ and for $k < N$,
$q(k) = z(k) + \omega(k) + (\alpha - 1)\sum_{j=k+1}^N \alpha^{j - k - 1}\omega(j) + q(k + 1)$. -/
def commCostToGoCorr (N : ℕ) (alpha : ℝ) (omega z : Fin (N + 1) → ℝ)
    (k : Fin (N + 1)) : ℝ :=
  if hk : k.val = N then
    omega ⟨N, Nat.lt_succ_self N⟩ + z ⟨N, Nat.lt_succ_self N⟩
  else
    have hklt : k.val < N := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp k.isLt) hk
    z k + omega k +
      (alpha - 1) * (∑ j ∈ Finset.Icc (k.val + 1) N,
        if h : j < N + 1 then alpha ^ (j - k.val - 1) * omega ⟨j, h⟩ else 0) +
      commCostToGoCorr N alpha omega z ⟨k.val + 1, Nat.succ_lt_succ hklt⟩
termination_by N - k.val
decreasing_by omega

/-- Definitional unfolding of `commCostToGoCorr`. -/
theorem commCostToGoCorr_def (N : ℕ) (alpha : ℝ) (omega z : Fin (N + 1) → ℝ)
    (k : Fin (N + 1)) :
    commCostToGoCorr N alpha omega z k =
      if hk : k.val = N then
        omega ⟨N, Nat.lt_succ_self N⟩ + z ⟨N, Nat.lt_succ_self N⟩
      else
        have hklt : k.val < N := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp k.isLt) hk
        z k + omega k +
          (alpha - 1) * (∑ j ∈ Finset.Icc (k.val + 1) N,
            if h : j < N + 1 then alpha ^ (j - k.val - 1) * omega ⟨j, h⟩ else 0) +
          commCostToGoCorr N alpha omega z ⟨k.val + 1, Nat.succ_lt_succ hklt⟩ := by
  rw [commCostToGoCorr]

/-- Terminal base case of `commCostToGoCorr` at `Fin.last N`. -/
@[simp]
theorem commCostToGoCorr_last (N : ℕ) (alpha : ℝ) (omega z : Fin (N + 1) → ℝ) :
    commCostToGoCorr N alpha omega z (Fin.last N) =
      omega (Fin.last N) + z (Fin.last N) := by
  rw [commCostToGoCorr_def, dite_eq_left (Fin.val_last N)]; rfl

/-- Backward recurrence identity of `commCostToGoCorr` at `k.castSucc` for `k : Fin N`. -/
theorem commCostToGoCorr_castSucc (N : ℕ) (alpha : ℝ) (omega z : Fin (N + 1) → ℝ)
    (k : Fin N) :
    commCostToGoCorr N alpha omega z k.castSucc =
      z k.castSucc + omega k.castSucc +
        (alpha - 1) * (∑ j ∈ Finset.Icc (k.val + 1) N,
          if h : j < N + 1 then alpha ^ (j - k.val - 1) * omega ⟨j, h⟩ else 0) +
        commCostToGoCorr N alpha omega z k.succ := by
  conv_lhs => rw [commCostToGoCorr_def]
  simp only [Fin.val_castSucc]
  rw [dite_eq_right (Nat.ne_of_lt k.isLt)]
  rfl

/-- Exact telescoping theorem: the repaired backward recurrence `commCostToGoCorr` equals the
closed-form sum `commCostToGoSum` for all `N`, `alpha`, `omega`, `z`, and `k`. -/
theorem commCostToGoCorr_eq_sum (N : ℕ) (alpha : ℝ) (omega z : Fin (N + 1) → ℝ)
    (k : Fin (N + 1)) :
    commCostToGoCorr N alpha omega z k = commCostToGoSum N alpha omega z k := by
  induction k using Fin.reverseInduction with
  | last => rw [commCostToGoCorr_last, commCostToGoSum_last]
  | cast k ih =>
    rw [commCostToGoCorr_castSucc, ih]
    linarith [commCostToGoSum_castSucc_sub_succ N alpha omega z k]

/-- Literal printed backward cost-to-go recurrence from Section IV-B, Eq. (31) (`lmpc_cavs.tex`,
line 222), which carries exponent $\alpha^{j - k}$ instead of $\alpha^{j - k - 1}$ in the inner
sum. -/
def commCostToGoPrinted (N : ℕ) (alpha : ℝ) (omega z : Fin (N + 1) → ℝ)
    (k : Fin (N + 1)) : ℝ :=
  if hk : k.val = N then
    omega ⟨N, Nat.lt_succ_self N⟩ + z ⟨N, Nat.lt_succ_self N⟩
  else
    have hklt : k.val < N := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp k.isLt) hk
    z k + omega k +
      (alpha - 1) * (∑ j ∈ Finset.Icc (k.val + 1) N,
        if h : j < N + 1 then alpha ^ (j - k.val) * omega ⟨j, h⟩ else 0) +
      commCostToGoPrinted N alpha omega z ⟨k.val + 1, Nat.succ_lt_succ hklt⟩
termination_by N - k.val
decreasing_by omega

/-- Definitional unfolding of `commCostToGoPrinted`. -/
theorem commCostToGoPrinted_def (N : ℕ) (alpha : ℝ) (omega z : Fin (N + 1) → ℝ)
    (k : Fin (N + 1)) :
    commCostToGoPrinted N alpha omega z k =
      if hk : k.val = N then
        omega ⟨N, Nat.lt_succ_self N⟩ + z ⟨N, Nat.lt_succ_self N⟩
      else
        have hklt : k.val < N := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp k.isLt) hk
        z k + omega k +
          (alpha - 1) * (∑ j ∈ Finset.Icc (k.val + 1) N,
            if h : j < N + 1 then alpha ^ (j - k.val) * omega ⟨j, h⟩ else 0) +
          commCostToGoPrinted N alpha omega z ⟨k.val + 1, Nat.succ_lt_succ hklt⟩ := by
  rw [commCostToGoPrinted]

/-- Terminal base case of `commCostToGoPrinted` at `Fin.last N`. -/
@[simp]
theorem commCostToGoPrinted_last (N : ℕ) (alpha : ℝ) (omega z : Fin (N + 1) → ℝ) :
    commCostToGoPrinted N alpha omega z (Fin.last N) =
      omega (Fin.last N) + z (Fin.last N) := by
  rw [commCostToGoPrinted_def, dite_eq_left (Fin.val_last N)]; rfl

/-- Backward recurrence identity of `commCostToGoPrinted` at `k.castSucc` for `k : Fin N`. -/
theorem commCostToGoPrinted_castSucc (N : ℕ) (alpha : ℝ) (omega z : Fin (N + 1) → ℝ)
    (k : Fin N) :
    commCostToGoPrinted N alpha omega z k.castSucc =
      z k.castSucc + omega k.castSucc +
        (alpha - 1) * (∑ j ∈ Finset.Icc (k.val + 1) N,
          if h : j < N + 1 then alpha ^ (j - k.val) * omega ⟨j, h⟩ else 0) +
        commCostToGoPrinted N alpha omega z k.succ := by
  conv_lhs => rw [commCostToGoPrinted_def]
  simp only [Fin.val_castSucc]
  rw [dite_eq_right (Nat.ne_of_lt k.isLt)]
  rfl

private lemma commCostToGoPrinted_sub_corr_eq (N : ℕ) (alpha : ℝ)
    (omega z : Fin (N + 1) → ℝ) (k : Fin (N + 1)) :
    commCostToGoPrinted N alpha omega z k - commCostToGoCorr N alpha omega z k =
      (alpha - 1) * ∑ j ∈ Finset.Icc (k.val + 1) N,
        if h : j < N + 1 then (alpha ^ (j - k.val) - 1) * omega ⟨j, h⟩ else 0 := by
  induction k using Fin.reverseInduction with
  | last =>
    rw [commCostToGoPrinted_last, commCostToGoCorr_last, sub_self, Fin.val_last]
    have hIcc : Finset.Icc (N + 1) N = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hIcc, Finset.sum_empty, mul_zero]
  | cast k ih =>
    rw [commCostToGoPrinted_castSucc, commCostToGoCorr_castSucc, Fin.val_castSucc]
    have hstep :
        (z k.castSucc + omega k.castSucc +
          (alpha - 1) * ∑ j ∈ Finset.Icc (k.val + 1) N,
            (if h : j < N + 1 then alpha ^ (j - k.val) * omega ⟨j, h⟩ else 0) +
          commCostToGoPrinted N alpha omega z k.succ) -
        (z k.castSucc + omega k.castSucc +
          (alpha - 1) * ∑ j ∈ Finset.Icc (k.val + 1) N,
            (if h : j < N + 1 then alpha ^ (j - k.val - 1) * omega ⟨j, h⟩ else 0) +
          commCostToGoCorr N alpha omega z k.succ) =
        (alpha - 1) * (∑ j ∈ Finset.Icc (k.val + 1) N,
          ((if h : j < N + 1 then alpha ^ (j - k.val) * omega ⟨j, h⟩ else 0) -
           (if h : j < N + 1 then alpha ^ (j - k.val - 1) * omega ⟨j, h⟩ else 0))) +
        (commCostToGoPrinted N alpha omega z k.succ -
          commCostToGoCorr N alpha omega z k.succ) := by
      rw [Finset.sum_sub_distrib]; ring
    rw [hstep, ih, Fin.val_succ]
    have hIcc : Finset.Icc (k.val + 1) N = insert (k.val + 1) (Finset.Icc (k.val + 1 + 1) N) :=
      (Finset.insert_Icc_add_one_left_eq_Icc k.isLt).symm
    have hzero_head :
        (if h : k.val + 1 < N + 1 then
          (alpha ^ (k.val + 1 - k.val - 1) - 1) * omega ⟨k.val + 1, h⟩ else 0) = 0 := by
      rw [dite_eq_left (Nat.succ_lt_succ k.isLt), Nat.add_sub_cancel_left, Nat.sub_self,
        pow_zero, sub_self, zero_mul]
    have hpad :
        (∑ j ∈ Finset.Icc (k.val + 1 + 1) N,
          if h : j < N + 1 then (alpha ^ (j - (k.val + 1)) - 1) * omega ⟨j, h⟩ else 0) =
        ∑ j ∈ Finset.Icc (k.val + 1) N,
          if h : j < N + 1 then (alpha ^ (j - k.val - 1) - 1) * omega ⟨j, h⟩ else 0 := by
      have hsub :
          (∑ j ∈ Finset.Icc (k.val + 1 + 1) N,
            if h : j < N + 1 then (alpha ^ (j - (k.val + 1)) - 1) * omega ⟨j, h⟩ else 0) =
          ∑ j ∈ Finset.Icc (k.val + 1 + 1) N,
            if h : j < N + 1 then (alpha ^ (j - k.val - 1) - 1) * omega ⟨j, h⟩ else 0 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hexp : j - (k.val + 1) = j - k.val - 1 := by omega
        simp_rw [hexp]
      rw [hsub, hIcc, Finset.sum_insert (by simp), hzero_head, zero_add]
    rw [hpad, ← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_lt : j < N + 1 := Nat.lt_succ_of_le (Finset.mem_Icc.mp hj).2
    rw [dite_eq_left hj_lt, dite_eq_left hj_lt, dite_eq_left hj_lt, dite_eq_left hj_lt]
    ring

/-- Exact residual formula comparing the printed backward recurrence `commCostToGoPrinted` with
the closed-form sum `commCostToGoSum`. -/
theorem commCostToGoPrinted_sub_sum_eq (N : ℕ) (alpha : ℝ)
    (omega z : Fin (N + 1) → ℝ) (k : Fin (N + 1)) :
    commCostToGoPrinted N alpha omega z k - commCostToGoSum N alpha omega z k =
      (alpha - 1) * ∑ j ∈ Finset.Icc (k.val + 1) N,
        if h : j < N + 1 then (alpha ^ (j - k.val) - 1) * omega ⟨j, h⟩ else 0 := by
  rw [← commCostToGoCorr_eq_sum]
  exact commCostToGoPrinted_sub_corr_eq N alpha omega z k

/-- Strict overestimation theorem: for `0 < alpha < 1`, `k.val < N`, nonnegative `omega`, and
strictly positive `omega ⟨k.val + 1, _⟩`, the closed-form cost-to-go sum `commCostToGoSum` is
strictly smaller than the literal printed recurrence `commCostToGoPrinted`. -/
theorem commCostToGoSum_lt_commCostToGoPrinted (N : ℕ) (alpha : ℝ)
    (omega z : Fin (N + 1) → ℝ) (k : Fin (N + 1))
    (halpha0 : 0 < alpha) (halpha1 : alpha < 1) (hk : k.val < N)
    (homega : ∀ j : Fin (N + 1), 0 ≤ omega j)
    (hpos : 0 < omega ⟨k.val + 1, Nat.succ_lt_succ hk⟩) :
    commCostToGoSum N alpha omega z k < commCostToGoPrinted N alpha omega z k := by
  rw [← sub_pos, commCostToGoPrinted_sub_sum_eq]
  have hneg_sum :
      0 < ∑ j ∈ Finset.Icc (k.val + 1) N,
        -(if h : j < N + 1 then (alpha ^ (j - k.val) - 1) * omega ⟨j, h⟩ else 0) := by
    refine Finset.sum_pos' (fun j hj ↦ ?_) ⟨k.val + 1, Finset.mem_Icc.mpr ⟨le_rfl, hk⟩, ?_⟩
    · have hj_mem := Finset.mem_Icc.mp hj
      have hj_lt : j < N + 1 := Nat.lt_succ_of_le hj_mem.2
      rw [dite_eq_left hj_lt]
      have hpow : alpha ^ (j - k.val) ≤ 1 := pow_le_one₀ halpha0.le halpha1.le
      nlinarith [homega ⟨j, hj_lt⟩]
    · have hk1_lt : k.val + 1 < N + 1 := Nat.succ_lt_succ hk
      rw [dite_eq_left hk1_lt, Nat.add_sub_cancel_left, pow_one]
      nlinarith
  rw [Finset.sum_neg_distrib] at hneg_sum
  nlinarith

end DiscountedCommunicationCost

/-! ### Dead-Zone Obstacle Exclusion and Branch-and-Bound Complexity -/

section DeadZoneAndComplexity

/-- Time-varying communication dead-zone avoidance predicate $x_i(k \mid t) \notin
\mathcal{O}_i^{\mathrm{d}_t}$ for all $k \in \{0, \dots, N\}$. -/
def IsDeadZoneFree {n N : ℕ} (deadZone : Fin (N + 1) → Set (EuclideanSpace ℝ (Fin n)))
    (x : Fin (N + 1) → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ k : Fin (N + 1), x k ∉ deadZone k

/-- Definitional unfolding of `IsDeadZoneFree`. -/
theorem isDeadZoneFree_def {n N : ℕ} (deadZone : Fin (N + 1) → Set (EuclideanSpace ℝ (Fin n)))
    (x : Fin (N + 1) → EuclideanSpace ℝ (Fin n)) :
    IsDeadZoneFree deadZone x = (∀ k : Fin (N + 1), x k ∉ deadZone k) := rfl

/-- Pointwise equivalence for `IsDeadZoneFree`. -/
@[simp, grind =]
lemma isDeadZoneFree_iff {n N : ℕ} {deadZone : Fin (N + 1) → Set (EuclideanSpace ℝ (Fin n))}
    {x : Fin (N + 1) → EuclideanSpace ℝ (Fin n)} :
    IsDeadZoneFree deadZone x ↔ ∀ k : Fin (N + 1), x k ∉ deadZone k := Iff.rfl

/-- Adding the communication dead-zone constraint narrows the feasible MPC control set:
every dead-zone-free feasible control is feasible for the nominal MPC specification. -/
theorem deadZone_narrows_feasibleSet {n m d N : ℕ} (spec : CavMpcSpec n m d N)
    (deadZone : Fin (N + 1) → Set (EuclideanSpace ℝ (Fin n))) :
    {u | IsCavMpcFeasible spec u ∧ IsDeadZoneFree deadZone (horizonStates spec u)} ⊆
      {u | IsCavMpcFeasible spec u} :=
  fun _ hu ↦ hu.1

/-- Enlarging the communication dead-zone obstacle sets shrinks the admissible control set. -/
theorem deadZone_anti_feasibleSet {n m d N : ℕ} (spec : CavMpcSpec n m d N)
    {dz₁ dz₂ : Fin (N + 1) → Set (EuclideanSpace ℝ (Fin n))}
    (hsub : ∀ k : Fin (N + 1), dz₁ k ⊆ dz₂ k) :
    {u | IsCavMpcFeasible spec u ∧ IsDeadZoneFree dz₂ (horizonStates spec u)} ⊆
      {u | IsCavMpcFeasible spec u ∧ IsDeadZoneFree dz₁ (horizonStates spec u)} :=
  fun _ ⟨hfeas, hdz⟩ ↦ ⟨hfeas, fun k hmem ↦ hdz k (hsub k hmem)⟩

/-- Strict narrowing of the feasible control set whenever some feasible control trajectory enters
`deadZone` at some horizon step. -/
theorem deadZone_ssubset_feasibleSet_of_exists {n m d N : ℕ} (spec : CavMpcSpec n m d N)
    (deadZone : Fin (N + 1) → Set (EuclideanSpace ℝ (Fin n)))
    (hex : ∃ u, IsCavMpcFeasible spec u ∧ ¬ IsDeadZoneFree deadZone (horizonStates spec u)) :
    {u | IsCavMpcFeasible spec u ∧ IsDeadZoneFree deadZone (horizonStates spec u)} ⊂
      {u | IsCavMpcFeasible spec u} := by
  refine ⟨deadZone_narrows_feasibleSet spec deadZone, fun hsup ↦ ?_⟩
  obtain ⟨u, hfeas, hnot⟩ := hex
  exact hnot (hsup hfeas).2

/-- Worst-case Branch-and-Bound computational work for full-horizon LMPC with `L` outer iterations,
horizon `N`, state dimension `n`, input dimension `m`, and interior-point tolerance `eps`:
$2^{(L - 1) N} (n + m) N \log(1 / \epsilon)$. -/
noncomputable def fullHorizonBBWork (L N n m : ℕ) (eps : ℝ) : ℝ :=
  (2 : ℝ) ^ ((L - 1) * N) * ((n + m : ℕ) : ℝ) * (N : ℝ) * Real.log (1 / eps)

/-- Definitional unfolding of `fullHorizonBBWork`. -/
theorem fullHorizonBBWork_def (L N n m : ℕ) (eps : ℝ) :
    fullHorizonBBWork L N n m eps =
      (2 : ℝ) ^ ((L - 1) * N) * ((n + m : ℕ) : ℝ) * (N : ℝ) * Real.log (1 / eps) := rfl

/-- Worst-case Branch-and-Bound computational work per outer iteration for Short-Range LMPC with
shortened horizon `nu`:
$2^{(L - 1) N} (n + m) \nu (N - \nu) \log(1 / \epsilon)$. -/
noncomputable def shortRangeBBWork (L N nu n m : ℕ) (eps : ℝ) : ℝ :=
  (2 : ℝ) ^ ((L - 1) * N) * ((n + m : ℕ) : ℝ) * (nu : ℝ) * ((N - nu : ℕ) : ℝ) *
    Real.log (1 / eps)

/-- Definitional unfolding of `shortRangeBBWork`. -/
theorem shortRangeBBWork_def (L N nu n m : ℕ) (eps : ℝ) :
    shortRangeBBWork L N nu n m eps =
      (2 : ℝ) ^ ((L - 1) * N) * ((n + m : ℕ) : ℝ) * (nu : ℝ) * ((N - nu : ℕ) : ℝ) *
        Real.log (1 / eps) := rfl

/-- Exact multiplicative ratio between `shortRangeBBWork` and `fullHorizonBBWork` when `0 < N`:
$\mathrm{shortRangeBBWork} = \frac{\nu (N - \nu)}{N} \cdot \mathrm{fullHorizonBBWork}$. -/
theorem shortRangeBBWork_eq_ratio_mul_fullHorizonBBWork
    (L N nu n m : ℕ) (eps : ℝ) (hN : 0 < N) :
    shortRangeBBWork L N nu n m eps =
      (((nu : ℝ) * ((N - nu : ℕ) : ℝ)) / (N : ℝ)) * fullHorizonBBWork L N n m eps := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [shortRangeBBWork_def, fullHorizonBBWork_def]
  field_simp

/-- Comparison criterion between single-sweep short-range B&B work and full-horizon B&B work:
under `0 < n + m` and `0 < eps < 1`, `shortRangeBBWork ≤ fullHorizonBBWork` holds if and only if
`nu * (N - nu) ≤ N`. -/
theorem shortRangeBBWork_le_fullHorizonBBWork_iff
    (L N nu n m : ℕ) (eps : ℝ)
    (hnm : 0 < n + m) (heps0 : 0 < eps) (heps1 : eps < 1) :
    shortRangeBBWork L N nu n m eps ≤ fullHorizonBBWork L N n m eps ↔ nu * (N - nu) ≤ N := by
  rw [shortRangeBBWork_def, fullHorizonBBWork_def]
  have hlog : 0 < Real.log (1 / eps) := Real.log_pos (one_lt_one_div heps0 heps1)
  have hnm_pos : (0 : ℝ) < ((n + m : ℕ) : ℝ) := Nat.cast_pos.mpr hnm
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ ((L - 1) * N) := by positivity
  let C : ℝ := (2 : ℝ) ^ ((L - 1) * N) * ((n + m : ℕ) : ℝ) * Real.log (1 / eps)
  have hC : 0 < C := mul_pos (mul_pos hpow_pos hnm_pos) hlog
  have hL :
      (2 : ℝ) ^ ((L - 1) * N) * ((n + m : ℕ) : ℝ) * (nu : ℝ) * ((N - nu : ℕ) : ℝ) *
        Real.log (1 / eps) = C * ((nu * (N - nu) : ℕ) : ℝ) := by
    rw [Nat.cast_mul]; dsimp only [C]; ring
  have hR :
      (2 : ℝ) ^ ((L - 1) * N) * ((n + m : ℕ) : ℝ) * (N : ℝ) * Real.log (1 / eps) =
        C * (N : ℝ) := by
    dsimp only [C]; ring
  rw [hL, hR, mul_le_mul_iff_right₀ hC, Nat.cast_le]

private lemma two_pow_pred_mul_bounds (L N : ℕ) :
    (1 / (2 : ℝ) ^ N) * (2 : ℝ) ^ (L * N) ≤ (2 : ℝ) ^ ((L - 1) * N) ∧
      (2 : ℝ) ^ ((L - 1) * N) ≤ (2 : ℝ) ^ (L * N) := by
  refine ⟨?_, ?_⟩
  · rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity), ← pow_add]
    refine pow_le_pow_right₀ (by norm_num) ?_
    cases L with
    | zero => simp
    | succ k => simp [Nat.succ_mul]
  · exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right N (Nat.sub_le L 1))

private lemma pow_pred_mul_work_bounds (N : ℕ) {W : ℝ} (hW : 0 < W) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ L : ℕ,
      c₁ * (2 : ℝ) ^ (L * N) ≤ (2 : ℝ) ^ ((L - 1) * N) * W ∧
      (2 : ℝ) ^ ((L - 1) * N) * W ≤ c₂ * (2 : ℝ) ^ (L * N) := by
  refine ⟨W / (2 : ℝ) ^ N, W, div_pos hW (by positivity), hW, fun L ↦ ?_⟩
  obtain ⟨hlo, hhi⟩ := two_pow_pred_mul_bounds L N
  rw [mul_comm W ((2 : ℝ) ^ (L * N))]
  refine ⟨?_, mul_le_mul_of_nonneg_right hhi hW.le⟩
  calc (W / (2 : ℝ) ^ N) * (2 : ℝ) ^ (L * N)
      = ((1 / (2 : ℝ) ^ N) * (2 : ℝ) ^ (L * N)) * W := by ring
    _ ≤ (2 : ℝ) ^ ((L - 1) * N) * W := mul_le_mul_of_nonneg_right hlo hW.le

/-- Rigorous $\Theta(2^{LN})$ scaling bounds in `L` for `fullHorizonBBWork`: there exist constants
`0 < c₁` and `0 < c₂` independent of `L` such that
`c₁ * 2 ^ (L * N) ≤ fullHorizonBBWork L N n m eps ≤ c₂ * 2 ^ (L * N)` for all `L : ℕ`. -/
theorem fullHorizonBBWork_bounds_two_pow
    (N n m : ℕ) (eps : ℝ)
    (hN : 0 < N) (hnm : 0 < n + m) (heps0 : 0 < eps) (heps1 : eps < 1) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ L : ℕ,
      c₁ * (2 : ℝ) ^ (L * N) ≤ fullHorizonBBWork L N n m eps ∧
      fullHorizonBBWork L N n m eps ≤ c₂ * (2 : ℝ) ^ (L * N) := by
  have hW : 0 < ((n + m : ℕ) : ℝ) * (N : ℝ) * Real.log (1 / eps) :=
    mul_pos (mul_pos (Nat.cast_pos.mpr hnm) (Nat.cast_pos.mpr hN))
      (Real.log_pos (one_lt_one_div heps0 heps1))
  simpa only [fullHorizonBBWork_def, mul_assoc] using pow_pred_mul_work_bounds N hW

/-- Rigorous $\Theta(2^{LN})$ scaling bounds in `L` for `shortRangeBBWork`: for `0 < nu < N`,
`0 < n + m`, and `0 < eps < 1`, there exist constants `0 < c₁` and `0 < c₂` independent of `L`
such that `c₁ * 2 ^ (L * N) ≤ shortRangeBBWork L N nu n m eps ≤ c₂ * 2 ^ (L * N)` for all `L : ℕ`.
-/
theorem shortRangeBBWork_bounds_two_pow
    (N nu n m : ℕ) (eps : ℝ)
    (hnu0 : 0 < nu) (hnuN : nu < N) (hnm : 0 < n + m)
    (heps0 : 0 < eps) (heps1 : eps < 1) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ L : ℕ,
      c₁ * (2 : ℝ) ^ (L * N) ≤ shortRangeBBWork L N nu n m eps ∧
      shortRangeBBWork L N nu n m eps ≤ c₂ * (2 : ℝ) ^ (L * N) := by
  have hW :
      0 < ((n + m : ℕ) : ℝ) * (nu : ℝ) * ((N - nu : ℕ) : ℝ) * Real.log (1 / eps) :=
    mul_pos (mul_pos (mul_pos (Nat.cast_pos.mpr hnm) (Nat.cast_pos.mpr hnu0))
      (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hnuN))) (Real.log_pos (one_lt_one_div heps0 heps1))
  simpa only [shortRangeBBWork_def, mul_assoc] using pow_pred_mul_work_bounds N hW

end DeadZoneAndComplexity

/-! ### Concrete Non-Degenerate Channel and Telescoping Witness -/

section Witness

private lemma fin3_forall_check (P : Fin 3 → Prop) : (∀ k : Fin 3, P k) ↔ P 0 ∧ P 1 ∧ P 2 := by
  rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ]; simp

private lemma channel_witness_ttc_check {xEgo xLead : EuclideanSpace ℝ (Fin 4)}
    (pos : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 2))
    (vel : EuclideanSpace ℝ (Fin 4) → ℝ)
    (h : 2 * (vel xEgo - vel xLead) ≤ |(pos xEgo - pos xLead) 0|) :
    ((2 : ℝ) : WithTop ℝ) ≤ timeToCollision pos vel xEgo xLead := by
  rw [timeToCollision_ge_coe_iff _ _ _ _ (by norm_num : (0 : ℝ) < 2)]
  exact h.trans (by simpa [Real.norm_eq_abs] using
    PiLp.norm_apply_le (pos xEgo - pos xLead) (0 : Fin 2))

private lemma witness_spec_feasible (spec : CavMpcSpec 4 2 2 2)
    (humin : spec.uMin = WithLp.toLp 2 ![-6, -1])
    (humax : spec.uMax = WithLp.toLp 2 ![6, 1])
    (accel : ℝ) (ha0 : -6 ≤ accel) (ha1 : accel ≤ 6)
    (x : Fin 3 → EuclideanSpace ℝ (Fin 4))
    (hx0 : x 0 = spec.xInit)
    (hxstep : ∀ k : Fin 2,
      x k.succ = spec.step (x k.castSucc) (WithLp.toLp 2 ![accel, 0]))
    (httc : ∀ k : Fin 3,
      ((spec.ttcMin k : ℝ) : WithTop ℝ) ≤ timeToCollision spec.pos spec.vel (x k) (spec.xLead k))
    (hxbox : ∀ k : Fin 3, InBox spec.xMin spec.xMax (x k)) :
    let u : Fin 3 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![accel, 0]
    x = horizonStates spec u ∧ IsCavMpcFeasible spec u := by
  intro u
  have hubox : ∀ k : Fin 3, InBox spec.uMin spec.uMax (u k) := fun k i ↦ by
    rw [humin, humax]
    fin_cases i
    · simp only [u, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      exact ⟨ha0, ha1⟩
    · simp only [u, Fin.mk_one, Fin.isValue, Matrix.cons_val_one]
      norm_num
  exact ⟨(eq_horizonStates_iff spec u x).mp ⟨hx0, hxstep⟩,
    (isCavMpcFeasible_iff_exists_trajectory spec u).mpr ⟨x, hx0, hxstep, httc, hxbox, hubox⟩⟩

/-- Concrete non-degenerate intended-domain witness for Section IV-B:
- packet delivery rate `pdr = 4 / 9` and step `dt = 1 / 5` quantized into bucket `j = 11`;
- nonempty packet timestamp set `{1, 3, 4}` at time `t = 5` yielding latest timestamp `tm = 4 < 5`,
  strictly shortened horizon `effectiveHorizon 3 5 4 = 2 < 3`, and stale-state pruning on a 4D
  platoon trajectory;
- discount factor `alpha = 1 / 2` and positive delays where `commCostToGoCorr` telescopes to
  `commCostToGoSum` while `commCostToGoSum < commCostToGoPrinted`;
- 4-state, 2-input kinematic bicycle MPC specification with a nonempty dead-zone-free feasible
  control set strictly contained in the nominal feasible set, alongside positive $\Theta(2^{LN})$
  Branch-and-Bound complexity values. -/
theorem uncertainChannel_witness_nonempty :
    ∃ (pdr dt : ℝ) (j : ℕ) (timestamps : Finset ℕ) (hNe : timestamps.Nonempty)
      (t N : ℕ) (hle : t - latestPacketTime timestamps hNe ≤ N)
      (pkt : Fin (N + 1) → EuclideanSpace ℝ (Fin 4))
      (alpha : ℝ) (omega z : Fin (N + 1) → ℝ)
      (spec : CavMpcSpec 4 2 2 2)
      (deadZone : Fin 3 → Set (EuclideanSpace ℝ (Fin 4)))
      (uFree : Fin 3 → EuclideanSpace ℝ (Fin 2)),
      0 < pdr ∧ pdr < 1 ∧ 0 < dt ∧
      delayBucket dt (packetDeliveryTime pdr) = j ∧
      (j : ℝ) * dt ≤ packetDeliveryTime pdr ∧
      packetDeliveryTime pdr < ((j + 1 : ℕ) : ℝ) * dt ∧
      latestPacketTime timestamps hNe < t ∧
      effectiveHorizon N t (latestPacketTime timestamps hNe) < N ∧
      prunedPacket pkt t (latestPacketTime timestamps hNe) hle 0 =
        pkt ⟨t - latestPacketTime timestamps hNe, Nat.lt_succ_of_le hle⟩ ∧
      0 < alpha ∧ alpha < 1 ∧ (∀ k, 0 < omega k) ∧
      commCostToGoCorr N alpha omega z 0 = commCostToGoSum N alpha omega z 0 ∧
      commCostToGoSum N alpha omega z 0 < commCostToGoPrinted N alpha omega z 0 ∧
      uFree ∈ {u | IsCavMpcFeasible spec u ∧ IsDeadZoneFree deadZone (horizonStates spec u)} ∧
      {u | IsCavMpcFeasible spec u ∧ IsDeadZoneFree deadZone (horizonStates spec u)} ⊂
        {u | IsCavMpcFeasible spec u} ∧
      0 < fullHorizonBBWork 2 N 4 2 (1 / 100) ∧
      0 < shortRangeBBWork 2 N 2 4 2 (1 / 100) := by
  let pdr : ℝ := 4 / 9; let dt : ℝ := 1 / 5
  let timestamps : Finset ℕ := {1, 3, 4}
  have hNe : timestamps.Nonempty := ⟨4, by simp [timestamps]⟩
  have htm_eq : latestPacketTime timestamps hNe = 4 := by
    refine le_antisymm (latestPacketTime_le timestamps hNe fun s hs ↦ ?_)
      (le_latestPacketTime timestamps hNe (by simp [timestamps]))
    simp only [timestamps, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl <;> omega
  have hle : 5 - latestPacketTime timestamps hNe ≤ 3 := by rw [htm_eq]; norm_num
  let pkt : Fin 4 → EuclideanSpace ℝ (Fin 4) :=
    ![WithLp.toLp 2 ![46, 0, 0, 20], WithLp.toLp 2 ![50, 0, 0, 20],
      WithLp.toLp 2 ![54, 0, 0, 20], WithLp.toLp 2 ![58, 0, 0, 20]]
  let alpha : ℝ := 1 / 2
  let omega : Fin 4 → ℝ := ![1, 2, 3, 4]; let z : Fin 4 → ℝ := ![1, 1, 1, 1]
  let stepFn : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 4) :=
    fun x u ↦ WithLp.toLp 2 ![x 0 + (1 / 5 : ℝ) * x 3, x 1, x 2, x 3 + (1 / 5 : ℝ) * u 0]
  let posFn : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 2) :=
    fun x ↦ WithLp.toLp 2 ![x 0, x 1]
  let velFn : EuclideanSpace ℝ (Fin 4) → ℝ := fun x ↦ x 3
  let xLead3 : Fin 3 → EuclideanSpace ℝ (Fin 4) :=
    ![WithLp.toLp 2 ![50, 0, 0, 20], WithLp.toLp 2 ![54, 0, 0, 20],
      WithLp.toLp 2 ![58, 0, 0, 20]]
  let spec : CavMpcSpec 4 2 2 2 :=
    { step := stepFn, pos := posFn, vel := velFn,
      xInit := WithLp.toLp 2 ![10, 0, 0, 25], xLead := xLead3, xRef := xLead3,
      P1 := 1, P2 := 1, P3 := 1, Q := fun _ ↦ 0, ttcMin := fun _ ↦ 2,
      xMin := WithLp.toLp 2 ![0, -5, -1, 0], xMax := WithLp.toLp 2 ![100, 5, 1, 35],
      uMin := WithLp.toLp 2 ![-6, -1], uMax := WithLp.toLp 2 ![6, 1] }
  let deadZone : Fin 3 → Set (EuclideanSpace ℝ (Fin 4)) :=
    fun _ ↦ {x | (1978 / 100 : ℝ) ≤ x 0 ∧ x 0 ≤ 25}
  have hj : delayBucket dt (packetDeliveryTime pdr) = 11 := by
    symm; refine delayBucket_unique ?_ ?_ <;> norm_num [pdr, dt, packetDeliveryTime_def]
  have hspec := delayBucket_spec (by norm_num : 0 < dt)
    (packetDeliveryTime_pos (by norm_num : 0 < pdr)).le
  rw [hj] at hspec
  have homega_pos : ∀ k : Fin 4, 0 < omega k := fun k ↦ by fin_cases k <;> norm_num [omega]
  have hlt_cost := commCostToGoSum_lt_commCostToGoPrinted 3 alpha omega z 0
    (by norm_num : 0 < alpha) (by norm_num : alpha < 1) (Nat.zero_lt_succ 2)
    (fun k ↦ (homega_pos k).le) (by norm_num [omega])
  let uFree : Fin 3 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![-6, 0]
  let xFree : Fin 3 → EuclideanSpace ℝ (Fin 4) :=
    ![WithLp.toLp 2 ![10, 0, 0, 25], WithLp.toLp 2 ![15, 0, 0, 23.8],
      WithLp.toLp 2 ![19.76, 0, 0, 22.6]]
  obtain ⟨hxFree_eq, huFree_feas⟩ :=
    witness_spec_feasible spec rfl rfl (-6) (by norm_num) (by norm_num) xFree rfl
      (fun k ↦ by fin_cases k <;> (ext i; fin_cases i <;> norm_num [xFree, spec, stepFn]))
      (by rw [fin3_forall_check]; refine ⟨channel_witness_ttc_check posFn velFn ?_,
        channel_witness_ttc_check posFn velFn ?_, channel_witness_ttc_check posFn velFn ?_⟩ <;>
        (simp [posFn, velFn, xFree, spec, xLead3]; norm_num))
      (by rw [fin3_forall_check]; refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩ <;>
        (fin_cases i <;> simp [xFree, spec] <;> norm_num))
  have huFree_dz : IsDeadZoneFree deadZone (horizonStates spec uFree) := by
    rw [isDeadZoneFree_iff, ← hxFree_eq, fin3_forall_check]
    refine ⟨?_, ?_, ?_⟩ <;> (simp [deadZone, xFree]; norm_num)
  let uBlocked : Fin 3 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![-5, 0]
  let xBlocked : Fin 3 → EuclideanSpace ℝ (Fin 4) :=
    ![WithLp.toLp 2 ![10, 0, 0, 25], WithLp.toLp 2 ![15, 0, 0, 24],
      WithLp.toLp 2 ![19.8, 0, 0, 23]]
  obtain ⟨hxBlocked_eq, huBlocked_feas⟩ :=
    witness_spec_feasible spec rfl rfl (-5) (by norm_num) (by norm_num) xBlocked rfl
      (fun k ↦ by fin_cases k <;> (ext i; fin_cases i <;> norm_num [xBlocked, spec, stepFn]))
      (by rw [fin3_forall_check]; refine ⟨channel_witness_ttc_check posFn velFn ?_,
        channel_witness_ttc_check posFn velFn ?_, channel_witness_ttc_check posFn velFn ?_⟩ <;>
        (simp [posFn, velFn, xBlocked, spec, xLead3]; norm_num))
      (by rw [fin3_forall_check]; refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩ <;>
        (fin_cases i <;> simp [xBlocked, spec] <;> norm_num))
  have huBlocked_not_dz : ¬ IsDeadZoneFree deadZone (horizonStates spec uBlocked) := by
    rw [isDeadZoneFree_iff, ← hxBlocked_eq, not_forall]
    refine ⟨2, ?_⟩
    simp only [deadZone, xBlocked, Set.mem_ofPred_eq, not_not, Matrix.cons_val_two]
    norm_num
  refine ⟨pdr, dt, 11, timestamps, hNe, 5, 3, hle, pkt, alpha, omega, z, spec, deadZone, uFree,
    by norm_num [pdr], by norm_num [pdr], by norm_num [dt], hj, hspec.1, hspec.2,
    by rw [htm_eq]; omega, by rw [htm_eq, effectiveHorizon_apply]; omega,
    prunedPacket_zero_eq pkt 5 (latestPacketTime timestamps hNe) hle,
    by norm_num [alpha], by norm_num [alpha], homega_pos,
    commCostToGoCorr_eq_sum 3 alpha omega z 0, hlt_cost, ⟨huFree_feas, huFree_dz⟩,
    deadZone_ssubset_feasibleSet_of_exists spec deadZone
      ⟨uBlocked, huBlocked_feas, huBlocked_not_dz⟩,
    by rw [fullHorizonBBWork_def]; positivity, by rw [shortRangeBBWork_def]; positivity⟩

end Witness

end Papers.arxiv_1908_02879
