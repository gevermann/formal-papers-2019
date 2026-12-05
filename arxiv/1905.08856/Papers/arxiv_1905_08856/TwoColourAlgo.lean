module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anne-Laure Ehresmann, Manuel Lafond, Lata
   Narayanan, Jaroslav Opatrny, "Distributed Pattern Formation in a Ring", arXiv:1905.08856,
   https://arxiv.org/abs/1905.08856. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1905_08856.Model
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Two-Colour Algorithms (Algorithms 1 & 2) and Order Preservation (Lemma 2.1)

Formalizes the two-colour setup, Algorithm 1,
Algorithm 2, exact per-window blue-agent movement and block-count
updates, cyclic and linear order preservation of blue agents (Lemma 2.1, ),
and rotational equivariance of Algorithm 2 under cyclic block relabeling.

## Main definitions

- `IsValidTwo`, `SatisfiesTwo`, `minBlueReq`, `surplus`: two-colour setup and surplus $y_i$.
- `transferAmount`, `cappedWindowPerm`, `algo1WindowPerm`: Algorithm 1 window step.
- `cappedRoundPerm`, `cappedStep`, `cappedRunFrom`, `algo2RoundPerm`, `algo2Step`,
  `algo2RunFrom`, `algo2Run`: Algorithm 2 round step and iterated execution.
- `ringIdx`, `CyclicOrder`: clockwise linear index and cyclic order on the ring.

## Main results

- `blueCount_cappedStep_windowLeft`, `blueCount_cappedStep_windowRight`,
  `blueCount_cappedStep_outside`: exact per-block blue count update in one round.
- `lemma_order_preserving`: Lemma 2.1, cyclic clockwise order of blue
  agents is preserved by every round of Algorithm 2.
- `cappedRoundPerm_blue_strictMono_linear`: strict linear order preservation of blue agents
  whenever no swap occurs across `[S_{k-1} | S_0]`.
- `rotateConfig_cappedRunFrom`, `rotateConfig_algo2RunFrom`: rotational equivariance.
-/

public section

namespace Papers.arxiv_1905_08856

/-! ### Two-colour setup, minimum requirement $n_b^*$, and surplus $y_i$ -/

/-- Validity of an initial two-colour configuration `C` for desired blue counts `nb`
(with `nr j = p - nb j`). -/
def IsValidTwo {k p : ℕ} (nb : Fin k → ℕ) (C : Config k p TwoColour) : Prop :=
  (∀ j : Fin k, nb j ≤ p) ∧ totalBlue C = ∑ j : Fin k, nb j

/-- Goal predicate for two-colour Problem P1: every block `j` has `n_b(S_j) = n_b(j)`
(which implies `n_r(S_j) = p - n_b(j) = n_r(j)`). -/
def SatisfiesTwo {k p : ℕ} (nb : Fin k → ℕ) (C : Config k p TwoColour) : Prop :=
  ∀ j : Fin k, blueCount (C j) = nb j

/-- Minimum desired number of blue agents across all blocks ($n_b^* = \min_j n_b(j)$). -/
def minBlueReq {k : ℕ} (nb : Fin k → ℕ) : ℕ :=
  if h : (Finset.univ : Finset (Fin k)).Nonempty then
    Finset.univ.inf' h nb
  else 0

/-- Surplus of blue agents in block `j` ($y_j = n_b(S_j) - n_b(j)$). -/
def surplus {k p : ℕ} (nb : Fin k → ℕ) (C : Config k p TwoColour) (j : Fin k) : ℤ :=
  (blueCount (C j) : ℤ) - (nb j : ℤ)

theorem isValidTwo_le {k p : ℕ} {nb : Fin k → ℕ} {C : Config k p TwoColour}
    (h : IsValidTwo nb C) (j : Fin k) : nb j ≤ p := h.1 j

theorem isValidTwo_totalBlue {k p : ℕ} {nb : Fin k → ℕ} {C : Config k p TwoColour}
    (h : IsValidTwo nb C) : totalBlue C = ∑ j : Fin k, nb j := h.2

theorem isValidTwo_mk {k p : ℕ} {nb : Fin k → ℕ} {C : Config k p TwoColour}
    (h1 : ∀ j, nb j ≤ p) (h2 : totalBlue C = ∑ j : Fin k, nb j) : IsValidTwo nb C :=
  ⟨h1, h2⟩

theorem satisfiesTwo_iff {k p : ℕ} {nb : Fin k → ℕ} {C : Config k p TwoColour} :
    SatisfiesTwo nb C ↔ ∀ j : Fin k, blueCount (C j) = nb j := Iff.rfl

theorem surplus_eq {k p : ℕ} (nb : Fin k → ℕ) (C : Config k p TwoColour) (j : Fin k) :
    surplus nb C j = (blueCount (C j) : ℤ) - (nb j : ℤ) := by rfl

theorem minBlueReq_le {k : ℕ} (nb : Fin k → ℕ) (j : Fin k) :
    minBlueReq nb ≤ nb j := by
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨j, Finset.mem_univ j⟩
  simp only [minBlueReq, hne, ↓reduceDIte]
  exact Finset.inf'_le nb (Finset.mem_univ j)

theorem exists_minBlueReq_eq {k : ℕ} (hk : 0 < k) (nb : Fin k → ℕ) :
    ∃ j : Fin k, minBlueReq nb = nb j := by
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  simp only [minBlueReq, hne, ↓reduceDIte]
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' hne nb
  exact ⟨j, hj⟩

theorem minBlueReq_pos {k : ℕ} (hk : 0 < k) {nb : Fin k → ℕ} (hpos : ∀ j, 0 < nb j) :
    0 < minBlueReq nb := by
  obtain ⟨j, hj⟩ := exists_minBlueReq_eq hk nb
  rw [hj]
  exact hpos j

theorem minBlueReq_const {k : ℕ} (hk : 0 < k) (m : ℕ) :
    minBlueReq (fun _ : Fin k ↦ m) = m := by
  obtain ⟨j, hj⟩ := exists_minBlueReq_eq hk (fun _ : Fin k ↦ m)
  exact hj

theorem minBlueReq_rotate {k : ℕ} (nb : Fin k → ℕ) (s : ℕ) :
    minBlueReq (rotateReq s nb) = minBlueReq nb := by
  by_cases hk : 0 < k
  · apply le_antisymm
    · obtain ⟨j, hj⟩ := exists_minBlueReq_eq hk nb
      rw [hj]
      let j₀ : Fin k := ⟨(j.val + k - s % k) % k, Nat.mod_lt _ hk⟩
      have hsh : shiftBlock j₀ s = j := by
        ext
        simp only [shiftBlock_val, j₀]
        have hs : s % k < k := Nat.mod_lt s hk
        have hjlt : j.val < k := j.isLt
        have hstep : ((j.val + k - s % k) % k + s) % k =
            (j.val + k - s % k + s % k) % k := by
          rw [Nat.mod_add_mod, Nat.add_mod_mod]
        rw [hstep]
        have : j.val + k - s % k + s % k = j.val + k := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hjlt]
      calc minBlueReq (rotateReq s nb)
          ≤ rotateReq s nb j₀ := minBlueReq_le _ j₀
        _ = nb j := by rw [rotateReq_apply, hsh]
    · obtain ⟨j, hj⟩ := exists_minBlueReq_eq hk (rotateReq s nb)
      rw [hj, rotateReq_apply]
      exact minBlueReq_le nb (shiftBlock j s)
  · have h0 : k = 0 := by omega
    subst h0
    simp [minBlueReq]

theorem sum_surplus_eq_zero {k p : ℕ} {nb : Fin k → ℕ} {C : Config k p TwoColour}
    (hvalid : IsValidTwo nb C) :
    ∑ j : Fin k, surplus nb C j = 0 := by
  unfold surplus
  rw [Finset.sum_sub_distrib]
  have h1 : (∑ j : Fin k, (blueCount (C j) : ℤ)) = (totalBlue C : ℤ) := by
    rw [totalBlue_eq_sum, Nat.cast_sum]
  have h2 : (∑ j : Fin k, (nb j : ℤ)) = ((∑ j : Fin k, nb j : ℕ) : ℤ) :=
    (Nat.cast_sum _ _).symm
  rw [h1, h2, hvalid.2, sub_self]

theorem isValidTwo_rotate {k p : ℕ} {nb : Fin k → ℕ} {C : Config k p TwoColour}
    (hvalid : IsValidTwo nb C) (s : ℕ) :
    IsValidTwo (rotateReq s nb) (rotateConfig s C) := by
  refine ⟨rotateReq_le s hvalid.1, ?_⟩
  rw [totalBlue_rotateConfig]
  have hsum : ∑ j : Fin k, rotateReq s nb j = ∑ j : Fin k, nb j :=
    Fintype.sum_bijective (fun j : Fin k ↦ shiftBlock j s) (shiftBlock_bijective s)
      _ _ fun _ ↦ rotateReq_apply s nb _
  rw [hsum]
  exact hvalid.2

/-! ### Algorithm 1 and Algorithm 2 -/

/-- Number of blue agents transferred from `S_R` to `S_L` in Algorithm 1 with transfer cap `cap`
(`cap = n_b^*` in Algorithm 1; `cap = p` for uncapped transfers in Section 3). -/
def transferAmount {p : ℕ} (cap reqL : ℕ) (SL SR : Block p TwoColour) : ℕ :=
  if blueCount SL < reqL then
    min cap (min (reqL - blueCount SL) (blueCount SR))
  else
    0

theorem transferAmount_le_cap {p : ℕ} (cap reqL : ℕ) (SL SR : Block p TwoColour) :
    transferAmount cap reqL SL SR ≤ cap := by
  unfold transferAmount
  split_ifs <;> omega

theorem transferAmount_le_deficit {p : ℕ} (cap reqL : ℕ) (SL SR : Block p TwoColour) :
    transferAmount cap reqL SL SR ≤ reqL - blueCount SL := by
  unfold transferAmount
  split_ifs <;> omega

theorem transferAmount_le_right {p : ℕ} (cap reqL : ℕ) (SL SR : Block p TwoColour) :
    transferAmount cap reqL SL SR ≤ blueCount SR := by
  unfold transferAmount
  split_ifs <;> omega

theorem transferAmount_eq_zero_of_ge {p : ℕ} (cap reqL : ℕ) (SL SR : Block p TwoColour)
    (h : reqL ≤ blueCount SL) : transferAmount cap reqL SL SR = 0 := by
  unfold transferAmount
  split_ifs <;> omega

theorem transferAmount_of_lt {p : ℕ} (cap reqL : ℕ) (SL SR : Block p TwoColour)
    (h : blueCount SL < reqL) :
    transferAmount cap reqL SL SR = min cap (min (reqL - blueCount SL) (blueCount SR)) := by
  simp [transferAmount, h]

/-- Algorithm 1 window permutation on `[S_L | S_R]` with transfer cap
`cap` (instantiated with `cap = minBlueReq nb` in Algorithm 1):
if `y_L < 0`, moves blue agents before red agents order-preservingly in `S_L` and `S_R` and swaps
the `t` leftmost red agents of `S_L` with the `t` leftmost blue agents of `S_R`. -/
noncomputable def cappedWindowPerm {p : ℕ} (cap reqL : ℕ) (hreq : reqL ≤ p)
    (SL SR : Block p TwoColour) : Equiv.Perm (Bool × Fin p) :=
  if hlt : blueCount SL < reqL then
    let t := min cap (min (reqL - blueCount SL) (blueCount SR))
    let σL := sortBlockPerm (fun r ↦ SL r == TwoColour.blue)
    let σR := sortBlockPerm (fun r ↦ SR r == TwoColour.blue)
    let τ := swapWindowInvolution (blueCount SL) t (by omega)
    τ * blockPairPerm σL σR
  else
    1

/-- Exact Algorithm 1 window permutation with cap `n_b^*`. -/
noncomputable def algo1WindowPerm {k p : ℕ} (nb : Fin k → ℕ) (hnb : ∀ j, nb j ≤ p)
    (j : Fin k) (SL SR : Block p TwoColour) : Equiv.Perm (Bool × Fin p) :=
  cappedWindowPerm (minBlueReq nb) (nb j) (hnb j) SL SR

/-- One round permutation of the capped two-colour algorithm at round index `r`. -/
noncomputable def cappedRoundPerm {k p : ℕ} (cap : ℕ) (nb : Fin k → ℕ) (hnb : ∀ j, nb j ≤ p)
    (r : ℕ) (C : Config k p TwoColour) : Equiv.Perm (Fin k × Fin p) :=
  roundPerm r fun m ↦
    cappedWindowPerm cap (nb (windowLeft r m)) (hnb (windowLeft r m))
      (C (windowLeft r m)) (C (windowRight r m))

/-- Configuration after one round of the capped two-colour algorithm at round index `r`. -/
noncomputable def cappedStep {k p : ℕ} (cap : ℕ) (nb : Fin k → ℕ) (hnb : ∀ j, nb j ≤ p)
    (r : ℕ) (C : Config k p TwoColour) : Config k p TwoColour :=
  applyPerm (cappedRoundPerm cap nb hnb r C) C

/-- Configuration after `t` rounds of the capped two-colour algorithm starting at offset `r₀`. -/
noncomputable def cappedRunFrom {k p : ℕ} (cap : ℕ) (nb : Fin k → ℕ) (hnb : ∀ j, nb j ≤ p)
    (r₀ : ℕ) (C : Config k p TwoColour) : ℕ → Config k p TwoColour
  | 0 => C
  | t + 1 => cappedStep cap nb hnb (r₀ + t) (cappedRunFrom cap nb hnb r₀ C t)

/-- One round permutation of Algorithm 2, using `cap = n_b^*`. -/
noncomputable def algo2RoundPerm {k p : ℕ} (nb : Fin k → ℕ) (hnb : ∀ j, nb j ≤ p)
    (r : ℕ) (C : Config k p TwoColour) : Equiv.Perm (Fin k × Fin p) :=
  cappedRoundPerm (minBlueReq nb) nb hnb r C

/-- Configuration after one round of Algorithm 2. -/
noncomputable def algo2Step {k p : ℕ} (nb : Fin k → ℕ) (hnb : ∀ j, nb j ≤ p)
    (r : ℕ) (C : Config k p TwoColour) : Config k p TwoColour :=
  cappedStep (minBlueReq nb) nb hnb r C

/-- Configuration after `t` rounds of Algorithm 2 starting from round offset `r₀`. -/
noncomputable def algo2RunFrom {k p : ℕ} (nb : Fin k → ℕ) (hnb : ∀ j, nb j ≤ p)
    (r₀ : ℕ) (C : Config k p TwoColour) (t : ℕ) : Config k p TwoColour :=
  cappedRunFrom (minBlueReq nb) nb hnb r₀ C t

/-- Configuration after `t` rounds of Algorithm 2 starting from
initial offset `0` (`i = 1` in 1-indexed notation). -/
noncomputable def algo2Run {k p : ℕ} (nb : Fin k → ℕ) (hnb : ∀ j, nb j ≤ p)
    (C : Config k p TwoColour) (t : ℕ) : Config k p TwoColour :=
  algo2RunFrom nb hnb 0 C t

@[simp]
theorem cappedRunFrom_zero {k p : ℕ} (cap : ℕ) (nb : Fin k → ℕ) (hnb : ∀ j, nb j ≤ p)
    (r₀ : ℕ) (C : Config k p TwoColour) :
    cappedRunFrom cap nb hnb r₀ C 0 = C := by rfl

@[simp]
theorem cappedRunFrom_succ {k p : ℕ} (cap : ℕ) (nb : Fin k → ℕ) (hnb : ∀ j, nb j ≤ p)
    (r₀ : ℕ) (C : Config k p TwoColour) (t : ℕ) :
    cappedRunFrom cap nb hnb r₀ C (t + 1) =
      cappedStep cap nb hnb (r₀ + t) (cappedRunFrom cap nb hnb r₀ C t) := by rfl

theorem cappedRunFrom_add {k p : ℕ} (cap : ℕ) (nb : Fin k → ℕ) (hnb : ∀ j, nb j ≤ p)
    (r₀ : ℕ) (C : Config k p TwoColour) (a b : ℕ) :
    cappedRunFrom cap nb hnb r₀ C (a + b) =
      cappedRunFrom cap nb hnb (r₀ + a) (cappedRunFrom cap nb hnb r₀ C a) b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← Nat.add_assoc, cappedRunFrom_succ, ih, cappedRunFrom_succ, Nat.add_assoc]

theorem cappedStep_eq_applyPerm {k p : ℕ} (cap : ℕ) (nb : Fin k → ℕ) (hnb : ∀ j, nb j ≤ p)
    (r : ℕ) (C : Config k p TwoColour) :
    cappedStep cap nb hnb r C = applyPerm (cappedRoundPerm cap nb hnb r C) C := by rfl

theorem algo1WindowPerm_eq {k p : ℕ} (nb : Fin k → ℕ) (hnb : ∀ j, nb j ≤ p)
    (j : Fin k) (SL SR : Block p TwoColour) :
    algo1WindowPerm nb hnb j SL SR = cappedWindowPerm (minBlueReq nb) (nb j) (hnb j) SL SR := by
  rfl

theorem algo2RoundPerm_eq {k p : ℕ} (nb : Fin k → ℕ) (hnb : ∀ j, nb j ≤ p)
    (r : ℕ) (C : Config k p TwoColour) :
    algo2RoundPerm nb hnb r C = cappedRoundPerm (minBlueReq nb) nb hnb r C := by rfl

theorem algo2Step_eq {k p : ℕ} (nb : Fin k → ℕ) (hnb : ∀ j, nb j ≤ p)
    (r : ℕ) (C : Config k p TwoColour) :
    algo2Step nb hnb r C = cappedStep (minBlueReq nb) nb hnb r C := by rfl

theorem algo2RunFrom_eq {k p : ℕ} (nb : Fin k → ℕ) (hnb : ∀ j, nb j ≤ p)
    (r₀ : ℕ) (C : Config k p TwoColour) (t : ℕ) :
    algo2RunFrom nb hnb r₀ C t = cappedRunFrom (minBlueReq nb) nb hnb r₀ C t := by rfl

theorem algo2Run_eq {k p : ℕ} (nb : Fin k → ℕ) (hnb : ∀ j, nb j ≤ p)
    (C : Config k p TwoColour) (t : ℕ) :
    algo2Run nb hnb C t = algo2RunFrom nb hnb 0 C t := by rfl

theorem cappedRoundPerm_isLocalMove {k p : ℕ} (cap : ℕ) (nb : Fin k → ℕ) (hnb : ∀ j, nb j ≤ p)
    (r : ℕ) (C : Config k p TwoColour) :
    IsLocalMove (cappedRoundPerm cap nb hnb r C) :=
  roundPerm_isLocalMove r _

theorem algo2RoundPerm_isLocalMove {k p : ℕ} (nb : Fin k → ℕ) (hnb : ∀ j, nb j ≤ p)
    (r : ℕ) (C : Config k p TwoColour) :
    IsLocalMove (algo2RoundPerm nb hnb r C) :=
  cappedRoundPerm_isLocalMove _ nb hnb r C

theorem totalBlue_cappedStep {k p : ℕ} (cap : ℕ) (nb : Fin k → ℕ) (hnb : ∀ j, nb j ≤ p)
    (r : ℕ) (C : Config k p TwoColour) :
    totalBlue (cappedStep cap nb hnb r C) = totalBlue C :=
  totalBlue_applyPerm _ C

theorem totalBlue_cappedRunFrom {k p : ℕ} (cap : ℕ) (nb : Fin k → ℕ) (hnb : ∀ j, nb j ≤ p)
    (r₀ : ℕ) (C : Config k p TwoColour) (t : ℕ) :
    totalBlue (cappedRunFrom cap nb hnb r₀ C t) = totalBlue C := by
  induction t with
  | zero => rfl
  | succ t ih => rw [cappedRunFrom_succ, totalBlue_cappedStep, ih]

theorem isValidTwo_cappedRunFrom {k p : ℕ} (cap : ℕ) {nb : Fin k → ℕ} (hnb : ∀ j, nb j ≤ p)
    (r₀ : ℕ) {C : Config k p TwoColour} (hvalid : IsValidTwo nb C) (t : ℕ) :
    IsValidTwo nb (cappedRunFrom cap nb hnb r₀ C t) :=
  ⟨hvalid.1, (totalBlue_cappedRunFrom cap nb hnb r₀ C t).trans hvalid.2⟩

theorem totalBlue_algo2RunFrom {k p : ℕ} (nb : Fin k → ℕ) (hnb : ∀ j, nb j ≤ p)
    (r₀ : ℕ) (C : Config k p TwoColour) (t : ℕ) :
    totalBlue (algo2RunFrom nb hnb r₀ C t) = totalBlue C :=
  totalBlue_cappedRunFrom (minBlueReq nb) nb hnb r₀ C t

theorem isValidTwo_algo2RunFrom {k p : ℕ} {nb : Fin k → ℕ} (hnb : ∀ j, nb j ≤ p)
    (r₀ : ℕ) {C : Config k p TwoColour} (hvalid : IsValidTwo nb C) (t : ℕ) :
    IsValidTwo nb (algo2RunFrom nb hnb r₀ C t) :=
  isValidTwo_cappedRunFrom (minBlueReq nb) hnb r₀ hvalid t

/-! ### Exact per-window action on blue agents and block counts -/

theorem cappedWindowPerm_eq_one_of_ge {p : ℕ} (cap reqL : ℕ) (hreq : reqL ≤ p)
    (SL SR : Block p TwoColour) (hge : reqL ≤ blueCount SL) :
    cappedWindowPerm cap reqL hreq SL SR = 1 := by
  have hnot : ¬ blueCount SL < reqL := by omega
  simp [cappedWindowPerm, hnot]

theorem cappedWindowPerm_blue_false {p : ℕ} (cap reqL : ℕ) (hreq : reqL ≤ p)
    (SL SR : Block p TwoColour) {s : Fin p} (hs : SL s = TwoColour.blue) :
    (cappedWindowPerm cap reqL hreq SL SR (false, s)).1 = false := by
  unfold cappedWindowPerm
  split_ifs with hlt
  · simp only [Equiv.Perm.coe_mul, Function.comp_apply, blockPairPerm_false]
    have hpred : (SL s == TwoColour.blue) = true := by simp [hs]
    have hlt_cnt : (sortBlockPerm (fun r ↦ SL r == TwoColour.blue) s).val < blueCount SL := by
      rw [← countPred_eq_blueCount]
      exact sortBlockPerm_lt_of_true (fun r ↦ SL r == TwoColour.blue) hpred
    rw [swapWindowInvolution_false_lt _ hlt_cnt]
  · rfl

theorem cappedWindowPerm_blue_false_val_of_lt {p : ℕ} (cap reqL : ℕ) (hreq : reqL ≤ p)
    (SL SR : Block p TwoColour) (hlt : blueCount SL < reqL)
    {s : Fin p} (hs : SL s = TwoColour.blue) :
    (cappedWindowPerm cap reqL hreq SL SR (false, s)).2.val =
      rankBefore (fun r ↦ SL r == TwoColour.blue) s := by
  unfold cappedWindowPerm
  simp only [hlt, ↓reduceDIte, Equiv.Perm.coe_mul, Function.comp_apply, blockPairPerm_false]
  have hpred : (SL s == TwoColour.blue) = true := by simp [hs]
  have hlt_cnt : (sortBlockPerm (fun r ↦ SL r == TwoColour.blue) s).val < blueCount SL := by
    rw [← countPred_eq_blueCount]
    exact sortBlockPerm_lt_of_true (fun r ↦ SL r == TwoColour.blue) hpred
  rw [swapWindowInvolution_false_lt _ hlt_cnt]
  exact sortBlockPerm_val_of_true (fun r ↦ SL r == TwoColour.blue) hpred

theorem cappedWindowPerm_blue_true_of_rank_lt {p : ℕ} (cap reqL : ℕ) (hreq : reqL ≤ p)
    (SL SR : Block p TwoColour) {s : Fin p} (hs : SR s = TwoColour.blue)
    (hrank : rankBefore (fun r ↦ SR r == TwoColour.blue) s < transferAmount cap reqL SL SR) :
    (cappedWindowPerm cap reqL hreq SL SR (true, s)).1 = false ∧
      (cappedWindowPerm cap reqL hreq SL SR (true, s)).2.val =
        blueCount SL + rankBefore (fun r ↦ SR r == TwoColour.blue) s := by
  have hlt : blueCount SL < reqL := by
    by_contra hge
    have h0 : transferAmount cap reqL SL SR = 0 :=
      transferAmount_eq_zero_of_ge cap reqL SL SR (by omega)
    omega
  rw [transferAmount_of_lt cap reqL SL SR hlt] at hrank
  unfold cappedWindowPerm
  simp only [hlt, ↓reduceDIte, Equiv.Perm.coe_mul, Function.comp_apply, blockPairPerm_true]
  have hpred : (SR s == TwoColour.blue) = true := by simp [hs]
  have hval : (sortBlockPerm (fun r ↦ SR r == TwoColour.blue) s).val =
      rankBefore (fun r ↦ SR r == TwoColour.blue) s :=
    sortBlockPerm_val_of_true (fun r ↦ SR r == TwoColour.blue) hpred
  have hlt' : (sortBlockPerm (fun r ↦ SR r == TwoColour.blue) s).val <
      min cap (min (reqL - blueCount SL) (blueCount SR)) := by
    omega
  rw [swapWindowInvolution_true_lt _ hlt']
  exact ⟨rfl, by dsimp only; omega⟩

theorem cappedWindowPerm_blue_true_of_rank_ge {p : ℕ} (cap reqL : ℕ) (hreq : reqL ≤ p)
    (SL SR : Block p TwoColour) {s : Fin p} (hs : SR s = TwoColour.blue)
    (hrank : transferAmount cap reqL SL SR ≤ rankBefore (fun r ↦ SR r == TwoColour.blue) s) :
    (cappedWindowPerm cap reqL hreq SL SR (true, s)).1 = true := by
  unfold cappedWindowPerm
  split_ifs with hlt
  · rw [transferAmount_of_lt cap reqL SL SR hlt] at hrank
    simp only [Equiv.Perm.coe_mul, Function.comp_apply, blockPairPerm_true]
    have hpred : (SR s == TwoColour.blue) = true := by simp [hs]
    have hval : (sortBlockPerm (fun r ↦ SR r == TwoColour.blue) s).val =
        rankBefore (fun r ↦ SR r == TwoColour.blue) s :=
      sortBlockPerm_val_of_true (fun r ↦ SR r == TwoColour.blue) hpred
    have hge' : min cap (min (reqL - blueCount SL) (blueCount SR)) ≤
        (sortBlockPerm (fun r ↦ SR r == TwoColour.blue) s).val := by
      omega
    rw [swapWindowInvolution_true_ge _ hge']
  · rfl

theorem cappedWindowPerm_blue_true_val_of_rank_ge {p : ℕ} (cap reqL : ℕ) (hreq : reqL ≤ p)
    (SL SR : Block p TwoColour) (hlt : blueCount SL < reqL)
    {s : Fin p} (hs : SR s = TwoColour.blue)
    (hrank : transferAmount cap reqL SL SR ≤ rankBefore (fun r ↦ SR r == TwoColour.blue) s) :
    (cappedWindowPerm cap reqL hreq SL SR (true, s)).2.val =
      rankBefore (fun r ↦ SR r == TwoColour.blue) s := by
  rw [transferAmount_of_lt cap reqL SL SR hlt] at hrank
  unfold cappedWindowPerm
  simp only [hlt, ↓reduceDIte, Equiv.Perm.coe_mul, Function.comp_apply, blockPairPerm_true]
  have hpred : (SR s == TwoColour.blue) = true := by simp [hs]
  have hval : (sortBlockPerm (fun r ↦ SR r == TwoColour.blue) s).val =
      rankBefore (fun r ↦ SR r == TwoColour.blue) s :=
    sortBlockPerm_val_of_true (fun r ↦ SR r == TwoColour.blue) hpred
  have hge' : min cap (min (reqL - blueCount SL) (blueCount SR)) ≤
      (sortBlockPerm (fun r ↦ SR r == TwoColour.blue) s).val := by
    omega
  rw [swapWindowInvolution_true_ge _ hge']
  exact hval

/-- Lexicographic strict order on a two-block window `Bool × Fin p` (`false < true`). -/
def windowLt {p : ℕ} (u v : Bool × Fin p) : Prop :=
  (u.1 = false ∧ v.1 = true) ∨ (u.1 = v.1 ∧ u.2 < v.2)

theorem cappedWindowPerm_blue_strictMono {p : ℕ} (cap reqL : ℕ) (hreq : reqL ≤ p)
    (SL SR : Block p TwoColour) {u v : Bool × Fin p}
    (hu : (if u.1 then SR u.2 else SL u.2) = TwoColour.blue)
    (hv : (if v.1 then SR v.2 else SL v.2) = TwoColour.blue)
    (huv : windowLt u v) :
    windowLt (cappedWindowPerm cap reqL hreq SL SR u)
      (cappedWindowPerm cap reqL hreq SL SR v) := by
  by_cases hlt : blueCount SL < reqL
  · rcases u with ⟨bu, su⟩
    rcases v with ⟨bv, sv⟩
    cases bu <;> cases bv
    · simp only [Bool.false_eq_true, ↓reduceIte] at hu hv
      have hs : su < sv := by
        rcases huv with ⟨_, h⟩ | ⟨_, h⟩
        · simp at h
        · exact h
      have hfu := cappedWindowPerm_blue_false cap reqL hreq SL SR hu
      have hfv := cappedWindowPerm_blue_false cap reqL hreq SL SR hv
      have hvu := cappedWindowPerm_blue_false_val_of_lt cap reqL hreq SL SR hlt hu
      have hvv := cappedWindowPerm_blue_false_val_of_lt cap reqL hreq SL SR hlt hv
      right
      refine ⟨hfu.trans hfv.symm, ?_⟩
      rw [Fin.lt_def, hvu, hvv]
      exact rankBefore_strictMono_on_true _ (by simp [hu]) hs
    · simp only [Bool.false_eq_true, ↓reduceIte] at hu
      simp only [↓reduceIte] at hv
      have hfu := cappedWindowPerm_blue_false cap reqL hreq SL SR hu
      have hvu := cappedWindowPerm_blue_false_val_of_lt cap reqL hreq SL SR hlt hu
      have hru : rankBefore (fun r ↦ SL r == TwoColour.blue) su < blueCount SL := by
        rw [← countPred_eq_blueCount]
        exact rankBefore_lt_countPred _ (by simp [hu])
      by_cases hrv : rankBefore (fun r ↦ SR r == TwoColour.blue) sv <
          transferAmount cap reqL SL SR
      · obtain ⟨hfv, hvv⟩ := cappedWindowPerm_blue_true_of_rank_lt cap reqL hreq SL SR hv hrv
        right
        refine ⟨hfu.trans hfv.symm, ?_⟩
        rw [Fin.lt_def, hvu, hvv]
        omega
      · have hfv := cappedWindowPerm_blue_true_of_rank_ge cap reqL hreq SL SR hv (by omega)
        exact Or.inl ⟨hfu, hfv⟩
    · rcases huv with ⟨h, _⟩ | ⟨h, _⟩ <;> simp at h
    · simp only [↓reduceIte] at hu hv
      have hs : su < sv := by
        rcases huv with ⟨h, _⟩ | ⟨_, h⟩
        · simp at h
        · exact h
      have hmono : rankBefore (fun r ↦ SR r == TwoColour.blue) su <
          rankBefore (fun r ↦ SR r == TwoColour.blue) sv :=
        rankBefore_strictMono_on_true _ (by simp [hu]) hs
      by_cases hru : rankBefore (fun r ↦ SR r == TwoColour.blue) su <
          transferAmount cap reqL SL SR
      · obtain ⟨hfu, hvu⟩ := cappedWindowPerm_blue_true_of_rank_lt cap reqL hreq SL SR hu hru
        by_cases hrv : rankBefore (fun r ↦ SR r == TwoColour.blue) sv <
            transferAmount cap reqL SL SR
        · obtain ⟨hfv, hvv⟩ := cappedWindowPerm_blue_true_of_rank_lt cap reqL hreq SL SR hv hrv
          right
          refine ⟨hfu.trans hfv.symm, ?_⟩
          rw [Fin.lt_def, hvu, hvv]
          omega
        · have hfv := cappedWindowPerm_blue_true_of_rank_ge cap reqL hreq SL SR hv (by omega)
          exact Or.inl ⟨hfu, hfv⟩
      · have hfu := cappedWindowPerm_blue_true_of_rank_ge cap reqL hreq SL SR hu (by omega)
        have hfv := cappedWindowPerm_blue_true_of_rank_ge cap reqL hreq SL SR hv (by omega)
        have hvu := cappedWindowPerm_blue_true_val_of_rank_ge cap reqL hreq SL SR hlt hu (by omega)
        have hvv := cappedWindowPerm_blue_true_val_of_rank_ge cap reqL hreq SL SR hlt hv (by omega)
        right
        refine ⟨hfu.trans hfv.symm, ?_⟩
        rw [Fin.lt_def, hvu, hvv]
        exact hmono
  · rw [cappedWindowPerm_eq_one_of_ge cap reqL hreq SL SR (by omega)]
    exact huv

theorem cappedRoundPerm_windowLeft {k p : ℕ} (cap : ℕ) (nb : Fin k → ℕ) (hnb : ∀ j, nb j ≤ p)
    (r : ℕ) (C : Config k p TwoColour) (m : Fin (k / 2)) (s : Fin p) :
    cappedRoundPerm cap nb hnb r C (windowLeft r m, s) =
      let res := cappedWindowPerm cap (nb (windowLeft r m)) (hnb (windowLeft r m))
        (C (windowLeft r m)) (C (windowRight r m)) (false, s)
      (if res.1 then windowRight r m else windowLeft r m, res.2) :=
  roundPerm_windowLeft r _ m s

theorem cappedRoundPerm_windowRight {k p : ℕ} (cap : ℕ) (nb : Fin k → ℕ) (hnb : ∀ j, nb j ≤ p)
    (r : ℕ) (C : Config k p TwoColour) (m : Fin (k / 2)) (s : Fin p) :
    cappedRoundPerm cap nb hnb r C (windowRight r m, s) =
      let res := cappedWindowPerm cap (nb (windowLeft r m)) (hnb (windowLeft r m))
        (C (windowLeft r m)) (C (windowRight r m)) (true, s)
      (if res.1 then windowRight r m else windowLeft r m, res.2) :=
  roundPerm_windowRight r _ m s

theorem cappedRoundPerm_outside {k p : ℕ} (cap : ℕ) (nb : Fin k → ℕ) (hnb : ∀ j, nb j ≤ p)
    (r : ℕ) (C : Config k p TwoColour) {j : Fin k}
    (hj : ¬ relOffset r j < 2 * (k / 2)) (s : Fin p) :
    cappedRoundPerm cap nb hnb r C (j, s) = (j, s) :=
  roundPerm_outside r _ hj s

theorem cappedStep_outside {k p : ℕ} (cap : ℕ) (nb : Fin k → ℕ) (hnb : ∀ j, nb j ≤ p)
    (r : ℕ) (C : Config k p TwoColour) {j : Fin k}
    (hj : ¬ relOffset r j < 2 * (k / 2)) :
    cappedStep cap nb hnb r C j = C j := by
  funext s
  rw [cappedStep_eq_applyPerm, applyPerm_apply]
  change C ((roundPerm r _).symm (j, s)).1 ((roundPerm r _).symm (j, s)).2 = C j s
  rw [roundPerm_symm_outside r _ hj s]

theorem cappedRoundPerm_eq_one_of_forall_ge {k p : ℕ} (cap : ℕ) (nb : Fin k → ℕ)
    (hnb : ∀ j, nb j ≤ p) (r : ℕ) (C : Config k p TwoColour)
    (hge : ∀ j : Fin k, nb j ≤ blueCount (C j)) :
    cappedRoundPerm cap nb hnb r C = 1 := by
  apply roundPerm_eq_one_of_all_one
  intro m
  exact cappedWindowPerm_eq_one_of_ge cap _ _ _ _ (hge (windowLeft r m))

theorem cappedStep_eq_self_of_forall_ge {k p : ℕ} (cap : ℕ) (nb : Fin k → ℕ)
    (hnb : ∀ j, nb j ≤ p) (r : ℕ) (C : Config k p TwoColour)
    (hge : ∀ j : Fin k, nb j ≤ blueCount (C j)) :
    cappedStep cap nb hnb r C = C := by
  rw [cappedStep_eq_applyPerm, cappedRoundPerm_eq_one_of_forall_ge cap nb hnb r C hge,
    applyPerm_one]

theorem blueCount_cappedStep_windowLeft {k p : ℕ} (cap : ℕ) (nb : Fin k → ℕ)
    (hnb : ∀ j, nb j ≤ p) (r : ℕ) (C : Config k p TwoColour) (m : Fin (k / 2)) :
    blueCount (cappedStep cap nb hnb r C (windowLeft r m)) =
      blueCount (C (windowLeft r m)) +
        transferAmount cap (nb (windowLeft r m)) (C (windowLeft r m)) (C (windowRight r m)) := by
  set L := windowLeft r m
  set R := windowRight r m
  set SL := C L
  set SR := C R
  set w := cappedWindowPerm cap (nb L) (hnb L) SL SR
  set t := transferAmount cap (nb L) SL SR
  by_cases hlt : blueCount SL < nb L
  · have hcard : blueCount (cappedStep cap nb hnb r C L) =
        (Finset.univ.filter fun s : Fin p ↦ s.val < blueCount SL + t).card := by
      rw [blueCount_eq_card]
      congr 1
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [cappedStep_eq_applyPerm, applyPerm_apply]
      change C ((roundPerm r _).symm (L, s)).1 ((roundPerm r _).symm (L, s)).2 = TwoColour.blue ↔ _
      rw [roundPerm_symm_windowLeft]
      change (let res := w.symm (false, s);
        C (if res.1 then R else L) res.2) = TwoColour.blue ↔ _
      constructor
      · intro hblue
        rcases hres : w.symm (false, s) with ⟨b, s₀⟩
        simp only [hres] at hblue
        have hfwd : w (b, s₀) = (false, s) := by rw [← hres, Equiv.apply_symm_apply]
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte] at hblue
          have hblue' : SL s₀ = TwoColour.blue := hblue
          have hval := cappedWindowPerm_blue_false_val_of_lt cap (nb L) (hnb L) SL SR hlt hblue'
          change (w (false, s₀)).2.val = _ at hval
          rw [hfwd] at hval
          have hval' : s.val = rankBefore (fun r ↦ SL r == TwoColour.blue) s₀ := hval
          have hrank : rankBefore (fun r ↦ SL r == TwoColour.blue) s₀ < blueCount SL := by
            rw [← countPred_eq_blueCount]
            exact rankBefore_lt_countPred _ (by simp [hblue'])
          omega
        · simp only [↓reduceIte] at hblue
          have hblue' : SR s₀ = TwoColour.blue := hblue
          by_cases hrank : rankBefore (fun r ↦ SR r == TwoColour.blue) s₀ < t
          · obtain ⟨_, hval⟩ := cappedWindowPerm_blue_true_of_rank_lt cap (nb L) (hnb L)
              SL SR hblue' hrank
            change (w (true, s₀)).2.val = _ at hval
            rw [hfwd] at hval
            have hval' : s.val = blueCount SL + rankBefore (fun r ↦ SR r == TwoColour.blue) s₀ :=
              hval
            omega
          · have htr := cappedWindowPerm_blue_true_of_rank_ge cap (nb L) (hnb L)
              SL SR hblue' (by omega)
            change (w (true, s₀)).1 = true at htr
            rw [hfwd] at htr
            simp at htr
      · intro hs_lt
        have ht_le_p : blueCount SL + t ≤ p := by
          have := transferAmount_le_deficit cap (nb L) SL SR
          have := hnb L
          omega
        have ht_le_R : t ≤ blueCount SR := transferAmount_le_right cap (nb L) SL SR
        by_cases hsL : s.val < blueCount SL
        · set s₀ := (sortBlockPerm (fun r ↦ SL r == TwoColour.blue)).symm s
          have hpred : (SL s₀ == TwoColour.blue) = true := by
            rw [← sortBlockPerm_lt_iff (fun r ↦ SL r == TwoColour.blue) s₀]
            simp only [s₀, Equiv.apply_symm_apply, countPred_eq_blueCount]
            exact hsL
          have hblue : SL s₀ = TwoColour.blue := by simpa using hpred
          have hfwd : w (false, s₀) = (false, s) := by
            have h1 := cappedWindowPerm_blue_false cap (nb L) (hnb L) SL SR hblue
            have h2 := cappedWindowPerm_blue_false_val_of_lt cap (nb L) (hnb L) SL SR hlt hblue
            have h3 : rankBefore (fun r ↦ SL r == TwoColour.blue) s₀ = s.val := by
              rw [← sortBlockPerm_val_of_true _ hpred]
              simp [s₀]
            exact Prod.ext h1 (Fin.ext (h2.trans h3))
          have hsymm : w.symm (false, s) = (false, s₀) := by
            rw [← hfwd, Equiv.symm_apply_apply]
          simp [hsymm, hblue, SL]
        · set s' : Fin p := ⟨s.val - blueCount SL, by omega⟩
          set s₀ := (sortBlockPerm (fun r ↦ SR r == TwoColour.blue)).symm s'
          have hpred : (SR s₀ == TwoColour.blue) = true := by
            rw [← sortBlockPerm_lt_iff (fun r ↦ SR r == TwoColour.blue) s₀]
            simp only [s₀, Equiv.apply_symm_apply, countPred_eq_blueCount, s']
            omega
          have hblue : SR s₀ = TwoColour.blue := by simpa using hpred
          have hrank : rankBefore (fun r ↦ SR r == TwoColour.blue) s₀ = s.val - blueCount SL := by
            rw [← sortBlockPerm_val_of_true _ hpred]
            simp [s₀, s']
          have hfwd : w (true, s₀) = (false, s) := by
            obtain ⟨h1, h2⟩ := cappedWindowPerm_blue_true_of_rank_lt cap (nb L) (hnb L)
              SL SR hblue (by omega)
            have h2' : (w (true, s₀)).2.val =
                blueCount SL + rankBefore (fun r ↦ SR r == TwoColour.blue) s₀ := h2
            exact Prod.ext h1 (Fin.ext (by dsimp only; omega))
          have hsymm : w.symm (false, s) = (true, s₀) := by
            rw [← hfwd, Equiv.symm_apply_apply]
          simp [hsymm, hblue, SR]
    rw [hcard]
    have hle : blueCount SL + t ≤ p := by
      have := transferAmount_le_deficit cap (nb L) SL SR
      have := hnb L
      omega
    have hbij : (Finset.univ.filter fun s : Fin p ↦ s.val < blueCount SL + t).card =
        (Finset.range (blueCount SL + t)).card := by
      refine Finset.card_bij (fun s _ ↦ s.val) ?_ ?_ ?_
      · intro s hs
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hs ⊢
        exact hs
      · intro s₁ _ s₂ _ h; exact Fin.ext h
      · intro n hn
        simp only [Finset.mem_range] at hn
        exact ⟨⟨n, by omega⟩, by simp [hn], rfl⟩
    rw [hbij, Finset.card_range]
  · have ht0 : t = 0 := transferAmount_eq_zero_of_ge cap (nb L) SL SR (by omega)
    have hw1 : w = 1 := cappedWindowPerm_eq_one_of_ge cap (nb L) (hnb L) SL SR (by omega)
    have heq : cappedStep cap nb hnb r C L = SL := by
      funext s
      rw [cappedStep_eq_applyPerm, applyPerm_apply]
      change C ((roundPerm r _).symm (L, s)).1 ((roundPerm r _).symm (L, s)).2 = SL s
      rw [roundPerm_symm_windowLeft]
      change C (if (w.symm (false, s)).1 then R else L) (w.symm (false, s)).2 = SL s
      rw [hw1]
      rfl
    rw [heq, ht0, Nat.add_zero]

theorem blueCount_cappedStep_window_sum {k p : ℕ} (cap : ℕ) (nb : Fin k → ℕ)
    (hnb : ∀ j, nb j ≤ p) (r : ℕ) (C : Config k p TwoColour) (m : Fin (k / 2)) :
    blueCount (cappedStep cap nb hnb r C (windowLeft r m)) +
        blueCount (cappedStep cap nb hnb r C (windowRight r m)) =
      blueCount (C (windowLeft r m)) + blueCount (C (windowRight r m)) := by
  set L := windowLeft r m
  set R := windowRight r m
  set w := cappedWindowPerm cap (nb L) (hnb L) (C L) (C R)
  have hsum_eq : ∀ (BL BR : Block p TwoColour),
      blueCount BL + blueCount BR =
        (Finset.univ.filter fun u : Bool × Fin p ↦
          (if u.1 then BR u.2 else BL u.2) = TwoColour.blue).card := by
    intro BL BR
    rw [blueCount_eq_card, blueCount_eq_card]
    let eL : Fin p ↪ Bool × Fin p := ⟨fun s ↦ (false, s), fun _ _ h ↦ by simpa using h⟩
    let eR : Fin p ↪ Bool × Fin p := ⟨fun s ↦ (true, s), fun _ _ h ↦ by simpa using h⟩
    have hdisj : Disjoint
        ((Finset.univ.filter fun s : Fin p ↦ BL s = TwoColour.blue).map eL)
        ((Finset.univ.filter fun s : Fin p ↦ BR s = TwoColour.blue).map eR) := by
      rw [Finset.disjoint_left]
      intro u hu₁ hu₂
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, eL, eR] at hu₁ hu₂
      rcases hu₁ with ⟨_, _, rfl⟩
      rcases hu₂ with ⟨_, _, h⟩
      change (true, _) = (false, _) at h
      simp at h
    rw [← Finset.card_map eL, ← Finset.card_map eR, ← Finset.card_union_of_disjoint hdisj]
    congr 1
    ext ⟨b, s⟩
    cases b <;> simp only [Finset.mem_union, Finset.mem_map, Finset.mem_filter,
      Finset.mem_univ, true_and, Bool.false_eq_true, ↓reduceIte]
    · constructor
      · rintro (⟨a, ha, heq⟩ | ⟨a, _, heq⟩)
        · change (false, a) = (false, s) at heq
          have : a = s := Prod.mk.inj heq |>.2
          rwa [← this]
        · exfalso; change (true, a) = (false, s) at heq; simp at heq
      · intro hs; exact Or.inl ⟨s, hs, rfl⟩
    · constructor
      · rintro (⟨a, _, heq⟩ | ⟨a, ha, heq⟩)
        · exfalso; change (false, a) = (true, s) at heq; simp at heq
        · change (true, a) = (true, s) at heq
          have : a = s := Prod.mk.inj heq |>.2
          rwa [← this]
      · intro hs; exact Or.inr ⟨s, hs, rfl⟩
  rw [hsum_eq (cappedStep cap nb hnb r C L) (cappedStep cap nb hnb r C R),
    hsum_eq (C L) (C R)]
  refine Finset.card_bij (fun u _ ↦ w.symm u) ?_ ?_ ?_
  · intro ⟨b, s⟩ hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte] at hu
      rw [cappedStep_eq_applyPerm, applyPerm_apply] at hu
      change C ((roundPerm r _).symm (L, s)).1 ((roundPerm r _).symm (L, s)).2 =
        TwoColour.blue at hu
      rw [roundPerm_symm_windowLeft] at hu
      change C (if (w.symm (false, s)).1 then R else L) (w.symm (false, s)).2 =
        TwoColour.blue at hu
      split_ifs at hu ⊢ <;> exact hu
    · simp only [↓reduceIte] at hu
      rw [cappedStep_eq_applyPerm, applyPerm_apply] at hu
      change C ((roundPerm r _).symm (R, s)).1 ((roundPerm r _).symm (R, s)).2 =
        TwoColour.blue at hu
      rw [roundPerm_symm_windowRight] at hu
      change C (if (w.symm (true, s)).1 then R else L) (w.symm (true, s)).2 =
        TwoColour.blue at hu
      split_ifs at hu ⊢ <;> exact hu
  · intro u₁ _ u₂ _ h; exact w.symm.injective h
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    refine ⟨w u, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hwu : w u with ⟨b, s⟩
    have hsymm : w.symm (b, s) = u := by rw [← hwu, Equiv.symm_apply_apply]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [cappedStep_eq_applyPerm, applyPerm_apply]
      change C ((roundPerm r _).symm (L, s)).1 ((roundPerm r _).symm (L, s)).2 = TwoColour.blue
      rw [roundPerm_symm_windowLeft]
      change C (if (w.symm (false, s)).1 then R else L) (w.symm (false, s)).2 = TwoColour.blue
      rw [hsymm]
      split_ifs at hu ⊢ <;> exact hu
    · simp only [↓reduceIte]
      rw [cappedStep_eq_applyPerm, applyPerm_apply]
      change C ((roundPerm r _).symm (R, s)).1 ((roundPerm r _).symm (R, s)).2 = TwoColour.blue
      rw [roundPerm_symm_windowRight]
      change C (if (w.symm (true, s)).1 then R else L) (w.symm (true, s)).2 = TwoColour.blue
      rw [hsymm]
      split_ifs at hu ⊢ <;> exact hu

theorem blueCount_cappedStep_windowRight {k p : ℕ} (cap : ℕ) (nb : Fin k → ℕ)
    (hnb : ∀ j, nb j ≤ p) (r : ℕ) (C : Config k p TwoColour) (m : Fin (k / 2)) :
    blueCount (cappedStep cap nb hnb r C (windowRight r m)) =
      blueCount (C (windowRight r m)) -
        transferAmount cap (nb (windowLeft r m)) (C (windowLeft r m)) (C (windowRight r m)) := by
  have hL := blueCount_cappedStep_windowLeft cap nb hnb r C m
  have hsum := blueCount_cappedStep_window_sum cap nb hnb r C m
  have hle := transferAmount_le_right cap (nb (windowLeft r m))
    (C (windowLeft r m)) (C (windowRight r m))
  omega

theorem blueCount_cappedStep_outside {k p : ℕ} (cap : ℕ) (nb : Fin k → ℕ)
    (hnb : ∀ j, nb j ≤ p) (r : ℕ) (C : Config k p TwoColour) {j : Fin k}
    (hj : ¬ relOffset r j < 2 * (k / 2)) :
    blueCount (cappedStep cap nb hnb r C j) = blueCount (C j) := by
  rw [cappedStep_outside cap nb hnb r C hj]

/-! ### Lemma 2.1: Order-preserving property of blue agents -/

/-- Linear clockwise index of position `(j, s)` in the `k`-block ring (`0, …, k * p - 1`). -/
def ringIdx {k p : ℕ} (pos : Fin k × Fin p) : ℕ :=
  pos.1.val * p + pos.2.val

/-- Clockwise index of position `(j, s)` relative to starting round offset `r`. -/
def relRingIdx {k p : ℕ} (r : ℕ) (pos : Fin k × Fin p) : ℕ :=
  relOffset r pos.1 * p + pos.2.val

/-- Cyclic clockwise ordering on three positions around the ring: `b` lies strictly between `a`
and `c` when traversing clockwise. -/
def CyclicOrder {k p : ℕ} (a b c : Fin k × Fin p) : Prop :=
  (ringIdx a < ringIdx b ∧ ringIdx b < ringIdx c) ∨
    (ringIdx b < ringIdx c ∧ ringIdx c < ringIdx a) ∨
    (ringIdx c < ringIdx a ∧ ringIdx a < ringIdx b)

theorem ringIdx_eq {k p : ℕ} (pos : Fin k × Fin p) :
    ringIdx pos = pos.1.val * p + pos.2.val := by rfl

theorem ringIdx_lt_iff {k p : ℕ} (u v : Fin k × Fin p) :
    ringIdx u < ringIdx v ↔ u.1.val < v.1.val ∨ (u.1 = v.1 ∧ u.2 < v.2) := by
  unfold ringIdx
  have hu2 : u.2.val < p := u.2.isLt
  have hv2 : v.2.val < p := v.2.isLt
  constructor
  · intro h
    by_cases h1 : u.1.val < v.1.val
    · exact Or.inl h1
    · by_cases h2 : u.1.val = v.1.val
      · right
        exact ⟨Fin.ext h2, by rw [h2] at h; rw [Fin.lt_def]; omega⟩
      · have hgt : v.1.val + 1 ≤ u.1.val := by omega
        have hmul : (v.1.val + 1) * p ≤ u.1.val * p := Nat.mul_le_mul_right p hgt
        rw [Nat.add_mul, Nat.one_mul] at hmul
        omega
  · intro h
    rcases h with h1 | ⟨h1, h2⟩
    · have hle : u.1.val + 1 ≤ v.1.val := h1
      have hmul : (u.1.val + 1) * p ≤ v.1.val * p := Nat.mul_le_mul_right p hle
      rw [Nat.add_mul, Nat.one_mul] at hmul
      omega
    · rw [h1]
      rw [Fin.lt_def] at h2
      omega

theorem relRingIdx_lt_iff {k p : ℕ} (r : ℕ) (u v : Fin k × Fin p) :
    relRingIdx r u < relRingIdx r v ↔
      relOffset r u.1 < relOffset r v.1 ∨ (relOffset r u.1 = relOffset r v.1 ∧ u.2 < v.2) := by
  unfold relRingIdx
  have hu2 : u.2.val < p := u.2.isLt
  have hv2 : v.2.val < p := v.2.isLt
  constructor
  · intro h
    by_cases h1 : relOffset r u.1 < relOffset r v.1
    · exact Or.inl h1
    · by_cases h2 : relOffset r u.1 = relOffset r v.1
      · right
        exact ⟨h2, by rw [h2] at h; rw [Fin.lt_def]; omega⟩
      · have hgt : relOffset r v.1 + 1 ≤ relOffset r u.1 := by omega
        have hmul : (relOffset r v.1 + 1) * p ≤ relOffset r u.1 * p :=
          Nat.mul_le_mul_right p hgt
        rw [Nat.add_mul, Nat.one_mul] at hmul
        omega
  · intro h
    rcases h with h1 | ⟨h1, h2⟩
    · have hle : relOffset r u.1 + 1 ≤ relOffset r v.1 := h1
      have hmul : (relOffset r u.1 + 1) * p ≤ relOffset r v.1 * p := Nat.mul_le_mul_right p hle
      rw [Nat.add_mul, Nat.one_mul] at hmul
      omega
    · rw [h1]
      rw [Fin.lt_def] at h2
      omega

private theorem cyclicOrder_iff_relRingIdx {k p : ℕ} (r : ℕ) (a b c : Fin k × Fin p) :
    CyclicOrder a b c ↔
      (relRingIdx r a < relRingIdx r b ∧ relRingIdx r b < relRingIdx r c) ∨
        (relRingIdx r b < relRingIdx r c ∧ relRingIdx r c < relRingIdx r a) ∨
        (relRingIdx r c < relRingIdx r a ∧ relRingIdx r a < relRingIdx r b) := by
  have hk : 0 < k := Fin.pos a.1
  have hr : r % k < k := Nat.mod_lt r hk
  have hrel : ∀ x : Fin k × Fin p,
      relRingIdx r x =
        if r % k * p ≤ ringIdx x then ringIdx x - r % k * p
        else ringIdx x + k * p - r % k * p := by
    intro x
    have hx1 : x.1.val < k := x.1.isLt
    have hx2 : x.2.val < p := x.2.isLt
    unfold relRingIdx ringIdx
    rw [relOffset_eq_mod]
    by_cases h : r % k ≤ x.1.val
    · have hcond : r % k * p ≤ x.1.val * p + x.2.val := by
        have := Nat.mul_le_mul_right p h; omega
      have hmod : (x.1.val + k - r % k) % k = x.1.val - r % k := by
        have h1 : x.1.val + k - r % k = (x.1.val - r % k) + k := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      simp only [hcond, ↓reduceIte, hmod, Nat.sub_mul]
      have := Nat.mul_le_mul_right p h
      omega
    · have hlt : x.1.val + 1 ≤ r % k := by omega
      have hmul : (x.1.val + 1) * p ≤ r % k * p := Nat.mul_le_mul_right p hlt
      rw [Nat.add_mul, Nat.one_mul] at hmul
      have hcond : ¬ r % k * p ≤ x.1.val * p + x.2.val := by omega
      have hmod : (x.1.val + k - r % k) % k = x.1.val + k - r % k :=
        Nat.mod_eq_of_lt (by omega)
      simp only [hcond, ↓reduceIte, hmod, Nat.sub_mul, Nat.add_mul]
      have hle : r % k * p ≤ x.1.val * p + k * p := by
        have := Nat.mul_le_mul_right p (le_of_lt hr); omega
      omega
  have ha := hrel a
  have hb := hrel b
  have hc := hrel c
  have hkp : ∀ x : Fin k × Fin p, ringIdx x < k * p := by
    intro x
    have hx1 : x.1.val + 1 ≤ k := x.1.isLt
    have hx2 : x.2.val < p := x.2.isLt
    have hmul : (x.1.val + 1) * p ≤ k * p := Nat.mul_le_mul_right p hx1
    rw [Nat.add_mul, Nat.one_mul] at hmul
    unfold ringIdx
    omega
  have hshift_lt : r % k * p ≤ k * p := Nat.mul_le_mul_right p (le_of_lt hr)
  have ha_lt := hkp a
  have hb_lt := hkp b
  have hc_lt := hkp c
  unfold CyclicOrder
  split_ifs at ha hb hc <;> omega

theorem cappedRoundPerm_blue_strictMono_relRingIdx {k p : ℕ} (cap : ℕ) (nb : Fin k → ℕ)
    (hnb : ∀ j, nb j ≤ p) (r : ℕ) (C : Config k p TwoColour) {u v : Fin k × Fin p}
    (hu : C u.1 u.2 = TwoColour.blue) (hv : C v.1 v.2 = TwoColour.blue)
    (huv : relRingIdx r u < relRingIdx r v) :
    relRingIdx r (cappedRoundPerm cap nb hnb r C u) <
      relRingIdx r (cappedRoundPerm cap nb hnb r C v) := by
  set π := cappedRoundPerm cap nb hnb r C
  have hwin : ∀ x : Fin k × Fin p,
      (relOffset r x.1 < 2 * (k / 2) → relOffset r (π x).1 / 2 = relOffset r x.1 / 2 ∧
        relOffset r (π x).1 < 2 * (k / 2)) ∧
      (¬ relOffset r x.1 < 2 * (k / 2) → π x = x) := by
    intro x
    refine ⟨?_, fun hnot ↦ cappedRoundPerm_outside cap nb hnb r C hnot x.2⟩
    intro hlt
    set m : Fin (k / 2) := ⟨relOffset r x.1 / 2, by omega⟩
    by_cases heven : relOffset r x.1 % 2 = 0
    · have hx : x = (windowLeft r m, x.2) :=
        Prod.ext (windowLeft_eq_of_relOffset r hlt heven).symm rfl
      rw [hx]
      change relOffset r (cappedRoundPerm cap nb hnb r C (windowLeft r m, x.2)).1 / 2 = _ ∧ _
      rw [cappedRoundPerm_windowLeft]
      dsimp only
      split_ifs
      · rw [relOffset_windowRight, relOffset_windowLeft]; omega
      · rw [relOffset_windowLeft]; omega
    · have hodd : relOffset r x.1 % 2 = 1 := by omega
      have hx : x = (windowRight r m, x.2) :=
        Prod.ext (windowRight_eq_of_relOffset r hlt hodd).symm rfl
      rw [hx]
      change relOffset r (cappedRoundPerm cap nb hnb r C (windowRight r m, x.2)).1 / 2 = _ ∧ _
      rw [cappedRoundPerm_windowRight]
      dsimp only
      split_ifs
      · rw [relOffset_windowRight]; omega
      · rw [relOffset_windowLeft, relOffset_windowRight]; omega
  rw [relRingIdx_lt_iff] at huv ⊢
  have hle_off : relOffset r u.1 ≤ relOffset r v.1 := by
    rcases huv with h | ⟨h, _⟩ <;> omega
  by_cases hv_in : relOffset r v.1 < 2 * (k / 2)
  · have hu_in : relOffset r u.1 < 2 * (k / 2) := by omega
    obtain ⟨hdu, hiu⟩ := (hwin u).1 hu_in
    obtain ⟨hdv, hiv⟩ := (hwin v).1 hv_in
    by_cases hsame : relOffset r u.1 / 2 = relOffset r v.1 / 2
    · set m : Fin (k / 2) := ⟨relOffset r u.1 / 2, by omega⟩
      have hm_v : (⟨relOffset r v.1 / 2, by omega⟩ : Fin (k / 2)) = m := Fin.ext hsame.symm
      set L := windowLeft r m
      set R := windowRight r m
      set w := cappedWindowPerm cap (nb L) (hnb L) (C L) (C R)
      let bu : Bool := relOffset r u.1 % 2 == 1
      let bv : Bool := relOffset r v.1 % 2 == 1
      have hu_eq : u = (if bu then R else L, u.2) := by
        cases hbu : bu
        · have heven : relOffset r u.1 % 2 = 0 := by
            have : ¬ relOffset r u.1 % 2 = 1 := by simpa [bu] using hbu
            omega
          exact Prod.ext (windowLeft_eq_of_relOffset r hu_in heven).symm rfl
        · have hodd : relOffset r u.1 % 2 = 1 := by simpa [bu] using hbu
          exact Prod.ext (windowRight_eq_of_relOffset r hu_in hodd).symm rfl
      have hv_eq : v = (if bv then R else L, v.2) := by
        cases hbv : bv
        · have heven : relOffset r v.1 % 2 = 0 := by
            have : ¬ relOffset r v.1 % 2 = 1 := by simpa [bv] using hbv
            omega
          have h1 := windowLeft_eq_of_relOffset r hv_in heven
          rw [hm_v] at h1
          exact Prod.ext h1.symm rfl
        · have hodd : relOffset r v.1 % 2 = 1 := by simpa [bv] using hbv
          have h1 := windowRight_eq_of_relOffset r hv_in hodd
          rw [hm_v] at h1
          exact Prod.ext h1.symm rfl
      have hπu : π u = (if (w (bu, u.2)).1 then R else L, (w (bu, u.2)).2) := by
        cases hbu : bu
        · have heq : u = (L, u.2) := by simpa [hbu] using hu_eq
          rw [heq]; exact cappedRoundPerm_windowLeft cap nb hnb r C m u.2
        · have heq : u = (R, u.2) := by simpa [hbu] using hu_eq
          rw [heq]; exact cappedRoundPerm_windowRight cap nb hnb r C m u.2
      have hπv : π v = (if (w (bv, v.2)).1 then R else L, (w (bv, v.2)).2) := by
        cases hbv : bv
        · have heq : v = (L, v.2) := by simpa [hbv] using hv_eq
          rw [heq]; exact cappedRoundPerm_windowLeft cap nb hnb r C m v.2
        · have heq : v = (R, v.2) := by simpa [hbv] using hv_eq
          rw [heq]; exact cappedRoundPerm_windowRight cap nb hnb r C m v.2
      have hwlt : windowLt (bu, u.2) (bv, v.2) := by
        rcases huv with hlt | ⟨heq, h2⟩
        · left
          have h1 : relOffset r u.1 % 2 = 0 ∧ relOffset r v.1 % 2 = 1 := by omega
          exact ⟨by simp [bu, h1.1], by simp [bv, h1.2]⟩
        · right
          exact ⟨by simp [bu, bv, heq], h2⟩
      have hu' : (if bu then C R u.2 else C L u.2) = TwoColour.blue := by
        cases hbu : bu
        · have hu1 : u.1 = L := by
            have := congrArg Prod.fst hu_eq
            simpa [hbu] using this
          simp only [Bool.false_eq_true, ↓reduceIte]
          rwa [← hu1]
        · have hu1 : u.1 = R := by
            have := congrArg Prod.fst hu_eq
            simpa [hbu] using this
          simp only [↓reduceIte]
          rwa [← hu1]
      have hv' : (if bv then C R v.2 else C L v.2) = TwoColour.blue := by
        cases hbv : bv
        · have hv1 : v.1 = L := by
            have := congrArg Prod.fst hv_eq
            simpa [hbv] using this
          simp only [Bool.false_eq_true, ↓reduceIte]
          rwa [← hv1]
        · have hv1 : v.1 = R := by
            have := congrArg Prod.fst hv_eq
            simpa [hbv] using this
          simp only [↓reduceIte]
          rwa [← hv1]
      have hres := cappedWindowPerm_blue_strictMono cap (nb L) (hnb L) (C L) (C R) hu' hv' hwlt
      rw [hπu, hπv]
      rcases hres with ⟨hf, ht⟩ | ⟨heqb, h2⟩
      · left
        have hf' : (w (bu, u.2)).1 = false := hf
        have ht' : (w (bv, v.2)).1 = true := ht
        simp only [hf', ht', Bool.false_eq_true, ↓reduceIte, L, R]
        rw [relOffset_windowLeft, relOffset_windowRight]
        omega
      · right
        have heqb' : (w (bu, u.2)).1 = (w (bv, v.2)).1 := heqb
        refine ⟨?_, h2⟩
        rw [heqb']
    · left
      omega
  · have hπv : π v = v := (hwin v).2 hv_in
    rw [hπv]
    by_cases hu_in : relOffset r u.1 < 2 * (k / 2)
    · obtain ⟨_, hiu⟩ := (hwin u).1 hu_in
      left; omega
    · have hπu : π u = u := (hwin u).2 hu_in
      rw [hπu]
      exact huv

/-- **Lemma 2.1 (, Order-preserving property of blue agents)**:
every round of Algorithm 2 preserves the clockwise cyclic ordering
of all blue agents in the ring. -/
theorem lemma_order_preserving {k p : ℕ} (nb : Fin k → ℕ) (hnb : ∀ j, nb j ≤ p)
    (r : ℕ) (C : Config k p TwoColour) {a b c : Fin k × Fin p}
    (ha : C a.1 a.2 = TwoColour.blue) (hb : C b.1 b.2 = TwoColour.blue)
    (hc : C c.1 c.2 = TwoColour.blue) (hord : CyclicOrder a b c) :
    CyclicOrder (algo2RoundPerm nb hnb r C a) (algo2RoundPerm nb hnb r C b)
      (algo2RoundPerm nb hnb r C c) := by
  rw [cyclicOrder_iff_relRingIdx r] at hord ⊢
  rw [algo2RoundPerm_eq]
  rcases hord with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨cappedRoundPerm_blue_strictMono_relRingIdx _ nb hnb r C ha hb h1,
      cappedRoundPerm_blue_strictMono_relRingIdx _ nb hnb r C hb hc h2⟩
  · exact Or.inr (Or.inl ⟨cappedRoundPerm_blue_strictMono_relRingIdx _ nb hnb r C hb hc h1,
      cappedRoundPerm_blue_strictMono_relRingIdx _ nb hnb r C hc ha h2⟩)
  · exact Or.inr (Or.inr ⟨cappedRoundPerm_blue_strictMono_relRingIdx _ nb hnb r C hc ha h1,
      cappedRoundPerm_blue_strictMono_relRingIdx _ nb hnb r C ha hb h2⟩)

/-- If block `k - 1` has no blue deficit (`nb (k - 1) ≤ blueCount (C (k - 1))`), then in one round
of `cappedRoundPerm`, every blue agent either stays in its block or moves one block left
(never wrapping from block `0` to block `k - 1`). -/
theorem cappedRoundPerm_blue_block_step {k p : ℕ} (hk : 0 < k) (cap : ℕ) (nb : Fin k → ℕ)
    (hnb : ∀ j, nb j ≤ p) (r : ℕ) (C : Config k p TwoColour)
    (hlast : nb ⟨k - 1, by omega⟩ ≤ blueCount (C ⟨k - 1, by omega⟩))
    {u : Fin k × Fin p} (hu : C u.1 u.2 = TwoColour.blue) :
    (cappedRoundPerm cap nb hnb r C u).1 = u.1 ∨
      (0 < u.1.val ∧ (cappedRoundPerm cap nb hnb r C u).1.val + 1 = u.1.val) := by
  by_cases hlt : relOffset r u.1 < 2 * (k / 2)
  · set m : Fin (k / 2) := ⟨relOffset r u.1 / 2, by omega⟩
    by_cases heven : relOffset r u.1 % 2 = 0
    · have hu_eq : u = (windowLeft r m, u.2) :=
        Prod.ext (windowLeft_eq_of_relOffset r hlt heven).symm rfl
      have hu1 : u.1 = windowLeft r m := (windowLeft_eq_of_relOffset r hlt heven).symm
      rw [hu_eq, cappedRoundPerm_windowLeft]
      have hu' : C (windowLeft r m) u.2 = TwoColour.blue := by rwa [← hu1]
      have hf := cappedWindowPerm_blue_false cap (nb (windowLeft r m)) (hnb (windowLeft r m))
        (C (windowLeft r m)) (C (windowRight r m)) hu'
      left
      simp [hf]
    · have hodd : relOffset r u.1 % 2 = 1 := by omega
      have hu_eq : u = (windowRight r m, u.2) :=
        Prod.ext (windowRight_eq_of_relOffset r hlt hodd).symm rfl
      rw [hu_eq, cappedRoundPerm_windowRight]
      dsimp only
      split_ifs with hside
      · left; rfl
      · by_cases hzero : (windowRight r m).val = 0
        · exfalso
          have hLlast : windowLeft r m = ⟨k - 1, by omega⟩ := by
            rw [← prevBlock_windowRight r m]
            ext
            simp only [prevBlock_val, hzero]
            have : 0 + k - 1 < k := by omega
            rw [Nat.mod_eq_of_lt this]
            omega
          have hw1 : cappedWindowPerm cap (nb (windowLeft r m)) (hnb (windowLeft r m))
              (C (windowLeft r m)) (C (windowRight r m)) = 1 := by
            apply cappedWindowPerm_eq_one_of_ge
            rw [hLlast]
            exact hlast
          rw [hw1] at hside
          simp at hside
        · right
          refine ⟨by omega, ?_⟩
          rw [← prevBlock_windowRight r m, prevBlock_val]
          have hlt' : (windowRight r m).val < k := (windowRight r m).isLt
          have h1 : (windowRight r m).val + k - 1 = ((windowRight r m).val - 1) + k := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          omega
  · left
    rw [cappedRoundPerm_outside cap nb hnb r C hlt u.2]

/-- Whenever block `k - 1` has no blue deficit, one round of `cappedRoundPerm` strictly preserves
the linear clockwise order `ringIdx` on all blue agents. -/
theorem cappedRoundPerm_blue_strictMono_linear {k p : ℕ} (hk : 0 < k) (cap : ℕ) (nb : Fin k → ℕ)
    (hnb : ∀ j, nb j ≤ p) (r : ℕ) (C : Config k p TwoColour)
    (hlast : nb ⟨k - 1, by omega⟩ ≤ blueCount (C ⟨k - 1, by omega⟩))
    {u v : Fin k × Fin p}
    (hu : C u.1 u.2 = TwoColour.blue) (hv : C v.1 v.2 = TwoColour.blue)
    (huv : ringIdx u < ringIdx v) :
    ringIdx (cappedRoundPerm cap nb hnb r C u) < ringIdx (cappedRoundPerm cap nb hnb r C v) := by
  have hsu := cappedRoundPerm_blue_block_step hk cap nb hnb r C hlast hu
  have hsv := cappedRoundPerm_blue_block_step hk cap nb hnb r C hlast hv
  rw [ringIdx_lt_iff] at huv ⊢
  rcases huv with hlt | ⟨heq, h2⟩
  · by_cases hgap : u.1.val + 1 < v.1.val
    · left
      rcases hsu with h1 | ⟨_, h1⟩ <;> rcases hsv with h2 | ⟨_, h2⟩ <;>
        (try rw [h1]) <;> (try rw [h2]) <;> omega
    · have hadj : v.1.val = u.1.val + 1 := by omega
      have hnext : nextBlock u.1 = v.1 := by
        ext
        rw [nextBlock_val, ← hadj, Nat.mod_eq_of_lt v.1.isLt]
      by_cases hact : IsActiveLeft k r u.1
      · obtain ⟨hact_lt, hact_even⟩ := (isActiveLeft_iff u.1).mp hact
        set m : Fin (k / 2) := ⟨relOffset r u.1 / 2, by omega⟩
        have huL : windowLeft r m = u.1 := windowLeft_eq_of_relOffset r hact_lt hact_even
        have hvR : windowRight r m = v.1 := by rw [windowRight_eq_nextBlock, huL, hnext]
        have hu_eq : u = (windowLeft r m, u.2) := Prod.ext huL.symm rfl
        have hv_eq : v = (windowRight r m, v.2) := Prod.ext hvR.symm rfl
        have hrel_uv : relRingIdx r u < relRingIdx r v := by
          rw [relRingIdx_lt_iff]
          left
          rw [← huL, ← hvR, relOffset_windowLeft, relOffset_windowRight]
          omega
        have hrel' := cappedRoundPerm_blue_strictMono_relRingIdx cap nb hnb r C hu hv hrel_uv
        have hπu_eq := cappedRoundPerm_windowLeft cap nb hnb r C m u.2
        have hπv_eq := cappedRoundPerm_windowRight cap nb hnb r C m v.2
        rw [← hu_eq] at hπu_eq
        rw [← hv_eq] at hπv_eq
        rw [relRingIdx_lt_iff] at hrel'
        rw [hπu_eq, hπv_eq] at hrel' ⊢
        dsimp only at hrel' ⊢
        have hf := cappedWindowPerm_blue_false cap (nb (windowLeft r m))
          (hnb (windowLeft r m)) (C (windowLeft r m)) (C (windowRight r m))
          (by rwa [huL])
        simp only [hf, Bool.false_eq_true, ↓reduceIte] at hrel' ⊢
        split_ifs at hrel' ⊢ with h2
        · left; rw [huL, hvR]; exact hlt
        · right
          refine ⟨rfl, ?_⟩
          rcases hrel' with hbad | ⟨_, h2'⟩
          · omega
          · exact h2'
      · have hnotv : (cappedRoundPerm cap nb hnb r C v).1 = v.1 := by
          rcases hsv with hstay | ⟨hvpos, hmove⟩
          · exact hstay
          · exfalso
            have hprev : prevBlock v.1 = u.1 := by rw [← hnext, prevBlock_nextBlock]
            by_cases hv_in : relOffset r v.1 < 2 * (k / 2)
            · by_cases hv_even : relOffset r v.1 % 2 = 0
              · set m : Fin (k / 2) := ⟨relOffset r v.1 / 2, by omega⟩
                have hvL : windowLeft r m = v.1 := windowLeft_eq_of_relOffset r hv_in hv_even
                have hv_eq : v = (windowLeft r m, v.2) := Prod.ext hvL.symm rfl
                have hf := cappedWindowPerm_blue_false cap (nb (windowLeft r m))
                  (hnb (windowLeft r m)) (C (windowLeft r m)) (C (windowRight r m))
                  (by rwa [hvL])
                have hπv : (cappedRoundPerm cap nb hnb r C v).1 = v.1 := by
                  rw [hv_eq, cappedRoundPerm_windowLeft]
                  dsimp only
                  rw [hf]
                  simp only [Bool.false_eq_true, ↓reduceIte]
                rw [hπv] at hmove; omega
              · have hv_odd : relOffset r v.1 % 2 = 1 := by omega
                let m : Fin (k / 2) := ⟨relOffset r v.1 / 2, by omega⟩
                have huL : windowLeft r m = u.1 := by
                  have h1 := windowLeft_prevBlock_eq_of_relOffset r hv_in hv_odd
                  rwa [hprev] at h1
                have hact' := isActiveLeft_windowLeft r m
                rw [huL] at hact'
                exact hact hact'
            · have hπv : cappedRoundPerm cap nb hnb r C v = v :=
                cappedRoundPerm_outside cap nb hnb r C hv_in v.2
              rw [hπv] at hmove; omega
        left
        rcases hsu with h1 | ⟨_, h1⟩ <;> rw [hnotv] <;> (try rw [h1]) <;> omega
  · have hrel_uv : relRingIdx r u < relRingIdx r v := by
      rw [relRingIdx_lt_iff]
      right
      exact ⟨by rw [heq], h2⟩
    have hrel' := cappedRoundPerm_blue_strictMono_relRingIdx cap nb hnb r C hu hv hrel_uv
    rw [relRingIdx_lt_iff] at hrel'
    rcases hsu with h1 | ⟨hupos, h1⟩ <;> rcases hsv with h2' | ⟨hvpos, h2'⟩
    · right
      refine ⟨h1.trans (heq.trans h2'.symm), ?_⟩
      rcases hrel' with hbad | ⟨_, hlt2⟩
      · rw [h1, h2', heq] at hbad; omega
      · exact hlt2
    · exfalso
      have hbad : relOffset r (cappedRoundPerm cap nb hnb r C v).1 <
          relOffset r (cappedRoundPerm cap nb hnb r C u).1 := by
        have hstep : nextBlock (cappedRoundPerm cap nb hnb r C v).1 =
            (cappedRoundPerm cap nb hnb r C u).1 := by
          ext; rw [nextBlock_val, h1, heq, h2', Nat.mod_eq_of_lt v.1.isLt]
        have hnext_off := relOffset_nextBlock r (cappedRoundPerm cap nb hnb r C v).1
        rw [hstep] at hnext_off
        have hlt_v := relOffset_lt r (cappedRoundPerm cap nb hnb r C v).1
        by_cases hwrap : relOffset r (cappedRoundPerm cap nb hnb r C v).1 + 1 < k
        · rw [Nat.mod_eq_of_lt hwrap] at hnext_off; omega
        · exfalso
          have hu_zero : relOffset r u.1 = 0 := by
            rw [← h1, hnext_off]
            have : relOffset r (cappedRoundPerm cap nb hnb r C v).1 + 1 = k := by omega
            rw [this, Nat.mod_self]
          have hv_zero : relOffset r v.1 = 0 := by rw [← heq, hu_zero]
          have hv_in : relOffset r v.1 < 2 * (k / 2) := by
            have hvlt : v.1.val < k := v.1.isLt
            omega
          set m : Fin (k / 2) := ⟨0, by have := v.1.isLt; omega⟩
          have hvL : windowLeft r m = v.1 := by
            have := windowLeft_eq_of_relOffset r hv_in (by omega)
            simpa [hv_zero, m] using this
          have hv_eq : v = (windowLeft r m, v.2) := Prod.ext hvL.symm rfl
          have hf := cappedWindowPerm_blue_false cap (nb (windowLeft r m))
            (hnb (windowLeft r m)) (C (windowLeft r m)) (C (windowRight r m))
            (by rwa [hvL])
          have hstay : (cappedRoundPerm cap nb hnb r C v).1 = v.1 := by
            rw [hv_eq, cappedRoundPerm_windowLeft]
            dsimp only
            rw [hf]
            simp only [Bool.false_eq_true, ↓reduceIte]
          rw [hstay] at h2'; omega
      rcases hrel' with h | ⟨h, _⟩ <;> omega
    · left; rw [h2', ← heq]; omega
    · right
      have hsame_blk : (cappedRoundPerm cap nb hnb r C u).1 =
          (cappedRoundPerm cap nb hnb r C v).1 := Fin.ext (by rw [heq] at h1; omega)
      refine ⟨hsame_blk, ?_⟩
      rcases hrel' with hbad | ⟨_, hlt2⟩
      · rw [hsame_blk] at hbad; omega
      · exact hlt2

/-! ### Rotational equivariance of Algorithm 2 -/

theorem rotateConfig_cappedStep {k p : ℕ} (cap : ℕ) (nb : Fin k → ℕ) (hnb : ∀ j, nb j ≤ p)
    (r s : ℕ) (C : Config k p TwoColour) :
    rotateConfig s (cappedStep cap nb hnb r C) =
      cappedStep cap (rotateReq s nb) (rotateReq_le s hnb)
        (r + (k - s % k)) (rotateConfig s C) := by
  rw [cappedStep_eq_applyPerm, cappedStep_eq_applyPerm]
  unfold cappedRoundPerm
  rw [applyPerm_roundPerm_rotate]
  congr 2
  funext m
  simp only [rotateReq_apply, rotateConfig_apply, windowLeft_rotate, windowRight_rotate]

theorem rotateConfig_cappedRunFrom {k p : ℕ} (cap : ℕ) (nb : Fin k → ℕ) (hnb : ∀ j, nb j ≤ p)
    (r₀ s : ℕ) (C : Config k p TwoColour) (t : ℕ) :
    rotateConfig s (cappedRunFrom cap nb hnb r₀ C t) =
      cappedRunFrom cap (rotateReq s nb) (rotateReq_le s hnb)
        (r₀ + (k - s % k)) (rotateConfig s C) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [cappedRunFrom_succ, cappedRunFrom_succ, rotateConfig_cappedStep, ih]
    have hadd : r₀ + t + (k - s % k) = r₀ + (k - s % k) + t := by omega
    rw [hadd]

theorem rotateConfig_algo2RunFrom {k p : ℕ} (nb : Fin k → ℕ) (hnb : ∀ j, nb j ≤ p)
    (r₀ s : ℕ) (C : Config k p TwoColour) (t : ℕ) :
    rotateConfig s (algo2RunFrom nb hnb r₀ C t) =
      algo2RunFrom (rotateReq s nb) (rotateReq_le s hnb)
        (r₀ + (k - s % k)) (rotateConfig s C) t := by
  rw [algo2RunFrom_eq, algo2RunFrom_eq, minBlueReq_rotate]
  exact rotateConfig_cappedRunFrom (minBlueReq nb) nb hnb r₀ s C t

end Papers.arxiv_1905_08856
