module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Baumann, Sara Grundel, Philipp
   Sauerteig, and Karl Worthmann, "Surrogate Models in Bidirectional Optimization of Coupled
   Microgrids", arXiv:1911.04547 (v1), https://arxiv.org/abs/1911.04547. Original paper
   copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Optimization.Control.StateRollout
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Lower-Level Single-Microgrid Battery Model and Convexity (`arXiv:1911.04547`)

Lower-level residential storage dynamics, finite-horizon feasibility, microgrid averaging,
reference trajectory averaging, and quadratic tracking well-posedness from Manuel Baumann,
Sara Grundel, Philipp Sauerteig, and Karl Worthmann, *Surrogate Models in Bidirectional
Optimization of Coupled Microgrids* (`arXiv:1911.04547v1`).

## Main declarations

- **Battery & dynamics**: `BatteryParams`, `stateSet`, `controlSet`, `zero_mem_controlSet`,
  `isCompact_controlSet`, `convex_controlSet`, `socTransition`, `socTrajectory`, `outputAt`,
  `socTrajectory_eq_sum`, `socTrajectory_zero_mem_stateSet`.
- **Finite horizon**: `extendControl`, `IsFeasibleControl`, `feasibleControlSet`,
  `zero_mem_feasibleControlSet`, `isCompact_feasibleControlSet`, `convex_feasibleControlSet`,
  `controlOutputMap`, `controlZeroOutputMap`, `feasibleOutputSet`,
  `feasibleOutputSet_eq_image_add`, `feasibleOutputSet_nonempty`, `isCompact_feasibleOutputSet`,
  `convex_feasibleOutputSet`.
- **Single microgrid & optimization**: `mgFeasibleSet`, `mgFeasibleSet_nonempty`,
  `isCompact_mgFeasibleSet`, `convex_mgFeasibleSet`, `mgAvg`, `mgAvgFeasibleSet`,
  `mem_mgAvg_image_iff_mem_mgAvgFeasibleSet`, `mgAvgFeasibleSet_nonempty`,
  `isCompact_mgAvgFeasibleSet`, `convex_mgAvgFeasibleSet`, `refTrajectory`,
  `card_Icc_refTrajectory`, `lowerCost`, `lowerCost_eq_norm_sq`, `strictConvexOn_lowerCost`,
  `IsLowerOptimal`, `exists_isLowerOptimal`, `mgAvg_eq_of_isLowerOptimal`,
  `existsUnique_isMinOn_lowerCost_mgAvgFeasibleSet`.
- **Proof repair & Section 5.2 parameters**: `mgAvgOutput_eq_add_weighted_discharge`,
  `mgAvgOutput_eq_homogeneous_gamma`, `erratum1_prop1_avg_gamma_counterexample`,
  `paperBatteryMean`, `paperInitialSoc`, `paperInitialSoc_mem_stateSet`,
  `paperBatteryMean_lowerOptimal_exists`.

## Source correspondence

In `arxiv-version.tex` (`arXiv:1911.04547v1`) (inside `namespace Papers.arxiv_1911_04547`):
- Section 2.2, Eqs. (3)–(4), line 254, Eqs. (5)–(6): `BatteryParams` through
  `mgAvg_eq_of_isLowerOptimal`.
- Section 4.1 (Proposition 1): `socTrajectory_eq_sum`, `mgAvgFeasibleSet`,
  `mem_mgAvg_image_iff_mem_mgAvgFeasibleSet`, `existsUnique_isMinOn_lowerCost_mgAvgFeasibleSet`,
  `mgAvgOutput_eq_add_weighted_discharge`, `mgAvgOutput_eq_homogeneous_gamma`,
  `erratum1_prop1_avg_gamma_counterexample`.
- Section 5.2: `paperBatteryMean`, `paperInitialSoc`, `paperInitialSoc_mem_stateSet`.

## Formalization notes

- **Line 501 (Proposition 1 proof) — statement discrepancy**: Averaging Eq. (3b)
  gives `(I : ℝ)⁻¹ * ∑ i, gamma_i * u_i⁻(n)` (`mgAvgOutput_eq_add_weighted_discharge`), not
  `\bar{\gamma}\bar{u}^-(n)`. The factored form holds for homogeneous `gamma_i`
  (`mgAvgOutput_eq_homogeneous_gamma`) and fails in general
  (`erratum1_prop1_avg_gamma_counterexample`). Proposition 1 itself remains valid because the
  repaired average depends on `w` only through `\bar{w}`.
-/

public section

namespace Papers.arxiv_1911_04547

/-! ### Battery parameters, state set, and control constraint set -/

section BatteryParameters

/-- Physical and efficiency parameters of a residential battery storage unit (Eq. (3)
and Eq. (4)). -/
@[ext]
structure BatteryParams where
  /-- Length of a discrete time step in hours (`T > 0`). -/
  T : ℝ
  /-- Self-discharge retention factor (`alpha ∈ (0, 1]`). -/
  alpha : ℝ
  /-- Charging conversion efficiency (`beta ∈ (0, 1]`). -/
  beta : ℝ
  /-- Discharging conversion efficiency (`gamma ∈ (0, 1]`). -/
  gamma : ℝ
  /-- Nonnegative battery capacity (`C ≥ 0`). -/
  capacity : ℝ
  /-- Lower bound on discharging control (`uMin < 0`). -/
  uMin : ℝ
  /-- Upper bound on charging control (`uMax > 0`). -/
  uMax : ℝ
  /-- Positivity of the discrete time step. -/
  T_pos : 0 < T
  /-- Self-discharge factor lies in `(0, 1]`. -/
  alpha_mem : alpha ∈ Set.Ioc (0 : ℝ) 1
  /-- Charging efficiency lies in `(0, 1]`. -/
  beta_mem : beta ∈ Set.Ioc (0 : ℝ) 1
  /-- Discharging efficiency lies in `(0, 1]`. -/
  gamma_mem : gamma ∈ Set.Ioc (0 : ℝ) 1
  /-- Nonnegativity of battery capacity. -/
  capacity_nonneg : 0 ≤ capacity
  /-- Strict negativity of the discharging lower bound. -/
  uMin_neg : uMin < 0
  /-- Strict positivity of the charging upper bound. -/
  uMax_pos : 0 < uMax

/-- Feasible state-of-charge interval `[0, C]` for battery parameters `p`. -/
@[expose] def stateSet (p : BatteryParams) : Set ℝ := Set.Icc 0 p.capacity

/-- Definitional identity for `Papers.arxiv_1911_04547.stateSet`. -/
theorem stateSet_def (p : BatteryParams) : stateSet p = Set.Icc 0 p.capacity := rfl

/-- Membership characterization for `Papers.arxiv_1911_04547.stateSet`. -/
@[simp, grind =]
theorem mem_stateSet_iff (p : BatteryParams) (x : ℝ) :
    x ∈ stateSet p ↔ 0 ≤ x ∧ x ≤ p.capacity := Iff.rfl

/-- Zero state of charge is always feasible. -/
theorem zero_mem_stateSet (p : BatteryParams) : (0 : ℝ) ∈ stateSet p :=
  ⟨le_rfl, p.capacity_nonneg⟩

/-- The state-of-charge constraint set `stateSet p` is compact. -/
theorem isCompact_stateSet (p : BatteryParams) : IsCompact (stateSet p) := isCompact_Icc

/-- The state-of-charge constraint set `stateSet p` is convex. -/
theorem convex_stateSet (p : BatteryParams) : Convex ℝ (stateSet p) := convex_Icc 0 p.capacity

/-- Feasible charging/discharging control pair set `\mathbb{U}_{\kappa_i}` matching
Eq. (4), where `u.1` is charging (`u⁺`) and `u.2` is discharging (`u⁻`). -/
@[expose] def controlSet (p : BatteryParams) : Set (ℝ × ℝ) :=
  {u | p.uMin ≤ u.2 ∧ u.2 ≤ 0 ∧ 0 ≤ u.1 ∧ u.1 ≤ p.uMax ∧
    0 ≤ u.2 / p.uMin + u.1 / p.uMax ∧ u.2 / p.uMin + u.1 / p.uMax ≤ 1}

/-- Definitional identity for `Papers.arxiv_1911_04547.controlSet`. -/
theorem controlSet_def (p : BatteryParams) :
    controlSet p = {u | p.uMin ≤ u.2 ∧ u.2 ≤ 0 ∧ 0 ≤ u.1 ∧ u.1 ≤ p.uMax ∧
      0 ≤ u.2 / p.uMin + u.1 / p.uMax ∧ u.2 / p.uMin + u.1 / p.uMax ≤ 1} := rfl

/-- Membership characterization for `Papers.arxiv_1911_04547.controlSet`. -/
@[simp, grind =]
theorem mem_controlSet_iff (p : BatteryParams) (u : ℝ × ℝ) :
    u ∈ controlSet p ↔ p.uMin ≤ u.2 ∧ u.2 ≤ 0 ∧ 0 ≤ u.1 ∧ u.1 ≤ p.uMax ∧
      0 ≤ u.2 / p.uMin + u.1 / p.uMax ∧ u.2 / p.uMin + u.1 / p.uMax ≤ 1 := Iff.rfl

/-- The zero control pair `(0, 0)` lies in `controlSet p`. -/
theorem zero_mem_controlSet (p : BatteryParams) : (0 : ℝ × ℝ) ∈ controlSet p := by
  simp [p.uMin_neg.le, p.uMax_pos.le]

/-- The feasible control pair set `controlSet p` is compact. -/
theorem isCompact_controlSet (p : BatteryParams) : IsCompact (controlSet p) := by
  have hsub : controlSet p ⊆ Set.Icc (0 : ℝ) p.uMax ×ˢ Set.Icc p.uMin 0 := fun u hu ↦
    ⟨⟨hu.2.2.1, hu.2.2.2.1⟩, ⟨hu.1, hu.2.1⟩⟩
  have hclosed : IsClosed (controlSet p) := by
    have heq : controlSet p = {u : ℝ × ℝ | p.uMin ≤ u.2} ∩ {u | u.2 ≤ 0} ∩ {u | 0 ≤ u.1} ∩
        {u | u.1 ≤ p.uMax} ∩ {u | 0 ≤ u.2 / p.uMin + u.1 / p.uMax} ∩
        {u | u.2 / p.uMin + u.1 / p.uMax ≤ 1} := by
      ext u; simp only [mem_controlSet_iff, Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto
    rw [heq]
    exact (((((isClosed_le continuous_const continuous_snd).inter
      (isClosed_le continuous_snd continuous_const)).inter
      (isClosed_le continuous_const continuous_fst)).inter
      (isClosed_le continuous_fst continuous_const)).inter
      (isClosed_le continuous_const (by fun_prop))).inter
      (isClosed_le (by fun_prop) continuous_const)
  exact (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hclosed hsub

/-- The feasible control pair set `controlSet p` is convex. -/
theorem convex_controlSet (p : BatteryParams) : Convex ℝ (controlSet p) := by
  intro u hu v hv a b ha hb hab
  simp only [mem_controlSet_iff] at hu hv ⊢
  have h1 : (a • u + b • v).1 = a * u.1 + b * v.1 := rfl
  have h2 : (a • u + b • v).2 = a * u.2 + b * v.2 := rfl
  rw [h1, h2]
  have hcomb : (a * u.2 + b * v.2) / p.uMin + (a * u.1 + b * v.1) / p.uMax =
      a * (u.2 / p.uMin + u.1 / p.uMax) + b * (v.2 / p.uMin + v.1 / p.uMax) := by ring
  refine ⟨by nlinarith [hu.1, hv.1], by nlinarith [hu.2.1, hv.2.1],
    by nlinarith [hu.2.2.1, hv.2.2.1], by nlinarith [hu.2.2.2.1, hv.2.2.2.1], ?_, ?_⟩
  · rw [hcomb]; nlinarith [hu.2.2.2.2.1, hv.2.2.2.2.1]
  · rw [hcomb]; nlinarith [hu.2.2.2.2.2, hv.2.2.2.2.2]

end BatteryParameters

/-! ### Discrete-time battery dynamics and affine rollout -/

section Dynamics

/-- Single-step SoC transition Eq. (3a): `alpha * x + T * (beta * u⁺ + u⁻)`. -/
@[expose] def socTransition (p : BatteryParams) (x : ℝ) (u : ℝ × ℝ) : ℝ :=
  p.alpha * x + p.T * (p.beta * u.1 + u.2)

/-- Curried definitional identity for `Papers.arxiv_1911_04547.socTransition`. -/
theorem socTransition_def (p : BatteryParams) :
    socTransition p = fun x u ↦ p.alpha * x + p.T * (p.beta * u.1 + u.2) := rfl

/-- Pointwise evaluation of `Papers.arxiv_1911_04547.socTransition`. -/
@[simp, grind =]
lemma socTransition_apply (p : BatteryParams) (x : ℝ) (u : ℝ × ℝ) :
    socTransition p x u = p.alpha * x + p.T * (p.beta * u.1 + u.2) := rfl

/-- Zero-control state transition simplifies to self-discharge scaling `alpha * x`. -/
theorem socTransition_zero (p : BatteryParams) (x : ℝ) :
    socTransition p x (0, 0) = p.alpha * x := by simp

/-- State-of-charge trajectory starting at `x0` under `u`, via `Dynamics.stateRollout`. -/
@[expose] def socTrajectory (p : BatteryParams) (x0 : ℝ) (u : ℕ → ℝ × ℝ) : ℕ → ℝ :=
  Dynamics.stateRollout (fun _ x v ↦ socTransition p x v) x0 u

/-- Definitional identity for `Papers.arxiv_1911_04547.socTrajectory`. -/
theorem socTrajectory_def (p : BatteryParams) (x0 : ℝ) (u : ℕ → ℝ × ℝ) :
    socTrajectory p x0 u = Dynamics.stateRollout (fun _ x v ↦ socTransition p x v) x0 u := rfl

/-- At time `0`, `socTrajectory p x0 u 0` equals the initial state `x0`. -/
@[simp, grind =]
lemma socTrajectory_zero (p : BatteryParams) (x0 : ℝ) (u : ℕ → ℝ × ℝ) :
    socTrajectory p x0 u 0 = x0 := rfl

/-- One-step recurrence for `Papers.arxiv_1911_04547.socTrajectory`. -/
@[simp, grind =]
lemma socTrajectory_succ (p : BatteryParams) (x0 : ℝ) (u : ℕ → ℝ × ℝ) (n : ℕ) :
    socTrajectory p x0 u (n + 1) = socTransition p (socTrajectory p x0 u n) (u n) := rfl

/-- Strict causality of `Papers.arxiv_1911_04547.socTrajectory` in the control sequence. -/
theorem socTrajectory_congr_control (p : BatteryParams) (x0 : ℝ) {u₁ u₂ : ℕ → ℝ × ℝ} {n : ℕ}
    (hu : ∀ t < n, u₁ t = u₂ t) :
    socTrajectory p x0 u₁ n = socTrajectory p x0 u₂ n :=
  Dynamics.stateRollout_congr_control hu

/-- Closed-form affine expansion of the state-of-charge trajectory (`arxiv-version.tex:499`). -/
theorem socTrajectory_eq_sum (p : BatteryParams) (x0 : ℝ) (u : ℕ → ℝ × ℝ) (n : ℕ) :
    socTrajectory p x0 u (n + 1) =
      p.alpha ^ (n + 1) * x0 +
        p.T * ∑ l ∈ Finset.range (n + 1), p.alpha ^ (n - l) * (p.beta * (u l).1 + (u l).2) := by
  induction n with
  | zero => simp [socTransition_apply, pow_one]
  | succ n ih =>
    rw [socTrajectory_succ, ih, socTransition_apply]
    have hsum :
        p.alpha * (p.T * ∑ l ∈ Finset.range (n + 1),
          p.alpha ^ (n - l) * (p.beta * (u l).1 + (u l).2)) =
          p.T * ∑ l ∈ Finset.range (n + 1),
            p.alpha ^ (n + 1 - l) * (p.beta * (u l).1 + (u l).2) := by
      rw [mul_left_comm, Finset.mul_sum]
      refine congr_arg (p.T * ·) (Finset.sum_congr rfl fun l hl ↦ ?_)
      have hle : l ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
      rw [← mul_assoc, ← pow_succ', Nat.sub_add_comm hle]
    rw [show n + 1 + 1 = (n + 1) + 1 from rfl, Finset.sum_range_succ (n := n + 1),
      Nat.sub_self, pow_zero, one_mul, mul_add, ← mul_assoc, ← pow_succ', hsum]
    ring

/-- Under zero control, a feasible initial state of charge stays in `stateSet p` at all times. -/
theorem socTrajectory_zero_mem_stateSet (p : BatteryParams) {x0 : ℝ} (hx0 : x0 ∈ stateSet p)
    (n : ℕ) : socTrajectory p x0 0 n ∈ stateSet p := by
  induction n with
  | zero => exact hx0
  | succ n ih =>
    rw [socTrajectory_succ, Pi.zero_apply]
    change socTransition p (socTrajectory p x0 0 n) (0, 0) ∈ stateSet p
    rw [socTransition_zero, mem_stateSet_iff]
    exact ⟨mul_nonneg p.alpha_mem.1.le ih.1,
      by nlinarith [p.alpha_mem.1, p.alpha_mem.2, ih.1, ih.2]⟩

private theorem socTrajectory_convex_comb (p : BatteryParams) (x0 : ℝ) (u v : ℕ → ℝ × ℝ)
    {a b : ℝ} (hab : a + b = 1) (n : ℕ) :
    socTrajectory p x0 (a • u + b • v) n =
      a * socTrajectory p x0 u n + b * socTrajectory p x0 v n := by
  induction n with
  | zero => change x0 = a * x0 + b * x0; rw [← add_mul, hab, one_mul]
  | succ n ih =>
    have h1 : (a • u + b • v) n = (a * (u n).1 + b * (v n).1, a * (u n).2 + b * (v n).2) := rfl
    simp only [socTrajectory_succ, socTransition_apply, h1, ih]; ring

/-- Single-step power demand output Eq. (3b): `w + u⁺ + gamma * u⁻`. -/
@[expose] def outputAt (p : BatteryParams) (w : ℝ) (u : ℝ × ℝ) : ℝ := w + u.1 + p.gamma * u.2

/-- Curried definitional identity for `Papers.arxiv_1911_04547.outputAt`. -/
theorem outputAt_def (p : BatteryParams) :
    outputAt p = fun w u ↦ w + u.1 + p.gamma * u.2 := rfl

/-- Pointwise evaluation of `Papers.arxiv_1911_04547.outputAt`. -/
@[simp, grind =]
lemma outputAt_apply (p : BatteryParams) (w : ℝ) (u : ℝ × ℝ) :
    outputAt p w u = w + u.1 + p.gamma * u.2 := rfl

end Dynamics

/-! ### Finite-horizon feasibility for a single subsystem -/

section FiniteHorizon

/-- Extends a finite-horizon control sequence `u : Fin N → ℝ × ℝ` by `(0, 0)` after step `N`. -/
@[expose] def extendControl {N : ℕ} (u : Fin N → ℝ × ℝ) (n : ℕ) : ℝ × ℝ :=
  if h : n < N then u ⟨n, h⟩ else (0, 0)

/-- Definitional identity for `Papers.arxiv_1911_04547.extendControl`. -/
theorem extendControl_def {N : ℕ} (u : Fin N → ℝ × ℝ) :
    extendControl u = fun n ↦ if h : n < N then u ⟨n, h⟩ else (0, 0) := rfl

/-- Evaluation of `extendControl u n` when `n < N`. -/
@[simp, grind =]
lemma extendControl_of_lt {N : ℕ} (u : Fin N → ℝ × ℝ) {n : ℕ} (hn : n < N) :
    extendControl u n = u ⟨n, hn⟩ := by simp [extendControl, hn]

/-- Evaluation of `extendControl u n` when `N ≤ n`. -/
@[simp, grind =]
lemma extendControl_of_le {N : ℕ} (u : Fin N → ℝ × ℝ) {n : ℕ} (hn : N ≤ n) :
    extendControl u n = (0, 0) := by simp [extendControl, Nat.not_lt.mpr hn]

/-- Extending the zero finite-horizon control sequence yields the zero sequence. -/
@[simp]
theorem extendControl_zero (N : ℕ) : extendControl (0 : Fin N → ℝ × ℝ) = 0 := by
  funext n; by_cases hn : n < N
  · simp [hn]
  · simp [extendControl_of_le _ (Nat.not_lt.mp hn)]

private theorem extendControl_add {N : ℕ} (u v : Fin N → ℝ × ℝ) :
    extendControl (u + v) = extendControl u + extendControl v := by
  funext n; by_cases hn : n < N
  · simp [hn]
  · simp [extendControl_of_le _ (Nat.not_lt.mp hn)]

private theorem extendControl_smul {N : ℕ} (c : ℝ) (u : Fin N → ℝ × ℝ) :
    extendControl (c • u) = c • extendControl u := by
  funext n; by_cases hn : n < N
  · simp [hn]
  · simp [extendControl_of_le _ (Nat.not_lt.mp hn)]

private theorem continuous_extendControl_eval {N : ℕ} (n : ℕ) :
    Continuous (fun u : Fin N → ℝ × ℝ ↦ extendControl u n) := by
  by_cases hn : n < N
  · simpa [extendControl_of_lt _ hn] using
      (continuous_apply (⟨n, hn⟩ : Fin N) : Continuous fun u : Fin N → ℝ × ℝ ↦ u ⟨n, hn⟩)
  · simpa [extendControl_of_le _ (Nat.not_lt.mp hn)] using
      (continuous_const : Continuous fun _ : Fin N → ℝ × ℝ ↦ (0 : ℝ × ℝ))

private theorem continuous_socTrajectory_extendControl (p : BatteryParams) (x0 : ℝ) (N n : ℕ) :
    Continuous (fun u : Fin N → ℝ × ℝ ↦ socTrajectory p x0 (extendControl u) n) := by
  induction n with
  | zero => simpa using continuous_const
  | succ n ih =>
    simp only [socTrajectory_succ, socTransition_apply]
    have he := continuous_extendControl_eval (N := N) n
    fun_prop

/-- Finite-horizon feasibility predicate on `u : Fin N → ℝ × ℝ` starting at `x0`. -/
@[expose] def IsFeasibleControl {N : ℕ} (p : BatteryParams) (x0 : ℝ) (u : Fin N → ℝ × ℝ) : Prop :=
  (∀ n : Fin N, u n ∈ controlSet p) ∧
    ∀ n : Fin (N + 1), socTrajectory p x0 (extendControl u) n ∈ stateSet p

/-- Definitional identity for `Papers.arxiv_1911_04547.IsFeasibleControl`. -/
theorem isFeasibleControl_def {N : ℕ} (p : BatteryParams) (x0 : ℝ) (u : Fin N → ℝ × ℝ) :
    IsFeasibleControl p x0 u =
      ((∀ n : Fin N, u n ∈ controlSet p) ∧
        ∀ n : Fin (N + 1), socTrajectory p x0 (extendControl u) n ∈ stateSet p) := rfl

/-- Characterization of `Papers.arxiv_1911_04547.IsFeasibleControl`. -/
@[simp, grind =]
theorem isFeasibleControl_iff {N : ℕ} (p : BatteryParams) (x0 : ℝ) (u : Fin N → ℝ × ℝ) :
    IsFeasibleControl p x0 u ↔
      (∀ n : Fin N, u n ∈ controlSet p) ∧
        ∀ n : Fin (N + 1), socTrajectory p x0 (extendControl u) n ∈ stateSet p := Iff.rfl

/-- Set of feasible finite-horizon controls starting at `x0`. -/
@[expose] def feasibleControlSet (N : ℕ) (p : BatteryParams) (x0 : ℝ) : Set (Fin N → ℝ × ℝ) :=
  {u | IsFeasibleControl p x0 u}

/-- Definitional identity for `Papers.arxiv_1911_04547.feasibleControlSet`. -/
theorem feasibleControlSet_def (N : ℕ) (p : BatteryParams) (x0 : ℝ) :
    feasibleControlSet N p x0 = {u | IsFeasibleControl p x0 u} := rfl

/-- Membership characterization for `Papers.arxiv_1911_04547.feasibleControlSet`. -/
@[simp, grind =]
theorem mem_feasibleControlSet_iff {N : ℕ} (p : BatteryParams) (x0 : ℝ) (u : Fin N → ℝ × ℝ) :
    u ∈ feasibleControlSet N p x0 ↔ IsFeasibleControl p x0 u := Iff.rfl

/-- When `x0 ∈ stateSet p`, the zero control sequence is feasible. -/
theorem zero_mem_feasibleControlSet (N : ℕ) (p : BatteryParams) {x0 : ℝ}
    (hx0 : x0 ∈ stateSet p) : (0 : Fin N → ℝ × ℝ) ∈ feasibleControlSet N p x0 := by
  refine ⟨fun _ ↦ zero_mem_controlSet p, fun n ↦ ?_⟩
  rw [extendControl_zero]
  exact socTrajectory_zero_mem_stateSet p hx0 n

/-- The feasible finite-horizon control set `feasibleControlSet N p x0` is compact. -/
theorem isCompact_feasibleControlSet (N : ℕ) (p : BatteryParams) (x0 : ℝ) :
    IsCompact (feasibleControlSet N p x0) := by
  have hsub : feasibleControlSet N p x0 ⊆ Set.univ.pi fun _ : Fin N ↦ controlSet p :=
    fun u hu n _ ↦ hu.1 n
  have hbox : IsCompact (Set.univ.pi fun _ : Fin N ↦ controlSet p) :=
    isCompact_univ_pi fun _ ↦ isCompact_controlSet p
  have hclosed : IsClosed (feasibleControlSet N p x0) := by
    have heq : feasibleControlSet N p x0 = (Set.univ.pi fun _ : Fin N ↦ controlSet p) ∩
        ⋂ n : Fin (N + 1),
          (fun u : Fin N → ℝ × ℝ ↦ socTrajectory p x0 (extendControl u) n) ⁻¹' stateSet p := by
      ext u; simp [mem_feasibleControlSet_iff]
    rw [heq]
    exact hbox.isClosed.inter <| isClosed_iInter fun n ↦
      (isCompact_stateSet p).isClosed.preimage (continuous_socTrajectory_extendControl p x0 N n)
  exact hbox.of_isClosed_subset hclosed hsub

/-- The feasible finite-horizon control set `feasibleControlSet N p x0` is convex. -/
theorem convex_feasibleControlSet (N : ℕ) (p : BatteryParams) (x0 : ℝ) :
    Convex ℝ (feasibleControlSet N p x0) := by
  intro u hu v hv a b ha hb hab
  refine ⟨fun n ↦ convex_controlSet p (hu.1 n) (hv.1 n) ha hb hab, fun n ↦ ?_⟩
  rw [extendControl_add, extendControl_smul, extendControl_smul,
    socTrajectory_convex_comb p x0 (extendControl u) (extendControl v) hab n]
  exact convex_stateSet p (hu.2 n) (hv.2 n) ha hb hab

/-- Finite-horizon power demand output map `u ↦ (n ↦ outputAt p (w n) (u n))`. -/
@[expose] def controlOutputMap {N : ℕ} (p : BatteryParams) (w : Fin N → ℝ) (u : Fin N → ℝ × ℝ) :
    Fin N → ℝ :=
  fun n ↦ outputAt p (w n) (u n)

/-- Definitional identity for `Papers.arxiv_1911_04547.controlOutputMap`. -/
theorem controlOutputMap_def {N : ℕ} (p : BatteryParams) (w : Fin N → ℝ) (u : Fin N → ℝ × ℝ) :
    controlOutputMap p w u = fun n ↦ outputAt p (w n) (u n) := rfl

/-- Pointwise evaluation of `Papers.arxiv_1911_04547.controlOutputMap`. -/
@[simp, grind =]
lemma controlOutputMap_apply {N : ℕ} (p : BatteryParams) (w : Fin N → ℝ) (u : Fin N → ℝ × ℝ)
    (n : Fin N) :
    controlOutputMap p w u n = outputAt p (w n) (u n) := rfl

/-- Zero-load control-to-output linear map `u ↦ (n ↦ (u n).1 + p.gamma * (u n).2)`. -/
@[expose] def controlZeroOutputMap {N : ℕ} (p : BatteryParams) (u : Fin N → ℝ × ℝ) : Fin N → ℝ :=
  fun n ↦ (u n).1 + p.gamma * (u n).2

/-- Definitional identity for `Papers.arxiv_1911_04547.controlZeroOutputMap`. -/
theorem controlZeroOutputMap_def {N : ℕ} (p : BatteryParams) (u : Fin N → ℝ × ℝ) :
    controlZeroOutputMap p u = fun n ↦ (u n).1 + p.gamma * (u n).2 := rfl

/-- Pointwise evaluation of `Papers.arxiv_1911_04547.controlZeroOutputMap`. -/
@[simp, grind =]
lemma controlZeroOutputMap_apply {N : ℕ} (p : BatteryParams) (u : Fin N → ℝ × ℝ) (n : Fin N) :
    controlZeroOutputMap p u n = (u n).1 + p.gamma * (u n).2 := rfl

/-- Splitting of `controlOutputMap` into net consumption `w` plus the linear control output. -/
theorem controlOutputMap_eq_add {N : ℕ} (p : BatteryParams) (w : Fin N → ℝ)
    (u : Fin N → ℝ × ℝ) :
    controlOutputMap p w u = w + controlZeroOutputMap p u := by
  ext n; simp [add_assoc]

private def controlZeroOutputLinearMap (N : ℕ) (p : BatteryParams) :
    (Fin N → ℝ × ℝ) →ₗ[ℝ] (Fin N → ℝ) where
  toFun := controlZeroOutputMap p
  map_add' u v := by ext n; simp; ring
  map_smul' c u := by ext n; simp; ring

private theorem continuous_controlZeroOutputMap {N : ℕ} (p : BatteryParams) :
    Continuous (controlZeroOutputMap p : (Fin N → ℝ × ℝ) → Fin N → ℝ) := by
  unfold controlZeroOutputMap; fun_prop

private theorem convex_image_add_const {E : Type*} [AddCommGroup E] [Module ℝ E]
    (w : E) {S : Set E} (hS : Convex ℝ S) : Convex ℝ ((fun d ↦ w + d) '' S) := by
  intro x ⟨d₁, hd₁, hx⟩ y ⟨d₂, hd₂, hy⟩ a b ha hb hab
  refine ⟨a • d₁ + b • d₂, hS hd₁ hd₂ ha hb hab, ?_⟩
  subst hx hy
  calc
    w + (a • d₁ + b • d₂) = (a + b) • w + (a • d₁ + b • d₂) := by rw [hab, one_smul]
    _ = a • (w + d₁) + b • (w + d₂) := by rw [add_smul, smul_add, smul_add]; abel

/-- Feasible output set `\mathbb{D}_i` over horizon `N` for initial state `x0` and net
consumption `w`. -/
@[expose]
def feasibleOutputSet {N : ℕ} (p : BatteryParams) (x0 : ℝ) (w : Fin N → ℝ) : Set (Fin N → ℝ) :=
  controlOutputMap p w '' feasibleControlSet N p x0

/-- Definitional identity for `Papers.arxiv_1911_04547.feasibleOutputSet`. -/
theorem feasibleOutputSet_def {N : ℕ} (p : BatteryParams) (x0 : ℝ) (w : Fin N → ℝ) :
    feasibleOutputSet p x0 w = controlOutputMap p w '' feasibleControlSet N p x0 := rfl

/-- Membership characterization for `Papers.arxiv_1911_04547.feasibleOutputSet`. -/
theorem mem_feasibleOutputSet_iff {N : ℕ} (p : BatteryParams) (x0 : ℝ) (w z : Fin N → ℝ) :
    z ∈ feasibleOutputSet p x0 w ↔
      ∃ u : Fin N → ℝ × ℝ, IsFeasibleControl p x0 u ∧ controlOutputMap p w u = z := Iff.rfl

/-- Translation identity separating the net consumption `w` from the zero-load output image. -/
theorem feasibleOutputSet_eq_image_add {N : ℕ} (p : BatteryParams) (x0 : ℝ) (w : Fin N → ℝ) :
    feasibleOutputSet p x0 w =
      (fun d ↦ w + d) '' (controlZeroOutputMap p '' feasibleControlSet N p x0) := by
  rw [feasibleOutputSet_def, Set.image_image]
  exact Set.image_congr fun u _ ↦ controlOutputMap_eq_add p w u

/-- When `x0 ∈ stateSet p`, the feasible output set `feasibleOutputSet p x0 w` is nonempty. -/
theorem feasibleOutputSet_nonempty {N : ℕ} (p : BatteryParams) {x0 : ℝ} (hx0 : x0 ∈ stateSet p)
    (w : Fin N → ℝ) : (feasibleOutputSet p x0 w).Nonempty :=
  ⟨controlOutputMap p w 0, 0, zero_mem_feasibleControlSet N p hx0, rfl⟩

/-- The feasible output set `feasibleOutputSet p x0 w` is compact (line 254). -/
theorem isCompact_feasibleOutputSet {N : ℕ} (p : BatteryParams) (x0 : ℝ) (w : Fin N → ℝ) :
    IsCompact (feasibleOutputSet p x0 w) := by
  rw [feasibleOutputSet_eq_image_add]
  exact ((isCompact_feasibleControlSet N p x0).image (continuous_controlZeroOutputMap p)).image
    (continuous_const.add continuous_id)

/-- The feasible output set `feasibleOutputSet p x0 w` is convex (line 254). -/
theorem convex_feasibleOutputSet {N : ℕ} (p : BatteryParams) (x0 : ℝ) (w : Fin N → ℝ) :
    Convex ℝ (feasibleOutputSet p x0 w) := by
  rw [feasibleOutputSet_eq_image_add]
  exact convex_image_add_const w
    ((convex_feasibleControlSet N p x0).linear_image (controlZeroOutputLinearMap N p))

end FiniteHorizon

/-! ### Single microgrid aggregation, reference trajectory, and lower-level optimization -/

section Microgrid

/-- Cartesian product feasible output set `\mathbb{D}^{(\kappa)}` of a single microgrid with `I`
subsystems over horizon `N`. -/
@[expose] def mgFeasibleSet {I N : ℕ} (params : Fin I → BatteryParams) (x0 : Fin I → ℝ)
    (w : Fin I → Fin N → ℝ) : Set (Fin I → Fin N → ℝ) :=
  Set.univ.pi fun i ↦ feasibleOutputSet (params i) (x0 i) (w i)

/-- Definitional identity for `Papers.arxiv_1911_04547.mgFeasibleSet`. -/
theorem mgFeasibleSet_def {I N : ℕ} (params : Fin I → BatteryParams) (x0 : Fin I → ℝ)
    (w : Fin I → Fin N → ℝ) :
    mgFeasibleSet params x0 w = Set.univ.pi fun i ↦ feasibleOutputSet (params i) (x0 i) (w i) :=
  rfl

/-- Membership characterization for `Papers.arxiv_1911_04547.mgFeasibleSet`. -/
@[simp, grind =]
theorem mem_mgFeasibleSet_iff {I N : ℕ} (params : Fin I → BatteryParams) (x0 : Fin I → ℝ)
    (w z : Fin I → Fin N → ℝ) :
    z ∈ mgFeasibleSet params x0 w ↔
      ∀ i : Fin I, z i ∈ feasibleOutputSet (params i) (x0 i) (w i) := by
  simp [mgFeasibleSet_def]

/-- When every subsystem starts in its feasible SoC interval, `mgFeasibleSet` is nonempty. -/
theorem mgFeasibleSet_nonempty {I N : ℕ} (params : Fin I → BatteryParams) (x0 : Fin I → ℝ)
    (w : Fin I → Fin N → ℝ) (hx0 : ∀ i : Fin I, x0 i ∈ stateSet (params i)) :
    (mgFeasibleSet params x0 w).Nonempty :=
  Set.univ_pi_nonempty_iff.mpr fun i ↦ feasibleOutputSet_nonempty (params i) (hx0 i) (w i)

/-- The microgrid feasible output set `mgFeasibleSet params x0 w` is compact (line 254). -/
theorem isCompact_mgFeasibleSet {I N : ℕ} (params : Fin I → BatteryParams) (x0 : Fin I → ℝ)
    (w : Fin I → Fin N → ℝ) : IsCompact (mgFeasibleSet params x0 w) :=
  isCompact_univ_pi fun i ↦ isCompact_feasibleOutputSet (params i) (x0 i) (w i)

/-- The microgrid feasible output set `mgFeasibleSet params x0 w` is convex (line 254). -/
theorem convex_mgFeasibleSet {I N : ℕ} (params : Fin I → BatteryParams) (x0 : Fin I → ℝ)
    (w : Fin I → Fin N → ℝ) : Convex ℝ (mgFeasibleSet params x0 w) :=
  convex_pi fun i _ ↦ convex_feasibleOutputSet (params i) (x0 i) (w i)

/-- Empirical average of `I` subsystem trajectories over horizon `N`. -/
@[expose] noncomputable def mgAvg {I N : ℕ} (z : Fin I → Fin N → ℝ) : Fin N → ℝ :=
  fun n ↦ (I : ℝ)⁻¹ * ∑ i : Fin I, z i n

/-- Definitional identity for `Papers.arxiv_1911_04547.mgAvg`. -/
theorem mgAvg_def {I N : ℕ} (z : Fin I → Fin N → ℝ) :
    mgAvg z = fun n ↦ (I : ℝ)⁻¹ * ∑ i : Fin I, z i n := rfl

/-- Pointwise evaluation of `Papers.arxiv_1911_04547.mgAvg`. -/
@[simp, grind =]
lemma mgAvg_apply {I N : ℕ} (z : Fin I → Fin N → ℝ) (n : Fin N) :
    mgAvg z n = (I : ℝ)⁻¹ * ∑ i : Fin I, z i n := rfl

/-- Averaging the zero family gives the zero trajectory. -/
@[simp]
theorem mgAvg_zero (I N : ℕ) : mgAvg (0 : Fin I → Fin N → ℝ) = 0 := by
  ext n; simp

private theorem mgAvg_add {I N : ℕ} (z₁ z₂ : Fin I → Fin N → ℝ) :
    mgAvg (z₁ + z₂) = mgAvg z₁ + mgAvg z₂ := by
  ext n; simp [Finset.sum_add_distrib, mul_add]

private theorem mgAvg_smul {I N : ℕ} (c : ℝ) (z : Fin I → Fin N → ℝ) :
    mgAvg (c • z) = c • mgAvg z := by
  ext n; simp only [mgAvg_apply, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]; ring

private noncomputable def mgAvgLinearMap (I N : ℕ) : (Fin I → Fin N → ℝ) →ₗ[ℝ] (Fin N → ℝ) where
  toFun := mgAvg
  map_add' := mgAvg_add
  map_smul' := mgAvg_smul

private theorem continuous_mgAvg (I N : ℕ) :
    Continuous (mgAvg : (Fin I → Fin N → ℝ) → Fin N → ℝ) := by
  unfold mgAvg; fun_prop

/-- Feasible set of average microgrid power demands parameterized directly by average net
consumption `wBar` and initial states `x0`. -/
@[expose] def mgAvgFeasibleSet {I N : ℕ} (params : Fin I → BatteryParams) (x0 : Fin I → ℝ)
    (wBar : Fin N → ℝ) : Set (Fin N → ℝ) :=
  {zBar | ∃ u : Fin I → Fin N → ℝ × ℝ,
    (∀ i, IsFeasibleControl (params i) (x0 i) (u i)) ∧
    zBar = wBar + mgAvg (fun i ↦ controlZeroOutputMap (params i) (u i))}

/-- Definitional identity for `Papers.arxiv_1911_04547.mgAvgFeasibleSet`. -/
theorem mgAvgFeasibleSet_def {I N : ℕ} (params : Fin I → BatteryParams) (x0 : Fin I → ℝ)
    (wBar : Fin N → ℝ) :
    mgAvgFeasibleSet params x0 wBar =
      {zBar | ∃ u : Fin I → Fin N → ℝ × ℝ,
        (∀ i, IsFeasibleControl (params i) (x0 i) (u i)) ∧
        zBar = wBar + mgAvg (fun i ↦ controlZeroOutputMap (params i) (u i))} := rfl

/-- Membership characterization for `Papers.arxiv_1911_04547.mgAvgFeasibleSet`. -/
theorem mem_mgAvgFeasibleSet_iff {I N : ℕ} (params : Fin I → BatteryParams) (x0 : Fin I → ℝ)
    (wBar zBar : Fin N → ℝ) :
    zBar ∈ mgAvgFeasibleSet params x0 wBar ↔
      ∃ u : Fin I → Fin N → ℝ × ℝ,
        (∀ i, IsFeasibleControl (params i) (x0 i) (u i)) ∧
        zBar = wBar + mgAvg (fun i ↦ controlZeroOutputMap (params i) (u i)) := Iff.rfl

/-- Exact identification of `mgAvg '' mgFeasibleSet params x0 w` with
`mgAvgFeasibleSet params x0 wBar` whenever `wBar = mgAvg w` (holds for all `I`, in particular
`0 < I`). -/
theorem mem_mgAvg_image_iff_mem_mgAvgFeasibleSet {I N : ℕ} (params : Fin I → BatteryParams)
    (x0 : Fin I → ℝ) (w : Fin I → Fin N → ℝ) {wBar : Fin N → ℝ} (hwBar : wBar = mgAvg w)
    (zBar : Fin N → ℝ) :
    zBar ∈ mgAvg '' mgFeasibleSet params x0 w ↔ zBar ∈ mgAvgFeasibleSet params x0 wBar := by
  subst hwBar
  constructor
  · rintro ⟨z, hz, rfl⟩
    simp only [mem_mgFeasibleSet_iff, mem_feasibleOutputSet_iff] at hz
    let u : Fin I → Fin N → ℝ × ℝ := fun i ↦ Classical.choose (hz i)
    refine ⟨u, fun i ↦ (Classical.choose_spec (hz i)).1, ?_⟩
    have hz_eq : z = w + fun i ↦ controlZeroOutputMap (params i) (u i) := by
      ext i n; rw [← (Classical.choose_spec (hz i)).2]
      dsimp only [u]
      simp only [controlOutputMap_apply, outputAt_apply, controlZeroOutputMap_apply, Pi.add_apply,
        add_assoc]
    rw [hz_eq, mgAvg_add]
  · rintro ⟨u, hu, rfl⟩
    refine ⟨fun i ↦ controlOutputMap (params i) (w i) (u i),
      (mem_mgFeasibleSet_iff params x0 w _).mpr fun i ↦ ⟨u i, hu i, rfl⟩, ?_⟩
    have hout : (fun i ↦ controlOutputMap (params i) (w i) (u i)) =
        w + fun i ↦ controlZeroOutputMap (params i) (u i) := by
      ext i n
      simp only [controlOutputMap_apply, outputAt_apply, controlZeroOutputMap_apply, Pi.add_apply,
        add_assoc]
    rw [hout, mgAvg_add]

/-- When every subsystem starts in its feasible SoC interval, `mgAvgFeasibleSet` is nonempty. -/
theorem mgAvgFeasibleSet_nonempty {I N : ℕ} (params : Fin I → BatteryParams) (x0 : Fin I → ℝ)
    (wBar : Fin N → ℝ) (hx0 : ∀ i : Fin I, x0 i ∈ stateSet (params i)) :
    (mgAvgFeasibleSet params x0 wBar).Nonempty := by
  refine ⟨wBar, 0, fun i ↦ zero_mem_feasibleControlSet N (params i) (hx0 i), ?_⟩
  have hzero :
      (fun i : Fin I ↦ controlZeroOutputMap (params i) ((0 : Fin I → Fin N → ℝ × ℝ) i)) = 0 := by
    ext i n; simp
  rw [hzero, mgAvg_zero, add_zero]

private noncomputable def jointZeroOutputLinearMap {I N : ℕ} (params : Fin I → BatteryParams) :
    (Fin I → Fin N → ℝ × ℝ) →ₗ[ℝ] (Fin N → ℝ) where
  toFun u := mgAvg fun i ↦ controlZeroOutputMap (params i) (u i)
  map_add' u v := by
    have h : (fun i ↦ controlZeroOutputMap (params i) ((u + v) i)) =
        (fun i ↦ controlZeroOutputMap (params i) (u i)) +
        (fun i ↦ controlZeroOutputMap (params i) (v i)) := by ext i n; simp; ring
    rw [h, mgAvg_add]
  map_smul' c u := by
    have h : (fun i ↦ controlZeroOutputMap (params i) ((c • u) i)) =
        c • (fun i ↦ controlZeroOutputMap (params i) (u i)) := by ext i n; simp; ring
    rw [h, mgAvg_smul]; rfl

private theorem continuous_jointZeroOutput {I N : ℕ} (params : Fin I → BatteryParams) :
    Continuous (fun u : Fin I → Fin N → ℝ × ℝ ↦
      mgAvg (fun i ↦ controlZeroOutputMap (params i) (u i))) :=
  (continuous_mgAvg I N).comp (continuous_pi fun i ↦
    (continuous_controlZeroOutputMap (params i)).comp (continuous_apply i))

private theorem mgAvgFeasibleSet_eq_image {I N : ℕ} (params : Fin I → BatteryParams)
    (x0 : Fin I → ℝ) (wBar : Fin N → ℝ) :
    mgAvgFeasibleSet params x0 wBar = (fun d ↦ wBar + d) ''
      ((jointZeroOutputLinearMap params) ''
        (Set.univ.pi fun i ↦ feasibleControlSet N (params i) (x0 i))) := by
  ext zBar; simp only [mem_mgAvgFeasibleSet_iff, Set.mem_image, Set.mem_pi, Set.mem_univ,
    forall_true_left, mem_feasibleControlSet_iff]
  exact ⟨fun ⟨u, hu, heq⟩ ↦ ⟨jointZeroOutputLinearMap params u, ⟨u, hu, rfl⟩, heq.symm⟩,
    fun ⟨d, ⟨u, hu, hd⟩, heq⟩ ↦ ⟨u, hu, by rw [← heq, ← hd]; rfl⟩⟩

/-- The feasible average power demand set `mgAvgFeasibleSet params x0 wBar` is compact. -/
theorem isCompact_mgAvgFeasibleSet {I N : ℕ} (params : Fin I → BatteryParams) (x0 : Fin I → ℝ)
    (wBar : Fin N → ℝ) : IsCompact (mgAvgFeasibleSet params x0 wBar) := by
  rw [mgAvgFeasibleSet_eq_image]
  have hK : IsCompact (Set.univ.pi fun i : Fin I ↦ feasibleControlSet N (params i) (x0 i)) :=
    isCompact_univ_pi fun i ↦ isCompact_feasibleControlSet N (params i) (x0 i)
  exact (hK.image (continuous_jointZeroOutput params)).image (continuous_const.add continuous_id)

/-- The feasible average power demand set `mgAvgFeasibleSet params x0 wBar` is convex. -/
theorem convex_mgAvgFeasibleSet {I N : ℕ} (params : Fin I → BatteryParams) (x0 : Fin I → ℝ)
    (wBar : Fin N → ℝ) : Convex ℝ (mgAvgFeasibleSet params x0 wBar) := by
  rw [mgAvgFeasibleSet_eq_image]
  have hC : Convex ℝ (Set.univ.pi fun i : Fin I ↦ feasibleControlSet N (params i) (x0 i)) :=
    convex_pi fun i _ ↦ convex_feasibleControlSet N (params i) (x0 i)
  exact convex_image_add_const wBar (hC.linear_image (jointZeroOutputLinearMap params))

/-- Reference trajectory `\bar{\zeta}(n)` averaging past net consumption over window `N` and all
`I` agents (Eq. (5)). -/
@[expose] noncomputable def refTrajectory {I : ℕ} (w : Fin I → ℕ → ℝ) (N n : ℕ) : ℝ :=
  ((I : ℝ) * (min N (n + 1) : ℝ))⁻¹ *
    ∑ j ∈ Finset.Icc (n - min n (N - 1)) n, ∑ i : Fin I, w i j

/-- Curried definitional identity for `Papers.arxiv_1911_04547.refTrajectory`. -/
theorem refTrajectory_def {I : ℕ} (w : Fin I → ℕ → ℝ) (N : ℕ) :
    refTrajectory w N = fun n : ℕ ↦
      ((I : ℝ) * (min N (n + 1) : ℝ))⁻¹ *
        ∑ j ∈ Finset.Icc (n - min n (N - 1)) n, ∑ i : Fin I, w i j := rfl

/-- Pointwise evaluation of `Papers.arxiv_1911_04547.refTrajectory`. -/
@[simp, grind =]
lemma refTrajectory_apply {I : ℕ} (w : Fin I → ℕ → ℝ) (N n : ℕ) :
    refTrajectory w N n =
      ((I : ℝ) * (min N (n + 1) : ℝ))⁻¹ *
        ∑ j ∈ Finset.Icc (n - min n (N - 1)) n, ∑ i : Fin I, w i j := rfl

/-- Cardinality of the averaging window in `refTrajectory` when `1 ≤ N`. -/
theorem card_Icc_refTrajectory {N : ℕ} (hN : 1 ≤ N) (n : ℕ) :
    (Finset.Icc (n - min n (N - 1)) n).card = min N (n + 1) := by
  rw [Nat.card_Icc]; omega

/-- Constant net consumption produces the same constant reference trajectory when `0 < I` and
`1 ≤ N`. -/
theorem refTrajectory_const {I N : ℕ} (hI : 0 < I) (hN : 1 ≤ N) (c : ℝ) (n : ℕ) :
    refTrajectory (fun (_ : Fin I) (_ : ℕ) ↦ c) N n = c := by
  rw [refTrajectory_apply]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    card_Icc_refTrajectory hN n]
  have hI0 : (I : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hI.ne'
  have hM0 : min (N : ℝ) ((n : ℝ) + 1) ≠ 0 :=
    ne_of_gt (lt_min (Nat.cast_pos.mpr hN) (by positivity))
  rw [Nat.cast_min, Nat.cast_add, Nat.cast_one]
  field_simp [hI0, hM0]

/-- Lower-level quadratic tracking objective `g(\bar{z}) = \|\bar{\zeta} - \bar{z}\|_2^2`
(Eq. (6)). -/
@[expose] def lowerCost {N : ℕ} (zetaBar zBar : Fin N → ℝ) : ℝ :=
  ∑ n : Fin N, (zetaBar n - zBar n) ^ 2

/-- Curried definitional identity for `Papers.arxiv_1911_04547.lowerCost`. -/
theorem lowerCost_def {N : ℕ} (zetaBar : Fin N → ℝ) :
    lowerCost zetaBar = fun zBar ↦ ∑ n : Fin N, (zetaBar n - zBar n) ^ 2 := rfl

/-- Pointwise evaluation of `Papers.arxiv_1911_04547.lowerCost`. -/
@[simp, grind =]
lemma lowerCost_apply {N : ℕ} (zetaBar zBar : Fin N → ℝ) :
    lowerCost zetaBar zBar = ∑ n : Fin N, (zetaBar n - zBar n) ^ 2 := rfl

/-- Tracking cost vanishes at the reference trajectory itself. -/
theorem lowerCost_self {N : ℕ} (zetaBar : Fin N → ℝ) : lowerCost zetaBar zetaBar = 0 := by
  simp

/-- The lower-level tracking objective is always nonnegative. -/
theorem lowerCost_nonneg {N : ℕ} (zetaBar zBar : Fin N → ℝ) : 0 ≤ lowerCost zetaBar zBar :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Exact identification of `lowerCost` with the squared `L²` Euclidean norm in `PiLp 2`. -/
theorem lowerCost_eq_norm_sq {N : ℕ} (zetaBar zBar : Fin N → ℝ) :
    lowerCost zetaBar zBar = ‖WithLp.toLp 2 zetaBar - WithLp.toLp 2 zBar‖ ^ 2 := by
  rw [← WithLp.toLp_sub, PiLp.norm_sq_eq_of_L2]
  simp [lowerCost_apply]

private theorem continuous_lowerCost {N : ℕ} (zetaBar : Fin N → ℝ) :
    Continuous (lowerCost zetaBar) := by
  unfold lowerCost; fun_prop

/-- Strict convexity of the quadratic tracking cost `lowerCost zetaBar` on all of `Fin N → ℝ`. -/
theorem strictConvexOn_lowerCost {N : ℕ} (zetaBar : Fin N → ℝ) :
    StrictConvexOn ℝ Set.univ (lowerCost zetaBar) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  have hne : ∃ n₀ : Fin N, x n₀ ≠ y n₀ := by
    by_contra hall; push Not at hall; exact hxy (funext hall)
  rcases hne with ⟨n₀, hn₀⟩
  have hterm : ∀ n : Fin N,
      (zetaBar n - (a * x n + b * y n)) ^ 2 + a * b * (x n - y n) ^ 2 =
        a * (zetaBar n - x n) ^ 2 + b * (zetaBar n - y n) ^ 2 := fun n ↦ by
    have h0 : (zetaBar n - (a * x n + b * y n)) ^ 2 =
        ((a + b) * zetaBar n - (a * x n + b * y n)) ^ 2 := by rw [hab, one_mul]
    have h1 : a * (a + b) * (zetaBar n - x n) ^ 2 + b * (a + b) * (zetaBar n - y n) ^ 2 =
        a * (zetaBar n - x n) ^ 2 + b * (zetaBar n - y n) ^ 2 := by rw [hab, mul_one, mul_one]
    rw [h0, ← h1]; ring
  have hpos : 0 < ∑ n : Fin N, a * b * (x n - y n) ^ 2 :=
    Finset.sum_pos' (fun n _ ↦ mul_nonneg (mul_nonneg ha.le hb.le) (sq_nonneg _))
      ⟨n₀, Finset.mem_univ n₀, mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr hn₀))⟩
  have hsum_eq : lowerCost zetaBar (a • x + b • y) + ∑ n : Fin N, a * b * (x n - y n) ^ 2 =
      a • lowerCost zetaBar x + b • lowerCost zetaBar y := by
    simp only [lowerCost_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← Finset.sum_add_distrib,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ ↦ hterm n
  linarith

/-- Optimality predicate for the lower-level microgrid problem Eq. (6). -/
@[expose] def IsLowerOptimal {I N : ℕ} (params : Fin I → BatteryParams) (x0 : Fin I → ℝ)
    (w : Fin I → Fin N → ℝ) (zetaBar : Fin N → ℝ) (z : Fin I → Fin N → ℝ) : Prop :=
  z ∈ mgFeasibleSet params x0 w ∧
    IsMinOn (fun y ↦ lowerCost zetaBar (mgAvg y)) (mgFeasibleSet params x0 w) z

/-- Definitional identity for `Papers.arxiv_1911_04547.IsLowerOptimal`. -/
theorem isLowerOptimal_def {I N : ℕ} (params : Fin I → BatteryParams) (x0 : Fin I → ℝ)
    (w : Fin I → Fin N → ℝ) (zetaBar : Fin N → ℝ) (z : Fin I → Fin N → ℝ) :
    IsLowerOptimal params x0 w zetaBar z =
      (z ∈ mgFeasibleSet params x0 w ∧
        IsMinOn (fun y ↦ lowerCost zetaBar (mgAvg y)) (mgFeasibleSet params x0 w) z) := rfl

/-- Characterization of `Papers.arxiv_1911_04547.IsLowerOptimal`. -/
theorem isLowerOptimal_iff {I N : ℕ} (params : Fin I → BatteryParams) (x0 : Fin I → ℝ)
    (w : Fin I → Fin N → ℝ) (zetaBar : Fin N → ℝ) (z : Fin I → Fin N → ℝ) :
    IsLowerOptimal params x0 w zetaBar z ↔
      z ∈ mgFeasibleSet params x0 w ∧
        ∀ y ∈ mgFeasibleSet params x0 w,
          lowerCost zetaBar (mgAvg z) ≤ lowerCost zetaBar (mgAvg y) := Iff.rfl

/-- Existence of an optimal solution to the lower-level microgrid problem Eq. (6). -/
theorem exists_isLowerOptimal {I N : ℕ} (params : Fin I → BatteryParams) (x0 : Fin I → ℝ)
    (w : Fin I → Fin N → ℝ) (zetaBar : Fin N → ℝ)
    (hx0 : ∀ i : Fin I, x0 i ∈ stateSet (params i)) :
    ∃ z, IsLowerOptimal params x0 w zetaBar z :=
  (isCompact_mgFeasibleSet params x0 w).exists_isMinOn (mgFeasibleSet_nonempty params x0 w hx0)
    ((continuous_lowerCost zetaBar).comp (continuous_mgAvg I N)).continuousOn

/-- Uniqueness of the optimal average output vector `mgAvg z` in Eq. (6). -/
theorem mgAvg_eq_of_isLowerOptimal {I N : ℕ} {params : Fin I → BatteryParams} {x0 : Fin I → ℝ}
    {w : Fin I → Fin N → ℝ} {zetaBar : Fin N → ℝ} {z₁ z₂ : Fin I → Fin N → ℝ}
    (hz₁ : IsLowerOptimal params x0 w zetaBar z₁)
    (hz₂ : IsLowerOptimal params x0 w zetaBar z₂) :
    mgAvg z₁ = mgAvg z₂ :=
  ((strictConvexOn_lowerCost zetaBar).subset (Set.subset_univ _)
    ((convex_mgFeasibleSet params x0 w).linear_image (mgAvgLinearMap I N))).eq_of_isMinOn
      (by rintro _ ⟨y, hy, rfl⟩; exact hz₁.2 hy) (by rintro _ ⟨y, hy, rfl⟩; exact hz₂.2 hy)
      ⟨z₁, hz₁.1, rfl⟩ ⟨z₂, hz₂.1, rfl⟩

/-- Well-posedness of the lower-level problem over `mgAvgFeasibleSet` (`Proposition 1` in
`arxiv-version.tex:491`): for every `(wBar, x0, zetaBar)` with `x0 i ∈ stateSet (params i)`,
there is a unique optimal average power demand `zBar ∈ mgAvgFeasibleSet params x0 wBar`. -/
theorem existsUnique_isMinOn_lowerCost_mgAvgFeasibleSet {I N : ℕ}
    (params : Fin I → BatteryParams) (x0 : Fin I → ℝ) (wBar zetaBar : Fin N → ℝ)
    (hx0 : ∀ i : Fin I, x0 i ∈ stateSet (params i)) :
    ∃! zBar, zBar ∈ mgAvgFeasibleSet params x0 wBar ∧
      IsMinOn (lowerCost zetaBar) (mgAvgFeasibleSet params x0 wBar) zBar := by
  obtain ⟨zBar, hzBar, hmin⟩ := (isCompact_mgAvgFeasibleSet params x0 wBar).exists_isMinOn
    (mgAvgFeasibleSet_nonempty params x0 wBar hx0) (continuous_lowerCost zetaBar).continuousOn
  refine ⟨zBar, ⟨hzBar, hmin⟩, fun y ⟨hy, hymin⟩ ↦ ?_⟩
  exact ((strictConvexOn_lowerCost zetaBar).subset (Set.subset_univ _)
    (convex_mgAvgFeasibleSet params x0 wBar)).eq_of_isMinOn hymin hmin hy hzBar

end Microgrid

/-! ### Proposition 1 proof formula repair and discharging-efficiency counterexample -/

section Prop1Repair

/-- Repaired averaged output identity replacing `\bar{\gamma} \bar{u}^-` at line 501 of
`arxiv-version.tex` by `(I : ℝ)⁻¹ * ∑ i, (params i).gamma * (u i n).2`. -/
theorem mgAvgOutput_eq_add_weighted_discharge {I N : ℕ}
    (params : Fin I → BatteryParams) (w : Fin I → Fin N → ℝ)
    (u : Fin I → Fin N → ℝ × ℝ) (n : Fin N) :
    mgAvg (fun i ↦ controlOutputMap (params i) (w i) (u i)) n =
      mgAvg w n + mgAvg (fun i m ↦ (u i m).1) n +
        (I : ℝ)⁻¹ * ∑ i : Fin I, (params i).gamma * (u i n).2 := by
  simp only [mgAvg_apply, controlOutputMap_apply, outputAt_apply]; simp_rw [Finset.sum_add_distrib]
  ring

/-- The factored expression at line 501 of `arxiv-version.tex` holds when all discharging
efficiencies `(params i).gamma` agree. -/
theorem mgAvgOutput_eq_homogeneous_gamma {I N : ℕ}
    (params : Fin I → BatteryParams) (w : Fin I → Fin N → ℝ)
    (u : Fin I → Fin N → ℝ × ℝ) (n : Fin N)
    (hgamma : ∀ i j : Fin I, (params i).gamma = (params j).gamma) :
    mgAvg (fun i ↦ controlOutputMap (params i) (w i) (u i)) n =
      mgAvg w n + mgAvg (fun i m ↦ (u i m).1) n +
        ((I : ℝ)⁻¹ * ∑ i : Fin I, (params i).gamma) * mgAvg (fun i m ↦ (u i m).2) n := by
  rw [mgAvgOutput_eq_add_weighted_discharge]
  cases I with
  | zero => simp [mgAvg_apply]
  | succ k =>
    have hc : ∀ i : Fin (k + 1), (params i).gamma = (params 0).gamma := fun i ↦ hgamma i 0
    have hsg : ∑ i : Fin (k + 1), (params i).gamma = ((k + 1 : ℕ) : ℝ) * (params 0).gamma := by
      simp [hc]
    have hsp : ∑ i : Fin (k + 1), (params i).gamma * (u i n).2 =
        (params 0).gamma * ∑ i : Fin (k + 1), (u i n).2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [hc i]
    have hne : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    simp only [mgAvg_apply, hsg, hsp]; field_simp [hne]

/-- Counterexample (`I = 2, N = 2`) showing that line 501 of `arxiv-version.tex` fails for
heterogeneous discharging efficiencies (`gamma₀ = 1`, `gamma₁ = 1 / 2`) under feasible battery
parameters and feasible controls. -/
theorem erratum1_prop1_avg_gamma_counterexample :
    ∃ (params : Fin 2 → BatteryParams) (x0 : Fin 2 → ℝ) (w : Fin 2 → Fin 2 → ℝ)
      (u : Fin 2 → Fin 2 → ℝ × ℝ),
      (∀ i, x0 i ∈ stateSet (params i)) ∧
      (∀ i, IsFeasibleControl (params i) (x0 i) (u i)) ∧
      mgAvg (fun i ↦ controlOutputMap (params i) (w i) (u i)) 0 ≠
        mgAvg w 0 + mgAvg (fun i m ↦ (u i m).1) 0 +
          ((2 : ℝ)⁻¹ * ∑ i : Fin 2, (params i).gamma) *
            mgAvg (fun i m ↦ (u i m).2) 0 := by
  let p0 : BatteryParams := ⟨0.5, 1, 1, 1, 1, -0.24, 0.25, by norm_num, ⟨by norm_num, le_rfl⟩,
    ⟨by norm_num, le_rfl⟩, ⟨by norm_num, le_rfl⟩, by norm_num, by norm_num, by norm_num⟩
  let p1 : BatteryParams := ⟨0.5, 1, 1, 1 / 2, 1, -0.24, 0.25, by norm_num, ⟨by norm_num, le_rfl⟩,
    ⟨by norm_num, le_rfl⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩
  let params : Fin 2 → BatteryParams := ![p0, p1]
  let x0 : Fin 2 → ℝ := fun _ ↦ 0.5
  let u0 : Fin 2 → ℝ × ℝ := ![((0 : ℝ), (-0.2 : ℝ)), (0, 0)]
  have hx0 : ∀ i : Fin 2, x0 i ∈ stateSet (params i) := fun i ↦ by
    fin_cases i <;> simp [params, p0, p1, x0, mem_stateSet_iff] <;> norm_num
  have hu0 : IsFeasibleControl p0 (0.5 : ℝ) u0 := by
    refine ⟨fun n ↦ ?_, fun n ↦ ?_⟩
    · fin_cases n
      · simp [u0, p0, mem_controlSet_iff]; norm_num
      · exact zero_mem_controlSet p0
    · fin_cases n <;>
        simp [socTrajectory_succ, socTransition_apply, extendControl_of_lt, u0, p0] <;> norm_num
  refine ⟨params, x0, 0, ![u0, 0], hx0, fun i ↦ ?_, ?_⟩
  · fin_cases i
    · exact hu0
    · exact zero_mem_feasibleControlSet 2 p1 (hx0 1)
  · simp only [mgAvg_apply, controlOutputMap_apply, outputAt_apply, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.zero_apply,
      params, p0, p1, u0]
    norm_num

end Prop1Repair

/-! ### Concrete Section 5.2 battery parameters and non-vacuity witness -/

section NumericalParameters

/-- Mean battery parameters from Section 5.2 (`arxiv-version.tex:597`): `T = 0.5`, `alpha = 1`,
`beta = 1`, `gamma = 1`, `C = 0.98`, `uMin = -0.24`, `uMax = 0.25`. -/
@[expose] def paperBatteryMean : BatteryParams :=
  ⟨0.5, 1, 1, 1, 0.98, -0.24, 0.25, by norm_num, ⟨by norm_num, le_rfl⟩, ⟨by norm_num, le_rfl⟩,
    ⟨by norm_num, le_rfl⟩, by norm_num, by norm_num, by norm_num⟩

/-- Initial state of charge `\hat{x} = 0.5 * C = 0.49` (`arxiv-version.tex:597`). -/
@[expose] def paperInitialSoc : ℝ := 0.49

/-- The Section 5.2 initial state of charge `0.49` lies in `stateSet paperBatteryMean`. -/
theorem paperInitialSoc_mem_stateSet : paperInitialSoc ∈ stateSet paperBatteryMean := by
  simp only [paperInitialSoc, stateSet_def, paperBatteryMean, Set.mem_Icc]; norm_num

/-- Non-vacuity check on the Section 5.2 parameters (`N = 6`, `I = 2`): there exists an optimal
lower-level profile whose average output is uniquely determined. -/
theorem paperBatteryMean_lowerOptimal_exists (w : Fin 2 → Fin 6 → ℝ) (zetaBar : Fin 6 → ℝ) :
    ∃ z, IsLowerOptimal (fun _ : Fin 2 ↦ paperBatteryMean) (fun _ ↦ paperInitialSoc) w zetaBar z ∧
      ∀ z', IsLowerOptimal (fun _ : Fin 2 ↦ paperBatteryMean) (fun _ ↦ paperInitialSoc) w
        zetaBar z' → mgAvg z' = mgAvg z :=
  let ⟨z, hz⟩ := exists_isLowerOptimal (fun _ : Fin 2 ↦ paperBatteryMean)
    (fun _ ↦ paperInitialSoc) w zetaBar fun _ ↦ paperInitialSoc_mem_stateSet
  ⟨z, hz, fun _ hz' ↦ mgAvg_eq_of_isLowerOptimal hz' hz⟩

end NumericalParameters

end Papers.arxiv_1911_04547
