module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jayvant Patade, Sachin Bhalekar, "A new
   class of special functions arising from the solution of differential equations involving
   multiple proportional delays", arXiv:1902.03405, https://arxiv.org/abs/1902.03405. Original
   paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Time-Dependent Delay Differential Equations: Solution and Stability Predicates

Definitions, `_def`/`_iff` characterizations, restriction lemmas, and integral equation
equivalences for autonomous delay differential equations with time-dependent delays:
$$y'(x) = g\bigl(y(x), y(x - \tau_1(x)), \dots, y(x - \tau_n(x))\bigr),$$
together with finite-horizon and global Lyapunov and asymptotic stability predicates.

## Main declarations

* **Delay states and solutions**: `Papers.arxiv_1902_03405.delayState`,
  `Papers.arxiv_1902_03405.IsTimeDepDelaySolOn`,
  `Papers.arxiv_1902_03405.IsTimeDepDelaySolIcc`,
  `Papers.arxiv_1902_03405.IsGlobalTimeDepDelaySol`, with `_def`, `_iff`, interior `HasDerivAt`
  extraction, and integral equivalences (`isTimeDepDelaySolOn_iff_integral`,
  `isTimeDepDelaySolIcc_iff_integral`, `isGlobalTimeDepDelaySol_iff_integral`).
* **Stability predicates**: `Papers.arxiv_1902_03405.IsLyapunovStableOn`,
  `Papers.arxiv_1902_03405.IsLyapunovStable`, `Papers.arxiv_1902_03405.IsAsympStable`.

## Source correspondence

* `main.tex` (, `arXiv:1902.03405`):
  Definition of flow, equilibrium, Lyapunov stability, and asymptotic stability.

## Formalization Notes

None in this foundational definition module (Section 4 finite-time stability counterexamples and
repairs live in `Papers.arxiv-1902.03405.Stability`).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace Papers.arxiv_1902_03405

/-- State vector `(y t, y (t - τ 0 t), ..., y (t - τ (n - 1) t))` for a delay differential
equation with `n` time-dependent delays `τ`. -/
def delayState {n : ℕ} (τ : Fin n → ℝ → ℝ) (y : ℝ → ℝ) (t : ℝ) : Fin (n + 1) → ℝ :=
  Fin.cons (y t) fun i ↦ y (t - τ i t)

/-- Definitional unfolding of `delayState`. -/
theorem delayState_def {n : ℕ} (τ : Fin n → ℝ → ℝ) (y : ℝ → ℝ) (t : ℝ) :
    delayState τ y t = Fin.cons (y t) fun i ↦ y (t - τ i t) :=
  rfl

/-- Component `0` of `delayState τ y t` equals the present value `y t`. -/
@[simp, grind =]
theorem delayState_zero {n : ℕ} (τ : Fin n → ℝ → ℝ) (y : ℝ → ℝ) (t : ℝ) :
    delayState τ y t 0 = y t :=
  rfl

/-- Successor component `i.succ` of `delayState τ y t` equals `y (t - τ i t)`. -/
@[simp, grind =]
theorem delayState_succ {n : ℕ} (τ : Fin n → ℝ → ℝ) (y : ℝ → ℝ) (t : ℝ) (i : Fin n) :
    delayState τ y t i.succ = y (t - τ i t) :=
  rfl

/-- Delay state of a constant function is constant. -/
@[simp]
theorem delayState_const {n : ℕ} (τ : Fin n → ℝ → ℝ) (c t : ℝ) :
    delayState τ (fun _ ↦ c) t = fun _ ↦ c := by
  ext j
  refine Fin.cases rfl (fun _ ↦ rfl) j

/-- Continuity of `delayState τ y` on `[t₀, t₁]` given continuous nonnegative delays and constant
history for `t ≤ t₀`. -/
lemma continuousOn_delayState {n : ℕ} {τ : Fin n → ℝ → ℝ} {y : ℝ → ℝ}
    {t₀ t₁ : ℝ} (hτ_nn : ∀ i, ∀ t ∈ Icc t₀ t₁, 0 ≤ τ i t)
    (hτ_cont : ∀ i, ContinuousOn (τ i) (Icc t₀ t₁))
    (hy_init : ∀ t ≤ t₀, y t = y t₀) (hy_cont : ContinuousOn y (Icc t₀ t₁)) :
    ContinuousOn (delayState τ y) (Icc t₀ t₁) := by
  have hy_ext : ContinuousOn y (Iic t₁) := by
    have hconst : ContinuousOn y (Iic t₀) :=
      continuousOn_const.congr fun s hs ↦ hy_init s (mem_Iic.mp hs)
    have hjoin : ContinuousOn y (Iic t₀ ∪ Icc t₀ t₁) :=
      hconst.union_of_isClosed hy_cont isClosed_Iic isClosed_Icc
    refine hjoin.mono fun s hs ↦ ?_
    rcases le_or_gt s t₀ with hsle | hsgt
    · exact Or.inl hsle
    · exact Or.inr ⟨hsgt.le, mem_Iic.mp hs⟩
  rw [continuousOn_pi]
  intro j
  refine Fin.cases hy_cont (fun i ↦ ?_) j
  refine hy_ext.comp (continuousOn_id.sub (hτ_cont i)) fun t ht ↦ ?_
  exact (sub_le_self t (hτ_nn i t ht)).trans ht.2

/-- A function `y : ℝ → ℝ` is a solution to the autonomous time-dependent delay differential
equation `y'(t) = g (delayState τ y t)` on the half-open interval `[t₀, tEnd)` with constant
initial history `y t = y₀` for `t ≤ t₀`. -/
def IsTimeDepDelaySolOn {n : ℕ} (g : (Fin (n + 1) → ℝ) → ℝ) (τ : Fin n → ℝ → ℝ)
    (t₀ tEnd y₀ : ℝ) (y : ℝ → ℝ) : Prop :=
  (∀ t ≤ t₀, y t = y₀) ∧ ContinuousOn y (Ico t₀ tEnd) ∧
    ∀ t ∈ Ico t₀ tEnd, HasDerivWithinAt y (g (delayState τ y t)) (Ico t₀ tEnd) t

/-- Definitional unfolding of `IsTimeDepDelaySolOn`. -/
theorem isTimeDepDelaySolOn_def {n : ℕ} (g : (Fin (n + 1) → ℝ) → ℝ) (τ : Fin n → ℝ → ℝ)
    (t₀ tEnd y₀ : ℝ) (y : ℝ → ℝ) :
    IsTimeDepDelaySolOn g τ t₀ tEnd y₀ y =
      ((∀ t ≤ t₀, y t = y₀) ∧ ContinuousOn y (Ico t₀ tEnd) ∧
        ∀ t ∈ Ico t₀ tEnd, HasDerivWithinAt y (g (delayState τ y t)) (Ico t₀ tEnd) t) :=
  rfl

/-- Equivalence characterization of `IsTimeDepDelaySolOn`. -/
@[simp, grind =]
theorem isTimeDepDelaySolOn_iff {n : ℕ} (g : (Fin (n + 1) → ℝ) → ℝ) (τ : Fin n → ℝ → ℝ)
    (t₀ tEnd y₀ : ℝ) (y : ℝ → ℝ) :
    IsTimeDepDelaySolOn g τ t₀ tEnd y₀ y ↔
      (∀ t ≤ t₀, y t = y₀) ∧ ContinuousOn y (Ico t₀ tEnd) ∧
        ∀ t ∈ Ico t₀ tEnd, HasDerivWithinAt y (g (delayState τ y t)) (Ico t₀ tEnd) t :=
  Iff.rfl

/-- History condition of a time-dependent delay solution on `[t₀, tEnd)`. -/
theorem IsTimeDepDelaySolOn.init {n : ℕ} {g : (Fin (n + 1) → ℝ) → ℝ} {τ : Fin n → ℝ → ℝ}
    {t₀ tEnd y₀ : ℝ} {y : ℝ → ℝ} (hy : IsTimeDepDelaySolOn g τ t₀ tEnd y₀ y)
    {t : ℝ} (ht : t ≤ t₀) : y t = y₀ :=
  hy.1 t ht

/-- Continuity of a time-dependent delay solution on `[t₀, tEnd)`. -/
theorem IsTimeDepDelaySolOn.continuousOn {n : ℕ} {g : (Fin (n + 1) → ℝ) → ℝ}
    {τ : Fin n → ℝ → ℝ} {t₀ tEnd y₀ : ℝ} {y : ℝ → ℝ}
    (hy : IsTimeDepDelaySolOn g τ t₀ tEnd y₀ y) : ContinuousOn y (Ico t₀ tEnd) :=
  hy.2.1

/-- Right/within derivative of a time-dependent delay solution on `[t₀, tEnd)`. -/
theorem IsTimeDepDelaySolOn.hasDerivWithinAt {n : ℕ} {g : (Fin (n + 1) → ℝ) → ℝ}
    {τ : Fin n → ℝ → ℝ} {t₀ tEnd y₀ : ℝ} {y : ℝ → ℝ}
    (hy : IsTimeDepDelaySolOn g τ t₀ tEnd y₀ y) {t : ℝ} (ht : t ∈ Ico t₀ tEnd) :
    HasDerivWithinAt y (g (delayState τ y t)) (Ico t₀ tEnd) t :=
  hy.2.2 t ht

/-- Two-sided derivative in the open interior `(t₀, tEnd)`. -/
theorem IsTimeDepDelaySolOn.hasDerivAt {n : ℕ} {g : (Fin (n + 1) → ℝ) → ℝ}
    {τ : Fin n → ℝ → ℝ} {t₀ tEnd y₀ : ℝ} {y : ℝ → ℝ}
    (hy : IsTimeDepDelaySolOn g τ t₀ tEnd y₀ y) {t : ℝ} (ht : t ∈ Ioo t₀ tEnd) :
    HasDerivAt y (g (delayState τ y t)) t :=
  (hy.hasDerivWithinAt (Ioo_subset_Ico_self ht)).hasDerivAt (Ico_mem_nhds ht.1 ht.2)

/-- Restriction of a time-dependent delay solution on `[t₀, tEnd)` to a subinterval
`[t₀, tEnd')` with `tEnd' ≤ tEnd`. -/
theorem IsTimeDepDelaySolOn.mono {n : ℕ} {g : (Fin (n + 1) → ℝ) → ℝ}
    {τ : Fin n → ℝ → ℝ} {t₀ tEnd tEnd' y₀ : ℝ} {y : ℝ → ℝ}
    (hy : IsTimeDepDelaySolOn g τ t₀ tEnd y₀ y) (hle : tEnd' ≤ tEnd) :
    IsTimeDepDelaySolOn g τ t₀ tEnd' y₀ y :=
  ⟨hy.1, hy.2.1.mono (Ico_subset_Ico_right hle),
    fun t ht ↦ (hy.2.2 t (Ico_subset_Ico_right hle ht)).mono (Ico_subset_Ico_right hle)⟩

/-- A function `y : ℝ → ℝ` is a solution to `y'(t) = g (delayState τ y t)` on the compact
interval `[t₀, tEnd]` with constant initial history `y t = y₀` for `t ≤ t₀`. -/
def IsTimeDepDelaySolIcc {n : ℕ} (g : (Fin (n + 1) → ℝ) → ℝ) (τ : Fin n → ℝ → ℝ)
    (t₀ tEnd y₀ : ℝ) (y : ℝ → ℝ) : Prop :=
  (∀ t ≤ t₀, y t = y₀) ∧ ContinuousOn y (Icc t₀ tEnd) ∧
    ∀ t ∈ Icc t₀ tEnd, HasDerivWithinAt y (g (delayState τ y t)) (Icc t₀ tEnd) t

/-- Definitional unfolding of `IsTimeDepDelaySolIcc`. -/
theorem isTimeDepDelaySolIcc_def {n : ℕ} (g : (Fin (n + 1) → ℝ) → ℝ) (τ : Fin n → ℝ → ℝ)
    (t₀ tEnd y₀ : ℝ) (y : ℝ → ℝ) :
    IsTimeDepDelaySolIcc g τ t₀ tEnd y₀ y =
      ((∀ t ≤ t₀, y t = y₀) ∧ ContinuousOn y (Icc t₀ tEnd) ∧
        ∀ t ∈ Icc t₀ tEnd, HasDerivWithinAt y (g (delayState τ y t)) (Icc t₀ tEnd) t) :=
  rfl

/-- Equivalence characterization of `IsTimeDepDelaySolIcc`. -/
@[simp, grind =]
theorem isTimeDepDelaySolIcc_iff {n : ℕ} (g : (Fin (n + 1) → ℝ) → ℝ) (τ : Fin n → ℝ → ℝ)
    (t₀ tEnd y₀ : ℝ) (y : ℝ → ℝ) :
    IsTimeDepDelaySolIcc g τ t₀ tEnd y₀ y ↔
      (∀ t ≤ t₀, y t = y₀) ∧ ContinuousOn y (Icc t₀ tEnd) ∧
        ∀ t ∈ Icc t₀ tEnd, HasDerivWithinAt y (g (delayState τ y t)) (Icc t₀ tEnd) t :=
  Iff.rfl

/-- History condition of a compact-interval delay solution. -/
theorem IsTimeDepDelaySolIcc.init {n : ℕ} {g : (Fin (n + 1) → ℝ) → ℝ} {τ : Fin n → ℝ → ℝ}
    {t₀ tEnd y₀ : ℝ} {y : ℝ → ℝ} (hy : IsTimeDepDelaySolIcc g τ t₀ tEnd y₀ y)
    {t : ℝ} (ht : t ≤ t₀) : y t = y₀ :=
  hy.1 t ht

/-- Continuity of a compact-interval delay solution on `[t₀, tEnd]`. -/
theorem IsTimeDepDelaySolIcc.continuousOn {n : ℕ} {g : (Fin (n + 1) → ℝ) → ℝ}
    {τ : Fin n → ℝ → ℝ} {t₀ tEnd y₀ : ℝ} {y : ℝ → ℝ}
    (hy : IsTimeDepDelaySolIcc g τ t₀ tEnd y₀ y) : ContinuousOn y (Icc t₀ tEnd) :=
  hy.2.1

/-- Derivative within `[t₀, tEnd]` of a compact-interval delay solution. -/
theorem IsTimeDepDelaySolIcc.hasDerivWithinAt {n : ℕ} {g : (Fin (n + 1) → ℝ) → ℝ}
    {τ : Fin n → ℝ → ℝ} {t₀ tEnd y₀ : ℝ} {y : ℝ → ℝ}
    (hy : IsTimeDepDelaySolIcc g τ t₀ tEnd y₀ y) {t : ℝ} (ht : t ∈ Icc t₀ tEnd) :
    HasDerivWithinAt y (g (delayState τ y t)) (Icc t₀ tEnd) t :=
  hy.2.2 t ht

/-- Every solution on `[t₀, tEnd]` restricts to a solution on `[t₀, tEnd)`. -/
theorem IsTimeDepDelaySolIcc.toSolOn {n : ℕ} {g : (Fin (n + 1) → ℝ) → ℝ}
    {τ : Fin n → ℝ → ℝ} {t₀ tEnd y₀ : ℝ} {y : ℝ → ℝ}
    (hy : IsTimeDepDelaySolIcc g τ t₀ tEnd y₀ y) : IsTimeDepDelaySolOn g τ t₀ tEnd y₀ y :=
  ⟨hy.1, hy.2.1.mono Ico_subset_Icc_self,
    fun t ht ↦ (hy.2.2 t (Ico_subset_Icc_self ht)).mono Ico_subset_Icc_self⟩

/-- Restriction of a compact-interval delay solution to `[t₀, tEnd']` for `tEnd' ≤ tEnd`. -/
theorem IsTimeDepDelaySolIcc.mono {n : ℕ} {g : (Fin (n + 1) → ℝ) → ℝ}
    {τ : Fin n → ℝ → ℝ} {t₀ tEnd tEnd' y₀ : ℝ} {y : ℝ → ℝ}
    (hy : IsTimeDepDelaySolIcc g τ t₀ tEnd y₀ y) (hle : tEnd' ≤ tEnd) :
    IsTimeDepDelaySolIcc g τ t₀ tEnd' y₀ y :=
  ⟨hy.1, hy.2.1.mono (Icc_subset_Icc_right hle),
    fun t ht ↦ (hy.2.2 t (Icc_subset_Icc_right hle ht)).mono (Icc_subset_Icc_right hle)⟩

/-- Integral identity for a compact-interval solution when `g` and `τ` are continuous and `τ ≥ 0`.
-/
theorem IsTimeDepDelaySolIcc.eq_integral {n : ℕ} {g : (Fin (n + 1) → ℝ) → ℝ}
    {τ : Fin n → ℝ → ℝ} {t₀ tEnd y₀ : ℝ} {y : ℝ → ℝ}
    (hg : Continuous g) (hτ_nn : ∀ i, ∀ t ∈ Icc t₀ tEnd, 0 ≤ τ i t)
    (hτ_cont : ∀ i, ContinuousOn (τ i) (Icc t₀ tEnd))
    (hy : IsTimeDepDelaySolIcc g τ t₀ tEnd y₀ y) {t : ℝ} (ht : t ∈ Icc t₀ tEnd) :
    y t = y₀ + ∫ s in t₀..t, g (delayState τ y s) := by
  have hcont : ContinuousOn (fun s ↦ g (delayState τ y s)) (Icc t₀ tEnd) :=
    hg.comp_continuousOn (continuousOn_delayState hτ_nn hτ_cont (fun s hs ↦ by
      rw [hy.init hs, hy.init le_rfl]) hy.continuousOn)
  have hint : IntervalIntegrable (fun s ↦ g (delayState τ y s)) volume t₀ t := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht.1]
    exact (hcont.mono (Icc_subset_Icc_right ht.2)).integrableOn_Icc
  have hsub := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.1
    (hy.continuousOn.mono (Icc_subset_Icc_right ht.2)) (fun s hs ↦
      ((hy.hasDerivWithinAt (Icc_subset_Icc_right ht.2 (Ioo_subset_Icc_self hs))).hasDerivAt
        (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2))).hasDerivWithinAt) hint
  rw [hy.init le_rfl] at hsub
  linarith

/-- Integral equation characterization of `IsTimeDepDelaySolIcc` for `t₀ ≤ tEnd`. -/
theorem isTimeDepDelaySolIcc_iff_integral {n : ℕ} {g : (Fin (n + 1) → ℝ) → ℝ}
    {τ : Fin n → ℝ → ℝ} {t₀ tEnd y₀ : ℝ} {y : ℝ → ℝ} (hle : t₀ ≤ tEnd)
    (hg : Continuous g) (hτ_nn : ∀ i, ∀ t ∈ Icc t₀ tEnd, 0 ≤ τ i t)
    (hτ_cont : ∀ i, ContinuousOn (τ i) (Icc t₀ tEnd)) :
    IsTimeDepDelaySolIcc g τ t₀ tEnd y₀ y ↔
      (∀ t ≤ t₀, y t = y₀) ∧ ContinuousOn y (Icc t₀ tEnd) ∧
        ∀ t ∈ Icc t₀ tEnd, y t = y₀ + ∫ s in t₀..t, g (delayState τ y s) := by
  constructor
  · intro hy
    exact ⟨hy.1, hy.2.1, fun t ht ↦ hy.eq_integral hg hτ_nn hτ_cont ht⟩
  · rintro ⟨hinit, hcont, hint_eq⟩
    refine ⟨hinit, hcont, fun t ht ↦ ?_⟩
    have hg_cont : ContinuousOn (fun s ↦ g (delayState τ y s)) (Icc t₀ tEnd) :=
      hg.comp_continuousOn (continuousOn_delayState hτ_nn hτ_cont (fun s hs ↦ by
        rw [hinit s hs, hinit t₀ le_rfl]) hcont)
    have hint_all : IntervalIntegrable (fun s ↦ g (delayState τ y s)) volume t₀ tEnd := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hle]
      exact hg_cont.integrableOn_Icc
    have hftc : HasDerivWithinAt (fun u ↦ y₀ + ∫ s in t₀..u, g (delayState τ y s))
        (g (delayState τ y t)) (Icc t₀ tEnd) t := by
      have : Fact (t ∈ Icc t₀ tEnd) := ⟨ht⟩
      refine (intervalIntegral.integral_hasDerivWithinAt_right ?_ ?_ ?_).const_add y₀
      · exact hint_all.mono_set
          (by rw [uIcc_of_le hle, uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2)
      · exact hg_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t
      · exact hg_cont t ht
    exact hftc.congr (fun s hs ↦ hint_eq s hs) (hint_eq t ht)

/-- Integral identity for a solution on `[t₀, tEnd)` when `g` and `τ` are continuous and `τ ≥ 0`.
-/
theorem IsTimeDepDelaySolOn.eq_integral {n : ℕ} {g : (Fin (n + 1) → ℝ) → ℝ}
    {τ : Fin n → ℝ → ℝ} {t₀ tEnd y₀ : ℝ} {y : ℝ → ℝ}
    (hg : Continuous g) (hτ_nn : ∀ i, ∀ t ∈ Ico t₀ tEnd, 0 ≤ τ i t)
    (hτ_cont : ∀ i, ContinuousOn (τ i) (Ico t₀ tEnd))
    (hy : IsTimeDepDelaySolOn g τ t₀ tEnd y₀ y) {t : ℝ} (ht : t ∈ Ico t₀ tEnd) :
    y t = y₀ + ∫ s in t₀..t, g (delayState τ y s) := by
  have hyIcc : IsTimeDepDelaySolIcc g τ t₀ t y₀ y :=
    ⟨hy.1, hy.2.1.mono (Icc_subset_Ico_right ht.2),
      fun s hs ↦ (hy.2.2 s (Icc_subset_Ico_right ht.2 hs)).mono (Icc_subset_Ico_right ht.2)⟩
  exact hyIcc.eq_integral hg (fun i s hs ↦ hτ_nn i s (Icc_subset_Ico_right ht.2 hs))
    (fun i ↦ (hτ_cont i).mono (Icc_subset_Ico_right ht.2)) ⟨ht.1, le_rfl⟩

/-- Integral equation characterization of `IsTimeDepDelaySolOn` when `g` and `τ` are continuous
and `τ ≥ 0`. -/
theorem isTimeDepDelaySolOn_iff_integral {n : ℕ} {g : (Fin (n + 1) → ℝ) → ℝ}
    {τ : Fin n → ℝ → ℝ} {t₀ tEnd y₀ : ℝ} {y : ℝ → ℝ}
    (hg : Continuous g) (hτ_nn : ∀ i, ∀ t ∈ Ico t₀ tEnd, 0 ≤ τ i t)
    (hτ_cont : ∀ i, ContinuousOn (τ i) (Ico t₀ tEnd)) :
    IsTimeDepDelaySolOn g τ t₀ tEnd y₀ y ↔
      (∀ t ≤ t₀, y t = y₀) ∧ ContinuousOn y (Ico t₀ tEnd) ∧
        ∀ t ∈ Ico t₀ tEnd, y t = y₀ + ∫ s in t₀..t, g (delayState τ y s) := by
  constructor
  · intro hy
    exact ⟨hy.1, hy.2.1, fun t ht ↦ hy.eq_integral hg hτ_nn hτ_cont ht⟩
  · rintro ⟨hinit, hcont, hint_eq⟩
    refine ⟨hinit, hcont, fun t ht ↦ ?_⟩
    obtain ⟨t₁, htt₁, ht₁End⟩ := exists_between ht.2
    have ht₀t₁ : t₀ ≤ t₁ := ht.1.trans htt₁.le
    have hIcc : IsTimeDepDelaySolIcc g τ t₀ t₁ y₀ y :=
      (isTimeDepDelaySolIcc_iff_integral ht₀t₁ hg
        (fun i s hs ↦ hτ_nn i s (Icc_subset_Ico_right ht₁End hs))
        (fun i ↦ (hτ_cont i).mono (Icc_subset_Ico_right ht₁End))).mpr
        ⟨hinit, hcont.mono (Icc_subset_Ico_right ht₁End),
          fun s hs ↦ hint_eq s (Icc_subset_Ico_right ht₁End hs)⟩
    have hmem : Icc t₀ t₁ ∈ 𝓝[Ico t₀ tEnd] t :=
      mem_nhdsWithin.mpr ⟨Iio t₁, isOpen_Iio, mem_Iio.mpr htt₁,
        fun s ⟨hs₁, hs₂⟩ ↦ ⟨hs₂.1, hs₁.le⟩⟩
    exact (hIcc.hasDerivWithinAt ⟨ht.1, htt₁.le⟩).mono_of_mem_nhdsWithin hmem

/-- A function `y : ℝ → ℝ` is a global solution to `y'(t) = g (delayState τ y t)` on `[t₀, ∞)`
with constant initial history `y t = y₀` for `t ≤ t₀`. -/
def IsGlobalTimeDepDelaySol {n : ℕ} (g : (Fin (n + 1) → ℝ) → ℝ) (τ : Fin n → ℝ → ℝ)
    (t₀ y₀ : ℝ) (y : ℝ → ℝ) : Prop :=
  (∀ t ≤ t₀, y t = y₀) ∧ ContinuousOn y (Ici t₀) ∧
    ∀ t ∈ Ici t₀, HasDerivWithinAt y (g (delayState τ y t)) (Ici t₀) t

/-- Definitional unfolding of `IsGlobalTimeDepDelaySol`. -/
theorem isGlobalTimeDepDelaySol_def {n : ℕ} (g : (Fin (n + 1) → ℝ) → ℝ) (τ : Fin n → ℝ → ℝ)
    (t₀ y₀ : ℝ) (y : ℝ → ℝ) :
    IsGlobalTimeDepDelaySol g τ t₀ y₀ y =
      ((∀ t ≤ t₀, y t = y₀) ∧ ContinuousOn y (Ici t₀) ∧
        ∀ t ∈ Ici t₀, HasDerivWithinAt y (g (delayState τ y t)) (Ici t₀) t) :=
  rfl

/-- Equivalence characterization of `IsGlobalTimeDepDelaySol`. -/
@[simp, grind =]
theorem isGlobalTimeDepDelaySol_iff {n : ℕ} (g : (Fin (n + 1) → ℝ) → ℝ) (τ : Fin n → ℝ → ℝ)
    (t₀ y₀ : ℝ) (y : ℝ → ℝ) :
    IsGlobalTimeDepDelaySol g τ t₀ y₀ y ↔
      (∀ t ≤ t₀, y t = y₀) ∧ ContinuousOn y (Ici t₀) ∧
        ∀ t ∈ Ici t₀, HasDerivWithinAt y (g (delayState τ y t)) (Ici t₀) t :=
  Iff.rfl

/-- History condition of a global time-dependent delay solution. -/
theorem IsGlobalTimeDepDelaySol.init {n : ℕ} {g : (Fin (n + 1) → ℝ) → ℝ}
    {τ : Fin n → ℝ → ℝ} {t₀ y₀ : ℝ} {y : ℝ → ℝ}
    (hy : IsGlobalTimeDepDelaySol g τ t₀ y₀ y) {t : ℝ} (ht : t ≤ t₀) : y t = y₀ :=
  hy.1 t ht

/-- Continuity on `[t₀, ∞)` of a global time-dependent delay solution. -/
theorem IsGlobalTimeDepDelaySol.continuousOn {n : ℕ} {g : (Fin (n + 1) → ℝ) → ℝ}
    {τ : Fin n → ℝ → ℝ} {t₀ y₀ : ℝ} {y : ℝ → ℝ}
    (hy : IsGlobalTimeDepDelaySol g τ t₀ y₀ y) : ContinuousOn y (Ici t₀) :=
  hy.2.1

/-- Derivative within `[t₀, ∞)` of a global time-dependent delay solution. -/
theorem IsGlobalTimeDepDelaySol.hasDerivWithinAt {n : ℕ} {g : (Fin (n + 1) → ℝ) → ℝ}
    {τ : Fin n → ℝ → ℝ} {t₀ y₀ : ℝ} {y : ℝ → ℝ}
    (hy : IsGlobalTimeDepDelaySol g τ t₀ y₀ y) {t : ℝ} (ht : t ∈ Ici t₀) :
    HasDerivWithinAt y (g (delayState τ y t)) (Ici t₀) t :=
  hy.2.2 t ht

/-- Two-sided derivative on `(t₀, ∞)` of a global time-dependent delay solution. -/
theorem IsGlobalTimeDepDelaySol.hasDerivAt {n : ℕ} {g : (Fin (n + 1) → ℝ) → ℝ}
    {τ : Fin n → ℝ → ℝ} {t₀ y₀ : ℝ} {y : ℝ → ℝ}
    (hy : IsGlobalTimeDepDelaySol g τ t₀ y₀ y) {t : ℝ} (ht : t₀ < t) :
    HasDerivAt y (g (delayState τ y t)) t :=
  (hy.hasDerivWithinAt ht.le).hasDerivAt (Ici_mem_nhds ht)

/-- Every global solution restricts to a solution on `[t₀, tEnd)`. -/
theorem IsGlobalTimeDepDelaySol.toSolOn {n : ℕ} {g : (Fin (n + 1) → ℝ) → ℝ}
    {τ : Fin n → ℝ → ℝ} {t₀ y₀ : ℝ} {y : ℝ → ℝ}
    (hy : IsGlobalTimeDepDelaySol g τ t₀ y₀ y) (tEnd : ℝ) :
    IsTimeDepDelaySolOn g τ t₀ tEnd y₀ y :=
  ⟨hy.1, hy.2.1.mono Ico_subset_Ici_self,
    fun t ht ↦ (hy.2.2 t ht.1).mono Ico_subset_Ici_self⟩

/-- Every global solution restricts to a solution on `[t₀, tEnd]`. -/
theorem IsGlobalTimeDepDelaySol.toSolIcc {n : ℕ} {g : (Fin (n + 1) → ℝ) → ℝ}
    {τ : Fin n → ℝ → ℝ} {t₀ y₀ : ℝ} {y : ℝ → ℝ}
    (hy : IsGlobalTimeDepDelaySol g τ t₀ y₀ y) (tEnd : ℝ) :
    IsTimeDepDelaySolIcc g τ t₀ tEnd y₀ y :=
  ⟨hy.1, hy.2.1.mono Icc_subset_Ici_self,
    fun t ht ↦ (hy.2.2 t ht.1).mono Icc_subset_Ici_self⟩

/-- Integral equation characterization of a global solution when `g` and `τ` are continuous
and `τ ≥ 0`. -/
theorem isGlobalTimeDepDelaySol_iff_integral {n : ℕ} {g : (Fin (n + 1) → ℝ) → ℝ}
    {τ : Fin n → ℝ → ℝ} {t₀ y₀ : ℝ} {y : ℝ → ℝ}
    (hg : Continuous g) (hτ_nn : ∀ i, ∀ t ∈ Ici t₀, 0 ≤ τ i t)
    (hτ_cont : ∀ i, ContinuousOn (τ i) (Ici t₀)) :
    IsGlobalTimeDepDelaySol g τ t₀ y₀ y ↔
      (∀ t ≤ t₀, y t = y₀) ∧ ContinuousOn y (Ici t₀) ∧
        ∀ t ∈ Ici t₀, y t = y₀ + ∫ s in t₀..t, g (delayState τ y s) := by
  constructor
  · intro hy
    refine ⟨hy.1, hy.2.1, fun t ht ↦ ?_⟩
    exact (hy.toSolIcc t).eq_integral hg (fun i s hs ↦ hτ_nn i s hs.1)
      (fun i ↦ (hτ_cont i).mono Icc_subset_Ici_self) ⟨ht, le_rfl⟩
  · rintro ⟨hinit, hcont, hint_eq⟩
    refine ⟨hinit, hcont, fun t ht ↦ ?_⟩
    have hIcc : IsTimeDepDelaySolIcc g τ t₀ (t + 1) y₀ y :=
      (isTimeDepDelaySolIcc_iff_integral (by linarith [mem_Ici.mp ht]) hg
        (fun i s hs ↦ hτ_nn i s hs.1) (fun i ↦ (hτ_cont i).mono Icc_subset_Ici_self)).mpr
        ⟨hinit, hcont.mono Icc_subset_Ici_self, fun s hs ↦ hint_eq s hs.1⟩
    have hmem : Icc t₀ (t + 1) ∈ 𝓝[Ici t₀] t :=
      mem_nhdsWithin.mpr ⟨Iio (t + 1), isOpen_Iio, mem_Iio.mpr (by linarith),
        fun s ⟨hs₁, hs₂⟩ ↦ ⟨hs₂, hs₁.le⟩⟩
    exact (hIcc.hasDerivWithinAt ⟨ht, by linarith⟩).mono_of_mem_nhdsWithin hmem

/-- Lyapunov stability of equilibrium `yStar` on `[t₀, tEnd)`, requiring both existence of
solutions near `yStar` and uniform `ε`-`δ` closeness on `[t₀, tEnd)`. -/
def IsLyapunovStableOn {n : ℕ} (g : (Fin (n + 1) → ℝ) → ℝ) (τ : Fin n → ℝ → ℝ)
    (t₀ tEnd yStar : ℝ) : Prop :=
  g (fun _ ↦ yStar) = 0 ∧
    ∀ ε > 0, ∃ δ > 0, ∀ y₀ : ℝ, |y₀ - yStar| < δ →
      (∃ y, IsTimeDepDelaySolOn g τ t₀ tEnd y₀ y) ∧
        ∀ y, IsTimeDepDelaySolOn g τ t₀ tEnd y₀ y → ∀ x ∈ Ico t₀ tEnd, |y x - yStar| < ε

/-- Definitional unfolding of `IsLyapunovStableOn`. -/
theorem isLyapunovStableOn_def {n : ℕ} (g : (Fin (n + 1) → ℝ) → ℝ) (τ : Fin n → ℝ → ℝ)
    (t₀ tEnd yStar : ℝ) :
    IsLyapunovStableOn g τ t₀ tEnd yStar =
      (g (fun _ ↦ yStar) = 0 ∧
        ∀ ε > 0, ∃ δ > 0, ∀ y₀ : ℝ, |y₀ - yStar| < δ →
          (∃ y, IsTimeDepDelaySolOn g τ t₀ tEnd y₀ y) ∧
            ∀ y, IsTimeDepDelaySolOn g τ t₀ tEnd y₀ y → ∀ x ∈ Ico t₀ tEnd, |y x - yStar| < ε) :=
  rfl

/-- Equivalence characterization of `IsLyapunovStableOn`. -/
@[simp, grind =]
theorem isLyapunovStableOn_iff {n : ℕ} (g : (Fin (n + 1) → ℝ) → ℝ) (τ : Fin n → ℝ → ℝ)
    (t₀ tEnd yStar : ℝ) :
    IsLyapunovStableOn g τ t₀ tEnd yStar ↔
      g (fun _ ↦ yStar) = 0 ∧
        ∀ ε > 0, ∃ δ > 0, ∀ y₀ : ℝ, |y₀ - yStar| < δ →
          (∃ y, IsTimeDepDelaySolOn g τ t₀ tEnd y₀ y) ∧
            ∀ y, IsTimeDepDelaySolOn g τ t₀ tEnd y₀ y → ∀ x ∈ Ico t₀ tEnd, |y x - yStar| < ε :=
  Iff.rfl

/-- Lyapunov stability of equilibrium `yStar` on `[t₀, ∞)`. -/
def IsLyapunovStable {n : ℕ} (g : (Fin (n + 1) → ℝ) → ℝ) (τ : Fin n → ℝ → ℝ)
    (t₀ yStar : ℝ) : Prop :=
  g (fun _ ↦ yStar) = 0 ∧
    ∀ ε > 0, ∃ δ > 0, ∀ y₀ : ℝ, |y₀ - yStar| < δ →
      (∃ y, IsGlobalTimeDepDelaySol g τ t₀ y₀ y) ∧
        ∀ y, IsGlobalTimeDepDelaySol g τ t₀ y₀ y → ∀ x ∈ Ici t₀, |y x - yStar| < ε

/-- Definitional unfolding of `IsLyapunovStable`. -/
theorem isLyapunovStable_def {n : ℕ} (g : (Fin (n + 1) → ℝ) → ℝ) (τ : Fin n → ℝ → ℝ)
    (t₀ yStar : ℝ) :
    IsLyapunovStable g τ t₀ yStar =
      (g (fun _ ↦ yStar) = 0 ∧
        ∀ ε > 0, ∃ δ > 0, ∀ y₀ : ℝ, |y₀ - yStar| < δ →
          (∃ y, IsGlobalTimeDepDelaySol g τ t₀ y₀ y) ∧
            ∀ y, IsGlobalTimeDepDelaySol g τ t₀ y₀ y → ∀ x ∈ Ici t₀, |y x - yStar| < ε) :=
  rfl

/-- Equivalence characterization of `IsLyapunovStable`. -/
@[simp, grind =]
theorem isLyapunovStable_iff {n : ℕ} (g : (Fin (n + 1) → ℝ) → ℝ) (τ : Fin n → ℝ → ℝ)
    (t₀ yStar : ℝ) :
    IsLyapunovStable g τ t₀ yStar ↔
      g (fun _ ↦ yStar) = 0 ∧
        ∀ ε > 0, ∃ δ > 0, ∀ y₀ : ℝ, |y₀ - yStar| < δ →
          (∃ y, IsGlobalTimeDepDelaySol g τ t₀ y₀ y) ∧
            ∀ y, IsGlobalTimeDepDelaySol g τ t₀ y₀ y → ∀ x ∈ Ici t₀, |y x - yStar| < ε :=
  Iff.rfl

/-- Asymptotic stability of equilibrium `yStar` on `[t₀, ∞)`. -/
def IsAsympStable {n : ℕ} (g : (Fin (n + 1) → ℝ) → ℝ) (τ : Fin n → ℝ → ℝ)
    (t₀ yStar : ℝ) : Prop :=
  IsLyapunovStable g τ t₀ yStar ∧
    ∃ δ₀ > 0, ∀ y₀ : ℝ, |y₀ - yStar| < δ₀ →
      ∀ y, IsGlobalTimeDepDelaySol g τ t₀ y₀ y → Tendsto y atTop (𝓝 yStar)

/-- Definitional unfolding of `IsAsympStable`. -/
theorem isAsympStable_def {n : ℕ} (g : (Fin (n + 1) → ℝ) → ℝ) (τ : Fin n → ℝ → ℝ)
    (t₀ yStar : ℝ) :
    IsAsympStable g τ t₀ yStar =
      (IsLyapunovStable g τ t₀ yStar ∧
        ∃ δ₀ > 0, ∀ y₀ : ℝ, |y₀ - yStar| < δ₀ →
          ∀ y, IsGlobalTimeDepDelaySol g τ t₀ y₀ y → Tendsto y atTop (𝓝 yStar)) :=
  rfl

/-- Equivalence characterization of `IsAsympStable`. -/
@[simp, grind =]
theorem isAsympStable_iff {n : ℕ} (g : (Fin (n + 1) → ℝ) → ℝ) (τ : Fin n → ℝ → ℝ)
    (t₀ yStar : ℝ) :
    IsAsympStable g τ t₀ yStar ↔
      IsLyapunovStable g τ t₀ yStar ∧
        ∃ δ₀ > 0, ∀ y₀ : ℝ, |y₀ - yStar| < δ₀ →
          ∀ y, IsGlobalTimeDepDelaySol g τ t₀ y₀ y → Tendsto y atTop (𝓝 yStar) :=
  Iff.rfl

end Papers.arxiv_1902_03405
