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
public import Papers.arxiv_1908_04689.Defs
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Order.Filter.Extr
public import Mathlib.Topology.Basic
import Mathlib.Data.Finset.Fold
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
/-!
# Alternating Subproblems, Dual Method, and Iterative Algorithm Convergence

Alternating block decomposition, closed-form `(τ, f, T)` solution and zero-offloading boundary,
Lagrangian dual method and Karush-Kuhn-Tucker recursion for `(d, x, p)`, and monotonic convergence
of the alternating iterative algorithm in `arXiv:1908.04689v1` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1908_04689.isTransformedFeasible_iff_subproblemTauFT`,
  `Papers.arxiv_1908_04689.isTransformedFeasible_iff_subproblemDXP`: alternating block slices.
- `Papers.arxiv_1908_04689.cloudAllocSum`, `Papers.arxiv_1908_04689.exists_unique_tildeT`,
  `Papers.arxiv_1908_04689.subproblemTauFT_optimal_of_pos_offload`,
  `Papers.arxiv_1908_04689.subproblemTauFT_optimal_of_zero_offload`,
  `Papers.arxiv_1908_04689.lemma4_zero_offload_counterexample`: `(τ, f, T)` solution and boundary.
- `Papers.arxiv_1908_04689.SubproblemDXPMultipliers`,
  `Papers.arxiv_1908_04689.subproblemDXPLagrangian_weak_duality`,
  `Papers.arxiv_1908_04689.kkt_power_tailSignal_eq`,
  `Papers.arxiv_1908_04689.dUpdatePos_minimizes_lagrangian`,
  `Papers.arxiv_1908_04689.dUpdateZero_minimizes_lagrangian`,
  `Papers.arxiv_1908_04689.xUpdate_minimizes_lagrangian`,
  `Papers.arxiv_1908_04689.dualSubgradientStep`: dual method, KKT recursion, and primal updates.
- `Papers.arxiv_1908_04689.IsAlgorithm1Trajectory`,
  `Papers.arxiv_1908_04689.algorithm1_objective_antitone`,
  `Papers.arxiv_1908_04689.algorithm1_objective_converges`,
  `Papers.arxiv_1908_04689.exists_algorithm1Trajectory`,
  `Papers.arxiv_1908_04689.recoverOriginalPoint`: iterative convergence, inhabitation, recovery.

## Source correspondence

- `NOMA_MEC_long_arxiv.tex` (`arXiv:1908.04689v1`), Section III-A (Problem (13), Lemma 4 /
  Eqs. (15)–(16), Problem (17), Algorithm 1), Appendix C (Eqs. (C.1)–(C.3)), and Appendix D
  (Eqs. (D.1)–(D.6)).
- See `README.md` (`## Formalization Notes`) for the Lemma 4 zero-offloading boundary note.
-/
public section
namespace Papers.arxiv_1908_04689
open Finset
variable {N : ℕ} {M : Fin N → ℕ}
private lemma tailSignalPower_nonneg {net : MECNetwork N M} (hnet : net.IsValid)
    {p : ∀ i, Fin (M i) → ℝ} (hp : ∀ i j, 0 ≤ p i j) (i : Fin N) (j : Fin (M i)) :
    0 ≤ tailSignalPower net p i j := by
  rw [tailSignalPower_apply]
  exact sum_nonneg fun l _ ↦ mul_nonneg (hp i l) (hnet.channelGain_pos i l).le
private lemma tailSumRate_nonneg {net : MECNetwork N M} (hnet : net.IsValid)
    {p : ∀ i, Fin (M i) → ℝ} (hp : ∀ i j, 0 ≤ p i j) (i : Fin N) (j : Fin (M i)) :
    0 ≤ tailSumRate net p i j := by
  rw [tailSumRate_apply]
  have hdiv_nn := div_nonneg (tailSignalPower_nonneg hnet hp i j) hnet.noisePower_pos.le
  exact mul_nonneg hnet.bandwidth_pos.le (Real.logb_nonneg (by norm_num) (by linarith))
private lemma minGroupTau_le_iff (net : MECNetwork N M) (d p : ∀ i, Fin (M i) → ℝ)
    (i : Fin N) (c : ℝ) :
    minGroupTau net d p i ≤ c ↔ 0 ≤ c ∧ ∀ j, tailData d i j / tailSumRate net p i j ≤ c := by
  rw [minGroupTau_apply, fold_max_le]; simp only [mem_univ, forall_true_left]
private lemma minGroupTau_nonneg (net : MECNetwork N M) (d p : ∀ i, Fin (M i) → ℝ) (i : Fin N) :
    0 ≤ minGroupTau net d p i := ((minGroupTau_le_iff net d p i _).mp le_rfl).1
private lemma minGroupTau_eq_zero_of_d_zero (net : MECNetwork N M) {d p : ∀ i, Fin (M i) → ℝ}
    {i : Fin N} (hd0 : ∀ j, d i j = 0) : minGroupTau net d p i = 0 :=
  le_antisymm ((minGroupTau_le_iff net d p i 0).mpr ⟨le_rfl, fun j ↦ by simp [tailData_apply, hd0]⟩)
    (minGroupTau_nonneg net d p i)
private lemma maxLocalLatency_le_iff (net : MECNetwork N M) (d : ∀ i, Fin (M i) → ℝ) (c : ℝ) :
    maxLocalLatency net d ≤ c ↔ 0 ≤ c ∧ ∀ i j, localTime net d i j ≤ c := by
  rw [maxLocalLatency_def, fold_max_le]; simp only [mem_univ, forall_true_left, fold_max_le]
  exact ⟨fun ⟨hc, h⟩ ↦ ⟨hc, fun i j ↦ (h i).2 j⟩, fun ⟨hc, h⟩ ↦ ⟨hc, fun i ↦ ⟨hc, fun j ↦ h i j⟩⟩⟩
private lemma T_nonneg_of_transformedFeasible {net : MECNetwork N M} (hnet : net.IsValid)
    (hM : ∃ i, 0 < M i) {pt : TransformedPoint N M} (hpt : IsTransformedFeasible net pt) :
    0 ≤ pt.T := by
  rcases hM with ⟨i₀, hi₀⟩; let j₀ : Fin (M i₀) := ⟨0, hi₀⟩
  refine le_trans ?_ (hpt.local_latency i₀ j₀); rw [localTime_apply]
  exact div_nonneg (mul_nonneg (hnet.cyclesPerBit_pos i₀ j₀).le
    (sub_nonneg.mpr (hpt.d_le_input i₀ j₀))) (hnet.localCap_pos i₀ j₀).le
private lemma sum_update_vec_eq (g : Fin N → ℝ → ℝ) (x : Fin N → ℝ) (i₀ : Fin N) (u : ℝ) :
    (∑ i, g i (Function.update x i₀ u i)) - (∑ i, g i (x i)) = g i₀ u - g i₀ (x i₀) := by
  simp only [← sum_sub_distrib]
  rw [sum_eq_single i₀ (fun i _ hi ↦ by simp [hi]) (fun h ↦ absurd (mem_univ i₀) h)]; simp
private lemma sum_update_pi_eq (g : ∀ i, Fin (M i) → ℝ → ℝ) (d : ∀ i, Fin (M i) → ℝ)
    (i₀ : Fin N) (j₀ : Fin (M i₀)) (u : ℝ) :
    (∑ i, ∑ j, g i j (Function.update d i₀ (Function.update (d i₀) j₀ u) i j)) -
      (∑ i, ∑ j, g i j (d i j)) = g i₀ j₀ u - g i₀ j₀ (d i₀ j₀) := by
  simp only [← sum_sub_distrib]
  rw [sum_eq_single i₀ (fun i _ hi ↦ by simp [hi]) (fun h ↦ absurd (mem_univ i₀) h),
    sum_eq_single j₀ (fun j _ hj ↦ by simp [hj]) (fun h ↦ absurd (mem_univ j₀) h)]; simp
private lemma continuousOn_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) {S : Set ℝ}
    (hf : ∀ i ∈ s, ContinuousOn (f i) S) : ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert a s ha ih =>
    simpa only [sum_insert ha, Pi.add_def] using
      (hf a (mem_insert_self a s)).add (ih fun i hi ↦ hf i (mem_insert_of_mem hi))
/-- Slice equivalence between `IsTransformedFeasible` and `IsSubproblemTauFTFeasible`. -/
theorem isTransformedFeasible_iff_subproblemTauFT {net : MECNetwork N M} (hnet : net.IsValid)
    (hM : ∃ i, 0 < M i) {d p : ∀ i, Fin (M i) → ℝ} {x : Fin N → ℝ} (hsumx : ∑ i, x i = 1)
    (hx : ∀ i, 0 ≤ x i) (hp0 : ∀ i j, 0 ≤ p i j) (hpmax : ∀ i j, p i j ≤ net.maxPower i j)
    (hd0 : ∀ i j, 0 ≤ d i j) (hdmax : ∀ i j, d i j ≤ net.inputBits i j)
    (tau : Fin N → ℝ) (f : ∀ i, Fin (M i) → ℝ) (T : ℝ) :
    IsTransformedFeasible net ⟨d, x, tau, f, p, T⟩ ↔
      IsSubproblemTauFTFeasible net d x p tau f T := by
  refine ⟨fun h ↦ ⟨h.offload_latency, h.time_zero_guard, h.cloud_zero_guard, h.sum_f_le,
      fun i ↦ ?_, fun i j hsr0 ↦ ?_, h.f_nonneg, (maxLocalLatency_le_iff net d T).mpr
        ⟨T_nonneg_of_transformedFeasible hnet hM h, h.local_latency⟩⟩, fun h ↦ ?_⟩
  · rw [minGroupTau_le_iff]; refine ⟨h.tau_nonneg i, fun j ↦ ?_⟩
    rcases lt_or_ge 0 (tailSumRate net p i j) with hr | hr
    · exact (div_le_iff₀ hr).mpr (h.tail_rate_ge i j)
    · rw [le_antisymm hr (tailSumRate_nonneg hnet hp0 i j), div_zero]; exact h.tau_nonneg i
  · have htr := h.tail_rate_ge i j; rw [hsr0, mul_zero] at htr
    exact le_antisymm htr (by rw [tailData_apply]; exact sum_nonneg fun l _ ↦ hd0 i l)
  · have htau := fun i ↦ le_trans (minGroupTau_nonneg net d p i) (h.tau_ge i)
    refine ⟨((maxLocalLatency_le_iff net d T).mp h.T_ge).2, h.offload_latency, h.time_zero_guard,
      h.cloud_zero_guard, fun i j ↦ ?_, hsumx, h.sum_f_le, hp0, hpmax, hd0, hdmax, hx, htau,
      h.f_nonneg⟩
    rcases lt_or_ge 0 (tailData d i j) with htd | htd
    · have hr : 0 < tailSumRate net p i j := (tailSumRate_nonneg hnet hp0 i j).lt_of_ne'
        fun h0 ↦ htd.ne' (h.rate_zero_guard i j h0)
      exact (div_le_iff₀ hr).mp (((minGroupTau_le_iff net d p i _).mp (h.tau_ge i)).2 j)
    · rw [le_antisymm htd (by rw [tailData_apply]; exact sum_nonneg fun l _ ↦ hd0 i l)]
      exact mul_nonneg (htau i) (tailSumRate_nonneg hnet hp0 i j)
private theorem localTime_le_iff_minOffloadData_le {net : MECNetwork N M} (hnet : net.IsValid)
    (d : ∀ i, Fin (M i) → ℝ) (T : ℝ) (i : Fin N) (j : Fin (M i)) :
    localTime net d i j ≤ T ∧ 0 ≤ d i j ↔ minOffloadData net T i j ≤ d i j := by
  rw [localTime_apply, minOffloadData_apply, max_le_iff, div_le_iff₀ (hnet.localCap_pos i j),
    div_le_iff₀ (hnet.cyclesPerBit_pos i j)]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by nlinarith, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨by nlinarith, h2⟩⟩
/-- Slice equivalence between `IsTransformedFeasible` and `IsSubproblemDXPFeasible`. -/
theorem isTransformedFeasible_iff_subproblemDXP {net : MECNetwork N M} (hnet : net.IsValid)
    {tau : Fin N → ℝ} {f : ∀ i, Fin (M i) → ℝ} {T : ℝ} (htau : ∀ i, 0 ≤ tau i)
    (hf : ∀ i j, 0 ≤ f i j) (hsumf : ∑ i, ∑ j, f i j ≤ net.cloudCap)
    (d : ∀ i, Fin (M i) → ℝ) (x : Fin N → ℝ) (p : ∀ i, Fin (M i) → ℝ) :
    IsTransformedFeasible net ⟨d, x, tau, f, p, T⟩ ↔ IsSubproblemDXPFeasible net tau f T d x p :=
  ⟨fun h ↦ ⟨h.offload_latency, h.time_zero_guard, h.cloud_zero_guard, h.tail_rate_ge, h.sum_x,
      h.p_nonneg, h.p_le_max, fun i j ↦ (localTime_le_iff_minOffloadData_le hnet d T
        i j).mp ⟨h.local_latency i j, h.d_nonneg i j⟩, h.d_le_input, h.x_nonneg⟩,
   fun h ↦ ⟨fun i j ↦ ((localTime_le_iff_minOffloadData_le hnet d T i j).mpr
      (h.d_ge_min i j)).1, h.offload_latency, h.time_zero_guard, h.cloud_zero_guard, h.tail_rate_ge,
      h.sum_x, hsumf, h.p_nonneg, h.p_le_max, fun i j ↦
        ((localTime_le_iff_minOffloadData_le hnet d T i j).mpr (h.d_ge_min i j)).2,
      h.d_le_input, h.x_nonneg, htau, hf⟩⟩
/-- Identity relating `transformedObjective` and `subproblemTauFTObjective` at fixed `d`. -/
theorem transformedObjective_eq_subproblemTauFT (net : MECNetwork N M) (pt : TransformedPoint N M) :
    transformedObjective net pt = subproblemTauFTObjective net pt.p pt.tau pt.T +
      (1 - net.omega) * ∑ i, ∑ j, localEnergy net pt.d i j := by
  rw [transformedObjective_def, subproblemTauFTObjective_def]; simp only [sum_add_distrib]; ring
/-- Identity relating `transformedObjective` and `subproblemDXPObjective` at fixed `T`. -/
theorem transformedObjective_eq_subproblemDXP (net : MECNetwork N M) (pt : TransformedPoint N M) :
    transformedObjective net pt =
      net.omega * pt.T + (1 - net.omega) * subproblemDXPObjective net pt.tau pt.d pt.p := by
  rw [transformedObjective_def, subproblemDXPObjective_def]
/-- Total edge cloud CPU demand `∑_i ∑_j C_{ij} d_{ij} x_i / (T x_i - T_i)` as a function of `T`. -/
noncomputable def cloudAllocSum (net : MECNetwork N M) (d : ∀ i, Fin (M i) → ℝ) (x : Fin N → ℝ)
    (p : ∀ i, Fin (M i) → ℝ) (T : ℝ) : ℝ :=
  ∑ i, ∑ j, net.cyclesPerBit i j * d i j * x i / (T * x i - minGroupTau net d p i)
theorem cloudAllocSum_def (net : MECNetwork N M) (d : ∀ i, Fin (M i) → ℝ) (x : Fin N → ℝ)
    (p : ∀ i, Fin (M i) → ℝ) : cloudAllocSum net d x p = fun T ↦
      ∑ i, ∑ j, net.cyclesPerBit i j * d i j * x i / (T * x i - minGroupTau net d p i) := by rfl
@[simp, grind =] theorem cloudAllocSum_apply (net : MECNetwork N M) (d : ∀ i, Fin (M i) → ℝ)
    (x : Fin N → ℝ) (p : ∀ i, Fin (M i) → ℝ) (T : ℝ) : cloudAllocSum net d x p T =
      ∑ i, ∑ j, net.cyclesPerBit i j * d i j * x i / (T * x i - minGroupTau net d p i) := by rfl
/-- Threshold `\max_i (T_i / x_i)` (with floor `0`) ensuring `T x_i - T_i > 0`. -/
noncomputable def groupTauThreshold (net : MECNetwork N M) (d : ∀ i, Fin (M i) → ℝ) (x : Fin N → ℝ)
    (p : ∀ i, Fin (M i) → ℝ) : ℝ := univ.fold max 0 (fun i ↦ minGroupTau net d p i / x i)
theorem groupTauThreshold_def (net : MECNetwork N M) (d : ∀ i, Fin (M i) → ℝ) (x : Fin N → ℝ)
    (p : ∀ i, Fin (M i) → ℝ) : groupTauThreshold net d x p =
      univ.fold max 0 (fun i ↦ minGroupTau net d p i / x i) := by rfl
@[simp, grind =] theorem groupTauThreshold_apply (net : MECNetwork N M) (d : ∀ i, Fin (M i) → ℝ)
    (x : Fin N → ℝ) (p : ∀ i, Fin (M i) → ℝ) : groupTauThreshold net d x p =
      univ.fold max 0 (fun i ↦ minGroupTau net d p i / x i) := by rfl
private lemma groupTauThreshold_le_iff (net : MECNetwork N M) (d p : ∀ i, Fin (M i) → ℝ)
    (x : Fin N → ℝ) (c : ℝ) :
    groupTauThreshold net d x p ≤ c ↔ 0 ≤ c ∧ ∀ i, minGroupTau net d p i / x i ≤ c := by
  rw [groupTauThreshold_apply, fold_max_le]; simp only [mem_univ, forall_true_left]
private lemma denom_pos_of_gt_threshold (net : MECNetwork N M) {d p : ∀ i, Fin (M i) → ℝ}
    {x : Fin N → ℝ} {T : ℝ} (hT : groupTauThreshold net d x p < T) {i : Fin N} (hxi : 0 < x i) :
    0 < T * x i - minGroupTau net d p i := by
  linarith [(div_lt_iff₀ hxi).mp (lt_of_le_of_lt (((groupTauThreshold_le_iff net d p x _).mp
    le_rfl).2 i) hT)]
private lemma cloudAllocSum_strictAnti_on {net : MECNetwork N M} (hnet : net.IsValid)
    {d p : ∀ i, Fin (M i) → ℝ} {x : Fin N → ℝ} (hd : ∀ i j, 0 ≤ d i j) (hx : ∀ i, 0 ≤ x i)
    (hxd : ∀ i, x i = 0 → ∀ j, d i j = 0) (hpos : ∃ i j, 0 < d i j) {T₁ T₂ : ℝ}
    (hT₁ : groupTauThreshold net d x p < T₁) (h12 : T₁ < T₂) :
    cloudAllocSum net d x p T₂ < cloudAllocSum net d x p T₁ := by
  rcases hpos with ⟨i₀, j₀, hd₀⟩
  have hxi₀ := lt_of_le_of_ne (hx i₀) fun h ↦ ne_of_gt hd₀ (hxd i₀ h.symm j₀)
  rw [cloudAllocSum_apply, cloudAllocSum_apply]
  refine sum_lt_sum (fun i _ ↦ sum_le_sum fun j _ ↦ ?_) ⟨i₀, mem_univ i₀, ?_⟩
  · rcases eq_or_lt_of_le (hx i) with hxi0 | hxi
    · simp [hxd i hxi0.symm j]
    · exact div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg (hnet.cyclesPerBit_pos i j).le
        (hd i j)) hxi.le) (denom_pos_of_gt_threshold net hT₁ hxi) (by nlinarith)
  · exact sum_lt_sum (fun j _ ↦ div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg
      (hnet.cyclesPerBit_pos i₀ j).le (hd i₀ j)) hxi₀.le)
      (denom_pos_of_gt_threshold net hT₁ hxi₀) (by nlinarith)) ⟨j₀, mem_univ j₀,
      div_lt_div_of_pos_left (mul_pos (mul_pos (hnet.cyclesPerBit_pos i₀ j₀) hd₀) hxi₀)
        (denom_pos_of_gt_threshold net hT₁ hxi₀) (by nlinarith)⟩
private lemma cloudAllocSum_continuousOn (net : MECNetwork N M) {d p : ∀ i, Fin (M i) → ℝ}
    {x : Fin N → ℝ} (hx : ∀ i, 0 ≤ x i) (hxd : ∀ i, x i = 0 → ∀ j, d i j = 0) :
    ContinuousOn (cloudAllocSum net d x p) (Set.Ioi (groupTauThreshold net d x p)) := by
  rw [cloudAllocSum_def]
  refine continuousOn_sum univ _ fun i _ ↦ continuousOn_sum univ _ fun j _ ↦ ?_
  rcases eq_or_lt_of_le (hx i) with hxi0 | hxi
  · rw [show (fun T : ℝ ↦ net.cyclesPerBit i j * d i j * x i / (T * x i - minGroupTau net d p i)) =
      fun _ ↦ 0 from funext fun T ↦ by simp [hxd i hxi0.symm j]]; exact continuousOn_const
  · exact ContinuousOn.div continuousOn_const
      (continuous_id.mul continuous_const |>.sub continuous_const).continuousOn
      fun T hT ↦ ne_of_gt (denom_pos_of_gt_threshold net hT hxi)
/-- Existence and uniqueness of `\tilde T > \max_i (T_i / x_i)` solving `cloudAllocSum = F`. -/
theorem exists_unique_tildeT {net : MECNetwork N M} (hnet : net.IsValid)
    {d p : ∀ i, Fin (M i) → ℝ} {x : Fin N → ℝ} (hd : ∀ i j, 0 ≤ d i j) (hx : ∀ i, 0 ≤ x i)
    (hxd : ∀ i, x i = 0 → ∀ j, d i j = 0) (hrate : ∀ i j, 0 < d i j → 0 < tailSumRate net p i j)
    (hpos : ∃ i j, 0 < d i j) : ∃! tildeT, groupTauThreshold net d x p < tildeT ∧
      cloudAllocSum net d x p tildeT = net.cloudCap := by
  rcases hpos with ⟨i₁, j₁, hd₁⟩
  have hxi₁ := lt_of_le_of_ne (hx i₁) fun h ↦ ne_of_gt hd₁ (hxd i₁ h.symm j₁)
  have htd₁ : 0 < tailData d i₁ j₁ := by
    rw [tailData_apply]; exact sum_pos' (fun l _ ↦ hd i₁ l) ⟨j₁, by simp, hd₁⟩
  have hle_t := ((groupTauThreshold_le_iff net d p x _).mp le_rfl).2
  have hthresh_pos : 0 < groupTauThreshold net d x p := lt_of_lt_of_le
    (div_pos (lt_of_lt_of_le (div_pos htd₁ (hrate i₁ j₁ hd₁))
      (((minGroupTau_le_iff net d p i₁ _).mp le_rfl).2 j₁)) hxi₁) (hle_t i₁)
  have hex_i₀ : ∃ i₀, groupTauThreshold net d x p ≤ minGroupTau net d p i₀ / x i₀ := by
    by_contra! hall
    rcases exists_max_image univ (fun i ↦ minGroupTau net d p i / x i) ⟨i₁, mem_univ i₁⟩
      with ⟨im, _, hmax⟩
    linarith [max_lt hthresh_pos (hall im), (groupTauThreshold_le_iff net d p x _).mpr
      ⟨le_max_left 0 _, fun i ↦ le_trans (hmax i (mem_univ i)) (le_max_right 0 _)⟩]
  rcases hex_i₀ with ⟨i₀, hi₀_ge⟩; have hi₀_eq := le_antisymm (hle_t i₀) hi₀_ge
  have hxi₀ := lt_of_le_of_ne (hx i₀) fun h ↦ by
    rw [← hi₀_eq, h.symm, div_zero] at hthresh_pos; exact lt_irrefl 0 hthresh_pos
  have hTi₀_pos := (div_pos_iff_of_pos_right hxi₀).mp (hi₀_eq.symm ▸ hthresh_pos)
  have hex_l₀ : ∃ l₀, 0 < d i₀ l₀ := by
    by_contra! hall0
    linarith [minGroupTau_eq_zero_of_d_zero net (p := p) fun l ↦ le_antisymm (hall0 l) (hd i₀ l)]
  rcases hex_l₀ with ⟨l₀, hdl₀⟩; let num₀ := net.cyclesPerBit i₀ l₀ * d i₀ l₀
  have hnum₀_pos := mul_pos (hnet.cyclesPerBit_pos i₀ l₀) hdl₀
  let T_low := groupTauThreshold net d x p + num₀ / net.cloudCap
  have hT_low_gt := lt_add_of_pos_right (groupTauThreshold net d x p)
    (div_pos hnum₀_pos hnet.cloudCap_pos)
  let W := ∑ i, ∑ j, net.cyclesPerBit i j * d i j
  have hnum₀_le_W : num₀ ≤ W := le_trans
    (single_le_sum (f := fun j ↦ net.cyclesPerBit i₀ j * d i₀ j)
      (fun j _ ↦ mul_nonneg (hnet.cyclesPerBit_pos i₀ j).le (hd i₀ j)) (mem_univ l₀))
    (single_le_sum (f := fun i ↦ ∑ j, net.cyclesPerBit i j * d i j) (fun i _ ↦ sum_nonneg
      fun j _ ↦ mul_nonneg (hnet.cyclesPerBit_pos i j).le (hd i j)) (mem_univ i₀))
  let δ := (W + 1) / net.cloudCap; let T_high := groupTauThreshold net d x p + δ
  have hlow_le_high : T_low ≤ T_high := add_le_add_right
    (div_le_div_of_nonneg_right (by linarith) hnet.cloudCap_pos.le) _
  have hF_le_low : net.cloudCap ≤ cloudAllocSum net d x p T_low := by
    have hTi₀ := (div_eq_iff (ne_of_gt hxi₀)).mp hi₀_eq
    have hterm_eq : net.cyclesPerBit i₀ l₀ * d i₀ l₀ * x i₀ /
        (T_low * x i₀ - minGroupTau net d p i₀) = net.cloudCap := by
      rw [show T_low * x i₀ - minGroupTau net d p i₀ = (num₀ / net.cloudCap) * x i₀ by
        dsimp [T_low]; linarith]
      change num₀ * x i₀ / ((num₀ / net.cloudCap) * x i₀) = net.cloudCap
      have hc := ne_of_gt hnet.cloudCap_pos; have hn : num₀ ≠ 0 := ne_of_gt hnum₀_pos
      have hx_ne := ne_of_gt hxi₀; field_simp [hc, hn, hx_ne]
    rw [← hterm_eq, cloudAllocSum_apply]
    refine le_trans (single_le_sum (f := fun j ↦ net.cyclesPerBit i₀ j * d i₀ j * x i₀ /
        (T_low * x i₀ - minGroupTau net d p i₀)) (fun j _ ↦ div_nonneg (mul_nonneg (mul_nonneg
        (hnet.cyclesPerBit_pos i₀ j).le (hd i₀ j)) hxi₀.le)
        (denom_pos_of_gt_threshold net hT_low_gt hxi₀).le) (mem_univ l₀))
      (single_le_sum (f := fun i ↦ ∑ j, net.cyclesPerBit i j * d i j * x i /
        (T_low * x i - minGroupTau net d p i)) (fun i _ ↦ sum_nonneg fun j _ ↦ ?_) (mem_univ i₀))
    rcases eq_or_lt_of_le (hx i) with hxi0 | hxi
    · simp [hxd i hxi0.symm j]
    · exact div_nonneg (mul_nonneg (mul_nonneg (hnet.cyclesPerBit_pos i j).le (hd i j)) hxi.le)
        (denom_pos_of_gt_threshold net hT_low_gt hxi).le
  have hhigh_le_F : cloudAllocSum net d x p T_high ≤ net.cloudCap := by
    have hδ_pos : 0 < δ := div_pos (by linarith) hnet.cloudCap_pos
    have hsum_le : cloudAllocSum net d x p T_high ≤ ∑ i, ∑ j, net.cyclesPerBit i j * d i j / δ := by
      rw [cloudAllocSum_apply]; refine sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ ?_
      rcases eq_or_lt_of_le (hx i) with hxi0 | hxi
      · simp [hxd i hxi0.symm j]
      · have hTi_le := (div_le_iff₀ hxi).mp (hle_t i); have hxi_ne := ne_of_gt hxi
        rw [show net.cyclesPerBit i j * d i j / δ =
          net.cyclesPerBit i j * d i j * x i / (δ * x i) by field_simp [hxi_ne]]
        exact div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg (hnet.cyclesPerBit_pos i j).le
          (hd i j)) hxi.le) (mul_pos hδ_pos hxi) (by dsimp [T_high]; linarith)
    have hsum_eq : (∑ i, ∑ j, net.cyclesPerBit i j * d i j / δ) = W / δ := by
      simp only [div_eq_mul_inv, ← sum_mul, W]
    refine le_trans hsum_le (hsum_eq ▸ (div_le_iff₀ hδ_pos).mpr ?_)
    have hc := ne_of_gt hnet.cloudCap_pos; linarith [show δ * net.cloudCap = W + 1 by
      dsimp [δ]; field_simp [hc]]
  rcases intermediate_value_Icc' hlow_le_high ((cloudAllocSum_continuousOn net hx hxd).mono
    fun T hT ↦ lt_of_lt_of_le hT_low_gt hT.1) ⟨hhigh_le_F, hF_le_low⟩ with ⟨tildeT, hmem, hroot⟩
  refine ⟨tildeT, ⟨lt_of_lt_of_le hT_low_gt hmem.1, hroot⟩, fun T' ⟨hT'_gt, hT'_root⟩ ↦ ?_⟩
  rcases lt_trichotomy T' tildeT with hlt | heq | hgt
  · linarith [cloudAllocSum_strictAnti_on hnet hd hx hxd ⟨i₀, l₀, hdl₀⟩ hT'_gt hlt]
  · exact heq
  · linarith [cloudAllocSum_strictAnti_on hnet hd hx hxd ⟨i₀, l₀, hdl₀⟩
      (lt_of_lt_of_le hT_low_gt hmem.1) hgt]
/-- Closed-form optimal group transmission time `τ_i^* = T_i` of the `(τ, f, T)` subproblem. -/
noncomputable def optimalSubproblemTau (net : MECNetwork N M) (d p : ∀ i, Fin (M i) → ℝ) :
    Fin N → ℝ := minGroupTau net d p
theorem optimalSubproblemTau_def (net : MECNetwork N M) (d p : ∀ i, Fin (M i) → ℝ) :
    optimalSubproblemTau net d p = minGroupTau net d p := by rfl
@[simp, grind =] theorem optimalSubproblemTau_apply (net : MECNetwork N M)
    (d p : ∀ i, Fin (M i) → ℝ) (i : Fin N) :
    optimalSubproblemTau net d p i = minGroupTau net d p i := by rfl
/-- Closed-form optimal completion time `T^* = \max\{\bar T, \tilde T\}`. -/
noncomputable def optimalSubproblemT (net : MECNetwork N M) (d : ∀ i, Fin (M i) → ℝ) (tildeT : ℝ) :
    ℝ := max (maxLocalLatency net d) tildeT
theorem optimalSubproblemT_def (net : MECNetwork N M) (d : ∀ i, Fin (M i) → ℝ) (tildeT : ℝ) :
    optimalSubproblemT net d tildeT = max (maxLocalLatency net d) tildeT := by rfl
@[simp, grind =] theorem optimalSubproblemT_apply (net : MECNetwork N M) (d : ∀ i, Fin (M i) → ℝ)
    (tildeT : ℝ) : optimalSubproblemT net d tildeT = max (maxLocalLatency net d) tildeT := by rfl
/-- Closed-form optimal cloud CPU allocation `f_{ij}^* = C_{ij} d_{ij} x_i / (T^* x_i - T_i)`. -/
noncomputable def optimalSubproblemF (net : MECNetwork N M) (d : ∀ i, Fin (M i) → ℝ) (x : Fin N → ℝ)
    (p : ∀ i, Fin (M i) → ℝ) (T_star : ℝ) (i : Fin N) (j : Fin (M i)) : ℝ :=
  net.cyclesPerBit i j * d i j * x i / (T_star * x i - minGroupTau net d p i)
theorem optimalSubproblemF_def (net : MECNetwork N M) (d : ∀ i, Fin (M i) → ℝ) (x : Fin N → ℝ)
    (p : ∀ i, Fin (M i) → ℝ) (T_star : ℝ) : optimalSubproblemF net d x p T_star =
      fun i j ↦ net.cyclesPerBit i j * d i j * x i / (T_star * x i - minGroupTau net d p i) := by
  rfl
@[simp, grind =] theorem optimalSubproblemF_apply (net : MECNetwork N M) (d : ∀ i, Fin (M i) → ℝ)
    (x : Fin N → ℝ) (p : ∀ i, Fin (M i) → ℝ) (T_star : ℝ) (i : Fin N) (j : Fin (M i)) :
    optimalSubproblemF net d x p T_star i j =
      net.cyclesPerBit i j * d i j * x i / (T_star * x i - minGroupTau net d p i) := by rfl
/-- Closed-form global minimizer of the `(τ, f, T)` subproblem when `∃ i j, d_{ij} > 0`. -/
theorem subproblemTauFT_optimal_of_pos_offload {net : MECNetwork N M} (hnet : net.IsValid)
    {d p : ∀ i, Fin (M i) → ℝ} {x : Fin N → ℝ} (hd : ∀ i j, 0 ≤ d i j) (hp : ∀ i j, 0 ≤ p i j)
    (hx : ∀ i, 0 ≤ x i) (hxd : ∀ i, x i = 0 → ∀ j, d i j = 0)
    (hrate : ∀ i j, tailSumRate net p i j = 0 → tailData d i j = 0)
    (hpos : ∃ i j, 0 < d i j) {tildeT : ℝ} (htilde_gt : groupTauThreshold net d x p < tildeT)
    (htilde_eq : cloudAllocSum net d x p tildeT = net.cloudCap) :
    let tau_star := optimalSubproblemTau net d p; let T_star := optimalSubproblemT net d tildeT
    let f_star := optimalSubproblemF net d x p T_star
    IsSubproblemTauFTFeasible net d x p tau_star f_star T_star ∧
      ∀ tau f T, IsSubproblemTauFTFeasible net d x p tau f T →
        subproblemTauFTObjective net p tau_star T_star ≤ subproblemTauFTObjective net p tau T := by
  intro tau_star T_star f_star; have hT_star_ge : tildeT ≤ T_star := le_max_right _ _
  have hT_star_gt := lt_of_lt_of_le htilde_gt hT_star_ge
  have hfeas_star : IsSubproblemTauFTFeasible net d x p tau_star f_star T_star := by
    refine ⟨fun i j ↦ ?_, fun i hxi0 ↦ minGroupTau_eq_zero_of_d_zero net (hxd i hxi0),
      fun i j hf0 ↦ ?_, ?_, fun _ ↦ le_rfl, hrate, fun i j ↦ ?_, le_max_left _ _⟩
    · dsimp [tau_star, optimalSubproblemTau, f_star, optimalSubproblemF]
      rcases eq_or_lt_of_le (hx i) with hxi0 | hxi
      · rw [minGroupTau_eq_zero_of_d_zero net (hxd i hxi0.symm), hxd i hxi0.symm j]
        simp only [zero_div, mul_zero, zero_mul, sub_zero, div_zero, add_zero]
        exact le_trans ((maxLocalLatency_le_iff net d _).mp le_rfl).1 (le_max_left _ _)
      · have hden := denom_pos_of_gt_threshold net hT_star_gt hxi
        rcases eq_or_lt_of_le (hd i j) with hd0 | hdpos
        · rw [← hd0, mul_zero, zero_mul, zero_div, add_zero]
          exact (lt_of_le_of_lt (((groupTauThreshold_le_iff net d p x _).mp le_rfl).2 i)
            hT_star_gt).le
        · have hc_ne := ne_of_gt (hnet.cyclesPerBit_pos i j); have hd_ne := ne_of_gt hdpos
          have hx_ne := ne_of_gt hxi; have hden_ne := ne_of_gt hden
          exact le_of_eq (by field_simp [hc_ne, hd_ne, hx_ne, hden_ne]; ring)
    · rcases eq_or_lt_of_le (hx i) with hxi0 | hxi
      · exact hxd i hxi0.symm j
      · by_contra hdne0; have hdpos := lt_of_le_of_ne (hd i j) (Ne.symm hdne0)
        dsimp [f_star, optimalSubproblemF] at hf0
        linarith [div_pos (mul_pos (mul_pos (hnet.cyclesPerBit_pos i j) hdpos) hxi)
          (denom_pos_of_gt_threshold net hT_star_gt hxi)]
    · change cloudAllocSum net d x p T_star ≤ net.cloudCap; rw [← htilde_eq]
      exact (eq_or_lt_of_le hT_star_ge).elim (fun h ↦ by rw [← h]) fun hlt ↦
        (cloudAllocSum_strictAnti_on hnet hd hx hxd hpos htilde_gt hlt).le
    · rcases eq_or_lt_of_le (hx i) with hxi0 | hxi
      · dsimp [f_star, optimalSubproblemF]; simp [hxd i hxi0.symm j]
      · exact div_nonneg (mul_nonneg (mul_nonneg (hnet.cyclesPerBit_pos i j).le (hd i j)) hxi.le)
          (denom_pos_of_gt_threshold net hT_star_gt hxi).le
  refine ⟨hfeas_star, fun tau f T hfeas ↦ ?_⟩
  have hTgt : groupTauThreshold net d x p < T := by
    rcases hpos with ⟨i₀, j₀, hd₀⟩
    have hxi₀ := lt_of_le_of_ne (hx i₀) fun h ↦ ne_of_gt hd₀ (hxd i₀ h.symm j₀)
    have hf₀ := lt_of_le_of_ne (hfeas.f_nonneg i₀ j₀) fun h ↦
      ne_of_gt hd₀ (hfeas.cloud_zero_guard i₀ j₀ h.symm)
    have hT_pos := lt_of_lt_of_le (add_pos_of_nonneg_of_pos
      (div_nonneg (le_trans (minGroupTau_nonneg net d p i₀) (hfeas.tau_ge i₀)) hxi₀.le)
      (div_pos (mul_pos (hnet.cyclesPerBit_pos i₀ j₀) hd₀) hf₀)) (hfeas.offload_latency i₀ j₀)
    rw [groupTauThreshold_apply, fold_max_lt]; refine ⟨hT_pos, fun i _ ↦ ?_⟩
    rcases eq_or_lt_of_le (hx i) with hxi0 | hxi
    · rw [← hxi0, div_zero]; exact hT_pos
    · rcases le_or_gt (minGroupTau net d p i) 0 with hTi0 | hTi_pos
      · exact lt_of_le_of_lt (div_nonpos_of_nonpos_of_nonneg hTi0 hxi.le) hT_pos
      · have hexj : ∃ j₁, 0 < d i j₁ := by
          by_contra! hall0
          linarith [minGroupTau_eq_zero_of_d_zero net (p := p) fun j ↦
            le_antisymm (hall0 j) (hd i j)]
        rcases hexj with ⟨j₁, hdj₁⟩
        have hfj₁ := lt_of_le_of_ne (hfeas.f_nonneg i j₁) fun h ↦
          ne_of_gt hdj₁ (hfeas.cloud_zero_guard i j₁ h.symm)
        linarith [div_pos (mul_pos (hnet.cyclesPerBit_pos i j₁) hdj₁) hfj₁,
          div_le_div_of_nonneg_right (hfeas.tau_ge i) hxi.le, hfeas.offload_latency i j₁]
  have hT_ge_tilde : tildeT ≤ T := by
    have hsum_le : cloudAllocSum net d x p T ≤ net.cloudCap := by
      refine le_trans ?_ hfeas.sum_f_le; rw [cloudAllocSum_apply]
      refine sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ ?_
      rcases eq_or_lt_of_le (hd i j) with hd0 | hdpos
      · rw [← hd0, mul_zero, zero_mul, zero_div]; exact hfeas.f_nonneg i j
      · have hxi := lt_of_le_of_ne (hx i) fun h ↦ ne_of_gt hdpos (hxd i h.symm j)
        have hfij := lt_of_le_of_ne (hfeas.f_nonneg i j) fun h ↦
          ne_of_gt hdpos (hfeas.cloud_zero_guard i j h.symm)
        have hsub : net.cyclesPerBit i j * d i j / f i j ≤ T - minGroupTau net d p i / x i :=
          le_sub_iff_add_le'.mpr (le_trans (add_le_add (div_le_div_of_nonneg_right (hfeas.tau_ge i)
            hxi.le) le_rfl) (hfeas.offload_latency i j))
        rw [div_le_iff₀ (denom_pos_of_gt_threshold net hTgt hxi), ← div_le_iff₀' hfij]
        have hmul := mul_le_mul_of_nonneg_right hsub hxi.le
        rw [sub_mul, div_mul_cancel₀ _ (ne_of_gt hxi), div_mul_eq_mul_div] at hmul; linarith
    by_contra! hlt; linarith [cloudAllocSum_strictAnti_on hnet hd hx hxd hpos hTgt hlt]
  rw [subproblemTauFTObjective_apply, subproblemTauFTObjective_apply]
  exact add_le_add (mul_le_mul_of_nonneg_left (max_le hfeas.T_ge hT_ge_tilde) hnet.omega_nonneg)
    (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_left (hfeas.tau_ge i) (hp i j)) (sub_nonneg.mpr hnet.omega_le_one))
/-- Zero-offloading boundary case (`d = 0`): `(0, 0, \bar T)` is optimal for the `(τ, f, T)`
subproblem, whereas `cloudAllocSum net d x p T = 0 ≠ F` for every `T : ℝ`. -/
theorem subproblemTauFT_optimal_of_zero_offload {net : MECNetwork N M} (hnet : net.IsValid)
    {d p : ∀ i, Fin (M i) → ℝ} (x : Fin N → ℝ) (hp : ∀ i j, 0 ≤ p i j) (hd0 : ∀ i j, d i j = 0) :
    IsSubproblemTauFTFeasible net d x p (fun _ ↦ 0) (fun _ _ ↦ 0) (maxLocalLatency net d) ∧
      (∀ tau f T, IsSubproblemTauFTFeasible net d x p tau f T →
        subproblemTauFTObjective net p (fun _ ↦ 0) (maxLocalLatency net d) ≤
          subproblemTauFTObjective net p tau T) ∧
      ∀ T, cloudAllocSum net d x p T ≠ net.cloudCap := by
  refine ⟨⟨fun i j ↦ by simp [hd0 i j, ((maxLocalLatency_le_iff net d _).mp le_rfl).1],
      fun _ _ ↦ rfl, fun i j _ ↦ hd0 i j, by simp [hnet.cloudCap_pos.le],
      fun i ↦ by rw [minGroupTau_eq_zero_of_d_zero net (hd0 i)],
      fun i j _ ↦ by simp [tailData_apply, hd0], fun _ _ ↦ le_rfl, le_rfl⟩,
    fun tau f T hfeas ↦ ?_, fun T ↦ by
      rw [cloudAllocSum_apply]; simp [hd0, ne_of_lt hnet.cloudCap_pos]⟩
  rw [subproblemTauFTObjective_apply, subproblemTauFTObjective_apply]
  refine add_le_add (mul_le_mul_of_nonneg_left hfeas.T_ge hnet.omega_nonneg)
    (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ ?_)
      (sub_nonneg.mpr hnet.omega_le_one))
  rw [mul_zero]
  exact mul_nonneg (hp i j) (le_trans (minGroupTau_nonneg net d p i) (hfeas.tau_ge i))
private lemma sum_fin2 (g : Fin 2 → ℝ) : (∑ i, g i) = g 0 + g 1 := by
  have hu : (univ : Finset (Fin 2)) = insert 0 {1} := by
    ext i; simp only [mem_univ, mem_insert, mem_singleton, Fin.ext_iff, Fin.val_zero, Fin.val_one,
      true_iff]; omega
  rw [hu, sum_insert (by decide), sum_singleton]
private noncomputable def highNoiseNet2x2 : MECNetwork 2 (fun _ ↦ 2) :=
  ⟨fun _ _ ↦ 1, fun _ _ ↦ 1, fun _ _ ↦ 1, fun _ _ ↦ 1, 1, 10,
    fun _ j ↦ if j.val = 0 then 2 else 1, 1, fun _ _ ↦ 1, 1 / 2⟩
private lemma highNoiseNet2x2_strictAnti (i : Fin 2) :
    StrictAnti (highNoiseNet2x2.channelGain i) := fun j₁ j₂ hj ↦ by
  have hj₁ : j₁ = 0 := Fin.ext (by omega); have hj₂ : j₂ = 1 := Fin.ext (by omega)
  subst hj₁ hj₂; norm_num [highNoiseNet2x2]
private lemma highNoiseNet2x2_isValid : highNoiseNet2x2.IsValid :=
  ⟨by norm_num [highNoiseNet2x2], by norm_num [highNoiseNet2x2], fun _ _ ↦ by
      norm_num [highNoiseNet2x2], fun _ _ ↦ by norm_num [highNoiseNet2x2],
    by norm_num [highNoiseNet2x2], fun _ _ ↦ by dsimp [highNoiseNet2x2]; split_ifs <;> norm_num,
    fun i ↦ (highNoiseNet2x2_strictAnti i).antitone, fun _ _ ↦ by norm_num [highNoiseNet2x2],
    fun _ _ ↦ by norm_num [highNoiseNet2x2], fun _ _ ↦ by norm_num [highNoiseNet2x2],
    by norm_num [highNoiseNet2x2], by norm_num [highNoiseNet2x2]⟩
private noncomputable def zeroOffloadPt2x2 (T : ℝ) : TransformedPoint 2 (fun _ ↦ 2) :=
  ⟨fun _ _ ↦ 0, fun _ ↦ 1 / 2, fun _ ↦ 0, fun _ _ ↦ 0, fun _ _ ↦ 0, T⟩
private lemma maxLocalLatency_highNoiseNet2x2_zero :
    maxLocalLatency highNoiseNet2x2 (fun _ _ ↦ 0) = 1 := by
  refine le_antisymm ((maxLocalLatency_le_iff highNoiseNet2x2 _ 1).mpr
    ⟨by norm_num, fun _ _ ↦ by norm_num [localTime_apply, highNoiseNet2x2]⟩) ?_
  have h1 : localTime highNoiseNet2x2 (fun _ _ ↦ 0) 0 0 = 1 := by
    norm_num [localTime_apply, highNoiseNet2x2]
  linarith [((maxLocalLatency_le_iff highNoiseNet2x2 (fun _ _ ↦ 0) _).mp le_rfl).2 0 0]
private lemma zeroOffloadPt2x2_feasible {T : ℝ} (hT : 1 ≤ T) :
    IsTransformedFeasible highNoiseNet2x2 (zeroOffloadPt2x2 T) :=
  ⟨fun _ _ ↦ by rw [localTime_apply]; dsimp [highNoiseNet2x2, zeroOffloadPt2x2]; linarith,
    fun _ _ ↦ by dsimp [zeroOffloadPt2x2]; norm_num; linarith, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl,
    fun _ _ ↦ by simp [tailData_apply, zeroOffloadPt2x2], by
      rw [sum_fin2]; norm_num [zeroOffloadPt2x2], by norm_num [highNoiseNet2x2, zeroOffloadPt2x2],
    fun _ _ ↦ le_rfl, fun _ _ ↦ by norm_num [highNoiseNet2x2, zeroOffloadPt2x2], fun _ _ ↦ le_rfl,
    fun _ _ ↦ by norm_num [highNoiseNet2x2, zeroOffloadPt2x2], fun _ ↦ by
      norm_num [zeroOffloadPt2x2], fun _ ↦ le_rfl, fun _ _ ↦ le_rfl⟩
private lemma zeroOffloadPt2x2_global_min {pt : TransformedPoint 2 (fun _ ↦ 2)}
    (hpt : IsTransformedFeasible highNoiseNet2x2 pt) :
    transformedObjective highNoiseNet2x2 (zeroOffloadPt2x2 1) ≤
      transformedObjective highNoiseNet2x2 pt := by
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2⁻¹); rw [Real.log_inv] at h
    linarith
  have hgrp : ∀ i : Fin 2,
      pt.d i 0 + pt.d i 1 ≤ (2 / 5) * (pt.p i 0 * pt.tau i + pt.p i 1 * pt.tau i) := fun i ↦ by
    have hfilt : (univ : Finset (Fin 2)).filter ((0 : Fin 2) ≤ ·) = univ :=
      filter_true_of_mem fun l _ ↦ Nat.zero_le l.val
    have htd : tailData pt.d i 0 = pt.d i 0 + pt.d i 1 := by rw [tailData_apply, hfilt, sum_fin2]
    have hsig : tailSignalPower highNoiseNet2x2 pt.p i 0 = 2 * pt.p i 0 + pt.p i 1 := by
      rw [tailSignalPower_apply, hfilt, sum_fin2]; dsimp [highNoiseNet2x2]; ring
    let u := (2 * pt.p i 0 + pt.p i 1) / 10
    have hu_nn : 0 ≤ u := by dsimp [u]; linarith [hpt.p_nonneg i 0, hpt.p_nonneg i 1]
    have hlog_u : Real.log (1 + u) ≤ u := by
      linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + u)]
    have hlogb_u : Real.logb 2 (1 + u) ≤ 2 * u := by
      rw [Real.logb, div_le_iff₀ (by linarith : (0 : ℝ) < Real.log 2)]; nlinarith
    have htsr : tailSumRate highNoiseNet2x2 pt.p i 0 ≤ 2 * u := by
      rw [tailSumRate_apply, hsig, MECNetwork.noisePower_eq]; dsimp [highNoiseNet2x2]
      simpa [u] using hlogb_u
    have hmul := mul_le_mul_of_nonneg_left htsr (hpt.tau_nonneg i)
    have htr := hpt.tail_rate_ge i 0; rw [htd] at htr
    have hp1 := hpt.p_nonneg i 1; have htau := hpt.tau_nonneg i; dsimp [u] at hmul; nlinarith
  have hT_ge : 1 - pt.d 0 0 ≤ pt.T := by
    have hl := hpt.local_latency 0 0; rw [localTime_apply] at hl; dsimp [highNoiseNet2x2] at hl
    linarith
  rw [transformedObjective_apply, transformedObjective_apply, sum_fin2, sum_fin2, sum_fin2,
    sum_fin2, sum_fin2, sum_fin2]; dsimp [highNoiseNet2x2, zeroOffloadPt2x2]
  linarith [hgrp 0, hgrp 1, hT_ge, hpt.d_nonneg 0 0, hpt.d_nonneg 0 1, hpt.d_nonneg 1 0,
    hpt.d_nonneg 1 1]
/-- Concrete two-group, two-users-per-group `MECNetwork` with strictly positive physical budgets,
`ω ∈ (0, 1)`, and strictly decreasing channel gains per group where pure local computing (`d = 0`)
is globally optimal for `transformedObjective` and optimal for the `(τ, f, T)` subproblem, while
`cloudAllocSum = F` has no root `T : ℝ`. -/
theorem lemma4_zero_offload_counterexample :
    ∃ (net : MECNetwork 2 (fun _ ↦ 2)) (pt : TransformedPoint 2 (fun _ ↦ 2)),
      net.IsValid ∧ (∀ i, StrictAnti (net.channelGain i)) ∧ 0 < net.omega ∧ net.omega < 1 ∧
      (∀ i j, 0 < net.inputBits i j ∧ 0 < net.energyPerCycle i j ∧ 0 < net.maxPower i j) ∧
      IsTransformedFeasible net pt ∧
      (∀ pt', IsTransformedFeasible net pt' →
        transformedObjective net pt ≤ transformedObjective net pt') ∧
      (∀ i j, pt.d i j = 0) ∧
      IsSubproblemTauFTFeasible net pt.d pt.x pt.p (fun _ ↦ 0) (fun _ _ ↦ 0)
        (maxLocalLatency net pt.d) ∧
      (∀ tau f T, IsSubproblemTauFTFeasible net pt.d pt.x pt.p tau f T →
        subproblemTauFTObjective net pt.p (fun _ ↦ 0) (maxLocalLatency net pt.d) ≤
          subproblemTauFTObjective net pt.p tau T) ∧
      ∀ T, cloudAllocSum net pt.d pt.x pt.p T ≠ net.cloudCap := by
  let pt := zeroOffloadPt2x2 1
  have hz := subproblemTauFT_optimal_of_zero_offload highNoiseNet2x2_isValid pt.x
    (fun _ _ ↦ le_rfl) (fun _ _ ↦ rfl : ∀ i j, pt.d i j = 0)
  exact ⟨highNoiseNet2x2, pt, highNoiseNet2x2_isValid, highNoiseNet2x2_strictAnti,
    by norm_num [highNoiseNet2x2], by norm_num [highNoiseNet2x2], fun _ _ ↦
      ⟨by norm_num [highNoiseNet2x2], by norm_num [highNoiseNet2x2], by norm_num [highNoiseNet2x2]⟩,
    zeroOffloadPt2x2_feasible le_rfl, fun _ hpt' ↦ zeroOffloadPt2x2_global_min hpt',
    fun _ _ ↦ rfl, hz.1, hz.2.1, hz.2.2⟩
/-- Equivalence of `0 ≤ d_{ij} ∧ d_{ij} ≤ R_{ij}` and `0 ≤ d_{ij} ∧ d_{ij}^2 ≤ R_{ij}^2`. -/
theorem d_le_input_iff_sq_le_sq {net : MECNetwork N M} (hnet : net.IsValid)
    (d : ∀ i, Fin (M i) → ℝ) (i : Fin N) (j : Fin (M i)) :
    0 ≤ d i j ∧ d i j ≤ net.inputBits i j ↔ 0 ≤ d i j ∧ d i j ^ 2 ≤ net.inputBits i j ^ 2 := by
  have hR := hnet.inputBits_nonneg i j
  exact ⟨fun ⟨hd0, _⟩ ↦ ⟨hd0, by nlinarith⟩, fun ⟨hd0, _⟩ ↦ ⟨hd0, by by_contra! h; nlinarith⟩⟩
/-- Lagrange multipliers `(β, λ, μ, ζ, η, θ, ν, ρ)` of the `(d, x, p)` subproblem. -/
@[ext] structure SubproblemDXPMultipliers (N : ℕ) (M : Fin N → ℕ) where
  /-- Multipliers `β_{ij}` for offloading latency `τ_i / x_i + C_{ij} d_{ij} / f_{ij} ≤ T`. -/
  beta : ∀ i : Fin N, Fin (M i) → ℝ
  /-- Multipliers `λ_{ij}` for SIC tail sum-rate demands `∑_{l ≥ j} d_{il} ≤ τ_i tailSumRate`. -/
  lam : ∀ i : Fin N, Fin (M i) → ℝ
  /-- Multipliers `ζ_{ij}` for transmit power nonnegativity `-p_{ij} ≤ 0`. -/
  zeta : ∀ i : Fin N, Fin (M i) → ℝ
  /-- Multipliers `η_{ij}` for transmit power caps `p_{ij} - P_{ij} ≤ 0`. -/
  eta : ∀ i : Fin N, Fin (M i) → ℝ
  /-- Multipliers `θ_{ij}` for minimal offloaded data bounds `D_{ij} - d_{ij} ≤ 0`. -/
  theta : ∀ i : Fin N, Fin (M i) → ℝ
  /-- Multipliers `ν_{ij}` for quadratic upper data bounds `d_{ij}^2 - R_{ij}^2 ≤ 0`. -/
  nu : ∀ i : Fin N, Fin (M i) → ℝ
  /-- Multiplier `μ` for time-sharing normalization `∑_i x_i - 1 = 0`. -/
  mu : ℝ
  /-- Multipliers `ρ_i` for time-sharing nonnegativity `-x_i ≤ 0`. -/
  rho : Fin N → ℝ
/-- Dual nonnegativity conditions `β, λ, ζ, η, θ, ν, ρ ≥ 0` for the inequality multipliers. -/
structure SubproblemDXPMultipliers.IsNonneg (m : SubproblemDXPMultipliers N M) : Prop where
  /-- Offloading latency multipliers satisfy `0 ≤ β_{ij}`. -/
  beta_nonneg : ∀ i j, 0 ≤ m.beta i j
  /-- Tail sum-rate multipliers satisfy `0 ≤ λ_{ij}`. -/
  lam_nonneg : ∀ i j, 0 ≤ m.lam i j
  /-- Power nonnegativity multipliers satisfy `0 ≤ ζ_{ij}`. -/
  zeta_nonneg : ∀ i j, 0 ≤ m.zeta i j
  /-- Power cap multipliers satisfy `0 ≤ η_{ij}`. -/
  eta_nonneg : ∀ i j, 0 ≤ m.eta i j
  /-- Minimal offloaded data multipliers satisfy `0 ≤ θ_{ij}`. -/
  theta_nonneg : ∀ i j, 0 ≤ m.theta i j
  /-- Quadratic input data cap multipliers satisfy `0 ≤ ν_{ij}`. -/
  nu_nonneg : ∀ i j, 0 ≤ m.nu i j
  /-- Time-sharing nonnegativity multipliers satisfy `0 ≤ ρ_i`. -/
  rho_nonneg : ∀ i, 0 ≤ m.rho i
/-- Lagrangian `\mathcal{L}_1` of the `(d, x, p)` subproblem with `d_{ij}^2 - R_{ij}^2`. -/
noncomputable def subproblemDXPLagrangian (net : MECNetwork N M) (tau : Fin N → ℝ)
    (f : ∀ i, Fin (M i) → ℝ) (T : ℝ) (d : ∀ i, Fin (M i) → ℝ) (x : Fin N → ℝ)
    (p : ∀ i, Fin (M i) → ℝ) (m : SubproblemDXPMultipliers N M) : ℝ :=
  ∑ i, ∑ j, (tau i * p i j - net.cyclesPerBit i j * net.energyPerCycle i j * d i j +
    m.beta i j * (tau i / x i + net.cyclesPerBit i j * d i j / f i j - T) +
    m.lam i j * (tailData d i j - tau i * tailSumRate net p i j) - m.zeta i j * p i j +
    m.eta i j * (p i j - net.maxPower i j) + m.theta i j * (minOffloadData net T i j - d i j) +
    m.nu i j * (d i j ^ 2 - net.inputBits i j ^ 2)) + m.mu * (∑ i, x i - 1) - ∑ i, m.rho i * x i
theorem subproblemDXPLagrangian_def (net : MECNetwork N M) (tau : Fin N → ℝ)
    (f : ∀ i, Fin (M i) → ℝ) (T : ℝ) : subproblemDXPLagrangian net tau f T = fun d x p m ↦
      ∑ i, ∑ j, (tau i * p i j - net.cyclesPerBit i j * net.energyPerCycle i j * d i j +
        m.beta i j * (tau i / x i + net.cyclesPerBit i j * d i j / f i j - T) +
        m.lam i j * (tailData d i j - tau i * tailSumRate net p i j) - m.zeta i j * p i j +
        m.eta i j * (p i j - net.maxPower i j) + m.theta i j * (minOffloadData net T i j - d i j) +
        m.nu i j * (d i j ^ 2 - net.inputBits i j ^ 2)) +
      m.mu * (∑ i, x i - 1) - ∑ i, m.rho i * x i := by rfl
/-- Weak duality inequality for `\mathcal{L}_1` on `IsSubproblemDXPFeasible`. -/
theorem subproblemDXPLagrangian_weak_duality {net : MECNetwork N M} (hnet : net.IsValid)
    {tau : Fin N → ℝ} {f d p : ∀ i, Fin (M i) → ℝ} {T : ℝ} {x : Fin N → ℝ}
    (hfeas : IsSubproblemDXPFeasible net tau f T d x p)
    {m : SubproblemDXPMultipliers N M} (hm : m.IsNonneg) :
    subproblemDXPLagrangian net tau f T d x p m ≤ subproblemDXPObjective net tau d p -
      ∑ i, ∑ j, net.cyclesPerBit i j * net.energyPerCycle i j * net.inputBits i j := by
  dsimp [subproblemDXPLagrangian]
  rw [hfeas.sum_x, sub_self, mul_zero, add_zero, subproblemDXPObjective_apply]
  refine le_trans (sub_le_self _ (sum_nonneg fun i _ ↦
    mul_nonneg (hm.rho_nonneg i) (hfeas.x_nonneg i))) ?_
  rw [← sum_sub_distrib]
  refine sum_le_sum fun i _ ↦ ?_
  rw [← sum_sub_distrib]; refine sum_le_sum fun j _ ↦ ?_
  have hsq := ((d_le_input_iff_sq_le_sq hnet d i j).mp
    ⟨((localTime_le_iff_minOffloadData_le hnet d T i j).mpr (hfeas.d_ge_min i j)).2,
      hfeas.d_le_input i j⟩).2
  linarith [mul_nonpos_of_nonneg_of_nonpos (hm.beta_nonneg i j)
      (sub_nonpos.mpr (hfeas.offload_latency i j)),
    mul_nonpos_of_nonneg_of_nonpos (hm.lam_nonneg i j) (sub_nonpos.mpr (hfeas.tail_rate_ge i j)),
    mul_nonneg (hm.zeta_nonneg i j) (hfeas.p_nonneg i j),
    mul_nonpos_of_nonneg_of_nonpos (hm.eta_nonneg i j) (sub_nonpos.mpr (hfeas.p_le_max i j)),
    mul_nonpos_of_nonneg_of_nonpos (hm.theta_nonneg i j) (sub_nonpos.mpr (hfeas.d_ge_min i j)),
    mul_nonpos_of_nonneg_of_nonpos (hm.nu_nonneg i j) (sub_nonpos.mpr hsq)]
/-- Complementary slackness: if `τ_i > 0`, feasibility forces `x_i > 0` hence `ρ_i = 0`. -/
theorem rho_eq_zero_of_complementary_slackness {net : MECNetwork N M}
    {tau : Fin N → ℝ} {f d p : ∀ i, Fin (M i) → ℝ} {T : ℝ} {x : Fin N → ℝ}
    (hfeas : IsSubproblemDXPFeasible net tau f T d x p) {i : Fin N} (htau : 0 < tau i)
    {rho : ℝ} (hcs : rho * x i = 0) : rho = 0 :=
  (mul_eq_zero.mp hcs).resolve_right fun h0 ↦ ne_of_gt htau (hfeas.time_zero_guard i h0)
/-- Within-group sum-swap identity `∑_j λ_{ij} ∑_{l ≥ j} d_{il} = ∑_j (∑_{l ≤ j} λ_{il}) d_{ij}`. -/
theorem sum_lam_mul_tailData_eq (lam d : ∀ i, Fin (M i) → ℝ) (i : Fin N) :
    (∑ j, lam i j * tailData d i j) = ∑ j, (∑ l ∈ univ.filter (· ≤ j), lam i l) * d i j := by
  calc (∑ j, lam i j * tailData d i j)
    _ = ∑ j, ∑ l, if j ≤ l then lam i j * d i l else 0 :=
        sum_congr rfl fun j _ ↦ by rw [tailData_apply, mul_sum, sum_filter]
    _ = ∑ l, ∑ j, if j ≤ l then lam i j * d i l else 0 := sum_comm
    _ = ∑ l, (∑ j ∈ univ.filter (· ≤ l), lam i j) * d i l :=
        sum_congr rfl fun l _ ↦ by rw [sum_mul, sum_filter]
/-- Linear slope `-C_{ij} Q_{ij} + β_{ij} C_{ij} / f_{ij} + ∑_{l ≤ j} λ_{il} - θ_{ij}` wrt `d`. -/
noncomputable def dLinearSlope (net : MECNetwork N M) (f : ∀ i, Fin (M i) → ℝ)
    (m : SubproblemDXPMultipliers N M) (i : Fin N) (j : Fin (M i)) : ℝ :=
  -net.cyclesPerBit i j * net.energyPerCycle i j + m.beta i j * net.cyclesPerBit i j / f i j +
    (∑ l ∈ univ.filter (· ≤ j), m.lam i l) - m.theta i j
theorem dLinearSlope_def (net : MECNetwork N M) (f : ∀ i, Fin (M i) → ℝ)
    (m : SubproblemDXPMultipliers N M) : dLinearSlope net f m = fun i j ↦
      -net.cyclesPerBit i j * net.energyPerCycle i j + m.beta i j * net.cyclesPerBit i j / f i j +
        (∑ l ∈ univ.filter (· ≤ j), m.lam i l) - m.theta i j := by rfl
@[simp, grind =] theorem dLinearSlope_apply (net : MECNetwork N M) (f : ∀ i, Fin (M i) → ℝ)
    (m : SubproblemDXPMultipliers N M) (i : Fin N) (j : Fin (M i)) : dLinearSlope net f m i j =
      -net.cyclesPerBit i j * net.energyPerCycle i j + m.beta i j * net.cyclesPerBit i j / f i j +
        (∑ l ∈ univ.filter (· ≤ j), m.lam i l) - m.theta i j := by rfl
private lemma sub_add_sub_cancel (s₁ s₂ a b : ℝ) : (s₁ + a - b) - (s₂ + a - b) = s₁ - s₂ := by ring
private lemma lagrangian_d_slice_diff (net : MECNetwork N M) (tau : Fin N → ℝ)
    (f d p : ∀ i, Fin (M i) → ℝ) (T : ℝ) (x : Fin N → ℝ)
    (m : SubproblemDXPMultipliers N M) (i₀ : Fin N) (j₀ : Fin (M i₀)) (u : ℝ) :
    subproblemDXPLagrangian net tau f T
      (Function.update d i₀ (Function.update (d i₀) j₀ u)) x p m -
      subproblemDXPLagrangian net tau f T d x p m =
      dLinearSlope net f m i₀ j₀ * (u - d i₀ j₀) + m.nu i₀ j₀ * (u ^ 2 - d i₀ j₀ ^ 2) := by
  set d' := Function.update d i₀ (Function.update (d i₀) j₀ u)
  rw [subproblemDXPLagrangian, subproblemDXPLagrangian, sub_add_sub_cancel, ← sum_sub_distrib,
    sum_eq_single i₀ (fun i _ hi ↦ by simp only [d', tailData_apply, Function.update_of_ne hi,
      sub_self]) (fun h ↦ absurd (mem_univ i₀) h), ← sum_sub_distrib]
  have hterm : ∀ j, (tau i₀ * p i₀ j - net.cyclesPerBit i₀ j * net.energyPerCycle i₀ j * d' i₀ j +
      m.beta i₀ j * (tau i₀ / x i₀ + net.cyclesPerBit i₀ j * d' i₀ j / f i₀ j - T) +
      m.lam i₀ j * (tailData d' i₀ j - tau i₀ * tailSumRate net p i₀ j) - m.zeta i₀ j * p i₀ j +
      m.eta i₀ j * (p i₀ j - net.maxPower i₀ j) + m.theta i₀ j * (minOffloadData net T i₀ j -
        d' i₀ j) + m.nu i₀ j * (d' i₀ j ^ 2 - net.inputBits i₀ j ^ 2)) -
      (tau i₀ * p i₀ j - net.cyclesPerBit i₀ j * net.energyPerCycle i₀ j * d i₀ j +
      m.beta i₀ j * (tau i₀ / x i₀ + net.cyclesPerBit i₀ j * d i₀ j / f i₀ j - T) +
      m.lam i₀ j * (tailData d i₀ j - tau i₀ * tailSumRate net p i₀ j) - m.zeta i₀ j * p i₀ j +
      m.eta i₀ j * (p i₀ j - net.maxPower i₀ j) + m.theta i₀ j * (minOffloadData net T i₀ j -
        d i₀ j) + m.nu i₀ j * (d i₀ j ^ 2 - net.inputBits i₀ j ^ 2)) =
      (m.lam i₀ j * tailData d' i₀ j - m.lam i₀ j * tailData d i₀ j) +
      ((-net.cyclesPerBit i₀ j * net.energyPerCycle i₀ j +
        m.beta i₀ j * net.cyclesPerBit i₀ j / f i₀ j - m.theta i₀ j) * (d' i₀ j - d i₀ j) +
        m.nu i₀ j * (d' i₀ j ^ 2 - d i₀ j ^ 2)) := fun _ ↦ by ring
  rw [sum_congr rfl fun j _ ↦ hterm j, sum_add_distrib, sum_sub_distrib,
    sum_lam_mul_tailData_eq m.lam d' i₀, sum_lam_mul_tailData_eq m.lam d i₀,
    ← sum_sub_distrib, ← sum_add_distrib,
    sum_eq_single j₀ (fun j _ hj ↦ by simp [d', hj]) (fun h ↦ absurd (mem_univ j₀) h)]
  simp only [d', Function.update_self, dLinearSlope_apply]; ring
/-- Partial derivative `\partial \mathcal{L}_1 / \partial d_{ij}` of the Lagrangian. -/
theorem hasDerivAt_subproblemDXPLagrangian_d (net : MECNetwork N M) (tau : Fin N → ℝ)
    (f : ∀ i, Fin (M i) → ℝ) (T : ℝ) (d : ∀ i, Fin (M i) → ℝ) (x : Fin N → ℝ)
    (p : ∀ i, Fin (M i) → ℝ) (m : SubproblemDXPMultipliers N M) (i₀ : Fin N) (j₀ : Fin (M i₀)) :
    HasDerivAt (fun u ↦ subproblemDXPLagrangian net tau f T
      (Function.update d i₀ (Function.update (d i₀) j₀ u)) x p m)
      (dLinearSlope net f m i₀ j₀ + 2 * m.nu i₀ j₀ * d i₀ j₀) (d i₀ j₀) := by
  rw [show (fun u ↦ subproblemDXPLagrangian net tau f T
      (Function.update d i₀ (Function.update (d i₀) j₀ u)) x p m) = fun u ↦
      subproblemDXPLagrangian net tau f T d x p m + dLinearSlope net f m i₀ j₀ * (u - d i₀ j₀) +
        m.nu i₀ j₀ * (u ^ 2 - d i₀ j₀ ^ 2) from
    funext fun u ↦ by linarith [lagrangian_d_slice_diff net tau f d p T x m i₀ j₀ u]]
  have hd2 : HasDerivAt (fun u : ℝ ↦ u ^ 2 - d i₀ j₀ ^ 2) (2 * d i₀ j₀) (d i₀ j₀) := by
    simpa using (hasDerivAt_pow 2 (d i₀ j₀)).sub_const (d i₀ j₀ ^ 2)
  convert ((hasDerivAt_const (d i₀ j₀) (subproblemDXPLagrangian net tau f T d x p m)).add
    (((hasDerivAt_id (d i₀ j₀)).sub_const (d i₀ j₀)).const_mul
      (dLinearSlope net f m i₀ j₀))).add (hd2.const_mul (m.nu i₀ j₀)) using 1
  · ext u; simp only [Pi.add_apply, id_eq]
  · ring
private lemma lagrangian_x_slice_diff (net : MECNetwork N M) (tau : Fin N → ℝ)
    (f d p : ∀ i, Fin (M i) → ℝ) (T : ℝ) (x : Fin N → ℝ)
    (m : SubproblemDXPMultipliers N M) (i₀ : Fin N) (u : ℝ) :
    subproblemDXPLagrangian net tau f T d (Function.update x i₀ u) p m -
      subproblemDXPLagrangian net tau f T d x p m =
      (∑ j, m.beta i₀ j * tau i₀) * (u⁻¹ - (x i₀)⁻¹) + (m.mu - m.rho i₀) * (u - x i₀) := by
  have hsplit (s₁ s₂ sx₁ sx₂ r₁ r₂ : ℝ) :
      (s₁ + m.mu * (sx₁ - 1) - r₁) - (s₂ + m.mu * (sx₂ - 1) - r₂) =
        (s₁ - s₂) + m.mu * (sx₁ - sx₂) - (r₁ - r₂) := by ring
  have hs : (∑ i, Function.update x i₀ u i) - (∑ i, x i) = u - x i₀ :=
    sum_update_vec_eq (fun _ v ↦ v) x i₀ u
  have hrho : (∑ i, m.rho i * Function.update x i₀ u i) - (∑ i, m.rho i * x i) =
      m.rho i₀ * (u - x i₀) := by
    rw [sum_update_vec_eq (fun i v ↦ m.rho i * v) x i₀ u]; ring
  rw [subproblemDXPLagrangian, subproblemDXPLagrangian, hsplit, hs, hrho, ← sum_sub_distrib,
    sum_eq_single i₀ (fun i _ hi ↦ by simp [hi]) (fun h ↦ absurd (mem_univ i₀) h),
    ← sum_sub_distrib, sum_mul]
  have hsum : ∀ j ∈ (univ : Finset (Fin (M i₀))), (tau i₀ * p i₀ j -
      net.cyclesPerBit i₀ j * net.energyPerCycle i₀ j * d i₀ j +
      m.beta i₀ j * (tau i₀ / Function.update x i₀ u i₀ +
        net.cyclesPerBit i₀ j * d i₀ j / f i₀ j - T) +
      m.lam i₀ j * (tailData d i₀ j - tau i₀ * tailSumRate net p i₀ j) - m.zeta i₀ j * p i₀ j +
      m.eta i₀ j * (p i₀ j - net.maxPower i₀ j) + m.theta i₀ j * (minOffloadData net T i₀ j -
        d i₀ j) + m.nu i₀ j * (d i₀ j ^ 2 - net.inputBits i₀ j ^ 2)) -
      (tau i₀ * p i₀ j - net.cyclesPerBit i₀ j * net.energyPerCycle i₀ j * d i₀ j +
      m.beta i₀ j * (tau i₀ / x i₀ + net.cyclesPerBit i₀ j * d i₀ j / f i₀ j - T) +
      m.lam i₀ j * (tailData d i₀ j - tau i₀ * tailSumRate net p i₀ j) - m.zeta i₀ j * p i₀ j +
      m.eta i₀ j * (p i₀ j - net.maxPower i₀ j) + m.theta i₀ j * (minOffloadData net T i₀ j -
        d i₀ j) + m.nu i₀ j * (d i₀ j ^ 2 - net.inputBits i₀ j ^ 2)) =
      m.beta i₀ j * tau i₀ * (u⁻¹ - (x i₀)⁻¹) := fun j _ ↦ by
    simp only [Function.update_self, div_eq_mul_inv]; ring
  rw [sum_congr rfl hsum]; ring
/-- Partial derivative `\partial \mathcal{L}_1 / \partial x_i` for `x_i ≠ 0`. -/
theorem hasDerivAt_subproblemDXPLagrangian_x (net : MECNetwork N M) (tau : Fin N → ℝ)
    (f : ∀ i, Fin (M i) → ℝ) (T : ℝ) (d : ∀ i, Fin (M i) → ℝ) (x : Fin N → ℝ)
    (p : ∀ i, Fin (M i) → ℝ) (m : SubproblemDXPMultipliers N M) (i₀ : Fin N) (hx₀ : x i₀ ≠ 0) :
    HasDerivAt (fun u ↦ subproblemDXPLagrangian net tau f T d (Function.update x i₀ u) p m)
      (-(∑ j, m.beta i₀ j * tau i₀) / x i₀ ^ 2 + m.mu - m.rho i₀) (x i₀) := by
  rw [show (fun u ↦ subproblemDXPLagrangian net tau f T d (Function.update x i₀ u) p m) = fun u ↦
      subproblemDXPLagrangian net tau f T d x p m + (∑ j, m.beta i₀ j * tau i₀) * (u⁻¹ - (x i₀)⁻¹) +
        (m.mu - m.rho i₀) * (u - x i₀) from
    funext fun u ↦ by linarith [lagrangian_x_slice_diff net tau f d p T x m i₀ u]]
  convert ((hasDerivAt_const (x i₀) (subproblemDXPLagrangian net tau f T d x p m)).add
    (((hasDerivAt_inv hx₀).sub_const (x i₀)⁻¹).const_mul (∑ j, m.beta i₀ j * tau i₀))).add
    (((hasDerivAt_id (x i₀)).sub_const (x i₀)).const_mul (m.mu - m.rho i₀)) using 1
  · ext u; simp only [Pi.add_apply, id_eq]
  · rw [div_eq_mul_inv]; ring
/-- Partial derivative `\partial \mathcal{L}_1 / \partial p_{ij}` of the Lagrangian. -/
theorem hasDerivAt_subproblemDXPLagrangian_p {net : MECNetwork N M} (hnet : net.IsValid)
    (tau : Fin N → ℝ) (f : ∀ i, Fin (M i) → ℝ) (T : ℝ) (d : ∀ i, Fin (M i) → ℝ)
    (x : Fin N → ℝ) {p : ∀ i, Fin (M i) → ℝ} (hp : ∀ i j, 0 ≤ p i j)
    (m : SubproblemDXPMultipliers N M) (i₀ : Fin N) (j₀ : Fin (M i₀)) :
    HasDerivAt (fun u ↦ subproblemDXPLagrangian net tau f T d x
      (Function.update p i₀ (Function.update (p i₀) j₀ u)) m)
      (tau i₀ - ∑ l ∈ univ.filter (· ≤ j₀),
        (net.bandwidth * tau i₀ * m.lam i₀ l * net.channelGain i₀ j₀) /
          (Real.log 2 * (net.noisePower + tailSignalPower net p i₀ l)) -
        m.zeta i₀ j₀ + m.eta i₀ j₀) (p i₀ j₀) := by
  let p' : ℝ → ∀ i, Fin (M i) → ℝ := fun u ↦ Function.update p i₀ (Function.update (p i₀) j₀ u)
  let c₀ := subproblemDXPLagrangian net tau f T d x p m + ∑ l ∈ univ.filter (· ≤ j₀),
    m.lam i₀ l * tau i₀ * net.bandwidth *
      Real.logb 2 (1 + tailSignalPower net p i₀ l / net.noisePower)
  have hfn : (fun u ↦ subproblemDXPLagrangian net tau f T d x (p' u) m) = fun u ↦
      c₀ + (tau i₀ - m.zeta i₀ j₀ + m.eta i₀ j₀) * (u - p i₀ j₀) -
        ∑ l ∈ univ.filter (· ≤ j₀), m.lam i₀ l * tau i₀ * net.bandwidth * Real.logb 2
          (1 + (tailSignalPower net p i₀ l + (u - p i₀ j₀) * net.channelGain i₀ j₀) /
            net.noisePower) := by
    ext u; rw [← sub_eq_zero]
    have hdiff : subproblemDXPLagrangian net tau f T d x (p' u) m -
        subproblemDXPLagrangian net tau f T d x p m =
        (tau i₀ - m.zeta i₀ j₀ + m.eta i₀ j₀) * (u - p i₀ j₀) +
        ∑ l ∈ univ.filter (· ≤ j₀), (m.lam i₀ l * tau i₀ * net.bandwidth *
          Real.logb 2 (1 + tailSignalPower net p i₀ l / net.noisePower) -
        m.lam i₀ l * tau i₀ * net.bandwidth * Real.logb 2
          (1 + (tailSignalPower net p i₀ l + (u - p i₀ j₀) * net.channelGain i₀ j₀) /
            net.noisePower)) := by
      rw [subproblemDXPLagrangian, subproblemDXPLagrangian, sub_add_sub_cancel, ← sum_sub_distrib,
        sum_eq_single i₀ (fun i _ hi ↦ by simp [p', tailSumRate_apply, tailSignalPower_apply, hi])
          (fun h ↦ absurd (mem_univ i₀) h), ← sum_sub_distrib]
      have hlin_i₀ : (∑ j, ((tau i₀ * p' u i₀ j - m.zeta i₀ j * p' u i₀ j +
          m.eta i₀ j * (p' u i₀ j - net.maxPower i₀ j)) - (tau i₀ * p i₀ j -
          m.zeta i₀ j * p i₀ j + m.eta i₀ j * (p i₀ j - net.maxPower i₀ j)))) =
          (tau i₀ - m.zeta i₀ j₀ + m.eta i₀ j₀) * (u - p i₀ j₀) := by
        rw [sum_eq_single j₀ (fun j _ hj ↦ by simp [p', hj]) (fun h ↦ absurd (mem_univ j₀) h)]
        simp only [p', Function.update_self]; ring
      have hlam_i₀ : (∑ l, (m.lam i₀ l * (tailData d i₀ l - tau i₀ * tailSumRate net (p' u) i₀ l) -
          m.lam i₀ l * (tailData d i₀ l - tau i₀ * tailSumRate net p i₀ l))) =
          ∑ l ∈ univ.filter (· ≤ j₀), (m.lam i₀ l * tau i₀ * net.bandwidth *
            Real.logb 2 (1 + tailSignalPower net p i₀ l / net.noisePower) -
          m.lam i₀ l * tau i₀ * net.bandwidth * Real.logb 2 (1 + (tailSignalPower net p i₀ l +
            (u - p i₀ j₀) * net.channelGain i₀ j₀) / net.noisePower)) := by
        rw [sum_filter]; refine sum_congr rfl fun l _ ↦ ?_
        by_cases hlj : l ≤ j₀
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlj h]
          have hsig : tailSignalPower net (p' u) i₀ l - tailSignalPower net p i₀ l =
              (u - p i₀ j₀) * net.channelGain i₀ j₀ := by
            simp only [tailSignalPower_apply, p', Function.update_self, ← sum_sub_distrib]
            rw [sum_eq_single j₀ (fun k _ hk ↦ by simp [hk])
              (fun hnot ↦ absurd (mem_filter.mpr ⟨mem_univ j₀, hlj⟩) hnot)]
            simp only [Function.update_self]; ring
          rw [tailSumRate_apply, tailSumRate_apply, show tailSignalPower net (p' u) i₀ l =
            tailSignalPower net p i₀ l + (u - p i₀ j₀) * net.channelGain i₀ j₀ by linarith]; ring
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlj]
          have hsig : tailSignalPower net (p' u) i₀ l = tailSignalPower net p i₀ l := by
            simp only [tailSignalPower_apply, p', Function.update_self]
            exact sum_congr rfl fun k hk ↦ by
              simp [show k ≠ j₀ from fun heq ↦ hlj (heq ▸ (mem_filter.mp hk).2)]
          rw [tailSumRate_apply, tailSumRate_apply, hsig]; ring
      rw [← hlin_i₀, ← hlam_i₀, ← sum_add_distrib]; congr 1 with j; ring
    rw [sum_sub_distrib] at hdiff; dsimp [c₀]; linarith
  rw [hfn]
  have hsum_deriv : HasDerivAt (fun u : ℝ ↦ ∑ l ∈ univ.filter (· ≤ j₀),
      m.lam i₀ l * tau i₀ * net.bandwidth * Real.logb 2 (1 + (tailSignalPower net p i₀ l +
        (u - p i₀ j₀) * net.channelGain i₀ j₀) / net.noisePower))
      (∑ l ∈ univ.filter (· ≤ j₀),
        (net.bandwidth * tau i₀ * m.lam i₀ l * net.channelGain i₀ j₀) /
          (Real.log 2 * (net.noisePower + tailSignalPower net p i₀ l))) (p i₀ j₀) := by
    refine HasDerivAt.fun_sum fun l _ ↦ ?_; simp only [Real.logb]
    have harg : HasDerivAt (fun u : ℝ ↦ 1 + (tailSignalPower net p i₀ l +
        (u - p i₀ j₀) * net.channelGain i₀ j₀) / net.noisePower)
        (net.channelGain i₀ j₀ / net.noisePower) (p i₀ j₀) := by
      simpa using (((hasDerivAt_id (p i₀ j₀)).sub_const (p i₀ j₀)).mul_const
        (net.channelGain i₀ j₀) |>.const_add (tailSignalPower net p i₀ l) |>.div_const
        net.noisePower |>.const_add 1)
    have hval_pos : 0 < 1 + (tailSignalPower net p i₀ l +
        (p i₀ j₀ - p i₀ j₀) * net.channelGain i₀ j₀) / net.noisePower := by
      simp only [sub_self, zero_mul, add_zero]
      linarith [div_nonneg (tailSignalPower_nonneg hnet hp i₀ l) hnet.noisePower_pos.le]
    have hlog := (harg.log (ne_of_gt hval_pos)).div_const (Real.log 2)
    convert hlog.const_mul (m.lam i₀ l * tau i₀ * net.bandwidth) using 1
    simp only [sub_self, zero_mul, add_zero]; have hnp_ne := ne_of_gt hnet.noisePower_pos
    have hlog2_ne : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
    have hsig_ne : net.noisePower + tailSignalPower net p i₀ l ≠ 0 :=
      ne_of_gt (add_pos_of_pos_of_nonneg hnet.noisePower_pos (tailSignalPower_nonneg hnet hp i₀ l))
    field_simp [hnp_ne, hlog2_ne, hsig_ne]
  have hlin : HasDerivAt (fun u : ℝ ↦ c₀ + (tau i₀ - m.zeta i₀ j₀ + m.eta i₀ j₀) * (u - p i₀ j₀))
      (tau i₀ - m.zeta i₀ j₀ + m.eta i₀ j₀) (p i₀ j₀) := by
    simpa using (((hasDerivAt_id (p i₀ j₀)).sub_const (p i₀ j₀)).const_mul
      (tau i₀ - m.zeta i₀ j₀ + m.eta i₀ j₀)).const_add c₀
  convert hlin.sub hsum_deriv using 1; ring
/-- Recursive Karush-Kuhn-Tucker identity for `net.noisePower + tailSignalPower net p i j`: when
`0 < τ_i`, `m.zeta i = 0`, `m.eta i = 0`, and the `p_{ij}` stationarity equations hold in group `i`,
the cumulative sum of `(B λ_{il}) / ((\ln 2)(σ² B + ∑_{k ≥ l} p_{ik} h_{ik}))` up to `j` equals
`1 / h_{ij}`, isolating the `j = 0` term and each `0 < j` term by first differences. -/
theorem kkt_power_tailSignal_eq {net : MECNetwork N M} (hnet : net.IsValid)
    {tau : Fin N → ℝ} {p : ∀ i, Fin (M i) → ℝ} {m : SubproblemDXPMultipliers N M}
    {i : Fin N} (htau : 0 < tau i) (hzeta : m.zeta i = 0) (heta : m.eta i = 0)
    (hkkt : ∀ j, tau i - ∑ l ∈ univ.filter (· ≤ j),
      (net.bandwidth * tau i * m.lam i l * net.channelGain i j) /
        (Real.log 2 * (net.noisePower + tailSignalPower net p i l)) -
      m.zeta i j + m.eta i j = 0) :
    (∀ j, ∑ l ∈ univ.filter (· ≤ j), (net.bandwidth * m.lam i l) /
        (Real.log 2 * (net.noisePower + tailSignalPower net p i l)) = 1 / net.channelGain i j) ∧
    (∀ h0 : 0 < M i, (net.bandwidth * m.lam i ⟨0, h0⟩) /
        (Real.log 2 * (net.noisePower + tailSignalPower net p i ⟨0, h0⟩)) =
      1 / net.channelGain i ⟨0, h0⟩) ∧
    ∀ (j : Fin (M i)) (hj : 0 < j.val), (net.bandwidth * m.lam i j) /
        (Real.log 2 * (net.noisePower + tailSignalPower net p i j)) =
      1 / net.channelGain i j - 1 / net.channelGain i ⟨j.val - 1, by omega⟩ := by
  let term : Fin (M i) → ℝ := fun l ↦
    (net.bandwidth * m.lam i l) / (Real.log 2 * (net.noisePower + tailSignalPower net p i l))
  have hsum : ∀ j, ∑ l ∈ univ.filter (· ≤ j), term l = 1 / net.channelGain i j := fun j ↦ by
    have hj_eq := hkkt j
    rw [congr_fun hzeta j, congr_fun heta j, Pi.zero_apply, sub_zero, add_zero] at hj_eq
    have hfac : (∑ l ∈ univ.filter (· ≤ j),
        (net.bandwidth * tau i * m.lam i l * net.channelGain i j) /
          (Real.log 2 * (net.noisePower + tailSignalPower net p i l))) =
        (tau i * net.channelGain i j) * ∑ l ∈ univ.filter (· ≤ j), term l := by
      rw [mul_sum]; refine sum_congr rfl fun l _ ↦ ?_; dsimp [term]; ring
    rw [hfac] at hj_eq; rw [eq_div_iff (ne_of_gt (hnet.channelGain_pos i j))]
    exact mul_left_cancel₀ (ne_of_gt htau) (by linarith)
  refine ⟨hsum, fun h0 ↦ ?_, fun j hj ↦ ?_⟩
  · have hfilt0 : univ.filter (· ≤ (⟨0, h0⟩ : Fin (M i))) = {⟨0, h0⟩} := by
      ext l; simp only [mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff, Fin.le_def]
      omega
    have hs0 := hsum ⟨0, h0⟩; rwa [hfilt0, sum_singleton] at hs0
  · let j' : Fin (M i) := ⟨j.val - 1, by omega⟩
    have hfiltj : univ.filter (· ≤ j) = insert j (univ.filter (· ≤ j')) := by
      ext l; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff, Fin.le_def, j']
      omega
    have hj_nmem : j ∉ univ.filter (· ≤ j') := by
      simp only [mem_filter, mem_univ, true_and, Fin.le_def, j']; omega
    have hsj := hsum j; rw [hfiltj, sum_insert hj_nmem, hsum j'] at hsj
    dsimp [term] at hsj; linarith
/-- Closed-form primal `d_{ij}` update when `ν_{ij} > 0`. -/
noncomputable def dUpdatePos (net : MECNetwork N M) (f : ∀ i, Fin (M i) → ℝ)
    (m : SubproblemDXPMultipliers N M) (i : Fin N) (j : Fin (M i)) : ℝ :=
  (f i j * net.cyclesPerBit i j * net.energyPerCycle i j - m.beta i j * net.cyclesPerBit i j -
      f i j * (∑ l ∈ univ.filter (· ≤ j), m.lam i l) + f i j * m.theta i j) / (2 * f i j * m.nu i j)
theorem dUpdatePos_def (net : MECNetwork N M) (f : ∀ i, Fin (M i) → ℝ)
    (m : SubproblemDXPMultipliers N M) : dUpdatePos net f m = fun i j ↦
      (f i j * net.cyclesPerBit i j * net.energyPerCycle i j - m.beta i j * net.cyclesPerBit i j -
          f i j * (∑ l ∈ univ.filter (· ≤ j), m.lam i l) + f i j * m.theta i j) /
        (2 * f i j * m.nu i j) := by rfl
@[simp, grind =] theorem dUpdatePos_apply (net : MECNetwork N M) (f : ∀ i, Fin (M i) → ℝ)
    (m : SubproblemDXPMultipliers N M) (i : Fin N) (j : Fin (M i)) : dUpdatePos net f m i j =
      (f i j * net.cyclesPerBit i j * net.energyPerCycle i j - m.beta i j * net.cyclesPerBit i j -
          f i j * (∑ l ∈ univ.filter (· ≤ j), m.lam i l) + f i j * m.theta i j) /
        (2 * f i j * m.nu i j) := by rfl
/-- `dUpdatePos` globally minimizes the `d_{ij}` Lagrangian slice when `f_{ij} ≠ 0` and
`ν_{ij} > 0`. -/
theorem dUpdatePos_minimizes_lagrangian (net : MECNetwork N M) (tau : Fin N → ℝ)
    {f : ∀ i, Fin (M i) → ℝ} (T : ℝ) (d : ∀ i, Fin (M i) → ℝ) (x : Fin N → ℝ)
    (p : ∀ i, Fin (M i) → ℝ) {m : SubproblemDXPMultipliers N M}
    (i₀ : Fin N) (j₀ : Fin (M i₀)) (hf : f i₀ j₀ ≠ 0) (hnu : 0 < m.nu i₀ j₀) (u : ℝ) :
    subproblemDXPLagrangian net tau f T
        (Function.update d i₀ (Function.update (d i₀) j₀ (dUpdatePos net f m i₀ j₀))) x p m ≤
      subproblemDXPLagrangian net tau f T
        (Function.update d i₀ (Function.update (d i₀) j₀ u)) x p m := by
  let u_star := dUpdatePos net f m i₀ j₀
  have hslope : dLinearSlope net f m i₀ j₀ = -2 * m.nu i₀ j₀ * u_star := by
    dsimp [u_star, dUpdatePos, dLinearSlope]; have hnu_ne := ne_of_gt hnu
    field_simp [hf, hnu_ne]; ring
  have ha := lagrangian_d_slice_diff net tau f d p T x m i₀ j₀ u
  have hb := lagrangian_d_slice_diff net tau f d p T x m i₀ j₀ u_star; rw [hslope] at ha hb
  linarith [mul_nonneg hnu.le (sq_nonneg (u - u_star)),
    show (-2 * m.nu i₀ j₀ * u_star) * (u - d i₀ j₀) + m.nu i₀ j₀ * (u ^ 2 - d i₀ j₀ ^ 2) -
      ((-2 * m.nu i₀ j₀ * u_star) * (u_star - d i₀ j₀) + m.nu i₀ j₀ * (u_star ^ 2 - d i₀ j₀ ^ 2)) =
      m.nu i₀ j₀ * (u - u_star) ^ 2 by ring]
/-- Closed-form primal `d_{ij}` update when `ν_{ij} = 0`. -/
noncomputable def dUpdateZero (net : MECNetwork N M) (f : ∀ i, Fin (M i) → ℝ) (T : ℝ)
    (m : SubproblemDXPMultipliers N M) (i : Fin N) (j : Fin (M i)) : ℝ :=
  if 0 < dLinearSlope net f m i j then minOffloadData net T i j else net.inputBits i j
theorem dUpdateZero_def (net : MECNetwork N M) (f : ∀ i, Fin (M i) → ℝ) (T : ℝ)
    (m : SubproblemDXPMultipliers N M) : dUpdateZero net f T m = fun i j ↦
      if 0 < dLinearSlope net f m i j then minOffloadData net T i j else net.inputBits i j := by rfl
@[simp, grind =] theorem dUpdateZero_apply (net : MECNetwork N M) (f : ∀ i, Fin (M i) → ℝ) (T : ℝ)
    (m : SubproblemDXPMultipliers N M) (i : Fin N) (j : Fin (M i)) : dUpdateZero net f T m i j =
      if 0 < dLinearSlope net f m i j then minOffloadData net T i j else net.inputBits i j := by rfl
/-- When `ν_{ij} = 0`, `dUpdateZero` minimizes the `d_{ij}` slice on `[D_{ij}, R_{ij}]`. -/
theorem dUpdateZero_minimizes_lagrangian (net : MECNetwork N M) (tau : Fin N → ℝ)
    (f d p : ∀ i, Fin (M i) → ℝ) (T : ℝ) (x : Fin N → ℝ) (m : SubproblemDXPMultipliers N M)
    (i₀ : Fin N) (j₀ : Fin (M i₀)) (hnu : m.nu i₀ j₀ = 0) {u : ℝ}
    (hu_lo : minOffloadData net T i₀ j₀ ≤ u) (hu_hi : u ≤ net.inputBits i₀ j₀) :
    subproblemDXPLagrangian net tau f T
        (Function.update d i₀ (Function.update (d i₀) j₀ (dUpdateZero net f T m i₀ j₀))) x p m ≤
      subproblemDXPLagrangian net tau f T
        (Function.update d i₀ (Function.update (d i₀) j₀ u)) x p m := by
  let u_star := dUpdateZero net f T m i₀ j₀
  have ha := lagrangian_d_slice_diff net tau f d p T x m i₀ j₀ u
  have hb := lagrangian_d_slice_diff net tau f d p T x m i₀ j₀ u_star; rw [hnu] at ha hb
  have hnonneg : 0 ≤ dLinearSlope net f m i₀ j₀ * (u - u_star) := by
    dsimp [u_star, dUpdateZero]; split_ifs with hs
    · exact mul_nonneg hs.le (sub_nonneg.mpr hu_lo)
    · push Not at hs; exact mul_nonneg_of_nonpos_of_nonpos hs (sub_nonpos.mpr hu_hi)
  linarith
/-- Group multiplier weight `a_i = ∑_{j=1}^{M_i} β_{ij} τ_i`. -/
def groupBetaTau (m : SubproblemDXPMultipliers N M) (tau : Fin N → ℝ) (i : Fin N) : ℝ :=
  ∑ j, m.beta i j * tau i
theorem groupBetaTau_def (m : SubproblemDXPMultipliers N M) (tau : Fin N → ℝ) :
    groupBetaTau m tau = fun i ↦ ∑ j, m.beta i j * tau i := by rfl
@[simp, grind =] theorem groupBetaTau_apply (m : SubproblemDXPMultipliers N M)
    (tau : Fin N → ℝ) (i : Fin N) : groupBetaTau m tau i = ∑ j, m.beta i j * tau i := by rfl
/-- Closed-form primal time-sharing update `x_i = √((∑_j β_{ij} τ_i) / μ)`. -/
noncomputable def xUpdate (m : SubproblemDXPMultipliers N M) (tau : Fin N → ℝ) (i : Fin N) : ℝ :=
  Real.sqrt (groupBetaTau m tau i / m.mu)
theorem xUpdate_def (m : SubproblemDXPMultipliers N M) (tau : Fin N → ℝ) :
    xUpdate m tau = fun i ↦ Real.sqrt (groupBetaTau m tau i / m.mu) := by rfl
@[simp, grind =] theorem xUpdate_apply (m : SubproblemDXPMultipliers N M) (tau : Fin N → ℝ)
    (i : Fin N) : xUpdate m tau i = Real.sqrt ((∑ j, m.beta i j * tau i) / m.mu) := by rfl
/-- Closed-form normalization multiplier `μ = (∑_i √(∑_j β_{ij} τ_i))^2`. -/
noncomputable def muUpdate (m : SubproblemDXPMultipliers N M) (tau : Fin N → ℝ) : ℝ :=
  (∑ i, Real.sqrt (groupBetaTau m tau i)) ^ 2
theorem muUpdate_def (m : SubproblemDXPMultipliers N M) (tau : Fin N → ℝ) :
    muUpdate m tau = (∑ i, Real.sqrt (groupBetaTau m tau i)) ^ 2 := by rfl
@[simp, grind =] theorem muUpdate_apply (m : SubproblemDXPMultipliers N M) (tau : Fin N → ℝ) :
    muUpdate m tau = (∑ i, Real.sqrt (∑ j, m.beta i j * tau i)) ^ 2 := by rfl
/-- When `a_i > 0`, `μ > 0`, and `ρ_i = 0`, `xUpdate` minimizes the `x_i` slice on `(0, ∞)`. -/
theorem xUpdate_minimizes_lagrangian (net : MECNetwork N M) (tau : Fin N → ℝ)
    (f d p : ∀ i, Fin (M i) → ℝ) (T : ℝ) (x : Fin N → ℝ) (m : SubproblemDXPMultipliers N M)
    (i₀ : Fin N) (ha : 0 < groupBetaTau m tau i₀) (hmu : 0 < m.mu) (hrho : m.rho i₀ = 0)
    {u : ℝ} (hu : 0 < u) : 0 < xUpdate m tau i₀ ∧
      subproblemDXPLagrangian net tau f T d (Function.update x i₀ (xUpdate m tau i₀)) p m ≤
        subproblemDXPLagrangian net tau f T d (Function.update x i₀ u) p m := by
  let xs := xUpdate m tau i₀; have hxs_pos : 0 < xs := Real.sqrt_pos.mpr (div_pos ha hmu)
  have ha_eq : groupBetaTau m tau i₀ = m.mu * xs ^ 2 := by
    dsimp [xs, xUpdate]; rw [Real.sq_sqrt (div_pos ha hmu).le]
    exact (mul_div_cancel₀ _ (ne_of_gt hmu)).symm
  refine ⟨hxs_pos, ?_⟩
  have hu_diff := lagrangian_x_slice_diff net tau f d p T x m i₀ u
  have hxs_diff := lagrangian_x_slice_diff net tau f d p T x m i₀ xs
  have hsq : groupBetaTau m tau i₀ * (u⁻¹ - xs⁻¹) + m.mu * (u - xs) = m.mu * (u - xs) ^ 2 / u := by
    rw [ha_eq]; have hu_ne := ne_of_gt hu; have hxs_ne := ne_of_gt hxs_pos
    field_simp [hu_ne, hxs_ne]; ring
  have hcomb : groupBetaTau m tau i₀ * (u⁻¹ - (x i₀)⁻¹) + (m.mu - m.rho i₀) * (u - x i₀) -
      (groupBetaTau m tau i₀ * (xs⁻¹ - (x i₀)⁻¹) + (m.mu - m.rho i₀) * (xs - x i₀)) =
      groupBetaTau m tau i₀ * (u⁻¹ - xs⁻¹) + m.mu * (u - xs) := by rw [hrho]; ring
  dsimp [groupBetaTau] at hsq hcomb
  linarith [div_nonneg (mul_nonneg hmu.le (sq_nonneg (u - xs))) hu.le]
/-- Normalization equivalence: `∑_i √(a_i / μ) = 1 ↔ μ = (∑_i √a_i)^2`. -/
theorem sum_xUpdate_eq_one_iff_muUpdate (m : SubproblemDXPMultipliers N M) (tau : Fin N → ℝ)
    (ha_sum : 0 < ∑ i, Real.sqrt (groupBetaTau m tau i)) {mu : ℝ} (hmu : 0 < mu) :
    (∑ i, Real.sqrt (groupBetaTau m tau i / mu)) = 1 ↔ mu = muUpdate m tau := by
  let S := ∑ i, Real.sqrt (groupBetaTau m tau i)
  have hsum : (∑ i, Real.sqrt (groupBetaTau m tau i / mu)) = S / Real.sqrt mu := by
    simp_rw [Real.sqrt_div' _ hmu.le, div_eq_mul_inv]; rw [← sum_mul, ← div_eq_mul_inv]
  rw [hsum, div_eq_one_iff_eq (ne_of_gt (Real.sqrt_pos.mpr hmu)), muUpdate]
  exact ⟨fun hS ↦ by
      have hsq : S ^ 2 = Real.sqrt mu ^ 2 := congrArg (· ^ 2) hS
      rwa [Real.sq_sqrt hmu.le, eq_comm] at hsq,
    fun hmu_eq ↦ by change mu = S ^ 2 at hmu_eq; rw [hmu_eq, Real.sqrt_sq ha_sum.le]⟩
/-- Projected subgradient dual update with step size `δ > 0`. -/
noncomputable def dualSubgradientStep (net : MECNetwork N M) (tau : Fin N → ℝ)
    (f : ∀ i, Fin (M i) → ℝ) (T : ℝ) (d : ∀ i, Fin (M i) → ℝ) (x : Fin N → ℝ)
    (p : ∀ i, Fin (M i) → ℝ) (delta : ℝ) (m : SubproblemDXPMultipliers N M) :
    SubproblemDXPMultipliers N M :=
  let beta' := fun i j ↦
    max (m.beta i j + delta * (tau i / x i + net.cyclesPerBit i j * d i j / f i j - T)) 0
  ⟨beta', fun i j ↦ max (m.lam i j + delta * (tailData d i j - tau i * tailSumRate net p i j)) 0,
    fun i j ↦ max (m.zeta i j - delta * p i j) 0,
    fun i j ↦ max (m.eta i j + delta * (p i j - net.maxPower i j)) 0,
    fun i j ↦ max (m.theta i j + delta * (minOffloadData net T i j - d i j)) 0,
    fun i j ↦ max (m.nu i j + delta * (d i j ^ 2 - net.inputBits i j ^ 2)) 0,
    (∑ i, Real.sqrt (∑ j, beta' i j * tau i)) ^ 2, fun _ ↦ 0⟩
theorem dualSubgradientStep_def (net : MECNetwork N M) (tau : Fin N → ℝ)
    (f : ∀ i, Fin (M i) → ℝ) (T : ℝ) : dualSubgradientStep net tau f T = fun d x p delta m ↦
      let beta' := fun i j ↦
        max (m.beta i j + delta * (tau i / x i + net.cyclesPerBit i j * d i j / f i j - T)) 0
      ⟨beta', fun i j ↦ max (m.lam i j + delta * (tailData d i j - tau i * tailSumRate net p i j))
          0, fun i j ↦ max (m.zeta i j - delta * p i j) 0,
        fun i j ↦ max (m.eta i j + delta * (p i j - net.maxPower i j)) 0,
        fun i j ↦ max (m.theta i j + delta * (minOffloadData net T i j - d i j)) 0,
        fun i j ↦ max (m.nu i j + delta * (d i j ^ 2 - net.inputBits i j ^ 2)) 0,
        (∑ i, Real.sqrt (∑ j, beta' i j * tau i)) ^ 2, fun _ ↦ 0⟩ := by rfl
/-- Every projected subgradient step preserves dual nonnegativity `IsNonneg` and `0 ≤ μ`. -/
theorem dualSubgradientStep_isNonneg (net : MECNetwork N M) (tau : Fin N → ℝ)
    (f d p : ∀ i, Fin (M i) → ℝ) (T : ℝ) (x : Fin N → ℝ) (delta : ℝ)
    (m : SubproblemDXPMultipliers N M) :
    (dualSubgradientStep net tau f T d x p delta m).IsNonneg ∧
      0 ≤ (dualSubgradientStep net tau f T d x p delta m).mu :=
  ⟨⟨fun _ _ ↦ le_max_right _ _, fun _ _ ↦ le_max_right _ _, fun _ _ ↦ le_max_right _ _,
    fun _ _ ↦ le_max_right _ _, fun _ _ ↦ le_max_right _ _, fun _ _ ↦ le_max_right _ _,
    fun _ ↦ le_rfl⟩, sq_nonneg _⟩
/-- Trajectory alternating between global minimization of the `(τ, f, T)` subproblem and global
minimization of the `(d, x, p)` subproblem from a feasible initial point. -/
structure IsAlgorithm1Trajectory (net : MECNetwork N M)
    (seq : ℕ → TransformedPoint N M) : Prop where
  /-- Initial point `seq 0` is feasible for the transformed problem. -/
  init_feasible : IsTransformedFeasible net (seq 0)
  /-- Updated `(τ, f, T)` block is feasible at fixed `(d, x, p)` from `seq l`. -/
  step3_feasible : ∀ l, IsSubproblemTauFTFeasible net (seq l).d (seq l).x (seq l).p
    (seq (l + 1)).tau (seq (l + 1)).f (seq (l + 1)).T
  /-- Updated `(τ, f, T)` block globally minimizes `subproblemTauFTObjective`. -/
  step3_optimal : ∀ l tau f T, IsSubproblemTauFTFeasible net (seq l).d (seq l).x (seq l).p tau f T →
    subproblemTauFTObjective net (seq l).p (seq (l + 1)).tau (seq (l + 1)).T ≤
      subproblemTauFTObjective net (seq l).p tau T
  /-- Updated `(d, x, p)` block is feasible at fixed `(τ, f, T)` from `seq (l + 1)`. -/
  step4_feasible : ∀ l, IsSubproblemDXPFeasible net (seq (l + 1)).tau (seq (l + 1)).f
    (seq (l + 1)).T (seq (l + 1)).d (seq (l + 1)).x (seq (l + 1)).p
  /-- Updated `(d, x, p)` block globally minimizes `subproblemDXPObjective`. -/
  step4_optimal : ∀ l d x p, IsSubproblemDXPFeasible net (seq (l + 1)).tau (seq (l + 1)).f
    (seq (l + 1)).T d x p → subproblemDXPObjective net (seq (l + 1)).tau (seq (l + 1)).d
      (seq (l + 1)).p ≤ subproblemDXPObjective net (seq (l + 1)).tau d p
/-- Every iterate `seq l` of an alternating trajectory satisfies `IsTransformedFeasible`. -/
theorem algorithm1_feasible {net : MECNetwork N M} (hnet : net.IsValid)
    {seq : ℕ → TransformedPoint N M} (halg : IsAlgorithm1Trajectory net seq) (l : ℕ) :
    IsTransformedFeasible net (seq l) := by
  induction l with
  | zero => exact halg.init_feasible
  | succ l _ =>
    have hs3 := halg.step3_feasible l
    exact (isTransformedFeasible_iff_subproblemDXP hnet
      (fun i ↦ le_trans (minGroupTau_nonneg net (seq l).d (seq l).p i) (hs3.tau_ge i))
      hs3.f_nonneg hs3.sum_f_le (seq (l + 1)).d (seq (l + 1)).x (seq (l + 1)).p).mpr
      (halg.step4_feasible l)
/-- Monotonic descent: when at least one group is nonempty, `l ↦ transformedObjective net (seq l)`
is `Antitone`. -/
theorem algorithm1_objective_antitone {net : MECNetwork N M} (hnet : net.IsValid)
    (hM : ∃ i, 0 < M i) {seq : ℕ → TransformedPoint N M} (halg : IsAlgorithm1Trajectory net seq) :
    Antitone (fun l ↦ transformedObjective net (seq l)) := by
  refine antitone_nat_of_succ_le fun l ↦ ?_
  have hfl := algorithm1_feasible hnet halg l
  have hs3_curr := (isTransformedFeasible_iff_subproblemTauFT hnet hM hfl.sum_x hfl.x_nonneg
    hfl.p_nonneg hfl.p_le_max hfl.d_nonneg hfl.d_le_input (seq l).tau (seq l).f
    (seq l).T).mp hfl
  let halfPt : TransformedPoint N M :=
    ⟨(seq l).d, (seq l).x, (seq (l + 1)).tau, (seq (l + 1)).f, (seq l).p, (seq (l + 1)).T⟩
  have hhalf_feas := (isTransformedFeasible_iff_subproblemTauFT hnet hM hfl.sum_x hfl.x_nonneg
    hfl.p_nonneg hfl.p_le_max hfl.d_nonneg hfl.d_le_input (seq (l + 1)).tau (seq (l + 1)).f
    (seq (l + 1)).T).mpr (halg.step3_feasible l)
  have hs4_half := (isTransformedFeasible_iff_subproblemDXP hnet hhalf_feas.tau_nonneg
    hhalf_feas.f_nonneg hhalf_feas.sum_f_le (seq l).d (seq l).x (seq l).p).mp hhalf_feas
  have h1 : transformedObjective net halfPt ≤ transformedObjective net (seq l) := by
    rw [transformedObjective_eq_subproblemTauFT net halfPt,
      transformedObjective_eq_subproblemTauFT net (seq l)]
    linarith [halg.step3_optimal l (seq l).tau (seq l).f (seq l).T hs3_curr]
  have h2 : transformedObjective net (seq (l + 1)) ≤ transformedObjective net halfPt := by
    rw [transformedObjective_eq_subproblemDXP net (seq (l + 1)),
      transformedObjective_eq_subproblemDXP net halfPt]
    linarith [mul_le_mul_of_nonneg_left (halg.step4_optimal l (seq l).d (seq l).x (seq l).p
      hs4_half) (sub_nonneg.mpr hnet.omega_le_one)]
  exact le_trans h2 h1
/-- Lower bound by zero: every feasible point of the transformed problem has `0 ≤ objective`. -/
theorem transformedObjective_nonneg {net : MECNetwork N M} (hnet : net.IsValid)
    (hM : ∃ i, 0 < M i) {pt : TransformedPoint N M} (hpt : IsTransformedFeasible net pt) :
    0 ≤ transformedObjective net pt := by
  rw [transformedObjective_apply]
  refine add_nonneg (mul_nonneg hnet.omega_nonneg (T_nonneg_of_transformedFeasible hnet hM hpt))
    (mul_nonneg (sub_nonneg.mpr hnet.omega_le_one) (sum_nonneg fun i _ ↦ sum_nonneg fun j _ ↦ ?_))
  exact add_nonneg (mul_nonneg (hpt.p_nonneg i j) (hpt.tau_nonneg i))
    (mul_nonneg (mul_nonneg (hnet.cyclesPerBit_pos i j).le (hnet.energyPerCycle_nonneg i j))
      (sub_nonneg.mpr (hpt.d_le_input i j)))
/-- Convergence of the alternating iterative algorithm to a nonnegative limit `v ≥ 0`. -/
theorem algorithm1_objective_converges {net : MECNetwork N M} (hnet : net.IsValid)
    (hM : ∃ i, 0 < M i) {seq : ℕ → TransformedPoint N M} (halg : IsAlgorithm1Trajectory net seq) :
    ∃ v ≥ 0, Filter.Tendsto (fun l ↦ transformedObjective net (seq l)) Filter.atTop (nhds v) := by
  have hbdd : BddBelow (Set.range (fun l ↦ transformedObjective net (seq l))) := ⟨0, by
    rintro _ ⟨l, rfl⟩; exact transformedObjective_nonneg hnet hM (algorithm1_feasible hnet halg l)⟩
  exact ⟨⨅ l, transformedObjective net (seq l),
    le_ciInf fun l ↦ transformedObjective_nonneg hnet hM (algorithm1_feasible hnet halg l),
    tendsto_atTop_ciInf (algorithm1_objective_antitone hnet hM halg) hbdd⟩
/-- Non-degenerate two-group, two-users-per-group `MECNetwork` with strictly decreasing channel
gains per group admitting an `IsAlgorithm1Trajectory` with strict first-step descent. -/
theorem exists_algorithm1Trajectory :
    ∃ (net : MECNetwork 2 (fun _ ↦ 2)) (seq : ℕ → TransformedPoint 2 (fun _ ↦ 2)),
      net.IsValid ∧ (∀ i, StrictAnti (net.channelGain i)) ∧ IsAlgorithm1Trajectory net seq ∧
      transformedObjective net (seq 1) < transformedObjective net (seq 0) := by
  let seq : ℕ → TransformedPoint 2 (fun _ ↦ 2)
    | 0 => zeroOffloadPt2x2 2
    | _ + 1 => zeroOffloadPt2x2 1
  have hd_eq : ∀ l, (seq l).d = fun _ _ ↦ 0 := fun l ↦ by cases l <;> rfl
  have hp_eq : ∀ l, (seq l).p = fun _ _ ↦ 0 := fun l ↦ by cases l <;> rfl
  have hml : ∀ l, maxLocalLatency highNoiseNet2x2 (seq l).d = 1 := fun l ↦ by
    rw [hd_eq l, maxLocalLatency_highNoiseNet2x2_zero]
  have hz := fun l ↦ subproblemTauFT_optimal_of_zero_offload highNoiseNet2x2_isValid (seq l).x
    (d := (seq l).d) (p := (seq l).p) (fun i j ↦ by rw [hp_eq l]) (fun i j ↦ by rw [hd_eq l])
  have hopt_feas := zeroOffloadPt2x2_feasible (le_rfl : (1 : ℝ) ≤ 1)
  have hs4_feas := (isTransformedFeasible_iff_subproblemDXP highNoiseNet2x2_isValid
    hopt_feas.tau_nonneg hopt_feas.f_nonneg hopt_feas.sum_f_le _ _ _).mp hopt_feas
  refine ⟨highNoiseNet2x2, seq, highNoiseNet2x2_isValid, highNoiseNet2x2_strictAnti,
    ⟨zeroOffloadPt2x2_feasible (by norm_num), fun l ↦ ?_, fun l tau f T hft ↦ ?_,
      fun _ ↦ hs4_feas, fun _ d _ p hdxp ↦ ?_⟩, ?_⟩
  · have h1 := (hz l).1; rwa [hml l] at h1
  · have h2 := (hz l).2.1 tau f T hft; rwa [hml l] at h2
  · have hd0 : ∀ i j, d i j = 0 := fun i j ↦ hdxp.cloud_zero_guard i j rfl
    rw [subproblemDXPObjective_apply, subproblemDXPObjective_apply]
    simp [seq, zeroOffloadPt2x2, hd0]
  · rw [transformedObjective_eq_subproblemDXP, transformedObjective_eq_subproblemDXP]
    dsimp [seq, highNoiseNet2x2, zeroOffloadPt2x2]; linarith
/-- Recovery map `t_i^* = τ_i / x_i` from `TransformedPoint` to `OriginalPoint`. -/
noncomputable def recoverOriginalPoint (pt : TransformedPoint N M) : OriginalPoint N M where
  d := pt.d; x := pt.x; t := fun i ↦ pt.tau i / pt.x i; f := pt.f; p := pt.p; T := pt.T
section
variable (pt : TransformedPoint N M)
theorem recoverOriginalPoint_def :
    recoverOriginalPoint pt = ⟨pt.d, pt.x, fun i ↦ pt.tau i / pt.x i, pt.f, pt.p, pt.T⟩ := by rfl
@[simp, grind =] theorem recoverOriginalPoint_d : (recoverOriginalPoint pt).d = pt.d := by rfl
@[simp, grind =] theorem recoverOriginalPoint_x : (recoverOriginalPoint pt).x = pt.x := by rfl
@[simp, grind =] theorem recoverOriginalPoint_t :
    (recoverOriginalPoint pt).t = fun i ↦ pt.tau i / pt.x i := by rfl
@[simp, grind =] theorem recoverOriginalPoint_f : (recoverOriginalPoint pt).f = pt.f := by rfl
@[simp, grind =] theorem recoverOriginalPoint_p : (recoverOriginalPoint pt).p = pt.p := by rfl
@[simp, grind =] theorem recoverOriginalPoint_T : (recoverOriginalPoint pt).T = pt.T := by rfl
end
/-- `recoverOriginalPoint` preserves the objective and maps rate-tight points to feasible points. -/
theorem recoverOriginalPoint_objective_and_feasible (net : MECNetwork N M)
    {pt : TransformedPoint N M} (hguard : ∀ i, pt.x i = 0 → pt.tau i = 0) :
    originalObjective net (recoverOriginalPoint pt) = transformedObjective net pt ∧
      (IsTransformedFeasible net pt →
        (∀ i j, (pt.tau i / pt.x i) * dataRate net pt.x pt.p i j = pt.d i j) →
          IsOriginalFeasible net (recoverOriginalPoint pt)) := by
  refine ⟨?_, fun hfeas hrate ↦ ⟨hfeas.local_latency, fun i j ↦ ?_, hfeas.cloud_zero_guard,
      hrate, hfeas.sum_x, hfeas.sum_f_le, hfeas.p_nonneg, hfeas.p_le_max, hfeas.d_nonneg,
      hfeas.d_le_input, hfeas.x_nonneg, fun i ↦ div_nonneg (hfeas.tau_nonneg i) (hfeas.x_nonneg i),
      hfeas.f_nonneg⟩⟩
  · rw [originalObjective_apply, transformedObjective_apply]; dsimp [recoverOriginalPoint]
    congr 3 with i; congr 1 with j
    rcases eq_or_ne (pt.x i) 0 with hx0 | hxne
    · simp [hx0, hguard i hx0]
    · have heq : pt.p i j * pt.x i * (pt.tau i / pt.x i) = pt.p i j * pt.tau i := by
        field_simp [hxne]
      rw [heq]
  · rw [offloadTime_apply]; exact hfeas.offload_latency i j
end Papers.arxiv_1908_04689
