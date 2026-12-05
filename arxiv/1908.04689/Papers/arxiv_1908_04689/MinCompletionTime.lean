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
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Order.Filter.Extr
public import Mathlib.Topology.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Fold
import Mathlib.Topology.Order.IntermediateValue

/-!
# Completion Time Minimization via Convex Reduction and Bisection (`ω = 1`)

Formalizes completion-time minimization (`ω = 1`) for multi-group NOMA-MEC networks from
`arXiv:1908.04689v1` under standard Lean axioms: threshold dichotomy, minimal offload reduction,
recursive NOMA power inversion, reduced convex feasibility, closed-form capacity demand, and
bisection convergence.

## Main declarations

- `minCompletionTime_threshold_dichotomy`, `exists_isOriginalFeasible_of_ge_maxPureLocalTime`:
  threshold dichotomy and pure-local upper bracket `maxPureLocalTime`.
- `noma_rate_eq_iff_nomaRequiredPower`, `exists_originalFeasible_iff_timeFeasibleTP`: exact NOMA
  power inversion and lossless reduction to `minOffloadData`.
- `minUserTime`, `minGroupTime`, `timeFeasibleTP_iff_timeFeasibleXF`, `convex_timeFeasibleXF`:
  minimal transmission durations and equivalence with the convex `(x, f)` set.
- `minCloudCapDemand`, `timeFeasibleXF_nonempty_iff`, `timeFeasibleXF_minGroupTime_nonempty_iff`,
  `isCompletionTimeFeasible_iff_closedForm`, `not_equiv_literal_lemma6_of_eq_sum_barT`:
  closed-form feasibility conditions and equality-boundary counterexample.
- `bisectionIter_converges`, `algorithm2_converges_to_opt_T`: bisection bracketing and convergence.

## Source correspondence

- `NOMA_MEC_long_arxiv.tex` (`arXiv:1908.04689v1`), Section III-B (Problem (10), Lemma 5, Eq. (18),
  Set (19), Theorem 1 / Set (20), Eqs. (21)–(22), Lemma 6 / Eqs. (23)–(24), Algorithm 2),
  Appendix E (Eqs. (E.1)–(E.8)), and Appendix F (Eqs. (F.1)–(F.10)).
- See `README.md` (`## Formalization Notes`) for clarified boundary conditions, index limits, and
  Algorithm 2 Step 3 notes.
-/

public section
namespace Papers.arxiv_1908_04689
open Finset
variable {N : ℕ} {M : Fin N → ℕ}

/-! ### Objective Specialization (`ω = 1`), Threshold Dichotomy, and Upper Bracket -/

/-- When `ω = 1`, the original objective reduces to the completion time `T`. -/
theorem originalObjective_of_omega_eq_one {net : MECNetwork N M} (homega : net.omega = 1)
    (pt : OriginalPoint N M) : originalObjective net pt = pt.T := by
  rw [originalObjective_def, homega]; ring
/-- Threshold dichotomy around an optimal completion-time solution for `ω = 1`. -/
theorem minCompletionTime_threshold_dichotomy {net : MECNetwork N M} (homega : net.omega = 1)
    {ptStar : OriginalPoint N M} (hfeas : ptStar ∈ originalFeasibleSet net)
    (hopt : IsMinOn (originalObjective net) (originalFeasibleSet net) ptStar) :
    (∀ T < ptStar.T, ¬ ∃ pt : OriginalPoint N M, pt.T = T ∧ IsOriginalFeasible net pt) ∧
      (∀ T ≥ ptStar.T, ∃ pt : OriginalPoint N M, pt.T = T ∧ IsOriginalFeasible net pt) := by
  refine ⟨fun T hlt ⟨pt, hptT, hptFeas⟩ ↦ ?_, fun T hge ↦ ?_⟩
  · have hle : originalObjective net ptStar ≤ originalObjective net pt :=
      hopt ((mem_originalFeasibleSet_iff net pt).mpr hptFeas)
    rw [originalObjective_of_omega_eq_one homega, originalObjective_of_omega_eq_one homega,
      hptT] at hle; linarith
  · have h := (mem_originalFeasibleSet_iff net ptStar).mp hfeas
    exact ⟨{ ptStar with T := T }, rfl, fun i j ↦ (h.local_latency i j).trans hge,
      fun i j ↦ (h.offload_latency i j).trans hge, h.cloud_zero_guard, h.rate_eq, h.sum_x,
      h.sum_f_le, h.p_nonneg, h.p_le_max, h.d_nonneg, h.d_le_input, h.x_nonneg, h.t_nonneg,
      h.f_nonneg⟩
/-- Setting `x = 0` violates the TDMA time-sharing normalization `∑_i x_i = 1`. -/
theorem not_isOriginalFeasible_zero_x (net : MECNetwork N M) (d f p : ∀ i : Fin N, Fin (M i) → ℝ)
    (t : Fin N → ℝ) (T : ℝ) : ¬ IsOriginalFeasible net ⟨d, 0, t, f, p, T⟩ :=
  fun h ↦ by have hx := h.sum_x; simp at hx
/-- Upper-bound characterization of `maxPureLocalTime net` via `0 ≤ T` and pure-local latencies. -/
theorem maxPureLocalTime_le_iff (net : MECNetwork N M) (T : ℝ) :
    maxPureLocalTime net ≤ T ↔ 0 ≤ T ∧ ∀ (i : Fin N) (j : Fin (M i)),
      net.cyclesPerBit i j * net.inputBits i j / net.localCap i j ≤ T := by
  rw [maxPureLocalTime_def, fold_max_le]; simp only [fold_max_le, mem_univ, forall_true_left]
  exact ⟨fun ⟨h0, h⟩ ↦ ⟨h0, fun i ↦ (h i).2⟩, fun ⟨h0, h⟩ ↦ ⟨h0, fun i ↦ ⟨h0, h i⟩⟩⟩
/-- The pure-local completion-time upper bracket `maxPureLocalTime net` is nonnegative. -/
theorem maxPureLocalTime_nonneg (net : MECNetwork N M) : 0 ≤ maxPureLocalTime net :=
  ((maxPureLocalTime_le_iff net _).mp le_rfl).1
/-- Pure local execution with `x_i = 1 / N` is feasible for `T ≥ maxPureLocalTime net` (`0 < N`). -/
theorem exists_isOriginalFeasible_of_ge_maxPureLocalTime (hN : 0 < N) {net : MECNetwork N M}
    (hnet : net.IsValid) {T : ℝ} (hT : maxPureLocalTime net ≤ T) :
    IsOriginalFeasible net ⟨0, fun _ ↦ 1 / (N : ℝ), 0, 0, 0, T⟩ := by
  obtain ⟨hT0, hloc⟩ := (maxPureLocalTime_le_iff net T).mp hT
  have hN0 : (N : ℝ) ≠ 0 := (Nat.cast_ne_zero (R := ℝ)).mpr hN.ne'
  exact ⟨fun i j ↦ by simpa using hloc i j, fun _ _ ↦ by simp [hT0], fun _ _ _ ↦ rfl,
    fun _ _ ↦ by simp, by simp [hN0], by simpa using hnet.cloudCap_pos.le, fun _ _ ↦ le_rfl,
    hnet.maxPower_nonneg, fun _ _ ↦ le_rfl, hnet.inputBits_nonneg, fun _ ↦ by positivity,
    fun _ ↦ le_rfl, fun _ _ ↦ le_rfl⟩
/-- On a valid network with at least one user, any feasible point satisfies `0 ≤ pt.T`. -/
theorem IsOriginalFeasible.T_nonneg {net : MECNetwork N M} (hnet : net.IsValid)
    (hM : ∃ i : Fin N, 0 < M i) {pt : OriginalPoint N M} (h : IsOriginalFeasible net pt) :
    0 ≤ pt.T := by
  rcases hM with ⟨i, hi⟩; let j : Fin (M i) := ⟨0, hi⟩; have hoff := h.offload_latency i j
  rw [offloadTime_apply] at hoff; linarith [h.t_nonneg i,
    div_nonneg (mul_nonneg (hnet.cyclesPerBit_pos i j).le (h.d_nonneg i j)) (h.f_nonneg i j)]
/-- When `maxPower = 0` (`0 < N`, nonempty users, `ω = 1`), optimal `T` is `maxPureLocalTime`. -/
theorem opt_T_eq_maxPureLocalTime_of_zero_maxPower (hN : 0 < N) (hM : ∃ i : Fin N, 0 < M i)
    {net : MECNetwork N M} (hnet : net.IsValid) (homega : net.omega = 1) (hP0 : net.maxPower = 0)
    {ptStar : OriginalPoint N M} (hfeas : ptStar ∈ originalFeasibleSet net)
    (hopt : IsMinOn (originalObjective net) (originalFeasibleSet net) ptStar) :
    ptStar.T = maxPureLocalTime net := by
  rw [mem_originalFeasibleSet_iff] at hfeas; apply le_antisymm
  · have hle : originalObjective net ptStar ≤ originalObjective net _ := hopt
      ((mem_originalFeasibleSet_iff net _).mpr
        (exists_isOriginalFeasible_of_ge_maxPureLocalTime hN hnet le_rfl))
    rwa [originalObjective_of_omega_eq_one homega, originalObjective_of_omega_eq_one homega] at hle
  · rw [maxPureLocalTime_le_iff]; refine ⟨hfeas.T_nonneg hnet hM, fun i j ↦ ?_⟩
    have h2 := hfeas.p_le_max i j; simp only [hP0, Pi.zero_apply] at h2
    have hp0 := le_antisymm h2 (hfeas.p_nonneg i j); have hr := hfeas.rate_eq i j
    rw [dataRate_apply, shannonRate_apply, hp0] at hr; have hloc := hfeas.local_latency i j
    rwa [localTime_apply, show ptStar.d i j = 0 by simpa using hr.symm, sub_zero] at hloc

/-! ### Minimal Offloaded Data `D_{ij}` and Exact NOMA Power Inversion -/

/-- Minimal required offloaded data `minOffloadData net T i j` is nonnegative. -/
theorem minOffloadData_nonneg (net : MECNetwork N M) (T : ℝ) (i : Fin N) (j : Fin (M i)) :
    0 ≤ minOffloadData net T i j := by rw [minOffloadData_apply]; exact le_max_right _ _
/-- On a valid network with `0 ≤ T`, `minOffloadData net T i j ≤ net.inputBits i j`. -/
theorem minOffloadData_le_inputBits {net : MECNetwork N M} (hnet : net.IsValid) {T : ℝ}
    (hT : 0 ≤ T) (i : Fin N) (j : Fin (M i)) : minOffloadData net T i j ≤ net.inputBits i j := by
  rw [minOffloadData_apply]; refine max_le ((div_le_iff₀ (hnet.cyclesPerBit_pos i j)).mpr ?_)
    (hnet.inputBits_nonneg i j); linarith [mul_nonneg hT (hnet.localCap_pos i j).le]
/-- On a valid network, `localTime` at most `T` with `0 ≤ d i j` iff `minOffloadData ≤ d i j`. -/
theorem localTime_le_and_nonneg_iff_minOffloadData_le {net : MECNetwork N M} (hnet : net.IsValid)
    (T : ℝ) (d : ∀ i : Fin N, Fin (M i) → ℝ) (i : Fin N) (j : Fin (M i)) :
    localTime net d i j ≤ T ∧ 0 ≤ d i j ↔ minOffloadData net T i j ≤ d i j := by
  rw [localTime_apply, minOffloadData_apply, max_le_iff,
    div_le_iff₀ (hnet.localCap_pos i j), div_le_iff₀ (hnet.cyclesPerBit_pos i j)]
  constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, h2⟩
private theorem fin_rpow_gt_telescope {m : ℕ} (w : Fin m → ℝ) (j : Fin m) :
    ∀ b : ℕ, b ≤ m →
      (∑ l ∈ univ.filter (fun l : Fin m ↦ j < l ∧ l.val < b),
          (2 : ℝ) ^ (∑ k ∈ univ.filter (fun k : Fin m ↦ j < k ∧ k < l), w k) *
            ((2 : ℝ) ^ w l - 1)) + 1 =
        (2 : ℝ) ^ (∑ l ∈ univ.filter (fun l : Fin m ↦ j < l ∧ l.val < b), w l) := by
  intro b; induction b with
  | zero => intro _; simp
  | succ b ih =>
    intro hbm; let S (c : ℕ) := univ.filter (fun l : Fin m ↦ j < l ∧ l.val < c)
    change (∑ l ∈ S (b + 1), _) + 1 = (2 : ℝ) ^ (∑ l ∈ S (b + 1), w l)
    by_cases hjb : j.val < b
    · let lb : Fin m := ⟨b, hbm⟩
      have hins : S (b + 1) = insert lb (S b) := by
        ext l; simp only [S, mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff, Fin.lt_def,
          lb]; omega
      have hnm : lb ∉ S b := by simp [S, lb]
      have hsub : univ.filter (fun k : Fin m ↦ j < k ∧ k < lb) = S b := by ext k; rfl
      rw [hins, sum_insert hnm, sum_insert hnm, hsub, add_comm (w lb), Real.rpow_add two_pos]
      linarith [ih (Nat.le_of_succ_le hbm)]
    · have heq : S (b + 1) = S b := by
        ext l; simp only [S, mem_filter, mem_univ, true_and, Fin.lt_def]; omega
      rw [heq]; exact ih (Nat.le_of_succ_le hbm)
/-- Product-of-exponentials simplification of `nomaRequiredPower` via interference telescoping. -/
theorem nomaRequiredPower_eq_product (net : MECNetwork N M) (D : ∀ i : Fin N, Fin (M i) → ℝ)
    (i : Fin N) (j : Fin (M i)) (tau : ℝ) : nomaRequiredPower net D i j tau =
      (1 / net.channelGain i j) * ((2 : ℝ) ^ (D i j / (net.bandwidth * tau)) - 1) *
        ((2 : ℝ) ^ ((∑ l ∈ univ.filter (j < ·), D i l) / (net.bandwidth * tau)) *
          net.noisePower) := by
  rw [nomaRequiredPower_apply]; congr 1
  have htel := fin_rpow_gt_telescope (fun k ↦ D i k / (net.bandwidth * tau)) j (M i) le_rfl
  have hflt : univ.filter (fun l : Fin (M i) ↦ j < l ∧ l.val < M i) = univ.filter (j < ·) := by
    ext l; simp
  rw [hflt] at htel; simp only [div_eq_mul_inv, ← Finset.sum_mul] at htel ⊢
  linear_combination net.noisePower * htel
private theorem shannon_step_iff {B tau h N₀ c : ℝ} (hB : 0 < B) (htau : 0 < tau) (hh : 0 < h)
    (hN₀ : 0 < N₀) (hc : 0 ≤ c) (x : ℝ) :
    (0 ≤ x ∧ tau * (B * Real.logb 2 (1 + x * h / N₀)) = c) ↔
      x = (1 / h) * ((2 : ℝ) ^ (c / (B * tau)) - 1) * N₀ := by
  have hBt := mul_pos hB htau; constructor
  · rintro ⟨hx, heq⟩
    have harg := add_pos_of_pos_of_nonneg one_pos (div_nonneg (mul_nonneg hx hh.le) hN₀.le)
    have hpow := congrArg ((2 : ℝ) ^ ·)
      (show Real.logb 2 (1 + x * h / N₀) = c / (B * tau) by rw [eq_div_iff hBt.ne']; linarith)
    rw [Real.rpow_logb two_pos (by norm_num) harg] at hpow
    field_simp [hh.ne', hN₀.ne'] at hpow ⊢; linarith
  · rintro rfl; have h1 : 0 ≤ (2 : ℝ) ^ (c / (B * tau)) - 1 := by
      linarith [Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 2) (div_nonneg hc hBt.le)]
    refine ⟨mul_nonneg (mul_nonneg (div_nonneg zero_le_one hh.le) h1) hN₀.le, ?_⟩
    rw [show 1 + (1 / h) * ((2 : ℝ) ^ (c / (B * tau)) - 1) * N₀ * h / N₀ =
        (2 : ℝ) ^ (c / (B * tau)) by field_simp [hh.ne', hN₀.ne']; ring,
      Real.logb_rpow two_pos (by norm_num)]; field_simp [hB.ne', htau.ne']
/-- Exact NOMA power inversion (`tau > 0`, `0 ≤ D i j`): `0 ≤ p i j` and `tau * shannonRate = D`
hold for all `j` iff `p i j = nomaRequiredPower net D i j tau`. -/
theorem noma_rate_eq_iff_nomaRequiredPower {net : MECNetwork N M} (hnet : net.IsValid)
    {D : ∀ i : Fin N, Fin (M i) → ℝ} {i : Fin N} (hD : ∀ j : Fin (M i), 0 ≤ D i j)
    {tau : ℝ} (htau : 0 < tau) (p : ∀ i : Fin N, Fin (M i) → ℝ) :
    ((∀ j : Fin (M i), 0 ≤ p i j) ∧ ∀ j : Fin (M i), tau * shannonRate net p i j = D i j) ↔
      ∀ j : Fin (M i), p i j = nomaRequiredPower net D i j tau := by
  let tailF (m : ℕ) := univ.filter (fun l : Fin (M i) ↦ m ≤ l.val)
  have hrec : ∀ k : ℕ,
      ((∀ j : Fin (M i), M i - k ≤ j.val → 0 ≤ p i j ∧ tau * shannonRate net p i j = D i j) ↔
        (∀ j : Fin (M i), M i - k ≤ j.val → p i j = nomaRequiredPower net D i j tau)) ∧
      ((∀ j : Fin (M i), M i - k ≤ j.val → p i j = nomaRequiredPower net D i j tau) →
        net.noisePower + ∑ l ∈ tailF (M i - k), p i l * net.channelGain i l =
          (2 : ℝ) ^ ((∑ l ∈ tailF (M i - k), D i l) / (net.bandwidth * tau)) * net.noisePower) := by
    intro k; induction k with
    | zero =>
      have he : tailF (M i) = ∅ := by ext l; simp [tailF, not_le.mpr l.isLt]
      exact ⟨⟨fun _ j hj ↦ absurd hj (not_le.mpr j.isLt),
        fun _ j hj ↦ absurd hj (not_le.mpr j.isLt)⟩, fun _ ↦ by simp [he]⟩
    | succ k ih =>
      by_cases hk : k < M i
      · let j₀ : Fin (M i) := ⟨M i - (k + 1), by omega⟩
        have hgt : univ.filter (j₀ < ·) = tailF (M i - k) := by
          ext r; simp only [tailF, mem_filter, mem_univ, true_and, Fin.lt_def, j₀]; omega
        have hins : tailF (M i - (k + 1)) = insert j₀ (tailF (M i - k)) := by
          ext l; simp only [tailF, mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff, j₀]
          omega
        have hnm : j₀ ∉ tailF (M i - k) := by simp only [tailF, mem_filter, mem_univ, j₀]; omega
        have hsplit : ∀ P : Fin (M i) → Prop, (∀ j, M i - (k + 1) ≤ j.val → P j) ↔
            P j₀ ∧ ∀ j, M i - k ≤ j.val → P j := fun P ↦
          ⟨fun h ↦ ⟨h j₀ (by simp [j₀]), fun j hj ↦ h j (by omega)⟩, fun ⟨h0, h1⟩ j hj ↦
            if hjeq : j = j₀ then (hjeq ▸ h0) else h1 j (by simp [Fin.ext_iff, j₀] at hjeq; omega)⟩
        have hstep : (∀ j, M i - k ≤ j.val → p i j = nomaRequiredPower net D i j tau) →
            ((0 ≤ p i j₀ ∧ tau * shannonRate net p i j₀ = D i j₀) ↔
              p i j₀ = nomaRequiredPower net D i j₀ tau) := fun htail_eq ↦ by
          have hint : net.noisePower + tailInterference net p i j₀ =
              (2 : ℝ) ^ ((∑ l ∈ tailF (M i - k), D i l) / (net.bandwidth * tau)) *
                net.noisePower := by rw [tailInterference_apply, hgt]; exact ih.2 htail_eq
          have hden_pos : 0 < net.noisePower + tailInterference net p i j₀ := by
            rw [hint]; exact mul_pos (Real.rpow_pos_of_pos two_pos _) hnet.noisePower_pos
          rw [shannonRate_apply, shannon_step_iff hnet.bandwidth_pos htau
            (hnet.channelGain_pos i j₀) hden_pos (hD j₀), nomaRequiredPower_eq_product, hgt, hint]
        refine ⟨(by rw [hsplit, hsplit]; exact ⟨fun ⟨h0, h1⟩ ↦ ⟨(hstep (ih.1.mp h1)).mp h0,
          ih.1.mp h1⟩, fun ⟨h0, h1⟩ ↦ ⟨(hstep h1).mpr h0, ih.1.mpr h1⟩⟩), fun hall ↦ ?_⟩
        obtain ⟨hj₀, hrest⟩ := (hsplit _).mp hall
        have hpj : p i j₀ * net.channelGain i j₀ = ((2 : ℝ) ^ (D i j₀ / (net.bandwidth * tau)) -
            1) * ((2 : ℝ) ^ ((∑ l ∈ tailF (M i - k), D i l) / (net.bandwidth * tau)) *
              net.noisePower) := by
          rw [hj₀, nomaRequiredPower_eq_product, hgt]; field_simp [(hnet.channelGain_pos i j₀).ne']
        rw [hins, sum_insert hnm, sum_insert hnm, add_div, Real.rpow_add two_pos]
        linarith [ih.2 hrest]
      · have hs : M i - (k + 1) = M i - k := by omega
        simpa [hs] using ih
  have hall := (hrec (M i)).1; simp only [Nat.sub_self, Nat.zero_le, forall_true_left] at hall
  exact forall_and.symm.trans hall
/-- On a valid network with `tau > 0`, `nomaRequiredPower` is monotone in nonnegative `D`. -/
theorem nomaRequiredPower_mono_data {net : MECNetwork N M} (hnet : net.IsValid)
    {D₁ D₂ : ∀ i : Fin N, Fin (M i) → ℝ} {i : Fin N} (hD₁ : ∀ l, 0 ≤ D₁ i l)
    (hDle : ∀ l, D₁ i l ≤ D₂ i l) (j : Fin (M i)) {tau : ℝ} (htau : 0 < tau) :
    nomaRequiredPower net D₁ i j tau ≤ nomaRequiredPower net D₂ i j tau := by
  have hBtau := mul_pos hnet.bandwidth_pos htau
  have hch := div_nonneg zero_le_one (hnet.channelGain_pos i j).le
  rw [nomaRequiredPower_eq_product, nomaRequiredPower_eq_product]
  have hf1_le : (2 : ℝ) ^ (D₁ i j / (net.bandwidth * tau)) - 1 ≤
      (2 : ℝ) ^ (D₂ i j / (net.bandwidth * tau)) - 1 := by
    linarith [Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (div_le_div_of_nonneg_right (hDle j) hBtau.le)]
  have hf2_le := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le
    (by norm_num : (1 : ℝ) ≤ 2) (div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun l (_ : l ∈ univ.filter (j < ·)) ↦ hDle l) hBtau.le))
    hnet.noisePower_pos.le
  have hf1_nn : 0 ≤ (2 : ℝ) ^ (D₁ i j / (net.bandwidth * tau)) - 1 :=
    sub_nonneg.mpr (Real.one_le_rpow (by norm_num) (div_nonneg (hD₁ j) hBtau.le))
  have hf2_nn : 0 ≤ (2 : ℝ) ^ ((∑ l ∈ univ.filter (j < ·), D₁ i l) / (net.bandwidth * tau)) *
      net.noisePower := mul_nonneg (Real.rpow_nonneg two_pos.le _) hnet.noisePower_pos.le
  exact mul_le_mul (mul_le_mul_of_nonneg_left hf1_le hch) hf2_le hf2_nn
    (mul_nonneg hch (hf1_nn.trans hf1_le))
private theorem zero_of_xt_zero {net : MECNetwork N M} {x t : Fin N → ℝ}
    {p d : ∀ i : Fin N, Fin (M i) → ℝ} {i : Fin N} {j : Fin (M i)} {a : ℝ} (ha : 0 ≤ a)
    (hle : a ≤ d i j) (hr : t i * dataRate net x p i j = d i j) (hxt0 : x i * t i = 0) : a = 0 := by
  have hd0 : d i j = 0 := by
    rw [← hr, dataRate_apply]; linear_combination shannonRate net p i j * hxt0
  linarith
private theorem p_eq_noma_of_rate {net : MECNetwork N M} (hnet : net.IsValid) {x t : Fin N → ℝ}
    {p D : ∀ i : Fin N, Fin (M i) → ℝ} {i : Fin N} (hD : ∀ l, 0 ≤ D i l) (hp : ∀ l, 0 ≤ p i l)
    (hr : ∀ l, t i * dataRate net x p i l = D i l) (hxt : 0 < x i * t i) (j : Fin (M i)) :
    p i j = nomaRequiredPower net D i j (x i * t i) :=
  ((noma_rate_eq_iff_nomaRequiredPower hnet hD hxt p).mp
    ⟨hp, fun l ↦ by have h := hr l; rw [dataRate_apply] at h; linarith⟩) j
private noncomputable def canonicalPower (net : MECNetwork N M) (T : ℝ) (tau : Fin N → ℝ)
    (i : Fin N) (j : Fin (M i)) : ℝ :=
  if 0 < tau i then nomaRequiredPower net (minOffloadData net T) i j (tau i) else 0
private theorem canonicalPower_spec {net : MECNetwork N M} (hnet : net.IsValid) (T : ℝ)
    {x t : Fin N → ℝ} (hx : ∀ i, 0 ≤ x i) (ht : ∀ i, 0 ≤ t i)
    (hzero : ∀ i j, x i * t i = 0 → minOffloadData net T i j = 0) (i : Fin N) (j : Fin (M i)) :
    0 ≤ canonicalPower net T (fun r ↦ x r * t r) i j ∧
      t i * dataRate net x (canonicalPower net T (fun r ↦ x r * t r)) i j =
        minOffloadData net T i j := by
  by_cases hxt : 0 < x i * t i
  · have hinv := (noma_rate_eq_iff_nomaRequiredPower hnet (minOffloadData_nonneg net T i) hxt
      (canonicalPower net T (fun r ↦ x r * t r))).mpr fun l ↦ by
      unfold canonicalPower; exact ite_eq_left_iff.mpr fun hc ↦ absurd hxt hc
    exact ⟨hinv.1 j, by rw [dataRate_apply]; linarith [hinv.2 j]⟩
  · have hxt0 := le_antisymm (not_lt.mp hxt) (mul_nonneg (hx i) (ht i))
    refine ⟨by unfold canonicalPower; rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hxt], ?_⟩
    rw [dataRate_apply, hzero i j hxt0]; linear_combination shannonRate net _ i j * hxt0
/-- On a valid network (`0 ≤ T`), fixed-`T` feasibility reduces to `IsTimeFeasibleTP`. -/
theorem exists_originalFeasible_iff_timeFeasibleTP {net : MECNetwork N M} (hnet : net.IsValid)
    {T : ℝ} (hT : 0 ≤ T) : (∃ d x t f p, IsOriginalFeasible net ⟨d, x, t, f, p, T⟩) ↔
      ∃ x t f p, IsTimeFeasibleTP net T x t f p := by
  constructor
  · rintro ⟨d, x, t, f, p, h⟩
    have hD_le : ∀ i j, minOffloadData net T i j ≤ d i j := fun i j ↦
      (localTime_le_and_nonneg_iff_minOffloadData_le hnet T d i j).mp
        ⟨h.local_latency i j, h.d_nonneg i j⟩
    have hzero : ∀ i j, x i * t i = 0 → minOffloadData net T i j = 0 := fun i j ↦
      zero_of_xt_zero (minOffloadData_nonneg net T i j) (hD_le i j) (h.rate_eq i j)
    refine ⟨x, t, f, canonicalPower net T (fun r ↦ x r * t r), fun i j ↦ ?_,
      fun i j hf0 ↦ le_antisymm ((hD_le i j).trans (h.cloud_zero_guard i j hf0).le)
        (minOffloadData_nonneg net T i j),
      fun i j ↦ (canonicalPower_spec hnet T h.x_nonneg h.t_nonneg hzero i j).2, h.sum_x,
      h.sum_f_le, fun i j ↦ (canonicalPower_spec hnet T h.x_nonneg h.t_nonneg hzero i j).1,
      fun i j ↦ ?_, h.x_nonneg, h.t_nonneg, h.f_nonneg⟩
    · have hoff := h.offload_latency i j; rw [offloadTime_apply] at hoff
      linarith [div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hD_le i j) (hnet.cyclesPerBit_pos i j).le) (h.f_nonneg i j)]
    · dsimp only [canonicalPower]; split_ifs with hxt
      · exact (nomaRequiredPower_mono_data hnet (minOffloadData_nonneg net T i) (hD_le i) j
          hxt).trans (p_eq_noma_of_rate hnet (h.d_nonneg i) (h.p_nonneg i) (h.rate_eq i) hxt j ▸
            h.p_le_max i j)
      · exact hnet.maxPower_nonneg i j
  · rintro ⟨x, t, f, p, h⟩
    exact ⟨minOffloadData net T, x, t, f, p,
      fun i j ↦ ((localTime_le_and_nonneg_iff_minOffloadData_le hnet T _ i j).mpr le_rfl).1,
      fun i j ↦ by rw [offloadTime_apply]; exact h.offload_latency i j, h.cloud_zero_guard,
      h.rate_eq, h.sum_x, h.sum_f_le, h.p_nonneg, h.p_le_max, minOffloadData_nonneg net T,
      minOffloadData_le_inputBits hnet hT, h.x_nonneg, h.t_nonneg, h.f_nonneg⟩

/-! ### Minimal Transmission Times (`T_{ij}`, `\bar T_i`) and Convex Reduced Set -/

/-- Zero offloaded data for user `(i, j)` requires zero NOMA transmit power. -/
theorem nomaRequiredPower_of_zero (net : MECNetwork N M)
    {D : ∀ i : Fin N, Fin (M i) → ℝ} {i : Fin N} {j : Fin (M i)} (hD0 : D i j = 0) (tau : ℝ) :
    nomaRequiredPower net D i j tau = 0 := by
  rw [nomaRequiredPower_apply, hD0, zero_div, Real.rpow_zero, sub_self, mul_zero, zero_mul]
/-- When `D i j = 0` and `maxPower i j > 0`, no `tau > 0` solves the max-power equation. -/
theorem not_exists_pos_nomaRequiredPower_eq_of_zero (net : MECNetwork N M)
    {D : ∀ i : Fin N, Fin (M i) → ℝ} {i : Fin N} {j : Fin (M i)} (hD0 : D i j = 0)
    (hP : 0 < net.maxPower i j) :
    ¬ ∃ tau > 0, nomaRequiredPower net D i j tau = net.maxPower i j := by
  rintro ⟨tau, _, h⟩; rw [nomaRequiredPower_of_zero net hD0] at h; linarith
/-- Heterogeneous two-user network (`StrictAnti` channel gains, all parameters positive) where at
`T = maxPureLocalTime net / 2`, user `0` has `minOffloadData = 0` (no positive max-power root)
while user `1` has `minOffloadData > 0`. -/
theorem exists_heterogeneous_zero_minOffloadData :
    ∃ (net : MECNetwork 1 (fun _ ↦ 2)) (T : ℝ),
      net.IsValid ∧ (∀ i, StrictAnti (net.channelGain i)) ∧
      (∀ i j, 0 < net.inputBits i j) ∧ (∀ i j, 0 < net.maxPower i j) ∧
      (∀ i j, 0 < net.cyclesPerBit i j) ∧ (∀ i j, 0 < net.localCap i j) ∧
      (∀ i j, 0 < net.energyPerCycle i j) ∧ 0 < net.cloudCap ∧ net.omega = 1 ∧
      T = maxPureLocalTime net / 2 ∧ 0 < T ∧ T < maxPureLocalTime net ∧
      minOffloadData net T 0 0 = 0 ∧ 0 < minOffloadData net T 0 1 ∧
      ¬ ∃ tau > 0, nomaRequiredPower net (minOffloadData net T) 0 0 tau = net.maxPower 0 0 := by
  let net : MECNetwork 1 (fun _ ↦ 2) := ⟨fun _ j ↦ 1 + 3 * (j.val : ℝ), fun _ _ ↦ 1,
    fun _ _ ↦ 1, fun _ _ ↦ 1, 1, 1, fun _ j ↦ 2 - (j.val : ℝ), 10, fun _ _ ↦ 1, 1⟩
  have hj_le : ∀ j : Fin 2, (j.val : ℝ) ≤ 1 := fun j ↦ by exact_mod_cast Nat.le_of_lt_succ j.isLt
  have hanti : ∀ i : Fin 1, StrictAnti (net.channelGain i) := fun _ j₁ j₂ hlt ↦ by
    have hlt' : (j₁.val : ℝ) < (j₂.val : ℝ) := Nat.cast_lt.mpr (Fin.lt_def.mp hlt)
    dsimp only [net]; linarith
  have hvalid : net.IsValid := ⟨by norm_num, by norm_num, fun _ _ ↦ by norm_num,
    fun _ _ ↦ by norm_num, by norm_num, fun _ j ↦ by dsimp only [net]; linarith [hj_le j],
    fun i ↦ (hanti i).antitone, fun _ j ↦ by dsimp only [net]; positivity, fun _ _ ↦ by norm_num,
    fun _ _ ↦ by norm_num, by norm_num, by norm_num⟩
  have hTmax : maxPureLocalTime net = 4 := le_antisymm
    ((maxPureLocalTime_le_iff net 4).mpr ⟨by norm_num, fun _ j ↦ by
      dsimp only [net]; rw [one_mul, div_one]; linarith [hj_le j]⟩)
    (by
      have h1 := ((maxPureLocalTime_le_iff net (maxPureLocalTime net)).mp le_rfl).2 0 1
      norm_num [net] at h1; exact h1)
  have hD0 : minOffloadData net 2 0 0 = 0 := by rw [minOffloadData_apply]; norm_num [net]
  have hD1 : 0 < minOffloadData net 2 0 1 := by rw [minOffloadData_apply]; norm_num [net]
  exact ⟨net, 2, hvalid, hanti, fun _ j ↦ by dsimp only [net]; positivity,
    fun _ _ ↦ by norm_num, fun _ _ ↦ by norm_num, fun _ _ ↦ by norm_num,
    fun _ _ ↦ by norm_num, by norm_num, rfl, by linarith, by norm_num, by linarith, hD0, hD1,
    not_exists_pos_nomaRequiredPower_eq_of_zero net hD0 (by norm_num [net])⟩
/-- When `0 ≤ D i l` and `0 < D i j`, `nomaRequiredPower` is strictly decreasing on `(0, ∞)`. -/
theorem strictAntiOn_nomaRequiredPower {net : MECNetwork N M} (hnet : net.IsValid)
    {D : ∀ i : Fin N, Fin (M i) → ℝ} {i : Fin N} (hD : ∀ l, 0 ≤ D i l)
    {j : Fin (M i)} (hDj : 0 < D i j) : StrictAntiOn (nomaRequiredPower net D i j) (Set.Ioi 0) := by
  intro tau₁ htau₁ tau₂ htau₂ hlt; simp only [Set.mem_Ioi] at htau₁ htau₂
  rw [nomaRequiredPower_eq_product, nomaRequiredPower_eq_product]
  have hBt₁ := mul_pos hnet.bandwidth_pos htau₁
  have hBt_lt := mul_lt_mul_of_pos_left hlt hnet.bandwidth_pos
  have hch_pos := div_pos zero_lt_one (hnet.channelGain_pos i j)
  have hf1_lt : (2 : ℝ) ^ (D i j / (net.bandwidth * tau₂)) - 1 <
      (2 : ℝ) ^ (D i j / (net.bandwidth * tau₁)) - 1 := by
    linarith [Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
      (div_lt_div_of_pos_left hDj hBt₁ hBt_lt)]
  have hf1_hi := mul_nonneg hch_pos.le (show 0 ≤ (2 : ℝ) ^ (D i j / (net.bandwidth * tau₁)) - 1 by
    linarith [Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 2) (div_pos hDj hBt₁).le])
  have hf2_le := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le
    (by norm_num : (1 : ℝ) ≤ 2) (div_le_div_of_nonneg_left
      (Finset.sum_nonneg fun l (_ : l ∈ univ.filter (j < ·)) ↦ hD l) hBt₁ hBt_lt.le))
    hnet.noisePower_pos.le
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hf1_lt hch_pos)
    (mul_pos (Real.rpow_pos_of_pos two_pos _) hnet.noisePower_pos))
    (mul_le_mul_of_nonneg_left hf2_le hf1_hi)
/-- On a valid network, `nomaRequiredPower net D i j` is continuous on `(0, ∞)`. -/
theorem continuousOn_nomaRequiredPower {net : MECNetwork N M} (hnet : net.IsValid)
    (D : ∀ i : Fin N, Fin (M i) → ℝ) (i : Fin N) (j : Fin (M i)) :
    ContinuousOn (nomaRequiredPower net D i j) (Set.Ioi 0) := by
  have hrpow : ∀ c : ℝ, ContinuousOn (fun tau : ℝ ↦ (2 : ℝ) ^ (c / (net.bandwidth * tau)))
      (Set.Ioi 0) := fun c ↦ ContinuousOn.rpow continuousOn_const
    (continuousOn_const.div (continuousOn_const.mul continuousOn_id)
      fun tau htau ↦ (mul_pos hnet.bandwidth_pos htau).ne') (fun _ _ ↦ Or.inl two_pos.ne')
  exact ContinuousOn.congr ((continuousOn_const.mul ((hrpow (D i j)).sub continuousOn_const)).mul
    ((hrpow (∑ l ∈ univ.filter (j < ·), D i l)).mul continuousOn_const))
    (fun tau _ ↦ nomaRequiredPower_eq_product net D i j tau)
/-- On a valid network (`0 ≤ D i l`, `0 < D i j`, `0 < maxPower i j`), there is a unique `tau > 0`
solving `nomaRequiredPower net D i j tau = net.maxPower i j`. -/
theorem existsUnique_pos_nomaRequiredPower_eq {net : MECNetwork N M} (hnet : net.IsValid)
    {D : ∀ i : Fin N, Fin (M i) → ℝ} {i : Fin N} (hD : ∀ l, 0 ≤ D i l)
    {j : Fin (M i)} (hDj : 0 < D i j) (hP : 0 < net.maxPower i j) :
    ∃! tau : ℝ, 0 < tau ∧ nomaRequiredPower net D i j tau = net.maxPower i j := by
  have hanti := strictAntiOn_nomaRequiredPower hnet hD hDj
  have hB := hnet.bandwidth_pos; have hN0 := hnet.noisePower_pos
  have hch := hnet.channelGain_pos i j; have hch_inv := div_pos zero_lt_one hch
  let z := net.maxPower i j * net.channelGain i j / net.noisePower
  have hz_pos : 0 < z := div_pos (mul_pos hP hch) hN0
  let L₁ := Real.logb 2 (1 + 2 * z); let L₂ := Real.logb 2 (1 + z / 2)
  have hL₁_pos : 0 < L₁ := Real.logb_pos (by norm_num) (by linarith)
  have hL₂_pos : 0 < L₂ := Real.logb_pos (by norm_num) (by linarith)
  have hr₁ : (2 : ℝ) ^ L₁ = 1 + 2 * z := Real.rpow_logb two_pos (by norm_num) (by linarith)
  have hr₂ : (2 : ℝ) ^ L₂ = 1 + z / 2 := Real.rpow_logb two_pos (by norm_num) (by linarith)
  have hL_lt : L₂ < L₁ := lt_of_not_ge fun hle ↦ by
    linarith [Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hle]
  let Dtail := ∑ l ∈ univ.filter (j < ·), D i l
  have hDt_nn : 0 ≤ Dtail := Finset.sum_nonneg fun l _ ↦ hD l
  let S := D i j + Dtail; have hS_pos : 0 < S := add_pos_of_pos_of_nonneg hDj hDt_nn
  let tau_lo := D i j / (net.bandwidth * L₁); let tau_hi := S / (net.bandwidth * L₂)
  have hlo_pos := div_pos hDj (mul_pos hB hL₁_pos)
  have hhi_pos := div_pos hS_pos (mul_pos hB hL₂_pos)
  have hlo_lt_hi : tau_lo < tau_hi := lt_of_lt_of_le
    (div_lt_div_of_pos_left hDj (mul_pos hB hL₂_pos) (mul_lt_mul_of_pos_left hL_lt hB))
    (div_le_div_of_nonneg_right (le_add_of_nonneg_right hDt_nn) (mul_pos hB hL₂_pos).le)
  have hbase : net.maxPower i j = (1 / net.channelGain i j) * z * net.noisePower := by
    dsimp only [z]; field_simp [hch.ne', hN0.ne']
  have hf_lo : net.maxPower i j < nomaRequiredPower net D i j tau_lo := by
    rw [nomaRequiredPower_eq_product, hbase]; change _ < _ * ((2 : ℝ) ^ (Dtail / _) * _)
    have hexp : (2 : ℝ) ^ (D i j / (net.bandwidth * tau_lo)) = 1 + 2 * z := by
      rw [show D i j / (net.bandwidth * tau_lo) = L₁ by
        dsimp only [tau_lo]; field_simp [hB.ne', hL₁_pos.ne'], hr₁]
    have hge1 := Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 2)
      (div_nonneg hDt_nn (mul_pos hB hlo_pos).le)
    linarith [mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left
      (show z < ((2 : ℝ) ^ (D i j / (net.bandwidth * tau_lo)) - 1) *
        (2 : ℝ) ^ (Dtail / (net.bandwidth * tau_lo)) by nlinarith) hch_inv) hN0]
  have hf_hi : nomaRequiredPower net D i j tau_hi < net.maxPower i j := by
    rw [nomaRequiredPower_eq_product, hbase]; change _ * ((2 : ℝ) ^ (Dtail / _) * _) < _
    have hexp : (2 : ℝ) ^ (D i j / (net.bandwidth * tau_hi)) *
        (2 : ℝ) ^ (Dtail / (net.bandwidth * tau_hi)) = 1 + z / 2 := by
      rw [← Real.rpow_add two_pos, ← add_div, show S / (net.bandwidth * tau_hi) = L₂ by
        dsimp only [tau_hi]; field_simp [hB.ne', hL₂_pos.ne'], hr₂]
    have hge1 := Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 2)
      (div_nonneg hDt_nn (mul_pos hB hhi_pos).le)
    linarith [mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left
      (show ((2 : ℝ) ^ (D i j / (net.bandwidth * tau_hi)) - 1) *
        (2 : ℝ) ^ (Dtail / (net.bandwidth * tau_hi)) < z by linarith) hch_inv) hN0]
  have hcont := (continuousOn_nomaRequiredPower hnet D i j).mono
    fun (_ : ℝ) (hx : _ ∈ Set.Icc tau_lo tau_hi) ↦ lt_of_lt_of_le hlo_pos hx.1
  rcases intermediate_value_Ioo' hlo_lt_hi.le hcont ⟨hf_hi, hf_lo⟩ with ⟨tau₀, htau₀, heq₀⟩
  exact ⟨tau₀, ⟨lt_trans hlo_pos htau₀.1, heq₀⟩, fun tau₁ ⟨htau₁, heq₁⟩ ↦
    hanti.injOn htau₁ (lt_trans hlo_pos htau₀.1) (heq₁.trans heq₀.symm)⟩
/-- Minimal required effective transmission duration `T_{ij}` of user `(i, j)` at target `T`. -/
noncomputable def minUserTime (net : MECNetwork N M) (T : ℝ) (i : Fin N) (j : Fin (M i)) : ℝ := by
  classical exact if h : 0 < minOffloadData net T i j ∧
      ∃ tau > 0, nomaRequiredPower net (minOffloadData net T) i j tau = net.maxPower i j
    then Classical.choose h.2 else 0
theorem minUserTime_def (net : MECNetwork N M) (T : ℝ) : minUserTime net T = fun i j ↦ by
    classical exact if h : 0 < minOffloadData net T i j ∧
        ∃ tau > 0, nomaRequiredPower net (minOffloadData net T) i j tau = net.maxPower i j
      then Classical.choose h.2 else 0 := by rfl
/-- Minimal user effective transmission time vanishes whenever `minOffloadData net T i j = 0`. -/
theorem minUserTime_of_minOffloadData_eq_zero (net : MECNetwork N M) {T : ℝ}
    {i : Fin N} {j : Fin (M i)} (hD0 : minOffloadData net T i j = 0) : minUserTime net T i j = 0 :=
  by classical unfold minUserTime; split_ifs with h <;> [linarith [h.1]; rfl]
/-- Minimal user effective transmission time `minUserTime net T i j` is nonnegative. -/
theorem minUserTime_nonneg (net : MECNetwork N M) (T : ℝ) (i : Fin N) (j : Fin (M i)) :
    0 ≤ minUserTime net T i j := by
  classical unfold minUserTime; split_ifs with h <;> [exact (Classical.choose_spec h.2).1.le; rfl]
/-- When `minOffloadData, maxPower > 0`, `minUserTime` is positive and attains `maxPower`. -/
theorem minUserTime_pos_and_eq {net : MECNetwork N M} (hnet : net.IsValid) {T : ℝ} {i : Fin N}
    {j : Fin (M i)} (hDj : 0 < minOffloadData net T i j) (hP : 0 < net.maxPower i j) :
    0 < minUserTime net T i j ∧
      nomaRequiredPower net (minOffloadData net T) i j (minUserTime net T i j) =
        net.maxPower i j := by
  classical obtain ⟨tau, htau, _⟩ :=
    existsUnique_pos_nomaRequiredPower_eq hnet (minOffloadData_nonneg net T i) hDj hP
  unfold minUserTime; split_ifs with hcond
  · exact Classical.choose_spec hcond.2
  · exact False.elim (hcond ⟨hDj, tau, htau.1, htau.2⟩)
/-- On a valid network (`0 < maxPower i j`, `0 < tau`), `nomaRequiredPower ≤ maxPower` holds iff
`minUserTime net T i j ≤ tau`. -/
theorem nomaRequiredPower_le_maxPower_iff {net : MECNetwork N M} (hnet : net.IsValid) {T : ℝ}
    {i : Fin N} {j : Fin (M i)} (hP : 0 < net.maxPower i j) {tau : ℝ} (htau : 0 < tau) :
    nomaRequiredPower net (minOffloadData net T) i j tau ≤ net.maxPower i j ↔
      minUserTime net T i j ≤ tau := by
  rcases (minOffloadData_nonneg net T i j).eq_or_lt with hD0 | hDj
  · rw [nomaRequiredPower_of_zero net hD0.symm, minUserTime_of_minOffloadData_eq_zero net hD0.symm]
    exact ⟨fun _ ↦ htau.le, fun _ ↦ hP.le⟩
  · rcases minUserTime_pos_and_eq hnet hDj hP with ⟨hTpos, hTeq⟩; rw [← hTeq]
    exact (strictAntiOn_nomaRequiredPower hnet (minOffloadData_nonneg net T i) hDj).le_iff_ge
      htau hTpos
/-- Minimal group effective transmission duration `\bar T_i = \max_j T_{ij}` (with floor `0`). -/
noncomputable def minGroupTime (net : MECNetwork N M) (T : ℝ) (i : Fin N) : ℝ :=
  univ.fold max 0 (minUserTime net T i)
theorem minGroupTime_def (net : MECNetwork N M) (T : ℝ) :
    minGroupTime net T = fun i ↦ univ.fold max 0 (minUserTime net T i) := by rfl
@[simp, grind =] theorem minGroupTime_apply (net : MECNetwork N M) (T : ℝ) (i : Fin N) :
    minGroupTime net T i = univ.fold max 0 (minUserTime net T i) := by rfl
/-- `minGroupTime net T i ≤ c` holds iff `0 ≤ c` and `minUserTime net T i j ≤ c` for all `j`. -/
theorem minGroupTime_le_iff (net : MECNetwork N M) (T : ℝ) (i : Fin N) (c : ℝ) :
    minGroupTime net T i ≤ c ↔ 0 ≤ c ∧ ∀ j : Fin (M i), minUserTime net T i j ≤ c := by
  rw [minGroupTime_apply, fold_max_le]; simp
/-- Minimal group effective transmission duration `minGroupTime net T i` is nonnegative. -/
theorem minGroupTime_nonneg (net : MECNetwork N M) (T : ℝ) (i : Fin N) :
    0 ≤ minGroupTime net T i := ((minGroupTime_le_iff net T i _).mp le_rfl).1
/-- Each user duration `minUserTime net T i j` is at most `minGroupTime net T i`. -/
theorem minUserTime_le_minGroupTime (net : MECNetwork N M) (T : ℝ) (i : Fin N) (j : Fin (M i)) :
    minUserTime net T i j ≤ minGroupTime net T i :=
  ((minGroupTime_le_iff net T i _).mp le_rfl).2 j
/-- With positive power caps, `minGroupTime net T i = 0` iff all `minOffloadData net T i j = 0`. -/
theorem minGroupTime_eq_zero_iff {net : MECNetwork N M} (hnet : net.IsValid)
    (hP : ∀ i j, 0 < net.maxPower i j) (T : ℝ) (i : Fin N) :
    minGroupTime net T i = 0 ↔ ∀ j : Fin (M i), minOffloadData net T i j = 0 := by
  refine ⟨fun h0 j ↦ ?_, fun hall ↦ le_antisymm ?_ (minGroupTime_nonneg net T i)⟩
  · rcases (minOffloadData_nonneg net T i j).eq_or_lt with hD0 | hDj
    · exact hD0.symm
    · linarith [(minUserTime_pos_and_eq hnet hDj (hP i j)).1, minUserTime_le_minGroupTime net T i j]
  · exact (minGroupTime_le_iff net T i 0).mpr
      ⟨le_rfl, fun j ↦ by rw [minUserTime_of_minOffloadData_eq_zero net (hall j)]⟩
/-- With positive power caps, `IsTimeFeasibleTP` reduces to `IsTimeFeasibleXF` at `minGroupTime`. -/
theorem timeFeasibleTP_iff_timeFeasibleXF {net : MECNetwork N M} (hnet : net.IsValid)
    (hP : ∀ i j, 0 < net.maxPower i j) (T : ℝ) (x : Fin N → ℝ) (f : ∀ i : Fin N, Fin (M i) → ℝ) :
    (∃ t p, IsTimeFeasibleTP net T x t f p) ↔ IsTimeFeasibleXF net T (minGroupTime net T) x f := by
  constructor
  · rintro ⟨t, p, h⟩
    have hbar_le : ∀ i : Fin N, minGroupTime net T i ≤ x i * t i := fun i ↦ by
      rw [minGroupTime_le_iff]; refine ⟨mul_nonneg (h.x_nonneg i) (h.t_nonneg i), fun j ↦ ?_⟩
      by_cases hxt : 0 < x i * t i
      · exact (nomaRequiredPower_le_maxPower_iff hnet (hP i j) hxt).mp
          (p_eq_noma_of_rate hnet (minOffloadData_nonneg net T i) (h.p_nonneg i) (h.rate_eq i)
            hxt j ▸ h.p_le_max i j)
      · have hxt0 := le_antisymm (not_lt.mp hxt) (mul_nonneg (h.x_nonneg i) (h.t_nonneg i))
        rw [minUserTime_of_minOffloadData_eq_zero net
          (zero_of_xt_zero (minOffloadData_nonneg net T i j) le_rfl (h.rate_eq i j) hxt0), hxt0]
    refine ⟨fun i j ↦ ?_,
      fun i hx0 ↦ le_antisymm (by simpa [hx0] using hbar_le i) (minGroupTime_nonneg net T i),
      h.cloud_zero_guard, h.sum_x, h.sum_f_le, h.x_nonneg, h.f_nonneg⟩
    have hdiv_le : minGroupTime net T i / x i ≤ t i := by
      rcases (h.x_nonneg i).eq_or_lt with hx0 | hxpos
      · rw [← hx0, div_zero]; exact h.t_nonneg i
      · exact (div_le_iff₀ hxpos).mpr (by linarith [hbar_le i])
    linarith [h.offload_latency i j]
  · intro h
    let t := fun i ↦ minGroupTime net T i / x i; let p := canonicalPower net T (fun r ↦ x r * t r)
    have ht_nn : ∀ i, 0 ≤ t i := fun i ↦ div_nonneg (minGroupTime_nonneg net T i) (h.x_nonneg i)
    have hxt_eq : ∀ i, x i * t i = minGroupTime net T i := fun i ↦ by
      rcases (h.x_nonneg i).eq_or_lt with hx0 | hxpos
      · dsimp only [t]; rw [← hx0, zero_mul, h.time_zero_guard i hx0.symm]
      · exact mul_div_cancel₀ (minGroupTime net T i) hxpos.ne'
    have hzero : ∀ i j, x i * t i = 0 → minOffloadData net T i j = 0 := fun i j h0 ↦
      (minGroupTime_eq_zero_iff hnet hP T i).mp (by rw [← hxt_eq i, h0]) j
    refine ⟨t, p, h.offload_latency, h.cloud_zero_guard,
      fun i j ↦ (canonicalPower_spec hnet T h.x_nonneg ht_nn hzero i j).2, h.sum_x, h.sum_f_le,
      fun i j ↦ (canonicalPower_spec hnet T h.x_nonneg ht_nn hzero i j).1,
      fun i j ↦ ?_, h.x_nonneg, ht_nn, h.f_nonneg⟩
    dsimp only [p, canonicalPower]; split_ifs with hxt
    · exact (nomaRequiredPower_le_maxPower_iff hnet (hP i j) hxt).mpr
        (hxt_eq i ▸ minUserTime_le_minGroupTime net T i j)
    · exact (hP i j).le
private theorem div_combo_le {a b c u₁ u₂ : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (hc : 0 ≤ c) (hu₁ : 0 ≤ u₁) (hu₂ : 0 ≤ u₂) (hg₁ : u₁ = 0 → c = 0) (hg₂ : u₂ = 0 → c = 0) :
    c / (a * u₁ + b * u₂) ≤ a * (c / u₁) + b * (c / u₂) := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · simp
  · have hu₁_pos := hu₁.lt_of_ne' fun h0 ↦ hc_pos.ne' (hg₁ h0)
    have hu₂_pos := hu₂.lt_of_ne' fun h0 ↦ hc_pos.ne' (hg₂ h0)
    rw [show a * (c / u₁) + b * (c / u₂) = c * (a * u₂ + b * u₁) / (u₁ * u₂) by
        field_simp [hu₁_pos.ne', hu₂_pos.ne'],
      div_le_div_iff₀ (by positivity) (mul_pos hu₁_pos hu₂_pos), mul_assoc]
    have hid : (a * u₂ + b * u₁) * (a * u₁ + b * u₂) - (a + b) ^ 2 * (u₁ * u₂) =
        a * b * (u₁ - u₂) ^ 2 := by ring
    rw [hab, one_pow, one_mul] at hid
    exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (u₁ - u₂), mul_pos ha hb]) hc_pos.le
/-- On a valid network with `0 ≤ barT i`, the reduced `(x, f)` set `IsTimeFeasibleXF` is convex. -/
theorem convex_timeFeasibleXF {net : MECNetwork N M} (hnet : net.IsValid) (T : ℝ)
    {barT : Fin N → ℝ} (hbarT : ∀ i : Fin N, 0 ≤ barT i) :
    Convex ℝ {xf : (Fin N → ℝ) × (∀ i : Fin N, Fin (M i) → ℝ) |
      IsTimeFeasibleXF net T barT xf.1 xf.2} := by
  rintro ⟨x₁, f₁⟩ h₁ ⟨x₂, f₂⟩ h₂ a b ha hb hab
  rcases ha.eq_or_lt with rfl | ha_pos; · rw [zero_add] at hab; subst hab; simpa using h₂
  rcases hb.eq_or_lt with rfl | hb_pos; · rw [add_zero] at hab; subst hab; simpa using h₁
  change IsTimeFeasibleXF net T barT (fun i ↦ a * x₁ i + b * x₂ i)
    (fun i j ↦ a * f₁ i j + b * f₂ i j)
  refine ⟨fun i j ↦ ?_,
    fun i hx0 ↦ h₁.time_zero_guard i (by nlinarith [h₁.x_nonneg i, h₂.x_nonneg i]),
    fun i j hf0 ↦ h₁.cloud_zero_guard i j (by nlinarith [h₁.f_nonneg i j, h₂.f_nonneg i j]),
    by simp [Finset.sum_add_distrib, ← Finset.mul_sum, h₁.sum_x, h₂.sum_x, hab], ?_,
    fun i ↦ add_nonneg (mul_nonneg ha_pos.le (h₁.x_nonneg i))
      (mul_nonneg hb_pos.le (h₂.x_nonneg i)),
    fun i j ↦ add_nonneg (mul_nonneg ha_pos.le (h₁.f_nonneg i j))
      (mul_nonneg hb_pos.le (h₂.f_nonneg i j))⟩
  · have ht1 := div_combo_le ha_pos hb_pos hab (hbarT i) (h₁.x_nonneg i) (h₂.x_nonneg i)
      (h₁.time_zero_guard i) (h₂.time_zero_guard i)
    have ht2 := div_combo_le ha_pos hb_pos hab
      (mul_nonneg (hnet.cyclesPerBit_pos i j).le (minOffloadData_nonneg net T i j))
      (h₁.f_nonneg i j) (h₂.f_nonneg i j)
      (fun hf0 ↦ by rw [h₁.cloud_zero_guard i j hf0, mul_zero])
      (fun hf0 ↦ by rw [h₂.cloud_zero_guard i j hf0, mul_zero])
    have hsumT : a * T + b * T = T := by linear_combination T * hab
    linarith [mul_le_mul_of_nonneg_left (h₁.offload_latency i j) ha_pos.le,
      mul_le_mul_of_nonneg_left (h₂.offload_latency i j) hb_pos.le]
  · simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hsumF : a * net.cloudCap + b * net.cloudCap = net.cloudCap := by
      linear_combination net.cloudCap * hab
    linarith [mul_le_mul_of_nonneg_left h₁.sum_f_le ha_pos.le,
      mul_le_mul_of_nonneg_left h₂.sum_f_le hb_pos.le]
/-- Three-user counterexample with strictly decreasing channel gains and strictly positive physical
parameters showing `f_{i0} + f_{i1} ≤ F` breaks equivalence when `M_0 = 3`. -/
theorem not_equiv_twoUserCloudCap_of_threeUsers :
    ∃ (net : MECNetwork 1 (fun _ ↦ 3)) (x : Fin 1 → ℝ) (f : Fin 1 → Fin 3 → ℝ),
      net.IsValid ∧ (∀ i, StrictAnti (net.channelGain i)) ∧
      (∀ i j, 0 < net.inputBits i j) ∧ (∀ i j, 0 < net.energyPerCycle i j) ∧
      (∀ i j, 0 < net.maxPower i j) ∧
      (∀ i j, minGroupTime net 1 i / x i +
        net.cyclesPerBit i j * minOffloadData net 1 i j / f i j ≤ 1) ∧
      (∑ i : Fin 1, x i = 1) ∧ (∑ i : Fin 1, (f i 0 + f i 1) ≤ net.cloudCap) ∧
      (∀ i, 0 ≤ x i) ∧ (∀ i j, 0 ≤ f i j) ∧ ¬ ∃ t p, IsTimeFeasibleTP net 1 x t f p := by
  let net : MECNetwork 1 (fun _ ↦ 3) :=
    ⟨fun _ _ ↦ 2, fun _ _ ↦ 1, fun _ _ ↦ 1, fun _ _ ↦ 1, 1, 1,
      fun _ j ↦ 3 - (j.val : ℝ), 4, fun _ _ ↦ 200, 1⟩
  have hj_le : ∀ j : Fin 3, (j.val : ℝ) ≤ 2 := fun j ↦ by
    exact_mod_cast Nat.le_of_lt_succ j.isLt
  have hanti : ∀ i : Fin 1, StrictAnti (net.channelGain i) := fun _ j₁ j₂ hlt ↦ by
    have hlt' : (j₁.val : ℝ) < (j₂.val : ℝ) := Nat.cast_lt.mpr (Fin.lt_def.mp hlt)
    dsimp only [net]; linarith
  have hvalid : net.IsValid :=
    ⟨by norm_num, by norm_num, fun _ _ ↦ by norm_num, fun _ _ ↦ by norm_num, by norm_num,
      fun _ j ↦ by dsimp only [net]; linarith [hj_le j], fun i ↦ (hanti i).antitone,
      fun _ _ ↦ by norm_num, fun _ _ ↦ by norm_num, fun _ _ ↦ by norm_num,
      by norm_num, by norm_num⟩
  have hD : ∀ j : Fin 3, minOffloadData net 1 0 j = 1 := fun j ↦ by
    rw [minOffloadData_apply]; norm_num [net]
  have hnoise : net.noisePower = 1 := by rw [MECNetwork.noisePower_eq]; norm_num [net]
  have hbar : minGroupTime net 1 0 ≤ 1 / 2 := by
    rw [minGroupTime_le_iff]; refine ⟨by norm_num, fun j ↦
      (nomaRequiredPower_le_maxPower_iff hvalid (by norm_num [net]) (by norm_num)).mp ?_⟩
    rw [nomaRequiredPower_eq_product, hD j, hnoise, show net.bandwidth = 1 from rfl,
      show net.maxPower 0 j = 200 from rfl, mul_one]
    have hch_le : 1 / net.channelGain 0 j ≤ 1 :=
      div_le_one_of_le₀ (by dsimp only [net]; linarith [hj_le j]) (hvalid.channelGain_pos 0 j).le
    have hsum_le : ∑ l ∈ univ.filter (j < ·), minOffloadData net 1 0 l ≤ 3 :=
      (Finset.sum_le_univ_sum_of_nonneg fun l ↦ minOffloadData_nonneg net 1 0 l).trans
        (by rw [Fin.sum_univ_three, hD 0, hD 1, hD 2]; norm_num)
    have hexp_le : (2 : ℝ) ^ ((∑ l ∈ univ.filter (j < ·), minOffloadData net 1 0 l) /
        (1 * (1 / 2 : ℝ))) ≤ (2 : ℝ) ^ (6 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (by rw [one_mul, div_le_iff₀ (by norm_num)]; linarith)
    have h2 : (2 : ℝ) ^ (1 / (1 * (1 / 2 : ℝ))) - 1 = 3 := by norm_num
    have h6 : (2 : ℝ) ^ (6 : ℝ) = 64 := by norm_num
    have hrpow_nn : 0 ≤ (2 : ℝ) ^ ((∑ l ∈ univ.filter (j < ·), minOffloadData net 1 0 l) /
        (1 * (1 / 2 : ℝ))) := Real.rpow_nonneg two_pos.le _
    rw [h2]; nlinarith
  refine ⟨net, fun _ ↦ 1, fun _ _ ↦ 2, hvalid, hanti, fun _ _ ↦ by norm_num [net],
    fun _ _ ↦ by norm_num [net], fun _ _ ↦ by norm_num [net], fun i j ↦ by
      rw [Subsingleton.elim i 0, hD j, show net.cyclesPerBit 0 j = 1 from rfl]; linarith,
    by simp, by norm_num [net], fun _ ↦ by norm_num, fun _ _ ↦ by norm_num, fun ⟨_, _, htp⟩ ↦ ?_⟩
  have hsum := htp.sum_f_le; norm_num [Fin.sum_univ_three, net] at hsum

/-! ### Closed-Form Feasibility Conditions via Cauchy-Schwarz and Lagrangian Witness -/

/-- Total required edge cloud CPU cycles `∑_j C_{ij} D_{ij}` in group `i` at target time `T`. -/
noncomputable def groupCloudCycles (net : MECNetwork N M) (T : ℝ) (i : Fin N) : ℝ :=
  ∑ j : Fin (M i), net.cyclesPerBit i j * minOffloadData net T i j
theorem groupCloudCycles_def (net : MECNetwork N M) (T : ℝ) : groupCloudCycles net T =
    fun i ↦ ∑ j : Fin (M i), net.cyclesPerBit i j * minOffloadData net T i j := by rfl
@[simp, grind =] theorem groupCloudCycles_apply (net : MECNetwork N M) (T : ℝ) (i : Fin N) :
    groupCloudCycles net T i =
      ∑ j : Fin (M i), net.cyclesPerBit i j * minOffloadData net T i j := by rfl
/-- Closed-form minimal edge cloud CPU capacity demand at completion time `T` and `barT`. -/
noncomputable def minCloudCapDemand (net : MECNetwork N M) (T : ℝ) (barT : Fin N → ℝ) : ℝ :=
  (∑ i : Fin N, Real.sqrt (barT i * groupCloudCycles net T i)) ^ 2 /
      (T * (T - ∑ i : Fin N, barT i)) +
    ∑ i : Fin N, ∑ j : Fin (M i), net.cyclesPerBit i j * minOffloadData net T i j / T
theorem minCloudCapDemand_def (net : MECNetwork N M) (T : ℝ) : minCloudCapDemand net T = fun barT ↦
    (∑ i : Fin N, Real.sqrt (barT i * groupCloudCycles net T i)) ^ 2 /
        (T * (T - ∑ i : Fin N, barT i)) +
      ∑ i : Fin N, ∑ j : Fin (M i), net.cyclesPerBit i j * minOffloadData net T i j / T := by rfl
@[simp, grind =] theorem minCloudCapDemand_apply (net : MECNetwork N M) (T : ℝ) (barT : Fin N → ℝ) :
    minCloudCapDemand net T barT =
      (∑ i : Fin N, Real.sqrt (barT i * groupCloudCycles net T i)) ^ 2 /
          (T * (T - ∑ i : Fin N, barT i)) +
        ∑ i : Fin N, ∑ j : Fin (M i), net.cyclesPerBit i j * minOffloadData net T i j / T := by rfl
private theorem barT_le_T_mul_x {net : MECNetwork N M} (hnet : net.IsValid) {T : ℝ} (hT : 0 ≤ T)
    {barT x : Fin N → ℝ} {f : ∀ i : Fin N, Fin (M i) → ℝ}
    (hbarT_empty : ∀ i : Fin N, M i = 0 → barT i = 0)
    (hfeas : IsTimeFeasibleXF net T barT x f) (i : Fin N) : barT i ≤ T * x i := by
  rcases Nat.eq_zero_or_pos (M i) with hm0 | hmpos
  · rw [hbarT_empty i hm0]; exact mul_nonneg hT (hfeas.x_nonneg i)
  · rcases (hfeas.x_nonneg i).eq_or_lt with hx0 | hxpos
    · rw [← hx0, mul_zero, hfeas.time_zero_guard i hx0.symm]
    · let j : Fin (M i) := ⟨0, hmpos⟩
      have hdiv := div_nonneg (mul_nonneg (hnet.cyclesPerBit_pos i j).le
        (minOffloadData_nonneg net T i j)) (hfeas.f_nonneg i j)
      exact (div_le_iff₀ hxpos).mp (by linarith [hfeas.offload_latency i j])
private theorem barT_lt_T_mul_x_of_pos {net : MECNetwork N M} (hnet : net.IsValid) {T : ℝ}
    {barT x : Fin N → ℝ} {f : ∀ i : Fin N, Fin (M i) → ℝ} (hfeas : IsTimeFeasibleXF net T barT x f)
    {i : Fin N} {j : Fin (M i)} (hDj : 0 < minOffloadData net T i j) (hbari : 0 < barT i) :
    0 < T ∧ 0 < x i ∧ barT i < T * x i := by
  have hxi := (hfeas.x_nonneg i).lt_of_ne' fun h0 ↦ hbari.ne' (hfeas.time_zero_guard i h0)
  have hfi := (hfeas.f_nonneg i j).lt_of_ne' fun h0 ↦ hDj.ne' (hfeas.cloud_zero_guard i j h0)
  have h2 := div_pos (mul_pos (hnet.cyclesPerBit_pos i j) hDj) hfi
  have hlt_div : barT i / x i < T := by linarith [hfeas.offload_latency i j]
  exact ⟨lt_trans (div_pos hbari hxi) hlt_div, hxi, (div_lt_iff₀ hxi).mp hlt_div⟩
/-- On a valid network, any feasible `(x, f)` with some `minOffloadData > 0` strictly satisfies
`∑_i barT_i < T`. -/
theorem sum_barT_lt_T_of_timeFeasibleXF {net : MECNetwork N M} (hnet : net.IsValid) {T : ℝ}
    {barT : Fin N → ℝ} (hbarT_empty : ∀ i : Fin N, M i = 0 → barT i = 0)
    (hbarT_pos : ∀ (i : Fin N) (j : Fin (M i)), 0 < minOffloadData net T i j → 0 < barT i)
    {x : Fin N → ℝ} {f : ∀ i : Fin N, Fin (M i) → ℝ} (hfeas : IsTimeFeasibleXF net T barT x f)
    (hpos : ∃ (i : Fin N) (j : Fin (M i)), 0 < minOffloadData net T i j) :
    ∑ i : Fin N, barT i < T := by
  rcases hpos with ⟨i₀, j₀, hDj₀⟩
  obtain ⟨hT_pos, _, hlt₀⟩ := barT_lt_T_mul_x_of_pos hnet hfeas hDj₀ (hbarT_pos i₀ j₀ hDj₀)
  calc ∑ i : Fin N, barT i < ∑ i : Fin N, T * x i :=
        Finset.sum_lt_sum (fun i _ ↦ barT_le_T_mul_x hnet hT_pos.le hbarT_empty hfeas i)
          ⟨i₀, mem_univ i₀, hlt₀⟩
    _ = T := by rw [← Finset.mul_sum, hfeas.sum_x, mul_one]
/-- On a valid network with `0 < N` and `∑_i barT_i < T`, `IsTimeFeasibleXF net T barT` is nonempty
iff `minCloudCapDemand net T barT ≤ net.cloudCap`. -/
theorem timeFeasibleXF_nonempty_iff (hN : 0 < N) {net : MECNetwork N M} (hnet : net.IsValid)
    {T : ℝ} {barT : Fin N → ℝ} (hbarT : ∀ i : Fin N, 0 ≤ barT i)
    (hbarT_empty : ∀ i : Fin N, M i = 0 → barT i = 0)
    (hbarT_pos : ∀ (i : Fin N) (j : Fin (M i)), 0 < minOffloadData net T i j → 0 < barT i)
    (hsum_lt : ∑ i : Fin N, barT i < T) :
    (∃ x f, IsTimeFeasibleXF net T barT x f) ↔ minCloudCapDemand net T barT ≤ net.cloudCap := by
  have hT_pos := lt_of_le_of_lt (Finset.sum_nonneg fun i _ ↦ hbarT i) hsum_lt
  let Δ := T - ∑ i, barT i; have hΔ_pos : 0 < Δ := sub_pos.mpr hsum_lt
  let A := groupCloudCycles net T
  have hA_nn : ∀ i, 0 ≤ A i := fun i ↦ Finset.sum_nonneg fun j _ ↦
    mul_nonneg (hnet.cyclesPerBit_pos i j).le (minOffloadData_nonneg net T i j)
  have hA_pos_j : ∀ i, 0 < A i → ∃ j₀, 0 < minOffloadData net T i j₀ := fun i hAi ↦ by
    dsimp only [A] at hAi; rw [groupCloudCycles_apply, ← Finset.sum_const_zero] at hAi
    rcases Finset.exists_lt_of_sum_lt hAi with ⟨j₀, _, hj₀⟩
    exact ⟨j₀, pos_of_mul_pos_right hj₀ (hnet.cyclesPerBit_pos i j₀).le⟩
  have hA_div : ∀ i, ∑ j, net.cyclesPerBit i j * minOffloadData net T i j / T = A i / T := fun i ↦
    by dsimp only [A]; rw [groupCloudCycles_apply]; simp only [div_eq_mul_inv, ← Finset.sum_mul]
  constructor
  · rintro ⟨x, f, hfeas⟩; let u := fun i ↦ T * x i - barT i
    have hu_nn : ∀ i, 0 ≤ u i := fun i ↦
      sub_nonneg.mpr (barT_le_T_mul_x hnet hT_pos.le hbarT_empty hfeas i)
    have hu_pos : ∀ i, 0 < A i → 0 < u i := fun i hAi ↦ by
      rcases hA_pos_j i hAi with ⟨j₀, hDj₀⟩
      exact sub_pos.mpr (barT_lt_T_mul_x_of_pos hnet hfeas hDj₀ (hbarT_pos i j₀ hDj₀)).2.2
    have hf_lower : ∀ i, A i / T + barT i * A i / (T * u i) ≤ ∑ j, f i j := fun i ↦ by
      rcases (hA_nn i).eq_or_lt with hAi0 | hAi
      · rw [← hAi0]; simp only [zero_div, mul_zero, add_zero]
        exact Finset.sum_nonneg fun j _ ↦ hfeas.f_nonneg i j
      · have hui := hu_pos i hAi
        have hxi : 0 < x i := by have := hbarT i; dsimp [u] at hui; nlinarith
        have hsum_j : A i * x i / u i ≤ ∑ j : Fin (M i), f i j := by
          rw [show A i * x i / u i =
              ∑ j, net.cyclesPerBit i j * minOffloadData net T i j * x i / u i by
            dsimp only [A]; rw [groupCloudCycles_apply]; simp only [div_eq_mul_inv, Finset.sum_mul]]
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rcases (minOffloadData_nonneg net T i j).eq_or_lt with hD0 | hDj
          · rw [← hD0, mul_zero, zero_mul, zero_div]; exact hfeas.f_nonneg i j
          · have hfj := (hfeas.f_nonneg i j).lt_of_ne' fun h0 ↦
              hDj.ne' (hfeas.cloud_zero_guard i j h0)
            have hle : net.cyclesPerBit i j * minOffloadData net T i j / f i j ≤ u i / x i := by
              dsimp only [u]; rw [sub_div, mul_div_cancel_right₀ T hxi.ne']
              linarith [hfeas.offload_latency i j]
            rw [div_le_iff₀ hui]; linarith [(div_le_div_iff₀ hfj hxi).mp hle]
        rwa [show A i / T + barT i * A i / (T * u i) = A i * x i / u i by
          field_simp [hT_pos.ne', hui.ne']; dsimp only [u]; ring]
    have hcs : (∑ i, Real.sqrt (barT i * A i)) ^ 2 ≤ (∑ i, barT i * A i / u i) * Δ := by
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq univ
        (fun i ↦ Real.sqrt (barT i * A i) / Real.sqrt (u i)) (fun i ↦ Real.sqrt (u i))
      have hlhs : ∑ i, (Real.sqrt (barT i * A i) / Real.sqrt (u i)) * Real.sqrt (u i) =
          ∑ i, Real.sqrt (barT i * A i) := Finset.sum_congr rfl fun i _ ↦ by
        rcases (hA_nn i).eq_or_lt with hAi0 | hAi
        · rw [← hAi0]; simp
        · exact div_mul_cancel₀ _ (Real.sqrt_ne_zero'.mpr (hu_pos i hAi))
      have hr1 : ∑ i, (Real.sqrt (barT i * A i) / Real.sqrt (u i)) ^ 2 =
          ∑ i, barT i * A i / u i := Finset.sum_congr rfl fun i _ ↦ by
        rcases (hA_nn i).eq_or_lt with hAi0 | hAi
        · rw [← hAi0]; simp
        · rw [div_pow, Real.sq_sqrt (mul_nonneg (hbarT i) hAi.le), Real.sq_sqrt (hu_pos i hAi).le]
      have hr2 : ∑ i, (Real.sqrt (u i)) ^ 2 = Δ :=
        (Finset.sum_congr rfl fun i _ ↦ Real.sq_sqrt (hu_nn i)).trans (by
          dsimp only [u, Δ]; rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hfeas.sum_x, mul_one])
      rwa [hlhs, hr1, hr2] at h1
    have hdiv_T : ∀ i, barT i * A i / (T * u i) = (barT i * A i / u i) / T := fun i ↦ by
      rw [mul_comm T, ← div_div]
    have hterm1 : (∑ i, Real.sqrt (barT i * A i)) ^ 2 / (T * Δ) ≤
        ∑ i, barT i * A i / (T * u i) := by
      simp_rw [hdiv_T, div_eq_mul_inv, ← Finset.sum_mul, ← div_eq_mul_inv]
      rw [div_le_div_iff₀ (mul_pos hT_pos hΔ_pos) hT_pos]
      linarith [mul_le_mul_of_nonneg_right hcs hT_pos.le]
    have hstep1 : minCloudCapDemand net T barT ≤ ∑ i, (A i / T + barT i * A i / (T * u i)) := by
      rw [minCloudCapDemand_apply, Finset.sum_add_distrib]; simp_rw [hA_div]; linarith
    exact (hstep1.trans (Finset.sum_le_sum fun i _ ↦ hf_lower i)).trans hfeas.sum_f_le
  · intro hcap
    by_cases hall0 : ∀ i j, minOffloadData net T i j = 0
    · let x := fun i ↦ (barT i + Δ / (N : ℝ)) / T
      have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      have hx_pos : ∀ i, 0 < x i := fun i ↦
        div_pos (add_pos_of_nonneg_of_pos (hbarT i) (div_pos hΔ_pos hN_pos)) hT_pos
      refine ⟨x, 0, fun i j ↦ ?_, fun i hx0 ↦ absurd hx0 (hx_pos i).ne', fun i j _ ↦ hall0 i j,
        ?_, by simpa using hnet.cloudCap_pos.le, fun i ↦ (hx_pos i).le, fun _ _ ↦ le_rfl⟩
      · simp only [Pi.zero_apply, hall0 i j, mul_zero, zero_div, add_zero]
        exact (div_le_iff₀ (hx_pos i)).mpr (by
          dsimp only [x]; rw [mul_div_cancel₀ _ hT_pos.ne']; linarith [div_pos hΔ_pos hN_pos])
      · dsimp only [x, Δ]; simp only [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hN_pos.ne', hT_pos.ne']; ring
    · push Not at hall0; rcases hall0 with ⟨i₀, j₀, hne₀⟩
      let W := ∑ i, Real.sqrt (barT i * A i)
      have hA_of_D : ∀ i j, 0 < minOffloadData net T i j → 0 < A i := fun i j hDj ↦
        Finset.sum_pos'
          (fun l _ ↦ mul_nonneg (hnet.cyclesPerBit_pos i l).le (minOffloadData_nonneg net T i l))
          ⟨j, mem_univ j, mul_pos (hnet.cyclesPerBit_pos i j) hDj⟩
      have hDj₀ := (minOffloadData_nonneg net T i₀ j₀).lt_of_ne' hne₀
      have hW_pos : 0 < W := lt_of_lt_of_le
        (Real.sqrt_pos.mpr (mul_pos (hbarT_pos i₀ j₀ hDj₀) (hA_of_D i₀ j₀ hDj₀)))
        (Finset.single_le_sum (f := fun k ↦ Real.sqrt (barT k * A k))
          (fun _ _ ↦ Real.sqrt_nonneg _) (mem_univ i₀))
      let u := fun i ↦ Δ * Real.sqrt (barT i * A i) / W; let x := fun i ↦ (barT i + u i) / T
      let f := fun i j ↦ net.cyclesPerBit i j * minOffloadData net T i j * x i / u i
      have hu_nn : ∀ i, 0 ≤ u i := fun i ↦
        div_nonneg (mul_nonneg hΔ_pos.le (Real.sqrt_nonneg _)) hW_pos.le
      have hx_nn : ∀ i, 0 ≤ x i := fun i ↦ div_nonneg (add_nonneg (hbarT i) (hu_nn i)) hT_pos.le
      have hx_sub : ∀ i, T * x i - barT i = u i := fun i ↦ by
        dsimp [x]; field_simp [hT_pos.ne']; ring
      have hpos_i : ∀ i, 0 < A i → 0 < barT i ∧ 0 < u i ∧ 0 < x i := fun i hAi ↦ by
        rcases hA_pos_j i hAi with ⟨j₁, hDj₁⟩; have hbi := hbarT_pos i j₁ hDj₁
        have hui := div_pos (mul_pos hΔ_pos (Real.sqrt_pos.mpr (mul_pos hbi hAi))) hW_pos
        exact ⟨hbi, hui, div_pos (add_pos hbi hui) hT_pos⟩
      refine ⟨x, f, fun i j ↦ ?_, fun i hx0 ↦ ?_, fun i j hf0 ↦ ?_, ?_, ?_, hx_nn,
        fun i j ↦ div_nonneg (mul_nonneg (mul_nonneg (hnet.cyclesPerBit_pos i j).le
          (minOffloadData_nonneg net T i j)) (hx_nn i)) (hu_nn i)⟩
      · rcases (minOffloadData_nonneg net T i j).eq_or_lt with hD0 | hDj
        · dsimp only [f]; rw [← hD0, mul_zero, zero_mul, zero_div, add_zero]
          rcases (hbarT i).eq_or_lt with hb0 | hbp
          · rw [← hb0, zero_div]; exact hT_pos.le
          · exact (div_le_iff₀ (div_pos (add_pos_of_pos_of_nonneg hbp (hu_nn i)) hT_pos)).mpr
              (by linarith [hx_sub i, hu_nn i])
        · obtain ⟨_, hui, hxi⟩ := hpos_i i (hA_of_D i j hDj); dsimp only [f]
          rw [show net.cyclesPerBit i j * minOffloadData net T i j /
              (net.cyclesPerBit i j * minOffloadData net T i j * x i / u i) = u i / x i by
            field_simp [(hnet.cyclesPerBit_pos i j).ne', hDj.ne', hxi.ne', hui.ne'], ← hx_sub i,
            sub_div, mul_div_cancel_right₀ T hxi.ne']; linarith
      · dsimp only [x] at hx0
        linarith [(div_eq_zero_iff.mp hx0).resolve_right hT_pos.ne', hbarT i, hu_nn i]
      · by_contra hne; have hDj := (minOffloadData_nonneg net T i j).lt_of_ne' hne
        obtain ⟨_, hui, hxi⟩ := hpos_i i (hA_of_D i j hDj); dsimp only [f] at hf0
        linarith [show 0 < net.cyclesPerBit i j * minOffloadData net T i j * x i / u i from
          div_pos (mul_pos (mul_pos (hnet.cyclesPerBit_pos i j) hDj) hxi) hui]
      · have hsum_u : ∑ i, u i = Δ := by
          dsimp only [u]; simp only [div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum]
          exact mul_inv_cancel_right₀ hW_pos.ne' Δ
        dsimp only [x]; simp only [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib]
        rw [hsum_u]; dsimp only [Δ]; field_simp [hT_pos.ne']; ring
      · have hrow : ∀ i, ∑ j, f i j = A i / T + Real.sqrt (barT i * A i) * W / (T * Δ) := fun i ↦ by
          have hsum_f : ∑ j, f i j = A i * x i / u i := by
            dsimp only [f, A]; rw [groupCloudCycles_apply]; simp only [div_eq_mul_inv, sum_mul]
          rw [hsum_f]; rcases (hA_nn i).eq_or_lt with hAi0 | hAi
          · rw [← hAi0]; simp
          · obtain ⟨hbi, hui, _⟩ := hpos_i i hAi; have hsq_i := Real.sqrt_pos.mpr (mul_pos hbi hAi)
            rw [show A i * x i / u i = A i / T + barT i * A i / (T * u i) by
              field_simp [hT_pos.ne', hui.ne']; rw [← hx_sub i]; ring]; dsimp only [u]; congr 1
            field_simp [hT_pos.ne', hΔ_pos.ne', hsq_i.ne', hW_pos.ne']
            rw [Real.sq_sqrt (mul_nonneg hbi.le hAi.le)]
        have htot : ∑ i, ∑ j, f i j = minCloudCapDemand net T barT := by
          simp_rw [hrow, Finset.sum_add_distrib, ← hA_div]; rw [minCloudCapDemand_apply]
          have h1 : ∑ i, Real.sqrt (barT i * A i) * W / (T * Δ) = W ^ 2 / (T * Δ) := by
            simp only [div_eq_mul_inv, ← Finset.sum_mul]
            change W * W * (T * Δ)⁻¹ = W ^ 2 / (T * Δ); ring
          rw [h1]; ring
        rwa [htot]
/-- On a valid network (`0 < N`, positive power caps, `0 ≤ T`), `IsTimeFeasibleXF` at
`minGroupTime net T` is nonempty iff all `minOffloadData = 0` or `∑_i minGroupTime < T` with
`minCloudCapDemand ≤ cloudCap`. -/
theorem timeFeasibleXF_minGroupTime_nonempty_iff (hN : 0 < N) {net : MECNetwork N M}
    (hnet : net.IsValid) (hP : ∀ i j, 0 < net.maxPower i j) {T : ℝ} (hT : 0 ≤ T) :
    (∃ x f, IsTimeFeasibleXF net T (minGroupTime net T) x f) ↔
      (∀ i j, minOffloadData net T i j = 0) ∨ (∑ i : Fin N, minGroupTime net T i < T ∧
        minCloudCapDemand net T (minGroupTime net T) ≤ net.cloudCap) := by
  have hbar_empty : ∀ i : Fin N, M i = 0 → minGroupTime net T i = 0 := fun i hm0 ↦
    le_antisymm ((minGroupTime_le_iff net T i 0).mpr ⟨le_rfl, fun j ↦ absurd j.isLt (by omega)⟩)
      (minGroupTime_nonneg net T i)
  have hbar_pos : ∀ i j, 0 < minOffloadData net T i j → 0 < minGroupTime net T i := fun i j hDj ↦
    lt_of_lt_of_le (minUserTime_pos_and_eq hnet hDj (hP i j)).1
      (minUserTime_le_minGroupTime net T i j)
  constructor
  · rintro ⟨x, f, hfeas⟩; by_cases hall : ∀ i j, minOffloadData net T i j = 0
    · exact Or.inl hall
    · push Not at hall; rcases hall with ⟨i₀, j₀, hne⟩
      have hlt := sum_barT_lt_T_of_timeFeasibleXF hnet hbar_empty hbar_pos hfeas
        ⟨i₀, j₀, (minOffloadData_nonneg net T i₀ j₀).lt_of_ne' hne⟩
      exact Or.inr ⟨hlt, (timeFeasibleXF_nonempty_iff hN hnet (minGroupTime_nonneg net T)
        hbar_empty hbar_pos hlt).mp ⟨x, f, hfeas⟩⟩
  · rintro (hall | ⟨hlt, hcap⟩)
    · have hN_ne : (N : ℝ) ≠ 0 := (Nat.cast_ne_zero (R := ℝ)).mpr hN.ne'
      have hbar0 := fun i ↦ (minGroupTime_eq_zero_iff hnet hP T i).mpr (hall i)
      exact ⟨fun _ ↦ 1 / (N : ℝ), 0, fun i j ↦ by rw [hbar0 i, hall i j]; simp [hT],
        fun i _ ↦ hbar0 i, fun i j _ ↦ hall i j, by simp [hN_ne],
        by simpa using hnet.cloudCap_pos.le, fun _ ↦ by positivity, fun _ _ ↦ le_rfl⟩
    · exact (timeFeasibleXF_nonempty_iff hN hnet (minGroupTime_nonneg net T)
        hbar_empty hbar_pos hlt).mpr hcap

/-! ### End-to-End Fixed-`T` Feasibility and Bisection Convergence -/

/-- Predicate expressing that the original problem admits a feasible allocation at time `T`. -/
def IsCompletionTimeFeasible (net : MECNetwork N M) (T : ℝ) : Prop :=
  ∃ d x t f p, IsOriginalFeasible net ⟨d, x, t, f, p, T⟩
theorem isCompletionTimeFeasible_def (net : MECNetwork N M) : IsCompletionTimeFeasible net =
    fun T ↦ ∃ d x t f p, IsOriginalFeasible net ⟨d, x, t, f, p, T⟩ := by rfl
@[simp, grind =] theorem isCompletionTimeFeasible_iff (net : MECNetwork N M) (T : ℝ) :
    IsCompletionTimeFeasible net T ↔ ∃ d x t f p, IsOriginalFeasible net ⟨d, x, t, f, p, T⟩ :=
  Iff.rfl
/-- Closed-form decision criterion for fixed-`T` feasibility (`0 < N`, `maxPower > 0`, `0 ≤ T`). -/
theorem isCompletionTimeFeasible_iff_closedForm (hN : 0 < N) {net : MECNetwork N M}
    (hnet : net.IsValid) (hP : ∀ i j, 0 < net.maxPower i j) {T : ℝ} (hT : 0 ≤ T) :
    IsCompletionTimeFeasible net T ↔ (∀ i j, minOffloadData net T i j = 0) ∨
      (∑ i : Fin N, minGroupTime net T i < T ∧
        minCloudCapDemand net T (minGroupTime net T) ≤ net.cloudCap) := by
  rw [isCompletionTimeFeasible_iff, exists_originalFeasible_iff_timeFeasibleTP hnet hT]
  have heq : (∃ x t f p, IsTimeFeasibleTP net T x t f p) ↔
      ∃ x f, IsTimeFeasibleXF net T (minGroupTime net T) x f :=
    ⟨fun ⟨x, t, f, p, h⟩ ↦ ⟨x, f, (timeFeasibleTP_iff_timeFeasibleXF hnet hP T x f).mp ⟨t, p, h⟩⟩,
      fun ⟨x, f, h⟩ ↦ let ⟨t, p, htp⟩ := (timeFeasibleTP_iff_timeFeasibleXF hnet hP T x f).mpr h
        ⟨x, t, f, p, htp⟩⟩
  rw [heq, timeFeasibleXF_minGroupTime_nonempty_iff hN hnet hP hT]
/-- Concrete valid single-user network (`0 < R, 0 < P, 0 < F, ω = 1`) at `T = 1` where `(23)`
(`∑_i \bar T_i ≤ T`) holds at equality `∑_i \bar T_i = 1`, the numerator of `(24)`'s first term
is strictly positive while its denominator `T * (T - ∑_i \bar T_i)` vanishes (and the finite cloud
term satisfies `≤ F`), `0 < minOffloadData`, and `¬ IsCompletionTimeFeasible net 1`. -/
theorem not_equiv_literal_lemma6_of_eq_sum_barT :
    ∃ (net : MECNetwork 1 (fun _ ↦ 1)),
      net.IsValid ∧ (∀ i j, 0 < net.inputBits i j) ∧ (∀ i j, 0 < net.maxPower i j) ∧
      0 < net.cloudCap ∧ net.omega = 1 ∧ (∑ i : Fin 1, minGroupTime net 1 i = 1) ∧
      0 < (∑ i : Fin 1, Real.sqrt (minGroupTime net 1 i * groupCloudCycles net 1 i)) ^ 2 ∧
      1 * (1 - ∑ i : Fin 1, minGroupTime net 1 i) = 0 ∧
      (∑ i : Fin 1, ∑ j : Fin 1,
        net.cyclesPerBit i j * minOffloadData net 1 i j / 1 ≤ net.cloudCap) ∧
      0 < minOffloadData net 1 0 0 ∧ ¬ IsCompletionTimeFeasible net 1 := by
  let net : MECNetwork 1 (fun _ ↦ 1) :=
    ⟨fun _ _ ↦ 2, fun _ _ ↦ 1, fun _ _ ↦ 1, fun _ _ ↦ 1, 1, 1,
      fun _ _ ↦ 1, 1, fun _ _ ↦ 1, 1⟩
  have hnet : net.IsValid :=
    ⟨by norm_num [net], by norm_num [net], fun _ _ ↦ by norm_num [net],
      fun _ _ ↦ by norm_num [net], by norm_num [net], fun _ _ ↦ by norm_num [net],
      fun _ _ _ _ ↦ le_rfl, fun _ _ ↦ by norm_num [net], fun _ _ ↦ by norm_num [net],
      fun _ _ ↦ by norm_num [net], by norm_num [net], by norm_num [net]⟩
  have hD : minOffloadData net 1 0 0 = 1 := by rw [minOffloadData_apply]; norm_num [net]
  have hfilt : (univ : Finset (Fin 1)).filter ((0 : Fin 1) < ·) = ∅ := by ext x; simp [Fin.ext_iff]
  have hreq1 : nomaRequiredPower net (minOffloadData net 1) 0 0 1 = net.maxPower 0 0 := by
    rw [nomaRequiredPower_apply, hfilt, sum_empty, hD, zero_add, MECNetwork.noisePower_eq]
    norm_num [net]
  have huniq := existsUnique_pos_nomaRequiredPower_eq hnet (minOffloadData_nonneg net 1 0)
    (by rw [hD]; exact one_pos) (by norm_num [net] : 0 < net.maxPower 0 0)
  have hmut_spec := minUserTime_pos_and_eq hnet (by rw [hD]; exact one_pos)
    (by norm_num [net] : 0 < net.maxPower 0 0)
  have hmut : minUserTime net 1 0 0 = 1 := huniq.unique hmut_spec ⟨one_pos, hreq1⟩
  have hmgt : minGroupTime net 1 0 = 1 := le_antisymm
    ((minGroupTime_le_iff net 1 0 1).mpr ⟨zero_le_one, fun j ↦ by
      rw [Subsingleton.elim j 0, hmut]⟩)
    (hmut.symm.le.trans (minUserTime_le_minGroupTime net 1 0 0))
  refine ⟨net, hnet, fun _ _ ↦ by norm_num [net], fun _ _ ↦ by norm_num [net],
    by norm_num [net], rfl, by rw [Fin.sum_univ_one, hmgt], ?_, ?_, ?_,
    by rw [hD]; exact one_pos, ?_⟩
  · rw [Fin.sum_univ_one, hmgt, groupCloudCycles_apply, Fin.sum_univ_one, hD]
    simp only [show net.cyclesPerBit 0 0 = 1 from rfl, one_mul, Real.sqrt_one, one_pow]
    exact one_pos
  · rw [Fin.sum_univ_one, hmgt]; ring
  · simp_rw [Fin.sum_univ_one]; rw [hD]; norm_num [net]
  · intro hfeas
    have hc := (isCompletionTimeFeasible_iff_closedForm one_pos hnet
      (fun _ _ ↦ by norm_num [net]) zero_le_one).mp hfeas
    rcases hc with h0 | ⟨hlt, _⟩
    · linarith [h0 0 0, hD]
    · rw [Fin.sum_univ_one, hmgt] at hlt; exact lt_irrefl 1 hlt
/-- If an infeasible midpoint leaves `(a, b)` unchanged rather than updating `a`, it stalls. -/
theorem literal_alg2_step3_stalls (Feas : ℝ → Prop) (a b : ℝ) (h : ¬ Feas ((a + b) / 2)) :
    (by classical exact if Feas ((a + b) / 2) then (a, (a + b) / 2) else (a, b)) = (a, b) := by
  classical exact ite_eq_right_iff.mpr fun hc ↦ absurd hc h
/-- A single `bisectionStep` halves the bracket width `ab.2 - ab.1`. -/
theorem bisectionStep_width (Feas : ℝ → Prop) (ab : ℝ × ℝ) :
    (bisectionStep Feas ab).2 - (bisectionStep Feas ab).1 = (ab.2 - ab.1) / 2 := by
  by_cases h : Feas ((ab.1 + ab.2) / 2) <;>
    [rw [bisectionStep_of_feas h]; rw [bisectionStep_of_not_feas h]] <;> ring
/-- After `k` bisection steps from `(a₀, b₀)`, the bracket width is `(b₀ - a₀) / 2 ^ k`. -/
theorem bisectionIter_width (Feas : ℝ → Prop) (a₀ b₀ : ℝ) (k : ℕ) :
    (bisectionIter Feas a₀ b₀ k).2 - (bisectionIter Feas a₀ b₀ k).1 = (b₀ - a₀) / (2 : ℝ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [bisectionIter_succ, bisectionStep_width, ih, pow_succ]; ring
/-- If `tStar ∈ [a₀, b₀]` separates infeasible values below `tStar` from feasible values above
`tStar`, every iterate `bisectionIter Feas a₀ b₀ k` brackets `tStar`. -/
theorem bisectionIter_brackets {Feas : ℝ → Prop} {a₀ b₀ tStar : ℝ} (ha₀ : a₀ ≤ tStar)
    (hb₀ : tStar ≤ b₀) (hBelow : ∀ t < tStar, ¬ Feas t) (hAbove : ∀ t > tStar, Feas t) (k : ℕ) :
    (bisectionIter Feas a₀ b₀ k).1 ≤ tStar ∧ tStar ≤ (bisectionIter Feas a₀ b₀ k).2 := by
  induction k with
  | zero => simp [ha₀, hb₀]
  | succ k ih =>
    rw [bisectionIter_succ]; let ab := bisectionIter Feas a₀ b₀ k
    by_cases h : Feas ((ab.1 + ab.2) / 2)
    · rw [bisectionStep_of_feas h]; exact ⟨ih.1, not_lt.mp fun hlt ↦ hBelow _ hlt h⟩
    · rw [bisectionStep_of_not_feas h]; exact ⟨not_lt.mp fun hgt ↦ h (hAbove _ hgt), ih.2⟩
/-- Linear convergence of lower endpoints, upper endpoints, and midpoints of `bisectionIter`. -/
theorem bisectionIter_converges {Feas : ℝ → Prop} {a₀ b₀ tStar : ℝ} (ha₀ : a₀ ≤ tStar)
    (hb₀ : tStar ≤ b₀) (hBelow : ∀ t < tStar, ¬ Feas t) (hAbove : ∀ t > tStar, Feas t) :
    Filter.Tendsto (fun k ↦ (bisectionIter Feas a₀ b₀ k).1) Filter.atTop (nhds tStar) ∧
      Filter.Tendsto (fun k ↦ (bisectionIter Feas a₀ b₀ k).2) Filter.atTop (nhds tStar) ∧
      Filter.Tendsto
        (fun k ↦ ((bisectionIter Feas a₀ b₀ k).1 + (bisectionIter Feas a₀ b₀ k).2) / 2)
        Filter.atTop (nhds tStar) := by
  have herr : Filter.Tendsto (fun k : ℕ ↦ (b₀ - a₀) / (2 : ℝ) ^ k) Filter.atTop (nhds 0) := by
    rw [show (fun k : ℕ ↦ (b₀ - a₀) / (2 : ℝ) ^ k) = fun k ↦ (b₀ - a₀) * (2⁻¹ : ℝ) ^ k by
      ext k; rw [div_eq_mul_inv, inv_pow]]
    simpa using tendsto_const_nhds.mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num))
  have hlo : Filter.Tendsto (fun k ↦ tStar - (b₀ - a₀) / (2 : ℝ) ^ k) Filter.atTop (nhds tStar) :=
    by simpa using tendsto_const_nhds.sub herr
  have hhi : Filter.Tendsto (fun k ↦ tStar + (b₀ - a₀) / (2 : ℝ) ^ k) Filter.atTop (nhds tStar) :=
    by simpa using tendsto_const_nhds.add herr
  have hleft := tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds
    (fun k ↦ by linarith [bisectionIter_brackets ha₀ hb₀ hBelow hAbove k,
      bisectionIter_width Feas a₀ b₀ k])
    (fun k ↦ (bisectionIter_brackets ha₀ hb₀ hBelow hAbove k).1)
  have hright := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hhi
    (fun k ↦ (bisectionIter_brackets ha₀ hb₀ hBelow hAbove k).2)
    (fun k ↦ by linarith [bisectionIter_brackets ha₀ hb₀ hBelow hAbove k,
      bisectionIter_width Feas a₀ b₀ k])
  exact ⟨hleft, hright, by simpa [add_halves] using (hleft.add hright).div_const (2 : ℝ)⟩
/-- On a valid network with `0 < N`, at least one user, and `ω = 1`, completion-time bisection on
`[0, maxPureLocalTime net]` brackets any optimal completion time `ptStar.T` at width
`maxPureLocalTime net / 2 ^ k` and its midpoints converge to `ptStar.T`. -/
theorem algorithm2_converges_to_opt_T (hN : 0 < N) (hM : ∃ i : Fin N, 0 < M i)
    {net : MECNetwork N M} (hnet : net.IsValid) (homega : net.omega = 1)
    {ptStar : OriginalPoint N M} (hfeas : ptStar ∈ originalFeasibleSet net)
    (hopt : IsMinOn (originalObjective net) (originalFeasibleSet net) ptStar) :
    (0 ≤ ptStar.T ∧ ptStar.T ≤ maxPureLocalTime net) ∧
      (∀ k : ℕ,
        (bisectionIter (IsCompletionTimeFeasible net) 0 (maxPureLocalTime net) k).1 ≤ ptStar.T ∧
        ptStar.T ≤ (bisectionIter (IsCompletionTimeFeasible net) 0 (maxPureLocalTime net) k).2 ∧
        (bisectionIter (IsCompletionTimeFeasible net) 0 (maxPureLocalTime net) k).2 -
          (bisectionIter (IsCompletionTimeFeasible net) 0 (maxPureLocalTime net) k).1 =
          maxPureLocalTime net / (2 : ℝ) ^ k) ∧
      Filter.Tendsto
        (fun k ↦ ((bisectionIter (IsCompletionTimeFeasible net) 0 (maxPureLocalTime net) k).1 +
          (bisectionIter (IsCompletionTimeFeasible net) 0 (maxPureLocalTime net) k).2) / 2)
        Filter.atTop (nhds ptStar.T) := by
  have hT0 : 0 ≤ ptStar.T := ((mem_originalFeasibleSet_iff net ptStar).mp hfeas).T_nonneg hnet hM
  have hTmax : ptStar.T ≤ maxPureLocalTime net := by
    have hle : originalObjective net ptStar ≤ originalObjective net _ := hopt
      ((mem_originalFeasibleSet_iff net _).mpr
        (exists_isOriginalFeasible_of_ge_maxPureLocalTime hN hnet le_rfl))
    rwa [originalObjective_of_omega_eq_one homega, originalObjective_of_omega_eq_one homega] at hle
  obtain ⟨hB, hA⟩ := minCompletionTime_threshold_dichotomy homega hfeas hopt
  have hBelow : ∀ T < ptStar.T, ¬ IsCompletionTimeFeasible net T :=
    fun T hlt ⟨d, x, t, f, p, h⟩ ↦ hB T hlt ⟨⟨d, x, t, f, p, T⟩, rfl, h⟩
  have hAbove : ∀ T > ptStar.T, IsCompletionTimeFeasible net T := fun T hgt ↦ by
    rcases hA T hgt.le with ⟨⟨d, x, t, f, p, _⟩, rfl, h⟩; exact ⟨d, x, t, f, p, h⟩
  refine ⟨⟨hT0, hTmax⟩, fun k ↦ ?_, (bisectionIter_converges hT0 hTmax hBelow hAbove).2.2⟩
  obtain ⟨hl, hr⟩ := bisectionIter_brackets hT0 hTmax hBelow hAbove k
  exact ⟨hl, hr, by
    simpa using bisectionIter_width (IsCompletionTimeFeasible net) 0 (maxPureLocalTime net) k⟩

end Papers.arxiv_1908_04689
