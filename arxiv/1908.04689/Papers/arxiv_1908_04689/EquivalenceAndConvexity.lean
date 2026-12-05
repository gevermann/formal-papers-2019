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
public import Mathlib.Order.Filter.Extr
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Problem Equivalence, Block Convexity, and Offloading Latency Tightness

This module formalizes the SIC sum-rate telescoping identity, the equivalence between the original
and transformed NOMA-MEC resource allocation problems, block convexity of the transformed problem,
and offloading latency tightness at optimality from `arXiv:1908.04689v1` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1908_04689.sum_shannonRate_eq_tailSumRate`,
  `Papers.arxiv_1908_04689.rate_eq_iff_tailSumRate_eq`: SIC telescoping sum-rate equivalence.
- `Papers.arxiv_1908_04689.toTransformedPoint`, `Papers.arxiv_1908_04689.toOriginalPoint`,
  `Papers.arxiv_1908_04689.transformedEqFeasibleSet`,
  `Papers.arxiv_1908_04689.exactNomaPower`,
  `Papers.arxiv_1908_04689.lemma1_eq_optimal_equivalence`: SIC power reconstruction,
  equality-constrained transformed problem, and unconditional optimal equivalence with the original
  formulation.
- `Papers.arxiv_1908_04689.concaveOn_tailSumRate`,
  `Papers.arxiv_1908_04689.lemma2_convex_sliceDXPSet`,
  `Papers.arxiv_1908_04689.lemma2_convexOn_sliceDXPObjective`,
  `Papers.arxiv_1908_04689.lemma2_convex_sliceTauFTSet`,
  `Papers.arxiv_1908_04689.lemma2_convexOn_sliceTauFTObjective`: block convexity in `(d, x, p)`
  and `(τ, f, T)`.
- `Papers.arxiv_1908_04689.tightenCloudAlloc`,
  `Papers.arxiv_1908_04689.lemma3_exists_optimal_offload_latency_eq`,
  `Papers.arxiv_1908_04689.lemma3_offload_latency_eq_of_tight_cloudCap`: offloading latency
  equality on offloaded users.
- `Papers.arxiv_1908_04689.lemma3_counterexample_zero_offload`: counterexample for Lemma 3
  when `d*_{ij} = 0`.

## Source correspondence

- `NOMA_MEC_long_arxiv.tex` (`arXiv:1908.04689v1`), Section III-A (Lemma 1 / Problem (11),
  Lemma 2, Lemma 3 / Eq. (12)), Appendix A (Eq. (A.1) and Footnote 2), and Appendix B (see
  `OptimalEquivalence.lean` for relaxed Lemma 1 equivalence).
- See `README.md` (`## Formalization Notes`) for the Lemma 3 zero-offloading boundary note.
-/

public section
namespace Papers.arxiv_1908_04689
open Finset
variable {N : ℕ} {M : Fin N → ℕ}

/-! ### SIC Telescoping Sum-Rate Identity -/

private lemma filter_le_eq_insert {m : ℕ} (j : Fin m) :
    univ.filter (j ≤ ·) = insert j (univ.filter (j < ·)) := by
  ext l; simp only [mem_filter, mem_insert, mem_univ, true_and]
  exact ⟨fun h ↦ (eq_or_lt_of_le h).imp Eq.symm id, fun h ↦ h.elim (fun e ↦ e ▸ le_rfl) le_of_lt⟩

private lemma filter_lt_eq_le_succ {m : ℕ} (j : Fin m) (hj : j.val + 1 < m) :
    univ.filter (j < ·) = univ.filter (⟨j.val + 1, hj⟩ ≤ ·) := by
  ext l; simp only [mem_filter, mem_univ, true_and]; exact ⟨Nat.succ_le_of_lt, Nat.lt_of_succ_le⟩

private lemma filter_lt_eq_empty {m : ℕ} (j : Fin m) (hj : ¬ (j.val + 1 < m)) :
    univ.filter (j < ·) = ∅ := by
  ext l; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
  intro hlt; have : j.val < l.val := hlt; have := l.isLt; omega

private lemma sum_filter_le_split {m : ℕ} (g : Fin m → ℝ) (j : Fin m) :
    ∑ l ∈ univ.filter (j ≤ ·), g l = g j + ∑ l ∈ univ.filter (j < ·), g l := by
  rw [filter_le_eq_insert, sum_insert (by simp)]

private noncomputable def nextTailVal {m : ℕ} (a : Fin m → ℝ) (j : Fin m) : ℝ :=
  if hj : j.val + 1 < m then a ⟨j.val + 1, hj⟩ else 0

private lemma sum_sub_next {m : ℕ} (a : Fin m → ℝ) (j : Fin m) :
    ∑ l ∈ univ.filter (j ≤ ·), (a l - nextTailVal a l) = a j := by
  have aux : ∀ (k : ℕ) (r : Fin m), m - 1 - r.val = k →
      ∑ l ∈ univ.filter (r ≤ ·), (a l - nextTailVal a l) = a r := fun k ↦ by
    induction k using Nat.strong_induction_on with | ind k ih => ?_
    intro r hr; rw [sum_filter_le_split]; by_cases hlt : r.val + 1 < m
    · rw [filter_lt_eq_le_succ r hlt, ih _ (by subst hr; change m - 1 - (r.val + 1) < _; omega)
        ⟨r.val + 1, hlt⟩ rfl]; simp [nextTailVal, hlt]
    · rw [filter_lt_eq_empty r hlt, sum_empty]; simp [nextTailVal, hlt]
  exact aux (m - 1 - j.val) j rfl

private lemma eq_of_tail_sum_eq {m : ℕ} (u v : Fin m → ℝ)
    (h : ∀ j : Fin m, ∑ l ∈ univ.filter (j ≤ ·), u l = ∑ l ∈ univ.filter (j ≤ ·), v l)
    (j : Fin m) : u j = v j := by
  have hj0 := h j; rw [sum_filter_le_split, sum_filter_le_split] at hj0
  by_cases hj : j.val + 1 < m
  · rw [filter_lt_eq_le_succ j hj, h ⟨j.val + 1, hj⟩] at hj0; linarith
  · rw [filter_lt_eq_empty j hj] at hj0; simpa using hj0

/-- Decomposition of `tailSignalPower` into user `j`'s signal power plus `tailInterference`. -/
theorem tailSignalPower_eq_add_tailInterference (net : MECNetwork N M) (p : ∀ i, Fin (M i) → ℝ)
    (i : Fin N) (j : Fin (M i)) :
    tailSignalPower net p i j = p i j * net.channelGain i j + tailInterference net p i j := by
  rw [tailSignalPower_apply, tailInterference_apply, sum_filter_le_split]

private lemma tint_nn {net : MECNetwork N M} (hv : net.IsValid) {p : ∀ i, Fin (M i) → ℝ} {i : Fin N}
    (hp : ∀ l, 0 ≤ p i l) (j : Fin (M i)) : 0 ≤ tailInterference net p i j := by
  rw [tailInterference_apply]
  exact sum_nonneg fun l _ ↦ mul_nonneg (hp l) (hv.channelGain_pos i l).le

private lemma tsig_nn {net : MECNetwork N M} (hv : net.IsValid) {p : ∀ i, Fin (M i) → ℝ} {i : Fin N}
    (hp : ∀ l, 0 ≤ p i l) (j : Fin (M i)) : 0 ≤ tailSignalPower net p i j := by
  rw [tailSignalPower_apply]
  exact sum_nonneg fun l _ ↦ mul_nonneg (hp l) (hv.channelGain_pos i l).le

/-- SIC sum-rate telescoping identity: for nonnegative powers in group `i`, the sum of individual
within-group Shannon rates over `l ≥ j` equals `tailSumRate net p i j`. -/
theorem sum_shannonRate_eq_tailSumRate {net : MECNetwork N M} (hv : net.IsValid)
    {p : ∀ i, Fin (M i) → ℝ} {i : Fin N} (hp : ∀ l, 0 ≤ p i l) (j : Fin (M i)) :
    ∑ l ∈ univ.filter (j ≤ ·), shannonRate net p i l = tailSumRate net p i j := by
  have hN0 := hv.noisePower_pos
  have htsr : ∀ r, tailSumRate net p i r = net.bandwidth *
      (Real.logb 2 (net.noisePower + tailSignalPower net p i r) - Real.logb 2 net.noisePower) :=
    fun r ↦ by
      rw [tailSumRate_apply, one_add_div hN0.ne',
        Real.logb_div (add_pos_of_pos_of_nonneg hN0 (tsig_nn hv hp r)).ne' hN0.ne']
  refine (sum_congr rfl fun l _ ↦ ?_).trans (sum_sub_next (tailSumRate net p i) j)
  have hden := add_pos_of_pos_of_nonneg hN0 (tint_nn hv hp l)
  have hnum := add_pos_of_pos_of_nonneg hN0 (tsig_nn hv hp l)
  rw [shannonRate_apply, one_add_div hden.ne', show net.noisePower + tailInterference net p i l +
      p i l * net.channelGain i l = net.noisePower + tailSignalPower net p i l by
        rw [tailSignalPower_eq_add_tailInterference]; ring,
    Real.logb_div hnum.ne' hden.ne', htsr l]
  by_cases hl : l.val + 1 < M i
  · have hi : tailInterference net p i l = tailSignalPower net p i ⟨l.val + 1, hl⟩ := by
      rw [tailInterference_apply, tailSignalPower_apply, filter_lt_eq_le_succ l hl]
    simp only [nextTailVal, hl, ↓reduceDIte, hi, htsr ⟨l.val + 1, hl⟩]; ring
  · have hi : tailInterference net p i l = 0 := by
      rw [tailInterference_apply, filter_lt_eq_empty l hl, sum_empty]
    simp only [nextTailVal, hl, ↓reduceDIte, hi, add_zero, sub_zero]

/-- Under `τ_i = x_i * t_i` and nonnegative powers, per-user uploaded data equalities are
equivalent to SIC tail sum-rate equalities across group `i`. -/
theorem rate_eq_iff_tailSumRate_eq {net : MECNetwork N M} (hv : net.IsValid)
    {d p : ∀ i, Fin (M i) → ℝ} {x t tau : Fin N → ℝ} {i : Fin N}
    (hp : ∀ l, 0 ≤ p i l) (htau : tau i = x i * t i) :
    (∀ j, t i * dataRate net x p i j = d i j) ↔
      (∀ j, tau i * tailSumRate net p i j = tailData d i j) := by
  have hsum : ∀ j, ∑ l ∈ univ.filter (j ≤ ·), t i * dataRate net x p i l =
      tau i * tailSumRate net p i j := fun j ↦ by
    rw [show ∑ l ∈ univ.filter (j ≤ ·), t i * dataRate net x p i l =
        ∑ l ∈ univ.filter (j ≤ ·), tau i * shannonRate net p i l from
          sum_congr rfl fun l _ ↦ by rw [dataRate_apply, htau]; ring,
      ← mul_sum, sum_shannonRate_eq_tailSumRate hv hp j]
  refine ⟨fun h j ↦ by rw [← hsum j, tailData_apply]; exact sum_congr rfl fun l _ ↦ h l,
    fun h j ↦ eq_of_tail_sum_eq (fun l ↦ t i * dataRate net x p i l) (d i)
      (fun k ↦ by rw [hsum k, h k, tailData_apply]) j⟩

/-! ### Variable Transformation `τ_i = x_i * t_i` and Problem Equivalence -/

/-- Forward map `(d, x, t, f, p, T) ↦ (d, x, x * t, f, p, T)`. -/
def toTransformedPoint (pt : OriginalPoint N M) : TransformedPoint N M :=
  ⟨pt.d, pt.x, fun i ↦ pt.x i * pt.t i, pt.f, pt.p, pt.T⟩

theorem toTransformedPoint_def (pt : OriginalPoint N M) :
    toTransformedPoint pt = ⟨pt.d, pt.x, fun i ↦ pt.x i * pt.t i, pt.f, pt.p, pt.T⟩ := by rfl
@[simp, grind =] theorem toTransformedPoint_d (pt : OriginalPoint N M) :
    (toTransformedPoint pt).d = pt.d := by rfl
@[simp, grind =] theorem toTransformedPoint_x (pt : OriginalPoint N M) :
    (toTransformedPoint pt).x = pt.x := by rfl
@[simp, grind =] theorem toTransformedPoint_tau (pt : OriginalPoint N M) (i : Fin N) :
    (toTransformedPoint pt).tau i = pt.x i * pt.t i := by rfl
@[simp, grind =] theorem toTransformedPoint_f (pt : OriginalPoint N M) :
    (toTransformedPoint pt).f = pt.f := by rfl
@[simp, grind =] theorem toTransformedPoint_p (pt : OriginalPoint N M) :
    (toTransformedPoint pt).p = pt.p := by rfl
@[simp, grind =] theorem toTransformedPoint_T (pt : OriginalPoint N M) :
    (toTransformedPoint pt).T = pt.T := by rfl

/-- Backward map setting `t_i = τ_i / x_i` when `x_i ≠ 0` and `0` when `x_i = 0`. -/
noncomputable def toOriginalPoint (pt : TransformedPoint N M) : OriginalPoint N M :=
  ⟨pt.d, pt.x, fun i ↦ if pt.x i = 0 then 0 else pt.tau i / pt.x i, pt.f, pt.p, pt.T⟩

theorem toOriginalPoint_def (pt : TransformedPoint N M) :
    toOriginalPoint pt = ⟨pt.d, pt.x, fun i ↦ if pt.x i = 0 then 0 else pt.tau i / pt.x i,
      pt.f, pt.p, pt.T⟩ := by rfl
@[simp, grind =] theorem toOriginalPoint_d (pt : TransformedPoint N M) :
    (toOriginalPoint pt).d = pt.d := by rfl
@[simp, grind =] theorem toOriginalPoint_x (pt : TransformedPoint N M) :
    (toOriginalPoint pt).x = pt.x := by rfl
@[simp, grind =] theorem toOriginalPoint_t (pt : TransformedPoint N M) (i : Fin N) :
    (toOriginalPoint pt).t i = if pt.x i = 0 then 0 else pt.tau i / pt.x i := by rfl
@[simp, grind =] theorem toOriginalPoint_f (pt : TransformedPoint N M) :
    (toOriginalPoint pt).f = pt.f := by rfl
@[simp, grind =] theorem toOriginalPoint_p (pt : TransformedPoint N M) :
    (toOriginalPoint pt).p = pt.p := by rfl
@[simp, grind =] theorem toOriginalPoint_T (pt : TransformedPoint N M) :
    (toOriginalPoint pt).T = pt.T := by rfl

/-- `toTransformedPoint` preserves the resource allocation objective value identically. -/
theorem transformedObjective_toTransformedPoint (net : MECNetwork N M) (pt : OriginalPoint N M) :
    transformedObjective net (toTransformedPoint pt) = originalObjective net pt := by
  simp only [transformedObjective_apply, originalObjective_apply, toTransformedPoint_T,
    toTransformedPoint_p, toTransformedPoint_tau, toTransformedPoint_d]
  congr 2; exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by ring

/-- `toOriginalPoint` preserves the objective value whenever `x_i = 0 → τ_i = 0`. -/
theorem originalObjective_toOriginalPoint (net : MECNetwork N M) {pt : TransformedPoint N M}
    (hguard : ∀ i, pt.x i = 0 → pt.tau i = 0) :
    originalObjective net (toOriginalPoint pt) = transformedObjective net pt := by
  simp only [originalObjective_apply, transformedObjective_apply, toOriginalPoint_T,
    toOriginalPoint_p, toOriginalPoint_x, toOriginalPoint_t, toOriginalPoint_d]
  congr 2; refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  by_cases hx : pt.x i = 0
  · simp [hx, hguard i hx]
  · rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hx, mul_assoc, mul_div_cancel₀ _ hx]

/-- Every feasible point of the original problem maps to an equality-feasible transformed point. -/
theorem isTransformedEqFeasible_toTransformedPoint {net : MECNetwork N M} (hv : net.IsValid)
    {pt : OriginalPoint N M} (hf : IsOriginalFeasible net pt) :
    IsTransformedEqFeasible net (toTransformedPoint pt) := by
  have hrate : ∀ i j, (toTransformedPoint pt).tau i * tailSumRate net pt.p i j =
      tailData pt.d i j :=
    fun i ↦ (rate_eq_iff_tailSumRate_eq hv (hf.p_nonneg i) rfl).mp (hf.rate_eq i)
  rw [isTransformedEqFeasible_iff]
  refine ⟨⟨hf.local_latency, fun i j ↦ ?_, fun i hx ↦ ?_, hf.cloud_zero_guard,
    fun i j ↦ (hrate i j).symm.le, hf.sum_x, hf.sum_f_le, hf.p_nonneg, hf.p_le_max, hf.d_nonneg,
    hf.d_le_input, hf.x_nonneg, fun i ↦ mul_nonneg (hf.x_nonneg i) (hf.t_nonneg i), hf.f_nonneg⟩,
    hrate⟩
  · simp only [toTransformedPoint_tau, toTransformedPoint_x, toTransformedPoint_d,
      toTransformedPoint_f, toTransformedPoint_T]
    have hoff := hf.offload_latency i j; rw [offloadTime_apply] at hoff
    by_cases hx : pt.x i = 0
    · simp only [hx, zero_mul, zero_div]; linarith [hf.t_nonneg i]
    · rwa [mul_div_cancel_left₀ _ hx]
  · rw [toTransformedPoint_x] at hx; rw [toTransformedPoint_tau, hx, zero_mul]

/-- Every feasible point of the original problem maps to a feasible transformed point. -/
theorem isTransformedFeasible_toTransformedPoint {net : MECNetwork N M} (hv : net.IsValid)
    {pt : OriginalPoint N M} (hf : IsOriginalFeasible net pt) :
    IsTransformedFeasible net (toTransformedPoint pt) :=
  ((isTransformedEqFeasible_iff net _).mp (isTransformedEqFeasible_toTransformedPoint hv hf)).1

/-- Every equality-feasible transformed point maps back to a feasible original point. -/
theorem isOriginalFeasible_toOriginalPoint {net : MECNetwork N M} (hv : net.IsValid)
    {pt : TransformedPoint N M} (hf : IsTransformedEqFeasible net pt) :
    IsOriginalFeasible net (toOriginalPoint pt) := by
  rcases (isTransformedEqFeasible_iff net pt).mp hf with ⟨htf, heq⟩
  have hxt : ∀ i, pt.tau i = pt.x i * (toOriginalPoint pt).t i := fun i ↦ by
    rw [toOriginalPoint_t]; by_cases hx : pt.x i = 0
    · simp [hx, htf.time_zero_guard i hx]
    · rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hx, mul_div_cancel₀ _ hx]
  refine ⟨htf.local_latency, fun i j ↦ ?_, htf.cloud_zero_guard,
    fun i ↦ (rate_eq_iff_tailSumRate_eq hv (htf.p_nonneg i) (hxt i)).mpr (heq i),
    htf.sum_x, htf.sum_f_le, htf.p_nonneg, htf.p_le_max, htf.d_nonneg, htf.d_le_input,
    htf.x_nonneg, fun i ↦ ?_, htf.f_nonneg⟩
  · rw [offloadTime_apply, toOriginalPoint_t, toOriginalPoint_d, toOriginalPoint_f,
      toOriginalPoint_T]
    by_cases hx : pt.x i = 0
    · simpa [hx, htf.time_zero_guard i hx] using htf.offload_latency i j
    · rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hx]; exact htf.offload_latency i j
  · rw [toOriginalPoint_t]; split_ifs; · exact le_rfl
    · exact div_nonneg (htf.tau_nonneg i) (htf.x_nonneg i)

/-! ### Exact-Rate NOMA Power Reconstruction and Active Rate Equality -/

private noncomputable def reqTailSignal (net : MECNetwork N M) (d : ∀ i, Fin (M i) → ℝ)
    (tau : Fin N → ℝ) (i : Fin N) (j : Fin (M i)) : ℝ :=
  if 0 < tau i then
    net.noisePower * ((2 : ℝ) ^ (tailData d i j / (net.bandwidth * tau i)) - 1) else 0

/-- Exact-rate NOMA power vector achieving SIC tail sum-rate equalities whenever `0 < τ_i`. -/
noncomputable def exactNomaPower (net : MECNetwork N M) (d : ∀ i, Fin (M i) → ℝ)
    (tau : Fin N → ℝ) (i : Fin N) (j : Fin (M i)) : ℝ :=
  (reqTailSignal net d tau i j - nextTailVal (reqTailSignal net d tau i) j) / net.channelGain i j

theorem exactNomaPower_def (net : MECNetwork N M) (d : ∀ i, Fin (M i) → ℝ) (tau : Fin N → ℝ) :
    exactNomaPower net d tau = fun i j ↦
      ((if 0 < tau i then
          net.noisePower * ((2 : ℝ) ^ (tailData d i j / (net.bandwidth * tau i)) - 1) else 0) -
        (if hj : j.val + 1 < M i then
          if 0 < tau i then net.noisePower *
            ((2 : ℝ) ^ (tailData d i ⟨j.val + 1, hj⟩ / (net.bandwidth * tau i)) - 1) else 0
        else 0)) / net.channelGain i j := by rfl

@[simp, grind =]
theorem exactNomaPower_apply (net : MECNetwork N M) (d : ∀ i, Fin (M i) → ℝ) (tau : Fin N → ℝ)
    (i : Fin N) (j : Fin (M i)) :
    exactNomaPower net d tau i j =
      ((if 0 < tau i then
          net.noisePower * ((2 : ℝ) ^ (tailData d i j / (net.bandwidth * tau i)) - 1) else 0) -
        (if hj : j.val + 1 < M i then
          if 0 < tau i then net.noisePower *
            ((2 : ℝ) ^ (tailData d i ⟨j.val + 1, hj⟩ / (net.bandwidth * tau i)) - 1) else 0
        else 0)) / net.channelGain i j := by rfl

private lemma abel_identity : ∀ (n : ℕ) (d h : Fin (n + 1) → ℝ),
    ∑ j : Fin (n + 1), (d j - nextTailVal d j) / h j =
      d 0 / h 0 + ∑ k : Fin n, d k.succ * (1 / h k.succ - 1 / h k.castSucc)
  | 0, d, h => by rw [Fin.sum_univ_one, Fin.sum_univ_zero, add_zero]; simp [nextTailVal]
  | n + 1, d, h => by
      have hsucc : ∀ k : Fin (n + 1), nextTailVal d k.succ = nextTailVal (d ∘ Fin.succ) k :=
        fun k ↦ by
          by_cases hk : k.val + 1 < n + 1
          · have hk' : k.succ.val + 1 < n + 2 := Nat.succ_lt_succ hk
            simp only [nextTailVal, Function.comp_apply, hk, hk', ↓reduceDIte]
            congr 1
          · have hk' : ¬ (k.succ.val + 1 < n + 2) := fun hlt ↦ hk (Nat.lt_of_succ_lt_succ hlt)
            simp only [nextTailVal, hk, hk', ↓reduceDIte]
      have h0 : nextTailVal d 0 = d (Fin.succ 0) := by
        simp only [nextTailVal, show (0 : Fin (n + 2)).val + 1 < n + 2 from
          Nat.one_lt_succ_succ n, ↓reduceDIte]; rfl
      rw [Fin.sum_univ_succ, h0, show ∑ k : Fin (n + 1), (d k.succ - nextTailVal d k.succ) /
          h k.succ = ∑ k : Fin (n + 1), ((d ∘ Fin.succ) k - nextTailVal (d ∘ Fin.succ) k) /
          (h ∘ Fin.succ) k from sum_congr rfl fun k _ ↦ by rw [hsucc k]; rfl,
        abel_identity n (d ∘ Fin.succ) (h ∘ Fin.succ), Fin.sum_univ_succ, Fin.castSucc_zero,
        show ∑ k : Fin n, (d ∘ Fin.succ) k.succ *
            (1 / (h ∘ Fin.succ) k.succ - 1 / (h ∘ Fin.succ) k.castSucc) =
          ∑ k : Fin n, d k.succ.succ * (1 / h k.succ.succ - 1 / h k.succ.castSucc) from
          sum_congr rfl fun k _ ↦ by simp only [Function.comp_apply, Fin.succ_castSucc]]
      dsimp only [Function.comp_apply]; ring

private lemma abel_sum_div_le {m : ℕ} {a b h : Fin m → ℝ}
    (hh_pos : ∀ j, 0 < h j) (hh_anti : Antitone h) (hab : ∀ j, a j ≤ b j) :
    ∑ j : Fin m, (a j - nextTailVal a j) / h j ≤ ∑ j : Fin m, (b j - nextTailVal b j) / h j := by
  rcases m with _ | n; · simp
  suffices hnn : 0 ≤ ∑ j : Fin (n + 1),
      ((b j - a j) - nextTailVal (fun l ↦ b l - a l) j) / h j by
    have heq : ∑ j : Fin (n + 1), ((b j - nextTailVal b j) / h j -
        (a j - nextTailVal a j) / h j) =
      ∑ j : Fin (n + 1), ((b j - a j) - nextTailVal (fun l ↦ b l - a l) j) / h j :=
      sum_congr rfl fun j _ ↦ by
        by_cases hj : j.val + 1 < n + 1 <;> simp only [nextTailVal, hj, ↓reduceDIte] <;> ring
    rw [sum_sub_distrib] at heq; linarith
  rw [abel_identity]
  exact add_nonneg (div_nonneg (sub_nonneg.mpr (hab 0)) (hh_pos 0).le)
    (sum_nonneg fun k _ ↦ mul_nonneg (sub_nonneg.mpr (hab k.succ)) (sub_nonneg.mpr
      (one_div_le_one_div_of_le (hh_pos k.succ)
        (hh_anti (show k.castSucc ≤ k.succ by change k.val ≤ k.val + 1; omega)))))

private lemma reqSignal_le_iff {B N0 tau td s : ℝ} (hB : 0 < B) (hN0 : 0 < N0)
    (htau : 0 < tau) (hs : 0 ≤ s) :
    N0 * ((2 : ℝ) ^ (td / (B * tau)) - 1) ≤ s ↔ td ≤ tau * (B * Real.logb 2 (1 + s / N0)) := by
  have hBtau := mul_pos hB htau
  have harg := add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg hs hN0.le)
  constructor <;> intro h
  · have hdiv := (le_div_iff₀ hN0).mpr (by linarith : ((2 : ℝ) ^ (td / (B * tau)) - 1) * N0 ≤ s)
    have hlog := Real.logb_le_logb_of_le one_lt_two (Real.rpow_pos_of_pos zero_lt_two _)
      (by linarith : (2 : ℝ) ^ (td / (B * tau)) ≤ 1 + s / N0)
    rw [Real.logb_rpow zero_lt_two (by norm_num), div_le_iff₀ hBtau] at hlog; linarith
  · have hrpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      ((div_le_iff₀ hBtau).mpr (by linarith : td ≤ Real.logb 2 (1 + s / N0) * (B * tau)))
    rw [Real.rpow_logb zero_lt_two (by norm_num) harg] at hrpow
    exact (mul_le_mul_of_nonneg_left (sub_le_sub_right hrpow 1) hN0.le).trans_eq
      (by rw [add_sub_cancel_left, mul_div_cancel₀ _ hN0.ne'])

/-- `exactNomaPower` is nonnegative whenever offloaded data bits are nonnegative. -/
theorem exactNomaPower_nonneg {net : MECNetwork N M} (hv : net.IsValid)
    {d : ∀ i, Fin (M i) → ℝ} (tau : Fin N → ℝ) {i : Fin N}
    (hd : ∀ l, 0 ≤ d i l) (j : Fin (M i)) : 0 ≤ exactNomaPower net d tau i j := by
  refine div_nonneg ?_ (hv.channelGain_pos i j).le; by_cases htau : 0 < tau i
  · have hBtau := mul_pos hv.bandwidth_pos htau; by_cases hj : j.val + 1 < M i
    · simp only [reqTailSignal, nextTailVal, htau, hj, ↓reduceIte, ↓reduceDIte, ← mul_sub]
      have htd : tailData d i ⟨j.val + 1, hj⟩ ≤ tailData d i j := by
        rw [tailData_apply, tailData_apply, sum_filter_le_split (d i) j,
          filter_lt_eq_le_succ j hj]; linarith [hd j]
      exact mul_nonneg hv.noisePower_pos.le (sub_nonneg.mpr (sub_le_sub_right
        (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
          (div_le_div_of_nonneg_right htd hBtau.le)) 1))
    · simp only [reqTailSignal, nextTailVal, htau, hj, ↓reduceIte, ↓reduceDIte, sub_zero]
      have htd_nn : 0 ≤ tailData d i j := by
        rw [tailData_apply]; exact sum_nonneg fun l _ ↦ hd l
      exact mul_nonneg hv.noisePower_pos.le (sub_nonneg.mpr (by
        simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
          (div_nonneg htd_nn hBtau.le)))
  · by_cases hj : j.val + 1 < M i <;> simp [reqTailSignal, nextTailVal, htau, hj]

private lemma p_eq_tailSignal_diff {net : MECNetwork N M} (hv : net.IsValid)
    (p : ∀ i, Fin (M i) → ℝ) (i : Fin N) (j : Fin (M i)) :
    p i j = (tailSignalPower net p i j - nextTailVal (tailSignalPower net p i) j) /
      net.channelGain i j := by
  have hh := (hv.channelGain_pos i j).ne'; rw [tailSignalPower_eq_add_tailInterference]
  by_cases hj : j.val + 1 < M i
  · have hi : tailInterference net p i j = tailSignalPower net p i ⟨j.val + 1, hj⟩ := by
      rw [tailInterference_apply, tailSignalPower_apply, filter_lt_eq_le_succ j hj]
    simp only [nextTailVal, hj, ↓reduceDIte, hi]
    rw [add_sub_cancel_right, mul_div_cancel_right₀ _ hh]
  · have hi : tailInterference net p i j = 0 := by
      rw [tailInterference_apply, filter_lt_eq_empty j hj, sum_empty]
    simp only [nextTailVal, hj, ↓reduceDIte, hi, add_zero, sub_zero]
    exact (mul_div_cancel_right₀ _ hh).symm

/-- By summation by parts along antitone channel gains, `exactNomaPower` never exceeds the total
group power of any feasible transformed point. -/
theorem sum_exactNomaPower_le {net : MECNetwork N M} (hv : net.IsValid)
    {pt : TransformedPoint N M} (hf : IsTransformedFeasible net pt) (i : Fin N) :
    ∑ j : Fin (M i), exactNomaPower net pt.d pt.tau i j ≤ ∑ j : Fin (M i), pt.p i j := by
  have hreq_le : ∀ j, reqTailSignal net pt.d pt.tau i j ≤ tailSignalPower net pt.p i j := fun j ↦ by
    by_cases htau : 0 < pt.tau i
    · simp only [reqTailSignal, htau, ↓reduceIte]
      exact (reqSignal_le_iff hv.bandwidth_pos hv.noisePower_pos htau
        (tsig_nn hv (hf.p_nonneg i) j)).mpr (by rw [← tailSumRate_apply]; exact hf.tail_rate_ge i j)
    · simp only [reqTailSignal, htau, ↓reduceIte]; exact tsig_nn hv (hf.p_nonneg i) j
  exact (abel_sum_div_le (hv.channelGain_pos i) (hv.channelGain_antitone i) hreq_le).trans_eq
    (sum_congr rfl fun j _ ↦ (p_eq_tailSignal_diff hv pt.p i j).symm)

/-- Replacing `pt.p` with `exactNomaPower` yields an equality-feasible transformed point and a
feasible original point with no larger objective value whenever `exactNomaPower ≤ maxPower`. -/
theorem exists_originalFeasible_le_of_transformedFeasible {net : MECNetwork N M} (hv : net.IsValid)
    {pt : TransformedPoint N M} (hf : IsTransformedFeasible net pt)
    (hp_max : ∀ i j, exactNomaPower net pt.d pt.tau i j ≤ net.maxPower i j) :
    IsTransformedEqFeasible net { pt with p := exactNomaPower net pt.d pt.tau } ∧
      transformedObjective net { pt with p := exactNomaPower net pt.d pt.tau } ≤
        transformedObjective net pt ∧
      IsOriginalFeasible net (toOriginalPoint { pt with p := exactNomaPower net pt.d pt.tau }) ∧
      originalObjective net (toOriginalPoint { pt with p := exactNomaPower net pt.d pt.tau }) ≤
        transformedObjective net pt := by
  let pt' : TransformedPoint N M := { pt with p := exactNomaPower net pt.d pt.tau }
  have htsig : ∀ i j, tailSignalPower net pt'.p i j = reqTailSignal net pt.d pt.tau i j :=
    fun i j ↦ (tailSignalPower_apply net pt'.p i j).trans
      ((sum_congr rfl fun l _ ↦ div_mul_cancel₀ _ (hv.channelGain_pos i l).ne').trans
        (sum_sub_next _ j))
  have hrate_eq : ∀ i j, pt'.tau i * tailSumRate net pt'.p i j = tailData pt'.d i j := fun i j ↦ by
    change pt.tau i * tailSumRate net pt'.p i j = tailData pt.d i j
    rw [tailSumRate_apply, htsig i j]
    by_cases htau : 0 < pt.tau i
    · simp only [reqTailSignal, htau, ↓reduceIte]
      have hN0 := hv.noisePower_pos.ne'; have hB := hv.bandwidth_pos.ne'; have := htau.ne'
      rw [mul_div_cancel_left₀ _ hN0, add_sub_cancel, Real.logb_rpow zero_lt_two (by norm_num)]
      field_simp
    · have htau0 := le_antisymm (not_lt.mp htau) (hf.tau_nonneg i)
      have htd_nn : 0 ≤ tailData pt.d i j := by
        rw [tailData_apply]; exact sum_nonneg fun l _ ↦ hf.d_nonneg i l
      have htd_le : tailData pt.d i j ≤ 0 := by
        have h := hf.tail_rate_ge i j; rw [htau0, zero_mul] at h; exact h
      rw [htau0, zero_mul, le_antisymm htd_le htd_nn]
  have hpt'_eq : IsTransformedEqFeasible net pt' := (isTransformedEqFeasible_iff net pt').mpr
    ⟨⟨hf.local_latency, hf.offload_latency, hf.time_zero_guard, hf.cloud_zero_guard,
      fun i j ↦ (hrate_eq i j).symm.le, hf.sum_x, hf.sum_f_le,
      fun i j ↦ exactNomaPower_nonneg hv pt.tau (hf.d_nonneg i) j, hp_max, hf.d_nonneg,
      hf.d_le_input, hf.x_nonneg, hf.tau_nonneg, hf.f_nonneg⟩, hrate_eq⟩
  have hobj_le : transformedObjective net pt' ≤ transformedObjective net pt := by
    rw [transformedObjective_def, transformedObjective_def]
    refine add_le_add_right (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ ↦ ?_)
      (sub_nonneg.mpr hv.omega_le_one)) _
    simp only [sum_add_distrib, ← sum_mul]
    exact add_le_add_left (mul_le_mul_of_nonneg_right
      (sum_exactNomaPower_le hv hf i) (hf.tau_nonneg i)) _
  exact ⟨hpt'_eq, hobj_le, isOriginalFeasible_toOriginalPoint hv hpt'_eq,
    (originalObjective_toOriginalPoint net hf.time_zero_guard (pt := pt')).le.trans hobj_le⟩

/-- On any equality-feasible transformed point with `0 < pt.tau i`, `exactNomaPower` recovers `pt.p`
identically. -/
theorem exactNomaPower_eq_of_isTransformedEqFeasible {net : MECNetwork N M} (hv : net.IsValid)
    {pt : TransformedPoint N M} (heq : IsTransformedEqFeasible net pt) {i : Fin N}
    (htau : 0 < pt.tau i) (j : Fin (M i)) :
    exactNomaPower net pt.d pt.tau i j = pt.p i j := by
  rcases (isTransformedEqFeasible_iff net pt).mp heq with ⟨hf, hrate⟩
  have hsig_eq : ∀ l, reqTailSignal net pt.d pt.tau i l = tailSignalPower net pt.p i l := by
    intro l; simp only [reqTailSignal, htau, ↓reduceIte]
    have hlog : Real.logb 2 (1 + tailSignalPower net pt.p i l / net.noisePower) =
        tailData pt.d i l / (net.bandwidth * pt.tau i) := by
      have h := hrate i l; rw [tailSumRate_apply] at h
      rw [eq_div_iff (mul_pos hv.bandwidth_pos htau).ne']; linarith
    have harg := add_pos_of_pos_of_nonneg one_pos
      (div_nonneg (tsig_nn hv (hf.p_nonneg i) l) hv.noisePower_pos.le)
    have hrpow := congrArg ((2 : ℝ) ^ ·) hlog
    rw [Real.rpow_logb two_pos (by norm_num) harg] at hrpow
    rw [← hrpow, add_sub_cancel_left, mul_div_cancel₀ _ hv.noisePower_pos.ne']
  rw [exactNomaPower, hsig_eq j,
    show nextTailVal (reqTailSignal net pt.d pt.tau i) j =
        nextTailVal (tailSignalPower net pt.p i) j
      from by by_cases hj : j.val + 1 < M i <;> simp [nextTailVal, hj, hsig_eq]]
  exact (p_eq_tailSignal_diff hv pt.p i j).symm

/-- On any equality-feasible transformed point, `exactNomaPower` is bounded above by `maxPower`. -/
theorem exactNomaPower_le_maxPower_of_isTransformedEqFeasible {net : MECNetwork N M}
    (hv : net.IsValid) {pt : TransformedPoint N M} (heq : IsTransformedEqFeasible net pt)
    (i : Fin N) (j : Fin (M i)) :
    exactNomaPower net pt.d pt.tau i j ≤ net.maxPower i j := by
  rcases eq_or_lt_of_le (((isTransformedEqFeasible_iff net pt).mp heq).1.tau_nonneg i) with
    htau0 | htau_pos
  · have h0 : ∀ l, reqTailSignal net pt.d pt.tau i l = 0 := fun l ↦ by
      simp [reqTailSignal, ← htau0]
    rw [exactNomaPower, h0 j,
      show nextTailVal (reqTailSignal net pt.d pt.tau i) j = 0 by
        by_cases hj : j.val + 1 < M i <;> simp [nextTailVal, hj, h0],
      sub_zero, zero_div]
    exact hv.maxPower_nonneg i j
  · rw [exactNomaPower_eq_of_isTransformedEqFeasible hv heq htau_pos j]
    exact ((isTransformedEqFeasible_iff net pt).mp heq).1.p_le_max i j

/-- Feasible set of the equality-constrained transformed resource allocation problem. -/
def transformedEqFeasibleSet (net : MECNetwork N M) : Set (TransformedPoint N M) :=
  {pt | IsTransformedEqFeasible net pt}

theorem transformedEqFeasibleSet_def (net : MECNetwork N M) :
    transformedEqFeasibleSet net = {pt | IsTransformedEqFeasible net pt} := by rfl

@[simp, grind =]
theorem mem_transformedEqFeasibleSet_iff (net : MECNetwork N M) (pt : TransformedPoint N M) :
    pt ∈ transformedEqFeasibleSet net ↔ IsTransformedEqFeasible net pt := by rfl

/-- Unconditional equivalence of global minimum values and minimizers between the original problem
and the equality-constrained transformed problem. -/
theorem lemma1_eq_optimal_equivalence {net : MECNetwork N M} (hv : net.IsValid) (v : ℝ) :
    (∃ pt ∈ originalFeasibleSet net, originalObjective net pt = v ∧
        IsMinOn (originalObjective net) (originalFeasibleSet net) pt) ↔
      (∃ pt' ∈ transformedEqFeasibleSet net, transformedObjective net pt' = v ∧
        IsMinOn (transformedObjective net) (transformedEqFeasibleSet net) pt') := by
  constructor
  · rintro ⟨pt, hpt_mem, hval, hmin⟩; have hf := (mem_originalFeasibleSet_iff net pt).mp hpt_mem
    refine ⟨toTransformedPoint pt, (mem_transformedEqFeasibleSet_iff net _).mpr
      (isTransformedEqFeasible_toTransformedPoint hv hf),
      (transformedObjective_toTransformedPoint net pt).trans hval, fun q hq_mem ↦ ?_⟩
    have hq_eq := (mem_transformedEqFeasibleSet_iff net q).mp hq_mem
    have hq_orig := isOriginalFeasible_toOriginalPoint hv hq_eq
    have hguard := ((isTransformedEqFeasible_iff net q).mp hq_eq).1.time_zero_guard
    change transformedObjective net (toTransformedPoint pt) ≤ transformedObjective net q
    rw [transformedObjective_toTransformedPoint, ← originalObjective_toOriginalPoint net hguard]
    exact hmin ((mem_originalFeasibleSet_iff net _).mpr hq_orig)
  · rintro ⟨pt', hpt'_mem, hval, hmin⟩
    have hpt'_eq := (mem_transformedEqFeasibleSet_iff net pt').mp hpt'_mem
    have hguard := ((isTransformedEqFeasible_iff net pt').mp hpt'_eq).1.time_zero_guard
    refine ⟨toOriginalPoint pt', (mem_originalFeasibleSet_iff net _).mpr
      (isOriginalFeasible_toOriginalPoint hv hpt'_eq),
      (originalObjective_toOriginalPoint net hguard).trans hval, fun q hq_mem ↦ ?_⟩
    have hq := (mem_originalFeasibleSet_iff net q).mp hq_mem
    change originalObjective net (toOriginalPoint pt') ≤ originalObjective net q
    rw [originalObjective_toOriginalPoint net hguard,
      ← transformedObjective_toTransformedPoint net q]
    exact hmin ((mem_transformedEqFeasibleSet_iff net _).mpr
      (isTransformedEqFeasible_toTransformedPoint hv hq))

/-! ### Block Convexity of the Transformed Problem -/

private lemma comb_le {x y c a b : ℝ} (hx : x ≤ c) (hy : y ≤ c) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) : a * x + b * y ≤ c := by
  have hc : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
  linarith [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb]

private lemma le_comb {x y c a b : ℝ} (hx : c ≤ x) (hy : c ≤ y) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) : c ≤ a * x + b * y := by
  have hc : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
  linarith [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb]

private lemma zero_guard_comb {x y a b : ℝ} {P : Prop} (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hab : a + b = 1) (hx0 : x = 0 → P) (hy0 : y = 0 → P)
    (h : a * x + b * y = 0) : P := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1; exact hy0 (by linarith)
  · exact hx0 (by nlinarith)

private lemma div_comb_le {c x y a b : ℝ} (hc : 0 ≤ c) (hx : 0 < x) (hy : 0 < y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    c / (a * x + b * y) ≤ a * (c / x) + b * (c / y) := by
  have hden : 0 < a * x + b * y := by
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1; linarith
    · linarith [mul_pos ha_pos hx, mul_nonneg hb hy.le]
  rw [div_le_iff₀ hden]; have hxy := mul_pos hx hy
  suffices h : c * (x * y) ≤ (a * (c / x) + b * (c / y)) * (x * y) * (a * x + b * y) by nlinarith
  have hsimp : (a * (c / x) + b * (c / y)) * (x * y) = a * c * y + b * c * x := by
    field_simp [hx.ne', hy.ne']
  have hid : (a * c * y + b * c * x) * (a * x + b * y) - c * (a + b) ^ 2 * (x * y) =
      a * b * c * (x - y) ^ 2 := by ring
  have hnn : 0 ≤ a * b * c * (x - y) ^ 2 := by positivity
  rw [hsimp]; rw [hab, one_pow, mul_one] at hid; linarith

private lemma logb_two_concave {u v a b : ℝ} (hu : 0 < u) (hv : 0 < v) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) : a * Real.logb 2 u + b * Real.logb 2 v ≤ Real.logb 2 (a * u + b * v) := by
  have hlog :=
    strictConcaveOn_log_Ioi.concaveOn.2 (Set.mem_Ioi.mpr hu) (Set.mem_Ioi.mpr hv) ha hb hab
  simp only [smul_eq_mul] at hlog
  simpa only [Real.logb, add_div, mul_div_assoc] using
    div_le_div_of_nonneg_right hlog (Real.log_pos one_lt_two).le

/-- Concavity of `tailSumRate net p i j` on the nonnegative power orthant. -/
theorem concaveOn_tailSumRate {net : MECNetwork N M} (hv : net.IsValid)
    (i : Fin N) (j : Fin (M i)) :
    ConcaveOn ℝ {p : ∀ i, Fin (M i) → ℝ | ∀ i j, 0 ≤ p i j} (fun p ↦ tailSumRate net p i j) := by
  refine ⟨fun p₁ hp₁ p₂ hp₂ a b ha hb _ i' j' ↦ add_nonneg (mul_nonneg ha (hp₁ i' j'))
    (mul_nonneg hb (hp₂ i' j')), fun p₁ hp₁ p₂ hp₂ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, tailSumRate_apply]; have hN0 := hv.noisePower_pos
  have hu₁ := add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (tsig_nn hv (hp₁ i) j) hN0.le)
  have hu₂ := add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (tsig_nn hv (hp₂ i) j) hN0.le)
  have hsig : tailSignalPower net (a • p₁ + b • p₂) i j =
      a * tailSignalPower net p₁ i j + b * tailSignalPower net p₂ i j := by
    rw [tailSignalPower_apply, tailSignalPower_apply, tailSignalPower_apply,
      mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun l _ ↦ by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [show 1 + tailSignalPower net (a • p₁ + b • p₂) i j / net.noisePower =
      a * (1 + tailSignalPower net p₁ i j / net.noisePower) +
      b * (1 + tailSignalPower net p₂ i j / net.noisePower) by
        rw [hsig]; conv_lhs => enter [1]; rw [← hab]
        ring]
  linarith [mul_le_mul_of_nonneg_left (logb_two_concave hu₁ hu₂ ha hb hab) hv.bandwidth_pos.le]

/-- Feasibility slice in `(d, x, p)` of the transformed problem for fixed `(τ, f, T)`. -/
def sliceDXPSet (net : MECNetwork N M) (tau : Fin N → ℝ) (f : ∀ i, Fin (M i) → ℝ) (T : ℝ) :
    Set ((∀ i, Fin (M i) → ℝ) × (Fin N → ℝ) × (∀ i, Fin (M i) → ℝ)) :=
  {y | IsTransformedFeasible net ⟨y.1, y.2.1, tau, f, y.2.2, T⟩}

theorem sliceDXPSet_def (net : MECNetwork N M) (tau : Fin N → ℝ) (f : ∀ i, Fin (M i) → ℝ) (T : ℝ) :
    sliceDXPSet net tau f T = {y | IsTransformedFeasible net ⟨y.1, y.2.1, tau, f, y.2.2, T⟩} := by
  rfl
@[simp, grind =] theorem mem_sliceDXPSet_iff (net : MECNetwork N M) (tau : Fin N → ℝ)
    (f : ∀ i, Fin (M i) → ℝ) (T : ℝ)
    (y : (∀ i, Fin (M i) → ℝ) × (Fin N → ℝ) × (∀ i, Fin (M i) → ℝ)) :
    y ∈ sliceDXPSet net tau f T ↔ IsTransformedFeasible net ⟨y.1, y.2.1, tau, f, y.2.2, T⟩ := by rfl

/-- Convexity of the feasible set in `(d, x, p)` for fixed `(τ, f, T)`. -/
theorem lemma2_convex_sliceDXPSet {net : MECNetwork N M} (hv : net.IsValid)
    (tau : Fin N → ℝ) (f : ∀ i, Fin (M i) → ℝ) (T : ℝ) : Convex ℝ (sliceDXPSet net tau f T) := by
  intro y₁ hy₁ y₂ hy₂ a b ha hb hab; rw [mem_sliceDXPSet_iff] at hy₁ hy₂ ⊢
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i hx ↦ zero_guard_comb (hy₁.x_nonneg i) (hy₂.x_nonneg i)
      ha hb hab (hy₁.time_zero_guard i) (hy₂.time_zero_guard i) hx,
    fun i j hf0 ↦ ?_, fun i j ↦ ?_, ?_, hy₁.sum_f_le,
    fun i j ↦ add_nonneg (mul_nonneg ha (hy₁.p_nonneg i j)) (mul_nonneg hb (hy₂.p_nonneg i j)),
    fun i j ↦ comb_le (hy₁.p_le_max i j) (hy₂.p_le_max i j) ha hb hab,
    fun i j ↦ add_nonneg (mul_nonneg ha (hy₁.d_nonneg i j)) (mul_nonneg hb (hy₂.d_nonneg i j)),
    fun i j ↦ comb_le (hy₁.d_le_input i j) (hy₂.d_le_input i j) ha hb hab,
    fun i ↦ add_nonneg (mul_nonneg ha (hy₁.x_nonneg i)) (mul_nonneg hb (hy₂.x_nonneg i)),
    hy₁.tau_nonneg, hy₁.f_nonneg⟩
  · have h1 : localTime net y₁.1 i j ≤ T := hy₁.local_latency i j
    have h2 : localTime net y₂.1 i j ≤ T := hy₂.local_latency i j
    change localTime net (a • y₁.1 + b • y₂.1) i j ≤ T
    simp only [localTime_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 ⊢
    rw [show net.cyclesPerBit i j * (net.inputBits i j - (a * y₁.1 i j + b * y₂.1 i j)) /
        net.localCap i j =
      a * (net.cyclesPerBit i j * (net.inputBits i j - y₁.1 i j) / net.localCap i j) +
      b * (net.cyclesPerBit i j * (net.inputBits i j - y₂.1 i j) / net.localCap i j) by
        conv_lhs => enter [1, 2, 1]; rw [← one_mul (net.inputBits i j), ← hab]
        ring]
    exact comb_le h1 h2 ha hb hab
  · have h1 : tau i / y₁.2.1 i + net.cyclesPerBit i j * y₁.1 i j / f i j ≤ T :=
      hy₁.offload_latency i j
    have h2 : tau i / y₂.2.1 i + net.cyclesPerBit i j * y₂.1 i j / f i j ≤ T :=
      hy₂.offload_latency i j
    change tau i / (a * y₁.2.1 i + b * y₂.2.1 i) +
      net.cyclesPerBit i j * (a * y₁.1 i j + b * y₂.1 i j) / f i j ≤ T
    have htau_nn : 0 ≤ tau i := hy₁.tau_nonneg i
    have htau_div : tau i / (a * y₁.2.1 i + b * y₂.2.1 i) ≤
        a * (tau i / y₁.2.1 i) + b * (tau i / y₂.2.1 i) := by
      rcases eq_or_lt_of_le htau_nn with htau0 | htau_pos
      · rw [← htau0]; simp only [zero_div, mul_zero, add_zero, le_rfl]
      · exact div_comb_le htau_pos.le
          (lt_of_le_of_ne (hy₁.x_nonneg i) fun h0 ↦ htau_pos.ne' (hy₁.time_zero_guard i h0.symm))
          (lt_of_le_of_ne (hy₂.x_nonneg i) fun h0 ↦ htau_pos.ne' (hy₂.time_zero_guard i h0.symm))
          ha hb hab
    rw [show net.cyclesPerBit i j * (a * y₁.1 i j + b * y₂.1 i j) / f i j =
        a * (net.cyclesPerBit i j * y₁.1 i j / f i j) +
        b * (net.cyclesPerBit i j * y₂.1 i j / f i j) by ring]
    linarith [comb_le h1 h2 ha hb hab]
  · change a * y₁.1 i j + b * y₂.1 i j = 0
    have h1 : y₁.1 i j = 0 := hy₁.cloud_zero_guard i j hf0
    have h2 : y₂.1 i j = 0 := hy₂.cloud_zero_guard i j hf0
    rw [h1, h2]; ring
  · have htd :
        tailData (a • y₁.1 + b • y₂.1) i j = a * tailData y₁.1 i j + b * tailData y₂.1 i j := by
      rw [tailData_apply, tailData_apply, tailData_apply, mul_sum, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun l _ ↦ by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hconc := (concaveOn_tailSumRate hv i j).2 hy₁.p_nonneg hy₂.p_nonneg ha hb hab
    simp only [smul_eq_mul] at hconc
    have hmul := mul_le_mul_of_nonneg_left hconc (hy₁.tau_nonneg i)
    have h1 : tailData y₁.1 i j ≤ tau i * tailSumRate net y₁.2.2 i j := hy₁.tail_rate_ge i j
    have h2 : tailData y₂.1 i j ≤ tau i * tailSumRate net y₂.2.2 i j := hy₂.tail_rate_ge i j
    change tailData (a • y₁.1 + b • y₂.1) i j ≤
      tau i * tailSumRate net (a • y₁.2.2 + b • y₂.2.2) i j
    rw [htd]; nlinarith
  · have h1 : ∑ i, y₁.2.1 i = 1 := hy₁.sum_x; have h2 : ∑ i, y₂.2.1 i = 1 := hy₂.sum_x
    change ∑ i, (a * y₁.2.1 i + b * y₂.2.1 i) = 1
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, h1, h2]; linarith

/-- Convexity of the objective in `(d, x, p)` on `sliceDXPSet net tau f T`. -/
theorem lemma2_convexOn_sliceDXPObjective {net : MECNetwork N M} (hv : net.IsValid)
    (tau : Fin N → ℝ) (f : ∀ i, Fin (M i) → ℝ) (T : ℝ) :
    ConvexOn ℝ (sliceDXPSet net tau f T)
      (fun y ↦ transformedObjective net ⟨y.1, y.2.1, tau, f, y.2.2, T⟩) := by
  refine ⟨lemma2_convex_sliceDXPSet hv tau f T, fun y₁ _ y₂ _ a b _ _ hab ↦ le_of_eq ?_⟩
  simp only [transformedObjective_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hT : net.omega * T = a * (net.omega * T) + b * (net.omega * T) := by
    rw [← add_mul, hab, one_mul]
  have hsum : ∑ i, ∑ j, ((a * y₁.2.2 i j + b * y₂.2.2 i j) * tau i +
        net.cyclesPerBit i j * net.energyPerCycle i j *
          (net.inputBits i j - (a * y₁.1 i j + b * y₂.1 i j))) =
    a * (∑ i, ∑ j, (y₁.2.2 i j * tau i +
        net.cyclesPerBit i j * net.energyPerCycle i j * (net.inputBits i j - y₁.1 i j))) +
    b * (∑ i, ∑ j, (y₂.2.2 i j * tau i +
        net.cyclesPerBit i j * net.energyPerCycle i j * (net.inputBits i j - y₂.1 i j))) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]; refine sum_congr rfl fun i _ ↦ ?_
    rw [mul_sum, mul_sum, ← sum_add_distrib]; refine sum_congr rfl fun j _ ↦ ?_
    conv_lhs => enter [2, 2, 1]; rw [← one_mul (net.inputBits i j), ← hab]
    ring
  rw [hsum]; conv_lhs => rw [hT]
  ring

/-- Feasibility slice in `(τ, f, T)` of the transformed problem for fixed `(d, x, p)`. -/
def sliceTauFTSet (net : MECNetwork N M) (d : ∀ i, Fin (M i) → ℝ) (x : Fin N → ℝ)
    (p : ∀ i, Fin (M i) → ℝ) : Set ((Fin N → ℝ) × (∀ i, Fin (M i) → ℝ) × ℝ) :=
  {z | IsTransformedFeasible net ⟨d, x, z.1, z.2.1, p, z.2.2⟩}

theorem sliceTauFTSet_def (net : MECNetwork N M) (d : ∀ i, Fin (M i) → ℝ) (x : Fin N → ℝ)
    (p : ∀ i, Fin (M i) → ℝ) :
    sliceTauFTSet net d x p = {z | IsTransformedFeasible net ⟨d, x, z.1, z.2.1, p, z.2.2⟩} := by rfl
@[simp, grind =] theorem mem_sliceTauFTSet_iff (net : MECNetwork N M) (d : ∀ i, Fin (M i) → ℝ)
    (x : Fin N → ℝ) (p : ∀ i, Fin (M i) → ℝ) (z : (Fin N → ℝ) × (∀ i, Fin (M i) → ℝ) × ℝ) :
    z ∈ sliceTauFTSet net d x p ↔ IsTransformedFeasible net ⟨d, x, z.1, z.2.1, p, z.2.2⟩ := by rfl

/-- Convexity of the feasible set in `(τ, f, T)` for fixed `(d, x, p)`. -/
theorem lemma2_convex_sliceTauFTSet {net : MECNetwork N M} (hv : net.IsValid)
    (d : ∀ i, Fin (M i) → ℝ) (x : Fin N → ℝ) (p : ∀ i, Fin (M i) → ℝ) :
    Convex ℝ (sliceTauFTSet net d x p) := by
  intro z₁ hz₁ z₂ hz₂ a b ha hb hab; rw [mem_sliceTauFTSet_iff] at hz₁ hz₂ ⊢
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i hx0 ↦ ?_,
    fun i j hf0 ↦ zero_guard_comb (hz₁.f_nonneg i j) (hz₂.f_nonneg i j) ha hb hab
      (hz₁.cloud_zero_guard i j) (hz₂.cloud_zero_guard i j) hf0,
    fun i j ↦ ?_, hz₁.sum_x, ?_, hz₁.p_nonneg, hz₁.p_le_max, hz₁.d_nonneg, hz₁.d_le_input,
    hz₁.x_nonneg,
    fun i ↦ add_nonneg (mul_nonneg ha (hz₁.tau_nonneg i)) (mul_nonneg hb (hz₂.tau_nonneg i)),
    fun i j ↦ add_nonneg (mul_nonneg ha (hz₁.f_nonneg i j)) (mul_nonneg hb (hz₂.f_nonneg i j))⟩
  · have h1 : localTime net d i j ≤ z₁.2.2 := hz₁.local_latency i j
    have h2 : localTime net d i j ≤ z₂.2.2 := hz₂.local_latency i j
    exact le_comb h1 h2 ha hb hab
  · change (a * z₁.1 i + b * z₂.1 i) / x i +
      net.cyclesPerBit i j * d i j / (a * z₁.2.1 i j + b * z₂.2.1 i j) ≤ a * z₁.2.2 + b * z₂.2.2
    have hd_nn : 0 ≤ d i j := hz₁.d_nonneg i j
    have hf_div : net.cyclesPerBit i j * d i j / (a * z₁.2.1 i j + b * z₂.2.1 i j) ≤
        a * (net.cyclesPerBit i j * d i j / z₁.2.1 i j) +
          b * (net.cyclesPerBit i j * d i j / z₂.2.1 i j) := by
      rcases eq_or_lt_of_le hd_nn with hd0 | hd_pos
      · rw [← hd0]; simp only [mul_zero, zero_div, add_zero, le_rfl]
      · exact div_comb_le (mul_pos (hv.cyclesPerBit_pos i j) hd_pos).le
          (lt_of_le_of_ne (hz₁.f_nonneg i j) fun h0 ↦ hd_pos.ne' (hz₁.cloud_zero_guard i j h0.symm))
          (lt_of_le_of_ne (hz₂.f_nonneg i j) fun h0 ↦ hd_pos.ne' (hz₂.cloud_zero_guard i j h0.symm))
          ha hb hab
    have h1 : z₁.1 i / x i + net.cyclesPerBit i j * d i j / z₁.2.1 i j ≤ z₁.2.2 :=
      hz₁.offload_latency i j
    have h2 : z₂.1 i / x i + net.cyclesPerBit i j * d i j / z₂.2.1 i j ≤ z₂.2.2 :=
      hz₂.offload_latency i j
    rw [show (a * z₁.1 i + b * z₂.1 i) / x i = a * (z₁.1 i / x i) + b * (z₂.1 i / x i) by ring]
    linarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h2 hb]
  · change a * z₁.1 i + b * z₂.1 i = 0
    have h1 : z₁.1 i = 0 := hz₁.time_zero_guard i hx0
    have h2 : z₂.1 i = 0 := hz₂.time_zero_guard i hx0
    rw [h1, h2]; ring
  · change tailData d i j ≤ (a * z₁.1 i + b * z₂.1 i) * tailSumRate net p i j
    have h1 : tailData d i j ≤ z₁.1 i * tailSumRate net p i j := hz₁.tail_rate_ge i j
    have h2 : tailData d i j ≤ z₂.1 i * tailSumRate net p i j := hz₂.tail_rate_ge i j
    rw [add_mul, mul_assoc, mul_assoc]; exact le_comb h1 h2 ha hb hab
  · change ∑ i, ∑ j, (a * z₁.2.1 i j + b * z₂.2.1 i j) ≤ net.cloudCap
    have h1 : ∑ i, ∑ j, z₁.2.1 i j ≤ net.cloudCap := hz₁.sum_f_le
    have h2 : ∑ i, ∑ j, z₂.2.1 i j ≤ net.cloudCap := hz₂.sum_f_le
    simp only [sum_add_distrib, ← mul_sum]; exact comb_le h1 h2 ha hb hab

/-- Convexity of the objective in `(τ, f, T)` on `sliceTauFTSet net d x p`. -/
theorem lemma2_convexOn_sliceTauFTObjective {net : MECNetwork N M} (hv : net.IsValid)
    (d : ∀ i, Fin (M i) → ℝ) (x : Fin N → ℝ) (p : ∀ i, Fin (M i) → ℝ) :
    ConvexOn ℝ (sliceTauFTSet net d x p)
      (fun z ↦ transformedObjective net ⟨d, x, z.1, z.2.1, p, z.2.2⟩) := by
  refine ⟨lemma2_convex_sliceTauFTSet hv d x p, fun z₁ _ z₂ _ a b _ _ hab ↦ le_of_eq ?_⟩
  simp only [transformedObjective_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hsum : ∑ i, ∑ j, (p i j * (a * z₁.1 i + b * z₂.1 i) +
        net.cyclesPerBit i j * net.energyPerCycle i j * (net.inputBits i j - d i j)) =
    a * (∑ i, ∑ j, (p i j * z₁.1 i +
        net.cyclesPerBit i j * net.energyPerCycle i j * (net.inputBits i j - d i j))) +
    b * (∑ i, ∑ j, (p i j * z₂.1 i +
        net.cyclesPerBit i j * net.energyPerCycle i j * (net.inputBits i j - d i j))) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]; refine sum_congr rfl fun i _ ↦ ?_
    rw [mul_sum, mul_sum, ← sum_add_distrib]; refine sum_congr rfl fun j _ ↦ ?_
    conv_lhs => enter [2]; rw [← one_mul (net.cyclesPerBit i j * _ * _), ← hab]
    ring
  rw [hsum]; ring

/-! ### Offloading Latency Tightness at Optimality -/

/-- Cloud CPU capacity tightening map setting `\bar f_{ij} = C_{ij} d_{ij} / (T - τ_i / x_i)`
whenever `d_{ij} ≠ 0` and `\bar f_{ij} = 0` when `d_{ij} = 0`. -/
noncomputable def tightenCloudAlloc (net : MECNetwork N M) (pt : TransformedPoint N M) :
    TransformedPoint N M :=
  ⟨pt.d, pt.x, pt.tau, fun i j ↦ if pt.d i j = 0 then 0
    else net.cyclesPerBit i j * pt.d i j / (pt.T - pt.tau i / pt.x i), pt.p, pt.T⟩

theorem tightenCloudAlloc_def (net : MECNetwork N M) (pt : TransformedPoint N M) :
    tightenCloudAlloc net pt = ⟨pt.d, pt.x, pt.tau, fun i j ↦ if pt.d i j = 0 then 0
      else net.cyclesPerBit i j * pt.d i j / (pt.T - pt.tau i / pt.x i), pt.p, pt.T⟩ := by rfl
@[simp, grind =] theorem tightenCloudAlloc_d (net : MECNetwork N M) (pt : TransformedPoint N M) :
    (tightenCloudAlloc net pt).d = pt.d := by rfl
@[simp, grind =] theorem tightenCloudAlloc_x (net : MECNetwork N M) (pt : TransformedPoint N M) :
    (tightenCloudAlloc net pt).x = pt.x := by rfl
@[simp, grind =] theorem tightenCloudAlloc_tau (net : MECNetwork N M) (pt : TransformedPoint N M) :
    (tightenCloudAlloc net pt).tau = pt.tau := by rfl
@[simp, grind =] theorem tightenCloudAlloc_f (net : MECNetwork N M) (pt : TransformedPoint N M)
    (i : Fin N) (j : Fin (M i)) : (tightenCloudAlloc net pt).f i j = if pt.d i j = 0 then 0
      else net.cyclesPerBit i j * pt.d i j / (pt.T - pt.tau i / pt.x i) := by rfl
@[simp, grind =] theorem tightenCloudAlloc_p (net : MECNetwork N M) (pt : TransformedPoint N M) :
    (tightenCloudAlloc net pt).p = pt.p := by rfl
@[simp, grind =] theorem tightenCloudAlloc_T (net : MECNetwork N M) (pt : TransformedPoint N M) :
    (tightenCloudAlloc net pt).T = pt.T := by rfl

/-- `tightenCloudAlloc` leaves the transformed objective unchanged. -/
theorem transformedObjective_tightenCloudAlloc (net : MECNetwork N M) (pt : TransformedPoint N M) :
    transformedObjective net (tightenCloudAlloc net pt) = transformedObjective net pt := by
  simp only [transformedObjective_apply, tightenCloudAlloc_T, tightenCloudAlloc_p,
    tightenCloudAlloc_tau, tightenCloudAlloc_d]

private lemma tighten_props {net : MECNetwork N M} (hv : net.IsValid)
    {pt : TransformedPoint N M} (hf : IsTransformedFeasible net pt) (i : Fin N) (j : Fin (M i)) :
    0 ≤ (tightenCloudAlloc net pt).f i j ∧ (tightenCloudAlloc net pt).f i j ≤ pt.f i j ∧
      ((tightenCloudAlloc net pt).f i j = 0 → pt.d i j = 0) ∧
      pt.tau i / pt.x i + net.cyclesPerBit i j * pt.d i j / (tightenCloudAlloc net pt).f i j ≤
        pt.T ∧ (0 < pt.d i j → pt.tau i / pt.x i +
          net.cyclesPerBit i j * pt.d i j / (tightenCloudAlloc net pt).f i j = pt.T) := by
  rw [tightenCloudAlloc_f]; rcases eq_or_lt_of_le (hf.d_nonneg i j) with hd0 | hd_pos
  · have hoff := hf.offload_latency i j; rw [← hd0] at hoff ⊢
    simp only [↓reduceIte, le_rfl, imp_self, mul_zero, zero_div, add_zero, lt_irrefl,
      IsEmpty.forall_iff, true_and, and_true] at hoff ⊢; exact ⟨hf.f_nonneg i j, hoff⟩
  · have hd_ne := hd_pos.ne'; simp only [hd_ne, ↓reduceIte]
    have hCd := mul_pos (hv.cyclesPerBit_pos i j) hd_pos
    have hf_pos := lt_of_le_of_ne (hf.f_nonneg i j) fun h0 ↦ hd_ne (hf.cloud_zero_guard i j h0.symm)
    have hrem_ge : net.cyclesPerBit i j * pt.d i j / pt.f i j ≤ pt.T - pt.tau i / pt.x i := by
      linarith [hf.offload_latency i j]
    have hrem_pos := lt_of_lt_of_le (div_pos hCd hf_pos) hrem_ge
    have hf'_pos := div_pos hCd hrem_pos
    have heq_T : pt.tau i / pt.x i + net.cyclesPerBit i j * pt.d i j /
        (net.cyclesPerBit i j * pt.d i j / (pt.T - pt.tau i / pt.x i)) = pt.T := by
      rw [div_div_cancel₀ hCd.ne']; ring
    exact ⟨hf'_pos.le, (div_le_iff₀ hrem_pos).mpr (by linarith [(div_le_iff₀ hf_pos).mp hrem_ge]),
      fun h0 ↦ absurd h0 hf'_pos.ne', heq_T.le, fun _ ↦ heq_T⟩

/-- `tightenCloudAlloc` preserves feasibility of any transformed point. -/
theorem isTransformedFeasible_tightenCloudAlloc {net : MECNetwork N M} (hv : net.IsValid)
    {pt : TransformedPoint N M} (hf : IsTransformedFeasible net pt) :
    IsTransformedFeasible net (tightenCloudAlloc net pt) :=
  ⟨hf.local_latency, fun i j ↦ (tighten_props hv hf i j).2.2.2.1, hf.time_zero_guard,
    fun i j ↦ (tighten_props hv hf i j).2.2.1, hf.tail_rate_ge, hf.sum_x,
    (sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ (tighten_props hv hf i j).2.1).trans hf.sum_f_le,
    hf.p_nonneg, hf.p_le_max, hf.d_nonneg, hf.d_le_input, hf.x_nonneg, hf.tau_nonneg,
    fun i j ↦ (tighten_props hv hf i j).1⟩

/-- For any optimal solution `pt` of the transformed problem, `tightenCloudAlloc net pt` is also
optimal with identical objective value and achieves offloading latency equality for `0 < d_{ij}`. -/
theorem lemma3_exists_optimal_offload_latency_eq {net : MECNetwork N M} (hv : net.IsValid)
    {pt : TransformedPoint N M} (hf : IsTransformedFeasible net pt)
    (hmin : IsMinOn (transformedObjective net) (transformedFeasibleSet net) pt) :
    let pt' := tightenCloudAlloc net pt
    pt' ∈ transformedFeasibleSet net ∧
      IsMinOn (transformedObjective net) (transformedFeasibleSet net) pt' ∧
      transformedObjective net pt' = transformedObjective net pt ∧
      ∀ i j, 0 < pt'.d i j →
        pt'.tau i / pt'.x i + net.cyclesPerBit i j * pt'.d i j / pt'.f i j = pt'.T :=
  ⟨(mem_transformedFeasibleSet_iff net _).mpr (isTransformedFeasible_tightenCloudAlloc hv hf),
    fun q hq ↦ by
      change transformedObjective net (tightenCloudAlloc net pt) ≤ transformedObjective net q
      rw [transformedObjective_tightenCloudAlloc]; exact hmin hq,
    transformedObjective_tightenCloudAlloc net pt,
    fun i j hd ↦ (tighten_props hv hf i j).2.2.2.2 hd⟩

/-- Whenever tightened cloud CPU demand saturates `net.cloudCap`, `pt` itself already satisfies
offloading latency equality at every user with `0 < d_{ij}`. -/
theorem lemma3_offload_latency_eq_of_tight_cloudCap {net : MECNetwork N M} (hv : net.IsValid)
    {pt : TransformedPoint N M} (hf : IsTransformedFeasible net pt)
    (htight : ∑ i, ∑ j, (tightenCloudAlloc net pt).f i j = net.cloudCap)
    {i : Fin N} {j : Fin (M i)} (hd : 0 < pt.d i j) :
    pt.tau i / pt.x i + net.cyclesPerBit i j * pt.d i j / pt.f i j = pt.T := by
  have hle : ∀ i' j', (tightenCloudAlloc net pt).f i' j' ≤ pt.f i' j' :=
    fun i' j' ↦ (tighten_props hv hf i' j').2.1
  have hsum_eq : ∑ i', ∑ j', (tightenCloudAlloc net pt).f i' j' = ∑ i', ∑ j', pt.f i' j' :=
    le_antisymm (sum_le_sum fun i' _ ↦ sum_le_sum fun j' _ ↦ hle i' j')
      (hf.sum_f_le.trans_eq htight.symm)
  have hsum_i_eq :=
    (sum_eq_sum_iff_of_le fun i' _ ↦ sum_le_sum fun j' _ ↦ hle i' j').mp hsum_eq i (mem_univ i)
  rw [← (sum_eq_sum_iff_of_le fun j' _ ↦ hle i j').mp hsum_i_eq j (mem_univ j)]
  exact (tighten_props hv hf i j).2.2.2.2 hd

/-! ### Counterexamples for Omitted Hypotheses -/

private lemma filter_fin2_zero :
    (univ : Finset (Fin 2)).filter ((0 : Fin 2) ≤ ·) = univ := by ext l; simp

private lemma strictAnti_two_one : StrictAnti (fun j : Fin 2 ↦ if j = 0 then (2 : ℝ) else 1) := by
  intro ⟨a, ha⟩ ⟨b, hb⟩ hab; change a < b at hab
  rcases a with _ | _ | a <;> rcases b with _ | _ | b <;> simp <;> omega

/-- Concrete valid two-user NOMA network possessing a globally optimal solution `pt*` of the
transformed problem with positive `x_i` and `f_{ij}` where offloading latency holds with strict
inequality and no cloud reallocation `f'` can attain equality because `d*_{ij} = 0`. -/
theorem lemma3_counterexample_zero_offload :
    ∃ (net : MECNetwork 1 (fun _ ↦ 2)) (pt0 : TransformedPoint 1 (fun _ ↦ 2)),
      net.IsValid ∧ 0 < net.omega ∧ net.omega < 1 ∧ StrictAnti (net.channelGain 0) ∧
      pt0 ∈ transformedFeasibleSet net ∧
      IsMinOn (transformedObjective net) (transformedFeasibleSet net) pt0 ∧
      ∀ (i : Fin 1) (j : Fin 2), 0 < pt0.x i ∧ 0 < pt0.f i j ∧
        pt0.tau i / pt0.x i + net.cyclesPerBit i j * pt0.d i j / pt0.f i j < pt0.T ∧
        ∀ f' : ℝ, pt0.tau i / pt0.x i + net.cyclesPerBit i j * pt0.d i j / f' ≠ pt0.T := by
  let net : MECNetwork 1 (fun _ ↦ 2) :=
    ⟨fun _ _ ↦ 1, fun _ _ ↦ 1, fun _ _ ↦ 1 / 10, fun _ _ ↦ 1, 1, 10,
      fun _ j ↦ if j = 0 then 2 else 1, 10, fun _ _ ↦ 10, 1 / 2⟩
  let pt0 : TransformedPoint 1 (fun _ ↦ 2) :=
    ⟨fun _ _ ↦ 0, fun _ ↦ 1, fun _ ↦ 0, fun _ _ ↦ 1, fun _ _ ↦ 0, 1⟩
  have hv : net.IsValid := ⟨by norm_num [net], by norm_num [net], fun _ _ ↦ by norm_num [net],
    fun _ _ ↦ by norm_num [net], by norm_num [net],
    fun _ _ ↦ by simp only [net]; split_ifs <;> norm_num, fun _ ↦ strictAnti_two_one.antitone,
    fun _ _ ↦ by norm_num [net], fun _ _ ↦ by norm_num [net], fun _ _ ↦ by norm_num [net],
    by norm_num [net], by norm_num [net]⟩
  have hpt0_feas : pt0 ∈ transformedFeasibleSet net := by
    rw [mem_transformedFeasibleSet_iff]
    exact ⟨fun _ _ ↦ by norm_num [localTime_apply, net, pt0], fun _ _ ↦ by norm_num [net, pt0],
      fun _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ ↦ by simp [tailData_apply, pt0], by simp [pt0],
      by rw [Fin.sum_univ_one, Fin.sum_univ_two]; norm_num [net, pt0],
      fun _ _ ↦ by norm_num [pt0], fun _ _ ↦ by norm_num [net, pt0],
      fun _ _ ↦ by norm_num [pt0], fun _ _ ↦ by norm_num [net, pt0],
      fun _ ↦ by norm_num [pt0], fun _ ↦ by norm_num [pt0], fun _ _ ↦ by norm_num [pt0]⟩
  have hmin : IsMinOn (transformedObjective net) (transformedFeasibleSet net) pt0 := by
    intro pt hpt_mem; change transformedObjective net pt0 ≤ transformedObjective net pt
    have hpt := (mem_transformedFeasibleSet_iff net pt).mp hpt_mem
    rw [show transformedObjective net pt0 = 3 / 5 by
      rw [transformedObjective_apply, Fin.sum_univ_one, Fin.sum_univ_two]; norm_num [net, pt0]]
    have hT_ge : 1 - pt.d 0 0 ≤ pt.T := by
      have hloc := hpt.local_latency 0 0; rw [localTime_apply] at hloc
      norm_num [net] at hloc; linarith
    have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
      rw [one_div, Real.log_inv] at h; linarith
    let u := (pt.p 0 0 * 2 + pt.p 0 1 * 1) / 10
    have hlogb_le : Real.logb 2 (1 + u) ≤ 2 * u := by
      have hu_nn : 0 ≤ u := by dsimp [u]; positivity [hpt.p_nonneg 0 0, hpt.p_nonneg 0 1]
      rw [Real.logb, div_le_iff₀ (Real.log_pos one_lt_two)]
      nlinarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + u)]
    have hrate := hpt.tail_rate_ge 0 0
    rw [tailData_apply, tailSumRate_apply, tailSignalPower_apply, filter_fin2_zero,
      Fin.sum_univ_two, Fin.sum_univ_two, show net.bandwidth = 1 from rfl, one_mul,
      show (pt.p 0 0 * net.channelGain 0 0 + pt.p 0 1 * net.channelGain 0 1) / net.noisePower = u
        by norm_num [net, MECNetwork.noisePower_eq, u]] at hrate
    have hmul := mul_le_mul_of_nonneg_left hlogb_le (hpt.tau_nonneg 0)
    have htau_u : pt.tau 0 * (2 * u) =
        (2 / 5) * (pt.p 0 0 * pt.tau 0) + (1 / 5) * (pt.p 0 1 * pt.tau 0) := by dsimp [u]; ring
    have hp1_nn := mul_nonneg (hpt.p_nonneg 0 1) (hpt.tau_nonneg 0)
    rw [transformedObjective_apply, Fin.sum_univ_one, Fin.sum_univ_two]
    norm_num [net]; linarith [hpt.d_nonneg 0 0, hpt.d_nonneg 0 1]
  exact ⟨net, pt0, hv, by norm_num [net], by norm_num [net], strictAnti_two_one, hpt0_feas, hmin,
    fun _ _ ↦ ⟨by norm_num [pt0], by norm_num [pt0], by norm_num [net, pt0],
      fun _ ↦ by norm_num [net, pt0]⟩⟩

end Papers.arxiv_1908_04689
