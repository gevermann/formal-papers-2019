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

public import Papers.arxiv_1908_04689.EquivalenceAndConvexity
public import Mathlib.Order.Filter.Extr
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Global Minimum Attainment and Relaxed Lemma 1 Optimal Equivalence

This module completes the equivalence analysis for the relaxed transformed Problem (11) from
`arXiv:1908.04689v1` under standard Lean axioms: global minimum attainment on
`transformedFeasibleSet`, optimal equivalence with Problem (10), active SIC tail sum-rate equality
at optimality under non-binding strong-user power caps, a joint non-vacuity witness for non-binding
caps, and a binding-cap counterexample.

## Main declarations

- `Papers.arxiv_1908_04689.exists_isMinOn_transformedFeasibleSet`: global minimum attainment on
  `transformedFeasibleSet` whenever `0 < ω` and at least one group is nonempty.
- `Papers.arxiv_1908_04689.lemma1_optimal_equivalence`: equivalence of optimal values and
  minimizers between the original and relaxed transformed formulations when exact-rate powers at
  transformed minimizers satisfy maximal transmit power budgets.
- `Papers.arxiv_1908_04689.lemma1_tail_rate_eq_at_optimum`,
  `Papers.arxiv_1908_04689.lemma1_optimal_equivalence_of_nonbinding`: active SIC tail sum-rate
  equality and full equivalence under `0 < ω < 1`, strictly decreasing channel gains, and
  non-binding strong-user power caps on active groups at optimality.
- `Papers.arxiv_1908_04689.lemma1_nonbinding_witness`: concrete valid two-user network where
  strictly decreasing gains, `0 < ω < 1`, and non-binding strong-user power caps at every
  active-group minimizer hold jointly.
- `Papers.arxiv_1908_04689.lemma1_counterexample_binding_maxPower`: concrete valid two-user network
  where a binding strong-user power cap causes strict relaxation gap `opt(11) < opt(10)`.

## Source correspondence

- `NOMA_MEC_long_arxiv.tex` (`arXiv:1908.04689v1`), Section III-A (Lemma 1, Problems (10)–(11))
  and Appendix A (Eq. (A.1) and Footnote 2).
- See `README.md` (`## Formalization Notes`) for the binding strong-user power-cap note.
-/

public section
namespace Papers.arxiv_1908_04689
open Finset
variable {N : ℕ} {M : Fin N → ℕ}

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

private lemma tint_nn {net : MECNetwork N M} (hv : net.IsValid) {p : ∀ i, Fin (M i) → ℝ} {i : Fin N}
    (hp : ∀ l, 0 ≤ p i l) (j : Fin (M i)) : 0 ≤ tailInterference net p i j := by
  rw [tailInterference_apply]
  exact sum_nonneg fun l _ ↦ mul_nonneg (hp l) (hv.channelGain_pos i l).le

private lemma tsig_nn {net : MECNetwork N M} (hv : net.IsValid) {p : ∀ i, Fin (M i) → ℝ} {i : Fin N}
    (hp : ∀ l, 0 ≤ p i l) (j : Fin (M i)) : 0 ≤ tailSignalPower net p i j := by
  rw [tailSignalPower_apply]
  exact sum_nonneg fun l _ ↦ mul_nonneg (hp l) (hv.channelGain_pos i l).le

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

/-! ### Global Minimum Attainment on the Relaxed Transformed Problem -/

private lemma div_le_of_mul_le {a b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (h : a ≤ c * b) :
    a / b ≤ c := by
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · simpa using hc
  · exact (div_le_iff₀ hb_pos).mpr h

private lemma continuous_sum_fin {X ι : Type*} [TopologicalSpace X]
    (s : Finset ι) (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert a s ha ih =>
    simp only [sum_insert ha]
    exact (hf a (mem_insert_self a s)).add (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

/-- When `0 < ω` and at least one group is nonempty, `transformedObjective` attains a global
minimum on `transformedFeasibleSet`. -/
theorem exists_isMinOn_transformedFeasibleSet {net : MECNetwork N M} (hv : net.IsValid)
    (hω : 0 < net.omega) (hM : ∃ i : Fin N, 0 < M i) :
    ∃ pt ∈ transformedFeasibleSet net,
      IsMinOn (transformedObjective net) (transformedFeasibleSet net) pt := by
  classical
  rcases hM with ⟨i₀, hi₀⟩
  have hN : 0 < N := i₀.pos
  have hN_ne : (N : ℝ) ≠ 0 := (Nat.cast_ne_zero (R := ℝ)).mpr hN.ne'
  let T₀ : ℝ := ∑ i : Fin N, ∑ j : Fin (M i), localTime net 0 i j
  have hloc0_nn : ∀ i j, 0 ≤ localTime net 0 i j := fun i j ↦ by
    rw [localTime_apply]
    exact div_nonneg (mul_nonneg (hv.cyclesPerBit_pos i j).le
      (sub_nonneg.mpr (hv.inputBits_nonneg i j))) (hv.localCap_pos i j).le
  have hT₀_nn : 0 ≤ T₀ := sum_nonneg fun i _ ↦ sum_nonneg fun j _ ↦ hloc0_nn i j
  let pt₀ : TransformedPoint N M := ⟨0, fun _ ↦ 1 / (N : ℝ), 0, 0, 0, T₀⟩
  have hpt₀_feas : pt₀ ∈ transformedFeasibleSet net := by
    rw [mem_transformedFeasibleSet_iff]
    refine ⟨fun i j ↦ ?_, fun _ _ ↦ by simp [pt₀, hT₀_nn], fun _ _ ↦ rfl, fun _ _ _ ↦ rfl,
      fun _ _ ↦ by simp [tailData_apply, pt₀], by simp [pt₀, hN_ne],
      by simpa [pt₀] using hv.cloudCap_pos.le, fun _ _ ↦ le_rfl, hv.maxPower_nonneg,
      fun _ _ ↦ le_rfl, hv.inputBits_nonneg, fun _ ↦ by positivity, fun _ ↦ le_rfl,
      fun _ _ ↦ le_rfl⟩
    change localTime net 0 i j ≤ T₀
    exact (single_le_sum (fun l _ ↦ hloc0_nn i l) (mem_univ j)).trans
      (single_le_sum (f := fun r ↦ ∑ l, localTime net 0 r l)
        (fun r _ ↦ sum_nonneg fun l _ ↦ hloc0_nn r l) (mem_univ i))
  let v₀ : ℝ := transformedObjective net pt₀
  have hv₀_ge : net.omega * T₀ ≤ v₀ := by
    dsimp [v₀]; rw [transformedObjective_apply]
    have he_nn : 0 ≤ ∑ i : Fin N, ∑ j : Fin (M i), (pt₀.p i j * pt₀.tau i +
        net.cyclesPerBit i j * net.energyPerCycle i j * (net.inputBits i j - pt₀.d i j)) :=
      sum_nonneg fun i _ ↦ sum_nonneg fun j _ ↦ by
        simp only [pt₀, zero_mul, zero_add, Pi.zero_apply, sub_zero]
        exact mul_nonneg (mul_nonneg (hv.cyclesPerBit_pos i j).le (hv.energyPerCycle_nonneg i j))
          (hv.inputBits_nonneg i j)
    linarith [mul_nonneg (sub_nonneg.mpr hv.omega_le_one) he_nn]
  let B : ℝ := v₀ / net.omega
  have hT₀_le_B : T₀ ≤ B := (le_div_iff₀ hω).mpr (by linarith)
  have hB_nn : 0 ≤ B := hT₀_nn.trans hT₀_le_B
  let E := (∀ i : Fin N, Fin (M i) → ℝ) × (Fin N → ℝ) × (Fin N → ℝ) ×
    (∀ i : Fin N, Fin (M i) → ℝ) × (∀ i : Fin N, Fin (M i) → ℝ) × ℝ ×
    (∀ i : Fin N, Fin (M i) → ℝ)
  let getD : E → ∀ i, Fin (M i) → ℝ := fun y ↦ y.1
  let getX : E → Fin N → ℝ := fun y ↦ y.2.1
  let getTau : E → Fin N → ℝ := fun y ↦ y.2.2.1
  let getF : E → ∀ i, Fin (M i) → ℝ := fun y ↦ y.2.2.2.1
  let getP : E → ∀ i, Fin (M i) → ℝ := fun y ↦ y.2.2.2.2.1
  let getT : E → ℝ := fun y ↦ y.2.2.2.2.2.1
  let getU : E → ∀ i, Fin (M i) → ℝ := fun y ↦ y.2.2.2.2.2.2
  let toPt : E → TransformedPoint N M :=
    fun y ↦ ⟨getD y, getX y, getTau y, getF y, getP y, getT y⟩
  let Box : Set E :=
    (Set.pi Set.univ fun i ↦ Set.pi Set.univ fun j ↦ Set.Icc 0 (net.inputBits i j)) ×ˢ
    ((Set.pi Set.univ fun _ ↦ Set.Icc 0 1) ×ˢ
    ((Set.pi Set.univ fun _ ↦ Set.Icc 0 B) ×ˢ
    ((Set.pi Set.univ fun _ ↦ Set.pi Set.univ fun _ ↦ Set.Icc 0 net.cloudCap) ×ˢ
    ((Set.pi Set.univ fun i ↦ Set.pi Set.univ fun j ↦ Set.Icc 0 (net.maxPower i j)) ×ˢ
    (Set.Icc 0 B ×ˢ
    (Set.pi Set.univ fun _ ↦ Set.pi Set.univ fun _ ↦ Set.Icc 0 B))))))
  have hBox : IsCompact Box :=
    (isCompact_univ_pi fun i ↦ isCompact_univ_pi fun j ↦ isCompact_Icc).prod
    ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
    ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
    ((isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
    ((isCompact_univ_pi fun i ↦ isCompact_univ_pi fun j ↦ isCompact_Icc).prod
    (isCompact_Icc.prod (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc))))))
  have hcD : Continuous getD := continuous_fst
  have hcX : Continuous getX := continuous_fst.comp continuous_snd
  have hcTau : Continuous getTau := continuous_fst.comp (continuous_snd.comp continuous_snd)
  have hcF : Continuous getF :=
    continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))
  have hcP : Continuous getP :=
    continuous_fst.comp (continuous_snd.comp (continuous_snd.comp
      (continuous_snd.comp continuous_snd)))
  have hcT : Continuous getT :=
    continuous_fst.comp (continuous_snd.comp (continuous_snd.comp
      (continuous_snd.comp (continuous_snd.comp continuous_snd))))
  have hcU : Continuous getU :=
    continuous_snd.comp (continuous_snd.comp (continuous_snd.comp
      (continuous_snd.comp (continuous_snd.comp continuous_snd))))
  have hcD_ij : ∀ i j, Continuous (fun y : E ↦ getD y i j) := fun i j ↦
    (continuous_apply j).comp ((continuous_apply i).comp hcD)
  have hcX_i : ∀ i, Continuous (fun y : E ↦ getX y i) := fun i ↦ (continuous_apply i).comp hcX
  have hcTau_i : ∀ i, Continuous (fun y : E ↦ getTau y i) := fun i ↦
    (continuous_apply i).comp hcTau
  have hcF_ij : ∀ i j, Continuous (fun y : E ↦ getF y i j) := fun i j ↦
    (continuous_apply j).comp ((continuous_apply i).comp hcF)
  have hcP_ij : ∀ i j, Continuous (fun y : E ↦ getP y i j) := fun i j ↦
    (continuous_apply j).comp ((continuous_apply i).comp hcP)
  have hcU_ij : ∀ i j, Continuous (fun y : E ↦ getU y i j) := fun i j ↦
    (continuous_apply j).comp ((continuous_apply i).comp hcU)
  let safeRate : E → ∀ i : Fin N, Fin (M i) → ℝ := fun y i j ↦
    net.bandwidth * Real.logb 2 (max 1 (1 + tailSignalPower net (getP y) i j / net.noisePower))
  have hcSafeRate : ∀ i j, Continuous (fun y : E ↦ safeRate y i j) := fun i j ↦ by
    have hsig : Continuous (fun y : E ↦ tailSignalPower net (getP y) i j) := by
      simp only [tailSignalPower_apply]
      exact continuous_sum_fin _ _ fun l _ ↦ (hcP_ij i l).mul continuous_const
    have harg : Continuous (fun y : E ↦ max 1 (1 + tailSignalPower net (getP y) i j /
        net.noisePower)) :=
      continuous_const.max (continuous_const.add (hsig.div_const net.noisePower))
    have hne : ∀ y : E, max 1 (1 + tailSignalPower net (getP y) i j / net.noisePower) ≠ 0 :=
      fun y ↦ (lt_of_lt_of_le one_pos (le_max_left _ _)).ne'
    exact continuous_const.mul ((harg.log hne).div_const (Real.log 2))
  let C : Set E :=
    {y | ∑ i, getX y i = 1} ∩
    {y | ∑ i, ∑ j, getF y i j ≤ net.cloudCap} ∩
    (⋂ i, ⋂ j, {y | getU y i j ≤ getT y}) ∩
    (⋂ i, ⋂ j, {y | localTime net (getD y) i j ≤ getT y}) ∩
    (⋂ i, ⋂ j, {y | getTau y i ≤ getU y i j * getX y i}) ∩
    (⋂ i, ⋂ j, {y | net.cyclesPerBit i j * getD y i j ≤ (getT y - getU y i j) * getF y i j}) ∩
    (⋂ i, ⋂ (_ : ¬ 0 < M i), {y | getTau y i = 0}) ∩
    (⋂ i, ⋂ j, {y | tailData (getD y) i j ≤ getTau y i * safeRate y i j})
  have hC : IsClosed C := by
    refine (((((((isClosed_eq (continuous_sum_fin _ _ fun i _ ↦ hcX_i i) continuous_const).inter
      (isClosed_le (continuous_sum_fin _ _ fun i _ ↦
        continuous_sum_fin _ _ fun j _ ↦ hcF_ij i j) continuous_const)).inter
      (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
        isClosed_le (hcU_ij i j) hcT)).inter
      (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_le ?_ hcT)).inter
      (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
        isClosed_le (hcTau_i i) ((hcU_ij i j).mul (hcX_i i)))).inter
      (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_le
        (continuous_const.mul (hcD_ij i j)) ((hcT.sub (hcU_ij i j)).mul (hcF_ij i j)))).inter
      (isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦
        isClosed_eq (hcTau_i i) continuous_const)).inter
      (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_le ?_
        ((hcTau_i i).mul (hcSafeRate i j)))
    · simp only [localTime_apply]
      exact (continuous_const.mul (continuous_const.sub (hcD_ij i j))).div_const _
    · simp only [tailData_apply]
      exact continuous_sum_fin _ _ fun l _ ↦ hcD_ij i l
  let K : Set E := Box ∩ C
  have hK_compact : IsCompact K := hBox.inter_right hC
  have hmem_toPt : ∀ y ∈ K, toPt y ∈ transformedFeasibleSet net := fun y hy ↦ by
    rcases hy with ⟨hyBox, hyC⟩
    simp +zetaDelta only [Set.mem_prod, Set.mem_univ_pi, Set.mem_Icc] at hyBox
    rcases hyBox with ⟨hdB, hxB, htauB, hfB, hpB, hTB, huB⟩
    simp +zetaDelta only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq] at hyC
    rcases hyC with ⟨⟨⟨⟨⟨⟨⟨hsumX, hsumF⟩, huT⟩, hloc⟩, htauUX⟩, hCd⟩, htau0⟩, hrate⟩
    rw [mem_transformedFeasibleSet_iff]
    refine ⟨hloc, fun i j ↦ ?_, fun i hx0 ↦ ?_, fun i j hf0 ↦ ?_, fun i j ↦ ?_, hsumX, hsumF,
      fun i j ↦ (hpB i j).1, fun i j ↦ (hpB i j).2, fun i j ↦ (hdB i j).1,
      fun i j ↦ (hdB i j).2, fun i ↦ (hxB i).1, fun i ↦ (htauB i).1, fun i j ↦ (hfB i j).1⟩
    · have h1 : getTau y i / getX y i ≤ getU y i j :=
        div_le_of_mul_le (hxB i).1 (huB i j).1 (htauUX i j)
      have h2 : net.cyclesPerBit i j * getD y i j / getF y i j ≤ getT y - getU y i j :=
        div_le_of_mul_le (hfB i j).1 (sub_nonneg.mpr (huT i j)) (hCd i j)
      linarith
    · change y.2.1 i = 0 at hx0
      by_cases hMi : 0 < M i
      · let j₀ : Fin (M i) := ⟨0, hMi⟩
        have h := htauUX i j₀; rw [hx0, mul_zero] at h
        exact le_antisymm h (htauB i).1
      · exact htau0 i hMi
    · change y.2.2.2.1 i j = 0 at hf0
      have h := hCd i j; rw [hf0, mul_zero] at h
      have hnn := mul_nonneg (hv.cyclesPerBit_pos i j).le (hdB i j).1
      have h0 := mul_eq_zero.mp (le_antisymm h hnn)
      exact h0.elim (fun hc ↦ absurd hc (hv.cyclesPerBit_pos i j).ne') id
    · have hsig : 0 ≤ tailSignalPower net (getP y) i j := tsig_nn hv (fun l ↦ (hpB i l).1) j
      have hge1 : 1 ≤ 1 + tailSignalPower net (getP y) i j / net.noisePower :=
        le_add_of_nonneg_right (div_nonneg hsig hv.noisePower_pos.le)
      have hsr : safeRate y i j = tailSumRate net (getP y) i j := by
        dsimp [safeRate]; rw [tailSumRate_apply, max_eq_right hge1]
      dsimp only [safeRate, getP, toPt, getTau] at hsr ⊢
      exact (hrate i j).trans_eq (by rw [hsr])
  let embed : ∀ q : TransformedPoint N M,
      IsTransformedFeasible net q → q.T ≤ B → (∀ i, q.tau i ≤ B) →
      (∀ i, ¬ 0 < M i → q.tau i = 0) →
      ∃ y ∈ K, toPt y = q ∧ y.2.2.2.2.2.1 = q.T := fun q hq hqT hqtau hqtau0 ↦ by
    let uq : ∀ i : Fin N, Fin (M i) → ℝ :=
      fun i _ ↦ if q.x i = 0 then 0 else q.tau i / q.x i
    let y : E := (q.d, q.x, q.tau, q.f, q.p, q.T, uq)
    have hqT_nn : 0 ≤ q.T := by
      have hloc := hq.local_latency i₀ ⟨0, hi₀⟩; rw [localTime_apply] at hloc
      exact (div_nonneg (mul_nonneg (hv.cyclesPerBit_pos i₀ ⟨0, hi₀⟩).le
        (sub_nonneg.mpr (hq.d_le_input i₀ ⟨0, hi₀⟩)))
        (hv.localCap_pos i₀ ⟨0, hi₀⟩).le).trans hloc
    have hsumX_le1 : ∀ i, q.x i ≤ 1 := fun i ↦ by
      rw [← hq.sum_x]; exact single_le_sum (fun k _ ↦ hq.x_nonneg k) (mem_univ i)
    have hsumF_le : ∀ i j, q.f i j ≤ net.cloudCap := fun i j ↦ by
      refine le_trans ?_ hq.sum_f_le
      exact (single_le_sum (fun l _ ↦ hq.f_nonneg i l) (mem_univ j)).trans
        (single_le_sum (f := fun r ↦ ∑ l, q.f r l)
          (fun r _ ↦ sum_nonneg fun l _ ↦ hq.f_nonneg r l) (mem_univ i))
    have huq_prop : ∀ i j, 0 ≤ uq i j ∧ uq i j ≤ q.T ∧
        q.tau i ≤ uq i j * q.x i ∧
        net.cyclesPerBit i j * q.d i j ≤ (q.T - uq i j) * q.f i j := fun i j ↦ by
      dsimp only [uq]; by_cases hx0 : q.x i = 0
      · simp only [hx0, ↓reduceIte, le_rfl, hqT_nn, mul_zero, sub_zero, true_and]
        have htau0 : q.tau i = 0 := hq.time_zero_guard i hx0
        refine ⟨htau0.le, ?_⟩
        have hoff := hq.offload_latency i j; rw [hx0, htau0, zero_div, zero_add] at hoff
        by_cases hf0 : q.f i j = 0
        · simp [hf0, hq.cloud_zero_guard i j hf0]
        · exact (div_le_iff₀ (lt_of_le_of_ne (hq.f_nonneg i j) (Ne.symm hf0))).mp hoff
      · have hx_pos := lt_of_le_of_ne (hq.x_nonneg i) (Ne.symm hx0)
        simp only [hx0, ↓reduceIte]
        have hu_nn : 0 ≤ q.tau i / q.x i := div_nonneg (hq.tau_nonneg i) hx_pos.le
        have hmul : (q.tau i / q.x i) * q.x i = q.tau i := div_mul_cancel₀ _ hx0
        have hoff := hq.offload_latency i j
        have hCd_nn : 0 ≤ net.cyclesPerBit i j * q.d i j / q.f i j :=
          div_nonneg (mul_nonneg (hv.cyclesPerBit_pos i j).le (hq.d_nonneg i j)) (hq.f_nonneg i j)
        have huT : q.tau i / q.x i ≤ q.T := by linarith
        refine ⟨hu_nn, huT, hmul.ge, ?_⟩
        by_cases hf0 : q.f i j = 0
        · simp [hf0, hq.cloud_zero_guard i j hf0]
        · exact (div_le_iff₀ (lt_of_le_of_ne (hq.f_nonneg i j) (Ne.symm hf0))).mp (by linarith)
    have hyBox : y ∈ Box := by
      simp +zetaDelta only [Set.mem_prod, Set.mem_univ_pi, Set.mem_Icc]
      exact ⟨fun i j ↦ ⟨hq.d_nonneg i j, hq.d_le_input i j⟩,
        fun i ↦ ⟨hq.x_nonneg i, hsumX_le1 i⟩, fun i ↦ ⟨hq.tau_nonneg i, hqtau i⟩,
        fun i j ↦ ⟨hq.f_nonneg i j, hsumF_le i j⟩, fun i j ↦ ⟨hq.p_nonneg i j, hq.p_le_max i j⟩,
        ⟨hqT_nn, hqT⟩, fun i j ↦ ⟨(huq_prop i j).1, (huq_prop i j).2.1.trans hqT⟩⟩
    have hyC : y ∈ C := by
      simp +zetaDelta only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
      refine ⟨⟨⟨⟨⟨⟨⟨hq.sum_x, hq.sum_f_le⟩, fun i j ↦ (huq_prop i j).2.1⟩,
        hq.local_latency⟩, fun i j ↦ (huq_prop i j).2.2.1⟩,
        fun i j ↦ (huq_prop i j).2.2.2⟩, hqtau0⟩, fun i j ↦ ?_⟩
      have hsig : 0 ≤ tailSignalPower net q.p i j := tsig_nn hv (hq.p_nonneg i) j
      have hge1 : 1 ≤ 1 + tailSignalPower net q.p i j / net.noisePower :=
        le_add_of_nonneg_right (div_nonneg hsig hv.noisePower_pos.le)
      rw [max_eq_right hge1, ← tailSumRate_apply]; exact hq.tail_rate_ge i j
    exact ⟨y, ⟨hyBox, hyC⟩, rfl, rfl⟩
  have hpt₀_mem := (mem_transformedFeasibleSet_iff net pt₀).mp hpt₀_feas
  rcases embed pt₀ hpt₀_mem hT₀_le_B (fun _ ↦ hB_nn) (fun _ _ ↦ rfl) with ⟨y₀, hy₀_mem, hy₀_pt, _⟩
  let obj : E → ℝ := fun y ↦ transformedObjective net (toPt y)
  have hobj_cont : Continuous obj := by
    simp only [obj, transformedObjective_apply]
    refine (continuous_const.mul hcT).add (continuous_const.mul
      (continuous_sum_fin _ _ fun i _ ↦ continuous_sum_fin _ _ fun j _ ↦ ?_))
    exact ((hcP_ij i j).mul (hcTau_i i)).add
      (continuous_const.mul (continuous_const.sub (hcD_ij i j)))
  rcases hK_compact.exists_isMinOn ⟨y₀, hy₀_mem⟩ hobj_cont.continuousOn with
    ⟨yStar, hyStar_mem, hyStar⟩
  refine ⟨toPt yStar, hmem_toPt yStar hyStar_mem, fun q hq_mem ↦ ?_⟩
  change obj yStar ≤ transformedObjective net q
  rcases le_or_gt (transformedObjective net q) v₀ with hq_le | hq_gt
  · have hq := (mem_transformedFeasibleSet_iff net q).mp hq_mem
    let tau' : Fin N → ℝ := fun i ↦ if 0 < M i then q.tau i else 0
    let q' : TransformedPoint N M := { q with tau := tau' }
    have hq'_feas : IsTransformedFeasible net q' := by
      refine ⟨hq.local_latency, fun i j ↦ ?_, fun i hx0 ↦ ?_, hq.cloud_zero_guard,
        fun i j ↦ ?_, hq.sum_x, hq.sum_f_le, hq.p_nonneg, hq.p_le_max, hq.d_nonneg,
        hq.d_le_input, hq.x_nonneg, fun i ↦ ?_, hq.f_nonneg⟩
      · simp only [q', tau', j.pos, ↓reduceIte]; exact hq.offload_latency i j
      · dsimp only [q', tau']; split_ifs; · exact hq.time_zero_guard i hx0
        · rfl
      · simp only [q', tau', j.pos, ↓reduceIte]; exact hq.tail_rate_ge i j
      · dsimp only [q', tau']; split_ifs; · exact hq.tau_nonneg i
        · exact le_rfl
    have hq'_obj : transformedObjective net q' = transformedObjective net q := by
      simp only [transformedObjective_apply, q', tau']
      congr 2; refine sum_congr rfl fun i _ ↦ ?_
      by_cases hMi : 0 < M i
      · simp [hMi]
      · have hMi0 : M i = 0 := Nat.eq_zero_of_le_zero (Nat.not_lt.mp hMi)
        rw [sum_eq_zero fun j _ ↦ absurd j.isLt (by omega),
          sum_eq_zero fun j _ ↦ absurd j.isLt (by omega)]
    have he_nn : 0 ≤ ∑ i : Fin N, ∑ j : Fin (M i), (q.p i j * q.tau i +
        net.cyclesPerBit i j * net.energyPerCycle i j * (net.inputBits i j - q.d i j)) :=
      sum_nonneg fun i _ ↦ sum_nonneg fun j _ ↦ add_nonneg
        (mul_nonneg (hq.p_nonneg i j) (hq.tau_nonneg i))
        (mul_nonneg (mul_nonneg (hv.cyclesPerBit_pos i j).le (hv.energyPerCycle_nonneg i j))
          (sub_nonneg.mpr (hq.d_le_input i j)))
    have hqT_le_B : q.T ≤ B := by
      rw [transformedObjective_apply] at hq_le
      exact (le_div_iff₀ hω).mpr (by linarith [mul_nonneg (sub_nonneg.mpr hv.omega_le_one) he_nn])
    have hqtau_le_B : ∀ i, q'.tau i ≤ B := fun i ↦ by
      dsimp only [q', tau']; split_ifs with hMi
      · let ji : Fin (M i) := ⟨0, hMi⟩
        have hoff := hq.offload_latency i ji
        have hCd_nn : 0 ≤ net.cyclesPerBit i ji * q.d i ji / q.f i ji :=
          div_nonneg (mul_nonneg (hv.cyclesPerBit_pos i ji).le (hq.d_nonneg i ji))
            (hq.f_nonneg i ji)
        have hT_nn : 0 ≤ q.T := by
          have hloc := hq.local_latency i ji; rw [localTime_apply] at hloc
          exact (div_nonneg (mul_nonneg (hv.cyclesPerBit_pos i ji).le
            (sub_nonneg.mpr (hq.d_le_input i ji))) (hv.localCap_pos i ji).le).trans hloc
        have htau_le_T : q.tau i ≤ q.T := by
          by_cases hx0 : q.x i = 0
          · rw [hq.time_zero_guard i hx0]; exact hT_nn
          · have hx_pos := lt_of_le_of_ne (hq.x_nonneg i) (Ne.symm hx0)
            have hx_le1 : q.x i ≤ 1 := by
              rw [← hq.sum_x]; exact single_le_sum (fun k _ ↦ hq.x_nonneg k) (mem_univ i)
            have hdiv_le_T : q.tau i / q.x i ≤ q.T := by linarith
            have hmul : q.tau i ≤ q.T * q.x i := (div_le_iff₀ hx_pos).mp hdiv_le_T
            nlinarith
        exact htau_le_T.trans hqT_le_B
      · exact hB_nn
    have hqtau0 : ∀ i, ¬ 0 < M i → q'.tau i = 0 := fun i hMi ↦ by simp [q', tau', hMi]
    rcases embed q' hq'_feas hqT_le_B hqtau_le_B hqtau0 with ⟨yq, hyq_mem, hyq_pt, _⟩
    have hmin_yq := hyStar hyq_mem
    change obj yStar ≤ obj yq at hmin_yq
    rwa [show obj yq = transformedObjective net q by dsimp [obj]; rw [hyq_pt, hq'_obj]] at hmin_yq
  · have hmin_y0 := hyStar hy₀_mem
    change obj yStar ≤ obj y₀ at hmin_y0
    have hy0_val : obj y₀ = v₀ := by dsimp [obj, v₀]; rw [hy₀_pt]
    linarith

/-! ### Optimal Equivalence and Active Rate Equality -/

/-- Equivalence of global minimum values and minimizers between the original and relaxed
transformed formulations whenever every transformed minimizer has `exactNomaPower ≤ maxPower`. -/
theorem lemma1_optimal_equivalence {net : MECNetwork N M} (hv : net.IsValid)
    (hω : 0 < net.omega) (hM : ∃ i : Fin N, 0 < M i)
    (hp_opt : ∀ pt' ∈ transformedFeasibleSet net,
      IsMinOn (transformedObjective net) (transformedFeasibleSet net) pt' →
      ∀ i j, exactNomaPower net pt'.d pt'.tau i j ≤ net.maxPower i j) (v : ℝ) :
    (∃ pt ∈ originalFeasibleSet net, originalObjective net pt = v ∧
        IsMinOn (originalObjective net) (originalFeasibleSet net) pt) ↔
      (∃ pt' ∈ transformedFeasibleSet net, transformedObjective net pt' = v ∧
        IsMinOn (transformedObjective net) (transformedFeasibleSet net) pt') := by
  constructor
  · rintro ⟨pt, hpt_mem, hval, hmin⟩
    have hf := (mem_originalFeasibleSet_iff net pt).mp hpt_mem
    refine ⟨toTransformedPoint pt, (mem_transformedFeasibleSet_iff net _).mpr
      (isTransformedFeasible_toTransformedPoint hv hf),
      (transformedObjective_toTransformedPoint net pt).trans hval, fun q hq_mem ↦ ?_⟩
    rcases exists_isMinOn_transformedFeasibleSet hv hω hM with ⟨ptStar, hptStar_mem, hptStar_min⟩
    have hptStar_feas := (mem_transformedFeasibleSet_iff net ptStar).mp hptStar_mem
    rcases exists_originalFeasible_le_of_transformedFeasible hv hptStar_feas
      (hp_opt ptStar hptStar_mem hptStar_min) with ⟨_, _, horigStar, hobj_le⟩
    have h1 : originalObjective net pt ≤ originalObjective net
        (toOriginalPoint { ptStar with p := exactNomaPower net ptStar.d ptStar.tau }) :=
      hmin ((mem_originalFeasibleSet_iff net _).mpr horigStar)
    have h2 : transformedObjective net ptStar ≤ transformedObjective net q := hptStar_min hq_mem
    change transformedObjective net (toTransformedPoint pt) ≤ transformedObjective net q
    rw [transformedObjective_toTransformedPoint]
    exact h1.trans (hobj_le.trans h2)
  · rintro ⟨pt', hpt'_mem, hval, hmin⟩
    have hpt'_feas := (mem_transformedFeasibleSet_iff net pt').mp hpt'_mem
    rcases exists_originalFeasible_le_of_transformedFeasible hv hpt'_feas
      (hp_opt pt' hpt'_mem hmin) with ⟨_, _, horig, hobj_le⟩
    let orig := toOriginalPoint { pt' with p := exactNomaPower net pt'.d pt'.tau }
    have hge : ∀ q ∈ originalFeasibleSet net,
        transformedObjective net pt' ≤ originalObjective net q := fun q hq_mem ↦ by
      have hq := (mem_originalFeasibleSet_iff net q).mp hq_mem
      have h := hmin ((mem_transformedFeasibleSet_iff net _).mpr
        (isTransformedFeasible_toTransformedPoint hv hq))
      change transformedObjective net pt' ≤ transformedObjective net (toTransformedPoint q) at h
      rwa [transformedObjective_toTransformedPoint] at h
    have hge_orig : transformedObjective net pt' ≤ originalObjective net orig :=
      hge orig ((mem_originalFeasibleSet_iff net orig).mpr horig)
    exact ⟨orig, (mem_originalFeasibleSet_iff net orig).mpr horig,
      le_antisymm (hobj_le.trans_eq hval) (hval ▸ hge_orig),
      fun q hq_mem ↦ hobj_le.trans (hge q hq_mem)⟩

private lemma sum_ite_single {α : Type*} [DecidableEq α] (s : Finset α) (a : α) (v : ℝ) :
    (∑ x ∈ s, if x = a then v else 0) = if a ∈ s then v else 0 := by
  by_cases ha : a ∈ s
  · rw [← add_sum_erase _ _ ha, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
      ite_eq_left_iff.mpr fun h ↦ absurd ha h]
    suffices ∑ x ∈ s.erase a, (if x = a then v else 0) = 0 by linarith
    exact sum_eq_zero fun x hx ↦ ite_eq_right_iff.mpr fun hxa ↦ absurd hxa (mem_erase.mp hx).1
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h ha]
    exact sum_eq_zero fun x hx ↦ ite_eq_right_iff.mpr fun hxa ↦ absurd (hxa ▸ hx) ha

private lemma ite_zero_mul {α : Type*} [DecidableEq α] (l a : α) (v : ℝ) (g : α → ℝ) :
    (if l = a then v else 0) * g l = if l = a then v * g a else 0 := by
  rcases eq_or_ne l a with rfl | h <;> simp [*]

/-- Active SIC sum-rate equality at any optimal solution of the relaxed transformed problem when
`ω < 1`, within-group channel gains are strictly decreasing, and stronger users' power caps on
active groups (`0 < pt.tau i`) are not saturated. -/
theorem lemma1_tail_rate_eq_at_optimum {net : MECNetwork N M} (hv : net.IsValid)
    (hω : net.omega < 1) (hs : ∀ i, StrictAnti (net.channelGain i)) {pt : TransformedPoint N M}
    (hf : IsTransformedFeasible net pt)
    (hmin : IsMinOn (transformedObjective net) (transformedFeasibleSet net) pt)
    (hpw : ∀ (i : Fin N) (j : Fin (M i)), 0 < pt.tau i → 0 < j.val →
      pt.p i ⟨j.val - 1, by omega⟩ < net.maxPower i ⟨j.val - 1, by omega⟩) :
    IsTransformedEqFeasible net pt := by
  classical
  rw [isTransformedEqFeasible_iff]; refine ⟨hf, ?_⟩
  by_contra hnot; push Not at hnot; rcases hnot with ⟨i, j₀, hj₀_ne⟩
  let S := univ.filter (fun l : Fin (M i) ↦ tailData pt.d i l < pt.tau i * tailSumRate net pt.p i l)
  have hS_ne : S.Nonempty := ⟨j₀, mem_filter.mpr ⟨mem_univ j₀,
    lt_of_le_of_ne (hf.tail_rate_ge i j₀) hj₀_ne.symm⟩⟩
  let j : Fin (M i) := S.max' hS_ne
  have hj_lt : tailData pt.d i j < pt.tau i * tailSumRate net pt.p i j :=
    (mem_filter.mp (max'_mem S hS_ne)).2
  have hj_max : ∀ l, j < l → pt.tau i * tailSumRate net pt.p i l = tailData pt.d i l :=
    fun l hjl ↦ by
      by_contra hne; exact not_le_of_gt hjl (le_max' S l (mem_filter.mpr ⟨mem_univ l,
        lt_of_le_of_ne (hf.tail_rate_ge i l) (Ne.symm hne)⟩))
  have htd_nn : 0 ≤ tailData pt.d i j := by
    rw [tailData_apply]; exact sum_nonneg fun l _ ↦ hf.d_nonneg i l
  have htau_pos : 0 < pt.tau i := lt_of_le_of_ne (hf.tau_nonneg i) fun h0 ↦ by
    rw [← h0, zero_mul] at hj_lt; linarith
  have hpj_pos : 0 < pt.p i j := lt_of_le_of_ne (hf.p_nonneg i j) fun hp0 ↦ by
    by_cases hnx : j.val + 1 < M i
    · have heq1 := hj_max ⟨j.val + 1, hnx⟩ (Nat.lt_succ_self j.val)
      have hsig_eq :
          tailSignalPower net pt.p i j = tailSignalPower net pt.p i ⟨j.val + 1, hnx⟩ := by
        rw [tailSignalPower_eq_add_tailInterference, ← hp0, zero_mul, zero_add,
          tailInterference_apply, tailSignalPower_apply, filter_lt_eq_le_succ j hnx]
      have htd_ge : tailData pt.d i ⟨j.val + 1, hnx⟩ ≤ tailData pt.d i j := by
        rw [tailData_apply, tailData_apply, sum_filter_le_split (pt.d i) j,
          filter_lt_eq_le_succ j hnx]; linarith [hf.d_nonneg i j]
      rw [tailSumRate_apply, hsig_eq, ← tailSumRate_apply, heq1] at hj_lt; linarith
    · have hsig0 : tailSignalPower net pt.p i j = 0 := by
        rw [tailSignalPower_eq_add_tailInterference, ← hp0, zero_mul, zero_add,
          tailInterference_apply, filter_lt_eq_empty j hnx, sum_empty]
      rw [tailSumRate_apply, hsig0, zero_div, add_zero, Real.logb_one, mul_zero,
        mul_zero] at hj_lt; linarith
  have hN0 := hv.noisePower_pos; have hBtau := mul_pos hv.bandwidth_pos htau_pos
  let req := net.noisePower * ((2 : ℝ) ^ (tailData pt.d i j / (net.bandwidth * pt.tau i)) - 1)
  have hreq_nn : 0 ≤ req := mul_nonneg hN0.le (sub_nonneg.mpr (by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (div_nonneg htd_nn hBtau.le)))
  have hreq_lt : req < tailSignalPower net pt.p i j := by
    have hrate := hj_lt; rw [tailSumRate_apply] at hrate
    have harg :=
      add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (tsig_nn hv (hf.p_nonneg i) j) hN0.le)
    have hrpow := Real.rpow_lt_rpow_of_exponent_lt one_lt_two ((div_lt_iff₀ hBtau).mpr
      (by linarith : tailData pt.d i j <
        Real.logb 2 (1 + tailSignalPower net pt.p i j / net.noisePower) *
          (net.bandwidth * pt.tau i)))
    rw [Real.rpow_logb zero_lt_two (by norm_num) harg] at hrpow
    exact (mul_lt_mul_of_pos_left (sub_lt_sub_right hrpow 1) hN0).trans_eq
      (by rw [add_sub_cancel_left, mul_div_cancel₀ _ hN0.ne'])
  have hhj := hv.channelGain_pos i j
  let δ := (tailSignalPower net pt.p i j - req) / net.channelGain i j
  let j' : Fin (M i) := ⟨j.val - 1, by omega⟩; have hhj' := hv.channelGain_pos i j'
  let cap : ℝ := if 0 < j.val then
    (net.maxPower i j' - pt.p i j') * (net.channelGain i j' / net.channelGain i j) else 1
  have hcap_pos : 0 < cap := by
    dsimp only [cap]; split_ifs with hj0
    · exact mul_pos (sub_pos.mpr (hpw i j htau_pos hj0)) (div_pos hhj' hhj)
    · exact zero_lt_one
  let ε := min (pt.p i j) (min δ cap)
  have hε_pos : 0 < ε := lt_min hpj_pos (lt_min (div_pos (sub_pos.mpr hreq_lt) hhj) hcap_pos)
  have hε_le_p : ε ≤ pt.p i j := min_le_left _ _
  have hε_le_δ : ε ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
  have hε_le_cap : ε ≤ cap := (min_le_right _ _).trans (min_le_right _ _)
  let η : ℝ := if 0 < j.val then (net.channelGain i j / net.channelGain i j') * ε else 0
  have hη_nn : 0 ≤ η := by
    dsimp only [η]; split_ifs
    · exact mul_nonneg (div_nonneg hhj.le hhj'.le) hε_pos.le
    · exact le_rfl
  let pi' : Fin (M i) → ℝ := fun m ↦ pt.p i m - (if m = j then ε else 0) + (if m = j' then η else 0)
  have hη_j_zero : (if j = j' then η else 0) = 0 := by
    by_cases hj0 : 0 < j.val
    · simp [ne_of_gt (show j' < j by change j.val - 1 < j.val; omega)]
    · simp [η, hj0]
  have hp0 : ∀ m, 0 ≤ pi' m := fun m ↦ by
    dsimp only [pi']; by_cases hmj : m = j
    · rw [hmj, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, hη_j_zero]; linarith
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmj]
      by_cases hmj' : m = j' <;> simp only [hmj', ↓reduceIte] <;>
        linarith [hf.p_nonneg i m, hf.p_nonneg i j']
  have hpm : ∀ m, pi' m ≤ net.maxPower i m := fun m ↦ by
    dsimp only [pi']; by_cases hmj : m = j
    · rw [hmj, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, hη_j_zero]; linarith [hf.p_le_max i j]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmj]
      by_cases hmj' : m = j'
      · rw [hmj', ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
        by_cases hj0 : 0 < j.val
        · have hcap_eq : cap = (net.maxPower i j' - pt.p i j') *
              (net.channelGain i j' / net.channelGain i j) := by simp [cap, hj0]
          have hmul := mul_le_mul_of_nonneg_left (hε_le_cap.trans_eq hcap_eq)
            (div_nonneg hhj.le hhj'.le)
          have hcancel : (net.channelGain i j / net.channelGain i j') *
              ((net.maxPower i j' - pt.p i j') * (net.channelGain i j' / net.channelGain i j)) =
              net.maxPower i j' - pt.p i j' := by field_simp [hhj.ne', hhj'.ne']
          simp only [η, hj0, ↓reduceIte]; linarith
        · simp only [η, hj0, ↓reduceIte, sub_zero, add_zero]; exact hf.p_le_max i j'
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmj', sub_zero, add_zero]; exact hf.p_le_max i m
  have htr : ∀ m, tailData pt.d i m ≤
      pt.tau i * tailSumRate net (Function.update pt.p i pi') i m := fun m ↦ by
    have hsig : ∑ l ∈ univ.filter (m ≤ ·), pi' l * net.channelGain i l =
        tailSignalPower net pt.p i m -
          (if j ∈ univ.filter (m ≤ ·) then ε * net.channelGain i j else 0) +
          (if j' ∈ univ.filter (m ≤ ·) then η * net.channelGain i j' else 0) := by
      rw [tailSignalPower_apply]
      have h1 : ∀ l, pi' l * net.channelGain i l = pt.p i l * net.channelGain i l -
          (if l = j then ε * net.channelGain i j else 0) +
          (if l = j' then η * net.channelGain i j' else 0) := fun l ↦ by
        dsimp only [pi']; rw [add_mul, sub_mul, ite_zero_mul, ite_zero_mul]
      simp_rw [h1, sum_add_distrib, sum_sub_distrib, sum_ite_single]
    rw [tailSumRate_apply, tailSignalPower_apply]; simp only [Function.update_self]; rw [hsig]
    rcases lt_trichotomy j m with hjm | hjm_eq | hmj
    · have hj_not : j ∉ univ.filter (m ≤ ·) := fun h ↦ not_le_of_gt hjm (mem_filter.mp h).2
      have hj'_not : j' ∉ univ.filter (m ≤ ·) := fun h ↦
        not_le_of_gt (lt_of_le_of_lt (show j' ≤ j by change j.val - 1 ≤ j.val; omega) hjm)
          (mem_filter.mp h).2
      simp only [hj_not, hj'_not, ↓reduceIte, sub_zero, add_zero, ← tailSumRate_apply]
      exact hf.tail_rate_ge i m
    · rw [← hjm_eq]; have hj_in : j ∈ univ.filter (j ≤ ·) := mem_filter.mpr ⟨mem_univ j, le_rfl⟩
      have hη_term : (if j' ∈ univ.filter (j ≤ ·) then η * net.channelGain i j' else 0) = 0 := by
        by_cases hj0 : 0 < j.val
        · simp [show j' ∉ univ.filter (j ≤ ·) from fun h ↦
            not_le_of_gt (show j' < j by change j.val - 1 < j.val; omega) (mem_filter.mp h).2]
        · simp [η, hj0]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hj_in h, hη_term, add_zero]
      have hs_ge : req ≤ tailSignalPower net pt.p i j - ε * net.channelGain i j := by
        have := (le_div_iff₀ hhj).mp hε_le_δ; linarith
      exact (reqSignal_le_iff hv.bandwidth_pos hN0 htau_pos (hreq_nn.trans hs_ge)).mp hs_ge
    · have hj0 : 0 < j.val := lt_of_le_of_lt (Nat.zero_le m.val) hmj
      have hmj' : m ≤ j' := by change m.val ≤ j.val - 1; have : m.val < j.val := hmj; omega
      have hj_in : j ∈ univ.filter (m ≤ ·) := mem_filter.mpr ⟨mem_univ j, hmj.le⟩
      have hj'_in : j' ∈ univ.filter (m ≤ ·) := mem_filter.mpr ⟨mem_univ j', hmj'⟩
      simp only [hj_in, hj'_in, ↓reduceIte, η, hj0]
      have hcancel : (net.channelGain i j / net.channelGain i j') * ε * net.channelGain i j' =
          ε * net.channelGain i j := by field_simp [hhj'.ne']
      rw [hcancel, sub_add_cancel, ← tailSumRate_apply]; exact hf.tail_rate_ge i m
  have hsum_lt : ∑ m, pi' m < ∑ m, pt.p i m := by
    have hsum_pi' : ∑ m, pi' m = (∑ m, pt.p i m) - ε + η := by
      dsimp [pi']
      simp only [sum_add_distrib, sum_sub_distrib, sum_ite_single, mem_univ, ↓reduceIte]
    have hη_lt : η < ε := by
      dsimp only [η]; split_ifs with hj0
      · nlinarith [(div_lt_one hhj').mpr (hs i (show j' < j by change j.val - 1 < j.val; omega))]
      · exact hε_pos
    linarith
  let p' := Function.update pt.p i pi'
  have hpt'_feas : ({ pt with p := p' } : TransformedPoint N M) ∈ transformedFeasibleSet net := by
    rw [mem_transformedFeasibleSet_iff]
    refine ⟨hf.local_latency, hf.offload_latency, hf.time_zero_guard, hf.cloud_zero_guard,
      fun i' m ↦ ?_, hf.sum_x, hf.sum_f_le, fun i' m ↦ ?_, fun i' m ↦ ?_, hf.d_nonneg,
      hf.d_le_input, hf.x_nonneg, hf.tau_nonneg, hf.f_nonneg⟩
    · obtain rfl | hi' := eq_or_ne i' i; · exact htr m
      · change tailData pt.d i' m ≤ pt.tau i' * tailSumRate net p' i' m
        have hsig : tailSignalPower net p' i' m = tailSignalPower net pt.p i' m :=
          (tailSignalPower_apply net p' i' m).trans ((sum_congr rfl fun l _ ↦ by
            dsimp only [p']; rw [Function.update_of_ne hi']).trans
            (tailSignalPower_apply net pt.p i' m).symm)
        rw [tailSumRate_apply, hsig, ← tailSumRate_apply]; exact hf.tail_rate_ge i' m
    · change 0 ≤ p' i' m; dsimp only [p']; obtain rfl | hi' := eq_or_ne i' i
      · rw [Function.update_self]; exact hp0 m
      · rw [Function.update_of_ne hi']; exact hf.p_nonneg i' m
    · change p' i' m ≤ net.maxPower i' m; dsimp only [p']; obtain rfl | hi' := eq_or_ne i' i
      · rw [Function.update_self]; exact hpm m
      · rw [Function.update_of_ne hi']; exact hf.p_le_max i' m
  have hobj_lt : transformedObjective net { pt with p := p' } < transformedObjective net pt := by
    rw [transformedObjective_apply, transformedObjective_apply]
    change net.omega * pt.T + (1 - net.omega) * ∑ i', ∑ m, (p' i' m * pt.tau i' + _) < _
    refine add_lt_add_right (mul_lt_mul_of_pos_left ?_ (sub_pos.mpr hω)) _
    have hstrict_i : ∑ m, (p' i m * pt.tau i +
          net.cyclesPerBit i m * net.energyPerCycle i m * (net.inputBits i m - pt.d i m)) <
        ∑ m, (pt.p i m * pt.tau i +
          net.cyclesPerBit i m * net.energyPerCycle i m * (net.inputBits i m - pt.d i m)) := by
      simp only [p', Function.update_self, sum_add_distrib, ← sum_mul]
      exact add_lt_add_left (mul_lt_mul_of_pos_right hsum_lt htau_pos) _
    refine sum_lt_sum (fun i' _ ↦ ?_) ⟨i, mem_univ i, hstrict_i⟩
    obtain rfl | hi' := eq_or_ne i' i; · exact hstrict_i.le
    · exact le_of_eq (sum_congr rfl fun m _ ↦ by dsimp only [p']; rw [Function.update_of_ne hi'])
  exact not_lt_of_ge (hmin hpt'_feas) hobj_lt

/-- Optimal equivalence between the original and relaxed transformed formulations under `0 < ω < 1`,
strictly decreasing within-group channel gains, and non-binding strong-user power caps on active
groups at transformed minimizers. -/
theorem lemma1_optimal_equivalence_of_nonbinding {net : MECNetwork N M} (hv : net.IsValid)
    (hω0 : 0 < net.omega) (hω1 : net.omega < 1) (hs : ∀ i, StrictAnti (net.channelGain i))
    (hM : ∃ i : Fin N, 0 < M i)
    (hpw : ∀ pt' ∈ transformedFeasibleSet net,
      IsMinOn (transformedObjective net) (transformedFeasibleSet net) pt' →
      ∀ (i : Fin N) (j : Fin (M i)), 0 < pt'.tau i → 0 < j.val →
        pt'.p i ⟨j.val - 1, by omega⟩ < net.maxPower i ⟨j.val - 1, by omega⟩)
    (v : ℝ) :
    (∃ pt ∈ originalFeasibleSet net, originalObjective net pt = v ∧
        IsMinOn (originalObjective net) (originalFeasibleSet net) pt) ↔
      (∃ pt' ∈ transformedFeasibleSet net, transformedObjective net pt' = v ∧
        IsMinOn (transformedObjective net) (transformedFeasibleSet net) pt') :=
  lemma1_optimal_equivalence hv hω0 hM (fun pt' hpt'_mem hmin i j ↦
    exactNomaPower_le_maxPower_of_isTransformedEqFeasible hv (lemma1_tail_rate_eq_at_optimum hv
      hω1 hs ((mem_transformedFeasibleSet_iff net pt').mp hpt'_mem) hmin (hpw pt' hpt'_mem hmin))
      i j) v

/-! ### Non-Vacuity Witness and Binding-Cap Counterexample -/

private lemma filter_fin2_zero :
    (univ : Finset (Fin 2)).filter ((0 : Fin 2) ≤ ·) = univ := by ext l; simp

private lemma filter_fin2_one :
    (univ : Finset (Fin 2)).filter ((1 : Fin 2) ≤ ·) = {1} := by
  ext ⟨k, hk⟩; rcases k with _ | _ | k <;> simp; omega

private lemma strictAnti_two_one : StrictAnti (fun j : Fin 2 ↦ if j = 0 then (2 : ℝ) else 1) := by
  intro ⟨a, ha⟩ ⟨b, hb⟩ hab; change a < b at hab
  rcases a with _ | _ | a <;> rcases b with _ | _ | b <;> simp <;> omega

/-- Concrete valid two-user NOMA network jointly satisfying `net.IsValid`, `0 < ω < 1`, strictly
decreasing channel gains, and strict non-binding strong-user power caps at every transformed
minimizer, yielding a concrete global minimizer for both the original and transformed problems. -/
theorem lemma1_nonbinding_witness :
    ∃ (net : MECNetwork 1 (fun _ ↦ 2)),
      net.IsValid ∧ 0 < net.omega ∧ net.omega < 1 ∧ (∀ i, StrictAnti (net.channelGain i)) ∧
      (∀ pt' ∈ transformedFeasibleSet net,
        IsMinOn (transformedObjective net) (transformedFeasibleSet net) pt' →
        ∀ (i : Fin 1) (j : Fin 2), 0 < pt'.tau i → 0 < j.val →
          pt'.p i ⟨j.val - 1, by omega⟩ < net.maxPower i ⟨j.val - 1, by omega⟩) ∧
      (∃ pt' ∈ transformedFeasibleSet net,
        IsMinOn (transformedObjective net) (transformedFeasibleSet net) pt' ∧
        IsTransformedEqFeasible net pt') ∧
      (∃ pt ∈ originalFeasibleSet net,
        IsMinOn (originalObjective net) (originalFeasibleSet net) pt) := by
  let net : MECNetwork 1 (fun _ ↦ 2) :=
    ⟨fun _ _ ↦ 1, fun _ _ ↦ 1, fun _ _ ↦ 1, fun _ _ ↦ 1, 1, 1,
      fun _ j ↦ if j = 0 then 2 else 1, 100, fun _ j ↦ if j = 0 then 100 else 10, 1 / 2⟩
  have hv : net.IsValid := ⟨by norm_num [net], by norm_num [net], fun _ _ ↦ by norm_num [net],
    fun _ _ ↦ by norm_num [net], by norm_num [net],
    fun _ _ ↦ by simp only [net]; split_ifs <;> norm_num, fun _ ↦ strictAnti_two_one.antitone,
    fun _ _ ↦ by norm_num [net], fun _ _ ↦ by norm_num [net],
    fun _ _ ↦ by simp only [net]; split_ifs <;> norm_num, by norm_num [net], by norm_num [net]⟩
  have hω0 : 0 < net.omega := by norm_num [net]
  have hω1 : net.omega < 1 := by norm_num [net]
  have hs : ∀ i, StrictAnti (net.channelGain i) := fun _ ↦ strictAnti_two_one
  let ptLoc : TransformedPoint 1 (fun _ ↦ 2) := ⟨0, fun _ ↦ 1, 0, 0, 0, 1⟩
  have hloc_feas : ptLoc ∈ transformedFeasibleSet net := by
    rw [mem_transformedFeasibleSet_iff]
    exact ⟨fun _ _ ↦ by norm_num [localTime_apply, net, ptLoc],
      fun _ _ ↦ by norm_num [net, ptLoc], fun _ hx ↦ by norm_num [ptLoc] at hx,
      fun _ _ _ ↦ rfl, fun _ _ ↦ by simp [tailData_apply, ptLoc], by simp [ptLoc],
      by norm_num [net, ptLoc], fun _ _ ↦ by norm_num [ptLoc],
      fun _ _ ↦ by simp only [net, ptLoc]; split_ifs <;> norm_num, fun _ _ ↦ by norm_num [ptLoc],
      fun _ _ ↦ by norm_num [net, ptLoc], fun _ ↦ by norm_num [ptLoc],
      fun _ ↦ by norm_num [ptLoc], fun _ _ ↦ by norm_num [ptLoc]⟩
  have hloc_obj : transformedObjective net ptLoc = 3 / 2 := by
    rw [transformedObjective_apply, Fin.sum_univ_one, Fin.sum_univ_two]; norm_num [net, ptLoc]
  have hpw : ∀ pt' ∈ transformedFeasibleSet net,
      IsMinOn (transformedObjective net) (transformedFeasibleSet net) pt' →
      ∀ (i : Fin 1) (j : Fin 2), 0 < pt'.tau i → 0 < j.val →
        pt'.p i ⟨j.val - 1, by omega⟩ < net.maxPower i ⟨j.val - 1, by omega⟩ := by
    intro pt' hpt'_mem hmin i j htau_pos hj_pos
    rw [Subsingleton.elim i 0] at htau_pos ⊢
    have hj1 : j = 1 := Fin.ext (by omega)
    subst hj1
    change pt'.p 0 0 < 100
    have hf := (mem_transformedFeasibleSet_iff net pt').mp hpt'_mem
    refine lt_of_le_of_ne (by simpa [net] using hf.p_le_max 0 0) fun hp00_eq ↦ ?_
    have hobj_le : transformedObjective net pt' ≤ 3 / 2 := hloc_obj ▸ hmin hloc_feas
    have hT_nn : 0 ≤ pt'.T := by
      have h := hf.local_latency 0 0; rw [localTime_apply] at h
      have hd1 := hf.d_le_input 0 0
      norm_num [net] at h hd1; linarith
    have htau_le : pt'.tau 0 ≤ 3 / 100 := by
      rw [transformedObjective_apply, Fin.sum_univ_one, Fin.sum_univ_two] at hobj_le
      have h1_nn := mul_nonneg (hf.p_nonneg 0 1) htau_pos.le
      have hd0 := sub_nonneg.mpr (hf.d_le_input 0 0)
      have hd1 := sub_nonneg.mpr (hf.d_le_input 0 1)
      norm_num [net] at hobj_le hd0 hd1
      rw [hp00_eq] at hobj_le; linarith
    have hsig_le : tailSignalPower net pt'.p 0 0 ≤ 210 := by
      rw [tailSignalPower_apply, filter_fin2_zero, Fin.sum_univ_two]
      have hp1_le : pt'.p 0 1 ≤ 10 := by simpa [net] using hf.p_le_max 0 1
      norm_num [net]; rw [hp00_eq]; linarith
    have hrate0 := hf.tail_rate_ge 0 0
    rw [tailData_apply, filter_fin2_zero, Fin.sum_univ_two, tailSumRate_apply] at hrate0
    have hlog8 : Real.logb 2 (1 + tailSignalPower net pt'.p 0 0 / net.noisePower) ≤ 8 := by
      have harg := add_pos_of_pos_of_nonneg one_pos
        (div_nonneg (tsig_nn hv (hf.p_nonneg 0) 0) hv.noisePower_pos.le)
      have hpow8 : Real.logb 2 ((2 : ℝ) ^ (8 : ℝ)) = 8 :=
        Real.logb_rpow zero_lt_two (by norm_num)
      have hN1 : net.noisePower = 1 := by norm_num [net, MECNetwork.noisePower_eq]
      refine (Real.logb_le_logb_of_le one_lt_two harg ?_).trans_eq hpow8
      rw [hN1, div_one]; linarith
    have hsum_d_le : pt'.d 0 0 + pt'.d 0 1 ≤ 6 / 25 := by
      rw [show net.bandwidth = 1 from rfl, one_mul] at hrate0
      have hm := mul_le_mul_of_nonneg_left hlog8 htau_pos.le
      linarith
    have hT_ge : 19 / 25 ≤ pt'.T := by
      have hloc := hf.local_latency 0 0; rw [localTime_apply] at hloc
      norm_num [net] at hloc; linarith [hf.d_nonneg 0 1]
    let pt2 : TransformedPoint 1 (fun _ ↦ 2) :=
      ⟨pt'.d, pt'.x, fun _ ↦ 2 * pt'.tau 0, fun _ _ ↦ 50,
        fun _ m ↦ if m = 0 then 40 else pt'.p 0 1 / 2, pt'.T⟩
    have hpt2_feas : pt2 ∈ transformedFeasibleSet net := by
      rw [mem_transformedFeasibleSet_iff]
      refine ⟨hf.local_latency, fun i' m ↦ ?_, fun i' hx0 ↦ ?_,
        fun _ _ hf0 ↦ by norm_num [pt2] at hf0, fun i' m ↦ ?_, hf.sum_x,
        by rw [Fin.sum_univ_one, Fin.sum_univ_two]; norm_num [net, pt2],
        fun _ m ↦ ?_, fun _ m ↦ ?_, hf.d_nonneg, hf.d_le_input, hf.x_nonneg,
        fun _ ↦ by norm_num [pt2]; exact htau_pos.le, fun _ _ ↦ by norm_num [pt2]⟩
      · rw [Subsingleton.elim i' 0]
        have hx0 : pt'.x 0 = 1 := by simpa [Fin.sum_univ_one] using hf.sum_x
        change 2 * pt'.tau 0 / pt'.x 0 + 1 * pt'.d 0 m / 50 ≤ pt'.T
        rw [hx0, div_one]
        have hm_le : pt'.d 0 m ≤ 6 / 25 := by
          have h0 : pt'.d 0 0 ≤ 6 / 25 := by linarith [hf.d_nonneg 0 1]
          have h1 : pt'.d 0 1 ≤ 6 / 25 := by linarith [hf.d_nonneg 0 0]
          fin_cases m <;> [exact h0; exact h1]
        linarith
      · rw [Subsingleton.elim i' 0] at hx0 ⊢
        have hx1 : pt'.x 0 = 1 := by simpa [Fin.sum_univ_one] using hf.sum_x
        linarith
      · rw [Subsingleton.elim i' 0]
        have hN1 : net.noisePower = 1 := by norm_num [net, MECNetwork.noisePower_eq]
        fin_cases m
        · change tailData pt'.d 0 0 ≤ (2 * pt'.tau 0) * tailSumRate net pt2.p 0 0
          have hrate := hf.tail_rate_ge 0 0
          rw [tailData_apply, tailSumRate_apply, tailSignalPower_apply, filter_fin2_zero,
            Fin.sum_univ_two, Fin.sum_univ_two, hN1, show net.bandwidth = 1 from rfl,
            one_mul, div_one] at hrate ⊢
          norm_num [net, pt2] at hrate ⊢
          have harg1 : 0 < 1 + (pt'.p 0 0 * 2 + pt'.p 0 1) := by
            linarith [hf.p_nonneg 0 0, hf.p_nonneg 0 1]
          have hle_sq : 1 + (pt'.p 0 0 * 2 + pt'.p 0 1) ≤ (1 + (80 + pt'.p 0 1 / 2)) ^ 2 := by
            rw [hp00_eq]; nlinarith [hf.p_nonneg 0 1]
          have hlog_sq := Real.logb_le_logb_of_le one_lt_two harg1 hle_sq
          rw [Real.logb_pow, Nat.cast_ofNat] at hlog_sq
          nlinarith
        · change tailData pt'.d 0 1 ≤ (2 * pt'.tau 0) * tailSumRate net pt2.p 0 1
          have hrate := hf.tail_rate_ge 0 1
          rw [tailData_apply, tailSumRate_apply, tailSignalPower_apply, filter_fin2_one,
            sum_singleton, sum_singleton, hN1, show net.bandwidth = 1 from rfl,
            one_mul, div_one] at hrate ⊢
          norm_num [net, pt2] at hrate ⊢
          have hle_sq : 1 + pt'.p 0 1 ≤ (1 + pt'.p 0 1 / 2) ^ 2 := by
            nlinarith [hf.p_nonneg 0 1]
          have hlog_sq := Real.logb_le_logb_of_le one_lt_two (by linarith [hf.p_nonneg 0 1]) hle_sq
          rw [Real.logb_pow, Nat.cast_ofNat] at hlog_sq
          nlinarith
      · fin_cases m <;> simp only [pt2] <;> norm_num; linarith [hf.p_nonneg 0 1]
      · fin_cases m <;> simp only [net, pt2] <;> norm_num
        linarith [show pt'.p 0 1 ≤ 10 by simpa [net] using hf.p_le_max 0 1]
    have hobj_lt : transformedObjective net pt2 < transformedObjective net pt' := by
      simp_rw [transformedObjective_apply, Fin.sum_univ_one, Fin.sum_univ_two]
      norm_num [net, pt2]; rw [hp00_eq]; nlinarith
    exact not_lt_of_ge (hmin hpt2_feas) hobj_lt
  obtain ⟨ptStar, hptStar_mem, hptStar_min⟩ :=
    exists_isMinOn_transformedFeasibleSet hv hω0 ⟨0, by norm_num⟩
  have hptStar_eq : IsTransformedEqFeasible net ptStar :=
    lemma1_tail_rate_eq_at_optimum hv hω1 hs ((mem_transformedFeasibleSet_iff net ptStar).mp
      hptStar_mem) hptStar_min (hpw ptStar hptStar_mem hptStar_min)
  obtain ⟨orig, horig_mem, _, horig_min⟩ := (lemma1_optimal_equivalence_of_nonbinding hv hω0 hω1
    hs ⟨0, by norm_num⟩ hpw (transformedObjective net ptStar)).mpr
      ⟨ptStar, hptStar_mem, rfl, hptStar_min⟩
  exact ⟨net, hv, hω0, hω1, hs, hpw, ⟨ptStar, hptStar_mem, hptStar_min, hptStar_eq⟩,
    ⟨orig, horig_mem, horig_min⟩⟩

/-- Concrete valid two-user NOMA network where a binding strong-user power cap causes the relaxed
transformed problem to achieve a strictly smaller completion time and objective value than every
feasible point of the original problem. -/
theorem lemma1_counterexample_binding_maxPower :
    ∃ (net : MECNetwork 1 (fun _ ↦ 2)) (pt9 : TransformedPoint 1 (fun _ ↦ 2)),
      net.IsValid ∧ 0 < net.omega ∧ net.omega < 1 ∧ StrictAnti (net.channelGain 0) ∧
      pt9 ∈ transformedFeasibleSet net ∧ ∀ pt8 ∈ originalFeasibleSet net,
        pt9.T < 1 ∧ 1 < pt8.T ∧ transformedObjective net pt9 < originalObjective net pt8 := by
  let net : MECNetwork 1 (fun _ ↦ 2) :=
    ⟨fun _ j ↦ if j = 0 then 5 / 2 else 1 / 2, fun _ _ ↦ 1, fun _ _ ↦ 1, fun _ _ ↦ 1, 1, 1,
      fun _ j ↦ if j = 0 then 2 else 1, 36, fun _ j ↦ if j = 0 then 1 / 2 else 7, 99 / 100⟩
  let pt9 : TransformedPoint 1 (fun _ ↦ 2) :=
    ⟨fun _ j ↦ if j = 0 then 2 else 1 / 2, fun _ ↦ 1, fun _ ↦ 5 / 6,
      fun _ j ↦ if j = 0 then 24 else 6, fun _ j ↦ if j = 0 then 1 / 2 else 7, 11 / 12⟩
  have hv : net.IsValid := ⟨by norm_num [net], by norm_num [net], fun _ _ ↦ by norm_num [net],
    fun _ _ ↦ by norm_num [net], by norm_num [net],
    fun _ _ ↦ by simp only [net]; split_ifs <;> norm_num, fun _ ↦ strictAnti_two_one.antitone,
    fun _ _ ↦ by simp only [net]; split_ifs <;> norm_num, fun _ _ ↦ by norm_num [net],
    fun _ _ ↦ by simp only [net]; split_ifs <;> norm_num, by norm_num [net], by norm_num [net]⟩
  have hpt9_feas : pt9 ∈ transformedFeasibleSet net := by
    rw [mem_transformedFeasibleSet_iff]
    refine ⟨fun _ _ ↦ by simp only [localTime_apply, net, pt9]; split_ifs <;> norm_num,
      fun _ _ ↦ by simp only [net, pt9]; split_ifs <;> norm_num, fun _ hx ↦ by norm_num [pt9] at hx,
      fun _ _ hf0 ↦ by simp only [pt9] at hf0; split_ifs at hf0 <;> norm_num at hf0,
      fun i ⟨k, hk⟩ ↦ ?_, by simp [pt9],
      by rw [Fin.sum_univ_one, Fin.sum_univ_two]; norm_num [net, pt9],
      fun _ _ ↦ by simp only [pt9]; split_ifs <;> norm_num,
      fun _ _ ↦ by simp only [net, pt9]; split_ifs <;> norm_num,
      fun _ _ ↦ by simp only [pt9]; split_ifs <;> norm_num,
      fun _ _ ↦ by simp only [net, pt9]; split_ifs <;> norm_num,
      fun _ ↦ by norm_num [pt9], fun _ ↦ by norm_num [pt9],
      fun _ _ ↦ by simp only [pt9]; split_ifs <;> norm_num⟩
    rw [Subsingleton.elim i 0]
    have hlog8 : Real.logb 2 8 = 3 := by
      rw [(by norm_num : (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ)), Real.logb_rpow zero_lt_two (by norm_num)]
    rcases k with _ | _ | k
    · change tailData pt9.d 0 0 ≤ pt9.tau 0 * tailSumRate net pt9.p 0 0
      rw [tailData_apply, tailSumRate_apply, tailSignalPower_apply, filter_fin2_zero,
        Fin.sum_univ_two, Fin.sum_univ_two, show 1 + (pt9.p 0 0 * net.channelGain 0 0 +
          pt9.p 0 1 * net.channelGain 0 1) / net.noisePower = 9 by
          norm_num [net, pt9, MECNetwork.noisePower_eq]]
      have hle := Real.logb_le_logb_of_le one_lt_two (by norm_num) (by norm_num : (8 : ℝ) ≤ 9)
      rw [hlog8] at hle; norm_num [net, pt9]; linarith
    · change tailData pt9.d 0 1 ≤ pt9.tau 0 * tailSumRate net pt9.p 0 1
      rw [tailData_apply, tailSumRate_apply, tailSignalPower_apply, filter_fin2_one,
        sum_singleton, sum_singleton, show 1 + pt9.p 0 1 * net.channelGain 0 1 / net.noisePower = 8
          by norm_num [net, pt9, MECNetwork.noisePower_eq], hlog8]; norm_num [net, pt9]
    · omega
  have hpt9_obj : transformedObjective net pt9 = 39 / 40 := by
    rw [transformedObjective_apply, Fin.sum_univ_one, Fin.sum_univ_two]; norm_num [net, pt9]
  refine ⟨net, pt9, hv, by norm_num [net], by norm_num [net], strictAnti_two_one, hpt9_feas,
    fun pt8 hpt8_mem ↦ ?_⟩
  have hpt8 := (mem_originalFeasibleSet_iff net pt8).mp hpt8_mem
  have hT_gt : 1 < pt8.T := by
    by_contra hT_le; push Not at hT_le
    have hloc := hpt8.local_latency 0 0; rw [localTime_apply] at hloc
    have hd00 : 3 / 2 ≤ pt8.d 0 0 := by norm_num [net] at hloc; linarith
    have hoff := hpt8.offload_latency 0 0; rw [offloadTime_apply] at hoff
    have ht0_le : pt8.t 0 ≤ 1 := by
      linarith [div_nonneg (mul_nonneg (hv.cyclesPerBit_pos 0 0).le (hpt8.d_nonneg 0 0))
        (hpt8.f_nonneg 0 0)]
    have hx0 : pt8.x 0 = 1 := by simpa [Fin.sum_univ_one] using hpt8.sum_x
    have hinterf_nn := tint_nn hv (hpt8.p_nonneg 0) 0
    have hN1 : net.noisePower = 1 := by norm_num [net, MECNetwork.noisePower_eq]
    have hden_pos : 0 < net.noisePower + tailInterference net pt8.p 0 0 := by linarith
    have hsinr_pos := add_pos_of_pos_of_nonneg zero_lt_one
      (div_nonneg (mul_nonneg (hpt8.p_nonneg 0 0) (hv.channelGain_pos 0 0).le) hden_pos.le)
    have hp00 : pt8.p 0 0 ≤ 1 / 2 := by simpa [net] using hpt8.p_le_max 0 0
    have hdiv_le : pt8.p 0 0 * net.channelGain 0 0 /
        (net.noisePower + tailInterference net pt8.p 0 0) ≤ 1 := by
      rw [div_le_iff₀ hden_pos, hN1, show net.channelGain 0 0 = 2 from rfl]; linarith
    have hsr_le : shannonRate net pt8.p 0 0 ≤ 1 := by
      rw [shannonRate_apply, show net.bandwidth = 1 from rfl, one_mul]
      exact (Real.logb_le_logb_of_le one_lt_two hsinr_pos (by linarith)).trans_eq
        (Real.logb_self_eq_one one_lt_two)
    have hrate := hpt8.rate_eq 0 0; rw [dataRate_apply, hx0, one_mul] at hrate
    nlinarith [hpt8.t_nonneg 0]
  have hobj8_gt : 99 / 100 < originalObjective net pt8 := by
    rw [originalObjective_apply, show net.omega = 99 / 100 from rfl]
    have hsum_nn : 0 ≤ ∑ i : Fin 1, ∑ j : Fin 2, (pt8.p i j * pt8.x i * pt8.t i +
        net.cyclesPerBit i j * net.energyPerCycle i j * (net.inputBits i j - pt8.d i j)) :=
      sum_nonneg fun i _ ↦ sum_nonneg fun j _ ↦ add_nonneg
        (mul_nonneg (mul_nonneg (hpt8.p_nonneg i j) (hpt8.x_nonneg i)) (hpt8.t_nonneg i))
        (mul_nonneg (by norm_num [net]) (sub_nonneg.mpr (hpt8.d_le_input i j)))
    linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 - 99 / 100) hsum_nn]
  exact ⟨by norm_num [pt9], hT_gt, by linarith⟩

end Papers.arxiv_1908_04689
