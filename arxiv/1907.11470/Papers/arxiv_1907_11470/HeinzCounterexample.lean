module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anjali Jaiswal, D. Bahuguna, "Study of
   fractional evolution equations involving Hilfer fractional derivative of order $1<\gamma<2$
   and type $0 \leq \delta \leq 1$", arXiv:1907.11470, https://arxiv.org/abs/1907.11470.
   Original paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Noncompactness.Basic
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.SetTheory.Descriptive.VitaliSet

/-!
# Non-Separable Banach Space Counterexample for Pointwise Noncompactness Integrability

Concrete infinite-dimensional Banach-space counterexample clarifying the separability hypothesis in
`arXiv:1907.11470` (Anjali Jaiswal and D. Bahuguna, *Study of fractional evolution equations
involving Hilfer fractional derivative of order $1 < \gamma < 2$ and type $0 \leq \delta \leq 1$*),
proved under standard Lean axioms.

Following Heinz (1983), we construct a closed subspace `heinzBanachSpace` in
$\ell^\infty(\mathrm{List}\,\mathrm{Bool}, \mathbb{R})$ and a uniformly bounded Bochner-integrable
sequence `heinzStepSeq` on $(0, 1]$ whose pointwise Hausdorff measure of noncompactness is neither
Lebesgue strongly measurable nor Lebesgue integrable on $(0, 1]$.

## Main declarations

- `heinzBanachSpace`, `isClosed_heinzBanachSpace`, `instCompleteSpaceHeinzBanachSpace`,
  `heinzStepSeq`, `heinzStepSeq_of_notMem`, `norm_heinzStepSeq_le`,
  `aestronglyMeasurable_heinzStepSeq`, `integrableOn_heinzStepSeq`,
  `not_aestronglyMeasurable_mnc_heinzStepSeq`, `not_integrableOn_mnc_heinzStepSeq`.

## Source correspondence

`main.tex` (`arXiv:1907.11470`): Section 2.1, Proposition 2 (lines 170–179).

## Formalization notes

Statement note for `arXiv:1907.11470`: in Proposition 2 (line 170), Lebesgue measurability
and $L^1$ membership of $t \mapsto \psi(\{\omega_n(t)\})$ on general Banach spaces require
separability (cf. H.-P. Heinz, *J. Differential Equations* 48 (1983), 405–439).
-/

public section

namespace Papers.arxiv_1907_11470

open Filter MeasureTheory Set
open scoped Topology

private abbrev lInfty := lp (fun _ : List Bool ↦ ℝ) ⊤

private noncomputable def dBit (t : ℝ) (k : ℕ) : Bool := decide (⌊t * (2 : ℝ) ^ (k + 1)⌋ % 2 = 1)

private noncomputable def dPref (t : ℝ) (m : ℕ) : List Bool :=
  List.ofFn (fun i : Fin m ↦ dBit t i.val)

private lemma dPref_len (t : ℝ) (m : ℕ) : (dPref t m).length = m := List.length_ofFn

private lemma dBit_ne_of_lt {s t : ℝ} (hs : s ∈ Ico 0 1) (ht : t ∈ Ico 0 1) (hst : s < t) :
    ∃ m : ℕ, dBit s m ≠ dBit t m := by
  classical
  have hsub : 0 < t - s := sub_pos.mpr hst; obtain ⟨M, hM⟩ := exists_nat_gt (1 / (t - s))
  have hpowM : 1 < (t - s) * (2 : ℝ) ^ M :=
    (mul_comm (M : ℝ) (t - s) ▸ (div_lt_iff₀ hsub).mp hM).trans
      (mul_lt_mul_of_pos_left (by exact_mod_cast M.lt_two_pow_self) hsub)
  have hex : ∃ k : ℕ, ⌊s * (2 : ℝ) ^ k⌋ < ⌊t * (2 : ℝ) ^ k⌋ := ⟨M, by
    have hlt : s * (2 : ℝ) ^ M + 1 < t * (2 : ℝ) ^ M := by linarith
    have h1 := (Int.floor_add_one (s * (2 : ℝ) ^ M)).symm; have h2 := Int.floor_mono hlt.le; omega⟩
  let k₀ : ℕ := Nat.find hex; have hk₀_spec := Nat.find_spec hex
  have hk₀_ne : k₀ ≠ 0 := fun h0 ↦ by
    have hs0 : ⌊s * (2 : ℝ) ^ (0 : ℕ)⌋ = 0 := by
      rw [pow_zero, mul_one]; exact Int.floor_eq_iff.mpr ⟨by simpa using hs.1, by simpa using hs.2⟩
    have ht0 : ⌊t * (2 : ℝ) ^ (0 : ℕ)⌋ = 0 := by
      rw [pow_zero, mul_one]; exact Int.floor_eq_iff.mpr ⟨by simpa using ht.1, by simpa using ht.2⟩
    rw [show Nat.find hex = 0 from h0, hs0, ht0] at hk₀_spec; exact lt_irrefl 0 hk₀_spec
  let m : ℕ := k₀ - 1; have hm_succ : m + 1 = k₀ := Nat.sub_add_cancel (Nat.pos_of_ne_zero hk₀_ne)
  let q : ℤ := ⌊s * (2 : ℝ) ^ m⌋
  have hqt : ⌊t * (2 : ℝ) ^ m⌋ = q := le_antisymm (not_lt.mp (Nat.find_min hex (by omega)))
    (Int.floor_mono (mul_le_mul_of_nonneg_right hst.le (by positivity)))
  have hfs_lo : 2 * q ≤ ⌊s * (2 : ℝ) ^ (m + 1)⌋ := Int.le_floor.mpr (by
    have h1 : (q : ℝ) ≤ s * (2 : ℝ) ^ m := Int.floor_le _; rw [pow_succ]; push_cast; linarith)
  have hft_hi : ⌊t * (2 : ℝ) ^ (m + 1)⌋ < 2 * q + 2 := Int.floor_lt.mpr (by
    have h1 := hqt ▸ Int.lt_floor_add_one (t * (2 : ℝ) ^ m); rw [pow_succ]; push_cast; linarith)
  have hlt_succ : ⌊s * (2 : ℝ) ^ (m + 1)⌋ < ⌊t * (2 : ℝ) ^ (m + 1)⌋ := hm_succ ▸ hk₀_spec
  refine ⟨m, ?_⟩; dsimp only [dBit]
  have hms : ⌊s * (2 : ℝ) ^ (m + 1)⌋ % 2 = 0 := by omega
  have hmt : ⌊t * (2 : ℝ) ^ (m + 1)⌋ % 2 = 1 := by omega
  simp [hms, hmt]

private lemma dPref_ne {s t : ℝ} (hs : s ∈ Ico 0 1) (ht : t ∈ Ico 0 1) (hne : s ≠ t) :
    ∃ m : ℕ, ∀ k ≥ m + 1, dPref s k ≠ dPref t k := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, dBit s m ≠ dBit t m :=
    (lt_or_gt_of_ne hne).elim (dBit_ne_of_lt hs ht) fun h ↦
      (dBit_ne_of_lt ht hs h).imp fun _ h' ↦ h'.symm
  refine ⟨m, fun k hk heq ↦ hm ?_⟩; have hlt : m < k := by omega
  simpa [dPref, hlt] using congrArg (fun l : List Bool ↦ l[m]?) heq

private lemma measurableSet_dBit (k : ℕ) (b : Bool) : MeasurableSet {t : ℝ | dBit t k = b} := by
  have hodd : MeasurableSet {r : ℝ | ⌊r⌋ % 2 = 1} := by
    rw [show {r : ℝ | ⌊r⌋ % 2 = 1} = ⋃ z : {z : ℤ // z % 2 = 1}, Ico (z.1 : ℝ) ((z.1 : ℝ) + 1) by
      ext r; simp only [mem_ofPred_eq, mem_iUnion, Subtype.exists, mem_Ico]
      exact ⟨fun h ↦ ⟨⌊r⌋, h, Int.floor_le r, Int.lt_floor_add_one r⟩,
        fun ⟨z, hz, hlo, hhi⟩ ↦ Int.floor_eq_iff.mpr ⟨hlo, hhi⟩ ▸ hz⟩]
    exact MeasurableSet.iUnion fun _ ↦ measurableSet_Ico
  have htrue : MeasurableSet {t : ℝ | dBit t k = true} := by
    rw [show {t : ℝ | dBit t k = true} =
      (fun t : ℝ ↦ t * (2 : ℝ) ^ (k + 1)) ⁻¹' {r : ℝ | ⌊r⌋ % 2 = 1} by ext; simp [dBit]]
    exact hodd.preimage (measurable_id.mul_const _)
  cases b
  · rw [show {t : ℝ | dBit t k = false} = {t : ℝ | dBit t k = true}ᶜ by ext; simp]
    exact htrue.compl
  · exact htrue

private noncomputable def unitVec (p : List Bool) : lInfty := lp.single ⊤ p (1 : ℝ)

private noncomputable def branchVec (s : ℝ) : lInfty :=
  ⟨fun p ↦ if p = dPref s p.length then (1 : ℝ) else 0,
    memℓp_infty ⟨1, by rintro _ ⟨p, rfl⟩; dsimp only; split_ifs <;> norm_num⟩⟩

/-- Closed subspace of $\ell^\infty(\mathrm{List}\,\mathrm{Bool}, \mathbb{R})$ spanned topologically
by all dyadic prefix unit vectors and the branch vectors indexed by `Descriptive.vitaliSetIco`. -/
noncomputable def heinzBanachSpace : Submodule ℝ (lp (fun _ : List Bool ↦ ℝ) ⊤) :=
  (Submodule.span ℝ (Set.range unitVec ∪ branchVec '' Descriptive.vitaliSetIco)).topologicalClosure

/-- `heinzBanachSpace` is closed in $\ell^\infty(\mathrm{List}\,\mathrm{Bool}, \mathbb{R})$. -/
theorem isClosed_heinzBanachSpace :
    IsClosed (heinzBanachSpace : Set (lp (fun _ : List Bool ↦ ℝ) ⊤)) :=
  Submodule.isClosed_topologicalClosure _

/-- `heinzBanachSpace` is a complete real Banach space under the inherited supremum norm. -/
instance instCompleteSpaceHeinzBanachSpace : CompleteSpace heinzBanachSpace :=
  isClosed_heinzBanachSpace.completeSpace_coe

private lemma unitVec_mem (p : List Bool) : unitVec p ∈ heinzBanachSpace :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span (mem_union_left _ ⟨p, rfl⟩))

private lemma branchVec_mem {s : ℝ} (hs : s ∈ Descriptive.vitaliSetIco) :
    branchVec s ∈ heinzBanachSpace :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span (mem_union_right _ ⟨s, hs, rfl⟩))

/-- Dyadic-prefix unit-vector trajectories in `heinzBanachSpace` supported on $[0, 1)$. -/
noncomputable def heinzStepSeq (m : ℕ) (t : ℝ) : heinzBanachSpace := by
  classical exact if t ∈ Ico 0 1 then ⟨unitVec (dPref t m), unitVec_mem _⟩ else 0

@[simp, grind =]
theorem heinzStepSeq_of_notMem (m : ℕ) {t : ℝ} (ht : t ∉ Ico 0 1) : heinzStepSeq m t = 0 := by
  classical simp [heinzStepSeq, ht]

/-- Every `heinzStepSeq n` is uniformly bounded in norm by $1$ on $\mathbb{R}$. -/
theorem norm_heinzStepSeq_le (n : ℕ) (t : ℝ) : ‖heinzStepSeq n t‖ ≤ 1 := by
  classical dsimp only [heinzStepSeq]; split_ifs
  · change ‖unitVec (dPref t n)‖ ≤ 1; simp [unitVec]
  · simp

/-- Every `heinzStepSeq n` is strongly measurable with respect to Lebesgue measure on $(0, 1]$. -/
theorem aestronglyMeasurable_heinzStepSeq (n : ℕ) :
    AEStronglyMeasurable (heinzStepSeq n) (volume.restrict (Ioc 0 1)) := by
  classical
  let f : (Fin n → Bool) → heinzBanachSpace := fun v ↦ ⟨unitVec (List.ofFn v), unitVec_mem _⟩
  let S : (Fin n → Bool) → Set ℝ := fun v ↦ Ico 0 1 ∩ ⋂ i : Fin n, {t : ℝ | dBit t i.val = v i}
  have hsm : StronglyMeasurable (∑ v : Fin n → Bool, (S v).indicator (fun _ ↦ f v)) :=
    Finset.stronglyMeasurable_sum Finset.univ fun v _ ↦ stronglyMeasurable_const.indicator
      (measurableSet_Ico.inter (MeasurableSet.iInter fun i ↦ measurableSet_dBit i.val (v i)))
  refine hsm.aestronglyMeasurable.congr (Eventually.of_forall fun t ↦ ?_)
  rw [Finset.sum_apply]; dsimp only [heinzStepSeq]; by_cases ht : t ∈ Ico 0 1
  · rw [ite_eq_left_iff.mpr fun h ↦ (h ht).elim]
    let v₀ : Fin n → Bool := fun i ↦ dBit t i.val
    rw [Finset.sum_eq_single v₀ (fun v _ hv_ne ↦ indicator_of_notMem
        (fun (h : t ∈ S v) ↦ hv_ne (funext fun i ↦ (mem_iInter.mp h.2 i).symm)) _)
      (fun hv₀ ↦ (hv₀ (Finset.mem_univ v₀)).elim)]
    exact indicator_of_mem (⟨ht, mem_iInter.mpr fun _ ↦ rfl⟩ : t ∈ S v₀) _
  · rw [ite_eq_right_iff.mpr fun h ↦ (ht h).elim]
    exact Finset.sum_eq_zero fun v _ ↦ indicator_of_notMem (fun (h : t ∈ S v) ↦ ht h.1) _

/-- Every `heinzStepSeq n` is Bochner integrable on $(0, 1]$. -/
theorem integrableOn_heinzStepSeq (n : ℕ) : IntegrableOn (heinzStepSeq n) (Ioc 0 1) :=
  (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := (1 : ℝ))).mono'
    (aestronglyMeasurable_heinzStepSeq n)
    (Eventually.of_forall fun t ↦ by simpa using norm_heinzStepSeq_le n t)

private lemma unitVec_self (p : List Bool) : unitVec p p = 1 :=
  lp.single_apply_self (E := fun _ : List Bool ↦ ℝ) ⊤ p 1

private lemma unitVec_ne {p q : List Bool} (h : q ≠ p) : unitVec p q = 0 :=
  lp.single_apply_ne (E := fun _ : List Bool ↦ ℝ) ⊤ p 1 h

private lemma mnc_le_half {t : ℝ} (ht : t ∈ Descriptive.vitaliSetIco) :
    Metric.hausdorffNoncompactness (Set.range fun m ↦ heinzStepSeq m t) ≤ 1 / 2 := by
  have ht_ico : t ∈ Ico 0 1 := Descriptive.vitaliSetIco_subset_Ico ht
  let c : heinzBanachSpace := ⟨(1 / 2 : ℝ) • branchVec t, Submodule.smul_mem _ _ (branchVec_mem ht)⟩
  have hsub : (Set.range fun m ↦ heinzStepSeq m t) ⊆ Metric.closedBall c (1 / 2) := by
    rintro _ ⟨m, rfl⟩; rw [Metric.mem_closedBall, dist_eq_norm]; dsimp only
    rw [show heinzStepSeq m t = ⟨unitVec (dPref t m), unitVec_mem _⟩ by
      classical simp [heinzStepSeq, ht_ico]]
    refine lp.norm_le_of_forall_le (by norm_num) fun p ↦ ?_
    change ‖unitVec (dPref t m) p - (1 / 2 : ℝ) * branchVec t p‖ ≤ 1 / 2
    by_cases hp : p = dPref t m
    · subst hp; rw [unitVec_self]; dsimp only [branchVec]; simp only [dPref_len, ↓reduceIte]
      norm_num
    · rw [unitVec_ne hp]; dsimp only [branchVec]; split_ifs <;> norm_num
  exact (Metric.hausdorffNoncompactness_mono hsub Metric.isBounded_closedBall).trans
    (Metric.hausdorffNoncompactness_closedBall_le c (by norm_num))

private lemma tendsto_eval_zero {t : ℝ} (ht_ico : t ∈ Ico 0 1)
    (ht_not : t ∉ Descriptive.vitaliSetIco) (x : heinzBanachSpace) :
    Tendsto (fun k : ℕ ↦ (x : lInfty) (dPref t k)) atTop (𝓝 0) := by
  let V : Submodule ℝ lInfty :=
    { carrier := {y | Tendsto (fun k : ℕ ↦ y (dPref t k)) atTop (𝓝 0)}
      zero_mem' := tendsto_const_nhds, add_mem' := fun ha hb ↦ by simpa using ha.add hb
      smul_mem' := fun c _ ha ↦ by simpa using ha.const_mul c }
  have hV_closed : IsClosed (V : Set lInfty) := by
    rw [← closure_subset_iff_isClosed]; intro y hy; rw [Metric.mem_closure_iff] at hy
    change Tendsto (fun k : ℕ ↦ y (dPref t k)) atTop (𝓝 0); rw [Metric.tendsto_atTop]
    intro ε hε; obtain ⟨z, hzV, hyz⟩ := hy (ε / 2) (half_pos hε); rw [dist_eq_norm] at hyz
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hzV (ε / 2) (half_pos hε); refine ⟨K, fun k hk ↦ ?_⟩
    have hcoord := lp.norm_apply_le_norm ENNReal.top_ne_zero (y - z) (dPref t k)
    have hzk := hK k hk; rw [Real.dist_eq, sub_zero] at hzk ⊢
    rw [lp.coeFn_sub, Pi.sub_apply, Real.norm_eq_abs] at hcoord
    linarith [abs_sub_abs_le_abs_sub (y (dPref t k)) (z (dPref t k)), hyz]
  have hgen : Set.range unitVec ∪ branchVec '' Descriptive.vitaliSetIco ⊆ (V : Set _) := by
    rintro y (⟨p, rfl⟩ | ⟨s, hsS, rfl⟩)
    · refine tendsto_const_nhds.congr' ?_; filter_upwards [eventually_ge_atTop (p.length + 1)]
        with k hk; exact (unitVec_ne fun heq ↦ by
        have hlen := congrArg List.length heq; rw [dPref_len] at hlen; omega).symm
    · obtain ⟨m, hm⟩ := dPref_ne (Descriptive.vitaliSetIco_subset_Ico hsS) ht_ico
        fun h ↦ ht_not (h ▸ hsS)
      refine tendsto_const_nhds.congr' ?_; filter_upwards [eventually_ge_atTop (m + 1)] with k hk
      dsimp only [branchVec]; rw [dPref_len]; simp [(hm k hk).symm]
  exact Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr hgen) hV_closed x.2

private lemma three_quarters_le_mnc {t : ℝ} (ht_ico : t ∈ Ico 0 1)
    (ht_not : t ∉ Descriptive.vitaliSetIco) :
    3 / 4 ≤ Metric.hausdorffNoncompactness (Set.range fun m ↦ heinzStepSeq m t) := by
  have hQ_bdd : Bornology.IsBounded (Set.range fun m ↦ heinzStepSeq m t) :=
    (Metric.isBounded_closedBall (x := (0 : heinzBanachSpace)) (r := 1)).subset <| by
      rintro _ ⟨m, rfl⟩; simpa using norm_heinzStepSeq_le m t
  refine le_csInf (Metric.nonempty_setOf_hasFiniteEpsNet hQ_bdd) ?_; rintro ε ⟨-, F, hF_fin, hF_net⟩
  have hev : ∀ᶠ k : ℕ in atTop, ∀ y ∈ F, |(y : lInfty) (dPref t k)| < 1 / 4 :=
    hF_fin.eventually_all.mpr fun y _ ↦ by
      obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp (tendsto_eval_zero ht_ico ht_not y) (1 / 4)
        (by norm_num)
      filter_upwards [eventually_ge_atTop K] with k hk; simpa [Real.dist_eq] using hK k hk
  obtain ⟨k, hk⟩ := hev.exists; obtain ⟨y, hyF, hdist⟩ := hF_net (heinzStepSeq k t) ⟨k, rfl⟩
  have hk_mem : heinzStepSeq k t = ⟨unitVec (dPref t k), unitVec_mem _⟩ := by
    classical simp [heinzStepSeq, ht_ico]
  have hcoord : |(heinzStepSeq k t : lInfty) (dPref t k) - (y : lInfty) (dPref t k)| ≤
      dist (heinzStepSeq k t) y := by
    rw [dist_eq_norm]; simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm ENNReal.top_ne_zero
      ((heinzStepSeq k t : lInfty) - (y : lInfty)) (dPref t k)
  rw [show (heinzStepSeq k t : lInfty) (dPref t k) = 1 by rw [hk_mem]; exact unitVec_self _]
    at hcoord
  linarith [abs_lt.mp (hk y hyF), le_abs_self (1 - (y : lInfty) (dPref t k))]

/-- Pointwise Hausdorff measure of noncompactness of `{heinzStepSeq n t | n : ℕ}` fails to be
Lebesgue strongly measurable on $(0, 1]$. -/
theorem not_aestronglyMeasurable_mnc_heinzStepSeq :
    ¬ AEStronglyMeasurable
      (fun t ↦ Metric.hausdorffNoncompactness (Set.range fun n ↦ heinzStepSeq n t))
      (volume.restrict (Ioc 0 1)) := by
  intro haesm
  let φ : ℝ → ℝ := fun t ↦ Metric.hausdorffNoncompactness (Set.range fun n ↦ heinzStepSeq n t)
  let S : Set ℝ := Descriptive.vitaliSetIco
  let ind_lt : ℝ → ℝ := (Iio (3 / 4 : ℝ)).indicator fun _ ↦ (1 : ℝ)
  have hind_vol : AEStronglyMeasurable ((Ioo 0 1).indicator (ind_lt ∘ φ)) volume :=
    (aestronglyMeasurable_indicator_iff measurableSet_Ioo).mpr
      (((measurable_const.indicator measurableSet_Iio).comp_aemeasurable
        (haesm.mono_measure (Measure.restrict_mono Ioo_subset_Ioc_self le_rfl)).aemeasurable
        ).aestronglyMeasurable)
  have hae_S : (Ioo 0 1).indicator (ind_lt ∘ φ) =ᵐ[volume] S.indicator (fun _ ↦ (1 : ℝ)) := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with t (ht0 : t ≠ 0)
    by_cases htS : t ∈ S
    · have ht_ico := Descriptive.vitaliSetIco_subset_Ico htS
      rw [indicator_of_mem (⟨lt_of_le_of_ne ht_ico.1 ht0.symm, ht_ico.2⟩ : t ∈ Ioo 0 1)]
      dsimp only [Function.comp_apply, ind_lt]
      rw [indicator_of_mem (h := (mnc_le_half htS).trans_lt (by norm_num)), indicator_of_mem htS]
    · rw [indicator_of_notMem htS]; by_cases ht : t ∈ Ioo 0 1
      · rw [indicator_of_mem ht]; dsimp only [Function.comp_apply, ind_lt]
        exact indicator_of_notMem (not_lt.mpr (three_quarters_le_mnc (Ioo_subset_Ico_self ht) htS))
          _
      · exact indicator_of_notMem ht _
  have hpre : S.indicator (fun _ ↦ (1 : ℝ)) ⁻¹' Ioi (1 / 2 : ℝ) = S := by
    ext t; by_cases htS : t ∈ S <;> simp [htS]; norm_num
  have hnm : NullMeasurableSet S volume :=
    hpre ▸ (hind_vol.congr hae_S).aemeasurable.nullMeasurable measurableSet_Ioi
  exact Descriptive.isVitaliSet_vitaliSetIco.not_nullMeasurableSet hnm

/-- Pointwise Hausdorff measure of noncompactness of `{heinzStepSeq n t | n : ℕ}` fails to be
Lebesgue integrable on $(0, 1]$. -/
theorem not_integrableOn_mnc_heinzStepSeq :
    ¬ IntegrableOn
      (fun t ↦ Metric.hausdorffNoncompactness (Set.range fun n ↦ heinzStepSeq n t)) (Ioc 0 1) :=
  fun hint ↦ not_aestronglyMeasurable_mnc_heinzStepSeq hint.aestronglyMeasurable

end Papers.arxiv_1907_11470
