module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miguel Coviello Gonzalez, Marek Chrobak, "A
   Waste-Efficient Algorithm for Single-Droplet Sample Preparation on Microfluidic Chips",
   arXiv:1908.09618, https://arxiv.org/abs/1908.09618. Original paper copyright (c) 2019 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Data.Rat.Defs
public import Papers.arxiv_1908_09618.Algorithm
public import Papers.arxiv_1908_09618.Dyadic
public import Papers.arxiv_1908_09618.MixingGraph
public import Papers.arxiv_1908_09618.StepBuilder

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_1908_09618.Converters
import Papers.arxiv_1908_09618.ConvertersOne
import Papers.arxiv_1908_09618.Coupling

/-!
# Mixing Graph Size `O(d²)` and Running Time `O(|G|)` (Section 5)

This module formalizes the size and running-time bounds from Section 5 ("Size of mixing graphs and
running time") of Coviello Gonzalez and Chrobak (`arXiv:1908.09618`), using
`Cslib.Algorithms.Lean.TimeM` for the time-monad complexity analysis, together with concrete
non-degenerate joint-hypothesis witnesses exercising the main theorems.

## Main definitions

- `Papers.arxiv_1908_09618.rprM`: `TimeM`-instrumented RPR procedure.
- `Papers.arxiv_1908_09618.rprisM`: `TimeM`-instrumented Algorithm `RPR-IS`.

## Main results

- `Papers.arxiv_1908_09618.rprGraph_numVertices_le`: `|G₀| = O(d₀²)` (`≤ 18 * d₀²`).
- `Papers.arxiv_1908_09618.rprisGraph_numVertices_le`: `|G| = O(d²)` (`≤ 23 * d²`).
- `Papers.arxiv_1908_09618.rprisM_spec`: `(rprisM t).ret = rprisGraph t` and
  `(rprisM t).time ≤ 8 * (rprisGraph t).numVertices` (`O(|G|)` running time).
- Concrete non-degenerate witnesses on `t = 11 / 256`, `t = 17 / 64`, `t = 15 / 16`, and
  Observation 1 `(7, 5)`.
-/

public section

namespace Papers.arxiv_1908_09618

/-! ### Structural Graph Bounds Relating Sinks and Mixers -/

/-- Any binary-input mixing graph producing a concentration strictly in `(0, 1)` contains at least
one internal micro-mixer. -/
theorem one_le_numMixers_of_produces_interior {G : MixingGraph} (hbin : G.HasBinaryInputs)
    {t : ℚ} (hprod : G.Produces t) (h0 : 0 < t) (h1 : t < 1) : 1 ≤ G.numMixers := by
  by_contra hlt
  have hm0 : G.numMixers = 0 := by omega
  have hmem := (MixingGraph.produces_iff G t).mp hprod
  rw [MixingGraph.mem_outputConfig_iff] at hmem
  rcases hmem with ⟨j, hj⟩
  rw [MixingGraph.sinkLabel_eq_outPortLabel] at hj
  cases hp : G.edge.symm (.sink j) with
  | source i =>
    rw [hp, MixingGraph.outPortLabel_source] at hj
    have hsi := (MixingGraph.hasBinaryInputs_iff_forall_mem G).mp hbin (G.sourceLabel i)
      ((MixingGraph.mem_inputConfig_iff G _).mpr ⟨i, rfl⟩)
    rcases hsi with hsrc0 | hsrc1 <;> linarith
  | mixer u _ =>
    exact absurd u.isLt (by omega)

/-- Any binary-input mixing graph whose outputs all lie strictly in `(0, 1)` has at most twice as
many sinks/sources as micro-mixers (`numSources ≤ 2 * numMixers`), since no source can wire
directly to a sink and each mixer provides only two output ports. -/
theorem numSources_le_two_mul_numMixers_of_interior {G : MixingGraph} (hbin : G.HasBinaryInputs)
    (hint : HasInteriorOutputs G) : G.numSources ≤ 2 * G.numMixers := by
  have hnot_src : ∀ j : Fin G.numSources,
      ∃ (u : Fin G.numMixers) (p : Fin 2), G.edge.symm (.sink j) = .mixer u p := by
    intro j
    cases hp : G.edge.symm (.sink j) with
    | source i =>
      have hlab : G.sinkLabel j = G.sourceLabel i := by
        rw [MixingGraph.sinkLabel_eq_outPortLabel, hp, MixingGraph.outPortLabel_source]
      have hmem : G.sinkLabel j ∈ G.outputConfig :=
        (MixingGraph.mem_outputConfig_iff G _).mpr ⟨j, rfl⟩
      have hbounds := hasInteriorOutputs_iff.mp hint _ hmem
      have hsi := (MixingGraph.hasBinaryInputs_iff_forall_mem G).mp hbin (G.sourceLabel i)
        ((MixingGraph.mem_inputConfig_iff G _).mpr ⟨i, rfl⟩)
      rcases hsi with h0 | h1 <;> linarith
    | mixer u p => exact ⟨u, p, rfl⟩
  choose u p hup using hnot_src
  let f : Fin G.numSources → Fin G.numMixers × Fin 2 := fun j => (u j, p j)
  have hf : Function.Injective f := by
    intro j₁ j₂ h
    have hu : u j₁ = u j₂ := congrArg Prod.fst h
    have hp' : p j₁ = p j₂ := congrArg Prod.snd h
    have heq : G.edge.symm (.sink j₁) = G.edge.symm (.sink j₂) := by
      rw [hup j₁, hup j₂, hu, hp']
    exact InPort.sink.inj (G.edge.symm.injective heq)
  have hcard := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_fin, Fintype.card_prod] at hcard
  omega

/-! ### Quadratic Size Bound `|G| = O(d²)` (Section 5) -/

/-- Quadratic mixer-count bound for RPR: for every dyadic `t₀ ∈ [1/4, 3/4]`,
`(rprGraph t₀).numMixers ≤ (precision t₀) ^ 2 + 10 * precision t₀`. -/
theorem rprGraph_numMixers_le {t₀ : ℚ} (ht : IsDyadic t₀) (hlo : 1 / 4 ≤ t₀) (hhi : t₀ ≤ 3 / 4) :
    (rprGraph t₀).numMixers ≤ (precision t₀) ^ 2 + 10 * precision t₀ := by
  induction hd : precision t₀ using Nat.strong_induction_on generalizing t₀ with
  | _ d ih =>
    have hd1 : 1 ≤ precision t₀ := one_le_precision ht (by linarith) (by linarith)
    by_cases hb : IsBaseTarget t₀
    · rw [rprGraph_base hb]
      have hm4 := (baseGraph_spec hb).2.2.2
      nlinarith
    · have hd4 : 4 ≤ precision t₀ := four_le_precision_of_not_base ht hlo hhi hb
      rcases rprStep_target_props ht hlo hhi hb with ⟨ht', hlo', hhi', hpr', _, _, _⟩
      rcases rprGraph_correct ht' hlo' hhi' with ⟨_, _, hc0', hc1'⟩
      rcases rprGraph_step_counts ht hlo hhi hb with ⟨_, _, hmix, hij, _⟩
      set k := chooseInterval t₀
      set t' := nextTarget k t₀
      set G' := rprGraph t'
      have hih : G'.numMixers ≤ (precision t') ^ 2 + 10 * precision t' :=
        ih (precision t') (by omega) ht' hlo' hhi' rfl
      have hcmix := (converter_spec k hc0' hc1').2.2
      have hlem1 := lemma_rpr_two_mul_numSinks_le ht' hlo' hhi'
      rw [MixingGraph.numSinks_eq_numSources] at hlem1
      change 2 * G'.numSources ≤ precision t' + 6 at hlem1
      have hsub : precision t' + 2 = precision t₀ := by omega
      have hmix_step : (converter k (G'.inputConfig.count 0) (G'.inputConfig.count 1)).numMixers ≤
          2 * precision t₀ + 19 := by
        change G'.inputConfig.count 0 + G'.inputConfig.count 1 = G'.numSources at hij
        omega
      rw [hmix]
      have hih_q : (G'.numMixers : ℤ) ≤ ((precision t' : ℤ)) ^ 2 + 10 * (precision t' : ℤ) := by
        exact_mod_cast hih
      have hstep_q :
          ((converter k (G'.inputConfig.count 0) (G'.inputConfig.count 1)).numMixers : ℤ) ≤
            2 * (precision t₀ : ℤ) + 19 := by exact_mod_cast hmix_step
      have hsub_z : (precision t' : ℤ) + 2 = (precision t₀ : ℤ) := by exact_mod_cast hsub
      have hd4_z : (4 : ℤ) ≤ (precision t₀ : ℤ) := by exact_mod_cast hd4
      have hgoal_z :
          ((G'.numMixers +
            (converter k (G'.inputConfig.count 0) (G'.inputConfig.count 1)).numMixers : ℕ) : ℤ) ≤
          ((precision t₀ : ℤ)) ^ 2 + 10 * (precision t₀ : ℤ) := by
        push_cast
        nlinarith
      rw [← hd]
      exact_mod_cast hgoal_z

/-- Quadratic vertex-count bound for RPR (`|G₀| = O(d₀²)`, Section 5):
for every dyadic `t₀ ∈ [1/4, 3/4]`, `(rprGraph t₀).numVertices ≤ 18 * (precision t₀) ^ 2`. -/
theorem rprGraph_numVertices_le {t₀ : ℚ} (ht : IsDyadic t₀) (hlo : 1 / 4 ≤ t₀) (hhi : t₀ ≤ 3 / 4) :
    (rprGraph t₀).numVertices ≤ 18 * (precision t₀) ^ 2 := by
  have hd1 : 1 ≤ precision t₀ := one_le_precision ht (by linarith) (by linarith)
  have hsrc := lemma_rpr_two_mul_numSinks_le ht hlo hhi
  rw [MixingGraph.numSinks_eq_numSources] at hsrc
  have hmix := rprGraph_numMixers_le ht hlo hhi
  rw [MixingGraph.numVertices_eq]
  nlinarith

/-- Quadratic vertex-count bound for Algorithm `RPR-IS` (`|G| = O(d²)`, Section 5):
for every dyadic target concentration `t ∈ (0, 1)`,
`(rprisGraph t).numVertices ≤ 23 * (precision t) ^ 2`. -/
theorem rprisGraph_numVertices_le {t : ℚ} (ht : IsDyadic t) (h0 : 0 < t) (h1 : t < 1) :
    (rprisGraph t).numVertices ≤ 23 * (precision t) ^ 2 := by
  have hle34 : ∀ {s : ℚ}, IsDyadic s → 0 < s → s ≤ 3 / 4 →
      (rprisGraph s).numVertices ≤ 23 * (precision s) ^ 2 := by
    intro s hs hs0 hs34
    have hd1 : 1 ≤ precision s := one_le_precision hs hs0 (by linarith)
    by_cases hlt : s < 1 / 4
    · have heq := rprisGraph_of_lt_quarter hlt
      dsimp only at heq
      rcases leadingBits_of_lt_quarter hs hs0 hlt with ⟨hγ2, hlo1, hhi1⟩
      have hγlt : leadingBits s < precision s := leadingBits_lt_precision hs hs0 (by linarith)
      set γ := leadingBits s
      set σ := if (3 / 8 : ℚ) < (2 : ℚ) ^ (γ - 1) * s then 1 else 0
      set k := γ - σ
      set t₀ := (2 : ℚ) ^ k * s
      have hk1 : 1 ≤ k := by simp only [k, σ]; split_ifs <;> omega
      have hk_lt : k < precision s := by omega
      have ht₀_bounds : 1 / 4 ≤ t₀ ∧ t₀ ≤ 3 / 4 := by
        simp only [t₀, k, σ]
        split_ifs with h38
        · exact ⟨by linarith, by linarith⟩
        · push Not at h38
          have hpow : (2 : ℚ) ^ γ = 2 * (2 : ℚ) ^ (γ - 1) := by
            have : γ = (γ - 1) + 1 := by omega
            conv_lhs => rw [this, pow_succ]
            ring
          rw [Nat.sub_zero, hpow, mul_assoc]
          exact ⟨by linarith, by linarith⟩
      rcases precision_two_pow_mul hs hs0 (by linarith) hk_lt with ⟨ht₀_dy, ht₀_prec⟩
      rcases rprGraph_correct ht₀_dy ht₀_bounds.1 ht₀_bounds.2 with ⟨hbin0, _, _, hc1⟩
      have hlem1 := lemma_rpr_two_mul_numSinks_le ht₀_dy ht₀_bounds.1 ht₀_bounds.2
      rw [MixingGraph.numSinks_eq_numSources, ht₀_prec] at hlem1
      have hmix0 := rprGraph_numMixers_le ht₀_dy ht₀_bounds.1 ht₀_bounds.2
      rw [ht₀_prec] at hmix0
      set G₀ := rprGraph t₀
      set i := G₀.inputConfig.count 0
      set j := G₀.inputConfig.count 1
      have hij : i + j = G₀.numSources := MixingGraph.count_zero_add_count_one_eq_numSources hbin0
      rcases initialShiftConverter_spec hk1 hc1 (i := i) with ⟨hconv0, _, hsrc0, hmixC⟩
      have hle : (G₀.relabel 0 (1 / (2 : ℚ) ^ k)).inputConfig ≤
          (initialShiftConverter k i j).outputConfig := by
        rw [inputConfig_relabel_of_binary hbin0, zero_add]
        exact hconv0.output_le
      have hsrcG : (rprisGraph s).numSources = (initialShiftConverter k i j).numSources := by
        rw [heq, MixingGraph.numSources_couple_of_le hle]
      have hmixG : (rprisGraph s).numMixers =
          G₀.numMixers + (initialShiftConverter k i j).numMixers := by
        rw [heq, MixingGraph.numMixers_couple, MixingGraph.numMixers_relabel, add_comm]
      have hd0_le : precision s - k ≤ precision s := Nat.sub_le _ _
      have hd0_sq : (precision s - k) ^ 2 ≤ (precision s) ^ 2 := Nat.pow_le_pow_left hd0_le 2
      rw [MixingGraph.numVertices_eq, hsrcG, hmixG]
      nlinarith
    · rw [rprisGraph_of_mid (not_lt.mp hlt) hs34]
      have h := rprGraph_numVertices_le hs (not_lt.mp hlt) hs34
      nlinarith
  by_cases hle : t ≤ 3 / 4
  · exact hle34 ht h0 hle
  · rw [rprisGraph_of_gt_three_fourths (not_le.mp hle), MixingGraph.numVertices_complement]
    have hcomp := hle34 (isDyadic_one.sub ht) (by linarith) (by linarith)
    rwa [precision_one_sub ht h0 h1] at hcomp

/-! ### Linear Running Time `O(|G|)` in `Cslib.Algorithms.Lean.TimeM` (Section 5) -/

private def rprMFuel : ℕ → ℚ → Cslib.Algorithms.Lean.TimeM ℕ MixingGraph
  | 0, t => do
    let B := baseGraph t
    Cslib.Algorithms.Lean.TimeM.tick B.numVertices
    pure B
  | fuel + 1, t =>
    if t = 1 / 2 ∨ t = 1 / 4 ∨ t = 3 / 4 ∨ t = 3 / 8 ∨ t = 5 / 8 ∨ t = 5 / 16 ∨ t = 11 / 16 then do
      let B := baseGraph t
      Cslib.Algorithms.Lean.TimeM.tick B.numVertices
      pure B
    else do
      let k := chooseInterval t
      let t' := nextTarget k t
      let G' ← rprMFuel fuel t'
      let i := G'.inputConfig.count 0
      let j := G'.inputConfig.count 1
      let C := converter k i j
      Cslib.Algorithms.Lean.TimeM.tick (C.numVertices + (i + j))
      pure (MixingGraph.couple (G'.relabel (intervalLeft k) (1 / 4)) C)

/-- `TimeM`-instrumented RPR procedure charging exact vertex-assembly plus port-coupling work
(`(converter k i j).numVertices + (i + j)` per recursive step with lazy affine relabeling). -/
def rprM (t : ℚ) : Cslib.Algorithms.Lean.TimeM ℕ MixingGraph :=
  rprMFuel (precision t) t

private def rprisLeThreeFourthsM (t : ℚ) : Cslib.Algorithms.Lean.TimeM ℕ MixingGraph :=
  if t < 1 / 4 then do
    let γ := leadingBits t
    let σ := if (3 / 8 : ℚ) < (2 : ℚ) ^ (γ - 1) * t then 1 else 0
    let k := γ - σ
    let t₀ := (2 : ℚ) ^ k * t
    let G₀ ← rprM t₀
    let i := G₀.inputConfig.count 0
    let j := G₀.inputConfig.count 1
    let C₀ := initialShiftConverter k i j
    Cslib.Algorithms.Lean.TimeM.tick (C₀.numVertices + (i + j))
    pure (MixingGraph.couple (G₀.relabel 0 (1 / (2 : ℚ) ^ k)) C₀)
  else
    rprM t

/-- `TimeM`-instrumented Algorithm `RPR-IS` returning `rprisGraph t` in `O(|G|)` time
(Section 5, lines 1308–1348). -/
def rprisM (t : ℚ) : Cslib.Algorithms.Lean.TimeM ℕ MixingGraph :=
  if t ≤ 3 / 4 then
    rprisLeThreeFourthsM t
  else do
    let G ← rprisLeThreeFourthsM (1 - t)
    Cslib.Algorithms.Lean.TimeM.tick G.numVertices
    pure G.complement

private theorem rprMFuel_spec {fuel : ℕ} {t : ℚ} (ht : IsDyadic t) (hlo : 1 / 4 ≤ t)
    (hhi : t ≤ 3 / 4) (hf : precision t ≤ fuel) :
    (rprMFuel fuel t).ret = rprGraph t ∧
      (rprMFuel fuel t).time ≤ 7 * (rprGraph t).numMixers := by
  induction hd : precision t using Nat.strong_induction_on generalizing t fuel with
  | _ d ih =>
    by_cases hb : IsBaseTarget t
    · have hbase_eq : rprGraph t = baseGraph t := rprGraph_base hb
      rcases baseGraph_spec hb with ⟨hbinB, hprodB, hsrcB, _⟩
      have hm1 : 1 ≤ (baseGraph t).numMixers :=
        one_le_numMixers_of_produces_interior hbinB hprodB (by linarith) (by linarith)
      have hvertB : (baseGraph t).numVertices ≤ 7 * (baseGraph t).numMixers := by
        rw [MixingGraph.numVertices_eq]; omega
      cases fuel with
      | zero =>
        simp only [rprMFuel, Cslib.Algorithms.Lean.TimeM.ret_bind,
          Cslib.Algorithms.Lean.TimeM.ret_pure, Cslib.Algorithms.Lean.TimeM.time_bind,
          Cslib.Algorithms.Lean.TimeM.time_tick, Cslib.Algorithms.Lean.TimeM.time_pure, add_zero]
        exact ⟨hbase_eq.symm, by rw [hbase_eq]; exact hvertB⟩
      | succ f =>
        have hb' : t = 1 / 2 ∨ t = 1 / 4 ∨ t = 3 / 4 ∨ t = 3 / 8 ∨ t = 5 / 8 ∨
            t = 5 / 16 ∨ t = 11 / 16 := (isBaseTarget_iff t).mp hb
        unfold rprMFuel
        rw [ite_eq_left_of_eq_true _ _ (eq_true hb')]
        simp only [Cslib.Algorithms.Lean.TimeM.ret_bind, Cslib.Algorithms.Lean.TimeM.ret_pure,
          Cslib.Algorithms.Lean.TimeM.time_bind, Cslib.Algorithms.Lean.TimeM.time_tick,
          Cslib.Algorithms.Lean.TimeM.time_pure, add_zero]
        exact ⟨hbase_eq.symm, by rw [hbase_eq]; exact hvertB⟩
    · have hd4 : 4 ≤ precision t := four_le_precision_of_not_base ht hlo hhi hb
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
      have hnb' : ¬(t = 1 / 2 ∨ t = 1 / 4 ∨ t = 3 / 4 ∨ t = 3 / 8 ∨ t = 5 / 8 ∨
          t = 5 / 16 ∨ t = 11 / 16) := fun h => hb ((isBaseTarget_iff t).mpr h)
      unfold rprMFuel
      rw [ite_eq_right_of_eq_false _ _ (eq_false hnb')]
      rcases rprStep_target_props ht hlo hhi hb with ⟨ht', hlo', hhi', hpr', _, _, _⟩
      set k := chooseInterval t
      set t' := nextTarget k t
      rcases ih (precision t') (by omega) (fuel := f) ht' hlo' hhi' (by omega) rfl with
        ⟨hret', htime'⟩
      rcases rprGraph_correct ht' hlo' hhi' with ⟨_, _, hc0', hc1'⟩
      rcases rprGraph_step_counts ht hlo hhi hb with ⟨_, _, hmix, _, _⟩
      have hstep := rprGraph_step ht hlo hhi hb
      dsimp only at hstep
      set G' := rprGraph t'
      set i := G'.inputConfig.count 0
      set j := G'.inputConfig.count 1
      set C := converter k i j
      rcases converter_spec k hc0' hc1' with ⟨hconv, hint, _⟩
      have hC_src : C.numSources ≤ 2 * C.numMixers :=
        numSources_le_two_mul_numMixers_of_interior hconv.hasBinaryInputs hint
      have hij_le : i + j ≤ C.numSources := hconv.le_numSources
      have htick_le : C.numVertices + (i + j) ≤ 7 * C.numMixers := by
        rw [MixingGraph.numVertices_eq]; omega
      simp only [Cslib.Algorithms.Lean.TimeM.ret_bind, Cslib.Algorithms.Lean.TimeM.ret_pure,
        Cslib.Algorithms.Lean.TimeM.time_bind, Cslib.Algorithms.Lean.TimeM.time_tick,
        Cslib.Algorithms.Lean.TimeM.time_pure, add_zero]
      rw [hret']
      refine ⟨hstep.symm, ?_⟩
      change (rprMFuel f t').time + (C.numVertices + (i + j)) ≤ 7 * (rprGraph t).numMixers
      rw [hmix]
      omega

/-- Running-time specification of `rprM`: returns `rprGraph t₀` in time
`≤ 7 * (rprGraph t₀).numMixers ≤ 7 * (rprGraph t₀).numVertices` (`O(|G₀|)`). -/
theorem rprM_spec {t₀ : ℚ} (ht : IsDyadic t₀) (hlo : 1 / 4 ≤ t₀) (hhi : t₀ ≤ 3 / 4) :
    (rprM t₀).ret = rprGraph t₀ ∧
      (rprM t₀).time ≤ 7 * (rprGraph t₀).numMixers ∧
      (rprM t₀).time ≤ 7 * (rprGraph t₀).numVertices := by
  unfold rprM
  rcases rprMFuel_spec ht hlo hhi le_rfl with ⟨hret, htime⟩
  refine ⟨hret, htime, ?_⟩
  rw [MixingGraph.numVertices_eq]
  omega

private theorem rprisLeThreeFourthsM_spec {t : ℚ} (ht : IsDyadic t) (h0 : 0 < t)
    (hhi : t ≤ 3 / 4) :
    (rprisLeThreeFourthsM t).ret = rprisGraph t ∧
      (rprisLeThreeFourthsM t).time ≤ 7 * (rprisGraph t).numVertices := by
  unfold rprisLeThreeFourthsM
  by_cases hlt : t < 1 / 4
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]
    dsimp only
    have heq := rprisGraph_of_lt_quarter hlt
    dsimp only at heq
    rcases leadingBits_of_lt_quarter ht h0 hlt with ⟨hγ2, hlo1, hhi1⟩
    have hγlt : leadingBits t < precision t := leadingBits_lt_precision ht h0 (by linarith)
    set γ := leadingBits t
    set σ := if (3 / 8 : ℚ) < (2 : ℚ) ^ (γ - 1) * t then 1 else 0
    set k := γ - σ
    set t₀ := (2 : ℚ) ^ k * t
    have hk1 : 1 ≤ k := by simp only [k, σ]; split_ifs <;> omega
    have hk_lt : k < precision t := by omega
    have ht₀_bounds : 1 / 4 ≤ t₀ ∧ t₀ ≤ 3 / 4 := by
      simp only [t₀, k, σ]
      split_ifs with h38
      · exact ⟨by linarith, by linarith⟩
      · push Not at h38
        have hpow : (2 : ℚ) ^ γ = 2 * (2 : ℚ) ^ (γ - 1) := by
          have : γ = (γ - 1) + 1 := by omega
          conv_lhs => rw [this, pow_succ]
          ring
        rw [Nat.sub_zero, hpow, mul_assoc]
        exact ⟨by linarith, by linarith⟩
    rcases precision_two_pow_mul ht h0 (by linarith) hk_lt with ⟨ht₀_dy, _⟩
    rcases rprM_spec ht₀_dy ht₀_bounds.1 ht₀_bounds.2 with ⟨hret0, htime0, _⟩
    rcases rprGraph_correct ht₀_dy ht₀_bounds.1 ht₀_bounds.2 with ⟨hbin0, _, _, hc1⟩
    set G₀ := rprGraph t₀
    set i := G₀.inputConfig.count 0
    set j := G₀.inputConfig.count 1
    set C₀ := initialShiftConverter k i j
    rcases initialShiftConverter_spec hk1 hc1 (i := i) with ⟨hconv0, _, _, _⟩
    have hle : (G₀.relabel 0 (1 / (2 : ℚ) ^ k)).inputConfig ≤ C₀.outputConfig := by
      rw [inputConfig_relabel_of_binary hbin0, zero_add]
      exact hconv0.output_le
    have hsrcG : (rprisGraph t).numSources = C₀.numSources := by
      rw [heq, MixingGraph.numSources_couple_of_le hle]
    have hmixG : (rprisGraph t).numMixers = G₀.numMixers + C₀.numMixers := by
      rw [heq, MixingGraph.numMixers_couple, MixingGraph.numMixers_relabel, add_comm]
    have hij_le : i + j ≤ C₀.numSources := hconv0.le_numSources
    simp only [Cslib.Algorithms.Lean.TimeM.ret_bind, Cslib.Algorithms.Lean.TimeM.ret_pure,
      Cslib.Algorithms.Lean.TimeM.time_bind, Cslib.Algorithms.Lean.TimeM.time_tick,
      Cslib.Algorithms.Lean.TimeM.time_pure, add_zero]
    rw [hret0]
    refine ⟨heq.symm, ?_⟩
    change (rprM t₀).time + (C₀.numVertices + (i + j)) ≤ 7 * (rprisGraph t).numVertices
    change (rprM t₀).time ≤ 7 * G₀.numMixers at htime0
    rw [MixingGraph.numVertices_eq, MixingGraph.numVertices_eq, hsrcG, hmixG]
    omega
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hlt), rprisGraph_of_mid (not_lt.mp hlt) hhi]
    rcases rprM_spec ht (not_lt.mp hlt) hhi with ⟨hret, _, htime⟩
    exact ⟨hret, htime⟩

/-- **Linear running-time bound (`O(|G|)`, Section 5)** in `Cslib.Algorithms.Lean.TimeM`:
for every dyadic target concentration `t ∈ (0, 1)`, `rprisM t` returns the exact mixing graph
`rprisGraph t` in at most `8 * (rprisGraph t).numVertices` time steps. -/
theorem rprisM_spec {t : ℚ} (ht : IsDyadic t) (h0 : 0 < t) (h1 : t < 1) :
    (rprisM t).ret = rprisGraph t ∧
      (rprisM t).time ≤ 8 * (rprisGraph t).numVertices := by
  unfold rprisM
  by_cases hle : t ≤ 3 / 4
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hle)]
    rcases rprisLeThreeFourthsM_spec ht h0 hle with ⟨hret, htime⟩
    exact ⟨hret, by omega⟩
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hle)]
    have hcomp_dy : IsDyadic (1 - t) := isDyadic_one.sub ht
    rcases rprisLeThreeFourthsM_spec hcomp_dy (by linarith) (by linarith) with ⟨hret, htime⟩
    have heq := rprisGraph_of_gt_three_fourths (not_le.mp hle)
    simp only [Cslib.Algorithms.Lean.TimeM.ret_bind, Cslib.Algorithms.Lean.TimeM.ret_pure,
      Cslib.Algorithms.Lean.TimeM.time_bind, Cslib.Algorithms.Lean.TimeM.time_tick,
      Cslib.Algorithms.Lean.TimeM.time_pure, add_zero]
    rw [hret]
    refine ⟨heq.symm, ?_⟩
    rw [heq, MixingGraph.numVertices_complement]
    omega

/-! ### Concrete Non-Degenerate Joint-Hypothesis Witnesses -/

/-- Non-degenerate joint-hypothesis witness on the Section 1 paper example `t = 11 / 256`
(`precision = 8`, `γ = 4`): exercises Theorem 1, `O(d²)`, `O(|G|)`, `MinMix`, and the
`γ + 1` optimal lower bound simultaneously. -/
theorem witness_eleven_over_256 :
    IsDyadic (11 / 256) ∧ (0 : ℚ) < 11 / 256 ∧ (11 / 256 : ℚ) < 1 ∧
      (rprisGraph (11 / 256)).HasBinaryInputs ∧
      (rprisGraph (11 / 256)).Produces (11 / 256) ∧
      ((rprisGraph (11 / 256)).waste : ℚ) ≤ 8 ∧
      5 ≤ (rprisGraph (11 / 256)).waste ∧
      (rprisGraph (11 / 256)).numVertices ≤ 23 * 64 ∧
      (rprisM (11 / 256)).time ≤ 8 * (rprisGraph (11 / 256)).numVertices ∧
      (minMixGraph (11 / 256)).waste = 8 := by
  have hdy : IsDyadic (11 / 256) :=
    (precision_eq_of_odd_div_two_pow (a := 11) (d := 8) ⟨5, by norm_num⟩ (by norm_num)).1
  have h0 : (0 : ℚ) < 11 / 256 := by norm_num
  have h1 : (11 / 256 : ℚ) < 1 := by norm_num
  rcases leadingBits_example_eleven_over_256 with ⟨hp, hγ⟩
  rcases theorem_waste_bound hdy h0 h1 with ⟨hbin, hprod, hw⟩
  have hlb := (MixingGraph.optimal_waste_lower_bound hbin hdy h0 h1 hprod).2
  have hsize := rprisGraph_numVertices_le hdy h0 h1
  have htime := (rprisM_spec hdy h0 h1).2
  have hmm := (minMixGraph_spec hdy h0 h1).2.2.2
  rw [hp, hγ] at hw
  rw [hγ] at hlb
  rw [hp] at hsize hmm
  refine ⟨hdy, h0, h1, hbin, hprod, ?_, ?_, ?_, htime, hmm⟩
  · norm_num at hw; exact_mod_cast hw
  · omega
  · norm_num at hsize; exact hsize

/-- Non-degenerate joint-hypothesis witness on `t = 17 / 64 ∈ (1/4, 5/16)` (`precision = 6`),
exercising Lemma 1, Claim 1, and `rprTrace_at_most_one_waste_two` on a non-base RPR target. -/
theorem witness_rpr_seventeen_over_64 :
    IsDyadic (17 / 64) ∧ (1 / 4 : ℚ) ≤ 17 / 64 ∧ (17 / 64 : ℚ) ≤ 3 / 4 ∧
      (rprGraph (17 / 64)).HasBinaryInputs ∧ (rprGraph (17 / 64)).Produces (17 / 64) ∧
      ((rprGraph (17 / 64)).numSinks : ℚ) ≤ 6 ∧
      (.s1, 6, 1) ∉ rprTrace (17 / 64) ∧ (.s1, 3, 2) ∉ rprTrace (17 / 64) := by
  have hdy_p := precision_eq_of_odd_div_two_pow (c := 17 / 64) (a := 17) (d := 6)
    ⟨8, by norm_num⟩ (by norm_num)
  have hdy : IsDyadic (17 / 64) := hdy_p.1
  have hp : precision (17 / 64) = 6 := hdy_p.2
  have hlo : (1 / 4 : ℚ) ≤ 17 / 64 := by norm_num
  have hhi : (17 / 64 : ℚ) ≤ 3 / 4 := by norm_num
  rcases rprGraph_correct hdy hlo hhi with ⟨hbin, hprod, _, _⟩
  have hlem := lemma_rpr_numSinks_le hdy hlo hhi
  rcases claim_unused_converters hdy hlo hhi with ⟨h61, h32, _, _, _⟩
  rw [hp] at hlem
  refine ⟨hdy, hlo, hhi, hbin, hprod, ?_, h61, h32⟩
  norm_num at hlem
  exact_mod_cast hlem

/-- Non-degenerate joint-hypothesis witness on the Section 1 paper example `t = 15 / 16`
(`t > 3/4`, `precision = 4`, `γ = 3`), exercising complement symmetry in Theorem 1. -/
theorem witness_fifteen_over_16 :
    IsDyadic (15 / 16) ∧ (0 : ℚ) < 15 / 16 ∧ (15 / 16 : ℚ) < 1 ∧
      (rprisGraph (15 / 16)).HasBinaryInputs ∧ (rprisGraph (15 / 16)).Produces (15 / 16) ∧
      ((rprisGraph (15 / 16)).waste : ℚ) ≤ 11 / 2 := by
  have hdy : IsDyadic (15 / 16) :=
    (precision_eq_of_odd_div_two_pow (c := 15 / 16) (a := 15) (d := 4)
      ⟨7, by norm_num⟩ (by norm_num)).1
  have h0 : (0 : ℚ) < 15 / 16 := by norm_num
  have h1 : (15 / 16 : ℚ) < 1 := by norm_num
  rcases leadingBits_example_fifteen_over_16 with ⟨hp, hγ⟩
  rcases theorem_waste_bound hdy h0 h1 with ⟨hbin, hprod, hw⟩
  rw [hp, hγ] at hw
  refine ⟨hdy, h0, h1, hbin, hprod, ?_⟩
  norm_num at hw
  exact hw

/-- Non-degenerate witness for Observation 1 (`observation_one`) at `(i, j) = (7, 5)`. -/
theorem witness_observation_one :
    1 ≤ (7 : ℕ) ∧ 1 ≤ (5 : ℕ) ∧ ((7, 5) : ℕ × ℕ) ∉ initJ1 ∧ ((7, 5) : ℕ × ℕ) ≠ (6, 1) ∧
      ∃ (i' j' φ ψ : ℕ),
        (i', j') ∈ initJ1 ∧ (i', j') ≠ (1, 1) ∧ (i', j') ≠ (1, 3) ∧ (i', j') ≠ (3, 2) ∧
        (7 : ℤ) = (i' : ℤ) - φ + 3 * ψ ∧ (5 : ℤ) = (j' : ℤ) + 3 * φ - ψ := by
  have hnot : ((7, 5) : ℕ × ℕ) ∉ initJ1 := by rw [mem_initJ1_iff]; decide
  exact ⟨by decide, by decide, hnot, by decide,
    observation_one (by decide) (by decide) hnot (by decide)⟩

end Papers.arxiv_1908_09618
