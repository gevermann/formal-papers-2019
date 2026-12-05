module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan V. Latkin, "The complexity of the
   first-order theory of pure equality", arXiv:1907.04521, https://arxiv.org/abs/1907.04521,
   DOI: https://doi.org/10.32523/2077-9879-2022-13-1-44-68. Original paper copyright (c) 2019
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1907_04521.MonoclonalLUBP
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.LinearPrimitives
import Mathlib.Data.Set.Finite.List
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# The Generalized Fischer–Rabin Theorem (`arXiv:1907.04521`, Section 2.2)

This module formalizes Subsection 2.2 of `arXiv:1907.04521` (*"The generalization"*,
`main.tex:334-459`):

* **Proposition 1 (, `main.tex:352-378`)**: `proposition_1_part1` and
  `proposition_1_part2` via monoclonal padding and universal multi-tape simulation.
* **Corollary 1 (, `main.tex:451-459`)**: `corollary_1_repaired`,
  `not_mem_P_of_fischerRabin`, `nonvacuity_fischer_rabin`, and the `(δ = 0, a = 1)` boundary
  counterexample `corollary_1_boundary_counterexample`.
-/

public section

open Turing Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime Cslib.Complexity

namespace Papers.arxiv_1907_04521

/-! ## Section 2.2: Proposition 1 & Corollary 1 -/
theorem fischerRabinCase_pos {α : Type} {encL : α ↪ List Bool} {L : Set α} {F : ℕ → ℕ}
    {S : Universal.Desc → List Bool → α} {c : FischerRabinCase}
    (hFR : FischerRabinHyp encL L F S c) {δ : ℝ} (hδ : 0 < δ) :
    0 < c.D1 δ ∧ 0 < c.s1 δ := by
  cases c with
  | caseA D b s =>
    have h := hFR.lengthBound
    simp only [FischerRabinCase.D1_caseA, FischerRabinCase.s1_caseA]
    exact ⟨h.1, by linarith [h.2.2.1]⟩
  | caseB D =>
    have h := hFR.lengthBound
    simp only [FischerRabinCase.D1_caseB, FischerRabinCase.s1_caseB]
    exact ⟨by linarith [h.1], by norm_num⟩

/-- **Proposition 1, Part (1) (, `main.tex:370-374, 380-382`)**: for every `δ > 0`
and every program `P : Universal.Desc`, there exists `t₀` such that for all `X` with `|X| > t₀`,
`|X| ≤ |encL(S(P, X))| ≤ D₁ · |X|^{s₁}`. -/
theorem proposition_1_part1 {α : Type} {encL : α ↪ List Bool} {L : Set α} {F : ℕ → ℕ}
    {S : Universal.Desc → List Bool → α} {c : FischerRabinCase}
    (hFR : FischerRabinHyp encL L F S c) {δ : ℝ} (hδ : 0 < δ) (P : Universal.Desc) :
    ∃ t₀ : ℝ, 0 ≤ t₀ ∧ ∀ X : List Bool, t₀ < (X.length : ℝ) →
      (X.length : ℝ) ≤ ((encL (S P X)).length : ℝ) ∧
        ((encL (S P X)).length : ℝ) ≤ c.D1 δ * (X.length : ℝ) ^ c.s1 δ := by
  cases c with
  | caseA D b s =>
    obtain ⟨hD, hb, hs, N₀, hN₀⟩ := hFR.lengthBound
    let t₀ : ℝ := max (N₀ : ℝ) (((Universal.eDesc P).length : ℝ) ^ (b / δ) + 1)
    have ht₀ : 0 ≤ t₀ := le_trans (by positivity) (le_max_left _ _)
    refine ⟨t₀, ht₀, fun X hX ↦ ?_⟩
    have hXN₀ : N₀ ≤ X.length := by
      have : (N₀ : ℝ) < (X.length : ℝ) := lt_of_le_of_lt (le_max_left _ _) hX
      exact_mod_cast this.le
    obtain ⟨hLow, hUp⟩ := hN₀ P X hXN₀
    have hXpos : (0 : ℝ) < (X.length : ℝ) := by
      have : ((Universal.eDesc P).length : ℝ) ^ (b / δ) + 1 < (X.length : ℝ) :=
        lt_of_le_of_lt (le_max_right _ _) hX
      have hnn : 0 ≤ ((Universal.eDesc P).length : ℝ) ^ (b / δ) := by positivity
      linarith
    have hPbLe : ((Universal.eDesc P).length : ℝ) ^ b ≤ (X.length : ℝ) ^ δ := by
      by_cases hP0 : (Universal.eDesc P).length = 0
      · rw [hP0, Nat.cast_zero, Real.zero_rpow hb.ne']
        positivity
      · have hPpos : (0 : ℝ) < ((Universal.eDesc P).length : ℝ) := by
          exact_mod_cast Nat.pos_of_ne_zero hP0
        have hltX : ((Universal.eDesc P).length : ℝ) ^ (b / δ) ≤ (X.length : ℝ) := by
          have := lt_of_le_of_lt (le_max_right _ _) hX
          linarith
        calc
          ((Universal.eDesc P).length : ℝ) ^ b
              = (((Universal.eDesc P).length : ℝ) ^ (b / δ)) ^ δ := by
                rw [← Real.rpow_mul hPpos.le, div_mul_cancel₀ b hδ.ne']
          _ ≤ (X.length : ℝ) ^ δ := Real.rpow_le_rpow (by positivity) hltX hδ.le
    refine ⟨hLow, ?_⟩
    simp only [FischerRabinCase.D1_caseA, FischerRabinCase.s1_caseA]
    calc
      ((encL (S P X)).length : ℝ)
          ≤ D * ((Universal.eDesc P).length : ℝ) ^ b * (X.length : ℝ) ^ s := hUp
      _ ≤ D * (X.length : ℝ) ^ δ * (X.length : ℝ) ^ s := by gcongr
      _ = D * ((X.length : ℝ) ^ s * (X.length : ℝ) ^ δ) := by ring
      _ = D * (X.length : ℝ) ^ (s + δ) := by rw [← Real.rpow_add hXpos s δ]
  | caseB D =>
    obtain ⟨hD, N₀, hN₀⟩ := hFR.lengthBound
    let t₀ : ℝ := max (N₀ : ℝ) ((D / δ) * ((Universal.eDesc P).length : ℝ) + 1)
    have ht₀ : 0 ≤ t₀ := le_trans (by positivity) (le_max_left _ _)
    refine ⟨t₀, ht₀, fun X hX ↦ ?_⟩
    have hXN₀ : N₀ ≤ X.length := by
      have : (N₀ : ℝ) < (X.length : ℝ) := lt_of_le_of_lt (le_max_left _ _) hX
      exact_mod_cast this.le
    obtain ⟨hLow, hUp⟩ := hN₀ P X hXN₀
    have hDP : D * ((Universal.eDesc P).length : ℝ) ≤ δ * (X.length : ℝ) := by
      have h1 : (D / δ) * ((Universal.eDesc P).length : ℝ) < (X.length : ℝ) := by
        have := lt_of_le_of_lt (le_max_right _ _) hX
        linarith
      have h2 := mul_lt_mul_of_pos_left h1 hδ
      have h3 : δ * ((D / δ) * ((Universal.eDesc P).length : ℝ)) =
          D * ((Universal.eDesc P).length : ℝ) := by field_simp
      linarith
    refine ⟨hLow, ?_⟩
    simp only [FischerRabinCase.D1_caseB, FischerRabinCase.s1_caseB]
    rw [Real.rpow_one]
    linarith

private def freshInaccState (d : Universal.Desc) : ℕ :=
  d.q₀ + 1 + (d.table.map fun e ↦ e.1.state + e.2.state.getD 0 + 1).sum

private def padEntry (q : ℕ) : Universal.Key × Universal.Act :=
  (⟨q, none, []⟩, ⟨0, [], none, none⟩)

/-- Pad `d : Universal.Desc` with `p` identical explicitly non-executable transitions. -/
private def padClone (d : Universal.Desc) (p : ℕ) : Universal.Desc :=
  { d with table := d.table ++ List.replicate p (padEntry (freshInaccState d)) }

private theorem freshInaccState_not_targeted (d : Universal.Desc) :
    freshInaccState d ≠ d.q₀ ∧ ∀ e ∈ d.table, e.2.state ≠ some (freshInaccState d) := by
  refine ⟨?_, fun e he hst ↦ ?_⟩
  · unfold freshInaccState; omega
  · have hle : e.1.state + e.2.state.getD 0 + 1 ≤
        (d.table.map fun x ↦ x.1.state + x.2.state.getD 0 + 1).sum :=
      List.le_sum_of_mem (List.mem_map_of_mem he)
    have hval : e.2.state.getD 0 = freshInaccState d := by simp [hst]
    unfold freshInaccState at hval
    omega

private theorem pruneNonExecutableStep_padClone (d : Universal.Desc) (p : ℕ) :
    pruneNonExecutableStep (padClone d p) = pruneNonExecutableStep d := by
  obtain ⟨hneQ0, hnotTgt⟩ := freshInaccState_not_targeted d
  have hequiv (e : Universal.Key × Universal.Act) :
      IsExplicitlyNonExecutable (padClone d p) e ↔ IsExplicitlyNonExecutable d e := by
    simp only [isExplicitlyNonExecutable_iff, isInaccessibleState_iff, padClone, List.mem_append,
      List.mem_replicate]
    refine and_congr_right fun _ ↦ ⟨fun hall x hx ↦ hall x (Or.inl hx), fun hall x hx ↦ ?_⟩
    rcases hx with hx | ⟨_, rfl⟩
    · exact hall x hx
    · simp [padEntry]
  have hpadInacc : IsExplicitlyNonExecutable (padClone d p) (padEntry (freshInaccState d)) := by
    rw [hequiv]
    exact ⟨hneQ0, hnotTgt⟩
  have hleft :
      (d.table.filter fun e ↦ !decide (IsExplicitlyNonExecutable (padClone d p) e)) =
        d.table.filter fun e ↦ !decide (IsExplicitlyNonExecutable d e) :=
    List.filter_congr fun e _ ↦ by simp [hequiv e]
  have hdec :
      (!decide (IsExplicitlyNonExecutable (padClone d p) (padEntry (freshInaccState d)))) =
        false := by
    simp [hpadInacc]
  have htblEq : (pruneNonExecutableStep (padClone d p)).table =
      (pruneNonExecutableStep d).table := by
    rw [pruneNonExecutableStep_table, pruneNonExecutableStep_table]
    change (d.table ++ List.replicate p (padEntry (freshInaccState d))).filter _ = _
    rw [List.filter_append, List.filter_replicate, hleft, hdec]
    simp
  cases hp1 : pruneNonExecutableStep (padClone d p) with
  | mk t1 q1 tb1 =>
    cases hp2 : pruneNonExecutableStep d with
    | mk t2 q2 tb2 =>
      have ht1 : t1 = d.tapes := by
        have h := pruneNonExecutableStep_tapes (padClone d p)
        rw [hp1] at h
        exact h
      have hq1 : q1 = d.q₀ := by
        have h := pruneNonExecutableStep_q₀ (padClone d p)
        rw [hp1] at h
        exact h
      have ht2 : t2 = d.tapes := by
        have h := pruneNonExecutableStep_tapes d
        rw [hp2] at h
        exact h
      have hq2 : q2 = d.q₀ := by
        have h := pruneNonExecutableStep_q₀ d
        rw [hp2] at h
        exact h
      rw [hp1, hp2] at htblEq
      simp_all

private theorem pruneNonExecutableStep_irreducibleClone (d : Universal.Desc) :
    pruneNonExecutableStep (irreducibleClone d) = irreducibleClone d := by
  rw [irreducibleClone_eq_iterate]
  have hiter : ∀ (fuel : ℕ) (x : Universal.Desc), x.table.length ≤ fuel →
      pruneNonExecutableStep (pruneNonExecutableStep^[fuel] x) =
        pruneNonExecutableStep^[fuel] x := by
    intro fuel
    induction fuel with
    | zero =>
      rintro ⟨tapes, q₀, table⟩ hx
      have hnil : table = [] := List.eq_nil_of_length_eq_zero (by simpa using hx)
      simp [pruneNonExecutableStep_mk, hnil]
    | succ fuel ih =>
      intro x hx
      rw [Function.iterate_succ_apply]
      by_cases hlt : (pruneNonExecutableStep x).table.length < x.table.length
      · exact ih (pruneNonExecutableStep x) (by omega)
      · have h0 := pruneNonExecutableStep_eq_self_of_not_lt hlt
        rw [h0, iterate_eq_self_of_fixed h0, h0]
  exact hiter d.table.length d le_rfl

private theorem areMonoclonal_padClone (d : Universal.Desc) (p : ℕ) :
    AreMonoclonal (padClone d p) d := by
  rw [areMonoclonal_iff, irreducibleClone_eq_iterate, irreducibleClone_eq_iterate]
  cases p with
  | zero => simp [padClone]
  | succ p =>
    have hlen : (padClone d (p + 1)).table.length = d.table.length + p + 1 := by
      simp [padClone]; omega
    rw [hlen, show d.table.length + p + 1 = (d.table.length + p) + 1 from rfl,
      Function.iterate_succ_apply, pruneNonExecutableStep_padClone]
    have hstab : ∀ k : ℕ, d.table.length ≤ k →
        pruneNonExecutableStep^[k] d = pruneNonExecutableStep^[d.table.length] d := by
      intro k hk
      rw [← irreducibleClone_eq_iterate]
      have hfix := pruneNonExecutableStep_irreducibleClone d
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
      rw [Nat.add_comm, Function.iterate_add_apply, ← irreducibleClone_eq_iterate,
        iterate_eq_self_of_fixed hfix m]
    have h1 : pruneNonExecutableStep^[d.table.length + p] (pruneNonExecutableStep d) =
        pruneNonExecutableStep^[d.table.length + p + 1] d := by
      rw [← Function.iterate_succ_apply]
    rw [h1]
    exact hstab (d.table.length + p + 1) (by omega)

private theorem length_eDesc_padClone (d : Universal.Desc) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ p : ℕ,
      (Universal.eDesc (padClone d p)).length = (Universal.eDesc d).length + p * K := by
  let entry := padEntry (freshInaccState d)
  let eE := encPair Universal.eKey Universal.eAct
  let K := (frame (eE entry)).length
  have hK : 1 ≤ K := by
    dsimp only [K]
    rw [length_frame]
    omega
  refine ⟨K, hK, fun p ↦ ?_⟩
  have hrep : ∀ m : ℕ, (encList eE (List.replicate m entry)).length =
      m * (frame (eE entry)).length := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.replicate_succ, encList_cons, List.length_append, ih, Nat.succ_mul, Nat.add_comm]
  simp only [padClone, Universal.eDesc_apply, Universal.eDescFields, length_encPair,
    encList_append, List.length_append]
  dsimp only [eE, entry] at hrep
  rw [hrep]
  dsimp only [K, eE, entry]
  ring

private theorem polyTime_exists_computableInO {α β : Type} {encIn : α ↪ List Bool}
    {encOut : β ↪ List Bool} {f : α → β} (h : ComputableInPolyTime f encIn encOut) :
    ∃ T : α → ℕ, PolyBounded (fun a ↦ (encIn a).length) T ∧ ComputableInO f encIn encOut T T := by
  obtain ⟨t, s, ht, hs, hts⟩ := h
  let B (a : α) : ℕ := t (encIn a).length + s (encIn a).length
  have hB : PolyBounded (fun a ↦ (encIn a).length) B :=
    (PolyBounded.of_polynomiallyBounded _ ht).add (.of_polynomiallyBounded _ hs)
  refine ⟨B, hB, ComputableInO.of_bounds hts 1
    (fun a ↦ by dsimp only [B]; omega)
    (fun a ↦ by dsimp only [B]; omega)
    (fun a ↦ ?_)⟩
  have hlen := hts.length_le a
  dsimp only [B]
  omega

/-- Core diagonalization lemma underlying both Proposition 1(2) and Corollary 1: for every `δ > 0`,
`a > 1`, `c₁, c₂, t₁ : ℕ`, no finite-state deterministic multi-tape Turing machine recognizing `L`
halts within `c₁ · F ⌊(a · D₁)^{-ρ} · |encL Y|^ρ⌋₊ + c₂` steps on all `Y` with `|encL Y| > t₁`. -/
private theorem not_eventually_runsInLinearF_of_fischerRabin {α : Type} {encL : α ↪ List Bool}
    {L : Set α} {F : ℕ → ℕ} {S : Universal.Desc → List Bool → α} {c : FischerRabinCase}
    (hFR : FischerRabinHyp encL L F S c) {δ a : ℝ} (hδ : 0 < δ) (ha : 1 < a)
    {k : ℕ} {State : Type} [Finite State] (tm2 : MultiTapeTM k Bool State)
    (hrec : ∀ Y : α, tm2.Computes (encL Y) [indicator L Y]) (c₁ c₂ t₁ : ℕ) :
    let ρ := (c.s1 δ)⁻¹
    let D₂ := (a * c.D1 δ) ^ (-ρ)
    ¬(∀ Y : α, t₁ < (encL Y).length →
        tm2.RunsInTime (encL Y) (c₁ * F ⌊D₂ * ((encL Y).length : ℝ) ^ ρ⌋₊ + c₂)) := by
  classical
  intro ρ D₂ hFast
  obtain ⟨hD1pos, hs1pos⟩ := fischerRabinCase_pos hFR hδ
  have hρpos : 0 < ρ := inv_pos.mpr hs1pos
  have hD2pos : 0 < D₂ := Real.rpow_pos_of_pos (by positivity) (-ρ)
  let T₂ (Y : α) : ℕ := c₁ * F ⌊D₂ * ((encL Y).length : ℝ) ^ ρ⌋₊ + c₂
  -- Convert `tm2` into a global `ComputableInO` certificate for `indicator L`
  have hexBounds (Y : α) : ∃ tY : ℕ,
      tm2.ComputesInTimeAndSpace (encL Y) [indicator L Y] tY (k * tY + k) := by
    obtain ⟨tY, _, hc⟩ := (hrec Y).exists_computesInTimeAndSpace
    exact ⟨tY, hc.space_linear⟩
  let tY (Y : α) : ℕ := Classical.choose (hexBounds Y)
  have htY (Y : α) :
      tm2.ComputesInTimeAndSpace (encL Y) [indicator L Y] (tY Y) (k * tY Y + k) :=
    Classical.choose_spec (hexBounds Y)
  have hSmallFin : {Y : α | (encL Y).length ≤ t₁}.Finite :=
    (List.finite_length_le Bool t₁).preimage_embedding encL
  let T_small : ℕ := hSmallFin.toFinset.sup tY
  let T_all (Y : α) : ℕ := T₂ Y + T_small + 1
  have htm2All : ComputableInTimeAndSpace (indicator L) encL encBool
      T_all (fun Y ↦ k * T_all Y + k) := by
    refine ⟨k, State, inferInstance, tm2, fun Y ↦ ?_⟩
    by_cases hle : (encL Y).length ≤ t₁
    · have htLe : tY Y ≤ T_all Y := by
        have hsup : tY Y ≤ T_small :=
          Finset.le_sup (f := tY) (hSmallFin.mem_toFinset.mpr hle)
        dsimp only [T_all]
        omega
      have hhalt := runsInTime_iff_halted.mp (htY Y).2.1
      have hrun : tm2.RunsInTime (encL Y) (T_all Y) :=
        runsInTime_iff_halted.mpr (runFrom_eq_of_halt tm2 _ htLe hhalt ▸ hhalt)
      exact ComputesInTimeAndSpace.space_linear ⟨hrec Y, hrun, (htY Y).2.2⟩
    · have hgt : t₁ < (encL Y).length := by omega
      have hhalt := runsInTime_iff_halted.mp (hFast Y hgt)
      have htLe : T₂ Y ≤ T_all Y := by dsimp only [T_all]; omega
      have hrun : tm2.RunsInTime (encL Y) (T_all Y) :=
        runsInTime_iff_halted.mpr (runFrom_eq_of_halt tm2 _ htLe hhalt ▸ hhalt)
      exact ComputesInTimeAndSpace.space_linear ⟨hrec Y, hrun, (htY Y).2.2⟩
  have hL_inO : ComputableInO (indicator L) encL encBool T_all T_all :=
    ComputableInO.of_bounds htm2All (k + 2)
      (fun Y ↦ by dsimp only [T_all]; nlinarith)
      (fun Y ↦ by dsimp only [T_all]; nlinarith)
      (fun Y ↦ by
        have h1 : (encBool (indicator L Y)).length = 1 := by cases indicator L Y <;> rfl
        rw [h1]; dsimp only [T_all]; nlinarith)
  -- Polynomial-time preparation `prep X := S (irreducibleClone (decodeDesc X)) X`
  let prep (X : List Bool) : α := S (irreducibleClone (Universal.decodeDesc X)) X
  have hprepPoly : ComputableInPolyTime prep encBits encL := by
    have hd : ComputableInPolyTime
        (fun X : List Bool ↦ (irreducibleClone (Universal.decodeDesc X), X))
        encBits (encPair Universal.eDesc encBits) :=
      (lemma_1_i.comp Universal.computableInPolyTime_decodeDesc).prod id'
    exact hFR.polyConstruct.comp hd
  obtain ⟨T_p, hTp, hprepO⟩ := polyTime_exists_computableInO hprepPoly
  obtain ⟨c_p, d_p, hTp_le⟩ := hTp.exists_le
  have hnotPoly : ComputableInPolyTime (!·) encBool encBool := of_finite (!·)
  obtain ⟨T_n, hTn, hnotO⟩ := polyTime_exists_computableInO hnotPoly
  obtain ⟨c_n, d_n, hTn_le⟩ := hTn.exists_le
  have hdiagO : ComputableInO (fun X : List Bool ↦ !(indicator L (prep X))) encBits encBool
      (fun X ↦ T_p X + T_all (prep X) + T_n (indicator L (prep X)))
      (fun X ↦ T_p X + T_all (prep X) + T_n (indicator L (prep X))) := by
    simpa [Function.comp_def, Nat.add_assoc] using hnotO.comp (hL_inO.comp hprepO)
  obtain ⟨c_M, ⟨k_M, Q_M, hFinQ, tm_M, htm_M⟩, -⟩ := hdiagO
  let _ : Fintype Q_M := Fintype.ofFinite Q_M
  let eS : Q_M ↪ ℕ := (Fintype.equivFin Q_M).toEmbedding.trans Fin.valEmbedding
  let d_M : Universal.Desc := Universal.desc eS Universal.eBit tm_M
  let P_fixed : Universal.Desc := irreducibleClone d_M
  obtain ⟨t₀, ht₀0, hPart1⟩ := proposition_1_part1 hFR hδ P_fixed
  obtain ⟨K_pad, hK1, hPadLen⟩ := length_eDesc_padClone d_M
  let L₀ := (Universal.eDesc d_M).length
  let L_len (p : ℕ) : ℕ := L₀ + p * K_pad
  have hF'_lubp : IsLUBP (fun p ↦ F (L_len p)) := isLUBP_affine_comp hFR.lubp L₀ K_pad hK1
  obtain ⟨n₀_F, hFmono⟩ := hFR.lubp.1
  -- Contraction factor `d' := a ^ (-ρ) ∈ (0, 1)` and midpoint `d'' := (d' + 1) / 2 ∈ (d', 1)`
  let d' : ℝ := a ^ (-ρ)
  have hd'0 : 0 < d' := Real.rpow_pos_of_pos (by linarith) (-ρ)
  have hd'1 : d' < 1 := by
    have : a ^ (-ρ) < a ^ (0 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt ha (neg_lt_zero.mpr hρpos)
    simpa using this
  let d'' : ℝ := (d' + 1) / 2
  have hd''0 : 0 < d'' := by dsimp only [d'']; linarith
  have hd''1 : d'' < 1 := by dsimp only [d'']; linarith
  -- Bound the step count of `tm_M` on `X := eDesc (padClone d_M p)`
  let C_sim := c_M * (c₁ + 1)
  let d_sim := d_p + 1
  let C_poly_X := c_M * (c_p + c₂ + T_small + c_n * 2 ^ d_n + 4) + 1
  let C_poly_p := C_poly_X * (L₀ + K_pad + 1) ^ d_sim
  -- Choose `P_min` large enough for all asymptotic thresholds
  let P_t0 : ℕ := Nat.ceil (max t₀ (t₁ : ℝ)) + 2
  let P_n0 : ℕ := Nat.ceil (((n₀_F + 1 : ℝ) / D₂) ^ (c.s1 δ)) + 2
  let P_gap : ℕ := Nat.ceil (((L₀ + K_pad + 2 : ℝ) / ((d'' - d') * (K_pad : ℝ)))) + 2
  let P_min : ℕ := max P_t0 (max P_n0 P_gap)
  obtain ⟨p, hpMin, hpBeat⟩ :=
    isLUBP_frequently_gt_mul_add_poly hF'_lubp hd''0 hd''1 C_sim C_poly_p d_sim P_min
  let P_hat := padClone d_M p
  let X := Universal.eDesc P_hat
  have hXlen : X.length = L_len p := hPadLen p
  have hp_t0 : P_t0 ≤ p := (le_max_left _ _).trans hpMin
  have hp_n0 : P_n0 ≤ p := ((le_max_left _ _).trans (le_max_right _ _)).trans hpMin
  have hp_gap : P_gap ≤ p := ((le_max_right _ _).trans (le_max_right _ _)).trans hpMin
  have hpLeX : p ≤ X.length := by
    rw [hXlen]
    have : p * 1 ≤ p * K_pad := Nat.mul_le_mul_left p hK1
    dsimp only [L_len]
    omega
  have hXt0 : t₀ < (X.length : ℝ) := by
    have h1 : t₀ ≤ max t₀ (t₁ : ℝ) := le_max_left _ _
    have h2 : max t₀ (t₁ : ℝ) ≤ (Nat.ceil (max t₀ (t₁ : ℝ)) : ℝ) := Nat.le_ceil _
    have h3 : (P_t0 : ℝ) ≤ (X.length : ℝ) := by exact_mod_cast hp_t0.trans hpLeX
    dsimp only [P_t0] at h3
    push_cast at h3
    linarith
  have hXt1 : t₁ < X.length := by
    have h1 : (t₁ : ℝ) ≤ max t₀ (t₁ : ℝ) := le_max_right _ _
    have h2 : max t₀ (t₁ : ℝ) ≤ (Nat.ceil (max t₀ (t₁ : ℝ)) : ℝ) := Nat.le_ceil _
    have h3 : (P_t0 : ℝ) ≤ (X.length : ℝ) := by exact_mod_cast hp_t0.trans hpLeX
    dsimp only [P_t0] at h3
    push_cast at h3
    have hltR : (t₁ : ℝ) < (X.length : ℝ) := by linarith
    exact_mod_cast hltR
  have hMonoPhat : AreMonoclonal P_hat d_M := areMonoclonal_padClone d_M p
  have hprepX : prep X = S P_fixed X := by
    dsimp only [prep, X, P_fixed]
    rw [Universal.decodeDesc_eDesc, hMonoPhat]
  obtain ⟨hLowS, hUpS⟩ := hPart1 X hXt0
  rw [← hprepX] at hLowS hUpS
  have hEncGtT1 : t₁ < (encL (prep X)).length := by
    have hleNat : X.length ≤ (encL (prep X)).length := by exact_mod_cast hLowS
    omega
  -- Bound `D₂ * |(encL (prep X)).length| ^ ρ ≤ d' * X.length`
  have hD2_upper :
      D₂ * ((encL (prep X)).length : ℝ) ^ ρ ≤ d' * (X.length : ℝ) := by
    have hXpos : (0 : ℝ) < (X.length : ℝ) := by exact_mod_cast (Nat.zero_le t₁).trans_lt hXt1
    have hrpowUp : ((encL (prep X)).length : ℝ) ^ ρ ≤ (c.D1 δ * (X.length : ℝ) ^ c.s1 δ) ^ ρ :=
      Real.rpow_le_rpow (by positivity) hUpS hρpos.le
    have hsimpRhs : (c.D1 δ * (X.length : ℝ) ^ c.s1 δ) ^ ρ =
        (c.D1 δ) ^ ρ * (X.length : ℝ) := by
      rw [Real.mul_rpow hD1pos.le (by positivity), ← Real.rpow_mul hXpos.le,
        mul_inv_cancel₀ hs1pos.ne', Real.rpow_one]
    have hD2prod : D₂ * (c.D1 δ) ^ ρ = d' := by
      dsimp only [D₂, d']
      rw [Real.mul_rpow (by linarith) hD1pos.le, mul_assoc, ← Real.rpow_add hD1pos,
        neg_add_cancel, Real.rpow_zero, mul_one]
    calc
      D₂ * ((encL (prep X)).length : ℝ) ^ ρ
          ≤ D₂ * ((c.D1 δ) ^ ρ * (X.length : ℝ)) := by
            rw [← hsimpRhs]; exact mul_le_mul_of_nonneg_left hrpowUp hD2pos.le
      _ = (D₂ * (c.D1 δ) ^ ρ) * (X.length : ℝ) := by ring
      _ = d' * (X.length : ℝ) := by rw [hD2prod]
  -- Lower bound `n₀_F ≤ ⌊D₂ * |(encL (prep X)).length| ^ ρ⌋₊`
  have hn0_floor : n₀_F ≤ ⌊D₂ * ((encL (prep X)).length : ℝ) ^ ρ⌋₊ := by
    have hXge : (((n₀_F + 1 : ℝ) / D₂) ^ c.s1 δ) ≤ (X.length : ℝ) := by
      have h1 := Nat.le_ceil (((n₀_F + 1 : ℝ) / D₂) ^ c.s1 δ)
      have h2 : (P_n0 : ℝ) ≤ (X.length : ℝ) := by exact_mod_cast hp_n0.trans hpLeX
      dsimp only [P_n0] at h2
      push_cast at h2
      linarith
    have hXrpow : (n₀_F + 1 : ℝ) / D₂ ≤ (X.length : ℝ) ^ ρ := by
      have hbase0 : 0 ≤ (n₀_F + 1 : ℝ) / D₂ := by positivity
      calc
        (n₀_F + 1 : ℝ) / D₂
            = (((n₀_F + 1 : ℝ) / D₂) ^ c.s1 δ) ^ ρ := by
              rw [← Real.rpow_mul hbase0, mul_inv_cancel₀ hs1pos.ne', Real.rpow_one]
        _ ≤ (X.length : ℝ) ^ ρ := Real.rpow_le_rpow (by positivity) hXge hρpos.le
    have hEncRpow : (X.length : ℝ) ^ ρ ≤ ((encL (prep X)).length : ℝ) ^ ρ :=
      Real.rpow_le_rpow (by positivity) hLowS hρpos.le
    have hprodGe : (n₀_F : ℝ) ≤ D₂ * ((encL (prep X)).length : ℝ) ^ ρ := by
      have h1 : n₀_F + 1 ≤ D₂ * (X.length : ℝ) ^ ρ := by
        have := (div_le_iff₀ hD2pos).mp hXrpow
        linarith
      have h2 := mul_le_mul_of_nonneg_left hEncRpow hD2pos.le
      linarith
    exact Nat.le_floor hprodGe
  -- Upper bound `⌊d' * X.length⌋₊ ≤ L_len ⌊d'' * p⌋₊`
  have hfloor_le_Llen : ⌊d' * (X.length : ℝ)⌋₊ ≤ L_len ⌊d'' * (p : ℝ)⌋₊ := by
    have hgapPos : 0 < (d'' - d') * (K_pad : ℝ) := by
      have : 0 < d'' - d' := by dsimp only [d'']; linarith
      positivity
    have hpGeGap : (L₀ + K_pad + 2 : ℝ) / ((d'' - d') * (K_pad : ℝ)) ≤ (p : ℝ) := by
      have h1 := Nat.le_ceil ((L₀ + K_pad + 2 : ℝ) / ((d'' - d') * (K_pad : ℝ)))
      have h2 : (P_gap : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_gap
      dsimp only [P_gap] at h2
      push_cast at h2
      linarith
    have hmulGap : (L₀ : ℝ) + (K_pad : ℝ) + 2 ≤ (p : ℝ) * ((d'' - d') * (K_pad : ℝ)) :=
      (div_le_iff₀ hgapPos).mp hpGeGap
    have hfloorGt : d'' * (p : ℝ) - 1 < (⌊d'' * (p : ℝ)⌋₊ : ℝ) :=
      Nat.sub_one_lt_floor (d'' * (p : ℝ))
    have hKpos : (0 : ℝ) < (K_pad : ℝ) := by exact_mod_cast hK1
    have hRealLe : d' * (X.length : ℝ) ≤ (L_len ⌊d'' * (p : ℝ)⌋₊ : ℝ) := by
      rw [hXlen]
      dsimp only [L_len]
      push_cast
      have hd'le1 : d' * (L₀ : ℝ) ≤ (L₀ : ℝ) :=
        mul_le_of_le_one_left (Nat.cast_nonneg L₀) hd'1.le
      have hmulFl := mul_lt_mul_of_pos_right hfloorGt hKpos
      have hexp1 : (p : ℝ) * ((d'' - d') * (K_pad : ℝ)) =
          d'' * (p : ℝ) * (K_pad : ℝ) - d' * (p : ℝ) * (K_pad : ℝ) := by ring
      have hexp2 : (d'' * (p : ℝ) - 1) * (K_pad : ℝ) =
          d'' * (p : ℝ) * (K_pad : ℝ) - (K_pad : ℝ) := by ring
      have hexp3 : d' * ((L₀ : ℝ) + (p : ℝ) * (K_pad : ℝ)) =
          d' * (L₀ : ℝ) + d' * (p : ℝ) * (K_pad : ℝ) := by ring
      linarith only [hmulGap, hmulFl, hd'le1, hKpos, hexp1, hexp2, hexp3]
    exact Nat.floor_le_of_le hRealLe
  -- Combine monotonicity of `F` to get `F ⌊D₂ * |encL(prep X)|^ρ⌋₊ ≤ F (L_len ⌊d'' * p⌋₊)`
  have hF_eval_le :
      F ⌊D₂ * ((encL (prep X)).length : ℝ) ^ ρ⌋₊ ≤ F (L_len ⌊d'' * (p : ℝ)⌋₊) := by
    have hfl1 : ⌊D₂ * ((encL (prep X)).length : ℝ) ^ ρ⌋₊ ≤ ⌊d' * (X.length : ℝ)⌋₊ :=
      Nat.floor_mono hD2_upper
    exact hFmono _ _ hn0_floor (hfl1.trans hfloor_le_Llen)
  -- Estimate total runtime of `tm_M` on `X`
  let t_run := c_M * (T_p X + T_all (prep X) + T_n (indicator L (prep X)) + 1)
  have htmRun : tm_M.ComputesInTimeAndSpace X [!(indicator L (prep X))] t_run _ := htm_M X
  have ht_run_lt : t_run < F X.length := by
    have hTpX : T_p X ≤ c_p * (X.length + 1) ^ d_sim :=
      (hTp_le X).trans (Nat.mul_le_mul_left c_p
        (Nat.pow_le_pow_right (Nat.succ_pos _) (by dsimp only [d_sim]; omega)))
    have h1_le : 1 ≤ (X.length + 1) ^ d_sim :=
      Nat.one_le_pow d_sim (X.length + 1) (Nat.succ_pos _)
    have hTnX : T_n (indicator L (prep X)) ≤ (c_n * 2 ^ d_n) * (X.length + 1) ^ d_sim := by
      have h1 : (encBool (indicator L (prep X))).length = 1 := by
        cases indicator L (prep X) <;> rfl
      have htn0 : T_n (indicator L (prep X)) ≤ c_n * 2 ^ d_n := by
        simpa [h1] using hTn_le (indicator L (prep X))
      exact htn0.trans (Nat.le_mul_of_pos_right _ h1_le)
    have hconst_le : c₂ + T_small + 2 ≤ (c₂ + T_small + 4) * (X.length + 1) ^ d_sim :=
      (Nat.le_add_right _ 2).trans (Nat.le_mul_of_pos_right _ h1_le)
    have hinner_le :
        T_p X + T_all (prep X) + T_n (indicator L (prep X)) + 1 ≤
          (c₁ + 1) * F ⌊D₂ * ((encL (prep X)).length : ℝ) ^ ρ⌋₊ +
            (c_p + c₂ + T_small + c_n * 2 ^ d_n + 4) * (X.length + 1) ^ d_sim := by
      dsimp only [T_all, T₂]
      calc
        T_p X + (c₁ * F ⌊D₂ * ((encL (prep X)).length : ℝ) ^ ρ⌋₊ + c₂ + T_small + 1) +
            T_n (indicator L (prep X)) + 1
            = c₁ * F ⌊D₂ * ((encL (prep X)).length : ℝ) ^ ρ⌋₊ + T_p X +
                (c₂ + T_small + 2) + T_n (indicator L (prep X)) := by ring
        _ ≤ (c₁ + 1) * F ⌊D₂ * ((encL (prep X)).length : ℝ) ^ ρ⌋₊ +
              c_p * (X.length + 1) ^ d_sim +
              (c₂ + T_small + 4) * (X.length + 1) ^ d_sim +
              (c_n * 2 ^ d_n) * (X.length + 1) ^ d_sim := by
              have hF1 : c₁ * F ⌊D₂ * ((encL (prep X)).length : ℝ) ^ ρ⌋₊ ≤
                  (c₁ + 1) * F ⌊D₂ * ((encL (prep X)).length : ℝ) ^ ρ⌋₊ :=
                Nat.mul_le_mul_right _ (Nat.le_succ c₁)
              exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hF1 hTpX) hconst_le) hTnX
        _ = (c₁ + 1) * F ⌊D₂ * ((encL (prep X)).length : ℝ) ^ ρ⌋₊ +
              (c_p + c₂ + T_small + c_n * 2 ^ d_n + 4) * (X.length + 1) ^ d_sim := by ring
    have htrun_le1 : t_run ≤
        C_sim * F ⌊D₂ * ((encL (prep X)).length : ℝ) ^ ρ⌋₊ +
          C_poly_X * (X.length + 1) ^ d_sim := by
      dsimp only [t_run, C_sim, C_poly_X]
      calc
        c_M * (T_p X + T_all (prep X) + T_n (indicator L (prep X)) + 1)
            ≤ c_M * ((c₁ + 1) * F ⌊D₂ * ((encL (prep X)).length : ℝ) ^ ρ⌋₊ +
                (c_p + c₂ + T_small + c_n * 2 ^ d_n + 4) * (X.length + 1) ^ d_sim) :=
              Nat.mul_le_mul_left c_M hinner_le
        _ ≤ c_M * (c₁ + 1) * F ⌊D₂ * ((encL (prep X)).length : ℝ) ^ ρ⌋₊ +
              (c_M * (c_p + c₂ + T_small + c_n * 2 ^ d_n + 4) + 1) *
                (X.length + 1) ^ d_sim := by
              have hexp :
                  c_M * ((c₁ + 1) * F ⌊D₂ * ((encL (prep X)).length : ℝ) ^ ρ⌋₊ +
                    (c_p + c₂ + T_small + c_n * 2 ^ d_n + 4) * (X.length + 1) ^ d_sim) =
                  c_M * (c₁ + 1) * F ⌊D₂ * ((encL (prep X)).length : ℝ) ^ ρ⌋₊ +
                    (c_M * (c_p + c₂ + T_small + c_n * 2 ^ d_n + 4)) *
                      (X.length + 1) ^ d_sim := by ring
              rw [hexp]
              exact Nat.add_le_add_left
                (Nat.mul_le_mul_right _ (Nat.le_succ _)) _
    have hXp_pow : (X.length + 1) ^ d_sim ≤ (L₀ + K_pad + 1) ^ d_sim * (p + 1) ^ d_sim := by
      have hlin : X.length + 1 ≤ (L₀ + K_pad + 1) * (p + 1) := by
        rw [hXlen]; dsimp only [L_len]
        have hr : (L₀ + K_pad + 1) * (p + 1) = L₀ + p * K_pad + 1 + (L₀ * p + K_pad + p) := by ring
        omega
      exact (Nat.pow_le_pow_left hlin d_sim).trans_eq (Nat.mul_pow _ _ _)
    calc
      t_run ≤ C_sim * F ⌊D₂ * ((encL (prep X)).length : ℝ) ^ ρ⌋₊ +
                C_poly_X * (X.length + 1) ^ d_sim := htrun_le1
      _ ≤ C_sim * F (L_len ⌊d'' * (p : ℝ)⌋₊) + C_poly_p * (p + 1) ^ d_sim :=
            Nat.add_le_add (Nat.mul_le_mul_left C_sim hF_eval_le)
              (by simpa only [C_poly_p, Nat.mul_assoc] using Nat.mul_le_mul_left C_poly_X hXp_pow)
      _ < F (L_len p) := hpBeat
      _ = F X.length := by rw [hXlen]
  -- Extract diagonal contradiction at `F X.length` steps!
  have hhalt_trun : (tm_M.runFrom (tm_M.initCfg X) t_run).Halted :=
    runsInTime_iff_halted.mp htmRun.2.1
  obtain ⟨u_halt, hu_halt, hout_u⟩ := htmRun.1
  have heq_u : tm_M.runFrom (tm_M.initCfg X) u_halt =
      tm_M.runFrom (tm_M.initCfg X) (F X.length) := by
    rcases le_total u_halt t_run with hut | htu
    · exact (runFrom_eq_of_halt tm_M _ (hut.trans ht_run_lt.le) hu_halt).symm
    · have h1 := runFrom_eq_of_halt tm_M _ htu hhalt_trun
      have h2 := runFrom_eq_of_halt tm_M _ ht_run_lt.le hhalt_trun
      exact h1.trans h2.symm
  have hhalted_FX : (tm_M.runFrom (tm_M.initCfg X) (F X.length)).state = none :=
    runFrom_eq_of_halt tm_M _ ht_run_lt.le hhalt_trun ▸ hhalt_trun
  have houtput_FX : (tm_M.runFrom (tm_M.initCfg X) (F X.length)).output =
      [!(indicator L (prep X))] := heq_u ▸ hout_u
  have hsim_dM := Universal.simulate_desc eS Universal.eBit tm_M X (F X.length)
  have hacc_dM : descAcceptsWithin d_M X (F X.length) ↔ prep X ∉ L := by
    simp only [descAcceptsWithin_iff, Universal.universal, d_M, hsim_dM, hhalted_FX,
      Option.isNone_none, houtput_FX, List.map_cons, List.map_nil, List.cons.injEq, and_true,
      true_and]
    have hinj : ∀ b : Bool, Universal.eBit b = Universal.eBit true ↔ b = true := by
      intro b; cases b <;> decide
    rw [hinj, Bool.not_eq_true']
    by_cases hmem : prep X ∈ L <;> simp [indicator, hmem]
  have hmono_fixed : AreMonoclonal P_fixed d_M := by
    dsimp only [P_fixed]
    rw [areMonoclonal_iff, irreducibleClone_eq_iterate (irreducibleClone d_M)]
    exact iterate_eq_self_of_fixed (pruneNonExecutableStep_irreducibleClone d_M) _
  have hacc_S : prep X ∈ L ↔ descAcceptsWithin d_M X (F X.length) := by
    rw [hprepX, hFR.simulates P_fixed X, (lemma_1_iii hmono_fixed).2.2 X (F X.length)]
  tauto

/-- **Proposition 1, Part (2) (, `main.tex:375-378`)**: for every `δ > 0`, every
`a > 1`, and every deterministic multi-tape Turing machine `tm` recognizing `L`, there exist
infinitely many instances `Y : α` on which `tm` runs for more than
`F ⌊(a · D₁)^{-ρ} · |encL Y|^ρ⌋₊` steps (`ρ = s₁⁻¹`). -/
theorem proposition_1_part2 {α : Type} {encL : α ↪ List Bool} {L : Set α} {F : ℕ → ℕ}
    {S : Universal.Desc → List Bool → α} {c : FischerRabinCase}
    (hFR : FischerRabinHyp encL L F S c) {δ a : ℝ} (hδ : 0 < δ) (ha : 1 < a)
    {k : ℕ} {State : Type} [Finite State] (tm : MultiTapeTM k Bool State)
    (hrec : ∀ Y : α, tm.Computes (encL Y) [indicator L Y]) :
    let ρ := (c.s1 δ)⁻¹
    let D₂ := (a * c.D1 δ) ^ (-ρ)
    {Y : α | ¬tm.RunsInTime (encL Y) (F ⌊D₂ * ((encL Y).length : ℝ) ^ ρ⌋₊)}.Infinite := by
  classical
  intro ρ D₂
  by_contra hNotInf
  have hFin : {Y : α | ¬tm.RunsInTime (encL Y) (F ⌊D₂ * ((encL Y).length : ℝ) ^ ρ⌋₊)}.Finite :=
    Set.not_infinite.mp hNotInf
  let t₁ : ℕ := hFin.toFinset.sup fun Y ↦ (encL Y).length
  refine not_eventually_runsInLinearF_of_fischerRabin hFR hδ ha tm hrec 1 0 t₁ fun Y hgt ↦ ?_
  rw [Nat.one_mul, Nat.add_zero]
  by_contra hNotRun
  have hle : (encL Y).length ≤ t₁ :=
    Finset.le_sup (f := fun Z ↦ (encL Z).length) (hFin.mem_toFinset.mpr hNotRun)
  omega

/-- **Corollary 1 (repaired strict-parameter form, , `main.tex:451-459`)**: under
`FischerRabinHyp`, for every `δ > 0` and `a > 1`,
`L ∉ DTIME encL (fun n ↦ F ⌊(a · D₁)^{-s₁⁻¹} · n^{s₁⁻¹}⌋₊)`. -/
theorem corollary_1_repaired {α : Type} {encL : α ↪ List Bool} {L : Set α} {F : ℕ → ℕ}
    {S : Universal.Desc → List Bool → α} {c : FischerRabinCase}
    (hFR : FischerRabinHyp encL L F S c) {δ a : ℝ} (hδ : 0 < δ) (ha : 1 < a) :
    let ρ := (c.s1 δ)⁻¹
    let D₂ := (a * c.D1 δ) ^ (-ρ)
    L ∉ DTIME encL (fun n ↦ F ⌊D₂ * (n : ℝ) ^ ρ⌋₊) := by
  rintro ρ D₂ ⟨c₁, c₂, s_sp, hDec⟩
  obtain ⟨k, State, hFin, tm, htm⟩ := hDec
  exact not_eventually_runsInLinearF_of_fischerRabin hFR hδ ha tm
    (fun Y ↦ (htm Y).1) c₁ c₂ 0 fun Y _ ↦ (htm Y).2.1

/-- **Polynomial-time non-membership (`L ∉ P`) under `FischerRabinHyp`**: every language satisfying
the hypotheses of Proposition 1 lies outside deterministic polynomial time `P`. -/
theorem not_mem_P_of_fischerRabin {α : Type} {encL : α ↪ List Bool} {L : Set α} {F : ℕ → ℕ}
    {S : Universal.Desc → List Bool → α} {c : FischerRabinCase}
    (hFR : FischerRabinHyp encL L F S c) :
    L ∉ Cslib.Complexity.P encL := by
  intro hP
  obtain ⟨k, hk⟩ := mem_P_iff_exists_mem_DTIME.mp hP
  have hNotDT := corollary_1_repaired hFR (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2)
  apply hNotDT
  refine DTIME_mono_of_eventually_le ?_ hk
  obtain ⟨hD1pos, hs1pos⟩ := fischerRabinCase_pos hFR (by norm_num : (0 : ℝ) < 1)
  let ρ := (c.s1 1)⁻¹
  let D₂ := (2 * c.D1 1) ^ (-ρ)
  have hρpos : 0 < ρ := inv_pos.mpr hs1pos
  have hD2pos : 0 < D₂ := Real.rpow_pos_of_pos (by positivity) (-ρ)
  let M_deg : ℕ := Nat.ceil (c.s1 1) + 1
  let p_poly : Polynomial ℕ :=
    (Polynomial.X + 1) ^ (k * M_deg) * Polynomial.C ((Nat.ceil (1 / D₂) + 2) ^ (k * M_deg))
  obtain ⟨n₁, hn₁⟩ := hFR.lubp.2 p_poly
  let N_start : ℕ := Nat.ceil (((n₁ + 1 : ℝ) / D₂) ^ c.s1 1) + 2
  rw [Filter.eventually_atTop]
  refine ⟨N_start, fun n hn ↦ ?_⟩
  let m := ⌊D₂ * (n : ℝ) ^ ρ⌋₊
  have hmGe : n₁ ≤ m := by
    have hnGe : (((n₁ + 1 : ℝ) / D₂) ^ c.s1 1) ≤ (n : ℝ) := by
      have h1 := Nat.le_ceil (((n₁ + 1 : ℝ) / D₂) ^ c.s1 1)
      have h2 : (N_start : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      dsimp only [N_start] at h2
      push_cast at h2
      linarith
    have hrpow : (n₁ + 1 : ℝ) / D₂ ≤ (n : ℝ) ^ ρ := by
      have hb0 : 0 ≤ (n₁ + 1 : ℝ) / D₂ := by positivity
      calc
        (n₁ + 1 : ℝ) / D₂ = ((((n₁ + 1 : ℝ) / D₂) ^ c.s1 1)) ^ ρ := by
          rw [← Real.rpow_mul hb0, mul_inv_cancel₀ hs1pos.ne', Real.rpow_one]
        _ ≤ (n : ℝ) ^ ρ := Real.rpow_le_rpow (by positivity) hnGe hρpos.le
    have hprod : (n₁ : ℝ) ≤ D₂ * (n : ℝ) ^ ρ := by
      have := (div_le_iff₀ hD2pos).mp hrpow
      linarith
    exact Nat.le_floor hprod
  -- Also `n ≤ ((Nat.ceil (1 / D₂) + 2) * (m + 1)) ^ M_deg`
  have hnLeM : n ≤ ((Nat.ceil (1 / D₂) + 2) * (m + 1)) ^ M_deg := by
    let C_inv := Nat.ceil (1 / D₂) + 2
    have hltFloor : D₂ * (n : ℝ) ^ ρ < (m + 1 : ℝ) := by
      simpa [m] using Nat.lt_floor_add_one (D₂ * (n : ℝ) ^ ρ)
    have hnRho : (n : ℝ) ^ ρ ≤ (C_inv : ℝ) * (m + 1 : ℝ) := by
      have h1 : (n : ℝ) ^ ρ < (1 / D₂) * (m + 1 : ℝ) := by
        have := (lt_div_iff₀ hD2pos).mpr (by linarith : (n : ℝ) ^ ρ * D₂ < m + 1)
        linarith [show (n : ℝ) ^ ρ / D₂ = (1 / D₂) * (n : ℝ) ^ ρ by ring,
          show (m + 1 : ℝ) / D₂ = (1 / D₂) * (m + 1 : ℝ) by ring]
      have hceil : 1 / D₂ ≤ (C_inv : ℝ) :=
        (Nat.le_ceil _).trans (by dsimp only [C_inv]; push_cast; linarith)
      have hm1pos : 0 < (m + 1 : ℝ) := by positivity
      nlinarith
    have hnCast : (n : ℝ) ≤ ((C_inv * (m + 1) : ℕ) : ℝ) ^ M_deg := by
      have hnPos : (0 : ℝ) < (n : ℝ) := by
        have : 1 ≤ N_start := by dsimp only [N_start]; omega
        exact_mod_cast this.trans hn
      have hs1Le : c.s1 1 ≤ (M_deg : ℝ) :=
        (Nat.le_ceil _).trans (by dsimp only [M_deg]; push_cast; linarith)
      have hbase1 : (1 : ℝ) ≤ (C_inv : ℝ) * (m + 1 : ℝ) := by
        have hC1 : (1 : ℝ) ≤ (C_inv : ℝ) := by dsimp only [C_inv]; push_cast; linarith
        have hm1 : (1 : ℝ) ≤ (m + 1 : ℝ) := by exact_mod_cast Nat.succ_pos m
        nlinarith
      calc
        (n : ℝ) = ((n : ℝ) ^ ρ) ^ c.s1 1 := by
          rw [← Real.rpow_mul hnPos.le, inv_mul_cancel₀ hs1pos.ne', Real.rpow_one]
        _ ≤ ((C_inv : ℝ) * (m + 1 : ℝ)) ^ c.s1 1 :=
          Real.rpow_le_rpow (by positivity) hnRho hs1pos.le
        _ ≤ ((C_inv : ℝ) * (m + 1 : ℝ)) ^ (M_deg : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hbase1 hs1Le
        _ = ((C_inv * (m + 1) : ℕ) : ℝ) ^ M_deg := by
          rw [Real.rpow_natCast]; push_cast; rfl
    exact_mod_cast hnCast
  have hnkLe : n ^ k ≤ p_poly.eval m := by
    have h1 : n ^ k ≤ (((Nat.ceil (1 / D₂) + 2) * (m + 1)) ^ M_deg) ^ k :=
      Nat.pow_le_pow_left hnLeM k
    have h2 : (((Nat.ceil (1 / D₂) + 2) * (m + 1)) ^ M_deg) ^ k = p_poly.eval m := by
      simp only [p_poly, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_C, ← Nat.pow_mul,
        Nat.mul_comm M_deg k, Nat.mul_pow, Nat.mul_comm ((m + 1) ^ (k * M_deg))]
    exact h1.trans_eq h2
  exact hnkLe.trans (hn₁ m hmGe).le

/-! ## Non-vacuity witness & Corollary 1 boundary counterexample -/

/-- Canonical exponential-time bounded halting language witnessing joint satisfiability of
`FischerRabinHyp` in Case `(b)`. -/
@[expose]
def BoundedHaltingLang : Set (Universal.Desc × List Bool) :=
  {p | descAcceptsWithin p.1 p.2 (iteratedExp 0 p.2.length)}

/-- **Joint non-vacuity of `FischerRabinHyp`**: `BoundedHaltingLang` with `S P X = (P, X)` and
`F = iteratedExp 0 = (2 ^ ·)` satisfies `FischerRabinHyp` in `.caseB 3`. -/
theorem nonvacuity_fischer_rabin :
    FischerRabinHyp (encPair Universal.eDesc encBits) BoundedHaltingLang
      (iteratedExp 0) (fun P X ↦ (P, X)) (.caseB 3) := by
  refine ⟨iteratedExp_isLUBP 0, id', fun _ _ ↦ Iff.rfl, by norm_num, 1, fun P X hX ↦ ?_⟩
  have hlen : (encPair Universal.eDesc encBits (P, X)).length =
      2 * (Universal.eDesc P).length + 1 + X.length := by
    simp
  rw [hlen]
  refine ⟨by exact_mod_cast (by omega : X.length ≤ 2 * (Universal.eDesc P).length + 1 + X.length),
    ?_⟩
  have hNat : 2 * (Universal.eDesc P).length + 1 + X.length ≤
      3 * ((Universal.eDesc P).length + X.length) := by omega
  exact_mod_cast hNat

/-- Padded bounded-halting instance used to witness failure of literal Corollary 1
(, `main.tex:451-453`) at the `δ = 0, a = 1` boundary in Case `(a)`. -/
structure PaddedHaltingInst where
  /-- Simulated machine description `P`. -/
  desc : Universal.Desc
  /-- Simulated input bit-string `X`. -/
  inp : List Bool
  /-- Padding word of length `|eDesc P|^6 · |X|`. -/
  pad : List Bool

/-- Structure encoding of `PaddedHaltingInst`. -/
enc_structure encPaddedHaltingInst : PaddedHaltingInst where
  desc : Universal.eDesc, inp : encBits, pad : encBits

/-- Constructor `S_ce(P, X)` padding `(P, X)` by `|eDesc P|^6 · |X|` bits. -/
@[expose]
def buildPaddedHaltingInst (P : Universal.Desc) (X : List Bool) : PaddedHaltingInst :=
  ⟨P, X, List.replicate ((Universal.eDesc P).length ^ 6 * X.length) false⟩

/-- Language recognized in `DTIME(2^{n/8})` while satisfying `FischerRabinHyp` in `.caseA 8 6 1`. -/
@[expose]
def PaddedHaltingLang : Set PaddedHaltingInst :=
  {z | z.pad.length = (Universal.eDesc z.desc).length ^ 6 * z.inp.length ∧
    descAcceptsWithin z.desc z.inp (iteratedExp 0 z.inp.length)}

private theorem two_le_length_eDesc (d : Universal.Desc) : 2 ≤ (Universal.eDesc d).length := by
  simp only [Universal.eDesc_apply, Universal.eDescFields, length_encPair]
  omega

private theorem two_pow_bits_eq (m : ℕ) : (2 ^ m).bits = List.replicate m false ++ [true] := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hpos : 0 < 2 ^ m := by positivity
    have heq : 2 ^ (m + 1) = Nat.bit false (2 ^ m) := by
      rw [Nat.bit_false, Nat.pow_succ, Nat.mul_comm]
    rw [heq, Nat.bits_append_bit (2 ^ m) false (by omega), ih, List.replicate_succ,
      List.cons_append]

/-- Finite transducer testing exact equality with a fixed bit-word `target` in linear time. -/
private def eqConstWordT (target : List Bool) : Transducer Bool (Fin (target.length + 2)) where
  q₀ := ⟨0, by omega⟩
  step i b :=
    if h : i.val < target.length then
      if target[i.val] = b then (⟨i.val + 1, by omega⟩, [])
      else (⟨target.length + 1, by omega⟩, [])
    else (⟨target.length + 1, by omega⟩, [])
  final i := [decide (i.val = target.length)]
  length_step_le i b := by split_ifs <;> simp
  length_final_le _ := by simp

private theorem eqConstWordT_run_mismatch (target : List Bool) :
    ∀ xs : List Bool,
      (eqConstWordT target).run ⟨target.length + 1, by omega⟩ xs = [false]
  | [] => by simp [eqConstWordT, Transducer.run]
  | b :: xs => by
    have hnot : ¬(target.length + 1 < target.length) := by omega
    rw [Transducer.run_cons]
    simp only [eqConstWordT, hnot, ↓reduceDIte, List.nil_append]
    exact eqConstWordT_run_mismatch target xs

private theorem eqConstWordT_run_prefix (target : List Bool) :
    ∀ (xs : List Bool) (i : Fin (target.length + 2)), i.val ≤ target.length →
      (eqConstWordT target).run i xs = [decide (target.drop i.val = xs)]
  | [], i, hi => by
    simp only [Transducer.run, eqConstWordT]
    congr 1
    by_cases heq : i.val = target.length
    · simp [heq]
    · have hlt : i.val < target.length := by omega
      have hne : target.drop i.val ≠ [] := by
        rw [List.drop_eq_getElem_cons hlt]
        exact List.cons_ne_nil _ _
      simp [heq, hne]
  | b :: xs, i, hi => by
    rw [Transducer.run_cons]
    by_cases hlt : i.val < target.length
    · rw [List.drop_eq_getElem_cons hlt]
      by_cases hbit : target[i.val] = b
      · have hstep : (eqConstWordT target).step i b = (⟨i.val + 1, by omega⟩, []) := by
          simp [eqConstWordT, hlt, hbit]
        rw [hstep, List.nil_append,
          eqConstWordT_run_prefix target xs ⟨i.val + 1, by omega⟩ (by dsimp only; omega)]
        simp [hbit]
      · have hstep : (eqConstWordT target).step i b = (⟨target.length + 1, by omega⟩, []) := by
          simp [eqConstWordT, hlt, hbit]
        rw [hstep, List.nil_append, eqConstWordT_run_mismatch]
        simp only [List.cons.injEq, hbit, false_and, decide_false]
    · have heq : i.val = target.length := by omega
      have hstep : (eqConstWordT target).step i b = (⟨target.length + 1, by omega⟩, []) := by
        simp [eqConstWordT, hlt]
      rw [hstep, List.nil_append, eqConstWordT_run_mismatch, heq, List.drop_length]
      simp

private theorem eqConstWordT_run (target xs : List Bool) :
    (eqConstWordT target).run (eqConstWordT target).q₀ xs = encBool (decide (xs = target)) := by
  have h := eqConstWordT_run_prefix target xs ⟨0, by omega⟩ (Nat.zero_le _)
  simp only [List.drop_zero, eq_comm (a := target)] at h
  exact h

/-- **Boundary counterexample for Corollary 1 (, `main.tex:451-453`)**: in Case
`(a)` with `D = 8`, `b = 6`, `s = 1` (`ζ = s⁻¹ = 1`) and `F(m) = 2^m`, `PaddedHaltingLang`
satisfies all hypotheses of Proposition 1 (`FischerRabinHyp`), yet *does* belong to
`DTIME(F(D^{-ζ} · n^ζ)) = DTIME(n ↦ 2^{⌊8⁻¹ · n^1⌋₊})`. -/
theorem corollary_1_boundary_counterexample :
    FischerRabinHyp encPaddedHaltingInst PaddedHaltingLang (iteratedExp 0)
      buildPaddedHaltingInst (.caseA 8 6 1) ∧
    PaddedHaltingLang ∈
      DTIME encPaddedHaltingInst
        (fun n ↦ iteratedExp 0 ⌊(8 : ℝ) ^ (-(1 : ℝ)⁻¹) * (n : ℝ) ^ (1 : ℝ)⁻¹⌋₊) := by
  constructor
  · -- Part 1: `FischerRabinHyp` for `.caseA 8 6 1`
    have hpolyS : ComputableInPolyTime
        (fun p : Universal.Desc × List Bool ↦ buildPaddedHaltingInst p.1 p.2)
        (encPair Universal.eDesc encBits) encPaddedHaltingInst := by
      let eIn := encPair Universal.eDesc encBits
      have hd : ComputableInPolyTime Prod.fst eIn Universal.eDesc := fst _ _
      have hx : ComputableInPolyTime Prod.snd eIn encBits := snd _ _
      have hdBits : ComputableInPolyTime
          (fun p : Universal.Desc × List Bool ↦ Universal.eDesc p.1) eIn encBits :=
        (of_eq (encIn := Universal.eDesc) (encOut := encBits) fun _ ↦ rfl).comp hd
      have hdLen : ComputableInPolyTime
          (fun p : Universal.Desc × List Bool ↦ (Universal.eDesc p.1).length) eIn encUnary :=
        length_bits.comp hdBits
      have hxLen : ComputableInPolyTime
          (fun p : Universal.Desc × List Bool ↦ p.2.length) eIn encUnary :=
        length_bits.comp hx
      have hpadLen : ComputableInPolyTime
          (fun p : Universal.Desc × List Bool ↦
            (Universal.eDesc p.1).length * (Universal.eDesc p.1).length *
              (Universal.eDesc p.1).length * (Universal.eDesc p.1).length *
              (Universal.eDesc p.1).length * (Universal.eDesc p.1).length * p.2.length)
          eIn encUnary := by fun_prop
      have hpad : ComputableInPolyTime
          (fun p : Universal.Desc × List Bool ↦
            List.replicate ((Universal.eDesc p.1).length ^ 6 * p.2.length) false)
          eIn encBits :=
        ((bitsReplicate false).comp hpadLen).of_enc_eq fun p ↦ by
          congr 2; ring
      unfold buildPaddedHaltingInst
      fun_prop
    refine ⟨iteratedExp_isLUBP 0, hpolyS,
      fun P X ↦ by simp [PaddedHaltingLang, buildPaddedHaltingInst],
      by norm_num, by norm_num, by norm_num, 1, fun P X hX ↦ ?_⟩
    have hd2 := two_le_length_eDesc P
    have hd6 : 64 ≤ (Universal.eDesc P).length ^ 6 := by
      simpa using Nat.pow_le_pow_left hd2 6
    have hdLe6 : (Universal.eDesc P).length ≤ (Universal.eDesc P).length ^ 6 :=
      Nat.le_self_pow (by decide) _
    have hlen : (encPaddedHaltingInst (buildPaddedHaltingInst P X)).length =
        2 * (Universal.eDesc P).length + 2 * X.length +
          (Universal.eDesc P).length ^ 6 * X.length + 2 := by
      simp only [buildPaddedHaltingInst, encPaddedHaltingInst_apply, encPaddedHaltingInstFields,
        length_encPair, encBits, Function.Embedding.refl_apply, List.length_replicate]
      ring
    rw [hlen]
    refine ⟨by exact_mod_cast (by omega : X.length ≤ _), ?_⟩
    rw [Real.rpow_one]
    have hNat : 2 * (Universal.eDesc P).length + 2 * X.length +
        (Universal.eDesc P).length ^ 6 * X.length + 2 ≤
        8 * (Universal.eDesc P).length ^ 6 * X.length := by nlinarith
    exact_mod_cast hNat
  · -- Part 2: `PaddedHaltingLang ∈ DTIME encPaddedHaltingInst (fun n ↦ 2 ^ (n / 8))`
    let eZ := encPaddedHaltingInst
    have hguardPoly : ComputableInPolyTime
        (fun z : PaddedHaltingInst ↦
          decide (z.pad.length = (Universal.eDesc z.desc).length ^ 6 * z.inp.length))
        eZ encBool := by
      have hd : ComputableInPolyTime PaddedHaltingInst.desc eZ Universal.eDesc := by fun_prop
      have hdBits : ComputableInPolyTime
          (fun z : PaddedHaltingInst ↦ Universal.eDesc z.desc) eZ encBits :=
        (of_eq (encIn := Universal.eDesc) (encOut := encBits) fun _ ↦ rfl).comp hd
      have hdLen : ComputableInPolyTime
          (fun z : PaddedHaltingInst ↦ (Universal.eDesc z.desc).length) eZ encUnary :=
        length_bits.comp hdBits
      have hx : ComputableInPolyTime PaddedHaltingInst.inp eZ encBits := by fun_prop
      have hxLen : ComputableInPolyTime
          (fun z : PaddedHaltingInst ↦ z.inp.length) eZ encUnary := length_bits.comp hx
      have hp : ComputableInPolyTime PaddedHaltingInst.pad eZ encBits := by fun_prop
      have hpLen : ComputableInPolyTime
          (fun z : PaddedHaltingInst ↦ z.pad.length) eZ encUnary := length_bits.comp hp
      have hrhs : ComputableInPolyTime
          (fun z : PaddedHaltingInst ↦
            (Universal.eDesc z.desc).length * (Universal.eDesc z.desc).length *
              (Universal.eDesc z.desc).length * (Universal.eDesc z.desc).length *
              (Universal.eDesc z.desc).length * (Universal.eDesc z.desc).length * z.inp.length)
          eZ encUnary := by fun_prop
      refine (hpLen.decide_eq' hrhs).of_enc_eq fun z ↦ ?_
      congr 2
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
    -- Polytime preparation `prepU z := (z.desc, z.inp.map eBit, 2 ^ z.inp.length)` in `eIn`
    let prepU (z : PaddedHaltingInst) : Universal.Desc × List ℕ × ℕ :=
      (z.desc, z.inp.map Universal.eBit, 2 ^ z.inp.length)
    have hprepUPoly : ComputableInPolyTime prepU eZ Universal.eIn := by
      have hd : ComputableInPolyTime PaddedHaltingInst.desc eZ Universal.eDesc := by fun_prop
      have hx : ComputableInPolyTime PaddedHaltingInst.inp eZ encBits := by fun_prop
      have hxMap : ComputableInPolyTime
          (fun z : PaddedHaltingInst ↦ z.inp.map Universal.eBit) eZ (encList encUnary) :=
        Universal.computableInPolyTime_map_eBit.comp hx
      have hxLen : ComputableInPolyTime
          (fun z : PaddedHaltingInst ↦ z.inp.length) eZ encUnary := length_bits.comp hx
      have hpow2 : ComputableInPolyTime
          (fun z : PaddedHaltingInst ↦ 2 ^ z.inp.length) eZ encNat :=
        (bitsAppend ((bitsReplicate false).comp hxLen) (const [true])).of_enc_eq fun z ↦ by
          simp [encNat_apply, two_pow_bits_eq, encBits]
      unfold prepU Universal.eIn
      fun_prop
    -- Linear-time output check `checkOut r := decide (r = ([eBit true], true))`
    let targetOut : List ℕ × Bool := ([Universal.eBit true], true)
    let checkOut (r : List ℕ × Bool) : Bool := decide (r = targetOut)
    have hcO : ComputableInO checkOut Universal.eOut encBool
        (fun r ↦ (Universal.eOut r).length) (fun r ↦ (Universal.eOut r).length) := by
      refine (ComputableInDegree.of_transducer (eqConstWordT (Universal.eOut targetOut))
        fun r ↦ ?_).inO_one
      rw [eqConstWordT_run]
      dsimp only [checkOut]
      congr 2
      exact propext Universal.eOut.injective.eq_iff.symm
    obtain ⟨Tg, hTg, hgO⟩ := polyTime_exists_computableInO hguardPoly
    obtain ⟨Tu, hTu, huO⟩ := polyTime_exists_computableInO hprepUPoly
    have hsimBranchO := hcO.comp_linear (Universal.computableInO_universal_polynomialBound.comp huO)
    have hfalseO : ComputableInO (fun _ : PaddedHaltingInst ↦ false) eZ encBool
        (fun z ↦ (eZ z).length) (fun z ↦ (eZ z).length) := ComputableInO.const false
    have hdecO := ComputableInO.ite hgO hsimBranchO hfalseO
    obtain ⟨cg, dg, hTg_le⟩ := hTg.exists_le
    obtain ⟨cu, du, hTu_le⟩ := hTu.exists_le
    obtain ⟨cIn, hIn_len⟩ := huO.length_le
    let deg_all := max dg (4 * du + 2) + 2
    obtain ⟨A_pow, _, hApow⟩ := pow_add_one_le_mul_two_pow deg_all
    let C_16 := A_pow * (32 : ℕ) ^ deg_all
    have hpow_le_2n16 (n : ℕ) : (n + 1) ^ deg_all ≤ C_16 * 2 ^ (n / 16) := by
      have hn : n + 1 ≤ 32 * (n / 16 + 1) := by omega
      calc
        (n + 1) ^ deg_all ≤ (32 * (n / 16 + 1)) ^ deg_all := Nat.pow_le_pow_left hn deg_all
        _ = 32 ^ deg_all * (n / 16 + 1) ^ deg_all := Nat.mul_pow _ _ _
        _ ≤ 32 ^ deg_all * (A_pow * 2 ^ (n / 16)) := Nat.mul_le_mul_left _ (hApow (n / 16))
        _ = C_16 * 2 ^ (n / 16) := by dsimp only [C_16]; ring
    let C_in := cIn * (cu + 1) + 1
    let C_coeff := cg + cu + 4 * C_in ^ 4 + 4
    let C_tot := C_coeff * C_16 + 4
    have hSetEq : PaddedHaltingLang = {z : PaddedHaltingInst |
        (if decide (z.pad.length = (Universal.eDesc z.desc).length ^ 6 * z.inp.length) then
          (checkOut ∘ Universal.universal ∘ prepU) z else false) = true} := by
      ext z
      by_cases hpad : z.pad.length = (Universal.eDesc z.desc).length ^ 6 * z.inp.length
      · simp only [PaddedHaltingLang, Set.mem_ofPred_eq, hpad, ↓reduceIte,
          Function.comp_apply, checkOut, targetOut, decide_eq_true_eq, Prod.ext_iff, prepU,
          descAcceptsWithin_iff, iteratedExp_zero, true_and, and_comm]
      · simp only [PaddedHaltingLang, Set.mem_ofPred_eq, hpad, decide_false, Bool.false_eq_true,
          ↓reduceIte, false_and]
    rw [hSetEq]
    refine DTIME_mono_of_le_mul_add (C := C_tot) (fun _ ↦ le_rfl)
      (setOf_mem_DTIME_of_computableInO
        (t := fun n ↦ C_tot * iteratedExp 0 ⌊(8 : ℝ) ^ (-(1 : ℝ)⁻¹) * (n : ℝ) ^ (1 : ℝ)⁻¹⌋₊ + C_tot)
        hdecO fun z ↦ ?_)
    set n := (eZ z).length
    have hfloorEq : ⌊(8 : ℝ) ^ (-(1 : ℝ)⁻¹) * (n : ℝ) ^ (1 : ℝ)⁻¹⌋₊ = n / 8 := by
      rw [inv_one, Real.rpow_one, show (8 : ℝ) ^ (-(1 : ℝ)) = (1 : ℝ) / 8 by norm_num]
      apply le_antisymm
      · refine Nat.lt_succ_iff.mp ?_
        rw [Nat.floor_lt (by positivity)]
        have hmod : n < (n / 8 + 1) * 8 := by omega
        have hR : (n : ℝ) < (((n / 8 + 1 : ℕ) : ℝ)) * 8 := by exact_mod_cast hmod
        push_cast at hR ⊢
        linarith
      · refine Nat.le_floor ?_
        have hge : 8 * (n / 8) ≤ n := Nat.mul_div_le n 8
        have hgeR : 8 * ((n / 8 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hge
        linarith
    rw [hfloorEq, iteratedExp_zero]
    have hTgZ : Tg z ≤ cg * (n + 1) ^ deg_all :=
      (hTg_le z).trans (Nat.mul_le_mul_left cg
        (Nat.pow_le_pow_right (Nat.succ_pos n) (by dsimp only [deg_all]; omega)))
    split_ifs with hcond
    · rw [decide_eq_true_eq] at hcond
      have hd6 : 64 ≤ (Universal.eDesc z.desc).length ^ 6 := by
        simpa using Nat.pow_le_pow_left (two_le_length_eDesc z.desc) 6
      have hpadLeN : z.pad.length ≤ n := by
        dsimp only [n, eZ]
        simp only [encPaddedHaltingInst_apply, encPaddedHaltingInstFields, length_encPair,
          encBits, Function.Embedding.refl_apply]
        omega
      have h64x : 64 * z.inp.length ≤ n := by
        calc
          64 * z.inp.length ≤ (Universal.eDesc z.desc).length ^ 6 * z.inp.length :=
            Nat.mul_le_mul_right _ hd6
          _ = z.pad.length := hcond.symm
          _ ≤ n := hpadLeN
      have hn8_ge : n / 16 + 2 * z.inp.length ≤ n / 8 := by omega
      have hTuZ : Tu z ≤ cu * (n + 1) ^ deg_all :=
        (hTu_le z).trans (Nat.mul_le_mul_left cu
          (Nat.pow_le_pow_right (Nat.succ_pos n) (by dsimp only [deg_all]; omega)))
      have hInLe : (Universal.eIn (prepU z)).length + 1 ≤ C_in * (n + 1) ^ du := by
        have h1 := hIn_len z
        have h2 := hTu_le z
        have h1' : 1 ≤ (n + 1) ^ du := Nat.one_le_pow du (n + 1) (Nat.succ_pos n)
        dsimp only [C_in]
        nlinarith
      have hIn4 : ((Universal.eIn (prepU z)).length + 1) ^ 4 ≤
          C_in ^ 4 * (n + 1) ^ deg_all := by
        calc
          ((Universal.eIn (prepU z)).length + 1) ^ 4
              ≤ (C_in * (n + 1) ^ du) ^ 4 := Nat.pow_le_pow_left hInLe 4
          _ = C_in ^ 4 * (n + 1) ^ (du * 4) := by rw [Nat.mul_pow, ← Nat.pow_mul]
          _ ≤ C_in ^ 4 * (n + 1) ^ deg_all :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos n)
                (by dsimp only [deg_all]; omega))
      have hclkSq : ((prepU z).2.2 + 1) ^ 2 ≤ 4 * 2 ^ (2 * z.inp.length) := by
        dsimp only [prepU]
        have h1 : 1 ≤ 2 ^ z.inp.length := Nat.one_le_two_pow
        have h2 : 2 ^ z.inp.length + 1 ≤ 2 * 2 ^ z.inp.length := by omega
        calc
          (2 ^ z.inp.length + 1) ^ 2 ≤ (2 * 2 ^ z.inp.length) ^ 2 := Nat.pow_le_pow_left h2 2
          _ = 4 * 2 ^ (2 * z.inp.length) := by
                rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm z.inp.length 2]
      have h1pow : 1 ≤ 2 ^ (2 * z.inp.length) := Nat.one_le_two_pow
      have hbranch :
          Tg z + (Tu z + ((Universal.eIn (prepU z)).length + 1) ^ 4 * ((prepU z).2.2 + 1) ^ 2) ≤
            C_coeff * (n + 1) ^ deg_all * 2 ^ (2 * z.inp.length) := by
        have hTgZ' : Tg z ≤ cg * (n + 1) ^ deg_all * 2 ^ (2 * z.inp.length) :=
          hTgZ.trans (Nat.le_mul_of_pos_right _ h1pow)
        have hTuZ' : Tu z ≤ cu * (n + 1) ^ deg_all * 2 ^ (2 * z.inp.length) :=
          hTuZ.trans (Nat.le_mul_of_pos_right _ h1pow)
        have hsimProd :
            ((Universal.eIn (prepU z)).length + 1) ^ 4 * ((prepU z).2.2 + 1) ^ 2 ≤
              4 * C_in ^ 4 * (n + 1) ^ deg_all * 2 ^ (2 * z.inp.length) := by
          calc
            ((Universal.eIn (prepU z)).length + 1) ^ 4 * ((prepU z).2.2 + 1) ^ 2
                ≤ (C_in ^ 4 * (n + 1) ^ deg_all) * (4 * 2 ^ (2 * z.inp.length)) :=
                  Nat.mul_le_mul hIn4 hclkSq
            _ = 4 * C_in ^ 4 * (n + 1) ^ deg_all * 2 ^ (2 * z.inp.length) := by ring
        calc
          Tg z + (Tu z + ((Universal.eIn (prepU z)).length + 1) ^ 4 * ((prepU z).2.2 + 1) ^ 2)
              ≤ cg * (n + 1) ^ deg_all * 2 ^ (2 * z.inp.length) +
                  (cu * (n + 1) ^ deg_all * 2 ^ (2 * z.inp.length) +
                    4 * C_in ^ 4 * (n + 1) ^ deg_all * 2 ^ (2 * z.inp.length)) :=
                Nat.add_le_add hTgZ' (Nat.add_le_add hTuZ' hsimProd)
          _ = (cg + cu + 4 * C_in ^ 4) * ((n + 1) ^ deg_all * 2 ^ (2 * z.inp.length)) := by ring
          _ ≤ C_coeff * ((n + 1) ^ deg_all * 2 ^ (2 * z.inp.length)) :=
                Nat.mul_le_mul_right _ (by dsimp only [C_coeff]; omega)
          _ = C_coeff * (n + 1) ^ deg_all * 2 ^ (2 * z.inp.length) := by ring
      calc
        Tg z + (Tu z + ((Universal.eIn (prepU z)).length + 1) ^ 4 * ((prepU z).2.2 + 1) ^ 2)
            ≤ C_coeff * (n + 1) ^ deg_all * 2 ^ (2 * z.inp.length) := hbranch
        _ ≤ C_coeff * (C_16 * 2 ^ (n / 16)) * 2 ^ (2 * z.inp.length) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (hpow_le_2n16 n))
        _ = (C_coeff * C_16) * 2 ^ (n / 16 + 2 * z.inp.length) := by
              rw [Nat.pow_add]; ring
        _ ≤ (C_coeff * C_16) * 2 ^ (n / 8) :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hn8_ge)
        _ ≤ C_tot * 2 ^ (n / 8) + C_tot :=
              (Nat.mul_le_mul_right _ (by dsimp only [C_tot]; omega)).trans (Nat.le_add_right _ _)
    · have hnLe : n ≤ (n + 1) ^ deg_all :=
        (Nat.le_succ n).trans (Nat.le_self_pow (by dsimp only [deg_all]; omega) (n + 1))
      have hp16 := hpow_le_2n16 n
      have h2mono : 2 ^ (n / 16) ≤ 2 ^ (n / 8) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      have hC : cg + 1 ≤ C_coeff := by dsimp only [C_coeff]; omega
      calc
        Tg z + n ≤ (cg + 1) * (n + 1) ^ deg_all := by nlinarith
        _ ≤ C_coeff * (C_16 * 2 ^ (n / 16)) := Nat.mul_le_mul hC hp16
        _ = (C_coeff * C_16) * 2 ^ (n / 16) := by rw [← Nat.mul_assoc]
        _ ≤ (C_coeff * C_16) * 2 ^ (n / 8) := Nat.mul_le_mul_left _ h2mono
        _ ≤ C_tot * 2 ^ (n / 8) + C_tot :=
              (Nat.mul_le_mul_right _ (by dsimp only [C_tot]; omega)).trans (Nat.le_add_right _ _)

end Papers.arxiv_1907_04521
