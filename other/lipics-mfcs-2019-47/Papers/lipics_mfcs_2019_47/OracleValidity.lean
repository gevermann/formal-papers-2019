module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Titus Dose, "P-Optimal Proof Systems for
   Each NP-Set but no Complete Disjoint NP-Pairs Relative to an Oracle", lipics-mfcs-2019-47,
   DOI: https://doi.org/10.4230/LIPIcs.MFCS.2019.47. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_mfcs_2019_47.StandardEnumeration
import CslibFrontier.Computability.Complexity.Classes.Oracle.Closure
import CslibFrontier.Computability.Complexity.Classes.Oracle.QueryBit
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import Mathlib.Tactic.Linarith

/-!
# Test Languages, Requirement Tables, Oracle Validity, and Claims 8, 9, and 10.2

This module formalizes the diagonalization test languages `A_p^D`, `B_p^D`, `C_q^D`, partial-oracle
definiteness predicates, requirement tables `ReqTable` (`𝒯`), oracle validity `IsValid` (V1–V7),
Claims 8 and 9, the Claim 10.1 soundness predicate `SoundPosF`, and Claim 10.2 (`oneBitExt_a`–
`oneBitExt_f`, `exists_oneBitExt`, `exists_valid_ext_of_len`).

## Main definitions

* `langA`, `langB`, `langC`: the test languages `A_p^D`, `B_p^D`, `C_q^D`.
* `TransducerDefined`, `DefAcceptsPath`, `DefAccepts`, `DefRejects`, `DefTwoPaths`: partial-oracle
  definiteness notions.
* `ReqTable`, `ReqTable.Extends`, `ReqTable.empty`, `ReqTable.insert`: finite partial requirement
  tables `𝒯`.
* `IsValid`, `wordsAtLen`: the seven oracle validity axioms V1–V7.
* `SoundPosF`: Claim 10.1 soundness invariant for positive `F_i` requirements.

## Main results

* `langA_mem_NPWithOracle`, `langB_mem_NPWithOracle`, `langA_eq_compl_langB`,
  `langC_mem_UPWithOracle`: complexity memberships of `A_p^O`, `B_p^O`, `C_q^O`.
* `IsValid.of_reqExtends` (Claim 8) and `IsValid.of_between` (Claim 9).
* `oneBitExt_a`–`oneBitExt_f`, `exists_oneBitExt`, `exists_valid_ext_of_len` (Claim 10.2).
-/

public section

namespace Papers.lipics_mfcs_2019_47

open Cslib Cslib.Complexity Turing.MultiTapeTM

/-! ### Test languages `A_p^D`, `B_p^D`, `C_q^D` -/

/-- `u` has the form `0^{p^k}` for some `k ≥ 1`. -/
def IsZeroPrimePow (p : ℕ) (u : List Bool) : Prop :=
  ∃ k ≥ 1, u = List.replicate (p ^ k) false

/-- Test language `A_p^O = {0^{p^k} | ∃ odd x ∈ Σ^{p^k} ∩ O} ∪ {0^{p^k} | k ≥ 1}ᶜ`. -/
def langA (p : ℕ) (O : Set (List Bool)) : Set (List Bool) :=
  {u | (∃ k ≥ 1, u = List.replicate (p ^ k) false ∧
      ∃ x : List Bool, x.length = p ^ k ∧ dyad x % 2 = 1 ∧ x ∈ O) ∨ ¬IsZeroPrimePow p u}

/-- Test language `B_p^O = {0^{p^k} | ∃ even x ∈ Σ^{p^k} ∩ O}`. -/
def langB (p : ℕ) (O : Set (List Bool)) : Set (List Bool) :=
  {u | ∃ k ≥ 1, u = List.replicate (p ^ k) false ∧
    ∃ x : List Bool, x.length = p ^ k ∧ dyad x % 2 = 0 ∧ x ∈ O}

/-- Test language `C_q^O = {0^{q^k} | ∃ x ∈ Σ^{q^k} ∩ O}`. -/
def langC (q : ℕ) (O : Set (List Bool)) : Set (List Bool) :=
  {u | ∃ k ≥ 1, u = List.replicate (q ^ k) false ∧ ∃ x : List Bool, x.length = q ^ k ∧ x ∈ O}

theorem mem_langA_iff {p : ℕ} {O : Set (List Bool)} {u : List Bool} :
    u ∈ langA p O ↔
      (∃ k ≥ 1, u = List.replicate (p ^ k) false ∧
        ∃ x : List Bool, x.length = p ^ k ∧ dyad x % 2 = 1 ∧ x ∈ O) ∨
      ¬IsZeroPrimePow p u := Iff.rfl

theorem mem_langB_iff {p : ℕ} {O : Set (List Bool)} {u : List Bool} :
    u ∈ langB p O ↔
      ∃ k ≥ 1, u = List.replicate (p ^ k) false ∧
        ∃ x : List Bool, x.length = p ^ k ∧ dyad x % 2 = 0 ∧ x ∈ O := Iff.rfl

theorem mem_langC_iff {q : ℕ} {O : Set (List Bool)} {u : List Bool} :
    u ∈ langC q O ↔
      ∃ k ≥ 1, u = List.replicate (q ^ k) false ∧ ∃ x : List Bool, x.length = q ^ k ∧ x ∈ O :=
  Iff.rfl

private theorem getLastD_eq_getLast {α : Type*} (d : α) :
    ∀ (x : List α) (hx : x ≠ []), x.getLastD d = x.getLast hx
  | [], hx => absurd rfl hx
  | [_], _ => rfl
  | _ :: b :: t, _ => getLastD_eq_getLast d (b :: t) (List.cons_ne_nil b t)

private theorem dyad_mod_two_eq_one_iff_getLastD {x : List Bool} (hx : x ≠ []) :
    dyad x % 2 = 1 ↔ x.getLastD false = false := by
  have hsplit := (List.dropLast_append_getLast hx).symm
  rw [getLastD_eq_getLast false x hx]
  conv_lhs => rw [hsplit]
  rw [dyad_append_singleton]
  cases x.getLast hx <;> simp

private theorem dyad_mod_two_eq_zero_iff_getLastD {x : List Bool} (hx : x ≠ []) :
    dyad x % 2 = 0 ↔ x.getLastD false = true := by
  have h := dyad_mod_two_eq_one_iff_getLastD hx
  cases hl : x.getLastD false
  · rw [hl] at h
    have h1 : dyad x % 2 = 1 := h.mpr rfl
    simp [h1]
  · rw [hl] at h
    have h1 : dyad x % 2 ≠ 1 := fun hc => Bool.noConfusion (h.mp hc)
    simp only [iff_true]
    omega

private theorem all_not_eq_replicate (u : List Bool) (h : u.all (fun b => !b) = true) :
    u = List.replicate u.length false := by
  induction u with
  | nil => simp
  | cons b u ih =>
    cases b
    · simp only [List.all_cons, Bool.not_false, Bool.true_and] at h
      rw [List.length_cons, List.replicate_succ, ← ih h]
    · simp at h

private theorem isZeroPrimePow_dec_iff {p : ℕ} (hp : 2 ≤ p) (u : List Bool) :
    (u.all (fun b => !b) && isPrimePow p u.length) = true ↔ IsZeroPrimePow p u := by
  simp only [Bool.and_eq_true, isPrimePow_eq_true_iff hp]
  constructor
  · rintro ⟨hall, k, hk, hlen⟩
    exact ⟨k, hk, by rw [← hlen]; exact all_not_eq_replicate u hall⟩
  · rintro ⟨k, hk, rfl⟩
    refine ⟨?_, k, hk, List.length_replicate⟩
    rw [List.all_eq_true]
    intro b hb
    rw [(List.mem_replicate.mp hb).2]
    rfl

private theorem computableInPolyTime_isZeroPrimePow (p : ℕ) :
    ComputableInPolyTime (fun u : List Bool => u.all (fun b => !b) && isPrimePow p u.length)
      encBits encBool := by
  have hall : ComputableInPolyTime (fun u : List Bool => u.all (fun b => !b)) encBits encBool :=
    ComputableInPolyTime.allWithEncoding (encA := encBool) (encL := encBits)
      (ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.snd encBool encBool))
      (ComputableInPolyTime.const true) ComputableInPolyTime.id'
  have hpp : ComputableInPolyTime (fun u : List Bool => isPrimePow p u.length) encBits encBool :=
    (computableInPolyTime_isPrimePow p).comp ComputableInPolyTime.length_bits
  exact ComputableInPolyTime.bool_and.comp (hall.prod hpp)

private theorem computableInPolyTime_getLastD_false :
    ComputableInPolyTime (fun x : List Bool => x.getLastD false) encBits encBool := by
  have hrev : ComputableInPolyTime (fun x : List Bool => x.reverse) encBits encBits :=
    (ComputableInPolyTime.listToBits.comp
      ((ComputableInPolyTime.listReverse encBool).comp
        ComputableInPolyTime.bitsToList)).of_enc_eq fun x => by simp
  have hhd : ComputableInPolyTime (fun x : List Bool => x.reverse.headD false) encBits encBool :=
    (ComputableInPolyTime.headD (encA := encBool) (encL := encBits) false).comp hrev
  refine hhd.of_enc_eq fun x => ?_
  cases x with
  | nil => rfl
  | cons a t =>
    have hne : a :: t ≠ [] := List.cons_ne_nil a t
    have h1 : (a :: t).getLastD false = (a :: t).getLast hne := getLastD_eq_getLast false _ hne
    have h2 : (a :: t).reverse.headD false = (a :: t).getLast hne := by
      rw [List.headD_eq_head?_getD, List.head?_reverse, List.getLast?_eq_getLast_of_ne_nil hne,
        Option.getD_some]
    rw [h1, h2]

private theorem computableInPolyTimeWithOracle_mem_oracle (O : Set (List Bool))
    [DecidablePred (· ∈ O)] :
    ComputableInPolyTimeWithOracle O (fun x : List Bool => decide (x ∈ O))
      encBits encBool := by
  refine ⟨fun x => queryBit x, isOraclePPTOn_queryBit ComputableInPolyTime.id', fun x => ?_⟩
  rw [interpret_queryBit O x]
  by_cases hx : x ∈ O <;> simp [hx]

private theorem computableInPolyTimeWithOracle_congr' {α β : Type} {O : Set (List Bool)}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {f g : α → β}
    (hf : ComputableInPolyTimeWithOracle O f encA encB) (h : ∀ a, f a = g a) :
    ComputableInPolyTimeWithOracle O g encA encB := by
  rwa [show f = g from funext h] at hf

/-- `A_p^O ∈ NP^O` for every `p ≥ 2`. -/
theorem langA_mem_NPWithOracle {p : ℕ} (hp : 2 ≤ p) (O : Set (List Bool)) :
    langA p O ∈ NPWithOracle O encBits := by
  classical
  let V : List Bool × List Bool → Bool := fun ux =>
    let isZ := ux.1.all (fun b => !b) && isPrimePow p ux.1.length
    (!isZ) || (!ux.2.getLastD false && decide (ux.2 ∈ O))
  have hV : ComputableInPolyTimeWithOracle O V (encPair encBits encBits) encBool := by
    have hisZ : ComputableInPolyTime
        (fun ux : List Bool × List Bool => ux.1.all (fun b => !b) && isPrimePow p ux.1.length)
        (encPair encBits encBits) encBool :=
      (computableInPolyTime_isZeroPrimePow p).comp (ComputableInPolyTime.fst _ _)
    have hodd : ComputableInPolyTime (fun ux : List Bool × List Bool => !ux.2.getLastD false)
        (encPair encBits encBits) encBool :=
      ComputableInPolyTime.bool_not.comp
        (computableInPolyTime_getLastD_false.comp (ComputableInPolyTime.snd _ _))
    have hmem : ComputableInPolyTimeWithOracle O
        (fun ux : List Bool × List Bool => decide (ux.2 ∈ O))
        (encPair encBits encBits) encBool :=
      (computableInPolyTimeWithOracle_mem_oracle O).preprocess (ComputableInPolyTime.snd _ _)
    have hright := ((hodd.computableInPolyTimeWithOracle O).prod hmem).map
      ComputableInPolyTime.bool_and
    have hcomb := (((ComputableInPolyTime.bool_not.comp hisZ).computableInPolyTimeWithOracle O).prod
      hright).map ComputableInPolyTime.bool_or
    exact computableInPolyTimeWithOracle_congr' hcomb fun _ => rfl
  refine ⟨Polynomial.X, V, hV, fun u => ?_⟩
  simp only [Polynomial.eval_X, encBits_apply, langA, Set.mem_ofPred_eq]
  by_cases hZ : IsZeroPrimePow p u
  · have hZtrue : (u.all (fun b => !b) && isPrimePow p u.length) = true :=
      (isZeroPrimePow_dec_iff hp u).mpr hZ
    obtain ⟨k, hk, hu⟩ := hZ
    have hpos : 1 ≤ p ^ k := Nat.one_le_pow k p (by omega)
    constructor
    · rintro (⟨k', hk', hu', x, hxlen, hxodd, hxO⟩ | hnot)
      · have hlen_eq : p ^ k' = u.length := by rw [hu', List.length_replicate]
        have hxne : x ≠ [] := by
          intro hnil
          simp [hnil] at hxlen
          have := Nat.one_le_pow k' p (by omega)
          omega
        refine ⟨x, by omega, ?_⟩
        simp only [V, hZtrue, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true',
          decide_eq_true_eq]
        exact ⟨(dyad_mod_two_eq_one_iff_getLastD hxne).mp hxodd, hxO⟩
      · exact absurd ⟨k, hk, hu⟩ hnot
    · rintro ⟨x, hxlen, hVx⟩
      simp only [V, hZtrue, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true',
        decide_eq_true_eq] at hVx
      have hulen : u.length = p ^ k := by rw [hu, List.length_replicate]
      have hxne : x ≠ [] := by intro hnil; simp [hnil] at hxlen; omega
      exact Or.inl ⟨k, hk, hu, x, by omega,
        (dyad_mod_two_eq_one_iff_getLastD hxne).mpr hVx.1, hVx.2⟩
  · have hZfalse : (u.all (fun b => !b) && isPrimePow p u.length) = false :=
      Bool.eq_false_iff.mpr fun h => hZ ((isZeroPrimePow_dec_iff hp u).mp h)
    constructor
    · intro _
      refine ⟨List.replicate u.length false, List.length_replicate, ?_⟩
      simp only [V, hZfalse, Bool.not_false, Bool.true_or]
    · intro _; exact Or.inr hZ

/-- `B_p^O ∈ NP^O` for every `p ≥ 2`. -/
theorem langB_mem_NPWithOracle {p : ℕ} (hp : 2 ≤ p) (O : Set (List Bool)) :
    langB p O ∈ NPWithOracle O encBits := by
  classical
  let V : List Bool × List Bool → Bool := fun ux =>
    (ux.1.all (fun b => !b) && isPrimePow p ux.1.length) &&
      (ux.2.getLastD false && decide (ux.2 ∈ O))
  have hV : ComputableInPolyTimeWithOracle O V (encPair encBits encBits) encBool := by
    have hisZ : ComputableInPolyTime
        (fun ux : List Bool × List Bool => ux.1.all (fun b => !b) && isPrimePow p ux.1.length)
        (encPair encBits encBits) encBool :=
      (computableInPolyTime_isZeroPrimePow p).comp (ComputableInPolyTime.fst _ _)
    have heven : ComputableInPolyTime (fun ux : List Bool × List Bool => ux.2.getLastD false)
        (encPair encBits encBits) encBool :=
      computableInPolyTime_getLastD_false.comp (ComputableInPolyTime.snd _ _)
    have hmem : ComputableInPolyTimeWithOracle O
        (fun ux : List Bool × List Bool => decide (ux.2 ∈ O))
        (encPair encBits encBits) encBool :=
      (computableInPolyTimeWithOracle_mem_oracle O).preprocess (ComputableInPolyTime.snd _ _)
    have hright := ((heven.computableInPolyTimeWithOracle O).prod hmem).map
      ComputableInPolyTime.bool_and
    have hcomb := ((hisZ.computableInPolyTimeWithOracle O).prod hright).map
      ComputableInPolyTime.bool_and
    exact computableInPolyTimeWithOracle_congr' hcomb fun _ => rfl
  refine ⟨Polynomial.X, V, hV, fun u => ?_⟩
  simp only [Polynomial.eval_X, encBits_apply, langB, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨k, hk, rfl, x, hxlen, hxeven, hxO⟩
    have hZtrue : ((List.replicate (p ^ k) false).all (fun b => !b) &&
        isPrimePow p (List.replicate (p ^ k) false).length) = true :=
      (isZeroPrimePow_dec_iff hp _).mpr ⟨k, hk, rfl⟩
    have hpos : 1 ≤ p ^ k := Nat.one_le_pow k p (by omega)
    have hxne : x ≠ [] := by intro hnil; simp [hnil] at hxlen; omega
    refine ⟨x, by simpa using hxlen, ?_⟩
    simp only [V, hZtrue, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨(dyad_mod_two_eq_zero_iff_getLastD hxne).mp hxeven, hxO⟩
  · rintro ⟨x, hxlen, hVx⟩
    simp only [V, Bool.and_eq_true, decide_eq_true_eq] at hVx
    have hZand : (u.all (fun b => !b) && isPrimePow p u.length) = true := by
      simp [hVx.1.1, hVx.1.2]
    obtain ⟨k, hk, hu⟩ := (isZeroPrimePow_dec_iff hp u).mp hZand
    have hulen : u.length = p ^ k := by rw [hu, List.length_replicate]
    have hpos : 1 ≤ p ^ k := Nat.one_le_pow k p (by omega)
    have hxne : x ≠ [] := by intro hnil; simp [hnil] at hxlen; omega
    exact ⟨k, hk, hu, x, by omega, (dyad_mod_two_eq_zero_iff_getLastD hxne).mpr hVx.2.1, hVx.2.2⟩

/-- If `|Σ^{p^k} ∩ O| = 1` for all `k ≥ 1`, then `A_p^O = (B_p^O)ᶜ`, so `A_p^O ∈ NP^O ∩ coNP^O`. -/
theorem langA_eq_compl_langB {p : ℕ} (O : Set (List Bool))
    (huniq : ∀ k ≥ 1, ∃! x : List Bool, x.length = p ^ k ∧ x ∈ O) :
    langA p O = (langB p O)ᶜ := by
  ext u
  simp only [langA, langB, Set.mem_compl_iff, Set.mem_ofPred_eq]
  by_cases hZ : IsZeroPrimePow p u
  · obtain ⟨k, hk, rfl⟩ := hZ
    obtain ⟨x₀, ⟨hx₀_len, hx₀_O⟩, hx₀_uniq⟩ := huniq k hk
    constructor
    · rintro (⟨k', hk', hrep, x, hxlen, hxodd, hxO⟩ | hnot)
      · rintro ⟨k'', hk'', hrep', y, hylen, hyeven, hyO⟩
        have hlen1 : p ^ k = p ^ k' := by
          have := congrArg List.length hrep; simpa using this
        have hlen2 : p ^ k = p ^ k'' := by
          have := congrArg List.length hrep'; simpa using this
        have hx_eq : x = x₀ := hx₀_uniq x ⟨by omega, hxO⟩
        have hy_eq : y = x₀ := hx₀_uniq y ⟨by omega, hyO⟩
        subst hx_eq; subst hy_eq
        omega
      · exact absurd ⟨k, hk, rfl⟩ hnot
    · intro hnotB
      left
      refine ⟨k, hk, rfl, x₀, hx₀_len, ?_, hx₀_O⟩
      by_contra hodd
      have heven : dyad x₀ % 2 = 0 := by omega
      exact hnotB ⟨k, hk, rfl, x₀, hx₀_len, heven, hx₀_O⟩
  · constructor
    · intro _ hB
      obtain ⟨k, hk, hu, _⟩ := hB
      exact hZ ⟨k, hk, hu⟩
    · intro _; exact Or.inr hZ

/-- If `|Σ^{q^k} ∩ O| ≤ 1` for all `k ≥ 1`, then `C_q^O ∈ UP^O`. -/
theorem langC_mem_UPWithOracle {q : ℕ} (hq : 2 ≤ q) (O : Set (List Bool))
    (huniq : ∀ k ≥ 1, ∀ x y : List Bool, x.length = q ^ k → y.length = q ^ k →
      x ∈ O → y ∈ O → x = y) :
    langC q O ∈ UPWithOracle O encBits := by
  classical
  let V : List Bool × List Bool → Bool := fun ux =>
    (ux.1.all (fun b => !b) && isPrimePow q ux.1.length) && decide (ux.2 ∈ O)
  have hV : ComputableInPolyTimeWithOracle O V (encPair encBits encBits) encBool := by
    have hisZ : ComputableInPolyTime
        (fun ux : List Bool × List Bool => ux.1.all (fun b => !b) && isPrimePow q ux.1.length)
        (encPair encBits encBits) encBool :=
      (computableInPolyTime_isZeroPrimePow q).comp (ComputableInPolyTime.fst _ _)
    have hmem : ComputableInPolyTimeWithOracle O
        (fun ux : List Bool × List Bool => decide (ux.2 ∈ O))
        (encPair encBits encBits) encBool :=
      (computableInPolyTimeWithOracle_mem_oracle O).preprocess (ComputableInPolyTime.snd _ _)
    exact computableInPolyTimeWithOracle_congr'
      (((hisZ.computableInPolyTimeWithOracle O).prod hmem).map ComputableInPolyTime.bool_and)
      fun _ => rfl
  have hcnt_le (u : List Bool) : acceptCount V u u.length ≤ 1 := by
    by_cases hZ : IsZeroPrimePow q u
    · obtain ⟨k, hk, rfl⟩ := hZ
      refine Finset.card_le_one.mpr fun w₁ hw₁ w₂ hw₂ => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, V, Bool.and_eq_true,
        decide_eq_true_eq] at hw₁ hw₂
      exact List.ofFn_injective (huniq k hk _ _ (by simp) (by simp) hw₁.2 hw₂.2)
    · have hZfalse : (u.all (fun b => !b) && isPrimePow q u.length) = false :=
        Bool.eq_false_iff.mpr fun h => hZ ((isZeroPrimePow_dec_iff hq u).mp h)
      have hzero : acceptCount V u u.length = 0 :=
        acceptCount_eq_zero_iff.mpr fun w => by simp [V, hZfalse]
      omega
  rw [mem_UPWithOracle]
  refine ⟨Polynomial.X, V, hV, fun u => by simp [hcnt_le u], fun u => ?_⟩
  simp only [Polynomial.eval_X, encBits_apply]
  have hle := hcnt_le u
  have hpos := acceptCount_pos_iff (V := V) (a := u) (n := u.length)
  have hiff : u ∈ langC q O ↔ ∃ x : List Bool, x.length = u.length ∧ V (u, x) = true := by
    simp only [langC, Set.mem_ofPred_eq, V, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨k, hk, rfl, x, hxlen, hxO⟩
      have hZ := (isZeroPrimePow_dec_iff hq _).mpr ⟨k, hk, rfl⟩
      simp only [Bool.and_eq_true] at hZ
      exact ⟨x, by simpa using hxlen, hZ, hxO⟩
    · rintro ⟨x, hxlen, hZtrue, hxO⟩
      have hZand : (u.all (fun b => !b) && isPrimePow q u.length) = true := by
        simp [hZtrue.1, hZtrue.2]
      obtain ⟨k, hk, hu⟩ := (isZeroPrimePow_dec_iff hq u).mp hZand
      have hulen : u.length = q ^ k := by rw [hu, List.length_replicate]
      exact ⟨k, hk, hu, x, by omega, hxO⟩
  rw [hiff, ← hpos]
  omega

/-! ### Partial-oracle definiteness predicates -/

/-- `F_i^w(x)` is defined: all its queries have `dyad` strictly below `w.length`. -/
def TransducerDefined (w : PartialOracle) (i : ℕ) (x : List Bool) : Prop :=
  ∀ q ∈ queriesF (toOracle w) i x, dyad q < w.length

/-- Path `p` of `M_i^w(x)` accepts and asks only queries below `w.length`. -/
def DefAcceptsPath (w : PartialOracle) (i : ℕ) (x p : List Bool) : Prop :=
  PathAcceptsM (toOracle w) i x p ∧ ∀ q ∈ pathQueriesM (toOracle w) i x p, dyad q < w.length

/-- `M_i^w(x)` definitely accepts: some accepting path asks only queries below `w.length`. -/
def DefAccepts (w : PartialOracle) (i : ℕ) (x : List Bool) : Prop :=
  ∃ p, DefAcceptsPath w i x p

/-- `M_i^w(x)` definitely rejects: every witness path rejects and asks only queries below
`w.length`. -/
def DefRejects (w : PartialOracle) (i : ℕ) (x : List Bool) : Prop :=
  ∀ p : List Bool, p.length = witLenM i (clockM i x) x →
    ¬PathAcceptsM (toOracle w) i x p ∧ ∀ q ∈ pathQueriesM (toOracle w) i x p, dyad q < w.length

/-- `M_i^w(x)` definitely has two distinct accepting paths. -/
def DefTwoPaths (w : PartialOracle) (i : ℕ) (x : List Bool) : Prop :=
  ∃ p₁ p₂, p₁ ≠ p₂ ∧ DefAcceptsPath w i x p₁ ∧ DefAcceptsPath w i x p₂

theorem transducerDefined_iff {w : PartialOracle} {i : ℕ} {x : List Bool} :
    TransducerDefined w i x ↔ ∀ q ∈ queriesF (toOracle w) i x, dyad q < w.length := Iff.rfl

theorem defAcceptsPath_iff {w : PartialOracle} {i : ℕ} {x p : List Bool} :
    DefAcceptsPath w i x p ↔
      PathAcceptsM (toOracle w) i x p ∧ ∀ q ∈ pathQueriesM (toOracle w) i x p, dyad q < w.length :=
  Iff.rfl

theorem defAccepts_iff {w : PartialOracle} {i : ℕ} {x : List Bool} :
    DefAccepts w i x ↔ ∃ p, DefAcceptsPath w i x p := Iff.rfl

theorem defRejects_iff {w : PartialOracle} {i : ℕ} {x : List Bool} :
    DefRejects w i x ↔
      ∀ p : List Bool, p.length = witLenM i (clockM i x) x →
        ¬PathAcceptsM (toOracle w) i x p ∧
          ∀ q ∈ pathQueriesM (toOracle w) i x p, dyad q < w.length := Iff.rfl

theorem defTwoPaths_iff {w : PartialOracle} {i : ℕ} {x : List Bool} :
    DefTwoPaths w i x ↔
      ∃ p₁ p₂, p₁ ≠ p₂ ∧ DefAcceptsPath w i x p₁ ∧ DefAcceptsPath w i x p₂ := Iff.rfl

theorem transducerDefined_congr_total {w : PartialOracle} {O : Set (List Bool)} {i : ℕ}
    {x : List Bool} (hdef : TransducerDefined w i x) (hO : TotalExtends w O) :
    evalF O i x = evalF (toOracle w) i x ∧ queriesF O i x = queriesF (toOracle w) i x :=
  evalF_congr fun q hq => totalExtends_apply hO (hdef q hq)

theorem transducerDefined_of_extends {w v : PartialOracle} {i : ℕ} {x : List Bool}
    (hdef : TransducerDefined w i x) (hwv : Extends w v) :
    TransducerDefined v i x ∧ evalF (toOracle v) i x = evalF (toOracle w) i x := by
  obtain ⟨heval, hq⟩ := transducerDefined_congr_total hdef
    (totalExtends_of_extends hwv (totalExtends_toOracle v))
  exact ⟨fun q hqv => lt_of_lt_of_le (hdef q (hq ▸ hqv)) (extends_length_le hwv), heval⟩

theorem defAcceptsPath_congr_total {w : PartialOracle} {O : Set (List Bool)} {i : ℕ}
    {x p : List Bool} (hacc : DefAcceptsPath w i x p) (hO : TotalExtends w O) :
    PathAcceptsM O i x p ∧ pathQueriesM O i x p = pathQueriesM (toOracle w) i x p := by
  obtain ⟨hiff, hqs⟩ := pathAcceptsM_congr fun q hq => totalExtends_apply hO (hacc.2 q hq)
  exact ⟨hiff.mpr hacc.1, hqs⟩

theorem defAcceptsPath_of_extends {w v : PartialOracle} {i : ℕ} {x p : List Bool}
    (hacc : DefAcceptsPath w i x p) (hwv : Extends w v) : DefAcceptsPath v i x p := by
  obtain ⟨hp, hqs⟩ := defAcceptsPath_congr_total hacc
    (totalExtends_of_extends hwv (totalExtends_toOracle v))
  exact ⟨hp, fun q hq => lt_of_lt_of_le (hacc.2 q (hqs ▸ hq)) (extends_length_le hwv)⟩

theorem defAccepts_of_extends {w v : PartialOracle} {i : ℕ} {x : List Bool}
    (hacc : DefAccepts w i x) (hwv : Extends w v) : DefAccepts v i x :=
  let ⟨p, hp⟩ := hacc; ⟨p, defAcceptsPath_of_extends hp hwv⟩

theorem defAccepts_total {w : PartialOracle} {O : Set (List Bool)} {i : ℕ} {x : List Bool}
    (hacc : DefAccepts w i x) (hO : TotalExtends w O) : MAccepts O i x :=
  let ⟨p, hp⟩ := hacc; (mAccepts_iff O i x).mpr ⟨p, (defAcceptsPath_congr_total hp hO).1⟩

theorem defRejects_total {w : PartialOracle} {O : Set (List Bool)} {i : ℕ} {x : List Bool}
    (hrej : DefRejects w i x) (hO : TotalExtends w O) : ¬MAccepts O i x := by
  intro hacc
  obtain ⟨p, hp⟩ := (mAccepts_iff O i x).mp hacc
  have h1 := hrej p (pathAcceptsM_length hp)
  obtain ⟨hiff, _⟩ := pathAcceptsM_congr (O₁ := toOracle w) (O₂ := O)
    fun q hq => totalExtends_apply hO (h1.2 q hq)
  exact h1.1 (hiff.mp hp)

theorem defTwoPaths_of_extends {w v : PartialOracle} {i : ℕ} {x : List Bool}
    (htwo : DefTwoPaths w i x) (hwv : Extends w v) : DefTwoPaths v i x :=
  let ⟨p₁, p₂, hne, h1, h2⟩ := htwo
  ⟨p₁, p₂, hne, defAcceptsPath_of_extends h1 hwv, defAcceptsPath_of_extends h2 hwv⟩

theorem two_le_acceptCountM_of_defTwoPaths {w : PartialOracle} {O : Set (List Bool)} {i : ℕ}
    {x : List Bool} (htwo : DefTwoPaths w i x) (hO : TotalExtends w O) :
    2 ≤ acceptCountM O i x := by
  obtain ⟨p₁, p₂, hne, h1, h2⟩ := htwo
  exact two_le_acceptCountM_of_distinct hne
    (defAcceptsPath_congr_total h1 hO).1 (defAcceptsPath_congr_total h2 hO).1

/-- **Claim 7(4–5)** in partial-oracle form: if `dyad (codeword i x y) ≤ w.length`, then
`F_i^w(x)` is defined, `dyad (evalF (toOracle w) i x) < w.length`, and `evalF (toOracle w) i x ∈ K`
is invariant across all extensions `v ⊒ w`. -/
theorem claim7_partial {w : PartialOracle} {i : ℕ} {x y : List Bool}
    (hw : dyad (codeword i x y) ≤ w.length) :
    TransducerDefined w i x ∧
      dyad (evalF (toOracle w) i x) < w.length ∧
      ∀ v, Extends w v →
        (evalF (toOracle w) i x ∈ K_lang (toOracle w) ↔
          evalF (toOracle w) i x ∈ K_lang (toOracle v)) := by
  have hdef : TransducerDefined w i x :=
    fun q hq => lt_of_lt_of_le (dyad_query_lt_codeword hq) hw
  have hdyad_out : dyad (evalF (toOracle w) i x) < w.length := by
    have hlen : (evalF (toOracle w) i x).length < (codeword i x y).length := by
      have h1 := length_evalF_le (toOracle w) i x
      have h2 := claim7_codeword_bounds i x y
      omega
    exact lt_of_lt_of_le (dyad_lt_of_length_lt hlen) hw
  refine ⟨hdef, hdyad_out, fun v hwv => ?_⟩
  exact (lemma5_mem_K_iff_partial (le_of_lt hdyad_out)
    (totalExtends_of_extends hwv (totalExtends_toOracle v))).symm

/-! ### Requirement tables `ReqTable` (`𝒯`) -/

/-- Key space `ℕ⁺ ∪ (ℕ⁺)²` for requirement tables. -/
abbrev ReqKey := ℕ ⊕ (ℕ × ℕ)

/-- Finite partial requirement table `t ∈ 𝒯` (`paper.md:136–140`). -/
structure ReqTable where
  /-- Finite domain of active requirements. -/
  dom : Finset ReqKey
  /-- Assigned integer requirement value (zero outside `dom`). -/
  val : ReqKey → ℤ
  /-- All keys in `dom` have positive natural coordinates. -/
  key_pos : ∀ k ∈ dom, match k with | .inl i => 1 ≤ i | .inr (i, j) => 1 ≤ i ∧ 1 ≤ j
  /-- Values outside `dom` are normalized to `0`. -/
  val_zero_outside : ∀ k, k ∉ dom → val k = 0
  /-- `val` is injective on its support (`val k ≠ 0`). -/
  inj_on_supp : ∀ k₁ ∈ dom, ∀ k₂ ∈ dom, val k₁ ≠ 0 → val k₁ = val k₂ → k₁ = k₂
  /-- Tasks `i` are mapped to `{0} ∪ ℕ⁺`. -/
  range_inl : ∀ i, Sum.inl i ∈ dom → 0 ≤ val (.inl i)
  /-- Tasks `(i, i)` are mapped to `{0} ∪ {-q | q ∈ ℙ₁}`. -/
  range_diag : ∀ i, Sum.inr (i, i) ∈ dom →
    val (.inr (i, i)) = 0 ∨ ∃ q, IsPrimeMod4One q ∧ val (.inr (i, i)) = -(q : ℤ)
  /-- Tasks `(i, j)` (`i ≠ j`) are mapped to `{0} ∪ {-p | p ∈ ℙ₃}`. -/
  range_offdiag : ∀ i j, i ≠ j → Sum.inr (i, j) ∈ dom →
    val (.inr (i, j)) = 0 ∨ ∃ p, IsPrimeMod4Three p ∧ val (.inr (i, j)) = -(p : ℤ)

namespace ReqTable

/-- Extension order on requirement tables: `t'` extends `t`. -/
def Extends (t t' : ReqTable) : Prop :=
  t.dom ⊆ t'.dom ∧ ∀ k ∈ t.dom, t'.val k = t.val k

theorem extends_iff {t t' : ReqTable} :
    t.Extends t' ↔ t.dom ⊆ t'.dom ∧ ∀ k ∈ t.dom, t'.val k = t.val k := Iff.rfl

theorem Extends.dom_subset {t t' : ReqTable} (h : t.Extends t') : t.dom ⊆ t'.dom := h.1

theorem Extends.val_eq {t t' : ReqTable} (h : t.Extends t') {k : ReqKey} (hk : k ∈ t.dom) :
    t'.val k = t.val k := h.2 k hk

theorem extends_refl (t : ReqTable) : t.Extends t := ⟨Finset.Subset.refl _, fun _ _ => rfl⟩

theorem extends_trans {t₁ t₂ t₃ : ReqTable} (h12 : t₁.Extends t₂) (h23 : t₂.Extends t₃) :
    t₁.Extends t₃ :=
  ⟨h12.1.trans h23.1, fun k hk => (h23.2 k (h12.1 hk)).trans (h12.2 k hk)⟩

/-- Whether `-p ∈ ran(t)` for a prime `p`. -/
def hasNegPrime (t : ReqTable) (p : ℕ) : Prop :=
  ∃ k ∈ t.dom, t.val k = -(p : ℤ)

theorem hasNegPrime_iff {t : ReqTable} {p : ℕ} :
    t.hasNegPrime p ↔ ∃ k ∈ t.dom, t.val k = -(p : ℤ) := Iff.rfl

theorem hasNegPrime_of_extends {t t' : ReqTable} (h : t.Extends t') {p : ℕ}
    (hp : t.hasNegPrime p) : t'.hasNegPrime p :=
  let ⟨k, hk, hv⟩ := hp; ⟨k, h.1 hk, (h.2 k hk).trans hv⟩

/-- Every `p ≠ 0` with `-p ∈ ran(t)` is either in `ℙ₁` (from some `(i, i)`) or in `ℙ₃` (from some
`(i, j)` with `i ≠ j`). -/
theorem hasNegPrime_cases {t : ReqTable} {p : ℕ} (hp : t.hasNegPrime p) (hp0 : p ≠ 0) :
    (IsPrimeMod4One p ∧ ∃ i, Sum.inr (i, i) ∈ t.dom ∧ t.val (.inr (i, i)) = -(p : ℤ)) ∨
    (IsPrimeMod4Three p ∧ ∃ i j, i ≠ j ∧ Sum.inr (i, j) ∈ t.dom ∧
      t.val (.inr (i, j)) = -(p : ℤ)) := by
  obtain ⟨k, hk, hv⟩ := hp
  rcases k with i | ⟨i, j⟩
  · have hge := t.range_inl i hk
    omega
  · by_cases hij : i = j
    · subst hij
      rcases t.range_diag i hk with h0 | ⟨q, hq, hvq⟩
      · omega
      · have hpeq : p = q := by omega
        subst hpeq
        exact Or.inl ⟨hq, i, hk, hv⟩
    · rcases t.range_offdiag i j hij hk with h0 | ⟨q, hq, hvq⟩
      · omega
      · have hpeq : p = q := by omega
        subst hpeq
        exact Or.inr ⟨hq, i, j, hij, hk, hv⟩

theorem isPrimeMod4Three_iff_offdiag {t : ReqTable} {p : ℕ} (hp : IsPrimeMod4Three p) :
    t.hasNegPrime p ↔
      ∃ i j, i ≠ j ∧ Sum.inr (i, j) ∈ t.dom ∧ t.val (.inr (i, j)) = -(p : ℤ) := by
  constructor
  · intro h
    have hp0 : p ≠ 0 := Nat.Prime.ne_zero hp.prime
    rcases hasNegPrime_cases h hp0 with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact absurd rfl (h1.ne_mod4Three hp)
    · exact h2
  · rintro ⟨i, j, _, hmem, hv⟩
    exact ⟨.inr (i, j), hmem, hv⟩

theorem isPrimeMod4One_iff_diag {t : ReqTable} {q : ℕ} (hq : IsPrimeMod4One q) :
    t.hasNegPrime q ↔ ∃ i, Sum.inr (i, i) ∈ t.dom ∧ t.val (.inr (i, i)) = -(q : ℤ) := by
  constructor
  · intro h
    have hq0 : q ≠ 0 := Nat.Prime.ne_zero hq.prime
    rcases hasNegPrime_cases h hq0 with ⟨_, h1⟩ | ⟨h3, _⟩
    · exact h1
    · exact absurd rfl (hq.ne_mod4Three h3)
  · rintro ⟨i, hmem, hv⟩
    exact ⟨.inr (i, i), hmem, hv⟩

/-- The empty requirement table `t₀`. -/
def empty : ReqTable where
  dom := ∅
  val := fun _ => 0
  key_pos := fun _ h => absurd h (Finset.notMem_empty _)
  val_zero_outside := fun _ _ => rfl
  inj_on_supp := fun _ h => absurd h (Finset.notMem_empty _)
  range_inl := fun _ h => absurd h (Finset.notMem_empty _)
  range_diag := fun _ h => absurd h (Finset.notMem_empty _)
  range_offdiag := fun _ _ _ h => absurd h (Finset.notMem_empty _)

theorem empty_dom : ReqTable.empty.dom = ∅ := by rfl

theorem empty_val (k : ReqKey) : ReqTable.empty.val k = 0 := by rfl

/-- Insert a fresh key `k ∉ t.dom` with value `v` into `t`. -/
def insert (t : ReqTable) (k : ReqKey) (v : ℤ)
    (hnot : k ∉ t.dom)
    (hpos : match k with | .inl i => 1 ≤ i | .inr (i, j) => 1 ≤ i ∧ 1 ≤ j)
    (hfresh : v ≠ 0 → ∀ k' ∈ t.dom, t.val k' ≠ v)
    (hrange : match k with
      | .inl _ => 0 ≤ v
      | .inr (i, j) =>
        if i = j then v = 0 ∨ ∃ q, IsPrimeMod4One q ∧ v = -(q : ℤ)
        else v = 0 ∨ ∃ p, IsPrimeMod4Three p ∧ v = -(p : ℤ)) : ReqTable where
  dom := Insert.insert k t.dom
  val := fun x => if x = k then v else t.val x
  key_pos := fun x hx => by
    rcases Finset.mem_insert.mp hx with hxk | hx'
    · subst hxk
      cases x with
      | inl i => exact hpos
      | inr ij => rcases ij with ⟨i, j⟩; exact hpos
    · exact t.key_pos x hx'
  val_zero_outside := fun x hx => by
    rw [Finset.mem_insert, not_or] at hx
    simp [hx.1, t.val_zero_outside x hx.2]
  inj_on_supp := fun k₁ hk₁ k₂ hk₂ hne heq => by
    rcases Finset.mem_insert.mp hk₁ with h1 | hk₁' <;>
      rcases Finset.mem_insert.mp hk₂ with h2 | hk₂'
    · exact h1.trans h2.symm
    · have hne2 : k₂ ≠ k := fun h => hnot (h ▸ hk₂')
      rw [h1] at hne heq
      simp only [↓reduceIte, hne2] at hne heq
      exact absurd heq.symm (hfresh hne k₂ hk₂')
    · have hne1 : k₁ ≠ k := fun h => hnot (h ▸ hk₁')
      rw [h2] at heq
      simp only [↓reduceIte, hne1] at hne heq
      exact absurd heq (hfresh (heq ▸ hne) k₁ hk₁')
    · have hne1 : k₁ ≠ k := fun h => hnot (h ▸ hk₁')
      have hne2 : k₂ ≠ k := fun h => hnot (h ▸ hk₂')
      simp only [hne1, hne2, ↓reduceIte] at hne heq
      exact t.inj_on_supp k₁ hk₁' k₂ hk₂' hne heq
  range_inl := fun i hi => by
    rcases Finset.mem_insert.mp hi with hk | hi'
    · subst hk; simpa using hrange
    · have hne : Sum.inl i ≠ k := fun h => hnot (h ▸ hi')
      simpa [hne] using t.range_inl i hi'
  range_diag := fun i hi => by
    rcases Finset.mem_insert.mp hi with hk | hi'
    · subst hk; simpa using hrange
    · have hne : Sum.inr (i, i) ≠ k := fun h => hnot (h ▸ hi')
      simpa [hne] using t.range_diag i hi'
  range_offdiag := fun i j hij hi => by
    rcases Finset.mem_insert.mp hi with hk | hi'
    · subst hk; simpa [hij] using hrange
    · have hne : Sum.inr (i, j) ≠ k := fun h => hnot (h ▸ hi')
      simpa [hne] using t.range_offdiag i j hij hi'

theorem insert_dom (t : ReqTable) (k : ReqKey) (v : ℤ) (hnot hpos hfresh hrange) :
    (t.insert k v hnot hpos hfresh hrange).dom = Insert.insert k t.dom := by rfl

theorem insert_val (t : ReqTable) (k : ReqKey) (v : ℤ) (hnot hpos hfresh hrange) (x : ReqKey) :
    (t.insert k v hnot hpos hfresh hrange).val x = if x = k then v else t.val x := by rfl

theorem extends_insert (t : ReqTable) (k : ReqKey) (v : ℤ)
    (hnot hpos hfresh hrange) :
    t.Extends (t.insert k v hnot hpos hfresh hrange) := by
  refine ⟨Finset.subset_insert k t.dom, fun x hx => ?_⟩
  have hne : x ≠ k := fun h => hnot (h ▸ hx)
  rw [insert_val]
  simp [hne]

/-- Upper bound on all primes `p` with `-p ∈ ran(t)` (since `t.dom` is finite). -/
theorem exists_bound_negPrimes (t : ReqTable) :
    ∃ M : ℕ, ∀ p : ℕ, t.hasNegPrime p → p ≤ M := by
  refine ⟨t.dom.sup (fun k => (-t.val k).toNat), fun p ⟨k, hk, hv⟩ => ?_⟩
  have hle : (-t.val k).toNat ≤ t.dom.sup (fun k => (-t.val k).toNat) :=
    Finset.le_sup (f := fun k => (-t.val k).toNat) hk
  rw [hv, neg_neg] at hle
  simpa using hle

/-- Remove a single key `k` from a requirement table (used to state literal Claim 14). -/
def erase (t : ReqTable) (k : ReqKey) : ReqTable where
  dom := t.dom.erase k
  val := fun x => if x = k then 0 else t.val x
  key_pos := fun x hx => t.key_pos x (Finset.mem_of_mem_erase hx)
  val_zero_outside := fun x hx => by
    by_cases hxk : x = k
    · simp [hxk]
    · simp only [hxk, ↓reduceIte]
      exact t.val_zero_outside x fun hm => hx (Finset.mem_erase.mpr ⟨hxk, hm⟩)
  inj_on_supp := fun k₁ hk₁ k₂ hk₂ hne heq => by
    obtain ⟨hne1, hm1⟩ := Finset.mem_erase.mp hk₁
    obtain ⟨hne2, hm2⟩ := Finset.mem_erase.mp hk₂
    simp only [hne1, hne2, ↓reduceIte] at hne heq
    exact t.inj_on_supp k₁ hm1 k₂ hm2 hne heq
  range_inl := fun i hi => by
    obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hi
    simpa [hne] using t.range_inl i hm
  range_diag := fun i hi => by
    obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hi
    simpa [hne] using t.range_diag i hm
  range_offdiag := fun i j hij hi => by
    obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hi
    simpa [hne] using t.range_offdiag i j hij hm

theorem erase_dom (t : ReqTable) (k : ReqKey) : (t.erase k).dom = t.dom.erase k := by rfl

theorem erase_val (t : ReqTable) (k x : ReqKey) :
    (t.erase k).val x = if x = k then 0 else t.val x := by rfl

theorem erase_extends (t : ReqTable) (k : ReqKey) : (t.erase k).Extends t := by
  refine ⟨Finset.erase_subset k t.dom, fun x hx => ?_⟩
  obtain ⟨hne, _⟩ := Finset.mem_erase.mp hx
  simp [ReqTable.erase, hne]

end ReqTable

/-! ### Oracle validity `IsValid` (V1–V7) and Claims 8 & 9 -/

/-- Set of words of length `m` belonging to partial oracle `w` (`Σ^m ∩ w`). -/
def wordsAtLen (w : PartialOracle) (m : ℕ) : Finset (List Bool) :=
  (wordsOfLength m).filter fun x => w.getD (dyad x) false = true

theorem mem_wordsAtLen {w : PartialOracle} {m : ℕ} {x : List Bool} :
    x ∈ wordsAtLen w m ↔ x.length = m ∧ x ∈ toOracle w := by
  simp [wordsAtLen, mem_wordsOfLength, toOracle_mem_iff]

theorem wordsAtLen_subset_of_extends {w v : PartialOracle} (hwv : Extends w v) (m : ℕ) :
    wordsAtLen w m ⊆ wordsAtLen v m := by
  intro x hx
  rw [mem_wordsAtLen] at hx ⊢
  refine ⟨hx.1, ?_⟩
  have hlt : dyad x < w.length := by
    by_contra hge
    exact toOracle_eq_false_of_le (Nat.le_of_not_lt hge) hx.2
  exact (toOracle_mem_iff_of_extends hwv hlt).mpr hx.2

theorem wordsAtLen_eq_of_extends_of_len {w v : PartialOracle} (hwv : Extends w v) {m : ℕ}
    (hm : 2 ^ (m + 1) - 1 ≤ w.length) :
    wordsAtLen v m = wordsAtLen w m := by
  apply Finset.Subset.antisymm _ (wordsAtLen_subset_of_extends hwv m)
  intro x hx
  rw [mem_wordsAtLen] at hx ⊢
  have hlt : dyad x < w.length := by
    have := dyad_lt_two_pow_succ_sub_one x
    rw [hx.1] at this
    omega
  exact ⟨hx.1, (toOracle_mem_iff_of_extends hwv hlt).mp hx.2⟩

theorem wordsAtLen_append_false (w : PartialOracle) (m : ℕ) :
    wordsAtLen (w ++ [false]) m = wordsAtLen w m := by
  ext x
  simp only [mem_wordsAtLen, toOracle_mem_iff, List.getD_eq_getElem?_getD]
  rcases lt_trichotomy (dyad x) w.length with hlt | heq | hgt
  · simp [List.getElem?_append_left hlt]
  · simp [heq]
  · have h1 : w.length ≤ dyad x := le_of_lt hgt
    have h2 : (w ++ [false]).length ≤ dyad x := by simp; omega
    simp [List.getElem?_eq_none h1, List.getElem?_eq_none h2]

theorem wordsAtLen_append_true (w : PartialOracle) (m : ℕ) :
    wordsAtLen (w ++ [true]) m =
      if (dyadInv w.length).length = m then insert (dyadInv w.length) (wordsAtLen w m)
      else wordsAtLen w m := by
  split_ifs with hlen
  · ext x
    simp only [Finset.mem_insert, mem_wordsAtLen, toOracle_mem_iff, List.getD_eq_getElem?_getD]
    rcases lt_trichotomy (dyad x) w.length with hlt | heq | hgt
    · have hne : x ≠ dyadInv w.length := fun h => by rw [h, dyad_dyadInv] at hlt; omega
      simp [hne, List.getElem?_append_left hlt]
    · have hx : x = dyadInv w.length := by rw [← dyadInv_dyad x, heq]
      subst hx
      simp [hlen, dyad_dyadInv]
    · have hne : x ≠ dyadInv w.length := fun h => by rw [h, dyad_dyadInv] at hgt; omega
      have h1 : w.length ≤ dyad x := le_of_lt hgt
      have h2 : (w ++ [true]).length ≤ dyad x := by simp; omega
      simp [hne, List.getElem?_eq_none h1, List.getElem?_eq_none h2]
  · ext x
    simp only [mem_wordsAtLen, toOracle_mem_iff, List.getD_eq_getElem?_getD]
    rcases lt_trichotomy (dyad x) w.length with hlt | heq | hgt
    · simp [List.getElem?_append_left hlt]
    · have hx : x = dyadInv w.length := by rw [← dyadInv_dyad x, heq]
      subst hx
      simp [hlen]
    · have h1 : w.length ≤ dyad x := le_of_lt hgt
      have h2 : (w ++ [true]).length ≤ dyad x := by simp; omega
      simp [List.getElem?_eq_none h1, List.getElem?_eq_none h2]

/-- A partial oracle `w` is `t`-valid iff it satisfies properties V1–V7 (`paper.md:144–158`). -/
structure IsValid (t : ReqTable) (w : PartialOracle) : Prop where
  /-- V1: every codeword in `w` witnesses `F_i^w(x) = y ∈ K^w`. -/
  v1 : ∀ i x y, 1 ≤ i → codeword i x y ∈ toOracle w →
    evalF (toOracle w) i x = y ∧ y ∈ K_lang (toOracle w)
  /-- V2: `t(i, j) = 0` (`i ≠ j`) forces some `x` definitely accepted by both `M_i^w` and `M_j^w`.
  -/
  v2 : ∀ i j, i ≠ j → Sum.inr (i, j) ∈ t.dom → t.val (.inr (i, j)) = 0 →
    ∃ x, DefAccepts w i x ∧ DefAccepts w j x
  /-- V3: `t(i, j) = -p` (`i ≠ j`, `p ∈ ℙ₃`) forces `|Σ^{p^k} ∩ w| ≤ 1`, and `= 1` once defined. -/
  v3 : ∀ (i j p : ℕ), i ≠ j → Sum.inr (i, j) ∈ t.dom → IsPrimeMod4Three p →
    t.val (.inr (i, j)) = -(p : ℤ) →
    ∀ k ≥ 1, (wordsAtLen w (p ^ k)).card ≤ 1 ∧
      (2 ^ (p ^ k + 1) - 1 ≤ w.length → (wordsAtLen w (p ^ k)).card = 1)
  /-- V4: `t(i) = 0` forces some `x` with `F_i^w(x)` defined and outside `K^v` for all `v ⊒ w`. -/
  v4 : ∀ i, Sum.inl i ∈ t.dom → t.val (.inl i) = 0 →
    ∃ x, TransducerDefined w i x ∧
      ∀ v, Extends w v → evalF (toOracle w) i x ∉ K_lang (toOracle v)
  /-- V5: `0 < t(i) ≤ c(i, x, F_i^w(x)) < |w|` forces `c(i, x, F_i^w(x)) ∈ w`. -/
  v5 : ∀ i x, Sum.inl i ∈ t.dom → 0 < t.val (.inl i) →
    (t.val (.inl i)).toNat ≤ dyad (codeword i x (evalF (toOracle w) i x)) →
    dyad (codeword i x (evalF (toOracle w) i x)) < w.length →
    codeword i x (evalF (toOracle w) i x) ∈ toOracle w
  /-- V6: `t(i, i) = 0` forces some `x` where `M_i^w(x)` definitely has two accepting paths. -/
  v6 : ∀ i, Sum.inr (i, i) ∈ t.dom → t.val (.inr (i, i)) = 0 → ∃ x, DefTwoPaths w i x
  /-- V7: `t(i, i) = -q` (`q ∈ ℙ₁`) forces `|Σ^{q^k} ∩ w| ≤ 1` for all `k ≥ 1`. -/
  v7 : ∀ (i q : ℕ), Sum.inr (i, i) ∈ t.dom → IsPrimeMod4One q →
    t.val (.inr (i, i)) = -(q : ℤ) →
    ∀ k ≥ 1, (wordsAtLen w (q ^ k)).card ≤ 1

/-- The empty oracle `[]` is `ReqTable.empty`-valid. -/
theorem isValid_empty : IsValid ReqTable.empty [] where
  v1 := fun _ _ _ _ h => absurd h (toOracle_eq_false_of_le (Nat.zero_le _))
  v2 := fun _ _ _ h => absurd h (Finset.notMem_empty _)
  v3 := fun _ _ _ _ h => absurd h (Finset.notMem_empty _)
  v4 := fun _ h => absurd h (Finset.notMem_empty _)
  v5 := fun _ _ h => absurd h (Finset.notMem_empty _)
  v6 := fun _ h => absurd h (Finset.notMem_empty _)
  v7 := fun _ _ h => absurd h (Finset.notMem_empty _)

/-- **Claim 8** (Dose, MFCS 2019): if `t'` extends `t` and `w` is `t'`-valid, then `w` is `t`-valid.
-/
theorem IsValid.of_reqExtends {t t' : ReqTable} {w : PartialOracle}
    (htt' : t.Extends t') (hw : IsValid t' w) : IsValid t w where
  v1 := hw.v1
  v2 := fun i j hij hmem hv => hw.v2 i j hij (htt'.1 hmem) ((htt'.2 _ hmem).trans hv)
  v3 := fun i j p hij hmem hp3 hv => hw.v3 i j p hij (htt'.1 hmem) hp3 ((htt'.2 _ hmem).trans hv)
  v4 := fun i hmem hv => hw.v4 i (htt'.1 hmem) ((htt'.2 _ hmem).trans hv)
  v5 := fun i x hmem hpos hlo hhi =>
    hw.v5 i x (htt'.1 hmem) (by rwa [htt'.2 _ hmem]) (by rwa [htt'.2 _ hmem]) hhi
  v6 := fun i hmem hv => hw.v6 i (htt'.1 hmem) ((htt'.2 _ hmem).trans hv)
  v7 := fun i q hmem hq1 hv => hw.v7 i q (htt'.1 hmem) hq1 ((htt'.2 _ hmem).trans hv)

/-- **Claim 9** (Dose, MFCS 2019): if `u ⊑ v ⊑ w` and both `u` and `w` are `t`-valid, then `v` is
`t`-valid. -/
theorem IsValid.of_between {t : ReqTable} {u v w : PartialOracle}
    (huv : Extends u v) (hvw : Extends v w) (hu : IsValid t u) (hw : IsValid t w) :
    IsValid t v where
  v1 := fun i x y hi hc => by
    have hlt : dyad (codeword i x y) < v.length := by
      by_contra hge
      exact toOracle_eq_false_of_le (Nat.le_of_not_lt hge) hc
    have hcw : codeword i x y ∈ toOracle w := (toOracle_mem_iff_of_extends hvw hlt).mpr hc
    obtain ⟨heval_w, hy_w⟩ := hw.v1 i x y hi hcw
    obtain ⟨hdef_v, _, _⟩ := claim7_partial (le_of_lt hlt)
    have heval_eq : evalF (toOracle w) i x = evalF (toOracle v) i x :=
      (transducerDefined_of_extends hdef_v hvw).2
    have hdyad_y : dyad y ≤ v.length :=
      le_of_lt (lt_of_lt_of_le (dyad_target_lt_codeword i x y) (le_of_lt hlt))
    have hy_v : y ∈ K_lang (toOracle v) :=
      (lemma5_mem_K_iff_partial hdyad_y (totalExtends_of_extends hvw (totalExtends_toOracle w))).mp
        hy_w
    exact ⟨heval_eq.symm.trans heval_w, hy_v⟩
  v2 := fun i j hij hmem hv =>
    let ⟨x, hi, hj⟩ := hu.v2 i j hij hmem hv
    ⟨x, defAccepts_of_extends hi huv, defAccepts_of_extends hj huv⟩
  v3 := fun i j p hij hmem hp3 hv k hk => by
    obtain ⟨hle, heq⟩ := hw.v3 i j p hij hmem hp3 hv k hk
    refine ⟨(Finset.card_le_card (wordsAtLen_subset_of_extends hvw _)).trans hle, fun hlen => ?_⟩
    rw [← wordsAtLen_eq_of_extends_of_len hvw hlen]
    exact heq (hlen.trans (extends_length_le hvw))
  v4 := fun i hmem hv => by
    obtain ⟨x, hdef, hnotK⟩ := hu.v4 i hmem hv
    obtain ⟨hdef_v, heval_eq⟩ := transducerDefined_of_extends hdef huv
    refine ⟨x, hdef_v, fun v' hvv' => ?_⟩
    rw [heval_eq]
    exact hnotK v' (extends_trans huv hvv')
  v5 := fun i x hmem hpos hlo hhi => by
    obtain ⟨hdef_v, _, _⟩ := claim7_partial (le_of_lt hhi)
    have heval_eq : evalF (toOracle w) i x = evalF (toOracle v) i x :=
      (transducerDefined_of_extends hdef_v hvw).2
    have hcw : codeword i x (evalF (toOracle v) i x) ∈ toOracle w := by
      rw [← heval_eq] at hlo hhi ⊢
      exact hw.v5 i x hmem hpos hlo (lt_of_lt_of_le hhi (extends_length_le hvw))
    exact (toOracle_mem_iff_of_extends hvw hhi).mp hcw
  v6 := fun i hmem hv =>
    let ⟨x, htwo⟩ := hu.v6 i hmem hv
    ⟨x, defTwoPaths_of_extends htwo huv⟩
  v7 := fun i q hmem hq1 hv k hk =>
    (Finset.card_le_card (wordsAtLen_subset_of_extends hvw _)).trans
      (hw.v7 i q hmem hq1 hv k hk)

/-! ### Claim 10.1 soundness invariant and Claim 10.2 one-bit valid extensions -/

/-- Soundness invariant (Claim 10.1): on any `t`-valid extension `w ⊒ w₀`, if the next word
`z = dyadInv w.length` is a codeword `c(i, x, y)` with `0 < t(i) ≤ dyad z` and `F_i^w(x) = y`,
then `y ∈ K^v` for every extension `v ⊒ w`. -/
def SoundPosF (t : ReqTable) (w₀ : PartialOracle) : Prop :=
  ∀ i x y, Sum.inl i ∈ t.dom → 0 < t.val (.inl i) →
    ∀ w : PartialOracle, IsValid t w → Extends w₀ w →
      dyad (codeword i x y) = w.length →
      (t.val (.inl i)).toNat ≤ w.length →
      evalF (toOracle w) i x = y →
      ∀ v, Extends w v → y ∈ K_lang (toOracle v)

theorem soundPosF_iff {t : ReqTable} {w₀ : PartialOracle} :
    SoundPosF t w₀ ↔
      ∀ i x y, Sum.inl i ∈ t.dom → 0 < t.val (.inl i) →
        ∀ w : PartialOracle, IsValid t w → Extends w₀ w →
          dyad (codeword i x y) = w.length →
          (t.val (.inl i)).toNat ≤ w.length →
          evalF (toOracle w) i x = y →
          ∀ v, Extends w v → y ∈ K_lang (toOracle v) := Iff.rfl

/-- Core criterion for appending `false` to preserve `t`-validity. -/
theorem isValid_append_false_core {t : ReqTable} {w : PartialOracle}
    (hw : IsValid t w)
    (hV3 : ∀ (i j p : ℕ), i ≠ j → Sum.inr (i, j) ∈ t.dom → IsPrimeMod4Three p →
      t.val (.inr (i, j)) = -(p : ℤ) →
      ∀ k ≥ 1, dyadInv w.length = List.replicate (p ^ k) true → (wordsAtLen w (p ^ k)).card = 1)
    (hV5 : ∀ i x, Sum.inl i ∈ t.dom → 0 < t.val (.inl i) →
      (t.val (.inl i)).toNat ≤ w.length →
      dyadInv w.length ≠ codeword i x (evalF (toOracle w) i x)) :
    IsValid t (w ++ [false]) := by
  have hext : Extends w (w ++ [false]) := extends_append w [false]
  have hmem_iff : ∀ q : List Bool, q ∈ toOracle (w ++ [false]) ↔ q ∈ toOracle w := by
    intro q
    simp only [toOracle_mem_iff, List.getD_eq_getElem?_getD]
    rcases lt_trichotomy (dyad q) w.length with hlt | heq | hgt
    · simp [List.getElem?_append_left hlt]
    · simp [heq]
    · have h1 : w.length ≤ dyad q := le_of_lt hgt
      have h2 : (w ++ [false]).length ≤ dyad q := by simp; omega
      simp [List.getElem?_eq_none h1, List.getElem?_eq_none h2]
  have hto_eq : toOracle (w ++ [false]) = toOracle w := Set.ext hmem_iff
  refine {
    v1 := fun i x y hi hc => by rw [hto_eq] at hc ⊢; exact hw.v1 i x y hi hc
    v2 := fun i j hij hmem hv =>
      let ⟨x, h1, h2⟩ := hw.v2 i j hij hmem hv
      ⟨x, defAccepts_of_extends h1 hext, defAccepts_of_extends h2 hext⟩
    v3 := fun i j p hij hmem hp3 hv k hk => by
      rw [wordsAtLen_append_false]
      obtain ⟨hle, heq⟩ := hw.v3 i j p hij hmem hp3 hv k hk
      refine ⟨hle, fun hlen => ?_⟩
      simp only [List.length_append, List.length_singleton] at hlen
      by_cases hwlen : 2 ^ (p ^ k + 1) - 1 ≤ w.length
      · exact heq hwlen
      · have hpos : 2 ≤ 2 ^ (p ^ k + 1) := by
          calc 2 = 2 ^ 1 := rfl
            _ ≤ 2 ^ (p ^ k + 1) := Nat.pow_le_pow_right (by omega) (Nat.succ_pos _)
        have hweq : w.length = 2 ^ (p ^ k + 1) - 2 := by omega
        have hz : dyadInv w.length = List.replicate (p ^ k) true := by
          rw [hweq, ← dyad_replicate_true, dyadInv_dyad]
        exact hV3 i j p hij hmem hp3 hv k hk hz
    v4 := fun i hmem hv => by
      obtain ⟨x, hdef, hnotK⟩ := hw.v4 i hmem hv
      obtain ⟨hdef', heval'⟩ := transducerDefined_of_extends hdef hext
      exact ⟨x, hdef', fun v hv' => by rw [heval']; exact hnotK v (extends_trans hext hv')⟩
    v5 := fun i x hmem hpos hlo hhi => by
      rw [hto_eq] at hlo hhi ⊢
      simp only [List.length_append, List.length_singleton] at hhi
      by_cases hlt : dyad (codeword i x (evalF (toOracle w) i x)) < w.length
      · exact hw.v5 i x hmem hpos hlo hlt
      · have heq : dyad (codeword i x (evalF (toOracle w) i x)) = w.length := by omega
        have hinv : dyadInv w.length = codeword i x (evalF (toOracle w) i x) := by
          rw [← heq, dyadInv_dyad]
        exact absurd hinv (hV5 i x hmem hpos (heq ▸ hlo))
    v6 := fun i hmem hv =>
      let ⟨x, htwo⟩ := hw.v6 i hmem hv
      ⟨x, defTwoPaths_of_extends htwo hext⟩
    v7 := fun i q hmem hq1 hv k hk => by
      rw [wordsAtLen_append_false]
      exact hw.v7 i q hmem hq1 hv k hk }

/-- Core criterion for appending `true` to preserve `t`-validity. -/
theorem isValid_append_true_core {t : ReqTable} {w : PartialOracle}
    (hw : IsValid t w)
    (hV1 : ∀ i x y, 1 ≤ i → dyadInv w.length = codeword i x y →
      evalF (toOracle (w ++ [true])) i x = y ∧ y ∈ K_lang (toOracle (w ++ [true])))
    (hV3 : ∀ (i j p : ℕ), i ≠ j → Sum.inr (i, j) ∈ t.dom → IsPrimeMod4Three p →
      t.val (.inr (i, j)) = -(p : ℤ) →
      ∀ k ≥ 1, (dyadInv w.length).length = p ^ k → (wordsAtLen w (p ^ k)).card = 0)
    (hV7 : ∀ (i q : ℕ), Sum.inr (i, i) ∈ t.dom → IsPrimeMod4One q →
      t.val (.inr (i, i)) = -(q : ℤ) →
      ∀ k ≥ 1, (dyadInv w.length).length = q ^ k → (wordsAtLen w (q ^ k)).card = 0) :
    IsValid t (w ++ [true]) := by
  have hext : Extends w (w ++ [true]) := extends_append w [true]
  have hmem_z : dyadInv w.length ∈ toOracle (w ++ [true]) := mem_toOracle_append_self w
  refine {
    v1 := fun i x y hi hc => by
      have hle : dyad (codeword i x y) < (w ++ [true]).length := by
        by_contra hge
        exact toOracle_eq_false_of_le (Nat.le_of_not_lt hge) hc
      simp only [List.length_append, List.length_singleton] at hle
      by_cases hlt : dyad (codeword i x y) < w.length
      · have hcw : codeword i x y ∈ toOracle w := (toOracle_mem_iff_of_extends hext hlt).mp hc
        obtain ⟨heval_w, hy_w⟩ := hw.v1 i x y hi hcw
        obtain ⟨hdef_w, _, _⟩ := claim7_partial (le_of_lt hlt)
        have heval_eq := (transducerDefined_of_extends hdef_w hext).2
        have hdyad_y : dyad y ≤ w.length :=
          le_of_lt (lt_of_lt_of_le (dyad_target_lt_codeword i x y) (le_of_lt hlt))
        have hy_ext := (lemma5_mem_K_iff_partial hdyad_y
          (totalExtends_of_extends hext (totalExtends_toOracle _))).mpr hy_w
        exact ⟨heval_eq.trans heval_w, hy_ext⟩
      · have heq : dyad (codeword i x y) = w.length := by omega
        have hinv : dyadInv w.length = codeword i x y := by rw [← heq, dyadInv_dyad]
        exact hV1 i x y hi hinv
    v2 := fun i j hij hmem hv =>
      let ⟨x, h1, h2⟩ := hw.v2 i j hij hmem hv
      ⟨x, defAccepts_of_extends h1 hext, defAccepts_of_extends h2 hext⟩
    v3 := fun i j p hij hmem hp3 hv k hk => by
      rw [wordsAtLen_append_true]
      obtain ⟨hle, heq⟩ := hw.v3 i j p hij hmem hp3 hv k hk
      have hnotmem : dyadInv w.length ∉ wordsAtLen w (p ^ k) := by
        intro hm
        have hmem := (mem_wordsAtLen.mp hm).2
        exact toOracle_eq_false_of_le (by rw [dyad_dyadInv]) hmem
      split_ifs with hlen
      · have hzero := hV3 i j p hij hmem hp3 hv k hk hlen
        rw [Finset.card_insert_of_notMem hnotmem, hzero]
        exact ⟨le_rfl, fun _ => rfl⟩
      · refine ⟨hle, fun hwlen => ?_⟩
        simp only [List.length_append, List.length_singleton] at hwlen
        by_cases hprev : 2 ^ (p ^ k + 1) - 1 ≤ w.length
        · exact heq hprev
        · have hpos : 2 ≤ 2 ^ (p ^ k + 1) := by
            calc 2 = 2 ^ 1 := rfl
              _ ≤ 2 ^ (p ^ k + 1) := Nat.pow_le_pow_right (by omega) (Nat.succ_pos _)
          have hweq : w.length = 2 ^ (p ^ k + 1) - 2 := by omega
          have hz : dyadInv w.length = List.replicate (p ^ k) true := by
            rw [hweq, ← dyad_replicate_true, dyadInv_dyad]
          exact absurd (by rw [hz, List.length_replicate]) hlen
    v4 := fun i hmem hv => by
      obtain ⟨x, hdef, hnotK⟩ := hw.v4 i hmem hv
      obtain ⟨hdef', heval'⟩ := transducerDefined_of_extends hdef hext
      exact ⟨x, hdef', fun v hv' => by rw [heval']; exact hnotK v (extends_trans hext hv')⟩
    v5 := fun i x hmem hpos hlo hhi => by
      simp only [List.length_append, List.length_singleton] at hhi
      by_cases hlt : dyad (codeword i x (evalF (toOracle (w ++ [true])) i x)) < w.length
      · have hdef_w : TransducerDefined w i x := by
          intro q hq
          have h1 : q.length < (codeword i x (evalF (toOracle (w ++ [true])) i x)).length := by
            have := length_mem_queriesF_le hq
            have := claim7_codeword_bounds i x (evalF (toOracle (w ++ [true])) i x)
            omega
          exact lt_of_lt_of_le (dyad_lt_of_length_lt h1) (le_of_lt hlt)
        have heval_eq := (transducerDefined_of_extends hdef_w hext).2
        rw [heval_eq] at hlo hlt ⊢
        exact (toOracle_mem_iff_of_extends hext hlt).mpr (hw.v5 i x hmem hpos hlo hlt)
      · have heq : dyad (codeword i x (evalF (toOracle (w ++ [true])) i x)) = w.length := by omega
        have hinv : codeword i x (evalF (toOracle (w ++ [true])) i x) = dyadInv w.length := by
          rw [← heq, dyadInv_dyad]
        rwa [hinv]
    v6 := fun i hmem hv =>
      let ⟨x, htwo⟩ := hw.v6 i hmem hv
      ⟨x, defTwoPaths_of_extends htwo hext⟩
    v7 := fun i q hmem hq1 hv k hk => by
      rw [wordsAtLen_append_true]
      have hnotmem : dyadInv w.length ∉ wordsAtLen w (q ^ k) := by
        intro hm
        exact toOracle_eq_false_of_le (by rw [dyad_dyadInv]) (mem_wordsAtLen.mp hm).2
      split_ifs with hlen
      · rw [Finset.card_insert_of_notMem hnotmem, hV7 i q hmem hq1 hv k hk hlen]
      · exact hw.v7 i q hmem hq1 hv k hk }

/-- **Claim 10.2(a)**: if `|z|` is odd and not `p^k` for any `-p ∈ ran(t)`, `k ≥ 1`, then BOTH
`w ++ [false]` and `w ++ [true]` are `t`-valid. -/
theorem oneBitExt_a {t : ReqTable} {w : PartialOracle} (hw : IsValid t w)
    (hodd : (dyadInv w.length).length % 2 = 1)
    (hnp : ∀ p k, t.hasNegPrime p → 1 ≤ k → (dyadInv w.length).length ≠ p ^ k) :
    IsValid t (w ++ [false]) ∧ IsValid t (w ++ [true]) := by
  have hncw : ∀ i x y, dyadInv w.length ≠ codeword i x y := by
    intro i x y heq
    have hev := even_length_codeword i x y
    rw [← heq] at hev
    obtain ⟨m, hm⟩ := hev
    omega
  constructor
  · refine isValid_append_false_core hw (fun i j p _ hmem _ hv k hk hrep => ?_)
      (fun i x _ _ _ => hncw i x _)
    have hlen : (dyadInv w.length).length = p ^ k := by rw [hrep, List.length_replicate]
    exact absurd hlen (hnp p k ⟨.inr (i, j), hmem, hv⟩ hk)
  · refine isValid_append_true_core hw (fun i x y _ heq => absurd heq (hncw i x y))
      (fun i j p _ hmem _ hv k hk hlen =>
        absurd hlen (hnp p k ⟨.inr (i, j), hmem, hv⟩ hk))
      (fun i q hmem _ hv k hk hlen =>
        absurd hlen (hnp q k ⟨.inr (i, i), hmem, hv⟩ hk))

/-- **Claim 10.2(b)**: if `|z| = p^k` (`p ∈ ℙ₃`, `-p ∈ ran(t)`, `k ≥ 1`), `z ≠ 1^{p^k}`, and
`wordsAtLen w (p^k) = ∅`, then BOTH `w ++ [false]` and `w ++ [true]` are `t`-valid. -/
theorem oneBitExt_b {t : ReqTable} {w : PartialOracle} (hw : IsValid t w)
    {p k : ℕ} (hp3 : IsPrimeMod4Three p) (_hpt : t.hasNegPrime p) (hk : 1 ≤ k)
    (hlen : (dyadInv w.length).length = p ^ k)
    (hne : dyadInv w.length ≠ List.replicate (p ^ k) true)
    (hempty : wordsAtLen w (p ^ k) = ∅) :
    IsValid t (w ++ [false]) ∧ IsValid t (w ++ [true]) := by
  have hp_odd : p % 2 = 1 := by have := hp3.mod_four; omega
  have hncw : ∀ i x y, dyadInv w.length ≠ codeword i x y := fun i x y heq =>
    claim7_codeword_ne_prime_pow i x y hp_odd (by rw [← heq, hlen])
  constructor
  · refine isValid_append_false_core hw (fun i j p' _ _ hp'3 _ k' _ hrep => ?_)
      (fun i x _ _ _ => hncw i x _)
    have hlen' : p ^ k = p' ^ k' := by rw [← hlen, hrep, List.length_replicate]
    obtain ⟨rfl, rfl⟩ := prime_pow_eq_iff hp3.prime hp'3.prime hk hlen'
    exact absurd hrep hne
  · refine isValid_append_true_core hw (fun i x y _ heq => absurd heq (hncw i x y))
      (fun i j p' _ _ hp'3 _ k' _ hlen' => ?_)
      (fun i q _ hq1 _ k' _ hlen' => ?_)
    · rw [hlen] at hlen'
      obtain ⟨rfl, rfl⟩ := prime_pow_eq_iff hp3.prime hp'3.prime hk hlen'
      simp [hempty]
    · rw [hlen] at hlen'
      obtain ⟨hpeq, _⟩ := prime_pow_eq_iff hp3.prime hq1.prime hk hlen'
      exact absurd hpeq.symm (hq1.ne_mod4Three hp3)

/-- **Claim 10.2(c)**: if `z = 1^{p^k}` (`p ∈ ℙ₃`, `-p ∈ ran(t)`, `k ≥ 1`) and
`wordsAtLen w (p^k) = ∅`, then `w ++ [true]` is `t`-valid. -/
theorem oneBitExt_c {t : ReqTable} {w : PartialOracle} (hw : IsValid t w)
    {p k : ℕ} (hp3 : IsPrimeMod4Three p) (_hpt : t.hasNegPrime p) (hk : 1 ≤ k)
    (hz : dyadInv w.length = List.replicate (p ^ k) true)
    (hempty : wordsAtLen w (p ^ k) = ∅) :
    IsValid t (w ++ [true]) := by
  have hlen : (dyadInv w.length).length = p ^ k := by rw [hz, List.length_replicate]
  have hp_odd : p % 2 = 1 := by have := hp3.mod_four; omega
  have hncw : ∀ i x y, dyadInv w.length ≠ codeword i x y := fun i x y heq =>
    claim7_codeword_ne_prime_pow i x y hp_odd (by rw [← heq, hlen])
  refine isValid_append_true_core hw (fun i x y _ heq => absurd heq (hncw i x y))
    (fun i j p' _ _ hp'3 _ k' _ hlen' => ?_)
    (fun i q _ hq1 _ k' _ hlen' => ?_)
  · rw [hlen] at hlen'
    obtain ⟨rfl, rfl⟩ := prime_pow_eq_iff hp3.prime hp'3.prime hk hlen'
    simp [hempty]
  · rw [hlen] at hlen'
    obtain ⟨hpeq, _⟩ := prime_pow_eq_iff hp3.prime hq1.prime hk hlen'
    exact absurd hpeq.symm (hq1.ne_mod4Three hp3)

/-- **Claim 10.2(d)**: if `|z| = q^k` (`q ∈ ℙ₁`, `-q ∈ ran(t)`, `k ≥ 1`) and
`wordsAtLen w (q^k) = ∅`, then BOTH `w ++ [false]` and `w ++ [true]` are `t`-valid. -/
theorem oneBitExt_d {t : ReqTable} {w : PartialOracle} (hw : IsValid t w)
    {q k : ℕ} (hq1 : IsPrimeMod4One q) (_hqt : t.hasNegPrime q) (hk : 1 ≤ k)
    (hlen : (dyadInv w.length).length = q ^ k)
    (hempty : wordsAtLen w (q ^ k) = ∅) :
    IsValid t (w ++ [false]) ∧ IsValid t (w ++ [true]) := by
  have hq_odd : q % 2 = 1 := by have := hq1.mod_four; omega
  have hncw : ∀ i x y, dyadInv w.length ≠ codeword i x y := fun i x y heq =>
    claim7_codeword_ne_prime_pow i x y hq_odd (by rw [← heq, hlen])
  constructor
  · refine isValid_append_false_core hw (fun i j p' _ _ hp'3 _ k' _ hrep => ?_)
      (fun i x _ _ _ => hncw i x _)
    have hlen' : q ^ k = p' ^ k' := by rw [← hlen, hrep, List.length_replicate]
    obtain ⟨hpeq, _⟩ := prime_pow_eq_iff hq1.prime hp'3.prime hk hlen'
    exact absurd hpeq (hq1.ne_mod4Three hp'3)
  · refine isValid_append_true_core hw (fun i x y _ heq => absurd heq (hncw i x y))
      (fun i j p' _ _ hp'3 _ k' _ hlen' => ?_)
      (fun i q' _ hq'1 _ k' _ hlen' => ?_)
    · rw [hlen] at hlen'
      obtain ⟨hpeq, _⟩ := prime_pow_eq_iff hq1.prime hp'3.prime hk hlen'
      exact absurd hpeq (hq1.ne_mod4Three hp'3)
    · rw [hlen] at hlen'
      obtain ⟨rfl, rfl⟩ := prime_pow_eq_iff hq1.prime hq'1.prime hk hlen'
      simp [hempty]

/-- **Claim 10.2(e)**: if `SoundPosF t w₀`, `w ⊒ w₀` is `t`-valid, `z = c(i, x, y)`,
`0 < t(i) ≤ dyad z`, and `F_i^w(x) = y`, then `w ++ [true]` is `t`-valid and `F_i^{w1}(x) = y`. -/
theorem oneBitExt_e {t : ReqTable} {w₀ w : PartialOracle}
    (hsound : SoundPosF t w₀) (hw : IsValid t w) (hw₀ : Extends w₀ w)
    {i : ℕ} {x y : List Bool} (hmem : Sum.inl i ∈ t.dom) (hpos : 0 < t.val (.inl i))
    (hlo : (t.val (.inl i)).toNat ≤ w.length)
    (hz : dyadInv w.length = codeword i x y)
    (heval : evalF (toOracle w) i x = y) :
    IsValid t (w ++ [true]) ∧ evalF (toOracle (w ++ [true])) i x = y := by
  have hext : Extends w (w ++ [true]) := extends_append w [true]
  have hdyad_cw : dyad (codeword i x y) = w.length := by rw [← hz, dyad_dyadInv]
  obtain ⟨hdef_w, _, _⟩ := claim7_partial (le_of_eq hdyad_cw)
  have heval_ext : evalF (toOracle (w ++ [true])) i x = y :=
    (transducerDefined_of_extends hdef_w hext).2.trans heval
  have hyK : y ∈ K_lang (toOracle (w ++ [true])) :=
    hsound i x y hmem hpos w hw hw₀ hdyad_cw hlo heval (w ++ [true]) hext
  refine ⟨isValid_append_true_core hw (fun i' x' y' _ heq => ?_)
      (fun i' j' p' _ _ hp'3 _ k' _ hlen' => ?_)
      (fun i' q' _ hq'1 _ k' _ hlen' => ?_), heval_ext⟩
  · rw [hz] at heq
    obtain ⟨rfl, rfl, rfl⟩ := claim7_codeword_inj heq
    exact ⟨heval_ext, hyK⟩
  · exact absurd (by rw [← hz, hlen'])
      (claim7_codeword_ne_prime_pow i x y (by have := hp'3.mod_four; omega))
  · exact absurd (by rw [← hz, hlen'])
      (claim7_codeword_ne_prime_pow i x y (by have := hq'1.mod_four; omega))

/-- **Claim 10.2(f)**: if `z` is neither an empty `1^{p^k}` for `-p ∈ ran(t)` (`p ∈ ℙ₃`) nor a
triggered `c(i, x, F_i^w(x))` with `0 < t(i) ≤ dyad z`, then `w ++ [false]` is `t`-valid. -/
theorem oneBitExt_f {t : ReqTable} {w : PartialOracle} (hw : IsValid t w)
    (hnot_c : ∀ p k, IsPrimeMod4Three p → t.hasNegPrime p → 1 ≤ k →
      dyadInv w.length = List.replicate (p ^ k) true → wordsAtLen w (p ^ k) ≠ ∅)
    (hnot_e : ∀ i x, Sum.inl i ∈ t.dom → 0 < t.val (.inl i) →
      (t.val (.inl i)).toNat ≤ w.length →
      dyadInv w.length ≠ codeword i x (evalF (toOracle w) i x)) :
    IsValid t (w ++ [false]) := by
  refine isValid_append_false_core hw (fun i j p hij hmem hp3 hv k hk hrep => ?_) hnot_e
  have hne := hnot_c p k hp3 ⟨.inr (i, j), hmem, hv⟩ hk hrep
  have hle := (hw.v3 i j p hij hmem hp3 hv k hk).1
  have hpos : 0 < (wordsAtLen w (p ^ k)).card :=
    Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
  omega

/-- **Claim 10.2 (existence)**: under `SoundPosF t w₀`, every `t`-valid `w ⊒ w₀` admits a one-bit
`t`-valid extension `w ++ [b]`. -/
theorem exists_oneBitExt {t : ReqTable} {w₀ w : PartialOracle}
    (hsound : SoundPosF t w₀) (hw : IsValid t w) (hw₀ : Extends w₀ w) :
    ∃ b : Bool, IsValid t (w ++ [b]) := by
  by_cases hc : ∃ p k, IsPrimeMod4Three p ∧ t.hasNegPrime p ∧ 1 ≤ k ∧
      dyadInv w.length = List.replicate (p ^ k) true ∧ wordsAtLen w (p ^ k) = ∅
  · obtain ⟨p, k, hp3, hpt, hk, hz, hempty⟩ := hc
    exact ⟨true, oneBitExt_c hw hp3 hpt hk hz hempty⟩
  · by_cases he : ∃ i x, Sum.inl i ∈ t.dom ∧ 0 < t.val (.inl i) ∧
        (t.val (.inl i)).toNat ≤ w.length ∧
        dyadInv w.length = codeword i x (evalF (toOracle w) i x)
    · obtain ⟨i, x, hmem, hpos, hlo, hz⟩ := he
      exact ⟨true, (oneBitExt_e hsound hw hw₀ hmem hpos hlo hz rfl).1⟩
    · refine ⟨false, oneBitExt_f hw ?_ ?_⟩
      · intro p k hp3 hpt hk hz hempty
        exact hc ⟨p, k, hp3, hpt, hk, hz, hempty⟩
      · intro i x hmem hpos hlo hz
        exact he ⟨i, x, hmem, hpos, hlo, hz⟩

/-- Multi-bit valid extension: under `SoundPosF t w₀`, any `t`-valid `w ⊒ w₀` can be extended to
any desired length `L ≥ w.length`. -/
theorem exists_valid_ext_of_len {t : ReqTable} {w₀ w : PartialOracle}
    (hsound : SoundPosF t w₀) (hw : IsValid t w) (hw₀ : Extends w₀ w)
    {L : ℕ} (hL : w.length ≤ L) :
    ∃ v : PartialOracle, Extends w v ∧ v.length = L ∧ IsValid t v := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hL
  induction d with
  | zero => exact ⟨w, extends_refl w, rfl, hw⟩
  | succ d ih =>
    obtain ⟨v, hwv, hvlen, hv⟩ := ih (Nat.le_add_right _ _)
    obtain ⟨b, hvb⟩ := exists_oneBitExt hsound hv (extends_trans hw₀ hwv)
    exact ⟨v ++ [b], extends_trans hwv (extends_append v [b]), by simp [hvlen]; omega, hvb⟩

end Papers.lipics_mfcs_2019_47
