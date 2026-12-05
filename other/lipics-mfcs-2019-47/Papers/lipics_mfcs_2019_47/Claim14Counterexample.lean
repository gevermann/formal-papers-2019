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

public import Papers.lipics_mfcs_2019_47.MainTheorem
import CslibFrontier.Computability.Complexity.Classes.Oracle.Closure
import CslibFrontier.Computability.Complexity.Classes.Oracle.QueryBit
import CslibFrontier.Computability.Complexity.Classes.SharpP.Oracle
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Counterexample to Literal Claim 14 and Non-Vacuity Witnesses

This module constructs a compiling counterexample (`claim14_literal_counterexample`) under
standard Lean axioms demonstrating that literal Claim 14 of Dose (MFCS 2019) fails when
`t' = t_s.erase (.inr (i, j))` retains a positive requirement `t_s(i') > 0` introduced after
`taskIdx (.pair i j)` whose machine `F_{i'}` relies on the `V3` cardinality-at-most-1 invariant at
lengths `p^k`. Replacing `t'` by `t_{s'-1}` and enlarging the query closure to `Q_full` (as proved
in `QueryClosure.lean` and `DiagonalizationStep.lean`) repairs the gap and proves Theorem 6
unconditionally.

We also record concrete non-vacuity witnesses (`theorem6_nonvacuity`) showing that `NP^{oracleO}`,
`DisjNP^{oracleO}`, and `UP^{oracleO}` are genuinely inhabited on the constructed oracle `oracleO`.

## Main results

* `claim14_literal_counterexample`: disproof of the literal `t' = t_s.erase (.inr (i, j))` form of
  Claim 14 under all standing and local hypotheses of the construction.
* `theorem6_nonvacuity`: non-vacuity witnesses on `oracleO`.
-/

public section

namespace Papers.lipics_mfcs_2019_47

open Cslib Cslib.Complexity Turing.MultiTapeTM

/-! ### Polynomial-time 2-tuple projections -/

private def isPair (x : List Bool) : Bool :=
  match tupleDecode x with
  | some [_, _] => true
  | _ => false

private def fstPair (x : List Bool) : List Bool :=
  match tupleDecode x with
  | some [z₁, _] => z₁
  | _ => []

private def sndPair (x : List Bool) : List Bool :=
  match tupleDecode x with
  | some [_, z₂] => z₂
  | _ => []

private theorem isPair_pair2 (z₁ z₂ : List Bool) : isPair (pair2 z₁ z₂) = true := by
  simp [isPair, pair2_eq, tupleDecode_tupleEncode]

private theorem fstPair_pair2 (z₁ z₂ : List Bool) : fstPair (pair2 z₁ z₂) = z₁ := by
  simp [fstPair, pair2_eq, tupleDecode_tupleEncode]

private theorem sndPair_pair2 (z₁ z₂ : List Bool) : sndPair (pair2 z₁ z₂) = z₂ := by
  simp [sndPair, pair2_eq, tupleDecode_tupleEncode]

private theorem isPair_nil : isPair [] = false := by
  unfold isPair
  cases h : tupleDecode [] with
  | none => rfl
  | some xs =>
    match xs with
    | [z₁, z₂] =>
      have hnil := tupleDecode_eq_some_iff.mp h
      have hlen := congrArg List.length hnil
      rw [← pair2_eq, length_pair2] at hlen
      simp at hlen
    | [] | [_] | _ :: _ :: _ :: _ => rfl

private theorem computableInPolyTime_isPair :
    ComputableInPolyTime isPair encBits encBool := by
  have hlen2 : ComputableInPolyTime (fun xs : List (List Bool) => decide (xs.length = 2))
      (encList encBits) encBool :=
    ComputableInPolyTime.decide_eq' (ComputableInPolyTime.length_list encBits)
      (ComputableInPolyTime.const 2)
  refine (ComputableInPolyTime.optionElimWithInput
    (body := fun (_ : List Bool) (xs : List (List Bool)) => decide (xs.length = 2))
    computableInPolyTime_tupleDecode (ComputableInPolyTime.const false)
    (hlen2.comp (ComputableInPolyTime.snd _ _))).of_enc_eq fun x => ?_
  unfold isPair
  cases tupleDecode x with
  | none => rfl
  | some xs =>
    match xs with
    | [_, _] => rfl
    | [] | [_] | _ :: _ :: _ :: _ => simp

private theorem computableInPolyTime_fstPair :
    ComputableInPolyTime fstPair encBits encBits := by
  let extract : List (List Bool) → List Bool := fun xs =>
    if decide (xs.length = 2) then xs.getD 0 [] else []
  have hextract : ComputableInPolyTime extract (encList encBits) encBits := by
    have hlen2 : ComputableInPolyTime (fun xs : List (List Bool) => decide (xs.length = 2))
        (encList encBits) encBool :=
      ComputableInPolyTime.decide_eq' (ComputableInPolyTime.length_list encBits)
        (ComputableInPolyTime.const 2)
    have hget0 : ComputableInPolyTime (fun xs : List (List Bool) => xs.getD 0 [])
        (encList encBits) encBits :=
      (ComputableInPolyTime.listGetD (encA := encBits) []).comp
        (ComputableInPolyTime.id'.prod (ComputableInPolyTime.const 0))
    exact hlen2.ite hget0 (ComputableInPolyTime.const [])
  refine (ComputableInPolyTime.optionElimWithInput
    (body := fun (_ : List Bool) (xs : List (List Bool)) => extract xs)
    computableInPolyTime_tupleDecode (ComputableInPolyTime.const [])
    (hextract.comp (ComputableInPolyTime.snd _ _))).of_enc_eq fun x => ?_
  unfold fstPair extract
  cases tupleDecode x with
  | none => rfl
  | some xs =>
    match xs with
    | [_, _] => rfl
    | [] | [_] | _ :: _ :: _ :: _ => simp

private theorem computableInPolyTime_sndPair :
    ComputableInPolyTime sndPair encBits encBits := by
  let extract : List (List Bool) → List Bool := fun xs =>
    if decide (xs.length = 2) then xs.getD 1 [] else []
  have hextract : ComputableInPolyTime extract (encList encBits) encBits := by
    have hlen2 : ComputableInPolyTime (fun xs : List (List Bool) => decide (xs.length = 2))
        (encList encBits) encBool :=
      ComputableInPolyTime.decide_eq' (ComputableInPolyTime.length_list encBits)
        (ComputableInPolyTime.const 2)
    have hget1 : ComputableInPolyTime (fun xs : List (List Bool) => xs.getD 1 [])
        (encList encBits) encBits :=
      (ComputableInPolyTime.listGetD (encA := encBits) []).comp
        (ComputableInPolyTime.id'.prod (ComputableInPolyTime.const 1))
    exact hlen2.ite hget1 (ComputableInPolyTime.const [])
  refine (ComputableInPolyTime.optionElimWithInput
    (body := fun (_ : List Bool) (xs : List (List Bool)) => extract xs)
    computableInPolyTime_tupleDecode (ComputableInPolyTime.const [])
    (hextract.comp (ComputableInPolyTime.snd _ _))).of_enc_eq fun x => ?_
  unfold sndPair extract
  cases tupleDecode x with
  | none => rfl
  | some xs =>
    match xs with
    | [_, _] => rfl
    | [] | [_] | _ :: _ :: _ :: _ => simp

/-! ### Component lemmas for the literal Claim 14 counterexample -/

private theorem not_hasNegPrime_erase_of_eq {t : ReqTable} {i j p : ℕ}
    (hmem : Sum.inr (i, j) ∈ t.dom) (hp : p ≠ 0) (hval : t.val (.inr (i, j)) = -(p : ℤ)) :
    ¬(t.erase (.inr (i, j))).hasNegPrime p := by
  intro h
  obtain ⟨k, hk_dom, hk_val⟩ := ReqTable.hasNegPrime_iff.mp h
  rw [ReqTable.erase_dom] at hk_dom
  obtain ⟨hne, hk_t⟩ := Finset.mem_erase.mp hk_dom
  simp only [ReqTable.erase_val, hne, ↓reduceIte] at hk_val
  have hneg : t.val k ≠ 0 := by omega
  exact hne (t.inj_on_supp k hk_t (.inr (i, j)) hmem hneg (hk_val.trans hval.symm))

private theorem dyad_replicate_false_mod_two {n : ℕ} (hn : 1 ≤ n) :
    dyad (List.replicate n false) % 2 = 1 := by
  rw [dyad_replicate_false]
  have h2 : 2 ∣ 2 ^ n := dvd_pow_self 2 (by omega)
  have hpos : 2 ≤ 2 ^ n := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hn
  omega

private theorem dyad_replicate_true_mod_two (n : ℕ) :
    dyad (List.replicate n true) % 2 = 0 := by
  rw [dyad_replicate_true]
  have h2 : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
  have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  omega

private theorem exists_offdiag_negPrime :
    ∃ (i₁ j₁ p : ℕ), 1 ≤ i₁ ∧ 1 ≤ j₁ ∧ i₁ ≠ j₁ ∧ IsPrimeMod4Three p ∧
      Sum.inr (i₁, j₁) ∈ (tStage (taskIdx (.pair i₁ j₁) + 1)).dom ∧
      (tStage (taskIdx (.pair i₁ j₁) + 1)).val (.inr (i₁, j₁)) = -(p : ℤ) := by
  let progReject : List Bool × List Bool → WordQueryComp Unit Bool := fun _ =>
    (fun _ => false) <$> queryBit []
  have hcertReject : Probability.IsOraclePPTOn (encPair encBits encBits) encBool
      (fun p => OracleComp.interpret ProbOracleComp.query (progReject p)) := by
    simp only [progReject, OracleComp.interpret_map]
    exact (isOraclePPTOn_queryBit (ComputableInPolyTime.const [])).map
      (ComputableInPolyTime.const false)
  obtain ⟨i₁, _, hi₁_pos, hMi₁⟩ := exists_index_M_of_oracleProgram hcertReject 1
  have hMi₁_rej : ∀ (O : Set (List Bool)) (x : List Bool), ¬MAccepts O i₁ x := by
    intro O x hacc
    have h := (hMi₁ O x).mp hacc
    simp [progReject, OracleComp.interpret_map, interpret_queryBit] at h
  let j₁ : ℕ := i₁ + 1
  have hj₁_pos : 1 ≤ j₁ := by omega
  have hij : i₁ ≠ j₁ := by omega
  let s₁ : ℕ := taskIdx (.pair i₁ j₁) + 1
  have hmem_p1 : Sum.inr (i₁, j₁) ∈ (tStage s₁).dom :=
    ((tStage_dom_iff s₁).2 i₁ j₁).mpr ⟨hi₁_pos, hj₁_pos, Nat.lt_succ_self _⟩
  have hval_ne0 : (tStage s₁).val (.inr (i₁, j₁)) ≠ 0 := by
    intro h0
    obtain ⟨x, hx1, _⟩ := (isValid_stage s₁).v2 i₁ j₁ hij hmem_p1 h0
    obtain ⟨w, hw⟩ := defAccepts_iff.mp hx1
    exact hMi₁_rej (toOracle (wStage s₁)) x
      ((mAccepts_iff _ _ _).mpr ⟨w, (defAcceptsPath_congr_total hw (totalExtends_toOracle _)).1⟩)
  obtain ⟨p, hp3, hp_val⟩ : ∃ p, IsPrimeMod4Three p ∧
      (tStage s₁).val (.inr (i₁, j₁)) = -(p : ℤ) :=
    ((tStage s₁).range_offdiag i₁ j₁ hij hmem_p1).resolve_left hval_ne0
  exact ⟨i₁, j₁, p, hi₁_pos, hj₁_pos, hij, hp3, hmem_p1, hp_val⟩

private theorem exists_pair_anti_machine :
    ∃ a : ℕ, 1 ≤ a ∧ ∀ (D : Set (List Bool)) (x : List Bool),
      MAccepts D a x ↔ (isPair x = true → ¬(fstPair x ∈ D ∧ sndPair x ∈ D)) := by
  let progA : List Bool × List Bool → WordQueryComp Unit Bool := fun p => do
    let b₁ ← queryBit (fstPair p.1)
    (fun b₂ => !(isPair p.1 && b₁ && b₂)) <$> queryBit (sndPair p.1)
  have hcertA : Probability.IsOraclePPTOn (encPair encBits encBits) encBool
      (fun p => OracleComp.interpret ProbOracleComp.query (progA p)) := by
    let P := List Bool × List Bool
    let encP : P ↪ List Bool := encPair encBits encBits
    have hfirst : Probability.IsOraclePPTOn encP encBool
        (fun p => OracleComp.interpret ProbOracleComp.query (queryBit (fstPair p.1))) :=
      isOraclePPTOn_queryBit (computableInPolyTime_fstPair.comp (ComputableInPolyTime.fst _ _))
    have hsec_q : Probability.IsOraclePPTOn (encPair encP encBool) encBool
        (fun q => OracleComp.interpret ProbOracleComp.query (queryBit (sndPair q.1.1))) :=
      isOraclePPTOn_queryBit (computableInPolyTime_sndPair.comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
    have hpost : ComputableInPolyTime
        (fun pair : (P × Bool) × Bool => !(isPair pair.1.1.1 && pair.1.2 && pair.2))
        (encPair (encPair encP encBool) encBool) encBool := by
      have hisP : ComputableInPolyTime (fun pair : (P × Bool) × Bool => isPair pair.1.1.1)
          (encPair (encPair encP encBool) encBool) encBool :=
        computableInPolyTime_isPair.comp
          ((ComputableInPolyTime.fst _ _).comp
            ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
      have hb1 : ComputableInPolyTime (fun pair : (P × Bool) × Bool => pair.1.2)
          (encPair (encPair encP encBool) encBool) encBool :=
        (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
      have hb2 : ComputableInPolyTime (fun pair : (P × Bool) × Bool => pair.2)
          (encPair (encPair encP encBool) encBool) encBool :=
        ComputableInPolyTime.snd _ _
      exact ComputableInPolyTime.bool_not.comp
        (ComputableInPolyTime.bool_and.comp
          ((ComputableInPolyTime.bool_and.comp (hisP.prod hb1)).prod hb2))
    simpa only [progA, OracleComp.interpret_bind, OracleComp.interpret_map] using
      hfirst.bind_with (hsec_q.map_with hpost)
  obtain ⟨a, _, ha_pos, hMa⟩ := exists_index_M_of_oracleProgram hcertA 1
  refine ⟨a, ha_pos, fun D x => ?_⟩
  rw [hMa D x]
  change (!(isPair x &&
      OracleComp.interpret (m := Id) (languageOracle D) (queryBit (fstPair x)) &&
      OracleComp.interpret (m := Id) (languageOracle D) (queryBit (sndPair x)))) = true ↔ _
  rw [interpret_queryBit, interpret_queryBit]
  cases isPair x <;> simp [not_and, imp_iff_not_or]

private def mkKWord (a : ℕ) (x : List Bool) : List Bool :=
  pair3 (List.replicate a false) (List.replicate (x.length ^ a + a) false) x

private theorem exists_counter_transducer {i₁ j₁ p a : ℕ}
    (hij : i₁ ≠ j₁) (hp3 : IsPrimeMod4Three p) (ha_pos : 1 ≤ a)
    (hmem_p1 : Sum.inr (i₁, j₁) ∈ (tStage (taskIdx (.pair i₁ j₁) + 1)).dom)
    (hp_val : (tStage (taskIdx (.pair i₁ j₁) + 1)).val (.inr (i₁, j₁)) = -(p : ℤ))
    (hMa_spec : ∀ (D : Set (List Bool)) (x : List Bool),
      MAccepts D a x ↔ (isPair x = true → ¬(fstPair x ∈ D ∧ sndPair x ∈ D))) :
    ∃ i' : ℕ, 1 ≤ i' ∧
      taskIdx (.pair i₁ j₁) + 1 ≤ taskIdx (.f i') ∧
      Sum.inl i' ∈ (tStage (taskIdx (.f i') + 1)).dom ∧
      0 < (tStage (taskIdx (.f i') + 1)).val (.inl i') ∧
      (∀ (D : Set (List Bool)) (z z' : List Bool) (k : ℕ),
        z ≠ z' → 1 ≤ k → z.length = p ^ k → z'.length = p ^ k →
        evalF D i' (pair2 z z') = mkKWord a (pair2 z z')) := by
  classical
  have hp_ge2 : 2 ≤ p := by have := hp3.ge_three; omega
  let s₁ : ℕ := taskIdx (.pair i₁ j₁) + 1
  let fCounter (x : List Bool) : List Bool :=
    if isPair x && decide (fstPair x ≠ sndPair x) &&
        decide ((fstPair x).length = (sndPair x).length) &&
        isPrimePow p (fstPair x).length then
      mkKWord a x
    else
      mkKWord a []
  have hfCounter : ComputableInPolyTime fCounter encBits encBits := by
    have hneq : ComputableInPolyTime (fun x : List Bool => decide (fstPair x ≠ sndPair x))
        encBits encBool :=
      (ComputableInPolyTime.bool_not.comp
        (ComputableInPolyTime.decide_eq' computableInPolyTime_fstPair
          computableInPolyTime_sndPair)).of_enc_eq fun x => by simp
    have hlen_eq : ComputableInPolyTime
        (fun x : List Bool => decide ((fstPair x).length = (sndPair x).length))
        encBits encBool :=
      ComputableInPolyTime.decide_eq'
        (ComputableInPolyTime.length_bits.comp computableInPolyTime_fstPair)
        (ComputableInPolyTime.length_bits.comp computableInPolyTime_sndPair)
    have hpp : ComputableInPolyTime
        (fun x : List Bool => isPrimePow p (fstPair x).length) encBits encBool :=
      (computableInPolyTime_isPrimePow p).comp
        (ComputableInPolyTime.length_bits.comp computableInPolyTime_fstPair)
    have hcond : ComputableInPolyTime
        (fun x : List Bool =>
          isPair x && decide (fstPair x ≠ sndPair x) &&
            decide ((fstPair x).length = (sndPair x).length) &&
            isPrimePow p (fstPair x).length) encBits encBool :=
      ComputableInPolyTime.bool_and.comp
        ((ComputableInPolyTime.bool_and.comp
          ((ComputableInPolyTime.bool_and.comp
            (computableInPolyTime_isPair.prod hneq)).prod hlen_eq)).prod hpp)
    have hmkK : ComputableInPolyTime (mkKWord a) encBits encBits := by
      have hclk : ComputableInPolyTime (fun x : List Bool => x.length ^ a + a) encBits encUnary :=
        ComputableInPolyTime.unary_add.comp
          (((ComputableInPolyTime.unary_pow a).comp ComputableInPolyTime.length_bits).prod
            (ComputableInPolyTime.const a))
      have h0 : ComputableInPolyTime (fun _ : List Bool => List.replicate a false)
          encBits encBits := ComputableInPolyTime.const _
      have h1 : ComputableInPolyTime (fun x : List Bool => List.replicate (x.length ^ a + a) false)
          encBits encBits := (ComputableInPolyTime.bitsReplicate false).comp hclk
      have hlist : ComputableInPolyTime
          (fun x : List Bool =>
            [List.replicate a false, List.replicate (x.length ^ a + a) false, x])
          encBits (encList encBits) :=
        (ComputableInPolyTime.cons encBits).comp
          (h0.prod ((ComputableInPolyTime.cons encBits).comp
            (h1.prod ((ComputableInPolyTime.cons encBits).comp
              (ComputableInPolyTime.id'.prod (ComputableInPolyTime.const []))))))
      exact (computableInPolyTime_tupleEncode.comp hlist).of_enc_eq fun x => by
        simp [mkKWord, pair3_eq]
    exact hcond.ite hmkK (ComputableInPolyTime.const (mkKWord a []))
  let progF : List Bool → WordQueryComp Unit (List Bool) := fun x =>
    (fun _ => fCounter x) <$> queryBit []
  have hcertF : Probability.IsOraclePPTOn encBits encBits
      (fun x => OracleComp.interpret ProbOracleComp.query (progF x)) := by
    simp only [progF, OracleComp.interpret_map]
    exact (isOraclePPTOn_queryBit (ComputableInPolyTime.const [])).map_with
      (hfCounter.comp (ComputableInPolyTime.fst _ _))
  let N_f : ℕ := (Finset.range s₁).sup (fun m => match taskEnum m with | .f i => i | _ => 0) + 1
  obtain ⟨i', hi'_ge, hi'_pos, hFi'⟩ := exists_index_evalF_of_program hcertF N_f
  have hFi'_eq : ∀ (D : Set (List Bool)) (x : List Bool), evalF D i' x = fCounter x := by
    intro D x; rw [hFi' D x]; rfl
  let s₂ : ℕ := taskIdx (.f i')
  have hs₁_le_s₂ : s₁ ≤ s₂ := by
    by_contra hlt
    have hs₂_lt : s₂ < s₁ := Nat.lt_of_not_ge hlt
    have hsup : i' ≤ (Finset.range s₁).sup
        (fun m => match taskEnum m with | .f i => i | _ => 0) := by
      have h := Finset.le_sup (f := fun m => match taskEnum m with | .f i => i | _ => 0)
        (Finset.mem_range.mpr hs₂_lt)
      rwa [taskEnum_taskIdx (Task.valid_f_iff.mpr hi'_pos)] at h
    omega
  have hmem_f2 : Sum.inl i' ∈ (tStage (s₂ + 1)).dom :=
    ((tStage_dom_iff (s₂ + 1)).1 i').mpr ⟨hi'_pos, Nat.lt_succ_self _⟩
  have hval_f2_pos : 0 < (tStage (s₂ + 1)).val (.inl i') := by
    have hge := (tStage (s₂ + 1)).range_inl i' hmem_f2
    by_contra hnot
    have h0 : (tStage (s₂ + 1)).val (.inl i') = 0 := by omega
    obtain ⟨x, _, hnotK⟩ := (isValid_stage (s₂ + 1)).v4 i' hmem_f2 h0
    have hnotK_self := hnotK (wStage (s₂ + 1)) (extends_refl _)
    rw [hFi'_eq] at hnotK_self
    apply hnotK_self
    dsimp only [fCounter]
    split_ifs with hc
    · simp only [Bool.and_eq_true, decide_eq_true_eq, isPrimePow_eq_true_iff hp_ge2] at hc
      rcases hc with ⟨⟨⟨hisp, hne⟩, hlen⟩, k₀, hk₀, hpk₀⟩
      rw [mkKWord, pair3_mem_K_lang_iff ha_pos x, hMa_spec]
      rintro _ ⟨h1, h2⟩
      have hmem1 : fstPair x ∈ wordsAtLen (wStage (s₂ + 1)) (p ^ k₀) :=
        mem_wordsAtLen.mpr ⟨hpk₀, h1⟩
      have hmem2 : sndPair x ∈ wordsAtLen (wStage (s₂ + 1)) (p ^ k₀) :=
        mem_wordsAtLen.mpr ⟨by omega, h2⟩
      have h2le : 2 ≤ (wordsAtLen (wStage (s₂ + 1)) (p ^ k₀)).card := by
        calc 2 = ({fstPair x, sndPair x} : Finset _).card := (Finset.card_pair hne).symm
          _ ≤ (wordsAtLen (wStage (s₂ + 1)) (p ^ k₀)).card :=
            Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨hmem1,
              Finset.singleton_subset_iff.mpr hmem2⟩)
      have ht_ext := tStage_mono (show s₁ ≤ s₂ + 1 by omega)
      have hcard_le := ((isValid_stage (s₂ + 1)).v3 i₁ j₁ p hij (ht_ext.dom_subset hmem_p1) hp3
        ((ht_ext.val_eq hmem_p1).trans hp_val) k₀ hk₀).1
      omega
    · rw [mkKWord, pair3_mem_K_lang_iff ha_pos [], hMa_spec]
      intro hnil; simp [isPair_nil] at hnil
  refine ⟨i', hi'_pos, hs₁_le_s₂, hmem_f2, hval_f2_pos, fun D z z' k hne hk hzl hz'l => ?_⟩
  rw [hFi'_eq]
  have hcond : (isPair (pair2 z z') && decide (fstPair (pair2 z z') ≠ sndPair (pair2 z z')) &&
      decide ((fstPair (pair2 z z')).length = (sndPair (pair2 z z')).length) &&
      isPrimePow p (fstPair (pair2 z z')).length) = true := by
    simp only [isPair_pair2, fstPair_pair2, sndPair_pair2, Bool.and_eq_true, decide_eq_true_eq,
      isPrimePow_eq_true_iff hp_ge2]
    exact ⟨⟨⟨trivial, hne⟩, by omega⟩, k, hk, hzl⟩
  simp only [fCounter, hcond, ↓reduceIte]

private theorem codeword_length_le_gamma {i₁ j₁ r i' a n : ℕ} {z z' : List Bool}
    (hi₁ : 1 ≤ i₁) (hj₁ : 1 ≤ j₁) (hi' : 1 ≤ i') (hr : max i' a + 1 ≤ r)
    (hn : 10 * 8 ^ max i' a + 10 * max i' a + 50 ≤ n)
    (hz : z.length = n) (hz' : z'.length = n) :
    (codeword i' (pair2 z z') (mkKWord a (pair2 z z'))).length ≤ gamma i₁ j₁ r n := by
  let M : ℕ := max i' a
  let C₀ : ℕ := 10 * 8 ^ M + 10 * M + 50
  let x : List Bool := pair2 z z'
  have hx_len : x.length = 4 * n + 4 := by simp [x, length_pair2, hz, hz']; omega
  have hx_le_8n : x.length ≤ 8 * n := by omega
  have hpow_i' : x.length ^ i' ≤ 8 ^ M * n ^ M := by
    calc x.length ^ i' ≤ (8 * n) ^ i' := Nat.pow_le_pow_left hx_le_8n i'
      _ ≤ (8 * n) ^ M := Nat.pow_le_pow_right (by omega) (le_max_left i' a)
      _ = 8 ^ M * n ^ M := mul_pow 8 n M
  have hpow_a : x.length ^ a ≤ 8 ^ M * n ^ M := by
    calc x.length ^ a ≤ (8 * n) ^ a := Nat.pow_le_pow_left hx_le_8n a
      _ ≤ (8 * n) ^ M := Nat.pow_le_pow_right (by omega) (le_max_right i' a)
      _ = 8 ^ M * n ^ M := mul_pow 8 n M
  have hy_len : (mkKWord a x).length = 2 * (a + (x.length ^ a + a) + x.length + 3) := by
    simp [mkKWord, length_pair3]
  have h1_le_nM : 1 ≤ n ^ M := Nat.one_le_pow M n (by omega)
  have hM1 : 1 ≤ M := le_trans hi' (le_max_left i' a)
  have hn_le_nM : n ≤ n ^ M := Nat.le_self_pow (by omega) n
  have hcw_le_C : (codeword i' x (mkKWord a x)).length ≤ C₀ * n ^ M := by
    rw [length_codeword, hy_len]
    have hi'_le_M : i' ≤ M := le_max_left i' a
    have ha_le_M : a ≤ M := le_max_right i' a
    have hstep1 : 2 * (i' + (x.length ^ i' + i') + x.length +
        2 * (a + (x.length ^ a + a) + x.length + 3) + 4) ≤
        6 * (8 ^ M * n ^ M) + 8 * M + 6 * (8 * n) + 20 := by omega
    have h8M : 1 ≤ 8 ^ M := Nat.one_le_pow M 8 (by omega)
    have ha1 : 8 * M ≤ 10 * M * n ^ M := by
      calc 8 * M = 8 * M * 1 := (mul_one _).symm
        _ ≤ 10 * M * n ^ M := Nat.mul_le_mul (by omega) h1_le_nM
    have ha2 : 20 ≤ 2 * n ^ M + 4 * (8 ^ M * n ^ M) := by
      have : 8 ≤ 8 ^ M := Nat.le_self_pow (by omega) 8
      have : 8 ≤ 8 ^ M * n ^ M := by nlinarith
      omega
    have hstep2 : 6 * (8 ^ M * n ^ M) + 8 * M + 6 * (8 * n) + 20 ≤ C₀ * n ^ M := by
      have hC_exp : C₀ * n ^ M = 10 * (8 ^ M * n ^ M) + 10 * M * n ^ M + 50 * n ^ M := by
        dsimp only [C₀]; ring
      rw [hC_exp]
      omega
    exact hstep1.trans hstep2
  have hC_le_γ : C₀ * n ^ M ≤ gamma i₁ j₁ r n := by
    rw [gamma_eq]
    have hrM : M + 1 ≤ r := hr
    have hij_ge2 : 2 ≤ i₁ + j₁ := by omega
    have hM2_le : M + 2 ≤ r * (i₁ + j₁) := by nlinarith
    have hn2 : n ^ (M + 1) ≤ n ^ (r * (i₁ + j₁)) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hpow_g : n ^ (r * (i₁ + j₁)) ≤ (n ^ r + r) ^ (i₁ + j₁) := by
      rw [pow_mul]
      exact Nat.pow_le_pow_left (Nat.le_add_right _ _) (i₁ + j₁)
    have hmul : C₀ * n ^ M ≤ n ^ (M + 1) := by
      rw [pow_succ']
      exact Nat.mul_le_mul_right (n ^ M) hn
    exact (hmul.trans (hn2.trans hpow_g)).trans (by omega)
  exact hcw_le_C.trans hC_le_γ

/-! ### Main counterexample theorem to literal Claim 14 -/

/-- **Counterexample to literal Claim 14** (`paper.md:255–272`): there exist a triple stage
`s = taskIdx (.triple i j r)` (`i ≠ j`), an odd prime `p ∈ ℙ₃` with
`(tStage s).val (.inr (i, j)) = -p`, an integer `k ≥ 1` (`n = p^k ≥ 3`,
`2^(n+1) * γ(n) < 2^(2n - 2)`), a `t_s`-valid extension `u ⊒ w_s` of length `2^n - 1`, odd
`z ∈ Σ^n` and even `z' ∈ Σ^n` (`z ≠ z'`), and lex-minimal `t_s`-valid extensions `u_z, u_{z'}` of
`u` of length `2^(γ(n) + 1) - 1` containing `z` and `z'` respectively, such that with
`t' = (tStage s).erase (.inr (i, j))` and `v = extendLevel u n {z, z'}`:
1. `v` is `t'`-valid,
2. `F_r` makes zero queries on `0^n` under both `u_z` and `u_{z'}` (so the original query
   closures `Q_orig(U_z)` and `Q_orig(U_{z'})` are empty and non-conflicting),
3. yet **no** `t'`-valid extension `v' ⊒ v` of length `2^(γ(n) + 1) - 1` exists. -/
theorem claim14_literal_counterexample :
    ∃ (s i j r p k : ℕ) (u u_z u_z' : PartialOracle) (z z' : List Bool),
      let t_s := tStage s
      let t' := t_s.erase (.inr (i, j))
      let n := p ^ k
      let γ := gamma i j r n
      let v := extendLevel u n {z, z'}
      taskEnum s = .triple i j r ∧
      1 ≤ i ∧ 1 ≤ j ∧ 1 ≤ r ∧ i ≠ j ∧
      IsPrimeMod4Three p ∧
      Sum.inr (i, j) ∈ t_s.dom ∧
      t_s.val (.inr (i, j)) = -(p : ℤ) ∧
      1 ≤ k ∧ 3 ≤ n ∧ 2 ^ (n + 1) * γ < 2 ^ (2 * n - 2) ∧
      Extends (wStage s) u ∧ u.length = 2 ^ n - 1 ∧ IsValid t_s u ∧
      z.length = n ∧ dyad z % 2 = 1 ∧
      z'.length = n ∧ dyad z' % 2 = 0 ∧
      z ≠ z' ∧
      Extends u u_z ∧ u_z.length = 2 ^ (γ + 1) - 1 ∧ IsValid t_s u_z ∧ z ∈ toOracle u_z ∧
      (∀ w : PartialOracle, w.length = 2 ^ (γ + 1) - 1 →
        (Extends u w ∧ IsValid t_s w ∧ z ∈ toOracle w) → lexKey u_z ≤ lexKey w) ∧
      Extends u u_z' ∧ u_z'.length = 2 ^ (γ + 1) - 1 ∧ IsValid t_s u_z' ∧ z' ∈ toOracle u_z' ∧
      (∀ w : PartialOracle, w.length = 2 ^ (γ + 1) - 1 →
        (Extends u w ∧ IsValid t_s w ∧ z' ∈ toOracle w) → lexKey u_z' ≤ lexKey w) ∧
      IsValid t' v ∧
      (queriesF (toOracle u_z) r (List.replicate n false) = [] ∧
        queriesF (toOracle u_z') r (List.replicate n false) = [] ∧
        ¬QuerySetsConflict u_z u_z'
          (queryClosure (stepOrig u_z n) γ ∅)
          (queryClosure (stepOrig u_z' n) γ ∅)) ∧
      ¬∃ v' : PartialOracle, Extends v v' ∧ v'.length = 2 ^ (γ + 1) - 1 ∧ IsValid t' v' := by
  classical
  obtain ⟨i₁, j₁, p, hi₁_pos, hj₁_pos, hij, hp3, hmem_p1, hp_val⟩ := exists_offdiag_negPrime
  have hp_ge3 : 3 ≤ p := hp3.ge_three
  have hp_ne0 : p ≠ 0 := by omega
  have hp_odd : p % 2 = 1 := by have := hp3.mod_four; omega
  obtain ⟨a, ha_pos, hMa_spec⟩ := exists_pair_anti_machine
  obtain ⟨i', hi'_pos, hs₁_le_s₂, hmem_f2, hval_f2_pos, hFi'_pair⟩ :=
    exists_counter_transducer hij hp3 ha_pos hmem_p1 hp_val hMa_spec
  let s₂ : ℕ := taskIdx (.f i')
  let N_r : ℕ := max (max i' a + 1)
    ((Finset.range (s₂ + 1)).sup
      (fun m => match taskEnum m with | .triple _ _ r' => r' | _ => 0) + 1)
  obtain ⟨r, hr_ge, hr_pos, hFr_zero⟩ := exists_index_evalF_zero_queries N_r
  let s : ℕ := taskIdx (.triple i₁ j₁ r)
  have hs₂_lt_s : s₂ + 1 ≤ s := by
    by_contra hlt
    have hs_lt : s < s₂ + 1 := Nat.lt_of_not_ge hlt
    have hsup : r ≤ (Finset.range (s₂ + 1)).sup
        (fun m => match taskEnum m with | .triple _ _ r' => r' | _ => 0) := by
      have h := Finset.le_sup
        (f := fun m => match taskEnum m with | .triple _ _ r' => r' | _ => 0)
        (Finset.mem_range.mpr hs_lt)
      rwa [taskEnum_taskIdx (Task.valid_triple_iff.mpr ⟨hi₁_pos, hj₁_pos, hr_pos⟩)] at h
    omega
  have hτ_s : taskEnum s = .triple i₁ j₁ r :=
    taskEnum_taskIdx (Task.valid_triple_iff.mpr ⟨hi₁_pos, hj₁_pos, hr_pos⟩)
  let t_s : ReqTable := tStage s
  let t' : ReqTable := t_s.erase (.inr (i₁, j₁))
  have ht_ext_p : (tStage (taskIdx (.pair i₁ j₁) + 1)).Extends t_s := tStage_mono (by omega)
  have ht_ext_f : (tStage (s₂ + 1)).Extends t_s := tStage_mono hs₂_lt_s
  have hmem_p_s : Sum.inr (i₁, j₁) ∈ t_s.dom := ht_ext_p.dom_subset hmem_p1
  have hval_p_s : t_s.val (.inr (i₁, j₁)) = -(p : ℤ) := (ht_ext_p.val_eq hmem_p1).trans hp_val
  have hmem_f_s : Sum.inl i' ∈ t_s.dom := ht_ext_f.dom_subset hmem_f2
  have hval_f_s_pos : 0 < t_s.val (.inl i') := by
    rw [ht_ext_f.val_eq hmem_f2]; exact hval_f2_pos
  have hmem_f_t' : Sum.inl i' ∈ t'.dom := by
    rw [ReqTable.erase_dom]
    exact Finset.mem_erase.mpr ⟨by simp, hmem_f_s⟩
  have hval_f_t' : t'.val (.inl i') = t_s.val (.inl i') := by
    rw [ReqTable.erase_val]; simp
  let L₀ : ℕ := (t_s.val (.inl i')).toNat
  let C₀ : ℕ := 10 * 8 ^ max i' a + 10 * max i' a + 50
  obtain ⟨k, hk_ge1, hn_ge3, hL_le, hgamma_bound⟩ :=
    exists_diag_len (i := i₁) (j := j₁) (r := r) (p := p) hr_pos hp_ge3
      (max (wStage s).length (max L₀ (2 ^ C₀)))
  let n : ℕ := p ^ k
  let γ : ℕ := gamma i₁ j₁ r n
  have hws_le : (wStage s).length ≤ 2 ^ n - 1 := le_trans (le_max_left _ _) hL_le
  have hL0_le : L₀ ≤ 2 ^ n - 1 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL_le
  have hC0_le_n : C₀ ≤ n := by
    have hpow : 2 ^ C₀ ≤ 2 ^ n := by
      have h1 : 2 ^ C₀ ≤ 2 ^ n - 1 :=
        le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL_le
      omega
    exact (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hpow
  have hsound_s : SoundPosF t_s (wStage s) := by
    have h := (stagePrefix s).soundPosF ⟨s, by omega⟩
    rwa [stagePrefix_t_eq le_rfl, stagePrefix_w_eq le_rfl] at h
  obtain ⟨u, hu_ext, hu_len, hu_valid⟩ :=
    exists_valid_ext_of_len hsound_s (isValid_stage s) (extends_refl _) hws_le
  let z : List Bool := List.replicate n false
  let z' : List Bool := List.replicate n true
  have hz_len : z.length = n := List.length_replicate
  have hz'_len : z'.length = n := List.length_replicate
  have hz_odd : dyad z % 2 = 1 := dyad_replicate_false_mod_two (by omega)
  have hz'_even : dyad z' % 2 = 0 := dyad_replicate_true_mod_two n
  have hzz'_ne : z ≠ z' := by
    intro heq
    have := congrArg (fun w => dyad w % 2) heq
    omega
  have hn_le_γ : n ≤ γ := by
    rw [show γ = (n ^ r + r) ^ (i₁ + j₁) + i₁ + j₁ from gamma_eq i₁ j₁ r n]
    have h1 : n ≤ n ^ r := Nat.le_self_pow (by omega) n
    have h2 : n ^ r + r ≤ (n ^ r + r) ^ (i₁ + j₁) := Nat.le_self_pow (by omega) _
    omega
  have h2n1_le_γ : 2 ^ (n + 1) - 1 ≤ 2 ^ (γ + 1) - 1 := by
    have := Nat.pow_le_pow_right (by omega : 0 < 2) (Nat.add_le_add_right hn_le_γ 1)
    omega
  have hpt_s : t_s.hasNegPrime p := ReqTable.hasNegPrime_iff.mpr ⟨.inr (i₁, j₁), hmem_p_s, hval_p_s⟩
  have hbase_z : IsValid t_s (extendLevel u n {z}) :=
    isValid_extendLevel_singleton_primePow hk_ge1 (Or.inr hp3) hpt_s hu_len hu_valid hz_len
  have hbase_z' : IsValid t_s (extendLevel u n {z'}) :=
    isValid_extendLevel_singleton_primePow hk_ge1 (Or.inr hp3) hpt_s hu_len hu_valid hz'_len
  obtain ⟨w_z, hwz_ext, hwz_len, hwz_valid⟩ :=
    exists_valid_ext_of_len (L := 2 ^ (γ + 1) - 1) hsound_s hbase_z
      (extends_trans hu_ext (extends_extendLevel u n {z}))
      (by rw [length_extendLevel hu_len {z}]; exact h2n1_le_γ)
  obtain ⟨w_z', hwz'_ext, hwz'_len, hwz'_valid⟩ :=
    exists_valid_ext_of_len (L := 2 ^ (γ + 1) - 1) hsound_s hbase_z'
      (extends_trans hu_ext (extends_extendLevel u n {z'}))
      (by rw [length_extendLevel hu_len {z'}]; exact h2n1_le_γ)
  have hne_z : ∃ w : PartialOracle, w.length = 2 ^ (γ + 1) - 1 ∧
      (Extends u w ∧ IsValid t_s w ∧ z ∈ toOracle w) := by
    refine ⟨w_z, hwz_len, extends_trans (extends_extendLevel u n {z}) hwz_ext, hwz_valid, ?_⟩
    have hdz : dyad z < (extendLevel u n {z}).length := by
      rw [length_extendLevel hu_len]; exact (length_eq_iff_dyad_bounds z n).mp hz_len |>.2
    exact (toOracle_mem_iff_of_extends hwz_ext hdz).mpr
      ((mem_toOracle_extendLevel_of_length hu_len {z} hz_len).mpr (Finset.mem_singleton_self z))
  have hne_z' : ∃ w : PartialOracle, w.length = 2 ^ (γ + 1) - 1 ∧
      (Extends u w ∧ IsValid t_s w ∧ z' ∈ toOracle w) := by
    refine ⟨w_z', hwz'_len, extends_trans (extends_extendLevel u n {z'}) hwz'_ext, hwz'_valid, ?_⟩
    have hdz' : dyad z' < (extendLevel u n {z'}).length := by
      rw [length_extendLevel hu_len]; exact (length_eq_iff_dyad_bounds z' n).mp hz'_len |>.2
    exact (toOracle_mem_iff_of_extends hwz'_ext hdz').mpr
      ((mem_toOracle_extendLevel_of_length hu_len {z'} hz'_len).mpr (Finset.mem_singleton_self z'))
  obtain ⟨u_z, huz_len, ⟨huz_ext, huz_valid, hz_in_uz⟩, huz_min⟩ :=
    exists_lexMin_of_len (2 ^ (γ + 1) - 1) (fun w => Extends u w ∧ IsValid t_s w ∧ z ∈ toOracle w)
      hne_z
  obtain ⟨u_z', huz'_len, ⟨huz'_ext, huz'_valid, hz'_in_uz'⟩, huz'_min⟩ :=
    exists_lexMin_of_len (2 ^ (γ + 1) - 1) (fun w => Extends u w ∧ IsValid t_s w ∧ z' ∈ toOracle w)
      hne_z'
  let v : PartialOracle := extendLevel u n {z, z'}
  have hu_valid_t' : IsValid t' u :=
    hu_valid.of_reqExtends (ReqTable.erase_extends t_s (.inr (i₁, j₁)))
  have hv_valid_t' : IsValid t' v := by
    apply isValid_extendLevel_free_odd
    · have : p ^ k % 2 = 1 := by rw [Nat.pow_mod, hp_odd]; simp
      exact this
    · intro p' k' hp't' hk' heq
      have hp'0 : p' ≠ 0 := by
        intro h0; subst h0
        have hzero : n = 0 := by rw [heq, zero_pow (by omega)]
        have hpos : 1 ≤ n := Nat.one_le_pow k p (by omega)
        omega
      have hp'_prime : Nat.Prime p' := by
        rcases ReqTable.hasNegPrime_cases hp't' hp'0 with ⟨h1, _⟩ | ⟨h3, _⟩
        · exact h1.prime
        · exact h3.prime
      have hpeq : p = p' := (prime_pow_eq_iff hp3.prime hp'_prime hk_ge1 heq).1
      subst hpeq
      exact not_hasNegPrime_erase_of_eq hmem_p_s hp_ne0 hval_p_s hp't'
    · exact hu_len
    · exact hu_valid_t'
  have hQ_empty : ∀ (w : PartialOracle), queryClosure (stepOrig w n) γ ∅ = ∅ := by
    intro w
    have hseq : ∀ m, queryClosureSeq (stepOrig w n) ∅ m = ∅ := by
      intro m
      induction m with
      | zero => exact queryClosureSeq_zero _ _
      | succ m ih => ext q; rw [mem_queryClosureSeq_succ, ih]; simp
    ext q; rw [mem_queryClosure_iff]; simp [hseq]
  have hno_conf : ¬QuerySetsConflict u_z u_z'
      (queryClosure (stepOrig u_z n) γ ∅) (queryClosure (stepOrig u_z' n) γ ∅) := by
    rw [hQ_empty, hQ_empty, querySetsConflict_iff]; simp
  have hno_ext : ¬∃ v' : PartialOracle,
      Extends v v' ∧ v'.length = 2 ^ (γ + 1) - 1 ∧ IsValid t' v' := by
    rintro ⟨v', hv'_ext, hv'_len, hv'_valid⟩
    let x : List Bool := pair2 z z'
    let y : List Bool := mkKWord a x
    have hEval_x : evalF (toOracle v') i' x = y :=
      hFi'_pair (toOracle v') z z' k hzz'_ne hk_ge1 hz_len hz'_len
    have hcw_len_le : (codeword i' x y).length ≤ γ :=
      codeword_length_le_gamma hi₁_pos hj₁_pos hi'_pos (le_trans (le_max_left _ _) hr_ge)
        hC0_le_n hz_len hz'_len
    have hcw_dyad_lt : dyad (codeword i' x y) < v'.length := by
      rw [hv'_len]; exact dyad_lt_two_pow_of_length_lt (by omega)
    have hcw_dyad_ge : L₀ ≤ dyad (codeword i' x y) := by
      have hx_len : x.length = 4 * n + 4 := by simp [x, length_pair2, hz_len, hz'_len]; omega
      have hlen_gt : n < (codeword i' x y).length := by
        rw [length_codeword]; omega
      have h2n : 2 ^ n - 1 ≤ dyad (codeword i' x y) := by
        have h1 := two_pow_sub_one_le_dyad (codeword i' x y)
        have h2 : 2 ^ n ≤ 2 ^ (codeword i' x y).length :=
          Nat.pow_le_pow_right (by omega) (le_of_lt hlen_gt)
        omega
      exact hL0_le.trans h2n
    have hcw_in_v' : codeword i' x y ∈ toOracle v' := by
      have h5 := hv'_valid.v5 i' x hmem_f_t' (by rw [hval_f_t']; exact hval_f_s_pos)
        (by rw [hval_f_t', hEval_x]; change L₀ ≤ dyad (codeword i' x y); exact hcw_dyad_ge)
        (by rw [hEval_x]; exact hcw_dyad_lt)
      rwa [hEval_x] at h5
    have hy_in_K : y ∈ K_lang (toOracle v') := (hv'_valid.v1 i' x y hi'_pos hcw_in_v').2
    have hnot_both : ¬(z ∈ toOracle v' ∧ z' ∈ toOracle v') := by
      rw [show y = mkKWord a x from rfl, mkKWord,
        pair3_mem_K_lang_iff ha_pos x, hMa_spec] at hy_in_K
      have h := hy_in_K (isPair_pair2 z z')
      rwa [fstPair_pair2, sndPair_pair2] at h
    have hz_in_v : z ∈ toOracle v :=
      (mem_toOracle_extendLevel_of_length hu_len {z, z'} hz_len).mpr (by simp)
    have hz'_in_v : z' ∈ toOracle v :=
      (mem_toOracle_extendLevel_of_length hu_len {z, z'} hz'_len).mpr (by simp)
    have hdz_v : dyad z < v.length := by
      rw [length_extendLevel hu_len]; exact (length_eq_iff_dyad_bounds z n).mp hz_len |>.2
    have hdz'_v : dyad z' < v.length := by
      rw [length_extendLevel hu_len]; exact (length_eq_iff_dyad_bounds z' n).mp hz'_len |>.2
    exact hnot_both
      ⟨(toOracle_mem_iff_of_extends hv'_ext hdz_v).mpr hz_in_v,
       (toOracle_mem_iff_of_extends hv'_ext hdz'_v).mpr hz'_in_v⟩
  exact ⟨s, i₁, j₁, r, p, k, u, u_z, u_z', z, z',
    hτ_s, hi₁_pos, hj₁_pos, hr_pos, hij, hp3, hmem_p_s, hval_p_s,
    hk_ge1, hn_ge3, hgamma_bound, hu_ext, hu_len, hu_valid,
    hz_len, hz_odd, hz'_len, hz'_even, hzz'_ne,
    huz_ext, huz_len, huz_valid, hz_in_uz, huz_min,
    huz'_ext, huz'_len, huz'_valid, hz'_in_uz', huz'_min,
    hv_valid_t',
    ⟨(hFr_zero _ _).2, (hFr_zero _ _).2, hno_conf⟩,
    hno_ext⟩

/-! ### Non-vacuity witnesses for Theorem 6 on `oracleO` -/

/-- Non-vacuity witnesses on the constructed oracle `oracleO`:
1. `K_lang oracleO` is a nonempty language in `NP^{oracleO}`,
2. `(K_lang oracleO, ∅)` belongs to `DisjNP^{oracleO}`,
3. `{[]}` is a nonempty language in `UP^{oracleO}`. -/
theorem theorem6_nonvacuity :
    (K_lang oracleO ∈ NPWithOracle oracleO encBits ∧ (K_lang oracleO).Nonempty) ∧
    (K_lang oracleO, (∅ : Set (List Bool))) ∈ DisjNPWithOracle oracleO ∧
    ({([] : List Bool)} ∈ UPWithOracle oracleO encBits ∧
      ({([] : List Bool)} : Set (List Bool)).Nonempty) := by
  have hempty_NP : (∅ : Set (List Bool)) ∈ NPWithOracle oracleO encBits :=
    ⟨0, fun _ => false, (ComputableInPolyTime.const false).computableInPolyTimeWithOracle oracleO,
      fun _ => by simp⟩
  have hnil_UP : ({([] : List Bool)} : Set (List Bool)) ∈ UPWithOracle oracleO encBits := by
    rw [mem_UPWithOracle]
    let V : List Bool × List Bool → Bool := fun xw => xw.1.isEmpty
    have hV : ComputableInPolyTimeWithOracle oracleO V (encPair encBits encBits) encBool :=
      (ComputableInPolyTime.bitsIsEmpty.comp
        (ComputableInPolyTime.fst encBits encBits)).computableInPolyTimeWithOracle oracleO
    refine ⟨0, V, hV, fun x => ?_, fun x => ?_⟩
    · rw [Polynomial.eval_zero]
      unfold acceptCount
      calc (Finset.univ.filter fun w : Fin 0 → Bool => V (x, List.ofFn w) = true).card
          ≤ (Finset.univ : Finset (Fin 0 → Bool)).card := Finset.card_filter_le _ _
        _ = 1 := by simp
    · rw [Polynomial.eval_zero, Set.mem_singleton_iff]
      unfold acceptCount
      cases x with
      | nil => simp [V]
      | cons b t => simp [V]
  refine ⟨⟨K_lang_mem_NPWithOracle oracleO, K_lang_nonempty oracleO⟩,
    mem_disjNPWithOracle.mpr ⟨K_lang_mem_NPWithOracle oracleO, hempty_NP, Set.disjoint_empty _⟩,
    hnil_UP, Set.singleton_nonempty []⟩

end Papers.lipics_mfcs_2019_47
