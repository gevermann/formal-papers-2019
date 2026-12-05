module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Watson, "A ZPP ${ }^{\text {NP
   }[1]}$ Lifting Theorem", lipics-stacs-2019-59, DOI:
   https://doi.org/10.4230/LIPIcs.STACS.2019.59. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_stacs_2019_59.SimulationBob
public import Papers.lipics_stacs_2019_59.SimulationAliceBounds

/-!
# Randomized Lifting Simulation (Lemma 10)

This module combines the base case (`simStepOutput`), the Bob step (`simStepBob`), and the Alice
step (`simStepAlice`) into the structural recursion `simRec`, and applies Markov potential
truncation and dyadic rounding (`round_finite_pmf`) to prove **Lemma 10** (`lemma10_simulation`).
-/

namespace Papers.lipics_stacs_2019_59

open Cslib Cslib.Communication Cslib.Communication.Lifting Cslib.Probability Finset BigOperators

/-- Recursive construction of `SimData` by structural recursion on `P`. -/
private noncomputable def simRec {n m : ℕ} {α : Type*} (hn : 1024 ≤ n) (hm : m = n ^ 30) :
    (P : Protocol (Fin n → Fin m) (Fin n → Fin m → Bool) α) →
    ∀ {ρ : PartialAssignment n} {X : Finset (Fin n → Fin m)} {Y : Finset (Fin n → Fin m → Bool)},
      IsRhoStructured ρ X Y →
      deficiency Y + 5 * (P.depth : ℝ) * Real.logb 2 n + (P.depth : ℝ) +
        (freePos ρ).card ≤ (n : ℝ) ^ (5 / 2 : ℝ) →
      SimData P ρ X Y
  | .output a, _, _, _, hstruct, hYD => simStepOutput hn hm a hstruct hYD
  | .bob s p₀ p₁, _, _, _, hstruct, hYD =>
    simStepBob hn hm s p₀ p₁ hstruct hYD
      (fun hst hd => simRec hn hm p₀ hst hd)
      (fun hst hd => simRec hn hm p₁ hst hd)
  | .alice s p₀ p₁, _, _, _, hstruct, hYD =>
    simStepAlice hn hm s p₀ p₁ hstruct hYD
      (fun hst hd => simRec hn hm p₀ hst hd)
      (fun hst hd => simRec hn hm p₁ hst hd)

/-! ### Markov truncation, dyadic rounding, and Lemma 10 -/

/-- **Lemma 10** (unconditional GPW17 randomized lifting simulation): for `n ≥ 1024`, `m = n ^ 30`,
and every deterministic protocol `P` on `IND_m^n`'s domain with `P.depth ≤ n * log₂ m`, there
exist a refinement `pBar` of `P`, a randomness length `r`, a family of deterministic decision trees
`T : (Fin r → Bool) → DecisionTree (Fin n) (Option (ProtoTranscript pBar))`, and a partial
assignment map `ρOf : ProtoTranscript pBar → PartialAssignment n` such that:
1. Every tree `T s` satisfies `(T s).depth * (3 * log₂ n) ≤ 4 * P.depth + 14`.
2. For every `z : Fin n → Bool`, the output distribution of `(T s).eval z` (`s ~ Unif({0,1}^r)`)
   is `(1 / 32)`-close in total variation to `some (protoTranscriptOf pBar x y)` for uniform
   `(x, y) ∈ G⁻¹(z)`.
3. For every `s` and every structural leaf `some t` of `T s`, the rectangle `(Xt, Yt)` of `t` is
   `(ρOf t)`-structured, `deficiency Yt ≤ n ^ (5 / 2)`, and
   `projDeficiency (freePos (ρOf t)) Xt ≤ 4 * P.depth + 14`.
4. Whenever `(T s).eval z = some t`, `z` is consistent with `ρOf t`. -/
public theorem lemma10_simulation {n m : ℕ} {α : Type*} (hn : 1024 ≤ n) (hm : m = n ^ 30)
    (P : Protocol (Fin n → Fin m) (Fin n → Fin m → Bool) α)
    (hdepth : (P.depth : ℝ) ≤ (n : ℝ) * Real.logb 2 m) :
    ∃ (pBar : Protocol (Fin n → Fin m) (Fin n → Fin m → Bool) Unit)
      (r : ℕ)
      (T : (Fin r → Bool) → DecisionTree (Fin n) (Option (ProtoTranscript pBar)))
      (ρOf : ProtoTranscript pBar → PartialAssignment n),
      IsRefinement pBar P ∧
      (∀ s, ((T s).depth : ℝ) * (3 * Real.logb 2 n) ≤ 4 * (P.depth : ℝ) + 14) ∧
      (∀ z : Fin n → Bool,
        ∃ hne : ((univ ×ˢ univ).filter fun p : (Fin n → Fin m) × (Fin n → Fin m → Bool) =>
            ind p.1 p.2 = z).Nonempty,
          IsTVClose (1 / 32 : ℝ)
            ((PMF.uniformOfFintype (Fin r → Bool)).map fun s => (T s).eval z)
            ((PMF.uniformOfFinset _ hne).map fun p => some (protoTranscriptOf pBar p.1 p.2))) ∧
      (∀ (s : Fin r → Bool) (t : ProtoTranscript pBar),
        leafMem (some t) (T s) →
          IsRhoStructured (ρOf t) (protoLeafRect pBar t.1).1 (protoLeafRect pBar t.1).2 ∧
          deficiency (protoLeafRect pBar t.1).2 ≤ (n : ℝ) ^ (5 / 2 : ℝ) ∧
          projDeficiency (freePos (ρOf t)) (protoLeafRect pBar t.1).1 ≤
            4 * (P.depth : ℝ) + 14) ∧
      (∀ (z : Fin n → Bool) (s : Fin r → Bool) (t : ProtoTranscript pBar),
        (T s).eval z = some t → ConsistentWith z (ρOf t)) := by
  classical
  have hm1 : 1 ≤ m := by rw [hm]; exact Nat.one_le_pow 30 n (by omega)
  have hρ0_free : freePos (fun _ : Fin n => (none : Option Bool)) = univ := by
    ext i; simp [freePos_eq]
  have hρ0_fix : fixPos (fun _ : Fin n => (none : Option Bool)) = ∅ := by
    ext i; simp [fixPos_eq]
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  have hstruct0 : IsRhoStructured (fun _ : Fin n => (none : Option Bool))
      (univ : Finset (Fin n → Fin m)) (univ : Finset (Fin n → Fin m → Bool)) := by
    refine ⟨univ_nonempty, univ_nonempty, ?_, ?_, fun _ _ _ _ _ _ h => by cases h⟩
    · rw [hρ0_free]
      intro I _ _ a
      have hcard_ag : (agreeOn (univ : Finset (Fin n → Fin m)) I a).card = m ^ (n - I.card) := by
        have hbij : (agreeOn (univ : Finset (Fin n → Fin m)) I a).card =
            Fintype.card (↑Iᶜ → Fin m) := by
          rw [← card_univ]
          refine Finset.card_bij (fun x _ j => x j.1) (fun _ _ => mem_univ _)
            (fun x₁ hx₁ x₂ hx₂ h => funext fun i => by
              by_cases hi : i ∈ I
              · rw [(mem_filter.mp hx₁).2 i hi, (mem_filter.mp hx₂).2 i hi]
              · exact congrFun h ⟨i, mem_compl.mpr hi⟩)
            (fun g _ => ⟨fun i => if hi : i ∈ I then a i else g ⟨i, mem_compl.mpr hi⟩,
              mem_filter.mpr ⟨mem_univ _, fun i hi => by simp [hi]⟩,
              funext fun ⟨i, hi⟩ => by have hni : i ∉ I := mem_compl.mp hi; simp [hni]⟩)
        rw [hbij, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, card_compl,
          Fintype.card_fin]
      rw [hcard_ag, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
      have hm_ge1 : (1 : ℝ) ≤ m := by exact_mod_cast hm1
      have hI_le : I.card ≤ n := (card_le_univ I).trans_eq (Fintype.card_fin n)
      have h1 : ((m ^ (n - I.card) : ℕ) : ℝ) * ((m : ℝ) ^ (9 / 10 : ℝ)) ^ I.card ≤
          ((m ^ (n - I.card) : ℕ) : ℝ) * ((m : ℝ)) ^ I.card := by
        gcongr
        have : (m : ℝ) ^ (9 / 10 : ℝ) ≤ (m : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hm_ge1 (by norm_num)
        simpa using this
      have h2 : ((m ^ (n - I.card) : ℕ) : ℝ) * (m : ℝ) ^ I.card = ((m ^ n : ℕ) : ℝ) := by
        rw [Nat.cast_pow, Nat.cast_pow, ← pow_add, Nat.sub_add_cancel hI_le]
      linarith
    · intro _ _ _ _ i hi; rw [hρ0_fix] at hi; exact absurd hi (notMem_empty i)
  have hYD0 : deficiency (univ : Finset (Fin n → Fin m → Bool)) +
      5 * (P.depth : ℝ) * Real.logb 2 n + (P.depth : ℝ) +
      (freePos (fun _ : Fin n => (none : Option Bool))).card ≤ (n : ℝ) ^ (5 / 2 : ℝ) := by
    have hd0 : deficiency (univ : Finset (Fin n → Fin m → Bool)) = 0 := by simp [deficiency_eq]
    rw [hd0, zero_add, hρ0_free, card_univ, Fintype.card_fin]
    exact root_bob_deficiency_bound hn hm hdepth
  let sim := simRec hn hm P hstruct0 hYD0
  let B : ℝ := 4 * (P.depth : ℝ) + 14
  have hB_nn : 0 ≤ B := by dsimp only [B]; positivity
  have hpd0 : projDeficiency (freePos (fun _ : Fin n => (none : Option Bool)))
      (univ : Finset (Fin n → Fin m)) = 0 := by
    rw [projDeficiency_eq]
    rw [hρ0_free, card_univ, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      Nat.cast_pow, Real.logb_pow, sub_self]
  obtain ⟨S₀, hS₀⟩ := (sim.truncT B).toPMF_support_finite
  let S : Finset (DecisionTree (Fin n) (Option (List Bool))) :=
    S₀.filter fun d => d ∈ (sim.truncT B).toPMF.support
  have hS : ∀ d ∈ (sim.truncT B).toPMF.support, d ∈ S := fun d hd =>
    mem_filter.mpr ⟨hS₀ d hd, hd⟩
  obtain ⟨r, f, hf_mem, hf_tv⟩ := round_finite_pmf (sim.truncT B).toPMF S hS
    (ε := 1 / 128) (by norm_num)
  let T : (Fin r → Bool) → DecisionTree (Fin n) (Option (ProtoTranscript sim.pBar)) :=
    fun s => (f s).map (toOptTranscript sim.pBar)
  refine ⟨sim.pBar, r, T, fun t => sim.ρOf t.1, sim.hRef, ?_, ?_, ?_, ?_⟩
  · intro s
    have hfs_supp : f s ∈ (sim.truncT B).toPMF.support := (mem_filter.mp (hf_mem s)).2
    have hdep : (T s).depth ≤ (sim.truncT B).depth := by
      have hm_dep : (T s).depth = (f s).depth := by
        dsimp only [T]
        clear hfs_supp
        induction f s with
        | leaf _ => rfl
        | node _ _ _ ih0 ih1 => simp [DecisionTree.map, DecisionTree.depth, ih0, ih1]
      rw [hm_dep]
      exact (sim.truncT B).toPMF_support_depth_le (f s) hfs_supp
    have hdepR : ((T s).depth : ℝ) ≤ ((sim.truncT B).depth : ℝ) := by exact_mod_cast hdep
    have hlogn_nn : 0 ≤ 3 * Real.logb 2 n := by
      have : 0 ≤ Real.logb 2 n :=
        Real.logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ n by omega))
      linarith
    have h1 := sim.hDepth B hB_nn
    rw [hpd0, zero_add] at h1
    exact (mul_le_mul_of_nonneg_right hdepR hlogn_nn).trans h1
  · intro z
    have hz0 : ConsistentWith z (fun _ : Fin n => (none : Option Bool)) := fun _ _ h => by cases h
    obtain ⟨hne, htv_raw⟩ := sim.hTV z hz0
    refine ⟨hne, ?_⟩
    have htv_round : IsTVClose (1 / 128 : ℝ)
        ((PMF.uniformOfFintype (Fin r → Bool)).map fun s => (T s).eval z)
        (((sim.truncT B).evalPMF z).map (toOptTranscript sim.pBar)) := by
      have h1 := hf_tv (Option (ProtoTranscript sim.pBar))
        (fun d => toOptTranscript sim.pBar (d.eval z))
      have h2 : (fun s => (T s).eval z) =
          (fun d => toOptTranscript sim.pBar (d.eval z)) ∘ f := by
        funext s; simp only [Function.comp_def, T]
        induction f s with
        | leaf _ => rfl
        | node i _ _ ih0 ih1 =>
          simp only [DecisionTree.map, DecisionTree.eval_node]
          cases z i <;> simp [ih0, ih1]
      rw [h2, (sim.truncT B).evalPMF_eq_map_toPMF z, PMF.map_comp]
      exact h1
    have htv_trunc : IsTVClose (1 / 128 : ℝ)
        (((sim.truncT B).evalPMF z).map (toOptTranscript sim.pBar))
        ((sim.rawT.evalPMF z).map (toOptTranscript sim.pBar)) := by
      rw [isTVClose_iff_forall_finset]
      intro E
      have hsum_le_diff :
          (∑ o ∈ E, ((((sim.truncT B).evalPMF z).map (toOptTranscript sim.pBar)) o).toReal) -
          (∑ o ∈ E, (((sim.rawT.evalPMF z).map (toOptTranscript sim.pBar)) o).toReal) ≤
          ∑ t ∈ protoLeafPaths sim.pBar,
            if sim.potOf t > B then ((sim.rawT.evalPMF z) (some t)).toReal else 0 := by
        have htot_tr : ∑ o : Option (ProtoTranscript sim.pBar),
            ((((sim.truncT B).evalPMF z).map (toOptTranscript sim.pBar)) o).toReal = 1 := by
          rw [← ENNReal.toReal_sum (fun o _ => PMF.apply_ne_top _ o)]
          have h := (((sim.truncT B).evalPMF z).map (toOptTranscript sim.pBar)).tsum_coe
          rw [tsum_fintype] at h; rw [h, ENNReal.toReal_one]
        have htot_rw : ∑ o : Option (ProtoTranscript sim.pBar),
            (((sim.rawT.evalPMF z).map (toOptTranscript sim.pBar)) o).toReal = 1 := by
          rw [← ENNReal.toReal_sum (fun o _ => PMF.apply_ne_top _ o)]
          have h := ((sim.rawT.evalPMF z).map (toOptTranscript sim.pBar)).tsum_coe
          rw [tsum_fintype] at h; rw [h, ENNReal.toReal_one]
        have hsome_eq : ∀ (p : PMF (Option (List Bool))) (t : ProtoTranscript sim.pBar),
            ((p.map (toOptTranscript sim.pBar)) (some t)).toReal = (p (some t.1)).toReal :=
          fun p t => by
            rw [PMF.map_apply, tsum_eq_single (some t.1)]
            · simp [toOptTranscript_some, t.2]
            · intro o ho
              cases o with
              | none => simp [toOptTranscript_none]
              | some u =>
                simp only [toOptTranscript_some]
                by_cases hu : u ∈ protoLeafPaths sim.pBar
                · have hne' : t.1 ≠ u := fun h => ho (congrArg some h.symm)
                  simp [hu, Subtype.ext_iff, hne']
                · simp [hu]
        have hsome_le : ∀ t : ProtoTranscript sim.pBar,
            ((((sim.truncT B).evalPMF z).map (toOptTranscript sim.pBar)) (some t)).toReal ≤
              (((sim.rawT.evalPMF z).map (toOptTranscript sim.pBar)) (some t)).toReal := fun t => by
          rw [hsome_eq, hsome_eq, sim.hTruncEq z hz0 B hB_nn t.1]
          split_ifs
          · exact le_rfl
          · simp [ENNReal.toReal_nonneg]
        have hsome_diff : ∀ t : ProtoTranscript sim.pBar,
            (((sim.rawT.evalPMF z).map (toOptTranscript sim.pBar)) (some t)).toReal -
            ((((sim.truncT B).evalPMF z).map (toOptTranscript sim.pBar)) (some t)).toReal =
            if sim.potOf t.1 > B then ((sim.rawT.evalPMF z) (some t.1)).toReal else 0 := fun t => by
          rw [hsome_eq, hsome_eq, sim.hTruncEq z hz0 B hB_nn t.1]
          by_cases hle : sim.potOf t.1 ≤ B
          · have hng : ¬ (sim.potOf t.1 > B) := not_lt.mpr hle
            simp [hle, hng]
          · have hgt : sim.potOf t.1 > B := not_le.mp hle
            simp [hle, hgt]
        by_cases hnone : (none : Option (ProtoTranscript sim.pBar)) ∈ E
        · have h1 := sum_add_sum_compl E
            (fun o => ((((sim.truncT B).evalPMF z).map (toOptTranscript sim.pBar)) o).toReal)
          have h2 := sum_add_sum_compl E
            (fun o => (((sim.rawT.evalPMF z).map (toOptTranscript sim.pBar)) o).toReal)
          have hflip :
              (∑ o ∈ E, ((((sim.truncT B).evalPMF z).map (toOptTranscript sim.pBar)) o).toReal) -
              (∑ o ∈ E, (((sim.rawT.evalPMF z).map (toOptTranscript sim.pBar)) o).toReal) =
              ∑ o ∈ Eᶜ, ((((sim.rawT.evalPMF z).map (toOptTranscript sim.pBar)) o).toReal -
                ((((sim.truncT B).evalPMF z).map (toOptTranscript sim.pBar)) o).toReal) := by
            rw [sum_sub_distrib]; linarith
          rw [hflip]
          have hle_all : ∑ o ∈ Eᶜ,
                ((((sim.rawT.evalPMF z).map (toOptTranscript sim.pBar)) o).toReal -
                  ((((sim.truncT B).evalPMF z).map (toOptTranscript sim.pBar)) o).toReal) ≤
              ∑ t : ProtoTranscript sim.pBar,
                if sim.potOf t.1 > B then ((sim.rawT.evalPMF z) (some t.1)).toReal else 0 := by
            let fdiff : Option (ProtoTranscript sim.pBar) → ℝ := fun o =>
              match o with
              | none => 0
              | some t =>
                if sim.potOf t.1 > B then ((sim.rawT.evalPMF z) (some t.1)).toReal else 0
            have hcongr : ∑ o ∈ Eᶜ,
                  ((((sim.rawT.evalPMF z).map (toOptTranscript sim.pBar)) o).toReal -
                    ((((sim.truncT B).evalPMF z).map (toOptTranscript sim.pBar)) o).toReal) =
                ∑ o ∈ Eᶜ, fdiff o := by
              refine sum_congr rfl fun o ho => ?_
              cases o with
              | none => exact absurd hnone (mem_compl.mp ho)
              | some t => exact hsome_diff t
            rw [hcongr]
            have hle_u : ∑ o ∈ Eᶜ, fdiff o ≤ ∑ o : Option (ProtoTranscript sim.pBar), fdiff o :=
              sum_le_univ_sum_of_nonneg fun o => by
                cases o with
                | none => exact le_rfl
                | some t => dsimp only [fdiff]; split_ifs <;> positivity
            exact hle_u.trans_eq (by simp [Fintype.sum_option, fdiff])
          have hsum_sub : ∑ t : ProtoTranscript sim.pBar,
              (if sim.potOf t.1 > B then ((sim.rawT.evalPMF z) (some t.1)).toReal else 0) =
              ∑ t ∈ protoLeafPaths sim.pBar,
                if sim.potOf t > B then ((sim.rawT.evalPMF z) (some t)).toReal else 0 :=
            Finset.sum_coe_sort (protoLeafPaths sim.pBar) fun t =>
              if sim.potOf t > B then ((sim.rawT.evalPMF z) (some t)).toReal else 0
          linarith
        · have hle0 :
              (∑ o ∈ E, ((((sim.truncT B).evalPMF z).map (toOptTranscript sim.pBar)) o).toReal) -
              (∑ o ∈ E, (((sim.rawT.evalPMF z).map (toOptTranscript sim.pBar)) o).toReal) ≤ 0 := by
            have : ∑ o ∈ E, ((((sim.truncT B).evalPMF z).map (toOptTranscript sim.pBar)) o).toReal ≤
                ∑ o ∈ E, (((sim.rawT.evalPMF z).map (toOptTranscript sim.pBar)) o).toReal := by
              refine sum_le_sum fun o ho => ?_
              cases o with
              | none => exact absurd ho hnone
              | some t => exact hsome_le t
            linarith
          have hnn : 0 ≤ ∑ t ∈ protoLeafPaths sim.pBar,
              if sim.potOf t > B then ((sim.rawT.evalPMF z) (some t)).toReal else 0 :=
            sum_nonneg fun _ _ => by split_ifs <;> positivity
          linarith
      have hmarkov : (∑ t ∈ protoLeafPaths sim.pBar,
            if sim.potOf t > B then ((sim.rawT.evalPMF z) (some t)).toReal else 0) *
            (2 : ℝ) ^ (B / 2) ≤ (4 : ℝ) ^ P.depth := by
        rw [sum_mul]
        calc ∑ t ∈ protoLeafPaths sim.pBar,
              (if sim.potOf t > B then ((sim.rawT.evalPMF z) (some t)).toReal else 0) *
                (2 : ℝ) ^ (B / 2)
            ≤ ∑ t ∈ protoLeafPaths sim.pBar,
              ((sim.rawT.evalPMF z) (some t)).toReal * (2 : ℝ) ^ (sim.potOf t / 2) := by
              refine sum_le_sum fun t _ => ?_
              split_ifs with hgt
              · exact mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
                  ENNReal.toReal_nonneg
              · rw [zero_mul]; positivity
          _ ≤ (4 : ℝ) ^ P.depth := sim.hExp z hz0
      have hpow_B : (2 : ℝ) ^ (B / 2) = (4 : ℝ) ^ P.depth * 128 := by
        have h1 : B / 2 = 2 * (P.depth : ℝ) + 7 := by dsimp only [B]; ring
        rw [h1, Real.rpow_add (by norm_num)]
        have h2 : (2 : ℝ) ^ (2 * (P.depth : ℝ)) = (4 : ℝ) ^ P.depth := by
          rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]; norm_num
        have h3 : (2 : ℝ) ^ (7 : ℝ) = 128 := by
          rw [show (7 : ℝ) = ((7 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
        rw [h2, h3]
      rw [hpow_B] at hmarkov
      have h4pos : (0 : ℝ) < (4 : ℝ) ^ P.depth := by positivity
      have htail : (∑ t ∈ protoLeafPaths sim.pBar,
            if sim.potOf t > B then ((sim.rawT.evalPMF z) (some t)).toReal else 0) ≤ 1 / 128 := by
        have : (∑ t ∈ protoLeafPaths sim.pBar,
              if sim.potOf t > B then ((sim.rawT.evalPMF z) (some t)).toReal else 0) * 128 ≤ 1 := by
          nlinarith
        linarith
      linarith
    have hraw_small : (P.depth : ℝ) * (400 / (n : ℝ) ^ 5) ≤ 1 / 128 :=
      root_tv_error_small hn hm hdepth
    have hcomb := isTVClose_trans (isTVClose_trans htv_round htv_trunc) htv_raw
    exact isTVClose_mono hcomb (by linarith)
  · intro s t hmem
    have hfs_supp : f s ∈ (sim.truncT B).toPMF.support := (mem_filter.mp (hf_mem s)).2
    obtain ⟨o, ho, hoeq⟩ := (leafMem_map_iff (toOptTranscript sim.pBar) (f s) (some t)).mp hmem
    cases o with
    | none => simp [toOptTranscript_none] at hoeq
    | some u =>
      simp only [toOptTranscript_some] at hoeq
      by_cases hu : u ∈ protoLeafPaths sim.pBar
      · simp only [hu, ↓reduceDIte, Option.some.injEq] at hoeq
        have hu_eq : u = t.1 := congrArg Subtype.val hoeq
        subst hu_eq
        have hrm := leafMem_of_mem_toPMF_support (sim.truncT B) hfs_supp ho
        obtain ⟨_, h1, h2, h3, h4⟩ := sim.hLeaf B t.1 hB_nn hrm
        rw [hpd0, zero_add] at h3
        exact ⟨h1, h2, h3.trans h4⟩
      · simp [hu] at hoeq
  · intro z s t heval
    have hz0 : ConsistentWith z (fun _ : Fin n => (none : Option Bool)) := fun _ _ h => by cases h
    have hfs_supp : f s ∈ (sim.truncT B).toPMF.support := (mem_filter.mp (hf_mem s)).2
    have hmap_eval : toOptTranscript sim.pBar ((f s).eval z) = some t := by
      have : (T s).eval z = toOptTranscript sim.pBar ((f s).eval z) := by
        dsimp only [T]
        induction f s with
        | leaf _ => rfl
        | node i _ _ ih0 ih1 =>
          simp only [DecisionTree.map, DecisionTree.eval_node]
          cases z i <;> simp [ih0, ih1]
      rwa [← this]
    cases ho : (f s).eval z with
    | none => rw [ho] at hmap_eval; simp [toOptTranscript_none] at hmap_eval
    | some u =>
      rw [ho] at hmap_eval
      simp only [toOptTranscript_some] at hmap_eval
      by_cases hu : u ∈ protoLeafPaths sim.pBar
      · simp only [hu, ↓reduceDIte, Option.some.injEq] at hmap_eval
        have hu_eq : u = t.1 := congrArg Subtype.val hmap_eval
        subst hu_eq
        have htr_ne : ((sim.truncT B).evalPMF z) (some t.1) ≠ 0 := by
          rw [(sim.truncT B).evalPMF_eq_map_toPMF z, PMF.map_apply]
          intro hzero
          have := (tsum_eq_zero_iff.mp hzero) (f s)
          simp only [ho] at this
          exact hfs_supp this
        rw [sim.hTruncEq z hz0 B hB_nn t.1] at htr_ne
        by_cases hpot : sim.potOf t.1 ≤ B
        · simp only [hpot, ↓reduceIte] at htr_ne
          exact sim.hCons z hz0 t.1 htr_ne
        · simp only [hpot, ↓reduceIte] at htr_ne; exact absurd rfl htr_ne
      · simp [hu] at hmap_eval

end Papers.lipics_stacs_2019_59
