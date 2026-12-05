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

public import Papers.lipics_stacs_2019_59.SimulationAliceCore

/-!
# Alice Step Potential Expectation, TV Bounds, and Assembly

This module proves the exponential-potential bound (`hExp`) and total-variation closeness bound
(`hTV`) for `AliceCtx`, and assembles `simStepAlice` returning `SimData (.alice s p₀ p₁) ρ X Y`.
-/

namespace Papers.lipics_stacs_2019_59

open Cslib Cslib.Communication Cslib.Communication.Lifting Cslib.Probability Finset BigOperators

namespace AliceCtx

variable {n m : ℕ} {α : Type*} {hn : 1024 ≤ n} {hm : m = n ^ 30}
variable {s : (Fin n → Fin m) → Bool}
variable {p₀ p₁ : Protocol (Fin n → Fin m) (Fin n → Fin m → Bool) α}
variable {ρ : PartialAssignment n}
variable {X : Finset (Fin n → Fin m)} {Y : Finset (Fin n → Fin m → Bool)}

/-- Exponential potential bound `E[2^(pot / 2)] ≤ 4 ^ (alice s p₀ p₁).depth`. -/
public theorem hExp (d : AliceCtx hn hm s p₀ p₁ ρ X Y)
    (z : Fin n → Bool) (hz : ConsistentWith z ρ) :
    ∑ t ∈ protoLeafPaths d.pBar,
      (((RandDT.branch d.w d.hw d.hwsum d.rawBranch).evalPMF z) (some t)).toReal *
        (2 : ℝ) ^ (d.potOf t / 2) ≤
      (4 : ℝ) ^ (Protocol.alice s p₀ p₁).depth := by
  classical
  have hXpos : (0 : ℝ) < X.card := by exact_mod_cast d.hstruct.1.card_pos
  have hterm_bind : ∀ t ∈ protoLeafPaths d.pBar,
      (((RandDT.branch d.w d.hw d.hwsum d.rawBranch).evalPMF z) (some t)).toReal *
        (2 : ℝ) ^ (d.potOf t / 2) =
      ∑ idx : Fin (d.N + 1), d.w idx *
        (((d.rawBranch idx).evalPMF z (some t)).toReal * (2 : ℝ) ^ (d.potOf t / 2)) := by
    intro t _
    simp only [RandDT.evalPMF_branch, PMF.bind_apply, tsum_fintype]
    rw [ENNReal.toReal_sum (fun idx _ =>
      ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)), sum_mul]
    refine sum_congr rfl fun idx _ => ?_
    rw [ENNReal.toReal_mul, RandDT.finPMF_apply_toReal]; ring
  rw [sum_congr rfl hterm_bind, sum_comm]
  have hidx_bound : ∀ idx : Fin (d.N + 1),
      ∑ t ∈ protoLeafPaths d.pBar, d.w idx *
        (((d.rawBranch idx).evalPMF z (some t)).toReal * (2 : ℝ) ^ (d.potOf t / 2)) ≤
      (if h0 : idx.1 < d.L₀.length then
          ((d.L₀[idx.1]'h0).P.card : ℝ) / Real.sqrt ((d.L₀[idx.1]'h0).wBefore : ℝ) /
            Real.sqrt (X.card : ℝ)
       else if h1 : idx.1 < d.N then
          ((d.L₁[idx.1 - d.L₀.length]'(by have := d.N_eq; omega)).P.card : ℝ) /
            Real.sqrt ((d.L₁[idx.1 - d.L₀.length]'(by have := d.N_eq; omega)).wBefore : ℝ) /
            Real.sqrt (X.card : ℝ)
       else 0) * (4 : ℝ) ^ (max p₀.depth p₁.depth) := by
    intro idx
    rw [← mul_sum]
    rw [rawBranch_eq]
    by_cases h0 : idx.1 < d.L₀.length
    · simp only [h0, ↓reduceDIte, randQueryAssign_evalPMF]
      set q := d.L₀[idx.1]'h0
      set σ := assignUpdateList q.I.toList ρ z
      have pr := d.hprops₀ q (List.getElem_mem h0)
      cases hc : d.childOf₀ q (List.getElem_mem h0) σ with
      | none =>
        have h0s : ∑ t ∈ protoLeafPaths d.pBar,
            (((RandDT.leaf none : RandDT n (Option (List Bool))).evalPMF z) (some t)).toReal *
              (2 : ℝ) ^ (d.potOf t / 2) = 0 := sum_eq_zero fun _ _ => by simp [RandDT.evalPMF_leaf]
        rw [h0s, mul_zero]; positivity
      | some c =>
        have hzσ : ConsistentWith z σ := by
          rw [show σ = extendAssign ρ q.I z by
            simpa [Finset.toList_toFinset] using assignUpdateList_eq_extendAssign q.I.toList ρ z]
          exact (consistentWith_extendAssign_iff ρ pr.1 z z).mpr ⟨hz, fun _ _ => rfl⟩
        have hsum_eq : ∑ t ∈ protoLeafPaths d.pBar,
            (((c.rawT.map (Option.map (pathOf false idx.1 q.I.toList σ ++ ·))).evalPMF z)
              (some t)).toReal * (2 : ℝ) ^ (d.potOf t / 2) =
            (2 : ℝ) ^ (d.ΔS q / 2) * ∑ t' ∈ protoLeafPaths c.pBar,
              (c.rawT.evalPMF z (some t')).toReal * (2 : ℝ) ^ (c.potOf t' / 2) := by
          let pref := pathOf false idx.1 q.I.toList σ
          have hinj : Function.Injective (pref ++ ·) := fun _ _ h => List.append_cancel_left h
          have hsub_img : (protoLeafPaths c.pBar).image (pref ++ ·) ⊆ protoLeafPaths d.pBar := by
            intro t ht; obtain ⟨t', ht', rfl⟩ := mem_image.mp ht
            exact d.hpath_mem₀ idx.1 h0 z t' c hc ht'
          have hzero_out : ∀ t ∈ protoLeafPaths d.pBar,
              t ∉ (protoLeafPaths c.pBar).image (pref ++ ·) →
              (((c.rawT.map (Option.map (pref ++ ·))).evalPMF z) (some t)).toReal *
                (2 : ℝ) ^ (d.potOf t / 2) = 0 := by
            intro t _ hnot
            have hprob0 : ((c.rawT.map (Option.map (pref ++ ·))).evalPMF z) (some t) = 0 := by
              rw [RandDT.evalPMF_map, PMF.map_apply]
              refine tsum_eq_zero_iff.mpr fun o => ?_
              cases o with
              | none => simp
              | some t' =>
                by_cases he : t = pref ++ t'
                · subst he
                  have hne : t' ∉ protoLeafPaths c.pBar := fun hmem =>
                    hnot (mem_image.mpr ⟨t', hmem, rfl⟩)
                  have hp0 : c.rawT.evalPMF z (some t') = 0 := by
                    by_contra hne0; exact hne (c.hRawLeaf z hzσ t' hne0)
                  simp [hp0]
                · simp [Option.map_some, he]
            rw [hprob0, ENNReal.toReal_zero, zero_mul]
          rw [← sum_subset hsub_img hzero_out, sum_image (fun _ _ _ _ h => hinj h), mul_sum]
          refine sum_congr rfl fun t' _ => ?_
          have hprob : ((c.rawT.map (Option.map (pref ++ ·))).evalPMF z) (some (pref ++ t')) =
              c.rawT.evalPMF z (some t') := by
            rw [RandDT.evalPMF_map, PMF.map_apply, tsum_eq_single (some t')]
            · simp
            · intro o ho; cases o with
              | none => simp
              | some t'' =>
                have hne : t' ≠ t'' := fun h => ho (congrArg some h.symm)
                have hne' : pref ++ t' ≠ pref ++ t'' := fun h => hne (hinj h)
                simp [hne']
          rw [hprob, (d.hdecode₀ idx.1 h0 z t' c hc).2, add_div, Real.rpow_add (by norm_num)]
          ring
        rw [hsum_eq]
        have hw2 : d.w idx * (2 : ℝ) ^ (d.ΔS q / 2) =
            (q.P.card : ℝ) / Real.sqrt (q.wBefore : ℝ) / Real.sqrt (X.card : ℝ) := by
          have hpow : (2 : ℝ) ^ (d.ΔS q / 2) =
              Real.sqrt (X.card : ℝ) / Real.sqrt (q.wBefore : ℝ) := by
            have hwposR : (0 : ℝ) < q.wBefore := by exact_mod_cast pr.2.2.2.2.1
            have hr : (2 : ℝ) ^ (d.ΔS q / 2) =
                ((X.card : ℝ) / (q.wBefore : ℝ)) ^ (1 / 2 : ℝ) := by
              rw [ΔS_eq]
              rw [div_eq_mul_inv, Real.rpow_mul (by norm_num),
                Real.rpow_logb (by norm_num) (by norm_num) (div_pos hXpos hwposR), one_div]
            rw [hr, ← Real.sqrt_eq_rpow, Real.sqrt_div hXpos.le]
          simp only [w_eq, h0, ↓reduceDIte, hpow, q]
          have hsq : Real.sqrt (X.card : ℝ) * Real.sqrt (X.card : ℝ) = (X.card : ℝ) :=
            Real.mul_self_sqrt hXpos.le
          have hsq_ne : Real.sqrt (X.card : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hXpos).ne'
          calc (q.P.card : ℝ) / (X.card : ℝ) *
                (Real.sqrt (X.card : ℝ) / Real.sqrt (q.wBefore : ℝ))
              = (Real.sqrt (X.card : ℝ) * (q.P.card : ℝ)) /
                  (Real.sqrt (X.card : ℝ) * (Real.sqrt (X.card : ℝ) *
                    Real.sqrt (q.wBefore : ℝ))) := by
                rw [← mul_assoc (Real.sqrt (X.card : ℝ)), hsq]; ring
            _ = (q.P.card : ℝ) / (Real.sqrt (X.card : ℝ) * Real.sqrt (q.wBefore : ℝ)) :=
                mul_div_mul_left _ _ hsq_ne
            _ = (q.P.card : ℝ) / Real.sqrt (q.wBefore : ℝ) / Real.sqrt (X.card : ℝ) := by
                rw [div_div, mul_comm]
        have hexp_c : ∑ t' ∈ protoLeafPaths c.pBar,
            (c.rawT.evalPMF z (some t')).toReal * (2 : ℝ) ^ (c.potOf t' / 2) ≤
            (4 : ℝ) ^ max p₀.depth p₁.depth :=
          (c.hExp z hzσ).trans (pow_le_pow_right₀ (by norm_num) (le_max_left _ _))
        calc d.w idx * ((2 : ℝ) ^ (d.ΔS q / 2) * ∑ t' ∈ protoLeafPaths c.pBar,
              (c.rawT.evalPMF z (some t')).toReal * (2 : ℝ) ^ (c.potOf t' / 2))
            = (d.w idx * (2 : ℝ) ^ (d.ΔS q / 2)) * ∑ t' ∈ protoLeafPaths c.pBar,
              (c.rawT.evalPMF z (some t')).toReal * (2 : ℝ) ^ (c.potOf t' / 2) := by ring
          _ ≤ (d.w idx * (2 : ℝ) ^ (d.ΔS q / 2)) * (4 : ℝ) ^ max p₀.depth p₁.depth :=
              mul_le_mul_of_nonneg_left hexp_c (mul_nonneg (d.hw idx) (by positivity))
          _ = _ := by rw [hw2]
    · simp only [h0, ↓reduceDIte]
      by_cases h1 : idx.1 < d.N
      · simp only [h1, ↓reduceDIte, randQueryAssign_evalPMF]
        set j := idx.1 - d.L₀.length
        have hj : j < d.L₁.length := by have := d.N_eq; omega
        set q := d.L₁[j]'hj
        set σ := assignUpdateList q.I.toList ρ z
        have pr := d.hprops₁ q (List.getElem_mem hj)
        cases hc : d.childOf₁ q (List.getElem_mem hj) σ with
        | none =>
          have h0s : ∑ t ∈ protoLeafPaths d.pBar,
              (((RandDT.leaf none : RandDT n (Option (List Bool))).evalPMF z) (some t)).toReal *
                (2 : ℝ) ^ (d.potOf t / 2) = 0 := sum_eq_zero fun _ _ =>
                  by simp [RandDT.evalPMF_leaf]
          rw [h0s, mul_zero]; positivity
        | some c =>
          have hzσ : ConsistentWith z σ := by
            rw [show σ = extendAssign ρ q.I z by
              simpa [Finset.toList_toFinset] using assignUpdateList_eq_extendAssign q.I.toList ρ z]
            exact (consistentWith_extendAssign_iff ρ pr.1 z z).mpr ⟨hz, fun _ _ => rfl⟩
          have hsum_eq : ∑ t ∈ protoLeafPaths d.pBar,
              (((c.rawT.map (Option.map (pathOf true j q.I.toList σ ++ ·))).evalPMF z)
                (some t)).toReal * (2 : ℝ) ^ (d.potOf t / 2) =
              (2 : ℝ) ^ (d.ΔS q / 2) * ∑ t' ∈ protoLeafPaths c.pBar,
                (c.rawT.evalPMF z (some t')).toReal * (2 : ℝ) ^ (c.potOf t' / 2) := by
            let pref := pathOf true j q.I.toList σ
            have hinj : Function.Injective (pref ++ ·) := fun _ _ h => List.append_cancel_left h
            have hsub_img : (protoLeafPaths c.pBar).image (pref ++ ·) ⊆ protoLeafPaths d.pBar := by
              intro t ht; obtain ⟨t', ht', rfl⟩ := mem_image.mp ht
              exact d.hpath_mem₁ j hj z t' c hc ht'
            have hzero_out : ∀ t ∈ protoLeafPaths d.pBar,
                t ∉ (protoLeafPaths c.pBar).image (pref ++ ·) →
                (((c.rawT.map (Option.map (pref ++ ·))).evalPMF z) (some t)).toReal *
                  (2 : ℝ) ^ (d.potOf t / 2) = 0 := by
              intro t _ hnot
              have hprob0 : ((c.rawT.map (Option.map (pref ++ ·))).evalPMF z) (some t) = 0 := by
                rw [RandDT.evalPMF_map, PMF.map_apply]
                refine tsum_eq_zero_iff.mpr fun o => ?_
                cases o with
                | none => simp
                | some t' =>
                  by_cases he : t = pref ++ t'
                  · subst he
                    have hne : t' ∉ protoLeafPaths c.pBar := fun hmem =>
                      hnot (mem_image.mpr ⟨t', hmem, rfl⟩)
                    have hp0 : c.rawT.evalPMF z (some t') = 0 := by
                      by_contra hne0; exact hne (c.hRawLeaf z hzσ t' hne0)
                    simp [hp0]
                  · simp [Option.map_some, he]
              rw [hprob0, ENNReal.toReal_zero, zero_mul]
            rw [← sum_subset hsub_img hzero_out, sum_image (fun _ _ _ _ h => hinj h), mul_sum]
            refine sum_congr rfl fun t' _ => ?_
            have hprob : ((c.rawT.map (Option.map (pref ++ ·))).evalPMF z) (some (pref ++ t')) =
                c.rawT.evalPMF z (some t') := by
              rw [RandDT.evalPMF_map, PMF.map_apply, tsum_eq_single (some t')]
              · simp
              · intro o ho; cases o with
                | none => simp
                | some t'' =>
                  have hne : t' ≠ t'' := fun h => ho (congrArg some h.symm)
                  have hne' : pref ++ t' ≠ pref ++ t'' := fun h => hne (hinj h)
                  simp [hne']
            rw [hprob, (d.hdecode₁ j hj z t' c hc).2, add_div, Real.rpow_add (by norm_num)]
            ring
          rw [hsum_eq]
          have hw2 : d.w idx * (2 : ℝ) ^ (d.ΔS q / 2) =
              (q.P.card : ℝ) / Real.sqrt (q.wBefore : ℝ) / Real.sqrt (X.card : ℝ) := by
            have hpow : (2 : ℝ) ^ (d.ΔS q / 2) =
                Real.sqrt (X.card : ℝ) / Real.sqrt (q.wBefore : ℝ) := by
              have hwposR : (0 : ℝ) < q.wBefore := by exact_mod_cast pr.2.2.2.2.1
              have hr : (2 : ℝ) ^ (d.ΔS q / 2) =
                  ((X.card : ℝ) / (q.wBefore : ℝ)) ^ (1 / 2 : ℝ) := by
                rw [ΔS_eq]
                rw [div_eq_mul_inv, Real.rpow_mul (by norm_num),
                  Real.rpow_logb (by norm_num) (by norm_num) (div_pos hXpos hwposR), one_div]
              rw [hr, ← Real.sqrt_eq_rpow, Real.sqrt_div hXpos.le]
            simp only [w_eq, h0, h1, ↓reduceDIte, hpow, q, j]
            have hsq : Real.sqrt (X.card : ℝ) * Real.sqrt (X.card : ℝ) = (X.card : ℝ) :=
              Real.mul_self_sqrt hXpos.le
            have hsq_ne : Real.sqrt (X.card : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hXpos).ne'
            calc (q.P.card : ℝ) / (X.card : ℝ) *
                  (Real.sqrt (X.card : ℝ) / Real.sqrt (q.wBefore : ℝ))
                = (Real.sqrt (X.card : ℝ) * (q.P.card : ℝ)) /
                    (Real.sqrt (X.card : ℝ) * (Real.sqrt (X.card : ℝ) *
                      Real.sqrt (q.wBefore : ℝ))) := by
                  rw [← mul_assoc (Real.sqrt (X.card : ℝ)), hsq]; ring
              _ = (q.P.card : ℝ) / (Real.sqrt (X.card : ℝ) * Real.sqrt (q.wBefore : ℝ)) :=
                  mul_div_mul_left _ _ hsq_ne
              _ = (q.P.card : ℝ) / Real.sqrt (q.wBefore : ℝ) / Real.sqrt (X.card : ℝ) := by
                  rw [div_div, mul_comm]
          have hexp_c : ∑ t' ∈ protoLeafPaths c.pBar,
              (c.rawT.evalPMF z (some t')).toReal * (2 : ℝ) ^ (c.potOf t' / 2) ≤
              (4 : ℝ) ^ max p₀.depth p₁.depth :=
            (c.hExp z hzσ).trans (pow_le_pow_right₀ (by norm_num) (le_max_right _ _))
          calc d.w idx * ((2 : ℝ) ^ (d.ΔS q / 2) * ∑ t' ∈ protoLeafPaths c.pBar,
                (c.rawT.evalPMF z (some t')).toReal * (2 : ℝ) ^ (c.potOf t' / 2))
              = (d.w idx * (2 : ℝ) ^ (d.ΔS q / 2)) * ∑ t' ∈ protoLeafPaths c.pBar,
                (c.rawT.evalPMF z (some t')).toReal * (2 : ℝ) ^ (c.potOf t' / 2) := by ring
            _ ≤ (d.w idx * (2 : ℝ) ^ (d.ΔS q / 2)) * (4 : ℝ) ^ max p₀.depth p₁.depth :=
                mul_le_mul_of_nonneg_left hexp_c (mul_nonneg (d.hw idx) (by positivity))
            _ = _ := by rw [hw2]
      · simp only [h1, ↓reduceDIte]
        have h0s : ∑ t ∈ protoLeafPaths d.pBar,
            (((RandDT.leaf none : RandDT n (Option (List Bool))).evalPMF z) (some t)).toReal *
              (2 : ℝ) ^ (d.potOf t / 2) = 0 := sum_eq_zero fun _ _ => by simp [RandDT.evalPMF_leaf]
        rw [h0s, mul_zero, zero_mul]
  calc ∑ idx : Fin (d.N + 1), ∑ t ∈ protoLeafPaths d.pBar, d.w idx *
        (((d.rawBranch idx).evalPMF z (some t)).toReal * (2 : ℝ) ^ (d.potOf t / 2))
      ≤ ∑ idx : Fin (d.N + 1),
          (if h0 : idx.1 < d.L₀.length then
              ((d.L₀[idx.1]'h0).P.card : ℝ) / Real.sqrt ((d.L₀[idx.1]'h0).wBefore : ℝ) /
                Real.sqrt (X.card : ℝ)
           else if h1 : idx.1 < d.N then
              ((d.L₁[idx.1 - d.L₀.length]'(by have := d.N_eq; omega)).P.card : ℝ) /
                Real.sqrt ((d.L₁[idx.1 - d.L₀.length]'(by have := d.N_eq; omega)).wBefore : ℝ) /
                Real.sqrt (X.card : ℝ)
           else 0) * (4 : ℝ) ^ (max p₀.depth p₁.depth) := sum_le_sum fun idx _ => hidx_bound idx
    _ = ((∑ j : Fin d.L₀.length,
            ((d.L₀[j.1]'j.2).P.card : ℝ) / Real.sqrt ((d.L₀[j.1]'j.2).wBefore : ℝ)) +
         (∑ j : Fin d.L₁.length,
            ((d.L₁[j.1]'j.2).P.card : ℝ) / Real.sqrt ((d.L₁[j.1]'j.2).wBefore : ℝ))) /
          Real.sqrt (X.card : ℝ) * (4 : ℝ) ^ (max p₀.depth p₁.depth) := by
        rw [← sum_mul]; congr 1
        rw [Fin.sum_univ_castSucc]
        have hlast : ¬ (d.N < d.L₀.length) := by have := d.N_eq; omega
        simp only [Fin.val_last, hlast, lt_self_iff_false, ↓reduceDIte, add_zero]
        have hconv : (∑ i : Fin d.N,
              if h0 : i.castSucc.1 < d.L₀.length then
                ((d.L₀[i.castSucc.1]'h0).P.card : ℝ) /
                  Real.sqrt ((d.L₀[i.castSucc.1]'h0).wBefore : ℝ) / Real.sqrt (X.card : ℝ)
              else if h1 : i.castSucc.1 < d.N then
                have hlt : i.castSucc.1 - d.L₀.length < d.L₁.length := by
                  have : d.N = d.L₀.length + d.L₁.length := rfl; omega
                ((d.L₁[i.castSucc.1 - d.L₀.length]'hlt).P.card : ℝ) /
                  Real.sqrt ((d.L₁[i.castSucc.1 - d.L₀.length]'hlt).wBefore : ℝ) /
                  Real.sqrt (X.card : ℝ)
              else 0) =
            ∑ i : Fin (d.L₀.length + d.L₁.length),
              if h0 : i.1 < d.L₀.length then
                ((d.L₀[i.1]'h0).P.card : ℝ) /
                  Real.sqrt ((d.L₀[i.1]'h0).wBefore : ℝ) / Real.sqrt (X.card : ℝ)
              else if h1 : i.1 < d.N then
                have hlt : i.1 - d.L₀.length < d.L₁.length := by
                  have : d.N = d.L₀.length + d.L₁.length := rfl; omega
                ((d.L₁[i.1 - d.L₀.length]'hlt).P.card : ℝ) /
                  Real.sqrt ((d.L₁[i.1 - d.L₀.length]'hlt).wBefore : ℝ) /
                  Real.sqrt (X.card : ℝ)
              else 0 :=
          Fintype.sum_equiv (finCongr (rfl : d.N = d.L₀.length + d.L₁.length)) _ _ fun _ => rfl
        rw [hconv, Fin.sum_univ_add, add_div, sum_div, sum_div]
        congr 1
        · refine sum_congr rfl fun j _ => by simp [Fin.val_castAdd, j.2]
        · refine sum_congr rfl fun j _ => by
            have ha : ¬ (d.L₀.length + j.1 < d.L₀.length) := by omega
            have hb : d.L₀.length + j.1 < d.N := by have := d.N_eq; omega
            simp [Fin.val_natAdd, ha, hb]
    _ ≤ (2 * Real.sqrt (d.X₀.card : ℝ) + 2 * Real.sqrt (d.X₁.card : ℝ)) /
          Real.sqrt (X.card : ℝ) * (4 : ℝ) ^ (max p₀.depth p₁.depth) := by
        have hs0 : ∑ j : Fin d.L₀.length,
            ((d.L₀[j.1]'j.2).P.card : ℝ) / Real.sqrt ((d.L₀[j.1]'j.2).wBefore : ℝ) =
            (d.L₀.map fun q => (q.P.card : ℝ) / Real.sqrt (q.wBefore : ℝ)).sum := by
          rw [← Fin.sum_univ_getElem]
          exact Fintype.sum_equiv (finCongr (List.length_map _).symm) _ _ fun j => by simp
        have hs1 : ∑ j : Fin d.L₁.length,
            ((d.L₁[j.1]'j.2).P.card : ℝ) / Real.sqrt ((d.L₁[j.1]'j.2).wBefore : ℝ) =
            (d.L₁.map fun q => (q.P.card : ℝ) / Real.sqrt (q.wBefore : ℝ)).sum := by
          rw [← Fin.sum_univ_getElem]
          exact Fintype.sum_equiv (finCongr (List.length_map _).symm) _ _ fun j => by simp
        rw [hs0, hs1]; gcongr
        · exact d.hsqrt₀
        · exact d.hsqrt₁
    _ ≤ 4 * (4 : ℝ) ^ (max p₀.depth p₁.depth) := by
        have h0le : Real.sqrt (d.X₀.card : ℝ) ≤ Real.sqrt (X.card : ℝ) :=
          Real.sqrt_le_sqrt (by exact_mod_cast card_le_card (filter_subset _ _))
        have h1le : Real.sqrt (d.X₁.card : ℝ) ≤ Real.sqrt (X.card : ℝ) :=
          Real.sqrt_le_sqrt (by exact_mod_cast card_le_card (filter_subset _ _))
        have hfrac : (2 * Real.sqrt (d.X₀.card : ℝ) + 2 * Real.sqrt (d.X₁.card : ℝ)) /
            Real.sqrt (X.card : ℝ) ≤ 4 := by
          rw [div_le_iff₀ (Real.sqrt_pos.mpr hXpos)]; linarith
        gcongr
    _ = (4 : ℝ) ^ (Protocol.alice s p₀ p₁).depth := by
        simp [Protocol.depth, pow_succ']

/-- Partition index of `x` across `d.L₀`, `d.L₁`, and the remainder. -/
private def partOf (d : AliceCtx hn hm s p₀ p₁ ρ X Y) (x : Fin n → Fin m) : Fin (d.N + 1) :=
  match (List.finRange d.L₀.length).find? (fun j => decide (x ∈ (d.L₀[j.1]'j.2).P)) with
  | some j => ⟨j.1, by have := d.N_eq; omega⟩
  | none =>
    match (List.finRange d.L₁.length).find? (fun j => decide (x ∈ (d.L₁[j.1]'j.2).P)) with
    | some j => ⟨d.L₀.length + j.1, by have := d.N_eq; omega⟩
    | none => Fin.last d.N

/-- Total-variation closeness bound `≤ (alice s p₀ p₁).depth * (400 / n^5)`. -/
public theorem hTV (d : AliceCtx hn hm s p₀ p₁ ρ X Y)
    (z : Fin n → Bool) (hz : ConsistentWith z ρ) :
    ∃ hne : ((X ×ˢ Y).filter fun p => ind p.1 p.2 = z).Nonempty,
      IsTVClose (((Protocol.alice s p₀ p₁).depth : ℝ) * (400 / (n : ℝ) ^ 5))
        (((RandDT.branch d.w d.hw d.hwsum d.rawBranch).evalPMF z).map (toOptTranscript d.pBar))
        ((PMF.uniformOfFinset ((X ×ˢ Y).filter fun p => ind p.1 p.2 = z) hne).map
          fun p => some (protoTranscriptOf d.pBar p.1 p.2)) := by
  have hXpos : (0 : ℝ) < X.card := by exact_mod_cast d.hstruct.1.card_pos
  have hlogn_nn : 0 ≤ Real.logb 2 n :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ n by omega))
  have hYD52 : deficiency Y ≤ (n : ℝ) ^ (5 / 2 : ℝ) := by
    have h1 : 0 ≤ 5 * ((Protocol.alice s p₀ p₁).depth : ℝ) * Real.logb 2 n +
        ((Protocol.alice s p₀ p₁).depth : ℝ) + (freePos ρ).card := by positivity
    linarith [d.hYD]
  have hYD3 : deficiency Y ≤ (n : ℝ) ^ 3 := by
    linarith [rpow_five_halves_add_le_cube hn]
  obtain ⟨hne, htvX, _⟩ := (lemma8 (by omega) hm d.hstruct hYD3).1 z hz
  refine ⟨hne, ?_⟩
  set slice := (X ×ˢ Y).filter fun p => ind p.1 p.2 = z
  let part : (Fin n → Fin m) → Fin (d.N + 1) := d.partOf
  have hdisj_01 : ∀ q₀ ∈ d.L₀, ∀ q₁ ∈ d.L₁, Disjoint q₀.P q₁.P := fun q₀ hq₀ q₁ hq₁ =>
    d.hXdisj.mono (d.hL₀sub q₀ hq₀) (d.hL₁sub q₁ hq₁)
  have hpart_eq₀ : ∀ (j : Fin d.L₀.length) (x : Fin n → Fin m),
      x ∈ (d.L₀[j.1]'j.2).P → part x = ⟨j.1, by have := d.N_eq; omega⟩ := by
    intro j x hx
    dsimp only [part, partOf]
    cases hf : (List.finRange d.L₀.length).find? (fun k => decide (x ∈ (d.L₀[k.1]'k.2).P)) with
    | none =>
      have := List.find?_eq_none.mp hf j (List.mem_finRange j); simp [hx] at this
    | some k =>
      have hkx : x ∈ (d.L₀[k.1]'k.2).P := of_decide_eq_true (by simpa using List.find?_some hf)
      have hkj : k = j := by
        by_contra hne'
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne') with hlt | hgt
        · exact disjoint_left.mp
            ((List.pairwise_iff_getElem.mp d.hPW₀) k.1 j.1 k.2 j.2 hlt) hkx hx
        · exact disjoint_left.mp
            ((List.pairwise_iff_getElem.mp d.hPW₀) j.1 k.1 j.2 k.2 hgt) hx hkx
      subst hkj; rfl
  have hpart_eq₁ : ∀ (j : Fin d.L₁.length) (x : Fin n → Fin m),
      x ∈ (d.L₁[j.1]'j.2).P → part x = ⟨d.L₀.length + j.1, by have := d.N_eq; omega⟩ := by
    intro j x hx
    have hnot0 : ∀ k : Fin d.L₀.length, x ∉ (d.L₀[k.1]'k.2).P := fun k hxk =>
      disjoint_left.mp (hdisj_01 _ (List.getElem_mem k.2) _ (List.getElem_mem j.2)) hxk hx
    have hf0 : (List.finRange d.L₀.length).find?
        (fun k => decide (x ∈ (d.L₀[k.1]'k.2).P)) = none :=
      List.find?_eq_none.mpr fun k _ => by simp [hnot0 k]
    dsimp only [part, partOf]; rw [hf0]
    cases hf : (List.finRange d.L₁.length).find? (fun k => decide (x ∈ (d.L₁[k.1]'k.2).P)) with
    | none =>
      have := List.find?_eq_none.mp hf j (List.mem_finRange j); simp [hx] at this
    | some k =>
      have hkx : x ∈ (d.L₁[k.1]'k.2).P := of_decide_eq_true (by simpa using List.find?_some hf)
      have hkj : k = j := by
        by_contra hne'
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne') with hlt | hgt
        · exact disjoint_left.mp
            ((List.pairwise_iff_getElem.mp d.hPW₁) k.1 j.1 k.2 j.2 hlt) hkx hx
        · exact disjoint_left.mp
            ((List.pairwise_iff_getElem.mp d.hPW₁) j.1 k.1 j.2 k.2 hgt) hx hkx
      subst hkj; rfl
  have hpart_rem : ∀ x ∈ d.Wrem₀ ∪ d.Wrem₁, part x = Fin.last d.N := by
    intro x hx
    have hnot0 : ∀ k : Fin d.L₀.length, x ∉ (d.L₀[k.1]'k.2).P := fun k hxk => by
      rcases mem_union.mp hx with h0 | h1
      · exact disjoint_left.mp (d.hDisj₀ _ (List.getElem_mem k.2)) hxk h0
      · exact disjoint_left.mp d.hXdisj (d.hL₀sub _ (List.getElem_mem k.2) hxk) (d.hW₁sub h1)
    have hnot1 : ∀ k : Fin d.L₁.length, x ∉ (d.L₁[k.1]'k.2).P := fun k hxk => by
      rcases mem_union.mp hx with h0 | h1
      · exact disjoint_left.mp d.hXdisj (d.hW₀sub h0) (d.hL₁sub _ (List.getElem_mem k.2) hxk)
      · exact disjoint_left.mp (d.hDisj₁ _ (List.getElem_mem k.2)) hxk h1
    have hf0 : (List.finRange d.L₀.length).find?
        (fun k => decide (x ∈ (d.L₀[k.1]'k.2).P)) = none :=
      List.find?_eq_none.mpr fun k _ => by simp [hnot0 k]
    have hf1 : (List.finRange d.L₁.length).find?
        (fun k => decide (x ∈ (d.L₁[k.1]'k.2).P)) = none :=
      List.find?_eq_none.mpr fun k _ => by simp [hnot1 k]
    dsimp only [part, partOf]; rw [hf0, hf1]
  have hpart_iff₀ : ∀ (j : Fin d.L₀.length) (x : Fin n → Fin m), x ∈ X →
      (part x = ⟨j.1, by have := d.N_eq; omega⟩ ↔ x ∈ (d.L₀[j.1]'j.2).P) := by
    intro j x hx
    refine ⟨fun hp => ?_, hpart_eq₀ j x⟩
    by_contra hnot
    rw [← d.hXunion] at hx
    rcases mem_union.mp hx with hx0 | hx1
    · rcases d.hcov₀ x hx0 with hrem | ⟨q, hq, hxq⟩
      · have := hpart_rem x (mem_union_left _ hrem); rw [this] at hp
        have : d.N = j.1 := congrArg Fin.val hp; rw [N_eq] at this; omega
      · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hq
        have := hpart_eq₀ ⟨k, hk⟩ x hxq; rw [this] at hp
        have hkj : k = j.1 := congrArg Fin.val hp; subst hkj; exact hnot hxq
    · rcases d.hcov₁ x hx1 with hrem | ⟨q, hq, hxq⟩
      · have := hpart_rem x (mem_union_right _ hrem); rw [this] at hp
        have : d.N = j.1 := congrArg Fin.val hp; rw [N_eq] at this; omega
      · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hq
        have := hpart_eq₁ ⟨k, hk⟩ x hxq; rw [this] at hp
        have : d.L₀.length + k = j.1 := congrArg Fin.val hp; omega
  have hpart_iff₁ : ∀ (j : Fin d.L₁.length) (x : Fin n → Fin m), x ∈ X →
      (part x = ⟨d.L₀.length + j.1, by have := d.N_eq; omega⟩ ↔ x ∈ (d.L₁[j.1]'j.2).P) := by
    intro j x hx
    refine ⟨fun hp => ?_, hpart_eq₁ j x⟩
    by_contra hnot
    rw [← d.hXunion] at hx
    rcases mem_union.mp hx with hx0 | hx1
    · rcases d.hcov₀ x hx0 with hrem | ⟨q, hq, hxq⟩
      · have := hpart_rem x (mem_union_left _ hrem); rw [this] at hp
        have : d.N = d.L₀.length + j.1 := congrArg Fin.val hp; rw [N_eq] at this; omega
      · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hq
        have := hpart_eq₀ ⟨k, hk⟩ x hxq; rw [this] at hp
        have : k = d.L₀.length + j.1 := congrArg Fin.val hp; omega
    · rcases d.hcov₁ x hx1 with hrem | ⟨q, hq, hxq⟩
      · have := hpart_rem x (mem_union_right _ hrem); rw [this] at hp
        have : d.N = d.L₀.length + j.1 := congrArg Fin.val hp; rw [N_eq] at this; omega
      · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hq
        have := hpart_eq₁ ⟨k, hk⟩ x hxq; rw [this] at hp
        have hkj : d.L₀.length + k = d.L₀.length + j.1 := congrArg Fin.val hp
        have hkj' : k = j.1 := by omega
        subst hkj'; exact hnot hxq
  let pPart : PMF (Fin (d.N + 1)) := RandDT.finPMF d.w d.hw d.hwsum
  let qPart : PMF (Fin (d.N + 1)) := (PMF.uniformOfFinset slice hne).map (fun p => part p.1)
  have hpPart_eq : (PMF.uniformOfFinset X d.hstruct.1).map part = pPart := by
    ext idx
    rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top _ idx),
      ← ENNReal.ofReal_toReal (pPart.apply_ne_top idx)]
    congr 1
    rw [RandDT.finPMF_apply_toReal, PMF.map_apply,
      tsum_eq_sum (s := X) (fun x hx => by simp [PMF.uniformOfFinset_apply, hx]),
      ENNReal.toReal_sum (fun x _ => by
        split_ifs <;> [exact PMF.apply_ne_top _ x; exact ENNReal.zero_ne_top])]
    suffices hS : ∃ S : Finset (Fin n → Fin m), S ⊆ X ∧
        (∀ x ∈ X, part x = idx ↔ x ∈ S) ∧ (S.card : ℝ) / (X.card : ℝ) = d.w idx by
      obtain ⟨S, hSX, hiff, hcard⟩ := hS
      rw [← hcard, ← sum_subset hSX]
      · trans ∑ _x ∈ S, (1 : ℝ) / (X.card : ℝ)
        · refine sum_congr rfl fun x hx => ?_
          have h1 : idx = part x := ((hiff x (hSX hx)).mpr hx).symm
          simp [h1, PMF.uniformOfFinset_apply, hSX hx, ENNReal.toReal_inv]
        · rw [sum_const, nsmul_eq_mul, mul_one_div]
      · intro x hx hnot
        have hne : idx ≠ part x := fun h => hnot ((hiff x hx).mp h.symm)
        simp [hne]
    rw [w_eq]
    by_cases h0 : idx.1 < d.L₀.length
    · simp only [h0, ↓reduceDIte]
      refine ⟨(d.L₀[idx.1]'h0).P,
        (d.hL₀sub _ (List.getElem_mem h0)).trans (filter_subset _ _), fun x hx => ?_, rfl⟩
      exact hpart_iff₀ ⟨idx.1, h0⟩ x hx
    · simp only [h0, ↓reduceDIte]
      by_cases h1 : idx.1 < d.N
      · simp only [h1, ↓reduceDIte]
        set j := idx.1 - d.L₀.length
        have hj : j < d.L₁.length := by have := d.N_eq; omega
        refine ⟨(d.L₁[j]'hj).P,
          (d.hL₁sub _ (List.getElem_mem hj)).trans (filter_subset _ _), fun x hx => ?_, rfl⟩
        have heq : (⟨d.L₀.length + j, by have := d.N_eq; omega⟩ : Fin (d.N + 1)) = idx :=
          Fin.ext (by dsimp [j]; omega)
        have hiff := hpart_iff₁ ⟨j, hj⟩ x hx
        rwa [heq] at hiff
      · simp only [h1, ↓reduceDIte]
        have heq : idx = Fin.last d.N := Fin.ext (by simp only [Fin.val_last]; omega)
        rw [heq]
        have hdisj_rem : Disjoint d.Wrem₀ d.Wrem₁ := d.hXdisj.mono d.hW₀sub d.hW₁sub
        refine ⟨d.Wrem₀ ∪ d.Wrem₁,
          union_subset (d.hW₀sub.trans (filter_subset _ _))
            (d.hW₁sub.trans (filter_subset _ _)),
          fun x hx => ?_, by rw [card_union_of_disjoint hdisj_rem, Nat.cast_add]⟩
        refine ⟨fun hp => ?_, fun hx' => hpart_rem x hx'⟩
        rw [← d.hXunion] at hx
        rcases mem_union.mp hx with hx0 | hx1
        · rcases d.hcov₀ x hx0 with hr | ⟨q, hq, hxq⟩
          · exact mem_union_left _ hr
          · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hq
            have := hpart_eq₀ ⟨k, hk⟩ x hxq; rw [this] at hp
            have : k = d.N := congrArg Fin.val hp; rw [N_eq] at this; omega
        · rcases d.hcov₁ x hx1 with hr | ⟨q, hq, hxq⟩
          · exact mem_union_right _ hr
          · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hq
            have := hpart_eq₁ ⟨k, hk⟩ x hxq; rw [this] at hp
            have : d.L₀.length + k = d.N := congrArg Fin.val hp; rw [N_eq] at this; omega
  have htv_part : IsTVClose (64 / (n : ℝ) ^ 5) pPart qPart := by
    have h1 := isTVClose_map (isTVClose_symm htvX) part
    rw [hpPart_eq] at h1
    simpa [qPart, PMF.map_comp, Function.comp_def] using h1
  let simCond : Fin (d.N + 1) → PMF (Option (ProtoTranscript d.pBar)) := fun idx =>
    ((d.rawBranch idx).evalPMF z).map (toOptTranscript d.pBar)
  let realCond : Fin (d.N + 1) → PMF (Option (ProtoTranscript d.pBar)) := fun idx =>
    let sl_i := slice.filter fun p => part p.1 = idx
    if h : sl_i.Nonempty then
      (PMF.uniformOfFinset sl_i h).map fun p => some (protoTranscriptOf d.pBar p.1 p.2)
    else PMF.pure none
  have hsim_eq :
      ((RandDT.branch d.w d.hw d.hwsum d.rawBranch).evalPMF z).map (toOptTranscript d.pBar) =
      pPart.bind simCond := by
    simp [RandDT.evalPMF_branch, PMF.map_bind, pPart, simCond]
  have hreal_eq : (PMF.uniformOfFinset slice hne).map
      (fun p => some (protoTranscriptOf d.pBar p.1 p.2)) = qPart.bind realCond :=
    slice_cond_bind_eq hne (fun p => part p.1)
      (fun p => some (protoTranscriptOf d.pBar p.1 p.2)) (PMF.pure none)
  let isBadQ : PeelPiece n m → Prop := fun q =>
    2 * 2 ^ q.I.card * (Y.filter fun y => ∀ i ∈ q.I, y i (q.α i) = z i).card < Y.card
  let δ : Fin (d.N + 1) → ℝ := fun idx =>
    if h0 : idx.1 < d.L₀.length then
      if isBadQ (d.L₀[idx.1]'h0) then 1 else (p₀.depth : ℝ) * (400 / (n : ℝ) ^ 5)
    else if h1 : idx.1 < d.N then
      if isBadQ (d.L₁[idx.1 - d.L₀.length]'(by have := d.N_eq; omega)) then 1
      else (p₁.depth : ℝ) * (400 / (n : ℝ) ^ 5)
    else 1
  have hclose : ∀ idx : Fin (d.N + 1), IsTVClose (δ idx) (simCond idx) (realCond idx) :=
    fun idx => by
    dsimp only [δ, simCond, realCond]
    by_cases h0 : idx.1 < d.L₀.length
    · simp only [h0, ↓reduceDIte]
      set q := d.L₀[idx.1]'h0
      by_cases hbad : isBadQ q
      · simp only [hbad, ↓reduceIte]; exact isTVClose_one _ _
      · simp only [hbad, ↓reduceIte]
        set σ := assignUpdateList q.I.toList ρ z
        have hσ_agree : ∀ i ∉ q.I, σ i = ρ i := fun i hi => by
          dsimp only [σ]; rw [assignUpdateList_apply]; simp [hi]
        have hσ_some : ∀ i ∈ q.I, (σ i).isSome := fun i hi => by
          dsimp only [σ]; rw [assignUpdateList_apply]; simp [hi]
        have hYeq : d.Yfiber q σ = Y.filter fun y => ∀ i ∈ q.I, y i (q.α i) = z i := by
          rw [d.hYfiber_eq]; ext y; simp
        have hgood : Y.card ≤ 2 * 2 ^ q.I.card * (d.Yfiber q σ).card := by
          rw [hYeq]; exact not_lt.mp hbad
        obtain ⟨c, hc⟩ := d.childOf₀_isSome_of (q := q) (List.getElem_mem h0) hσ_agree hσ_some hgood
        have hzσ : ConsistentWith z σ := by
          rw [show σ = extendAssign ρ q.I z by
            simpa [Finset.toList_toFinset] using assignUpdateList_eq_extendAssign q.I.toList ρ z]
          exact (consistentWith_extendAssign_iff ρ (d.hprops₀ q (List.getElem_mem h0)).1 z z).mpr
            ⟨hz, fun _ _ => rfl⟩
        obtain ⟨hne_c, htv_c⟩ := c.hTV z hzσ
        have hsl_eq : (slice.filter fun p => part p.1 = idx) =
            ((q.P ×ˢ d.Yfiber q σ).filter fun p => ind p.1 p.2 = z) := by
          ext ⟨x, y⟩
          simp only [slice, mem_filter, mem_product]
          have heq : idx = ⟨idx.1, by have := d.N_eq; omega⟩ := Fin.ext rfl
          constructor
          · rintro ⟨⟨⟨hxX, hyY⟩, hind⟩, hpart⟩
            have hxq : x ∈ q.P := (hpart_iff₀ ⟨idx.1, h0⟩ x hxX).mp (heq ▸ hpart)
            have hyf : y ∈ d.Yfiber q σ := by
              rw [hYeq]; refine mem_filter.mpr ⟨hyY, fun i hi => ?_⟩
              have hfx := (d.hprops₀ q (List.getElem_mem h0)).2.2.1 x hxq i hi
              simpa [ind, hfx] using congrFun hind i
            exact ⟨⟨hxq, hyf⟩, hind⟩
          · rintro ⟨⟨hxq, hyf⟩, hind⟩
            have hxX : x ∈ X := (d.hL₀sub q (List.getElem_mem h0)).trans (filter_subset _ _) hxq
            exact ⟨⟨⟨hxX, filter_subset _ _ hyf⟩, hind⟩,
              by rw [heq]; exact hpart_eq₀ ⟨idx.1, h0⟩ x hxq⟩
        have hne_i : (slice.filter fun p => part p.1 = idx).Nonempty := hsl_eq ▸ hne_c
        simp only [hne_i, ↓reduceDIte]
        let pref := pathOf false idx.1 q.I.toList σ
        let emb : Option (ProtoTranscript c.pBar) → Option (ProtoTranscript d.pBar) :=
          Option.map fun t => ⟨pref ++ t.1, d.hpath_mem₀ idx.1 h0 z t.1 c hc t.2⟩
        have hmap_sim : ((d.rawBranch idx).evalPMF z).map (toOptTranscript d.pBar) =
            ((c.rawT.evalPMF z).map (toOptTranscript c.pBar)).map emb := by
          simp only [rawBranch_eq, h0, ↓reduceDIte, randQueryAssign_evalPMF]
          have hc' : d.childOf₀ (d.L₀[idx.1]'h0) (List.getElem_mem h0)
              (assignUpdateList (d.L₀[idx.1]'h0).I.toList ρ z) = some c := hc
          rw [hc', RandDT.evalPMF_map, PMF.map_comp, PMF.map_comp]
          congr 1; funext o
          cases o with
          | none => rfl
          | some t' =>
            simp only [Function.comp_def, Option.map_some, toOptTranscript_some, emb, pref]
            by_cases ht' : t' ∈ protoLeafPaths c.pBar
            · have hpm := d.hpath_mem₀ idx.1 h0 z t' c hc ht'
              simp only [ht', hpm, ↓reduceDIte, Option.map_some]
              rfl
            · have hnot : pathOf false idx.1 q.I.toList σ ++ t' ∉ protoLeafPaths d.pBar := by
                intro hmem
                simp only [pathOf_eq, List.cons_append, List.append_assoc, pBar_eq, pBar₀_eq,
                  protoLeafPaths_alice, mem_union, mem_image] at hmem
                rcases hmem with ⟨u, hu, hu_eq⟩ | ⟨_, _, hu_eq⟩
                · injection hu_eq with _ hu_eq'; subst hu_eq'
                  have hjc : idx.1 < d.cases₀.length := by simpa [cases₀_eq] using h0
                  have hbq := protoLeafPaths_aliceSwitch_get_rev d.cases₀ (protoMapUnit p₀) hjc _ hu
                  dsimp only [σ] at hbq
                  rw [d.hcases₀_get idx.1 h0, hpath_bits q ρ z] at hbq
                  have hfin := protoLeafPaths_bobQueryAssign_rev q.I.toList q.α ρ _ z t' hbq
                  simp only [q, hc'] at hfin
                  exact ht' hfin
                · cases hu_eq
              dsimp only [q, σ] at hnot
              simp only [ht', hnot, ↓reduceDIte, Option.map_none]
        have hmap_real : (PMF.uniformOfFinset _ hne_i).map
              (fun p => some (protoTranscriptOf d.pBar p.1 p.2)) =
            ((PMF.uniformOfFinset _ hne_c).map
              (fun p => some (protoTranscriptOf c.pBar p.1 p.2))).map emb := by
          rw [PMF.map_comp]
          have huf : PMF.uniformOfFinset _ hne_i = PMF.uniformOfFinset _ hne_c := by
            ext p; simp [PMF.uniformOfFinset_apply, hsl_eq]
          rw [huf]
          ext out
          simp only [PMF.map_apply]
          refine tsum_congr fun ⟨x, y⟩ => ?_
          by_cases hm' : (x, y) ∈ (q.P ×ˢ d.Yfiber q σ).filter fun p => ind p.1 p.2 = z
          · obtain ⟨hmem, _⟩ := mem_filter.mp hm'
            obtain ⟨hxq, hyf⟩ := mem_product.mp hmem
            dsimp only at hxq hyf
            rw [hYeq] at hyf
            have hsx : s x = false := (mem_filter.mp (d.hL₀sub q (List.getElem_mem h0) hxq)).2
            have hjc : idx.1 < d.cases₀.length := by simpa [cases₀_eq] using h0
            have hybits : q.I.toList.map (fun i => y i (q.α i)) = q.I.toList.map z := by
              refine List.map_congr_left fun i hi => ?_
              exact (mem_filter.mp hyf).2 i (Finset.mem_toList.mp hi)
            have hyupd : assignUpdateList q.I.toList ρ (fun i => y i (q.α i)) = σ := by
              funext i; dsimp only [σ]; rw [assignUpdateList_apply, assignUpdateList_apply]
              by_cases hi : i ∈ q.I.toList
              · simp [hi, (mem_filter.mp hyf).2 i (Finset.mem_toList.mp hi)]
              · simp [hi]
            have htr : protoTranscriptOf d.pBar x y =
                ⟨pref ++ (protoTranscriptOf c.pBar x y).1,
                  d.hpath_mem₀ idx.1 h0 z _ c hc (protoTranscriptOf c.pBar x y).2⟩ := by
              apply Subtype.ext
              simp only [protoTranscriptOf_eq, pBar_eq, pBar₀_eq, protoTrace_alice, hsx,
                Bool.false_eq_true,
                ↓reduceIte, pref, pathOf_eq, List.cons_append, List.append_assoc]
              dsimp only [σ]; rw [hpath_bits q ρ z]
              congr 1
              rw [protoTrace_aliceSwitch_get d.cases₀ _ d.hcases₀_PW hjc
                (by rw [d.hcases₀_get idx.1 h0]; exact hxq) y]
              congr 1
              rw [d.hcases₀_get idx.1 h0]
              dsimp only
              rw [protoTrace_bobQueryAssign, hybits, hyupd]
              simp [σ, q, hc]
            simp [emb, Option.map_some, htr, PMF.uniformOfFinset_apply]
          · simp [PMF.uniformOfFinset_apply, hm']
        rw [hmap_sim, hmap_real]
        exact isTVClose_map htv_c emb
    · simp only [h0, ↓reduceDIte]
      by_cases h1 : idx.1 < d.N
      · simp only [h1, ↓reduceDIte]
        set j := idx.1 - d.L₀.length
        have hj : j < d.L₁.length := by have := d.N_eq; omega
        set q := d.L₁[j]'hj
        by_cases hbad : isBadQ q
        · simp only [hbad, ↓reduceIte]; exact isTVClose_one _ _
        · simp only [hbad, ↓reduceIte]
          set σ := assignUpdateList q.I.toList ρ z
          have hσ_agree : ∀ i ∉ q.I, σ i = ρ i := fun i hi => by
            dsimp only [σ]; rw [assignUpdateList_apply]; simp [hi]
          have hσ_some : ∀ i ∈ q.I, (σ i).isSome := fun i hi => by
            dsimp only [σ]; rw [assignUpdateList_apply]; simp [hi]
          have hYeq : d.Yfiber q σ = Y.filter fun y => ∀ i ∈ q.I, y i (q.α i) = z i := by
            rw [d.hYfiber_eq]; ext y; simp
          have hgood : Y.card ≤ 2 * 2 ^ q.I.card * (d.Yfiber q σ).card := by
            rw [hYeq]; exact not_lt.mp hbad
          obtain ⟨c,
            hc⟩ := d.childOf₁_isSome_of (q := q) (List.getElem_mem hj) hσ_agree hσ_some hgood
          have hzσ : ConsistentWith z σ := by
            rw [show σ = extendAssign ρ q.I z by
              simpa [Finset.toList_toFinset] using assignUpdateList_eq_extendAssign q.I.toList ρ z]
            exact (consistentWith_extendAssign_iff ρ
              (d.hprops₁ q (List.getElem_mem hj)).1 z z).mpr ⟨hz, fun _ _ => rfl⟩
          obtain ⟨hne_c, htv_c⟩ := c.hTV z hzσ
          have hsl_eq : (slice.filter fun p => part p.1 = idx) =
              ((q.P ×ˢ d.Yfiber q σ).filter fun p => ind p.1 p.2 = z) := by
            ext ⟨x, y⟩
            simp only [slice, mem_filter, mem_product]
            have heq : idx = ⟨d.L₀.length + j, by simp only [N_eq, j]; omega⟩ :=
              Fin.ext (by dsimp [j]; omega)
            constructor
            · rintro ⟨⟨⟨hxX, hyY⟩, hind⟩, hpart⟩
              have hxq : x ∈ q.P := (hpart_iff₁ ⟨j, hj⟩ x hxX).mp (heq ▸ hpart)
              have hyf : y ∈ d.Yfiber q σ := by
                rw [hYeq]; refine mem_filter.mpr ⟨hyY, fun i hi => ?_⟩
                have hfx := (d.hprops₁ q (List.getElem_mem hj)).2.2.1 x hxq i hi
                simpa [ind, hfx] using congrFun hind i
              exact ⟨⟨hxq, hyf⟩, hind⟩
            · rintro ⟨⟨hxq, hyf⟩, hind⟩
              have hxX : x ∈ X := (d.hL₁sub q (List.getElem_mem hj)).trans (filter_subset _ _) hxq
              exact ⟨⟨⟨hxX, filter_subset _ _ hyf⟩, hind⟩,
                by rw [heq]; exact hpart_eq₁ ⟨j, hj⟩ x hxq⟩
          have hne_i : (slice.filter fun p => part p.1 = idx).Nonempty := hsl_eq ▸ hne_c
          simp only [hne_i, ↓reduceDIte]
          let pref := pathOf true j q.I.toList σ
          let emb : Option (ProtoTranscript c.pBar) → Option (ProtoTranscript d.pBar) :=
            Option.map fun t => ⟨pref ++ t.1, d.hpath_mem₁ j hj z t.1 c hc t.2⟩
          have hmap_sim : ((d.rawBranch idx).evalPMF z).map (toOptTranscript d.pBar) =
              ((c.rawT.evalPMF z).map (toOptTranscript c.pBar)).map emb := by
            simp only [rawBranch_eq, h0, h1, ↓reduceDIte, randQueryAssign_evalPMF]
            have hc' : d.childOf₁ (d.L₁[j]'hj) (List.getElem_mem hj)
                (assignUpdateList (d.L₁[j]'hj).I.toList ρ z) = some c := hc
            dsimp only [j] at hc' ⊢
            rw [hc', RandDT.evalPMF_map, PMF.map_comp, PMF.map_comp]
            congr 1; funext o
            cases o with
            | none => rfl
            | some t' =>
              simp only [Function.comp_def, Option.map_some, toOptTranscript_some, emb, pref]
              by_cases ht' : t' ∈ protoLeafPaths c.pBar
              · have hpm := d.hpath_mem₁ j hj z t' c hc ht'
                dsimp only [j] at hpm
                simp only [ht', hpm, ↓reduceDIte, Option.map_some]
                rfl
              · have hnot : pathOf true j q.I.toList σ ++ t' ∉ protoLeafPaths d.pBar := by
                  intro hmem
                  simp only [pathOf_eq, List.cons_append, List.append_assoc, pBar_eq, pBar₁_eq,
                    protoLeafPaths_alice, mem_union, mem_image] at hmem
                  rcases hmem with ⟨_, _, hu_eq⟩ | ⟨u, hu, hu_eq⟩
                  · cases hu_eq
                  · injection hu_eq with _ hu_eq'; subst hu_eq'
                    have hjc : j < d.cases₁.length := by simpa [cases₁_eq] using hj
                    have hbq :=
                      protoLeafPaths_aliceSwitch_get_rev d.cases₁ (protoMapUnit p₁) hjc _ hu
                    dsimp only [σ] at hbq
                    rw [d.hcases₁_get j hj, hpath_bits q ρ z] at hbq
                    have hfin := protoLeafPaths_bobQueryAssign_rev q.I.toList q.α ρ _ z t' hbq
                    simp only [q, j, hc'] at hfin
                    exact ht' hfin
                dsimp only [q, σ, j] at hnot
                simp only [ht', hnot, ↓reduceDIte, Option.map_none]
          have hmap_real : (PMF.uniformOfFinset _ hne_i).map
                (fun p => some (protoTranscriptOf d.pBar p.1 p.2)) =
              ((PMF.uniformOfFinset _ hne_c).map
                (fun p => some (protoTranscriptOf c.pBar p.1 p.2))).map emb := by
            rw [PMF.map_comp]
            have huf : PMF.uniformOfFinset _ hne_i = PMF.uniformOfFinset _ hne_c := by
              ext p; simp [PMF.uniformOfFinset_apply, hsl_eq]
            rw [huf]
            ext out
            simp only [PMF.map_apply]
            refine tsum_congr fun ⟨x, y⟩ => ?_
            by_cases hm' : (x, y) ∈ (q.P ×ˢ d.Yfiber q σ).filter fun p => ind p.1 p.2 = z
            · obtain ⟨hmem, _⟩ := mem_filter.mp hm'
              obtain ⟨hxq, hyf⟩ := mem_product.mp hmem
              dsimp only at hxq hyf
              rw [hYeq] at hyf
              have hsx : s x = true := (mem_filter.mp (d.hL₁sub q (List.getElem_mem hj) hxq)).2
              have hjc : j < d.cases₁.length := by simpa [cases₁_eq] using hj
              have hybits : q.I.toList.map (fun i => y i (q.α i)) = q.I.toList.map z := by
                refine List.map_congr_left fun i hi => ?_
                exact (mem_filter.mp hyf).2 i (Finset.mem_toList.mp hi)
              have hyupd : assignUpdateList q.I.toList ρ (fun i => y i (q.α i)) = σ := by
                funext i; dsimp only [σ]; rw [assignUpdateList_apply, assignUpdateList_apply]
                by_cases hi : i ∈ q.I.toList
                · simp [hi, (mem_filter.mp hyf).2 i (Finset.mem_toList.mp hi)]
                · simp [hi]
              have htr : protoTranscriptOf d.pBar x y =
                  ⟨pref ++ (protoTranscriptOf c.pBar x y).1,
                    d.hpath_mem₁ j hj z _ c hc (protoTranscriptOf c.pBar x y).2⟩ := by
                apply Subtype.ext
                simp only [protoTranscriptOf_eq, pBar_eq, pBar₁_eq, protoTrace_alice, hsx,
                  ↓reduceIte,
                  pref, pathOf_eq, List.cons_append, List.append_assoc]
                dsimp only [σ]; rw [hpath_bits q ρ z]
                congr 1
                rw [protoTrace_aliceSwitch_get d.cases₁ _ d.hcases₁_PW hjc
                  (by rw [d.hcases₁_get j hj]; exact hxq) y]
                congr 1
                rw [d.hcases₁_get j hj]
                dsimp only
                rw [protoTrace_bobQueryAssign, hybits, hyupd]
                simp [σ, q, hc]
              simp [emb, Option.map_some, htr, PMF.uniformOfFinset_apply]
            · simp [PMF.uniformOfFinset_apply, hm']
          rw [hmap_sim, hmap_real]
          exact isTVClose_map htv_c emb
      · simp only [h1, ↓reduceDIte]; exact isTVClose_one _ _
  rw [hsim_eq, hreal_eq]
  refine isTVClose_mono (isTVClose_bind_mixture pPart qPart simCond realCond δ hclose) ?_
  have htv_le : (∑ idx : Fin (d.N + 1), |(pPart idx).toReal - (qPart idx).toReal|) / 2 ≤
      64 / (n : ℝ) ^ 5 := htv_part
  have hbad_all : ((d.L₀ ++ d.L₁).map fun q =>
      let Yq := Y.filter fun y => ∀ i ∈ q.I, y i (q.α i) = z i
      if 2 * 2 ^ q.I.card * Yq.card < Y.card then (q.P.card : ℝ) / (X.card : ℝ) else 0).sum ≤
      256 / (n : ℝ) ^ 5 := by
    refine bad_pieces_weight_le hn hm d.hstruct hYD52 hz (d.L₀ ++ d.L₁) ?_ ?_ ?_
    · intro q hq
      rcases List.mem_append.mp hq with h | h
      · exact (d.hL₀sub q h).trans (filter_subset _ _)
      · exact (d.hL₁sub q h).trans (filter_subset _ _)
    · exact List.pairwise_append.mpr ⟨d.hPW₀, d.hPW₁, fun q₀ hq₀ q₁ hq₁ => hdisj_01 q₀ hq₀ q₁ hq₁⟩
    · intro q hq
      rcases List.mem_append.mp hq with h | h
      · obtain ⟨a, b, c, e, _⟩ := d.hprops₀ q h; exact ⟨a, b, c, e⟩
      · obtain ⟨a, b, c, e, _⟩ := d.hprops₁ q h; exact ⟨a, b, c, e⟩
  have hdp_sub0 : (p₀.depth : ℝ) ≤ ((Protocol.alice s p₀ p₁).depth : ℝ) - 1 := by
    have : p₀.depth + 1 ≤ (Protocol.alice s p₀ p₁).depth := by simp [Protocol.depth]
    have hR : (p₀.depth : ℝ) + 1 ≤ ((Protocol.alice s p₀ p₁).depth : ℝ) := by exact_mod_cast this
    linarith
  have hdp_sub1 : (p₁.depth : ℝ) ≤ ((Protocol.alice s p₀ p₁).depth : ℝ) - 1 := by
    have : p₁.depth + 1 ≤ (Protocol.alice s p₀ p₁).depth := by simp [Protocol.depth]
    have hR : (p₁.depth : ℝ) + 1 ≤ ((Protocol.alice s p₀ p₁).depth : ℝ) := by exact_mod_cast this
    linarith
  have hdp_nn : (0 : ℝ) ≤ ((Protocol.alice s p₀ p₁).depth : ℝ) - 1 := by
    have : 1 ≤ (Protocol.alice s p₀ p₁).depth := by simp [Protocol.depth]
    have hR : (1 : ℝ) ≤ ((Protocol.alice s p₀ p₁).depth : ℝ) := by exact_mod_cast this
    linarith
  let base := (((Protocol.alice s p₀ p₁).depth : ℝ) - 1) * (400 / (n : ℝ) ^ 5)
  have hbase_nn : 0 ≤ base := mul_nonneg hdp_nn (by positivity)
  have hsum_δ : ∑ idx : Fin (d.N + 1), (pPart idx).toReal * δ idx ≤
      256 / (n : ℝ) ^ 5 + 1 / (n : ℝ) ^ 5 + base := by
    have hterm : ∀ idx : Fin (d.N + 1), (pPart idx).toReal * δ idx ≤
        d.w idx * base +
        (if h0 : idx.1 < d.L₀.length then
            if isBadQ (d.L₀[idx.1]'h0) then d.w idx else 0
         else if h1 : idx.1 < d.N then
            if isBadQ (d.L₁[idx.1 - d.L₀.length]'(by have := d.N_eq; omega)) then d.w idx else 0
         else d.w idx) := by
      intro idx
      rw [RandDT.finPMF_apply_toReal]
      dsimp only [δ]
      by_cases h0 : idx.1 < d.L₀.length
      · simp only [h0, ↓reduceDIte]
        by_cases hb : isBadQ (d.L₀[idx.1]'h0)
        · simp only [hb, ↓reduceIte, mul_one]; linarith [mul_nonneg (d.hw idx) hbase_nn]
        · simp only [hb, ↓reduceIte, add_zero]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hdp_sub0 (by positivity)) (d.hw idx)
      · simp only [h0, ↓reduceDIte]
        by_cases h1 : idx.1 < d.N
        · simp only [h1, ↓reduceDIte]
          by_cases hb : isBadQ (d.L₁[idx.1 - d.L₀.length]'(by have := d.N_eq; omega))
          · simp only [hb, ↓reduceIte, mul_one]; linarith [mul_nonneg (d.hw idx) hbase_nn]
          · simp only [hb, ↓reduceIte, add_zero]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hdp_sub1 (by positivity)) (d.hw idx)
        · simp only [h1, ↓reduceDIte, mul_one]; linarith [mul_nonneg (d.hw idx) hbase_nn]
    calc ∑ idx : Fin (d.N + 1), (pPart idx).toReal * δ idx
        ≤ ∑ idx : Fin (d.N + 1), (d.w idx * base +
            if h0 : idx.1 < d.L₀.length then
              if isBadQ (d.L₀[idx.1]'h0) then d.w idx else 0
            else if h1 : idx.1 < d.N then
              if isBadQ (d.L₁[idx.1 - d.L₀.length]'(by have := d.N_eq; omega)) then d.w idx else 0
            else d.w idx) := sum_le_sum fun idx _ => hterm idx
      _ = (∑ idx : Fin (d.N + 1), d.w idx * base) +
          (∑ idx : Fin (d.N + 1),
            if h0 : idx.1 < d.L₀.length then
              if isBadQ (d.L₀[idx.1]'h0) then d.w idx else 0
            else if h1 : idx.1 < d.N then
              if isBadQ (d.L₁[idx.1 - d.L₀.length]'(by have := d.N_eq; omega)) then d.w idx else 0
            else d.w idx) := sum_add_distrib
      _ ≤ 256 / (n : ℝ) ^ 5 + 1 / (n : ℝ) ^ 5 + base := by
          have h1 : ∑ idx : Fin (d.N + 1), d.w idx * base = base := by
            rw [← sum_mul, d.hwsum, one_mul]
          have h2 : (∑ idx : Fin (d.N + 1),
              if h0 : idx.1 < d.L₀.length then
                if isBadQ (d.L₀[idx.1]'h0) then d.w idx else 0
              else if h1 : idx.1 < d.N then
                if isBadQ (d.L₁[idx.1 - d.L₀.length]'(by have := d.N_eq; omega))
                then d.w idx else 0
              else d.w idx) =
              ((d.L₀ ++ d.L₁).map fun q =>
                let Yq := Y.filter fun y => ∀ i ∈ q.I, y i (q.α i) = z i
                if 2 * 2 ^ q.I.card * Yq.card < Y.card
                then (q.P.card : ℝ) / (X.card : ℝ) else 0).sum +
              d.w (Fin.last d.N) := by
            rw [Fin.sum_univ_castSucc]
            have hlast : ¬ (d.N < d.L₀.length) := by have := d.N_eq; omega
            simp only [Fin.val_last, hlast, lt_self_iff_false, ↓reduceDIte]
            congr 1
            have hconv : (∑ i : Fin d.N,
                  if h0 : i.castSucc.1 < d.L₀.length then
                    if isBadQ (d.L₀[i.castSucc.1]'h0) then d.w i.castSucc else 0
                  else if h1 : i.castSucc.1 < d.N then
                    if isBadQ (d.L₁[i.castSucc.1 - d.L₀.length]'(by
                      have : d.N = d.L₀.length + d.L₁.length := rfl; omega))
                    then d.w i.castSucc else 0
                  else d.w i.castSucc) =
                ∑ i : Fin (d.L₀.length + d.L₁.length),
                  if h0 : i.1 < d.L₀.length then
                    if isBadQ (d.L₀[i.1]'h0) then
                      d.w ⟨i.1, by have : d.N = d.L₀.length + d.L₁.length := rfl; omega⟩
                    else 0
                  else if h1 : i.1 < d.N then
                    if isBadQ (d.L₁[i.1 - d.L₀.length]'(by
                      have : d.N = d.L₀.length + d.L₁.length := rfl; omega))
                    then d.w ⟨i.1, by have : d.N = d.L₀.length + d.L₁.length := rfl; omega⟩
                    else 0
                  else d.w ⟨i.1, by have : d.N = d.L₀.length + d.L₁.length := rfl; omega⟩ :=
              Fintype.sum_equiv (finCongr (rfl : d.N = d.L₀.length + d.L₁.length)) _ _ fun _ => rfl
            rw [hconv, Fin.sum_univ_add, List.map_append, List.sum_append]
            congr 1
            · rw [← Fin.sum_univ_getElem]
              exact Fintype.sum_equiv (finCongr (List.length_map _).symm) _ _ fun j => by
                simp [w_eq, isBadQ, Fin.val_castAdd, j.2]
            · rw [← Fin.sum_univ_getElem]
              exact Fintype.sum_equiv (finCongr (List.length_map _).symm) _ _ fun j => by
                have ha : ¬ (d.L₀.length + j.1 < d.L₀.length) := by omega
                have hb : d.L₀.length + j.1 < d.N := by have := d.N_eq; omega
                simp [w_eq, isBadQ, Fin.val_natAdd, ha, hb]
          have hrem_w : d.w (Fin.last d.N) ≤ 1 / (n : ℝ) ^ 5 := by
            have hlast : ¬ (d.N < d.L₀.length) := by have := d.N_eq; omega
            simp only [w_eq, Fin.val_last, hlast, lt_self_iff_false, ↓reduceDIte, Nat.cast_add]
            rw [div_le_div_iff₀ hXpos (by positivity)]
            have hsum_rem : (d.Wrem₀.card : ℝ) + (d.Wrem₁.card : ℝ) ≤
                (X.card : ℝ) / (n : ℝ) ^ 5 := by
              have h2r : (X.card : ℝ) / (2 * (n : ℝ) ^ 5) + (X.card : ℝ) / (2 * (n : ℝ) ^ 5) =
                  (X.card : ℝ) / (n : ℝ) ^ 5 := by ring
              linarith [d.hrem₀, d.hrem₁]
            have := (le_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) ^ 5)).mp hsum_rem
            linarith
          linarith
  have h321 : 64 / (n : ℝ) ^ 5 + (256 / (n : ℝ) ^ 5 + 1 / (n : ℝ) ^ 5) ≤ 400 / (n : ℝ) ^ 5 := by
    have : (0 : ℝ) < (n : ℝ) ^ 5 := by positivity
    rw [← add_div, ← add_div, div_le_div_iff_of_pos_right this]; norm_num
  dsimp only [base] at hsum_δ
  linarith

end AliceCtx

/-- Inductive step when Alice speaks at the root of `P`. -/
public noncomputable def simStepAlice {n m : ℕ} {α : Type*}
    (hn : 1024 ≤ n) (hm : m = n ^ 30)
    (s : (Fin n → Fin m) → Bool)
    (p₀ p₁ : Protocol (Fin n → Fin m) (Fin n → Fin m → Bool) α)
    {ρ : PartialAssignment n} {X : Finset (Fin n → Fin m)} {Y : Finset (Fin n → Fin m → Bool)}
    (hstruct : IsRhoStructured ρ X Y)
    (hYD : deficiency Y + 5 * ((Protocol.alice s p₀ p₁).depth : ℝ) * Real.logb 2 n +
      ((Protocol.alice s p₀ p₁).depth : ℝ) + (freePos ρ).card ≤ (n : ℝ) ^ (5 / 2 : ℝ))
    (rec₀ : ∀ {σ : PartialAssignment n} {X' : Finset (Fin n → Fin m)}
      {Y' : Finset (Fin n → Fin m → Bool)},
      IsRhoStructured σ X' Y' →
      deficiency Y' + 5 * (p₀.depth : ℝ) * Real.logb 2 n + (p₀.depth : ℝ) +
        (freePos σ).card ≤ (n : ℝ) ^ (5 / 2 : ℝ) →
      SimData p₀ σ X' Y')
    (rec₁ : ∀ {σ : PartialAssignment n} {X' : Finset (Fin n → Fin m)}
      {Y' : Finset (Fin n → Fin m → Bool)},
      IsRhoStructured σ X' Y' →
      deficiency Y' + 5 * (p₁.depth : ℝ) * Real.logb 2 n + (p₁.depth : ℝ) +
        (freePos σ).card ≤ (n : ℝ) ^ (5 / 2 : ℝ) →
      SimData p₁ σ X' Y') :
    SimData (.alice s p₀ p₁) ρ X Y :=
  let d := mkAliceCtx hn hm s p₀ p₁ hstruct hYD rec₀ rec₁
  { pBar := d.pBar
    ρOf := d.ρOf
    potOf := d.potOf
    rawT := .branch d.w d.hw d.hwsum d.rawBranch
    truncT := fun b => .branch d.w d.hw d.hwsum (d.truncBranch b)
    hRef := d.hRef
    hPotNN := d.hPotNN
    hLeaf := d.hLeaf
    hCons := d.hCons
    hRawLeaf := d.hRawLeaf
    hDepth := d.hDepth
    hTruncEq := d.hTruncEq
    hExp := d.hExp
    hTV := d.hTV }

end Papers.lipics_stacs_2019_59
