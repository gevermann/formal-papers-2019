module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongxin Zhou, Fan Zhang, Xuemin Lin,
   Wenjie Zhang, Chen Chen, "K-Core Maximization through Edge Additions", arXiv:1906.12334,
   https://arxiv.org/abs/1906.12334. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Reduction
public import Papers.arxiv_1906_12334.Encoding

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Finset.Card
import Mathlib.Data.Rat.Floor
import Papers.arxiv_1906_12334.FeigeMaxCoverage
import Papers.arxiv_1906_12334.GadgetEncoding
import Papers.arxiv_1906_12334.Gadgets

/-!
# Complexity and Inapproximability of the Edge $k$-Core Problem (Theorems 1 & 2)

This module formalizes Theorems 1 and 2 of Zhongxin Zhou, Fan Zhang, Xuemin Lin, Wenjie Zhang, and
Chen Chen, *K-Core Maximization through Edge Additions* (`arXiv:1906.12334`), unconditionally under
standard Lean axioms:

* **Theorem 1 (`the:np-hard`, Section 3)**: For every fixed `k ≥ 3`, the Edge $k$-Core decision
  problem `EdgeKCoreDecision k` is NP-hard (`edgeKCoreDecision_npHard`) and NP-complete
  (`edgeKCoreDecision_npComplete`).
* **Theorem 2 (`the:inapprox`, Section 3)**: For every fixed `k ≥ 3` and every `ε > 0`, the gap
  promise problem `GapEdgeKCore k (1 - Real.exp (-1) + ε)` is NP-hard (`gapEdgeKCore_npHard`), any
  polynomial-time `(1 - 1/e + ε)`-approximation algorithm implies `P = NP`
  (`P_eq_NP_of_edgeKCore_approx`), and the optimization problem `edgeKCoreNPO k` admits no PTAS
  unless `P = NP` (`not_PTAS_edgeKCore`).

## Main results

* `Papers.arxiv_1906_12334.edgeKCoreDecision_npHard`: Theorem 1 (`the:np-hard`).
* `Papers.arxiv_1906_12334.edgeKCoreDecision_npComplete`: NP-completeness of Edge $k$-Core.
* `Papers.arxiv_1906_12334.gapEdgeKCore_npHard`: gap NP-hardness for Theorem 2 (`the:inapprox`).
* `Papers.arxiv_1906_12334.P_eq_NP_of_edgeKCore_approx`: Theorem 2 (`the:inapprox`), ruling out
  polynomial-time `(1 - 1/e + ε)`-approximation unless `P = NP`.
* `Papers.arxiv_1906_12334.not_PTAS_edgeKCore`: no PTAS for `edgeKCoreNPO k` when `k ≥ 3` and
  `P ≠ NP`.
-/

public section

namespace Papers.arxiv_1906_12334

open Cslib.Complexity Finset Turing.MultiTapeTM

section Theorem1NPHardness

private def setCoverToEkc (k : ℕ) (p : SetSystem × ℕ) : (Cslib.Complexity.Graph × ℕ) × ℕ :=
  let ground := selectDistinct p.1.ground (List.replicate p.1.ground.length true)
  if ground.length = 0 then
    ((⟨[], []⟩, 0), 0)
  else
    let b' := min p.1.sets.length p.2
    ((buildMcGadgetGraph k p.1.sets ground 1, b'), b' * (ground.length + 3) + ground.length)

private lemma computableInPolyTime_setCoverToEkc (k : ℕ) :
    ComputableInPolyTime (setCoverToEkc k) encSetCover encEdgeKCore := by
  have hS : ComputableInPolyTime (fun p : SetSystem × ℕ ↦ p.1) encSetCover encSetSystem :=
    .fst _ _
  have hground0 : ComputableInPolyTime
      (fun p : SetSystem × ℕ ↦ p.1.ground) encSetCover (encList encNat) :=
    computableInPolyTime_setSystemGround.comp hS
  have hsets : ComputableInPolyTime
      (fun p : SetSystem × ℕ ↦ p.1.sets) encSetCover encNatSetList :=
    computableInPolyTime_setSystemSets.comp hS
  have hrep : ComputableInPolyTime
      (fun p : SetSystem × ℕ ↦ List.replicate p.1.ground.length true) encSetCover encBits :=
    (ComputableInPolyTime.of_eq (encIn := encUnary) (encOut := encBits) fun _ ↦ rfl).comp
      ((ComputableInPolyTime.length_list encNat).comp hground0)
  have hground : ComputableInPolyTime
      (fun p : SetSystem × ℕ ↦ selectDistinct p.1.ground (List.replicate p.1.ground.length true))
      encSetCover (encList encNat) :=
    (computableInPolyTime_selectDistinct encNat).comp (hground0.prod hrep)
  have hd : ComputableInPolyTime
      (fun p : SetSystem × ℕ ↦
        (selectDistinct p.1.ground (List.replicate p.1.ground.length true)).length)
      encSetCover encUnary :=
    (ComputableInPolyTime.length_list encNat).comp hground
  have hc : ComputableInPolyTime
      (fun p : SetSystem × ℕ ↦ p.1.sets.length) encSetCover encUnary :=
    (ComputableInPolyTime.length_list (encList encNat)).comp hsets
  have hb' : ComputableInPolyTime
      (fun p : SetSystem × ℕ ↦ min p.1.sets.length p.2) encSetCover encUnary :=
    ComputableInPolyTime.binary_min_unary' hc (.snd _ _)
  have hcond : ComputableInPolyTime
      (fun p : SetSystem × ℕ ↦
        decide ((selectDistinct p.1.ground (List.replicate p.1.ground.length true)).length = 0))
      encSetCover encBool := by
    have hbeq := ComputableInPolyTime.unary_beq hd (.const 0)
    convert hbeq using 1
  have hG : ComputableInPolyTime
      (fun p : SetSystem × ℕ ↦
        buildMcGadgetGraph k p.1.sets
          (selectDistinct p.1.ground (List.replicate p.1.ground.length true)) 1)
      encSetCover encGraph :=
    computableInPolyTime_buildMcGadgetGraph_comp k hsets hground (.const 1)
  have hT : ComputableInPolyTime
      (fun p : SetSystem × ℕ ↦
        min p.1.sets.length p.2 *
            ((selectDistinct p.1.ground (List.replicate p.1.ground.length true)).length + 3) +
          (selectDistinct p.1.ground (List.replicate p.1.ground.length true)).length)
      encSetCover encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul' hb' (ComputableInPolyTime.unary_add' hd (.const 3))) hd
  have hGb : ComputableInPolyTime
      (fun p : SetSystem × ℕ ↦
        (buildMcGadgetGraph k p.1.sets
            (selectDistinct p.1.ground (List.replicate p.1.ground.length true)) 1,
          min p.1.sets.length p.2))
      encSetCover (encPair encGraph encNat) :=
    hG.prod (ComputableInPolyTime.unary_to_binary.comp hb')
  have helse : ComputableInPolyTime
      (fun p : SetSystem × ℕ ↦
        ((buildMcGadgetGraph k p.1.sets
            (selectDistinct p.1.ground (List.replicate p.1.ground.length true)) 1,
          min p.1.sets.length p.2),
         min p.1.sets.length p.2 *
            ((selectDistinct p.1.ground (List.replicate p.1.ground.length true)).length + 3) +
          (selectDistinct p.1.ground (List.replicate p.1.ground.length true)).length))
      encSetCover encEdgeKCore :=
    hGb.prod (ComputableInPolyTime.unary_to_binary.comp hT)
  have hite := ComputableInPolyTime.ite' hcond (.const ((⟨[], []⟩, 0), 0)) helse
  change ComputableInPolyTime (fun p : SetSystem × ℕ ↦ setCoverToEkc k p) encSetCover encEdgeKCore
  unfold setCoverToEkc
  simpa only [decide_eq_true_eq] using hite

private lemma optCoverage_eq_ground_iff_setCover (S : SetSystem) (b : ℕ) :
    let ground := selectDistinct S.ground (List.replicate S.ground.length true)
    optCoverage (memOfLists S.sets ground) (min S.sets.length b) = ground.length ↔
      (S, b) ∈ SetCover := by
  intro ground
  have hmem_g : ∀ u, u ∈ ground ↔ u ∈ S.ground := fun _ ↦ mem_selectDistinct_replicate
  constructor
  · intro hopt
    obtain ⟨I, hI_le, hI_eq⟩ := exists_card_coveredElems_eq_optCoverage
      (memOfLists S.sets ground) (min S.sets.length b)
    rw [hopt] at hI_eq
    have hall : coveredElems (memOfLists S.sets ground) I = Finset.univ :=
      Finset.eq_univ_of_card _ (by simpa using hI_eq)
    refine ⟨I, fun u hu ↦ ?_, hI_le.trans (min_le_right _ _)⟩
    obtain ⟨idx, hlt, heq⟩ := List.mem_iff_getElem.mp ((hmem_g u).mpr hu)
    have hcov : (⟨idx, hlt⟩ : Fin ground.length) ∈ coveredElems (memOfLists S.sets ground) I := by
      rw [hall]; exact Finset.mem_univ _
    obtain ⟨i, hiI, hmem⟩ := mem_coveredElems_iff.mp hcov
    exact ⟨i, hiI, by simpa [memOfLists_eq_true_iff, heq] using hmem⟩
  · rintro ⟨I, hI_cov, hI_le⟩
    refine le_antisymm ?_ ?_
    · obtain ⟨J, _, hJ⟩ := exists_card_coveredElems_eq_optCoverage
        (memOfLists S.sets ground) (min S.sets.length b)
      rw [← hJ]
      exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
    · have hI_min : #I ≤ min S.sets.length b :=
        le_min ((Finset.card_le_univ I).trans_eq (Fintype.card_fin _)) hI_le
      have hall : coveredElems (memOfLists S.sets ground) I = Finset.univ := by
        ext j
        simp only [mem_coveredElems_iff, Finset.mem_univ, iff_true]
        have hu : ground[j] ∈ S.ground := (hmem_g _).mp (List.getElem_mem j.isLt)
        obtain ⟨i, hiI, hui⟩ := hI_cov _ hu
        exact ⟨i, hiI, by simpa [memOfLists_eq_true_iff] using hui⟩
      calc ground.length = #(coveredElems (memOfLists S.sets ground) I) := by
            rw [hall, Finset.card_univ, Fintype.card_fin]
        _ ≤ optCoverage (memOfLists S.sets ground) (min S.sets.length b) :=
            card_coveredElems_le_optCoverage hI_min

/-- **Theorem 1 (`the:np-hard`, Section 3)**: For every fixed `k ≥ 3`, the Edge $k$-Core decision
problem is NP-hard under standard Lean axioms. -/
theorem edgeKCoreDecision_npHard {k : ℕ} (hk : 3 ≤ k) :
    NPHard encEdgeKCore (EdgeKCoreDecision k) := by
  refine SetCover_npHard.trans
    ⟨setCoverToEkc k, computableInPolyTime_setCoverToEkc k, fun ⟨S, b⟩ ↦ ?_⟩
  simp only [setCoverToEkc]
  set ground := selectDistinct S.ground (List.replicate S.ground.length true)
  by_cases h0 : ground.length = 0
  · simp only [h0, ↓reduceIte, mem_EdgeKCoreDecision_iff, Nat.zero_le, iff_true]
    refine ⟨∅, fun u hu ↦ ?_, Nat.zero_le _⟩
    have hmem : u ∈ ground := mem_selectDistinct_replicate.mpr hu
    have hpos : 0 < ground.length := List.length_pos_of_mem hmem
    omega
  · simp only [h0, ↓reduceIte, mem_EdgeKCoreDecision_iff]
    have hd : 1 ≤ ground.length := by omega
    rw [optFollowersGraph_buildMcGadgetGraph,
      optFollowers_mcGadgetGraph_one (memOfLists S.sets ground) hd hk (min_le_left _ _)]
    have hle : optCoverage (memOfLists S.sets ground) (min S.sets.length b) ≤ ground.length := by
      obtain ⟨I, _, hI⟩ := exists_card_coveredElems_eq_optCoverage
        (memOfLists S.sets ground) (min S.sets.length b)
      rw [← hI]
      exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
    have hiff : optCoverage (memOfLists S.sets ground) (min S.sets.length b) = ground.length ↔
        (S, b) ∈ SetCover := optCoverage_eq_ground_iff_setCover S b
    rw [← hiff]
    omega

/-- **NP-completeness of Edge $k$-Core** for every fixed `k ≥ 3`. -/
theorem edgeKCoreDecision_npComplete {k : ℕ} (hk : 3 ≤ k) :
    NPComplete encEdgeKCore (EdgeKCoreDecision k) :=
  ⟨edgeKCoreDecision_mem_NP k, edgeKCoreDecision_npHard hk⟩

end Theorem1NPHardness

section Theorem2Inapproximability

private def replicateGround (R : ℕ) (ground : List ℕ) : List ℕ :=
  (List.range R).flatMap fun _ ↦ ground

private lemma length_replicateGround (R : ℕ) (ground : List ℕ) :
    (replicateGround R ground).length = R * ground.length := by
  simp [replicateGround, List.length_flatMap, List.map_const', List.sum_replicate]

private lemma getElem_replicateGround (R : ℕ) (ground : List ℕ) (hd : 0 < ground.length)
    (idx : ℕ) (hidx : idx < (replicateGround R ground).length) :
    (replicateGround R ground)[idx]'hidx = ground[idx % ground.length]'(Nat.mod_lt _ hd) := by
  have aux : ∀ (l : List ℕ) (i : ℕ) (hi : i < (l.flatMap fun _ ↦ ground).length),
      (l.flatMap fun _ ↦ ground)[i]'hi = ground[i % ground.length]'(Nat.mod_lt _ hd) := by
    intro l
    induction l with
    | nil => intro i hi; simp at hi
    | cons _ rest ih =>
      intro i hi
      simp only [List.flatMap_cons] at hi ⊢
      by_cases hlt : i < ground.length
      · rw [List.getElem_append_left hlt]
        simp only [Nat.mod_eq_of_lt hlt]
      · have hi' : i - ground.length < (rest.flatMap fun _ ↦ ground).length := by
          rw [List.length_append] at hi; omega
        rw [List.getElem_append_right (by omega), ih (i - ground.length) hi']
        congr 1
        exact (Nat.mod_eq_sub_mod (by omega)).symm
  exact aux (List.range R) idx hidx

private lemma optCoverage_replicateGround (S : SetSystem) (hnd : S.ground.Nodup)
    (hne : S.ground ≠ []) (R b : ℕ) :
    optCoverage (memOfLists S.sets (replicateGround R S.ground)) b =
      R * setSystemOptCoverage S b := by
  have hd : 0 < S.ground.length := List.length_pos_iff.mpr hne
  have hcov_eq : ∀ I : Finset (Fin S.sets.length),
      #(coveredElems (memOfLists S.sets (replicateGround R S.ground)) I) =
        R * #(setSystemCovered S I) := fun I ↦ by
    have hprod : R * #(setSystemCovered S I) =
        #((Finset.univ : Finset (Fin R)) ×ˢ setSystemCovered S I) := by
      rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
    rw [hprod]
    let gR := replicateGround R S.ground
    have hgR_len : gR.length = R * S.ground.length := length_replicateGround R S.ground
    refine Finset.card_bij
      (fun j _ ↦ (⟨j.1 / S.ground.length, by
        have hlt : j.1 < S.ground.length * R := by rw [Nat.mul_comm, ← hgR_len]; exact j.isLt
        exact Nat.div_lt_of_lt_mul hlt⟩, gR[j]))
      (fun j hj ↦ ?_) (fun j₁ _ j₂ _ heq ↦ ?_) (fun p hp ↦ ?_)
    · obtain ⟨i, hiI, hmem⟩ := mem_coveredElems_iff.mp hj
      have hge := getElem_replicateGround R S.ground hd j.1 j.isLt
      have hmem_g : gR[j] ∈ S.ground := by
        change gR[j.1]'j.isLt ∈ S.ground
        rw [hge]; exact List.getElem_mem _
      have hmem_s : gR[j] ∈ S.sets[i] := by simpa [memOfLists_eq_true_iff, gR] using hmem
      exact Finset.mem_product.mpr
        ⟨Finset.mem_univ _, mem_setSystemCovered_iff.mpr ⟨hmem_g, i, hiI, hmem_s⟩⟩
    · have hq : j₁.1 / S.ground.length = j₂.1 / S.ground.length :=
        congrArg (fun p : Fin R × ℕ ↦ p.1.1) heq
      have hv : gR[j₁] = gR[j₂] := congrArg Prod.snd heq
      have hge1 := getElem_replicateGround R S.ground hd j₁.1 j₁.isLt
      have hge2 := getElem_replicateGround R S.ground hd j₂.1 j₂.isLt
      have hv' : S.ground[j₁.1 % S.ground.length]'(Nat.mod_lt _ hd) =
          S.ground[j₂.1 % S.ground.length]'(Nat.mod_lt _ hd) := by
        rw [← hge1, ← hge2]; exact hv
      have hmod : j₁.1 % S.ground.length = j₂.1 % S.ground.length :=
        (List.Nodup.getElem_inj_iff hnd).mp hv'
      have h1 := Nat.div_add_mod j₁.1 S.ground.length
      have h2 := Nat.div_add_mod j₂.1 S.ground.length
      exact Fin.ext (by rw [← h1, ← h2, hq, hmod])
    · rcases Finset.mem_product.mp hp with ⟨_, hu⟩
      obtain ⟨huG, i, hiI, hui⟩ := mem_setSystemCovered_iff.mp hu
      obtain ⟨r, hr, hreq⟩ := List.mem_iff_getElem.mp huG
      have hidx_lt : p.1.1 * S.ground.length + r < gR.length := by
        rw [hgR_len]
        have h1 : (p.1.1 + 1) * S.ground.length ≤ R * S.ground.length :=
          Nat.mul_le_mul_right _ p.1.isLt
        nlinarith
      have hdiv : (p.1.1 * S.ground.length + r) / S.ground.length = p.1.1 := by
        rw [Nat.mul_comm p.1.1, Nat.mul_add_div hd, Nat.div_eq_of_lt hr, Nat.add_zero]
      have hmod : (p.1.1 * S.ground.length + r) % S.ground.length = r := by
        rw [Nat.mul_comm p.1.1, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
      have hval : gR[p.1.1 * S.ground.length + r]'hidx_lt = p.2 := by
        rw [getElem_replicateGround R S.ground hd _ hidx_lt]
        simp only [hmod, hreq]
      refine ⟨⟨p.1.1 * S.ground.length + r, hidx_lt⟩,
        mem_coveredElems_iff.mpr ⟨i, hiI, ?_⟩, Prod.ext (Fin.ext hdiv) hval⟩
      simpa [memOfLists_eq_true_iff, gR, hval] using hui
  refine le_antisymm ?_ ?_
  · obtain ⟨I, hI_le, hI_eq⟩ := exists_card_coveredElems_eq_optCoverage
      (memOfLists S.sets (replicateGround R S.ground)) b
    rw [← hI_eq, hcov_eq I]
    exact Nat.mul_le_mul_left R (card_setSystemCovered_le_opt hI_le)
  · obtain ⟨I, hI_le, hI_eq⟩ := exists_card_setSystemCovered_eq_opt S b
    rw [← hI_eq, ← hcov_eq I]
    exact card_coveredElems_le_optCoverage hI_le

private def mcToGapEkc (k C₁ C₂ : ℕ) (p : SetSystem × ℕ) :
    (Cslib.Complexity.Graph × ℕ) × ℕ :=
  let b' := min p.1.sets.length p.2
  let R := C₁ * b' + 1
  let ground' := replicateGround R p.1.ground
  let loopLen := max 3 (C₂ * b' * (ground'.length + 3) + 1)
  ((buildMcGadgetGraph k p.1.sets ground' loopLen, b'),
    b' * (ground'.length + 3) + loopLen * ground'.length)

private lemma computableInPolyTime_mcToGapEkc (k C₁ C₂ : ℕ) :
    ComputableInPolyTime (mcToGapEkc k C₁ C₂) encSetCover encEdgeKCore := by
  have hS : ComputableInPolyTime (fun p : SetSystem × ℕ ↦ p.1) encSetCover encSetSystem := .fst _ _
  have hsets : ComputableInPolyTime (fun p : SetSystem × ℕ ↦ p.1.sets) encSetCover encNatSetList :=
    computableInPolyTime_setSystemSets.comp hS
  have hground0 : ComputableInPolyTime
      (fun p : SetSystem × ℕ ↦ p.1.ground) encSetCover (encList encNat) :=
    computableInPolyTime_setSystemGround.comp hS
  have hc : ComputableInPolyTime (fun p : SetSystem × ℕ ↦ p.1.sets.length) encSetCover encUnary :=
    (ComputableInPolyTime.length_list (encList encNat)).comp hsets
  have hb' : ComputableInPolyTime
      (fun p : SetSystem × ℕ ↦ min p.1.sets.length p.2) encSetCover encUnary :=
    ComputableInPolyTime.binary_min_unary' hc (.snd _ _)
  have hR : ComputableInPolyTime
      (fun p : SetSystem × ℕ ↦ C₁ * min p.1.sets.length p.2 + 1) encSetCover encUnary :=
    ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' (.const C₁) hb') (.const 1)
  have hground' : ComputableInPolyTime
      (fun p : SetSystem × ℕ ↦ replicateGround (C₁ * min p.1.sets.length p.2 + 1) p.1.ground)
      encSetCover (encList encNat) := by
    unfold replicateGround
    exact ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.unary_range' hR)
      (hground0.comp (.fst _ _))
  have hd' : ComputableInPolyTime
      (fun p : SetSystem × ℕ ↦
        (replicateGround (C₁ * min p.1.sets.length p.2 + 1) p.1.ground).length)
      encSetCover encUnary :=
    (ComputableInPolyTime.length_list encNat).comp hground'
  have hloop : ComputableInPolyTime
      (fun p : SetSystem × ℕ ↦
        max 3 (C₂ * min p.1.sets.length p.2 *
          ((replicateGround (C₁ * min p.1.sets.length p.2 + 1) p.1.ground).length + 3) + 1))
      encSetCover encUnary :=
    ComputableInPolyTime.unary_max.comp
      ((ComputableInPolyTime.const 3).prod
        (ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.unary_mul'
            (ComputableInPolyTime.unary_mul' (.const C₂) hb')
            (ComputableInPolyTime.unary_add' hd' (.const 3)))
          (.const 1)))
  have hG : ComputableInPolyTime
      (fun p : SetSystem × ℕ ↦
        buildMcGadgetGraph k p.1.sets
          (replicateGround (C₁ * min p.1.sets.length p.2 + 1) p.1.ground)
          (max 3 (C₂ * min p.1.sets.length p.2 *
            ((replicateGround (C₁ * min p.1.sets.length p.2 + 1) p.1.ground).length + 3) + 1)))
      encSetCover encGraph :=
    computableInPolyTime_buildMcGadgetGraph_comp k hsets hground' hloop
  have hT : ComputableInPolyTime
      (fun p : SetSystem × ℕ ↦
        min p.1.sets.length p.2 *
            ((replicateGround (C₁ * min p.1.sets.length p.2 + 1) p.1.ground).length + 3) +
          max 3 (C₂ * min p.1.sets.length p.2 *
            ((replicateGround (C₁ * min p.1.sets.length p.2 + 1) p.1.ground).length + 3) + 1) *
            (replicateGround (C₁ * min p.1.sets.length p.2 + 1) p.1.ground).length)
      encSetCover encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul' hb' (ComputableInPolyTime.unary_add' hd' (.const 3)))
      (ComputableInPolyTime.unary_mul' hloop hd')
  have hGb := hG.prod (ComputableInPolyTime.unary_to_binary.comp hb')
  exact hGb.prod (ComputableInPolyTime.unary_to_binary.comp hT)

/-- **Theorem 2 Gap NP-Hardness (`the:inapprox`, Section 3)**: for every fixed `k ≥ 3` and every
`ε > 0` with `1 - Real.exp (-1) + ε < 1`, the gap Edge $k$-Core promise problem at ratio
`1 - 1/e + ε` is `PromiseProblem.NPHard` under standard Lean axioms. -/
theorem gapEdgeKCore_npHard {k : ℕ} (hk : 3 ≤ k) {ε : ℝ} (hε : 0 < ε)
    (hε1 : 1 - Real.exp (-1) + ε < 1) :
    PromiseProblem.NPHard encEdgeKCore (GapEdgeKCore k (1 - Real.exp (-1) + ε)) := by
  let C₁ : ℕ := Nat.ceil (6 / ε) + 1
  let C₂ : ℕ := Nat.ceil (3 / ε) + 1
  have hC₁_pos : (0 : ℝ) < C₁ := by positivity
  have hC₂_pos : (0 : ℝ) < C₂ := by positivity
  have hC₁_bound : (2 : ℝ) / C₁ ≤ ε / 3 := by
    have hceil : 6 / ε ≤ (Nat.ceil (6 / ε) : ℝ) := Nat.le_ceil _
    have hge : 6 / ε ≤ C₁ := by
      have : (Nat.ceil (6 / ε) : ℝ) + 1 = C₁ := by push_cast [C₁]; rfl
      linarith
    rw [div_le_iff₀ hC₁_pos]
    have hmul := mul_le_mul_of_nonneg_left hge (by positivity : (0 : ℝ) ≤ ε / 3)
    have hsimp : ε / 3 * (6 / ε) = 2 := by field_simp; ring
    linarith
  have hC₂_bound : (1 : ℝ) / C₂ ≤ ε / 3 := by
    have hceil : 3 / ε ≤ (Nat.ceil (3 / ε) : ℝ) := Nat.le_ceil _
    have hge : 3 / ε ≤ C₂ := by
      have : (Nat.ceil (3 / ε) : ℝ) + 1 = C₂ := by push_cast [C₂]; rfl
      linarith
    rw [div_le_iff₀ hC₂_pos]
    have hmul := mul_le_mul_of_nonneg_left hge (by positivity : (0 : ℝ) ≤ ε / 3)
    have hsimp : ε / 3 * (3 / ε) = 1 := by field_simp
    linarith
  have hMC := GapMaxCoverage_npHard (ε := ε / 3) (by linarith) (by linarith)
  refine hMC.trans ⟨mcToGapEkc k C₁ C₂, computableInPolyTime_mcToGapEkc k C₁ C₂,
    fun ⟨S, b⟩ h ↦ ?_, fun ⟨S, b⟩ h ↦ ?_⟩
  · -- Completeness
    rw [mem_yes_GapMaxCoverage] at h
    rcases h with ⟨hfrac, hnorm⟩
    have hb_eq : min S.sets.length b = b := min_eq_right hnorm.budget_le_sets
    have hd_pos : 0 < S.ground.length := List.length_pos_iff.mpr hnorm.ground_nonempty
    have hcard_g : #S.ground.toFinset = S.ground.length :=
      List.toFinset_card_of_nodup hnorm.ground_nodup
    have hopt_full : setSystemOptCoverage S b = S.ground.length := by
      have hle : setSystemOptCoverage S b ≤ S.ground.length :=
        hcard_g ▸ setSystemOptCoverage_le_card_ground S b
      have hge : (S.ground.length : ℝ) ≤ setSystemOptCoverage S b := by
        rw [hcard_g] at hfrac
        have hpos : (0 : ℝ) < S.ground.length := Nat.cast_pos.mpr hd_pos
        exact (le_div_iff₀ hpos).mp hfrac |> fun h1 ↦ by linarith
      exact le_antisymm hle (Nat.cast_le.mp hge)
    let R := C₁ * b + 1
    let g' := replicateGround R S.ground
    let p := max 3 (C₂ * b * (g'.length + 3) + 1)
    have hp3 : 3 ≤ p := le_max_left _ _
    have hg'_len : g'.length = R * S.ground.length := length_replicateGround R S.ground
    have hg'_pos : 1 ≤ g'.length := by rw [hg'_len]; exact Nat.mul_pos (by positivity) hd_pos
    have hbounds := optFollowers_mcGadgetGraph_bounds
      (memOfLists S.sets g') hg'_pos hk hp3 hnorm.budget_le_sets
    have hopt_rep := optCoverage_replicateGround S hnorm.ground_nodup hnorm.ground_nonempty R b
    rw [mem_yes_GapEdgeKCore]
    dsimp only [mcToGapEkc]
    rw [hb_eq, optFollowersGraph_buildMcGadgetGraph]
    have hge_nat : b * (g'.length + 3) + p * g'.length ≤
        optFollowers (mcGadgetGraph (memOfLists S.sets g') k p) k b := by
      have h1 := hbounds.1
      rw [hopt_rep, hopt_full, ← hg'_len] at h1
      exact h1
    exact_mod_cast hge_nat
  · -- Soundness
    rw [mem_no_GapMaxCoverage] at h
    rcases h with ⟨⟨hfrac, _⟩, hnorm⟩
    have hb_eq : min S.sets.length b = b := min_eq_right hnorm.budget_le_sets
    have hd_pos : 0 < S.ground.length := List.length_pos_iff.mpr hnorm.ground_nonempty
    have hcard_g : #S.ground.toFinset = S.ground.length :=
      List.toFinset_card_of_nodup hnorm.ground_nodup
    have hopt_le : (setSystemOptCoverage S b : ℝ) ≤
        (1 - Real.exp (-1) + ε / 3) * S.ground.length := by
      rw [hcard_g] at hfrac
      exact (div_le_iff₀ (Nat.cast_pos.mpr hd_pos)).mp hfrac
    let R := C₁ * b + 1
    let g' := replicateGround R S.ground
    let p := max 3 (C₂ * b * (g'.length + 3) + 1)
    have hp3 : 3 ≤ p := le_max_left _ _
    have hp_pos : (0 : ℝ) < p := by positivity
    have hg'_len : g'.length = R * S.ground.length := length_replicateGround R S.ground
    have hg'_pos : 1 ≤ g'.length := by rw [hg'_len]; exact Nat.mul_pos (by positivity) hd_pos
    have hg'_rpos : (1 : ℝ) ≤ g'.length := Nat.one_le_cast.mpr hg'_pos
    have hbounds := optFollowers_mcGadgetGraph_bounds
      (memOfLists S.sets g') hg'_pos hk hp3 hnorm.budget_le_sets
    have hopt_rep := optCoverage_replicateGround S hnorm.ground_nodup hnorm.ground_nonempty R b
    rw [mem_no_GapEdgeKCore]
    dsimp only [mcToGapEkc]
    rw [hb_eq, optFollowersGraph_buildMcGadgetGraph]
    let T : ℕ := b * (g'.length + 3) + p * g'.length
    have hT_pos : (0 : ℝ) < T := by
      have : 0 < T := by dsimp only [T]; positivity
      exact Nat.cast_pos.mpr this
    have hpd_le_T : (p : ℝ) * g'.length ≤ T := by
      dsimp only [T]; push_cast; linarith [show (0 : ℝ) ≤ b * (g'.length + 3) by positivity]
    have hopt_r : (optFollowers (mcGadgetGraph (memOfLists S.sets g') k p) k b : ℝ) ≤
        (b : ℝ) * (g'.length + 3) + (p : ℝ) * ((R : ℝ) * setSystemOptCoverage S b + 2 * b) := by
      have h2 := hbounds.2
      rw [hopt_rep] at h2
      exact_mod_cast h2
    have hterm1 : (b : ℝ) * (g'.length + 3) ≤ (ε / 3) * ((p : ℝ) * g'.length) := by
      have hCp : (C₂ : ℝ) * ((b : ℝ) * (g'.length + 3)) ≤ p := by
        have hnat : C₂ * b * (g'.length + 3) ≤ p :=
          (Nat.le_succ _).trans (le_max_right 3 _)
        have hr : ((C₂ * b * (g'.length + 3) : ℕ) : ℝ) ≤ p := Nat.cast_le.mpr hnat
        push_cast at hr
        linarith
      have hdiv : (b : ℝ) * (g'.length + 3) ≤ (p : ℝ) / C₂ :=
        (le_div_iff₀ hC₂_pos).mpr (by linarith)
      have h1 : (p : ℝ) / C₂ = (1 / (C₂ : ℝ)) * p := by ring
      have h2 : (1 / (C₂ : ℝ)) * p ≤ (ε / 3) * p :=
        mul_le_mul_of_nonneg_right hC₂_bound hp_pos.le
      have h3 : (ε / 3) * p ≤ (ε / 3) * ((p : ℝ) * g'.length) := by
        have : (p : ℝ) ≤ (p : ℝ) * g'.length := le_mul_of_one_le_right hp_pos.le hg'_rpos
        exact mul_le_mul_of_nonneg_left this (by positivity)
      linarith
    have hterm2 : (p : ℝ) * ((R : ℝ) * setSystemOptCoverage S b) ≤
        (1 - Real.exp (-1) + ε / 3) * ((p : ℝ) * g'.length) := by
      have hR_nonneg : (0 : ℝ) ≤ R := by positivity
      have h1 : (R : ℝ) * setSystemOptCoverage S b ≤
          (1 - Real.exp (-1) + ε / 3) * g'.length := by
        have hmul := mul_le_mul_of_nonneg_left hopt_le hR_nonneg
        have hlen_r : (g'.length : ℝ) = (R : ℝ) * S.ground.length := by exact_mod_cast hg'_len
        rw [hlen_r]
        linarith
      have hmul := mul_le_mul_of_nonneg_left h1 hp_pos.le
      linarith
    have hterm3 : (p : ℝ) * (2 * (b : ℝ)) ≤ (ε / 3) * ((p : ℝ) * g'.length) := by
      have hCb : (C₁ : ℝ) * b ≤ g'.length := by
        have hnat : C₁ * b ≤ g'.length := by
          rw [hg'_len]
          calc C₁ * b ≤ R := Nat.le_succ _
            _ = R * 1 := (Nat.mul_one R).symm
            _ ≤ R * S.ground.length := Nat.mul_le_mul_left R hd_pos
        exact_mod_cast hnat
      have h2b : 2 * (b : ℝ) ≤ (2 / (C₁ : ℝ)) * g'.length := by
        rw [mul_comm (2 / (C₁ : ℝ)), mul_div_assoc', le_div_iff₀ hC₁_pos]
        linarith
      have h2b' : 2 * (b : ℝ) ≤ (ε / 3) * g'.length :=
        h2b.trans (mul_le_mul_of_nonneg_right hC₁_bound (by positivity))
      have hmul := mul_le_mul_of_nonneg_left h2b' hp_pos.le
      linarith
    have hα_nonneg : 0 ≤ 1 - Real.exp (-1) + ε := by
      have : Real.exp (-1) ≤ 1 := by simp
      linarith
    have hle_T : (optFollowers (mcGadgetGraph (memOfLists S.sets g') k p) k b : ℝ) ≤
        (1 - Real.exp (-1) + ε) * T := by
      have hsum : (optFollowers (mcGadgetGraph (memOfLists S.sets g') k p) k b : ℝ) ≤
          (1 - Real.exp (-1) + ε) * ((p : ℝ) * g'.length) := by linarith
      exact hsum.trans (mul_le_mul_of_nonneg_left hpd_le_T hα_nonneg)
    exact ⟨hle_T, by nlinarith⟩

/-- **Theorem 2 (`the:inapprox`, Section 3)**: for every fixed `k ≥ 3` and every `ε > 0`, if there
exists a polynomial-time algorithm computing at most `b` edges achieving approximation ratio at
least `(1 - 1/e + ε)` for Edge $k$-Core, then `P = NP` (for every encoding `enc`). -/
theorem P_eq_NP_of_edgeKCore_approx {k : ℕ} (hk : 3 ≤ k) {ε : ℝ} (hε : 0 < ε)
    {A : Cslib.Complexity.Graph × ℕ → List (ℕ × ℕ)}
    (hA_poly : ComputableInPolyTime A (encPair encGraph encNat)
      (encList (encPair encNat encNat)))
    (hA_len : ∀ G b, (A (G, b)).length ≤ b)
    (hA_approx : ∀ G b,
      (1 - Real.exp (-1) + ε) * (optFollowersGraph G k b : ℝ) ≤
        (followerCountList G k (A (G, b)) : ℝ))
    {α : Type} (enc : α ↪ List Bool) :
    P enc = NP enc := by
  let ε' : ℝ := min ε (Real.exp (-1) / 2)
  have hε'_pos : 0 < ε' := lt_min hε (div_pos (Real.exp_pos _) (by norm_num))
  have hε'_le : ε' ≤ ε := min_le_left _ _
  have hε'_gap : 1 - Real.exp (-1) + ε' < 1 := by
    have : ε' ≤ Real.exp (-1) / 2 := min_le_right _ _
    have : 0 < Real.exp (-1) := Real.exp_pos _
    linarith
  have hε2_gap : 1 - Real.exp (-1) + ε' / 2 < 1 := by linarith
  obtain ⟨q, hq_gt, hq_lt⟩ := exists_rat_btwn (show 1 - Real.exp (-1) + ε' / 2 <
      1 - Real.exp (-1) + ε' by linarith)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by
    have : Real.exp (-1) ≤ 1 := by simp
    linarith
  have hq_num_pos : (0 : ℤ) < q.num := by
    have hq_qpos : (0 : ℚ) < q := by exact_mod_cast hq_pos
    exact Rat.num_pos.mpr hq_qpos
  let num : ℕ := q.num.toNat
  let den : ℕ := q.den
  have hden_pos : (0 : ℝ) < den := Nat.cast_pos.mpr q.den_pos
  have hq_eq : (q : ℝ) = (num : ℝ) / den := by
    rw [Rat.cast_def]
    have hnum_eq : (num : ℝ) = (q.num : ℝ) := by
      have : (q.num.toNat : ℤ) = q.num := Int.toNat_of_nonneg hq_num_pos.le
      exact_mod_cast this
    rw [hnum_eq]
  let dec : (Cslib.Complexity.Graph × ℕ) × ℕ → Bool := fun p ↦
    decide (num * p.2 ≤ den * followerCountList p.1.1 k (A p.1))
  have hdec_poly : ComputableInPolyTime dec encEdgeKCore encBool := by
    unfold dec
    have hA_comp : ComputableInPolyTime
        (fun p : (Cslib.Complexity.Graph × ℕ) × ℕ ↦ A p.1)
        encEdgeKCore (encList (encPair encNat encNat)) :=
      hA_poly.comp (.fst _ _)
    have hG_comp : ComputableInPolyTime
        (fun p : (Cslib.Complexity.Graph × ℕ) × ℕ ↦ p.1.1) encEdgeKCore encGraph := by fun_prop
    have hfol : ComputableInPolyTime
        (fun p : (Cslib.Complexity.Graph × ℕ) × ℕ ↦ followerCountList p.1.1 k (A p.1))
        encEdgeKCore encNat :=
      computableInPolyTime_followerCountList_comp k hG_comp hA_comp
    exact ComputableInPolyTime.binary_le'
      (ComputableInPolyTime.binary_mul' (.const num) (.snd _ _))
      (ComputableInPolyTime.binary_mul' (.const den) hfol)
  have hmemP : GapEdgeKCore k (1 - Real.exp (-1) + ε' / 2) ∈ PromiseP encEdgeKCore := by
    rw [mem_PromiseP_iff]
    refine ⟨dec, hdec_poly, fun p hp ↦ ?_, fun p hp ↦ ?_⟩
    · rw [mem_yes_GapEdgeKCore] at hp
      have h1 : (1 - Real.exp (-1) + ε') * (p.2 : ℝ) ≤
          (followerCountList p.1.1 k (A p.1) : ℝ) := by
        have hopt_nonneg : (0 : ℝ) ≤ optFollowersGraph p.1.1 k p.1.2 := Nat.cast_nonneg _
        have hα_nonneg : 0 ≤ 1 - Real.exp (-1) + ε' := by
          have : Real.exp (-1) ≤ 1 := by simp
          linarith
        calc (1 - Real.exp (-1) + ε') * (p.2 : ℝ)
            ≤ (1 - Real.exp (-1) + ε') * (optFollowersGraph p.1.1 k p.1.2 : ℝ) :=
              mul_le_mul_of_nonneg_left hp hα_nonneg
          _ ≤ (1 - Real.exp (-1) + ε) * (optFollowersGraph p.1.1 k p.1.2 : ℝ) :=
              mul_le_mul_of_nonneg_right (by linarith) hopt_nonneg
          _ ≤ (followerCountList p.1.1 k (A p.1) : ℝ) := hA_approx p.1.1 p.1.2
      have h2 : (num : ℝ) / den * (p.2 : ℝ) ≤ (followerCountList p.1.1 k (A p.1) : ℝ) := by
        rw [← hq_eq]
        exact (mul_le_mul_of_nonneg_right hq_lt.le (Nat.cast_nonneg _)).trans h1
      have h3 : (num : ℝ) * p.2 ≤ (den : ℝ) * followerCountList p.1.1 k (A p.1) := by
        have hmul := mul_le_mul_of_nonneg_left h2 hden_pos.le
        have hlhs : (den : ℝ) * ((num : ℝ) / den * p.2) = (num : ℝ) * p.2 := by field_simp
        linarith
      have hnat : num * p.2 ≤ den * followerCountList p.1.1 k (A p.1) := by exact_mod_cast h3
      simp [dec, hnat]
    · rw [mem_no_GapEdgeKCore] at hp
      have hT_pos : (0 : ℝ) < p.2 := by
        by_contra hle
        have h0 : p.2 = 0 := by
          have : (p.2 : ℝ) ≤ 0 := le_of_not_gt hle
          simpa using this
        rw [h0] at hp
        simp at hp
      have hfol_le : (followerCountList p.1.1 k (A p.1) : ℝ) ≤
          (1 - Real.exp (-1) + ε' / 2) * p.2 :=
        (Nat.cast_le.mpr (followerCountList_le_optFollowersGraph p.1.1 k p.1.2
          (hA_len p.1.1 p.1.2))).trans hp.1
      have hstrict : (followerCountList p.1.1 k (A p.1) : ℝ) < (num : ℝ) / den * p.2 := by
        rw [← hq_eq]
        exact hfol_le.trans_lt (mul_lt_mul_of_pos_right hq_gt hT_pos)
      have h3 : (den : ℝ) * followerCountList p.1.1 k (A p.1) < (num : ℝ) * p.2 := by
        have hmul := mul_lt_mul_of_pos_left hstrict hden_pos
        have hrhs : (den : ℝ) * ((num : ℝ) / den * p.2) = (num : ℝ) * p.2 := by field_simp
        linarith
      have hnat : den * followerCountList p.1.1 k (A p.1) < num * p.2 := by exact_mod_cast h3
      simp only [dec, decide_eq_false_iff_not, not_le]
      exact hnat
  exact (gapEdgeKCore_npHard hk (by linarith) hε2_gap).P_eq_NP_of_mem_PromiseP hmemP enc

/-- **No PTAS for Edge $k$-Core** (`the:inapprox`, Section 3): for every fixed `k ≥ 3`, assuming
`P ≠ NP`, the NP optimization problem `edgeKCoreNPO k` admits no polynomial-time approximation
scheme. -/
theorem not_PTAS_edgeKCore {k : ℕ} (hk : 3 ≤ k) {α : Type} {enc : α ↪ List Bool}
    (hPneNP : P enc ≠ NP enc) : ¬(edgeKCoreNPO k).PTAS := by
  intro hptas
  obtain ⟨solve, hsolve_poly, hsolve_approx⟩ := hptas 3 (by norm_num)
  have hexp_gt : (1 : ℝ) / 3 < Real.exp (-1) := by
    have hlt3 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
    rw [Real.exp_neg, one_div]
    exact inv_strictAnti₀ (Real.exp_pos 1) hlt3
  let ε : ℝ := Real.exp (-1) - 1 / 3
  have hε : 0 < ε := sub_pos.mpr hexp_gt
  have hPeNP : P enc = NP enc := P_eq_NP_of_edgeKCore_approx hk hε hsolve_poly
    (fun G b ↦ isFeasibleEdgeList_length_le
      ((edgeKCoreNPO_feasible_iff k G b (solve (G, b))).mp (hsolve_approx (G, b)).1))
    (fun G b ↦ by
      obtain ⟨A_opt, hfeas_opt, hval_opt⟩ := exists_feasible_followerCountList_eq_opt G k b
      have h23 := (hsolve_approx (G, b)).2 A_opt
        ((edgeKCoreNPO_feasible_iff k G b A_opt).mpr hfeas_opt)
      rw [edgeKCoreNPO_goal_eq] at h23
      dsimp only at h23
      rw [edgeKCoreNPO_value_eq, edgeKCoreNPO_value_eq, hval_opt] at h23
      have hr : (2 : ℝ) * optFollowersGraph G k b ≤ 3 * followerCountList G k (solve (G, b)) := by
        exact_mod_cast h23
      have hratio : 1 - Real.exp (-1) + ε = 2 / 3 := by dsimp only [ε]; ring
      rw [hratio]
      linarith)
    enc
  exact hPneNP hPeNP

end Theorem2Inapproximability

section NonVacuityWitnesses

/-- Concrete 4-vertex graph `K₄ - e` (missing edge `(0, 3)`): empty 3-core, and adding `(0, 3)`
produces all 4 followers. -/
def k4MinusEdge : Cslib.Complexity.Graph :=
  ⟨[0, 1, 2, 3], [(0, 1), (0, 2), (1, 2), (1, 3), (2, 3)]⟩

private lemma k4MinusEdge_kCoreVerts_empty : kCoreVerts k4MinusEdge.induced 3 = ∅ := by
  let S := kCoreVerts k4MinusEdge.induced 3
  have h0_mem : 0 ∈ k4MinusEdge.vertices := by decide
  have h1_mem : 1 ∈ k4MinusEdge.vertices := by decide
  have h2_mem : 2 ∈ k4MinusEdge.vertices := by decide
  have h3_mem : 3 ∈ k4MinusEdge.vertices := by decide
  let v0 : {v // v ∈ k4MinusEdge.vertices} := ⟨0, h0_mem⟩
  let v1 : {v // v ∈ k4MinusEdge.vertices} := ⟨1, h1_mem⟩
  let v2 : {v // v ∈ k4MinusEdge.vertices} := ⟨2, h2_mem⟩
  let v3 : {v // v ∈ k4MinusEdge.vertices} := ⟨3, h3_mem⟩
  have hnot0 : v0 ∉ S := fun hv0 ↦ by
    have hdeg : 3 ≤ #(S.filter (k4MinusEdge.induced.Adj v0)) :=
      le_card_filter_adj_kCoreVerts k4MinusEdge.induced 3 v0 hv0
    have hsub : S.filter (k4MinusEdge.induced.Adj v0) ⊆ ({v1, v2} : Finset _) := fun w hw ↦ by
      have hadj : k4MinusEdge.toSimpleGraph.Adj 0 w.1 := (Finset.mem_filter.mp hw).2
      rw [Cslib.Complexity.Graph.toSimpleGraph_adj] at hadj
      have hwm : w.1 = 0 ∨ w.1 = 1 ∨ w.1 = 2 ∨ w.1 = 3 := by simpa [k4MinusEdge] using w.2
      rcases hwm with h | h | h | h
      · exact absurd h.symm hadj.1
      · exact Finset.mem_insert.mpr (Or.inl (Subtype.ext h))
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Subtype.ext h)))
      · rw [h] at hadj; exact absurd hadj.2 (by decide)
    have hcard : #(S.filter (k4MinusEdge.induced.Adj v0)) ≤ 2 :=
      (Finset.card_le_card hsub).trans Finset.card_le_two
    omega
  have hnot3 : v3 ∉ S := fun hv3 ↦ by
    have hdeg : 3 ≤ #(S.filter (k4MinusEdge.induced.Adj v3)) :=
      le_card_filter_adj_kCoreVerts k4MinusEdge.induced 3 v3 hv3
    have hsub : S.filter (k4MinusEdge.induced.Adj v3) ⊆ ({v1, v2} : Finset _) := fun w hw ↦ by
      have hadj : k4MinusEdge.toSimpleGraph.Adj 3 w.1 := (Finset.mem_filter.mp hw).2
      rw [Cslib.Complexity.Graph.toSimpleGraph_adj] at hadj
      have hwm : w.1 = 0 ∨ w.1 = 1 ∨ w.1 = 2 ∨ w.1 = 3 := by simpa [k4MinusEdge] using w.2
      rcases hwm with h | h | h | h
      · rw [h] at hadj; exact absurd hadj.2 (by decide)
      · exact Finset.mem_insert.mpr (Or.inl (Subtype.ext h))
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Subtype.ext h)))
      · exact absurd h.symm hadj.1
    have hcard : #(S.filter (k4MinusEdge.induced.Adj v3)) ≤ 2 :=
      (Finset.card_le_card hsub).trans Finset.card_le_two
    omega
  have hSsub : S ⊆ ({v1, v2} : Finset _) := fun w hw ↦ by
    have hwm : w.1 = 0 ∨ w.1 = 1 ∨ w.1 = 2 ∨ w.1 = 3 := by simpa [k4MinusEdge] using w.2
    rcases hwm with h | h | h | h
    · have hw0 : w = v0 := Subtype.ext h
      exact absurd (hw0 ▸ hw) hnot0
    · exact Finset.mem_insert.mpr (Or.inl (Subtype.ext h))
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Subtype.ext h)))
    · have hw3 : w = v3 := Subtype.ext h
      exact absurd (hw3 ▸ hw) hnot3
  have hScard : #S ≤ 2 := (Finset.card_le_card hSsub).trans Finset.card_le_two
  ext u
  simp only [Finset.notMem_empty, iff_false]
  intro hu
  have hdeg : 3 ≤ #(S.filter (k4MinusEdge.induced.Adj u)) :=
    le_card_filter_adj_kCoreVerts k4MinusEdge.induced 3 u hu
  have hsub : S.filter (k4MinusEdge.induced.Adj u) ⊆ S.erase u := fun w hw ↦
    Finset.mem_erase.mpr
      ⟨(k4MinusEdge.induced.ne_of_adj (Finset.mem_filter.mp hw).2).symm,
        (Finset.mem_filter.mp hw).1⟩
  have hle : #(S.filter (k4MinusEdge.induced.Adj u)) ≤ #S - 1 := by
    calc #(S.filter (k4MinusEdge.induced.Adj u))
        ≤ #(S.erase u) := Finset.card_le_card hsub
      _ = #S - 1 := Finset.card_erase_of_mem hu
  omega

private lemma k4MinusEdge_add_kCoreVerts_card :
    #(kCoreVerts (⟨k4MinusEdge.vertices, k4MinusEdge.edges ++ [(0, 3)]⟩ :
        Cslib.Complexity.Graph).induced 3) = 4 := by
  let G1 : Cslib.Complexity.Graph := ⟨k4MinusEdge.vertices, k4MinusEdge.edges ++ [(0, 3)]⟩
  have hcardV : Fintype.card {v // v ∈ G1.vertices} = 4 := by
    rw [G1.card_vertexSubtype]
    change #([0, 1, 2, 3] : List ℕ).toFinset = 4
    decide
  have hadj_all : ∀ u v : {v // v ∈ G1.vertices}, u ≠ v → G1.induced.Adj u v := by
    rintro ⟨u, hu⟩ ⟨v, hv⟩ hne
    change G1.toSimpleGraph.Adj u v
    rw [Cslib.Complexity.Graph.toSimpleGraph_adj]
    have hu' : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 := by simpa [G1, k4MinusEdge] using hu
    have hv' : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by simpa [G1, k4MinusEdge] using hv
    rcases hu' with rfl | rfl | rfl | rfl <;> rcases hv' with rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl hne | (dsimp only [G1, k4MinusEdge]; decide)
  have huniv : Finset.univ ⊆ kCoreVerts G1.induced 3 := by
    refine subset_kCoreVerts_of_minDegree fun u _ ↦ ?_
    have heq : Finset.univ.filter (G1.induced.Adj u) = Finset.univ.erase u := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
      exact ⟨fun h ↦ (G1.induced.ne_of_adj h).symm, fun h ↦ hadj_all u w h.symm⟩
    rw [heq, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, hcardV]
  have heq_all : kCoreVerts G1.induced 3 = Finset.univ :=
    Finset.Subset.antisymm (Finset.subset_univ _) huniv
  rw [heq_all, Finset.card_univ, hcardV]

private lemma k4MinusEdge_optFollowers : optFollowersGraph k4MinusEdge 3 1 = 4 := by
  have h1 : followerCountList k4MinusEdge 3 [(0, 3)] = 4 := by
    rw [followerCountList_eq_sub_kCoreVerts, k4MinusEdge_kCoreVerts_empty,
      k4MinusEdge_add_kCoreVerts_card]
    simp
  have hle : 4 ≤ optFollowersGraph k4MinusEdge 3 1 :=
    h1 ▸ followerCountList_le_optFollowersGraph k4MinusEdge 3 1 (by simp)
  have hge : optFollowersGraph k4MinusEdge 3 1 ≤ 4 := by
    obtain ⟨A, _, hA⟩ := exists_feasible_followerCountList_eq_opt k4MinusEdge 3 1
    rw [← hA, followerCountList_eq_sub_kCoreVerts]
    have hlen : #(kCoreVerts (⟨k4MinusEdge.vertices, k4MinusEdge.edges ++ A⟩ :
        Cslib.Complexity.Graph).induced 3) ≤ 4 := by
      calc #(kCoreVerts (⟨k4MinusEdge.vertices, k4MinusEdge.edges ++ A⟩ :
              Cslib.Complexity.Graph).induced 3)
          ≤ Fintype.card {v // v ∈ k4MinusEdge.vertices} := Finset.card_le_univ _
        _ = k4MinusEdge.vertices.toFinset.card := Cslib.Complexity.Graph.card_vertexSubtype _
        _ = 4 := by change #([0, 1, 2, 3] : List ℕ).toFinset = 4; decide
    omega
  exact le_antisymm hge hle

/-- Concrete non-vacuity witness showing `EdgeKCoreDecision 3` is nonempty and non-universal. -/
theorem edgeKCoreDecision_witness :
    ((k4MinusEdge, 1), 4) ∈ EdgeKCoreDecision 3 ∧
      ((k4MinusEdge, 1), 5) ∉ EdgeKCoreDecision 3 := by
  simp only [mem_EdgeKCoreDecision_iff, k4MinusEdge_optFollowers]
  omega

/-- Concrete non-vacuity witness showing `GapEdgeKCore 3 α` has both yes- and no-instances for
every `α ∈ (0, 1)`. -/
theorem gapEdgeKCore_witness {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ((k4MinusEdge, 1), 4) ∈ (GapEdgeKCore 3 α).yes ∧
      ((k4MinusEdge, 1), Nat.ceil (4 / α) + 1) ∈ (GapEdgeKCore 3 α).no := by
  rw [mem_yes_GapEdgeKCore, mem_no_GapEdgeKCore, k4MinusEdge_optFollowers]
  refine ⟨le_rfl, ?_, ?_⟩
  · have hceil : 4 / α ≤ (Nat.ceil (4 / α) : ℝ) := Nat.le_ceil _
    have hge : 4 / α ≤ (Nat.ceil (4 / α) + 1 : ℕ) := by push_cast; linarith
    have hmul := mul_le_mul_of_nonneg_left hge hα0.le
    have hsimp : α * (4 / α) = 4 := by field_simp
    linarith
  · have hpos : (0 : ℝ) < (Nat.ceil (4 / α) + 1 : ℕ) := by positivity
    nlinarith

end NonVacuityWitnesses

end Papers.arxiv_1906_12334
