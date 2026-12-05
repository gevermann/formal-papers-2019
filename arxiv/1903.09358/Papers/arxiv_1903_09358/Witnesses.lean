module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pankaj K. Agarwal, Hsien-Chih Chang, Allen
   Xiao, "Efficient Algorithms for Geometric Partial Matching", arXiv:1903.09358,
   https://arxiv.org/abs/1903.09358. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1903_09358.Defs
public import Papers.arxiv_1903_09358.CostScalingBasic
public import Papers.arxiv_1903_09358.CostScalingRefine
public import Papers.arxiv_1903_09358.CostScalingBcp
public import Papers.arxiv_1903_09358.OrlinCore
public import Papers.arxiv_1903_09358.OrlinSearchCore
public import Papers.arxiv_1903_09358.OrlinStarBcp
import Papers.arxiv_1903_09358.Hungarian
import Papers.arxiv_1903_09358.CostScalingAlg
import Papers.arxiv_1903_09358.CostScalingBlock
import Papers.arxiv_1903_09358.OrlinDriver
import Papers.arxiv_1903_09358.Transportation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Unconditional Non-Degenerate Planar Witnesses (`arXiv:1903.09358`)

Concrete, non-degenerate planar point sets, supply-demand instances, and joint-hypothesis
witnesses exercising Theorems 1.1–1.3 and key intermediate lemmas (`lemma_refine_iters`,
`lemma_refine_iter_time`, `lemma_orlin_search_time`, `lemma_orlin_search_amortized`) on
intended-domain inputs (`|A| = 3`, `|B| = 4`, `k = 2`, `p = 2`, `q = 2`, non-collinear points,
distinct unbalanced supplies/demands).

## Main definitions

* `pt2`, `witnessA`, `witnessB`: concrete non-collinear planar point sets of sizes `3` and `4`.
* `witnessSD`: concrete unbalanced integral `SupplyDemand ↥witnessA ↥witnessB` with supply `10`.

## Main results

* `witness_theorem_hung`: concrete execution of Theorem 1.1 (`theorem_hung`) on `witnessA`,
  `witnessB` with `k = 2`, `p = 2`, `q = 2`.
* `witness_theorem_gmcm`: concrete execution of Theorem 1.2 (`theorem_gmcm`) on `witnessA`,
  `witnessB` with `k = 2`, `ε = 1/2`, `p = 2`, `q = 2`.
* `witness_theorem_orlin`: concrete execution of Theorem 1.3 (`theorem_orlin`) on `witnessA`,
  `witnessB`, `witnessSD` (`r = 3 < 4 = n`).
* `witness_orlin_star_nonvacuous`: unconditional joint witness for all hypotheses of Lemmas 4.2
  and 4.3 (`r = 2 ≤ √4 = 2`, `n = 4`).
* `witness_refine_nonvacuous`: unconditional joint witness for all hypotheses of Lemmas 3.6 and 3.8
  (`r = 3`, `n = 3`, `k = 2`, `θ = 1`).
-/

public section

namespace Papers.arxiv_1903_09358

open Cslib.DataStructure

/-! ### Concrete Non-Collinear Planar Point Sets (`|A| = 3`, `|B| = 4`) -/

/-- Planar point `(x, y)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def pt2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x, y]

private theorem pt2_ne_of_fst {x₁ y₁ x₂ y₂ : ℝ} (h : x₁ ≠ x₂) : pt2 x₁ y₁ ≠ pt2 x₂ y₂ := by
  intro heq
  have h0 : (pt2 x₁ y₁) 0 = (pt2 x₂ y₂) 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) heq
  exact h (by simpa [pt2] using h0)

private theorem pt2_ne_of_snd {x₁ y₁ x₂ y₂ : ℝ} (h : y₁ ≠ y₂) : pt2 x₁ y₁ ≠ pt2 x₂ y₂ := by
  intro heq
  have h1 : (pt2 x₁ y₁) 1 = (pt2 x₂ y₂) 1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) heq
  exact h (by simpa [pt2] using h1)

/-- Non-collinear left planar point set `A = {(0,0), (2,0), (0,3)}` of cardinality `3`. -/
noncomputable def witnessA : Finset (EuclideanSpace ℝ (Fin 2)) := by
  classical
  exact {pt2 0 0, pt2 2 0, pt2 0 3}

/-- Non-collinear right planar point set `B = {(1,0), (3,1), (0,2), (4,4)}` of cardinality `4`. -/
noncomputable def witnessB : Finset (EuclideanSpace ℝ (Fin 2)) := by
  classical
  exact {pt2 1 0, pt2 3 1, pt2 0 2, pt2 4 4}

theorem witnessA_card : witnessA.card = 3 := by
  classical
  unfold witnessA
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp only [Finset.mem_singleton]
    exact pt2_ne_of_fst (by norm_num)
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨pt2_ne_of_fst (by norm_num), pt2_ne_of_snd (by norm_num)⟩

theorem witnessB_card : witnessB.card = 4 := by
  classical
  unfold witnessB
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp only [Finset.mem_singleton]
    exact pt2_ne_of_fst (by norm_num)
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨pt2_ne_of_fst (by norm_num), pt2_ne_of_fst (by norm_num)⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨pt2_ne_of_fst (by norm_num), pt2_ne_of_fst (by norm_num),
      pt2_ne_of_fst (by norm_num)⟩

/-! ### Unbalanced Integral Supply-Demand Witness (`|A| = 3`, `|B| = 4`, Total Supply `10`) -/

private noncomputable def witnessSupplyFn (x : EuclideanSpace ℝ (Fin 2)) : ℤ := by
  classical
  exact if x = pt2 0 0 then 2 else if x = pt2 2 0 then 3 else 5

private noncomputable def witnessDemandFn (x : EuclideanSpace ℝ (Fin 2)) : ℤ := by
  classical
  exact if x = pt2 1 0 then -1 else if x = pt2 3 1 then -2 else if x = pt2 0 2 then -3 else -4

/-- Non-degenerate unbalanced integral supply-demand function on `witnessA` and `witnessB`:
supplies `2, 3, 5` (total `10`) and demands `-1, -2, -3, -4` (total `-10`). -/
noncomputable def witnessSD : SupplyDemand ↥witnessA ↥witnessB where
  supplyA a := witnessSupplyFn a.1
  demandB b := witnessDemandFn b.1
  supplyA_pos a := by
    classical
    unfold witnessSupplyFn
    split_ifs <;> norm_num
  demandB_neg b := by
    classical
    unfold witnessDemandFn
    split_ifs <;> norm_num
  balanced := by
    classical
    have hA : ∑ a : ↥witnessA, witnessSupplyFn a.1 = 10 := by
      rw [Finset.univ_eq_attach, Finset.sum_attach witnessA witnessSupplyFn]
      unfold witnessA
      have h01 : pt2 0 0 ≠ pt2 2 0 := pt2_ne_of_fst (by norm_num)
      have h02 : pt2 0 0 ≠ pt2 0 3 := pt2_ne_of_snd (by norm_num)
      have h12 : pt2 2 0 ≠ pt2 0 3 := pt2_ne_of_fst (by norm_num)
      rw [Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]),
        Finset.sum_singleton]
      simp [witnessSupplyFn, h01.symm, h02.symm, h12.symm]
    have hB : ∑ b : ↥witnessB, witnessDemandFn b.1 = -10 := by
      rw [Finset.univ_eq_attach, Finset.sum_attach witnessB witnessDemandFn]
      unfold witnessB
      have h01 : pt2 1 0 ≠ pt2 3 1 := pt2_ne_of_fst (by norm_num)
      have h02 : pt2 1 0 ≠ pt2 0 2 := pt2_ne_of_fst (by norm_num)
      have h03 : pt2 1 0 ≠ pt2 4 4 := pt2_ne_of_fst (by norm_num)
      have h12 : pt2 3 1 ≠ pt2 0 2 := pt2_ne_of_fst (by norm_num)
      have h13 : pt2 3 1 ≠ pt2 4 4 := pt2_ne_of_fst (by norm_num)
      have h23 : pt2 0 2 ≠ pt2 4 4 := pt2_ne_of_fst (by norm_num)
      rw [Finset.sum_insert (by simp [h01, h02, h03]),
        Finset.sum_insert (by simp [h12, h13]),
        Finset.sum_insert (by simp [h23]), Finset.sum_singleton]
      simp [witnessDemandFn, h01.symm, h02.symm, h03.symm, h12.symm, h13.symm, h23.symm]
    rw [hA, hB]
    norm_num

/-! ### Non-Degenerate Instantiations of Theorems 1.1, 1.2, and 1.3 -/

private theorem exists_of_costHoare_empty {ι : Type} [DecidableEq ι] {r n : ℕ}
    {c : Fin r × Fin n → ℝ} {α : Type} {prog : (multiBcpSpec ι c).Client α}
    {post : α → (ι → BcpState r n) → Prop} {bud : (ι → BcpState r n) → ℕ}
    (hch : (multiBcpSpec ι c).CostHoare (multiBcpCharge (fun _ _ _ => 1))
      (· = fun _ => BcpState.empty r n) prog post bud) :
    ∃ x : α, post x ((multiBcpSpec ι c).clientState (fun _ => BcpState.empty r n) prog) := by
  have hiff := (StateTransitionSpec.costHoare_iff_ofFn _ _ _ _ _).mp hch
  exact ⟨_, ((StateTransitionSpec.hoare_iff_ofFn _ _ _).mp hiff.1
    (fun _ => BcpState.empty r n) rfl).2⟩

/-- Unconditional non-degenerate witness exercising **Theorem 1.1** (`theorem_hung`) on
`witnessA` (`|A| = 3`), `witnessB` (`|B| = 4`), `k = 2`, `p = 2`, `q = 2`. -/
theorem witness_theorem_hung :
    ∃ M : Finset (↥witnessA × ↥witnessB),
      IsMinCostPartialMatching (planarCost 2 2 witnessA witnessB) 2 M := by
  obtain ⟨_, _, _, hspec⟩ := theorem_hung 2 2 1 1
  exact exists_of_costHoare_empty (hspec 4 2 witnessA witnessB
    (by rw [witnessA_card]; norm_num) (by rw [witnessB_card])
    (by rw [witnessA_card]; norm_num) (by rw [witnessB_card]; norm_num)
    (fun _ _ _ => 1) (fun _ _ _ => by norm_num))

/-- Unconditional non-degenerate witness exercising **Theorem 1.2** (`theorem_gmcm`) on
`witnessA` (`|A| = 3`), `witnessB` (`|B| = 4`), `k = 2`, `ε = 1 / 2`, `p = 2`, `q = 2`. -/
theorem witness_theorem_gmcm :
    ∃ M : Finset (↥witnessA × ↥witnessB),
      IsApproxMinCostPartialMatching (planarCost 2 2 witnessA witnessB) 2 (1 / 2) M := by
  obtain ⟨_, _, _, hspec⟩ := theorem_gmcm 2 2 1 1
  exact exists_of_costHoare_empty (hspec 4 2 (1 / 2) witnessA witnessB (by norm_num)
    (by rw [witnessA_card]; norm_num) (by rw [witnessB_card])
    (by rw [witnessA_card]; norm_num) (by rw [witnessB_card]; norm_num)
    (fun _ _ _ => 1) (fun _ _ _ => by norm_num))

/-- Unconditional non-degenerate witness exercising **Theorem 1.3** (`theorem_orlin`) on
`witnessA` (`|A| = 3`), `witnessB` (`|B| = 4`), and `witnessSD` (`p = 2`, `q = 2`). -/
theorem witness_theorem_orlin :
    ∃ τ : TransportMap witnessSD,
      IsOptimalTransportMap (planarCost 2 2 witnessA witnessB) τ := by
  obtain ⟨_, _, _, hspec⟩ := theorem_orlin 2 2 1 1
  exact exists_of_costHoare_empty (hspec 3 4 witnessA witnessB witnessSD
    witnessA_card witnessB_card (by norm_num)
    (fun _ _ _ => 1) (fun _ _ _ => by norm_num))

/-! ### Joint Non-Vacuity Witnesses for Lemmas 4.2–4.3 and 3.6–3.8 -/

/-- Unconditional joint witness showing all hypotheses of **Lemmas 4.2 and 4.3**
(`lemma_orlin_search_time`, `lemma_orlin_search_amortized`) are simultaneously satisfied on a
non-degenerate unbalanced planar instance (`r = 2 ≤ √4 = 2`, `n = 4`). -/
theorem witness_orlin_star_nonvacuous :
    ∃ (c : Fin 2 × Fin 4 → ℝ) (sd : SupplyDemand (Fin 2) (Fin 4))
      (F_C : Finset (Fin 2 × Fin 4)) (f : Fin 2 → Fin 4 → ℝ)
      (πA : Fin 2 → ℝ) (πB : Fin 4 → ℝ) (Δ gShift : ℝ)
      (isHeavy : Fin 2 → Bool) (heavyShift : Fin 2 → ℝ)
      (st : Fin 5 → BcpState 2 4),
      2 ≤ Nat.sqrt 4 ∧
      OrlinStateInv c sd F_C f πA πB Δ gShift ∧
      (activeExcessSuper sd F_C f Δ).Nonempty ∧
      (activeDeficitSuper sd F_C f Δ).Nonempty ∧
      StarBcpAligned sd (F_C ∪ orlinSupp f) πB Δ isHeavy heavyShift st := by
  let ptsA : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![pt2 0 0, pt2 2 0]
  let ptsB : Fin 4 → EuclideanSpace ℝ (Fin 2) := ![pt2 1 0, pt2 3 1, pt2 0 2, pt2 4 4]
  let c : Fin 2 × Fin 4 → ℝ := fun e => lpDistPow 2 2 (ptsA e.1) (ptsB e.2)
  let sd : SupplyDemand (Fin 2) (Fin 4) :=
    { supplyA := ![10, 3]
      demandB := ![-1, -1, -1, -10]
      supplyA_pos := fun i => by fin_cases i <;> decide
      demandB_neg := fun j => by fin_cases j <;> decide
      balanced := by decide }
  let Δ : ℝ := ∑ a : Fin 2, (sd.supplyA a : ℝ)
  have hΔ_eq : Δ = 13 := by
    simp only [Δ, Fin.sum_univ_two, sd]
    norm_num
  let f : Fin 2 → Fin 4 → ℝ := fun _ _ => 0
  let st : Fin 5 → BcpState 2 4 :=
    Function.update (fun _ => BcpState.empty 2 4) (idxIso 2)
      ⟨∅, orlinAliveB sd Δ, fun _ => 0, fun _ => 0⟩
  have hst : OrlinStateInv c sd ∅ f (fun _ => 0) (fun _ => 0) Δ 0 :=
    orlinStateInv_init (c := c) (fun e => lpDistPow_nonneg 2 2 _ _) sd (by norm_num)
  have hsing : ∀ v : Fin 2 ⊕ Fin 4, bipComp (∅ : Finset (Fin 2 × Fin 4)) v = {v} := by
    intro v
    ext w
    simp only [Finset.mem_singleton, mem_bipComp]
    constructor
    · rintro ⟨p⟩
      cases p with
      | nil => rfl
      | @cons _ _ _ hadj _ =>
        rw [bipGraph_adj_iff_mem] at hadj
        rcases hadj with ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ <;> simp at h
    · rintro rfl; exact SimpleGraph.Reachable.refl _
  have hex : (activeExcessSuper sd ∅ f Δ).Nonempty := by
    refine ⟨bipComp ∅ (.inl 0), mem_activeExcessSuper.mpr ⟨bipComp_mem_bipComps _ _, ?_⟩⟩
    rw [hsing, hΔ_eq, orlinSetImb_eq_sum, Finset.sum_singleton, orlinVertImb_inl]
    simp only [f, Finset.sum_const_zero, sub_zero, sd, Matrix.cons_val_zero]
    norm_num
  have hdef : (activeDeficitSuper sd ∅ f Δ).Nonempty := by
    refine ⟨bipComp ∅ (.inr 3), mem_activeDeficitSuper.mpr ⟨bipComp_mem_bipComps _ _, ?_⟩⟩
    rw [hsing, hΔ_eq, orlinSetImb_eq_sum, Finset.sum_singleton, orlinVertImb_inr]
    simp only [f, Finset.sum_const_zero, add_zero, sd]
    norm_num
  have hsupp0 : orlinSupp f = ∅ := by
    ext ⟨a, b⟩; simp [mem_orlinSupp, f]
  have hdeg0 : ∀ b : Fin 4, bipDegB (∅ : Finset (Fin 2 × Fin 4)) b = 0 := fun b => by
    rw [bipDegB_eq_card]; simp
  have hmul0 : bipMulti (∅ : Finset (Fin 2 × Fin 4)) = ∅ := by
    ext b; simp [mem_bipMulti, hdeg0 b]
  have hstar0 : bipStarAll (∅ : Finset (Fin 2 × Fin 4)) = ∅ := by
    ext b; simp [mem_bipStarAll, hdeg0 b]
  have hstarOf0 : ∀ a : Fin 2, bipStarOf (∅ : Finset (Fin 2 × Fin 4)) a = ∅ := fun a => by
    ext b; simp [mem_bipStarOf]
  have hst_ne : ∀ idx, idx ≠ idxIso 2 → st idx = BcpState.empty 2 4 := fun idx hne => by
    simp [st, Function.update_of_ne hne]
  have hal : StarBcpAligned sd (∅ ∪ orlinSupp f) (fun _ => 0) Δ
      (fun _ => false) (fun _ => 0) st := by
    rw [hsupp0, Finset.union_empty]
    refine ⟨fun idx => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      fun _ h => Bool.noConfusion h, fun a _ => ?_⟩
    · by_cases h0 : idx = idxIso 2
      · subst h0; simp [st]
      · rw [hst_ne idx h0]; exact BcpState.empty_activeA 2 4
    · simp only [st, Function.update_self]
      ext b; simp [hdeg0 b]
    · intro b _; simp [st]
    · rw [hst_ne _ idxIso_ne_idxMulti.symm, BcpState.empty_activeB, hmul0]
    · intro b hb
      rw [hst_ne _ idxIso_ne_idxMulti.symm, BcpState.empty_activeB] at hb
      simp at hb
    · rw [hst_ne _ idxIso_ne_idxLight.symm, BcpState.empty_activeB, hstar0]; simp
    · intro b hb
      rw [hst_ne _ idxIso_ne_idxLight.symm, BcpState.empty_activeB] at hb
      simp at hb
    · intro a
      rw [hst_ne _ (idxIso_ne_idxHeavy a).symm, BcpState.empty_activeB]; simp
    · intro a b hb
      rw [hst_ne _ (idxIso_ne_idxHeavy a).symm, BcpState.empty_activeB] at hb
      simp at hb
    · rw [hstarOf0 a]; simp
  exact ⟨c, sd, ∅, f, fun _ => 0, fun _ => 0, Δ, 0, fun _ => false, fun _ => 0, st,
    Nat.le_sqrt.mpr (by norm_num), hst, hex, hdef, hal⟩

/-- Unconditional joint witness showing all hypotheses of **Lemmas 3.6 and 3.8**
(`lemma_refine_iters`, `lemma_refine_iter_time`) are simultaneously satisfied on a
non-degenerate planar instance (`r = 3`, `n = 3`, `k = 2`, `θ = 1`). -/
theorem witness_refine_nonvacuous :
    ∃ (c : Fin 3 × Fin 3 → ℝ) (f_circ f : IntPseudoflow 3 3)
      (π₀ π : NetVertex 3 3 → ℝ) (st : Fin 4 → BcpState 3 3),
      IsCirculation 2 f_circ ∧
      IsThetaOptimal c (2 * 1) f_circ π₀ ∧
      UnitDegreeInv f ∧
      0 < totalExcess 2 f ∧
      totalExcess 2 f ≤ 3 * 2 ∧
      IsThetaOptimal c 1 f π ∧
      DeadPotStrictInv 2 1 f π ∧
      RefineBcpAligned 2 f π st := by
  let ptsA : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![pt2 0 0, pt2 3 0, pt2 6 0]
  let ptsB : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![pt2 1 0, pt2 4 0, pt2 7 0]
  let c : Fin 3 × Fin 3 → ℝ := fun e => lpDistPow 2 2 (ptsA e.1) (ptsB e.2)
  let M : Finset (Fin 3 × Fin 3) := {(0, 0), (1, 1)}
  have hM : IsPartialMatching 2 M := by
    refine ⟨⟨fun _ _ => rfl, ?_, ?_⟩, by decide⟩ <;> decide
  let f_circ : IntPseudoflow 3 3 := flowOfMatching M
  have hcirc : IsCirculation 2 f_circ := isCirculation_flowOfMatching hM
  have hce_le : ∀ e ∈ M, c e ≤ 1 := by
    intro e he
    have hcases : e = (0, 0) ∨ e = (1, 1) := by simpa [M] using he
    rcases hcases with rfl | rfl
    · have h1 : lpDist 2 (pt2 0 0) (pt2 1 0) = 1 := by
        rw [lpDist_eq_abs_of_snd_eq 2 (by simp [pt2])]
        have h0 : (pt2 0 0) 0 = 0 := by simp [pt2]
        have h1' : (pt2 1 0) 0 = 1 := by simp [pt2]
        rw [h0, h1']; norm_num
      simp only [c, ptsA, ptsB, lpDistPow_eq_pow, Matrix.cons_val_zero, h1]
      norm_num
    · have h1 : lpDist 2 (pt2 3 0) (pt2 4 0) = 1 := by
        rw [lpDist_eq_abs_of_snd_eq 2 (by simp [pt2])]
        have h0 : (pt2 3 0) 0 = 3 := by simp [pt2]
        have h1' : (pt2 4 0) 0 = 4 := by simp [pt2]
        rw [h0, h1']; norm_num
      simp only [c, ptsA, ptsB, lpDistPow_eq_pow, Matrix.cons_val_one, Matrix.cons_val_zero, h1]
      norm_num
  have hopt_circ : IsThetaOptimal c (2 * 1) f_circ (fun _ => 0) := by
    intro ⟨arc, fwd⟩ hres
    cases fwd
    · rw [ResArc.inResidual_mk_false] at hres
      rw [ResArc.reducedCost_mk_false]
      cases arc with
      | srcToLeft _ => simp only [NetArc.reducedCost_srcToLeft]; norm_num
      | rightToSink _ => simp only [NetArc.reducedCost_rightToSink]; norm_num
      | bip a b =>
        have hab : (a, b) ∈ M := by
          rw [← matchingOfFlow_flowOfMatching M, mem_matchingOfFlow]; exact hres
        simp only [NetArc.reducedCost_bip]; linarith [hce_le (a, b) hab]
    · rw [ResArc.reducedCost_mk_true]
      cases arc with
      | srcToLeft _ => simp only [NetArc.reducedCost_srcToLeft]; norm_num
      | rightToSink _ => simp only [NetArc.reducedCost_rightToSink]; norm_num
      | bip a b =>
        simp only [NetArc.reducedCost_bip]
        linarith [lpDistPow_nonneg 2 2 (ptsA a) (ptsB b)]
  let f : IntPseudoflow 3 3 := fun _ => false
  let π : NetVertex 3 3 → ℝ := recoverDeadPotStrict 2 1 f (fun _ => 0)
  have hopt0 : IsThetaOptimal c 1 f (fun _ => 0) :=
    zeroFlow_thetaOptimal (fun e => lpDistPow_nonneg 2 2 _ _) (by norm_num)
  have hopt : IsThetaOptimal c 1 f π := recoverDeadPotStrict_thetaOptimal hopt0
  have hdead : DeadPotStrictInv 2 1 f π := deadPotStrictInv_recoverDeadPotStrict 2 1 f (fun _ => 0)
  have hexc_eq : totalExcess 2 f = 2 := totalExcess_zeroFlow 2
  let s0 : Fin 4 → BcpState 3 3 := fun _ => BcpState.empty 3 3
  have hinit := (lemma_refine_iter_time (c := c) (k := 2) (θ := 1) (by norm_num) (by norm_num)
    (by norm_num) (fun _ _ _ => 1) (B := 1) (fun _ _ _ => le_rfl)).1 f π
  have hiff := (StateTransitionSpec.costHoare_iff_ofFn _ _ _ _ _).mp hinit
  have hal := ((StateTransitionSpec.hoare_iff_ofFn _ _ _).mp hiff.1 s0 fun _ =>
    ⟨BcpState.empty_activeA 3 3, BcpState.empty_activeB 3 3⟩).2
  exact ⟨c, f_circ, f, fun _ => 0, π,
    (multiBcpSpec (Fin 4) c).clientState s0 (initRefineBcp c 2 f π),
    hcirc, hopt_circ, unitDegreeInv_zero, by omega, by omega, hopt, hdead, hal⟩

end Papers.arxiv_1903_09358

end
