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

public import Papers.arxiv_1903_09358.CostScalingBlock
public import Papers.arxiv_1903_09358.ScaleEstimate
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cost-Scaling Partial Matching Algorithm and Theorem 1.2 (Section 3)

Assembles the full `(1 + ε)`-approximate geometric partial matching algorithm from the starting
scale scan (`ScaleScan`, `ScaleEstimate`), `Scale-Init` (`CostScalingRefine`), and the 4-BCP
`Refine` loop (`CostScalingBlock`), proving **Theorem 1.2** (`theorem_gmcm`, `main.tex:371-377`).

## Main definitions

* `refineLoop`: runs `t` iterations of `refineIter`, stopping early once `totalExcess k f = 0`.
* `scaleStep`, `scaleLoop`: one cost-scaling phase (`Scale-Init` + `initRefineBcp` +
  `46 * Nat.sqrt k + 51` iterations of `refineIter` + `clearRefineBcp`) and `S` halving phases.
* `costScalingBudget`: explicit worst-case operation budget for `costScalingPartialMatching`.
* `costScalingPartialMatching`: full `(1 + ε)`-approximation client on `multiBcpSpec (Fin 4)`.

## Main results

* `costHoare_refineLoop`: wires Lemma 3.6 (`lemma_refine_iters`) and Lemma 3.8
  (`lemma_refine_iter_time`) to establish circulation termination in `46 * √k + 51` iterations.
* `costHoare_scaleLoop`: proves `S` halving scales produce a `(θ₀ / 2^S)`-optimal circulation.
* `costHoare_costScalingPartialMatching`: end-to-end correctness and explicit budget bound.
* `theorem_gmcm`: **Theorem 1.2** (`main.tex:371-377`), computing a `(1 + ε)`-approximate
  minimum-cost size-`k` planar matching in `O((n + k √k) (log n)^(d + 2) log(1 / ε))` time.
-/

namespace Papers.arxiv_1903_09358

open Cslib.Algorithms.Lean.MaxFlow Cslib.DataStructure

public section

variable {r n : ℕ}

/-! ### Existence of an MST and Sorted Edge List on `⊤` -/

private theorem exists_star_tree {V : Type*} [Finite V] (v₀ : V) :
    ∃ T : SimpleGraph V, T ≤ ⊤ ∧ T.IsTree := by
  let T : SimpleGraph V :=
    { Adj := fun u v => (u = v₀ ∧ v ≠ v₀) ∨ (v = v₀ ∧ u ≠ v₀)
      symm := ⟨fun _ _ h => by tauto⟩
      loopless := ⟨fun _ h => by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact h2 h1⟩ }
  have : Nonempty V := ⟨v₀⟩
  have hconn : T.Connected := by
    refine SimpleGraph.Connected.mk fun u v => ?_
    have hto : ∀ w : V, T.Reachable v₀ w := fun w => by
      by_cases hw : w = v₀
      · subst hw; exact .refl _
      · exact SimpleGraph.Adj.reachable (Or.inl ⟨rfl, hw⟩)
    exact (hto u).symm.trans (hto v)
  have hcard : Nat.card T.edgeSet + 1 = Nat.card V := by
    classical
    let : Fintype V := Fintype.ofFinite V
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    have h1 : Fintype.card T.edgeSet = T.edgeFinset.card := (Set.toFinset_card T.edgeSet).symm
    rw [h1]
    have hset : T.edgeFinset =
        (Finset.univ.erase v₀).image (fun w => s(v₀, w)) := by
      ext e
      induction e using Sym2.ind with
      | _ u w =>
        simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_image,
          Finset.mem_erase, Finset.mem_univ, and_true, T, Sym2.eq_iff]
        constructor
        · rintro (⟨rfl, hne⟩ | ⟨rfl, hne⟩)
          · exact ⟨w, hne, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨u, hne, Or.inr ⟨rfl, rfl⟩⟩
        · rintro ⟨x, hne, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
          · exact Or.inl ⟨rfl, hne⟩
          · exact Or.inr ⟨rfl, hne⟩
    rw [hset, Finset.card_image_of_injOn]
    · rw [Finset.card_erase_add_one (Finset.mem_univ v₀), Finset.card_univ]
    · intro x _ y _ hEq
      rcases Sym2.eq_iff.mp hEq with ⟨_, h⟩ | ⟨h1, h2⟩
      · exact h
      · exact h2.trans h1
  exact ⟨T, le_top, SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hconn, hcard⟩⟩

private theorem exists_mst_sorted_edges {V : Type*} [Fintype V] [Nonempty V]
    (w : Sym2 V → ℝ) :
    ∃ (T : SimpleGraph V) (edges : List (V × V)),
      let es := edges.map fun p => s(p.1, p.2)
      SimpleGraph.IsMST ⊤ w T ∧
      (∀ e, e ∈ es ↔ e ∈ T.edgeSet) ∧
      (es.Pairwise fun e₁ e₂ => w e₁ ≤ w e₂) ∧
      edges.length + 1 = Fintype.card V := by
  classical
  let trees : Finset (SimpleGraph V) := Finset.univ.filter fun T => T ≤ ⊤ ∧ T.IsTree
  obtain ⟨v₀⟩ := ‹Nonempty V›
  obtain ⟨T₀, hle0, htr0⟩ := exists_star_tree v₀
  have hne : trees.Nonempty := ⟨T₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle0, htr0⟩⟩
  obtain ⟨T, hT_mem, hT_min⟩ := trees.exists_min_image (fun G => SimpleGraph.edgeWeightSum G w) hne
  obtain ⟨hT_le, hT_tree⟩ := (Finset.mem_filter.mp hT_mem).2
  have hMST : SimpleGraph.IsMST ⊤ w T :=
    ⟨⟨hT_le, hT_tree⟩, fun T' hT' =>
      hT_min T' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT'.1, hT'.2⟩)⟩
  let es0 := T.edgeFinset.toList
  let es := es0.mergeSort (fun e₁ e₂ => decide (w e₁ ≤ w e₂))
  have hes_perm : es.Perm es0 := List.mergeSort_perm es0 _
  have hes_mem : ∀ e, e ∈ es ↔ e ∈ T.edgeSet := fun e => by
    rw [hes_perm.mem_iff]
    simp [es0]
  have hes_sorted : es.Pairwise fun e₁ e₂ => w e₁ ≤ w e₂ := by
    have hpw := List.pairwise_mergeSort (le := fun e₁ e₂ => decide (w e₁ ≤ w e₂))
      (fun a b c hab hbc => by
        simp only [decide_eq_true_eq] at hab hbc ⊢; exact le_trans hab hbc)
      (fun a b => by
        simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total (w a) (w b)) es0
    exact hpw.imp fun h => of_decide_eq_true h
  have hcard_es : es.length + 1 = Fintype.card V := by
    have h := (SimpleGraph.isTree_iff_connected_and_card.mp hT_tree).2
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h
    have h1 : Fintype.card T.edgeSet = T.edgeFinset.card := (Set.toFinset_card T.edgeSet).symm
    have h2 : es.length = T.edgeFinset.card := by
      rw [hes_perm.length_eq]; exact Finset.length_toList T.edgeFinset
    omega
  let edges : List (V × V) := es.map fun e => e.out
  have hmap_eq : (edges.map fun p => s(p.1, p.2)) = es := by
    simp only [edges, List.map_map]
    conv_rhs => rw [← List.map_id es]
    refine List.map_congr_left fun e _ => ?_
    exact Quot.out_eq e
  refine ⟨T, edges, ?_, ?_, ?_, ?_⟩
  · exact hMST
  · simpa [hmap_eq] using hes_mem
  · simpa [hmap_eq] using hes_sorted
  · simpa [edges] using hcard_es

/-! ### `Refine` Loop Wiring Lemma 3.6 and Lemma 3.8 -/

/-- Right-recursive `Refine` loop executing `t` iterations of `refineIter` (returning early once
`totalExcess k f = 0`). -/
noncomputable def refineLoop (c : Fin r × Fin n → ℝ) (k : ℕ) (θ : ℝ) :
    ℕ → IntPseudoflow r n → (NetVertex r n → ℝ) →
    (multiBcpSpec (Fin 4) c).Client (IntPseudoflow r n × (NetVertex r n → ℝ))
  | 0, f, π => pure (f, π)
  | t + 1, f, π => do
    let p ← refineLoop c k θ t f π
    if totalExcess k p.1 = 0 then pure p
    else refineIter c k θ p.1 p.2

private theorem refineLoop_succ (c : Fin r × Fin n → ℝ) (k : ℕ) (θ : ℝ) (t : ℕ)
    (f : IntPseudoflow r n) (π : NetVertex r n → ℝ) :
    refineLoop c k θ (t + 1) f π =
      (refineLoop c k θ t f π >>= fun p =>
        if totalExcess k p.1 = 0 then pure p else refineIter c k θ p.1 p.2) :=
  rfl

private theorem costHoare_refineLoop_base {c : Fin r × Fin n → ℝ} {k : ℕ} {θ : ℝ}
    (hθ : 0 < θ) (hkr : k ≤ r) (hkn : k ≤ n)
    {f₀ : IntPseudoflow r n} (hunit₀ : UnitDegreeInv f₀)
    (hexc₀ : totalExcess k f₀ ≤ 3 * k)
    {π₀ : NetVertex r n → ℝ} (hopt₀ : IsThetaOptimal c θ f₀ π₀)
    (hdead₀ : DeadPotStrictInv k θ f₀ π₀)
    (bcpCharge : Fin 4 → BcpState r n → BcpOp r n → ℕ) {B : ℕ}
    (hB : ∀ idx s op, bcpCharge idx s op ≤ B) :
    ∀ t : ℕ,
      (multiBcpSpec (Fin 4) c).CostHoare (multiBcpCharge bcpCharge)
        (RefineBcpAligned k f₀ π₀)
        (refineLoop c k θ t f₀ π₀)
        (fun res s =>
          IsThetaOptimal c θ res.1 res.2 ∧
          UnitDegreeInv res.1 ∧
          DeadPotStrictInv k θ res.1 res.2 ∧
          totalExcess k res.1 ≤ 3 * k ∧
          RefineBcpAligned k res.1 res.2 s)
        (fun _ => t * (6000 * k * (B + Nat.log 2 (r + n + 2) + 1)))
  | 0 =>
    (StateTransitionSpec.CostHoare.pure (D := multiBcpSpec (Fin 4) c)
      (charge := multiBcpCharge bcpCharge) (f₀, π₀) fun _ hal =>
      ⟨hopt₀, hunit₀, hdead₀, hexc₀, hal⟩).consequence
      (fun _ h => h) (fun _ _ h => h) (fun _ _ => by omega)
  | t + 1 => by
    unfold refineLoop
    have ih := costHoare_refineLoop_base hθ hkr hkn hunit₀ hexc₀ hopt₀ hdead₀ bcpCharge hB t
    set Citer := 6000 * k * (B + Nat.log 2 (r + n + 2) + 1)
    refine ih.bind (next := fun _ _ => Citer) (fun p => ?_)
      (fun _ _ _ _ _ => by ring_nf; omega)
    let Q := IsThetaOptimal c θ p.1 p.2 ∧ UnitDegreeInv p.1 ∧
      DeadPotStrictInv k θ p.1 p.2 ∧ totalExcess k p.1 ≤ 3 * k
    refine (costHoare_and_left (D := multiBcpSpec (Fin 4) c) (Q := Q)
      (budget := fun _ => Citer)
      fun ⟨hopt, hunit, hdead, hexc⟩ => ?_).consequence
      (fun s ⟨h1, h2, h3, h4, hal⟩ => ⟨⟨h1, h2, h3, h4⟩, hal⟩)
      (fun _ _ h => h.2) (fun _ _ => le_rfl)
    split_ifs with hz
    · exact (StateTransitionSpec.CostHoare.pure p fun _ hal =>
        ⟨hopt, hunit, hdead, hexc, hal⟩).consequence
        (fun _ h => h) (fun _ _ h => h) (fun _ _ => Nat.zero_le _)
    · have hpos : 0 < totalExcess k p.1 := Nat.pos_of_ne_zero hz
      exact (costHoare_refineIter hθ hkr hkn hunit hpos hexc hopt hdead bcpCharge hB).consequence
        (fun _ h => h)
        (fun res s ⟨hspec, hunit', hdead', hal'⟩ =>
          ⟨hspec.thetaOpt, hunit', hdead', le_trans (le_of_lt (hspec.excessDrop hpos)) hexc, hal'⟩)
        (fun _ _ => le_rfl)

/-- Full specification of `refineLoop` at `46 * Nat.sqrt k + 51` iterations, directly invoking
**Lemma 3.6** (`lemma_refine_iters`) and **Lemma 3.8** (`costHoare_refineIter`). -/
theorem costHoare_refineLoop {c : Fin r × Fin n → ℝ} {k : ℕ} {θ : ℝ}
    (hθ : 0 < θ) (hkr : k ≤ r) (hkn : k ≤ n)
    {f_circ : IntPseudoflow r n} {π_prev : NetVertex r n → ℝ}
    (hf_circ : IsCirculation k f_circ) (hopt_circ : IsThetaOptimal c (2 * θ) f_circ π_prev)
    {f₀ : IntPseudoflow r n} (hunit₀ : UnitDegreeInv f₀)
    (hexc₀ : totalExcess k f₀ ≤ 3 * k)
    {π₀ : NetVertex r n → ℝ} (hopt₀ : IsThetaOptimal c θ f₀ π₀)
    (hdead₀ : DeadPotStrictInv k θ f₀ π₀)
    (hpot_ge : ∀ v, IsExcess k f₀ v → π_prev v ≤ π₀ v)
    (hpot_def : ∀ v, IsDeficit k f₀ v → π₀ v ≤ π_prev v + 3 * θ)
    (bcpCharge : Fin 4 → BcpState r n → BcpOp r n → ℕ) {B : ℕ}
    (hB : ∀ idx s op, bcpCharge idx s op ≤ B) :
    (multiBcpSpec (Fin 4) c).CostHoare (multiBcpCharge bcpCharge)
      (RefineBcpAligned k f₀ π₀)
      (refineLoop c k θ (46 * Nat.sqrt k + 51) f₀ π₀)
      (fun res s =>
        IsCirculation k res.1 ∧
        IsThetaOptimal c θ res.1 res.2 ∧
        RefineBcpAligned k res.1 res.2 s)
      (fun _ => (46 * Nat.sqrt k + 51) * (6000 * k * (B + Nat.log 2 (r + n + 2) + 1))) := by
  generalize hT : 46 * Nat.sqrt k + 51 = T
  let D := multiBcpSpec (Fin 4) c
  have hbase := fun t => costHoare_refineLoop_base hθ hkr hkn hunit₀ hexc₀ hopt₀ hdead₀
    bcpCharge hB t
  rw [StateTransitionSpec.costHoare_iff_ofFn]
  refine ⟨(StateTransitionSpec.hoare_iff_ofFn _ _ _).mpr fun s₀ hs₀ => ?_,
    fun s₀ hs₀ => ((StateTransitionSpec.costHoare_iff_ofFn _ _ _ _ _).mp (hbase T)).2 s₀ hs₀⟩
  have hv_all : ∀ t,
      D.ValidHistory s₀ (D.clientHistory s₀ (refineLoop c k θ t f₀ π₀)) ∧
      let res := D.clientResult s₀ (refineLoop c k θ t f₀ π₀)
      let st := D.clientState s₀ (refineLoop c k θ t f₀ π₀)
      IsThetaOptimal c θ res.1 res.2 ∧ UnitDegreeInv res.1 ∧
      DeadPotStrictInv k θ res.1 res.2 ∧ totalExcess k res.1 ≤ 3 * k ∧
      RefineBcpAligned k res.1 res.2 st := fun t =>
    ((StateTransitionSpec.hoare_iff_ofFn _ _ _).mp
      ((StateTransitionSpec.costHoare_iff_ofFn _ _ _ _ _).mp (hbase t)).1) s₀ hs₀
  let seq : ℕ → IntPseudoflow r n × (NetVertex r n → ℝ) :=
    fun t => D.clientResult s₀ (refineLoop c k θ t f₀ π₀)
  have hseq0 : seq 0 = (f₀, π₀) := D.clientResult_pure s₀ (f₀, π₀)
  have hstep_eq : ∀ t,
      seq (t + 1) = D.clientResult (D.clientState s₀ (refineLoop c k θ t f₀ π₀))
        (if totalExcess k (seq t).1 = 0 then pure (seq t)
         else refineIter c k θ (seq t).1 (seq t).2) := fun t => by
    change D.clientResult s₀ (refineLoop c k θ (t + 1) f₀ π₀) = _
    rw [refineLoop_succ]
    exact D.clientResult_bind (refineLoop c k θ t f₀ π₀) _ s₀
  have hiters := lemma_refine_iters hθ hf_circ hopt_circ seq
    (by rw [hseq0]; exact hopt₀) (by rw [hseq0]; exact hexc₀)
    (by rw [hseq0]; exact hpot_ge) (by rw [hseq0]; exact hpot_def)
    (fun t hpos => by
      have hne : totalExcess k (seq t).1 ≠ 0 := Nat.ne_of_gt hpos
      have heq := hstep_eq t
      simp only [hne, ↓reduceIte] at heq
      obtain ⟨_, hopt_t, hunit_t, hdead_t, hexc_t, hal_t⟩ := hv_all t
      have hit := costHoare_refineIter hθ hkr hkn hunit_t hpos hexc_t hopt_t hdead_t bcpCharge hB
      have hho := ((StateTransitionSpec.hoare_iff_ofFn _ _ _).mp
        ((StateTransitionSpec.costHoare_iff_ofFn _ _ _ _ _).mp hit).1) _ hal_t
      rw [heq]
      exact hho.2.1)
    (fun t hz => by
      have heq := hstep_eq t
      simp only [hz, ↓reduceIte] at heq
      rw [heq]
      exact D.clientResult_pure _ (seq t))
  rw [hT] at hiters
  exact ⟨(hv_all T).1, hiters.1, hiters.2, (hv_all T).2.2.2.2.2⟩

/-! ### Single Scaling Phase and `S`-Scale Cost-Scaling Loop -/

/-- One halving cost-scaling phase from a `2θ`-optimal circulation `(f, π)` to a `θ`-optimal
circulation, keeping the 4 BCP instances empty before and after the phase. -/
noncomputable def scaleStep (c : Fin r × Fin n → ℝ) (k : ℕ) (θ : ℝ)
    (f : IntPseudoflow r n) (π : NetVertex r n → ℝ) :
    (multiBcpSpec (Fin 4) c).Client (IntPseudoflow r n × (NetVertex r n → ℝ)) := do
  tickSteps (r + n)
  let f₁ := scaleInitFlow c θ f π
  let π₁ := recoverDeadPotStrict k θ f₁ (scaleInitPot θ π)
  let _ ← initRefineBcp c k f₁ π₁
  let res ← refineLoop c k θ (46 * Nat.sqrt k + 51) f₁ π₁
  let _ ← clearRefineBcp c
  pure res

/-- Per-scale operation budget for `scaleStep`. -/
@[expose] def scaleStepBudget (B r n k : ℕ) : ℕ :=
  (r + n) + 8 * B * (r + n) +
    (46 * Nat.sqrt k + 51) * (6000 * k * (B + Nat.log 2 (r + n + 2) + 1))

theorem costHoare_scaleStep {c : Fin r × Fin n → ℝ} {k : ℕ} {θ : ℝ}
    (hθ : 0 < θ) (hkr : k ≤ r) (hkn : k ≤ n)
    {f : IntPseudoflow r n} {π : NetVertex r n → ℝ}
    (hf : IsCirculation k f) (hopt : IsThetaOptimal c (2 * θ) f π)
    (bcpCharge : Fin 4 → BcpState r n → BcpOp r n → ℕ) {B : ℕ}
    (hB : ∀ idx s op, bcpCharge idx s op ≤ B) :
    (multiBcpSpec (Fin 4) c).CostHoare (multiBcpCharge bcpCharge)
      (fun s => ∀ idx : Fin 4, (s idx).activeA = ∅ ∧ (s idx).activeB = ∅)
      (scaleStep c k θ f π)
      (fun res s =>
        IsCirculation k res.1 ∧
        IsThetaOptimal c θ res.1 res.2 ∧
        ∀ idx : Fin 4, (s idx).activeA = ∅ ∧ (s idx).activeB = ∅)
      (fun _ => scaleStepBudget B r n k) := by
  unfold scaleStep scaleStepBudget
  set f₁ := scaleInitFlow c θ f π
  set π₁ := recoverDeadPotStrict k θ f₁ (scaleInitPot θ π)
  have hunit₁ : UnitDegreeInv f₁ :=
    unitDegreeInv_scaleInitFlow c θ (unitDegreeInv_of_isCirculation hf) π
  have hexc₁ : totalExcess k f₁ ≤ 3 * k := scaleInit_excess_le c θ hf
  have hopt₁ : IsThetaOptimal c θ f₁ π₁ :=
    recoverDeadPotStrict_thetaOptimal (scaleInit_thetaOptimal (le_of_lt hθ) hopt)
  have hdead₁ : DeadPotStrictInv k θ f₁ π₁ := deadPotStrictInv_recoverDeadPotStrict k θ f₁ _
  have hrec_alive : ∀ v, IsAlive k f₁ v → π₁ v = scaleInitPot θ π v := fun v hv => by
    cases v with
    | source => rfl
    | sink => rfl
    | left a =>
      have hnda : a ∉ deadA k f₁ := fun hm => hv ((mem_deadA_iff k f₁ a).mp hm)
      simp [π₁, recoverDeadPotStrict_left_eq, hnda]
    | right b =>
      have hndb : b ∉ deadB k f₁ := fun hm => hv ((mem_deadB_iff k f₁ b).mp hm)
      simp [π₁, recoverDeadPotStrict_right_eq, hndb]
  have hpot_ge : ∀ v, IsExcess k f₁ v → π v ≤ π₁ v := fun v hv => by
    rw [hrec_alive v (isAlive_of_isExcess hv)]
    exact (scaleInit_pot_bounds (le_of_lt hθ) π v).1
  have hpot_def : ∀ v, IsDeficit k f₁ v → π₁ v ≤ π v + 3 * θ := fun v hv => by
    rw [hrec_alive v (isAlive_of_isDeficit hv)]
    exact (scaleInit_pot_bounds (le_of_lt hθ) π v).2
  set Cref := (46 * Nat.sqrt k + 51) * (6000 * k * (B + Nat.log 2 (r + n + 2) + 1))
  have htick := costHoare_tickSteps (c := c) bcpCharge
    (fun s => ∀ idx : Fin 4, (s idx).activeA = ∅ ∧ (s idx).activeB = ∅) (r + n)
  refine htick.bind (next := fun _ _ => 8 * B * (r + n) + Cref) (fun _ => ?_)
    (fun _ _ _ _ _ => by omega)
  have hinit := costHoare_initRefineBcp (c := c) k f₁ π₁ bcpCharge hB
  refine hinit.bind (next := fun _ _ => Cref + 4 * B * (r + n)) (fun _ => ?_)
    (fun _ _ _ _ _ => by ring_nf; omega)
  have href := costHoare_refineLoop hθ hkr hkn hf hopt hunit₁ hexc₁ hopt₁ hdead₁
    hpot_ge hpot_def bcpCharge hB
  refine href.bind (next := fun _ _ => 4 * B * (r + n)) (fun res => ?_)
    (fun _ _ _ _ _ => by omega)
  let Q := IsCirculation k res.1 ∧ IsThetaOptimal c θ res.1 res.2
  refine (costHoare_and_left (D := multiBcpSpec (Fin 4) c) (Q := Q)
    (budget := fun _ => 4 * B * (r + n)) fun ⟨hcirc, hopt'⟩ => ?_).consequence
    (fun s ⟨h1, h2, hal⟩ => ⟨⟨h1, h2⟩, hal⟩) (fun _ _ h => h.2) (fun _ _ => le_rfl)
  have hclr := (costHoare_clearRefineBcp (c := c) bcpCharge hB).consequence
    (pre' := RefineBcpAligned k res.1 res.2) (fun _ _ => trivial) (fun _ _ h => h)
    (fun _ _ => le_rfl)
  exact hclr.bind (next := fun _ _ => 0)
    (fun _ => StateTransitionSpec.CostHoare.pure res fun _ hemp => ⟨hcirc, hopt', hemp⟩)
    (fun _ _ _ _ _ => by omega)

/-- Cost-scaling loop running `S` halving phases starting from scale `θ`, returning a
`(θ / 2^S)`-optimal integral circulation. -/
noncomputable def scaleLoop (c : Fin r × Fin n → ℝ) (k : ℕ) :
    ℕ → ℝ → IntPseudoflow r n → (NetVertex r n → ℝ) →
    (multiBcpSpec (Fin 4) c).Client (IntPseudoflow r n × (NetVertex r n → ℝ))
  | 0, _, f, π => pure (f, π)
  | S + 1, θ, f, π => do
    let (f₁, π₁) ← scaleStep c k (θ / 2) f π
    scaleLoop c k S (θ / 2) f₁ π₁

theorem costHoare_scaleLoop {c : Fin r × Fin n → ℝ} {k : ℕ}
    (hkr : k ≤ r) (hkn : k ≤ n)
    (bcpCharge : Fin 4 → BcpState r n → BcpOp r n → ℕ) {B : ℕ}
    (hB : ∀ idx s op, bcpCharge idx s op ≤ B) :
    ∀ (S : ℕ) (θ : ℝ) (f : IntPseudoflow r n) (π : NetVertex r n → ℝ),
      0 < θ → IsCirculation k f → IsThetaOptimal c θ f π →
      (multiBcpSpec (Fin 4) c).CostHoare (multiBcpCharge bcpCharge)
        (fun s => ∀ idx : Fin 4, (s idx).activeA = ∅ ∧ (s idx).activeB = ∅)
        (scaleLoop c k S θ f π)
        (fun res s =>
          IsCirculation k res.1 ∧
          IsThetaOptimal c (θ / (2 : ℝ) ^ S) res.1 res.2 ∧
          ∀ idx : Fin 4, (s idx).activeA = ∅ ∧ (s idx).activeB = ∅)
        (fun _ => S * scaleStepBudget B r n k)
  | 0, θ, f, π, _, hf, hopt =>
    (StateTransitionSpec.CostHoare.pure (D := multiBcpSpec (Fin 4) c)
      (charge := multiBcpCharge bcpCharge) (f, π) fun _ hemp =>
      ⟨hf, by simpa using hopt, hemp⟩).consequence
      (fun _ h => h) (fun _ _ h => h) (fun _ _ => by omega)
  | S + 1, θ, f, π, hθ, hf, hopt => by
    unfold scaleLoop
    have hθ2 : 0 < θ / 2 := by positivity
    have hopt2 : IsThetaOptimal c (2 * (θ / 2)) f π := by
      simpa [two_mul, add_halves] using hopt
    have h1 := costHoare_scaleStep hθ2 hkr hkn hf hopt2 bcpCharge hB
    refine h1.bind (next := fun _ _ => S * scaleStepBudget B r n k) (fun p => ?_)
      (fun _ _ _ _ _ => by ring_nf; omega)
    let Q := IsCirculation k p.1 ∧ IsThetaOptimal c (θ / 2) p.1 p.2
    refine (costHoare_and_left (D := multiBcpSpec (Fin 4) c) (Q := Q)
      (budget := fun _ => S * scaleStepBudget B r n k) fun ⟨hf1, hopt1⟩ => ?_).consequence
      (fun s ⟨h1, h2, hemp⟩ => ⟨⟨h1, h2⟩, hemp⟩) (fun _ _ h => h.2) (fun _ _ => le_rfl)
    have h2 := costHoare_scaleLoop hkr hkn bcpCharge hB S (θ / 2) p.1 p.2 hθ2 hf1 hopt1
    refine h2.consequence (fun _ h => h) (fun res s ⟨hf', hopt', hemp⟩ => ?_) (fun _ _ => le_rfl)
    have hdiv : θ / 2 / (2 : ℝ) ^ S = θ / (2 : ℝ) ^ (S + 1) := by
      rw [pow_succ, div_div, mul_comm ((2 : ℝ) ^ S) 2]
    exact ⟨hf', hdiv ▸ hopt', hemp⟩

/-! ### Full `(1 + ε)`-Approximate Planar Partial Matching Client & Theorem 1.2 -/

/-- Number of cost-scaling halving phases for target accuracy `ε > 0` and exponent `q`. -/
@[expose] noncomputable def numScales (q r n : ℕ) (ε : ℝ) : ℕ :=
  Nat.log 2 (6 * (max r n) ^ (q + 1) * Nat.ceil (1 / ε) + 1) + 1

/-- Explicit worst-case operation budget for `costScalingPartialMatching`. -/
@[expose] noncomputable def costScalingBudget (q B r n k : ℕ) (ε : ℝ) : ℕ :=
  (r + n) * (Nat.log 2 (r + n + 2) + 1) +
    (1 + (2 * Nat.log 2 (r + n) + 3) * (r + n)) +
    (r + n) +
    numScales q r n ε * scaleStepBudget B r n k

/-- Full `(1 + ε)`-approximate geometric partial matching client on `multiBcpSpec (Fin 4)`:
computes the MST starting scale via `findScaleIdx` (Lemma 3.4), handles the exact degenerate
cases `k = 0` and `w(e_{i*}) = 0`, and otherwise runs `numScales q r n ε` halving phases of
`scaleLoop` (Lemmas 3.6–3.8) to achieve `(1 + ε)`-optimality (Corollary 3.5). -/
noncomputable def costScalingPartialMatching (p q : ℕ+)
    (ptsA : Fin r → EuclideanSpace ℝ (Fin 2)) (ptsB : Fin n → EuclideanSpace ℝ (Fin 2))
    (k : ℕ) (ε : ℝ) :
    (multiBcpSpec (Fin 4) (fun e : Fin r × Fin n => lpDistPow p q (ptsA e.1) (ptsB e.2))).Client
      (Finset (Fin r × Fin n)) :=
  if hk0 : k = 0 then
    pure ∅
  else if hok : k ≤ r ∧ k ≤ n ∧ 0 < ε then by
    classical
    have : Nonempty (Fin r ⊕ Fin n) := ⟨.inl ⟨0, by omega⟩⟩
    let w := mstEdgeWeight p q ptsA ptsB
    let c : Fin r × Fin n → ℝ := fun e => lpDistPow p q (ptsA e.1) (ptsB e.2)
    let ex := exists_mst_sorted_edges w
    let edges := Classical.choose (Classical.choose_spec ex)
    let es := edges.map fun pair => s(pair.1, pair.2)
    let scanRes := findScaleIdx k edges
    let iStar := scanRes.1
    exact do
      tickSteps ((r + n) * (Nat.log 2 (r + n + 2) + 1))
      tickSteps scanRes.2
      tickSteps (r + n)
      if hi : 1 ≤ iStar ∧ iStar ≤ es.length then
        let eStar := es[iStar - 1]'(by omega)
        let wStar := w eStar
        if hexM : ∃ M : Finset (Fin r × Fin n),
            IsPartialMatching k M ∧ ∀ e ∈ M, c e ≤ (k : ℝ) ^ (q : ℕ) * wStar then
          let M₀ := Classical.choose hexM
          if hw0 : wStar ≤ 0 then
            pure M₀
          else
            let θ₀ := ((max r n : ℕ) : ℝ) ^ (q : ℕ) * wStar
            let S := numScales q r n ε
            let (fS, _) ← scaleLoop c k S θ₀ (flowOfMatching M₀) (fun _ => 0)
            pure (matchingOfFlow fS)
        else pure ∅
      else pure ∅
  else pure ∅

private theorem isThetaOptimal_mono {c : Fin r × Fin n → ℝ} {θ₁ θ₂ : ℝ}
    {f : IntPseudoflow r n} {π : NetVertex r n → ℝ}
    (hle : θ₁ ≤ θ₂) (hopt : IsThetaOptimal c θ₁ f π) :
    IsThetaOptimal c θ₂ f π := fun e he => by
  have := hopt e he; linarith

/-- End-to-end correctness and explicit budget bound for `costScalingPartialMatching`. -/
theorem costHoare_costScalingPartialMatching (p q : ℕ+)
    (ptsA : Fin r → EuclideanSpace ℝ (Fin 2)) (ptsB : Fin n → EuclideanSpace ℝ (Fin 2))
    {k : ℕ} (hkr : k ≤ r) (hkn : k ≤ n) {ε : ℝ} (hε : 0 < ε)
    (bcpCharge : Fin 4 → BcpState r n → BcpOp r n → ℕ) {B : ℕ}
    (hB : ∀ idx s op, bcpCharge idx s op ≤ B) :
    let c : Fin r × Fin n → ℝ := fun e => lpDistPow p q (ptsA e.1) (ptsB e.2)
    (multiBcpSpec (Fin 4) c).CostHoare (multiBcpCharge bcpCharge)
      (fun s => ∀ idx : Fin 4, (s idx).activeA = ∅ ∧ (s idx).activeB = ∅)
      (costScalingPartialMatching p q ptsA ptsB k ε)
      (fun M _ => IsApproxMinCostPartialMatching c k ε M)
      (fun _ => costScalingBudget q B r n k ε) := by
  dsimp only
  set c : Fin r × Fin n → ℝ := fun e => lpDistPow p q (ptsA e.1) (ptsB e.2)
  unfold costScalingPartialMatching
  by_cases hk0 : k = 0
  · subst hk0
    simp only [↓reduceDIte]
    refine (StateTransitionSpec.CostHoare.pure (∅ : Finset (Fin r × Fin n))
        fun _ _ => ?_).consequence
      (fun _ h => h) (fun _ _ h => h) (fun _ _ => Nat.zero_le _)
    refine ⟨⟨⟨fun _ h => absurd h (Finset.notMem_empty _),
        fun _ _ _ h => absurd h (Finset.notMem_empty _),
        fun _ _ _ h => absurd h (Finset.notMem_empty _)⟩, Finset.card_empty⟩, fun M' hM' => ?_⟩
    have hM'0 : M' = ∅ := Finset.card_eq_zero.mp hM'.2
    subst hM'0
    simp [matchingCost]
  · have hok : k ≤ r ∧ k ≤ n ∧ 0 < ε := ⟨hkr, hkn, hε⟩
    rw [dite_eq_right_of_eq_false (eq_false hk0), dite_eq_left_of_eq_true (eq_true hok)]
    have : Nonempty (Fin r ⊕ Fin n) := ⟨.inl ⟨0, by omega⟩⟩
    set w := mstEdgeWeight p q ptsA ptsB
    set ex := exists_mst_sorted_edges w
    set T := Classical.choose ex
    set edges := Classical.choose (Classical.choose_spec ex)
    have hMST_spec := Classical.choose_spec (Classical.choose_spec ex)
    obtain ⟨hMST, hes_mem, hes_sorted, hlen_edges⟩ := hMST_spec
    set es := edges.map fun pair => s(pair.1, pair.2)
    set scanRes := findScaleIdx k edges
    set iStar := scanRes.1
    obtain ⟨hi_le_edges, hscan_steps, hno_lt, hhas_of⟩ := lemma_starting_scale_findIdx k edges
    have hcard_V : Fintype.card (Fin r ⊕ Fin n) = r + n := by simp
    have hlen_sum : edges.length + 1 = r + n := hlen_edges.trans hcard_V
    have hlen_le : edges.length ≤ r + n := by omega
    have hes_len : es.length = edges.length := List.length_map _
    -- Show `prefixForest es edges.length = T` and hence admits a size-`k` intra-cluster matching
    have hpref_full : prefixForest es edges.length = T := by
      ext u v
      simp only [prefixForest_eq_fromEdgeSet, SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq]
      rw [← hes_len, List.take_length]
      constructor
      · rintro ⟨hm, _⟩
        have hmem : s(u, v) ∈ T.edgeSet := (hes_mem _).mp hm
        exact hmem
      · intro hadj
        exact ⟨(hes_mem _).mpr hadj, hadj.ne⟩
    have hex_full : ∃ M : Finset (Fin r × Fin n),
        IsPartialMatching k M ∧ IsIntraCluster (prefixForest es edges.length) M := by
      let M : Finset (Fin r × Fin n) :=
        Finset.univ.image fun i : Fin k => (i.castLE hkr, i.castLE hkn)
      refine ⟨M, ⟨⟨fun _ _ => rfl, ?_, ?_⟩, ?_⟩, fun e _ => ?_⟩
      · intro a b₁ b₂ h1 h2
        obtain ⟨i₁, _, he1⟩ := Finset.mem_image.mp h1
        obtain ⟨i₂, _, he2⟩ := Finset.mem_image.mp h2
        have ha1 : i₁.1 = a.1 := by simpa using congrArg (fun x : Fin r × Fin n => x.1.1) he1
        have ha2 : i₂.1 = a.1 := by simpa using congrArg (fun x : Fin r × Fin n => x.1.1) he2
        have hiEq : i₁ = i₂ := Fin.ext (ha1.trans ha2.symm)
        subst hiEq
        exact congrArg Prod.snd (he1.symm.trans he2)
      · intro a₁ a₂ b h1 h2
        obtain ⟨i₁, _, he1⟩ := Finset.mem_image.mp h1
        obtain ⟨i₂, _, he2⟩ := Finset.mem_image.mp h2
        have hb1 : i₁.1 = b.1 := by simpa using congrArg (fun x : Fin r × Fin n => x.2.1) he1
        have hb2 : i₂.1 = b.1 := by simpa using congrArg (fun x : Fin r × Fin n => x.2.1) he2
        have hiEq : i₁ = i₂ := Fin.ext (hb1.trans hb2.symm)
        subst hiEq
        exact congrArg Prod.fst (he1.symm.trans he2)
      · rw [Finset.card_image_of_injective]
        · simp
        · intro i₁ i₂ hEq
          exact Fin.ext (by simpa using congrArg (fun x : Fin r × Fin n => x.1.1) hEq)
      · rw [hpref_full]
        exact hMST.1.2.connected (.inl e.1) (.inr e.2)
    have hhas_iStar : ∃ M : Finset (Fin r × Fin n),
        IsPartialMatching k M ∧ IsIntraCluster (prefixForest es iStar) M :=
      hhas_of hex_full
    have hi_pos : 1 ≤ iStar := by
      by_contra hlt
      have hi0 : iStar = 0 := by omega
      obtain ⟨M, hM, hintra⟩ := hhas_iStar
      have hcardM : M.card = k := hM.2
      have hneM : M.Nonempty := Finset.card_pos.mp (by omega : 0 < M.card)
      obtain ⟨⟨a, b⟩, hab⟩ := hneM
      have hreach := hintra (a, b) hab
      rw [hi0] at hreach
      obtain ⟨walk⟩ := hreach
      cases walk with
      | @cons _ _ _ hadj _ =>
        simp [prefixForest_eq_fromEdgeSet] at hadj
    have hi_le_es : iStar ≤ es.length := by rw [hes_len]; exact hi_le_edges
    have hi : 1 ≤ iStar ∧ iStar ≤ es.length := ⟨hi_pos, hi_le_es⟩
    have hmin : ¬∃ M : Finset (Fin r × Fin n),
        IsPartialMatching k M ∧ IsIntraCluster (prefixForest es (iStar - 1)) M :=
      hno_lt (iStar - 1) (Nat.sub_lt (Nat.succ_le_iff.mp hi_pos) Nat.one_pos)
    have hscan_le : scanRes.2 ≤ 1 + (2 * Nat.log 2 (r + n) + 3) * (r + n) :=
      hscan_steps.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hlen_le) 1)
    have ht1 := costHoare_tickSteps (c := c) bcpCharge
      (fun s => ∀ idx : Fin 4, (s idx).activeA = ∅ ∧ (s idx).activeB = ∅)
      ((r + n) * (Nat.log 2 (r + n + 2) + 1))
    refine ht1.bind (next := fun _ _ =>
        (1 + (2 * Nat.log 2 (r + n) + 3) * (r + n)) + (r + n) +
        numScales q r n ε * scaleStepBudget B r n k)
      (fun _ => ?_) (fun _ _ _ _ _ => by unfold costScalingBudget; omega)
    have ht2 := costHoare_tickSteps (c := c) bcpCharge
      (fun s => ∀ idx : Fin 4, (s idx).activeA = ∅ ∧ (s idx).activeB = ∅) scanRes.2
    refine ht2.bind (next := fun _ _ =>
        (r + n) + numScales q r n ε * scaleStepBudget B r n k)
      (fun _ => ?_) (fun _ _ _ _ _ => by omega)
    have ht3 := costHoare_tickSteps (c := c) bcpCharge
      (fun s => ∀ idx : Fin 4, (s idx).activeA = ∅ ∧ (s idx).activeB = ∅) (r + n)
    refine ht3.bind (next := fun _ _ => numScales q r n ε * scaleStepBudget B r n k)
      (fun _ => ?_) (fun _ _ _ _ _ => by omega)
    rw [dite_eq_left_of_eq_true (eq_true hi)]
    set eStar := es[iStar - 1]'(by omega)
    set wStar := w eStar
    have hbounds := lemma_starting_scale_bounds p q ptsA ptsB hMST hes_mem hes_sorted
      hi_pos hi_le_es hmin hhas_iStar
    have hexM : ∃ M : Finset (Fin r × Fin n),
        IsPartialMatching k M ∧ ∀ e ∈ M, c e ≤ (k : ℝ) ^ (q : ℕ) * wStar := by
      obtain ⟨M, hM, hce, _⟩ := hbounds.2
      exact ⟨M, hM, hce⟩
    rw [dite_eq_left_of_eq_true (eq_true hexM)]
    set M₀ := Classical.choose hexM
    obtain ⟨hM₀, hM₀_ce⟩ := Classical.choose_spec hexM
    have hw_nn : 0 ≤ wStar := mstEdgeWeight_nonneg p q ptsA ptsB eStar
    by_cases hw0 : wStar ≤ 0
    · rw [dite_eq_left_of_eq_true (eq_true hw0)]
      refine (StateTransitionSpec.CostHoare.pure M₀ fun _ _ => ?_).consequence
        (fun _ h => h) (fun _ _ h => h) (fun _ _ => Nat.zero_le _)
      have hw_eq0 : wStar = 0 := le_antisymm hw0 hw_nn
      have hcost0 : matchingCost c M₀ = 0 := by
        unfold matchingCost
        refine Finset.sum_eq_zero fun e he => le_antisymm ?_ (lpDistPow_nonneg p q _ _)
        have := hM₀_ce e he
        rw [hw_eq0, mul_zero] at this
        exact this
      refine ⟨hM₀, fun M' _ => ?_⟩
      rw [hcost0]
      have hnn : 0 ≤ matchingCost c M' :=
        Finset.sum_nonneg fun e _ => lpDistPow_nonneg p q _ _
      positivity
    · rw [dite_eq_right_of_eq_false (eq_false hw0)]
      have hw_pos : 0 < wStar := lt_of_not_ge hw0
      set θ₀ := ((max r n : ℕ) : ℝ) ^ (q : ℕ) * wStar
      set S := numScales q r n ε
      have hmax_pos : (0 : ℝ) < ((max r n : ℕ) : ℝ) := by
        have : 1 ≤ max r n := by omega
        exact_mod_cast this
      have hθ₀_pos : 0 < θ₀ := by positivity
      have hf₀_circ : IsCirculation k (flowOfMatching M₀) := isCirculation_flowOfMatching hM₀
      have hf₀_opt : IsThetaOptimal c θ₀ (flowOfMatching M₀) (fun _ => 0) := by
        have hθ_ge : (k : ℝ) ^ (q : ℕ) * wStar ≤ θ₀ := by
          refine mul_le_mul_of_nonneg_right ?_ hw_nn
          refine pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ (q : ℕ)
          exact_mod_cast le_trans hkr (le_max_left r n)
        intro ⟨arc, fwd⟩ hres
        cases fwd
        · rw [ResArc.inResidual_mk_false] at hres
          rw [ResArc.reducedCost_mk_false]
          cases arc with
          | srcToLeft _ => simp only [NetArc.reducedCost_srcToLeft]; linarith
          | rightToSink _ => simp only [NetArc.reducedCost_rightToSink]; linarith
          | bip a b =>
            have hab : (a, b) ∈ M₀ := by
              rw [← matchingOfFlow_flowOfMatching M₀, mem_matchingOfFlow]
              exact hres
            simp only [NetArc.reducedCost_bip]
            linarith [hM₀_ce (a, b) hab, hθ_ge]
        · rw [ResArc.reducedCost_mk_true]
          cases arc with
          | srcToLeft _ => simp only [NetArc.reducedCost_srcToLeft]; linarith
          | rightToSink _ => simp only [NetArc.reducedCost_rightToSink]; linarith
          | bip a b =>
            simp only [NetArc.reducedCost_bip]
            linarith [lpDistPow_nonneg p q (ptsA a) (ptsB b)]
      have hloop := costHoare_scaleLoop hkr hkn bcpCharge hB S θ₀ (flowOfMatching M₀)
        (fun _ => 0) hθ₀_pos hf₀_circ hf₀_opt
      refine hloop.bind (next := fun _ _ => 0)
        (fun pS => StateTransitionSpec.CostHoare.pure (matchingOfFlow pS.1)
          fun _ ⟨hfS, hoptS, _⟩ => ?_) (fun _ _ _ _ _ => by dsimp only [S]; omega)
      -- Show `θ₀ / 2 ^ S ≤ (ε / (6 * k)) * wStar` and invoke Corollary 3.5!
      have hpow_gt : (6 * (max r n) ^ ((q : ℕ) + 1) * Nat.ceil (1 / ε) + 1 : ℕ) < 2 ^ S :=
        Nat.lt_pow_succ_log_self (by norm_num) _
      have hpow_gt_R : ((6 * k * (max r n) ^ (q : ℕ) : ℕ) : ℝ) * (1 / ε) ≤ (2 : ℝ) ^ S := by
        have hk_le_max : k ≤ max r n := le_trans hkr (le_max_left r n)
        have hnat1 : 6 * k * (max r n) ^ (q : ℕ) ≤ 6 * (max r n) ^ ((q : ℕ) + 1) := by
          calc 6 * k * (max r n) ^ (q : ℕ)
            _ ≤ 6 * max r n * (max r n) ^ (q : ℕ) := by gcongr
            _ = 6 * (max r n) ^ ((q : ℕ) + 1) := by rw [pow_succ]; ring
        have hnat2 : 6 * k * (max r n) ^ (q : ℕ) * Nat.ceil (1 / ε) ≤ 2 ^ S := by
          calc 6 * k * (max r n) ^ (q : ℕ) * Nat.ceil (1 / ε)
            _ ≤ 6 * (max r n) ^ ((q : ℕ) + 1) * Nat.ceil (1 / ε) :=
                Nat.mul_le_mul_right _ hnat1
            _ ≤ 2 ^ S := by omega
        have hceil : 1 / ε ≤ (Nat.ceil (1 / ε) : ℝ) := Nat.le_ceil (1 / ε)
        have hR : ((6 * k * (max r n) ^ (q : ℕ) : ℕ) : ℝ) * (Nat.ceil (1 / ε) : ℝ) ≤
            (2 : ℝ) ^ S := by exact_mod_cast hnat2
        exact le_trans (mul_le_mul_of_nonneg_left hceil (Nat.cast_nonneg _)) hR
      have hθ_le : θ₀ / (2 : ℝ) ^ S ≤ (ε / (6 * (k : ℝ))) * wStar := by
        have h2S_pos : (0 : ℝ) < (2 : ℝ) ^ S := by positivity
        have hk_pos_R : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
        rw [div_le_iff₀ h2S_pos]
        have hkey : ((max r n : ℕ) : ℝ) ^ (q : ℕ) ≤ (ε / (6 * (k : ℝ))) * (2 : ℝ) ^ S := by
          have h1 : (6 * (k : ℝ) * ((max r n : ℕ) : ℝ) ^ (q : ℕ)) / ε ≤ (2 : ℝ) ^ S := by
            have hcast : ((6 * k * (max r n) ^ (q : ℕ) : ℕ) : ℝ) * (1 / ε) =
                (6 * (k : ℝ) * ((max r n : ℕ) : ℝ) ^ (q : ℕ)) / ε := by
              push_cast; ring
            rwa [hcast] at hpow_gt_R
          have h2 : 6 * (k : ℝ) * ((max r n : ℕ) : ℝ) ^ (q : ℕ) ≤ (2 : ℝ) ^ S * ε :=
            (div_le_iff₀ hε).mp h1
          rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : (0 : ℝ) < 6 * (k : ℝ))]
          linarith
        calc θ₀
          _ = ((max r n : ℕ) : ℝ) ^ (q : ℕ) * wStar := rfl
          _ ≤ ((ε / (6 * (k : ℝ))) * (2 : ℝ) ^ S) * wStar :=
              mul_le_mul_of_nonneg_right hkey hw_nn
          _ = (ε / (6 * (k : ℝ))) * wStar * (2 : ℝ) ^ S := by ring
      have hopt_lo : IsThetaOptimal c ((ε / (6 * (k : ℝ))) * wStar) pS.1 pS.2 :=
        isThetaOptimal_mono hθ_le hoptS
      refine ⟨isPartialMatching_matchingOfFlow hfS, fun M' hM' => ?_⟩
      have hcor := corollary_goldberg_approx p q ptsA ptsB hMST hes_mem hes_sorted
        (by omega : 1 ≤ k) hi_pos hi_le_es hmin hhas_iStar hε hfS
        (isCirculation_flowOfMatching hM') hopt_lo
      rw [← flowCost_eq_matchingCost c pS.1, ← flowCost_flowOfMatching c M']
      exact hcor

/-! ### Budget Monotonicity and **Theorem 1.2** (`theorem_gmcm`, `main.tex:371-377`) -/

private theorem scaleStepBudget_mono {B B' r r' n n' k k' : ℕ}
    (hB : B ≤ B') (hr : r ≤ r') (hn : n ≤ n') (hk : k ≤ k') :
    scaleStepBudget B r n k ≤ scaleStepBudget B' r' n' k' := by
  unfold scaleStepBudget
  have hsq : Nat.sqrt k ≤ Nat.sqrt k' := Nat.sqrt_le_sqrt hk
  have hlog : Nat.log 2 (r + n + 2) ≤ Nat.log 2 (r' + n' + 2) := Nat.log_mono_right (by omega)
  gcongr

private theorem numScales_mono {q r r' n n' : ℕ} {ε ε' : ℝ}
    (hr : r ≤ r') (hn : n ≤ n') (hε' : 0 < ε') (hε : ε' ≤ ε) :
    numScales q r n ε ≤ numScales q r' n' ε' := by
  unfold numScales
  have hmax : max r n ≤ max r' n' := max_le_max hr hn
  have hdiv : 1 / ε ≤ 1 / ε' := one_div_le_one_div_of_le hε' hε
  have hceil : Nat.ceil (1 / ε) ≤ Nat.ceil (1 / ε') := Nat.ceil_mono hdiv
  have hpow : (max r n) ^ (q + 1) ≤ (max r' n') ^ (q + 1) := Nat.pow_le_pow_left hmax (q + 1)
  have hmul : 6 * (max r n) ^ (q + 1) * Nat.ceil (1 / ε) + 1 ≤
      6 * (max r' n') ^ (q + 1) * Nat.ceil (1 / ε') + 1 := by gcongr
  exact Nat.add_le_add_right (Nat.log_mono_right hmul) 1

private theorem costScalingBudget_mono {q B B' r r' n n' k k' : ℕ} {ε ε' : ℝ}
    (hB : B ≤ B') (hr : r ≤ r') (hn : n ≤ n') (hk : k ≤ k') (hε' : 0 < ε') (hε : ε' ≤ ε) :
    costScalingBudget q B r n k ε ≤ costScalingBudget q B' r' n' k' ε' := by
  unfold costScalingBudget
  have h1 : Nat.log 2 (r + n + 2) ≤ Nat.log 2 (r' + n' + 2) := Nat.log_mono_right (by omega)
  have h2 : Nat.log 2 (r + n) ≤ Nat.log 2 (r' + n') := Nat.log_mono_right (by omega)
  have h3 := numScales_mono (q := q) hr hn hε' hε
  have h4 := scaleStepBudget_mono hB hr hn hk
  gcongr

private theorem nat_log2_mul_le (a b : ℕ) :
    Nat.log 2 (a * b) ≤ Nat.log 2 a + Nat.log 2 b + 1 := by
  by_cases ha : a = 0
  · subst ha; simp
  · by_cases hb : b = 0
    · subst hb; simp
    · refine Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (by positivity) ?_)
      have h1 : a < 2 ^ (Nat.log 2 a + 1) := Nat.lt_pow_succ_log_self (by norm_num) a
      have h2 : b < 2 ^ (Nat.log 2 b + 1) := Nat.lt_pow_succ_log_self (by norm_num) b
      calc a * b
        _ < 2 ^ (Nat.log 2 a + 1) * 2 ^ (Nat.log 2 b + 1) := Nat.mul_lt_mul'' h1 h2
        _ = 2 ^ (Nat.log 2 a + Nat.log 2 b + 1 + 1) := by rw [← pow_add]; congr 1; omega

private theorem nat_log2_pow_le (a m : ℕ) :
    Nat.log 2 (a ^ m) ≤ m * (Nat.log 2 a + 1) := by
  by_cases ha : a = 0
  · subst ha
    cases m with
    | zero => simp
    | succ m' => simp
  · by_cases hm : m = 0
    · subst hm; simp
    · refine Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow (by positivity) ?_)
      have h1 : a < 2 ^ (Nat.log 2 a + 1) := Nat.lt_pow_succ_log_self (by norm_num) a
      calc a ^ m
        _ < (2 ^ (Nat.log 2 a + 1)) ^ m := Nat.pow_lt_pow_left h1 hm
        _ = 2 ^ (m * (Nat.log 2 a + 1)) := by rw [← pow_mul, mul_comm]
        _ ≤ 2 ^ (m * (Nat.log 2 a + 1) + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)

private theorem costScalingBudget_isBigO (q : ℕ+) (C d : ℕ) :
    (fun x : ℕ × ℕ × ℝ =>
      (costScalingBudget q (C * (Nat.log 2 x.1 + 1) ^ d) x.1 x.1 x.2.1 x.2.2 : ℝ))
      =O[Filter.comap (fun x : ℕ × ℕ × ℝ => min (x.1 : ℝ) (1 / x.2.2)) Filter.atTop]
      (fun x : ℕ × ℕ × ℝ =>
        (((x.1 + x.2.1 * Nat.sqrt x.2.1) * (Nat.log 2 x.1) ^ (d + 2) : ℕ) : ℝ) *
          Real.log (1 / x.2.2)) := by
  let polylog (n : ℕ) : ℕ := C * (Nat.log 2 n + 1) ^ d
  let Kscale : ℕ := 16 * C * 2 ^ d + 600000 * (C * 2 ^ d + 5) + 20
  let Ktot : ℝ := ((Kscale * (2 * (q : ℕ) + 12) + 32 : ℕ) : ℝ) / Real.log 2
  refine Asymptotics.IsBigO.of_bound Ktot (Filter.eventually_comap.mpr ?_)
  filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with m hm ⟨n, k, ε⟩ hEq
  have hmin : (2 : ℝ) ≤ min (n : ℝ) (1 / ε) := hEq ▸ hm
  have hnR : (2 : ℝ) ≤ (n : ℝ) := le_trans hmin (min_le_left _ _)
  have hinvR : (2 : ℝ) ≤ 1 / ε := le_trans hmin (min_le_right _ _)
  have hn : 2 ≤ n := by exact_mod_cast hnR
  have hL : 1 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) (by simpa using hn)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_ge : Real.log 2 ≤ Real.log (1 / ε) := Real.log_le_log (by norm_num) hinvR
  have hlog_pos : 0 < Real.log (1 / ε) := lt_of_lt_of_le hlog2_pos hlog_ge
  have hpow_le : (Nat.log 2 n + 1) ^ d ≤ 2 ^ d * (Nat.log 2 n) ^ d := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left (by omega) d
  have hpl_le : polylog n ≤ C * 2 ^ d * (Nat.log 2 n) ^ d := by
    dsimp only [polylog]
    calc C * (Nat.log 2 n + 1) ^ d
      _ ≤ C * (2 ^ d * (Nat.log 2 n) ^ d) := Nat.mul_le_mul_left C hpow_le
      _ = C * 2 ^ d * (Nat.log 2 n) ^ d := by ring
  have hLpow_pos : 1 ≤ (Nat.log 2 n) ^ d := Nat.one_le_pow d _ hL
  have hL2_le : Nat.log 2 (n + n + 2) + 1 ≤ 5 * Nat.log 2 n := by
    have h4n : n + n + 2 ≤ 4 * n := by omega
    have h1 : Nat.log 2 (n + n + 2) ≤ Nat.log 2 (4 * n) := Nat.log_mono_right h4n
    have h2 : Nat.log 2 (4 * n) ≤ Nat.log 2 4 + Nat.log 2 n + 1 := nat_log2_mul_le 4 n
    have h4 : Nat.log 2 4 = 2 := by decide
    omega
  have h2n_le : Nat.log 2 (n + n) ≤ 3 * Nat.log 2 n := by
    have h1 : n + n = 2 * n := by ring
    rw [h1]
    have h2 := nat_log2_mul_le 2 n
    have h2l : Nat.log 2 2 = 1 := by decide
    omega
  have hstep_le : scaleStepBudget (polylog n) n n k ≤
      Kscale * ((n + k * Nat.sqrt k) * (Nat.log 2 n) ^ (d + 1)) := by
    unfold scaleStepBudget
    have hterm1 : (n + n) + 8 * polylog n * (n + n) ≤
        (16 * C * 2 ^ d + 2) * (n * (Nat.log 2 n) ^ (d + 1)) := by
      have hLd1 : 1 ≤ (Nat.log 2 n) ^ (d + 1) := Nat.one_le_pow (d + 1) _ hL
      have hLd_le : (Nat.log 2 n) ^ d ≤ (Nat.log 2 n) ^ (d + 1) :=
        Nat.pow_le_pow_right hL (by omega)
      have hA : n + n ≤ 2 * (n * (Nat.log 2 n) ^ (d + 1)) := by nlinarith
      have hB : 8 * polylog n * (n + n) ≤
          (16 * C * 2 ^ d) * (n * (Nat.log 2 n) ^ (d + 1)) := by
        have : 8 * polylog n * (n + n) = 16 * polylog n * n := by ring
        rw [this]
        calc 16 * polylog n * n
          _ ≤ 16 * (C * 2 ^ d * (Nat.log 2 n) ^ d) * n := by gcongr
          _ ≤ 16 * (C * 2 ^ d * (Nat.log 2 n) ^ (d + 1)) * n := by gcongr
          _ = (16 * C * 2 ^ d) * (n * (Nat.log 2 n) ^ (d + 1)) := by ring
      have hsum : (16 * C * 2 ^ d + 2) * (n * (Nat.log 2 n) ^ (d + 1)) =
          2 * (n * (Nat.log 2 n) ^ (d + 1)) +
            (16 * C * 2 ^ d) * (n * (Nat.log 2 n) ^ (d + 1)) := by ring
      omega
    have hterm2 : (46 * Nat.sqrt k + 51) * (6000 * k * (polylog n + Nat.log 2 (n + n + 2) + 1)) ≤
        (600000 * (C * 2 ^ d + 5)) * (k * Nat.sqrt k * (Nat.log 2 n) ^ (d + 1)) := by
      by_cases hk0 : k = 0
      · subst hk0; simp
      · have hsq_pos : 1 ≤ Nat.sqrt k := Nat.le_sqrt.mpr (by omega)
        have h46 : 46 * Nat.sqrt k + 51 ≤ 100 * Nat.sqrt k := by omega
        have hBL : polylog n + (Nat.log 2 (n + n + 2) + 1) ≤
            (C * 2 ^ d + 5) * (Nat.log 2 n) ^ (d + 1) := by
          have hLd_le : (Nat.log 2 n) ^ d ≤ (Nat.log 2 n) ^ (d + 1) :=
            Nat.pow_le_pow_right hL (by omega)
          have hL1_le : Nat.log 2 n ≤ (Nat.log 2 n) ^ (d + 1) := by
            rw [pow_succ]; exact Nat.le_mul_of_pos_left _ hLpow_pos
          nlinarith [hpl_le, hL2_le]
        have hassoc : polylog n + Nat.log 2 (n + n + 2) + 1 =
            polylog n + (Nat.log 2 (n + n + 2) + 1) := by omega
        rw [hassoc]
        calc (46 * Nat.sqrt k + 51) * (6000 * k * (polylog n + (Nat.log 2 (n + n + 2) + 1)))
          _ ≤ (100 * Nat.sqrt k) * (6000 * k * ((C * 2 ^ d + 5) * (Nat.log 2 n) ^ (d + 1))) := by
              gcongr
          _ = (600000 * (C * 2 ^ d + 5)) * (k * Nat.sqrt k * (Nat.log 2 n) ^ (d + 1)) := by ring
    have hK1 : 16 * C * 2 ^ d + 2 ≤ Kscale := by dsimp only [Kscale]; omega
    have hK2 : 600000 * (C * 2 ^ d + 5) ≤ Kscale := by dsimp only [Kscale]; omega
    calc (n + n) + 8 * polylog n * (n + n) +
          (46 * Nat.sqrt k + 51) * (6000 * k * (polylog n + Nat.log 2 (n + n + 2) + 1))
      _ ≤ (16 * C * 2 ^ d + 2) * (n * (Nat.log 2 n) ^ (d + 1)) +
            (600000 * (C * 2 ^ d + 5)) * (k * Nat.sqrt k * (Nat.log 2 n) ^ (d + 1)) :=
          add_le_add hterm1 hterm2
      _ ≤ Kscale * (n * (Nat.log 2 n) ^ (d + 1)) +
            Kscale * (k * Nat.sqrt k * (Nat.log 2 n) ^ (d + 1)) := by gcongr
      _ = Kscale * ((n + k * Nat.sqrt k) * (Nat.log 2 n) ^ (d + 1)) := by ring
  have hS_le : (numScales q n n ε : ℝ) ≤
      (((2 * (q : ℕ) + 12 : ℕ) : ℝ) / Real.log 2) * (Nat.log 2 n : ℝ) * Real.log (1 / ε) := by
    set mc := Nat.ceil (1 / ε)
    have hmc_ge2 : 2 ≤ mc := by exact_mod_cast (le_trans hinvR (Nat.le_ceil (1 / ε)))
    have hinner : 6 * (max n n) ^ ((q : ℕ) + 1) * mc + 1 ≤ 8 * n ^ ((q : ℕ) + 1) * mc := by
      rw [max_self]
      have hpow_pos : 1 ≤ n ^ ((q : ℕ) + 1) := Nat.one_le_pow _ _ (by omega)
      nlinarith
    have hS_nat : numScales q n n ε ≤
        (2 * (q : ℕ) + 9) * Nat.log 2 n + Nat.log 2 mc := by
      unfold numScales
      change Nat.log 2 (6 * (max n n) ^ ((q : ℕ) + 1) * mc + 1) + 1 ≤ _
      have h1 : Nat.log 2 (6 * (max n n) ^ ((q : ℕ) + 1) * mc + 1) ≤
          Nat.log 2 (8 * n ^ ((q : ℕ) + 1) * mc) := Nat.log_mono_right hinner
      have h2 := nat_log2_mul_le (8 * n ^ ((q : ℕ) + 1)) mc
      have h3 := nat_log2_mul_le 8 (n ^ ((q : ℕ) + 1))
      have h4 := nat_log2_pow_le n ((q : ℕ) + 1)
      have h8 : Nat.log 2 8 = 3 := by decide
      have h5 : ((q : ℕ) + 1) * (Nat.log 2 n + 1) ≤ (2 * (q : ℕ) + 2) * Nat.log 2 n := by
        nlinarith
      have h6 : (2 * (q : ℕ) + 2) * Nat.log 2 n + 6 ≤ (2 * (q : ℕ) + 9) * Nat.log 2 n := by
        nlinarith
      omega
    have hlogm : ((Nat.log 2 mc : ℕ) : ℝ) ≤ 2 * (Real.log (1 / ε) / Real.log 2) := by
      have hmc_pos : (0 : ℝ) < (mc : ℝ) := by exact_mod_cast (by omega : 0 < mc)
      have hpow_le_m : ((2 : ℝ) ^ Nat.log 2 mc) ≤ (mc : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega : mc ≠ 0)
      have hlm1 : ((Nat.log 2 mc : ℕ) : ℝ) * Real.log 2 ≤ Real.log (mc : ℝ) := by
        rw [← Real.log_pow]
        exact Real.log_le_log (by positivity) hpow_le_m
      have hmc_lt : (mc : ℝ) ≤ 2 * (1 / ε) := by
        have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ 1 / ε)
        linarith
      have hlm2 : Real.log (mc : ℝ) ≤ Real.log 2 + Real.log (1 / ε) := by
        calc Real.log (mc : ℝ)
          _ ≤ Real.log (2 * (1 / ε)) := Real.log_le_log hmc_pos hmc_lt
          _ = Real.log 2 + Real.log (1 / ε) := Real.log_mul (by norm_num) (by linarith)
      rw [mul_div_assoc', le_div_iff₀ hlog2_pos]
      linarith
    have hS_R : (numScales q n n ε : ℝ) ≤
        ((2 * (q : ℕ) + 9 : ℕ) : ℝ) * (Nat.log 2 n : ℝ) +
          2 * (Real.log (1 / ε) / Real.log 2) := by
      have hcast : (numScales q n n ε : ℝ) ≤
          ((2 * (q : ℕ) + 9 : ℕ) : ℝ) * (Nat.log 2 n : ℝ) + ((Nat.log 2 mc : ℕ) : ℝ) := by
        exact_mod_cast hS_nat
      linarith
    have hLR : (1 : ℝ) ≤ (Nat.log 2 n : ℝ) := by exact_mod_cast hL
    have hdiv1 : (1 : ℝ) ≤ Real.log (1 / ε) / Real.log 2 := (one_le_div hlog2_pos).mpr hlog_ge
    have hdiv2 : ((2 * (q : ℕ) + 9 : ℕ) : ℝ) * (Nat.log 2 n : ℝ) ≤
        ((2 * (q : ℕ) + 9 : ℕ) : ℝ) * (Nat.log 2 n : ℝ) * (Real.log (1 / ε) / Real.log 2) := by
      simpa [mul_one] using
        mul_le_mul_of_nonneg_left hdiv1 (by positivity : (0 : ℝ) ≤
          ((2 * (q : ℕ) + 9 : ℕ) : ℝ) * (Nat.log 2 n : ℝ))
    have hdiv3 : 2 * (Real.log (1 / ε) / Real.log 2) ≤
        3 * (Nat.log 2 n : ℝ) * (Real.log (1 / ε) / Real.log 2) := by
      nlinarith
    calc (numScales q n n ε : ℝ)
      _ ≤ ((2 * (q : ℕ) + 9 : ℕ) : ℝ) * (Nat.log 2 n : ℝ) * (Real.log (1 / ε) / Real.log 2) +
            3 * (Nat.log 2 n : ℝ) * (Real.log (1 / ε) / Real.log 2) := by linarith
      _ = (((2 * (q : ℕ) + 12 : ℕ) : ℝ) / Real.log 2) * (Nat.log 2 n : ℝ) *
            Real.log (1 / ε) := by push_cast; ring
  have hpre_le : (n + n) * (Nat.log 2 (n + n + 2) + 1) +
      (1 + (2 * Nat.log 2 (n + n) + 3) * (n + n)) + (n + n) ≤
      32 * ((n + k * Nat.sqrt k) * (Nat.log 2 n) ^ (d + 2)) := by
    have hLd2 : Nat.log 2 n ≤ (Nat.log 2 n) ^ (d + 2) := by
      have hpos : 1 ≤ (Nat.log 2 n) ^ (d + 1) := Nat.one_le_pow (d + 1) _ hL
      rw [pow_succ]; exact Nat.le_mul_of_pos_left _ hpos
    have h1 : (n + n) * (Nat.log 2 (n + n + 2) + 1) ≤ 10 * (n * Nat.log 2 n) := by
      nlinarith [hL2_le]
    have h2 : 1 + (2 * Nat.log 2 (n + n) + 3) * (n + n) ≤ 20 * (n * Nat.log 2 n) := by
      have h2a : (2 * Nat.log 2 (n + n) + 3) * (n + n) ≤ (6 * Nat.log 2 n + 3) * (n + n) :=
        Nat.mul_le_mul_right (n + n) (by omega)
      nlinarith [hL, hn]
    have h3 : n + n ≤ 2 * (n * Nat.log 2 n) := by nlinarith [hL]
    have h4 : n * Nat.log 2 n ≤ (n + k * Nat.sqrt k) * (Nat.log 2 n) ^ (d + 2) :=
      Nat.mul_le_mul (Nat.le_add_right _ _) hLd2
    omega
  have hRHS_nn : 0 ≤ (((n + k * Nat.sqrt k) * (Nat.log 2 n) ^ (d + 2) : ℕ) : ℝ) *
      Real.log (1 / ε) := by positivity
  rw [Real.norm_natCast, Real.norm_of_nonneg hRHS_nn]
  set P := ((n + k * Nat.sqrt k) * (Nat.log 2 n) ^ (d + 2) : ℕ)
  have hpre_R : (((n + n) * (Nat.log 2 (n + n + 2) + 1) +
      (1 + (2 * Nat.log 2 (n + n) + 3) * (n + n)) + (n + n) : ℕ) : ℝ) ≤
      (32 / Real.log 2) * ((P : ℝ) * Real.log (1 / ε)) := by
    have h1 : (((n + n) * (Nat.log 2 (n + n + 2) + 1) +
        (1 + (2 * Nat.log 2 (n + n) + 3) * (n + n)) + (n + n) : ℕ) : ℝ) ≤
        32 * (P : ℝ) := by exact_mod_cast hpre_le
    have hdiv1 : (1 : ℝ) ≤ Real.log (1 / ε) / Real.log 2 := (one_le_div hlog2_pos).mpr hlog_ge
    have h2 : 32 * (P : ℝ) ≤ 32 * (P : ℝ) * (Real.log (1 / ε) / Real.log 2) := by
      simpa [mul_one] using
        mul_le_mul_of_nonneg_left hdiv1 (by positivity : (0 : ℝ) ≤ 32 * (P : ℝ))
    have heq : 32 * (P : ℝ) * (Real.log (1 / ε) / Real.log 2) =
        (32 / Real.log 2) * ((P : ℝ) * Real.log (1 / ε)) := by ring
    exact h1.trans (heq ▸ h2)
  have hmain_R : ((numScales q n n ε * scaleStepBudget (polylog n) n n k : ℕ) : ℝ) ≤
      (((Kscale * (2 * (q : ℕ) + 12) : ℕ) : ℝ) / Real.log 2) * ((P : ℝ) * Real.log (1 / ε)) := by
    rw [Nat.cast_mul]
    have hstep_R : (scaleStepBudget (polylog n) n n k : ℝ) ≤
        (Kscale : ℝ) * (((n + k * Nat.sqrt k) * (Nat.log 2 n) ^ (d + 1) : ℕ) : ℝ) := by
      exact_mod_cast hstep_le
    have hprod : (numScales q n n ε : ℝ) * (scaleStepBudget (polylog n) n n k : ℝ) ≤
        ((((2 * (q : ℕ) + 12 : ℕ) : ℝ) / Real.log 2) * (Nat.log 2 n : ℝ) * Real.log (1 / ε)) *
          ((Kscale : ℝ) * (((n + k * Nat.sqrt k) * (Nat.log 2 n) ^ (d + 1) : ℕ) : ℝ)) :=
      mul_le_mul hS_le hstep_R (Nat.cast_nonneg _) (by positivity)
    have hPeq : ((P : ℝ)) = (((n + k * Nat.sqrt k) * (Nat.log 2 n) ^ (d + 1) : ℕ) : ℝ) *
        (Nat.log 2 n : ℝ) := by
      simp only [P, pow_succ]; push_cast; ring
    have heq : ((((2 * (q : ℕ) + 12 : ℕ) : ℝ) / Real.log 2) * (Nat.log 2 n : ℝ) *
          Real.log (1 / ε)) *
          ((Kscale : ℝ) * (((n + k * Nat.sqrt k) * (Nat.log 2 n) ^ (d + 1) : ℕ) : ℝ)) =
        (((Kscale * (2 * (q : ℕ) + 12) : ℕ) : ℝ) / Real.log 2) *
          ((P : ℝ) * Real.log (1 / ε)) := by
      rw [hPeq]; push_cast; ring
    exact heq ▸ hprod
  have hsplit : (costScalingBudget q (polylog n) n n k ε : ℝ) =
      (((n + n) * (Nat.log 2 (n + n + 2) + 1) +
        (1 + (2 * Nat.log 2 (n + n) + 3) * (n + n)) + (n + n) : ℕ) : ℝ) +
      ((numScales q n n ε * scaleStepBudget (polylog n) n n k : ℕ) : ℝ) := by
    unfold costScalingBudget; push_cast; ring
  have hKeq : Ktot * ((P : ℝ) * Real.log (1 / ε)) =
      (32 / Real.log 2) * ((P : ℝ) * Real.log (1 / ε)) +
      (((Kscale * (2 * (q : ℕ) + 12) : ℕ) : ℝ) / Real.log 2) *
        ((P : ℝ) * Real.log (1 / ε)) := by
    dsimp only [Ktot]; push_cast; ring
  change (costScalingBudget q (polylog n) n n k ε : ℝ) ≤ Ktot * ((P : ℝ) * Real.log (1 / ε))
  rw [hsplit, hKeq]
  exact add_le_add hpre_R hmain_R

/-- **Theorem 1.2** (`theorem:gmcm`, `main.tex:371-377`):
Given two planar point sets `A` and `B` each of size at most `n`, an integer `k ≤ min |A| |B|`,
and `ε > 0`, for any dynamic BCP data structure with `O((log n)^d)` per-operation time (such as
Kaplan et al. [KMRSS17]), `costScalingPartialMatching` computes a `(1 + ε)`-approximate
minimum-cost size-`k` matching between `A` and `B` under `c(a, b) = ‖a - b‖_p^q` in
`O((n + k √k) (log n)^(d + 2) log(1 / ε))` time. -/
theorem theorem_gmcm (p q : ℕ+) (C d : ℕ) :
    ∃ f : ℕ × ℕ × ℝ → ℕ,
      (∀ n₁ n₂ k₁ k₂ ε₁ ε₂, n₁ ≤ n₂ → k₁ ≤ k₂ → 0 < ε₂ → ε₂ ≤ ε₁ →
        f (n₁, k₁, ε₁) ≤ f (n₂, k₂, ε₂)) ∧
      (fun x : ℕ × ℕ × ℝ => (f x : ℝ))
        =O[Filter.comap (fun x : ℕ × ℕ × ℝ => min (x.1 : ℝ) (1 / x.2.2)) Filter.atTop]
        (fun x : ℕ × ℕ × ℝ =>
          (((x.1 + x.2.1 * Nat.sqrt x.2.1) * (Nat.log 2 x.1) ^ (d + 2) : ℕ) : ℝ) *
            Real.log (1 / x.2.2)) ∧
      ∀ (n k : ℕ) (ε : ℝ) (A B : Finset (EuclideanSpace ℝ (Fin 2))),
        0 < ε → A.card ≤ n → B.card ≤ n → k ≤ A.card → k ≤ B.card →
        let eA := A.equivFin.symm
        let eB := B.equivFin.symm
        let c : Fin A.card × Fin B.card → ℝ := fun e => lpDistPow p q (eA e.1).1 (eB e.2).1
        ∀ bcpCharge : Fin 4 → BcpState A.card B.card → BcpOp A.card B.card → ℕ,
          (∀ idx s op, bcpCharge idx s op ≤ C * (Nat.log 2 n + 1) ^ d) →
          (multiBcpSpec (Fin 4) c).CostHoare (multiBcpCharge bcpCharge)
            (· = fun _ => BcpState.empty A.card B.card)
            (do
              let M ← costScalingPartialMatching p q (fun i => (eA i).1) (fun j => (eB j).1) k ε
              pure (mapMatching eA eB M))
            (fun M _ => IsApproxMinCostPartialMatching (planarCost p q A B) k ε M)
            (fun _ => f (n, k, ε)) := by
  let polylog (n : ℕ) : ℕ := C * (Nat.log 2 n + 1) ^ d
  refine ⟨fun x => costScalingBudget q (polylog x.1) x.1 x.1 x.2.1 x.2.2, ?_,
    costScalingBudget_isBigO q C d, ?_⟩
  · intro n₁ n₂ k₁ k₂ ε₁ ε₂ hn hk hε₂ hε
    have hpl : polylog n₁ ≤ polylog n₂ :=
      Nat.mul_le_mul_left C (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.log_mono_right hn) 1) d)
    exact costScalingBudget_mono hpl hn hn hk hε₂ hε
  · intro n k ε A B hε hAn hBn hkA hkB eA eB c bcpCharge hcharge
    have hch := costHoare_costScalingPartialMatching p q (fun i => (eA i).1) (fun j => (eB j).1)
      hkA hkB hε bcpCharge hcharge
    have hch_empty : (multiBcpSpec (Fin 4) c).CostHoare (multiBcpCharge bcpCharge)
        (· = fun _ => BcpState.empty A.card B.card)
        (costScalingPartialMatching p q (fun i => (eA i).1) (fun j => (eB j).1) k ε)
        (fun M _ => IsApproxMinCostPartialMatching c k ε M)
        (fun _ => costScalingBudget q (polylog n) A.card B.card k ε) :=
      hch.consequence (fun s hs _ => by
          rw [hs]
          exact ⟨BcpState.empty_activeA _ _, BcpState.empty_activeB _ _⟩)
        (fun _ _ h => h) (fun _ _ => le_rfl)
    have hbind := hch_empty.bind
      (post := fun M' _ => IsApproxMinCostPartialMatching (planarCost p q A B) k ε M')
      (fun M => StateTransitionSpec.CostHoare.pure (mapMatching eA eB M)
        (post := fun M' _ => IsApproxMinCostPartialMatching (planarCost p q A B) k ε M')
        fun _ hM =>
          isApproxMinCostPartialMatching_mapMatching (c' := planarCost p q A B) eA eB hM)
      (fun _ _ _ _ _ => le_rfl)
    exact hbind.consequence (fun _ h => h) (fun _ _ h => h) fun _ _ =>
      costScalingBudget_mono le_rfl hAn hBn le_rfl hε le_rfl

end

end Papers.arxiv_1903_09358
