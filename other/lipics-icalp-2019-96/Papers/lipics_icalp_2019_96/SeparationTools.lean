module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Watson, "Amplification with One NP
   Oracle Query", lipics-icalp-2019-96, DOI: https://doi.org/10.4230/LIPIcs.ICALP.2019.96.
   Original paper copyright (c) the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.lipics_icalp_2019_96.Defs

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset

/-!
# Shared Decision-Tree Lower-Bound and Counting Tools

Shared combinatorial and DNF-oracle decision-tree infrastructure for the separations in Theorems
1(iii), 1(iv), 2(iii), and 3 of Watson (ICALP 2019).

## Main definitions

* `Papers.«lipics-icalp-2019-96».allZeroLeaf`, `allZeroPath`: the leaf and queried variable set
  reached along the all-`false` path of a `DecisionTree`.
* `Papers.«lipics-icalp-2019-96».termVars`: variables occurring in a DNF term.
* `Papers.«lipics-icalp-2019-96».thresholdDNF`, `andDNF`: threshold-weight DNFs and DNF
  conjunctions.

## Main results

* `Papers.«lipics-icalp-2019-96».card_not_injective_le`, `card_hits_finset_le`,
  `card_monotone_fail_le`: finite double-counting bounds for independent coordinate tuples.
* `Papers.«lipics-icalp-2019-96».monotone_segment_bound_even`, `monotone_two_ladder_bound`:
  alternating-parity segment-counting bounds for monotone `q`-bit profiles.
* `Papers.«lipics-icalp-2019-96».exists_large_two_pow_gt_poly`, `exists_large_two_pow_gt_deg`:
  pure natural-number exponential-vs-polynomial growth helpers.
-/

namespace Papers.lipics_icalp_2019_96

open Cslib Cslib.Logic.PL
open scoped BigOperators

public section

/-! ### All-Zero Decision-Tree Path and DNF Monotonicity -/

/-- The leaf reached by following the `false` branch from the root of a `DecisionTree`. -/
def allZeroLeaf {ι β : Type*} : DecisionTree ι β → β
  | .leaf b => b
  | .node _ t₀ _ => allZeroLeaf t₀

/-- The set of variables queried along the all-`false` path of a `DecisionTree`. -/
def allZeroPath {ι β : Type*} [DecidableEq ι] : DecisionTree ι β → Finset ι
  | .leaf _ => ∅
  | .node i t₀ _ => insert i (allZeroPath t₀)

/-- The all-zero path queries at most `t.depth` variables. -/
theorem card_allZeroPath_le {ι β : Type*} [DecidableEq ι] (t : DecisionTree ι β) :
    (allZeroPath t).card ≤ t.depth := by
  induction t with
  | leaf _ => simp [allZeroPath]
  | node i t₀ _ ih₀ _ =>
    simp only [allZeroPath, DecisionTree.depth_node]
    exact (Finset.card_insert_le i (allZeroPath t₀)).trans
      (Nat.succ_le_succ (ih₀.trans (le_max_left _ _)))

/-- If `x` assigns `false` to every variable on `allZeroPath t`, then `t.eval x = allZeroLeaf t`. -/
theorem eval_eq_allZeroLeaf_of_false {ι β : Type*} [DecidableEq ι] (t : DecisionTree ι β)
    {x : ι → Bool} (hx : ∀ i ∈ allZeroPath t, x i = false) :
    t.eval x = allZeroLeaf t := by
  induction t with
  | leaf _ => rfl
  | node i t₀ _ ih₀ _ =>
    simp only [DecisionTree.eval_node, allZeroLeaf]
    have hi : x i = false := hx i (by simp [allZeroPath])
    rw [hi]
    exact ih₀ fun j hj => hx j (by simp [allZeroPath, hj])

/-- Variables mentioned by a DNF term (list of literals `ι × Bool`). -/
def termVars {ι : Type*} [DecidableEq ι] (term : Term ι) : Finset ι :=
  (term.map Prod.fst).toFinset

/-- A term mentions at most `term.length` variables. -/
theorem card_termVars_le {ι : Type*} [DecidableEq ι] (term : Term ι) :
    (termVars term).card ≤ term.length := by
  simpa [termVars] using List.toFinset_card_le (term.map Prod.fst)

/-- Modifying an assignment outside `termVars term` preserves term evaluation. -/
theorem term_eval_congr_of_termVars {ι : Type*} [DecidableEq ι] (term : Term ι)
    {x y : ι → Bool} (h : ∀ i ∈ termVars term, x i = y i) :
    term.eval x = term.eval y := by
  rw [Bool.eq_iff_iff, Term.eval_eq_true_iff, Term.eval_eq_true_iff]
  refine forall₂_congr fun lit hlit => ?_
  have hv : x lit.1 = y lit.1 :=
    h lit.1 (by simp only [termVars, List.mem_toFinset, List.mem_map]; exact ⟨lit, hlit, rfl⟩)
  rw [hv]

/-- If a DNF term accepts `x`, and `y` agrees with `x` on `termVars term`, then `φ.eval y = true`.
-/
theorem dnf_eval_eq_true_of_mem_term {ι : Type*} [DecidableEq ι] {φ : DNF ι}
    {term : Term ι} (hterm : term ∈ φ) {x y : ι → Bool}
    (hx : term.eval x = true)
    (hagree : ∀ i ∈ termVars term, x i = y i) :
    φ.eval y = true := by
  rw [DNF.eval_eq_true_iff]
  refine ⟨term, hterm, ?_⟩
  rw [← term_eval_congr_of_termVars term hagree]
  exact hx

/-- `allZeroLeaf t` has width at most `npOracleDTreeMaxWidth t`. -/
theorem allZeroLeaf_maxWidth_le {ι β : Type*} {q : ℕ} (t : NPOracleDTree ι q β) :
    (allZeroLeaf t).maxWidth ≤ npOracleDTreeMaxWidth t := by
  induction t with
  | leaf _ => exact le_rfl
  | node _ t₀ _ ih₀ _ => exact ih₀.trans (le_max_left _ _)

/-! ### Independent Coordinate-Tuple Counting Bounds -/

/-- The number of non-injective functions `Fin L → Fin m` is at most `L * L * m ^ (L - 1)`. -/
theorem card_not_injective_le (L m : ℕ) :
    (Finset.univ.filter fun π : Fin L → Fin m => ¬ Function.Injective π).card ≤
      L * L * m ^ (L - 1) := by
  by_cases hL : L = 0
  · subst hL
    have : (Finset.univ.filter fun π : Fin 0 → Fin m => ¬ Function.Injective π) = ∅ := by
      ext π
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        not_not]
      intro a; exact a.elim0
    rw [this]; simp
  · have hsub : (Finset.univ.filter fun π : Fin L → Fin m => ¬ Function.Injective π) ⊆
        (Finset.univ : Finset (Fin L × Fin L)).biUnion fun p =>
          if p.1 = p.2 then ∅
          else Finset.univ.filter fun π : Fin L → Fin m => π p.1 = π p.2 := by
      intro π hπ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.Injective, not_forall] at hπ
      obtain ⟨i, j, hij, hne⟩ := hπ
      refine Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_univ _, ?_⟩
      simp [hne, hij]
    calc (Finset.univ.filter fun π : Fin L → Fin m => ¬ Function.Injective π).card
        ≤ ∑ p : Fin L × Fin L,
            (if p.1 = p.2 then (∅ : Finset (Fin L → Fin m))
             else Finset.univ.filter fun π : Fin L → Fin m => π p.1 = π p.2).card :=
          (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      _ ≤ ∑ _ : Fin L × Fin L, m ^ (L - 1) := by
          refine Finset.sum_le_sum fun p _ => ?_
          split_ifs with hpeq
          · simp
          · let e : {π : Fin L → Fin m // π p.1 = π p.2} ≃
                ({k : Fin L // k ≠ p.1} → Fin m) :=
              { toFun := fun π k => π.1 k.1
                invFun := fun f =>
                  ⟨fun k => if hk : k = p.1 then f ⟨p.2, Ne.symm hpeq⟩ else f ⟨k, hk⟩, by simp⟩
                left_inv := fun ⟨π, hπ⟩ => by
                  apply Subtype.ext; funext k
                  dsimp only
                  split_ifs with hk
                  · subst hk; exact hπ.symm
                  · rfl
                right_inv := fun f => by
                  funext ⟨k, hk⟩
                  simp [hk] }
            rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin]
            have hcard : Fintype.card {k : Fin L // k ≠ p.1} = L - 1 := by
              rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
            rw [hcard]
      _ = L * L * m ^ (L - 1) := by
          simp [Fintype.card_prod, Fintype.card_fin]

/-- The number of tuples `π : Fin L → Fin m` hitting a set `S : Finset (Fin m)` at some coordinate
is at most `L * S.card * m ^ (L - 1)`. -/
theorem card_hits_finset_le (L m : ℕ) (S : Finset (Fin m)) :
    (Finset.univ.filter fun π : Fin L → Fin m => ∃ r : Fin L, π r ∈ S).card ≤
      L * S.card * m ^ (L - 1) := by
  by_cases hL : L = 0
  · subst hL
    have : (Finset.univ.filter fun π : Fin 0 → Fin m => ∃ r : Fin 0, π r ∈ S) = ∅ := by
      ext π; simp
    rw [this]; simp
  · have hsub : (Finset.univ.filter fun π : Fin L → Fin m => ∃ r : Fin L, π r ∈ S) ⊆
        (Finset.univ : Finset (Fin L)).biUnion fun r =>
          Finset.univ.filter fun π : Fin L → Fin m => π r ∈ S := by
      intro π hπ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ
      obtain ⟨r, hr⟩ := hπ
      exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, by simp [hr]⟩
    calc (Finset.univ.filter fun π : Fin L → Fin m => ∃ r : Fin L, π r ∈ S).card
        ≤ ∑ r : Fin L, (Finset.univ.filter fun π : Fin L → Fin m => π r ∈ S).card :=
          (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      _ = ∑ _ : Fin L, S.card * m ^ (L - 1) := by
          refine Finset.sum_congr rfl fun r _ => ?_
          let e : {π : Fin L → Fin m // π r ∈ S} ≃
              ({v : Fin m // v ∈ S} × ({k : Fin L // k ≠ r} → Fin m)) :=
            { toFun := fun π => (⟨π.1 r, π.2⟩, fun k => π.1 k.1)
              invFun := fun p =>
                ⟨fun k => if hk : k = r then p.1.1 else p.2 ⟨k, hk⟩, by simp [p.1.2]⟩
              left_inv := fun ⟨π, _⟩ => by
                apply Subtype.ext; funext k; dsimp only
                split_ifs with hk
                · subst hk; rfl
                · rfl
              right_inv := fun ⟨⟨v, hv⟩, f⟩ => by
                apply Prod.ext
                · apply Subtype.ext; simp
                · funext ⟨k, hk⟩; simp [hk] }
          rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_prod, Fintype.card_fun,
            Fintype.card_fin, Fintype.card_coe]
          have hcard : Fintype.card {k : Fin L // k ≠ r} = L - 1 := by
            rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
          rw [hcard]
      _ = L * S.card * m ^ (L - 1) := by
          simp [Finset.sum_const, Fintype.card_fin, mul_assoc]

/-- Fiber-counting monotonicity bound: if `α₀ π` does not depend on coordinate `r₀`, and for
injective `π` the assignment `α₁ π` agrees with `α₀ π` everywhere except possibly at `embed (π r₀)`
(where `embed : Fin m → ι` is injective), then at most `dnfWidth φ * m ^ (L - 1)` injective tuples
`π : Fin L → Fin m` satisfy `φ.eval (α₀ π) = true ∧ φ.eval (α₁ π) = false`. -/
theorem card_monotone_fail_le {ι : Type*} (L m : ℕ) (r₀ : Fin L)
    (embed : Fin m → ι) (hembed : Function.Injective embed)
    (α₀ α₁ : (Fin L → Fin m) → (ι → Bool))
    (hindep : ∀ π π' : Fin L → Fin m, (∀ k ≠ r₀, π k = π' k) → α₀ π = α₀ π')
    (hstep : ∀ π : Fin L → Fin m, Function.Injective π →
      ∀ i : ι, i ≠ embed (π r₀) → α₀ π i = α₁ π i)
    (φ : DNF ι) :
    (Finset.univ.filter fun π : Fin L → Fin m =>
      Function.Injective π ∧ φ.eval (α₀ π) = true ∧ φ.eval (α₁ π) = false).card ≤
      dnfWidth φ * m ^ (L - 1) := by
  classical
  let Rest := {k : Fin L // k ≠ r₀} → Fin m
  let mkTuple (f : Rest) (v : Fin m) : Fin L → Fin m :=
    fun k => if hk : k = r₀ then v else f ⟨k, hk⟩
  let e : (Fin L → Fin m) ≃ Rest × Fin m :=
    { toFun := fun π => (fun k => π k.1, π r₀)
      invFun := fun p => mkTuple p.1 p.2
      left_inv := fun π => by
        funext k; dsimp only [mkTuple]
        split_ifs with hk
        · subst hk; rfl
        · rfl
      right_inv := fun ⟨f, v⟩ => by
        apply Prod.ext
        · funext ⟨k, hk⟩; simp [mkTuple, hk]
        · simp [mkTuple] }
  have hbij : (Finset.univ.filter fun π : Fin L → Fin m =>
      Function.Injective π ∧ φ.eval (α₀ π) = true ∧ φ.eval (α₁ π) = false).card =
      ∑ f : Rest, (Finset.univ.filter fun v : Fin m =>
        Function.Injective (mkTuple f v) ∧ φ.eval (α₀ (mkTuple f v)) = true ∧
          φ.eval (α₁ (mkTuple f v)) = false).card := by
    have hprod : (Finset.univ.filter fun p : Rest × Fin m =>
        Function.Injective (mkTuple p.1 p.2) ∧ φ.eval (α₀ (mkTuple p.1 p.2)) = true ∧
          φ.eval (α₁ (mkTuple p.1 p.2)) = false).card =
        ∑ f : Rest, (Finset.univ.filter fun v : Fin m =>
          Function.Injective (mkTuple f v) ∧ φ.eval (α₀ (mkTuple f v)) = true ∧
            φ.eval (α₁ (mkTuple f v)) = false).card := by
      rw [Finset.card_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [Finset.card_filter]
    rw [← hprod, ← Fintype.card_subtype, ← Fintype.card_subtype]
    exact Fintype.card_congr
      { toFun := fun ⟨π, hπ⟩ => ⟨e π, by
          have hmeq : mkTuple (e π).1 (e π).2 = π := e.left_inv π
          simpa only [hmeq] using hπ⟩
        invFun := fun ⟨p, hp⟩ => ⟨e.symm p, hp⟩
        left_inv := fun ⟨π, _⟩ => Subtype.ext (e.left_inv π)
        right_inv := fun ⟨p, _⟩ => Subtype.ext (e.right_inv p) }
  rw [hbij]
  calc ∑ f : Rest, (Finset.univ.filter fun v : Fin m =>
          Function.Injective (mkTuple f v) ∧ φ.eval (α₀ (mkTuple f v)) = true ∧
            φ.eval (α₁ (mkTuple f v)) = false).card
      ≤ ∑ _ : Rest, dnfWidth φ := by
        refine Finset.sum_le_sum fun f _ => ?_
        by_cases hne : ∃ v : Fin m,
            Function.Injective (mkTuple f v) ∧ φ.eval (α₀ (mkTuple f v)) = true ∧
              φ.eval (α₁ (mkTuple f v)) = false
        · obtain ⟨v₀, _, hφ0, _⟩ := hne
          obtain ⟨term, hterm, hterm0⟩ := (DNF.eval_eq_true_iff (α₀ (mkTuple f v₀)) φ).mp hφ0
          have hsub : (Finset.univ.filter fun v : Fin m =>
              Function.Injective (mkTuple f v) ∧ φ.eval (α₀ (mkTuple f v)) = true ∧
                φ.eval (α₁ (mkTuple f v)) = false) ⊆
              Finset.univ.filter fun v : Fin m => embed v ∈ termVars term := by
            intro v hv
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
            by_contra hnot
            have hα0_eq : α₀ (mkTuple f v) = α₀ (mkTuple f v₀) :=
              hindep _ _ fun k hk => by simp [mkTuple, hk]
            have htrue : φ.eval (α₁ (mkTuple f v)) = true :=
              dnf_eval_eq_true_of_mem_term hterm (hα0_eq ▸ hterm0) fun i hi => by
                have hine : i ≠ embed (mkTuple f v r₀) := by
                  simp only [mkTuple, ↓reduceDIte]
                  intro heq; exact hnot (heq ▸ hi)
                exact hstep (mkTuple f v) hv.1 i hine
            rw [hv.2.2] at htrue; cases htrue
          have hcard_pre : (Finset.univ.filter fun v : Fin m => embed v ∈ termVars term).card ≤
              (termVars term).card := by
            calc (Finset.univ.filter fun v : Fin m => embed v ∈ termVars term).card
                = ((Finset.univ.filter fun v : Fin m =>
                    embed v ∈ termVars term).image embed).card :=
                  (Finset.card_image_of_injective _ hembed).symm
              _ ≤ (termVars term).card := Finset.card_le_card fun i hi => by
                  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hi
                  exact (Finset.mem_filter.mp hv).2
          exact (Finset.card_le_card hsub).trans
            (hcard_pre.trans ((card_termVars_le term).trans (length_le_dnfWidth hterm)))
        · have hemp : (Finset.univ.filter fun v : Fin m =>
              Function.Injective (mkTuple f v) ∧ φ.eval (α₀ (mkTuple f v)) = true ∧
                φ.eval (α₁ (mkTuple f v)) = false) = ∅ := by
            ext v
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
            intro hv; exact hne ⟨v, hv⟩
          rw [hemp]; simp
    _ = dnfWidth φ * m ^ (L - 1) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
        have hcard : Fintype.card {k : Fin L // k ≠ r₀} = L - 1 := by
          rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
        rw [hcard, smul_eq_mul, mul_comm]

/-! ### Alternating-Parity Segment Counting for Monotone `q`-Bit Profiles -/

/-- Exact alternating-parity count on an interval `[a, b)` for `p ∈ {0, 1}`: at most
`⌊(b - a)/2⌋ + ((b - a) % 2)`. -/
theorem two_mul_card_alt_Ico_le (a b : ℕ) {p : ℕ} (hp : p = 0 ∨ p = 1) (target : Bool) :
    2 * ((Finset.Ico a b).filter fun r => decide (r % 2 = p) = target).card ≤
      (b - a) + (b - a) % 2 := by
  have haux : ∀ d : ℕ,
      2 * ((Finset.Ico a (a + d)).filter fun r => decide (r % 2 = p) = target).card ≤
        d + d % 2 := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      rcases d with _ | _ | d
      · simp
      · simp only [zero_add]
        have h1 : (Finset.Ico a (a + 1)).filter (fun r => decide (r % 2 = p) = target) ⊆
            {a} := fun r hr => by
          have := (Finset.mem_filter.mp hr).1
          simp only [Finset.mem_Ico, Finset.mem_singleton] at this ⊢
          omega
        have hc := (Finset.card_le_card h1).trans (by simp : ({a} : Finset ℕ).card ≤ 1)
        omega
      · have hsplit : Finset.Ico a (a + (d + 2)) =
            Finset.Ico a (a + d) ∪ {a + d, a + d + 1} := by
          ext r
          simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
          omega
        have hdisj : Disjoint (Finset.Ico a (a + d)) {a + d, a + d + 1} := by
          rw [Finset.disjoint_left]
          intro r hr1 hr2
          simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton] at hr1 hr2
          omega
        rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint
          (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
        have hpair : (({a + d, a + d + 1} : Finset ℕ).filter
            fun r => decide (r % 2 = p) = target).card ≤ 1 := by
          by_cases h0 : decide ((a + d) % 2 = p) = target
          · by_cases h1 : decide ((a + d + 1) % 2 = p) = target
            · exfalso
              have hne : ((a + d) % 2 = p) ↔ ¬((a + d + 1) % 2 = p) := by
                rcases hp with rfl | rfl <;> omega
              cases target <;> simp_all
            · have hsub : (({a + d, a + d + 1} : Finset ℕ).filter
                  fun r => decide (r % 2 = p) = target) ⊆ {a + d} := by
                intro r hr
                simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hr ⊢
                rcases hr.1 with rfl | rfl
                · rfl
                · exact absurd hr.2 h1
              exact (Finset.card_le_card hsub).trans (by simp)
          · have hsub : (({a + d, a + d + 1} : Finset ℕ).filter
                fun r => decide (r % 2 = p) = target) ⊆ {a + d + 1} := by
              intro r hr
              simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hr ⊢
              rcases hr.1 with rfl | rfl
              · exact absurd hr.2 h0
              · rfl
            exact (Finset.card_le_card hsub).trans (by simp)
        have hih := ih d (by omega)
        have hmod : (d + 2) % 2 = d % 2 := by omega
        omega
  by_cases hle : b ≤ a
  · have : Finset.Ico a b = ∅ := Finset.Ico_eq_empty_of_le hle
    rw [this]; simp
  · obtain ⟨d, rfl⟩ : ∃ d, b = a + d := ⟨b - a, by omega⟩
    rw [Nat.add_sub_cancel_left]
    exact haux d

/-- Initial-interval `[0, b)` alternating-parity pairing bound across opposite parities (`r % 2 = 1`
vs `r % 2 = 0`) for the same constant output bit `target`. -/
theorem two_mul_card_alt_init_add_le (b₁ b₂ : ℕ) (target : Bool) :
    2 * (((Finset.Ico 0 b₁).filter fun r => decide (r % 2 = 1) = target).card +
      ((Finset.Ico 0 b₂).filter fun r => decide (r % 2 = 0) = target).card) ≤
      b₁ + b₂ + 1 := by
  have hzero : ∀ (n : ℕ), 2 * ((Finset.Ico 0 n).filter fun r => r % 2 = 1).card ≤ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hsp : Finset.Ico 0 (n + 1) = insert n (Finset.Ico 0 n) := by
        ext r; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hni : n ∉ Finset.Ico 0 n := by simp
      rw [hsp, Finset.filter_insert]
      by_cases hn : n % 2 = 1
      · simp only [hn, ↓reduceIte,
          Finset.card_insert_of_notMem (fun h => hni (Finset.mem_filter.mp h).1)]
        have hprev : 2 * ((Finset.Ico 0 n).filter fun r => r % 2 = 1).card ≤ n - 1 := by
          rcases n with _ | n
          · omega
          · have hsp2 : Finset.Ico 0 (n + 1) = insert n (Finset.Ico 0 n) := by
              ext r; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
            have hn2 : ¬ (n % 2 = 1) := by omega
            rw [hsp2, Finset.filter_insert, ite_eq_right_iff.mpr (fun h => absurd h hn2)]
            have hle1 := two_mul_card_alt_Ico_le 0 n (Or.inr rfl) true
            have heq : ((Finset.Ico 0 n).filter fun r => decide (r % 2 = 1) = true) =
                ((Finset.Ico 0 n).filter fun r => r % 2 = 1) := by ext r; simp
            rw [← heq]
            have hmod : n % 2 = 0 := by omega
            omega
        omega
      · simp only [hn, ↓reduceIte]; omega
  cases target
  · have h1 := two_mul_card_alt_Ico_le 0 b₁ (Or.inr rfl) false
    have h2 : ((Finset.Ico 0 b₂).filter fun r => decide (r % 2 = 0) = false) =
        ((Finset.Ico 0 b₂).filter fun r => r % 2 = 1) := by
      ext r; simp only [Finset.mem_filter, decide_eq_false_iff_not]
      exact ⟨fun h => ⟨h.1, by omega⟩, fun h => ⟨h.1, by omega⟩⟩
    rw [h2]
    have hb2 := hzero b₂
    omega
  · have h1 : ((Finset.Ico 0 b₁).filter fun r => decide (r % 2 = 1) = true) =
        ((Finset.Ico 0 b₁).filter fun r => r % 2 = 1) := by
      ext r; simp
    have h2 := two_mul_card_alt_Ico_le 0 b₂ (Or.inl rfl) true
    rw [h1]
    have hb1 := hzero b₁
    omega

/-- Terminal-interval `[a, k)` alternating-parity pairing bound across opposite parities
(`r % 2 = 1` vs `r % 2 = 0`) for the same constant output bit `target`. -/
theorem two_mul_card_alt_term_add_le (a₁ a₂ k : ℕ) (ha₁ : a₁ ≤ k) (ha₂ : a₂ ≤ k)
    (target : Bool) :
    2 * (((Finset.Ico a₁ k).filter fun r => decide (r % 2 = 1) = target).card +
      ((Finset.Ico a₂ k).filter fun r => decide (r % 2 = 0) = target).card) ≤
      (k - a₁) + (k - a₂) + 1 := by
  have hrev : ∀ (a : ℕ) (ha : a ≤ k) (p : ℕ), p = 0 ∨ p = 1 →
      ((Finset.Ico a k).filter fun r => decide (r % 2 = p) = target).card =
        ((Finset.Ico 0 (k - a)).filter fun r =>
          decide (r % 2 = (if k % 2 = 0 then 1 - p else p)) = target).card := by
    intro a ha p hp
    refine Finset.card_bij (fun r _ => k - 1 - r) (fun r hr => ?_) (fun r₁ hr₁ r₂ hr₂ h => ?_)
      (fun u hu => ⟨k - 1 - u, ?_, by
        have := (Finset.mem_filter.mp hu).1; simp only [Finset.mem_Ico] at this; omega⟩)
    · simp only [Finset.mem_filter, Finset.mem_Ico] at hr ⊢
      refine ⟨by omega, ?_⟩
      have heq : ((k - 1 - r) % 2 = if k % 2 = 0 then 1 - p else p) ↔ (r % 2 = p) := by
        rcases hp with rfl | rfl <;> split_ifs <;> omega
      rw [decide_eq_decide.mpr heq]; exact hr.2
    · simp only [Finset.mem_filter, Finset.mem_Ico] at hr₁ hr₂; omega
    · simp only [Finset.mem_filter, Finset.mem_Ico] at hu ⊢
      refine ⟨by omega, ?_⟩
      have heq : ((k - 1 - u) % 2 = p) ↔ (u % 2 = if k % 2 = 0 then 1 - p else p) := by
        rcases hp with rfl | rfl <;> split_ifs <;> omega
      rw [decide_eq_decide.mpr heq]; exact hu.2
  rw [hrev a₁ ha₁ 1 (Or.inr rfl), hrev a₂ ha₂ 0 (Or.inl rfl)]
  by_cases hk : k % 2 = 0
  · simp only [hk, ↓reduceIte, Nat.sub_self, Nat.sub_zero]
    have := two_mul_card_alt_init_add_le (k - a₂) (k - a₁) target
    omega
  · simp only [hk, ↓reduceIte]
    exact two_mul_card_alt_init_add_le (k - a₁) (k - a₂) target

/-- Coordinatewise monotonicity implies that all rungs with the same Hamming weight share the exact
same Boolean vector. -/
private theorem monotone_eq_of_weight_eq {k q : ℕ} (φ : Fin k → Fin q → Bool)
    (hmono : ∀ (r₁ r₂ : Fin k), r₁.val ≤ r₂.val → ∀ i : Fin q, φ r₁ i = true → φ r₂ i = true)
    {r₁ r₂ : Fin k}
    (hw : (Finset.univ.filter fun i : Fin q => φ r₁ i = true).card =
      (Finset.univ.filter fun i : Fin q => φ r₂ i = true).card) :
    φ r₁ = φ r₂ := by
  have hord : ∀ {a b : Fin k}, a.val ≤ b.val →
      (Finset.univ.filter fun i : Fin q => φ a i = true).card =
        (Finset.univ.filter fun i : Fin q => φ b i = true).card →
      φ a = φ b := by
    intro a b hab hcard
    have hsub : (Finset.univ.filter fun i : Fin q => φ a i = true) ⊆
        (Finset.univ.filter fun i : Fin q => φ b i = true) := fun i hi => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact hmono a b hab i hi
    have heq := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
    funext i
    rw [Bool.eq_iff_iff]
    have hmem : i ∈ Finset.univ.filter (fun j : Fin q => φ a j = true) ↔
        i ∈ Finset.univ.filter (fun j : Fin q => φ b j = true) := by rw [heq]
    simpa using hmem
  rcases le_total r₁.val r₂.val with h | h
  · exact hord h hw
  · exact (hord h hw.symm).symm

/-- Weight-slice decomposition of a monotone `q`-bit profile on `Fin k`: each weight `s ∈ 0..q`
occurs on a contiguous interval `[a s, b s)` of `Fin k` (with `a s ≤ b s ≤ k`). -/
private theorem monotone_weight_intervals {k q : ℕ} (φ : Fin k → Fin q → Bool)
    (hmono : ∀ (r₁ r₂ : Fin k), r₁.val ≤ r₂.val → ∀ i : Fin q, φ r₁ i = true → φ r₂ i = true) :
    ∃ (a b : Fin (q + 1) → ℕ),
      (∀ s, a s ≤ b s ∧ b s ≤ k) ∧
      (∀ s (r : Fin k), (Finset.univ.filter fun i : Fin q => φ r i = true).card = s.val ↔
        a s ≤ r.val ∧ r.val < b s) ∧
      (a ⟨0, Nat.zero_lt_succ q⟩ = 0) ∧
      (b ⟨q, Nat.lt_succ_self q⟩ = k) ∧
      (∑ s : Fin (q + 1), (b s - a s) = k) := by
  let wt (r : Fin k) : ℕ := (Finset.univ.filter fun i : Fin q => φ r i = true).card
  have hwt_mono : ∀ {r₁ r₂ : Fin k}, r₁.val ≤ r₂.val → wt r₁ ≤ wt r₂ := fun h =>
    Finset.card_le_card fun i hi => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact hmono _ _ h i hi
  have hwt_le : ∀ r : Fin k, wt r ≤ q := fun r =>
    (Finset.card_filter_le _ _).trans (by simp)
  let c (t : ℕ) : ℕ := (Finset.univ.filter fun r : Fin k => wt r < t).card
  have hc_le : ∀ t, c t ≤ k := fun t => (Finset.card_filter_le _ _).trans (by simp)
  have hc_mono : ∀ {t₁ t₂}, t₁ ≤ t₂ → c t₁ ≤ c t₂ := fun h =>
    Finset.card_le_card fun r hr => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢; omega
  have hc_lt_iff : ∀ (t : ℕ) (r : Fin k), wt r < t ↔ r.val < c t := by
    intro t r
    have hdown : ∀ {r₁ r₂ : Fin k}, r₁.val ≤ r₂.val → wt r₂ < t → wt r₁ < t := fun h hr₂ =>
      lt_of_le_of_lt (hwt_mono h) hr₂
    constructor
    · intro hr
      have hsub : (Finset.univ.filter fun u : Fin k => u.val ≤ r.val) ⊆
          (Finset.univ.filter fun u : Fin k => wt u < t) := fun u hu => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
        exact hdown hu hr
      have hcard : (Finset.univ.filter fun u : Fin k => u.val ≤ r.val).card = r.val + 1 := by
        have hbij : (Finset.univ.filter fun u : Fin k => u.val ≤ r.val).card =
            (Finset.Ico 0 (r.val + 1)).card := by
          refine Finset.card_bij (fun u _ => u.val) (fun u hu => ?_)
            (fun _ _ _ _ h => Fin.ext h) (fun m hm => ?_)
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico] at hu ⊢
            omega
          · simp only [Finset.mem_Ico] at hm
            refine ⟨⟨m, by omega⟩, ?_, rfl⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            omega
        rw [hbij, Nat.card_Ico]; omega
      have hle := Finset.card_le_card hsub
      rw [hcard] at hle
      change r.val + 1 ≤ c t at hle
      omega
    · intro hlt
      by_contra hge
      push Not at hge
      have hsub : (Finset.univ.filter fun u : Fin k => wt u < t) ⊆
          (Finset.univ.filter fun u : Fin k => u.val < r.val) := fun u hu => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
        by_contra hru
        push Not at hru
        have := hwt_mono hru
        omega
      have hcard : (Finset.univ.filter fun u : Fin k => u.val < r.val).card = r.val := by
        have hbij : (Finset.univ.filter fun u : Fin k => u.val < r.val).card =
            (Finset.Ico 0 r.val).card := by
          refine Finset.card_bij (fun u _ => u.val) (fun u hu => ?_)
            (fun _ _ _ _ h => Fin.ext h) (fun m hm => ?_)
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico] at hu ⊢
            omega
          · simp only [Finset.mem_Ico] at hm
            refine ⟨⟨m, by omega⟩, ?_, rfl⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            omega
        rw [hbij, Nat.card_Ico]; omega
      have hle := Finset.card_le_card hsub
      rw [hcard] at hle
      change c t ≤ r.val at hle
      omega
  refine ⟨fun s => c s.val, fun s => c (s.val + 1), ?_, ?_, ?_, ?_, ?_⟩
  · intro s; exact ⟨hc_mono (Nat.le_succ _), hc_le _⟩
  · intro s r
    have h1 := hc_lt_iff s.val r
    have h2 := hc_lt_iff (s.val + 1) r
    change wt r = s.val ↔ c s.val ≤ r.val ∧ r.val < c (s.val + 1)
    omega
  · simp [c]
  · have hall : (Finset.univ.filter fun r : Fin k => wt r < q + 1) = Finset.univ := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact Nat.lt_succ_of_le (hwt_le r)
    change (Finset.univ.filter fun r : Fin k => wt r < q + 1).card = k
    rw [hall]; simp
  · have htele : ∀ n : ℕ, ∑ s : Fin n, (c (s.val + 1) - c s.val) = c n - c 0 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [ih]
        have h1 : c 0 ≤ c n := hc_mono (Nat.zero_le _)
        have h2 : c n ≤ c (n + 1) := hc_mono (Nat.le_succ _)
        omega
    have h0 : c 0 = 0 := by simp [c]
    have hq : c (q + 1) = k := by
      have hall : (Finset.univ.filter fun r : Fin k => wt r < q + 1) = Finset.univ := by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact Nat.lt_succ_of_le (hwt_le r)
      change (Finset.univ.filter fun r : Fin k => wt r < q + 1).card = k
      rw [hall]; simp
    rw [htele (q + 1), h0, hq, Nat.sub_zero]

/-- **Lemma 5 segment-parity bound**: for even `k` and even `q`, any monotone `q`-bit profile on
`Fin k` composed with `out : (Fin q → Bool) → Bool` agrees with `r.val % 2 = 1` on at most
`(k + q) / 2` rungs. -/
theorem monotone_segment_bound_even {k q : ℕ} (hk : Even k) (hq : Even q)
    (φ : Fin k → Fin q → Bool)
    (hmono : ∀ (r₁ r₂ : Fin k), r₁.val ≤ r₂.val → ∀ i : Fin q, φ r₁ i = true → φ r₂ i = true)
    (out : (Fin q → Bool) → Bool) :
    2 * (Finset.univ.filter fun r : Fin k => out (φ r) = decide (r.val % 2 = 1)).card ≤ k + q := by
  obtain ⟨a, b, hab, hiff, _, _, hsum⟩ := monotone_weight_intervals φ hmono
  have hpart : (Finset.univ.filter fun r : Fin k => out (φ r) = decide (r.val % 2 = 1)).card =
      ∑ s : Fin (q + 1),
        (Finset.univ.filter fun r : Fin k =>
          (Finset.univ.filter fun i : Fin q => φ r i = true).card = s.val ∧
            out (φ r) = decide (r.val % 2 = 1)).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      constructor
      · intro h
        have hle : (Finset.univ.filter fun i : Fin q => φ r i = true).card < q + 1 :=
          Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans (by simp))
        exact ⟨⟨_, hle⟩, rfl, h⟩
      · rintro ⟨_, _, h⟩; exact h
    · intro s₁ _ s₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro r hr₁ hr₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr₁ hr₂
      exact hne (Fin.ext (hr₁.1.symm.trans hr₂.1))
  have hseg : ∀ s : Fin (q + 1),
      2 * (Finset.univ.filter fun r : Fin k =>
        (Finset.univ.filter fun i : Fin q => φ r i = true).card = s.val ∧
          out (φ r) = decide (r.val % 2 = 1)).card ≤
      (b s - a s) + (b s - a s) % 2 := by
    intro s
    by_cases hne : ∃ r₀ : Fin k,
        (Finset.univ.filter fun i : Fin q => φ r₀ i = true).card = s.val
    · obtain ⟨r₀, hr₀⟩ := hne
      have hcard_eq : (Finset.univ.filter fun r : Fin k =>
          (Finset.univ.filter fun i : Fin q => φ r i = true).card = s.val ∧
            out (φ r) = decide (r.val % 2 = 1)).card =
          ((Finset.Ico (a s) (b s)).filter fun r => decide (r % 2 = 1) = out (φ r₀)).card := by
        refine Finset.card_bij (fun r _ => r.val) (fun r hr => ?_)
          (fun _ _ _ _ h => Fin.ext h) (fun m hm => ?_)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico] at hr ⊢
          refine ⟨(hiff s r).mp hr.1, ?_⟩
          have hφ : φ r = φ r₀ := monotone_eq_of_weight_eq φ hmono (hr.1.trans hr₀.symm)
          rw [← hφ, hr.2]
        · simp only [Finset.mem_filter, Finset.mem_Ico] at hm
          have hmk : m < k := lt_of_lt_of_le hm.1.2 (hab s).2
          let r : Fin k := ⟨m, hmk⟩
          have hrw : (Finset.univ.filter fun i : Fin q => φ r i = true).card = s.val :=
            (hiff s r).mpr hm.1
          have hφ : φ r = φ r₀ := monotone_eq_of_weight_eq φ hmono (hrw.trans hr₀.symm)
          refine ⟨r, ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hrw, by rw [hφ]; exact hm.2.symm⟩
      rw [hcard_eq]
      exact two_mul_card_alt_Ico_le (a s) (b s) (Or.inr rfl) (out (φ r₀))
    · have hemp : (Finset.univ.filter fun r : Fin k =>
          (Finset.univ.filter fun i : Fin q => φ r i = true).card = s.val ∧
            out (φ r) = decide (r.val % 2 = 1)) = ∅ := by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]
        intro hr; exact hne ⟨r, hr.1⟩
      rw [hemp]; simp
  have hsum_le : 2 * (Finset.univ.filter fun r : Fin k =>
      out (φ r) = decide (r.val % 2 = 1)).card ≤
      ∑ s : Fin (q + 1), (b s - a s) + ∑ s : Fin (q + 1), (b s - a s) % 2 := by
    rw [hpart, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun s _ => hseg s
  have hmod_le : ∑ s : Fin (q + 1), (b s - a s) % 2 ≤ q + 1 := by
    calc ∑ s : Fin (q + 1), (b s - a s) % 2
        ≤ ∑ _ : Fin (q + 1), 1 := Finset.sum_le_sum fun s _ => by omega
      _ = q + 1 := by simp
  have hmod_even : (∑ s : Fin (q + 1), (b s - a s) % 2) % 2 = 0 := by
    have hsum_mod : (∑ s : Fin (q + 1), (b s - a s)) % 2 =
        (∑ s : Fin (q + 1), (b s - a s) % 2) % 2 := by
      rw [Finset.sum_nat_mod]
    rw [← hsum_mod, hsum]
    obtain ⟨m, rfl⟩ := hk
    omega
  obtain ⟨r, rfl⟩ := hq
  omega

/-- **Two-ladder segment-parity bound**: for any `1 ≤ q` and any two monotone `q`-bit profiles
`φP, φM : Fin k → Fin q → Bool` composed with the SAME `out : (Fin q → Bool) → Bool`, the sum of
correct rungs across the Plus-ladder (`val = r % 2 == 1`) and Minus-ladder (`val = r % 2 == 0`) is
at most `k + q`. -/
theorem monotone_two_ladder_bound {k q : ℕ} (hq : 1 ≤ q)
    (φP φM : Fin k → Fin q → Bool)
    (hmonoP : ∀ (r₁ r₂ : Fin k), r₁.val ≤ r₂.val → ∀ i : Fin q, φP r₁ i = true → φP r₂ i = true)
    (hmonoM : ∀ (r₁ r₂ : Fin k), r₁.val ≤ r₂.val → ∀ i : Fin q, φM r₁ i = true → φM r₂ i = true)
    (out : (Fin q → Bool) → Bool) :
    (Finset.univ.filter fun r : Fin k => out (φP r) = decide (r.val % 2 = 1)).card +
      (Finset.univ.filter fun r : Fin k => out (φM r) = decide (r.val % 2 = 0)).card ≤
      k + q := by
  obtain ⟨aP, bP, habP, hiffP, haP0, hbPq, hsumP⟩ := monotone_weight_intervals φP hmonoP
  obtain ⟨aM, bM, habM, hiffM, haM0, hbMq, hsumM⟩ := monotone_weight_intervals φM hmonoM
  let cntP (s : Fin (q + 1)) : ℕ :=
    (Finset.univ.filter fun r : Fin k =>
      (Finset.univ.filter fun i : Fin q => φP r i = true).card = s.val ∧
        out (φP r) = decide (r.val % 2 = 1)).card
  let cntM (s : Fin (q + 1)) : ℕ :=
    (Finset.univ.filter fun r : Fin k =>
      (Finset.univ.filter fun i : Fin q => φM r i = true).card = s.val ∧
        out (φM r) = decide (r.val % 2 = 0)).card
  have hpartP : (Finset.univ.filter fun r : Fin k => out (φP r) = decide (r.val % 2 = 1)).card =
      ∑ s : Fin (q + 1), cntP s := by
    rw [← Finset.card_biUnion]
    · congr 1; ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      constructor
      · intro h
        have hle : (Finset.univ.filter fun i : Fin q => φP r i = true).card < q + 1 :=
          Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans (by simp))
        exact ⟨⟨_, hle⟩, rfl, h⟩
      · rintro ⟨_, _, h⟩; exact h
    · intro s₁ _ s₂ _ hne
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro r hr₁ hr₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr₁ hr₂
      exact hne (Fin.ext (hr₁.1.symm.trans hr₂.1))
  have hpartM : (Finset.univ.filter fun r : Fin k => out (φM r) = decide (r.val % 2 = 0)).card =
      ∑ s : Fin (q + 1), cntM s := by
    rw [← Finset.card_biUnion]
    · congr 1; ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      constructor
      · intro h
        have hle : (Finset.univ.filter fun i : Fin q => φM r i = true).card < q + 1 :=
          Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans (by simp))
        exact ⟨⟨_, hle⟩, rfl, h⟩
      · rintro ⟨_, _, h⟩; exact h
    · intro s₁ _ s₂ _ hne
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro r hr₁ hr₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr₁ hr₂
      exact hne (Fin.ext (hr₁.1.symm.trans hr₂.1))
  have hcntP_eq : ∀ (s : Fin (q + 1)) (target : Bool),
      (∀ r : Fin k, (Finset.univ.filter fun i : Fin q => φP r i = true).card = s.val →
        out (φP r) = target) →
      cntP s = ((Finset.Ico (aP s) (bP s)).filter fun r => decide (r % 2 = 1) = target).card := by
    intro s target ht
    refine Finset.card_bij (fun r _ => r.val) (fun r hr => ?_)
      (fun _ _ _ _ h => Fin.ext h) (fun m hm => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico] at hr ⊢
      exact ⟨(hiffP s r).mp hr.1, by rw [← hr.2, ht r hr.1]⟩
    · simp only [Finset.mem_filter, Finset.mem_Ico] at hm
      let r : Fin k := ⟨m, lt_of_lt_of_le hm.1.2 (habP s).2⟩
      have hrw := (hiffP s r).mpr hm.1
      refine ⟨r, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hrw, by rw [ht r hrw]; exact hm.2.symm⟩
  have hcntM_eq : ∀ (s : Fin (q + 1)) (target : Bool),
      (∀ r : Fin k, (Finset.univ.filter fun i : Fin q => φM r i = true).card = s.val →
        out (φM r) = target) →
      cntM s = ((Finset.Ico (aM s) (bM s)).filter fun r => decide (r % 2 = 0) = target).card := by
    intro s target ht
    refine Finset.card_bij (fun r _ => r.val) (fun r hr => ?_)
      (fun _ _ _ _ h => Fin.ext h) (fun m hm => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico] at hr ⊢
      exact ⟨(hiffM s r).mp hr.1, by rw [← hr.2, ht r hr.1]⟩
    · simp only [Finset.mem_filter, Finset.mem_Ico] at hm
      let r : Fin k := ⟨m, lt_of_lt_of_le hm.1.2 (habM s).2⟩
      have hrw := (hiffM s r).mpr hm.1
      refine ⟨r, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hrw, by rw [ht r hrw]; exact hm.2.symm⟩
  let s0 : Fin (q + 1) := ⟨0, Nat.zero_lt_succ q⟩
  let sq : Fin (q + 1) := ⟨q, Nat.lt_succ_self q⟩
  have h0_bound : 2 * (cntP s0 + cntM s0) ≤ (bP s0 - aP s0) + (bM s0 - aM s0) + 1 := by
    have htP : ∀ r : Fin k, (Finset.univ.filter fun i : Fin q => φP r i = true).card = 0 →
        out (φP r) = out (fun _ => false) := fun r hr => by
      congr 1; funext i
      have hnot := (Finset.card_eq_zero.mp hr)
      have : i ∉ Finset.univ.filter (fun j : Fin q => φP r j = true) := by simp [hnot]
      simpa using this
    have htM : ∀ r : Fin k, (Finset.univ.filter fun i : Fin q => φM r i = true).card = 0 →
        out (φM r) = out (fun _ => false) := fun r hr => by
      congr 1; funext i
      have hnot := (Finset.card_eq_zero.mp hr)
      have : i ∉ Finset.univ.filter (fun j : Fin q => φM r j = true) := by simp [hnot]
      simpa using this
    rw [hcntP_eq s0 _ htP, hcntM_eq s0 _ htM, haP0, haM0, Nat.sub_zero, Nat.sub_zero]
    exact two_mul_card_alt_init_add_le (bP s0) (bM s0) (out (fun _ => false))
  have hq_bound : 2 * (cntP sq + cntM sq) ≤ (bP sq - aP sq) + (bM sq - aM sq) + 1 := by
    have htP : ∀ r : Fin k, (Finset.univ.filter fun i : Fin q => φP r i = true).card = q →
        out (φP r) = out (fun _ => true) := fun r hr => by
      congr 1; funext i
      have hall : (Finset.univ.filter fun j : Fin q => φP r j = true) = Finset.univ :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by rw [hr]; simp)
      have : i ∈ Finset.univ.filter (fun j : Fin q => φP r j = true) := by rw [hall]; simp
      simpa using this
    have htM : ∀ r : Fin k, (Finset.univ.filter fun i : Fin q => φM r i = true).card = q →
        out (φM r) = out (fun _ => true) := fun r hr => by
      congr 1; funext i
      have hall : (Finset.univ.filter fun j : Fin q => φM r j = true) = Finset.univ :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by rw [hr]; simp)
      have : i ∈ Finset.univ.filter (fun j : Fin q => φM r j = true) := by rw [hall]; simp
      simpa using this
    have haPsq : aP sq ≤ k := (habP sq).1.trans (habP sq).2
    have haMsq : aM sq ≤ k := (habM sq).1.trans (habM sq).2
    rw [hcntP_eq sq _ htP, hcntM_eq sq _ htM, hbPq, hbMq]
    exact two_mul_card_alt_term_add_le (aP sq) (aM sq) k haPsq haMsq (out (fun _ => true))
  have hmid : ∀ s : Fin (q + 1), 2 * (cntP s + cntM s) ≤ (bP s - aP s) + (bM s - aM s) + 2 := by
    intro s
    have hP : 2 * cntP s ≤ (bP s - aP s) + 1 := by
      by_cases hne : ∃ r₀ : Fin k, (Finset.univ.filter fun i : Fin q => φP r₀ i = true).card = s.val
      · obtain ⟨r₀, hr₀⟩ := hne
        rw [hcntP_eq s (out (φP r₀)) fun r hr => congrArg out
          (monotone_eq_of_weight_eq φP hmonoP (hr.trans hr₀.symm))]
        have := two_mul_card_alt_Ico_le (aP s) (bP s) (Or.inr rfl) (out (φP r₀))
        omega
      · have hemp : cntP s = 0 := by
          dsimp only [cntP]; rw [Finset.card_eq_zero]; ext r
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          intro hr; exact hne ⟨r, hr.1⟩
        omega
    have hM : 2 * cntM s ≤ (bM s - aM s) + 1 := by
      by_cases hne : ∃ r₀ : Fin k, (Finset.univ.filter fun i : Fin q => φM r₀ i = true).card = s.val
      · obtain ⟨r₀, hr₀⟩ := hne
        rw [hcntM_eq s (out (φM r₀)) fun r hr => congrArg out
          (monotone_eq_of_weight_eq φM hmonoM (hr.trans hr₀.symm))]
        have := two_mul_card_alt_Ico_le (aM s) (bM s) (Or.inl rfl) (out (φM r₀))
        omega
      · have hemp : cntM s = 0 := by
          dsimp only [cntM]; rw [Finset.card_eq_zero]; ext r
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          intro hr; exact hne ⟨r, hr.1⟩
        omega
    omega
  have hs0ne : s0 ≠ sq := fun h => by
    have := congrArg Fin.val h; dsimp [s0, sq] at this; omega
  have h2sum : 2 * (∑ s : Fin (q + 1), (cntP s + cntM s)) ≤
      ∑ s : Fin (q + 1), ((bP s - aP s) + (bM s - aM s) +
        if s = s0 ∨ s = sq then 1 else 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ => ?_
    split_ifs with h
    · rcases h with rfl | rfl
      · exact h0_bound
      · exact hq_bound
    · exact hmid s
  have hbonus : ∑ s : Fin (q + 1), (if s = s0 ∨ s = sq then (1 : ℕ) else 2) = 2 * q := by
    have hcard2 : (Finset.univ.filter fun s : Fin (q + 1) => s = s0 ∨ s = sq).card = 2 := by
      have : (Finset.univ.filter fun s : Fin (q + 1) => s = s0 ∨ s = sq) = {s0, sq} := by
        ext s; simp
      rw [this, Finset.card_pair hs0ne]
    have hsum1 : ∑ s : Fin (q + 1), (if s = s0 ∨ s = sq then (1 : ℕ) else 0) = 2 := by
      simp [Finset.sum_boole, hcard2]
    have hsum2 : ∑ s : Fin (q + 1), ((if s = s0 ∨ s = sq then (1 : ℕ) else 2) +
        (if s = s0 ∨ s = sq then (1 : ℕ) else 0)) = 2 * (q + 1) := by
      calc ∑ s : Fin (q + 1), ((if s = s0 ∨ s = sq then (1 : ℕ) else 2) +
              (if s = s0 ∨ s = sq then (1 : ℕ) else 0))
          = ∑ _ : Fin (q + 1), 2 := Finset.sum_congr rfl fun s _ => by split_ifs <;> omega
        _ = 2 * (q + 1) := by simp [mul_comm]
    rw [Finset.sum_add_distrib, hsum1] at hsum2
    omega
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    hsumP, hsumM, hbonus] at h2sum
  rw [hpartP, hpartM]
  omega

/-! ### Threshold-Weight DNFs and DNF Conjunctions -/

/-- A positive DNF of width at most `t` checking whether at least `t` indices in `S` are `true`. -/
noncomputable def thresholdDNF {ι : Type*} (S : Finset ι) (t : ℕ) : DNF ι :=
  (S.powersetCard t).toList.map fun T => T.toList.map fun i => (i, true)

/-- `thresholdDNF S t` has width at most `t`. -/
theorem dnfWidth_thresholdDNF_le {ι : Type*} (S : Finset ι) (t : ℕ) :
    dnfWidth (thresholdDNF S t) ≤ t := by
  rw [dnfWidth_le_iff]
  intro term hterm
  simp only [thresholdDNF, List.mem_map, Finset.mem_toList, Finset.mem_powersetCard] at hterm
  obtain ⟨T, ⟨_, hcard⟩, rfl⟩ := hterm
  simp [hcard]

/-- `thresholdDNF S t` evaluates to `true` on `x` iff at least `t` indices in `S` satisfy
`x i = true`. -/
theorem eval_thresholdDNF_iff {ι : Type*} (S : Finset ι) (t : ℕ)
    (x : ι → Bool) :
    (thresholdDNF S t).eval x = true ↔ t ≤ (S.filter fun i => x i = true).card := by
  rw [DNF.eval_eq_true_iff]
  constructor
  · rintro ⟨term, hterm, heval⟩
    simp only [thresholdDNF, List.mem_map, Finset.mem_toList, Finset.mem_powersetCard] at hterm
    obtain ⟨T, ⟨hTS, hTcard⟩, rfl⟩ := hterm
    rw [Term.eval_eq_true_iff] at heval
    have hsub : T ⊆ S.filter fun i => x i = true := by
      intro i hi
      rw [Finset.mem_filter]
      refine ⟨hTS hi, ?_⟩
      have hlit : (i, true) ∈ T.toList.map fun j => (j, true) :=
        List.mem_map.mpr ⟨i, Finset.mem_toList.mpr hi, rfl⟩
      exact heval (i, true) hlit
    rw [← hTcard]
    exact Finset.card_le_card hsub
  · intro hle
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hle
    refine ⟨T.toList.map fun i => (i, true), ?_, ?_⟩
    · simp only [thresholdDNF, List.mem_map, Finset.mem_toList, Finset.mem_powersetCard]
      exact ⟨T, ⟨hTsub.trans (Finset.filter_subset _ _), hTcard⟩, rfl⟩
    · rw [Term.eval_eq_true_iff]
      intro lit hlit
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hlit
      exact (Finset.mem_filter.mp (hTsub (Finset.mem_toList.mp hi))).2

/-- Conjunction of two DNFs, obtained by distributing terms. -/
def andDNF {ι : Type*} (φ ψ : DNF ι) : DNF ι :=
  (φ.map fun t₁ => ψ.map fun t₂ => t₁ ++ t₂).flatten

/-- `andDNF φ ψ` evaluates to `φ.eval x && ψ.eval x`. -/
theorem eval_andDNF {ι : Type*} (φ ψ : DNF ι) (x : ι → Bool) :
    (andDNF φ ψ).eval x = (φ.eval x && ψ.eval x) := by
  rw [Bool.eq_iff_iff, DNF.eval_eq_true_iff, Bool.and_eq_true, DNF.eval_eq_true_iff,
    DNF.eval_eq_true_iff]
  simp only [andDNF, List.mem_flatten]
  constructor
  · rintro ⟨term, ⟨l, hl, hmem⟩, heval⟩
    obtain ⟨t₁, ht₁, rfl⟩ := List.mem_map.mp hl
    obtain ⟨t₂, ht₂, rfl⟩ := List.mem_map.mp hmem
    rw [Term.eval_eq_true_iff] at heval
    refine ⟨⟨t₁, ht₁, (Term.eval_eq_true_iff x t₁).mpr fun lit hlit =>
        heval lit (List.mem_append_left _ hlit)⟩,
      ⟨t₂, ht₂, (Term.eval_eq_true_iff x t₂).mpr fun lit hlit =>
        heval lit (List.mem_append_right _ hlit)⟩⟩
  · rintro ⟨⟨t₁, ht₁, he₁⟩, ⟨t₂, ht₂, he₂⟩⟩
    refine ⟨t₁ ++ t₂, ⟨ψ.map (fun t => t₁ ++ t), List.mem_map.mpr ⟨t₁, ht₁, rfl⟩,
      List.mem_map.mpr ⟨t₂, ht₂, rfl⟩⟩, ?_⟩
    rw [Term.eval_eq_true_iff] at he₁ he₂ ⊢
    intro lit hlit
    rcases List.mem_append.mp hlit with h1 | h2
    · exact he₁ lit h1
    · exact he₂ lit h2

/-- `dnfWidth (andDNF φ ψ) ≤ dnfWidth φ + dnfWidth ψ`. -/
theorem dnfWidth_andDNF_le {ι : Type*} (φ ψ : DNF ι) :
    dnfWidth (andDNF φ ψ) ≤ dnfWidth φ + dnfWidth ψ := by
  rw [dnfWidth_le_iff]
  intro term hterm
  simp only [andDNF, List.mem_flatten] at hterm
  obtain ⟨l, hl, hmem⟩ := hterm
  obtain ⟨t₁, ht₁, rfl⟩ := List.mem_map.mp hl
  obtain ⟨t₂, ht₂, rfl⟩ := List.mem_map.mp hmem
  rw [List.length_append]
  exact Nat.add_le_add (length_le_dnfWidth ht₁) (length_le_dnfWidth ht₂)

/-! ### Exponential-vs-Polynomial Growth Helpers -/

/-- For any polynomial `P`, constant factor `C`, exponent `cAdv`, and threshold `N₀`, there exists
`ℓ ≥ N₀` such that `C * (P.eval ℓ + 1) * (ℓ ^ cAdv + 1) < 2 ^ ℓ`. -/
theorem exists_large_two_pow_gt_poly (P : Polynomial ℕ) (C cAdv N₀ : ℕ) :
    ∃ ℓ ≥ N₀, C * (P.eval ℓ + 1) * (ℓ ^ cAdv + 1) < 2 ^ ℓ := by
  have hsq : ∀ m : ℕ, 5 ≤ m → m ^ 2 < 2 ^ m := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases hm5 : m < 5
      · have hm4 : m = 4 := by omega
        subst hm4; decide
      · have hih := ih (by omega)
        have hstep : (m + 1) ^ 2 ≤ 2 * m ^ 2 := by nlinarith
        have h2 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ']
        omega
  have hP : ∃ A d : ℕ, ∀ n, P.eval n ≤ A * (n + 1) ^ d := by
    refine ⟨(Finset.range (P.natDegree + 1)).sum (fun i => P.coeff i), P.natDegree, fun n => ?_⟩
    rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
    exact Finset.sum_le_sum fun i hi => by
      have hi' : i ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      exact Nat.mul_le_mul_left _
        ((Nat.pow_le_pow_left (Nat.le_succ n) i).trans (Nat.pow_le_pow_right (Nat.succ_pos n) hi'))
  obtain ⟨A, d, hAd⟩ := hP
  let D := d + cAdv
  let M := C * (A + 1) * 2
  let m := max 5 (max N₀ (max M (D + 3)))
  let ℓ := (D + 2) * m
  have hm5 : 5 ≤ m := le_max_left _ _
  have hmN : N₀ ≤ m := (le_max_left _ _).trans (le_max_right _ _)
  have hmM : M ≤ m := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hmD : D + 3 ≤ m := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hℓN : N₀ ≤ ℓ := hmN.trans (Nat.le_mul_of_pos_left m (by omega))
  have hℓ1 : ℓ + 1 ≤ m ^ 2 := by
    have : (D + 2) * m + 1 ≤ m * m := by nlinarith
    simpa only [ℓ, sq] using this
  have h1 : P.eval ℓ + 1 ≤ (A + 1) * (ℓ + 1) ^ d := by
    have hpow : 1 ≤ (ℓ + 1) ^ d := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have hle := hAd ℓ
    nlinarith
  have h2 : ℓ ^ cAdv + 1 ≤ 2 * (ℓ + 1) ^ cAdv := by
    have hle1 : ℓ ^ cAdv ≤ (ℓ + 1) ^ cAdv := Nat.pow_le_pow_left (Nat.le_succ ℓ) cAdv
    have hle2 : 1 ≤ (ℓ + 1) ^ cAdv := Nat.one_le_pow _ _ (Nat.succ_pos _)
    omega
  have hprod : C * (P.eval ℓ + 1) * (ℓ ^ cAdv + 1) ≤ M * (ℓ + 1) ^ D := by
    calc C * (P.eval ℓ + 1) * (ℓ ^ cAdv + 1)
        ≤ C * ((A + 1) * (ℓ + 1) ^ d) * (2 * (ℓ + 1) ^ cAdv) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left C h1) h2
      _ = M * (ℓ + 1) ^ D := by
          simp only [M, D, pow_add]; ring
  have hbound : M * (ℓ + 1) ^ D < 2 ^ ℓ := by
    calc M * (ℓ + 1) ^ D
        ≤ m * (m ^ 2) ^ D := Nat.mul_le_mul hmM (Nat.pow_le_pow_left hℓ1 D)
      _ = m ^ (2 * D + 1) := by rw [← pow_mul, ← pow_succ']
      _ < m ^ (2 * (D + 2)) :=
          Nat.pow_lt_pow_right (by omega : 1 < m) (by omega)
      _ = (m ^ 2) ^ (D + 2) := by rw [pow_mul]
      _ < (2 ^ m) ^ (D + 2) := Nat.pow_lt_pow_left (hsq m hm5) (by omega)
      _ = 2 ^ ℓ := by rw [← pow_mul, Nat.mul_comm]
  exact ⟨ℓ, hℓN, lt_of_le_of_lt hprod hbound⟩

/-- Exponential-vs-polynomial helper for `Nat.log 2 n` decision-tree bounds: for any constants
`C`, `C_deg`, `cAdv`, `N₀`, there exists `ℓ ≥ max N₀ 2` such that
`C * ((ℓ + 1) ^ C_deg + 1) * (ℓ ^ cAdv + 1) < 2 ^ ℓ`. -/
theorem exists_large_two_pow_gt_deg (C C_deg cAdv N₀ : ℕ) :
    ∃ ℓ ≥ max N₀ 2, C * ((ℓ + 1) ^ C_deg + 1) * (ℓ ^ cAdv + 1) < 2 ^ ℓ := by
  obtain ⟨ℓ, hℓ, hlt⟩ :=
    exists_large_two_pow_gt_poly ((Polynomial.X + Polynomial.C 1) ^ C_deg) C cAdv (max N₀ 2)
  refine ⟨ℓ, hℓ, ?_⟩
  simpa [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C] using hlt

end

end Papers.lipics_icalp_2019_96
