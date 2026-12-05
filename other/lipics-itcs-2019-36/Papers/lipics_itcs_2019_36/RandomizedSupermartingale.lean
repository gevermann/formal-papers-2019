module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sumegha Garg and Jon Schneider, "The Space
   Complexity of Mirror Games", lipics-itcs-2019-36, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2019.36. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2019_36.RandomizedLog

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Supermartingale Failure Bound for the `O(√N (log N)²)`-Space Strategy

Formalizes the combinatorial core of the Theorem 18 analysis:
- Embedding-deletion bijections (`delElem`, `embHeadTail`, `sum_delElem`) for tracking unused
  elements of a private random tuple `X : Fin R ↪ U`.
- Abstract matching-phase failure simulation `sqrtSimFails` and exact supermartingale product
  `supermartingaleProd`.
- The unconditional failure count bound `sqrtSimFails_card_le`, showing that against any
  deterministic adaptive Bob strategy `B`, at most
  `(2m + 1)‼ · (2m + 1)↓R · supermartingaleProd k m · (1 - k / (2m + 1)) ^ R`
  tuples `(w, M_rest, X)` fail.
-/

public section

namespace Papers.lipics_itcs_2019_36

open Finset
open scoped Nat

/-! #### Embedding Deletion Bijections for `Fin R ↪ U` -/

/-- Delete an element `b : U` from an ordered embedding `X : Fin R ↪ U`, preserving relative order
of the remaining elements. -/
@[expose]
noncomputable def delElem {N R : ℕ} {U : Finset (Fin N)} (b : U) (X : Fin R ↪ U) :
    Σ R' : ℕ, Fin R' ↪ (U.erase b.1 : Finset (Fin N)) := by
  classical
  by_cases h : ∃ j : Fin R, X j = b
  · let j := Classical.choose h
    have hj : X j = b := Classical.choose_spec h
    have hR : 0 < R := Nat.pos_of_ne_zero fun h0 => by subst h0; exact Fin.elim0 j
    refine ⟨R - 1, { toFun := fun t => ?_, inj' := ?_ }⟩
    · let t' : Fin R :=
        Fin.cast (Nat.sub_add_cancel hR) ((j.cast (Nat.sub_add_cancel hR).symm).succAbove t)
      have hne : X t' ≠ b := by
        intro heq
        have ht'j : t' = j := X.injective (heq.trans hj.symm)
        have hcast : (j.cast (Nat.sub_add_cancel hR).symm).succAbove t =
            j.cast (Nat.sub_add_cancel hR).symm := by
          have := congrArg (Fin.cast (Nat.sub_add_cancel hR).symm) ht'j
          simp [t'] at this
        exact Fin.succAbove_ne _ _ hcast
      exact ⟨(X t').1, mem_erase.mpr ⟨fun hv => hne (Subtype.ext hv), (X t').2⟩⟩
    · intro t₁ t₂ heq
      dsimp only at heq
      have hv : X (Fin.cast (Nat.sub_add_cancel hR)
          ((j.cast (Nat.sub_add_cancel hR).symm).succAbove t₁)) =
        X (Fin.cast (Nat.sub_add_cancel hR)
          ((j.cast (Nat.sub_add_cancel hR).symm).succAbove t₂)) :=
        Subtype.ext (Subtype.mk.inj heq)
      have h2 := X.injective hv
      have h3 : (j.cast (Nat.sub_add_cancel hR).symm).succAbove t₁ =
          (j.cast (Nat.sub_add_cancel hR).symm).succAbove t₂ :=
        Fin.ext (by simpa using congrArg Fin.val h2)
      exact Fin.succAbove_right_injective h3
  · refine ⟨R,
      { toFun := fun t => ⟨(X t).1, mem_erase.mpr ⟨fun hv => h ⟨t, Subtype.ext hv⟩, (X t).2⟩⟩
        inj' := fun t₁ t₂ heq => by
          dsimp only at heq
          exact X.injective (Subtype.ext (Subtype.mk.inj heq)) }⟩

/-- Explicit characterization of `delElem b X` when `b` lies in the image of `X`. -/
theorem delElem_eq_of_exists {N R : ℕ} {U : Finset (Fin N)} (b : U) (X : Fin R ↪ U)
    (h : ∃ j : Fin R, X j = b) :
    let j := Classical.choose h
    have hj : X j = b := Classical.choose_spec h
    have hR : 0 < R := Nat.pos_of_ne_zero fun h0 => by subst h0; exact Fin.elim0 j
    delElem b X =
      ⟨R - 1,
        { toFun := fun t =>
            ⟨(X (Fin.cast (Nat.sub_add_cancel hR)
              ((j.cast (Nat.sub_add_cancel hR).symm).succAbove t))).1,
              mem_erase.mpr ⟨fun hv => by
                let t' : Fin R := Fin.cast (Nat.sub_add_cancel hR)
                  ((j.cast (Nat.sub_add_cancel hR).symm).succAbove t)
                have ht'j : t' = j := X.injective ((Subtype.ext hv).trans hj.symm)
                have hcast := congrArg (Fin.cast (Nat.sub_add_cancel hR).symm) ht'j
                simp [t'] at hcast,
                (X _).2⟩⟩
          inj' := fun t₁ t₂ heq => by
            dsimp only at heq
            have hv := X.injective (Subtype.ext (Subtype.mk.inj heq))
            exact Fin.succAbove_right_injective
              (Fin.ext (by simpa using congrArg Fin.val hv)) }⟩ := by
  classical
  simp only [delElem, h, ↓reduceDIte]

/-- Explicit characterization of `delElem b X` when `b` does not lie in the image of `X`. -/
theorem delElem_eq_of_not_exists {N R : ℕ} {U : Finset (Fin N)} (b : U) (X : Fin R ↪ U)
    (h : ¬ ∃ j : Fin R, X j = b) :
    delElem b X =
      ⟨R,
        { toFun := fun t =>
            ⟨(X t).1, mem_erase.mpr ⟨fun hv => h ⟨t, Subtype.ext hv⟩, (X t).2⟩⟩
          inj' := fun t₁ t₂ heq => by
            dsimp only at heq
            exact X.injective (Subtype.ext (Subtype.mk.inj heq)) }⟩ := by
  classical
  simp only [delElem, h, ↓reduceDIte]

/-- First element of `X : Fin R ↪ U` (when `R > 0`) and the remaining `R - 1` elements in
`U.erase (X 0).1`. -/
@[expose]
def embHeadTail {N R : ℕ} {U : Finset (Fin N)} :
    (Fin (R + 1) ↪ U) ≃ (x : U) × (Fin R ↪ (U.erase x.1 : Finset (Fin N))) where
  toFun X :=
    ⟨X 0,
      { toFun := fun t =>
          ⟨(X t.succ).1, mem_erase.mpr ⟨fun hv =>
            (Fin.succ_ne_zero t) (X.injective (Subtype.ext hv)), (X t.succ).2⟩⟩
        inj' := fun t₁ t₂ h => by
          dsimp only at h
          exact Fin.succ_injective _ (X.injective (Subtype.ext (Subtype.mk.inj h))) }⟩
  invFun p :=
    { toFun := Fin.cases p.1 fun t => ⟨(p.2 t).1, (mem_erase.mp (p.2 t).2).2⟩
      inj' := by
        intro i j hij
        revert hij
        refine Fin.cases ?_ (fun i' => ?_) i
        · refine Fin.cases (fun _ => rfl) (fun j' hj => ?_) j
          exfalso
          exact (mem_erase.mp (p.2 j').2).1 (congrArg Subtype.val hj).symm
        · refine Fin.cases (fun hj => ?_) (fun j' hj => ?_) j
          · exfalso
            exact (mem_erase.mp (p.2 i').2).1 (congrArg Subtype.val hj)
          · dsimp only [Fin.cases_succ] at hj
            exact congrArg Fin.succ (p.2.injective (Subtype.ext (Subtype.mk.inj hj))) }
  left_inv X := by
    ext i
    refine Fin.cases rfl (fun i' => rfl) i
  right_inv p := by
    rcases p with ⟨x, Y⟩
    refine Sigma.ext rfl (heq_of_eq ?_)
    ext t
    rfl

theorem embHeadTail_fst {N R : ℕ} {U : Finset (Fin N)} (X : Fin (R + 1) ↪ U) :
    (embHeadTail X).1 = X 0 := rfl

theorem embHeadTail_snd_val {N R : ℕ} {U : Finset (Fin N)} (X : Fin (R + 1) ↪ U) (t : Fin R) :
    ((embHeadTail X).2 t).1 = (X t.succ).1 := rfl

/-- Sum decomposition under `delElem b`: for any `f : (Σ R', Fin R' ↪ U.erase b.1) → ℝ`,
`∑ X : Fin R ↪ U, f (delElem b X)` splits into the `b ∉ im X` sum (`R' = R`) plus `R` times the
`b ∈ im X` sum (`R' = R - 1`). -/
private theorem sum_delElem {N : ℕ} {U : Finset (Fin N)} (b : U)
    (f : (Σ R' : ℕ, Fin R' ↪ (U.erase b.1 : Finset (Fin N))) → ℝ) :
    ∀ R : ℕ,
      ∑ X : Fin R ↪ U, f (delElem b X) =
        (∑ Y : Fin R ↪ (U.erase b.1 : Finset (Fin N)), f ⟨R, Y⟩) +
        (if _hR : 0 < R then
          (R : ℝ) * ∑ Y : Fin (R - 1) ↪ (U.erase b.1 : Finset (Fin N)), f ⟨R - 1, Y⟩
        else 0)
  | 0 => by
    simp only [lt_self_iff_false, ↓reduceDIte, add_zero]
    let e0 : (Fin 0 ↪ U) ≃ (Fin 0 ↪ (U.erase b.1 : Finset (Fin N))) :=
      { toFun := fun _ => ⟨Fin.elim0, fun i => Fin.elim0 i⟩
        invFun := fun _ => ⟨Fin.elim0, fun i => Fin.elim0 i⟩
        left_inv := fun X => by ext i; exact Fin.elim0 i
        right_inv := fun Y => by ext i; exact Fin.elim0 i }
    refine Fintype.sum_equiv e0 _ _ fun X => ?_
    congr 1
    have hno : ¬ ∃ j : Fin 0, X j = b := fun ⟨j, _⟩ => Fin.elim0 j
    dsimp only [delElem]
    rw [dite_eq_right hno]
    refine Sigma.ext rfl (heq_of_eq ?_)
    ext i; exact Fin.elim0 i
  | R + 1 => by
    classical
    simp only [Nat.succ_pos, ↓reduceDIte]
    change ∑ X : Fin (R + 1) ↪ U, f (delElem b X) =
      (∑ Y : Fin (R + 1) ↪ (U.erase b.1 : Finset (Fin N)), f ⟨R + 1, Y⟩) +
      (((R + 1 : ℕ) : ℝ) * ∑ Y : Fin R ↪ (U.erase b.1 : Finset (Fin N)), f ⟨R, Y⟩)
    have hsplit : ∑ X : Fin (R + 1) ↪ U, f (delElem b X) =
        (∑ X ∈ univ.filter (fun X : Fin (R + 1) ↪ U => ¬ ∃ j, X j = b), f (delElem b X)) +
        (∑ X ∈ univ.filter (fun X : Fin (R + 1) ↪ U => ∃ j, X j = b), f (delElem b X)) :=
      (sum_filter_add_sum_filter_not univ (fun X : Fin (R + 1) ↪ U => ∃ j, X j = b)
        (fun X => f (delElem b X))).symm.trans (add_comm _ _)
    rw [hsplit]
    congr 1
    · -- Misses `b` bijects with `Fin (R + 1) ↪ U.erase b.1`
      let eMiss : {X : Fin (R + 1) ↪ U // ¬ ∃ j, X j = b} ≃
          (Fin (R + 1) ↪ (U.erase b.1 : Finset (Fin N))) :=
        { toFun := fun ⟨X, hX⟩ =>
            { toFun := fun t => ⟨(X t).1, mem_erase.mpr ⟨fun hv => hX ⟨t, Subtype.ext hv⟩, (X t).2⟩⟩
              inj' := fun t₁ t₂ h => by
                dsimp only at h
                exact X.injective (Subtype.ext (Subtype.mk.inj h)) }
          invFun := fun Y =>
            ⟨{ toFun := fun t => ⟨(Y t).1, (mem_erase.mp (Y t).2).2⟩
               inj' := fun t₁ t₂ h => by
                 dsimp only at h
                 exact Y.injective (Subtype.ext (Subtype.mk.inj h)) },
              fun ⟨t, ht⟩ => (mem_erase.mp (Y t).2).1 (congrArg Subtype.val ht)⟩
          left_inv := fun ⟨X, _⟩ => by ext t; rfl
          right_inv := fun Y => by ext t; rfl }
      rw [Finset.sum_subtype (univ.filter fun X : Fin (R + 1) ↪ U => ¬ ∃ j, X j = b)
        (p := fun X => ¬ ∃ j, X j = b) (fun _ => by simp)]
      refine Fintype.sum_equiv eMiss _ _ fun ⟨X, hX⟩ => ?_
      congr 1
      dsimp only [delElem]
      rw [dite_eq_right hX]
      rfl
    · -- Hits `b` bijects with `Fin (R + 1) × (Fin R ↪ U.erase b.1)`
      let insEmb (j : Fin (R + 1)) (Y : Fin R ↪ (U.erase b.1 : Finset (Fin N))) :
          Fin (R + 1) ↪ U :=
        { toFun := Fin.insertNth j b fun t => ⟨(Y t).1, (mem_erase.mp (Y t).2).2⟩
          inj' := by
            intro i₁ i₂ h
            by_cases h1 : i₁ = j <;> by_cases h2 : i₂ = j
            · exact h1.trans h2.symm
            · exfalso
              rcases Fin.exists_succAbove_eq h2 with ⟨t₂, rfl⟩
              rw [h1, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] at h
              exact (mem_erase.mp (Y t₂).2).1 (congrArg Subtype.val h).symm
            · exfalso
              rcases Fin.exists_succAbove_eq h1 with ⟨t₁, rfl⟩
              rw [h2, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] at h
              exact (mem_erase.mp (Y t₁).2).1 (congrArg Subtype.val h)
            · rcases Fin.exists_succAbove_eq h1 with ⟨t₁, rfl⟩
              rcases Fin.exists_succAbove_eq h2 with ⟨t₂, rfl⟩
              rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove] at h
              have ht := Y.injective (Subtype.ext (Subtype.mk.inj h))
              rw [ht] }
      have hins_same : ∀ (j : Fin (R + 1)) (Y : Fin R ↪ (U.erase b.1 : Finset (Fin N))),
          insEmb j Y j = b := fun j Y =>
        Fin.insertNth_apply_same (α := fun _ => U) j b
          (fun t => ⟨(Y t).1, (mem_erase.mp (Y t).2).2⟩)
      have hins_succ : ∀ (j : Fin (R + 1)) (Y : Fin R ↪ (U.erase b.1 : Finset (Fin N)))
          (t : Fin R), (insEmb j Y (j.succAbove t)).1 = (Y t).1 := fun j Y t =>
        congrArg Subtype.val
          (Fin.insertNth_apply_succAbove (α := fun _ => U) j b
            (fun t => ⟨(Y t).1, (mem_erase.mp (Y t).2).2⟩) t)
      let eHit : {X : Fin (R + 1) ↪ U // ∃ j, X j = b} ≃
          Fin (R + 1) × (Fin R ↪ (U.erase b.1 : Finset (Fin N))) :=
        { toFun := fun ⟨X, hX⟩ =>
            let j := Classical.choose hX
            ⟨j,
              { toFun := fun t =>
                  ⟨(X (j.succAbove t)).1, mem_erase.mpr
                    ⟨fun hv => Fin.succAbove_ne j t
                      (X.injective ((Subtype.ext hv).trans (Classical.choose_spec hX).symm)),
                      (X (j.succAbove t)).2⟩⟩
                inj' := fun t₁ t₂ h => by
                  dsimp only at h
                  exact Fin.succAbove_right_injective
                    (X.injective (Subtype.ext (Subtype.mk.inj h))) }⟩
          invFun := fun ⟨j, Y⟩ => ⟨insEmb j Y, ⟨j, hins_same j Y⟩⟩
          left_inv := fun ⟨X, hX⟩ => by
            apply Subtype.ext
            ext i
            by_cases hij : i = Classical.choose hX
            · subst hij
              exact congrArg Fin.val
                (congrArg Subtype.val ((hins_same _ _).trans (Classical.choose_spec hX).symm))
            · rcases Fin.exists_succAbove_eq hij with ⟨t, rfl⟩
              exact congrArg Fin.val (hins_succ _ _ t)
          right_inv := fun ⟨j, Y⟩ => by
            have hch : Classical.choose (⟨j, hins_same j Y⟩ : ∃ j', insEmb j Y j' = b) = j :=
              (insEmb j Y).injective
                ((Classical.choose_spec (⟨j, hins_same j Y⟩ : ∃ j', insEmb j Y j' = b)).trans
                  (hins_same j Y).symm)
            apply Prod.ext
            · exact hch
            · ext t
              change ((insEmb j Y)
                ((Classical.choose (⟨j, hins_same j Y⟩ : ∃ j', insEmb j Y j' = b)).succAbove
                  t)).1.val = (Y t).1.val
              rw [hch]
              exact congrArg Fin.val (hins_succ j Y t) }
      have hsub_hit :
          (∑ X ∈ univ.filter (fun X : Fin (R + 1) ↪ U => ∃ j, X j = b), f (delElem b X)) =
          ∑ x : {X : Fin (R + 1) ↪ U // ∃ j, X j = b}, f (delElem b x.1) :=
        Finset.sum_subtype (univ.filter fun X : Fin (R + 1) ↪ U => ∃ j, X j = b)
          (p := fun X => ∃ j, X j = b) (fun _ => by simp) (fun X => f (delElem b X))
      rw [hsub_hit]
      have hsum_eq : ∑ x : {X : Fin (R + 1) ↪ U // ∃ j, X j = b}, f (delElem b x.1) =
          ∑ p : Fin (R + 1) × (Fin R ↪ (U.erase b.1 : Finset (Fin N))), f ⟨R, p.2⟩ := by
        refine Fintype.sum_equiv eHit _ _ fun ⟨X, hX⟩ => ?_
        congr 1
        dsimp only [delElem, eHit]
        rw [dite_eq_left hX]
        refine Sigma.ext rfl (heq_of_eq ?_)
        ext t
        rfl
      rw [hsum_eq, Fintype.sum_prod_type]
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

/-! #### Abstract Simulation and Exact Supermartingale Bound for Theorem 18 -/

/-- Abstract post-Alice simulation of `sqrtSpaceOracleStrategy` in the matching phase, returning
`true` iff Alice loses (`.aliceLost`). When `2 * m ≤ K` (equivalently `m ≤ k` for `2*k + 1 ≤ N`),
Alice switches to Lemma 17 recovery and never loses (`false`). -/
@[expose]
noncomputable def sqrtSimFails {N : ℕ} (K : ℕ) (B : BobStrategy N) :
    ℕ → ∀ (U : Finset (Fin N)),
      List (Fin N) → (w : U) →
      TauCeti.PerfectMatching (U.erase w.1 : Finset (Fin N)) →
      {R : ℕ} → (Fin R ↪ U) → Bool
  | 0, _, _, _, _, _, _ => false
  | m + 1, U, hist, w, M_rest, R, X =>
    if 2 * (m + 1) ≤ K then
      false
    else
      let b := B hist
      if hbU : b ∈ U then
        if hbw : b = w.1 then
          -- Bob hit the poison element `w`: delete `b` from `X` and pick its first element.
          let ⟨R₁, X₁⟩ := delElem ⟨b, hbU⟩ X
          match R₁, X₁ with
          | 0, _ => true
          | R₂ + 1, X₁' =>
            let ⟨x, X₂⟩ := embHeadTail X₁'
            have hUw : U.erase w.1 = U.erase b := by rw [hbw]
            let x_in : (U.erase w.1 : Finset (Fin N)) := ⟨x.1, hUw.symm ▸ x.2⟩
            let dec := pmDecompSubset x_in M_rest
            let w'_sub := dec.1
            have hw'mem : w'_sub.1 ∈ (U.erase b).erase x.1 := by
              have h := mem_erase.mp w'_sub.2
              exact mem_erase.mpr ⟨h.1, by rw [← hUw]; exact h.2⟩
            let w' : ((U.erase b).erase x.1 : Finset (Fin N)) := ⟨w'_sub.1, hw'mem⟩
            let M_sub := dec.2
            let e_rot : (((U.erase w.1).erase x.1).erase w'_sub.1 : Finset (Fin N)) ≃
                (((U.erase b).erase x.1).erase w'.1 : Finset (Fin N)) :=
              { toFun := fun z => ⟨z.1, by
                  have h1 := mem_erase.mp z.2
                  have h2 := mem_erase.mp h1.2
                  have h3 := mem_erase.mp h2.2
                  exact mem_erase.mpr ⟨h1.1, mem_erase.mpr ⟨h2.1,
                    mem_erase.mpr ⟨fun h => h3.1 (h.trans hbw), h3.2⟩⟩⟩⟩
                invFun := fun z => ⟨z.1, by
                  have h1 := mem_erase.mp z.2
                  have h2 := mem_erase.mp h1.2
                  have h3 := mem_erase.mp h2.2
                  exact mem_erase.mpr ⟨h1.1, mem_erase.mpr ⟨h2.1,
                    mem_erase.mpr ⟨fun h => h3.1 (h.trans hbw.symm), h3.2⟩⟩⟩⟩
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl }
            sqrtSimFails K B m ((U.erase b).erase x.1) (hist ++ [b] ++ [x.1]) w'
              (TauCeti.PerfectMatching.congr e_rot M_sub) X₂
        else
          -- Bob avoided `w`! Alice replies with `a = M_rest(b)`, removing `{b, a}`.
          let b_in : (U.erase w.1 : Finset (Fin N)) := ⟨b, mem_erase.mpr ⟨hbw, hbU⟩⟩
          let dec := pmDecompSubset b_in M_rest
          let a_sub := dec.1
          have ha_ne_b : a_sub.1 ≠ b := (mem_erase.mp a_sub.2).1
          have ha_ne_w : a_sub.1 ≠ w.1 := (mem_erase.mp (mem_erase.mp a_sub.2).2).1
          have haU : a_sub.1 ∈ U := (mem_erase.mp (mem_erase.mp a_sub.2).2).2
          let a_in_Ub : (U.erase b : Finset (Fin N)) := ⟨a_sub.1, mem_erase.mpr ⟨ha_ne_b, haU⟩⟩
          let ⟨R₁, X₁⟩ := delElem ⟨b, hbU⟩ X
          let ⟨R₂, X₂⟩ := delElem a_in_Ub X₁
          let w' : ((U.erase b).erase a_sub.1 : Finset (Fin N)) :=
            ⟨w.1, mem_erase.mpr ⟨ha_ne_w.symm, mem_erase.mpr ⟨Ne.symm hbw, w.2⟩⟩⟩
          let M' := TauCeti.PerfectMatching.congr (eraseRotateEquiv U w.1 b a_sub.1) dec.2
          sqrtSimFails K B m ((U.erase b).erase a_sub.1) (hist ++ [b] ++ [a_sub.1]) w' M' X₂
      else
        false

private theorem pm_congr_id_eq {N : ℕ} {V : Finset (Fin N)}
    (e : (V : Finset (Fin N)) ≃ (V : Finset (Fin N)))
    (he : ∀ z : V, (e z).1 = z.1) (M : TauCeti.PerfectMatching V) :
    TauCeti.PerfectMatching.congr e M = M := by
  have h : e = Equiv.refl V := Equiv.ext fun z => Subtype.ext (he z)
  subst h; exact Subtype.ext (Equiv.ext fun z => by simp)

theorem sqrtSimFails_succ_hit_zero_eq {N : ℕ} (K : ℕ) (B : BobStrategy N) (m : ℕ)
    (U : Finset (Fin N)) (hist : List (Fin N)) (w : U)
    (M_rest : TauCeti.PerfectMatching (U.erase w.1 : Finset (Fin N))) {R : ℕ} (X : Fin R ↪ U)
    (hstop : ¬ 2 * (m + 1) ≤ K) (hbU : B hist ∈ U) (hbw : B hist = w.1)
    {X₁ : Fin 0 ↪ (U.erase (B hist) : Finset (Fin N))} (hdel : delElem ⟨B hist, hbU⟩ X = ⟨0, X₁⟩) :
    sqrtSimFails K B (m + 1) U hist w M_rest X = true := by
  rw [sqrtSimFails]; simp only [hstop, ↓reduceIte, hbU, ↓reduceDIte]; split_ifs; rw [hdel]

theorem sqrtSimFails_succ_hit_succ_eq {N : ℕ} (K : ℕ) (B : BobStrategy N) (m : ℕ)
    (U : Finset (Fin N)) (hist : List (Fin N)) (hbU : B hist ∈ U)
    (M_rest : TauCeti.PerfectMatching (U.erase (B hist) : Finset (Fin N)))
    {R R₂ : ℕ} (X : Fin R ↪ U) (hstop : ¬ 2 * (m + 1) ≤ K)
    {X₁ : Fin (R₂ + 1) ↪ (U.erase (B hist) : Finset (Fin N))}
    (hdel : delElem ⟨B hist, hbU⟩ X = ⟨R₂ + 1, X₁⟩) :
    let dec := pmDecompSubset (embHeadTail X₁).1 M_rest
    sqrtSimFails K B (m + 1) U hist ⟨B hist, hbU⟩ M_rest X =
      sqrtSimFails K B m ((U.erase (B hist)).erase (embHeadTail X₁).1.1)
        (hist ++ [B hist] ++ [(embHeadTail X₁).1.1]) dec.1 dec.2 (embHeadTail X₁).2 := by
  rw [sqrtSimFails]; simp only [hstop, ↓reduceIte, hbU, ↓reduceDIte]
  rw [hdel]; dsimp only; rw [pm_congr_id_eq _ (fun _ => rfl)]

theorem sqrtSimFails_succ_miss_eq {N : ℕ} (K : ℕ) (B : BobStrategy N) (m : ℕ)
    (U : Finset (Fin N)) (hist : List (Fin N)) (w : U)
    (M_rest : TauCeti.PerfectMatching (U.erase w.1 : Finset (Fin N))) {R : ℕ} (X : Fin R ↪ U)
    (hstop : ¬ 2 * (m + 1) ≤ K) (hbU : B hist ∈ U) (hbw : B hist ≠ w.1) :
    let dec := pmDecompSubset ⟨B hist, mem_erase.mpr ⟨hbw, hbU⟩⟩ M_rest
    let a_Ub : (U.erase (B hist) : Finset (Fin N)) := ⟨dec.1.1, mem_erase.mpr
      ⟨(mem_erase.mp dec.1.2).1, (mem_erase.mp (mem_erase.mp dec.1.2).2).2⟩⟩
    let w' : ((U.erase (B hist)).erase dec.1.1 : Finset (Fin N)) := ⟨w.1, mem_erase.mpr
      ⟨(mem_erase.mp (mem_erase.mp dec.1.2).2).1.symm, mem_erase.mpr ⟨hbw.symm, w.2⟩⟩⟩
    sqrtSimFails K B (m + 1) U hist w M_rest X =
      sqrtSimFails K B m ((U.erase (B hist)).erase dec.1.1) (hist ++ [B hist] ++ [dec.1.1]) w'
        (TauCeti.PerfectMatching.congr (eraseRotateEquiv U w.1 (B hist) dec.1.1) dec.2)
        (delElem a_Ub (delElem ⟨B hist, hbU⟩ X).2).2 := by
  rw [sqrtSimFails]; simp only [hstop, ↓reduceIte, hbU, ↓reduceDIte, hbw]

/-- Supermartingale product factor `P(k, m) = ∏ j ∈ Ico k m, (1 + k / ((2*j + 3) * (2*j + 1 - k)))`.
-/
noncomputable def supermartingaleProd (k m : ℕ) : ℝ :=
  ∏ j ∈ Ico k m, (1 + (k : ℝ) / (((2 * j + 3 : ℕ) : ℝ) * ((2 * j + 1 - k : ℕ) : ℝ)))

theorem supermartingaleProd_ge_one (k m : ℕ) : 1 ≤ supermartingaleProd k m := by
  dsimp only [supermartingaleProd]
  refine Finset.one_le_prod₀ fun j _ => ?_
  have : 0 ≤ (k : ℝ) / (((2 * j + 3 : ℕ) : ℝ) * ((2 * j + 1 - k : ℕ) : ℝ)) := by positivity
  linarith

private theorem supermartingaleProd_succ {k m : ℕ} (hkm : k ≤ m) :
    supermartingaleProd k (m + 1) =
      supermartingaleProd k m *
        (1 + (k : ℝ) / (((2 * m + 3 : ℕ) : ℝ) * ((2 * m + 1 - k : ℕ) : ℝ))) := by
  dsimp only [supermartingaleProd]
  rw [Finset.prod_Ico_succ_top hkm]

/-- Upper bound `supermartingaleProd k m ≤ 2` for all `k, m : ℕ` via telescoping and
`exp (1/2) ≤ 2`. -/
theorem supermartingaleProd_le_two (k m : ℕ) : supermartingaleProd k m ≤ 2 := by
  have h1 : supermartingaleProd k m ≤
      Real.exp (∑ j ∈ Ico k m, (k : ℝ) / (((2 * j + 3 : ℕ) : ℝ) * ((2 * j + 1 - k : ℕ) : ℝ))) := by
    dsimp only [supermartingaleProd]
    rw [Real.exp_sum]
    refine Finset.prod_le_prod₀ (fun j _ => by positivity) fun j _ => ?_
    rw [add_comm]
    exact Real.add_one_le_exp _
  have h2 : ∑ j ∈ Ico k m, (k : ℝ) / (((2 * j + 3 : ℕ) : ℝ) * ((2 * j + 1 - k : ℕ) : ℝ)) ≤
      1 / 2 := by
    by_cases hkm : k < m
    · have hterm : ∀ j ∈ Ico k m,
          (k : ℝ) / (((2 * j + 3 : ℕ) : ℝ) * ((2 * j + 1 - k : ℕ) : ℝ)) ≤
            (k : ℝ) * (1 / ((2 * j + 1 : ℕ) : ℝ) - 1 / ((2 * j + 3 : ℕ) : ℝ)) := by
        intro j hj
        have hkj : k ≤ j := (mem_Ico.mp hj).1
        have hdiff : 1 / ((2 * j + 1 : ℕ) : ℝ) - 1 / ((2 * j + 3 : ℕ) : ℝ) =
            2 / (((2 * j + 1 : ℕ) : ℝ) * ((2 * j + 3 : ℕ) : ℝ)) := by
          have hp1 : (0 : ℝ) < ((2 * j + 1 : ℕ) : ℝ) := by positivity
          have hp3 : (0 : ℝ) < ((2 * j + 3 : ℕ) : ℝ) := by positivity
          field_simp
          push_cast
          ring
        rw [hdiff, mul_div_assoc', mul_comm (k : ℝ) 2]
        have hpos_a : (0 : ℝ) < ((2 * j + 3 : ℕ) : ℝ) := by positivity
        have hpos_b : (0 : ℝ) < ((2 * j + 1 - k : ℕ) : ℝ) := by
          have : 0 < 2 * j + 1 - k := by omega
          exact_mod_cast this
        have hpos_c : (0 : ℝ) < ((2 * j + 1 : ℕ) : ℝ) := by positivity
        rw [div_le_div_iff₀ (mul_pos hpos_a hpos_b) (mul_pos hpos_c hpos_a)]
        have h2le : ((2 * j + 1 : ℕ) : ℝ) ≤ 2 * ((2 * j + 1 - k : ℕ) : ℝ) := by
          have : 2 * j + 1 ≤ 2 * (2 * j + 1 - k) := by omega
          exact_mod_cast this
        nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hpos_a.le]
      have htele : ∑ j ∈ Ico k m,
            ((k : ℝ) * (1 / ((2 * j + 1 : ℕ) : ℝ) - 1 / ((2 * j + 3 : ℕ) : ℝ))) =
          (k : ℝ) * (1 / ((2 * k + 1 : ℕ) : ℝ) - 1 / ((2 * m + 1 : ℕ) : ℝ)) := by
        rw [← mul_sum]
        congr 1
        have hsum := Finset.sum_Ico_sub (f := fun j => -(1 / ((2 * j + 1 : ℕ) : ℝ))) hkm.le
        have hrew : ∀ j ∈ Ico k m,
            1 / ((2 * j + 1 : ℕ) : ℝ) - 1 / ((2 * j + 3 : ℕ) : ℝ) =
              -(1 / ((2 * (j + 1) + 1 : ℕ) : ℝ)) - (-(1 / ((2 * j + 1 : ℕ) : ℝ))) := by
          intro j _
          have : 2 * (j + 1) + 1 = 2 * j + 3 := by omega
          rw [this]; ring
        rw [sum_congr rfl hrew, hsum]
        ring
      calc ∑ j ∈ Ico k m, (k : ℝ) / (((2 * j + 3 : ℕ) : ℝ) * ((2 * j + 1 - k : ℕ) : ℝ))
          ≤ ∑ j ∈ Ico k m, (k : ℝ) * (1 / ((2 * j + 1 : ℕ) : ℝ) - 1 / ((2 * j + 3 : ℕ) : ℝ)) :=
            sum_le_sum hterm
        _ = (k : ℝ) * (1 / ((2 * k + 1 : ℕ) : ℝ) - 1 / ((2 * m + 1 : ℕ) : ℝ)) := htele
        _ ≤ (k : ℝ) * (1 / ((2 * k + 1 : ℕ) : ℝ)) := by
            refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg k)
            have : (0 : ℝ) ≤ 1 / ((2 * m + 1 : ℕ) : ℝ) := by positivity
            linarith
        _ ≤ 1 / 2 := by
            rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
            push_cast
            linarith
    · have hempty : Ico k m = ∅ := Ico_eq_empty hkm
      rw [hempty, sum_empty]
      norm_num
  have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 ≤ (2 : ℝ) ^ 2 := by
      rw [← Real.exp_nat_mul]
      norm_num
      linarith [Real.exp_one_lt_d9]
    exact le_of_sq_le_sq hsq (by norm_num)
  exact h1.trans ((Real.exp_le_exp.mpr h2).trans hexp_half)

/-- Algebraic lemma for Case 1 (`w ≠ b`): for `u ≥ 2`, `0 < q' < 1`, `δ = 1 / q' - 1`, and
`R ≤ u`:
`(u - R)*(u - R - 1)*q'^R + 2*R*(u - R)*q'^(R - 1) + R*(R - 1)*q'^(R - 2)` is bounded by
`u*(u - 1) * (q' * (1 + 2*δ/u))^R`. -/
private theorem case1_alg_bound {u R : ℕ} {q' : ℝ} (hu : 2 ≤ u) (hRu : R ≤ u)
    (hq'0 : 0 < q') (hq'1 : q' ≤ 1) :
    let δ : ℝ := q'⁻¹ - 1
    ((u - R : ℕ) : ℝ) * ((u - R - 1 : ℕ) : ℝ) * q' ^ R +
      (if 1 ≤ R then 2 * (R : ℝ) * ((u - R : ℕ) : ℝ) * q' ^ (R - 1) else 0) +
      (if 2 ≤ R then (R : ℝ) * ((R - 1 : ℕ) : ℝ) * q' ^ (R - 2) else 0) ≤
    (u : ℝ) * ((u - 1 : ℕ) : ℝ) * (q' * (1 + 2 * δ / (u : ℝ))) ^ R := by
  intro δ
  have hδ : 0 ≤ δ := by
    dsimp only [δ]
    have : 1 ≤ q'⁻¹ := (one_le_inv₀ hq'0).mpr hq'1
    linarith
  have hu_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (by omega : 0 < u)
  have hu1_pos : (0 : ℝ) < ((u - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < u - 1)
  rcases R with _ | _ | R'
  · -- R = 0
    simp only [Nat.sub_zero, pow_zero, mul_one, show ¬ 1 ≤ 0 by omega, ↓reduceIte,
      show ¬ 2 ≤ 0 by omega, add_zero]
    exact le_rfl
  · -- R = 1
    simp only [le_refl, ↓reduceIte, Nat.sub_self, pow_zero, mul_one,
      show ¬ 2 ≤ 1 by omega, add_zero]
    have hu1 : ((u - 1 : ℕ) : ℝ) = (u : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hu2 : ((u - 1 - 1 : ℕ) : ℝ) = (u : ℝ) - 2 := by
      rw [Nat.sub_sub, Nat.cast_sub hu]; norm_num
    rw [pow_one, Nat.cast_one, mul_one, hu1, hu2]
    have hqδ : q' * δ = 1 - q' := by
      dsimp only [δ]; field_simp
    have hcalc : (u : ℝ) * ((u : ℝ) - 1) * (q' * (1 + 2 * δ / (u : ℝ))) =
        ((u : ℝ) - 1) * ((u : ℝ) - 2) * q' + 2 * ((u : ℝ) - 1) := by
      have : (u : ℝ) * (q' * (1 + 2 * δ / (u : ℝ))) = (u : ℝ) * q' + 2 * (q' * δ) := by
        field_simp
      calc (u : ℝ) * ((u : ℝ) - 1) * (q' * (1 + 2 * δ / (u : ℝ)))
          = ((u : ℝ) - 1) * ((u : ℝ) * (q' * (1 + 2 * δ / (u : ℝ)))) := by ring
        _ = ((u : ℝ) - 1) * ((u : ℝ) * q' + 2 * (q' * δ)) := by rw [this]
        _ = ((u : ℝ) - 1) * ((u : ℝ) * q' + 2 * (1 - q')) := by rw [hqδ]
        _ = ((u : ℝ) - 1) * ((u : ℝ) - 2) * q' + 2 * ((u : ℝ) - 1) := by ring
    linarith
  · -- R = R' + 2 ≥ 2
    set R := R' + 2
    have h1 : 1 ≤ R := by omega
    have h2 : 2 ≤ R := by omega
    simp only [h1, h2, ↓reduceIte]
    have hq_inv : 1 + δ = q'⁻¹ := by dsimp only [δ]; ring
    have hpow1 : q' ^ (R - 1) = q' ^ R * (1 + δ) := by
      have hR : q' ^ R = q' ^ (R - 1) * q' := by
        rw [← pow_succ, Nat.sub_add_cancel h1]
      rw [hq_inv, hR]
      field_simp
    have hpow2 : q' ^ (R - 2) = q' ^ R * (1 + δ) ^ 2 := by
      have hR : q' ^ R = q' ^ (R - 2) * q' ^ 2 := by
        rw [← pow_add, Nat.sub_add_cancel h2]
      rw [hq_inv, hR, sq, sq]
      field_simp
    have huR : ((u - R : ℕ) : ℝ) = (u : ℝ) - (R : ℝ) := Nat.cast_sub hRu
    have hu1 : ((u - 1 : ℕ) : ℝ) = (u : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ u), Nat.cast_one]
    have hR1 : ((R - 1 : ℕ) : ℝ) = (R : ℝ) - 1 := by
      rw [Nat.cast_sub h1, Nat.cast_one]
    have hprod_uR : ((u - R : ℕ) : ℝ) * ((u - R - 1 : ℕ) : ℝ) =
        ((u : ℝ) - (R : ℝ)) * ((u : ℝ) - (R : ℝ) - 1) := by
      by_cases hlt : R < u
      · rw [huR, Nat.sub_sub, Nat.cast_sub (by omega)]; push_cast; ring
      · have heq : u = R := by omega
        subst heq; simp
    have hlhs :
        ((u - R : ℕ) : ℝ) * ((u - R - 1 : ℕ) : ℝ) * q' ^ R +
          2 * (R : ℝ) * ((u - R : ℕ) : ℝ) * q' ^ (R - 1) +
          (R : ℝ) * ((R - 1 : ℕ) : ℝ) * q' ^ (R - 2) =
        q' ^ R * ((u : ℝ) * ((u - 1 : ℕ) : ℝ) +
          2 * (R : ℝ) * ((u - 1 : ℕ) : ℝ) * δ +
          (R : ℝ) * ((R - 1 : ℕ) : ℝ) * δ ^ 2) := by
      rw [hpow1, hpow2, hprod_uR, huR, hu1, hR1]
      ring
    rw [hlhs, mul_pow]
    have hbinom : 1 + (R : ℝ) * (2 * δ / (u : ℝ)) +
        ((R.choose 2 : ℕ) : ℝ) * (2 * δ / (u : ℝ)) ^ 2 ≤ (1 + 2 * δ / (u : ℝ)) ^ R := by
      have hx : 0 ≤ 2 * δ / (u : ℝ) := by positivity
      rw [add_comm (1 : ℝ) (2 * δ / (u : ℝ)), add_pow]
      have hsub : ({0, 1, 2} : Finset ℕ) ⊆ range (R + 1) := by
        intro t ht
        simp only [mem_insert, mem_singleton] at ht
        rw [mem_range]
        omega
      calc 1 + (R : ℝ) * (2 * δ / (u : ℝ)) + ((R.choose 2 : ℕ) : ℝ) * (2 * δ / (u : ℝ)) ^ 2
          = ∑ t ∈ ({0, 1, 2} : Finset ℕ),
              (2 * δ / (u : ℝ)) ^ t * (1 : ℝ) ^ (R - t) * (R.choose t : ℝ) := by
            rw [sum_insert (by decide), sum_insert (by decide), sum_singleton]
            simp only [pow_zero, one_pow, Nat.choose_zero_right, Nat.cast_one, mul_one,
              pow_one, Nat.choose_one_right]
            ring
        _ ≤ ∑ t ∈ range (R + 1),
              (2 * δ / (u : ℝ)) ^ t * (1 : ℝ) ^ (R - t) * (R.choose t : ℝ) :=
            sum_le_sum_of_subset_of_nonneg hsub fun t _ _ => by positivity
    have hch2 : ((R.choose 2 : ℕ) : ℝ) = (R : ℝ) * ((R - 1 : ℕ) : ℝ) / 2 := by
      have hnat : 2 * R.choose 2 = R * (R - 1) := by
        rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self R).two_dvd]
      have hcast : (2 : ℝ) * ((R.choose 2 : ℕ) : ℝ) = (R : ℝ) * ((R - 1 : ℕ) : ℝ) := by
        exact_mod_cast hnat
      linarith
    have hcoef : (R : ℝ) * ((R - 1 : ℕ) : ℝ) * δ ^ 2 ≤
        (u : ℝ) * ((u - 1 : ℕ) : ℝ) * (((R.choose 2 : ℕ) : ℝ) * (2 * δ / (u : ℝ)) ^ 2) := by
      rw [hch2]
      have hcalc : (u : ℝ) * ((u - 1 : ℕ) : ℝ) *
          ((R : ℝ) * ((R - 1 : ℕ) : ℝ) / 2 * (2 * δ / (u : ℝ)) ^ 2) =
          (2 * ((u - 1 : ℕ) : ℝ) / (u : ℝ)) * ((R : ℝ) * ((R - 1 : ℕ) : ℝ) * δ ^ 2) := by
        field_simp
      rw [hcalc]
      have hge1 : 1 ≤ 2 * ((u - 1 : ℕ) : ℝ) / (u : ℝ) := by
        rw [one_le_div hu_pos, hu1]
        have : (2 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu
        linarith
      nlinarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) R)
        (Nat.cast_nonneg (α := ℝ) (R - 1))) (sq_nonneg δ)]
    have hmid : (u : ℝ) * ((u - 1 : ℕ) : ℝ) +
          2 * (R : ℝ) * ((u - 1 : ℕ) : ℝ) * δ +
          (R : ℝ) * ((R - 1 : ℕ) : ℝ) * δ ^ 2 ≤
        (u : ℝ) * ((u - 1 : ℕ) : ℝ) *
          (1 + (R : ℝ) * (2 * δ / (u : ℝ)) + ((R.choose 2 : ℕ) : ℝ) * (2 * δ / (u : ℝ)) ^ 2) := by
      have hlin : (u : ℝ) * ((u - 1 : ℕ) : ℝ) * ((R : ℝ) * (2 * δ / (u : ℝ))) =
          2 * (R : ℝ) * ((u - 1 : ℕ) : ℝ) * δ := by
        field_simp
      nlinarith [hcoef]
    have hfinal := hmid.trans (mul_le_mul_of_nonneg_left hbinom (mul_nonneg hu_pos.le hu1_pos.le))
    calc q' ^ R * ((u : ℝ) * ((u - 1 : ℕ) : ℝ) +
          2 * (R : ℝ) * ((u - 1 : ℕ) : ℝ) * δ +
          (R : ℝ) * ((R - 1 : ℕ) : ℝ) * δ ^ 2)
        ≤ q' ^ R * ((u : ℝ) * ((u - 1 : ℕ) : ℝ) * (1 + 2 * δ / (u : ℝ)) ^ R) :=
          mul_le_mul_of_nonneg_left hfinal (pow_nonneg hq'0.le R)
      _ = (u : ℝ) * ((u - 1 : ℕ) : ℝ) * (q' ^ R * (1 + 2 * δ / (u : ℝ)) ^ R) := by ring

/-- Exact identity `q' * (1 + 2 * (q'⁻¹ - 1) / u) = q` where `q = 1 - k / u` and
`q' = 1 - k / (u - 2)`. -/
private theorem q'_mul_eq_q {k u : ℕ} (hu : 2 * k + 3 ≤ u) :
    let q' : ℝ := 1 - (k : ℝ) / ((u - 2 : ℕ) : ℝ)
    q' * (1 + 2 * (q'⁻¹ - 1) / (u : ℝ)) = 1 - (k : ℝ) / (u : ℝ) := by
  intro q'
  have hu_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (by omega : 0 < u)
  have hu2_pos : (0 : ℝ) < ((u - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < u - 2)
  have hu2_cast : ((u - 2 : ℕ) : ℝ) = (u : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega : 2 ≤ u)]; norm_num
  have hq'_pos : 0 < q' := by
    dsimp only [q']
    rw [sub_pos, div_lt_one hu2_pos]
    exact_mod_cast (by omega : k < u - 2)
  have hq'_ne : q' ≠ 0 := hq'_pos.ne'
  calc q' * (1 + 2 * (q'⁻¹ - 1) / (u : ℝ))
      = q' + 2 * (q' * (q'⁻¹ - 1)) / (u : ℝ) := by ring
    _ = q' + 2 * (1 - q') / (u : ℝ) := by rw [mul_sub, mul_inv_cancel₀ hq'_ne, mul_one]
    _ = 1 - (k : ℝ) / (u : ℝ) := by
        dsimp only [q']
        rw [hu2_cast]
        have hu2_ne : (u : ℝ) - 2 ≠ 0 := by rw [← hu2_cast]; exact hu2_pos.ne'
        field_simp
        ring

/-- Algebraic lemma for Case 2 (`w = b`): for `u ≥ 2`, `1 ≤ R ≤ u`, `0 < q' ≤ 1`, and
`δ = q'⁻¹ - 1`,
`(u - R) * q'^(R - 1) + R * q'^(R - 2) ≤ u * q'⁻¹ * (q' * (1 + 2 * δ / u)) ^ R`. -/
private theorem case2_alg_bound {u R : ℕ} {q' : ℝ} (hu : 2 ≤ u) (hR1 : 1 ≤ R) (hRu : R ≤ u)
    (hq'0 : 0 < q') (hq'1 : q' ≤ 1) :
    let δ : ℝ := q'⁻¹ - 1
    ((u - R : ℕ) : ℝ) * q' ^ (R - 1) + (R : ℝ) * q' ^ (R - 2) ≤
      (u : ℝ) * q'⁻¹ * (q' * (1 + 2 * δ / (u : ℝ))) ^ R := by
  intro δ
  have hδ : 0 ≤ δ := by
    dsimp only [δ]
    have : 1 ≤ q'⁻¹ := (one_le_inv₀ hq'0).mpr hq'1
    linarith
  have hu_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (by omega : 0 < u)
  rcases eq_or_lt_of_le hR1 with rfl | hR2
  · simp only [pow_zero, mul_one, show (1 : ℕ) - 2 = 0 by rfl, Nat.cast_one, pow_one]
    have hu1 : ((u - 1 : ℕ) : ℝ) = (u : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ u), Nat.cast_one]
    rw [hu1]
    have hcalc : (u : ℝ) * q'⁻¹ * (q' * (1 + 2 * δ / (u : ℝ))) = (u : ℝ) + 2 * δ := by
      field_simp
    linarith
  · have h2le : 2 ≤ R := by omega
    have hq_inv : 1 + δ = q'⁻¹ := by dsimp only [δ]; ring
    have hpow1 : q' ^ (R - 1) = q'⁻¹ * q' ^ R := by
      have hR : q' ^ R = q' ^ (R - 1) * q' := by
        rw [← pow_succ, Nat.sub_add_cancel hR1]
      rw [hR]
      field_simp
    have hpow2 : q' ^ (R - 2) = q'⁻¹ * q' ^ R * (1 + δ) := by
      have hR : q' ^ R = q' ^ (R - 2) * q' ^ 2 := by
        rw [← pow_add, Nat.sub_add_cancel h2le]
      rw [hq_inv, hR, sq]
      field_simp
    have huR : ((u - R : ℕ) : ℝ) = (u : ℝ) - (R : ℝ) := Nat.cast_sub hRu
    have hlhs : ((u - R : ℕ) : ℝ) * q' ^ (R - 1) + (R : ℝ) * q' ^ (R - 2) =
        (u : ℝ) * q'⁻¹ * q' ^ R * (1 + (R : ℝ) * δ / (u : ℝ)) := by
      rw [hpow1, hpow2, huR]
      field_simp
      ring
    rw [hlhs, mul_pow, ← mul_assoc]
    have hbern : 1 + (R : ℝ) * (2 * δ / (u : ℝ)) ≤ (1 + 2 * δ / (u : ℝ)) ^ R := by
      have hx : 0 ≤ 2 * δ / (u : ℝ) := by positivity
      rw [add_comm (1 : ℝ) (2 * δ / (u : ℝ)), add_pow]
      have hsub : ({0, 1} : Finset ℕ) ⊆ range (R + 1) := by
        intro t ht
        simp only [mem_insert, mem_singleton] at ht
        rw [mem_range]
        omega
      calc 1 + (R : ℝ) * (2 * δ / (u : ℝ))
          = ∑ t ∈ ({0, 1} : Finset ℕ),
              (2 * δ / (u : ℝ)) ^ t * (1 : ℝ) ^ (R - t) * (R.choose t : ℝ) := by
            rw [sum_insert (by decide), sum_singleton]
            simp only [pow_zero, one_pow, Nat.choose_zero_right, Nat.cast_one, mul_one,
              pow_one, Nat.choose_one_right]
            ring
        _ ≤ ∑ t ∈ range (R + 1),
              (2 * δ / (u : ℝ)) ^ t * (1 : ℝ) ^ (R - t) * (R.choose t : ℝ) :=
            sum_le_sum_of_subset_of_nonneg hsub fun t _ _ => by positivity
    have hstep : 1 + (R : ℝ) * δ / (u : ℝ) ≤ (1 + 2 * δ / (u : ℝ)) ^ R := by
      have : (R : ℝ) * δ / (u : ℝ) ≤ (R : ℝ) * (2 * δ / (u : ℝ)) := by
        have hnn : 0 ≤ (R : ℝ) * δ / (u : ℝ) := by positivity
        linarith [show (R : ℝ) * (2 * δ / (u : ℝ)) = 2 * ((R : ℝ) * δ / (u : ℝ)) by ring]
      linarith
    exact mul_le_mul_of_nonneg_left hstep (by positivity)

private theorem descFactorial_sub_two_mul {u R : ℕ} (hu : 2 ≤ u) (hR : 2 ≤ R) :
    u * (u - 1) * (u - 2).descFactorial (R - 2) = u.descFactorial R := by
  obtain ⟨u', rfl⟩ : ∃ u', u = u' + 2 := ⟨u - 2, by omega⟩
  obtain ⟨R', rfl⟩ : ∃ R', R = R' + 2 := ⟨R - 2, by omega⟩
  have h1 : u' + 2 - 1 = u' + 1 := by omega
  have h2 : u' + 2 - 2 = u' := by omega
  have h3 : R' + 2 - 2 = R' := by omega
  rw [h1, h2, h3, Nat.succ_descFactorial_succ, Nat.succ_descFactorial_succ, mul_assoc]

private theorem descFactorial_sub_one_mul {u R : ℕ} (hu : 2 ≤ u) (hR1 : 1 ≤ R) (hRu : R ≤ u) :
    u * (u - 1) * (u - 2).descFactorial (R - 1) = u.descFactorial R * (u - R) := by
  rcases eq_or_lt_of_le hR1 with rfl | hR2
  · simp
  · have h2 : 2 ≤ R := by omega
    have hstep : (u - 2).descFactorial (R - 1) =
        (u - R) * (u - 2).descFactorial (R - 2) := by
      rw [show R - 1 = (R - 2) + 1 by omega, Nat.descFactorial_succ]
      congr 1
      omega
    rw [hstep, ← mul_assoc, mul_comm (u * (u - 1)) (u - R), mul_assoc,
      descFactorial_sub_two_mul hu h2, mul_comm]

private theorem descFactorial_zero_mul {u R : ℕ} (hu : 2 ≤ u) (hRu : R ≤ u) :
    u * (u - 1) * (u - 2).descFactorial R = u.descFactorial R * (u - R) * (u - R - 1) := by
  rcases eq_or_ne R 0 with rfl | hR0
  · simp
  · have hR1 : 1 ≤ R := Nat.pos_of_ne_zero hR0
    have hstep : (u - 2).descFactorial R = (u - R - 1) * (u - 2).descFactorial (R - 1) := by
      rw [show R = (R - 1) + 1 by omega, Nat.descFactorial_succ]
      congr 1
      omega
    rw [hstep, ← mul_assoc, mul_comm (u * (u - 1)) (u - R - 1), mul_assoc,
      descFactorial_sub_one_mul hu hR1 hRu, mul_comm]

/-- Helper for counting `sqrtSimFails` as a real sum of indicators over `(w, M_rest)` and `X`. -/
private noncomputable def failInd {N : ℕ} (K : ℕ) (B : BobStrategy N) (m : ℕ)
    (U : Finset (Fin N)) (hist : List (Fin N)) (w : U)
    (M_rest : TauCeti.PerfectMatching (U.erase w.1 : Finset (Fin N))) {R : ℕ}
    (X : Fin R ↪ U) : ℝ :=
  if sqrtSimFails K B m U hist w M_rest X = true then 1 else 0

private theorem card_filter_sqrtSimFails_eq_sum {N : ℕ} (K : ℕ) (B : BobStrategy N) (m : ℕ)
    (U : Finset (Fin N)) (hist : List (Fin N)) (R : ℕ) :
    ((univ.filter fun t :
        ((w : U) × TauCeti.PerfectMatching (U.erase w.1 : Finset (Fin N))) × (Fin R ↪ U) =>
          sqrtSimFails K B m U hist t.1.1 t.1.2 t.2 = true).card : ℝ) =
      ∑ p : (w : U) × TauCeti.PerfectMatching (U.erase w.1 : Finset (Fin N)),
        ∑ X : Fin R ↪ U, failInd K B m U hist p.1 p.2 X := by
  rw [← Fintype.sum_prod_type', ← sum_boole]
  rfl

/-- Shared arithmetic bounds for the inductive step of `sqrtSimFails_card_le`. -/
private theorem sqrtSimFails_step_arith {k m : ℕ} (hkm : k ≤ m) :
    let u := 2 * m + 3
    let q' : ℝ := 1 - (k : ℝ) / ((2 * m + 1 : ℕ) : ℝ)
    let q : ℝ := 1 - (k : ℝ) / (u : ℝ)
    2 * k + 3 ≤ u ∧ 0 < q' ∧ q' ≤ 1 ∧ 0 < q ∧ 0 < supermartingaleProd k m ∧
      q' * (1 + 2 * (q'⁻¹ - 1) / (u : ℝ)) = q := by
  dsimp only
  have hu_ge : 2 * k + 3 ≤ 2 * m + 3 := by omega
  refine ⟨hu_ge, ?_, ?_, ?_, ?_, ?_⟩
  · rw [sub_pos, div_lt_one (by positivity)]; exact_mod_cast (by omega : k < 2 * m + 1)
  · have : 0 ≤ (k : ℝ) / ((2 * m + 1 : ℕ) : ℝ) := by positivity
    linarith
  · rw [sub_pos, div_lt_one (by positivity)]; exact_mod_cast (by omega : k < 2 * m + 3)
  · linarith [supermartingaleProd_ge_one k m]
  · have h := q'_mul_eq_q (k := k) (u := 2 * m + 3) hu_ge
    have hsub : 2 * m + 3 - 2 = 2 * m + 1 := by omega
    simpa only [hsub] using h

/-- Case 1 (`w ≠ B hist`) inductive step for `sqrtSimFails_card_le`. -/
private theorem sqrtSimFails_case1_le {N k K m R : ℕ} {B : BobStrategy N}
    {U : Finset (Fin N)} {hist : List (Fin N)}
    (hU : U.card = 2 * (m + 1) + 1) (hstop : ¬ 2 * (m + 1) ≤ K)
    (hkm' : k ≤ m) (hRu : R ≤ 2 * m + 3) (hR1 : 1 ≤ R)
    (hbU : B hist ∈ U)
    (hIH : ∀ (U'' : Finset (Fin N)) (hist'' : List (Fin N)) (R'' : ℕ),
      U''.card = 2 * m + 1 →
      ∑ p : (w : U'') × TauCeti.PerfectMatching (U''.erase w.1 : Finset (Fin N)),
        ∑ X : Fin R'' ↪ U'', failInd K B m U'' hist'' p.1 p.2 X ≤
      ((2 * m + 1)‼ : ℝ) * (((2 * m + 1).descFactorial R'' : ℕ) : ℝ) *
        supermartingaleProd k m * (1 - (k : ℝ) / ((2 * m + 1 : ℕ) : ℝ)) ^ R'') :
    let u := 2 * m + 3
    let q : ℝ := 1 - (k : ℝ) / (u : ℝ)
    let bU : U := ⟨B hist, hbU⟩
    ∑ w ∈ univ.erase bU,
      ∑ M_rest : TauCeti.PerfectMatching (U.erase w.1 : Finset (Fin N)),
        ∑ X : Fin R ↪ U, failInd K B (m + 1) U hist w M_rest X ≤
    ((u - 1 : ℕ) : ℝ) * ((2 * m + 1)‼ : ℝ) * ((u.descFactorial R : ℕ) : ℝ) *
      supermartingaleProd k m * q ^ R := by
  dsimp only
  set u := 2 * m + 3
  have hU' : U.card = u := by omega
  set q' : ℝ := 1 - (k : ℝ) / ((2 * m + 1 : ℕ) : ℝ)
  set q : ℝ := 1 - (k : ℝ) / (u : ℝ)
  obtain ⟨hu_ge, hq'_pos, hq'_le1, _, hP_pos, hqq'⟩ := sqrtSimFails_step_arith hkm'
  set b := B hist
  set bU : U := ⟨b, hbU⟩
  -- Re-index `Σ w : {w : U // w ≠ bU}, PerfectMatching (U.erase w)` to
  -- `Σ a : U.erase b, Σ w : (U.erase b).erase a, PM (((U.erase b).erase a).erase w)`
  let Dom1 := (a : (U.erase b : Finset (Fin N))) ×
    (w : ((U.erase b).erase a.1 : Finset (Fin N))) ×
    TauCeti.PerfectMatching ((((U.erase b).erase a.1).erase w.1 : Finset (Fin N)))
  let e1 : ((w : (univ.erase bU : Finset U)) ×
      TauCeti.PerfectMatching (U.erase w.1.1 : Finset (Fin N))) ≃ Dom1 :=
    { toFun := fun ⟨⟨w, hw⟩, M_rest⟩ =>
        have hbw : b ≠ w.1 := fun h => (mem_erase.mp hw).1 (Subtype.ext h.symm)
        let b_in : (U.erase w.1 : Finset (Fin N)) := ⟨b, mem_erase.mpr ⟨hbw, hbU⟩⟩
        let dec := pmDecompSubset b_in M_rest
        let a_sub := dec.1
        have ha_ne_b : a_sub.1 ≠ b := (mem_erase.mp a_sub.2).1
        have ha_ne_w : a_sub.1 ≠ w.1 := (mem_erase.mp (mem_erase.mp a_sub.2).2).1
        have haU : a_sub.1 ∈ U := (mem_erase.mp (mem_erase.mp a_sub.2).2).2
        let a_Ub : (U.erase b : Finset (Fin N)) := ⟨a_sub.1, mem_erase.mpr ⟨ha_ne_b, haU⟩⟩
        let w_Uba : ((U.erase b).erase a_sub.1 : Finset (Fin N)) :=
          ⟨w.1, mem_erase.mpr ⟨ha_ne_w.symm, mem_erase.mpr ⟨hbw.symm, w.2⟩⟩⟩
        let M' := TauCeti.PerfectMatching.congr (eraseRotateEquiv U w.1 b a_sub.1) dec.2
        ⟨a_Ub, w_Uba, M'⟩
      invFun := fun ⟨a, w, M'⟩ =>
        have hwa := mem_erase.mp w.2
        have hwb := mem_erase.mp hwa.2
        let wU : U := ⟨w.1, hwb.2⟩
        have hw_er : wU ∈ univ.erase bU :=
          mem_erase.mpr ⟨fun h => hwb.1 (congrArg Subtype.val h), mem_univ _⟩
        let b_in : (U.erase w.1 : Finset (Fin N)) := ⟨b, mem_erase.mpr ⟨hwb.1.symm, hbU⟩⟩
        let a_in : ((U.erase w.1).erase b : Finset (Fin N)) :=
          ⟨a.1, mem_erase.mpr ⟨(mem_erase.mp a.2).1,
            mem_erase.mpr ⟨hwa.1.symm, (mem_erase.mp a.2).2⟩⟩⟩
        let M_rot := TauCeti.PerfectMatching.congr (eraseRotateEquiv U w.1 b a.1).symm M'
        ⟨⟨wU, hw_er⟩, (pmDecompSubset b_in).symm ⟨a_in, M_rot⟩⟩
      left_inv := fun ⟨⟨w, hw⟩, M_rest⟩ => by
        refine Sigma.ext rfl (heq_of_eq ?_)
        have hbw : b ≠ w.1 := fun h => (mem_erase.mp hw).1 (Subtype.ext h.symm)
        let b_in : (U.erase w.1 : Finset (Fin N)) := ⟨b, mem_erase.mpr ⟨hbw, hbU⟩⟩
        apply (pmDecompSubset b_in).injective
        rw [Equiv.apply_symm_apply]
        refine Sigma.ext rfl (heq_of_eq ?_)
        exact pm_congr_symm_congr (eraseRotateEquiv U w.1 b (pmDecompSubset b_in M_rest).1.1)
          (pmDecompSubset b_in M_rest).2
      right_inv := fun ⟨a, w, M'⟩ => by
        have hwa := mem_erase.mp w.2
        have hwb := mem_erase.mp hwa.2
        let b_in : (U.erase w.1 : Finset (Fin N)) := ⟨b, mem_erase.mpr ⟨hwb.1.symm, hbU⟩⟩
        let a_in : ((U.erase w.1).erase b : Finset (Fin N)) :=
          ⟨a.1, mem_erase.mpr ⟨(mem_erase.mp a.2).1,
            mem_erase.mpr ⟨hwa.1.symm, (mem_erase.mp a.2).2⟩⟩⟩
        let M_rot := TauCeti.PerfectMatching.congr (eraseRotateEquiv U w.1 b a.1).symm M'
        have hdec : pmDecompSubset b_in ((pmDecompSubset b_in).symm ⟨a_in, M_rot⟩) =
            ⟨a_in, M_rot⟩ := Equiv.apply_symm_apply _ _
        have h1 : (pmDecompSubset b_in ((pmDecompSubset b_in).symm ⟨a_in, M_rot⟩)).1.1 = a.1 :=
          by rw [hdec]
        refine Sigma.ext (Subtype.ext h1) ?_
        have hpair : ∀ (p : (x : ((U.erase w.1).erase b : Finset (Fin N))) ×
            TauCeti.PerfectMatching (((U.erase w.1).erase b).erase x.1 : Finset (Fin N))),
            p = ⟨a_in, M_rot⟩ →
            HEq (⟨⟨w.1, mem_erase.mpr ⟨(mem_erase.mp (mem_erase.mp p.1.2).2).1.symm,
                mem_erase.mpr ⟨hwb.1, hwb.2⟩⟩⟩,
              TauCeti.PerfectMatching.congr (eraseRotateEquiv U w.1 b p.1.1) p.2⟩ :
                (w' : ((U.erase b).erase p.1.1 : Finset (Fin N))) ×
                  TauCeti.PerfectMatching
                    ((((U.erase b).erase p.1.1).erase w'.1 : Finset (Fin N))))
              (⟨w, M'⟩ : (w' : ((U.erase b).erase a.1 : Finset (Fin N))) ×
                TauCeti.PerfectMatching
                  ((((U.erase b).erase a.1).erase w'.1 : Finset (Fin N)))) := by
          rintro _ rfl
          refine heq_of_eq (Sigma.ext rfl (heq_of_eq ?_))
          exact pm_congr_congr_symm (eraseRotateEquiv U w.1 b a.1) M'
        exact hpair _ hdec }
  have hreidx :
      ∑ w ∈ univ.erase bU,
        ∑ M_rest : TauCeti.PerfectMatching (U.erase w.1 : Finset (Fin N)),
          ∑ X : Fin R ↪ U, failInd K B (m + 1) U hist w M_rest X =
      ∑ a : (U.erase b : Finset (Fin N)),
        ∑ q : (w : ((U.erase b).erase a.1 : Finset (Fin N))) ×
          TauCeti.PerfectMatching ((((U.erase b).erase a.1).erase w.1 : Finset (Fin N))),
          ∑ X : Fin R ↪ U,
            let ⟨R₁, X₁⟩ := delElem bU X
            let ⟨R₂, X₂⟩ := delElem a X₁
            failInd K B m ((U.erase b).erase a.1) (hist ++ [b] ++ [a.1]) q.1 q.2 X₂ := by
    have hsub : ∑ w ∈ univ.erase bU,
        ∑ M_rest : TauCeti.PerfectMatching (U.erase w.1 : Finset (Fin N)),
          ∑ X : Fin R ↪ U, failInd K B (m + 1) U hist w M_rest X =
        ∑ p : (w : (univ.erase bU : Finset U)) ×
          TauCeti.PerfectMatching (U.erase w.1.1 : Finset (Fin N)),
          ∑ X : Fin R ↪ U, failInd K B (m + 1) U hist p.1.1 p.2 X := by
      rw [Fintype.sum_sigma]
      exact Finset.sum_subtype (univ.erase bU) (p := fun w => w ∈ univ.erase bU)
        (fun _ => Iff.rfl)
        (fun w => ∑ M_rest : TauCeti.PerfectMatching (U.erase w.1 : Finset (Fin N)),
          ∑ X : Fin R ↪ U, failInd K B (m + 1) U hist w M_rest X)
    rw [hsub]
    have hrhs : ∑ a : (U.erase b : Finset (Fin N)),
        ∑ q : (w : ((U.erase b).erase a.1 : Finset (Fin N))) ×
          TauCeti.PerfectMatching ((((U.erase b).erase a.1).erase w.1 : Finset (Fin N))),
          ∑ X : Fin R ↪ U,
            (let ⟨R₁, X₁⟩ := delElem bU X
             let ⟨R₂, X₂⟩ := delElem a X₁
             failInd K B m ((U.erase b).erase a.1) (hist ++ [b] ++ [a.1]) q.1 q.2 X₂) =
        ∑ d : Dom1,
          ∑ X : Fin R ↪ U,
            (let ⟨R₁, X₁⟩ := delElem bU X
             let ⟨R₂, X₂⟩ := delElem d.1 X₁
             failInd K B m ((U.erase b).erase d.1.1) (hist ++ [b] ++ [d.1.1])
               d.2.1 d.2.2 X₂) := by
      rw [Fintype.sum_sigma]
    rw [hrhs]
    refine Fintype.sum_equiv e1 _ _ fun ⟨⟨w, hw⟩, M_rest⟩ => ?_
    refine sum_congr rfl fun X _ => ?_
    have hbw : b ≠ w.1 := fun h => (mem_erase.mp hw).1 (Subtype.ext h.symm)
    dsimp only [failInd, e1]
    simp only [sqrtSimFails, hstop, ↓reduceIte, b, hbU, ↓reduceDIte, hbw]
    rfl
  rw [hreidx]
  -- Bound each fixed `a : U.erase b` using `sum_delElem` twice + IH + `case1_alg_bound`
  have hterm_a : ∀ a : (U.erase b : Finset (Fin N)),
      ∑ p : (w : ((U.erase b).erase a.1 : Finset (Fin N))) ×
        TauCeti.PerfectMatching ((((U.erase b).erase a.1).erase w.1 : Finset (Fin N))),
        ∑ X : Fin R ↪ U,
          (let ⟨R₁, X₁⟩ := delElem bU X
           let ⟨R₂, X₂⟩ := delElem a X₁
           failInd K B m ((U.erase b).erase a.1) (hist ++ [b] ++ [a.1]) p.1 p.2 X₂) ≤
      ((2 * m + 1)‼ : ℝ) * ((u.descFactorial R : ℕ) : ℝ) *
        supermartingaleProd k m * q ^ R := by
    intro a
    set U'' := (U.erase b).erase a.1
    have hU'' : U''.card = 2 * m + 1 := by
      rw [card_erase_of_mem a.2, card_erase_of_mem hbU, hU]
      omega
    set hist'' := hist ++ [b] ++ [a.1]
    -- Swap sum over `p` and `X`, then apply `sum_delElem bU` and `sum_delElem a`
    let S : ℕ → ℝ := fun R'' =>
      ∑ p : (w : U'') × TauCeti.PerfectMatching (U''.erase w.1 : Finset (Fin N)),
        ∑ X : Fin R'' ↪ U'', failInd K B m U'' hist'' p.1 p.2 X
    have hS_bound : ∀ R'', S R'' ≤
        ((2 * m + 1)‼ : ℝ) * (((2 * m + 1).descFactorial R'' : ℕ) : ℝ) *
          supermartingaleProd k m * q' ^ R'' :=
      fun R'' => hIH U'' hist'' R'' hU''
    have hswap :
        ∑ p : (w : U'') × TauCeti.PerfectMatching (U''.erase w.1 : Finset (Fin N)),
          ∑ X : Fin R ↪ U,
            (let ⟨R₁, X₁⟩ := delElem bU X
             let ⟨R₂, X₂⟩ := delElem a X₁
             failInd K B m U'' hist'' p.1 p.2 X₂) =
        S R + (if 1 ≤ R then 2 * (R : ℝ) * S (R - 1) else 0) +
          (if 2 ≤ R then (R : ℝ) * ((R - 1 : ℕ) : ℝ) * S (R - 2) else 0) := by
      rw [sum_comm]
      let g2 : (Σ R₂ : ℕ, Fin R₂ ↪ U'') → ℝ := fun ⟨R₂, X₂⟩ =>
        ∑ p : (w : U'') × TauCeti.PerfectMatching (U''.erase w.1 : Finset (Fin N)),
          failInd K B m U'' hist'' p.1 p.2 X₂
      let g1 : (Σ R₁ : ℕ, Fin R₁ ↪ (U.erase b : Finset (Fin N))) → ℝ := fun ⟨R₁, X₁⟩ =>
        g2 (delElem a X₁)
      have h1 : ∑ X : Fin R ↪ U,
          ∑ p : (w : U'') × TauCeti.PerfectMatching (U''.erase w.1 : Finset (Fin N)),
            (let ⟨R₁, X₁⟩ := delElem bU X
             let ⟨R₂, X₂⟩ := delElem a X₁
             failInd K B m U'' hist'' p.1 p.2 X₂) =
          ∑ X : Fin R ↪ U, g1 (delElem bU X) := by
        refine sum_congr rfl fun X _ => ?_
        dsimp only [g1, g2]
      rw [h1, sum_delElem bU g1 R]
      have hRpos : 0 < R := hR1
      simp only [hRpos, ↓reduceDIte, hR1, ↓reduceIte]
      have hg1_sum : ∀ R₁, ∑ Y : Fin R₁ ↪ (U.erase b : Finset (Fin N)), g1 ⟨R₁, Y⟩ =
          S R₁ + (if 0 < R₁ then (R₁ : ℝ) * S (R₁ - 1) else 0) := by
        intro R₁
        have := sum_delElem a g2 R₁
        dsimp only [g1, g2] at this ⊢
        rw [this]
        congr 1
        · rw [sum_comm]
        · split_ifs <;> [rw [sum_comm]; rfl]
      rw [hg1_sum R, hg1_sum (R - 1)]
      simp only [hRpos, ↓reduceIte]
      by_cases h2 : 2 ≤ R
      · have hR1pos : 0 < R - 1 := by omega
        have hsub2 : R - 1 - 1 = R - 2 := by omega
        simp only [h2, hR1pos, hsub2, ↓reduceIte]
        ring
      · have hR1zero : ¬ 0 < R - 1 := by omega
        simp only [h2, hR1zero, ↓reduceIte, add_zero]
        ring
    rw [hswap]
    have hu_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (by omega : 0 < u)
    have hu1_pos : (0 : ℝ) < ((u - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < u - 1)
    have hu2_eq : 2 * m + 1 = u - 2 := by omega
    set C : ℝ := ((2 * m + 1)‼ : ℝ) * supermartingaleProd k m
    set D : ℝ := ((u.descFactorial R : ℕ) : ℝ) / ((u : ℝ) * ((u - 1 : ℕ) : ℝ))
    have hC_nn : 0 ≤ C := by positivity
    have hD_nn : 0 ≤ D := by positivity
    have hdf0 : (((2 * m + 1).descFactorial R : ℕ) : ℝ) =
        D * (((u - R : ℕ) : ℝ) * ((u - R - 1 : ℕ) : ℝ)) := by
      rw [hu2_eq]
      have hnat : ((u * (u - 1) * (u - 2).descFactorial R : ℕ) : ℝ) =
          ((u.descFactorial R * (u - R) * (u - R - 1) : ℕ) : ℝ) := by
        exact_mod_cast descFactorial_zero_mul (by omega : 2 ≤ u) hRu
      push_cast at hnat
      dsimp only [D]
      rw [div_mul_eq_mul_div, eq_div_iff (mul_pos hu_pos hu1_pos).ne']
      linarith
    have hdf1 : (((2 * m + 1).descFactorial (R - 1) : ℕ) : ℝ) =
        D * ((u - R : ℕ) : ℝ) := by
      rw [hu2_eq]
      have hnat : ((u * (u - 1) * (u - 2).descFactorial (R - 1) : ℕ) : ℝ) =
          ((u.descFactorial R * (u - R) : ℕ) : ℝ) := by
        exact_mod_cast descFactorial_sub_one_mul (by omega : 2 ≤ u) hR1 hRu
      push_cast at hnat
      dsimp only [D]
      rw [div_mul_eq_mul_div, eq_div_iff (mul_pos hu_pos hu1_pos).ne']
      linarith
    have hdf2 : 2 ≤ R → (((2 * m + 1).descFactorial (R - 2) : ℕ) : ℝ) = D := by
      intro h2
      rw [hu2_eq]
      have hnat : ((u * (u - 1) * (u - 2).descFactorial (R - 2) : ℕ) : ℝ) =
          ((u.descFactorial R : ℕ) : ℝ) := by
        exact_mod_cast descFactorial_sub_two_mul (by omega : 2 ≤ u) h2
      push_cast at hnat
      dsimp only [D]
      rw [eq_div_iff (mul_pos hu_pos hu1_pos).ne']
      linarith
    have hterm0 : S R ≤ C * D * (((u - R : ℕ) : ℝ) * ((u - R - 1 : ℕ) : ℝ) * q' ^ R) := by
      have := hS_bound R
      rw [hdf0] at this
      linarith
    have hterm1 : (if 1 ≤ R then 2 * (R : ℝ) * S (R - 1) else 0) ≤
        C * D * (if 1 ≤ R then 2 * (R : ℝ) * ((u - R : ℕ) : ℝ) * q' ^ (R - 1) else 0) := by
      simp only [hR1, ↓reduceIte]
      have := hS_bound (R - 1)
      rw [hdf1] at this
      have hmul := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 2 * (R : ℝ))
      linarith
    have hterm2 : (if 2 ≤ R then (R : ℝ) * ((R - 1 : ℕ) : ℝ) * S (R - 2) else 0) ≤
        C * D * (if 2 ≤ R then (R : ℝ) * ((R - 1 : ℕ) : ℝ) * q' ^ (R - 2) else 0) := by
      by_cases h2 : 2 ≤ R
      · simp only [h2, ↓reduceIte]
        have := hS_bound (R - 2)
        rw [hdf2 h2] at this
        have hmul := mul_le_mul_of_nonneg_left this
          (by positivity : (0 : ℝ) ≤ (R : ℝ) * ((R - 1 : ℕ) : ℝ))
        linarith
      · simp only [h2, ↓reduceIte, mul_zero, le_refl]
    have halg := case1_alg_bound (u := u) (R := R) (q' := q') (by omega) hRu hq'_pos hq'_le1
    dsimp only at halg
    rw [hqq'] at halg
    calc S R + (if 1 ≤ R then 2 * (R : ℝ) * S (R - 1) else 0) +
          (if 2 ≤ R then (R : ℝ) * ((R - 1 : ℕ) : ℝ) * S (R - 2) else 0)
        ≤ C * D * (((u - R : ℕ) : ℝ) * ((u - R - 1 : ℕ) : ℝ) * q' ^ R +
            (if 1 ≤ R then 2 * (R : ℝ) * ((u - R : ℕ) : ℝ) * q' ^ (R - 1) else 0) +
            (if 2 ≤ R then (R : ℝ) * ((R - 1 : ℕ) : ℝ) * q' ^ (R - 2) else 0)) := by
          linarith
      _ ≤ C * D * ((u : ℝ) * ((u - 1 : ℕ) : ℝ) * q ^ R) :=
          mul_le_mul_of_nonneg_left halg (mul_nonneg hC_nn hD_nn)
      _ = ((2 * m + 1)‼ : ℝ) * ((u.descFactorial R : ℕ) : ℝ) *
            supermartingaleProd k m * q ^ R := by
          dsimp only [C, D]
          field_simp
  calc ∑ a : (U.erase b : Finset (Fin N)), _
      ≤ ∑ _a : (U.erase b : Finset (Fin N)),
          (((2 * m + 1)‼ : ℝ) * ((u.descFactorial R : ℕ) : ℝ) *
            supermartingaleProd k m * q ^ R) :=
        sum_le_sum fun a _ => hterm_a a
    _ = ((u - 1 : ℕ) : ℝ) * ((2 * m + 1)‼ : ℝ) * ((u.descFactorial R : ℕ) : ℝ) *
          supermartingaleProd k m * q ^ R := by
        rw [sum_const, card_univ, Fintype.card_coe, card_erase_of_mem hbU, hU', nsmul_eq_mul]
        ring

/-- Case 2 (`w = B hist`) inductive step for `sqrtSimFails_card_le`. -/
private theorem sqrtSimFails_case2_le {N k K m R : ℕ} {B : BobStrategy N}
    {U : Finset (Fin N)} {hist : List (Fin N)}
    (hU : U.card = 2 * (m + 1) + 1) (hstop : ¬ 2 * (m + 1) ≤ K)
    (hkm' : k ≤ m) (hRu : R ≤ 2 * m + 3) (hR1 : 1 ≤ R)
    (hbU : B hist ∈ U)
    (hIH : ∀ (U'' : Finset (Fin N)) (hist'' : List (Fin N)) (R'' : ℕ),
      U''.card = 2 * m + 1 →
      ∑ p : (w : U'') × TauCeti.PerfectMatching (U''.erase w.1 : Finset (Fin N)),
        ∑ X : Fin R'' ↪ U'', failInd K B m U'' hist'' p.1 p.2 X ≤
      ((2 * m + 1)‼ : ℝ) * (((2 * m + 1).descFactorial R'' : ℕ) : ℝ) *
        supermartingaleProd k m * (1 - (k : ℝ) / ((2 * m + 1 : ℕ) : ℝ)) ^ R'') :
    let u := 2 * m + 3
    let q' : ℝ := 1 - (k : ℝ) / ((2 * m + 1 : ℕ) : ℝ)
    let q : ℝ := 1 - (k : ℝ) / (u : ℝ)
    let bU : U := ⟨B hist, hbU⟩
    ∑ M_rest : TauCeti.PerfectMatching (U.erase bU.1 : Finset (Fin N)),
      ∑ X : Fin R ↪ U, failInd K B (m + 1) U hist bU M_rest X ≤
    q'⁻¹ * ((2 * m + 1)‼ : ℝ) * ((u.descFactorial R : ℕ) : ℝ) *
      supermartingaleProd k m * q ^ R := by
  dsimp only
  set u := 2 * m + 3
  have hU' : U.card = u := by omega
  set q' : ℝ := 1 - (k : ℝ) / ((2 * m + 1 : ℕ) : ℝ)
  set q : ℝ := 1 - (k : ℝ) / (u : ℝ)
  obtain ⟨hu_ge, hq'_pos, hq'_le1, _, hP_pos, hqq'⟩ := sqrtSimFails_step_arith hkm'
  set b := B hist
  set bU : U := ⟨b, hbU⟩
  -- Swap sums and apply `sum_delElem bU`
  rw [sum_comm]
  let g : (Σ R₁ : ℕ, Fin R₁ ↪ (U.erase b : Finset (Fin N))) → ℝ := fun ⟨R₁, X₁⟩ =>
    match R₁, X₁ with
    | 0, _ => ∑ _M_rest : TauCeti.PerfectMatching (U.erase b : Finset (Fin N)), (1 : ℝ)
    | R₂ + 1, X₁' =>
      let ⟨x, X₂⟩ := embHeadTail X₁'
      ∑ M_rest : TauCeti.PerfectMatching (U.erase b : Finset (Fin N)),
        let dec := pmDecompSubset x M_rest
        failInd K B m ((U.erase b).erase x.1) (hist ++ [b] ++ [x.1]) dec.1 dec.2 X₂
  have hswap2 :
      ∑ X : Fin R ↪ U,
        ∑ M_rest : TauCeti.PerfectMatching (U.erase bU.1 : Finset (Fin N)),
          failInd K B (m + 1) U hist bU M_rest X =
      ∑ X : Fin R ↪ U, g (delElem bU X) := by
    refine sum_congr rfl fun X _ => ?_
    have hdel : ∀ (p : Σ R₁ : ℕ, Fin R₁ ↪ (U.erase b : Finset (Fin N))),
        p = delElem bU X →
        ∑ M_rest : TauCeti.PerfectMatching (U.erase b : Finset (Fin N)),
          failInd K B (m + 1) U hist bU M_rest X = g p := by
      rintro ⟨R₁, X₁⟩ hp
      cases R₁ with
      | zero =>
        refine sum_congr rfl fun M_rest _ => ?_
        dsimp only [failInd]
        simp only [sqrtSimFails, hstop, ↓reduceIte, b, hbU, ↓reduceDIte, bU]
        have hp' : delElem ⟨B hist, hbU⟩ X = ⟨0, X₁⟩ := hp.symm
        rw [hp']
        rfl
      | succ R₂ =>
        refine sum_congr rfl fun M_rest _ => ?_
        dsimp only [failInd, g]
        simp only [sqrtSimFails, hstop, ↓reduceIte, b, hbU, ↓reduceDIte, bU]
        have hp' : delElem ⟨B hist, hbU⟩ X = ⟨R₂ + 1, X₁⟩ := hp.symm
        rw [hp']
        dsimp only
        refine congrArg (fun b : Bool => if b = true then (1 : ℝ) else 0) ?_
        congr 1
        exact pm_congr_id_eq _ (fun _ => rfl) _
    exact hdel (delElem bU X) rfl
  rw [hswap2, sum_delElem bU g R]
  simp only [show 0 < R by omega, ↓reduceDIte]
  -- Helper: for any `R₂ : ℕ`, bound `∑ Y : Fin (R₂ + 1) ↪ U.erase b, g ⟨R₂ + 1, Y⟩`
  have hg_succ : ∀ R₂ : ℕ,
      ∑ Y : Fin (R₂ + 1) ↪ (U.erase b : Finset (Fin N)), g ⟨R₂ + 1, Y⟩ ≤
      ((u - 1 : ℕ) : ℝ) * ((2 * m + 1)‼ : ℝ) *
        (((2 * m + 1).descFactorial R₂ : ℕ) : ℝ) * supermartingaleProd k m * q' ^ R₂ := by
    intro R₂
    have hht : ∑ Y : Fin (R₂ + 1) ↪ (U.erase b : Finset (Fin N)), g ⟨R₂ + 1, Y⟩ =
        ∑ x : (U.erase b : Finset (Fin N)),
          ∑ p : (w : ((U.erase b).erase x.1 : Finset (Fin N))) ×
            TauCeti.PerfectMatching ((((U.erase b).erase x.1).erase w.1 : Finset (Fin N))),
            ∑ X₂ : Fin R₂ ↪ ((U.erase b).erase x.1 : Finset (Fin N)),
              failInd K B m ((U.erase b).erase x.1) (hist ++ [b] ++ [x.1]) p.1 p.2 X₂ := by
      rw [Fintype.sum_equiv embHeadTail _ (fun p =>
        ∑ M_rest : TauCeti.PerfectMatching (U.erase b : Finset (Fin N)),
          let dec := pmDecompSubset p.1 M_rest
          failInd K B m ((U.erase b).erase p.1.1) (hist ++ [b] ++ [p.1.1])
            dec.1 dec.2 p.2) (fun _ => rfl)]
      rw [Fintype.sum_sigma]
      refine sum_congr rfl fun x _ => ?_
      rw [sum_comm]
      refine Fintype.sum_equiv (pmDecompSubset x) _ _ fun M_rest => ?_
      rfl
    rw [hht]
    calc ∑ x : (U.erase b : Finset (Fin N)), _
        ≤ ∑ _x : (U.erase b : Finset (Fin N)),
            (((2 * m + 1)‼ : ℝ) * (((2 * m + 1).descFactorial R₂ : ℕ) : ℝ) *
              supermartingaleProd k m * q' ^ R₂) := by
          refine sum_le_sum fun x _ => hIH ((U.erase b).erase x.1) (hist ++ [b] ++ [x.1]) R₂ ?_
          rw [card_erase_of_mem x.2, card_erase_of_mem hbU, hU]
          omega
      _ = ((u - 1 : ℕ) : ℝ) * ((2 * m + 1)‼ : ℝ) *
            (((2 * m + 1).descFactorial R₂ : ℕ) : ℝ) * supermartingaleProd k m * q' ^ R₂ := by
          rw [sum_const, card_univ, Fintype.card_coe, card_erase_of_mem hbU, hU', nsmul_eq_mul]
          ring
  have hg_zero : ∑ Y : Fin 0 ↪ (U.erase b : Finset (Fin N)), g ⟨0, Y⟩ =
      ((2 * m + 1)‼ : ℝ) := by
    have hpm : Fintype.card (TauCeti.PerfectMatching (U.erase b : Finset (Fin N))) =
        (2 * m + 1)‼ := by
      have hc : Fintype.card (U.erase b : Finset (Fin N)) = 2 * (m + 1) := by
        rw [Fintype.card_coe, card_erase_of_mem hbU, hU]
        omega
      have h := TauCeti.card_perfectMatching (U.erase b : Finset (Fin N)) hc
      have hsub : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
      rwa [hsub] at h
    have hcard0 : Fintype.card (Fin 0 ↪ (U.erase b : Finset (Fin N))) = 1 := by
      rw [Fintype.card_embedding_eq, Fintype.card_fin, Nat.descFactorial_zero]
    dsimp only [g]
    simp only [sum_const, card_univ, hpm, hcard0, nsmul_eq_mul, Nat.cast_one, mul_one, one_mul]
  rcases eq_or_lt_of_le hR1 with rfl | hR2
  · -- `R = 1`
    simp only [Nat.cast_one, one_mul, Nat.descFactorial_one, pow_one]
    have h1 := hg_succ 0
    rw [Nat.descFactorial_zero, Nat.cast_one, mul_one, pow_zero, mul_one] at h1
    change (∑ Y : Fin 1 ↪ (U.erase b : Finset (Fin N)), g ⟨1, Y⟩) +
      (∑ Y : Fin 0 ↪ (U.erase b : Finset (Fin N)), g ⟨0, Y⟩) ≤ _
    rw [hg_zero]
    have hP_ge1 : 1 ≤ supermartingaleProd k m := supermartingaleProd_ge_one k m
    have hsum_le : ((u - 1 : ℕ) : ℝ) * ((2 * m + 1)‼ : ℝ) * supermartingaleProd k m +
        ((2 * m + 1)‼ : ℝ) ≤
        (u : ℝ) * ((2 * m + 1)‼ : ℝ) * supermartingaleProd k m := by
      have hu1 : ((u - 1 : ℕ) : ℝ) = (u : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ u), Nat.cast_one]
      rw [hu1]
      nlinarith [show (0 : ℝ) ≤ ((2 * m + 1)‼ : ℝ) by positivity]
    have hq_ge_q' : q' ≤ q := by
      dsimp only [q', q]
      have : (k : ℝ) / (u : ℝ) ≤ (k : ℝ) / ((2 * m + 1 : ℕ) : ℝ) := by
        apply div_le_div_of_nonneg_left (Nat.cast_nonneg k) (by positivity)
        exact_mod_cast (by omega : 2 * m + 1 ≤ u)
      linarith
    have h1_le_ratio : 1 ≤ q'⁻¹ * q := by
      rw [← div_eq_inv_mul, one_le_div hq'_pos]
      exact hq_ge_q'
    calc (∑ Y : Fin 1 ↪ (U.erase b : Finset (Fin N)), g ⟨1, Y⟩) + ((2 * m + 1)‼ : ℝ)
        ≤ ((u - 1 : ℕ) : ℝ) * ((2 * m + 1)‼ : ℝ) * supermartingaleProd k m +
            ((2 * m + 1)‼ : ℝ) := by linarith
      _ ≤ (u : ℝ) * ((2 * m + 1)‼ : ℝ) * supermartingaleProd k m := hsum_le
      _ = 1 * (((2 * m + 1)‼ : ℝ) * (u : ℝ) * supermartingaleProd k m) := by ring
      _ ≤ (q'⁻¹ * q) * (((2 * m + 1)‼ : ℝ) * (u : ℝ) * supermartingaleProd k m) :=
          mul_le_mul_of_nonneg_right h1_le_ratio (by positivity)
      _ = q'⁻¹ * ((2 * m + 1)‼ : ℝ) * (u : ℝ) * supermartingaleProd k m * q := by ring
  · -- `R ≥ 2`
    have h2 : 2 ≤ R := by omega
    have h1 := hg_succ (R - 1)
    have h2' := hg_succ (R - 2)
    have hR_eq1 : R - 1 + 1 = R := by omega
    have hR_eq2 : R - 2 + 1 = R - 1 := by omega
    rw [hR_eq1] at h1
    rw [hR_eq2] at h2'
    have hu_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (by omega : 0 < u)
    have hu1_pos : (0 : ℝ) < ((u - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < u - 1)
    have hu2_eq : 2 * m + 1 = u - 2 := by omega
    set C : ℝ := ((2 * m + 1)‼ : ℝ) * supermartingaleProd k m
    set E : ℝ := ((u.descFactorial R : ℕ) : ℝ) / (u : ℝ)
    have hC_nn : 0 ≤ C := by positivity
    have hE_nn : 0 ≤ E := by positivity
    have hdf1 : ((u - 1 : ℕ) : ℝ) * (((2 * m + 1).descFactorial (R - 1) : ℕ) : ℝ) =
        E * ((u - R : ℕ) : ℝ) := by
      rw [hu2_eq]
      have hnat : ((u * (u - 1) * (u - 2).descFactorial (R - 1) : ℕ) : ℝ) =
          ((u.descFactorial R * (u - R) : ℕ) : ℝ) := by
        exact_mod_cast descFactorial_sub_one_mul (by omega : 2 ≤ u) hR1 hRu
      push_cast at hnat
      dsimp only [E]
      rw [div_mul_eq_mul_div, eq_div_iff hu_pos.ne']
      linarith
    have hdf2 : ((u - 1 : ℕ) : ℝ) * (((2 * m + 1).descFactorial (R - 2) : ℕ) : ℝ) = E := by
      rw [hu2_eq]
      have hnat : ((u * (u - 1) * (u - 2).descFactorial (R - 2) : ℕ) : ℝ) =
          ((u.descFactorial R : ℕ) : ℝ) := by
        exact_mod_cast descFactorial_sub_two_mul (by omega : 2 ≤ u) h2
      push_cast at hnat
      dsimp only [E]
      rw [eq_div_iff hu_pos.ne']
      linarith
    have h1_rew : ∑ Y : Fin R ↪ (U.erase b : Finset (Fin N)), g ⟨R, Y⟩ ≤
        C * E * (((u - R : ℕ) : ℝ) * q' ^ (R - 1)) := by
      have heq1 : ((u - 1 : ℕ) : ℝ) * ((2 * m + 1)‼ : ℝ) *
          (((2 * m + 1).descFactorial (R - 1) : ℕ) : ℝ) * supermartingaleProd k m *
          q' ^ (R - 1) = C * E * (((u - R : ℕ) : ℝ) * q' ^ (R - 1)) := by
        calc ((u - 1 : ℕ) : ℝ) * ((2 * m + 1)‼ : ℝ) *
              (((2 * m + 1).descFactorial (R - 1) : ℕ) : ℝ) * supermartingaleProd k m *
              q' ^ (R - 1)
            = C * (((u - 1 : ℕ) : ℝ) * (((2 * m + 1).descFactorial (R - 1) : ℕ) : ℝ)) *
                q' ^ (R - 1) := by dsimp only [C]; ring
          _ = C * (E * ((u - R : ℕ) : ℝ)) * q' ^ (R - 1) := by rw [hdf1]
          _ = C * E * (((u - R : ℕ) : ℝ) * q' ^ (R - 1)) := by ring
      linarith
    have h2_rew : (R : ℝ) * ∑ Y : Fin (R - 1) ↪ (U.erase b : Finset (Fin N)), g ⟨R - 1, Y⟩ ≤
        C * E * ((R : ℝ) * q' ^ (R - 2)) := by
      have hmul := mul_le_mul_of_nonneg_left h2' (Nat.cast_nonneg (α := ℝ) R)
      have heq2 : (R : ℝ) * (((u - 1 : ℕ) : ℝ) * ((2 * m + 1)‼ : ℝ) *
          (((2 * m + 1).descFactorial (R - 2) : ℕ) : ℝ) * supermartingaleProd k m *
          q' ^ (R - 2)) = C * E * ((R : ℝ) * q' ^ (R - 2)) := by
        calc (R : ℝ) * (((u - 1 : ℕ) : ℝ) * ((2 * m + 1)‼ : ℝ) *
              (((2 * m + 1).descFactorial (R - 2) : ℕ) : ℝ) * supermartingaleProd k m *
              q' ^ (R - 2))
            = C * (((u - 1 : ℕ) : ℝ) * (((2 * m + 1).descFactorial (R - 2) : ℕ) : ℝ)) *
                ((R : ℝ) * q' ^ (R - 2)) := by dsimp only [C]; ring
          _ = C * E * ((R : ℝ) * q' ^ (R - 2)) := by rw [hdf2]
      linarith
    have halg2 := case2_alg_bound (u := u) (R := R) (q' := q') (by omega) hR1 hRu hq'_pos hq'_le1
    dsimp only at halg2
    rw [hqq'] at halg2
    calc (∑ Y : Fin R ↪ (U.erase b : Finset (Fin N)), g ⟨R, Y⟩) +
          (R : ℝ) * ∑ Y : Fin (R - 1) ↪ (U.erase b : Finset (Fin N)), g ⟨R - 1, Y⟩
        ≤ C * E * (((u - R : ℕ) : ℝ) * q' ^ (R - 1) + (R : ℝ) * q' ^ (R - 2)) := by linarith
      _ ≤ C * E * ((u : ℝ) * q'⁻¹ * q ^ R) :=
          mul_le_mul_of_nonneg_left halg2 (mul_nonneg hC_nn hE_nn)
      _ = q'⁻¹ * ((2 * m + 1)‼ : ℝ) * ((u.descFactorial R : ℕ) : ℝ) *
            supermartingaleProd k m * q ^ R := by
          dsimp only [C, E]
          field_simp

/-- Main supermartingale induction for Theorem 18: for any `m ≥ k`, any `U` of odd size `2 * m + 1`,
`K ≥ 2 * k + 1`, and any `R : ℕ`, the number of triples `(w, M_rest, X)` on which
`sqrtSimFails K B m U hist w M_rest X = true` is at most
`((2 * m + 1)‼ * (2 * m + 1).descFactorial R) * supermartingaleProd k m * (1 - k / (2*m + 1))^R`. -/
theorem sqrtSimFails_card_le {N k K : ℕ} (hK : 2 * k + 1 ≤ K) (B : BobStrategy N) :
    ∀ (m : ℕ), k ≤ m → ∀ (U : Finset (Fin N)) (hist : List (Fin N)) (R : ℕ),
      U.card = 2 * m + 1 →
      ((univ.filter fun t :
          ((w : U) × TauCeti.PerfectMatching (U.erase w.1 : Finset (Fin N))) × (Fin R ↪ U) =>
            sqrtSimFails K B m U hist t.1.1 t.1.2 t.2 = true).card : ℝ) ≤
        ((2 * m + 1)‼ : ℝ) * (((2 * m + 1).descFactorial R : ℕ) : ℝ) *
          supermartingaleProd k m * (1 - (k : ℝ) / ((2 * m + 1 : ℕ) : ℝ)) ^ R
  | 0, hkm, U, hist, R, hU => by
    have hk0 : k = 0 := by omega
    subst hk0
    have hempty : (univ.filter fun t :
        ((w : U) × TauCeti.PerfectMatching (U.erase w.1 : Finset (Fin N))) × (Fin R ↪ U) =>
          sqrtSimFails K B 0 U hist t.1.1 t.1.2 t.2 = true) = ∅ := by
      ext t; simp [sqrtSimFails]
    rw [hempty, card_empty, Nat.cast_zero]
    have hprod : 0 ≤ supermartingaleProd 0 0 := by linarith [supermartingaleProd_ge_one 0 0]
    simp only [zero_div, sub_zero, one_pow, mul_one]
    positivity
  | m + 1, hkm, U, hist, R, hU => by
    -- Base-like boundary `m + 1 = k` (or more generally `2 * (m + 1) ≤ K`): `sqrtSimFails = false`
    by_cases hstop : 2 * (m + 1) ≤ K
    · have hempty : (univ.filter fun t :
          ((w : U) × TauCeti.PerfectMatching (U.erase w.1 : Finset (Fin N))) × (Fin R ↪ U) =>
            sqrtSimFails K B (m + 1) U hist t.1.1 t.1.2 t.2 = true) = ∅ := by
        ext t; simp [sqrtSimFails, hstop]
      rw [hempty, card_empty, Nat.cast_zero]
      have hq_nn : 0 ≤ 1 - (k : ℝ) / ((2 * (m + 1) + 1 : ℕ) : ℝ) := by
        rw [sub_nonneg, div_le_one (by positivity)]
        exact_mod_cast (by omega : k ≤ 2 * (m + 1) + 1)
      have hprod : 0 ≤ supermartingaleProd k (m + 1) := by
        linarith [supermartingaleProd_ge_one k (m + 1)]
      positivity
    -- Hence `k ≤ m`!
    have hkm' : k ≤ m := by omega
    set u := 2 * m + 3
    have hu_eq : 2 * (m + 1) + 1 = u := by omega
    have hU' : U.card = u := by omega
    set q' : ℝ := 1 - (k : ℝ) / ((2 * m + 1 : ℕ) : ℝ)
    set q : ℝ := 1 - (k : ℝ) / (u : ℝ)
    obtain ⟨hu_ge, hq'_pos, hq'_le1, hq_pos, hP_pos, _⟩ := sqrtSimFails_step_arith hkm'
    -- Trivial case `R > u`: there are no embeddings `Fin R ↪ U`
    by_cases hRu : R ≤ u
    swap
    · have hempty : (univ.filter fun t :
          ((w : U) × TauCeti.PerfectMatching (U.erase w.1 : Finset (Fin N))) × (Fin R ↪ U) =>
            sqrtSimFails K B (m + 1) U hist t.1.1 t.1.2 t.2 = true) = ∅ := by
        ext ⟨_, X⟩
        simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
        intro _
        have hle := Fintype.card_le_of_injective X X.injective
        rw [Fintype.card_fin, Fintype.card_coe, hU'] at hle
        omega
      rw [hempty, card_empty, Nat.cast_zero, hu_eq]
      have hP1 : 0 ≤ supermartingaleProd k (m + 1) := by
        linarith [supermartingaleProd_ge_one k (m + 1)]
      positivity
    -- Trivial case `R = 0`: bound by total cardinality `u‼ * 1 ≤ u‼ * P(k, m+1)`
    rcases eq_or_ne R 0 with rfl | hR0
    · rw [hu_eq, Nat.descFactorial_zero, Nat.cast_one, mul_one, pow_zero, mul_one]
      have hle_univ : (univ.filter fun t :
          ((w : U) × TauCeti.PerfectMatching (U.erase w.1 : Finset (Fin N))) × (Fin 0 ↪ U) =>
            sqrtSimFails K B (m + 1) U hist t.1.1 t.1.2 t.2 = true).card ≤
          Fintype.card (((w : U) × TauCeti.PerfectMatching (U.erase w.1 : Finset (Fin N))) ×
            (Fin 0 ↪ U)) :=
        card_le_univ _
      have hcard_tot : Fintype.card
          (((w : U) × TauCeti.PerfectMatching (U.erase w.1 : Finset (Fin N))) × (Fin 0 ↪ U)) =
          u‼ := by
        rw [Fintype.card_prod, card_sigma_pm_erase hU, Fintype.card_embedding_eq, Fintype.card_fin,
          Nat.descFactorial_zero, mul_one, hu_eq]
      rw [hcard_tot] at hle_univ
      have hcast : ((univ.filter fun t :
          ((w : U) × TauCeti.PerfectMatching (U.erase w.1 : Finset (Fin N))) × (Fin 0 ↪ U) =>
            sqrtSimFails K B (m + 1) U hist t.1.1 t.1.2 t.2 = true).card : ℝ) ≤ (u‼ : ℝ) := by
        exact_mod_cast hle_univ
      calc _ ≤ (u‼ : ℝ) * 1 := by linarith
        _ ≤ (u‼ : ℝ) * supermartingaleProd k (m + 1) :=
            mul_le_mul_of_nonneg_left (supermartingaleProd_ge_one k (m + 1)) (by positivity)
    -- Main case: `1 ≤ R ≤ u`
    have hR1 : 1 ≤ R := Nat.pos_of_ne_zero hR0
    set b := B hist
    by_cases hbU : b ∈ U
    swap
    · -- Bob played outside `U`, so `sqrtSimFails = false` everywhere
      have hempty : (univ.filter fun t :
          ((w : U) × TauCeti.PerfectMatching (U.erase w.1 : Finset (Fin N))) × (Fin R ↪ U) =>
            sqrtSimFails K B (m + 1) U hist t.1.1 t.1.2 t.2 = true) = ∅ := by
        ext t
        simp [sqrtSimFails, hstop, b, hbU]
      rw [hempty, card_empty, Nat.cast_zero, hu_eq]
      have hP1 : 0 ≤ supermartingaleProd k (m + 1) := by
        linarith [supermartingaleProd_ge_one k (m + 1)]
      positivity
    -- Split sum over `w : U` into `w ≠ ⟨b, hbU⟩` (Case 1) and `w = ⟨b, hbU⟩` (Case 2)
    rw [card_filter_sqrtSimFails_eq_sum, Fintype.sum_sigma]
    set bU : U := ⟨b, hbU⟩
    rw [← add_sum_erase _ _ (mem_univ bU)]
    -- Convenient IH wrapper for any `U''` of size `2 * m + 1`
    have hIH : ∀ (U'' : Finset (Fin N)) (hist'' : List (Fin N)) (R'' : ℕ),
        U''.card = 2 * m + 1 →
        ∑ p : (w : U'') × TauCeti.PerfectMatching (U''.erase w.1 : Finset (Fin N)),
          ∑ X : Fin R'' ↪ U'', failInd K B m U'' hist'' p.1 p.2 X ≤
        ((2 * m + 1)‼ : ℝ) * (((2 * m + 1).descFactorial R'' : ℕ) : ℝ) *
          supermartingaleProd k m * q' ^ R'' := by
      intro U'' hist'' R'' hU''
      rw [← card_filter_sqrtSimFails_eq_sum]
      exact sqrtSimFails_card_le hK B m hkm' U'' hist'' R'' hU''
    -- **Case 1 (`w ≠ bU`)** and **Case 2 (`w = bU`)**
    have hCase1 := sqrtSimFails_case1_le (k := k) (K := K) (m := m) (R := R) (B := B)
      hU hstop hkm' hRu hR1 hbU hIH
    have hCase2 := sqrtSimFails_case2_le (k := k) (K := K) (m := m) (R := R) (B := B)
      hU hstop hkm' hRu hR1 hbU hIH
    -- **Combine Case 1 + Case 2**
    rw [hu_eq, supermartingaleProd_succ hkm']
    have hdf_succ : (u‼ : ℝ) = (u : ℝ) * ((2 * m + 1)‼ : ℝ) := by
      have : u‼ = u * (2 * m + 1)‼ := by
        change (2 * m + 3)‼ = (2 * m + 3) * (2 * m + 1)‼
        exact Nat.doubleFactorial_add_two (2 * m + 1)
      exact_mod_cast this
    have hfactor : ((u - 1 : ℕ) : ℝ) + q'⁻¹ =
        (u : ℝ) * (1 + (k : ℝ) / (((2 * m + 3 : ℕ) : ℝ) * ((2 * m + 1 - k : ℕ) : ℝ))) := by
      have hu1 : ((u - 1 : ℕ) : ℝ) = (u : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ u), Nat.cast_one]
      have hsub_k : ((2 * m + 1 - k : ℕ) : ℝ) = ((2 * m + 1 : ℕ) : ℝ) - (k : ℝ) :=
        Nat.cast_sub (by omega)
      have hpos_k : (0 : ℝ) < ((2 * m + 1 - k : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 0 < 2 * m + 1 - k)
      have hq'_eq : q' = ((2 * m + 1 - k : ℕ) : ℝ) / ((2 * m + 1 : ℕ) : ℝ) := by
        dsimp only [q']
        rw [hsub_k]
        have : (0 : ℝ) < ((2 * m + 1 : ℕ) : ℝ) := by positivity
        field_simp
      rw [hu1, hq'_eq, inv_div]
      have hu_eq' : ((2 * m + 3 : ℕ) : ℝ) = (u : ℝ) := rfl
      rw [hu_eq']
      have hu_ne : (u : ℝ) ≠ 0 := by exact_mod_cast (by omega : u ≠ 0)
      have hpos_k_ne : ((2 * m + 1 - k : ℕ) : ℝ) ≠ 0 := hpos_k.ne'
      field_simp
      rw [hsub_k]
      ring
    calc (∑ M_rest, ∑ X, failInd K B (m + 1) U hist bU M_rest X) +
          ∑ w ∈ univ.erase bU, ∑ M_rest, ∑ X, failInd K B (m + 1) U hist w M_rest X
        ≤ q'⁻¹ * ((2 * m + 1)‼ : ℝ) * ((u.descFactorial R : ℕ) : ℝ) *
            supermartingaleProd k m * q ^ R +
          ((u - 1 : ℕ) : ℝ) * ((2 * m + 1)‼ : ℝ) * ((u.descFactorial R : ℕ) : ℝ) *
            supermartingaleProd k m * q ^ R := by linarith
      _ = (((u - 1 : ℕ) : ℝ) + q'⁻¹) * ((2 * m + 1)‼ : ℝ) * ((u.descFactorial R : ℕ) : ℝ) *
            supermartingaleProd k m * q ^ R := by ring
      _ = (u‼ : ℝ) * ((u.descFactorial R : ℕ) : ℝ) *
            (supermartingaleProd k m *
              (1 + (k : ℝ) / (((2 * m + 3 : ℕ) : ℝ) * ((2 * m + 1 - k : ℕ) : ℝ)))) *
            q ^ R := by
          rw [hfactor, hdf_succ]
          ring


end Papers.lipics_itcs_2019_36
