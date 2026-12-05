module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florent Capelli and Stefan Mengel, "Tractable
   QBF by Knowledge Compilation", lipics-stacs-2019-18, DOI:
   https://doi.org/10.4230/LIPIcs.STACS.2019.18. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.NNF.Basic
public import CslibFrontier.Computability.Communication.MultiPartition
public import Papers.lipics_stacs_2019_18.OBDD

import CslibFrontier.Computability.Circuit.NNF.Rectangle
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Piecewise
import Mathlib.Tactic.Linarith

/-!
# Deterministic DNNF Balanced Partition and Sauerhoff Read-Once FBDD

This module supplies the two structural ingredients for **Lemma 14** of `lipics-stacs-2019-18`:
1. `nnf_exists_disjoint_balanced_partition`: any `d-DNNF` over `≥ 2` variables partitions its
   accepted set into `C.size` pairwise-disjoint balanced rectangles.
2. Sauerhoff's matrix function `sauerhoffS = sauerhoffR ∨ sauerhoffC` and its selector-guarded
   variant `sauerhoffS'`, together with an explicit width-12 read-once `LayeredFBDD`
   (`sauerhoffFBDD`) of size `1 + 12 * (n ^ 2 + 1)` computing `sauerhoffS'`.
-/

public section

namespace Papers.lipics_stacs_2019_18

open Set Cslib.Circuits Cslib.Circuits.NNF Cslib.Communication.MultiPartition

/-! ### Section 1: Exact Disjoint Balanced-Rectangle Partition for d-DNNF -/

section DeterministicPartition

variable {ι N : Type*} [DecidableEq ι] [Fintype ι]

private theorem isBalanced_iff_card {X : Finset ι} :
    IsBalanced X ↔ Fintype.card ι ≤ 3 * X.card ∧ 3 * X.card ≤ 2 * Fintype.card ι := by
  have := X.card_le_univ
  simp only [IsBalanced, Finset.card_compl]
  omega

/-- Deterministic heavy-child descent relation in a `d-DNNF`: `DetPath C x u v` holds when the
unique deterministic descent from `u` on input `x` terminates at `v`. -/
private inductive DetPath (C : NNF ι N) (x : ι → Bool) : N → N → Prop
  | balanced {u : N} : C.eval x u = true → IsBalanced (C.vars u) → DetPath C x u u
  | smallOrLeft {u l r : N} :
      ¬ IsBalanced (C.vars u) → C.gate u = .or l r → C.eval x l = true →
      3 * (C.vars l).card < Fintype.card ι → DetPath C x u u
  | smallOrRight {u l r : N} :
      ¬ IsBalanced (C.vars u) → C.gate u = .or l r → C.eval x l = false → C.eval x r = true →
      3 * (C.vars r).card < Fintype.card ι → DetPath C x u u
  | stepAndLeft {u l r v : N} :
      ¬ IsBalanced (C.vars u) → C.gate u = .and l r → (C.vars r).card ≤ (C.vars l).card →
      C.eval x r = true → DetPath C x l v → DetPath C x u v
  | stepAndRight {u l r v : N} :
      ¬ IsBalanced (C.vars u) → C.gate u = .and l r → (C.vars l).card < (C.vars r).card →
      C.eval x l = true → DetPath C x r v → DetPath C x u v
  | stepOrLeft {u l r v : N} :
      ¬ IsBalanced (C.vars u) → C.gate u = .or l r → C.eval x l = true →
      ¬ (3 * (C.vars l).card < Fintype.card ι) → DetPath C x l v → DetPath C x u v
  | stepOrRight {u l r v : N} :
      ¬ IsBalanced (C.vars u) → C.gate u = .or l r → C.eval x l = false → C.eval x r = true →
      ¬ (3 * (C.vars r).card < Fintype.card ι) → DetPath C x r v → DetPath C x u v

private theorem detPath_eval_start {C : NNF ι N} {x : ι → Bool} {u v : N}
    (hp : DetPath C x u v) : C.eval x u = true := by
  induction hp with
  | balanced h _ => exact h
  | smallOrLeft _ hg hl _ => simp [NNF.eval_or hg, hl]
  | smallOrRight _ hg _ hr _ => simp [NNF.eval_or hg, hr]
  | stepAndLeft _ hg _ hr _ ih => simp [NNF.eval_and hg, ih, hr]
  | stepAndRight _ hg _ hl _ ih => simp [NNF.eval_and hg, hl, ih]
  | stepOrLeft _ hg hl _ _ _ => simp [NNF.eval_or hg, hl]
  | stepOrRight _ hg _ hr _ _ _ => simp [NNF.eval_or hg, hr]

private inductive DetTerm (C : NNF ι N) (x : ι → Bool) (v : N) : Prop
  | balanced : C.eval x v = true → IsBalanced (C.vars v) → DetTerm C x v
  | smallOrLeft {l r : N} :
      ¬ IsBalanced (C.vars v) → C.gate v = .or l r → C.eval x l = true →
      3 * (C.vars l).card < Fintype.card ι → DetTerm C x v
  | smallOrRight {l r : N} :
      ¬ IsBalanced (C.vars v) → C.gate v = .or l r → C.eval x l = false → C.eval x r = true →
      3 * (C.vars r).card < Fintype.card ι → DetTerm C x v

private theorem detPath_target_term {C : NNF ι N} {x : ι → Bool} {u v : N}
    (hp : DetPath C x u v) : DetTerm C x v := by
  induction hp with
  | balanced h hb => exact .balanced h hb
  | smallOrLeft hnb hg hl hs => exact .smallOrLeft hnb hg hl hs
  | smallOrRight hnb hg hl hr hs => exact .smallOrRight hnb hg hl hr hs
  | stepAndLeft _ _ _ _ _ ih => exact ih
  | stepAndRight _ _ _ _ _ ih => exact ih
  | stepOrLeft _ _ _ _ _ ih => exact ih
  | stepOrRight _ _ _ _ _ _ ih => exact ih

private theorem detPath_vars_subset {C : NNF ι N} {x : ι → Bool} {u v : N}
    (hp : DetPath C x u v) : C.vars v ⊆ C.vars u := by
  induction hp with
  | balanced _ _ => exact Subset.rfl
  | smallOrLeft _ _ _ _ => exact Subset.rfl
  | smallOrRight _ _ _ _ _ => exact Subset.rfl
  | stepAndLeft _ hg _ _ _ ih => exact ih.trans (NNF.vars_and hg ▸ Finset.subset_union_left)
  | stepAndRight _ hg _ _ _ ih => exact ih.trans (NNF.vars_and hg ▸ Finset.subset_union_right)
  | stepOrLeft _ hg _ _ _ ih => exact ih.trans (NNF.vars_or hg ▸ Finset.subset_union_left)
  | stepOrRight _ hg _ _ _ _ ih => exact ih.trans (NNF.vars_or hg ▸ Finset.subset_union_right)

private theorem detPath_target_large {C : NNF ι N} {x : ι → Bool} {u v : N}
    (hp : DetPath C x u v) (hlarge : Fintype.card ι ≤ 3 * (C.vars u).card) :
    Fintype.card ι ≤ 3 * (C.vars v).card := by
  induction hp with
  | balanced _ _ => exact hlarge
  | smallOrLeft _ _ _ _ => exact hlarge
  | smallOrRight _ _ _ _ _ => exact hlarge
  | @stepAndLeft u l r _ hnb hg hcmp _ _ ih =>
    have hcard : (C.vars u).card ≤ (C.vars l).card + (C.vars r).card :=
      NNF.vars_and hg ▸ Finset.card_union_le _ _
    have hbig : 2 * Fintype.card ι < 3 * (C.vars u).card := by
      by_contra h; exact hnb (isBalanced_iff_card.mpr ⟨hlarge, by omega⟩)
    exact ih (by omega)
  | @stepAndRight u l r _ hnb hg hcmp _ _ ih =>
    have hcard : (C.vars u).card ≤ (C.vars l).card + (C.vars r).card :=
      NNF.vars_and hg ▸ Finset.card_union_le _ _
    have hbig : 2 * Fintype.card ι < 3 * (C.vars u).card := by
      by_contra h; exact hnb (isBalanced_iff_card.mpr ⟨hlarge, by omega⟩)
    exact ih (by omega)
  | stepOrLeft _ _ _ hns _ ih => exact ih (by omega)
  | stepOrRight _ _ _ _ hns _ ih => exact ih (by omega)

private theorem detPath_unique {C : NNF ι N} {x : ι → Bool} {u v₁ v₂ : N}
    (h1 : DetPath C x u v₁) (h2 : DetPath C x u v₂) : v₁ = v₂ := by
  induction h1 generalizing v₂ with
  | balanced _ hb =>
    cases h2 with
    | balanced => rfl
    | smallOrLeft hnb => exact absurd hb hnb
    | smallOrRight hnb => exact absurd hb hnb
    | stepAndLeft hnb => exact absurd hb hnb
    | stepAndRight hnb => exact absurd hb hnb
    | stepOrLeft hnb => exact absurd hb hnb
    | stepOrRight hnb => exact absurd hb hnb
  | smallOrLeft hnb hg hl hs =>
    cases h2 with
    | balanced _ hb => exact absurd hb hnb
    | smallOrLeft => rfl
    | smallOrRight => rfl
    | stepAndLeft _ hg' => rw [hg] at hg'; cases hg'
    | stepAndRight _ hg' => rw [hg] at hg'; cases hg'
    | stepOrLeft _ hg' _ hns => rw [hg] at hg'; cases hg'; exact absurd hs hns
    | stepOrRight _ hg' hl' => rw [hg] at hg'; cases hg'; simp [hl] at hl'
  | smallOrRight hnb hg hl _ hs =>
    cases h2 with
    | balanced _ hb => exact absurd hb hnb
    | smallOrLeft => rfl
    | smallOrRight => rfl
    | stepAndLeft _ hg' => rw [hg] at hg'; cases hg'
    | stepAndRight _ hg' => rw [hg] at hg'; cases hg'
    | stepOrLeft _ hg' hl' => rw [hg] at hg'; cases hg'; simp [hl] at hl'
    | stepOrRight _ hg' _ _ hns => rw [hg] at hg'; cases hg'; exact absurd hs hns
  | stepAndLeft hnb hg hcmp _ _ ih =>
    cases h2 with
    | balanced _ hb => exact absurd hb hnb
    | smallOrLeft _ hg' => rw [hg] at hg'; cases hg'
    | smallOrRight _ hg' => rw [hg] at hg'; cases hg'
    | stepAndLeft _ hg' _ _ hp' => rw [hg] at hg'; cases hg'; exact ih hp'
    | stepAndRight _ hg' hlt => rw [hg] at hg'; cases hg'; omega
    | stepOrLeft _ hg' => rw [hg] at hg'; cases hg'
    | stepOrRight _ hg' => rw [hg] at hg'; cases hg'
  | stepAndRight hnb hg hcmp _ _ ih =>
    cases h2 with
    | balanced _ hb => exact absurd hb hnb
    | smallOrLeft _ hg' => rw [hg] at hg'; cases hg'
    | smallOrRight _ hg' => rw [hg] at hg'; cases hg'
    | stepAndLeft _ hg' hle => rw [hg] at hg'; cases hg'; omega
    | stepAndRight _ hg' _ _ hp' => rw [hg] at hg'; cases hg'; exact ih hp'
    | stepOrLeft _ hg' => rw [hg] at hg'; cases hg'
    | stepOrRight _ hg' => rw [hg] at hg'; cases hg'
  | stepOrLeft hnb hg hl hns _ ih =>
    cases h2 with
    | balanced _ hb => exact absurd hb hnb
    | smallOrLeft _ hg' _ hs => rw [hg] at hg'; cases hg'; exact absurd hs hns
    | smallOrRight _ hg' hl' => rw [hg] at hg'; cases hg'; simp [hl] at hl'
    | stepAndLeft _ hg' => rw [hg] at hg'; cases hg'
    | stepAndRight _ hg' => rw [hg] at hg'; cases hg'
    | stepOrLeft _ hg' _ _ hp' => rw [hg] at hg'; cases hg'; exact ih hp'
    | stepOrRight _ hg' hl' => rw [hg] at hg'; cases hg'; simp [hl] at hl'
  | stepOrRight hnb hg hl _ hns _ ih =>
    cases h2 with
    | balanced _ hb => exact absurd hb hnb
    | smallOrLeft _ hg' hl' => rw [hg] at hg'; cases hg'; simp [hl] at hl'
    | smallOrRight _ hg' _ _ hs => rw [hg] at hg'; cases hg'; exact absurd hs hns
    | stepAndLeft _ hg' => rw [hg] at hg'; cases hg'
    | stepAndRight _ hg' => rw [hg] at hg'; cases hg'
    | stepOrLeft _ hg' hl' => rw [hg] at hg'; cases hg'; simp [hl] at hl'
    | stepOrRight _ hg' _ _ _ hp' => rw [hg] at hg'; cases hg'; exact ih hp'

private theorem exists_detPath (C : NNF ι N) (hn : 2 ≤ Fintype.card ι) (x : ι → Bool) (u : N)
    (heval : C.eval x u = true) (hlarge : Fintype.card ι ≤ 3 * (C.vars u).card) :
    ∃ v, DetPath C x u v := by
  induction u using NNF.induction_on with
  | h u ih =>
    by_cases hb : IsBalanced (C.vars u)
    · exact ⟨u, .balanced heval hb⟩
    have hbig : 2 * Fintype.card ι < 3 * (C.vars u).card := by
      by_contra h; exact hb (isBalanced_iff_card.mpr ⟨hlarge, by omega⟩)
    cases hg : C.gate u with
    | lit _ _ | const _ =>
      have := C.card_vars_le_one_of_not_gate (v := u) (by simp [hg])
      omega
    | and l r =>
      have hlt := C.and_lt u l r hg
      have hev := NNF.eval_and hg ▸ heval
      rw [Bool.and_eq_true] at hev
      have hcard : (C.vars u).card ≤ (C.vars l).card + (C.vars r).card :=
        NNF.vars_and hg ▸ Finset.card_union_le _ _
      by_cases hcmp : (C.vars r).card ≤ (C.vars l).card
      · obtain ⟨v, hv⟩ := ih l hlt.1 hev.1 (by omega)
        exact ⟨v, .stepAndLeft hb hg hcmp hev.2 hv⟩
      · have hlt_r : (C.vars l).card < (C.vars r).card := Nat.lt_of_not_le hcmp
        obtain ⟨v, hv⟩ := ih r hlt.2 hev.2 (by omega)
        exact ⟨v, .stepAndRight hb hg hlt_r hev.1 hv⟩
    | or l r =>
      have hlt := C.or_lt u l r hg
      have hev := NNF.eval_or hg ▸ heval
      rw [Bool.or_eq_true] at hev
      cases hl : C.eval x l with
      | true =>
        by_cases hs : 3 * (C.vars l).card < Fintype.card ι
        · exact ⟨u, .smallOrLeft hb hg hl hs⟩
        · obtain ⟨v, hv⟩ := ih l hlt.1 hl (by omega)
          exact ⟨v, .stepOrLeft hb hg hl hs hv⟩
      | false =>
        have hr : C.eval x r = true := by simpa [hl] using hev
        by_cases hs : 3 * (C.vars r).card < Fintype.card ι
        · exact ⟨u, .smallOrRight hb hg hl hr hs⟩
        · obtain ⟨v, hv⟩ := ih r hlt.2 hr (by omega)
          exact ⟨v, .stepOrRight hb hg hl hr hs hv⟩

private theorem detPath_piecewise {C : NNF ι N} (hdec : C.IsDecomposable) (hdet : C.IsDeterministic)
    {y z : ι → Bool} {u v : N} (hy : DetPath C y u v)
    (hout : ∀ i ∉ C.vars v, z i = y i) (htail : DetPath C z v v) :
    DetPath C z u v := by
  induction hy with
  | balanced _ _ => exact htail
  | smallOrLeft _ _ _ _ => exact htail
  | smallOrRight _ _ _ _ _ => exact htail
  | @stepAndLeft u l r v hnb hg hcmp hyr hsub ih =>
    have hvars_sub := detPath_vars_subset hsub
    have hdisj : Disjoint (C.vars l) (C.vars r) := hdec u l r hg
    have hzr : C.eval z r = C.eval y r := C.eval_congr r fun i hir =>
      hout i fun hiv => Finset.disjoint_left.mp hdisj (hvars_sub hiv) hir
    exact .stepAndLeft hnb hg hcmp (hzr.trans hyr) (ih hout htail)
  | @stepAndRight u l r v hnb hg hcmp hyl hsub ih =>
    have hvars_sub := detPath_vars_subset hsub
    have hdisj : Disjoint (C.vars l) (C.vars r) := hdec u l r hg
    have hzl : C.eval z l = C.eval y l := C.eval_congr l fun i hil =>
      hout i fun hiv => Finset.disjoint_left.mp hdisj hil (hvars_sub hiv)
    exact .stepAndRight hnb hg hcmp (hzl.trans hyl) (ih hout htail)
  | @stepOrLeft u l r v hnb hg _ hns _ ih =>
    have hz_sub := ih hout htail
    exact .stepOrLeft hnb hg (detPath_eval_start hz_sub) hns hz_sub
  | @stepOrRight u l r v hnb hg _ _ hns _ ih =>
    have hz_sub := ih hout htail
    have hzr : C.eval z r = true := detPath_eval_start hz_sub
    have hzl : C.eval z l = false := by
      cases hl : C.eval z l with
      | false => rfl
      | true => exact absurd ⟨hl, hzr⟩ (hdet u l r hg z)
    exact .stepOrRight hnb hg hzl hzr hns hz_sub

/-- Every deterministic decomposable NNF (`d-DNNF`) over `n ≥ 2` variables partitions its accepted
inputs into `C.size` **pairwise-disjoint** balanced rectangles. -/
theorem nnf_exists_disjoint_balanced_partition [Fintype N] {C : NNF ι N}
    (hdec : C.IsDecomposable) (hdet : C.IsDeterministic) (hn : 2 ≤ Fintype.card ι) :
    ∃ R : Fin C.size → Set (ι → Bool),
      (∀ i, IsBalancedRectangle (R i)) ∧
      (∀ i j, i ≠ j → Disjoint (R i) (R j)) ∧
      (⋃ i, R i = C.toFun ⁻¹' {true}) := by
  classical
  set n := Fintype.card ι
  let eN : N ≃ Fin C.size := Fintype.equivFin N
  by_cases hroot : 3 * (C.vars C.root).card < n
  · obtain ⟨X, hX, -, hXb⟩ := exists_isBalanced hn (Finset.subset_univ (C.vars C.root))
      (by omega) (by simp; omega)
    refine ⟨fun i => if eN.symm i = C.root then C.toFun ⁻¹' {true} else ∅,
      fun i => ?_, fun i j hij => ?_, ?_⟩
    · dsimp only
      split_ifs
      · refine isBalancedRectangle_of_piecewise_mem hXb fun x hx _ _ => ?_
        simp only [mem_preimage, mem_singleton_iff, NNF.toFun] at hx ⊢
        rwa [C.eval_congr C.root fun k hk => Finset.piecewise_eq_of_mem _ _ _ (hX hk)]
      · exact isBalancedRectangle_empty hXb
    · dsimp only
      split_ifs with hi hj
      · exact absurd (eN.symm.injective (hi.trans hj.symm)) hij
      · exact disjoint_bot_right
      · exact disjoint_bot_left
      · exact disjoint_bot_left
    · refine subset_antisymm (iUnion_subset fun i => by split_ifs <;> simp) ?_
      intro x hx
      exact mem_iUnion.mpr ⟨eN C.root, by simpa [eN.symm_apply_apply] using hx⟩
  · have hroot_ge : n ≤ 3 * (C.vars C.root).card := Nat.le_of_not_lt hroot
    let fiber : N → Set (ι → Bool) := fun v => {x | DetPath C x C.root v}
    obtain ⟨X₀, -, -, hX₀⟩ := exists_isBalanced hn (Finset.empty_subset Finset.univ)
      (by simp) (by simp; omega)
    have hbal_fiber : ∀ v : N, IsBalancedRectangle (fiber v) := by
      intro v
      by_cases hne : (fiber v).Nonempty
      · obtain ⟨x₀, hx₀⟩ := hne
        have hv_large : n ≤ 3 * (C.vars v).card := detPath_target_large hx₀ hroot_ge
        by_cases hbv : IsBalanced (C.vars v)
        · refine isBalancedRectangle_of_piecewise_mem hbv fun x hx y hy => ?_
          have hxv : C.eval x v = true := by
            cases detPath_target_term hx with
            | balanced h _ => exact h
            | smallOrLeft hnb => exact absurd hbv hnb
            | smallOrRight hnb => exact absurd hbv hnb
          have hzv : C.eval ((C.vars v).piecewise x y) v = true := by
            rw [C.eval_congr v fun i hi => Finset.piecewise_eq_of_mem _ _ _ hi]; exact hxv
          exact detPath_piecewise hdec hdet hy
            (fun i hi => Finset.piecewise_eq_of_notMem _ _ _ hi) (.balanced hzv hbv)
        · have hv_big : 2 * n < 3 * (C.vars v).card := by
            by_contra h; exact hbv (isBalanced_iff_card.mpr ⟨hv_large, by omega⟩)
          cases detPath_target_term hx₀ with
          | balanced _ hb => exact absurd hb hbv
          | @smallOrLeft l r _ hg _ hsl =>
            have hcard : (C.vars v).card ≤ (C.vars l).card + (C.vars r).card :=
              NNF.vars_or hg ▸ Finset.card_union_le _ _
            have hnsr : ¬ (3 * (C.vars r).card < n) := by omega
            obtain ⟨X, hlX, hXv, hXb⟩ := exists_isBalanced hn
              (NNF.vars_or hg ▸ Finset.subset_union_left) (by omega) (by omega)
            refine isBalancedRectangle_of_piecewise_mem hXb fun x hx y hy => ?_
            have hxl : C.eval x l = true := by
              cases detPath_target_term hx with
              | balanced _ hb => exact absurd hb hbv
              | smallOrLeft _ hg' hl' _ => rw [hg] at hg'; cases hg'; exact hl'
              | smallOrRight _ hg' _ _ hsr => rw [hg] at hg'; cases hg'; exact absurd hsr hnsr
            have hzl : C.eval (X.piecewise x y) l = true := by
              rw [C.eval_congr l fun i hi => Finset.piecewise_eq_of_mem _ _ _ (hlX hi)]; exact hxl
            exact detPath_piecewise hdec hdet hy
              (fun i hi => Finset.piecewise_eq_of_notMem _ _ _ fun hiX => hi (hXv hiX))
              (.smallOrLeft hbv hg hzl hsl)
          | @smallOrRight l r _ hg _ _ hsr =>
            have hcard : (C.vars v).card ≤ (C.vars l).card + (C.vars r).card :=
              NNF.vars_or hg ▸ Finset.card_union_le _ _
            have hnsl : ¬ (3 * (C.vars l).card < n) := by omega
            obtain ⟨X, hrX, hXv, hXb⟩ := exists_isBalanced hn
              (NNF.vars_or hg ▸ Finset.subset_union_right) (by omega) (by omega)
            refine isBalancedRectangle_of_piecewise_mem hXb fun x hx y hy => ?_
            have hxr : C.eval x r = true := by
              cases detPath_target_term hx with
              | balanced _ hb => exact absurd hb hbv
              | smallOrLeft _ hg' _ hsl => rw [hg] at hg'; cases hg'; exact absurd hsl hnsl
              | smallOrRight _ hg' _ hr' _ => rw [hg] at hg'; cases hg'; exact hr'
            have hzr : C.eval (X.piecewise x y) r = true := by
              rw [C.eval_congr r fun i hi => Finset.piecewise_eq_of_mem _ _ _ (hrX hi)]; exact hxr
            have hzl : C.eval (X.piecewise x y) l = false := by
              cases hl : C.eval (X.piecewise x y) l with
              | false => rfl
              | true => exact absurd ⟨hl, hzr⟩ (hdet v l r hg (X.piecewise x y))
            exact detPath_piecewise hdec hdet hy
              (fun i hi => Finset.piecewise_eq_of_notMem _ _ _ fun hiX => hi (hXv hiX))
              (.smallOrRight hbv hg hzl hzr hsr)
      · rw [Set.not_nonempty_iff_eq_empty.mp hne]
        exact isBalancedRectangle_empty hX₀
    refine ⟨fun i => fiber (eN.symm i), fun i => hbal_fiber _, fun i j hij => ?_, ?_⟩
    · rw [Set.disjoint_left]
      intro x hx1 hx2
      exact hij (eN.symm.injective (detPath_unique hx1 hx2))
    · refine subset_antisymm (iUnion_subset fun i x hx => detPath_eval_start hx) ?_
      intro x hx
      obtain ⟨v, hv⟩ := exists_detPath C hn x C.root hx hroot_ge
      exact mem_iUnion.mpr ⟨eN v, by simpa [fiber, eN.symm_apply_apply] using hv⟩

end DeterministicPartition

/-! ### Section 2: Sauerhoff's Function and Constant-Width Layered FBDD -/

section SauerhoffFBDD

/-- `gMod3 row` is true iff the Hamming weight of `row : Fin n → Bool` is divisible by `3`. -/
@[expose] def gMod3 {n : ℕ} (row : Fin n → Bool) : Bool :=
  decide ((Finset.univ.filter fun j : Fin n => row j = true).card % 3 = 0)

/-- Row-parity function `R_n(X) = ⨁_{i=1}^n g(X_{i, •})`. -/
@[expose] def sauerhoffR {n : ℕ} (X : Fin n × Fin n → Bool) : Bool :=
  decide (Odd (Finset.univ.filter fun i : Fin n => gMod3 (fun j => X (i, j)) = true).card)

/-- Column-parity function `C_n(X) = R_n(Xᵀ)`. -/
@[expose] def sauerhoffC {n : ℕ} (X : Fin n × Fin n → Bool) : Bool :=
  sauerhoffR (fun p => X (p.2, p.1))

/-- Sauerhoff's function `S_n(X) = R_n(X) ∨ C_n(X)`. -/
@[expose] def sauerhoffS {n : ℕ} (X : Fin n × Fin n → Bool) : Bool :=
  sauerhoffR X || sauerhoffC X

/-- Selector-guarded Sauerhoff function `S'_n(x, X) = (x ∧ R_n(X)) ∨ (¬x ∧ C_n(X))`. -/
@[expose] def sauerhoffS' {n : ℕ} (σ : Option (Fin n × Fin n) → Bool) : Bool :=
  (σ none && sauerhoffR (fun p => σ (some p))) ||
    (!σ none && sauerhoffC (fun p => σ (some p)))

/-- Characterization of `gMod3`. -/
theorem gMod3_eq {n : ℕ} (row : Fin n → Bool) :
    gMod3 row = decide ((Finset.univ.filter fun j : Fin n => row j = true).card % 3 = 0) := rfl

/-- Characterization of `sauerhoffR`. -/
theorem sauerhoffR_eq {n : ℕ} (X : Fin n × Fin n → Bool) :
    sauerhoffR X =
      decide (Odd (Finset.univ.filter fun i : Fin n => gMod3 (fun j => X (i, j)) = true).card) :=
  rfl

/-- Characterization of `sauerhoffC`. -/
theorem sauerhoffC_eq {n : ℕ} (X : Fin n × Fin n → Bool) :
    sauerhoffC X = sauerhoffR (fun p => X (p.2, p.1)) := rfl

/-- Characterization of `sauerhoffS`. -/
theorem sauerhoffS_eq {n : ℕ} (X : Fin n × Fin n → Bool) :
    sauerhoffS X = (sauerhoffR X || sauerhoffC X) := rfl

/-- Existentially quantifying the selector bit `none` from `sauerhoffS'` yields `sauerhoffS`. -/
theorem exists_sauerhoffS'_iff {n : ℕ} (X : Fin n × Fin n → Bool) :
    (∃ b : Bool, sauerhoffS' (Option.elim' b X) = true) ↔ sauerhoffS X = true := by
  simp only [sauerhoffS', sauerhoffS, Option.elim'_none, Option.elim'_some, Bool.or_eq_true,
    Bool.and_eq_true]
  constructor
  · rintro ⟨b, ⟨_, hR⟩ | ⟨_, hC⟩⟩
    · exact Or.inl hR
    · exact Or.inr hC
  · rintro (hR | hC)
    · exact ⟨true, Or.inl ⟨rfl, hR⟩⟩
    · exact ⟨false, Or.inr ⟨rfl, hC⟩⟩

private def encodeState (br : Bool) (par : Bool) (rem : Fin 3) : Fin 12 :=
  ⟨(if br then 0 else 6) + (if par then 3 else 0) + rem.val, by
    have := rem.isLt; cases br <;> cases par <;> simp <;> omega⟩

private def decodeBr (q : Fin 12) : Bool := decide (q.val < 6)
private def decodePar (q : Fin 12) : Bool := decide (3 ≤ q.val % 6)
private def decodeRem (q : Fin 12) : Fin 3 := ⟨q.val % 3, Nat.mod_lt _ (by omega)⟩

private theorem decode_encodeState (br par : Bool) (rem : Fin 3) :
    decodeBr (encodeState br par rem) = br ∧
    decodePar (encodeState br par rem) = par ∧
    decodeRem (encodeState br par rem) = rem := by
  have := rem.isLt
  refine ⟨?_, ?_, ?_⟩
  · simp only [decodeBr, encodeState]; cases br <;> cases par <;> simp <;> omega
  · simp only [decodePar, encodeState]; cases br <;> cases par <;> simp <;> omega
  · apply Fin.ext; simp only [decodeRem, encodeState]
    cases br <;> cases par <;> simp <;> omega

/-- Explicit read-once `LayeredFBDD` of width `12` and size `1 + 12 * (n * n + 1)` computing
`sauerhoffS'`. Layer `0` branches on the selector variable `none`, and layers `1..n²` run a
width-6 row-major OBDD for `R_n` on states `0..5` and a width-6 column-major OBDD for `C_n` on
states `6..11`. -/
def sauerhoffFBDD (n : ℕ) (hn : 1 ≤ n) : LayeredFBDD (Option (Fin n × Fin n)) where
  len := n * n + 1
  layerSize t := if t.val = 0 then 1 else 12
  start := ⟨0, by simp⟩
  var t q :=
    if ht : t.val = 0 then none
    else
      let k := t.val - 1
      have hk : k < n * n := by have := t.isLt; omega
      have hi : k / n < n := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
      have hj : k % n < n := Nat.mod_lt k (by omega)
      let q12 : Fin 12 := q.cast (by simp [ht])
      if decodeBr q12 then some (⟨k / n, hi⟩, ⟨k % n, hj⟩)
      else some (⟨k % n, hj⟩, ⟨k / n, hi⟩)
  step t q b :=
    if ht : t.val = 0 then
      (encodeState b false ⟨0, by omega⟩).cast (by simp)
    else
      let k := t.val - 1
      let q12 : Fin 12 := q.cast (by simp [ht])
      let br := decodeBr q12
      let par := decodePar q12
      let rem := (decodeRem q12).val
      let rem' := (rem + if b then 1 else 0) % 3
      let next :=
        if k % n + 1 = n then encodeState br (xor par (decide (rem' = 0))) ⟨0, by omega⟩
        else encodeState br par ⟨rem', Nat.mod_lt _ (by omega)⟩
      next.cast (by simp)
  accept q := decodePar (q.cast (by simp))

/-- The layered FBDD `sauerhoffFBDD n` has width at most `12`. -/
theorem width_sauerhoffFBDD_le (n : ℕ) (hn : 1 ≤ n) :
    (sauerhoffFBDD n hn).width ≤ 12 := by
  rw [LayeredFBDD.width_eq]
  rw [Finset.sup_le_iff]
  intro t _
  simp only [sauerhoffFBDD]
  split_ifs <;> omega

/-- The layered FBDD `sauerhoffFBDD n` has size `1 + 12 * (n * n) + 12` (`≤ 13 + 12 n²`). -/
theorem size_sauerhoffFBDD (n : ℕ) (hn : 1 ≤ n) :
    (sauerhoffFBDD n hn).size = 1 + 12 * (n * n + 1) := by
  rw [LayeredFBDD.size_eq]
  change ∑ t : Fin (n * n + 1 + 1), (if t.val = 0 then 1 else 12) = 1 + 12 * (n * n + 1)
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, ↓reduceIte, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Nat.mul_comm]

/-- `sauerhoffFBDD n` is read-once (`IsReadOnce`): on every path, layer `0` tests `none`, and
layers `1..n²` follow either the row-major or column-major bijection `Fin (n²) ≃ Fin n × Fin n`. -/
theorem isReadOnce_sauerhoffFBDD (n : ℕ) (hn : 1 ≤ n) :
    (sauerhoffFBDD n hn).IsReadOnce := by
  intro dirs
  let B := sauerhoffFBDD n hn
  have hbr : ∀ (k : ℕ) (hk : k + 1 ≤ B.len),
      decodeBr ((B.pathNode dirs (k + 1) hk).cast (by simp [B, sauerhoffFBDD])) = dirs ⟨0, by
        simp [sauerhoffFBDD]⟩ := by
    intro k
    induction k with
    | zero =>
      intro hk
      change decodeBr (encodeState (dirs ⟨0, _⟩) false ⟨0, _⟩) = _
      exact (decode_encodeState _ _ _).1
    | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      rw [LayeredFBDD.pathNode_succ]
      change decodeBr ((if (k % n + 1 = n) then _ else _)) = _
      split_ifs <;> exact (decode_encodeState _ _ _).1.trans hprev
  have hbr_t : ∀ (t : Fin B.len) (ht : t.val ≠ 0),
      decodeBr ((B.pathNode dirs t.val t.isLt.le).cast (by simp [B, sauerhoffFBDD, ht])) =
        dirs ⟨0, by simp [sauerhoffFBDD]⟩ := by
    intro ⟨v, hv⟩ ht
    cases v with
    | zero => exact absurd rfl ht
    | succ k => exact hbr k (Nat.le_of_lt hv)
  have hdiv_lt_n : ∀ (t : Fin B.len), t.val ≠ 0 → (t.val - 1) / n < n := fun t ht =>
    Nat.div_lt_of_lt_mul (by have := t.isLt; simp only [B, sauerhoffFBDD] at this; omega)
  have hvar_eq : ∀ (t : Fin B.len) (ht : t.val ≠ 0),
      B.var t (B.pathNode dirs t.val t.isLt.le) =
        if decodeBr ((B.pathNode dirs t.val t.isLt.le).cast (by simp [B, sauerhoffFBDD, ht]))
        then some ((⟨(t.val - 1) / n, hdiv_lt_n t ht⟩ : Fin n),
          (⟨(t.val - 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n))
        else some ((⟨(t.val - 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n),
          (⟨(t.val - 1) / n, hdiv_lt_n t ht⟩ : Fin n)) := by
    intro t ht
    change (if h : t.val = 0 then none else _) = _
    rw [dite_eq_right ht]
    rfl
  intro t₁ t₂ hEq
  by_cases h1 : t₁.val = 0
  · by_cases h2 : t₂.val = 0
    · exact Fin.ext (h1.trans h2.symm)
    · exfalso
      have hv1 : B.var t₁ (B.pathNode dirs t₁.val t₁.isLt.le) = none := by
        simp [B, sauerhoffFBDD, h1]
      have hv2 : B.var t₂ (B.pathNode dirs t₂.val t₂.isLt.le) ≠ none := by
        rw [hvar_eq t₂ h2]; split_ifs <;> simp
      exact hv2 (hEq.symm.trans hv1)
  · by_cases h2 : t₂.val = 0
    · exfalso
      have hv1 : B.var t₁ (B.pathNode dirs t₁.val t₁.isLt.le) ≠ none := by
        rw [hvar_eq t₁ h1]; split_ifs <;> simp
      have hv2 : B.var t₂ (B.pathNode dirs t₂.val t₂.isLt.le) = none := by
        simp [B, sauerhoffFBDD, h2]
      exact hv1 (hEq.trans hv2)
    · have hb1 := hbr_t t₁ h1
      have hb2 := hbr_t t₂ h2
      have hEq' := hEq
      change B.var t₁ (B.pathNode dirs t₁.val t₁.isLt.le) =
        B.var t₂ (B.pathNode dirs t₂.val t₂.isLt.le) at hEq'
      rw [hvar_eq t₁ h1, hvar_eq t₂ h2, hb1, hb2] at hEq'
      cases hdir : dirs ⟨0, by simp [sauerhoffFBDD]⟩ <;>
        simp only [hdir, ↓reduceIte, Bool.false_eq_true, Option.some.injEq, Prod.mk.injEq,
          Fin.mk.injEq] at hEq'
      · have hval : t₁.val - 1 = t₂.val - 1 := by
          rw [← Nat.div_add_mod (t₁.val - 1) n, ← Nat.div_add_mod (t₂.val - 1) n, hEq'.2, hEq'.1]
        exact Fin.ext (by omega)
      · have hval : t₁.val - 1 = t₂.val - 1 := by
          rw [← Nat.div_add_mod (t₁.val - 1) n, ← Nat.div_add_mod (t₂.val - 1) n, hEq'.1, hEq'.2]
        exact Fin.ext (by omega)

/-- `sauerhoffFBDD n` computes `sauerhoffS'`. -/
theorem eval_sauerhoffFBDD (n : ℕ) (hn : 1 ≤ n) (σ : Option (Fin n × Fin n) → Bool) :
    (sauerhoffFBDD n hn).eval σ = sauerhoffS' σ := by
  let B := sauerhoffFBDD n hn
  let X : Fin n × Fin n → Bool := fun p => σ (some p)
  let M : Fin n × Fin n → Bool := if σ none then X else fun p => X (p.2, p.1)
  have hinv : ∀ (k : ℕ) (hk : k ≤ n * n),
      let q : Fin 12 := (B.runTo σ (k + 1) (by simp [B, sauerhoffFBDD]; omega)).cast
        (by simp [B, sauerhoffFBDD])
      decodeBr q = σ none ∧
      decodePar q = decide (Odd (Finset.univ.filter fun i : Fin n =>
        i.val < k / n ∧ gMod3 (fun j => M (i, j)) = true).card) ∧
      (decodeRem q).val =
        (if hk_lt : k < n * n then
          (Finset.univ.filter fun j : Fin n =>
            j.val < k % n ∧ M (⟨k / n, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩, j) = true).card
            % 3
        else 0) := by
    intro k
    induction k with
    | zero =>
      intro hk
      have hq : (B.runTo σ 1 (by simp [B, sauerhoffFBDD])).cast
          (by simp [B, sauerhoffFBDD]) = encodeState (σ none) false ⟨0, by omega⟩ := rfl
      have hdec := decode_encodeState (σ none) false ⟨0, by omega⟩
      refine ⟨hq ▸ hdec.1, ?_, ?_⟩
      · change decodePar ((B.runTo σ 1 _).cast _) = _
        rw [hq, hdec.2.1]; simp
      · change (decodeRem ((B.runTo σ 1 _).cast _)).val = _
        rw [hq, hdec.2.2]
        split_ifs <;> simp
    | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      obtain ⟨hbr_p, hpar_p, hrem_p⟩ := hprev
      have hk_lt : k < n * n := by omega
      have hdiv_lt : k / n < n := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
      have hmod_lt : k % n < n := Nat.mod_lt k (by omega)
      let i₀ : Fin n := ⟨k / n, hdiv_lt⟩
      let j₀ : Fin n := ⟨k % n, hmod_lt⟩
      have hrem_p' : (decodeRem ((B.runTo σ (k + 1) (by simp [B, sauerhoffFBDD]; omega)).cast
          (by simp [B, sauerhoffFBDD]))).val =
          (Finset.univ.filter fun j : Fin n => j.val < k % n ∧ M (i₀, j) = true).card % 3 := by
        rw [hrem_p, dite_eq_left hk_lt]
      -- Value of the bit queried at step `k + 1`: it is `M (i₀, j₀)`.
      have hbit : σ (B.var ⟨k + 1, by simp [B, sauerhoffFBDD]; omega⟩
          (B.runTo σ (k + 1) (by simp [B, sauerhoffFBDD]; omega))) = M (i₀, j₀) := by
        simp only [B, sauerhoffFBDD, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
          Nat.add_sub_cancel]
        change σ (if decodeBr ((B.runTo σ (k + 1) _).cast _) then some (i₀, j₀)
          else some (j₀, i₀)) = _
        rw [hbr_p]
        cases h0 : σ none <;> simp [M, X, h0]
      -- Sum of first `k % n + 1` entries of row `i₀`.
      have hrow_step : (Finset.univ.filter fun j : Fin n =>
            j.val < k % n + 1 ∧ M (i₀, j) = true).card =
          (Finset.univ.filter fun j : Fin n => j.val < k % n ∧ M (i₀, j) = true).card +
            (if M (i₀, j₀) then 1 else 0) := by
        let S₁ := Finset.univ.filter fun j : Fin n => j.val < k % n ∧ M (i₀, j) = true
        let S₂ := Finset.univ.filter fun j : Fin n => j.val < k % n + 1 ∧ M (i₀, j) = true
        by_cases hM : M (i₀, j₀) = true
        · have hEq : S₂ = insert j₀ S₁ := by
            ext j
            simp only [S₂, S₁, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
            constructor
            · rintro ⟨hlt, hMj⟩
              by_cases hj : j = j₀
              · exact Or.inl hj
              · refine Or.inr ⟨?_, hMj⟩
                have : j.val ≠ j₀.val := fun h => hj (Fin.ext h)
                have : j₀.val = k % n := rfl
                omega
            · rintro (rfl | ⟨hlt, hMj⟩)
              · exact ⟨by simp [j₀], hM⟩
              · exact ⟨by omega, hMj⟩
          have hnot : j₀ ∉ S₁ := by simp [S₁, j₀]
          change S₂.card = S₁.card + (if M (i₀, j₀) = true then 1 else 0)
          rw [hEq, Finset.card_insert_of_notMem hnot, hM]; simp
        · have hEq : S₂ = S₁ := by
            ext j
            simp only [S₂, S₁, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨hlt, hMj⟩
              refine ⟨?_, hMj⟩
              by_contra hge
              have hj : j = j₀ := Fin.ext (by simp only [j₀]; omega)
              rw [hj] at hMj; exact hM hMj
            · rintro ⟨hlt, hMj⟩; exact ⟨by omega, hMj⟩
          change S₂.card = S₁.card + (if M (i₀, j₀) = true then 1 else 0)
          rw [hEq, ite_eq_right hM, add_zero]
      -- Unfold one step of `runTo`.
      have hstep_eq : (B.runTo σ (k + 2) (by simp [B, sauerhoffFBDD]; omega)).cast
          (by simp [B, sauerhoffFBDD]) =
          if k % n + 1 = n then
            encodeState (σ none)
              (xor (decide (Odd (Finset.univ.filter fun i : Fin n =>
                i.val < k / n ∧ gMod3 (fun j => M (i, j)) = true).card))
                (decide (((Finset.univ.filter fun j : Fin n =>
                  j.val < k % n + 1 ∧ M (i₀, j) = true).card) % 3 = 0)))
              ⟨0, by omega⟩
          else
            encodeState (σ none)
              (decide (Odd (Finset.univ.filter fun i : Fin n =>
                i.val < k / n ∧ gMod3 (fun j => M (i, j)) = true).card))
              ⟨((Finset.univ.filter fun j : Fin n =>
                j.val < k % n + 1 ∧ M (i₀, j) = true).card) % 3, Nat.mod_lt _ (by omega)⟩ := by
        rw [LayeredFBDD.runTo_succ, hbit]
        let qprev : Fin 12 := (B.runTo σ (k + 1) (by simp [B, sauerhoffFBDD]; omega)).cast
          (by simp [B, sauerhoffFBDD])
        change (if k % n + 1 = n then
          encodeState (decodeBr qprev)
            (xor (decodePar qprev)
              (decide (((decodeRem qprev).val + if M (i₀, j₀) then 1 else 0) % 3 = 0)))
            ⟨0, by omega⟩
          else
            encodeState (decodeBr qprev) (decodePar qprev)
              ⟨((decodeRem qprev).val + if M (i₀, j₀) then 1 else 0) % 3,
                Nat.mod_lt _ (by omega)⟩) = _
        rw [hbr_p, hpar_p, hrem_p']
        have hmod3 : ((Finset.univ.filter fun j : Fin n => j.val < k % n ∧ M (i₀, j) = true).card %
              3 + if M (i₀, j₀) = true then 1 else 0) % 3 =
            (Finset.univ.filter fun j : Fin n =>
              j.val < k % n + 1 ∧ M (i₀, j) = true).card % 3 := by
          rw [hrow_step, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        simp only [hmod3]
      dsimp only
      rw [hstep_eq]
      by_cases hend : k % n + 1 = n
      · rw [ite_eq_left hend]
        have hdiv_succ : (k + 1) / n = k / n + 1 := by
          have hk_eq : k + 1 = (k / n + 1) * n := by
            have := Nat.div_add_mod k n; nlinarith
          rw [hk_eq, Nat.mul_div_cancel _ (by omega)]
        have hmod_succ : (k + 1) % n = 0 := by
          have hk_eq : k + 1 = (k / n + 1) * n := by
            have := Nat.div_add_mod k n; nlinarith
          rw [hk_eq, Nat.mul_mod_left]
        have hfull_row : (Finset.univ.filter fun j : Fin n =>
              j.val < k % n + 1 ∧ M (i₀, j) = true) =
            (Finset.univ.filter fun j : Fin n => M (i₀, j) = true) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hend, j.isLt]
        refine ⟨(decode_encodeState _ _ _).1, ?_, ?_⟩
        · rw [(decode_encodeState _ _ _).2.1, hdiv_succ, hfull_row]
          let R₁ := Finset.univ.filter fun i : Fin n =>
            i.val < k / n ∧ gMod3 (fun j => M (i, j)) = true
          let R₂ := Finset.univ.filter fun i : Fin n =>
            i.val < k / n + 1 ∧ gMod3 (fun j => M (i, j)) = true
          change xor (decide (Odd R₁.card)) (gMod3 (fun j => M (i₀, j))) = decide (Odd R₂.card)
          by_cases hg : gMod3 (fun j => M (i₀, j)) = true
          · have hEq : R₂ = insert i₀ R₁ := by
              ext i
              simp only [R₂, R₁, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
              constructor
              · rintro ⟨hlt, hgi⟩
                by_cases hi : i = i₀
                · exact Or.inl hi
                · refine Or.inr ⟨?_, hgi⟩
                  have : i.val ≠ i₀.val := fun h => hi (Fin.ext h)
                  have : i₀.val = k / n := rfl
                  omega
              · rintro (rfl | ⟨hlt, hgi⟩)
                · exact ⟨by simp [i₀], hg⟩
                · exact ⟨by omega, hgi⟩
            have hnot : i₀ ∉ R₁ := by simp [R₁, i₀]
            rw [hEq, Finset.card_insert_of_notMem hnot, hg, Bool.xor_true]
            by_cases hodd : Odd R₁.card
            · have hev : ¬ Odd (R₁.card + 1) := by
                rw [Nat.odd_iff] at hodd ⊢; omega
              simp [hodd, hev]
            · have hodd' : Odd (R₁.card + 1) := by
                rw [Nat.odd_iff] at hodd ⊢; omega
              simp [hodd, hodd']
          · have hEq : R₂ = R₁ := by
              ext i
              simp only [R₂, R₁, Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨hlt, hgi⟩
                refine ⟨?_, hgi⟩
                by_contra hge
                have hi : i = i₀ := Fin.ext (by simp only [i₀]; omega)
                rw [hi] at hgi; exact hg hgi
              · rintro ⟨hlt, hgi⟩; exact ⟨by omega, hgi⟩
            rw [hEq, Bool.eq_false_iff.mpr hg, Bool.xor_false]
        · rw [(decode_encodeState _ _ _).2.2, hmod_succ]
          split_ifs <;> simp
      · rw [ite_eq_right hend]
        have hlt_mod : k % n + 1 < n := by omega
        have hdiv_same : (k + 1) / n = k / n := by
          have hk_eq : k + 1 = n * (k / n) + (k % n + 1) := by
            have := Nat.div_add_mod k n; omega
          rw [hk_eq, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hlt_mod, add_zero]
        have hmod_same : (k + 1) % n = k % n + 1 := by
          have hk_eq : k + 1 = n * (k / n) + (k % n + 1) := by
            have := Nat.div_add_mod k n; omega
          rw [hk_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt_mod]
        have hk1_lt : k + 1 < n * n := by
          have := Nat.div_add_mod k n
          have : k / n + 1 ≤ n := hdiv_lt
          nlinarith
        refine ⟨(decode_encodeState _ _ _).1, ?_, ?_⟩
        · rw [(decode_encodeState _ _ _).2.1, hdiv_same]
        · rw [(decode_encodeState _ _ _).2.2, dite_eq_left hk1_lt, hmod_same]
          have hi_eq : (⟨(k + 1) / n, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩ : Fin n) = i₀ :=
            Fin.ext hdiv_same
          simp only [hi_eq]
  have hfinal := hinv (n * n) le_rfl
  obtain ⟨-, hpar, -⟩ := hfinal
  rw [LayeredFBDD.eval_eq]
  change decodePar ((B.runTo σ (n * n + 1) le_rfl).cast _) = sauerhoffS' σ
  rw [hpar]
  have hdiv_n : n * n / n = n := Nat.mul_div_cancel _ (by omega)
  rw [hdiv_n]
  have hfilt : (Finset.univ.filter fun i : Fin n =>
      i.val < n ∧ gMod3 (fun j => M (i, j)) = true) =
      (Finset.univ.filter fun i : Fin n => gMod3 (fun j => M (i, j)) = true) := by
    ext i; simp
  rw [hfilt]
  cases h0 : σ none <;> simp [sauerhoffS', sauerhoffR, sauerhoffC, M, X, h0]

end SauerhoffFBDD

end Papers.lipics_stacs_2019_18
