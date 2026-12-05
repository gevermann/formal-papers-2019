module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   S. Ramkumar, C. Ganesa Moorthy, "Urysohn Lemmas in Topological Vector Spaces",
   arXiv:1902.08591v1, https://arxiv.org/abs/1902.08591. Original paper copyright (c) 2019
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_1902_08591.Separation

import Mathlib.Topology.UrysohnsLemma

/-!
# Urysohn Lemmas in Topological Vector Spaces

This module formalizes the First and Second Urysohn Lemmas for subsets of real topological vector
spaces, constructing `[0, 1]`-valued continuous separating functions whose zero-extensions are
quasiconvex via the dyadic approximation scheme in Mathlib's `Urysohns.CU`.

## Main declarations

* First Urysohn Lemma for convex normal subsets:
  * `Papers.arxiv_1902_08591.IsConvexNormal.exists_continuous_quasiconvex_zero_one`
  * `Papers.arxiv_1902_08591.IsConvexNormal.exists_continuous_quasiconvex_zero_one_image`
  * `Papers.arxiv_1902_08591.IsConvexNormal.isQuasiconvexCompletelyRegular`
* Second Urysohn Lemma for locally compact subspaces:
  * `Papers.arxiv_1902_08591.exists_continuous_hasCompactSupport_quasiconvex`
  * `Papers.arxiv_1902_08591.WithSeminorms.exists_continuous_hasCompactSupport_quasiconvex`
  * `Papers.arxiv_1902_08591.exists_continuous_hasCompactSupport_quasiconvex_image`
* Intended-domain joint-satisfiability witnesses on `EuclideanSpace ℝ (Fin 2)`:
  * `Papers.arxiv_1902_08591.firstUrysohn_closedUnitBall_finTwo`
  * `Papers.arxiv_1902_08591.secondUrysohn_closedHalfPlane_finTwo`

## Source correspondence

Formalizes First Urysohn lemma 8 and Second Urysohn lemma 10 of `main.tex` (`arXiv:1902.08591v1`):
* First Urysohn lemma 8 (`lines 60–65`, with `Convex ℝ A` restored and generalized to arbitrary
  nonempty closed `A₀`):
  `Papers.arxiv_1902_08591.IsConvexNormal.exists_continuous_quasiconvex_zero_one`,
  `Papers.arxiv_1902_08591.IsConvexNormal.exists_continuous_quasiconvex_zero_one_image`,
  `Papers.arxiv_1902_08591.IsConvexNormal.isQuasiconvexCompletelyRegular`.
* Second Urysohn lemma 10 (`lines 71–74`, with `Convex ℝ A` restored and generalized without
  `IsLocallyConvexSubset`, uniform completeness of `A`, or `A₀.Nonempty`):
  `Papers.arxiv_1902_08591.exists_continuous_hasCompactSupport_quasiconvex`,
  `Papers.arxiv_1902_08591.WithSeminorms.exists_continuous_hasCompactSupport_quasiconvex`,
  `Papers.arxiv_1902_08591.exists_continuous_hasCompactSupport_quasiconvex_image`.

## Formalization notes

Both First Urysohn lemma 8 (`main.tex`, `line 61`) and Second Urysohn lemma 10 (`main.tex`,
`line 72`) omit the hypothesis that the ambient subset `A` is convex (their proofs on `lines 63`
and `74` also write `A ⊆ U_0` in place of `A_0 ⊆ U_0`), and literal image equalities such as
`f '' A₀ = {0}` or `f '' Bᶜ = {1}` require the corresponding sets to be nonempty. Here we restore
`Convex ℝ A`, generalize First Urysohn lemma 8 to arbitrary nonempty closed subsets `A₀`,
generalize Second Urysohn lemma 10 by omitting `IsLocallyConvexSubset A`, uniform completeness of
`A`, and `A₀.Nonempty`, and record explicit image variants under nonemptiness hypotheses.
-/

public section

open Filter Set Topology
open scoped Pointwise

namespace Papers.arxiv_1902_08591

section Helpers

private lemma convex_image_closure_subtype {X : Type*} [AddCommGroup X] [Module ℝ X]
    [TopologicalSpace X] [IsTopologicalAddGroup X] [ContinuousConstSMul ℝ X]
    {A : Set X} (hA : Convex ℝ A) {S : Set A} (hS : Convex ℝ (Subtype.val '' S)) :
    Convex ℝ (Subtype.val '' closure S) := by
  rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image, Subtype.image_preimage_coe]
  exact hA.inter hS.closure

private lemma image_eq_singleton_of_eqOn {α β : Type*} {f : α → β} {s : Set α} {c : β}
    (hs : s.Nonempty) (h : Set.EqOn f (Function.const α c) s) :
    f '' s = {c} := by
  refine Set.Subset.antisymm (Set.image_subset_iff.mpr fun x hx ↦ h hx) ?_
  rintro _ rfl
  obtain ⟨x, hx⟩ := hs
  exact ⟨x, hx, h hx⟩

private lemma approx_right_eq_zero_of_left_lt_one {X : Type*} [TopologicalSpace X]
    {P : Set X → Set X → Prop} (c : Urysohns.CU P) (n : ℕ) {x : X}
    (hx : c.left.approx n x < 1) :
    c.right.approx n x = 0 := by
  have hmem : x ∈ c.left.U := by
    by_contra hnot
    have h1 := c.left.approx_of_notMem_U n hnot
    linarith
  exact c.right.approx_of_mem_C n (c.left_U_subset_right_C hmem)

private lemma convex_sublevel_approx_of_lt_zero {X : Type*} [AddCommMonoid X] [Module ℝ X]
    [TopologicalSpace X] {A : Set X} {P : Set A → Set A → Prop} (c : Urysohns.CU P) (n : ℕ)
    {r : ℝ} (hr : r < 0) :
    Convex ℝ (Subtype.val '' {x : A | c.approx n x ≤ r}) := by
  have hempty : {x : A | c.approx n x ≤ r} = ∅ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
    exact hr.trans_le (c.approx_nonneg n x)
  rw [hempty, Set.image_empty]
  exact convex_empty

private lemma convex_sublevel_approx_of_one_le {X : Type*} [AddCommMonoid X] [Module ℝ X]
    [TopologicalSpace X] {A : Set X} (hA_conv : Convex ℝ A) {P : Set A → Set A → Prop}
    (c : Urysohns.CU P) (n : ℕ) {r : ℝ} (hr : 1 ≤ r) :
    Convex ℝ (Subtype.val '' {x : A | c.approx n x ≤ r}) := by
  have huniv : {x : A | c.approx n x ≤ r} = Set.univ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact (c.approx_le_one n x).trans hr
  rw [huniv, Subtype.coe_image_univ]
  exact hA_conv

private lemma quasiconvexOn_subspaceExtend_approx {X : Type*} [AddCommMonoid X] [Module ℝ X]
    [TopologicalSpace X] {A : Set X} (hA_conv : Convex ℝ A) {P : Set A → Set A → Prop}
    (hP_conv : ∀ c u, P c u → Convex ℝ (Subtype.val '' u)) (c : Urysohns.CU P) (n : ℕ) :
    QuasiconvexOn ℝ A (subspaceExtend A (c.approx n)) := by
  rw [quasiconvexOn_subspaceExtend_iff]
  induction n generalizing c with
  | zero =>
    intro r
    rcases lt_or_ge r 0 with hr0 | hr0
    · exact convex_sublevel_approx_of_lt_zero c 0 hr0
    · rcases lt_or_ge r 1 with hr1 | hr1
      · have heq : {x : A | c.approx 0 x ≤ r} = c.U := by
          ext x
          simp only [Set.mem_ofPred_eq, Urysohns.CU.approx]
          by_cases hx : x ∈ c.U
          · simp [hx, hr0]
          · simp [hx, hr1]
        rw [heq]
        exact hP_conv c.C c.U c.P_C_U
      · exact convex_sublevel_approx_of_one_le hA_conv c 0 hr1
  | succ n ih =>
    intro r
    rcases lt_or_ge r 0 with hr0 | hr0
    · exact convex_sublevel_approx_of_lt_zero c (n + 1) hr0
    · rcases lt_or_ge r (1 / 2) with hr_half | hr_half
      · have heq : {x : A | c.approx (n + 1) x ≤ r} = {x : A | c.left.approx n x ≤ 2 * r} := by
          ext x
          simp only [Set.mem_ofPred_eq, Urysohns.CU.approx, midpoint_eq_smul_add, invOf_eq_inv,
            smul_eq_mul, ← div_eq_inv_mul]
          constructor
          · intro hle
            have hR : 0 ≤ c.right.approx n x := c.right.approx_nonneg n x
            linarith
          · intro hle
            have hlt : c.left.approx n x < 1 := by linarith
            have hR0 : c.right.approx n x = 0 := approx_right_eq_zero_of_left_lt_one c n hlt
            rw [hR0]
            linarith
        rw [heq]
        exact ih c.left (2 * r)
      · rcases lt_or_ge r 1 with hr1 | hr1
        · have heq :
              {x : A | c.approx (n + 1) x ≤ r} = {x : A | c.right.approx n x ≤ 2 * r - 1} := by
            ext x
            simp only [Set.mem_ofPred_eq, Urysohns.CU.approx, midpoint_eq_smul_add, invOf_eq_inv,
              smul_eq_mul, ← div_eq_inv_mul]
            constructor
            · intro hle
              by_cases hL : c.left.approx n x < 1
              · rw [approx_right_eq_zero_of_left_lt_one c n hL]
                linarith
              · have hL1 : 1 ≤ c.left.approx n x := le_of_not_gt hL
                linarith
            · intro hle
              have hL1 : c.left.approx n x ≤ 1 := c.left.approx_le_one n x
              linarith
          rw [heq]
          exact ih c.right (2 * r - 1)
        · exact convex_sublevel_approx_of_one_le hA_conv c (n + 1) hr1

private lemma quasiconvexOn_subspaceExtend_lim {X : Type*} [AddCommMonoid X] [Module ℝ X]
    [TopologicalSpace X] {A : Set X} (hA_conv : Convex ℝ A) {P : Set A → Set A → Prop}
    (hP_conv : ∀ c u, P c u → Convex ℝ (Subtype.val '' u)) (c : Urysohns.CU P) :
    QuasiconvexOn ℝ A (subspaceExtend A c.lim) := by
  rw [quasiconvexOn_subspaceExtend_iff]
  intro r
  have hsub : {x : A | c.lim x ≤ r} = ⋂ n : ℕ, {x : A | c.approx n x ≤ r} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    exact ciSup_le_iff (c.bddAbove_range_approx x)
  rw [hsub, Subtype.val_injective.injOn.image_iInter_eq]
  refine convex_iInter fun n ↦ ?_
  exact (quasiconvexOn_subspaceExtend_iff (c.approx n)).mp
    (quasiconvexOn_subspaceExtend_approx hA_conv hP_conv c n) r

end Helpers

section FirstUrysohnLemma

/-- **First Urysohn Lemma** for convex normal subsets of real topological modules: if `A` is
convex and convex normal, `A₀` is a nonempty closed subset of `A`, and `B` is an open convex subset
of `A` containing `A₀`, then there exists a continuous `[0, 1]`-valued function `f : C(A, ℝ)`
vanishing on `A₀`, equal to `1` on `Bᶜ`, and having quasiconvex zero-extension `subspaceExtend A f`.
This restores the missing convexity hypothesis `Convex ℝ A` and generalizes `A₀` to arbitrary
nonempty closed subsets. -/
theorem IsConvexNormal.exists_continuous_quasiconvex_zero_one
    {X : Type*} [AddCommMonoid X] [Module ℝ X] [TopologicalSpace X] {A : Set X}
    (hA_conv : Convex ℝ A) (hA_norm : IsConvexNormal A) {A₀ B : Set A}
    (hA₀_ne : A₀.Nonempty) (hA₀_closed : IsClosed A₀) (hB_open : IsOpen B)
    (hB_conv : Convex ℝ (Subtype.val '' B)) (hA₀B : A₀ ⊆ B) :
    ∃ f : C(A, ℝ), Set.EqOn f 0 A₀ ∧ Set.EqOn f 1 Bᶜ ∧
      (∀ x, f x ∈ Set.Icc (0 : ℝ) 1) ∧ QuasiconvexOn ℝ A (subspaceExtend A f) := by
  let P : Set A → Set A → Prop := fun C U ↦ C.Nonempty ∧ Convex ℝ (Subtype.val '' U)
  let c : Urysohns.CU P :=
    { C := A₀
      U := B
      P_C_U := ⟨hA₀_ne, hB_conv⟩
      closed_C := hA₀_closed
      open_U := hB_open
      subset := hA₀B
      hP := by
        intro c u hc_closed ⟨hc_ne, hu_conv⟩ hu_open hcu
        obtain ⟨v, hv_open, hv_conv, hcv, hv_cl⟩ :=
          (isConvexNormal_iff.mp hA_norm).2 c u hc_ne hc_closed hu_open hu_conv hcu
        exact ⟨v, hv_open, hcv, hv_cl, ⟨hc_ne, hv_conv⟩,
          ⟨hc_ne.mono (hcv.trans subset_closure), hu_conv⟩⟩ }
  exact ⟨⟨c.lim, c.continuous_lim⟩, c.lim_of_mem_C,
    fun x hx ↦ c.lim_of_notMem_U x hx, c.lim_mem_Icc,
    quasiconvexOn_subspaceExtend_lim hA_conv (fun _ _ h ↦ h.2) c⟩

/-- Image-equality form of the First Urysohn Lemma: under the hypotheses of
`IsConvexNormal.exists_continuous_quasiconvex_zero_one` together with `Bᶜ.Nonempty`, the separating
function satisfies the literal image identities `f '' A₀ = {0}` and `f '' Bᶜ = {1}`. -/
theorem IsConvexNormal.exists_continuous_quasiconvex_zero_one_image
    {X : Type*} [AddCommMonoid X] [Module ℝ X] [TopologicalSpace X] {A : Set X}
    (hA_conv : Convex ℝ A) (hA_norm : IsConvexNormal A) {A₀ B : Set A}
    (hA₀_ne : A₀.Nonempty) (hA₀_closed : IsClosed A₀) (hB_open : IsOpen B)
    (hB_conv : Convex ℝ (Subtype.val '' B)) (hA₀B : A₀ ⊆ B) (hBc : Bᶜ.Nonempty) :
    ∃ f : C(A, ℝ), f '' A₀ = {0} ∧ f '' Bᶜ = {1} ∧
      (∀ x, f x ∈ Set.Icc (0 : ℝ) 1) ∧ QuasiconvexOn ℝ A (subspaceExtend A f) := by
  obtain ⟨f, hf0, hf1, hf_icc, hf_qc⟩ :=
    hA_norm.exists_continuous_quasiconvex_zero_one
      hA_conv hA₀_ne hA₀_closed hB_open hB_conv hA₀B
  exact ⟨f, image_eq_singleton_of_eqOn hA₀_ne hf0,
    image_eq_singleton_of_eqOn hBc hf1, hf_icc, hf_qc⟩

/-- Every $T_1$ convex, convex normal subset of a real topological module is quasiconvex completely
regular. -/
theorem IsConvexNormal.isQuasiconvexCompletelyRegular
    {X : Type*} [AddCommMonoid X] [Module ℝ X] [TopologicalSpace X] {A : Set X} [T1Space A]
    (hA_norm : IsConvexNormal A) (hA_conv : Convex ℝ A) :
    IsQuasiconvexCompletelyRegular A := by
  refine isQuasiconvexCompletelyRegular_iff.mpr ⟨hA_conv, fun x B hB_open hB_conv hxB ↦ ?_⟩
  obtain ⟨f, hf0, hf1, hf_icc, hf_qc⟩ :=
    hA_norm.exists_continuous_quasiconvex_zero_one hA_conv (Set.singleton_nonempty x)
      isClosed_singleton hB_open hB_conv (Set.singleton_subset_iff.mpr hxB)
  exact ⟨f, hf0 (Set.mem_singleton x), hf1, hf_icc, hf_qc⟩

end FirstUrysohnLemma

section SecondUrysohnLemma

/-- **Second Urysohn Lemma** in locally compact subspaces of locally convex real topological vector
spaces: if `A` is convex and locally compact, `A₀` is a compact subset of `A` with convex ambient
image, and `B` is an open subset of `A` with convex ambient image containing `A₀`, then there exists
a compactly supported continuous `[0, 1]`-valued function `f : C(A, ℝ)` equal to `1` on `A₀` and
`0` on `Bᶜ` such that `subspaceExtend A (1 - f)` is quasiconvex. This restores `Convex ℝ A` and
omits `IsLocallyConvexSubset A`, uniform completeness of `A`, and `A₀.Nonempty`. -/
theorem exists_continuous_hasCompactSupport_quasiconvex
    {X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [ContinuousConstSMul ℝ X] [LocallyConvexSpace ℝ X] {A : Set X} (hA_conv : Convex ℝ A)
    [LocallyCompactSpace A] {A₀ B : Set A} (hA₀_comp : IsCompact A₀)
    (hA₀_conv : Convex ℝ (Subtype.val '' A₀)) (hB_open : IsOpen B)
    (hB_conv : Convex ℝ (Subtype.val '' B)) (hA₀B : A₀ ⊆ B) :
    ∃ f : C(A, ℝ), HasCompactSupport f ∧ Set.EqOn f 1 A₀ ∧ Set.EqOn f 0 Bᶜ ∧
      (∀ x, f x ∈ Set.Icc (0 : ℝ) 1) ∧ QuasiconvexOn ℝ A (subspaceExtend A (1 - f)) := by
  obtain ⟨U₁, hU₁_open, hU₁_conv, hA₀U₁, hU₁_cl_sub, hU₁_cl_comp⟩ :=
    exists_isOpen_convex_isCompact_closure hA₀_comp hA₀_conv hB_open hB_conv hA₀B
  obtain ⟨U₀, _, hU₀_conv, hA₀U₀, hU₀_cl_sub, hU₀_cl_comp⟩ :=
    exists_isOpen_convex_isCompact_closure hA₀_comp hA₀_conv hU₁_open hU₁_conv hA₀U₁
  let P : Set A → Set A → Prop :=
    fun C U ↦ IsCompact C ∧ Convex ℝ (Subtype.val '' C) ∧ Convex ℝ (Subtype.val '' U)
  let c : Urysohns.CU P :=
    { C := closure U₀
      U := U₁
      P_C_U := ⟨hU₀_cl_comp, convex_image_closure_subtype hA_conv hU₀_conv, hU₁_conv⟩
      closed_C := isClosed_closure
      open_U := hU₁_open
      subset := hU₀_cl_sub
      hP := by
        intro c u _ ⟨hc_comp, hc_conv, hu_conv⟩ hu_open hcu
        obtain ⟨v, hv_open, hv_conv, hcv, hv_cl_sub, hv_cl_comp⟩ :=
          exists_isOpen_convex_isCompact_closure hc_comp hc_conv hu_open hu_conv hcu
        exact ⟨v, hv_open, hcv, hv_cl_sub, ⟨hc_comp, hc_conv, hv_conv⟩,
          ⟨hv_cl_comp, convex_image_closure_subtype hA_conv hv_conv, hu_conv⟩⟩ }
  let g : C(A, ℝ) := ⟨c.lim, c.continuous_lim⟩
  let f : C(A, ℝ) := 1 - g
  refine ⟨f, ?_, ?_, ?_, ?_, ?_⟩
  · refine HasCompactSupport.intro' hU₁_cl_comp isClosed_closure fun x hx ↦ ?_
    have hxU₁ : x ∉ U₁ := fun hx' ↦ hx (subset_closure hx')
    change 1 - c.lim x = 0
    rw [c.lim_of_notMem_U x hxU₁, sub_self]
  · intro x hx
    change 1 - c.lim x = 1
    rw [c.lim_of_mem_C x (hA₀U₀.trans subset_closure hx), sub_zero]
  · intro x hx
    have hxU₁ : x ∉ U₁ := fun hx' ↦ hx (hU₁_cl_sub (subset_closure hx'))
    change 1 - c.lim x = 0
    rw [c.lim_of_notMem_U x hxU₁, sub_self]
  · intro x
    have hmem := c.lim_mem_Icc x
    change 1 - c.lim x ∈ Set.Icc (0 : ℝ) 1
    exact ⟨sub_nonneg.mpr hmem.2, sub_le_self 1 hmem.1⟩
  · refine (quasiconvexOn_subspaceExtend_congr fun x ↦ ?_).mpr
      (quasiconvexOn_subspaceExtend_lim hA_conv (fun _ _ h ↦ h.2.2) c)
    simp [f, g]

/-- Specialization of `Papers.arxiv_1902_08591.exists_continuous_hasCompactSupport_quasiconvex` to
a real topological vector space whose topology is induced by a family of seminorms, restoring
`Convex ℝ A` and omitting `IsLocallyConvexSubset A`, uniform completeness of `A`, and
`A₀.Nonempty`. -/
theorem WithSeminorms.exists_continuous_hasCompactSupport_quasiconvex
    {X ι : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    (p : SeminormFamily ℝ X ι) (hp : WithSeminorms p) {A : Set X} (hA_conv : Convex ℝ A)
    [LocallyCompactSpace A] {A₀ B : Set A} (hA₀_comp : IsCompact A₀)
    (hA₀_conv : Convex ℝ (Subtype.val '' A₀)) (hB_open : IsOpen B)
    (hB_conv : Convex ℝ (Subtype.val '' B)) (hA₀B : A₀ ⊆ B) :
    ∃ f : C(A, ℝ), HasCompactSupport f ∧ Set.EqOn f 1 A₀ ∧ Set.EqOn f 0 Bᶜ ∧
      (∀ x, f x ∈ Set.Icc (0 : ℝ) 1) ∧ QuasiconvexOn ℝ A (subspaceExtend A (1 - f)) := by
  have hgrp : IsTopologicalAddGroup X := hp.isTopologicalAddGroup
  have hsmul : ContinuousSMul ℝ X := hp.continuousSMul
  have hlc : LocallyConvexSpace ℝ X := hp.toLocallyConvexSpace
  exact Papers.arxiv_1902_08591.exists_continuous_hasCompactSupport_quasiconvex
    hA_conv hA₀_comp hA₀_conv hB_open hB_conv hA₀B

/-- Image-equality form of the Second Urysohn Lemma: adding `A₀.Nonempty` and `Bᶜ.Nonempty` to
`Papers.arxiv_1902_08591.exists_continuous_hasCompactSupport_quasiconvex` yields the literal image
identities `f '' A₀ = {1}` and `f '' Bᶜ = {0}`. -/
theorem exists_continuous_hasCompactSupport_quasiconvex_image
    {X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [ContinuousConstSMul ℝ X] [LocallyConvexSpace ℝ X] {A : Set X} (hA_conv : Convex ℝ A)
    [LocallyCompactSpace A] {A₀ B : Set A} (hA₀_comp : IsCompact A₀)
    (hA₀_conv : Convex ℝ (Subtype.val '' A₀)) (hB_open : IsOpen B)
    (hB_conv : Convex ℝ (Subtype.val '' B)) (hA₀B : A₀ ⊆ B)
    (hA₀_ne : A₀.Nonempty) (hBc : Bᶜ.Nonempty) :
    ∃ f : C(A, ℝ), HasCompactSupport f ∧ f '' A₀ = {1} ∧ f '' Bᶜ = {0} ∧
      (∀ x, f x ∈ Set.Icc (0 : ℝ) 1) ∧ QuasiconvexOn ℝ A (subspaceExtend A (1 - f)) := by
  obtain ⟨f, hf_supp, hf1, hf0, hf_icc, hf_qc⟩ :=
    exists_continuous_hasCompactSupport_quasiconvex hA_conv hA₀_comp hA₀_conv hB_open hB_conv hA₀B
  exact ⟨f, hf_supp, image_eq_singleton_of_eqOn hA₀_ne hf1,
    image_eq_singleton_of_eqOn hBc hf0, hf_icc, hf_qc⟩

end SecondUrysohnLemma

section Witnesses

/-- Intended-domain witness for the First Urysohn Lemma: separating a closed segment inside
`{x | ‖x‖ < 1 / 2}` on the compact convex closed unit ball in `EuclideanSpace ℝ (Fin 2)`. -/
theorem firstUrysohn_closedUnitBall_finTwo :
    let A : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    let A₀ : Set A := (↑) ⁻¹' segment ℝ (0 : EuclideanSpace ℝ (Fin 2)) !₂[1 / 4, 0]
    let B : Set A := {x | ‖x.1‖ < 1 / 2}
    ∃ f : C(A, ℝ), f '' A₀ = {0} ∧ f '' Bᶜ = {1} ∧
      (∀ x, f x ∈ Set.Icc (0 : ℝ) 1) ∧ QuasiconvexOn ℝ A (subspaceExtend A f) := by
  intro A A₀ B
  have hA_conv : Convex ℝ A := convex_closedBall 0 1
  have h0_ball : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2))
      (1 / 2) :=
    Metric.mem_ball_self (by norm_num)
  have h14_ball : (!₂[1 / 4, 0] : EuclideanSpace ℝ (Fin 2)) ∈
      Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2) := by
    rw [Metric.mem_ball, dist_zero_right, EuclideanSpace.norm_eq]
    have hnorm_sq :
        ∑ i : Fin 2, ‖(!₂[1 / 4, 0] : EuclideanSpace ℝ (Fin 2)) i‖ ^ 2 < (1 / 2 : ℝ) ^ 2 := by
      rw [Fin.sum_univ_two]
      norm_num [Matrix.cons_val_zero, Matrix.cons_val_one]
    have hsqrt := Real.sqrt_lt_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hnorm_sq
    rwa [Real.sqrt_sq (by norm_num)] at hsqrt
  have hseg_ball : segment ℝ (0 : EuclideanSpace ℝ (Fin 2)) !₂[1 / 4, 0] ⊆
      Metric.ball 0 (1 / 2) :=
    (convex_ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2)).segment_subset h0_ball h14_ball
  have hA₀_ne : A₀.Nonempty := by
    refine ⟨⟨0, Metric.mem_closedBall_self zero_le_one⟩, ?_⟩
    exact left_mem_segment ℝ 0 !₂[1 / 4, 0]
  have hA₀_closed : IsClosed A₀ := by
    have hcomp : IsCompact (segment ℝ (0 : EuclideanSpace ℝ (Fin 2)) !₂[1 / 4, 0]) := by
      rw [segment_eq_image]
      exact isCompact_Icc.image (by fun_prop)
    exact hcomp.isClosed.preimage continuous_subtype_val
  have hB_eq : B = (↑) ⁻¹' Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2) := by
    ext x
    simp [B, Metric.mem_ball, dist_zero_right]
  have hB_open : IsOpen B := by
    rw [hB_eq]
    exact Metric.isOpen_ball.preimage continuous_subtype_val
  have hB_conv : Convex ℝ (Subtype.val '' B) := by
    rw [hB_eq, Subtype.image_preimage_coe]
    exact hA_conv.inter (convex_ball 0 (1 / 2))
  have hA₀B : A₀ ⊆ B := fun x hx ↦ by
    rw [hB_eq]
    exact hseg_ball hx
  have hBc : Bᶜ.Nonempty := by
    have hnorm : ‖(!₂[1, 0] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp [Matrix.cons_val_zero, Matrix.cons_val_one]
    have hmem : (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) ∈ A := by
      rw [Metric.mem_closedBall, dist_zero_right, hnorm]
    refine ⟨⟨!₂[1, 0], hmem⟩, ?_⟩
    change ¬ ‖(!₂[1, 0] : EuclideanSpace ℝ (Fin 2))‖ < 1 / 2
    rw [hnorm]
    norm_num
  exact isConvexNormal_closedUnitBall_finTwo.exists_continuous_quasiconvex_zero_one_image
    hA_conv hA₀_ne hA₀_closed hB_open hB_conv hA₀B hBc

/-- Intended-domain witness for the Second Urysohn Lemma: separating the unit segment inside
`{x | x 0 < 2}` by a compactly supported continuous function on the non-compact closed right
half-plane `{x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0}`. -/
theorem secondUrysohn_closedHalfPlane_finTwo :
    let A : Set (EuclideanSpace ℝ (Fin 2)) := {x | 0 ≤ x 0}
    let A₀ : Set A := (↑) ⁻¹' segment ℝ (0 : EuclideanSpace ℝ (Fin 2)) !₂[1, 0]
    let B : Set A := {x | x.1 0 < 2}
    ∃ f : C(A, ℝ), HasCompactSupport f ∧ f '' A₀ = {1} ∧ f '' Bᶜ = {0} ∧
      (∀ x, f x ∈ Set.Icc (0 : ℝ) 1) ∧ QuasiconvexOn ℝ A (subspaceExtend A (1 - f)) := by
  intro A A₀ B
  have hcoord : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
  have hlin : IsLinearMap ℝ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
    { map_add := fun _ _ ↦ rfl
      map_smul := fun _ _ ↦ rfl }
  have hA_closed : IsClosed A := isClosed_Ici.preimage hcoord
  have hlc : LocallyCompactSpace A := hA_closed.locallyCompactSpace
  have hA_conv : Convex ℝ A := convex_halfSpace_ge hlin 0
  have hseg_sub_A : segment ℝ (0 : EuclideanSpace ℝ (Fin 2)) !₂[1, 0] ⊆ A := by
    rintro z ⟨a, b, ha, hb, hab, rfl⟩
    simp only [A, Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul,
      mul_zero, zero_add, Matrix.cons_val_zero, mul_one]
    exact hb
  have hA₀_img : Subtype.val '' A₀ = segment ℝ (0 : EuclideanSpace ℝ (Fin 2)) !₂[1, 0] := by
    rw [Subtype.image_preimage_coe]
    exact Set.inter_eq_right.mpr hseg_sub_A
  have hA₀_comp : IsCompact A₀ := by
    rw [Topology.IsEmbedding.subtypeVal.isCompact_iff, hA₀_img, segment_eq_image]
    exact isCompact_Icc.image (by fun_prop)
  have hA₀_conv : Convex ℝ (Subtype.val '' A₀) := by
    rw [hA₀_img]
    exact convex_segment _ _
  have hB_open : IsOpen B := isOpen_Iio.preimage (hcoord.comp continuous_subtype_val)
  have hB_conv : Convex ℝ (Subtype.val '' B) := by
    have hB_eq : B = (↑) ⁻¹' {x : EuclideanSpace ℝ (Fin 2) | x 0 < 2} := rfl
    rw [hB_eq, Subtype.image_preimage_coe]
    exact hA_conv.inter (convex_halfSpace_lt hlin 2)
  have hA₀B : A₀ ⊆ B := by
    intro x hx
    obtain ⟨a, b, ha, hb, hab, hxeq⟩ := hx
    change x.1 0 < 2
    have h0 : x.1 0 = b := by
      have hfun := congr_fun (congr_arg WithLp.ofLp hxeq) 0
      simpa using hfun.symm
    linarith
  have hA₀_ne : A₀.Nonempty := ⟨⟨0, by simp [A]⟩, left_mem_segment ℝ 0 !₂[1, 0]⟩
  have hBc : Bᶜ.Nonempty := by
    refine ⟨⟨!₂[2, 0], by simp [A]⟩, ?_⟩
    change ¬ (!₂[2, 0] : EuclideanSpace ℝ (Fin 2)) 0 < 2
    simp
  obtain ⟨f, hf_supp, hf1, hf0, hf_icc, hf_qc⟩ :=
    WithSeminorms.exists_continuous_hasCompactSupport_quasiconvex
      (fun _ : Unit ↦ normSeminorm ℝ (EuclideanSpace ℝ (Fin 2)))
      (norm_withSeminorms ℝ (EuclideanSpace ℝ (Fin 2)))
      hA_conv hA₀_comp hA₀_conv hB_open hB_conv hA₀B
  exact ⟨f, hf_supp, image_eq_singleton_of_eqOn hA₀_ne hf1,
    image_eq_singleton_of_eqOn hBc hf0, hf_icc, hf_qc⟩

end Witnesses

end Papers.arxiv_1902_08591
