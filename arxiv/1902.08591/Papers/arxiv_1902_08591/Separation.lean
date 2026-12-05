module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   S. Ramkumar, C. Ganesa Moorthy, "Urysohn Lemmas in Topological Vector Spaces",
   arXiv:1902.08591v1, https://arxiv.org/abs/1902.08591. Original paper copyright (c) 2019
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_1902_08591.Preliminaries

import Mathlib.Analysis.LocallyConvex.AbsConvexOpen

/-!
# Convex Separation Properties in Locally Convex Spaces

This module formalizes convex normality of compact convex sets, quasiconvex complete regularity
of convex sets, and compactly supported convex neighborhood separation in locally compact subspaces
of locally convex real topological vector spaces, together with `WithSeminorms` specializations
and concrete witnesses on `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

* Convex normality of compact convex sets:
  * `Papers.arxiv_1902_08591.isConvexNormal_of_isCompact_convex`
  * `Papers.arxiv_1902_08591.WithSeminorms.isConvexNormal_of_isCompact_convex`
* Quasiconvex complete regularity of convex sets:
  * `Papers.arxiv_1902_08591.isQuasiconvexCompletelyRegular_of_convex`
  * `Papers.arxiv_1902_08591.WithSeminorms.isQuasiconvexCompletelyRegular_of_convex`
  * `Papers.arxiv_1902_08591.exists_continuous_quasiconvex_point_sep_image`
* Compact-closure convex separation in locally compact subspaces:
  * `Papers.arxiv_1902_08591.exists_isOpen_convex_isCompact_closure`
  * `Papers.arxiv_1902_08591.WithSeminorms.exists_isOpen_convex_isCompact_closure`
* Intended-domain witnesses on `EuclideanSpace ℝ (Fin 2)`:
  * `Papers.arxiv_1902_08591.isConvexNormal_closedUnitBall_finTwo`
  * `Papers.arxiv_1902_08591.isQuasiconvexCompletelyRegular_closedHalfPlane_finTwo`
  * `Papers.arxiv_1902_08591.exists_isOpen_convex_isCompact_closure_closedHalfPlane_finTwo`

## Source correspondence

Formalizes Propositions 4 and 7 and Lemma 9 of `main.tex` (`arXiv:1902.08591v1`):
* Proposition 4 (`lines 38–44`): `Papers.arxiv_1902_08591.isConvexNormal_of_isCompact_convex`,
  `Papers.arxiv_1902_08591.WithSeminorms.isConvexNormal_of_isCompact_convex`.
* Proposition 7 (`lines 56–59`, amended to quasiconvex complete regularity):
  `Papers.arxiv_1902_08591.isQuasiconvexCompletelyRegular_of_convex`,
  `Papers.arxiv_1902_08591.WithSeminorms.isQuasiconvexCompletelyRegular_of_convex`,
  `Papers.arxiv_1902_08591.exists_continuous_quasiconvex_point_sep_image`.
* Lemma 9 (`lines 66–70`, generalized without `IsLocallyConvexSubset`, completeness, or
  nonemptiness of `A₀`): `Papers.arxiv_1902_08591.exists_isOpen_convex_isCompact_closure`,
  `Papers.arxiv_1902_08591.WithSeminorms.exists_isOpen_convex_isCompact_closure`.

## Formalization notes

Proposition 7 in `main.tex` (`lines 56–59`) states that `y ↦ min (p (x - y)) 1` is convex and
satisfies `f (A \ B) = {1}`; truncating a convex seminorm distance at `1` yields a quasiconvex
(not generally convex) function, and `f '' Bᶜ = {1}` requires `Bᶜ.Nonempty`. The proof of
Proposition 4 (`lines 42–44`) also assumes `A₀` is convex and treats the convex hull of finitely
many open sets in `A` as open in `A`; here we prove `IsConvexNormal A` for arbitrary nonempty closed
`A₀` by fattening a compact convex hull inside `B` via a symmetric convex open neighborhood of `0`.
-/

public section

open Filter Set Topology
open scoped Pointwise Convex

namespace Papers.arxiv_1902_08591

section Helpers

private lemma convex_image_closure_subtype {X : Type*} [AddCommGroup X] [Module ℝ X]
    [TopologicalSpace X] [IsTopologicalAddGroup X] [ContinuousConstSMul ℝ X]
    {A : Set X} (hA : Convex ℝ A) {S : Set A} (hS : Convex ℝ (Subtype.val '' S)) :
    Convex ℝ (Subtype.val '' closure S) := by
  rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image, Subtype.image_preimage_coe]
  exact hA.inter hS.closure

private lemma exists_add_nhds_closure_subset {X : Type*} [AddCommGroup X] [Module ℝ X]
    [TopologicalSpace X] [IsTopologicalAddGroup X] [ContinuousConstSMul ℝ X]
    [LocallyConvexSpace ℝ X] {A : Set X} {K B : Set A}
    (hK_comp : IsCompact K) (hB_open : IsOpen B) (hKB : K ⊆ B) :
    ∃ V : Set X, IsOpen V ∧ Convex ℝ V ∧ -V = V ∧ (0 : X) ∈ V ∧
      closure ((↑) ⁻¹' ((Subtype.val '' K) + V) : Set A) ⊆ B := by
  have hstep : ∀ k : K, ∃ V : Set X,
      IsOpen V ∧ Convex ℝ V ∧ -V = V ∧ (0 : X) ∈ V ∧
        ((↑) ⁻¹' ((k.1.1 + ·) '' (V + V + V)) : Set A) ⊆ B := by
    intro k
    obtain ⟨U, hU_nhds, hUB⟩ := (mem_nhds_subtype A k.1 B).mp (hB_open.mem_nhds (hKB k.2))
    have hU₀ : (fun z : X ↦ k.1.1 + z) ⁻¹' U ∈ 𝓝 (0 : X) :=
      (continuous_const.add continuous_id).continuousAt.preimage_mem_nhds (by simpa using hU_nhds)
    obtain ⟨V, hV_open, hV_conv, hV_symm, hV_zero, hVVV⟩ :=
      exists_symmetric_convex_open_nhds_zero hU₀
    exact ⟨V, hV_open, hV_conv, hV_symm, hV_zero,
      (Set.preimage_mono (Set.image_subset_iff.mpr hVVV)).trans hUB⟩
  choose V hV_open hV_conv hV_symm hV_zero hV_sub using hstep
  have hcov_open : ∀ k : K, IsOpen ((↑) ⁻¹' ((k.1.1 + ·) '' V k) : Set A) := fun k ↦
    ((isOpenMap_add_left k.1.1) (V k) (hV_open k)).preimage continuous_subtype_val
  have hcov : K ⊆ ⋃ k : K, ((↑) ⁻¹' ((k.1.1 + ·) '' V k) : Set A) := by
    intro x hx
    refine Set.mem_iUnion.mpr ⟨⟨x, hx⟩, ?_⟩
    exact ⟨0, hV_zero ⟨x, hx⟩, by simp⟩
  obtain ⟨u, hu⟩ := hK_comp.elim_finite_subcover _ hcov_open hcov
  let W : Set X := ⋂ k ∈ u, V k
  have hW_open : IsOpen W := isOpen_biInter_finset fun k _ ↦ hV_open k
  have hW_zero : (0 : X) ∈ W := Set.mem_iInter₂.mpr fun k _ ↦ hV_zero k
  have hW_symm : -W = W := by
    ext z
    simp only [W, Set.mem_neg, Set.mem_iInter]
    refine forall₂_congr fun k _ ↦ ?_
    conv_lhs => rw [← hV_symm k]
    exact Set.neg_mem_neg
  refine ⟨W, hW_open, convex_iInter₂ fun k _ ↦ hV_conv k, hW_symm, hW_zero, ?_⟩
  · intro y hy_cl
    have hy_mem : y.1 ∈ closure ((Subtype.val '' K) + W) :=
      (closure_mono (Set.image_preimage_subset Subtype.val ((Subtype.val '' K) + W)))
        (image_closure_subset_closure_image continuous_subtype_val ⟨y, hy_cl, rfl⟩)
    obtain ⟨z, hz_nhds, hz_sum⟩ := mem_closure_iff.mp hy_mem ((y.1 + ·) '' W)
      ((isOpenMap_add_left y.1) W hW_open) ⟨0, hW_zero, by simp⟩
    obtain ⟨w₁, hw₁, hzw₁⟩ := hz_nhds
    obtain ⟨k'_val, hk'_img, w₂, hw₂, hzw₂⟩ := hz_sum
    obtain ⟨k', hk'K, rfl⟩ := hk'_img
    obtain ⟨k, hku, hk'V⟩ := Set.mem_iUnion₂.mp (hu hk'K)
    obtain ⟨v₃, hv₃, hkv₃⟩ := hk'V
    have hv₂ : w₂ ∈ V k := (Set.mem_iInter₂.mp hw₂) k hku
    have hneg_w₁ : -w₁ ∈ V k := by
      have hmem : -w₁ ∈ W := by
        rw [← hW_symm]
        exact Set.neg_mem_neg.mpr hw₁
      exact (Set.mem_iInter₂.mp hmem) k hku
    have hsum : v₃ + w₂ + -w₁ ∈ V k + V k + V k :=
      Set.add_mem_add (Set.add_mem_add hv₃ hv₂) hneg_w₁
    have hy_eq : k.1.1 + (v₃ + w₂ + -w₁) = y.1 := by
      have hzz : y.1 + w₁ = k'.1 + w₂ := hzw₁.trans hzw₂.symm
      calc
        k.1.1 + (v₃ + w₂ + -w₁) = (k.1.1 + v₃) + w₂ - w₁ := by
          simp only [sub_eq_add_neg, add_assoc]
        _ = k'.1 + w₂ - w₁ := by dsimp only at hkv₃; rw [hkv₃]
        _ = y.1 + w₁ - w₁ := by rw [← hzz]
        _ = y.1 := add_sub_cancel_right y.1 w₁
    exact hV_sub k ⟨v₃ + w₂ + -w₁, hsum, hy_eq⟩

private lemma convexHull_closure_subset_of_isCompact_convex {X : Type*} [AddCommGroup X]
    [Module ℝ X] [TopologicalSpace X] [IsTopologicalAddGroup X] [ContinuousSMul ℝ X]
    [LocallyConvexSpace ℝ X] {A : Set X} (hA_comp : IsCompact A) (hA_conv : Convex ℝ A)
    {A₀ B : Set A} (hA₀_closed : IsClosed A₀) (hB_open : IsOpen B)
    (hB_conv : Convex ℝ (Subtype.val '' B)) (hA₀B : A₀ ⊆ B) :
    ∃ K : Set A, IsCompact K ∧ Convex ℝ (Subtype.val '' K) ∧ A₀ ⊆ K ∧ K ⊆ B := by
  classical
  have hA_cpct : CompactSpace A := isCompact_iff_compactSpace.mp hA_comp
  have hA₀_comp : IsCompact A₀ := hA₀_closed.isCompact
  have hstep : ∀ x : A₀, ∃ W : Set X,
      IsOpen W ∧ Convex ℝ W ∧ -W = W ∧ (0 : X) ∈ W ∧
        ((↑) ⁻¹' ((x.1.1 + ·) '' (W + W + W)) : Set A) ⊆ B := by
    intro x
    obtain ⟨U, hU_nhds, hUB⟩ := (mem_nhds_subtype A x.1 B).mp (hB_open.mem_nhds (hA₀B x.2))
    have hU₀ : (fun z : X ↦ x.1.1 + z) ⁻¹' U ∈ 𝓝 (0 : X) :=
      (continuous_const.add continuous_id).continuousAt.preimage_mem_nhds (by simpa using hU_nhds)
    obtain ⟨W, hW_open, hW_conv, hW_symm, hW_zero, hWWW⟩ :=
      exists_symmetric_convex_open_nhds_zero hU₀
    exact ⟨W, hW_open, hW_conv, hW_symm, hW_zero,
      (Set.preimage_mono (Set.image_subset_iff.mpr hWWW)).trans hUB⟩
  choose W hW_open hW_conv hW_symm hW_zero hW_sub using hstep
  have hcov_open : ∀ x : A₀, IsOpen ((↑) ⁻¹' ((x.1.1 + ·) '' W x) : Set A) := fun x ↦
    ((isOpenMap_add_left x.1.1) (W x) (hW_open x)).preimage continuous_subtype_val
  have hcov : A₀ ⊆ ⋃ x : A₀, ((↑) ⁻¹' ((x.1.1 + ·) '' W x) : Set A) := fun y hy ↦
    Set.mem_iUnion.mpr ⟨⟨y, hy⟩, 0, hW_zero ⟨y, hy⟩, by simp⟩
  obtain ⟨t, ht⟩ := hA₀_comp.elim_finite_subcover _ hcov_open hcov
  let s : Finset A₀ := t.filter fun x ↦ (A₀ ∩ ((↑) ⁻¹' ((x.1.1 + ·) '' W x) : Set A)).Nonempty
  have hs_cov : A₀ ⊆ ⋃ x ∈ s, ((↑) ⁻¹' ((x.1.1 + ·) '' W x) : Set A) := by
    intro y hy
    obtain ⟨x, hxt, hxy⟩ := Set.mem_iUnion₂.mp (ht hy)
    exact Set.mem_iUnion₂.mpr ⟨x, Finset.mem_filter.mpr ⟨hxt, ⟨y, hy, hxy⟩⟩, hxy⟩
  let E : s → Set A := fun i ↦ A₀ ∩ ((↑) ⁻¹' ((i.1.1.1 + ·) '' W i.1))
  let S : s → Set A := fun i ↦ (↑) ⁻¹' convexHull ℝ (Subtype.val '' E i)
  let P : s → Set A := fun i ↦ closure (S i)
  have hE_ne : ∀ i : s, (E i).Nonempty := fun i ↦ (Finset.mem_filter.mp i.2).2
  have hP_ne : ∀ i : s, (P i).Nonempty := by
    intro i
    obtain ⟨y, hy⟩ := hE_ne i
    exact ⟨y, subset_closure (subset_convexHull ℝ (Subtype.val '' E i) ⟨y, hy, rfl⟩)⟩
  have hP_comp : ∀ i : s, IsCompact (P i) := fun _ ↦ isClosed_closure.isCompact
  have hP_conv : ∀ i : s, Convex ℝ (Subtype.val '' P i) := by
    intro i
    refine convex_image_closure_subtype hA_conv ?_
    rw [Subtype.image_preimage_coe]
    exact hA_conv.inter (convex_convexHull ℝ _)
  have hP_sub : ∀ i : s, P i ⊆ B := by
    intro i y hy_cl
    have hEi_sub : Subtype.val '' E i ⊆ (i.1.1.1 + ·) '' W i.1 := by
      rintro _ ⟨a, ⟨_, haW⟩, rfl⟩
      exact haW
    have hSi_sub : Subtype.val '' S i ⊆ (i.1.1.1 + ·) '' W i.1 := by
      rintro _ ⟨a, haS, rfl⟩
      exact convexHull_min hEi_sub ((hW_conv i.1).translate i.1.1.1) haS
    have hy_mem : y.1 ∈ closure ((i.1.1.1 + ·) '' W i.1) :=
      (closure_mono hSi_sub) (image_closure_subset_closure_image continuous_subtype_val
        ⟨y, hy_cl, rfl⟩)
    obtain ⟨z, hz_nhds, hz_W⟩ := mem_closure_iff.mp hy_mem ((y.1 + ·) '' W i.1)
      ((isOpenMap_add_left y.1) (W i.1) (hW_open i.1)) ⟨0, hW_zero i.1, by simp⟩
    obtain ⟨w, hw, hzw⟩ := hz_nhds
    obtain ⟨w', hw', hzw'⟩ := hz_W
    have hneg_w : -w ∈ W i.1 := by
      have hmem : -w ∈ -W i.1 := Set.neg_mem_neg.mpr hw
      rwa [hW_symm i.1] at hmem
    have hsum : w' + -w + 0 ∈ W i.1 + W i.1 + W i.1 :=
      Set.add_mem_add (Set.add_mem_add hw' hneg_w) (hW_zero i.1)
    have hy_eq : i.1.1.1 + (w' + -w + 0) = y.1 := by
      have hzz : y.1 + w = i.1.1.1 + w' := hzw.trans hzw'.symm
      calc
        i.1.1.1 + (w' + -w + 0) = i.1.1.1 + w' - w := by simp [add_assoc, sub_eq_add_neg]
        _ = y.1 + w - w := by rw [← hzz]
        _ = y.1 := add_sub_cancel_right y.1 w
    exact hW_sub i.1 ⟨w' + -w + 0, hsum, hy_eq⟩
  let Φ : Convexity.StdSimplex ℝ s × (∀ i : s, P i) → A := fun p ↦
    ⟨∑ i : s, p.1.weights i • (p.2 i).1.1,
      hA_conv.sum_mem (fun i _ ↦ p.1.weights_nonneg i) p.1.total_of_fintype
        fun i _ ↦ (p.2 i).1.2⟩
  have hΦ_cont : Continuous Φ := by
    refine Continuous.subtype_mk (continuous_finsetSum Finset.univ fun i _ ↦ ?_) _
    have h1 : Continuous (fun p : Convexity.StdSimplex ℝ s × (∀ j : s, P j) ↦ p.1.weights i) :=
      (Convexity.StdSimplex.continuous_weights_apply ℝ i).comp continuous_fst
    have h2 : Continuous (fun p : Convexity.StdSimplex ℝ s × (∀ j : s, P j) ↦ (p.2 i).1.1) :=
      continuous_subtype_val.comp (continuous_subtype_val.comp ((continuous_apply i).comp
        continuous_snd))
    exact h1.smul h2
  have hP_cpct : ∀ i : s, CompactSpace (P i) :=
    fun i ↦ isCompact_iff_compactSpace.mp (hP_comp i)
  let Im : Set A := Set.range Φ
  have hIm_comp : IsCompact Im := isCompact_range hΦ_cont
  have hIm_sub : Im ⊆ B := by
    rintro _ ⟨⟨l, y⟩, rfl⟩
    have hmem : (Φ (l, y)).1 ∈ Subtype.val '' B :=
      hB_conv.sum_mem (fun i _ ↦ l.weights_nonneg i) l.total_of_fintype fun i _ ↦
        ⟨(y i).1, hP_sub i (y i).2, rfl⟩
    obtain ⟨b, hb, hbeq⟩ := hmem
    rwa [← Subtype.ext hbeq]
  have hIm_cl_sub : closure Im ⊆ B := hIm_comp.closure_subset_of_isOpen hB_open hIm_sub
  have hIm_conv : Convex ℝ (Subtype.val '' Im) := by
    rintro _ ⟨_, ⟨⟨l, y⟩, rfl⟩, rfl⟩ _ ⟨_, ⟨⟨m, z⟩, rfl⟩, rfl⟩ a b ha hb hab
    let ν : Convexity.StdSimplex ℝ s := Convexity.convexCombPair a b ha hb hab l m
    have hterm : ∀ i : s, ∃ w : P i,
        ν.weights i • w.1.1 = a • l.weights i • (y i).1.1 + b • m.weights i • (z i).1.1 := by
      intro i
      have hν_eq : ν.weights i = a * l.weights i + b * m.weights i := by
        simp [ν, Convexity.StdSimplex.weights_convexCombPair]
      by_cases hν0 : ν.weights i = 0
      · have hal0 : a * l.weights i = 0 := by
          have h1 : 0 ≤ a * l.weights i := mul_nonneg ha (l.weights_nonneg i)
          have h2 : 0 ≤ b * m.weights i := mul_nonneg hb (m.weights_nonneg i)
          linarith
        have hbm0 : b * m.weights i = 0 := by
          have h1 : 0 ≤ a * l.weights i := mul_nonneg ha (l.weights_nonneg i)
          have h2 : 0 ≤ b * m.weights i := mul_nonneg hb (m.weights_nonneg i)
          linarith
        refine ⟨y i, ?_⟩
        simp [hν0, smul_smul, hal0, hbm0]
      · have hν_pos : 0 < ν.weights i := lt_of_le_of_ne (ν.weights_nonneg i) (Ne.symm hν0)
        let α : ℝ := a * l.weights i / ν.weights i
        let β : ℝ := b * m.weights i / ν.weights i
        have hα : 0 ≤ α := div_nonneg (mul_nonneg ha (l.weights_nonneg i)) hν_pos.le
        have hβ : 0 ≤ β := div_nonneg (mul_nonneg hb (m.weights_nonneg i)) hν_pos.le
        have hαβ : α + β = 1 := by
          dsimp [α, β]
          rw [← add_div, ← hν_eq, div_self hν0]
        obtain ⟨w_val, hw_mem, hw_eq⟩ := hP_conv i
          ⟨(y i).1, (y i).2, rfl⟩ ⟨(z i).1, (z i).2, rfl⟩ hα hβ hαβ
        refine ⟨⟨w_val, hw_mem⟩, ?_⟩
        rw [hw_eq, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
        have h1 : ν.weights i * α = a * l.weights i := mul_div_cancel₀ _ hν0
        have h2 : ν.weights i * β = b * m.weights i := mul_div_cancel₀ _ hν0
        rw [h1, h2]
    choose w hw using hterm
    refine ⟨Φ (ν, w), ⟨(ν, w), rfl⟩, ?_⟩
    simp only [Φ, Finset.smul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ hw i
  have hA₀_sub_Im : Subtype.val '' A₀ ⊆ Subtype.val '' Im := by
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨x, hxs, hax⟩ := Set.mem_iUnion₂.mp (hs_cov ha)
    let i₀ : s := ⟨x, hxs⟩
    have haE : a ∈ E i₀ := ⟨ha, hax⟩
    have haP : a ∈ P i₀ := subset_closure (subset_convexHull ℝ (Subtype.val '' E i₀) ⟨a, haE, rfl⟩)
    let y : ∀ i : s, P i := fun i ↦
      if hi : i = i₀ then hi ▸ ⟨a, haP⟩ else ⟨(hP_ne i).choose, (hP_ne i).choose_spec⟩
    refine ⟨Φ (Convexity.StdSimplex.single i₀, y), ⟨(Convexity.StdSimplex.single i₀, y), rfl⟩, ?_⟩
    have hsum : ∑ i : s, (Convexity.StdSimplex.single (R := ℝ) i₀).weights i • (y i).1.1 =
        a.1 := by
      rw [Finset.sum_eq_single i₀]
      · simp [y]
      · intro i _ hi
        simp [Convexity.StdSimplex.weights_single, hi]
      · intro hni
        exact (hni (Finset.mem_univ i₀)).elim
    exact hsum
  have hHull_sub : convexHull ℝ (Subtype.val '' A₀) ⊆ Subtype.val '' Im :=
    convexHull_min hA₀_sub_Im hIm_conv
  let K : Set A := closure ((↑) ⁻¹' convexHull ℝ (Subtype.val '' A₀))
  refine ⟨K, isClosed_closure.isCompact, convex_image_closure_subtype hA_conv ?_, ?_, ?_⟩
  · rw [Subtype.image_preimage_coe]
    exact hA_conv.inter (convex_convexHull ℝ _)
  · intro a ha
    exact subset_closure (subset_convexHull ℝ (Subtype.val '' A₀) ⟨a, ha, rfl⟩)
  · have hpre : ((↑) ⁻¹' convexHull ℝ (Subtype.val '' A₀) : Set A) ⊆ Im := by
      intro a ha
      obtain ⟨b, hb, hba⟩ := hHull_sub ha
      rwa [← Subtype.ext hba]
    exact (closure_mono hpre).trans hIm_cl_sub

end Helpers

section ConvexNormal

/-- Every compact convex subset of a locally convex real topological vector space is convex
normal. -/
theorem isConvexNormal_of_isCompact_convex {X : Type*} [AddCommGroup X] [Module ℝ X]
    [TopologicalSpace X] [IsTopologicalAddGroup X] [ContinuousSMul ℝ X] [LocallyConvexSpace ℝ X]
    {A : Set X} (hA_comp : IsCompact A) (hA_conv : Convex ℝ A) :
    IsConvexNormal A := by
  refine isConvexNormal_iff.mpr ⟨isLocallyConvexSubset_of_convex hA_conv, ?_⟩
  intro A₀ B _ hA₀_closed hB_open hB_conv hA₀B
  obtain ⟨K, hK_comp, hK_conv, hA₀K, hKB⟩ := convexHull_closure_subset_of_isCompact_convex
    hA_comp hA_conv hA₀_closed hB_open hB_conv hA₀B
  obtain ⟨V, hV_open, hV_conv, _, hV_zero, hC_cl⟩ :=
    exists_add_nhds_closure_subset hK_comp hB_open hKB
  let C : Set A := (↑) ⁻¹' ((Subtype.val '' K) + V)
  refine ⟨C, (hV_open.add_left).preimage continuous_subtype_val, ?_, ?_, hC_cl⟩
  · rw [Subtype.image_preimage_coe]
    exact hA_conv.inter (hK_conv.add hV_conv)
  · intro a ha
    exact ⟨a.1, ⟨a, hA₀K ha, rfl⟩, 0, hV_zero, add_zero a.1⟩

/-- Every compact convex subset of a real topological vector space whose topology is induced by a
family of seminorms is convex normal. -/
theorem WithSeminorms.isConvexNormal_of_isCompact_convex {X ι : Type*} [AddCommGroup X]
    [Module ℝ X] [TopologicalSpace X] (p : SeminormFamily ℝ X ι) (hp : WithSeminorms p)
    {A : Set X} (hA_comp : IsCompact A) (hA_conv : Convex ℝ A) :
    IsConvexNormal A := by
  have hgrp : IsTopologicalAddGroup X := hp.isTopologicalAddGroup
  have hsmul : ContinuousSMul ℝ X := hp.continuousSMul
  have hlc : LocallyConvexSpace ℝ X := hp.toLocallyConvexSpace
  exact Papers.arxiv_1902_08591.isConvexNormal_of_isCompact_convex hA_comp hA_conv

end ConvexNormal

section QuasiconvexCompletelyRegular

/-- Every convex subset of a locally convex real topological vector space is quasiconvex completely
regular. -/
theorem isQuasiconvexCompletelyRegular_of_convex {X : Type*} [AddCommGroup X] [Module ℝ X]
    [TopologicalSpace X] [IsTopologicalAddGroup X] [ContinuousSMul ℝ X] [LocallyConvexSpace ℝ X]
    {A : Set X} (hA : Convex ℝ A) :
    IsQuasiconvexCompletelyRegular A := by
  refine isQuasiconvexCompletelyRegular_iff.mpr ⟨hA, fun x B hB_open _ hxB ↦ ?_⟩
  obtain ⟨U, hU_nhds, hUB⟩ := (mem_nhds_subtype A x B).mp (hB_open.mem_nhds hxB)
  have hW : (fun z : X ↦ x.1 - z) ⁻¹' U ∈ 𝓝 (0 : X) :=
    (continuous_const.sub continuous_id).continuousAt.preimage_mem_nhds (by simpa using hU_nhds)
  have hpoly : PolynormableSpace ℝ X := LocallyConvexSpace.toPolynormableSpace
  obtain ⟨q, hq_cont, hq_ball⟩ := (PolynormableSpace.hasBasis_zero_ball ℝ X).mem_iff.mp hW
  let f : C(A, ℝ) :=
    { toFun := fun y ↦ min (q (x.1 - y.1)) 1
      continuous_toFun := (hq_cont.comp (continuous_const.sub continuous_subtype_val)).min
        continuous_const }
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · simp [f]
  · intro y hy
    change y ∉ B at hy
    have hnot : ¬ q (x.1 - y.1) < 1 := by
      intro hlt
      have hmem : x.1 - y.1 ∈ q.ball 0 1 := by simpa [Seminorm.mem_ball_zero] using hlt
      have hyU : y.1 ∈ U := by
        simpa [sub_sub_cancel] using hq_ball hmem
      exact hy (hUB hyU)
    have hle : (1 : ℝ) ≤ q (x.1 - y.1) := le_of_not_gt hnot
    change min (q (x.1 - y.1)) 1 = 1
    exact min_eq_right hle
  · intro y
    exact ⟨le_min (apply_nonneg q _) zero_le_one, min_le_right _ _⟩
  · let h : X → ℝ := fun z ↦ q (x.1 - z)
    have hh_conv : ConvexOn ℝ A h := by
      refine ⟨hA, fun y₁ _ y₂ _ a b ha hb hab ↦ ?_⟩
      have hsub : x.1 - (a • y₁ + b • y₂) = a • (x.1 - y₁) + b • (x.1 - y₂) := by
        calc
          x.1 - (a • y₁ + b • y₂) = (a + b) • x.1 - (a • y₁ + b • y₂) := by rw [hab, one_smul]
          _ = a • (x.1 - y₁) + b • (x.1 - y₂) := by rw [add_smul, smul_sub, smul_sub]; abel
      calc
        h (a • y₁ + b • y₂) = q (a • (x.1 - y₁) + b • (x.1 - y₂)) := by simp [h, hsub]
        _ ≤ q (a • (x.1 - y₁)) + q (b • (x.1 - y₂)) := map_add_le_add q _ _
        _ = a * h y₁ + b * h y₂ := by
          simp [h, map_smul_eq_mul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    have hg_qc : QuasiconvexOn ℝ A ((fun t : ℝ ↦ min t 1) ∘ h) :=
      hh_conv.quasiconvexOn.monotone_comp fun _ _ hle ↦ min_le_min_right 1 hle
    exact (quasiconvexOn_subspaceExtend_congr (fun _ ↦ rfl)).mpr hg_qc

/-- Every convex subset of a real topological vector space whose topology is induced by a family of
seminorms is quasiconvex completely regular. -/
theorem WithSeminorms.isQuasiconvexCompletelyRegular_of_convex {X ι : Type*} [AddCommGroup X]
    [Module ℝ X] [TopologicalSpace X] (p : SeminormFamily ℝ X ι) (hp : WithSeminorms p)
    {A : Set X} (hA : Convex ℝ A) :
    IsQuasiconvexCompletelyRegular A := by
  have hgrp : IsTopologicalAddGroup X := hp.isTopologicalAddGroup
  have hsmul : ContinuousSMul ℝ X := hp.continuousSMul
  have hlc : LocallyConvexSpace ℝ X := hp.toLocallyConvexSpace
  exact Papers.arxiv_1902_08591.isQuasiconvexCompletelyRegular_of_convex hA

/-- For a convex subset `A` of a locally convex real topological vector space, a point `x : A`,
and an open convex neighborhood `B` of `x` in `A` with `Bᶜ.Nonempty`, there is a continuous
`[0, 1]`-valued function `f : C(A, ℝ)` with `f x = 0`, literal image `f '' Bᶜ = {1}`, and
quasiconvex zero-extension `subspaceExtend A f`. -/
theorem exists_continuous_quasiconvex_point_sep_image {X : Type*} [AddCommGroup X] [Module ℝ X]
    [TopologicalSpace X] [IsTopologicalAddGroup X] [ContinuousSMul ℝ X] [LocallyConvexSpace ℝ X]
    {A : Set X} (hA : Convex ℝ A) {x : A} {B : Set A} (hB_open : IsOpen B)
    (hB_conv : Convex ℝ (Subtype.val '' B)) (hxB : x ∈ B) (hBc : Bᶜ.Nonempty) :
    ∃ f : C(A, ℝ), f x = 0 ∧ f '' Bᶜ = {1} ∧
      (∀ y, f y ∈ Set.Icc (0 : ℝ) 1) ∧ QuasiconvexOn ℝ A (subspaceExtend A f) := by
  obtain ⟨f, hfx, hfc, hf_icc, hf_qc⟩ :=
    (isQuasiconvexCompletelyRegular_iff.mp
      (isQuasiconvexCompletelyRegular_of_convex hA)).2 x B hB_open hB_conv hxB
  refine ⟨f, hfx, ?_, hf_icc, hf_qc⟩
  refine Set.Subset.antisymm (Set.image_subset_iff.mpr fun y hy ↦ hfc hy) ?_
  rintro _ rfl
  obtain ⟨y, hy⟩ := hBc
  exact ⟨y, hy, hfc hy⟩

end QuasiconvexCompletelyRegular

section LocallyCompactSeparation

/-- In a locally compact subspace `A` of a locally convex real topological vector space, any
compact convex subset `A₀` of `A` contained in an open convex subset `B` of `A` can be separated
from `Bᶜ` by an open convex subset `C` of `A` with compact closure contained in `B`. This
generalizes the classical locally compact separation lemma by requiring neither
`IsLocallyConvexSubset A`, completeness of `A`, nor nonemptiness of `A₀`. -/
theorem exists_isOpen_convex_isCompact_closure {X : Type*} [AddCommGroup X] [Module ℝ X]
    [TopologicalSpace X] [IsTopologicalAddGroup X] [ContinuousConstSMul ℝ X]
    [LocallyConvexSpace ℝ X] {A : Set X} [LocallyCompactSpace A] {A₀ B : Set A}
    (hA₀_comp : IsCompact A₀) (hA₀_conv : Convex ℝ (Subtype.val '' A₀))
    (hB_open : IsOpen B) (hB_conv : Convex ℝ (Subtype.val '' B)) (hA₀B : A₀ ⊆ B) :
    ∃ C : Set A, IsOpen C ∧ Convex ℝ (Subtype.val '' C) ∧ A₀ ⊆ C ∧
      closure C ⊆ B ∧ IsCompact (closure C) := by
  obtain ⟨L, hL_comp, _, hA₀L, hLB⟩ := exists_compact_closed_between hA₀_comp hB_open hA₀B
  obtain ⟨V, hV_open, hV_conv, _, hV_zero, hC_cl⟩ :=
    exists_add_nhds_closure_subset hA₀_comp isOpen_interior hA₀L
  let C : Set A := (↑) ⁻¹' ((Subtype.val '' A₀) + V)
  have hCB_cl : closure C ⊆ B := hC_cl.trans (interior_subset.trans hLB)
  have hCB : C ⊆ B := subset_closure.trans hCB_cl
  have hC_img : Subtype.val '' C = ((Subtype.val '' A₀) + V) ∩ (Subtype.val '' B) := by
    ext z
    refine ⟨?_, ?_⟩
    · rintro ⟨c, hcC, rfl⟩
      exact ⟨hcC, c, hCB hcC, rfl⟩
    · rintro ⟨hz_sum, b, hbB, rfl⟩
      exact ⟨b, hz_sum, rfl⟩
  refine ⟨C, (hV_open.add_left).preimage continuous_subtype_val, ?_, ?_, hCB_cl, ?_⟩
  · rw [hC_img]
    exact (hA₀_conv.add hV_conv).inter hB_conv
  · intro a ha
    exact ⟨a.1, ⟨a, ha, rfl⟩, 0, hV_zero, add_zero a.1⟩
  · exact hL_comp.of_isClosed_subset isClosed_closure (hC_cl.trans interior_subset)

/-- Specialization of `Papers.arxiv_1902_08591.exists_isOpen_convex_isCompact_closure` to a real
topological vector space whose topology is induced by a family of seminorms, requiring neither
`IsLocallyConvexSubset A`, completeness of `A`, nor nonemptiness of `A₀`. -/
theorem WithSeminorms.exists_isOpen_convex_isCompact_closure {X ι : Type*} [AddCommGroup X]
    [Module ℝ X] [TopologicalSpace X] (p : SeminormFamily ℝ X ι) (hp : WithSeminorms p)
    {A : Set X} [LocallyCompactSpace A] {A₀ B : Set A} (hA₀_comp : IsCompact A₀)
    (hA₀_conv : Convex ℝ (Subtype.val '' A₀)) (hB_open : IsOpen B)
    (hB_conv : Convex ℝ (Subtype.val '' B)) (hA₀B : A₀ ⊆ B) :
    ∃ C : Set A, IsOpen C ∧ Convex ℝ (Subtype.val '' C) ∧ A₀ ⊆ C ∧
      closure C ⊆ B ∧ IsCompact (closure C) := by
  have hgrp : IsTopologicalAddGroup X := hp.isTopologicalAddGroup
  have hsmul : ContinuousSMul ℝ X := hp.continuousSMul
  have hlc : LocallyConvexSpace ℝ X := hp.toLocallyConvexSpace
  exact Papers.arxiv_1902_08591.exists_isOpen_convex_isCompact_closure
    hA₀_comp hA₀_conv hB_open hB_conv hA₀B

end LocallyCompactSeparation

section Witnesses

/-- The closed unit ball in `ℝ²` is convex normal. -/
theorem isConvexNormal_closedUnitBall_finTwo :
    IsConvexNormal (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  isConvexNormal_of_isCompact_convex (isCompact_closedBall _ _) (convex_closedBall _ _)

/-- The closed right half-plane in `ℝ²` is quasiconvex completely regular. -/
theorem isQuasiconvexCompletelyRegular_closedHalfPlane_finTwo :
    IsQuasiconvexCompletelyRegular {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0} := by
  have hconv : Convex ℝ {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0} := by
    intro x hx y hy a b ha hb _
    exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
  exact isQuasiconvexCompletelyRegular_of_convex hconv

/-- Compact-closure separation of the closed unit segment inside `{x | x 0 < 2}` on the
non-compact closed right half-plane of `ℝ²`. -/
theorem exists_isOpen_convex_isCompact_closure_closedHalfPlane_finTwo :
    let A : Set (EuclideanSpace ℝ (Fin 2)) := {x | 0 ≤ x 0}
    let A₀ : Set A := (↑) ⁻¹' segment ℝ (0 : EuclideanSpace ℝ (Fin 2)) !₂[1, 0]
    let B : Set A := {x | x.1 0 < 2}
    ∃ C : Set A, IsOpen C ∧ Convex ℝ (Subtype.val '' C) ∧ A₀ ⊆ C ∧ closure C ⊆ B ∧
      IsCompact (closure C) := by
  intro A A₀ B
  have hcoord : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
  have hA_closed : IsClosed A := isClosed_Ici.preimage hcoord
  have hlc : LocallyCompactSpace A := hA_closed.locallyCompactSpace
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
    have hA_conv : Convex ℝ A := by
      intro x hx y hy a b ha hb _
      exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
    have hlt_conv : Convex ℝ {x : EuclideanSpace ℝ (Fin 2) | x 0 < 2} := by
      intro x hx y hy a b ha hb hab
      change a * x 0 + b * y 0 < 2
      have hsum : a * 2 + b * 2 = 2 := by linear_combination 2 * hab
      rcases lt_or_ge 0 a with ha_pos | ha0
      · have h1 : a * x 0 < a * 2 := mul_lt_mul_of_pos_left hx ha_pos
        have h2 : b * y 0 ≤ b * 2 := mul_le_mul_of_nonneg_left hy.le hb
        linarith
      · have hb_pos : 0 < b := by linarith
        have h1 : a * x 0 ≤ a * 2 := mul_le_mul_of_nonneg_left hx.le ha
        have h2 : b * y 0 < b * 2 := mul_lt_mul_of_pos_left hy hb_pos
        linarith
    exact hA_conv.inter hlt_conv
  have hA₀B : A₀ ⊆ B := by
    intro x hx
    obtain ⟨a, b, ha, hb, hab, hxeq⟩ := hx
    change x.1 0 < 2
    have h0 : x.1 0 = b := by
      have := congr_fun (congr_arg WithLp.ofLp hxeq) 0
      simpa using this.symm
    linarith
  exact exists_isOpen_convex_isCompact_closure hA₀_comp hA₀_conv hB_open hB_conv hA₀B

end Witnesses

end Papers.arxiv_1902_08591
