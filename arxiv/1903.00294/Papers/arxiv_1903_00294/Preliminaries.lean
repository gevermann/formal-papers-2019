module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Yousef, R. Khalil, B. Mutabagani, "On
   the farthest point problem in Banach spaces", arXiv:1903.00294v1,
   https://arxiv.org/abs/1903.00294. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.NormedSpace.FarthestPoint

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Sequences

/-!
# Preliminaries on Uniquely Remotal Sets in Banach Spaces

This module formalizes Section 2 (`Preliminaries`) of A. Yousef, R. Khalil, and B. Mutabagani,
*On the farthest point problem in Banach spaces* (`arXiv:1903.00294v1`):

* `Papers.arxiv_1903_00294.proposition_2_1`: sequential closedness of fibers of the single-valued
  farthest point map `PaperLib.NormedSpace.farthestPoint E` (Proposition 2.1).
* `Papers.arxiv_1903_00294.proposition_2_2`: attainment of the set-to-set farthest distance
  `PaperLib.NormedSpace.farthestSetDist E K` when `K` is nonempty and compact and `E` is uniquely
  remotal (Proposition 2.2).
* `Papers.arxiv_1903_00294.proposition_2_2_empty_counterexample`: boundary witness showing that
  the non-emptiness hypothesis `K.Nonempty` in Proposition 2.2 is mathematically required.

## Source correspondence

- Source preprint: `uniquely_remotal_in_l_1.tex` (`arXiv:1903.00294v1`).
- Proposition 2.1 (Section 2, lines 91–106): `Papers.arxiv_1903_00294.proposition_2_1`.
- Proposition 2.2 (Section 2, lines 107–122): `Papers.arxiv_1903_00294.proposition_2_2`.
-/

public section

open Filter Metric NormedSpace Set Topology

namespace Papers.arxiv_1903_00294

/-- Sequential closedness of fibers of the farthest point map of a uniquely remotal set
(`arXiv:1903.00294v1`, Proposition 2.1): if `(u n)` converges to `x` in a normed group `X` (in
particular, any real Banach space), `y ∈ E`, and `farthestPoint E (u n) = y` for every `n`, then
`farthestPoint E x = y`. -/
theorem proposition_2_1 {X : Type*} [NormedAddCommGroup X]
    {E : Set X} (hE : IsUniquelyRemotal E) {u : ℕ → X} {x y : X}
    (hu : Tendsto u atTop (𝓝 x)) (hy : y ∈ E) (hFu : ∀ n : ℕ, farthestPoint E (u n) = y) :
    farthestPoint E x = y := by
  by_contra hne
  let w : X := farthestPoint E x
  have hw_mem : w ∈ E := farthestPoint_mem hE.isRemotal x
  have hyw : y ≠ w := Ne.symm hne
  have hlt : ‖x - y‖ < ‖x - w‖ := norm_sub_lt_norm_sub_farthestPoint hE hy hyw
  let ε : ℝ := ‖x - w‖ - ‖x - y‖
  have hε : 0 < ε := sub_pos.mpr hlt
  obtain ⟨n₀, hn₀⟩ := Metric.tendsto_atTop.mp hu (ε / 2) (half_pos hε)
  have hdist_n₀ : ‖u n₀ - x‖ < ε / 2 := by
    simpa [dist_eq_norm] using hn₀ n₀ le_rfl
  have htri₁ : ‖x - w‖ ≤ ‖u n₀ - x‖ + ‖u n₀ - w‖ := by
    calc
      ‖x - w‖ = ‖(x - u n₀) + (u n₀ - w)‖ := by congr 1; abel
      _ ≤ ‖x - u n₀‖ + ‖u n₀ - w‖ := norm_add_le _ _
      _ = ‖u n₀ - x‖ + ‖u n₀ - w‖ := by rw [norm_sub_rev]
  have htri₂ : ‖u n₀ - y‖ ≤ ‖u n₀ - x‖ + ‖x - y‖ := by
    calc
      ‖u n₀ - y‖ = ‖(u n₀ - x) + (x - y)‖ := by congr 1; abel
      _ ≤ ‖u n₀ - x‖ + ‖x - y‖ := norm_add_le _ _
  have hstrict : ‖u n₀ - y‖ < ‖u n₀ - w‖ := by
    dsimp only [ε] at hdist_n₀
    linarith
  have hmax : ‖u n₀ - w‖ ≤ ‖u n₀ - y‖ := by
    calc
      ‖u n₀ - w‖ ≤ farthestDist E (u n₀) := norm_sub_le_farthestDist hE.isBounded hw_mem (u n₀)
      _ = ‖u n₀ - farthestPoint E (u n₀)‖ := (norm_sub_farthestPoint hE.isRemotal (u n₀)).symm
      _ = ‖u n₀ - y‖ := by rw [hFu n₀]
  linarith

/-- Attainment of the set-to-set farthest distance between a nonempty compact subset `K` and a
uniquely remotal subset `E` in a normed group `X` (in particular, any real Banach space;
`arXiv:1903.00294v1`, Proposition 2.2): there exist `x ∈ K` and `e ∈ E` such that
`farthestSetDist E K = ‖e - x‖`. -/
theorem proposition_2_2 {X : Type*} [NormedAddCommGroup X]
    {K E : Set X} (hK_ne : K.Nonempty) (hK : IsCompact K) (hE : IsUniquelyRemotal E) :
    ∃ x ∈ K, ∃ e ∈ E, farthestSetDist E K = ‖e - x‖ := by
  let S : Set ℝ := (fun p : X × X ↦ ‖p.1 - p.2‖) '' (E ×ˢ K)
  have hS_ne : S.Nonempty := (hE.nonempty.prod hK_ne).image _
  have hS_bdd : BddAbove S := by
    obtain ⟨r, hr⟩ := (hE.isBounded.prod hK.isBounded).subset_closedBall (0 : X × X)
    refine ⟨r + r, ?_⟩
    rintro _ ⟨⟨e, y⟩, ⟨he, hy⟩, rfl⟩
    have hp : dist (e, y) (0, 0) ≤ r := mem_closedBall.mp (hr ⟨he, hy⟩)
    have hp' : max ‖e‖ ‖y‖ ≤ r := by simpa [Prod.dist_eq, dist_eq_norm] using hp
    have he_le : ‖e‖ ≤ r := (le_max_left ‖e‖ ‖y‖).trans hp'
    have hy_le : ‖y‖ ≤ r := (le_max_right ‖e‖ ‖y‖).trans hp'
    exact (norm_sub_le e y).trans (add_le_add he_le hy_le)
  have happrox : ∀ n : ℕ, ∃ p ∈ E ×ˢ K,
      farthestSetDist E K - (n + 1 : ℝ)⁻¹ < ‖p.1 - p.2‖ := by
    intro n
    have hlt : farthestSetDist E K - (n + 1 : ℝ)⁻¹ < sSup S := by
      have hpos : (0 : ℝ) < (n + 1 : ℝ)⁻¹ := by positivity
      linarith [show farthestSetDist E K = sSup S from rfl]
    obtain ⟨t, htS, htl⟩ := exists_lt_of_lt_csSup hS_ne hlt
    rcases htS with ⟨p, hp, rfl⟩
    exact ⟨p, hp, htl⟩
  choose p hp_mem hp_gt using happrox
  have hp_tendsto : Tendsto (fun n ↦ ‖(p n).1 - (p n).2‖) atTop (𝓝 (farthestSetDist E K)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (g := fun n : ℕ ↦ farthestSetDist E K - (n + 1 : ℝ)⁻¹)
      (h := fun _ : ℕ ↦ farthestSetDist E K) ?_ tendsto_const_nhds
      (fun n ↦ (hp_gt n).le)
      (fun n ↦ norm_sub_le_farthestSetDist hE.isBounded hK.isBounded (hp_mem n).1 (hp_mem n).2)
    simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  obtain ⟨x, hx_mem, φ, hφ_mono, hφ_tendsto⟩ :=
    hK.tendsto_subseq (fun n ↦ (hp_mem n).2)
  have hsub_tendsto : Tendsto (fun k ↦ ‖(p (φ k)).1 - (p (φ k)).2‖) atTop
      (𝓝 (farthestSetDist E K)) :=
    hp_tendsto.comp hφ_mono.tendsto_atTop
  let e_star : X := farthestPoint E x
  have he_star_mem : e_star ∈ E := farthestPoint_mem hE.isRemotal x
  have hupper_tendsto : Tendsto (fun k ↦ ‖e_star - x‖ + ‖(p (φ k)).2 - x‖) atTop
      (𝓝 (‖e_star - x‖ + 0)) :=
    tendsto_const_nhds.add (tendsto_iff_norm_sub_tendsto_zero.mp hφ_tendsto)
  rw [add_zero] at hupper_tendsto
  have hle : farthestSetDist E K ≤ ‖e_star - x‖ := by
    refine le_of_tendsto_of_tendsto hsub_tendsto hupper_tendsto (Eventually.of_forall fun k ↦ ?_)
    have h1 : ‖(p (φ k)).1 - x‖ ≤ ‖e_star - x‖ := by
      calc
        ‖(p (φ k)).1 - x‖ = ‖x - (p (φ k)).1‖ := norm_sub_rev _ _
        _ ≤ farthestDist E x := norm_sub_le_farthestDist hE.isBounded (hp_mem (φ k)).1 x
        _ = ‖x - e_star‖ := (norm_sub_farthestPoint hE.isRemotal x).symm
        _ = ‖e_star - x‖ := norm_sub_rev _ _
    calc
      ‖(p (φ k)).1 - (p (φ k)).2‖
          = ‖((p (φ k)).1 - x) + (x - (p (φ k)).2)‖ := by congr 1; abel
      _ ≤ ‖(p (φ k)).1 - x‖ + ‖x - (p (φ k)).2‖ := norm_add_le _ _
      _ = ‖(p (φ k)).1 - x‖ + ‖(p (φ k)).2 - x‖ := by rw [norm_sub_rev x]
      _ ≤ ‖e_star - x‖ + ‖(p (φ k)).2 - x‖ := add_le_add_left h1 _
  have hge : ‖e_star - x‖ ≤ farthestSetDist E K :=
    norm_sub_le_farthestSetDist hE.isBounded hK.isBounded he_star_mem hx_mem
  exact ⟨x, hx_mem, e_star, he_star_mem, le_antisymm hle hge⟩

/-- Boundary witness for Proposition 2.2 (`arXiv:1903.00294v1`): without `K.Nonempty`, the
empty compact set `K = ∅` and uniquely remotal singleton `E = {1}` in `ℝ` admit no
`x ∈ K` and `e ∈ E` realizing `farthestSetDist E K = ‖e - x‖`. -/
theorem proposition_2_2_empty_counterexample :
    IsCompact (∅ : Set ℝ) ∧ IsUniquelyRemotal ({(1 : ℝ)} : Set ℝ) ∧
      ¬ ∃ x ∈ (∅ : Set ℝ), ∃ e ∈ ({(1 : ℝ)} : Set ℝ),
        farthestSetDist ({(1 : ℝ)} : Set ℝ) ∅ = ‖e - x‖ := by
  refine ⟨isCompact_empty, isUniquelyRemotal_singleton 1, ?_⟩
  rintro ⟨x, hx, _⟩
  exact Set.notMem_empty x hx

end Papers.arxiv_1903_00294

end
