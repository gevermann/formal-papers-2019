module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oswin Aichholzer, Matias Korman, Yoshio
   Okamoto, Irene Parada, Daniel Perz, André van Renssen, Birgit Vogtenhuber, "Graphs with large
   total angular resolution", arXiv:1908.06504, https://arxiv.org/abs/1908.06504. Original paper
   copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1908_06504.Exceptions

import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.Perm.Fin

/-!
# Outer-Face Subcycle Separation and Case 3 (`k = 5`) of Lemma 3

Develops unoriented `4`-cycle interior separation (`not_two_edges_into_four_cycle`), the general
outer-face subcycle non-enclosure lemma (`outer_subcycle_polyParity_false`), and proves Case 3
(`planeUnboundedCellSize = 5`) of Lemma 3 (`lemma:2n-6` of `arXiv:1908.06504`): every connected
plane drawing with `TAR > 60°` and outer face size `5` satisfies `m + 6 ≤ 2n` or is isomorphic to
E4, E5, or E6.

## Main results

- `polyParity_comp_finRev`: cyclic reversal preserves `polyParity`.
- `not_two_edges_into_four_cycle`: orientation-free `4`-gon interior killer lemma.
- `outer_interior_polyParity_true`: vertices outside a simple outer cycle have `polyParity = true`.
- `outer_subcycle_polyParity_false`: any simple subcycle of `G` whose corners respect the outer
  cycle cannot enclose an outer vertex lying on a connected outer arc outside the subcycle.
- `lemma_outer_five_cases`: complete classification for `planeUnboundedCellSize = 5`.
-/

public section

namespace Papers.arxiv_1908_06504

open Complex Function Set
open Cslib.Polygonal
open scoped Real

section OuterSubcycleSeparation

variable {V : Type*}

/-- Cyclic reversal preserves `polyParity` for every `p ≥ 3`. -/
theorem polyParity_comp_finRev {p : ℕ} (hp : 3 ≤ p) (P : Fin p → ℂ) (z : ℂ) :
    polyParity (P ∘ finRev p) z = polyParity P z := by
  classical
  rw [polyParity_eq_rayParity, polyParity_eq_rayParity]; unfold rayParity
  refine Fintype.sum_equiv ((finRev p).trans (finRotate p).symm) _ _ fun i ↦ ?_
  refine if_congr ?_ rfl rfl
  simp only [Equiv.trans_apply, polyStart_eq, polyEnd_eq, Function.comp_apply,
    finRev_rotate hp, Equiv.apply_symm_apply, rayCrosses_reverse]

/-- **Unoriented `4`-gon interior killer lemma**: in a plane drawing `(G, ν)` with `TAR > 60°` and
global height-distinct rotation `ξ ≠ 0`, for ANY simple `4`-cycle `Q` (regardless of CW/CCW
orientation), at most ONE pair `(i, u)` has `u ∉ range Q`, `polyParity (ν' ∘ Q) (ν' u) = true`,
and `G.Adj (Q i) u`. -/
theorem not_two_edges_into_four_cycle [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    (hP : IsPlaneStraightLineDrawing G ν) (ht : Real.pi / 3 < totalAngularResolution G ν)
    {ξ : ℂ} (hξ : ξ ≠ 0) (hP' : IsPlaneStraightLineDrawing G (fun v ↦ ξ * ν v))
    (hinj_im : Injective (fun v : V ↦ (ξ * ν v).im))
    (hmono : ∀ u v : V, lexCoord (ν u) < lexCoord (ν v) → (ξ * ν u).im < (ξ * ν v).im)
    {Q : Fin 4 → V} (hQ_inj : Injective Q)
    (hQ_adj : ∀ i : Fin 4, G.Adj (Q i) (Q (finRotate 4 i)))
    {i₁ i₂ : Fin 4} {u₁ u₂ : V} (hne : (i₁, u₁) ≠ (i₂, u₂))
    (h1 : u₁ ∉ Set.range Q ∧
      polyParity ((fun v ↦ ξ * ν v) ∘ Q) (ξ * ν u₁) = true ∧ G.Adj (Q i₁) u₁)
    (h2 : u₂ ∉ Set.range Q ∧
      polyParity ((fun v ↦ ξ * ν v) ∘ Q) (ξ * ν u₂) = true ∧ G.Adj (Q i₂) u₂) :
    False := by
  have hsimple := cycle_isSimplePolygon hP (by omega) hQ_inj hQ_adj
  rcases simplePolygon_ccw_or_rev hsimple with hccw | hccw
  · exact not_two_edges_into_ccw_four_cycle hP ht hξ hP' hinj_im hQ_adj hccw
      (isHeightDistinctCCW_of_ccw_mul_left hξ hccw hinj_im hmono) hne h1 h2
  · let Q' : Fin 4 → V := Q ∘ finRev 4
    have hfinRev4_inv : ∀ i : Fin 4, finRev 4 (finRev 4 i) = i := by intro i; fin_cases i <;> decide
    have hQ'_adj : ∀ i : Fin 4, G.Adj (Q' i) (Q' (finRotate 4 i)) := fun i ↦ by
      simp only [Q', Function.comp_apply, finRev_rotate (p := 4) (by omega)]
      have h := hQ_adj ((finRotate 4).symm (finRev 4 i))
      rw [Equiv.apply_symm_apply] at h
      exact h.symm
    have hccw' : IsCCWSimplePolygon (ν ∘ Q') := hccw
    have hpar : ∀ z : ℂ, polyParity ((fun v ↦ ξ * ν v) ∘ Q') z =
        polyParity ((fun v ↦ ξ * ν v) ∘ Q) z := fun z ↦
      polyParity_comp_finRev (by omega) ((fun v ↦ ξ * ν v) ∘ Q) z
    have hrange : Set.range Q' = Set.range Q := by
      ext x; simp only [Set.mem_range, Q', Function.comp_apply]
      exact ⟨fun ⟨i, hi⟩ ↦ ⟨finRev 4 i, hi⟩,
        fun ⟨i, hi⟩ ↦ ⟨finRev 4 i, by rw [hfinRev4_inv]; exact hi⟩⟩
    have hinv : ∀ i : Fin 4, Q' (finRev 4 i) = Q i := fun i ↦ by
      simp only [Q', Function.comp_apply, hfinRev4_inv]
    have hne' : (finRev 4 i₁, u₁) ≠ (finRev 4 i₂, u₂) := fun h ↦
      hne (Prod.ext ((finRev 4).injective (Prod.mk.inj h).1) (Prod.mk.inj h).2)
    exact not_two_edges_into_ccw_four_cycle hP ht hξ hP' hinj_im hQ'_adj hccw'
      (isHeightDistinctCCW_of_ccw_mul_left hξ hccw' hinj_im hmono) hne'
      ⟨hrange ▸ h1.1, (hpar _).trans h1.2.1, (hinv i₁).symm ▸ h1.2.2⟩
      ⟨hrange ▸ h2.1, (hpar _).trans h2.2.1, (hinv i₂).symm ▸ h2.2.2⟩

/-- Every vertex `v ∉ Set.range c` of a connected plane drawing with simple outer cycle `c` lies
strictly inside `c` (`polyParity (ν' ∘ c) (ν' v) = true`). -/
theorem outer_interior_polyParity_true [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    (hP : IsPlaneStraightLineDrawing G ν) (hconn : G.Connected) (he : G.edgeSet.Nonempty)
    (hp : 3 ≤ planeUnboundedCellSize G ν)
    (hinj : Injective (fun i : Fin (planeUnboundedCellSize G ν) ↦
      outerFaceVert hP hconn he i.1))
    {ξ : ℂ} (hξ : ξ ≠ 0) (hP' : IsPlaneStraightLineDrawing G (fun v ↦ ξ * ν v))
    (hinj_im : Injective (fun v : V ↦ (ξ * ν v).im))
    (hmono : ∀ u v : V, lexCoord (ν u) < lexCoord (ν v) → (ξ * ν u).im < (ξ * ν v).im)
    {v : V} (hv : v ∉ Set.range (fun i : Fin (planeUnboundedCellSize G ν) ↦
      outerFaceVert hP hconn he i.1)) :
    polyParity ((fun w ↦ ξ * ν w) ∘ fun i : Fin (planeUnboundedCellSize G ν) ↦
      outerFaceVert hP hconn he i.1) (ξ * ν v) = true := by
  let p := planeUnboundedCellSize G ν
  let c : Fin p → V := fun i ↦ outerFaceVert hP hconn he i.1
  let ν' : V → ℂ := fun w ↦ ξ * ν w
  obtain ⟨hc_adj, hc_ccw, hc_int⟩ := outerFace_simple_isCCW_and_interior hP hconn he hp hinj
  have hc_hd := isHeightDistinctCCW_of_ccw_mul_left hξ hc_ccw hinj_im hmono
  have hD := (isPlaneStraightLineDrawing_iff.mp hP).1
  -- Walk from `v` to `c ⟨0, by omega⟩` and stop at the last vertex before entering `Set.range c`.
  obtain ⟨w⟩ := hconn v (c ⟨0, by omega⟩)
  have hex : ∀ {a b : V} (wk : G.Walk a b), a ∉ Set.range c → b ∈ Set.range c →
      ∃ (u : V) (i : Fin p), u ∉ Set.range c ∧ G.Adj (c i) u ∧
        polyParity (ν' ∘ c) (ν' a) = polyParity (ν' ∘ c) (ν' u) := by
    intro a b wk
    induction wk with
    | nil => intro ha hb; exact (ha hb).elim
    | @cons a b d hab wk' ih =>
      intro ha hd
      by_cases hb : b ∈ Set.range c
      · obtain ⟨i, rfl⟩ := hb
        exact ⟨a, i, ha, hab.symm, rfl⟩
      · obtain ⟨u, i, hu, hadj, heq⟩ := ih hb hd
        exact ⟨u, i, hu, hadj,
          (polyParity_eq_of_adj_disjoint hP' hinj_im hc_adj hab ha hb).trans heq⟩
  obtain ⟨u, i, hu, hadj, heq⟩ := hex w hv ⟨⟨0, by omega⟩, rfl⟩
  rw [heq]
  have hsbtw := hc_int i u hadj (fun h ↦ hu ⟨finRotate p i, h.symm⟩)
    (fun h ↦ hu ⟨(finRotate p).symm i, h.symm⟩)
  have hsbtw' : sbtw ((ν' (c (finRotate p i)) - ν' (c i)).arg : Real.Angle)
      ((ν' u - ν' (c i)).arg : Real.Angle)
      ((ν' (c ((finRotate p).symm i)) - ν' (c i)).arg : Real.Angle) := by
    have h1 : ν (c (finRotate p i)) - ν (c i) ≠ 0 := hc_ccw.1.edge_vec_ne_zero i
    have h2 : ν u - ν (c i) ≠ 0 := sub_ne_zero.mpr (hD.1.ne hadj.ne.symm)
    have h3 : ν (c ((finRotate p).symm i)) - ν (c i) ≠ 0 := hc_ccw.1.prev_vec_ne_zero i
    simpa only [ν', mul_sub] using (sbtw_arg_mul_left hξ h1 h2 h3).mpr hsbtw
  exact (polyParity_eq_true_iff_sbtw_of_adj hP' hc_adj hc_hd hu hadj
    (hinj_im.ne hadj.ne.symm)).mpr hsbtw'

/-- Helper on `Real.Angle`: if `a, b, c` are nonzero vectors in the right half-plane
(`re > 0 ∨ (re = 0 ∧ im > 0)`) with `sbtw a.arg b.arg c.arg`, then `a.arg < b.arg < c.arg` and
both `0 < cross2D a b` and `0 < cross2D b c`. -/
private theorem cross2D_pos_of_right_half_sbtw {a b c : ℂ}
    (ha : 0 < a.re ∨ (a.re = 0 ∧ 0 < a.im))
    (hb : 0 < b.re ∨ (b.re = 0 ∧ 0 < b.im))
    (hc : 0 < c.re ∨ (c.re = 0 ∧ 0 < c.im))
    (hcross_ac : 0 < cross2D a c)
    (hs : sbtw (a.arg : Real.Angle) (b.arg : Real.Angle) (c.arg : Real.Angle)) :
    0 < cross2D a b ∧ 0 < cross2D b c := by
  have ha0 : a ≠ 0 := fun h ↦ by subst h; simp at ha
  have hb0 : b ≠ 0 := fun h ↦ by subst h; simp at hb
  have hc0 : c ≠ 0 := fun h ↦ by subst h; simp at hc
  have hrange : ∀ z : ℂ, (0 < z.re ∨ (z.re = 0 ∧ 0 < z.im)) →
      -(Real.pi / 2) < z.arg ∧ z.arg ≤ Real.pi / 2 := fun z hz ↦ by
    rcases hz with hre | ⟨hre, him⟩
    · exact ⟨Complex.neg_pi_div_two_lt_arg_iff.mpr (Or.inl hre),
        (Complex.arg_lt_pi_div_two_iff.mpr (Or.inl hre)).le⟩
    · rw [Complex.arg_eq_pi_div_two_iff.mpr ⟨hre, him⟩]
      exact ⟨by linarith [Real.pi_pos], le_rfl⟩
  have hcross_sin : ∀ x y : ℂ, x ≠ 0 → y ≠ 0 →
      cross2D x y = ‖x‖ * ‖y‖ * Real.sin (y.arg - x.arg) := fun x y hx hy ↦ by
    have hx1 := Complex.cos_arg hx; have hx2 := Complex.sin_arg x
    have hy1 := Complex.cos_arg hy; have hy2 := Complex.sin_arg y
    have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    have hny : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
    simp only [cross2D_eq_re_im]
    rw [Real.sin_sub,
      show x.re = ‖x‖ * Real.cos x.arg by field_simp [hnx] at hx1; linarith,
      show x.im = ‖x‖ * Real.sin x.arg by field_simp [hnx] at hx2; linarith,
      show y.re = ‖y‖ * Real.cos y.arg by field_simp [hny] at hy1; linarith,
      show y.im = ‖y‖ * Real.sin y.arg by field_simp [hny] at hy2; linarith]
    ring
  have hra := hrange a ha; have hrb := hrange b hb; have hrc := hrange c hc
  have hac_lt : a.arg < c.arg := by
    rw [hcross_sin a c ha0 hc0] at hcross_ac
    have hpos : 0 < ‖a‖ * ‖c‖ := mul_pos (norm_pos_iff.mpr ha0) (norm_pos_iff.mpr hc0)
    have hsin_pos : 0 < Real.sin (c.arg - a.arg) := by nlinarith
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [heq, sub_self, Real.sin_zero] at hsin_pos; exact lt_irrefl 0 hsin_pos
    · have h1 : 0 < a.arg - c.arg := by linarith
      have h2 : a.arg - c.arg < Real.pi := by linarith
      have hs' := Real.sin_pos_of_pos_of_lt_pi h1 h2
      rw [show a.arg - c.arg = -(c.arg - a.arg) by ring, Real.sin_neg] at hs'
      linarith
  -- In `(-π/2, π/2]` with `a.arg < c.arg`, `sbtw a.arg b.arg c.arg` implies `a.arg < b.arg < c.arg`
  have hab_lt : a.arg < b.arg ∧ b.arg < c.arg := by
    have hne_ab : a.arg ≠ b.arg := fun h ↦ by
      have : Fact ((0 : ℝ) < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
      rw [← h] at hs; exact hs.2 btw_rfl_right
    have hne_bc : b.arg ≠ c.arg := fun h ↦ by
      have : Fact ((0 : ℝ) < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
      rw [h] at hs; exact hs.2 btw_rfl_left
    have haI : a.arg ∈ Ioo (-(Real.pi / 2)) (-(Real.pi / 2) + 2 * Real.pi) :=
      ⟨hra.1, by linarith [Real.pi_pos, hra.2]⟩
    have hbI : b.arg ∈ Ioo (-(Real.pi / 2)) (-(Real.pi / 2) + 2 * Real.pi) :=
      ⟨hrb.1, by linarith [Real.pi_pos, hrb.2]⟩
    have hcI : c.arg ∈ Ioo (-(Real.pi / 2)) (-(Real.pi / 2) + 2 * Real.pi) :=
      ⟨hrc.1, by linarith [Real.pi_pos, hrc.2]⟩
    rcases (sbtw_angle_iff_cyclic_lt haI hbI hcI hne_ab hne_bc hac_lt.ne).mp hs with
      h | ⟨_, h2⟩ | ⟨h1, _⟩
    · exact h
    · linarith
    · linarith
  constructor
  · rw [hcross_sin a b ha0 hb0]
    exact mul_pos (mul_pos (norm_pos_iff.mpr ha0) (norm_pos_iff.mpr hb0))
      (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
  · rw [hcross_sin b c hb0 hc0]
    exact mul_pos (mul_pos (norm_pos_iff.mpr hb0) (norm_pos_iff.mpr hc0))
      (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))

/-- **General Outer-Subcycle Non-Enclosure Lemma**:
Let `c : Fin p → V` (`p ≥ 4`) be the simple outer cycle of `(G, ν)` with global height-distinct
rotation `ξ ≠ 0` (`ν' = ξ * ν`), and let `Q : Fin q → V` (`q ≥ 3`) be a simple cycle of `G` whose
corners on `c` preserve at least one incident outer-cycle edge in the same cyclic orientation:
`∀ j i, Q j = c i → Q (j + 1) = c (i + 1) ∨ Q (j - 1) = c (i - 1)`.
If `k₀ : Fin p` satisfies `c k₀ ∉ Set.range Q`, AND every vertex `c k` (`k ∉ Q`) is reachable from
`c k₀` via a walk in `G` avoiding `Set.range Q` — or specifically `c k₀` is adjacent to some `Q j`
that matches `c (k₀ ± 1)` — wait: even simpler, if `c k₀` lies on a single connected outer-cycle
arc disjoint from `Set.range Q` (i.e., `∀ r : Fin p, c r ∉ Set.range Q → ∃ w : G.Walk (c r) (c k₀)`
avoiding `Set.range Q`), then **`polyParity (ν' ∘ Q) (ν' (c k₀)) = false`**! -/
theorem outer_subcycle_polyParity_false [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    (hP : IsPlaneStraightLineDrawing G ν) (hconn : G.Connected) (he : G.edgeSet.Nonempty)
    (hp : 4 ≤ planeUnboundedCellSize G ν)
    (hinj : Injective (fun i : Fin (planeUnboundedCellSize G ν) ↦
      outerFaceVert hP hconn he i.1))
    {ξ : ℂ} (hξ : ξ ≠ 0) (hP' : IsPlaneStraightLineDrawing G (fun v ↦ ξ * ν v))
    (hinj_im : Injective (fun v : V ↦ (ξ * ν v).im))
    (hmono : ∀ u v : V, lexCoord (ν u) < lexCoord (ν v) → (ξ * ν u).im < (ξ * ν v).im)
    {q : ℕ} (hq : 3 ≤ q) {Q : Fin q → V} (hQ_inj : Injective Q)
    (hQ_adj : ∀ j : Fin q, G.Adj (Q j) (Q (finRotate q j)))
    (hmatch : ∀ (j : Fin q) (i : Fin (planeUnboundedCellSize G ν)),
      Q j = outerFaceVert hP hconn he i.1 →
      Q (finRotate q j) = outerFaceVert hP hconn he (finRotate _ i).1 ∨
      Q ((finRotate q).symm j) = outerFaceVert hP hconn he ((finRotate _).symm i).1)
    {k₀ : Fin (planeUnboundedCellSize G ν)}
    (_hk₀ : outerFaceVert hP hconn he k₀.1 ∉ Set.range Q)
    (harc : ∀ r : Fin (planeUnboundedCellSize G ν),
      outerFaceVert hP hconn he r.1 ∉ Set.range Q →
      ∃ w : G.Walk (outerFaceVert hP hconn he r.1) (outerFaceVert hP hconn he k₀.1),
        ∀ x ∈ w.support, x ∉ Set.range Q)
    (hbdry : ∃ (j₀ : Fin q) (i₀ : Fin (planeUnboundedCellSize G ν)),
      Q j₀ = outerFaceVert hP hconn he i₀.1 ∧
      outerFaceVert hP hconn he (finRotate _ i₀).1 ∉ Set.range Q ∧
      Q (finRotate q j₀) ≠ outerFaceVert hP hconn he (finRotate _ i₀).1 ∧
      Q ((finRotate q).symm j₀) = outerFaceVert hP hconn he ((finRotate _).symm i₀).1) :
    polyParity ((fun w ↦ ξ * ν w) ∘ Q) (ξ * ν (outerFaceVert hP hconn he k₀.1)) = false := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let p := planeUnboundedCellSize G ν
  let c : Fin p → V := fun i ↦ outerFaceVert hP hconn he i.1
  let ν' : V → ℂ := fun w ↦ ξ * ν w
  obtain ⟨hc_adj, hc_ccw, hc_int⟩ := outerFace_simple_isCCW_and_interior hP hconn he (by omega) hinj
  have hD := (isPlaneStraightLineDrawing_iff.mp hP).1
  -- Find the global `lexCoord`-minimum vertex `v_min` of `G`!
  have hneV : (Finset.univ : Finset V).Nonempty := ⟨c ⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨v_min, _, hv_min⟩ := Finset.exists_min_image Finset.univ (fun x ↦ lexCoord (ν x)) hneV
  have hv_min_all : ∀ x : V, lexCoord (ν v_min) ≤ lexCoord (ν x) := fun x ↦
    hv_min x (Finset.mem_univ x)
  -- `v_min` MUST lie on `Set.range c` (otherwise `polyParity (ν' ∘ c) (ν' v_min) = true`,
  -- contradicting `polyParity_eq_false_of_im_lt`!).
  have hv_min_on_c : v_min ∈ Set.range c := by
    by_contra hnot
    have htrue := outer_interior_polyParity_true hP hconn he (by omega) hinj hξ hP' hinj_im hmono
      hnot
    have hfalse : polyParity (ν' ∘ c) (ν' v_min) = false := by
      refine polyParity_eq_false_of_im_lt fun i ↦ hmono v_min (c i) ?_
      exact lt_of_le_of_ne (hv_min_all (c i))
        (lexCoord_injective.ne (hD.1.ne fun h ↦ hnot ⟨i, h.symm⟩))
    exact Bool.false_ne_true (hfalse.symm.trans htrue)
  obtain ⟨i_min, hi_min⟩ := hv_min_on_c
  by_cases hmin_in_Q : v_min ∈ Set.range Q
  · -- Case 1: `v_min ∈ Set.range Q`: then `Q` is CCW!
    obtain ⟨j_min, hj_min⟩ := hmin_in_Q
    have hQ_ccw : IsCCWSimplePolygon (ν ∘ Q) := by
      refine ⟨cycle_isSimplePolygon hP hq hQ_inj hQ_adj, fun j₁ hj₁ ↦ ?_⟩
      have hj_eq : j_min = j₁ := hQ_inj (hD.1 (lexCoord_injective
        (le_antisymm (hv_min_all (Q j₁) |> fun h ↦ by rwa [← hj_min] at h) (hj₁ j_min))))
      subst hj_eq
      have hQ_eq_c : Q j_min = c i_min := hj_min.trans hi_min.symm
      have hright : ∀ u : V, u ≠ c i_min →
          0 < (ν u - ν (c i_min)).re ∨
            ((ν u - ν (c i_min)).re = 0 ∧ 0 < (ν u - ν (c i_min)).im) := by
        intro u hu
        have hlt : lexCoord (ν (c i_min)) < lexCoord (ν u) :=
          lt_of_le_of_ne (hi_min ▸ hv_min_all u) (lexCoord_injective.ne (hD.1.ne hu.symm))
        rcases Prod.Lex.lt_iff.mp hlt with hre | ⟨hre, him⟩
        · simp only [ofLex_lexCoord] at hre; exact Or.inl (sub_pos.mpr hre)
        · simp only [ofLex_lexCoord] at hre him
          exact Or.inr ⟨sub_eq_zero.mpr hre.symm, sub_pos.mpr him⟩
      have hcr_c : 0 < cross2D (ν (c (finRotate p i_min)) - ν (c i_min))
          (ν (c ((finRotate p).symm i_min)) - ν (c i_min)) :=
        hc_ccw.2 i_min fun r ↦ by
          change lexCoord (ν (c i_min)) ≤ lexCoord (ν (c r))
          rw [hi_min]; exact hv_min_all (c r)
      have ha_r := hright _ (hc_adj i_min).ne.symm
      have hc_r := hright _ (by
        have h := hc_adj ((finRotate p).symm i_min); rw [Equiv.apply_symm_apply] at h; exact h.ne)
      simp only [Function.comp_apply]
      rw [hQ_eq_c]
      rcases hmatch j_min i_min hQ_eq_c with hnext | hprev
      · rw [hnext]
        by_cases hp_eq : Q ((finRotate q).symm j_min) = c ((finRotate p).symm i_min)
        · rw [hp_eq]; exact hcr_c
        · have hadj_p : G.Adj (c i_min) (Q ((finRotate q).symm j_min)) := by
            have h := hQ_adj ((finRotate q).symm j_min); rw [Equiv.apply_symm_apply, hQ_eq_c] at h
            exact h.symm
          have hne_n : Q ((finRotate q).symm j_min) ≠ c (finRotate p i_min) := fun h ↦
            finRotate_ne_symm hq j_min (hQ_inj (hnext.trans h.symm))
          have hs := hc_int i_min _ hadj_p hne_n hp_eq
          exact (cross2D_pos_of_right_half_sbtw ha_r (hright _ hadj_p.ne.symm) hc_r hcr_c hs).1
      · rw [hprev]
        by_cases hn_eq : Q (finRotate q j_min) = c (finRotate p i_min)
        · rw [hn_eq]; exact hcr_c
        · have hadj_n : G.Adj (c i_min) (Q (finRotate q j_min)) := hQ_eq_c ▸ hQ_adj j_min
          have hne_p : Q (finRotate q j_min) ≠ c ((finRotate p).symm i_min) := fun h ↦
            finRotate_ne_symm hq j_min (hQ_inj (h.trans hprev.symm))
          have hs := hc_int i_min _ hadj_n hn_eq hne_p
          exact (cross2D_pos_of_right_half_sbtw ha_r (hright _ hadj_n.ne.symm) hc_r hcr_c hs).2
    -- Use `hbdry` to evaluate `polyParity` at the arc endpoint `c (i₀ + 1) ∉ Set.range Q`, then
    -- transport along `harc` to `c k₀`!
    obtain ⟨j₀, i₀, hQ0, hnot1, hne1, hprev0⟩ := hbdry
    have hQ_hd := isHeightDistinctCCW_of_ccw_mul_left hξ hQ_ccw hinj_im hmono
    have hadj01 : G.Adj (Q j₀) (c (finRotate p i₀)) := by
      have h : Q j₀ = c i₀ := hQ0; rw [h]; exact hc_adj i₀
    have hfalse1 : polyParity (ν' ∘ Q) (ν' (c (finRotate p i₀))) = false := by
      by_contra hne_f
      have htrue1 : polyParity (ν' ∘ Q) (ν' (c (finRotate p i₀))) = true := by
        cases h : polyParity (ν' ∘ Q) (ν' (c (finRotate p i₀))) <;> simp_all
      have hsbtw' := (polyParity_eq_true_iff_sbtw_of_adj hP' hQ_adj hQ_hd hnot1 hadj01
        (hinj_im.ne hadj01.ne.symm)).mp htrue1
      have hne_a : ν (Q (finRotate q j₀)) - ν (Q j₀) ≠ 0 := hQ_ccw.1.edge_vec_ne_zero j₀
      have hne_b : ν (c (finRotate p i₀)) - ν (Q j₀) ≠ 0 :=
        sub_ne_zero.mpr (hD.1.ne hadj01.ne.symm)
      have hne_c : ν (Q ((finRotate q).symm j₀)) - ν (Q j₀) ≠ 0 := hQ_ccw.1.prev_vec_ne_zero j₀
      have hsbtw := (sbtw_arg_mul_left hξ hne_a hne_b hne_c).mp
        (by simpa only [ν', mul_sub] using hsbtw')
      rw [hQ0, hprev0] at hsbtw
      have hadj_q : G.Adj (c i₀) (Q (finRotate q j₀)) := by
        have h : Q j₀ = c i₀ := hQ0; rw [← h]; exact hQ_adj j₀
      have hne_p : Q (finRotate q j₀) ≠ c ((finRotate p).symm i₀) := fun h ↦
        finRotate_ne_symm hq j₀ (hQ_inj (h.trans hprev0.symm))
      have hsbtw_c := hc_int i₀ (Q (finRotate q j₀)) hadj_q hne1 hne_p
      have : Fact ((0 : ℝ) < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
      have h1 : btw ((ν (Q (finRotate q j₀)) - ν (c i₀)).arg : Real.Angle)
          ((ν (c (finRotate p i₀)) - ν (c i₀)).arg : Real.Angle)
          ((ν (c ((finRotate p).symm i₀)) - ν (c i₀)).arg : Real.Angle) := hsbtw.1
      have h2 : ¬ btw ((ν (c ((finRotate p).symm i₀)) - ν (c i₀)).arg : Real.Angle)
          ((ν (Q (finRotate q j₀)) - ν (c i₀)).arg : Real.Angle)
          ((ν (c (finRotate p i₀)) - ν (c i₀)).arg : Real.Angle) := hsbtw_c.2
      exact h2 (btw_cyclic_right h1)
    obtain ⟨w, hw⟩ := harc (finRotate p i₀) hnot1
    exact (polyParity_eq_of_walk_disjoint hP' hinj_im hQ_adj w hw).symm.trans hfalse1
  · -- Case 2: `v_min = c i_min ∉ Set.range Q`: `polyParity` at `v_min` is `false`, transport!
    have hfalse_min : polyParity (ν' ∘ Q) (ν' (c i_min)) = false := by
      refine polyParity_eq_false_of_im_lt fun j ↦ hmono (c i_min) (Q j) ?_
      exact lt_of_le_of_ne (hi_min ▸ hv_min_all (Q j))
        (lexCoord_injective.ne (hD.1.ne fun h ↦ hmin_in_Q ⟨j, h.symm.trans hi_min⟩))
    obtain ⟨w, hw⟩ := harc i_min (by change c i_min ∉ Set.range Q; rwa [hi_min])
    exact (polyParity_eq_of_walk_disjoint hP' hinj_im hQ_adj w hw).symm.trans hfalse_min

/-- `polyParity` XOR cancellation for a `5`-gon split by a 2-path `c 0 — u — c 2` into the
`4`-gon `![c 0, c 1, c 2, u]` and the `5`-gon `![c 0, u, c 2, c 3, c 4]`. -/
theorem polyParity_five_ear_xor {P : Fin 5 → ℂ} {u z : ℂ} :
    polyParity P z =
      xor (polyParity ![P 0, P 1, P 2, u] z) (polyParity ![P 0, u, P 2, P 3, P 4] z) := by
  classical
  have hrot4 : finRotate 4 0 = 1 ∧ finRotate 4 1 = 2 ∧ finRotate 4 2 = 3 ∧ finRotate 4 3 = 0 := by
    decide
  have hrot5 : finRotate 5 0 = 1 ∧ finRotate 5 1 = 2 ∧ finRotate 5 2 = 3 ∧ finRotate 5 3 = 4 ∧
      finRotate 5 4 = 0 := by decide
  rw [← Bool.add_eq_xor]
  simp only [polyParity_eq_rayParity, rayParity, polyStart_eq, polyEnd_eq,
    Fin.sum_univ_five, Fin.sum_univ_four,
    hrot4.1, hrot4.2.1, hrot4.2.2.1, hrot4.2.2.2,
    hrot5.1, hrot5.2.1, hrot5.2.2.1, hrot5.2.2.2.1, hrot5.2.2.2.2, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    rayCrosses_reverse u (P 0) z, rayCrosses_reverse (P 2) u z]
  exact (by decide : ∀ a b c d e g h : Bool,
    a + b + c + d + e = (a + b + h + g) + (g + h + c + d + e)) _ _ _ _ _ _ _

end OuterSubcycleSeparation

section OuterFiveCase

variable {V : Type*}

/-- In any connected triangle-free plane drawing with outer face size `5`, the outer face boundary
walk is injective (a non-injective closed `5`-walk without loops contains a triangle). -/
theorem outer_five_inj [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    (hP : IsPlaneStraightLineDrawing G ν) (hconn : G.Connected) (he : G.edgeSet.Nonempty)
    (hcf : G.CliqueFree 3) (hk5 : planeUnboundedCellSize G ν = 5) :
    Injective (fun i : Fin (planeUnboundedCellSize G ν) ↦ outerFaceVert hP hconn he i.1) := by
  classical
  let v : ℕ → V := outerFaceVert hP hconn he
  have hv_adj : ∀ k : ℕ, G.Adj (v k) (v (k + 1)) := outerFaceVert_adj hP hconn he
  have hv_per : ∀ k : ℕ, v (k + 5) = v k := fun k ↦ by
    dsimp only [v]
    rw [outerFaceVert_eq, outerFaceVert_eq, outerFaceDart_eq, outerFaceDart_eq]
    congr 1
    rw [pow_add, Equiv.Perm.mul_apply, ← hk5, ← outerFaceDart_eq, outerFaceDart_pow_period]
  have hno_tri : ∀ a b c : V, G.Adj a b → G.Adj b c → ¬ G.Adj a c := fun a b c hab hbc hac ↦
    hcf {a, b, c} ⟨by
      intro x hx y hy hxy
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      all_goals first | exact (hxy rfl).elim | exact hab | exact hab.symm | exact hbc |
        exact hbc.symm | exact hac | exact hac.symm,
      by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hbc.ne]
        · simp [hab.ne, hac.ne]⟩
  have hno_eq2 : ∀ t : ℕ, v t ≠ v (t + 2) := fun t heq ↦ by
    have h1 := hv_adj (t + 2)
    have h2 := hv_adj (t + 3)
    have h3 : G.Adj (v (t + 4)) (v (t + 2)) := by
      have h := hv_adj (t + 4); rw [show t + 4 + 1 = t + 5 by omega, hv_per, heq] at h; exact h
    exact hno_tri _ _ _ h1 h2 h3.symm
  intro i j hij
  have hne : i.1 ≠ j.1 → False := fun h ↦ by
    have hi : i.1 < 5 := hk5 ▸ i.2
    have hj : j.1 < 5 := hk5 ▸ j.2
    have h1 : ∀ a b : ℕ, a < b → b < 5 → v a = v b → False := fun a b hab hb heq ↦ by
      have hdiff : b - a = 1 ∨ b - a = 2 ∨ b - a = 3 ∨ b - a = 4 := by omega
      rcases hdiff with h1 | h2 | h3 | h4
      · exact (hv_adj a).ne (by rwa [show a + 1 = b by omega])
      · exact hno_eq2 a (by rwa [show a + 2 = b by omega])
      · exact hno_eq2 b (by rw [show b + 2 = a + 5 by omega, hv_per]; exact heq.symm)
      · exact (hv_adj b).ne (by rw [show b + 1 = a + 5 by omega, hv_per]; exact heq.symm)
    rcases lt_or_gt_of_ne h with hlt | hgt
    · exact h1 i.1 j.1 hlt hj hij
    · exact h1 j.1 i.1 hgt hi hij.symm
  exact Fin.ext (by_contra hne)

/-- Reflection of `Fin 5` fixing `1`, swapping `0 ↔ 2` and `3 ↔ 4`. -/
private def reflectFin5 : Equiv.Perm (Fin 5) where
  toFun := ![2, 1, 0, 4, 3]
  invFun := ![2, 1, 0, 4, 3]
  left_inv := by intro x; fin_cases x <;> decide
  right_inv := by intro x; fin_cases x <;> decide

private theorem reflectFin5_adj (a b : Fin 5) :
    (reflectFin5 b = finRotate 5 (reflectFin5 a) ∨
      reflectFin5 b = (finRotate 5).symm (reflectFin5 a)) →
    b = finRotate 5 a ∨ b = (finRotate 5).symm a := by
  fin_cases a <;> fin_cases b <;> decide

/-- Standalone isomorphism builder for exception `E6`. -/
private theorem iso_exceptionE6 {V : Type*} {G : SimpleGraph V}
    {d : Fin 5 → V} {u v : V}
    (hd_inj : Injective d) (hu_nd : ∀ k : Fin 5, u ≠ d k) (hv_nd : ∀ k : Fin 5, v ≠ d k)
    (huv_ne : u ≠ v) (hcover : ∀ x : V, (∃ k : Fin 5, d k = x) ∨ x = u ∨ x = v)
    (hd_adj : ∀ k : Fin 5, G.Adj (d k) (d (finRotate 5 k)))
    (hd_nc : ∀ a b : Fin 5, G.Adj (d a) (d b) → b = finRotate 5 a ∨ b = (finRotate 5).symm a)
    (hdu : ∀ k : Fin 5, G.Adj (d k) u ↔ k = 0 ∨ k = 2)
    (hdv : ∀ k : Fin 5, G.Adj (d k) v ↔ k = 3)
    (huv_e : G.Adj u v) : Nonempty (G ≃g exceptionE6Graph) := by
  let f : Fin 7 → V := ![d 0, d 1, d 2, d 3, d 4, u, v]
  have hfinj : Injective f := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> try rfl
    all_goals
      exfalso
      simp only [f, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hab
      first | exact hu_nd _ hab | exact hu_nd _ hab.symm
            | exact hv_nd _ hab | exact hv_nd _ hab.symm
            | exact huv_ne hab | exact huv_ne hab.symm
            | exact absurd (hd_inj hab) (by decide)
  have hfsurj : Surjective f := fun x ↦ by
    rcases hcover x with ⟨k, rfl⟩ | rfl | rfl
    · fin_cases k
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
      · exact ⟨4, rfl⟩
    · exact ⟨5, rfl⟩
    · exact ⟨6, rfl⟩
  let ef : Fin 7 ≃ V := Equiv.ofBijective f ⟨hfinj, hfsurj⟩
  have hfd : ∀ k : Fin 5, f ⟨k.1, by omega⟩ = d k := fun k ↦ by fin_cases k <;> rfl
  have hadj_5 : ∀ x : Fin 7, G.Adj (f 5) (f x) ↔ exceptionE6Graph.Adj 5 x := fun x ↦ by
    fin_cases x
    · exact ⟨fun _ ↦ by decide, fun _ ↦ ((hdu 0).mpr (Or.inl rfl)).symm⟩
    · exact ⟨fun h ↦ absurd ((hdu 1).mp h.symm) (by decide), fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun _ ↦ by decide, fun _ ↦ ((hdu 2).mpr (Or.inr rfl)).symm⟩
    · exact ⟨fun h ↦ absurd ((hdu 3).mp h.symm) (by decide), fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun h ↦ absurd ((hdu 4).mp h.symm) (by decide), fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun h ↦ (G.loopless.irrefl _ h).elim, fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun _ ↦ by decide, fun _ ↦ huv_e⟩
  have hadj_6 : ∀ x : Fin 7, G.Adj (f 6) (f x) ↔ exceptionE6Graph.Adj 6 x := fun x ↦ by
    fin_cases x
    · exact ⟨fun h ↦ absurd ((hdv 0).mp h.symm) (by decide), fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun h ↦ absurd ((hdv 1).mp h.symm) (by decide), fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun h ↦ absurd ((hdv 2).mp h.symm) (by decide), fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun _ ↦ by decide, fun _ ↦ ((hdv 3).mpr rfl).symm⟩
    · exact ⟨fun h ↦ absurd ((hdv 4).mp h.symm) (by decide), fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun _ ↦ by decide, fun _ ↦ huv_e.symm⟩
    · exact ⟨fun h ↦ (G.loopless.irrefl _ h).elim, fun h ↦ absurd h (by decide)⟩
  have h5_iff : ∀ a b : Fin 5,
      (b = finRotate 5 a ∨ b = (finRotate 5).symm a) ↔
      exceptionE6Graph.Adj ⟨a.1, by omega⟩ ⟨b.1, by omega⟩ := by decide
  have hiso : exceptionE6Graph ≃g G :=
    { toEquiv := ef
      map_rel_iff' := by
        intro a b
        change G.Adj (f a) (f b) ↔ exceptionE6Graph.Adj a b
        by_cases ha5 : a = 5
        · subst ha5; exact hadj_5 b
        · by_cases ha6 : a = 6
          · subst ha6; exact hadj_6 b
          · by_cases hb5 : b = 5
            · subst hb5; rw [G.adj_comm, exceptionE6Graph.adj_comm]; exact hadj_5 a
            · by_cases hb6 : b = 6
              · subst hb6; rw [G.adj_comm, exceptionE6Graph.adj_comm]; exact hadj_6 a
              · have ha : a.1 < 5 := by omega
                have hb : b.1 < 5 := by omega
                have hfa : f a = d ⟨a.1, ha⟩ := by simpa using hfd ⟨a.1, ha⟩
                have hfb : f b = d ⟨b.1, hb⟩ := by simpa using hfd ⟨b.1, hb⟩
                rw [hfa, hfb, show exceptionE6Graph.Adj a b ↔
                    exceptionE6Graph.Adj ⟨a.1, by omega⟩ ⟨b.1, by omega⟩ from Iff.rfl,
                  ← h5_iff ⟨a.1, ha⟩ ⟨b.1, hb⟩]
                constructor
                · exact hd_nc _ _
                · rintro (h | h)
                  · rw [h]; exact hd_adj _
                  · rw [h]; have := hd_adj ((finRotate 5).symm ⟨a.1, ha⟩)
                    rw [Equiv.apply_symm_apply] at this; exact this.symm }
  exact ⟨hiso.symm⟩

/-- **Case 3 of Lemma 3 (`k = 5`)**: every connected plane drawing with `TAR > 60°` and outer face
size `5` satisfies `m + 6 ≤ 2n` or is isomorphic to E4, E5, or E6. -/
theorem lemma_outer_five_cases [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    (hP : IsPlaneStraightLineDrawing G ν) (hconn : G.Connected) (he : G.edgeSet.Nonempty)
    (ht : Real.pi / 3 < totalAngularResolution G ν)
    (hk5 : planeUnboundedCellSize G ν = 5) :
    G.edgeSet.ncard + 6 ≤ 2 * Nat.card V ∨
    Nonempty (G ≃g exceptionE4Graph) ∨
    Nonempty (G ≃g exceptionE5Graph) ∨
    Nonempty (G ≃g exceptionE6Graph) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  by_cases hbound : G.edgeSet.ncard + 6 ≤ 2 * Nat.card V
  · exact Or.inl hbound
  have hD := (isPlaneStraightLineDrawing_iff.mp hP).1
  have hcf : G.CliqueFree 3 := cliqueFree_three_of_pi_div_three_lt_tar hD ht
  have hno_tri : ∀ a b d : V, G.Adj a b → G.Adj b d → ¬ G.Adj a d := fun a b d hab hbd had ↦
    hcf {a, b, d} ⟨by
      intro x hx y hy hxy
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      all_goals first | exact (hxy rfl).elim | exact hab | exact hab.symm | exact hbd |
        exact hbd.symm | exact had | exact had.symm,
      by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hbd.ne]
        · simp [hab.ne, had.ne]⟩
  -- From `plane_face_excess_identity`, `2m + 5 + 4 ≤ 4n`, and `¬ (m + 6 ≤ 2n)` forces `m + 5 = 2n`!
  have hm_eq : G.edgeSet.ncard + 5 = 2 * Nat.card V := by
    have hmain := lemma_main_plane hP hconn ht
    rw [hk5] at hmain; omega
  have hinj_raw := outer_five_inj hP hconn he hcf hk5
  let c : Fin 5 → V := fun i ↦ outerFaceVert hP hconn he i.1
  have hc_inj : Injective c := fun a b hab ↦ by
    have := hinj_raw (show outerFaceVert hP hconn he (⟨a.1, by omega⟩ :
        Fin (planeUnboundedCellSize G ν)).1 =
      outerFaceVert hP hconn he (⟨b.1, by omega⟩ : Fin (planeUnboundedCellSize G ν)).1 from hab)
    exact Fin.ext (Fin.mk.inj this)
  obtain ⟨hc_adj_raw, hc_ccw_raw, hc_int_raw⟩ :=
    outerFace_simple_isCCW_and_interior hP hconn he (by omega) hinj_raw
  have hc_adj : ∀ i : Fin 5, G.Adj (c i) (c (finRotate 5 i)) := fun i ↦ by
    have h := hc_adj_raw ⟨i.1, by omega⟩
    have hrot : (finRotate (planeUnboundedCellSize G ν) ⟨i.1, by omega⟩).1 = (finRotate 5 i).1 := by
      rw [val_finRotate (by omega), val_finRotate (by omega)]; simp only [hk5]
    simpa only [c, hrot] using h
  -- `C_5` has no chords (any chord creates a triangle!).
  have hc_no_chord : ∀ i j : Fin 5, G.Adj (c i) (c j) →
      j = finRotate 5 i ∨ j = (finRotate 5).symm i := by
    intro i j hij
    fin_cases i <;> fin_cases j
    all_goals first
      | exact (hij.ne rfl).elim
      | exact Or.inl (by decide)
      | exact Or.inr (by decide)
      | exact (hno_tri _ _ _ (hc_adj 0) (hc_adj 1) hij).elim
      | exact (hno_tri _ _ _ (hc_adj 0) (hc_adj 1) hij.symm).elim
      | exact (hno_tri _ _ _ (hc_adj 1) (hc_adj 2) hij).elim
      | exact (hno_tri _ _ _ (hc_adj 1) (hc_adj 2) hij.symm).elim
      | exact (hno_tri _ _ _ (hc_adj 2) (hc_adj 3) hij).elim
      | exact (hno_tri _ _ _ (hc_adj 2) (hc_adj 3) hij.symm).elim
      | exact (hno_tri _ _ _ (hc_adj 3) (hc_adj 4) hij).elim
      | exact (hno_tri _ _ _ (hc_adj 3) (hc_adj 4) hij.symm).elim
      | exact (hno_tri _ _ _ (hc_adj 4) (hc_adj 0) hij).elim
      | exact (hno_tri _ _ _ (hc_adj 4) (hc_adj 0) hij.symm).elim
  -- Bound the number of crossing edges `E_cross` from `c` to interior `V' = V \ S` by `≤ 3`.
  let S : Finset V := Finset.univ.image c
  have hS_card : S.card = 5 := by
    rw [Finset.card_image_of_injective _ hc_inj, Finset.card_univ, Fintype.card_fin]
  have hmem_S : ∀ x : V, x ∈ S ↔ x ∈ Set.range c := fun x ↦ by simp [S]
  let E_cross : Finset (Fin 5 × V) := Finset.univ.filter fun p : Fin 5 × V ↦
    p.2 ∉ S ∧ G.Adj (c p.1) p.2
  have hE_cross_le : E_cross.card ≤ 3 := by
    have hobs := obs_inner_degree_cycle hD ht (by omega) hc_adj_raw hc_ccw_raw
    -- Map `E_cross` into `Σ i : Fin (planeUnboundedCellSize G ν), innerDegree`!
    have hfib : E_cross.card = ∑ i : Fin 5, (Finset.univ.filter fun u : V ↦
        u ∉ S ∧ G.Adj (c i) u).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun p _ ↦ ⟨p.1, p.2⟩) ?_ ?_ ?_
      · intro p hp; simp only [E_cross, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        simpa only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] using hp
      · intro a _ b _ h; obtain ⟨h1, h2⟩ := Sigma.ext_iff.mp h; exact Prod.ext h1 (eq_of_heq h2)
      · intro ⟨i, u⟩ hu; simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter,
          true_and] at hu
        exact ⟨(i, u), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩, rfl⟩
    let eq5 : Fin 5 ≃ Fin (planeUnboundedCellSize G ν) := finCongr hk5.symm
    have hsum_eq : ∑ i : Fin (planeUnboundedCellSize G ν),
        innerDegree G ν (fun k ↦ outerFaceVert hP hconn he k.1) i =
        ∑ i : Fin 5, innerDegree G ν (fun k ↦ outerFaceVert hP hconn he k.1) (eq5 i) :=
      (Fintype.sum_equiv eq5 _ _ (fun _ ↦ rfl)).symm
    have hobs' : ∑ i : Fin 5, innerDegree G ν (fun k ↦ outerFaceVert hP hconn he k.1) (eq5 i) ≤
        2 * 5 - 7 := by
      rw [← hsum_eq, ← hk5]; exact hobs
    have hle : ∑ i : Fin 5, (Finset.univ.filter fun u : V ↦ u ∉ S ∧ G.Adj (c i) u).card ≤
        ∑ i : Fin 5, innerDegree G ν (fun k ↦ outerFaceVert hP hconn he k.1) (eq5 i) := by
      refine Finset.sum_le_sum fun i _ ↦ card_le_innerDegree _ fun u hu ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      have hadj' : G.Adj (outerFaceVert hP hconn he (eq5 i).1) u := hu.2
      have hnot1 : u ≠ outerFaceVert hP hconn he (finRotate _ (eq5 i)).1 := fun h ↦ by
        apply hu.1; rw [hmem_S]
        exact ⟨eq5.symm (finRotate _ (eq5 i)), by simp [c, eq5, h]⟩
      have hnot2 : u ≠ outerFaceVert hP hconn he ((finRotate _).symm (eq5 i)).1 := fun h ↦ by
        apply hu.1; rw [hmem_S]
        exact ⟨eq5.symm ((finRotate _).symm (eq5 i)), by simp [c, eq5, h]⟩
      exact ⟨hadj', hnot1, hnot2, hc_int_raw (eq5 i) u hadj' hnot1 hnot2⟩
    omega
  -- Split `V` into `S` (`5`) and `V' = {x // x ∉ S}` (`n'`), and `G.edgeSet` into `E_cyc` (`5`),
  -- `E_cross`, and `G'.edgeSet` (`m'`).
  let V' := {x : V // x ∉ S}
  let G' : SimpleGraph V' := G.induce {x : V | x ∉ S}
  let ν' : V' → ℂ := ν ∘ Subtype.val
  have hP'_ind : IsPlaneStraightLineDrawing G' ν' := induce_isPlaneStraightLineDrawing hP _
  have ht'_ind : Real.pi / 3 < totalAngularResolution G' ν' := lt_of_lt_of_le ht (tar_le_induce _)
  have hn_split : Nat.card V' + 5 = Nat.card V := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    have h1 : Fintype.card V' = (Finset.univ \ S).card := by
      rw [Fintype.card_subtype]; congr 1; ext x; simp
    rw [h1, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hS_card]
    have hle : 5 ≤ Fintype.card V := hS_card ▸ Finset.card_le_univ S
    omega
  have hm_split : G'.edgeSet.ncard + E_cross.card + 5 = G.edgeSet.ncard := by
    let E_cyc : Finset (Sym2 V) := Finset.univ.image fun i : Fin 5 ↦ s(c i, c (finRotate 5 i))
    have hE_cyc_card : E_cyc.card = 5 := by
      rw [Finset.card_image_of_injective _ fun i j h ↦ by
        rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, h2⟩
        · exact hc_inj h1
        · exfalso
          have hi : i = finRotate 5 j := hc_inj h1
          have hj : finRotate 5 i = j := hc_inj h2
          exact finRotate_ne_symm (by omega) i (hj.trans (by rw [hi, Equiv.symm_apply_apply]))]
      rw [Finset.card_univ, Fintype.card_fin]
    let mapC : Fin 5 × V → Sym2 V := fun p ↦ s(c p.1, p.2)
    have hmapC_inj : Set.InjOn mapC E_cross := fun a ha b hb hab ↦ by
      have ha' := (Finset.mem_filter.mp ha).2
      have hb' := (Finset.mem_filter.mp hb).2
      rcases Sym2.eq_iff.mp hab with ⟨h1, h2⟩ | ⟨h1, _⟩
      · exact Prod.ext (hc_inj h1) h2
      · exact (hb'.1 (h1 ▸ Finset.mem_image.mpr ⟨a.1, Finset.mem_univ _, rfl⟩)).elim
    let E_cr : Finset (Sym2 V) := E_cross.image mapC
    have hE_cr_card : E_cr.card = E_cross.card := Finset.card_image_of_injOn hmapC_inj
    let mapI : Sym2 V' ↪ Sym2 V := ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩
    let E_in : Finset (Sym2 V) := G'.edgeFinset.map mapI
    have hd1 : Disjoint E_cyc E_cr := by
      rw [Finset.disjoint_left]; intro e h1 h2
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨p, hp, hp_eq⟩ := Finset.mem_image.mp h2
      have hp' := (Finset.mem_filter.mp hp).2
      rcases Sym2.eq_iff.mp hp_eq with ⟨_, h2'⟩ | ⟨_, h2'⟩
      · exact hp'.1 (h2' ▸ Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)
      · exact hp'.1 (h2' ▸ Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)
    have hd2 : Disjoint (E_cyc ∪ E_cr) E_in := by
      rw [Finset.disjoint_left]; intro e h1 h2
      obtain ⟨e', _, rfl⟩ := Finset.mem_map.mp h2
      induction e' using Sym2.ind with | _ a b =>
      change s(a.1, b.1) ∈ E_cyc ∪ E_cr at h1
      rcases Finset.mem_union.mp h1 with hc' | hcr'
      · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hc'
        rcases Sym2.eq_iff.mp hi with ⟨h1', _⟩ | ⟨h1', _⟩
        · exact a.2 (h1' ▸ Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
        · exact b.2 (h1' ▸ Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
      · obtain ⟨p, _, hp⟩ := Finset.mem_image.mp hcr'
        rcases Sym2.eq_iff.mp hp with ⟨h1', _⟩ | ⟨h1', _⟩
        · exact a.2 (h1' ▸ Finset.mem_image.mpr ⟨p.1, Finset.mem_univ _, rfl⟩)
        · exact b.2 (h1' ▸ Finset.mem_image.mpr ⟨p.1, Finset.mem_univ _, rfl⟩)
    have hpart : G.edgeFinset = (E_cyc ∪ E_cr) ∪ E_in := by
      ext e; induction e using Sym2.ind with | _ x y =>
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_union,
        E_cyc, E_cr, E_in, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_map,
        E_cross, Finset.mem_filter, mapC, mapI, Function.Embedding.coeFn_mk]
      constructor
      · intro hxy
        by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
        · left; left
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
          rcases hc_no_chord i j hxy with rfl | rfl
          · exact ⟨i, rfl⟩
          · exact ⟨(finRotate 5).symm i, by rw [Equiv.apply_symm_apply, Sym2.eq_swap]⟩
        · left; right
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
          exact ⟨(i, y), ⟨hy, hxy⟩, rfl⟩
        · left; right
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
          exact ⟨(j, x), ⟨hx, hxy.symm⟩, Sym2.eq_swap⟩
        · right; exact ⟨s(⟨x, hx⟩, ⟨y, hy⟩), hxy, rfl⟩
      · rintro ((⟨i, h⟩ | ⟨p, ⟨_, hadj⟩, h⟩) | ⟨e', he', h⟩)
        · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hc_adj i
          · exact (hc_adj i).symm
        · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hadj
          · exact hadj.symm
        · induction e' using Sym2.ind with | _ a b =>
          change s(a.1, b.1) = s(x, y) at h
          rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact he'
          · exact he'.symm
    have h1 : G.edgeSet.ncard = G.edgeFinset.card := by rw [← Set.ncard_coe_finset]; simp
    have h2 : G'.edgeSet.ncard = G'.edgeFinset.card := by rw [← Set.ncard_coe_finset]; simp
    rw [h1, h2, hpart, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
      hE_cyc_card, hE_cr_card, Finset.card_map]
    omega
  have hbal : G'.edgeSet.ncard + E_cross.card = 2 * Nat.card V' := by omega
  -- Case split on `Nat.card V' ∈ {0, 1, 2}` vs `≥ 3`!
  by_cases hn'3 : 3 ≤ Nat.card V'
  · -- `n' ≥ 3`: whether `G'` is connected (`cor_two_n_sub_four`) or disconnected
    -- (`lemma_disconnected`), `m' + 4 ≤ 2n'`, contradicting `m' + E_cross.card = 2n'`.
    exfalso
    have hm'_le : G'.edgeSet.ncard + 4 ≤ 2 * Nat.card V' := by
      by_cases hconn' : G'.Connected
      · exact cor_two_n_sub_four (isPlaneStraightLineDrawing_iff.mp hP'_ind).1 hconn' hn'3 ht'_ind
      · rcases lemma_disconnected (isPlaneStraightLineDrawing_iff.mp hP'_ind).1 hconn' hn'3 ht'_ind
          with h | ⟨h3, h1⟩ <;> omega
    omega
  -- Now `Nat.card V' ∈ {0, 1, 2}`!
  have hn'012 : Nat.card V' = 0 ∨ Nat.card V' = 1 ∨ Nat.card V' = 2 := by omega
  rcases hn'012 with hn'0 | hn'1 | hn'2
  · -- `n' = 0`: `G ≃g exceptionE4Graph` (`C_5`)!
    right; left
    have hsurj : Surjective c := fun x ↦ by
      by_contra hnot
      have hx : x ∉ S := fun hm ↦ hnot (by rwa [hmem_S] at hm)
      have hpos : 0 < Nat.card V' := Nat.card_pos_iff.mpr ⟨⟨⟨x, hx⟩⟩, inferInstance⟩
      omega
    let ef : Fin 5 ≃ V := Equiv.ofBijective c ⟨hc_inj, hsurj⟩
    have hiso : exceptionE4Graph ≃g G :=
      { toEquiv := ef
        map_rel_iff' := by
          intro a b
          dsimp only [ef, Equiv.ofBijective_apply]
          constructor
          · intro hab
            rcases hc_no_chord a b hab with rfl | rfl
            · fin_cases a <;> decide
            · fin_cases a <;> decide
          · intro hab
            fin_cases a <;> fin_cases b <;> try exact absurd hab (by decide)
            all_goals first
              | exact hc_adj 0 | exact (hc_adj 0).symm
              | exact hc_adj 1 | exact (hc_adj 1).symm
              | exact hc_adj 2 | exact (hc_adj 2).symm
              | exact hc_adj 3 | exact (hc_adj 3).symm
              | exact hc_adj 4 | exact (hc_adj 4).symm }
    exact ⟨hiso.symm⟩
  · -- `n' = 1`: `m' = 0`, `E_cross.card = 2` ⇒ `G ≃g exceptionE5Graph`!
    right; right; left
    obtain ⟨⟨u, hu_notS⟩, hu_uniq⟩ := Nat.card_eq_one_iff_exists.mp hn'1
    have hm'0 : G'.edgeSet.ncard = 0 := by
      have hsub : Subsingleton V' := ⟨fun a b ↦ (hu_uniq a).trans (hu_uniq b).symm⟩
      have hemp : G'.edgeSet = ∅ := by
        ext e; induction e using Sym2.ind with | _ a b =>
        simp only [SimpleGraph.mem_edgeSet, Set.mem_empty_iff_false, iff_false]
        intro hab; exact hab.ne (Subsingleton.elim a b)
      rw [hemp, Set.ncard_empty]
    have hEc2 : E_cross.card = 2 := by omega
    have hu_adj_card : (Finset.univ.filter fun i : Fin 5 ↦ G.Adj (c i) u).card = 2 := by
      rw [← hEc2]
      refine Finset.card_bij (fun i _ ↦ (i, u)) ?_ ?_ ?_
      · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu_notS, hi⟩
      · intro a _ b _ h; exact (Prod.mk.inj h).1
      · intro ⟨i, w⟩ hw; simp only [E_cross, Finset.mem_filter, Finset.mem_univ, true_and] at hw
        have hw_eq : w = u := congrArg Subtype.val (hu_uniq ⟨w, hw.1⟩)
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_eq ▸ hw.2⟩, Prod.ext rfl hw_eq.symm⟩
    obtain ⟨i₁, i₂, hi_ne, hi_set⟩ := Finset.card_eq_two.mp hu_adj_card
    have hiu : ∀ i : Fin 5, G.Adj (c i) u ↔ i = i₁ ∨ i = i₂ := fun i ↦ by
      have hm : i ∈ ({i₁, i₂} : Finset (Fin 5)) ↔ i = i₁ ∨ i = i₂ := by simp
      rw [← hm, ← hi_set]; simp
    have hi1_adj : G.Adj (c i₁) u := (hiu i₁).mpr (Or.inl rfl)
    have hi2_adj : G.Adj (c i₂) u := (hiu i₂).mpr (Or.inr rfl)
    have hnonadj : ¬ G.Adj (c i₁) (c i₂) := fun h ↦ hno_tri _ _ _ h hi2_adj hi1_adj
    -- Find `i₀ : Fin 5` such that `{i₁, i₂} = {i₀, finRotate 5 (finRotate 5 i₀)}`!
    have hex_rot : ∃ i₀ : Fin 5,
        (i₁ = i₀ ∧ i₂ = finRotate 5 (finRotate 5 i₀)) ∨
        (i₂ = i₀ ∧ i₁ = finRotate 5 (finRotate 5 i₀)) := by
      fin_cases i₁ <;> fin_cases i₂
      all_goals first
        | exact (hi_ne rfl).elim
        | exact (hnonadj (hc_adj 0)).elim | exact (hnonadj (hc_adj 0).symm).elim
        | exact (hnonadj (hc_adj 1)).elim | exact (hnonadj (hc_adj 1).symm).elim
        | exact (hnonadj (hc_adj 2)).elim | exact (hnonadj (hc_adj 2).symm).elim
        | exact (hnonadj (hc_adj 3)).elim | exact (hnonadj (hc_adj 3).symm).elim
        | exact (hnonadj (hc_adj 4)).elim | exact (hnonadj (hc_adj 4).symm).elim
        | exact ⟨0, Or.inl (by decide)⟩ | exact ⟨0, Or.inr (by decide)⟩
        | exact ⟨1, Or.inl (by decide)⟩ | exact ⟨1, Or.inr (by decide)⟩
        | exact ⟨2, Or.inl (by decide)⟩ | exact ⟨2, Or.inr (by decide)⟩
        | exact ⟨3, Or.inl (by decide)⟩ | exact ⟨3, Or.inr (by decide)⟩
        | exact ⟨4, Or.inl (by decide)⟩ | exact ⟨4, Or.inr (by decide)⟩
    obtain ⟨i₀, hrot_eq⟩ := hex_rot
    let c' : Fin 5 → V := fun k ↦ c ((finRotate 5 ^ i₀.1) k)
    have hc'_inj : Injective c' := hc_inj.comp (finRotate 5 ^ i₀.1).injective
    have hc'_adj : ∀ k : Fin 5, G.Adj (c' k) (c' (finRotate 5 k)) := fun k ↦ by
      have h := hc_adj ((finRotate 5 ^ i₀.1) k)
      have hcomm : finRotate 5 ((finRotate 5 ^ i₀.1) k) = (finRotate 5 ^ i₀.1) (finRotate 5 k) := by
        rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← pow_succ', ← pow_succ]
      rwa [hcomm] at h
    have hc'_no_chord : ∀ a b : Fin 5, G.Adj (c' a) (c' b) →
        b = finRotate 5 a ∨ b = (finRotate 5).symm a := fun a b hab ↦ by
      have hcomm : ∀ x : Fin 5, finRotate 5 ((finRotate 5 ^ i₀.1) x) =
          (finRotate 5 ^ i₀.1) (finRotate 5 x) := fun x ↦ by
        rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← pow_succ', ← pow_succ]
      rcases hc_no_chord _ _ hab with h | h
      · left; exact (finRotate 5 ^ i₀.1).injective (h.trans (hcomm a))
      · right
        apply (finRotate 5 ^ i₀.1).injective
        apply (finRotate 5).injective
        rw [h, Equiv.apply_symm_apply, hcomm, Equiv.apply_symm_apply]
    have hu_c' : ∀ k : Fin 5, G.Adj (c' k) u ↔ k = 0 ∨ k = 2 := by
      intro k; rw [hiu]
      rcases hrot_eq with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ <;> rw [h1', h2'] <;>
        fin_cases i₀ <;> fin_cases k <;> decide
    let f : Fin 6 → V := ![c' 0, c' 1, c' 2, c' 3, c' 4, u]
    have hu_ne : ∀ k : Fin 5, u ≠ c' k := fun k h ↦
      hu_notS (h ▸ Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)
    have hfinj : Injective f := fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;> try rfl
      all_goals
        exfalso
        simp only [f, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hab
        first | exact hu_ne _ hab | exact hu_ne _ hab.symm
              | exact absurd (hc'_inj hab) (by decide)
    have hfsurj : Surjective f := fun x ↦ by
      by_cases hx : x ∈ S
      · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
        generalize hm_def : (finRotate 5 ^ i₀.1).symm k = m
        have hm : c' m = c k := by dsimp only [c']; rw [← hm_def, Equiv.apply_symm_apply]
        fin_cases m
        · exact ⟨0, hm⟩
        · exact ⟨1, hm⟩
        · exact ⟨2, hm⟩
        · exact ⟨3, hm⟩
        · exact ⟨4, hm⟩
      · have hxu : x = u := congrArg Subtype.val (hu_uniq ⟨x, hx⟩)
        exact ⟨5, hxu.symm⟩
    let ef : Fin 6 ≃ V := Equiv.ofBijective f ⟨hfinj, hfsurj⟩
    have hiso : exceptionE5Graph ≃g G :=
      { toEquiv := ef
        map_rel_iff' := by
          intro a b
          fin_cases a <;> fin_cases b
          all_goals
            dsimp only [ef, Equiv.ofBijective_apply, f]
            simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
            first
            | exact ⟨fun _ ↦ by decide, fun _ ↦ by
                first
                | exact hc'_adj 0 | exact (hc'_adj 0).symm
                | exact hc'_adj 1 | exact (hc'_adj 1).symm
                | exact hc'_adj 2 | exact (hc'_adj 2).symm
                | exact hc'_adj 3 | exact (hc'_adj 3).symm
                | exact hc'_adj 4 | exact (hc'_adj 4).symm
                | exact (hu_c' 0).mpr (Or.inl rfl) | exact ((hu_c' 0).mpr (Or.inl rfl)).symm
                | exact (hu_c' 2).mpr (Or.inr rfl) | exact ((hu_c' 2).mpr (Or.inr rfl)).symm⟩
            | exact ⟨fun h ↦ absurd h (by
                first
                | exact G.loopless.irrefl _
                | exact fun h' ↦ by
                    rcases hc'_no_chord _ _ h' with h1 | h1 <;> exact absurd h1 (by decide)
                | exact fun h' ↦ by
                    rcases (hu_c' _).mp h' with h1 | h1 <;> exact absurd h1 (by decide)
                | exact fun h' ↦ by
                    rcases (hu_c' _).mp h'.symm with h1 | h1 <;> exact absurd h1 (by decide)),
                fun h ↦ absurd h (by decide)⟩ }
    exact ⟨hiso.symm⟩
  · -- `n' = 2`: `m' = 1`, `E_cross.card = 3`, kill `v - c 1` via `not_two_edges_into_four_cycle`
    -- ⇒ `G ≃g exceptionE6Graph` (E6)!
    right; right; right
    have hm'_le1 : G'.edgeSet.ncard ≤ 1 := by
      have hle := SimpleGraph.card_edgeFinset_le_card_choose_two (G := G')
      rw [Nat.card_eq_fintype_card] at hn'2
      rw [hn'2] at hle
      have h1 : G'.edgeSet.ncard = G'.edgeFinset.card := by rw [← Set.ncard_coe_finset]; simp
      rw [h1]; exact hle
    have hm'1 : G'.edgeSet.ncard = 1 := by omega
    have hEc3 : E_cross.card = 3 := by omega
    have hcard_V' : (Finset.univ : Finset V').card = 2 := by
      rw [Finset.card_univ, ← Nat.card_eq_fintype_card, hn'2]
    obtain ⟨u', v', huv'_ne, hV'_eq⟩ := Finset.card_eq_two.mp hcard_V'
    have huv_adj : G.Adj u'.1 v'.1 := by
      have hne_E' : G'.edgeFinset.Nonempty := Finset.card_pos.mp (by
        have h1 : G'.edgeSet.ncard = G'.edgeFinset.card := by rw [← Set.ncard_coe_finset]; simp
        omega)
      obtain ⟨e, he⟩ := hne_E'
      induction e using Sym2.ind with | _ a b =>
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
      have ha : a = u' ∨ a = v' := by
        have := hV'_eq ▸ Finset.mem_univ a; simpa using this
      have hb : b = u' ∨ b = v' := by
        have := hV'_eq ▸ Finset.mem_univ b; simpa using this
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact (he.ne rfl).elim
      · exact he
      · exact he.symm
      · exact (he.ne rfl).elim
    -- Count `N_c(u')` and `N_c(v')`; their sum is `3`, and each has cardinality `≤ 2` (since 3
    -- vertices of `C_5` contain an edge, making a triangle!).
    let Nu : Finset (Fin 5) := Finset.univ.filter fun i : Fin 5 ↦ G.Adj (c i) u'.1
    let Nv : Finset (Fin 5) := Finset.univ.filter fun i : Fin 5 ↦ G.Adj (c i) v'.1
    have hsum_N : Nu.card + Nv.card = 3 := by
      rw [← hEc3]
      have hdisj : Disjoint (Nu.image fun i ↦ (i, u'.1)) (Nv.image fun i ↦ (i, v'.1)) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx1
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hx2
        exact huv'_ne (Subtype.ext (Prod.mk.inj hj).2.symm)
      have heq : E_cross = (Nu.image fun i ↦ (i, u'.1)) ∪ (Nv.image fun i ↦ (i, v'.1)) := by
        ext ⟨i, w⟩
        simp only [E_cross, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_image, Nu, Nv, Prod.mk.injEq]
        constructor
        · rintro ⟨hw, hadj⟩
          have hmem : (⟨w, hw⟩ : V') = u' ∨ (⟨w, hw⟩ : V') = v' := by
            have := hV'_eq ▸ Finset.mem_univ (⟨w, hw⟩ : V'); simpa using this
          rcases hmem with h | h
          · left; exact ⟨i, congrArg Subtype.val h ▸ hadj, rfl, (congrArg Subtype.val h).symm⟩
          · right; exact ⟨i, congrArg Subtype.val h ▸ hadj, rfl, (congrArg Subtype.val h).symm⟩
        · rintro (⟨i', hi', rfl, rfl⟩ | ⟨i', hi', rfl, rfl⟩)
          · exact ⟨u'.2, hi'⟩
          · exact ⟨v'.2, hi'⟩
      rw [heq, Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1),
        Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1)]
    have hN_le2 : ∀ w : V, (Finset.univ.filter fun i : Fin 5 ↦ G.Adj (c i) w).card ≤ 2 := by
      intro w
      let A := Finset.univ.filter fun i : Fin 5 ↦ G.Adj (c i) w
      change A.card ≤ 2
      by_contra hgt
      have h3 : 3 ≤ A.card := by omega
      have hex_adj : ∃ i : Fin 5, i ∈ A ∧ finRotate 5 i ∈ A := by
        by_contra hno; push Not at hno
        have hdisj : Disjoint A (A.image (finRotate 5)) := by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx2
          exact hno y hy hx1
        have hu := Finset.card_union_of_disjoint hdisj
        rw [Finset.card_image_of_injective _ (finRotate 5).injective] at hu
        have hle5 : (A ∪ A.image (finRotate 5)).card ≤ 5 :=
          (Finset.card_le_univ _).trans (by simp)
        omega
      obtain ⟨i, hi1, hi2⟩ := hex_adj
      exact hno_tri _ _ _ (hc_adj i) (Finset.mem_filter.mp hi2).2
        (Finset.mem_filter.mp hi1).2
    -- WLOG `u` has 2 neighbors on `C_5` and `v` has 1 neighbor on `C_5`!
    have hex_uv : ∃ (u v : V'), u ≠ v ∧ G.Adj u.1 v.1 ∧
        (Finset.univ.filter fun i : Fin 5 ↦ G.Adj (c i) u.1).card = 2 ∧
        (Finset.univ.filter fun i : Fin 5 ↦ G.Adj (c i) v.1).card = 1 ∧
        ∀ x : V', x = u ∨ x = v := by
      have hu2 : Nu.card ≤ 2 := hN_le2 u'.1
      have hv2 : Nv.card ≤ 2 := hN_le2 v'.1
      by_cases h : Nu.card = 2
      · exact ⟨u', v', huv'_ne, huv_adj, h, show Nv.card = 1 by omega,
          fun x ↦ by have := hV'_eq ▸ Finset.mem_univ x; simpa using this⟩
      · exact ⟨v', u', huv'_ne.symm, huv_adj.symm, show Nv.card = 2 by omega,
          show Nu.card = 1 by omega,
          fun x ↦ by have := hV'_eq ▸ Finset.mem_univ x; simpa [or_comm] using this⟩
    obtain ⟨u, v, huv_ne, huv_e, hNu2, hNv1, hV'_uv⟩ := hex_uv
    obtain ⟨i₁, i₂, hi_ne, hi_set⟩ := Finset.card_eq_two.mp hNu2
    obtain ⟨r_v, hr_set⟩ := Finset.card_eq_one.mp hNv1
    have hiu : ∀ i : Fin 5, G.Adj (c i) u.1 ↔ i = i₁ ∨ i = i₂ := fun i ↦ by
      have hm : i ∈ ({i₁, i₂} : Finset (Fin 5)) ↔ i = i₁ ∨ i = i₂ := by simp
      rw [← hm, ← hi_set]; simp
    have hiv : ∀ i : Fin 5, G.Adj (c i) v.1 ↔ i = r_v := fun i ↦ by
      have hm : i ∈ ({r_v} : Finset (Fin 5)) ↔ i = r_v := by simp
      rw [← hm, ← hr_set]; simp
    have hnonadj : ¬ G.Adj (c i₁) (c i₂) := fun h ↦
      hno_tri _ _ _ h ((hiu i₂).mpr (Or.inr rfl)) ((hiu i₁).mpr (Or.inl rfl))
    have hex_rot : ∃ i₀ : Fin 5,
        (i₁ = i₀ ∧ i₂ = finRotate 5 (finRotate 5 i₀)) ∨
        (i₂ = i₀ ∧ i₁ = finRotate 5 (finRotate 5 i₀)) := by
      fin_cases i₁ <;> fin_cases i₂
      all_goals first
        | exact (hi_ne rfl).elim
        | exact (hnonadj (hc_adj 0)).elim | exact (hnonadj (hc_adj 0).symm).elim
        | exact (hnonadj (hc_adj 1)).elim | exact (hnonadj (hc_adj 1).symm).elim
        | exact (hnonadj (hc_adj 2)).elim | exact (hnonadj (hc_adj 2).symm).elim
        | exact (hnonadj (hc_adj 3)).elim | exact (hnonadj (hc_adj 3).symm).elim
        | exact (hnonadj (hc_adj 4)).elim | exact (hnonadj (hc_adj 4).symm).elim
        | exact ⟨0, Or.inl (by decide)⟩ | exact ⟨0, Or.inr (by decide)⟩
        | exact ⟨1, Or.inl (by decide)⟩ | exact ⟨1, Or.inr (by decide)⟩
        | exact ⟨2, Or.inl (by decide)⟩ | exact ⟨2, Or.inr (by decide)⟩
        | exact ⟨3, Or.inl (by decide)⟩ | exact ⟨3, Or.inr (by decide)⟩
        | exact ⟨4, Or.inl (by decide)⟩ | exact ⟨4, Or.inr (by decide)⟩
    obtain ⟨i₀, hrot_eq⟩ := hex_rot
    let c' : Fin 5 → V := fun k ↦ c ((finRotate 5 ^ i₀.1) k)
    have hc'_inj : Injective c' := hc_inj.comp (finRotate 5 ^ i₀.1).injective
    have hc'_adj : ∀ k : Fin 5, G.Adj (c' k) (c' (finRotate 5 k)) := fun k ↦ by
      have h := hc_adj ((finRotate 5 ^ i₀.1) k)
      have hcomm : finRotate 5 ((finRotate 5 ^ i₀.1) k) = (finRotate 5 ^ i₀.1) (finRotate 5 k) := by
        rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← pow_succ', ← pow_succ]
      rwa [hcomm] at h
    have hc'_no_chord : ∀ a b : Fin 5, G.Adj (c' a) (c' b) →
        b = finRotate 5 a ∨ b = (finRotate 5).symm a := fun a b hab ↦ by
      have hcomm : ∀ x : Fin 5, finRotate 5 ((finRotate 5 ^ i₀.1) x) =
          (finRotate 5 ^ i₀.1) (finRotate 5 x) := fun x ↦ by
        rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← pow_succ', ← pow_succ]
      rcases hc_no_chord _ _ hab with h | h
      · left; exact (finRotate 5 ^ i₀.1).injective (h.trans (hcomm a))
      · right
        apply (finRotate 5 ^ i₀.1).injective; apply (finRotate 5).injective
        rw [h, Equiv.apply_symm_apply, hcomm, Equiv.apply_symm_apply]
    have hu_c' : ∀ k : Fin 5, G.Adj (c' k) u.1 ↔ k = 0 ∨ k = 2 := by
      intro k; rw [hiu]
      rcases hrot_eq with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ <;> rw [h1', h2'] <;>
        fin_cases i₀ <;> fin_cases k <;> decide
    set r' : Fin 5 := (finRotate 5 ^ i₀.1).symm r_v
    have hv_c' : ∀ k : Fin 5, G.Adj (c' k) v.1 ↔ k = r' := fun k ↦ by
      rw [hiv]
      exact ⟨fun h ↦ by dsimp only [r']; rw [← h, Equiv.symm_apply_apply],
        fun h ↦ by rw [h]; exact Equiv.apply_symm_apply _ _⟩
    -- `r' ≠ 0` and `r' ≠ 2` (by `CliqueFree 3` since `G.Adj u.1 v.1`!).
    have hr'_ne0 : r' ≠ 0 := fun h ↦
      hno_tri _ _ _ ((hu_c' 0).mpr (Or.inl rfl)) huv_e ((hv_c' 0).mpr h.symm)
    have hr'_ne2 : r' ≠ 2 := fun h ↦
      hno_tri _ _ _ ((hu_c' 2).mpr (Or.inr rfl)) huv_e ((hv_c' 2).mpr h.symm)
    -- **GEOMETRIC KILLER**: `r' ≠ 1`!
    have hr'_ne1 : r' ≠ 1 := by
      intro hr1
      obtain ⟨ξ, hξ, hP_rot, _, hinj_im, hmono⟩ := exists_global_height_rotation hP
      let νr : V → ℂ := fun w ↦ ξ * ν w
      let Q₁ : Fin 4 → V := ![c' 0, c' 1, c' 2, u.1]
      let Q₂ : Fin 5 → V := ![c' 0, u.1, c' 2, c' 3, c' 4]
      have hu_ne : ∀ k : Fin 5, u.1 ≠ c' k := fun k h ↦
        u.2 (h ▸ Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)
      have hv_ne : ∀ k : Fin 5, v.1 ≠ c' k := fun k h ↦
        v.2 (h ▸ Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)
      have hQ₁_inj : Injective Q₁ := fun a b hab ↦ by
        fin_cases a <;> fin_cases b <;> try rfl
        all_goals
          exfalso
          simp only [Q₁, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hab
          first | exact hu_ne _ hab | exact hu_ne _ hab.symm
                | exact absurd (hc'_inj hab) (by decide)
      have hQ₁_adj : ∀ j : Fin 4, G.Adj (Q₁ j) (Q₁ (finRotate 4 j)) := fun j ↦ by
        fin_cases j
        · exact hc'_adj 0
        · exact hc'_adj 1
        · exact (hu_c' 2).mpr (Or.inr rfl)
        · exact ((hu_c' 0).mpr (Or.inl rfl)).symm
      have hQ₂_inj : Injective Q₂ := fun a b hab ↦ by
        fin_cases a <;> fin_cases b <;> try rfl
        all_goals
          exfalso
          simp only [Q₂, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hab
          first | exact hu_ne _ hab | exact hu_ne _ hab.symm
                | exact absurd (hc'_inj hab) (by decide)
      have hQ₂_adj : ∀ j : Fin 5, G.Adj (Q₂ j) (Q₂ (finRotate 5 j)) := fun j ↦ by
        fin_cases j
        · exact (hu_c' 0).mpr (Or.inl rfl)
        · exact ((hu_c' 2).mpr (Or.inr rfl)).symm
        · exact hc'_adj 2
        · exact hc'_adj 3
        · exact hc'_adj 4
      -- Show `polyParity (νr ∘ Q₂) (νr (c' 1)) = false` via `outer_subcycle_polyParity_false`!
      let eq5 : Fin 5 ≃ Fin (planeUnboundedCellSize G ν) := finCongr hk5.symm
      let idx : Fin 5 → Fin (planeUnboundedCellSize G ν) := fun k ↦ eq5 ((finRotate 5 ^ i₀.1) k)
      have hidx_eq : ∀ k : Fin 5, outerFaceVert hP hconn he (idx k).1 = c' k := fun k ↦ rfl
      have hidx_rot : ∀ k : Fin 5,
          finRotate (planeUnboundedCellSize G ν) (idx k) = idx (finRotate 5 k) := fun k ↦ by
        ext; rw [val_finRotate (by omega)]
        dsimp only [idx, eq5]
        simp only [finCongr, Equiv.coe_fn_mk, Fin.val_cast]
        rw [show (finRotate 5 ^ i₀.1) (finRotate 5 k) = finRotate 5 ((finRotate 5 ^ i₀.1) k) by
          rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← pow_succ, ← pow_succ']]
        rw [val_finRotate (by omega), hk5]
      have hidx_srot : ∀ k : Fin 5,
          (finRotate (planeUnboundedCellSize G ν)).symm (idx k) = idx ((finRotate 5).symm k) :=
        fun k ↦ by
          apply (finRotate _).injective
          rw [Equiv.apply_symm_apply, hidx_rot, Equiv.apply_symm_apply]
      have hc'1_not_Q₂ : outerFaceVert hP hconn he (idx 1).1 ∉ Set.range Q₂ := by
        rw [hidx_eq]; rintro ⟨j, hj⟩
        fin_cases j <;> simp only [Q₂, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hj
        · exact absurd (hc'_inj hj) (by decide)
        · exact hu_ne 1 hj
        · exact absurd (hc'_inj hj) (by decide)
        · exact absurd (hc'_inj hj) (by decide)
        · exact absurd (hc'_inj hj) (by decide)
      have hfalse_c1 : polyParity (νr ∘ Q₂) (νr (c' 1)) = false := by
        have h := outer_subcycle_polyParity_false hP hconn he (by omega) hinj_raw hξ hP_rot
          hinj_im hmono (by omega) hQ₂_inj hQ₂_adj ?_ hc'1_not_Q₂ ?_ ?_
        · simpa only [hidx_eq] using h
        · intro j i hji
          have hi_eq : i = idx ((finRotate 5 ^ i₀.1).symm (eq5.symm i)) := by
            dsimp only [idx]; rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
          generalize hm_def : (finRotate 5 ^ i₀.1).symm (eq5.symm i) = m
          rw [hm_def] at hi_eq
          subst hi_eq
          rw [hidx_eq] at hji
          rw [hidx_rot, hidx_srot, hidx_eq, hidx_eq]
          fin_cases j <;> simp only [Q₂, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hji
          · have hm0 : m = 0 := (hc'_inj hji).symm; subst hm0
            right; rfl
          · exact (hu_ne m hji).elim
          · have hm2 : m = 2 := (hc'_inj hji).symm; subst hm2
            left; rfl
          · have hm3 : m = 3 := (hc'_inj hji).symm; subst hm3
            left; rfl
          · have hm4 : m = 4 := (hc'_inj hji).symm; subst hm4
            left; rfl
        · intro r hr
          have hr_eq : r = idx 1 := by
            by_contra hne
            apply hr
            generalize hm_def : (finRotate 5 ^ i₀.1).symm (eq5.symm r) = m
            have hr_m : r = idx m := by
              dsimp only [idx]; rw [← hm_def, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
            rw [hr_m, hidx_eq]
            fin_cases m
            · exact ⟨0, rfl⟩
            · exact (hne hr_m).elim
            · exact ⟨2, rfl⟩
            · exact ⟨3, rfl⟩
            · exact ⟨4, rfl⟩
          subst hr_eq
          exact ⟨SimpleGraph.Walk.nil, fun x hx ↦ by
            rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx; rwa [hx]⟩
        · refine ⟨0, idx 0, rfl, ?_, ?_, ?_⟩
          · rw [hidx_rot]; exact hc'1_not_Q₂
          · rw [hidx_rot, hidx_eq]; exact hu_ne 1
          · rw [hidx_srot, hidx_eq]; rfl
      -- Now `v.1 ∉ range Q₂` and `G.Adj (c' 1) v.1`, so `polyParity (νr ∘ Q₂) (νr v.1) = false`.
      have hv_not_Q₂ : v.1 ∉ Set.range Q₂ := by
        rintro ⟨j, hj⟩
        fin_cases j <;> simp only [Q₂, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hj
        · exact hv_ne 0 hj.symm
        · exact huv_ne (Subtype.ext hj)
        · exact hv_ne 2 hj.symm
        · exact hv_ne 3 hj.symm
        · exact hv_ne 4 hj.symm
      have hfalse_v : polyParity (νr ∘ Q₂) (νr v.1) = false :=
        (polyParity_eq_of_adj_disjoint hP_rot hinj_im hQ₂_adj ((hv_c' 1).mpr hr1.symm)
          hc'1_not_Q₂ hv_not_Q₂).symm.trans hfalse_c1
      -- Meanwhile `polyParity (νr ∘ c') (νr v.1) = true` (since `c'` is a cyclic shift of the outer
      -- face and `v.1 ∉ S`)!
      have htrue_c' : polyParity (νr ∘ c') (νr v.1) = true := by
        have hv_not_outer : v.1 ∉ Set.range (fun i : Fin (planeUnboundedCellSize G ν) ↦
            outerFaceVert hP hconn he i.1) := by
          rintro ⟨i, hi⟩; apply v.2; rw [hmem_S]
          exact ⟨eq5.symm i, by simp [c, eq5, hi]⟩
        have htrue_raw := outer_interior_polyParity_true hP hconn he (by omega) hinj_raw hξ hP_rot
          hinj_im hmono hv_not_outer
        -- Cyclic rotation preserves `polyParity`!
        have heq_par : polyParity (νr ∘ c') (νr v.1) =
            polyParity (νr ∘ fun i : Fin (planeUnboundedCellSize G ν) ↦
              outerFaceVert hP hconn he i.1) (νr v.1) := by
          rw [polyParity_eq_rayParity, polyParity_eq_rayParity]; unfold rayParity
          simp only [polyStart_eq, polyEnd_eq]
          refine Fintype.sum_equiv ((finRotate 5 ^ i₀.1).trans eq5) _ _ fun k ↦ ?_
          have h1 : (νr ∘ c') k =
              (νr ∘ fun i : Fin (planeUnboundedCellSize G ν) ↦
                outerFaceVert hP hconn he i.1) (idx k) := rfl
          have h2 : (νr ∘ c') (finRotate 5 k) =
              (νr ∘ fun i : Fin (planeUnboundedCellSize G ν) ↦
                outerFaceVert hP hconn he i.1) (finRotate _ (idx k)) := by
            rw [hidx_rot]; rfl
          change (if RayCrosses ((νr ∘ c') k) ((νr ∘ c') (finRotate 5 k)) (νr v.1) then true
            else 0) =
            if RayCrosses ((νr ∘ fun i ↦ outerFaceVert hP hconn he i.1) (idx k))
              ((νr ∘ fun i ↦ outerFaceVert hP hconn he i.1) (finRotate _ (idx k))) (νr v.1)
              then true else 0
          rw [h1, h2]
        exact heq_par.trans htrue_raw
      -- By `polyParity_five_ear_xor`, `polyParity (νr ∘ Q₁) (νr v.1) = true`!
      have htrue_Q₁ : polyParity (νr ∘ Q₁) (νr v.1) = true := by
        have hxor := polyParity_five_ear_xor (P := νr ∘ c') (u := νr u.1) (z := νr v.1)
        have hQ₁_eq : ![ (νr ∘ c') 0, (νr ∘ c') 1, (νr ∘ c') 2, νr u.1 ] = νr ∘ Q₁ := by
          ext k; fin_cases k <;> rfl
        have hQ₂_eq : ![(νr ∘ c') 0, νr u.1, (νr ∘ c') 2, (νr ∘ c') 3, (νr ∘ c') 4] = νr ∘ Q₂ := by
          ext k; fin_cases k <;> rfl
        rw [hQ₁_eq, hQ₂_eq, htrue_c', hfalse_v, Bool.xor_false] at hxor
        exact hxor.symm
      -- Contradiction: `v.1 ∉ range Q₁` has TWO edges into `Q₁` (`(1, v.1)` and `(3, v.1)`)!
      have hv_not_Q₁ : v.1 ∉ Set.range Q₁ := by
        rintro ⟨j, hj⟩
        fin_cases j <;> simp only [Q₁, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hj
        · exact hv_ne 0 hj.symm
        · exact hv_ne 1 hj.symm
        · exact hv_ne 2 hj.symm
        · exact huv_ne (Subtype.ext hj)
      exact not_two_edges_into_four_cycle hP ht hξ hP_rot hinj_im hmono hQ₁_inj hQ₁_adj
        (i₁ := (1 : Fin 4)) (i₂ := (3 : Fin 4)) (u₁ := v.1) (u₂ := v.1)
        (fun h ↦ absurd (Prod.mk.inj h).1 (by decide))
        ⟨hv_not_Q₁, htrue_Q₁, (hv_c' 1).mpr hr1.symm⟩
        ⟨hv_not_Q₁, htrue_Q₁, huv_e⟩
    -- Therefore `r' = 3 ∨ r' = 4`! In BOTH cases `G ≃g exceptionE6Graph`!
    have hr34 : r' = 3 ∨ r' = 4 := by
      generalize hr_eq : r' = rr
      fin_cases rr
      · exact (hr'_ne0 hr_eq).elim
      · exact (hr'_ne1 hr_eq).elim
      · exact (hr'_ne2 hr_eq).elim
      · exact Or.inl rfl
      · exact Or.inr rfl
    have build_E6 : ∀ (d : Fin 5 → V), Injective d →
        (∀ k : Fin 5, G.Adj (d k) (d (finRotate 5 k))) →
        (∀ a b : Fin 5, G.Adj (d a) (d b) → b = finRotate 5 a ∨ b = (finRotate 5).symm a) →
        (∀ k : Fin 5, G.Adj (d k) u.1 ↔ k = 0 ∨ k = 2) →
        (∀ k : Fin 5, G.Adj (d k) v.1 ↔ k = 3) →
        (∀ x : V, x ∈ S ↔ x ∈ Set.range d) →
        Nonempty (G ≃g exceptionE6Graph) := fun d hd_inj hd_adj hd_nc hdu hdv hdS ↦
      iso_exceptionE6 hd_inj (fun k h ↦ u.2 ((hdS _).mpr ⟨k, h.symm⟩))
        (fun k h ↦ v.2 ((hdS _).mpr ⟨k, h.symm⟩)) (fun h ↦ huv_ne (Subtype.ext h))
        (fun x ↦ by
          by_cases hx : x ∈ S
          · exact Or.inl ((hdS x).mp hx)
          · rcases hV'_uv ⟨x, hx⟩ with h | h
            · exact Or.inr (Or.inl (congrArg Subtype.val h))
            · exact Or.inr (Or.inr (congrArg Subtype.val h)))
        hd_adj hd_nc hdu hdv huv_e
    rcases hr34 with hr3 | hr4
    · exact build_E6 c' hc'_inj hc'_adj hc'_no_chord hu_c'
        (fun k ↦ by rw [hv_c', hr3]) fun x ↦ by
        rw [hmem_S]; exact ⟨fun ⟨k, hk⟩ ↦ ⟨(finRotate 5 ^ i₀.1).symm k, by
          dsimp only [c']; rw [Equiv.apply_symm_apply]; exact hk⟩,
          fun ⟨k, hk⟩ ↦ ⟨_, hk⟩⟩
    · -- Reflection `reflectFin5 : Equiv.Perm (Fin 5)` swapping `0↔2, 1↔1, 3↔4`!
      refine build_E6 (c' ∘ reflectFin5) (hc'_inj.comp reflectFin5.injective) ?_ ?_ ?_ ?_ ?_
      · intro k; fin_cases k
        · exact (hc'_adj 1).symm
        · exact (hc'_adj 0).symm
        · exact (hc'_adj 4).symm
        · exact (hc'_adj 3).symm
        · exact (hc'_adj 2).symm
      · intro a b hab
        exact reflectFin5_adj a b (hc'_no_chord (reflectFin5 a) (reflectFin5 b) hab)
      · intro k; simp only [Function.comp_apply, hu_c']; fin_cases k <;> decide
      · intro k; simp only [Function.comp_apply, hv_c', hr4]; fin_cases k <;> decide
      · intro x; rw [hmem_S]
        exact ⟨fun ⟨k, hk⟩ ↦ ⟨reflectFin5.symm ((finRotate 5 ^ i₀.1).symm k), by
          simp only [Function.comp_apply, c', Equiv.apply_symm_apply]; exact hk⟩,
          fun ⟨k, hk⟩ ↦ ⟨_, hk⟩⟩

end OuterFiveCase

end Papers.arxiv_1908_06504
