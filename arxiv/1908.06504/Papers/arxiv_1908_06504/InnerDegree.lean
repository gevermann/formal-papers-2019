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

public import Papers.arxiv_1908_06504.EulerBound
public import Papers.arxiv_1908_06504.PolygonAngles

import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.IntervalOrder
import CslibFrontier.Foundations.Geometry.Polygonal.AngleOrder
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.Perm.Fin

/-!
# Inner Degrees (Observation 1) and the `2n - 5` Edge Bound (Lemma 2)

Derives **Observation 1** (`obs:inner_degree`) and **Lemma 2** (`lemma:2n-5`) of
`arXiv:1908.06504` from `simplePolygon_interiorAngle_sum` and the clockwise rotation system
realization from `RotationBridge.lean`.

## Main definitions

- `innerDegree`: number of incident edges at vertex `c i` lying strictly inside the CCW interior
  sector of a simple polygon cycle `c`.
- `outerFaceDart`, `outerFaceVert`: darts and vertices along the unbounded face boundary.

## Main results

- `obs_inner_degree_cycle`, `obs_inner_degree`: **Observation 1** (`obs:inner_degree`).
- `lemma_outer_four_cases`: complete structural classification of `k = 4` connected plane drawings
  with `TAR > 60°` (`P_3`, `C_4`, `E3`, or `m + 6 ≤ 2n`).
- `lemma_two_n_sub_five`: **Lemma 2** (`lemma:2n-5`): `m + 5 ≤ 2n` for connected plane drawings on
  `n ≥ 3` vertices with `TAR > 60°` other than `P_3` and `C_4`.
-/

public section

namespace Papers.arxiv_1908_06504

open Complex Function Set
open Cslib.Complexity.Graph Cslib.Polygonal
open scoped Real

section ObservationOneAndLemmaTwo

variable {V : Type*}

/-- Number of incident edges at vertex `c i` lying strictly inside the CCW interior sector of a
simple polygon cycle `c : Fin p → V`. -/
noncomputable def innerDegree [Finite V] (G : SimpleGraph V) (ν : V → ℂ) {p : ℕ}
    (c : Fin p → V) (i : Fin p) : ℕ := by
  classical
  have : Fintype V := Fintype.ofFinite V
  exact (Finset.univ.filter fun u : V ↦
    G.Adj (c i) u ∧ u ≠ c (finRotate p i) ∧ u ≠ c ((finRotate p).symm i) ∧
      sbtw ((ν (c (finRotate p i)) - ν (c i)).arg : Real.Angle)
        ((ν u - ν (c i)).arg : Real.Angle)
        ((ν (c ((finRotate p).symm i)) - ν (c i)).arg : Real.Angle)).card

/-- Monotonicity bridge into `innerDegree`: any finset of vertices `S` whose elements are neighbors
of `c i` strictly inside the CCW interior sector has cardinality at most `innerDegree G ν c i`. -/
theorem card_le_innerDegree [Finite V] {G : SimpleGraph V} {ν : V → ℂ} {p : ℕ}
    {c : Fin p → V} {i : Fin p} (S : Finset V)
    (hS : ∀ u ∈ S, G.Adj (c i) u ∧ u ≠ c (finRotate p i) ∧ u ≠ c ((finRotate p).symm i) ∧
      sbtw ((ν (c (finRotate p i)) - ν (c i)).arg : Real.Angle)
        ((ν u - ν (c i)).arg : Real.Angle)
        ((ν (c ((finRotate p).symm i)) - ν (c i)).arg : Real.Angle)) :
    S.card ≤ innerDegree G ν c i := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  dsimp only [innerDegree]
  refine Finset.card_le_card fun u hu ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact hS u hu

/-- **Observation 1 (general simple-cycle form)**: in any straight-line drawing with `TAR > 60°`,
for any CCW simple `p`-cycle `c` (`p > 3`), the total number of incident edges entering the
interior of `c` is at most `2p - 7`. -/
theorem obs_inner_degree_cycle [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    (hD : IsStraightLineDrawing G ν) (ht : Real.pi / 3 < totalAngularResolution G ν)
    {p : ℕ} (hp : 3 < p) {c : Fin p → V}
    (hadj : ∀ i : Fin p, G.Adj (c i) (c (finRotate p i)))
    (hP : IsCCWSimplePolygon (ν ∘ c)) :
    ∑ i : Fin p, innerDegree G ν c i ≤ 2 * p - 7 := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let P : Fin p → ℂ := ν ∘ c
  have hterm : ∀ i : Fin p,
      ((innerDegree G ν c i : ℝ) + 1) * (Real.pi / 3) <
        ccwAngle (P (finRotate p i) - P i) (P ((finRotate p).symm i) - P i) := by
    intro i
    let U : Finset V := Finset.univ.filter fun u : V ↦
      G.Adj (c i) u ∧ u ≠ c (finRotate p i) ∧ u ≠ c ((finRotate p).symm i) ∧
        sbtw ((P (finRotate p i) - P i).arg : Real.Angle)
          ((ν u - P i).arg : Real.Angle)
          ((P ((finRotate p).symm i) - P i).arg : Real.Angle)
    have hcardU : U.card = innerDegree G ν c i := by
      dsimp only [innerDegree, U, P, Function.comp]
      congr 1; ext u; simp
    let f : V → ℂ := fun u ↦ ν u - P i
    have hfinj : Injective f := fun x y h ↦ hD.1 (sub_left_inj.mp h)
    let S : Finset ℂ := U.image f
    have hcardS : S.card = innerDegree G ν c i := by
      rw [Finset.card_image_of_injective U hfinj, hcardU]
    rw [← hcardS]
    have ha_adj : G.Adj (c i) (c (finRotate p i)) := hadj i
    have hc_adj : G.Adj (c i) (c ((finRotate p).symm i)) := by
      have h := hadj ((finRotate p).symm i)
      rw [Equiv.apply_symm_apply] at h; exact h.symm
    have hdir_ne_of_adj : ∀ {u₁ u₂ : V}, G.Adj (c i) u₁ → G.Adj (c i) u₂ → u₁ ≠ u₂ →
        ((ν u₁ - P i).arg : Real.Angle) ≠ ((ν u₂ - P i).arg : Real.Angle) := by
      intro u₁ u₂ h1 h2 hne heq
      have hang := lt_of_lt_of_le ht (totalAngularResolution_le_incidentAngle h1 h2 hne)
      have hne1 : ν u₁ - P i ≠ 0 := sub_ne_zero.mpr (hD.1.ne h1.ne.symm)
      have hne2 : ν u₂ - P i ≠ 0 := sub_ne_zero.mpr (hD.1.ne h2.ne.symm)
      have h0 : InnerProductGeometry.angle (ν u₁ - P i) (ν u₂ - P i) = 0 := by
        rw [angle_eq_abs_arg_div hne1 hne2]
        have hd := Complex.arg_div_coe_angle hne2 hne1
        rw [heq, sub_self] at hd
        have harg0 := congrArg Real.Angle.toReal hd
        simp only [Complex.arg_coe_angle_toReal_eq_arg, Real.Angle.toReal_zero] at harg0
        rw [harg0, abs_zero]
      rw [incidentAngle_eq_angle] at hang
      dsimp only [P, Function.comp] at h0
      rw [h0] at hang; linarith [Real.pi_pos]
    refine ccwAngle_gt_mul_of_interior_rays (hP.1.edge_vec_ne_zero i) (hP.1.prev_vec_ne_zero i)
      (hP.1.corner_dir_ne i) S ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro w hw; obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
      exact sub_ne_zero.mpr (hD.1.ne (Finset.mem_filter.mp hu).2.1.ne.symm)
    · intro w₁ hw₁ w₂ hw₂ hne
      obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_image.mp hw₁
      obtain ⟨u₂, hu₂, rfl⟩ := Finset.mem_image.mp hw₂
      exact hdir_ne_of_adj (Finset.mem_filter.mp hu₁).2.1 (Finset.mem_filter.mp hu₂).2.1
        (fun h ↦ hne (congrArg f h))
    · intro w hw; obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
      exact (Finset.mem_filter.mp hu).2.2.2.2
    · exact lt_of_lt_of_le ht (totalAngularResolution_le_incidentAngle ha_adj hc_adj
        (hP.1.2.1.ne (finRotate_ne_symm hP.1.1 i) |> fun h heq ↦ h (congrArg ν heq)))
    · intro w hw; obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
      have hu' := (Finset.mem_filter.mp hu).2
      exact lt_of_lt_of_le ht (totalAngularResolution_le_incidentAngle ha_adj hu'.1 hu'.2.1.symm)
    · intro w hw; obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
      have hu' := (Finset.mem_filter.mp hu).2
      exact lt_of_lt_of_le ht (totalAngularResolution_le_incidentAngle hu'.1 hc_adj hu'.2.2.1)
    · intro w₁ hw₁ w₂ hw₂ hne
      obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_image.mp hw₁
      obtain ⟨u₂, hu₂, rfl⟩ := Finset.mem_image.mp hw₂
      exact lt_of_lt_of_le ht (totalAngularResolution_le_incidentAngle
        (Finset.mem_filter.mp hu₁).2.1 (Finset.mem_filter.mp hu₂).2.1
        (fun h ↦ hne (congrArg f h)))
  have hsum_lt : ∑ i : Fin p, ((innerDegree G ν c i : ℝ) + 1) * (Real.pi / 3) <
      ∑ i : Fin p, ccwAngle (P (finRotate p i) - P i) (P ((finRotate p).symm i) - P i) :=
    Finset.sum_lt_sum_of_nonempty ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun i _ ↦ hterm i)
  rw [simplePolygon_interiorAngle_sum hP, ← Finset.sum_mul, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hsum_lt
  have hlt_real : (∑ i : Fin p, (innerDegree G ν c i : ℝ)) + (p : ℝ) < 3 * (p : ℝ) - 6 := by
    nlinarith [Real.pi_pos]
  have hlt_nat : (∑ i : Fin p, innerDegree G ν c i) + p < 3 * p - 6 := by
    have : ((∑ i : Fin p, innerDegree G ν c i + p : ℕ) : ℝ) < ((3 * p - 6 : ℕ) : ℝ) := by
      push_cast [show 6 ≤ 3 * p by omega]; linarith
    exact_mod_cast this
  omega

/-- The `i`-th dart along the unbounded face boundary of a connected plane drawing. -/
noncomputable def outerFaceDart [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    (hP : IsPlaneStraightLineDrawing G ν) (hconn : G.Connected) (he : G.edgeSet.Nonempty)
    (i : ℕ) : Dart (planeListedGraph G) :=
  ((planeRotation hP).faceNext ^ i) (planeOuterDart (ν := ν) hconn he)

/-- The `i`-th vertex along the unbounded face boundary of a connected plane drawing. -/
noncomputable def outerFaceVert [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    (hP : IsPlaneStraightLineDrawing G ν) (hconn : G.Connected) (he : G.edgeSet.Nonempty)
    (i : ℕ) : V :=
  dartVert (outerFaceDart hP hconn he i)

theorem outerFaceDart_eq [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    (hP : IsPlaneStraightLineDrawing G ν) (hconn : G.Connected) (he : G.edgeSet.Nonempty)
    (i : ℕ) :
    outerFaceDart hP hconn he i =
      ((planeRotation hP).faceNext ^ i) (planeOuterDart (ν := ν) hconn he) := by
  rfl

theorem outerFaceVert_eq [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    (hP : IsPlaneStraightLineDrawing G ν) (hconn : G.Connected) (he : G.edgeSet.Nonempty)
    (i : ℕ) :
    outerFaceVert hP hconn he i = dartVert (outerFaceDart hP hconn he i) := by
  rfl

theorem outerFaceDart_period [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    (hP : IsPlaneStraightLineDrawing G ν) (hconn : G.Connected) (he : G.edgeSet.Nonempty) :
    Function.minimalPeriod (planeRotation hP).faceNext (planeOuterDart (ν := ν) hconn he) =
      planeUnboundedCellSize G ν := by
  rw [planeUnboundedCellSize_eq_faceSize hP hconn he, planeOuterFace_eq_mk,
    faceSize_mk_eq_minimalPeriod]

theorem outerFaceDart_pow_period [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    (hP : IsPlaneStraightLineDrawing G ν) (hconn : G.Connected) (he : G.edgeSet.Nonempty) :
    outerFaceDart hP hconn he (planeUnboundedCellSize G ν) =
      planeOuterDart (ν := ν) hconn he := by
  unfold outerFaceDart
  rw [← outerFaceDart_period hP hconn he, ← (planeRotation hP).faceNext.iterate_eq_pow]
  exact Function.isPeriodicPt_minimalPeriod _ _

theorem outerFaceVert_adj [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    (hP : IsPlaneStraightLineDrawing G ν) (hconn : G.Connected) (he : G.edgeSet.Nonempty)
    (i : ℕ) : G.Adj (outerFaceVert hP hconn he i) (outerFaceVert hP hconn he (i + 1)) := by
  have h1 := dart_adj (outerFaceDart hP hconn he i)
  have hnext : outerFaceDart hP hconn he (i + 1) =
      (planeRotation hP).faceNext (outerFaceDart hP hconn he i) := by
    unfold outerFaceDart; rw [pow_succ', Equiv.Perm.mul_apply]
  have hveq : dartVert (outerFaceDart hP hconn he (i + 1)) =
      dartVert (outerFaceDart hP hconn he i).reverse :=
    (dartVert_injective_iff _ _).mpr (hnext ▸ faceNext_vertex_eq (planeRotation hP) _)
  simpa only [outerFaceVert, hveq] using h1

/-- When the unbounded face of a connected plane drawing on `p ≥ 3` darts has pairwise distinct
vertices, its boundary `c i := outerFaceVert hP hconn he i.1` is a CCW simple polygon, and every
non-boundary neighbor of `c i` lies strictly in the CCW interior sector at `c i`. -/
theorem outerFace_simple_isCCW_and_interior [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    (hP : IsPlaneStraightLineDrawing G ν) (hconn : G.Connected) (he : G.edgeSet.Nonempty)
    (hp3 : 3 ≤ planeUnboundedCellSize G ν)
    (hinj : Injective (fun i : Fin (planeUnboundedCellSize G ν) ↦
      outerFaceVert hP hconn he i.1)) :
    let p := planeUnboundedCellSize G ν
    let c : Fin p → V := fun i ↦ outerFaceVert hP hconn he i.1
    (∀ i : Fin p, G.Adj (c i) (c (finRotate p i))) ∧
    IsCCWSimplePolygon (ν ∘ c) ∧
    (∀ (i : Fin p) (u : V), G.Adj (c i) u → u ≠ c (finRotate p i) →
      u ≠ c ((finRotate p).symm i) →
      sbtw ((ν (c (finRotate p i)) - ν (c i)).arg : Real.Angle)
        ((ν u - ν (c i)).arg : Real.Angle)
        ((ν (c ((finRotate p).symm i)) - ν (c i)).arg : Real.Angle)) := by
  intro p c
  have hD := (isPlaneStraightLineDrawing_iff.mp hP).1
  have hdart_step : ∀ i : Fin p,
      outerFaceDart hP hconn he (finRotate p i).1 =
        (planeRotation hP).faceNext (outerFaceDart hP hconn he i.1) := by
    intro i
    rw [val_finRotate (by omega)]
    by_cases hlt : i.1 + 1 < p
    · rw [Nat.mod_eq_of_lt hlt]; unfold outerFaceDart; rw [pow_succ', Equiv.Perm.mul_apply]
    · have heq : i.1 + 1 = p := by have := i.2; omega
      rw [heq, Nat.mod_self]
      have hper := outerFaceDart_pow_period hP hconn he
      unfold outerFaceDart at hper ⊢
      have hpow : (planeRotation hP).faceNext ^ planeUnboundedCellSize G ν =
          (planeRotation hP).faceNext ^ (i.1 + 1) := congrArg _ heq.symm
      conv_lhs =>
        rw [pow_zero, Equiv.Perm.coe_one, id_eq, ← hper, hpow, pow_succ', Equiv.Perm.mul_apply]
  have hadj : ∀ i : Fin p, G.Adj (c i) (c (finRotate p i)) := by
    intro i
    have h := outerFaceVert_adj hP hconn he i.1
    have hstep : outerFaceVert hP hconn he (finRotate p i).1 =
        outerFaceVert hP hconn he (i.1 + 1) := by
      unfold outerFaceVert; rw [hdart_step i]
      unfold outerFaceDart; rw [pow_succ', Equiv.Perm.mul_apply]
    simpa only [c, hstep] using h
  have hsim : IsSimplePolygon (ν ∘ c) := by
    refine ⟨hp3, hD.1.comp hinj, fun i j hij ↦ ?_⟩
    have hne_e : s(c i, c (finRotate p i)) ≠ s(c j, c (finRotate p j)) := by
      intro heq
      rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact hij (hinj h1)
      · have hi_eq : i = finRotate p j := hinj h1
        have hj_eq : finRotate p i = j := hinj h2
        have hsym : (finRotate p).symm i = j := by rw [hi_eq, Equiv.symm_apply_apply]
        exact finRotate_ne_symm hp3 i (hj_eq.trans hsym.symm)
    have hdisj := (isPlaneStraightLineDrawing_iff.mp hP).2 (hadj i) (hadj j) hne_e
    ext x; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hx_open hx_seg
    have hne1 : x ≠ ν (c j) := fun hx ↦ hD.2 (hadj i) (c j) (hx ▸ hx_open)
    have hne2 : x ≠ ν (c (finRotate p j)) := fun hx ↦
      hD.2 (hadj i) (c (finRotate p j)) (hx ▸ hx_open)
    have hx_open2 : x ∈ openSegment ℝ (ν (c j)) (ν (c (finRotate p j))) :=
      mem_openSegment_of_mem_segment_ne hx_seg hne1 hne2
    exact hdisj ⟨x, hx_open, hx_open2⟩
  -- Key rotation relation at every vertex `i`: `r.rotate (d i) = (d (prev i)).reverse`.
  have hrot_rel : ∀ i : Fin p,
      (planeRotation hP).rotate (outerFaceDart hP hconn he i.1) =
        (outerFaceDart hP hconn he ((finRotate p).symm i).1).reverse := by
    intro i
    have h := hdart_step ((finRotate p).symm i)
    rw [Equiv.apply_symm_apply] at h
    exact ((planeRotation hP).rotate.symm_apply_eq.mp h.symm).symm
  have hccw : IsCCWSimplePolygon (ν ∘ c) := by
    refine ⟨hsim, fun i₀ hi₀ ↦ ?_⟩
    have : Nonempty V := hconn.nonempty
    have h0_left : c ⟨0, by omega⟩ = leftmostVert ν := by
      dsimp only [c, outerFaceVert, outerFaceDart]
      rw [pow_zero, Equiv.Perm.coe_one, id_eq]
      exact planeOuterDart_vert hconn he
    have hi₀_eq : i₀ = ⟨0, by omega⟩ := by
      apply hinj
      apply hD.1; apply lexCoord_injective
      refine le_antisymm (hi₀ ⟨0, by omega⟩) ?_
      change lexCoord (ν (c ⟨0, by omega⟩)) ≤ lexCoord (ν (c i₀))
      rw [h0_left]
      exact leftmostVert_le ν (c i₀)
    rw [hi₀_eq]
    -- At `c 0 = leftmostVert ν`, `d₀ = planeOuterDart` has minimum `.arg` among all outgoing darts,
    -- and `r.rotate d₀ = (d_{p-1}).reverse` has `.arg > (germ d₀).arg` (in fact maximum `.arg`),
    -- while all outgoing darts at `leftmostVert ν` have `.arg ∈ (-π/2, π/2]`!
    set d₀ := planeOuterDart (ν := ν) hconn he
    set d_in := (outerFaceDart hP hconn he ((finRotate p).symm ⟨0, by omega⟩).1).reverse
    have hd_in_vert : dartVert d_in = leftmostVert ν := by
      dsimp only [d_in]
      rw [← hrot_rel ⟨0, by omega⟩]
      have h0d : outerFaceDart hP hconn he 0 = d₀ := by simp [outerFaceDart, d₀]
      rw [h0d]
      have hsam : (planeRotation hP).rotate d₀ = (planeRotation hP).rotate d₀ := rfl
      have hveq : ((planeRotation hP).rotate d₀).vertex = d₀.vertex :=
        ((planeRotation hP).sameCycle_iff _ _).mp (Equiv.Perm.sameCycle_apply_left.mpr .rfl)
      rw [(dartVert_injective_iff _ _).mpr hveq]
      exact planeOuterDart_vert hconn he
    have harg_le : ((planePolygonalDrawing G ν).germ d₀).arg ≤
        ((planePolygonalDrawing G ν).germ d_in).arg :=
      planeOuterDart_arg_le hconn he d_in hd_in_vert
    have hgerm_d0 : (planePolygonalDrawing G ν).germ d₀ =
        ν (c (finRotate p ⟨0, by omega⟩)) - ν (c ⟨0, by omega⟩) := by
      have h1 := planePolygonalDrawing_germ G ν d₀
      have hd0 : d₀ = outerFaceDart hP hconn he 0 := by simp [outerFaceDart, d₀]
      have hrev : dartVert d₀.reverse = c (finRotate p ⟨0, by omega⟩) := by
        dsimp only [c, outerFaceVert]
        rw [hdart_step ⟨0, by omega⟩, ← hd0]
        exact ((dartVert_injective_iff _ _).mpr (faceNext_vertex_eq (planeRotation hP) d₀)).symm
      rw [h1, hrev]; dsimp only [c, outerFaceVert]; rw [← hd0]
    have hgerm_din : (planePolygonalDrawing G ν).germ d_in =
        ν (c ((finRotate p).symm ⟨0, by omega⟩)) - ν (c ⟨0, by omega⟩) := by
      have h1 := planePolygonalDrawing_germ G ν d_in
      rw [h1, hd_in_vert, ← h0_left]
      simp [d_in, c, outerFaceVert]
    rw [hgerm_d0, hgerm_din] at harg_le
    have hne_arg : (ν (c (finRotate p ⟨0, by omega⟩)) - ν (c ⟨0, by omega⟩)).arg ≠
        (ν (c ((finRotate p).symm ⟨0, by omega⟩)) - ν (c ⟨0, by omega⟩)).arg := fun h ↦
      hsim.corner_dir_ne ⟨0, by omega⟩ (congrArg (fun x : ℝ ↦ (x : Real.Angle)) h)
    have harg_lt : (ν (c (finRotate p ⟨0, by omega⟩)) - ν (c ⟨0, by omega⟩)).arg <
        (ν (c ((finRotate p).symm ⟨0, by omega⟩)) - ν (c ⟨0, by omega⟩)).arg :=
      lt_of_le_of_ne harg_le hne_arg
    -- Both vectors point into the closed right half-plane (with `im > 0` if `re = 0`), so their
    -- `.arg ∈ (-π/2, π/2]`, whence `u.arg < v.arg ↔ cross2D u v > 0`!
    have hright : ∀ u : V, u ≠ leftmostVert ν →
        -(Real.pi / 2) < (ν u - ν (leftmostVert ν)).arg ∧
        (ν u - ν (leftmostVert ν)).arg ≤ Real.pi / 2 := by
      intro u hu
      have hlex : lexCoord (ν (leftmostVert ν)) < lexCoord (ν u) :=
        lt_of_le_of_ne (leftmostVert_le ν u) (lexCoord_injective.ne (hD.1.ne hu.symm))
      rcases Prod.Lex.lt_iff.mp hlex with hre | ⟨hre, him⟩
      · simp only [ofLex_lexCoord] at hre
        have hre_pos : 0 < (ν u - ν (leftmostVert ν)).re := sub_pos.mpr hre
        exact ⟨(Complex.neg_pi_div_two_lt_arg_iff.mpr (Or.inl hre_pos)),
          (Complex.arg_lt_pi_div_two_iff.mpr (Or.inl hre_pos)).le⟩
      · simp only [ofLex_lexCoord] at hre him
        have hre0 : (ν u - ν (leftmostVert ν)).re = 0 := sub_eq_zero.mpr hre.symm
        have him_pos : 0 < (ν u - ν (leftmostVert ν)).im := sub_pos.mpr him
        have harg_eq : (ν u - ν (leftmostVert ν)).arg = Real.pi / 2 :=
          Complex.arg_eq_pi_div_two_iff.mpr ⟨hre0, him_pos⟩
        rw [harg_eq]; exact ⟨by linarith [Real.pi_pos], le_rfl⟩
    have hr1 := hright (c (finRotate p ⟨0,
      by omega⟩)) (by rw [← h0_left]; exact hinj.ne (finRotate_ne_self (by omega) _))
    have hr2 := hright (c ((finRotate p).symm ⟨0,
      by omega⟩)) (by rw [← h0_left]; exact hinj.ne (finRotate_symm_ne_self (by omega) _))
    rw [← h0_left] at hr1 hr2
    set a := ν (c (finRotate p ⟨0, by omega⟩)) - ν (c ⟨0, by omega⟩)
    set b := ν (c ((finRotate p).symm ⟨0, by omega⟩)) - ν (c ⟨0, by omega⟩)
    have hdiff : 0 < b.arg - a.arg ∧ b.arg - a.arg < Real.pi :=
      ⟨by linarith, by linarith [hr1.1, hr2.2]⟩
    have ha_ne0 : a ≠ 0 := hsim.edge_vec_ne_zero ⟨0, by omega⟩
    have hb_ne0 : b ≠ 0 := hsim.prev_vec_ne_zero ⟨0, by omega⟩
    have hcross_sin : cross2D a b = ‖a‖ * ‖b‖ * Real.sin (b.arg - a.arg) := by
      have ha_re := Complex.cos_arg ha_ne0
      have ha_im := Complex.sin_arg a
      have hb_re := Complex.cos_arg hb_ne0
      have hb_im := Complex.sin_arg b
      have hna : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr ha_ne0
      have hnb : ‖b‖ ≠ 0 := norm_ne_zero_iff.mpr hb_ne0
      simp only [cross2D_eq_re_im]
      rw [Real.sin_sub, show a.re = ‖a‖ * Real.cos a.arg by field_simp [hna] at ha_re; linarith,
        show a.im = ‖a‖ * Real.sin a.arg by field_simp [hna] at ha_im; linarith,
        show b.re = ‖b‖ * Real.cos b.arg by field_simp [hnb] at hb_re; linarith,
        show b.im = ‖b‖ * Real.sin b.arg by field_simp [hnb] at hb_im; linarith]
      ring
    change 0 < cross2D a b
    rw [hcross_sin]
    exact mul_pos (mul_pos (norm_pos_iff.mpr ha_ne0) (norm_pos_iff.mpr hb_ne0))
      (Real.sin_pos_of_pos_of_lt_pi hdiff.1 hdiff.2)
  refine ⟨hadj, hccw, fun i u hadj_u hu_next hu_prev ↦ ?_⟩
  -- Use `realizes_rotationOfDirections` + `r.rotate d_i = d_prev.reverse`!
  let r := planeRotation hP
  let D := planePolygonalDrawing G ν
  let d_out := outerFaceDart hP hconn he i.1
  let d_in := (outerFaceDart hP hconn he ((finRotate p).symm i).1).reverse
  obtain ⟨e, ⟨he1, he2⟩, _⟩ := exists_unique_dart_of_adj hadj_u
  have hd_out_v : dartVert d_out = c i := rfl
  have hd_out_rv : dartVert d_out.reverse = c (finRotate p i) := by
    dsimp only [c, outerFaceVert, d_out]
    rw [hdart_step i]
    exact ((dartVert_injective_iff _ _).mpr (faceNext_vertex_eq r d_out)).symm
  have hd_in_v : dartVert d_in = c i := by
    dsimp only [d_in]
    rw [← hrot_rel i]
    exact (dartVert_injective_iff _ _).mpr
      (((r.sameCycle_iff _ _).mp (Equiv.Perm.sameCycle_apply_left.mpr .rfl)))
  have hd_in_rv : dartVert d_in.reverse = c ((finRotate p).symm i) := by
    simp [d_in, c, outerFaceVert]
  have hve_out : e.vertex = d_out.vertex := (dartVert_injective_iff e d_out).mp he1
  have hve_in : d_in.vertex = d_out.vertex := (dartVert_injective_iff d_in d_out).mp hd_in_v
  have he_ne_out : e ≠ d_out := fun h ↦ hu_next (he2.symm.trans (h ▸ hd_out_rv))
  have he_ne_in : e ≠ d_in := fun h ↦ hu_prev (he2.symm.trans (h ▸ hd_in_rv))
  have hin_ne_out : d_in ≠ d_out := fun h ↦
    finRotate_ne_symm hp3 i (hinj (hd_out_rv.symm.trans
      ((congrArg (fun x ↦ dartVert x.reverse) h).symm.trans hd_in_rv)))
  -- Prove `e ∈ r.rotationInterval d_in d_out` via `mem_rotationInterval_iff_ranks` with origin
  -- `d_out`!
  have hmem_int : e ∈ r.rotationInterval d_in d_out := by
    rw [r.mem_rotationInterval_iff_ranks d_out d_in e d_out hve_in.symm hve_out.symm rfl
      he_ne_in.symm he_ne_out hin_ne_out]
    right; right
    have hr0 : r.rotationDistance d_out d_out = 0 := by
      have := r.rotationDistance_pow d_out 0; simp
    have hr1 : r.rotationDistance d_out d_in = 1 := by
      dsimp only [d_in]
      rw [← hrot_rel i]
      have hpow1 : r.rotate d_out = (r.rotate ^ 1) d_out := by simp
      rw [hpow1, r.rotationDistance_pow]
      have hper_gt1 : 1 < Function.minimalPeriod r.rotate d_out := by
        have hpos := Function.minimalPeriod_pos_of_mem_periodicPts
          (r.rotate.injective.mem_periodicPts d_out)
        refine lt_of_le_of_ne hpos fun h1 ↦ hin_ne_out ?_
        have hfix : r.rotate d_out = d_out := by
          have hper := Function.isPeriodicPt_minimalPeriod r.rotate d_out
          rw [← h1] at hper
          simpa [Function.IsPeriodicPt, Function.IsFixedPt] using hper
        dsimp only [d_in]; rw [← hrot_rel i, hfix]
      exact Nat.mod_eq_of_lt hper_gt1
    have hre_ne0 : r.rotationDistance d_out e ≠ 0 := fun h ↦
      he_ne_out ((r.rotationDistance_eq_iff_eq d_out e d_out hve_out.symm rfl).mp
        (h.trans hr0.symm))
    have hre_ne1 : r.rotationDistance d_out e ≠ 1 := fun h ↦
      he_ne_in ((r.rotationDistance_eq_iff_eq d_out e d_in hve_out.symm hve_in.symm).mp
        (h.trans hr1.symm))
    omega
  have hreal := planeRotation_realizes hP
  have hsbtw := (hreal.clockwise d_in e d_out (hve_in.trans hve_out.symm) hve_out
    he_ne_in.symm he_ne_out hin_ne_out).mpr hmem_int
  have hg_out : (planePolygonalDrawing G ν).germ d_out = ν (c (finRotate p i)) - ν (c i) := by
    rw [planePolygonalDrawing_germ, hd_out_v, hd_out_rv]
  have hg_e : (planePolygonalDrawing G ν).germ e = ν u - ν (c i) := by
    rw [planePolygonalDrawing_germ, he1, he2]
  have hg_in : (planePolygonalDrawing G ν).germ d_in = ν (c ((finRotate p).symm i)) - ν (c i) := by
    rw [planePolygonalDrawing_germ, hd_in_v, hd_in_rv]
  simpa only [PolygonalDrawing.direction, hg_out, hg_e, hg_in] using hsbtw

/-- **Observation 1** (`obs:inner_degree` of `arXiv:1908.06504`): for a connected plane
straight-line drawing with `TAR > 60°` whose unbounded cell boundary is a simple polygon on
`p > 3` vertices, the sum of inner degrees `∑ i, (G.degree (c i) - 2)` is at most `2p - 7`. -/
theorem obs_inner_degree [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    (hP : IsPlaneStraightLineDrawing G ν) (hconn : G.Connected) (he : G.edgeSet.Nonempty)
    (ht : Real.pi / 3 < totalAngularResolution G ν)
    (hp : 3 < planeUnboundedCellSize G ν)
    (hinj : Injective (fun i : Fin (planeUnboundedCellSize G ν) ↦
      outerFaceVert hP hconn he i.1)) :
    let _ : Fintype V := Fintype.ofFinite V
    let _ : DecidableRel G.Adj := Classical.decRel _
    ∑ i : Fin (planeUnboundedCellSize G ν),
      (G.degree (outerFaceVert hP hconn he i.1) - 2) ≤
      2 * planeUnboundedCellSize G ν - 7 := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : DecidableRel G.Adj := Classical.decRel _
  set p := planeUnboundedCellSize G ν
  let c : Fin p → V := fun i ↦ outerFaceVert hP hconn he i.1
  obtain ⟨hadj, hccw, hint⟩ := outerFace_simple_isCCW_and_interior hP hconn he (by omega) hinj
  have hobs := obs_inner_degree_cycle (isPlaneStraightLineDrawing_iff.mp hP).1 ht hp hadj hccw
  have hdeg_eq : ∀ i : Fin p, G.degree (c i) - 2 = innerDegree G ν c i := by
    intro i
    dsimp only [innerDegree]
    let N : Finset V := G.neighborFinset (c i)
    have hmem1 : c (finRotate p i) ∈ N := (G.mem_neighborFinset _ _).mpr (hadj i)
    have hmem2 : c ((finRotate p).symm i) ∈ N := (G.mem_neighborFinset _ _).mpr (by
      have h := hadj ((finRotate p).symm i); rw [Equiv.apply_symm_apply] at h; exact h.symm)
    have hne12 : c (finRotate p i) ≠ c ((finRotate p).symm i) :=
      hinj.ne (finRotate_ne_symm (by omega) i)
    have hfilt : (Finset.univ.filter fun u : V ↦
        G.Adj (c i) u ∧ u ≠ c (finRotate p i) ∧ u ≠ c ((finRotate p).symm i) ∧
          sbtw ((ν (c (finRotate p i)) - ν (c i)).arg : Real.Angle)
            ((ν u - ν (c i)).arg : Real.Angle)
            ((ν (c ((finRotate p).symm i)) - ν (c i)).arg : Real.Angle)) =
        (N.erase (c (finRotate p i))).erase (c ((finRotate p).symm i)) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, N,
        SimpleGraph.mem_neighborFinset]
      exact ⟨fun ⟨ha, h1, h2, _⟩ ↦ ⟨h2, h1, ha⟩,
        fun ⟨h2, h1, ha⟩ ↦ ⟨ha, h1, h2, hint i u ha h1 h2⟩⟩
    rw [hfilt, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne12.symm, hmem2⟩),
      Finset.card_erase_of_mem hmem1, SimpleGraph.card_neighborFinset_eq_degree]
    omega
  calc ∑ i : Fin p, (G.degree (c i) - 2)
      = ∑ i : Fin p, innerDegree G ν c i := Finset.sum_congr rfl fun i _ ↦ hdeg_eq i
    _ ≤ 2 * p - 7 := hobs

/-- Inducing a plane straight-line drawing on a subset of vertices preserves planarity and cannot
decrease total angular resolution. -/
theorem induce_isPlaneStraightLineDrawing {G : SimpleGraph V} {ν : V → ℂ}
    (hP : IsPlaneStraightLineDrawing G ν) (S : Set V) :
    IsPlaneStraightLineDrawing (G.induce S) (ν ∘ Subtype.val) := by
  rw [isPlaneStraightLineDrawing_iff] at hP ⊢
  refine ⟨⟨hP.1.1.comp Subtype.val_injective, fun {u v} huv w hw ↦ hP.1.2 huv w.1 hw⟩,
    fun {a b c d} hab hcd hne ↦ ?_⟩
  refine hP.2 hab hcd fun heq ↦ hne ?_
  rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [Subtype.ext h1, Subtype.ext h2]
  · rw [Subtype.ext h1, Subtype.ext h2, Sym2.eq_swap]

theorem tar_le_induce {G : SimpleGraph V} {ν : V → ℂ} (S : Set V) :
    totalAngularResolution G ν ≤ totalAngularResolution (G.induce S) (ν ∘ Subtype.val) :=
  totalAngularResolution_comap ν Subtype.val_injective

/-- If the unbounded face of a connected plane drawing on `n ≥ 3` vertices has size `4` and its
vertex walk is NOT injective, then the graph is `P_3` (`n = 3` and `m = 2`). -/
theorem card_eq_three_two_of_outer_four_not_inj [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    (hP : IsPlaneStraightLineDrawing G ν) (hconn : G.Connected) (he : G.edgeSet.Nonempty)
    (hk4 : planeUnboundedCellSize G ν = 4)
    (hnot : ¬ Injective (fun i : Fin 4 ↦ outerFaceVert hP hconn he i.1)) :
    Nat.card V = 3 ∧ G.edgeSet.ncard = 2 := by
  classical
  let r := planeRotation hP
  let d : Fin 4 → Dart (planeListedGraph G) := fun i ↦ outerFaceDart hP hconn he i.1
  let v : Fin 4 → V := fun i ↦ dartVert (d i)
  have hd_step : ∀ i : Fin 4, d (finRotate 4 i) = r.faceNext (d i) := by
    intro i; dsimp only [d]
    rw [val_finRotate (by omega)]
    by_cases hlt : i.1 + 1 < 4
    · rw [Nat.mod_eq_of_lt hlt]; unfold outerFaceDart; rw [pow_succ', Equiv.Perm.mul_apply]
    · have heq : i.1 + 1 = 4 := by have := i.2; omega
      rw [heq, Nat.mod_self]
      have hper := outerFaceDart_pow_period hP hconn he
      rw [hk4] at hper
      unfold outerFaceDart at hper ⊢
      have hpow : (planeRotation hP).faceNext ^ 4 = (planeRotation hP).faceNext ^ (i.1 + 1) :=
        congrArg _ heq.symm
      conv_lhs =>
        rw [pow_zero, Equiv.Perm.coe_one, id_eq, ← hper, hpow, pow_succ', Equiv.Perm.mul_apply]
  have hd_ne_adj : ∀ i : Fin 4, v i ≠ v (finRotate 4 i) := fun i ↦ by
    have h := outerFaceVert_adj hP hconn he i.1
    have hst : outerFaceVert hP hconn he (i.1 + 1) = v (finRotate 4 i) := by
      dsimp only [v]; rw [hd_step i]
      unfold outerFaceVert outerFaceDart; rw [pow_succ', Equiv.Perm.mul_apply]; rfl
    rw [hst] at h; exact h.ne
  -- Since adjacent vertices differ, either `v 0 = v 2` or `v 1 = v 3`.
  have hpair : v 0 = v 2 ∨ v 1 = v 3 := by
    by_contra h; push Not at h
    apply hnot; intro a b hab
    fin_cases a <;> fin_cases b <;> try rfl
    all_goals exfalso
    · exact hd_ne_adj 0 hab
    · exact h.1 hab
    · exact (hd_ne_adj 3 hab.symm)
    · exact hd_ne_adj 0 hab.symm
    · exact hd_ne_adj 1 hab
    · exact h.2 hab
    · exact h.1 hab.symm
    · exact hd_ne_adj 1 hab.symm
    · exact hd_ne_adj 2 hab
    · exact hd_ne_adj 3 hab
    · exact h.2 hab.symm
    · exact hd_ne_adj 2 hab.symm
  -- Helper: given a 4-cycle of darts `a₀, a₁, a₂, a₃` (`faceNext a_i = a_{i+1}`) with
  -- `dartVert a₀ = dartVert a₂` and `a₀ ≠ a₂`, we get `n = 3 ∧ m = 2`.
  have hmain : ∀ a₀ : Dart (planeListedGraph G),
      (r.faceNext ^ 4) a₀ = a₀ →
      dartVert a₀ = dartVert ((r.faceNext ^ 2) a₀) →
      a₀ ≠ (r.faceNext ^ 2) a₀ →
      Nat.card V = 3 ∧ G.edgeSet.ncard = 2 := by
    intro a₀ hper4 h02 ha0_ne_a2
    let a₁ := r.faceNext a₀
    let a₂ := r.faceNext a₁
    let a₃ := r.faceNext a₂
    have ha2_eq : (r.faceNext ^ 2) a₀ = a₂ := by
      simp [a₁, a₂, pow_succ', Equiv.Perm.mul_apply]
    rw [ha2_eq] at h02 ha0_ne_a2
    have ha₄ : r.faceNext a₃ = a₀ := by
      simpa [a₁, a₂, a₃, pow_succ', Equiv.Perm.mul_apply] using hper4
    have hv02 : dartVert a₀ = dartVert a₂ := h02
    have hv1 : dartVert a₁ = dartVert a₀.reverse :=
      (dartVert_injective_iff _ _).mpr (faceNext_vertex_eq r a₀)
    have hv2 : dartVert a₂ = dartVert a₁.reverse :=
      (dartVert_injective_iff _ _).mpr (faceNext_vertex_eq r a₁)
    have hv3 : dartVert a₃ = dartVert a₂.reverse :=
      (dartVert_injective_iff _ _).mpr (faceNext_vertex_eq r a₂)
    have hv0 : dartVert a₀ = dartVert a₃.reverse :=
      (dartVert_injective_iff _ _).mpr (ha₄ ▸ faceNext_vertex_eq r a₃)
    -- `a₁ = a₀.reverse` and `a₃ = a₂.reverse`!
    have ha1_eq : a₁ = a₀.reverse := dart_eq_of_vertices
      ((dartVert_injective_iff _ _).mp hv1)
      ((dartVert_injective_iff _ _).mp
        (by rw [Dart.reverse_reverse]; exact hv2.symm.trans hv02.symm))
    have ha3_eq : a₃ = a₂.reverse := dart_eq_of_vertices
      ((dartVert_injective_iff _ _).mp hv3)
      ((dartVert_injective_iff _ _).mp (by rw [Dart.reverse_reverse]; exact hv0.symm.trans hv02))
    -- `r.rotate` fixes `a₀.reverse` and `a₂.reverse`, and swaps `a₀ ↔ a₂`!
    have hfix1 : r.rotate a₀.reverse = a₀.reverse :=
      (r.rotate.symm_apply_eq.mp ha1_eq).symm
    have hfix3 : r.rotate a₂.reverse = a₂.reverse :=
      (r.rotate.symm_apply_eq.mp ha3_eq).symm
    have hrot_0 : r.rotate.symm a₀ = a₂ := by
      have : r.faceNext a₁ = a₂ := rfl
      change r.rotate.symm a₁.reverse = a₂ at this
      rwa [ha1_eq, Dart.reverse_reverse] at this
    have hrot_2 : r.rotate.symm a₂ = a₀ := by
      have : r.faceNext a₃ = a₀ := ha₄
      change r.rotate.symm a₃.reverse = a₀ at this
      rwa [ha3_eq, Dart.reverse_reverse] at this
    have hrot0 : r.rotate a₂ = a₀ := (r.rotate.symm_apply_eq.mp hrot_0).symm
    have hrot2 : r.rotate a₀ = a₂ := (r.rotate.symm_apply_eq.mp hrot_2).symm
    have hpow_fix : ∀ {u : Dart (planeListedGraph G)}, r.rotate u = u →
        ∀ k : ℤ, (r.rotate ^ k) u = u := by
      intro u hfix k
      induction k using Int.induction_on with
      | zero => simp
      | succ n ih =>
        rw [add_comm (n : ℤ) 1, zpow_add, zpow_one, Equiv.Perm.mul_apply, ih, hfix]
      | pred n ih =>
        rw [show -(n : ℤ) - 1 = (-1 : ℤ) + -(n : ℤ) by ring, zpow_add, zpow_neg_one,
          Equiv.Perm.mul_apply, Equiv.Perm.inv_def, ih]
        exact r.rotate.symm_apply_eq.mpr hfix.symm
    have hpow_swap : ∀ k : ℤ, (r.rotate ^ k) a₀ = a₀ ∨ (r.rotate ^ k) a₀ = a₂ := by
      intro k
      induction k using Int.induction_on with
      | zero => left; simp
      | succ n ih =>
        rw [add_comm (n : ℤ) 1, zpow_add, zpow_one, Equiv.Perm.mul_apply]
        rcases ih with h | h <;> rw [h]
        · exact Or.inr hrot2
        · exact Or.inl hrot0
      | pred n ih =>
        rw [show -(n : ℤ) - 1 = (-1 : ℤ) + -(n : ℤ) by ring, zpow_add, zpow_neg_one,
          Equiv.Perm.mul_apply, Equiv.Perm.inv_def]
        rcases ih with h | h <;> rw [h]
        · exact Or.inr hrot_0
        · exact Or.inl hrot_2
    set u₀ := dartVert a₀
    set u₁ := dartVert a₀.reverse
    set u₃ := dartVert a₂.reverse
    have hnb1 : ∀ y : V, G.Adj u₁ y → y = u₀ := by
      intro y hy
      obtain ⟨w, ⟨hw1, hw2⟩, _⟩ := exists_unique_dart_of_adj hy
      obtain ⟨k, hk⟩ :=
        (r.sameCycle_iff a₀.reverse w).mpr ((dartVert_injective_iff _ _).mp hw1.symm)
      have heq : a₀.reverse = w := (hpow_fix hfix1 k).symm.trans hk
      rw [← hw2, ← heq, Dart.reverse_reverse]
    have hnb3 : ∀ y : V, G.Adj u₃ y → y = u₀ := by
      intro y hy
      obtain ⟨w, ⟨hw1, hw2⟩, _⟩ := exists_unique_dart_of_adj hy
      obtain ⟨k, hk⟩ :=
        (r.sameCycle_iff a₂.reverse w).mpr ((dartVert_injective_iff _ _).mp hw1.symm)
      have heq : a₂.reverse = w := (hpow_fix hfix3 k).symm.trans hk
      rw [← hw2, ← heq, Dart.reverse_reverse, hv02]
    have hnb0 : ∀ y : V, G.Adj u₀ y → y = u₁ ∨ y = u₃ := by
      intro y hy
      obtain ⟨w, ⟨hw1, hw2⟩, _⟩ := exists_unique_dart_of_adj hy
      obtain ⟨k, hk⟩ := (r.sameCycle_iff a₀ w).mpr ((dartVert_injective_iff _ _).mp hw1.symm)
      rcases hpow_swap k with h | h
      · left; rw [← hw2, ← hk, h]
      · right; rw [← hw2, ← hk, h]
    have hwalk : ∀ {x y : V} (_ : G.Walk x y),
        (x = u₀ ∨ x = u₁ ∨ x = u₃) → (y = u₀ ∨ y = u₁ ∨ y = u₃) := by
      intro x y w
      induction w with
      | nil => exact id
      | @cons x y z hxy _ ih =>
        rintro (rfl | rfl | rfl)
        · rcases hnb0 y hxy with rfl | rfl
          · exact ih (Or.inr (Or.inl rfl))
          · exact ih (Or.inr (Or.inr rfl))
        · exact ih (Or.inl (hnb1 y hxy))
        · exact ih (Or.inl (hnb3 y hxy))
    have hall : ∀ x : V, x = u₀ ∨ x = u₁ ∨ x = u₃ := fun x ↦ by
      obtain ⟨w⟩ := hconn u₀ x; exact hwalk w (Or.inl rfl)
    have hne01 : u₀ ≠ u₁ := (dart_adj a₀).ne
    have hne03 : u₀ ≠ u₃ := hv02 ▸ (dart_adj a₂).ne
    have hne13 : u₁ ≠ u₃ := fun h ↦ ha0_ne_a2 (dart_eq_of_vertices
      ((dartVert_injective_iff _ _).mp hv02) ((dartVert_injective_iff _ _).mp h))
    have hcardV : Nat.card V = 3 := by
      have : Fintype V := Fintype.ofFinite V
      rw [Nat.card_eq_fintype_card]
      have huniv : (Finset.univ : Finset V) = {u₀, u₁, u₃} := by
        ext x; simp [hall x]
      rw [Fintype.card, huniv, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_singleton]
      · simp [hne13]
      · simp [hne01, hne03]
    have hedge : G.edgeSet = {s(u₀, u₁), s(u₀, u₃)} := by
      ext e; induction e using Sym2.ind with | _ x y =>
      simp only [SimpleGraph.mem_edgeSet, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · intro hxy
        rcases hall x with rfl | rfl | rfl
        · rcases hnb0 y hxy with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
        · rw [hnb1 y hxy, Sym2.eq_swap]; exact Or.inl rfl
        · rw [hnb3 y hxy, Sym2.eq_swap]; exact Or.inr rfl
      · rintro (h | h)
        · rw [Sym2.eq_iff] at h
          rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact dart_adj a₀
          · exact (dart_adj a₀).symm
        · rw [Sym2.eq_iff] at h
          rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hv02 ▸ dart_adj a₂
          · exact (hv02 ▸ dart_adj a₂).symm
    have hne_e : s(u₀, u₁) ≠ s(u₀, u₃) := by
      intro h; rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨_, h2⟩
      · exact hne13 h2
      · exact hne01 h2.symm
    refine ⟨hcardV, ?_⟩
    rw [hedge, Set.ncard_pair hne_e]
  have hper4_d0 : (r.faceNext ^ 4) (d 0) = d 0 := by
    have h := outerFaceDart_pow_period hP hconn he
    rw [hk4] at h; exact h
  have hne_d0_d2 : d 0 ≠ (r.faceNext ^ 2) (d 0) := by
    intro h
    have hmin : Function.minimalPeriod r.faceNext (d 0) = 4 := by
      have h1 := outerFaceDart_period hP hconn he
      rw [hk4] at h1
      simpa [d, outerFaceDart] using h1
    have h0 : (r.faceNext^[0]) (d 0) = (r.faceNext^[2]) (d 0) := by
      rw [r.faceNext.iterate_eq_pow, r.faceNext.iterate_eq_pow, pow_zero]; exact h
    have hlt := (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod
      (by rw [hmin]; omega) (by rw [hmin]; omega)).mp h0
    omega
  rcases hpair with h02 | h13
  · exact hmain (d 0) hper4_d0 h02 hne_d0_d2
  · have hper4_d1 : (r.faceNext ^ 4) (d 1) = d 1 := by
      change (r.faceNext ^ 4) (r.faceNext (d 0)) = r.faceNext (d 0)
      rw [← Equiv.Perm.mul_apply, ← pow_succ, pow_succ', Equiv.Perm.mul_apply, hper4_d0]
    have hne_d1_d3 : d 1 ≠ (r.faceNext ^ 2) (d 1) := by
      intro h
      apply hne_d0_d2
      apply r.faceNext.injective
      change d 1 = r.faceNext ((r.faceNext ^ 2) (d 0))
      rw [← Equiv.Perm.mul_apply, ← pow_succ', pow_succ, Equiv.Perm.mul_apply]
      exact h
    have h13' : dartVert (d 1) = dartVert ((r.faceNext ^ 2) (d 1)) := by
      have hd3 : (r.faceNext ^ 2) (d 1) = d 3 := by
        change (r.faceNext ^ 2) ((r.faceNext ^ 1) (planeOuterDart hconn he)) =
          (r.faceNext ^ 3) (planeOuterDart hconn he)
        rw [← Equiv.Perm.mul_apply, ← pow_add]
      rw [hd3]; exact h13
    exact hmain (d 1) hper4_d1 h13' hne_d1_d3

/-- Classification of connected plane straight-line drawings with `TAR > 60°` and unbounded cell
size `k = 4`: either `P_3` (`n = 3, m = 2`), or `C_4` (`n = 4, m = 4`), or `C_4` with one inner
pendant vertex (`n = 5, m = 5`, exception `E3`), or `m + 6 ≤ 2n`. -/
theorem lemma_outer_four_cases [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    (hP : IsPlaneStraightLineDrawing G ν) (hconn : G.Connected)
    (hn : 3 ≤ Nat.card V) (ht : Real.pi / 3 < totalAngularResolution G ν)
    (hk4 : planeUnboundedCellSize G ν = 4) :
    (Nat.card V = 3 ∧ G.edgeSet.ncard = 2) ∨
    (Nat.card V = 4 ∧ G.edgeSet.ncard = 4) ∨
    (Nat.card V = 5 ∧ G.edgeSet.ncard = 5 ∧
      ∃ (c : Fin 4 → V) (w : V), Injective c ∧ (∀ i : Fin 4, w ≠ c i) ∧
        (∀ x : V, x = w ∨ ∃ i : Fin 4, x = c i) ∧
        (∀ i : Fin 4, G.Adj (c i) (c (finRotate 4 i))) ∧
        (∃ i₀ : Fin 4, G.Adj w (c i₀) ∧ ∀ j : Fin 4, G.Adj w (c j) → j = i₀)) ∨
    G.edgeSet.ncard + 6 ≤ 2 * Nat.card V := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hD := (isPlaneStraightLineDrawing_iff.mp hP).1
  have he : G.edgeSet.Nonempty := by
    have h1lt : 1 < Fintype.card V := by rw [← Nat.card_eq_fintype_card]; omega
    obtain ⟨u, v, huv⟩ := Fintype.exists_pair_of_one_lt_card h1lt
    obtain ⟨w⟩ := hconn u v
    cases w with
    | nil => exact (huv rfl).elim
    | cons h _ => exact ⟨s(u, _), h⟩
  by_cases hinj : Injective (fun i : Fin 4 ↦ outerFaceVert hP hconn he i.1)
  · have hinj' : Injective (fun i : Fin (planeUnboundedCellSize G ν) ↦
        outerFaceVert hP hconn he i.1) := by
      intro a b h
      have h' := hinj (a₁ := ⟨a.1, by omega⟩) (a₂ := ⟨b.1, by omega⟩) h
      exact Fin.ext (by simpa using congrArg Fin.val h')
    have hobs := obs_inner_degree hP hconn he ht (by omega) hinj'
    let c : Fin 4 → V := fun i ↦ outerFaceVert hP hconn he i.1
    have hc_adj : ∀ i : Fin 4, G.Adj (c i) (c (finRotate 4 i)) := by
      have hadj := (outerFace_simple_isCCW_and_interior hP hconn he (by omega) hinj').1
      intro i
      have h := hadj ⟨i.1, by omega⟩
      have hrot : (finRotate (planeUnboundedCellSize G ν) ⟨i.1, by omega⟩).1 =
          (finRotate 4 i).1 := by
        rw [val_finRotate (by omega), val_finRotate (by omega)]; simp only [hk4]
      simpa only [c, hrot] using h
    have hc_no_chord : ∀ i j : Fin 4, G.Adj (c i) (c j) →
        j = finRotate 4 i ∨ j = (finRotate 4).symm i := by
      intro i j hij
      have hcf := cliqueFree_three_of_pi_div_three_lt_tar hD ht
      have hne_ij : i ≠ j := fun h ↦ hij.ne (congrArg c h)
      have htri : ∀ a b d : Fin 4, G.Adj (c a) (c b) → G.Adj (c b) (c d) → G.Adj (c a) (c d) →
          False := fun a b d hab hbd had ↦ by
        refine hcf {c a, c b, c d} ⟨?_, ?_⟩
        · intro x hx y hy hxy
          simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff] at hx hy
          rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
          all_goals first | exact (hxy rfl).elim | exact hab | exact hab.symm | exact hbd |
            exact hbd.symm | exact had | exact had.symm
        · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [hbd.ne]
          · simp [hab.ne, had.ne]
      fin_cases i <;> fin_cases j <;> first
        | exact (hne_ij rfl).elim
        | exact Or.inl rfl
        | exact Or.inr rfl
        | (exfalso; exact htri _ _ _ (hc_adj 0) (hc_adj 1) hij)
        | (exfalso; exact htri _ _ _ (hc_adj 0) (hc_adj 1) hij.symm)
        | (exfalso; exact htri _ _ _ (hc_adj 1) (hc_adj 2) hij)
        | (exfalso; exact htri _ _ _ (hc_adj 1) (hc_adj 2) hij.symm)
    let S : Finset V := Finset.univ.image c
    have hS_card : S.card = 4 := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    have hsum_obs : ∑ i : Fin 4, (G.degree (c i) - 2) ≤ 1 := by
      have h1 : ∑ i : Fin 4, (G.degree (c i) - 2) =
          ∑ i : Fin (planeUnboundedCellSize G ν),
            (G.degree (outerFaceVert hP hconn he i.1) - 2) :=
        Fintype.sum_equiv (finCongr hk4.symm) _ _ (fun _ ↦ rfl)
      have hobs' : ∑ i : Fin (planeUnboundedCellSize G ν),
          (G.degree (outerFaceVert hP hconn he i.1) - 2) ≤
          2 * planeUnboundedCellSize G ν - 7 := by
        refine le_trans (le_of_eq ?_) hobs
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        congr 1
        simp only [SimpleGraph.degree]
        congr 1; ext x; simp
      rw [h1]; omega
    -- Count crossing pairs `E_cross = {(i, y) | y ∉ S ∧ G.Adj (c i) y}`.
    let E_cross : Finset (Fin 4 × V) :=
      Finset.univ.filter fun p ↦ p.2 ∉ S ∧ G.Adj (c p.1) p.2
    have hE_card : E_cross.card = ∑ i : Fin 4, (G.degree (c i) - 2) := by
      have hfiber : E_cross.card = ∑ i : Fin 4, (Finset.univ.filter fun y : V ↦
          y ∉ S ∧ G.Adj (c i) y).card := by
        rw [← Finset.card_sigma]
        refine Finset.card_bij (fun p _ ↦ ⟨p.1, p.2⟩) ?_ ?_ ?_
        · intro p hp; simp only [E_cross, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          simp [hp]
        · intro a _ b _ h
          obtain ⟨h1, h2⟩ := Sigma.ext_iff.mp h
          exact Prod.ext h1 (eq_of_heq h2)
        · intro ⟨i, y⟩ hy; simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter,
            true_and] at hy
          exact ⟨(i, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩, rfl⟩
      rw [hfiber]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hset : (Finset.univ.filter fun y : V ↦ y ∉ S ∧ G.Adj (c i) y) =
          ((G.neighborFinset (c i)).erase (c (finRotate 4 i))).erase (c ((finRotate 4).symm i))
            := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
          SimpleGraph.mem_neighborFinset, S, Finset.mem_image]
        constructor
        · rintro ⟨hnot, hadj⟩
          exact ⟨fun h ↦ hnot ⟨_, h.symm⟩, fun h ↦ hnot ⟨_, h.symm⟩, hadj⟩
        · rintro ⟨h2, h1, hadj⟩
          refine ⟨?_, hadj⟩
          rintro ⟨j, rfl⟩
          rcases hc_no_chord i j hadj with rfl | rfl
          · exact h1 rfl
          · exact h2 rfl
      have hm1 : c (finRotate 4 i) ∈ G.neighborFinset (c i) :=
        (G.mem_neighborFinset _ _).mpr (hc_adj i)
      have hm2 : c ((finRotate 4).symm i) ∈ G.neighborFinset (c i) :=
        (G.mem_neighborFinset _ _).mpr (by
          have h := hc_adj ((finRotate 4).symm i); rw [Equiv.apply_symm_apply] at h; exact h.symm)
      have hne12 : c (finRotate 4 i) ≠ c ((finRotate 4).symm i) :=
        hinj.ne (finRotate_ne_symm (by omega) i)
      rw [hset, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne12.symm, hm2⟩),
        Finset.card_erase_of_mem hm1, SimpleGraph.card_neighborFinset_eq_degree]
      omega
    have hE_le1 : E_cross.card ≤ 1 := hE_card ▸ hsum_obs
    -- Cycle edges inside `S` form a 4-element subset of `G.edgeSet`.
    let E_cyc : Finset (Sym2 V) := Finset.univ.image fun i : Fin 4 ↦ s(c i, c (finRotate 4 i))
    have hE_cyc_card : E_cyc.card = 4 := by
      rw [Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
      intro a b hab
      rcases Sym2.eq_iff.mp hab with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact hinj h1
      · exfalso
        have ha : a = finRotate 4 b := hinj h1
        have hb : finRotate 4 a = b := hinj h2
        have hsym : (finRotate 4).symm a = b := by rw [ha, Equiv.symm_apply_apply]
        exact finRotate_ne_symm (by omega) a (hb.trans hsym.symm)
    have hE_cyc_sub : ∀ e ∈ E_cyc, e ∈ G.edgeSet := by
      intro e he'
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he'
      exact hc_adj i
    -- Split on `E_cross.card = 0` (`C_4`) vs `E_cross.card = 1`.
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hE_le1 with hE0 | hE1
    · -- `E_cross = ∅`: `V = S`, so `G` is `C_4` (`n = 4, m = 4`).
      have hallS : ∀ x : V, x ∈ S := by
        intro x
        obtain ⟨w⟩ := hconn (c 0) x
        have hstay : ∀ {a b : V} (_ : G.Walk a b), a ∈ S → b ∈ S := by
          intro a b w
          induction w with
          | nil => exact id
          | @cons a b d hab _ ih =>
            intro haS
            refine ih ?_
            by_contra hbS
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp haS
            have hmem : (i, b) ∈ E_cross :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbS, hab⟩
            have hpos := Finset.card_pos.mpr ⟨(i, b), hmem⟩
            omega
        exact hstay w (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩)
      have hn4 : Nat.card V = 4 := by
        rw [Nat.card_eq_fintype_card, Fintype.card, ← hS_card]
        congr 1; ext x; simp [hallS x]
      have hm4 : G.edgeSet.ncard = 4 := by
        have heq : G.edgeSet = (E_cyc : Set (Sym2 V)) := by
          ext e; induction e using Sym2.ind with | _ x y =>
          simp only [SimpleGraph.mem_edgeSet, Finset.mem_coe, E_cyc, Finset.mem_image,
            Finset.mem_univ, true_and]
          constructor
          · intro hxy
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hallS x)
            obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (hallS y)
            rcases hc_no_chord i j hxy with rfl | rfl
            · exact ⟨i, rfl⟩
            · exact ⟨(finRotate 4).symm i, by rw [Equiv.apply_symm_apply, Sym2.eq_swap]⟩
          · rintro ⟨i, hi⟩
            have := hE_cyc_sub s(c i, c (finRotate 4 i))
              (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
            rwa [hi] at this
        rw [heq, Set.ncard_coe_finset, hE_cyc_card]
      exact Or.inr (Or.inl ⟨hn4, hm4⟩)
    · -- `E_cross.card = 1`: unique crossing edge `s(c i₀, t₀)` (`t₀ ∉ S`).
      obtain ⟨⟨i₀, t₀⟩, hE_eq⟩ := Finset.card_eq_one.mp hE1
      have hmem0 : (i₀, t₀) ∈ E_cross := hE_eq.symm ▸ Finset.mem_singleton_self _
      have ⟨ht₀_notS, hadj_0⟩ := (Finset.mem_filter.mp hmem0).2
      have huniq : ∀ (i : Fin 4) (y : V), y ∉ S → G.Adj (c i) y → i = i₀ ∧ y = t₀ := by
        intro i y hy hadj
        have hm : (i, y) ∈ E_cross := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy, hadj⟩
        rw [hE_eq, Finset.mem_singleton] at hm
        exact Prod.mk.inj hm
      -- Define the induced subgraph `G'` on `V' = {x : V // x ∉ S}`.
      let V' := {x : V // x ∉ S}
      let G' : SimpleGraph V' := G.induce {x : V | x ∉ S}
      let ν' : V' → ℂ := ν ∘ Subtype.val
      have hP' : IsPlaneStraightLineDrawing G' ν' := induce_isPlaneStraightLineDrawing hP _
      have ht' : Real.pi / 3 < totalAngularResolution G' ν' :=
        lt_of_lt_of_le ht (tar_le_induce _)
      have hconn' : G'.Connected := by
        have : Nonempty V' := ⟨⟨t₀, ht₀_notS⟩⟩
        refine SimpleGraph.Connected.mk fun x y ↦ ?_
        have hreach_t0 : ∀ z : V', G'.Reachable z ⟨t₀, ht₀_notS⟩ := by
          intro z
          obtain ⟨w⟩ := hconn z.1 t₀
          have hwalk_in : ∀ {a b : V} (_ : G.Walk a b) (ha : a ∉ S), b = t₀ →
              G'.Reachable ⟨a, ha⟩ ⟨t₀, ht₀_notS⟩ := by
            intro a b w ha hbt
            induction w with
            | nil => subst hbt; exact SimpleGraph.Reachable.refl _
            | @cons a b d hab _ ih =>
              by_cases hb : b ∈ S
              · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hb
                obtain ⟨_, rfl⟩ := huniq i a ha hab.symm
                exact SimpleGraph.Reachable.refl _
              · exact SimpleGraph.Reachable.trans (SimpleGraph.Adj.reachable (show G'.Adj ⟨a,
                ha⟩ ⟨b, hb⟩ from hab))
                  (ih hb hbt)
          exact hwalk_in w z.2 rfl
        exact (hreach_t0 x).trans (hreach_t0 y).symm
      have hn_split : Nat.card V' + 4 = Nat.card V := by
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
        have h1 : Fintype.card V' = (Finset.univ \ S).card := by
          rw [Fintype.card_subtype]
          congr 1; ext x; simp
        rw [h1, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hS_card]
        have hle : 4 ≤ Fintype.card V := hS_card ▸ Finset.card_le_univ S
        omega
      have hm_split : G'.edgeSet.ncard + 5 = G.edgeSet.ncard := by
        -- Partition `G.edgeFinset` into `E_cyc` (4) + `{s(c i₀, t₀)}` (1) + `G'.edgeFinset.map
        -- Subtype.val` (`m'`).
        let mapE : Sym2 V' ↪ Sym2 V :=
          ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩
        let E_in : Finset (Sym2 V) := G'.edgeFinset.map mapE
        have hdisj1 : Disjoint E_cyc {s(c i₀, t₀)} := by
          rw [Finset.disjoint_singleton_right]
          intro hm; obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm
          rcases Sym2.eq_iff.mp hi with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact ht₀_notS (h2 ▸ Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)
          · exact ht₀_notS (h1 ▸ Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)
        have hdisj2 : Disjoint (insert s(c i₀, t₀) E_cyc) E_in := by
          rw [Finset.disjoint_left]
          intro e he1 he2
          obtain ⟨e', he', rfl⟩ := Finset.mem_map.mp he2
          induction e' using Sym2.ind with | _ a b =>
          change s(a.1, b.1) ∈ insert s(c i₀, t₀) E_cyc at he1
          simp only [Finset.mem_insert, E_cyc, Finset.mem_image, Finset.mem_univ, true_and] at he1
          rcases he1 with h | ⟨i, h⟩
          · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact a.2 (by rw [h1]; exact Finset.mem_image.mpr ⟨i₀, Finset.mem_univ _, rfl⟩)
            · exact b.2 (by rw [h2]; exact Finset.mem_image.mpr ⟨i₀, Finset.mem_univ _, rfl⟩)
          · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact a.2 (by rw [← h1]; exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
            · exact b.2 (by rw [← h1]; exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
        have hpart : G.edgeFinset = insert s(c i₀, t₀) E_cyc ∪ E_in := by
          ext e; induction e using Sym2.ind with | _ x y =>
          simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_union,
            Finset.mem_insert, E_cyc, Finset.mem_image, Finset.mem_univ, true_and, E_in,
            Finset.mem_map, mapE, Function.Embedding.coeFn_mk]
          constructor
          · intro hxy
            by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
            · left; right
              obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
              obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
              rcases hc_no_chord i j hxy with rfl | rfl
              · exact ⟨i, rfl⟩
              · exact ⟨(finRotate 4).symm i, by rw [Equiv.apply_symm_apply, Sym2.eq_swap]⟩
            · left; left
              obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
              obtain ⟨rfl, rfl⟩ := huniq i y hy hxy
              rfl
            · left; left
              obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
              obtain ⟨rfl, rfl⟩ := huniq j x hx hxy.symm
              exact Sym2.eq_swap
            · right
              exact ⟨s(⟨x, hx⟩, ⟨y, hy⟩), hxy, rfl⟩
          · rintro ((h | ⟨i, h⟩) | ⟨e', he', heq⟩)
            · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hadj_0
              · exact hadj_0.symm
            · have := hE_cyc_sub s(c i, c (finRotate 4 i))
                (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
              rwa [h] at this
            · induction e' using Sym2.ind with | _ a b =>
              change s(a.1, b.1) = s(x, y) at heq
              rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact he'
              · exact he'.symm
        have h1 : G.edgeSet = (G.edgeFinset : Set (Sym2 V)) := by simp
        have h2 : G'.edgeSet = (G'.edgeFinset : Set (Sym2 V')) := by simp
        rw [h1, h2, Set.ncard_coe_finset, Set.ncard_coe_finset, hpart,
          Finset.card_union_of_disjoint hdisj2,
          Finset.card_insert_of_notMem (Finset.disjoint_singleton_right.mp hdisj1),
          hE_cyc_card, Finset.card_map]
        omega
      have hn'_pos : 1 ≤ Nat.card V' := Nat.card_pos_iff.mpr ⟨⟨⟨t₀, ht₀_notS⟩⟩, inferInstance⟩
      by_cases hn'1 : Nat.card V' = 1
      · -- `n' = 1`: `G` is `C_4` + 1 inner pendant vertex (`E3`, `n = 5, m = 5`)!
        have hm'0 : G'.edgeSet.ncard = 0 := by
          have hsub : Subsingleton V' := (Nat.card_eq_one_iff_exists.mp hn'1).elim fun x hx ↦
            ⟨fun a b ↦ (hx a).trans (hx b).symm⟩
          have hempty : G'.edgeSet = ∅ := by
            ext e; induction e using Sym2.ind with | _ a b =>
            simp only [SimpleGraph.mem_edgeSet, Set.mem_empty_iff_false, iff_false]
            intro hab; exact hab.ne (Subsingleton.elim a b)
          rw [hempty, Set.ncard_empty]
        refine Or.inr (Or.inr (Or.inl ⟨by omega, by omega, c, t₀, hinj,
          fun i h ↦ ht₀_notS (h ▸ Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩),
          fun x ↦ ?_, hc_adj, i₀, hadj_0.symm, fun j hj ↦ (huniq j t₀ ht₀_notS hj.symm).1⟩))
        by_cases hx : x ∈ S
        · right; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact ⟨i, rfl⟩
        · left
          have hsub : Subsingleton V' := (Nat.card_eq_one_iff_exists.mp hn'1).elim fun a ha ↦
            ⟨fun p q ↦ (ha p).trans (ha q).symm⟩
          exact congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : V') ⟨t₀, ht₀_notS⟩)
      · by_cases hn'2 : Nat.card V' = 2
        · -- `n' = 2`: `m' ≤ 1`, so `n = 6, m ≤ 6`, giving `m + 6 ≤ 2n`!
          have hm'1 : G'.edgeSet.ncard ≤ 1 := by
            have hle := SimpleGraph.card_edgeFinset_le_card_choose_two (G := G')
            rw [Nat.card_eq_fintype_card] at hn'2
            rw [hn'2] at hle
            have : G'.edgeSet.ncard = G'.edgeFinset.card := by
              rw [← Set.ncard_coe_finset]; simp
            rw [this]; exact hle
          exact Or.inr (Or.inr (Or.inr (by omega)))
        · -- `n' ≥ 3`: apply `cor_two_n_sub_four` to `G'`!
          have hbound := cor_two_n_sub_four (isPlaneStraightLineDrawing_iff.mp hP').1 hconn'
            (by omega) ht'
          exact Or.inr (Or.inr (Or.inr (by omega)))
  · exact Or.inl (card_eq_three_two_of_outer_four_not_inj hP hconn he hk4 hinj)

/-- **Lemma 2** (`lemma:2n-5` of `arXiv:1908.06504`): every connected plane straight-line drawing
on `n ≥ 3` vertices with `TAR > 60°` that is neither a `3`-vertex path (`n = 3, m = 2`) nor a
`4`-cycle (`n = 4, m = 4`) satisfies `m ≤ 2n - 5`. -/
theorem lemma_two_n_sub_five [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    (hP : IsPlaneStraightLineDrawing G ν) (hconn : G.Connected)
    (hn : 3 ≤ Nat.card V) (ht : Real.pi / 3 < totalAngularResolution G ν)
    (hnotP3 : ¬ (Nat.card V = 3 ∧ G.edgeSet.ncard = 2))
    (hnotC4 : ¬ (Nat.card V = 4 ∧ G.edgeSet.ncard = 4)) :
    G.edgeSet.ncard + 5 ≤ 2 * Nat.card V := by
  have hk_ge4 : 4 ≤ planeUnboundedCellSize G ν := by
    have hD := (isPlaneStraightLineDrawing_iff.mp hP).1
    have h := four_le_unboundedCellSize hD hconn hn ht
    rwa [unboundedCellSize_eq_planeUnboundedCellSize hP] at h
  by_cases hk5 : 5 ≤ planeUnboundedCellSize G ν
  · have h1 := lemma_main_plane hP hconn ht
    omega
  · have hk4 : planeUnboundedCellSize G ν = 4 := by omega
    rcases lemma_outer_four_cases hP hconn hn ht hk4 with h | h | ⟨hn5, hm5, _⟩ | h
    · exact (hnotP3 h).elim
    · exact (hnotC4 h).elim
    · omega
    · omega

end ObservationOneAndLemmaTwo

end Papers.arxiv_1908_06504
