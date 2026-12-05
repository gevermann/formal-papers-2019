module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dan Burghelea, "Comparison between
   \"Parametrized homology via zigzag persistence\" and \"Refined homology in the presence of a
   real-valued continuous function\"", arXiv:1904.02626 (v2), https://arxiv.org/abs/1904.02626.
   Original paper copyright (c) 2019 Dan Burghelea, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5, see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author or
   licensors is implied. See README.md.
-/

public import PaperLib.RepresentationTheory.Quiver.OrientedPath
public import TauCeti.CategoryTheory.Preadditive.Indecomposable
public import TauCeti.RepresentationTheory.Quiver.Representation.FiniteDimensional

import Mathlib.LinearAlgebra.Dimension.LinearMap
import TauCeti.RepresentationTheory.Quiver.Representation.KrullSchmidt

/-!
# Zigzag Interval Bases, Canonical Barcodes, and Segment Readouts

This module constructs explicit compatible interval bases (`ZigzagIntervalBasis`), canonical
Krull–Schmidt barcode multisets (`zigzagBarcode`), and unidirectional forward/backward segment
rank and kernel readout formulas on representations of `TauCeti.OrientedPathQuiver`
(`arXiv:1904.02626v2`, Subsections 2.1–2.2).

## Main declarations

* `mkZigzagPrefunctor`, `mkZigzagRep`, `mkZigzagRep_def`, `mkZigzagRep_obj`,
  `mkZigzagRep_map_fwd`, `mkZigzagRep_map_bwd`: constructors for representations of
  `TauCeti.OrientedPathQuiver L dir` over `k` from vertex modules and single-step linear maps.
* `ZigzagIntervalBasis`, `exists_zigzagIntervalBasis`, `zigzagBarcode`,
  `ZigzagIntervalBasis.toMultiset_eq_zigzagBarcode`: explicit interval bases and canonical
  Krull–Schmidt barcode multisets built on `TauCeti.OrientedPathQuiver.intervalRep`.
* `zigzagFwdComp`, `zigzagBwdComp`, and the `ZigzagIntervalBasis` dimension-readout lemmas
  (`finrank_obj`, `finrank_range_fwdComp`, `finrank_ker_fwdComp`, `finrank_range_bwdComp`,
  `finrank_ker_bwdComp`, `finrank_range_fwd_inf_range_bwd`).

## Source correspondence

* `arXiv:1904.02626v2`, Subsections 2.1–2.2 (`main.tex` lines
  182–193, 271–348): zigzag persistence interval barcodes and homological dimension readouts.
-/

public noncomputable section

namespace Papers.arxiv_1904_02626

open CategoryTheory CategoryTheory.Limits TauCeti
open scoped BigOperators

universe u

/-! ### 1. Constructors and natural transformations on `OrientedPathQuiver` -/

section MkZigzagRep

variable (k : Type u) [Ring k] {L : ℕ} (dir : Fin L → Bool)
  (obj : Fin (L + 1) → ModuleCat.{u} k)
  (fwd : ∀ i : Fin L, dir i = true → (obj i.castSucc →ₗ[k] obj i.succ))
  (bwd : ∀ i : Fin L, dir i = false → (obj i.succ →ₗ[k] obj i.castSucc))

/-- Underlying prefunctor from `OrientedPathQuiver L dir` into `ModuleCat.{u} k` specified by
vertex modules and single-step forward/backward linear maps. -/
@[expose]
def mkZigzagPrefunctor : OrientedPathQuiver L dir ⥤q ModuleCat.{u} k where
  obj v := obj v.val
  map
    | OrientedPathQuiver.Arrow.forward i h => ModuleCat.ofHom (fwd i h)
    | OrientedPathQuiver.Arrow.backward i h => ModuleCat.ofHom (bwd i h)

/-- Constructs a representation of `OrientedPathQuiver L dir` over `k` from `L + 1` vertex modules
and single-step forward and backward `k`-linear maps via `CategoryTheory.Paths.lift`. -/
@[expose]
def mkZigzagRep : QuiverRep.{u, 0, 0, u} k (OrientedPathQuiver L dir) :=
  Paths.lift (mkZigzagPrefunctor k dir obj fwd bwd)

/-- Unfolding identity for `mkZigzagRep`. -/
theorem mkZigzagRep_def :
    mkZigzagRep k dir obj fwd bwd = Paths.lift (mkZigzagPrefunctor k dir obj fwd bwd) :=
  (rfl)

/-- Evaluates `mkZigzagRep` on vertex `v`. -/
theorem mkZigzagRep_obj (v : Fin (L + 1)) :
    (mkZigzagRep k dir obj fwd bwd).obj ((Paths.of (OrientedPathQuiver L dir)).obj ⟨v⟩) = obj v :=
  (rfl)

/-- Evaluates `mkZigzagRep` on a single-step forward arrow `OrientedPathQuiver.forwardArrow i h`. -/
theorem mkZigzagRep_map_fwd (i : Fin L) (h : dir i = true) :
    (mkZigzagRep k dir obj fwd bwd).map
        ((Paths.of (OrientedPathQuiver L dir)).map (OrientedPathQuiver.forwardArrow i h)) =
      ModuleCat.ofHom (fwd i h) :=
  (Paths.lift_toPath (mkZigzagPrefunctor k dir obj fwd bwd)
    (OrientedPathQuiver.forwardArrow i h)).trans rfl

/-- Evaluates `mkZigzagRep` on a single-step backward arrow
`OrientedPathQuiver.backwardArrow i h`. -/
theorem mkZigzagRep_map_bwd (i : Fin L) (h : dir i = false) :
    (mkZigzagRep k dir obj fwd bwd).map
        ((Paths.of (OrientedPathQuiver L dir)).map (OrientedPathQuiver.backwardArrow i h)) =
      ModuleCat.ofHom (bwd i h) :=
  (Paths.lift_toPath (mkZigzagPrefunctor k dir obj fwd bwd)
    (OrientedPathQuiver.backwardArrow i h)).trans rfl

end MkZigzagRep

private def zigzagNatTrans {k : Type u} [Ring k] {L : ℕ} {dir : Fin L → Bool}
    {N M : QuiverRep.{u, 0, 0, u} k (OrientedPathQuiver L dir)}
    (appFin : ∀ v : Fin (L + 1),
      N.obj ((Paths.of (OrientedPathQuiver L dir)).obj ⟨v⟩) →ₗ[k]
        M.obj ((Paths.of (OrientedPathQuiver L dir)).obj ⟨v⟩))
    (hfwd : ∀ (i : Fin L) (h : dir i = true)
      (x : N.obj ((Paths.of (OrientedPathQuiver L dir)).obj ⟨i.castSucc⟩)),
        appFin i.succ
            ((N.map ((Paths.of (OrientedPathQuiver L dir)).map
              (OrientedPathQuiver.forwardArrow i h))).hom x) =
          (M.map ((Paths.of (OrientedPathQuiver L dir)).map
            (OrientedPathQuiver.forwardArrow i h))).hom (appFin i.castSucc x))
    (hbwd : ∀ (i : Fin L) (h : dir i = false)
      (x : N.obj ((Paths.of (OrientedPathQuiver L dir)).obj ⟨i.succ⟩)),
        appFin i.castSucc
            ((N.map ((Paths.of (OrientedPathQuiver L dir)).map
              (OrientedPathQuiver.backwardArrow i h))).hom x) =
          (M.map ((Paths.of (OrientedPathQuiver L dir)).map
            (OrientedPathQuiver.backwardArrow i h))).hom (appFin i.succ x)) :
    N ⟶ M where
  app X := ModuleCat.ofHom (appFin (X : OrientedPathQuiver L dir).val)
  naturality := by
    intro X Y p
    let pt (u : OrientedPathQuiver L dir) : Paths (OrientedPathQuiver L dir) :=
      (Paths.of (OrientedPathQuiver L dir)).obj u
    have hnat : ∀ {u v : OrientedPathQuiver L dir} (q : Quiver.Path u v),
        (N.map (show pt u ⟶ pt v from q) ≫ ModuleCat.ofHom (appFin v.val)) =
          ModuleCat.ofHom (appFin u.val) ≫ M.map (show pt u ⟶ pt v from q) := by
      intro u v q
      induction q with
      | nil =>
        let idN := N.map_id (pt u)
        let idM := M.map_id (pt u)
        exact ((congrArg (· ≫ ModuleCat.ofHom (appFin u.val)) idN).trans
          (Category.id_comp _)).trans
          ((congrArg (ModuleCat.ofHom (appFin u.val) ≫ ·) idM).trans
            (Category.comp_id _)).symm
      | @cons b c q e ih =>
        let pe : pt b ⟶ pt c := (Paths.of (OrientedPathQuiver L dir)).map e
        let pq : pt u ⟶ pt b := q
        have hN : N.map (show pt u ⟶ pt c from q.cons e) = N.map pq ≫ N.map pe := N.map_comp pq pe
        have hM : M.map (show pt u ⟶ pt c from q.cons e) = M.map pq ≫ M.map pe := M.map_comp pq pe
        have he : N.map pe ≫ ModuleCat.ofHom (appFin c.val) =
            ModuleCat.ofHom (appFin b.val) ≫ M.map pe := by
          cases e with
          | forward i h => exact ModuleCat.hom_ext (LinearMap.ext (hfwd i h))
          | backward i h => exact ModuleCat.hom_ext (LinearMap.ext (hbwd i h))
        calc N.map (show pt u ⟶ pt c from q.cons e) ≫ ModuleCat.ofHom (appFin c.val)
            = (N.map pq ≫ N.map pe) ≫ ModuleCat.ofHom (appFin c.val) :=
              congrArg (· ≫ ModuleCat.ofHom (appFin c.val)) hN
          _ = N.map pq ≫ (N.map pe ≫ ModuleCat.ofHom (appFin c.val)) := Category.assoc _ _ _
          _ = N.map pq ≫ (ModuleCat.ofHom (appFin b.val) ≫ M.map pe) := congrArg (N.map pq ≫ ·) he
          _ = (N.map pq ≫ ModuleCat.ofHom (appFin b.val)) ≫ M.map pe :=
              (Category.assoc _ _ _).symm
          _ = (ModuleCat.ofHom (appFin u.val) ≫ M.map pq) ≫ M.map pe := congrArg (· ≫ M.map pe) ih
          _ = ModuleCat.ofHom (appFin u.val) ≫ (M.map pq ≫ M.map pe) := Category.assoc _ _ _
          _ = ModuleCat.ofHom (appFin u.val) ≫ M.map (show pt u ⟶ pt c from q.cons e) :=
              congrArg (ModuleCat.ofHom (appFin u.val) ≫ ·) hM.symm
    exact hnat p

private lemma intervalRep_map_fwd_gen {k : Type u} [CommRing k] {L : ℕ} {dir : Fin L → Bool}
    (p q : Fin (L + 1)) (i : Fin L) (h : dir i = true) :
    ((OrientedPathQuiver.intervalRep k dir ⟨p⟩ ⟨q⟩).map
        ((Paths.of (OrientedPathQuiver L dir)).map (OrientedPathQuiver.forwardArrow i h))).hom
        (OrientedPathQuiver.intervalRepGenerator k dir ⟨p⟩ ⟨q⟩ ⟨i.castSucc⟩) =
      if p ≤ i.castSucc ∧ i.succ ≤ q then
        OrientedPathQuiver.intervalRepGenerator k dir ⟨p⟩ ⟨q⟩ ⟨i.succ⟩
      else 0 := by
  refine (OrientedPathQuiver.intervalRep_map_toPath_generator k dir ⟨p⟩ ⟨q⟩
    (OrientedPathQuiver.forwardArrow i h)).trans ?_
  have hi_lt : i.castSucc < i.succ := Fin.castSucc_lt_succ
  have hiff : ((p ≤ i.castSucc ∧ i.castSucc ≤ q) ∧ p ≤ i.succ ∧ i.succ ≤ q) ↔
      (p ≤ i.castSucc ∧ i.succ ≤ q) :=
    ⟨fun ⟨⟨h1, _⟩, _, h4⟩ ↦ ⟨h1, h4⟩,
      fun ⟨h1, h4⟩ ↦ ⟨⟨h1, le_of_lt (lt_of_lt_of_le hi_lt h4)⟩, le_trans h1 hi_lt.le, h4⟩⟩
  simp only [OrientedPathQuiver.le_iff, hiff]; split_ifs <;> rfl

private lemma intervalRep_map_bwd_gen {k : Type u} [CommRing k] {L : ℕ} {dir : Fin L → Bool}
    (p q : Fin (L + 1)) (i : Fin L) (h : dir i = false) :
    ((OrientedPathQuiver.intervalRep k dir ⟨p⟩ ⟨q⟩).map
        ((Paths.of (OrientedPathQuiver L dir)).map (OrientedPathQuiver.backwardArrow i h))).hom
        (OrientedPathQuiver.intervalRepGenerator k dir ⟨p⟩ ⟨q⟩ ⟨i.succ⟩) =
      if p ≤ i.castSucc ∧ i.succ ≤ q then
        OrientedPathQuiver.intervalRepGenerator k dir ⟨p⟩ ⟨q⟩ ⟨i.castSucc⟩
      else 0 := by
  refine (OrientedPathQuiver.intervalRep_map_toPath_generator k dir ⟨p⟩ ⟨q⟩
    (OrientedPathQuiver.backwardArrow i h)).trans ?_
  have hi_lt : i.castSucc < i.succ := Fin.castSucc_lt_succ
  have hiff : ((p ≤ i.succ ∧ i.succ ≤ q) ∧ p ≤ i.castSucc ∧ i.castSucc ≤ q) ↔
      (p ≤ i.castSucc ∧ i.succ ≤ q) :=
    ⟨fun ⟨⟨_, h2⟩, h3, _⟩ ↦ ⟨h3, h2⟩,
      fun ⟨h3, h2⟩ ↦ ⟨⟨le_trans h3 hi_lt.le, h2⟩, h3, le_of_lt (lt_of_lt_of_le hi_lt h2)⟩⟩
  simp only [OrientedPathQuiver.le_iff, hiff]; split_ifs <;> rfl

/-! ### 2. Explicit interval bases and canonical Krull–Schmidt barcodes -/

/-- Explicit compatible family of interval generators decomposing a representation `M` of
`OrientedPathQuiver L dir` into interval summands `[leftEnd b, rightEnd b]`. -/
structure ZigzagIntervalBasis {k : Type u} [Field k] {L : ℕ} {dir : Fin L → Bool}
    (M : QuiverRep.{u, 0, 0, u} k (OrientedPathQuiver L dir)) where
  /-- Number of interval bars in the basis. -/
  numBars : ℕ
  /-- Left endpoint of each bar in `Fin (L + 1)`. -/
  leftEnd : Fin numBars → Fin (L + 1)
  /-- Right endpoint of each bar in `Fin (L + 1)`. -/
  rightEnd : Fin numBars → Fin (L + 1)
  /-- Every bar is a nonempty closed interval `leftEnd b ≤ rightEnd b`. -/
  end_le : ∀ b, leftEnd b ≤ rightEnd b
  /-- Generator vector of each bar in the vertex space of `M` at `v`. -/
  gen : Fin numBars → ∀ v : Fin (L + 1), M.obj ((Paths.of (OrientedPathQuiver L dir)).obj ⟨v⟩)
  /-- Each generator vanishes outside `[leftEnd b, rightEnd b]`. -/
  gen_eq_zero : ∀ b v, ¬ (leftEnd b ≤ v ∧ v ≤ rightEnd b) → gen b v = 0
  /-- Forward arrows carry `gen b i.castSucc` to `gen b i.succ` inside `[leftEnd b, rightEnd b]`. -/
  map_fwd_gen : ∀ (i : Fin L) (h : dir i = true) (b : Fin numBars),
    leftEnd b ≤ i.castSucc → i.succ ≤ rightEnd b →
      (M.map ((Paths.of (OrientedPathQuiver L dir)).map (OrientedPathQuiver.forwardArrow i h))).hom
        (gen b i.castSucc) = gen b i.succ
  /-- Forward arrows annihilate `gen b i.castSucc` at the right endpoint `rightEnd b`. -/
  map_fwd_gen_eq_zero : ∀ (i : Fin L) (h : dir i = true) (b : Fin numBars),
    rightEnd b = i.castSucc →
      (M.map ((Paths.of (OrientedPathQuiver L dir)).map (OrientedPathQuiver.forwardArrow i h))).hom
        (gen b i.castSucc) = 0
  /-- Backward arrows carry `gen b i.succ` to `gen b i.castSucc` inside
  `[leftEnd b, rightEnd b]`. -/
  map_bwd_gen : ∀ (i : Fin L) (h : dir i = false) (b : Fin numBars),
    leftEnd b ≤ i.castSucc → i.succ ≤ rightEnd b →
      (M.map ((Paths.of (OrientedPathQuiver L dir)).map
        (OrientedPathQuiver.backwardArrow i h))).hom (gen b i.succ) = gen b i.castSucc
  /-- Backward arrows annihilate `gen b i.succ` at the left endpoint `leftEnd b`. -/
  map_bwd_gen_eq_zero : ∀ (i : Fin L) (h : dir i = false) (b : Fin numBars),
    leftEnd b = i.succ →
      (M.map ((Paths.of (OrientedPathQuiver L dir)).map
        (OrientedPathQuiver.backwardArrow i h))).hom (gen b i.succ) = 0
  /-- Active bar generators at vertex `v` are `k`-linearly independent. -/
  linearIndependent_gen : ∀ v : Fin (L + 1),
    LinearIndependent k
      (fun b : {b : Fin numBars // leftEnd b ≤ v ∧ v ≤ rightEnd b} ↦ gen b.1 v)
  /-- Active bar generators at vertex `v` span `M.obj ⟨v⟩`. -/
  span_gen_eq_top : ∀ v : Fin (L + 1),
    Submodule.span k
      (Set.range (fun b : {b : Fin numBars // leftEnd b ≤ v ∧ v ≤ rightEnd b} ↦ gen b.1 v)) = ⊤

namespace ZigzagIntervalBasis

variable {k : Type u} [Field k] {L : ℕ} {dir : Fin L → Bool}
  {M : QuiverRep.{u, 0, 0, u} k (OrientedPathQuiver L dir)}

/-- Multiset of interval endpoints `(leftEnd b, rightEnd b)` recorded by `B`. -/
def toMultiset (B : ZigzagIntervalBasis M) : Multiset (Fin (L + 1) × Fin (L + 1)) :=
  (Finset.univ : Finset (Fin B.numBars)).val.map (fun b ↦ (B.leftEnd b, B.rightEnd b))

/-- Unfolding identity for `ZigzagIntervalBasis.toMultiset`. -/
theorem toMultiset_def (B : ZigzagIntervalBasis M) :
    B.toMultiset =
      (Finset.univ : Finset (Fin B.numBars)).val.map (fun b ↦ (B.leftEnd b, B.rightEnd b)) :=
  (rfl)

/-- Basis of the vertex module `M.obj ⟨v⟩` formed by the active bar generators at `v`. -/
def vertexBasis (B : ZigzagIntervalBasis M) (v : Fin (L + 1)) :
    Module.Basis {b : Fin B.numBars // B.leftEnd b ≤ v ∧ v ≤ B.rightEnd b} k
      (M.obj ((Paths.of (OrientedPathQuiver L dir)).obj ⟨v⟩)) :=
  Module.Basis.mk (B.linearIndependent_gen v) (le_of_eq (B.span_gen_eq_top v).symm)

@[simp]
theorem vertexBasis_apply (B : ZigzagIntervalBasis M) (v : Fin (L + 1))
    (b : {b : Fin B.numBars // B.leftEnd b ≤ v ∧ v ≤ B.rightEnd b}) :
    B.vertexBasis v b = B.gen b.1 v := by
  simp [vertexBasis]

private lemma map_fwd_gen_all (B : ZigzagIntervalBasis M) (i : Fin L) (h : dir i = true)
    (b : Fin B.numBars) :
    (M.map ((Paths.of (OrientedPathQuiver L dir)).map (OrientedPathQuiver.forwardArrow i h))).hom
        (B.gen b i.castSucc) =
      if B.leftEnd b ≤ i.castSucc ∧ i.succ ≤ B.rightEnd b then B.gen b i.succ else 0 := by
  by_cases hc : B.leftEnd b ≤ i.castSucc ∧ i.castSucc ≤ B.rightEnd b
  · by_cases hs : i.succ ≤ B.rightEnd b
    · rw [ite_eq_left ⟨hc.1, hs⟩]; exact B.map_fwd_gen i h b hc.1 hs
    · rw [ite_eq_right (fun hb ↦ hs hb.2)]
      refine B.map_fwd_gen_eq_zero i h b (Fin.ext ?_)
      have h1 := hc.2
      simp only [Fin.le_iff_val_le_val, Fin.val_castSucc, Fin.val_succ] at h1 hs ⊢; omega
  · rw [ite_eq_right (fun hb ↦ hc ⟨hb.1, le_of_lt (lt_of_lt_of_le Fin.castSucc_lt_succ hb.2)⟩),
      B.gen_eq_zero b i.castSucc hc, map_zero]

private lemma map_bwd_gen_all (B : ZigzagIntervalBasis M) (i : Fin L) (h : dir i = false)
    (b : Fin B.numBars) :
    (M.map ((Paths.of (OrientedPathQuiver L dir)).map (OrientedPathQuiver.backwardArrow i h))).hom
        (B.gen b i.succ) =
      if B.leftEnd b ≤ i.castSucc ∧ i.succ ≤ B.rightEnd b then B.gen b i.castSucc else 0 := by
  by_cases hs : B.leftEnd b ≤ i.succ ∧ i.succ ≤ B.rightEnd b
  · by_cases hc : B.leftEnd b ≤ i.castSucc
    · rw [ite_eq_left ⟨hc, hs.2⟩]; exact B.map_bwd_gen i h b hc hs.2
    · rw [ite_eq_right (fun hb ↦ hc hb.1)]
      refine B.map_bwd_gen_eq_zero i h b (Fin.ext ?_)
      have h1 := hs.1
      simp only [Fin.le_iff_val_le_val, Fin.val_castSucc, Fin.val_succ] at h1 hc ⊢; omega
  · rw [ite_eq_right (fun hb ↦ hs ⟨le_trans hb.1 (le_of_lt Fin.castSucc_lt_succ), hb.2⟩),
      B.gen_eq_zero b i.succ hs, map_zero]

/-- Morphism from the `b`-th interval representation into `M` sending the interval generator to
`B.gen b`. -/
def barHom (B : ZigzagIntervalBasis M) (b : Fin B.numBars) :
    OrientedPathQuiver.intervalRep k dir ⟨B.leftEnd b⟩ ⟨B.rightEnd b⟩ ⟶ M :=
  zigzagNatTrans
    (fun v ↦ (OrientedPathQuiver.intervalRepCoord k dir ⟨B.leftEnd b⟩ ⟨B.rightEnd b⟩ ⟨v⟩).smulRight
      (B.gen b v))
    (fun i h x ↦ by
      rw [← OrientedPathQuiver.intervalRepCoord_smul_intervalRepGenerator k dir
        ⟨B.leftEnd b⟩ ⟨B.rightEnd b⟩ ⟨i.castSucc⟩ x]
      simp only [map_smul, LinearMap.smulRight_apply, intervalRep_map_fwd_gen,
        B.map_fwd_gen_all i h b, OrientedPathQuiver.intervalRepCoord_generator,
        OrientedPathQuiver.le_iff]
      by_cases hb : B.leftEnd b ≤ i.castSucc ∧ i.succ ≤ B.rightEnd b
      · have hc : B.leftEnd b ≤ i.castSucc ∧ i.castSucc ≤ B.rightEnd b :=
          ⟨hb.1, le_of_lt (lt_of_lt_of_le Fin.castSucc_lt_succ hb.2)⟩
        have hs : B.leftEnd b ≤ i.succ ∧ i.succ ≤ B.rightEnd b :=
          ⟨le_trans hb.1 (le_of_lt Fin.castSucc_lt_succ), hb.2⟩
        simp [hb, hc, hs]
      · simp [hb])
    (fun i h x ↦ by
      rw [← OrientedPathQuiver.intervalRepCoord_smul_intervalRepGenerator k dir
        ⟨B.leftEnd b⟩ ⟨B.rightEnd b⟩ ⟨i.succ⟩ x]
      simp only [map_smul, LinearMap.smulRight_apply, intervalRep_map_bwd_gen,
        B.map_bwd_gen_all i h b, OrientedPathQuiver.intervalRepCoord_generator,
        OrientedPathQuiver.le_iff]
      by_cases hb : B.leftEnd b ≤ i.castSucc ∧ i.succ ≤ B.rightEnd b
      · have hc : B.leftEnd b ≤ i.castSucc ∧ i.castSucc ≤ B.rightEnd b :=
          ⟨hb.1, le_of_lt (lt_of_lt_of_le Fin.castSucc_lt_succ hb.2)⟩
        have hs : B.leftEnd b ≤ i.succ ∧ i.succ ≤ B.rightEnd b :=
          ⟨le_trans hb.1 (le_of_lt Fin.castSucc_lt_succ), hb.2⟩
        simp [hb, hc, hs]
      · simp [hb])

private lemma barHom_app_gen (B : ZigzagIntervalBasis M) (b : Fin B.numBars) (v : Fin (L + 1)) :
    ((B.barHom b).app ((Paths.of (OrientedPathQuiver L dir)).obj ⟨v⟩)).hom
        (OrientedPathQuiver.intervalRepGenerator k dir ⟨B.leftEnd b⟩ ⟨B.rightEnd b⟩ ⟨v⟩) =
      B.gen b v := by
  change (OrientedPathQuiver.intervalRepCoord k dir ⟨B.leftEnd b⟩ ⟨B.rightEnd b⟩ ⟨v⟩
      (OrientedPathQuiver.intervalRepGenerator k dir ⟨B.leftEnd b⟩ ⟨B.rightEnd b⟩ ⟨v⟩)) •
      B.gen b v = B.gen b v
  rw [OrientedPathQuiver.intervalRepCoord_generator]
  simp only [OrientedPathQuiver.le_iff]
  split_ifs with hv <;> [exact one_smul k _; rw [zero_smul, B.gen_eq_zero b v hv]]

/-- Isomorphism between `M` and the finite biproduct of interval representations determined by
`B`. -/
def isoBiproduct (B : ZigzagIntervalBasis M) :
    M ≅ ⨁ (fun b : Fin B.numBars ↦
      OrientedPathQuiver.intervalRep k dir ⟨B.leftEnd b⟩ ⟨B.rightEnd b⟩) := by
  let I (b : Fin B.numBars) := OrientedPathQuiver.intervalRep k dir ⟨B.leftEnd b⟩ ⟨B.rightEnd b⟩
  let Φ : (⨁ I) ⟶ M := biproduct.desc B.barHom
  have hIsoApp : ∀ X : Paths (OrientedPathQuiver L dir), IsIso (Φ.app X) := fun X ↦ by
    let v : Fin (L + 1) := (X : OrientedPathQuiver L dir).val
    let ptX : Paths (OrientedPathQuiver L dir) := (Paths.of (OrientedPathQuiver L dir)).obj ⟨v⟩
    change IsIso (Φ.app ptX)
    let ψ : M.obj ptX →ₗ[k] (⨁ I).obj ptX :=
      (B.vertexBasis v).constr k fun b ↦
        ((biproduct.ι I b.1).app ptX).hom
          (OrientedPathQuiver.intervalRepGenerator k dir ⟨B.leftEnd b.1⟩ ⟨B.rightEnd b.1⟩ ⟨v⟩)
    have hΦι : ∀ (b : Fin B.numBars) (y : (I b).obj ptX),
        (Φ.app ptX).hom (((biproduct.ι I b).app ptX).hom y) = ((B.barHom b).app ptX).hom y :=
      fun b y ↦ congrArg (fun f : I b ⟶ M ↦ (f.app ptX).hom y) (biproduct.ι_desc B.barHom b)
    have hright : (Φ.app ptX).hom.comp ψ = LinearMap.id := (B.vertexBasis v).ext fun b ↦ by
      have hψ := Module.Basis.constr_basis (B.vertexBasis v) k (fun b' ↦
        ((biproduct.ι I b'.1).app ptX).hom
          (OrientedPathQuiver.intervalRepGenerator k dir ⟨B.leftEnd b'.1⟩ ⟨B.rightEnd b'.1⟩ ⟨v⟩)) b
      rw [LinearMap.comp_apply, LinearMap.id_apply]; dsimp [ψ]; rw [hψ, vertexBasis_apply]
      exact (hΦι b.1 _).trans (B.barHom_app_gen b.1 v)
    have hleft_ι : ∀ (b : Fin B.numBars) (y : (I b).obj ptX),
        ψ ((Φ.app ptX).hom (((biproduct.ι I b).app ptX).hom y)) =
          ((biproduct.ι I b).app ptX).hom y := fun b y ↦ by
      rw [← OrientedPathQuiver.intervalRepCoord_smul_intervalRepGenerator k dir
          ⟨B.leftEnd b⟩ ⟨B.rightEnd b⟩ ⟨v⟩ y,
        map_smul, map_smul, map_smul,
        hΦι b (OrientedPathQuiver.intervalRepGenerator k dir ⟨B.leftEnd b⟩ ⟨B.rightEnd b⟩ ⟨v⟩),
        B.barHom_app_gen b v]
      congr 1
      by_cases hv : B.leftEnd b ≤ v ∧ v ≤ B.rightEnd b
      · rw [← B.vertexBasis_apply v ⟨b, hv⟩]
        exact Module.Basis.constr_basis (B.vertexBasis v) k _ ⟨b, hv⟩
      · have hv' : ¬ ((⟨B.leftEnd b⟩ : OrientedPathQuiver L dir) ≤ ⟨v⟩ ∧
            (⟨v⟩ : OrientedPathQuiver L dir) ≤ ⟨B.rightEnd b⟩) := hv
        rw [B.gen_eq_zero b v hv, map_zero,
          OrientedPathQuiver.intervalRepGenerator_eq_zero k dir _ _ hv', map_zero]
    have hleft : ψ.comp (Φ.app ptX).hom = LinearMap.id := LinearMap.ext fun z ↦ by
      have htot := congrArg (fun f : (⨁ I) ⟶ (⨁ I) ↦ (f.app ptX).hom z)
        (biproduct.total : (∑ b : Fin B.numBars, biproduct.π I b ≫ biproduct.ι I b) = 𝟙 (⨁ I))
      simp only [NatTrans.app_sum, NatTrans.comp_app, NatTrans.id_app, ModuleCat.hom_sum,
        ModuleCat.hom_comp, ModuleCat.hom_id, LinearMap.sum_apply, LinearMap.comp_apply,
        LinearMap.id_apply] at htot
      rw [LinearMap.comp_apply, LinearMap.id_apply, ← htot, map_sum, map_sum]
      exact Finset.sum_congr rfl fun b _ ↦ hleft_ι b (((biproduct.π I b).app ptX).hom z)
    exact ⟨ModuleCat.ofHom ψ, ModuleCat.hom_ext hleft, ModuleCat.hom_ext hright⟩
  have : IsIso Φ := NatIso.isIso_of_isIso_app Φ
  exact (asIso Φ).symm

/-- Any representation admitting a `ZigzagIntervalBasis` is pointwise finite-dimensional. -/
theorem isFinDim (B : ZigzagIntervalBasis M) : IsFinDim k (OrientedPathQuiver L dir) M :=
  (isFinDim_biproduct _ fun _ ↦ OrientedPathQuiver.isFinDim_intervalRep k dir _ _).of_iso
    B.isoBiproduct.symm

private lemma card_filter_toMultiset (B : ZigzagIntervalBasis M)
    (P : Fin (L + 1) × Fin (L + 1) → Prop) [DecidablePred P] :
    (B.toMultiset.filter P).card =
      Fintype.card {b : Fin B.numBars // P (B.leftEnd b, B.rightEnd b)} := by
  rw [toMultiset_def, Multiset.filter_map, Multiset.card_map]
  change (Finset.univ.filter (fun b : Fin B.numBars ↦ P (B.leftEnd b, B.rightEnd b))).card = _
  exact (Fintype.card_of_subtype _ fun _ ↦ Finset.mem_filter_univ _).symm

/-- Any two interval bases of `M` determine the exact same barcode multiset. -/
theorem toMultiset_eq_toMultiset (B₁ B₂ : ZigzagIntervalBasis M) :
    B₁.toMultiset = B₂.toMultiset := by
  classical
  ext ⟨p, q⟩
  rw [Multiset.count_eq_card_filter_eq, Multiset.count_eq_card_filter_eq,
    B₁.card_filter_toMultiset, B₂.card_filter_toMultiset]
  by_cases hpq : p ≤ q
  · let N := OrientedPathQuiver.intervalRep k dir ⟨p⟩ ⟨q⟩
    have hpq' : (⟨p⟩ : OrientedPathQuiver L dir) ≤ ⟨q⟩ := hpq
    have hcard := QuiverRep.card_iso_eq_card_iso_of_iso_biproduct
      B₁.isFinDim B₁.isoBiproduct B₂.isoBiproduct
      (fun b ↦ OrientedPathQuiver.indecomposable_intervalRep
        (show (⟨B₁.leftEnd b⟩ : OrientedPathQuiver L dir) ≤ ⟨B₁.rightEnd b⟩ from B₁.end_le b))
      (fun b ↦ OrientedPathQuiver.indecomposable_intervalRep
        (show (⟨B₂.leftEnd b⟩ : OrientedPathQuiver L dir) ≤ ⟨B₂.rightEnd b⟩ from B₂.end_le b)) N
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hcard
    have heq : ∀ B : ZigzagIntervalBasis M,
        Fintype.card {b : Fin B.numBars // (p, q) = (B.leftEnd b, B.rightEnd b)} =
          Fintype.card {b : Fin B.numBars //
            Nonempty (OrientedPathQuiver.intervalRep k dir ⟨B.leftEnd b⟩ ⟨B.rightEnd b⟩ ≅ N)} :=
      fun B ↦ Fintype.card_congr <| Equiv.subtypeEquivRight fun b ↦ by
        have hb : (⟨B.leftEnd b⟩ : OrientedPathQuiver L dir) ≤ ⟨B.rightEnd b⟩ := B.end_le b
        rw [OrientedPathQuiver.nonempty_intervalRep_iso_iff hb hpq',
          OrientedPathQuiver.ext_iff, OrientedPathQuiver.ext_iff, Prod.ext_iff]
        tauto
    exact (heq B₁).trans (hcard.trans (heq B₂).symm)
  · have hempty : ∀ B : ZigzagIntervalBasis M,
        IsEmpty {b : Fin B.numBars // (p, q) = (B.leftEnd b, B.rightEnd b)} :=
      fun B ↦ ⟨fun ⟨b, hb⟩ ↦ hpq (by injection hb with h1 h2; rw [h1, h2]; exact B.end_le b)⟩
    have := hempty B₁; have := hempty B₂
    exact (Fintype.card_eq_zero).trans (Fintype.card_eq_zero).symm

end ZigzagIntervalBasis

/-- **Existence of an explicit interval basis**: every pointwise finite-dimensional representation
`M` of `OrientedPathQuiver L dir` admits a `ZigzagIntervalBasis`. -/
theorem exists_zigzagIntervalBasis {k : Type u} [Field k] {L : ℕ} {dir : Fin L → Bool}
    {M : QuiverRep.{u, 0, 0, u} k (OrientedPathQuiver L dir)}
    (hM : IsFinDim k (OrientedPathQuiver L dir) M) :
    Nonempty (ZigzagIntervalBasis M) := by
  obtain ⟨numBars, aV, bV, habV, ⟨eM⟩⟩ :=
    OrientedPathQuiver.exists_iso_biproduct_intervalRep M hM
  let leftEnd (b : Fin numBars) := (aV b).val
  let rightEnd (b : Fin numBars) := (bV b).val
  have hpq : ∀ b, leftEnd b ≤ rightEnd b := fun b ↦ habV b
  let I (b : Fin numBars) := OrientedPathQuiver.intervalRep k dir ⟨leftEnd b⟩ ⟨rightEnd b⟩
  have hI_eq : ∀ b, aV b = ⟨leftEnd b⟩ ∧ bV b = ⟨rightEnd b⟩ :=
    fun b ↦ ⟨OrientedPathQuiver.ext rfl, OrientedPathQuiver.ext rfl⟩
  let Ψ : (⨁ I) ≅ M :=
    (biproduct.mapIso fun b ↦ eqToIso (by rw [(hI_eq b).1, (hI_eq b).2])) ≪≫ eM.symm
  let pt (v : Fin (L + 1)) : Paths (OrientedPathQuiver L dir) :=
    (Paths.of (OrientedPathQuiver L dir)).obj ⟨v⟩
  let ιΨ (b : Fin numBars) : I b ⟶ M := biproduct.ι I b ≫ Ψ.hom
  let gen (b : Fin numBars) (v : Fin (L + 1)) : M.obj (pt v) :=
    ((ιΨ b).app (pt v)).hom
      (OrientedPathQuiver.intervalRepGenerator k dir ⟨leftEnd b⟩ ⟨rightEnd b⟩ ⟨v⟩)
  refine ⟨{
    numBars := numBars
    leftEnd := leftEnd
    rightEnd := rightEnd
    end_le := hpq
    gen := gen
    gen_eq_zero := fun b v hv ↦ by
      have hv' : ¬ ((⟨leftEnd b⟩ : OrientedPathQuiver L dir) ≤ ⟨v⟩ ∧
          (⟨v⟩ : OrientedPathQuiver L dir) ≤ ⟨rightEnd b⟩) := hv
      change ((ιΨ b).app (pt v)).hom _ = 0
      rw [OrientedPathQuiver.intervalRepGenerator_eq_zero k dir _ _ hv', map_zero]
    map_fwd_gen := fun i h b hle hri ↦ by
      let a := (Paths.of (OrientedPathQuiver L dir)).map (OrientedPathQuiver.forwardArrow i h)
      have hnat := (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom ((ιΨ b).naturality a))
        (OrientedPathQuiver.intervalRepGenerator k dir ⟨leftEnd b⟩ ⟨rightEnd b⟩ ⟨i.castSucc⟩)).symm
      exact hnat.trans <| congrArg (((ιΨ b).app (pt i.succ)).hom) <|
        (intervalRep_map_fwd_gen (leftEnd b) (rightEnd b) i h).trans (ite_eq_left ⟨hle, hri⟩)
    map_fwd_gen_eq_zero := fun i h b hreq ↦ by
      let a := (Paths.of (OrientedPathQuiver L dir)).map (OrientedPathQuiver.forwardArrow i h)
      have hnat := (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom ((ιΨ b).naturality a))
        (OrientedPathQuiver.intervalRepGenerator k dir ⟨leftEnd b⟩ ⟨rightEnd b⟩ ⟨i.castSucc⟩)).symm
      have hnot : ¬ (leftEnd b ≤ i.castSucc ∧ i.succ ≤ rightEnd b) := by
        rw [hreq]; exact fun hb ↦ not_le_of_gt Fin.castSucc_lt_succ hb.2
      exact hnat.trans <| (congrArg (((ιΨ b).app (pt i.succ)).hom) <|
        (intervalRep_map_fwd_gen (leftEnd b) (rightEnd b) i h).trans
          (ite_eq_right hnot)).trans (map_zero _)
    map_bwd_gen := fun i h b hle hri ↦ by
      let a := (Paths.of (OrientedPathQuiver L dir)).map (OrientedPathQuiver.backwardArrow i h)
      have hnat := (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom ((ιΨ b).naturality a))
        (OrientedPathQuiver.intervalRepGenerator k dir ⟨leftEnd b⟩ ⟨rightEnd b⟩ ⟨i.succ⟩)).symm
      exact hnat.trans <| congrArg (((ιΨ b).app (pt i.castSucc)).hom) <|
        (intervalRep_map_bwd_gen (leftEnd b) (rightEnd b) i h).trans (ite_eq_left ⟨hle, hri⟩)
    map_bwd_gen_eq_zero := fun i h b hleq ↦ by
      let a := (Paths.of (OrientedPathQuiver L dir)).map (OrientedPathQuiver.backwardArrow i h)
      have hnat := (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom ((ιΨ b).naturality a))
        (OrientedPathQuiver.intervalRepGenerator k dir ⟨leftEnd b⟩ ⟨rightEnd b⟩ ⟨i.succ⟩)).symm
      have hnot : ¬ (leftEnd b ≤ i.castSucc ∧ i.succ ≤ rightEnd b) := by
        rw [hleq]; exact fun hb ↦ not_le_of_gt Fin.castSucc_lt_succ hb.1
      exact hnat.trans <| (congrArg (((ιΨ b).app (pt i.castSucc)).hom) <|
        (intervalRep_map_bwd_gen (leftEnd b) (rightEnd b) i h).trans
          (ite_eq_right hnot)).trans (map_zero _)
    linearIndependent_gen := fun v ↦ by
      rw [Fintype.linearIndependent_iff]
      intro c hc b₀
      let proj : M.obj (pt v) →ₗ[k] k :=
        (OrientedPathQuiver.intervalRepCoord k dir ⟨leftEnd b₀.1⟩ ⟨rightEnd b₀.1⟩ ⟨v⟩).comp
          ((Ψ.inv ≫ biproduct.π I b₀.1).app (pt v)).hom
      have hproj := congrArg proj hc
      rw [map_zero, map_sum] at hproj
      have hterm : ∀ b : {b : Fin numBars // leftEnd b ≤ v ∧ v ≤ rightEnd b},
          proj (c b • gen b.1 v) = if b = b₀ then c b₀ else 0 := fun b ↦ by
        rw [map_smul]
        by_cases hbb : b = b₀
        · subst hbb
          have hid : ιΨ b.1 ≫ (Ψ.inv ≫ biproduct.π I b.1) = 𝟙 (I b.1) := by simp [ιΨ]
          change c b • OrientedPathQuiver.intervalRepCoord k dir ⟨leftEnd b.1⟩ ⟨rightEnd b.1⟩ ⟨v⟩
            (((ιΨ b.1 ≫ (Ψ.inv ≫ biproduct.π I b.1)).app (pt v)).hom
              (OrientedPathQuiver.intervalRepGenerator k dir ⟨leftEnd b.1⟩ ⟨rightEnd b.1⟩ ⟨v⟩)) = _
          rw [hid]; simp [b.2]
        · have hne : b.1 ≠ b₀.1 := fun hv ↦ hbb (Subtype.ext hv)
          have hz : ιΨ b.1 ≫ (Ψ.inv ≫ biproduct.π I b₀.1) = 0 := by
            simp [ιΨ, biproduct.ι_π_ne _ hne]
          change c b • OrientedPathQuiver.intervalRepCoord k dir ⟨leftEnd b₀.1⟩ ⟨rightEnd b₀.1⟩ ⟨v⟩
            (((ιΨ b.1 ≫ (Ψ.inv ≫ biproduct.π I b₀.1)).app (pt v)).hom
              (OrientedPathQuiver.intervalRepGenerator k dir ⟨leftEnd b.1⟩ ⟨rightEnd b.1⟩ ⟨v⟩)) = _
          rw [hz]; simp [hbb]
      rw [Finset.sum_congr rfl fun b _ ↦ hterm b] at hproj
      simpa using hproj
    span_gen_eq_top := fun v ↦ by
      rw [eq_top_iff]
      intro m _
      let y : (⨁ I).obj (pt v) := (Ψ.inv.app (pt v)).hom m
      have hm : (Ψ.hom.app (pt v)).hom y = m := by
        change ((Ψ.inv ≫ Ψ.hom).app (pt v)).hom m = m; simp
      have htot := congrArg (fun f : (⨁ I) ⟶ (⨁ I) ↦ (f.app (pt v)).hom y)
        (biproduct.total : (∑ b : Fin numBars, biproduct.π I b ≫ biproduct.ι I b) = 𝟙 (⨁ I))
      simp only [NatTrans.app_sum, NatTrans.comp_app, NatTrans.id_app, ModuleCat.hom_sum,
        ModuleCat.hom_comp, ModuleCat.hom_id, LinearMap.sum_apply, LinearMap.comp_apply,
        LinearMap.id_apply] at htot
      rw [← hm, ← htot, map_sum]
      refine Submodule.sum_mem _ fun b _ ↦ ?_
      change ((ιΨ b).app (pt v)).hom (((biproduct.π I b).app (pt v)).hom y) ∈ _
      rw [← OrientedPathQuiver.intervalRepCoord_smul_intervalRepGenerator k dir
        ⟨leftEnd b⟩ ⟨rightEnd b⟩ ⟨v⟩ (((biproduct.π I b).app (pt v)).hom y), map_smul]
      by_cases hv : leftEnd b ≤ v ∧ v ≤ rightEnd b
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨b, hv⟩, rfl⟩)
      · have hv' : ¬ ((⟨leftEnd b⟩ : OrientedPathQuiver L dir) ≤ ⟨v⟩ ∧
            (⟨v⟩ : OrientedPathQuiver L dir) ≤ ⟨rightEnd b⟩) := hv
        rw [OrientedPathQuiver.intervalRepGenerator_eq_zero k dir _ _ hv',
          map_zero, smul_zero]
        exact Submodule.zero_mem _
  }⟩

/-- Canonical barcode multiset of a zigzag representation `M`: for pointwise finite-dimensional `M`
it is the interval multiset of any `ZigzagIntervalBasis M`, and `0` otherwise. -/
def zigzagBarcode {k : Type u} [Field k] {L : ℕ} (dir : Fin L → Bool)
    (M : QuiverRep.{u, 0, 0, u} k (OrientedPathQuiver L dir)) :
    Multiset (Fin (L + 1) × Fin (L + 1)) := by
  classical
  exact if hM : IsFinDim k (OrientedPathQuiver L dir) M then
    (exists_zigzagIntervalBasis hM).some.toMultiset
  else 0

/-- Every `ZigzagIntervalBasis` of `M` computes the canonical `zigzagBarcode dir M`. -/
@[simp]
theorem ZigzagIntervalBasis.toMultiset_eq_zigzagBarcode {k : Type u} [Field k] {L : ℕ}
    {dir : Fin L → Bool} {M : QuiverRep.{u, 0, 0, u} k (OrientedPathQuiver L dir)}
    (B : ZigzagIntervalBasis M) :
    B.toMultiset = zigzagBarcode dir M := by
  classical
  dsimp [zigzagBarcode]
  split_ifs with hM
  · exact B.toMultiset_eq_toMultiset _
  · exact (hM B.isFinDim).elim

/-! ### 3. Unidirectional segment composites and apex-chain dimension readouts -/

/-- Composite `k`-linear transition map `M.obj ⟨u⟩ →ₗ[k] M.obj ⟨v⟩` along a forward-oriented
segment `[u, v]` (`u ≤ v`, `dir i = true` on `[u, v]`). -/
def zigzagFwdComp {k : Type u} [Ring k] {L : ℕ} {dir : Fin L → Bool}
    (M : QuiverRep.{u, 0, 0, u} k (OrientedPathQuiver L dir))
    (u v : Fin (L + 1)) (huv : u ≤ v)
    (hdir : ∀ i : Fin L, u ≤ i.castSucc → i.succ ≤ v → dir i = true) :
    M.obj ((Paths.of (OrientedPathQuiver L dir)).obj ⟨u⟩) →ₗ[k]
      M.obj ((Paths.of (OrientedPathQuiver L dir)).obj ⟨v⟩) :=
  Fin.induction
    (motive := fun x ↦ u ≤ x → (∀ i : Fin L, u ≤ i.castSucc → i.succ ≤ x → dir i = true) →
      M.obj ((Paths.of (OrientedPathQuiver L dir)).obj ⟨u⟩) →ₗ[k]
        M.obj ((Paths.of (OrientedPathQuiver L dir)).obj ⟨x⟩))
    (fun huv _ ↦ (le_antisymm huv (Fin.zero_le u) : u = 0) ▸ LinearMap.id)
    (fun i ih huv hdir ↦
      if heq : u = i.succ then heq ▸ LinearMap.id
      else
        have hui : u ≤ i.castSucc := by
          have : u.val ≠ i.val + 1 := fun hv ↦ heq (Fin.ext hv)
          simp only [Fin.le_iff_val_le_val, Fin.val_castSucc, Fin.val_succ] at huv ⊢; omega
        ((M.map ((Paths.of (OrientedPathQuiver L dir)).map
          (OrientedPathQuiver.forwardArrow i (hdir i hui le_rfl)))).hom).comp
          (ih hui fun j hju hji ↦ hdir j hju (le_trans hji (le_of_lt Fin.castSucc_lt_succ))))
    v huv hdir

/-- Composite `k`-linear transition map `M.obj ⟨w⟩ →ₗ[k] M.obj ⟨v⟩` along a backward-oriented
segment `[v, w]` (`v ≤ w`, `dir i = false` on `[v, w]`). -/
def zigzagBwdComp {k : Type u} [Ring k] {L : ℕ} {dir : Fin L → Bool}
    (M : QuiverRep.{u, 0, 0, u} k (OrientedPathQuiver L dir))
    (v w : Fin (L + 1)) (hvw : v ≤ w)
    (hdir : ∀ i : Fin L, v ≤ i.castSucc → i.succ ≤ w → dir i = false) :
    M.obj ((Paths.of (OrientedPathQuiver L dir)).obj ⟨w⟩) →ₗ[k]
      M.obj ((Paths.of (OrientedPathQuiver L dir)).obj ⟨v⟩) :=
  Fin.induction
    (motive := fun x ↦ v ≤ x → (∀ i : Fin L, v ≤ i.castSucc → i.succ ≤ x → dir i = false) →
      M.obj ((Paths.of (OrientedPathQuiver L dir)).obj ⟨x⟩) →ₗ[k]
        M.obj ((Paths.of (OrientedPathQuiver L dir)).obj ⟨v⟩))
    (fun hvw _ ↦ (le_antisymm hvw (Fin.zero_le v) : v = 0) ▸ LinearMap.id)
    (fun i ih hvw hdir ↦
      if heq : v = i.succ then heq ▸ LinearMap.id
      else
        have hvi : v ≤ i.castSucc := by
          have : v.val ≠ i.val + 1 := fun hv ↦ heq (Fin.ext hv)
          simp only [Fin.le_iff_val_le_val, Fin.val_castSucc, Fin.val_succ] at hvw ⊢; omega
        (ih hvi fun j hjv hji ↦ hdir j hjv (le_trans hji (le_of_lt Fin.castSucc_lt_succ))).comp
          ((M.map ((Paths.of (OrientedPathQuiver L dir)).map
            (OrientedPathQuiver.backwardArrow i (hdir i hvi le_rfl)))).hom))
    w hvw hdir

@[simp]
theorem zigzagFwdComp_refl {k : Type u} [Ring k] {L : ℕ} {dir : Fin L → Bool}
    (M : QuiverRep.{u, 0, 0, u} k (OrientedPathQuiver L dir)) (u : Fin (L + 1))
    (hdir : ∀ i : Fin L, u ≤ i.castSucc → i.succ ≤ u → dir i = true) :
    zigzagFwdComp M u u le_rfl hdir = LinearMap.id := by
  cases u using Fin.cases <;> simp [zigzagFwdComp]

@[simp]
theorem zigzagBwdComp_refl {k : Type u} [Ring k] {L : ℕ} {dir : Fin L → Bool}
    (M : QuiverRep.{u, 0, 0, u} k (OrientedPathQuiver L dir)) (v : Fin (L + 1))
    (hdir : ∀ i : Fin L, v ≤ i.castSucc → i.succ ≤ v → dir i = false) :
    zigzagBwdComp M v v le_rfl hdir = LinearMap.id := by
  cases v using Fin.cases <;> simp [zigzagBwdComp]

/-- Step recurrence for `zigzagFwdComp` at `i.succ`. -/
theorem zigzagFwdComp_succ {k : Type u} [Ring k] {L : ℕ} {dir : Fin L → Bool}
    (M : QuiverRep.{u, 0, 0, u} k (OrientedPathQuiver L dir)) {u : Fin (L + 1)} {i : Fin L}
    (huv : u ≤ i.succ) (hui : u ≤ i.castSucc) (hi : dir i = true)
    (hdir : ∀ j : Fin L, u ≤ j.castSucc → j.succ ≤ i.succ → dir j = true)
    (hprev : ∀ j : Fin L, u ≤ j.castSucc → j.succ ≤ i.castSucc → dir j = true) :
    zigzagFwdComp M u i.succ huv hdir =
      ((M.map ((Paths.of (OrientedPathQuiver L dir)).map
        (OrientedPathQuiver.forwardArrow i hi))).hom).comp
        (zigzagFwdComp M u i.castSucc hui hprev) := by
  have hne : u ≠ i.succ := fun h ↦ not_le_of_gt Fin.castSucc_lt_succ (h ▸ hui)
  simp [zigzagFwdComp, hne]

/-- Step recurrence for `zigzagBwdComp` at `i.succ`. -/
theorem zigzagBwdComp_succ {k : Type u} [Ring k] {L : ℕ} {dir : Fin L → Bool}
    (M : QuiverRep.{u, 0, 0, u} k (OrientedPathQuiver L dir)) {v : Fin (L + 1)} {i : Fin L}
    (hvw : v ≤ i.succ) (hvi : v ≤ i.castSucc) (hi : dir i = false)
    (hdir : ∀ j : Fin L, v ≤ j.castSucc → j.succ ≤ i.succ → dir j = false)
    (hprev : ∀ j : Fin L, v ≤ j.castSucc → j.succ ≤ i.castSucc → dir j = false) :
    zigzagBwdComp M v i.succ hvw hdir =
      (zigzagBwdComp M v i.castSucc hvi hprev).comp
        ((M.map ((Paths.of (OrientedPathQuiver L dir)).map
          (OrientedPathQuiver.backwardArrow i hi))).hom) := by
  have hne : v ≠ i.succ := fun h ↦ not_le_of_gt Fin.castSucc_lt_succ (h ▸ hvi)
  simp [zigzagBwdComp, hne]

/-- Functoriality of `zigzagFwdComp` across `u ≤ v ≤ w`. -/
theorem zigzagFwdComp_comp {k : Type u} [Ring k] {L : ℕ} {dir : Fin L → Bool}
    (M : QuiverRep.{u, 0, 0, u} k (OrientedPathQuiver L dir))
    {u v w : Fin (L + 1)} (huv : u ≤ v) (hvw : v ≤ w)
    (hdir₁ : ∀ i : Fin L, u ≤ i.castSucc → i.succ ≤ v → dir i = true)
    (hdir₂ : ∀ i : Fin L, v ≤ i.castSucc → i.succ ≤ w → dir i = true)
    (hdir : ∀ i : Fin L, u ≤ i.castSucc → i.succ ≤ w → dir i = true) :
    (zigzagFwdComp M v w hvw hdir₂).comp (zigzagFwdComp M u v huv hdir₁) =
      zigzagFwdComp M u w (le_trans huv hvw) hdir := by
  induction w using Fin.induction with
  | zero =>
    cases le_antisymm hvw (Fin.zero_le v); cases le_antisymm huv (Fin.zero_le u); simp
  | succ i ih =>
    by_cases hvi : v = i.succ
    · subst hvi; simp
    · have hvi' : v ≤ i.castSucc := by
        have : v.val ≠ i.val + 1 := fun hv ↦ hvi (Fin.ext hv)
        simp only [Fin.le_iff_val_le_val, Fin.val_castSucc, Fin.val_succ] at hvw ⊢; omega
      have hui' : u ≤ i.castSucc := le_trans huv hvi'
      have hi : dir i = true := hdir₂ i hvi' le_rfl
      rw [zigzagFwdComp_succ M hvw hvi' hi hdir₂
          (fun j hjv hji ↦ hdir₂ j hjv (le_trans hji (le_of_lt Fin.castSucc_lt_succ))),
        zigzagFwdComp_succ M (le_trans huv hvw) hui' hi hdir
          (fun j hju hji ↦ hdir j hju (le_trans hji (le_of_lt Fin.castSucc_lt_succ))),
        LinearMap.comp_assoc, ih hvi']

/-- Functoriality of `zigzagBwdComp` across `u ≤ v ≤ w`. -/
theorem zigzagBwdComp_comp {k : Type u} [Ring k] {L : ℕ} {dir : Fin L → Bool}
    (M : QuiverRep.{u, 0, 0, u} k (OrientedPathQuiver L dir))
    {u v w : Fin (L + 1)} (huv : u ≤ v) (hvw : v ≤ w)
    (hdir₁ : ∀ i : Fin L, u ≤ i.castSucc → i.succ ≤ v → dir i = false)
    (hdir₂ : ∀ i : Fin L, v ≤ i.castSucc → i.succ ≤ w → dir i = false)
    (hdir : ∀ i : Fin L, u ≤ i.castSucc → i.succ ≤ w → dir i = false) :
    (zigzagBwdComp M u v huv hdir₁).comp (zigzagBwdComp M v w hvw hdir₂) =
      zigzagBwdComp M u w (le_trans huv hvw) hdir := by
  induction w using Fin.induction with
  | zero =>
    cases le_antisymm hvw (Fin.zero_le v); cases le_antisymm huv (Fin.zero_le u); simp
  | succ i ih =>
    by_cases hvi : v = i.succ
    · subst hvi; simp
    · have hvi' : v ≤ i.castSucc := by
        have : v.val ≠ i.val + 1 := fun hv ↦ hvi (Fin.ext hv)
        simp only [Fin.le_iff_val_le_val, Fin.val_castSucc, Fin.val_succ] at hvw ⊢; omega
      have hui' : u ≤ i.castSucc := le_trans huv hvi'
      have hi : dir i = false := hdir₂ i hvi' le_rfl
      rw [zigzagBwdComp_succ M hvw hvi' hi hdir₂
          (fun j hjv hji ↦ hdir₂ j hjv (le_trans hji (le_of_lt Fin.castSucc_lt_succ))),
        zigzagBwdComp_succ M (le_trans huv hvw) hui' hi hdir
          (fun j hju hji ↦ hdir j hju (le_trans hji (le_of_lt Fin.castSucc_lt_succ))),
        ← LinearMap.comp_assoc, ih hvi']

namespace ZigzagIntervalBasis

variable {k : Type u} [Field k] {L : ℕ} {dir : Fin L → Bool}
  {M : QuiverRep.{u, 0, 0, u} k (OrientedPathQuiver L dir)}

/-- Action of `zigzagFwdComp` on a bar generator `B.gen b u`. -/
theorem fwdComp_gen (B : ZigzagIntervalBasis M) {u v : Fin (L + 1)} (huv : u ≤ v)
    (hdir : ∀ i : Fin L, u ≤ i.castSucc → i.succ ≤ v → dir i = true) (b : Fin B.numBars) :
    zigzagFwdComp M u v huv hdir (B.gen b u) =
      if B.leftEnd b ≤ u ∧ v ≤ B.rightEnd b then B.gen b v else 0 := by
  induction v using Fin.induction with
  | zero =>
    cases le_antisymm huv (Fin.zero_le u)
    rw [zigzagFwdComp_refl, LinearMap.id_apply]
    split_ifs with hb <;> [rfl; exact B.gen_eq_zero b 0 hb]
  | succ i ih =>
    by_cases hui : u = i.succ
    · subst hui; rw [zigzagFwdComp_refl, LinearMap.id_apply]
      split_ifs with hb <;> [rfl; exact B.gen_eq_zero b i.succ hb]
    · have hui' : u ≤ i.castSucc := by
        have : u.val ≠ i.val + 1 := fun hv ↦ hui (Fin.ext hv)
        simp only [Fin.le_iff_val_le_val, Fin.val_castSucc, Fin.val_succ] at huv ⊢; omega
      have hi : dir i = true := hdir i hui' le_rfl
      have hprev : ∀ j : Fin L, u ≤ j.castSucc → j.succ ≤ i.castSucc → dir j = true :=
        fun j hju hji ↦ hdir j hju (le_trans hji (le_of_lt Fin.castSucc_lt_succ))
      rw [zigzagFwdComp_succ M huv hui' hi hdir hprev, LinearMap.comp_apply, ih hui' hprev]
      split_ifs with h1 h2 h2'
      · rw [B.map_fwd_gen_all i hi b, ite_eq_left ⟨le_trans h1.1 hui', h2.2⟩]
      · rw [B.map_fwd_gen_all i hi b, ite_eq_right fun hb ↦ h2 ⟨h1.1, hb.2⟩]
      · exact absurd ⟨h2'.1, le_of_lt (lt_of_lt_of_le Fin.castSucc_lt_succ h2'.2)⟩ h1
      · exact map_zero _

/-- Action of `zigzagBwdComp` on a bar generator `B.gen b w`. -/
theorem bwdComp_gen (B : ZigzagIntervalBasis M) {v w : Fin (L + 1)} (hvw : v ≤ w)
    (hdir : ∀ i : Fin L, v ≤ i.castSucc → i.succ ≤ w → dir i = false) (b : Fin B.numBars) :
    zigzagBwdComp M v w hvw hdir (B.gen b w) =
      if B.leftEnd b ≤ v ∧ w ≤ B.rightEnd b then B.gen b v else 0 := by
  induction w using Fin.induction with
  | zero =>
    cases le_antisymm hvw (Fin.zero_le v)
    rw [zigzagBwdComp_refl, LinearMap.id_apply]
    split_ifs with hb <;> [rfl; exact B.gen_eq_zero b 0 hb]
  | succ i ih =>
    by_cases hvi : v = i.succ
    · subst hvi; rw [zigzagBwdComp_refl, LinearMap.id_apply]
      split_ifs with hb <;> [rfl; exact B.gen_eq_zero b i.succ hb]
    · have hvi' : v ≤ i.castSucc := by
        have : v.val ≠ i.val + 1 := fun hv ↦ hvi (Fin.ext hv)
        simp only [Fin.le_iff_val_le_val, Fin.val_castSucc, Fin.val_succ] at hvw ⊢; omega
      have hi : dir i = false := hdir i hvi' le_rfl
      have hprev : ∀ j : Fin L, v ≤ j.castSucc → j.succ ≤ i.castSucc → dir j = false :=
        fun j hjv hji ↦ hdir j hjv (le_trans hji (le_of_lt Fin.castSucc_lt_succ))
      rw [zigzagBwdComp_succ M hvw hvi' hi hdir hprev, LinearMap.comp_apply,
        B.map_bwd_gen_all i hi b]
      split_ifs with h1 h2 h2'
      · rw [ih hvi' hprev, ite_eq_left ⟨h2.1, le_of_lt (lt_of_lt_of_le Fin.castSucc_lt_succ h1.2)⟩]
      · rw [ih hvi' hprev, ite_eq_right fun hb ↦ h2 ⟨hb.1, h1.2⟩]
      · exact absurd ⟨le_trans h2'.1 hvi', h2'.2⟩ h1
      · exact map_zero _

/-- **Vertex dimension readout**: `Module.finrank k (M.obj ⟨v⟩)` equals the number of bars in
`B.toMultiset` containing `v`. -/
theorem finrank_obj (B : ZigzagIntervalBasis M) (v : Fin (L + 1)) :
    Module.finrank k (M.obj ((Paths.of (OrientedPathQuiver L dir)).obj ⟨v⟩)) =
      (B.toMultiset.filter (fun pq ↦ pq.1 ≤ v ∧ v ≤ pq.2)).card := by
  rw [Module.finrank_eq_card_basis (B.vertexBasis v), B.card_filter_toMultiset]

/-- Image of `zigzagFwdComp` spanned by interval generators containing `[u, v]`. -/
theorem range_fwdComp_eq_span (B : ZigzagIntervalBasis M) {u v : Fin (L + 1)} (huv : u ≤ v)
    (hdir : ∀ i : Fin L, u ≤ i.castSucc → i.succ ≤ v → dir i = true) :
    LinearMap.range (zigzagFwdComp M u v huv hdir) =
      Submodule.span k
        ((B.vertexBasis v) ''
          {b : {b : Fin B.numBars // B.leftEnd b ≤ v ∧ v ≤ B.rightEnd b} |
            B.leftEnd b.1 ≤ u}) := by
  let f := zigzagFwdComp M u v huv hdir
  rw [LinearMap.range_eq_map, ← B.span_gen_eq_top u, Submodule.map_span]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨_, ⟨⟨b, _⟩, rfl⟩, rfl⟩
    dsimp [f]; rw [B.fwdComp_gen huv hdir b]
    split_ifs with hbv
    · exact Submodule.subset_span ⟨⟨b, le_trans hbv.1 huv, hbv.2⟩, hbv.1, B.vertexBasis_apply v _⟩
    · exact Submodule.zero_mem _
  · rw [Submodule.span_le]
    rintro _ ⟨⟨b, hbv⟩, hbu, rfl⟩
    refine Submodule.subset_span ⟨B.gen b u, ⟨⟨b, hbu, le_trans huv hbv.2⟩, rfl⟩, ?_⟩
    rw [B.fwdComp_gen huv hdir b, ite_eq_left ⟨hbu, hbv.2⟩, B.vertexBasis_apply]

/-- Image of `zigzagBwdComp` spanned by interval generators containing `[v, w]`. -/
theorem range_bwdComp_eq_span (B : ZigzagIntervalBasis M) {v w : Fin (L + 1)} (hvw : v ≤ w)
    (hdir : ∀ i : Fin L, v ≤ i.castSucc → i.succ ≤ w → dir i = false) :
    LinearMap.range (zigzagBwdComp M v w hvw hdir) =
      Submodule.span k
        ((B.vertexBasis v) ''
          {b : {b : Fin B.numBars // B.leftEnd b ≤ v ∧ v ≤ B.rightEnd b} |
            w ≤ B.rightEnd b.1}) := by
  let g := zigzagBwdComp M v w hvw hdir
  rw [LinearMap.range_eq_map, ← B.span_gen_eq_top w, Submodule.map_span]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨_, ⟨⟨b, _⟩, rfl⟩, rfl⟩
    dsimp [g]; rw [B.bwdComp_gen hvw hdir b]
    split_ifs with hbv
    · exact Submodule.subset_span ⟨⟨b, hbv.1, le_trans hvw hbv.2⟩, hbv.2, B.vertexBasis_apply v _⟩
    · exact Submodule.zero_mem _
  · rw [Submodule.span_le]
    rintro _ ⟨⟨b, hbv⟩, hbw, rfl⟩
    refine Submodule.subset_span ⟨B.gen b w, ⟨⟨b, le_trans hbv.1 hvw, hbw⟩, rfl⟩, ?_⟩
    rw [B.bwdComp_gen hvw hdir b, ite_eq_left ⟨hbv.1, hbw⟩, B.vertexBasis_apply]

private lemma finrank_span_basis_subset {ι : Type*} [Fintype ι] {V : Type u} [AddCommGroup V]
    [Module k V] (eb : Module.Basis ι k V) (S : Set ι) [DecidablePred (· ∈ S)] :
    Module.finrank k ↥(Submodule.span k (eb '' S)) = Fintype.card S := by
  have hEq : eb '' S = Set.range (eb ∘ (Subtype.val : S → ι)) := by ext x; simp
  rw [hEq, finrank_span_eq_card (eb.linearIndependent.comp Subtype.val Subtype.val_injective)]

/-- **Forward range readout**: along a forward-oriented segment `[u, v]`, the rank of
`zigzagFwdComp M u v huv hdir` equals the number of bars containing `[u, v]`. -/
theorem finrank_range_fwdComp (B : ZigzagIntervalBasis M) {u v : Fin (L + 1)} (huv : u ≤ v)
    (hdir : ∀ i : Fin L, u ≤ i.castSucc → i.succ ≤ v → dir i = true) :
    Module.finrank k ↥(LinearMap.range (zigzagFwdComp M u v huv hdir)) =
      (B.toMultiset.filter (fun pq ↦ pq.1 ≤ u ∧ v ≤ pq.2)).card := by
  rw [B.range_fwdComp_eq_span huv hdir, finrank_span_basis_subset, B.card_filter_toMultiset]
  exact Fintype.card_congr
    { toFun := fun x ↦ ⟨x.1.1, x.2, x.1.2.2⟩
      invFun := fun y ↦ ⟨⟨y.1, le_trans y.2.1 huv, y.2.2⟩, y.2.1⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

/-- **Forward kernel readout**: along a forward-oriented segment `[u, v]`, the nullity of
`zigzagFwdComp M u v huv hdir` equals the number of bars containing `u` with right
endpoint `< v`. -/
theorem finrank_ker_fwdComp (B : ZigzagIntervalBasis M) {u v : Fin (L + 1)} (huv : u ≤ v)
    (hdir : ∀ i : Fin L, u ≤ i.castSucc → i.succ ≤ v → dir i = true) :
    Module.finrank k ↥(LinearMap.ker (zigzagFwdComp M u v huv hdir)) =
      (B.toMultiset.filter (fun pq ↦ pq.1 ≤ u ∧ u ≤ pq.2 ∧ pq.2 < v)).card := by
  have : FiniteDimensional k (M.obj ((Paths.of (OrientedPathQuiver L dir)).obj ⟨u⟩)) :=
    (isFinDim_iff.mp B.isFinDim) _
  have hrn := LinearMap.finrank_range_add_finrank_ker (zigzagFwdComp M u v huv hdir)
  rw [B.finrank_range_fwdComp huv hdir, B.finrank_obj u,
    B.card_filter_toMultiset, B.card_filter_toMultiset] at hrn
  rw [B.card_filter_toMultiset]; dsimp only at hrn ⊢
  let S : Finset (Fin B.numBars) :=
    Finset.univ.filter (fun b ↦ B.leftEnd b ≤ u ∧ u ≤ B.rightEnd b)
  have hpart := Finset.card_filter_add_card_filter_not (s := S) (fun b ↦ v ≤ B.rightEnd b)
  have h1 : (S.filter (fun b ↦ v ≤ B.rightEnd b)).card =
       Fintype.card {b : Fin B.numBars // B.leftEnd b ≤ u ∧ v ≤ B.rightEnd b} := by
    refine (Fintype.card_of_subtype (S.filter (fun b ↦ v ≤ B.rightEnd b)) fun b ↦ ?_).symm
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨⟨h1, _⟩, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h3⟩ ↦ ⟨⟨h1, le_trans huv h3⟩, h3⟩⟩
  have h2 : (S.filter (fun b ↦ ¬ v ≤ B.rightEnd b)).card =
      Fintype.card {b : Fin B.numBars //
        B.leftEnd b ≤ u ∧ u ≤ B.rightEnd b ∧ B.rightEnd b < v} := by
    refine (Fintype.card_of_subtype (S.filter (fun b ↦ ¬ v ≤ B.rightEnd b)) fun b ↦ ?_).symm
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_le]; tauto
  have h3 : S.card = Fintype.card {b : Fin B.numBars // B.leftEnd b ≤ u ∧ u ≤ B.rightEnd b} :=
    (Fintype.card_of_subtype S fun _ ↦ Finset.mem_filter_univ _).symm
  omega

/-- **Backward range readout**: along a backward-oriented segment `[v, w]`, the rank of
`zigzagBwdComp M v w hvw hdir` equals the number of bars containing `[v, w]`. -/
theorem finrank_range_bwdComp (B : ZigzagIntervalBasis M) {v w : Fin (L + 1)} (hvw : v ≤ w)
    (hdir : ∀ i : Fin L, v ≤ i.castSucc → i.succ ≤ w → dir i = false) :
    Module.finrank k ↥(LinearMap.range (zigzagBwdComp M v w hvw hdir)) =
      (B.toMultiset.filter (fun pq ↦ pq.1 ≤ v ∧ w ≤ pq.2)).card := by
  rw [B.range_bwdComp_eq_span hvw hdir, finrank_span_basis_subset, B.card_filter_toMultiset]
  exact Fintype.card_congr
    { toFun := fun x ↦ ⟨x.1.1, x.1.2.1, x.2⟩
      invFun := fun y ↦ ⟨⟨y.1, y.2.1, le_trans hvw y.2.2⟩, y.2.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

/-- **Backward kernel readout**: along a backward-oriented segment `[v, w]`, the nullity of
`zigzagBwdComp M v w hvw hdir` equals the number of bars containing `w` with left endpoint `> v`. -/
theorem finrank_ker_bwdComp (B : ZigzagIntervalBasis M) {v w : Fin (L + 1)} (hvw : v ≤ w)
    (hdir : ∀ i : Fin L, v ≤ i.castSucc → i.succ ≤ w → dir i = false) :
    Module.finrank k ↥(LinearMap.ker (zigzagBwdComp M v w hvw hdir)) =
      (B.toMultiset.filter (fun pq ↦ v < pq.1 ∧ pq.1 ≤ w ∧ w ≤ pq.2)).card := by
  have : FiniteDimensional k (M.obj ((Paths.of (OrientedPathQuiver L dir)).obj ⟨w⟩)) :=
    (isFinDim_iff.mp B.isFinDim) _
  have hrn := LinearMap.finrank_range_add_finrank_ker (zigzagBwdComp M v w hvw hdir)
  rw [B.finrank_range_bwdComp hvw hdir, B.finrank_obj w,
    B.card_filter_toMultiset, B.card_filter_toMultiset] at hrn
  rw [B.card_filter_toMultiset]; dsimp only at hrn ⊢
  let S : Finset (Fin B.numBars) :=
    Finset.univ.filter (fun b ↦ B.leftEnd b ≤ w ∧ w ≤ B.rightEnd b)
  have hpart := Finset.card_filter_add_card_filter_not (s := S) (fun b ↦ B.leftEnd b ≤ v)
  have h1 : (S.filter (fun b ↦ B.leftEnd b ≤ v)).card =
      Fintype.card {b : Fin B.numBars // B.leftEnd b ≤ v ∧ w ≤ B.rightEnd b} := by
    refine (Fintype.card_of_subtype (S.filter (fun b ↦ B.leftEnd b ≤ v)) fun b ↦ ?_).symm
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨⟨_, h2⟩, h3⟩ ↦ ⟨h3, h2⟩, fun ⟨h3, h2⟩ ↦ ⟨⟨le_trans h3 hvw, h2⟩, h3⟩⟩
  have h2 : (S.filter (fun b ↦ ¬ B.leftEnd b ≤ v)).card =
      Fintype.card {b : Fin B.numBars //
        v < B.leftEnd b ∧ B.leftEnd b ≤ w ∧ w ≤ B.rightEnd b} := by
    refine (Fintype.card_of_subtype (S.filter (fun b ↦ ¬ B.leftEnd b ≤ v)) fun b ↦ ?_).symm
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_le]; tauto
  have h3 : S.card = Fintype.card {b : Fin B.numBars // B.leftEnd b ≤ w ∧ w ≤ B.rightEnd b} :=
    (Fintype.card_of_subtype S fun _ ↦ Finset.mem_filter_univ _).symm
  omega

/-- Intersection of spans of two subsets of a module basis equals the span of their intersection. -/
theorem span_basis_image_inf {ι : Type*} {V : Type u}
    [AddCommGroup V] [Module k V] (eb : Module.Basis ι k V) (S T : Set ι) :
    Submodule.span k (eb '' S) ⊓ Submodule.span k (eb '' T) =
      Submodule.span k (eb '' (S ∩ T)) := by
  classical
  apply le_antisymm
  · rintro x ⟨hxS, hxT⟩
    have hcoord_zero : ∀ {U : Set ι}, x ∈ Submodule.span k (eb '' U) →
        ∀ i : ι, i ∉ U → eb.repr x i = 0 := by
      intro U hxU i hiU
      refine Submodule.span_induction ?_ (by simp)
        (fun y z _ _ hy hz ↦ by simp [hy, hz])
        (fun c y _ hy ↦ by simp [hy]) hxU
      rintro _ ⟨j, hjU, rfl⟩
      by_cases hij : j = i
      · exact absurd (hij ▸ hjU) hiU
      · simp [Module.Basis.repr_self, hij]
    rw [← eb.linearCombination_repr x, Finsupp.linearCombination_apply]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    by_cases hi : i ∈ S ∩ T
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
    · have h0 : eb.repr x i = 0 := by
        by_cases hiS : i ∈ S
        · exact hcoord_zero hxT i fun hiT ↦ hi ⟨hiS, hiT⟩
        · exact hcoord_zero hxS i hiS
      simp [h0]
  · exact le_inf (Submodule.span_mono (Set.image_mono Set.inter_subset_left))
      (Submodule.span_mono (Set.image_mono Set.inter_subset_right))

/-- **Apex image-intersection readout**: at an apex `v` where `[u, v]` is forward-oriented and
`[v, w]` is backward-oriented, the dimension of the intersection of the incoming images from `u` and
`w` equals the number of bars spanning `[u, w]`. -/
theorem finrank_range_fwd_inf_range_bwd (B : ZigzagIntervalBasis M)
    {u v w : Fin (L + 1)} (huv : u ≤ v) (hvw : v ≤ w)
    (hf : ∀ i : Fin L, u ≤ i.castSucc → i.succ ≤ v → dir i = true)
    (hb : ∀ i : Fin L, v ≤ i.castSucc → i.succ ≤ w → dir i = false) :
    Module.finrank k
        ↥(LinearMap.range (zigzagFwdComp M u v huv hf) ⊓
            LinearMap.range (zigzagBwdComp M v w hvw hb)) =
      (B.toMultiset.filter (fun pq ↦ pq.1 ≤ u ∧ w ≤ pq.2)).card := by
  rw [B.range_fwdComp_eq_span huv hf, B.range_bwdComp_eq_span hvw hb, span_basis_image_inf]
  have hSet : ({b : {b : Fin B.numBars // B.leftEnd b ≤ v ∧ v ≤ B.rightEnd b} |
      B.leftEnd b.1 ≤ u} ∩ {b | w ≤ B.rightEnd b.1}) =
        {b | B.leftEnd b.1 ≤ u ∧ w ≤ B.rightEnd b.1} := rfl
  rw [hSet, finrank_span_basis_subset, B.card_filter_toMultiset]
  exact Fintype.card_congr
    { toFun := fun x ↦ ⟨x.1.1, x.2.1, x.2.2⟩
      invFun := fun y ↦ ⟨⟨y.1, le_trans y.2.1 huv, le_trans hvw y.2.2⟩, y.2.1, y.2.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

end ZigzagIntervalBasis

end Papers.arxiv_1904_02626
