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

public import Papers.arxiv_1904_02626.DiamondExactness
public import Papers.arxiv_1904_02626.ZigzagDecomposition

import Mathlib.LinearAlgebra.Dimension.LinearMap

/-!
# Mayer–Vietoris Diamond Flips for Zigzag Persistence Representations

This module formalizes the local Mayer–Vietoris diamond reflection (`ZigzagPeakDiamond`) between a
peak orientation and a valley orientation on `OrientedPathQuiver` and proves the rank,
kernel, and singleton-barcode multiplicity identities across the diamond flip
(`arXiv:1904.02626v2`, Subsections 2.1–2.2, Carlsson–de Silva–Morozov diamond principle).

## Main declarations

* `zigzagFlipDir`: orientation flip swapping consecutive edges `m.castSucc` and `m.succ` on
  `Fin (L + 2) → Bool`.
* `ZigzagPeakDiamond`: local Mayer–Vietoris diamond flip between a peak zigzag representation
  (`dir m.castSucc = true`, `dir m.succ = false`) and its reflected valley representation
  (`zigzagFlipDir dir m`), preserving outer arrows and vertex spaces via `MVDiamondExact`.
* `ZigzagPeakDiamond.finrank_apex_sum`,
  `ZigzagPeakDiamond.outer_fwdComp_finrank_eq`,
  `ZigzagPeakDiamond.outer_bwdComp_finrank_eq`,
  `ZigzagPeakDiamond.finrank_peak_inf_add_eq_valley_apex_inf`,
  `ZigzagPeakDiamond.finrank_ker_peakLeft_inf_add`,
  `ZigzagPeakDiamond.finrank_ker_peakRight_inf_add`,
  `ZigzagPeakDiamond.barcode_peak_singleton_eq_valley_singleton`,
  `ZigzagPeakDiamond.barcode_valley_singleton_eq_peak_singleton_succ`,
  `ZigzagPeakDiamond.barcode_count_containing_of_le_leftNb`,
  `ZigzagPeakDiamond.barcode_count_containing_of_rightNb_le`: rank, kernel, and barcode
  multiplicity correspondences under the diamond flip.

## Source correspondence

* `arXiv:1904.02626v2`, Subsections 2.1–2.2: Mayer–Vietoris diamond principle and zigzag
  persistence barcode correspondences.
-/

public noncomputable section

namespace Papers.arxiv_1904_02626

open CategoryTheory TauCeti
open scoped BigOperators

universe u

section ZigzagFlip

/-- Orientation profile obtained by flipping the consecutive edges `m.castSucc` and `m.succ` of a
zigzag quiver of length `L + 2`. -/
def zigzagFlipDir {L : ℕ} (dir : Fin (L + 2) → Bool) (m : Fin (L + 1)) : Fin (L + 2) → Bool :=
  fun i ↦ if i = m.castSucc then !(dir m.castSucc)
    else if i = m.succ then !(dir m.succ) else dir i

@[simp]
theorem zigzagFlipDir_self_castSucc {L : ℕ} (dir : Fin (L + 2) → Bool) (m : Fin (L + 1)) :
    zigzagFlipDir dir m m.castSucc = !(dir m.castSucc) := by
  simp [zigzagFlipDir]

@[simp]
theorem zigzagFlipDir_self_succ {L : ℕ} (dir : Fin (L + 2) → Bool) (m : Fin (L + 1)) :
    zigzagFlipDir dir m m.succ = !(dir m.succ) := by
  have hne : m.succ ≠ m.castSucc := ne_of_gt Fin.castSucc_lt_succ
  simp [zigzagFlipDir, hne]

@[simp]
theorem zigzagFlipDir_of_ne {L : ℕ} (dir : Fin (L + 2) → Bool) (m : Fin (L + 1))
    {i : Fin (L + 2)} (h1 : i ≠ m.castSucc) (h2 : i ≠ m.succ) :
    zigzagFlipDir dir m i = dir i := by
  simp [zigzagFlipDir, h1, h2]

@[simp]
theorem zigzagFlipDir_involutive {L : ℕ} (dir : Fin (L + 2) → Bool) (m : Fin (L + 1)) :
    zigzagFlipDir (zigzagFlipDir dir m) m = dir := by
  ext i
  by_cases h1 : i = m.castSucc
  · subst h1; simp
  · by_cases h2 : i = m.succ
    · subst h2; simp
    · simp [h1, h2]

private lemma castSucc_ne_m_of_lt {L : ℕ} {m : Fin (L + 1)} {i : Fin (L + 2)}
    (hi : i.succ ≤ m.castSucc.castSucc) : i ≠ m.castSucc ∧ i ≠ m.succ := by
  simp only [Fin.le_iff_val_le_val, Fin.val_castSucc, Fin.val_succ] at hi
  constructor <;> intro h <;> have := congrArg Fin.val h <;>
    simp only [Fin.val_castSucc, Fin.val_succ] at this <;> omega

private lemma succ_ne_m_of_gt {L : ℕ} {m : Fin (L + 1)} {i : Fin (L + 2)}
    (hi : m.succ.succ ≤ i.castSucc) : i ≠ m.castSucc ∧ i ≠ m.succ := by
  simp only [Fin.le_iff_val_le_val, Fin.val_castSucc, Fin.val_succ] at hi
  constructor <;> intro h <;> have := congrArg Fin.val h <;>
    simp only [Fin.val_castSucc, Fin.val_succ] at this <;> omega

/-- **Local Mayer–Vietoris diamond flip** around an interior vertex `v = m.castSucc.succ` of a
zigzag quiver of length `L + 2`:
- `peakRep r` is a `OrientedPathQuiver _ dir` representation with peak `m.castSucc.castSucc → v ←
  m.succ.succ` (`dir m.castSucc = true`, `dir m.succ = false`);
- `valleyRep r` is a `OrientedPathQuiver _ (zigzagFlipDir dir m)` representation with valley
  `m.castSucc.castSucc ← v → m.succ.succ`;
- all vertices `w ≠ v` carry identical vector spaces and all outer arrows `i ∉ {m.castSucc,
  m.succ}` carry identical linear maps;
- at each degree `r : ℤ`, the four diamond spaces `(valley(r, v), peak(r, m.castSucc.castSucc),
  peak(r, m.succ.succ), peak(r, v))` together with the connecting homomorphism into
  `valley(r - 1, v)` satisfy `MVDiamondExact`. -/
structure ZigzagPeakDiamond (k : Type u) [Field k] {L : ℕ}
    (dir : Fin (L + 2) → Bool) (m : Fin (L + 1)) where
  /-- Left arrow into the apex `m.castSucc.succ` points forward in `dir`. -/
  dir_left : dir m.castSucc = true
  /-- Right arrow into the apex `m.castSucc.succ` points backward in `dir`. -/
  dir_right : dir m.succ = false
  /-- Original `ℤ`-graded peak zigzag representation. -/
  peakRep : ℤ → QuiverRep.{u, 0, 0, u} k (OrientedPathQuiver _ dir)
  /-- Flipped `ℤ`-graded valley zigzag representation. -/
  valleyRep : ℤ → QuiverRep.{u, 0, 0, u} k (OrientedPathQuiver _ (zigzagFlipDir dir m))
  /-- Pointwise finite dimensionality of `peakRep r` for all `r : ℤ`. -/
  finDim_peak : ∀ r : ℤ, IsFinDim k (OrientedPathQuiver _ dir) (peakRep r)
  /-- Pointwise finite dimensionality of `valleyRep r` for all `r : ℤ`. -/
  finDim_valley : ∀ r : ℤ,
    IsFinDim k (OrientedPathQuiver _ (zigzagFlipDir dir m)) (valleyRep r)
  /-- Identification of vertex spaces away from the apex `m.castSucc.succ`. -/
  vertexEquiv : ∀ (r : ℤ) (w : Fin (L + 3)), w ≠ m.castSucc.succ →
    ((peakRep r).obj ((Paths.of (OrientedPathQuiver _ dir)).obj ⟨w⟩) : Type u) ≃ₗ[k]
      ((valleyRep r).obj ((Paths.of (OrientedPathQuiver _ (zigzagFlipDir dir m))).obj ⟨w⟩) : Type u)
  /-- Outer forward arrows commute with `vertexEquiv`. -/
  map_fwd_outer : ∀ (r : ℤ) (i : Fin (L + 2))
    (h1 : i ≠ m.castSucc) (h2 : i ≠ m.succ)
    (hi : dir i = true)
    (h1' : i.castSucc ≠ m.castSucc.succ) (h2' : i.succ ≠ m.castSucc.succ)
    (x : (peakRep r).obj ((Paths.of (OrientedPathQuiver _ dir)).obj ⟨i.castSucc⟩)),
    vertexEquiv r i.succ h2'
        (((peakRep r).map ((Paths.of (OrientedPathQuiver _ dir)).map
          (OrientedPathQuiver.forwardArrow i hi))).hom x) =
      ((valleyRep r).map ((Paths.of (OrientedPathQuiver _ (zigzagFlipDir dir m))).map
          (OrientedPathQuiver.forwardArrow i
            (by rw [zigzagFlipDir_of_ne dir m h1 h2]; exact hi)))).hom
        (vertexEquiv r i.castSucc h1' x)
  /-- Outer backward arrows commute with `vertexEquiv`. -/
  map_bwd_outer : ∀ (r : ℤ) (i : Fin (L + 2))
    (h1 : i ≠ m.castSucc) (h2 : i ≠ m.succ)
    (hi : dir i = false)
    (h1' : i.castSucc ≠ m.castSucc.succ) (h2' : i.succ ≠ m.castSucc.succ)
    (x : (peakRep r).obj ((Paths.of (OrientedPathQuiver _ dir)).obj ⟨i.succ⟩)),
    vertexEquiv r i.castSucc h1'
        (((peakRep r).map ((Paths.of (OrientedPathQuiver _ dir)).map
          (OrientedPathQuiver.backwardArrow i hi))).hom x) =
      ((valleyRep r).map ((Paths.of (OrientedPathQuiver _ (zigzagFlipDir dir m))).map
          (OrientedPathQuiver.backwardArrow i
            (by rw [zigzagFlipDir_of_ne dir m h1 h2]; exact hi)))).hom
        (vertexEquiv r i.succ h2' x)
  /-- Mayer–Vietoris connecting homomorphism from `peakRep r` at the apex to `valleyRep (r - 1)`
  at the apex. -/
  delta : ∀ r : ℤ,
    ((peakRep r).obj ((Paths.of (OrientedPathQuiver _ dir)).obj ⟨m.castSucc.succ⟩) : Type u) →ₗ[k]
      ((valleyRep (r - 1)).obj
        ((Paths.of (OrientedPathQuiver _ (zigzagFlipDir dir m))).obj ⟨m.castSucc.succ⟩) : Type u)
  /-- Six-term Mayer–Vietoris diamond exactness across degrees `r` and `r - 1`. -/
  diamondExact : ∀ r : ℤ,
    MVDiamondExact k
      (((valleyRep r).map ((Paths.of (OrientedPathQuiver _ (zigzagFlipDir dir m))).map
        (OrientedPathQuiver.backwardArrow m.castSucc (by simp [dir_left])))).hom)
      (((valleyRep r).map ((Paths.of (OrientedPathQuiver _ (zigzagFlipDir dir m))).map
        (OrientedPathQuiver.forwardArrow m.succ (by simp [dir_right])))).hom)
      (((peakRep r).map ((Paths.of (OrientedPathQuiver _ dir)).map
          (OrientedPathQuiver.forwardArrow m.castSucc dir_left))).hom.comp
        (vertexEquiv r m.castSucc.castSucc
          (ne_of_lt Fin.castSucc_lt_succ)).symm.toLinearMap)
      (((peakRep r).map ((Paths.of (OrientedPathQuiver _ dir)).map
          (OrientedPathQuiver.backwardArrow m.succ dir_right))).hom.comp
        (vertexEquiv r m.succ.succ
          (ne_of_gt (Fin.succ_lt_succ_iff.mpr Fin.castSucc_lt_succ))).symm.toLinearMap)
      (delta r)
      (((valleyRep (r - 1)).map ((Paths.of (OrientedPathQuiver _ (zigzagFlipDir dir m))).map
        (OrientedPathQuiver.backwardArrow m.castSucc (by simp [dir_left])))).hom)
      (((valleyRep (r - 1)).map ((Paths.of (OrientedPathQuiver _ (zigzagFlipDir dir m))).map
        (OrientedPathQuiver.forwardArrow m.succ (by simp [dir_right])))).hom)

namespace ZigzagPeakDiamond

variable {k : Type u} [Field k] {L : ℕ} {dir : Fin (L + 2) → Bool} {m : Fin (L + 1)}
  (D : ZigzagPeakDiamond k dir m)

private abbrev peakPt {dir : Fin (L + 2) → Bool} (w : Fin (L + 3)) :
    Paths (OrientedPathQuiver _ dir) :=
  (Paths.of (OrientedPathQuiver _ dir)).obj ⟨w⟩

private abbrev valleyPt {dir : Fin (L + 2) → Bool} {m : Fin (L + 1)} (w : Fin (L + 3)) :
    Paths (OrientedPathQuiver _ (zigzagFlipDir dir m)) :=
  (Paths.of (OrientedPathQuiver _ (zigzagFlipDir dir m))).obj ⟨w⟩

/-- Left neighbor vertex index `u₀ = m.castSucc.castSucc` around the apex `m.castSucc.succ`. -/
abbrev leftNb (m : Fin (L + 1)) : Fin (L + 3) := m.castSucc.castSucc

/-- Apex vertex index `v₀ = m.castSucc.succ`. -/
abbrev apex (m : Fin (L + 1)) : Fin (L + 3) := m.castSucc.succ

/-- Right neighbor vertex index `w₀ = m.succ.succ`. -/
abbrev rightNb (m : Fin (L + 1)) : Fin (L + 3) := m.succ.succ

lemma leftNb_lt_apex : leftNb m < apex m := Fin.castSucc_lt_succ
lemma apex_lt_rightNb : apex m < rightNb m := Fin.succ_lt_succ_iff.mpr Fin.castSucc_lt_succ
lemma leftNb_ne_apex : leftNb m ≠ apex m := ne_of_lt leftNb_lt_apex
lemma rightNb_ne_apex : rightNb m ≠ apex m := ne_of_gt apex_lt_rightNb

/-- Single-step forward map in `peakRep r` from `leftNb m` to `apex m`. -/
def peakLeftMap (r : ℤ) :
    ((D.peakRep r).obj ((Paths.of (OrientedPathQuiver _ dir)).obj ⟨leftNb m⟩) : Type u) →ₗ[k]
      ((D.peakRep r).obj ((Paths.of (OrientedPathQuiver _ dir)).obj ⟨apex m⟩) : Type u) :=
  ((D.peakRep r).map ((Paths.of (OrientedPathQuiver _ dir)).map
    (OrientedPathQuiver.forwardArrow m.castSucc D.dir_left))).hom

/-- Single-step backward map in `peakRep r` from `rightNb m` to `apex m`. -/
def peakRightMap (r : ℤ) :
    ((D.peakRep r).obj ((Paths.of (OrientedPathQuiver _ dir)).obj ⟨rightNb m⟩) : Type u) →ₗ[k]
      ((D.peakRep r).obj ((Paths.of (OrientedPathQuiver _ dir)).obj ⟨apex m⟩) : Type u) :=
  ((D.peakRep r).map ((Paths.of (OrientedPathQuiver _ dir)).map
    (OrientedPathQuiver.backwardArrow m.succ D.dir_right))).hom

/-- Single-step backward map in `valleyRep r` from `apex m` to `leftNb m`. -/
def valleyLeftMap (r : ℤ) :
    ((D.valleyRep r).obj ((Paths.of (OrientedPathQuiver _ (zigzagFlipDir dir m))).obj ⟨apex m⟩) :
        Type u) →ₗ[k]
      ((D.valleyRep r).obj
        ((Paths.of (OrientedPathQuiver _ (zigzagFlipDir dir m))).obj ⟨leftNb m⟩) : Type u) :=
  ((D.valleyRep r).map ((Paths.of (OrientedPathQuiver _ (zigzagFlipDir dir m))).map
    (OrientedPathQuiver.backwardArrow m.castSucc (by simp [D.dir_left])))).hom

/-- Single-step forward map in `valleyRep r` from `apex m` to `rightNb m`. -/
def valleyRightMap (r : ℤ) :
    ((D.valleyRep r).obj ((Paths.of (OrientedPathQuiver _ (zigzagFlipDir dir m))).obj ⟨apex m⟩) :
        Type u) →ₗ[k]
      ((D.valleyRep r).obj
        ((Paths.of (OrientedPathQuiver _ (zigzagFlipDir dir m))).obj ⟨rightNb m⟩) : Type u) :=
  ((D.valleyRep r).map ((Paths.of (OrientedPathQuiver _ (zigzagFlipDir dir m))).map
    (OrientedPathQuiver.forwardArrow m.succ (by simp [D.dir_right])))).hom

private lemma finiteDimensional_peak (r : ℤ) (w : Fin (L + 3)) :
    FiniteDimensional k ((D.peakRep r).obj ((Paths.of (OrientedPathQuiver _ dir)).obj ⟨w⟩)) :=
  (TauCeti.isFinDim_iff.mp (D.finDim_peak r)) _

private lemma finiteDimensional_valley (r : ℤ) (w : Fin (L + 3)) :
    FiniteDimensional k
      ((D.valleyRep r).obj
        ((Paths.of (OrientedPathQuiver _ (zigzagFlipDir dir m))).obj ⟨w⟩)) :=
  (TauCeti.isFinDim_iff.mp (D.finDim_valley r)) _

/-- **Vertex dimension identity at every non-apex vertex**: `peakRep r` and `valleyRep r` have
identical vertex dimensions away from `apex m`. -/
theorem finrank_peak_eq_valley_of_ne (r : ℤ) {w : Fin (L + 3)} (hw : w ≠ apex m) :
    Module.finrank k ((D.peakRep r).obj ((Paths.of (OrientedPathQuiver _ dir)).obj ⟨w⟩)) =
      Module.finrank k
        ((D.valleyRep r).obj ((Paths.of (OrientedPathQuiver _ (zigzagFlipDir dir m))).obj ⟨w⟩)) :=
  (D.vertexEquiv r w hw).finrank_eq

/-- **Diamond alternating-sum identity on vertex dimensions**:
`dim (valley(r, v₀)) + dim (peak(r, v₀)) =
  dim (peak(r, u₀)) + dim (peak(r, w₀)) + dim (ker vLeft_r ⊓ ker vRight_r) +
    dim (ker vLeft_{r-1} ⊓ ker vRight_{r-1})`. -/
theorem finrank_apex_sum (r : ℤ) :
    Module.finrank k
        ((D.valleyRep r).obj
          ((Paths.of (OrientedPathQuiver _ (zigzagFlipDir dir m))).obj ⟨apex m⟩)) +
        Module.finrank k ((D.peakRep r).obj ((Paths.of (OrientedPathQuiver _ dir)).obj ⟨apex m⟩)) =
      Module.finrank k ((D.peakRep r).obj ((Paths.of (OrientedPathQuiver _ dir)).obj ⟨leftNb m⟩)) +
        Module.finrank k
          ((D.peakRep r).obj ((Paths.of (OrientedPathQuiver _ dir)).obj ⟨rightNb m⟩)) +
        Module.finrank k ↥(LinearMap.ker (D.valleyLeftMap r) ⊓
          LinearMap.ker (D.valleyRightMap r)) +
        Module.finrank k ↥(LinearMap.ker (D.valleyLeftMap (r - 1)) ⊓
          LinearMap.ker (D.valleyRightMap (r - 1))) := by
  have := D.finiteDimensional_valley r (apex m)
  have := D.finiteDimensional_valley r (leftNb m)
  have := D.finiteDimensional_valley r (rightNb m)
  have := D.finiteDimensional_peak r (apex m)
  have h := (D.diamondExact r).finrank_A_add_finrank_W
  rw [← D.finrank_peak_eq_valley_of_ne r leftNb_ne_apex,
    ← D.finrank_peak_eq_valley_of_ne r rightNb_ne_apex] at h
  exact h

private lemma vertexEquiv_fwdComp_step (r : ℤ) {u : Fin (L + 3)} {i : Fin (L + 2)}
    (huv : u ≤ i.succ) (hui : u ≠ i.succ)
    (hdir : ∀ j : Fin (L + 2), u ≤ j.castSucc → j.succ ≤ i.succ → dir j = true)
    (hdir' : ∀ j : Fin (L + 2), u ≤ j.castSucc → j.succ ≤ i.succ →
      zigzagFlipDir dir m j = true)
    (h1 : i ≠ m.castSucc) (h2 : i ≠ m.succ)
    (hne_i : i.castSucc ≠ apex m) (hne_s : i.succ ≠ apex m) (hne_u : u ≠ apex m)
    (x : (D.peakRep r).obj ((Paths.of (OrientedPathQuiver _ dir)).obj ⟨u⟩))
    (ih : ∀ (huv' : u ≤ i.castSucc)
        (hp : ∀ j : Fin (L + 2), u ≤ j.castSucc → j.succ ≤ i.castSucc → dir j = true)
        (hp' : ∀ j : Fin (L + 2), u ≤ j.castSucc → j.succ ≤ i.castSucc →
          zigzagFlipDir dir m j = true),
        D.vertexEquiv r i.castSucc hne_i
          (zigzagFwdComp (D.peakRep r) u i.castSucc huv' hp x) =
        zigzagFwdComp (D.valleyRep r) u i.castSucc huv' hp' (D.vertexEquiv r u hne_u x)) :
    D.vertexEquiv r i.succ hne_s (zigzagFwdComp (D.peakRep r) u i.succ huv hdir x) =
      zigzagFwdComp (D.valleyRep r) u i.succ huv hdir' (D.vertexEquiv r u hne_u x) := by
  have hui' : u ≤ i.castSucc := by
    have : u.val ≠ i.val + 1 := fun hval ↦ hui (Fin.ext hval)
    simp only [Fin.le_iff_val_le_val, Fin.val_castSucc, Fin.val_succ] at huv ⊢; omega
  have hi : dir i = true := hdir i hui' le_rfl
  have hi' : zigzagFlipDir dir m i = true := by rw [zigzagFlipDir_of_ne dir m h1 h2]; exact hi
  have hp : ∀ j : Fin (L + 2), u ≤ j.castSucc → j.succ ≤ i.castSucc → dir j = true :=
    fun j hju hji ↦ hdir j hju (le_trans hji (le_of_lt Fin.castSucc_lt_succ))
  have hp' : ∀ j : Fin (L + 2), u ≤ j.castSucc → j.succ ≤ i.castSucc →
      zigzagFlipDir dir m j = true :=
    fun j hju hji ↦ hdir' j hju (le_trans hji (le_of_lt Fin.castSucc_lt_succ))
  have hs1 := LinearMap.congr_fun (zigzagFwdComp_succ (D.peakRep r) huv hui' hi hdir hp) x
  have hs2 := LinearMap.congr_fun (zigzagFwdComp_succ (D.valleyRep r) huv hui' hi' hdir' hp')
    (D.vertexEquiv r u hne_u x)
  rw [hs1, hs2, LinearMap.comp_apply, LinearMap.comp_apply,
    D.map_fwd_outer r i h1 h2 hi hne_i hne_s, ih hui' hp hp']

private lemma vertexEquiv_bwdComp_step (r : ℤ) {u : Fin (L + 3)} {i : Fin (L + 2)}
    (huv : u ≤ i.succ) (hui : u ≠ i.succ)
    (hdir : ∀ j : Fin (L + 2), u ≤ j.castSucc → j.succ ≤ i.succ → dir j = false)
    (hdir' : ∀ j : Fin (L + 2), u ≤ j.castSucc → j.succ ≤ i.succ →
      zigzagFlipDir dir m j = false)
    (h1 : i ≠ m.castSucc) (h2 : i ≠ m.succ)
    (hne_i : i.castSucc ≠ apex m) (hne_s : i.succ ≠ apex m) (hne_u : u ≠ apex m)
    (x : (D.peakRep r).obj ((Paths.of (OrientedPathQuiver _ dir)).obj ⟨i.succ⟩))
    (ih : ∀ (huv' : u ≤ i.castSucc)
        (hp : ∀ j : Fin (L + 2), u ≤ j.castSucc → j.succ ≤ i.castSucc → dir j = false)
        (hp' : ∀ j : Fin (L + 2), u ≤ j.castSucc → j.succ ≤ i.castSucc →
          zigzagFlipDir dir m j = false)
        (y : (D.peakRep r).obj ((Paths.of (OrientedPathQuiver _ dir)).obj ⟨i.castSucc⟩)),
        D.vertexEquiv r u hne_u (zigzagBwdComp (D.peakRep r) u i.castSucc huv' hp y) =
        zigzagBwdComp (D.valleyRep r) u i.castSucc huv' hp'
          (D.vertexEquiv r i.castSucc hne_i y)) :
    D.vertexEquiv r u hne_u (zigzagBwdComp (D.peakRep r) u i.succ huv hdir x) =
      zigzagBwdComp (D.valleyRep r) u i.succ huv hdir' (D.vertexEquiv r i.succ hne_s x) := by
  have hui' : u ≤ i.castSucc := by
    have : u.val ≠ i.val + 1 := fun hval ↦ hui (Fin.ext hval)
    simp only [Fin.le_iff_val_le_val, Fin.val_castSucc, Fin.val_succ] at huv ⊢; omega
  have hi : dir i = false := hdir i hui' le_rfl
  have hi' : zigzagFlipDir dir m i = false := by rw [zigzagFlipDir_of_ne dir m h1 h2]; exact hi
  have hp : ∀ j : Fin (L + 2), u ≤ j.castSucc → j.succ ≤ i.castSucc → dir j = false :=
    fun j hju hji ↦ hdir j hju (le_trans hji (le_of_lt Fin.castSucc_lt_succ))
  have hp' : ∀ j : Fin (L + 2), u ≤ j.castSucc → j.succ ≤ i.castSucc →
      zigzagFlipDir dir m j = false :=
    fun j hju hji ↦ hdir' j hju (le_trans hji (le_of_lt Fin.castSucc_lt_succ))
  have hs1 := LinearMap.congr_fun (zigzagBwdComp_succ (D.peakRep r) huv hui' hi hdir hp) x
  have hs2 := LinearMap.congr_fun (zigzagBwdComp_succ (D.valleyRep r) huv hui' hi' hdir' hp')
    (D.vertexEquiv r i.succ hne_s x)
  rw [hs1, hs2, LinearMap.comp_apply, LinearMap.comp_apply,
    ← D.map_bwd_outer r i h1 h2 hi hne_i hne_s x, ih hui' hp hp' _]

/-- **Outer forward composite compatibility**: along any forward-oriented segment `[u, v]` lying
strictly left of `apex m` (`v ≤ leftNb m`), `vertexEquiv` conjugates `zigzagFwdComp (D.peakRep r)`
to `zigzagFwdComp (D.valleyRep r)`. -/
theorem vertexEquiv_fwdComp_of_le_leftNb (r : ℤ) {u v : Fin (L + 3)} (huv : u ≤ v)
    (hv : v ≤ leftNb m)
    (hdir : ∀ i : Fin (L + 2), u ≤ i.castSucc → i.succ ≤ v → dir i = true)
    (hdir' : ∀ i : Fin (L + 2), u ≤ i.castSucc → i.succ ≤ v →
      zigzagFlipDir dir m i = true)
    (x : (D.peakRep r).obj ((Paths.of (OrientedPathQuiver _ dir)).obj ⟨u⟩)) :
    D.vertexEquiv r v (ne_of_lt (lt_of_le_of_lt hv leftNb_lt_apex))
        (zigzagFwdComp (D.peakRep r) u v huv hdir x) =
      zigzagFwdComp (D.valleyRep r) u v huv hdir'
        (D.vertexEquiv r u (ne_of_lt (lt_of_le_of_lt (le_trans huv hv) leftNb_lt_apex)) x) := by
  induction v using Fin.induction with
  | zero =>
    cases le_antisymm huv (Fin.zero_le u)
    rw [zigzagFwdComp_refl, zigzagFwdComp_refl, LinearMap.id_apply, LinearMap.id_apply]
  | succ i ih =>
    by_cases hui : u = i.succ
    · subst hui; rw [zigzagFwdComp_refl, zigzagFwdComp_refl, LinearMap.id_apply, LinearMap.id_apply]
    · have ⟨h1, h2⟩ := castSucc_ne_m_of_lt hv
      have hi_cast_le : i.castSucc ≤ leftNb m := le_trans (le_of_lt Fin.castSucc_lt_succ) hv
      exact vertexEquiv_fwdComp_step D r huv hui hdir hdir' h1 h2
        (ne_of_lt (lt_of_le_of_lt hi_cast_le leftNb_lt_apex))
        (ne_of_lt (lt_of_le_of_lt hv leftNb_lt_apex))
        (ne_of_lt (lt_of_le_of_lt (le_trans huv hv) leftNb_lt_apex)) x
        (fun huv' hp hp' ↦ ih huv' hi_cast_le hp hp')

/-- **Outer backward composite compatibility** strictly left of `apex m` (`v ≤ leftNb m`). -/
theorem vertexEquiv_bwdComp_of_le_leftNb (r : ℤ) {u v : Fin (L + 3)} (huv : u ≤ v)
    (hv : v ≤ leftNb m)
    (hdir : ∀ i : Fin (L + 2), u ≤ i.castSucc → i.succ ≤ v → dir i = false)
    (hdir' : ∀ i : Fin (L + 2), u ≤ i.castSucc → i.succ ≤ v →
      zigzagFlipDir dir m i = false)
    (x : (D.peakRep r).obj ((Paths.of (OrientedPathQuiver _ dir)).obj ⟨v⟩)) :
    D.vertexEquiv r u (ne_of_lt (lt_of_le_of_lt (le_trans huv hv) leftNb_lt_apex))
        (zigzagBwdComp (D.peakRep r) u v huv hdir x) =
      zigzagBwdComp (D.valleyRep r) u v huv hdir'
        (D.vertexEquiv r v (ne_of_lt (lt_of_le_of_lt hv leftNb_lt_apex)) x) := by
  induction v using Fin.induction with
  | zero =>
    cases le_antisymm huv (Fin.zero_le u)
    rw [zigzagBwdComp_refl, zigzagBwdComp_refl, LinearMap.id_apply, LinearMap.id_apply]
  | succ i ih =>
    by_cases hui : u = i.succ
    · subst hui; rw [zigzagBwdComp_refl, zigzagBwdComp_refl, LinearMap.id_apply, LinearMap.id_apply]
    · have ⟨h1, h2⟩ := castSucc_ne_m_of_lt hv
      have hi_cast_le : i.castSucc ≤ leftNb m := le_trans (le_of_lt Fin.castSucc_lt_succ) hv
      exact vertexEquiv_bwdComp_step D r huv hui hdir hdir' h1 h2
        (ne_of_lt (lt_of_le_of_lt hi_cast_le leftNb_lt_apex))
        (ne_of_lt (lt_of_le_of_lt hv leftNb_lt_apex))
        (ne_of_lt (lt_of_le_of_lt (le_trans huv hv) leftNb_lt_apex)) x
        (fun huv' hp hp' y ↦ ih huv' hi_cast_le hp hp' y)

/-- **Outer forward composite compatibility** strictly right of `apex m` (`rightNb m ≤ u`). -/
theorem vertexEquiv_fwdComp_of_rightNb_le (r : ℤ) {u v : Fin (L + 3)} (huv : u ≤ v)
    (hu : rightNb m ≤ u)
    (hdir : ∀ i : Fin (L + 2), u ≤ i.castSucc → i.succ ≤ v → dir i = true)
    (hdir' : ∀ i : Fin (L + 2), u ≤ i.castSucc → i.succ ≤ v →
      zigzagFlipDir dir m i = true)
    (x : (D.peakRep r).obj ((Paths.of (OrientedPathQuiver _ dir)).obj ⟨u⟩)) :
    D.vertexEquiv r v (ne_of_gt (lt_of_lt_of_le apex_lt_rightNb (le_trans hu huv)))
        (zigzagFwdComp (D.peakRep r) u v huv hdir x) =
      zigzagFwdComp (D.valleyRep r) u v huv hdir'
        (D.vertexEquiv r u (ne_of_gt (lt_of_lt_of_le apex_lt_rightNb hu)) x) := by
  induction v using Fin.induction with
  | zero =>
    cases le_antisymm huv (Fin.zero_le u)
    rw [zigzagFwdComp_refl, zigzagFwdComp_refl, LinearMap.id_apply, LinearMap.id_apply]
  | succ i ih =>
    by_cases hui : u = i.succ
    · subst hui; rw [zigzagFwdComp_refl, zigzagFwdComp_refl, LinearMap.id_apply, LinearMap.id_apply]
    · have hui' : u ≤ i.castSucc := by
        have : u.val ≠ i.val + 1 := fun hval ↦ hui (Fin.ext hval)
        simp only [Fin.le_iff_val_le_val, Fin.val_castSucc, Fin.val_succ] at huv ⊢; omega
      have ⟨h1, h2⟩ := succ_ne_m_of_gt (le_trans hu hui')
      exact vertexEquiv_fwdComp_step D r huv hui hdir hdir' h1 h2
        (ne_of_gt (lt_of_lt_of_le apex_lt_rightNb (le_trans hu hui')))
        (ne_of_gt (lt_of_lt_of_le apex_lt_rightNb (le_trans hu huv)))
        (ne_of_gt (lt_of_lt_of_le apex_lt_rightNb hu)) x
        (fun huv' hp hp' ↦ ih huv' hp hp')

/-- **Outer backward composite compatibility** strictly right of `apex m` (`rightNb m ≤ u`). -/
theorem vertexEquiv_bwdComp_of_rightNb_le (r : ℤ) {u v : Fin (L + 3)} (huv : u ≤ v)
    (hu : rightNb m ≤ u)
    (hdir : ∀ i : Fin (L + 2), u ≤ i.castSucc → i.succ ≤ v → dir i = false)
    (hdir' : ∀ i : Fin (L + 2), u ≤ i.castSucc → i.succ ≤ v →
      zigzagFlipDir dir m i = false)
    (x : (D.peakRep r).obj ((Paths.of (OrientedPathQuiver _ dir)).obj ⟨v⟩)) :
    D.vertexEquiv r u (ne_of_gt (lt_of_lt_of_le apex_lt_rightNb hu))
        (zigzagBwdComp (D.peakRep r) u v huv hdir x) =
      zigzagBwdComp (D.valleyRep r) u v huv hdir'
        (D.vertexEquiv r v (ne_of_gt (lt_of_lt_of_le apex_lt_rightNb (le_trans hu huv))) x) := by
  induction v using Fin.induction with
  | zero =>
    cases le_antisymm huv (Fin.zero_le u)
    rw [zigzagBwdComp_refl, zigzagBwdComp_refl, LinearMap.id_apply, LinearMap.id_apply]
  | succ i ih =>
    by_cases hui : u = i.succ
    · subst hui; rw [zigzagBwdComp_refl, zigzagBwdComp_refl, LinearMap.id_apply, LinearMap.id_apply]
    · have hui' : u ≤ i.castSucc := by
        have : u.val ≠ i.val + 1 := fun hval ↦ hui (Fin.ext hval)
        simp only [Fin.le_iff_val_le_val, Fin.val_castSucc, Fin.val_succ] at huv ⊢; omega
      have ⟨h1, h2⟩ := succ_ne_m_of_gt (le_trans hu hui')
      exact vertexEquiv_bwdComp_step D r huv hui hdir hdir' h1 h2
        (ne_of_gt (lt_of_lt_of_le apex_lt_rightNb (le_trans hu hui')))
        (ne_of_gt (lt_of_lt_of_le apex_lt_rightNb (le_trans hu huv)))
        (ne_of_gt (lt_of_lt_of_le apex_lt_rightNb hu)) x
        (fun huv' hp hp' y ↦ ih huv' hp hp' y)

private lemma conjugated_finrank_eq {U₁ V₁ U₂ V₂ : Type u}
    [AddCommGroup U₁] [Module k U₁] [AddCommGroup V₁] [Module k V₁]
    [AddCommGroup U₂] [Module k U₂] [AddCommGroup V₂] [Module k V₂]
    (eU : U₁ ≃ₗ[k] U₂) (eV : V₁ ≃ₗ[k] V₂) (f : U₁ →ₗ[k] V₁) (g : U₂ →ₗ[k] V₂)
    (hconj : eV.toLinearMap.comp f = g.comp eU.toLinearMap) :
    Module.finrank k ↥(LinearMap.range f) = Module.finrank k ↥(LinearMap.range g) ∧
      Module.finrank k ↥(LinearMap.ker f) = Module.finrank k ↥(LinearMap.ker g) := by
  have hrange : LinearMap.range g = (LinearMap.range f).map eV.toLinearMap := by
    rw [← LinearMap.range_comp_of_range_eq_top g (LinearEquiv.range eU), ← hconj,
      LinearMap.range_comp]
  have hker : LinearMap.ker g = (LinearMap.ker f).map eU.toLinearMap := by
    ext y
    simp only [LinearMap.mem_ker, Submodule.mem_map, LinearEquiv.coe_toLinearMap]
    constructor
    · intro hy
      refine ⟨eU.symm y, ?_, eU.apply_symm_apply y⟩
      have h := LinearMap.congr_fun hconj (eU.symm y)
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        LinearEquiv.apply_symm_apply, hy] at h
      exact eV.injective (h.trans (map_zero _).symm)
    · rintro ⟨x, hx, rfl⟩
      have h := LinearMap.congr_fun hconj x
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hx, map_zero] at h
      exact h.symm
  exact ⟨hrange ▸ (eV.submoduleMap _).finrank_eq, hker ▸ (eU.submoduleMap _).finrank_eq⟩

private lemma outer_endpoints_ne_apex {u v : Fin (L + 3)} (huv : u ≤ v)
    (houter : v ≤ leftNb m ∨ rightNb m ≤ u) : u ≠ apex m ∧ v ≠ apex m := by
  rcases houter with hv | hu
  · exact ⟨ne_of_lt (lt_of_le_of_lt (le_trans huv hv) leftNb_lt_apex),
      ne_of_lt (lt_of_le_of_lt hv leftNb_lt_apex)⟩
  · exact ⟨ne_of_gt (lt_of_lt_of_le apex_lt_rightNb hu),
      ne_of_gt (lt_of_lt_of_le apex_lt_rightNb (le_trans hu huv))⟩

/-- **Barcode preservation outside the diamond neighborhood**: for any endpoints `(p, q)` whose
interval `[p, q]` does not intersect the diamond interior `{apex m}` or the adjacent flipped edges
(specifically `q ≤ leftNb m` or `rightNb m ≤ p`), any outer forward/backward composite on
`[p, q]` has identical rank and nullity in `peakRep r` and `valleyRep r`. -/
theorem outer_fwdComp_finrank_eq (r : ℤ) {u v : Fin (L + 3)} (huv : u ≤ v)
    (houter : v ≤ leftNb m ∨ rightNb m ≤ u)
    (hdir : ∀ i : Fin (L + 2), u ≤ i.castSucc → i.succ ≤ v → dir i = true)
    (hdir' : ∀ i : Fin (L + 2), u ≤ i.castSucc → i.succ ≤ v →
      zigzagFlipDir dir m i = true) :
    Module.finrank k ↥(LinearMap.range (zigzagFwdComp (D.peakRep r) u v huv hdir)) =
        Module.finrank k ↥(LinearMap.range (zigzagFwdComp (D.valleyRep r) u v huv hdir')) ∧
      Module.finrank k ↥(LinearMap.ker (zigzagFwdComp (D.peakRep r) u v huv hdir)) =
        Module.finrank k ↥(LinearMap.ker (zigzagFwdComp (D.valleyRep r) u v huv hdir')) := by
  have ⟨hu_ne, hv_ne⟩ := outer_endpoints_ne_apex huv houter
  refine conjugated_finrank_eq (D.vertexEquiv r u hu_ne) (D.vertexEquiv r v hv_ne) _ _ ?_
  ext x
  rcases houter with hv | hu
  · exact D.vertexEquiv_fwdComp_of_le_leftNb r huv hv hdir hdir' x
  · exact D.vertexEquiv_fwdComp_of_rightNb_le r huv hu hdir hdir' x

/-- **Outer backward composite rank and nullity equality** away from `{apex m}`. -/
theorem outer_bwdComp_finrank_eq (r : ℤ) {u v : Fin (L + 3)} (huv : u ≤ v)
    (houter : v ≤ leftNb m ∨ rightNb m ≤ u)
    (hdir : ∀ i : Fin (L + 2), u ≤ i.castSucc → i.succ ≤ v → dir i = false)
    (hdir' : ∀ i : Fin (L + 2), u ≤ i.castSucc → i.succ ≤ v →
      zigzagFlipDir dir m i = false) :
    Module.finrank k ↥(LinearMap.range (zigzagBwdComp (D.peakRep r) u v huv hdir)) =
        Module.finrank k ↥(LinearMap.range (zigzagBwdComp (D.valleyRep r) u v huv hdir')) ∧
      Module.finrank k ↥(LinearMap.ker (zigzagBwdComp (D.peakRep r) u v huv hdir)) =
        Module.finrank k ↥(LinearMap.ker (zigzagBwdComp (D.valleyRep r) u v huv hdir')) := by
  have ⟨hu_ne, hv_ne⟩ := outer_endpoints_ne_apex huv houter
  refine conjugated_finrank_eq (D.vertexEquiv r v hv_ne) (D.vertexEquiv r u hu_ne) _ _ ?_
  ext x
  rcases houter with hv | hu
  · exact D.vertexEquiv_bwdComp_of_le_leftNb r huv hv hdir hdir' x
  · exact D.vertexEquiv_bwdComp_of_rightNb_le r huv hu hdir hdir' x

/-- **Span-through-diamond rank equality (closed bars spanning `[leftNb m, rightNb m]`)**:
for any submodules `SU` at `leftNb m` and `SV` at `rightNb m` identified via `vertexEquiv`,
the intersection of images at the peak apex in `peakRep r` plus the nullity of
`(peakLeftMap r ∘ valleyLeftMap r)` on `SU ∩ SV` equals the dimension of `SU ∩ SV` in
`valleyRep r` at the valley apex. -/
theorem finrank_peak_inf_add_eq_valley_apex_inf (r : ℤ)
    (SU : Submodule k ((D.peakRep r).obj ((Paths.of (OrientedPathQuiver _ dir)).obj ⟨leftNb m⟩)))
    (SV : Submodule k ((D.peakRep r).obj ((Paths.of (OrientedPathQuiver _ dir)).obj ⟨rightNb m⟩))) :
    Module.finrank k ↥(SU.map (D.peakLeftMap r) ⊓ SV.map (D.peakRightMap r)) +
        Module.finrank k ↥(LinearMap.ker
            ((D.peakLeftMap r).comp
              ((D.vertexEquiv r (leftNb m) leftNb_ne_apex).symm.toLinearMap.comp
                (D.valleyLeftMap r))) ⊓
          ((SU.map (D.vertexEquiv r (leftNb m) leftNb_ne_apex).toLinearMap).comap
              (D.valleyLeftMap r) ⊓
            (SV.map (D.vertexEquiv r (rightNb m) rightNb_ne_apex).toLinearMap).comap
              (D.valleyRightMap r))) =
      Module.finrank k
        ↥((SU.map (D.vertexEquiv r (leftNb m) leftNb_ne_apex).toLinearMap).comap
            (D.valleyLeftMap r) ⊓
          (SV.map (D.vertexEquiv r (rightNb m) rightNb_ne_apex).toLinearMap).comap
            (D.valleyRightMap r)) := by
  have := D.finiteDimensional_valley r (apex m)
  let eU := D.vertexEquiv r (leftNb m) leftNb_ne_apex
  let eV := D.vertexEquiv r (rightNb m) rightNb_ne_apex
  have h1 : SU.map (D.peakLeftMap r) =
      (SU.map eU.toLinearMap).map ((D.peakLeftMap r).comp eU.symm.toLinearMap) := by
    ext w
    simp only [Submodule.mem_map, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨eU u, ⟨u, hu, rfl⟩, by simp [eU]⟩
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      exact ⟨u, hu, by simp [eU]⟩
  have h2 : SV.map (D.peakRightMap r) =
      (SV.map eV.toLinearMap).map ((D.peakRightMap r).comp eV.symm.toLinearMap) := by
    ext w
    simp only [Submodule.mem_map, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨eV v, ⟨v, hv, rfl⟩, by simp [eV]⟩
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨v, hv, by simp [eV]⟩
  rw [h1, h2]
  exact (D.diamondExact r).finrank_map_jU_inf_map_jV (SU.map eU.toLinearMap) (SV.map eV.toLinearMap)

/-- **Closed-open / left-death kernel identity across the diamond**:
for any submodule `TU` at `leftNb m` (such as the incoming image from an earlier vertex),
the dimension of vectors in `TU` killed by `peakLeftMap r` plus the diamond pure-valley multiplicity
`dim (ker valleyLeft_r ⊓ ker valleyRight_r)` equals the dimension of vectors at the valley apex
mapped into `TU` on the left and killed by `valleyRightMap r`. -/
theorem finrank_ker_peakLeft_inf_add (r : ℤ)
    (TU : Submodule k ((D.peakRep r).obj ((Paths.of (OrientedPathQuiver _ dir)).obj ⟨leftNb m⟩))) :
    Module.finrank k ↥(LinearMap.ker (D.peakLeftMap r) ⊓ TU) +
        Module.finrank k ↥(LinearMap.ker (D.valleyLeftMap r) ⊓
          LinearMap.ker (D.valleyRightMap r)) =
      Module.finrank k ↥(LinearMap.ker (D.valleyRightMap r) ⊓
        (TU.map (D.vertexEquiv r (leftNb m) leftNb_ne_apex).toLinearMap).comap
          (D.valleyLeftMap r)) := by
  have := D.finiteDimensional_valley r (apex m)
  have := D.finiteDimensional_valley r (leftNb m)
  let eU := D.vertexEquiv r (leftNb m) leftNb_ne_apex
  have hEq : Module.finrank k ↥(LinearMap.ker (D.peakLeftMap r) ⊓ TU) =
      Module.finrank k ↥(LinearMap.ker ((D.peakLeftMap r).comp eU.symm.toLinearMap) ⊓
        TU.map eU.toLinearMap) := by
    refine LinearEquiv.finrank_eq
      { toFun := fun u ↦ ⟨eU u.1,
          by simpa [eU] using u.2.1, ⟨u.1, u.2.2, rfl⟩⟩
        invFun := fun u' ↦ ⟨eU.symm u'.1,
          u'.2.1, by
            rcases u'.2.2 with ⟨u, hu, hu'⟩
            change eU.symm u'.1 ∈ TU
            rw [← hu']
            simpa using hu⟩
        left_inv := fun u ↦ Subtype.ext (eU.symm_apply_apply u.1)
        right_inv := fun u' ↦ Subtype.ext (eU.apply_symm_apply u'.1)
        map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
        map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) }
  rw [hEq]
  exact (D.diamondExact r).finrank_ker_jU_inf_add (TU.map eU.toLinearMap)

/-- **Open-closed / right-death kernel identity across the diamond**:
symmetric identity for `peakRightMap r` and any submodule `TV` at `rightNb m`. -/
theorem finrank_ker_peakRight_inf_add (r : ℤ)
    (TV : Submodule k ((D.peakRep r).obj ((Paths.of (OrientedPathQuiver _ dir)).obj ⟨rightNb m⟩))) :
    Module.finrank k ↥(LinearMap.ker (D.peakRightMap r) ⊓ TV) +
        Module.finrank k ↥(LinearMap.ker (D.valleyLeftMap r) ⊓
          LinearMap.ker (D.valleyRightMap r)) =
      Module.finrank k ↥(LinearMap.ker (D.valleyLeftMap r) ⊓
        (TV.map (D.vertexEquiv r (rightNb m) rightNb_ne_apex).toLinearMap).comap
          (D.valleyRightMap r)) := by
  have := D.finiteDimensional_valley r (apex m)
  have := D.finiteDimensional_valley r (rightNb m)
  let eV := D.vertexEquiv r (rightNb m) rightNb_ne_apex
  have hEq : Module.finrank k ↥(LinearMap.ker (D.peakRightMap r) ⊓ TV) =
      Module.finrank k ↥(LinearMap.ker ((D.peakRightMap r).comp eV.symm.toLinearMap) ⊓
        TV.map eV.toLinearMap) := by
    refine LinearEquiv.finrank_eq
      { toFun := fun v ↦ ⟨eV v.1,
          by simpa [eV] using v.2.1, ⟨v.1, v.2.2, rfl⟩⟩
        invFun := fun v' ↦ ⟨eV.symm v'.1,
          v'.2.1, by
            rcases v'.2.2 with ⟨v, hv, hv'⟩
            change eV.symm v'.1 ∈ TV
            rw [← hv']
            simpa using hv⟩
        left_inv := fun v ↦ Subtype.ext (eV.symm_apply_apply v.1)
        right_inv := fun v' ↦ Subtype.ext (eV.apply_symm_apply v'.1)
        map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
        map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) }
  rw [hEq]
  exact (D.diamondExact r).finrank_ker_jV_inf_add (TV.map eV.toLinearMap)

private lemma span_ker_valleyLeftMap {r : ℤ}
    (Bv : ZigzagIntervalBasis (D.valleyRep r)) :
    LinearMap.ker (D.valleyLeftMap r) =
      Submodule.span k ((Bv.vertexBasis (apex m)) ''
        {b : {b : Fin Bv.numBars // Bv.leftEnd b ≤ apex m ∧ apex m ≤ Bv.rightEnd b} |
          Bv.leftEnd b.1 = apex m}) := by
  have hb : ∀ i : Fin (L + 2), leftNb m ≤ i.castSucc → i.succ ≤ apex m →
      zigzagFlipDir dir m i = false := by
    intro i h1 h2
    have h1' : m.val ≤ i.val := h1
    have h2' : i.val + 1 ≤ m.val + 1 := h2
    have hi : i = m.castSucc := Fin.ext (by simp only [Fin.val_castSucc]; omega)
    rw [hi]; simp [D.dir_left]
  have hcmp : D.valleyLeftMap r =
      zigzagBwdComp (D.valleyRep r) (leftNb m) (apex m) (le_of_lt leftNb_lt_apex) hb := by
    have hstep := zigzagBwdComp_succ (D.valleyRep r) (v := leftNb m) (i := m.castSucc)
      (le_of_lt leftNb_lt_apex) le_rfl (by simp [D.dir_left]) hb (fun j hj1 hj2 ↦
        absurd (lt_of_le_of_lt hj1 hj2) (lt_irrefl _))
    have hrefl := zigzagBwdComp_refl (D.valleyRep r) (leftNb m) (fun j hj1 hj2 ↦
      absurd (lt_of_le_of_lt hj1 hj2) (lt_irrefl _))
    change D.valleyLeftMap r =
      zigzagBwdComp (D.valleyRep r) (leftNb m) m.castSucc.succ (le_of_lt leftNb_lt_apex) hb
    rw [hstep]
    change D.valleyLeftMap r =
      (zigzagBwdComp (D.valleyRep r) (leftNb m) (leftNb m) le_rfl _).comp
        (((D.valleyRep r).map ((Paths.of (OrientedPathQuiver _ (zigzagFlipDir dir m))).map
          (OrientedPathQuiver.backwardArrow m.castSucc (by simp [D.dir_left])))).hom)
    rw [hrefl, LinearMap.id_comp]; rfl
  rw [hcmp]
  apply le_antisymm
  · intro x hx
    rw [← (Bv.vertexBasis (apex m)).linearCombination_repr x, Finsupp.linearCombination_apply]
    refine Submodule.sum_mem _ fun b _ ↦ ?_
    by_cases hbeq : Bv.leftEnd b.1 = apex m
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, hbeq, rfl⟩)
    · have hle : Bv.leftEnd b.1 ≤ leftNb m := by
        have h1 : (Bv.leftEnd b.1).val ≤ m.val + 1 := b.2.1
        have h2 : (Bv.leftEnd b.1).val ≠ m.val + 1 := fun hv ↦ hbeq (Fin.ext hv)
        change (Bv.leftEnd b.1).val ≤ m.val; omega
      have hzero : (Bv.vertexBasis (apex m)).repr x b = 0 := by
        have hx0 : zigzagBwdComp (D.valleyRep r) (leftNb m) (apex m)
            (le_of_lt leftNb_lt_apex) hb x = 0 := hx
        rw [← (Bv.vertexBasis (apex m)).linearCombination_repr x,
          Finsupp.linearCombination_apply] at hx0
        change (zigzagBwdComp (D.valleyRep r) (leftNb m) (apex m) (le_of_lt leftNb_lt_apex) hb)
            (∑ b' ∈ ((Bv.vertexBasis (apex m)).repr x).support,
              (Bv.vertexBasis (apex m)).repr x b' • (Bv.vertexBasis (apex m)) b') = 0 at hx0
        rw [map_sum] at hx0
        let b₀ : {b' : Fin Bv.numBars // Bv.leftEnd b' ≤ leftNb m ∧ leftNb m ≤ Bv.rightEnd b'} :=
          ⟨b.1, hle, le_trans (le_of_lt leftNb_lt_apex) b.2.2⟩
        have hcoord := congrArg (fun z ↦ (Bv.vertexBasis (leftNb m)).repr z b₀) hx0
        simp only [map_zero, map_sum, Finsupp.coe_zero, Pi.zero_apply,
          Finset.sum_apply'] at hcoord
        have hterm :
            ∀ b' : {b' : Fin Bv.numBars // Bv.leftEnd b' ≤ apex m ∧ apex m ≤ Bv.rightEnd b'},
            (Bv.vertexBasis (leftNb m)).repr
              ((zigzagBwdComp (D.valleyRep r) (leftNb m) (apex m) (le_of_lt leftNb_lt_apex) hb)
                ((Bv.vertexBasis (apex m)).repr x b' • (Bv.vertexBasis (apex m)) b')) b₀ =
            if b' = b then (Bv.vertexBasis (apex m)).repr x b else 0 := fun b' ↦ by
          rw [map_smul, map_smul, Bv.vertexBasis_apply,
            Bv.bwdComp_gen (le_of_lt leftNb_lt_apex) hb b'.1]
          split_ifs with h1 hb'b hb'b
          · have hmem : Bv.leftEnd b'.1 ≤ leftNb m ∧ leftNb m ≤ Bv.rightEnd b'.1 :=
              ⟨h1.1, le_trans (le_of_lt leftNb_lt_apex) h1.2⟩
            rw [← Bv.vertexBasis_apply (leftNb m) ⟨b'.1, hmem⟩, Module.Basis.repr_self]
            subst hb'b; simp [b₀]
          · have hmem : Bv.leftEnd b'.1 ≤ leftNb m ∧ leftNb m ≤ Bv.rightEnd b'.1 :=
              ⟨h1.1, le_trans (le_of_lt leftNb_lt_apex) h1.2⟩
            rw [← Bv.vertexBasis_apply (leftNb m) ⟨b'.1, hmem⟩, Module.Basis.repr_self]
            have hne :
                (⟨b'.1, hmem⟩ :
                  {b' : Fin Bv.numBars // Bv.leftEnd b' ≤ leftNb m ∧ leftNb m ≤ Bv.rightEnd b'}) ≠
                  b₀ :=
              fun h ↦ hb'b (Subtype.ext (congrArg (fun p :
                {b' : Fin Bv.numBars // Bv.leftEnd b' ≤ leftNb m ∧ leftNb m ≤ Bv.rightEnd b'} ↦
                p.1) h))
            simp [hne]
          · exfalso; exact h1 ⟨hb'b ▸ hle, hb'b ▸ b.2.2⟩
          · simp
        have hcoord' : (∑ b' ∈ ((Bv.vertexBasis (apex m)).repr x).support,
            if b' = b then (Bv.vertexBasis (apex m)).repr x b else 0) = 0 :=
          Eq.trans (Finset.sum_congr rfl fun b' _ ↦ (hterm b').symm) hcoord
        by_cases hmem : b ∈ ((Bv.vertexBasis (apex m)).repr x).support
        · simpa [hmem] using hcoord'
        · exact Finsupp.notMem_support_iff.mp hmem
      simp [hzero]
  · rw [Submodule.span_le]
    rintro _ ⟨b, hbeq, rfl⟩
    change (zigzagBwdComp (D.valleyRep r) (leftNb m) (apex m)
        (le_of_lt leftNb_lt_apex) hb) (Bv.vertexBasis (apex m) b) = 0
    rw [Bv.vertexBasis_apply, Bv.bwdComp_gen (le_of_lt leftNb_lt_apex) hb b.1, ite_eq_right]
    exact fun hbad ↦ not_le_of_gt leftNb_lt_apex (hbeq ▸ hbad.1)

private lemma span_ker_valleyRightMap {r : ℤ}
    (Bv : ZigzagIntervalBasis (D.valleyRep r)) :
    LinearMap.ker (D.valleyRightMap r) =
      Submodule.span k ((Bv.vertexBasis (apex m)) ''
        {b : {b : Fin Bv.numBars // Bv.leftEnd b ≤ apex m ∧ apex m ≤ Bv.rightEnd b} |
          Bv.rightEnd b.1 = apex m}) := by
  have hf : ∀ i : Fin (L + 2), apex m ≤ i.castSucc → i.succ ≤ rightNb m →
      zigzagFlipDir dir m i = true := by
    intro i h1 h2
    have h1' : m.val + 1 ≤ i.val := h1
    have h2' : i.val + 1 ≤ m.val + 2 := h2
    have hi : i = m.succ := Fin.ext (by simp only [Fin.val_succ]; omega)
    rw [hi]; simp [D.dir_right]
  have hcmp : D.valleyRightMap r =
      zigzagFwdComp (D.valleyRep r) (apex m) (rightNb m) (le_of_lt apex_lt_rightNb) hf := by
    have hstep := zigzagFwdComp_succ (D.valleyRep r) (u := apex m) (i := m.succ)
      (le_of_lt apex_lt_rightNb) le_rfl (by simp [D.dir_right]) hf (fun j hj1 hj2 ↦
        absurd (lt_of_le_of_lt hj1 hj2) (lt_irrefl _))
    have hrefl := zigzagFwdComp_refl (D.valleyRep r) (apex m) (fun j hj1 hj2 ↦
      absurd (lt_of_le_of_lt hj1 hj2) (lt_irrefl _))
    change D.valleyRightMap r =
      zigzagFwdComp (D.valleyRep r) (apex m) m.succ.succ (le_of_lt apex_lt_rightNb) hf
    rw [hstep]
    change D.valleyRightMap r =
      ((D.valleyRep r).map ((Paths.of (OrientedPathQuiver _ (zigzagFlipDir dir m))).map
        (OrientedPathQuiver.forwardArrow m.succ (by simp [D.dir_right])))).hom.comp
        (zigzagFwdComp (D.valleyRep r) (apex m) (apex m) le_rfl _)
    rw [hrefl, LinearMap.comp_id]; rfl
  rw [hcmp]
  apply le_antisymm
  · intro x hx
    rw [← (Bv.vertexBasis (apex m)).linearCombination_repr x, Finsupp.linearCombination_apply]
    refine Submodule.sum_mem _ fun b _ ↦ ?_
    by_cases hbeq : Bv.rightEnd b.1 = apex m
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, hbeq, rfl⟩)
    · have hge : rightNb m ≤ Bv.rightEnd b.1 := by
        have h1 : m.val + 1 ≤ (Bv.rightEnd b.1).val := b.2.2
        have h2 : (Bv.rightEnd b.1).val ≠ m.val + 1 := fun hv ↦ hbeq (Fin.ext hv)
        change m.val + 2 ≤ (Bv.rightEnd b.1).val; omega
      have hzero : (Bv.vertexBasis (apex m)).repr x b = 0 := by
        have hx0 : zigzagFwdComp (D.valleyRep r) (apex m) (rightNb m)
            (le_of_lt apex_lt_rightNb) hf x = 0 := hx
        rw [← (Bv.vertexBasis (apex m)).linearCombination_repr x,
          Finsupp.linearCombination_apply] at hx0
        change (zigzagFwdComp (D.valleyRep r) (apex m) (rightNb m) (le_of_lt apex_lt_rightNb) hf)
            (∑ b' ∈ ((Bv.vertexBasis (apex m)).repr x).support,
              (Bv.vertexBasis (apex m)).repr x b' • (Bv.vertexBasis (apex m)) b') = 0 at hx0
        rw [map_sum] at hx0
        let b₀ : {b' : Fin Bv.numBars // Bv.leftEnd b' ≤ rightNb m ∧ rightNb m ≤ Bv.rightEnd b'} :=
          ⟨b.1, le_trans b.2.1 (le_of_lt apex_lt_rightNb), hge⟩
        have hcoord := congrArg (fun z ↦ (Bv.vertexBasis (rightNb m)).repr z b₀) hx0
        simp only [map_zero, map_sum, Finsupp.coe_zero, Pi.zero_apply,
          Finset.sum_apply'] at hcoord
        have hterm :
            ∀ b' : {b' : Fin Bv.numBars // Bv.leftEnd b' ≤ apex m ∧ apex m ≤ Bv.rightEnd b'},
            (Bv.vertexBasis (rightNb m)).repr
              ((zigzagFwdComp (D.valleyRep r) (apex m) (rightNb m) (le_of_lt apex_lt_rightNb) hf)
                ((Bv.vertexBasis (apex m)).repr x b' • (Bv.vertexBasis (apex m)) b')) b₀ =
            if b' = b then (Bv.vertexBasis (apex m)).repr x b else 0 := fun b' ↦ by
          rw [map_smul, map_smul, Bv.vertexBasis_apply,
            Bv.fwdComp_gen (le_of_lt apex_lt_rightNb) hf b'.1]
          split_ifs with h1 hb'b hb'b
          · have hmem : Bv.leftEnd b'.1 ≤ rightNb m ∧ rightNb m ≤ Bv.rightEnd b'.1 :=
              ⟨le_trans b'.2.1 (le_of_lt apex_lt_rightNb), h1.2⟩
            rw [← Bv.vertexBasis_apply (rightNb m) ⟨b'.1, hmem⟩, Module.Basis.repr_self]
            subst hb'b; simp [b₀]
          · have hmem : Bv.leftEnd b'.1 ≤ rightNb m ∧ rightNb m ≤ Bv.rightEnd b'.1 :=
              ⟨le_trans b'.2.1 (le_of_lt apex_lt_rightNb), h1.2⟩
            rw [← Bv.vertexBasis_apply (rightNb m) ⟨b'.1, hmem⟩, Module.Basis.repr_self]
            have hne :
                (⟨b'.1, hmem⟩ :
                  {b' : Fin Bv.numBars //
                    Bv.leftEnd b' ≤ rightNb m ∧ rightNb m ≤ Bv.rightEnd b'}) ≠ b₀ :=
              fun h ↦ hb'b (Subtype.ext (congrArg (fun p :
                {b' : Fin Bv.numBars // Bv.leftEnd b' ≤ rightNb m ∧ rightNb m ≤ Bv.rightEnd b'} ↦
                p.1) h))
            simp [hne]
          · exfalso; exact h1 ⟨hb'b ▸ b.2.1, hb'b ▸ hge⟩
          · simp
        have hcoord' : (∑ b' ∈ ((Bv.vertexBasis (apex m)).repr x).support,
            if b' = b then (Bv.vertexBasis (apex m)).repr x b else 0) = 0 :=
          Eq.trans (Finset.sum_congr rfl fun b' _ ↦ (hterm b').symm) hcoord
        by_cases hmem : b ∈ ((Bv.vertexBasis (apex m)).repr x).support
        · simpa [hmem] using hcoord'
        · exact Finsupp.notMem_support_iff.mp hmem
      simp [hzero]
  · rw [Submodule.span_le]
    rintro _ ⟨b, hbeq, rfl⟩
    change (zigzagFwdComp (D.valleyRep r) (apex m) (rightNb m)
        (le_of_lt apex_lt_rightNb) hf) (Bv.vertexBasis (apex m) b) = 0
    rw [Bv.vertexBasis_apply, Bv.fwdComp_gen (le_of_lt apex_lt_rightNb) hf b.1, ite_eq_right]
    exact fun hbad ↦ not_le_of_gt apex_lt_rightNb (hbeq ▸ hbad.2)

/-- **Pure-peak singleton-bar count identity**: the number of degree-`r` peak bars supported only
on `{apex m}` equals `dim (peak(r, v₀)) - dim (range peakLeft_r ⊔ range peakRight_r)` which by
Mayer–Vietoris diamond exactness equals the number of degree-`(r - 1)` valley bars supported only
on `{apex m}` (`dim (ker valleyLeft_{r-1} ⊓ ker valleyRight_{r-1})`). -/
theorem barcode_peak_singleton_eq_valley_singleton (r : ℤ)
    (Bp : ZigzagIntervalBasis (D.peakRep r))
    (Bv : ZigzagIntervalBasis (D.valleyRep (r - 1))) :
    ((zigzagBarcode dir (D.peakRep r)).filter (fun pq ↦ pq = (apex m, apex m))).card =
      ((zigzagBarcode (zigzagFlipDir dir m) (D.valleyRep (r - 1))).filter
        (fun pq ↦ pq = (apex m, apex m))).card := by
  have := D.finiteDimensional_peak r (apex m)
  have := D.finiteDimensional_valley (r - 1) (apex m)
  rw [← Bp.toMultiset_eq_zigzagBarcode, ← Bv.toMultiset_eq_zigzagBarcode]
  have hPeak_ker :
      Module.finrank k ↥(LinearMap.ker (D.delta r)) =
        Module.finrank k ↥(LinearMap.range (D.peakLeftMap r) ⊔
          LinearMap.range (D.peakRightMap r)) := by
    rw [(D.diamondExact r).ker_delta_eq_sup_range]
    have hL : LinearMap.range
        (((D.peakRep r).map ((Paths.of (OrientedPathQuiver _ dir)).map
            (OrientedPathQuiver.forwardArrow m.castSucc D.dir_left))).hom.comp
          (D.vertexEquiv r m.castSucc.castSucc (ne_of_lt Fin.castSucc_lt_succ)).symm.toLinearMap) =
        LinearMap.range (D.peakLeftMap r) :=
      LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _)
    have hR : LinearMap.range
        (((D.peakRep r).map ((Paths.of (OrientedPathQuiver _ dir)).map
            (OrientedPathQuiver.backwardArrow m.succ D.dir_right))).hom.comp
          (D.vertexEquiv r m.succ.succ
            (ne_of_gt (Fin.succ_lt_succ_iff.mpr Fin.castSucc_lt_succ))).symm.toLinearMap) =
        LinearMap.range (D.peakRightMap r) :=
      LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _)
    rw [hL, hR]
  have hPeak_sup :
      Module.finrank k ↥(LinearMap.range (D.peakLeftMap r) ⊔
          LinearMap.range (D.peakRightMap r)) =
        (Bp.toMultiset.filter (fun pq ↦ pq.1 ≤ leftNb m ∧ apex m ≤ pq.2 ∨
          pq.1 ≤ apex m ∧ rightNb m ≤ pq.2)).card := by
    have hf : ∀ i : Fin (L + 2), leftNb m ≤ i.castSucc → i.succ ≤ apex m → dir i = true := by
      intro i h1 h2
      have h1' : m.val ≤ i.val := h1
      have h2' : i.val + 1 ≤ m.val + 1 := h2
      exact (Fin.ext (by simp only [Fin.val_castSucc]; omega) : i = m.castSucc) ▸ D.dir_left
    have hb : ∀ i : Fin (L + 2), apex m ≤ i.castSucc → i.succ ≤ rightNb m → dir i = false := by
      intro i h1 h2
      have h1' : m.val + 1 ≤ i.val := h1
      have h2' : i.val + 1 ≤ m.val + 2 := h2
      exact (Fin.ext (by simp only [Fin.val_succ]; omega) : i = m.succ) ▸ D.dir_right
    have hcmpL : D.peakLeftMap r =
        zigzagFwdComp (D.peakRep r) (leftNb m) (apex m) (le_of_lt leftNb_lt_apex) hf := by
      have hstep := zigzagFwdComp_succ (D.peakRep r) (u := leftNb m) (i := m.castSucc)
        (le_of_lt leftNb_lt_apex) le_rfl D.dir_left hf (fun j hj1 hj2 ↦
          absurd (lt_of_le_of_lt hj1 hj2) (lt_irrefl _))
      have hrefl := zigzagFwdComp_refl (D.peakRep r) (leftNb m) (fun j hj1 hj2 ↦
        absurd (lt_of_le_of_lt hj1 hj2) (lt_irrefl _))
      change D.peakLeftMap r =
        zigzagFwdComp (D.peakRep r) (leftNb m) m.castSucc.succ (le_of_lt leftNb_lt_apex) hf
      rw [hstep]
      change D.peakLeftMap r =
        ((D.peakRep r).map ((Paths.of (OrientedPathQuiver _ dir)).map
          (OrientedPathQuiver.forwardArrow m.castSucc D.dir_left))).hom.comp
          (zigzagFwdComp (D.peakRep r) (leftNb m) (leftNb m) le_rfl _)
      rw [hrefl, LinearMap.comp_id]; rfl
    have hcmpR : D.peakRightMap r =
        zigzagBwdComp (D.peakRep r) (apex m) (rightNb m) (le_of_lt apex_lt_rightNb) hb := by
      have hstep := zigzagBwdComp_succ (D.peakRep r) (v := apex m) (i := m.succ)
        (le_of_lt apex_lt_rightNb) le_rfl D.dir_right hb (fun j hj1 hj2 ↦
          absurd (lt_of_le_of_lt hj1 hj2) (lt_irrefl _))
      have hrefl := zigzagBwdComp_refl (D.peakRep r) (apex m) (fun j hj1 hj2 ↦
        absurd (lt_of_le_of_lt hj1 hj2) (lt_irrefl _))
      change D.peakRightMap r =
        zigzagBwdComp (D.peakRep r) (apex m) m.succ.succ (le_of_lt apex_lt_rightNb) hb
      rw [hstep]
      change D.peakRightMap r =
        (zigzagBwdComp (D.peakRep r) (apex m) (apex m) le_rfl _).comp
          (((D.peakRep r).map ((Paths.of (OrientedPathQuiver _ dir)).map
            (OrientedPathQuiver.backwardArrow m.succ D.dir_right))).hom)
      rw [hrefl, LinearMap.id_comp]; rfl
    rw [hcmpL, hcmpR, Bp.range_fwdComp_eq_span (le_of_lt leftNb_lt_apex) hf,
      Bp.range_bwdComp_eq_span (le_of_lt apex_lt_rightNb) hb,
      ← Submodule.span_union, ← Set.image_union]
    have hEq : (Bp.vertexBasis (apex m)) ''
        ({b : {b : Fin Bp.numBars // Bp.leftEnd b ≤ apex m ∧ apex m ≤ Bp.rightEnd b} |
            Bp.leftEnd b.1 ≤ leftNb m} ∪
          {b | rightNb m ≤ Bp.rightEnd b.1}) =
        Set.range ((Bp.vertexBasis (apex m)) ∘
          (Subtype.val :
            {b : {b : Fin Bp.numBars // Bp.leftEnd b ≤ apex m ∧ apex m ≤ Bp.rightEnd b} //
              Bp.leftEnd b.1 ≤ leftNb m ∨ rightNb m ≤ Bp.rightEnd b.1} → _)) := by
      ext x; simp [Set.mem_union]
    rw [hEq, finrank_span_eq_card
      ((Bp.vertexBasis (apex m)).linearIndependent.comp Subtype.val Subtype.val_injective),
      Bp.toMultiset_def, Multiset.filter_map, Multiset.card_map]
    change _ = (Finset.univ.filter (fun b : Fin Bp.numBars ↦
      Bp.leftEnd b ≤ leftNb m ∧ apex m ≤ Bp.rightEnd b ∨
      Bp.leftEnd b ≤ apex m ∧ rightNb m ≤ Bp.rightEnd b)).card
    rw [← Fintype.card_of_subtype _ (fun _ ↦ Finset.mem_filter_univ _)]
    refine Fintype.card_congr
      { toFun := fun x ↦ ⟨x.1.1, by
          rcases x.2 with hx | hx
          · exact Or.inl ⟨hx, x.1.2.2⟩
          · exact Or.inr ⟨x.1.2.1, hx⟩⟩
        invFun := fun y ↦ ⟨⟨y.1, by
          rcases y.2 with hy | hy
          · exact ⟨le_trans hy.1 (le_of_lt leftNb_lt_apex), hy.2⟩
          · exact ⟨hy.1, le_trans (le_of_lt apex_lt_rightNb) hy.2⟩⟩, by
          rcases y.2 with hy | hy <;> [exact Or.inl hy.1; exact Or.inr hy.2]⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hPeak_dim :
      Module.finrank k ((D.peakRep r).obj ((Paths.of (OrientedPathQuiver _ dir)).obj ⟨apex m⟩)) =
        (Bp.toMultiset.filter (fun pq ↦ pq.1 ≤ apex m ∧ apex m ≤ pq.2)).card :=
    Bp.finrank_obj (apex m)
  have hPeak_sing :
      Module.finrank k ↥(LinearMap.range (D.delta r)) =
        (Bp.toMultiset.filter (fun pq ↦ pq = (apex m, apex m))).card := by
    have hrn := LinearMap.finrank_range_add_finrank_ker (D.delta r)
    rw [hPeak_ker, hPeak_sup, hPeak_dim] at hrn
    rw [Bp.toMultiset_def, Multiset.filter_map, Multiset.card_map]
    have hsplit : ∀ b : Fin Bp.numBars,
        (Bp.leftEnd b ≤ apex m ∧ apex m ≤ Bp.rightEnd b) ↔
          ((Bp.leftEnd b, Bp.rightEnd b) = (apex m, apex m) ∨
            (Bp.leftEnd b ≤ leftNb m ∧ apex m ≤ Bp.rightEnd b ∨
             Bp.leftEnd b ≤ apex m ∧ rightNb m ≤ Bp.rightEnd b)) := fun b ↦ by
      simp only [Prod.ext_iff, Fin.le_iff_val_le_val, Fin.ext_iff]
      have hL : (leftNb m).val = m.val := rfl
      have hA : (apex m).val = m.val + 1 := rfl
      have hR : (rightNb m).val = m.val + 2 := rfl
      omega
    have hdisj : ∀ b : Fin Bp.numBars,
        ¬ ((Bp.leftEnd b, Bp.rightEnd b) = (apex m, apex m) ∧
          (Bp.leftEnd b ≤ leftNb m ∧ apex m ≤ Bp.rightEnd b ∨
           Bp.leftEnd b ≤ apex m ∧ rightNb m ≤ Bp.rightEnd b)) := fun b ↦ by
      simp only [Prod.ext_iff, Fin.le_iff_val_le_val, Fin.ext_iff]
      have hL : (leftNb m).val = m.val := rfl
      have hA : (apex m).val = m.val + 1 := rfl
      have hR : (rightNb m).val = m.val + 2 := rfl
      omega
    have hcard_eq : (Finset.univ.filter (fun b : Fin Bp.numBars ↦
        Bp.leftEnd b ≤ apex m ∧ apex m ≤ Bp.rightEnd b)).card =
        (Finset.univ.filter (fun b : Fin Bp.numBars ↦
          (Bp.leftEnd b, Bp.rightEnd b) = (apex m, apex m))).card +
        (Finset.univ.filter (fun b : Fin Bp.numBars ↦
          Bp.leftEnd b ≤ leftNb m ∧ apex m ≤ Bp.rightEnd b ∨
          Bp.leftEnd b ≤ apex m ∧ rightNb m ≤ Bp.rightEnd b)).card := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun b _ hb1 hb2 ↦
          hdisj b ⟨hb1, hb2⟩)]
      congr 1; ext b; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
      exact hsplit b
    rw [Bp.toMultiset_def, Multiset.filter_map, Multiset.card_map,
      Multiset.filter_map, Multiset.card_map] at hrn
    change (Finset.univ.filter (fun b : Fin Bp.numBars ↦
        Bp.leftEnd b ≤ apex m ∧ apex m ≤ Bp.rightEnd b)).card =
      (Finset.univ.filter (fun b : Fin Bp.numBars ↦
        (Bp.leftEnd b, Bp.rightEnd b) = (apex m, apex m))).card +
      (Finset.univ.filter (fun b : Fin Bp.numBars ↦
        Bp.leftEnd b ≤ leftNb m ∧ apex m ≤ Bp.rightEnd b ∨
        Bp.leftEnd b ≤ apex m ∧ rightNb m ≤ Bp.rightEnd b)).card at hcard_eq
    change Module.finrank k ↥(LinearMap.range (D.delta r)) +
        (Finset.univ.filter (fun b : Fin Bp.numBars ↦
          Bp.leftEnd b ≤ leftNb m ∧ apex m ≤ Bp.rightEnd b ∨
          Bp.leftEnd b ≤ apex m ∧ rightNb m ≤ Bp.rightEnd b)).card =
        (Finset.univ.filter (fun b : Fin Bp.numBars ↦
          Bp.leftEnd b ≤ apex m ∧ apex m ≤ Bp.rightEnd b)).card at hrn
    change Module.finrank k ↥(LinearMap.range (D.delta r)) =
      (Finset.univ.filter (fun b : Fin Bp.numBars ↦
        (Bp.leftEnd b, Bp.rightEnd b) = (apex m, apex m))).card
    omega
  have hVal_sing :
      Module.finrank k ↥(LinearMap.ker (D.valleyLeftMap (r - 1)) ⊓
          LinearMap.ker (D.valleyRightMap (r - 1))) =
        (Bv.toMultiset.filter (fun pq ↦ pq = (apex m, apex m))).card := by
    rw [span_ker_valleyLeftMap D Bv, span_ker_valleyRightMap D Bv,
      ZigzagIntervalBasis.span_basis_image_inf]
    have hEq : (Bv.vertexBasis (apex m)) ''
        ({b : {b : Fin Bv.numBars // Bv.leftEnd b ≤ apex m ∧ apex m ≤ Bv.rightEnd b} |
            Bv.leftEnd b.1 = apex m} ∩ {b | Bv.rightEnd b.1 = apex m}) =
        Set.range ((Bv.vertexBasis (apex m)) ∘
          (Subtype.val :
            {b : {b : Fin Bv.numBars // Bv.leftEnd b ≤ apex m ∧ apex m ≤ Bv.rightEnd b} //
              Bv.leftEnd b.1 = apex m ∧ Bv.rightEnd b.1 = apex m} → _)) := by
      ext x; simp
    rw [hEq, finrank_span_eq_card
      ((Bv.vertexBasis (apex m)).linearIndependent.comp Subtype.val Subtype.val_injective),
      Bv.toMultiset_def, Multiset.filter_map, Multiset.card_map]
    change _ = (Finset.univ.filter (fun b : Fin Bv.numBars ↦
      (Bv.leftEnd b, Bv.rightEnd b) = (apex m, apex m))).card
    rw [← Fintype.card_of_subtype _ (fun _ ↦ Finset.mem_filter_univ _)]
    exact Fintype.card_congr
      { toFun := fun x ↦ ⟨x.1.1, Prod.ext x.2.1 x.2.2⟩
        invFun := fun y ↦ ⟨⟨y.1, by
          have hy := Prod.ext_iff.mp y.2
          exact ⟨le_of_eq hy.1, le_of_eq hy.2.symm⟩⟩, Prod.ext_iff.mp y.2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hDelta := (D.diamondExact r).finrank_range_delta
  rw [← hPeak_sing, ← hVal_sing]
  exact hDelta

/-- **Strictly-left barcode preservation under diamond flip**: for every interval `[p, q]` lying
strictly left of `apex m` (`q ≤ leftNb m`) along a forward segment, the count of degree-`r` bars
containing `[p, q]` is identical in `peakRep r` and `valleyRep r`. -/
theorem barcode_count_containing_of_le_leftNb (r : ℤ) {p q : Fin (L + 3)} (hpq : p ≤ q)
    (hq : q ≤ leftNb m)
    (hdir : ∀ i : Fin (L + 2), p ≤ i.castSucc → i.succ ≤ q → dir i = true)
    (Bp : ZigzagIntervalBasis (D.peakRep r))
    (Bv : ZigzagIntervalBasis (D.valleyRep r)) :
    ((zigzagBarcode dir (D.peakRep r)).filter (fun ab ↦ ab.1 ≤ p ∧ q ≤ ab.2)).card =
      ((zigzagBarcode (zigzagFlipDir dir m) (D.valleyRep r)).filter
        (fun ab ↦ ab.1 ≤ p ∧ q ≤ ab.2)).card := by
  have hdir' : ∀ i : Fin (L + 2), p ≤ i.castSucc → i.succ ≤ q →
      zigzagFlipDir dir m i = true := by
    intro i hi1 hi2
    have ⟨h1, h2⟩ := castSucc_ne_m_of_lt (le_trans hi2 hq)
    rw [zigzagFlipDir_of_ne dir m h1 h2]
    exact hdir i hi1 hi2
  have hfin := (D.outer_fwdComp_finrank_eq r hpq (Or.inl hq) hdir hdir').1
  have h1 : Bp.toMultiset = zigzagBarcode dir (D.peakRep r) :=
    Bp.toMultiset_eq_zigzagBarcode
  have h2 : Bv.toMultiset = zigzagBarcode (zigzagFlipDir dir m) (D.valleyRep r) :=
    Bv.toMultiset_eq_zigzagBarcode
  have h3 : Module.finrank k ↥(LinearMap.range (zigzagFwdComp (D.peakRep r) p q hpq hdir)) =
      (Bp.toMultiset.filter (fun ab ↦ ab.1 ≤ p ∧ q ≤ ab.2)).card :=
    Bp.finrank_range_fwdComp hpq hdir
  have h4 : Module.finrank k ↥(LinearMap.range (zigzagFwdComp (D.valleyRep r) p q hpq hdir')) =
      (Bv.toMultiset.filter (fun ab ↦ ab.1 ≤ p ∧ q ≤ ab.2)).card :=
    Bv.finrank_range_fwdComp hpq hdir'
  rw [← h1, ← h2, ← h3, ← h4]
  exact hfin

/-- **Strictly-right barcode preservation under diamond flip**: for every interval `[p, q]` lying
strictly right of `apex m` (`rightNb m ≤ p`) along a backward segment, the count of degree-`r` bars
containing `[p, q]` is identical in `peakRep r` and `valleyRep r`. -/
theorem barcode_count_containing_of_rightNb_le (r : ℤ) {p q : Fin (L + 3)} (hpq : p ≤ q)
    (hp : rightNb m ≤ p)
    (hdir : ∀ i : Fin (L + 2), p ≤ i.castSucc → i.succ ≤ q → dir i = false)
    (Bp : ZigzagIntervalBasis (D.peakRep r))
    (Bv : ZigzagIntervalBasis (D.valleyRep r)) :
    ((zigzagBarcode dir (D.peakRep r)).filter (fun ab ↦ ab.1 ≤ p ∧ q ≤ ab.2)).card =
      ((zigzagBarcode (zigzagFlipDir dir m) (D.valleyRep r)).filter
        (fun ab ↦ ab.1 ≤ p ∧ q ≤ ab.2)).card := by
  have hdir' : ∀ i : Fin (L + 2), p ≤ i.castSucc → i.succ ≤ q →
      zigzagFlipDir dir m i = false := by
    intro i hi1 hi2
    have ⟨h1, h2⟩ := succ_ne_m_of_gt (le_trans hp hi1)
    rw [zigzagFlipDir_of_ne dir m h1 h2]
    exact hdir i hi1 hi2
  have hfin := (D.outer_bwdComp_finrank_eq r hpq (Or.inr hp) hdir hdir').1
  have h1 : Bp.toMultiset = zigzagBarcode dir (D.peakRep r) :=
    Bp.toMultiset_eq_zigzagBarcode
  have h2 : Bv.toMultiset = zigzagBarcode (zigzagFlipDir dir m) (D.valleyRep r) :=
    Bv.toMultiset_eq_zigzagBarcode
  have h3 : Module.finrank k ↥(LinearMap.range (zigzagBwdComp (D.peakRep r) p q hpq hdir)) =
      (Bp.toMultiset.filter (fun ab ↦ ab.1 ≤ p ∧ q ≤ ab.2)).card :=
    Bp.finrank_range_bwdComp hpq hdir
  have h4 : Module.finrank k ↥(LinearMap.range (zigzagBwdComp (D.valleyRep r) p q hpq hdir')) =
      (Bv.toMultiset.filter (fun ab ↦ ab.1 ≤ p ∧ q ≤ ab.2)).card :=
    Bv.finrank_range_bwdComp hpq hdir'
  rw [← h1, ← h2, ← h3, ← h4]
  exact hfin

/-- **Pure-valley singleton-bar count identity**: the number of degree-`r` valley bars supported
only on `{apex m}` equals `dim (ker valleyLeft_r ⊓ ker valleyRight_r)`, which by
`barcode_peak_singleton_eq_valley_singleton` shifted by `1` matches degree-`(r + 1)` peak
singleton bars on `{apex m}`. -/
theorem barcode_valley_singleton_eq_peak_singleton_succ (r : ℤ)
    (Bp : ZigzagIntervalBasis (D.peakRep (r + 1)))
    (Bv : ZigzagIntervalBasis (D.valleyRep r)) :
    ((zigzagBarcode (zigzagFlipDir dir m) (D.valleyRep r)).filter
        (fun pq ↦ pq = (apex m, apex m))).card =
      ((zigzagBarcode dir (D.peakRep (r + 1))).filter
        (fun pq ↦ pq = (apex m, apex m))).card := by
  have h := D.barcode_peak_singleton_eq_valley_singleton (r + 1) Bp
    (by simpa [add_sub_cancel_right] using Bv)
  simpa [add_sub_cancel_right] using h.symm

end ZigzagPeakDiamond

end ZigzagFlip


end Papers.arxiv_1904_02626
