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

public import Papers.arxiv_1904_02626.ZigzagDiamond

/-!
# Explicit Diamond Interval Bases and Barcode Transformation Formulas

This module constructs explicit interval bases across local Mayer–Vietoris diamond flips on
$\mathbb{Z}$-graded zigzag quiver representations and derives the complete multiset barcode
transformation formula (`arXiv:1904.02626v2`, Subsections 2.1–2.2, Carlsson–de Silva–Morozov
diamond principle).

Specifically:
1. We define the combinatorial interval endpoint transformation `diamondFlipPair`
   (`diamondFlipLeftEnd`, `diamondFlipRightEnd`) and adjacent
   step transposition `swapAdjEdges` around an interior diamond apex, proving
   monotonicity, non-apex vertex support invariance, interior index preservation, and step-index
   conjugation.
2. Given `D : ZigzagPeakDiamond k dir m` together with interval bases of
   `D.valleyRep r` and `D.valleyRep (r - 1)`, we construct an explicit interval basis
   `ZigzagPeakDiamond.peakIntervalBasis` of `D.peakRep r` across all seven local
   interval configurations and deduce the basis-free multiset identity
   `ZigzagPeakDiamond.zigzagBarcode_peakRep_eq`.
3. For any pointwise finite-dimensional zigzag representation `M`, we prove endpoint ordering
   `mem_zigzagBarcode_le` and strict interior bounds
   `mem_zigzagBarcode_bounds_of_subsingleton` when `M` vanishes at the boundary
   vertices `0` and `Fin.last L`.

## Main declarations

* `diamondFlipLeftEnd`, `diamondFlipRightEnd`,
  `diamondFlipPair`, `swapAdjEdges`: combinatorial endpoint
  transformation and adjacent edge swap around a diamond apex.
* `swapAdjEdges_involutive`, `diamondFlipPair_le`,
  `diamondFlipPair_ne_apex`,
  `mem_diamondFlipPair_iff_of_ne_apex`,
  `diamondFlipPair_bounds`,
  `diamondFlipPair_step_indices`: combinatorial properties of `diamondFlipPair`
  and `swapAdjEdges`.
* `ZigzagPeakDiamond.peakIntervalBasis`,
  `ZigzagPeakDiamond.peakIntervalBasis_toMultiset`,
  `ZigzagPeakDiamond.zigzagBarcode_peakRep_eq`: explicit degree-`r` peak interval
  basis and exact multiset barcode transformation across a Mayer–Vietoris diamond.
* `mem_zigzagBarcode_le`,
  `mem_zigzagBarcode_bounds_of_subsingleton`: interval ordering and strict
  interior index bounds for barcodes of finite-dimensional zigzag representations.

## Source correspondence

* `arXiv:1904.02626v2`, Subsections 2.1–2.2: Mayer–Vietoris diamond principle and zigzag
  persistence barcode correspondences.
-/

public section

namespace Papers.arxiv_1904_02626

open CategoryTheory TauCeti
open scoped BigOperators

universe u

/-! ### 1. Diamond endpoint transformation and step-swap combinatorics -/

section DiamondCombinatorics

private lemma val_leftNb {L : ℕ} (m : Fin (L + 1)) :
    (ZigzagPeakDiamond.leftNb m).val = m.val := rfl

private lemma val_apex {L : ℕ} (m : Fin (L + 1)) :
    (ZigzagPeakDiamond.apex m).val = m.val + 1 := rfl

private lemma val_rightNb {L : ℕ} (m : Fin (L + 1)) :
    (ZigzagPeakDiamond.rightNb m).val = m.val + 2 := rfl

/-- Transformed left endpoint of a valley interval `[p, q]` under a Mayer–Vietoris diamond flip at
`m : Fin (L + 1)`: shifts `apex m` to `rightNb m` when `apex m < q`, shifts `rightNb m` to
`apex m`, and fixes all other left endpoints. -/
@[expose]
def diamondFlipLeftEnd {L : ℕ} (m : Fin (L + 1)) (p q : Fin (L + 3)) : Fin (L + 3) :=
  if p = ZigzagPeakDiamond.apex m ∧ ZigzagPeakDiamond.apex m < q then
    ZigzagPeakDiamond.rightNb m
  else if p = ZigzagPeakDiamond.rightNb m then
    ZigzagPeakDiamond.apex m
  else p

/-- Unfolding identity for `diamondFlipLeftEnd`. -/
theorem diamondFlipLeftEnd_def {L : ℕ} (m : Fin (L + 1)) (p q : Fin (L + 3)) :
    diamondFlipLeftEnd m p q =
      if p = ZigzagPeakDiamond.apex m ∧ ZigzagPeakDiamond.apex m < q then
        ZigzagPeakDiamond.rightNb m
      else if p = ZigzagPeakDiamond.rightNb m then
        ZigzagPeakDiamond.apex m
      else p := rfl

/-- Transformed right endpoint of a valley interval `[p, q]` under a Mayer–Vietoris diamond flip at
`m : Fin (L + 1)`: shifts `leftNb m` to `apex m`, shifts `apex m` to `leftNb m` when
`p < apex m`, and fixes all other right endpoints. -/
@[expose]
def diamondFlipRightEnd {L : ℕ} (m : Fin (L + 1)) (p q : Fin (L + 3)) : Fin (L + 3) :=
  if q = ZigzagPeakDiamond.leftNb m then
    ZigzagPeakDiamond.apex m
  else if p < ZigzagPeakDiamond.apex m ∧ q = ZigzagPeakDiamond.apex m then
    ZigzagPeakDiamond.leftNb m
  else q

/-- Unfolding identity for `diamondFlipRightEnd`. -/
theorem diamondFlipRightEnd_def {L : ℕ} (m : Fin (L + 1)) (p q : Fin (L + 3)) :
    diamondFlipRightEnd m p q =
      if q = ZigzagPeakDiamond.leftNb m then
        ZigzagPeakDiamond.apex m
      else if p < ZigzagPeakDiamond.apex m ∧ q = ZigzagPeakDiamond.apex m then
        ZigzagPeakDiamond.leftNb m
      else q := rfl

/-- Endpoint transformation on `Fin (L + 3) × Fin (L + 3)` induced by flipping a valley diamond at
`m : Fin (L + 1)` into a peak diamond. -/
@[expose]
def diamondFlipPair {L : ℕ} (m : Fin (L + 1))
    (pq : Fin (L + 3) × Fin (L + 3)) : Fin (L + 3) × Fin (L + 3) :=
  (diamondFlipLeftEnd m pq.1 pq.2, diamondFlipRightEnd m pq.1 pq.2)

/-- Unfolding identity for `diamondFlipPair`. -/
theorem diamondFlipPair_def {L : ℕ} (m : Fin (L + 1)) (pq : Fin (L + 3) × Fin (L + 3)) :
    diamondFlipPair m pq = (diamondFlipLeftEnd m pq.1 pq.2, diamondFlipRightEnd m pq.1 pq.2) := rfl

/-- Adjacent transposition on step indices `Fin (L + 2)` swapping `m.castSucc` and `m.succ`. -/
@[expose]
def swapAdjEdges {L : ℕ} (m : Fin (L + 1)) (e : Fin (L + 2)) : Fin (L + 2) :=
  if e = m.castSucc then m.succ else if e = m.succ then m.castSucc else e

/-- Unfolding identity for `swapAdjEdges`. -/
theorem swapAdjEdges_def {L : ℕ} (m : Fin (L + 1)) (e : Fin (L + 2)) :
    swapAdjEdges m e = if e = m.castSucc then m.succ else if e = m.succ then m.castSucc else e :=
  rfl

private lemma val_diamondFlipLeftEnd {L : ℕ} (m : Fin (L + 1)) (p q : Fin (L + 3)) :
    (diamondFlipLeftEnd m p q).val =
      if p.val = m.val + 1 ∧ m.val + 1 < q.val then m.val + 2
      else if p.val = m.val + 2 then m.val + 1
      else p.val := by
  dsimp only [diamondFlipLeftEnd]; split_ifs <;> simp_all [Fin.lt_def, Fin.ext_iff]

private lemma val_diamondFlipRightEnd {L : ℕ} (m : Fin (L + 1)) (p q : Fin (L + 3)) :
    (diamondFlipRightEnd m p q).val =
      if q.val = m.val then m.val + 1
      else if p.val < m.val + 1 ∧ q.val = m.val + 1 then m.val
      else q.val := by
  dsimp only [diamondFlipRightEnd]; split_ifs <;> simp_all [Fin.lt_def, Fin.ext_iff]

private lemma val_swapAdjEdges {L : ℕ} (m : Fin (L + 1)) (e : Fin (L + 2)) :
    (swapAdjEdges m e).val =
      if e.val = m.val then m.val + 1
      else if e.val = m.val + 1 then m.val
      else e.val := by
  dsimp only [swapAdjEdges]; split_ifs <;> simp_all [Fin.ext_iff]

private lemma ne_apex_pair_val {L : ℕ} {m : Fin (L + 1)} {p q : Fin (L + 3)}
    (hne : (p, q) ≠ (ZigzagPeakDiamond.apex m, ZigzagPeakDiamond.apex m)) :
    p.val ≠ m.val + 1 ∨ q.val ≠ m.val + 1 := by
  by_contra h; push Not at h; exact hne (Prod.ext (Fin.ext h.1) (Fin.ext h.2))

/-- Swapping consecutive edges `m.castSucc` and `m.succ` twice is the identity on `Fin (L + 2)`. -/
@[simp]
theorem swapAdjEdges_involutive {L : ℕ} (m : Fin (L + 1)) (e : Fin (L + 2)) :
    swapAdjEdges m (swapAdjEdges m e) = e := by
  apply Fin.ext; rw [val_swapAdjEdges, val_swapAdjEdges]; split_ifs <;> omega

/-- `diamondFlipPair` preserves nonempty closed interval ordering `pq.1 ≤ pq.2`. -/
theorem diamondFlipPair_le {L : ℕ} {m : Fin (L + 1)} {pq : Fin (L + 3) × Fin (L + 3)}
    (hle : pq.1 ≤ pq.2) :
    (diamondFlipPair m pq).1 ≤ (diamondFlipPair m pq).2 := by
  have hle' : pq.1.val ≤ pq.2.val := hle
  rw [Fin.le_iff_val_le_val, diamondFlipPair_def, val_diamondFlipLeftEnd, val_diamondFlipRightEnd]
  split_ifs <;> omega

/-- `diamondFlipPair` never maps a non-singleton-apex valley interval to the singleton apex
`(apex m, apex m)`. -/
theorem diamondFlipPair_ne_apex {L : ℕ} {m : Fin (L + 1)} {pq : Fin (L + 3) × Fin (L + 3)}
    (hle : pq.1 ≤ pq.2) (hne : pq ≠ (ZigzagPeakDiamond.apex m, ZigzagPeakDiamond.apex m)) :
    diamondFlipPair m pq ≠ (ZigzagPeakDiamond.apex m, ZigzagPeakDiamond.apex m) := by
  rcases pq with ⟨p, q⟩
  have hle' : p.val ≤ q.val := hle
  have hne' := ne_apex_pair_val hne
  intro heq
  have h1 : (diamondFlipLeftEnd m p q).val = m.val + 1 := congrArg Fin.val (congrArg Prod.fst heq)
  have h2 : (diamondFlipRightEnd m p q).val = m.val + 1 := congrArg Fin.val (congrArg Prod.snd heq)
  rw [val_diamondFlipLeftEnd] at h1; rw [val_diamondFlipRightEnd] at h2
  split_ifs at h1 h2 <;> omega

/-- Away from `apex m`, membership in the flipped interval `diamondFlipPair m pq` is equivalent to
membership in `pq` for every interval `pq ≠ (apex m, apex m)`. -/
theorem mem_diamondFlipPair_iff_of_ne_apex {L : ℕ} {m : Fin (L + 1)}
    {pq : Fin (L + 3) × Fin (L + 3)} {w : Fin (L + 3)}
    (hle : pq.1 ≤ pq.2) (hne : pq ≠ (ZigzagPeakDiamond.apex m, ZigzagPeakDiamond.apex m))
    (hw : w ≠ ZigzagPeakDiamond.apex m) :
    ((diamondFlipPair m pq).1 ≤ w ∧ w ≤ (diamondFlipPair m pq).2) ↔
      (pq.1 ≤ w ∧ w ≤ pq.2) := by
  rcases pq with ⟨p, q⟩
  have hle' : p.val ≤ q.val := hle
  have hne' := ne_apex_pair_val hne
  have hw' : w.val ≠ m.val + 1 := fun hv ↦ hw (Fin.ext hv)
  simp only [Fin.le_iff_val_le_val, diamondFlipPair_def,
    val_diamondFlipLeftEnd, val_diamondFlipRightEnd]
  split_ifs <;> omega

/-- `diamondFlipPair` preserves strict interior endpoint bounds `0 < pq.1.val` and
`pq.2.val < L + 2`. -/
theorem diamondFlipPair_bounds {L : ℕ} {m : Fin (L + 1)} {pq : Fin (L + 3) × Fin (L + 3)}
    (hle : pq.1 ≤ pq.2) (hne : pq ≠ (ZigzagPeakDiamond.apex m, ZigzagPeakDiamond.apex m))
    (hp : 0 < pq.1.val) (hq : pq.2.val < L + 2) :
    0 < (diamondFlipPair m pq).1.val ∧ (diamondFlipPair m pq).2.val < L + 2 := by
  rcases pq with ⟨p, q⟩
  have hm := m.isLt
  dsimp only [diamondFlipPair] at hp hq ⊢
  rw [val_diamondFlipLeftEnd, val_diamondFlipRightEnd]
  split_ifs <;> omega

/-- For any interior non-singleton-apex interval `pq`, `diamondFlipPair m pq` transforms the birth
and death step indices `(pq.1.val - 1, pq.2.val)` via `swapAdjEdges m`. -/
theorem diamondFlipPair_step_indices {L : ℕ} {m : Fin (L + 1)} {pq : Fin (L + 3) × Fin (L + 3)}
    (hle : pq.1 ≤ pq.2) (hne : pq ≠ (ZigzagPeakDiamond.apex m, ZigzagPeakDiamond.apex m))
    (hp : 0 < pq.1.val) (hq : pq.2.val < L + 2) :
    (diamondFlipPair m pq).1.val - 1 = (swapAdjEdges m ⟨pq.1.val - 1, by omega⟩).val ∧
      (diamondFlipPair m pq).2.val = (swapAdjEdges m ⟨pq.2.val, hq⟩).val := by
  rcases pq with ⟨p, q⟩
  have hle' : p.val ≤ q.val := hle
  have hne' := ne_apex_pair_val hne
  dsimp only at hp hq ⊢
  rw [diamondFlipPair_def, val_diamondFlipLeftEnd, val_diamondFlipRightEnd,
    val_swapAdjEdges, val_swapAdjEdges]
  dsimp only; split_ifs <;> omega

private lemma mem_diamondFlipPair_apex_iff {L : ℕ} {m : Fin (L + 1)} {p q : Fin (L + 3)}
    (hle : p ≤ q) (hne : (p, q) ≠ (ZigzagPeakDiamond.apex m, ZigzagPeakDiamond.apex m)) :
    ((diamondFlipPair m (p, q)).1 ≤ ZigzagPeakDiamond.apex m ∧
        ZigzagPeakDiamond.apex m ≤ (diamondFlipPair m (p, q)).2) ↔
      (q = ZigzagPeakDiamond.leftNb m ∨
        (p ≤ ZigzagPeakDiamond.leftNb m ∧ ZigzagPeakDiamond.rightNb m ≤ q) ∨
        p = ZigzagPeakDiamond.rightNb m) := by
  have hle' : p.val ≤ q.val := hle
  have hne' := ne_apex_pair_val hne
  simp only [Fin.le_iff_val_le_val, Fin.ext_iff, diamondFlipPair_def,
    val_diamondFlipLeftEnd, val_diamondFlipRightEnd, val_leftNb, val_apex, val_rightNb]
  split_ifs <;> omega

private lemma diamondFlipPair_fwd_into_apex {L : ℕ} {m : Fin (L + 1)} {p q : Fin (L + 3)}
    (hle : p ≤ q)
    (h1 : (diamondFlipPair m (p, q)).1 ≤ ZigzagPeakDiamond.leftNb m)
    (h2 : ZigzagPeakDiamond.apex m ≤ (diamondFlipPair m (p, q)).2) :
    q = ZigzagPeakDiamond.leftNb m ∨
      (p ≤ ZigzagPeakDiamond.leftNb m ∧ ZigzagPeakDiamond.rightNb m ≤ q) := by
  have hle' : p.val ≤ q.val := hle
  simp only [Fin.le_iff_val_le_val, Fin.ext_iff, diamondFlipPair_def,
    val_diamondFlipLeftEnd, val_diamondFlipRightEnd, val_leftNb, val_apex, val_rightNb] at h1 h2 ⊢
  split_ifs at h1 h2 <;> omega

private lemma diamondFlipPair_right_eq_leftNb {L : ℕ} {m : Fin (L + 1)} {p q : Fin (L + 3)}
    (hle : p ≤ q) (hr : (diamondFlipPair m (p, q)).2 = ZigzagPeakDiamond.leftNb m) :
    p ≤ ZigzagPeakDiamond.leftNb m ∧ q = ZigzagPeakDiamond.apex m := by
  have hle' : p.val ≤ q.val := hle
  have hr' : (diamondFlipRightEnd m p q).val = m.val := congrArg Fin.val hr
  rw [val_diamondFlipRightEnd] at hr'
  simp only [Fin.le_iff_val_le_val, Fin.ext_iff, val_leftNb, val_apex]
  split_ifs at hr' <;> omega

private lemma diamondFlipPair_bwd_into_apex {L : ℕ} {m : Fin (L + 1)} {p q : Fin (L + 3)}
    (hle : p ≤ q)
    (h1 : (diamondFlipPair m (p, q)).1 ≤ ZigzagPeakDiamond.apex m)
    (h2 : ZigzagPeakDiamond.rightNb m ≤ (diamondFlipPair m (p, q)).2) :
    (p ≤ ZigzagPeakDiamond.leftNb m ∧ ZigzagPeakDiamond.rightNb m ≤ q) ∨
      p = ZigzagPeakDiamond.rightNb m := by
  have hle' : p.val ≤ q.val := hle
  simp only [Fin.le_iff_val_le_val, Fin.ext_iff, diamondFlipPair_def,
    val_diamondFlipLeftEnd, val_diamondFlipRightEnd, val_leftNb, val_apex, val_rightNb] at h1 h2 ⊢
  split_ifs at h1 h2 <;> omega

private lemma diamondFlipPair_left_eq_rightNb {L : ℕ} {m : Fin (L + 1)} {p q : Fin (L + 3)}
    (hle : p ≤ q) (hl : (diamondFlipPair m (p, q)).1 = ZigzagPeakDiamond.rightNb m) :
    p = ZigzagPeakDiamond.apex m ∧ ZigzagPeakDiamond.rightNb m ≤ q := by
  have hle' : p.val ≤ q.val := hle
  have hl' : (diamondFlipLeftEnd m p q).val = m.val + 2 := congrArg Fin.val hl
  rw [val_diamondFlipLeftEnd] at hl'
  simp only [Fin.le_iff_val_le_val, Fin.ext_iff, val_apex, val_rightNb]
  split_ifs at hl' <;> omega

private lemma eq_apex_pair_iff {L : ℕ} {m : Fin (L + 1)} {p q : Fin (L + 3)} :
    ((p, q) = (ZigzagPeakDiamond.apex m, ZigzagPeakDiamond.apex m)) ↔
      (p.val = m.val + 1 ∧ q.val = m.val + 1) :=
  ⟨fun h ↦ ⟨congrArg Fin.val (congrArg Prod.fst h), congrArg Fin.val (congrArg Prod.snd h)⟩,
   fun ⟨h1, h2⟩ ↦ Prod.ext (Fin.ext h1) (Fin.ext h2)⟩

private lemma diamondFlipPair_apex_indicator_eq {L : ℕ} {m : Fin (L + 1)} {p q : Fin (L + 3)}
    (hle : p ≤ q) :
    (if p ≤ ZigzagPeakDiamond.apex m ∧ ZigzagPeakDiamond.apex m ≤ q then 1 else 0) +
        (if (p, q) ≠ (ZigzagPeakDiamond.apex m, ZigzagPeakDiamond.apex m) ∧
            (diamondFlipPair m (p, q)).1 ≤ ZigzagPeakDiamond.apex m ∧
            ZigzagPeakDiamond.apex m ≤ (diamondFlipPair m (p, q)).2 then 1 else 0) =
      (if p ≤ ZigzagPeakDiamond.leftNb m ∧ ZigzagPeakDiamond.leftNb m ≤ q then 1 else 0) +
        (if p ≤ ZigzagPeakDiamond.rightNb m ∧ ZigzagPeakDiamond.rightNb m ≤ q then 1 else 0) +
        (if (p, q) = (ZigzagPeakDiamond.apex m, ZigzagPeakDiamond.apex m) then 1 else 0) := by
  have hle' : p.val ≤ q.val := hle
  simp only [ne_eq, eq_apex_pair_iff, Fin.le_iff_val_le_val, diamondFlipPair_def,
    val_diamondFlipLeftEnd, val_diamondFlipRightEnd, val_leftNb, val_apex, val_rightNb]
  split_ifs <;> omega

end DiamondCombinatorics

/-! ### 2. Explicit 7-case interval basis across a Mayer–Vietoris diamond -/

noncomputable section PeakIntervalBasis

private lemma vertexBasis_repr_gen {k : Type u} [Field k] {L : ℕ} {dir : Fin L → Bool}
    {M : QuiverRep.{u, 0, 0, u} k (OrientedPathQuiver _ dir)}
    (B : ZigzagIntervalBasis M) (w : Fin (L + 1)) (b : Fin B.numBars)
    (b₀ : {b' : Fin B.numBars // B.leftEnd b' ≤ w ∧ w ≤ B.rightEnd b'}) :
    (B.vertexBasis w).repr (B.gen b w) b₀ = if b = b₀.1 then 1 else 0 := by
  by_cases hbw : B.leftEnd b ≤ w ∧ w ≤ B.rightEnd b
  · rw [← B.vertexBasis_apply w ⟨b, hbw⟩, Module.Basis.repr_self, Finsupp.single_apply]
    by_cases hbb : b = b₀.1
    · subst hbb; simp
    · have hne : (⟨b, hbw⟩ : {b' : Fin B.numBars // B.leftEnd b' ≤ w ∧ w ≤ B.rightEnd b'}) ≠ b₀ :=
        fun h ↦ hbb (congrArg Subtype.val h)
      simp [hne, hbb]
  · rw [B.gen_eq_zero b w hbw, map_zero, Finsupp.coe_zero, Pi.zero_apply]
    have hne : b ≠ b₀.1 := fun h ↦ hbw (h ▸ b₀.2)
    simp [hne]

private lemma repr_map_of_gen_ite {k : Type u} [Field k] {L : ℕ} {dir : Fin L → Bool}
    {M : QuiverRep.{u, 0, 0, u} k (OrientedPathQuiver _ dir)}
    (B : ZigzagIntervalBasis M) {u v : Fin (L + 1)}
    (f : M.obj ((Paths.of (OrientedPathQuiver _ dir)).obj ⟨u⟩) →ₗ[k]
      M.obj ((Paths.of (OrientedPathQuiver _ dir)).obj ⟨v⟩))
    (P : Fin B.numBars → Prop) [DecidablePred P]
    (hf : ∀ t : {b : Fin B.numBars // B.leftEnd b ≤ u ∧ u ≤ B.rightEnd b},
      f (B.gen t.1 u) = if P t.1 then B.gen t.1 v else 0)
    (a : M.obj ((Paths.of (OrientedPathQuiver _ dir)).obj ⟨u⟩))
    (b₀ : {b : Fin B.numBars // B.leftEnd b ≤ v ∧ v ≤ B.rightEnd b})
    (hP : P b₀.1) :
    (B.vertexBasis v).repr (f a) b₀ =
      if hu : B.leftEnd b₀.1 ≤ u ∧ u ≤ B.rightEnd b₀.1 then
        (B.vertexBasis u).repr a ⟨b₀.1, hu⟩
      else 0 := by
  let proj : (M.obj ((Paths.of (OrientedPathQuiver _ dir)).obj ⟨v⟩) : Type u) →ₗ[k] k :=
    (Finsupp.lapply b₀).comp (B.vertexBasis v).repr.toLinearMap
  change proj (f a) = _
  conv_lhs => rw [← (B.vertexBasis u).sum_repr a]
  rw [map_sum, map_sum]
  have hterm : ∀ t : {b : Fin B.numBars // B.leftEnd b ≤ u ∧ u ≤ B.rightEnd b},
      proj (f ((B.vertexBasis u).repr a t • B.vertexBasis u t)) =
      if t.1 = b₀.1 then (B.vertexBasis u).repr a t else 0 := fun t ↦ by
    rw [map_smul, map_smul, smul_eq_mul, B.vertexBasis_apply, hf t]
    change _ * ((B.vertexBasis v).repr _ b₀) = _
    by_cases htb : t.1 = b₀.1
    · rw [ite_eq_left (htb ▸ hP), vertexBasis_repr_gen, ite_eq_left htb, mul_one, ite_eq_left htb]
    · split_ifs
      · rw [vertexBasis_repr_gen, ite_eq_right htb, mul_zero]
      · rw [map_zero, Finsupp.coe_zero, Pi.zero_apply, mul_zero]
  rw [Finset.sum_congr rfl fun t _ ↦ hterm t]
  split_ifs with hu
  · rw [Finset.sum_eq_single ⟨b₀.1, hu⟩
      (fun t _ hne ↦ ite_eq_right fun hv ↦ hne (Subtype.ext hv))
      (fun hnot ↦ absurd (Finset.mem_univ _) hnot)]
    exact ite_eq_left rfl
  · exact Finset.sum_eq_zero fun t _ ↦ ite_eq_right fun (hv : t.1 = b₀.1) ↦ hu (hv ▸ t.2)

private lemma card_subtype_eq_sum_boole {α : Type*} [Fintype α] (P : α → Prop)
    [DecidablePred P] :
    Fintype.card {a : α // P a} = ∑ a : α, if P a then 1 else 0 := by
  rw [Fintype.card_subtype, Finset.card_filter]

namespace ZigzagPeakDiamond

variable {k : Type u} [Field k] {L : ℕ} {dir : Fin (L + 2) → Bool} {m : Fin (L + 1)}
  (D : ZigzagPeakDiamond k dir m)

private abbrev LeftBarIdx {r : ℤ} {D : ZigzagPeakDiamond k dir m}
    (Bv : ZigzagIntervalBasis (D.valleyRep r)) : Type :=
  {b : Fin Bv.numBars // (Bv.leftEnd b, Bv.rightEnd b) ≠ (apex m, apex m)}

private abbrev ApexSingletonIdx {s : ℤ} {D : ZigzagPeakDiamond k dir m}
    (B : ZigzagIntervalBasis (D.valleyRep s)) : Type :=
  {c : Fin B.numBars // (B.leftEnd c, B.rightEnd c) = (apex m, apex m)}

private abbrev RawBarIdx {r : ℤ} {D : ZigzagPeakDiamond k dir m}
    (Bv : ZigzagIntervalBasis (D.valleyRep r))
    (Bv' : ZigzagIntervalBasis (D.valleyRep (r - 1))) : Type :=
  LeftBarIdx Bv ⊕ ApexSingletonIdx Bv'

private abbrev iUMap (s : ℤ) :
    ((D.valleyRep s).obj ((Paths.of (OrientedPathQuiver _ (zigzagFlipDir dir m))).obj ⟨apex m⟩) :
        Type u) →ₗ[k]
      ((D.valleyRep s).obj
        ((Paths.of (OrientedPathQuiver _ (zigzagFlipDir dir m))).obj ⟨leftNb m⟩) : Type u) :=
  ((D.valleyRep s).map ((Paths.of (OrientedPathQuiver _ (zigzagFlipDir dir m))).map
    (OrientedPathQuiver.backwardArrow m.castSucc (by simp [D.dir_left])))).hom

private abbrev iVMap (s : ℤ) :
    ((D.valleyRep s).obj ((Paths.of (OrientedPathQuiver _ (zigzagFlipDir dir m))).obj ⟨apex m⟩) :
        Type u) →ₗ[k]
      ((D.valleyRep s).obj
        ((Paths.of (OrientedPathQuiver _ (zigzagFlipDir dir m))).obj ⟨rightNb m⟩) : Type u) :=
  ((D.valleyRep s).map ((Paths.of (OrientedPathQuiver _ (zigzagFlipDir dir m))).map
    (OrientedPathQuiver.forwardArrow m.succ (by simp [D.dir_right])))).hom

private abbrev jUMap (r : ℤ) :
    ((D.valleyRep r).obj ((Paths.of (OrientedPathQuiver _ (zigzagFlipDir dir m))).obj ⟨leftNb m⟩) :
        Type u) →ₗ[k]
      ((D.peakRep r).obj ((Paths.of (OrientedPathQuiver _ dir)).obj ⟨apex m⟩) : Type u) :=
  (((D.peakRep r).map ((Paths.of (OrientedPathQuiver _ dir)).map
    (OrientedPathQuiver.forwardArrow m.castSucc D.dir_left))).hom).comp
    (D.vertexEquiv r (leftNb m) leftNb_ne_apex).symm.toLinearMap

private abbrev jVMap (r : ℤ) :
    ((D.valleyRep r).obj ((Paths.of (OrientedPathQuiver _ (zigzagFlipDir dir m))).obj ⟨rightNb m⟩) :
        Type u) →ₗ[k]
      ((D.peakRep r).obj ((Paths.of (OrientedPathQuiver _ dir)).obj ⟨apex m⟩) : Type u) :=
  (((D.peakRep r).map ((Paths.of (OrientedPathQuiver _ dir)).map
    (OrientedPathQuiver.backwardArrow m.succ D.dir_right))).hom).comp
    (D.vertexEquiv r (rightNb m) rightNb_ne_apex).symm.toLinearMap

private lemma iUMap_gen_of_active (s : ℤ) (B : ZigzagIntervalBasis (D.valleyRep s))
    (b : {b : Fin B.numBars // B.leftEnd b ≤ apex m ∧ apex m ≤ B.rightEnd b}) :
    D.iUMap s (B.gen b.1 (apex m)) =
      if B.leftEnd b.1 ≤ leftNb m then B.gen b.1 (leftNb m) else 0 := by
  by_cases hle : B.leftEnd b.1 ≤ leftNb m
  · rw [ite_eq_left hle]
    exact B.map_bwd_gen m.castSucc (by simp [D.dir_left]) b.1 hle b.2.2
  · rw [ite_eq_right hle]
    have h1 : (B.leftEnd b.1).val ≤ m.val + 1 := b.2.1
    have h2 : ¬ (B.leftEnd b.1).val ≤ m.val := hle
    exact B.map_bwd_gen_eq_zero m.castSucc (by simp [D.dir_left]) b.1
      (Fin.ext (by change (B.leftEnd b.1).val = m.val + 1; omega))

private lemma iVMap_gen_of_active (s : ℤ) (B : ZigzagIntervalBasis (D.valleyRep s))
    (b : {b : Fin B.numBars // B.leftEnd b ≤ apex m ∧ apex m ≤ B.rightEnd b}) :
    D.iVMap s (B.gen b.1 (apex m)) =
      if rightNb m ≤ B.rightEnd b.1 then B.gen b.1 (rightNb m) else 0 := by
  by_cases hge : rightNb m ≤ B.rightEnd b.1
  · rw [ite_eq_left hge]
    exact B.map_fwd_gen m.succ (by simp [D.dir_right]) b.1 b.2.1 hge
  · rw [ite_eq_right hge]
    have h1 : m.val + 1 ≤ (B.rightEnd b.1).val := b.2.2
    have h2 : ¬ m.val + 2 ≤ (B.rightEnd b.1).val := hge
    exact B.map_fwd_gen_eq_zero m.succ (by simp [D.dir_right]) b.1
      (Fin.ext (by change (B.rightEnd b.1).val = m.val + 1; omega))

private lemma repr_iUMap_eq (s : ℤ) (B : ZigzagIntervalBasis (D.valleyRep s))
    (a : (D.valleyRep s).obj ((Paths.of (OrientedPathQuiver _ (zigzagFlipDir dir m))).obj ⟨apex m⟩))
    (b₀ : {b : Fin B.numBars // B.leftEnd b ≤ leftNb m ∧ leftNb m ≤ B.rightEnd b}) :
    (B.vertexBasis (leftNb m)).repr (D.iUMap s a) b₀ =
      if ha : apex m ≤ B.rightEnd b₀.1 then
        (B.vertexBasis (apex m)).repr a ⟨b₀.1, le_trans b₀.2.1 (le_of_lt leftNb_lt_apex), ha⟩
      else 0 := by
  rw [repr_map_of_gen_ite B (D.iUMap s) (fun t ↦ B.leftEnd t ≤ leftNb m)
    (D.iUMap_gen_of_active s B) a b₀ b₀.2.1]
  have hl : B.leftEnd b₀.1 ≤ apex m := le_trans b₀.2.1 (le_of_lt leftNb_lt_apex)
  by_cases ha : apex m ≤ B.rightEnd b₀.1
  · rw [dite_eq_left ⟨hl, ha⟩, dite_eq_left ha]
  · rw [dite_eq_right (fun h ↦ ha h.2), dite_eq_right ha]

private lemma repr_iVMap_eq (s : ℤ) (B : ZigzagIntervalBasis (D.valleyRep s))
    (a : (D.valleyRep s).obj ((Paths.of (OrientedPathQuiver _ (zigzagFlipDir dir m))).obj ⟨apex m⟩))
    (b₀ : {b : Fin B.numBars // B.leftEnd b ≤ rightNb m ∧ rightNb m ≤ B.rightEnd b}) :
    (B.vertexBasis (rightNb m)).repr (D.iVMap s a) b₀ =
      if ha : B.leftEnd b₀.1 ≤ apex m then
        (B.vertexBasis (apex m)).repr a ⟨b₀.1, ha, le_trans (le_of_lt apex_lt_rightNb) b₀.2.2⟩
      else 0 := by
  rw [repr_map_of_gen_ite B (D.iVMap s) (fun t ↦ rightNb m ≤ B.rightEnd t)
    (D.iVMap_gen_of_active s B) a b₀ b₀.2.2]
  have hr : apex m ≤ B.rightEnd b₀.1 := le_trans (le_of_lt apex_lt_rightNb) b₀.2.2
  by_cases ha : B.leftEnd b₀.1 ≤ apex m
  · rw [dite_eq_left ⟨ha, hr⟩, dite_eq_left ha]
  · rw [dite_eq_right (fun h ↦ ha h.1), dite_eq_right ha]

private lemma gen_mem_ker_iU_inf_ker_iV (s : ℤ) (B : ZigzagIntervalBasis (D.valleyRep s))
    {b : Fin B.numBars} (hb : (B.leftEnd b, B.rightEnd b) = (apex m, apex m)) :
    B.gen b (apex m) ∈ LinearMap.ker (D.iUMap s) ⊓ LinearMap.ker (D.iVMap s) :=
  ⟨B.map_bwd_gen_eq_zero m.castSucc (by simp [D.dir_left]) b (congrArg Prod.fst hb),
   B.map_fwd_gen_eq_zero m.succ (by simp [D.dir_right]) b (congrArg Prod.snd hb)⟩

private lemma finrank_ker_iU_inf_ker_iV (s : ℤ) (B : ZigzagIntervalBasis (D.valleyRep s)) :
    Module.finrank k ↥(LinearMap.ker (D.iUMap s) ⊓ LinearMap.ker (D.iVMap s)) =
      Fintype.card (ApexSingletonIdx B) := by
  let K := LinearMap.ker (D.iUMap s) ⊓ LinearMap.ker (D.iVMap s)
  let vG : ApexSingletonIdx B → ↥K :=
    fun g ↦ ⟨B.gen g.1 (apex m), D.gen_mem_ker_iU_inf_ker_iV s B g.2⟩
  let emb : ApexSingletonIdx B →
      {b : Fin B.numBars // B.leftEnd b ≤ apex m ∧ apex m ≤ B.rightEnd b} :=
    fun g ↦ ⟨g.1, le_of_eq (congrArg Prod.fst g.2), le_of_eq (congrArg Prod.snd g.2).symm⟩
  have hemb_inj : Function.Injective emb := by
    intro g₁ g₂ h; apply Subtype.ext; injection h
  have hLI : LinearIndependent k vG :=
    LinearIndependent.of_comp K.subtype ((B.linearIndependent_gen (apex m)).comp emb hemb_inj)
  have hSpan : ⊤ ≤ Submodule.span k (Set.range vG) := by
    intro x _
    have haU : D.iUMap s x.1 = 0 := x.2.1
    have haV : D.iVMap s x.1 = 0 := x.2.2
    have ha_sum : x.1 = ∑ g : ApexSingletonIdx B,
        ((B.vertexBasis (apex m)).repr x.1 (emb g)) • B.gen g.1 (apex m) := by
      conv_lhs => rw [← (B.vertexBasis (apex m)).sum_repr x.1]
      have hvanish : ∀ t : {b : Fin B.numBars // B.leftEnd b ≤ apex m ∧ apex m ≤ B.rightEnd b},
          (B.leftEnd t.1, B.rightEnd t.1) ≠ (apex m, apex m) →
            (B.vertexBasis (apex m)).repr x.1 t = 0 := fun t hne ↦ by
        by_cases hl : B.leftEnd t.1 = apex m
        · have hr_val : (B.rightEnd t.1).val ≠ m.val + 1 :=
            fun hv ↦ hne (Prod.ext hl (Fin.ext hv))
          have h1 : m.val + 1 ≤ (B.rightEnd t.1).val := t.2.2
          have hge : rightNb m ≤ B.rightEnd t.1 := by
            change m.val + 2 ≤ (B.rightEnd t.1).val; omega
          have h0 := D.repr_iVMap_eq s B x.1
            ⟨t.1, le_trans t.2.1 (le_of_lt apex_lt_rightNb), hge⟩
          rw [haV, map_zero, Finsupp.coe_zero, Pi.zero_apply, dite_eq_left t.2.1] at h0
          exact h0.symm
        · have hl_val : (B.leftEnd t.1).val ≠ m.val + 1 := fun hv ↦ hl (Fin.ext hv)
          have h1 : (B.leftEnd t.1).val ≤ m.val + 1 := t.2.1
          have hle : B.leftEnd t.1 ≤ leftNb m := by
            change (B.leftEnd t.1).val ≤ m.val; omega
          have h0 := D.repr_iUMap_eq s B x.1
            ⟨t.1, hle, le_trans (le_of_lt leftNb_lt_apex) t.2.2⟩
          rw [haU, map_zero, Finsupp.coe_zero, Pi.zero_apply, dite_eq_left t.2.2] at h0
          exact h0.symm
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb))]
      · rw [Finset.sum_image fun _ _ _ _ h ↦ hemb_inj h]
        exact Finset.sum_congr rfl fun g _ ↦ by rw [B.vertexBasis_apply]
      · intro t _ ht_not
        have hne : (B.leftEnd t.1, B.rightEnd t.1) ≠ (apex m, apex m) := fun heq ↦
          ht_not (Finset.mem_image.mpr ⟨⟨t.1, heq⟩, Finset.mem_univ _, Subtype.ext rfl⟩)
        rw [hvanish t hne, zero_smul]
    have hK_eq : x =
        ∑ g : ApexSingletonIdx B, ((B.vertexBasis (apex m)).repr x.1 (emb g)) • vG g :=
      Subtype.ext (ha_sum.trans (by simp [vG]))
    rw [hK_eq]
    exact Submodule.sum_mem _ fun g _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, rfl⟩)
  exact Module.finrank_eq_card_basis (Module.Basis.mk hLI hSpan)

private lemma jUMap_gen_eq_jVMap_gen_of_typeD (r : ℤ) (Bv : ZigzagIntervalBasis (D.valleyRep r))
    {b : Fin Bv.numBars} (hl : Bv.leftEnd b ≤ leftNb m) (hr : rightNb m ≤ Bv.rightEnd b) :
    D.jUMap r (Bv.gen b (leftNb m)) = D.jVMap r (Bv.gen b (rightNb m)) := by
  have ha : Bv.leftEnd b ≤ apex m ∧ apex m ≤ Bv.rightEnd b :=
    ⟨le_trans hl (le_of_lt leftNb_lt_apex), le_trans (le_of_lt apex_lt_rightNb) hr⟩
  have hU : D.iUMap r (Bv.gen b (apex m)) = Bv.gen b (leftNb m) :=
    (D.iUMap_gen_of_active r Bv ⟨b, ha⟩).trans (ite_eq_left hl)
  have hV : D.iVMap r (Bv.gen b (apex m)) = Bv.gen b (rightNb m) :=
    (D.iVMap_gen_of_active r Bv ⟨b, ha⟩).trans (ite_eq_left hr)
  rw [← hU, ← hV]
  exact (D.diamondExact r).jU_comp_iU_eq_jV_comp_iV (Bv.gen b (apex m))

private lemma jUMap_gen_eq_zero_of_typeC (r : ℤ) (Bv : ZigzagIntervalBasis (D.valleyRep r))
    {b : Fin Bv.numBars} (hl : Bv.leftEnd b ≤ leftNb m) (hr : Bv.rightEnd b = apex m) :
    D.jUMap r (Bv.gen b (leftNb m)) = 0 := by
  have ha : Bv.leftEnd b ≤ apex m ∧ apex m ≤ Bv.rightEnd b :=
    ⟨le_trans hl (le_of_lt leftNb_lt_apex), le_of_eq hr.symm⟩
  have hU : D.iUMap r (Bv.gen b (apex m)) = Bv.gen b (leftNb m) :=
    (D.iUMap_gen_of_active r Bv ⟨b, ha⟩).trans (ite_eq_left hl)
  have hV : D.iVMap r (Bv.gen b (apex m)) = 0 :=
    Bv.map_fwd_gen_eq_zero m.succ (by simp [D.dir_right]) b hr
  rw [← hU, (D.diamondExact r).jU_comp_iU_eq_jV_comp_iV, hV, map_zero]

private lemma jVMap_gen_eq_zero_of_typeE (r : ℤ) (Bv : ZigzagIntervalBasis (D.valleyRep r))
    {b : Fin Bv.numBars} (hl : Bv.leftEnd b = apex m) (hr : rightNb m ≤ Bv.rightEnd b) :
    D.jVMap r (Bv.gen b (rightNb m)) = 0 := by
  have ha : Bv.leftEnd b ≤ apex m ∧ apex m ≤ Bv.rightEnd b :=
    ⟨le_of_eq hl, le_trans (le_of_lt apex_lt_rightNb) hr⟩
  have hV : D.iVMap r (Bv.gen b (apex m)) = Bv.gen b (rightNb m) :=
    (D.iVMap_gen_of_active r Bv ⟨b, ha⟩).trans (ite_eq_left hr)
  have hU : D.iUMap r (Bv.gen b (apex m)) = 0 :=
    Bv.map_bwd_gen_eq_zero m.castSucc (by simp [D.dir_left]) b hl
  rw [← hV, ← (D.diamondExact r).jU_comp_iU_eq_jV_comp_iV, hU, map_zero]

private def apexLift (r : ℤ) (Bv' : ZigzagIntervalBasis (D.valleyRep (r - 1)))
    (c : ApexSingletonIdx Bv') :
    (D.peakRep r).obj ((Paths.of (OrientedPathQuiver _ dir)).obj ⟨apex m⟩) :=
  (LinearMap.mem_range.mp <|
    (D.diamondExact r).range_delta_eq_inf_ker.symm ▸
      D.gen_mem_ker_iU_inf_ker_iV (r - 1) Bv' c.2).choose

private lemma delta_apexLift (r : ℤ) (Bv' : ZigzagIntervalBasis (D.valleyRep (r - 1)))
    (c : ApexSingletonIdx Bv') :
    D.delta r (D.apexLift r Bv' c) = Bv'.gen c.1 (apex m) :=
  (LinearMap.mem_range.mp <|
    (D.diamondExact r).range_delta_eq_inf_ker.symm ▸
      D.gen_mem_ker_iU_inf_ker_iV (r - 1) Bv' c.2).choose_spec

private def rawPair {r : ℤ} {D : ZigzagPeakDiamond k dir m}
    (Bv : ZigzagIntervalBasis (D.valleyRep r))
    (Bv' : ZigzagIntervalBasis (D.valleyRep (r - 1))) :
    RawBarIdx Bv Bv' → Fin (L + 3) × Fin (L + 3)
  | Sum.inl b => diamondFlipPair m (Bv.leftEnd b.1, Bv.rightEnd b.1)
  | Sum.inr _ => (apex m, apex m)

private def rawApexGen (r : ℤ) (Bv : ZigzagIntervalBasis (D.valleyRep r))
    (Bv' : ZigzagIntervalBasis (D.valleyRep (r - 1))) :
    RawBarIdx Bv Bv' → (D.peakRep r).obj ((Paths.of (OrientedPathQuiver _ dir)).obj ⟨apex m⟩)
  | Sum.inl b =>
    if Bv.rightEnd b.1 = leftNb m ∨
        (Bv.leftEnd b.1 ≤ leftNb m ∧ rightNb m ≤ Bv.rightEnd b.1) then
      D.jUMap r (Bv.gen b.1 (leftNb m))
    else if Bv.leftEnd b.1 = rightNb m then
      D.jVMap r (Bv.gen b.1 (rightNb m))
    else 0
  | Sum.inr c => D.apexLift r Bv' c

private def rawGen (r : ℤ) (Bv : ZigzagIntervalBasis (D.valleyRep r))
    (Bv' : ZigzagIntervalBasis (D.valleyRep (r - 1)))
    (x : RawBarIdx Bv Bv') (w : Fin (L + 3)) :
    (D.peakRep r).obj ((Paths.of (OrientedPathQuiver _ dir)).obj ⟨w⟩) :=
  if hw : w = apex m then hw ▸ D.rawApexGen r Bv Bv' x
  else match x with
    | Sum.inl b => (D.vertexEquiv r w hw).symm (Bv.gen b.1 w)
    | Sum.inr _ => 0

private lemma rawGen_apex (r : ℤ) (Bv : ZigzagIntervalBasis (D.valleyRep r))
    (Bv' : ZigzagIntervalBasis (D.valleyRep (r - 1))) (x : RawBarIdx Bv Bv') :
    D.rawGen r Bv Bv' x (apex m) = D.rawApexGen r Bv Bv' x := by simp [rawGen]

private lemma rawGen_inl_of_ne_apex (r : ℤ) (Bv : ZigzagIntervalBasis (D.valleyRep r))
    (Bv' : ZigzagIntervalBasis (D.valleyRep (r - 1))) (b : LeftBarIdx Bv)
    {w : Fin (L + 3)} (hw : w ≠ apex m) :
    D.rawGen r Bv Bv' (Sum.inl b) w = (D.vertexEquiv r w hw).symm (Bv.gen b.1 w) := by
  simp [rawGen, hw]

private lemma rawGen_inr_of_ne_apex (r : ℤ) (Bv : ZigzagIntervalBasis (D.valleyRep r))
    (Bv' : ZigzagIntervalBasis (D.valleyRep (r - 1))) (c : ApexSingletonIdx Bv')
    {w : Fin (L + 3)} (hw : w ≠ apex m) :
    D.rawGen r Bv Bv' (Sum.inr c) w = 0 := by simp [rawGen, hw]

private lemma raw_end_le (r : ℤ) (Bv : ZigzagIntervalBasis (D.valleyRep r))
    (Bv' : ZigzagIntervalBasis (D.valleyRep (r - 1))) (x : RawBarIdx Bv Bv') :
    (rawPair Bv Bv' x).1 ≤ (rawPair Bv Bv' x).2 := by
  rcases x with b | _ <;> [exact diamondFlipPair_le (Bv.end_le b.1); exact le_rfl]

private lemma raw_gen_eq_zero (r : ℤ) (Bv : ZigzagIntervalBasis (D.valleyRep r))
    (Bv' : ZigzagIntervalBasis (D.valleyRep (r - 1)))
    (x : RawBarIdx Bv Bv') (w : Fin (L + 3))
    (hw_not : ¬ ((rawPair Bv Bv' x).1 ≤ w ∧ w ≤ (rawPair Bv Bv' x).2)) :
    D.rawGen r Bv Bv' x w = 0 := by
  by_cases hw : w = apex m
  · subst hw; rw [D.rawGen_apex]
    rcases x with b | _
    · have hnot := (mem_diamondFlipPair_apex_iff (Bv.end_le b.1) b.2).not.mp hw_not
      dsimp [rawApexGen]; split_ifs with h1 h2
      · exact h1.elim (fun hB ↦ absurd (Or.inl hB) hnot) (fun hD ↦ absurd (Or.inr (Or.inl hD)) hnot)
      · exact absurd (Or.inr (Or.inr h2)) hnot
      · rfl
    · exact absurd ⟨le_rfl, le_rfl⟩ hw_not
  · rcases x with b | c
    · rw [D.rawGen_inl_of_ne_apex r Bv Bv' b hw,
        Bv.gen_eq_zero b.1 w ((mem_diamondFlipPair_iff_of_ne_apex (Bv.end_le b.1) b.2 hw).not.mp
          hw_not),
        map_zero]
    · exact D.rawGen_inr_of_ne_apex r Bv Bv' c hw

private lemma outer_castSucc_ne_apex {i : Fin (L + 2)} (h2 : i ≠ m.succ) :
    i.castSucc ≠ apex m := fun h ↦
  h2 (Fin.ext (show i.val = m.val + 1 from congrArg Fin.val h))

private lemma outer_succ_ne_apex {i : Fin (L + 2)} (h1 : i ≠ m.castSucc) :
    i.succ ≠ apex m := fun h ↦
  h1 (Fin.ext (show i.val = m.val from Nat.succ.inj (congrArg Fin.val h)))

private lemma raw_map_fwd_gen (r : ℤ) (Bv : ZigzagIntervalBasis (D.valleyRep r))
    (Bv' : ZigzagIntervalBasis (D.valleyRep (r - 1)))
    (i : Fin (L + 2)) (hi : dir i = true) (x : RawBarIdx Bv Bv')
    (h1 : (rawPair Bv Bv' x).1 ≤ i.castSucc) (h2 : i.succ ≤ (rawPair Bv Bv' x).2) :
    ((D.peakRep r).map ((Paths.of (OrientedPathQuiver _ dir)).map
        (OrientedPathQuiver.forwardArrow i hi))).hom
        (D.rawGen r Bv Bv' x i.castSucc) =
      D.rawGen r Bv Bv' x i.succ := by
  rcases x with b | _
  · have hi_ne_succ : i ≠ m.succ := fun h ↦ by rw [h, D.dir_right] at hi; cases hi
    by_cases hi_cast : i = m.castSucc
    · subst hi_cast
      have hBD := diamondFlipPair_fwd_into_apex (Bv.end_le b.1) h1 h2
      rw [D.rawGen_inl_of_ne_apex r Bv Bv' b leftNb_ne_apex,
        show D.rawGen r Bv Bv' (Sum.inl b) (apex m) = D.rawApexGen r Bv Bv' (Sum.inl b) from
          D.rawGen_apex r Bv Bv' (Sum.inl b)]
      dsimp [rawApexGen]; rw [ite_eq_left hBD]
    · have hc_ne := outer_castSucc_ne_apex (m := m) hi_ne_succ
      have hs_ne := outer_succ_ne_apex (m := m) hi_cast
      have hmem_c := (mem_diamondFlipPair_iff_of_ne_apex (Bv.end_le b.1) b.2 hc_ne).mp
        ⟨h1, le_trans (le_of_lt Fin.castSucc_lt_succ) h2⟩
      have hmem_s := (mem_diamondFlipPair_iff_of_ne_apex (Bv.end_le b.1) b.2 hs_ne).mp
        ⟨le_trans h1 (le_of_lt Fin.castSucc_lt_succ), h2⟩
      rw [D.rawGen_inl_of_ne_apex r Bv Bv' b hc_ne, D.rawGen_inl_of_ne_apex r Bv Bv' b hs_ne]
      apply (D.vertexEquiv r i.succ hs_ne).injective
      rw [D.map_fwd_outer r i hi_cast hi_ne_succ hi hc_ne hs_ne,
        LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
      exact Bv.map_fwd_gen i (by rw [zigzagFlipDir_of_ne dir m hi_cast hi_ne_succ]; exact hi)
        b.1 hmem_c.1 hmem_s.2
  · exact absurd (lt_of_le_of_lt h1 (lt_of_lt_of_le Fin.castSucc_lt_succ h2)) (lt_irrefl _)

private lemma raw_map_fwd_gen_eq_zero (r : ℤ) (Bv : ZigzagIntervalBasis (D.valleyRep r))
    (Bv' : ZigzagIntervalBasis (D.valleyRep (r - 1)))
    (i : Fin (L + 2)) (hi : dir i = true) (x : RawBarIdx Bv Bv')
    (hreq : (rawPair Bv Bv' x).2 = i.castSucc) :
    ((D.peakRep r).map ((Paths.of (OrientedPathQuiver _ dir)).map
        (OrientedPathQuiver.forwardArrow i hi))).hom
        (D.rawGen r Bv Bv' x i.castSucc) = 0 := by
  have hi_ne_succ : i ≠ m.succ := fun h ↦ by rw [h, D.dir_right] at hi; cases hi
  rcases x with b | _
  · by_cases hi_cast : i = m.castSucc
    · subst hi_cast
      have ⟨hl, hr⟩ := diamondFlipPair_right_eq_leftNb (Bv.end_le b.1) hreq
      rw [D.rawGen_inl_of_ne_apex r Bv Bv' b leftNb_ne_apex]
      exact D.jUMap_gen_eq_zero_of_typeC r Bv hl hr
    · have hc_ne := outer_castSucc_ne_apex (m := m) hi_ne_succ
      have hs_ne := outer_succ_ne_apex (m := m) hi_cast
      rw [D.rawGen_inl_of_ne_apex r Bv Bv' b hc_ne]
      by_cases hmem_c : Bv.leftEnd b.1 ≤ i.castSucc ∧ i.castSucc ≤ Bv.rightEnd b.1
      · have hns : ¬ (i.succ ≤ Bv.rightEnd b.1) := fun hs ↦ by
          have hs' := (mem_diamondFlipPair_iff_of_ne_apex (Bv.end_le b.1) b.2 hs_ne).mpr
            ⟨le_trans hmem_c.1 (le_of_lt Fin.castSucc_lt_succ), hs⟩
          exact not_le_of_gt Fin.castSucc_lt_succ (hreq ▸ hs'.2)
        have hq_eq : Bv.rightEnd b.1 = i.castSucc := by
          have h2 : i.val ≤ (Bv.rightEnd b.1).val := hmem_c.2
          have h3 : ¬ (i.val + 1 ≤ (Bv.rightEnd b.1).val) := hns
          exact Fin.ext (by simp only [Fin.val_castSucc]; omega)
        apply (D.vertexEquiv r i.succ hs_ne).injective
        rw [D.map_fwd_outer r i hi_cast hi_ne_succ hi hc_ne hs_ne,
          LinearEquiv.apply_symm_apply, map_zero]
        exact Bv.map_fwd_gen_eq_zero i
          (by rw [zigzagFlipDir_of_ne dir m hi_cast hi_ne_succ]; exact hi) b.1 hq_eq
      · rw [Bv.gen_eq_zero b.1 i.castSucc hmem_c, map_zero, map_zero]
  · exact absurd hreq.symm (outer_castSucc_ne_apex (m := m) hi_ne_succ)

private lemma raw_map_bwd_gen (r : ℤ) (Bv : ZigzagIntervalBasis (D.valleyRep r))
    (Bv' : ZigzagIntervalBasis (D.valleyRep (r - 1)))
    (i : Fin (L + 2)) (hi : dir i = false) (x : RawBarIdx Bv Bv')
    (h1 : (rawPair Bv Bv' x).1 ≤ i.castSucc) (h2 : i.succ ≤ (rawPair Bv Bv' x).2) :
    ((D.peakRep r).map ((Paths.of (OrientedPathQuiver _ dir)).map
        (OrientedPathQuiver.backwardArrow i hi))).hom
        (D.rawGen r Bv Bv' x i.succ) =
      D.rawGen r Bv Bv' x i.castSucc := by
  rcases x with b | _
  · have hi_ne_cast : i ≠ m.castSucc := fun h ↦ by rw [h, D.dir_left] at hi; cases hi
    by_cases hi_succ : i = m.succ
    · subst hi_succ
      have hDF := diamondFlipPair_bwd_into_apex (Bv.end_le b.1) h1 h2
      rw [D.rawGen_inl_of_ne_apex r Bv Bv' b rightNb_ne_apex,
        show D.rawGen r Bv Bv' (Sum.inl b) m.succ.castSucc =
            D.rawApexGen r Bv Bv' (Sum.inl b) from
          D.rawGen_apex r Bv Bv' (Sum.inl b)]
      dsimp [rawApexGen]
      rcases hDF with hD | hF
      · rw [ite_eq_left (Or.inr hD)]
        exact (D.jUMap_gen_eq_jVMap_gen_of_typeD r Bv hD.1 hD.2).symm
      · have hnotBD : ¬ (Bv.rightEnd b.1 = leftNb m ∨
            (Bv.leftEnd b.1 ≤ leftNb m ∧ rightNb m ≤ Bv.rightEnd b.1)) := by
          have hle : (Bv.leftEnd b.1).val ≤ (Bv.rightEnd b.1).val := Bv.end_le b.1
          simp only [hF, Fin.le_iff_val_le_val, Fin.ext_iff, val_leftNb, val_rightNb] at hle ⊢
          omega
        rw [ite_eq_right hnotBD, ite_eq_left hF]
    · have hc_ne := outer_castSucc_ne_apex (m := m) hi_succ
      have hs_ne := outer_succ_ne_apex (m := m) hi_ne_cast
      have hmem_c := (mem_diamondFlipPair_iff_of_ne_apex (Bv.end_le b.1) b.2 hc_ne).mp
        ⟨h1, le_trans (le_of_lt Fin.castSucc_lt_succ) h2⟩
      have hmem_s := (mem_diamondFlipPair_iff_of_ne_apex (Bv.end_le b.1) b.2 hs_ne).mp
        ⟨le_trans h1 (le_of_lt Fin.castSucc_lt_succ), h2⟩
      rw [D.rawGen_inl_of_ne_apex r Bv Bv' b hs_ne, D.rawGen_inl_of_ne_apex r Bv Bv' b hc_ne]
      apply (D.vertexEquiv r i.castSucc hc_ne).injective
      rw [D.map_bwd_outer r i hi_ne_cast hi_succ hi hc_ne hs_ne,
        LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
      exact Bv.map_bwd_gen i (by rw [zigzagFlipDir_of_ne dir m hi_ne_cast hi_succ]; exact hi)
        b.1 hmem_c.1 hmem_s.2
  · exact absurd (lt_of_le_of_lt h1 (lt_of_lt_of_le Fin.castSucc_lt_succ h2)) (lt_irrefl _)

private lemma raw_map_bwd_gen_eq_zero (r : ℤ) (Bv : ZigzagIntervalBasis (D.valleyRep r))
    (Bv' : ZigzagIntervalBasis (D.valleyRep (r - 1)))
    (i : Fin (L + 2)) (hi : dir i = false) (x : RawBarIdx Bv Bv')
    (hleq : (rawPair Bv Bv' x).1 = i.succ) :
    ((D.peakRep r).map ((Paths.of (OrientedPathQuiver _ dir)).map
        (OrientedPathQuiver.backwardArrow i hi))).hom
        (D.rawGen r Bv Bv' x i.succ) = 0 := by
  have hi_ne_cast : i ≠ m.castSucc := fun h ↦ by rw [h, D.dir_left] at hi; cases hi
  rcases x with b | _
  · by_cases hi_succ : i = m.succ
    · subst hi_succ
      have ⟨hl, hr⟩ := diamondFlipPair_left_eq_rightNb (Bv.end_le b.1) hleq
      rw [D.rawGen_inl_of_ne_apex r Bv Bv' b rightNb_ne_apex]
      exact D.jVMap_gen_eq_zero_of_typeE r Bv hl hr
    · have hc_ne := outer_castSucc_ne_apex (m := m) hi_succ
      have hs_ne := outer_succ_ne_apex (m := m) hi_ne_cast
      rw [D.rawGen_inl_of_ne_apex r Bv Bv' b hs_ne]
      by_cases hmem_s : Bv.leftEnd b.1 ≤ i.succ ∧ i.succ ≤ Bv.rightEnd b.1
      · have hnc : ¬ (Bv.leftEnd b.1 ≤ i.castSucc) := fun hc ↦ by
          have hc' := (mem_diamondFlipPair_iff_of_ne_apex (Bv.end_le b.1) b.2 hc_ne).mpr
            ⟨hc, le_trans (le_of_lt Fin.castSucc_lt_succ) hmem_s.2⟩
          exact not_le_of_gt Fin.castSucc_lt_succ (hleq ▸ hc'.1)
        have hp_eq : Bv.leftEnd b.1 = i.succ := by
          have h1 : (Bv.leftEnd b.1).val ≤ i.val + 1 := hmem_s.1
          have h3 : ¬ ((Bv.leftEnd b.1).val ≤ i.val) := hnc
          exact Fin.ext (by simp only [Fin.val_succ]; omega)
        apply (D.vertexEquiv r i.castSucc hc_ne).injective
        rw [D.map_bwd_outer r i hi_ne_cast hi_succ hi hc_ne hs_ne,
          LinearEquiv.apply_symm_apply, map_zero]
        exact Bv.map_bwd_gen_eq_zero i
          (by rw [zigzagFlipDir_of_ne dir m hi_ne_cast hi_succ]; exact hi) b.1 hp_eq
      · rw [Bv.gen_eq_zero b.1 i.succ hmem_s, map_zero, map_zero]
  · exact absurd hleq.symm (outer_succ_ne_apex (m := m) hi_ne_cast)

private def nonApexIdxEquiv {r : ℤ} {D : ZigzagPeakDiamond k dir m}
    (Bv : ZigzagIntervalBasis (D.valleyRep r))
    (Bv' : ZigzagIntervalBasis (D.valleyRep (r - 1)))
    {w : Fin (L + 3)} (hw : w ≠ apex m) :
    {x : RawBarIdx Bv Bv' // (rawPair Bv Bv' x).1 ≤ w ∧ w ≤ (rawPair Bv Bv' x).2} ≃
      {b : Fin Bv.numBars // Bv.leftEnd b ≤ w ∧ w ≤ Bv.rightEnd b} where
  toFun
    | ⟨Sum.inl b, hx⟩ => ⟨b.1, (mem_diamondFlipPair_iff_of_ne_apex (Bv.end_le b.1) b.2 hw).mp hx⟩
    | ⟨Sum.inr _, hx⟩ => absurd (le_antisymm hx.2 hx.1) hw
  invFun y :=
    have hne : (Bv.leftEnd y.1, Bv.rightEnd y.1) ≠ (apex m, apex m) := fun h ↦ by
      have h1 : Bv.leftEnd y.1 = apex m := congrArg Prod.fst h
      have h2 : Bv.rightEnd y.1 = apex m := congrArg Prod.snd h
      exact hw (le_antisymm (h2 ▸ y.2.2) (h1 ▸ y.2.1))
    ⟨Sum.inl ⟨y.1, hne⟩, (mem_diamondFlipPair_iff_of_ne_apex (Bv.end_le y.1) hne hw).mpr y.2⟩
  left_inv
    | ⟨Sum.inl _, _⟩ => rfl
    | ⟨Sum.inr _, hx⟩ => absurd (le_antisymm hx.2 hx.1) hw
  right_inv _ := rfl

private def nonApexRawBasis (r : ℤ) (Bv : ZigzagIntervalBasis (D.valleyRep r))
    (Bv' : ZigzagIntervalBasis (D.valleyRep (r - 1)))
    {w : Fin (L + 3)} (hw : w ≠ apex m) :
    Module.Basis
      {x : RawBarIdx Bv Bv' // (rawPair Bv Bv' x).1 ≤ w ∧ w ≤ (rawPair Bv Bv' x).2} k
      ((D.peakRep r).obj ((Paths.of (OrientedPathQuiver _ dir)).obj ⟨w⟩)) :=
  ((Bv.vertexBasis w).reindex (nonApexIdxEquiv Bv Bv' hw).symm).map
    (D.vertexEquiv r w hw).symm

private lemma nonApexRawBasis_apply (r : ℤ) (Bv : ZigzagIntervalBasis (D.valleyRep r))
    (Bv' : ZigzagIntervalBasis (D.valleyRep (r - 1)))
    {w : Fin (L + 3)} (hw : w ≠ apex m)
    (s : {x : RawBarIdx Bv Bv' // (rawPair Bv Bv' x).1 ≤ w ∧ w ≤ (rawPair Bv Bv' x).2}) :
    D.nonApexRawBasis r Bv Bv' hw s = D.rawGen r Bv Bv' s.1 w := by
  rcases s with ⟨b | _, hs⟩
  · simp [nonApexRawBasis, nonApexIdxEquiv, rawGen_inl_of_ne_apex _ _ _ _ _ hw]
  · exact absurd (le_antisymm hs.2 hs.1) hw

private lemma delta_rawApexGen_inl (r : ℤ) (Bv : ZigzagIntervalBasis (D.valleyRep r))
    (Bv' : ZigzagIntervalBasis (D.valleyRep (r - 1))) (b : LeftBarIdx Bv) :
    D.delta r (D.rawApexGen r Bv Bv' (Sum.inl b)) = 0 := by
  have hker := (D.diamondExact r).ker_delta_eq_sup_range
  have hjU : ∀ u, D.delta r (D.jUMap r u) = 0 := fun u ↦
    LinearMap.mem_ker.mp (hker.symm ▸ Submodule.mem_sup_left ⟨u, rfl⟩)
  have hjV : ∀ v, D.delta r (D.jVMap r v) = 0 := fun v ↦
    LinearMap.mem_ker.mp (hker.symm ▸ Submodule.mem_sup_right ⟨v, rfl⟩)
  dsimp [rawApexGen]; split_ifs <;> [exact hjU _; exact hjV _; exact map_zero _]

private lemma repr_sum_inl_gen_ite (r : ℤ) (Bv : ZigzagIntervalBasis (D.valleyRep r))
    (Bv' : ZigzagIntervalBasis (D.valleyRep (r - 1))) (w : Fin (L + 3))
    (P : LeftBarIdx Bv → Prop) [DecidablePred P]
    (c : {x : RawBarIdx Bv Bv' //
      (rawPair Bv Bv' x).1 ≤ apex m ∧ apex m ≤ (rawPair Bv Bv' x).2} → k)
    (b₀ : {b' : Fin Bv.numBars // Bv.leftEnd b' ≤ w ∧ w ≤ Bv.rightEnd b'}) :
    (Bv.vertexBasis w).repr
      (∑ s : {x : RawBarIdx Bv Bv' //
          (rawPair Bv Bv' x).1 ≤ apex m ∧ apex m ≤ (rawPair Bv Bv' x).2},
        match s.1 with
        | Sum.inl b' => if P b' then c s • Bv.gen b'.1 w else 0
        | Sum.inr _ => 0) b₀ =
      ∑ s : {x : RawBarIdx Bv Bv' //
          (rawPair Bv Bv' x).1 ≤ apex m ∧ apex m ≤ (rawPair Bv Bv' x).2},
        match s.1 with
        | Sum.inl b' => if P b' ∧ b'.1 = b₀.1 then c s else 0
        | Sum.inr _ => 0 := by
  let proj : ((D.valleyRep r).obj
      ((Paths.of (OrientedPathQuiver _ (zigzagFlipDir dir m))).obj ⟨w⟩) : Type u) →ₗ[k] k :=
    (Finsupp.lapply b₀).comp (Bv.vertexBasis w).repr.toLinearMap
  change proj _ = _; rw [map_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rcases s with ⟨b' | _, _⟩
  · dsimp only
    split_ifs with h1 h2 h2
    · rw [map_smul, smul_eq_mul]
      change _ * ((Bv.vertexBasis w).repr _ b₀) = _
      rw [vertexBasis_repr_gen, ite_eq_left h2.2, mul_one]
    · rw [map_smul, smul_eq_mul]
      change _ * ((Bv.vertexBasis w).repr _ b₀) = 0
      rw [vertexBasis_repr_gen, ite_eq_right (fun hv ↦ h2 ⟨h1, hv⟩), mul_zero]
    · exact absurd h2.1 h1
    · exact map_zero _
  · exact map_zero _

private lemma raw_linearIndependent_apex (r : ℤ) (Bv : ZigzagIntervalBasis (D.valleyRep r))
    (Bv' : ZigzagIntervalBasis (D.valleyRep (r - 1))) :
    LinearIndependent k
      (fun s : {x : RawBarIdx Bv Bv' //
        (rawPair Bv Bv' x).1 ≤ apex m ∧ apex m ≤ (rawPair Bv Bv' x).2} ↦
        D.rawGen r Bv Bv' s.1 (apex m)) := by
  let S := {x : RawBarIdx Bv Bv' //
    (rawPair Bv Bv' x).1 ≤ apex m ∧ apex m ≤ (rawPair Bv Bv' x).2}
  simp only [D.rawGen_apex]; rw [Fintype.linearIndependent_iff]; intro c hc
  have h_inr : ∀ d : ApexSingletonIdx Bv', c ⟨Sum.inr d, le_rfl, le_rfl⟩ = 0 := by
    have hδ := congrArg (D.delta r) hc; rw [map_zero, map_sum] at hδ
    let inrS : ApexSingletonIdx Bv' → S := fun d ↦ ⟨Sum.inr d, le_rfl, le_rfl⟩
    have hinr_inj : Function.Injective inrS := fun _ _ h ↦ Sum.inr.inj (Subtype.ext_iff.mp h)
    have hδ_eq : (∑ s : S, D.delta r (c s • D.rawApexGen r Bv Bv' s.1)) =
        ∑ d : ApexSingletonIdx Bv', c (inrS d) • Bv'.gen d.1 (apex m) := by
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image inrS))]
      · rw [Finset.sum_image fun _ _ _ _ h ↦ hinr_inj h]
        exact Finset.sum_congr rfl fun d _ ↦ by
          rw [map_smul]; exact congrArg (c (inrS d) • ·) (D.delta_apexLift r Bv' d)
      · rintro ⟨b | d, _⟩ _ hnot
        · rw [map_smul, D.delta_rawApexGen_inl, smul_zero]
        · exact absurd (Finset.mem_image.mpr ⟨d, Finset.mem_univ _, rfl⟩) hnot
    rw [hδ_eq] at hδ
    let emb' : ApexSingletonIdx Bv' →
        {b : Fin Bv'.numBars // Bv'.leftEnd b ≤ apex m ∧ apex m ≤ Bv'.rightEnd b} :=
      fun d ↦ ⟨d.1, le_of_eq (congrArg Prod.fst d.2), le_of_eq (congrArg Prod.snd d.2).symm⟩
    have hLI' := (Bv'.linearIndependent_gen (apex m)).comp emb'
      (by intro d₁ d₂ h; apply Subtype.ext; injection h)
    exact Fintype.linearIndependent_iff.mp hLI' (fun d ↦ c (inrS d)) hδ
  let isBD : LeftBarIdx Bv → Prop := fun b ↦
    Bv.rightEnd b.1 = leftNb m ∨ (Bv.leftEnd b.1 ≤ leftNb m ∧ rightNb m ≤ Bv.rightEnd b.1)
  let uVec : (D.valleyRep r).obj
      ((Paths.of (OrientedPathQuiver _ (zigzagFlipDir dir m))).obj ⟨leftNb m⟩) :=
    ∑ s : S, match s.1 with
      | Sum.inl b => if isBD b then c s • Bv.gen b.1 (leftNb m) else 0
      | Sum.inr _ => 0
  let vVec : (D.valleyRep r).obj
      ((Paths.of (OrientedPathQuiver _ (zigzagFlipDir dir m))).obj ⟨rightNb m⟩) :=
    -(∑ s : S, match s.1 with
      | Sum.inl b => if Bv.leftEnd b.1 = rightNb m then c s • Bv.gen b.1 (rightNb m) else 0
      | Sum.inr _ => 0)
  have hjU_eq_jV : D.jUMap r uVec = D.jVMap r vVec := by
    rw [← sub_eq_zero]
    have hsplit : D.jUMap r uVec - D.jVMap r vVec =
        ∑ s : S, c s • D.rawApexGen r Bv Bv' s.1 := by
      dsimp only [uVec, vVec]
      rw [map_neg, sub_neg_eq_add, map_sum, map_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rcases s with ⟨b | d, hs⟩
      · dsimp only [rawApexGen, isBD]
        by_cases hBD : Bv.rightEnd b.1 = leftNb m ∨
            (Bv.leftEnd b.1 ≤ leftNb m ∧ rightNb m ≤ Bv.rightEnd b.1)
        · have hnotF : Bv.leftEnd b.1 ≠ rightNb m := fun hF ↦ by
            have hle : (Bv.leftEnd b.1).val ≤ (Bv.rightEnd b.1).val := Bv.end_le b.1
            simp only [hF, Fin.le_iff_val_le_val, Fin.ext_iff, val_leftNb, val_rightNb]
              at hle hBD
            omega
          rw [ite_eq_left hBD, ite_eq_right hnotF, ite_eq_left hBD, map_zero, add_zero, map_smul]
        · have hF : Bv.leftEnd b.1 = rightNb m := by
            rcases (mem_diamondFlipPair_apex_iff (Bv.end_le b.1) b.2).mp hs with h1 | h2 | h3
            · exact absurd (Or.inl h1) hBD
            · exact absurd (Or.inr h2) hBD
            · exact h3
          rw [ite_eq_right hBD, ite_eq_left hF, ite_eq_right hBD, ite_eq_left hF, map_zero,
            zero_add, map_smul]
      · rw [h_inr d, zero_smul, map_zero, map_zero, add_zero]
    rw [hsplit, hc]
  obtain ⟨a, haU, haV⟩ := (D.diamondExact r).eq_iff_exists uVec vVec |>.mp hjU_eq_jV
  have hu_repr : ∀ (b : LeftBarIdx Bv) (hs : (rawPair Bv Bv' (Sum.inl b)).1 ≤ apex m ∧
        apex m ≤ (rawPair Bv Bv' (Sum.inl b)).2) (hBD : isBD b)
      (hbL : Bv.leftEnd b.1 ≤ leftNb m ∧ leftNb m ≤ Bv.rightEnd b.1),
      (Bv.vertexBasis (leftNb m)).repr uVec ⟨b.1, hbL⟩ = c ⟨Sum.inl b, hs⟩ := by
    intro b hs hBD hbL
    rw [D.repr_sum_inl_gen_ite r Bv Bv' (leftNb m) isBD c ⟨b.1, hbL⟩,
      Finset.sum_eq_single ⟨Sum.inl b, hs⟩]
    · exact ite_eq_left ⟨hBD, rfl⟩
    · rintro ⟨b' | _, _⟩ _ hne
      · exact ite_eq_right fun ⟨_, hv⟩ ↦ hne (Subtype.ext (congrArg Sum.inl (Subtype.ext hv)))
      · rfl
    · exact fun hnot ↦ absurd (Finset.mem_univ _) hnot
  rintro ⟨b | d, hs⟩
  · rcases (mem_diamondFlipPair_apex_iff (Bv.end_le b.1) b.2).mp hs with hB | hD | hF
    · have hbL : Bv.leftEnd b.1 ≤ leftNb m ∧ leftNb m ≤ Bv.rightEnd b.1 :=
        ⟨hB ▸ Bv.end_le b.1, le_of_eq hB.symm⟩
      have hnot_apex : ¬ (apex m ≤ Bv.rightEnd b.1) := hB ▸ not_le_of_gt leftNb_lt_apex
      have h1 := D.repr_iUMap_eq r Bv a ⟨b.1, hbL⟩
      rw [haU, hu_repr b hs (Or.inl hB) hbL, dite_eq_right hnot_apex] at h1
      exact h1
    · have hbL : Bv.leftEnd b.1 ≤ leftNb m ∧ leftNb m ≤ Bv.rightEnd b.1 :=
        ⟨hD.1, le_trans (le_of_lt leftNb_lt_apex) (le_trans (le_of_lt apex_lt_rightNb) hD.2)⟩
      have hbR : Bv.leftEnd b.1 ≤ rightNb m ∧ rightNb m ≤ Bv.rightEnd b.1 :=
        ⟨le_trans hD.1 (le_trans (le_of_lt leftNb_lt_apex) (le_of_lt apex_lt_rightNb)), hD.2⟩
      have h1 := D.repr_iUMap_eq r Bv a ⟨b.1, hbL⟩
      rw [haU, hu_repr b hs (Or.inr hD) hbL,
        dite_eq_left (le_trans (le_of_lt apex_lt_rightNb) hD.2)] at h1
      have h2 := D.repr_iVMap_eq r Bv a ⟨b.1, hbR⟩
      rw [haV, dite_eq_left (le_trans hD.1 (le_of_lt leftNb_lt_apex))] at h2
      dsimp only [vVec] at h2
      rw [map_neg, Finsupp.coe_neg, Pi.neg_apply,
        D.repr_sum_inl_gen_ite r Bv Bv' (rightNb m) (fun b' ↦ Bv.leftEnd b'.1 = rightNb m)
          c ⟨b.1, hbR⟩] at h2
      have hsum0 : (∑ s : S, match s.1 with
          | Sum.inl b' => if Bv.leftEnd b'.1 = rightNb m ∧ b'.1 = b.1 then c s else 0
          | Sum.inr _ => 0) = 0 := by
        refine Finset.sum_eq_zero fun s _ ↦ ?_
        rcases s with ⟨b' | _, _⟩
        · exact ite_eq_right fun ⟨hF', hbb⟩ ↦
            not_le_of_gt (lt_trans leftNb_lt_apex apex_lt_rightNb) (hF' ▸ hbb ▸ hD.1)
        · rfl
      rw [hsum0, neg_zero] at h2
      exact h1.trans h2.symm
    · have hbR : Bv.leftEnd b.1 ≤ rightNb m ∧ rightNb m ≤ Bv.rightEnd b.1 :=
        ⟨le_of_eq hF, hF ▸ Bv.end_le b.1⟩
      have hnot_apex : ¬ (Bv.leftEnd b.1 ≤ apex m) := hF ▸ not_le_of_gt apex_lt_rightNb
      have h2 := D.repr_iVMap_eq r Bv a ⟨b.1, hbR⟩
      rw [haV, dite_eq_right hnot_apex] at h2
      dsimp only [vVec] at h2
      rw [map_neg, Finsupp.coe_neg, Pi.neg_apply,
        D.repr_sum_inl_gen_ite r Bv Bv' (rightNb m) (fun b' ↦ Bv.leftEnd b'.1 = rightNb m)
          c ⟨b.1, hbR⟩,
        Finset.sum_eq_single ⟨Sum.inl b, hs⟩
          (by rintro ⟨b' | _, _⟩ _ hne
              · exact ite_eq_right fun ⟨_, hv⟩ ↦
                  hne (Subtype.ext (congrArg Sum.inl (Subtype.ext hv)))
              · rfl)
          (fun hnot ↦ absurd (Finset.mem_univ _) hnot)] at h2
      dsimp only at h2
      rw [ite_eq_left ⟨hF, rfl⟩, neg_eq_zero] at h2
      exact h2
  · exact h_inr d

private lemma raw_span_apex_eq_top (r : ℤ) (Bv : ZigzagIntervalBasis (D.valleyRep r))
    (Bv' : ZigzagIntervalBasis (D.valleyRep (r - 1))) :
    Submodule.span k
      (Set.range (fun s : {x : RawBarIdx Bv Bv' //
        (rawPair Bv Bv' x).1 ≤ apex m ∧ apex m ≤ (rawPair Bv Bv' x).2} ↦
        D.rawGen r Bv Bv' s.1 (apex m))) = ⊤ := by
  have : FiniteDimensional k
      ((D.valleyRep r).obj
        ((Paths.of (OrientedPathQuiver _ (zigzagFlipDir dir m))).obj ⟨apex m⟩)) :=
    (TauCeti.isFinDim_iff.mp (D.finDim_valley r)) _
  have : FiniteDimensional k
      ((D.valleyRep r).obj
        ((Paths.of (OrientedPathQuiver _ (zigzagFlipDir dir m))).obj ⟨leftNb m⟩)) :=
    (TauCeti.isFinDim_iff.mp (D.finDim_valley r)) _
  have : FiniteDimensional k
      ((D.valleyRep r).obj
        ((Paths.of (OrientedPathQuiver _ (zigzagFlipDir dir m))).obj ⟨rightNb m⟩)) :=
    (TauCeti.isFinDim_iff.mp (D.finDim_valley r)) _
  have : FiniteDimensional k
      ((D.peakRep r).obj ((Paths.of (OrientedPathQuiver _ dir)).obj ⟨apex m⟩)) :=
    (TauCeti.isFinDim_iff.mp (D.finDim_peak r)) _
  refine Submodule.eq_top_of_finrank_eq ?_
  rw [finrank_span_eq_card (D.raw_linearIndependent_apex r Bv Bv')]
  let nA := Fintype.card {b : Fin Bv.numBars // Bv.leftEnd b ≤ apex m ∧ apex m ≤ Bv.rightEnd b}
  let nU := Fintype.card {b : Fin Bv.numBars // Bv.leftEnd b ≤ leftNb m ∧ leftNb m ≤ Bv.rightEnd b}
  let nV := Fintype.card
    {b : Fin Bv.numBars // Bv.leftEnd b ≤ rightNb m ∧ rightNb m ≤ Bv.rightEnd b}
  let nG := Fintype.card (ApexSingletonIdx Bv)
  let nG' := Fintype.card (ApexSingletonIdx Bv')
  let nW := Module.finrank k
    ((D.peakRep r).obj ((Paths.of (OrientedPathQuiver _ dir)).obj ⟨apex m⟩))
  let nS := Fintype.card {x : RawBarIdx Bv Bv' //
    (rawPair Bv Bv' x).1 ≤ apex m ∧ apex m ≤ (rawPair Bv Bv' x).2}
  let nSL := Fintype.card {b : Fin Bv.numBars //
    (Bv.leftEnd b, Bv.rightEnd b) ≠ (apex m, apex m) ∧
      (diamondFlipPair m (Bv.leftEnd b, Bv.rightEnd b)).1 ≤ apex m ∧
      apex m ≤ (diamondFlipPair m (Bv.leftEnd b, Bv.rightEnd b)).2}
  have hMV : nA + nW = nU + nV + nG + nG' := by
    have h := (D.diamondExact r).finrank_A_add_finrank_W
    rw [D.finrank_ker_iU_inf_ker_iV r Bv, D.finrank_ker_iU_inf_ker_iV (r - 1) Bv',
      Module.finrank_eq_card_basis (Bv.vertexBasis (apex m)),
      Module.finrank_eq_card_basis (Bv.vertexBasis (leftNb m)),
      Module.finrank_eq_card_basis (Bv.vertexBasis (rightNb m))] at h
    exact h
  have hS : nS = nSL + nG' := by
    dsimp only [nS, nSL, nG']; rw [← Fintype.card_sum]
    exact Fintype.card_congr
      { toFun := fun s ↦ match s with
          | ⟨Sum.inl b, hs⟩ => Sum.inl ⟨b.1, b.2, hs⟩
          | ⟨Sum.inr c, _⟩ => Sum.inr c
        invFun := fun y ↦ match y with
          | Sum.inl b => ⟨Sum.inl ⟨b.1, b.2.1⟩, b.2.2⟩
          | Sum.inr c => ⟨Sum.inr c, le_rfl, le_rfl⟩
        left_inv := by rintro ⟨_ | _, _⟩ <;> rfl
        right_inv := by rintro (_ | _) <;> rfl }
  have hpt : nA + nSL = nU + nV + nG := by
    dsimp only [nA, nSL, nU, nV, nG, ApexSingletonIdx]
    rw [card_subtype_eq_sum_boole, card_subtype_eq_sum_boole, card_subtype_eq_sum_boole,
      card_subtype_eq_sum_boole, card_subtype_eq_sum_boole,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ ↦ diamondFlipPair_apex_indicator_eq (Bv.end_le b)
  change nS = nW; omega

/-- **Explicit 7-case Mayer–Vietoris diamond interval basis**: given interval bases `Bv` of
`D.valleyRep r` and `Bv'` of `D.valleyRep (r - 1)`, constructs an explicit `ZigzagIntervalBasis`
of `D.peakRep r` indexed by the non-singleton-apex degree-`r` valley bars (transformed by
`diamondFlipPair m`) together with the singleton-apex degree-`(r - 1)` valley bars (lifted along
`D.delta r`). -/
def peakIntervalBasis (r : ℤ)
    (Bv : ZigzagIntervalBasis (D.valleyRep r))
    (Bv' : ZigzagIntervalBasis (D.valleyRep (r - 1))) :
    ZigzagIntervalBasis (D.peakRep r) := by
  let ι := RawBarIdx Bv Bv'
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let subE (v : Fin (L + 3)) :
      {idx : Fin (Fintype.card ι) //
        (rawPair Bv Bv' (e idx)).1 ≤ v ∧ v ≤ (rawPair Bv Bv' (e idx)).2} ≃
        {x : ι // (rawPair Bv Bv' x).1 ≤ v ∧ v ≤ (rawPair Bv Bv' x).2} :=
    { toFun := fun s ↦ ⟨e s.1, s.2⟩
      invFun := fun t ↦ ⟨e.symm t.1, by simpa using t.2⟩
      left_inv := fun s ↦ Subtype.ext (e.symm_apply_apply s.1)
      right_inv := fun t ↦ Subtype.ext (e.apply_symm_apply t.1) }
  refine
    { numBars := Fintype.card ι
      leftEnd := fun idx ↦ (rawPair Bv Bv' (e idx)).1
      rightEnd := fun idx ↦ (rawPair Bv Bv' (e idx)).2
      end_le := fun idx ↦ D.raw_end_le r Bv Bv' (e idx)
      gen := fun idx v ↦ D.rawGen r Bv Bv' (e idx) v
      gen_eq_zero := fun idx v h ↦ D.raw_gen_eq_zero r Bv Bv' (e idx) v h
      map_fwd_gen := fun i hi idx h1 h2 ↦ D.raw_map_fwd_gen r Bv Bv' i hi (e idx) h1 h2
      map_fwd_gen_eq_zero := fun i hi idx h1 ↦ D.raw_map_fwd_gen_eq_zero r Bv Bv' i hi (e idx) h1
      map_bwd_gen := fun i hi idx h1 h2 ↦ D.raw_map_bwd_gen r Bv Bv' i hi (e idx) h1 h2
      map_bwd_gen_eq_zero := fun i hi idx h1 ↦ D.raw_map_bwd_gen_eq_zero r Bv Bv' i hi (e idx) h1
      linearIndependent_gen := fun v ↦ ?_
      span_gen_eq_top := fun v ↦ ?_ }
  · have hLI_raw : LinearIndependent k
        (fun t : {x : ι // (rawPair Bv Bv' x).1 ≤ v ∧ v ≤ (rawPair Bv Bv' x).2} ↦
          D.rawGen r Bv Bv' t.1 v) := by
      by_cases hv : v = apex m
      · subst hv; exact D.raw_linearIndependent_apex r Bv Bv'
      · rw [show (fun t : {x : ι // (rawPair Bv Bv' x).1 ≤ v ∧ v ≤ (rawPair Bv Bv' x).2} ↦
            D.rawGen r Bv Bv' t.1 v) = D.nonApexRawBasis r Bv Bv' hv from
          funext fun t ↦ (D.nonApexRawBasis_apply r Bv Bv' hv t).symm]
        exact (D.nonApexRawBasis r Bv Bv' hv).linearIndependent
    exact hLI_raw.comp (subE v) (subE v).injective
  · have hrange : Set.range (fun s : {idx : Fin (Fintype.card ι) //
          (rawPair Bv Bv' (e idx)).1 ≤ v ∧ v ≤ (rawPair Bv Bv' (e idx)).2} ↦
          D.rawGen r Bv Bv' (e s.1) v) =
        Set.range (fun t : {x : ι // (rawPair Bv Bv' x).1 ≤ v ∧ v ≤ (rawPair Bv Bv' x).2} ↦
          D.rawGen r Bv Bv' t.1 v) := by
      ext y; constructor
      · rintro ⟨s, rfl⟩; exact ⟨subE v s, rfl⟩
      · rintro ⟨t, rfl⟩; exact ⟨(subE v).symm t, by simp [subE]⟩
    rw [hrange]
    by_cases hv : v = apex m
    · subst hv; exact D.raw_span_apex_eq_top r Bv Bv'
    · rw [show (fun t : {x : ι // (rawPair Bv Bv' x).1 ≤ v ∧ v ≤ (rawPair Bv Bv' x).2} ↦
          D.rawGen r Bv Bv' t.1 v) = D.nonApexRawBasis r Bv Bv' hv from
        funext fun t ↦ (D.nonApexRawBasis_apply r Bv Bv' hv t).symm]
      exact (D.nonApexRawBasis r Bv Bv' hv).span_eq

/-- Explicit barcode multiset of `D.peakIntervalBasis r Bv Bv'` in terms of `Bv.toMultiset` and
`Bv'.toMultiset`. -/
theorem peakIntervalBasis_toMultiset (r : ℤ)
    (Bv : ZigzagIntervalBasis (D.valleyRep r))
    (Bv' : ZigzagIntervalBasis (D.valleyRep (r - 1))) :
    (D.peakIntervalBasis r Bv Bv').toMultiset =
      ((Bv.toMultiset.filter (fun pq ↦ pq ≠ (apex m, apex m))).map (diamondFlipPair m)) +
        (Bv'.toMultiset.filter (fun pq ↦ pq = (apex m, apex m))) := by
  let ι := RawBarIdx Bv Bv'
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  rw [(D.peakIntervalBasis r Bv Bv').toMultiset_def, Bv.toMultiset_def, Bv'.toMultiset_def]
  change (Finset.univ : Finset (Fin (Fintype.card ι))).val.map (fun idx ↦ rawPair Bv Bv' (e idx)) =
    _
  have he_univ : (Finset.univ : Finset (Fin (Fintype.card ι))).map e.toEmbedding =
      (Finset.univ : Finset ι) := by ext x; simp
  have hmap_e : (Finset.univ : Finset (Fin (Fintype.card ι))).val.map
      (fun idx ↦ rawPair Bv Bv' (e idx)) =
      (Finset.univ : Finset ι).val.map (rawPair Bv Bv') := by
    rw [← he_univ, Finset.map_val, Multiset.map_map]; rfl
  rw [hmap_e]
  have hdisj : Disjoint
      ((Finset.univ : Finset (LeftBarIdx Bv)).map Function.Embedding.inl)
      ((Finset.univ : Finset (ApexSingletonIdx Bv')).map Function.Embedding.inr) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_map.mp hx1 with ⟨_, _, rfl⟩
    rcases Finset.mem_map.mp hx2 with ⟨_, _, h⟩; cases h
  have hsum : (Finset.univ : Finset ι).val =
      (Finset.univ : Finset (LeftBarIdx Bv)).val.map Sum.inl +
        (Finset.univ : Finset (ApexSingletonIdx Bv')).val.map Sum.inr := by
    have huniv : (Finset.univ : Finset (LeftBarIdx Bv ⊕ ApexSingletonIdx Bv')) =
        ((Finset.univ : Finset (LeftBarIdx Bv)).map Function.Embedding.inl).disjUnion
          ((Finset.univ : Finset (ApexSingletonIdx Bv')).map Function.Embedding.inr) hdisj := by
      ext (_ | _) <;> simp
    change (Finset.univ : Finset (LeftBarIdx Bv ⊕ ApexSingletonIdx Bv')).val = _
    rw [huniv, Finset.disjUnion_val, Finset.map_val, Finset.map_val]; rfl
  rw [hsum, Multiset.map_add, Multiset.map_map, Multiset.map_map]
  congr 1
  · rw [Multiset.filter_map, Multiset.map_map, ← Finset.filter_val]
    have hsub : (Finset.univ : Finset (LeftBarIdx Bv)).map (Function.Embedding.subtype _) =
        Finset.univ.filter
          ((fun pq ↦ pq ≠ (apex m, apex m)) ∘ fun b ↦ (Bv.leftEnd b, Bv.rightEnd b)) := by
      ext b; simp
    rw [← hsub, Finset.map_val, Multiset.map_map]; rfl
  · rw [Multiset.filter_map, ← Finset.filter_val]
    have hsub : (Finset.univ : Finset (ApexSingletonIdx Bv')).map (Function.Embedding.subtype _) =
        Finset.univ.filter
          ((fun pq ↦ pq = (apex m, apex m)) ∘ fun c ↦ (Bv'.leftEnd c, Bv'.rightEnd c)) := by
      ext c; simp
    rw [← hsub, Finset.map_val, Multiset.map_map]
    exact Multiset.map_congr rfl fun c _ ↦ c.2.symm

/-- **Mayer–Vietoris diamond barcode transformation formula**: the degree-`r` peak barcode multiset
equals the `diamondFlipPair m`-image of the non-singleton-apex degree-`r` valley bars plus the
singleton-apex degree-`(r - 1)` valley bars. -/
theorem zigzagBarcode_peakRep_eq (r : ℤ) :
    zigzagBarcode dir (D.peakRep r) =
      (((zigzagBarcode (zigzagFlipDir dir m) (D.valleyRep r)).filter
          (fun pq ↦ pq ≠ (apex m, apex m))).map (diamondFlipPair m)) +
        ((zigzagBarcode (zigzagFlipDir dir m) (D.valleyRep (r - 1))).filter
          (fun pq ↦ pq = (apex m, apex m))) := by
  obtain ⟨Bv⟩ := exists_zigzagIntervalBasis (D.finDim_valley r)
  obtain ⟨Bv'⟩ := exists_zigzagIntervalBasis (D.finDim_valley (r - 1))
  rw [← (D.peakIntervalBasis r Bv Bv').toMultiset_eq_zigzagBarcode,
    ← Bv.toMultiset_eq_zigzagBarcode, ← Bv'.toMultiset_eq_zigzagBarcode]
  exact D.peakIntervalBasis_toMultiset r Bv Bv'

end ZigzagPeakDiamond

end PeakIntervalBasis

/-! ### 3. Barcode endpoint ordering and strict interior bounds -/

section BarcodeBounds

/-- Every interval `pq` in the barcode of a pointwise finite-dimensional zigzag representation `M`
satisfies `pq.1 ≤ pq.2`. -/
theorem mem_zigzagBarcode_le {k : Type u} [Field k] {L : ℕ} {dir : Fin L → Bool}
    {M : QuiverRep.{u, 0, 0, u} k (OrientedPathQuiver _ dir)}
    (hM : IsFinDim k (OrientedPathQuiver _ dir) M)
    {pq : Fin (L + 1) × Fin (L + 1)} (hpq : pq ∈ zigzagBarcode dir M) :
    pq.1 ≤ pq.2 := by
  obtain ⟨B⟩ := exists_zigzagIntervalBasis hM
  rw [← B.toMultiset_eq_zigzagBarcode, B.toMultiset_def] at hpq
  rcases Multiset.mem_map.mp hpq with ⟨b, _, rfl⟩
  exact B.end_le b

/-- For any pointwise finite-dimensional zigzag representation `M` whose boundary vertex spaces at
`0` and `Fin.last L` are subsingletons, every interval `pq ∈ zigzagBarcode dir M` satisfies
`pq.1 ≤ pq.2`, `0 < pq.1.val`, and `pq.2.val < L`. -/
theorem mem_zigzagBarcode_bounds_of_subsingleton {k : Type u} [Field k] {L : ℕ}
    {dir : Fin L → Bool} {M : QuiverRep.{u, 0, 0, u} k (OrientedPathQuiver _ dir)}
    (hM : IsFinDim k (OrientedPathQuiver _ dir) M)
    (h0 : Subsingleton (M.obj ((Paths.of (OrientedPathQuiver _ dir)).obj ⟨0⟩)))
    (hlast : Subsingleton (M.obj ((Paths.of (OrientedPathQuiver _ dir)).obj ⟨Fin.last L⟩)))
    {pq : Fin (L + 1) × Fin (L + 1)} (hpq : pq ∈ zigzagBarcode dir M) :
    pq.1 ≤ pq.2 ∧ 0 < pq.1.val ∧ pq.2.val < L := by
  obtain ⟨B⟩ := exists_zigzagIntervalBasis hM
  rw [← B.toMultiset_eq_zigzagBarcode, B.toMultiset_def] at hpq
  rcases Multiset.mem_map.mp hpq with ⟨b, _, rfl⟩
  refine ⟨B.end_le b, ?_, ?_⟩
  · dsimp only; by_contra hp0
    have heq0 : B.leftEnd b = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
    have : Subsingleton (M.obj ((Paths.of (OrientedPathQuiver _ dir)).obj ⟨0⟩)) := h0
    have hdim0 : Module.finrank k (M.obj ((Paths.of (OrientedPathQuiver _ dir)).obj ⟨0⟩)) = 0 :=
      Module.finrank_zero_of_subsingleton (R := k)
    rw [B.finrank_obj 0] at hdim0
    have hmem0 : (B.leftEnd b, B.rightEnd b) ∈
        B.toMultiset.filter (fun ab ↦ ab.1 ≤ 0 ∧ 0 ≤ ab.2) := by
      rw [Multiset.mem_filter, B.toMultiset_def]
      exact ⟨Multiset.mem_map.mpr ⟨b, Finset.mem_univ b, rfl⟩,
        le_of_eq heq0, Fin.zero_le _⟩
    exact absurd hdim0 (ne_of_gt (Multiset.card_pos_iff_exists_mem.mpr ⟨_, hmem0⟩))
  · dsimp only; by_contra hqL
    have hlt := (B.rightEnd b).isLt
    have heqL : B.rightEnd b = Fin.last L := Fin.ext (by simp only [Fin.val_last]; omega)
    have : Subsingleton (M.obj ((Paths.of (OrientedPathQuiver _ dir)).obj ⟨Fin.last L⟩)) := hlast
    have hdimL :
        Module.finrank k (M.obj ((Paths.of (OrientedPathQuiver _ dir)).obj ⟨Fin.last L⟩)) = 0 :=
      Module.finrank_zero_of_subsingleton (R := k)
    rw [B.finrank_obj (Fin.last L)] at hdimL
    have hmemL : (B.leftEnd b, B.rightEnd b) ∈
        B.toMultiset.filter (fun ab ↦ ab.1 ≤ Fin.last L ∧ Fin.last L ≤ ab.2) := by
      rw [Multiset.mem_filter, B.toMultiset_def]
      exact ⟨Multiset.mem_map.mpr ⟨b, Finset.mem_univ b, rfl⟩,
        Fin.le_last _, le_of_eq heqL.symm⟩
    exact absurd hdimL (ne_of_gt (Multiset.card_pos_iff_exists_mem.mpr ⟨_, hmemL⟩))

end BarcodeBounds

end Papers.arxiv_1904_02626
