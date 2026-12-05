module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayan Bandyapadhyay, Aritra Banik, Sujoy
   Bhore, Martin Nöllenburg, "Geometric Planar Networks on Bichromatic Points",
   arXiv:1911.08924, https://arxiv.org/abs/1911.08924, DOI:
   https://doi.org/10.1016/j.tcs.2021.09.035. Original paper copyright (c) 2019 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Segment
public import Papers.arxiv_1911_08924.CircleTSPDefs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 5: Circle TSP Lower Bound, Non-Crossing Disproof, and Main Theorem

This module completes Section 5 of Bandyapadhyay–Banik–Bhore–Nöllenburg (`main.tex:631-649`):

- **Lower Bound Lemma `lem:tsplb` (`main.tex:633-636`)**: `circleTour_lower_bound` proves via
  cyclic gap-crossing counts that every bichromatic Hamiltonian tour on `C : ChunkedCircle` has
  length at least `n * (k + 2) + 2 * n / k` when `k` is even and `n * (k + 2) + n / k` when `k`
  is odd.
- **Disproof of Literal "Non-Crossing" Claim (`main.tex:646-648`)**:
  `circleTSP_noncrossing_impossible_k2_n2` proves that on the chunked unit-circle instance
  `n = 2, k = 2` (`(1, 0), (0, 1)` red and `(-1, 0), (0, -1)` blue), every bichromatic Hamiltonian
  cycle contains both diagonals intersecting strictly at `(0, 0) ∈ EuclideanSpace ℝ (Fin 2)`.
- **Repaired Main Theorem (`main.tex:646-648`)**: `circleTSP_optimum_linearTime` proves that
  `circleTourM C` computes an optimum bichromatic TS tour in `2 * C.n` ticks (`TimeM ℕ`).
-/

namespace Papers.arxiv_1911_08924

open Cslib.Algorithms.Lean
open Cslib.Algorithms.Lean.TSP

public section

/-! ### Universal Lower Bound Lemma `lem:tsplb` (`main.tex:633-636`) -/

/-- Whether unit gap `g` (between `g` and `(g + 1) % (2n)`) lies on the clockwise arc `u → v`. -/
private def cwArcHasGap (n : ℕ) (u v g : Fin (2 * n)) : Bool :=
  decide (cwDist n u g < cwDist n u v)

/-- Whether unit gap `g` lies on the canonical shortest arc between `u` and `v`. -/
private def shortArcHasGap (n : ℕ) (u v g : Fin (2 * n)) : Bool :=
  if cwDist n u v ≤ cwDist n v u then cwArcHasGap n u v g else cwArcHasGap n v u g

private theorem sum_cwArcHasGap {n : ℕ} (hn : 0 < n) (u v : Fin (2 * n)) :
    ∑ g : Fin (2 * n), (if cwArcHasGap n u v g then 1 else 0) = cwDist n u v := by
  have hbij : ∑ g : Fin (2 * n), (if cwArcHasGap n u v g then 1 else 0) =
      ∑ d : Fin (2 * n), if d.val < cwDist n u v then 1 else 0 := by
    refine Finset.sum_bij (fun g _ => ⟨cwDist n u g, cwDist_lt n hn u g⟩)
      (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun g _ => by simp [cwArcHasGap])
    · intro g₁ _ g₂ _ heq
      have hv : cwDist n u g₁ = cwDist n u g₂ := congrArg Fin.val heq
      rw [cwDist_eq, cwDist_eq] at hv
      have h1 : ∀ x : Fin (2 * n),
          (x.val + 2 * n - u.val) % (2 * n) =
            if u.val ≤ x.val then x.val - u.val else x.val + 2 * n - u.val := by
        intro x
        split_ifs with hle
        · have : x.val + 2 * n - u.val = (x.val - u.val) + 2 * n := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        · exact Nat.mod_eq_of_lt (by omega)
      rw [h1 g₁, h1 g₂] at hv
      split_ifs at hv <;> exact Fin.ext (by omega)
    · intro d _
      let g : Fin (2 * n) := ⟨(u.val + d.val) % (2 * n), Nat.mod_lt _ (by omega)⟩
      refine ⟨g, Finset.mem_univ _, Fin.ext ?_⟩
      dsimp only [g]; rw [cwDist_eq]; dsimp only
      by_cases hsum : u.val + d.val < 2 * n
      · rw [Nat.mod_eq_of_lt hsum]
        have : u.val + d.val + 2 * n - u.val = d.val + 2 * n := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt d.isLt]
      · have hmod : (u.val + d.val) % (2 * n) = u.val + d.val - 2 * n := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hmod]
        have : u.val + d.val - 2 * n + 2 * n - u.val = d.val := by omega
        rw [this, Nat.mod_eq_of_lt d.isLt]
  rw [hbij, Fin.sum_univ_eq_sum_range (fun d => if d < cwDist n u v then 1 else 0)]
  have hlt := cwDist_lt n hn u v
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_one]
  have hfilt : (Finset.range (2 * n)).filter (fun d => d < cwDist n u v) =
      Finset.range (cwDist n u v) := by
    ext d; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [hfilt, Finset.card_range]

private theorem sum_shortArcHasGap {n : ℕ} (hn : 0 < n) (u v : Fin (2 * n)) :
    ∑ g : Fin (2 * n), (if shortArcHasGap n u v g then 1 else 0) = cyclicGapDist n u v := by
  simp only [shortArcHasGap, cyclicGapDist_eq]
  split_ifs with hle
  · rw [sum_cwArcHasGap hn, min_eq_left hle]
  · rw [sum_cwArcHasGap hn, min_eq_right (le_of_not_ge hle)]

/-- Predecessor vertex/gap `(x - 1) mod (2 * n)`. -/
private def prevVert (n : ℕ) (hn : 0 < n) (x : Fin (2 * n)) : Fin (2 * n) :=
  ⟨(x.val + 2 * n - 1) % (2 * n), Nat.mod_lt _ (by omega)⟩

/-- Boundary-crossing lemma: any clockwise arc crossing out of or into `[a, b)` must traverse
either `prevVert n hn a` or `prevVert n hn b`. -/
private theorem cwArc_crosses_boundary {n : ℕ} (hn : 0 < n) {a b u v : Fin (2 * n)} (hab : a ≠ b)
    (hcross : (cwDist n a u < cwDist n a b) ≠ (cwDist n a v < cwDist n a b)) :
    cwArcHasGap n u v (prevVert n hn a) = true ∨ cwArcHasGap n u v (prevVert n hn b) = true := by
  -- Express all `cwDist` values via shifted coordinates `x' := cwDist n a x ∈ [0, 2 * n)`.
  have hshift : ∀ x y : Fin (2 * n),
      cwDist n x y = (cwDist n a y + 2 * n - cwDist n a x) % (2 * n) := by
    intro x y
    have h1 : ∀ z : Fin (2 * n),
        cwDist n a z = if a.val ≤ z.val then z.val - a.val else z.val + 2 * n - a.val := by
      intro z; rw [cwDist_eq]
      split_ifs with hle
      · have : z.val + 2 * n - a.val = (z.val - a.val) + 2 * n := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · exact Nat.mod_eq_of_lt (by omega)
    have h2 : cwDist n x y = if x.val ≤ y.val then y.val - x.val else y.val + 2 * n - x.val := by
      rw [cwDist_eq]
      split_ifs with hle
      · have : y.val + 2 * n - x.val = (y.val - x.val) + 2 * n := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · exact Nat.mod_eq_of_lt (by omega)
    rw [h2, h1 x, h1 y]
    split_ifs
    all_goals
      first
      | (rw [Nat.mod_eq_of_lt (by omega)]; omega)
      | (rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega)
  have hb_pos : 0 < cwDist n a b := by
    by_contra h0
    have hz : cwDist n a b = 0 := by omega
    have h1 := cwDist_add_symm hab
    have h2 := cwDist_lt n hn b a
    omega
  have hb_lt : cwDist n a b < 2 * n := cwDist_lt n hn a b
  have hu_lt : cwDist n a u < 2 * n := cwDist_lt n hn a u
  have hv_lt : cwDist n a v < 2 * n := cwDist_lt n hn a v
  have hpa : cwDist n a (prevVert n hn a) = 2 * n - 1 := by
    rw [cwDist_eq]; simp only [prevVert]
    by_cases ha0 : a.val = 0
    · rw [ha0]; simp
    · have hmod : (a.val + 2 * n - 1) % (2 * n) = a.val - 1 := by
        have : a.val + 2 * n - 1 = (a.val - 1) + 2 * n := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hmod]
      rw [Nat.mod_eq_of_lt (by omega)]; omega
  have hpb : cwDist n a (prevVert n hn b) = cwDist n a b - 1 := by
    have h1 : cwDist n (prevVert n hn b) b = 1 := by
      rw [cwDist_eq]; simp only [prevVert]
      by_cases hb0 : b.val = 0
      · rw [hb0]; simp only [zero_add, Nat.self_sub_mod]
        have : 2 * n - (2 * n - 1) = 1 := by omega
        rw [this, Nat.mod_eq_of_lt (by omega)]
      · have hmod : (b.val + 2 * n - 1) % (2 * n) = b.val - 1 := by
          have : b.val + 2 * n - 1 = (b.val - 1) + 2 * n := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hmod]
        have : b.val + 2 * n - (b.val - 1) = 1 + 2 * n := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hsh := hshift (prevVert n hn b) b
    rw [h1] at hsh
    have hp_lt := cwDist_lt n hn a (prevVert n hn b)
    by_cases hle : cwDist n a (prevVert n hn b) ≤ cwDist n a b
    · have : (cwDist n a b + 2 * n - cwDist n a (prevVert n hn b)) % (2 * n) =
          cwDist n a b - cwDist n a (prevVert n hn b) := by
        have : cwDist n a b + 2 * n - cwDist n a (prevVert n hn b) =
            (cwDist n a b - cwDist n a (prevVert n hn b)) + 2 * n := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [this] at hsh; omega
    · have : (cwDist n a b + 2 * n - cwDist n a (prevVert n hn b)) % (2 * n) =
          cwDist n a b + 2 * n - cwDist n a (prevVert n hn b) := Nat.mod_eq_of_lt (by omega)
      rw [this] at hsh; omega
  simp only [cwArcHasGap, decide_eq_true_eq]
  rw [hshift u v, hshift u (prevVert n hn a), hshift u (prevVert n hn b), hpa, hpb]
  by_cases hu_in : cwDist n a u < cwDist n a b
  · right
    have hv_out : cwDist n a b ≤ cwDist n a v := by
      by_contra hlt; exact hcross (propext ⟨fun _ => Nat.lt_of_not_ge hlt, fun _ => hu_in⟩)
    have h1 : (cwDist n a b - 1 + 2 * n - cwDist n a u) % (2 * n) =
        cwDist n a b - 1 - cwDist n a u := by
      have : cwDist n a b - 1 + 2 * n - cwDist n a u =
          (cwDist n a b - 1 - cwDist n a u) + 2 * n := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have h2 : (cwDist n a v + 2 * n - cwDist n a u) % (2 * n) = cwDist n a v - cwDist n a u := by
      have : cwDist n a v + 2 * n - cwDist n a u = (cwDist n a v - cwDist n a u) + 2 * n := by
        omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1, h2]; omega
  · left
    have hv_in : cwDist n a v < cwDist n a b := by
      by_contra hge; exact hcross (propext ⟨fun h => absurd h hu_in, fun h => absurd h hge⟩)
    have h1 : (2 * n - 1 + 2 * n - cwDist n a u) % (2 * n) = 2 * n - 1 - cwDist n a u := by
      have : 2 * n - 1 + 2 * n - cwDist n a u = (2 * n - 1 - cwDist n a u) + 2 * n := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have h2 : (cwDist n a v + 2 * n - cwDist n a u) % (2 * n) =
        cwDist n a v + 2 * n - cwDist n a u := Nat.mod_eq_of_lt (by omega)
    rw [h1, h2]; omega

private theorem shortArc_crosses_boundary {n : ℕ} (hn : 0 < n) {a b u v : Fin (2 * n)}
    (hab : a ≠ b) (hcross : (cwDist n a u < cwDist n a b) ≠ (cwDist n a v < cwDist n a b)) :
    shortArcHasGap n u v (prevVert n hn a) = true ∨
      shortArcHasGap n u v (prevVert n hn b) = true := by
  simp only [shortArcHasGap]
  split_ifs
  · exact cwArc_crosses_boundary hn hab hcross
  · exact cwArc_crosses_boundary hn hab hcross.symm

/-- Gap load of unit gap `g` in a tour `tour` of length `2 * C.n`. -/
private def tourGapLoad (C : ChunkedCircle) (tour : List (Fin (2 * C.n)))
    (hlen : tour.length = 2 * C.n) (g : Fin (2 * C.n)) : ℕ :=
  ∑ t : Fin (2 * C.n),
    if shortArcHasGap C.n (tour[t.val]'(by omega))
        (tour[(t.val + 1) % (2 * C.n)]'(by
          rw [hlen]; exact Nat.mod_lt _ (by have := C.hn_ge; omega))) g
    then 1 else 0

/-- Boundary-gap pair lower bound for any contiguous monochromatic arc `[a, b)`. -/
private theorem gapLoad_pair_ge_two_mul_monochrome (C : ChunkedCircle)
    {tour : List (Fin (2 * C.n))} (htour : IsBichromaticCircleTour C tour)
    {a b : Fin (2 * C.n)} (hab : a ≠ b)
    (hmono : ∀ u v : Fin (2 * C.n), cwDist C.n a u < cwDist C.n a b →
      cwDist C.n a v < cwDist C.n a b → C.color u = C.color v) :
    2 * cwDist C.n a b ≤
      tourGapLoad C tour htour.length_eq (prevVert C.n (by have := C.hn_ge; omega) a) +
      tourGapLoad C tour htour.length_eq (prevVert C.n (by have := C.hn_ge; omega) b) := by
  have hn : 0 < C.n := by have := C.hn_ge; omega
  have h2n_pos : 0 < 2 * C.n := by omega
  let I : Fin (2 * C.n) → Prop := fun v => cwDist C.n a v < cwDist C.n a b
  classical
  let f : Fin (2 * C.n) → Fin (2 * C.n) := fun t =>
    tour[t.val]'(by rw [htour.length_eq]; exact t.isLt)
  let nextT : Fin (2 * C.n) → Fin (2 * C.n) := fun t =>
    ⟨(t.val + 1) % (2 * C.n), Nat.mod_lt _ h2n_pos⟩
  have hf_bij : Function.Bijective f := by
    refine Finite.injective_iff_bijective.mp fun t₁ t₂ heq => ?_
    have hnd := List.nodup_iff_injective_getElem.mp htour.nodup
    have hfin := hnd (a₁ := ⟨t₁.val, by rw [htour.length_eq]; exact t₁.isLt⟩)
      (a₂ := ⟨t₂.val, by rw [htour.length_eq]; exact t₂.isLt⟩) heq
    exact Fin.ext (congrArg (Fin.val : Fin tour.length → ℕ) hfin)
  have hnext_bij : Function.Bijective nextT := by
    refine Finite.injective_iff_bijective.mp fun t₁ t₂ heq => ?_
    have hv := congrArg Fin.val heq
    dsimp only [nextT] at hv
    have h1 : ∀ t : Fin (2 * C.n),
        (t.val + 1) % (2 * C.n) = if t.val + 1 = 2 * C.n then 0 else t.val + 1 := by
      intro t
      split_ifs with h
      · rw [h, Nat.mod_self]
      · exact Nat.mod_eq_of_lt (by omega)
    rw [h1 t₁, h1 t₂] at hv
    split_ifs at hv <;> exact Fin.ext (by omega)
  let A : Finset (Fin (2 * C.n)) := Finset.univ.filter fun t => I (f t)
  let B : Finset (Fin (2 * C.n)) := Finset.univ.filter fun t => I (f (nextT t))
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro t htA htB
    have h1 : I (f t) := (Finset.mem_filter.mp htA).2
    have h2 : I (f (nextT t)) := (Finset.mem_filter.mp htB).2
    have hcol_eq : C.color (f t) = C.color (f (nextT t)) := hmono _ _ h1 h2
    exact htour.step_color_ne t.val t.isLt hcol_eq
  have hcardI : (Finset.univ.filter fun v : Fin (2 * C.n) => I v).card = cwDist C.n a b := by
    have hsum := sum_cwArcHasGap hn a b
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_one]
      at hsum
    simpa [I, cwArcHasGap] using hsum
  have hcardA : A.card = cwDist C.n a b := by
    rw [← hcardI]
    refine Finset.card_bij (fun t _ => f t)
      (fun t ht => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2⟩)
      (fun _ _ _ _ h => hf_bij.1 h) ?_
    intro v hv
    obtain ⟨t, rfl⟩ := hf_bij.2 v
    exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩, rfl⟩
  have hcardB : B.card = cwDist C.n a b := by
    rw [← hcardI]
    refine Finset.card_bij (fun t _ => f (nextT t))
      (fun t ht => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2⟩)
      (fun _ _ _ _ h => hnext_bij.1 (hf_bij.1 h)) ?_
    intro v hv
    obtain ⟨u, rfl⟩ := hf_bij.2 v
    obtain ⟨t, rfl⟩ := hnext_bij.2 u
    exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩, rfl⟩
  have hsum_ge : (A ∪ B).card ≤
      tourGapLoad C tour htour.length_eq (prevVert C.n hn a) +
      tourGapLoad C tour htour.length_eq (prevVert C.n hn b) := by
    unfold tourGapLoad
    rw [← Finset.sum_add_distrib]
    calc (A ∪ B).card
        = ∑ _t ∈ A ∪ B, 1 := by simp
      _ ≤ ∑ t ∈ A ∪ B,
            ((if shortArcHasGap C.n (f t) (f (nextT t)) (prevVert C.n hn a) then 1 else 0) +
             (if shortArcHasGap C.n (f t) (f (nextT t)) (prevVert C.n hn b) then 1 else 0)) := by
          refine Finset.sum_le_sum fun t ht => ?_
          have hcross : I (f t) ≠ I (f (nextT t)) := by
            intro heq
            rcases Finset.mem_union.mp ht with htA | htB
            · have h1 := (Finset.mem_filter.mp htA).2
              exact Finset.disjoint_left.mp hdisj htA
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq ▸ h1⟩)
            · have h2 := (Finset.mem_filter.mp htB).2
              exact Finset.disjoint_left.mp hdisj
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.symm ▸ h2⟩) htB
          rcases shortArc_crosses_boundary hn hab hcross with hL | hR
          · simp [hL]
          · simp [hR]
      _ ≤ ∑ t : Fin (2 * C.n),
            ((if shortArcHasGap C.n (f t) (f (nextT t)) (prevVert C.n hn a) then 1 else 0) +
             (if shortArcHasGap C.n (f t) (f (nextT t)) (prevVert C.n hn b) then 1 else 0)) :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  rw [Finset.card_union_of_disjoint hdisj, hcardA, hcardB] at hsum_ge
  omega

/-- Boundary-gap pair lower bound `≥ 2` for ANY nonempty proper arc `[a, b)` (`a ≠ b`). -/
private theorem gapLoad_pair_ge_two_proper (C : ChunkedCircle)
    {tour : List (Fin (2 * C.n))} (htour : IsBichromaticCircleTour C tour)
    {a b : Fin (2 * C.n)} (hab : a ≠ b) :
    2 ≤
      tourGapLoad C tour htour.length_eq (prevVert C.n (by have := C.hn_ge; omega) a) +
      tourGapLoad C tour htour.length_eq (prevVert C.n (by have := C.hn_ge; omega) b) := by
  have hn : 0 < C.n := by have := C.hn_ge; omega
  have h2n_pos : 0 < 2 * C.n := by omega
  let I : Fin (2 * C.n) → Prop := fun v => cwDist C.n a v < cwDist C.n a b
  let f : Fin (2 * C.n) → Fin (2 * C.n) := fun t =>
    tour[t.val]'(by rw [htour.length_eq]; exact t.isLt)
  let nextT : Fin (2 * C.n) → Fin (2 * C.n) := fun t =>
    ⟨(t.val + 1) % (2 * C.n), Nat.mod_lt _ h2n_pos⟩
  have hf_bij : Function.Bijective f := by
    refine Finite.injective_iff_bijective.mp fun t₁ t₂ heq => ?_
    have hnd := List.nodup_iff_injective_getElem.mp htour.nodup
    have hfin := hnd (a₁ := ⟨t₁.val, by rw [htour.length_eq]; exact t₁.isLt⟩)
      (a₂ := ⟨t₂.val, by rw [htour.length_eq]; exact t₂.isLt⟩) heq
    exact Fin.ext (congrArg (Fin.val : Fin tour.length → ℕ) hfin)
  have ha_in : I a := by
    have h0 : cwDist C.n a a = 0 := by
      rw [cwDist_eq]
      have : a.val + 2 * C.n - a.val = 2 * C.n := by omega
      rw [this, Nat.mod_self]
    have hpos : 0 < cwDist C.n a b := by
      by_contra h; have := cwDist_add_symm hab; have := cwDist_lt C.n hn b a; omega
    simpa [I, h0] using hpos
  have hb_out : ¬ I b := lt_irrefl _
  obtain ⟨ta, hta⟩ := hf_bij.2 a
  obtain ⟨tb, htb⟩ := hf_bij.2 b
  have hex_out : ∃ t₁ : Fin (2 * C.n), I (f t₁) ∧ ¬ I (f (nextT t₁)) := by
    by_contra hnone
    push Not at hnone
    have hall : ∀ d : ℕ, I (f ⟨(ta.val + d) % (2 * C.n), Nat.mod_lt _ h2n_pos⟩) := by
      intro d
      induction d with
      | zero =>
        have hEq : (⟨(ta.val + 0) % (2 * C.n), Nat.mod_lt _ h2n_pos⟩ : Fin (2 * C.n)) = ta :=
          Fin.ext (by simp [Nat.mod_eq_of_lt ta.isLt])
        rw [hEq, hta]; exact ha_in
      | succ d ih =>
        have hstep := hnone ⟨(ta.val + d) % (2 * C.n), Nat.mod_lt _ h2n_pos⟩ ih
        have hEq : nextT ⟨(ta.val + d) % (2 * C.n), Nat.mod_lt _ h2n_pos⟩ =
            ⟨(ta.val + (d + 1)) % (2 * C.n), Nat.mod_lt _ h2n_pos⟩ := by
          refine Fin.ext ?_
          dsimp only [nextT]
          rw [Nat.mod_add_mod, Nat.add_assoc]
        rw [← hEq]; exact hstep
    let d := (tb.val + 2 * C.n - ta.val) % (2 * C.n)
    have hd_eq : (⟨(ta.val + d) % (2 * C.n), Nat.mod_lt _ h2n_pos⟩ : Fin (2 * C.n)) = tb := by
      refine Fin.ext ?_
      dsimp only [d]
      rw [Nat.add_mod_mod]
      have : ta.val + (tb.val + 2 * C.n - ta.val) = tb.val + 2 * C.n := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt tb.isLt]
    have := hall d
    rw [hd_eq, htb] at this
    exact hb_out this
  have hex_in : ∃ t₂ : Fin (2 * C.n), ¬ I (f t₂) ∧ I (f (nextT t₂)) := by
    by_contra hnone
    push Not at hnone
    have hall : ∀ d : ℕ, ¬ I (f ⟨(tb.val + d) % (2 * C.n), Nat.mod_lt _ h2n_pos⟩) := by
      intro d
      induction d with
      | zero =>
        have hEq : (⟨(tb.val + 0) % (2 * C.n), Nat.mod_lt _ h2n_pos⟩ : Fin (2 * C.n)) = tb :=
          Fin.ext (by simp [Nat.mod_eq_of_lt tb.isLt])
        rw [hEq, htb]; exact hb_out
      | succ d ih =>
        have hstep := hnone ⟨(tb.val + d) % (2 * C.n), Nat.mod_lt _ h2n_pos⟩ ih
        have hEq : nextT ⟨(tb.val + d) % (2 * C.n), Nat.mod_lt _ h2n_pos⟩ =
            ⟨(tb.val + (d + 1)) % (2 * C.n), Nat.mod_lt _ h2n_pos⟩ := by
          refine Fin.ext ?_
          dsimp only [nextT]
          rw [Nat.mod_add_mod, Nat.add_assoc]
        rw [← hEq]; exact hstep
    let d := (ta.val + 2 * C.n - tb.val) % (2 * C.n)
    have hd_eq : (⟨(tb.val + d) % (2 * C.n), Nat.mod_lt _ h2n_pos⟩ : Fin (2 * C.n)) = ta := by
      refine Fin.ext ?_
      dsimp only [d]
      rw [Nat.add_mod_mod]
      have : tb.val + (ta.val + 2 * C.n - tb.val) = ta.val + 2 * C.n := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt ta.isLt]
    have := hall d
    rw [hd_eq, hta] at this
    exact this ha_in
  obtain ⟨t₁, ht1a, ht1b⟩ := hex_out
  obtain ⟨t₂, ht2a, ht2b⟩ := hex_in
  have hne12 : t₁ ≠ t₂ := fun h => ht2a (h ▸ ht1a)
  have hcross1 : I (f t₁) ≠ I (f (nextT t₁)) := fun h => ht1b (h ▸ ht1a)
  have hcross2 : I (f t₂) ≠ I (f (nextT t₂)) := fun h => ht2a (h.symm ▸ ht2b)
  have hg1 : 1 ≤
      (if shortArcHasGap C.n (f t₁) (f (nextT t₁)) (prevVert C.n hn a) then 1 else 0) +
      (if shortArcHasGap C.n (f t₁) (f (nextT t₁)) (prevVert C.n hn b) then 1 else 0) := by
    rcases shortArc_crosses_boundary hn hab hcross1 with hL | hR
    · simp [hL]
    · simp [hR]
  have hg2 : 1 ≤
      (if shortArcHasGap C.n (f t₂) (f (nextT t₂)) (prevVert C.n hn a) then 1 else 0) +
      (if shortArcHasGap C.n (f t₂) (f (nextT t₂)) (prevVert C.n hn b) then 1 else 0) := by
    rcases shortArc_crosses_boundary hn hab hcross2 with hL | hR
    · simp [hL]
    · simp [hR]
  unfold tourGapLoad
  rw [← Finset.sum_add_distrib]
  have hsub : ({t₁, t₂} : Finset (Fin (2 * C.n))) ⊆ Finset.univ := Finset.subset_univ _
  have hle := Finset.sum_le_sum_of_subset (f := fun t =>
    (if shortArcHasGap C.n (f t) (f (nextT t)) (prevVert C.n hn a) then 1 else 0) +
    (if shortArcHasGap C.n (f t) (f (nextT t)) (prevVert C.n hn b) then 1 else 0)) hsub
  rw [Finset.sum_pair hne12] at hle
  change 2 ≤ ∑ t : Fin (2 * C.n),
    ((if shortArcHasGap C.n (f t) (f (nextT t)) (prevVert C.n hn a) then 1 else 0) +
     (if shortArcHasGap C.n (f t) (f (nextT t)) (prevVert C.n hn b) then 1 else 0))
  omega

/-- **Lemma `lem:tsplb` (`main.tex:633-636`)**: Every bichromatic traveling salesman tour on
`ChunkedCircle C` has arc-count length at least `C.n * (C.k + 2) + 2 * C.n / C.k` when `C.k` is
even and at least `C.n * (C.k + 2) + C.n / C.k` when `C.k` is odd. -/
theorem circleTour_lower_bound (C : ChunkedCircle) {tour : List (Fin (2 * C.n))}
    (htour : IsBichromaticCircleTour C tour) :
    (Even C.k → C.n * (C.k + 2) + 2 * C.n / C.k ≤ cycleCost (circleArcDist C.n) tour) ∧
    (Odd C.k → C.n * (C.k + 2) + C.n / C.k ≤ cycleCost (circleArcDist C.n) tour) := by
  have hn : 0 < C.n := by have := C.hn_ge; omega
  have h2n_pos : 0 < 2 * C.n := by omega
  have hk_pos : 0 < C.k := C.hk_pos
  have hLk : C.numChunks * C.k = 2 * C.n := C.numChunks_mul_k
  have hL2 : 2 ≤ C.numChunks := C.two_le_numChunks
  have hmul_lt : ∀ {m j : ℕ}, m < C.numChunks → j < C.k → m * C.k + j < 2 * C.n :=
    fun {m j} hm hj => by
      have h1 : (m + 1) * C.k ≤ C.numChunks * C.k := Nat.mul_le_mul_right C.k hm
      rw [hLk, Nat.add_mul, one_mul] at h1; omega
  have hmul_le : ∀ {m j : ℕ}, m < C.numChunks → j ≤ C.k → m * C.k + j ≤ 2 * C.n :=
    fun {m j} hm hj => by
      have h1 : (m + 1) * C.k ≤ C.numChunks * C.k := Nat.mul_le_mul_right C.k hm
      rw [hLk, Nat.add_mul, one_mul] at h1; omega
  -- Step 1: Decompose `cycleCost (circleArcDist C.n) tour = 2 * C.n + ∑ g, tourGapLoad g`.
  have hdecomp : cycleCost (circleArcDist C.n) tour =
      2 * C.n + ∑ g : Fin (2 * C.n), tourGapLoad C tour htour.length_eq g := by
    rw [cycleCost_eq_sum_fin h2n_pos (circleArcDist C.n) tour htour.length_eq]
    simp only [circleArcDist_eq, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one, add_comm]
    congr 1
    simp_rw [← sum_shortArcHasGap hn]
    rw [Finset.sum_comm]
    simp only [tourGapLoad]
  -- Step 2: Reindex all `2 * C.n` gaps via `gapAt m j = prevVert (m * k + j)`.
  let gapAt : Fin C.numChunks → Fin C.k → Fin (2 * C.n) := fun m j =>
    prevVert C.n hn ⟨m.val * C.k + j.val, hmul_lt m.isLt j.isLt⟩
  have hsum_gapAt : ∑ g : Fin (2 * C.n), tourGapLoad C tour htour.length_eq g =
      ∑ j : Fin C.k, ∑ m : Fin C.numChunks, tourGapLoad C tour htour.length_eq (gapAt m j) := by
    rw [Finset.sum_comm, ← Finset.sum_product']
    symm
    refine Finset.sum_bij (fun mj _ => gapAt mj.1 mj.2) (fun _ _ => Finset.mem_univ _) ?_ ?_
      (fun _ _ => rfl)
    · intro a _ b _ h
      have hv := congrArg Fin.val h
      simp only [gapAt, prevVert] at hv
      have hpre_inj : ∀ x y : ℕ, x < 2 * C.n → y < 2 * C.n →
          (x + 2 * C.n - 1) % (2 * C.n) = (y + 2 * C.n - 1) % (2 * C.n) → x = y := by
        intro x y hx hy hm
        by_cases hx0 : x = 0 <;> by_cases hy0 : y = 0
        · omega
        · rw [hx0] at hm
          have h1 : (0 + 2 * C.n - 1) % (2 * C.n) = 2 * C.n - 1 := by
            rw [zero_add, Nat.mod_eq_of_lt (by omega)]
          have h2 : (y + 2 * C.n - 1) % (2 * C.n) = y - 1 := by
            have : y + 2 * C.n - 1 = (y - 1) + 2 * C.n := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [h1, h2] at hm; omega
        · rw [hy0] at hm
          have h1 : (0 + 2 * C.n - 1) % (2 * C.n) = 2 * C.n - 1 := by
            rw [zero_add, Nat.mod_eq_of_lt (by omega)]
          have h2 : (x + 2 * C.n - 1) % (2 * C.n) = x - 1 := by
            have : x + 2 * C.n - 1 = (x - 1) + 2 * C.n := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [h1, h2] at hm; omega
        · have h1 : (x + 2 * C.n - 1) % (2 * C.n) = x - 1 := by
            have : x + 2 * C.n - 1 = (x - 1) + 2 * C.n := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have h2 : (y + 2 * C.n - 1) % (2 * C.n) = y - 1 := by
            have : y + 2 * C.n - 1 = (y - 1) + 2 * C.n := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [h1, h2] at hm; omega
      have hxy := hpre_inj (a.1.val * C.k + a.2.val) (b.1.val * C.k + b.2.val)
        (hmul_lt a.1.isLt a.2.isLt) (hmul_lt b.1.isLt b.2.isLt) hv
      have hm_eq : a.1.val = b.1.val := by
        have hd := congrArg (· / C.k) hxy
        rw [Nat.add_comm (a.1.val * C.k), Nat.add_mul_div_right _ _ hk_pos,
          Nat.add_comm (b.1.val * C.k), Nat.add_mul_div_right _ _ hk_pos,
          Nat.div_eq_of_lt a.2.isLt, Nat.div_eq_of_lt b.2.isLt, zero_add, zero_add] at hd
        exact hd
      exact Prod.ext (Fin.ext hm_eq) (Fin.ext (by rw [hm_eq] at hxy; omega))
    · intro g _
      let x := (g.val + 1) % (2 * C.n)
      have hx_lt : x < 2 * C.n := Nat.mod_lt _ h2n_pos
      have hx_div : x / C.k < C.numChunks := by
        rw [Nat.div_lt_iff_lt_mul hk_pos, hLk]; exact hx_lt
      refine ⟨(⟨x / C.k, hx_div⟩, ⟨x % C.k, Nat.mod_lt x hk_pos⟩), Finset.mem_univ _, Fin.ext ?_⟩
      simp only [gapAt, prevVert]
      have hx_eq : x / C.k * C.k + x % C.k = x := by
        rw [Nat.mul_comm]; exact Nat.div_add_mod x C.k
      rw [hx_eq]
      dsimp only [x]
      by_cases hlast : g.val + 1 = 2 * C.n
      · rw [hlast, Nat.mod_self]; simp [Nat.mod_eq_of_lt (show 2 * C.n - 1 < 2 * C.n by omega)]
        omega
      · have hmod1 : (g.val + 1) % (2 * C.n) = g.val + 1 := Nat.mod_eq_of_lt (by omega)
        rw [hmod1]
        have : g.val + 1 + 2 * C.n - 1 = g.val + 2 * C.n := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt g.isLt]
  -- Helper: monochromatic arc `[m*k + j1, m*k + j2)` inside chunk `m` (`0 ≤ j1 < j2 ≤ k`).
  have hmono_sub : ∀ (m : Fin C.numChunks) (j₁ j₂ : ℕ) (hlt : j₁ < j₂) (hle2 : j₂ ≤ C.k),
      let a : Fin (2 * C.n) := ⟨m.val * C.k + j₁, hmul_lt m.isLt (by omega)⟩
      let b : Fin (2 * C.n) := ⟨(m.val * C.k + j₂) % (2 * C.n), Nat.mod_lt _ h2n_pos⟩
      2 * (j₂ - j₁) ≤
        tourGapLoad C tour htour.length_eq (prevVert C.n hn a) +
        tourGapLoad C tour htour.length_eq (prevVert C.n hn b) := by
    intro m j₁ j₂ hlt hle2 a b
    have ha_lt : m.val * C.k + j₁ < 2 * C.n := hmul_lt m.isLt (by omega)
    have hle_2n : m.val * C.k + j₂ ≤ 2 * C.n := hmul_le m.isLt hle2
    have hcw_ab : cwDist C.n a b = j₂ - j₁ := by
      rw [cwDist_eq]; simp only [a, b]
      have hj_lt_2n : j₂ - j₁ < 2 * C.n := by have := C.k_le_n; omega
      by_cases hb_lt : m.val * C.k + j₂ < 2 * C.n
      · rw [Nat.mod_eq_of_lt hb_lt]
        have : m.val * C.k + j₂ + 2 * C.n - (m.val * C.k + j₁) = (j₂ - j₁) + 2 * C.n := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hj_lt_2n]
      · have hb_eq : m.val * C.k + j₂ = 2 * C.n := by omega
        rw [hb_eq, Nat.mod_self, zero_add]
        have hsub : 2 * C.n - (m.val * C.k + j₁) = j₂ - j₁ := by omega
        rw [hsub, Nat.mod_eq_of_lt hj_lt_2n]
    have hab : a ≠ b := by
      intro h; rw [h, cwDist_eq] at hcw_ab
      have : b.val + 2 * C.n - b.val = 2 * C.n := by omega
      rw [this, Nat.mod_self] at hcw_ab; omega
    have hmono : ∀ u v : Fin (2 * C.n), cwDist C.n a u < cwDist C.n a b →
        cwDist C.n a v < cwDist C.n a b → C.color u = C.color v := by
      have hchunk : ∀ u : Fin (2 * C.n), cwDist C.n a u < cwDist C.n a b → u.val / C.k = m.val := by
        intro u hu
        rw [hcw_ab] at hu
        have hu_range : m.val * C.k + j₁ ≤ u.val ∧ u.val < m.val * C.k + j₂ := by
          rw [cwDist_eq] at hu; simp only [a] at hu
          by_cases hge : m.val * C.k + j₁ ≤ u.val
          · have : u.val + 2 * C.n - (m.val * C.k + j₁) =
                (u.val - (m.val * C.k + j₁)) + 2 * C.n := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hu
            omega
          · rw [Nat.mod_eq_of_lt (by omega)] at hu
            omega
        have h1 : u.val = (u.val - m.val * C.k) + m.val * C.k := by omega
        rw [h1, Nat.add_mul_div_right _ _ hk_pos, Nat.div_eq_of_lt (by omega), zero_add]
      intro u v hu hv
      rw [C.color_eq_iff, hchunk u hu, hchunk v hv]
    have hge := gapLoad_pair_ge_two_mul_monochrome C htour hab hmono
    rwa [hcw_ab] at hge
  -- Bound 1: Boundary gaps `j = 0`: `∑ m, load (gapAt m 0) ≥ L * k`.
  have hbd0 : C.numChunks * C.k ≤
      ∑ m : Fin C.numChunks, tourGapLoad C tour htour.length_eq (gapAt m ⟨0, hk_pos⟩) := by
    have hpair : ∀ m : Fin C.numChunks,
        2 * C.k ≤
          tourGapLoad C tour htour.length_eq (gapAt m ⟨0, hk_pos⟩) +
          tourGapLoad C tour htour.length_eq
            (gapAt ⟨(m.val + 1) % C.numChunks, Nat.mod_lt _ (by omega)⟩ ⟨0, hk_pos⟩) := by
      intro m
      have h1 := hmono_sub m 0 C.k hk_pos le_rfl
      have hfin_eq : (⟨(m.val * C.k + C.k) % (2 * C.n), Nat.mod_lt _ h2n_pos⟩ : Fin (2 * C.n)) =
          ⟨((m.val + 1) % C.numChunks) * C.k + 0,
            hmul_lt (Nat.mod_lt (m.val + 1) (by omega)) hk_pos⟩ := by
        refine Fin.ext ?_
        dsimp only; rw [add_zero]
        by_cases hlast : m.val + 1 = C.numChunks
        · have : m.val * C.k + C.k = 2 * C.n := by
            have : (m.val + 1) * C.k = m.val * C.k + C.k := by ring
            rw [← this, hlast, hLk]
          rw [this, Nat.mod_self, hlast, Nat.mod_self, zero_mul]
        · have hlt_L : m.val + 1 < C.numChunks := by omega
          have : m.val * C.k + C.k = (m.val + 1) * C.k := by ring
          have hlt2n : (m.val + 1) * C.k < 2 * C.n := by
            have := hmul_lt hlt_L hk_pos; omega
          rw [this, Nat.mod_eq_of_lt hlt2n, Nat.mod_eq_of_lt hlt_L]
      simpa only [Nat.sub_zero, gapAt, hfin_eq] using h1
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin C.numChunks)))
      (fun m _ => hpair m)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      at hsum
    have hshift_sum : ∑ m : Fin C.numChunks,
        tourGapLoad C tour htour.length_eq
          (gapAt ⟨(m.val + 1) % C.numChunks, Nat.mod_lt _ (by omega)⟩ ⟨0, hk_pos⟩) =
        ∑ m : Fin C.numChunks, tourGapLoad C tour htour.length_eq (gapAt m ⟨0, hk_pos⟩) := by
      refine Finset.sum_bij (fun m _ => ⟨(m.val + 1) % C.numChunks, Nat.mod_lt _ (by omega)⟩)
        (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
      · intro a _ b _ heq
        have hv := congrArg Fin.val heq
        dsimp only at hv
        have h1 : ∀ x : Fin C.numChunks,
            (x.val + 1) % C.numChunks = if x.val + 1 = C.numChunks then 0 else x.val + 1 := by
          intro x; split_ifs with h
          · rw [h, Nat.mod_self]
          · exact Nat.mod_eq_of_lt (by omega)
        rw [h1 a, h1 b] at hv
        split_ifs at hv <;> exact Fin.ext (by omega)
      · intro y _
        refine ⟨⟨(y.val + C.numChunks - 1) % C.numChunks, Nat.mod_lt _ (by omega)⟩,
          Finset.mem_univ _, Fin.ext ?_⟩
        dsimp only
        by_cases hy0 : y.val = 0
        · rw [hy0]; simp only [zero_add, Nat.self_sub_mod]
          have : C.numChunks - 1 + 1 = C.numChunks := by omega
          rw [this, Nat.mod_self]
        · have h1 : (y.val + C.numChunks - 1) % C.numChunks = y.val - 1 := by
            have : y.val + C.numChunks - 1 = (y.val - 1) + C.numChunks := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [h1]
          have : y.val - 1 + 1 = y.val := by omega
          rw [this, Nat.mod_eq_of_lt y.isLt]
    rw [hshift_sum] at hsum
    have hmul2 : C.numChunks * (2 * C.k) = 2 * (C.numChunks * C.k) := by ring
    omega
  -- Bound 2: Paired internal offsets `1 ≤ j < k - j`: sum of loads at `j` and `k - j`
  -- is at least `2 * L * (k - 2j)`.
  have hpair_int : ∀ (j : ℕ) (hj1 : 1 ≤ j) (hj2 : 2 * j < C.k),
      2 * C.numChunks * (C.k - 2 * j) ≤
        (∑ m : Fin C.numChunks, tourGapLoad C tour htour.length_eq (gapAt m ⟨j, by omega⟩)) +
        (∑ m : Fin C.numChunks,
          tourGapLoad C tour htour.length_eq (gapAt m ⟨C.k - j, by omega⟩)) := by
    intro j hj1 hj2
    rw [← Finset.sum_add_distrib]
    have hper : ∀ m : Fin C.numChunks,
        2 * (C.k - 2 * j) ≤
          tourGapLoad C tour htour.length_eq (gapAt m ⟨j, by omega⟩) +
          tourGapLoad C tour htour.length_eq (gapAt m ⟨C.k - j, by omega⟩) := by
      intro m
      have h1 := hmono_sub m j (C.k - j) (by omega) (by omega)
      have hmod : (m.val * C.k + (C.k - j)) % (2 * C.n) = m.val * C.k + (C.k - j) :=
        Nat.mod_eq_of_lt (hmul_lt m.isLt (by omega))
      have hsub : C.k - j - j = C.k - 2 * j := by omega
      have hfin : (⟨(m.val * C.k + (C.k - j)) % (2 * C.n), Nat.mod_lt _ h2n_pos⟩ : Fin (2 * C.n)) =
          ⟨m.val * C.k + (C.k - j), hmul_lt m.isLt (by omega)⟩ := Fin.ext hmod
      rw [hsub, hfin] at h1
      exact h1
    calc 2 * C.numChunks * (C.k - 2 * j)
        = ∑ _m : Fin C.numChunks, 2 * (C.k - 2 * j) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring
      _ ≤ ∑ m : Fin C.numChunks,
            (tourGapLoad C tour htour.length_eq (gapAt m ⟨j, by omega⟩) +
             tourGapLoad C tour htour.length_eq (gapAt m ⟨C.k - j, by omega⟩)) :=
          Finset.sum_le_sum fun m _ => hper m
  -- Combine bounds for even `k` and odd `k`.
  let colSum : Fin C.k → ℕ := fun j =>
    ∑ m : Fin C.numChunks, tourGapLoad C tour htour.length_eq (gapAt m j)
  let colSumAt : ℕ → ℕ := fun j => if h : j < C.k then colSum ⟨j, h⟩ else 0
  constructor
  · -- Case 1: Even `k = 2 * p`.
    intro heven
    let p := C.k / 2
    have h2p : 2 * p = C.k := by obtain ⟨q, hq⟩ := heven; dsimp [p]; omega
    have hp_pos : 1 ≤ p := by omega
    -- Bound 3 (even `k`): middle gaps `j = p` satisfy `∑ m, load (gapAt m p) ≥ L`.
    have hmid_p : C.numChunks ≤ colSum ⟨p, by omega⟩ := by
      have hpair_p : ∀ m : Fin C.numChunks,
          2 ≤
            tourGapLoad C tour htour.length_eq (gapAt m ⟨p, by omega⟩) +
            tourGapLoad C tour htour.length_eq
              (gapAt ⟨(m.val + 1) % C.numChunks, Nat.mod_lt _ (by omega)⟩ ⟨p, by omega⟩) := by
        intro m
        let a : Fin (2 * C.n) := ⟨m.val * C.k + p, by nlinarith [m.isLt]⟩
        let b : Fin (2 * C.n) :=
          ⟨((m.val + 1) % C.numChunks) * C.k + p, by
            have := Nat.mod_lt (m.val + 1) (show 0 < C.numChunks by omega); nlinarith⟩
        have hab : a ≠ b := by
          intro h
          have hv := congrArg Fin.val h
          dsimp only [a, b] at hv
          have hm_eq : m.val = (m.val + 1) % C.numChunks := by
            have : m.val * C.k = ((m.val + 1) % C.numChunks) * C.k := by omega
            exact Nat.eq_of_mul_eq_mul_right hk_pos this
          by_cases hlast : m.val + 1 = C.numChunks
          · rw [hlast, Nat.mod_self] at hm_eq; omega
          · have hlt_L : m.val + 1 < C.numChunks := by omega
            rw [Nat.mod_eq_of_lt hlt_L] at hm_eq; omega
        exact gapLoad_pair_ge_two_proper C htour hab
      have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin C.numChunks)))
        (fun m _ => hpair_p m)
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul] at hsum
      have hshift_sum : ∑ m : Fin C.numChunks,
          tourGapLoad C tour htour.length_eq
            (gapAt ⟨(m.val + 1) % C.numChunks, Nat.mod_lt _ (by omega)⟩ ⟨p, by omega⟩) =
          colSum ⟨p, by omega⟩ := by
        refine Finset.sum_bij (fun m _ => ⟨(m.val + 1) % C.numChunks, Nat.mod_lt _ (by omega)⟩)
          (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
        · intro a _ b _ heq
          have hv := congrArg Fin.val heq; dsimp only at hv
          have h1 : ∀ x : Fin C.numChunks,
              (x.val + 1) % C.numChunks = if x.val + 1 = C.numChunks then 0 else x.val + 1 := by
            intro x; split_ifs with h
            · rw [h, Nat.mod_self]
            · exact Nat.mod_eq_of_lt (by omega)
          rw [h1 a, h1 b] at hv
          split_ifs at hv <;> exact Fin.ext (by omega)
        · intro y _
          refine ⟨⟨(y.val + C.numChunks - 1) % C.numChunks, Nat.mod_lt _ (by omega)⟩,
            Finset.mem_univ _, Fin.ext ?_⟩
          dsimp only
          by_cases hy0 : y.val = 0
          · rw [hy0]; simp only [zero_add, Nat.self_sub_mod]
            have : C.numChunks - 1 + 1 = C.numChunks := by omega
            rw [this, Nat.mod_self]
          · have h1 : (y.val + C.numChunks - 1) % C.numChunks = y.val - 1 := by
              have : y.val + C.numChunks - 1 = (y.val - 1) + C.numChunks := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [h1]
            have : y.val - 1 + 1 = y.val := by omega
            rw [this, Nat.mod_eq_of_lt y.isLt]
      rw [hshift_sum] at hsum
      dsimp only [colSum] at hsum ⊢
      omega
    -- Partition `Fin C.k` into `{0}`, `{p}`, `Ico 1 p`, and `Ico (p + 1) (2 * p)`.
    have hsum_k : ∑ j : Fin C.k, colSum j =
        colSum ⟨0, hk_pos⟩ + colSum ⟨p, by omega⟩ +
        ∑ r ∈ Finset.Ico 1 p, (colSumAt r + colSumAt (C.k - r)) := by
      let S0 : Finset (Fin C.k) := {⟨0, hk_pos⟩}
      let Sp : Finset (Fin C.k) := {⟨p, by omega⟩}
      let S1 : Finset (Fin C.k) := Finset.univ.filter fun j => 1 ≤ j.val ∧ j.val < p
      let S2 : Finset (Fin C.k) := Finset.univ.filter fun j => p < j.val
      have hunion : S0 ∪ Sp ∪ S1 ∪ S2 = Finset.univ := by
        ext j
        simp only [S0, Sp, S1, S2, Finset.mem_union, Finset.mem_singleton, Finset.mem_filter,
          Finset.mem_univ, true_and, iff_true]
        rcases Nat.eq_zero_or_pos j.val with h0 | hpos
        · left; left; left; exact Fin.ext h0
        · rcases lt_trichotomy j.val p with hlt | heq | hgt
          · left; right; exact ⟨hpos, hlt⟩
          · left; left; right; exact Fin.ext heq
          · right; exact hgt
      have hd1 : Disjoint S0 Sp := by
        rw [Finset.disjoint_singleton]; intro h; have := congrArg Fin.val h; dsimp at this; omega
      have hd2 : Disjoint (S0 ∪ Sp) S1 := by
        rw [Finset.disjoint_left]; intro j h1 h2
        simp only [S0, Sp, S1, Finset.mem_union, Finset.mem_singleton, Finset.mem_filter,
          Finset.mem_univ, true_and] at h1 h2
        rcases h1 with rfl | rfl <;> (dsimp at h2; omega)
      have hd3 : Disjoint (S0 ∪ Sp ∪ S1) S2 := by
        rw [Finset.disjoint_left]; intro j h1 h2
        simp only [S0, Sp, S1, S2, Finset.mem_union, Finset.mem_singleton, Finset.mem_filter,
          Finset.mem_univ, true_and] at h1 h2
        rcases h1 with (rfl | rfl) | h1
        · dsimp at h2; omega
        · dsimp at h2; omega
        · omega
      rw [← hunion, Finset.sum_union hd3, Finset.sum_union hd2, Finset.sum_union hd1,
        Finset.sum_singleton, Finset.sum_singleton, Finset.sum_add_distrib]
      have hS1 : ∑ j ∈ S1, colSum j = ∑ r ∈ Finset.Ico 1 p, colSumAt r := by
        refine Finset.sum_bij (fun j _ => j.val)
          (fun j hj => Finset.mem_Ico.mpr (Finset.mem_filter.mp hj).2)
          (fun _ _ _ _ h => Fin.ext h)
          (fun r hr => ⟨⟨r, by have := (Finset.mem_Ico.mp hr).2; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Ico.mp hr⟩, rfl⟩)
          (fun j _ => by simp only [colSumAt, j.isLt, ↓reduceDIte])
      have hS2 : ∑ j ∈ S2, colSum j = ∑ r ∈ Finset.Ico 1 p, colSumAt (C.k - r) := by
        refine Finset.sum_bij (fun j _ => C.k - j.val)
          (fun j hj => by
            have := (Finset.mem_filter.mp hj).2
            exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
          (fun a ha b hb h => by
            have := (Finset.mem_filter.mp ha).2
            have := (Finset.mem_filter.mp hb).2
            exact Fin.ext (by omega))
          (fun r hr => by
            have := Finset.mem_Ico.mp hr
            exact ⟨⟨C.k - r, by omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
              by dsimp only; omega⟩)
          (fun j hj => by
            have := (Finset.mem_filter.mp hj).2
            have hlt : C.k - (C.k - j.val) < C.k := by omega
            simp only [colSumAt, hlt, ↓reduceDIte]
            congr 1; exact Fin.ext (by dsimp only; omega))
      rw [hS1, hS2]; omega
    have hpair_sum :
        ∑ r ∈ Finset.Ico 1 p, 2 * C.numChunks * (C.k - 2 * r) ≤
        ∑ r ∈ Finset.Ico 1 p, (colSumAt r + colSumAt (C.k - r)) := by
      refine Finset.sum_le_sum fun r hr => ?_
      have := Finset.mem_Ico.mp hr
      simp only [colSumAt, show r < C.k by omega, show C.k - r < C.k by omega, ↓reduceDIte]
      exact hpair_int r this.1 (by omega)
    have hval_pair : ∑ r ∈ Finset.Ico 1 p, 2 * C.numChunks * (C.k - 2 * r) =
        C.numChunks * (2 * p * (p - 1)) := by
      have haux : ∀ m : ℕ, 1 ≤ m → ∑ r ∈ Finset.Ico 1 m, (2 * m - 2 * r) = m * (m - 1) := by
        intro m hm
        have hbij : ∑ r ∈ Finset.Ico 1 m, (2 * m - 2 * r) =
            ∑ s ∈ Finset.range (m - 1), (2 * s + 2) := by
          refine Finset.sum_bij (fun r _ => m - 1 - r)
            (fun r hr => Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hr; omega))
            (fun a ha b hb h => by
              have := Finset.mem_Ico.mp ha; have := Finset.mem_Ico.mp hb; omega)
            (fun s hs => ⟨m - 1 - s, Finset.mem_Ico.mpr ⟨by have := Finset.mem_range.mp hs; omega,
              by omega⟩, by have := Finset.mem_range.mp hs; omega⟩)
            (fun r hr => by have := Finset.mem_Ico.mp hr; omega)
        rw [hbij]
        have heven_sum : ∀ t : ℕ, ∑ s ∈ Finset.range t, (2 * s + 2) = (t + 1) * t := by
          intro t
          induction t with
          | zero => simp
          | succ t ih => rw [Finset.sum_range_succ, ih]; ring
        rw [heven_sum]
        have : m - 1 + 1 = m := by omega
        rw [this]
      rw [← Finset.mul_sum, ← h2p, haux p hp_pos]
      ring
    rw [hdecomp, hsum_gapAt]
    change C.n * (C.k + 2) + 2 * C.n / C.k ≤ 2 * C.n + ∑ j : Fin C.k, colSum j
    rw [hsum_k]
    have htot : C.numChunks * C.k + C.numChunks + C.numChunks * (2 * p * (p - 1)) ≤
        colSum ⟨0, hk_pos⟩ + colSum ⟨p, by omega⟩ +
        ∑ r ∈ Finset.Ico 1 p, (colSumAt r + colSumAt (C.k - r)) := by
      have h1 : C.numChunks * C.k ≤ colSum ⟨0, hk_pos⟩ := hbd0
      omega
    have hident : 2 * C.n + (C.numChunks * C.k + C.numChunks + C.numChunks * (2 * p * (p - 1))) =
        C.n * (C.k + 2) + 2 * C.n / C.k := by
      have hL : C.numChunks = 2 * C.n / C.k := C.numChunks_eq
      have h2p_mul : 2 * (C.numChunks * (2 * p * (p - 1)) + C.numChunks * C.k) =
          2 * (C.n * C.k) := by
        have hp1 : p - 1 + 1 = p := by omega
        have hstep : 2 * p * (p - 1) + 2 * p = 2 * p ^ 2 := by
          calc 2 * p * (p - 1) + 2 * p = 2 * p * (p - 1 + 1) := by ring
            _ = 2 * p * p := by rw [hp1]
            _ = 2 * p ^ 2 := by ring
        calc 2 * (C.numChunks * (2 * p * (p - 1)) + C.numChunks * C.k)
            = C.numChunks * (2 * (2 * p * (p - 1) + 2 * p)) := by rw [← h2p]; ring
          _ = C.numChunks * (2 * (2 * p ^ 2)) := by rw [hstep]
          _ = (C.numChunks * (2 * p)) * (2 * p) := by ring
          _ = (C.numChunks * C.k) * C.k := by rw [h2p]
          _ = (2 * C.n) * C.k := by rw [hLk]
          _ = 2 * (C.n * C.k) := by ring
      have hdist : C.n * (C.k + 2) = C.n * C.k + 2 * C.n := by ring
      omega
    omega
  · -- Case 2: Odd `k = 2 * p - 1`.
    intro hodd
    let p := (C.k + 1) / 2
    have h2p : 2 * p - 1 = C.k := by obtain ⟨q, hq⟩ := hodd; dsimp [p]; omega
    have hp_pos : 1 ≤ p := by omega
    have hsum_k : ∑ j : Fin C.k, colSum j =
        colSum ⟨0, hk_pos⟩ +
        ∑ r ∈ Finset.Ico 1 p, (colSumAt r + colSumAt (C.k - r)) := by
      let S0 : Finset (Fin C.k) := {⟨0, hk_pos⟩}
      let S1 : Finset (Fin C.k) := Finset.univ.filter fun j => 1 ≤ j.val ∧ j.val < p
      let S2 : Finset (Fin C.k) := Finset.univ.filter fun j => p ≤ j.val
      have hunion : S0 ∪ S1 ∪ S2 = Finset.univ := by
        ext j
        simp only [S0, S1, S2, Finset.mem_union, Finset.mem_singleton, Finset.mem_filter,
          Finset.mem_univ, true_and, iff_true]
        rcases Nat.eq_zero_or_pos j.val with h0 | hpos
        · left; left; exact Fin.ext h0
        · by_cases hlt : j.val < p
          · left; right; exact ⟨hpos, hlt⟩
          · right; omega
      have hd1 : Disjoint S0 S1 := by
        rw [Finset.disjoint_left]; intro j h1 h2
        simp only [S0, S1, Finset.mem_singleton, Finset.mem_filter,
          Finset.mem_univ, true_and] at h1 h2
        subst h1; dsimp at h2; omega
      have hd2 : Disjoint (S0 ∪ S1) S2 := by
        rw [Finset.disjoint_left]; intro j h1 h2
        simp only [S0, S1, S2, Finset.mem_union, Finset.mem_singleton, Finset.mem_filter,
          Finset.mem_univ, true_and] at h1 h2
        rcases h1 with rfl | h1
        · dsimp at h2; omega
        · omega
      rw [← hunion, Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_singleton,
        Finset.sum_add_distrib]
      have hS1 : ∑ j ∈ S1, colSum j = ∑ r ∈ Finset.Ico 1 p, colSumAt r := by
        refine Finset.sum_bij (fun j _ => j.val)
          (fun j hj => Finset.mem_Ico.mpr (Finset.mem_filter.mp hj).2)
          (fun _ _ _ _ h => Fin.ext h)
          (fun r hr => ⟨⟨r, by have := (Finset.mem_Ico.mp hr).2; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Ico.mp hr⟩, rfl⟩)
          (fun j _ => by simp only [colSumAt, j.isLt, ↓reduceDIte])
      have hS2 : ∑ j ∈ S2, colSum j = ∑ r ∈ Finset.Ico 1 p, colSumAt (C.k - r) := by
        refine Finset.sum_bij (fun j _ => C.k - j.val)
          (fun j hj => by
            have := (Finset.mem_filter.mp hj).2
            exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
          (fun a ha b hb h => by
            have := (Finset.mem_filter.mp ha).2
            have := (Finset.mem_filter.mp hb).2
            exact Fin.ext (by omega))
          (fun r hr => by
            have := Finset.mem_Ico.mp hr
            exact ⟨⟨C.k - r, by omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
              by dsimp only; omega⟩)
          (fun j hj => by
            have := (Finset.mem_filter.mp hj).2
            have hlt : C.k - (C.k - j.val) < C.k := by omega
            simp only [colSumAt, hlt, ↓reduceDIte]
            congr 1; exact Fin.ext (by dsimp only; omega))
      rw [hS1, hS2]; omega
    have hpair_sum :
        ∑ r ∈ Finset.Ico 1 p, 2 * C.numChunks * (C.k - 2 * r) ≤
        ∑ r ∈ Finset.Ico 1 p, (colSumAt r + colSumAt (C.k - r)) := by
      refine Finset.sum_le_sum fun r hr => ?_
      have := Finset.mem_Ico.mp hr
      simp only [colSumAt, show r < C.k by omega, show C.k - r < C.k by omega, ↓reduceDIte]
      exact hpair_int r this.1 (by omega)
    have hval_pair : ∑ r ∈ Finset.Ico 1 p, 2 * C.numChunks * (C.k - 2 * r) =
        C.numChunks * (2 * (p - 1) ^ 2) := by
      have haux : ∀ m : ℕ, 1 ≤ m →
          ∑ r ∈ Finset.Ico 1 m, (2 * m - 1 - 2 * r) = (m - 1) ^ 2 := by
        intro m hm
        have hbij : ∑ r ∈ Finset.Ico 1 m, (2 * m - 1 - 2 * r) =
            ∑ s ∈ Finset.range (m - 1), (2 * s + 1) := by
          refine Finset.sum_bij (fun r _ => m - 1 - r)
            (fun r hr => Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hr; omega))
            (fun a ha b hb h => by
              have := Finset.mem_Ico.mp ha; have := Finset.mem_Ico.mp hb; omega)
            (fun s hs => ⟨m - 1 - s, Finset.mem_Ico.mpr ⟨by have := Finset.mem_range.mp hs; omega,
              by omega⟩, by have := Finset.mem_range.mp hs; omega⟩)
            (fun r hr => by have := Finset.mem_Ico.mp hr; omega)
        rw [hbij]
        have hodd_sum : ∀ t : ℕ, ∑ s ∈ Finset.range t, (2 * s + 1) = t ^ 2 := by
          intro t
          induction t with
          | zero => simp
          | succ t ih => rw [Finset.sum_range_succ, ih]; ring
        rw [hodd_sum]
      rw [← Finset.mul_sum, ← h2p, haux p hp_pos]
      ring
    rw [hdecomp, hsum_gapAt]
    change C.n * (C.k + 2) + C.n / C.k ≤ 2 * C.n + ∑ j : Fin C.k, colSum j
    rw [hsum_k]
    have htot : C.numChunks * C.k + C.numChunks * (2 * (p - 1) ^ 2) ≤
        colSum ⟨0, hk_pos⟩ +
        ∑ r ∈ Finset.Ico 1 p, (colSumAt r + colSumAt (C.k - r)) := by
      have h1 : C.numChunks * C.k ≤ colSum ⟨0, hk_pos⟩ := hbd0
      omega
    have hident : 2 * C.n + (C.numChunks * C.k + C.numChunks * (2 * (p - 1) ^ 2)) =
        C.n * (C.k + 2) + C.n / C.k := by
      have hL2 : C.numChunks = 2 * (C.n / C.k) := C.numChunks_eq_two_mul
      have h2p_eq : 2 * p = C.k + 1 := by omega
      have hp1 : p - 1 + 1 = p := by omega
      have h2p_sub : 2 * p - 1 = 2 * (p - 1) + 1 := by omega
      have hstep : 2 * (p - 1) ^ 2 + 2 * (2 * p - 1) = 2 * p ^ 2 := by
        rw [h2p_sub]
        calc 2 * (p - 1) ^ 2 + 2 * (2 * (p - 1) + 1)
            = 2 * (p - 1 + 1) ^ 2 := by ring
          _ = 2 * p ^ 2 := by rw [hp1]
      have h1 : 2 * (2 * C.n + (C.numChunks * C.k + C.numChunks * (2 * (p - 1) ^ 2))) =
          2 * (C.n * (C.k + 2) + C.n / C.k) := by
        calc 2 * (2 * C.n + (C.numChunks * C.k + C.numChunks * (2 * (p - 1) ^ 2)))
            = 2 * (C.numChunks * (2 * (p - 1) ^ 2 + 2 * C.k)) := by rw [← hLk]; ring
          _ = 2 * (C.numChunks * (2 * (p - 1) ^ 2 + 2 * (2 * p - 1))) := by rw [h2p]
          _ = 2 * (C.numChunks * (2 * p ^ 2)) := by rw [hstep]
          _ = C.numChunks * (2 * p) * (2 * p) := by ring
          _ = C.numChunks * (C.k + 1) * (C.k + 1) := by rw [h2p_eq]
          _ = (C.numChunks * C.k) * C.k + 2 * (C.numChunks * C.k) + C.numChunks := by ring
          _ = (2 * C.n) * C.k + 2 * (2 * C.n) + 2 * (C.n / C.k) := by rw [hLk, hL2]
          _ = 2 * (C.n * (C.k + 2) + C.n / C.k) := by ring
      omega
    omega

/-! ### Disproof of Literal "Non-Crossing" Claim (`main.tex:646-648`) & Repaired Main Theorem -/

/-- Canonical 4-point chunked circle configuration (`n = 2, k = 2`): two red points
`(1, 0), (0, 1)` and two blue points `(-1, 0), (0, -1)` equidistantly placed on the unit circle
in `EuclideanSpace ℝ (Fin 2)`. -/
def cexCircleK2N2 : ChunkedCircle where
  n := 2
  k := 2
  hk_pos := by decide
  hk_dvd := dvd_rfl
  hn_ge := by decide

/-- **Disproof of literal "non-crossing" requirement in Section 5 (`main.tex:646-648`)**:
On the chunked equidistant unit-circle instance `cexCircleK2N2` (`n = 2, k = 2`, points
`(1, 0), (0, 1)` red and `(-1, 0), (0, -1)` blue), EVERY bichromatic Hamiltonian tour contains
both diagonals `{(1, 0), (-1, 0)}` and `{(0, 1), (0, -1)}`, whose open straight segments in
`EuclideanSpace ℝ (Fin 2)` intersect strictly at `(0, 0)`. Therefore no non-crossing bichromatic
TS tour exists on this balanced circle instance. -/
theorem circleTSP_noncrossing_impossible_k2_n2 :
    ∀ (tour : List (Fin (2 * cexCircleK2N2.n)))
      (htour : IsBichromaticCircleTour cexCircleK2N2 tour),
      ∃ (t₁ t₂ : Fin 4),
        let u₁ := tour[t₁.val]'(by rw [htour.length_eq]; exact t₁.isLt)
        let v₁ :=
          tour[(t₁.val + 1) % 4]'(by rw [htour.length_eq]; exact Nat.mod_lt _ (by decide))
        let u₂ := tour[t₂.val]'(by rw [htour.length_eq]; exact t₂.isLt)
        let v₂ :=
          tour[(t₂.val + 1) % 4]'(by rw [htour.length_eq]; exact Nat.mod_lt _ (by decide))
        s(u₁, v₁) ≠ s(u₂, v₂) ∧
        ¬ Disjoint (openSegment ℝ (cexCircleK2N2.point u₁) (cexCircleK2N2.point v₁))
          (openSegment ℝ (cexCircleK2N2.point u₂) (cexCircleK2N2.point v₂)) := by
  intro tour htour
  have hlen : tour.length = 4 := htour.length_eq
  let v : Fin 4 → Fin (2 * cexCircleK2N2.n) := fun t => tour[t.val]'(by rw [hlen]; exact t.isLt)
  have hv_inj : Function.Injective v := fun a b hab => by
    have hnd := List.nodup_iff_injective_getElem.mp htour.nodup
    have hfin := hnd (a₁ := ⟨a.val, by rw [hlen]; exact a.isLt⟩)
      (a₂ := ⟨b.val, by rw [hlen]; exact b.isLt⟩) hab
    exact Fin.ext (congrArg (Fin.val : Fin tour.length → ℕ) hfin)
  have hstep : ∀ t : Fin 4,
      cexCircleK2N2.color (v t) ≠
        cexCircleK2N2.color (v ⟨(t.val + 1) % 4, Nat.mod_lt _ (by decide)⟩) :=
    fun t => htour.step_color_ne t.val t.isLt
  -- Every cyclic edge `e t = s(v t, v (t + 1))` connects `{0, 1}` (red) to `{2, 3}` (blue),
  -- and the 4 cyclic edges are pairwise distinct, hence exhaust all 4 red-blue pairs.
  let p0 : Fin (2 * cexCircleK2N2.n) := ⟨0, by decide⟩
  let p1 : Fin (2 * cexCircleK2N2.n) := ⟨1, by decide⟩
  let p2 : Fin (2 * cexCircleK2N2.n) := ⟨2, by decide⟩
  let p3 : Fin (2 * cexCircleK2N2.n) := ⟨3, by decide⟩
  let e : Fin 4 → Sym2 (Fin (2 * cexCircleK2N2.n)) := fun t =>
    s(v t, v ⟨(t.val + 1) % 4, Nat.mod_lt _ (by decide)⟩)
  have he_inj : Function.Injective e := by
    intro a b hab
    rcases Sym2.eq_iff.mp hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hv_inj h1
    · exfalso
      have ha : a = ⟨(b.val + 1) % 4, Nat.mod_lt _ (by decide)⟩ := hv_inj h1
      have hb : ⟨(a.val + 1) % 4, Nat.mod_lt _ (by decide)⟩ = b := hv_inj h2
      have hv1 := congrArg Fin.val ha
      have hv2 := congrArg Fin.val hb
      dsimp only at hv1 hv2
      omega
  let rbEdges : Finset (Sym2 (Fin (2 * cexCircleK2N2.n))) :=
    {s(p0, p2), s(p0, p3), s(p1, p2), s(p1, p3)}
  have he_mem : ∀ t : Fin 4, e t ∈ rbEdges := by
    intro t
    have hc := hstep t
    have hcol : ∀ x : Fin (2 * cexCircleK2N2.n),
        cexCircleK2N2.color x = if x.val < 2 then .red else .blue := by
      intro x
      rw [ChunkedCircle.color_apply]
      have hx : x.val < 4 := x.isLt
      have hk : cexCircleK2N2.k = 2 := rfl
      rw [hk]
      have hdiv : (x.val / 2 % 2 = 0) ↔ x.val < 2 := by omega
      by_cases h : x.val < 2 <;> simp [hdiv, h]
    rw [hcol, hcol] at hc
    set x : Fin (2 * cexCircleK2N2.n) := v t
    set y : Fin (2 * cexCircleK2N2.n) := v ⟨(t.val + 1) % 4, Nat.mod_lt _ (by decide)⟩
    have hxy : (x.val < 2 ∧ 2 ≤ y.val) ∨ (2 ≤ x.val ∧ y.val < 2) := by
      by_cases hx : x.val < 2 <;> by_cases hy : y.val < 2 <;> simp [hx, hy] at hc <;> omega
    have hpair : ∀ a b : Fin (2 * cexCircleK2N2.n),
        a.val < 2 → 2 ≤ b.val → s(a, b) ∈ rbEdges := by
      intro a b ha hb
      have ha' : a = p0 ∨ a = p1 := by
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ha) with h0 | h1
        · left; exact Fin.ext (by dsimp [p0]; omega)
        · right; exact Fin.ext (by dsimp [p1]; omega)
      have hb' : b = p2 ∨ b = p3 := by
        have hlt : b.val < 4 := b.isLt
        by_cases h2 : b.val = 2
        · left; exact Fin.ext (by dsimp [p2]; omega)
        · right; exact Fin.ext (by dsimp [p3]; omega)
      rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl <;> simp [rbEdges]
    change s(x, y) ∈ rbEdges
    rcases hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact hpair x y hx hy
    · rw [Sym2.eq_swap]; exact hpair y x hy hx
  have himg_sub : Finset.univ.image e ⊆ rbEdges := by
    intro s hs
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hs
    exact he_mem t
  have hcard_img : (Finset.univ.image e).card = 4 := by
    rw [Finset.card_image_of_injective _ he_inj, Finset.card_univ, Fintype.card_fin]
  have hcard_rb : rbEdges.card = 4 := by decide
  have himg_eq : Finset.univ.image e = rbEdges :=
    Finset.eq_of_subset_of_card_le himg_sub (by omega)
  have h02 : s(p0, p2) ∈ Finset.univ.image e := by
    rw [himg_eq]; simp [rbEdges]
  have h13 : s(p1, p3) ∈ Finset.univ.image e := by
    rw [himg_eq]; simp [rbEdges]
  obtain ⟨t₁, _, ht₁⟩ := Finset.mem_image.mp h02
  obtain ⟨t₂, _, ht₂⟩ := Finset.mem_image.mp h13
  -- Compute the 4 unit-circle coordinates and show `(0, 0)` lies in both open diagonals.
  have hp02 : cexCircleK2N2.point p0 + cexCircleK2N2.point p2 = 0 := by
    ext j
    fin_cases j
    · change (cexCircleK2N2.point p0) 0 + (cexCircleK2N2.point p2) 0 = 0
      rw [ChunkedCircle.point_zero, ChunkedCircle.point_zero]
      have h0 : ((p0.val : ℝ) * (2 * Real.pi / (2 * (cexCircleK2N2.n : ℝ)))) = 0 := by
        simp [p0, cexCircleK2N2]
      have h2 : ((p2.val : ℝ) * (2 * Real.pi / (2 * (cexCircleK2N2.n : ℝ)))) = Real.pi := by
        simp only [p2, cexCircleK2N2]; push_cast; ring
      rw [h0, h2, Real.cos_zero, Real.cos_pi]; ring
    · change (cexCircleK2N2.point p0) 1 + (cexCircleK2N2.point p2) 1 = 0
      rw [ChunkedCircle.point_one, ChunkedCircle.point_one]
      have h0 : ((p0.val : ℝ) * (2 * Real.pi / (2 * (cexCircleK2N2.n : ℝ)))) = 0 := by
        simp [p0, cexCircleK2N2]
      have h2 : ((p2.val : ℝ) * (2 * Real.pi / (2 * (cexCircleK2N2.n : ℝ)))) = Real.pi := by
        simp only [p2, cexCircleK2N2]; push_cast; ring
      rw [h0, h2, Real.sin_zero, Real.sin_pi]; ring
  have hp13 : cexCircleK2N2.point p1 + cexCircleK2N2.point p3 = 0 := by
    ext j
    fin_cases j
    · change (cexCircleK2N2.point p1) 0 + (cexCircleK2N2.point p3) 0 = 0
      rw [ChunkedCircle.point_zero, ChunkedCircle.point_zero]
      have h1 : ((p1.val : ℝ) * (2 * Real.pi / (2 * (cexCircleK2N2.n : ℝ)))) = Real.pi / 2 := by
        simp only [p1, cexCircleK2N2]; push_cast; ring
      have h3 : ((p3.val : ℝ) * (2 * Real.pi / (2 * (cexCircleK2N2.n : ℝ)))) =
          Real.pi / 2 + Real.pi := by
        simp only [p3, cexCircleK2N2]; push_cast; ring
      rw [h1, h3, Real.cos_add_pi]; ring
    · change (cexCircleK2N2.point p1) 1 + (cexCircleK2N2.point p3) 1 = 0
      rw [ChunkedCircle.point_one, ChunkedCircle.point_one]
      have h1 : ((p1.val : ℝ) * (2 * Real.pi / (2 * (cexCircleK2N2.n : ℝ)))) = Real.pi / 2 := by
        simp only [p1, cexCircleK2N2]; push_cast; ring
      have h3 : ((p3.val : ℝ) * (2 * Real.pi / (2 * (cexCircleK2N2.n : ℝ)))) =
          Real.pi / 2 + Real.pi := by
        simp only [p3, cexCircleK2N2]; push_cast; ring
      rw [h1, h3, Real.sin_add_pi]; ring
  have hzero02 : (0 : EuclideanSpace ℝ (Fin 2)) ∈
      openSegment ℝ (cexCircleK2N2.point p0) (cexCircleK2N2.point p2) := by
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [← smul_add, hp02, smul_zero]
  have hzero13 : (0 : EuclideanSpace ℝ (Fin 2)) ∈
      openSegment ℝ (cexCircleK2N2.point p1) (cexCircleK2N2.point p3) := by
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [← smul_add, hp13, smul_zero]
  refine ⟨t₁, t₂, ?_, ?_⟩
  · change e t₁ ≠ e t₂
    rw [ht₁, ht₂]; decide
  · have hseg1 : openSegment ℝ (cexCircleK2N2.point (v t₁))
        (cexCircleK2N2.point (v ⟨(t₁.val + 1) % 4, Nat.mod_lt _ (by decide)⟩)) =
        openSegment ℝ (cexCircleK2N2.point p0) (cexCircleK2N2.point p2) := by
      rcases Sym2.eq_iff.mp ht₁ with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]
      · rw [h1, h2, openSegment_symm]
    have hseg2 : openSegment ℝ (cexCircleK2N2.point (v t₂))
        (cexCircleK2N2.point (v ⟨(t₂.val + 1) % 4, Nat.mod_lt _ (by decide)⟩)) =
        openSegment ℝ (cexCircleK2N2.point p1) (cexCircleK2N2.point p3) := by
      rcases Sym2.eq_iff.mp ht₂ with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]
      · rw [h1, h2, openSegment_symm]
    change ¬ Disjoint (openSegment ℝ (cexCircleK2N2.point (v t₁))
        (cexCircleK2N2.point (v ⟨(t₁.val + 1) % 4, Nat.mod_lt _ (by decide)⟩)))
      (openSegment ℝ (cexCircleK2N2.point (v t₂))
        (cexCircleK2N2.point (v ⟨(t₂.val + 1) % 4, Nat.mod_lt _ (by decide)⟩)))
    rw [hseg1, hseg2, Set.not_disjoint_iff]
    exact ⟨0, hzero02, hzero13⟩

/-! ### Repaired Section 5 Theorem (`main.tex:646-648`) & Non-Vacuity Witness -/

/-- **Repaired Section 5 Theorem (`main.tex:646-648`)**: For any chunked equidistant bichromatic
point configuration `C : ChunkedCircle` on a circle (`1 ≤ k`, `k ∣ n`, `2 ≤ n`), `circleTourM C`
computes an optimum bichromatic traveling salesman tour in linear time (`2 * C.n` ticks in
`TimeM ℕ`), achieving exact arc-count length `C.n * (C.k + 2) + 2 * C.n / C.k` for even `C.k`
and `C.n * (C.k + 2) + C.n / C.k` for odd `C.k`. -/
theorem circleTSP_optimum_linearTime (C : ChunkedCircle) :
    IsMinBichromaticCircleTour C (circleTourM C).ret ∧
    (circleTourM C).time = 2 * C.n ∧
    (Even C.k → cycleCost (circleArcDist C.n) (circleTourM C).ret =
      C.n * (C.k + 2) + 2 * C.n / C.k) ∧
    (Odd C.k → cycleCost (circleArcDist C.n) (circleTourM C).ret =
      C.n * (C.k + 2) + C.n / C.k) := by
  rcases Nat.even_or_odd C.k with heven | hodd
  · have h := evenCircleTour_valid_and_cost C heven
    have hct : circleTourM C = evenCircleTourM C := circleTourM_of_even C heven
    refine ⟨(isMinBichromaticCircleTour_iff C _).mpr ⟨hct ▸ h.1, fun tour' htour' => ?_⟩,
      hct ▸ h.2.2.2, fun _ => hct ▸ h.2.1,
      fun ho => absurd ho (Nat.not_odd_iff_even.mpr heven)⟩
    rw [hct, h.2.1]
    exact (circleTour_lower_bound C htour').1 heven
  · have h := oddCircleTour_valid_and_cost C hodd
    have hct : circleTourM C = oddCircleTourM C := circleTourM_of_odd C hodd
    refine ⟨(isMinBichromaticCircleTour_iff C _).mpr ⟨hct ▸ h.1, fun tour' htour' => ?_⟩,
      hct ▸ h.2.2.2, fun he => absurd he (Nat.not_even_iff_odd.mpr hodd),
      fun _ => hct ▸ h.2.1⟩
    rw [hct, h.2.1]
    exact (circleTour_lower_bound C htour').2 hodd

/-- Non-vacuity witness for Section 5 (both even `k = 4, n = 8` as in Figure 9 / `main.tex:558`
and odd `k = 3, n = 6`): `circleTourM` computes minimum-length bichromatic Hamiltonian tours in
linear time achieving exact costs `8 * (4 + 2) + 4 = 52` and `6 * (3 + 2) + 2 = 32`. -/
theorem circleTSP_nonvacuity_witness :
    ∃ (Ce Co : ChunkedCircle),
      Even Ce.k ∧ Odd Co.k ∧
      IsMinBichromaticCircleTour Ce (circleTourM Ce).ret ∧
      cycleCost (circleArcDist Ce.n) (circleTourM Ce).ret = 52 ∧
      (circleTourM Ce).time = 16 ∧
      IsMinBichromaticCircleTour Co (circleTourM Co).ret ∧
      cycleCost (circleArcDist Co.n) (circleTourM Co).ret = 32 ∧
      (circleTourM Co).time = 12 := by
  let Ce : ChunkedCircle :=
    { n := 8, k := 4, hk_pos := by decide, hk_dvd := ⟨2, rfl⟩, hn_ge := by decide }
  let Co : ChunkedCircle :=
    { n := 6, k := 3, hk_pos := by decide, hk_dvd := ⟨2, rfl⟩, hn_ge := by decide }
  have hCe := circleTSP_optimum_linearTime Ce
  have hCo := circleTSP_optimum_linearTime Co
  have he : Even Ce.k := ⟨2, rfl⟩
  have ho : Odd Co.k := ⟨1, rfl⟩
  exact ⟨Ce, Co, he, ho, hCe.1, by simpa [Ce] using hCe.2.2.1 he, hCe.2.1,
    hCo.1, by simpa [Co] using hCo.2.2.2 ho, hCo.2.1⟩

end

end Papers.arxiv_1911_08924
