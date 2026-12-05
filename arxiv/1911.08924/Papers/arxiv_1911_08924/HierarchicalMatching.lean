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

public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.GroupTheory.Perm.Basic
public import Papers.arxiv_1911_08924.Defs
public import TauCeti.Combinatorics.ChordDiagram
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Bichromatic Hierarchical Matchings and Uncrossing

This module formalizes hierarchical bichromatic matchings (`main.tex:162-167`) and the
weight-nonincreasing uncrossing procedure reused in both Section 2.1 (non-crossing Hamiltonian
path construction) and Section 4 (minimum-weight non-crossing matching):

- `IsBichromaticMatching`: color-reversing involution on `Fin N`, bridged to
  `TauCeti.IsPerfectMatching`.
- `IsHierarchicalMatching`: non-interleaving matching (`main.tex:162-165`), proved equivalent to
  `TauCeti`'s `Equiv.Perm.IsNoncrossingMatching`.
- `uncrossSwap` and `uncrossLoopM`: iterative uncrossing (`main.tex:167`), proved to terminate
  in polynomial time (`TimeM ℕ`) via `uncrossPotential` without increasing total Euclidean
  matching weight (`matchingWeight_uncrossSwap_le`, `exists_hierarchical_matching_weight_le`).
-/

namespace Papers.arxiv_1911_08924

open Cslib.Algorithms.Lean

public section

/-- A bichromatic perfect matching on `P`, represented as a color-reversing involution on
`Fin N`. -/
def IsBichromaticMatching {N : ℕ} (P : CollinearBichromatic N)
    (σ : Equiv.Perm (Fin N)) : Prop :=
  Function.Involutive σ ∧ ∀ i : Fin N, P.color (σ i) ≠ P.color i

theorem isBichromaticMatching_iff {N : ℕ} {P : CollinearBichromatic N}
    {σ : Equiv.Perm (Fin N)} :
    IsBichromaticMatching P σ ↔
      Function.Involutive σ ∧ ∀ i : Fin N, P.color (σ i) ≠ P.color i := by
  rfl

theorem IsBichromaticMatching.involutive {N : ℕ} {P : CollinearBichromatic N}
    {σ : Equiv.Perm (Fin N)} (h : IsBichromaticMatching P σ) : Function.Involutive σ := h.1

theorem IsBichromaticMatching.color_ne {N : ℕ} {P : CollinearBichromatic N}
    {σ : Equiv.Perm (Fin N)} (h : IsBichromaticMatching P σ) (i : Fin N) :
    P.color (σ i) ≠ P.color i := h.2 i

theorem IsBichromaticMatching.ne_self {N : ℕ} {P : CollinearBichromatic N}
    {σ : Equiv.Perm (Fin N)} (h : IsBichromaticMatching P σ) (i : Fin N) : σ i ≠ i := by
  intro heq
  have hc := h.2 i
  rw [heq] at hc
  exact hc rfl

theorem IsBichromaticMatching.isPerfectMatching_tauCeti {N : ℕ} {P : CollinearBichromatic N}
    {σ : Equiv.Perm (Fin N)} (h : IsBichromaticMatching P σ) : TauCeti.IsPerfectMatching σ :=
  TauCeti.isPerfectMatching_iff.mpr ⟨h.1, h.ne_self⟩

/-- Hierarchical matching (`main.tex:162-165`): for any two matched edges `(u, v)` and `(w, x)`
with `u < v`, `w < x`, and `u < w`, either `v < w` (disjoint) or `x < v` (`(u, v)` contains
`(w, x)`). -/
def IsHierarchicalMatching {N : ℕ} (σ : Equiv.Perm (Fin N)) : Prop :=
  ∀ ⦃u w : Fin N⦄, u < σ u → w < σ w → u < w → σ u < w ∨ σ w < σ u

theorem isHierarchicalMatching_iff {N : ℕ} {σ : Equiv.Perm (Fin N)} :
    IsHierarchicalMatching σ ↔
      ∀ ⦃u w : Fin N⦄, u < σ u → w < σ w → u < w → σ u < w ∨ σ w < σ u := by
  rfl

/-- Bridge to `TauCeti.Combinatorics.ChordDiagram`: a bichromatic perfect matching is
hierarchical (`main.tex:162-165`) if and only if it satisfies `Equiv.Perm.IsNoncrossingMatching`. -/
theorem isHierarchicalMatching_iff_isNoncrossingMatching {N : ℕ} {P : CollinearBichromatic N}
    {σ : Equiv.Perm (Fin N)} (hM : IsBichromaticMatching P σ) :
    IsHierarchicalMatching σ ↔ σ.IsNoncrossingMatching := by
  rw [Equiv.Perm.isNoncrossingMatching_iff]
  constructor
  · intro h a b hab hb
    have hlt_a : a < σ a := lt_trans hab hb
    rcases lt_trichotomy b (σ b) with hlt_b | heq_b | hgt_b
    · rcases h hlt_a hlt_b hab with hdisj | hnest
      · exact absurd hdisj (not_lt.mpr hb.le)
      · exact not_lt.mpr hnest.le
    · exact absurd heq_b.symm (hM.ne_self b)
    · exact not_lt.mpr (lt_trans hgt_b hb).le
  · intro h u w hu hw huw
    rcases lt_trichotomy (σ u) w with h1 | h2 | h3
    · exact Or.inl h1
    · exfalso
      have hwu : σ w = u := by rw [← h2, hM.1 u]
      have : u < u := lt_trans huw (hwu ▸ hw)
      exact lt_irrefl _ this
    · right
      rcases lt_trichotomy (σ w) (σ u) with hlt | heq | hgt
      · exact hlt
      · exfalso
        exact huw.ne (σ.injective heq).symm
      · exact absurd hgt (h huw h3)

/-- Total Euclidean weight of a matching `σ`, summing `dist (P.point u) (P.point (σ u))` over
all pairs `u < σ u`. -/
noncomputable def matchingWeight {N : ℕ} (P : CollinearBichromatic N)
    (σ : Equiv.Perm (Fin N)) : ℝ :=
  ∑ u : Fin N, if u < σ u then P.coord (σ u) - P.coord u else 0

theorem matchingWeight_eq_sum {N : ℕ} (P : CollinearBichromatic N) (σ : Equiv.Perm (Fin N)) :
    matchingWeight P σ =
      ∑ u : Fin N, if u < σ u then P.coord (σ u) - P.coord u else 0 := by
  rfl

/-- Sum of index spans `∑_{u < σ u} (σ u - u)` of a matching. -/
def matchingSpanSum {N : ℕ} (σ : Equiv.Perm (Fin N)) : ℕ :=
  ∑ u : Fin N, if u < σ u then (σ u).val - u.val else 0

/-- Sum of squared index spans `∑_{u < σ u} (σ u - u)^2` of a matching. -/
def matchingSqSpanSum {N : ℕ} (σ : Equiv.Perm (Fin N)) : ℕ :=
  ∑ u : Fin N, if u < σ u then ((σ u).val - u.val) ^ 2 else 0

/-- Explicit 4-vertex uncrossing involution replacement (`main.tex:167`) for a violating pair
`u < w < v < x` with `σ u = v`, `σ w = x`: replaces `(u, v), (w, x)` by `(u, x), (w, v)` if
`color u = color w`, and by `(u, w), (v, x)` otherwise. -/
def uncrossSwap {N : ℕ} (P : CollinearBichromatic N) (σ : Equiv.Perm (Fin N))
    (u w : Fin N) : Equiv.Perm (Fin N) :=
  if P.color u = P.color w then
    σ * Equiv.swap u w * Equiv.swap (σ u) (σ w)
  else
    σ * Equiv.swap w (σ u) * Equiv.swap u (σ w)

theorem uncrossSwap_apply_same {N : ℕ} {P : CollinearBichromatic N}
    {σ : Equiv.Perm (Fin N)} (hM : IsBichromaticMatching P σ) {u w : Fin N}
    (huw : u < w) (hwv : w < σ u) (hvx : σ u < σ w) (hcol : P.color u = P.color w) :
    let τ := uncrossSwap P σ u w
    τ u = σ w ∧ τ (σ w) = u ∧ τ w = σ u ∧ τ (σ u) = w ∧
    (∀ z, z ≠ u → z ≠ w → z ≠ σ u → z ≠ σ w → τ z = σ z) := by
  have huv : u ≠ σ u := (lt_trans huw hwv).ne
  have hux : u ≠ σ w := (lt_trans (lt_trans huw hwv) hvx).ne
  have hwx : w ≠ σ w := (lt_trans hwv hvx).ne
  have hne_wv : w ≠ σ u := hwv.ne
  dsimp only [uncrossSwap]
  simp only [hcol, ↓reduceIte, Equiv.Perm.mul_apply]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Equiv.swap_apply_of_ne_of_ne huv hux, Equiv.swap_apply_left]
  · rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne huv.symm hne_wv.symm, hM.1 u]
  · rw [Equiv.swap_apply_of_ne_of_ne hne_wv hwx, Equiv.swap_apply_right]
  · rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hux.symm hwx.symm, hM.1 w]
  · intro z h1 h2 h3 h4
    rw [Equiv.swap_apply_of_ne_of_ne h3 h4, Equiv.swap_apply_of_ne_of_ne h1 h2]

theorem uncrossSwap_apply_diff {N : ℕ} {P : CollinearBichromatic N}
    {σ : Equiv.Perm (Fin N)} (hM : IsBichromaticMatching P σ) {u w : Fin N}
    (huw : u < w) (hwv : w < σ u) (hvx : σ u < σ w) (hcol : P.color u ≠ P.color w) :
    let τ := uncrossSwap P σ u w
    τ u = w ∧ τ w = u ∧ τ (σ u) = σ w ∧ τ (σ w) = σ u ∧
    (∀ z, z ≠ u → z ≠ w → z ≠ σ u → z ≠ σ w → τ z = σ z) := by
  have huv : u ≠ σ u := (lt_trans huw hwv).ne
  have hux : u ≠ σ w := (lt_trans (lt_trans huw hwv) hvx).ne
  have hwx : w ≠ σ w := (lt_trans hwv hvx).ne
  have hne_uw : u ≠ w := huw.ne
  have hne_vx : σ u ≠ σ w := hvx.ne
  dsimp only [uncrossSwap]
  simp only [hcol, ↓reduceIte, Equiv.Perm.mul_apply]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hwx.symm hne_vx.symm, hM.1 w]
  · rw [Equiv.swap_apply_of_ne_of_ne hne_uw.symm hwx, Equiv.swap_apply_left, hM.1 u]
  · rw [Equiv.swap_apply_of_ne_of_ne huv.symm hne_vx, Equiv.swap_apply_right]
  · rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hne_uw huv]
  · intro z h1 h2 h3 h4
    rw [Equiv.swap_apply_of_ne_of_ne h1 h4, Equiv.swap_apply_of_ne_of_ne h2 h3]

/-- One uncrossing step preserves `IsBichromaticMatching` (`main.tex:167`). -/
theorem uncrossSwap_isBichromaticMatching {N : ℕ} {P : CollinearBichromatic N}
    {σ : Equiv.Perm (Fin N)} (hM : IsBichromaticMatching P σ) {u w : Fin N}
    (huw : u < w) (hwv : w < σ u) (hvx : σ u < σ w) :
    IsBichromaticMatching P (uncrossSwap P σ u w) := by
  by_cases hcol : P.color u = P.color w
  · obtain ⟨h1, h2, h3, h4, h5⟩ := uncrossSwap_apply_same hM huw hwv hvx hcol
    have hcu : P.color (σ u) ≠ P.color u := hM.2 u
    have hcw : P.color (σ w) ≠ P.color w := hM.2 w
    constructor
    · intro z
      by_cases zu : z = u
      · subst zu; rw [h1, h2]
      by_cases zw : z = w
      · subst zw; rw [h3, h4]
      by_cases zv : z = σ u
      · subst zv; rw [h4, h3]
      by_cases zx : z = σ w
      · subst zx; rw [h2, h1]
      rw [h5 z zu zw zv zx]
      have hsz_u : σ z ≠ u := fun h => zv (by rw [← h, hM.1])
      have hsz_w : σ z ≠ w := fun h => zx (by rw [← h, hM.1])
      have hsz_v : σ z ≠ σ u := fun h => zu (σ.injective h)
      have hsz_x : σ z ≠ σ w := fun h => zw (σ.injective h)
      rw [h5 (σ z) hsz_u hsz_w hsz_v hsz_x, hM.1]
    · intro z
      by_cases zu : z = u
      · subst zu; rw [h1, hcol]; exact hcw
      by_cases zw : z = w
      · subst zw; rw [h3, ← hcol]; exact hcu
      by_cases zv : z = σ u
      · subst zv; rw [h4, ← hcol]; exact hcu.symm
      by_cases zx : z = σ w
      · subst zx; rw [h2, hcol]; exact hcw.symm
      rw [h5 z zu zw zv zx]
      exact hM.2 z
  · obtain ⟨h1, h2, h3, h4, h5⟩ := uncrossSwap_apply_diff hM huw hwv hvx hcol
    have hcu : P.color (σ u) ≠ P.color u := hM.2 u
    have hcw : P.color (σ w) ≠ P.color w := hM.2 w
    have hcvx : P.color (σ u) ≠ P.color (σ w) := by
      have h1' := PointColor.eq_flip_of_ne hcu
      have h2' := PointColor.eq_flip_of_ne hcw
      intro heq
      rw [h1', h2'] at heq
      have : P.color u = P.color w := by
        have := congrArg PointColor.flip heq
        simpa using this
      exact hcol this
    constructor
    · intro z
      by_cases zu : z = u
      · subst zu; rw [h1, h2]
      by_cases zw : z = w
      · subst zw; rw [h2, h1]
      by_cases zv : z = σ u
      · subst zv; rw [h3, h4]
      by_cases zx : z = σ w
      · subst zx; rw [h4, h3]
      rw [h5 z zu zw zv zx]
      have hsz_u : σ z ≠ u := fun h => zv (by rw [← h, hM.1])
      have hsz_w : σ z ≠ w := fun h => zx (by rw [← h, hM.1])
      have hsz_v : σ z ≠ σ u := fun h => zu (σ.injective h)
      have hsz_x : σ z ≠ σ w := fun h => zw (σ.injective h)
      rw [h5 (σ z) hsz_u hsz_w hsz_v hsz_x, hM.1]
    · intro z
      by_cases zu : z = u
      · subst zu; rw [h1]; exact Ne.symm hcol
      by_cases zw : z = w
      · subst zw; rw [h2]; exact hcol
      by_cases zv : z = σ u
      · subst zv; rw [h3]; exact hcvx.symm
      by_cases zx : z = σ w
      · subst zx; rw [h4]; exact hcvx
      rw [h5 z zu zw zv zx]
      exact hM.2 z

private theorem sum_four_split_comm {M : Type*} [AddCommMonoid M] {N : ℕ} (f : Fin N → M)
    {a b c d : Fin N} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (hcd : c ≠ d) :
    ∑ z : Fin N, f z = f a + f b + f c + f d +
      ∑ z ∈ (Finset.univ.filter fun z => z ≠ a ∧ z ≠ b ∧ z ≠ c ∧ z ≠ d), f z := by
  have hS : Finset.univ = ({a, b, c, d} : Finset (Fin N)) ∪
      (Finset.univ.filter fun z => z ≠ a ∧ z ≠ b ∧ z ≠ c ∧ z ≠ d) := by
    ext z
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_filter, true_and, true_iff]
    tauto
  have hdisj : Disjoint ({a, b, c, d} : Finset (Fin N))
      (Finset.univ.filter fun z => z ≠ a ∧ z ≠ b ∧ z ≠ c ∧ z ≠ d) := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz1
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz2
    tauto
  conv_lhs => rw [hS, Finset.sum_union hdisj]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    hab, hac, had, hbc, hbd, hcd, or_self, not_false_eq_true]
  ac_rfl

/-- Uncrossing a crossing pair never increases total Euclidean matching weight
(`main.tex:511`): the weight is preserved when `color u = color w` and strictly decreases by
`2 * (coord (σ u) - coord w)` when `color u ≠ color w`. -/
theorem matchingWeight_uncrossSwap_le {N : ℕ} {P : CollinearBichromatic N}
    {σ : Equiv.Perm (Fin N)} (hM : IsBichromaticMatching P σ) {u w : Fin N}
    (huw : u < w) (hwv : w < σ u) (hvx : σ u < σ w) :
    matchingWeight P (uncrossSwap P σ u w) ≤ matchingWeight P σ := by
  set v := σ u
  set x := σ w
  have hab : u ≠ w := huw.ne
  have hac : u ≠ v := (lt_trans huw hwv).ne
  have had : u ≠ x := (lt_trans (lt_trans huw hwv) hvx).ne
  have hbc : w ≠ v := hwv.ne
  have hbd : w ≠ x := (lt_trans hwv hvx).ne
  have hcd : v ≠ x := hvx.ne
  have hvu : ¬ v < σ v := by rw [hM.1 u]; exact not_lt.mpr (lt_trans huw hwv).le
  have hxw : ¬ x < σ x := by rw [hM.1 w]; exact not_lt.mpr (lt_trans hwv hvx).le
  have hw_σ : matchingWeight P σ = (P.coord v - P.coord u) + (P.coord x - P.coord w) +
      ∑ z ∈ (Finset.univ.filter fun z => z ≠ u ∧ z ≠ w ∧ z ≠ v ∧ z ≠ x),
        (if z < σ z then P.coord (σ z) - P.coord z else 0) := by
    rw [matchingWeight, sum_four_split_comm _ hab hac had hbc hbd hcd]
    simp only [lt_trans huw hwv, lt_trans hwv hvx, hvu, hxw, v, x, ↓reduceIte, add_zero]
  set τ := uncrossSwap P σ u w
  by_cases hcol : P.color u = P.color w
  · obtain ⟨h1, h2, h3, h4, h5⟩ := uncrossSwap_apply_same hM huw hwv hvx hcol
    have hrest : ∑ z ∈ (Finset.univ.filter fun z => z ≠ u ∧ z ≠ w ∧ z ≠ v ∧ z ≠ x),
        (if z < τ z then P.coord (τ z) - P.coord z else 0) =
      ∑ z ∈ (Finset.univ.filter fun z => z ≠ u ∧ z ≠ w ∧ z ≠ v ∧ z ≠ x),
        (if z < σ z then P.coord (σ z) - P.coord z else 0) := by
      refine Finset.sum_congr rfl fun z hz => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
      rw [h5 z hz.1 hz.2.1 hz.2.2.1 hz.2.2.2]
    have hw_τ : matchingWeight P τ = (P.coord x - P.coord u) + (P.coord v - P.coord w) +
        ∑ z ∈ (Finset.univ.filter fun z => z ≠ u ∧ z ≠ w ∧ z ≠ v ∧ z ≠ x),
          (if z < σ z then P.coord (σ z) - P.coord z else 0) := by
      rw [matchingWeight, sum_four_split_comm _ hab hac had hbc hbd hcd, hrest]
      simp only [τ, v, x, h1, h2, h3, h4, lt_trans (lt_trans huw hwv) hvx, hwv,
        not_lt.mpr hwv.le, not_lt.mpr (lt_trans (lt_trans huw hwv) hvx).le, ↓reduceIte, add_zero]
    linarith
  · obtain ⟨h1, h2, h3, h4, h5⟩ := uncrossSwap_apply_diff hM huw hwv hvx hcol
    have hrest : ∑ z ∈ (Finset.univ.filter fun z => z ≠ u ∧ z ≠ w ∧ z ≠ v ∧ z ≠ x),
        (if z < τ z then P.coord (τ z) - P.coord z else 0) =
      ∑ z ∈ (Finset.univ.filter fun z => z ≠ u ∧ z ≠ w ∧ z ≠ v ∧ z ≠ x),
        (if z < σ z then P.coord (σ z) - P.coord z else 0) := by
      refine Finset.sum_congr rfl fun z hz => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
      rw [h5 z hz.1 hz.2.1 hz.2.2.1 hz.2.2.2]
    have hw_τ : matchingWeight P τ = (P.coord w - P.coord u) + (P.coord x - P.coord v) +
        ∑ z ∈ (Finset.univ.filter fun z => z ≠ u ∧ z ≠ w ∧ z ≠ v ∧ z ≠ x),
          (if z < σ z then P.coord (σ z) - P.coord z else 0) := by
      rw [matchingWeight, sum_four_split_comm _ hab hac had hbc hbd hcd, hrest]
      simp only [τ, v, x, h1, h2, h3, h4, huw, hvx, not_lt.mpr huw.le, not_lt.mpr hvx.le,
        ↓reduceIte, add_zero]
    have hlt : P.coord w < P.coord v := P.coord_strictMono hwv
    linarith

private theorem matchingSqSpanSum_le {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    matchingSqSpanSum σ ≤ N ^ 3 := by
  calc
    matchingSqSpanSum σ ≤ ∑ _u : Fin N, N ^ 2 := by
      refine Finset.sum_le_sum fun u _ => ?_
      split_ifs
      · exact Nat.pow_le_pow_left (by omega) 2
      · exact Nat.zero_le _
    _ = N * N ^ 2 := by simp
    _ = N ^ 3 := by ring

/-- Termination potential `(N^3 + 1) * matchingSpanSum σ + (N^3 - matchingSqSpanSum σ)` strictly
decreases at every uncrossing step (`main.tex:167`). -/
def uncrossPotential {N : ℕ} (σ : Equiv.Perm (Fin N)) : ℕ :=
  (N ^ 3 + 1) * matchingSpanSum σ + (N ^ 3 - matchingSqSpanSum σ)

/-- Strict decrease of `uncrossPotential` under `uncrossSwap` (`main.tex:167`). -/
theorem uncrossPotential_uncrossSwap_lt {N : ℕ} {P : CollinearBichromatic N}
    {σ : Equiv.Perm (Fin N)} (hM : IsBichromaticMatching P σ) {u w : Fin N}
    (huw : u < w) (hwv : w < σ u) (hvx : σ u < σ w) :
    uncrossPotential (uncrossSwap P σ u w) < uncrossPotential σ := by
  set v := σ u
  set x := σ w
  have hab : u ≠ w := huw.ne
  have hac : u ≠ v := (lt_trans huw hwv).ne
  have had : u ≠ x := (lt_trans (lt_trans huw hwv) hvx).ne
  have hbc : w ≠ v := hwv.ne
  have hbd : w ≠ x := (lt_trans hwv hvx).ne
  have hcd : v ≠ x := hvx.ne
  have hvu : ¬ v < σ v := by rw [hM.1 u]; exact not_lt.mpr (lt_trans huw hwv).le
  have hxw : ¬ x < σ x := by rw [hM.1 w]; exact not_lt.mpr (lt_trans hwv hvx).le
  have hspan_σ : matchingSpanSum σ = (v.val - u.val) + (x.val - w.val) +
      ∑ z ∈ (Finset.univ.filter fun z => z ≠ u ∧ z ≠ w ∧ z ≠ v ∧ z ≠ x),
        (if z < σ z then (σ z).val - z.val else 0) := by
    rw [matchingSpanSum, sum_four_split_comm _ hab hac had hbc hbd hcd]
    simp only [lt_trans huw hwv, lt_trans hwv hvx, hvu, hxw, v, x, ↓reduceIte, add_zero]
  have hsq_σ : matchingSqSpanSum σ = (v.val - u.val) ^ 2 + (x.val - w.val) ^ 2 +
      ∑ z ∈ (Finset.univ.filter fun z => z ≠ u ∧ z ≠ w ∧ z ≠ v ∧ z ≠ x),
        (if z < σ z then ((σ z).val - z.val) ^ 2 else 0) := by
    rw [matchingSqSpanSum, sum_four_split_comm _ hab hac had hbc hbd hcd]
    simp only [lt_trans huw hwv, lt_trans hwv hvx, hvu, hxw, v, x, ↓reduceIte, add_zero]
  set τ := uncrossSwap P σ u w
  by_cases hcol : P.color u = P.color w
  · obtain ⟨h1, h2, h3, h4, h5⟩ := uncrossSwap_apply_same hM huw hwv hvx hcol
    have hrest_span : ∑ z ∈ (Finset.univ.filter fun z => z ≠ u ∧ z ≠ w ∧ z ≠ v ∧ z ≠ x),
        (if z < τ z then (τ z).val - z.val else 0) =
      ∑ z ∈ (Finset.univ.filter fun z => z ≠ u ∧ z ≠ w ∧ z ≠ v ∧ z ≠ x),
        (if z < σ z then (σ z).val - z.val else 0) := by
      refine Finset.sum_congr rfl fun z hz => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
      rw [h5 z hz.1 hz.2.1 hz.2.2.1 hz.2.2.2]
    have hrest_sq : ∑ z ∈ (Finset.univ.filter fun z => z ≠ u ∧ z ≠ w ∧ z ≠ v ∧ z ≠ x),
        (if z < τ z then ((τ z).val - z.val) ^ 2 else 0) =
      ∑ z ∈ (Finset.univ.filter fun z => z ≠ u ∧ z ≠ w ∧ z ≠ v ∧ z ≠ x),
        (if z < σ z then ((σ z).val - z.val) ^ 2 else 0) := by
      refine Finset.sum_congr rfl fun z hz => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
      rw [h5 z hz.1 hz.2.1 hz.2.2.1 hz.2.2.2]
    have hspan_τ : matchingSpanSum τ = (x.val - u.val) + (v.val - w.val) +
        ∑ z ∈ (Finset.univ.filter fun z => z ≠ u ∧ z ≠ w ∧ z ≠ v ∧ z ≠ x),
          (if z < σ z then (σ z).val - z.val else 0) := by
      rw [matchingSpanSum, sum_four_split_comm _ hab hac had hbc hbd hcd, hrest_span]
      simp only [τ, v, x, h1, h2, h3, h4, lt_trans (lt_trans huw hwv) hvx, hwv,
        not_lt.mpr hwv.le, not_lt.mpr (lt_trans (lt_trans huw hwv) hvx).le, ↓reduceIte, add_zero]
    have hsq_τ : matchingSqSpanSum τ = (x.val - u.val) ^ 2 + (v.val - w.val) ^ 2 +
        ∑ z ∈ (Finset.univ.filter fun z => z ≠ u ∧ z ≠ w ∧ z ≠ v ∧ z ≠ x),
          (if z < σ z then ((σ z).val - z.val) ^ 2 else 0) := by
      rw [matchingSqSpanSum, sum_four_split_comm _ hab hac had hbc hbd hcd, hrest_sq]
      simp only [τ, v, x, h1, h2, h3, h4, lt_trans (lt_trans huw hwv) hvx, hwv,
        not_lt.mpr hwv.le, not_lt.mpr (lt_trans (lt_trans huw hwv) hvx).le, ↓reduceIte, add_zero]
    have hspan_eq : matchingSpanSum τ = matchingSpanSum σ := by
      rw [hspan_τ, hspan_σ]
      have : u.val < w.val := huw
      have : w.val < v.val := hwv
      have : v.val < x.val := hvx
      omega
    have hsq_gt : matchingSqSpanSum σ < matchingSqSpanSum τ := by
      rw [hsq_σ, hsq_τ]
      have h1' : u.val < w.val := huw
      have h2' : w.val < v.val := hwv
      have h3' : v.val < x.val := hvx
      have hdiff : (v.val - u.val) ^ 2 + (x.val - w.val) ^ 2 <
          (x.val - u.val) ^ 2 + (v.val - w.val) ^ 2 := by
        zify [show u.val ≤ v.val by omega, show w.val ≤ x.val by omega,
          show u.val ≤ x.val by omega, show w.val ≤ v.val by omega]
        nlinarith
      omega
    have hsq_le := matchingSqSpanSum_le τ
    simp only [uncrossPotential, hspan_eq]
    omega
  · obtain ⟨h1, h2, h3, h4, h5⟩ := uncrossSwap_apply_diff hM huw hwv hvx hcol
    have hrest_span : ∑ z ∈ (Finset.univ.filter fun z => z ≠ u ∧ z ≠ w ∧ z ≠ v ∧ z ≠ x),
        (if z < τ z then (τ z).val - z.val else 0) =
      ∑ z ∈ (Finset.univ.filter fun z => z ≠ u ∧ z ≠ w ∧ z ≠ v ∧ z ≠ x),
        (if z < σ z then (σ z).val - z.val else 0) := by
      refine Finset.sum_congr rfl fun z hz => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
      rw [h5 z hz.1 hz.2.1 hz.2.2.1 hz.2.2.2]
    have hspan_τ : matchingSpanSum τ = (w.val - u.val) + (x.val - v.val) +
        ∑ z ∈ (Finset.univ.filter fun z => z ≠ u ∧ z ≠ w ∧ z ≠ v ∧ z ≠ x),
          (if z < σ z then (σ z).val - z.val else 0) := by
      rw [matchingSpanSum, sum_four_split_comm _ hab hac had hbc hbd hcd, hrest_span]
      simp only [τ, v, x, h1, h2, h3, h4, huw, hvx, not_lt.mpr huw.le, not_lt.mpr hvx.le,
        ↓reduceIte, add_zero]
    have hspan_lt : matchingSpanSum τ + 1 ≤ matchingSpanSum σ := by
      rw [hspan_τ, hspan_σ]
      have : u.val < w.val := huw
      have : w.val < v.val := hwv
      have : v.val < x.val := hvx
      omega
    have hsq_le := matchingSqSpanSum_le σ
    simp only [uncrossPotential]
    have hmul :
        (N ^ 3 + 1) * matchingSpanSum τ + (N ^ 3 + 1) ≤ (N ^ 3 + 1) * matchingSpanSum σ := by
      calc
        (N ^ 3 + 1) * matchingSpanSum τ + (N ^ 3 + 1)
            = (N ^ 3 + 1) * (matchingSpanSum τ + 1) := by ring
        _ ≤ (N ^ 3 + 1) * matchingSpanSum σ := Nat.mul_le_mul_left _ hspan_lt
    omega

/-- Existence of an initial bichromatic matching for any balanced collinear point set. -/
theorem exists_bichromaticMatching {N : ℕ} (P : CollinearBichromatic N) (hbal : P.IsBalanced) :
    ∃ σ : Equiv.Perm (Fin N), IsBichromaticMatching P σ := by
  let eR : Fin P.redFinset.card ≃ P.redFinset := P.redFinset.equivFin.symm
  let eB : Fin P.redFinset.card ≃ P.blueFinset :=
    (finCongr hbal.card_eq).trans P.blueFinset.equivFin.symm
  let f : P.redFinset ≃ P.blueFinset := eR.symm.trans eB
  let σfun : Fin N → Fin N := fun i =>
    if hR : i ∈ P.redFinset then (f ⟨i, hR⟩).val
    else (f.symm ⟨i, by
      rw [P.mem_blueFinset]
      rw [P.mem_redFinset] at hR
      cases hc : P.color i <;> simp_all⟩).val
  have hinv : Function.Involutive σfun := by
    intro i
    by_cases hR : i ∈ P.redFinset
    · simp only [σfun, hR, ↓reduceDIte]
      have hB : (f ⟨i, hR⟩).val ∉ P.redFinset := fun h =>
        Finset.disjoint_left.mp P.disjoint_redFinset_blueFinset h (f ⟨i, hR⟩).prop
      simp only [hB, ↓reduceDIte]
      have : (⟨(f ⟨i, hR⟩).val, _⟩ : P.blueFinset) = f ⟨i, hR⟩ := Subtype.ext rfl
      rw [this, Equiv.symm_apply_apply]
    · simp only [σfun, hR, ↓reduceDIte]
      set b : P.blueFinset := ⟨i, by
        rw [P.mem_blueFinset]; rw [P.mem_redFinset] at hR
        cases hc : P.color i <;> simp_all⟩
      have hR' : (f.symm b).val ∈ P.redFinset := (f.symm b).prop
      simp only [hR', ↓reduceDIte]
      have : (⟨(f.symm b).val, hR'⟩ : P.redFinset) = f.symm b := Subtype.ext rfl
      rw [this, Equiv.apply_symm_apply]
  refine ⟨hinv.toPerm, hinv, fun i => ?_⟩
  change P.color (σfun i) ≠ P.color i
  by_cases hR : i ∈ P.redFinset
  · simp only [σfun, hR, ↓reduceDIte]
    have hR' := P.mem_redFinset.mp hR
    have hB := P.mem_blueFinset.mp (f ⟨i, hR⟩).prop
    rw [hR', hB]
    decide
  · simp only [σfun, hR, ↓reduceDIte]
    set b : P.blueFinset := ⟨i, by
      rw [P.mem_blueFinset]; rw [P.mem_redFinset] at hR
      cases hc : P.color i <;> simp_all⟩
    have hB := P.mem_blueFinset.mp b.prop
    have hR' := P.mem_redFinset.mp (f.symm b).prop
    rw [hB, hR']
    decide

/-- Find a crossing pair `(u, w)` with `u < w < σ u < σ w`, if any exists. -/
def findCrossingPair {N : ℕ} (σ : Equiv.Perm (Fin N)) : Option (Fin N × Fin N) :=
  (List.finRange N).findSome? fun u =>
    if u < σ u then
      (List.finRange N).findSome? fun w =>
        if u < w ∧ w < σ u ∧ σ u < σ w then some (u, w) else none
    else none

private theorem findCrossingPair_some {N : ℕ} {σ : Equiv.Perm (Fin N)} {u w : Fin N}
    (h : findCrossingPair σ = some (u, w)) :
    u < w ∧ w < σ u ∧ σ u < σ w := by
  simp only [findCrossingPair, List.findSome?_eq_some_iff] at h
  rcases h with ⟨_, u', _, -, hu', -⟩
  split_ifs at hu' with hlt
  · simp only [List.findSome?_eq_some_iff] at hu'
    rcases hu' with ⟨_, w', _, -, hw', -⟩
    split_ifs at hw' with hcond
    · cases hw'
      exact hcond

private theorem findCrossingPair_none {N : ℕ} {P : CollinearBichromatic N}
    {σ : Equiv.Perm (Fin N)} (hM : IsBichromaticMatching P σ)
    (h : findCrossingPair σ = none) : IsHierarchicalMatching σ := by
  rw [isHierarchicalMatching_iff_isNoncrossingMatching hM,
    Equiv.Perm.isNoncrossingMatching_iff]
  intro a b hab hb hgt
  have hlt_a : a < σ a := lt_trans hab hb
  simp only [findCrossingPair, List.findSome?_eq_none_iff] at h
  have ha := h a (List.mem_finRange a)
  simp only [hlt_a, ↓reduceIte, List.findSome?_eq_none_iff] at ha
  have hb' := ha b (List.mem_finRange b)
  simp only [hab, hb, hgt, and_self, ↓reduceIte] at hb'
  cases hb'

/-- Iterative uncrossing loop (`main.tex:167`) instrumented in `TimeM ℕ`. -/
def uncrossLoopM {N : ℕ} (P : CollinearBichromatic N) :
    ℕ → Equiv.Perm (Fin N) → TimeM ℕ (Equiv.Perm (Fin N))
  | 0, σ => pure σ
  | fuel + 1, σ =>
    match findCrossingPair σ with
    | none => TimeM.tick (N * N + 1) *> pure σ
    | some (u, w) =>
      TimeM.tick (N * N + 1) *> uncrossLoopM P fuel (uncrossSwap P σ u w)

/-- Full specification of `uncrossLoopM`: returns a hierarchical bichromatic matching of
Euclidean weight at most the starting matching in polynomial time (`TimeM ℕ`). -/
theorem uncrossLoopM_spec {N : ℕ} (P : CollinearBichromatic N) :
    ∀ (fuel : ℕ) (σ : Equiv.Perm (Fin N)),
      IsBichromaticMatching P σ →
      uncrossPotential σ ≤ fuel →
      IsBichromaticMatching P (uncrossLoopM P fuel σ).ret ∧
      IsHierarchicalMatching (uncrossLoopM P fuel σ).ret ∧
      matchingWeight P (uncrossLoopM P fuel σ).ret ≤ matchingWeight P σ ∧
      (uncrossLoopM P fuel σ).time ≤ (fuel + 1) * (N * N + 1)
  | 0, σ, hM, hpot => by
    have hnone : findCrossingPair σ = none := by
      cases hf : findCrossingPair σ with
      | none => rfl
      | some uw =>
        rcases uw with ⟨u, w⟩
        have ⟨h1, h2, h3⟩ := findCrossingPair_some hf
        have hlt := uncrossPotential_uncrossSwap_lt hM h1 h2 h3
        omega
    refine ⟨hM, findCrossingPair_none hM hnone, le_rfl, by simp [uncrossLoopM]⟩
  | fuel + 1, σ, hM, hpot => by
    simp only [uncrossLoopM]
    cases hf : findCrossingPair σ with
    | none =>
      refine ⟨by simpa [TimeM.ret_seqRight, TimeM.ret_pure] using hM,
        by simpa [TimeM.ret_seqRight, TimeM.ret_pure] using findCrossingPair_none hM hf,
        by simp [TimeM.ret_seqRight, TimeM.ret_pure], ?_⟩
      simp only [TimeM.time_seqRight, TimeM.time_tick, TimeM.time_pure, add_zero]
      nlinarith
    | some uw =>
      rcases uw with ⟨u, w⟩
      have ⟨h1, h2, h3⟩ := findCrossingPair_some hf
      have hM' := uncrossSwap_isBichromaticMatching hM h1 h2 h3
      have hw' := matchingWeight_uncrossSwap_le hM h1 h2 h3
      have hlt := uncrossPotential_uncrossSwap_lt hM h1 h2 h3
      obtain ⟨h1', h2', h3', h4'⟩ := uncrossLoopM_spec P fuel (uncrossSwap P σ u w) hM' (by omega)
      refine ⟨by simpa [TimeM.ret_seqRight] using h1',
        by simpa [TimeM.ret_seqRight] using h2',
        by simpa [TimeM.ret_seqRight] using h3'.trans hw', ?_⟩
      simp only [TimeM.time_seqRight, TimeM.time_tick]
      nlinarith

/-- Any bichromatic matching can be uncrossed into a hierarchical bichromatic matching of no
greater Euclidean weight (`main.tex:167`, `main.tex:511`). -/
theorem exists_hierarchical_matching_weight_le {N : ℕ} {P : CollinearBichromatic N}
    {σ : Equiv.Perm (Fin N)} (hM : IsBichromaticMatching P σ) :
    ∃ τ : Equiv.Perm (Fin N), IsBichromaticMatching P τ ∧ IsHierarchicalMatching τ ∧
      matchingWeight P τ ≤ matchingWeight P σ := by
  let fuel := uncrossPotential σ
  obtain ⟨h1, h2, h3, _⟩ := uncrossLoopM_spec P fuel σ hM le_rfl
  exact ⟨(uncrossLoopM P fuel σ).ret, h1, h2, h3⟩

/-- Any balanced collinear point set admits a hierarchical bichromatic matching
(`main.tex:167`). -/
theorem exists_hierarchical_bichromaticMatching {N : ℕ} (P : CollinearBichromatic N)
    (hbal : P.IsBalanced) :
    ∃ σ : Equiv.Perm (Fin N), IsBichromaticMatching P σ ∧ IsHierarchicalMatching σ := by
  obtain ⟨σ₀, hM₀⟩ := exists_bichromaticMatching P hbal
  obtain ⟨τ, h1, h2, _⟩ := exists_hierarchical_matching_weight_le hM₀
  exact ⟨τ, h1, h2⟩

end

end Papers.arxiv_1911_08924
