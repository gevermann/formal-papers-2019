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
public import CslibFrontier.Algorithms.Lean.TSP.Walk
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Papers.arxiv_1911_08924.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 5: Chunked Circle Configuration and Linear-Time Even/Odd Tours

This module formalizes the input configuration, Hamiltonian-cycle bridge, and linear-time tour
constructions of Section 5 (`main.tex:545-629`), feeding the lower bound and main theorem in
`CircleTSP.lean`:

- **Problem Definition (`main.tex:550-564`)**: `ChunkedCircle` (`2 * n` equidistant points on the
  unit circle in `EuclideanSpace ℝ (Fin 2)` in `L = 2 * n / k` alternating monochromatic chunks),
  `circleArcDist`, `IsBichromaticCircleTour` (bridged 1:1 to
  `SimpleGraph.Walk.IsHamiltonianCycle`), and `IsMinBichromaticCircleTour`.
- **Even `k` Tour & Lemma `lem:tspcost` / `lem:eventsplen` (`main.tex:566-597`)**:
  `evenCircleTour_valid_and_cost` achieves exact length `n * (k + 2) + 2 * n / k` in `2 * n` ticks.
- **Odd `k` Tour & Lemma `lem:oddtsplen` (`main.tex:599-628`)**:
  `oddCircleTour_valid_and_cost` achieves exact length `n * (k + 2) + n / k` in `2 * n` ticks.
-/

namespace Papers.arxiv_1911_08924

open Cslib.Algorithms.Lean
open Cslib.Algorithms.Lean.TSP

public section

/-! ### Chunked Equidistant Circle Configuration & Hamiltonian-Cycle Bridge -/

/-- **Section 5 Definition (`main.tex:550-564`)**: `2 * n` equidistant bichromatic points on a
circle divided into `L = 2 * n / k` alternating monochromatic chunks of size `k` (`k ∣ n`,
`1 ≤ k`, `2 ≤ n`). -/
@[ext] structure ChunkedCircle where
  /-- Number of red points (and number of blue points). -/
  n : ℕ
  /-- Size of each monochromatic chunk. -/
  k : ℕ
  /-- Chunks are nonempty (`1 ≤ k`). -/
  hk_pos : 1 ≤ k
  /-- Each color is partitioned evenly into chunks (`k ∣ n`). -/
  hk_dvd : k ∣ n
  /-- At least two points of each color (`2 ≤ n`, so `2 * n ≥ 4` admits simple cycles). -/
  hn_ge : 2 ≤ n

namespace ChunkedCircle

/-- Total number of monochromatic chunks `L = 2 * n / k`. -/
def numChunks (C : ChunkedCircle) : ℕ := 2 * C.n / C.k

theorem numChunks_mul_k (C : ChunkedCircle) : C.numChunks * C.k = 2 * C.n := by
  obtain ⟨q, hq⟩ := C.hk_dvd
  have hpos : 0 < C.k := C.hk_pos
  simp only [numChunks]
  have hmul : 2 * C.n = (2 * q) * C.k := by rw [hq]; ring
  rw [hmul, Nat.mul_div_cancel _ hpos]

theorem numChunks_eq_two_mul (C : ChunkedCircle) : C.numChunks = 2 * (C.n / C.k) := by
  obtain ⟨q, hq⟩ := C.hk_dvd
  have hpos : 0 < C.k := C.hk_pos
  simp only [numChunks]
  have h1 : 2 * C.n = (2 * q) * C.k := by rw [hq]; ring
  have h2 : C.n = q * C.k := by rw [hq]; ring
  rw [h1, h2, Nat.mul_div_cancel _ hpos, Nat.mul_div_cancel _ hpos]

theorem numChunks_even (C : ChunkedCircle) : Even C.numChunks :=
  ⟨C.n / C.k, by rw [C.numChunks_eq_two_mul]; ring⟩

theorem two_le_numChunks (C : ChunkedCircle) : 2 ≤ C.numChunks := by
  have hq : 1 ≤ C.n / C.k := by
    obtain ⟨q, hq⟩ := C.hk_dvd
    have hpos : 0 < C.k := C.hk_pos
    have hq_pos : 1 ≤ q := by
      by_contra h0
      have : q = 0 := by omega
      rw [this, mul_zero] at hq
      have := C.hn_ge; omega
    have h2 : C.n = q * C.k := by rw [hq]; ring
    rw [h2, Nat.mul_div_cancel _ hpos]
    exact hq_pos
  rw [C.numChunks_eq_two_mul]; omega

theorem k_le_n (C : ChunkedCircle) : C.k ≤ C.n :=
  Nat.le_of_dvd (by have := C.hn_ge; omega) C.hk_dvd

theorem four_le_two_mul_n (C : ChunkedCircle) : 4 ≤ 2 * C.n := by
  have := C.hn_ge; omega

/-- Color of the `i`-th point in clockwise order around the circle (`main.tex:551, 562`):
alternating monochromatic chunks of size `k`. -/
def color (C : ChunkedCircle) (i : Fin (2 * C.n)) : PointColor :=
  if (i.val / C.k) % 2 = 0 then .red else .blue

theorem color_eq_iff (C : ChunkedCircle) (i j : Fin (2 * C.n)) :
    C.color i = C.color j ↔ (i.val / C.k) % 2 = (j.val / C.k) % 2 := by
  simp only [color]
  split_ifs <;> simp <;> omega

/-- Explicit planar embedding of the `2 * n` equidistant points on the unit circle in
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def point (C : ChunkedCircle) (i : Fin (2 * C.n)) : EuclideanSpace ℝ (Fin 2) :=
  let θ : ℝ := (i.val : ℝ) * (2 * Real.pi / (2 * C.n : ℝ))
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![Real.cos θ, Real.sin θ]

theorem norm_point (C : ChunkedCircle) (i : Fin (2 * C.n)) : ‖C.point i‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [point, WithLp.equiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Real.norm_eq_abs, sq_abs, Real.cos_sq_add_sin_sq, Real.sqrt_one]

/-- Complete bipartite graph on `Fin (2 * C.n)` connecting opposite-colored circle points. -/
def bipartiteGraph (C : ChunkedCircle) : SimpleGraph (Fin (2 * C.n)) where
  Adj u v := C.color u ≠ C.color v
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h rfl⟩

theorem bipartiteGraph_adj (C : ChunkedCircle) (u v : Fin (2 * C.n)) :
    C.bipartiteGraph.Adj u v ↔ C.color u ≠ C.color v :=
  Iff.rfl

end ChunkedCircle

/-- Clockwise number of unit gaps from `u` to `v` on the `2 * n`-point circle. -/
def cwDist (n : ℕ) (u v : Fin (2 * n)) : ℕ :=
  (v.val + 2 * n - u.val) % (2 * n)

/-- Shortest cyclic gap distance `min(cw(u, v), cw(v, u))` between `u` and `v`. -/
def cyclicGapDist (n : ℕ) (u v : Fin (2 * n)) : ℕ :=
  min (cwDist n u v) (cwDist n v u)

/-- **Section 5 Edge Length Metric (`main.tex:564`)**: minimum number of circle points on the
clockwise or anticlockwise arc between `u` and `v` (including `u` and `v`), equal to
`cyclicGapDist n u v + 1`. -/
def circleArcDist (n : ℕ) (u v : Fin (2 * n)) : ℕ :=
  cyclicGapDist n u v + 1

theorem circleArcDist_symm (n : ℕ) (u v : Fin (2 * n)) :
    circleArcDist n u v = circleArcDist n v u := by
  simp only [circleArcDist, cyclicGapDist, min_comm]

theorem cwDist_lt (n : ℕ) (hn : 0 < n) (u v : Fin (2 * n)) : cwDist n u v < 2 * n :=
  Nat.mod_lt _ (by omega)

theorem cwDist_add_symm {n : ℕ} {u v : Fin (2 * n)} (hne : u ≠ v) :
    cwDist n u v + cwDist n v u = 2 * n := by
  have hne' : u.val ≠ v.val := fun h => hne (Fin.ext h)
  simp only [cwDist]
  rcases lt_or_gt_of_ne hne' with hlt | hgt
  · have h1 : (v.val + 2 * n - u.val) % (2 * n) = v.val - u.val := by
      have : v.val + 2 * n - u.val = (v.val - u.val) + 2 * n := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have h2 : (u.val + 2 * n - v.val) % (2 * n) = 2 * n - (v.val - u.val) := by
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    rw [h1, h2]; omega
  · have h1 : (v.val + 2 * n - u.val) % (2 * n) = 2 * n - (u.val - v.val) := by
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    have h2 : (u.val + 2 * n - v.val) % (2 * n) = u.val - v.val := by
      have : u.val + 2 * n - v.val = (u.val - v.val) + 2 * n := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1, h2]; omega

theorem cyclicGapDist_eq_of_cw_le {n : ℕ} {u v : Fin (2 * n)} (hne : u ≠ v)
    (hle : cwDist n u v ≤ n) : cyclicGapDist n u v = cwDist n u v := by
  have hsum := cwDist_add_symm hne
  simp only [cyclicGapDist]
  exact min_eq_left (by omega)

theorem cyclicGapDist_eq_of_abs_le {n : ℕ} (hn : 0 < n) (a b : ℕ) (hd : a ≤ b)
    (hle : b - a ≤ n) :
    cyclicGapDist n ⟨a % (2 * n), Nat.mod_lt _ (by omega)⟩
      ⟨b % (2 * n), Nat.mod_lt _ (by omega)⟩ = b - a := by
  let u : Fin (2 * n) := ⟨a % (2 * n), Nat.mod_lt _ (by omega)⟩
  let v : Fin (2 * n) := ⟨b % (2 * n), Nat.mod_lt _ (by omega)⟩
  by_cases heq : b = a
  · subst heq
    simp [cyclicGapDist, cwDist]
  · have hpos : 0 < b - a := by omega
    have hlt2n : b - a < 2 * n := by omega
    have hcw : cwDist n u v = b - a := by
      simp only [cwDist, u, v]
      have hmod : (b % (2 * n) + 2 * n - a % (2 * n)) % (2 * n) = (b - a) % (2 * n) := by
        have hba : b = a + (b - a) := by omega
        have h1 : (a % (2 * n) + (b - a)) % (2 * n) = b % (2 * n) := by
          rw [Nat.mod_add_mod, ← hba]
        have hlt_a := Nat.mod_lt a (show 0 < 2 * n by omega)
        have hlt_b := Nat.mod_lt b (show 0 < 2 * n by omega)
        by_cases hsum : a % (2 * n) + (b - a) < 2 * n
        · rw [Nat.mod_eq_of_lt hsum] at h1
          have : b % (2 * n) + 2 * n - a % (2 * n) = (b - a) + 2 * n := by omega
          rw [this, Nat.add_mod_right]
        · have h2 : (a % (2 * n) + (b - a)) % (2 * n) = a % (2 * n) + (b - a) - 2 * n := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [h2] at h1
          have : b % (2 * n) + 2 * n - a % (2 * n) = b - a := by omega
          rw [this]
      rw [hmod, Nat.mod_eq_of_lt hlt2n]
    have hne : u ≠ v := by
      intro h; rw [h] at hcw
      have : cwDist n v v = 0 := by simp [cwDist]
      omega
    exact (cyclicGapDist_eq_of_cw_le hne (by omega)).trans hcw

/-- A valid bichromatic traveling salesman tour on `C` (`main.tex:552`), represented as a cyclic
permutation list of all `2 * C.n` vertices with alternating colors on every cyclic step. -/
def IsBichromaticCircleTour (C : ChunkedCircle) (tour : List (Fin (2 * C.n))) : Prop :=
  ∃ hlen : tour.length = 2 * C.n,
    tour.Nodup ∧
    (∀ v : Fin (2 * C.n), v ∈ tour) ∧
    ∀ (t : ℕ) (ht : t < 2 * C.n),
      C.color (tour[t]'(hlen.symm ▸ ht)) ≠
        C.color (tour[(t + 1) % (2 * C.n)]'(hlen.symm ▸ Nat.mod_lt _ (by have := C.hn_ge; omega)))

theorem isBichromaticCircleTour_iff (C : ChunkedCircle) (tour : List (Fin (2 * C.n))) :
    IsBichromaticCircleTour C tour ↔
      ∃ hlen : tour.length = 2 * C.n,
        tour.Nodup ∧ (∀ v : Fin (2 * C.n), v ∈ tour) ∧
        ∀ (t : ℕ) (ht : t < 2 * C.n),
          C.color (tour[t]'(hlen.symm ▸ ht)) ≠
            C.color (tour[(t + 1) % (2 * C.n)]'
              (hlen.symm ▸ Nat.mod_lt _ (by have := C.hn_ge; omega))) := by
  rfl

theorem IsBichromaticCircleTour.length_eq {C : ChunkedCircle} {tour : List (Fin (2 * C.n))}
    (h : IsBichromaticCircleTour C tour) : tour.length = 2 * C.n := h.1

theorem IsBichromaticCircleTour.nodup {C : ChunkedCircle} {tour : List (Fin (2 * C.n))}
    (h : IsBichromaticCircleTour C tour) : tour.Nodup := h.2.1

theorem IsBichromaticCircleTour.mem {C : ChunkedCircle} {tour : List (Fin (2 * C.n))}
    (h : IsBichromaticCircleTour C tour) (v : Fin (2 * C.n)) : v ∈ tour := h.2.2.1 v

theorem IsBichromaticCircleTour.step_color_ne {C : ChunkedCircle} {tour : List (Fin (2 * C.n))}
    (h : IsBichromaticCircleTour C tour) (t : ℕ) (ht : t < 2 * C.n) :
    C.color (tour[t]'(h.length_eq.symm ▸ ht)) ≠
      C.color (tour[(t + 1) % (2 * C.n)]'
        (h.length_eq.symm ▸ Nat.mod_lt _ (by have := C.hn_ge; omega))) := h.2.2.2 t ht

/-- An optimum (minimum-length) bichromatic traveling salesman tour on `C` (`main.tex:552`),
minimizing `Cslib.Algorithms.Lean.TSP.cycleCost (circleArcDist C.n)`. -/
def IsMinBichromaticCircleTour (C : ChunkedCircle) (tour : List (Fin (2 * C.n))) : Prop :=
  IsBichromaticCircleTour C tour ∧
    ∀ tour' : List (Fin (2 * C.n)), IsBichromaticCircleTour C tour' →
      cycleCost (circleArcDist C.n) tour ≤ cycleCost (circleArcDist C.n) tour'

/-- Exact equivalence between `IsBichromaticCircleTour C tour` and Mathlib's
`SimpleGraph.Walk.IsHamiltonianCycle` on `C.bipartiteGraph`. -/
theorem isBichromaticCircleTour_iff_hamiltonianCycle (C : ChunkedCircle)
    (tour : List (Fin (2 * C.n))) :
    IsBichromaticCircleTour C tour ↔
      ∃ (v₀ : Fin (2 * C.n)) (p : C.bipartiteGraph.Walk v₀ v₀),
        p.IsHamiltonianCycle ∧ p.support.dropLast = tour := by
  have h2n_pos : 0 < 2 * C.n := by have := C.hn_ge; omega
  constructor
  · rintro ⟨hlen, hnodup, hcov, hstep⟩
    have hne : tour ≠ [] := by intro h; rw [h] at hlen; simp at hlen; omega
    cases htour : tour with
    | nil => exact absurd htour hne
    | cons v₀ rest =>
      have hlen' : rest.length + 1 = 2 * C.n := by simpa [htour] using hlen
      let full : List (Fin (2 * C.n)) := v₀ :: (rest ++ [v₀])
      have hfull_len : full.length = 2 * C.n + 1 := by simp [full]; omega
      have hfull_ne : full ≠ [] := List.cons_ne_nil _ _
      have hfull_head : full.head hfull_ne = v₀ := rfl
      have hfull_last : full.getLast hfull_ne = v₀ := by simp [full]
      have hchain : full.IsChain C.bipartiteGraph.Adj := by
        rw [List.isChain_iff_getElem]
        intro t ht
        have ht' : t < 2 * C.n := by omega
        have hstep_t := hstep t ht'
        have hget1 : full[t]'(by omega) = tour[t]'(hlen.symm ▸ ht') := by
          simp only [full, htour]
          cases t with
          | zero => rfl
          | succ t' =>
            simp only [List.getElem_cons_succ]
            exact List.getElem_append_left (by omega)
        have hget2 : full[t + 1]'ht =
            tour[(t + 1) % (2 * C.n)]'(hlen.symm ▸ Nat.mod_lt _ h2n_pos) := by
          simp only [full, htour]
          by_cases heq : t + 1 = 2 * C.n
          · have hmod : (t + 1) % (2 * C.n) = 0 := by rw [heq, Nat.mod_self]
            have hidx : t = rest.length := by omega
            simp only [List.getElem_cons_succ, hmod, List.getElem_cons_zero]
            rw [List.getElem_append_right (by omega)]
            simp [hidx]
          · have hmod : (t + 1) % (2 * C.n) = t + 1 := Nat.mod_eq_of_lt (by omega)
            simp only [List.getElem_cons_succ, hmod]
            exact List.getElem_append_left (by omega)
        rw [hget1, hget2]
        exact hstep_t
      let p : C.bipartiteGraph.Walk v₀ v₀ :=
        (walkOfChain full hfull_ne hchain).copy hfull_head hfull_last
      have hp_supp : p.support = full := by
        simp [p, walkOfChain_support]
      have hp_not_nil : ¬ p.Nil := by
        intro hnil
        have hlen_p := SimpleGraph.Walk.length_eq_zero_iff.mpr hnil
        have hsupp_len := congrArg List.length hp_supp
        rw [SimpleGraph.Walk.length_support, hlen_p] at hsupp_len
        simp only [full, List.length_cons, List.length_append] at hsupp_len
        omega
      have hp_tail_supp : p.tail.support = rest ++ [v₀] := by
        rw [SimpleGraph.Walk.support_tail_of_not_nil p hp_not_nil, hp_supp]
        rfl
      have hperm : (rest ++ [v₀]).Perm tour := by
        rw [htour]
        exact List.perm_append_singleton v₀ rest
      have htail_ham : p.tail.IsHamiltonian := by
        rw [SimpleGraph.Walk.isHamiltonian_iff_isPath_and_forall_mem_support,
          SimpleGraph.Walk.isPath_def, hp_tail_supp]
        exact ⟨hperm.nodup_iff.mpr hnodup, fun v => hperm.mem_iff.mpr (hcov v)⟩
      have hcard3 : 3 ≤ Nat.card (Fin (2 * C.n)) := by
        rw [Nat.card_eq_fintype_card, Fintype.card_fin]; have := C.hn_ge; omega
      have hp_hc : p.IsHamiltonianCycle :=
        SimpleGraph.Walk.isHamiltonianCycle_iff_isHamiltonian_tail_and_le_card.mpr
          ⟨htail_ham, hcard3⟩
      refine ⟨v₀, p, hp_hc, ?_⟩
      rw [hp_supp]
      simp [full, List.dropLast_cons_of_ne_nil]
  · rintro ⟨v₀, p, hp_hc, hdrop⟩
    have hp_len : p.length = 2 * C.n := by
      have := hp_hc.length_eq
      rwa [Fintype.card_fin] at this
    have hsupp_len : p.support.length = 2 * C.n + 1 := by
      rw [SimpleGraph.Walk.length_support, hp_len]
    have hdl_ham : p.dropLast.IsHamiltonian := hp_hc.isHamiltonian_dropLast
    have hdl_supp : p.dropLast.support = tour := by
      rw [← hdrop, SimpleGraph.Walk.support_dropLast hp_hc.not_nil]
    have hlen : tour.length = 2 * C.n := by
      rw [← hdrop, List.length_dropLast, hsupp_len]; omega
    have hnodup : tour.Nodup := by
      rw [← hdl_supp]; exact hdl_ham.isPath.support_nodup
    have hcov : ∀ v : Fin (2 * C.n), v ∈ tour := fun v => by
      rw [← hdl_supp]; exact hdl_ham.mem_support v
    refine ⟨hlen, hnodup, hcov, fun t ht => ?_⟩
    have hchain : p.support.IsChain C.bipartiteGraph.Adj := p.isChain_adj_support
    have hch_t := (List.isChain_iff_getElem.mp hchain) t (by omega)
    have hget1 : p.support[t]'(by omega) = tour[t]'(hlen.symm ▸ ht) := by
      have h1 : tour = p.support.dropLast := hdrop.symm
      simp only [h1, List.getElem_dropLast]
    have hget2 : p.support[t + 1]'(by omega) =
        tour[(t + 1) % (2 * C.n)]'(hlen.symm ▸ Nat.mod_lt _ h2n_pos) := by
      by_cases heq : t + 1 = 2 * C.n
      · have hmod : (t + 1) % (2 * C.n) = 0 := by rw [heq, Nat.mod_self]
        have hlast_eq : p.support[t + 1]'(by omega) = p.support.getLast (p.support_ne_nil) := by
          rw [List.getLast_eq_getElem]
          congr 1; omega
        have hhead_eq : tour[0]'(by omega) = p.support.head (p.support_ne_nil) := by
          rw [List.head_eq_getElem_zero]
          have h1 : tour = p.support.dropLast := hdrop.symm
          simp only [h1, List.getElem_dropLast]
        simp only [hmod]
        rw [hlast_eq, hhead_eq, SimpleGraph.Walk.getLast_support,
          SimpleGraph.Walk.head_support]
      · have hmod : (t + 1) % (2 * C.n) = t + 1 := Nat.mod_eq_of_lt (by omega)
        have h1 : tour = p.support.dropLast := hdrop.symm
        simp only [hmod, h1, List.getElem_dropLast]
    rw [hget1, hget2] at hch_t
    exact hch_t

/-- Exact index-sum formula for `Cslib.Algorithms.Lean.TSP.cycleCost` on any list of length `M`. -/
theorem cycleCost_eq_sum_fin {α : Type*} {M : ℕ} (hM : 0 < M) (δ : α → α → ℕ)
    (tour : List α) (hlen : tour.length = M) :
    cycleCost δ tour =
      ∑ t : Fin M,
        δ (tour[t.val]'(hlen.symm ▸ t.isLt))
          (tour[(t.val + 1) % M]'(hlen.symm ▸ Nat.mod_lt _ hM)) := by
  unfold cycleCost
  have hrot_len : (tour.rotate 1).length = M := by rw [List.length_rotate, hlen]
  have hzip_len : (List.zipWith δ tour (tour.rotate 1)).length = M := by
    rw [List.length_zipWith, hlen, hrot_len, min_self]
  rw [← Fin.sum_univ_getElem (List.zipWith δ tour (tour.rotate 1))]
  have heq_fin : ∑ i : Fin (List.zipWith δ tour (tour.rotate 1)).length,
      (List.zipWith δ tour (tour.rotate 1))[i.val] =
      ∑ t : Fin M, (List.zipWith δ tour (tour.rotate 1))[t.val]'(by omega) := by
    refine Finset.sum_bij (fun i _ => ⟨i.val, by omega⟩) (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ h => Fin.ext (congrArg (Fin.val : Fin M → ℕ) h))
      (fun t _ => ⟨⟨t.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun _ _ => rfl)
  rw [heq_fin]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [List.getElem_zipWith]
  congr 1
  rw [List.getElem_rotate]
  congr 1
  simp [hlen]

/-! ### Closed-Form Linear-Time Group Path & Even / Odd Tours -/

/-- Closed-form `t`-th vertex (`0 ≤ t < 2 * p`) of the optimal bichromatic path across a `2 * p`
group (`main.tex:571, 603`), starting at `0` and ending at `2 * p - 1`. -/
def groupVertex (p t : ℕ) : ℕ :=
  if t < p then
    if t % 2 = 0 then t else 2 * p - 1 - t
  else
    if (2 * p - 1 - t) % 2 = 0 then t else 2 * p - 1 - t

private theorem groupVertex_zero {p : ℕ} (hp : 1 ≤ p) : groupVertex p 0 = 0 := by
  have hpos : 0 < p := hp
  simp [groupVertex, hpos]

private theorem groupVertex_last {p : ℕ} (hp : 1 ≤ p) : groupVertex p (2 * p - 1) = 2 * p - 1 := by
  have hnot : ¬ (2 * p - 1 < p) := by omega
  simp [groupVertex, hnot]

private theorem groupVertex_lt {p t : ℕ} (ht : t < 2 * p) : groupVertex p t < 2 * p := by
  unfold groupVertex
  split_ifs <;> omega

private theorem groupVertex_inj {p t₁ t₂ : ℕ} (h1 : t₁ < 2 * p) (h2 : t₂ < 2 * p)
    (heq : groupVertex p t₁ = groupVertex p t₂) : t₁ = t₂ := by
  unfold groupVertex at heq
  split_ifs at heq <;> omega

private theorem groupVertex_side_iff {p t : ℕ} (ht : t < 2 * p) :
    groupVertex p t < p ↔ (t < p ∧ t % 2 = 0) ∨ (p ≤ t ∧ (2 * p - 1 - t) % 2 = 1) := by
  unfold groupVertex
  split_ifs <;> omega

private theorem groupVertex_step_side_ne {p t : ℕ} (ht : t + 1 < 2 * p) :
    (groupVertex p t < p) ≠ (groupVertex p (t + 1) < p) := by
  intro heq
  have hiff : groupVertex p t < p ↔ groupVertex p (t + 1) < p := eq_iff_iff.mp heq
  rw [groupVertex_side_iff (by omega), groupVertex_side_iff ht] at hiff
  by_cases h1 : t + 1 < p
  · by_cases hp : t % 2 = 0
    · have := hiff.mp (Or.inl ⟨by omega, hp⟩); omega
    · have := hiff.mpr (Or.inl ⟨h1, by omega⟩); omega
  · by_cases h2 : t < p
    · by_cases hp : t % 2 = 0
      · have := hiff.mp (Or.inl ⟨h2, hp⟩); omega
      · have := hiff.mpr (Or.inr ⟨by omega, by omega⟩); omega
    · by_cases hp : (2 * p - 1 - t) % 2 = 1
      · have := hiff.mp (Or.inr ⟨by omega, hp⟩); omega
      · have := hiff.mpr (Or.inr ⟨by omega, by omega⟩); omega

private theorem groupVertex_step_diff {p t : ℕ} (ht : t + 1 < 2 * p) :
    let u := groupVertex p t
    let v := groupVertex p (t + 1)
    max u v - min u v =
      if t + 1 < p then 2 * (p - 1 - t)
      else if t + 1 = p then 1
      else 2 * (t + 1 - p) := by
  dsimp only
  unfold groupVertex
  split_ifs <;> omega

private theorem groupVertex_step_diff_lt {p t : ℕ} (ht : t + 1 < 2 * p) :
    max (groupVertex p t) (groupVertex p (t + 1)) -
      min (groupVertex p t) (groupVertex p (t + 1)) < 2 * p := by
  rw [groupVertex_step_diff ht]
  split_ifs <;> omega

private theorem sum_groupVertex_steps (p : ℕ) (hp : 1 ≤ p) :
    ∑ t : Fin (2 * p - 1),
      (max (groupVertex p t.val) (groupVertex p (t.val + 1)) -
        min (groupVertex p t.val) (groupVertex p (t.val + 1)) + 1) = 2 * p ^ 2 := by
  have h1 : ∀ t : Fin (2 * p - 1),
      max (groupVertex p t.val) (groupVertex p (t.val + 1)) -
        min (groupVertex p t.val) (groupVertex p (t.val + 1)) + 1 =
      (if t.val + 1 < p then 2 * (p - 1 - t.val) + 1
       else if t.val + 1 = p then 2
       else 2 * (t.val + 1 - p) + 1) := by
    intro t
    have hd := groupVertex_step_diff (p := p) (t := t.val) (by omega)
    dsimp only at hd
    rw [hd]
    split_ifs <;> omega
  simp_rw [h1]
  rw [Fin.sum_univ_eq_sum_range (fun t =>
    if t + 1 < p then 2 * (p - 1 - t) + 1
    else if t + 1 = p then 2
    else 2 * (t + 1 - p) + 1)]
  have haux : ∀ m : ℕ, 1 ≤ m →
      ∑ t ∈ Finset.range (2 * m - 1),
        (if t + 1 < m then 2 * (m - 1 - t) + 1
         else if t + 1 = m then 2
         else 2 * (t + 1 - m) + 1) = 2 * m ^ 2 := by
    intro m hm
    -- Split `range (2 * m - 1)` into `[0, m - 1)`, `{m - 1}`, and `[m, 2 * m - 1)`.
    have hsplit1 : Finset.range (2 * m - 1) =
        Finset.range (m - 1) ∪ {m - 1} ∪ Finset.Ico m (2 * m - 1) := by
      ext t
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton, Finset.mem_Ico]
      omega
    have hdisj1 : Disjoint (Finset.range (m - 1)) {m - 1} := by
      simp [Finset.disjoint_singleton_right]
    have hdisj2 : Disjoint (Finset.range (m - 1) ∪ {m - 1}) (Finset.Ico m (2 * m - 1)) := by
      rw [Finset.disjoint_left]
      intro t ht1 ht2
      simp only [Finset.mem_union, Finset.mem_range, Finset.mem_singleton] at ht1
      simp only [Finset.mem_Ico] at ht2
      omega
    rw [hsplit1, Finset.sum_union hdisj2, Finset.sum_union hdisj1, Finset.sum_singleton]
    have hmid : (if m - 1 + 1 < m then 2 * (m - 1 - (m - 1)) + 1
        else if m - 1 + 1 = m then 2 else 2 * (m - 1 + 1 - m) + 1) = 2 := by
      have h2 : m - 1 + 1 = m := by omega
      simp [h2]
    rw [hmid]
    have hleft : ∑ t ∈ Finset.range (m - 1),
        (if t + 1 < m then 2 * (m - 1 - t) + 1
         else if t + 1 = m then 2 else 2 * (t + 1 - m) + 1) =
        ∑ r ∈ Finset.range (m - 1), (2 * r + 3) := by
      refine Finset.sum_bij (fun t _ => m - 2 - t) ?_ ?_ ?_ ?_
      · intro t ht; rw [Finset.mem_range] at ht ⊢; omega
      · intro a ha b hb hab; rw [Finset.mem_range] at ha hb; omega
      · intro r hr; rw [Finset.mem_range] at hr
        exact ⟨m - 2 - r, Finset.mem_range.mpr (by omega), by omega⟩
      · intro t ht; rw [Finset.mem_range] at ht
        have hlt : t + 1 < m := by omega
        simp only [hlt, ↓reduceIte]; omega
    have hright : ∑ t ∈ Finset.Ico m (2 * m - 1),
        (if t + 1 < m then 2 * (m - 1 - t) + 1
         else if t + 1 = m then 2 else 2 * (t + 1 - m) + 1) =
        ∑ r ∈ Finset.range (m - 1), (2 * r + 3) := by
      refine Finset.sum_bij (fun t _ => t - m) ?_ ?_ ?_ ?_
      · intro t ht; rw [Finset.mem_Ico] at ht; rw [Finset.mem_range]; omega
      · intro a ha b hb hab; rw [Finset.mem_Ico] at ha hb; omega
      · intro r hr; rw [Finset.mem_range] at hr
        exact ⟨m + r, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro t ht; rw [Finset.mem_Ico] at ht
        have h1 : ¬ t + 1 < m := by omega
        have h2 : ¬ t + 1 = m := by omega
        simp only [h1, h2, ↓reduceIte]; omega
    have hodd_sum : ∀ s : ℕ, ∑ r ∈ Finset.range s, (2 * r + 3) = s ^ 2 + 2 * s := by
      intro s
      induction s with
      | zero => simp
      | succ s ih => rw [Finset.sum_range_succ, ih]; ring
    rw [hleft, hright, hodd_sum]
    have hm1 : (m - 1) + 1 = m := by omega
    nlinarith
  exact haux p hp

/-- Closed-form vertex of the even-`k` tour (`main.tex:566-574`) at tour position `idx`. -/
def evenTourVert (C : ChunkedCircle) (idx : Fin (2 * C.n)) : Fin (2 * C.n) :=
  let p := C.k / 2
  let g := idx.val / C.k
  let o := idx.val % C.k
  let t := if g % 2 = 0 then o else C.k - 1 - o
  ⟨(g * C.k + p + groupVertex p t) % (2 * C.n), Nat.mod_lt _ (by have := C.hn_ge; omega)⟩

/-- Closed-form vertex of the odd-`k` tour (`main.tex:599-605`) at tour position `idx`. -/
def oddTourVert (C : ChunkedCircle) (idx : Fin (2 * C.n)) : Fin (2 * C.n) :=
  let p := (C.k + 1) / 2
  let g := idx.val / C.k
  let o := idx.val % C.k
  ⟨(g * C.k + (p - 1) + groupVertex p o) % (2 * C.n), Nat.mod_lt _ (by have := C.hn_ge; omega)⟩

/-- Linear-time builder generating `[f 0, ..., f (M - 1)]` in exactly `M` ticks (`TimeM ℕ`). -/
def buildFinListM {α : Type*} {M : ℕ} (f : Fin M → α) :
    (k : ℕ) → k ≤ M → List α → TimeM ℕ (List α)
  | 0, _, acc => pure acc
  | k + 1, hk, acc =>
    TimeM.tick 1 *> buildFinListM f k (Nat.le_of_lt hk) (f ⟨k, hk⟩ :: acc)

private theorem buildFinListM_spec {α : Type*} {M : ℕ} (f : Fin M → α) :
    ∀ (k : ℕ) (hk : k ≤ M) (acc : List α),
      (buildFinListM f k hk acc).ret = (List.finRange k).map (fun i => f ⟨i.val, by omega⟩) ++ acc ∧
      (buildFinListM f k hk acc).time = k := by
  intro k
  induction k with
  | zero => intro hk acc; simp [buildFinListM]
  | succ k ih =>
    intro hk acc
    simp only [buildFinListM, TimeM.ret_seqRight, TimeM.time_seqRight, TimeM.time_tick]
    have hrec := ih (Nat.le_of_lt hk) (f ⟨k, hk⟩ :: acc)
    refine ⟨?_, by omega⟩
    rw [hrec.1]
    have hfr : List.finRange (k + 1) =
        (List.finRange k).map Fin.castSucc ++ [Fin.last k] := List.finRange_succ_last
    rw [hfr, List.map_append, List.map_map, List.map_singleton, List.append_assoc]
    rfl

/-- **Section 5 Even-`k` Linear-Time TS Tour Algorithm** (`main.tex:566-574`) in `TimeM ℕ`,
running in `2 * C.n` ticks. -/
def evenCircleTourM (C : ChunkedCircle) : TimeM ℕ (List (Fin (2 * C.n))) :=
  buildFinListM (evenTourVert C) (2 * C.n) le_rfl []

/-- **Section 5 Odd-`k` Linear-Time TS Tour Algorithm** (`main.tex:599-605`) in `TimeM ℕ`,
running in `2 * C.n` ticks. -/
def oddCircleTourM (C : ChunkedCircle) : TimeM ℕ (List (Fin (2 * C.n))) :=
  buildFinListM (oddTourVert C) (2 * C.n) le_rfl []

/-- **Section 5 Unified Linear-Time TS Tour Algorithm** (`main.tex:566-629`) in `TimeM ℕ`,
running in exactly `2 * C.n` ticks. -/
def circleTourM (C : ChunkedCircle) : TimeM ℕ (List (Fin (2 * C.n))) :=
  if C.k % 2 = 0 then evenCircleTourM C else oddCircleTourM C

private theorem buildFinListM_full_eq {α : Type*} {M : ℕ} (f : Fin M → α) :
    (buildFinListM f M le_rfl []).ret = (List.finRange M).map f ∧
    (buildFinListM f M le_rfl []).time = M := by
  have h := buildFinListM_spec f M le_rfl []
  simpa using h

/-- Helper: color of a shifted point `(g * k + offset) % (2 * n)` when `0 ≤ offset < 2 * k`. -/
private theorem color_shifted_chunk (C : ChunkedCircle) (g offset : ℕ) (hg : g < C.numChunks)
    (hoff : offset < 2 * C.k) :
    C.color ⟨(g * C.k + offset) % (2 * C.n), Nat.mod_lt _ (by have := C.hn_ge; omega)⟩ =
      if (g + offset / C.k) % 2 = 0 then .red else .blue := by
  have hLk : C.numChunks * C.k = 2 * C.n := C.numChunks_mul_k
  have hLeven : C.numChunks % 2 = 0 := Nat.even_iff.mp C.numChunks_even
  have hk_pos : 0 < C.k := C.hk_pos
  simp only [ChunkedCircle.color]
  have hdiv : ((g * C.k + offset) % (2 * C.n)) / C.k % 2 = (g + offset / C.k) % 2 := by
    by_cases hlt : g * C.k + offset < 2 * C.n
    · rw [Nat.mod_eq_of_lt hlt, Nat.add_comm, Nat.add_mul_div_right _ _ hk_pos, Nat.add_comm]
    · have hge : 2 * C.n ≤ g * C.k + offset := by omega
      have hlt2 : g * C.k + offset < 2 * C.n + 2 * C.n := by
        have h2L : 2 ≤ C.numChunks := C.two_le_numChunks
        have h1 : g * C.k + offset < C.numChunks * C.k + 2 * C.k := by nlinarith
        have h2 : 2 * C.k ≤ C.numChunks * C.k := Nat.mul_le_mul_right C.k h2L
        omega
      have hmod : (g * C.k + offset) % (2 * C.n) = g * C.k + offset - 2 * C.n := by
        rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
      rw [hmod]
      have hsub : (g * C.k + offset - 2 * C.n) / C.k + C.numChunks = g + offset / C.k := by
        have hdiv1 : (g * C.k + offset - 2 * C.n + C.numChunks * C.k) / C.k =
            (g * C.k + offset - 2 * C.n) / C.k + C.numChunks :=
          Nat.add_mul_div_right _ _ hk_pos
        have hadd : g * C.k + offset - 2 * C.n + C.numChunks * C.k = offset + g * C.k := by
          omega
        rw [hadd, Nat.add_mul_div_right _ _ hk_pos, Nat.add_comm] at hdiv1
        exact hdiv1.symm
      omega
  rw [hdiv]

private theorem mul_k_add_lt (C : ChunkedCircle) {g o : ℕ} (hg : g < C.numChunks) (ho : o < C.k) :
    g * C.k + o < 2 * C.n := by
  have h1 : (g + 1) * C.k ≤ C.numChunks * C.k := Nat.mul_le_mul_right C.k hg
  rw [C.numChunks_mul_k, Nat.add_mul, one_mul] at h1
  omega

private theorem div_k_lt (C : ChunkedCircle) {t : ℕ} (ht : t < 2 * C.n) :
    t / C.k < C.numChunks := by
  rw [Nat.div_lt_iff_lt_mul C.hk_pos, C.numChunks_mul_k]
  exact ht

private theorem mul_lt_two_mul_n (C : ChunkedCircle) {m : ℕ} (hm : m < C.numChunks) :
    m * C.k < 2 * C.n := by
  rw [← C.numChunks_mul_k]
  exact Nat.mul_lt_mul_of_pos_right hm C.hk_pos

private theorem sum_fin_two_mul_n_eq_chunk_sum (C : ChunkedCircle) (f : Fin (2 * C.n) → ℕ) :
    ∑ t : Fin (2 * C.n), f t =
      ∑ g : Fin C.numChunks, ∑ o : Fin C.k,
        f ⟨g.val * C.k + o.val, mul_k_add_lt C g.isLt o.isLt⟩ := by
  have hk_pos : 0 < C.k := C.hk_pos
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_bij
      (fun go _ => ⟨go.1.val * C.k + go.2.val, mul_k_add_lt C go.1.isLt go.2.isLt⟩)
      (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro a _ b _ h
    have hv : a.1.val * C.k + a.2.val = b.1.val * C.k + b.2.val := congrArg Fin.val h
    have h1 : a.1.val = b.1.val := by
      have hd := congrArg (· / C.k) hv
      rw [Nat.add_comm (a.1.val * C.k), Nat.add_mul_div_right _ _ hk_pos,
        Nat.add_comm (b.1.val * C.k), Nat.add_mul_div_right _ _ hk_pos,
        Nat.div_eq_of_lt a.2.isLt, Nat.div_eq_of_lt b.2.isLt, zero_add, zero_add] at hd
      exact hd
    exact Prod.ext (Fin.ext h1) (Fin.ext (by rw [h1] at hv; omega))
  · intro t _
    refine ⟨(⟨t.val / C.k, div_k_lt C t.isLt⟩,
      ⟨t.val % C.k, Nat.mod_lt t.val hk_pos⟩), Finset.mem_univ _, Fin.ext ?_⟩
    dsimp only; rw [Nat.mul_comm]; exact Nat.div_add_mod t.val C.k

private theorem color_if_ne {a b : ℕ} (h : a % 2 ≠ b % 2) :
    (if a % 2 = 0 then PointColor.red else PointColor.blue) ≠
      (if b % 2 = 0 then PointColor.red else PointColor.blue) := by
  split_ifs <;> simp <;> omega

private theorem ite_lt_ne_mod2 {P Q : Prop} [Decidable P] [Decidable Q] (h : P ≠ Q) (g : ℕ) :
    (g + if P then 0 else 1) % 2 ≠ (g + if Q then 0 else 1) % 2 := by
  by_cases hp : P <;> by_cases hq : Q
  · exact absurd (propext ⟨fun _ => hq, fun _ => hp⟩) h
  · simp only [hp, hq, ↓reduceIte]; omega
  · simp only [hp, hq, ↓reduceIte]; omega
  · exact absurd (propext ⟨fun h' => absurd h' hp, fun h' => absurd h' hq⟩) h

/-- **Even-`k` Correctness & Lemma `lem:tspcost` / `lem:eventsplen` (`main.tex:585-587`)**:
When `k` is even, `evenCircleTourM C` runs in `2 * C.n` ticks and produces a valid bichromatic
Hamiltonian tour of exact arc-count length `C.n * (C.k + 2) + 2 * C.n / C.k`
(`(C.n : ℝ) * (C.k + 2 + 2 / C.k)`). -/
theorem evenCircleTour_valid_and_cost (C : ChunkedCircle) (heven : Even C.k) :
    IsBichromaticCircleTour C (evenCircleTourM C).ret ∧
    cycleCost (circleArcDist C.n) (evenCircleTourM C).ret =
      C.n * (C.k + 2) + 2 * C.n / C.k ∧
    ((cycleCost (circleArcDist C.n) (evenCircleTourM C).ret : ℝ) =
      (C.n : ℝ) * ((C.k : ℝ) + 2 + 2 / (C.k : ℝ))) ∧
    (evenCircleTourM C).time = 2 * C.n := by
  have h2n_pos : 0 < 2 * C.n := by have := C.hn_ge; omega
  have hk_pos : 0 < C.k := C.hk_pos
  have hLk : C.numChunks * C.k = 2 * C.n := C.numChunks_mul_k
  have hLeven : C.numChunks % 2 = 0 := Nat.even_iff.mp C.numChunks_even
  let p := C.k / 2
  have h2p : 2 * p = C.k := by obtain ⟨m, hm⟩ := heven; dsimp [p]; omega
  have hp_pos : 1 ≤ p := by omega
  have hbuild := buildFinListM_full_eq (evenTourVert C)
  have hret : (evenCircleTourM C).ret = (List.finRange (2 * C.n)).map (evenTourVert C) := hbuild.1
  have htime : (evenCircleTourM C).time = 2 * C.n := hbuild.2
  -- Step 1: `evenTourVert C` is injective (hence bijective on `Fin (2 * C.n)`).
  have hinj : Function.Injective (evenTourVert C) := by
    intro i₁ i₂ heq
    have hval := congrArg Fin.val heq
    simp only [evenTourVert] at hval
    let g₁ := i₁.val / C.k; let o₁ := i₁.val % C.k
    let g₂ := i₂.val / C.k; let o₂ := i₂.val % C.k
    let t₁ := if g₁ % 2 = 0 then o₁ else C.k - 1 - o₁
    let t₂ := if g₂ % 2 = 0 then o₂ else C.k - 1 - o₂
    have ht1 : t₁ < 2 * p := by
      dsimp [t₁, o₁]; split_ifs <;> have := Nat.mod_lt i₁.val hk_pos <;> omega
    have ht2 : t₂ < 2 * p := by
      dsimp [t₂, o₂]; split_ifs <;> have := Nat.mod_lt i₂.val hk_pos <;> omega
    have hv1 : groupVertex p t₁ < C.k := h2p ▸ groupVertex_lt ht1
    have hv2 : groupVertex p t₂ < C.k := h2p ▸ groupVertex_lt ht2
    have hg1 : g₁ < C.numChunks := by
      have : g₁ * C.k ≤ i₁.val := Nat.div_mul_le_self _ _
      nlinarith [i₁.isLt]
    have hg2 : g₂ < C.numChunks := by
      have : g₂ * C.k ≤ i₂.val := Nat.div_mul_le_self _ _
      nlinarith [i₂.isLt]
    have hbase1 : g₁ * C.k + groupVertex p t₁ < 2 * C.n := by nlinarith
    have hbase2 : g₂ * C.k + groupVertex p t₂ < 2 * C.n := by nlinarith
    have hmod_cancel : ∀ a b : ℕ, a < 2 * C.n → b < 2 * C.n →
        (a + p) % (2 * C.n) = (b + p) % (2 * C.n) → a = b := by
      intro a b ha hb hmod
      have hp_lt : p < 2 * C.n := by have := C.k_le_n; omega
      by_cases h1 : a + p < 2 * C.n <;> by_cases h2 : b + p < 2 * C.n
      · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod; omega
      · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
        omega
      · rw [Nat.mod_eq_of_lt h2, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
        omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
        omega
    have hbase_eq : g₁ * C.k + groupVertex p t₁ = g₂ * C.k + groupVertex p t₂ := by
      apply hmod_cancel _ _ hbase1 hbase2
      have hcomm1 : g₁ * C.k + groupVertex p t₁ + p = g₁ * C.k + p + groupVertex p t₁ := by omega
      have hcomm2 : g₂ * C.k + groupVertex p t₂ + p = g₂ * C.k + p + groupVertex p t₂ := by omega
      rw [hcomm1, hcomm2]; exact hval
    have hg_eq : g₁ = g₂ := by
      have h1 := congrArg (· / C.k) hbase_eq
      rw [Nat.add_comm (g₁ * C.k), Nat.add_mul_div_right _ _ hk_pos,
        Nat.add_comm (g₂ * C.k), Nat.add_mul_div_right _ _ hk_pos,
        Nat.div_eq_of_lt hv1, Nat.div_eq_of_lt hv2, zero_add, zero_add] at h1
      exact h1
    have hv_eq : groupVertex p t₁ = groupVertex p t₂ := by rw [hg_eq] at hbase_eq; omega
    have ht_eq : t₁ = t₂ := groupVertex_inj ht1 ht2 hv_eq
    have ho_eq : o₁ = o₂ := by
      dsimp only [t₁, t₂] at ht_eq
      rw [hg_eq] at ht_eq
      split_ifs at ht_eq
      · exact ht_eq
      · have := Nat.mod_lt i₁.val hk_pos; have := Nat.mod_lt i₂.val hk_pos; omega
    exact Fin.ext (by
      have h1 := Nat.div_add_mod i₁.val C.k
      have h2 := Nat.div_add_mod i₂.val C.k
      dsimp only [g₁, o₁, g₂, o₂] at hg_eq ho_eq
      rw [hg_eq, ho_eq] at h1
      omega)
  have hbij : Function.Bijective (evenTourVert C) := Finite.injective_iff_bijective.mp hinj
  -- Step 2: Color formula and cyclic step properties.
  have hcolor : ∀ idx : Fin (2 * C.n),
      let g := idx.val / C.k
      let o := idx.val % C.k
      let t := if g % 2 = 0 then o else C.k - 1 - o
      C.color (evenTourVert C idx) =
        if (g + if groupVertex p t < p then 0 else 1) % 2 = 0 then .red else .blue := by
    intro idx
    dsimp only [evenTourVert]
    let g := idx.val / C.k; let o := idx.val % C.k
    let t := if g % 2 = 0 then o else C.k - 1 - o
    have ht : t < 2 * p := by
      dsimp [t, o]; split_ifs <;> have := Nat.mod_lt idx.val hk_pos <;> omega
    have hv : groupVertex p t < 2 * p := groupVertex_lt ht
    have hg : g < C.numChunks := by
      have : g * C.k ≤ idx.val := Nat.div_mul_le_self _ _; nlinarith [idx.isLt]
    have hadd : g * C.k + p + groupVertex p t = g * C.k + (p + groupVertex p t) := by omega
    have hcol := color_shifted_chunk C g (p + groupVertex p t) hg (by omega)
    have hdiv : (p + groupVertex p t) / C.k = if groupVertex p t < p then 0 else 1 := by
      split_ifs with hlt
      · exact Nat.div_eq_of_lt (by omega)
      · have : p + groupVertex p t = (groupVertex p t - p) + 1 * C.k := by omega
        rw [this, Nat.add_mul_div_right _ _ hk_pos, Nat.div_eq_of_lt (by omega), zero_add]
    rw [hdiv] at hcol
    change C.color ⟨(g * C.k + p + groupVertex p t) % (2 * C.n), _⟩ =
      if (g + if groupVertex p t < p then 0 else 1) % 2 = 0 then .red else .blue
    simpa only [hadd] using hcol
  have htour_valid : IsBichromaticCircleTour C (evenCircleTourM C).ret := by
    rw [hret, isBichromaticCircleTour_iff]
    refine ⟨by simp, (List.nodup_finRange _).map hinj, fun v => ?_, fun t ht => ?_⟩
    · obtain ⟨i, rfl⟩ := hbij.2 v
      exact List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
    · simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk]
      let i₁ : Fin (2 * C.n) := ⟨t, ht⟩
      let i₂ : Fin (2 * C.n) := ⟨(t + 1) % (2 * C.n), Nat.mod_lt _ h2n_pos⟩
      have hc1 := hcolor i₁
      have hc2 := hcolor i₂
      dsimp only [i₁, i₂] at hc1 hc2
      rw [hc1, hc2]
      set g := t / C.k; set o := t % C.k
      have ho_lt : o < C.k := Nat.mod_lt t hk_pos
      have ht_eq : g * C.k + o = t := by
        rw [Nat.mul_comm]; exact Nat.div_add_mod t C.k
      by_cases hbound : o + 1 < C.k
      · -- Internal edge inside group `g`
        have ht1_lt : t + 1 < 2 * C.n := by
          have hg_lt : g < C.numChunks := div_k_lt C ht
          have := mul_k_add_lt C hg_lt hbound; omega
        have hmod1 : (t + 1) % (2 * C.n) = t + 1 := Nat.mod_eq_of_lt ht1_lt
        have hg2 : (t + 1) / C.k = g := by
          have : t + 1 = (o + 1) + g * C.k := by omega
          rw [this, Nat.add_mul_div_right _ _ hk_pos, Nat.div_eq_of_lt hbound, zero_add]
        have ho2 : (t + 1) % C.k = o + 1 := by
          have : t + 1 = (o + 1) + g * C.k := by omega
          rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hbound]
        rw [hmod1, hg2, ho2]
        by_cases hge : g % 2 = 0
        · simp only [hge, ↓reduceIte]
          have hne := groupVertex_step_side_ne (p := p) (t := o) (by omega)
          exact color_if_ne (ite_lt_ne_mod2 hne g)
        · simp only [hge, ↓reduceIte]
          have hstep : C.k - 1 - (o + 1) + 1 = C.k - 1 - o := by omega
          have hne := groupVertex_step_side_ne (p := p) (t := C.k - 1 - (o + 1)) (by omega)
          rw [hstep] at hne
          exact color_if_ne (ite_lt_ne_mod2 hne.symm g)
      · -- Boundary edge from group `g` (`o = k - 1`) to group `(g + 1) % L` (`o' = 0`)
        have ho_eq : o = C.k - 1 := by omega
        have ht1_eq : t + 1 = (g + 1) * C.k := by
          have : (g + 1) * C.k = g * C.k + C.k := by ring
          omega
        have hg_lt : g < C.numChunks := div_k_lt C ht
        have hg2 : ((t + 1) % (2 * C.n)) / C.k = (g + 1) % C.numChunks := by
          by_cases hlast : g + 1 = C.numChunks
          · have : t + 1 = 2 * C.n := by rw [ht1_eq, hlast, hLk]
            rw [this, Nat.mod_self, Nat.zero_div, hlast, Nat.mod_self]
          · have hlt_L : g + 1 < C.numChunks := by omega
            have hlt2n : t + 1 < 2 * C.n := by rw [ht1_eq]; exact mul_lt_two_mul_n C hlt_L
            rw [Nat.mod_eq_of_lt hlt2n, ht1_eq, Nat.mul_div_cancel _ hk_pos,
              Nat.mod_eq_of_lt hlt_L]
        have ho2 : ((t + 1) % (2 * C.n)) % C.k = 0 := by
          by_cases hlast : g + 1 = C.numChunks
          · have : t + 1 = 2 * C.n := by rw [ht1_eq, hlast, hLk]
            rw [this, Nat.mod_self, Nat.zero_mod]
          · have hlt_L : g + 1 < C.numChunks := by omega
            have hlt2n : t + 1 < 2 * C.n := by rw [ht1_eq]; exact mul_lt_two_mul_n C hlt_L
            rw [Nat.mod_eq_of_lt hlt2n, ht1_eq, Nat.mul_mod_left]
        rw [hg2, ho2]
        have hg2_mod : ((g + 1) % C.numChunks) % 2 = (g + 1) % 2 := by
          have hdvd : 2 ∣ C.numChunks := Nat.dvd_of_mod_eq_zero hLeven
          exact Nat.mod_mod_of_dvd (g + 1) hdvd
        by_cases hge : g % 2 = 0
        · have hg2_odd : ¬ ((g + 1) % C.numChunks) % 2 = 0 := by omega
          simp only [hge, hg2_odd, ↓reduceIte, ho_eq, Nat.sub_zero]
          have hlast_v : groupVertex p (C.k - 1) = 2 * p - 1 := h2p ▸ groupVertex_last hp_pos
          have hnot_lt : ¬ (2 * p - 1 < p) := by omega
          rw [hlast_v]
          simp only [hnot_lt, ↓reduceIte]
          exact color_if_ne (by omega)
        · have hg2_even : ((g + 1) % C.numChunks) % 2 = 0 := by omega
          simp only [hge, hg2_even, ↓reduceIte, ho_eq, Nat.sub_self]
          have hzero_v : groupVertex p 0 = 0 := groupVertex_zero hp_pos
          rw [hzero_v]
          simp only [show 0 < p by omega, ↓reduceIte]
          exact color_if_ne (by omega)
  -- Step 3: Exact cost calculation `cycleCost = L * (2 * p^2 + k + 1) = n * (k + 2) + 2n / k`.
  have hcost : cycleCost (circleArcDist C.n) (evenCircleTourM C).ret =
      C.n * (C.k + 2) + 2 * C.n / C.k := by
    rw [hret, cycleCost_eq_sum_fin h2n_pos (circleArcDist C.n) _ (by simp)]
    simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk]
    -- Reindex `t : Fin (2 * C.n)` as `(g, o) : Fin C.numChunks × Fin C.k`.
    rw [sum_fin_two_mul_n_eq_chunk_sum C (fun t =>
      circleArcDist C.n (evenTourVert C ⟨t.val, t.isLt⟩)
        (evenTourVert C ⟨(t.val + 1) % (2 * C.n), Nat.mod_lt _ h2n_pos⟩))]
    have hgroup_sum : ∀ g : Fin C.numChunks,
        ∑ o : Fin C.k,
          circleArcDist C.n
            (evenTourVert C ⟨g.val * C.k + o.val, mul_k_add_lt C g.isLt o.isLt⟩)
            (evenTourVert C ⟨(g.val * C.k + o.val + 1) % (2 * C.n), Nat.mod_lt _ h2n_pos⟩) =
        2 * p ^ 2 + C.k + 1 := by
      intro g
      -- Evaluate each edge `o < k - 1` (internal) and `o = k - 1` (Type-2 edge of length `k + 1`).
      have hterm : ∀ o : Fin C.k,
          circleArcDist C.n
            (evenTourVert C ⟨g.val * C.k + o.val, mul_k_add_lt C g.isLt o.isLt⟩)
            (evenTourVert C ⟨(g.val * C.k + o.val + 1) % (2 * C.n), Nat.mod_lt _ h2n_pos⟩) =
          if hlt : o.val + 1 < C.k then
            let idx := if g.val % 2 = 0 then o.val else C.k - 2 - o.val
            max (groupVertex p idx) (groupVertex p (idx + 1)) -
              min (groupVertex p idx) (groupVertex p (idx + 1)) + 1
          else C.k + 1 := by
        intro o
        have hdiv1 : (g.val * C.k + o.val) / C.k = g.val := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ hk_pos, Nat.div_eq_of_lt o.isLt, zero_add]
        have hmod1 : (g.val * C.k + o.val) % C.k = o.val := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt o.isLt]
        by_cases hlt : o.val + 1 < C.k
        · simp only [hlt, ↓reduceDIte]
          have hlt2n : g.val * C.k + o.val + 1 < 2 * C.n := by
            have := mul_k_add_lt C g.isLt hlt; omega
          have hmod_n : (g.val * C.k + o.val + 1) % (2 * C.n) = g.val * C.k + o.val + 1 :=
            Nat.mod_eq_of_lt hlt2n
          have hdiv2 : (g.val * C.k + o.val + 1) / C.k = g.val := by
            have : g.val * C.k + o.val + 1 = (o.val + 1) + g.val * C.k := by omega
            rw [this, Nat.add_mul_div_right _ _ hk_pos, Nat.div_eq_of_lt hlt, zero_add]
          have hmod2 : (g.val * C.k + o.val + 1) % C.k = o.val + 1 := by
            have : g.val * C.k + o.val + 1 = (o.val + 1) + g.val * C.k := by omega
            rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
          simp only [circleArcDist, evenTourVert, hdiv1, hmod1, hmod_n, hdiv2, hmod2]
          congr 1
          by_cases hge : g.val % 2 = 0
          · simp only [hge, ↓reduceIte]
            change cyclicGapDist C.n
                ⟨(g.val * C.k + p + groupVertex p o.val) % (2 * C.n), Nat.mod_lt _ h2n_pos⟩
                ⟨(g.val * C.k + p + groupVertex p (o.val + 1)) % (2 * C.n),
                  Nat.mod_lt _ h2n_pos⟩ = _
            have hdiff_le : max (groupVertex p o.val) (groupVertex p (o.val + 1)) -
                min (groupVertex p o.val) (groupVertex p (o.val + 1)) ≤ C.n := by
              have h1 := groupVertex_step_diff_lt (p := p) (t := o.val) (by omega)
              have := C.k_le_n; omega
            rcases le_total (groupVertex p o.val) (groupVertex p (o.val + 1)) with hle | hle
            · have hd := cyclicGapDist_eq_of_abs_le (n := C.n) (by have := C.hn_ge; omega)
                (g.val * C.k + p + groupVertex p o.val)
                (g.val * C.k + p + groupVertex p (o.val + 1)) (by omega)
                (by rw [max_eq_right hle, min_eq_left hle] at hdiff_le; omega)
              rw [hd, max_eq_right hle, min_eq_left hle]; omega
            · rw [cyclicGapDist, min_comm]; rw [← cyclicGapDist]
              have hd := cyclicGapDist_eq_of_abs_le (n := C.n) (by have := C.hn_ge; omega)
                (g.val * C.k + p + groupVertex p (o.val + 1))
                (g.val * C.k + p + groupVertex p o.val) (by omega)
                (by rw [max_eq_left hle, min_eq_right hle] at hdiff_le; omega)
              rw [hd, max_eq_left hle, min_eq_right hle]; omega
          · simp only [hge, ↓reduceIte]
            let j := C.k - 2 - o.val
            have hj1 : C.k - 1 - (o.val + 1) = j := by dsimp [j]; omega
            have hj2 : C.k - 1 - o.val = j + 1 := by dsimp [j]; omega
            change cyclicGapDist C.n
                ⟨(g.val * C.k + p + groupVertex p (C.k - 1 - o.val)) % (2 * C.n),
                  Nat.mod_lt _ h2n_pos⟩
                ⟨(g.val * C.k + p + groupVertex p (C.k - 1 - (o.val + 1))) % (2 * C.n),
                  Nat.mod_lt _ h2n_pos⟩ =
              max (groupVertex p j) (groupVertex p (j + 1)) -
                min (groupVertex p j) (groupVertex p (j + 1))
            simp only [hj1, hj2]
            have hdiff_le : max (groupVertex p j) (groupVertex p (j + 1)) -
                min (groupVertex p j) (groupVertex p (j + 1)) ≤ C.n := by
              have h1 := groupVertex_step_diff_lt (p := p) (t := j) (by dsimp [j]; omega)
              have := C.k_le_n; omega
            rcases le_total (groupVertex p j) (groupVertex p (j + 1)) with hle | hle
            · rw [cyclicGapDist, min_comm]; rw [← cyclicGapDist]
              have hd := cyclicGapDist_eq_of_abs_le (n := C.n) (by have := C.hn_ge; omega)
                (g.val * C.k + p + groupVertex p j)
                (g.val * C.k + p + groupVertex p (j + 1)) (by omega)
                (by rw [max_eq_right hle, min_eq_left hle] at hdiff_le; omega)
              rw [hd, max_eq_right hle, min_eq_left hle]; omega
            · have hd := cyclicGapDist_eq_of_abs_le (n := C.n) (by have := C.hn_ge; omega)
                (g.val * C.k + p + groupVertex p (j + 1))
                (g.val * C.k + p + groupVertex p j) (by omega)
                (by rw [max_eq_left hle, min_eq_right hle] at hdiff_le; omega)
              rw [hd, max_eq_left hle, min_eq_right hle]; omega
        · -- Boundary Type-2 edge: exact distance `k + 1`
          simp only [hlt, ↓reduceDIte]
          have ho_eq : o.val = C.k - 1 := by omega
          have hnext_eq : g.val * C.k + o.val + 1 = (g.val + 1) * C.k := by
            have : (g.val + 1) * C.k = g.val * C.k + C.k := by ring
            omega
          have hdiv2 : ((g.val * C.k + o.val + 1) % (2 * C.n)) / C.k =
              (g.val + 1) % C.numChunks := by
            by_cases hlast : g.val + 1 = C.numChunks
            · have : g.val * C.k + o.val + 1 = 2 * C.n := by rw [hnext_eq, hlast, hLk]
              rw [this, Nat.mod_self, Nat.zero_div, hlast, Nat.mod_self]
            · have hlt_L : g.val + 1 < C.numChunks := by omega
              have hlt2n : g.val * C.k + o.val + 1 < 2 * C.n := by
                rw [hnext_eq]; exact mul_lt_two_mul_n C hlt_L
              rw [Nat.mod_eq_of_lt hlt2n, hnext_eq, Nat.mul_div_cancel _ hk_pos,
                Nat.mod_eq_of_lt hlt_L]
          have hmod2 : ((g.val * C.k + o.val + 1) % (2 * C.n)) % C.k = 0 := by
            by_cases hlast : g.val + 1 = C.numChunks
            · have : g.val * C.k + o.val + 1 = 2 * C.n := by rw [hnext_eq, hlast, hLk]
              rw [this, Nat.mod_self, Nat.zero_mod]
            · have hlt_L : g.val + 1 < C.numChunks := by omega
              have hlt2n : g.val * C.k + o.val + 1 < 2 * C.n := by
                rw [hnext_eq]; exact mul_lt_two_mul_n C hlt_L
              rw [Nat.mod_eq_of_lt hlt2n, hnext_eq, Nat.mul_mod_left]
          have hg2_mod : ((g.val + 1) % C.numChunks) % 2 = (g.val + 1) % 2 :=
            Nat.mod_mod_of_dvd (g.val + 1) (Nat.dvd_of_mod_eq_zero hLeven)
          simp only [circleArcDist, evenTourVert, hdiv1, hmod1, hdiv2, hmod2]
          congr 1
          have hmul_mod : ((g.val + 1) % C.numChunks) * C.k % (2 * C.n) =
              ((g.val + 1) * C.k) % (2 * C.n) := by
            by_cases hlast : g.val + 1 = C.numChunks
            · rw [hlast, Nat.mod_self, zero_mul, Nat.zero_mod, hLk, Nat.mod_self]
            · have hlt_L : g.val + 1 < C.numChunks := by omega
              rw [Nat.mod_eq_of_lt hlt_L]
          have hstep_gk : (g.val + 1) * C.k = g.val * C.k + C.k := by ring
          by_cases hge : g.val % 2 = 0
          · have hg2_odd : ¬ ((g.val + 1) % C.numChunks) % 2 = 0 := by omega
            simp only [hge, hg2_odd, ↓reduceIte, ho_eq, Nat.sub_zero]
            change cyclicGapDist C.n
                ⟨(g.val * C.k + p + groupVertex p (C.k - 1)) % (2 * C.n), Nat.mod_lt _ h2n_pos⟩
                ⟨(((g.val + 1) % C.numChunks) * C.k + p + groupVertex p (C.k - 1)) % (2 * C.n),
                  Nat.mod_lt _ h2n_pos⟩ = C.k
            have hfin_eq : (⟨(((g.val + 1) % C.numChunks) * C.k + p + groupVertex p (C.k - 1)) %
                (2 * C.n), Nat.mod_lt _ h2n_pos⟩ : Fin (2 * C.n)) =
                ⟨((g.val + 1) * C.k + p + groupVertex p (C.k - 1)) % (2 * C.n),
                  Nat.mod_lt _ h2n_pos⟩ := by
              refine Fin.ext ?_
              dsimp only
              rw [Nat.add_assoc, Nat.add_mod, hmul_mod, ← Nat.add_mod, ← Nat.add_assoc]
            rw [hfin_eq]
            have hd := cyclicGapDist_eq_of_abs_le (n := C.n) (by have := C.hn_ge; omega)
              (g.val * C.k + p + groupVertex p (C.k - 1))
              ((g.val + 1) * C.k + p + groupVertex p (C.k - 1))
              (by omega) (by have := C.k_le_n; omega)
            rw [hd]; omega
          · have hg2_even : ((g.val + 1) % C.numChunks) % 2 = 0 := by omega
            simp only [hge, hg2_even, ↓reduceIte, ho_eq, Nat.sub_self]
            change cyclicGapDist C.n
                ⟨(g.val * C.k + p + groupVertex p 0) % (2 * C.n), Nat.mod_lt _ h2n_pos⟩
                ⟨(((g.val + 1) % C.numChunks) * C.k + p + groupVertex p 0) % (2 * C.n),
                  Nat.mod_lt _ h2n_pos⟩ = C.k
            have hfin_eq : (⟨(((g.val + 1) % C.numChunks) * C.k + p + groupVertex p 0) %
                (2 * C.n), Nat.mod_lt _ h2n_pos⟩ : Fin (2 * C.n)) =
                ⟨((g.val + 1) * C.k + p + groupVertex p 0) % (2 * C.n),
                  Nat.mod_lt _ h2n_pos⟩ := by
              refine Fin.ext ?_
              dsimp only
              rw [Nat.add_assoc, Nat.add_mod, hmul_mod, ← Nat.add_mod, ← Nat.add_assoc]
            rw [hfin_eq]
            have hd := cyclicGapDist_eq_of_abs_le (n := C.n) (by have := C.hn_ge; omega)
              (g.val * C.k + p + groupVertex p 0)
              ((g.val + 1) * C.k + p + groupVertex p 0)
              (by omega) (by have := C.k_le_n; omega)
            rw [hd]; omega
      simp_rw [hterm]
      -- Split `o : Fin C.k` into `o < k - 1` and `o = k - 1`.
      let lastO : Fin C.k := ⟨C.k - 1, by omega⟩
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ lastO)]
      have hlast_val : (if hlt : lastO.val + 1 < C.k then
          let idx := if g.val % 2 = 0 then lastO.val else C.k - 2 - lastO.val
          max (groupVertex p idx) (groupVertex p (idx + 1)) -
            min (groupVertex p idx) (groupVertex p (idx + 1)) + 1
        else C.k + 1) = C.k + 1 := by
        have hnot : ¬ lastO.val + 1 < C.k := by dsimp [lastO]; omega
        simp [hnot]
      rw [hlast_val]
      have hrest : ∑ o ∈ Finset.univ.erase lastO,
          (if hlt : o.val + 1 < C.k then
            let idx := if g.val % 2 = 0 then o.val else C.k - 2 - o.val
            max (groupVertex p idx) (groupVertex p (idx + 1)) -
              min (groupVertex p idx) (groupVertex p (idx + 1)) + 1
          else C.k + 1) = 2 * p ^ 2 := by
        rw [← sum_groupVertex_steps p hp_pos]
        refine Finset.sum_bij (fun o ho =>
            ⟨if g.val % 2 = 0 then o.val else C.k - 2 - o.val, by
              have hne : o ≠ lastO := (Finset.mem_erase.mp ho).1
              have hlt : o.val < C.k - 1 := by
                have := o.isLt
                by_contra hge
                exact hne (Fin.ext (by dsimp [lastO]; omega))
              split_ifs <;> omega⟩)
          (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
        · intro a ha b hb heq
          have ha' : a.val < C.k - 1 := by
            have hne := (Finset.mem_erase.mp ha).1
            by_contra hge; exact hne (Fin.ext (by dsimp [lastO]; omega))
          have hb' : b.val < C.k - 1 := by
            have hne := (Finset.mem_erase.mp hb).1
            by_contra hge; exact hne (Fin.ext (by dsimp [lastO]; omega))
          have hv := congrArg Fin.val heq
          dsimp only at hv
          split_ifs at hv <;> exact Fin.ext (by omega)
        · intro t _
          refine ⟨⟨if g.val % 2 = 0 then t.val else C.k - 2 - t.val, by split_ifs <;> omega⟩,
            Finset.mem_erase.mpr ⟨fun h => by
              have hv := congrArg Fin.val h; dsimp only [lastO] at hv
              split_ifs at hv <;> omega, Finset.mem_univ _⟩,
            Fin.ext (by dsimp only; split_ifs <;> omega)⟩
        · intro o ho
          have hlt : o.val + 1 < C.k := by
            have hne := (Finset.mem_erase.mp ho).1
            by_contra hge; exact hne (Fin.ext (by dsimp [lastO]; omega))
          simp only [hlt, ↓reduceDIte]
      rw [hrest]; omega
    simp_rw [hgroup_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hmul : C.numChunks * (2 * p ^ 2 + C.k + 1) = C.n * (C.k + 2) + 2 * C.n / C.k := by
      have hL : C.numChunks = 2 * C.n / C.k := rfl
      have h1 : C.numChunks * (2 * p ^ 2) = C.n * C.k := by
        have h4 : 2 * (C.numChunks * (2 * p ^ 2)) = 2 * (C.n * C.k) := by
          calc 2 * (C.numChunks * (2 * p ^ 2)) = C.numChunks * (2 * p) * (2 * p) := by ring
            _ = (C.numChunks * C.k) * C.k := by rw [h2p]
            _ = (2 * C.n) * C.k := by rw [hLk]
            _ = 2 * (C.n * C.k) := by ring
        omega
      calc C.numChunks * (2 * p ^ 2 + C.k + 1)
          = C.numChunks * (2 * p ^ 2) + C.numChunks * C.k + C.numChunks := by ring
        _ = C.n * C.k + 2 * C.n + 2 * C.n / C.k := by rw [h1, hLk, hL]
        _ = C.n * (C.k + 2) + 2 * C.n / C.k := by ring
    exact hmul
  have hcost_real : ((cycleCost (circleArcDist C.n) (evenCircleTourM C).ret : ℝ) =
      (C.n : ℝ) * ((C.k : ℝ) + 2 + 2 / (C.k : ℝ))) := by
    rw [hcost]
    have hk_ne : (C.k : ℝ) ≠ 0 := by exact_mod_cast hk_pos.ne'
    have hdiv_r : ((2 * C.n / C.k : ℕ) : ℝ) = (2 * C.n : ℝ) / (C.k : ℝ) := by
      have hdvd : C.k ∣ 2 * C.n := dvd_mul_of_dvd_right C.hk_dvd 2
      rw [Nat.cast_div hdvd hk_ne]
      push_cast; rfl
    push_cast [hdiv_r]
    field_simp [hk_ne]
  exact ⟨htour_valid, hcost, hcost_real, htime⟩

/-- **Odd-`k` Correctness & Lemma `lem:oddtsplen` (`main.tex:616-618`)**:
When `k` is odd (`k = 2p - 1`, correcting the prose typo `2p + 1 = k` at `main.tex:602`),
`oddCircleTourM C` runs in `2 * C.n` ticks and produces a valid bichromatic Hamiltonian tour of
exact arc-count length `C.n * (C.k + 2) + C.n / C.k` (`(C.n : ℝ) * (C.k + 2 + 1 / C.k)`). -/
theorem oddCircleTour_valid_and_cost (C : ChunkedCircle) (hodd : Odd C.k) :
    IsBichromaticCircleTour C (oddCircleTourM C).ret ∧
    cycleCost (circleArcDist C.n) (oddCircleTourM C).ret =
      C.n * (C.k + 2) + C.n / C.k ∧
    ((cycleCost (circleArcDist C.n) (oddCircleTourM C).ret : ℝ) =
      (C.n : ℝ) * ((C.k : ℝ) + 2 + 1 / (C.k : ℝ))) ∧
    (oddCircleTourM C).time = 2 * C.n := by
  have h2n_pos : 0 < 2 * C.n := by have := C.hn_ge; omega
  have hk_pos : 0 < C.k := C.hk_pos
  have hLk : C.numChunks * C.k = 2 * C.n := C.numChunks_mul_k
  have hLeven : C.numChunks % 2 = 0 := Nat.even_iff.mp C.numChunks_even
  let p := (C.k + 1) / 2
  have h2p : 2 * p - 1 = C.k := by obtain ⟨m, hm⟩ := hodd; dsimp [p]; omega
  have hp_pos : 1 ≤ p := by omega
  have hbuild := buildFinListM_full_eq (oddTourVert C)
  have hret : (oddCircleTourM C).ret = (List.finRange (2 * C.n)).map (oddTourVert C) := hbuild.1
  have htime : (oddCircleTourM C).time = 2 * C.n := hbuild.2
  have hv_lt_k : ∀ o : ℕ, o < C.k → groupVertex p o < C.k := by
    intro o ho
    have hlt := groupVertex_lt (p := p) (t := o) (by omega)
    have hne : groupVertex p o ≠ 2 * p - 1 := by
      intro heq
      have hlast := groupVertex_last hp_pos
      have := groupVertex_inj (p := p) (by omega) (by omega) (heq.trans hlast.symm)
      omega
    omega
  -- Step 1: `oddTourVert C` is injective (hence bijective on `Fin (2 * C.n)`).
  have hinj : Function.Injective (oddTourVert C) := by
    intro i₁ i₂ heq
    have hval := congrArg Fin.val heq
    simp only [oddTourVert] at hval
    let g₁ := i₁.val / C.k; let o₁ := i₁.val % C.k
    let g₂ := i₂.val / C.k; let o₂ := i₂.val % C.k
    have ho1 : o₁ < C.k := Nat.mod_lt i₁.val hk_pos
    have ho2 : o₂ < C.k := Nat.mod_lt i₂.val hk_pos
    have hv1 : groupVertex p o₁ < C.k := hv_lt_k o₁ ho1
    have hv2 : groupVertex p o₂ < C.k := hv_lt_k o₂ ho2
    have hg1 : g₁ < C.numChunks := by
      have : g₁ * C.k ≤ i₁.val := Nat.div_mul_le_self _ _; nlinarith [i₁.isLt]
    have hg2 : g₂ < C.numChunks := by
      have : g₂ * C.k ≤ i₂.val := Nat.div_mul_le_self _ _; nlinarith [i₂.isLt]
    have hbase1 : g₁ * C.k + groupVertex p o₁ < 2 * C.n := by nlinarith
    have hbase2 : g₂ * C.k + groupVertex p o₂ < 2 * C.n := by nlinarith
    have hmod_cancel : ∀ a b : ℕ, a < 2 * C.n → b < 2 * C.n →
        (a + (p - 1)) % (2 * C.n) = (b + (p - 1)) % (2 * C.n) → a = b := by
      intro a b ha hb hmod
      have hp_lt : p - 1 < 2 * C.n := by have := C.k_le_n; omega
      by_cases h1 : a + (p - 1) < 2 * C.n <;> by_cases h2 : b + (p - 1) < 2 * C.n
      · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod; omega
      · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
        omega
      · rw [Nat.mod_eq_of_lt h2, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
        omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
        omega
    have hbase_eq : g₁ * C.k + groupVertex p o₁ = g₂ * C.k + groupVertex p o₂ := by
      apply hmod_cancel _ _ hbase1 hbase2
      have hc1 : g₁ * C.k + groupVertex p o₁ + (p - 1) = g₁ * C.k + (p - 1) + groupVertex p o₁ := by
        omega
      have hc2 : g₂ * C.k + groupVertex p o₂ + (p - 1) = g₂ * C.k + (p - 1) + groupVertex p o₂ := by
        omega
      rw [hc1, hc2]; exact hval
    have hg_eq : g₁ = g₂ := by
      have h1 := congrArg (· / C.k) hbase_eq
      rw [Nat.add_comm (g₁ * C.k), Nat.add_mul_div_right _ _ hk_pos,
        Nat.add_comm (g₂ * C.k), Nat.add_mul_div_right _ _ hk_pos,
        Nat.div_eq_of_lt hv1, Nat.div_eq_of_lt hv2, zero_add, zero_add] at h1
      exact h1
    have hv_eq : groupVertex p o₁ = groupVertex p o₂ := by rw [hg_eq] at hbase_eq; omega
    have ho_eq : o₁ = o₂ := groupVertex_inj (by omega) (by omega) hv_eq
    exact Fin.ext (by
      have h1 := Nat.div_add_mod i₁.val C.k
      have h2 := Nat.div_add_mod i₂.val C.k
      dsimp only [g₁, o₁, g₂, o₂] at hg_eq ho_eq
      rw [hg_eq, ho_eq] at h1
      omega)
  have hbij : Function.Bijective (oddTourVert C) := Finite.injective_iff_bijective.mp hinj
  -- Step 2: Color formula and cyclic step properties.
  have hcolor : ∀ idx : Fin (2 * C.n),
      let g := idx.val / C.k
      let o := idx.val % C.k
      C.color (oddTourVert C idx) =
        if (g + if groupVertex p o < p then 0 else 1) % 2 = 0 then .red else .blue := by
    intro idx
    dsimp only [oddTourVert]
    let g := idx.val / C.k; let o := idx.val % C.k
    have ho : o < C.k := Nat.mod_lt idx.val hk_pos
    have hv : groupVertex p o < C.k := hv_lt_k o ho
    have hg : g < C.numChunks := by
      have : g * C.k ≤ idx.val := Nat.div_mul_le_self _ _; nlinarith [idx.isLt]
    have hadd : g * C.k + (p - 1) + groupVertex p o = g * C.k + ((p - 1) + groupVertex p o) := by
      omega
    have hcol := color_shifted_chunk C g ((p - 1) + groupVertex p o) hg (by omega)
    have hdiv : ((p - 1) + groupVertex p o) / C.k = if groupVertex p o < p then 0 else 1 := by
      split_ifs with hlt
      · exact Nat.div_eq_of_lt (by omega)
      · have : (p - 1) + groupVertex p o = (groupVertex p o - p) + 1 * C.k := by omega
        rw [this, Nat.add_mul_div_right _ _ hk_pos, Nat.div_eq_of_lt (by omega), zero_add]
    rw [hdiv] at hcol
    change C.color ⟨(g * C.k + (p - 1) + groupVertex p o) % (2 * C.n), _⟩ =
      if (g + if groupVertex p o < p then 0 else 1) % 2 = 0 then .red else .blue
    simpa only [hadd] using hcol
  have htour_valid : IsBichromaticCircleTour C (oddCircleTourM C).ret := by
    rw [hret, isBichromaticCircleTour_iff]
    refine ⟨by simp, (List.nodup_finRange _).map hinj, fun v => ?_, fun t ht => ?_⟩
    · obtain ⟨i, rfl⟩ := hbij.2 v
      exact List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
    · simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk]
      let i₁ : Fin (2 * C.n) := ⟨t, ht⟩
      let i₂ : Fin (2 * C.n) := ⟨(t + 1) % (2 * C.n), Nat.mod_lt _ h2n_pos⟩
      have hc1 := hcolor i₁
      have hc2 := hcolor i₂
      dsimp only [i₁, i₂] at hc1 hc2
      rw [hc1, hc2]
      set g := t / C.k; set o := t % C.k
      have ho_lt : o < C.k := Nat.mod_lt t hk_pos
      have ht_eq : g * C.k + o = t := by
        rw [Nat.mul_comm]; exact Nat.div_add_mod t C.k
      by_cases hbound : o + 1 < C.k
      · have ht1_lt : t + 1 < 2 * C.n := by
          have hg_lt : g < C.numChunks := div_k_lt C ht
          have := mul_k_add_lt C hg_lt hbound; omega
        have hmod1 : (t + 1) % (2 * C.n) = t + 1 := Nat.mod_eq_of_lt ht1_lt
        have hg2 : (t + 1) / C.k = g := by
          have : t + 1 = (o + 1) + g * C.k := by omega
          rw [this, Nat.add_mul_div_right _ _ hk_pos, Nat.div_eq_of_lt hbound, zero_add]
        have ho2 : (t + 1) % C.k = o + 1 := by
          have : t + 1 = (o + 1) + g * C.k := by omega
          rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hbound]
        rw [hmod1, hg2, ho2]
        have hne := groupVertex_step_side_ne (p := p) (t := o) (by omega)
        exact color_if_ne (ite_lt_ne_mod2 hne g)
      · have ho_eq : o = C.k - 1 := by omega
        have ht1_eq : t + 1 = (g + 1) * C.k := by
          have : (g + 1) * C.k = g * C.k + C.k := by ring
          omega
        have hg_lt : g < C.numChunks := div_k_lt C ht
        have hg2 : ((t + 1) % (2 * C.n)) / C.k = (g + 1) % C.numChunks := by
          by_cases hlast : g + 1 = C.numChunks
          · have : t + 1 = 2 * C.n := by rw [ht1_eq, hlast, hLk]
            rw [this, Nat.mod_self, Nat.zero_div, hlast, Nat.mod_self]
          · have hlt_L : g + 1 < C.numChunks := by omega
            have hlt2n : t + 1 < 2 * C.n := by rw [ht1_eq]; exact mul_lt_two_mul_n C hlt_L
            rw [Nat.mod_eq_of_lt hlt2n, ht1_eq, Nat.mul_div_cancel _ hk_pos,
              Nat.mod_eq_of_lt hlt_L]
        have ho2 : ((t + 1) % (2 * C.n)) % C.k = 0 := by
          by_cases hlast : g + 1 = C.numChunks
          · have : t + 1 = 2 * C.n := by rw [ht1_eq, hlast, hLk]
            rw [this, Nat.mod_self, Nat.zero_mod]
          · have hlt_L : g + 1 < C.numChunks := by omega
            have hlt2n : t + 1 < 2 * C.n := by rw [ht1_eq]; exact mul_lt_two_mul_n C hlt_L
            rw [Nat.mod_eq_of_lt hlt2n, ht1_eq, Nat.mul_mod_left]
        rw [hg2, ho2]
        have hg2_mod : ((g + 1) % C.numChunks) % 2 = (g + 1) % 2 :=
          Nat.mod_mod_of_dvd (g + 1) (Nat.dvd_of_mod_eq_zero hLeven)
        have hlt_o : groupVertex p o < p := by
          rw [groupVertex_side_iff (by omega)]
          rcases Nat.eq_or_lt_of_le hp_pos with hp1 | hp2
          · left; omega
          · right; omega
        have hlt_0 : groupVertex p 0 < p := by rw [groupVertex_zero hp_pos]; omega
        simp only [hlt_o, hlt_0, ↓reduceIte, add_zero]
        exact color_if_ne (by omega)
  -- Step 3: Exact cost calculation `cycleCost = L * 2 * p^2 = n * (k + 2) + n / k`.
  have hcost : cycleCost (circleArcDist C.n) (oddCircleTourM C).ret =
      C.n * (C.k + 2) + C.n / C.k := by
    rw [hret, cycleCost_eq_sum_fin h2n_pos (circleArcDist C.n) _ (by simp)]
    simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk]
    rw [sum_fin_two_mul_n_eq_chunk_sum C (fun t =>
      circleArcDist C.n (oddTourVert C ⟨t.val, t.isLt⟩)
        (oddTourVert C ⟨(t.val + 1) % (2 * C.n), Nat.mod_lt _ h2n_pos⟩))]
    have hgroup_sum : ∀ g : Fin C.numChunks,
        ∑ o : Fin C.k,
          circleArcDist C.n
            (oddTourVert C ⟨g.val * C.k + o.val, mul_k_add_lt C g.isLt o.isLt⟩)
            (oddTourVert C ⟨(g.val * C.k + o.val + 1) % (2 * C.n), Nat.mod_lt _ h2n_pos⟩) =
        2 * p ^ 2 := by
      intro g
      have hterm : ∀ o : Fin C.k,
          circleArcDist C.n
            (oddTourVert C ⟨g.val * C.k + o.val, mul_k_add_lt C g.isLt o.isLt⟩)
            (oddTourVert C ⟨(g.val * C.k + o.val + 1) % (2 * C.n), Nat.mod_lt _ h2n_pos⟩) =
          max (groupVertex p o.val) (groupVertex p (o.val + 1)) -
            min (groupVertex p o.val) (groupVertex p (o.val + 1)) + 1 := by
        intro o
        have hdiv1 : (g.val * C.k + o.val) / C.k = g.val := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ hk_pos, Nat.div_eq_of_lt o.isLt, zero_add]
        have hmod1 : (g.val * C.k + o.val) % C.k = o.val := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt o.isLt]
        have hdiff_le : max (groupVertex p o.val) (groupVertex p (o.val + 1)) -
            min (groupVertex p o.val) (groupVertex p (o.val + 1)) ≤ C.n := by
          have h1 := groupVertex_step_diff_lt (p := p) (t := o.val) (by omega)
          have := C.k_le_n; omega
        -- In BOTH `o + 1 < k` and `o = k - 1`, the next vertex equals
        -- `(g * k + (p - 1) + groupVertex p (o + 1)) % (2 * n)`!
        have hnext_vert :
            oddTourVert C ⟨(g.val * C.k + o.val + 1) % (2 * C.n), Nat.mod_lt _ h2n_pos⟩ =
            ⟨(g.val * C.k + (p - 1) + groupVertex p (o.val + 1)) % (2 * C.n),
              Nat.mod_lt _ h2n_pos⟩ := by
          by_cases hlt : o.val + 1 < C.k
          · have hlt2n : g.val * C.k + o.val + 1 < 2 * C.n := by
              have := mul_k_add_lt C g.isLt hlt; omega
            have hmod_n : (g.val * C.k + o.val + 1) % (2 * C.n) = g.val * C.k + o.val + 1 :=
              Nat.mod_eq_of_lt hlt2n
            have hdiv2 : (g.val * C.k + o.val + 1) / C.k = g.val := by
              have : g.val * C.k + o.val + 1 = (o.val + 1) + g.val * C.k := by omega
              rw [this, Nat.add_mul_div_right _ _ hk_pos, Nat.div_eq_of_lt hlt, zero_add]
            have hmod2 : (g.val * C.k + o.val + 1) % C.k = o.val + 1 := by
              have : g.val * C.k + o.val + 1 = (o.val + 1) + g.val * C.k := by omega
              rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
            simp only [oddTourVert, hmod_n, hdiv2, hmod2]
            rfl
          · have ho_eq : o.val = C.k - 1 := by omega
            have hnext_eq : g.val * C.k + o.val + 1 = (g.val + 1) * C.k := by
              have : (g.val + 1) * C.k = g.val * C.k + C.k := by ring
              omega
            have hdiv2 : ((g.val * C.k + o.val + 1) % (2 * C.n)) / C.k =
                (g.val + 1) % C.numChunks := by
              by_cases hlast : g.val + 1 = C.numChunks
              · have : g.val * C.k + o.val + 1 = 2 * C.n := by rw [hnext_eq, hlast, hLk]
                rw [this, Nat.mod_self, Nat.zero_div, hlast, Nat.mod_self]
              · have hlt_L : g.val + 1 < C.numChunks := by omega
                have hlt2n : g.val * C.k + o.val + 1 < 2 * C.n := by
                  rw [hnext_eq]; exact mul_lt_two_mul_n C hlt_L
                rw [Nat.mod_eq_of_lt hlt2n, hnext_eq, Nat.mul_div_cancel _ hk_pos,
                  Nat.mod_eq_of_lt hlt_L]
            have hmod2 : ((g.val * C.k + o.val + 1) % (2 * C.n)) % C.k = 0 := by
              by_cases hlast : g.val + 1 = C.numChunks
              · have : g.val * C.k + o.val + 1 = 2 * C.n := by rw [hnext_eq, hlast, hLk]
                rw [this, Nat.mod_self, Nat.zero_mod]
              · have hlt_L : g.val + 1 < C.numChunks := by omega
                have hlt2n : g.val * C.k + o.val + 1 < 2 * C.n := by
                  rw [hnext_eq]; exact mul_lt_two_mul_n C hlt_L
                rw [Nat.mod_eq_of_lt hlt2n, hnext_eq, Nat.mul_mod_left]
            have hmul_mod : ((g.val + 1) % C.numChunks) * C.k % (2 * C.n) =
                ((g.val + 1) * C.k) % (2 * C.n) := by
              by_cases hlast : g.val + 1 = C.numChunks
              · rw [hlast, Nat.mod_self, zero_mul, Nat.zero_mod, hLk, Nat.mod_self]
              · have hlt_L : g.val + 1 < C.numChunks := by omega
                rw [Nat.mod_eq_of_lt hlt_L]
            have hv_last : groupVertex p (o.val + 1) = C.k := by
              have : o.val + 1 = 2 * p - 1 := by omega
              rw [this, groupVertex_last hp_pos, h2p]
            have hv_zero : groupVertex p 0 = 0 := groupVertex_zero hp_pos
            refine Fin.ext ?_
            simp only [oddTourVert, hdiv2, hmod2]
            change (((g.val + 1) % C.numChunks) * C.k + (p - 1) + groupVertex p 0) % (2 * C.n) = _
            rw [hv_zero, hv_last, add_zero]
            have hsum_eq : g.val * C.k + (p - 1) + C.k = (g.val + 1) * C.k + (p - 1) := by ring
            rw [hsum_eq, Nat.add_mod, hmul_mod, ← Nat.add_mod]
        rw [hnext_vert]
        simp only [circleArcDist, oddTourVert, hdiv1, hmod1]
        congr 1
        change cyclicGapDist C.n
            ⟨(g.val * C.k + (p - 1) + groupVertex p o.val) % (2 * C.n), Nat.mod_lt _ h2n_pos⟩
            ⟨(g.val * C.k + (p - 1) + groupVertex p (o.val + 1)) % (2 * C.n),
              Nat.mod_lt _ h2n_pos⟩ = _
        rcases le_total (groupVertex p o.val) (groupVertex p (o.val + 1)) with hle | hle
        · have hd := cyclicGapDist_eq_of_abs_le (n := C.n) (by have := C.hn_ge; omega)
            (g.val * C.k + (p - 1) + groupVertex p o.val)
            (g.val * C.k + (p - 1) + groupVertex p (o.val + 1)) (by omega)
            (by rw [max_eq_right hle, min_eq_left hle] at hdiff_le; omega)
          rw [hd, max_eq_right hle, min_eq_left hle]; omega
        · rw [cyclicGapDist, min_comm]; rw [← cyclicGapDist]
          have hd := cyclicGapDist_eq_of_abs_le (n := C.n) (by have := C.hn_ge; omega)
            (g.val * C.k + (p - 1) + groupVertex p (o.val + 1))
            (g.val * C.k + (p - 1) + groupVertex p o.val) (by omega)
            (by rw [max_eq_left hle, min_eq_right hle] at hdiff_le; omega)
          rw [hd, max_eq_left hle, min_eq_right hle]; omega
      simp_rw [hterm]
      have hcast : ∑ o : Fin C.k,
          (max (groupVertex p o.val) (groupVertex p (o.val + 1)) -
            min (groupVertex p o.val) (groupVertex p (o.val + 1)) + 1) =
          ∑ t : Fin (2 * p - 1),
            (max (groupVertex p t.val) (groupVertex p (t.val + 1)) -
              min (groupVertex p t.val) (groupVertex p (t.val + 1)) + 1) :=
        Finset.sum_bij (fun o _ => ⟨o.val, by omega⟩) (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val : Fin (2 * p - 1) → ℕ) h))
          (fun t _ => ⟨⟨t.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          (fun _ _ => rfl)
      rw [hcast, sum_groupVertex_steps p hp_pos]
    simp_rw [hgroup_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hmul : C.numChunks * (2 * p ^ 2) = C.n * (C.k + 2) + C.n / C.k := by
      have hL2 : C.numChunks = 2 * (C.n / C.k) := C.numChunks_eq_two_mul
      have h2p_eq : 2 * p = C.k + 1 := by omega
      have h1 : 2 * (C.numChunks * (2 * p ^ 2)) = 2 * (C.n * (C.k + 2) + C.n / C.k) := by
        calc 2 * (C.numChunks * (2 * p ^ 2))
            = C.numChunks * (2 * p) * (2 * p) := by ring
          _ = C.numChunks * (C.k + 1) * (C.k + 1) := by rw [h2p_eq]
          _ = (C.numChunks * C.k) * C.k + 2 * (C.numChunks * C.k) + C.numChunks := by ring
          _ = (2 * C.n) * C.k + 2 * (2 * C.n) + 2 * (C.n / C.k) := by rw [hLk, hL2]
          _ = 2 * (C.n * (C.k + 2) + C.n / C.k) := by ring
      omega
    exact hmul
  have hcost_real : ((cycleCost (circleArcDist C.n) (oddCircleTourM C).ret : ℝ) =
      (C.n : ℝ) * ((C.k : ℝ) + 2 + 1 / (C.k : ℝ))) := by
    rw [hcost]
    have hk_ne : (C.k : ℝ) ≠ 0 := by exact_mod_cast hk_pos.ne'
    have hdiv_r : ((C.n / C.k : ℕ) : ℝ) = (C.n : ℝ) / (C.k : ℝ) :=
      Nat.cast_div C.hk_dvd hk_ne
    push_cast [hdiv_r]
    field_simp [hk_ne]
  exact ⟨htour_valid, hcost, hcost_real, htime⟩


theorem ChunkedCircle.numChunks_eq (C : ChunkedCircle) :
    C.numChunks = 2 * C.n / C.k := by
  rfl

theorem ChunkedCircle.color_apply (C : ChunkedCircle) (i : Fin (2 * C.n)) :
    C.color i = if (i.val / C.k) % 2 = 0 then .red else .blue := by
  rfl

theorem ChunkedCircle.point_zero (C : ChunkedCircle) (i : Fin (2 * C.n)) :
    C.point i 0 = Real.cos ((i.val : ℝ) * (2 * Real.pi / (2 * C.n : ℝ))) := by
  rfl

theorem ChunkedCircle.point_one (C : ChunkedCircle) (i : Fin (2 * C.n)) :
    C.point i 1 = Real.sin ((i.val : ℝ) * (2 * Real.pi / (2 * C.n : ℝ))) := by
  rfl

theorem cwDist_eq (n : ℕ) (u v : Fin (2 * n)) :
    cwDist n u v = (v.val + 2 * n - u.val) % (2 * n) := by
  rfl

theorem cyclicGapDist_eq (n : ℕ) (u v : Fin (2 * n)) :
    cyclicGapDist n u v = min (cwDist n u v) (cwDist n v u) := by
  rfl

theorem circleArcDist_eq (n : ℕ) (u v : Fin (2 * n)) :
    circleArcDist n u v = cyclicGapDist n u v + 1 := by
  rfl

theorem isMinBichromaticCircleTour_iff (C : ChunkedCircle) (tour : List (Fin (2 * C.n))) :
    IsMinBichromaticCircleTour C tour ↔
      IsBichromaticCircleTour C tour ∧
        ∀ tour' : List (Fin (2 * C.n)), IsBichromaticCircleTour C tour' →
          cycleCost (circleArcDist C.n) tour ≤ cycleCost (circleArcDist C.n) tour' := by
  rfl

theorem circleTourM_of_even (C : ChunkedCircle) (h : Even C.k) :
    circleTourM C = evenCircleTourM C := by
  have hm : C.k % 2 = 0 := Nat.even_iff.mp h
  simp [circleTourM, hm]

theorem circleTourM_of_odd (C : ChunkedCircle) (h : Odd C.k) :
    circleTourM C = oddCircleTourM C := by
  have hm : C.k % 2 ≠ 0 := by have := Nat.odd_iff.mp h; omega
  simp [circleTourM, hm]

end

end Papers.arxiv_1911_08924
