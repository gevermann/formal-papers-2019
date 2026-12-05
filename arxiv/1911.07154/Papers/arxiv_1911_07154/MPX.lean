module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yasamin Nazari, "Sparse Hopsets in
   Congested Clique", arXiv:1911.07154, https://arxiv.org/abs/1911.07154. Original paper
   copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Exponential
public import Papers.arxiv_1911_07154.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# MPX Low-Diameter Decompositions and Bucketed PRAM Execution

This module formalizes the continuous-radius MPX low-diameter decomposition results of Section 4
(`PRAM_MPX` and `MPX_padded`) in Yasamin Nazari, *Sparse Hopsets in Congested Clique*
(`arXiv:1911.07154`, `main.tex:189-199`).

## Main results

* `mpxCluster_strongDiamLe`: deterministic strong diameter bound `2 * r c` on every MPX cluster.
* `mpx_padding_property`: Lemma `MPX_padded` (`main.tex:195-199`), proved via Fubini's theorem and
  memorylessness of `ProbabilityTheory.expMeasure α`.
* `pram_mpx_ldd`: Theorem `PRAM_MPX` (`main.tex:189-191`), proving strong cluster diameter
  `O(α⁻¹ log n)` and explicit bucketed PRAM wave execution with depth `O(α⁻¹ log n)` w.h.p. and
  total work `O(m + n)`.
-/

public section

open scoped ENNReal BigOperators

namespace Papers.arxiv_1911_07154

universe u

/-! ### Section 4: MPX Low-Diameter Decomposition (`PRAM_MPX` & `MPX_padded`, `main.tex:189-199`) -/

/-- Shifted distance `d_G(u, v) - r_v` evaluated as `r_v - d_G(u, v)` (`main.tex:193`), returning
`0` if unreachable (only compared among vertices in `u`'s connected component). -/
@[expose]
noncomputable def mpxScore {V : Type u} (G : SimpleGraph V) (w : Sym2 V → ℝ)
    (r : V → ℝ) (u v : V) : ℝ :=
  r v - SimpleGraph.vertexDist G w u v

/-- Evaluation of `mpxScore` as radius minus graph distance. -/
theorem mpxScore_eq_sub {V : Type u} (G : SimpleGraph V) (w : Sym2 V → ℝ)
    (r : V → ℝ) (u v : V) :
    mpxScore G w r u v = r v - SimpleGraph.vertexDist G w u v :=
  rfl

/-- Deterministic cluster center chosen by vertex `u` in `LDD(α)` (`main.tex:193`): maximizes
`r_v - d_G(u, v)` over vertices `v` reachable from `u`, breaking ties by largest `v` in a
fixed linear order on `V`. -/
noncomputable def mpxCenter {V : Type u} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) (w : Sym2 V → ℝ) (r : V → ℝ) (u : V) : V := by
  classical
  let comp : Finset V := Finset.univ.filter fun v ↦ G.Reachable u v
  have hne : comp.Nonempty := ⟨u, by simp [comp]⟩
  let best : ℝ := (comp.image fun v ↦ mpxScore G w r u v).max' (hne.image _)
  let tied : Finset V := comp.filter fun v ↦ mpxScore G w r u v = best
  have htied : tied.Nonempty := by
    have hmem := Finset.max'_mem (comp.image fun v ↦ mpxScore G w r u v) (hne.image _)
    rcases Finset.mem_image.mp hmem with ⟨v, hv, hveq⟩
    exact ⟨v, Finset.mem_filter.mpr ⟨hv, hveq⟩⟩
  exact tied.max' htied

/-- The MPX cluster centered at `c`: all vertices `u` whose chosen center is `c`. -/
@[expose]
def mpxCluster {V : Type u} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) (w : Sym2 V → ℝ) (r : V → ℝ) (c : V) : Set V :=
  { u | mpxCenter G w r u = c }

/-- Membership characterization for an MPX cluster. -/
theorem mem_mpxCluster_iff {V : Type u} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) (w : Sym2 V → ℝ) (r : V → ℝ) (c u : V) :
    u ∈ mpxCluster G w r c ↔ mpxCenter G w r u = c :=
  Iff.rfl

/-- The MPX center chosen by `u` is always reachable from `u`. -/
theorem mpxCenter_mem_reachable {V : Type u} [Fintype V] [LinearOrder V]
    {G : SimpleGraph V} {w : Sym2 V → ℝ} {r : V → ℝ} (u : V) :
    G.Reachable u (mpxCenter G w r u) := by
  classical
  let comp : Finset V := Finset.univ.filter fun v ↦ G.Reachable u v
  have hne : comp.Nonempty := ⟨u, by simp [comp]⟩
  let best : ℝ := (comp.image fun v ↦ mpxScore G w r u v).max' (hne.image _)
  let tied : Finset V := comp.filter fun v ↦ mpxScore G w r u v = best
  have htied : tied.Nonempty := by
    have hmem := Finset.max'_mem (comp.image fun v ↦ mpxScore G w r u v) (hne.image _)
    rcases Finset.mem_image.mp hmem with ⟨v, hv, hveq⟩
    exact ⟨v, Finset.mem_filter.mpr ⟨hv, hveq⟩⟩
  have hmem : mpxCenter G w r u ∈ tied := Finset.max'_mem tied htied
  exact (Finset.mem_filter.mp (Finset.mem_filter.mp hmem).1).2

/-- Optimality and tie-breaking characterization of `mpxCenter`: for every reachable vertex `v`,
either `mpxScore u v < mpxScore u (mpxCenter u)` or scores tie and `v ≤ mpxCenter u`. -/
theorem mpxCenter_spec {V : Type u} [Fintype V] [LinearOrder V]
    {G : SimpleGraph V} {w : Sym2 V → ℝ} {r : V → ℝ} (u : V) :
    ∀ v : V, G.Reachable u v →
      mpxScore G w r u v < mpxScore G w r u (mpxCenter G w r u) ∨
      (mpxScore G w r u v = mpxScore G w r u (mpxCenter G w r u) ∧ v ≤ mpxCenter G w r u) := by
  classical
  intro v hv
  let comp : Finset V := Finset.univ.filter fun x ↦ G.Reachable u x
  have hne : comp.Nonempty := ⟨u, by simp [comp]⟩
  let best : ℝ := (comp.image fun x ↦ mpxScore G w r u x).max' (hne.image _)
  let tied : Finset V := comp.filter fun x ↦ mpxScore G w r u x = best
  have htied : tied.Nonempty := by
    have hmem := Finset.max'_mem (comp.image fun x ↦ mpxScore G w r u x) (hne.image _)
    rcases Finset.mem_image.mp hmem with ⟨x, hx, hxeq⟩
    exact ⟨x, Finset.mem_filter.mpr ⟨hx, hxeq⟩⟩
  have hcmem : mpxCenter G w r u ∈ tied := Finset.max'_mem tied htied
  have hcbest : mpxScore G w r u (mpxCenter G w r u) = best := (Finset.mem_filter.mp hcmem).2
  have hvcomp : v ∈ comp := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
  have hvle : mpxScore G w r u v ≤ best :=
    Finset.le_max' (comp.image fun x ↦ mpxScore G w r u x) _
      (Finset.mem_image.mpr ⟨v, hvcomp, rfl⟩)
  rw [hcbest]
  rcases lt_or_eq_of_le hvle with hlt | heq
  · exact Or.inl hlt
  · refine Or.inr ⟨heq, ?_⟩
    exact Finset.le_max' tied v (Finset.mem_filter.mpr ⟨hvcomp, heq⟩)

/-- If a reachable vertex `c` strictly maximizes `mpxScore u`, then `mpxCenter u = c`. -/
theorem mpxCenter_eq_of_strict {V : Type u} [Fintype V] [LinearOrder V]
    {G : SimpleGraph V} {w : Sym2 V → ℝ} {r : V → ℝ} {u c : V}
    (hc : G.Reachable u c)
    (hstrict : ∀ v : V, G.Reachable u v → v ≠ c → mpxScore G w r u v < mpxScore G w r u c) :
    mpxCenter G w r u = c := by
  by_contra hne
  have hreach := mpxCenter_mem_reachable (G := G) (w := w) (r := r) u
  have h1 := hstrict (mpxCenter G w r u) hreach hne
  rcases mpxCenter_spec (G := G) (w := w) (r := r) u c hc with h2 | ⟨h2, _⟩
  · linarith
  · linarith

/-- **Strong diameter property of MPX LDD** (`main.tex:193`):
If `r_v ≥ 0` for all `v` and edge weights are nonnegative, then every cluster `mpxCluster G w r c`
has **strong** diameter at most `2 * r c` (every shortest path from `c` to any `u ∈ cluster c`
stays completely inside `cluster c`). -/
theorem mpxCluster_strongDiamLe {V : Type u} [Fintype V] [LinearOrder V]
    {G : SimpleGraph V} {w : Sym2 V → ℝ}
    (hw : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w s(a, b))
    {r : V → ℝ} (hr : ∀ v : V, 0 ≤ r v) (c : V) :
    strongDiamLe G w (mpxCluster G w r c) (2 * r c) := by
  classical
  have hc_of_mem : ∀ u : V, u ∈ mpxCluster G w r c → c ∈ mpxCluster G w r c := by
    intro u hu
    have hreach_uc : G.Reachable u c := hu ▸ mpxCenter_mem_reachable u
    have hspec_u := mpxCenter_spec (G := G) (w := w) (r := r) u
    rw [show mpxCenter G w r u = c from hu] at hspec_u
    by_contra hnc
    have hcc_reach := mpxCenter_mem_reachable (G := G) (w := w) (r := r) c
    set c' := mpxCenter G w r c
    have hreach_uc' : G.Reachable u c' := hreach_uc.trans hcc_reach
    have htri := SimpleGraph.vertexDist_triangle hw hreach_uc hcc_reach
    have hself := SimpleGraph.vertexDist_self hw c
    have hspec_c := mpxCenter_spec (G := G) (w := w) (r := r) c c (SimpleGraph.Reachable.refl c)
    rcases hspec_c with hlt | ⟨heq, hle⟩
    · have : mpxScore G w r u c < mpxScore G w r u c' := by
        simp only [mpxScore, hself, sub_zero] at hlt ⊢; linarith
      rcases hspec_u c' hreach_uc' with h1 | ⟨h1, _⟩ <;> linarith
    · have hge : mpxScore G w r u c ≤ mpxScore G w r u c' := by
        simp only [mpxScore, hself, sub_zero] at heq ⊢; linarith
      rcases hspec_u c' hreach_uc' with h1 | ⟨h1, h2⟩
      · linarith
      · exact hnc (le_antisymm h2 hle)
  have hprefix : ∀ (u : V) (hu : u ∈ mpxCluster G w r c),
      graphDist (G.induce (mpxCluster G w r c)) (inducedWeight w) ⟨u, hu⟩
        ⟨c, hc_of_mem u hu⟩ ≤ ENNReal.ofReal (r c) := by
    intro u hu
    have hreach_uc : G.Reachable u c := hu ▸ mpxCenter_mem_reachable u
    obtain ⟨p, -, hp_len⟩ := SimpleGraph.exists_isPath_walkLength_eq_vertexDist hw hreach_uc
    -- Every vertex `z` on shortest path `p` from `u` to `c` also belongs to `mpxCluster G w r c`.
    have hmem_p : ∀ z ∈ p.support, z ∈ mpxCluster G w r c := by
      intro z hz
      have hp_split := SimpleGraph.Walk.take_spec p hz
      have hlen_split : SimpleGraph.walkLength w (p.takeUntil z hz) +
          SimpleGraph.walkLength w (p.dropUntil z hz) = SimpleGraph.vertexDist G w u c := by
        rw [← SimpleGraph.walkLength_append, hp_split, hp_len]
      have hreach_uz : G.Reachable u z := ⟨p.takeUntil z hz⟩
      have hreach_zc : G.Reachable z c := ⟨p.dropUntil z hz⟩
      have hduz : SimpleGraph.vertexDist G w u z ≤ SimpleGraph.walkLength w (p.takeUntil z hz) :=
        SimpleGraph.vertexDist_le hw _
      have hdzc : SimpleGraph.vertexDist G w z c ≤ SimpleGraph.walkLength w (p.dropUntil z hz) :=
        SimpleGraph.vertexDist_le hw _
      have htri_uc : SimpleGraph.vertexDist G w u c ≤
          SimpleGraph.vertexDist G w u z + SimpleGraph.vertexDist G w z c :=
        SimpleGraph.vertexDist_triangle hw hreach_uz hreach_zc
      have hadd_eq : SimpleGraph.vertexDist G w u z + SimpleGraph.vertexDist G w z c =
          SimpleGraph.vertexDist G w u c := by linarith
      -- Show `mpxCenter G w r z = c`.
      have hspec_u := mpxCenter_spec (G := G) (w := w) (r := r) u
      rw [show mpxCenter G w r u = c from hu] at hspec_u
      by_contra hnz
      set c' := mpxCenter G w r z
      have hc'ne : c' ≠ c := hnz
      have hreach_zc' : G.Reachable z c' := mpxCenter_mem_reachable z
      have hreach_uc' : G.Reachable u c' := hreach_uz.trans hreach_zc'
      have htri_uc' : SimpleGraph.vertexDist G w u c' ≤
          SimpleGraph.vertexDist G w u z + SimpleGraph.vertexDist G w z c' :=
        SimpleGraph.vertexDist_triangle hw hreach_uz hreach_zc'
      have hspec_z := mpxCenter_spec (G := G) (w := w) (r := r) z c hreach_zc
      rcases hspec_z with hlt | ⟨heq, hle⟩
      · have : mpxScore G w r u c < mpxScore G w r u c' := by
          simp only [mpxScore] at hlt ⊢; linarith
        rcases hspec_u c' hreach_uc' with h1 | ⟨h1, _⟩ <;> linarith
      · have hge : mpxScore G w r u c ≤ mpxScore G w r u c' := by
          simp only [mpxScore] at heq ⊢; linarith
        rcases hspec_u c' hreach_uc' with h1 | ⟨h1, h2⟩
        · linarith
        · exact hc'ne (le_antisymm h2 hle)
    let q : (G.induce (mpxCluster G w r c)).Walk ⟨u, hu⟩ ⟨c, hc_of_mem u hu⟩ :=
      p.induce (mpxCluster G w r c) hmem_p
    have hq_len_aux : ∀ {a b : V} (r_walk : G.Walk a b)
        (hm : ∀ z ∈ r_walk.support, z ∈ mpxCluster G w r c),
        SimpleGraph.walkLength (inducedWeight w) (r_walk.induce (mpxCluster G w r c) hm) =
          SimpleGraph.walkLength w r_walk := by
      intro a b r_walk
      induction r_walk with
      | nil => intro _; simp
      | cons _ rest ih =>
        intro hm
        simp only [SimpleGraph.Walk.induce, SimpleGraph.walkLength_cons, inducedWeight_mk]
        rw [ih (fun z hz ↦ hm z (List.mem_cons_of_mem _ hz))]
    have hq_len : SimpleGraph.walkLength (inducedWeight w) q = SimpleGraph.walkLength w p :=
      hq_len_aux p hmem_p
    have hdist_le : SimpleGraph.vertexDist G w u c ≤ r c := by
      have hspec_u := mpxCenter_spec (G := G) (w := w) (r := r) u u (SimpleGraph.Reachable.refl u)
      rw [show mpxCenter G w r u = c from hu] at hspec_u
      have hself : SimpleGraph.vertexDist G w u u = 0 := SimpleGraph.vertexDist_self hw u
      have hge : mpxScore G w r u u ≤ mpxScore G w r u c := by
        rcases hspec_u with h1 | ⟨h1, _⟩ <;> linarith
      simp only [mpxScore, hself, sub_zero] at hge
      linarith [hr u]
    refine (graphDist_le_of_walk q).trans ?_
    rw [hq_len, hp_len]
    exact ENNReal.ofReal_le_ofReal hdist_le
  intro u hu v hv
  have hc_mem : c ∈ mpxCluster G w r c := hc_of_mem u hu
  have h1 := hprefix u hu
  have h2 := hprefix v hv
  have hwnn_ind : ∀ ⦃a b : mpxCluster G w r c⦄,
      (G.induce (mpxCluster G w r c)).Adj a b → 0 ≤ inducedWeight w s(a, b) :=
    fun a b hab ↦ by rw [inducedWeight_mk]; exact hw hab
  calc graphDist (G.induce (mpxCluster G w r c)) (inducedWeight w) ⟨u, hu⟩ ⟨v, hv⟩
      ≤ graphDist (G.induce (mpxCluster G w r c)) (inducedWeight w) ⟨u, hu⟩ ⟨c, hc_mem⟩ +
        graphDist (G.induce (mpxCluster G w r c)) (inducedWeight w) ⟨c, hc_mem⟩ ⟨v, hv⟩ :=
        graphDist_triangle hwnn_ind _ _ _
    _ = graphDist (G.induce (mpxCluster G w r c)) (inducedWeight w) ⟨u, hu⟩ ⟨c, hc_mem⟩ +
        graphDist (G.induce (mpxCluster G w r c)) (inducedWeight w) ⟨v, hv⟩ ⟨c, hc_mem⟩ := by
        rw [graphDist_comm (G.induce (mpxCluster G w r c)) (inducedWeight w) ⟨c, hc_mem⟩ ⟨v, hv⟩]
    _ ≤ ENNReal.ofReal (r c) + ENNReal.ofReal (r c) := add_le_add h1 h2
    _ = ENNReal.ofReal (2 * r c) := by
        rw [← ENNReal.ofReal_add (hr c) (hr c), two_mul]

/-- Memorylessness lower bound for `ProbabilityTheory.expMeasure`: for any `α > 0`, `δ ≥ 0`,
and arbitrary real threshold `t`, `Exp(α)(Ioi (t + δ)) ≥ exp(-α δ) · Exp(α)(Ioi t)`. -/
private theorem expMeasure_Ioi_add_ge {α δ : ℝ} (hα : 0 < α) (hδ : 0 ≤ δ) (t : ℝ) :
    ENNReal.ofReal (Real.exp (-(α * δ))) * ProbabilityTheory.expMeasure α (Set.Ioi t) ≤
      ProbabilityTheory.expMeasure α (Set.Ioi (t + δ)) := by
  rw [TauCeti.Probability.measure_Ioi_expMeasure hα,
    TauCeti.Probability.measure_Ioi_expMeasure hα]
  split_ifs with ht htd htd
  · rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    exact ENNReal.ofReal_le_ofReal (le_of_eq (congrArg Real.exp (by ring)))
  · linarith
  · rw [ENNReal.ofReal_one, mul_one]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by nlinarith))
  · rw [ENNReal.ofReal_one, mul_one, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr (by nlinarith))

/-- Product measure of i.i.d. `Exp(α)` radii over vertex set `V`. -/
noncomputable def mpxMeasure (V : Type u) [Fintype V] (α : ℝ) : MeasureTheory.Measure (V → ℝ) :=
  MeasureTheory.Measure.pi fun _ : V ↦ ProbabilityTheory.expMeasure α

/-- **Lemma `MPX_padded` (Padding property)** (`main.tex:195-199`, Miller–Peng–Xu 2013/2015):
Under i.i.d. `r_v ~ Exp(α)` (`α > 0`), for every vertex `u : V` and radius `ρ ≥ 0`, the
probability that `B(u, ρ)` is fully contained in a single cluster of `LDD(α)` is at least
`exp(-2 ρ α)`. -/
theorem mpx_padding_property {V : Type u} [Fintype V] [LinearOrder V]
    {G : SimpleGraph V} {w : Sym2 V → ℝ}
    (hw : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w s(a, b))
    {α ρ : ℝ} (hα : 0 < α) (hρ : 0 ≤ ρ) (u : V) :
    ENNReal.ofReal (Real.exp (-(2 * ρ * α))) ≤
      mpxMeasure V α { r : V → ℝ | ∃ c : V, ball G w u ρ ⊆ mpxCluster G w r c } := by
  classical
  have : MeasureTheory.IsProbabilityMeasure (ProbabilityTheory.expMeasure α) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure hα
  have : MeasureTheory.IsProbabilityMeasure (mpxMeasure V α) := by
    unfold mpxMeasure; infer_instance
  let comp : Finset V := Finset.univ.filter fun v ↦ G.Reachable u v
  let d : V → ℝ := fun v ↦ SimpleGraph.vertexDist G w u v
  let E : V → Set (V → ℝ) := fun v ↦
    { r | ∀ x ∈ comp, x ≠ v → r x - d x < r v - d v }
  let F : V → Set (V → ℝ) := fun v ↦
    { r | ∀ x ∈ comp, x ≠ v → r x - d x + 2 * ρ < r v - d v }
  -- Step 1: `r ∈ F v` implies `ball G w u ρ ⊆ mpxCluster G w r v`.
  have hF_sub : ∀ v ∈ comp, F v ⊆ { r | ∃ c : V, ball G w u ρ ⊆ mpxCluster G w r c } := by
    intro v hv r hr
    refine ⟨v, fun z hz ↦ ?_⟩
    have hreach_uz : G.Reachable u z := by
      by_contra hnr
      have htop := graphDist_eq_top_of_not_reachable (w := w) hnr
      rw [mem_ball_iff, htop] at hz
      exact ENNReal.ofReal_ne_top (top_le_iff.mp hz)
    have hdz_le : SimpleGraph.vertexDist G w u z ≤ ρ := by
      rw [mem_ball_iff, graphDist_eq_ofReal_vertexDist hw hreach_uz] at hz
      exact (ENNReal.ofReal_le_ofReal_iff hρ).mp hz
    have hreach_uv : G.Reachable u v := (Finset.mem_filter.mp hv).2
    have hreach_zv : G.Reachable z v := hreach_uz.symm.trans hreach_uv
    refine mpxCenter_eq_of_strict hreach_zv fun x hzx hxv ↦ ?_
    have hreach_ux : G.Reachable u x := hreach_uz.trans hzx
    have hx_comp : x ∈ comp := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hreach_ux⟩
    have hgap := hr x hx_comp hxv
    have htri1 : SimpleGraph.vertexDist G w z v ≤
        SimpleGraph.vertexDist G w z u + SimpleGraph.vertexDist G w u v :=
      SimpleGraph.vertexDist_triangle hw hreach_uz.symm hreach_uv
    have htri2 : SimpleGraph.vertexDist G w u x ≤
        SimpleGraph.vertexDist G w u z + SimpleGraph.vertexDist G w z x :=
      SimpleGraph.vertexDist_triangle hw hreach_uz hzx
    rw [SimpleGraph.vertexDist_comm (G := G) (w := w) z u] at htri1
    simp only [mpxScore]
    dsimp only [d] at hgap
    linarith
  -- Step 2: Measurability of `E v` and `F v`, and pairwise disjointness of `F v` / `E v`.
  have hmeas_E : ∀ v : V, MeasurableSet (E v) := by
    intro v
    have : E v = ⋂ x ∈ comp, ⋂ (_ : x ≠ v), { r : V → ℝ | r x - d x < r v - d v } := by
      ext r; simp [E]
    rw [this]
    refine MeasurableSet.biInter comp.countable_toSet fun x _ ↦
      MeasurableSet.iInter fun _ ↦ ?_
    exact measurableSet_lt ((measurable_pi_apply x).sub measurable_const)
      ((measurable_pi_apply v).sub measurable_const)
  have hmeas_F : ∀ v : V, MeasurableSet (F v) := by
    intro v
    have : F v = ⋂ x ∈ comp, ⋂ (_ : x ≠ v),
        { r : V → ℝ | r x - d x + 2 * ρ < r v - d v } := by
      ext r; simp [F]
    rw [this]
    refine MeasurableSet.biInter comp.countable_toSet fun x _ ↦
      MeasurableSet.iInter fun _ ↦ ?_
    exact measurableSet_lt (((measurable_pi_apply x).sub measurable_const).add measurable_const)
      ((measurable_pi_apply v).sub measurable_const)
  have hdisj_F : (comp : Set V).PairwiseDisjoint F := by
    intro v₁ _ v₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro r h1 h2
    have hlt1 := h1 v₂ (by assumption) hne.symm
    have hlt2 := h2 v₁ (by assumption) hne
    linarith
  -- Step 3: Splitting coordinate `v` at `0 : Fin (n + 1)` via `eV_v`.
  have hcard_pos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨u⟩
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hcard_pos.ne'
  let eV0 : V ≃ Fin (n + 1) := Fintype.equivFinOfCardEq hn
  let ν : MeasureTheory.Measure (Fin n → ℝ) :=
    MeasureTheory.Measure.pi fun _ : Fin n ↦ ProbabilityTheory.expMeasure α
  have hsplit : ∀ v : V, ∃ (e : V ≃ Fin (n + 1)) (eqv : (V → ℝ) ≃ᵐ ℝ × (Fin n → ℝ)),
      e v = 0 ∧
      MeasureTheory.MeasurePreserving eqv (mpxMeasure V α)
        ((ProbabilityTheory.expMeasure α).prod ν) ∧
      (∀ r : V → ℝ, (eqv r).1 = r v) ∧
      (∀ (r : V → ℝ) (k : Fin n), (eqv r).2 k = r (e.symm k.succ)) := by
    intro v
    let e : V ≃ Fin (n + 1) := eV0.trans (Equiv.swap (eV0 v) 0)
    have hev : e v = 0 := by simp [e]
    let eqv : (V → ℝ) ≃ᵐ ℝ × (Fin n → ℝ) :=
      (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e).trans
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0)
    have hmp_e : MeasureTheory.MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e)
        (mpxMeasure V α) (MeasureTheory.Measure.pi fun _ : Fin (n + 1) ↦
          ProbabilityTheory.expMeasure α) := by
      unfold mpxMeasure
      exact MeasureTheory.measurePreserving_piCongrLeft (fun _ ↦ ProbabilityTheory.expMeasure α) e
    have hmp : MeasureTheory.MeasurePreserving eqv (mpxMeasure V α)
        ((ProbabilityTheory.expMeasure α).prod ν) :=
      (MeasureTheory.measurePreserving_piFinSuccAbove
        (fun _ : Fin (n + 1) ↦ ProbabilityTheory.expMeasure α) 0).comp hmp_e
    refine ⟨e, eqv, hev, hmp, fun r ↦ ?_, fun r k ↦ ?_⟩
    · simp only [eqv, MeasurableEquiv.trans_apply, MeasurableEquiv.piFinSuccAbove_apply]
      rw [← hev]
      exact MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ ↦ ℝ) e r v
    · change (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e r) ((0 : Fin (n + 1)).succAbove k) =
        r (e.symm k.succ)
      have hkey : (0 : Fin (n + 1)).succAbove k = e (e.symm k.succ) := by
        rw [Fin.succAbove_zero, e.apply_symm_apply]
      rw [hkey]
      exact MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ ↦ ℝ) e r (e.symm k.succ)
  -- Step 4: Memorylessness per coordinate `v ∈ comp`: `exp(-2ρα) * μ(E v) ≤ μ(F v)`.
  have hmem_coord : ∀ v ∈ comp,
      ENNReal.ofReal (Real.exp (-(2 * ρ * α))) * mpxMeasure V α (E v) ≤
        mpxMeasure V α (F v) := by
    intro v hv
    obtain ⟨e, eqv, hev, hmp, hfst, hsnd⟩ := hsplit v
    let restIdx : Finset (Fin n) := Finset.univ.filter fun k ↦ e.symm k.succ ∈ comp
    by_cases hrest : restIdx.Nonempty
    · let thresh : (Fin n → ℝ) → ℝ := fun y ↦
        (restIdx.image fun k ↦ y k - d (e.symm k.succ)).max' (hrest.image _) + d v
      have hE_eq : eqv ⁻¹' { z : ℝ × (Fin n → ℝ) | thresh z.2 < z.1 } = E v := by
        ext r
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, thresh, hfst, E]
        rw [← lt_sub_iff_add_lt, Finset.max'_lt_iff]
        constructor
        · intro h x hx hxv
          have hne0 : e x ≠ 0 := fun h0 ↦ hxv (e.injective (h0.trans hev.symm))
          obtain ⟨k, hk⟩ := Fin.exists_succ_eq.mpr hne0
          have hkx : e.symm k.succ = x := by rw [hk, e.symm_apply_apply]
          have hk_mem : k ∈ restIdx := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkx.symm ▸ hx⟩
          have hlt := h _ (Finset.mem_image.mpr ⟨k, hk_mem, rfl⟩)
          rwa [hsnd r k, hkx] at hlt
        · intro h a ha
          rcases Finset.mem_image.mp ha with ⟨k, hk, rfl⟩
          have hx_comp : e.symm k.succ ∈ comp := (Finset.mem_filter.mp hk).2
          have hne : e.symm k.succ ≠ v := by
            intro heq
            have : k.succ = 0 := by rw [← e.apply_symm_apply k.succ, heq, hev]
            exact Fin.succ_ne_zero k this
          rw [hsnd r k]
          exact h (e.symm k.succ) hx_comp hne
      have hF_eq : eqv ⁻¹' { z : ℝ × (Fin n → ℝ) | thresh z.2 + 2 * ρ < z.1 } = F v := by
        ext r
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, thresh, hfst, F]
        constructor
        · intro h x hx hxv
          have hne0 : e x ≠ 0 := fun h0 ↦ hxv (e.injective (h0.trans hev.symm))
          obtain ⟨k, hk⟩ := Fin.exists_succ_eq.mpr hne0
          have hkx : e.symm k.succ = x := by rw [hk, e.symm_apply_apply]
          have hk_mem : k ∈ restIdx := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkx.symm ▸ hx⟩
          have hle := Finset.le_max'
            (restIdx.image fun j ↦ (eqv r).2 j - d (e.symm j.succ))
            ((eqv r).2 k - d (e.symm k.succ))
            (Finset.mem_image.mpr ⟨k, hk_mem, rfl⟩)
          have hkx_eq : (eqv r).2 k - d (e.symm k.succ) = r x - d x := by rw [hsnd r k, hkx]
          linarith
        · intro h
          have hlt : (restIdx.image fun k ↦ (eqv r).2 k - d (e.symm k.succ)).max'
              (hrest.image _) < r v - d v - 2 * ρ := by
            rw [Finset.max'_lt_iff]
            intro a ha
            rcases Finset.mem_image.mp ha with ⟨k, hk, rfl⟩
            have hx_comp : e.symm k.succ ∈ comp := (Finset.mem_filter.mp hk).2
            have hne : e.symm k.succ ≠ v := by
              intro heq
              have : k.succ = 0 := by rw [← e.apply_symm_apply k.succ, heq, hev]
              exact Fin.succ_ne_zero k this
            rw [hsnd r k]
            linarith [h (e.symm k.succ) hx_comp hne]
          linarith
      have hmeas_max : ∀ (s : Finset (Fin n)) (hs : s.Nonempty) (f : Fin n → (Fin n → ℝ) → ℝ),
          (∀ k ∈ s, Measurable (f k)) →
          Measurable (fun y ↦ (s.image (fun k ↦ f k y)).max' (hs.image _)) := by
        intro s
        induction s using Finset.induction_on with
        | empty => intro hs; exact (Finset.not_nonempty_empty hs).elim
        | @insert a s ha ih =>
          intro _ f hf
          by_cases hs : s.Nonempty
          · have hfun : (fun y ↦ ((insert a s).image (fun k ↦ f k y)).max'
                ((Finset.insert_nonempty a s).image _)) =
                fun y ↦ max (f a y) ((s.image (fun k ↦ f k y)).max' (hs.image _)) := by
              funext y
              refine le_antisymm ?_ ?_
              · rw [Finset.max'_le_iff]
                intro z hz
                rcases Finset.mem_image.mp hz with ⟨k, hk, rfl⟩
                rcases Finset.mem_insert.mp hk with rfl | hks
                · exact le_max_left _ _
                · exact (Finset.le_max' (s.image fun k ↦ f k y) (f k y)
                    (Finset.mem_image.mpr ⟨k, hks, rfl⟩)).trans (le_max_right _ _)
              · refine max_le ?_ ?_
                · exact Finset.le_max' ((insert a s).image fun k ↦ f k y) (f a y)
                    (Finset.mem_image.mpr ⟨a, Finset.mem_insert_self a s, rfl⟩)
                · rw [Finset.max'_le_iff]
                  intro z hz
                  rcases Finset.mem_image.mp hz with ⟨k, hk, rfl⟩
                  exact Finset.le_max' ((insert a s).image fun k ↦ f k y) (f k y)
                    (Finset.mem_image.mpr ⟨k, Finset.mem_insert_of_mem hk, rfl⟩)
            rw [hfun]
            exact (hf a (Finset.mem_insert_self a s)).max
              (ih hs f fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))
          · have hse : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
            subst hse
            have hfun : (fun y ↦ ((insert a (∅ : Finset (Fin n))).image (fun k ↦ f k y)).max'
                ((Finset.insert_nonempty a ∅).image _)) = f a := by
              funext y
              change (({a} : Finset (Fin n)).image (fun k ↦ f k y)).max' _ = f a y
              simp
            rw [hfun]
            exact hf a (Finset.mem_insert_self a ∅)
      have hmeas_thresh : Measurable thresh :=
        (hmeas_max restIdx hrest (fun k y ↦ y k - d (e.symm k.succ))
          fun k _ ↦ (measurable_pi_apply k).sub measurable_const).add measurable_const
      have hmeas_SE : MeasurableSet { z : ℝ × (Fin n → ℝ) | thresh z.2 < z.1 } :=
        measurableSet_lt (hmeas_thresh.comp measurable_snd) measurable_fst
      have hmeas_SF : MeasurableSet { z : ℝ × (Fin n → ℝ) | thresh z.2 + 2 * ρ < z.1 } :=
        measurableSet_lt ((hmeas_thresh.comp measurable_snd).add measurable_const) measurable_fst
      have hμE : mpxMeasure V α (E v) =
          ∫⁻ y, ProbabilityTheory.expMeasure α (Set.Ioi (thresh y)) ∂ν := by
        rw [← hE_eq, hmp.measure_preimage hmeas_SE.nullMeasurableSet,
          MeasureTheory.Measure.prod_apply_symm hmeas_SE]
        rfl
      have hμF : mpxMeasure V α (F v) =
          ∫⁻ y, ProbabilityTheory.expMeasure α (Set.Ioi (thresh y + 2 * ρ)) ∂ν := by
        rw [← hF_eq, hmp.measure_preimage hmeas_SF.nullMeasurableSet,
          MeasureTheory.Measure.prod_apply_symm hmeas_SF]
        rfl
      rw [hμE, hμF, ← MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine MeasureTheory.lintegral_mono fun y ↦ ?_
      have hcomm : 2 * ρ * α = α * (2 * ρ) := by ring
      rw [hcomm]
      exact expMeasure_Ioi_add_ge hα (by linarith) (thresh y)
    · -- `restIdx = ∅`, so `F v = univ`
      have hrest_empty : restIdx = ∅ := Finset.not_nonempty_iff_eq_empty.mp hrest
      have hF_univ : F v = Set.univ := by
        ext r; simp only [Set.mem_univ, iff_true, F]
        intro x hx hxv
        have hne0 : e x ≠ 0 := fun h0 ↦ hxv (e.injective (h0.trans hev.symm))
        obtain ⟨k, hk⟩ := Fin.exists_succ_eq.mpr hne0
        have hkx : e.symm k.succ = x := by rw [hk, e.symm_apply_apply]
        have hk_mem : k ∈ restIdx := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkx.symm ▸ hx⟩
        simp [hrest_empty] at hk_mem
      rw [hF_univ, MeasureTheory.measure_univ]
      have hle1 : mpxMeasure V α (E v) ≤ 1 := MeasureTheory.prob_le_one
      have hexp1 : ENNReal.ofReal (Real.exp (-(2 * ρ * α))) ≤ 1 :=
        ENNReal.ofReal_le_one.mpr (Real.exp_le_one_iff.mpr (by nlinarith))
      calc ENNReal.ofReal (Real.exp (-(2 * ρ * α))) * mpxMeasure V α (E v)
          ≤ 1 * 1 := mul_le_mul' hexp1 hle1
        _ = 1 := one_mul 1
  -- Step 5: Ties between distinct vertices in `comp` have measure `0`.
  have htie_null : ∀ v ∈ comp, ∀ w ∈ comp, v ≠ w →
      mpxMeasure V α { r : V → ℝ | r v - d v = r w - d w } = 0 := by
    intro v _ w _ hvw
    obtain ⟨e, eqv, hev, hmp, hfst, hsnd⟩ := hsplit v
    have hne0 : e w ≠ 0 := fun h0 ↦ hvw (e.injective (hev.trans h0.symm))
    obtain ⟨k, hk⟩ := Fin.exists_succ_eq.mpr hne0
    have hkw : e.symm k.succ = w := by rw [hk, e.symm_apply_apply]
    let S : Set (ℝ × (Fin n → ℝ)) := { z | z.1 = z.2 k - d w + d v }
    have hmeas_S : MeasurableSet S :=
      measurableSet_eq_fun measurable_fst
        (((measurable_pi_apply k).comp measurable_snd).sub measurable_const |>.add measurable_const)
    have hpre : eqv ⁻¹' S = { r : V → ℝ | r v - d v = r w - d w } := by
      ext r
      have h2 : (eqv r).2 k = r w := by rw [hsnd r k, hkw]
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, S, hfst, h2]
      constructor <;> intro h <;> linarith
    rw [← hpre, hmp.measure_preimage hmeas_S.nullMeasurableSet,
      MeasureTheory.Measure.prod_apply_symm hmeas_S]
    have hzero : ∀ y : Fin n → ℝ,
        ProbabilityTheory.expMeasure α ((fun x ↦ (x, y)) ⁻¹' S) = 0 := by
      intro y
      have hset : ((fun x ↦ (x, y)) ⁻¹' S) = {y k - d w + d v} := by
        ext x; simp [S]
      rw [hset]
      exact MeasureTheory.measure_singleton _
    simp only [hzero, MeasureTheory.lintegral_zero]
  -- Step 6: `⋃ v ∈ comp, E v` has full measure `1`.
  have hE_full : mpxMeasure V α (⋃ v ∈ comp, E v) = 1 := by
    let ties : Set (V → ℝ) :=
      ⋃ v ∈ (comp : Set V), ⋃ w ∈ (comp : Set V), ⋃ (_ : v ≠ w),
        { r : V → ℝ | r v - d v = r w - d w }
    have hties_zero : mpxMeasure V α ties = 0 := by
      dsimp only [ties]
      rw [MeasureTheory.measure_biUnion_null_iff comp.countable_toSet]
      intro v hv
      rw [MeasureTheory.measure_biUnion_null_iff comp.countable_toSet]
      intro w hw
      by_cases hvw : v = w
      · subst hvw; simp
      · simp [hvw, htie_null v hv w hw hvw]
    have hcompl_sub : (⋃ v ∈ comp, E v)ᶜ ⊆ ties := by
      intro r hr
      have hcomp_ne : comp.Nonempty := ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, .refl u⟩⟩
      obtain ⟨v, hv, hvmax⟩ := Finset.exists_max_image comp (fun x ↦ r x - d x) hcomp_ne
      have hnotE : r ∉ E v := fun h ↦ hr (Set.mem_biUnion hv h)
      simp only [E, Set.mem_ofPred_eq, not_forall, not_lt] at hnotE
      obtain ⟨w, hw, hne, hge⟩ := hnotE
      have heq : r v - d v = r w - d w := le_antisymm hge (hvmax w hw)
      exact Set.mem_biUnion hv (Set.mem_biUnion hw (Set.mem_iUnion.mpr ⟨hne.symm, heq⟩))
    have hmeas_U : MeasurableSet (⋃ v ∈ comp, E v) :=
      MeasurableSet.biUnion comp.countable_toSet fun v _ ↦ hmeas_E v
    have hcompl_zero : mpxMeasure V α (⋃ v ∈ comp, E v)ᶜ = 0 :=
      MeasureTheory.measure_mono_null hcompl_sub hties_zero
    have hadd := MeasureTheory.measure_add_measure_compl (μ := mpxMeasure V α) hmeas_U
    rw [hcompl_zero, add_zero, MeasureTheory.measure_univ] at hadd
    exact hadd
  -- Step 7: Combine disjoint sum over `F v` with union bound over `E v`.
  calc ENNReal.ofReal (Real.exp (-(2 * ρ * α)))
      = ENNReal.ofReal (Real.exp (-(2 * ρ * α))) * mpxMeasure V α (⋃ v ∈ comp, E v) := by
          rw [hE_full, mul_one]
    _ ≤ ENNReal.ofReal (Real.exp (-(2 * ρ * α))) * ∑ v ∈ comp, mpxMeasure V α (E v) := by
          gcongr
          exact MeasureTheory.measure_biUnion_finset_le comp E
    _ = ∑ v ∈ comp, ENNReal.ofReal (Real.exp (-(2 * ρ * α))) * mpxMeasure V α (E v) :=
          Finset.mul_sum _ _ _
    _ ≤ ∑ v ∈ comp, mpxMeasure V α (F v) :=
          Finset.sum_le_sum fun v hv ↦ hmem_coord v hv
    _ = mpxMeasure V α (⋃ v ∈ comp, F v) :=
          (MeasureTheory.measure_biUnion_finset hdisj_F fun v _ ↦ hmeas_F v).symm
    _ ≤ mpxMeasure V α { r : V → ℝ | ∃ c : V, ball G w u ρ ⊆ mpxCluster G w r c } :=
          MeasureTheory.measure_mono (Set.iUnion₂_subset hF_sub)

/-! ### Theorem `PRAM_MPX`: Bucketed Parallel Wave LDD (`main.tex:189-191`) -/

/-- State of the parallel bucketed MPX wave algorithm (`main.tex:189-191`) for edge weights `≥ 1`.
Each vertex `u` maintains its best known `(arrivalTime, center)` pair (minimizing `arrivalTime`,
breaking ties by largest `center` to match `mpxCenter`) and a `finalized` flag. -/
structure MPXPRAMState (V : Type u) where
  /-- Current earliest known arrival time `Rmax - (r_c - d(u, c))` at vertex `u`. -/
  arr : V → ℝ
  /-- Current winning cluster center `c` at vertex `u`. -/
  center : V → V
  /-- Whether vertex `u` has already finalized and relaxed its incident edges. -/
  finalized : V → Bool

/-- One parallel bucketed relaxation step of `PRAM_MPX` at discrete bucket `t : ℕ`: all
unfinalized vertices with `arr u < t + 1` finalize simultaneously and relax their incident edges.
Because every edge has weight `≥ 1`, no two vertices finalized in the same bucket `[t, t + 1)`
can relax each other into `[t, t + 1)`. -/
noncomputable def mpxPRAM (V : Type u) [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) (w : Sym2 V → ℝ) :
    PRAMAlgorithm (V → ℝ) (MPXPRAMState V) (V → V) where
  init r :=
    let Rmax : ℝ := if h : (Finset.univ : Finset V).Nonempty then
      (Finset.univ.image r).max' (h.image _) else 0
    { arr := fun u ↦ Rmax - r u
      center := fun u ↦ u
      finalized := fun _ ↦ false }
  step t st := by
    classical
    let active : V → Bool := fun u ↦ !st.finalized u && decide (st.arr u < (t + 1 : ℝ))
    let better : (ℝ × V) → (ℝ × V) → Bool := fun p q ↦
      decide (p.1 < q.1 ∨ (p.1 = q.1 ∧ q.2 < p.2))
    let relax : V → ℝ × V := fun v ↦
      let cands : Finset (ℝ × V) :=
        insert (st.arr v, st.center v)
          ((Finset.univ.filter fun u ↦ active u = true ∧ G.Adj u v).image
            fun u ↦ (st.arr u + w s(u, v), st.center u))
      let bestScore : ℝ := (cands.image Prod.fst).min' (by simp [cands])
      let tiedCenters : Finset V :=
        (cands.filter fun p ↦ p.1 = bestScore).image Prod.snd
      have hne : tiedCenters.Nonempty := by
        have hmem := Finset.min'_mem (cands.image Prod.fst) (by simp [cands])
        rcases Finset.mem_image.mp hmem with ⟨p, hp, hpeq⟩
        exact ⟨p.2, Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, hpeq⟩, rfl⟩⟩
      (bestScore, tiedCenters.max' hne)
    exact
      { arr := fun v ↦ (relax v).1
        center := fun v ↦ (relax v).2
        finalized := fun v ↦ st.finalized v || active v }
  stepWork t st := by
    classical
    exact ∑ u ∈ Finset.univ.filter (fun u ↦ !st.finalized u && decide (st.arr u < (t + 1 : ℝ))),
      (1 + G.degree u)
  output st := st.center

private theorem mpxPRAM_step_finalized {V : Type u} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) (w : Sym2 V → ℝ) (r : V → ℝ) (t : ℕ) (u : V) :
    ((mpxPRAM V G w).state r (t + 1)).finalized u =
      (((mpxPRAM V G w).state r t).finalized u ||
        (!((mpxPRAM V G w).state r t).finalized u &&
          decide (((mpxPRAM V G w).state r t).arr u < (t + 1 : ℝ)))) := by
  rw [PRAMAlgorithm.state_succ]
  rfl

/-- Total work of `mpxPRAM` over ANY depth `d` is at most `|V| + 2 |E(G)|` (`O(m + n)`),
because each vertex finalizes and scans its incident edges at most once (`main.tex:190`). -/
theorem mpxPRAM_totalWork_le {V : Type u} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → ℝ) (r : V → ℝ) (d : ℕ) :
    (mpxPRAM V G w).totalWork r d ≤ Fintype.card V + 2 * G.edgeFinset.card := by
  classical
  let A := mpxPRAM V G w
  let act : ℕ → Finset V := fun t ↦
    Finset.univ.filter fun u ↦
      !(A.state r t).finalized u && decide ((A.state r t).arr u < (t + 1 : ℝ))
  -- Once `u ∈ act t`, `finalized u = true` for all `t' > t`.
  have hfin_mono : ∀ t t' u, t ≤ t' → (A.state r t).finalized u = true →
      (A.state r t').finalized u = true := by
    intro t t' u hle htrue
    induction hle with
    | refl => exact htrue
    | @step k _ ih =>
      dsimp only [A] at ih ⊢
      rw [mpxPRAM_step_finalized, ih, Bool.true_or]
  have hact_fin : ∀ t u, u ∈ act t → (A.state r (t + 1)).finalized u = true := by
    intro t u hu
    have hcond := (Finset.mem_filter.mp hu).2
    dsimp only [A] at hcond ⊢
    rw [mpxPRAM_step_finalized, hcond, Bool.or_true]
  have hdisj : Set.PairwiseDisjoint (Finset.range d : Set ℕ) act := by
    intro t₁ _ t₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro u h1 h2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hfin := hfin_mono (t₁ + 1) t₂ u hlt (hact_fin t₁ u h1)
      have hnot := (Finset.mem_filter.mp h2).2
      simp [hfin] at hnot
    · have hfin := hfin_mono (t₂ + 1) t₁ u hgt (hact_fin t₂ u h2)
      have hnot := (Finset.mem_filter.mp h1).2
      simp [hfin] at hnot
  have hwork_eq : A.totalWork r d = ∑ t ∈ Finset.range d, ∑ u ∈ act t, (1 + G.degree u) := by
    rw [PRAMAlgorithm.totalWork_eq]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hstep : ∀ st : MPXPRAMState V, A.stepWork t st =
        ∑ u ∈ Finset.univ.filter (fun u ↦ !st.finalized u && decide (st.arr u < (t + 1 : ℝ))),
          (1 + G.degree u) := by
      intro st
      dsimp only [A, mpxPRAM]
      refine Finset.sum_congr (by ext u; simp) fun u _ ↦ ?_
      simp only [SimpleGraph.degree, SimpleGraph.neighborFinset]
      congr 2; ext v; simp
    rw [hstep (A.state r t)]
  rw [hwork_eq, ← Finset.sum_biUnion hdisj]
  calc ∑ u ∈ (Finset.range d).biUnion act, (1 + G.degree u)
      ≤ ∑ u : V, (1 + G.degree u) :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ = Fintype.card V + ∑ u : V, G.degree u := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
    _ = Fintype.card V + 2 * G.edgeFinset.card := by
        rw [SimpleGraph.sum_degrees_eq_twice_card_edges]

/-- Correctness of `mpxPRAM`: under unit lower-bounded edge weights `w ≥ 1` and nonnegative
radii `r ≥ 0`, after any `d ≥ ⌈Rmax⌉ + 1` parallel bucket steps every vertex outputs its exact
`mpxCenter G w r u`. -/
theorem mpxPRAM_run_eq_mpxCenter {V : Type u} [Fintype V] [LinearOrder V] [Nonempty V]
    {G : SimpleGraph V} {w : Sym2 V → ℝ} (hu : IsUnitLowerBounded G w)
    {r : V → ℝ} (hr : ∀ v : V, 0 ≤ r v) :
    let Rmax : ℝ := (Finset.univ.image r).max' (Finset.univ_nonempty.image _)
    ∀ d : ℕ, Nat.ceil Rmax + 1 ≤ d →
      ∀ u : V, (mpxPRAM V G w).run r d u = mpxCenter G w r u := by
  classical
  intro Rmax
  have hw0 : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w s(a, b) := fun a b h ↦ by linarith [hu h]
  let A := mpxPRAM V G w
  let optArr : V → ℝ := fun u ↦ Rmax - mpxScore G w r u (mpxCenter G w r u)
  let optC : V → V := fun u ↦ mpxCenter G w r u
  have hRmax_ge : ∀ v : V, r v ≤ Rmax := fun v ↦
    Finset.le_max' _ _ (Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩)
  have hopt_nonneg : ∀ u : V, 0 ≤ optArr u := by
    intro u
    have hd0 := SimpleGraph.vertexDist_nonneg hw0 u (optC u)
    have hrc := hRmax_ge (optC u)
    simp only [optArr, mpxScore]
    linarith
  have hopt_le_init : ∀ u : V, optArr u ≤ Rmax - r u := by
    intro u
    have hspec := mpxCenter_spec (G := G) (w := w) (r := r) u u (SimpleGraph.Reachable.refl u)
    have hself := SimpleGraph.vertexDist_self hw0 u
    simp only [optArr, mpxScore, hself, sub_zero] at hspec ⊢
    rcases hspec with h | ⟨h, _⟩ <;> linarith
  have hopt_le_Rmax : ∀ u : V, optArr u ≤ Rmax := fun u ↦ by linarith [hopt_le_init u, hr u]
  -- Lexicographic optimality predicate: `st` is always ≥ optimal (`optArr`, largest `optC`).
  let validPair : V → ℝ → V → Prop := fun u a c ↦
    optArr u < a ∨ (optArr u = a ∧ c ≤ optC u)
  have hvalid_step : ∀ (t : ℕ) (u : V),
      validPair u ((A.state r t).arr u) ((A.state r t).center u) ∧
      ((A.state r t).arr u ≤ Rmax - r u) := by
    intro t
    induction t with
    | zero =>
      intro u
      have hinit_arr : (A.state r 0).arr u = Rmax - r u := by
        rw [PRAMAlgorithm.state_zero]
        simp [A, mpxPRAM, Finset.univ_nonempty, Rmax]
      have hinit_c : (A.state r 0).center u = u := by
        rw [PRAMAlgorithm.state_zero]
        simp [A, mpxPRAM]
      rw [hinit_arr, hinit_c]
      refine ⟨?_, le_rfl⟩
      have hspec := mpxCenter_spec (G := G) (w := w) (r := r) u u (SimpleGraph.Reachable.refl u)
      have hself := SimpleGraph.vertexDist_self hw0 u
      simp only [validPair, optArr, optC, mpxScore, hself, sub_zero] at hspec ⊢
      rcases hspec with hlt | ⟨heq, hle⟩
      · exact Or.inl (by linarith)
      · exact Or.inr ⟨by linarith, hle⟩
    | succ t ih =>
      intro u
      have hcand_valid : ∀ (x : V), G.Adj x u →
          validPair u ((A.state r t).arr x + w s(x, u)) ((A.state r t).center x) := by
        intro x hxu
        have hx := (ih x).1
        have htri : SimpleGraph.vertexDist G w u (optC x) ≤
            SimpleGraph.vertexDist G w x (optC x) + w s(x, u) := by
          have hr1 : G.Reachable u x := ⟨hxu.symm.toWalk⟩
          have hr2 : G.Reachable x (optC x) := mpxCenter_mem_reachable x
          have h1 := SimpleGraph.vertexDist_triangle hw0 hr1 hr2
          have h2 : SimpleGraph.vertexDist G w u x ≤ w s(x, u) := by
            rw [SimpleGraph.vertexDist_comm]
            exact SimpleGraph.vertexDist_adj_le hw0 hxu
          linarith
        have hspec_u := mpxCenter_spec (G := G) (w := w) (r := r) u (optC x)
          ((SimpleGraph.Adj.reachable hxu.symm).trans (mpxCenter_mem_reachable x))
        have hopt_tri : optArr u < optArr x + w s(x, u) ∨
            (optArr u = optArr x + w s(x, u) ∧ optC x ≤ optC u) := by
          simp only [optArr, optC, mpxScore] at hspec_u ⊢
          rcases hspec_u with hlt | ⟨heq, hle⟩
          · exact Or.inl (by linarith)
          · by_cases heq' : SimpleGraph.vertexDist G w u (optC x) =
                SimpleGraph.vertexDist G w x (optC x) + w s(x, u)
            · exact Or.inr ⟨by linarith, hle⟩
            · exact Or.inl (by
                have hlt' : SimpleGraph.vertexDist G w u (optC x) <
                    SimpleGraph.vertexDist G w x (optC x) + w s(x, u) :=
                  lt_of_le_of_ne htri heq'
                linarith)
        rcases hx with hlt_x | ⟨heq_x, hle_x⟩
        · rcases hopt_tri with hlt_u | ⟨heq_u, _⟩
          · exact Or.inl (by linarith)
          · exact Or.inl (by linarith)
        · rcases hopt_tri with hlt_u | ⟨heq_u, hle_u⟩
          · exact Or.inl (by linarith)
          · exact Or.inr ⟨by linarith, hle_x.trans hle_u⟩
      -- Extract the candidate set in `step t`.
      set st := A.state r t
      set cands : Finset (ℝ × V) :=
        insert (st.arr u, st.center u)
          ((Finset.univ.filter fun x ↦
            (!st.finalized x && decide (st.arr x < (t + 1 : ℝ))) = true ∧ G.Adj x u).image
            fun x ↦ (st.arr x + w s(x, u), st.center x))
      have hne_cands : (cands.image Prod.fst).Nonempty := by simp [cands]
      set bestScore : ℝ := (cands.image Prod.fst).min' hne_cands
      set tiedCenters : Finset V := (cands.filter fun p ↦ p.1 = bestScore).image Prod.snd
      have hne_tied : tiedCenters.Nonempty := by
        have hmem := Finset.min'_mem (cands.image Prod.fst) hne_cands
        rcases Finset.mem_image.mp hmem with ⟨p, hp, hpeq⟩
        exact ⟨p.2, Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, hpeq⟩, rfl⟩⟩
      have hstep_arr : (A.state r (t + 1)).arr u = bestScore := by
        rw [PRAMAlgorithm.state_succ]; rfl
      have hstep_c : (A.state r (t + 1)).center u = tiedCenters.max' hne_tied := by
        rw [PRAMAlgorithm.state_succ]; rfl
      rw [hstep_arr, hstep_c]
      have hmax_mem : tiedCenters.max' hne_tied ∈ tiedCenters := Finset.max'_mem _ _
      rcases Finset.mem_image.mp hmax_mem with ⟨p, hp_filt, hpeq⟩
      have hp_cands : p ∈ cands := (Finset.mem_filter.mp hp_filt).1
      have hp_fst : p.1 = bestScore := (Finset.mem_filter.mp hp_filt).2
      have hle_st : bestScore ≤ st.arr u :=
        Finset.min'_le _ _ (Finset.mem_image.mpr ⟨(st.arr u, st.center u), by simp [cands], rfl⟩)
      refine ⟨?_, hle_st.trans (ih u).2⟩
      rw [← hp_fst, ← hpeq]
      rcases Finset.mem_insert.mp hp_cands with rfl | hmem_img
      · exact (ih u).1
      · rcases Finset.mem_image.mp hmem_img with ⟨x, hx, rfl⟩
        exact hcand_valid x (Finset.mem_filter.mp hx).2.2
  -- Monotonicity of `arr` and preservation once optimal.
  have hstep_le : ∀ t u,
      (A.state r (t + 1)).arr u ≤ (A.state r t).arr u ∧
      ((A.state r t).arr u = optArr u → (A.state r t).center u = optC u →
        (A.state r (t + 1)).arr u = optArr u ∧ (A.state r (t + 1)).center u = optC u) := by
    intro t u
    set st := A.state r t
    set cands : Finset (ℝ × V) :=
      insert (st.arr u, st.center u)
        ((Finset.univ.filter fun x ↦
          (!st.finalized x && decide (st.arr x < (t + 1 : ℝ))) = true ∧ G.Adj x u).image
          fun x ↦ (st.arr x + w s(x, u), st.center x))
    have hne_cands : (cands.image Prod.fst).Nonempty := by simp [cands]
    set bestScore : ℝ := (cands.image Prod.fst).min' hne_cands
    set tiedCenters : Finset V := (cands.filter fun p ↦ p.1 = bestScore).image Prod.snd
    have hne_tied : tiedCenters.Nonempty := by
      have hmem := Finset.min'_mem (cands.image Prod.fst) hne_cands
      rcases Finset.mem_image.mp hmem with ⟨p, hp, hpeq⟩
      exact ⟨p.2, Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, hpeq⟩, rfl⟩⟩
    have hle_st : bestScore ≤ st.arr u :=
      Finset.min'_le _ _ (Finset.mem_image.mpr ⟨(st.arr u, st.center u), by simp [cands], rfl⟩)
    have hstep_arr : (A.state r (t + 1)).arr u = bestScore := by
      rw [PRAMAlgorithm.state_succ]; rfl
    have hstep_c : (A.state r (t + 1)).center u = tiedCenters.max' hne_tied := by
      rw [PRAMAlgorithm.state_succ]; rfl
    rw [hstep_arr, hstep_c]
    refine ⟨hle_st, fun harr hc ↦ ?_⟩
    have hval := (hvalid_step (t + 1) u).1
    rw [hstep_arr, hstep_c] at hval
    have hopt_le : optArr u ≤ bestScore := by
      rcases hval with hlt | ⟨heq, _⟩ <;> linarith
    have heq_score : bestScore = optArr u := le_antisymm (hle_st.trans_eq harr) hopt_le
    refine ⟨heq_score, ?_⟩
    have hmem_opt : optC u ∈ tiedCenters :=
      Finset.mem_image.mpr ⟨(st.arr u, st.center u),
        Finset.mem_filter.mpr ⟨by simp [cands], by rw [harr, heq_score]⟩, hc⟩
    have hge_c : optC u ≤ tiedCenters.max' hne_tied := Finset.le_max' _ _ hmem_opt
    have hle_c : tiedCenters.max' hne_tied ≤ optC u := by
      rcases hval with hlt | ⟨_, hle⟩
      · exact absurd heq_score hlt.ne'
      · exact hle
    exact le_antisymm hle_c hge_c
  -- Preservation of optimality across any number of steps.
  have hpres_opt : ∀ k k' u, k ≤ k' →
      (A.state r k).arr u = optArr u → (A.state r k).center u = optC u →
      (A.state r k').arr u = optArr u ∧ (A.state r k').center u = optC u := by
    intro k k' u hle ha hc
    induction hle with
    | refl => exact ⟨ha, hc⟩
    | @step m _ ih => exact (hstep_le m u).2 ih.1 ih.2
  -- Helper: if `(optArr u, optC u)` is offered by an active neighbor `b` at step `k`, then `u`
  -- becomes optimal at step `k + 1`.
  have hstep_from_neighbor : ∀ k u b, G.Adj u b →
      (A.state r k).finalized b = false → (A.state r k).arr b < (k + 1 : ℝ) →
      (A.state r k).arr b = optArr u - w s(u, b) → (A.state r k).center b = optC u →
      (A.state r (k + 1)).arr u = optArr u ∧ (A.state r (k + 1)).center u = optC u := by
    intro k u b hab hbf hblt hbarr hbc
    set st := A.state r k
    set cands : Finset (ℝ × V) :=
      insert (st.arr u, st.center u)
        ((Finset.univ.filter fun x ↦
          (!st.finalized x && decide (st.arr x < (k + 1 : ℝ))) = true ∧ G.Adj x u).image
          fun x ↦ (st.arr x + w s(x, u), st.center x))
    have hb_in : (optArr u, optC u) ∈ cands := by
      refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨b, ?_, ?_⟩)
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hab.symm⟩
        simp [st, hbf, hblt]
      · ext
        · dsimp [st]; rw [hbarr, Sym2.eq_swap]; ring
        · exact hbc
    have hne_cands : (cands.image Prod.fst).Nonempty := by simp [cands]
    set bestScore : ℝ := (cands.image Prod.fst).min' hne_cands
    set tiedCenters : Finset V := (cands.filter fun p ↦ p.1 = bestScore).image Prod.snd
    have hne_tied : tiedCenters.Nonempty := by
      have hmem := Finset.min'_mem (cands.image Prod.fst) hne_cands
      rcases Finset.mem_image.mp hmem with ⟨p, hp, hpeq⟩
      exact ⟨p.2, Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, hpeq⟩, rfl⟩⟩
    have hstep_arr : (A.state r (k + 1)).arr u = bestScore := by
      rw [PRAMAlgorithm.state_succ]; rfl
    have hstep_c : (A.state r (k + 1)).center u = tiedCenters.max' hne_tied := by
      rw [PRAMAlgorithm.state_succ]; rfl
    rw [hstep_arr, hstep_c]
    have hle_opt : bestScore ≤ optArr u :=
      Finset.min'_le _ _ (Finset.mem_image.mpr ⟨(optArr u, optC u), hb_in, rfl⟩)
    have hval := (hvalid_step (k + 1) u).1
    rw [hstep_arr, hstep_c] at hval
    have hge_opt : optArr u ≤ bestScore := by
      rcases hval with h | ⟨h, _⟩ <;> linarith
    have heq_score : bestScore = optArr u := le_antisymm hle_opt hge_opt
    refine ⟨heq_score, ?_⟩
    have hmem_opt : optC u ∈ tiedCenters :=
      Finset.mem_image.mpr ⟨(optArr u, optC u),
        Finset.mem_filter.mpr ⟨hb_in, heq_score.symm⟩, rfl⟩
    have hge_c : optC u ≤ tiedCenters.max' hne_tied := Finset.le_max' _ _ hmem_opt
    have hle_c : tiedCenters.max' hne_tied ≤ optC u := by
      rcases hval with hlt_v | ⟨_, hle_v⟩
      · exact absurd heq_score hlt_v.ne'
      · exact hle_v
    exact le_antisymm hle_c hge_c
  -- Main bucket strong induction on `t : ℕ`:
  have hbucket : ∀ t : ℕ,
      (∀ u : V, optArr u < (t : ℝ) →
        (A.state r t).finalized u = true ∧
        (A.state r t).arr u = optArr u ∧ (A.state r t).center u = optC u) ∧
      (∀ u : V, optArr u < (t + 1 : ℝ) →
        (A.state r t).arr u = optArr u ∧ (A.state r t).center u = optC u) := by
    intro t
    induction t using Nat.strongRecOn with
    | ind t ih_strong =>
      cases t with
      | zero =>
        refine ⟨fun u hlt ↦ by push_cast at hlt; linarith [hopt_nonneg u], fun u hlt ↦ ?_⟩
        have hself_eq : optC u = u := by
          by_contra hne
          have hreach := mpxCenter_mem_reachable (G := G) (w := w) (r := r) u
          obtain ⟨p, -, hp_len⟩ := SimpleGraph.exists_isPath_walkLength_eq_vertexDist hw0 hreach
          generalize hc_end : mpxCenter G w r u = c_end at p hp_len
          cases p with
          | nil => exact hne hc_end
          | @cons a b c hab q =>
            have hd_ge1 : 1 ≤ SimpleGraph.vertexDist G w u (optC u) := by
              change 1 ≤ SimpleGraph.vertexDist G w u (mpxCenter G w r u)
              rw [hc_end, ← hp_len, SimpleGraph.walkLength_cons]
              linarith [hu hab, SimpleGraph.walkLength_nonneg w hw0 q]
            have hrc := hRmax_ge (optC u)
            simp only [optArr, mpxScore] at hlt
            push_cast at hlt
            linarith
        have hself0 : SimpleGraph.vertexDist G w u u = 0 := SimpleGraph.vertexDist_self hw0 u
        have hopt_eq : optArr u = Rmax - r u := by
          simp [optArr, optC, hself_eq, mpxScore, hself0]
        refine ⟨?_, ?_⟩
        · rw [PRAMAlgorithm.state_zero]
          simp [A, mpxPRAM, Finset.univ_nonempty, Rmax, hopt_eq]
        · rw [PRAMAlgorithm.state_zero]
          simp [A, mpxPRAM, hself_eq]
      | succ t =>
        have ih := ih_strong t (Nat.lt_succ_self t)
        have hpart1 : ∀ u : V, optArr u < ((t + 1 : ℕ) : ℝ) →
            (A.state r (t + 1)).finalized u = true ∧
            (A.state r (t + 1)).arr u = optArr u ∧ (A.state r (t + 1)).center u = optC u := by
          intro u hlt
          have hlt' : optArr u < (t + 1 : ℝ) := by exact_mod_cast hlt
          obtain ⟨harr, hc⟩ := ih.2 u hlt'
          obtain ⟨harr', hc'⟩ := (hstep_le t u).2 harr hc
          refine ⟨?_, harr', hc'⟩
          dsimp only [A] at harr ⊢
          rw [mpxPRAM_step_finalized]
          by_cases hf : ((mpxPRAM V G w).state r t).finalized u = true
          · rw [hf, Bool.true_or]
          · have hf' : ((mpxPRAM V G w).state r t).finalized u = false := Bool.eq_false_iff.mpr hf
            rw [hf', harr]
            simp [hlt']
        refine ⟨hpart1, fun u hlt ↦ ?_⟩
        by_cases hlt1 : optArr u < (t + 1 : ℝ)
        · exact (hpart1 u (by exact_mod_cast hlt1)).2
        · push Not at hlt1
          by_cases hself : optC u = u
          · have h0 : (A.state r 0).arr u = optArr u ∧ (A.state r 0).center u = optC u := by
              have hself0 := SimpleGraph.vertexDist_self hw0 u
              have hopt_eq : optArr u = Rmax - r u := by
                simp [optArr, optC, hself, mpxScore, hself0]
              refine ⟨?_, ?_⟩
              · rw [PRAMAlgorithm.state_zero]
                simp [A, mpxPRAM, Finset.univ_nonempty, Rmax, hopt_eq]
              · rw [PRAMAlgorithm.state_zero]
                simp [A, mpxPRAM, hself]
            exact hpres_opt 0 (t + 1) u (Nat.zero_le _) h0.1 h0.2
          · have hreach := mpxCenter_mem_reachable (G := G) (w := w) (r := r) u
            obtain ⟨p, -, hp_len⟩ := SimpleGraph.exists_isPath_walkLength_eq_vertexDist hw0 hreach
            generalize hc_end : mpxCenter G w r u = c_end at p hp_len
            cases p with
            | nil => exact absurd hc_end hself
            | @cons a b c hab q =>
              have hreach_bc : G.Reachable b (optC u) := by
                change G.Reachable b (mpxCenter G w r u)
                rw [hc_end]
                exact ⟨q⟩
              have hdb : SimpleGraph.vertexDist G w b (optC u) =
                  SimpleGraph.vertexDist G w u (optC u) - w s(u, b) := by
                have h1 : SimpleGraph.vertexDist G w b (optC u) ≤ SimpleGraph.walkLength w q := by
                  change SimpleGraph.vertexDist G w b (mpxCenter G w r u) ≤ _
                  rw [hc_end]
                  exact SimpleGraph.vertexDist_le hw0 q
                have h2 : SimpleGraph.vertexDist G w u (optC u) ≤
                    w s(u, b) + SimpleGraph.vertexDist G w b (optC u) := by
                  have ht := SimpleGraph.vertexDist_triangle hw0 ⟨hab.toWalk⟩ hreach_bc
                  have he := SimpleGraph.vertexDist_adj_le hw0 hab
                  linarith
                rw [SimpleGraph.walkLength_cons] at hp_len
                have hp_len' : w s(u, b) + SimpleGraph.walkLength w q =
                    SimpleGraph.vertexDist G w u (optC u) := by
                  change _ = SimpleGraph.vertexDist G w u (mpxCenter G w r u)
                  rw [hc_end]
                  exact hp_len
                linarith
              have hoptC_b : optC b = optC u := by
                by_contra hne_b
                have hspec_u := mpxCenter_spec (G := G) (w := w) (r := r) u (optC b)
                  ((SimpleGraph.Adj.reachable hab).trans (mpxCenter_mem_reachable b))
                have hspec_b := mpxCenter_spec (G := G) (w := w) (r := r) b (optC u) hreach_bc
                have htri_ub : SimpleGraph.vertexDist G w u (optC b) ≤
                    w s(u, b) + SimpleGraph.vertexDist G w b (optC b) := by
                  have ht := SimpleGraph.vertexDist_triangle hw0 ⟨hab.toWalk⟩
                    (mpxCenter_mem_reachable (w := w) (r := r) b)
                  have he := SimpleGraph.vertexDist_adj_le hw0 hab
                  linarith
                simp only [optC, mpxScore] at hspec_u hspec_b hdb ⊢
                rcases hspec_b with hlt_b | ⟨heq_b, hle_b⟩
                · rcases hspec_u with h1 | ⟨h1, _⟩ <;> linarith
                · rcases hspec_u with h1 | ⟨h1, h2⟩
                  · linarith
                  · exact hne_b (le_antisymm h2 hle_b)
              have hoptArr_b : optArr b = optArr u - w s(u, b) := by
                dsimp only [optC] at hoptC_b hdb
                simp only [optArr, mpxScore, hoptC_b, hdb]; ring
              have hb_lt_t1 : optArr b < (t + 1 : ℝ) := by
                have hw1 : 1 ≤ w s(u, b) := hu hab
                have hlt' : optArr u < (t + 1 : ℝ) + 1 := by exact_mod_cast hlt
                linarith
              obtain ⟨harr_b, hc_b⟩ := ih.2 b hb_lt_t1
              by_cases hfin_b : (A.state r t).finalized b = true
              · have hex_k : ∃ k < t, (A.state r k).finalized b = false ∧
                    (A.state r k).arr b < (k + 1 : ℝ) := by
                  clear hlt1 hlt hb_lt_t1 harr_b hc_b ih ih_strong hpart1
                  induction t with
                  | zero =>
                    have h0 : (A.state r 0).finalized b = false := by
                      rw [PRAMAlgorithm.state_zero]; rfl
                    rw [h0] at hfin_b
                    cases hfin_b
                  | succ m ihm =>
                    by_cases hm : (A.state r m).finalized b = true
                    · obtain ⟨k, hk, h1, h2⟩ := ihm hm
                      exact ⟨k, Nat.lt_succ_of_lt hk, h1, h2⟩
                    · have hm' : (A.state r m).finalized b = false := Bool.eq_false_iff.mpr hm
                      have hstep_fin : (A.state r (m + 1)).finalized b =
                          ((A.state r m).finalized b || (!((A.state r m).finalized b) &&
                            decide ((A.state r m).arr b < (m + 1 : ℝ)))) := by
                        rw [PRAMAlgorithm.state_succ]; rfl
                      rw [hstep_fin, hm'] at hfin_b
                      simp only [Bool.false_or, Bool.not_false, Bool.true_and,
                        decide_eq_true_eq] at hfin_b
                      exact ⟨m, Nat.lt_succ_self m, hm', hfin_b⟩
                obtain ⟨k, hkt, hnotf_k, harr_k_lt⟩ := hex_k
                have hopt_b_lt_k1 : optArr b < (k + 1 : ℝ) := by
                  have hv := (hvalid_step k b).1
                  rcases hv with h | ⟨h, _⟩ <;> linarith
                obtain ⟨harr_bk, hc_bk⟩ :=
                  (ih_strong k (Nat.lt_trans hkt (Nat.lt_succ_self t))).2 b hopt_b_lt_k1
                obtain ⟨hu_k1_a, hu_k1_c⟩ := hstep_from_neighbor k u b hab hnotf_k harr_k_lt
                  (harr_bk.trans hoptArr_b) (hc_bk.trans hoptC_b)
                exact hpres_opt (k + 1) (t + 1) u (Nat.succ_le_succ hkt.le) hu_k1_a hu_k1_c
              · have hbf : (A.state r t).finalized b = false := Bool.eq_false_iff.mpr hfin_b
                exact hstep_from_neighbor t u b hab hbf (by linarith)
                  (harr_b.trans hoptArr_b) (hc_b.trans hoptC_b)
  intro d hd u
  have hlt : optArr u < (d : ℝ) := by
    have h1 := hopt_le_Rmax u
    have h2 : Rmax ≤ (Nat.ceil Rmax : ℝ) := Nat.le_ceil Rmax
    have h3 : ((Nat.ceil Rmax + 1 : ℕ) : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd
    push_cast at h3
    linarith
  rw [PRAMAlgorithm.run_eq]
  exact ((hbucket d).1 u hlt).2.2

/-- **Theorem `PRAM_MPX`** (`main.tex:189-191`, Miller–Peng–Xu 2013/2015):
For any finite nonempty unit-lower-bounded weighted graph `(G, w)` with `n = |V| ≥ 2`, `α > 0`,
and failure exponent `c ≥ 1`, running `mpxPRAM` under `mpxMeasure V α` produces a partition of
`V` with deterministic total work `≤ n + 2 m = O(m + n)` such that with probability at least
`1 - n⁻ᶜ`:
1. every sampled radius satisfies `0 ≤ r v ≤ (c + 1) · α⁻¹ · log n`,
2. the algorithm completes in depth `D = ⌈(c + 1) · α⁻¹ · log n⌉ + 1 = O(α⁻¹ log n)` and outputs
   the exact MPX cluster assignment `mpxCenter G w r`, and
3. every cluster has strong diameter at most `2 (c + 1) · α⁻¹ · log n = O(α⁻¹ log n)`. -/
theorem pram_mpx_ldd {V : Type u} [Fintype V] [LinearOrder V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {w : Sym2 V → ℝ}
    (hu : IsUnitLowerBounded G w) (hn : 2 ≤ Fintype.card V)
    {α : ℝ} (hα : 0 < α) {c : ℕ} (hc : 1 ≤ c) :
    let n : ℕ := Fintype.card V
    let Rbound : ℝ := ((c + 1 : ℕ) : ℝ) * Real.log (n : ℝ) / α
    let depth : ℕ := Nat.ceil Rbound + 1
    (∀ r : V → ℝ, (mpxPRAM V G w).totalWork r depth ≤ n + 2 * G.edgeFinset.card) ∧
    mpxMeasure V α { r : V → ℝ |
        (∀ v : V, 0 ≤ r v ∧ r v ≤ Rbound) ∧
        (∀ u : V, (mpxPRAM V G w).run r depth u = mpxCenter G w r u) ∧
        (∀ center : V, strongDiamLe G w (mpxCluster G w r center) (2 * Rbound)) } ≥
      1 - ENNReal.ofReal ((n : ℝ)⁻¹ ^ c) := by
  classical
  intro n Rbound depth
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have : MeasureTheory.IsProbabilityMeasure (ProbabilityTheory.expMeasure α) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure hα
  have : MeasureTheory.IsProbabilityMeasure (mpxMeasure V α) := by
    unfold mpxMeasure; infer_instance
  refine ⟨fun r ↦ mpxPRAM_totalWork_le G w r depth, ?_⟩
  have hw0 : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w s(a, b) := fun a b h ↦ by linarith [hu h]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hRb_nonneg : 0 ≤ Rbound := by positivity
  -- Good event `Good = ∀ v, 0 ≤ r v ∧ r v ≤ Rbound` implies exact output & strong diameter!
  let Good : Set (V → ℝ) := { r | ∀ v : V, 0 ≤ r v ∧ r v ≤ Rbound }
  have hGood_sub : Good ⊆ { r : V → ℝ |
      (∀ v : V, 0 ≤ r v ∧ r v ≤ Rbound) ∧
      (∀ u : V, (mpxPRAM V G w).run r depth u = mpxCenter G w r u) ∧
      (∀ center : V, strongDiamLe G w (mpxCluster G w r center) (2 * Rbound)) } := by
    intro r hr
    have hr0 : ∀ v, 0 ≤ r v := fun v ↦ (hr v).1
    let Rmax : ℝ := (Finset.univ.image r).max' (Finset.univ_nonempty.image _)
    have hRmax_le : Rmax ≤ Rbound := by
      rw [Finset.max'_le_iff]
      intro a ha
      rcases Finset.mem_image.mp ha with ⟨v, _, rfl⟩
      exact (hr v).2
    have hdepth_ge : Nat.ceil Rmax + 1 ≤ depth :=
      Nat.succ_le_succ (Nat.ceil_mono hRmax_le)
    refine ⟨hr, fun u ↦ mpxPRAM_run_eq_mpxCenter hu hr0 depth hdepth_ge u, fun center ↦ ?_⟩
    · intro a ha b hb
      exact (mpxCluster_strongDiamLe hw0 hr0 center a ha b hb).trans
        (ENNReal.ofReal_le_ofReal (by linarith [(hr center).2]))
  -- Bound `mpxMeasure V α Goodᶜ ≤ ENNReal.ofReal ((n : ℝ)⁻¹ ^ c)`.
  have hBad : mpxMeasure V α Goodᶜ ≤ ENNReal.ofReal ((n : ℝ)⁻¹ ^ c) := by
    have hsub : Goodᶜ ⊆ (⋃ v : V, { r : V → ℝ | r v < 0 }) ∪
        (⋃ v : V, { r : V → ℝ | Rbound < r v }) := by
      intro r hr
      simp only [Good, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_and_or, not_le] at hr
      obtain ⟨v, hv | hv⟩ := hr
      · exact Or.inl (Set.mem_iUnion.mpr ⟨v, hv⟩)
      · exact Or.inr (Set.mem_iUnion.mpr ⟨v, hv⟩)
    have hneg_zero : ∀ v : V, mpxMeasure V α { r : V → ℝ | r v < 0 } = 0 := by
      intro v
      have hpre : { r : V → ℝ | r v < 0 } = (Function.eval v) ⁻¹' Set.Iio 0 := rfl
      unfold mpxMeasure
      have hmpv := MeasureTheory.measurePreserving_eval
        (fun _ : V ↦ ProbabilityTheory.expMeasure α) v
      rw [hpre, hmpv.measure_preimage measurableSet_Iio.nullMeasurableSet]
      have hae := TauCeti.Probability.ae_pos_expMeasure α
      rw [MeasureTheory.ae_iff] at hae
      exact MeasureTheory.measure_mono_null (fun x hx ↦ not_lt.mpr (le_of_lt hx)) hae
    have htail : ∀ v : V, mpxMeasure V α { r : V → ℝ | Rbound < r v } =
        ENNReal.ofReal ((n : ℝ)⁻¹ ^ (c + 1)) := by
      intro v
      have hpre : { r : V → ℝ | Rbound < r v } = (Function.eval v) ⁻¹' Set.Ioi Rbound := rfl
      unfold mpxMeasure
      have hmpv := MeasureTheory.measurePreserving_eval
        (fun _ : V ↦ ProbabilityTheory.expMeasure α) v
      rw [hpre, hmpv.measure_preimage measurableSet_Ioi.nullMeasurableSet,
        TauCeti.Probability.measure_Ioi_expMeasure hα]
      simp only [hRb_nonneg, ↓reduceIte]
      congr 1
      have hmul : -(α * Rbound) = -(((c + 1 : ℕ) : ℝ) * Real.log (n : ℝ)) := by
        dsimp only [Rbound]; field_simp [hα.ne']
      rw [hmul, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hn_pos, inv_pow]
    calc mpxMeasure V α Goodᶜ
        ≤ mpxMeasure V α ((⋃ v : V, { r : V → ℝ | r v < 0 }) ∪
            (⋃ v : V, { r : V → ℝ | Rbound < r v })) := MeasureTheory.measure_mono hsub
      _ ≤ mpxMeasure V α (⋃ v : V, { r : V → ℝ | r v < 0 }) +
            mpxMeasure V α (⋃ v : V, { r : V → ℝ | Rbound < r v }) :=
          MeasureTheory.measure_union_le _ _
      _ ≤ (∑ v : V, mpxMeasure V α { r : V → ℝ | r v < 0 }) +
            (∑ v : V, mpxMeasure V α { r : V → ℝ | Rbound < r v }) :=
          add_le_add (MeasureTheory.measure_iUnion_fintype_le _ _)
            (MeasureTheory.measure_iUnion_fintype_le _ _)
      _ = ENNReal.ofReal ((n : ℝ) * (n : ℝ)⁻¹ ^ (c + 1)) := by
          simp only [hneg_zero, htail, Finset.sum_const_zero, zero_add, Finset.sum_const,
            Finset.card_univ, nsmul_eq_mul]
          rw [← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
      _ = ENNReal.ofReal ((n : ℝ)⁻¹ ^ c) := by
          congr 1
          rw [pow_succ', ← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul]
  have hmeas_Good : MeasurableSet Good := by
    have : Good = ⋂ v : V, ({ r : V → ℝ | 0 ≤ r v } ∩ { r : V → ℝ | r v ≤ Rbound }) := by
      ext r; simp [Good]
    rw [this]
    refine MeasurableSet.iInter fun v ↦
      (measurableSet_le measurable_const (measurable_pi_apply v)).inter
        (measurableSet_le (measurable_pi_apply v) measurable_const)
  have hcompl := MeasureTheory.measure_add_measure_compl (μ := mpxMeasure V α) hmeas_Good
  rw [MeasureTheory.measure_univ] at hcompl
  have hGood_ge : 1 - ENNReal.ofReal ((n : ℝ)⁻¹ ^ c) ≤ mpxMeasure V α Good := by
    rw [tsub_le_iff_right]
    calc (1 : ℝ≥0∞) = mpxMeasure V α Good + mpxMeasure V α Goodᶜ := hcompl.symm
      _ ≤ mpxMeasure V α Good + ENNReal.ofReal ((n : ℝ)⁻¹ ^ c) := add_le_add le_rfl hBad
  exact hGood_ge.trans (MeasureTheory.measure_mono hGood_sub)

end Papers.arxiv_1911_07154

