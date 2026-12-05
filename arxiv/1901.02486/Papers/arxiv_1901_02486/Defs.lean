/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Caio Alves, Rodrigo Ribeiro, Rémy Sanchis,
   "Agglomeration in a preferential attachment random graph with edge-steps",
   arXiv:1901.02486 (v1), https://arxiv.org/abs/1901.02486. Original paper copyright (c) 2019
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.Graph.Simple
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Probability.ProductMeasure
public import PaperLib.Combinatorics.Graph.Degree

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Independence.InfinitePi

/-!
# Preferential Attachment with Edge-Steps: Definitions and Canonical Process

This module defines the preferential attachment random multigraph process `(G_t)_{t ≥ 1}` with
edge-steps introduced in Alves–Ribeiro–Sanchis (`arXiv:1901.02486v1`, Section 1.1), together with
the deterministic exponents `c_p`, `α`, `γ(p)`, the normalizing product `φ(t)`, the graph
observables (distinct neighbor count `Γ_t(i)`, triangle count `𝒯(G_t)`, path-of-length-2 /
cherry count `𝒞(G_t)`, clique number `ω(G_t)`, and global clustering coefficient `τ(G_t)`), and
the canonical product probability space realizing `(G_t)_{t ≥ 1}` alongside an independent
i.i.d. sequence `(U_s)_{s ≥ 0}` of `Uniform([0, 1])` random variables.

## Main declarations

* `cp`, `alpha`, `gamma`, `phi`: model exponents `c_p = 1 - p / 2`, `α = (1 - p) / (2 - p)`,
  `γ(p) = 2 - p - 3(1 - p) / (2 - p)`, and normalizing sequence
  `φ(t) = ∏_{s=1}^{t-1} (1 + c_p / s)`.
* `underlyingSimpleGraph`, `numNeighbors`, `numTriangles`, `numCherries`, `omega`,
  `globalClustering`: graph observables on multigraphs `Graph ℕ ℕ`.
* `PAOmega`, `paMeasure`, `paFiltration`, `paGraph`, `paNumVertices`, `arrivalTime`, `auxUnif`:
  canonical probability space, natural filtration, random multigraph sequence `(G_t)_{t ≥ 1}`,
  vertex arrival times `T_j`, and independent `Uniform([0, 1])` variables `(U_s)_{s ≥ 0}`.
* `paGraph_vertexSet`, `paGraph_edgeSet`, `paGraph_degree_step`, `paGraph_sum_degree`:
  deterministic invariants of the process.

## Source correspondence

Compiled source `clus_arxiv.tex`:
* Section 1.1 (`eq:PArule`, lines 159–172): `PAOmega`, `paMeasure`, `paFiltration`, `paGraph`.
* Section 1.2 (lines 173–193): `globalClustering`, `gamma`.
* Section 1.3 (line 196): `omega`.
* Section 2 (`def:phi`, `def:cp`, lines 223–264): `numNeighbors`, `phi`, `cp`.
* Section 3 (line 360): `numCherries`.
* Section 4 (`def:alpha`, lines 392–410, 430): `numTriangles`, `alpha`, `auxUnif`, `arrivalTime`.

## Formalization notes

See `Papers/arxiv-1901.02486/README.md` for boundary conditions at `p ∈ {0, 1}`.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Graph

namespace Papers.arxiv_1901_02486

/-! ### Exponents and Normalizing Product -/

/-- Degree growth exponent `c_p = 1 - p / 2` (`\label{def:cp}`). -/
noncomputable def cp (p : ℝ) : ℝ := 1 - p / 2

/-- Unfolding lemma for `cp`. -/
theorem cp_def (p : ℝ) : cp p = 1 - p / 2 := by simp [cp]

/-- Clique and triangle growth exponent `α = (1 - p) / (2 - p)` (`\label{def:alpha}`). -/
noncomputable def alpha (p : ℝ) : ℝ := (1 - p) / (2 - p)

/-- Unfolding lemma for `alpha`. -/
theorem alpha_def (p : ℝ) : alpha p = (1 - p) / (2 - p) := by simp [alpha]

/-- Global clustering decay exponent `γ(p) = 2 - p - 3(1 - p) / (2 - p)`
(`\label{thm:clustering}`). -/
noncomputable def gamma (p : ℝ) : ℝ := 2 - p - 3 * (1 - p) / (2 - p)

/-- Unfolding lemma for `gamma`. -/
theorem gamma_def (p : ℝ) : gamma p = 2 - p - 3 * (1 - p) / (2 - p) := by simp [gamma]

/-- Normalizing product `φ(t) = ∏_{s=1}^{t-1} (1 + c_p / s)` (`\label{def:phi}`). -/
noncomputable def phi (p : ℝ) (t : ℕ) : ℝ :=
  ∏ s ∈ Finset.Ico 1 t, (1 + cp p / (s : ℝ))

/-- Unfolding lemma for `phi`. -/
theorem phi_def (p : ℝ) (t : ℕ) :
    phi p t = ∏ s ∈ Finset.Ico 1 t, (1 + cp p / (s : ℝ)) := by simp [phi]

/-- Positivity of `cp p` for `p < 2`. -/
lemma cp_pos {p : ℝ} (hp : p < 2) : 0 < cp p := by
  rw [cp_def]; linarith

/-- Upper bound `cp p ≤ 1` for `0 ≤ p`. -/
lemma cp_le_one {p : ℝ} (hp : 0 ≤ p) : cp p ≤ 1 := by
  rw [cp_def]; linarith

/-- Lower bound `1 / 2 < cp p` for `p < 1`. -/
lemma half_lt_cp {p : ℝ} (hp : p < 1) : 1 / 2 < cp p := by
  rw [cp_def]; linarith

/-- Positivity of `alpha p` for `p < 1`. -/
lemma alpha_pos {p : ℝ} (hp : p < 1) : 0 < alpha p := by
  rw [alpha_def]
  exact div_pos (by linarith) (by linarith)

/-- Upper bound `alpha p < 1 / 2` for `0 < p` and `p < 1`. -/
lemma alpha_lt_half {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : alpha p < 1 / 2 := by
  rw [alpha_def, div_lt_div_iff₀ (by linarith) two_pos]
  linarith

/-- Positivity of `gamma p` for all `p < 2`. -/
lemma gamma_pos {p : ℝ} (hp : p < 2) : 0 < gamma p := by
  rw [gamma_def]
  have h2p : 0 < 2 - p := by linarith
  have hnum : 0 < (2 - p) ^ 2 - 3 * (1 - p) := by
    have : (2 - p) ^ 2 - 3 * (1 - p) = (p - 1 / 2) ^ 2 + 3 / 4 := by ring
    nlinarith [sq_nonneg (p - 1 / 2)]
  rw [sub_pos, div_lt_iff₀ h2p]
  linarith [sq (2 - p)]

/-- Key exponent relation `gamma p = 2 - p - 3 * alpha p`. -/
lemma gamma_eq_sub_three_alpha (p : ℝ) : gamma p = 2 - p - 3 * alpha p := by
  rw [gamma_def, alpha_def]; ring

/-- Key exponent relation `(1 - alpha p) * (2 - p) = 1` for `p ≠ 2`. -/
lemma one_sub_alpha_mul {p : ℝ} (hp : p ≠ 2) : (1 - alpha p) * (2 - p) = 1 := by
  rw [alpha_def]
  have h2p : 2 - p ≠ 0 := sub_ne_zero.mpr hp.symm
  field_simp
  ring

/-- `phi p 0 = 1`. -/
@[simp]
theorem phi_zero (p : ℝ) : phi p 0 = 1 := by
  simp [phi_def]

/-- `phi p 1 = 1`. -/
@[simp]
theorem phi_one (p : ℝ) : phi p 1 = 1 := by
  simp [phi_def]

/-- Recurrence `phi p (t + 1) = (1 + cp p / t) * phi p t` for `1 ≤ t`. -/
lemma phi_succ (p : ℝ) {t : ℕ} (ht : 1 ≤ t) :
    phi p (t + 1) = (1 + cp p / (t : ℝ)) * phi p t := by
  rw [phi_def, phi_def, Finset.prod_Ico_succ_top ht, mul_comm]

/-- `phi p t` is strictly positive for `p < 2`. -/
lemma phi_pos {p : ℝ} (hp : p < 2) (t : ℕ) : 0 < phi p t := by
  rw [phi_def]
  refine Finset.prod_pos fun s hs ↦ ?_
  rw [Finset.mem_Ico] at hs
  have hs0 : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
  have hcp : 0 < cp p := cp_pos hp
  positivity

/-- `phi p` is monotone in `t` for `p ≤ 2`. -/
lemma phi_mono {p : ℝ} (hp : p ≤ 2) {s t : ℕ} (hst : s ≤ t) :
    phi p s ≤ phi p t := by
  induction hst with
  | refl => exact le_rfl
  | @step m hm ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm1
    · simp only [phi_zero] at ih
      simpa only [zero_add, phi_one] using ih
    · rw [phi_succ p hm1]
      have hcp : 0 ≤ cp p := by rw [cp_def]; linarith
      have h1 : 1 ≤ 1 + cp p / (m : ℝ) := by
        have : 0 ≤ cp p / (m : ℝ) := div_nonneg hcp (Nat.cast_nonneg m)
        linarith
      have hpos : 0 < phi p m := by
        rw [phi_def]
        refine Finset.prod_pos fun r hr ↦ ?_
        rw [Finset.mem_Ico] at hr
        have hr0 : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
        have : 0 ≤ cp p / (r : ℝ) := div_nonneg hcp hr0.le
        linarith
      exact ih.trans (le_mul_of_one_le_left hpos.le h1)

/-- Lower bound `1 ≤ phi p t` for `p ≤ 2`. -/
lemma one_le_phi {p : ℝ} (hp : p ≤ 2) (t : ℕ) : 1 ≤ phi p t := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp
  · simpa using phi_mono hp ht

/-! ### Graph Observables on Multigraphs -/

/-- Underlying simple graph on `ℕ` obtained by forgetting loops and edge multiplicities of
`G : Graph ℕ ℕ`. -/
def underlyingSimpleGraph (G : Graph ℕ ℕ) : SimpleGraph ℕ where
  Adj u v := u ≠ v ∧ G.Adj u v
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency in `underlyingSimpleGraph G`. -/
@[simp]
theorem underlyingSimpleGraph_adj {G : Graph ℕ ℕ} {u v : ℕ} :
    (underlyingSimpleGraph G).Adj u v ↔ u ≠ v ∧ G.Adj u v := by
  simp [underlyingSimpleGraph]

/-- The set of distinct non-self neighbors of `v` in a multigraph `G : Graph ℕ ℕ`. -/
def distinctNeighbors (G : Graph ℕ ℕ) (v : ℕ) : Set ℕ :=
  {w : ℕ | v ≠ w ∧ G.Adj v w}

/-- Membership in `distinctNeighbors G v`. -/
@[simp]
theorem mem_distinctNeighbors_iff {G : Graph ℕ ℕ} {v w : ℕ} :
    w ∈ distinctNeighbors G v ↔ v ≠ w ∧ G.Adj v w := by
  simp [distinctNeighbors]

/-- Number of distinct neighbors `Γ_G(v)` of `v` in `G : Graph ℕ ℕ` (`\label{lemma:neigh}`). -/
noncomputable def numNeighbors (G : Graph ℕ ℕ) (v : ℕ) : ℕ :=
  (distinctNeighbors G v).ncard

/-- Unfolding lemma for `numNeighbors`. -/
theorem numNeighbors_def (G : Graph ℕ ℕ) (v : ℕ) :
    numNeighbors G v = (distinctNeighbors G v).ncard := by simp [numNeighbors]

/-- Number of triangles `𝒯(G)` counted without edge multiplicities (`\label{prop:exptriangle}`). -/
noncomputable def numTriangles (G : Graph ℕ ℕ) : ℕ :=
  {s : Finset ℕ | s.card = 3 ∧ ∀ u ∈ s, ∀ v ∈ s, u ≠ v → G.Adj u v}.ncard

/-- Unfolding lemma for `numTriangles`. -/
theorem numTriangles_def (G : Graph ℕ ℕ) :
    numTriangles G =
      {s : Finset ℕ | s.card = 3 ∧ ∀ u ∈ s, ∀ v ∈ s, u ≠ v → G.Adj u v}.ncard := by
  simp [numTriangles]

/-- Number of paths of length 2 ("cherries") `𝒞(G)` in the underlying simple graph of `G`
(`\label{teo:cerejas}`). -/
noncomputable def numCherries (G : Graph ℕ ℕ) : ℕ :=
  ∑ᶠ v : ℕ, (numNeighbors G v).choose 2

/-- Unfolding lemma for `numCherries`. -/
theorem numCherries_def (G : Graph ℕ ℕ) :
    numCherries G = ∑ᶠ v : ℕ, (numNeighbors G v).choose 2 := by
  simp [numCherries]

/-- Clique number `ω(G)` of a multigraph `G`, defined as the clique number of its underlying
simple graph (`\label{teo:clique}`). -/
noncomputable def omega (G : Graph ℕ ℕ) : ℕ :=
  (underlyingSimpleGraph G).cliqueNum

/-- Unfolding lemma for `omega`. -/
theorem omega_def (G : Graph ℕ ℕ) : omega G = (underlyingSimpleGraph G).cliqueNum := by
  simp [omega]

/-- Global clustering coefficient (transitivity) `τ(G) = 3 · 𝒯(G) / 𝒞(G)`
(`\label{thm:clustering}`). -/
noncomputable def globalClustering (G : Graph ℕ ℕ) : ℝ :=
  3 * (numTriangles G : ℝ) / (numCherries G : ℝ)

/-- Unfolding lemma for `globalClustering`. -/
theorem globalClustering_def (G : Graph ℕ ℕ) :
    globalClustering G = 3 * (numTriangles G : ℝ) / (numCherries G : ℝ) := by
  simp [globalClustering]

/-- When `V(G)` is finite, `(fun v ↦ (numNeighbors G v).choose 2)` has finite support
contained in `V(G)`. -/
lemma support_choose_two_numNeighbors_subset {G : Graph ℕ ℕ} :
    Function.support (fun v : ℕ ↦ (numNeighbors G v).choose 2) ⊆ V(G) := by
  intro v hv
  simp only [Function.mem_support, ne_eq] at hv
  by_contra hvV
  have hempty : distinctNeighbors G v = ∅ := by
    ext w
    simp only [mem_distinctNeighbors_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro _ hadj
    exact hvV hadj.left_mem
  simp [numNeighbors_def, hempty] at hv

/-- Any vertex `v : ℕ` contributes `(numNeighbors G v).choose 2 ≤ numCherries G`
when `V(G)` is finite. -/
lemma choose_two_numNeighbors_le_numCherries {G : Graph ℕ ℕ} (hfin : V(G).Finite) (v : ℕ) :
    (numNeighbors G v).choose 2 ≤ numCherries G := by
  rw [numCherries_def]
  have hsupp : (Function.support fun w : ℕ ↦ (numNeighbors G w).choose 2).Finite :=
    hfin.subset support_choose_two_numNeighbors_subset
  exact single_le_finsum (f := fun w ↦ (numNeighbors G w).choose 2) v hsupp
    (fun _ ↦ Nat.zero_le _)

/-- A clique of size `k` in `underlyingSimpleGraph G` yields `k.choose 3 ≤ numTriangles G`. -/
lemma choose_three_le_numTriangles_of_le_omega {G : Graph ℕ ℕ} (hfin : V(G).Finite)
    {k : ℕ} (hk : k ≤ omega G) :
    k.choose 3 ≤ numTriangles G := by
  classical
  rw [omega_def] at hk
  obtain ⟨s, hs⟩ := SimpleGraph.exists_isNClique_cliqueNum (G := underlyingSimpleGraph G)
  obtain ⟨t, hts, htcard⟩ := Finset.exists_subset_card_eq (hk.trans_eq hs.2.symm)
  have ht_clique : (underlyingSimpleGraph G).IsNClique k t := ⟨hs.1.subset hts, htcard⟩
  let TSet := {u : Finset ℕ | u.card = 3 ∧ ∀ a ∈ u, ∀ b ∈ u, a ≠ b → G.Adj a b}
  have hTfin : TSet.Finite := by
    refine ((hfin.toFinset.powersetCard 3).finite_toSet).subset ?_
    rintro u ⟨hu3, huadj⟩
    simp only [Finset.mem_coe, Finset.mem_powersetCard]
    refine ⟨fun a ha ↦ hfin.mem_toFinset.mpr ?_, hu3⟩
    obtain ⟨b, hb, hab⟩ := Finset.exists_mem_ne (by omega : 1 < u.card) a
    exact (huadj a ha b hb hab.symm).left_mem
  have hsub : (t.powersetCard 3 : Set (Finset ℕ)) ⊆ TSet := by
    intro u hu
    simp only [Finset.mem_coe, Finset.mem_powersetCard] at hu
    exact ⟨hu.2, fun a ha b hb hab ↦ (ht_clique.1 (hu.1 ha) (hu.1 hb) hab).2⟩
  calc k.choose 3 = t.card.choose 3 := by rw [htcard]
    _ = (t.powersetCard 3).card := (Finset.card_powersetCard 3 t).symm
    _ = (t.powersetCard 3 : Set (Finset ℕ)).ncard := (Set.ncard_coe_finset _).symm
    _ ≤ TSet.ncard := Set.ncard_le_ncard hsub hTfin
    _ = numTriangles G := (numTriangles_def G).symm

/-- Every distinct neighbor of `v` in `G` has at least one incident edge in `G.incidenceSet v`,
so `numNeighbors G v ≤ G.degree v` when `G.incidenceSet v` is finite. -/
lemma numNeighbors_le_degree {G : Graph ℕ ℕ} {v : ℕ} (hfin : (G.incidenceSet v).Finite) :
    numNeighbors G v ≤ G.degree v := by
  classical
  rw [numNeighbors_def]
  have hex : ∀ w : distinctNeighbors G v, ∃ e ∈ G.incidenceSet v, G.IsLink e v w.1 := by
    rintro ⟨w, hw⟩
    rw [mem_distinctNeighbors_iff] at hw
    obtain ⟨e, he⟩ := hw.2
    exact ⟨e, he.inc_left, he⟩
  choose f hf_mem hf_link using hex
  let g : ℕ → ℕ := fun w ↦ if hw : w ∈ distinctNeighbors G v then f ⟨w, hw⟩ else 0
  have hinj : Set.InjOn g (distinctNeighbors G v) := by
    intro w₁ hw₁ w₂ hw₂ hgeq
    simp only [g, dite_eq_left hw₁, dite_eq_left hw₂] at hgeq
    have h1 := hf_link ⟨w₁, hw₁⟩
    have h2 := hf_link ⟨w₂, hw₂⟩
    rw [hgeq] at h1
    exact h1.right_unique h2
  have himg : g '' distinctNeighbors G v ⊆ G.incidenceSet v := by
    rintro _ ⟨w, hw, rfl⟩
    simp only [g, dite_eq_left hw]
    exact hf_mem ⟨w, hw⟩
  have hncard : (distinctNeighbors G v).ncard ≤ (G.incidenceSet v).ncard := by
    rw [← hinj.ncard_image]
    exact Set.ncard_le_ncard himg hfin
  have hdeg : (G.incidenceSet v).ncard ≤ G.degree v := by
    rw [G.degree_eq_ncard_add_ncard hfin]
    exact Nat.le_add_right _ _
  exact hncard.trans hdeg

/-! ### Canonical Probability Space and Preferential Attachment Process -/

/-- Uniform probability measure on `[0, 1] ⊆ ℝ`. -/
noncomputable def unitUniform : Measure ℝ :=
  volume.restrict (Set.Icc (0 : ℝ) 1)

/-- `unitUniform` is a probability measure. -/
noncomputable instance instIsProbabilityMeasureUnitUniform : IsProbabilityMeasure unitUniform where
  measure_univ := by
    rw [unitUniform, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]

/-- Sample space `Ω = (ℕ × Fin 4) → ℝ` carrying independent `Uniform([0, 1])` coordinates
`(coinStep s, pickFirst s, pickSecond s, auxUnif s)` for each time `s : ℕ`. -/
abbrev PAOmega : Type := ℕ × Fin 4 → ℝ

/-- Canonical product probability measure on `PAOmega`. -/
noncomputable def paMeasure : Measure PAOmega :=
  Measure.infinitePi (fun _ : ℕ × Fin 4 ↦ unitUniform)

/-- Coordinate index set `{q : ℕ × Fin 4 | q.1 < t}` observable before step `t`. -/
def coordSetLt (t : ℕ) : Set (ℕ × Fin 4) := {q | q.1 < t}

/-- Natural filtration `ℱ_t` generated by coordinates strictly before step `t`
(`\label{eq:PArule}`). -/
def paFiltration : Filtration ℕ (inferInstance : MeasurableSpace PAOmega) where
  seq t := ⨆ (q : ℕ × Fin 4) (_ : q.1 < t),
    MeasurableSpace.comap (fun ω : PAOmega ↦ ω q) inferInstance
  mono' _ _ hst := iSup₂_mono' fun q hq ↦ ⟨q, lt_of_lt_of_le hq hst, le_rfl⟩
  le' _ := iSup₂_le fun q _ ↦ (measurable_pi_apply q).comap_le

/-- Independent i.i.d. `Uniform([0, 1])` sequence `(U_s)_{s ≥ 0}` (`clus_arxiv.tex:430`). -/
def auxUnif (s : ℕ) (ω : PAOmega) : ℝ := ω (s, 3)

/-- Unfolding lemma for `auxUnif`. -/
@[simp]
theorem auxUnif_apply (s : ℕ) (ω : PAOmega) : auxUnif s ω = ω (s, 3) := by simp [auxUnif]

/-- Cumulative sum of degrees of vertices `1, ..., k` in `G`. -/
noncomputable def cumDeg (G : Graph ℕ ℕ) (k : ℕ) : ℕ :=
  ∑ v ∈ Finset.Icc 1 k, G.degree v

/-- Preferential-attachment vertex selector from a uniform threshold `x ∈ [0, 1]`. -/
noncomputable def pickByDegree (G : Graph ℕ ℕ) (n s : ℕ) (x : ℝ) : ℕ := by
  classical
  exact if h : ∃ u ∈ Finset.Icc 1 n,
      (cumDeg G (u - 1) : ℝ) / (2 * (s : ℝ)) ≤ x ∧
        x < (cumDeg G u : ℝ) / (2 * (s : ℝ))
  then Classical.choose h
  else 1

/-- For `1 ≤ n`, `pickByDegree G n s x` lies in `Set.Icc 1 n`. -/
lemma pickByDegree_mem {G : Graph ℕ ℕ} {n : ℕ} (hn : 1 ≤ n) (s : ℕ) (x : ℝ) :
    pickByDegree G n s x ∈ Set.Icc 1 n := by
  classical
  simp only [pickByDegree]
  split_ifs with h
  · exact Finset.mem_Icc.mp (Classical.choose_spec h).1
  · exact Set.left_mem_Icc.mpr hn

/-- Add a single new edge `e ∉ E(G)` joining `u, w ∈ V` to a multigraph `G` with `V(G) ⊆ V`. -/
def addSingleEdge (G : Graph ℕ ℕ) (V : Set ℕ) (e u w : ℕ)
    (hV : V(G) ⊆ V) (hu : u ∈ V) (hw : w ∈ V) (he : e ∉ E(G)) : Graph ℕ ℕ where
  vertexSet := V
  edgeSet := insert e E(G)
  IsLink f x y := (f = e ∧ ((x = u ∧ y = w) ∨ (x = w ∧ y = u))) ∨ G.IsLink f x y
  isLink_symm f _ := ⟨fun x y hxy ↦ by
    rcases hxy with ⟨rfl, h⟩ | h
    · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    · exact Or.inr h.symm⟩
  eq_or_eq_of_isLink_of_isLink f x y z w' h1 h2 := by
    rcases h1 with ⟨rfl, h1⟩ | h1 <;> rcases h2 with ⟨hfe, h2⟩ | h2
    · rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    · exact absurd h2.edge_mem he
    · exact absurd h1.edge_mem (hfe ▸ he)
    · exact G.eq_or_eq_of_isLink_of_isLink h1 h2
  edge_mem_iff_exists_isLink f := by
    simp only [Set.mem_insert_iff]
    constructor
    · rintro (rfl | hf)
      · exact ⟨u, w, Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩⟩
      · obtain ⟨x, y, hxy⟩ := (G.edge_mem_iff_exists_isLink f).mp hf
        exact ⟨x, y, Or.inr hxy⟩
    · rintro ⟨x, y, ⟨rfl, _⟩ | hxy⟩
      · exact Or.inl rfl
      · exact Or.inr ((G.edge_mem_iff_exists_isLink f).mpr ⟨x, y, hxy⟩)
  left_mem_of_isLink f x y hxy := by
    rcases hxy with ⟨_, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ | hxy
    · exact hu
    · exact hw
    · exact hV (G.left_mem_of_isLink hxy)

/-- Single transition step `G_s → G_{s+1}` adding edge `s + 1` (and vertex `n + 1` if `c ≤ p`). -/
noncomputable def stepGraph (p : ℝ) (s : ℕ) (G : Graph ℕ ℕ) (n : ℕ)
    (c x₁ x₂ : ℝ) : Graph ℕ ℕ × ℕ :=
  if h : V(G) = Set.Icc 1 n ∧ E(G) = Set.Icc 1 s ∧ 1 ≤ n then
    let u := pickByDegree G n s x₁
    let w := pickByDegree G n s x₂
    have hu : u ∈ Set.Icc 1 n := pickByDegree_mem h.2.2 s x₁
    have hw : w ∈ Set.Icc 1 n := pickByDegree_mem h.2.2 s x₂
    have he : s + 1 ∉ E(G) := by rw [h.2.1]; simp
    if c ≤ p then
      (addSingleEdge G (Set.Icc 1 (n + 1)) (s + 1) (n + 1) u
        (h.1 ▸ Set.Icc_subset_Icc_right (Nat.le_succ n))
        (Set.right_mem_Icc.mpr (by omega))
        (Set.Icc_subset_Icc_right (Nat.le_succ n) hu) he, n + 1)
    else
      (addSingleEdge G (Set.Icc 1 n) (s + 1) u w (h.1 ▸ Subset.rfl) hu hw he, n)
  else (G, n)

/-- Recursive state `(G_t, |V(G_t)|)` of the preferential attachment process with edge-steps. -/
noncomputable def paState (p : ℝ) : ℕ → PAOmega → Graph ℕ ℕ × ℕ
  | 0, _ => (Graph.bouquet 1 {1}, 1)
  | 1, _ => (Graph.bouquet 1 {1}, 1)
  | s + 2, ω =>
    let st := paState p (s + 1) ω
    stepGraph p (s + 1) st.1 st.2 (ω (s + 1, 0)) (ω (s + 1, 1)) (ω (s + 1, 2))

/-- The random multigraph `G_t` at time `t ≥ 1` (`\label{eq:PArule}`). -/
noncomputable def paGraph (p : ℝ) (t : ℕ) (ω : PAOmega) : Graph ℕ ℕ :=
  (paState p t ω).1

/-- Number of vertices `|V(G_t)|` at time `t ≥ 1`. -/
noncomputable def paNumVertices (p : ℝ) (t : ℕ) (ω : PAOmega) : ℕ :=
  (paState p t ω).2

/-- Arrival time `T_j` when the `j`-th vertex is added to the graph (`T_1 = 1`;
`clus_arxiv.tex:430`). -/
noncomputable def arrivalTime (p : ℝ) (j : ℕ) (ω : PAOmega) : ℕ :=
  sInf {t : ℕ | 1 ≤ t ∧ j ≤ paNumVertices p t ω}

/-- Unfolding lemma for `cumDeg`. -/
theorem cumDeg_def (G : Graph ℕ ℕ) (k : ℕ) :
    cumDeg G k = ∑ v ∈ Finset.Icc 1 k, G.degree v := by simp [cumDeg]

/-- Unfolding lemma for `pickByDegree`. -/
theorem pickByDegree_def (G : Graph ℕ ℕ) (n s : ℕ) (x : ℝ) :
    pickByDegree G n s x = by
      classical
      exact if h : ∃ u ∈ Finset.Icc 1 n,
          (cumDeg G (u - 1) : ℝ) / (2 * (s : ℝ)) ≤ x ∧
            x < (cumDeg G u : ℝ) / (2 * (s : ℝ))
      then Classical.choose h
      else 1 := by simp [pickByDegree]

/-- Vertex set of `addSingleEdge`. -/
@[simp]
theorem addSingleEdge_vertexSet (G : Graph ℕ ℕ) (V : Set ℕ) (e u w : ℕ)
    (hV : V(G) ⊆ V) (hu : u ∈ V) (hw : w ∈ V) (he : e ∉ E(G)) :
    V(addSingleEdge G V e u w hV hu hw he) = V := by simp [addSingleEdge]

/-- Edge set of `addSingleEdge`. -/
@[simp]
theorem addSingleEdge_edgeSet (G : Graph ℕ ℕ) (V : Set ℕ) (e u w : ℕ)
    (hV : V(G) ⊆ V) (hu : u ∈ V) (hw : w ∈ V) (he : e ∉ E(G)) :
    E(addSingleEdge G V e u w hV hu hw he) = insert e E(G) := by simp [addSingleEdge]

/-- Link relation of `addSingleEdge`. -/
@[simp]
theorem addSingleEdge_isLink_iff (G : Graph ℕ ℕ) (V : Set ℕ) (e u w : ℕ)
    (hV : V(G) ⊆ V) (hu : u ∈ V) (hw : w ∈ V) (he : e ∉ E(G)) (f x y : ℕ) :
    (addSingleEdge G V e u w hV hu hw he).IsLink f x y ↔
      (f = e ∧ ((x = u ∧ y = w) ∨ (x = w ∧ y = u))) ∨ G.IsLink f x y := by simp [addSingleEdge]

/-- Unfolding lemma for `stepGraph`. -/
theorem stepGraph_def (p : ℝ) (s : ℕ) (G : Graph ℕ ℕ) (n : ℕ) (c x₁ x₂ : ℝ) :
    stepGraph p s G n c x₁ x₂ =
      if h : V(G) = Set.Icc 1 n ∧ E(G) = Set.Icc 1 s ∧ 1 ≤ n then
        let u := pickByDegree G n s x₁
        let w := pickByDegree G n s x₂
        have hu : u ∈ Set.Icc 1 n := pickByDegree_mem h.2.2 s x₁
        have hw : w ∈ Set.Icc 1 n := pickByDegree_mem h.2.2 s x₂
        have he : s + 1 ∉ E(G) := by rw [h.2.1]; simp
        if c ≤ p then
          (addSingleEdge G (Set.Icc 1 (n + 1)) (s + 1) (n + 1) u
            (h.1 ▸ Set.Icc_subset_Icc_right (Nat.le_succ n))
            (Set.right_mem_Icc.mpr (by omega))
            (Set.Icc_subset_Icc_right (Nat.le_succ n) hu) he, n + 1)
        else
          (addSingleEdge G (Set.Icc 1 n) (s + 1) u w (h.1 ▸ Subset.rfl) hu hw he, n)
      else (G, n) := by simp [stepGraph]

/-- Unfolding lemma for `paGraph`. -/
theorem paGraph_def (p : ℝ) (t : ℕ) (ω : PAOmega) :
    paGraph p t ω = (paState p t ω).1 := by simp [paGraph]

/-- Unfolding lemma for `paNumVertices`. -/
theorem paNumVertices_def (p : ℝ) (t : ℕ) (ω : PAOmega) :
    paNumVertices p t ω = (paState p t ω).2 := by simp [paNumVertices]

/-- Unfolding lemma for `arrivalTime`. -/
theorem arrivalTime_def (p : ℝ) (j : ℕ) (ω : PAOmega) :
    arrivalTime p j ω = sInf {t : ℕ | 1 ≤ t ∧ j ≤ paNumVertices p t ω} := by simp [arrivalTime]

/-- Initial graph `paGraph p 1 ω` is `Graph.bouquet 1 {1}`. -/
@[simp]
theorem paGraph_one (p : ℝ) (ω : PAOmega) : paGraph p 1 ω = Graph.bouquet 1 {1} := by
  simp [paGraph, paState]

/-- Initial vertex count `paNumVertices p 1 ω` is `1`. -/
@[simp]
theorem paNumVertices_one (p : ℝ) (ω : PAOmega) : paNumVertices p 1 ω = 1 := by
  simp [paNumVertices, paState]

/-- Step recurrence for `paState p (s + 1)` when `1 ≤ s`. -/
lemma paState_succ (p : ℝ) {s : ℕ} (hs : 1 ≤ s) (ω : PAOmega) :
    paState p (s + 1) ω =
      stepGraph p s (paGraph p s ω) (paNumVertices p s ω)
        (ω (s, 0)) (ω (s, 1)) (ω (s, 2)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
  simp [paState, paGraph, paNumVertices]

/-- Unfolding lemma for `unitUniform`. -/
theorem unitUniform_def : unitUniform = volume.restrict (Set.Icc (0 : ℝ) 1) := by
  simp [unitUniform]

/-- Unfolding lemma for `paMeasure`. -/
theorem paMeasure_def : paMeasure = Measure.infinitePi (fun _ : ℕ × Fin 4 ↦ unitUniform) := by
  simp [paMeasure]

/-- Unfolding lemma for `coordSetLt`. -/
theorem coordSetLt_def (t : ℕ) : coordSetLt t = {q : ℕ × Fin 4 | q.1 < t} := by
  simp [coordSetLt]

/-- Unfolding lemma for `paFiltration`. -/
theorem paFiltration_apply (t : ℕ) :
    paFiltration t = ⨆ (q : ℕ × Fin 4) (_ : q.1 < t),
      MeasurableSpace.comap (fun ω : PAOmega ↦ ω q) inferInstance := by
  simp [paFiltration]

/-- Initial value `paState p 0 ω`. -/
@[simp]
theorem paState_zero (p : ℝ) (ω : PAOmega) : paState p 0 ω = (Graph.bouquet 1 {1}, 1) := by
  simp [paState]

/-- Initial value `paState p 1 ω`. -/
@[simp]
theorem paState_one (p : ℝ) (ω : PAOmega) : paState p 1 ω = (Graph.bouquet 1 {1}, 1) := by
  simp [paState]

end Papers.arxiv_1901_02486
