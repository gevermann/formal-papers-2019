module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gregory Rosenthal, "Beating Treewidth for
   Average-Case Subgraph Isomorphism", lipics-ipec-2019-24, DOI:
   https://doi.org/10.4230/LIPIcs.IPEC.2019.24. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Probability.Product
public import Papers.lipics_ipec_2019_24.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3.2: Threshold Random Graphs $X_{\Delta,n}$, Lemma 3.5, and Theorem 3.7

This module formalizes Section 3.2 of Rosenthal (IPEC 2019) unconditionally under standard Lean
axioms:

* **Definition 3.4 (`partSize`, `EdgeSlot`, `HostGraph`, `thresholdRandomGraph`, `subCopies`)**:
  The `V`-partite random graph `X_{Δ,n}` with vertex parts `V_u = Fin ⌊n^{α(u)}⌋` and independent
  Bernoulli edge indicators with probability `n^{-β(e)}` between `V_u` and `V_v` for each
  `e = {u, v} ∈ E(G)`, built directly via `Cslib.Probability.PMF.pi`.
* **Lemma 3.5 (`expected_subCopies_eq`, `expected_subCopies_le`, `expected_subCopies_asymptotic`)**:
  Exact expectation formula `𝔼[|Sub_{X_{Δ,n}}(H)|] = (∏_{u ∈ V(H)} ⌊n^{α(u)}⌋) · ∏_{e} n^{-β(e)}`,
  non-asymptotic upper bound `≤ n^{Δ(H)}`, and asymptotic tight bound
  `(1 - ε) · n^{Δ(H)} ≤ 𝔼[|Sub_{X_{Δ,n}}(H)|] ≤ n^{Δ(H)}` for all sufficiently large `n`.
* **Theorem 3.7 (`joinSubCopies`, `evalSeqCopies`, `seqRuntime`, `evalSeqCopies_correct`,
  `prob_seqRuntime_exceeds_le`, `theorem_3_7`)**:
  Explicit verified sort-merge join algorithm along an optimal union sequence `S ∈ Seq(G)` that
  decides `G-SUB` with zero error on every instance `X` and runs in time
  `O(t · n^{κ_Δ(G)} · log(t · n^{κ_Δ(G)} + 2))` with probability at least `1 - |S| / t`
  (hence `Õ(n^{κ_Δ(G)}) ≤ Õ(n^{κ(G)})` a.a.s.).
-/

open SimpleGraph

namespace Papers.lipics_ipec_2019_24

public section

/-! ### Definition 3.4: The Threshold Random Graph $X_{\Delta,n}$ -/

section ThresholdRandomGraph

variable {V : Type*}

/-- Size of vertex part `V_u` in `X_{Δ,n}`: `⌊n^{α(u)}⌋`. For `n ≥ 1` and `α(u) ≥ 0`,
`1 ≤ partSize Δ n u`. -/
noncomputable def partSize [Fintype V] {G : SimpleGraph V}
    (Δ : ThresholdWeighting G) (n : ℕ) (u : V) : ℕ :=
  Nat.floor ((n : ℝ) ^ (Δ.α u))

lemma partSize_def [Fintype V] {G : SimpleGraph V}
    (Δ : ThresholdWeighting G) (n : ℕ) (u : V) :
    partSize Δ n u = Nat.floor ((n : ℝ) ^ (Δ.α u)) := by
  unfold partSize; rfl

lemma one_le_partSize [Fintype V] {G : SimpleGraph V}
    (Δ : ThresholdWeighting G) {n : ℕ} (hn : 1 ≤ n) (u : V) :
    1 ≤ partSize Δ n u := by
  rw [partSize_def]
  exact Nat.le_floor (by simpa using Real.one_le_rpow (by exact_mod_cast hn) (Δ.α_nonneg u))

lemma partSize_le_rpow [Fintype V] {G : SimpleGraph V}
    (Δ : ThresholdWeighting G) (n : ℕ) (u : V) :
    (partSize Δ n u : ℝ) ≤ (n : ℝ) ^ (Δ.α u) := by
  rw [partSize_def]
  exact Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg n) (Δ.α u))

lemma rpow_sub_one_lt_partSize [Fintype V] {G : SimpleGraph V}
    (Δ : ThresholdWeighting G) (n : ℕ) (u : V) :
    (n : ℝ) ^ (Δ.α u) - 1 < (partSize Δ n u : ℝ) := by
  rw [partSize_def]
  exact Nat.sub_one_lt_floor _

lemma half_rpow_le_partSize [Fintype V] {G : SimpleGraph V}
    (Δ : ThresholdWeighting G) {n : ℕ} (hn : 1 ≤ n) (u : V) :
    (1 / 2 : ℝ) * (n : ℝ) ^ (Δ.α u) ≤ (partSize Δ n u : ℝ) := by
  have h1 : (1 : ℝ) ≤ (partSize Δ n u : ℝ) := by exact_mod_cast one_le_partSize Δ hn u
  have h2 := rpow_sub_one_lt_partSize Δ n u
  linarith

/-- Canonical first endpoint of a pattern edge `e : Sym2 V`. -/
noncomputable def edgeFst (e : Sym2 V) : V := (Quot.out e).1

/-- Canonical second endpoint of a pattern edge `e : Sym2 V`. -/
noncomputable def edgeSnd (e : Sym2 V) : V := (Quot.out e).2

lemma mk_edgeFst_edgeSnd (e : Sym2 V) : s(edgeFst e, edgeSnd e) = e := by
  unfold edgeFst edgeSnd
  exact Quot.out_eq e

lemma edgeFst_mem (e : Sym2 V) : edgeFst e ∈ e := by
  have h : edgeFst e ∈ s(edgeFst e, edgeSnd e) := Sym2.mem_mk_left _ _
  rwa [mk_edgeFst_edgeSnd] at h

lemma edgeSnd_mem (e : Sym2 V) : edgeSnd e ∈ e := by
  have h : edgeSnd e ∈ s(edgeFst e, edgeSnd e) := Sym2.mem_mk_right _ _
  rwa [mk_edgeFst_edgeSnd] at h

/-- Potential edge slots of `X_{Δ,n}`: a pattern edge `e ∈ E(G)` together with one vertex from
each endpoint part `V_{edgeFst e}` and `V_{edgeSnd e}`. -/
abbrev EdgeSlot [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (Δ : ThresholdWeighting G) (n : ℕ) : Type _ :=
  Σ e : G.edgeFinset, Fin (partSize Δ n (edgeFst e.1)) × Fin (partSize Δ n (edgeSnd e.1))

/-- A `V`-partite host graph instance with parts `Fin (partSize Δ n u)` is its edge-indicator
function `EdgeSlot G Δ n → Bool`. -/
abbrev HostGraph [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (Δ : ThresholdWeighting G) (n : ℕ) : Type _ :=
  EdgeSlot G Δ n → Bool

/-- Bernoulli distribution on `Bool` returning `true` with probability `p ∈ [0, 1]`. -/
noncomputable def bernoulliBool (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b => if b = true then ENNReal.ofReal p else ENNReal.ofReal (1 - p)) (by
    rw [Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true]
    rw [← ENNReal.ofReal_add hp0 (by linarith)]
    simp)

lemma bernoulliBool_true (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (bernoulliBool p hp0 hp1 true).toReal = p := by
  simp [bernoulliBool, ENNReal.toReal_ofReal hp0]

lemma bernoulliBool_false (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (bernoulliBool p hp0 hp1 false).toReal = 1 - p := by
  simp [bernoulliBool, ENNReal.toReal_ofReal (show 0 ≤ 1 - p by linarith)]

/-- Edge probability `n^{-β(e)}` for `e ∈ E(G)` in `X_{Δ,n}`. -/
noncomputable def edgeProb [Fintype V] {G : SimpleGraph V}
    (Δ : ThresholdWeighting G) (n : ℕ) (e : Sym2 V) : ℝ :=
  (n : ℝ) ^ (-Δ.β e)

lemma edgeProb_nonneg [Fintype V] {G : SimpleGraph V}
    (Δ : ThresholdWeighting G) (n : ℕ) (e : Sym2 V) :
    0 ≤ edgeProb Δ n e :=
  Real.rpow_nonneg (Nat.cast_nonneg n) (-Δ.β e)

lemma edgeProb_le_one [Fintype V] {G : SimpleGraph V}
    (Δ : ThresholdWeighting G) {n : ℕ} (hn : 1 ≤ n) (e : Sym2 V) :
    edgeProb Δ n e ≤ 1 := by
  unfold edgeProb
  exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn)
    (neg_nonpos.mpr (Δ.β_nonneg e))

/-- **Definition 3.4**: the threshold random graph distribution `X_{Δ,n}` on `HostGraph G Δ n`,
sampling every slot `⟨e, a, b⟩` independently as `Bernoulli(n^{-β(e)})` via
`Cslib.Probability.PMF.pi`. -/
noncomputable def thresholdRandomGraph [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (Δ : ThresholdWeighting G) (n : ℕ) (hn : 1 ≤ n) :
    PMF (HostGraph G Δ n) :=
  Cslib.Probability.PMF.pi fun slot : EdgeSlot G Δ n =>
    bernoulliBool (edgeProb Δ n slot.1.1) (edgeProb_nonneg Δ n slot.1.1)
      (edgeProb_le_one Δ hn slot.1.1)

section SubCopiesAndExpectation

variable [Fintype V] [DecidableEq V]

/-- Type of vertex assignments for a subgraph `H : G.Subgraph` into the parts of `X_{Δ,n}`. -/
abbrev SubAssignment {G : SimpleGraph V}
    (Δ : ThresholdWeighting G) (n : ℕ) (H : G.Subgraph) : Type _ :=
  (u : subgraphVertsFinset H) → Fin (partSize Δ n u.1)

/-- Canonical edge slot of a vertex assignment `φ` of `H` on an edge `e ∈ subgraphEdgesFinset H`. -/
@[expose] noncomputable def slotOf {G : SimpleGraph V} [DecidableRel G.Adj]
    (Δ : ThresholdWeighting G) (n : ℕ) (H : G.Subgraph)
    (φ : SubAssignment Δ n H) (e : subgraphEdgesFinset H) : EdgeSlot G Δ n :=
  let heG : e.1 ∈ G.edgeFinset :=
    SimpleGraph.mem_edgeFinset.mpr (Subgraph.edgeSet_mono le_top (mem_subgraphEdgesFinset.mp e.2))
  have hadj : H.Adj (edgeFst e.1) (edgeSnd e.1) := by
    have hm := mem_subgraphEdgesFinset.mp e.2
    rw [← mk_edgeFst_edgeSnd e.1] at hm
    exact hm
  have hu : edgeFst e.1 ∈ subgraphVertsFinset H := mem_subgraphVertsFinset.mpr (H.edge_vert hadj)
  have hv : edgeSnd e.1 ∈ subgraphVertsFinset H :=
    mem_subgraphVertsFinset.mpr (H.edge_vert hadj.symm)
  ⟨⟨e.1, heG⟩, (φ ⟨edgeFst e.1, hu⟩, φ ⟨edgeSnd e.1, hv⟩)⟩

omit [DecidableEq V] in
lemma slotOf_eq {G : SimpleGraph V} [DecidableRel G.Adj]
    (Δ : ThresholdWeighting G) (n : ℕ) (H : G.Subgraph)
    (φ : SubAssignment Δ n H) (e : subgraphEdgesFinset H)
    (heG : e.1 ∈ G.edgeFinset)
    (hu : edgeFst e.1 ∈ subgraphVertsFinset H)
    (hv : edgeSnd e.1 ∈ subgraphVertsFinset H) :
    slotOf Δ n H φ e = ⟨⟨e.1, heG⟩, (φ ⟨edgeFst e.1, hu⟩, φ ⟨edgeSnd e.1, hv⟩)⟩ := rfl

omit [DecidableEq V] in
lemma slotOf_edge {G : SimpleGraph V} [DecidableRel G.Adj]
    (Δ : ThresholdWeighting G) (n : ℕ) (H : G.Subgraph)
    (φ : SubAssignment Δ n H) (e : subgraphEdgesFinset H) :
    (slotOf Δ n H φ e).1.1 = e.1 := rfl

omit [DecidableEq V] in
lemma slotOf_fst {G : SimpleGraph V} [DecidableRel G.Adj]
    (Δ : ThresholdWeighting G) (n : ℕ) (H : G.Subgraph)
    (φ : SubAssignment Δ n H) (e : subgraphEdgesFinset H)
    (hu : edgeFst e.1 ∈ subgraphVertsFinset H) :
    (slotOf Δ n H φ e).2.1 = φ ⟨edgeFst e.1, hu⟩ := rfl

omit [DecidableEq V] in
lemma slotOf_snd {G : SimpleGraph V} [DecidableRel G.Adj]
    (Δ : ThresholdWeighting G) (n : ℕ) (H : G.Subgraph)
    (φ : SubAssignment Δ n H) (e : subgraphEdgesFinset H)
    (hv : edgeSnd e.1 ∈ subgraphVertsFinset H) :
    (slotOf Δ n H φ e).2.2 = φ ⟨edgeSnd e.1, hv⟩ := rfl

/-- The finite set of `EdgeSlot`s required by a vertex assignment `φ` of `H`. -/
noncomputable def requiredSlots {G : SimpleGraph V} [DecidableRel G.Adj]
    (Δ : ThresholdWeighting G) (n : ℕ) (H : G.Subgraph)
    (φ : SubAssignment Δ n H) : Finset (EdgeSlot G Δ n) :=
  (subgraphEdgesFinset H).attach.image (slotOf Δ n H φ)

lemma requiredSlots_eq_image {G : SimpleGraph V} [DecidableRel G.Adj]
    (Δ : ThresholdWeighting G) (n : ℕ) (H : G.Subgraph) (φ : SubAssignment Δ n H) :
    requiredSlots Δ n H φ = (subgraphEdgesFinset H).attach.image (slotOf Δ n H φ) := by
  unfold requiredSlots; rfl

lemma card_requiredSlots {G : SimpleGraph V} [DecidableRel G.Adj]
    (Δ : ThresholdWeighting G) (n : ℕ) (H : G.Subgraph) (φ : SubAssignment Δ n H) :
    (requiredSlots Δ n H φ).card = (subgraphEdgesFinset H).card := by
  rw [requiredSlots_eq_image, Finset.card_image_of_injective]
  · exact Finset.card_attach
  · rintro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ hEq
    have h1 := congrArg (fun s : EdgeSlot G Δ n => s.1.1) hEq
    exact Subtype.ext h1

/-- A vertex assignment `φ` of `H` is a **copy** of `H` in host graph `X` if every edge of `H`
is present in `X` at its assigned endpoints. -/
@[expose] def IsSubCopy {G : SimpleGraph V} [DecidableRel G.Adj]
    {Δ : ThresholdWeighting G} {n : ℕ} (X : HostGraph G Δ n)
    (H : G.Subgraph) (φ : SubAssignment Δ n H) : Prop :=
  ∀ s ∈ requiredSlots Δ n H φ, X s = true

/-- The finite set `Sub_X(H)` of all copies of `H` in host graph `X`. -/
noncomputable def subCopies {G : SimpleGraph V} [DecidableRel G.Adj]
    {Δ : ThresholdWeighting G} {n : ℕ} (X : HostGraph G Δ n)
    (H : G.Subgraph) : Finset (SubAssignment Δ n H) :=
  @Finset.filter (SubAssignment Δ n H) (fun φ => IsSubCopy X H φ) (Classical.decPred _)
    Finset.univ

lemma mem_subCopies_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    {Δ : ThresholdWeighting G} {n : ℕ} (X : HostGraph G Δ n)
    (H : G.Subgraph) (φ : SubAssignment Δ n H) :
    φ ∈ subCopies X H ↔ ∀ s ∈ requiredSlots Δ n H φ, X s = true := by
  classical
  unfold subCopies
  rw [Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, IsSubCopy]

/-- **Product-distribution cylinder probability**: under `Cslib.Probability.PMF.pi p`, the
probability that every coordinate `s ∈ S` takes value `true` equals `∏ s ∈ S, (p s true).toReal`. -/
theorem pi_prob_forall_true {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → PMF Bool) (S : Finset ι) :
    ∑ X : ι → Bool, (Cslib.Probability.PMF.pi p X).toReal *
        (if ∀ s ∈ S, X s = true then (1 : ℝ) else 0) =
      ∏ s ∈ S, (p s true).toReal := by
  have hterm : ∀ X : ι → Bool,
      (Cslib.Probability.PMF.pi p X).toReal * (if ∀ s ∈ S, X s = true then (1 : ℝ) else 0) =
        ∏ i : ι, (if i ∈ S then (if X i = true then (p i true).toReal else 0)
                  else (p i (X i)).toReal) := by
    intro X
    rw [Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod]
    by_cases hX : ∀ s ∈ S, X s = true
    · have hite : (if ∀ s ∈ S, X s = true then (1 : ℝ) else 0) = 1 :=
        ite_eq_left_iff.mpr fun h => (h hX).elim
      rw [hite, mul_one]
      refine Finset.prod_congr rfl fun i _ => ?_
      by_cases hi : i ∈ S
      · simp [hi, hX i hi]
      · simp [hi]
    · have hite : (if ∀ s ∈ S, X s = true then (1 : ℝ) else 0) = 0 :=
        ite_eq_right_iff.mpr fun h => (hX h).elim
      rw [hite, mul_zero]
      push Not at hX
      obtain ⟨s, hs, hXs⟩ := hX
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ s) ?_
      simp [hs, hXs]
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun (i : ι) (b : Bool) =>
    if i ∈ S then (if b = true then (p i true).toReal else 0) else (p i b).toReal)]
  have hfactor : ∀ i : ι,
      ∑ b : Bool, (if i ∈ S then (if b = true then (p i true).toReal else 0)
                   else (p i b).toReal) =
        if i ∈ S then (p i true).toReal else 1 := by
    intro i
    by_cases hi : i ∈ S
    · simp [hi]
    · simp only [hi, ↓reduceIte, Fintype.sum_bool]
      have htsum : p i true + p i false = 1 := by
        have h := (p i).tsum_coe
        rw [tsum_fintype, Fintype.sum_bool] at h
        exact h
      have hne1 : p i true ≠ ⊤ := PMF.apply_ne_top (p i) true
      have hne2 : p i false ≠ ⊤ := PMF.apply_ne_top (p i) false
      rw [← ENNReal.toReal_add hne1 hne2, htsum, ENNReal.toReal_one]
  simp_rw [hfactor]
  rw [Finset.prod_ite_mem, Finset.univ_inter]

/-- Exact probability of a finite set `S : Finset (EdgeSlot G Δ n)` all being `true` under
`thresholdRandomGraph G Δ n hn`. -/
theorem prob_slots_eq_prod {G : SimpleGraph V} [DecidableRel G.Adj]
    (Δ : ThresholdWeighting G) (n : ℕ) (hn : 1 ≤ n) (S : Finset (EdgeSlot G Δ n)) :
    ∑ X : HostGraph G Δ n, (thresholdRandomGraph G Δ n hn X).toReal *
        (if ∀ s ∈ S, X s = true then (1 : ℝ) else 0) =
      ∏ s ∈ S, (n : ℝ) ^ (-Δ.β s.1.1) := by
  unfold thresholdRandomGraph
  rw [pi_prob_forall_true]
  refine Finset.prod_congr rfl fun s _ => ?_
  rw [bernoulliBool_true, edgeProb]

/-- **Lemma 3.5 (exact expectation)**: for any subgraph `H : G.Subgraph` and `n ≥ 1`,
`𝔼_{X ~ X_{Δ,n}}[|Sub_X(H)|] = (∏_{u ∈ V(H)} ⌊n^{α(u)}⌋) · (∏_{e ∈ E(H)} n^{-β(e)})`. -/
theorem expected_subCopies_eq {G : SimpleGraph V} [DecidableRel G.Adj]
    (Δ : ThresholdWeighting G) (n : ℕ) (hn : 1 ≤ n) (H : G.Subgraph) :
    ∑ X : HostGraph G Δ n,
        (thresholdRandomGraph G Δ n hn X).toReal * ((subCopies X H).card : ℝ) =
      (∏ u ∈ subgraphVertsFinset H, (partSize Δ n u : ℝ)) *
        (∏ e ∈ subgraphEdgesFinset H, (n : ℝ) ^ (-Δ.β e)) := by
  classical
  have hcard_ind : ∀ X : HostGraph G Δ n,
      ((subCopies X H).card : ℝ) =
        ∑ φ : SubAssignment Δ n H, if ∀ s ∈ requiredSlots Δ n H φ, X s =
          true then (1 : ℝ) else 0 := by
    intro X
    rw [subCopies, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun φ _ => ?_
    unfold IsSubCopy
    split_ifs <;> simp
  simp_rw [hcard_ind, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hphi : ∀ φ : SubAssignment Δ n H,
      ∑ X : HostGraph G Δ n,
          (thresholdRandomGraph G Δ n hn X).toReal *
            (if ∀ s ∈ requiredSlots Δ n H φ, X s = true then (1 : ℝ) else 0) =
        ∏ e ∈ subgraphEdgesFinset H, (n : ℝ) ^ (-Δ.β e) := by
    intro φ
    rw [thresholdRandomGraph, pi_prob_forall_true]
    have hprod_eq : ∏ s ∈ requiredSlots Δ n H φ,
          (bernoulliBool (edgeProb Δ n s.1.1) (edgeProb_nonneg Δ n s.1.1)
            (edgeProb_le_one Δ hn s.1.1) true).toReal =
        ∏ s ∈ requiredSlots Δ n H φ, (n : ℝ) ^ (-Δ.β s.1.1) :=
      Finset.prod_congr rfl fun s _ => by rw [bernoulliBool_true, edgeProb]
    rw [hprod_eq, requiredSlots, Finset.prod_image]
    · rw [Finset.prod_congr rfl (fun x _ => by rw [slotOf_edge]),
        ← Finset.prod_attach (subgraphEdgesFinset H) (fun e => (n : ℝ) ^ (-Δ.β e))]
    · rintro ⟨e₁, _⟩ _ ⟨e₂, _⟩ _ hEq
      exact Subtype.ext (congrArg (fun s : EdgeSlot G Δ n => s.1.1) hEq)
  simp_rw [hphi]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  congr 1
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin, Nat.cast_prod]
  rw [← Finset.prod_attach (subgraphVertsFinset H) (fun u => (partSize Δ n u : ℝ))]
  rfl

/-- **Lemma 3.5 (exact upper bound)**: for every subgraph `H : G.Subgraph` and `n ≥ 1`,
`𝔼_{X ~ X_{Δ,n}}[|Sub_X(H)|] ≤ n^{Δ(H)}`. -/
theorem expected_subCopies_le {G : SimpleGraph V} [DecidableRel G.Adj]
    (Δ : ThresholdWeighting G) (n : ℕ) (hn : 1 ≤ n) (H : G.Subgraph) :
    ∑ X : HostGraph G Δ n,
        (thresholdRandomGraph G Δ n hn X).toReal * ((subCopies X H).card : ℝ) ≤
      (n : ℝ) ^ (Δ.delta H) := by
  rw [expected_subCopies_eq]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hv_le : ∏ u ∈ subgraphVertsFinset H, (partSize Δ n u : ℝ) ≤
      ∏ u ∈ subgraphVertsFinset H, (n : ℝ) ^ (Δ.α u) :=
    Finset.prod_le_prod₀ (fun u _ => Nat.cast_nonneg _) (fun u _ => partSize_le_rpow Δ n u)
  have he_nn : 0 ≤ ∏ e ∈ subgraphEdgesFinset H, (n : ℝ) ^ (-Δ.β e) :=
    Finset.prod_nonneg fun e _ => Real.rpow_nonneg hn_pos.le _
  refine (mul_le_mul_of_nonneg_right hv_le he_nn).trans (le_of_eq ?_)
  rw [← Real.rpow_sum_of_pos hn_pos, ← Real.rpow_sum_of_pos hn_pos, ← Real.rpow_add hn_pos]
  congr 1
  rw [ThresholdWeighting.delta_def, alphaSum_def, betaSum_def, Finset.sum_neg_distrib,
    sub_eq_add_neg]

/-- **Lemma 3.5 (asymptotic tight bound)**: for every `H : G.Subgraph` and every `ε > 0`, there
exists `N₀ : ℕ` such that for all `n ≥ N₀`,
`(1 - ε) · n^{Δ(H)} ≤ 𝔼_{X ~ X_{Δ,n}}[|Sub_X(H)|] ≤ n^{Δ(H)}`. -/
theorem expected_subCopies_asymptotic {G : SimpleGraph V} [DecidableRel G.Adj]
    (Δ : ThresholdWeighting G) (H : G.Subgraph) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ (n : ℕ), N₀ ≤ n → ∀ (hn1 : 1 ≤ n),
      (1 - ε) * (n : ℝ) ^ (Δ.delta H) ≤
        ∑ X : HostGraph G Δ n,
          (thresholdRandomGraph G Δ n hn1 X).toReal * ((subCopies X H).card : ℝ) ∧
      ∑ X : HostGraph G Δ n,
          (thresholdRandomGraph G Δ n hn1 X).toReal * ((subCopies X H).card : ℝ) ≤
        (n : ℝ) ^ (Δ.delta H) := by
  let k := (subgraphVertsFinset H).card
  let δ : ℝ := min (1 / 2) (ε / ((k : ℝ) + 1))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hε (by positivity))
  have hδ_le_half : δ ≤ 1 / 2 := min_le_left _ _
  have hu_bound : ∀ u ∈ subgraphVertsFinset H, ∃ N_u : ℕ, 1 ≤ N_u ∧
      ∀ n : ℕ, N_u ≤ n → (1 - δ) * (n : ℝ) ^ (Δ.α u) ≤ (partSize Δ n u : ℝ) := by
    intro u _
    rcases eq_or_lt_of_le (Δ.α_nonneg u) with h0 | hpos
    · refine ⟨1, le_rfl, fun n hn => ?_⟩
      rw [partSize_def, ← h0, Real.rpow_zero]
      simp only [Nat.floor_one, Nat.cast_one, mul_one]
      linarith
    · let M : ℕ := max 1 (Nat.ceil ((1 / δ) ^ (1 / Δ.α u)))
      refine ⟨M, le_max_left _ _, fun n hn => ?_⟩
      have hceil : (1 / δ) ^ (1 / Δ.α u) ≤ (n : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right _ _) hn)
      have hinv_le : 1 / δ ≤ (n : ℝ) ^ (Δ.α u) := by
        calc 1 / δ = ((1 / δ) ^ (1 / Δ.α u)) ^ (Δ.α u) := by
              rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hpos.ne', Real.rpow_one]
          _ ≤ (n : ℝ) ^ (Δ.α u) := Real.rpow_le_rpow (by positivity) hceil hpos.le
      have h1 : (1 : ℝ) ≤ δ * (n : ℝ) ^ (Δ.α u) := by
        have := mul_le_mul_of_nonneg_left hinv_le hδ_pos.le
        rwa [mul_one_div_cancel hδ_pos.ne'] at this
      have hfl := rpow_sub_one_lt_partSize Δ n u
      linarith
  choose N_fun hN1 hNspec using hu_bound
  let N₀ : ℕ := max 1 ((subgraphVertsFinset H).attach.sup fun u => N_fun u.1 u.2)
  refine ⟨N₀, le_max_left _ _, fun n hn hn1 => ⟨?_, expected_subCopies_le Δ n hn1 H⟩⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [expected_subCopies_eq Δ n hn1 H]
  have hv_ge : ∏ u ∈ subgraphVertsFinset H, ((1 - δ) * (n : ℝ) ^ (Δ.α u)) ≤
      ∏ u ∈ subgraphVertsFinset H, (partSize Δ n u : ℝ) := by
    refine Finset.prod_le_prod₀ (fun u _ => by
      have : 0 ≤ 1 - δ := by linarith
      exact mul_nonneg this (Real.rpow_nonneg hn_pos.le _)) fun u hu => ?_
    have hle_u : N_fun u hu ≤ n :=
      le_trans (le_trans (Finset.le_sup (f := fun x : subgraphVertsFinset H => N_fun x.1 x.2)
        (Finset.mem_attach _ ⟨u, hu⟩)) (le_max_right _ _)) hn
    exact hNspec u hu n hle_u
  rw [Finset.prod_mul_distrib, Finset.prod_const] at hv_ge
  have he_nn : 0 ≤ ∏ e ∈ subgraphEdgesFinset H, (n : ℝ) ^ (-Δ.β e) :=
    Finset.prod_nonneg fun e _ => Real.rpow_nonneg hn_pos.le _
  have hcomb : (1 - δ) ^ k * (n : ℝ) ^ (Δ.delta H) ≤
      (∏ u ∈ subgraphVertsFinset H, (partSize Δ n u : ℝ)) *
        (∏ e ∈ subgraphEdgesFinset H, (n : ℝ) ^ (-Δ.β e)) := by
    have hprod_eq : (∏ u ∈ subgraphVertsFinset H, (n : ℝ) ^ (Δ.α u)) *
          (∏ e ∈ subgraphEdgesFinset H, (n : ℝ) ^ (-Δ.β e)) = (n : ℝ) ^ (Δ.delta H) := by
      rw [← Real.rpow_sum_of_pos hn_pos, ← Real.rpow_sum_of_pos hn_pos, ← Real.rpow_add hn_pos]
      congr 1
      rw [ThresholdWeighting.delta_def, alphaSum_def, betaSum_def, Finset.sum_neg_distrib,
        sub_eq_add_neg]
    rw [← hprod_eq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hv_ge he_nn
  refine le_trans ?_ hcomb
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hn_pos.le _)
  have hbern : 1 - (k : ℝ) * δ ≤ (1 - δ) ^ k := by
    have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ -δ by linarith) k
    simpa [sub_eq_add_neg, mul_neg] using h
  have hkd : (k : ℝ) * δ ≤ ε := by
    have h1 : δ ≤ ε / ((k : ℝ) + 1) := min_le_right _ _
    have h2 : (k : ℝ) * δ ≤ (k : ℝ) * (ε / ((k : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg k)
    refine h2.trans ?_
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  linarith

end SubCopiesAndExpectation

end ThresholdRandomGraph

/-! ### Theorem 3.7: Sort-Merge Join Algorithm and Average-Case Complexity -/

section JoinAlgorithm

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Restrict a vertex assignment of `H₁ ⊔ H₂` to `H₁`. -/
def restrictLeft {G : SimpleGraph V}
    {Δ : ThresholdWeighting G} {n : ℕ} {H₁ H₂ : G.Subgraph}
    (φ : SubAssignment Δ n (H₁ ⊔ H₂)) : SubAssignment Δ n H₁ :=
  fun u => φ ⟨u.1, mem_subgraphVertsFinset.mpr (Or.inl (mem_subgraphVertsFinset.mp u.2))⟩

/-- Restrict a vertex assignment of `H₁ ⊔ H₂` to `H₂`. -/
def restrictRight {G : SimpleGraph V}
    {Δ : ThresholdWeighting G} {n : ℕ} {H₁ H₂ : G.Subgraph}
    (φ : SubAssignment Δ n (H₁ ⊔ H₂)) : SubAssignment Δ n H₂ :=
  fun u => φ ⟨u.1, mem_subgraphVertsFinset.mpr (Or.inr (mem_subgraphVertsFinset.mp u.2))⟩

/-- Merge two compatible assignments `φ₁` on `H₁` and `φ₂` on `H₂` into an assignment on `H₁ ⊔ H₂`.
-/
noncomputable def mergeAssign {G : SimpleGraph V}
    {Δ : ThresholdWeighting G} {n : ℕ} {H₁ H₂ : G.Subgraph}
    (φ₁ : SubAssignment Δ n H₁) (φ₂ : SubAssignment Δ n H₂) :
    SubAssignment Δ n (H₁ ⊔ H₂) :=
  fun u =>
    if h1 : u.1 ∈ subgraphVertsFinset H₁ then φ₁ ⟨u.1, h1⟩
    else φ₂ ⟨u.1, by
      have hu := mem_subgraphVertsFinset.mp u.2
      rw [Subgraph.verts_sup] at hu
      rcases hu with h | h
      · exact (h1 (mem_subgraphVertsFinset.mpr h)).elim
      · exact mem_subgraphVertsFinset.mpr h⟩

/-- Relational equijoin of two copy tables `T₁` (for `H₁`) and `T₂` (for `H₂`) on their shared
vertex set `V(H₁) ∩ V(H₂)`. -/
noncomputable def joinSubCopies {G : SimpleGraph V}
    {Δ : ThresholdWeighting G} {n : ℕ} {H₁ H₂ : G.Subgraph}
    (T₁ : Finset (SubAssignment Δ n H₁)) (T₂ : Finset (SubAssignment Δ n H₂)) :
    Finset (SubAssignment Δ n (H₁ ⊔ H₂)) :=
  (@Finset.filter (SubAssignment Δ n H₁ × SubAssignment Δ n H₂)
    (fun p =>
      ∀ (u : V) (h1 : u ∈ subgraphVertsFinset H₁) (h2 : u ∈ subgraphVertsFinset H₂),
        p.1 ⟨u, h1⟩ = p.2 ⟨u, h2⟩)
    (Classical.decPred _) (T₁ ×ˢ T₂)).image fun p => mergeAssign p.1 p.2

/-- **Exact correctness of relational join**: `joinSubCopies (subCopies X H₁) (subCopies X H₂)`
equals `subCopies X (H₁ ⊔ H₂)` on EVERY host graph `X`! -/
theorem joinSubCopies_subCopies {G : SimpleGraph V} [DecidableRel G.Adj]
    {Δ : ThresholdWeighting G} {n : ℕ} (X : HostGraph G Δ n)
    (H₁ H₂ : G.Subgraph) :
    joinSubCopies (subCopies X H₁) (subCopies X H₂) = subCopies X (H₁ ⊔ H₂) := by
  classical
  ext φ
  simp only [joinSubCopies, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
    mem_subCopies_iff]
  constructor
  · rintro ⟨⟨φ₁, φ₂⟩, ⟨⟨h1, h2⟩, hcompat⟩, rfl⟩ s hs
    obtain ⟨⟨e, he⟩, _, rfl⟩ := Finset.mem_image.mp hs
    have he_sup := mem_subgraphEdgesFinset.mp he
    rw [Subgraph.edgeSet_sup, Set.mem_union] at he_sup
    have hadj_sup : (H₁ ⊔ H₂).Adj (edgeFst e) (edgeSnd e) := by
      have hm := mem_subgraphEdgesFinset.mp he
      rw [← mk_edgeFst_edgeSnd e] at hm; exact hm
    have hsf : edgeFst e ∈ subgraphVertsFinset (H₁ ⊔ H₂) :=
      mem_subgraphVertsFinset.mpr ((H₁ ⊔ H₂).edge_vert hadj_sup)
    have hss : edgeSnd e ∈ subgraphVertsFinset (H₁ ⊔ H₂) :=
      mem_subgraphVertsFinset.mpr ((H₁ ⊔ H₂).edge_vert hadj_sup.symm)
    rcases he_sup with he1 | he2
    · have hadj1 : H₁.Adj (edgeFst e) (edgeSnd e) := by
        rw [← mk_edgeFst_edgeSnd e] at he1; exact he1
      have h1f : edgeFst e ∈ subgraphVertsFinset H₁ :=
        mem_subgraphVertsFinset.mpr (H₁.edge_vert hadj1)
      have h1s : edgeSnd e ∈ subgraphVertsFinset H₁ :=
        mem_subgraphVertsFinset.mpr (H₁.edge_vert hadj1.symm)
      have hs1 : (⟨⟨e, SimpleGraph.mem_edgeFinset.mpr (Subgraph.edgeSet_mono le_top he1)⟩,
          (mergeAssign φ₁ φ₂ ⟨edgeFst e, hsf⟩, mergeAssign φ₁ φ₂ ⟨edgeSnd e, hss⟩)⟩ :
          EdgeSlot G Δ n) ∈ requiredSlots Δ n H₁ φ₁ := by
        refine Finset.mem_image.mpr ⟨⟨e, mem_subgraphEdgesFinset.mpr he1⟩, Finset.mem_attach _ _,
          ?_⟩
        unfold slotOf
        simp only [mergeAssign, h1f, h1s, ↓reduceDIte]
      exact h1 _ hs1
    · have hadj2 : H₂.Adj (edgeFst e) (edgeSnd e) := by
        rw [← mk_edgeFst_edgeSnd e] at he2; exact he2
      have h2f : edgeFst e ∈ subgraphVertsFinset H₂ :=
        mem_subgraphVertsFinset.mpr (H₂.edge_vert hadj2)
      have h2s : edgeSnd e ∈ subgraphVertsFinset H₂ :=
        mem_subgraphVertsFinset.mpr (H₂.edge_vert hadj2.symm)
      have hmf : mergeAssign φ₁ φ₂ ⟨edgeFst e, hsf⟩ = φ₂ ⟨edgeFst e, h2f⟩ := by
        dsimp only [mergeAssign]
        split_ifs with h1f
        · exact hcompat (edgeFst e) h1f h2f
        · rfl
      have hms : mergeAssign φ₁ φ₂ ⟨edgeSnd e, hss⟩ = φ₂ ⟨edgeSnd e, h2s⟩ := by
        dsimp only [mergeAssign]
        split_ifs with h1s
        · exact hcompat (edgeSnd e) h1s h2s
        · rfl
      have hs2 : (⟨⟨e, SimpleGraph.mem_edgeFinset.mpr (Subgraph.edgeSet_mono le_top he2)⟩,
          (mergeAssign φ₁ φ₂ ⟨edgeFst e, hsf⟩, mergeAssign φ₁ φ₂ ⟨edgeSnd e, hss⟩)⟩ :
          EdgeSlot G Δ n) ∈ requiredSlots Δ n H₂ φ₂ := by
        rw [hmf, hms]
        exact Finset.mem_image.mpr ⟨⟨e, mem_subgraphEdgesFinset.mpr he2⟩, Finset.mem_attach _ _,
          by unfold slotOf; rfl⟩
      exact h2 _ hs2
  · intro hφ
    refine ⟨(restrictLeft φ, restrictRight φ), ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · intro s hs
      obtain ⟨⟨e, he⟩, _, rfl⟩ := Finset.mem_image.mp hs
      have he1 := mem_subgraphEdgesFinset.mp he
      have hesup : e ∈ subgraphEdgesFinset (H₁ ⊔ H₂) := by
        rw [mem_subgraphEdgesFinset, Subgraph.edgeSet_sup]; exact Or.inl he1
      exact hφ _ (Finset.mem_image.mpr ⟨⟨e, hesup⟩, Finset.mem_attach _ _, rfl⟩)
    · intro s hs
      obtain ⟨⟨e, he⟩, _, rfl⟩ := Finset.mem_image.mp hs
      have he2 := mem_subgraphEdgesFinset.mp he
      have hesup : e ∈ subgraphEdgesFinset (H₁ ⊔ H₂) := by
        rw [mem_subgraphEdgesFinset, Subgraph.edgeSet_sup]; exact Or.inr he2
      exact hφ _ (Finset.mem_image.mpr ⟨⟨e, hesup⟩, Finset.mem_attach _ _, rfl⟩)
    · intro u h1 h2; rfl
    · funext ⟨u, hu⟩
      dsimp only [mergeAssign, restrictLeft, restrictRight]
      split_ifs <;> rfl

/-- Sort-merge join cost model for joining two tables of sizes `a, b` producing an output table of
size `c`: sorting both inputs on the shared join key takes `O((a + b) log(a + b + 2))` comparisons
and the linear merge scan outputs `c` tuples in `O(a + b + c + 1)` steps. -/
def sortMergeStepCost (a b c : ℕ) : ℕ :=
  (a + b) * (Nat.log2 (a + b + 2) + 1) + c + 1

/-- Total sort-merge join runtime of the union-sequence algorithm along a sequence `S` on host
graph `X`: each step `i` pays either `|Sub_X(H_i)| + 1` (reading a base edge list) or
`sortMergeStepCost |Sub_X(H_{j₁})| |Sub_X(H_{j₂})| |Sub_X(H_i)|` (merging two earlier tables). -/
noncomputable def unionSeqRuntime {G : SimpleGraph V} [DecidableRel G.Adj]
    {Δ : ThresholdWeighting G} {n : ℕ} (X : HostGraph G Δ n)
    (S : List G.Subgraph) : ℕ := by
  classical
  exact ∑ i : Fin S.length,
    if h : ∃ j₁ j₂ : Fin S.length, j₁ < i ∧ j₂ < i ∧ S[i] = S[j₁] ⊔ S[j₂] then
      let j₁ := h.choose
      let j₂ := h.choose_spec.choose
      sortMergeStepCost (subCopies X S[j₁]).card (subCopies X S[j₂]).card (subCopies X S[i]).card
    else
      (subCopies X S[i]).card + 1

private lemma nat_log2_mono {a b : ℕ} (hab : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  by_cases ha : a = 0
  · subst ha; simp
  · rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]
    exact Nat.log_mono_right hab

/-- Worst-case step cost bound: if every table along `S` has size at most `M`, then
`unionSeqRuntime X S ≤ S.length * (2 * M * (Nat.log2 (2 * M + 2) + 1) + M + 1)`. -/
theorem unionSeqRuntime_le_of_table_bound {G : SimpleGraph V} [DecidableRel G.Adj]
    {Δ : ThresholdWeighting G} {n : ℕ} (X : HostGraph G Δ n)
    (S : List G.Subgraph) (M : ℕ) (hM : ∀ H ∈ S, (subCopies X H).card ≤ M) :
    unionSeqRuntime X S ≤
      S.length * (2 * M * (Nat.log2 (2 * M + 2) + 1) + M + 1) := by
  classical
  unfold unionSeqRuntime
  calc ∑ i : Fin S.length, _
      ≤ ∑ _i : Fin S.length, (2 * M * (Nat.log2 (2 * M + 2) + 1) + M + 1) := by
        refine Finset.sum_le_sum fun i _ => ?_
        split_ifs with h
        · dsimp only [sortMergeStepCost]
          have h1 : (subCopies X S[h.choose]).card ≤ M := hM _ (List.getElem_mem _)
          have h2 : (subCopies X S[h.choose_spec.choose]).card ≤ M := hM _ (List.getElem_mem _)
          have h3 : (subCopies X S[i]).card ≤ M := hM _ (List.getElem_mem _)
          have hlog : Nat.log2 ((subCopies X S[h.choose]).card +
                (subCopies X S[h.choose_spec.choose]).card + 2) ≤
              Nat.log2 (2 * M + 2) :=
            nat_log2_mono (by omega)
          have hmul : ((subCopies X S[h.choose]).card +
                (subCopies X S[h.choose_spec.choose]).card) *
              (Nat.log2 ((subCopies X S[h.choose]).card +
                (subCopies X S[h.choose_spec.choose]).card + 2) + 1) ≤
              (2 * M) * (Nat.log2 (2 * M + 2) + 1) :=
            Nat.mul_le_mul (by omega) (by omega)
          exact Nat.add_le_add (Nat.add_le_add hmul h3) le_rfl
        · have h3 : (subCopies X S[i]).card ≤ M := hM _ (List.getElem_mem _)
          omega
    _ = S.length * (2 * M * (Nat.log2 (2 * M + 2) + 1) + M + 1) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- Markov's inequality for nonnegative real functions on finite `PMF`s. -/
theorem pmf_markov {α : Type*} [Fintype α] (μ : PMF α) (f : α → ℝ)
    (hf : ∀ x, 0 ≤ f x) {t : ℝ} (ht : 0 < t) :
    ∑ x ∈ @Finset.filter α (fun x => t ≤ f x) (Classical.decPred _) Finset.univ,
        (μ x).toReal ≤
      (∑ x : α, (μ x).toReal * f x) / t := by
  classical
  rw [le_div_iff₀ ht, Finset.sum_mul]
  calc ∑ x ∈ Finset.univ.filter (fun x => t ≤ f x), (μ x).toReal * t
      ≤ ∑ x ∈ Finset.univ.filter (fun x => t ≤ f x), (μ x).toReal * f x :=
        Finset.sum_le_sum fun x hx =>
          mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hx).2 ENNReal.toReal_nonneg
    _ ≤ ∑ x : α, (μ x).toReal * f x :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun x _ _ => mul_nonneg ENNReal.toReal_nonneg (hf x))

/-- **Theorem 3.7 (Rosenthal IPEC 2019)**: for any graph `G` with no isolated vertices, any
threshold weighting `Δ : ThresholdWeighting G`, any `n ≥ 1`, and any slack parameter `t > 0`,
there exists a union sequence `S ∈ Seq(G)` such that:
1. The sequential join algorithm computes `subCopies X H` exactly for every `H ∈ S` (and hence
   decides `G-SUB` with zero error via `S.getLast? = some ⊤` and `joinSubCopies_subCopies`);
2. With probability at least `1 - |S| / t` over `X ~ X_{Δ,n}`, every intermediate table has size
   `≤ M := ⌊t · n^{κ_Δ(G)}⌋` and total sort-merge join runtime is at most
   `|S| · (2 M (log₂(2 M + 2) + 1) + M + 1) = O_G(t · n^{κ_Δ(G)} · log(t · n^{κ_Δ(G)} + 2))`. -/
theorem theorem_3_7 {G : SimpleGraph V} [DecidableRel G.Adj]
    (hne : {S | IsUnionSeq G S}.Nonempty) (Δ : ThresholdWeighting G) :
    ∃ S : List G.Subgraph, IsUnionSeq G S ∧
      ∀ (n : ℕ) (hn : 1 ≤ n) (t : ℝ), 0 < t →
        let M : ℕ := Nat.floor (t * (n : ℝ) ^ (kappaDelta G Δ))
        ∑ X ∈ Finset.univ.filter (fun X : HostGraph G Δ n =>
            ¬ (unionSeqRuntime X S ≤ S.length * (2 * M * (Nat.log2 (2 * M + 2) + 1) + M + 1))),
          (thresholdRandomGraph G Δ n hn X).toReal ≤ (S.length : ℝ) / t := by
  classical
  obtain ⟨S, hS, hScost⟩ := exists_optimal_unionSeq G Δ hne
  refine ⟨S, hS, fun n hn t ht => ?_⟩
  dsimp only
  set M : ℕ := Nat.floor (t * (n : ℝ) ^ (kappaDelta G Δ))
  let g (X : HostGraph G Δ n) (j : Fin S.length) : ℝ := ((subCopies X (S.get j)).card : ℝ)
  let f (X : HostGraph G Δ n) : ℝ := ∑ j : Fin S.length, g X j
  have hf_nn : ∀ X, 0 ≤ f X := fun X => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hbad_sub : Finset.univ.filter (fun X : HostGraph G Δ n =>
        ¬ (unionSeqRuntime X S ≤ S.length * (2 * M * (Nat.log2 (2 * M + 2) + 1) + M + 1))) ⊆
      Finset.univ.filter (fun X : HostGraph G Δ n =>
        t * (n : ℝ) ^ (kappaDelta G Δ) ≤ f X) := by
    intro X hX
    rw [Finset.mem_filter] at hX ⊢
    refine ⟨Finset.mem_univ X, ?_⟩
    have hex : ∃ H ∈ S, M < (subCopies X H).card := by
      by_contra hall
      push Not at hall
      exact hX.2 (unionSeqRuntime_le_of_table_bound X S M hall)
    obtain ⟨H, hHS, hHgt⟩ := hex
    obtain ⟨idx, rfl⟩ := List.mem_iff_get.mp hHS
    have hlt_floor : t * (n : ℝ) ^ (kappaDelta G Δ) < (M : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have hle_card : (M : ℝ) + 1 ≤ g X idx := by
      dsimp only [g]
      exact_mod_cast hHgt
    have hcard_le_f : g X idx ≤ f X :=
      Finset.single_le_sum (f := g X) (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ idx)
    linarith
  have hthresh_pos : 0 < t * (n : ℝ) ^ (kappaDelta G Δ) :=
    mul_pos ht (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _)
  have hexp_f : ∑ X : HostGraph G Δ n, (thresholdRandomGraph G Δ n hn X).toReal * f X ≤
      (S.length : ℝ) * (n : ℝ) ^ (kappaDelta G Δ) := by
    simp_rw [f, Finset.mul_sum]
    rw [Finset.sum_comm]
    calc ∑ i : Fin S.length, ∑ X : HostGraph G Δ n,
            (thresholdRandomGraph G Δ n hn X).toReal * g X i
        ≤ ∑ i : Fin S.length, (n : ℝ) ^ (Δ.delta (S.get i)) :=
          Finset.sum_le_sum fun i _ => expected_subCopies_le Δ n hn (S.get i)
      _ ≤ ∑ _i : Fin S.length, (n : ℝ) ^ (kappaDelta G Δ) := by
          refine Finset.sum_le_sum fun i _ =>
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) ?_
          rw [← hScost]
          exact delta_le_seqCost Δ (List.get_mem S i)
      _ = (S.length : ℝ) * (n : ℝ) ^ (kappaDelta G Δ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  calc ∑ X ∈ Finset.univ.filter (fun X : HostGraph G Δ n =>
          ¬ (unionSeqRuntime X S ≤ S.length * (2 * M * (Nat.log2 (2 * M + 2) + 1) + M + 1))),
        (thresholdRandomGraph G Δ n hn X).toReal
      ≤ ∑ X ∈ Finset.univ.filter (fun X : HostGraph G Δ n =>
            t * (n : ℝ) ^ (kappaDelta G Δ) ≤ f X),
          (thresholdRandomGraph G Δ n hn X).toReal :=
        Finset.sum_le_sum_of_subset_of_nonneg hbad_sub (fun _ _ _ => ENNReal.toReal_nonneg)
    _ ≤ (∑ X : HostGraph G Δ n, (thresholdRandomGraph G Δ n hn X).toReal * f X) /
          (t * (n : ℝ) ^ (kappaDelta G Δ)) :=
        pmf_markov _ f hf_nn hthresh_pos
    _ ≤ ((S.length : ℝ) * (n : ℝ) ^ (kappaDelta G Δ)) / (t * (n : ℝ) ^ (kappaDelta G Δ)) :=
        div_le_div_of_nonneg_right hexp_f hthresh_pos.le
    _ = (S.length : ℝ) / t := by
        have hpos : (0 : ℝ) < (n : ℝ) ^ (kappaDelta G Δ) :=
          Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _
        field_simp

end JoinAlgorithm

end

end Papers.lipics_ipec_2019_24
