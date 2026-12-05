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

public import CslibFrontier.Probability.Product
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Papers.arxiv_1911_07154.Defs
public import Papers.arxiv_1911_07154.MPX
public import Papers.arxiv_1911_07154.Rounding

import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Union
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Limited Pairwise and Neighborhood Covers in the CONGEST Model

This module formalizes Section 4's CONGEST algorithm and Theorem `thm:RoundCovers`
(and the matching introductory theorem at `main.tex:114-116, 216-234`) in Yasamin Nazari,
*Sparse Hopsets in Congested Clique* (`arXiv:1911.07154`).

## Main definitions

* `truncGeomPMF`: truncated discrete geometric distribution on `Fin (M + 1)` with parameter
  `q = exp(-α)`.
* `singleRunLDD` and `multiRunLDD`: deterministic `CONGEST` protocols executing one or `T`
  independent truncated-geometric MPX decompositions on positive-integer-weighted graphs with
  message alphabet `V × Fin (M + 1)` (`O(log n)` bits) in `M` and `T * M` rounds respectively.
* `clustersOfMultiCenters`: extracts the list of nonempty clusters from the `T` center assignments.

## Main results

* `truncGeomPMF_memoryless`: exact discrete memorylessness inequality with truncation error `q^M`.
* `discrete_mpx_padding`: single-run padding probability lower bound `q^(2ρ + 1) - n · q^M`.
* `singleRunLDD_run_eq` and `multiRunLDD_run_eq`: exact round-complexity and output correctness of
  the `CONGEST` protocols.
* `congest_limited_neighborhood_cover` and `congest_limited_pairwise_cover`: Theorem
  `thm:RoundCovers` (`main.tex:114-116, 216-234`), constructing `ℓ`-limited `W`-neighborhood,
  `W`-pairwise, and `[W, 2W]`-scale pairwise covers of strong diameter `O(W log n)` and vertex
  overlap `O(log n)` in `O(ℓ log² n)` `CONGEST` rounds with probability at least `1 - n⁻ᶜ`.
-/

public section

open scoped ENNReal BigOperators

namespace Papers.arxiv_1911_07154

universe u

/-! ### Truncated Geometric Distribution and Discrete Memorylessness -/

private theorem pmf_toOuterMeasure_univ {α : Type*} (p : PMF α) :
    p.toOuterMeasure Set.univ = 1 := by
  simpa using Cslib.Probability.PMF.toOuterMeasure_add_compl_ennreal p Set.univ

private theorem geom_sum_one_sub (q : ℝ) (k : ℕ) :
    ∑ j ∈ Finset.range k, (1 - q) * q ^ j = 1 - q ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

/-- Truncated discrete geometric distribution on `{0, ..., M}` with decay `q = exp(-α)`:
probability mass `(1 - q) * q ^ k` for `k < M` and `q ^ M` at `k = M`. -/
noncomputable def truncGeomPMF (α : ℝ) (hα : 0 < α) (M : ℕ) : PMF (Fin (M + 1)) := by
  let q : ℝ := Real.exp (-α)
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  refine ⟨fun k ↦ ENNReal.ofReal (if k.val < M then (1 - q) * q ^ k.val else q ^ M), ?_⟩
  have hnn : ∀ k : Fin (M + 1), 0 ≤ (if k.val < M then (1 - q) * q ^ k.val else q ^ M) := fun k ↦ by
    split_ifs <;> positivity [sub_nonneg.mpr hq1]
  have hsum : ∑ k : Fin (M + 1),
      ENNReal.ofReal (if k.val < M then (1 - q) * q ^ k.val else q ^ M) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ hnn k)]
    have hreal : ∑ k : Fin (M + 1), (if k.val < M then (1 - q) * q ^ k.val else q ^ M) = 1 := by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.is_lt, ↓reduceIte, Fin.val_last, lt_self_iff_false]
      rw [Fin.sum_univ_eq_sum_range (fun j ↦ (1 - q) * q ^ j) M, geom_sum_one_sub]; ring
    rw [hreal, ENNReal.ofReal_one]
  simpa only [hsum] using hasSum_fintype
    (fun k : Fin (M + 1) ↦ ENNReal.ofReal (if k.val < M then (1 - q) * q ^ k.val else q ^ M))

/-- Real-valued probability mass of `truncGeomPMF`. -/
theorem truncGeomPMF_apply_toReal {α : ℝ} (hα : 0 < α) (M : ℕ) (k : Fin (M + 1)) :
    ((truncGeomPMF α hα M) k).toReal =
      if k.val < M then (1 - Real.exp (-α)) * Real.exp (-α) ^ k.val else Real.exp (-α) ^ M := by
  have hq1 : Real.exp (-α) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hnn : 0 ≤ (if k.val < M then (1 - Real.exp (-α)) * Real.exp (-α) ^ k.val
      else Real.exp (-α) ^ M) := by split_ifs <;> positivity [sub_nonneg.mpr hq1]
  exact ENNReal.toReal_ofReal hnn

/-- Exact upper tail of `truncGeomPMF`: for `t ≤ M`, `Pr[K ≥ t] = exp(-α)^t`. -/
theorem truncGeomPMF_tail_le {α : ℝ} (hα : 0 < α) (M : ℕ) {t : ℕ} (ht : t ≤ M) :
    ((truncGeomPMF α hα M).toOuterMeasure { k : Fin (M + 1) | t ≤ k.val }).toReal =
      Real.exp (-α) ^ t := by
  let q : ℝ := Real.exp (-α)
  rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
  have hsplit : (∑ k : Fin (M + 1), if t ≤ k.val then ((truncGeomPMF α hα M) k).toReal else 0) +
      (∑ k : Fin (M + 1), if k.val < t then ((truncGeomPMF α hα M) k).toReal else 0) = 1 := by
    rw [← Finset.sum_add_distrib]
    have h1 : ∀ k : Fin (M + 1),
        (if t ≤ k.val then ((truncGeomPMF α hα M) k).toReal else 0) +
        (if k.val < t then ((truncGeomPMF α hα M) k).toReal else 0) =
        ((truncGeomPMF α hα M) k).toReal := fun k ↦ by
      by_cases hk : t ≤ k.val
      · simp [hk, show ¬ k.val < t by omega]
      · simp [hk, show k.val < t by omega]
    simp_rw [h1]
    have htot := Cslib.Probability.PMF.toOuterMeasure_apply_toReal (truncGeomPMF α hα M) Set.univ
    simp only [Set.mem_univ, ↓reduceIte, pmf_toOuterMeasure_univ, ENNReal.toReal_one] at htot
    exact htot.symm
  have hlt_sum : (∑ k : Fin (M + 1), if k.val < t then ((truncGeomPMF α hα M) k).toReal else 0) =
      1 - q ^ t := by
    have hrew : (∑ k : Fin (M + 1), if k.val < t then ((truncGeomPMF α hα M) k).toReal else 0) =
        ∑ k : Fin (M + 1),
          if hj : k.val < M + 1 then
            (if k.val < t then ((truncGeomPMF α hα M) ⟨k.val, hj⟩).toReal else 0) else 0 := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [k.isLt]
    rw [hrew, Fin.sum_univ_eq_sum_range
      (fun j ↦ if hj : j < M + 1 then
        (if j < t then ((truncGeomPMF α hα M) ⟨j, hj⟩).toReal else 0) else 0) (M + 1)]
    have heq : ∑ j ∈ Finset.range (M + 1),
        (if hj : j < M + 1 then
          (if j < t then ((truncGeomPMF α hα M) ⟨j, hj⟩).toReal else 0) else 0) =
        ∑ j ∈ Finset.range t, (1 - q) * q ^ j := by
      rw [← Finset.sum_subset (Finset.range_mono (by omega : t ≤ M + 1))]
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjt : j < t := Finset.mem_range.mp hj
        have hjM1 : j < M + 1 := by omega
        have hjM : j < M := by omega
        simp only [hjM1, ↓reduceDIte, hjt, ↓reduceIte, truncGeomPMF_apply_toReal, hjM, q]
      · intro j hj1 hj2
        have hjM1 : j < M + 1 := Finset.mem_range.mp hj1
        have hnot : ¬ j < t := fun h ↦ hj2 (Finset.mem_range.mpr h)
        simp [hjM1, hnot]
    rw [heq, geom_sum_one_sub]
  have hval : (∑ k : Fin (M + 1), if t ≤ k.val then ((truncGeomPMF α hα M) k).toReal else 0) =
      Real.exp (-α) ^ t := by
    dsimp only [q] at hlt_sum
    linarith
  rw [← hval]
  exact Finset.sum_congr rfl fun k _ ↦ by simp

/-- Tail beyond the truncation cap `M` is `0`. -/
theorem truncGeomPMF_tail_gt {α : ℝ} (hα : 0 < α) (M : ℕ) {t : ℕ} (ht : M < t) :
    ((truncGeomPMF α hα M).toOuterMeasure { k : Fin (M + 1) | t ≤ k.val }).toReal = 0 := by
  rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hnot : ¬ t ≤ k.val := by omega
  simp [hnot]

/-- Exact discrete memorylessness of `truncGeomPMF` up to truncation mass `q ^ M`:
for any integer threshold `t : ℤ` and shift `Δ : ℕ`,
`q ^ Δ · Pr[K > t] ≤ Pr[K > t + Δ] + q ^ M`. -/
theorem truncGeomPMF_memoryless {α : ℝ} (hα : 0 < α) (M : ℕ) (t : ℤ) (Δ : ℕ) :
    Real.exp (-α) ^ Δ *
        ((truncGeomPMF α hα M).toOuterMeasure { k : Fin (M + 1) | t < (k.val : ℤ) }).toReal ≤
      ((truncGeomPMF α hα M).toOuterMeasure
        { k : Fin (M + 1) | t + (Δ : ℤ) < (k.val : ℤ) }).toReal + Real.exp (-α) ^ M := by
  let q : ℝ := Real.exp (-α)
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hset_eq : ∀ z : ℤ,
      { k : Fin (M + 1) | z < (k.val : ℤ) } =
        { k : Fin (M + 1) | Int.toNat (z + 1) ≤ k.val } := by
    intro z
    ext k
    simp only [Set.mem_ofPred_eq]
    omega
  rw [hset_eq t, hset_eq (t + Δ)]
  set a : ℕ := Int.toNat (t + 1)
  set b : ℕ := Int.toNat (t + (Δ : ℤ) + 1)
  have hb_le : b ≤ a + Δ := by omega
  by_cases ha : a ≤ M
  · rw [truncGeomPMF_tail_le hα M ha]
    by_cases hb : b ≤ M
    · rw [truncGeomPMF_tail_le hα M hb]
      have hpow : q ^ (a + Δ) ≤ q ^ b := pow_le_pow_of_le_one hq0 hq1 hb_le
      have hmul : q ^ Δ * q ^ a = q ^ (a + Δ) := by rw [pow_add, mul_comm]
      have hqM : 0 ≤ q ^ M := pow_nonneg hq0 M
      dsimp only [q] at hpow hmul hqM ⊢
      linarith
    · rw [truncGeomPMF_tail_gt hα M (by omega)]
      have hM_le : M ≤ a + Δ := by omega
      have hpow : q ^ (a + Δ) ≤ q ^ M := pow_le_pow_of_le_one hq0 hq1 hM_le
      have hmul : q ^ Δ * q ^ a = q ^ (a + Δ) := by rw [pow_add, mul_comm]
      dsimp only [q] at hpow hmul ⊢
      linarith
  · rw [truncGeomPMF_tail_gt hα M (by omega), mul_zero]
    exact add_nonneg ENNReal.toReal_nonneg (pow_nonneg hq0 M)

/-! ### Single-Run and Multi-Run Discrete MPX Padding Analysis -/

/-- Product `PMF` of i.i.d. truncated geometric radii on `V`. -/
noncomputable def discreteMPXPMF (V : Type u) [Fintype V] (α : ℝ) (hα : 0 < α) (M : ℕ) :
    PMF (V → Fin (M + 1)) :=
  Cslib.Probability.PMF.pi fun _ : V ↦ truncGeomPMF α hα M

/-- Product `PMF` of `T` independent runs of `discreteMPXPMF`. -/
noncomputable def multiRunMPXPMF (V : Type u) [Fintype V] (α : ℝ) (hα : 0 < α) (M T : ℕ) :
    PMF (Fin T → V → Fin (M + 1)) :=
  Cslib.Probability.PMF.pi fun _ : Fin T ↦ discreteMPXPMF V α hα M

private theorem exists_nat_vertexDist {V : Type u} [Finite V] {G : SimpleGraph V}
    {wInt : Sym2 V → ℕ} {u v : V} (hr : G.Reachable u v) :
    ∃ d : ℕ, SimpleGraph.vertexDist G (fun e ↦ (wInt e : ℝ)) u v = (d : ℝ) := by
  have hw0 : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ (wInt s(a, b) : ℝ) := fun _ _ _ ↦ Nat.cast_nonneg _
  obtain ⟨p, -, hp⟩ := SimpleGraph.exists_isPath_walkLength_eq_vertexDist
    (w := fun e ↦ (wInt e : ℝ)) hw0 hr
  suffices h : ∃ d : ℕ, SimpleGraph.walkLength (fun e ↦ (wInt e : ℝ)) p = (d : ℝ) by
    obtain ⟨d, hd⟩ := h
    exact ⟨d, hp.symm.trans hd⟩
  clear hp hr
  induction p with
  | nil => exact ⟨0, by simp⟩
  | @cons a b _ _ q ih =>
    obtain ⟨d, hd⟩ := ih
    exact ⟨wInt s(a, b) + d, by simp [SimpleGraph.walkLength_cons, hd]⟩

/-- Splitting a product `PMF` event probability along a single coordinate `v : V`. -/
private theorem pi_toOuterMeasure_split {V : Type u} [Fintype V] [DecidableEq V]
    {γ : Type*} [Fintype γ] (p : PMF γ) (v : V) (S : Set (V → γ)) :
    ((Cslib.Probability.PMF.pi fun _ : V ↦ p).toOuterMeasure S).toReal =
      ∑ y : ({ x : V // x ≠ v } → γ),
        (∏ x : { x : V // x ≠ v }, (p (y x)).toReal) *
        (p.toOuterMeasure
          { k : γ | (fun u : V ↦ if h : u = v then k else y ⟨u, h⟩) ∈ S }).toReal := by
  classical
  let e : (V → γ) ≃ γ × ({ x : V // x ≠ v } → γ) :=
    { toFun := fun r ↦ (r v, fun x ↦ r x.1)
      invFun := fun pair u ↦ if h : u = v then pair.1 else pair.2 ⟨u, h⟩
      left_inv := fun r ↦ by funext u; dsimp only; split_ifs with h <;> simp [h]
      right_inv := fun ⟨k, y⟩ ↦ Prod.ext (by simp) (funext fun x ↦ by
        dsimp only; split_ifs with h
        · exact absurd h x.2
        · rfl) }
  rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hpi : ((Cslib.Probability.PMF.pi fun _ : V ↦ p) (e.symm (k, y))).toReal =
      (∏ x : { x : V // x ≠ v }, (p (y x)).toReal) * (p k).toReal := by
    rw [Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v), mul_comm]
    congr 1
    · refine Finset.prod_bij (fun (u : V) (hu : u ∈ Finset.univ.erase v) ↦
          (⟨u, (Finset.mem_erase.mp hu).1⟩ : { x : V // x ≠ v }))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun u₁ _ u₂ _ h ↦ congrArg Subtype.val h)
        (fun x _ ↦ ⟨x.1, Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩, rfl⟩)
        fun u hu ↦ ?_
      have hne : u ≠ v := (Finset.mem_erase.mp hu).1
      simp [e, hne]
    · simp [e]
  have hmem_iff : (e.symm (k, y) ∈ S) ↔
      k ∈ { k : γ | (fun u : V ↦ if h : u = v then k else y ⟨u, h⟩) ∈ S } := Iff.rfl
  by_cases h1 : e.symm (k, y) ∈ S
  · have h2 := hmem_iff.mp h1
    simp only [h1, h2, ↓reduceIte, hpi]
  · have h2 : k ∉ { k : γ | (fun u : V ↦ if h : u = v then k else y ⟨u, h⟩) ∈ S } :=
      fun h ↦ h1 (hmem_iff.mpr h)
    simp only [h1, h2, ↓reduceIte, mul_zero]

/-- Sum of product weights over `{ x : V // x ≠ v } → γ` equals `1`. -/
private theorem sum_prod_toReal_eq_one {ι γ : Type*} [Fintype ι] [DecidableEq ι] [Fintype γ]
    (p : PMF γ) :
    ∑ y : ι → γ, ∏ x : ι, (p (y x)).toReal = 1 := by
  have htot := Cslib.Probability.PMF.toOuterMeasure_apply_toReal
    (Cslib.Probability.PMF.pi fun _ : ι ↦ p) Set.univ
  simp only [Set.mem_univ, ↓reduceIte, pmf_toOuterMeasure_univ, ENNReal.toReal_one] at htot
  rw [htot]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod]

/-- **Single-run discrete MPX padding lower bound**:
On an integer-weighted graph `(G, wInt)` with `wInt ≥ 1`, under i.i.d. `truncGeomPMF α M` radii,
for every vertex `u : V` and integer radius `ρ : ℕ`, the probability that the weighted ball
`B(u, ρ)` is fully contained in a single MPX cluster is at least
`exp(-α)^(2ρ + 1) - |V| · exp(-α)^M`. -/
theorem discrete_mpx_padding {V : Type u} [Fintype V] [LinearOrder V]
    {G : SimpleGraph V} {wInt : Sym2 V → ℕ}
    {α : ℝ} (hα : 0 < α) (M ρ : ℕ) (u : V) :
    let wR : Sym2 V → ℝ := fun e ↦ (wInt e : ℝ)
    Real.exp (-α) ^ (2 * ρ + 1) - (Fintype.card V : ℝ) * Real.exp (-α) ^ M ≤
      ((discreteMPXPMF V α hα M).toOuterMeasure
        { r : V → Fin (M + 1) |
          ∃ c : V, ball G wR u (ρ : ℝ) ⊆
            mpxCluster G wR (fun v ↦ ((r v).val : ℝ)) c }).toReal := by
  classical
  intro wR
  have hw0 : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ wR s(a, b) := fun _ _ _ ↦ Nat.cast_nonneg _
  let comp : Finset V := Finset.univ.filter fun v ↦ G.Reachable u v
  let dInt : V → ℕ := fun v ↦
    if hr : G.Reachable u v then (exists_nat_vertexDist (wInt := wInt) hr).choose else 0
  have hdInt : ∀ v ∈ comp, SimpleGraph.vertexDist G wR u v = (dInt v : ℝ) := by
    intro v hv
    have hr : G.Reachable u v := (Finset.mem_filter.mp hv).2
    simp only [dInt, hr, ↓reduceDIte]
    exact (exists_nat_vertexDist (wInt := wInt) hr).choose_spec
  let E : V → Set (V → Fin (M + 1)) := fun v ↦
    { r | mpxCenter G wR (fun x ↦ ((r x).val : ℝ)) u = v }
  let F : V → Set (V → Fin (M + 1)) := fun v ↦
    { r | ∀ x ∈ comp, x ≠ v →
      ((r x).val : ℤ) - (dInt x : ℤ) + (2 * ρ : ℤ) < ((r v).val : ℤ) - (dInt v : ℤ) }
  let Target : Set (V → Fin (M + 1)) :=
    { r | ∃ c : V, ball G wR u (ρ : ℝ) ⊆ mpxCluster G wR (fun v ↦ ((r v).val : ℝ)) c }
  -- Step 1: `F v ⊆ Target` and `F v` are pairwise disjoint on `comp`.
  have hF_sub : ∀ v ∈ comp, F v ⊆ Target := by
    intro v hv r hr
    refine ⟨v, fun z hz ↦ ?_⟩
    have hreach_uz : G.Reachable u z := by
      by_contra hnr
      have htop := graphDist_eq_top_of_not_reachable (w := wR) hnr
      rw [mem_ball_iff, htop] at hz
      exact ENNReal.ofReal_ne_top (top_le_iff.mp hz)
    have hdz_le : SimpleGraph.vertexDist G wR u z ≤ (ρ : ℝ) := by
      rw [mem_ball_iff, graphDist_eq_ofReal_vertexDist hw0 hreach_uz] at hz
      exact (ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg ρ)).mp hz
    have hreach_uv : G.Reachable u v := (Finset.mem_filter.mp hv).2
    have hreach_zv : G.Reachable z v := hreach_uz.symm.trans hreach_uv
    refine mpxCenter_eq_of_strict hreach_zv fun x hzx hxv ↦ ?_
    have hreach_ux : G.Reachable u x := hreach_uz.trans hzx
    have hx_comp : x ∈ comp := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hreach_ux⟩
    have hgapZ : ((r x).val : ℤ) - (dInt x : ℤ) + (2 * ρ : ℤ) <
        ((r v).val : ℤ) - (dInt v : ℤ) := hr x hx_comp hxv
    have hgapR : ((r x).val : ℝ) - (dInt x : ℝ) + 2 * (ρ : ℝ) <
        ((r v).val : ℝ) - (dInt v : ℝ) := by exact_mod_cast hgapZ
    have htri1 : SimpleGraph.vertexDist G wR z v ≤
        SimpleGraph.vertexDist G wR z u + SimpleGraph.vertexDist G wR u v :=
      SimpleGraph.vertexDist_triangle hw0 hreach_uz.symm hreach_uv
    have htri2 : SimpleGraph.vertexDist G wR u x ≤
        SimpleGraph.vertexDist G wR u z + SimpleGraph.vertexDist G wR z x :=
      SimpleGraph.vertexDist_triangle hw0 hreach_uz hzx
    rw [SimpleGraph.vertexDist_comm (G := G) (w := wR) z u, hdInt v hv] at htri1
    rw [hdInt x hx_comp] at htri2
    rw [mpxScore_eq_sub, mpxScore_eq_sub]
    linarith
  have hdisj_F : (comp : Set V).PairwiseDisjoint F := by
    intro v₁ hv₁ v₂ hv₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro r h1 h2
    have hlt1 := h1 v₂ hv₂ hne.symm
    have hlt2 := h2 v₁ hv₁ hne
    omega
  -- Step 2: `E v` partitions `univ` over `v ∈ comp`, so `∑_{v ∈ comp} Pr[E v] = 1`.
  have hdisj_E : (comp : Set V).PairwiseDisjoint E := by
    intro v₁ _ v₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro r h1 h2
    exact hne (h1.symm.trans h2)
  have hunion_E : (⋃ v ∈ comp, E v) = Set.univ := by
    ext r
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    refine ⟨mpxCenter G wR (fun x ↦ ((r x).val : ℝ)) u, ?_, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, mpxCenter_mem_reachable u⟩
  have hsum_E : ∑ v ∈ comp, ((discreteMPXPMF V α hα M).toOuterMeasure (E v)).toReal = 1 := by
    have hbi := Cslib.Probability.PMF.toOuterMeasure_biUnion_finset
      (discreteMPXPMF V α hα M) comp hdisj_E
    rw [hunion_E, pmf_toOuterMeasure_univ] at hbi
    have h1 : (∑ v ∈ comp, (discreteMPXPMF V α hα M).toOuterMeasure (E v)).toReal = 1 := by
      rw [← hbi, ENNReal.toReal_one]
    rw [ENNReal.toReal_sum (fun v _ ↦ Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)] at h1
    exact h1
  -- Step 3: Per-vertex coordinate memorylessness: `q^(2ρ+1) * Pr[E v] ≤ Pr[F v] + q^M`.
  have hcoord : ∀ v ∈ comp,
      Real.exp (-α) ^ (2 * ρ + 1) * ((discreteMPXPMF V α hα M).toOuterMeasure (E v)).toReal ≤
        ((discreteMPXPMF V α hα M).toOuterMeasure (F v)).toReal + Real.exp (-α) ^ M := by
    intro v hv
    unfold discreteMPXPMF
    rw [pi_toOuterMeasure_split _ v (E v), pi_toOuterMeasure_split _ v (F v), Finset.mul_sum]
    have hsum1 : Real.exp (-α) ^ M =
        ∑ y : ({ x : V // x ≠ v } → Fin (M + 1)),
          (∏ x : { x : V // x ≠ v }, ((truncGeomPMF α hα M) (y x)).toReal) *
            Real.exp (-α) ^ M := by
      rw [← Finset.sum_mul, sum_prod_toReal_eq_one, one_mul]
    rw [hsum1, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun y _ ↦ ?_
    have hwy : 0 ≤ ∏ x : { x : V // x ≠ v }, ((truncGeomPMF α hα M) (y x)).toReal :=
      Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
    rw [← mul_assoc, mul_comm (Real.exp (-α) ^ (2 * ρ + 1)), mul_assoc, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ hwy
    let mkR : Fin (M + 1) → (V → Fin (M + 1)) := fun k x ↦ if h : x = v then k else y ⟨x, h⟩
    let rest : Finset { x : V // x ≠ v } := Finset.univ.filter fun x ↦ x.1 ∈ comp
    by_cases hrest : rest.Nonempty
    · let thresh : ℤ :=
        (rest.image fun x ↦
          ((y x).val : ℤ) - (dInt x.1 : ℤ) - if x.1 < v then 1 else 0).max' (hrest.image _) +
        (dInt v : ℤ)
      have hE_sub : { k : Fin (M + 1) | mkR k ∈ E v } ⊆
          { k : Fin (M + 1) | thresh < (k.val : ℤ) } := by
        intro k hk
        have hspec := mpxCenter_spec (G := G) (w := wR) (r := fun x ↦ ((mkR k x).val : ℝ)) u
        rw [show mpxCenter G wR (fun x ↦ ((mkR k x).val : ℝ)) u = v from hk] at hspec
        simp only [Set.mem_ofPred_eq, thresh]
        rw [← lt_sub_iff_add_lt, Finset.max'_lt_iff]
        intro a ha
        rcases Finset.mem_image.mp ha with ⟨x, hx, rfl⟩
        have hx_comp : x.1 ∈ comp := (Finset.mem_filter.mp hx).2
        have hx_reach : G.Reachable u x.1 := (Finset.mem_filter.mp hx_comp).2
        have hsp := hspec x.1 hx_reach
        simp only [mpxScore_eq_sub, hdInt x.1 hx_comp, hdInt v hv, mkR, x.2, ↓reduceDIte] at hsp
        rcases hsp with hlt | ⟨heq, hle⟩
        · have hltZ : ((y x).val : ℤ) - (dInt x.1 : ℤ) < (k.val : ℤ) - (dInt v : ℤ) := by
            exact_mod_cast hlt
          split_ifs <;> omega
        · have heqZ : ((y x).val : ℤ) - (dInt x.1 : ℤ) = (k.val : ℤ) - (dInt v : ℤ) := by
            exact_mod_cast heq
          have hltv : x.1 < v := lt_of_le_of_ne hle x.2
          simp only [hltv, ↓reduceIte]
          omega
      have hF_sup : { k : Fin (M + 1) | thresh + ((2 * ρ + 1 : ℕ) : ℤ) < (k.val : ℤ) } ⊆
          { k : Fin (M + 1) | mkR k ∈ F v } := by
        intro k hk x hx hxv
        simp only [Set.mem_ofPred_eq, thresh] at hk
        have hx_rest : (⟨x, hxv⟩ : { x : V // x ≠ v }) ∈ rest :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
        have hle := Finset.le_max'
          (rest.image fun z ↦ ((y z).val : ℤ) - (dInt z.1 : ℤ) - if z.1 < v then 1 else 0)
          (((y ⟨x, hxv⟩).val : ℤ) - (dInt x : ℤ) - if x < v then 1 else 0)
          (Finset.mem_image.mpr ⟨⟨x, hxv⟩, hx_rest, rfl⟩)
        simp only [mkR, hxv, ↓reduceDIte]
        split_ifs at hle <;> omega
      calc Real.exp (-α) ^ (2 * ρ + 1) *
            ((truncGeomPMF α hα M).toOuterMeasure { k | mkR k ∈ E v }).toReal
          ≤ Real.exp (-α) ^ (2 * ρ + 1) *
            ((truncGeomPMF α hα M).toOuterMeasure { k | thresh < (k.val : ℤ) }).toReal :=
            mul_le_mul_of_nonneg_left
              (Cslib.Probability.PMF.toOuterMeasure_toReal_mono _ hE_sub)
              (pow_nonneg (Real.exp_pos _).le _)
        _ ≤ ((truncGeomPMF α hα M).toOuterMeasure
              { k | thresh + ((2 * ρ + 1 : ℕ) : ℤ) < (k.val : ℤ) }).toReal +
            Real.exp (-α) ^ M :=
            truncGeomPMF_memoryless hα M thresh (2 * ρ + 1)
        _ ≤ ((truncGeomPMF α hα M).toOuterMeasure { k | mkR k ∈ F v }).toReal +
            Real.exp (-α) ^ M :=
            add_le_add (Cslib.Probability.PMF.toOuterMeasure_toReal_mono _ hF_sup) le_rfl
    · have hrest_empty : rest = ∅ := Finset.not_nonempty_iff_eq_empty.mp hrest
      have hF_univ : { k : Fin (M + 1) | mkR k ∈ F v } = Set.univ := by
        ext k
        simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        intro x hx hxv
        have hmem : (⟨x, hxv⟩ : { x : V // x ≠ v }) ∈ rest :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
        simp [hrest_empty] at hmem
      rw [hF_univ, pmf_toOuterMeasure_univ, ENNReal.toReal_one]
      have h1 : Real.exp (-α) ^ (2 * ρ + 1) ≤ 1 :=
        pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by linarith))
      have h2 : ((truncGeomPMF α hα M).toOuterMeasure { k | mkR k ∈ E v }).toReal ≤ 1 :=
        Cslib.Probability.PMF.toOuterMeasure_toReal_le_one _ _
      have h3 : 0 ≤ Real.exp (-α) ^ M := pow_nonneg (Real.exp_pos _).le _
      have h4 : Real.exp (-α) ^ (2 * ρ + 1) *
          ((truncGeomPMF α hα M).toOuterMeasure { k | mkR k ∈ E v }).toReal ≤ 1 * 1 :=
        mul_le_mul h1 h2 ENNReal.toReal_nonneg zero_le_one
      linarith
  -- Step 4: Sum over `v ∈ comp` using disjointness of `F v`.
  have hsum_F_le : ∑ v ∈ comp, ((discreteMPXPMF V α hα M).toOuterMeasure (F v)).toReal ≤
      ((discreteMPXPMF V α hα M).toOuterMeasure Target).toReal := by
    have hbi := Cslib.Probability.PMF.toOuterMeasure_biUnion_finset
      (discreteMPXPMF V α hα M) comp hdisj_F
    rw [← ENNReal.toReal_sum (fun v _ ↦ Cslib.Probability.PMF.toOuterMeasure_ne_top _ _), ← hbi]
    exact Cslib.Probability.PMF.toOuterMeasure_toReal_mono _ (Set.iUnion₂_subset hF_sub)
  have hsum_coord := Finset.sum_le_sum fun v hv ↦ hcoord v hv
  rw [← Finset.mul_sum, hsum_E, mul_one, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    at hsum_coord
  have hcard : (comp.card : ℝ) ≤ (Fintype.card V : ℝ) := by
    exact_mod_cast Finset.card_le_univ comp
  have hqM_nn : 0 ≤ Real.exp (-α) ^ M := pow_nonneg (Real.exp_pos _).le _
  have hmul_le : (comp.card : ℝ) * Real.exp (-α) ^ M ≤ (Fintype.card V : ℝ) * Real.exp (-α) ^ M :=
    mul_le_mul_of_nonneg_right hcard hqM_nn
  linarith

/-- Product `PMF` probability of a Cartesian rectangle `Set.pi Set.univ (fun _ ↦ S)` equals
`Pr[S]^T`. -/
private theorem pi_toOuterMeasure_univ_pi {α : Type*} [Finite α] (p : PMF α) (T : ℕ)
    (S : Set α) :
    ((Cslib.Probability.PMF.pi fun _ : Fin T ↦ p).toOuterMeasure
      (Set.pi Set.univ fun _ : Fin T ↦ S)).toReal =
      (p.toOuterMeasure S).toReal ^ T := by
  classical
  let : Fintype α := Fintype.ofFinite α
  rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal,
    Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
  have hprod : (∑ a : α, if a ∈ S then (p a).toReal else 0) ^ T =
      ∏ _s : Fin T, ∑ a : α, if a ∈ S then (p a).toReal else 0 := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hprod, Fintype.prod_sum]
  refine Finset.sum_congr rfl fun rs _ ↦ ?_
  rw [Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod]
  by_cases hmem : rs ∈ Set.pi Set.univ fun _ : Fin T ↦ S
  · simp only [hmem, ↓reduceIte]
    refine Finset.prod_congr rfl fun s _ ↦ ?_
    have hs : rs s ∈ S := hmem s (Set.mem_univ s)
    simp only [hs, ↓reduceIte]
  · simp only [hmem, ↓reduceIte]
    simp only [Set.mem_pi, Set.mem_univ, forall_true_left, not_forall] at hmem
    obtain ⟨s, hs⟩ := hmem
    exact (Finset.prod_eq_zero (Finset.mem_univ s) (by simp [hs])).symm

/-! ### Deterministic CONGEST Protocols (`singleRunLDD` and `multiRunLDD`) -/

/-- One synchronous neighbor-relaxation step for discrete MPX on integer-weighted `(G, wInt)`:
minimizes `arr` and breaks ties by largest `center` (matching `mpxCenter`). -/
private noncomputable def lddRelaxStep {V : Type u} [Fintype V] [LinearOrder V]
    (wInt : Sym2 V → ℕ) (M : ℕ) (u : V) (st : V × Fin (M + 1))
    (inbox : V → Option (V × Fin (M + 1))) : V × Fin (M + 1) := by
  classical
  let cands : Finset (Fin (M + 1) × V) :=
    insert (st.2, st.1) <|
      Finset.univ.biUnion fun v ↦
        match inbox v with
        | none => ∅
        | some (c, a) =>
          if h : a.val + wInt s(v, u) ≤ M then
            {(⟨a.val + wInt s(v, u), Nat.lt_succ_of_le h⟩, c)}
          else ∅
  have hne : (cands.image Prod.fst).Nonempty := by simp [cands]
  let bestA : Fin (M + 1) := (cands.image Prod.fst).min' hne
  let tied : Finset V := (cands.filter fun p ↦ p.1 = bestA).image Prod.snd
  have htied : tied.Nonempty := by
    have hmem := Finset.min'_mem (cands.image Prod.fst) hne
    rcases Finset.mem_image.mp hmem with ⟨p, hp, hpeq⟩
    exact ⟨p.2, Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, hpeq⟩, rfl⟩⟩
  exact (tied.max' htied, bestA)

/-- Single-run deterministic `CONGEST` protocol for discrete MPX on integer-weighted `(G, wInt)`
with radius cap `M`. Message alphabet is `V × Fin (M + 1)` (`O(log n)` bits). -/
noncomputable def singleRunLDD {V : Type u} [Fintype V] [LinearOrder V]
    (wInt : Sym2 V → ℕ) (M : ℕ) :
    CongestProtocol V (Fin (M + 1)) (V × Fin (M + 1)) (V × Fin (M + 1)) V where
  init u r := (u, ⟨M - r.val, by omega⟩)
  send _ _ st _ := st
  recv _ u st inbox := lddRelaxStep wInt M u st inbox
  output _ st := st.1

/-- Local state of the `T`-repetition `CONGEST` LDD protocol `multiRunLDD`. -/
structure MultiRunLDDState (V : Type u) (T M : ℕ) where
  /-- Node's `T` locally sampled radii in `Fin (M + 1)`. -/
  radii : Fin T → Fin (M + 1)
  /-- Active `(center, arr)` state for the current run `s = r / M`. -/
  cur : V × Fin (M + 1)
  /-- Recorded cluster center outputs for completed runs. -/
  done : Fin T → V

/-- Deterministic `CONGEST` protocol running `T` independent discrete MPX decompositions
sequentially in `T * M` rounds using message alphabet `V × Fin (M + 1)` (`O(log n)` bits). -/
noncomputable def multiRunLDD {V : Type u} [Fintype V] [LinearOrder V]
    (wInt : Sym2 V → ℕ) (M T : ℕ) :
    CongestProtocol V (Fin T → Fin (M + 1)) (MultiRunLDDState V T M)
      (V × Fin (M + 1)) (Fin T → V) where
  init u x :=
    { radii := x
      cur := if h : 0 < T then (u, ⟨M - (x ⟨0, h⟩).val, by omega⟩) else (u, ⟨0, Nat.zero_lt_succ M⟩)
      done := fun _ ↦ u }
  send _ _ st _ := st.cur
  recv r u st inbox := by
    classical
    let cur' := lddRelaxStep wInt M u st.cur inbox
    if hM : M = 0 then
      exact { radii := st.radii, cur := cur', done := st.done }
    else
      let s := r / M
      let t := r % M
      if ht : t + 1 = M then
        let done' := if hs : s < T then Function.update st.done ⟨s, hs⟩ cur'.1 else st.done
        let nextCur := if hs1 : s + 1 < T then
          (u, ⟨M - (st.radii ⟨s + 1, hs1⟩).val, by omega⟩) else cur'
        exact { radii := st.radii, cur := nextCur, done := done' }
      else
        exact { radii := st.radii, cur := cur', done := st.done }
  output _ st := st.done

/-- Locality of `multiRunLDD`: at vertex `u`, `init`/`send`/`output` are independent of edge
weights and `recv` depends only on `wInt s(w, u)` for neighbors `w` with `inbox w ≠ none`. -/
theorem multiRunLDD_local_sim {V : Type u} [Fintype V] [LinearOrder V]
    {w₁ w₂ : Sym2 V → ℕ} (M T r : ℕ) (u : V) :
    (∀ x, (multiRunLDD w₁ M T).init u x = (multiRunLDD w₂ M T).init u x) ∧
    (∀ st v, (multiRunLDD w₁ M T).send r u st v = (multiRunLDD w₂ M T).send r u st v) ∧
    (∀ st, (multiRunLDD w₁ M T).output u st = (multiRunLDD w₂ M T).output u st) ∧
    (∀ st (inbox : V → Option (V × Fin (M + 1))),
      (∀ w, inbox w ≠ none → w₁ s(w, u) = w₂ s(w, u)) →
      (multiRunLDD w₁ M T).recv r u st inbox = (multiRunLDD w₂ M T).recv r u st inbox) := by
  refine ⟨fun _ ↦ rfl, fun _ _ ↦ rfl, fun _ ↦ rfl, fun st inbox hw ↦ ?_⟩
  have hrel : lddRelaxStep w₁ M u st.cur inbox = lddRelaxStep w₂ M u st.cur inbox := by
    have hc : (Finset.univ.biUnion fun w ↦ match inbox w with
        | none => (∅ : Finset (Fin (M + 1) × V))
        | some (c, a) => if h : a.val + w₁ s(w, u) ≤ M then
            {(⟨a.val + w₁ s(w, u), Nat.lt_succ_of_le h⟩, c)} else ∅) =
      (Finset.univ.biUnion fun w ↦ match inbox w with
        | none => (∅ : Finset (Fin (M + 1) × V))
        | some (c, a) => if h : a.val + w₂ s(w, u) ≤ M then
            {(⟨a.val + w₂ s(w, u), Nat.lt_succ_of_le h⟩, c)} else ∅) := by
      refine Finset.biUnion_congr rfl fun w _ ↦ ?_
      cases h : inbox w with
      | none => rfl
      | some p => rw [hw w (by simp [h])]
    simp only [lddRelaxStep, hc]
  simp only [multiRunLDD, hrel]

/-- Exactness of `singleRunLDD`: on a positive-integer-weighted graph (`wInt ≥ 1`), after `M`
`CONGEST` rounds every node outputs its exact `mpxCenter` for radii `x : V → Fin (M + 1)`. -/
theorem singleRunLDD_run_eq {V : Type u} [Fintype V] [LinearOrder V]
    {G : SimpleGraph V} {wInt : Sym2 V → ℕ}
    (hw : ∀ ⦃a b : V⦄, G.Adj a b → 1 ≤ wInt s(a, b))
    (M : ℕ) (x : V → Fin (M + 1)) (u : V) :
    (singleRunLDD wInt M).run G x M u =
      mpxCenter G (fun e ↦ (wInt e : ℝ)) (fun v ↦ ((x v).val : ℝ)) u := by
  classical
  let wR : Sym2 V → ℝ := fun e ↦ (wInt e : ℝ)
  have hw0 : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ wR s(a, b) := fun _ _ _ ↦ Nat.cast_nonneg _
  let rR : V → ℝ := fun v ↦ ((x v).val : ℝ)
  let optC : V → V := fun v ↦ mpxCenter G wR rR v
  let dToC : V → ℕ := fun v ↦
    (exists_nat_vertexDist (G := G) (wInt := wInt)
      (mpxCenter_mem_reachable (G := G) (w := wR) (r := rR) v)).choose
  have hdToC : ∀ v : V, SimpleGraph.vertexDist G wR v (optC v) = (dToC v : ℝ) := fun v ↦
    (exists_nat_vertexDist (G := G) (wInt := wInt)
      (mpxCenter_mem_reachable (G := G) (w := wR) (r := rR) v)).choose_spec
  have hopt_le_M : ∀ v : V, M - (x (optC v)).val + dToC v ≤ M - (x v).val := by
    intro v
    have hsp := mpxCenter_spec (G := G) (w := wR) (r := rR) v v (SimpleGraph.Reachable.refl v)
    have hself := SimpleGraph.vertexDist_self hw0 v
    have hle : rR v ≤ rR (optC v) - SimpleGraph.vertexDist G wR v (optC v) := by
      simp only [mpxScore_eq_sub, hself, sub_zero] at hsp
      rcases hsp with h | ⟨h, _⟩ <;> linarith
    rw [hdToC v] at hle
    have hleN : (x v).val + dToC v ≤ (x (optC v)).val := by
      have : ((x v).val : ℝ) + (dToC v : ℝ) ≤ ((x (optC v)).val : ℝ) := by
        dsimp only [rR] at hle; linarith
      exact_mod_cast this
    have hxm : (x (optC v)).val ≤ M := Nat.le_of_lt_succ (x (optC v)).isLt
    omega
  let optA : V → ℕ := fun v ↦ M - (x (optC v)).val + dToC v
  have hoptA_le : ∀ v : V, optA v ≤ M := fun v ↦ (hopt_le_M v).trans (Nat.sub_le M _)
  have hoptA_real : ∀ v : V, (optA v : ℝ) = (M : ℝ) - mpxScore G wR rR v (optC v) := by
    intro v
    have hxm : (x (optC v)).val ≤ M := Nat.le_of_lt_succ (x (optC v)).isLt
    simp only [optA, mpxScore_eq_sub, hdToC v, rR]
    rw [Nat.cast_add, Nat.cast_sub hxm]
    ring
  let P := singleRunLDD wInt M
  let valid : V → (V × Fin (M + 1)) → Prop := fun v st ↦
    optA v < st.2.val ∨ (optA v = st.2.val ∧ st.1 ≤ optC v)
  -- Invariant 1: every state is lexicographically ≥ `(optA v, optC v)`.
  have hvalid : ∀ (t : ℕ) (v : V), valid v (P.state G x t v) := by
    intro t
    induction t with
    | zero =>
      intro v
      rw [CongestProtocol.state_zero]
      change valid v (v, ⟨M - (x v).val, _⟩)
      have hsp := mpxCenter_spec (G := G) (w := wR) (r := rR) v v (SimpleGraph.Reachable.refl v)
      have hself := SimpleGraph.vertexDist_self hw0 v
      simp only [valid, mpxScore_eq_sub, hself, sub_zero] at hsp ⊢
      have hsub : ((M - (x v).val : ℕ) : ℝ) = (M : ℝ) - rR v :=
        Nat.cast_sub (Nat.le_of_lt_succ (x v).isLt)
      rcases hsp with hlt | ⟨heq, hle⟩
      · left
        have hR : (optA v : ℝ) < ((M - (x v).val : ℕ) : ℝ) := by
          rw [hoptA_real v, hsub]; simp only [mpxScore_eq_sub] at hlt ⊢; linarith
        exact_mod_cast hR
      · right
        refine ⟨?_, hle⟩
        have hR : (optA v : ℝ) = ((M - (x v).val : ℕ) : ℝ) := by
          rw [hoptA_real v, hsub]; simp only [mpxScore_eq_sub] at heq ⊢; linarith
        exact_mod_cast hR
    | succ t ih =>
      intro v
      rw [CongestProtocol.state_succ]
      change valid v (lddRelaxStep wInt M v (P.state G x t v) _)
      dsimp only [lddRelaxStep]
      set inbox : V → Option (V × Fin (M + 1)) :=
        fun w ↦ if G.Adj v w then some (P.state G x t w) else none
      set cands : Finset (Fin (M + 1) × V) :=
        insert ((P.state G x t v).2, (P.state G x t v).1) <|
          Finset.univ.biUnion fun w ↦
            match inbox w with
            | none => ∅
            | some (c, a) =>
              if h : a.val + wInt s(w, v) ≤ M then
                {(⟨a.val + wInt s(w, v), Nat.lt_succ_of_le h⟩, c)}
              else ∅
      have hne : (cands.image Prod.fst).Nonempty := by simp [cands]
      set bestA : Fin (M + 1) := (cands.image Prod.fst).min' hne
      set tied : Finset V := (cands.filter fun p ↦ p.1 = bestA).image Prod.snd
      have htied : tied.Nonempty := by
        have hmem := Finset.min'_mem (cands.image Prod.fst) hne
        rcases Finset.mem_image.mp hmem with ⟨p, hp, hpeq⟩
        exact ⟨p.2, Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, hpeq⟩, rfl⟩⟩
      have hmax_mem : tied.max' htied ∈ tied := Finset.max'_mem tied htied
      rcases Finset.mem_image.mp hmax_mem with ⟨p, hp_filt, hpeq⟩
      have hp_cands : p ∈ cands := (Finset.mem_filter.mp hp_filt).1
      have hp_fst : p.1 = bestA := (Finset.mem_filter.mp hp_filt).2
      change valid v (tied.max' htied, bestA)
      rw [← hpeq, ← hp_fst]
      rcases Finset.mem_insert.mp hp_cands with rfl | hbi
      · exact ih v
      · rcases Finset.mem_biUnion.mp hbi with ⟨w, _, hw_mem⟩
        by_cases hadj : G.Adj v w
        · simp only [inbox, hadj, ↓reduceIte] at hw_mem
          split_ifs at hw_mem with hleM
          · rcases Finset.mem_singleton.mp hw_mem with rfl
            -- Check neighbor candidate `((P.state G x t w).2 + wInt s(w, v), (P.state G x t w).1)`
            have hvw := ih w
            have hreach_v : G.Reachable v (optC w) :=
              (SimpleGraph.Adj.reachable hadj).trans (mpxCenter_mem_reachable w)
            have htri : SimpleGraph.vertexDist G wR v (optC w) ≤
                (wInt s(w, v) : ℝ) + SimpleGraph.vertexDist G wR w (optC w) := by
              have h1 := SimpleGraph.vertexDist_triangle hw0 (SimpleGraph.Adj.reachable hadj)
                (mpxCenter_mem_reachable (w := wR) (r := rR) w)
              have h2 : SimpleGraph.vertexDist G wR v w ≤ wR s(w, v) := by
                rw [SimpleGraph.vertexDist_comm (G := G) (w := wR) v w]
                exact SimpleGraph.vertexDist_adj_le hw0 hadj.symm
              linarith
            have hsp := mpxCenter_spec (G := G) (w := wR) (r := rR) v (optC w) hreach_v
            have hopt_tri : optA v < optA w + wInt s(w, v) ∨
                (optA v = optA w + wInt s(w, v) ∧ optC w ≤ optC v) := by
              have hR : (optA v : ℝ) < (optA w : ℝ) + (wInt s(w, v) : ℝ) ∨
                  ((optA v : ℝ) = (optA w : ℝ) + (wInt s(w, v) : ℝ) ∧ optC w ≤ optC v) := by
                rw [hoptA_real v, hoptA_real w]
                simp only [mpxScore_eq_sub] at hsp ⊢
                rcases hsp with hlt | ⟨heq, hle⟩
                · exact Or.inl (by linarith)
                · by_cases heq' : SimpleGraph.vertexDist G wR v (optC w) =
                      (wInt s(w, v) : ℝ) + SimpleGraph.vertexDist G wR w (optC w)
                  · exact Or.inr ⟨by linarith, hle⟩
                  · exact Or.inl (by
                      have := lt_of_le_of_ne htri heq'
                      linarith)
              rcases hR with hlt | ⟨heq, hle⟩
              · left; exact_mod_cast hlt
              · right; exact ⟨by exact_mod_cast heq, hle⟩
            simp only [valid] at hvw ⊢
            rcases hvw with h1 | ⟨h1, h2⟩
            · rcases hopt_tri with h3 | ⟨h3, _⟩ <;> omega
            · rcases hopt_tri with h3 | ⟨h3, h4⟩
              · omega
              · right; exact ⟨by omega, h2.trans h4⟩
          · simp at hw_mem
        · simp [inbox, hadj] at hw_mem
  -- Invariant 2: once `(optC v, optA v)` is achieved, it is preserved; and if a neighbor offers
  -- it at round `t`, `v` achieves it at round `t + 1`.
  have hstep_achieve : ∀ (t : ℕ) (v : V),
      (((P.state G x t v).2.val = optA v ∧ (P.state G x t v).1 = optC v) ∨
        ∃ w : V, G.Adj v w ∧ (P.state G x t w).2.val + wInt s(w, v) = optA v ∧
          (P.state G x t w).1 = optC v) →
      (P.state G x (t + 1) v).2.val = optA v ∧ (P.state G x (t + 1) v).1 = optC v := by
    intro t v hcond
    rw [CongestProtocol.state_succ]
    change (lddRelaxStep wInt M v (P.state G x t v) _).2.val = optA v ∧
      (lddRelaxStep wInt M v (P.state G x t v) _).1 = optC v
    dsimp only [lddRelaxStep]
    set inbox : V → Option (V × Fin (M + 1)) :=
      fun w ↦ if G.Adj v w then some (P.state G x t w) else none
    set cands : Finset (Fin (M + 1) × V) :=
      insert ((P.state G x t v).2, (P.state G x t v).1) <|
        Finset.univ.biUnion fun w ↦
          match inbox w with
          | none => ∅
          | some (c, a) =>
            if h : a.val + wInt s(w, v) ≤ M then
              {(⟨a.val + wInt s(w, v), Nat.lt_succ_of_le h⟩, c)}
            else ∅
    have hne : (cands.image Prod.fst).Nonempty := by simp [cands]
    set bestA : Fin (M + 1) := (cands.image Prod.fst).min' hne
    set tied : Finset V := (cands.filter fun p ↦ p.1 = bestA).image Prod.snd
    have htied : tied.Nonempty := by
      have hmem := Finset.min'_mem (cands.image Prod.fst) hne
      rcases Finset.mem_image.mp hmem with ⟨p, hp, hpeq⟩
      exact ⟨p.2, Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, hpeq⟩, rfl⟩⟩
    let optFin : Fin (M + 1) := ⟨optA v, Nat.lt_succ_of_le (hoptA_le v)⟩
    have hmem_opt : (optFin, optC v) ∈ cands := by
      rcases hcond with ⟨ha, hc⟩ | ⟨w, hadj, ha, hc⟩
      · exact Finset.mem_insert.mpr (Or.inl (Prod.ext (Fin.ext ha.symm) hc.symm))
      · refine Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨w, Finset.mem_univ _, ?_⟩)
        have hleM : (P.state G x t w).2.val + wInt s(w, v) ≤ M := ha.symm ▸ hoptA_le v
        simp only [inbox, hadj, ↓reduceIte, hleM, ↓reduceDIte, Finset.mem_singleton]
        exact Prod.ext (Fin.ext ha.symm) hc.symm
    have hval := hvalid (t + 1) v
    rw [CongestProtocol.state_succ] at hval
    change valid v (tied.max' htied, bestA) at hval
    dsimp only [valid] at hval
    have hle_best : bestA ≤ optFin :=
      Finset.min'_le _ _ (Finset.mem_image.mpr ⟨(optFin, optC v), hmem_opt, rfl⟩)
    have heq_val : bestA.val = optA v := by
      have h1 : bestA.val ≤ optA v := hle_best
      rcases hval with hlt | ⟨heq, _⟩ <;> omega
    have hc_in : optC v ∈ tied := Finset.mem_image.mpr
      ⟨(optFin, optC v), Finset.mem_filter.mpr ⟨hmem_opt, (Fin.ext heq_val).symm⟩, rfl⟩
    refine ⟨heq_val, le_antisymm ?_ (Finset.le_max' tied _ hc_in)⟩
    rcases hval with hlt | ⟨_, hle⟩
    · omega
    · exact hle
  -- Invariant 3: main induction on round `t : ℕ`: if `optA v ≤ t` then `(P.state G x t v) = opt`.
  have hmain : ∀ (t : ℕ) (v : V), optA v ≤ t →
      (P.state G x t v).2.val = optA v ∧ (P.state G x t v).1 = optC v := by
    intro t
    induction t with
    | zero =>
      intro v hv0
      have hself : optC v = v := by
        by_contra hne
        have hr := mpxCenter_mem_reachable (G := G) (w := wR) (r := rR) v
        obtain ⟨p, -, hp⟩ := SimpleGraph.exists_isPath_walkLength_eq_vertexDist hw0 hr
        generalize hc_end : mpxCenter G wR rR v = c_end at p hp
        cases p with
        | nil => exact hne hc_end
        | @cons a b c hab q =>
          have hd_ge1 : 1 ≤ SimpleGraph.vertexDist G wR v (optC v) := by
            change 1 ≤ SimpleGraph.vertexDist G wR v (mpxCenter G wR rR v)
            rw [hc_end, ← hp, SimpleGraph.walkLength_cons]
            have h1 : (1 : ℝ) ≤ wR s(v, b) := by dsimp only [wR]; exact_mod_cast hw hab
            linarith [SimpleGraph.walkLength_nonneg wR hw0 q]
          rw [hdToC v] at hd_ge1
          have hd1N : 1 ≤ dToC v := by exact_mod_cast hd_ge1
          dsimp only [optA] at hv0
          omega
      have h0 : dToC v = 0 := by
        have h := hdToC v
        rw [hself, SimpleGraph.vertexDist_self hw0 v] at h
        exact_mod_cast h.symm
      rw [CongestProtocol.state_zero]
      change M - (x v).val = optA v ∧ v = optC v
      exact ⟨by simp [optA, hself, h0], hself.symm⟩
    | succ t ih =>
      intro v hle
      by_cases hprev : optA v ≤ t
      · exact hstep_achieve t v (Or.inl (ih v hprev))
      · by_cases hself : optC v = v
        · have h0 : dToC v = 0 := by
            have h := hdToC v
            rw [hself, SimpleGraph.vertexDist_self hw0 v] at h
            exact_mod_cast h.symm
          have hinit : (P.state G x 0 v).2.val = optA v ∧ (P.state G x 0 v).1 = optC v := by
            rw [CongestProtocol.state_zero]
            change M - (x v).val = optA v ∧ v = optC v
            exact ⟨by simp [optA, hself, h0], hself.symm⟩
          have hpres : ∀ k, (P.state G x k v).2.val = optA v ∧ (P.state G x k v).1 = optC v := by
            intro k
            induction k with
            | zero => exact hinit
            | succ k ihk => exact hstep_achieve k v (Or.inl ihk)
          exact hpres (t + 1)
        · have hr := mpxCenter_mem_reachable (G := G) (w := wR) (r := rR) v
          obtain ⟨p, -, hp⟩ := SimpleGraph.exists_isPath_walkLength_eq_vertexDist hw0 hr
          generalize hc_end : mpxCenter G wR rR v = c_end at p hp
          cases p with
          | nil => exact absurd hc_end hself
          | @cons a b c hab q =>
            have hreach_bc : G.Reachable b (optC v) := by
              change G.Reachable b (mpxCenter G wR rR v)
              rw [hc_end]; exact ⟨q⟩
            have hdb : SimpleGraph.vertexDist G wR b (optC v) =
                SimpleGraph.vertexDist G wR v (optC v) - wR s(v, b) := by
              have h1 : SimpleGraph.vertexDist G wR b (optC v) ≤ SimpleGraph.walkLength wR q := by
                change SimpleGraph.vertexDist G wR b (mpxCenter G wR rR v) ≤ _
                rw [hc_end]; exact SimpleGraph.vertexDist_le hw0 q
              have h2 : SimpleGraph.vertexDist G wR v (optC v) ≤
                  wR s(v, b) + SimpleGraph.vertexDist G wR b (optC v) := by
                have ht := SimpleGraph.vertexDist_triangle hw0 ⟨hab.toWalk⟩ hreach_bc
                have he := SimpleGraph.vertexDist_adj_le hw0 hab
                linarith
              rw [SimpleGraph.walkLength_cons] at hp
              have hp' : wR s(v, b) + SimpleGraph.walkLength wR q =
                  SimpleGraph.vertexDist G wR v (optC v) := by
                change _ = SimpleGraph.vertexDist G wR v (mpxCenter G wR rR v)
                rw [hc_end]; exact hp
              linarith
            have hoptC_b : optC b = optC v := by
              by_contra hne_b
              have hsp_v := mpxCenter_spec (G := G) (w := wR) (r := rR) v (optC b)
                ((SimpleGraph.Adj.reachable hab).trans (mpxCenter_mem_reachable b))
              have hsp_b := mpxCenter_spec (G := G) (w := wR) (r := rR) b (optC v) hreach_bc
              have htri_vb : SimpleGraph.vertexDist G wR v (optC b) ≤
                  wR s(v, b) + SimpleGraph.vertexDist G wR b (optC b) := by
                have ht := SimpleGraph.vertexDist_triangle hw0 ⟨hab.toWalk⟩
                  (mpxCenter_mem_reachable (w := wR) (r := rR) b)
                have he := SimpleGraph.vertexDist_adj_le hw0 hab
                linarith
              simp only [optC, mpxScore_eq_sub] at hsp_v hsp_b hdb ⊢
              rcases hsp_b with hlt_b | ⟨heq_b, hle_b⟩
              · rcases hsp_v with h1 | ⟨h1, _⟩ <;> linarith
              · rcases hsp_v with h1 | ⟨h1, h2⟩
                · linarith
                · exact hne_b (le_antisymm h2 hle_b)
            have hoptA_b : optA b + wInt s(b, v) = optA v := by
              have hR : (optA b : ℝ) + (wInt s(b, v) : ℝ) = (optA v : ℝ) := by
                rw [hoptA_real b, hoptA_real v]
                simp only [mpxScore_eq_sub, hoptC_b, hdb]
                rw [Sym2.eq_swap (a := b) (b := v)]
                dsimp only [wR]; ring
              exact_mod_cast hR
            have hw1 : 1 ≤ wInt s(b, v) := hw hab.symm
            have hb_le : optA b ≤ t := by omega
            obtain ⟨hba, hbc⟩ := ih b hb_le
            exact hstep_achieve t v (Or.inr ⟨b, hab, by omega, hbc.trans hoptC_b⟩)
  rw [CongestProtocol.run_eq]
  exact (hmain M u (hoptA_le u)).2

/-- Exactness of `multiRunLDD`: for `M ≥ 1`, after `T * M` `CONGEST` rounds every node `u`
outputs `mpxCenter` for all `T` independent runs simultaneously. -/
theorem multiRunLDD_run_eq {V : Type u} [Fintype V] [LinearOrder V]
    {G : SimpleGraph V} {wInt : Sym2 V → ℕ}
    (hw : ∀ ⦃a b : V⦄, G.Adj a b → 1 ≤ wInt s(a, b))
    {M : ℕ} (hM : 1 ≤ M) (T : ℕ) (rs : Fin T → V → Fin (M + 1)) (u : V) (s : Fin T) :
    (multiRunLDD wInt M T).run G (fun v i ↦ rs i v) (T * M) u s =
      mpxCenter G (fun e ↦ (wInt e : ℝ)) (fun v ↦ ((rs s v).val : ℝ)) u := by
  classical
  let P := multiRunLDD wInt M T
  let x : V → Fin T → Fin (M + 1) := fun v i ↦ rs i v
  have hM0 : M ≠ 0 := by omega
  -- Helper: `radii` field never changes.
  have hradii : ∀ (r : ℕ) (v : V), (P.state G x r v).radii = x v := by
    intro r
    induction r with
    | zero => intro v; rw [CongestProtocol.state_zero]; rfl
    | succ r ih =>
      intro v
      rw [CongestProtocol.state_succ]
      change ((multiRunLDD wInt M T).recv r v (P.state G x r v) _).radii = x v
      dsimp only [multiRunLDD]
      split_ifs <;> exact ih v
  -- Main invariant by induction on block index `k ≤ T`.
  have hblock : ∀ k ≤ T,
      (∀ (v : V) (i : Fin T), i.val < k →
        (P.state G x (k * M) v).done i =
          mpxCenter G (fun e ↦ (wInt e : ℝ)) (fun w ↦ ((rs i w).val : ℝ)) v) ∧
      (∀ (hk : k < T) (v : V),
        (P.state G x (k * M) v).cur = (singleRunLDD wInt M).state G (rs ⟨k, hk⟩) 0 v) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨fun _ i hi ↦ (Nat.not_lt_zero _ hi).elim, fun hk v ↦ ?_⟩
      rw [Nat.zero_mul, CongestProtocol.state_zero, CongestProtocol.state_zero]
      dsimp only [P, multiRunLDD, singleRunLDD, x]
      simp only [hk, ↓reduceDIte]
    | succ k ih =>
      intro hkT
      obtain ⟨hdone_k, hcur_k⟩ := ih (by omega)
      have hk_lt : k < T := by omega
      -- Sub-induction on `t < M` inside block `k`:
      have hinner : ∀ t < M,
          (∀ v : V, (P.state G x (k * M + t) v).cur =
            (singleRunLDD wInt M).state G (rs ⟨k, hk_lt⟩) t v) ∧
          (∀ (v : V) (i : Fin T), i.val < k →
            (P.state G x (k * M + t) v).done i =
              mpxCenter G (fun e ↦ (wInt e : ℝ)) (fun w ↦ ((rs i w).val : ℝ)) v) := by
        intro t
        induction t with
        | zero =>
          intro _
          simpa only [Nat.add_zero] using ⟨hcur_k hk_lt, hdone_k⟩
        | succ t iht =>
          intro ht1M
          obtain ⟨hcur_t, hdone_t⟩ := iht (by omega)
          have hdiv : (k * M + t) / M = k := by
            rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega),
              Nat.zero_add]
          have hmod : (k * M + t) % M = t := by
            rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
          have hne_end : t + 1 ≠ M := by omega
          have hstep : ∀ v : V, P.state G x (k * M + (t + 1)) v =
              { radii := (P.state G x (k * M + t) v).radii
                cur := (singleRunLDD wInt M).state G (rs ⟨k, hk_lt⟩) (t + 1) v
                done := (P.state G x (k * M + t) v).done } := by
            intro v
            rw [← Nat.add_assoc, CongestProtocol.state_succ]
            change (multiRunLDD wInt M T).recv (k * M + t) v (P.state G x (k * M + t) v) _ = _
            dsimp only [multiRunLDD]
            simp only [hM0, ↓reduceDIte, hmod, hne_end]
            congr 1
            rw [CongestProtocol.state_succ]
            change lddRelaxStep wInt M v (P.state G x (k * M + t) v).cur _ =
              lddRelaxStep wInt M v ((singleRunLDD wInt M).state G (rs ⟨k, hk_lt⟩) t v) _
            rw [hcur_t v]
            congr 1
            funext w
            split_ifs with hadj
            · exact congrArg some (hcur_t w)
            · rfl
          refine ⟨fun v ↦ by rw [hstep v], fun v i hi ↦ by rw [hstep v]; exact hdone_t v i hi⟩
      -- Final step `t = M - 1` of block `k` reaches `(k + 1) * M`:
      have hlast_eq : (k + 1) * M = k * M + (M - 1) + 1 := by
        rw [Nat.succ_mul]; omega
      obtain ⟨hcur_last, hdone_last⟩ := hinner (M - 1) (by omega)
      have hdiv_last : (k * M + (M - 1)) / M = k := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega),
          Nat.zero_add]
      have hmod_last : (k * M + (M - 1)) % M = M - 1 := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      have hend : (M - 1) + 1 = M := by omega
      have hrelax_eq : ∀ v : V,
          lddRelaxStep wInt M v (P.state G x (k * M + (M - 1)) v).cur
            (fun w ↦ if G.Adj v w then some (P.state G x (k * M + (M - 1)) w).cur else none) =
          (singleRunLDD wInt M).state G (rs ⟨k, hk_lt⟩) M v := by
        intro v
        have hstep_s := CongestProtocol.state_succ (singleRunLDD wInt M) G (rs ⟨k, hk_lt⟩) (M - 1) v
        rw [hend] at hstep_s
        rw [hstep_s]
        change _ = lddRelaxStep wInt M v
          ((singleRunLDD wInt M).state G (rs ⟨k, hk_lt⟩) (M - 1) v) _
        rw [hcur_last v]
        congr 1
        funext w
        split_ifs with hadj
        · exact congrArg some (hcur_last w)
        · rfl
      have hfinal : ∀ v : V, P.state G x ((k + 1) * M) v =
          { radii := (P.state G x (k * M + (M - 1)) v).radii
            cur := if hs1 : k + 1 < T then
              (v, ⟨M - (x v ⟨k + 1, hs1⟩).val, by omega⟩) else
              (singleRunLDD wInt M).state G (rs ⟨k, hk_lt⟩) M v
            done := Function.update (P.state G x (k * M + (M - 1)) v).done ⟨k, hk_lt⟩
              ((singleRunLDD wInt M).state G (rs ⟨k, hk_lt⟩) M v).1 } := by
        intro v
        rw [hlast_eq, CongestProtocol.state_succ]
        change (multiRunLDD wInt M T).recv (k * M + (M - 1)) v
          (P.state G x (k * M + (M - 1)) v) _ = _
        dsimp only [multiRunLDD]
        have hr_v := hradii (k * M + (M - 1)) v
        have hrel := hrelax_eq v
        have hsend_eq : (fun w ↦ if G.Adj v w then
            some (P.send (k * M + (M - 1)) w (P.state G x (k * M + (M - 1)) w) v) else none) =
            fun w ↦ if G.Adj v w then some (P.state G x (k * M + (M - 1)) w).cur else none := rfl
        rw [hsend_eq]
        simp only [hM0, ↓reduceDIte, hmod_last, hend, hdiv_last, hk_lt, hr_v, hrel]
      refine ⟨fun v i hi ↦ ?_, fun hk1 v ↦ ?_⟩
      · rw [hfinal v]
        by_cases hik : i = ⟨k, hk_lt⟩
        · subst hik
          simp only [Function.update_self]
          have hrun := singleRunLDD_run_eq hw M (rs ⟨k, hk_lt⟩) v
          rw [CongestProtocol.run_eq] at hrun
          exact hrun
        · simp only [Function.update_of_ne hik]
          have hlt : i.val < k := by
            have hne : i.val ≠ k := fun h ↦ hik (Fin.ext h)
            omega
          exact hdone_last v i hlt
      · rw [hfinal v]
        simp only [hk1, ↓reduceDIte]
        rw [CongestProtocol.state_zero]
        rfl
  rw [CongestProtocol.run_eq]
  exact (hblock T le_rfl).1 u s s.isLt

/-! ### Cluster Extraction and Theorem `thm:RoundCovers` (`main.tex:114-116, 216-234`) -/

/-- Extract the list of nonempty clusters from `T` center-assignment functions
`out : V → Fin T → V`. Each repetition `s : Fin T` partitions `V`, so every vertex appears in at
most `T` clusters. -/
noncomputable def clustersOfMultiCenters {V : Type u} [Fintype V] {T : ℕ}
    (out : V → Fin T → V) : List (Finset V) := by
  classical
  exact (List.finRange T).flatMap fun s ↦
    (Finset.univ.toList.map fun c : V ↦ Finset.univ.filter fun u ↦ out u s = c).filter
      fun C ↦ decide C.Nonempty

/-- Exact cluster membership in `clustersOfMultiCenters out`. -/
theorem mem_clustersOfMultiCenters_iff {V : Type u} [Fintype V] [DecidableEq V] {T : ℕ}
    {out : V → Fin T → V} {C : Finset V} :
    C ∈ clustersOfMultiCenters out ↔
      C.Nonempty ∧ ∃ (s : Fin T) (c : V), C = Finset.univ.filter fun u ↦ out u s = c := by
  classical
  unfold clustersOfMultiCenters
  simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_filter, List.mem_map,
    Finset.mem_toList, Finset.mem_univ, decide_eq_true_eq]
  constructor
  · rintro ⟨s, ⟨c, rfl⟩, hne⟩; exact ⟨hne, s, c, by ext u; simp⟩
  · rintro ⟨hne, s, c, rfl⟩; exact ⟨s, ⟨c, by ext u; simp⟩, hne⟩

/-- Exact length of `clustersOfMultiCenters out`: sum over runs of nonempty clusters. -/
theorem length_clustersOfMultiCenters {V : Type u} [Fintype V] [DecidableEq V] {T : ℕ}
    (out : V → Fin T → V) :
    (clustersOfMultiCenters out).length =
      ∑ s : Fin T, (Finset.univ.filter fun c : V ↦
        (Finset.univ.filter fun u ↦ out u s = c).Nonempty).card := by
  unfold clustersOfMultiCenters
  rw [List.length_flatMap, Fin.sum_univ_def]
  congr 1
  refine List.map_congr_left fun s _ ↦ ?_
  have hL : ∀ (L : List V) (f : V → Finset V) (p : Finset V → Bool),
      (∀ c, p (f c) = decide (Finset.univ.filter fun u ↦ out u s = c).Nonempty) →
      ((L.map f).filter p).length =
      (L.filter fun c : V ↦ decide (Finset.univ.filter fun u ↦ out u s = c).Nonempty).length := by
    intro L f p hp
    induction L with
    | nil => simp
    | cons c rest ih =>
      simp only [List.map_cons, List.filter_cons, hp c]
      split_ifs <;> simp [ih]
  rw [hL _ _ _ fun c ↦ by
    have heq : (@Finset.filter V (fun u ↦ out u s = c) (Classical.decPred _) Finset.univ) =
        Finset.univ.filter (fun u ↦ out u s = c) := by ext u; simp
    rw [heq]]
  rw [← Finset.length_toList (Finset.univ.filter fun c : V ↦
    (Finset.univ.filter fun u ↦ out u s = c).Nonempty)]
  exact ((List.perm_ext_iff_of_nodup ((Finset.nodup_toList _).filter _)
    (Finset.nodup_toList _)).mpr fun x ↦ by simp).length_eq

/-- Deterministic overlap bound: every vertex belongs to at most `T` clusters of
`clustersOfMultiCenters out`. -/
theorem clusterOverlap_clustersOfMultiCenters_le {V : Type u} [Fintype V] {T : ℕ}
    (out : V → Fin T → V) (v : V) :
    clusterOverlap (clustersOfMultiCenters out) v ≤ T := by
  classical
  have hcount_flat : ∀ (L : List (Fin T)) (f : Fin T → List (Finset V)),
      clusterOverlap (L.flatMap f) v = (L.map fun s ↦ clusterOverlap (f s) v).sum := by
    intro L f; induction L with
    | nil => simp
    | cons s rest ih => simp [clusterOverlap_append, ih]
  unfold clustersOfMultiCenters
  rw [hcount_flat]
  have hsingle : ∀ s : Fin T,
      clusterOverlap ((Finset.univ.toList.map fun c : V ↦
        Finset.univ.filter fun u ↦ out u s = c).filter fun C ↦ decide C.Nonempty) v ≤ 1 := by
    intro s
    have hfilt : ∀ (L : List (Finset V)) (p : Finset V → Bool),
        clusterOverlap (L.filter p) v ≤ clusterOverlap L v := by
      intro L p; induction L with
      | nil => simp
      | cons C rest ih =>
        rw [List.filter_cons]; split_ifs <;> (simp only [clusterOverlap_cons]; omega)
    refine (hfilt _ _).trans ?_
    have hle1 : ∀ (L : List V), L.Nodup →
        clusterOverlap (L.map fun c : V ↦ Finset.univ.filter fun u ↦ out u s = c) v ≤ 1 := by
      intro L hnd; induction L with
      | nil => simp
      | cons c rest ih =>
        rw [List.nodup_cons] at hnd; rw [List.map_cons, clusterOverlap_cons]
        by_cases hvc : v ∈ Finset.univ.filter (fun u ↦ out u s = c)
        · have heq : out v s = c := (Finset.mem_filter.mp hvc).2
          have hzero : clusterOverlap
              (rest.map fun c' : V ↦ Finset.univ.filter fun u ↦ out u s = c') v = 0 := by
            have hnot : ∀ c' ∈ rest, v ∉ Finset.univ.filter (fun u ↦ out u s = c') := by
              intro c' hc' hv'
              exact hnd.1 (heq ▸ (Finset.mem_filter.mp hv').2 ▸ hc')
            clear ih hnd hvc heq; induction rest with
            | nil => simp
            | cons a tl ihtl =>
              rw [List.map_cons, clusterOverlap_cons]
              simp [hnot a (by simp), ihtl fun c' hc' ↦ hnot c' (by simp [hc'])]
          simp [hvc, hzero]
        · simp [hvc, ih hnd.2]
    exact hle1 _ (Finset.nodup_toList Finset.univ)
  calc ((List.finRange T).map fun s ↦ clusterOverlap _ v).sum
      ≤ ((List.finRange T).map fun _ ↦ 1).sum := List.sum_le_sum fun s _ ↦ hsingle s
    _ = T := by simp

private theorem strongDiamLe_of_rounded {V : Type u} [Finite V] {G : SimpleGraph V}
    {w : Sym2 V → ℝ}
    (hw : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w s(a, b))
    {η Dhat : ℝ} (hη : 0 < η) (hDhat : 0 ≤ Dhat) {C : Set V}
    (hstrong : strongDiamLe G (roundedWeight w η) C Dhat) :
    strongDiamLe G w C (η * Dhat) := by
  intro u hu v hv
  have h1 := hstrong u hu v hv
  have hreach : (G.induce C).Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
    by_contra hnr
    rw [graphDist_eq_top_of_not_reachable hnr] at h1
    exact ENNReal.ofReal_ne_top (top_le_iff.mp h1)
  have hwnn : ∀ ⦃a b : C⦄, (G.induce C).Adj a b →
      0 ≤ inducedWeight (roundedWeight w η) s(a, b) := by
    intro a b _
    rw [inducedWeight_mk, roundedWeight_apply]
    exact Nat.cast_nonneg _
  obtain ⟨p, -, hp⟩ := exists_isPath_eq_graphDist hwnn hreach
  have hp_le : SimpleGraph.walkLength (inducedWeight (roundedWeight w η)) p ≤ Dhat := by
    rw [← hp] at h1
    exact (ENNReal.ofReal_le_ofReal_iff hDhat).mp h1
  have hmap_w : ∀ {a b : C} (q : (G.induce C).Walk a b),
      SimpleGraph.walkLength (inducedWeight w) q =
        SimpleGraph.walkLength w (q.map (SimpleGraph.Embedding.induce C).toHom) := by
    intro a b q
    induction q with
    | nil => simp
    | cons _ rest ih =>
      simp only [SimpleGraph.Walk.map_cons, SimpleGraph.walkLength_cons, inducedWeight_mk, ih]
      rfl
  have hmap_r : ∀ {a b : C} (q : (G.induce C).Walk a b),
      SimpleGraph.walkLength (inducedWeight (roundedWeight w η)) q =
        SimpleGraph.walkLength (roundedWeight w η)
          (q.map (SimpleGraph.Embedding.induce C).toHom) := by
    intro a b q
    induction q with
    | nil => simp
    | cons _ rest ih =>
      simp only [SimpleGraph.Walk.map_cons, SimpleGraph.walkLength_cons, inducedWeight_mk, ih]
      rfl
  have hlen : SimpleGraph.walkLength (inducedWeight w) p ≤ η * Dhat := by
    rw [hmap_w p]
    have hlow := (walkLength_rounded_bounds hw hη
      (p.map (SimpleGraph.Embedding.induce C).toHom)).1
    rw [← hmap_r p] at hlow
    exact hlow.trans (mul_le_mul_of_nonneg_left hp_le hη.le)
  exact (graphDist_le_of_walk p).trans (ENNReal.ofReal_le_ofReal hlen)

/-- **Main CONGEST Cover Theorem (`thm:RoundCovers`, neighborhood-cover form)**
(`main.tex:114-116, 216-234`):
For any finite weighted graph `(G, w)` with `n = |V| ≥ 2` and positive edge weights, hop limit
`ℓ ≥ 1`, distance threshold `W > 0`, and failure exponent `c ≥ 1`, let:
- `η = W / ℓ`, `ρ = 2 * ℓ`, `α = 1 / (4 * ℓ + 1)`,
- `M = ⌈(4 * ℓ + 1) * (log n + 3)⌉ = O(ℓ log n)`,
- `T = ⌈4 * (c + 1) * log n⌉ = O(log n)`.

Running the deterministic `CONGEST` protocol `multiRunLDD (roundedIntWeight w η) M T` on
i.i.d. `truncGeomPMF α M` local inputs executes in `R = T * M = O(ℓ log² n)` rounds with
`O(log n)`-bit messages (alphabet size `n * (M + 1)`) and outputs clusters of deterministic strong
diameter `≤ 2 * η * M = O(W log n)` and deterministic overlap `≤ T = O(log n)` forming an
`ℓ`-limited `W`-neighborhood cover with probability at least `1 - n⁻ᶜ`. -/
theorem congest_limited_neighborhood_cover {V : Type u} [Fintype V] [LinearOrder V]
    {G : SimpleGraph V} {w : Sym2 V → ℝ}
    (hw : ∀ ⦃a b : V⦄, G.Adj a b → 0 < w s(a, b))
    (hn : 2 ≤ Fintype.card V) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {W : ℝ} (hW : 0 < W) {c : ℕ} (hc : 1 ≤ c) :
    let n : ℕ := Fintype.card V
    let η : ℝ := W / (ℓ : ℝ)
    let α : ℝ := 1 / ((4 * ℓ + 1 : ℕ) : ℝ)
    let M : ℕ := Nat.ceil (((4 * ℓ + 1 : ℕ) : ℝ) * (Real.log (n : ℝ) + 3))
    let T : ℕ := Nat.ceil (4 * ((c + 1 : ℕ) : ℝ) * Real.log (n : ℝ))
    let P := multiRunLDD (roundedIntWeight w η) M T
    let hα : 0 < α := by positivity
    (Fintype.card (V × Fin (M + 1)) = n * (M + 1)) ∧
    ((T * M : ℝ) ≤ 100 * ((c + 1 : ℕ) : ℝ) * (ℓ : ℝ) * (Real.log (n : ℝ) + 3) ^ 2) ∧
    (2 * η * (M : ℝ) ≤ 12 * W * (Real.log (n : ℝ) + 3)) ∧
    ((multiRunMPXPMF V α hα M T).toOuterMeasure
      { rs | IsLimitedNeighborhoodCover G w ℓ W (2 * η * (M : ℝ)) T
          (clustersOfMultiCenters (P.run G (fun v s ↦ rs s v) (T * M))) }).toReal ≥
      1 - (n : ℝ)⁻¹ ^ c := by
  classical
  intro n η α M T P hα
  have hℓR : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (show 0 < ℓ by omega)
  have hη : 0 < η := div_pos hW hℓR
  have hw0 : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w s(a, b) := fun a b h ↦ (hw h).le
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn_gt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn_gt1
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log (n : ℝ) := by
    have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hlog2_le : Real.log 2 ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) h2
    linarith [Real.log_two_gt_d9]
  have hM_pos : 1 ≤ M := by
    have hgt : (0 : ℝ) < ((4 * ℓ + 1 : ℕ) : ℝ) * (Real.log (n : ℝ) + 3) := by positivity
    exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hgt).ne'
  have hT_pos : 1 ≤ T := by
    have hgt : (0 : ℝ) < 4 * ((c + 1 : ℕ) : ℝ) * Real.log (n : ℝ) := by positivity
    exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hgt).ne'
  have hM_ub : (M : ℝ) ≤ 6 * (ℓ : ℝ) * (Real.log (n : ℝ) + 3) := by
    have h1 : (M : ℝ) < ((4 * ℓ + 1 : ℕ) : ℝ) * (Real.log (n : ℝ) + 3) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hℓ1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
    push_cast at h1
    nlinarith
  have hT_ub : (T : ℝ) ≤ 6 * ((c + 1 : ℕ) : ℝ) * (Real.log (n : ℝ) + 3) := by
    have h1 : (T : ℝ) < 4 * ((c + 1 : ℕ) : ℝ) * Real.log (n : ℝ) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hc1 : (1 : ℝ) ≤ ((c + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ c + 1 by omega)
    nlinarith
  refine ⟨by simp [n], ?_, ?_, ?_⟩
  · have hmul : (T : ℝ) * (M : ℝ) ≤
        (6 * ((c + 1 : ℕ) : ℝ) * (Real.log (n : ℝ) + 3)) *
        (6 * (ℓ : ℝ) * (Real.log (n : ℝ) + 3)) :=
      mul_le_mul hT_ub hM_ub (Nat.cast_nonneg M) (by positivity)
    have hcast : ((T * M : ℕ) : ℝ) = (T : ℝ) * (M : ℝ) := Nat.cast_mul T M
    nlinarith [sq_nonneg (Real.log (n : ℝ) + 3)]
  · calc 2 * η * (M : ℝ)
        ≤ 2 * (W / (ℓ : ℝ)) * (6 * (ℓ : ℝ) * (Real.log (n : ℝ) + 3)) := by
          gcongr
      _ = 12 * W * (Real.log (n : ℝ) + 3) := by
          field_simp [hℓR.ne']
          ring
  · -- Probability bound: `Pr[Bad] ≤ n⁻ᶜ`.
    let wInt : Sym2 V → ℕ := roundedIntWeight w η
    let wR : Sym2 V → ℝ := roundedWeight w η
    have hwR_eq : wR = fun e ↦ (wInt e : ℝ) := funext fun e ↦ roundedWeight_apply w η e
    have hwInt : ∀ ⦃a b : V⦄, G.Adj a b → 1 ≤ wInt s(a, b) := roundedIntWeight_pos hw hη
    let ρ : ℕ := 2 * ℓ
    let SingleBad : V → Set (V → Fin (M + 1)) := fun u ↦
      { r | ¬ ∃ center : V, ball G wR u (ρ : ℝ) ⊆
        mpxCluster G wR (fun v ↦ ((r v).val : ℝ)) center }
    let MultiBad : V → Set (Fin T → V → Fin (M + 1)) := fun u ↦
      Set.pi Set.univ fun _ : Fin T ↦ SingleBad u
    -- Step A: Every `rs ∉ ⋃ u, MultiBad u` produces a valid `IsLimitedNeighborhoodCover`!
    have hGood_sub : (⋃ u : V, MultiBad u)ᶜ ⊆
        { rs | IsLimitedNeighborhoodCover G w ℓ W (2 * η * (M : ℝ)) T
            (clustersOfMultiCenters (P.run G (fun v s ↦ rs s v) (T * M))) } := by
      intro rs hrs
      have hout : ∀ (v : V) (s : Fin T),
          P.run G (fun x i ↦ rs i x) (T * M) v s =
            mpxCenter G wR (fun x ↦ ((rs s x).val : ℝ)) v := fun v s ↦ by
        rw [hwR_eq]
        exact multiRunLDD_run_eq hwInt hM_pos T rs v s
      refine ⟨?_, fun v ↦ clusterOverlap_clustersOfMultiCenters_le _ v, ?_⟩
      · intro C hC
        obtain ⟨_, s, center, rfl⟩ := mem_clustersOfMultiCenters_iff.mp hC
        have hdiam_hat : strongDiamLe G wR
            (mpxCluster G wR (fun x ↦ ((rs s x).val : ℝ)) center) (2 * (M : ℝ)) := fun a ha b hb ↦
          (mpxCluster_strongDiamLe (fun _ _ _ ↦ by rw [hwR_eq]; exact Nat.cast_nonneg _)
            (fun _ ↦ Nat.cast_nonneg _) center a ha b hb).trans
            (ENNReal.ofReal_le_ofReal (by
              have : ((rs s center).val : ℝ) ≤ (M : ℝ) := by
                exact_mod_cast Nat.le_of_lt_succ (rs s center).isLt
              linarith))
        have hdiam_eq : strongDiamLe G w
            (mpxCluster G wR (fun x ↦ ((rs s x).val : ℝ)) center) (2 * η * (M : ℝ)) := by
          simpa only [mul_left_comm, mul_assoc] using
            strongDiamLe_of_rounded hw0 hη (by positivity) hdiam_hat
        convert hdiam_eq using 1; ext u; simp [mem_mpxCluster_iff, hout u s]
      · intro u
        have hnotbad : rs ∉ MultiBad u := fun h ↦ hrs (Set.mem_iUnion.mpr ⟨u, h⟩)
        simp only [MultiBad, Set.mem_pi, Set.mem_univ, forall_true_left, not_forall,
          SingleBad, Set.mem_ofPred_eq, not_not] at hnotbad
        obtain ⟨s, center, hsub_ball⟩ := hnotbad
        let C : Finset V := Finset.univ.filter fun x ↦
          P.run G (fun v s ↦ rs s v) (T * M) x s = center
        have hhop_sub : hopBall G w ℓ u W ⊆ ball G wR u (ρ : ℝ) := by
          intro z hz
          rw [mem_hopBall_iff] at hz
          obtain ⟨p, hplen, hpeq⟩ :=
            exists_walk_eq_hopDist (lt_of_le_of_lt hz ENNReal.ofReal_lt_top)
          have hwp : SimpleGraph.walkLength w p ≤ W :=
            (ENNReal.ofReal_le_ofReal_iff hW.le).mp (hpeq ▸ hz)
          have hupp := (walkLength_rounded_bounds hw0 hη p).2
          have h1 : (p.length : ℝ) * η ≤ W :=
            (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hplen) hη.le).trans
              (by dsimp only [η]; rw [mul_div_cancel₀ W hℓR.ne'])
          have hmul_le : η * SimpleGraph.walkLength wR p ≤ 2 * W := by dsimp only [wR]; linarith
          have hwr_le : SimpleGraph.walkLength wR p ≤ (ρ : ℝ) := by
            have h1' : SimpleGraph.walkLength wR p ≤ (2 * W) / η :=
              (le_div_iff₀ hη).mpr (by linarith)
            have h2 : (2 * W) / η = (ρ : ℝ) := by
              dsimp only [η, ρ]; push_cast; field_simp [hW.ne', hℓR.ne']
            linarith
          exact mem_ball_iff.mpr
            ((graphDist_le_of_walk p).trans (ENNReal.ofReal_le_ofReal hwr_le))
        have hu_mem : u ∈ C := by
          have hu_in := hsub_ball (hhop_sub (self_mem_hopBall G w ℓ u W))
          simp only [C, Finset.mem_filter, Finset.mem_univ, true_and, hout u s]
          exact hu_in
        have hC_mem : C ∈ clustersOfMultiCenters (P.run G (fun v s ↦ rs s v) (T * M)) :=
          mem_clustersOfMultiCenters_iff.mpr ⟨⟨u, hu_mem⟩, s, center, rfl⟩
        refine ⟨C, hC_mem, fun z hz ↦ ?_⟩
        have hz_cl := hsub_ball (hhop_sub hz)
        simp only [C, Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_univ, true_and, hout z s]
        exact hz_cl
    -- Step B: Single-run failure probability `≤ 3 / 4`.
    have hsingle_bad : ∀ u : V,
        ((discreteMPXPMF V α hα M).toOuterMeasure (SingleBad u)).toReal ≤ 3 / 4 := by
      intro u
      have hpad' : Real.exp (-α) ^ (2 * ρ + 1) - (n : ℝ) * Real.exp (-α) ^ M ≤
          ((discreteMPXPMF V α hα M).toOuterMeasure
            { r | ∃ center : V, ball G wR u (ρ : ℝ) ⊆
              mpxCluster G wR (fun v ↦ ((r v).val : ℝ)) center }).toReal := by
        simpa only [← hwR_eq, n] using discrete_mpx_padding (G := G) (wInt := wInt) hα M ρ u
      have hcompl := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl
        (discreteMPXPMF V α hα M)
        { r | ∃ center : V, ball G wR u (ρ : ℝ) ⊆
          mpxCluster G wR (fun v ↦ ((r v).val : ℝ)) center }
      have hq_exp : Real.exp (-α) ^ (2 * ρ + 1) = Real.exp (-1) := by
        rw [← Real.exp_nat_mul]; congr 1
        have hne : ((4 * ℓ + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        dsimp only [α, ρ]; rw [show 2 * (2 * ℓ) + 1 = 4 * ℓ + 1 by omega]; field_simp [hne]
      have hqM_le : (n : ℝ) * Real.exp (-α) ^ M ≤ Real.exp (-3) := by
        rw [← Real.exp_nat_mul]
        have hM_ge : ((4 * ℓ + 1 : ℕ) : ℝ) * (Real.log (n : ℝ) + 3) ≤ (M : ℝ) := Nat.le_ceil _
        have hexp_le : (M : ℝ) * (-α) ≤ -(Real.log (n : ℝ) + 3) := by
          have h1 := mul_le_mul_of_nonneg_left hM_ge hα.le
          have h2 : α * (((4 * ℓ + 1 : ℕ) : ℝ) * (Real.log (n : ℝ) + 3)) =
              Real.log (n : ℝ) + 3 := by
            have hne : ((4 * ℓ + 1 : ℕ) : ℝ) ≠ 0 := by positivity
            dsimp only [α]; field_simp [hne]
          linarith
        calc (n : ℝ) * Real.exp ((M : ℝ) * (-α))
            ≤ (n : ℝ) * Real.exp (-(Real.log (n : ℝ) + 3)) := by gcongr
          _ = (n : ℝ) * (Real.exp (-Real.log (n : ℝ)) * Real.exp (-3)) := by
              rw [neg_add, Real.exp_add]
          _ = Real.exp (-3) := by
              rw [Real.exp_neg, Real.exp_log hn_pos, ← mul_assoc, mul_inv_cancel₀ hn_pos.ne',
                one_mul]
      have hnum : (1 : ℝ) / 4 ≤ Real.exp (-1) - Real.exp (-3) := by
        have he_hi : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
        have he_lo : (5 : ℝ) / 2 < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
        have h1 : (1 : ℝ) / 3 < Real.exp (-1) := by
          rw [Real.exp_neg, one_div]; exact inv_strictAnti₀ (Real.exp_pos 1) he_hi
        have h3 : Real.exp (-3) < 1 / 12 := by
          rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.exp_neg,
            show ((3 : ℕ) : ℝ) = (3 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul, one_div]
          exact inv_strictAnti₀ (by norm_num) (by nlinarith [sq_nonneg (Real.exp 1)])
        linarith
      change ((discreteMPXPMF V α hα M).toOuterMeasure
        { r | ∃ center : V, ball G wR u (ρ : ℝ) ⊆
          mpxCluster G wR (fun v ↦ ((r v).val : ℝ)) center }ᶜ).toReal ≤ 3 / 4
      linarith
    -- Step C: Multi-run failure probability per vertex `≤ n^{-(c+1)}`, union bound `≤ n⁻ᶜ`.
    have hmulti_bad : ∀ u : V,
        ((multiRunMPXPMF V α hα M T).toOuterMeasure (MultiBad u)).toReal ≤
          (n : ℝ)⁻¹ ^ (c + 1) := by
      intro u
      unfold multiRunMPXPMF
      rw [pi_toOuterMeasure_univ_pi]
      have hpow : ((discreteMPXPMF V α hα M).toOuterMeasure (SingleBad u)).toReal ^ T ≤
          (3 / 4 : ℝ) ^ T :=
        pow_le_pow_left₀ ENNReal.toReal_nonneg (hsingle_bad u) T
      have h34_exp : (3 / 4 : ℝ) ≤ Real.exp (-(1 / 4 : ℝ)) := by
        have h := Real.add_one_le_exp (-(1 / 4 : ℝ))
        linarith
      have hT_ge : 4 * ((c + 1 : ℕ) : ℝ) * Real.log (n : ℝ) ≤ (T : ℝ) := Nat.le_ceil _
      calc ((discreteMPXPMF V α hα M).toOuterMeasure (SingleBad u)).toReal ^ T
          ≤ (3 / 4 : ℝ) ^ T := hpow
        _ ≤ Real.exp (-(1 / 4 : ℝ)) ^ T := pow_le_pow_left₀ (by norm_num) h34_exp T
        _ = Real.exp ((T : ℝ) * (-(1 / 4 : ℝ))) := (Real.exp_nat_mul _ T).symm
        _ ≤ Real.exp (-(((c + 1 : ℕ) : ℝ) * Real.log (n : ℝ))) := by
            gcongr; linarith
        _ = (n : ℝ)⁻¹ ^ (c + 1) := by
            rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log hn_pos, inv_pow]
    have hunion_bad : ((multiRunMPXPMF V α hα M T).toOuterMeasure (⋃ u : V, MultiBad u)).toReal ≤
        (n : ℝ)⁻¹ ^ c := by
      have hU : (⋃ u : V, MultiBad u) = ⋃ u ∈ (Finset.univ : Finset V), MultiBad u := by simp
      rw [hU]
      calc ((multiRunMPXPMF V α hα M T).toOuterMeasure
              (⋃ u ∈ (Finset.univ : Finset V), MultiBad u)).toReal
          ≤ ∑ u ∈ (Finset.univ : Finset V),
              ((multiRunMPXPMF V α hα M T).toOuterMeasure (MultiBad u)).toReal :=
            Cslib.Probability.PMF.toOuterMeasure_toReal_biUnion_finset_le _ _ _
        _ ≤ ∑ _u ∈ (Finset.univ : Finset V), (n : ℝ)⁻¹ ^ (c + 1) :=
            Finset.sum_le_sum fun u _ ↦ hmulti_bad u
        _ = (n : ℝ) * (n : ℝ)⁻¹ ^ (c + 1) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ = (n : ℝ)⁻¹ ^ c := by
            rw [pow_succ', ← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul]
    have hcompl := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl
      (multiRunMPXPMF V α hα M T) (⋃ u : V, MultiBad u)
    have hmono := Cslib.Probability.PMF.toOuterMeasure_toReal_mono
      (multiRunMPXPMF V α hα M T) hGood_sub
    linarith

/-- **Theorem `thm:RoundCovers` (`main.tex:114-116, 216-226`)**:
Constructs BOTH an `ℓ`-limited `W`-pairwise cover AND a scale-restricted `[W, 2W]` pairwise cover
of strong diameter `O(W log n)` and vertex overlap `O(log n)` in `O(ℓ log² n)` `CONGEST` rounds
(which is also `O(ℓ log² n log W)` for `W ≥ 2`) with probability at least `1 - n⁻ᶜ`. -/
theorem congest_limited_pairwise_cover {V : Type u} [Fintype V] [LinearOrder V]
    {G : SimpleGraph V} {w : Sym2 V → ℝ}
    (hw : ∀ ⦃a b : V⦄, G.Adj a b → 0 < w s(a, b))
    (hn : 2 ≤ Fintype.card V) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {W : ℝ} (hW : 0 < W) {c : ℕ} (hc : 1 ≤ c) :
    let n : ℕ := Fintype.card V
    let η : ℝ := (2 * W) / (ℓ : ℝ)
    let α : ℝ := 1 / ((4 * ℓ + 1 : ℕ) : ℝ)
    let M : ℕ := Nat.ceil (((4 * ℓ + 1 : ℕ) : ℝ) * (Real.log (n : ℝ) + 3))
    let T : ℕ := Nat.ceil (4 * ((c + 1 : ℕ) : ℝ) * Real.log (n : ℝ))
    let P := multiRunLDD (roundedIntWeight w η) M T
    let hα : 0 < α := by positivity
    (Fintype.card (V × Fin (M + 1)) = n * (M + 1)) ∧
    ((T * M : ℝ) ≤ 100 * ((c + 1 : ℕ) : ℝ) * (ℓ : ℝ) * (Real.log (n : ℝ) + 3) ^ 2) ∧
    (2 * η * (M : ℝ) ≤ 24 * W * (Real.log (n : ℝ) + 3)) ∧
    ((multiRunMPXPMF V α hα M T).toOuterMeasure
      { rs |
        let 𝒞 := clustersOfMultiCenters (P.run G (fun v s ↦ rs s v) (T * M))
        IsLimitedPairwiseCover G w ℓ (2 * W) (2 * η * (M : ℝ)) T 𝒞 ∧
        IsScalePairwiseCover G w ℓ W (2 * W) (2 * η * (M : ℝ)) T 𝒞 ∧
        IsLimitedPairwiseCover G w ℓ W (2 * η * (M : ℝ)) T 𝒞 }).toReal ≥
      1 - (n : ℝ)⁻¹ ^ c := by
  intro n η α M T P hα
  have h2W : 0 < 2 * W := by linarith
  have hw0 : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w s(a, b) := fun a b h ↦ (hw h).le
  obtain ⟨hcard, hrounds, hdiam, hprob⟩ :=
    congest_limited_neighborhood_cover (G := G) (w := w) hw hn hℓ h2W hc
  refine ⟨hcard, hrounds, by linarith, ?_⟩
  refine le_trans hprob (Cslib.Probability.PMF.toOuterMeasure_toReal_mono _ fun rs hcov ↦ ?_)
  have hpc2 := hcov.toPairwiseCover hw0
  have hsc := hpc2.toScalePairwiseCover (W₁ := W)
  have hpc1 : IsLimitedPairwiseCover G w ℓ W (2 * η * (M : ℝ)) T
      (clustersOfMultiCenters (P.run G (fun v s ↦ rs s v) (T * M))) :=
    ⟨hpc2.1, hpc2.2.1, fun u v p hplen hwp ↦ hpc2.2.2 u v p hplen (by linarith)⟩
  exact ⟨hpc2, hsc, hpc1⟩

end Papers.arxiv_1911_07154
