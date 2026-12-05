module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Haoran Zhu, "The k-aggregation Closure for Covering Sets", arXiv:1911.12943v4,
https://arxiv.org/abs/1911.12943. Original paper copyright (c) 2019 the author, licensed under CC
BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
README.md. -/

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Normed.Module.FiniteDimension

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Tactic.Positivity
import Mathlib.Topology.MetricSpace.Sequences
import TauCeti.Analysis.Convex.Recession.Basic

/-!
# Conical Convergence and Extreme Points of Closed Convex Hulls

This module introduces conical convergence of sequences of nonzero vectors and proves the
Victor Klee / Hüsseinov extreme-point inclusion theorem for closed convex hulls of arbitrary
(possibly unbounded) closed subsets of finite-dimensional real normed spaces, together with
topological convex-hull and accumulation-point helpers used in characterizing extreme rays of
closed conical hulls.

## Main declarations

- `Papers.arxiv_1911_12943.ConicallyConverges`: conical convergence of a sequence of
  nonzero vectors to a nonzero limit via positive scalar multipliers, with its definitional API
  (`conicallyConverges_def`, `conicallyConverges_iff`, `ConicallyConverges.ne_zero_seq`,
  `ConicallyConverges.ne_zero_limit`, `ConicallyConverges.smul_limit`,
  `ConicallyConverges.comp_strictMono`, `ConicallyConverges.of_tendsto`).
- `Papers.arxiv_1911_12943.extremePoints_closure_convexHull_subset_of_isClosed`:
  every extreme point of `closure (convexHull ℝ S)` belongs to `S` whenever `S` is a closed
  subset of a finite-dimensional real normed space.
- `Papers.arxiv_1911_12943.closure_convexHull_closure_eq`:
  `closure (convexHull ℝ (closure S)) = closure (convexHull ℝ S)` in any real topological vector
  space.
- `Papers.arxiv_1911_12943.exists_injective_tendsto_of_mem_closure_diff`:
  any boundary accumulation point `x ∈ closure A \ A` in a metric space is the limit of an
  injective sequence in `A`.

## Source correspondence

Formalizes material from `elsarticle_closure.tex`
(`arXiv:1911.12943v4`), Section 2 ("Characterization of Extreme Rays for the Closed Conical Hull"):
- Def. 2 (conical convergence, lines 566–568): `Papers.arxiv_1911_12943.ConicallyConverges`.
- Lem. 5 (`\label{lem: victor_klee_extreme}`, lines 598–601; Victor Klee 1957 Thm. 3.5 /
  Hüsseinov 1999 Lem. 2.4):
  `Papers.arxiv_1911_12943.extremePoints_closure_convexHull_subset_of_isClosed` (holds for empty
  closed `S` as well, so no nonemptiness hypothesis is required).
- Supporting identities used in the proof of Lem. 3 (`\label{lem: main}`, lines 579–582):
  `Papers.arxiv_1911_12943.closure_convexHull_closure_eq` and
  `Papers.arxiv_1911_12943.exists_injective_tendsto_of_mem_closure_diff`.
-/

public section

open Filter Set Topology

namespace Papers.arxiv_1911_12943

/-! ### Section 1: Conical convergence -/

section ConicalConvergence

variable {E : Type*} [AddCommMonoid E] [TopologicalSpace E] [Module ℝ E]

/-- A sequence `u : ℕ → E` of nonzero vectors conically converges to a nonzero vector `v : E`
if there exists a sequence of strictly positive real scalars `lam : ℕ → ℝ` such that
`lam i • u i → v` as `i → ∞`. -/
@[expose] def ConicallyConverges (u : ℕ → E) (v : E) : Prop :=
  (∀ i, u i ≠ 0) ∧ v ≠ 0 ∧
    ∃ lam : ℕ → ℝ, (∀ i, 0 < lam i) ∧ Tendsto (fun i ↦ lam i • u i) atTop (𝓝 v)

theorem conicallyConverges_def (u : ℕ → E) (v : E) :
    ConicallyConverges u v =
      ((∀ i, u i ≠ 0) ∧ v ≠ 0 ∧
        ∃ lam : ℕ → ℝ, (∀ i, 0 < lam i) ∧ Tendsto (fun i ↦ lam i • u i) atTop (𝓝 v)) :=
  rfl

@[simp, grind =]
theorem conicallyConverges_iff (u : ℕ → E) (v : E) :
    ConicallyConverges u v ↔
      (∀ i, u i ≠ 0) ∧ v ≠ 0 ∧
        ∃ lam : ℕ → ℝ, (∀ i, 0 < lam i) ∧ Tendsto (fun i ↦ lam i • u i) atTop (𝓝 v) :=
  Iff.rfl

/-- Every term of a conically convergent sequence is nonzero. -/
theorem ConicallyConverges.ne_zero_seq {u : ℕ → E} {v : E} (h : ConicallyConverges u v) (i : ℕ) :
    u i ≠ 0 :=
  h.1 i

/-- The limit of a conically convergent sequence is nonzero. -/
theorem ConicallyConverges.ne_zero_limit {u : ℕ → E} {v : E} (h : ConicallyConverges u v) :
    v ≠ 0 :=
  h.2.1

/-- Passing to a strictly monotone subsequence preserves conical convergence. -/
theorem ConicallyConverges.comp_strictMono {u : ℕ → E} {v : E} (h : ConicallyConverges u v)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) : ConicallyConverges (u ∘ φ) v := by
  obtain ⟨hu, hv, lam, hlam, hlim⟩ := h
  refine ⟨fun i ↦ hu (φ i), hv, lam ∘ φ, fun i ↦ hlam (φ i), ?_⟩
  exact hlim.comp hφ.tendsto_atTop

/-- Ordinary convergence of a sequence of nonzero vectors to a nonzero limit implies conical
convergence (with unit multipliers). -/
theorem ConicallyConverges.of_tendsto {u : ℕ → E} {v : E} (hu : ∀ i, u i ≠ 0) (hv : v ≠ 0)
    (hlim : Tendsto u atTop (𝓝 v)) : ConicallyConverges u v := by
  refine ⟨hu, hv, fun _ ↦ (1 : ℝ), fun _ ↦ zero_lt_one, ?_⟩
  simpa only [one_smul] using hlim

/-- Scaling the limit of a conically convergent sequence by a strictly positive scalar preserves
conical convergence. -/
theorem ConicallyConverges.smul_limit [ContinuousConstSMul ℝ E] {u : ℕ → E} {v : E}
    (h : ConicallyConverges u v) {c : ℝ} (hc : 0 < c) : ConicallyConverges u (c • v) := by
  obtain ⟨hu, hv, lam, hlam, hlim⟩ := h
  refine ⟨hu, ?_, fun i ↦ c * lam i, fun i ↦ mul_pos hc (hlam i), ?_⟩
  · intro hcv
    have h1 : c⁻¹ • (c • v) = 0 := by rw [hcv, smul_zero]
    rw [inv_smul_smul₀ hc.ne'] at h1
    exact hv h1
  · have hmul : Tendsto (fun i ↦ c • (lam i • u i)) atTop (𝓝 (c • v)) :=
      hlim.const_smul c
    simpa only [smul_smul] using hmul

end ConicalConvergence

section ClosureConvexHullHelpers

/-- Taking the closure of a set before taking the closed convex hull does not change the closed
convex hull. -/
theorem closure_convexHull_closure_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E] (S : Set E) :
    closure (convexHull ℝ (closure S)) = closure (convexHull ℝ S) := by
  apply Subset.antisymm
  · refine closure_minimal ?_ isClosed_closure
    have hconv : Convex ℝ (closure (convexHull ℝ S)) := by
      intro x hx y hy a b ha hb hab
      let f : E → E → E := fun x' y' ↦ a • x' + b • y'
      have hf : Continuous (Function.uncurry f) :=
        (continuous_fst.const_smul a).add (continuous_snd.const_smul b)
      exact show f x y ∈ closure (convexHull ℝ S) from
        map_mem_closure₂ hf hx hy fun _ hx' _ hy' ↦ (convex_convexHull ℝ S) hx' hy' ha hb hab
    exact convexHull_min (closure_mono (subset_convexHull ℝ S)) hconv
  · exact closure_mono (convexHull_mono subset_closure)

/-- Any point in `closure A \ A` in a metric space is the limit of an injective sequence of points
in `A`. -/
theorem exists_injective_tendsto_of_mem_closure_diff {X : Type*} [MetricSpace X] {A : Set X}
    {x : X} (hxcl : x ∈ closure A) (hxA : x ∉ A) :
    ∃ s : ℕ → X, (∀ i, s i ∈ A) ∧ Function.Injective s ∧ Tendsto s atTop (𝓝 x) := by
  classical
  have hstep : ∀ ε : ℝ, 0 < ε → ∃ y ∈ A, dist y x < ε := by
    intro ε hε
    obtain ⟨y, hyA, hdy⟩ := Metric.mem_closure_iff.mp hxcl ε hε
    exact ⟨y, hyA, by simpa only [dist_comm] using hdy⟩
  let next : ℕ → { y : X // y ∈ A } → { y : X // y ∈ A } := fun n y =>
    let r : ℝ := min (1 / ((n : ℝ) + 2)) (dist (y : X) x)
    have hr : 0 < r := by
      refine lt_min (by positivity) ?_
      exact dist_pos.mpr (fun hyx => hxA (hyx ▸ y.2))
    let h := hstep r hr
    ⟨Classical.choose h, (Classical.choose_spec h).1⟩
  have hnext_lt : ∀ (n : ℕ) (y : { y : X // y ∈ A }),
      dist (next n y : X) x < min (1 / ((n : ℝ) + 2)) (dist (y : X) x) := by
    intro n y
    exact (Classical.choose_spec (hstep (min (1 / ((n : ℝ) + 2)) (dist (y : X) x))
      (lt_min (by positivity) (dist_pos.mpr (fun hyx => hxA (hyx ▸ y.2)))))).2
  have h0_ex := hstep 1 zero_lt_one
  let y0 : { y : X // y ∈ A } := ⟨Classical.choose h0_ex, (Classical.choose_spec h0_ex).1⟩
  let seq : ℕ → { y : X // y ∈ A } := Nat.rec y0 next
  have hdist_step : ∀ n : ℕ, dist (seq (n + 1)).1 x < dist (seq n).1 x := fun n ↦
    lt_of_lt_of_le (hnext_lt n (seq n)) (min_le_right _ _)
  have hdist_anti : StrictAnti (fun n : ℕ ↦ dist (seq n).1 x) :=
    strictAnti_nat_of_succ_lt hdist_step
  have hdist_bound : ∀ n : ℕ, dist (seq n).1 x < 1 / ((n : ℝ) + 1) := by
    intro n
    cases n with
    | zero =>
      have h0 : dist (seq 0).1 x < 1 := (Classical.choose_spec h0_ex).2
      simpa only [Nat.cast_zero, zero_add, div_one] using h0
    | succ m =>
      have hlt := lt_of_lt_of_le (hnext_lt m (seq m)) (min_le_left _ _)
      have hcast : ((m + 1 : ℕ) : ℝ) + 1 = (m : ℝ) + 2 := by push_cast; ring
      simpa only [seq, hcast] using hlt
  refine ⟨fun n ↦ (seq n).1, fun n ↦ (seq n).2, ?_, ?_⟩
  · intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (hdist_anti hlt).ne' (congrArg (fun z => dist z x) hij)
    · exact (hdist_anti hgt).ne (congrArg (fun z => dist z x) hij)
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn ↦ (hdist_bound n).trans_le ?_⟩
    have hle : (N : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hn 1
    exact (one_div_le_one_div_of_le (by positivity) hle).trans hN.le

end ClosureConvexHullHelpers

section VictorKleeHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If `s k ∈ C` for a closed convex set `C`, `‖s k‖ → ∞`, and `‖s k‖⁻¹ • s k → d`, then `d` lies
in the recession cone `Set.recessionCone ℝ C`. -/
private lemma mem_recessionCone_of_unbounded_dir {C : Set E} (hCconv : Convex ℝ C)
    (hCclosed : IsClosed C) {s : ℕ → E} (hsC : ∀ k, s k ∈ C)
    (hnorm : Tendsto (fun k ↦ ‖s k‖) atTop atTop) {d : E}
    (hdir : Tendsto (fun k ↦ (‖s k‖)⁻¹ • s k) atTop (𝓝 d)) :
    d ∈ Set.recessionCone ℝ C := by
  have hne : C.Nonempty := ⟨s 0, hsC 0⟩
  have hmem_asymp : d ∈ asymptoticCone ℝ C := by
    rw [mem_asymptoticCone_iff]
    have htend : Tendsto (fun k ↦ ‖s k‖ • ((‖s k‖)⁻¹ • s k)) atTop
        (AffineSpace.asymptoticNhds ℝ E d) :=
      hnorm.atTop_smul_nhds_tendsto_asymptoticNhds hdir
    have hev : ∀ᶠ k in atTop, ‖s k‖ • ((‖s k‖)⁻¹ • s k) ∈ C := by
      filter_upwards [hnorm.eventually_gt_atTop 0] with k hk
      rw [smul_inv_smul₀ hk.ne']
      exact hsC k
    exact htend.frequently hev.frequently
  have heq := hCconv.recessionCone_eq_asymptoticCone hCclosed hne
  have : d ∈ (Set.recessionCone ℝ C : Set E) := by rwa [heq]
  exact this

/-- If a point `x₀` is an extreme point of a convex set `C` and is a finite convex combination of
points in `C`, then every summand with strictly positive weight equals `x₀`. -/
private lemma eq_of_mem_extremePoints_of_convex_comb {C : Set E} (hCconv : Convex ℝ C)
    {x₀ : E} (hx₀ : x₀ ∈ C.extremePoints ℝ) {ι : Type*} {J : Finset ι}
    {w : ι → ℝ} {p : ι → E} (hw : ∀ j ∈ J, 0 ≤ w j) (hsum : ∑ j ∈ J, w j = 1)
    (hp : ∀ j ∈ J, p j ∈ C) (heq : ∑ j ∈ J, w j • p j = x₀)
    {j₀ : ι} (hj₀ : j₀ ∈ J) (hwj₀ : 0 < w j₀) : p j₀ = x₀ := by
  classical
  by_cases h1 : w j₀ = 1
  · have hother : ∀ j ∈ J, j ≠ j₀ → w j = 0 := by
      intro j hj hne
      have hle : w j₀ + w j ≤ ∑ i ∈ J, w i := by
        have hsub : ({j₀, j} : Finset ι) ⊆ J := by
          intro i hi
          simp only [Finset.mem_insert, Finset.mem_singleton] at hi
          rcases hi with rfl | rfl <;> assumption
        have h := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i hi _ ↦ hw i hi)
        rwa [Finset.sum_pair hne.symm] at h
      linarith [hw j hj]
    have hsingle : ∑ j ∈ J, w j • p j = w j₀ • p j₀ := by
      rw [Finset.sum_eq_single j₀]
      · intro j hj hne
        rw [hother j hj hne, zero_smul]
      · intro hnot
        exact absurd hj₀ hnot
    rw [hsingle, h1, one_smul] at heq
    exact heq
  · have hwlt : w j₀ < 1 := by
      have hle : w j₀ ≤ ∑ i ∈ J, w i :=
        Finset.single_le_sum (fun i hi ↦ hw i hi) hj₀
      exact lt_of_le_of_ne (hle.trans_eq hsum) h1
    have hrem_pos : 0 < 1 - w j₀ := sub_pos.mpr hwlt
    let J' := J.erase j₀
    have hJ'_sum : ∑ j ∈ J', w j = 1 - w j₀ := by
      have hsplit := Finset.add_sum_erase J w hj₀
      linarith
    let q : E := (1 - w j₀)⁻¹ • ∑ j ∈ J', w j • p j
    have hqC : q ∈ C := by
      have hqeq : q = ∑ j ∈ J', (w j / (1 - w j₀)) • p j := by
        simp only [q, Finset.smul_sum, smul_smul, div_eq_inv_mul]
      rw [hqeq]
      refine hCconv.sum_mem (fun j hj ↦ div_nonneg (hw j (Finset.mem_of_mem_erase hj)) hrem_pos.le)
        ?_ (fun j hj ↦ hp j (Finset.mem_of_mem_erase hj))
      rw [← Finset.sum_div, hJ'_sum, div_self hrem_pos.ne']
    have hseg : x₀ ∈ openSegment ℝ (p j₀) q := by
      refine ⟨w j₀, 1 - w j₀, hwj₀, hrem_pos, by ring, ?_⟩
      have hsplit := Finset.add_sum_erase J (fun j ↦ w j • p j) hj₀
      rw [heq] at hsplit
      have hqsmul : (1 - w j₀) • q = ∑ j ∈ J', w j • p j := by
        simp only [q, smul_inv_smul₀ hrem_pos.ne']
      rw [hqsmul]
      exact hsplit
    exact hx₀.2 (hp j₀ hj₀) hqC hseg

/-- Case 1 of the Victor Klee / Hüsseinov theorem: when the total unbounded weight contribution
`M k = ∑ j ∈ Ju, w k j * ‖s k j‖` has a bounded subsequence, `x₀ = p + rVec` with `p ∈ C` a convex
combination of bounded limit points in `S` and `rVec ∈ Set.recessionCone ℝ C`, forcing `x₀ ∈ S`. -/
private lemma extremePoints_closure_convexHull_case_bdd {S : Set E} {m : ℕ}
    {x₀ : E} (hx₀ : x₀ ∈ (closure (convexHull ℝ S)).extremePoints ℝ)
    {w : ℕ → Fin m → ℝ} {s : ℕ → Fin m → E} {w_lim : Fin m → ℝ}
    {Jb Ju : Finset (Fin m)} (hJ_disj : Disjoint Jb Ju) (hJ_union : Jb ∪ Ju = Finset.univ)
    (hw_nonneg : ∀ k j, 0 ≤ w k j) (hw_tendsto : ∀ j, Tendsto (fun k ↦ w k j) atTop (𝓝 (w_lim j)))
    (hw_lim_nonneg : ∀ j, 0 ≤ w_lim j) (hw_lim_sum : ∑ j : Fin m, w_lim j = 1)
    (hcomb_lim : Tendsto (fun k ↦ ∑ j : Fin m, w k j • s k j) atTop (𝓝 x₀))
    {s_lim d : Fin m → E}
    (hs_lim_mem : ∀ j ∈ Jb, s_lim j ∈ S)
    (hJb_tendsto : Tendsto (fun k ↦ ∑ j ∈ Jb, w k j • s k j) atTop
      (𝓝 (∑ j ∈ Jb, w_lim j • s_lim j)))
    (hd_rec : ∀ j ∈ Ju, d j ∈ Set.recessionCone ℝ (closure (convexHull ℝ S)))
    (hd_tendsto : ∀ j ∈ Ju, Tendsto (fun k ↦ (‖s k j‖)⁻¹ • s k j) atTop (𝓝 (d j)))
    (hnorm_top : ∀ j ∈ Ju, Tendsto (fun k ↦ ‖s k j‖) atTop atTop)
    {B : ℝ} (hMfreq : ∃ᶠ k in atTop, ∑ j ∈ Ju, w k j * ‖s k j‖ ≤ B) :
    x₀ ∈ S := by
  classical
  let C : Set E := closure (convexHull ℝ S)
  have hCconv : Convex ℝ C := (convex_convexHull ℝ S).closure
  have hSsubC : S ⊆ C := (subset_convexHull ℝ S).trans subset_closure
  have hB_nonneg : 0 ≤ B := by
    obtain ⟨k, hkB⟩ := hMfreq.exists
    exact (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hw_nonneg k j) (norm_nonneg _)).trans hkB
  obtain ⟨ψ, hψ, hMleB⟩ := extraction_of_frequently_atTop hMfreq
  have hbox_compact : IsCompact (Set.univ.pi fun _ : Fin m ↦ Set.Icc (0 : ℝ) B) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  let coeff : ℕ → Fin m → ℝ := fun k j ↦
    if j ∈ Ju then w (ψ k) j * ‖s (ψ k) j‖ else 0
  have hcoeff_mem : ∀ k, coeff k ∈ Set.univ.pi fun _ : Fin m ↦ Set.Icc (0 : ℝ) B := by
    intro k j _
    by_cases hj : j ∈ Ju
    · simp only [coeff, hj, ite_true]
      refine ⟨mul_nonneg (hw_nonneg (ψ k) j) (norm_nonneg (s (ψ k) j)), ?_⟩
      have hle : w (ψ k) j * ‖s (ψ k) j‖ ≤ ∑ i ∈ Ju, w (ψ k) i * ‖s (ψ k) i‖ :=
        Finset.single_le_sum (f := fun i ↦ w (ψ k) i * ‖s (ψ k) i‖)
          (fun i _ ↦ mul_nonneg (hw_nonneg (ψ k) i) (norm_nonneg (s (ψ k) i))) hj
      exact hle.trans (hMleB k)
    · simp only [coeff, hj, ite_false]
      exact ⟨le_refl 0, hB_nonneg⟩
  obtain ⟨r, hr_mem, τ, hτ, hr_tendsto⟩ := hbox_compact.tendsto_subseq hcoeff_mem
  let ρ : ℕ → ℕ := ψ ∘ τ
  have hρ : StrictMono ρ := hψ.comp hτ
  have hr_nonneg : ∀ j ∈ Ju, 0 ≤ r j := fun j _ ↦ (hr_mem j (Set.mem_univ j)).1
  have hr_lim : ∀ j ∈ Ju, Tendsto (fun k ↦ w (ρ k) j * ‖s (ρ k) j‖) atTop (𝓝 (r j)) := by
    intro j hj
    have h := (tendsto_pi_nhds.mp hr_tendsto) j
    simpa only [Function.comp_apply, coeff, hj, ite_true, ρ] using h
  have hw_lim_Ju_zero : ∀ j ∈ Ju, w_lim j = 0 := by
    intro j hj
    have hdiv : Tendsto (fun k ↦ (w (ρ k) j * ‖s (ρ k) j‖) * (‖s (ρ k) j‖)⁻¹) atTop (𝓝 0) := by
      have hinv : Tendsto (fun k ↦ (‖s (ρ k) j‖)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp ((hnorm_top j hj).comp hρ.tendsto_atTop)
      simpa only [mul_zero] using (hr_lim j hj).mul hinv
    have hev : (fun k ↦ (w (ρ k) j * ‖s (ρ k) j‖) * (‖s (ρ k) j‖)⁻¹) =ᶠ[atTop]
        (fun k ↦ w (ρ k) j) := by
      filter_upwards [((hnorm_top j hj).comp hρ.tendsto_atTop).eventually_gt_atTop 0] with k hk
      have hpos : 0 < ‖s (ρ k) j‖ := hk
      rw [mul_inv_cancel_right₀ hpos.ne']
    exact tendsto_nhds_unique ((hw_tendsto j).comp hρ.tendsto_atTop) (hdiv.congr' hev)
  have hJb_wsum : ∑ j ∈ Jb, w_lim j = 1 := by
    have hsplit : ∑ j : Fin m, w_lim j = ∑ j ∈ Jb, w_lim j + ∑ j ∈ Ju, w_lim j := by
      rw [← Finset.sum_union hJ_disj, hJ_union]
    have hJu_zero : ∑ j ∈ Ju, w_lim j = 0 := Finset.sum_eq_zero hw_lim_Ju_zero
    linarith [hw_lim_sum]
  have hJu_tendsto : Tendsto (fun k ↦ ∑ j ∈ Ju, w (ρ k) j • s (ρ k) j) atTop
      (𝓝 (∑ j ∈ Ju, r j • d j)) := by
    refine tendsto_finsetSum _ fun j hj ↦ ?_
    have hprod : Tendsto (fun k ↦ (w (ρ k) j * ‖s (ρ k) j‖) • ((‖s (ρ k) j‖)⁻¹ • s (ρ k) j))
        atTop (𝓝 (r j • d j)) :=
      (hr_lim j hj).smul ((hd_tendsto j hj).comp hρ.tendsto_atTop)
    have hev : (fun k ↦ (w (ρ k) j * ‖s (ρ k) j‖) • ((‖s (ρ k) j‖)⁻¹ • s (ρ k) j)) =ᶠ[atTop]
        (fun k ↦ w (ρ k) j • s (ρ k) j) := by
      filter_upwards [((hnorm_top j hj).comp hρ.tendsto_atTop).eventually_gt_atTop 0] with k hk
      have hpos : 0 < ‖s (ρ k) j‖ := hk
      rw [mul_smul, smul_inv_smul₀ hpos.ne']
    exact hprod.congr' hev
  let p : E := ∑ j ∈ Jb, w_lim j • s_lim j
  let rVec : E := ∑ j ∈ Ju, r j • d j
  have hx₀_eq : x₀ = p + rVec := by
    have hsum_split : ∀ k, ∑ j : Fin m, w (ρ k) j • s (ρ k) j =
        (∑ j ∈ Jb, w (ρ k) j • s (ρ k) j) + ∑ j ∈ Ju, w (ρ k) j • s (ρ k) j := fun k ↦ by
      rw [← Finset.sum_union hJ_disj, hJ_union]
    have hJb_sub : Tendsto (fun k ↦ ∑ j ∈ Jb, w (ρ k) j • s (ρ k) j) atTop (𝓝 p) :=
      hJb_tendsto.comp hρ.tendsto_atTop
    have hlim_rhs : Tendsto (fun k ↦ ∑ j : Fin m, w (ρ k) j • s (ρ k) j) atTop
        (𝓝 (p + rVec)) := by
      simpa only [hsum_split] using hJb_sub.add hJu_tendsto
    exact tendsto_nhds_unique (hcomb_lim.comp hρ.tendsto_atTop) hlim_rhs
  have hpC : p ∈ C :=
    hCconv.sum_mem (fun j _ ↦ hw_lim_nonneg j) hJb_wsum (fun j hj ↦ hSsubC (hs_lim_mem j hj))
  have hrVec_rec : rVec ∈ Set.recessionCone ℝ C :=
    sum_mem fun j hj ↦ (Set.recessionCone ℝ C).smul_mem (hr_nonneg j hj) (hd_rec j hj)
  have hp2rC : p + (2 : ℝ) • rVec ∈ C :=
    (Set.mem_recessionCone.mp hrVec_rec) p hpC 2 (by norm_num)
  have hx₀_seg : x₀ ∈ openSegment ℝ p (p + (2 : ℝ) • rVec) := by
    refine ⟨(1 / 2 : ℝ), (1 / 2 : ℝ), by norm_num, by norm_num, by norm_num, ?_⟩
    rw [hx₀_eq]
    module
  have hp_eq_x₀ : p = x₀ := hx₀.2 hpC hp2rC hx₀_seg
  have hex_pos : ∃ j₀ ∈ Jb, 0 < w_lim j₀ := by
    by_contra hno
    push Not at hno
    have hzero : ∑ j ∈ Jb, w_lim j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ le_antisymm (hno j hj) (hw_lim_nonneg j)
    linarith
  obtain ⟨j₀, hj₀, hwj₀⟩ := hex_pos
  have hsj₀_eq : s_lim j₀ = x₀ :=
    eq_of_mem_extremePoints_of_convex_comb hCconv hx₀ (fun j _ ↦ hw_lim_nonneg j) hJb_wsum
      (fun j hj ↦ hSsubC (hs_lim_mem j hj)) hp_eq_x₀ hj₀ hwj₀
  exact hsj₀_eq ▸ hs_lim_mem j₀ hj₀

/-- Case 2 of the Victor Klee / Hüsseinov theorem: when `M k = ∑ j ∈ Ju, w k j * ‖s k j‖ → ∞`,
normalizing by `M k` produces a nontrivial convex combination of unit recession directions
summing to `0`, contradicting extremality of `x₀`. -/
private lemma extremePoints_closure_convexHull_case_unbdd {S : Set E} {m : ℕ}
    {x₀ : E} (hx₀ : x₀ ∈ (closure (convexHull ℝ S)).extremePoints ℝ)
    {w : ℕ → Fin m → ℝ} {s : ℕ → Fin m → E} {w_lim : Fin m → ℝ}
    {Jb Ju : Finset (Fin m)} (hJ_disj : Disjoint Jb Ju) (hJ_union : Jb ∪ Ju = Finset.univ)
    (hw_nonneg : ∀ k j, 0 ≤ w k j)
    (hcomb_lim : Tendsto (fun k ↦ ∑ j : Fin m, w k j • s k j) atTop (𝓝 x₀))
    {s_lim d : Fin m → E}
    (hJb_tendsto : Tendsto (fun k ↦ ∑ j ∈ Jb, w k j • s k j) atTop
      (𝓝 (∑ j ∈ Jb, w_lim j • s_lim j)))
    (hd_norm : ∀ j ∈ Ju, ‖d j‖ = 1)
    (hd_rec : ∀ j ∈ Ju, d j ∈ Set.recessionCone ℝ (closure (convexHull ℝ S)))
    (hd_tendsto : ∀ j ∈ Ju, Tendsto (fun k ↦ (‖s k j‖)⁻¹ • s k j) atTop (𝓝 (d j)))
    (hnorm_top : ∀ j ∈ Ju, Tendsto (fun k ↦ ‖s k j‖) atTop atTop)
    (hM_top : Tendsto (fun k ↦ ∑ j ∈ Ju, w k j * ‖s k j‖) atTop atTop) :
    False := by
  classical
  let C : Set E := closure (convexHull ℝ S)
  let M : ℕ → ℝ := fun k ↦ ∑ j ∈ Ju, w k j * ‖s k j‖
  have hx₀C : x₀ ∈ C := hx₀.1
  have hIcc_compact : IsCompact (Set.univ.pi fun _ : Fin m ↦ Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  obtain ⟨N, hN⟩ := (tendsto_atTop.mp hM_top 1).exists_forall_of_atTop
  let ψ : ℕ → ℕ := fun k ↦ k + N
  have hψ : StrictMono ψ := fun a b hab ↦ Nat.add_lt_add_right hab N
  have hM_pos : ∀ k, 0 < M (ψ k) := fun k ↦
    lt_of_lt_of_le zero_lt_one (hN (ψ k) (Nat.le_add_left N k))
  let μ : ℕ → Fin m → ℝ := fun k j ↦
    if j ∈ Ju then (w (ψ k) j * ‖s (ψ k) j‖) / M (ψ k) else 0
  have hμ_in_pi : ∀ k, μ k ∈ Set.univ.pi fun _ : Fin m ↦ Set.Icc (0 : ℝ) 1 := by
    intro k j _
    by_cases hj : j ∈ Ju
    · simp only [μ, hj, ite_true]
      refine ⟨div_nonneg (mul_nonneg (hw_nonneg (ψ k) j) (norm_nonneg (s (ψ k) j)))
        (hM_pos k).le, ?_⟩
      rw [div_le_one (hM_pos k)]
      exact Finset.single_le_sum (f := fun i ↦ w (ψ k) i * ‖s (ψ k) i‖)
        (fun i _ ↦ mul_nonneg (hw_nonneg (ψ k) i) (norm_nonneg (s (ψ k) i))) hj
    · simp only [μ, hj, ite_false]
      exact ⟨le_refl 0, zero_le_one⟩
  obtain ⟨μ_lim, hμ_lim_mem, τ, hτ, hμ_tendsto⟩ := hIcc_compact.tendsto_subseq hμ_in_pi
  let ρ : ℕ → ℕ := ψ ∘ τ
  have hρ : StrictMono ρ := hψ.comp hτ
  have hμ_lim_nonneg : ∀ j ∈ Ju, 0 ≤ μ_lim j := fun j _ ↦ (hμ_lim_mem j (Set.mem_univ j)).1
  have hμ_lim_tendsto : ∀ j ∈ Ju,
      Tendsto (fun k ↦ (w (ρ k) j * ‖s (ρ k) j‖) / M (ρ k)) atTop (𝓝 (μ_lim j)) := by
    intro j hj
    have h := (tendsto_pi_nhds.mp hμ_tendsto) j
    simpa only [Function.comp_apply, μ, hj, ite_true, ρ] using h
  have hμ_sum : ∑ j ∈ Ju, μ_lim j = 1 := by
    have hsum_k : ∀ k, ∑ j ∈ Ju, (w (ρ k) j * ‖s (ρ k) j‖) / M (ρ k) = 1 := fun k ↦ by
      rw [← Finset.sum_div]
      exact div_self (hM_pos (τ k)).ne'
    have hlim := tendsto_finsetSum Ju fun j hj ↦ hμ_lim_tendsto j hj
    exact tendsto_nhds_unique hlim (by simpa only [hsum_k] using tendsto_const_nhds)
  have hM_inv : Tendsto (fun k ↦ (M (ρ k))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (hM_top.comp hρ.tendsto_atTop)
  have hcomb_sub : Tendsto (fun k ↦ ∑ j : Fin m, w (ρ k) j • s (ρ k) j) atTop (𝓝 x₀) :=
    hcomb_lim.comp hρ.tendsto_atTop
  have hJb_sub : Tendsto (fun k ↦ ∑ j ∈ Jb, w (ρ k) j • s (ρ k) j) atTop
      (𝓝 (∑ j ∈ Jb, w_lim j • s_lim j)) :=
    hJb_tendsto.comp hρ.tendsto_atTop
  have htotal_zero : Tendsto (fun k ↦ (M (ρ k))⁻¹ • ∑ j : Fin m, w (ρ k) j • s (ρ k) j)
      atTop (𝓝 0) := by
    simpa only [zero_smul] using hM_inv.smul hcomb_sub
  have hJb_zero : Tendsto (fun k ↦ (M (ρ k))⁻¹ • ∑ j ∈ Jb, w (ρ k) j • s (ρ k) j)
      atTop (𝓝 0) := by
    simpa only [zero_smul] using hM_inv.smul hJb_sub
  have hJu_lim : Tendsto (fun k ↦ (M (ρ k))⁻¹ • ∑ j ∈ Ju, w (ρ k) j • s (ρ k) j)
      atTop (𝓝 (∑ j ∈ Ju, μ_lim j • d j)) := by
    have hterm : Tendsto
        (fun k ↦ ∑ j ∈ Ju, ((w (ρ k) j * ‖s (ρ k) j‖) / M (ρ k)) •
          ((‖s (ρ k) j‖)⁻¹ • s (ρ k) j))
        atTop (𝓝 (∑ j ∈ Ju, μ_lim j • d j)) :=
      tendsto_finsetSum _ fun j hj ↦
        (hμ_lim_tendsto j hj).smul ((hd_tendsto j hj).comp hρ.tendsto_atTop)
    have hev : (fun k ↦ ∑ j ∈ Ju, ((w (ρ k) j * ‖s (ρ k) j‖) / M (ρ k)) •
          ((‖s (ρ k) j‖)⁻¹ • s (ρ k) j)) =ᶠ[atTop]
        (fun k ↦ (M (ρ k))⁻¹ • ∑ j ∈ Ju, w (ρ k) j • s (ρ k) j) := by
      have hpos_all : ∀ᶠ k in atTop, ∀ j ∈ Ju, 0 < ‖s (ρ k) j‖ :=
        (Filter.eventually_all_finset Ju).mpr fun j hj ↦
          ((hnorm_top j hj).comp hρ.tendsto_atTop).eventually_gt_atTop 0
      filter_upwards [hpos_all] with k hk
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hnj : ‖s (ρ k) j‖ ≠ 0 := (hk j hj).ne'
      rw [div_eq_inv_mul, mul_smul, mul_smul, smul_inv_smul₀ hnj]
    exact hterm.congr' hev
  have hsum_d_zero : ∑ j ∈ Ju, μ_lim j • d j = 0 := by
    have hsub : Tendsto (fun k ↦
        ((M (ρ k))⁻¹ • ∑ j : Fin m, w (ρ k) j • s (ρ k) j) -
          ((M (ρ k))⁻¹ • ∑ j ∈ Jb, w (ρ k) j • s (ρ k) j)) atTop (𝓝 0) := by
      simpa only [sub_self] using htotal_zero.sub hJb_zero
    have heq_sub : ∀ k,
        ((M (ρ k))⁻¹ • ∑ j : Fin m, w (ρ k) j • s (ρ k) j) -
          ((M (ρ k))⁻¹ • ∑ j ∈ Jb, w (ρ k) j • s (ρ k) j) =
        (M (ρ k))⁻¹ • ∑ j ∈ Ju, w (ρ k) j • s (ρ k) j := fun k ↦ by
      have hsplit : ∑ j : Fin m, w (ρ k) j • s (ρ k) j =
          (∑ j ∈ Jb, w (ρ k) j • s (ρ k) j) + ∑ j ∈ Ju, w (ρ k) j • s (ρ k) j := by
        rw [← Finset.sum_union hJ_disj, hJ_union]
      rw [hsplit, smul_add, add_sub_cancel_left]
    exact tendsto_nhds_unique hJu_lim (by simpa only [heq_sub] using hsub)
  have hex_pos : ∃ j₀ ∈ Ju, 0 < μ_lim j₀ := by
    by_contra hno
    push Not at hno
    have hzero : ∑ j ∈ Ju, μ_lim j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ le_antisymm (hno j hj) (hμ_lim_nonneg j hj)
    linarith
  obtain ⟨j₀, hj₀, hμj₀⟩ := hex_pos
  have hneg_eq : -(d j₀) = (μ_lim j₀)⁻¹ • ∑ j ∈ Ju.erase j₀, μ_lim j • d j := by
    have hsplit := Finset.add_sum_erase Ju (fun j ↦ μ_lim j • d j) hj₀
    rw [hsum_d_zero] at hsplit
    have h1 : μ_lim j₀ • d j₀ = -(∑ j ∈ Ju.erase j₀, μ_lim j • d j) :=
      eq_neg_of_add_eq_zero_left hsplit
    have h2 : d j₀ = (μ_lim j₀)⁻¹ • (-(∑ j ∈ Ju.erase j₀, μ_lim j • d j)) := by
      rw [← h1, inv_smul_smul₀ hμj₀.ne']
    rw [h2, smul_neg, neg_neg]
  have hneg_rec : -(d j₀) ∈ Set.recessionCone ℝ C := by
    rw [hneg_eq]
    refine (Set.recessionCone ℝ C).smul_mem (inv_pos.mpr hμj₀).le ?_
    refine sum_mem fun j hj ↦ ?_
    exact (Set.recessionCone ℝ C).smul_mem
      (hμ_lim_nonneg j (Finset.mem_of_mem_erase hj))
      (hd_rec j (Finset.mem_of_mem_erase hj))
  have hplusC : x₀ + d j₀ ∈ C := by
    simpa only [one_smul] using (Set.mem_recessionCone.mp (hd_rec j₀ hj₀)) x₀ hx₀C 1 zero_le_one
  have hminusC : x₀ + -(d j₀) ∈ C := by
    simpa only [one_smul] using (Set.mem_recessionCone.mp hneg_rec) x₀ hx₀C 1 zero_le_one
  have hx₀_seg : x₀ ∈ openSegment ℝ (x₀ + d j₀) (x₀ + -(d j₀)) := by
    refine ⟨(1 / 2 : ℝ), (1 / 2 : ℝ), by norm_num, by norm_num, by norm_num, ?_⟩
    module
  have heq_plus : x₀ + d j₀ = x₀ := hx₀.2 hplusC hminusC hx₀_seg
  have hd_zero : d j₀ = 0 := by
    have h := congrArg (fun z ↦ z - x₀) heq_plus
    simpa only [add_sub_cancel_left, sub_self] using h
  have h1 : (1 : ℝ) = 0 := by
    rw [← hd_norm j₀ hj₀, hd_zero, norm_zero]
  exact one_ne_zero h1

end VictorKleeHelpers

section VictorKleeExtreme

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Carathéodory representation of a point in `convexHull ℝ S` with fixed cardinality
`Module.finrank ℝ E + 1`. -/
private lemma exists_fin_convex_comb_of_mem_convexHull {S : Set E} {y : E}
    (hy : y ∈ convexHull ℝ S) :
    ∃ (w : Fin (Module.finrank ℝ E + 1) → ℝ) (s : Fin (Module.finrank ℝ E + 1) → E),
      (∀ j, 0 ≤ w j) ∧ (∑ j, w j = 1) ∧ (∀ j, s j ∈ S) ∧ ∑ j, w j • s j = y := by
  classical
  obtain ⟨ι, hFin, z, c, hrange, hind, hcpos, hcsum, hzsum⟩ :=
    eq_pos_convex_span_of_mem_convexHull hy
  have hS_ne : S.Nonempty := (convexHull_nonempty_iff (𝕜 := ℝ)).mp ⟨y, hy⟩
  obtain ⟨s₀, hs₀⟩ := hS_ne
  let m := Module.finrank ℝ E + 1
  have hcard : Fintype.card ι ≤ m :=
    hind.card_le_finrank_succ.trans
      (Nat.add_le_add_right (Submodule.finrank_le (vectorSpan ℝ (Set.range z))) 1)
  let e : ι ↪ Fin m :=
    (Fintype.equivFin ι).toEmbedding.trans (Fin.castLEOrderEmb hcard).toEmbedding
  let w : Fin m → ℝ := fun j ↦
    if h : j ∈ Set.range e then c (Classical.choose h) else 0
  let s : Fin m → E := fun j ↦
    if h : j ∈ Set.range e then z (Classical.choose h) else s₀
  have hw_e : ∀ i : ι, w (e i) = c i := by
    intro i
    have hmem : e i ∈ Set.range e := ⟨i, rfl⟩
    simp only [w, hmem, dite_true]
    exact congrArg c (e.injective (Classical.choose_spec hmem))
  have hs_e : ∀ i : ι, s (e i) = z i := by
    intro i
    have hmem : e i ∈ Set.range e := ⟨i, rfl⟩
    simp only [s, hmem, dite_true]
    exact congrArg z (e.injective (Classical.choose_spec hmem))
  have hw_zero : ∀ j : Fin m, j ∉ Finset.univ.map e → w j = 0 := by
    intro j hj
    have hnot : j ∉ Set.range e := by
      rintro ⟨i, rfl⟩
      exact hj (Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩)
    simp only [w, hnot, dite_false]
  refine ⟨w, s, ?_, ?_, ?_, ?_⟩
  · intro j
    by_cases h : j ∈ Set.range e
    · simp only [w, h, dite_true]
      exact (hcpos _).le
    · simp only [w, h, dite_false, le_refl]
  · rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e))
      (fun j _ hj ↦ hw_zero j hj), Finset.sum_map]
    simp only [hw_e]
    exact hcsum
  · intro j
    by_cases h : j ∈ Set.range e
    · simp only [s, h, dite_true]
      exact hrange ⟨_, rfl⟩
    · simp only [s, h, dite_false]
      exact hs₀
  · rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e))
      (fun j _ hj ↦ by simp only [hw_zero j hj, zero_smul]), Finset.sum_map]
    simp only [hw_e, hs_e]
    exact hzsum

/-- Every sequence in a finite-dimensional real normed space has a strictly monotone subsequence
that either converges to a limit or has norm tending to `+∞` with normalized directions converging
to a unit vector. -/
private lemma exists_subseq_convergent_or_unbounded_dir (u : ℕ → E) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ((∃ a : E, Tendsto (u ∘ φ) atTop (𝓝 a)) ∨
        (Tendsto (fun k ↦ ‖u (φ k)‖) atTop atTop ∧
          ∃ d : E, ‖d‖ = 1 ∧
            Tendsto (fun k ↦ (‖u (φ k)‖)⁻¹ • u (φ k)) atTop (𝓝 d))) := by
  by_cases hbdd : ∃ R : ℝ, ∃ᶠ k in atTop, ‖u k‖ ≤ R
  · obtain ⟨R, hfreq⟩ := hbdd
    have hfreq' : ∃ᶠ k in atTop, u k ∈ Metric.closedBall (0 : E) R :=
      hfreq.mono fun k hk ↦ by simpa only [Metric.mem_closedBall, dist_zero_right] using hk
    obtain ⟨a, _, φ, hφ, hlim⟩ :=
      tendsto_subseq_of_frequently_bounded (Metric.isBounded_closedBall (x := (0 : E)) (r := R))
        hfreq'
    exact ⟨φ, hφ, Or.inl ⟨a, hlim⟩⟩
  · push Not at hbdd
    have hnorm_top : Tendsto (fun k ↦ ‖u k‖) atTop atTop := by
      rw [tendsto_atTop]
      intro b
      filter_upwards [hbdd b] with k hk using hk.le
    obtain ⟨N, hN⟩ := (tendsto_atTop.mp hnorm_top 1).exists_forall_of_atTop
    let ψ : ℕ → ℕ := fun k ↦ k + N
    have hψ : StrictMono ψ := fun a b hab ↦ Nat.add_lt_add_right hab N
    let v : ℕ → E := fun k ↦ (‖u (ψ k)‖)⁻¹ • u (ψ k)
    have hv_sphere : ∀ k, v k ∈ Metric.sphere (0 : E) 1 := by
      intro k
      have hpos : 0 < ‖u (ψ k)‖ := lt_of_lt_of_le zero_lt_one (hN (ψ k) (Nat.le_add_left N k))
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']
    obtain ⟨d, hd_mem, τ, hτ, hvlim⟩ := (isCompact_sphere (0 : E) 1).tendsto_subseq hv_sphere
    refine ⟨ψ ∘ τ, hψ.comp hτ, Or.inr ⟨hnorm_top.comp (hψ.comp hτ).tendsto_atTop, d, ?_, hvlim⟩⟩
    exact mem_sphere_zero_iff_norm.mp hd_mem

/-- Iterated extraction over `Fin m`: given `m` sequences in `E`, there is a single strictly
monotone subsequence along which each coordinate sequence either converges or has norm tending to
`+∞` with normalized direction converging to a unit vector. -/
private lemma exists_common_subseq_dichotomy :
    ∀ {m : ℕ} (s : ℕ → Fin m → E),
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ∀ j : Fin m,
          (∃ a : E, Tendsto (fun k ↦ s (φ k) j) atTop (𝓝 a)) ∨
          (Tendsto (fun k ↦ ‖s (φ k) j‖) atTop atTop ∧
            ∃ d : E, ‖d‖ = 1 ∧
              Tendsto (fun k ↦ (‖s (φ k) j‖)⁻¹ • s (φ k) j) atTop (𝓝 d))
  | 0, _ => ⟨id, strictMono_id, fun j ↦ Fin.elim0 j⟩
  | m + 1, s => by
    obtain ⟨φ₁, hφ₁, hih⟩ := exists_common_subseq_dichotomy (fun k (j : Fin m) ↦ s k j.castSucc)
    obtain ⟨φ₂, hφ₂, hlast⟩ :=
      exists_subseq_convergent_or_unbounded_dir (fun k ↦ s (φ₁ k) (Fin.last m))
    refine ⟨φ₁ ∘ φ₂, hφ₁.comp hφ₂, fun j ↦ ?_⟩
    refine Fin.lastCases ?_ ?_ j
    · exact hlast
    · intro i
      rcases hih i with ⟨a, ha⟩ | ⟨htop, d, hd, hdir⟩
      · exact Or.inl ⟨a, ha.comp hφ₂.tendsto_atTop⟩
      · exact Or.inr ⟨htop.comp hφ₂.tendsto_atTop, d, hd, hdir.comp hφ₂.tendsto_atTop⟩

/-- **Victor Klee / Hüsseinov Extreme-Point Theorem**: for any closed subset `S` (possibly
unbounded or empty) of a finite-dimensional real normed space `E`, every extreme point of
`closure (convexHull ℝ S)` belongs to `S`. -/
theorem extremePoints_closure_convexHull_subset_of_isClosed {S : Set E} (hS : IsClosed S) :
    (closure (convexHull ℝ S)).extremePoints ℝ ⊆ S := by
  classical
  intro x₀ hx₀
  let C : Set E := closure (convexHull ℝ S)
  have hCconv : Convex ℝ C := (convex_convexHull ℝ S).closure
  have hCclosed : IsClosed C := isClosed_closure
  have hSsubC : S ⊆ C := (subset_convexHull ℝ S).trans subset_closure
  obtain ⟨y, hy_mem, hy_lim⟩ := mem_closure_iff_seq_limit.mp hx₀.1
  let m : ℕ := Module.finrank ℝ E + 1
  choose w₀ s₀ hw₀_nonneg hw₀_sum hs₀_mem hy_eq using
    fun k ↦ exists_fin_convex_comb_of_mem_convexHull (hy_mem k)
  have hIcc_compact : IsCompact (Set.univ.pi fun _ : Fin m ↦ Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hw_in_pi : ∀ k, w₀ k ∈ Set.univ.pi fun _ : Fin m ↦ Set.Icc (0 : ℝ) 1 := by
    intro k j _
    refine ⟨hw₀_nonneg k j, ?_⟩
    exact (Finset.single_le_sum (fun i _ ↦ hw₀_nonneg k i) (Finset.mem_univ j)).trans_eq (hw₀_sum k)
  obtain ⟨w_lim, hw_lim_mem, φ₁, hφ₁, hw_lim_tendsto⟩ := hIcc_compact.tendsto_subseq hw_in_pi
  obtain ⟨φ₂, hφ₂, hdich⟩ := exists_common_subseq_dichotomy (fun k j ↦ s₀ (φ₁ k) j)
  let φ : ℕ → ℕ := φ₁ ∘ φ₂
  have hφ : StrictMono φ := hφ₁.comp hφ₂
  let w : ℕ → Fin m → ℝ := fun k ↦ w₀ (φ k)
  let s : ℕ → Fin m → E := fun k ↦ s₀ (φ k)
  have hw_nonneg : ∀ k j, 0 ≤ w k j := fun k j ↦ hw₀_nonneg (φ k) j
  have hw_sum : ∀ k, ∑ j, w k j = 1 := fun k ↦ hw₀_sum (φ k)
  have hs_mem : ∀ k j, s k j ∈ S := fun k j ↦ hs₀_mem (φ k) j
  have hcomb_lim : Tendsto (fun k ↦ ∑ j : Fin m, w k j • s k j) atTop (𝓝 x₀) := by
    have hcomp : Tendsto (fun k ↦ y (φ k)) atTop (𝓝 x₀) := hy_lim.comp hφ.tendsto_atTop
    have heq : (fun k ↦ ∑ j : Fin m, w k j • s k j) = fun k ↦ y (φ k) := by
      ext k
      exact hy_eq (φ k)
    rwa [heq]
  have hw_tendsto : ∀ j : Fin m, Tendsto (fun k ↦ w k j) atTop (𝓝 (w_lim j)) := fun j ↦
    (tendsto_pi_nhds.mp (hw_lim_tendsto.comp hφ₂.tendsto_atTop)) j
  have hw_lim_nonneg : ∀ j : Fin m, 0 ≤ w_lim j := fun j ↦ (hw_lim_mem j (Set.mem_univ j)).1
  have hw_lim_sum : ∑ j : Fin m, w_lim j = 1 := by
    have hlim_sum : Tendsto (fun k ↦ ∑ j : Fin m, w k j) atTop (𝓝 (∑ j : Fin m, w_lim j)) :=
      tendsto_finsetSum _ fun j _ ↦ hw_tendsto j
    exact tendsto_nhds_unique hlim_sum (by simpa only [hw_sum] using tendsto_const_nhds)
  let P_bdd : Fin m → Prop := fun j ↦ ∃ a : E, Tendsto (fun k ↦ s k j) atTop (𝓝 a)
  let Jb : Finset (Fin m) := Finset.univ.filter P_bdd
  let Ju : Finset (Fin m) := Finset.univ.filter (fun j ↦ ¬ P_bdd j)
  have hJ_disj : Disjoint Jb Ju := Finset.disjoint_filter.mpr fun _ _ hb hu ↦ hu hb
  have hJ_union : Jb ∪ Ju = Finset.univ := by
    ext j
    simp only [Jb, Ju, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, em]
  have hb_ex : ∀ j ∈ Jb, ∃ a ∈ S, Tendsto (fun k ↦ s k j) atTop (𝓝 a) := by
    intro j hj
    obtain ⟨a, ha⟩ := (Finset.mem_filter.mp hj).2
    exact ⟨a, hS.mem_of_tendsto ha (Eventually.of_forall fun k ↦ hs_mem k j), ha⟩
  have hu_ex : ∀ j ∈ Ju, Tendsto (fun k ↦ ‖s k j‖) atTop atTop ∧
      ∃ d : E, ‖d‖ = 1 ∧ d ∈ Set.recessionCone ℝ C ∧
        Tendsto (fun k ↦ (‖s k j‖)⁻¹ • s k j) atTop (𝓝 d) := by
    intro j hj
    have hnot : ¬ P_bdd j := (Finset.mem_filter.mp hj).2
    rcases hdich j with hbdd | ⟨hnorm, d, hd_norm, hdir⟩
    · exact absurd hbdd hnot
    · exact ⟨hnorm, d, hd_norm,
        mem_recessionCone_of_unbounded_dir hCconv hCclosed (fun k ↦ hSsubC (hs_mem k j)) hnorm hdir,
        hdir⟩
  let s_lim : Fin m → E := fun j ↦ if h : j ∈ Jb then Classical.choose (hb_ex j h) else 0
  have hs_lim_mem : ∀ j ∈ Jb, s_lim j ∈ S := by
    intro j hj
    simp only [s_lim, hj, dite_true]
    exact (Classical.choose_spec (hb_ex j hj)).1
  have hs_lim_tendsto : ∀ j ∈ Jb, Tendsto (fun k ↦ s k j) atTop (𝓝 (s_lim j)) := by
    intro j hj
    simp only [s_lim, hj, dite_true]
    exact (Classical.choose_spec (hb_ex j hj)).2
  let d : Fin m → E := fun j ↦ if h : j ∈ Ju then Classical.choose (hu_ex j h).2 else 0
  have hd_norm : ∀ j ∈ Ju, ‖d j‖ = 1 := by
    intro j hj
    simp only [d, hj, dite_true]
    exact (Classical.choose_spec (hu_ex j hj).2).1
  have hd_rec : ∀ j ∈ Ju, d j ∈ Set.recessionCone ℝ C := by
    intro j hj
    simp only [d, hj, dite_true]
    exact (Classical.choose_spec (hu_ex j hj).2).2.1
  have hd_tendsto : ∀ j ∈ Ju, Tendsto (fun k ↦ (‖s k j‖)⁻¹ • s k j) atTop (𝓝 (d j)) := by
    intro j hj
    simp only [d, hj, dite_true]
    exact (Classical.choose_spec (hu_ex j hj).2).2.2
  have hnorm_top : ∀ j ∈ Ju, Tendsto (fun k ↦ ‖s k j‖) atTop atTop := fun j hj ↦ (hu_ex j hj).1
  have hJb_tendsto : Tendsto (fun k ↦ ∑ j ∈ Jb, w k j • s k j) atTop
      (𝓝 (∑ j ∈ Jb, w_lim j • s_lim j)) :=
    tendsto_finsetSum _ fun j hj ↦ (hw_tendsto j).smul (hs_lim_tendsto j hj)
  by_cases hMbdd : ∃ B : ℝ, ∃ᶠ k in atTop, ∑ j ∈ Ju, w k j * ‖s k j‖ ≤ B
  · obtain ⟨B, hMfreq⟩ := hMbdd
    exact extremePoints_closure_convexHull_case_bdd hx₀ hJ_disj hJ_union hw_nonneg hw_tendsto
      hw_lim_nonneg hw_lim_sum hcomb_lim hs_lim_mem hJb_tendsto hd_rec hd_tendsto hnorm_top hMfreq
  · push Not at hMbdd
    have hM_top : Tendsto (fun k ↦ ∑ j ∈ Ju, w k j * ‖s k j‖) atTop atTop := by
      rw [tendsto_atTop]
      intro B
      filter_upwards [hMbdd B] with k hk using hk.le
    exact absurd (extremePoints_closure_convexHull_case_unbdd hx₀ hJ_disj hJ_union hw_nonneg
      hcomb_lim hJb_tendsto hd_norm hd_rec hd_tendsto hnorm_top hM_top) False.elim

end VictorKleeExtreme

end Papers.arxiv_1911_12943
