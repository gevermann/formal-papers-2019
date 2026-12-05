module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Poonam Kesarwani, Pradyuman K. Shukla,
   Joydeep Dutta, and Kalyanmoy Deb, "Approximations for Pareto and Proper Pareto solutions and
   their KKT conditions", arXiv:1909.00714 (v1), https://arxiv.org/abs/1909.00714. Original paper
   copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_1909_00714.Foundations

import Mathlib.Analysis.Convex.Exposed
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Approximate KKT Conditions under Basic CQ and Convex Normal Cone Intersection

This module formalizes the first part of Section 3 ("Approximate KKT conditions") of Kesarwani,
Shukla, Dutta, and Deb, `arXiv:1909.00714v1`:

- **Modified $\varepsilon$-KKT points, exact KKT points, Slater CQ, and Basic CQ**:
  `IsModifiedEpsKKT`, `IsKKTPoint`, `SatisfiesSlaterCQ`, and `SatisfiesBCQ`, with tolerance
  monotonicity and collapse to exact KKT at $\varepsilon = 0$.
- **Convergence of modified $\varepsilon_k$-KKT sequences under Basic CQ**:
  `isKKTPoint_of_tendsto_isModifiedEpsKKT`, proving that any convergent sequence of modified
  $\varepsilon_k$-KKT points ($\varepsilon_k \to 0^+$) of a locally Lipschitz multiobjective
  problem converges to an exact KKT point whenever Basic CQ holds at the limit.
- **Convex normal cone intersection rule and non-convex counterexample**:
  `convexNormalCone_inter_eq_add` for convex sets satisfying
  $N_A(\bar{x}) \cap (-N_B(\bar{x})) = \{0\}$, together with the non-convex cubic-curve
  counterexample `not_convexNormalCone_inter_eq_add_nonconvex`.

## Main declarations

- `IsModifiedEpsKKT`, `IsKKTPoint`, `isKKTPoint_iff_isModifiedEpsKKT_zero`,
  `SatisfiesSlaterCQ`, `SatisfiesBCQ`.
- `isKKTPoint_of_tendsto_isModifiedEpsKKT`.
- `convexNormalCone_inter_eq_add`, `not_convexNormalCone_inter_eq_add_nonconvex`.

## Source correspondence

Anchored to Section 3 of `main.tex` (`arXiv:1909.00714v1`, lines 152–230):

- Definition 3.1 (modified $\varepsilon$-KKT point):
  `IsModifiedEpsKKT`, `IsModifiedEpsKKT.mono`, `IsKKTPoint`,
  `isKKTPoint_iff_isModifiedEpsKKT_zero`.
- Definition 3.2 (Slater constraint qualification):
  `SatisfiesSlaterCQ`, `satisfiesSlaterCQ_iff`.
- Definition 3.3 (lines 165–167, Basic Constraint Qualification):
  `SatisfiesBCQ`, `satisfiesBCQ_iff_not_mem_sum`.
- Theorem 3.4 (limit of modified $\varepsilon_k$-KKT points under BCQ):
  `isKKTPoint_of_tendsto_isModifiedEpsKKT`.
- Lemma 3.5 (normal cone of an intersection):
  `convexNormalCone_inter_eq_add`, `not_convexNormalCone_inter_eq_add_nonconvex`.

## Formalization notes

- **Convexity hypothesis in Lemma 3.5 (`arXiv:1909.00714v1`, lines 76 & 225–229)**:
  Section 2 (line 76) defines $N_A(x_0)$ as the convex normal cone
  $\{v \in \mathbb{R}^n : \langle v, x - x_0 \rangle \le 0, \forall x \in A\}$, while
  Lemma 3.5 omits the hypothesis that $A$ and $B$ are convex (matching its application in
  Theorem 3.6, line 292, to $X$ and $\overline{B_\delta(x_0)}$). For general non-convex subsets
  $A, B \subseteq \mathbb{R}^2$, such as $A = \{(t, t^3)\}$ and $B = \{(t, -t^3)\}$ at $(0, 0)$,
  $N_A(0) = N_B(0) = \{0\}$ whereas $N_{A \cap B}(0) = \mathbb{R}^2$
  (`not_convexNormalCone_inter_eq_add_nonconvex`). Under convexity of $A$ and $B$,
  `convexNormalCone_inter_eq_add` proves $N_{A \cap B}(\bar{x}) = N_A(\bar{x}) + N_B(\bar{x})$.
-/

@[expose] public section

namespace Papers.arxiv_1909_00714

open Multiobjective
open Filter Set Topology
open scoped InnerProductSpace Pointwise

/-! ### Modified $\varepsilon$-KKT points and constraint qualifications -/

section Definitions

/-- Modified $\varepsilon$-KKT point of the inequality-constrained multiobjective problem
$\min f(x)$ subject to $g_r(x) \le 0$: `x₀ ∈ ineqFeasibleSet g` and there exist `xEps`,
Clarke subgradients `u i ∈ ∂° f_i(xEps)`, `v r ∈ ∂° g_r(xEps)`, `lam ≥ 0` with unit Euclidean
norm `‖WithLp.toLp 2 lam‖ = 1`, and `mu ≥ 0` such that `‖x₀ - xEps‖ ≤ √ε`,
`‖∑ i, lam i • u i + ∑ r, mu r • v r‖ ≤ √ε`, and `∑ r, mu r * g r x₀ ≥ -ε`. -/
def IsModifiedEpsKKT {E ι κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype ι] [Fintype κ] (f : E → ι → ℝ) (g : κ → E → ℝ) (ε : ℝ) (x₀ : E) : Prop :=
  x₀ ∈ ineqFeasibleSet g ∧
    ∃ (xEps : E) (u : ι → E) (v : κ → E) (lam : ι → ℝ) (mu : κ → ℝ),
      ‖x₀ - xEps‖ ≤ Real.sqrt ε ∧
      (∀ i, u i ∈ VariationalAnalysis.clarkeGradSubdiff (fun x ↦ f x i) xEps) ∧
      (∀ r, v r ∈ VariationalAnalysis.clarkeGradSubdiff (g r) xEps) ∧
      (∀ i, 0 ≤ lam i) ∧ ‖WithLp.toLp 2 lam‖ = 1 ∧
      (∀ r, 0 ≤ mu r) ∧
      ‖∑ i, lam i • u i + ∑ r, mu r • v r‖ ≤ Real.sqrt ε ∧
      -ε ≤ ∑ r, mu r * g r x₀

theorem isModifiedEpsKKT_def {E ι κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype ι] [Fintype κ] (f : E → ι → ℝ) (g : κ → E → ℝ) (ε : ℝ) (x₀ : E) :
    IsModifiedEpsKKT f g ε x₀ =
      (x₀ ∈ ineqFeasibleSet g ∧
        ∃ (xEps : E) (u : ι → E) (v : κ → E) (lam : ι → ℝ) (mu : κ → ℝ),
          ‖x₀ - xEps‖ ≤ Real.sqrt ε ∧
          (∀ i, u i ∈ VariationalAnalysis.clarkeGradSubdiff (fun x ↦ f x i) xEps) ∧
          (∀ r, v r ∈ VariationalAnalysis.clarkeGradSubdiff (g r) xEps) ∧
          (∀ i, 0 ≤ lam i) ∧ ‖WithLp.toLp 2 lam‖ = 1 ∧
          (∀ r, 0 ≤ mu r) ∧
          ‖∑ i, lam i • u i + ∑ r, mu r • v r‖ ≤ Real.sqrt ε ∧
          -ε ≤ ∑ r, mu r * g r x₀) := rfl

@[simp, grind =]
theorem isModifiedEpsKKT_iff {E ι κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype ι] [Fintype κ] {f : E → ι → ℝ} {g : κ → E → ℝ} {ε : ℝ} {x₀ : E} :
    IsModifiedEpsKKT f g ε x₀ ↔
      x₀ ∈ ineqFeasibleSet g ∧
        ∃ (xEps : E) (u : ι → E) (v : κ → E) (lam : ι → ℝ) (mu : κ → ℝ),
          ‖x₀ - xEps‖ ≤ Real.sqrt ε ∧
          (∀ i, u i ∈ VariationalAnalysis.clarkeGradSubdiff (fun x ↦ f x i) xEps) ∧
          (∀ r, v r ∈ VariationalAnalysis.clarkeGradSubdiff (g r) xEps) ∧
          (∀ i, 0 ≤ lam i) ∧ ‖WithLp.toLp 2 lam‖ = 1 ∧
          (∀ r, 0 ≤ mu r) ∧
          ‖∑ i, lam i • u i + ∑ r, mu r • v r‖ ≤ Real.sqrt ε ∧
          -ε ≤ ∑ r, mu r * g r x₀ := Iff.rfl

/-- Feasibility projection for `IsModifiedEpsKKT`. -/
theorem IsModifiedEpsKKT.mem {E ι κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype ι] [Fintype κ] {f : E → ι → ℝ} {g : κ → E → ℝ} {ε : ℝ} {x₀ : E}
    (h : IsModifiedEpsKKT f g ε x₀) : x₀ ∈ ineqFeasibleSet g := h.1

/-- Monotonicity of `IsModifiedEpsKKT` in the tolerance `ε₁ ≤ ε₂`. -/
theorem IsModifiedEpsKKT.mono {E ι κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype ι] [Fintype κ] {f : E → ι → ℝ} {g : κ → E → ℝ} {ε₁ ε₂ : ℝ} {x₀ : E}
    (h : IsModifiedEpsKKT f g ε₁ x₀) (hε : ε₁ ≤ ε₂) : IsModifiedEpsKKT f g ε₂ x₀ := by
  obtain ⟨hx₀, xEps, u, v, lam, mu, hdist, hu, hv, hlam, hlam_norm, hmu, hstat, hslack⟩ := h
  have hsqrt : Real.sqrt ε₁ ≤ Real.sqrt ε₂ := Real.sqrt_le_sqrt hε
  exact ⟨hx₀, xEps, u, v, lam, mu, hdist.trans hsqrt, hu, hv, hlam, hlam_norm, hmu,
    hstat.trans hsqrt, by linarith⟩

/-- Exact KKT point of the inequality-constrained multiobjective problem at `x₀`:
`x₀ ∈ ineqFeasibleSet g` and there exist `u i ∈ ∂° f_i(x₀)`, `v r ∈ ∂° g_r(x₀)`, `lam ≥ 0` with
`‖WithLp.toLp 2 lam‖ = 1`, and `mu ≥ 0` such that `∑ i, lam i • u i + ∑ r, mu r • v r = 0` and
`∑ r, mu r * g r x₀ = 0`. -/
def IsKKTPoint {E ι κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype ι] [Fintype κ] (f : E → ι → ℝ) (g : κ → E → ℝ) (x₀ : E) : Prop :=
  x₀ ∈ ineqFeasibleSet g ∧
    ∃ (u : ι → E) (v : κ → E) (lam : ι → ℝ) (mu : κ → ℝ),
      (∀ i, u i ∈ VariationalAnalysis.clarkeGradSubdiff (fun x ↦ f x i) x₀) ∧
      (∀ r, v r ∈ VariationalAnalysis.clarkeGradSubdiff (g r) x₀) ∧
      (∀ i, 0 ≤ lam i) ∧ ‖WithLp.toLp 2 lam‖ = 1 ∧
      (∀ r, 0 ≤ mu r) ∧
      ∑ i, lam i • u i + ∑ r, mu r • v r = 0 ∧
      ∑ r, mu r * g r x₀ = 0

theorem isKKTPoint_def {E ι κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype ι] [Fintype κ] (f : E → ι → ℝ) (g : κ → E → ℝ) (x₀ : E) :
    IsKKTPoint f g x₀ =
      (x₀ ∈ ineqFeasibleSet g ∧
        ∃ (u : ι → E) (v : κ → E) (lam : ι → ℝ) (mu : κ → ℝ),
          (∀ i, u i ∈ VariationalAnalysis.clarkeGradSubdiff (fun x ↦ f x i) x₀) ∧
          (∀ r, v r ∈ VariationalAnalysis.clarkeGradSubdiff (g r) x₀) ∧
          (∀ i, 0 ≤ lam i) ∧ ‖WithLp.toLp 2 lam‖ = 1 ∧
          (∀ r, 0 ≤ mu r) ∧
          ∑ i, lam i • u i + ∑ r, mu r • v r = 0 ∧
          ∑ r, mu r * g r x₀ = 0) := rfl

@[simp, grind =]
theorem isKKTPoint_iff {E ι κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype ι] [Fintype κ] {f : E → ι → ℝ} {g : κ → E → ℝ} {x₀ : E} :
    IsKKTPoint f g x₀ ↔
      x₀ ∈ ineqFeasibleSet g ∧
        ∃ (u : ι → E) (v : κ → E) (lam : ι → ℝ) (mu : κ → ℝ),
          (∀ i, u i ∈ VariationalAnalysis.clarkeGradSubdiff (fun x ↦ f x i) x₀) ∧
          (∀ r, v r ∈ VariationalAnalysis.clarkeGradSubdiff (g r) x₀) ∧
          (∀ i, 0 ≤ lam i) ∧ ‖WithLp.toLp 2 lam‖ = 1 ∧
          (∀ r, 0 ≤ mu r) ∧
          ∑ i, lam i • u i + ∑ r, mu r • v r = 0 ∧
          ∑ r, mu r * g r x₀ = 0 := Iff.rfl

/-- Feasibility projection for `IsKKTPoint`. -/
theorem IsKKTPoint.mem {E ι κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype ι] [Fintype κ] {f : E → ι → ℝ} {g : κ → E → ℝ} {x₀ : E}
    (h : IsKKTPoint f g x₀) : x₀ ∈ ineqFeasibleSet g := h.1

/-- At `ε = 0`, `IsModifiedEpsKKT f g 0 x₀` coincides with `IsKKTPoint f g x₀`. -/
theorem isKKTPoint_iff_isModifiedEpsKKT_zero {E ι κ : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Fintype ι] [Fintype κ] {f : E → ι → ℝ} {g : κ → E → ℝ} {x₀ : E} :
    IsKKTPoint f g x₀ ↔ IsModifiedEpsKKT f g 0 x₀ := by
  refine ⟨fun ⟨hx₀, u, v, lam, mu, hu, hv, hlam, hlam_norm, hmu, hstat, hslack⟩ ↦
      ⟨hx₀, x₀, u, v, lam, mu, by simp, hu, hv, hlam, hlam_norm, hmu,
        by simp [hstat], by simp [hslack]⟩,
    fun ⟨hx₀, xEps, u, v, lam, mu, hdist, hu, hv, hlam, hlam_norm, hmu, hstat, hslack⟩ ↦ ?_⟩
  simp only [Real.sqrt_zero, neg_zero] at hdist hstat hslack
  have hx_eq : x₀ = xEps := sub_eq_zero.mp (norm_le_zero_iff.mp hdist)
  subst hx_eq
  have hnonpos : ∑ r, mu r * g r x₀ ≤ 0 :=
    Finset.sum_nonpos fun r _ ↦ mul_nonpos_of_nonneg_of_nonpos (hmu r) (hx₀ r)
  exact ⟨hx₀, u, v, lam, mu, hu, hv, hlam, hlam_norm, hmu,
    norm_le_zero_iff.mp hstat, le_antisymm hnonpos hslack⟩

/-- Every exact KKT point is a modified `ε`-KKT point for any `0 ≤ ε`. -/
theorem IsKKTPoint.isModifiedEpsKKT {E ι κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype ι] [Fintype κ] {f : E → ι → ℝ} {g : κ → E → ℝ} {ε : ℝ} {x₀ : E}
    (h : IsKKTPoint f g x₀) (hε : 0 ≤ ε) : IsModifiedEpsKKT f g ε x₀ :=
  (isKKTPoint_iff_isModifiedEpsKKT_zero.mp h).mono hε

/-- Slater constraint qualification: there exists a feasible point `xHat ∈ ineqFeasibleSet g`
strictly satisfying `g r xHat < 0` for all `r : κ`. -/
def SatisfiesSlaterCQ {U κ : Type*} (g : κ → U → ℝ) : Prop :=
  ∃ xHat ∈ ineqFeasibleSet g, ∀ r, g r xHat < 0

theorem satisfiesSlaterCQ_def {U κ : Type*} (g : κ → U → ℝ) :
    SatisfiesSlaterCQ g = (∃ xHat ∈ ineqFeasibleSet g, ∀ r, g r xHat < 0) := rfl

@[simp, grind =]
theorem satisfiesSlaterCQ_iff {U κ : Type*} {g : κ → U → ℝ} :
    SatisfiesSlaterCQ g ↔ ∃ xHat, ∀ r, g r xHat < 0 :=
  ⟨fun ⟨xHat, _, h⟩ ↦ ⟨xHat, h⟩, fun ⟨xHat, h⟩ ↦ ⟨xHat, fun r ↦ (h r).le, h⟩⟩

/-- Basic Constraint Qualification (BCQ) at `xBar`: there is no nonzero `p : κ → ℝ` with
`∀ r, 0 ≤ p r` such that `0 ∈ ∑ r, p r • ∂° g_r(xBar)`. -/
def SatisfiesBCQ {E κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype κ]
    (g : κ → E → ℝ) (xBar : E) : Prop :=
  ¬ ∃ (p : κ → ℝ) (v : κ → E),
      (∀ r, 0 ≤ p r) ∧ p ≠ 0 ∧
      (∀ r, v r ∈ VariationalAnalysis.clarkeGradSubdiff (g r) xBar) ∧
      ∑ r, p r • v r = 0

theorem satisfiesBCQ_def {E κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype κ]
    (g : κ → E → ℝ) (xBar : E) :
    SatisfiesBCQ g xBar =
      (¬ ∃ (p : κ → ℝ) (v : κ → E),
        (∀ r, 0 ≤ p r) ∧ p ≠ 0 ∧
        (∀ r, v r ∈ VariationalAnalysis.clarkeGradSubdiff (g r) xBar) ∧
        ∑ r, p r • v r = 0) := rfl

/-- Set-sum characterization of `SatisfiesBCQ`. -/
theorem satisfiesBCQ_iff_not_mem_sum {E κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype κ] {g : κ → E → ℝ} {xBar : E} :
    SatisfiesBCQ g xBar ↔
      ¬ ∃ p : κ → ℝ, (∀ r, 0 ≤ p r) ∧ p ≠ 0 ∧
        (0 : E) ∈ ∑ r : κ, (p r) • VariationalAnalysis.clarkeGradSubdiff (g r) xBar := by
  rw [satisfiesBCQ_def]
  refine not_congr <| exists_congr fun p ↦ ?_
  rw [Set.mem_fintype_sum]
  constructor
  · rintro ⟨v, hp, hp0, hv, hsum⟩
    exact ⟨hp, hp0, fun r ↦ p r • v r, fun r ↦ ⟨v r, hv r, rfl⟩, hsum⟩
  · rintro ⟨hp, hp0, w, hw, hsum⟩
    choose v hv hwv using hw
    refine ⟨v, hp, hp0, hv, ?_⟩
    simpa only [hwv] using hsum

end Definitions

/-! ### Convergence of modified $\varepsilon_k$-KKT sequences under Basic CQ -/

section ConvergenceUnderBCQ

private lemma tendsto_finset_sum_of_tendsto {ι E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] (s : Finset ι) {f : ι → ℕ → E} {a : ι → E}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun k ↦ ∑ i ∈ s, f i k) atTop (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
  | insert b s hb ih =>
    simp only [Finset.sum_insert hb]
    exact (hf b (Finset.mem_insert_self b s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma exists_norm_le_of_tendsto_ball {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {h : E → ℝ} (hh : LocallyLipschitz h) {z : ℕ → E} {x₀ : E}
    (hz : Tendsto z atTop (𝓝 x₀)) {w : ℕ → E}
    (hw : ∀ k, w k ∈ VariationalAnalysis.clarkeGradSubdiff h (z k)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k, ‖w k‖ ≤ C := by
  obtain ⟨δ, hδ, K, hK0, hball⟩ := exists_ball_norm_le_of_mem_clarkeGradSubdiff
    (VariationalAnalysis.locallyLipschitz_iff_forall_isLocallyLipschitzAt.mp hh x₀)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hz δ hδ
  let C : ℝ := max K ((Finset.range (N + 1)).sup' Finset.nonempty_range_add_one fun k ↦ ‖w k‖)
  refine ⟨C, le_trans hK0 (le_max_left _ _), fun k ↦ ?_⟩
  by_cases hk : k ≤ N
  · exact (Finset.le_sup' (fun j ↦ ‖w j‖)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).trans (le_max_right _ _)
  · have hzk : z k ∈ Metric.ball x₀ δ := by
      rw [Metric.mem_ball]; exact hN k (le_of_not_ge hk)
    exact (hball (z k) hzk (w k) (hw k)).trans (le_max_left _ _)

private lemma exists_subseq_norm_tendsto_atTop {E : Type*} [NormedAddCommGroup E]
    {u : ℕ → E} (hunbdd : ¬ Bornology.IsBounded (Set.range u)) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Tendsto (fun k ↦ ‖u (ψ k)‖) atTop atTop := by
  have hex : ∀ N : ℕ, ∃ n ≥ N, (N : ℝ) + 1 ≤ ‖u n‖ := fun N ↦ by
    by_contra hall; push Not at hall
    let C : ℝ := max ((N : ℝ) + 1)
      ((Finset.range (N + 1)).sup' Finset.nonempty_range_add_one fun k ↦ ‖u k‖)
    refine hunbdd (isBounded_iff_forall_norm_le.mpr ⟨C, ?_⟩)
    rintro _ ⟨k, rfl⟩
    by_cases hk : k ≤ N
    · exact (Finset.le_sup' (fun j ↦ ‖u j‖)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).trans (le_max_right _ _)
    · exact (hall k (le_of_not_ge hk)).le.trans (le_max_left _ _)
  choose next hnext_ge hnext_norm using hex
  let ψ : ℕ → ℕ := Nat.rec (next 0) fun _ prev ↦ next (prev + 1)
  have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun k ↦ by
    dsimp only [ψ]; linarith [hnext_ge (ψ k + 1)]
  refine ⟨ψ, hψ_mono, tendsto_atTop_atTop.mpr fun B ↦ ?_⟩
  obtain ⟨M, hM⟩ := exists_nat_gt B
  refine ⟨M + 1, fun k hk ↦ ?_⟩
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) with ⟨m, rfl⟩
  have hm1 : M ≤ ψ m + 1 := by
    have hprev : m ≤ ψ m := hψ_mono.id_le m
    omega
  have h1 : (M : ℝ) ≤ ((ψ m + 1 : ℕ) : ℝ) := Nat.cast_le.mpr hm1
  have h2 := hnext_norm (ψ m + 1)
  dsimp only [ψ] at h2 ⊢
  linarith

private lemma isBounded_pi_of_forall_norm_le {ι E : Type*} [Finite ι] [NormedAddCommGroup E]
    {u : ℕ → ι → E} (h : ∀ i, ∃ C : ℝ, 0 ≤ C ∧ ∀ k, ‖u k i‖ ≤ C) :
    Bornology.IsBounded (Set.range u) := by
  let _ := Fintype.ofFinite ι
  choose C hC0 hC using h
  refine isBounded_iff_forall_norm_le.mpr ⟨∑ i, C i, ?_⟩
  rintro _ ⟨k, rfl⟩
  rw [pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ ↦ hC0 i)]
  intro i
  exact (hC i k).trans (Finset.single_le_sum (fun j _ ↦ hC0 j) (Finset.mem_univ i))

/-- **Convergence of modified $\varepsilon_k$-KKT points under Basic CQ**: if `f_i` and `g_r` are
locally Lipschitz on a finite-dimensional real inner product space `E`, `ε k > 0` converges to `0`,
`x k` converges to `x₀`, each `x k` is a modified `ε k`-KKT point, and Basic CQ holds at `x₀`,
then `x₀` is an exact KKT point. -/
theorem isKKTPoint_of_tendsto_isModifiedEpsKKT
    {E ι κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Fintype ι] [Fintype κ] {f : E → ι → ℝ} {g : κ → E → ℝ} {ε : ℕ → ℝ} {x : ℕ → E} {x₀ : E}
    (hf : ∀ i, LocallyLipschitz (fun y ↦ f y i)) (hg : ∀ r, LocallyLipschitz (g r))
    (_hε_pos : ∀ k, 0 < ε k) (hε_lim : Tendsto ε atTop (𝓝 0))
    (hx_lim : Tendsto x atTop (𝓝 x₀))
    (hkkt : ∀ k, IsModifiedEpsKKT f g (ε k) (x k))
    (hbcq : SatisfiesBCQ g x₀) :
    IsKKTPoint f g x₀ := by
  have hx₀_feas : x₀ ∈ ineqFeasibleSet g :=
    (isClosed_ineqFeasibleSet fun r ↦ (hg r).continuous).mem_of_tendsto hx_lim
      (Eventually.of_forall fun k ↦ (hkkt k).mem)
  choose xEps u v lam mu hdist hu hv hlam hlam_norm hmu hstat hslack using
    fun k ↦ (hkkt k).2
  have hsqrt_lim : Tendsto (fun k ↦ Real.sqrt (ε k)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hε_lim
  have hxEps_lim : Tendsto xEps atTop (𝓝 x₀) := by
    rw [Metric.tendsto_atTop] at hx_lim hsqrt_lim ⊢
    intro δ hδ
    obtain ⟨N₁, hN₁⟩ := hx_lim (δ / 2) (half_pos hδ)
    obtain ⟨N₂, hN₂⟩ := hsqrt_lim (δ / 2) (half_pos hδ)
    refine ⟨max N₁ N₂, fun k hk ↦ ?_⟩
    have h1 : dist (x k) x₀ < δ / 2 := hN₁ k (le_of_max_le_left hk)
    have h2 : Real.sqrt (ε k) < δ / 2 := by
      simpa [Real.dist_eq, abs_of_nonneg (Real.sqrt_nonneg _)] using hN₂ k (le_of_max_le_right hk)
    have h3 : dist (xEps k) (x k) ≤ Real.sqrt (ε k) := by
      rw [dist_comm, dist_eq_norm]; exact hdist k
    linarith [dist_triangle (xEps k) (x k) x₀]
  have hu_bdd : Bornology.IsBounded (Set.range u) :=
    isBounded_pi_of_forall_norm_le fun i ↦
      exists_norm_le_of_tendsto_ball (hf i) hxEps_lim fun k ↦ hu k i
  have hv_bdd : Bornology.IsBounded (Set.range v) :=
    isBounded_pi_of_forall_norm_le fun r ↦
      exists_norm_le_of_tendsto_ball (hg r) hxEps_lim fun k ↦ hv k r
  have hlam_bdd : Bornology.IsBounded (Set.range fun k ↦ WithLp.toLp 2 (lam k)) :=
    isBounded_iff_forall_norm_le.mpr ⟨1, by rintro _ ⟨k, rfl⟩; exact (hlam_norm k).le⟩
  by_cases hmu_bdd : Bornology.IsBounded (Set.range fun k ↦ WithLp.toLp 2 (mu k))
  · let seq : ℕ → EuclideanSpace ℝ ι × EuclideanSpace ℝ κ × (ι → E) × (κ → E) :=
      fun k ↦ (WithLp.toLp 2 (lam k), WithLp.toLp 2 (mu k), u k, v k)
    have hseq_bdd : Bornology.IsBounded (Set.range seq) :=
      (hlam_bdd.prod (hmu_bdd.prod (hu_bdd.prod hv_bdd))).subset <| by
        rintro _ ⟨k, rfl⟩; exact ⟨⟨k, rfl⟩, ⟨⟨k, rfl⟩, ⟨⟨k, rfl⟩, ⟨k, rfl⟩⟩⟩⟩
    obtain ⟨limPt, -, φ, hφ_mono, hφ_lim⟩ :=
      hseq_bdd.isCompact_closure.tendsto_subseq fun k ↦ subset_closure ⟨k, rfl⟩
    let lamLpHat := limPt.1
    let muLpHat := limPt.2.1
    let uHat := limPt.2.2.1
    let vHat := limPt.2.2.2
    have hlam_lim : Tendsto (fun k ↦ WithLp.toLp 2 (lam (φ k))) atTop (𝓝 lamLpHat) :=
      continuous_fst.continuousAt.tendsto.comp hφ_lim
    have hmu_lim : Tendsto (fun k ↦ WithLp.toLp 2 (mu (φ k))) atTop (𝓝 muLpHat) :=
      (continuous_fst.comp continuous_snd).continuousAt.tendsto.comp hφ_lim
    have hu_lim : Tendsto (fun k ↦ u (φ k)) atTop (𝓝 uHat) :=
      (continuous_fst.comp (continuous_snd.comp continuous_snd)).continuousAt.tendsto.comp hφ_lim
    have hv_lim : Tendsto (fun k ↦ v (φ k)) atTop (𝓝 vHat) :=
      (continuous_snd.comp (continuous_snd.comp continuous_snd)).continuousAt.tendsto.comp hφ_lim
    let lamHat : ι → ℝ := lamLpHat.ofLp
    let muHat : κ → ℝ := muLpHat.ofLp
    have hlamHat_coord : ∀ i, Tendsto (fun k ↦ lam (φ k) i) atTop (𝓝 (lamHat i)) := fun i ↦
      ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).continuousAt.tendsto.comp hlam_lim
    have hmuHat_coord : ∀ r, Tendsto (fun k ↦ mu (φ k) r) atTop (𝓝 (muHat r)) := fun r ↦
      ((continuous_apply r).comp (PiLp.continuous_ofLp 2 _)).continuousAt.tendsto.comp hmu_lim
    have hlamHat_nn : ∀ i, 0 ≤ lamHat i := fun i ↦
      isClosed_Ici.mem_of_tendsto (hlamHat_coord i) (Eventually.of_forall fun k ↦ hlam (φ k) i)
    have hmuHat_nn : ∀ r, 0 ≤ muHat r := fun r ↦
      isClosed_Ici.mem_of_tendsto (hmuHat_coord r) (Eventually.of_forall fun k ↦ hmu (φ k) r)
    have hlamHat_norm : ‖WithLp.toLp 2 lamHat‖ = 1 := by
      have h1 : Tendsto (fun k ↦ ‖WithLp.toLp 2 (lam (φ k))‖) atTop (𝓝 ‖lamLpHat‖) :=
        continuous_norm.continuousAt.tendsto.comp hlam_lim
      have h2 : Tendsto (fun k ↦ ‖WithLp.toLp 2 (lam (φ k))‖) atTop (𝓝 1) := by
        simpa only [hlam_norm] using tendsto_const_nhds
      exact tendsto_nhds_unique h1 h2
    have huHat_mem : ∀ i, uHat i ∈ VariationalAnalysis.clarkeGradSubdiff (fun y ↦ f y i) x₀ :=
      fun i ↦ VariationalAnalysis.mem_clarkeGradSubdiff_of_tendsto
        (VariationalAnalysis.locallyLipschitz_iff_forall_isLocallyLipschitzAt.mp (hf i) x₀)
        (hxEps_lim.comp hφ_mono.tendsto_atTop)
        ((continuous_apply i).continuousAt.tendsto.comp hu_lim)
        (Eventually.of_forall fun k ↦ hu (φ k) i)
    have hvHat_mem : ∀ r, vHat r ∈ VariationalAnalysis.clarkeGradSubdiff (g r) x₀ :=
      fun r ↦ VariationalAnalysis.mem_clarkeGradSubdiff_of_tendsto
        (VariationalAnalysis.locallyLipschitz_iff_forall_isLocallyLipschitzAt.mp (hg r) x₀)
        (hxEps_lim.comp hφ_mono.tendsto_atTop)
        ((continuous_apply r).continuousAt.tendsto.comp hv_lim)
        (Eventually.of_forall fun k ↦ hv (φ k) r)
    have hstat_zero : ∑ i, lamHat i • uHat i + ∑ r, muHat r • vHat r = 0 := by
      have hsum_lim : Tendsto
          (fun k ↦ ∑ i, lam (φ k) i • u (φ k) i + ∑ r, mu (φ k) r • v (φ k) r)
          atTop (𝓝 (∑ i, lamHat i • uHat i + ∑ r, muHat r • vHat r)) := by
        refine Tendsto.add (tendsto_finset_sum_of_tendsto _ fun i _ ↦ ?_)
          (tendsto_finset_sum_of_tendsto _ fun r _ ↦ ?_)
        · exact (hlamHat_coord i).smul ((continuous_apply i).continuousAt.tendsto.comp hu_lim)
        · exact (hmuHat_coord r).smul ((continuous_apply r).continuousAt.tendsto.comp hv_lim)
      have hnorm_lim : Tendsto
          (fun k ↦ ‖∑ i, lam (φ k) i • u (φ k) i + ∑ r, mu (φ k) r • v (φ k) r‖)
          atTop (𝓝 ‖∑ i, lamHat i • uHat i + ∑ r, muHat r • vHat r‖) :=
        continuous_norm.continuousAt.tendsto.comp hsum_lim
      have hle_zero : ‖∑ i, lamHat i • uHat i + ∑ r, muHat r • vHat r‖ ≤ 0 :=
        le_of_tendsto_of_tendsto' hnorm_lim (hsqrt_lim.comp hφ_mono.tendsto_atTop)
          fun k ↦ hstat (φ k)
      exact norm_le_zero_iff.mp hle_zero
    have hslack_zero : ∑ r, muHat r * g r x₀ = 0 := by
      have hnonpos : ∑ r, muHat r * g r x₀ ≤ 0 :=
        Finset.sum_nonpos fun r _ ↦ mul_nonpos_of_nonneg_of_nonpos (hmuHat_nn r) (hx₀_feas r)
      have hlim_slack : Tendsto (fun k ↦ ∑ r, mu (φ k) r * g r (x (φ k)))
          atTop (𝓝 (∑ r, muHat r * g r x₀)) :=
        tendsto_finset_sum_of_tendsto _ fun r _ ↦ (hmuHat_coord r).mul
          ((hg r).continuous.continuousAt.tendsto.comp (hx_lim.comp hφ_mono.tendsto_atTop))
      have hneg_lim : Tendsto (fun k ↦ -ε (φ k)) atTop (𝓝 0) := by
        simpa only [Function.comp_def, neg_zero] using (hε_lim.comp hφ_mono.tendsto_atTop).neg
      have hge_zero : 0 ≤ ∑ r, muHat r * g r x₀ :=
        le_of_tendsto_of_tendsto' hneg_lim hlim_slack fun k ↦ hslack (φ k)
      exact le_antisymm hnonpos hge_zero
    exact ⟨hx₀_feas, uHat, vHat, lamHat, muHat, huHat_mem, hvHat_mem,
      hlamHat_nn, hlamHat_norm, hmuHat_nn, hstat_zero, hslack_zero⟩
  · exfalso
    obtain ⟨ψ, hψ_mono, hψ_norm⟩ := exists_subseq_norm_tendsto_atTop hmu_bdd
    let mNorm : ℕ → ℝ := fun k ↦ ‖WithLp.toLp 2 (mu (ψ k))‖
    have hmNorm_ev : ∀ᶠ k in atTop, 0 < mNorm k :=
      (tendsto_atTop.mp hψ_norm 1).mono fun _ hk ↦ zero_lt_one.trans_le hk
    let p : ℕ → κ → ℝ := fun k r ↦ mu (ψ k) r / mNorm k
    have hp_bdd : Bornology.IsBounded (Set.range fun k ↦ WithLp.toLp 2 (p k)) := by
      refine isBounded_iff_forall_norm_le.mpr ⟨1, ?_⟩
      rintro _ ⟨k, rfl⟩
      dsimp only
      by_cases h0 : mNorm k = 0
      · have hz : WithLp.toLp 2 (p k) = 0 := by ext r; simp [p, h0]
        rw [hz, norm_zero]; exact zero_le_one
      · have heq : WithLp.toLp 2 (p k) = (mNorm k)⁻¹ • WithLp.toLp 2 (mu (ψ k)) := by
          ext r; simp [p, div_eq_inv_mul]
        rw [heq, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (norm_nonneg _),
          inv_mul_cancel₀ h0]
    let seq : ℕ → EuclideanSpace ℝ κ × (ι → E) × (κ → E) :=
      fun k ↦ (WithLp.toLp 2 (p k), u (ψ k), v (ψ k))
    have hseq_bdd : Bornology.IsBounded (Set.range seq) :=
      (hp_bdd.prod ((hu_bdd.subset (Set.range_comp_subset_range _ _)).prod
        (hv_bdd.subset (Set.range_comp_subset_range _ _)))).subset <| by
          rintro _ ⟨k, rfl⟩; exact ⟨⟨k, rfl⟩, ⟨⟨k, rfl⟩, ⟨k, rfl⟩⟩⟩
    obtain ⟨limPt, -, θ, hθ_mono, hθ_lim⟩ :=
      hseq_bdd.isCompact_closure.tendsto_subseq fun k ↦ subset_closure ⟨k, rfl⟩
    rcases limPt with ⟨pLpHat, uHat, vHat⟩
    let φ : ℕ → ℕ := ψ ∘ θ
    have hφ_mono : StrictMono φ := hψ_mono.comp hθ_mono
    have hp_lim : Tendsto (fun k ↦ WithLp.toLp 2 (p (θ k))) atTop (𝓝 pLpHat) :=
      continuous_fst.continuousAt.tendsto.comp hθ_lim
    have hu_lim : Tendsto (fun k ↦ u (φ k)) atTop (𝓝 uHat) :=
      (continuous_fst.comp continuous_snd).continuousAt.tendsto.comp hθ_lim
    have hv_lim : Tendsto (fun k ↦ v (φ k)) atTop (𝓝 vHat) :=
      (continuous_snd.comp continuous_snd).continuousAt.tendsto.comp hθ_lim
    let pHat : κ → ℝ := pLpHat.ofLp
    have hpHat_coord : ∀ r, Tendsto (fun k ↦ p (θ k) r) atTop (𝓝 (pHat r)) := fun r ↦
      ((continuous_apply r).comp (PiLp.continuous_ofLp 2 _)).continuousAt.tendsto.comp hp_lim
    have hpHat_nn : ∀ r, 0 ≤ pHat r := fun r ↦
      isClosed_Ici.mem_of_tendsto (hpHat_coord r)
        (Eventually.of_forall fun k ↦ div_nonneg (hmu (φ k) r) (norm_nonneg _))
    have hpHat_norm : ‖WithLp.toLp 2 pHat‖ = 1 := by
      have h1 : Tendsto (fun k ↦ ‖WithLp.toLp 2 (p (θ k))‖) atTop (𝓝 ‖pLpHat‖) :=
        continuous_norm.continuousAt.tendsto.comp hp_lim
      have h2 : ∀ᶠ k in atTop, ‖WithLp.toLp 2 (p (θ k))‖ = 1 :=
        (hθ_mono.tendsto_atTop.eventually hmNorm_ev).mono fun k hk ↦ by
          have heq : WithLp.toLp 2 (p (θ k)) = (mNorm (θ k))⁻¹ • WithLp.toLp 2 (mu (φ k)) := by
            ext r; simp [p, φ, div_eq_inv_mul]
          rw [heq, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hk]
          exact inv_mul_cancel₀ hk.ne'
      exact tendsto_nhds_unique h1 (tendsto_const_nhds.congr' (h2.mono fun _ h ↦ h.symm))
    have hpHat_ne : pHat ≠ 0 := fun h0 ↦ by
      have : WithLp.toLp 2 pHat = 0 := by ext r; simp [h0]
      rw [this, norm_zero] at hpHat_norm; norm_num at hpHat_norm
    have hvHat_mem : ∀ r, vHat r ∈ VariationalAnalysis.clarkeGradSubdiff (g r) x₀ :=
      fun r ↦ VariationalAnalysis.mem_clarkeGradSubdiff_of_tendsto
        (VariationalAnalysis.locallyLipschitz_iff_forall_isLocallyLipschitzAt.mp (hg r) x₀)
        (hxEps_lim.comp hφ_mono.tendsto_atTop)
        ((continuous_apply r).continuousAt.tendsto.comp hv_lim)
        (Eventually.of_forall fun k ↦ hv (φ k) r)
    have hinv_lim : Tendsto (fun k ↦ (mNorm (θ k))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (hψ_norm.comp hθ_mono.tendsto_atTop)
    have hobj_term_lim : Tendsto (fun k ↦ ∑ i, (lam (φ k) i / mNorm (θ k)) • u (φ k) i)
        atTop (𝓝 0) := by
      rw [← Finset.sum_const_zero]
      refine tendsto_finset_sum_of_tendsto _ fun i _ ↦ ?_
      have hscalar : Tendsto (fun k ↦ lam (φ k) i * (mNorm (θ k))⁻¹) atTop (𝓝 0) := by
        refine bdd_le_mul_tendsto_zero (b := -1) (B := 1) ?_ ?_ hinv_lim
        · exact Eventually.of_forall fun k ↦
            (abs_le.mp ((PiLp.norm_apply_le (WithLp.toLp 2 (lam (φ k))) i).trans
              (hlam_norm (φ k)).le)).1
        · exact Eventually.of_forall fun k ↦
            (abs_le.mp ((PiLp.norm_apply_le (WithLp.toLp 2 (lam (φ k))) i).trans
              (hlam_norm (φ k)).le)).2
      simpa only [Function.comp_def, div_eq_mul_inv, zero_smul] using
        hscalar.smul ((continuous_apply i).continuousAt.tendsto.comp hu_lim)
    have hcon_term_lim : Tendsto (fun k ↦ ∑ r, p (θ k) r • v (φ k) r)
        atTop (𝓝 (∑ r, pHat r • vHat r)) :=
      tendsto_finset_sum_of_tendsto _ fun r _ ↦
        (hpHat_coord r).smul ((continuous_apply r).continuousAt.tendsto.comp hv_lim)
    have hcomb_lim := hobj_term_lim.add hcon_term_lim
    rw [zero_add] at hcomb_lim
    have hrhs_lim : Tendsto (fun k ↦ (mNorm (θ k))⁻¹ * Real.sqrt (ε (φ k))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, mul_zero] using
        hinv_lim.mul (hsqrt_lim.comp hφ_mono.tendsto_atTop)
    have hle_ev : ∀ᶠ k in atTop,
        ‖∑ i, (lam (φ k) i / mNorm (θ k)) • u (φ k) i + ∑ r, p (θ k) r • v (φ k) r‖ ≤
          (mNorm (θ k))⁻¹ * Real.sqrt (ε (φ k)) :=
      (hθ_mono.tendsto_atTop.eventually hmNorm_ev).mono fun k hk ↦ by
        have heq : ∑ i, (lam (φ k) i / mNorm (θ k)) • u (φ k) i + ∑ r, p (θ k) r • v (φ k) r =
            (mNorm (θ k))⁻¹ • (∑ i, lam (φ k) i • u (φ k) i + ∑ r, mu (φ k) r • v (φ k) r) := by
          rw [smul_add, Finset.smul_sum, Finset.smul_sum]
          refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
            (Finset.sum_congr rfl fun r _ ↦ ?_)
          · rw [smul_smul, div_eq_inv_mul]
          · dsimp only [p, φ, Function.comp_def]; rw [smul_smul, div_eq_inv_mul]
        rw [heq, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hk]
        exact mul_le_mul_of_nonneg_left (hstat (φ k)) (inv_nonneg.mpr hk.le)
    have hsum_eq0 : ∑ r, pHat r • vHat r = 0 :=
      norm_le_zero_iff.mp (le_of_tendsto_of_tendsto
        (continuous_norm.continuousAt.tendsto.comp hcomb_lim) hrhs_lim hle_ev)
    exact hbcq ⟨pHat, vHat, hpHat_nn, hpHat_ne, hvHat_mem, hsum_eq0⟩

end ConvergenceUnderBCQ

/-! ### Convex normal cone intersection rule and non-convex counterexample -/

section NormalConeIntersection

private lemma isClosed_add_convexNormalCone {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {A B : Set E} {xBar : E}
    (_hxA : xBar ∈ A) (_hxB : xBar ∈ B)
    (hqual : VariationalAnalysis.convexNormalCone A xBar ∩
      (-VariationalAnalysis.convexNormalCone B xBar) = {0}) :
    IsClosed (VariationalAnalysis.convexNormalCone A xBar +
      VariationalAnalysis.convexNormalCone B xBar) := by
  let K₁ := VariationalAnalysis.convexNormalCone A xBar
  let K₂ := VariationalAnalysis.convexNormalCone B xBar
  have hK₁_closed : IsClosed K₁ := VariationalAnalysis.isClosed_convexNormalCone A xBar
  have hK₂_closed : IsClosed K₂ := VariationalAnalysis.isClosed_convexNormalCone B xBar
  rw [← isSeqClosed_iff_isClosed]
  intro z w hz hlim
  choose u hu v hv huv using hz
  let R : ℕ → ℝ := fun k ↦ ‖u k‖ + ‖v k‖
  have hR_bdd : Bornology.IsBounded (Set.range R) := by
    by_contra hunbdd
    obtain ⟨ψ, hψ_mono, hψ_norm⟩ := exists_subseq_norm_tendsto_atTop hunbdd
    have hR_pos : ∀ᶠ k in atTop, 0 < R (ψ k) :=
      (tendsto_atTop.mp hψ_norm 1).mono fun k hk ↦ by
        have hnn : 0 ≤ R (ψ k) := add_nonneg (norm_nonneg _) (norm_nonneg _)
        rw [Real.norm_eq_abs, abs_of_nonneg hnn] at hk
        exact zero_lt_one.trans_le hk
    have hR_top : Tendsto (fun k ↦ R (ψ k)) atTop atTop :=
      hψ_norm.congr fun k ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    let u' : ℕ → E := fun k ↦ (R (ψ k))⁻¹ • u (ψ k)
    let v' : ℕ → E := fun k ↦ (R (ψ k))⁻¹ • v (ψ k)
    have hu'_bdd : Bornology.IsBounded (Set.range u') := by
      refine isBounded_iff_forall_norm_le.mpr ⟨1, ?_⟩
      rintro _ ⟨k, rfl⟩
      by_cases h0 : R (ψ k) = 0
      · simp [u', h0]
      · have hpos : 0 < R (ψ k) := lt_of_le_of_ne
          (add_nonneg (norm_nonneg _) (norm_nonneg _)) (Ne.symm h0)
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos, inv_mul_le_iff₀ hpos, mul_one]
        exact le_add_of_nonneg_right (norm_nonneg _)
    have hv'_bdd : Bornology.IsBounded (Set.range v') := by
      refine isBounded_iff_forall_norm_le.mpr ⟨1, ?_⟩
      rintro _ ⟨k, rfl⟩
      by_cases h0 : R (ψ k) = 0
      · simp [v', h0]
      · have hpos : 0 < R (ψ k) := lt_of_le_of_ne
          (add_nonneg (norm_nonneg _) (norm_nonneg _)) (Ne.symm h0)
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos, inv_mul_le_iff₀ hpos, mul_one]
        exact le_add_of_nonneg_left (norm_nonneg _)
    let seq' : ℕ → E × E := fun k ↦ (u' k, v' k)
    have hseq'_bdd : Bornology.IsBounded (Set.range seq') :=
      (hu'_bdd.prod hv'_bdd).subset <| by
        rintro _ ⟨k, rfl⟩; exact ⟨⟨k, rfl⟩, ⟨k, rfl⟩⟩
    obtain ⟨limPt, -, θ, hθ_mono, hθ_lim⟩ :=
      hseq'_bdd.isCompact_closure.tendsto_subseq fun k ↦ subset_closure ⟨k, rfl⟩
    rcases limPt with ⟨uHat, vHat⟩
    have hu'_lim : Tendsto (fun k ↦ u' (θ k)) atTop (𝓝 uHat) :=
      continuous_fst.continuousAt.tendsto.comp hθ_lim
    have hv'_lim : Tendsto (fun k ↦ v' (θ k)) atTop (𝓝 vHat) :=
      continuous_snd.continuousAt.tendsto.comp hθ_lim
    have huHat_mem : uHat ∈ K₁ := hK₁_closed.mem_of_tendsto hu'_lim
      (Eventually.of_forall fun k ↦ VariationalAnalysis.smul_mem_convexNormalCone
        (inv_nonneg.mpr (add_nonneg (norm_nonneg _) (norm_nonneg _))) (hu _))
    have hvHat_mem : vHat ∈ K₂ := hK₂_closed.mem_of_tendsto hv'_lim
      (Eventually.of_forall fun k ↦ VariationalAnalysis.smul_mem_convexNormalCone
        (inv_nonneg.mpr (add_nonneg (norm_nonneg _) (norm_nonneg _))) (hv _))
    have hnorm_sum : ‖uHat‖ + ‖vHat‖ = 1 := by
      have h1 : Tendsto (fun k ↦ ‖u' (θ k)‖ + ‖v' (θ k)‖) atTop (𝓝 (‖uHat‖ + ‖vHat‖)) :=
        (continuous_norm.continuousAt.tendsto.comp hu'_lim).add
          (continuous_norm.continuousAt.tendsto.comp hv'_lim)
      have h2 : ∀ᶠ k in atTop, ‖u' (θ k)‖ + ‖v' (θ k)‖ = 1 :=
        (hθ_mono.tendsto_atTop.eventually hR_pos).mono fun k hk ↦ by
          dsimp only [u', v']
          rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hk, ← mul_add]
          exact inv_mul_cancel₀ hk.ne'
      exact tendsto_nhds_unique h1 (tendsto_const_nhds.congr' (h2.mono fun _ h ↦ h.symm))
    have hsum_zero : uHat + vHat = 0 := by
      have h1 : Tendsto (fun k ↦ u' (θ k) + v' (θ k)) atTop (𝓝 (uHat + vHat)) :=
        hu'_lim.add hv'_lim
      have h2 : Tendsto (fun k ↦ (R (ψ (θ k)))⁻¹ • z (ψ (θ k))) atTop (𝓝 0) := by
        have hinv : Tendsto (fun k ↦ (R (ψ (θ k)))⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (hR_top.comp hθ_mono.tendsto_atTop)
        have hz_sub : Tendsto (fun k ↦ z (ψ (θ k))) atTop (𝓝 w) :=
          hlim.comp (hψ_mono.comp hθ_mono).tendsto_atTop
        simpa only [zero_smul] using hinv.smul hz_sub
      have heq : (fun k ↦ u' (θ k) + v' (θ k)) = (fun k ↦ (R (ψ (θ k)))⁻¹ • z (ψ (θ k))) :=
        funext fun k ↦ by
          dsimp only [u', v']
          rw [← smul_add, show u (ψ (θ k)) + v (ψ (θ k)) = z (ψ (θ k)) from huv _]
      rw [heq] at h1
      exact tendsto_nhds_unique h1 h2
    have huHat_zero : uHat = 0 := by
      have hmem : uHat ∈ K₁ ∩ (-K₂) := ⟨huHat_mem, by
        rw [Set.mem_neg, eq_neg_of_add_eq_zero_left hsum_zero, neg_neg]; exact hvHat_mem⟩
      rw [hqual, Set.mem_singleton_iff] at hmem; exact hmem
    have hvHat_zero : vHat = 0 := by
      rw [huHat_zero, zero_add] at hsum_zero; exact hsum_zero
    rw [huHat_zero, hvHat_zero, norm_zero, add_zero] at hnorm_sum
    norm_num at hnorm_sum
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hR_bdd
  have hu_bdd : Bornology.IsBounded (Set.range u) :=
    isBounded_iff_forall_norm_le.mpr ⟨C, by
      rintro _ ⟨k, rfl⟩
      have h1 := hC (R k) ⟨k, rfl⟩
      rw [Real.norm_eq_abs, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))] at h1
      linarith [norm_nonneg (v k)]⟩
  have hv_bdd : Bornology.IsBounded (Set.range v) :=
    isBounded_iff_forall_norm_le.mpr ⟨C, by
      rintro _ ⟨k, rfl⟩
      have h1 := hC (R k) ⟨k, rfl⟩
      rw [Real.norm_eq_abs, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))] at h1
      linarith [norm_nonneg (u k)]⟩
  let seq'' : ℕ → E × E := fun k ↦ (u k, v k)
  have hseq''_bdd : Bornology.IsBounded (Set.range seq'') :=
    (hu_bdd.prod hv_bdd).subset <| by
      rintro _ ⟨k, rfl⟩; exact ⟨⟨k, rfl⟩, ⟨k, rfl⟩⟩
  obtain ⟨limPt, -, φ, hφ_mono, hφ_lim⟩ :=
    hseq''_bdd.isCompact_closure.tendsto_subseq fun k ↦ subset_closure ⟨k, rfl⟩
  rcases limPt with ⟨uHat, vHat⟩
  have hu_lim : Tendsto (fun k ↦ u (φ k)) atTop (𝓝 uHat) :=
    continuous_fst.continuousAt.tendsto.comp hφ_lim
  have hv_lim : Tendsto (fun k ↦ v (φ k)) atTop (𝓝 vHat) :=
    continuous_snd.continuousAt.tendsto.comp hφ_lim
  refine ⟨uHat, hK₁_closed.mem_of_tendsto hu_lim (Eventually.of_forall fun k ↦ hu _),
    vHat, hK₂_closed.mem_of_tendsto hv_lim (Eventually.of_forall fun k ↦ hv _), ?_⟩
  have hsum_lim : Tendsto (fun k ↦ z (φ k)) atTop (𝓝 (uHat + vHat)) := by
    simpa only [huv] using hu_lim.add hv_lim
  exact tendsto_nhds_unique hsum_lim (hlim.comp hφ_mono.tendsto_atTop)

private def radialTangentCone {E : Type*} [AddCommGroup E] [Module ℝ E] (S : Set E) (xBar : E) :
    Set E :=
  {z | ∃ (t : ℝ) (x : E), 0 ≤ t ∧ x ∈ S ∧ z = t • (x - xBar)}

private lemma zero_mem_radialTangentCone {E : Type*} [AddCommGroup E] [Module ℝ E]
    {S : Set E} {xBar : E} (hx : xBar ∈ S) : (0 : E) ∈ radialTangentCone S xBar :=
  ⟨0, xBar, le_rfl, hx, by simp⟩

private lemma smul_mem_radialTangentCone {E : Type*} [AddCommGroup E] [Module ℝ E]
    {S : Set E} {xBar z : E} {r : ℝ} (hr : 0 ≤ r) (hz : z ∈ radialTangentCone S xBar) :
    r • z ∈ radialTangentCone S xBar := by
  obtain ⟨t, x, ht, hx, rfl⟩ := hz
  exact ⟨r * t, x, mul_nonneg hr ht, hx, by rw [mul_smul]⟩

private lemma convex_radialTangentCone {E : Type*} [AddCommGroup E] [Module ℝ E]
    {S : Set E} (hS : Convex ℝ S) {xBar : E} (hx : xBar ∈ S) :
    Convex ℝ (radialTangentCone S xBar) := by
  rintro _ ⟨t₁, x₁, ht₁, hx₁, rfl⟩ _ ⟨t₂, x₂, ht₂, hx₂, rfl⟩ a b ha hb hab
  by_cases hsum : a * t₁ + b * t₂ = 0
  · have h1 : a * t₁ = 0 := le_antisymm (by linarith [mul_nonneg hb ht₂]) (mul_nonneg ha ht₁)
    have h2 : b * t₂ = 0 := by linarith
    rw [smul_smul, h1, zero_smul, smul_smul, h2, zero_smul, add_zero]
    exact zero_mem_radialTangentCone hx
  · have hpos : 0 < a * t₁ + b * t₂ :=
      lt_of_le_of_ne (add_nonneg (mul_nonneg ha ht₁) (mul_nonneg hb ht₂)) (Ne.symm hsum)
    let α : ℝ := (a * t₁) / (a * t₁ + b * t₂)
    let β : ℝ := (b * t₂) / (a * t₁ + b * t₂)
    have hα : 0 ≤ α := div_nonneg (mul_nonneg ha ht₁) hpos.le
    have hβ : 0 ≤ β := div_nonneg (mul_nonneg hb ht₂) hpos.le
    have hαβ : α + β = 1 := by dsimp [α, β]; rw [← add_div, div_self hpos.ne']
    refine ⟨a * t₁ + b * t₂, α • x₁ + β • x₂, hpos.le, hS hx₁ hx₂ hα hβ hαβ, ?_⟩
    have hα_mul : (a * t₁ + b * t₂) * α = a * t₁ := mul_div_cancel₀ _ hpos.ne'
    have hβ_mul : (a * t₁ + b * t₂) * β = b * t₂ := mul_div_cancel₀ _ hpos.ne'
    calc a • (t₁ • (x₁ - xBar)) + b • (t₂ • (x₂ - xBar))
        = (a * t₁) • (x₁ - xBar) + (b * t₂) • (x₂ - xBar) := by rw [smul_smul, smul_smul]
      _ = ((a * t₁ + b * t₂) * α) • (x₁ - xBar) + ((a * t₁ + b * t₂) * β) • (x₂ - xBar) := by
          rw [hα_mul, hβ_mul]
      _ = (a * t₁ + b * t₂) • (α • x₁ + β • x₂ - xBar) := by
          rw [← smul_smul, ← smul_smul, ← smul_add]
          congr 1
          have hxb : (α + β) • xBar = xBar := by rw [hαβ, one_smul]
          calc α • (x₁ - xBar) + β • (x₂ - xBar)
              = α • x₁ + β • x₂ - (α + β) • xBar := by rw [add_smul, smul_sub, smul_sub]; abel
            _ = α • x₁ + β • x₂ - xBar := by rw [hxb]

private lemma mem_convexNormalCone_iff_forall_radialTangentCone {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {S : Set E} {xBar u : E} (hx : xBar ∈ S) :
    u ∈ VariationalAnalysis.convexNormalCone S xBar ↔
      ∀ z ∈ radialTangentCone S xBar, ⟪u, z⟫_ℝ ≤ 0 := by
  rw [VariationalAnalysis.mem_convexNormalCone_iff]
  simp only [radialTangentCone, Set.mem_ofPred_eq]
  refine ⟨?_, fun h ↦ ⟨hx, fun x hxS ↦ ?_⟩⟩
  · rintro ⟨_, hu⟩ _ ⟨t, x, ht, hxS, rfl⟩
    rw [inner_smul_right]; exact mul_nonpos_of_nonneg_of_nonpos ht (hu x hxS)
  · have h1 := h (1 • (x - xBar)) ⟨1, x, zero_le_one, hxS, rfl⟩
    rwa [one_smul] at h1

private lemma mem_closure_radialTangentCone_of_polar {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {S : Set E} (hS : Convex ℝ S) {xBar d : E}
    (hx : xBar ∈ S) (hd : ∀ u ∈ VariationalAnalysis.convexNormalCone S xBar, ⟪d, u⟫_ℝ ≤ 0) :
    d ∈ closure (radialTangentCone S xBar) := by
  by_contra hnot
  let K := closure (radialTangentCone S xBar)
  have hK_conv : Convex ℝ K := (convex_radialTangentCone hS hx).closure
  obtain ⟨fL, α, hα_lt, hα_gt⟩ := geometric_hahn_banach_point_closed hK_conv isClosed_closure hnot
  let u : E := -(InnerProductSpace.toDual ℝ E).symm fL
  have hu_apply : ∀ z : E, ⟪u, z⟫_ℝ = -fL z := fun z ↦ by
    simp [u, InnerProductSpace.toDual_symm_apply]
  have h0_mem : (0 : E) ∈ K := subset_closure (zero_mem_radialTangentCone hx)
  have hα_neg : α < 0 := by simpa using hα_gt 0 h0_mem
  have hu_pos : 0 < ⟪u, d⟫_ℝ := by rw [hu_apply]; linarith
  have hu_norm : u ∈ VariationalAnalysis.convexNormalCone S xBar := by
    rw [mem_convexNormalCone_iff_forall_radialTangentCone hx]
    intro z hz
    by_contra hpos; push Not at hpos
    let t : ℝ := (|α| + 1) / ⟪u, z⟫_ℝ
    have ht_pos : 0 < t := div_pos (by positivity) hpos
    have htz : t • z ∈ K := subset_closure (smul_mem_radialTangentCone ht_pos.le hz)
    have h1 := hα_gt (t • z) htz
    have h2 : fL (t • z) = -(|α| + 1) := by
      have : -fL (t • z) = ⟪u, t • z⟫_ℝ := (hu_apply _).symm
      rw [inner_smul_right] at this
      have hmul : t * ⟪u, z⟫_ℝ = |α| + 1 := div_mul_cancel₀ _ hpos.ne'
      linarith
    linarith [neg_abs_le α]
  have hd_le := hd u hu_norm
  rw [real_inner_comm] at hd_le
  linarith

/-- **Convex normal cone intersection rule**: in a finite-dimensional real inner product space `E`,
if `A` and `B` are convex, `xBar ∈ A ∩ B`, and
`convexNormalCone A xBar ∩ (-convexNormalCone B xBar) = {0}`, then
`convexNormalCone (A ∩ B) xBar = convexNormalCone A xBar + convexNormalCone B xBar`. -/
theorem convexNormalCone_inter_eq_add {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {A B : Set E} (hA : Convex ℝ A) (hB : Convex ℝ B) {xBar : E}
    (hxBar : xBar ∈ A ∩ B)
    (hqual : VariationalAnalysis.convexNormalCone A xBar ∩
      (-VariationalAnalysis.convexNormalCone B xBar) = {0}) :
    VariationalAnalysis.convexNormalCone (A ∩ B) xBar =
      VariationalAnalysis.convexNormalCone A xBar +
        VariationalAnalysis.convexNormalCone B xBar := by
  refine Subset.antisymm ?_ ?_
  · intro w hw
    let K₁ := VariationalAnalysis.convexNormalCone A xBar
    let K₂ := VariationalAnalysis.convexNormalCone B xBar
    by_contra hnot
    have hsum_closed : IsClosed (K₁ + K₂) := isClosed_add_convexNormalCone hxBar.1 hxBar.2 hqual
    have hsum_conv : Convex ℝ (K₁ + K₂) :=
      (VariationalAnalysis.convex_convexNormalCone A xBar).add
        (VariationalAnalysis.convex_convexNormalCone B xBar)
    obtain ⟨fL, α, hα_lt, hα_gt⟩ := geometric_hahn_banach_point_closed hsum_conv hsum_closed hnot
    let d : E := -(InnerProductSpace.toDual ℝ E).symm fL
    have hd_apply : ∀ z : E, ⟪d, z⟫_ℝ = -fL z := fun z ↦ by
      simp [d, InnerProductSpace.toDual_symm_apply]
    have h0_sum : (0 : E) ∈ K₁ + K₂ :=
      ⟨0, VariationalAnalysis.zero_mem_convexNormalCone hxBar.1,
       0, VariationalAnalysis.zero_mem_convexNormalCone hxBar.2, add_zero 0⟩
    have hα_neg : α < 0 := by simpa using hα_gt 0 h0_sum
    have hdw_pos : 0 < ⟪d, w⟫_ℝ := by rw [hd_apply]; linarith
    have hd_le_sum : ∀ c ∈ K₁ + K₂, ⟪d, c⟫_ℝ ≤ 0 := fun c hc ↦ by
      by_contra hpos; push Not at hpos
      let t : ℝ := (|α| + 1) / ⟪d, c⟫_ℝ
      have ht_pos : 0 < t := div_pos (by positivity) hpos
      obtain ⟨u, hu, v, hv, rfl⟩ := hc
      have htc : t • (u + v) ∈ K₁ + K₂ := ⟨t • u,
        VariationalAnalysis.smul_mem_convexNormalCone ht_pos.le hu, t • v,
        VariationalAnalysis.smul_mem_convexNormalCone ht_pos.le hv, (smul_add t u v).symm⟩
      have h1 := hα_gt (t • (u + v)) htc
      have h2 : fL (t • (u + v)) = -(|α| + 1) := by
        have : -fL (t • (u + v)) = ⟪d, t • (u + v)⟫_ℝ := (hd_apply _).symm
        rw [inner_smul_right] at this
        have hmul : t * ⟪d, u + v⟫_ℝ = |α| + 1 := div_mul_cancel₀ _ hpos.ne'
        linarith
      linarith [neg_abs_le α]
    let TA := radialTangentCone A xBar
    let TB := radialTangentCone B xBar
    have hd_clA : d ∈ closure TA := mem_closure_radialTangentCone_of_polar hA hxBar.1 fun u hu ↦
      hd_le_sum u ⟨u, hu, 0, VariationalAnalysis.zero_mem_convexNormalCone hxBar.2, add_zero u⟩
    have hd_clB : d ∈ closure TB := mem_closure_radialTangentCone_of_polar hB hxBar.2 fun v hv ↦
      hd_le_sum v ⟨0, VariationalAnalysis.zero_mem_convexNormalCone hxBar.1, v, hv, zero_add v⟩
    let D : Set E := TA - TB
    have hD_conv : Convex ℝ D :=
      (convex_radialTangentCone hA hxBar.1).sub (convex_radialTangentCone hB hxBar.2)
    have h0_D : (0 : E) ∈ D :=
      ⟨0, zero_mem_radialTangentCone hxBar.1, 0, zero_mem_radialTangentCone hxBar.2, sub_zero 0⟩
    have hspan_top : Submodule.span ℝ D = ⊤ := by
      by_contra hne
      obtain ⟨u, hu_orth, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
        fun horth ↦ hne ((Submodule.span ℝ D).orthogonal_eq_bot_iff.mp horth)
      have hu_D : ∀ z ∈ D, ⟪u, z⟫_ℝ = 0 := fun z hz ↦ by
        rw [real_inner_comm]
        exact (Submodule.mem_orthogonal _ u).mp hu_orth z (Submodule.subset_span hz)
      have hu_K₁ : u ∈ K₁ := by
        rw [mem_convexNormalCone_iff_forall_radialTangentCone hxBar.1]
        intro a ha
        have hmem : a - 0 ∈ D := ⟨a, ha, 0, zero_mem_radialTangentCone hxBar.2, rfl⟩
        rw [sub_zero] at hmem; linarith [hu_D a hmem]
      have hnu_K₂ : -u ∈ K₂ := by
        rw [mem_convexNormalCone_iff_forall_radialTangentCone hxBar.2]
        intro b hb
        have hmem : 0 - b ∈ D := ⟨0, zero_mem_radialTangentCone hxBar.1, b, hb, rfl⟩
        rw [zero_sub] at hmem
        have h0 := hu_D (-b) hmem
        rw [inner_neg_left]; rw [inner_neg_right] at h0
        exact le_of_eq h0
      have hmem0 : u ∈ K₁ ∩ (-K₂) :=
        ⟨hu_K₁, show u ∈ -K₂ by rw [Set.mem_neg]; exact hnu_K₂⟩
      rw [hqual, Set.mem_singleton_iff] at hmem0
      exact hu_ne hmem0
    have hint_ne : (interior D).Nonempty := by
      rw [Convex.interior_nonempty_iff_affineSpan_eq_top hD_conv,
        AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ E E ⟨0, h0_D⟩,
        eq_top_iff, ← hspan_top]
      refine Submodule.span_le.mpr fun z hz ↦ Submodule.subset_span ?_
      simpa using vsub_mem_vsub hz h0_D
    have h0_int : (0 : E) ∈ interior D := by
      by_contra h0_not
      obtain ⟨fL, hfL⟩ := geometric_hahn_banach_point_open hD_conv.interior isOpen_interior h0_not
      have hfL_ge : ∀ z ∈ D, 0 ≤ fL z := fun z hz ↦ by
        have hcl : z ∈ closure (interior D) := by
          rw [hD_conv.closure_interior_eq_closure_of_nonempty_interior hint_ne]
          exact subset_closure hz
        have hsub : closure (interior D) ⊆ {y | 0 ≤ fL y} :=
          closure_minimal (fun y hy ↦ (by simpa using (hfL y hy).le : 0 ≤ fL y))
            (isClosed_le continuous_const fL.continuous)
        exact hsub hcl
      obtain ⟨y₀, hy₀⟩ := hint_ne
      have hy₀_pos : 0 < fL y₀ := by simpa using hfL y₀ hy₀
      let u : E := -(InnerProductSpace.toDual ℝ E).symm fL
      have hu_apply : ∀ z : E, ⟪u, z⟫_ℝ = -fL z := fun z ↦ by
        simp [u, InnerProductSpace.toDual_symm_apply]
      have hu_K₁ : u ∈ K₁ := by
        rw [mem_convexNormalCone_iff_forall_radialTangentCone hxBar.1]
        intro a ha
        have haD : a ∈ D := ⟨a, ha, 0, zero_mem_radialTangentCone hxBar.2, sub_zero a⟩
        rw [hu_apply]; linarith [hfL_ge a haD]
      have hnu_K₂ : -u ∈ K₂ := by
        rw [mem_convexNormalCone_iff_forall_radialTangentCone hxBar.2]
        intro b hb
        have hbD : -b ∈ D := ⟨0, zero_mem_radialTangentCone hxBar.1, b, hb, zero_sub b⟩
        have h1 := hu_apply (-b)
        rw [inner_neg_right] at h1
        rw [inner_neg_left]
        linarith [hfL_ge (-b) hbD]
      have hu0 : u ∈ K₁ ∩ (-K₂) :=
        ⟨hu_K₁, show u ∈ -K₂ by rw [Set.mem_neg]; exact hnu_K₂⟩
      rw [hqual, Set.mem_singleton_iff] at hu0
      have h0_eq : fL y₀ = 0 := by
        have := hu_apply y₀; rw [hu0, inner_zero_left] at this; linarith
      linarith
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds h0_int)
    let b := Module.finBasis ℝ E
    have hbasis_pos : ∀ i, ∃ (a b₀ : E), a ∈ TA ∧ b₀ ∈ TB ∧ b i = a - b₀ := fun i ↦ by
      let t₀ : ℝ := r / (2 * (‖b i‖ + 1))
      have ht₀ : 0 < t₀ := div_pos hr (by positivity)
      have hmem_ball : t₀ • b i ∈ Metric.ball (0 : E) r := by
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos ht₀]
        have h1 : t₀ * (2 * (‖b i‖ + 1)) = r := div_mul_cancel₀ _ (by positivity)
        nlinarith [norm_nonneg (b i)]
      obtain ⟨a₀, ha₀, b₀, hb₀, heq⟩ := interior_subset (hball hmem_ball)
      have heq' : a₀ - b₀ = t₀ • b i := heq
      refine ⟨t₀⁻¹ • a₀, t₀⁻¹ • b₀, smul_mem_radialTangentCone (inv_nonneg.mpr ht₀.le) ha₀,
        smul_mem_radialTangentCone (inv_nonneg.mpr ht₀.le) hb₀, ?_⟩
      rw [← smul_sub, heq', inv_smul_smul₀ ht₀.ne']
    have hbasis_neg : ∀ i, ∃ (a b₀ : E), a ∈ TA ∧ b₀ ∈ TB ∧ -b i = a - b₀ := fun i ↦ by
      let t₀ : ℝ := r / (2 * (‖b i‖ + 1))
      have ht₀ : 0 < t₀ := div_pos hr (by positivity)
      have hmem_ball : t₀ • (-b i) ∈ Metric.ball (0 : E) r := by
        rw [Metric.mem_ball, dist_zero_right, norm_smul, norm_neg, Real.norm_eq_abs,
          abs_of_pos ht₀]
        have h1 : t₀ * (2 * (‖b i‖ + 1)) = r := div_mul_cancel₀ _ (by positivity)
        nlinarith [norm_nonneg (b i)]
      obtain ⟨a₀, ha₀, b₀, hb₀, heq⟩ := interior_subset (hball hmem_ball)
      have heq' : a₀ - b₀ = t₀ • (-b i) := heq
      refine ⟨t₀⁻¹ • a₀, t₀⁻¹ • b₀, smul_mem_radialTangentCone (inv_nonneg.mpr ht₀.le) ha₀,
        smul_mem_radialTangentCone (inv_nonneg.mpr ht₀.le) hb₀, ?_⟩
      rw [← smul_sub, heq', inv_smul_smul₀ ht₀.ne']
    choose aPos bPos haPos_mem hbPos_mem haPos_eq using hbasis_pos
    choose aNeg bNeg haNeg_mem hbNeg_mem haNeg_eq using hbasis_neg
    let C : ℝ := ∑ i,
      ‖(b.equivFun.toContinuousLinearEquiv : E →L[ℝ] (Fin (Module.finrank ℝ E) → ℝ))‖ *
        max ‖aPos i‖ ‖aNeg i‖
    have hC_nn : 0 ≤ C := Finset.sum_nonneg fun i _ ↦ mul_nonneg (norm_nonneg _) (by positivity)
    have hdecomp : ∀ z : E, ∃ (a b₀ : E), a ∈ TA ∧ b₀ ∈ TB ∧ z = a - b₀ ∧ ‖a‖ ≤ C * ‖z‖ :=
      fun z ↦ by
        refine ⟨∑ i, if 0 ≤ b.repr z i then (b.repr z i) • aPos i else (-b.repr z i) • aNeg i,
          ∑ i, if 0 ≤ b.repr z i then (b.repr z i) • bPos i else (-b.repr z i) • bNeg i,
          ?_, ?_, ?_, ?_⟩
        · refine Finset.sum_induction _ (fun x ↦ x ∈ TA) (fun x y hx hy ↦ ?_)
            (zero_mem_radialTangentCone hxBar.1) fun i _ ↦ ?_
          · have hconv := (convex_radialTangentCone hA hxBar.1) hx hy
              (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
            have h2 := smul_mem_radialTangentCone (by norm_num : (0 : ℝ) ≤ 2) hconv
            rw [← smul_add, ← mul_smul] at h2; norm_num at h2; exact h2
          · split_ifs with hc
            · exact smul_mem_radialTangentCone hc (haPos_mem i)
            · exact smul_mem_radialTangentCone (by linarith) (haNeg_mem i)
        · refine Finset.sum_induction _ (fun x ↦ x ∈ TB) (fun x y hx hy ↦ ?_)
            (zero_mem_radialTangentCone hxBar.2) fun i _ ↦ ?_
          · have hconv := (convex_radialTangentCone hB hxBar.2) hx hy
              (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
            have h2 := smul_mem_radialTangentCone (by norm_num : (0 : ℝ) ≤ 2) hconv
            rw [← smul_add, ← mul_smul] at h2; norm_num at h2; exact h2
          · split_ifs with hc
            · exact smul_mem_radialTangentCone hc (hbPos_mem i)
            · exact smul_mem_radialTangentCone (by linarith) (hbNeg_mem i)
        · rw [← Finset.sum_sub_distrib]
          conv_lhs => rw [← b.sum_repr z]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          split_ifs with hc
          · rw [← smul_sub, ← haPos_eq i]
          · rw [← smul_sub, ← haNeg_eq i, smul_neg, neg_smul, neg_neg]
        · calc ‖∑ i, if 0 ≤ b.repr z i then (b.repr z i) • aPos i else (-b.repr z i) • aNeg i‖
              ≤ ∑ i, ‖if 0 ≤ b.repr z i then (b.repr z i) • aPos i else (-b.repr z i) • aNeg i‖ :=
                norm_sum_le _ _
            _ ≤ ∑ i,
                (‖(b.equivFun.toContinuousLinearEquiv : E →L[ℝ] (Fin (Module.finrank ℝ E) → ℝ))‖ *
                  max ‖aPos i‖ ‖aNeg i‖) * ‖z‖ := by
                refine Finset.sum_le_sum fun i _ ↦ ?_
                have hcoord_le : |b.repr z i| ≤
                    ‖(b.equivFun.toContinuousLinearEquiv :
                      E →L[ℝ] (Fin (Module.finrank ℝ E) → ℝ))‖ * ‖z‖ :=
                  (norm_le_pi_norm (b.equivFun.toContinuousLinearEquiv z) i).trans
                    ((b.equivFun.toContinuousLinearEquiv :
                      E →L[ℝ] (Fin (Module.finrank ℝ E) → ℝ)).le_opNorm z)
                split_ifs with hc
                · rw [norm_smul, Real.norm_eq_abs]
                  calc |b.repr z i| * ‖aPos i‖
                      ≤ (‖(b.equivFun.toContinuousLinearEquiv :
                          E →L[ℝ] (Fin (Module.finrank ℝ E) → ℝ))‖ * ‖z‖) *
                          max ‖aPos i‖ ‖aNeg i‖ :=
                        mul_le_mul hcoord_le (le_max_left _ _) (norm_nonneg _)
                          (mul_nonneg (norm_nonneg _) (norm_nonneg _))
                    _ = (‖(b.equivFun.toContinuousLinearEquiv :
                          E →L[ℝ] (Fin (Module.finrank ℝ E) → ℝ))‖ *
                          max ‖aPos i‖ ‖aNeg i‖) * ‖z‖ := by ring
                · rw [norm_smul, Real.norm_eq_abs, abs_neg]
                  calc |b.repr z i| * ‖aNeg i‖
                      ≤ (‖(b.equivFun.toContinuousLinearEquiv :
                          E →L[ℝ] (Fin (Module.finrank ℝ E) → ℝ))‖ * ‖z‖) *
                          max ‖aPos i‖ ‖aNeg i‖ :=
                        mul_le_mul hcoord_le (le_max_right _ _) (norm_nonneg _)
                          (mul_nonneg (norm_nonneg _) (norm_nonneg _))
                    _ = (‖(b.equivFun.toContinuousLinearEquiv :
                          E →L[ℝ] (Fin (Module.finrank ℝ E) → ℝ))‖ *
                          max ‖aPos i‖ ‖aNeg i‖) * ‖z‖ := by ring
            _ = C * ‖z‖ := (Finset.sum_mul _ _ _).symm
    have hdw_le : ⟪w, d⟫_ℝ ≤ 0 := by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      let δ : ℝ := ε / ((‖w‖ + 1) * (2 * C + 2))
      have hδ : 0 < δ := div_pos hε (by positivity)
      obtain ⟨dA, hdA_mem, hdA_dist⟩ := Metric.mem_closure_iff.mp hd_clA δ hδ
      obtain ⟨dB, hdB_mem, hdB_dist⟩ := Metric.mem_closure_iff.mp hd_clB δ hδ
      rw [dist_eq_norm] at hdA_dist hdB_dist
      obtain ⟨a, b₀, ha_mem, hb₀_mem, hdiff_eq, ha_norm⟩ := hdecomp (dB - dA)
      let c : E := dA + a
      have hc_TA : c ∈ TA := by
        have hconv := (convex_radialTangentCone hA hxBar.1) hdA_mem ha_mem
          (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
        have h2 := smul_mem_radialTangentCone (by norm_num : (0 : ℝ) ≤ 2) hconv
        rw [← smul_add, ← mul_smul] at h2; norm_num at h2; exact h2
      have hc_TB : c ∈ TB := by
        have hc_eq : c = dB + b₀ := by
          dsimp only [c]
          have ha_eq : a = dB - dA + b₀ := eq_add_of_sub_eq hdiff_eq.symm
          rw [ha_eq]; abel
        rw [hc_eq]
        have hconv := (convex_radialTangentCone hB hxBar.2) hdB_mem hb₀_mem
          (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
        have h2 := smul_mem_radialTangentCone (by norm_num : (0 : ℝ) ≤ 2) hconv
        rw [← smul_add, ← mul_smul] at h2; norm_num at h2; exact h2
      have hwc : ⟪w, c⟫_ℝ ≤ 0 := by
        obtain ⟨t₁, x₁, ht₁, hx₁, hc₁⟩ := hc_TA
        obtain ⟨t₂, x₂, ht₂, hx₂, hc₂⟩ := hc_TB
        by_cases ht10 : t₁ = 0
        · rw [hc₁, ht10, zero_smul, inner_zero_right]
        · by_cases ht20 : t₂ = 0
          · rw [hc₂, ht20, zero_smul, inner_zero_right]
          · have ht₁_pos : 0 < t₁ := lt_of_le_of_ne ht₁ (Ne.symm ht10)
            have ht₂_pos : 0 < t₂ := lt_of_le_of_ne ht₂ (Ne.symm ht20)
            let θ : ℝ := t₁ / (t₁ + t₂)
            have hθ_pos : 0 < θ := div_pos ht₁_pos (by linarith)
            have hθ_lt : θ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
            let y : E := xBar + θ • (x₁ - xBar)
            have hyA : y ∈ A := by
              have hy_eq : y = (1 - θ) • xBar + θ • x₁ := by
                dsimp only [y]; rw [sub_smul, one_smul, smul_sub]; abel
              rw [hy_eq]; exact hA hxBar.1 hx₁ (by linarith) hθ_pos.le (sub_add_cancel 1 θ)
            have hyB : y ∈ B := by
              let θ₂ : ℝ := t₂ / (t₁ + t₂)
              have hy_eq : y = (1 - θ₂) • xBar + θ₂ • x₂ := by
                have hrel : t₁ • (x₁ - xBar) = t₂ • (x₂ - xBar) := hc₁.symm.trans hc₂
                have hy1 : θ • (x₁ - xBar) = θ₂ • (x₂ - xBar) := by
                  dsimp only [θ, θ₂]
                  rw [div_eq_mul_inv, mul_comm (t₁ : ℝ), mul_smul, hrel, ← mul_smul, mul_comm,
                    ← div_eq_mul_inv]
                dsimp only [y]; rw [hy1, sub_smul, one_smul, smul_sub]; abel
              rw [hy_eq]
              exact hB hxBar.2 hx₂
                (by simp only [sub_nonneg]; exact (div_le_one (by linarith)).mpr (by linarith))
                (div_nonneg ht₂_pos.le (by linarith)) (sub_add_cancel 1 θ₂)
            have hwy : ⟪w, y - xBar⟫_ℝ ≤ 0 := hw.2 y ⟨hyA, hyB⟩
            have hc_y : c = (t₁ / θ) • (y - xBar) := by
              dsimp only [y]; rw [add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ hθ_pos.ne', hc₁]
            rw [hc_y, inner_smul_right]
            exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg ht₁_pos.le hθ_pos.le) hwy
      have hcd_norm : ‖c - d‖ ≤ (2 * C + 2) * δ := by
        have hdA_rev : ‖dA - d‖ ≤ δ := by rw [norm_sub_rev]; exact hdA_dist.le
        have hdB_rev : ‖dB - d‖ ≤ δ := by rw [norm_sub_rev]; exact hdB_dist.le
        have hdiff_norm : ‖dB - dA‖ ≤ 2 * δ := by
          have : dB - dA = (dB - d) - (dA - d) := by abel
          rw [this]; exact (norm_sub_le _ _).trans (by linarith)
        have hcd_eq : c - d = (dA - d) + a := by dsimp only [c]; abel
        rw [hcd_eq]
        calc ‖(dA - d) + a‖ ≤ ‖dA - d‖ + ‖a‖ := norm_add_le _ _
          _ ≤ δ + C * (2 * δ) := add_le_add hdA_rev (ha_norm.trans
              (mul_le_mul_of_nonneg_left hdiff_norm hC_nn))
          _ ≤ (2 * C + 2) * δ := by linarith
      have hwd_diff : ⟪w, d - c⟫_ℝ ≤ ‖w‖ * ((2 * C + 2) * δ) := by
        have hcs := real_inner_le_norm w (d - c)
        rw [norm_sub_rev] at hcs
        exact hcs.trans (mul_le_mul_of_nonneg_left hcd_norm (norm_nonneg w))
      have hsplit : ⟪w, d⟫_ℝ = ⟪w, c⟫_ℝ + ⟪w, d - c⟫_ℝ := by
        rw [← inner_add_right, add_sub_cancel]
      have hbound : ‖w‖ * ((2 * C + 2) * δ) ≤ ε := by
        dsimp only [δ]
        have hcancel : (2 * C + 2) * (ε / ((‖w‖ + 1) * (2 * C + 2))) = ε / (‖w‖ + 1) := by
          field_simp [(by positivity : 2 * C + 2 ≠ 0), (by positivity : ‖w‖ + 1 ≠ 0)]
        rw [hcancel, ← mul_div_assoc, div_le_iff₀ (by positivity)]
        nlinarith [norm_nonneg w]
      linarith
    rw [real_inner_comm] at hdw_le
    linarith
  · rintro _ ⟨u, hu, v, hv, rfl⟩
    refine ⟨hxBar, fun y hy ↦ ?_⟩
    rw [inner_add_left]
    exact add_nonpos (hu.2 y hy.1) (hv.2 y hy.2)

/-- **Counterexample to the convex normal cone intersection rule for non-convex sets**: on
`E = EuclideanSpace ℝ (Fin 2)` with the cubic curves $A = \{(t, t^3)\}$ and $B = \{(t, -t^3)\}$
intersecting at $0$, `convexNormalCone A 0 = {0}` and `convexNormalCone B 0 = {0}`, so
`convexNormalCone A 0 ∩ (-convexNormalCone B 0) = {0}`, yet `convexNormalCone (A ∩ B) 0 = Set.univ`
is strictly larger than `convexNormalCone A 0 + convexNormalCone B 0 = {0}`. -/
theorem not_convexNormalCone_inter_eq_add_nonconvex :
    ∃ (A B : Set (EuclideanSpace ℝ (Fin 2))),
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ A ∩ B ∧
      VariationalAnalysis.convexNormalCone A 0 ∩
        (-VariationalAnalysis.convexNormalCone B 0) = {0} ∧
      VariationalAnalysis.convexNormalCone (A ∩ B) 0 ≠
        VariationalAnalysis.convexNormalCone A 0 +
          VariationalAnalysis.convexNormalCone B 0 := by
  let A : Set (EuclideanSpace ℝ (Fin 2)) := {x | x.ofLp 1 = (x.ofLp 0) ^ 3}
  let B : Set (EuclideanSpace ℝ (Fin 2)) := {x | x.ofLp 1 = -(x.ofLp 0) ^ 3}
  have hNA : VariationalAnalysis.convexNormalCone A 0 = {0} := by
    ext v
    simp only [VariationalAnalysis.mem_convexNormalCone_iff, Set.mem_singleton_iff, A,
      Set.mem_ofPred_eq, WithLp.ofLp_zero, Pi.zero_apply]
    refine ⟨fun ⟨_, hv⟩ ↦ ?_, fun h ↦ by subst h; simp⟩
    have hp : ∀ t : ℝ, v.ofLp 0 * t + v.ofLp 1 * t ^ 3 ≤ 0 := fun t ↦ by
      have h1 := hv (WithLp.toLp 2 ![t, t ^ 3]) (by simp)
      have h2 : ⟪v, WithLp.toLp 2 ![t, t ^ 3] - 0⟫_ℝ = v.ofLp 0 * t + v.ofLp 1 * t ^ 3 := by
        simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; ring
      linarith
    have h1 := hp 1; have hm1 := hp (-1); have h2 := hp 2; have hm2 := hp (-2)
    norm_num at h1 hm1 h2 hm2
    ext i; fin_cases i <;> simp <;> linarith
  have hNB : VariationalAnalysis.convexNormalCone B 0 = {0} := by
    ext v
    simp only [VariationalAnalysis.mem_convexNormalCone_iff, Set.mem_singleton_iff, B,
      Set.mem_ofPred_eq, WithLp.ofLp_zero, Pi.zero_apply]
    refine ⟨fun ⟨_, hv⟩ ↦ ?_, fun h ↦ by subst h; simp⟩
    have hq : ∀ t : ℝ, v.ofLp 0 * t - v.ofLp 1 * t ^ 3 ≤ 0 := fun t ↦ by
      have h1 := hv (WithLp.toLp 2 ![t, -t ^ 3]) (by simp)
      have h2 : ⟪v, WithLp.toLp 2 ![t, -t ^ 3] - 0⟫_ℝ = v.ofLp 0 * t - v.ofLp 1 * t ^ 3 := by
        simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; ring
      linarith
    have h1 := hq 1; have hm1 := hq (-1); have h2 := hq 2; have hm2 := hq (-2)
    norm_num at h1 hm1 h2 hm2
    ext i; fin_cases i <;> simp <;> linarith
  have hAB : A ∩ B = {0} := by
    ext x
    simp only [mem_inter_iff, Set.mem_ofPred_eq, mem_singleton_iff, A, B]
    refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun h ↦ by subst h; simp⟩
    have hcube : (x.ofLp 0) ^ 3 = 0 := by linarith
    have hx0 : x.ofLp 0 = 0 := eq_zero_of_pow_eq_zero hcube
    have hx1 : x.ofLp 1 = 0 := by rw [h1, hx0]; norm_num
    ext i; fin_cases i <;> simp [hx0, hx1]
  refine ⟨A, B, ⟨by simp [A], by simp [B]⟩, ?_, ?_⟩
  · rw [hNA, hNB]; ext x; simp
  · rw [hAB, hNA, hNB]
    intro heq
    have he0 : WithLp.toLp 2 ![1, 0] ∈
        VariationalAnalysis.convexNormalCone ({0} : Set (EuclideanSpace ℝ (Fin 2))) 0 :=
      ⟨mem_singleton 0, fun y hy ↦ by rw [mem_singleton_iff.mp hy, sub_self, inner_zero_right]⟩
    rw [heq] at he0
    obtain ⟨u, hu, v, hv, huv⟩ := he0
    rw [mem_singleton_iff.mp hu, mem_singleton_iff.mp hv] at huv
    have h0 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w.ofLp 0) huv
    simp at h0

end NormalConeIntersection

end Papers.arxiv_1909_00714

end
