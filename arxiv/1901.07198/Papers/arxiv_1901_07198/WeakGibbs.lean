module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Carvalho, Sebastián A. Pérez, "A
   formula for the local metric pressure", arXiv:1901.07198, https://arxiv.org/abs/1901.07198v1.
   Original paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1901_07198.LocalPressure
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
public import Mathlib.Topology.ContinuousMap.Algebra

/-!
# Weak-Gibbs Measures, Gibbs Measures, and Corollary I (`arXiv:1901.07198v1`)

This module formalizes the weak-Gibbs and Gibbs measure definitions (equations `(1)`–`(2)`,
lines 148–163) and Section 3 (`arXiv:1901.07198v1`, Maria Carvalho & Sebastián A. Pérez), proving
Walters' finite/infinite pressure dichotomy (`W1981` §9.2) and **Corollary I**:
every `f`-invariant weak-Gibbs Borel probability measure on a compact metric space (for continuous
`f` and `φ`) is an equilibrium state for `(f, φ)`.

## Main declarations

- `Papers.arxiv_1901_07198.IsWeakGibbs`, `Papers.arxiv_1901_07198.isWeakGibbs_def`,
  `Papers.arxiv_1901_07198.isWeakGibbs_iff`,
  `Papers.arxiv_1901_07198.IsWeakGibbs.exists_real_topologicalPressure`,
  `Papers.arxiv_1901_07198.isWeakGibbs_iff_exists_real_pressure`:
  weak-Gibbs property along Bowen dynamical balls and equivalent finite-real formulation.
- `Papers.arxiv_1901_07198.IsGibbs`, `Papers.arxiv_1901_07198.isGibbs_def`,
  `Papers.arxiv_1901_07198.isGibbs_iff`,
  `Papers.arxiv_1901_07198.isGibbs_iff_exists_real_pressure`,
  `Papers.arxiv_1901_07198.isGibbs_isWeakGibbs`:
  uniform-constant Gibbs property and implication `IsGibbs → IsWeakGibbs`.
- `Papers.arxiv_1901_07198.topologicalPressure_lt_top_iff_coverEntropy_lt_top`,
  `Papers.arxiv_1901_07198.topologicalPressure_eq_top_or_forall_lt_top`: Walters' §9.2
  finite/infinite dichotomy for topological pressure on `C(X, ℝ)`.
- `Papers.arxiv_1901_07198.IsWeakGibbs.ae_hasLocalPressure`: weak-Gibbs measures satisfy
  `P_μ(x, f, φ) = P_top(f, φ)` `μ`-almost everywhere.
- `Papers.arxiv_1901_07198.isWeakGibbs_isEquilibriumState`,
  `Papers.arxiv_1901_07198.isGibbs_isEquilibriumState`: **Corollary I**.
- `Papers.arxiv_1901_07198.isGibbs_and_pressure_eq_of_bowenBall_bounds`: uniform Bowen-ball
  Gibbs bounds identify `topologicalPressure f φ Set.univ = (P : EReal)` and yield `IsGibbs` and
  `IsEquilibriumState`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:1901.07198v1`):
- Equations `\eqref{eq:Gibbs-delta}`–`\eqref{eq:Gibbs}` and lines 148–163: `IsWeakGibbs`,
  `IsGibbs`, `isWeakGibbs_iff_exists_real_pressure`, `isGibbs_iff_exists_real_pressure`,
  `isGibbs_isWeakGibbs`.
- Section 3, line 241 (`W1981` §9.2): `topologicalPressure_lt_top_iff_coverEntropy_lt_top`,
  `topologicalPressure_eq_top_or_forall_lt_top`.
-  (Corollary I, lines 165–167 and proof lines 243–258):
  `IsWeakGibbs.ae_hasLocalPressure`, `isWeakGibbs_isEquilibriumState`,
  `isGibbs_isEquilibriumState`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1901_07198

open Dynamics Filter Function MeasureTheory Set
open scoped ENNReal EReal Topology

/-! ### Section 1: Weak-Gibbs and Gibbs Measures -/

section Defs

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- A Borel probability measure `μ` is **weak-Gibbs** for `f : X → X` with respect to potential
`φ : X → ℝ` (`main.tex` lines 148–157, equations `(1)`–`(2)`) if there exist `ε₀ > 0` and a
full-measure set `Λ ⊆ X` (`μ Λᶜ = 0`) such that for every `0 < ε < ε₀` and every `x ∈ Λ`, there is
a sequence of positive constants `δ_n(ε, x) > 0` (`n ≥ 1`) satisfying `log δ_n(ε, x) / n → 0` and
`(δ n)⁻¹ ≤ μ(B_n^f(x, ε)) / exp(-P_top(f, φ) n + S_n^f φ(x)) ≤ δ n` for all `n ≥ 1`. -/
def IsWeakGibbs (f : X → X) (φ : X → ℝ) (μ : Measure X) : Prop :=
  IsProbabilityMeasure μ ∧
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ Λ : Set X, μ Λᶜ = 0 ∧
      ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀, ∀ x ∈ Λ, ∃ δ : ℕ → ℝ,
        (∀ n : ℕ, 1 ≤ n → 0 < δ n) ∧
        Tendsto (fun n : ℕ ↦ Real.log (δ n) / (n : ℝ)) atTop (𝓝 0) ∧
        ∀ n : ℕ, 1 ≤ n →
          ENNReal.ofReal (δ n)⁻¹ ≤
              μ (bowenBall f n x ε) /
                EReal.exp (-topologicalPressure f φ Set.univ * (n : EReal) +
                  ((birkhoffSum f φ n x : ℝ) : EReal)) ∧
            μ (bowenBall f n x ε) /
              EReal.exp (-topologicalPressure f φ Set.univ * (n : EReal) +
                ((birkhoffSum f φ n x : ℝ) : EReal)) ≤ ENNReal.ofReal (δ n)

/-- Definitional unfolding of `IsWeakGibbs`. -/
lemma isWeakGibbs_def (f : X → X) (φ : X → ℝ) (μ : Measure X) :
    IsWeakGibbs f φ μ =
      (IsProbabilityMeasure μ ∧
        ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ Λ : Set X, μ Λᶜ = 0 ∧
          ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀, ∀ x ∈ Λ, ∃ δ : ℕ → ℝ,
            (∀ n : ℕ, 1 ≤ n → 0 < δ n) ∧
            Tendsto (fun n : ℕ ↦ Real.log (δ n) / (n : ℝ)) atTop (𝓝 0) ∧
            ∀ n : ℕ, 1 ≤ n →
              ENNReal.ofReal (δ n)⁻¹ ≤
                  μ (bowenBall f n x ε) /
                    EReal.exp (-topologicalPressure f φ Set.univ * (n : EReal) +
                      ((birkhoffSum f φ n x : ℝ) : EReal)) ∧
                μ (bowenBall f n x ε) /
                  EReal.exp (-topologicalPressure f φ Set.univ * (n : EReal) +
                    ((birkhoffSum f φ n x : ℝ) : EReal)) ≤ ENNReal.ofReal (δ n)) := by rfl

/-- Characterization of `IsWeakGibbs`. -/
@[simp, grind =]
lemma isWeakGibbs_iff {f : X → X} {φ : X → ℝ} {μ : Measure X} :
    IsWeakGibbs f φ μ ↔
      IsProbabilityMeasure μ ∧
        ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ Λ : Set X, μ Λᶜ = 0 ∧
          ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀, ∀ x ∈ Λ, ∃ δ : ℕ → ℝ,
            (∀ n : ℕ, 1 ≤ n → 0 < δ n) ∧
            Tendsto (fun n : ℕ ↦ Real.log (δ n) / (n : ℝ)) atTop (𝓝 0) ∧
            ∀ n : ℕ, 1 ≤ n →
              ENNReal.ofReal (δ n)⁻¹ ≤
                  μ (bowenBall f n x ε) /
                    EReal.exp (-topologicalPressure f φ Set.univ * (n : EReal) +
                      ((birkhoffSum f φ n x : ℝ) : EReal)) ∧
                μ (bowenBall f n x ε) /
                  EReal.exp (-topologicalPressure f φ Set.univ * (n : EReal) +
                    ((birkhoffSum f φ n x : ℝ) : EReal)) ≤ ENNReal.ofReal (δ n) := by rfl

/-- A weak-Gibbs measure is **Gibbs** (`main.tex` line 163) if the positive constant `δ(ε) > 0`
in the dynamical-ball volume ratio bounds is independent of `n` and `x ∈ Λ`. -/
def IsGibbs (f : X → X) (φ : X → ℝ) (μ : Measure X) : Prop :=
  IsProbabilityMeasure μ ∧
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ Λ : Set X, μ Λᶜ = 0 ∧
      ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀, ∃ δ : ℝ, 0 < δ ∧
        ∀ x ∈ Λ, ∀ n : ℕ, 1 ≤ n →
          ENNReal.ofReal δ⁻¹ ≤
              μ (bowenBall f n x ε) /
                EReal.exp (-topologicalPressure f φ Set.univ * (n : EReal) +
                  ((birkhoffSum f φ n x : ℝ) : EReal)) ∧
            μ (bowenBall f n x ε) /
              EReal.exp (-topologicalPressure f φ Set.univ * (n : EReal) +
                ((birkhoffSum f φ n x : ℝ) : EReal)) ≤ ENNReal.ofReal δ

/-- Definitional unfolding of `IsGibbs`. -/
lemma isGibbs_def (f : X → X) (φ : X → ℝ) (μ : Measure X) :
    IsGibbs f φ μ =
      (IsProbabilityMeasure μ ∧
        ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ Λ : Set X, μ Λᶜ = 0 ∧
          ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀, ∃ δ : ℝ, 0 < δ ∧
            ∀ x ∈ Λ, ∀ n : ℕ, 1 ≤ n →
              ENNReal.ofReal δ⁻¹ ≤
                  μ (bowenBall f n x ε) /
                    EReal.exp (-topologicalPressure f φ Set.univ * (n : EReal) +
                      ((birkhoffSum f φ n x : ℝ) : EReal)) ∧
                μ (bowenBall f n x ε) /
                  EReal.exp (-topologicalPressure f φ Set.univ * (n : EReal) +
                    ((birkhoffSum f φ n x : ℝ) : EReal)) ≤ ENNReal.ofReal δ) := by rfl

/-- Characterization of `IsGibbs`. -/
@[simp, grind =]
lemma isGibbs_iff {f : X → X} {φ : X → ℝ} {μ : Measure X} :
    IsGibbs f φ μ ↔
      IsProbabilityMeasure μ ∧
        ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ Λ : Set X, μ Λᶜ = 0 ∧
          ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀, ∃ δ : ℝ, 0 < δ ∧
            ∀ x ∈ Λ, ∀ n : ℕ, 1 ≤ n →
              ENNReal.ofReal δ⁻¹ ≤
                  μ (bowenBall f n x ε) /
                    EReal.exp (-topologicalPressure f φ Set.univ * (n : EReal) +
                      ((birkhoffSum f φ n x : ℝ) : EReal)) ∧
                μ (bowenBall f n x ε) /
                  EReal.exp (-topologicalPressure f φ Set.univ * (n : EReal) +
                    ((birkhoffSum f φ n x : ℝ) : EReal)) ≤ ENNReal.ofReal δ := by rfl

/-- Every Gibbs measure is weak-Gibbs. -/
theorem isGibbs_isWeakGibbs {f : X → X} {φ : X → ℝ} {μ : Measure X} (h : IsGibbs f φ μ) :
    IsWeakGibbs f φ μ := by
  rw [isGibbs_iff] at h
  rw [isWeakGibbs_iff]
  rcases h with ⟨hprob, ε₀, hε₀, Λ, hΛ, hbound⟩
  refine ⟨hprob, ε₀, hε₀, Λ, hΛ, fun ε hε x hx ↦ ?_⟩
  obtain ⟨δ, hδ, hδ_bound⟩ := hbound ε hε
  refine ⟨fun _ ↦ δ, fun _ _ ↦ hδ, ?_, hδ_bound x hx⟩
  simpa using tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

omit [PseudoMetricSpace X] in
private lemma nonempty_of_measure_compl_eq_zero {μ : Measure X} [IsProbabilityMeasure μ]
    {Λ : Set X} (hΛ : μ Λᶜ = 0) : Λ.Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  rw [h, Set.compl_empty, measure_univ] at hΛ
  exact one_ne_zero hΛ

/-- The weak-Gibbs inequalities force `topologicalPressure f φ Set.univ` to be a finite real
number `(P : EReal)` (ruling out both `⊤` and `⊥`). -/
theorem IsWeakGibbs.exists_real_topologicalPressure {f : X → X} {φ : X → ℝ} {μ : Measure X}
    (hwg : IsWeakGibbs f φ μ) :
    ∃ P : ℝ, topologicalPressure f φ Set.univ = (P : EReal) := by
  rw [isWeakGibbs_iff] at hwg
  rcases hwg with ⟨hprob, ε₀, hε₀, Λ, hΛ, hbound⟩
  obtain ⟨x₀, hx₀⟩ := nonempty_of_measure_compl_eq_zero hΛ
  obtain ⟨δ, hδ_pos, _, hδ_bound⟩ := hbound (ε₀ / 2) ⟨half_pos hε₀, half_lt_self hε₀⟩ x₀ hx₀
  have h1 := hδ_bound 1 le_rfl
  have hlow_pos : 0 < ENNReal.ofReal (δ 1)⁻¹ :=
    ENNReal.ofReal_pos.mpr (inv_pos.mpr (hδ_pos 1 le_rfl))
  cases hP : topologicalPressure f φ Set.univ with
  | top =>
    rw [hP] at h1
    have hexp :
        EReal.exp (-(⊤ : EReal) * ((1 : ℕ) : EReal) + ((birkhoffSum f φ 1 x₀ : ℝ) : EReal)) =
          0 := by
      simp
    rw [hexp] at h1
    rcases eq_or_ne (μ (bowenBall f 1 x₀ (ε₀ / 2))) 0 with h0 | hne
    · rw [h0, ENNReal.zero_div] at h1
      exact absurd h1.1 (not_le_of_gt hlow_pos)
    · rw [ENNReal.div_zero hne] at h1
      exact absurd (top_le_iff.mp h1.2) ENNReal.ofReal_ne_top
  | bot =>
    rw [hP] at h1
    have hexp :
        EReal.exp (-(⊥ : EReal) * ((1 : ℕ) : EReal) + ((birkhoffSum f φ 1 x₀ : ℝ) : EReal)) =
          ⊤ := by
      simp
    rw [hexp, ENNReal.div_top] at h1
    exact absurd h1.1 (not_le_of_gt hlow_pos)
  | coe P => exact ⟨P, rfl⟩

omit [PseudoMetricSpace X] in
private lemma ennreal_gibbs_ratio_iff {μ : Measure X} [IsProbabilityMeasure μ] {s : Set X}
    {P b d : ℝ} {n : ℕ} (hd : 0 < d) :
    (ENNReal.ofReal d⁻¹ ≤ μ s / EReal.exp (-(P : EReal) * (n : EReal) + (b : EReal)) ∧
        μ s / EReal.exp (-(P : EReal) * (n : EReal) + (b : EReal)) ≤ ENNReal.ofReal d) ↔
      (d⁻¹ ≤ μ.real s / Real.exp (-P * (n : ℝ) + b) ∧
        μ.real s / Real.exp (-P * (n : ℝ) + b) ≤ d) := by
  have hexp_eq : EReal.exp (-(P : EReal) * (n : EReal) + (b : EReal)) =
      ENNReal.ofReal (Real.exp (-P * (n : ℝ) + b)) := by
    rw [← EReal.coe_neg, ← EReal.coe_natCast, ← EReal.coe_mul, ← EReal.coe_add, EReal.exp_coe]
  have hμ_eq : μ s = ENNReal.ofReal (μ.real s) := by
    rw [Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top μ s)]
  rw [hexp_eq, hμ_eq, ← ENNReal.ofReal_div_of_pos (Real.exp_pos _),
    ENNReal.ofReal_le_ofReal_iff (div_nonneg measureReal_nonneg (Real.exp_pos _).le),
    ENNReal.ofReal_le_ofReal_iff hd.le]

/-- Equivalence between `IsWeakGibbs` and the real-valued dynamical-ball formulation with finite
real pressure `topologicalPressure f φ Set.univ = (P : EReal)`. -/
theorem isWeakGibbs_iff_exists_real_pressure {f : X → X} {φ : X → ℝ} {μ : Measure X} :
    IsWeakGibbs f φ μ ↔
      IsProbabilityMeasure μ ∧
        ∃ P : ℝ, topologicalPressure f φ Set.univ = (P : EReal) ∧
          ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ Λ : Set X, μ Λᶜ = 0 ∧
            ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀, ∀ x ∈ Λ, ∃ δ : ℕ → ℝ,
              (∀ n : ℕ, 1 ≤ n → 0 < δ n) ∧
              Tendsto (fun n : ℕ ↦ Real.log (δ n) / (n : ℝ)) atTop (𝓝 0) ∧
              ∀ n : ℕ, 1 ≤ n →
                (δ n)⁻¹ ≤
                    μ.real (bowenBall f n x ε) /
                      Real.exp (-P * (n : ℝ) + birkhoffSum f φ n x) ∧
                  μ.real (bowenBall f n x ε) /
                    Real.exp (-P * (n : ℝ) + birkhoffSum f φ n x) ≤ δ n := by
  constructor
  · intro hwg
    obtain ⟨P, hP⟩ := hwg.exists_real_topologicalPressure
    rw [isWeakGibbs_iff] at hwg
    rcases hwg with ⟨hprob, ε₀, hε₀, Λ, hΛ, hbound⟩
    refine ⟨hprob, P, hP, ε₀, hε₀, Λ, hΛ, fun ε hε x hx ↦ ?_⟩
    obtain ⟨δ, hδ_pos, hδ_lim, hδ_b⟩ := hbound ε hε x hx
    refine ⟨δ, hδ_pos, hδ_lim, fun n hn ↦ ?_⟩
    have h := hδ_b n hn
    rw [hP] at h
    exact (ennreal_gibbs_ratio_iff (hδ_pos n hn)).mp h
  · rintro ⟨hprob, P, hP, ε₀, hε₀, Λ, hΛ, hbound⟩
    rw [isWeakGibbs_iff]
    refine ⟨hprob, ε₀, hε₀, Λ, hΛ, fun ε hε x hx ↦ ?_⟩
    obtain ⟨δ, hδ_pos, hδ_lim, hδ_b⟩ := hbound ε hε x hx
    refine ⟨δ, hδ_pos, hδ_lim, fun n hn ↦ ?_⟩
    rw [hP]
    exact (ennreal_gibbs_ratio_iff (hδ_pos n hn)).mpr (hδ_b n hn)

/-- Equivalence between `IsGibbs` and the real-valued uniform dynamical-ball formulation with
finite real pressure `topologicalPressure f φ Set.univ = (P : EReal)`. -/
theorem isGibbs_iff_exists_real_pressure {f : X → X} {φ : X → ℝ} {μ : Measure X} :
    IsGibbs f φ μ ↔
      IsProbabilityMeasure μ ∧
        ∃ P : ℝ, topologicalPressure f φ Set.univ = (P : EReal) ∧
          ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ Λ : Set X, μ Λᶜ = 0 ∧
            ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀, ∃ δ : ℝ, 0 < δ ∧
              ∀ x ∈ Λ, ∀ n : ℕ, 1 ≤ n →
                δ⁻¹ ≤
                    μ.real (bowenBall f n x ε) /
                      Real.exp (-P * (n : ℝ) + birkhoffSum f φ n x) ∧
                  μ.real (bowenBall f n x ε) /
                    Real.exp (-P * (n : ℝ) + birkhoffSum f φ n x) ≤ δ := by
  constructor
  · intro hg
    obtain ⟨P, hP⟩ := (isGibbs_isWeakGibbs hg).exists_real_topologicalPressure
    rw [isGibbs_iff] at hg
    rcases hg with ⟨hprob, ε₀, hε₀, Λ, hΛ, hbound⟩
    refine ⟨hprob, P, hP, ε₀, hε₀, Λ, hΛ, fun ε hε ↦ ?_⟩
    obtain ⟨δ, hδ_pos, hδ_b⟩ := hbound ε hε
    refine ⟨δ, hδ_pos, fun x hx n hn ↦ ?_⟩
    have h := hδ_b x hx n hn
    rw [hP] at h
    exact (ennreal_gibbs_ratio_iff hδ_pos).mp h
  · rintro ⟨hprob, P, hP, ε₀, hε₀, Λ, hΛ, hbound⟩
    rw [isGibbs_iff]
    refine ⟨hprob, ε₀, hε₀, Λ, hΛ, fun ε hε ↦ ?_⟩
    obtain ⟨δ, hδ_pos, hδ_b⟩ := hbound ε hε
    refine ⟨δ, hδ_pos, fun x hx n hn ↦ ?_⟩
    rw [hP]
    exact (ennreal_gibbs_ratio_iff hδ_pos).mpr (hδ_b x hx n hn)

end Defs

/-! ### Section 2: Walters' Finite/Infinite Pressure Dichotomy -/

section PressureDichotomy

variable {X : Type*} [MetricSpace X] [CompactSpace X]

private lemma exists_abs_le_of_continuous {φ : X → ℝ} (hφ : Continuous φ) :
    ∃ M : ℝ, ∀ x : X, |φ x| ≤ M := by
  rcases isEmpty_or_nonempty X with hX | _
  · exact ⟨0, fun x ↦ isEmptyElim x⟩
  · obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp (isCompact_univ.image hφ).isBounded
    exact ⟨M, fun x ↦ by
      simpa [Real.norm_eq_abs] using hM (φ x) (mem_image_of_mem φ (Set.mem_univ x))⟩

/-- On a compact metric space, topological pressure of any continuous potential `φ` is finite if
and only if topological entropy is finite (`W1981` §9.2). -/
theorem topologicalPressure_lt_top_iff_coverEntropy_lt_top (f : X → X) {φ : X → ℝ}
    (hφ : Continuous φ) :
    topologicalPressure f φ (Set.univ : Set X) < ⊤ ↔ coverEntropy f (Set.univ : Set X) < ⊤ := by
  obtain ⟨M, hM⟩ := exists_abs_le_of_continuous hφ
  constructor
  · intro hP
    have hle := coverEntropy_sub_le_topologicalPressure (mapsTo_univ f _) (fun x _ ↦ hM x)
    rcases eq_top_or_lt_top (coverEntropy f (Set.univ : Set X)) with htop | hlt
    · rw [htop, EReal.top_sub_coe] at hle
      exact absurd (top_le_iff.mp hle) hP.ne
    · exact hlt
  · intro hent
    exact (topologicalPressure_ne_top_of_coverEntropy_lt_top (mapsTo_univ f _) hent
      (fun x _ ↦ hM x)).lt_top

/-- **Walters' Dichotomy (`W1981` §9.2)**: for a continuous map on a compact nonempty metric space,
either `topologicalPressure f φ Set.univ = ⊤` for every continuous `φ : C(X, ℝ)` or
`topologicalPressure f φ Set.univ` takes a finite real value `(P : EReal)` for every `φ`. -/
theorem topologicalPressure_eq_top_or_forall_lt_top [Nonempty X] (f : X → X) :
    (∀ φ : C(X, ℝ), topologicalPressure f φ (Set.univ : Set X) = ⊤) ∨
      (∀ φ : C(X, ℝ), ∃ P : ℝ, topologicalPressure f φ (Set.univ : Set X) = (P : EReal)) := by
  rcases eq_top_or_lt_top (coverEntropy f (Set.univ : Set X)) with htop | hlt
  · left; intro φ
    exact topologicalPressure_eq_top_of_coverEntropy_eq_top φ.continuous htop
  · right; intro φ
    obtain ⟨M, hM⟩ := exists_abs_le_of_continuous φ.continuous
    have hP_ne_bot := topologicalPressure_ne_bot_of_mapsTo Set.univ_nonempty (mapsTo_univ f _)
      (fun x _ ↦ hM x)
    have hP_ne_top := topologicalPressure_ne_top_of_coverEntropy_lt_top (mapsTo_univ f _)
      hlt (fun x _ ↦ hM x)
    exact ⟨(topologicalPressure f φ Set.univ).toReal,
      (EReal.coe_toReal hP_ne_top hP_ne_bot).symm⟩

end PressureDichotomy

/-! ### Section 3: Weak-Gibbs Measures Are Equilibrium States -/

section CorollaryI

private lemma tendsto_scalePressureTerm_of_weakGibbs {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] {f : X → X} {φ : X → ℝ} {μ : Measure X} [IsProbabilityMeasure μ]
    {P : ℝ} {x : X} {ε : ℝ} {δ : ℕ → ℝ} (hδ_pos : ∀ n : ℕ, 1 ≤ n → 0 < δ n)
    (hδ_lim : Tendsto (fun n : ℕ ↦ Real.log (δ n) / (n : ℝ)) atTop (𝓝 0))
    (hbound : ∀ n : ℕ, 1 ≤ n →
      (δ n)⁻¹ ≤
          μ.real (bowenBall f n x ε) / Real.exp (-P * (n : ℝ) + birkhoffSum f φ n x) ∧
        μ.real (bowenBall f n x ε) / Real.exp (-P * (n : ℝ) + birkhoffSum f φ n x) ≤ δ n) :
    Tendsto (fun n : ℕ ↦
        (ENNReal.log (μ (bowenBall f n x ε))⁻¹ + ((birkhoffSum f φ n x : ℝ) : EReal)) /
          (n : EReal))
      atTop (𝓝 (P : EReal)) := by
  have hreal_pos : ∀ n : ℕ, 1 ≤ n → 0 < μ.real (bowenBall f n x ε) := fun n hn ↦ by
    have hexp_pos : 0 < Real.exp (-P * (n : ℝ) + birkhoffSum f φ n x) := Real.exp_pos _
    have hdiv_pos : 0 < μ.real (bowenBall f n x ε) /
        Real.exp (-P * (n : ℝ) + birkhoffSum f φ n x) :=
      lt_of_lt_of_le (inv_pos.mpr (hδ_pos n hn)) (hbound n hn).1
    exact (div_pos_iff_of_pos_right hexp_pos).mp hdiv_pos
  have hμ_pos : ∀ n : ℕ, 1 ≤ n → 0 < μ (bowenBall f n x ε) := fun n hn ↦
    (ENNReal.toReal_pos_iff.mp (hreal_pos n hn)).1
  have hreal_tendsto : Tendsto (fun n : ℕ ↦
      (-Real.log (μ.real (bowenBall f n x ε)) + birkhoffSum f φ n x) / (n : ℝ)) atTop (𝓝 P) := by
    have hlow : Tendsto (fun n : ℕ ↦ P - Real.log (δ n) / (n : ℝ)) atTop (𝓝 P) := by
      simpa using tendsto_const_nhds.sub hδ_lim
    have hhigh : Tendsto (fun n : ℕ ↦ P + Real.log (δ n) / (n : ℝ)) atTop (𝓝 P) := by
      simpa using tendsto_const_nhds.add hδ_lim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh
      ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
      ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hlog_le : Real.log (μ.real (bowenBall f n x ε)) -
          (-P * (n : ℝ) + birkhoffSum f φ n x) ≤ Real.log (δ n) := by
        have hdiv := Real.log_le_log (div_pos (hreal_pos n hn) (Real.exp_pos _)) (hbound n hn).2
        rwa [Real.log_div (hreal_pos n hn).ne' (Real.exp_pos _).ne', Real.log_exp] at hdiv
      have hnum : P * (n : ℝ) - Real.log (δ n) ≤
          -Real.log (μ.real (bowenBall f n x ε)) + birkhoffSum f φ n x := by
        linarith [hlog_le]
      calc P - Real.log (δ n) / (n : ℝ)
          = (P * (n : ℝ) - Real.log (δ n)) / (n : ℝ) := by field_simp [hn_pos.ne']
        _ ≤ (-Real.log (μ.real (bowenBall f n x ε)) + birkhoffSum f φ n x) / (n : ℝ) :=
            div_le_div_of_nonneg_right hnum hn_pos.le
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hlog_ge : -Real.log (δ n) ≤
          Real.log (μ.real (bowenBall f n x ε)) - (-P * (n : ℝ) + birkhoffSum f φ n x) := by
        have hdiv := Real.log_le_log (inv_pos.mpr (hδ_pos n hn)) (hbound n hn).1
        rwa [Real.log_inv, Real.log_div (hreal_pos n hn).ne' (Real.exp_pos _).ne',
          Real.log_exp] at hdiv
      have hnum : -Real.log (μ.real (bowenBall f n x ε)) + birkhoffSum f φ n x ≤
          P * (n : ℝ) + Real.log (δ n) := by
        linarith [hlog_ge]
      calc (-Real.log (μ.real (bowenBall f n x ε)) + birkhoffSum f φ n x) / (n : ℝ)
          ≤ (P * (n : ℝ) + Real.log (δ n)) / (n : ℝ) :=
            div_le_div_of_nonneg_right hnum hn_pos.le
        _ = P + Real.log (δ n) / (n : ℝ) := by field_simp [hn_pos.ne']
  refine ((continuous_coe_real_ereal.tendsto P).comp hreal_tendsto).congr'
    ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
  dsimp only [Function.comp_apply]
  have hlog : ENNReal.log (μ (bowenBall f n x ε))⁻¹ =
      ((-Real.log (μ.real (bowenBall f n x ε)) : ℝ) : EReal) := by
    rw [ENNReal.log_pos_real (ENNReal.inv_ne_zero.mpr (measure_ne_top μ _))
      (ENNReal.inv_ne_top.mpr (hμ_pos n hn).ne'), ENNReal.toReal_inv, ← Measure.real_def,
      Real.log_inv]
  rw [hlog, ← EReal.coe_add, ← EReal.coe_natCast, ← EReal.coe_div]

/-- Every weak-Gibbs measure for `(f, φ)` has local metric pressure equal to
`topologicalPressure f φ Set.univ` almost everywhere. -/
theorem IsWeakGibbs.ae_hasLocalPressure {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    {f : X → X} {φ : X → ℝ} {μ : Measure X} (hwg : IsWeakGibbs f φ μ) :
    ∀ᵐ x ∂μ, HasLocalPressure f φ μ x (topologicalPressure f φ Set.univ) := by
  rw [isWeakGibbs_iff_exists_real_pressure] at hwg
  rcases hwg with ⟨_, P, hP, ε₀, hε₀, Λ, hΛ, hbound⟩
  have hΛ_ae : ∀ᵐ x ∂μ, x ∈ Λ := ae_iff.mpr hΛ
  filter_upwards [hΛ_ae] with x hx
  have hscale : ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀,
      localLowerScalePressure f φ μ x ε = (P : EReal) ∧
        localUpperScalePressure f φ μ x ε = (P : EReal) := fun ε hε ↦ by
    obtain ⟨δ, hδ_pos, hδ_lim, hδ_bound⟩ := hbound ε hε x hx
    have ht := tendsto_scalePressureTerm_of_weakGibbs hδ_pos hδ_lim hδ_bound
    rw [localLowerScalePressure_def, localUpperScalePressure_def]
    exact ⟨ht.liminf_eq, ht.limsup_eq⟩
  have hlow : localLowerPressure f φ μ x = (P : EReal) := by
    refine le_antisymm ?_ ?_
    · rw [localLowerPressure_def]
      refine iSup₂_le fun ε hε ↦ ?_
      exact (localLowerScalePressure_anti_radius f φ μ x (min_le_left ε (ε₀ / 2))).trans_eq
        (hscale (min ε (ε₀ / 2)) ⟨lt_min hε (half_pos hε₀),
          (min_le_right _ _).trans_lt (half_lt_self hε₀)⟩).1
    · rw [← (hscale (ε₀ / 2) ⟨half_pos hε₀, half_lt_self hε₀⟩).1]
      exact localLowerScalePressure_le_localLowerPressure f φ μ x (half_pos hε₀)
  have hup : localUpperPressure f φ μ x = (P : EReal) := by
    refine le_antisymm ?_ ?_
    · rw [localUpperPressure_def]
      refine iSup₂_le fun ε hε ↦ ?_
      exact (localUpperScalePressure_anti_radius f φ μ x (min_le_left ε (ε₀ / 2))).trans_eq
        (hscale (min ε (ε₀ / 2)) ⟨lt_min hε (half_pos hε₀),
          (min_le_right _ _).trans_lt (half_lt_self hε₀)⟩).2
    · rw [← (hscale (ε₀ / 2) ⟨half_pos hε₀, half_lt_self hε₀⟩).2]
      exact localUpperScalePressure_le_localUpperPressure f φ μ x (half_pos hε₀)
  rw [hP, hasLocalPressure_iff]
  exact ⟨hlow, hup⟩

/-- **Corollary I**: for a continuous transformation `f` and continuous potential
`φ` on a compact Borel metric space `(X, d)`, every `f`-invariant weak-Gibbs Borel probability
measure `μ` for `(f, φ)` is an equilibrium state for `(f, φ)` (generalizing the source statement by
dropping `coverEntropy f Set.univ < ⊤` and non-atomicity). -/
theorem isWeakGibbs_isEquilibriumState {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {f : X → X} (hf : Continuous f)
    {φ : X → ℝ} (hφ : Continuous φ) {μ : Measure X} (hmp : MeasurePreserving f μ μ)
    (hwg : IsWeakGibbs f φ μ) :
    IsEquilibriumState f φ μ := by
  have hloc_ae := hwg.ae_hasLocalPressure
  obtain ⟨P, hP⟩ := hwg.exists_real_topologicalPressure
  have hprob : IsProbabilityMeasure μ := (isWeakGibbs_iff.mp hwg).1
  have hP_lt : topologicalPressure f φ (Set.univ : Set X) < ⊤ := hP ▸ EReal.coe_lt_top P
  have hent_lt : coverEntropy f (Set.univ : Set X) < ⊤ :=
    (topologicalPressure_lt_top_iff_coverEntropy_lt_top f hφ).mp hP_lt
  obtain ⟨_, _, _, hint_eq, _⟩ := lemma_2_1 hf hmp hφ hP_lt
  have htoReal_ae : ∀ᵐ x ∂μ, (localPressure f φ μ x).toReal = P := by
    filter_upwards [hloc_ae] with x hx
    rw [hasLocalPressure_iff] at hx
    rw [localPressure_def, hx.2, hP, EReal.toReal_coe]
  have hfe_real : (kolmogorovSinaiEntropy f μ).toReal + ∫ x, φ x ∂μ = P := by
    rw [← hint_eq, integral_congr_ae htoReal_ae, integral_const, probReal_univ, one_smul]
  have hne : Nonempty X := by
    by_contra h; rw [not_nonempty_iff] at h
    have hu := measure_univ (μ := μ); rw [Set.univ_eq_empty_iff.mpr h, measure_empty] at hu
    exact zero_ne_one hu
  rw [isEquilibriumState_iff_freeEnergy_eq_topologicalPressure hf hφ hent_lt μ]
  refine ⟨hprob, hmp, ?_⟩
  have hks_ne_top : kolmogorovSinaiEntropy f μ ≠ ⊤ := by
    intro htop
    have hle := freeEnergy_le_topologicalPressure hf hφ hmp
    rw [freeEnergy_of_kolmogorovSinaiEntropy_eq_top htop] at hle
    exact hP_lt.not_ge hle
  rw [freeEnergy_eq_coe_measureFreeEnergy hks_ne_top, measureFreeEnergy_def, hfe_real, hP]

/-- Corollary I for Gibbs measures: every `f`-invariant Gibbs Borel probability measure for
continuous `(f, φ)` on a compact Borel metric space is an equilibrium state for `(f, φ)`. -/
theorem isGibbs_isEquilibriumState {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {f : X → X} (hf : Continuous f)
    {φ : X → ℝ} (hφ : Continuous φ) {μ : Measure X} (hmp : MeasurePreserving f μ μ)
    (hg : IsGibbs f φ μ) :
    IsEquilibriumState f φ μ :=
  isWeakGibbs_isEquilibriumState hf hφ hmp (isGibbs_isWeakGibbs hg)

/-- **Uniform Bowen-Ball Gibbs Criterion**: if `μ` is an `f`-invariant Borel probability measure on
a compact Borel metric space `(X, d)` for continuous `f` and `φ`, and `P : ℝ`, `ε₀ > 0` satisfy
uniform dynamical-ball bounds `δ⁻¹ ≤ μ.real (bowenBall f n x ε) / exp(-P n + S_n^f φ(x)) ≤ δ` for
all `ε ∈ Ioo 0 ε₀`, `x ∈ X`, and `1 ≤ n`, then `topologicalPressure f φ Set.univ = (P : EReal)` and
`μ` is Gibbs, weak-Gibbs, and an equilibrium state for `(f, φ)`. -/
theorem isGibbs_and_pressure_eq_of_bowenBall_bounds {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {f : X → X} (hf : Continuous f) {φ : X → ℝ}
    (hφ : Continuous φ) {μ : Measure X} [IsProbabilityMeasure μ] (hmp : MeasurePreserving f μ μ)
    {P ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hbounds : ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀, ∃ δ : ℝ, 0 < δ ∧
      ∀ (x : X) {n : ℕ}, 1 ≤ n →
        δ⁻¹ ≤ μ.real (bowenBall f n x ε) / Real.exp (-P * (n : ℝ) + birkhoffSum f φ n x) ∧
          μ.real (bowenBall f n x ε) / Real.exp (-P * (n : ℝ) + birkhoffSum f φ n x) ≤ δ) :
    topologicalPressure f φ (Set.univ : Set X) = (P : EReal) ∧
      IsGibbs f φ μ ∧ IsWeakGibbs f φ μ ∧ IsEquilibriumState f φ μ := by
  have hP_le : topologicalPressure f φ (Set.univ : Set X) ≤ (P : EReal) := by
    rw [topologicalPressure_def]
    refine iSup₂_le fun U hU ↦ ?_
    obtain ⟨ε₁, hε₁, hU_sub⟩ := Metric.mem_uniformity_dist.mp hU
    set ε := min ε₁ ε₀
    have hε_pos : 0 < ε := lt_min hε₁ hε₀
    obtain ⟨δ, hδ_pos, hδ⟩ := hbounds (ε / 2) ⟨half_pos hε_pos,
      (half_lt_self hε_pos).trans_le (min_le_right _ _)⟩
    rw [netPressureEntourage_def]
    have hpart : ∀ n : ℕ, 1 ≤ n →
        netPartitionSum f φ Set.univ U n ≤ ENNReal.ofReal (δ * Real.exp (P * (n : ℝ))) := by
      intro n hn
      rw [netPartitionSum_def]
      refine iSup₂_le fun s hs ↦ ?_
      have hsub_ball : ∀ x : X, bowenBall f n x (ε / 2) ⊆ (dynEntourage f U n).inv.ball x :=
        fun x z hz ↦ mem_dynEntourage.mpr fun k hk ↦ hU_sub <| by
          rw [dist_comm]
          exact (mem_bowenBall_iff.mp hz k hk).trans ((half_lt_self hε_pos).trans_le
            (min_le_left _ _))
      have hdisj : (s : Set X).PairwiseDisjoint fun x ↦ bowenBall f n x (ε / 2) :=
        fun x hx y hy hxy ↦ (hs.2 hx hy hxy).mono (hsub_ball x) (hsub_ball y)
      have hmeas_ball : ∀ x : X, MeasurableSet (bowenBall f n x (ε / 2)) := fun x ↦ by
        have heq : bowenBall f n x (ε / 2) =
            ⋂ k : ℕ, ⋂ (_ : k < n), (f^[k]) ⁻¹' Metric.ball (f^[k] x) (ε / 2) := by
          ext y
          simp [mem_bowenBall_iff, Metric.mem_ball]
        rw [heq]
        exact MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun _ ↦
          (Metric.isOpen_ball.preimage (hf.iterate k)).measurableSet
      have hmeas_sum : ∑ x ∈ s, μ (bowenBall f n x (ε / 2)) ≤ 1 := by
        rw [← measure_biUnion_finset hdisj (fun x _ ↦ hmeas_ball x)]
        exact (measure_mono (Set.subset_univ _)).trans_eq measure_univ
      have hreal_sum : ∑ x ∈ s, μ.real (bowenBall f n x (ε / 2)) ≤ 1 := by
        have hle := ENNReal.toReal_mono ENNReal.one_ne_top hmeas_sum
        rwa [ENNReal.toReal_one, ENNReal.toReal_sum (fun x _ ↦ measure_ne_top μ _)] at hle
      have hexp_sum : ∑ x ∈ s, Real.exp (birkhoffSum f φ n x) ≤ δ * Real.exp (P * (n : ℝ)) := by
        have hterm : ∀ x ∈ s,
            δ⁻¹ * Real.exp (-P * (n : ℝ)) * Real.exp (birkhoffSum f φ n x) ≤
              μ.real (bowenBall f n x (ε / 2)) := fun x _ ↦ by
          have hlow := (hδ x hn).1
          have hexp_pos := Real.exp_pos (-P * (n : ℝ) + birkhoffSum f φ n x)
          have hmul := (le_div_iff₀ hexp_pos).mp hlow
          rwa [Real.exp_add, ← mul_assoc] at hmul
        have hsum_le := (Finset.sum_le_sum hterm).trans hreal_sum
        rw [← Finset.mul_sum] at hsum_le
        have hpos_fac : 0 < δ⁻¹ * Real.exp (-P * (n : ℝ)) :=
          mul_pos (inv_pos.mpr hδ_pos) (Real.exp_pos _)
        have hdiv := (le_div_iff₀' hpos_fac).mpr hsum_le
        rwa [div_eq_mul_inv, mul_inv_rev, inv_inv, ← Real.exp_neg, neg_mul, neg_neg, one_mul,
          mul_comm] at hdiv
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ (Real.exp_pos _).le)]
      exact ENNReal.ofReal_le_ofReal hexp_sum
    have hle_lim : ExpGrowth.expGrowthSup (netPartitionSum f φ Set.univ U) ≤
        ExpGrowth.expGrowthSup (fun n : ℕ ↦ ENNReal.ofReal (δ * Real.exp (P * (n : ℝ)))) := by
      refine limsup_le_limsup ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
      exact EReal.monotone_div_right_of_nonneg n.cast_nonneg' (ENNReal.log_le_log (hpart n hn))
    refine hle_lim.trans ?_
    have hlim_P : Tendsto (fun n : ℕ ↦
        ENNReal.log (ENNReal.ofReal (δ * Real.exp (P * (n : ℝ)))) / (n : EReal))
        atTop (𝓝 (P : EReal)) := by
      have hreal_t : Tendsto (fun n : ℕ ↦ (Real.log δ + P * (n : ℝ)) / (n : ℝ)) atTop (𝓝 P) := by
        have h1 : Tendsto (fun n : ℕ ↦ Real.log δ / (n : ℝ) + P) atTop (𝓝 (0 + P)) :=
          (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).add tendsto_const_nhds
        rw [zero_add] at h1
        refine h1.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hn0]
      refine ((continuous_coe_real_ereal.tendsto P).comp hreal_t).congr'
        ((eventually_ge_atTop 1).mono fun n _ ↦ ?_)
      dsimp only [Function.comp_apply]
      have hpos_arg : 0 < δ * Real.exp (P * (n : ℝ)) := mul_pos hδ_pos (Real.exp_pos _)
      rw [ENNReal.log_ofReal_of_pos hpos_arg, Real.log_mul hδ_pos.ne' (Real.exp_pos _).ne',
        Real.log_exp, ← EReal.coe_natCast, ← EReal.coe_div]
    exact hlim_P.limsup_eq.le
  have hP_lt : topologicalPressure f φ (Set.univ : Set X) < ⊤ :=
    hP_le.trans_lt (EReal.coe_lt_top P)
  obtain ⟨_, _, _, hint_eq, _⟩ := lemma_2_1 hf hmp hφ hP_lt
  have hloc_all : ∀ x : X, HasLocalPressure f φ μ x (P : EReal) := fun x ↦ by
    have hscale : ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀,
        localLowerScalePressure f φ μ x ε = (P : EReal) ∧
          localUpperScalePressure f φ μ x ε = (P : EReal) := fun ε hε ↦ by
      obtain ⟨δ, hδ_pos, hδ_b⟩ := hbounds ε hε
      have hlim0 : Tendsto (fun n : ℕ ↦ Real.log δ / (n : ℝ)) atTop (𝓝 0) := by
        simpa using tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have ht := tendsto_scalePressureTerm_of_weakGibbs (δ := fun _ ↦ δ) (fun _ _ ↦ hδ_pos) hlim0
        (fun n hn ↦ hδ_b x hn)
      rw [localLowerScalePressure_def, localUpperScalePressure_def]
      exact ⟨ht.liminf_eq, ht.limsup_eq⟩
    rw [hasLocalPressure_iff]
    refine ⟨le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩
    · rw [localLowerPressure_def]; refine iSup₂_le fun ε hε ↦ ?_
      exact (localLowerScalePressure_anti_radius f φ μ x (min_le_left ε (ε₀ / 2))).trans_eq
        (hscale (min ε (ε₀ / 2)) ⟨lt_min hε (half_pos hε₀),
          (min_le_right _ _).trans_lt (half_lt_self hε₀)⟩).1
    · rw [← (hscale (ε₀ / 2) ⟨half_pos hε₀, half_lt_self hε₀⟩).1]
      exact localLowerScalePressure_le_localLowerPressure f φ μ x (half_pos hε₀)
    · rw [localUpperPressure_def]; refine iSup₂_le fun ε hε ↦ ?_
      exact (localUpperScalePressure_anti_radius f φ μ x (min_le_left ε (ε₀ / 2))).trans_eq
        (hscale (min ε (ε₀ / 2)) ⟨lt_min hε (half_pos hε₀),
          (min_le_right _ _).trans_lt (half_lt_self hε₀)⟩).2
    · rw [← (hscale (ε₀ / 2) ⟨half_pos hε₀, half_lt_self hε₀⟩).2]
      exact localUpperScalePressure_le_localUpperPressure f φ μ x (half_pos hε₀)
  have hfe_eq : (kolmogorovSinaiEntropy f μ).toReal + ∫ x, φ x ∂μ = P := by
    have htoReal : ∀ x : X, (localPressure f φ μ x).toReal = P := fun x ↦ by
      rw [localPressure_def, (hasLocalPressure_iff.mp (hloc_all x)).2, EReal.toReal_coe]
    rw [← hint_eq, show (fun x ↦ (localPressure f φ μ x).toReal) = fun _ ↦ P from funext htoReal,
      integral_const, probReal_univ, one_smul]
  have hne : Nonempty X := by
    by_contra h; rw [not_nonempty_iff] at h
    have hu := measure_univ (μ := μ); rw [Set.univ_eq_empty_iff.mpr h, measure_empty] at hu
    exact zero_ne_one hu
  have hks_ne_top : kolmogorovSinaiEntropy f μ ≠ ⊤ := by
    intro htop
    have hle := freeEnergy_le_topologicalPressure hf hφ hmp
    rw [freeEnergy_of_kolmogorovSinaiEntropy_eq_top htop] at hle
    exact hP_lt.not_ge hle
  have hP_ge : (P : EReal) ≤ topologicalPressure f φ (Set.univ : Set X) := by
    have hle := freeEnergy_le_topologicalPressure hf hφ hmp
    rwa [freeEnergy_eq_coe_measureFreeEnergy hks_ne_top, measureFreeEnergy_def, hfe_eq] at hle
  have hP_eq : topologicalPressure f φ (Set.univ : Set X) = (P : EReal) :=
    le_antisymm hP_le hP_ge
  have hg : IsGibbs f φ μ := isGibbs_iff_exists_real_pressure.mpr
    ⟨inferInstance, P, hP_eq, ε₀, hε₀, Set.univ, by simp, fun ε hε ↦ by
      obtain ⟨δ, hδ_pos, hδ_b⟩ := hbounds ε hε
      exact ⟨δ, hδ_pos, fun x _ n hn ↦ hδ_b x hn⟩⟩
  exact ⟨hP_eq, hg, isGibbs_isWeakGibbs hg, isGibbs_isEquilibriumState hf hφ hmp hg⟩

end CorollaryI

end Papers.arxiv_1901_07198
