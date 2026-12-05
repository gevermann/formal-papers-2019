module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naghmeh Akhavan and James A. Yorke,
   "Population collapse in Elite-dominated societies: A differential equations model without
   differential equations", arXiv:1908.02870v1 (submitted 2019-08-07),
   https://arxiv.org/abs/1908.02870v1.
   Original paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.UniformSpace.Compact

/-!
# The H and H* Models, Equilibria, and Reduction

This module formalizes Sections 2–3 of Naghmeh Akhavan and James A. Yorke, *Population collapse
in Elite-dominated societies: A differential equations model without differential equations*
(`arXiv:1908.02870v1`, submitted `2019-08-07`, `main.tex`):

1. **The H (equation) model (`G-model`, `H₁`–`H_Z`)**: differential equations on
   $\Omega = [0, \infty)^3$, `C¹` trajectories $(B, C, E) : [0, \infty) \to (0, \infty)^3$,
   equilibria, and nonexistence of strictly positive-population equilibria under `H₁` and `H₂`.
2. **The H* (equationless) model (`H₁*`, `H₂*`, `H₃`, `H_B`, `H_Z`)**: trajectory-only
   hypotheses without differential equations, and the reduction showing every H trajectory is an
   H* trajectory.

## Main declarations

* `Papers.arxiv_1908_02870.omega3`, `Papers.arxiv_1908_02870.IsTrajectory`,
  `Papers.arxiv_1908_02870.SolvesGModel`, `Papers.arxiv_1908_02870.IsH1`,
  `Papers.arxiv_1908_02870.IsH2`, `Papers.arxiv_1908_02870.IsH3`,
  `Papers.arxiv_1908_02870.IsHB`, `Papers.arxiv_1908_02870.IsHZ`,
  `Papers.arxiv_1908_02870.IsHTrajectory`, `Papers.arxiv_1908_02870.IsEquilibrium3`.
* `Papers.arxiv_1908_02870.not_exists_equilibrium_pos_of_isH2`: nonexistence of positive
  population equilibria under `H₂`.
* `Papers.arxiv_1908_02870.IsH1Star`, `Papers.arxiv_1908_02870.IsH2Star`,
  `Papers.arxiv_1908_02870.IsHStarTrajectory`.
* `Papers.arxiv_1908_02870.IsHTrajectory.isHStarTrajectory`: every H trajectory is an H*
  trajectory.

## Source correspondence

* Section 2, `Eq. (1.1)`, `H₁`–`H_Z`: `omega3`, `IsTrajectory`,
  `SolvesGModel`, `IsH1`, `IsH2`, `IsH3`, `IsHB`, `IsHZ`, `IsHTrajectory`, `IsEquilibrium3`.
* Proposition 1: `not_exists_equilibrium_pos_of_isH2`.
* Section 3: `IsH1Star`, `IsH2Star`, `IsHStarTrajectory`.
* Proposition 4: `IsHTrajectory.isHStarTrajectory`.

## Formalization Notes

None in the definitions or propositions formalized in this file.
-/

@[expose] public section

open Filter Set Topology

namespace Papers.arxiv_1908_02870

/-! ### 1. The H (Equation) Model on `[0, ∞)` -/

section Models

/-- The nonnegative orthant $\Omega = \{(B, C, E) \in \mathbb{R}^3 \mid B, C, E \ge 0\}$. -/
def omega3 : Set (ℝ × ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ 0 ≤ p.2.2}

/-- Definitional equality for `Papers.arxiv_1908_02870.omega3`. -/
lemma omega3_def : omega3 = {p : ℝ × ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ 0 ≤ p.2.2} := rfl

/-- Membership characterization for `Papers.arxiv_1908_02870.omega3`. -/
@[simp, grind =]
theorem mem_omega3_iff {p : ℝ × ℝ × ℝ} : p ∈ omega3 ↔ 0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ 0 ≤ p.2.2 :=
  Iff.rfl

/-- A curve $X(t) = (B(t), C(t), E(t))$ is a trajectory if each coordinate maps $[0, \infty)$ into
$(0, \infty)$ and is continuously differentiable on $[0, \infty)$. -/
def IsTrajectory (B C E : ℝ → ℝ) : Prop :=
  (∀ t ≥ 0, 0 < B t ∧ 0 < C t ∧ 0 < E t) ∧
    ContDiffOn ℝ 1 B (Ici 0) ∧ ContDiffOn ℝ 1 C (Ici 0) ∧ ContDiffOn ℝ 1 E (Ici 0)

/-- Definitional equality for `Papers.arxiv_1908_02870.IsTrajectory`. -/
lemma isTrajectory_def (B C E : ℝ → ℝ) :
    IsTrajectory B C E =
      ((∀ t ≥ 0, 0 < B t ∧ 0 < C t ∧ 0 < E t) ∧
        ContDiffOn ℝ 1 B (Ici 0) ∧ ContDiffOn ℝ 1 C (Ici 0) ∧ ContDiffOn ℝ 1 E (Ici 0)) := rfl

/-- Construct `IsTrajectory` from positivity and explicit continuous derivatives on `[0, ∞)`. -/
theorem IsTrajectory.of_hasDerivWithinAt {B C E B' C' E' : ℝ → ℝ}
    (hpos : ∀ t ≥ 0, 0 < B t ∧ 0 < C t ∧ 0 < E t)
    (hBd : ∀ t ≥ 0, HasDerivWithinAt B (B' t) (Ici 0) t) (hBc : ContinuousOn B' (Ici 0))
    (hCd : ∀ t ≥ 0, HasDerivWithinAt C (C' t) (Ici 0) t) (hCc : ContinuousOn C' (Ici 0))
    (hEd : ∀ t ≥ 0, HasDerivWithinAt E (E' t) (Ici 0) t) (hEc : ContinuousOn E' (Ici 0)) :
    IsTrajectory B C E := by
  have mkC1 : ∀ f f' : ℝ → ℝ,
      (∀ t ≥ 0, HasDerivWithinAt f (f' t) (Ici 0) t) → ContinuousOn f' (Ici 0) →
      ContDiffOn ℝ 1 f (Ici 0) := fun f f' hfd hfc ↦ by
    rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici 0)]
    refine ⟨fun t ht ↦ (hfd t ht).differentiableWithinAt, hfc.congr fun t ht ↦ ?_⟩
    exact (hfd t ht).derivWithin (uniqueDiffOn_Ici 0 t ht)
  exact ⟨hpos, mkC1 B B' hBd hBc, mkC1 C C' hCd hCc, mkC1 E E' hEd hEc⟩

/-- Positivity of all three trajectory coordinates for `t ≥ 0`. -/
theorem IsTrajectory.pos {B C E : ℝ → ℝ} (h : IsTrajectory B C E) {t : ℝ} (ht : 0 ≤ t) :
    0 < B t ∧ 0 < C t ∧ 0 < E t :=
  h.1 t ht

/-- Positivity of `B t` along a trajectory for `t ≥ 0`. -/
theorem IsTrajectory.B_pos {B C E : ℝ → ℝ} (h : IsTrajectory B C E) {t : ℝ} (ht : 0 ≤ t) :
    0 < B t :=
  (h.1 t ht).1

/-- Positivity of `C t` along a trajectory for `t ≥ 0`. -/
theorem IsTrajectory.C_pos {B C E : ℝ → ℝ} (h : IsTrajectory B C E) {t : ℝ} (ht : 0 ≤ t) :
    0 < C t :=
  (h.1 t ht).2.1

/-- Positivity of `E t` along a trajectory for `t ≥ 0`. -/
theorem IsTrajectory.E_pos {B C E : ℝ → ℝ} (h : IsTrajectory B C E) {t : ℝ} (ht : 0 ≤ t) :
    0 < E t :=
  (h.1 t ht).2.2

/-- Continuous differentiability of `B` on `[0, ∞)` for a trajectory. -/
theorem IsTrajectory.contDiffOn_B {B C E : ℝ → ℝ} (h : IsTrajectory B C E) :
    ContDiffOn ℝ 1 B (Ici 0) :=
  h.2.1

/-- Continuous differentiability of `C` on `[0, ∞)` for a trajectory. -/
theorem IsTrajectory.contDiffOn_C {B C E : ℝ → ℝ} (h : IsTrajectory B C E) :
    ContDiffOn ℝ 1 C (Ici 0) :=
  h.2.2.1

/-- Continuous differentiability of `E` on `[0, ∞)` for a trajectory. -/
theorem IsTrajectory.contDiffOn_E {B C E : ℝ → ℝ} (h : IsTrajectory B C E) :
    ContDiffOn ℝ 1 E (Ici 0) :=
  h.2.2.2

/-- Within-`[0, ∞)` differentiability of `B` at `t ≥ 0`. -/
theorem IsTrajectory.hasDerivWithinAt_B {B C E : ℝ → ℝ} (h : IsTrajectory B C E)
    {t : ℝ} (ht : 0 ≤ t) : HasDerivWithinAt B (derivWithin B (Ici 0) t) (Ici 0) t :=
  ((h.contDiffOn_B.differentiableOn one_ne_zero) t ht).hasDerivWithinAt

/-- Within-`[0, ∞)` differentiability of `C` at `t ≥ 0`. -/
theorem IsTrajectory.hasDerivWithinAt_C {B C E : ℝ → ℝ} (h : IsTrajectory B C E)
    {t : ℝ} (ht : 0 ≤ t) : HasDerivWithinAt C (derivWithin C (Ici 0) t) (Ici 0) t :=
  ((h.contDiffOn_C.differentiableOn one_ne_zero) t ht).hasDerivWithinAt

/-- Within-`[0, ∞)` differentiability of `E` at `t ≥ 0`. -/
theorem IsTrajectory.hasDerivWithinAt_E {B C E : ℝ → ℝ} (h : IsTrajectory B C E)
    {t : ℝ} (ht : 0 ≤ t) : HasDerivWithinAt E (derivWithin E (Ici 0) t) (Ici 0) t :=
  ((h.contDiffOn_E.differentiableOn one_ne_zero) t ht).hasDerivWithinAt

/-- Continuity of `derivWithin B (Ici 0)` on `[0, ∞)` for a trajectory. -/
theorem IsTrajectory.continuousOn_derivWithin_B {B C E : ℝ → ℝ} (h : IsTrajectory B C E) :
    ContinuousOn (derivWithin B (Ici 0)) (Ici 0) :=
  ((contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici 0)).mp h.contDiffOn_B).2

/-- Continuity of `derivWithin C (Ici 0)` on `[0, ∞)` for a trajectory. -/
theorem IsTrajectory.continuousOn_derivWithin_C {B C E : ℝ → ℝ} (h : IsTrajectory B C E) :
    ContinuousOn (derivWithin C (Ici 0)) (Ici 0) :=
  ((contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici 0)).mp h.contDiffOn_C).2

/-- Continuity of `derivWithin E (Ici 0)` on `[0, ∞)` for a trajectory. -/
theorem IsTrajectory.continuousOn_derivWithin_E {B C E : ℝ → ℝ} (h : IsTrajectory B C E) :
    ContinuousOn (derivWithin E (Ici 0)) (Ici 0) :=
  ((contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici 0)).mp h.contDiffOn_E).2

/-- A curve $(B, C, E)$ solves the generic per-capita growth system `B' = B * R_B(B, C, E)`,
`C' = C * R_C(B, C, E)`, `E' = E * R_E(B, C, E)` on $[0, \infty)$. -/
def SolvesGModel (R_B R_C R_E : ℝ × ℝ × ℝ → ℝ) (B C E : ℝ → ℝ) : Prop :=
  ∀ t ≥ 0,
    derivWithin B (Ici 0) t = B t * R_B (B t, C t, E t) ∧
    derivWithin C (Ici 0) t = C t * R_C (B t, C t, E t) ∧
    derivWithin E (Ici 0) t = E t * R_E (B t, C t, E t)

/-- Definitional equality for `Papers.arxiv_1908_02870.SolvesGModel`. -/
lemma solvesGModel_def (R_B R_C R_E : ℝ × ℝ × ℝ → ℝ) (B C E : ℝ → ℝ) :
    SolvesGModel R_B R_C R_E B C E =
      (∀ t ≥ 0,
        derivWithin B (Ici 0) t = B t * R_B (B t, C t, E t) ∧
        derivWithin C (Ici 0) t = C t * R_C (B t, C t, E t) ∧
        derivWithin E (Ici 0) t = E t * R_E (B t, C t, E t)) := rfl

/-- Hypothesis `H₁`: `R_B, R_C, R_E` are continuously differentiable on $\Omega$, and $(B, C, E)$
is a trajectory solving the generic per-capita growth system on $[0, \infty)$. -/
def IsH1 (R_B R_C R_E : ℝ × ℝ × ℝ → ℝ) (B C E : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 R_B omega3 ∧ ContDiffOn ℝ 1 R_C omega3 ∧ ContDiffOn ℝ 1 R_E omega3 ∧
    IsTrajectory B C E ∧ SolvesGModel R_B R_C R_E B C E

/-- Definitional equality for `Papers.arxiv_1908_02870.IsH1`. -/
lemma isH1_def (R_B R_C R_E : ℝ × ℝ × ℝ → ℝ) (B C E : ℝ → ℝ) :
    IsH1 R_B R_C R_E B C E =
      (ContDiffOn ℝ 1 R_B omega3 ∧ ContDiffOn ℝ 1 R_C omega3 ∧ ContDiffOn ℝ 1 R_E omega3 ∧
        IsTrajectory B C E ∧ SolvesGModel R_B R_C R_E B C E) := rfl

/-- Extract continuous differentiability of `R_B` on `omega3` from `IsH1`. -/
theorem IsH1.contDiffOn_rB {R_B R_C R_E : ℝ × ℝ × ℝ → ℝ} {B C E : ℝ → ℝ}
    (h : IsH1 R_B R_C R_E B C E) : ContDiffOn ℝ 1 R_B omega3 := h.1

/-- Extract continuous differentiability of `R_C` on `omega3` from `IsH1`. -/
theorem IsH1.contDiffOn_rC {R_B R_C R_E : ℝ × ℝ × ℝ → ℝ} {B C E : ℝ → ℝ}
    (h : IsH1 R_B R_C R_E B C E) : ContDiffOn ℝ 1 R_C omega3 := h.2.1

/-- Extract continuous differentiability of `R_E` on `omega3` from `IsH1`. -/
theorem IsH1.contDiffOn_rE {R_B R_C R_E : ℝ × ℝ × ℝ → ℝ} {B C E : ℝ → ℝ}
    (h : IsH1 R_B R_C R_E B C E) : ContDiffOn ℝ 1 R_E omega3 := h.2.2.1

/-- Extract the underlying `IsTrajectory` from `IsH1`. -/
theorem IsH1.isTrajectory {R_B R_C R_E : ℝ × ℝ × ℝ → ℝ} {B C E : ℝ → ℝ}
    (h : IsH1 R_B R_C R_E B C E) : IsTrajectory B C E := h.2.2.2.1

/-- Extract `SolvesGModel` from `IsH1`. -/
theorem IsH1.solvesGModel {R_B R_C R_E : ℝ × ℝ × ℝ → ℝ} {B C E : ℝ → ℝ}
    (h : IsH1 R_B R_C R_E B C E) : SolvesGModel R_B R_C R_E B C E := h.2.2.2.2

/-- Hypothesis `H₂`: on $\Omega$, whenever `R_C(B, C, E) = 0`, we have `R_E(B, C, E) > 0`. -/
def IsH2 (R_C R_E : ℝ × ℝ × ℝ → ℝ) : Prop :=
  ∀ p ∈ omega3, R_C p = 0 → 0 < R_E p

/-- Definitional equality for `Papers.arxiv_1908_02870.IsH2`. -/
lemma isH2_def (R_C R_E : ℝ × ℝ × ℝ → ℝ) :
    IsH2 R_C R_E = (∀ p ∈ omega3, R_C p = 0 → 0 < R_E p) := rfl

/-- Hypothesis `H₃`: for all $t \ge 0$, the Elite per-capita growth rate is at least the Commoner
per-capita growth rate, $E'(t)/E(t) \ge C'(t)/C(t)$. -/
def IsH3 (C E : ℝ → ℝ) : Prop :=
  ∀ t ≥ 0, derivWithin C (Ici 0) t / C t ≤ derivWithin E (Ici 0) t / E t

/-- Definitional equality for `Papers.arxiv_1908_02870.IsH3`. -/
lemma isH3_def (C E : ℝ → ℝ) :
    IsH3 C E = (∀ t ≥ 0, derivWithin C (Ici 0) t / C t ≤ derivWithin E (Ici 0) t / E t) := rfl

/-- Hypothesis `H_B`: the trajectory $(B, C, E)$ is bounded on $[0, \infty)$. -/
def IsHB (B C E : ℝ → ℝ) : Prop :=
  ∃ M : ℝ, ∀ t ≥ 0, |B t| ≤ M ∧ |C t| ≤ M ∧ |E t| ≤ M

/-- Definitional equality for `Papers.arxiv_1908_02870.IsHB`. -/
lemma isHB_def (B C E : ℝ → ℝ) :
    IsHB B C E = (∃ M : ℝ, ∀ t ≥ 0, |B t| ≤ M ∧ |C t| ≤ M ∧ |E t| ≤ M) := rfl

/-- Hypothesis `H_Z`: if $C(t) \to 0$ as $t \to \infty$, then $E(t) \to 0$ as $t \to \infty$. -/
def IsHZ (C E : ℝ → ℝ) : Prop :=
  Tendsto C atTop (𝓝 0) → Tendsto E atTop (𝓝 0)

/-- Definitional equality for `Papers.arxiv_1908_02870.IsHZ`. -/
lemma isHZ_def (C E : ℝ → ℝ) :
    IsHZ C E = (Tendsto C atTop (𝓝 0) → Tendsto E atTop (𝓝 0)) := rfl

/-- A curve $(B, C, E)$ is an H trajectory of $(R_B, R_C, R_E)$ if it satisfies `H₁`, `H₂`,
`H₃`, `H_B`, and `H_Z`. -/
def IsHTrajectory (R_B R_C R_E : ℝ × ℝ × ℝ → ℝ) (B C E : ℝ → ℝ) : Prop :=
  IsH1 R_B R_C R_E B C E ∧ IsH2 R_C R_E ∧ IsH3 C E ∧ IsHB B C E ∧ IsHZ C E

/-- Definitional equality for `Papers.arxiv_1908_02870.IsHTrajectory`. -/
lemma isHTrajectory_def (R_B R_C R_E : ℝ × ℝ × ℝ → ℝ) (B C E : ℝ → ℝ) :
    IsHTrajectory R_B R_C R_E B C E =
      (IsH1 R_B R_C R_E B C E ∧ IsH2 R_C R_E ∧ IsH3 C E ∧ IsHB B C E ∧ IsHZ C E) := rfl

/-- Extract `IsH1` from `IsHTrajectory`. -/
theorem IsHTrajectory.isH1 {R_B R_C R_E : ℝ × ℝ × ℝ → ℝ} {B C E : ℝ → ℝ}
    (h : IsHTrajectory R_B R_C R_E B C E) : IsH1 R_B R_C R_E B C E := h.1

/-- Extract `IsH2` from `IsHTrajectory`. -/
theorem IsHTrajectory.isH2 {R_B R_C R_E : ℝ × ℝ × ℝ → ℝ} {B C E : ℝ → ℝ}
    (h : IsHTrajectory R_B R_C R_E B C E) : IsH2 R_C R_E := h.2.1

/-- Extract `IsH3` from `IsHTrajectory`. -/
theorem IsHTrajectory.isH3 {R_B R_C R_E : ℝ × ℝ × ℝ → ℝ} {B C E : ℝ → ℝ}
    (h : IsHTrajectory R_B R_C R_E B C E) : IsH3 C E := h.2.2.1

/-- Extract `IsHB` from `IsHTrajectory`. -/
theorem IsHTrajectory.isHB {R_B R_C R_E : ℝ × ℝ × ℝ → ℝ} {B C E : ℝ → ℝ}
    (h : IsHTrajectory R_B R_C R_E B C E) : IsHB B C E := h.2.2.2.1

/-- Extract `IsHZ` from `IsHTrajectory`. -/
theorem IsHTrajectory.isHZ {R_B R_C R_E : ℝ × ℝ × ℝ → ℝ} {B C E : ℝ → ℝ}
    (h : IsHTrajectory R_B R_C R_E B C E) : IsHZ C E := h.2.2.2.2

/-- An equilibrium point in $\Omega$ of the generic per-capita growth system. -/
def IsEquilibrium3 (R_B R_C R_E : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) : Prop :=
  p ∈ omega3 ∧ p.1 * R_B p = 0 ∧ p.2.1 * R_C p = 0 ∧ p.2.2 * R_E p = 0

/-- Definitional equality for `Papers.arxiv_1908_02870.IsEquilibrium3`. -/
lemma isEquilibrium3_def (R_B R_C R_E : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) :
    IsEquilibrium3 R_B R_C R_E p =
      (p ∈ omega3 ∧ p.1 * R_B p = 0 ∧ p.2.1 * R_C p = 0 ∧ p.2.2 * R_E p = 0) := rfl

/-- **Nonexistence of positive-population equilibria** (Proposition 1): no equilibrium
$(B_e, C_e, E_e) \in \Omega$ with $C_e > 0$ and $E_e > 0$ satisfies `H₂` (in particular, no H model
admits an equilibrium with positive populations). -/
theorem not_exists_equilibrium_pos_of_isH2 {R_B R_C R_E : ℝ × ℝ × ℝ → ℝ} (h2 : IsH2 R_C R_E) :
    ¬ ∃ p : ℝ × ℝ × ℝ, IsEquilibrium3 R_B R_C R_E p ∧ 0 < p.2.1 ∧ 0 < p.2.2 := by
  rintro ⟨p, hp, hC, hE⟩
  have hRC : R_C p = 0 := (mul_eq_zero.mp hp.2.2.1).resolve_left hC.ne'
  have hRE : R_E p = 0 := (mul_eq_zero.mp hp.2.2.2).resolve_left hE.ne'
  linarith [h2 p hp.1 hRC]

/-! ### 2. The H* (Equationless) Model and Reduction from H -/

/-- Hypothesis `H₁*`: $(B, C, E)$ is a trajectory, and if it is bounded on $[0, \infty)$, then its
derivative is uniformly bounded on $[0, \infty)$ and $C'/C, E'/E$ are uniformly continuous on
$[0, \infty)$. -/
def IsH1Star (B C E : ℝ → ℝ) : Prop :=
  IsTrajectory B C E ∧
    (IsHB B C E →
      (∃ M : ℝ, ∀ t ≥ 0,
        |derivWithin B (Ici 0) t| ≤ M ∧
        |derivWithin C (Ici 0) t| ≤ M ∧
        |derivWithin E (Ici 0) t| ≤ M) ∧
      UniformContinuousOn (fun t ↦ derivWithin C (Ici 0) t / C t) (Ici 0) ∧
      UniformContinuousOn (fun t ↦ derivWithin E (Ici 0) t / E t) (Ici 0))

/-- Definitional equality for `Papers.arxiv_1908_02870.IsH1Star`. -/
lemma isH1Star_def (B C E : ℝ → ℝ) :
    IsH1Star B C E =
      (IsTrajectory B C E ∧
        (IsHB B C E →
          (∃ M : ℝ, ∀ t ≥ 0,
            |derivWithin B (Ici 0) t| ≤ M ∧
            |derivWithin C (Ici 0) t| ≤ M ∧
            |derivWithin E (Ici 0) t| ≤ M) ∧
          UniformContinuousOn (fun t ↦ derivWithin C (Ici 0) t / C t) (Ici 0) ∧
          UniformContinuousOn (fun t ↦ derivWithin E (Ici 0) t / E t) (Ici 0))) := rfl

/-- Extract the underlying `IsTrajectory` from `IsH1Star`. -/
theorem IsH1Star.isTrajectory {B C E : ℝ → ℝ} (h : IsH1Star B C E) : IsTrajectory B C E :=
  h.1

/-- Extract uniform derivative boundedness from `IsH1Star` and `IsHB`. -/
theorem IsH1Star.deriv_bounded {B C E : ℝ → ℝ} (h : IsH1Star B C E) (hb : IsHB B C E) :
    ∃ M : ℝ, ∀ t ≥ 0,
      |derivWithin B (Ici 0) t| ≤ M ∧
      |derivWithin C (Ici 0) t| ≤ M ∧
      |derivWithin E (Ici 0) t| ≤ M :=
  (h.2 hb).1

/-- Extract uniform continuity of `C'/C` on `[0, ∞)` from `IsH1Star` and `IsHB`. -/
theorem IsH1Star.uniformContinuousOn_cRate {B C E : ℝ → ℝ} (h : IsH1Star B C E)
    (hb : IsHB B C E) :
    UniformContinuousOn (fun t ↦ derivWithin C (Ici 0) t / C t) (Ici 0) :=
  (h.2 hb).2.1

/-- Extract uniform continuity of `E'/E` on `[0, ∞)` from `IsH1Star` and `IsHB`. -/
theorem IsH1Star.uniformContinuousOn_eRate {B C E : ℝ → ℝ} (h : IsH1Star B C E)
    (hb : IsHB B C E) :
    UniformContinuousOn (fun t ↦ derivWithin E (Ici 0) t / E t) (Ici 0) :=
  (h.2 hb).2.2

/-- Hypothesis `H₂*`: for a bounded trajectory, there exist $\varepsilon_2^* > 0$ and
$\delta_2^* > 0$ such that $|C'(t)/C(t)| \le \delta_2^*$ implies
$E'(t)/E(t) - C'(t)/C(t) > \varepsilon_2^*$ for all $t \ge 0$. -/
def IsH2Star (B C E : ℝ → ℝ) : Prop :=
  IsHB B C E →
    ∃ ε₂ > 0, ∃ δ₂ > 0, ∀ t ≥ 0,
      |derivWithin C (Ici 0) t / C t| ≤ δ₂ →
      ε₂ < derivWithin E (Ici 0) t / E t - derivWithin C (Ici 0) t / C t

/-- Definitional equality for `Papers.arxiv_1908_02870.IsH2Star`. -/
lemma isH2Star_def (B C E : ℝ → ℝ) :
    IsH2Star B C E =
      (IsHB B C E →
        ∃ ε₂ > 0, ∃ δ₂ > 0, ∀ t ≥ 0,
          |derivWithin C (Ici 0) t / C t| ≤ δ₂ →
          ε₂ < derivWithin E (Ici 0) t / E t - derivWithin C (Ici 0) t / C t) := rfl

/-- An H* trajectory satisfies `H₁*`, `H₂*`, `H₃`, `H_B`, and `H_Z`. -/
def IsHStarTrajectory (B C E : ℝ → ℝ) : Prop :=
  IsH1Star B C E ∧ IsH2Star B C E ∧ IsH3 C E ∧ IsHB B C E ∧ IsHZ C E

/-- Definitional equality for `Papers.arxiv_1908_02870.IsHStarTrajectory`. -/
lemma isHStarTrajectory_def (B C E : ℝ → ℝ) :
    IsHStarTrajectory B C E =
      (IsH1Star B C E ∧ IsH2Star B C E ∧ IsH3 C E ∧ IsHB B C E ∧ IsHZ C E) := rfl

/-- Extract `IsH1Star` from `IsHStarTrajectory`. -/
theorem IsHStarTrajectory.isH1Star {B C E : ℝ → ℝ} (h : IsHStarTrajectory B C E) :
    IsH1Star B C E := h.1

/-- Extract `IsH2Star` from `IsHStarTrajectory`. -/
theorem IsHStarTrajectory.isH2Star {B C E : ℝ → ℝ} (h : IsHStarTrajectory B C E) :
    IsH2Star B C E := h.2.1

/-- Extract `IsH3` from `IsHStarTrajectory`. -/
theorem IsHStarTrajectory.isH3 {B C E : ℝ → ℝ} (h : IsHStarTrajectory B C E) :
    IsH3 C E := h.2.2.1

/-- Extract `IsHB` from `IsHStarTrajectory`. -/
theorem IsHStarTrajectory.isHB {B C E : ℝ → ℝ} (h : IsHStarTrajectory B C E) :
    IsHB B C E := h.2.2.2.1

/-- Extract `IsHZ` from `IsHStarTrajectory`. -/
theorem IsHStarTrajectory.isHZ {B C E : ℝ → ℝ} (h : IsHStarTrajectory B C E) :
    IsHZ C E := h.2.2.2.2

/-- **Reduction from H to H*** (Proposition 4): every H trajectory is an H*
trajectory. -/
theorem IsHTrajectory.isHStarTrajectory {R_B R_C R_E : ℝ × ℝ × ℝ → ℝ} {B C E : ℝ → ℝ}
    (h : IsHTrajectory R_B R_C R_E B C E) : IsHStarTrajectory B C E := by
  have h1 := h.isH1
  have h2 := h.isH2
  have h3 := h.isH3
  have hB := h.isHB
  have hZ := h.isHZ
  have htraj := h1.isTrajectory
  have hsol := h1.solvesGModel
  have hrateC : ∀ t ≥ 0, derivWithin C (Ici 0) t / C t = R_C (B t, C t, E t) := fun t ht ↦ by
    rw [(hsol t ht).2.1, mul_div_cancel_left₀ _ (htraj.C_pos ht).ne']
  have hrateE : ∀ t ≥ 0, derivWithin E (Ici 0) t / E t = R_E (B t, C t, E t) := fun t ht ↦ by
    rw [(hsol t ht).2.2, mul_div_cancel_left₀ _ (htraj.E_pos ht).ne']
  refine ⟨⟨htraj, ?_⟩, ?_, h3, hB, hZ⟩
  · intro hb
    obtain ⟨M, hM⟩ := hb
    have hM0 : 0 ≤ M := (abs_nonneg (B 0)).trans (hM 0 le_rfl).1
    let K : Set (ℝ × ℝ × ℝ) := Icc 0 M ×ˢ Icc 0 M ×ˢ Icc 0 M
    have hK_comp : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
    have hK_sub : K ⊆ omega3 := fun p hp ↦ by
      simp only [K, mem_prod, mem_Icc, mem_omega3_iff] at hp ⊢
      exact ⟨hp.1.1, hp.2.1.1, hp.2.2.1⟩
    have hXK : ∀ t ≥ 0, (B t, C t, E t) ∈ K := fun t ht ↦ by
      have hp := htraj.pos ht
      have hm := hM t ht
      rw [abs_of_pos hp.1] at hm
      rw [abs_of_pos hp.2.1] at hm
      rw [abs_of_pos hp.2.2] at hm
      exact ⟨⟨hp.1.le, hm.1⟩, ⟨hp.2.1.le, hm.2.1⟩, ⟨hp.2.2.le, hm.2.2⟩⟩
    have hRB_cont : ContinuousOn R_B K := h1.contDiffOn_rB.continuousOn.mono hK_sub
    have hRC_cont : ContinuousOn R_C K := h1.contDiffOn_rC.continuousOn.mono hK_sub
    have hRE_cont : ContinuousOn R_E K := h1.contDiffOn_rE.continuousOn.mono hK_sub
    obtain ⟨MB, hMB⟩ := hK_comp.exists_bound_of_continuousOn hRB_cont
    obtain ⟨MC, hMC⟩ := hK_comp.exists_bound_of_continuousOn hRC_cont
    obtain ⟨ME, hME⟩ := hK_comp.exists_bound_of_continuousOn hRE_cont
    let MR : ℝ := max (max MB MC) (max ME 0)
    have hMR0 : 0 ≤ MR := le_trans (le_max_right ME 0) (le_max_right _ _)
    let MX : ℝ := M * MR
    have hMX0 : 0 ≤ MX := mul_nonneg hM0 hMR0
    have hderiv_bd : ∀ t ≥ 0,
        |derivWithin B (Ici 0) t| ≤ MX ∧
        |derivWithin C (Ici 0) t| ≤ MX ∧
        |derivWithin E (Ici 0) t| ≤ MX := fun t ht ↦ by
      have hk := hXK t ht
      have hs := hsol t ht
      have hm := hM t ht
      have hb_r : |R_B (B t, C t, E t)| ≤ MR := by
        have h1 : |R_B (B t, C t, E t)| ≤ MB := by
          simpa only [Real.norm_eq_abs] using hMB _ hk
        exact h1.trans ((le_max_left MB MC).trans (le_max_left (max MB MC) (max ME 0)))
      have hc_r : |R_C (B t, C t, E t)| ≤ MR := by
        have h1 : |R_C (B t, C t, E t)| ≤ MC := by
          simpa only [Real.norm_eq_abs] using hMC _ hk
        exact h1.trans ((le_max_right MB MC).trans (le_max_left (max MB MC) (max ME 0)))
      have he_r : |R_E (B t, C t, E t)| ≤ MR := by
        have h1 : |R_E (B t, C t, E t)| ≤ ME := by
          simpa only [Real.norm_eq_abs] using hME _ hk
        exact h1.trans ((le_max_left ME 0).trans (le_max_right (max MB MC) (max ME 0)))
      refine ⟨?_, ?_, ?_⟩
      · rw [hs.1, abs_mul]; exact mul_le_mul hm.1 hb_r (abs_nonneg _) hM0
      · rw [hs.2.1, abs_mul]; exact mul_le_mul hm.2.1 hc_r (abs_nonneg _) hM0
      · rw [hs.2.2, abs_mul]; exact mul_le_mul hm.2.2 he_r (abs_nonneg _) hM0
    let X : ℝ → ℝ × ℝ × ℝ := fun t ↦ (B t, C t, E t)
    have hX_deriv : ∀ t ∈ Ici (0 : ℝ),
        HasDerivWithinAt X (derivWithin B (Ici 0) t, derivWithin C (Ici 0) t,
          derivWithin E (Ici 0) t) (Ici 0) t := fun t ht ↦
      (htraj.hasDerivWithinAt_B ht).prodMk
        ((htraj.hasDerivWithinAt_C ht).prodMk (htraj.hasDerivWithinAt_E ht))
    have hX_lip : ∀ s ∈ Ici (0 : ℝ), ∀ t ∈ Ici (0 : ℝ), ‖X t - X s‖ ≤ MX * |t - s| := by
      intro s hs t ht
      have hnorm : ∀ r ∈ Ici (0 : ℝ),
          ‖(derivWithin B (Ici 0) r, derivWithin C (Ici 0) r,
            derivWithin E (Ici 0) r)‖ ≤ MX := fun r hr ↦ by
        have hd := hderiv_bd r hr
        simp only [Prod.norm_mk, Real.norm_eq_abs]
        exact max_le hd.1 (max_le hd.2.1 hd.2.2)
      simpa only [Real.norm_eq_abs] using
        (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le hX_deriv hnorm hs ht
    have hX_uc : UniformContinuousOn X (Ici 0) :=
      Metric.uniformContinuousOn_iff.mpr fun ε hε ↦ by
        let MX1 : ℝ := max MX 1
        have hMX1 : 0 < MX1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
        refine ⟨ε / MX1, div_pos hε hMX1, fun x hx y hy hxy ↦ ?_⟩
        rw [dist_eq_norm] at hxy ⊢
        calc ‖X x - X y‖ ≤ MX * |x - y| := hX_lip y hy x hx
          _ ≤ MX1 * |x - y| := mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)
          _ < MX1 * (ε / MX1) := mul_lt_mul_of_pos_left (by simpa [Real.norm_eq_abs] using hxy) hMX1
          _ = ε := mul_div_cancel₀ ε hMX1.ne'
    have hRC_uc : UniformContinuousOn R_C K := hK_comp.uniformContinuousOn_of_continuous hRC_cont
    have hRE_uc : UniformContinuousOn R_E K := hK_comp.uniformContinuousOn_of_continuous hRE_cont
    refine ⟨⟨MX, hderiv_bd⟩, ?_, ?_⟩
    · exact (hRC_uc.comp hX_uc hXK).congr fun t ht ↦ (hrateC t ht).symm
    · exact (hRE_uc.comp hX_uc hXK).congr fun t ht ↦ (hrateE t ht).symm
  · intro hb
    obtain ⟨M, hM⟩ := hb
    have hM0 : 0 ≤ M := (abs_nonneg (B 0)).trans (hM 0 le_rfl).1
    let K : Set (ℝ × ℝ × ℝ) := Icc 0 M ×ˢ Icc 0 M ×ˢ Icc 0 M
    have hK_comp : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
    have hK_sub : K ⊆ omega3 := fun p hp ↦ by
      simp only [K, mem_prod, mem_Icc, mem_omega3_iff] at hp ⊢
      exact ⟨hp.1.1, hp.2.1.1, hp.2.2.1⟩
    have hXK : ∀ t ≥ 0, (B t, C t, E t) ∈ K := fun t ht ↦ by
      have hp := htraj.pos ht
      have hm := hM t ht
      rw [abs_of_pos hp.1] at hm
      rw [abs_of_pos hp.2.1] at hm
      rw [abs_of_pos hp.2.2] at hm
      exact ⟨⟨hp.1.le, hm.1⟩, ⟨hp.2.1.le, hm.2.1⟩, ⟨hp.2.2.le, hm.2.2⟩⟩
    by_contra hnot
    push Not at hnot
    have hseq : ∀ n : ℕ, ∃ t ≥ 0,
        |derivWithin C (Ici 0) t / C t| ≤ ((n : ℝ) + 1)⁻¹ ∧
        derivWithin E (Ici 0) t / E t - derivWithin C (Ici 0) t / C t ≤ ((n : ℝ) + 1)⁻¹ :=
      fun n ↦ hnot ((n : ℝ) + 1)⁻¹ (by positivity) ((n : ℝ) + 1)⁻¹ (by positivity)
    choose t ht0 hC_bd hdiff_bd using hseq
    let X : ℝ → ℝ × ℝ × ℝ := fun s ↦ (B s, C s, E s)
    obtain ⟨p, hpK, φ, hφ, hlim⟩ := hK_comp.tendsto_subseq (fun n ↦ hXK (t n) (ht0 n))
    have hRC_lim : Tendsto (fun k ↦ R_C (X (t (φ k)))) atTop (𝓝 (R_C p)) :=
      ((h1.contDiffOn_rC.continuousOn.mono hK_sub).continuousWithinAt hpK).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim
          (Eventually.of_forall fun k ↦ hXK (t (φ k)) (ht0 (φ k))))
    have hRE_lim : Tendsto (fun k ↦ R_E (X (t (φ k)))) atTop (𝓝 (R_E p)) :=
      ((h1.contDiffOn_rE.continuousOn.mono hK_sub).continuousWithinAt hpK).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim
          (Eventually.of_forall fun k ↦ hXK (t (φ k)) (ht0 (φ k))))
    have hinv_lim : Tendsto (fun k : ℕ ↦ ((φ k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        ((tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop).atTop_add tendsto_const_nhds)
    have hRC_zero : R_C p = 0 := by
      have hnorm_lim : Tendsto (fun k ↦ |R_C (X (t (φ k)))|) atTop (𝓝 |R_C p|) :=
        continuous_abs.continuousAt.tendsto.comp hRC_lim
      have hle : |R_C p| ≤ 0 := le_of_tendsto_of_tendsto' hnorm_lim hinv_lim fun k ↦ by
        simpa only [hrateC (t (φ k)) (ht0 (φ k))] using hC_bd (φ k)
      exact abs_nonpos_iff.mp hle
    have hRE_sub_zero : R_E p - R_C p = 0 := by
      have hdiff_lim : Tendsto (fun k ↦ R_E (X (t (φ k))) - R_C (X (t (φ k)))) atTop
          (𝓝 (R_E p - R_C p)) := hRE_lim.sub hRC_lim
      have hnonneg : ∀ k, 0 ≤ R_E (X (t (φ k))) - R_C (X (t (φ k))) := fun k ↦ by
        rw [← hrateE (t (φ k)) (ht0 (φ k)), ← hrateC (t (φ k)) (ht0 (φ k))]
        exact sub_nonneg.mpr (h3 (t (φ k)) (ht0 (φ k)))
      have hle : R_E p - R_C p ≤ 0 := le_of_tendsto_of_tendsto' hdiff_lim hinv_lim fun k ↦ by
        rw [← hrateE (t (φ k)) (ht0 (φ k)), ← hrateC (t (φ k)) (ht0 (φ k))]
        exact hdiff_bd (φ k)
      have hge : 0 ≤ R_E p - R_C p := ge_of_tendsto hdiff_lim (Eventually.of_forall hnonneg)
      exact le_antisymm hle hge
    have hRE_zero : R_E p = 0 := by linarith
    linarith [h2 p (hK_sub hpK) hRC_zero]

end Models

end Papers.arxiv_1908_02870
