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

public import Papers.arxiv_1908_02870.DownwardMobility
public import Mathlib.Analysis.Calculus.ContDiff.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The Elite-Dominated HANDY and HANDY* Models: Parameters, Trajectories, and Positivity

This module formalizes the core definitions and positivity propagation of Section 5 of
Naghmeh Akhavan and James A. Yorke, *Population collapse in Elite-dominated societies:
A differential equations model without differential equations* (`arXiv:1908.02870v1`, `main.tex`):

1. **Balance supply $\zeta$ (`Eq. (5.17)`)**: $\zeta = -\xi_1 / (\xi_2 - \xi_1) \in (0, 1)$
   satisfying $G(\zeta) = 0$.
2. **HANDY* parameters and trajectories (`Eq. (5.8)`, `Eq. (5.1)`)**:
   `IsHandyStarParams` (bounded $C^1$ parameters with bounded derivatives and positive infima,
   $\inf \kappa > 1$, constants $\sigma > 0, \xi_1 < 0 < \xi_2$),
   `IsHandyStarParams.of_isHandyParams` for constant HANDY parameters (`Eq. (5.7)`), and
   `IsHandyStarTrajectory` on $[0, \infty)^4$.
3. **Positivity propagation (`handyStar_pos_of_init`)**: any HANDY* trajectory starting with
   $B(0) = B_{Env}(0) + B_{Stor}(0) > 0$, $C(0) > 0$, $E(0) > 0$ maintains $B(t), C(t), E(t) > 0$
   for all $t \ge 0$ (covering the Table 1 boundary $B_{Stor}(0) = 0$).

## Main declarations

* `Papers.arxiv_1908_02870.handyZeta`, `Papers.arxiv_1908_02870.handyZeta_mem_Ioo`,
  `Papers.arxiv_1908_02870.handyG_handyZeta`.
* `Papers.arxiv_1908_02870.IsHandyStarParams`,
  `Papers.arxiv_1908_02870.IsHandyStarParams.of_isHandyParams`.
* `Papers.arxiv_1908_02870.IsHandyStarTrajectory`,
  `Papers.arxiv_1908_02870.handyStar_pos_of_init`.

## Source correspondence

* `Eqs. (5.7)–(5.8)` (`lines 444–446`, `464–472`): `IsHandyStarParams`,
  `IsHandyStarParams.of_isHandyParams`.
* `Eqs. (5.1)–(5.6)` (`lines 396–413`): `IsHandyStarTrajectory`.
* `Eq. (5.17)` (`lines 576–579`, Table 1 `line 977`): `handyZeta`, `handyZeta_mem_Ioo`,
  `handyG_handyZeta`.

## Formalization Notes

None in the definitions or positivity lemma in this module.
-/

@[expose] public section

open Filter Metric Set Topology

namespace Papers.arxiv_1908_02870

section HandyStar

/-! ### 1. Balance Threshold `ζ`, HANDY* Parameters, and Trajectories -/

/-- The critical normalized food supply $\zeta = -\xi_1 / (\xi_2 - \xi_1)$ at which the
per-capita growth rate vanishes (`Eq. (5.17)`). -/
noncomputable def handyZeta (xi1 xi2 : ℝ) : ℝ :=
  -xi1 / (xi2 - xi1)

/-- Definitional equality for `Papers.arxiv_1908_02870.handyZeta`. -/
lemma handyZeta_def (xi1 xi2 : ℝ) : handyZeta xi1 xi2 = -xi1 / (xi2 - xi1) := rfl

/-- When $\xi_1 < 0 < \xi_2$, the balance threshold $\zeta$ lies strictly in $(0, 1)$. -/
theorem handyZeta_mem_Ioo {xi1 xi2 : ℝ} (hxi1 : xi1 < 0) (hxi2 : 0 < xi2) :
    0 < handyZeta xi1 xi2 ∧ handyZeta xi1 xi2 < 1 := by
  have hdiff : 0 < xi2 - xi1 := sub_pos.mpr (hxi1.trans hxi2)
  rw [handyZeta_def, div_lt_one hdiff]
  exact ⟨div_pos (neg_pos.mpr hxi1) hdiff, by linarith⟩

/-- At $z = \zeta$, the per-capita growth rate satisfies $G(\zeta) = 0$ when $\xi_1 < 0 < \xi_2$. -/
theorem handyG_handyZeta {xi1 xi2 : ℝ} (hxi1 : xi1 < 0) (hxi2 : 0 < xi2) :
    handyG xi1 xi2 (handyZeta xi1 xi2) = 0 := by
  have hdiff : 0 < xi2 - xi1 := sub_pos.mpr (hxi1.trans hxi2)
  have hle : handyZeta xi1 xi2 ≤ 1 := (handyZeta_mem_Ioo hxi1 hxi2).2.le
  rw [handyG_def, min_eq_right hle, handyZeta_def]
  field_simp [hdiff.ne']
  ring

/-- Time-varying parameter conditions (`Eq. (5.8)`) for the Elite-dominated HANDY* model:
$\lambda, \gamma, \varepsilon, \rho, \nu, \kappa : [0, \infty) \to \mathbb{R}$ are bounded $C^1$
functions with bounded derivatives, positive infima (`inf κ > 1`), and constants $\sigma > 0$,
$\xi_1 < 0 < \xi_2$. -/
def IsHandyStarParams (lam gam eps rho nu kap : ℝ → ℝ) (sigma xi1 xi2 : ℝ) : Prop :=
  ContDiffOn ℝ 1 lam (Ici 0) ∧ ContDiffOn ℝ 1 gam (Ici 0) ∧
  ContDiffOn ℝ 1 eps (Ici 0) ∧ ContDiffOn ℝ 1 rho (Ici 0) ∧
  ContDiffOn ℝ 1 nu (Ici 0) ∧ ContDiffOn ℝ 1 kap (Ici 0) ∧
  (∃ M : ℝ, ∀ t ≥ 0,
    |lam t| ≤ M ∧ |gam t| ≤ M ∧ |eps t| ≤ M ∧ |rho t| ≤ M ∧ |nu t| ≤ M ∧ |kap t| ≤ M ∧
    |derivWithin lam (Ici 0) t| ≤ M ∧ |derivWithin gam (Ici 0) t| ≤ M ∧
    |derivWithin eps (Ici 0) t| ≤ M ∧ |derivWithin rho (Ici 0) t| ≤ M ∧
    |derivWithin nu (Ici 0) t| ≤ M ∧ |derivWithin kap (Ici 0) t| ≤ M) ∧
  BddBelow (lam '' Ici 0) ∧ 0 < sInf (lam '' Ici 0) ∧
  BddBelow (gam '' Ici 0) ∧ 0 < sInf (gam '' Ici 0) ∧
  BddBelow (eps '' Ici 0) ∧ 0 < sInf (eps '' Ici 0) ∧
  BddBelow (rho '' Ici 0) ∧ 0 < sInf (rho '' Ici 0) ∧
  BddBelow (nu '' Ici 0) ∧ 0 < sInf (nu '' Ici 0) ∧
  BddBelow (kap '' Ici 0) ∧ 1 < sInf (kap '' Ici 0) ∧
  0 < sigma ∧ xi1 < 0 ∧ 0 < xi2

/-- Definitional equality for `Papers.arxiv_1908_02870.IsHandyStarParams`. -/
lemma isHandyStarParams_def (lam gam eps rho nu kap : ℝ → ℝ) (sigma xi1 xi2 : ℝ) :
    IsHandyStarParams lam gam eps rho nu kap sigma xi1 xi2 =
      (ContDiffOn ℝ 1 lam (Ici 0) ∧ ContDiffOn ℝ 1 gam (Ici 0) ∧
      ContDiffOn ℝ 1 eps (Ici 0) ∧ ContDiffOn ℝ 1 rho (Ici 0) ∧
      ContDiffOn ℝ 1 nu (Ici 0) ∧ ContDiffOn ℝ 1 kap (Ici 0) ∧
      (∃ M : ℝ, ∀ t ≥ 0,
        |lam t| ≤ M ∧ |gam t| ≤ M ∧ |eps t| ≤ M ∧ |rho t| ≤ M ∧ |nu t| ≤ M ∧ |kap t| ≤ M ∧
        |derivWithin lam (Ici 0) t| ≤ M ∧ |derivWithin gam (Ici 0) t| ≤ M ∧
        |derivWithin eps (Ici 0) t| ≤ M ∧ |derivWithin rho (Ici 0) t| ≤ M ∧
        |derivWithin nu (Ici 0) t| ≤ M ∧ |derivWithin kap (Ici 0) t| ≤ M) ∧
      BddBelow (lam '' Ici 0) ∧ 0 < sInf (lam '' Ici 0) ∧
      BddBelow (gam '' Ici 0) ∧ 0 < sInf (gam '' Ici 0) ∧
      BddBelow (eps '' Ici 0) ∧ 0 < sInf (eps '' Ici 0) ∧
      BddBelow (rho '' Ici 0) ∧ 0 < sInf (rho '' Ici 0) ∧
      BddBelow (nu '' Ici 0) ∧ 0 < sInf (nu '' Ici 0) ∧
      BddBelow (kap '' Ici 0) ∧ 1 < sInf (kap '' Ici 0) ∧
      0 < sigma ∧ xi1 < 0 ∧ 0 < xi2) := rfl

/-- Any constant Elite-dominated HANDY parameter tuple (`IsHandyParams`) yields a valid
`IsHandyStarParams` instance. -/
theorem IsHandyStarParams.of_isHandyParams {lam gam eps rho nu sigma kap xi1 xi2 : ℝ}
    (hp : IsHandyParams lam gam eps rho nu sigma kap xi1 xi2) :
    IsHandyStarParams (fun _ ↦ lam) (fun _ ↦ gam) (fun _ ↦ eps) (fun _ ↦ rho) (fun _ ↦ nu)
      (fun _ ↦ kap) sigma xi1 xi2 := by
  rcases hp with ⟨hlam, hgam, heps, hrho, hnu, hsigma, hkap, hxi1, hxi2⟩
  have himg : ∀ c : ℝ, (fun _ : ℝ ↦ c) '' Ici 0 = {c} := fun c ↦ by
    ext x; simp
  have hdrv : ∀ (c t : ℝ), 0 ≤ t → derivWithin (fun _ : ℝ ↦ c) (Ici 0) t = 0 := fun c t ht ↦
    (hasDerivAt_const t c).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 t ht)
  refine ⟨contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const,
    contDiffOn_const, contDiffOn_const, ?_, ?_⟩
  · refine ⟨max (max lam gam) (max (max eps rho) (max nu kap)), fun t ht ↦ ?_⟩
    rw [hdrv lam t ht, hdrv gam t ht, hdrv eps t ht, hdrv rho t ht, hdrv nu t ht, hdrv kap t ht,
      abs_zero, abs_of_pos hlam, abs_of_pos hgam, abs_of_pos heps, abs_of_pos hrho,
      abs_of_pos hnu, abs_of_pos (zero_lt_one.trans hkap)]
    have hnn : 0 ≤ max (max lam gam) (max (max eps rho) (max nu kap)) := by positivity
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hnn, hnn, hnn, hnn, hnn, hnn⟩
    · exact (le_max_left _ _).trans (le_max_left _ _)
    · exact (le_max_right _ _).trans (le_max_left _ _)
    · exact ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
    · exact ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
    · exact ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
    · exact ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  · simp only [himg, bddBelow_singleton, csInf_singleton, true_and]
    exact ⟨hlam, hgam, heps, hrho, hnu, hkap, hsigma, hxi1, hxi2⟩

section ParamsAccessors

variable {lam gam eps rho nu kap : ℝ → ℝ} {sigma xi1 xi2 : ℝ}

/-- Extract `ContDiffOn ℝ 1 lam (Ici 0)` from `IsHandyStarParams`. -/
theorem IsHandyStarParams.contDiffOn_lam
    (hp : IsHandyStarParams lam gam eps rho nu kap sigma xi1 xi2) :
    ContDiffOn ℝ 1 lam (Ici 0) := hp.1

/-- Extract `ContDiffOn ℝ 1 gam (Ici 0)` from `IsHandyStarParams`. -/
theorem IsHandyStarParams.contDiffOn_gam
    (hp : IsHandyStarParams lam gam eps rho nu kap sigma xi1 xi2) :
    ContDiffOn ℝ 1 gam (Ici 0) := hp.2.1

/-- Extract `ContDiffOn ℝ 1 eps (Ici 0)` from `IsHandyStarParams`. -/
theorem IsHandyStarParams.contDiffOn_eps
    (hp : IsHandyStarParams lam gam eps rho nu kap sigma xi1 xi2) :
    ContDiffOn ℝ 1 eps (Ici 0) := hp.2.2.1

/-- Extract `ContDiffOn ℝ 1 rho (Ici 0)` from `IsHandyStarParams`. -/
theorem IsHandyStarParams.contDiffOn_rho
    (hp : IsHandyStarParams lam gam eps rho nu kap sigma xi1 xi2) :
    ContDiffOn ℝ 1 rho (Ici 0) := hp.2.2.2.1

/-- Extract `ContDiffOn ℝ 1 nu (Ici 0)` from `IsHandyStarParams`. -/
theorem IsHandyStarParams.contDiffOn_nu
    (hp : IsHandyStarParams lam gam eps rho nu kap sigma xi1 xi2) :
    ContDiffOn ℝ 1 nu (Ici 0) := hp.2.2.2.2.1

/-- Extract `ContDiffOn ℝ 1 kap (Ici 0)` from `IsHandyStarParams`. -/
theorem IsHandyStarParams.contDiffOn_kap
    (hp : IsHandyStarParams lam gam eps rho nu kap sigma xi1 xi2) :
    ContDiffOn ℝ 1 kap (Ici 0) := hp.2.2.2.2.2.1

/-- Extract uniform parameter and derivative bounds from `IsHandyStarParams`. -/
theorem IsHandyStarParams.bounds (hp : IsHandyStarParams lam gam eps rho nu kap sigma xi1 xi2) :
    ∃ M : ℝ, ∀ t ≥ 0,
      |lam t| ≤ M ∧ |gam t| ≤ M ∧ |eps t| ≤ M ∧ |rho t| ≤ M ∧ |nu t| ≤ M ∧ |kap t| ≤ M ∧
      |derivWithin lam (Ici 0) t| ≤ M ∧ |derivWithin gam (Ici 0) t| ≤ M ∧
      |derivWithin eps (Ici 0) t| ≤ M ∧ |derivWithin rho (Ici 0) t| ≤ M ∧
      |derivWithin nu (Ici 0) t| ≤ M ∧ |derivWithin kap (Ici 0) t| ≤ M :=
  hp.2.2.2.2.2.2.1

/-- Extract `BddBelow (lam '' Ici 0)` from `IsHandyStarParams`. -/
theorem IsHandyStarParams.bddBelow_lam
    (hp : IsHandyStarParams lam gam eps rho nu kap sigma xi1 xi2) :
    BddBelow (lam '' Ici 0) :=
  hp.2.2.2.2.2.2.2.1

/-- Extract `0 < sInf (lam '' Ici 0)` from `IsHandyStarParams`. -/
theorem IsHandyStarParams.inf_lam_pos
    (hp : IsHandyStarParams lam gam eps rho nu kap sigma xi1 xi2) :
    0 < sInf (lam '' Ici 0) :=
  hp.2.2.2.2.2.2.2.2.1

/-- Extract `BddBelow (gam '' Ici 0)` from `IsHandyStarParams`. -/
theorem IsHandyStarParams.bddBelow_gam
    (hp : IsHandyStarParams lam gam eps rho nu kap sigma xi1 xi2) :
    BddBelow (gam '' Ici 0) :=
  hp.2.2.2.2.2.2.2.2.2.1

/-- Extract `0 < sInf (gam '' Ici 0)` from `IsHandyStarParams`. -/
theorem IsHandyStarParams.inf_gam_pos
    (hp : IsHandyStarParams lam gam eps rho nu kap sigma xi1 xi2) :
    0 < sInf (gam '' Ici 0) :=
  hp.2.2.2.2.2.2.2.2.2.2.1

/-- Extract `BddBelow (eps '' Ici 0)` from `IsHandyStarParams`. -/
theorem IsHandyStarParams.bddBelow_eps
    (hp : IsHandyStarParams lam gam eps rho nu kap sigma xi1 xi2) :
    BddBelow (eps '' Ici 0) :=
  hp.2.2.2.2.2.2.2.2.2.2.2.1

/-- Extract `0 < sInf (eps '' Ici 0)` from `IsHandyStarParams`. -/
theorem IsHandyStarParams.inf_eps_pos
    (hp : IsHandyStarParams lam gam eps rho nu kap sigma xi1 xi2) :
    0 < sInf (eps '' Ici 0) :=
  hp.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- Extract `BddBelow (rho '' Ici 0)` from `IsHandyStarParams`. -/
theorem IsHandyStarParams.bddBelow_rho
    (hp : IsHandyStarParams lam gam eps rho nu kap sigma xi1 xi2) :
    BddBelow (rho '' Ici 0) :=
  hp.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- Extract `0 < sInf (rho '' Ici 0)` from `IsHandyStarParams`. -/
theorem IsHandyStarParams.inf_rho_pos
    (hp : IsHandyStarParams lam gam eps rho nu kap sigma xi1 xi2) :
    0 < sInf (rho '' Ici 0) :=
  hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- Extract `BddBelow (nu '' Ici 0)` from `IsHandyStarParams`. -/
theorem IsHandyStarParams.bddBelow_nu
    (hp : IsHandyStarParams lam gam eps rho nu kap sigma xi1 xi2) :
    BddBelow (nu '' Ici 0) :=
  hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- Extract `0 < sInf (nu '' Ici 0)` from `IsHandyStarParams`. -/
theorem IsHandyStarParams.inf_nu_pos
    (hp : IsHandyStarParams lam gam eps rho nu kap sigma xi1 xi2) :
    0 < sInf (nu '' Ici 0) :=
  hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- Extract `BddBelow (kap '' Ici 0)` from `IsHandyStarParams`. -/
theorem IsHandyStarParams.bddBelow_kap
    (hp : IsHandyStarParams lam gam eps rho nu kap sigma xi1 xi2) :
    BddBelow (kap '' Ici 0) :=
  hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- Extract `1 < sInf (kap '' Ici 0)` from `IsHandyStarParams`. -/
theorem IsHandyStarParams.inf_kap_gt_one
    (hp : IsHandyStarParams lam gam eps rho nu kap sigma xi1 xi2) :
    1 < sInf (kap '' Ici 0) :=
  hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- Lower bound `sInf (lam '' Ici 0) ≤ lam t` for `t ≥ 0`. -/
theorem IsHandyStarParams.inf_lam_le (hp : IsHandyStarParams lam gam eps rho nu kap sigma xi1 xi2)
    {t : ℝ} (ht : 0 ≤ t) : sInf (lam '' Ici 0) ≤ lam t :=
  csInf_le hp.bddBelow_lam ⟨t, ht, rfl⟩

/-- Lower bound `sInf (gam '' Ici 0) ≤ gam t` for `t ≥ 0`. -/
theorem IsHandyStarParams.inf_gam_le (hp : IsHandyStarParams lam gam eps rho nu kap sigma xi1 xi2)
    {t : ℝ} (ht : 0 ≤ t) : sInf (gam '' Ici 0) ≤ gam t :=
  csInf_le hp.bddBelow_gam ⟨t, ht, rfl⟩

/-- Lower bound `sInf (eps '' Ici 0) ≤ eps t` for `t ≥ 0`. -/
theorem IsHandyStarParams.inf_eps_le (hp : IsHandyStarParams lam gam eps rho nu kap sigma xi1 xi2)
    {t : ℝ} (ht : 0 ≤ t) : sInf (eps '' Ici 0) ≤ eps t :=
  csInf_le hp.bddBelow_eps ⟨t, ht, rfl⟩

/-- Lower bound `sInf (rho '' Ici 0) ≤ rho t` for `t ≥ 0`. -/
theorem IsHandyStarParams.inf_rho_le (hp : IsHandyStarParams lam gam eps rho nu kap sigma xi1 xi2)
    {t : ℝ} (ht : 0 ≤ t) : sInf (rho '' Ici 0) ≤ rho t :=
  csInf_le hp.bddBelow_rho ⟨t, ht, rfl⟩

/-- Lower bound `sInf (nu '' Ici 0) ≤ nu t` for `t ≥ 0`. -/
theorem IsHandyStarParams.inf_nu_le (hp : IsHandyStarParams lam gam eps rho nu kap sigma xi1 xi2)
    {t : ℝ} (ht : 0 ≤ t) : sInf (nu '' Ici 0) ≤ nu t :=
  csInf_le hp.bddBelow_nu ⟨t, ht, rfl⟩

/-- Lower bound `sInf (kap '' Ici 0) ≤ kap t` for `t ≥ 0`. -/
theorem IsHandyStarParams.inf_kap_le (hp : IsHandyStarParams lam gam eps rho nu kap sigma xi1 xi2)
    {t : ℝ} (ht : 0 ≤ t) : sInf (kap '' Ici 0) ≤ kap t :=
  csInf_le hp.bddBelow_kap ⟨t, ht, rfl⟩

/-- Positivity of `lam t` for `t ≥ 0`. -/
theorem IsHandyStarParams.lam_pos (hp : IsHandyStarParams lam gam eps rho nu kap sigma xi1 xi2)
    {t : ℝ} (ht : 0 ≤ t) : 0 < lam t :=
  lt_of_lt_of_le hp.inf_lam_pos (hp.inf_lam_le ht)

/-- Positivity of `gam t` for `t ≥ 0`. -/
theorem IsHandyStarParams.gam_pos (hp : IsHandyStarParams lam gam eps rho nu kap sigma xi1 xi2)
    {t : ℝ} (ht : 0 ≤ t) : 0 < gam t :=
  lt_of_lt_of_le hp.inf_gam_pos (hp.inf_gam_le ht)

/-- Positivity of `eps t` for `t ≥ 0`. -/
theorem IsHandyStarParams.eps_pos (hp : IsHandyStarParams lam gam eps rho nu kap sigma xi1 xi2)
    {t : ℝ} (ht : 0 ≤ t) : 0 < eps t :=
  lt_of_lt_of_le hp.inf_eps_pos (hp.inf_eps_le ht)

/-- Positivity of `rho t` for `t ≥ 0`. -/
theorem IsHandyStarParams.rho_pos (hp : IsHandyStarParams lam gam eps rho nu kap sigma xi1 xi2)
    {t : ℝ} (ht : 0 ≤ t) : 0 < rho t :=
  lt_of_lt_of_le hp.inf_rho_pos (hp.inf_rho_le ht)

/-- Positivity of `nu t` for `t ≥ 0`. -/
theorem IsHandyStarParams.nu_pos (hp : IsHandyStarParams lam gam eps rho nu kap sigma xi1 xi2)
    {t : ℝ} (ht : 0 ≤ t) : 0 < nu t :=
  lt_of_lt_of_le hp.inf_nu_pos (hp.inf_nu_le ht)

/-- Strict lower bound `1 < kap t` for `t ≥ 0`. -/
theorem IsHandyStarParams.one_lt_kap (hp : IsHandyStarParams lam gam eps rho nu kap sigma xi1 xi2)
    {t : ℝ} (ht : 0 ≤ t) : 1 < kap t :=
  lt_of_lt_of_le hp.inf_kap_gt_one (hp.inf_kap_le ht)

/-- Positivity of `sigma`. -/
theorem IsHandyStarParams.sigma_pos
    (hp : IsHandyStarParams lam gam eps rho nu kap sigma xi1 xi2) :
    0 < sigma :=
  hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- Strict negativity of `xi1`. -/
theorem IsHandyStarParams.xi1_neg
    (hp : IsHandyStarParams lam gam eps rho nu kap sigma xi1 xi2) :
    xi1 < 0 :=
  hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- Strict positivity of `xi2`. -/
theorem IsHandyStarParams.xi2_pos
    (hp : IsHandyStarParams lam gam eps rho nu kap sigma xi1 xi2) :
    0 < xi2 :=
  hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

end ParamsAccessors

/-- A curve $(B_{Env}, B_{Stor}, C, E) : [0, \infty) \to [0, \infty)^4$ is a HANDY* trajectory
(`Eq. (5.1)`) if it is $C^1$ on $[0, \infty)$, remains in the nonnegative orthant, and
solves the four-dimensional HANDY differential equations with time-varying parameters. -/
def IsHandyStarTrajectory (lam gam eps rho nu kap : ℝ → ℝ) (sigma xi1 xi2 : ℝ)
    (BEnv BStor C E : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 BEnv (Ici 0) ∧ ContDiffOn ℝ 1 BStor (Ici 0) ∧
    ContDiffOn ℝ 1 C (Ici 0) ∧ ContDiffOn ℝ 1 E (Ici 0) ∧
    (∀ t ≥ 0, 0 ≤ BEnv t ∧ 0 ≤ BStor t ∧ 0 ≤ C t ∧ 0 ≤ E t) ∧
    ∀ t ≥ 0,
      derivWithin BEnv (Ici 0) t = handyQ (gam t) (lam t) (BEnv t) - nu t * BEnv t * C t ∧
      derivWithin BStor (Ici 0) t =
        nu t * BEnv t * C t - handyF sigma (rho t) (kap t) (BStor t) (C t) (E t) -
          eps t * BStor t ∧
      derivWithin C (Ici 0) t =
        handyG xi1 xi2 (handyZ (rho t) (kap t) (BStor t) (C t) (E t)) * C t ∧
      derivWithin E (Ici 0) t =
        handyG xi1 xi2 (kap t * handyZ (rho t) (kap t) (BStor t) (C t) (E t)) * E t

/-- Definitional equality for `Papers.arxiv_1908_02870.IsHandyStarTrajectory`. -/
lemma isHandyStarTrajectory_def (lam gam eps rho nu kap : ℝ → ℝ) (sigma xi1 xi2 : ℝ)
    (BEnv BStor C E : ℝ → ℝ) :
    IsHandyStarTrajectory lam gam eps rho nu kap sigma xi1 xi2 BEnv BStor C E =
      (ContDiffOn ℝ 1 BEnv (Ici 0) ∧ ContDiffOn ℝ 1 BStor (Ici 0) ∧
        ContDiffOn ℝ 1 C (Ici 0) ∧ ContDiffOn ℝ 1 E (Ici 0) ∧
        (∀ t ≥ 0, 0 ≤ BEnv t ∧ 0 ≤ BStor t ∧ 0 ≤ C t ∧ 0 ≤ E t) ∧
        ∀ t ≥ 0,
          derivWithin BEnv (Ici 0) t = handyQ (gam t) (lam t) (BEnv t) - nu t * BEnv t * C t ∧
          derivWithin BStor (Ici 0) t =
            nu t * BEnv t * C t - handyF sigma (rho t) (kap t) (BStor t) (C t) (E t) -
              eps t * BStor t ∧
          derivWithin C (Ici 0) t =
            handyG xi1 xi2 (handyZ (rho t) (kap t) (BStor t) (C t) (E t)) * C t ∧
          derivWithin E (Ici 0) t =
            handyG xi1 xi2 (kap t * handyZ (rho t) (kap t) (BStor t) (C t) (E t)) * E t) := rfl

section TrajectoryAccessors

variable {lam gam eps rho nu kap : ℝ → ℝ} {sigma xi1 xi2 : ℝ} {BEnv BStor C E : ℝ → ℝ}

/-- Extract `ContDiffOn ℝ 1 BEnv (Ici 0)` from `IsHandyStarTrajectory`. -/
theorem IsHandyStarTrajectory.contDiffOn_BEnv
    (h : IsHandyStarTrajectory lam gam eps rho nu kap sigma xi1 xi2 BEnv BStor C E) :
    ContDiffOn ℝ 1 BEnv (Ici 0) := h.1

/-- Extract `ContDiffOn ℝ 1 BStor (Ici 0)` from `IsHandyStarTrajectory`. -/
theorem IsHandyStarTrajectory.contDiffOn_BStor
    (h : IsHandyStarTrajectory lam gam eps rho nu kap sigma xi1 xi2 BEnv BStor C E) :
    ContDiffOn ℝ 1 BStor (Ici 0) := h.2.1

/-- Extract `ContDiffOn ℝ 1 C (Ici 0)` from `IsHandyStarTrajectory`. -/
theorem IsHandyStarTrajectory.contDiffOn_C
    (h : IsHandyStarTrajectory lam gam eps rho nu kap sigma xi1 xi2 BEnv BStor C E) :
    ContDiffOn ℝ 1 C (Ici 0) := h.2.2.1

/-- Extract `ContDiffOn ℝ 1 E (Ici 0)` from `IsHandyStarTrajectory`. -/
theorem IsHandyStarTrajectory.contDiffOn_E
    (h : IsHandyStarTrajectory lam gam eps rho nu kap sigma xi1 xi2 BEnv BStor C E) :
    ContDiffOn ℝ 1 E (Ici 0) := h.2.2.2.1

/-- Extract coordinatewise nonnegativity on `[0, ∞)` from `IsHandyStarTrajectory`. -/
theorem IsHandyStarTrajectory.nonneg
    (h : IsHandyStarTrajectory lam gam eps rho nu kap sigma xi1 xi2 BEnv BStor C E) :
    ∀ t ≥ 0, 0 ≤ BEnv t ∧ 0 ≤ BStor t ∧ 0 ≤ C t ∧ 0 ≤ E t := h.2.2.2.2.1

/-- Extract the ODE system identities on `[0, ∞)` from `IsHandyStarTrajectory`. -/
theorem IsHandyStarTrajectory.ode
    (h : IsHandyStarTrajectory lam gam eps rho nu kap sigma xi1 xi2 BEnv BStor C E) :
    ∀ t ≥ 0,
      derivWithin BEnv (Ici 0) t = handyQ (gam t) (lam t) (BEnv t) - nu t * BEnv t * C t ∧
      derivWithin BStor (Ici 0) t =
        nu t * BEnv t * C t - handyF sigma (rho t) (kap t) (BStor t) (C t) (E t) -
          eps t * BStor t ∧
      derivWithin C (Ici 0) t =
        handyG xi1 xi2 (handyZ (rho t) (kap t) (BStor t) (C t) (E t)) * C t ∧
      derivWithin E (Ici 0) t =
        handyG xi1 xi2 (kap t * handyZ (rho t) (kap t) (BStor t) (C t) (E t)) * E t :=
  h.2.2.2.2.2

end TrajectoryAccessors

private lemma hasDerivWithinAt_of_contDiffOn {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Ici 0))
    {t : ℝ} (ht : 0 ≤ t) : HasDerivWithinAt f (derivWithin f (Ici 0) t) (Ici 0) t :=
  ((hf.differentiableOn one_ne_zero) t ht).hasDerivWithinAt

/-! ### 2. Positivity Propagation along HANDY* Trajectories -/

/-- **Positivity propagation along HANDY* trajectories**: starting from $B(0) = B_{Env}(0) +
B_{Stor}(0) > 0$, $C(0) > 0$, and $E(0) > 0$, every HANDY* trajectory keeps $B(t) > 0$,
$C(t) > 0$, and $E(t) > 0$ for all $t \ge 0$ (in particular covering $B_{Stor}(0) = 0$). -/
theorem handyStar_pos_of_init {lam gam eps rho nu kap : ℝ → ℝ} {sigma xi1 xi2 : ℝ}
    {BEnv BStor C E : ℝ → ℝ}
    (hp : IsHandyStarParams lam gam eps rho nu kap sigma xi1 xi2)
    (htraj : IsHandyStarTrajectory lam gam eps rho nu kap sigma xi1 xi2 BEnv BStor C E)
    (hB0 : 0 < BEnv 0 + BStor 0) (hC0 : 0 < C 0) (hE0 : 0 < E 0) :
    ∀ t ≥ 0, 0 < BEnv t + BStor t ∧ 0 < C t ∧ 0 < E t := by
  have hBE_cd := htraj.contDiffOn_BEnv
  have hBS_cd := htraj.contDiffOn_BStor
  have hC_cd := htraj.contDiffOn_C
  have hE_cd := htraj.contDiffOn_E
  have hnonneg := htraj.nonneg
  have hode := htraj.ode
  have hxi_diff : 0 < xi2 - xi1 := sub_pos.mpr (hp.xi1_neg.trans hp.xi2_pos)
  have hexp_pos_bound : ∀ (f : ℝ → ℝ) (K : ℝ), ContDiffOn ℝ 1 f (Ici 0) →
      (∀ t ≥ 0, 0 ≤ f t) → 0 < f 0 →
      (∀ t ≥ 0, -K * f t ≤ derivWithin f (Ici 0) t) → ∀ t ≥ 0, 0 < f t := by
    intro f K hf_cd hf_nn hf0 hderiv t ht
    let g : ℝ → ℝ := fun s ↦ f s * Real.exp (K * s)
    have hg_cont : ContinuousOn g (Ici 0) :=
      hf_cd.continuousOn.mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
    have hg_mono : MonotoneOn g (Ici 0) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) hg_cont (f' := fun s ↦
        derivWithin f (Ici 0) s * Real.exp (K * s) + f s * (Real.exp (K * s) * K)) ?_ ?_
      · intro s hs
        rw [interior_Ici] at hs ⊢
        have hfd := (hasDerivWithinAt_of_contDiffOn hf_cd hs.le).mono Ioi_subset_Ici_self
        have hed : HasDerivWithinAt (fun r ↦ Real.exp (K * r)) (Real.exp (K * s) * K)
            (Ioi 0) s := by
          simpa using (((hasDerivAt_id s).const_mul K).exp).hasDerivWithinAt (s := Ioi 0)
        exact hfd.fun_mul hed
      · intro s hs
        rw [interior_Ici] at hs
        have h1 : (derivWithin f (Ici 0) s + K * f s) * Real.exp (K * s) ≥ 0 :=
          mul_nonneg (by linarith [hderiv s hs.le]) (Real.exp_pos _).le
        linarith
    have hle : f 0 ≤ f t * Real.exp (K * t) := by
      simpa only [g, mul_zero, Real.exp_zero, mul_one] using hg_mono le_rfl ht ht
    have hpos : 0 < f t * Real.exp (K * t) := lt_of_lt_of_le hf0 hle
    exact pos_of_mul_pos_left hpos (Real.exp_pos _).le
  have hZ_nn : ∀ t ≥ 0, 0 ≤ handyZ (rho t) (kap t) (BStor t) (C t) (E t) := fun t ht ↦ by
    rw [handyZ_def]
    have hn := hnonneg t ht
    have hden_nn : 0 ≤ C t + kap t * E t :=
      add_nonneg hn.2.2.1 (mul_nonneg (zero_le_one.trans (hp.one_lt_kap ht).le) hn.2.2.2)
    exact div_nonneg (div_nonneg hn.2.1 (hp.rho_pos ht).le) hden_nn
  have hC_pos : ∀ t ≥ 0, 0 < C t := hexp_pos_bound C (-xi1) hC_cd
    (fun t ht ↦ (hnonneg t ht).2.2.1) hC0 fun t ht ↦ by
      rw [(hode t ht).2.2.1, handyG_def]
      have hmin : 0 ≤ min 1 (handyZ (rho t) (kap t) (BStor t) (C t) (E t)) :=
        le_min zero_le_one (hZ_nn t ht)
      have hg : xi1 ≤ xi1 + (xi2 - xi1) *
          min 1 (handyZ (rho t) (kap t) (BStor t) (C t) (E t)) := by
        linarith [mul_nonneg hxi_diff.le hmin]
      have hnn := (hnonneg t ht).2.2.1
      nlinarith
  have hE_pos : ∀ t ≥ 0, 0 < E t := hexp_pos_bound E (-xi1) hE_cd
    (fun t ht ↦ (hnonneg t ht).2.2.2) hE0 fun t ht ↦ by
      rw [(hode t ht).2.2.2, handyG_def]
      have hmin : 0 ≤ min 1 (kap t * handyZ (rho t) (kap t) (BStor t) (C t) (E t)) :=
        le_min zero_le_one
          (mul_nonneg (zero_le_one.trans (hp.one_lt_kap ht).le) (hZ_nn t ht))
      have hg : xi1 ≤ xi1 + (xi2 - xi1) *
          min 1 (kap t * handyZ (rho t) (kap t) (BStor t) (C t) (E t)) := by
        linarith [mul_nonneg hxi_diff.le hmin]
      have hnn := (hnonneg t ht).2.2.2
      nlinarith
  intro t ht
  refine ⟨?_, hC_pos t ht, hE_pos t ht⟩
  rcases (hnonneg 0 le_rfl).1.eq_or_lt with hBE0 | hBE_pos
  · have hBS0 : 0 < BStor 0 := by linarith
    obtain ⟨M, hM⟩ := hp.bounds
    let K : ℝ := sigma / sInf (rho '' Ici 0) + max M 0
    have hBS_pos : ∀ s ≥ 0, 0 < BStor s := hexp_pos_bound BStor K hBS_cd
      (fun s hs ↦ (hnonneg s hs).2.1) hBS0 fun s hs ↦ by
        rw [(hode s hs).2.1]
        have hn := hnonneg s hs
        have hH_nn : 0 ≤ nu s * BEnv s * C s :=
          mul_nonneg (mul_nonneg (hp.nu_pos hs).le hn.1) hn.2.2.1
        have hF_ub : handyF sigma (rho s) (kap s) (BStor s) (C s) (E s) ≤
            (sigma / sInf (rho '' Ici 0)) * BStor s := by
          rw [handyF_def]
          have h1 : min (C s + kap s * E s) (BStor s / rho s) ≤ BStor s / rho s :=
            min_le_right _ _
          have h2 : BStor s / rho s ≤ BStor s / sInf (rho '' Ici 0) :=
            div_le_div_of_nonneg_left hn.2.1 hp.inf_rho_pos (hp.inf_rho_le hs)
          calc sigma * min (C s + kap s * E s) (BStor s / rho s)
              ≤ sigma * (BStor s / sInf (rho '' Ici 0)) :=
                  mul_le_mul_of_nonneg_left (h1.trans h2) hp.sigma_pos.le
            _ = (sigma / sInf (rho '' Ici 0)) * BStor s := by ring
        have heps_ub : eps s ≤ max M 0 :=
          ((le_abs_self _).trans (hM s hs).2.2.1).trans (le_max_left _ _)
        have hepsB : eps s * BStor s ≤ max M 0 * BStor s :=
          mul_le_mul_of_nonneg_right heps_ub hn.2.1
        dsimp [K]
        linarith
    linarith [(hnonneg t ht).1, hBS_pos t ht]
  · let rateB : ℝ → ℝ := fun s ↦ gam s * (1 - BEnv s / lam s) - nu s * C s
    have hrate_cont : ContinuousOn rateB (Icc 0 t) := by
      have hsub : Icc (0 : ℝ) t ⊆ Ici 0 := Icc_subset_Ici_self
      have hlam_c := hp.contDiffOn_lam.continuousOn.mono hsub
      have hgam_c := hp.contDiffOn_gam.continuousOn.mono hsub
      have hnu_c := hp.contDiffOn_nu.continuousOn.mono hsub
      have hBE_c := hBE_cd.continuousOn.mono hsub
      have hC_c := hC_cd.continuousOn.mono hsub
      exact (hgam_c.mul (continuousOn_const.sub (hBE_c.div hlam_c fun s hs ↦
        (hp.lam_pos hs.1).ne'))).sub (hnu_c.mul hC_c)
    obtain ⟨KB, hKB⟩ := isCompact_Icc.exists_bound_of_continuousOn hrate_cont
    let K : ℝ := max KB 0
    let g : ℝ → ℝ := fun s ↦ BEnv s * Real.exp (K * s)
    have hg_cont : ContinuousOn g (Icc 0 t) :=
      (hBE_cd.continuousOn.mono Icc_subset_Ici_self).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
    have hg_mono : MonotoneOn g (Icc 0 t) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 t) hg_cont (f' := fun s ↦
        derivWithin BEnv (Ici 0) s * Real.exp (K * s) + BEnv s * (Real.exp (K * s) * K)) ?_ ?_
      · intro s hs
        rw [interior_Icc] at hs ⊢
        have hfd := (hasDerivWithinAt_of_contDiffOn hBE_cd hs.1.le).mono (s := Ioo 0 t)
          (fun _ h ↦ h.1.le)
        have hed : HasDerivWithinAt (fun r ↦ Real.exp (K * r)) (Real.exp (K * s) * K)
            (Ioo 0 t) s := by
          simpa using (((hasDerivAt_id s).const_mul K).exp).hasDerivWithinAt (s := Ioo 0 t)
        exact hfd.fun_mul hed
      · intro s hs
        rw [interior_Icc] at hs
        have hs0 : 0 ≤ s := hs.1.le
        have hrate_bd : |rateB s| ≤ KB := by
          simpa only [Real.norm_eq_abs] using hKB s (Ioo_subset_Icc_self hs)
        have hrate_lb : -K ≤ rateB s :=
          neg_le.mp ((neg_le_abs _).trans (hrate_bd.trans (le_max_left _ _)))
        have hBE_ode : derivWithin BEnv (Ici 0) s = BEnv s * rateB s := by
          rw [(hode s hs0).1, handyQ_def]; dsimp [rateB]; ring
        have h1 : 0 ≤ (rateB s + K) * BEnv s :=
          mul_nonneg (by linarith) (hnonneg s hs0).1
        have h2 : derivWithin BEnv (Ici 0) s * Real.exp (K * s) +
            BEnv s * (Real.exp (K * s) * K) =
            (rateB s + K) * BEnv s * Real.exp (K * s) := by
          rw [hBE_ode]; ring
        rw [h2]
        exact mul_nonneg h1 (Real.exp_pos _).le
    have hle : BEnv 0 ≤ BEnv t * Real.exp (K * t) := by
      simpa only [g, mul_zero, Real.exp_zero, mul_one] using
        hg_mono ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
    have hBE_t : 0 < BEnv t :=
      pos_of_mul_pos_left (lt_of_lt_of_le hBE_pos hle) (Real.exp_pos _).le
    linarith [(hnonneg t ht).2.1]

end HandyStar

end Papers.arxiv_1908_02870
