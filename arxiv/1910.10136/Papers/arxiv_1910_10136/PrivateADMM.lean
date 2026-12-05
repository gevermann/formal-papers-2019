module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vladimir Dvorkin, Pascal Van Hentenryck, Jalal Kazempour, Pierre Pinson, "Differentially Private
Distributed Optimal Power Flow", arXiv:1910.10136 (v1), https://arxiv.org/abs/1910.10136.
Original paper copyright (c) 2019 Vladimir Dvorkin, Pascal Van Hentenryck, Jalal Kazempour,
Pierre Pinson, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/
public import Papers.arxiv_1910_10136.DistributedOPF
import TauCeti.Probability.Distributions.Laplace.Affine

/-!
# Private Distributed OPF Algorithms (SP-ADMM and DP-ADMM)

Formalization of Section IV ("Private Distributed OPF Algorithms") and the multi-iteration
static-perturbation privacy discussion (`root.tex` line 236) of Vladimir Dvorkin, Pascal Van
Hentenryck, Jalal Kazempour, and Pierre Pinson, *Differentially Private Distributed Optimal Power
Flow* (`arXiv:1910.10136v1`), under standard Lean axioms.

## Main declarations

- **Closed-loop ADMM state recursion**: `combineBoundaryReleases`, `admmStateNext`,
  `continuous_admmStateNext`, `measurable_admmStateNext`, `admmStateFromHistory`,
  `measurable_admmStateFromHistory`, `admmClosedLoopQuery`, `measurable_admmClosedLoopQuery`.
- **Algorithms 1 and 2**: `spAdmmSingleIterMechanism`, `spAdmmDeterministicTrajectory`,
  `measurable_spAdmmDeterministicTrajectory`, `spAdmmTranscript`, `dpAdmmLocalScaleMechanism`,
  `dpAdmmFixedScaleTranscript`, `adaptiveLaplaceKernelVar`, `dpAdmmTwoBusLocalTranscript`.
- **Single-iteration privacy and counterexample (Theorem 3, Remarks 2–3)**:
  `theorem_dp_privacy_fixed_scale`, `theorem_dp_privacy_global`, `twoBusCounterexampleUniverse`,
  `baseAssumption_twoBusCounterexampleUniverse`, `twoBusCounterexample_localSens_eq`,
  `twoBusCounterexample_localSens_pos`, `twoBusCounterexample_localSens_da`,
  `twoBusCounterexample_localSens_db`, `counterexample_dp_admm_local_sensitivity_not_dp`.
- **Multi-iteration composition and counterexamples (Theorem 4, Algorithm 1)**:
  `theorem_dp_admm_composition_global`, `adaptiveTranscriptMeasure_map_zero`,
  `counterexample_dp_admm_multi_iter_local_not_dp`,
  `counterexample_dp_admm_twoBus_local_transcript_not_dp`,
  `spAdmmCounterexamplePeer`, `counterexample_sp_admm_two_iter_not_dp`.
- **Zonal feasibility preservation**: `admm_zonal_feasibility_preserved`,
  `admmClosedLoopQuery_zonal_feasibility_preserved`.

## Source correspondence

- Closed-loop ADMM updates (`root.tex` lines 341–345, Algorithm 1 lines 457–463, Algorithm 2
  lines 525–538): `combineBoundaryReleases`, `admmStateNext`, `admmStateFromHistory`,
  `admmClosedLoopQuery`.
- Algorithm 1 (SP-ADMM, `root.tex` lines 445–470) and Algorithm 2 (DP-ADMM, `root.tex`
  lines 515–545): `spAdmmSingleIterMechanism`, `spAdmmDeterministicTrajectory`,
  `spAdmmTranscript`, `dpAdmmLocalScaleMechanism`, `dpAdmmFixedScaleTranscript`,
  `dpAdmmTwoBusLocalTranscript`.
- Theorem 3 (including Eq. (4), `root.tex` lines 564–591) and Remarks 2–3 (lines 593–605):
  `theorem_dp_privacy_fixed_scale`, `theorem_dp_privacy_global`,
  `counterexample_dp_admm_local_sensitivity_not_dp`.
- Theorem 4 (`root.tex` lines 612–620): `theorem_dp_admm_composition_global`,
  `counterexample_dp_admm_multi_iter_local_not_dp`,
  `counterexample_dp_admm_twoBus_local_transcript_not_dp`.
- Multi-iteration static perturbation (`root.tex` lines 235–237):
  `counterexample_sp_admm_two_iter_not_dp`.
- Feasibility preservation (`root.tex` lines 622–625): `admm_zonal_feasibility_preserved`,
  `admmClosedLoopQuery_zonal_feasibility_preserved`.

## Implementation notes

See `README.md` (`## Formalization Notes`) for the scale-dependence discrepancy in literal
local-sensitivity calibration (Theorems 3–4, Eq. (4)) and the two-iteration static-perturbation
privacy discrepancy (`root.tex` lines 235–237), both established here on `twoBusConcreteNetwork`
under `BaseAssumption`.
-/

public section

namespace Papers.arxiv_1910_10136

open Matrix MeasureTheory ProbabilityTheory InformationTheory

/-! ### 1. Closed-Loop ADMM State Recursion -/

section ClosedLoopADMM
variable {V E Z : Type*} [Fintype V] [Fintype E] [Fintype Z] [DecidableEq V] [DecidableEq Z]
variable (net : DCOPFNetwork V E) (part : ZonalPartition V Z)

/-- Combines zone `z`'s boundary release `y_z` with peer zones' releases `y_peer` into a full
boundary-angle profile across all zones `z' : Z`. -/
def combineBoundaryReleases (z : Z) (y_z : ↥(boundaryNodes net part z) → ℝ)
    (y_peer : ∀ z' : Z, z' ≠ z → ↥(boundaryNodes net part z') → ℝ) (z' : Z) :
    ↥(boundaryNodes net part z') → ℝ :=
  if hz : z' = z then hz ▸ y_z else y_peer z' hz

@[simp, grind =] theorem combineBoundaryReleases_self (z : Z)
    (y_z : ↥(boundaryNodes net part z) → ℝ)
    (y_peer : ∀ z' : Z, z' ≠ z → ↥(boundaryNodes net part z') → ℝ) :
    combineBoundaryReleases net part z y_z y_peer z = y_z := by
  simp [combineBoundaryReleases]

@[simp, grind =] theorem combineBoundaryReleases_of_ne (z : Z)
    (y_z : ↥(boundaryNodes net part z) → ℝ)
    (y_peer : ∀ z' : Z, z' ≠ z → ↥(boundaryNodes net part z') → ℝ) {z' : Z} (hz : z' ≠ z) :
    combineBoundaryReleases net part z y_z y_peer z' = y_peer z' hz := by
  simp [combineBoundaryReleases, hz]

/-- Measurability of `combineBoundaryReleases` composed with measurable zone-`z` and peer maps. -/
theorem measurable_combineBoundaryReleases {α : Type*} [MeasurableSpace α] (z : Z)
    {f : α → ↥(boundaryNodes net part z) → ℝ}
    {g : α → ∀ z' : Z, z' ≠ z → ↥(boundaryNodes net part z') → ℝ}
    (hf : Measurable f) (hg : ∀ (z' : Z) (hz : z' ≠ z), Measurable (fun a ↦ g a z' hz)) :
    Measurable (fun a ↦ combineBoundaryReleases net part z (f a) (g a)) := by
  refine measurable_pi_iff.mpr fun z' ↦ ?_
  by_cases hz : z' = z
  · subst hz; simpa only [combineBoundaryReleases_self] using hf
  · simpa only [combineBoundaryReleases_of_ne net part z _ _ hz] using hg z' hz

/-- One-step ADMM consensus and dual update mapping `(θBar, μ)` and boundary releases `y_all` to
the next coordination state `(θBar', μ')`. -/
noncomputable def admmStateNext (ρ : ℝ)
    (state : (V → ℝ) × (∀ z' : Z, ↥(boundaryNodes net part z') → ℝ))
    (y_all : ∀ z' : Z, ↥(boundaryNodes net part z') → ℝ) :
    (V → ℝ) × (∀ z' : Z, ↥(boundaryNodes net part z') → ℝ) :=
  let θBar' := consensusUpdate net part ρ state.2 y_all
  (θBar', fun z' ↦ dualUpdate net part z' ρ (state.2 z') θBar' (y_all z'))

@[simp, grind =] theorem admmStateNext_fst (ρ : ℝ)
    (state : (V → ℝ) × (∀ z' : Z, ↥(boundaryNodes net part z') → ℝ))
    (y_all : ∀ z' : Z, ↥(boundaryNodes net part z') → ℝ) :
    (admmStateNext net part ρ state y_all).1 = consensusUpdate net part ρ state.2 y_all := by rfl

@[simp, grind =] theorem admmStateNext_snd (ρ : ℝ)
    (state : (V → ℝ) × (∀ z' : Z, ↥(boundaryNodes net part z') → ℝ))
    (y_all : ∀ z' : Z, ↥(boundaryNodes net part z') → ℝ) (z' : Z) :
    (admmStateNext net part ρ state y_all).2 z' =
      dualUpdate net part z' ρ (state.2 z')
        (consensusUpdate net part ρ state.2 y_all) (y_all z') := by rfl

/-- Joint continuity of `admmStateNext` in the current coordination state `(θBar, μ)` and boundary
releases `y_all`. -/
theorem continuous_admmStateNext (ρ : ℝ) :
    Continuous (fun p : ((V → ℝ) × (∀ z' : Z, ↥(boundaryNodes net part z') → ℝ)) ×
        (∀ z' : Z, ↥(boundaryNodes net part z') → ℝ) ↦
      admmStateNext net part ρ p.1 p.2) := by
  have hcons : Continuous (fun p : ((V → ℝ) × (∀ z' : Z, ↥(boundaryNodes net part z') → ℝ)) ×
      (∀ z' : Z, ↥(boundaryNodes net part z') → ℝ) ↦
      consensusUpdate net part ρ p.1.2 p.2) :=
    (continuous_consensusUpdate net part ρ).comp
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
  refine hcons.prodMk (continuous_pi fun z' ↦ ?_)
  have hg : Continuous (fun p : ((V → ℝ) × (∀ z' : Z, ↥(boundaryNodes net part z') → ℝ)) ×
      (∀ z' : Z, ↥(boundaryNodes net part z') → ℝ) ↦
      (p.1.2 z', consensusUpdate net part ρ p.1.2 p.2, p.2 z')) :=
    ((continuous_apply z').comp (continuous_snd.comp continuous_fst)).prodMk
      (hcons.prodMk ((continuous_apply z').comp continuous_snd))
  exact (continuous_dualUpdate net part z' ρ).comp hg

/-- Joint Borel measurability of `admmStateNext` in `(θBar, μ)` and `y_all`. -/
theorem measurable_admmStateNext (ρ : ℝ) :
    Measurable (fun p : ((V → ℝ) × (∀ z' : Z, ↥(boundaryNodes net part z') → ℝ)) ×
        (∀ z' : Z, ↥(boundaryNodes net part z') → ℝ) ↦
      admmStateNext net part ρ p.1 p.2) :=
  (continuous_admmStateNext net part ρ).measurable

/-- Closed-loop ADMM coordination state `(θBar^t, μ^t)` at round `t` induced by initial state
`(θBar₀, μ₀)`, peer policy `peer`, and zone `z`'s release history `hist : Fin t → _`. -/
noncomputable def admmStateFromHistory (z : Z) (ρ : ℝ) (θBar₀ : V → ℝ)
    (μ₀ : ∀ z' : Z, ↥(boundaryNodes net part z') → ℝ)
    (peer : ∀ s : ℕ, (Fin s → (↥(boundaryNodes net part z) → ℝ)) →
      ∀ z' : Z, z' ≠ z → ↥(boundaryNodes net part z') → ℝ) :
    (t : ℕ) → (Fin t → (↥(boundaryNodes net part z) → ℝ)) →
      (V → ℝ) × (∀ z' : Z, ↥(boundaryNodes net part z') → ℝ)
  | 0, _ => (θBar₀, μ₀)
  | t + 1, hist =>
      let prev := admmStateFromHistory z ρ θBar₀ μ₀ peer t (Fin.init hist)
      let y_all := combineBoundaryReleases net part z (hist (Fin.last t)) (peer t (Fin.init hist))
      admmStateNext net part ρ prev y_all

@[simp] theorem admmStateFromHistory_zero (z : Z) (ρ : ℝ) (θBar₀ : V → ℝ)
    (μ₀ : ∀ z' : Z, ↥(boundaryNodes net part z') → ℝ)
    (peer : ∀ s : ℕ, (Fin s → (↥(boundaryNodes net part z) → ℝ)) →
      ∀ z' : Z, z' ≠ z → ↥(boundaryNodes net part z') → ℝ)
    (hist : Fin 0 → (↥(boundaryNodes net part z) → ℝ)) :
    admmStateFromHistory net part z ρ θBar₀ μ₀ peer 0 hist = (θBar₀, μ₀) := by rfl

@[simp] theorem admmStateFromHistory_succ (z : Z) (ρ : ℝ) (θBar₀ : V → ℝ)
    (μ₀ : ∀ z' : Z, ↥(boundaryNodes net part z') → ℝ)
    (peer : ∀ s : ℕ, (Fin s → (↥(boundaryNodes net part z) → ℝ)) →
      ∀ z' : Z, z' ≠ z → ↥(boundaryNodes net part z') → ℝ)
    (t : ℕ) (hist : Fin (t + 1) → (↥(boundaryNodes net part z) → ℝ)) :
    admmStateFromHistory net part z ρ θBar₀ μ₀ peer (t + 1) hist =
      admmStateNext net part ρ
        (admmStateFromHistory net part z ρ θBar₀ μ₀ peer t (Fin.init hist))
        (combineBoundaryReleases net part z (hist (Fin.last t)) (peer t (Fin.init hist))) := by rfl

/-- Borel measurability of `admmStateFromHistory` when every peer response `peer s · z' hz` is
measurable. -/
theorem measurable_admmStateFromHistory {net : DCOPFNetwork V E} {part : ZonalPartition V Z}
    {z : Z} {ρ : ℝ} {θBar₀ : V → ℝ} {μ₀ : ∀ z' : Z, ↥(boundaryNodes net part z') → ℝ}
    {peer : ∀ s : ℕ, (Fin s → (↥(boundaryNodes net part z) → ℝ)) →
      ∀ z' : Z, z' ≠ z → ↥(boundaryNodes net part z') → ℝ}
    (hpeer : ∀ (s : ℕ) (z' : Z) (hz : z' ≠ z), Measurable (fun hist ↦ peer s hist z' hz))
    (t : ℕ) :
    Measurable (admmStateFromHistory net part z ρ θBar₀ μ₀ peer t) := by
  induction t with
  | zero => exact measurable_const
  | succ t ih =>
    have hinit : Measurable (Fin.init : (Fin (t + 1) → (↥(boundaryNodes net part z) → ℝ)) →
        (Fin t → (↥(boundaryNodes net part z) → ℝ))) :=
      measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.castSucc
    have hy : Measurable (fun hist : Fin (t + 1) → (↥(boundaryNodes net part z) → ℝ) ↦
        combineBoundaryReleases net part z (hist (Fin.last t)) (peer t (Fin.init hist))) :=
      measurable_combineBoundaryReleases net part z (measurable_pi_apply (Fin.last t))
        fun z' hz ↦ (hpeer t z' hz).comp hinit
    have hpair : Measurable (fun hist : Fin (t + 1) → (↥(boundaryNodes net part z) → ℝ) ↦
        (admmStateFromHistory net part z ρ θBar₀ μ₀ peer t (Fin.init hist),
          combineBoundaryReleases net part z (hist (Fin.last t)) (peer t (Fin.init hist)))) :=
      (ih.comp hinit).prodMk hy
    have hfun : admmStateFromHistory net part z ρ θBar₀ μ₀ peer (t + 1) =
        (fun p : ((V → ℝ) × (∀ z' : Z, ↥(boundaryNodes net part z') → ℝ)) ×
            (∀ z' : Z, ↥(boundaryNodes net part z') → ℝ) ↦
          admmStateNext net part ρ p.1 p.2) ∘
        (fun hist : Fin (t + 1) → (↥(boundaryNodes net part z) → ℝ) ↦
          (admmStateFromHistory net part z ρ θBar₀ μ₀ peer t (Fin.init hist),
            combineBoundaryReleases net part z (hist (Fin.last t)) (peer t (Fin.init hist)))) :=
      funext fun hist ↦ admmStateFromHistory_succ net part z ρ θBar₀ μ₀ peer t hist
    rw [hfun]
    exact (measurable_admmStateNext net part ρ).comp hpair

/-- Closed-loop zonal ADMM sub-problem query at round `t`, evaluating `zonalSubproblemQuery` at
the coordination state `(θBar^t, μ_z^t)` induced by prior release history `hist`. -/
noncomputable def admmClosedLoopQuery [DecidableEq E] (ref : V) (z : Z) (ρ : ℝ) (θBar₀ : V → ℝ)
    (μ₀ : ∀ z' : Z, ↥(boundaryNodes net part z') → ℝ)
    (peer : ∀ s : ℕ, (Fin s → (↥(boundaryNodes net part z) → ℝ)) →
      ∀ z' : Z, z' ≠ z → ↥(boundaryNodes net part z') → ℝ)
    (t : ℕ) (d_z : ↥(part.domesticNodes z) → ℝ)
    (hist : Fin t → (↥(boundaryNodes net part z) → ℝ)) :
    ↥(boundaryNodes net part z) → ℝ :=
  let st := admmStateFromHistory net part z ρ θBar₀ μ₀ peer t hist
  zonalSubproblemQuery net part ref z ρ st.1 (st.2 z) d_z

theorem admmClosedLoopQuery_def [DecidableEq E] (ref : V) (z : Z) (ρ : ℝ) (θBar₀ : V → ℝ)
    (μ₀ : ∀ z' : Z, ↥(boundaryNodes net part z') → ℝ)
    (peer : ∀ s : ℕ, (Fin s → (↥(boundaryNodes net part z) → ℝ)) →
      ∀ z' : Z, z' ≠ z → ↥(boundaryNodes net part z') → ℝ)
    (t : ℕ) (d_z : ↥(part.domesticNodes z) → ℝ)
    (hist : Fin t → (↥(boundaryNodes net part z) → ℝ)) :
    admmClosedLoopQuery net part ref z ρ θBar₀ μ₀ peer t d_z hist =
      zonalSubproblemQuery net part ref z ρ
        (admmStateFromHistory net part z ρ θBar₀ μ₀ peer t hist).1
        ((admmStateFromHistory net part z ρ θBar₀ μ₀ peer t hist).2 z) d_z := by rfl

@[simp] theorem admmClosedLoopQuery_zero [DecidableEq E] (ref : V) (z : Z) (ρ : ℝ) (θBar₀ : V → ℝ)
    (μ₀ : ∀ z' : Z, ↥(boundaryNodes net part z') → ℝ)
    (peer : ∀ s : ℕ, (Fin s → (↥(boundaryNodes net part z) → ℝ)) →
      ∀ z' : Z, z' ≠ z → ↥(boundaryNodes net part z') → ℝ)
    (d_z : ↥(part.domesticNodes z) → ℝ) (hist : Fin 0 → (↥(boundaryNodes net part z) → ℝ)) :
    admmClosedLoopQuery net part ref z ρ θBar₀ μ₀ peer 0 d_z hist =
      zonalSubproblemQuery net part ref z ρ θBar₀ (μ₀ z) d_z := by rfl

/-- Borel measurability of `admmClosedLoopQuery` in the history `hist` whenever zone `z`'s grounded
feasible set is compact and nonempty, `0 < c₂` on `R_z`, `0 < ρ`, and `peer` is measurable. -/
theorem measurable_admmClosedLoopQuery [DecidableEq E] {net : DCOPFNetwork V E}
    {part : ZonalPartition V Z} {ref : V} {z : Z} {ρ : ℝ} {θBar₀ : V → ℝ}
    {μ₀ : ∀ z' : Z, ↥(boundaryNodes net part z') → ℝ}
    {peer : ∀ s : ℕ, (Fin s → (↥(boundaryNodes net part z) → ℝ)) →
      ∀ z' : Z, z' ≠ z → ↥(boundaryNodes net part z') → ℝ}
    {t : ℕ} {d_z : ↥(part.domesticNodes z) → ℝ}
    (hcomp : IsCompact (zonalGroundedFeasibleSet net part ref z d_z))
    (hne : (zonalGroundedFeasibleSet net part ref z d_z).Nonempty)
    (hc₂ : ∀ i : ↥(part.domesticNodes z), 0 < net.c₂ i.1) (hρ : 0 < ρ)
    (hpeer : ∀ (s : ℕ) (z' : Z) (hz : z' ≠ z), Measurable (fun hist ↦ peer s hist z' hz)) :
    Measurable (admmClosedLoopQuery net part ref z ρ θBar₀ μ₀ peer t d_z) := by
  have hst := measurable_admmStateFromHistory (net := net) (part := part) (z := z) (ρ := ρ)
    (θBar₀ := θBar₀) (μ₀ := μ₀) hpeer t
  have hpair : Measurable (fun hist : Fin t → (↥(boundaryNodes net part z) → ℝ) ↦
      ((admmStateFromHistory net part z ρ θBar₀ μ₀ peer t hist).1,
        (admmStateFromHistory net part z ρ θBar₀ μ₀ peer t hist).2 z)) :=
    (measurable_fst.comp hst).prodMk ((measurable_pi_apply z).comp (measurable_snd.comp hst))
  have hfun : admmClosedLoopQuery net part ref z ρ θBar₀ μ₀ peer t d_z =
      (fun y : (V → ℝ) × (↥(boundaryNodes net part z) → ℝ) ↦
        zonalSubproblemQuery net part ref z ρ y.1 y.2 d_z) ∘
      (fun hist : Fin t → (↥(boundaryNodes net part z) → ℝ) ↦
        ((admmStateFromHistory net part z ρ θBar₀ μ₀ peer t hist).1,
          (admmStateFromHistory net part z ρ θBar₀ μ₀ peer t hist).2 z)) :=
    funext fun hist ↦ admmClosedLoopQuery_def net part ref z ρ θBar₀ μ₀ peer t d_z hist
  rw [hfun]
  exact (measurable_zonalSubproblemQuery hcomp hne hc₂ hρ).comp hpair

end ClosedLoopADMM

/-! ### 2. Static and Dynamic Perturbation ADMM Algorithms -/

section Algorithms
variable {V E Z : Type*} [Fintype V] [Fintype E] [Fintype Z] [DecidableEq V] [DecidableEq E]
  [DecidableEq Z]
variable (net : DCOPFNetwork V E) (part : ZonalPartition V Z)

/-- Single-iteration SP-ADMM randomized release mechanism adding isotropic Laplace noise
`Lap(Δ / ε)` to `zonalSubproblemQuery`. -/
noncomputable def spAdmmSingleIterMechanism (ref : V) (z : Z) (ρ : ℝ) (θBar : V → ℝ)
    (μ_z : ↥(boundaryNodes net part z) → ℝ) (Δ ε : ℝ) (d_z : ↥(part.domesticNodes z) → ℝ) :
    Measure (↥(boundaryNodes net part z) → ℝ) :=
  laplacePiMeasure (zonalSubproblemQuery net part ref z ρ θBar μ_z d_z) (Δ / ε)

theorem spAdmmSingleIterMechanism_def (ref : V) (z : Z) (ρ : ℝ) (θBar : V → ℝ)
    (μ_z : ↥(boundaryNodes net part z) → ℝ) (Δ ε : ℝ) (d_z : ↥(part.domesticNodes z) → ℝ) :
    spAdmmSingleIterMechanism net part ref z ρ θBar μ_z Δ ε d_z =
      laplacePiMeasure (zonalSubproblemQuery net part ref z ρ θBar μ_z d_z) (Δ / ε) := by rfl

/-- Deterministic `T`-round release trajectory of static-perturbation ADMM (SP-ADMM) for zone `z`
under a single static perturbation vector `ξ` added at every iteration. -/
noncomputable def spAdmmDeterministicTrajectory (ref : V) (z : Z) (ρ : ℝ) (θBar₀ : V → ℝ)
    (μ₀ : ∀ z' : Z, ↥(boundaryNodes net part z') → ℝ)
    (peer : ∀ s : ℕ, (Fin s → (↥(boundaryNodes net part z) → ℝ)) →
      ∀ z' : Z, z' ≠ z → ↥(boundaryNodes net part z') → ℝ)
    (d_z : ↥(part.domesticNodes z) → ℝ) :
    (T : ℕ) → (↥(boundaryNodes net part z) → ℝ) →
      (Fin T → (↥(boundaryNodes net part z) → ℝ))
  | 0, _ => Fin.elim0
  | T + 1, ξ =>
      let prev := spAdmmDeterministicTrajectory ref z ρ θBar₀ μ₀ peer d_z T ξ
      Fin.snoc prev (admmClosedLoopQuery net part ref z ρ θBar₀ μ₀ peer T d_z prev + ξ)

@[simp] theorem spAdmmDeterministicTrajectory_zero (ref : V) (z : Z) (ρ : ℝ) (θBar₀ : V → ℝ)
    (μ₀ : ∀ z' : Z, ↥(boundaryNodes net part z') → ℝ)
    (peer : ∀ s : ℕ, (Fin s → (↥(boundaryNodes net part z) → ℝ)) →
      ∀ z' : Z, z' ≠ z → ↥(boundaryNodes net part z') → ℝ)
    (d_z : ↥(part.domesticNodes z) → ℝ) (ξ : ↥(boundaryNodes net part z) → ℝ) :
    spAdmmDeterministicTrajectory net part ref z ρ θBar₀ μ₀ peer d_z 0 ξ = Fin.elim0 := by rfl

@[simp] theorem spAdmmDeterministicTrajectory_succ (ref : V) (z : Z) (ρ : ℝ) (θBar₀ : V → ℝ)
    (μ₀ : ∀ z' : Z, ↥(boundaryNodes net part z') → ℝ)
    (peer : ∀ s : ℕ, (Fin s → (↥(boundaryNodes net part z) → ℝ)) →
      ∀ z' : Z, z' ≠ z → ↥(boundaryNodes net part z') → ℝ)
    (d_z : ↥(part.domesticNodes z) → ℝ) (T : ℕ) (ξ : ↥(boundaryNodes net part z) → ℝ) :
    spAdmmDeterministicTrajectory net part ref z ρ θBar₀ μ₀ peer d_z (T + 1) ξ =
      Fin.snoc (spAdmmDeterministicTrajectory net part ref z ρ θBar₀ μ₀ peer d_z T ξ)
        (admmClosedLoopQuery net part ref z ρ θBar₀ μ₀ peer T d_z
          (spAdmmDeterministicTrajectory net part ref z ρ θBar₀ μ₀ peer d_z T ξ) + ξ) := by rfl

/-- Borel measurability of `spAdmmDeterministicTrajectory` in the initial noise vector `ξ`. -/
theorem measurable_spAdmmDeterministicTrajectory {net : DCOPFNetwork V E}
    {part : ZonalPartition V Z} {ref : V} {z : Z} {ρ : ℝ} {θBar₀ : V → ℝ}
    {μ₀ : ∀ z' : Z, ↥(boundaryNodes net part z') → ℝ}
    {peer : ∀ s : ℕ, (Fin s → (↥(boundaryNodes net part z) → ℝ)) →
      ∀ z' : Z, z' ≠ z → ↥(boundaryNodes net part z') → ℝ}
    {d_z : ↥(part.domesticNodes z) → ℝ}
    (hcomp : IsCompact (zonalGroundedFeasibleSet net part ref z d_z))
    (hne : (zonalGroundedFeasibleSet net part ref z d_z).Nonempty)
    (hc₂ : ∀ i : ↥(part.domesticNodes z), 0 < net.c₂ i.1) (hρ : 0 < ρ)
    (hpeer : ∀ (s : ℕ) (z' : Z) (hz : z' ≠ z), Measurable (fun hist ↦ peer s hist z' hz))
    (T : ℕ) :
    Measurable (spAdmmDeterministicTrajectory net part ref z ρ θBar₀ μ₀ peer d_z T) := by
  induction T with
  | zero => exact measurable_const
  | succ T ih =>
    have hq := (measurable_admmClosedLoopQuery (θBar₀ := θBar₀) (μ₀ := μ₀) (t := T)
      hcomp hne hc₂ hρ hpeer).comp ih
    have hy : Measurable (fun ξ : ↥(boundaryNodes net part z) → ℝ ↦
        admmClosedLoopQuery net part ref z ρ θBar₀ μ₀ peer T d_z
          (spAdmmDeterministicTrajectory net part ref z ρ θBar₀ μ₀ peer d_z T ξ) + ξ) :=
      measurable_pi_iff.mpr fun i ↦ ((measurable_pi_apply i).comp hq).add (measurable_pi_apply i)
    have hfun : spAdmmDeterministicTrajectory net part ref z ρ θBar₀ μ₀ peer d_z (T + 1) =
        (fun p : (Fin T → (↥(boundaryNodes net part z) → ℝ)) ×
            (↥(boundaryNodes net part z) → ℝ) ↦
          (Fin.snoc p.1 p.2 : Fin (T + 1) → (↥(boundaryNodes net part z) → ℝ))) ∘
        (fun ξ : ↥(boundaryNodes net part z) → ℝ ↦
          (spAdmmDeterministicTrajectory net part ref z ρ θBar₀ μ₀ peer d_z T ξ,
            admmClosedLoopQuery net part ref z ρ θBar₀ μ₀ peer T d_z
              (spAdmmDeterministicTrajectory net part ref z ρ θBar₀ μ₀ peer d_z T ξ) + ξ)) :=
      funext fun ξ ↦ spAdmmDeterministicTrajectory_succ net part ref z ρ θBar₀ μ₀ peer d_z T ξ
    rw [hfun]
    exact (measurable_snoc_uncurry T).comp (ih.prodMk hy)

/-- `T`-round release transcript law of static-perturbation ADMM (SP-ADMM), pushing forward a single
static Laplace draw `ξ ~ Lap(0, Δ / ε)` through `spAdmmDeterministicTrajectory`. -/
noncomputable def spAdmmTranscript (ref : V) (z : Z) (ρ : ℝ) (θBar₀ : V → ℝ)
    (μ₀ : ∀ z' : Z, ↥(boundaryNodes net part z') → ℝ)
    (peer : ∀ s : ℕ, (Fin s → (↥(boundaryNodes net part z) → ℝ)) →
      ∀ z' : Z, z' ≠ z → ↥(boundaryNodes net part z') → ℝ)
    (T : ℕ) (Δ ε : ℝ) (d_z : ↥(part.domesticNodes z) → ℝ) :
    Measure (Fin T → (↥(boundaryNodes net part z) → ℝ)) :=
  (laplacePiMeasure (0 : ↥(boundaryNodes net part z) → ℝ) (Δ / ε)).map
    (spAdmmDeterministicTrajectory net part ref z ρ θBar₀ μ₀ peer d_z T)

theorem spAdmmTranscript_def (ref : V) (z : Z) (ρ : ℝ) (θBar₀ : V → ℝ)
    (μ₀ : ∀ z' : Z, ↥(boundaryNodes net part z') → ℝ)
    (peer : ∀ s : ℕ, (Fin s → (↥(boundaryNodes net part z) → ℝ)) →
      ∀ z' : Z, z' ≠ z → ↥(boundaryNodes net part z') → ℝ)
    (T : ℕ) (Δ ε : ℝ) (d_z : ↥(part.domesticNodes z) → ℝ) :
    spAdmmTranscript net part ref z ρ θBar₀ μ₀ peer T Δ ε d_z =
      (laplacePiMeasure (0 : ↥(boundaryNodes net part z) → ℝ) (Δ / ε)).map
        (spAdmmDeterministicTrajectory net part ref z ρ θBar₀ μ₀ peer d_z T) := by rfl

/-- Single-iteration dynamic-perturbation ADMM (DP-ADMM) mechanism using the dataset-dependent
local sensitivity `opfLocalSensitivity` at `d_z` to calibrate Laplace noise
`Lap(δ_z(d_z) / ε)`. -/
noncomputable def dpAdmmLocalScaleMechanism (ref : V) (z : Z) (ρ : ℝ) (θBar : V → ℝ)
    (μ_z : ↥(boundaryNodes net part z) → ℝ) (U : Set (↥(part.domesticNodes z) → ℝ)) (α ε : ℝ)
    (d_z : ↥(part.domesticNodes z) → ℝ) : Measure (↥(boundaryNodes net part z) → ℝ) :=
  let q := zonalSubproblemQuery net part ref z ρ θBar μ_z
  laplacePiMeasure (q d_z) (opfLocalSensitivity net part z U α q d_z / ε)

theorem dpAdmmLocalScaleMechanism_def (ref : V) (z : Z) (ρ : ℝ) (θBar : V → ℝ)
    (μ_z : ↥(boundaryNodes net part z) → ℝ) (U : Set (↥(part.domesticNodes z) → ℝ)) (α ε : ℝ)
    (d_z : ↥(part.domesticNodes z) → ℝ) :
    dpAdmmLocalScaleMechanism net part ref z ρ θBar μ_z U α ε d_z =
      laplacePiMeasure (zonalSubproblemQuery net part ref z ρ θBar μ_z d_z)
        (opfLocalSensitivity net part z U α
          (zonalSubproblemQuery net part ref z ρ θBar μ_z) d_z / ε) := by rfl

/-- `T`-round closed-loop adaptive Laplace transcript for DP-ADMM on load universe `U` using
dataset-independent per-round sensitivity upper bounds `Δ : ℕ → ℝ` and scales `T * Δ t / ε`. -/
noncomputable def dpAdmmFixedScaleTranscript (ref : V) (z : Z) (ρ : ℝ) (θBar₀ : V → ℝ)
    (μ₀ : ∀ z' : Z, ↥(boundaryNodes net part z') → ℝ)
    (peer : ∀ s : ℕ, (Fin s → (↥(boundaryNodes net part z) → ℝ)) →
      ∀ z' : Z, z' ≠ z → ↥(boundaryNodes net part z') → ℝ)
    (U : Set (↥(part.domesticNodes z) → ℝ))
    (hcomp : ∀ d ∈ U, IsCompact (zonalGroundedFeasibleSet net part ref z d))
    (hne : ∀ d ∈ U, (zonalGroundedFeasibleSet net part ref z d).Nonempty)
    (hc₂ : ∀ i : ↥(part.domesticNodes z), 0 < net.c₂ i.1) (hρ : 0 < ρ)
    (hpeer : ∀ (s : ℕ) (z' : Z) (hz : z' ≠ z), Measurable (fun hist ↦ peer s hist z' hz))
    (T : ℕ) (Δ : ℕ → ℝ) (ε : ℝ) (d : ↥U) :
    Measure (Fin T → (↥(boundaryNodes net part z) → ℝ)) :=
  adaptiveLaplaceTranscript T
    (fun t (d' : ↥U) ↦ admmClosedLoopQuery net part ref z ρ θBar₀ μ₀ peer t d'.1)
    (fun _ _ d' ↦ measurable_admmClosedLoopQuery (hcomp d'.1 d'.2) (hne d'.1 d'.2) hc₂ hρ hpeer)
    (fun t ↦ (T : ℝ) * Δ t / ε) d

theorem dpAdmmFixedScaleTranscript_def (ref : V) (z : Z) (ρ : ℝ) (θBar₀ : V → ℝ)
    (μ₀ : ∀ z' : Z, ↥(boundaryNodes net part z') → ℝ)
    (peer : ∀ s : ℕ, (Fin s → (↥(boundaryNodes net part z) → ℝ)) →
      ∀ z' : Z, z' ≠ z → ↥(boundaryNodes net part z') → ℝ)
    (U : Set (↥(part.domesticNodes z) → ℝ))
    (hcomp : ∀ d ∈ U, IsCompact (zonalGroundedFeasibleSet net part ref z d))
    (hne : ∀ d ∈ U, (zonalGroundedFeasibleSet net part ref z d).Nonempty)
    (hc₂ : ∀ i : ↥(part.domesticNodes z), 0 < net.c₂ i.1) (hρ : 0 < ρ)
    (hpeer : ∀ (s : ℕ) (z' : Z) (hz : z' ≠ z), Measurable (fun hist ↦ peer s hist z' hz))
    (T : ℕ) (Δ : ℕ → ℝ) (ε : ℝ) (d : ↥U) :
    dpAdmmFixedScaleTranscript net part ref z ρ θBar₀ μ₀ peer U hcomp hne hc₂ hρ hpeer T Δ ε d =
      adaptiveLaplaceTranscript T
        (fun t (d' : ↥U) ↦ admmClosedLoopQuery net part ref z ρ θBar₀ μ₀ peer t d'.1)
        (fun _ _ d' ↦ measurable_admmClosedLoopQuery (hcomp d'.1 d'.2) (hne d'.1 d'.2) hc₂ hρ hpeer)
        (fun t ↦ (T : ℝ) * Δ t / ε) d := by rfl

end Algorithms

/-! ### 3. Single-Iteration Privacy and Local-Sensitivity Counterexample -/

section SingleIterPrivacy
variable {V E Z : Type*} [Fintype V] [Fintype E] [Fintype Z] [DecidableEq V] [DecidableEq E]
  [DecidableEq Z]

/-- Fixed-pair same-scale single-iteration privacy: when a common scale `δ / ε` dominates the
local sensitivity `opfLocalSensitivity` at `d_z` and `d'_z ∈ U` is `α`-adjacent to `d_z`, the
same-scale product Laplace releases at `d_z` and `d'_z` are `(ε, 0)`-indistinguishable. -/
theorem theorem_dp_privacy_fixed_scale {net : DCOPFNetwork V E} {part : ZonalPartition V Z}
    {ref : V} {z : Z} {ρ : ℝ} {θBar : V → ℝ} {μ_z : ↥(boundaryNodes net part z) → ℝ}
    {U : Set (↥(part.domesticNodes z) → ℝ)} {α δ ε : ℝ}
    {d_z d'_z : ↥(part.domesticNodes z) → ℝ} (hd' : d'_z ∈ U) (hadj : opfLoadAdj part z α d_z d'_z)
    (hBdd : BddAbove (localL1SensitivitySet U (opfLoadAdj part z α)
      (zonalSubproblemQuery net part ref z ρ θBar μ_z) d_z))
    (hloc : opfLocalSensitivity net part z U α
      (zonalSubproblemQuery net part ref z ρ θBar μ_z) d_z ≤ δ)
    (hδ : 0 < δ) (hε : 0 < ε) :
    IsApproxIndistinguishable ε 0
      (laplacePiMeasure (zonalSubproblemQuery net part ref z ρ θBar μ_z d_z) (δ / ε))
      (laplacePiMeasure (zonalSubproblemQuery net part ref z ρ θBar μ_z d'_z) (δ / ε)) := by
  rw [opfLocalSensitivity_def] at hloc
  exact isApproxIndistinguishable_laplacePiMeasure_of_localL1Sensitivity_le
    hd' hadj hBdd hloc hδ hε

/-- Single-iteration global-sensitivity privacy: for any dataset-independent upper bound `Δ > 0`
on `opfGlobalSensitivity`, `spAdmmSingleIterMechanism` is relationally `(ε, 0)`-differentially
private on `U` under `opfLoadAdj part z α`. -/
theorem theorem_dp_privacy_global {net : DCOPFNetwork V E} {part : ZonalPartition V Z} {ref : V}
    {z : Z} {ρ : ℝ} {θBar : V → ℝ} {μ_z : ↥(boundaryNodes net part z) → ℝ}
    {U : Set (↥(part.domesticNodes z) → ℝ)} {α Δ ε : ℝ}
    (hBdd : BddAbove (globalL1SensitivitySet U (opfLoadAdj part z α)
      (zonalSubproblemQuery net part ref z ρ θBar μ_z)))
    (hglob : opfGlobalSensitivity net part z U α
      (zonalSubproblemQuery net part ref z ρ θBar μ_z) ≤ Δ)
    (hΔ : 0 < Δ) (hε : 0 < ε) :
    IsRelationDP (fun d_z d'_z ↦ d_z ∈ U ∧ d'_z ∈ U ∧ opfLoadAdj part z α d_z d'_z)
      (spAdmmSingleIterMechanism net part ref z ρ θBar μ_z Δ ε) ε 0 := by
  rw [opfGlobalSensitivity_def] at hglob
  exact isRelationDP_laplacePiMeasure hΔ hε fun _ _ ⟨hd, hd', hadj⟩ ↦
    (vecL1Dist_le_globalL1Sensitivity hd hd' hadj hBdd).trans hglob

end SingleIterPrivacy

section TwoBusCounterexampleSetup

/-- Membership witness `1 ∈ twoBusPartition.domesticNodes 1`. -/
theorem twoBus_dom1_mem : (1 : Fin 2) ∈ twoBusPartition.domesticNodes 1 := by
  simp

/-- Membership witness `0 ∈ boundaryNodes twoBusConcreteNetwork twoBusPartition 1`. -/
theorem twoBus_bnd0_mem :
    (0 : Fin 2) ∈ boundaryNodes twoBusConcreteNetwork twoBusPartition 1 := by
  simp

/-- Membership witness `1 ∈ boundaryNodes twoBusConcreteNetwork twoBusPartition 1`. -/
theorem twoBus_bnd1_mem :
    (1 : Fin 2) ∈ boundaryNodes twoBusConcreteNetwork twoBusPartition 1 := by
  simp

/-- Load universe `U = {d₁ | 1 ≤ d₁(1) ≤ 7}` for Zone 1 on `twoBusConcreteNetwork`. -/
def twoBusCounterexampleUniverse : Set (↥(twoBusPartition.domesticNodes 1) → ℝ) :=
  {d₁ | 1 ≤ d₁ ⟨1, twoBus_dom1_mem⟩ ∧ d₁ ⟨1, twoBus_dom1_mem⟩ ≤ 7}

@[simp, grind =] theorem mem_twoBusCounterexampleUniverse_iff
    (d₁ : ↥(twoBusPartition.domesticNodes 1) → ℝ) :
    d₁ ∈ twoBusCounterexampleUniverse ↔
      1 ≤ d₁ ⟨1, twoBus_dom1_mem⟩ ∧ d₁ ⟨1, twoBus_dom1_mem⟩ ≤ 7 := Iff.rfl

private lemma twoBusCounterexample_const_adj {a b : ℝ} (ha : 1 ≤ a ∧ a ≤ 7) (hb : 1 ≤ b ∧ b ≤ 7)
    (hab : |a - b| ≤ 1) :
    (fun _ : ↥(twoBusPartition.domesticNodes 1) ↦ a) ∈ twoBusCounterexampleUniverse ∧
    (fun _ : ↥(twoBusPartition.domesticNodes 1) ↦ b) ∈ twoBusCounterexampleUniverse ∧
    opfLoadAdj twoBusPartition 1 1 (fun _ ↦ a) (fun _ ↦ b) :=
  ⟨ha, hb, ⟨⟨1, twoBus_dom1_mem⟩, hab, fun ⟨v, hv⟩ hne ↦ by
    have hv1 : v = 1 := by simpa using hv
    exact absurd (Subtype.ext hv1) hne⟩⟩

/-- Every load dataset in `twoBusCounterexampleUniverse` extends to a global load vector satisfying
`BaseAssumption` on `twoBusConcreteNetwork`. -/
theorem baseAssumption_twoBusCounterexampleUniverse
    {d₁ : ↥(twoBusPartition.domesticNodes 1) → ℝ} (hd₁ : d₁ ∈ twoBusCounterexampleUniverse) :
    BaseAssumption twoBusConcreteNetwork twoBusPartition 0
      ![5, d₁ ⟨1, twoBus_dom1_mem⟩] :=
  baseAssumption_twoBusNetwork (by norm_num) (by norm_num)
    (fun i ↦ by fin_cases i <;> norm_num) (fun i ↦ by fin_cases i <;> norm_num)
    (fun i ↦ by fin_cases i <;> norm_num)
    (fun i ↦ by
      fin_cases i
      · exact ⟨by norm_num, by norm_num⟩
      · exact ⟨by simp; linarith [hd₁.1], by simp; linarith [hd₁.2]⟩)

private lemma twoBusConcrete_query_eq (θBar : Fin 2 → ℝ)
    (μ₁ : ↥(boundaryNodes twoBusConcreteNetwork twoBusPartition 1) → ℝ)
    {d₁ : ↥(twoBusPartition.domesticNodes 1) → ℝ} (hd₁ : d₁ ∈ twoBusCounterexampleUniverse) :
    let q := zonalSubproblemQuery twoBusConcreteNetwork twoBusPartition 0 1 200 θBar μ₁ d₁
    let x := d₁ ⟨1, twoBus_dom1_mem⟩
    q ⟨0, twoBus_bnd0_mem⟩ = 0 ∧
      q ⟨1, twoBus_bnd1_mem⟩ =
        max (-x / 10) (min ((μ₁ ⟨1, twoBus_bnd1_mem⟩ + 200 * θBar 1 - 10 - 20 * x) / 400)
          ((10 - x) / 10)) := by
  have hlo : max (-(100 : ℝ) / 10) ((0 - d₁ ⟨1, twoBus_dom1_mem⟩) / 10) =
      -d₁ ⟨1, twoBus_dom1_mem⟩ / 10 := by
    rw [max_eq_right (by linarith [hd₁.1, hd₁.2])]; ring
  have hhi : min ((100 : ℝ) / 10) ((10 - d₁ ⟨1, twoBus_dom1_mem⟩) / 10) =
      (10 - d₁ ⟨1, twoBus_dom1_mem⟩) / 10 :=
    min_eq_right (by linarith [hd₁.1, hd₁.2])
  have hfeas : max (-(100 : ℝ) / 10) (((![0, 0] : Fin 2 → ℝ) 1 - d₁ ⟨1, twoBus_dom1_mem⟩) / 10) ≤
      min ((100 : ℝ) / 10) (((![10, 10] : Fin 2 → ℝ) 1 - d₁ ⟨1, twoBus_dom1_mem⟩) / 10) := by
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero]; rw [hlo, hhi]; linarith
  have hq := twoBus_zonalSubproblemQuery_eq (β₀ := 10) (f₀ := 100) (ρ := 200)
    (pMin := ![0, 0]) (pMax := ![10, 10]) (c₂ := ![1, 1]) (c₁ := ![1, 1]) (θBar := θBar)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) μ₁ d₁ hfeas
  refine ⟨hq.1, ?_⟩
  change zonalSubproblemQuery (twoBusNetwork 10 100 ![0, 0] ![10, 10] ![1, 1] ![1, 1])
    twoBusPartition 0 1 200 θBar μ₁ d₁ ⟨1, twoBus_bnd1_mem⟩ = _
  rw [hq.2]
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
  rw [hlo, hhi]
  refine congrArg (max _) (congrArg (min · _) ?_)
  change (μ₁ ⟨1, twoBus_bnd1_mem⟩ + 200 * θBar 1 - 1 * 10 -
      2 * 1 * 10 * d₁ ⟨1, twoBus_dom1_mem⟩) / (2 * 1 * 10 ^ 2 + 200) = _
  ring

private lemma twoBusConcrete_vecL1Dist_eq (θBar : Fin 2 → ℝ)
    (μ₁ : ↥(boundaryNodes twoBusConcreteNetwork twoBusPartition 1) → ℝ)
    {d₁ d'₁ : ↥(twoBusPartition.domesticNodes 1) → ℝ}
    (hd₁ : d₁ ∈ twoBusCounterexampleUniverse) (hd'₁ : d'₁ ∈ twoBusCounterexampleUniverse) :
    let q := zonalSubproblemQuery twoBusConcreteNetwork twoBusPartition 0 1 200 θBar μ₁
    vecL1Dist (q d₁) (q d'₁) = |q d₁ ⟨1, twoBus_bnd1_mem⟩ - q d'₁ ⟨1, twoBus_bnd1_mem⟩| := by
  intro q
  have hu : (Finset.univ : Finset ↥(boundaryNodes twoBusConcreteNetwork twoBusPartition 1)) =
      {⟨0, twoBus_bnd0_mem⟩, ⟨1, twoBus_bnd1_mem⟩} := by
    ext ⟨v, hv⟩; fin_cases v <;> simp
  dsimp only [q]
  rw [vecL1Dist_def, hu, Finset.sum_pair (by simp), (twoBusConcrete_query_eq θBar μ₁ hd₁).1,
    (twoBusConcrete_query_eq θBar μ₁ hd'₁).1, sub_self, abs_zero, zero_add]

private lemma twoBusConcrete_query_slope_gap (θBar : Fin 2 → ℝ)
    (μ₁ : ↥(boundaryNodes twoBusConcreteNetwork twoBusPartition 1) → ℝ)
    {d₁ d₂ : ↥(twoBusPartition.domesticNodes 1) → ℝ}
    (hd₁ : d₁ ∈ twoBusCounterexampleUniverse) (hd₂ : d₂ ∈ twoBusCounterexampleUniverse)
    (hle : d₁ ⟨1, twoBus_dom1_mem⟩ ≤ d₂ ⟨1, twoBus_dom1_mem⟩) :
    let q := zonalSubproblemQuery twoBusConcreteNetwork twoBusPartition 0 1 200 θBar μ₁
    (d₂ ⟨1, twoBus_dom1_mem⟩ - d₁ ⟨1, twoBus_dom1_mem⟩) / 20 ≤
      q d₁ ⟨1, twoBus_bnd1_mem⟩ - q d₂ ⟨1, twoBus_bnd1_mem⟩ := by
  intro q
  dsimp only [q]
  rw [(twoBusConcrete_query_eq θBar μ₁ hd₁).2, (twoBusConcrete_query_eq θBar μ₁ hd₂).2]
  set x₁ := d₁ ⟨1, twoBus_dom1_mem⟩
  set x₂ := d₂ ⟨1, twoBus_dom1_mem⟩
  set c := μ₁ ⟨1, twoBus_bnd1_mem⟩ + 200 * θBar 1 - 10
  set δ := (x₂ - x₁) / 20 with hδ
  have hm1 := min_le_left ((c - 20 * x₂) / 400) ((10 - x₂) / 10)
  have hm2 := min_le_right ((c - 20 * x₂) / 400) ((10 - x₂) / 10)
  have hmin : min ((c - 20 * x₂) / 400) ((10 - x₂) / 10) + δ ≤
      min ((c - 20 * x₁) / 400) ((10 - x₁) / 10) :=
    le_min (by linarith [hδ]) (by linarith [hδ])
  have hmL := le_max_left (-x₁ / 10) (min ((c - 20 * x₁) / 400) ((10 - x₁) / 10))
  have hmR := le_max_right (-x₁ / 10) (min ((c - 20 * x₁) / 400) ((10 - x₁) / 10))
  have hmax : max (-x₂ / 10) (min ((c - 20 * x₂) / 400) ((10 - x₂) / 10)) + δ ≤
      max (-x₁ / 10) (min ((c - 20 * x₁) / 400) ((10 - x₁) / 10)) :=
    add_le_of_le_sub_right (max_le (by linarith [hδ]) (by linarith))
  linarith

/-- Closed-form expression for `opfLocalSensitivity` at any `d₁ ∈ twoBusCounterexampleUniverse`
and any coordination state `(θBar, μ₁)` on `twoBusConcreteNetwork` with `ρ = 200`, `α = 1`. -/
theorem twoBusCounterexample_localSens_eq (θBar : Fin 2 → ℝ)
    (μ₁ : ↥(boundaryNodes twoBusConcreteNetwork twoBusPartition 1) → ℝ)
    {d₁ : ↥(twoBusPartition.domesticNodes 1) → ℝ} (hd₁ : d₁ ∈ twoBusCounterexampleUniverse) :
    let q := zonalSubproblemQuery twoBusConcreteNetwork twoBusPartition 0 1 200 θBar μ₁
    let x := d₁ ⟨1, twoBus_dom1_mem⟩
    let dL : ↥(twoBusPartition.domesticNodes 1) → ℝ := fun _ ↦ max 1 (x - 1)
    let dR : ↥(twoBusPartition.domesticNodes 1) → ℝ := fun _ ↦ min 7 (x + 1)
    opfLocalSensitivity twoBusConcreteNetwork twoBusPartition 1 twoBusCounterexampleUniverse 1
        q d₁ =
      max (q dL ⟨1, twoBus_bnd1_mem⟩ - q d₁ ⟨1, twoBus_bnd1_mem⟩)
        (q d₁ ⟨1, twoBus_bnd1_mem⟩ - q dR ⟨1, twoBus_bnd1_mem⟩) := by
  intro q x dL dR
  have hdL_mem : dL ∈ twoBusCounterexampleUniverse :=
    ⟨le_max_left _ _, max_le (by norm_num) (by linarith [hd₁.2])⟩
  have hdR_mem : dR ∈ twoBusCounterexampleUniverse :=
    ⟨le_min (by norm_num) (by linarith [hd₁.1]), min_le_left _ _⟩
  have hadj_of : ∀ y : ℝ, |x - y| ≤ 1 → opfLoadAdj twoBusPartition 1 1 d₁ (fun _ ↦ y) :=
    fun y hy ↦ ⟨⟨1, twoBus_dom1_mem⟩, hy, fun ⟨v, hv⟩ hne ↦ by
      have hv1 : v = 1 := by simpa using hv
      exact absurd (Subtype.ext hv1) hne⟩
  have hLle : max 1 (x - 1) ≤ x := max_le hd₁.1 (by linarith)
  have hLge : x - 1 ≤ max 1 (x - 1) := le_max_right _ _
  have hRge : x ≤ min 7 (x + 1) := le_min hd₁.2 (by linarith)
  have hRle : min 7 (x + 1) ≤ x + 1 := min_le_right _ _
  have hadjL : opfLoadAdj twoBusPartition 1 1 d₁ dL :=
    hadj_of _ (abs_le.mpr ⟨by linarith, by linarith⟩)
  have hadjR : opfLoadAdj twoBusPartition 1 1 d₁ dR :=
    hadj_of _ (abs_le.mpr ⟨by linarith, by linarith⟩)
  have hanti : ∀ {a b : ↥(twoBusPartition.domesticNodes 1) → ℝ},
      a ∈ twoBusCounterexampleUniverse → b ∈ twoBusCounterexampleUniverse →
      a ⟨1, twoBus_dom1_mem⟩ ≤ b ⟨1, twoBus_dom1_mem⟩ →
      q b ⟨1, twoBus_bnd1_mem⟩ ≤ q a ⟨1, twoBus_bnd1_mem⟩ := fun ha hb hab ↦ by
    linarith [twoBusConcrete_query_slope_gap θBar μ₁ ha hb hab]
  have hLeq : vecL1Dist (q d₁) (q dL) =
      q dL ⟨1, twoBus_bnd1_mem⟩ - q d₁ ⟨1, twoBus_bnd1_mem⟩ := by
    rw [twoBusConcrete_vecL1Dist_eq θBar μ₁ hd₁ hdL_mem, abs_sub_comm, abs_of_nonneg]
    linarith [hanti hdL_mem hd₁ hLle]
  have hReq : vecL1Dist (q d₁) (q dR) =
      q d₁ ⟨1, twoBus_bnd1_mem⟩ - q dR ⟨1, twoBus_bnd1_mem⟩ := by
    rw [twoBusConcrete_vecL1Dist_eq θBar μ₁ hd₁ hdR_mem, abs_of_nonneg]
    linarith [hanti hd₁ hdR_mem hRge]
  have hub : ∀ d' ∈ twoBusCounterexampleUniverse, opfLoadAdj twoBusPartition 1 1 d₁ d' →
      vecL1Dist (q d₁) (q d') ≤
        max (q dL ⟨1, twoBus_bnd1_mem⟩ - q d₁ ⟨1, twoBus_bnd1_mem⟩)
          (q d₁ ⟨1, twoBus_bnd1_mem⟩ - q dR ⟨1, twoBus_bnd1_mem⟩) := by
    intro d' hd' ⟨⟨v, hv⟩, hle, _⟩
    have hv1 : v = 1 := by simpa using hv
    subst hv1
    have hbd := abs_le.mp hle
    have hq1 := hanti hdL_mem hd' (max_le hd'.1 (by linarith [hbd.2]))
    have hq2 := hanti hd' hdR_mem (le_min hd'.2 (by linarith [hbd.1]))
    have hmaxL := le_max_left (q dL ⟨1, twoBus_bnd1_mem⟩ - q d₁ ⟨1, twoBus_bnd1_mem⟩)
      (q d₁ ⟨1, twoBus_bnd1_mem⟩ - q dR ⟨1, twoBus_bnd1_mem⟩)
    have hmaxR := le_max_right (q dL ⟨1, twoBus_bnd1_mem⟩ - q d₁ ⟨1, twoBus_bnd1_mem⟩)
      (q d₁ ⟨1, twoBus_bnd1_mem⟩ - q dR ⟨1, twoBus_bnd1_mem⟩)
    rw [twoBusConcrete_vecL1Dist_eq θBar μ₁ hd₁ hd']
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hBdd : BddAbove (localL1SensitivitySet twoBusCounterexampleUniverse
      (opfLoadAdj twoBusPartition 1 1) q d₁) :=
    ⟨_, fun _ ⟨d', hd', hadj, hEq⟩ ↦ hEq ▸ hub d' hd' hadj⟩
  have hne : (localL1SensitivitySet twoBusCounterexampleUniverse
      (opfLoadAdj twoBusPartition 1 1) q d₁).Nonempty :=
    ⟨vecL1Dist (q d₁) (q dL), dL, hdL_mem, hadjL, rfl⟩
  rw [opfLocalSensitivity_def]
  refine le_antisymm (localL1Sensitivity_le_of_forall hne hub) (max_le ?_ ?_)
  · exact hLeq ▸ vecL1Dist_le_localL1Sensitivity hdL_mem hadjL hBdd
  · exact hReq ▸ vecL1Dist_le_localL1Sensitivity hdR_mem hadjR hBdd

/-- Strict positivity of `opfLocalSensitivity` everywhere on `twoBusCounterexampleUniverse` for
every coordination state `(θBar, μ₁)`. -/
theorem twoBusCounterexample_localSens_pos (θBar : Fin 2 → ℝ)
    (μ₁ : ↥(boundaryNodes twoBusConcreteNetwork twoBusPartition 1) → ℝ)
    {d₁ : ↥(twoBusPartition.domesticNodes 1) → ℝ} (hd₁ : d₁ ∈ twoBusCounterexampleUniverse) :
    0 < opfLocalSensitivity twoBusConcreteNetwork twoBusPartition 1 twoBusCounterexampleUniverse 1
      (zonalSubproblemQuery twoBusConcreteNetwork twoBusPartition 0 1 200 θBar μ₁) d₁ := by
  rw [twoBusCounterexample_localSens_eq θBar μ₁ hd₁]
  set x := d₁ ⟨1, twoBus_dom1_mem⟩
  set dL : ↥(twoBusPartition.domesticNodes 1) → ℝ := fun _ ↦ max 1 (x - 1)
  set dR : ↥(twoBusPartition.domesticNodes 1) → ℝ := fun _ ↦ min 7 (x + 1)
  have hdL_mem : dL ∈ twoBusCounterexampleUniverse :=
    ⟨le_max_left _ _, max_le (by norm_num) (by linarith [hd₁.2])⟩
  have hdR_mem : dR ∈ twoBusCounterexampleUniverse :=
    ⟨le_min (by norm_num) (by linarith [hd₁.1]), min_le_left _ _⟩
  by_cases hx : 2 ≤ x
  · have hgap := twoBusConcrete_query_slope_gap θBar μ₁ hdL_mem hd₁ (max_le hd₁.1 (by linarith))
    have hdLx : dL ⟨1, twoBus_dom1_mem⟩ = x - 1 := max_eq_right (by linarith)
    rw [hdLx] at hgap
    exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 20)
      ((by linarith : (1 : ℝ) / 20 ≤ _).trans (le_max_left _ _))
  · have hgap := twoBusConcrete_query_slope_gap θBar μ₁ hd₁ hdR_mem (le_min hd₁.2 (by linarith))
    have hdRx : dR ⟨1, twoBus_dom1_mem⟩ = x + 1 := min_eq_right (by linarith)
    rw [hdRx] at hgap
    exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 20)
      ((by linarith : (1 : ℝ) / 20 ≤ _).trans (le_max_right _ _))

/-- Exact local sensitivity `1 / 10` at `d_a = fun _ ↦ 7 / 2` on `twoBusConcreteNetwork` with
`ρ = 200`, `θBar = ![0, -7 / 20]`, `μ₁ = 0`. -/
theorem twoBusCounterexample_localSens_da :
    opfLocalSensitivity twoBusConcreteNetwork twoBusPartition 1 twoBusCounterexampleUniverse 1
      (zonalSubproblemQuery twoBusConcreteNetwork twoBusPartition 0 1 200 ![0, -7 / 20] 0)
      (fun _ ↦ 7 / 2) = 1 / 10 := by
  have hd : (fun _ : ↥(twoBusPartition.domesticNodes 1) ↦ (7 / 2 : ℝ)) ∈
      twoBusCounterexampleUniverse := ⟨by norm_num, by norm_num⟩
  have hdL : (fun _ : ↥(twoBusPartition.domesticNodes 1) ↦ max (1 : ℝ) (7 / 2 - 1)) ∈
      twoBusCounterexampleUniverse := ⟨by norm_num, by norm_num⟩
  have hdR : (fun _ : ↥(twoBusPartition.domesticNodes 1) ↦ min (7 : ℝ) (7 / 2 + 1)) ∈
      twoBusCounterexampleUniverse := ⟨by norm_num, by norm_num⟩
  rw [twoBusCounterexample_localSens_eq ![0, -7 / 20] 0 hd,
    (twoBusConcrete_query_eq ![0, -7 / 20] 0 hd).2,
    (twoBusConcrete_query_eq ![0, -7 / 20] 0 hdL).2,
    (twoBusConcrete_query_eq ![0, -7 / 20] 0 hdR).2]
  norm_num

/-- Exact local sensitivity `3 / 40` at `d_b = fun _ ↦ 9 / 2` on `twoBusConcreteNetwork` with
`ρ = 200`, `θBar = ![0, -7 / 20]`, `μ₁ = 0`. -/
theorem twoBusCounterexample_localSens_db :
    opfLocalSensitivity twoBusConcreteNetwork twoBusPartition 1 twoBusCounterexampleUniverse 1
      (zonalSubproblemQuery twoBusConcreteNetwork twoBusPartition 0 1 200 ![0, -7 / 20] 0)
      (fun _ ↦ 9 / 2) = 3 / 40 := by
  have hd : (fun _ : ↥(twoBusPartition.domesticNodes 1) ↦ (9 / 2 : ℝ)) ∈
      twoBusCounterexampleUniverse := ⟨by norm_num, by norm_num⟩
  have hdL : (fun _ : ↥(twoBusPartition.domesticNodes 1) ↦ max (1 : ℝ) (9 / 2 - 1)) ∈
      twoBusCounterexampleUniverse := ⟨by norm_num, by norm_num⟩
  have hdR : (fun _ : ↥(twoBusPartition.domesticNodes 1) ↦ min (7 : ℝ) (9 / 2 + 1)) ∈
      twoBusCounterexampleUniverse := ⟨by norm_num, by norm_num⟩
  rw [twoBusCounterexample_localSens_eq ![0, -7 / 20] 0 hd,
    (twoBusConcrete_query_eq ![0, -7 / 20] 0 hd).2,
    (twoBusConcrete_query_eq ![0, -7 / 20] 0 hdL).2,
    (twoBusConcrete_query_eq ![0, -7 / 20] 0 hdR).2]
  norm_num

/-- Counterexample to single-iteration local-sensitivity Laplace calibration: on
`twoBusConcreteNetwork` (every `d₁ ∈ twoBusCounterexampleUniverse` satisfies `BaseAssumption`),
the adjacent loads `3.5` and `4.5` have distinct positive local sensitivities `1 / 10` and `3 / 40`,
so `dpAdmmLocalScaleMechanism` fails `(ε', 0)`-differential privacy for every `ε > 0` and every
`ε' : ℝ`. -/
theorem counterexample_dp_admm_local_sensitivity_not_dp {ε : ℝ} (hε : 0 < ε) (ε' : ℝ) :
    (∀ d₁ ∈ twoBusCounterexampleUniverse,
      BaseAssumption twoBusConcreteNetwork twoBusPartition 0 ![5, d₁ ⟨1, twoBus_dom1_mem⟩]) ∧
    ¬ IsRelationDP
      (fun d d' ↦ d ∈ twoBusCounterexampleUniverse ∧ d' ∈ twoBusCounterexampleUniverse ∧
        opfLoadAdj twoBusPartition 1 1 d d')
      (dpAdmmLocalScaleMechanism twoBusConcreteNetwork twoBusPartition 0 1 200
        ![0, -7 / 20] 0 twoBusCounterexampleUniverse 1 ε) ε' 0 := by
  refine ⟨fun _ hd ↦ baseAssumption_twoBusCounterexampleUniverse hd, fun hDP ↦ ?_⟩
  have hpair := twoBusCounterexample_const_adj (a := 7 / 2) (b := 9 / 2)
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
  have hInd := hDP.apply hpair
  rw [dpAdmmLocalScaleMechanism_def, dpAdmmLocalScaleMechanism_def,
    twoBusCounterexample_localSens_da, twoBusCounterexample_localSens_db] at hInd
  have _ : Nonempty ↥(boundaryNodes twoBusConcreteNetwork twoBusPartition 1) :=
    ⟨⟨1, twoBus_bnd1_mem⟩⟩
  exact not_isApproxIndistinguishable_laplacePiMeasure_of_ne_scale _ _
    (div_pos (by norm_num) hε) (div_pos (by norm_num) hε)
    (fun h ↦ by have := (div_left_inj₀ hε.ne').mp h; norm_num at this) ε' hInd

end TwoBusCounterexampleSetup

/-! ### 4. Multi-Iteration Composition and Local-Sensitivity Counterexample -/

section MultiIterComposition
variable {V E Z : Type*} [Fintype V] [Fintype E] [Fintype Z] [DecidableEq V] [DecidableEq E]
  [DecidableEq Z]

/-- `T`-step adaptive sequential composition for DP-ADMM: with measurable peer policy `peer` and
dataset-independent sensitivity upper bounds `Δ t > 0` for `t < T`, noise scales `T * Δ t / ε`
achieve relational `(ε, 0)`-differential privacy across `T` closed-loop iterations. -/
theorem theorem_dp_admm_composition_global {net : DCOPFNetwork V E} {part : ZonalPartition V Z}
    {ref : V} {z : Z} {ρ : ℝ} {θBar₀ : V → ℝ}
    {μ₀ : ∀ z' : Z, ↥(boundaryNodes net part z') → ℝ}
    {peer : ∀ s : ℕ, (Fin s → (↥(boundaryNodes net part z) → ℝ)) →
      ∀ z' : Z, z' ≠ z → ↥(boundaryNodes net part z') → ℝ}
    {U : Set (↥(part.domesticNodes z) → ℝ)} {α : ℝ}
    (hcomp : ∀ d ∈ U, IsCompact (zonalGroundedFeasibleSet net part ref z d))
    (hne : ∀ d ∈ U, (zonalGroundedFeasibleSet net part ref z d).Nonempty)
    (hc₂ : ∀ i : ↥(part.domesticNodes z), 0 < net.c₂ i.1) (hρ : 0 < ρ)
    (hpeer : ∀ (s : ℕ) (z' : Z) (hz : z' ≠ z), Measurable (fun hist ↦ peer s hist z' hz))
    {T : ℕ} {Δ : ℕ → ℝ} {ε : ℝ} (hT : 0 < T) (hε : 0 < ε) (hΔ : ∀ t < T, 0 < Δ t)
    (hsens : ∀ t < T, ∀ (hist : Fin t → (↥(boundaryNodes net part z) → ℝ)) (d d' : ↥U),
      opfLoadAdj part z α d.1 d'.1 →
      vecL1Dist (admmClosedLoopQuery net part ref z ρ θBar₀ μ₀ peer t d.1 hist)
        (admmClosedLoopQuery net part ref z ρ θBar₀ μ₀ peer t d'.1 hist) ≤ Δ t) :
    IsRelationDP (fun d d' : ↥U ↦ opfLoadAdj part z α d.1 d'.1)
      (dpAdmmFixedScaleTranscript net part ref z ρ θBar₀ μ₀ peer U hcomp hne hc₂ hρ hpeer
        T Δ ε) ε 0 :=
  isRelationDP_adaptiveLaplaceTranscript hT hε _ hΔ hsens

end MultiIterComposition

section MultiIterCounterexample

/-- For `0 < T` and Markov step kernels `step t d` (`t < T`), projecting the `T`-step adaptive
transcript onto round `0` recovers the round-`0` kernel distribution `step 0 d Fin.elim0`. -/
theorem adaptiveTranscriptMeasure_map_zero {D Y : Type*} [MeasurableSpace Y]
    {T : ℕ} {step : ∀ t : ℕ, D → Kernel (Fin t → Y) Y} {d : D} (hT : 0 < T)
    (hM : ∀ t < T, IsMarkovKernel (step t d)) :
    (adaptiveTranscriptMeasure T step d).map (fun h ↦ h ⟨0, hT⟩) = step 0 d Fin.elim0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hT.ne'
  induction k with
  | zero =>
    have _ : IsMarkovKernel (step 0 d) := hM 0 (Nat.zero_lt_succ 0)
    ext s hs
    rw [Measure.map_apply (measurable_pi_apply (⟨0, hT⟩ : Fin 1)) hs,
      adaptiveTranscriptMeasure_succ,
      Measure.map_apply (measurable_snoc_uncurry 0)
        ((measurable_pi_apply (⟨0, hT⟩ : Fin 1)) hs)]
    have hpre : (fun p : (Fin 0 → Y) × Y ↦ (Fin.snoc p.1 p.2 : Fin 1 → Y)) ⁻¹'
        ((fun h : Fin 1 → Y ↦ h ⟨0, hT⟩) ⁻¹' s) = Set.univ ×ˢ s := by
      ext ⟨a, b⟩; simp [Fin.snoc]
    rw [hpre, Measure.compProd_apply_prod MeasurableSet.univ hs, adaptiveTranscriptMeasure_zero,
      Measure.restrict_univ, lintegral_dirac]
  | succ k ih =>
    have _ : IsMarkovKernel (step (k + 1) d) := hM (k + 1) (Nat.lt_succ_self (k + 1))
    have _ : IsProbabilityMeasure (adaptiveTranscriptMeasure (k + 1) step d) :=
      isProbabilityMeasure_adaptiveTranscriptMeasure_of_lt
        fun t ht ↦ hM t (Nat.lt_succ_of_lt ht)
    rw [← ih (Nat.zero_lt_succ k) (fun t ht ↦ hM t (Nat.lt_succ_of_lt ht))]
    ext s hs
    have h0_eq : (⟨0, hT⟩ : Fin (k + 2)) = (⟨0, Nat.zero_lt_succ k⟩ : Fin (k + 1)).castSucc := rfl
    rw [Measure.map_apply (measurable_pi_apply (⟨0, hT⟩ : Fin (k + 2))) hs,
      Measure.map_apply (measurable_pi_apply (⟨0, Nat.zero_lt_succ k⟩ : Fin (k + 1))) hs,
      adaptiveTranscriptMeasure_succ,
      Measure.map_apply (measurable_snoc_uncurry (k + 1))
        ((measurable_pi_apply (⟨0, hT⟩ : Fin (k + 2))) hs)]
    have hpre : (fun p : (Fin (k + 1) → Y) × Y ↦ (Fin.snoc p.1 p.2 : Fin (k + 2) → Y)) ⁻¹'
        ((fun h : Fin (k + 2) → Y ↦ h ⟨0, hT⟩) ⁻¹' s) =
        ((fun h : Fin (k + 1) → Y ↦ h ⟨0, Nat.zero_lt_succ k⟩) ⁻¹' s) ×ˢ Set.univ := by
      ext ⟨a, b⟩; simp [Set.mem_preimage, h0_eq]
    rw [hpre, Measure.compProd_apply_prod
      ((measurable_pi_apply (⟨0, Nat.zero_lt_succ k⟩ : Fin (k + 1))) hs) MeasurableSet.univ]
    simp

/-- Counterexample to multi-iteration local-sensitivity DP-ADMM calibration for any `T`-step
transcript whose round-`0` marginal uses scale `T * opfLocalSensitivity / ε`: on
`twoBusConcreteNetwork`, relational `(ε', 0)`-differential privacy fails for every `T > 0`,
`ε > 0`, and `ε' : ℝ`. -/
theorem counterexample_dp_admm_multi_iter_local_not_dp {T : ℕ} (hT : 0 < T) {ε : ℝ} (hε : 0 < ε)
    (ε' : ℝ)
    (M : (↥(twoBusPartition.domesticNodes 1) → ℝ) →
      Measure (Fin T → (↥(boundaryNodes twoBusConcreteNetwork twoBusPartition 1) → ℝ)))
    (hround0 : ∀ d ∈ twoBusCounterexampleUniverse,
      (M d).map (fun h ↦ h ⟨0, hT⟩) =
        laplacePiMeasure
          (zonalSubproblemQuery twoBusConcreteNetwork twoBusPartition 0 1 200 ![0, -7 / 20] 0 d)
          ((T : ℝ) * opfLocalSensitivity twoBusConcreteNetwork twoBusPartition 1
            twoBusCounterexampleUniverse 1
            (zonalSubproblemQuery twoBusConcreteNetwork twoBusPartition 0 1 200 ![0, -7 / 20] 0) d /
            ε)) :
    ¬ IsRelationDP
      (fun d d' ↦ d ∈ twoBusCounterexampleUniverse ∧ d' ∈ twoBusCounterexampleUniverse ∧
        opfLoadAdj twoBusPartition 1 1 d d') M ε' 0 := by
  intro hDP
  have hpair := twoBusCounterexample_const_adj (a := 7 / 2) (b := 9 / 2)
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
  have hInd := (hDP.map (measurable_pi_apply ⟨0, hT⟩)).apply hpair
  rw [hround0 _ hpair.1, hround0 _ hpair.2.1, twoBusCounterexample_localSens_da,
    twoBusCounterexample_localSens_db] at hInd
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have _ : Nonempty ↥(boundaryNodes twoBusConcreteNetwork twoBusPartition 1) :=
    ⟨⟨1, twoBus_bnd1_mem⟩⟩
  exact not_isApproxIndistinguishable_laplacePiMeasure_of_ne_scale _ _
    (div_pos (mul_pos hTpos (by norm_num)) hε) (div_pos (mul_pos hTpos (by norm_num)) hε)
    (fun h ↦ by
      have h1 := mul_left_cancel₀ hTpos.ne' ((div_left_inj₀ hε.ne').mp h)
      norm_num at h1) ε' hInd

private lemma laplaceMeasure_map_mul_add {b : ℝ} (hb : 0 < b) (μ : ℝ) :
    (TauCeti.Probability.laplaceMeasure 0 1).map (fun x : ℝ ↦ b * x + μ) =
      TauCeti.Probability.laplaceMeasure μ b := by
  have hfn : (fun x : ℝ ↦ b * x + μ) = (fun x : ℝ ↦ μ + b * x) := funext fun _ ↦ add_comm _ _
  rw [hfn, TauCeti.Probability.laplaceMeasure_map_affine 0 1 μ hb.ne', mul_zero, add_zero,
    abs_of_pos hb, mul_one]

private lemma laplacePiMeasure_map_mul_add {ι : Type*} [Fintype ι] {b : ℝ} (hb : 0 < b)
    (μ : ι → ℝ) :
    (laplacePiMeasure (0 : ι → ℝ) 1).map (fun ξ i ↦ b * ξ i + μ i) = laplacePiMeasure μ b := by
  have _ : ∀ i, IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure (μ i) b) :=
    fun i ↦ TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hb (μ i)
  have _ : ∀ i, IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure ((0 : ι → ℝ) i) 1) :=
    fun i ↦ TauCeti.Probability.isProbabilityMeasure_laplaceMeasure zero_lt_one _
  have hm : Measurable (fun ξ : ι → ℝ ↦ fun i ↦ b * ξ i + μ i) :=
    measurable_pi_iff.mpr fun i ↦
      (measurable_const.mul (measurable_pi_apply i)).add measurable_const
  rw [laplacePiMeasure_def]
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have hpre : (fun ξ : ι → ℝ ↦ fun i ↦ b * ξ i + μ i) ⁻¹' Set.univ.pi s =
      Set.univ.pi fun i ↦ (fun x : ℝ ↦ b * x + μ i) ⁻¹' s i := by
    ext ξ; simp
  rw [hpre, Measure.pi_pi]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← Measure.map_apply ((measurable_const_mul b).add_const (μ i)) (hs i), Pi.zero_apply,
    laplaceMeasure_map_mul_add hb (μ i)]

/-- Markov kernel adding centered product Laplace noise with state-dependent measurable scale `b`
to a measurable query `q`. -/
noncomputable def adaptiveLaplaceKernelVar {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    (q : α → (ι → ℝ)) (b : α → ℝ) (hq : Measurable q) (hb : Measurable b) : Kernel α (ι → ℝ) :=
  Kernel.mapOfMeasurable
    (Kernel.id ×ₖ Kernel.const α (laplacePiMeasure (0 : ι → ℝ) 1))
    (fun p i ↦ b p.1 * p.2 i + q p.1 i)
    (measurable_pi_iff.mpr fun i ↦
      ((hb.comp measurable_fst).mul ((measurable_pi_apply i).comp measurable_snd)).add
        (((measurable_pi_apply i).comp hq).comp measurable_fst))

/-- Pointwise evaluation of `adaptiveLaplaceKernelVar` when `0 < b a`. -/
theorem adaptiveLaplaceKernelVar_apply {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    (q : α → (ι → ℝ)) (b : α → ℝ) (hq : Measurable q) (hb : Measurable b) {a : α}
    (hba : 0 < b a) :
    adaptiveLaplaceKernelVar q b hq hb a = laplacePiMeasure (q a) (b a) := by
  have hm : Measurable (fun p : α × (ι → ℝ) ↦ fun i ↦ b p.1 * p.2 i + q p.1 i) :=
    measurable_pi_iff.mpr fun i ↦
      ((hb.comp measurable_fst).mul ((measurable_pi_apply i).comp measurable_snd)).add
        (((measurable_pi_apply i).comp hq).comp measurable_fst)
  simp only [adaptiveLaplaceKernelVar, Kernel.mapOfMeasurable_eq_map]
  rw [Kernel.map_apply _ hm, Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply,
    Measure.dirac_prod, Measure.map_map hm measurable_prodMk_left]
  exact laplacePiMeasure_map_mul_add hba (q a)

/-- `adaptiveLaplaceKernelVar` is always a Markov kernel. -/
theorem isMarkovKernel_adaptiveLaplaceKernelVar {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    (q : α → (ι → ℝ)) (b : α → ℝ) (hq : Measurable q) (hb : Measurable b) :
    IsMarkovKernel (adaptiveLaplaceKernelVar q b hq hb) := by
  have _ : IsProbabilityMeasure (laplacePiMeasure (0 : ι → ℝ) 1) :=
    isProbabilityMeasure_laplacePiMeasure zero_lt_one (0 : ι → ℝ)
  have hm : Measurable (fun p : α × (ι → ℝ) ↦ fun i ↦ b p.1 * p.2 i + q p.1 i) :=
    measurable_pi_iff.mpr fun i ↦
      ((hb.comp measurable_fst).mul ((measurable_pi_apply i).comp measurable_snd)).add
        (((measurable_pi_apply i).comp hq).comp measurable_fst)
  refine ⟨fun a ↦ ?_⟩
  simp only [adaptiveLaplaceKernelVar, Kernel.mapOfMeasurable_eq_map]
  rw [Kernel.map_apply _ hm, Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply,
    Measure.dirac_prod, Measure.map_map hm measurable_prodMk_left]
  exact (Measure.isProbabilityMeasure_map_iff
    (hm.comp measurable_prodMk_left).aemeasurable).mpr inferInstance

private lemma twoBusCounterexample_zonal_nonempty {d : ↥(twoBusPartition.domesticNodes 1) → ℝ}
    (hd : d ∈ twoBusCounterexampleUniverse) :
    (zonalGroundedFeasibleSet twoBusConcreteNetwork twoBusPartition 0 1 d).Nonempty := by
  have hbase := baseAssumption_twoBusCounterexampleUniverse hd
  convert hbase.zonalGroundedFeasibleSet_nonempty 1 using 2
  ext ⟨v, hv⟩
  have hv1 : v = 1 := by simpa using hv
  subst hv1; simp

private noncomputable def twoBusLocalSensOfPair (T : ℕ) (ε : ℝ)
    (d : ↥twoBusCounterexampleUniverse)
    (p : (Fin 2 → ℝ) × (↥(boundaryNodes twoBusConcreteNetwork twoBusPartition 1) → ℝ)) : ℝ :=
  (T : ℝ) * opfLocalSensitivity twoBusConcreteNetwork twoBusPartition 1
    twoBusCounterexampleUniverse 1
    (zonalSubproblemQuery twoBusConcreteNetwork twoBusPartition 0 1 200 p.1 p.2) d.1 / ε

private lemma measurable_twoBusLocalSensOfPair (T : ℕ) (ε : ℝ)
    (d : ↥twoBusCounterexampleUniverse) :
    Measurable (twoBusLocalSensOfPair T ε d) := by
  have hqm : ∀ d' ∈ twoBusCounterexampleUniverse,
      Measurable (fun p : (Fin 2 → ℝ) ×
          (↥(boundaryNodes twoBusConcreteNetwork twoBusPartition 1) → ℝ) ↦
        zonalSubproblemQuery twoBusConcreteNetwork twoBusPartition 0 1 200 p.1 p.2 d'
          ⟨1, twoBus_bnd1_mem⟩) := fun d' hd' ↦
    (measurable_pi_apply (⟨1, twoBus_bnd1_mem⟩ :
      ↥(boundaryNodes twoBusConcreteNetwork twoBusPartition 1))).comp
      (measurable_zonalSubproblemQuery
        (isCompact_zonalGroundedFeasibleSet_twoBusNetwork (by norm_num) (by norm_num) 1 d')
        (twoBusCounterexample_zonal_nonempty hd')
        (fun i ↦ (baseAssumption_twoBusCounterexampleUniverse hd').c₂_pos i.1)
        (by norm_num))
  let x := d.1 ⟨1, twoBus_dom1_mem⟩
  let dL : ↥(twoBusPartition.domesticNodes 1) → ℝ := fun _ ↦ max 1 (x - 1)
  let dR : ↥(twoBusPartition.domesticNodes 1) → ℝ := fun _ ↦ min 7 (x + 1)
  have hdL : dL ∈ twoBusCounterexampleUniverse :=
    ⟨le_max_left _ _, max_le (by norm_num) (by linarith [d.2.2])⟩
  have hdR : dR ∈ twoBusCounterexampleUniverse :=
    ⟨le_min (by norm_num) (by linarith [d.2.1]), min_le_left _ _⟩
  have heq : twoBusLocalSensOfPair T ε d = fun p ↦
      let q := zonalSubproblemQuery twoBusConcreteNetwork twoBusPartition 0 1 200 p.1 p.2
      (T : ℝ) * max (q dL ⟨1, twoBus_bnd1_mem⟩ - q d.1 ⟨1, twoBus_bnd1_mem⟩)
        (q d.1 ⟨1, twoBus_bnd1_mem⟩ - q dR ⟨1, twoBus_bnd1_mem⟩) / ε :=
    funext fun p ↦ by
      unfold twoBusLocalSensOfPair
      rw [twoBusCounterexample_localSens_eq p.1 p.2 d.2]
  rw [heq]
  exact (measurable_const.mul
    (((hqm dL hdL).sub (hqm d.1 d.2)).max ((hqm d.1 d.2).sub (hqm dR hdR)))).div_const ε

private lemma measurable_twoBusLocalSens_of_state
    (peer : ∀ s : ℕ, (Fin s → (↥(boundaryNodes twoBusConcreteNetwork twoBusPartition 1) → ℝ)) →
      ∀ z' : Fin 2, z' ≠ 1 → ↥(boundaryNodes twoBusConcreteNetwork twoBusPartition z') → ℝ)
    (hpeer : ∀ (s : ℕ) (z' : Fin 2) (hz : z' ≠ 1), Measurable (fun hist ↦ peer s hist z' hz))
    (T : ℕ) (ε : ℝ) (t : ℕ) (d : ↥twoBusCounterexampleUniverse) :
    Measurable (twoBusLocalSensOfPair T ε d ∘ fun hist : Fin t →
        (↥(boundaryNodes twoBusConcreteNetwork twoBusPartition 1) → ℝ) ↦
      let st := admmStateFromHistory twoBusConcreteNetwork twoBusPartition 1 200
        ![0, -7 / 20] 0 peer t hist
      (st.1, st.2 1)) := by
  have hst := measurable_admmStateFromHistory (net := twoBusConcreteNetwork)
    (part := twoBusPartition) (z := 1) (ρ := 200) (θBar₀ := ![0, -7 / 20]) (μ₀ := 0) hpeer t
  exact (measurable_twoBusLocalSensOfPair T ε d).comp
    ((measurable_fst.comp hst).prodMk
      ((measurable_pi_apply (1 : Fin 2)).comp (measurable_snd.comp hst)))

/-- Concrete `T`-step closed-loop dynamic-perturbation (DP-ADMM) transcript on
`twoBusConcreteNetwork` calibrating each round `t < T` with the dynamic round-`t` local
sensitivity `T * δ_1^t(d; hist) / ε`. -/
noncomputable def dpAdmmTwoBusLocalTranscript
    (peer : ∀ s : ℕ, (Fin s → (↥(boundaryNodes twoBusConcreteNetwork twoBusPartition 1) → ℝ)) →
      ∀ z' : Fin 2, z' ≠ 1 → ↥(boundaryNodes twoBusConcreteNetwork twoBusPartition z') → ℝ)
    (hpeer : ∀ (s : ℕ) (z' : Fin 2) (hz : z' ≠ 1), Measurable (fun hist ↦ peer s hist z' hz))
    (T : ℕ) (ε : ℝ) (d : ↥twoBusCounterexampleUniverse) :
    Measure (Fin T → (↥(boundaryNodes twoBusConcreteNetwork twoBusPartition 1) → ℝ)) :=
  adaptiveTranscriptMeasure T
    (fun t (d' : ↥twoBusCounterexampleUniverse) ↦
      adaptiveLaplaceKernelVar
        (admmClosedLoopQuery twoBusConcreteNetwork twoBusPartition 0 1 200 ![0, -7 / 20] 0 peer
          t d'.1)
        (twoBusLocalSensOfPair T ε d' ∘ fun hist ↦
          let st := admmStateFromHistory twoBusConcreteNetwork twoBusPartition 1 200
            ![0, -7 / 20] 0 peer t hist
          (st.1, st.2 1))
        (measurable_admmClosedLoopQuery
          (isCompact_zonalGroundedFeasibleSet_twoBusNetwork (by norm_num) (by norm_num) 1 d'.1)
          (twoBusCounterexample_zonal_nonempty d'.2)
          (fun i ↦ (baseAssumption_twoBusCounterexampleUniverse d'.2).c₂_pos i.1)
          (by norm_num) hpeer)
        (measurable_twoBusLocalSens_of_state peer hpeer T ε t d')) d

/-- Concrete closed-loop counterexample to multi-iteration local-sensitivity DP-ADMM calibration:
the `T`-step closed-loop transcript `dpAdmmTwoBusLocalTranscript` on `twoBusConcreteNetwork`
fails relational `(ε', 0)`-differential privacy for every `T > 0`, `ε > 0`, measurable `peer`,
and `ε' : ℝ`. -/
theorem counterexample_dp_admm_twoBus_local_transcript_not_dp
    (peer : ∀ s : ℕ, (Fin s → (↥(boundaryNodes twoBusConcreteNetwork twoBusPartition 1) → ℝ)) →
      ∀ z' : Fin 2, z' ≠ 1 → ↥(boundaryNodes twoBusConcreteNetwork twoBusPartition z') → ℝ)
    (hpeer : ∀ (s : ℕ) (z' : Fin 2) (hz : z' ≠ 1), Measurable (fun hist ↦ peer s hist z' hz))
    {T : ℕ} (hT : 0 < T) {ε : ℝ} (hε : 0 < ε) (ε' : ℝ) :
    ¬ IsRelationDP
      (fun d d' : ↥twoBusCounterexampleUniverse ↦ opfLoadAdj twoBusPartition 1 1 d.1 d'.1)
      (dpAdmmTwoBusLocalTranscript peer hpeer T ε) ε' 0 := by
  intro hDP
  have hpair := twoBusCounterexample_const_adj (a := 7 / 2) (b := 9 / 2)
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
  let d_a : ↥twoBusCounterexampleUniverse := ⟨fun _ ↦ 7 / 2, hpair.1⟩
  let d_b : ↥twoBusCounterexampleUniverse := ⟨fun _ ↦ 9 / 2, hpair.2.1⟩
  have hInd := (hDP.map (measurable_pi_apply (⟨0, hT⟩ : Fin T))).apply
    (d := d_a) (d' := d_b) hpair.2.2
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hmarg : ∀ d : ↥twoBusCounterexampleUniverse,
      (dpAdmmTwoBusLocalTranscript peer hpeer T ε d).map (fun h ↦ h ⟨0, hT⟩) =
        laplacePiMeasure
          (zonalSubproblemQuery twoBusConcreteNetwork twoBusPartition 0 1 200 ![0, -7 / 20] 0 d.1)
          ((T : ℝ) * opfLocalSensitivity twoBusConcreteNetwork twoBusPartition 1
            twoBusCounterexampleUniverse 1
            (zonalSubproblemQuery twoBusConcreteNetwork twoBusPartition 0 1 200 ![0, -7 / 20] 0)
            d.1 / ε) := fun d ↦ by
    rw [dpAdmmTwoBusLocalTranscript, adaptiveTranscriptMeasure_map_zero hT
      (fun _ _ ↦ isMarkovKernel_adaptiveLaplaceKernelVar _ _ _ _)]
    have hpos : 0 < (T : ℝ) * opfLocalSensitivity twoBusConcreteNetwork twoBusPartition 1
        twoBusCounterexampleUniverse 1
        (zonalSubproblemQuery twoBusConcreteNetwork twoBusPartition 0 1 200 ![0, -7 / 20] 0)
        d.1 / ε :=
      div_pos (mul_pos hTpos (twoBusCounterexample_localSens_pos ![0, -7 / 20] 0 d.2)) hε
    rw [adaptiveLaplaceKernelVar_apply _ _ _ _
      (by simpa only [Function.comp_apply, twoBusLocalSensOfPair,
        admmStateFromHistory_zero, Pi.zero_apply] using hpos)]
    simp only [Function.comp_apply, twoBusLocalSensOfPair, admmClosedLoopQuery_zero,
      admmStateFromHistory_zero, Pi.zero_apply]
  rw [hmarg d_a, hmarg d_b, twoBusCounterexample_localSens_da,
    twoBusCounterexample_localSens_db] at hInd
  have _ : Nonempty ↥(boundaryNodes twoBusConcreteNetwork twoBusPartition 1) :=
    ⟨⟨1, twoBus_bnd1_mem⟩⟩
  exact not_isApproxIndistinguishable_laplacePiMeasure_of_ne_scale _ _
    (div_pos (mul_pos hTpos (by norm_num)) hε) (div_pos (mul_pos hTpos (by norm_num)) hε)
    (fun h ↦ by
      have h1 := mul_left_cancel₀ hTpos.ne' ((div_left_inj₀ hε.ne').mp h)
      norm_num at h1) ε' hInd

end MultiIterCounterexample

/-! ### 5. Multi-Iteration Static-Perturbation SP-ADMM Counterexample -/

section SPADMMCounterexample

/-- Constant grounded peer policy on `twoBusConcreteNetwork` in which Zone 0 releases angle `0` at
reference bus `0` and angle `1 / 4` at bus `1` (strictly feasible for Zone 0 at load `d₀ = 5`). -/
noncomputable def spAdmmCounterexamplePeer (s : ℕ)
    (_ : Fin s → (↥(boundaryNodes twoBusConcreteNetwork twoBusPartition 1) → ℝ))
    (z' : Fin 2) (_ : z' ≠ 1) (i : ↥(boundaryNodes twoBusConcreteNetwork twoBusPartition z')) :
    ℝ :=
  if i.1 = 1 then 1 / 4 else 0

/-- Measurability of `spAdmmCounterexamplePeer` for every round and peer zone. -/
theorem measurable_spAdmmCounterexamplePeer (s : ℕ) (z' : Fin 2) (hz : z' ≠ 1) :
    Measurable (fun hist ↦ spAdmmCounterexamplePeer s hist z' hz) :=
  measurable_const

private lemma spAdmmCounterexample_round1_signal
    (hist : Fin 1 → (↥(boundaryNodes twoBusConcreteNetwork twoBusPartition 1) → ℝ)) :
    let st := admmStateFromHistory twoBusConcreteNetwork twoBusPartition 1 200 ![0, -1] 0
      spAdmmCounterexamplePeer 1 hist
    st.2 1 ⟨1, twoBus_bnd1_mem⟩ + 200 * st.1 1 = 50 := by
  intro st
  have h10 : (1 : Fin 2) ∈ boundaryNodes twoBusConcreteNetwork twoBusPartition 0 := by
    simp
  have hzones : Finset.univ.filter
      (fun z' : Fin 2 ↦ (1 : Fin 2) ∈ boundaryNodes twoBusConcreteNetwork twoBusPartition z') =
      Finset.univ := by
    ext z'; simp
  have hcons : st.1 1 = (1 / 4 + hist 0 ⟨1, twoBus_bnd1_mem⟩) / 2 := by
    change consensusUpdate twoBusConcreteNetwork twoBusPartition 200 0
      (combineBoundaryReleases twoBusConcreteNetwork twoBusPartition 1 (hist (Fin.last 0))
        (spAdmmCounterexamplePeer 0 (Fin.init hist))) 1 = _
    rw [consensusUpdate_def]
    simp only [hzones, Finset.univ_nonempty, ↓reduceIte, Finset.card_univ, Fintype.card_fin,
      Nat.cast_ofNat, Fin.sum_univ_two, h10, twoBus_bnd1_mem, ↓reduceDIte, Pi.zero_apply, zero_div,
      sub_zero]
    rw [combineBoundaryReleases_of_ne _ _ _ _ _ (by decide : (0 : Fin 2) ≠ 1),
      combineBoundaryReleases_self]
    simp [spAdmmCounterexamplePeer]
  have hdual : st.2 1 ⟨1, twoBus_bnd1_mem⟩ =
      200 * (st.1 1 - hist 0 ⟨1, twoBus_bnd1_mem⟩) := by
    change dualUpdate twoBusConcreteNetwork twoBusPartition 1 200 0 (st.1)
      (combineBoundaryReleases twoBusConcreteNetwork twoBusPartition 1 (hist (Fin.last 0))
        (spAdmmCounterexamplePeer 0 (Fin.init hist)) 1) ⟨1, twoBus_bnd1_mem⟩ = _
    rw [combineBoundaryReleases_self, dualUpdate_apply, Pi.zero_apply, zero_add]
    rfl
  linarith

/-- Two-iteration counterexample to uniform multi-iteration privacy of static-perturbation ADMM
(SP-ADMM): on `twoBusConcreteNetwork` with `ρ = 200`, `θBar₀ = ![0, -1]`, `μ₀ = 0`, and
`spAdmmCounterexamplePeer`, the `1`-adjacent load datasets `d_a = 1` and `d_b = 2` both satisfy
`BaseAssumption`, yet the difference `y₁(1) - y₀(1)` cancels the reused noise `ξ` identically and
equals `3 / 20` on `d_a` versus `1 / 5` on `d_b`. Consequently, `spAdmmTranscript` for `T = 2`
fails `(ε', 0)`-differential privacy for every `Δ > 0`, `ε > 0`, and `ε' : ℝ`. -/
theorem counterexample_sp_admm_two_iter_not_dp {Δ ε : ℝ} (hΔ : 0 < Δ) (hε : 0 < ε) (ε' : ℝ) :
    let d_a : ↥(twoBusPartition.domesticNodes 1) → ℝ := fun _ ↦ 1
    let d_b : ↥(twoBusPartition.domesticNodes 1) → ℝ := fun _ ↦ 2
    BaseAssumption twoBusConcreteNetwork twoBusPartition 0 ![5, d_a ⟨1, twoBus_dom1_mem⟩] ∧
    BaseAssumption twoBusConcreteNetwork twoBusPartition 0 ![5, d_b ⟨1, twoBus_dom1_mem⟩] ∧
    opfLoadAdj twoBusPartition 1 1 d_a d_b ∧
    ¬ IsRelationDP
      (fun d d' ↦ d ∈ twoBusCounterexampleUniverse ∧ d' ∈ twoBusCounterexampleUniverse ∧
        opfLoadAdj twoBusPartition 1 1 d d')
      (spAdmmTranscript twoBusConcreteNetwork twoBusPartition 0 1 200 ![0, -1] 0
        spAdmmCounterexamplePeer 2 Δ ε) ε' 0 := by
  intro d_a d_b
  have hpair := twoBusCounterexample_const_adj (a := 1) (b := 2)
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
  have ha : d_a ∈ twoBusCounterexampleUniverse := hpair.1
  have hb : d_b ∈ twoBusCounterexampleUniverse := hpair.2.1
  have hadj : opfLoadAdj twoBusPartition 1 1 d_a d_b := hpair.2.2
  refine ⟨baseAssumption_twoBusCounterexampleUniverse ha,
    baseAssumption_twoBusCounterexampleUniverse hb, hadj, fun hDP ↦ ?_⟩
  let traj := spAdmmDeterministicTrajectory twoBusConcreteNetwork twoBusPartition 0 1 200
    ![0, -1] 0 spAdmmCounterexamplePeer
  have htraj_diff : ∀ (d : ↥(twoBusPartition.domesticNodes 1) → ℝ)
      (ξ : ↥(boundaryNodes twoBusConcreteNetwork twoBusPartition 1) → ℝ),
      traj d 2 ξ 1 ⟨1, twoBus_bnd1_mem⟩ - traj d 2 ξ 0 ⟨1, twoBus_bnd1_mem⟩ =
        admmClosedLoopQuery twoBusConcreteNetwork twoBusPartition 0 1 200 ![0, -1] 0
          spAdmmCounterexamplePeer 1 d (traj d 1 ξ) ⟨1, twoBus_bnd1_mem⟩ -
        zonalSubproblemQuery twoBusConcreteNetwork twoBusPartition 0 1 200 ![0, -1] 0 d
          ⟨1, twoBus_bnd1_mem⟩ := fun d ξ ↦ by
    have h1 : traj d 2 ξ 1 ⟨1, twoBus_bnd1_mem⟩ =
        admmClosedLoopQuery twoBusConcreteNetwork twoBusPartition 0 1 200 ![0, -1] 0
          spAdmmCounterexamplePeer 1 d (traj d 1 ξ) ⟨1, twoBus_bnd1_mem⟩ +
        ξ ⟨1, twoBus_bnd1_mem⟩ := by
      change (Fin.snoc (traj d 1 ξ) _ : Fin 2 → _) (Fin.last 1) ⟨1, twoBus_bnd1_mem⟩ = _
      rw [Fin.snoc_last]; rfl
    have h0 : traj d 2 ξ 0 ⟨1, twoBus_bnd1_mem⟩ =
        zonalSubproblemQuery twoBusConcreteNetwork twoBusPartition 0 1 200 ![0, -1] 0 d
          ⟨1, twoBus_bnd1_mem⟩ +
        ξ ⟨1, twoBus_bnd1_mem⟩ := by
      change (Fin.snoc (traj d 1 ξ) _ : Fin 2 → _) (0 : Fin 1).castSucc ⟨1, twoBus_bnd1_mem⟩ = _
      rw [Fin.snoc_castSucc]
      change (Fin.snoc (traj d 0 ξ) _ : Fin 1 → _) (Fin.last 0) ⟨1, twoBus_bnd1_mem⟩ = _
      rw [Fin.snoc_last]; rfl
    linarith
  have hda_val : ∀ ξ : ↥(boundaryNodes twoBusConcreteNetwork twoBusPartition 1) → ℝ,
      traj d_a 2 ξ 1 ⟨1, twoBus_bnd1_mem⟩ - traj d_a 2 ξ 0 ⟨1, twoBus_bnd1_mem⟩ = 3 / 20 := by
    intro ξ
    rw [htraj_diff d_a ξ, admmClosedLoopQuery_def,
      (twoBusConcrete_query_eq _ _ ha).2, (twoBusConcrete_query_eq ![0, -1] 0 ha).2,
      spAdmmCounterexample_round1_signal (traj d_a 1 ξ)]
    norm_num [d_a]
  have hdb_val : ∀ ξ : ↥(boundaryNodes twoBusConcreteNetwork twoBusPartition 1) → ℝ,
      traj d_b 2 ξ 1 ⟨1, twoBus_bnd1_mem⟩ - traj d_b 2 ξ 0 ⟨1, twoBus_bnd1_mem⟩ = 1 / 5 := by
    intro ξ
    rw [htraj_diff d_b ξ, admmClosedLoopQuery_def,
      (twoBusConcrete_query_eq _ _ hb).2, (twoBusConcrete_query_eq ![0, -1] 0 hb).2,
      spAdmmCounterexample_round1_signal (traj d_b 1 ξ)]
    norm_num [d_b]
  let E : Set (Fin 2 → (↥(boundaryNodes twoBusConcreteNetwork twoBusPartition 1) → ℝ)) :=
    (fun h ↦ h 1 ⟨1, twoBus_bnd1_mem⟩ - h 0 ⟨1, twoBus_bnd1_mem⟩) ⁻¹' {(3 : ℝ) / 20}
  have hEm : MeasurableSet E := (measurableSet_singleton _).preimage (by fun_prop)
  have hmeas_traj : ∀ {d : ↥(twoBusPartition.domesticNodes 1) → ℝ},
      d ∈ twoBusCounterexampleUniverse → Measurable (traj d 2) := fun {d} hd ↦
    measurable_spAdmmDeterministicTrajectory
      (isCompact_zonalGroundedFeasibleSet_twoBusNetwork (by norm_num) (by norm_num) 1 d)
      (twoBusCounterexample_zonal_nonempty hd)
      (fun i ↦ (baseAssumption_twoBusCounterexampleUniverse hd).c₂_pos i.1)
      (by norm_num) measurable_spAdmmCounterexamplePeer 2
  have _ : IsProbabilityMeasure
      (laplacePiMeasure (0 : ↥(boundaryNodes twoBusConcreteNetwork twoBusPartition 1) → ℝ)
        (Δ / ε)) :=
    isProbabilityMeasure_laplacePiMeasure (div_pos hΔ hε) _
  have hpa : (spAdmmTranscript twoBusConcreteNetwork twoBusPartition 0 1 200 ![0, -1] 0
      spAdmmCounterexamplePeer 2 Δ ε d_a).real E = 1 := by
    rw [measureReal_def, spAdmmTranscript_def, Measure.map_apply (hmeas_traj ha) hEm]
    have hpre : traj d_a 2 ⁻¹' E = Set.univ :=
      Set.eq_univ_iff_forall.mpr fun ξ ↦ by simp [E, hda_val ξ]
    rw [hpre, measure_univ, ENNReal.toReal_one]
  have hpb : (spAdmmTranscript twoBusConcreteNetwork twoBusPartition 0 1 200 ![0, -1] 0
      spAdmmCounterexamplePeer 2 Δ ε d_b).real E = 0 := by
    rw [measureReal_def, spAdmmTranscript_def, Measure.map_apply (hmeas_traj hb) hEm]
    have hpre : traj d_b 2 ⁻¹' E = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun ξ hξ ↦ by
      have h : (1 : ℝ) / 5 = 3 / 20 := (hdb_val ξ).symm.trans hξ
      norm_num at h
    rw [hpre, measure_empty, ENNReal.toReal_zero]
  have hInd := ((hDP.apply ⟨ha, hb, hadj⟩).approxIndistinguishableReal hEm).1
  rw [hpa, hpb, mul_zero, add_zero] at hInd
  linarith

end SPADMMCounterexample

/-! ### 6. Zonal Feasibility Preservation -/

section FeasibilityPreservation
variable {V E Z : Type*} [Fintype V] [Fintype E] [Fintype Z] [DecidableEq V] [DecidableEq E]
  [DecidableEq Z]

/-- Zonal feasibility preservation under arbitrary (possibly noisy) consensus and dual signals
`(θBar, μ_z)`: the optimal boundary angle response `zonalSubproblemQuery` is realized by a
feasible primal decision `xStar ∈ zonalGroundedFeasibleSet net part ref z d_z`. -/
theorem admm_zonal_feasibility_preserved {net : DCOPFNetwork V E} {part : ZonalPartition V Z}
    {ref : V} {z : Z} {ρ : ℝ} (θBar : V → ℝ) (μ_z : ↥(boundaryNodes net part z) → ℝ)
    {d_z : ↥(part.domesticNodes z) → ℝ}
    (hcomp : IsCompact (zonalGroundedFeasibleSet net part ref z d_z))
    (hne : (zonalGroundedFeasibleSet net part ref z d_z).Nonempty)
    (hc₂ : ∀ i : ↥(part.domesticNodes z), 0 < net.c₂ i.1) (hρ : 0 < ρ) :
    ∃ xStar ∈ zonalGroundedFeasibleSet net part ref z d_z,
      IsMinOn (zonalSubproblemObj net part z ρ θBar μ_z)
        (zonalGroundedFeasibleSet net part ref z d_z) xStar ∧
      restrictToBoundary net part z xStar.2 =
        zonalSubproblemQuery net part ref z ρ θBar μ_z d_z :=
  exists_minimizer_zonalSubproblemQuery θBar μ_z hcomp hne hc₂ hρ

/-- Closed-loop zonal feasibility preservation at every ADMM round `t` and every (possibly noisy)
boundary-release history `hist`. -/
theorem admmClosedLoopQuery_zonal_feasibility_preserved {net : DCOPFNetwork V E}
    {part : ZonalPartition V Z} {ref : V} {z : Z} {ρ : ℝ} (θBar₀ : V → ℝ)
    (μ₀ : ∀ z' : Z, ↥(boundaryNodes net part z') → ℝ)
    (peer : ∀ s : ℕ, (Fin s → (↥(boundaryNodes net part z) → ℝ)) →
      ∀ z' : Z, z' ≠ z → ↥(boundaryNodes net part z') → ℝ)
    (t : ℕ) (hist : Fin t → (↥(boundaryNodes net part z) → ℝ))
    {d_z : ↥(part.domesticNodes z) → ℝ}
    (hcomp : IsCompact (zonalGroundedFeasibleSet net part ref z d_z))
    (hne : (zonalGroundedFeasibleSet net part ref z d_z).Nonempty)
    (hc₂ : ∀ i : ↥(part.domesticNodes z), 0 < net.c₂ i.1) (hρ : 0 < ρ) :
    let st := admmStateFromHistory net part z ρ θBar₀ μ₀ peer t hist
    ∃ xStar ∈ zonalGroundedFeasibleSet net part ref z d_z,
      IsMinOn (zonalSubproblemObj net part z ρ st.1 (st.2 z))
        (zonalGroundedFeasibleSet net part ref z d_z) xStar ∧
      restrictToBoundary net part z xStar.2 =
        admmClosedLoopQuery net part ref z ρ θBar₀ μ₀ peer t d_z hist :=
  admm_zonal_feasibility_preserved _ _ hcomp hne hc₂ hρ

end FeasibilityPreservation

end Papers.arxiv_1910_10136
