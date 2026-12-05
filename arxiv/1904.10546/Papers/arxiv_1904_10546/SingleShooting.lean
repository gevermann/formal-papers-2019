module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajay Sathya, Pantelis Sopasakis,
   Ruben Van Parys, Andreas Themelis, Goele Pipeleers, and Panagiotis Patrinos, "Embedded
   nonlinear model predictive control for obstacle avoidance using PANOC", arXiv:1904.10546 (v1),
   https://arxiv.org/abs/1904.10546 (DOI: https://doi.org/10.23919/ECC.2018.8550253). Original
   paper copyright (c) 2018-2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Panoc.Envelope

/-!
# Single-Shooting Nonlinear MPC, Soft Constraints, and Adjoint Differentiation

Formalizes the single-shooting nonlinear model predictive control (NMPC) problem formulation,
separable product/box control projections, quadratic soft-constraint penalties, exact equivalence
between dynamic-constrained NMPC and single shooting, reverse-mode automatic differentiation
(adjoint method), quadratic stage/terminal cost smoothness, and forward-backward splitting (FBS)
cluster-point convergence from Sections 2.1, 2.2, 2.4, 2.5 and Algorithm 1 of Sathya et al.
(`arXiv:1904.10546v1`).

## Main declarations

* `Papers.arxiv_1904_10546.stackedControlSet`,
  `Papers.arxiv_1904_10546.nonempty_stackedControlSet`,
  `Papers.arxiv_1904_10546.isClosed_stackedControlSet`,
  `Papers.arxiv_1904_10546.isComplete_stackedControlSet`,
  `Papers.arxiv_1904_10546.convex_stackedControlSet`,
  `Papers.arxiv_1904_10546.isCompact_stackedControlSet`,
  `Papers.arxiv_1904_10546.hilbertProjection_stackedControlSet_apply`:
  Cartesian product control constraint set `U₀ × ⋯ × U_{N-1}` in the `L²` product Hilbert space
  `WithLp 2 (Fin N → H_u)` and its separable coordinatewise Hilbert metric projection.
* `Papers.arxiv_1904_10546.controlBox`, `Papers.arxiv_1904_10546.nonempty_controlBox_iff`,
  `Papers.arxiv_1904_10546.isClosed_controlBox`, `Papers.arxiv_1904_10546.convex_controlBox`,
  `Papers.arxiv_1904_10546.isCompact_controlBox`,
  `Papers.arxiv_1904_10546.hilbertProjection_controlBox_apply`,
  `Papers.arxiv_1904_10546.hilbertProjection_stackedControlBox_apply`:
  Euclidean box constraints `{u | uMin ≤ u ≤ uMax}` and exact coordinatewise clamping projection
  via `Set.projIcc`.
* `Papers.arxiv_1904_10546.ineqPenalty`, `Papers.arxiv_1904_10546.ineqPenalty_nonneg`,
  `Papers.arxiv_1904_10546.ineqPenalty_eq_zero_iff`, `Papers.arxiv_1904_10546.ineqPenaltyGrad`,
  `Papers.arxiv_1904_10546.hasFDerivAt_ineqPenalty`,
  `Papers.arxiv_1904_10546.hasGradientAt_ineqPenalty`,
  `Papers.arxiv_1904_10546.softObstaclePenalty`,
  `Papers.arxiv_1904_10546.softObstaclePenalty_eq_zero_iff`,
  `Papers.arxiv_1904_10546.relaxedStageCost`, `Papers.arxiv_1904_10546.relaxedTermCost`,
  `Papers.arxiv_1904_10546.totalRelaxedCost_eq_unrelaxed_iff`:
  quadratic inequality penalty `β ∑_i [g_i(w)]_+^2`, its Fréchet derivative and gradient,
  soft obstacle penalty `∑_j η_j ∏_i [h_{j,i}(z)]_+^2`, relaxed stage/terminal costs, and exact
  zero-penalty characterization of constraint satisfaction.
* `Papers.arxiv_1904_10546.shootingRollout`, `Papers.arxiv_1904_10546.singleShootingCost`,
  `Papers.arxiv_1904_10546.trajectoryCost`, `Papers.arxiv_1904_10546.IsFeasibleTrajectory`,
  `Papers.arxiv_1904_10546.eq_shootingRollout_of_isFeasibleTrajectory`,
  `Papers.arxiv_1904_10546.isMinOn_singleShootingCost_iff`:
  recursive single-shooting state rollout `F_k(u)`, reduced cost `ℓ(u)`, and exact equivalence
  between the dynamic-constrained NMPC problem and the control-only single-shooting problem.
* `Papers.arxiv_1904_10546.shootingRolloutDeriv`,
  `Papers.arxiv_1904_10546.hasFDerivAt_shootingRollout`,
  `Papers.arxiv_1904_10546.adjointState`, `Papers.arxiv_1904_10546.adjointControlGrad`,
  `Papers.arxiv_1904_10546.hasFDerivAt_singleShootingCost`,
  `Papers.arxiv_1904_10546.hasGradientAt_singleShootingCost`,
  `Papers.arxiv_1904_10546.ad_line11_missing_adjoint_counterexample`:
  forward-mode linearized rollout, backward adjoint recursion on real Hilbert spaces, exact
  reverse-mode AD gradient theorem, and a concrete counterexample to the missing adjoint multiplier
  in `ad.tex` line 11.
* `Papers.arxiv_1904_10546.hasLipschitzGrad_prodL2_add`,
  `Papers.arxiv_1904_10546.quadraticTermCost`,
  `Papers.arxiv_1904_10546.hasLipschitzGrad_quadraticTermCost`,
  `Papers.arxiv_1904_10546.quadraticStageCost`,
  `Papers.arxiv_1904_10546.hasLipschitzGrad_quadraticStageCost`,
  `Papers.arxiv_1904_10546.projGradStep_stackedControlSet_apply`,
  `Papers.arxiv_1904_10546.isGammaCritical_stackedControlSet_iff`,
  `Papers.arxiv_1904_10546.isGammaCritical_of_mem_clusterSet_singleShooting`,
  `Papers.arxiv_1904_10546.exists_isGammaCritical_mem_clusterSet_singleShooting_of_isCompact`:
  `C^{1,1}` smoothness of quadratic stage and terminal costs, separable projected-gradient updates
  on `stackedControlSet`, and global FBS cluster-point convergence to `γ`-critical points.

## Source correspondence

From `obstacle-avoidance.tex` (Sections 2.1, 2.2, 2.4, 2.5) and `ad.tex`
(Algorithm 1, `arXiv:1904.10546v1`):

* Equations (5) and (14): `Papers.arxiv_1904_10546.stackedControlSet`,
  `Papers.arxiv_1904_10546.nonempty_stackedControlSet`,
  `Papers.arxiv_1904_10546.isClosed_stackedControlSet`,
  `Papers.arxiv_1904_10546.convex_stackedControlSet`,
  `Papers.arxiv_1904_10546.isCompact_stackedControlSet`,
  `Papers.arxiv_1904_10546.hilbertProjection_stackedControlSet_apply`,
  `Papers.arxiv_1904_10546.controlBox`,
  `Papers.arxiv_1904_10546.nonempty_controlBox_iff`,
  `Papers.arxiv_1904_10546.isClosed_controlBox`,
  `Papers.arxiv_1904_10546.convex_controlBox`, `Papers.arxiv_1904_10546.isCompact_controlBox`,
  `Papers.arxiv_1904_10546.hilbertProjection_controlBox_apply`,
  `Papers.arxiv_1904_10546.hilbertProjection_stackedControlBox_apply`.
* Section 2.2 (lines 65–68):
  `Papers.arxiv_1904_10546.quadraticTermCost`,
  `Papers.arxiv_1904_10546.hasLipschitzGrad_quadraticTermCost`,
  `Papers.arxiv_1904_10546.quadraticStageCost`,
  `Papers.arxiv_1904_10546.hasLipschitzGrad_quadraticStageCost`.
* Section 2.4 (Equations (12), (13a)–(13d)):
  `Papers.arxiv_1904_10546.ineqPenalty`, `Papers.arxiv_1904_10546.ineqPenalty_nonneg`,
  `Papers.arxiv_1904_10546.ineqPenalty_eq_zero_iff`, `Papers.arxiv_1904_10546.ineqPenaltyGrad`,
  `Papers.arxiv_1904_10546.hasFDerivAt_ineqPenalty`,
  `Papers.arxiv_1904_10546.hasGradientAt_ineqPenalty`,
  `Papers.arxiv_1904_10546.softObstaclePenalty`,
  `Papers.arxiv_1904_10546.softObstaclePenalty_nonneg`,
  `Papers.arxiv_1904_10546.softObstaclePenalty_eq_zero_iff`,
  `Papers.arxiv_1904_10546.relaxedStageCost`,
  `Papers.arxiv_1904_10546.relaxedStageCost_eq_iff`, `Papers.arxiv_1904_10546.relaxedTermCost`,
  `Papers.arxiv_1904_10546.relaxedTermCost_eq_iff`,
  `Papers.arxiv_1904_10546.totalRelaxedCost_eq_unrelaxed_iff`.
* Section 2.5 (Equations (14), (15a)–(15b), (16)):
  `Papers.arxiv_1904_10546.shootingRollout`, `Papers.arxiv_1904_10546.singleShootingCost`,
  `Papers.arxiv_1904_10546.trajectoryCost`, `Papers.arxiv_1904_10546.IsFeasibleTrajectory`,
  `Papers.arxiv_1904_10546.eq_shootingRollout_of_isFeasibleTrajectory`,
  `Papers.arxiv_1904_10546.isMinOn_singleShootingCost_iff`.
* Algorithm 1 (`ad.tex`): `Papers.arxiv_1904_10546.shootingRolloutDeriv`,
  `Papers.arxiv_1904_10546.hasFDerivAt_shootingRollout`, `Papers.arxiv_1904_10546.adjointState`,
  `Papers.arxiv_1904_10546.adjointControlGrad`,
  `Papers.arxiv_1904_10546.hasFDerivAt_singleShootingCost`,
  `Papers.arxiv_1904_10546.hasGradientAt_singleShootingCost`,
  `Papers.arxiv_1904_10546.ad_line11_missing_adjoint_counterexample`.
* Equations (17)–(18):
  `Papers.arxiv_1904_10546.projGradStep_stackedControlSet_apply`,
  `Papers.arxiv_1904_10546.isGammaCritical_stackedControlSet_iff`,
  `Papers.arxiv_1904_10546.isGammaCritical_of_mem_clusterSet_singleShooting`,
  `Papers.arxiv_1904_10546.exists_isGammaCritical_mem_clusterSet_singleShooting_of_isCompact`.

## Formalization notes

* `ad.tex`, line 11 (Algorithm 1): writes
  `∇_{u_k} ℓ_k(u) ← ∇_{u_k} f_k(x_k, u_k) + ∇_{u_k} \tilde{ℓ}_k(x_k, u_k)`, omitting the adjoint
  factor `p_{k+1}` on the first term and indexing the left-hand side as `ℓ_k(u)` rather than
  `ℓ(u)`. In dimensions `n_x > 1`, the Jacobian transpose `∇_{u_k} f_k(x_k, u_k)` and the stage
  gradient `∇_{u_k} \tilde{ℓ}_k(x_k, u_k)` have incompatible shapes without `p_{k+1}`; even in
  dimension `n_x = n_u = 1`, omitting `p_{k+1}` yields the wrong scalar gradient. The repaired
  formula `(D_{u_k} f_k(x_k, u_k))† p_{k+1} + ∇_{u_k} \tilde{ℓ}_k(x_k, u_k)` is proved in
  `Papers.arxiv_1904_10546.hasGradientAt_singleShootingCost`, and the failure of the unmultiplied
  update is witnessed in `Papers.arxiv_1904_10546.ad_line11_missing_adjoint_counterexample`.
* `obstacle-avoidance.tex`, line 61 (Equation (6f)):
  indexes stage domain constraints `g_k(x_k, u_k) ≤ 0` over `k ∈ ℕ_{[0,N]}` even though controls
  `u_k` are indexed over `k ∈ ℕ_{[0,N-1]}` and the terminal domain constraint `g_N(x_N) ≤ 0` is
  listed separately in Equation (6g).
* `obstacle-avoidance.tex`, line 167: defines the relaxed terminal
  cost `\tilde{ℓ}_N(x) = ℓ_N(x) + \tilde{g}_N(x)` without a terminal obstacle term
  `\tilde{h}_N(z_N)`, whereas Equation (6e) indexes obstacle constraints through `k = N`.
  `Papers.arxiv_1904_10546.relaxedTermCost` matches line 167 verbatim; a terminal obstacle term
  can be included in `ℓ_N` when desired.
* `obstacle-avoidance.tex`, lines 192 and 197: minor typographical
  slips `n = N u_u` (for `n = N n_u`) and `F_k` introduced for `k ∈ ℕ_{[0,N-1]}` while Eq. (16)
  evaluates `F_N(u)`; here `shootingRollout` is indexed on `Fin (N + 1)`.
-/

@[expose] public section

open Filter Set
open scoped Matrix RealInnerProductSpace Topology

open Optimization PaperLib.Optimization

namespace Papers.arxiv_1904_10546

/-! ### Stacked Control Space and Separable Box Projections -/

section StackedControlBasic

variable {N : ℕ} {H_u : Type*}

/-- Cartesian product control constraint set `U₀ × ⋯ × U_{N-1}` embedded in the `L²` stacked
control space `WithLp 2 (Fin N → H_u)`. -/
def stackedControlSet (U : Fin N → Set H_u) : Set (WithLp 2 (Fin N → H_u)) :=
  {u | ∀ k : Fin N, u.ofLp k ∈ U k}

/-- Definitional unfolding of `Papers.arxiv_1904_10546.stackedControlSet`. -/
theorem stackedControlSet_def (U : Fin N → Set H_u) :
    stackedControlSet U = {u | ∀ k : Fin N, u.ofLp k ∈ U k} :=
  rfl

/-- Membership characterization for `Papers.arxiv_1904_10546.stackedControlSet`. -/
@[simp, grind =]
theorem mem_stackedControlSet_iff {U : Fin N → Set H_u} {u : WithLp 2 (Fin N → H_u)} :
    u ∈ stackedControlSet U ↔ ∀ k : Fin N, u.ofLp k ∈ U k :=
  Iff.rfl

/-- `stackedControlSet U` is nonempty if and only if each stage constraint set `U k` is nonempty. -/
theorem nonempty_stackedControlSet_iff {U : Fin N → Set H_u} :
    (stackedControlSet U).Nonempty ↔ ∀ k : Fin N, (U k).Nonempty := by
  constructor
  · rintro ⟨u, hu⟩ k
    exact ⟨u.ofLp k, hu k⟩
  · intro h
    exact ⟨WithLp.toLp 2 fun k ↦ (h k).some, fun k ↦ (h k).some_mem⟩

/-- If every stage constraint set `U k` is nonempty, then `stackedControlSet U` is nonempty. -/
theorem nonempty_stackedControlSet {U : Fin N → Set H_u} (hne : ∀ k : Fin N, (U k).Nonempty) :
    (stackedControlSet U).Nonempty :=
  nonempty_stackedControlSet_iff.2 hne

end StackedControlBasic

section StackedControlTopology

variable {N : ℕ} {H_u : Type*} [TopologicalSpace H_u]

private lemma stackedControlSet_eq_preimage_pi (U : Fin N → Set H_u) :
    stackedControlSet U =
      (PiLp.homeomorph 2 (fun _ : Fin N ↦ H_u)) ⁻¹' (Set.univ.pi U) := by
  ext u
  change (∀ k : Fin N, u.ofLp k ∈ U k) ↔ ∀ k ∈ Set.univ, u.ofLp k ∈ U k
  simp

/-- If every stage constraint set `U k` is closed, then `stackedControlSet U` is closed. -/
theorem isClosed_stackedControlSet {U : Fin N → Set H_u} (hclosed : ∀ k : Fin N, IsClosed (U k)) :
    IsClosed (stackedControlSet U) := by
  rw [stackedControlSet_eq_preimage_pi]
  exact (isClosed_set_pi fun k _ ↦ hclosed k).preimage
    (PiLp.homeomorph 2 (fun _ : Fin N ↦ H_u)).continuous

/-- If every stage constraint set `U k` is compact, then `stackedControlSet U` is compact. -/
theorem isCompact_stackedControlSet {U : Fin N → Set H_u} (hcomp : ∀ k : Fin N, IsCompact (U k)) :
    IsCompact (stackedControlSet U) := by
  rw [stackedControlSet_eq_preimage_pi]
  exact ((PiLp.homeomorph 2 (fun _ : Fin N ↦ H_u)).isCompact_preimage).2 (isCompact_univ_pi hcomp)

end StackedControlTopology

section StackedControlUniform

variable {N : ℕ} {H_u : Type*} [UniformSpace H_u]

/-- If every stage constraint set `U k` is complete, then `stackedControlSet U` is complete. -/
theorem isComplete_stackedControlSet {U : Fin N → Set H_u}
    (hcomp : ∀ k : Fin N, IsComplete (U k)) : IsComplete (stackedControlSet U) := by
  intro f hf hle
  have hcoord : ∀ k : Fin N, ∃ x ∈ U k, f.map (fun u : WithLp 2 (Fin N → H_u) ↦ u.ofLp k) ≤ 𝓝 x :=
    fun k ↦ by
      have huc : UniformContinuous (fun u : WithLp 2 (Fin N → H_u) ↦ u.ofLp k) :=
        (Pi.uniformContinuous_proj (fun _ : Fin N ↦ H_u) k).comp
          (PiLp.uniformEquiv 2 (fun _ : Fin N ↦ H_u)).uniformContinuous
      have hmap_le : f.map (fun u : WithLp 2 (Fin N → H_u) ↦ u.ofLp k) ≤ 𝓟 (U k) := by
        rw [Filter.le_principal_iff]
        exact Filter.mem_map.2 (Filter.mem_of_superset (Filter.le_principal_iff.1 hle)
          fun u (hu : u ∈ stackedControlSet U) ↦ hu k)
      exact hcomp k _ (hf.map huc) hmap_le
  choose x hxU hx_lim using hcoord
  refine ⟨WithLp.toLp 2 x, hxU, ?_⟩
  have hpi : Tendsto (fun u : WithLp 2 (Fin N → H_u) ↦ u.ofLp) f (𝓝 x) :=
    tendsto_pi_nhds.2 hx_lim
  exact ((PiLp.continuous_toLp 2 (fun _ : Fin N ↦ H_u)).continuousAt.tendsto).comp hpi

end StackedControlUniform

section StackedControlConvex

variable {N : ℕ} {H_u : Type*} [AddCommGroup H_u] [Module ℝ H_u]

/-- If every stage constraint set `U k` is convex, then `stackedControlSet U` is convex. -/
theorem convex_stackedControlSet {U : Fin N → Set H_u} (hconv : ∀ k : Fin N, Convex ℝ (U k)) :
    Convex ℝ (stackedControlSet U) := fun _ hu _ hv _ _ ha hb hab k ↦
  hconv k (hu k) (hv k) ha hb hab

end StackedControlConvex

section StackedControlProjection

variable {N : ℕ} {H_u : Type*} [NormedAddCommGroup H_u] [InnerProductSpace ℝ H_u]

/-- **Separable product projection identity**: the Hilbert metric projection onto
`stackedControlSet U` acts independently on each horizon stage `k : Fin N`. -/
theorem hilbertProjection_stackedControlSet_eq {U : Fin N → Set H_u}
    (hne : ∀ k : Fin N, (U k).Nonempty) (hcomp : ∀ k : Fin N, IsComplete (U k))
    (hconv : ∀ k : Fin N, Convex ℝ (U k)) (v : WithLp 2 (Fin N → H_u)) :
    GameTheory.hilbertProjection (stackedControlSet U) (nonempty_stackedControlSet hne)
        (isComplete_stackedControlSet hcomp) (convex_stackedControlSet hconv) v =
      WithLp.toLp 2 fun k : Fin N ↦
        GameTheory.hilbertProjection (U k) (hne k) (hcomp k) (hconv k) (v.ofLp k) := by
  symm
  rw [GameTheory.eq_hilbertProjection_iff]
  refine ⟨fun k ↦ GameTheory.hilbertProjection_mem (U k) (hne k) (hcomp k) (hconv k) (v.ofLp k),
    fun y hy ↦ ?_⟩
  rw [PiLp.inner_apply]
  refine Finset.sum_nonpos fun k _ ↦ ?_
  simpa using GameTheory.inner_hilbertProjection_le_zero (hne k) (hcomp k) (hconv k)
    (v.ofLp k) (hy k)

/-- Coordinatewise evaluation of the Hilbert metric projection onto `stackedControlSet U`. -/
@[simp, grind =]
theorem hilbertProjection_stackedControlSet_apply {U : Fin N → Set H_u}
    (hne : ∀ k : Fin N, (U k).Nonempty) (hcomp : ∀ k : Fin N, IsComplete (U k))
    (hconv : ∀ k : Fin N, Convex ℝ (U k)) (v : WithLp 2 (Fin N → H_u)) (k : Fin N) :
    (GameTheory.hilbertProjection (stackedControlSet U) (nonempty_stackedControlSet hne)
        (isComplete_stackedControlSet hcomp) (convex_stackedControlSet hconv) v).ofLp k =
      GameTheory.hilbertProjection (U k) (hne k) (hcomp k) (hconv k) (v.ofLp k) := by
  rw [hilbertProjection_stackedControlSet_eq]

end StackedControlProjection

section ControlBox

variable {n_u : ℕ}

/-- Coordinatewise Euclidean box constraint `{u | ∀ i, uMin i ≤ u i ∧ u i ≤ uMax i}` in
`EuclideanSpace ℝ (Fin n_u)`. -/
def controlBox (uMin uMax : EuclideanSpace ℝ (Fin n_u)) : Set (EuclideanSpace ℝ (Fin n_u)) :=
  {u | ∀ i : Fin n_u, uMin.ofLp i ≤ u.ofLp i ∧ u.ofLp i ≤ uMax.ofLp i}

/-- Definitional unfolding of `Papers.arxiv_1904_10546.controlBox`. -/
theorem controlBox_def (uMin uMax : EuclideanSpace ℝ (Fin n_u)) :
    controlBox uMin uMax =
      {u | ∀ i : Fin n_u, uMin.ofLp i ≤ u.ofLp i ∧ u.ofLp i ≤ uMax.ofLp i} :=
  rfl

/-- Membership characterization for `Papers.arxiv_1904_10546.controlBox`. -/
@[simp, grind =]
theorem mem_controlBox_iff {uMin uMax u : EuclideanSpace ℝ (Fin n_u)} :
    u ∈ controlBox uMin uMax ↔ ∀ i : Fin n_u, uMin.ofLp i ≤ u.ofLp i ∧ u.ofLp i ≤ uMax.ofLp i :=
  Iff.rfl

private lemma controlBox_eq_stackedControlSet (uMin uMax : EuclideanSpace ℝ (Fin n_u)) :
    controlBox uMin uMax =
      stackedControlSet (fun i : Fin n_u ↦ Set.Icc (uMin.ofLp i) (uMax.ofLp i)) :=
  rfl

/-- `controlBox uMin uMax` is nonempty if and only if `uMin i ≤ uMax i` for every coordinate. -/
theorem nonempty_controlBox_iff {uMin uMax : EuclideanSpace ℝ (Fin n_u)} :
    (controlBox uMin uMax).Nonempty ↔ ∀ i : Fin n_u, uMin.ofLp i ≤ uMax.ofLp i := by
  rw [controlBox_eq_stackedControlSet, nonempty_stackedControlSet_iff]
  simp only [Set.nonempty_Icc]

/-- Every Euclidean control box `controlBox uMin uMax` is closed. -/
theorem isClosed_controlBox (uMin uMax : EuclideanSpace ℝ (Fin n_u)) :
    IsClosed (controlBox uMin uMax) :=
  isClosed_stackedControlSet fun _ ↦ isClosed_Icc

/-- Every Euclidean control box `controlBox uMin uMax` is convex. -/
theorem convex_controlBox (uMin uMax : EuclideanSpace ℝ (Fin n_u)) :
    Convex ℝ (controlBox uMin uMax) :=
  convex_stackedControlSet fun _ ↦ convex_Icc _ _

/-- Every Euclidean control box `controlBox uMin uMax` is compact. -/
theorem isCompact_controlBox (uMin uMax : EuclideanSpace ℝ (Fin n_u)) :
    IsCompact (controlBox uMin uMax) :=
  isCompact_stackedControlSet fun _ ↦ isCompact_Icc

/-- Exact coordinatewise clamping formula for the Hilbert metric projection onto a nonempty
Euclidean control box `controlBox uMin uMax`. -/
theorem hilbertProjection_controlBox_apply {uMin uMax : EuclideanSpace ℝ (Fin n_u)}
    (h : ∀ i : Fin n_u, uMin.ofLp i ≤ uMax.ofLp i) (v : EuclideanSpace ℝ (Fin n_u)) (i : Fin n_u) :
    (GameTheory.hilbertProjection (controlBox uMin uMax) (nonempty_controlBox_iff.2 h)
        (isClosed_controlBox uMin uMax).isComplete (convex_controlBox uMin uMax) v).ofLp i =
      (Set.projIcc (uMin.ofLp i) (uMax.ofLp i) (h i) (v.ofLp i) : ℝ) := by
  let p : EuclideanSpace ℝ (Fin n_u) :=
    WithLp.toLp 2 fun j : Fin n_u ↦ (Set.projIcc (uMin.ofLp j) (uMax.ofLp j) (h j) (v.ofLp j) : ℝ)
  have hp : p = GameTheory.hilbertProjection (controlBox uMin uMax) (nonempty_controlBox_iff.2 h)
      (isClosed_controlBox uMin uMax).isComplete (convex_controlBox uMin uMax) v := by
    rw [GameTheory.eq_hilbertProjection_iff]
    refine ⟨fun j ↦ (Set.projIcc (uMin.ofLp j) (uMax.ofLp j) (h j) (v.ofLp j)).2, fun y hy ↦ ?_⟩
    rw [PiLp.inner_apply]
    refine Finset.sum_nonpos fun j _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply, p]
    have hcoeff : (y.ofLp j - (Set.projIcc (uMin.ofLp j) (uMax.ofLp j) (h j) (v.ofLp j) : ℝ)) *
        (v.ofLp j - (Set.projIcc (uMin.ofLp j) (uMax.ofLp j) (h j) (v.ofLp j) : ℝ)) ≤ 0 := by
      rcases le_total (v.ofLp j) (uMin.ofLp j) with hle | hge
      · rw [Set.projIcc_of_le_left (h j) hle]
        exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 (hy j).1) (sub_nonpos.2 hle)
      · rcases le_total (uMax.ofLp j) (v.ofLp j) with hle' | hge'
        · rw [Set.projIcc_of_right_le (h j) hle']
          exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (hy j).2) (sub_nonneg.2 hle')
        · rw [Set.projIcc_of_mem (h j) ⟨hge, hge'⟩, sub_self, mul_zero]
    exact hcoeff
  rw [← hp]

/-- Coordinatewise clamping formula for the Hilbert metric projection onto stacked Euclidean box
constraints `stackedControlSet (fun k ↦ controlBox (uMin k) (uMax k))`. -/
theorem hilbertProjection_stackedControlBox_apply {N : ℕ}
    {uMin uMax : Fin N → EuclideanSpace ℝ (Fin n_u)}
    (h : ∀ (k : Fin N) (i : Fin n_u), (uMin k).ofLp i ≤ (uMax k).ofLp i)
    (v : WithLp 2 (Fin N → EuclideanSpace ℝ (Fin n_u))) (k : Fin N) (i : Fin n_u) :
    ((GameTheory.hilbertProjection
          (stackedControlSet fun j ↦ controlBox (uMin j) (uMax j))
          (nonempty_stackedControlSet fun j ↦ nonempty_controlBox_iff.2 (h j))
          (isClosed_stackedControlSet fun j ↦ isClosed_controlBox (uMin j) (uMax j)).isComplete
          (convex_stackedControlSet fun j ↦ convex_controlBox (uMin j) (uMax j))
          v).ofLp k).ofLp i =
      (Set.projIcc ((uMin k).ofLp i) ((uMax k).ofLp i) (h k i) ((v.ofLp k).ofLp i) : ℝ) := by
  have hsep := hilbertProjection_stackedControlSet_apply
    (U := fun j ↦ controlBox (uMin j) (uMax j))
    (fun j ↦ nonempty_controlBox_iff.2 (h j))
    (fun j ↦ (isClosed_controlBox (uMin j) (uMax j)).isComplete)
    (fun j ↦ convex_controlBox (uMin j) (uMax j)) v k
  rw [hsep]
  exact hilbertProjection_controlBox_apply (h k) (v.ofLp k) i

end ControlBox

/-! ### Soft-Constrained Inequality Penalties and Relaxed NMPC Costs -/

section SoftConstraints

private lemma hasDerivAt_max_zero_sq (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (max s 0) ^ 2) (2 * max t 0) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hev : (fun s : ℝ ↦ (max s 0) ^ 2) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds ht] with s hs
      simp [(Set.mem_Iio.1 hs).le]
    have h0 : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) 0 t := hasDerivAt_const t (0 : ℝ)
    simpa [ht.le] using h0.congr_of_eventuallyEq hev
  · rw [hasDerivAt_iff_isLittleO_nhds_zero]
    simp only [zero_add, max_self, sq, mul_zero, sub_zero, smul_zero]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hc] with h hh
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hh
    have hmax_le : max h 0 ≤ |h| := max_le (le_abs_self h) (abs_nonneg h)
    have hmax_nonneg : 0 ≤ max h 0 := le_max_right h 0
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hmax_nonneg hmax_nonneg)]
    calc max h 0 * max h 0 ≤ |h| * |h| :=
          mul_le_mul hmax_le hmax_le hmax_nonneg (abs_nonneg h)
      _ ≤ c * |h| := mul_le_mul_of_nonneg_right hh.le (abs_nonneg h)
  · have hev : (fun s : ℝ ↦ (max s 0) ^ 2) =ᶠ[𝓝 t] fun s ↦ s ^ 2 := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      simp [(Set.mem_Ioi.1 hs).le]
    have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
      simpa using hasDerivAt_pow 2 t
    simpa [ht.le] using hsq.congr_of_eventuallyEq hev

/-- Quadratic inequality penalty `β * ∑ i, (max (g w i) 0) ^ 2` relaxing `g w ≤ 0`. -/
def ineqPenalty {E : Type*} {m : ℕ} (β : ℝ) (g : E → Fin m → ℝ) (w : E) : ℝ :=
  β * ∑ i : Fin m, (max (g w i) 0) ^ 2

/-- Definitional unfolding of `Papers.arxiv_1904_10546.ineqPenalty`. -/
theorem ineqPenalty_def {E : Type*} {m : ℕ} (β : ℝ) (g : E → Fin m → ℝ) (w : E) :
    ineqPenalty β g w = β * ∑ i : Fin m, (max (g w i) 0) ^ 2 :=
  rfl

/-- For `0 ≤ β`, the quadratic inequality penalty `ineqPenalty β g w` is nonnegative. -/
theorem ineqPenalty_nonneg {E : Type*} {m : ℕ} {β : ℝ} (hβ : 0 ≤ β) (g : E → Fin m → ℝ) (w : E) :
    0 ≤ ineqPenalty β g w :=
  mul_nonneg hβ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- For `0 < β`, `ineqPenalty β g w = 0` if and only if every inequality `g w i ≤ 0` holds. -/
theorem ineqPenalty_eq_zero_iff {E : Type*} {m : ℕ} {β : ℝ} (hβ : 0 < β) (g : E → Fin m → ℝ)
    (w : E) : ineqPenalty β g w = 0 ↔ ∀ i : Fin m, g w i ≤ 0 := by
  rw [ineqPenalty_def, mul_eq_zero, or_iff_right hβ.ne',
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  simp only [Finset.mem_univ, true_implies, sq_eq_zero_iff, max_eq_right_iff]

/-- Exact Fréchet derivative of `ineqPenalty β g` on a real normed space. -/
theorem hasFDerivAt_ineqPenalty {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    (β : ℝ) {g : E → Fin m → ℝ} {L : Fin m → E →L[ℝ] ℝ} {w : E}
    (hg : ∀ i : Fin m, HasFDerivAt (fun x ↦ g x i) (L i) w) :
    HasFDerivAt (ineqPenalty β g) (∑ i : Fin m, (2 * β * max (g w i) 0) • L i) w := by
  have hterm : ∀ i : Fin m,
      HasFDerivAt (fun x ↦ (max (g x i) 0) ^ 2) ((2 * max (g w i) 0) • L i) w := fun i ↦ by
    simpa [Function.comp_def] using (hasDerivAt_max_zero_sq (g w i)).comp_hasFDerivAt w (hg i)
  have hsum : HasFDerivAt (fun x ↦ ∑ i : Fin m, (max (g x i) 0) ^ 2)
      (∑ i : Fin m, (2 * max (g w i) 0) • L i) w :=
    HasFDerivAt.fun_sum fun i _ ↦ hterm i
  have hmul : HasFDerivAt (ineqPenalty β g)
      (β • ∑ i : Fin m, (2 * max (g w i) 0) • L i) w :=
    hsum.const_smul β
  refine hmul.congr_fderiv ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_smul]
  ring_nf

/-- Explicit gradient formula for `ineqPenalty β g` on a real inner product space:
`∑ i, (2 * β * max (g w i) 0) • dg i w`. -/
def ineqPenaltyGrad {E : Type*} [AddCommMonoid E] [Module ℝ E] {m : ℕ}
    (β : ℝ) (g : E → Fin m → ℝ) (dg : Fin m → E → E) (w : E) : E :=
  ∑ i : Fin m, (2 * β * max (g w i) 0) • dg i w

/-- Definitional unfolding of `Papers.arxiv_1904_10546.ineqPenaltyGrad`. -/
theorem ineqPenaltyGrad_def {E : Type*} [AddCommMonoid E] [Module ℝ E] {m : ℕ}
    (β : ℝ) (g : E → Fin m → ℝ) (dg : Fin m → E → E) (w : E) :
    ineqPenaltyGrad β g dg w = ∑ i : Fin m, (2 * β * max (g w i) 0) • dg i w :=
  rfl

/-- Exact gradient of `ineqPenalty β g` on a real Hilbert space. -/
theorem hasGradientAt_ineqPenalty {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {m : ℕ} (β : ℝ) {g : E → Fin m → ℝ} {dg : Fin m → E → E} {w : E}
    (hg : ∀ i : Fin m, HasGradientAt (fun x ↦ g x i) (dg i w) w) :
    HasGradientAt (ineqPenalty β g) (ineqPenaltyGrad β g dg w) w := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hfd := hasFDerivAt_ineqPenalty β (L := fun i ↦ innerSL ℝ (dg i w)) fun i ↦ by
    have hi := (hg i).hasFDerivAt
    exact hi.congr_fderiv (ContinuousLinearMap.ext fun _ ↦ rfl)
  refine hfd.congr_fderiv ?_
  ext v
  simp [ineqPenaltyGrad_def]

/-- Soft obstacle avoidance penalty `∑ j, η j * ∏ i, (max (h j i z) 0) ^ 2` for a finite family
of open obstacles `{z | ∀ i, h j i z > 0}`. -/
def softObstaclePenalty {E : Type*} {q : ℕ} {m : Fin q → ℕ} (η : Fin q → ℝ)
    (h : ∀ j : Fin q, Fin (m j) → E → ℝ) (z : E) : ℝ :=
  ∑ j : Fin q, η j * ∏ i : Fin (m j), (max (h j i z) 0) ^ 2

/-- Definitional unfolding of `Papers.arxiv_1904_10546.softObstaclePenalty`. -/
theorem softObstaclePenalty_def {E : Type*} {q : ℕ} {m : Fin q → ℕ} (η : Fin q → ℝ)
    (h : ∀ j : Fin q, Fin (m j) → E → ℝ) (z : E) :
    softObstaclePenalty η h z = ∑ j : Fin q, η j * ∏ i : Fin (m j), (max (h j i z) 0) ^ 2 :=
  rfl

/-- For nonnegative weights `η j ≥ 0`, `softObstaclePenalty η h z` is nonnegative. -/
theorem softObstaclePenalty_nonneg {E : Type*} {q : ℕ} {m : Fin q → ℕ} {η : Fin q → ℝ}
    (hη : ∀ j : Fin q, 0 ≤ η j) (h : ∀ j : Fin q, Fin (m j) → E → ℝ) (z : E) :
    0 ≤ softObstaclePenalty η h z :=
  Finset.sum_nonneg fun j _ ↦ mul_nonneg (hη j) (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _)

/-- For strictly positive weights `η j > 0`, `softObstaclePenalty η h z = 0` if and only if `z`
avoids every obstacle `O_j = {w | ∀ i, h j i w > 0}` (i.e., for each `j`, some `h j i z ≤ 0`). -/
theorem softObstaclePenalty_eq_zero_iff {E : Type*} {q : ℕ} {m : Fin q → ℕ} {η : Fin q → ℝ}
    (hη : ∀ j : Fin q, 0 < η j) (h : ∀ j : Fin q, Fin (m j) → E → ℝ) (z : E) :
    softObstaclePenalty η h z = 0 ↔ ∀ j : Fin q, ∃ i : Fin (m j), h j i z ≤ 0 := by
  rw [softObstaclePenalty_def,
    Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦
      mul_nonneg (hη j).le (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _))]
  refine forall_congr' fun j ↦ ?_
  simp only [Finset.mem_univ, true_implies, mul_eq_zero, (hη j).ne', false_or,
    Finset.prod_eq_zero_iff, sq_eq_zero_iff, max_eq_right_iff, true_and]

/-- Relaxed stage cost `ℓ(x, u) + g̃(x, u) + h̃(pos x)` incorporating quadratic domain-inequality
and soft obstacle-avoidance penalties. -/
def relaxedStageCost {H_x H_u H_d : Type*} {n_c q : ℕ} {m : Fin q → ℕ}
    (ℓ : H_x → H_u → ℝ) (pos : H_x → H_d) (β : ℝ) (g : H_x × H_u → Fin n_c → ℝ)
    (η : Fin q → ℝ) (h : ∀ j : Fin q, Fin (m j) → H_d → ℝ) (x : H_x) (u : H_u) : ℝ :=
  ℓ x u + ineqPenalty β g (x, u) + softObstaclePenalty η h (pos x)

/-- Definitional unfolding of `Papers.arxiv_1904_10546.relaxedStageCost`. -/
theorem relaxedStageCost_def {H_x H_u H_d : Type*} {n_c q : ℕ} {m : Fin q → ℕ}
    (ℓ : H_x → H_u → ℝ) (pos : H_x → H_d) (β : ℝ) (g : H_x × H_u → Fin n_c → ℝ)
    (η : Fin q → ℝ) (h : ∀ j : Fin q, Fin (m j) → H_d → ℝ) (x : H_x) (u : H_u) :
    relaxedStageCost ℓ pos β g η h x u =
      ℓ x u + ineqPenalty β g (x, u) + softObstaclePenalty η h (pos x) :=
  rfl

/-- For nonnegative penalty weights, `relaxedStageCost` dominates the nominal stage cost `ℓ`. -/
theorem relaxedStageCost_ge {H_x H_u H_d : Type*} {n_c q : ℕ} {m : Fin q → ℕ}
    (ℓ : H_x → H_u → ℝ) (pos : H_x → H_d) {β : ℝ} (hβ : 0 ≤ β) (g : H_x × H_u → Fin n_c → ℝ)
    {η : Fin q → ℝ} (hη : ∀ j : Fin q, 0 ≤ η j) (h : ∀ j : Fin q, Fin (m j) → H_d → ℝ)
    (x : H_x) (u : H_u) : ℓ x u ≤ relaxedStageCost ℓ pos β g η h x u := by
  have hg := ineqPenalty_nonneg hβ g (x, u)
  have hh := softObstaclePenalty_nonneg hη h (pos x)
  rw [relaxedStageCost_def]
  linarith

/-- For strictly positive penalty weights, `relaxedStageCost` equals the nominal stage cost `ℓ`
if and only if all stage domain inequalities and obstacle avoidance constraints hold. -/
theorem relaxedStageCost_eq_iff {H_x H_u H_d : Type*} {n_c q : ℕ} {m : Fin q → ℕ}
    (ℓ : H_x → H_u → ℝ) (pos : H_x → H_d) {β : ℝ} (hβ : 0 < β) (g : H_x × H_u → Fin n_c → ℝ)
    {η : Fin q → ℝ} (hη : ∀ j : Fin q, 0 < η j) (h : ∀ j : Fin q, Fin (m j) → H_d → ℝ)
    (x : H_x) (u : H_u) :
    relaxedStageCost ℓ pos β g η h x u = ℓ x u ↔
      (∀ i : Fin n_c, g (x, u) i ≤ 0) ∧ ∀ j : Fin q, ∃ i : Fin (m j), h j i (pos x) ≤ 0 := by
  rw [relaxedStageCost_def, add_assoc, add_eq_left,
    add_eq_zero_iff_of_nonneg (ineqPenalty_nonneg hβ.le g (x, u))
      (softObstaclePenalty_nonneg (fun j ↦ (hη j).le) h (pos x)),
    ineqPenalty_eq_zero_iff hβ, softObstaclePenalty_eq_zero_iff hη]

/-- Relaxed terminal cost `ℓN(x) + g̃N(x)` incorporating the quadratic terminal domain penalty. -/
def relaxedTermCost {H_x : Type*} {n_c : ℕ} (ℓN : H_x → ℝ) (βN : ℝ)
    (gN : H_x → Fin n_c → ℝ) (x : H_x) : ℝ :=
  ℓN x + ineqPenalty βN gN x

/-- Definitional unfolding of `Papers.arxiv_1904_10546.relaxedTermCost`. -/
theorem relaxedTermCost_def {H_x : Type*} {n_c : ℕ} (ℓN : H_x → ℝ) (βN : ℝ)
    (gN : H_x → Fin n_c → ℝ) (x : H_x) :
    relaxedTermCost ℓN βN gN x = ℓN x + ineqPenalty βN gN x :=
  rfl

/-- For `0 ≤ βN`, `relaxedTermCost` dominates the nominal terminal cost `ℓN`. -/
theorem relaxedTermCost_ge {H_x : Type*} {n_c : ℕ} (ℓN : H_x → ℝ) {βN : ℝ} (hβN : 0 ≤ βN)
    (gN : H_x → Fin n_c → ℝ) (x : H_x) : ℓN x ≤ relaxedTermCost ℓN βN gN x := by
  have hg := ineqPenalty_nonneg hβN gN x
  rw [relaxedTermCost_def]
  linarith

/-- For `0 < βN`, `relaxedTermCost` equals `ℓN` if and only if all terminal inequalities hold. -/
theorem relaxedTermCost_eq_iff {H_x : Type*} {n_c : ℕ} (ℓN : H_x → ℝ) {βN : ℝ} (hβN : 0 < βN)
    (gN : H_x → Fin n_c → ℝ) (x : H_x) :
    relaxedTermCost ℓN βN gN x = ℓN x ↔ ∀ i : Fin n_c, gN x i ≤ 0 := by
  rw [relaxedTermCost_def, add_eq_left, ineqPenalty_eq_zero_iff hβN]

/-- Horizon-wide exact zero-penalty theorem: when all stage, terminal, and obstacle penalty weights
are strictly positive, the total relaxed NMPC cost equals the unrelaxed cost if and only if all
stage domain constraints, terminal domain constraints, and stage obstacle avoidance constraints
are satisfied along `(x, u)`. -/
theorem totalRelaxedCost_eq_unrelaxed_iff {N : ℕ} {H_x H_u H_d : Type*} {n_c : Fin N → ℕ}
    {n_cN : ℕ} {q : Fin N → ℕ} {m : ∀ k : Fin N, Fin (q k) → ℕ}
    (ℓ : Fin N → H_x → H_u → ℝ) (ℓN : H_x → ℝ) (pos : H_x → H_d)
    {β : Fin N → ℝ} (hβ : ∀ k : Fin N, 0 < β k) (g : ∀ k : Fin N, H_x × H_u → Fin (n_c k) → ℝ)
    {βN : ℝ} (hβN : 0 < βN) (gN : H_x → Fin n_cN → ℝ)
    {η : ∀ k : Fin N, Fin (q k) → ℝ} (hη : ∀ (k : Fin N) (j : Fin (q k)), 0 < η k j)
    (h : ∀ (k : Fin N) (j : Fin (q k)), Fin (m k j) → H_d → ℝ)
    (x : Fin (N + 1) → H_x) (u : Fin N → H_u) :
    relaxedTermCost ℓN βN gN (x (Fin.last N)) +
        ∑ k : Fin N, relaxedStageCost (ℓ k) pos (β k) (g k) (η k) (h k) (x k.castSucc) (u k) =
      ℓN (x (Fin.last N)) + ∑ k : Fin N, ℓ k (x k.castSucc) (u k) ↔
      (∀ i : Fin n_cN, gN (x (Fin.last N)) i ≤ 0) ∧
        (∀ (k : Fin N) (i : Fin (n_c k)), g k (x k.castSucc, u k) i ≤ 0) ∧
        (∀ (k : Fin N) (j : Fin (q k)), ∃ i : Fin (m k j), h k j i (pos (x k.castSucc)) ≤ 0) := by
  have hsplit :
      relaxedTermCost ℓN βN gN (x (Fin.last N)) +
          ∑ k : Fin N, relaxedStageCost (ℓ k) pos (β k) (g k) (η k) (h k) (x k.castSucc) (u k) =
        (ℓN (x (Fin.last N)) + ∑ k : Fin N, ℓ k (x k.castSucc) (u k)) +
          (ineqPenalty βN gN (x (Fin.last N)) +
            ∑ k : Fin N,
              (ineqPenalty (β k) (g k) (x k.castSucc, u k) +
                softObstaclePenalty (η k) (h k) (pos (x k.castSucc)))) := by
    simp only [relaxedTermCost_def, relaxedStageCost_def, add_assoc, Finset.sum_add_distrib]
    ring
  rw [hsplit, add_eq_left]
  have hterm_nn : 0 ≤ ineqPenalty βN gN (x (Fin.last N)) := ineqPenalty_nonneg hβN.le gN _
  have hstage_nn : ∀ k : Fin N,
      0 ≤ ineqPenalty (β k) (g k) (x k.castSucc, u k) +
        softObstaclePenalty (η k) (h k) (pos (x k.castSucc)) := fun k ↦
    add_nonneg (ineqPenalty_nonneg (hβ k).le (g k) _)
      (softObstaclePenalty_nonneg (fun j ↦ (hη k j).le) (h k) _)
  rw [add_eq_zero_iff_of_nonneg hterm_nn (Finset.sum_nonneg fun k _ ↦ hstage_nn k),
    ineqPenalty_eq_zero_iff hβN,
    Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ hstage_nn k)]
  simp only [Finset.mem_univ, true_implies]
  constructor
  · rintro ⟨hN, hks⟩
    refine ⟨hN, fun k i ↦ ?_, fun k j ↦ ?_⟩
    · have hk := (add_eq_zero_iff_of_nonneg (ineqPenalty_nonneg (hβ k).le (g k) _)
        (softObstaclePenalty_nonneg (fun j ↦ (hη k j).le) (h k) _)).1 (hks k)
      exact (ineqPenalty_eq_zero_iff (hβ k) (g k) _).1 hk.1 i
    · have hk := (add_eq_zero_iff_of_nonneg (ineqPenalty_nonneg (hβ k).le (g k) _)
        (softObstaclePenalty_nonneg (fun j ↦ (hη k j).le) (h k) _)).1 (hks k)
      exact (softObstaclePenalty_eq_zero_iff (hη k) (h k) _).1 hk.2 j
  · rintro ⟨hN, hgs, hhs⟩
    refine ⟨hN, fun k ↦ ?_⟩
    rw [(ineqPenalty_eq_zero_iff (hβ k) (g k) _).2 (hgs k),
      (softObstaclePenalty_eq_zero_iff (hη k) (h k) _).2 (hhs k), add_zero]

end SoftConstraints

/-! ### Single-Shooting Rollout and Dynamic-Constrained NMPC Equivalence -/

section SingleShooting

variable {N : ℕ} {H_x H_u : Type*}

/-- Recursive single-shooting state rollout `F_k(u)` starting from `x₀` under discrete-time
dynamics `x_{k+1} = f_k(x_k, u_k)`. -/
def shootingRollout (f : Fin N → H_x → H_u → H_x) (x₀ : H_x) (u : WithLp 2 (Fin N → H_u)) :
    Fin (N + 1) → H_x :=
  Fin.induction x₀ (fun k xk ↦ f k xk (u.ofLp k))

/-- Definitional unfolding of `Papers.arxiv_1904_10546.shootingRollout`. -/
theorem shootingRollout_def (f : Fin N → H_x → H_u → H_x) (x₀ : H_x)
    (u : WithLp 2 (Fin N → H_u)) :
    shootingRollout f x₀ u = Fin.induction x₀ (fun k xk ↦ f k xk (u.ofLp k)) :=
  rfl

/-- Initial state of `Papers.arxiv_1904_10546.shootingRollout`: `F_0(u) = x₀`. -/
@[simp, grind =]
theorem shootingRollout_zero (f : Fin N → H_x → H_u → H_x) (x₀ : H_x)
    (u : WithLp 2 (Fin N → H_u)) : shootingRollout f x₀ u 0 = x₀ :=
  Fin.induction_zero (motive := fun _ ↦ H_x) x₀ (fun k xk ↦ f k xk (u.ofLp k))

/-- Forward recursion of `Papers.arxiv_1904_10546.shootingRollout`: `F_{k+1}(u) = f_k(F_k(u),
u_k)`. -/
@[simp, grind =]
theorem shootingRollout_succ (f : Fin N → H_x → H_u → H_x) (x₀ : H_x)
    (u : WithLp 2 (Fin N → H_u)) (k : Fin N) :
    shootingRollout f x₀ u k.succ = f k (shootingRollout f x₀ u k.castSucc) (u.ofLp k) :=
  Fin.induction_succ (motive := fun _ ↦ H_x) x₀ (fun j xj ↦ f j xj (u.ofLp j)) k

/-- Full trajectory-control objective `termCost (x N) + ∑ k, stageCost k (x k) (u k)`. -/
def trajectoryCost (stageCost : Fin N → H_x → H_u → ℝ) (termCost : H_x → ℝ)
    (x : Fin (N + 1) → H_x) (u : WithLp 2 (Fin N → H_u)) : ℝ :=
  termCost (x (Fin.last N)) + ∑ k : Fin N, stageCost k (x k.castSucc) (u.ofLp k)

/-- Definitional unfolding of `Papers.arxiv_1904_10546.trajectoryCost`. -/
theorem trajectoryCost_def (stageCost : Fin N → H_x → H_u → ℝ) (termCost : H_x → ℝ)
    (x : Fin (N + 1) → H_x) (u : WithLp 2 (Fin N → H_u)) :
    trajectoryCost stageCost termCost x u =
      termCost (x (Fin.last N)) + ∑ k : Fin N, stageCost k (x k.castSucc) (u.ofLp k) :=
  rfl

/-- Reduced single-shooting objective `ℓ(u)` obtained by substituting `x = shootingRollout f x₀ u`
into `trajectoryCost`. -/
def singleShootingCost (f : Fin N → H_x → H_u → H_x) (stageCost : Fin N → H_x → H_u → ℝ)
    (termCost : H_x → ℝ) (x₀ : H_x) (u : WithLp 2 (Fin N → H_u)) : ℝ :=
  termCost (shootingRollout f x₀ u (Fin.last N)) +
    ∑ k : Fin N, stageCost k (shootingRollout f x₀ u k.castSucc) (u.ofLp k)

/-- Definitional unfolding of `Papers.arxiv_1904_10546.singleShootingCost`. -/
theorem singleShootingCost_def (f : Fin N → H_x → H_u → H_x) (stageCost : Fin N → H_x → H_u → ℝ)
    (termCost : H_x → ℝ) (x₀ : H_x) (u : WithLp 2 (Fin N → H_u)) :
    singleShootingCost f stageCost termCost x₀ u =
      termCost (shootingRollout f x₀ u (Fin.last N)) +
        ∑ k : Fin N, stageCost k (shootingRollout f x₀ u k.castSucc) (u.ofLp k) :=
  rfl

/-- Evaluating `trajectoryCost` on the single-shooting rollout recovers `singleShootingCost`. -/
@[simp, grind =]
theorem trajectoryCost_shootingRollout (f : Fin N → H_x → H_u → H_x)
    (stageCost : Fin N → H_x → H_u → ℝ) (termCost : H_x → ℝ) (x₀ : H_x)
    (u : WithLp 2 (Fin N → H_u)) :
    trajectoryCost stageCost termCost (shootingRollout f x₀ u) u =
      singleShootingCost f stageCost termCost x₀ u :=
  rfl

/-- Feasibility predicate for the dynamic-constrained NMPC problem: initial condition `x 0 = x₀`,
discrete dynamics `x (k + 1) = f k (x k) (u k)`, and control constraints `u ∈ stackedControlSet U`.
-/
def IsFeasibleTrajectory (f : Fin N → H_x → H_u → H_x) (U : Fin N → Set H_u) (x₀ : H_x)
    (x : Fin (N + 1) → H_x) (u : WithLp 2 (Fin N → H_u)) : Prop :=
  x 0 = x₀ ∧ (∀ k : Fin N, x k.succ = f k (x k.castSucc) (u.ofLp k)) ∧ u ∈ stackedControlSet U

/-- Definitional unfolding of `Papers.arxiv_1904_10546.IsFeasibleTrajectory`. -/
theorem isFeasibleTrajectory_def (f : Fin N → H_x → H_u → H_x) (U : Fin N → Set H_u) (x₀ : H_x)
    (x : Fin (N + 1) → H_x) (u : WithLp 2 (Fin N → H_u)) :
    IsFeasibleTrajectory f U x₀ x u =
      (x 0 = x₀ ∧ (∀ k : Fin N, x k.succ = f k (x k.castSucc) (u.ofLp k)) ∧
        u ∈ stackedControlSet U) :=
  rfl

/-- Logical equivalence unfolding `Papers.arxiv_1904_10546.IsFeasibleTrajectory`. -/
@[simp, grind =]
theorem isFeasibleTrajectory_iff {f : Fin N → H_x → H_u → H_x} {U : Fin N → Set H_u} {x₀ : H_x}
    {x : Fin (N + 1) → H_x} {u : WithLp 2 (Fin N → H_u)} :
    IsFeasibleTrajectory f U x₀ x u ↔
      x 0 = x₀ ∧ (∀ k : Fin N, x k.succ = f k (x k.castSucc) (u.ofLp k)) ∧
        u ∈ stackedControlSet U :=
  Iff.rfl

/-- The single-shooting rollout pair `(shootingRollout f x₀ u, u)` is feasible if and only if
`u ∈ stackedControlSet U`. -/
@[grind =]
theorem isFeasibleTrajectory_shootingRollout_iff {f : Fin N → H_x → H_u → H_x}
    {U : Fin N → Set H_u} {x₀ : H_x} {u : WithLp 2 (Fin N → H_u)} :
    IsFeasibleTrajectory f U x₀ (shootingRollout f x₀ u) u ↔ u ∈ stackedControlSet U := by
  simp [isFeasibleTrajectory_iff]

/-- Every dynamically feasible state trajectory `(x, u)` coincides identically with the
single-shooting rollout `shootingRollout f x₀ u`. -/
theorem eq_shootingRollout_of_isFeasibleTrajectory {f : Fin N → H_x → H_u → H_x}
    {U : Fin N → Set H_u} {x₀ : H_x} {x : Fin (N + 1) → H_x} {u : WithLp 2 (Fin N → H_u)}
    (h : IsFeasibleTrajectory f U x₀ x u) : x = shootingRollout f x₀ u := by
  funext i
  refine Fin.induction ?_ ?_ i
  · rw [shootingRollout_zero, h.1]
  · intro k hk
    rw [shootingRollout_succ, h.2.1 k, hk]

/-- **Exact equivalence of dynamic-constrained NMPC and single shooting**: `uStar` is a global
minimizer of `singleShootingCost` over `stackedControlSet U` if and only if
`(shootingRollout f x₀ uStar, uStar)` is a global minimizer of `trajectoryCost` over all
dynamically feasible trajectory-control pairs. -/
theorem isMinOn_singleShootingCost_iff (f : Fin N → H_x → H_u → H_x) (U : Fin N → Set H_u)
    (stageCost : Fin N → H_x → H_u → ℝ) (termCost : H_x → ℝ) (x₀ : H_x)
    (uStar : WithLp 2 (Fin N → H_u)) :
    (uStar ∈ stackedControlSet U ∧
        IsMinOn (singleShootingCost f stageCost termCost x₀) (stackedControlSet U) uStar) ↔
      (IsFeasibleTrajectory f U x₀ (shootingRollout f x₀ uStar) uStar ∧
        IsMinOn (fun p : (Fin (N + 1) → H_x) × WithLp 2 (Fin N → H_u) ↦
            trajectoryCost stageCost termCost p.1 p.2)
          {p | IsFeasibleTrajectory f U x₀ p.1 p.2}
          (shootingRollout f x₀ uStar, uStar)) := by
  constructor
  · rintro ⟨huStar, hmin⟩
    refine ⟨isFeasibleTrajectory_shootingRollout_iff.2 huStar, ?_⟩
    rintro ⟨x, u⟩ hfeas
    have hx : x = shootingRollout f x₀ u := eq_shootingRollout_of_isFeasibleTrajectory hfeas
    simpa [hx] using hmin hfeas.2.2
  · rintro ⟨hfeasStar, hmin⟩
    refine ⟨isFeasibleTrajectory_shootingRollout_iff.1 hfeasStar, fun u hu ↦ ?_⟩
    have hfeas : (shootingRollout f x₀ u, u) ∈ {p | IsFeasibleTrajectory f U x₀ p.1 p.2} :=
      isFeasibleTrajectory_shootingRollout_iff.2 hu
    simpa using hmin hfeas

end SingleShooting

/-! ### Reverse-Mode Automatic Differentiation (Adjoint Method) -/

section AdjointDifferentiation

section AdjointDefs

variable {N : ℕ} {H_x H_u : Type*}
  [NormedAddCommGroup H_x] [InnerProductSpace ℝ H_x]
  [NormedAddCommGroup H_u] [InnerProductSpace ℝ H_u]

/-- Forward-mode linearized state rollout `D_k : WithLp 2 (Fin N → H_u) →L[ℝ] H_x`, satisfying
`D_0 = 0` and `D_{k+1} δu = dfx_k (D_k δu) + dfu_k (δu_k)`. -/
def shootingRolloutDeriv (f : Fin N → H_x → H_u → H_x)
    (dfx : Fin N → H_x → H_u → (H_x →L[ℝ] H_x))
    (dfu : Fin N → H_x → H_u → (H_u →L[ℝ] H_x))
    (x₀ : H_x) (u : WithLp 2 (Fin N → H_u)) :
    Fin (N + 1) → (WithLp 2 (Fin N → H_u) →L[ℝ] H_x) :=
  Fin.induction 0 fun k Dk ↦
    (dfx k (shootingRollout f x₀ u k.castSucc) (u.ofLp k)).comp Dk +
      (dfu k (shootingRollout f x₀ u k.castSucc) (u.ofLp k)).comp
        (PiLp.proj 2 (fun _ : Fin N ↦ H_u) k)

/-- Definitional unfolding of `Papers.arxiv_1904_10546.shootingRolloutDeriv`. -/
theorem shootingRolloutDeriv_def (f : Fin N → H_x → H_u → H_x)
    (dfx : Fin N → H_x → H_u → (H_x →L[ℝ] H_x))
    (dfu : Fin N → H_x → H_u → (H_u →L[ℝ] H_x))
    (x₀ : H_x) (u : WithLp 2 (Fin N → H_u)) :
    shootingRolloutDeriv f dfx dfu x₀ u =
      Fin.induction 0 fun k Dk ↦
        (dfx k (shootingRollout f x₀ u k.castSucc) (u.ofLp k)).comp Dk +
          (dfu k (shootingRollout f x₀ u k.castSucc) (u.ofLp k)).comp
            (PiLp.proj 2 (fun _ : Fin N ↦ H_u) k) :=
  rfl

/-- Initial sensitivity of `Papers.arxiv_1904_10546.shootingRolloutDeriv`: `D_0 = 0`. -/
@[simp, grind =]
theorem shootingRolloutDeriv_zero (f : Fin N → H_x → H_u → H_x)
    (dfx : Fin N → H_x → H_u → (H_x →L[ℝ] H_x))
    (dfu : Fin N → H_x → H_u → (H_u →L[ℝ] H_x))
    (x₀ : H_x) (u : WithLp 2 (Fin N → H_u)) :
    shootingRolloutDeriv f dfx dfu x₀ u 0 = 0 :=
  Fin.induction_zero _ _

/-- Forward step of `Papers.arxiv_1904_10546.shootingRolloutDeriv`. -/
@[simp, grind =]
theorem shootingRolloutDeriv_succ (f : Fin N → H_x → H_u → H_x)
    (dfx : Fin N → H_x → H_u → (H_x →L[ℝ] H_x))
    (dfu : Fin N → H_x → H_u → (H_u →L[ℝ] H_x))
    (x₀ : H_x) (u : WithLp 2 (Fin N → H_u)) (k : Fin N) :
    shootingRolloutDeriv f dfx dfu x₀ u k.succ =
      (dfx k (shootingRollout f x₀ u k.castSucc) (u.ofLp k)).comp
          (shootingRolloutDeriv f dfx dfu x₀ u k.castSucc) +
        (dfu k (shootingRollout f x₀ u k.castSucc) (u.ofLp k)).comp
          (PiLp.proj 2 (fun _ : Fin N ↦ H_u) k) :=
  Fin.induction_succ _ _ k

/-- Fréchet differentiability of each single-shooting state map `v ↦ shootingRollout f x₀ v i` at
`u`, with derivative `shootingRolloutDeriv f dfx dfu x₀ u i`. -/
theorem hasFDerivAt_shootingRollout {f : Fin N → H_x → H_u → H_x}
    {dfx : Fin N → H_x → H_u → (H_x →L[ℝ] H_x)}
    {dfu : Fin N → H_x → H_u → (H_u →L[ℝ] H_x)}
    {x₀ : H_x} {u : WithLp 2 (Fin N → H_u)}
    (hf : ∀ k : Fin N,
      HasFDerivAt (fun p : H_x × H_u ↦ f k p.1 p.2)
        ((dfx k (shootingRollout f x₀ u k.castSucc) (u.ofLp k)).coprod
          (dfu k (shootingRollout f x₀ u k.castSucc) (u.ofLp k)))
        (shootingRollout f x₀ u k.castSucc, u.ofLp k))
    (i : Fin (N + 1)) :
    HasFDerivAt (fun v ↦ shootingRollout f x₀ v i)
      (shootingRolloutDeriv f dfx dfu x₀ u i) u := by
  refine Fin.induction ?_ ?_ i
  · simpa [shootingRollout_zero, shootingRolloutDeriv_zero] using hasFDerivAt_const x₀ u
  · intro k hk
    have hproj : HasFDerivAt (fun v : WithLp 2 (Fin N → H_u) ↦ v.ofLp k)
        (PiLp.proj 2 (fun _ : Fin N ↦ H_u) k) u :=
      (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin N ↦ H_u) k).hasFDerivAt
    have hpair := hk.prodMk hproj
    have hcomp := (hf k).comp u hpair
    have hfun : (fun v ↦ shootingRollout f x₀ v k.succ) =
        (fun p : H_x × H_u ↦ f k p.1 p.2) ∘ fun v ↦ (shootingRollout f x₀ v k.castSucc, v.ofLp k) :=
      funext fun v ↦ shootingRollout_succ f x₀ v k
    rw [hfun]
    refine hcomp.congr_fderiv ?_
    ext δu
    simp [shootingRolloutDeriv_succ, ContinuousLinearMap.coprod_apply]

end AdjointDefs

section AdjointComplete

variable {N : ℕ} {H_x H_u : Type*}
  [NormedAddCommGroup H_x] [InnerProductSpace ℝ H_x] [CompleteSpace H_x]

/-- Backward adjoint (costate) sequence `p_k` computed from `Fin.last N` down to `0`:
`p_N = gradTerm (F_N(u))` and `p_k = (D_x f_k)† p_{k+1} + gradStageX_k(F_k(u), u_k)`. -/
noncomputable def adjointState (f : Fin N → H_x → H_u → H_x)
    (dfx : Fin N → H_x → H_u → (H_x →L[ℝ] H_x))
    (gradStageX : Fin N → H_x → H_u → H_x) (gradTerm : H_x → H_x)
    (x₀ : H_x) (u : WithLp 2 (Fin N → H_u)) : Fin (N + 1) → H_x :=
  Fin.reverseInduction (gradTerm (shootingRollout f x₀ u (Fin.last N))) fun k pSucc ↦
    ContinuousLinearMap.adjoint (dfx k (shootingRollout f x₀ u k.castSucc) (u.ofLp k)) pSucc +
      gradStageX k (shootingRollout f x₀ u k.castSucc) (u.ofLp k)

/-- Definitional unfolding of `Papers.arxiv_1904_10546.adjointState`. -/
theorem adjointState_def (f : Fin N → H_x → H_u → H_x)
    (dfx : Fin N → H_x → H_u → (H_x →L[ℝ] H_x))
    (gradStageX : Fin N → H_x → H_u → H_x) (gradTerm : H_x → H_x)
    (x₀ : H_x) (u : WithLp 2 (Fin N → H_u)) :
    adjointState f dfx gradStageX gradTerm x₀ u =
      Fin.reverseInduction (gradTerm (shootingRollout f x₀ u (Fin.last N))) fun k pSucc ↦
        ContinuousLinearMap.adjoint (dfx k (shootingRollout f x₀ u k.castSucc) (u.ofLp k)) pSucc +
          gradStageX k (shootingRollout f x₀ u k.castSucc) (u.ofLp k) :=
  rfl

/-- Terminal boundary condition of `Papers.arxiv_1904_10546.adjointState`: `p_N = gradTerm
(F_N(u))`. -/
@[simp, grind =]
theorem adjointState_last (f : Fin N → H_x → H_u → H_x)
    (dfx : Fin N → H_x → H_u → (H_x →L[ℝ] H_x))
    (gradStageX : Fin N → H_x → H_u → H_x) (gradTerm : H_x → H_x)
    (x₀ : H_x) (u : WithLp 2 (Fin N → H_u)) :
    adjointState f dfx gradStageX gradTerm x₀ u (Fin.last N) =
      gradTerm (shootingRollout f x₀ u (Fin.last N)) :=
  Fin.reverseInduction_last

/-- Backward recursion of `Papers.arxiv_1904_10546.adjointState`:
`p_k = (D_x f_k)† p_{k+1} + gradStageX_k(F_k(u), u_k)`. -/
@[simp, grind =]
theorem adjointState_castSucc (f : Fin N → H_x → H_u → H_x)
    (dfx : Fin N → H_x → H_u → (H_x →L[ℝ] H_x))
    (gradStageX : Fin N → H_x → H_u → H_x) (gradTerm : H_x → H_x)
    (x₀ : H_x) (u : WithLp 2 (Fin N → H_u)) (k : Fin N) :
    adjointState f dfx gradStageX gradTerm x₀ u k.castSucc =
      ContinuousLinearMap.adjoint (dfx k (shootingRollout f x₀ u k.castSucc) (u.ofLp k))
          (adjointState f dfx gradStageX gradTerm x₀ u k.succ) +
        gradStageX k (shootingRollout f x₀ u k.castSucc) (u.ofLp k) :=
  Fin.reverseInduction_castSucc k

end AdjointComplete

variable {N : ℕ} {H_x H_u : Type*}
  [NormedAddCommGroup H_x] [InnerProductSpace ℝ H_x] [CompleteSpace H_x]
  [NormedAddCommGroup H_u] [InnerProductSpace ℝ H_u] [CompleteSpace H_u]

/-- Repaired reverse-mode AD control gradient in `WithLp 2 (Fin N → H_u)`:
`(∇ℓ(u))_k = (D_u f_k)† p_{k+1} + gradStageU_k(F_k(u), u_k)`. -/
noncomputable def adjointControlGrad (f : Fin N → H_x → H_u → H_x)
    (dfx : Fin N → H_x → H_u → (H_x →L[ℝ] H_x))
    (dfu : Fin N → H_x → H_u → (H_u →L[ℝ] H_x))
    (gradStageX : Fin N → H_x → H_u → H_x) (gradStageU : Fin N → H_x → H_u → H_u)
    (gradTerm : H_x → H_x) (x₀ : H_x) (u : WithLp 2 (Fin N → H_u)) :
    WithLp 2 (Fin N → H_u) :=
  WithLp.toLp 2 fun k : Fin N ↦
    ContinuousLinearMap.adjoint (dfu k (shootingRollout f x₀ u k.castSucc) (u.ofLp k))
        (adjointState f dfx gradStageX gradTerm x₀ u k.succ) +
      gradStageU k (shootingRollout f x₀ u k.castSucc) (u.ofLp k)

/-- Definitional unfolding of `Papers.arxiv_1904_10546.adjointControlGrad`. -/
theorem adjointControlGrad_def (f : Fin N → H_x → H_u → H_x)
    (dfx : Fin N → H_x → H_u → (H_x →L[ℝ] H_x))
    (dfu : Fin N → H_x → H_u → (H_u →L[ℝ] H_x))
    (gradStageX : Fin N → H_x → H_u → H_x) (gradStageU : Fin N → H_x → H_u → H_u)
    (gradTerm : H_x → H_x) (x₀ : H_x) (u : WithLp 2 (Fin N → H_u)) :
    adjointControlGrad f dfx dfu gradStageX gradStageU gradTerm x₀ u =
      WithLp.toLp 2 fun k : Fin N ↦
        ContinuousLinearMap.adjoint (dfu k (shootingRollout f x₀ u k.castSucc) (u.ofLp k))
            (adjointState f dfx gradStageX gradTerm x₀ u k.succ) +
          gradStageU k (shootingRollout f x₀ u k.castSucc) (u.ofLp k) :=
  rfl

/-- Stage-wise evaluation of `Papers.arxiv_1904_10546.adjointControlGrad`. -/
@[simp, grind =]
theorem adjointControlGrad_apply (f : Fin N → H_x → H_u → H_x)
    (dfx : Fin N → H_x → H_u → (H_x →L[ℝ] H_x))
    (dfu : Fin N → H_x → H_u → (H_u →L[ℝ] H_x))
    (gradStageX : Fin N → H_x → H_u → H_x) (gradStageU : Fin N → H_x → H_u → H_u)
    (gradTerm : H_x → H_x) (x₀ : H_x) (u : WithLp 2 (Fin N → H_u)) (k : Fin N) :
    (adjointControlGrad f dfx dfu gradStageX gradStageU gradTerm x₀ u).ofLp k =
      ContinuousLinearMap.adjoint (dfu k (shootingRollout f x₀ u k.castSucc) (u.ofLp k))
          (adjointState f dfx gradStageX gradTerm x₀ u k.succ) +
        gradStageU k (shootingRollout f x₀ u k.castSucc) (u.ofLp k) :=
  rfl

private lemma sum_fin_sub_telescope : ∀ {n : ℕ} (a : Fin (n + 1) → ℝ),
    ∑ k : Fin n, (a k.succ - a k.castSucc) = a (Fin.last n) - a 0
  | 0, a => by simp
  | n + 1, a => by
    rw [Fin.sum_univ_castSucc]
    have ih := sum_fin_sub_telescope (fun i : Fin (n + 1) ↦ a i.castSucc)
    have hcongr : ∑ k : Fin n, (a k.castSucc.succ - a k.castSucc.castSucc) =
        ∑ k : Fin n, (a k.succ.castSucc - a k.castSucc.castSucc) :=
      Finset.sum_congr rfl fun k _ ↦ by rw [Fin.succ_castSucc]
    rw [hcongr, ih]
    simp only [Fin.castSucc_zero, Fin.succ_last]
    ring

/-- **Reverse-mode AD Fréchet derivative theorem**: the Fréchet derivative of `singleShootingCost`
at `u` is `innerSL ℝ (adjointControlGrad ... u)`. -/
theorem hasFDerivAt_singleShootingCost {f : Fin N → H_x → H_u → H_x}
    {dfx : Fin N → H_x → H_u → (H_x →L[ℝ] H_x)}
    {dfu : Fin N → H_x → H_u → (H_u →L[ℝ] H_x)}
    {stageCost : Fin N → H_x → H_u → ℝ} {termCost : H_x → ℝ}
    {gradStageX : Fin N → H_x → H_u → H_x} {gradStageU : Fin N → H_x → H_u → H_u}
    {gradTerm : H_x → H_x} {x₀ : H_x} {u : WithLp 2 (Fin N → H_u)}
    (hf : ∀ k : Fin N,
      HasFDerivAt (fun p : H_x × H_u ↦ f k p.1 p.2)
        ((dfx k (shootingRollout f x₀ u k.castSucc) (u.ofLp k)).coprod
          (dfu k (shootingRollout f x₀ u k.castSucc) (u.ofLp k)))
        (shootingRollout f x₀ u k.castSucc, u.ofLp k))
    (hstage : ∀ k : Fin N,
      HasFDerivAt (fun p : H_x × H_u ↦ stageCost k p.1 p.2)
        ((innerSL ℝ (gradStageX k (shootingRollout f x₀ u k.castSucc) (u.ofLp k))).coprod
          (innerSL ℝ (gradStageU k (shootingRollout f x₀ u k.castSucc) (u.ofLp k))))
        (shootingRollout f x₀ u k.castSucc, u.ofLp k))
    (hterm : HasFDerivAt termCost
      (innerSL ℝ (gradTerm (shootingRollout f x₀ u (Fin.last N))))
      (shootingRollout f x₀ u (Fin.last N))) :
    HasFDerivAt (singleShootingCost f stageCost termCost x₀)
      (innerSL ℝ (adjointControlGrad f dfx dfu gradStageX gradStageU gradTerm x₀ u)) u := by
  let x := shootingRollout f x₀ u
  let D := shootingRolloutDeriv f dfx dfu x₀ u
  let p := adjointState f dfx gradStageX gradTerm x₀ u
  have hroll : ∀ i : Fin (N + 1), HasFDerivAt (fun v ↦ shootingRollout f x₀ v i) (D i) u :=
    hasFDerivAt_shootingRollout hf
  have hterm_comp : HasFDerivAt (fun v ↦ termCost (shootingRollout f x₀ v (Fin.last N)))
      ((innerSL ℝ (gradTerm (x (Fin.last N)))).comp (D (Fin.last N))) u :=
    hterm.comp u (hroll (Fin.last N))
  have hstage_comp : ∀ k : Fin N,
      HasFDerivAt (fun v ↦ stageCost k (shootingRollout f x₀ v k.castSucc) (v.ofLp k))
        (((innerSL ℝ (gradStageX k (x k.castSucc) (u.ofLp k))).coprod
            (innerSL ℝ (gradStageU k (x k.castSucc) (u.ofLp k)))).comp
          ((D k.castSucc).prod (PiLp.proj 2 (fun _ : Fin N ↦ H_u) k))) u := fun k ↦ by
    have hproj : HasFDerivAt (fun v : WithLp 2 (Fin N → H_u) ↦ v.ofLp k)
        (PiLp.proj 2 (fun _ : Fin N ↦ H_u) k) u :=
      (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin N ↦ H_u) k).hasFDerivAt
    exact (hstage k).comp u ((hroll k.castSucc).prodMk hproj)
  have htot : HasFDerivAt (singleShootingCost f stageCost termCost x₀)
      (((innerSL ℝ (gradTerm (x (Fin.last N)))).comp (D (Fin.last N))) +
        ∑ k : Fin N,
          (((innerSL ℝ (gradStageX k (x k.castSucc) (u.ofLp k))).coprod
              (innerSL ℝ (gradStageU k (x k.castSucc) (u.ofLp k)))).comp
            ((D k.castSucc).prod (PiLp.proj 2 (fun _ : Fin N ↦ H_u) k)))) u :=
    hterm_comp.add (HasFDerivAt.fun_sum fun k _ ↦ hstage_comp k)
  refine htot.congr_fderiv ?_
  ext δu
  have htele : ⟪p (Fin.last N), D (Fin.last N) δu⟫ =
      ∑ k : Fin N, (⟪p k.succ, D k.succ δu⟫ - ⟪p k.castSucc, D k.castSucc δu⟫) := by
    have h := sum_fin_sub_telescope (fun i : Fin (N + 1) ↦ ⟪p i, D i δu⟫)
    have h0 : ⟪p 0, D 0 δu⟫ = 0 := by simp [D]
    linarith
  have hstep : ∀ k : Fin N,
      (⟪p k.succ, D k.succ δu⟫ - ⟪p k.castSucc, D k.castSucc δu⟫) +
          (⟪gradStageX k (x k.castSucc) (u.ofLp k), D k.castSucc δu⟫ +
            ⟪gradStageU k (x k.castSucc) (u.ofLp k), δu.ofLp k⟫) =
        ⟪ContinuousLinearMap.adjoint (dfu k (x k.castSucc) (u.ofLp k)) (p k.succ) +
            gradStageU k (x k.castSucc) (u.ofLp k),
          δu.ofLp k⟫ := fun k ↦ by
    have hDk : D k.succ δu =
        dfx k (x k.castSucc) (u.ofLp k) (D k.castSucc δu) +
          dfu k (x k.castSucc) (u.ofLp k) (δu.ofLp k) := by
      simp [D, x, shootingRolloutDeriv_succ]
    have hpk : p k.castSucc =
        ContinuousLinearMap.adjoint (dfx k (x k.castSucc) (u.ofLp k)) (p k.succ) +
          gradStageX k (x k.castSucc) (u.ofLp k) := by
      simp [p, x, adjointState_castSucc]
    have hAx : ⟪ContinuousLinearMap.adjoint (dfx k (x k.castSucc) (u.ofLp k)) (p k.succ),
          D k.castSucc δu⟫ =
        ⟪p k.succ, dfx k (x k.castSucc) (u.ofLp k) (D k.castSucc δu)⟫ :=
      ContinuousLinearMap.adjoint_inner_left _ _ _
    have hBu : ⟪ContinuousLinearMap.adjoint (dfu k (x k.castSucc) (u.ofLp k)) (p k.succ),
          δu.ofLp k⟫ =
        ⟪p k.succ, dfu k (x k.castSucc) (u.ofLp k) (δu.ofLp k)⟫ :=
      ContinuousLinearMap.adjoint_inner_left _ _ _
    rw [hDk, hpk, inner_add_right, inner_add_left, inner_add_left, hAx, hBu]
    ring
  have hpN : p (Fin.last N) = gradTerm (x (Fin.last N)) := adjointState_last ..
  simp only [add_apply, ContinuousLinearMap.comp_apply, sum_apply,
    ContinuousLinearMap.coprod_apply, ContinuousLinearMap.prod_apply, PiLp.proj_apply,
    innerSL_apply_apply, PiLp.inner_apply, adjointControlGrad_apply]
  rw [← hpN, htele, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ hstep k

/-- **Reverse-mode AD gradient theorem**: the Hilbert-space gradient of `singleShootingCost`
at `u` is `adjointControlGrad f dfx dfu gradStageX gradStageU gradTerm x₀ u`. -/
theorem hasGradientAt_singleShootingCost {f : Fin N → H_x → H_u → H_x}
    {dfx : Fin N → H_x → H_u → (H_x →L[ℝ] H_x)}
    {dfu : Fin N → H_x → H_u → (H_u →L[ℝ] H_x)}
    {stageCost : Fin N → H_x → H_u → ℝ} {termCost : H_x → ℝ}
    {gradStageX : Fin N → H_x → H_u → H_x} {gradStageU : Fin N → H_x → H_u → H_u}
    {gradTerm : H_x → H_x} {x₀ : H_x} {u : WithLp 2 (Fin N → H_u)}
    (hf : ∀ k : Fin N,
      HasFDerivAt (fun p : H_x × H_u ↦ f k p.1 p.2)
        ((dfx k (shootingRollout f x₀ u k.castSucc) (u.ofLp k)).coprod
          (dfu k (shootingRollout f x₀ u k.castSucc) (u.ofLp k)))
        (shootingRollout f x₀ u k.castSucc, u.ofLp k))
    (hstage : ∀ k : Fin N,
      HasFDerivAt (fun p : H_x × H_u ↦ stageCost k p.1 p.2)
        ((innerSL ℝ (gradStageX k (shootingRollout f x₀ u k.castSucc) (u.ofLp k))).coprod
          (innerSL ℝ (gradStageU k (shootingRollout f x₀ u k.castSucc) (u.ofLp k))))
        (shootingRollout f x₀ u k.castSucc, u.ofLp k))
    (hterm : HasFDerivAt termCost
      (innerSL ℝ (gradTerm (shootingRollout f x₀ u (Fin.last N))))
      (shootingRollout f x₀ u (Fin.last N))) :
    HasGradientAt (singleShootingCost f stageCost termCost x₀)
      (adjointControlGrad f dfx dfu gradStageX gradStageU gradTerm x₀ u) u := by
  rw [hasGradientAt_iff_hasFDerivAt]
  exact (hasFDerivAt_singleShootingCost hf hstage hterm).congr_fderiv
    (ContinuousLinearMap.ext fun _ ↦ rfl)

/-- **Counterexample showing necessity of the adjoint multiplier `p_{k+1}`**: on the 1D
quadratic single-shooting problem `N = 1`, `f₀(x, u) = u`, `stageCost₀(x, u) = 0`,
`termCost(x) = x ^ 2`, `x₀ = 0` at `u = (1)`, the true gradient and `adjointControlGrad` both
equal `(2)`, whereas omitting the adjoint multiplier `p₁ = 2` (yielding `1 + 0 = 1`) disagrees
with `(2)` and is not the gradient of `singleShootingCost`. -/
theorem ad_line11_missing_adjoint_counterexample :
    let f : Fin 1 → ℝ → ℝ → ℝ := fun _ _ u ↦ u
    let dfx : Fin 1 → ℝ → ℝ → (ℝ →L[ℝ] ℝ) := fun _ _ _ ↦ 0
    let dfu : Fin 1 → ℝ → ℝ → (ℝ →L[ℝ] ℝ) := fun _ _ _ ↦ ContinuousLinearMap.id ℝ ℝ
    let stageCost : Fin 1 → ℝ → ℝ → ℝ := fun _ _ _ ↦ 0
    let gradStageX : Fin 1 → ℝ → ℝ → ℝ := fun _ _ _ ↦ 0
    let gradStageU : Fin 1 → ℝ → ℝ → ℝ := fun _ _ _ ↦ 0
    let termCost : ℝ → ℝ := fun x ↦ x ^ 2
    let gradTerm : ℝ → ℝ := fun x ↦ 2 * x
    let u : WithLp 2 (Fin 1 → ℝ) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
    let gTrue : WithLp 2 (Fin 1 → ℝ) := WithLp.toLp 2 fun _ ↦ (2 : ℝ)
    let gOmitted : WithLp 2 (Fin 1 → ℝ) :=
      WithLp.toLp 2 fun k ↦
        (dfu k (shootingRollout f 0 u k.castSucc) (u.ofLp k)) 1 +
          gradStageU k (shootingRollout f 0 u k.castSucc) (u.ofLp k)
    HasGradientAt (singleShootingCost f stageCost termCost 0) gTrue u ∧
      adjointControlGrad f dfx dfu gradStageX gradStageU gradTerm 0 u = gTrue ∧
      gOmitted = WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)) ∧
      gOmitted ≠ gTrue ∧
      ¬ HasGradientAt (singleShootingCost f stageCost termCost 0) gOmitted u := by
  intro f dfx dfu stageCost gradStageX gradStageU termCost gradTerm u gTrue gOmitted
  have hf : ∀ k : Fin 1,
      HasFDerivAt (fun p : ℝ × ℝ ↦ f k p.1 p.2)
        ((dfx k (shootingRollout f 0 u k.castSucc) (u.ofLp k)).coprod
          (dfu k (shootingRollout f 0 u k.castSucc) (u.ofLp k)))
        (shootingRollout f 0 u k.castSucc, u.ofLp k) := fun k ↦ by
    refine (hasFDerivAt_snd (p := (shootingRollout f 0 u k.castSucc, u.ofLp k))).congr_fderiv ?_
    ext <;> simp [dfx, dfu]
  have hstage : ∀ k : Fin 1,
      HasFDerivAt (fun p : ℝ × ℝ ↦ stageCost k p.1 p.2)
        ((innerSL ℝ (gradStageX k (shootingRollout f 0 u k.castSucc) (u.ofLp k))).coprod
          (innerSL ℝ (gradStageU k (shootingRollout f 0 u k.castSucc) (u.ofLp k))))
        (shootingRollout f 0 u k.castSucc, u.ofLp k) := fun k ↦ by
    refine (hasFDerivAt_const (0 : ℝ) _).congr_fderiv ?_
    ext <;> simp [gradStageX, gradStageU]
  have hterm : HasFDerivAt termCost
      (innerSL ℝ (gradTerm (shootingRollout f 0 u (Fin.last 1))))
      (shootingRollout f 0 u (Fin.last 1)) := by
    have hsq : HasDerivAt termCost (2 * shootingRollout f 0 u (Fin.last 1))
        (shootingRollout f 0 u (Fin.last 1)) := by
      simpa [termCost] using hasDerivAt_pow 2 (shootingRollout f 0 u (Fin.last 1))
    refine hsq.hasFDerivAt.congr_fderiv ?_
    ext
    simp [gradTerm, mul_comm]
  have hgrad := hasGradientAt_singleShootingCost hf hstage hterm
  have hroll1 : shootingRollout f 0 u (Fin.last 1) = 1 := by
    change shootingRollout f 0 u (0 : Fin 1).succ = 1
    rw [shootingRollout_succ]
  have hadj_eq : adjointControlGrad f dfx dfu gradStageX gradStageU gradTerm 0 u = gTrue := by
    ext k
    fin_cases k
    rw [adjointControlGrad_apply]
    change (ContinuousLinearMap.adjoint (ContinuousLinearMap.id ℝ ℝ))
        (adjointState f dfx gradStageX gradTerm 0 u (Fin.last 1)) + 0 = 2
    rw [adjointState_last, hroll1, ContinuousLinearMap.adjoint_id]
    norm_num [gradTerm]
  have hgrad_true : HasGradientAt (singleShootingCost f stageCost termCost 0) gTrue u := by
    rwa [hadj_eq] at hgrad
  have homit_eq : gOmitted = WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)) := by
    ext k
    simp [gOmitted, dfu, gradStageU]
  have hne : gOmitted ≠ gTrue := by
    intro heq
    have h0 := congr_arg (fun v : WithLp 2 (Fin 1 → ℝ) ↦ v.ofLp 0) (homit_eq.symm.trans heq)
    norm_num [gTrue] at h0
  refine ⟨hgrad_true, hadj_eq, homit_eq, hne, fun hbad ↦ hne (hbad.unique hgrad_true)⟩

end AdjointDifferentiation

/-! ### Quadratic Cost Smoothness and Single-Shooting FBS Convergence -/

section QuadraticSmoothness

private lemma euclideanSpace_inner_toEuclideanLin {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ)
    (u v : EuclideanSpace ℝ (Fin d)) :
    ⟪u, Matrix.toEuclideanLin Q v⟫ = u.ofLp ⬝ᵥ (Q *ᵥ v.ofLp) := by
  rw [PiLp.inner_apply]
  simp only [dotProduct, Matrix.toEuclideanLin, Matrix.toLpLin_apply, RCLike.inner_apply,
    conj_trivial]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Product `L²` smoothness for separable sums: if `f₁` has `L₁`-Lipschitz gradient `g₁` on `E`
and `f₂` has `L₂`-Lipschitz gradient `g₂` on `F`, then `(x, u) ↦ f₁ x + f₂ u` on `WithLp 2 (E × F)`
has `(max L₁ L₂)`-Lipschitz gradient `(x, u) ↦ (g₁ x, g₂ u)`. -/
theorem hasLipschitzGrad_prodL2_add {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L₁ L₂ : ℝ} {f₁ : E → ℝ} {g₁ : E → E}
    {f₂ : F → ℝ} {g₂ : F → F} (h₁ : TauCeti.HasLipschitzGrad L₁ f₁ g₁)
    (h₂ : TauCeti.HasLipschitzGrad L₂ f₂ g₂) :
    TauCeti.HasLipschitzGrad (max L₁ L₂)
      (fun w : WithLp 2 (E × F) ↦ f₁ w.ofLp.1 + f₂ w.ofLp.2)
      (fun w : WithLp 2 (E × F) ↦ WithLp.toLp 2 (g₁ w.ofLp.1, g₂ w.ofLp.2)) := by
  let e : WithLp 2 (E × F) ≃L[ℝ] E × F := WithLp.prodContinuousLinearEquiv 2 ℝ E F
  let fstL : WithLp 2 (E × F) →L[ℝ] E :=
    (ContinuousLinearMap.fst ℝ E F).comp e.toContinuousLinearMap
  let sndL : WithLp 2 (E × F) →L[ℝ] F :=
    (ContinuousLinearMap.snd ℝ E F).comp e.toContinuousLinearMap
  refine ⟨le_max_of_le_left h₁.nonneg, fun w ↦ ?_, fun w₁ w₂ ↦ ?_⟩
  · have hfd₁ : HasFDerivAt (fun z : WithLp 2 (E × F) ↦ f₁ z.ofLp.1)
        ((innerSL ℝ (g₁ w.ofLp.1)).comp fstL) w :=
      (h₁.hasFDerivAt w.ofLp.1).comp w fstL.hasFDerivAt
    have hfd₂ : HasFDerivAt (fun z : WithLp 2 (E × F) ↦ f₂ z.ofLp.2)
        ((innerSL ℝ (g₂ w.ofLp.2)).comp sndL) w :=
      (h₂.hasFDerivAt w.ofLp.2).comp w sndL.hasFDerivAt
    refine (hfd₁.add hfd₂).congr_fderiv ?_
    ext v
    simp [fstL, sndL, e, WithLp.prod_inner_apply]
  · have hM_nn : 0 ≤ max L₁ L₂ := le_max_of_le_left h₁.nonneg
    have hsq : ‖WithLp.toLp 2 (g₁ w₁.ofLp.1, g₂ w₁.ofLp.2) -
          WithLp.toLp 2 (g₁ w₂.ofLp.1, g₂ w₂.ofLp.2)‖ ^ 2 ≤
        (max L₁ L₂ * ‖w₁ - w₂‖) ^ 2 := by
      have hlhs : ‖WithLp.toLp 2 (g₁ w₁.ofLp.1, g₂ w₁.ofLp.2) -
            WithLp.toLp 2 (g₁ w₂.ofLp.1, g₂ w₂.ofLp.2)‖ ^ 2 =
          ‖g₁ w₁.ofLp.1 - g₁ w₂.ofLp.1‖ ^ 2 + ‖g₂ w₁.ofLp.2 - g₂ w₂.ofLp.2‖ ^ 2 := by
        simpa [← WithLp.toLp_sub] using WithLp.prod_norm_sq_eq_of_L2
          (WithLp.toLp 2 (g₁ w₁.ofLp.1 - g₁ w₂.ofLp.1, g₂ w₁.ofLp.2 - g₂ w₂.ofLp.2))
      have hrhs : ‖w₁ - w₂‖ ^ 2 = ‖w₁.ofLp.1 - w₂.ofLp.1‖ ^ 2 + ‖w₁.ofLp.2 - w₂.ofLp.2‖ ^ 2 := by
        simpa using WithLp.prod_norm_sq_eq_of_L2 (w₁ - w₂)
      have h1_sq : ‖g₁ w₁.ofLp.1 - g₁ w₂.ofLp.1‖ ^ 2 ≤
          (max L₁ L₂) ^ 2 * ‖w₁.ofLp.1 - w₂.ofLp.1‖ ^ 2 := by
        have hlip := (h₁.lipschitz w₁.ofLp.1 w₂.ofLp.1).trans
          (mul_le_mul_of_nonneg_right (le_max_left L₁ L₂) (norm_nonneg _))
        have := mul_self_le_mul_self (norm_nonneg _) hlip
        nlinarith
      have h2_sq : ‖g₂ w₁.ofLp.2 - g₂ w₂.ofLp.2‖ ^ 2 ≤
          (max L₁ L₂) ^ 2 * ‖w₁.ofLp.2 - w₂.ofLp.2‖ ^ 2 := by
        have hlip := (h₂.lipschitz w₁.ofLp.2 w₂.ofLp.2).trans
          (mul_le_mul_of_nonneg_right (le_max_right L₁ L₂) (norm_nonneg _))
        have := mul_self_le_mul_self (norm_nonneg _) hlip
        nlinarith
      rw [hlhs, mul_pow, hrhs]
      linarith
    exact le_of_sq_le_sq hsq (mul_nonneg hM_nn (norm_nonneg _))

/-- Quadratic terminal cost `x ↦ (x - xRef)ᵀ Q (x - xRef)` on `EuclideanSpace ℝ (Fin d)`. -/
def quadraticTermCost {d : ℕ} (xRef : EuclideanSpace ℝ (Fin d))
    (Q : Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (x.ofLp - xRef.ofLp) ⬝ᵥ (Q *ᵥ (x.ofLp - xRef.ofLp))

/-- Definitional unfolding of `Papers.arxiv_1904_10546.quadraticTermCost`. -/
theorem quadraticTermCost_def {d : ℕ} (xRef : EuclideanSpace ℝ (Fin d))
    (Q : Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    quadraticTermCost xRef Q x = (x.ofLp - xRef.ofLp) ⬝ᵥ (Q *ᵥ (x.ofLp - xRef.ofLp)) :=
  rfl

/-- `quadraticTermCost` vanishes at the reference state `xRef`. -/
@[simp, grind =]
theorem quadraticTermCost_self {d : ℕ} (xRef : EuclideanSpace ℝ (Fin d))
    (Q : Matrix (Fin d) (Fin d) ℝ) : quadraticTermCost xRef Q xRef = 0 := by
  simp [quadraticTermCost_def]

/-- For any symmetric matrix `Q`, `quadraticTermCost xRef Q` is `C^{1,1}` with gradient
`x ↦ (2 : ℝ) • Matrix.toEuclideanLin Q (x - xRef)` and Lipschitz constant
`2 * ‖(Matrix.toEuclideanLin Q).toContinuousLinearMap‖`. -/
theorem hasLipschitzGrad_quadraticTermCost {d : ℕ} (xRef : EuclideanSpace ℝ (Fin d))
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.IsSymm) :
    TauCeti.HasLipschitzGrad (2 * ‖(Matrix.toEuclideanLin Q).toContinuousLinearMap‖)
      (quadraticTermCost xRef Q)
      (fun x ↦ (2 : ℝ) • Matrix.toEuclideanLin Q (x - xRef)) := by
  let T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (Matrix.toEuclideanLin Q).toContinuousLinearMap
  have hT_apply : ∀ u : EuclideanSpace ℝ (Fin d), T u = Matrix.toEuclideanLin Q u := fun _ ↦ rfl
  have hT_symm : ∀ u v : EuclideanSpace ℝ (Fin d), ⟪T u, v⟫ = ⟪u, T v⟫ := fun u v ↦ by
    rw [real_inner_comm v (T u), hT_apply, hT_apply, euclideanSpace_inner_toEuclideanLin,
      euclideanSpace_inner_toEuclideanLin, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      hQ.eq, dotProduct_comm]
  have hf_eq : quadraticTermCost xRef Q = fun x ↦ ⟪x - xRef, T (x - xRef)⟫ := by
    ext x
    rw [quadraticTermCost_def, hT_apply, euclideanSpace_inner_toEuclideanLin]
    rfl
  refine ⟨by positivity, fun x ↦ ?_, fun x y ↦ ?_⟩
  · rw [hf_eq]
    have hshift : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin d) ↦ w - xRef)
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) x :=
      (hasFDerivAt_id x).sub_const xRef
    have hTshift : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin d) ↦ T (w - xRef)) T x := by
      simpa only [ContinuousLinearMap.comp_id, Function.comp_def] using T.hasFDerivAt.comp x hshift
    refine (hshift.inner ℝ hTshift).congr_fderiv ?_
    ext v
    have h1 : ((fderivInnerCLM ℝ (x - xRef, T (x - xRef)) ∘SL
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))).prod T) v : ℝ) =
        ⟪x - xRef, T v⟫ + ⟪v, T (x - xRef)⟫ := by
      simp [fderivInnerCLM_apply]
    rw [h1, innerSL_apply_apply, real_inner_smul_left, ← hT_apply,
      real_inner_comm (T (x - xRef)) v, ← hT_symm (x - xRef) v, real_inner_comm v (T (x - xRef))]
    ring
  · have hsub : (2 : ℝ) • T (x - xRef) - (2 : ℝ) • T (y - xRef) = (2 : ℝ) • T (x - y) := by
      rw [← smul_sub, ← map_sub, sub_sub_sub_cancel_right]
    change ‖(2 : ℝ) • T (x - xRef) - (2 : ℝ) • T (y - xRef)‖ ≤ 2 * ‖T‖ * ‖x - y‖
    rw [hsub, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), mul_assoc]
    exact mul_le_mul_of_nonneg_left (T.le_opNorm (x - y)) (by norm_num)

/-- Quadratic stage cost `(x, u) ↦ (x - xRef)ᵀ Q (x - xRef) + (u - uRef)ᵀ R (u - uRef)` on the
`L²` product Hilbert space `WithLp 2 (EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u))`. -/
def quadraticStageCost {n_x n_u : ℕ} (xRef : EuclideanSpace ℝ (Fin n_x))
    (uRef : EuclideanSpace ℝ (Fin n_u)) (Q : Matrix (Fin n_x) (Fin n_x) ℝ)
    (R : Matrix (Fin n_u) (Fin n_u) ℝ)
    (w : WithLp 2 (EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u))) : ℝ :=
  quadraticTermCost xRef Q w.ofLp.1 + quadraticTermCost uRef R w.ofLp.2

/-- Definitional unfolding of `Papers.arxiv_1904_10546.quadraticStageCost`. -/
theorem quadraticStageCost_def {n_x n_u : ℕ} (xRef : EuclideanSpace ℝ (Fin n_x))
    (uRef : EuclideanSpace ℝ (Fin n_u)) (Q : Matrix (Fin n_x) (Fin n_x) ℝ)
    (R : Matrix (Fin n_u) (Fin n_u) ℝ)
    (w : WithLp 2 (EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u))) :
    quadraticStageCost xRef uRef Q R w =
      quadraticTermCost xRef Q w.ofLp.1 + quadraticTermCost uRef R w.ofLp.2 :=
  rfl

/-- `quadraticStageCost` vanishes at the reference pair `(xRef, uRef)`. -/
@[simp, grind =]
theorem quadraticStageCost_self {n_x n_u : ℕ} (xRef : EuclideanSpace ℝ (Fin n_x))
    (uRef : EuclideanSpace ℝ (Fin n_u)) (Q : Matrix (Fin n_x) (Fin n_x) ℝ)
    (R : Matrix (Fin n_u) (Fin n_u) ℝ) :
    quadraticStageCost xRef uRef Q R (WithLp.toLp 2 (xRef, uRef)) = 0 := by
  simp [quadraticStageCost_def]

/-- For symmetric matrices `Q` and `R`, `quadraticStageCost xRef uRef Q R` is `C^{1,1}` on
`WithLp 2 (EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u))` with Lipschitz constant
`2 * max ‖(Matrix.toEuclideanLin Q).toContinuousLinearMap‖
  ‖(Matrix.toEuclideanLin R).toContinuousLinearMap‖`. -/
theorem hasLipschitzGrad_quadraticStageCost {n_x n_u : ℕ} (xRef : EuclideanSpace ℝ (Fin n_x))
    (uRef : EuclideanSpace ℝ (Fin n_u)) {Q : Matrix (Fin n_x) (Fin n_x) ℝ}
    {R : Matrix (Fin n_u) (Fin n_u) ℝ} (hQ : Q.IsSymm) (hR : R.IsSymm) :
    TauCeti.HasLipschitzGrad
      (2 * max ‖(Matrix.toEuclideanLin Q).toContinuousLinearMap‖
        ‖(Matrix.toEuclideanLin R).toContinuousLinearMap‖)
      (quadraticStageCost xRef uRef Q R)
      (fun w ↦ WithLp.toLp 2
        ((2 : ℝ) • Matrix.toEuclideanLin Q (w.ofLp.1 - xRef),
         (2 : ℝ) • Matrix.toEuclideanLin R (w.ofLp.2 - uRef))) := by
  have h := hasLipschitzGrad_prodL2_add (hasLipschitzGrad_quadraticTermCost xRef hQ)
    (hasLipschitzGrad_quadraticTermCost uRef hR)
  rwa [← mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)] at h

end QuadraticSmoothness

/-! ### Single-Shooting Forward-Backward Splitting Convergence -/

section SingleShootingFBS

variable {N : ℕ} {H_u : Type*} [NormedAddCommGroup H_u] [InnerProductSpace ℝ H_u]
  [CompleteSpace H_u]

/-- Coordinatewise projected-gradient step on `stackedControlSet U`: each horizon control `u_k`
is updated independently via projection onto `U k`. -/
@[simp, grind =]
theorem projGradStep_stackedControlSet_apply (g : WithLp 2 (Fin N → H_u) → WithLp 2 (Fin N → H_u))
    {U : Fin N → Set H_u} (hne : ∀ k : Fin N, (U k).Nonempty)
    (hclosed : ∀ k : Fin N, IsClosed (U k)) (hconv : ∀ k : Fin N, Convex ℝ (U k))
    (γ : ℝ) (u : WithLp 2 (Fin N → H_u)) (k : Fin N) :
    (projGradStep g (stackedControlSet U) (nonempty_stackedControlSet hne)
        (isClosed_stackedControlSet hclosed) (convex_stackedControlSet hconv) γ u).ofLp k =
      GameTheory.hilbertProjection (U k) (hne k) (hclosed k).isComplete (hconv k)
        (u.ofLp k - γ • (g u).ofLp k) := by
  rw [projGradStep_def]
  exact hilbertProjection_stackedControlSet_apply hne (fun j ↦ (hclosed j).isComplete) hconv
    (u - γ • g u) k

/-- A stacked control `uStar` is `γ`-critical for `(g, stackedControlSet U)` if and only if each
stage control `uStar_k` satisfies the stage-wise projected-gradient fixed-point equation. -/
theorem isGammaCritical_stackedControlSet_iff (g : WithLp 2 (Fin N → H_u) → WithLp 2 (Fin N → H_u))
    {U : Fin N → Set H_u} (hne : ∀ k : Fin N, (U k).Nonempty)
    (hclosed : ∀ k : Fin N, IsClosed (U k)) (hconv : ∀ k : Fin N, Convex ℝ (U k))
    (γ : ℝ) (uStar : WithLp 2 (Fin N → H_u)) :
    IsGammaCritical g (stackedControlSet U) (nonempty_stackedControlSet hne)
        (isClosed_stackedControlSet hclosed) (convex_stackedControlSet hconv) γ uStar ↔
      ∀ k : Fin N,
        GameTheory.hilbertProjection (U k) (hne k) (hclosed k).isComplete (hconv k)
          (uStar.ofLp k - γ • (g uStar).ofLp k) = uStar.ofLp k := by
  rw [isGammaCritical_iff]
  constructor
  · intro h k
    rw [← projGradStep_stackedControlSet_apply g hne hclosed hconv γ uStar k, h]
  · intro h
    ext k
    rw [projGradStep_stackedControlSet_apply g hne hclosed hconv γ uStar k, h k]

/-- **Single-shooting FBS cluster-point convergence**: if the single-shooting objective `ℓ` has
`L`-Lipschitz gradient `g` on `WithLp 2 (Fin N → H_u)`, `0 < γ`, and `γ * L < 2`, then every
cluster point of the projected-gradient iteration over `stackedControlSet U` is `γ`-critical. -/
theorem isGammaCritical_of_mem_clusterSet_singleShooting {L : ℝ}
    {ℓ : WithLp 2 (Fin N → H_u) → ℝ} {g : WithLp 2 (Fin N → H_u) → WithLp 2 (Fin N → H_u)}
    (hL : TauCeti.HasLipschitzGrad L ℓ g) {U : Fin N → Set H_u}
    (hne : ∀ k : Fin N, (U k).Nonempty) (hclosed : ∀ k : Fin N, IsClosed (U k))
    (hconv : ∀ k : Fin N, Convex ℝ (U k)) {γ : ℝ} (hγ : 0 < γ) (hγL : γ * L < 2)
    {u₀ uStar : WithLp 2 (Fin N → H_u)}
    (hclust : uStar ∈ clusterSet (projGradIter g (stackedControlSet U)
      (nonempty_stackedControlSet hne) (isClosed_stackedControlSet hclosed)
      (convex_stackedControlSet hconv) γ u₀)) :
    IsGammaCritical g (stackedControlSet U) (nonempty_stackedControlSet hne)
      (isClosed_stackedControlSet hclosed) (convex_stackedControlSet hconv) γ uStar :=
  isGammaCritical_of_mem_clusterSet_projGradIter hL (nonempty_stackedControlSet hne)
    (isClosed_stackedControlSet hclosed) (convex_stackedControlSet hconv) hγ hγL hclust

/-- When every stage control constraint set `U k` is nonempty, compact, and convex (for example,
box constraints), the single-shooting FBS iteration admits at least one cluster point, and every
such cluster point is `γ`-critical whenever `0 < γ` and `γ * L < 2`. -/
theorem exists_isGammaCritical_mem_clusterSet_singleShooting_of_isCompact {L : ℝ}
    {ℓ : WithLp 2 (Fin N → H_u) → ℝ} {g : WithLp 2 (Fin N → H_u) → WithLp 2 (Fin N → H_u)}
    (hL : TauCeti.HasLipschitzGrad L ℓ g) {U : Fin N → Set H_u}
    (hne : ∀ k : Fin N, (U k).Nonempty) (hcomp : ∀ k : Fin N, IsCompact (U k))
    (hconv : ∀ k : Fin N, Convex ℝ (U k)) {γ : ℝ} (hγ : 0 < γ) (hγL : γ * L < 2)
    (u₀ : WithLp 2 (Fin N → H_u)) :
    ∃ uStar ∈ clusterSet (projGradIter g (stackedControlSet U)
        (nonempty_stackedControlSet hne)
        (isClosed_stackedControlSet fun k ↦ (hcomp k).isClosed)
        (convex_stackedControlSet hconv) γ u₀),
      IsGammaCritical g (stackedControlSet U) (nonempty_stackedControlSet hne)
        (isClosed_stackedControlSet fun k ↦ (hcomp k).isClosed)
        (convex_stackedControlSet hconv) γ uStar := by
  have hclosed : ∀ k : Fin N, IsClosed (U k) := fun k ↦ (hcomp k).isClosed
  have hev : ∀ᶠ n in atTop,
      projGradIter g (stackedControlSet U) (nonempty_stackedControlSet hne)
        (isClosed_stackedControlSet hclosed) (convex_stackedControlSet hconv) γ u₀ n ∈
      stackedControlSet U := by
    refine Filter.eventually_atTop.2 ⟨1, fun n hn ↦ ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [projGradIter_succ]
    exact projGradStep_mem g (nonempty_stackedControlSet hne)
      (isClosed_stackedControlSet hclosed) (convex_stackedControlSet hconv) γ _
  obtain ⟨uStar, hclust⟩ := clusterSet_nonempty_of_isCompact (isCompact_stackedControlSet hcomp) hev
  exact ⟨uStar, hclust,
    isGammaCritical_of_mem_clusterSet_singleShooting hL hne hclosed hconv hγ hγL hclust⟩

end SingleShootingFBS

end Papers.arxiv_1904_10546
