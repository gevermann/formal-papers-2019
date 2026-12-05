module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Claudio Arancibia-Ibarra, "The Basins of Attraction in a Modified May-Holling-Tanner Predator-Prey
Model with Allee Effect", arXiv:1901.01118v1 (submitted 2018-12-28, 2019),
https://arxiv.org/abs/1901.01118. Original paper copyright (c) 2019 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_1901_01118.LocalStability
public import PaperLib.Analysis.ODE.Bendixson

/-!
# Basins of Attraction and Saddle Separatrix Manifolds

Basins of attraction, local `C^n` stable and unstable saddle manifolds of `P₁`, positive
invariance and disjointness of basins in the bistable regime, negative Hopf threshold regime,
single-equilibrium weak-Allee attractor regime, and algebraic root brackets for the parameter
regimes analyzed in Section 4 (`arXiv:1901.01118v1`, Section 4).

## Main declarations

* `Papers.arxiv_1901_01118.basinOfAttraction`: basin of attraction of an equilibrium `x₀`
  within a subset `Ω ⊆ ℝ × ℝ` under forward trajectories of `mhtField p`.
* `Papers.arxiv_1901_01118.basinOfAttraction_isPositivelyInvariant`: positive invariance of
  basins of attraction inside any positively invariant subset of `validHalfPlane p`.
* `Papers.arxiv_1901_01118.disjoint_basinOfAttraction`: disjointness of basins of attraction
  of distinct equilibria.
* `Papers.arxiv_1901_01118.eqOne_local_saddle_manifolds`: existence of local `C^n` stable and
  unstable manifold graphs and nontrivial asymptotic trajectories at the interior saddle `P₁`.
* `Papers.arxiv_1901_01118.bistable_attractors_and_disjoint_basins`: coexistence of the two
  locally asymptotically stable equilibria `(0, C)` and `P₂` with nonempty, positively invariant,
  disjoint basins in `trappingBox p` when `0 < discriminant p`, `0 < p.M + p.C * p.Q`, and
  `hopfThresholdTwo p < p.S`.
* `Papers.arxiv_1901_01118.hopfThresholdTwo_neg_iff`: characterization `hopfThresholdTwo p < 0`
  iff `p.Q < Real.sqrt (discriminant p)`, showing `P₂` is an attractor for all `p.S > 0`.
* `Papers.arxiv_1901_01118.weakAllee_single_attractor_basin_P3`,
  `Papers.arxiv_1901_01118.weakAllee_single_attractor_basin_P4`: nonempty, positively invariant
  basins of attraction of `P₃` and `P₄` in the single-equilibrium weak-Allee regimes.

## Source correspondence

* `MHT1_A_F_preprint.tex` (Section 4 "Basins of Attraction").
-/

public section

open Filter Set Topology

namespace Papers.arxiv_1901_01118

/-! ### 1. Basins of Attraction: Positive Invariance and Disjointness -/

/-- Basin of attraction of a state `x₀` inside a subset `Ω ⊆ ℝ × ℝ` under forward trajectories of
the nondimensionalized system `mhtField p`. -/
def basinOfAttraction (p : Params) (Ω : Set (ℝ × ℝ)) (x₀ : ℝ × ℝ) : Set (ℝ × ℝ) :=
  {z ∈ Ω | (∃ γ : ℝ → ℝ × ℝ, ODE.IsGlobalForwardODESol (mhtField p) univ z γ) ∧
    ∀ γ : ℝ → ℝ × ℝ, ODE.IsGlobalForwardODESol (mhtField p) univ z γ → Tendsto γ atTop (𝓝 x₀)}

theorem basinOfAttraction_subset (p : Params) (Ω : Set (ℝ × ℝ)) (x₀ : ℝ × ℝ) :
    basinOfAttraction p Ω x₀ ⊆ Ω := fun _ hz ↦ hz.1

/-- Any equilibrium `x₀ ∈ Ω` inside a positively invariant `Ω ⊆ validHalfPlane p` belongs to
its own basin of attraction in `Ω`. -/
theorem mem_basinOfAttraction_self {p : Params} {Ω : Set (ℝ × ℝ)} {x₀ : ℝ × ℝ}
    (hΩ_inv : ODE.IsPositivelyInvariant (mhtField p) Ω) (hΩ_sub : Ω ⊆ validHalfPlane p)
    (hx₀Ω : x₀ ∈ Ω) (heq : mhtField p x₀ = 0) :
    x₀ ∈ basinOfAttraction p Ω x₀ := by
  have hconst_sol : ODE.IsGlobalForwardODESol (mhtField p) univ x₀ (fun _ ↦ x₀) := by
    refine ⟨rfl, fun _ _ ↦ mem_univ _, fun t _ ↦ ?_⟩
    rw [heq]
    exact hasDerivWithinAt_const t (Ici 0) x₀
  refine ⟨hx₀Ω, ⟨fun _ ↦ x₀, hconst_sol⟩, fun γ hγ ↦ ?_⟩
  have hγ' : ODE.IsGlobalForwardODESol (mhtField p) univ (γ 0) γ := ⟨rfl, hγ.2.1, hγ.2.2⟩
  have hγ0Ω : γ 0 ∈ Ω := hγ.1.symm ▸ hx₀Ω
  have hconstV : ∀ t ∈ Ici (0 : ℝ), (fun _ : ℝ ↦ x₀) t ∈ validHalfPlane p ∧
      HasDerivWithinAt (fun _ : ℝ ↦ x₀) (mhtField p ((fun _ : ℝ ↦ x₀) t)) (Ici 0) t := by
    intro t _
    refine ⟨hΩ_sub hx₀Ω, ?_⟩
    rw [heq]
    exact hasDerivWithinAt_const t (Ici 0) x₀
  have hsolV : ∀ t ∈ Ici (0 : ℝ), γ t ∈ validHalfPlane p ∧
      HasDerivWithinAt γ (mhtField p (γ t)) (Ici 0) t :=
    fun t ht ↦ ⟨hΩ_sub (hΩ_inv γ hγ' hγ0Ω t ht), hγ.hasDerivWithinAt ht⟩
  have heqOn := ODE.eqOn_Ici_of_contDiffOn_open (isOpen_validHalfPlane p)
    ((contDiffOn_mhtField p).of_le le_top) hsolV hconstV hγ.1
  exact tendsto_const_nhds.congr' (Filter.eventuallyEq_of_mem (Ici_mem_atTop 0) fun t ht ↦
    (heqOn ht).symm)

/-- The basin of attraction inside any positively invariant subset `Ω ⊆ validHalfPlane p` is
itself positively invariant under `mhtField p`. -/
theorem basinOfAttraction_isPositivelyInvariant {p : Params} {Ω : Set (ℝ × ℝ)}
    (hΩ_inv : ODE.IsPositivelyInvariant (mhtField p) Ω) (hΩ_sub : Ω ⊆ validHalfPlane p)
    (x₀ : ℝ × ℝ) :
    ODE.IsPositivelyInvariant (mhtField p) (basinOfAttraction p Ω x₀) := by
  rw [ODE.isPositivelyInvariant_iff]
  intro γ hγ hz₀ t₀ ht₀
  let γ_shift : ℝ → ℝ × ℝ := fun s ↦ γ (t₀ + s)
  have hshift_deriv : ∀ s ∈ Ici (0 : ℝ),
      HasDerivWithinAt γ_shift (mhtField p (γ_shift s)) (Ici 0) s := by
    intro s (hs : 0 ≤ s)
    have hts : 0 ≤ t₀ + s := add_nonneg ht₀ hs
    have hmaps : MapsTo (fun r : ℝ ↦ t₀ + r) (Ici (0 : ℝ)) (Ici (0 : ℝ)) :=
      fun r (hr : 0 ≤ r) ↦ add_nonneg ht₀ hr
    have hd1 : HasDerivWithinAt γ (mhtField p (γ (t₀ + s))) (Ici 0) (t₀ + s) :=
      hγ.hasDerivWithinAt hts
    have hd2 : HasDerivWithinAt (fun r : ℝ ↦ t₀ + r) 1 (Ici (0 : ℝ)) s := by
      simpa using ((hasDerivAt_id' s).const_add t₀).hasDerivWithinAt
    simpa [γ_shift, Function.comp_def] using hd1.scomp s hd2 hmaps
  have hshift_global : ODE.IsGlobalForwardODESol (mhtField p) univ (γ t₀) γ_shift :=
    ⟨by simp [γ_shift], fun _ _ ↦ mem_univ _, hshift_deriv⟩
  refine ⟨hΩ_inv γ hγ hz₀.1 t₀ ht₀, ⟨γ_shift, hshift_global⟩, fun δ hδ ↦ ?_⟩
  have hδ' : ODE.IsGlobalForwardODESol (mhtField p) univ (δ 0) δ := ⟨rfl, hδ.2.1, hδ.2.2⟩
  have hδ0Ω : δ 0 ∈ Ω := hδ.1.symm ▸ hΩ_inv γ hγ hz₀.1 t₀ ht₀
  have hshiftV : ∀ s ∈ Ici (0 : ℝ), γ_shift s ∈ validHalfPlane p ∧
      HasDerivWithinAt γ_shift (mhtField p (γ_shift s)) (Ici 0) s := fun s hs ↦
    ⟨hΩ_sub (hΩ_inv γ hγ hz₀.1 (t₀ + s) (add_nonneg ht₀ hs)), hshift_deriv s hs⟩
  have hδV : ∀ s ∈ Ici (0 : ℝ), δ s ∈ validHalfPlane p ∧
      HasDerivWithinAt δ (mhtField p (δ s)) (Ici 0) s := fun s hs ↦
    ⟨hΩ_sub (hΩ_inv δ hδ' hδ0Ω s hs), hδ.hasDerivWithinAt hs⟩
  have heqOn := ODE.eqOn_Ici_of_contDiffOn_open (isOpen_validHalfPlane p)
    ((contDiffOn_mhtField p).of_le le_top) hδV hshiftV (by simpa [γ_shift] using hδ.1)
  have ht_shift : Tendsto γ_shift atTop (𝓝 x₀) :=
    (hz₀.2.2 γ hγ).comp (tendsto_atTop_add_const_left atTop t₀ tendsto_id)
  exact ht_shift.congr' (Filter.eventuallyEq_of_mem (Ici_mem_atTop 0) fun s hs ↦
    (heqOn hs).symm)

/-- Basins of attraction of distinct equilibria are disjoint. -/
theorem disjoint_basinOfAttraction (p : Params) (Ω : Set (ℝ × ℝ)) {x₁ x₂ : ℝ × ℝ}
    (hne : x₁ ≠ x₂) :
    Disjoint (basinOfAttraction p Ω x₁) (basinOfAttraction p Ω x₂) := by
  rw [Set.disjoint_left]
  intro z hz₁ hz₂
  obtain ⟨γ, hγ⟩ := hz₁.2.1
  exact hne (tendsto_nhds_unique (hz₁.2.2 γ hγ) (hz₂.2.2 γ hγ))

/-! ### 2. Local `C^n` Saddle Manifolds of `P₁` and Bistable Basins -/

/-- **Section 4 (Saddle separatrix manifolds of `P₁`)**: when `1 + M - Q > 0`, `M + C Q > 0`,
and `0 < discriminant p`, the interior saddle equilibrium `P₁ = eqOne p` admits local `C^n`
stable and unstable manifold graphs tangent to the hyperbolic spectral subspaces of `J(P₁)`
together with nontrivial forward and backward asymptotic trajectories. -/
theorem eqOne_local_saddle_manifolds {p : Params}
    (hsum : 0 < 1 + p.M - p.Q) (hprod : 0 < p.M + p.C * p.Q) (hΔ : 0 < discriminant p)
    {n : ℕ} (hn : 1 ≤ n) :
    let A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
      ODE.prodMatrixCLM (mhtJacobian p (rootOne p) (rootOne p + p.C))
    ∃ P : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ),
      IsIdempotentElem P ∧ Commute A P ∧
      P ≠ 0 ∧ ContinuousLinearMap.id ℝ (ℝ × ℝ) - P ≠ 0 ∧
      (∃ r > (0 : ℝ), ∃ ρ > (0 : ℝ), ∃ g : (ℝ × ℝ) → (ℝ × ℝ), ∃ C : NNReal,
        LipschitzWith C g ∧ g 0 = 0 ∧ HasFDerivAt g (0 : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) 0 ∧
        (∀ z ∈ Metric.closedBall (0 : ℝ × ℝ) ρ, ContDiffAt ℝ n g z) ∧
        (∀ z, P (g z) = 0) ∧ (∀ z, g (P z) = g z) ∧
        {z : ℝ × ℝ | (∃ y : ℝ → ℝ × ℝ,
          IsIntegralCurveOn y (fun _ w ↦ mhtField p (eqOne p + w)) (Ici (0 : ℝ)) ∧
          y 0 = z ∧ MapsTo y (Ici (0 : ℝ)) (Metric.closedBall (0 : ℝ × ℝ) r)) ∧ ‖P z‖ ≤ ρ} =
          (fun z ↦ z + g z) '' (Set.range P ∩ Metric.closedBall (0 : ℝ × ℝ) ρ)) ∧
      (∃ y : ℝ → ℝ × ℝ, IsIntegralCurveOn y (fun _ w ↦ mhtField p w) (Ici (0 : ℝ)) ∧
        y 0 ≠ eqOne p ∧ Tendsto y atTop (𝓝 (eqOne p))) ∧
      (∃ r > (0 : ℝ), ∃ ρ > (0 : ℝ), ∃ g : (ℝ × ℝ) → (ℝ × ℝ), ∃ C : NNReal,
        LipschitzWith C g ∧ g 0 = 0 ∧ HasFDerivAt g (0 : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) 0 ∧
        (∀ z ∈ Metric.closedBall (0 : ℝ × ℝ) ρ, ContDiffAt ℝ n g z) ∧
        (∀ z, (ContinuousLinearMap.id ℝ (ℝ × ℝ) - P) (g z) = 0) ∧
        (∀ z, g ((ContinuousLinearMap.id ℝ (ℝ × ℝ) - P) z) = g z) ∧
        {z : ℝ × ℝ | (∃ y : ℝ → ℝ × ℝ,
          IsIntegralCurveOn y (fun _ w ↦ mhtField p (eqOne p + w)) (Iic (0 : ℝ)) ∧
          y 0 = z ∧ MapsTo y (Iic (0 : ℝ)) (Metric.closedBall (0 : ℝ × ℝ) r)) ∧ ‖z - P z‖ ≤ ρ} =
          (fun z ↦ z + g z) ''
            (Set.range (ContinuousLinearMap.id ℝ (ℝ × ℝ) - P) ∩
              Metric.closedBall (0 : ℝ × ℝ) ρ)) ∧
      (∃ y : ℝ → ℝ × ℝ, IsIntegralCurveOn y (fun _ w ↦ mhtField p w) (Iic (0 : ℝ)) ∧
        y 0 ≠ eqOne p ∧ Tendsto y atBot (𝓝 (eqOne p))) := by
  obtain ⟨hu1_pos, _, _, huniv⟩ := positiveEquilibria_two_of_disc_pos hsum hprod hΔ
  have heq1 : mhtField p (eqOne p) = 0 := ((huniv (eqOne p)).mpr (Or.inl rfl)).2
  have heq1V : eqOne p ∈ validHalfPlane p := by
    simp only [validHalfPlane_def, eqOne_def, Set.mem_ofPred_eq]
    linarith [hu1_pos, p.C_pos]
  have hdet_mat : (mhtJacobian p (rootOne p) (rootOne p + p.C)).det < 0 := by
    rw [det_mhtJacobian_on_nullcline (by linarith [hu1_pos, p.C_pos])
      (by rw [nullclinePoly_eq_factored hΔ.le]; simp)]
    have h1 : 0 < midRoot p - rootOne p := by
      have : midRoot p - rootOne p = Real.sqrt (discriminant p) / 2 := by
        simp only [midRoot_def, rootOne_def]; ring
      linarith [Real.sqrt_pos.mpr hΔ]
    have hneg : -1 - p.M + p.Q + 2 * rootOne p < 0 := by
      simp only [midRoot_def] at h1; linarith
    have hpos : 0 < p.S * rootOne p := mul_pos p.S_pos hu1_pos
    exact mul_neg_of_pos_of_neg hpos hneg
  have hdet_clm :
      (ODE.prodMatrixCLM (mhtJacobian p (rootOne p) (rootOne p + p.C)) (1, 0)).1 *
      (ODE.prodMatrixCLM (mhtJacobian p (rootOne p) (rootOne p + p.C)) (0, 1)).2 -
      (ODE.prodMatrixCLM (mhtJacobian p (rootOne p) (rootOne p + p.C)) (0, 1)).1 *
      (ODE.prodMatrixCLM (mhtJacobian p (rootOne p) (rootOne p + p.C)) (1, 0)).2 < 0 := by
    simp only [ODE.prodMatrixCLM_apply, mul_one, mul_zero, add_zero, zero_add]
    rw [Matrix.det_fin_two] at hdet_mat
    exact hdet_mat
  obtain ⟨P, hP, hAP, hP0, hIP0, _, hs_mfd, hs_traj, hu_mfd, hu_traj⟩ :=
    ODE.exists_planar_saddle_localManifolds_of_det_neg hn
      (((contDiffOn_mhtField p).of_le le_top).contDiffAt
        ((isOpen_validHalfPlane p).mem_nhds heq1V))
      heq1 (hasFDerivAt_mhtField p (by linarith [hu1_pos, p.C_pos])) hdet_clm
  exact ⟨P, hP, hAP, hP0, hIP0, hs_mfd, hs_traj, hu_mfd, hu_traj⟩

/-- **Section 4 (Bistability and disjoint basins in `Φ_C`)**: when `1 + M - Q > 0`,
`M + C Q > 0`, `0 < discriminant p`, and `hopfThresholdTwo p < p.S`, both `(0, C)` and `P₂` are
locally asymptotically stable attractors in `trappingBox p` with nonempty, positively invariant,
disjoint basins of attraction. -/
theorem bistable_attractors_and_disjoint_basins {p : Params}
    (hsum : 0 < 1 + p.M - p.Q) (hprod : 0 < p.M + p.C * p.Q) (hΔ : 0 < discriminant p)
    (hS : hopfThresholdTwo p < p.S) :
    eqPredatorOnly p ≠ eqTwo p ∧
      ODE.IsLocallyAsymptoticallyStable (mhtField p) (eqPredatorOnly p) ∧
      ODE.IsLocallyAsymptoticallyStable (mhtField p) (eqTwo p) ∧
      (basinOfAttraction p (trappingBox p) (eqPredatorOnly p)).Nonempty ∧
      (basinOfAttraction p (trappingBox p) (eqTwo p)).Nonempty ∧
      ODE.IsPositivelyInvariant (mhtField p)
        (basinOfAttraction p (trappingBox p) (eqPredatorOnly p)) ∧
      ODE.IsPositivelyInvariant (mhtField p)
        (basinOfAttraction p (trappingBox p) (eqTwo p)) ∧
      Disjoint (basinOfAttraction p (trappingBox p) (eqPredatorOnly p))
        (basinOfAttraction p (trappingBox p) (eqTwo p)) := by
  obtain ⟨hu1_pos, h12, hu2_lt1, huniv⟩ := positiveEquilibria_two_of_disc_pos hsum hprod hΔ
  have hu2_pos : 0 < rootTwo p := hu1_pos.trans h12
  have heq2 : mhtField p (eqTwo p) = 0 := ((huniv (eqTwo p)).mpr (Or.inr rfl)).2
  have hne : eqPredatorOnly p ≠ eqTwo p := by
    intro h
    have h1 := congrArg Prod.fst h
    simp only [eqPredatorOnly_def, eqTwo_def] at h1
    linarith
  have hbox0 : eqPredatorOnly p ∈ trappingBox p := by
    simp only [trappingBox_def, eqPredatorOnly_def, Set.mem_ofPred_eq]
    exact ⟨le_rfl, zero_le_one, p.C_pos.le, by linarith⟩
  have hbox2 : eqTwo p ∈ trappingBox p := by
    simp only [trappingBox_def, eqTwo_def, Set.mem_ofPred_eq]
    exact ⟨hu2_pos.le, hu2_lt1.le, by linarith [hu2_pos, p.C_pos], by linarith⟩
  have hsubV : trappingBox p ⊆ validHalfPlane p := fun z hz ↦ by
    simp only [validHalfPlane_def, trappingBox_def, Set.mem_ofPred_eq] at hz ⊢
    linarith [hz.1, p.C_pos]
  have hbox_inv := trappingBox_isPositivelyInvariant p
  refine ⟨hne,
    eqPredatorOnly_isLocallyAsymptoticallyStable (by linarith),
    eqTwo_attractor_of_gt hΔ hu2_pos hS,
    ⟨eqPredatorOnly p, mem_basinOfAttraction_self hbox_inv hsubV hbox0 (mhtField_eqPredatorOnly p)⟩,
    ⟨eqTwo p, mem_basinOfAttraction_self hbox_inv hsubV hbox2 heq2⟩,
    basinOfAttraction_isPositivelyInvariant hbox_inv hsubV _,
    basinOfAttraction_isPositivelyInvariant hbox_inv hsubV _,
    disjoint_basinOfAttraction p (trappingBox p) hne⟩

/-- **Section 4 (Negative Hopf threshold `S₁ < 0`)**: when `1 + M - Q > 0`, `M + C Q > 0`, and
`0 < discriminant p`, `hopfThresholdTwo p < 0` holds iff `p.Q < Real.sqrt (discriminant p)`;
in this regime `P₂` is locally asymptotically stable for all `p.S > 0`. -/
theorem hopfThresholdTwo_neg_iff {p : Params}
    (hsum : 0 < 1 + p.M - p.Q) (hprod : 0 < p.M + p.C * p.Q) (hΔ : 0 < discriminant p) :
    (hopfThresholdTwo p < 0 ↔ p.Q < Real.sqrt (discriminant p)) ∧
      (p.Q < Real.sqrt (discriminant p) →
        ODE.IsLocallyAsymptoticallyStable (mhtField p) (eqTwo p)) := by
  obtain ⟨hu1_pos, h12, _, _⟩ := positiveEquilibria_two_of_disc_pos hsum hprod hΔ
  have hu2_pos : 0 < rootTwo p := hu1_pos.trans h12
  have hsum_pos : 0 < 1 + p.M - p.Q + Real.sqrt (discriminant p) := by
    simp only [rootTwo_def] at hu2_pos; linarith
  have hiff : hopfThresholdTwo p < 0 ↔ p.Q < Real.sqrt (discriminant p) := by
    rw [hopfThresholdTwo_def]
    constructor
    · intro hlt
      by_contra hge
      push Not at hge
      have : 0 ≤ (1 + p.M - p.Q + Real.sqrt (discriminant p)) *
          (p.Q - Real.sqrt (discriminant p)) / 2 :=
        div_nonneg (mul_nonneg hsum_pos.le (sub_nonneg.mpr hge)) (by norm_num)
      linarith
    · intro hlt
      exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hsum_pos (sub_neg.mpr hlt)) (by norm_num)
  exact ⟨hiff, fun hlt ↦ eqTwo_attractor_of_gt hΔ hu2_pos ((hiff.mpr hlt).trans p.S_pos)⟩

/-! ### 3. Single-Equilibrium Weak-Allee Basins (`P₃` and `P₄`) -/

/-- **Section 4 (Single equilibrium `P₃` when `M + C Q = 0` and `1 + M - Q > 0`)**: for
`S > hopfThresholdThree p`, `P₃` is locally asymptotically stable with a nonempty, positively
invariant basin of attraction in `trappingBox p`. -/
theorem weakAllee_single_attractor_basin_P3 {p : Params}
    (hsum : 0 < 1 + p.M - p.Q) (hprod : p.M + p.C * p.Q = 0)
    (hS : hopfThresholdThree p < p.S) :
    ODE.IsLocallyAsymptoticallyStable (mhtField p) (eqThree p) ∧
      (basinOfAttraction p (trappingBox p) (eqThree p)).Nonempty ∧
      ODE.IsPositivelyInvariant (mhtField p) (basinOfAttraction p (trappingBox p) (eqThree p)) := by
  obtain ⟨_, _, _, _, huniv⟩ := positiveEquilibria_weak_one_P3 hsum hprod
  have heq3 : mhtField p (eqThree p) = 0 := ((huniv (eqThree p)).mpr rfl).2
  have hM_neg : p.M < 0 := by nlinarith [p.C_pos, p.Q_pos]
  have hlt1 : 1 + p.M - p.Q < 1 := by linarith [p.Q_pos]
  have hbox3 : eqThree p ∈ trappingBox p := by
    simp only [trappingBox_def, eqThree_def, Set.mem_ofPred_eq]
    exact ⟨hsum.le, hlt1.le, by linarith [hsum, p.C_pos], by linarith⟩
  have hsubV : trappingBox p ⊆ validHalfPlane p := fun z hz ↦ by
    simp only [validHalfPlane_def, trappingBox_def, Set.mem_ofPred_eq] at hz ⊢
    linarith [hz.1, p.C_pos]
  have hbox_inv := trappingBox_isPositivelyInvariant p
  exact ⟨(eqThree_dichotomy hsum hprod).2.2 hS,
    ⟨eqThree p, mem_basinOfAttraction_self hbox_inv hsubV hbox3 heq3⟩,
    basinOfAttraction_isPositivelyInvariant hbox_inv hsubV _⟩

/-- **Section 4 (Single equilibrium `P₄` when `1 + M - Q = 0` and `M + C Q < 0`)**: for
`S > hopfThresholdFour p`, `P₄` is locally asymptotically stable with a nonempty, positively
invariant basin of attraction in `trappingBox p`. -/
theorem weakAllee_single_attractor_basin_P4 {p : Params}
    (hsum : 1 + p.M - p.Q = 0) (hprod : p.M + p.C * p.Q < 0)
    (hS : hopfThresholdFour p < p.S) :
    ODE.IsLocallyAsymptoticallyStable (mhtField p) (eqFour p) ∧
      (basinOfAttraction p (trappingBox p) (eqFour p)).Nonempty ∧
      ODE.IsPositivelyInvariant (mhtField p) (basinOfAttraction p (trappingBox p) (eqFour p)) := by
  obtain ⟨_, _, hu2_eq, _, huniv⟩ := positiveEquilibria_weak_one_P4 hsum hprod
  have heq4 : mhtField p (eqFour p) = 0 := ((huniv (eqFour p)).mpr rfl).2
  have hu2_pos : 0 < rootTwo p := by rw [hu2_eq]; exact Real.sqrt_pos.mpr (by linarith)
  have hu2_lt1 : rootTwo p < 1 := by
    rw [hu2_eq]
    have hlt_one : -(p.M + p.C * p.Q) < 1 := by
      have : p.M = p.Q - 1 := by linarith
      nlinarith [p.M_lt_one, p.C_pos, p.Q_pos]
    calc Real.sqrt (-(p.M + p.C * p.Q)) < Real.sqrt 1 := Real.sqrt_lt_sqrt (by linarith) hlt_one
      _ = 1 := Real.sqrt_one
  have hbox4 : eqFour p ∈ trappingBox p := by
    simp only [trappingBox_def, eqFour_def, Set.mem_ofPred_eq]
    rw [← hu2_eq]
    exact ⟨hu2_pos.le, hu2_lt1.le, by linarith [hu2_pos, p.C_pos], by linarith⟩
  have hsubV : trappingBox p ⊆ validHalfPlane p := fun z hz ↦ by
    simp only [validHalfPlane_def, trappingBox_def, Set.mem_ofPred_eq] at hz ⊢
    linarith [hz.1, p.C_pos]
  have hbox_inv := trappingBox_isPositivelyInvariant p
  exact ⟨(eqFour_dichotomy hsum hprod).2.2 hS,
    ⟨eqFour p, mem_basinOfAttraction_self hbox_inv hsubV hbox4 heq4⟩,
    basinOfAttraction_isPositivelyInvariant hbox_inv hsubV _⟩

/-! ### 4. Parameter Benchmark Verifications (Section 4 Numerical Examples) -/

/-- Benchmark 1 (`(Q, C, M) = (0.45, 0.07, 0.04)`, strong Allee two-equilibrium regime):
`Δ = 0.0621 > 0`, `0.170 < u₁ < 0.171`, and `0.419 < u₂ < 0.420`. -/
theorem benchmark_strongAllee_roots {p : Params}
    (hQ : p.Q = 9 / 20) (hC : p.C = 7 / 100) (hM : p.M = 1 / 25) :
    discriminant p = 621 / 10000 ∧
      170 / 1000 < rootOne p ∧ rootOne p < 171 / 1000 ∧
      419 / 1000 < rootTwo p ∧ rootTwo p < 420 / 1000 := by
  have hΔ : discriminant p = 621 / 10000 := by
    simp only [discriminant_def, hQ, hC, hM]; norm_num
  have hsq_lo : (249 / 1000 : ℝ) < Real.sqrt (621 / 10000) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 249 / 1000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsq_hi : Real.sqrt (621 / 10000) < (250 / 1000 : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 250 / 1000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  refine ⟨hΔ, ?_, ?_, ?_, ?_⟩
  · rw [rootOne_def, hΔ, hM, hQ]; linarith [hsq_hi]
  · rw [rootOne_def, hΔ, hM, hQ]; linarith [hsq_lo]
  · rw [rootTwo_def, hΔ, hM, hQ]; linarith [hsq_lo]
  · rw [rootTwo_def, hΔ, hM, hQ]; linarith [hsq_hi]

/-- Benchmark 2 (`(Q, C, M) = (0.45, 0.07, -0.01)`, weak Allee two-equilibrium regime):
`Δ = 0.2056 > 0`, `0.043 < u₁ < 0.044`, and `0.496 < u₂ < 0.497`. -/
theorem benchmark_weakAllee_twoEq_roots {p : Params}
    (hQ : p.Q = 9 / 20) (hC : p.C = 7 / 100) (hM : p.M = -1 / 100) :
    discriminant p = 2056 / 10000 ∧
      43 / 1000 < rootOne p ∧ rootOne p < 44 / 1000 ∧
      496 / 1000 < rootTwo p ∧ rootTwo p < 497 / 1000 := by
  have hΔ : discriminant p = 2056 / 10000 := by
    simp only [discriminant_def, hQ, hC, hM]; norm_num
  have hsq_lo : (453 / 1000 : ℝ) < Real.sqrt (2056 / 10000) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 453 / 1000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsq_hi : Real.sqrt (2056 / 10000) < (454 / 1000 : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 454 / 1000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  refine ⟨hΔ, ?_, ?_, ?_, ?_⟩
  · rw [rootOne_def, hΔ, hM, hQ]; linarith [hsq_hi]
  · rw [rootOne_def, hΔ, hM, hQ]; linarith [hsq_lo]
  · rw [rootTwo_def, hΔ, hM, hQ]; linarith [hsq_lo]
  · rw [rootTwo_def, hΔ, hM, hQ]; linarith [hsq_hi]

/-- Benchmark 3 (`(Q, C, M) = (0.55, 0.1, -0.055)`, weak Allee `u₁ = 0` regime):
`M + C Q = 0` and `P₃ = (0.395, 0.495)`. -/
theorem benchmark_weakAllee_P3_exact {p : Params}
    (hQ : p.Q = 11 / 20) (hC : p.C = 1 / 10) (hM : p.M = -11 / 200) :
    p.M + p.C * p.Q = 0 ∧ eqThree p = (79 / 200, 99 / 200) := by
  refine ⟨by rw [hM, hC, hQ]; norm_num, ?_⟩
  ext <;> simp [eqThree_def, hM, hC, hQ] <;> norm_num

/-- Benchmark 4 (`(Q, C, M) = (0.55, 0.1, -0.1)`, weak Allee `u₁ < 0` regime):
`M + C Q = -0.045 < 0`, `Δ = 0.3025 = (0.55)²`, and `P₂ = (0.45, 0.55)` (`u₂ = 0.45`). -/
theorem benchmark_weakAllee_P4_roots {p : Params}
    (hQ : p.Q = 11 / 20) (hC : p.C = 1 / 10) (hM : p.M = -1 / 10) :
    p.M + p.C * p.Q = -9 / 200 ∧ discriminant p = 121 / 400 ∧
      rootTwo p = 9 / 20 ∧ eqTwo p = (9 / 20, 11 / 20) := by
  have hΔ : discriminant p = 121 / 400 := by
    simp only [discriminant_def, hQ, hC, hM]; norm_num
  have hsqrt : Real.sqrt (discriminant p) = 11 / 20 := by
    rw [hΔ, show (121 / 400 : ℝ) = (11 / 20) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hu2 : rootTwo p = 9 / 20 := by
    simp only [rootTwo_def, hsqrt, hM, hQ]; norm_num
  refine ⟨by rw [hM, hC, hQ]; norm_num, hΔ, hu2, ?_⟩
  rw [eqTwo_def, hu2, hC]
  norm_num

end Papers.arxiv_1901_01118
