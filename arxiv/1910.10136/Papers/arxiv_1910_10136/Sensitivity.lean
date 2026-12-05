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

/-!
# Metric Adjacency, Differential Privacy Primitives, and Global Sensitivity Bounds

Formalization of Section III ("Differential Privacy for OPF") and Section IV-A Proposition 1 of
Vladimir Dvorkin, Pascal Van Hentenryck, Jalal Kazempour, and Pierre Pinson, *Differentially
Private Distributed Optimal Power Flow* (`arXiv:1910.10136v1`), proved under standard Lean axioms.

## Main declarations

- **Metric adjacency and local vs. global sensitivity**: `opfLoadAdj_symm`, `opfLoadAdj_refl`,
  `opfLoadAdj_mono`, `opfLoadAdj_imp_l1Adj`, `exists_opfLoadL1Adj_and_not_opfLoadAdj`,
  `opfLocalSensitivity_le_globalSensitivity`.
- **Topology dependence of local sensitivity**: `threeBusRemarkNetwork`,
  `remark_local_sensitivity_topology_dependence`.
- **Differential privacy mechanisms and composition**: `opf_laplaceMechanism_scalar_isRelationDP`,
  `opf_laplaceMechanism_vector_isRelationDP`, `opf_sequentialComposition_isRelationDP`.
- **Global sensitivity bounds and counterexamples**: `twoBus_zonalSubproblemQuery_lipschitz`,
  `prop_global_sensitivity_twoBus_repaired`, `prop_global_sensitivity_general_bound`,
  `threeBus_globalSensitivity_uniform_bound`, `twoBusLowSusceptanceNetwork`,
  `counterexample_prop_global_sensitivity_twoBus`, `fourBusRingNetwork`, `fourBusPartition`,
  `counterexample_prop_global_sensitivity_fourBus`.

## Source correspondence

- Section III Definitions 1–3 and Eq. (3) (`root.tex` lines 367–405): `opfLoadAdj_symm`,
  `opfLoadAdj_refl`, `opfLoadAdj_mono`, `opfLoadAdj_imp_l1Adj`,
  `exists_opfLoadL1Adj_and_not_opfLoadAdj`, `opfLocalSensitivity_le_globalSensitivity`.
- Section III Remark 1 (`root.tex` lines 407–411):
  `remark_local_sensitivity_topology_dependence`.
- Section III Theorem 1 (Laplace mechanism, `root.tex` lines 419–425):
  `opf_laplaceMechanism_scalar_isRelationDP`, `opf_laplaceMechanism_vector_isRelationDP`.
- Section III Theorem 2 (Sequential composition, `root.tex` lines 435–441):
  `opf_sequentialComposition_isRelationDP`.
- Section IV-A Proposition 1 (`root.tex` lines 478–502): repaired two-bus bound
  `prop_global_sensitivity_twoBus_repaired`, general uniform bound
  `prop_global_sensitivity_general_bound`, concrete instantiation
  `threeBus_globalSensitivity_uniform_bound`, and counterexamples
  `counterexample_prop_global_sensitivity_twoBus` and
  `counterexample_prop_global_sensitivity_fourBus`.

## Implementation notes

Proposition 1 (`root.tex` lines 478–502) states that the global sensitivity of the zonal ADMM
sub-problem is upper-bounded by $\max_{D_z \in \mathcal{D}_z} \max_{i \in R_z} d_i$ without
restricting line susceptances $\beta_\ell$ or the number of boundary nodes $|M_z|$. This module
proves two counterexamples under `BaseAssumption`:
- `counterexample_prop_global_sensitivity_twoBus` on a two-bus network with $\beta_0 = 1/4 < 1$;
- `counterexample_prop_global_sensitivity_fourBus` on a four-bus ring network with $\beta_\ell = 2
  > 1$ on every line, where multiple boundary nodes accumulate $\ell_1$ sensitivity exceeding
  $\max d_i$.
See `README.md` (`## Formalization Notes`) for full context and amended bounds.
-/

@[expose] public section

namespace Papers.arxiv_1910_10136

open Matrix InformationTheory ProbabilityTheory

/-! ### 1. Metric Adjacency and Sensitivity Calculus -/

section AdjacencyAndSensitivity
variable {V E Z : Type*} [Fintype V] [DecidableEq Z]

/-- Symmetry of single-bus `α`-adjacency `opfLoadAdj`. -/
theorem opfLoadAdj_symm {part : ZonalPartition V Z} {z : Z} {α : ℝ}
    {d_z d'_z : ↥(part.domesticNodes z) → ℝ} (h : opfLoadAdj part z α d_z d'_z) :
    opfLoadAdj part z α d'_z d_z :=
  (opfLoadAdj_iff part z α d'_z d_z).mpr ((opfLoadAdj_iff part z α d_z d'_z).mp h).symm

/-- Reflexivity of `opfLoadAdj` whenever zone `z` has at least one domestic bus and `0 ≤ α`. -/
theorem opfLoadAdj_refl {part : ZonalPartition V Z} {z : Z} {α : ℝ}
    (hne : (part.domesticNodes z).Nonempty) (hα : 0 ≤ α) (d_z : ↥(part.domesticNodes z) → ℝ) :
    opfLoadAdj part z α d_z d_z := by
  obtain ⟨i₀, hi₀⟩ := hne
  exact (opfLoadAdj_iff part z α d_z d_z).mpr ⟨⟨i₀, hi₀⟩, by simpa using hα, fun _ _ ↦ rfl⟩

/-- Monotonicity of `opfLoadAdj` in the load perturbation radius `α`. -/
theorem opfLoadAdj_mono {part : ZonalPartition V Z} {z : Z} {α₁ α₂ : ℝ}
    {d_z d'_z : ↥(part.domesticNodes z) → ℝ} (h : opfLoadAdj part z α₁ d_z d'_z)
    (hα : α₁ ≤ α₂) : opfLoadAdj part z α₂ d_z d'_z :=
  (opfLoadAdj_iff part z α₂ d_z d'_z).mpr (((opfLoadAdj_iff part z α₁ d_z d'_z).mp h).mono hα)

/-- Single-bus `α`-adjacency implies `ℓ₁`-ball `α`-adjacency `opfLoadL1Adj`. -/
theorem opfLoadAdj_imp_l1Adj {part : ZonalPartition V Z} {z : Z} {α : ℝ}
    {d_z d'_z : ↥(part.domesticNodes z) → ℝ} (h : opfLoadAdj part z α d_z d'_z) :
    opfLoadL1Adj part z α d_z d'_z :=
  (opfLoadL1Adj_iff part z α d_z d'_z).mpr ((opfLoadAdj_iff part z α d_z d'_z).mp h).l1BallAdj

/-- On `threeBusPartition` Zone `1` (domestic buses `{1, 2}`), for every `α > 0` there exist
`ℓ₁`-ball `α`-adjacent load vectors that are not single-bus `α`-adjacent. -/
theorem exists_opfLoadL1Adj_and_not_opfLoadAdj {α : ℝ} (hα : 0 < α) :
    ∃ d₁ d'₁ : ↥(threeBusPartition.domesticNodes 1) → ℝ,
      opfLoadL1Adj threeBusPartition 1 α d₁ d'₁ ∧ ¬ opfLoadAdj threeBusPartition 1 α d₁ d'₁ := by
  have h1 : (1 : Fin 3) ∈ threeBusPartition.domesticNodes 1 := by simp
  have h2 : (2 : Fin 3) ∈ threeBusPartition.domesticNodes 1 := by simp
  have huniv : (Finset.univ : Finset ↥(threeBusPartition.domesticNodes 1)) =
      {⟨1, h1⟩, ⟨2, h2⟩} := by
    ext ⟨v, hv⟩
    match v, hv with
    | 0, hv => simp at hv
    | 1, _ => simp
    | 2, _ => simp
  refine ⟨fun _ ↦ α / 2, 0, ?_, ?_⟩
  · rw [opfLoadL1Adj_iff, l1BallAdj_iff, vecL1Dist_def, huniv, Finset.sum_pair (by simp)]
    simp [abs_of_pos (half_pos hα)]
  · rw [opfLoadAdj_iff, coordAlphaAdj_iff]
    rintro ⟨⟨v, hv⟩, _, hoff⟩
    match v, hv with
    | 0, hv => simp at hv
    | 1, _ => have hEq := hoff ⟨2, h2⟩ (by simp); simp only [Pi.zero_apply] at hEq; linarith
    | 2, _ => have hEq := hoff ⟨1, h1⟩ (by simp); simp only [Pi.zero_apply] at hEq; linarith

/-- Local query sensitivity never exceeds global query sensitivity at any `d_z ∈ U`. -/
theorem opfLocalSensitivity_le_globalSensitivity [Fintype E] [Fintype Z] [DecidableEq V]
    (net : DCOPFNetwork V E) (part : ZonalPartition V Z) (z : Z)
    (U : Set (↥(part.domesticNodes z) → ℝ)) (α : ℝ)
    (q : (↥(part.domesticNodes z) → ℝ) → (↥(boundaryNodes net part z) → ℝ))
    {d_z : ↥(part.domesticNodes z) → ℝ} (hd : d_z ∈ U)
    (hne : (localL1SensitivitySet U (opfLoadAdj part z α) q d_z).Nonempty)
    (hBdd : BddAbove (globalL1SensitivitySet U (opfLoadAdj part z α) q)) :
    opfLocalSensitivity net part z U α q d_z ≤ opfGlobalSensitivity net part z U α q := by
  rw [opfLocalSensitivity_def, opfGlobalSensitivity_def]
  exact localL1Sensitivity_le_globalL1Sensitivity hd hne hBdd

end AdjacencyAndSensitivity

/-! ### 2. Topology Dependence of Local Sensitivity -/

section RemarkTopologyDependence

/-- Three-bus path `0 - 1 - 2` with symmetric bus costs (`c₂ = 100`, `c₁ = 0`), symmetric
generation limits `[0, 10]`, tie-line `(0, 1)` capacity `5 / 2`, and congested internal line
`(1, 2)` capacity `1 / 10`. -/
noncomputable def threeBusRemarkNetwork : DCOPFNetwork (Fin 3) (Fin 2) :=
  { s := fun ℓ ↦ if ℓ = 0 then 0 else 1,
    r := fun ℓ ↦ if ℓ = 0 then 1 else 2,
    β := fun _ ↦ 10,
    fMax := fun ℓ ↦ if ℓ = 0 then 5 / 2 else 1 / 10,
    pMin := fun _ ↦ 0,
    pMax := fun _ ↦ 10,
    c₂ := fun _ ↦ 100,
    c₁ := fun _ ↦ 0 }

private lemma tb_dom1 : (1 : Fin 3) ∈ threeBusPartition.domesticNodes 1 := by simp

private lemma tb_dom2 : (2 : Fin 3) ∈ threeBusPartition.domesticNodes 1 := by simp

private lemma extendedNodes_threeBusRemark (z : Fin 2) :
    extendedNodes threeBusRemarkNetwork threeBusPartition z =
      if z = 0 then {0, 1} else Finset.univ := by
  ext i
  fin_cases z <;> fin_cases i <;>
    simp [mem_extendedNodes_iff, threeBusRemarkNetwork]

private lemma boundaryNodes_threeBusRemark (z : Fin 2) :
    boundaryNodes threeBusRemarkNetwork threeBusPartition z = {0, 1} := by
  ext i
  fin_cases z <;> fin_cases i <;>
    simp [mem_boundaryNodes_iff, extendedNodes_threeBusRemark]

private lemma tb_ext1 (i : Fin 3) :
    i ∈ extendedNodes threeBusRemarkNetwork threeBusPartition 1 := by
  rw [extendedNodes_threeBusRemark]; simp

private lemma tb_bnd1_0 :
    (0 : Fin 3) ∈ boundaryNodes threeBusRemarkNetwork threeBusPartition 1 := by
  rw [boundaryNodes_threeBusRemark]; simp

private lemma tb_bnd1_1 :
    (1 : Fin 3) ∈ boundaryNodes threeBusRemarkNetwork threeBusPartition 1 := by
  rw [boundaryNodes_threeBusRemark]; simp

private lemma tb_busMatrix :
    threeBusRemarkNetwork.busMatrix 1 0 = -10 ∧ threeBusRemarkNetwork.busMatrix 1 1 = 20 ∧
      threeBusRemarkNetwork.busMatrix 1 2 = -10 ∧ threeBusRemarkNetwork.busMatrix 2 0 = 0 ∧
      threeBusRemarkNetwork.busMatrix 2 1 = -10 ∧ threeBusRemarkNetwork.busMatrix 2 2 = 10 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [threeBusRemarkNetwork.busMatrix_apply, Fin.sum_univ_two]
     simp [threeBusRemarkNetwork])
  norm_num

private lemma isCompact_zonalGrounded_threeBusRemark (z : Fin 2)
    (d_z : ↥(threeBusPartition.domesticNodes z) → ℝ) :
    IsCompact (zonalGroundedFeasibleSet threeBusRemarkNetwork threeBusPartition 0 z d_z) := by
  refine isCompact_zonalGrounded_of_angle_bdd 1 fun ⟨_, θ_z⟩ ⟨⟨_, hf_z, _⟩, href⟩ ⟨v, hv⟩ ↦ ?_
  have h0 : (0 : Fin 3) ∈ extendedNodes threeBusRemarkNetwork threeBusPartition z := by
    rw [extendedNodes_threeBusRemark]; fin_cases z <;> simp
  have h1 : (1 : Fin 3) ∈ extendedNodes threeBusRemarkNetwork threeBusPartition z := by
    rw [extendedNodes_threeBusRemark]; fin_cases z <;> simp
  have hθ0 : θ_z ⟨0, h0⟩ = 0 := href h0
  have hf0 := hf_z 0
    (by fin_cases z <;> simp [mem_zoneLines_iff, threeBusRemarkNetwork])
  change (-(5 / 2) : ℝ) ≤ 10 * (θ_z ⟨0, h0⟩ - θ_z ⟨1, h1⟩) ∧
    10 * (θ_z ⟨0, h0⟩ - θ_z ⟨1, h1⟩) ≤ 5 / 2 at hf0
  rw [hθ0] at hf0
  match v, hv with
  | 0, _ => change (-1 : ℝ) ≤ θ_z ⟨0, h0⟩ ∧ θ_z ⟨0, h0⟩ ≤ 1; rw [hθ0]; norm_num
  | 1, _ => change (-1 : ℝ) ≤ θ_z ⟨1, h1⟩ ∧ θ_z ⟨1, h1⟩ ≤ 1; exact ⟨by linarith, by linarith⟩
  | 2, hv =>
    match z, hv with
    | 0, hv => rw [extendedNodes_threeBusRemark] at hv; simp at hv
    | 1, hv =>
      have hf1 := hf_z 1 (by simp [mem_zoneLines_iff, threeBusRemarkNetwork])
      change (-(1 / 10) : ℝ) ≤ 10 * (θ_z ⟨1, h1⟩ - θ_z ⟨2, hv⟩) ∧
        10 * (θ_z ⟨1, h1⟩ - θ_z ⟨2, hv⟩) ≤ 1 / 10 at hf1
      change (-1 : ℝ) ≤ θ_z ⟨2, hv⟩ ∧ θ_z ⟨2, hv⟩ ≤ 1; exact ⟨by linarith, by linarith⟩

private lemma baseAssumption_threeBusRemark {d : Fin 3 → ℝ}
    (hd : ∀ i : Fin 3, 0 < d i ∧ d i < 10) :
    BaseAssumption threeBusRemarkNetwork threeBusPartition 0 d := by
  have hbus : ∀ i : Fin 3, ∃ j : Fin 3, threeBusRemarkNetwork.busMatrix i j ≠ 0 := fun i ↦
    ⟨i, by rw [threeBusRemarkNetwork.busMatrix_apply, Fin.sum_univ_two]
           fin_cases i <;> simp [threeBusRemarkNetwork]⟩
  have hint : (interior (threeBusRemarkNetwork.reducedCentralFeasibleSet 0 d)).Nonempty :=
    (threeBusRemarkNetwork.interior_reducedCentralFeasibleSet_nonempty_iff_slater 0 d
      (fun _ ↦ by simp [threeBusRemarkNetwork])
      (fun ℓ ↦ by fin_cases ℓ <;> simp [threeBusRemarkNetwork]) hbus).mpr
      ⟨d, 0, ⟨fun i ↦ ⟨(hd i).1.le, (hd i).2.le⟩,
        fun ℓ ↦ by fin_cases ℓ <;> simp [threeBusRemarkNetwork]; norm_num,
        fun _ ↦ by simp [mulVec_zero]⟩,
        fun i ↦ by simpa [threeBusRemarkNetwork] using hd i,
        fun ℓ ↦ by fin_cases ℓ <;> simp [threeBusRemarkNetwork]⟩
  exact
    { c₂_pos := fun _ ↦ by simp [threeBusRemarkNetwork],
      c₁_nonneg := fun _ ↦ by simp [threeBusRemarkNetwork],
      pMin_nonneg := fun _ ↦ by simp [threeBusRemarkNetwork],
      zonal_compact := fun z ↦ isCompact_zonalGrounded_threeBusRemark z _,
      zonal_convex := fun z ↦
        convex_zonalGroundedFeasibleSet threeBusRemarkNetwork threeBusPartition 0 z _,
      reduced_interior_nonempty := hint }

private lemma threeBusRemark_zone1_equations {d₁ : ↥(threeBusPartition.domesticNodes 1) → ℝ}
    {x : (↥(threeBusPartition.domesticNodes 1) → ℝ) ×
      (↥(extendedNodes threeBusRemarkNetwork threeBusPartition 1) → ℝ)}
    (hx : x ∈ zonalGroundedFeasibleSet threeBusRemarkNetwork threeBusPartition 0 1 d₁) :
    x.2 ⟨0, tb_ext1 0⟩ = 0 ∧
      20 * x.2 ⟨1, tb_ext1 1⟩ - 10 * x.2 ⟨2, tb_ext1 2⟩ = x.1 ⟨1, tb_dom1⟩ - d₁ ⟨1, tb_dom1⟩ ∧
      -10 * x.2 ⟨1, tb_ext1 1⟩ + 10 * x.2 ⟨2, tb_ext1 2⟩ = x.1 ⟨2, tb_dom2⟩ - d₁ ⟨2, tb_dom2⟩ ∧
      (-(5 / 2) : ℝ) ≤ -10 * x.2 ⟨1, tb_ext1 1⟩ ∧ -10 * x.2 ⟨1, tb_ext1 1⟩ ≤ 5 / 2 ∧
      (-(1 / 10) : ℝ) ≤ 10 * (x.2 ⟨1, tb_ext1 1⟩ - x.2 ⟨2, tb_ext1 2⟩) ∧
      10 * (x.2 ⟨1, tb_ext1 1⟩ - x.2 ⟨2, tb_ext1 2⟩) ≤ 1 / 10 := by
  have hθ0 : x.2 ⟨0, tb_ext1 0⟩ = 0 := hx.2 (tb_ext1 0)
  have hext_u : (Finset.univ : Finset ↥(extendedNodes threeBusRemarkNetwork threeBusPartition 1)) =
      {⟨0, tb_ext1 0⟩, ⟨1, tb_ext1 1⟩, ⟨2, tb_ext1 2⟩} := by
    ext ⟨v, hv⟩; match v with | 0 => simp | 1 => simp | 2 => simp
  have hbal1 := hx.1.2.2 ⟨1, tb_dom1⟩
  have hbal2 := hx.1.2.2 ⟨2, tb_dom2⟩
  rw [hext_u, Finset.sum_insert (by simp), Finset.sum_pair (by simp)] at hbal1 hbal2
  have hB := tb_busMatrix
  have hf0 := hx.1.2.1 0 (by simp [mem_zoneLines_iff, threeBusRemarkNetwork])
  have hf1 := hx.1.2.1 1 (by simp [mem_zoneLines_iff, threeBusRemarkNetwork])
  change (-(5 / 2) : ℝ) ≤ 10 * (x.2 ⟨0, tb_ext1 0⟩ - x.2 ⟨1, tb_ext1 1⟩) ∧
    10 * (x.2 ⟨0, tb_ext1 0⟩ - x.2 ⟨1, tb_ext1 1⟩) ≤ 5 / 2 at hf0
  change (-(1 / 10) : ℝ) ≤ 10 * (x.2 ⟨1, tb_ext1 1⟩ - x.2 ⟨2, tb_ext1 2⟩) ∧
    10 * (x.2 ⟨1, tb_ext1 1⟩ - x.2 ⟨2, tb_ext1 2⟩) ≤ 1 / 10 at hf1
  rw [hθ0] at hbal1 hbal2 hf0
  rw [hB.1, hB.2.1, hB.2.2.1] at hbal1
  rw [hB.2.2.2.1, hB.2.2.2.2.1, hB.2.2.2.2.2] at hbal2
  exact ⟨hθ0, by linarith, by linarith, by linarith [hf0.1], by linarith [hf0.2], hf1.1, hf1.2⟩

private lemma threeBusRemark_obj_eval {d₁ : ↥(threeBusPartition.domesticNodes 1) → ℝ}
    {x : (↥(threeBusPartition.domesticNodes 1) → ℝ) ×
      (↥(extendedNodes threeBusRemarkNetwork threeBusPartition 1) → ℝ)}
    (hx : x ∈ zonalGroundedFeasibleSet threeBusRemarkNetwork threeBusPartition 0 1 d₁) :
    zonalSubproblemObj threeBusRemarkNetwork threeBusPartition 1 1 0 0 x =
      100 * (x.1 ⟨1, tb_dom1⟩) ^ 2 + 100 * (x.1 ⟨2, tb_dom2⟩) ^ 2 +
        (1 / 2) * (x.2 ⟨1, tb_ext1 1⟩) ^ 2 := by
  have hdom_u : (Finset.univ : Finset ↥(threeBusPartition.domesticNodes 1)) =
      {⟨1, tb_dom1⟩, ⟨2, tb_dom2⟩} := by
    ext ⟨v, hv⟩
    match v, hv with
    | 0, hv => simp at hv
    | 1, _ => simp
    | 2, _ => simp
  have hbnd_u : (Finset.univ : Finset ↥(boundaryNodes threeBusRemarkNetwork threeBusPartition 1)) =
      {⟨0, tb_bnd1_0⟩, ⟨1, tb_bnd1_1⟩} := by
    ext ⟨v, hv⟩
    rw [boundaryNodes_threeBusRemark] at hv
    match v, hv with | 0, _ => simp | 1, _ => simp | 2, hv => simp at hv
  rw [zonalSubproblemObj_def, zonalLagrangian_def, zonalCost_def, hdom_u, hbnd_u,
    Finset.sum_pair (by simp), Finset.sum_pair (by simp), Finset.sum_pair (by simp)]
  simp only [Pi.zero_apply, zero_mul, add_zero, zero_sub, neg_sq, restrictToBoundary_apply]
  rw [hx.2 (boundaryNodes_subset_extendedNodes threeBusRemarkNetwork threeBusPartition 1 tb_bnd1_0)]
  change (100 * (x.1 ⟨1, tb_dom1⟩) ^ 2 + 0 * x.1 ⟨1, tb_dom1⟩ +
      (100 * (x.1 ⟨2, tb_dom2⟩) ^ 2 + 0 * x.1 ⟨2, tb_dom2⟩)) +
    1 / 2 * (0 ^ 2 + (x.2 ⟨1, tb_ext1 1⟩) ^ 2) = _
  ring

private lemma threeBusRemark_cand_mem {d₁ : ↥(threeBusPartition.domesticNodes 1) → ℝ}
    {p1 p2 t1 t2 : ℝ} (hp1 : 0 ≤ p1 ∧ p1 ≤ 10) (hp2 : 0 ≤ p2 ∧ p2 ≤ 10)
    (hf0 : -(5 / 2) ≤ -10 * t1 ∧ -10 * t1 ≤ 5 / 2)
    (hf1 : -(1 / 10) ≤ 10 * (t1 - t2) ∧ 10 * (t1 - t2) ≤ 1 / 10)
    (hb1 : 20 * t1 - 10 * t2 = p1 - d₁ ⟨1, tb_dom1⟩)
    (hb2 : -10 * t1 + 10 * t2 = p2 - d₁ ⟨2, tb_dom2⟩) :
    ((fun i : ↥(threeBusPartition.domesticNodes 1) ↦ if i.1 = 1 then p1 else p2),
     (fun m : ↥(extendedNodes threeBusRemarkNetwork threeBusPartition 1) ↦
        if m.1 = 0 then 0 else if m.1 = 1 then t1 else t2)) ∈
      zonalGroundedFeasibleSet threeBusRemarkNetwork threeBusPartition 0 1 d₁ := by
  have hext_u : (Finset.univ : Finset ↥(extendedNodes threeBusRemarkNetwork threeBusPartition 1)) =
      {⟨0, tb_ext1 0⟩, ⟨1, tb_ext1 1⟩, ⟨2, tb_ext1 2⟩} := by
    ext ⟨v, hv⟩; match v with | 0 => simp | 1 => simp | 2 => simp
  have hB := tb_busMatrix
  refine ⟨⟨fun ⟨v, hv⟩ ↦ ?_, fun ℓ _ ↦ ?_, fun ⟨v, hv⟩ ↦ ?_⟩, fun _ ↦ by simp⟩
  · match v, hv with
    | 0, hv => simp at hv
    | 1, _ => simpa [threeBusRemarkNetwork] using hp1
    | 2, _ => simpa [threeBusRemarkNetwork] using hp2
  · match ℓ with
    | 0 =>
      change -(5 / 2) ≤ 10 * (0 - t1) ∧ 10 * (0 - t1) ≤ 5 / 2
      exact ⟨by linarith [hf0.1], by linarith [hf0.2]⟩
    | 1 =>
      change -(1 / 10) ≤ 10 * (t1 - t2) ∧ 10 * (t1 - t2) ≤ 1 / 10
      exact hf1
  · rw [hext_u, Finset.sum_insert (by simp), Finset.sum_pair (by simp)]
    match v, hv with
    | 0, hv => simp at hv
    | 1, _ =>
      simp only [↓reduceIte, show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide,
        show (2 : Fin 3) ≠ 1 by decide]
      rw [hB.1, hB.2.1, hB.2.2.1]; linarith
    | 2, _ =>
      simp only [↓reduceIte, show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide,
        show (2 : Fin 3) ≠ 1 by decide]
      rw [hB.2.2.2.1, hB.2.2.2.2.1, hB.2.2.2.2.2]; linarith

private lemma threeBusRemark_theta1_saturated {d₁ : ↥(threeBusPartition.domesticNodes 1) → ℝ}
    (hd1 : 4 ≤ d₁ ⟨1, tb_dom1⟩ ∧ d₁ ⟨1, tb_dom1⟩ ≤ 6)
    (hd2 : 1 ≤ d₁ ⟨2, tb_dom2⟩ ∧ d₁ ⟨2, tb_dom2⟩ ≤ 6) :
    zonalSubproblemQuery threeBusRemarkNetwork threeBusPartition 0 1 1 0 0 d₁ ⟨0, tb_bnd1_0⟩ = 0 ∧
    zonalSubproblemQuery threeBusRemarkNetwork threeBusPartition 0 1 1 0 0 d₁ ⟨1, tb_bnd1_1⟩ =
      -(1 / 4) := by
  have hne : (zonalGroundedFeasibleSet threeBusRemarkNetwork threeBusPartition 0 1 d₁).Nonempty :=
    ⟨_, threeBusRemark_cand_mem (p1 := d₁ ⟨1, tb_dom1⟩) (p2 := d₁ ⟨2, tb_dom2⟩) (t1 := 0) (t2 := 0)
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by norm_num) (by norm_num)
      (by ring) (by ring)⟩
  obtain ⟨xStar, hxStar, hmin, hq⟩ := exists_minimizer_zonalSubproblemQuery
    (net := threeBusRemarkNetwork) (part := threeBusPartition) (ref := 0) (z := 1) (ρ := 1) 0 0
    (isCompact_zonalGrounded_threeBusRemark 1 d₁) hne
    (fun _ ↦ by simp [threeBusRemarkNetwork]) (by norm_num)
  obtain ⟨hθ0, hbal1, hbal2, _, hf0u, hf1l, hf1u⟩ := threeBusRemark_zone1_equations hxStar
  set f := 10 * (xStar.2 ⟨1, tb_ext1 1⟩ - xStar.2 ⟨2, tb_ext1 2⟩) with hf_def
  set p1' := d₁ ⟨1, tb_dom1⟩ + f - 5 / 2 with hp1'_def
  have hcand_mem := threeBusRemark_cand_mem (d₁ := d₁) (p1 := p1') (p2 := xStar.1 ⟨2, tb_dom2⟩)
    (t1 := -(1 / 4)) (t2 := -(1 / 4) - f / 10)
    ⟨by linarith, by linarith⟩
    (by simpa [threeBusRemarkNetwork] using hxStar.1.1 ⟨2, tb_dom2⟩)
    (by norm_num) ⟨by linarith, by linarith⟩ (by linarith) (by linarith)
  have hle : zonalSubproblemObj threeBusRemarkNetwork threeBusPartition 1 1 0 0 xStar ≤
      zonalSubproblemObj threeBusRemarkNetwork threeBusPartition 1 1 0 0 _ := hmin hcand_mem
  rw [threeBusRemark_obj_eval hxStar, threeBusRemark_obj_eval hcand_mem] at hle
  simp only [↓reduceIte, show (2 : Fin 3) ≠ 1 by decide, show (1 : Fin 3) ≠ 0 by decide] at hle
  set t := xStar.2 ⟨1, tb_ext1 1⟩ + 1 / 4 with ht_def
  have ht_nn : 0 ≤ t := by linarith
  have hp1_rel : xStar.1 ⟨1, tb_dom1⟩ = p1' + 10 * t := by linarith
  have hpos_coeff : 1 ≤ p1' := by linarith
  have hdiff : (100 * (xStar.1 ⟨1, tb_dom1⟩) ^ 2 + (1 / 2) * (xStar.2 ⟨1, tb_ext1 1⟩) ^ 2) -
      (100 * p1' ^ 2 + (1 / 2) * (-(1 / 4) : ℝ) ^ 2) =
      (2000 * p1' - 1 / 4) * t + (10000 + 1 / 2) * t ^ 2 := by
    rw [hp1_rel, show xStar.2 ⟨1, tb_ext1 1⟩ = -(1 / 4) + t by linarith]; ring
  have ht0 : t = 0 := by nlinarith
  have hθ1 : xStar.2 ⟨1, tb_ext1 1⟩ = -(1 / 4) := by linarith
  exact ⟨by rw [← hq, restrictToBoundary_apply]; exact hθ0,
    by rw [← hq, restrictToBoundary_apply]; exact hθ1⟩

private lemma threeBusRemark_theta1_unsaturated {d₁ : ↥(threeBusPartition.domesticNodes 1) → ℝ}
    (hd1 : 1 ≤ d₁ ⟨1, tb_dom1⟩ ∧ d₁ ⟨1, tb_dom1⟩ ≤ 2)
    (hd2 : 1 ≤ d₁ ⟨2, tb_dom2⟩ ∧ d₁ ⟨2, tb_dom2⟩ ≤ 6) :
    zonalSubproblemQuery threeBusRemarkNetwork threeBusPartition 0 1 1 0 0 d₁ ⟨0, tb_bnd1_0⟩ = 0 ∧
    -(d₁ ⟨1, tb_dom1⟩ / 10) - 1 / 50 ≤
      zonalSubproblemQuery threeBusRemarkNetwork threeBusPartition 0 1 1 0 0 d₁ ⟨1, tb_bnd1_1⟩ ∧
    zonalSubproblemQuery threeBusRemarkNetwork threeBusPartition 0 1 1 0 0 d₁ ⟨1, tb_bnd1_1⟩ ≤
      -(d₁ ⟨1, tb_dom1⟩ / 10) + 1 / 50 := by
  have hne : (zonalGroundedFeasibleSet threeBusRemarkNetwork threeBusPartition 0 1 d₁).Nonempty :=
    ⟨_, threeBusRemark_cand_mem (p1 := d₁ ⟨1, tb_dom1⟩) (p2 := d₁ ⟨2, tb_dom2⟩) (t1 := 0) (t2 := 0)
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by norm_num) (by norm_num)
      (by ring) (by ring)⟩
  obtain ⟨xStar, hxStar, hmin, hq⟩ := exists_minimizer_zonalSubproblemQuery
    (net := threeBusRemarkNetwork) (part := threeBusPartition) (ref := 0) (z := 1) (ρ := 1) 0 0
    (isCompact_zonalGrounded_threeBusRemark 1 d₁) hne
    (fun _ ↦ by simp [threeBusRemarkNetwork]) (by norm_num)
  obtain ⟨hθ0, hbal1, hbal2, _, _, hf1l, hf1u⟩ := threeBusRemark_zone1_equations hxStar
  set f := 10 * (xStar.2 ⟨1, tb_ext1 1⟩ - xStar.2 ⟨2, tb_ext1 2⟩)
  set dVal := d₁ ⟨1, tb_dom1⟩
  have hcand_mem := threeBusRemark_cand_mem (d₁ := d₁) (p1 := 0) (p2 := xStar.1 ⟨2, tb_dom2⟩)
    (t1 := -(dVal + f) / 10) (t2 := -(dVal + f) / 10 - f / 10)
    (by norm_num) (by simpa [threeBusRemarkNetwork] using hxStar.1.1 ⟨2, tb_dom2⟩)
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by linarith)
  have hle : zonalSubproblemObj threeBusRemarkNetwork threeBusPartition 1 1 0 0 xStar ≤
      zonalSubproblemObj threeBusRemarkNetwork threeBusPartition 1 1 0 0 _ := hmin hcand_mem
  rw [threeBusRemark_obj_eval hxStar, threeBusRemark_obj_eval hcand_mem] at hle
  simp only [↓reduceIte, show (2 : Fin 3) ≠ 1 by decide, show (1 : Fin 3) ≠ 0 by decide] at hle
  have hp1_sq : (xStar.1 ⟨1, tb_dom1⟩) ^ 2 ≤ (1 / 20) ^ 2 := by
    have hbound : 100 * (xStar.1 ⟨1, tb_dom1⟩) ^ 2 ≤ (1 / 2) * (-(dVal + f) / 10) ^ 2 := by
      nlinarith [sq_nonneg (xStar.2 ⟨1, tb_ext1 1⟩)]
    have hdf : 0 ≤ dVal + f ∧ dVal + f ≤ 5 / 2 := ⟨by linarith, by linarith⟩
    nlinarith
  have hp1_nn : 0 ≤ xStar.1 ⟨1, tb_dom1⟩ := by
    simpa [threeBusRemarkNetwork] using (hxStar.1.1 ⟨1, tb_dom1⟩).1
  have hp1_ub : xStar.1 ⟨1, tb_dom1⟩ ≤ 1 / 20 := by nlinarith
  have hbal : 10 * xStar.2 ⟨1, tb_ext1 1⟩ + f = xStar.1 ⟨1, tb_dom1⟩ - dVal := by linarith
  exact ⟨by rw [← hq, restrictToBoundary_apply]; exact hθ0,
    by rw [← hq, restrictToBoundary_apply]; linarith,
    by rw [← hq, restrictToBoundary_apply]; linarith⟩

/-- Topology dependence of local sensitivity: on `threeBusRemarkNetwork` with symmetric box
universe `U = [1, 6] × [1, 6]`, swapping the same load magnitudes `{1, 5}` between boundary bus
`1 ∈ M_1` and interior bus `2 ∉ M_1` strictly changes `opfLocalSensitivity` (from `0` at `(5, 1)`
to at least `3 / 50` at `(1, 5)`), and a unit perturbation at boundary bus `1` alters the query
strictly more than a unit perturbation at interior bus `2`. -/
theorem remark_local_sensitivity_topology_dependence :
    let U : Set (↥(threeBusPartition.domesticNodes 1) → ℝ) :=
      {d₁ | ∀ i, 1 ≤ d₁ i ∧ d₁ i ≤ 6}
    let dA : ↥(threeBusPartition.domesticNodes 1) → ℝ := fun i ↦ if i.1 = 1 then 1 else 5
    let dB : ↥(threeBusPartition.domesticNodes 1) → ℝ := fun i ↦ if i.1 = 1 then 5 else 1
    let dBnd : ↥(threeBusPartition.domesticNodes 1) → ℝ := fun i ↦ if i.1 = 1 then 2 else 5
    let dInt : ↥(threeBusPartition.domesticNodes 1) → ℝ := fun i ↦ if i.1 = 1 then 1 else 6
    let Q := zonalSubproblemQuery threeBusRemarkNetwork threeBusPartition 0 1 1 0 0
    BaseAssumption threeBusRemarkNetwork threeBusPartition 0 ![5, 1, 5] ∧
    BaseAssumption threeBusRemarkNetwork threeBusPartition 0 ![5, 5, 1] ∧
    dA ∈ U ∧ dB ∈ U ∧ dBnd ∈ U ∧ dInt ∈ U ∧
    opfLoadAdj threeBusPartition 1 1 dA dBnd ∧
    opfLoadAdj threeBusPartition 1 1 dA dInt ∧
    opfLocalSensitivity threeBusRemarkNetwork threeBusPartition 1 U 1 Q dB = 0 ∧
    3 / 50 ≤ opfLocalSensitivity threeBusRemarkNetwork threeBusPartition 1 U 1 Q dA ∧
    vecL1Dist (Q dA) (Q dInt) < vecL1Dist (Q dA) (Q dBnd) := by
  intro U dA dB dBnd dInt Q
  have hbnd_u : (Finset.univ : Finset ↥(boundaryNodes threeBusRemarkNetwork threeBusPartition 1)) =
      {⟨0, tb_bnd1_0⟩, ⟨1, tb_bnd1_1⟩} := by
    ext ⟨v, hv⟩
    rw [boundaryNodes_threeBusRemark] at hv
    match v, hv with | 0, _ => simp | 1, _ => simp | 2, hv => simp at hv
  have hBaseA : BaseAssumption threeBusRemarkNetwork threeBusPartition 0 ![5, 1, 5] :=
    baseAssumption_threeBusRemark fun i ↦ by fin_cases i <;> norm_num
  have hBaseB : BaseAssumption threeBusRemarkNetwork threeBusPartition 0 ![5, 5, 1] :=
    baseAssumption_threeBusRemark fun i ↦ by fin_cases i <;> norm_num
  have hdA_mem : dA ∈ U := fun ⟨v, hv⟩ ↦ by
    match v, hv with
    | 0, hv => simp at hv
    | 1, _ => norm_num [dA]
    | 2, _ => norm_num [dA]
  have hdB_mem : dB ∈ U := fun ⟨v, hv⟩ ↦ by
    match v, hv with
    | 0, hv => simp at hv
    | 1, _ => norm_num [dB]
    | 2, _ => norm_num [dB]
  have hdBnd_mem : dBnd ∈ U := fun ⟨v, hv⟩ ↦ by
    match v, hv with
    | 0, hv => simp at hv
    | 1, _ => norm_num [dBnd]
    | 2, _ => norm_num [dBnd]
  have hdInt_mem : dInt ∈ U := fun ⟨v, hv⟩ ↦ by
    match v, hv with
    | 0, hv => simp at hv
    | 1, _ => norm_num [dInt]
    | 2, _ => norm_num [dInt]
  have hadj_bnd : opfLoadAdj threeBusPartition 1 1 dA dBnd := by
    rw [opfLoadAdj_iff, coordAlphaAdj_iff]
    refine ⟨⟨1, tb_dom1⟩, by norm_num [dA, dBnd], fun ⟨v, hv⟩ hne ↦ ?_⟩
    match v, hv with
    | 0, hv => simp at hv
    | 1, _ => exact absurd rfl hne
    | 2, _ => simp [dA, dBnd]
  have hadj_int : opfLoadAdj threeBusPartition 1 1 dA dInt := by
    rw [opfLoadAdj_iff, coordAlphaAdj_iff]
    refine ⟨⟨2, tb_dom2⟩, by norm_num [dA, dInt], fun ⟨v, hv⟩ hne ↦ ?_⟩
    match v, hv with
    | 0, hv => simp at hv
    | 1, _ => simp [dA, dInt]
    | 2, _ => exact absurd rfl hne
  have hBdd_locA : BddAbove (localL1SensitivitySet U (opfLoadAdj threeBusPartition 1 1) Q dA) := by
    refine bddAbove_localL1SensitivitySet_of_bddAbove_global hdA_mem ?_
    refine bddAbove_globalL1SensitivitySet_of_norm_le (B := 1) fun d₁ hd₁ ⟨v, hv⟩ ↦ ?_
    have hne :
        (zonalGroundedFeasibleSet threeBusRemarkNetwork threeBusPartition 0 1 d₁).Nonempty :=
      ⟨_, threeBusRemark_cand_mem (p1 := d₁ ⟨1, tb_dom1⟩) (p2 := d₁ ⟨2, tb_dom2⟩) (t1 := 0)
        (t2 := 0) ⟨by linarith [(hd₁ ⟨1, tb_dom1⟩).1], by linarith [(hd₁ ⟨1, tb_dom1⟩).2]⟩
        ⟨by linarith [(hd₁ ⟨2, tb_dom2⟩).1], by linarith [(hd₁ ⟨2, tb_dom2⟩).2]⟩
        (by norm_num) (by norm_num) (by ring) (by ring)⟩
    obtain ⟨xStar, hxStar, _, hq⟩ := exists_minimizer_zonalSubproblemQuery
      (net := threeBusRemarkNetwork) (part := threeBusPartition) (ref := 0) (z := 1) (ρ := 1) 0 0
      (isCompact_zonalGrounded_threeBusRemark 1 d₁) hne
      (fun _ ↦ by simp [threeBusRemarkNetwork]) (by norm_num)
    obtain ⟨hθ0, _, _, hf0l, hf0u, _, _⟩ := threeBusRemark_zone1_equations hxStar
    dsimp only [Q]
    rw [← hq, restrictToBoundary_apply]
    rw [boundaryNodes_threeBusRemark] at hv
    match v, hv with
    | 0, _ => rw [hθ0, abs_zero]; norm_num
    | 1, _ => rw [abs_le]; exact ⟨by linarith, by linarith⟩
    | 2, hv => simp at hv
  have hQ_dA := threeBusRemark_theta1_unsaturated (d₁ := dA) (by norm_num [dA]) (by norm_num [dA])
  have hQ_dBnd := threeBusRemark_theta1_unsaturated (d₁ := dBnd)
    (by norm_num [dBnd]) (by norm_num [dBnd])
  have hQ_dInt := threeBusRemark_theta1_unsaturated (d₁ := dInt)
    (by norm_num [dInt]) (by norm_num [dInt])
  have hdist_bnd : 3 / 50 ≤ vecL1Dist (Q dA) (Q dBnd) := by
    rw [vecL1Dist_def, hbnd_u, Finset.sum_pair (by simp)]
    dsimp only [Q]
    rw [hQ_dA.1, hQ_dBnd.1, sub_self, abs_zero, zero_add]
    have h1 := hQ_dA.2.1
    have h2 := hQ_dBnd.2.2
    simp only [dA, dBnd, ↓reduceIte] at h1 h2
    exact le_trans (by linarith) (le_abs_self _)
  have hdist_int : vecL1Dist (Q dA) (Q dInt) ≤ 1 / 25 := by
    rw [vecL1Dist_def, hbnd_u, Finset.sum_pair (by simp)]
    dsimp only [Q]
    rw [hQ_dA.1, hQ_dInt.1, sub_self, abs_zero, zero_add, abs_le]
    have hA1 := hQ_dA.2.1
    have hA2 := hQ_dA.2.2
    have hI1 := hQ_dInt.2.1
    have hI2 := hQ_dInt.2.2
    simp only [dA, dInt, ↓reduceIte] at hA1 hA2 hI1 hI2
    exact ⟨by linarith, by linarith⟩
  have hlocA :
      3 / 50 ≤ opfLocalSensitivity threeBusRemarkNetwork threeBusPartition 1 U 1 Q dA := by
    rw [opfLocalSensitivity_def]
    exact hdist_bnd.trans (vecL1Dist_le_localL1Sensitivity hdBnd_mem hadj_bnd hBdd_locA)
  have hlocB : opfLocalSensitivity threeBusRemarkNetwork threeBusPartition 1 U 1 Q dB = 0 := by
    have hneB : (localL1SensitivitySet U (opfLoadAdj threeBusPartition 1 1) Q dB).Nonempty :=
      ⟨0, dB, hdB_mem, opfLoadAdj_refl ⟨1, tb_dom1⟩ (by norm_num) dB, vecL1Dist_self _⟩
    have hQ_dB := threeBusRemark_theta1_saturated (d₁ := dB) (by norm_num [dB]) (by norm_num [dB])
    rw [opfLocalSensitivity_def]
    refine le_antisymm ?_ (localL1Sensitivity_nonneg_of_nonempty hneB)
    refine localL1Sensitivity_le_of_forall hneB fun d' hd' hadj ↦ ?_
    have hd'1_ge : 4 ≤ d' ⟨1, tb_dom1⟩ := by
      rw [opfLoadAdj_iff, coordAlphaAdj_iff] at hadj
      rcases hadj with ⟨⟨v, hv⟩, hle, hoff⟩
      match v, hv with
      | 0, hv => simp at hv
      | 1, _ => simp only [dB, ↓reduceIte] at hle; linarith [(abs_le.mp hle).2]
      | 2, _ =>
        have heq1 := hoff ⟨1, tb_dom1⟩ (by simp)
        simp only [dB, ↓reduceIte] at heq1
        linarith
    have hQ_d' := threeBusRemark_theta1_saturated (d₁ := d')
      ⟨hd'1_ge, (hd' ⟨1, tb_dom1⟩).2⟩ (hd' ⟨2, tb_dom2⟩)
    rw [vecL1Dist_def, hbnd_u, Finset.sum_pair (by simp)]
    dsimp only [Q]
    rw [hQ_dB.1, hQ_dB.2, hQ_d'.1, hQ_d'.2]
    norm_num
  exact ⟨hBaseA, hBaseB, hdA_mem, hdB_mem, hdBnd_mem, hdInt_mem, hadj_bnd, hadj_int, hlocB, hlocA,
    by linarith⟩

end RemarkTopologyDependence

/-! ### 3. Laplace Mechanism and Sequential Composition for OPF Queries -/

section DPMechanisms

/-- Scalar Laplace mechanism for OPF load queries on universe `U` under single-bus `α`-adjacency:
if `|q d - q d'| ≤ Δ` (`Δ > 0`) for all `α`-adjacent `d, d' ∈ U`, then releasing
`Laplace(q d, Δ / ε)` (`ε > 0`) satisfies `(ε, 0)`-differential privacy. -/
theorem opf_laplaceMechanism_scalar_isRelationDP {V Z : Type*} [Fintype V] [DecidableEq Z]
    (part : ZonalPartition V Z) (z : Z) (U : Set (↥(part.domesticNodes z) → ℝ)) (α : ℝ)
    (q : (↥(part.domesticNodes z) → ℝ) → ℝ) {Δ ε : ℝ} (hΔ : 0 < Δ) (hε : 0 < ε)
    (hq : ∀ d ∈ U, ∀ d' ∈ U, opfLoadAdj part z α d d' → |q d - q d'| ≤ Δ) :
    IsRelationDP (fun d d' ↦ d ∈ U ∧ d' ∈ U ∧ opfLoadAdj part z α d d')
      (fun d ↦ TauCeti.Probability.laplaceMeasure (q d) (Δ / ε)) ε 0 :=
  isRelationDP_laplaceScalar hΔ hε fun d d' ⟨hd, hd', hadj⟩ ↦ hq d hd d' hd' hadj

/-- Vector Laplace mechanism for zonal boundary-angle queries on universe `U` under single-bus
`α`-adjacency: whenever `opfGlobalSensitivity net part z U α q ≤ Δ` (`Δ > 0`) and the sensitivity
set is bounded above, releasing `laplacePiMeasure (q d) (Δ / ε)` (`ε > 0`) satisfies
`(ε, 0)`-differential privacy. -/
theorem opf_laplaceMechanism_vector_isRelationDP {V E Z : Type*} [Fintype V] [Fintype E]
    [Fintype Z] [DecidableEq V] [DecidableEq Z] (net : DCOPFNetwork V E)
    (part : ZonalPartition V Z) (z : Z) (U : Set (↥(part.domesticNodes z) → ℝ)) (α : ℝ)
    (q : (↥(part.domesticNodes z) → ℝ) → (↥(boundaryNodes net part z) → ℝ))
    {Δ ε : ℝ} (hΔ : 0 < Δ) (hε : 0 < ε)
    (hBdd : BddAbove (globalL1SensitivitySet U (opfLoadAdj part z α) q))
    (hsens : opfGlobalSensitivity net part z U α q ≤ Δ) :
    IsRelationDP (fun d d' ↦ d ∈ U ∧ d' ∈ U ∧ opfLoadAdj part z α d d')
      (fun d ↦ laplacePiMeasure (q d) (Δ / ε)) ε 0 :=
  isRelationDP_laplacePiMeasure hΔ hε fun d d' ⟨hd, hd', hadj⟩ ↦
    (vecL1Dist_le_globalL1Sensitivity hd hd' hadj hBdd).trans
      (by rwa [← opfGlobalSensitivity_def])

/-- Adaptive sequential composition for `T`-round OPF mechanisms on load universe `U` under
single-bus `α`-adjacency: if each round `t < T` is a Markov kernel for every `d ∈ U` and
satisfies `(ε t, 0)`-differential privacy given any prior transcript `hist`, then the joint
`T`-round transcript satisfies `(∑ t ∈ Finset.range T, ε t, 0)`-differential privacy. -/
theorem opf_sequentialComposition_isRelationDP {V Z Y : Type*} [Fintype V] [DecidableEq Z]
    [MeasurableSpace Y] (part : ZonalPartition V Z) (z : Z)
    (U : Set (↥(part.domesticNodes z) → ℝ)) (α : ℝ) (T : ℕ)
    (step : ∀ t : ℕ, (↥(part.domesticNodes z) → ℝ) → Kernel (Fin t → Y) Y) (ε : ℕ → ℝ)
    (hMarkov : ∀ t < T, ∀ d ∈ U, IsMarkovKernel (step t d))
    (hDP : ∀ t < T, ∀ hist : Fin t → Y,
      IsRelationDP (fun d d' ↦ d ∈ U ∧ d' ∈ U ∧ opfLoadAdj part z α d d')
        (fun d ↦ step t d hist) (ε t) 0) :
    IsRelationDP (fun d d' ↦ d ∈ U ∧ d' ∈ U ∧ opfLoadAdj part z α d d')
      (adaptiveTranscriptMeasure T step) (∑ t ∈ Finset.range T, ε t) 0 :=
  fun _ _ ⟨hd, hd', hadj⟩ ↦ isApproxIndistinguishable_adaptiveTranscriptMeasure T
    (fun t ht ↦ hMarkov t ht _ hd) (fun t ht ↦ hMarkov t ht _ hd')
    (fun t ht hist ↦ (hDP t ht hist).apply ⟨hd, hd', hadj⟩)

end DPMechanisms

/-! ### 4. Global Sensitivity Bounds and Counterexamples -/

section GlobalSensitivityBounds

private lemma abs_max_sub_max_le {a₁ b₁ a₂ b₂ r : ℝ} (ha : |a₁ - a₂| ≤ r) (hb : |b₁ - b₂| ≤ r) :
    |max a₁ b₁ - max a₂ b₂| ≤ r := by
  rw [abs_le] at ha hb ⊢
  exact ⟨by have : max a₂ b₂ ≤ max a₁ b₁ + r :=
              max_le (by linarith [le_max_left a₁ b₁]) (by linarith [le_max_right a₁ b₁])
            linarith,
    by have : max a₁ b₁ ≤ max a₂ b₂ + r :=
         max_le (by linarith [le_max_left a₂ b₂]) (by linarith [le_max_right a₂ b₂])
       linarith⟩

private lemma abs_min_sub_min_le {a₁ b₁ a₂ b₂ r : ℝ} (ha : |a₁ - a₂| ≤ r) (hb : |b₁ - b₂| ≤ r) :
    |min a₁ b₁ - min a₂ b₂| ≤ r := by
  rw [abs_le] at ha hb ⊢
  exact ⟨by have : min a₂ b₂ - r ≤ min a₁ b₁ :=
              le_min (by linarith [min_le_left a₂ b₂]) (by linarith [min_le_right a₂ b₂])
            linarith,
    by have : min a₁ b₁ - r ≤ min a₂ b₂ :=
         le_min (by linarith [min_le_left a₁ b₁]) (by linarith [min_le_right a₁ b₁])
       linarith⟩

/-- Sharp `1 / β₀`-Lipschitz bound on Zone `1`'s ADMM sub-problem query for `twoBusNetwork`,
uniformly over all coordination signals `(θBar, μ₁)` and penalty parameters `ρ > 0`. -/
theorem twoBus_zonalSubproblemQuery_lipschitz {β₀ f₀ ρ : ℝ} {pMin pMax c₂ c₁ θBar : Fin 2 → ℝ}
    (hβ₀ : 0 < β₀) (hf₀ : 0 ≤ f₀) (hc₂ : 0 < c₂ 1) (hρ : 0 < ρ)
    (μ₁ : ↥(boundaryNodes (twoBusNetwork β₀ f₀ pMin pMax c₂ c₁) twoBusPartition 1) → ℝ)
    {d₁ d'₁ : ↥(twoBusPartition.domesticNodes 1) → ℝ}
    (hfeas : max (-f₀ / β₀) ((pMin 1 - d₁ ⟨1, by simp⟩) / β₀) ≤
      min (f₀ / β₀) ((pMax 1 - d₁ ⟨1, by simp⟩) / β₀))
    (hfeas' : max (-f₀ / β₀) ((pMin 1 - d'₁ ⟨1, by simp⟩) / β₀) ≤
      min (f₀ / β₀) ((pMax 1 - d'₁ ⟨1, by simp⟩) / β₀)) :
    let net := twoBusNetwork β₀ f₀ pMin pMax c₂ c₁
    vecL1Dist (zonalSubproblemQuery net twoBusPartition 0 1 ρ θBar μ₁ d₁)
      (zonalSubproblemQuery net twoBusPartition 0 1 ρ θBar μ₁ d'₁) ≤
      |d₁ ⟨1, by simp⟩ - d'₁ ⟨1, by simp⟩| / β₀ := by
  intro net
  have h0 : (0 : Fin 2) ∈ boundaryNodes net twoBusPartition 1 := by simp [net]
  have h1 : (1 : Fin 2) ∈ boundaryNodes net twoBusPartition 1 := by simp [net]
  have hbnd_u : (Finset.univ : Finset ↥(boundaryNodes net twoBusPartition 1)) =
      {⟨0, h0⟩, ⟨1, h1⟩} := by
    ext ⟨v, hv⟩; match v with | 0 => simp | 1 => simp
  have hq := twoBus_zonalSubproblemQuery_eq (θBar := θBar) hβ₀ hf₀ hc₂ hρ μ₁ d₁ hfeas
  have hq' := twoBus_zonalSubproblemQuery_eq (θBar := θBar) hβ₀ hf₀ hc₂ hρ μ₁ d'₁ hfeas'
  rw [vecL1Dist_def, hbnd_u, Finset.sum_pair (by simp), hq.1, hq'.1, hq.2, hq'.2, sub_self,
    abs_zero, zero_add]
  set d := d₁ ⟨1, by simp⟩
  set d' := d'₁ ⟨1, by simp⟩
  set r := |d - d'| / β₀
  have hr_nn : 0 ≤ r := div_nonneg (abs_nonneg _) hβ₀.le
  have hlo : |max (-f₀ / β₀) ((pMin 1 - d) / β₀) - max (-f₀ / β₀) ((pMin 1 - d') / β₀)| ≤ r := by
    refine abs_max_sub_max_le (by simpa using hr_nn) ?_
    rw [show (pMin 1 - d) / β₀ - (pMin 1 - d') / β₀ = -(d - d') / β₀ by ring, abs_div, abs_neg,
      abs_of_pos hβ₀]
  have hhi : |min (f₀ / β₀) ((pMax 1 - d) / β₀) - min (f₀ / β₀) ((pMax 1 - d') / β₀)| ≤ r := by
    refine abs_min_sub_min_le (by simpa using hr_nn) ?_
    rw [show (pMax 1 - d) / β₀ - (pMax 1 - d') / β₀ = -(d - d') / β₀ by ring, abs_div, abs_neg,
      abs_of_pos hβ₀]
  have htUnc :
      |(μ₁ ⟨1, h1⟩ + ρ * θBar 1 - c₁ 1 * β₀ - 2 * c₂ 1 * β₀ * d) / (2 * c₂ 1 * β₀ ^ 2 + ρ) -
        (μ₁ ⟨1, h1⟩ + ρ * θBar 1 - c₁ 1 * β₀ - 2 * c₂ 1 * β₀ * d') / (2 * c₂ 1 * β₀ ^ 2 + ρ)| ≤
        r := by
    have hden : 0 < 2 * c₂ 1 * β₀ ^ 2 + ρ := by positivity
    rw [show (μ₁ ⟨1, h1⟩ + ρ * θBar 1 - c₁ 1 * β₀ - 2 * c₂ 1 * β₀ * d) / (2 * c₂ 1 * β₀ ^ 2 + ρ) -
        (μ₁ ⟨1, h1⟩ + ρ * θBar 1 - c₁ 1 * β₀ - 2 * c₂ 1 * β₀ * d') / (2 * c₂ 1 * β₀ ^ 2 + ρ) =
        -(2 * c₂ 1 * β₀ * (d - d')) / (2 * c₂ 1 * β₀ ^ 2 + ρ) by ring,
      abs_div, abs_neg, abs_mul, abs_of_pos (by positivity : 0 < 2 * c₂ 1 * β₀), abs_of_pos hden,
      div_le_div_iff₀ hden hβ₀]
    nlinarith [abs_nonneg (d - d')]
  exact abs_max_sub_max_le hlo (abs_min_sub_min_le htUnc hhi)

/-- Repaired global sensitivity bound on `twoBusNetwork`: when `1 ≤ β₀`, `0 ≤ f₀`, `0 < c₂ 1`,
`0 < ρ`, `0 ≤ α`, `0 ≤ M`, and every load in a nonempty universe `U` is feasible and lies in
`[0, M]`, the global sensitivity is bounded by `min α M / β₀` (and hence by `M`), uniformly in
`(θBar, μ₁)`. -/
theorem prop_global_sensitivity_twoBus_repaired {β₀ f₀ ρ α M : ℝ}
    {pMin pMax c₂ c₁ θBar : Fin 2 → ℝ} (hβ₀ : 1 ≤ β₀) (hf₀ : 0 ≤ f₀) (hc₂ : 0 < c₂ 1)
    (hρ : 0 < ρ) (hα : 0 ≤ α) (hM : 0 ≤ M)
    (μ₁ : ↥(boundaryNodes (twoBusNetwork β₀ f₀ pMin pMax c₂ c₁) twoBusPartition 1) → ℝ)
    {U : Set (↥(twoBusPartition.domesticNodes 1) → ℝ)} (hU : U.Nonempty)
    (hfeas : ∀ d₁ ∈ U,
      max (-f₀ / β₀) ((pMin 1 - d₁ ⟨1, by simp⟩) / β₀) ≤
      min (f₀ / β₀) ((pMax 1 - d₁ ⟨1, by simp⟩) / β₀))
    (hbound : ∀ d₁ ∈ U, 0 ≤ d₁ ⟨1, by simp⟩ ∧ d₁ ⟨1, by simp⟩ ≤ M) :
    let net := twoBusNetwork β₀ f₀ pMin pMax c₂ c₁
    let Q := zonalSubproblemQuery net twoBusPartition 0 1 ρ θBar μ₁
    opfGlobalSensitivity net twoBusPartition 1 U α Q ≤ min α M / β₀ ∧
    opfGlobalSensitivity net twoBusPartition 1 U α Q ≤ M := by
  intro net Q
  have hβ_pos : 0 < β₀ := by linarith
  have hdom1 : (1 : Fin 2) ∈ twoBusPartition.domesticNodes 1 := by simp
  obtain ⟨d₀, hd₀⟩ := hU
  have hne : (globalL1SensitivitySet U (opfLoadAdj twoBusPartition 1 α) Q).Nonempty :=
    ⟨0, d₀, hd₀, d₀, hd₀, opfLoadAdj_refl ⟨1, hdom1⟩ hα d₀, vecL1Dist_self _⟩
  have hle_min : opfGlobalSensitivity net twoBusPartition 1 U α Q ≤ min α M / β₀ := by
    rw [opfGlobalSensitivity_def]
    refine globalL1Sensitivity_le_of_forall hne fun d₁ hd₁ d'₁ hd'₁ hadj ↦ ?_
    have hlip := twoBus_zonalSubproblemQuery_lipschitz (θBar := θBar) hβ_pos hf₀ hc₂ hρ μ₁
      (hfeas d₁ hd₁) (hfeas d'₁ hd'₁)
    have hadj_le : |d₁ ⟨1, hdom1⟩ - d'₁ ⟨1, hdom1⟩| ≤ α := by
      rw [opfLoadAdj_iff, coordAlphaAdj_iff] at hadj
      rcases hadj with ⟨⟨v, hv⟩, hle, _⟩
      have hv1 : v = 1 := by simpa using hv
      subst hv1; exact hle
    have hM_le : |d₁ ⟨1, hdom1⟩ - d'₁ ⟨1, hdom1⟩| ≤ M := by
      rw [abs_le]
      exact ⟨by linarith [(hbound d₁ hd₁).1, (hbound d'₁ hd'₁).2],
        by linarith [(hbound d₁ hd₁).2, (hbound d'₁ hd'₁).1]⟩
    exact hlip.trans (div_le_div_of_nonneg_right (le_min hadj_le hM_le) hβ_pos.le)
  exact ⟨hle_min, hle_min.trans ((div_le_self (le_min hα hM) hβ₀).trans (min_le_right α M))⟩

/-- General coordination-independent global sensitivity bound: if every feasible grounded zonal
solution for `d_z ∈ U` satisfies `|θ_m| ≤ B` on boundary buses `M_z`, then the global sensitivity
of `zonalSubproblemQuery` is at most `2 * |M_z| * B`, independently of `(θBar, μ_z)`. -/
theorem prop_global_sensitivity_general_bound {V E Z : Type*} [Fintype V] [Fintype E] [Fintype Z]
    [DecidableEq V] [DecidableEq E] [DecidableEq Z] (net : DCOPFNetwork V E)
    (part : ZonalPartition V Z) (ref : V) (z : Z) {ρ : ℝ} (hρ : 0 < ρ) (θBar : V → ℝ)
    (μ_z : ↥(boundaryNodes net part z) → ℝ) (U : Set (↥(part.domesticNodes z) → ℝ)) (α B : ℝ)
    (hc₂ : ∀ i : ↥(part.domesticNodes z), 0 < net.c₂ i.1)
    (hcomp : ∀ d_z ∈ U, IsCompact (zonalGroundedFeasibleSet net part ref z d_z))
    (hne_feas : ∀ d_z ∈ U, (zonalGroundedFeasibleSet net part ref z d_z).Nonempty)
    (hbnd : ∀ d_z ∈ U, ∀ x ∈ zonalGroundedFeasibleSet net part ref z d_z,
      ∀ m : ↥(boundaryNodes net part z), |restrictToBoundary net part z x.2 m| ≤ B)
    (hne_sens : (globalL1SensitivitySet U (opfLoadAdj part z α)
      (zonalSubproblemQuery net part ref z ρ θBar μ_z)).Nonempty) :
    opfGlobalSensitivity net part z U α (zonalSubproblemQuery net part ref z ρ θBar μ_z) ≤
      2 * (boundaryNodes net part z).card * B := by
  have hQ_bdd : ∀ d_z ∈ U, ∀ m : ↥(boundaryNodes net part z),
      |zonalSubproblemQuery net part ref z ρ θBar μ_z d_z m| ≤ B := fun d_z hd m ↦ by
    obtain ⟨xStar, hxStar, _, hq⟩ := exists_minimizer_zonalSubproblemQuery θBar μ_z
      (hcomp d_z hd) (hne_feas d_z hd) hc₂ hρ
    rw [← hq]
    exact hbnd d_z hd xStar hxStar m
  rw [opfGlobalSensitivity_def]
  refine globalL1Sensitivity_le_of_forall hne_sens fun d_z hd d'_z hd' _ ↦ ?_
  rw [vecL1Dist_def]
  calc ∑ m : ↥(boundaryNodes net part z),
        |zonalSubproblemQuery net part ref z ρ θBar μ_z d_z m -
          zonalSubproblemQuery net part ref z ρ θBar μ_z d'_z m|
      ≤ ∑ _ : ↥(boundaryNodes net part z), (2 * B) :=
        Finset.sum_le_sum fun m _ ↦
          (abs_sub _ _).trans
            ((add_le_add (hQ_bdd d_z hd m) (hQ_bdd d'_z hd' m)).trans_eq (by ring))
    _ = 2 * (boundaryNodes net part z).card * B := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]; ring

/-- Concrete instantiation of `prop_global_sensitivity_general_bound` on `threeBusNetwork` with
uniform angle bound `B = 20`, yielding `opfGlobalSensitivity ≤ 80` independently of
`(θBar, μ_z, ρ, α)`. -/
theorem threeBus_globalSensitivity_uniform_bound (z : Fin 2) {ρ α : ℝ} (hρ : 0 < ρ) (hα : 0 ≤ α)
    (θBar : Fin 3 → ℝ) (μ_z : ↥(boundaryNodes threeBusNetwork threeBusPartition z) → ℝ)
    {U : Set (↥(threeBusPartition.domesticNodes z) → ℝ)} (hU : U.Nonempty)
    (hne_feas : ∀ d_z ∈ U,
      (zonalGroundedFeasibleSet threeBusNetwork threeBusPartition 0 z d_z).Nonempty) :
    opfGlobalSensitivity threeBusNetwork threeBusPartition z U α
      (zonalSubproblemQuery threeBusNetwork threeBusPartition 0 z ρ θBar μ_z) ≤ 80 := by
  have hdom_ne : (threeBusPartition.domesticNodes z).Nonempty := by
    match z with
    | 0 => exact ⟨0, by simp⟩
    | 1 => exact ⟨1, by simp⟩
  obtain ⟨d₀, hd₀⟩ := hU
  have hne_sens : (globalL1SensitivitySet U (opfLoadAdj threeBusPartition z α)
      (zonalSubproblemQuery threeBusNetwork threeBusPartition 0 z ρ θBar μ_z)).Nonempty :=
    ⟨0, d₀, hd₀, d₀, hd₀, opfLoadAdj_refl hdom_ne hα d₀, vecL1Dist_self _⟩
  have hbnd : ∀ d_z ∈ U, ∀ x ∈ zonalGroundedFeasibleSet threeBusNetwork threeBusPartition 0 z d_z,
      ∀ m : ↥(boundaryNodes threeBusNetwork threeBusPartition z),
        |restrictToBoundary threeBusNetwork threeBusPartition z x.2 m| ≤ 20 := by
    intro _ _ ⟨_, θ_z⟩ ⟨⟨_, hf_z, _⟩, href⟩ ⟨v, hv⟩
    have h0 : (0 : Fin 3) ∈ extendedNodes threeBusNetwork threeBusPartition z := by
      fin_cases z <;> simp [mem_extendedNodes_iff]
    have h1 : (1 : Fin 3) ∈ extendedNodes threeBusNetwork threeBusPartition z := by
      fin_cases z <;> simp [mem_extendedNodes_iff]
    have hθ0 : θ_z ⟨0, h0⟩ = 0 := href h0
    have hf0 := hf_z 0
      (by fin_cases z <;> simp [mem_zoneLines_iff])
    change (-100 : ℝ) ≤ 10 * (θ_z ⟨0, h0⟩ - θ_z ⟨1, h1⟩) ∧
      10 * (θ_z ⟨0, h0⟩ - θ_z ⟨1, h1⟩) ≤ 100 at hf0
    rw [hθ0] at hf0
    rw [restrictToBoundary_apply, abs_le]
    match v, hv with
    | 0, _ => change (-20 : ℝ) ≤ θ_z ⟨0, h0⟩ ∧ θ_z ⟨0, h0⟩ ≤ 20; rw [hθ0]; norm_num
    | 1, _ => change (-20 : ℝ) ≤ θ_z ⟨1, h1⟩ ∧ θ_z ⟨1, h1⟩ ≤ 20; exact ⟨by linarith, by linarith⟩
    | 2, hv =>
      fin_cases z <;>
        simp [mem_boundaryNodes_iff, mem_extendedNodes_iff] at hv
  have hcard : (boundaryNodes threeBusNetwork threeBusPartition z).card = 2 := by
    have heq : boundaryNodes threeBusNetwork threeBusPartition z = {0, 1} := by
      ext i
      fin_cases z <;> fin_cases i <;>
        simp [mem_boundaryNodes_iff, mem_extendedNodes_iff]
    rw [heq]; decide
  have hgen := prop_global_sensitivity_general_bound threeBusNetwork threeBusPartition 0 z hρ
    θBar μ_z U α 20 (fun _ ↦ by simp)
    (fun d_z _ ↦ isCompact_zonalGroundedFeasibleSet_threeBusNetwork z d_z) hne_feas hbnd hne_sens
  rw [hcard] at hgen
  norm_num at hgen ⊢
  exact hgen

end GlobalSensitivityBounds

/-! ### 5. Counterexamples to the Unqualified Global Sensitivity Bound -/

section Counterexamples

/-- Two-bus network with low susceptance `β₀ = 1 / 4`, thermal capacity `f₀ = 100`, generation
bounds `[0, 10]`, quadratic costs `c₂ = ![1, 100]`, and zero linear cost. -/
noncomputable def twoBusLowSusceptanceNetwork : DCOPFNetwork (Fin 2) (Fin 1) :=
  twoBusNetwork (1 / 4) 100 ![0, 0] ![10, 10] ![1, 100] ![0, 0]

/-- Two-bus counterexample to the unqualified `max d_i` sensitivity bound: on
`twoBusLowSusceptanceNetwork` (`β₀ = 1 / 4`), every load in `U = [1, 2]` satisfies
`BaseAssumption` and `d₁ ≤ 2`, yet the global sensitivity is at least `100 / 27 > 2`. -/
theorem counterexample_prop_global_sensitivity_twoBus :
    let hdom1 : (1 : Fin 2) ∈ twoBusPartition.domesticNodes 1 := by simp
    let U : Set (↥(twoBusPartition.domesticNodes 1) → ℝ) :=
      {d₁ | 1 ≤ d₁ ⟨1, hdom1⟩ ∧ d₁ ⟨1, hdom1⟩ ≤ 2}
    let Q := zonalSubproblemQuery twoBusLowSusceptanceNetwork twoBusPartition 0 1 1 0 0
    (∀ d₁ ∈ U, BaseAssumption twoBusLowSusceptanceNetwork twoBusPartition 0
      ![5, d₁ ⟨1, hdom1⟩]) ∧
    (∀ d₁ ∈ U, ∀ i, d₁ i ≤ 2) ∧
    100 / 27 ≤ opfGlobalSensitivity twoBusLowSusceptanceNetwork twoBusPartition 1 U 1 Q ∧
    2 < opfGlobalSensitivity twoBusLowSusceptanceNetwork twoBusPartition 1 U 1 Q := by
  intro hdom1 U Q
  have h0 : (0 : Fin 2) ∈ boundaryNodes twoBusLowSusceptanceNetwork twoBusPartition 1 := by
    simp [twoBusLowSusceptanceNetwork]
  have h1 : (1 : Fin 2) ∈ boundaryNodes twoBusLowSusceptanceNetwork twoBusPartition 1 := by
    simp [twoBusLowSusceptanceNetwork]
  have hbnd_u :
      (Finset.univ : Finset ↥(boundaryNodes twoBusLowSusceptanceNetwork twoBusPartition 1)) =
        {⟨0, h0⟩, ⟨1, h1⟩} := by
    ext ⟨v, hv⟩; match v with | 0 => simp | 1 => simp
  have hBase : ∀ d₁ ∈ U,
      BaseAssumption twoBusLowSusceptanceNetwork twoBusPartition 0 ![5, d₁ ⟨1, hdom1⟩] := by
    intro d₁ hd₁
    refine baseAssumption_twoBusNetwork (by norm_num) (by norm_num)
      (fun i ↦ by fin_cases i <;> norm_num) (fun i ↦ by fin_cases i <;> norm_num)
      (fun i ↦ by fin_cases i <;> norm_num) fun i ↦ ?_
    match i with
    | 0 => norm_num
    | 1 => simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
           exact ⟨by linarith [hd₁.1], by linarith [hd₁.2]⟩
  have hle2 : ∀ d₁ ∈ U, ∀ i, d₁ i ≤ 2 := by
    intro d₁ hd₁ ⟨v, hv⟩
    have hv1 : v = 1 := by simpa using hv
    subst hv1; exact hd₁.2
  have hQ_formula : ∀ d₁ ∈ U,
      Q d₁ ⟨0, h0⟩ = 0 ∧ Q d₁ ⟨1, h1⟩ = -(100 / 27) * d₁ ⟨1, hdom1⟩ := by
    intro d₁ hd₁
    have hfeas : max (-(100 : ℝ) / (1 / 4)) (((![0, 0] : Fin 2 → ℝ) 1 - d₁ ⟨1, hdom1⟩) / (1 / 4)) ≤
        min ((100 : ℝ) / (1 / 4)) (((![10, 10] : Fin 2 → ℝ) 1 - d₁ ⟨1, hdom1⟩) / (1 / 4)) := by
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
      exact max_le (le_min (by norm_num) (by linarith [hd₁.2]))
        (le_min (by linarith [hd₁.1]) (by linarith [hd₁.1]))
    have hq := twoBus_zonalSubproblemQuery_eq (β₀ := 1 / 4) (f₀ := 100) (ρ := 1)
      (pMin := ![0, 0]) (pMax := ![10, 10]) (c₂ := ![1, 100]) (c₁ := ![0, 0]) (θBar := 0)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) 0 d₁ hfeas
    refine ⟨hq.1, hq.2.trans ?_⟩
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Pi.zero_apply, mul_zero, add_zero,
      zero_sub, zero_mul, sub_zero]
    set dVal := d₁ ⟨1, hdom1⟩
    have hd1 : 1 ≤ dVal := hd₁.1
    have hd2 : dVal ≤ 2 := hd₁.2
    rw [show -(2 * 100 * (1 / 4 : ℝ) * dVal) / (2 * 100 * (1 / 4) ^ 2 + 1) =
        -(100 / 27) * dVal by ring]
    rw [min_eq_left (le_min (by linarith) (by linarith)),
      max_eq_right (max_le (by linarith) (by linarith))]
  let dA : ↥(twoBusPartition.domesticNodes 1) → ℝ := fun _ ↦ 1
  let dB : ↥(twoBusPartition.domesticNodes 1) → ℝ := fun _ ↦ 2
  have hdA : dA ∈ U := by norm_num [U, dA]
  have hdB : dB ∈ U := by norm_num [U, dB]
  have hadj : opfLoadAdj twoBusPartition 1 1 dA dB := by
    rw [opfLoadAdj_iff, coordAlphaAdj_iff]
    refine ⟨⟨1, hdom1⟩, by norm_num [dA, dB], fun ⟨v, hv⟩ hne ↦ ?_⟩
    have hv1 : v = 1 := by simpa using hv
    subst hv1; exact absurd rfl hne
  have hBdd : BddAbove (globalL1SensitivitySet U (opfLoadAdj twoBusPartition 1 1) Q) := by
    refine bddAbove_globalL1SensitivitySet_of_norm_le (B := 10) fun d₁ hd₁ ⟨v, hv⟩ ↦ ?_
    have hf := hQ_formula d₁ hd₁
    match v with
    | 0 => rw [hf.1, abs_zero]; norm_num
    | 1 => rw [hf.2, abs_le]; exact ⟨by linarith [hd₁.1, hd₁.2], by linarith [hd₁.1, hd₁.2]⟩
  have hge :
      100 / 27 ≤ opfGlobalSensitivity twoBusLowSusceptanceNetwork twoBusPartition 1 U 1 Q := by
    rw [opfGlobalSensitivity_def]
    have hle := vecL1Dist_le_globalL1Sensitivity hdA hdB hadj hBdd
    rw [vecL1Dist_def, hbnd_u, Finset.sum_pair (by simp), (hQ_formula dA hdA).1,
      (hQ_formula dB hdB).1, (hQ_formula dA hdA).2, (hQ_formula dB hdB).2] at hle
    norm_num [dA, dB] at hle
    exact hle
  exact ⟨hBase, hle2, hge, by linarith⟩

/-- Four-bus ring network `0 - 1 - 2 - 3 - 0` with susceptance `β = 2 > 1` on every line,
capacities `![100, 100, 1 / 100, 100]`, generation bounds `[0, 10]`, quadratic cost `c₂ = 1000`,
and zero linear cost. -/
noncomputable def fourBusRingNetwork : DCOPFNetwork (Fin 4) (Fin 4) :=
  { s := ![0, 1, 2, 0],
    r := ![1, 2, 3, 3],
    β := fun _ ↦ 2,
    fMax := ![100, 100, 1 / 100, 100],
    pMin := fun _ ↦ 0,
    pMax := fun _ ↦ 10,
    c₂ := fun _ ↦ 1000,
    c₁ := fun _ ↦ 0 }

/-- Three-zone partition of the four-bus ring: Zone `0 = {0}`, Zone `1 = {1, 2}`, Zone `2 = {3}`. -/
def fourBusPartition : ZonalPartition (Fin 4) (Fin 3) := ⟨![0, 1, 1, 2]⟩

private lemma fb_dom1 : (1 : Fin 4) ∈ fourBusPartition.domesticNodes 1 := by
  simp [fourBusPartition]

private lemma fb_dom2 : (2 : Fin 4) ∈ fourBusPartition.domesticNodes 1 := by
  simp [fourBusPartition]

private lemma extendedNodes_fourBusRing (z : Fin 3) :
    extendedNodes fourBusRingNetwork fourBusPartition z =
      if z = 0 then {0, 1, 3} else if z = 1 then Finset.univ else {0, 2, 3} := by
  ext i
  fin_cases z <;> fin_cases i <;> decide

private lemma boundaryNodes_fourBusRing_one :
    boundaryNodes fourBusRingNetwork fourBusPartition 1 = Finset.univ := by
  ext i
  fin_cases i <;> decide

private lemma fb_ext1 (i : Fin 4) :
    i ∈ extendedNodes fourBusRingNetwork fourBusPartition 1 := by
  rw [extendedNodes_fourBusRing]; simp

private lemma fb_bnd1 (i : Fin 4) :
    i ∈ boundaryNodes fourBusRingNetwork fourBusPartition 1 := by
  rw [boundaryNodes_fourBusRing_one]; simp

private lemma fb_busMatrix :
    fourBusRingNetwork.busMatrix 1 0 = -2 ∧ fourBusRingNetwork.busMatrix 1 1 = 4 ∧
      fourBusRingNetwork.busMatrix 1 2 = -2 ∧ fourBusRingNetwork.busMatrix 1 3 = 0 ∧
      fourBusRingNetwork.busMatrix 2 0 = 0 ∧ fourBusRingNetwork.busMatrix 2 1 = -2 ∧
      fourBusRingNetwork.busMatrix 2 2 = 4 ∧ fourBusRingNetwork.busMatrix 2 3 = -2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [fourBusRingNetwork.busMatrix_apply, Fin.sum_univ_four]
     simp [fourBusRingNetwork]) <;>
    norm_num

private lemma isCompact_zonalGrounded_fourBusRing (z : Fin 3)
    (d_z : ↥(fourBusPartition.domesticNodes z) → ℝ) :
    IsCompact (zonalGroundedFeasibleSet fourBusRingNetwork fourBusPartition 0 z d_z) := by
  refine isCompact_zonalGrounded_of_angle_bdd 200 fun ⟨_, θ_z⟩ ⟨⟨_, hf_z, _⟩, href⟩ ⟨v, hv⟩ ↦ ?_
  have h0 : (0 : Fin 4) ∈ extendedNodes fourBusRingNetwork fourBusPartition z := by
    rw [extendedNodes_fourBusRing]; fin_cases z <;> simp
  have hθ0 : θ_z ⟨0, h0⟩ = 0 := href h0
  match z, hv with
  | 0, hv =>
    have h1 : (1 : Fin 4) ∈ extendedNodes fourBusRingNetwork fourBusPartition 0 := by
      rw [extendedNodes_fourBusRing]; simp
    have h3 : (3 : Fin 4) ∈ extendedNodes fourBusRingNetwork fourBusPartition 0 := by
      rw [extendedNodes_fourBusRing]; simp
    have hf0 := hf_z 0 (by simp [mem_zoneLines_iff, fourBusRingNetwork, fourBusPartition])
    have hf3 := hf_z 3 (by simp [mem_zoneLines_iff, fourBusRingNetwork, fourBusPartition])
    change (-100 : ℝ) ≤ 2 * (θ_z ⟨0, h0⟩ - θ_z ⟨1, h1⟩) ∧
      2 * (θ_z ⟨0, h0⟩ - θ_z ⟨1, h1⟩) ≤ 100 at hf0
    change (-100 : ℝ) ≤ 2 * (θ_z ⟨0, h0⟩ - θ_z ⟨3, h3⟩) ∧
      2 * (θ_z ⟨0, h0⟩ - θ_z ⟨3, h3⟩) ≤ 100 at hf3
    rw [hθ0] at hf0 hf3
    match v, hv with
    | 0, _ => change (-200 : ℝ) ≤ θ_z ⟨0, h0⟩ ∧ θ_z ⟨0, h0⟩ ≤ 200; rw [hθ0]; norm_num
    | 1, _ => change (-200 : ℝ) ≤ θ_z ⟨1, h1⟩ ∧ θ_z ⟨1, h1⟩ ≤ 200; exact ⟨by linarith, by linarith⟩
    | 2, hv => rw [extendedNodes_fourBusRing] at hv; simp at hv
    | 3, _ => change (-200 : ℝ) ≤ θ_z ⟨3, h3⟩ ∧ θ_z ⟨3, h3⟩ ≤ 200; exact ⟨by linarith, by linarith⟩
  | 1, hv =>
    have hf0 := hf_z 0 (by simp [mem_zoneLines_iff, fourBusRingNetwork, fourBusPartition])
    have hf1 := hf_z 1 (by simp [mem_zoneLines_iff, fourBusRingNetwork, fourBusPartition])
    have hf2 := hf_z 2 (by simp [mem_zoneLines_iff, fourBusRingNetwork, fourBusPartition])
    change (-100 : ℝ) ≤ 2 * (θ_z ⟨0, h0⟩ - θ_z ⟨1, fb_ext1 1⟩) ∧
      2 * (θ_z ⟨0, h0⟩ - θ_z ⟨1, fb_ext1 1⟩) ≤ 100 at hf0
    change (-100 : ℝ) ≤ 2 * (θ_z ⟨1, fb_ext1 1⟩ - θ_z ⟨2, fb_ext1 2⟩) ∧
      2 * (θ_z ⟨1, fb_ext1 1⟩ - θ_z ⟨2, fb_ext1 2⟩) ≤ 100 at hf1
    change (-(1 / 100) : ℝ) ≤ 2 * (θ_z ⟨2, fb_ext1 2⟩ - θ_z ⟨3, fb_ext1 3⟩) ∧
      2 * (θ_z ⟨2, fb_ext1 2⟩ - θ_z ⟨3, fb_ext1 3⟩) ≤ 1 / 100 at hf2
    rw [hθ0] at hf0
    match v with
    | 0 => change (-200 : ℝ) ≤ θ_z ⟨0, h0⟩ ∧ θ_z ⟨0, h0⟩ ≤ 200; rw [hθ0]; norm_num
    | 1 => change (-200 : ℝ) ≤ θ_z ⟨1, fb_ext1 1⟩ ∧ θ_z ⟨1, fb_ext1 1⟩ ≤ 200
           exact ⟨by linarith, by linarith⟩
    | 2 => change (-200 : ℝ) ≤ θ_z ⟨2, fb_ext1 2⟩ ∧ θ_z ⟨2, fb_ext1 2⟩ ≤ 200
           exact ⟨by linarith, by linarith⟩
    | 3 => change (-200 : ℝ) ≤ θ_z ⟨3, fb_ext1 3⟩ ∧ θ_z ⟨3, fb_ext1 3⟩ ≤ 200
           exact ⟨by linarith, by linarith⟩
  | 2, hv =>
    have h2 : (2 : Fin 4) ∈ extendedNodes fourBusRingNetwork fourBusPartition 2 := by
      rw [extendedNodes_fourBusRing]; simp
    have h3 : (3 : Fin 4) ∈ extendedNodes fourBusRingNetwork fourBusPartition 2 := by
      rw [extendedNodes_fourBusRing]; simp
    have hf2 := hf_z 2 (by simp [mem_zoneLines_iff, fourBusRingNetwork, fourBusPartition])
    have hf3 := hf_z 3 (by simp [mem_zoneLines_iff, fourBusRingNetwork, fourBusPartition])
    change (-(1 / 100) : ℝ) ≤ 2 * (θ_z ⟨2, h2⟩ - θ_z ⟨3, h3⟩) ∧
      2 * (θ_z ⟨2, h2⟩ - θ_z ⟨3, h3⟩) ≤ 1 / 100 at hf2
    change (-100 : ℝ) ≤ 2 * (θ_z ⟨0, h0⟩ - θ_z ⟨3, h3⟩) ∧
      2 * (θ_z ⟨0, h0⟩ - θ_z ⟨3, h3⟩) ≤ 100 at hf3
    rw [hθ0] at hf3
    match v, hv with
    | 0, _ => change (-200 : ℝ) ≤ θ_z ⟨0, h0⟩ ∧ θ_z ⟨0, h0⟩ ≤ 200; rw [hθ0]; norm_num
    | 1, hv => rw [extendedNodes_fourBusRing] at hv; simp at hv
    | 2, _ => change (-200 : ℝ) ≤ θ_z ⟨2, h2⟩ ∧ θ_z ⟨2, h2⟩ ≤ 200; exact ⟨by linarith, by linarith⟩
    | 3, _ => change (-200 : ℝ) ≤ θ_z ⟨3, h3⟩ ∧ θ_z ⟨3, h3⟩ ≤ 200; exact ⟨by linarith, by linarith⟩

private lemma baseAssumption_fourBusRing {d : Fin 4 → ℝ} (hd : ∀ i : Fin 4, 0 < d i ∧ d i < 10) :
    BaseAssumption fourBusRingNetwork fourBusPartition 0 d := by
  have hbus : ∀ i : Fin 4, ∃ j : Fin 4, fourBusRingNetwork.busMatrix i j ≠ 0 := fun i ↦
    ⟨i, by rw [fourBusRingNetwork.busMatrix_apply, Fin.sum_univ_four]
           fin_cases i <;> simp [fourBusRingNetwork]⟩
  have hint : (interior (fourBusRingNetwork.reducedCentralFeasibleSet 0 d)).Nonempty :=
    (fourBusRingNetwork.interior_reducedCentralFeasibleSet_nonempty_iff_slater 0 d
      (fun _ ↦ by simp [fourBusRingNetwork])
      (fun ℓ ↦ by fin_cases ℓ <;> simp [fourBusRingNetwork]) hbus).mpr
      ⟨d, 0, ⟨fun i ↦ ⟨(hd i).1.le, (hd i).2.le⟩,
        fun ℓ ↦ by fin_cases ℓ <;> simp [fourBusRingNetwork],
        fun _ ↦ by simp [mulVec_zero]⟩,
        fun i ↦ by simpa [fourBusRingNetwork] using hd i,
        fun ℓ ↦ by fin_cases ℓ <;> simp [fourBusRingNetwork]⟩
  exact
    { c₂_pos := fun _ ↦ by simp [fourBusRingNetwork],
      c₁_nonneg := fun _ ↦ by simp [fourBusRingNetwork],
      pMin_nonneg := fun _ ↦ by simp [fourBusRingNetwork],
      zonal_compact := fun z ↦ isCompact_zonalGrounded_fourBusRing z _,
      zonal_convex := fun z ↦
        convex_zonalGroundedFeasibleSet fourBusRingNetwork fourBusPartition 0 z _,
      reduced_interior_nonempty := hint }

private lemma fourBusRing_zone1_equations {d₁ : ↥(fourBusPartition.domesticNodes 1) → ℝ}
    {x : (↥(fourBusPartition.domesticNodes 1) → ℝ) ×
      (↥(extendedNodes fourBusRingNetwork fourBusPartition 1) → ℝ)}
    (hx : x ∈ zonalGroundedFeasibleSet fourBusRingNetwork fourBusPartition 0 1 d₁) :
    x.2 ⟨0, fb_ext1 0⟩ = 0 ∧
      4 * x.2 ⟨1, fb_ext1 1⟩ - 2 * x.2 ⟨2, fb_ext1 2⟩ = x.1 ⟨1, fb_dom1⟩ - d₁ ⟨1, fb_dom1⟩ ∧
      -2 * x.2 ⟨1, fb_ext1 1⟩ + 4 * x.2 ⟨2, fb_ext1 2⟩ - 2 * x.2 ⟨3, fb_ext1 3⟩ =
        x.1 ⟨2, fb_dom2⟩ - d₁ ⟨2, fb_dom2⟩ ∧
      (-(1 / 100) : ℝ) ≤ 2 * (x.2 ⟨2, fb_ext1 2⟩ - x.2 ⟨3, fb_ext1 3⟩) ∧
      2 * (x.2 ⟨2, fb_ext1 2⟩ - x.2 ⟨3, fb_ext1 3⟩) ≤ 1 / 100 := by
  have hθ0 : x.2 ⟨0, fb_ext1 0⟩ = 0 := hx.2 (fb_ext1 0)
  have hext_u : (Finset.univ : Finset ↥(extendedNodes fourBusRingNetwork fourBusPartition 1)) =
      {⟨0, fb_ext1 0⟩, ⟨1, fb_ext1 1⟩, ⟨2, fb_ext1 2⟩, ⟨3, fb_ext1 3⟩} := by
    ext ⟨v, _⟩; match v with | 0 => simp | 1 => simp | 2 => simp | 3 => simp
  have hbal1 := hx.1.2.2 ⟨1, fb_dom1⟩
  have hbal2 := hx.1.2.2 ⟨2, fb_dom2⟩
  rw [hext_u, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
    Finset.sum_pair (by simp)] at hbal1 hbal2
  have hB := fb_busMatrix
  have hf2 := hx.1.2.1 2 (by simp [mem_zoneLines_iff, fourBusRingNetwork, fourBusPartition])
  change (-(1 / 100) : ℝ) ≤ 2 * (x.2 ⟨2, fb_ext1 2⟩ - x.2 ⟨3, fb_ext1 3⟩) ∧
    2 * (x.2 ⟨2, fb_ext1 2⟩ - x.2 ⟨3, fb_ext1 3⟩) ≤ 1 / 100 at hf2
  rw [hθ0] at hbal1 hbal2
  rw [hB.1, hB.2.1, hB.2.2.1, hB.2.2.2.1] at hbal1
  rw [hB.2.2.2.2.1, hB.2.2.2.2.2.1, hB.2.2.2.2.2.2.1, hB.2.2.2.2.2.2.2] at hbal2
  exact ⟨hθ0, by linarith, by linarith, hf2.1, hf2.2⟩

private lemma fourBusRing_obj_eval {d₁ : ↥(fourBusPartition.domesticNodes 1) → ℝ}
    {x : (↥(fourBusPartition.domesticNodes 1) → ℝ) ×
      (↥(extendedNodes fourBusRingNetwork fourBusPartition 1) → ℝ)}
    (hx : x ∈ zonalGroundedFeasibleSet fourBusRingNetwork fourBusPartition 0 1 d₁) :
    zonalSubproblemObj fourBusRingNetwork fourBusPartition 1 1 0 0 x =
      1000 * (x.1 ⟨1, fb_dom1⟩) ^ 2 + 1000 * (x.1 ⟨2, fb_dom2⟩) ^ 2 +
        (1 / 2) * ((x.2 ⟨1, fb_ext1 1⟩) ^ 2 + (x.2 ⟨2, fb_ext1 2⟩) ^ 2 +
          (x.2 ⟨3, fb_ext1 3⟩) ^ 2) := by
  have hdom_u : (Finset.univ : Finset ↥(fourBusPartition.domesticNodes 1)) =
      {⟨1, fb_dom1⟩, ⟨2, fb_dom2⟩} := by
    ext ⟨v, hv⟩
    match v, hv with
    | 0, hv => simp [fourBusPartition] at hv
    | 1, _ => simp
    | 2, _ => simp
    | 3, hv => simp [fourBusPartition] at hv
  have hbnd_u : (Finset.univ : Finset ↥(boundaryNodes fourBusRingNetwork fourBusPartition 1)) =
      {⟨0, fb_bnd1 0⟩, ⟨1, fb_bnd1 1⟩, ⟨2, fb_bnd1 2⟩, ⟨3, fb_bnd1 3⟩} := by
    ext ⟨v, _⟩; match v with | 0 => simp | 1 => simp | 2 => simp | 3 => simp
  rw [zonalSubproblemObj_def, zonalLagrangian_def, zonalCost_def, hdom_u, hbnd_u,
    Finset.sum_pair (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp),
    Finset.sum_pair (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp),
    Finset.sum_pair (by simp)]
  simp only [Pi.zero_apply, zero_mul, add_zero, zero_sub, neg_sq, restrictToBoundary_apply]
  rw [hx.2 (boundaryNodes_subset_extendedNodes fourBusRingNetwork fourBusPartition 1 (fb_bnd1 0))]
  change (1000 * (x.1 ⟨1, fb_dom1⟩) ^ 2 + 0 * x.1 ⟨1, fb_dom1⟩ +
      (1000 * (x.1 ⟨2, fb_dom2⟩) ^ 2 + 0 * x.1 ⟨2, fb_dom2⟩)) +
    1 / 2 * (0 ^ 2 + ((x.2 ⟨1, fb_ext1 1⟩) ^ 2 +
      ((x.2 ⟨2, fb_ext1 2⟩) ^ 2 + (x.2 ⟨3, fb_ext1 3⟩) ^ 2))) = _
  ring

private lemma fourBusRing_zeroGen_cand_mem {d₁ : ↥(fourBusPartition.domesticNodes 1) → ℝ}
    (ha : 0 ≤ d₁ ⟨1, fb_dom1⟩) (hb : 0 ≤ d₁ ⟨2, fb_dom2⟩)
    (hsum : d₁ ⟨1, fb_dom1⟩ + d₁ ⟨2, fb_dom2⟩ ≤ 2) :
    ((fun _ : ↥(fourBusPartition.domesticNodes 1) ↦ (0 : ℝ)),
     (fun m : ↥(extendedNodes fourBusRingNetwork fourBusPartition 1) ↦
        if m.1 = 0 then 0 else if m.1 = 1 then -(d₁ ⟨1, fb_dom1⟩ + d₁ ⟨2, fb_dom2⟩) / 2
        else -(d₁ ⟨1, fb_dom1⟩ + 2 * d₁ ⟨2, fb_dom2⟩) / 2)) ∈
      zonalGroundedFeasibleSet fourBusRingNetwork fourBusPartition 0 1 d₁ := by
  set a := d₁ ⟨1, fb_dom1⟩
  set b := d₁ ⟨2, fb_dom2⟩
  have hext_u : (Finset.univ : Finset ↥(extendedNodes fourBusRingNetwork fourBusPartition 1)) =
      {⟨0, fb_ext1 0⟩, ⟨1, fb_ext1 1⟩, ⟨2, fb_ext1 2⟩, ⟨3, fb_ext1 3⟩} := by
    ext ⟨v, _⟩; match v with | 0 => simp | 1 => simp | 2 => simp | 3 => simp
  have hB := fb_busMatrix
  refine ⟨⟨fun _ ↦ by simp [fourBusRingNetwork], fun ℓ hℓ ↦ ?_, fun ⟨v, hv⟩ ↦ ?_⟩,
    fun _ ↦ by simp⟩
  · match ℓ, hℓ with
    | 0, _ =>
      change (-100 : ℝ) ≤ 2 * (0 - -(a + b) / 2) ∧ 2 * (0 - -(a + b) / 2) ≤ 100
      exact ⟨by linarith, by linarith⟩
    | 1, _ =>
      change (-100 : ℝ) ≤ 2 * (-(a + b) / 2 - -(a + 2 * b) / 2) ∧
        2 * (-(a + b) / 2 - -(a + 2 * b) / 2) ≤ 100
      exact ⟨by linarith, by linarith⟩
    | 2, _ =>
      change (-(1 / 100) : ℝ) ≤ 2 * (-(a + 2 * b) / 2 - -(a + 2 * b) / 2) ∧
        2 * (-(a + 2 * b) / 2 - -(a + 2 * b) / 2) ≤ 1 / 100
      norm_num
    | 3, hℓ => simp [mem_zoneLines_iff, fourBusRingNetwork, fourBusPartition] at hℓ
  · rw [hext_u, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
      Finset.sum_pair (by simp)]
    match v, hv with
    | 0, hv => simp [fourBusPartition] at hv
    | 1, _ =>
      simp only [↓reduceIte, show (1 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 0 by decide,
        show (2 : Fin 4) ≠ 1 by decide, show (3 : Fin 4) ≠ 0 by decide,
        show (3 : Fin 4) ≠ 1 by decide]
      rw [hB.1, hB.2.1, hB.2.2.1, hB.2.2.2.1]; change _ = 0 - a; ring
    | 2, _ =>
      simp only [↓reduceIte, show (1 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 0 by decide,
        show (2 : Fin 4) ≠ 1 by decide, show (3 : Fin 4) ≠ 0 by decide,
        show (3 : Fin 4) ≠ 1 by decide]
      rw [hB.2.2.2.2.1, hB.2.2.2.2.2.1, hB.2.2.2.2.2.2.1, hB.2.2.2.2.2.2.2]
      change _ = 0 - b; ring
    | 3, hv => simp [fourBusPartition] at hv

/-- Four-bus ring counterexample to the unqualified `max d_i` sensitivity bound with `β_ℓ = 2 > 1`
on every transmission line: both loads satisfy `BaseAssumption` and every load entry is at most
`11 / 10`, yet the global sensitivity of Zone `1`'s sub-problem query exceeds `11 / 10` (in fact
is at least `113 / 50`). -/
theorem counterexample_prop_global_sensitivity_fourBus :
    let dA : ↥(fourBusPartition.domesticNodes 1) → ℝ := fun _ ↦ 1 / 10
    let dB : ↥(fourBusPartition.domesticNodes 1) → ℝ :=
      fun i ↦ if i.1 = 1 then 1 / 10 else 11 / 10
    let U : Set (↥(fourBusPartition.domesticNodes 1) → ℝ) := {dA, dB}
    let Q := zonalSubproblemQuery fourBusRingNetwork fourBusPartition 0 1 1 0 0
    (∀ ℓ : Fin 4, 1 < fourBusRingNetwork.β ℓ) ∧
    BaseAssumption fourBusRingNetwork fourBusPartition 0 ![5, 1 / 10, 1 / 10, 5] ∧
    BaseAssumption fourBusRingNetwork fourBusPartition 0 ![5, 1 / 10, 11 / 10, 5] ∧
    (∀ d₁ ∈ U, ∀ i, d₁ i ≤ 11 / 10) ∧
    11 / 10 < opfGlobalSensitivity fourBusRingNetwork fourBusPartition 1 U 1 Q := by
  intro dA dB U Q
  have hbnd_u : (Finset.univ : Finset ↥(boundaryNodes fourBusRingNetwork fourBusPartition 1)) =
      {⟨0, fb_bnd1 0⟩, ⟨1, fb_bnd1 1⟩, ⟨2, fb_bnd1 2⟩, ⟨3, fb_bnd1 3⟩} := by
    ext ⟨v, _⟩; match v with | 0 => simp | 1 => simp | 2 => simp | 3 => simp
  have hβ : ∀ ℓ : Fin 4, 1 < fourBusRingNetwork.β ℓ := fun _ ↦ by simp [fourBusRingNetwork]
  have hBaseA : BaseAssumption fourBusRingNetwork fourBusPartition 0 ![5, 1 / 10, 1 / 10, 5] :=
    baseAssumption_fourBusRing fun i ↦ by fin_cases i <;> norm_num
  have hBaseB : BaseAssumption fourBusRingNetwork fourBusPartition 0 ![5, 1 / 10, 11 / 10, 5] :=
    baseAssumption_fourBusRing fun i ↦ by fin_cases i <;> norm_num
  have hload_le : ∀ d₁ ∈ U, ∀ i, d₁ i ≤ 11 / 10 := by
    rintro d₁ (rfl | rfl) ⟨v, hv⟩
    · norm_num [dA]
    · match v, hv with
      | 0, hv => simp [fourBusPartition] at hv
      | 1, _ => norm_num [dB]
      | 2, _ => norm_num [dB]
      | 3, hv => simp [fourBusPartition] at hv
  have hcandA := fourBusRing_zeroGen_cand_mem (d₁ := dA) (by norm_num [dA]) (by norm_num [dA])
    (by norm_num [dA])
  have hcandB := fourBusRing_zeroGen_cand_mem (d₁ := dB) (by norm_num [dB]) (by norm_num [dB])
    (by norm_num [dB])
  obtain ⟨xA, hxA, _, hqA⟩ := exists_minimizer_zonalSubproblemQuery
    (net := fourBusRingNetwork) (part := fourBusPartition) (ref := 0) (z := 1) (ρ := 1) 0 0
    (isCompact_zonalGrounded_fourBusRing 1 dA) ⟨_, hcandA⟩
    (fun _ ↦ by simp [fourBusRingNetwork]) (by norm_num)
  obtain ⟨xB, hxB, hminB, hqB⟩ := exists_minimizer_zonalSubproblemQuery
    (net := fourBusRingNetwork) (part := fourBusPartition) (ref := 0) (z := 1) (ρ := 1) 0 0
    (isCompact_zonalGrounded_fourBusRing 1 dB) ⟨_, hcandB⟩
    (fun _ ↦ by simp [fourBusRingNetwork]) (by norm_num)
  have hleB : zonalSubproblemObj fourBusRingNetwork fourBusPartition 1 1 0 0 xB ≤
      zonalSubproblemObj fourBusRingNetwork fourBusPartition 1 1 0 0 _ := hminB hcandB
  rw [fourBusRing_obj_eval hxB, fourBusRing_obj_eval hcandB] at hleB
  simp only [↓reduceIte, dB, show (1 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 0 by decide,
    show (2 : Fin 4) ≠ 1 by decide, show (3 : Fin 4) ≠ 0 by decide,
    show (3 : Fin 4) ≠ 1 by decide] at hleB
  have hpA1_nn : 0 ≤ xA.1 ⟨1, fb_dom1⟩ := by
    simpa [fourBusRingNetwork] using (hxA.1.1 ⟨1, fb_dom1⟩).1
  have hpA2_nn : 0 ≤ xA.1 ⟨2, fb_dom2⟩ := by
    simpa [fourBusRingNetwork] using (hxA.1.1 ⟨2, fb_dom2⟩).1
  have hpB1_nn : 0 ≤ xB.1 ⟨1, fb_dom1⟩ := by
    simpa [fourBusRingNetwork] using (hxB.1.1 ⟨1, fb_dom1⟩).1
  have hpB2_nn : 0 ≤ xB.1 ⟨2, fb_dom2⟩ := by
    simpa [fourBusRingNetwork] using (hxB.1.1 ⟨2, fb_dom2⟩).1
  have hpB1_ub : xB.1 ⟨1, fb_dom1⟩ ≤ 4 / 100 := by
    nlinarith [sq_nonneg (xB.1 ⟨2, fb_dom2⟩), sq_nonneg (xB.2 ⟨1, fb_ext1 1⟩),
      sq_nonneg (xB.2 ⟨2, fb_ext1 2⟩), sq_nonneg (xB.2 ⟨3, fb_ext1 3⟩)]
  have hpB2_ub : xB.1 ⟨2, fb_dom2⟩ ≤ 4 / 100 := by
    nlinarith [sq_nonneg (xB.1 ⟨1, fb_dom1⟩), sq_nonneg (xB.2 ⟨1, fb_ext1 1⟩),
      sq_nonneg (xB.2 ⟨2, fb_ext1 2⟩), sq_nonneg (xB.2 ⟨3, fb_ext1 3⟩)]
  obtain ⟨_, hAb1, hAb2, _, hAf2u⟩ := fourBusRing_zone1_equations hxA
  obtain ⟨_, hBb1, hBb2, hBf2l, _⟩ := fourBusRing_zone1_equations hxB
  simp only [dA] at hAb1 hAb2
  simp only [dB, ↓reduceIte, show (2 : Fin 4) ≠ 1 by decide] at hBb1 hBb2
  have hθA1 : -(11 / 100 : ℝ) ≤ xA.2 ⟨1, fb_ext1 1⟩ := by linarith
  have hθA2 : -(16 / 100 : ℝ) ≤ xA.2 ⟨2, fb_ext1 2⟩ := by linarith
  have hθA3 : -(17 / 100 : ℝ) ≤ xA.2 ⟨3, fb_ext1 3⟩ := by linarith
  have hθB1 : xB.2 ⟨1, fb_ext1 1⟩ ≤ -(55 / 100 : ℝ) := by linarith
  have hθB2 : xB.2 ⟨2, fb_ext1 2⟩ ≤ -(108 / 100 : ℝ) := by linarith
  have hθB3 : xB.2 ⟨3, fb_ext1 3⟩ ≤ -(107 / 100 : ℝ) := by linarith
  have hadj : opfLoadAdj fourBusPartition 1 1 dA dB := by
    rw [opfLoadAdj_iff, coordAlphaAdj_iff]
    refine ⟨⟨2, fb_dom2⟩, by norm_num [dA, dB], fun ⟨v, hv⟩ hne ↦ ?_⟩
    match v, hv with
    | 0, hv => simp [fourBusPartition] at hv
    | 1, _ => simp [dA, dB]
    | 2, _ => exact absurd rfl hne
    | 3, hv => simp [fourBusPartition] at hv
  have hBdd : BddAbove (globalL1SensitivitySet U (opfLoadAdj fourBusPartition 1 1) Q) := by
    refine ⟨vecL1Dist (Q dA) (Q dB), ?_⟩
    rintro r ⟨d₁, hd₁, d₂, hd₂, _, rfl⟩
    rcases hd₁ with rfl | rfl <;> rcases hd₂ with rfl | rfl
    · rw [vecL1Dist_self]; exact vecL1Dist_nonneg _ _
    · exact le_rfl
    · rw [vecL1Dist_comm]
    · rw [vecL1Dist_self]; exact vecL1Dist_nonneg _ _
  have hdist : 113 / 50 ≤ vecL1Dist (Q dA) (Q dB) := by
    rw [vecL1Dist_def, hbnd_u, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
      Finset.sum_pair (by simp)]
    dsimp only [Q]
    rw [← hqA, ← hqB]
    simp only [restrictToBoundary_apply]
    have h0_nn : 0 ≤ |xA.2 ⟨0, fb_ext1 0⟩ - xB.2 ⟨0, fb_ext1 0⟩| := abs_nonneg _
    have h1_ge : 44 / 100 ≤ |xA.2 ⟨1, fb_ext1 1⟩ - xB.2 ⟨1, fb_ext1 1⟩| :=
      le_trans (by linarith) (le_abs_self _)
    have h2_ge : 92 / 100 ≤ |xA.2 ⟨2, fb_ext1 2⟩ - xB.2 ⟨2, fb_ext1 2⟩| :=
      le_trans (by linarith) (le_abs_self _)
    have h3_ge : 90 / 100 ≤ |xA.2 ⟨3, fb_ext1 3⟩ - xB.2 ⟨3, fb_ext1 3⟩| :=
      le_trans (by linarith) (le_abs_self _)
    linarith
  have hsens : 11 / 10 < opfGlobalSensitivity fourBusRingNetwork fourBusPartition 1 U 1 Q := by
    rw [opfGlobalSensitivity_def]
    have hle := vecL1Dist_le_globalL1Sensitivity (Set.mem_insert dA {dB})
      (Set.mem_insert_of_mem dA rfl) hadj hBdd
    linarith
  exact ⟨hβ, hBaseA, hBaseB, hload_le, hsens⟩

end Counterexamples

end Papers.arxiv_1910_10136
