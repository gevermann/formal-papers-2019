module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: James Shaw and Georges Kesserwani,
"Stochastic Galerkin finite volume shallow flow model: well-balanced treatment over uncertain
topography", arXiv:1907.06421v1 (staged preprint dated 2019-07-15),
https://arxiv.org/abs/1907.06421. Original paper copyright (c) 2019 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md.
-/

public import Papers.arxiv_1907_06421.DeterministicModel
public import Papers.arxiv_1907_06421.PolynomialChaos
public import Papers.arxiv_1907_06421.UncertainTopography

/-!
# Stochastic Galerkin Shallow Water Formulation, Well-Balancing, and Uniform Uncertainty Invariance

This module formalizes the stochastic Galerkin finite volume shallow water model over uncertain
topography from Shaw and Kesserwani (`arXiv:1907.06421`), its exact and Gauss–Hermite quadrature
well-balanced lake-at-rest theorems, and its invariance under spatially uniform bathymetric
uncertainty.

## Main declarations

* Modal expansions & reconstructions: `Papers.arxiv_1907_06421.pcFlowEval`,
  `Papers.arxiv_1907_06421.pcEnsembleAvgFlow`,
  `Papers.arxiv_1907_06421.pcEval_interfaceBed`,
  `Papers.arxiv_1907_06421.interfaceBed_coeff_unique`, `Papers.arxiv_1907_06421.pcLakeState`,
  `Papers.arxiv_1907_06421.pcFreeSurface`,
  `Papers.arxiv_1907_06421.depth_coeff_eq_sub_freeSurface`,
  `Papers.arxiv_1907_06421.depth_coeff_eq_of_pcEval`,
  `Papers.arxiv_1907_06421.pcMoment_two_depth_eq_bed_of_det_surface`,
  `Papers.arxiv_1907_06421.pcMoment_two_surface_eq_bed_of_det_depth`,
  `Papers.arxiv_1907_06421.pcReconstructDepthLeft`,
  `Papers.arxiv_1907_06421.pcReconstructDepthRight`,
  `Papers.arxiv_1907_06421.pcReconstructLeft`,
  `Papers.arxiv_1907_06421.pcReconstructRight`.
* Flux/source projections & evolution: `Papers.arxiv_1907_06421.pcInterfaceFlux`,
  `Papers.arxiv_1907_06421.pcRandomSource`, `Papers.arxiv_1907_06421.pcSourceProj`,
  `Papers.arxiv_1907_06421.pcEnsembleAvg_pcRandomSource_eq_pcSourceProj`,
  `Papers.arxiv_1907_06421.pcFluxProj`, `Papers.arxiv_1907_06421.pcFluxQuadProj`,
  `Papers.arxiv_1907_06421.sgStep`, `Papers.arxiv_1907_06421.sgQuadStep`,
  `Papers.arxiv_1907_06421.sgStep_zero_order`,
  `Papers.arxiv_1907_06421.sgQuadStep_zero_order`.
* Well-balanced lake-at-rest theory: `Papers.arxiv_1907_06421.pcTriple_quadratic_diff_factor`,
  `Papers.arxiv_1907_06421.lakeAtRest_momentum_balance`,
  `Papers.arxiv_1907_06421.sgStep_lakeAtRest`,
  `Papers.arxiv_1907_06421.sgStep_roeFlux_lakeAtRest`,
  `Papers.arxiv_1907_06421.sgStep_iterate_lakeAtRest`,
  `Papers.arxiv_1907_06421.sgQuadStep_lakeAtRest_of_pos`,
  `Papers.arxiv_1907_06421.sgQuadStep_gaussianBed_lakeAtRest_of_pos`,
  `Papers.arxiv_1907_06421.sgQuadStep_gaussianBed_iterate_lakeAtRest_of_pos`,
  `Papers.arxiv_1907_06421.sgQuadStep_roeFlux_gaussianBed_iterate_lakeAtRest`,
  `Papers.arxiv_1907_06421.sgQuadStep_roeFlux_test1Bed_iterate_lakeAtRest`.
* Uniform bathymetric uncertainty invariance:
  `Papers.arxiv_1907_06421.sgStep_eq_detStep_of_uniformBedUncertainty`,
  `Papers.arxiv_1907_06421.sgQuadStep_eq_detStep_of_uniformBedUncertainty`,
  `Papers.arxiv_1907_06421.sgQuadStep_steady_of_detSteady_uniformBedUncertainty`.

## Source correspondence

* `method.tex`, lines 144–246, and `software.tex`, line 23: `\eqref{eqn:pc-expansion}`,
  `\eqref{eqn:h-eta-z}`, `\eqref{eqn:random-source}`, `\eqref{eqn:swe-pc}`, `\eqref{eqn:pc-flux}`,
  `\eqref{eqn:pc-source}`, and `--degree 0` deterministic reduction.
* `cproperty.tex`, lines 1–142: `\eqref{eqn:momentum-balance-separate}`–`\eqref{eqn:momentum-flux}`.
* `tsengSteadyState.tex`, lines 31–39: steady-state flow with spatially uniform bed uncertainty.
-/

@[expose] public section

namespace Papers.arxiv_1907_06421

open Finset Polynomial

/-! ### 1. Modal Flow Expansions, Surface Elevation, and Reconstructed States -/

section ModalExpansions

variable (P : ℕ) (U UL UR : ℕ → FlowVec) (η₀ : ℝ) (η z zL zR : ℕ → ℝ) (p : ℕ) (ξ : ℝ)

/-- Pointwise evaluation $\sum_{p=0}^P \mathbf{U}_p \Phi_p(\xi)$ (`\eqref{eqn:pc-expansion}`). -/
noncomputable def pcFlowEval : FlowVec :=
  ⟨pcEval P (fun p ↦ (U p).h) ξ, pcEval P (fun p ↦ (U p).q) ξ⟩
theorem pcFlowEval_def :
    pcFlowEval P U ξ = ⟨pcEval P (fun p ↦ (U p).h) ξ, pcEval P (fun p ↦ (U p).q) ξ⟩ := rfl
@[simp] theorem pcFlowEval_h : (pcFlowEval P U ξ).h = pcEval P (fun p ↦ (U p).h) ξ := rfl
@[simp] theorem pcFlowEval_q : (pcFlowEval P U ξ).q = pcEval P (fun p ↦ (U p).q) ξ := rfl
@[simp] theorem pcFlowEval_zero_order : pcFlowEval 0 U ξ = U 0 := by ext <;> simp

/-- Vector basis sum representation `\eqref{eqn:pc-expansion}`. -/
theorem pcFlowEval_eq_sum :
    pcFlowEval P U ξ = ∑ p ∈ range (P + 1), (pcBasis p).eval ξ • U p := by
  ext <;> simp only [pcFlowEval_h, pcFlowEval_q, pcEval_def, FlowVec.sum_h, FlowVec.sum_q,
    FlowVec.smul_h, FlowVec.smul_q] <;> exact sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma pcEval_congr_modes {P : ℕ} {A B : ℕ → ℝ} (h : ∀ p ≤ P, A p = B p) (ξ : ℝ) :
    pcEval P A ξ = pcEval P B ξ := by
  rw [pcEval_def, pcEval_def]
  exact sum_congr rfl fun p hp ↦ by rw [h p (Nat.lt_succ_iff.mp (mem_range.mp hp))]

private lemma pcFlowEval_congr_modes {P : ℕ} {U₁ U₂ : ℕ → FlowVec}
    (h : ∀ p ≤ P, U₁ p = U₂ p) (ξ : ℝ) : pcFlowEval P U₁ ξ = pcFlowEval P U₂ ξ := by
  ext
  · exact pcEval_congr_modes (fun p hp ↦ congrArg FlowVec.h (h p hp)) ξ
  · exact pcEval_congr_modes (fun p hp ↦ congrArg FlowVec.q (h p hp)) ξ

private lemma pcEval_of_pos_eq_zero {P : ℕ} {A : ℕ → ℝ}
    (hA : ∀ p, 1 ≤ p → p ≤ P → A p = 0) (ξ : ℝ) : pcEval P A ξ = A 0 := by
  rw [pcEval_congr_modes (P := P) (B := detSurfacePcCoeff (A 0)) (fun p hp ↦ by
    rcases Nat.eq_zero_or_pos p with rfl | hpos
    · exact (detSurfacePcCoeff_zero (A 0)).symm
    · rw [hA p hpos hp, detSurfacePcCoeff_of_pos hpos]) ξ, pcEval_detSurfacePcCoeff]

private lemma pcFlowEval_of_pos_eq_zero {P : ℕ} {U : ℕ → FlowVec}
    (hU : ∀ p, 1 ≤ p → p ≤ P → U p = 0) (ξ : ℝ) : pcFlowEval P U ξ = U 0 := by
  ext
  · exact pcEval_of_pos_eq_zero (fun p h1 h2 ↦ by rw [hU p h1 h2, FlowVec.zero_h]) ξ
  · exact pcEval_of_pos_eq_zero (fun p h1 h2 ↦ by rw [hU p h1 h2, FlowVec.zero_q]) ξ

/-- Componentwise Gaussian ensemble average $\langle \mathbf{f}(\xi) \rangle$. -/
noncomputable def pcEnsembleAvgFlow (f : ℝ → FlowVec) : FlowVec :=
  ⟨ensembleAvg (fun ξ ↦ (f ξ).h), ensembleAvg (fun ξ ↦ (f ξ).q)⟩
theorem pcEnsembleAvgFlow_def (f : ℝ → FlowVec) :
    pcEnsembleAvgFlow f = ⟨ensembleAvg (fun ξ ↦ (f ξ).h), ensembleAvg (fun ξ ↦ (f ξ).q)⟩ := rfl
@[simp] theorem pcEnsembleAvgFlow_h (f : ℝ → FlowVec) :
    (pcEnsembleAvgFlow f).h = ensembleAvg (fun ξ ↦ (f ξ).h) := rfl
@[simp] theorem pcEnsembleAvgFlow_q (f : ℝ → FlowVec) :
    (pcEnsembleAvgFlow f).q = ensembleAvg (fun ξ ↦ (f ξ).q) := rfl
@[simp] theorem pcEnsembleAvgFlow_const (V : FlowVec) : pcEnsembleAvgFlow (fun _ ↦ V) = V := by
  ext <;> simp
@[simp] theorem pcEnsembleAvgFlow_pcFlowEval : pcEnsembleAvgFlow (pcFlowEval P U) = U 0 := by
  ext <;> simp

/-- Pointwise evaluation of modal averaged interface topography matches `interfaceBed`. -/
theorem pcEval_interfaceBed :
    pcEval P (fun p ↦ interfaceBed (zL p) (zR p)) ξ =
      interfaceBed (pcEval P zL ξ) (pcEval P zR ξ) := by
  rw [show (fun p ↦ interfaceBed (zL p) (zR p)) = fun p ↦ (1 / 2 : ℝ) * (zL p + zR p) from
    funext fun _ ↦ by rw [interfaceBed_def]; ring, pcEval_const_mul, pcEval_add, interfaceBed_def]
  ring

/-- Wiener–Hermite orthogonality uniquely determines $z^\star_p = (z_{L,p} + z_{R,p}) / 2$ for
$0 \le p \le P$ (`method.tex`, line 167). -/
theorem interfaceBed_coeff_unique {P : ℕ} {zStar zL zR : ℕ → ℝ}
    (h : ∀ ξ, pcEval P zStar ξ = interfaceBed (pcEval P zL ξ) (pcEval P zR ξ))
    {p : ℕ} (hp : p ≤ P) : zStar p = interfaceBed (zL p) (zR p) :=
  eq_of_pcEval_eq (fun ξ ↦ (h ξ).trans (pcEval_interfaceBed P zL zR ξ).symm) hp

/-- Modal Polynomial Chaos coefficients of a stochastic lake-at-rest state (`cproperty.tex`,
lines 5–11). -/
def pcLakeState : FlowVec := lakeState (detSurfacePcCoeff η₀ p) (z p)
theorem pcLakeState_def : pcLakeState η₀ z p = lakeState (detSurfacePcCoeff η₀ p) (z p) := rfl
@[simp] theorem pcLakeState_h : (pcLakeState η₀ z p).h = initLakeDepthPcCoeff η₀ z p := by
  rw [pcLakeState_def, lakeState_h, initLakeDepthPcCoeff_def]
@[simp] theorem pcLakeState_q : (pcLakeState η₀ z p).q = 0 := by rw [pcLakeState_def, lakeState_q]
@[simp] theorem pcFlowEval_pcLakeState :
    pcFlowEval P (pcLakeState η₀ z) ξ = lakeState η₀ (pcEval P z ξ) := by
  ext; · simp [pcEval_initLakeDepthPcCoeff]
  · simp [pcEval_def]

/-- Modal free-surface elevation coefficients $\eta_p = h_p + z_p$ (`\eqref{eqn:h-eta-z}`). -/
def pcFreeSurface : ℝ := freeSurface (U p) (z p)
theorem pcFreeSurface_def : pcFreeSurface U z p = freeSurface (U p) (z p) := rfl
@[simp] theorem pcFreeSurface_eq_add : pcFreeSurface U z p = (U p).h + z p := by
  rw [pcFreeSurface_def, freeSurface_def]

/-- Free-surface mode recovery for `lakeState`. -/
theorem pcFreeSurface_lakeState : pcFreeSurface (fun q ↦ lakeState (η q) (z q)) z p = η p := by simp

/-- Free-surface mode recovery for `pcLakeState`: recovers `detSurfacePcCoeff η₀ p`. -/
theorem pcFreeSurface_pcLakeState :
    pcFreeSurface (pcLakeState η₀ z) z p = detSurfacePcCoeff η₀ p := by
  simp [initLakeDepthPcCoeff_def]

/-- Pointwise evaluation of `pcFreeSurface U z` agrees with `freeSurface`. -/
theorem pcEval_pcFreeSurface :
    pcEval P (pcFreeSurface U z) ξ = freeSurface (pcFlowEval P U ξ) (pcEval P z ξ) := by
  rw [show pcFreeSurface U z = fun p ↦ (U p).h + z p from funext (pcFreeSurface_eq_add U z),
    pcEval_add, freeSurface_def, pcFlowEval_h]

/-- Modal depth–free-surface–topography identity `\eqref{eqn:h-eta-z}`: $h_p = \eta_p - z_p$. -/
theorem depth_coeff_eq_sub_freeSurface : (U p).h = pcFreeSurface U z p - z p := by simp

/-- Derivation of `\eqref{eqn:h-eta-z}` ($h_p = \eta_p - z_p$ for $0 \le p \le P$) from
$h(\xi) + z(\xi) = \eta(\xi)$ via Wiener–Hermite orthogonality. -/
theorem depth_coeff_eq_of_pcEval {P : ℕ} {h η z : ℕ → ℝ}
    (hrel : ∀ ξ, pcEval P h ξ + pcEval P z ξ = pcEval P η ξ) {p : ℕ} (hp : p ≤ P) :
    h p = η p - z p :=
  eq_of_pcEval_eq (B := fun q ↦ η q - z q) (fun ξ ↦ by linarith [hrel ξ, pcEval_sub P η z ξ]) hp

/-- Water-depth variance equals topographic variance when $\eta_p = 0$ for $1 \le p \le P$. -/
theorem pcMoment_two_depth_eq_bed_of_det_surface {P : ℕ} {U : ℕ → FlowVec} {z : ℕ → ℝ}
    (hη : ∀ p, 1 ≤ p → p ≤ P → pcFreeSurface U z p = 0) :
    pcMoment 2 (pcEval P (fun p ↦ (U p).h)) = pcMoment 2 (pcEval P z) := by
  rw [pcMoment_two_pcEval, pcMoment_two_pcEval]; refine sum_congr rfl fun p hp ↦ ?_
  have hsub := depth_coeff_eq_sub_freeSurface U z p
  rw [hη p (mem_Icc.mp hp).1 (mem_Icc.mp hp).2, zero_sub] at hsub; rw [hsub, neg_sq]

/-- Free-surface variance equals topographic variance when $h_p = 0$ for $1 \le p \le P$. -/
theorem pcMoment_two_surface_eq_bed_of_det_depth {P : ℕ} {U : ℕ → FlowVec} {z : ℕ → ℝ}
    (hh : ∀ p, 1 ≤ p → p ≤ P → (U p).h = 0) :
    pcMoment 2 (pcEval P (pcFreeSurface U z)) = pcMoment 2 (pcEval P z) := by
  rw [pcMoment_two_pcEval, pcMoment_two_pcEval]; refine sum_congr rfl fun p hp ↦ ?_
  rw [pcFreeSurface_eq_add, hh p (mem_Icc.mp hp).1 (mem_Icc.mp hp).2, zero_add]

/-- Left-side modal reconstructed interface water depth $h^{-,\star}_{i+1/2,p}$. -/
noncomputable def pcReconstructDepthLeft : ℝ :=
  reconstructDepth (UL p) (zL p) (interfaceBed (zL p) (zR p))
theorem pcReconstructDepthLeft_def : pcReconstructDepthLeft UL zL zR p =
    reconstructDepth (UL p) (zL p) (interfaceBed (zL p) (zR p)) := rfl

/-- Right-side modal reconstructed interface water depth $h^{+,\star}_{i+1/2,p}$. -/
noncomputable def pcReconstructDepthRight : ℝ :=
  reconstructDepth (UR p) (zR p) (interfaceBed (zL p) (zR p))
theorem pcReconstructDepthRight_def : pcReconstructDepthRight UR zL zR p =
    reconstructDepth (UR p) (zR p) (interfaceBed (zL p) (zR p)) := rfl

@[simp] theorem pcReconstructDepthLeft_lakeState :
    pcReconstructDepthLeft (fun q ↦ lakeState (η q) (zL q)) zL zR p =
      η p - interfaceBed (zL p) (zR p) := by
  rw [pcReconstructDepthLeft_def, reconstructDepth_lakeState]
@[simp] theorem pcReconstructDepthRight_lakeState :
    pcReconstructDepthRight (fun q ↦ lakeState (η q) (zR q)) zL zR p =
      η p - interfaceBed (zL p) (zR p) := by
  rw [pcReconstructDepthRight_def, reconstructDepth_lakeState]

/-- Pointwise evaluation of `pcReconstructDepthLeft` matches `(reconstructLeft ...).h`. -/
theorem pcEval_pcReconstructDepthLeft :
    pcEval P (pcReconstructDepthLeft UL zL zR) ξ =
      (reconstructLeft (pcFlowEval P UL ξ) (pcEval P zL ξ) (pcEval P zR ξ)).h := by
  rw [show pcReconstructDepthLeft UL zL zR =
      fun p ↦ pcFreeSurface UL zL p - interfaceBed (zL p) (zR p) from
        funext fun _ ↦ by rw [pcReconstructDepthLeft_def, reconstructDepth_def, pcFreeSurface_def],
    pcEval_sub, pcEval_pcFreeSurface, pcEval_interfaceBed, reconstructLeft_h, reconstructDepth_def]

/-- Pointwise evaluation of `pcReconstructDepthRight` matches `(reconstructRight ...).h`. -/
theorem pcEval_pcReconstructDepthRight :
    pcEval P (pcReconstructDepthRight UR zL zR) ξ =
      (reconstructRight (pcFlowEval P UR ξ) (pcEval P zL ξ) (pcEval P zR ξ)).h := by
  rw [show pcReconstructDepthRight UR zL zR =
      fun p ↦ pcFreeSurface UR zR p - interfaceBed (zL p) (zR p) from
        funext fun _ ↦ by rw [pcReconstructDepthRight_def, reconstructDepth_def, pcFreeSurface_def],
    pcEval_sub, pcEval_pcFreeSurface, pcEval_interfaceBed, reconstructRight_h, reconstructDepth_def]

/-- Left-side modal surface gradient Riemann state $\mathbf{U}^{-,\star}_{i+1/2,p}$. -/
noncomputable def pcReconstructLeft : FlowVec :=
  ⟨pcReconstructDepthLeft UL zL zR p,
    galerkinProj
      (fun ξ ↦ (reconstructLeft (pcFlowEval P UL ξ) (pcEval P zL ξ) (pcEval P zR ξ)).q) p⟩
theorem pcReconstructLeft_def : pcReconstructLeft P UL zL zR p = ⟨pcReconstructDepthLeft UL zL zR p,
    galerkinProj
      (fun ξ ↦ (reconstructLeft (pcFlowEval P UL ξ) (pcEval P zL ξ) (pcEval P zR ξ)).q) p⟩ := rfl
@[simp] theorem pcReconstructLeft_h :
    (pcReconstructLeft P UL zL zR p).h = pcReconstructDepthLeft UL zL zR p := rfl
@[simp] theorem pcReconstructLeft_q : (pcReconstructLeft P UL zL zR p).q = galerkinProj
    (fun ξ ↦ (reconstructLeft (pcFlowEval P UL ξ) (pcEval P zL ξ) (pcEval P zR ξ)).q) p := rfl

/-- Right-side modal surface gradient Riemann state $\mathbf{U}^{+,\star}_{i+1/2,p}$. -/
noncomputable def pcReconstructRight : FlowVec :=
  ⟨pcReconstructDepthRight UR zL zR p,
    galerkinProj
      (fun ξ ↦ (reconstructRight (pcFlowEval P UR ξ) (pcEval P zL ξ) (pcEval P zR ξ)).q) p⟩
theorem pcReconstructRight_def :
    pcReconstructRight P UR zL zR p = ⟨pcReconstructDepthRight UR zL zR p, galerkinProj
      (fun ξ ↦ (reconstructRight (pcFlowEval P UR ξ) (pcEval P zL ξ) (pcEval P zR ξ)).q) p⟩ := rfl
@[simp] theorem pcReconstructRight_h :
    (pcReconstructRight P UR zL zR p).h = pcReconstructDepthRight UR zL zR p := rfl
@[simp] theorem pcReconstructRight_q : (pcReconstructRight P UR zL zR p).q = galerkinProj
    (fun ξ ↦ (reconstructRight (pcFlowEval P UR ξ) (pcEval P zL ξ) (pcEval P zR ξ)).q) p := rfl

private lemma galerkinProj_const (c : ℝ) (p : ℕ) :
    galerkinProj (fun _ ↦ c) p = if p = 0 then c else 0 := by
  rw [galerkinProj_def, ensembleAvg_const_mul]
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp
  · rw [ensembleAvg_pcBasis_of_pos hp, mul_zero, zero_div, ite_eq_right hp.ne']

private lemma pcFlowEval_lakeState_of_modes {P : ℕ} {U : ℕ → FlowVec} {η z : ℕ → ℝ}
    (hU : ∀ r ≤ P, U r = lakeState (η r) (z r)) (ξ : ℝ) :
    pcFlowEval P U ξ = lakeState (pcEval P η ξ) (pcEval P z ξ) := by
  rw [pcFlowEval_congr_modes hU ξ]
  ext
  · simp [pcEval_sub]
  · simp [pcEval_def]

/-- Under lake-at-rest, `pcReconstructLeft` at mode `p ≤ P` equals $[\eta_p - z^\star_p, 0]^T$. -/
theorem pcReconstructLeft_lakeAtRest {P : ℕ} {UL : ℕ → FlowVec} {η zL zR : ℕ → ℝ}
    (hUL : ∀ r ≤ P, UL r = lakeState (η r) (zL r)) {p : ℕ} (hp : p ≤ P) :
    pcReconstructLeft P UL zL zR p = lakeState (η p) (interfaceBed (zL p) (zR p)) := by
  ext
  · rw [pcReconstructLeft_h, pcReconstructDepthLeft_def, hUL p hp, reconstructDepth_lakeState,
      lakeState_h]
  · rw [pcReconstructLeft_q, show (fun ξ ↦ (reconstructLeft (pcFlowEval P UL ξ) (pcEval P zL ξ)
        (pcEval P zR ξ)).q) = fun _ ↦ 0 from funext fun ξ ↦ by
        rw [pcFlowEval_lakeState_of_modes hUL ξ, reconstructLeft_lakeState],
      galerkinProj_const, lakeState_q, ite_self]

/-- Under lake-at-rest, `pcReconstructRight` at mode `p ≤ P` equals $[\eta_p - z^\star_p, 0]^T$. -/
theorem pcReconstructRight_lakeAtRest {P : ℕ} {UR : ℕ → FlowVec} {η zL zR : ℕ → ℝ}
    (hUR : ∀ r ≤ P, UR r = lakeState (η r) (zR r)) {p : ℕ} (hp : p ≤ P) :
    pcReconstructRight P UR zL zR p = lakeState (η p) (interfaceBed (zL p) (zR p)) := by
  ext
  · rw [pcReconstructRight_h, pcReconstructDepthRight_def, hUR p hp, reconstructDepth_lakeState,
      lakeState_h]
  · rw [pcReconstructRight_q, show (fun ξ ↦ (reconstructRight (pcFlowEval P UR ξ) (pcEval P zL ξ)
        (pcEval P zR ξ)).q) = fun _ ↦ 0 from funext fun ξ ↦ by
        rw [pcFlowEval_lakeState_of_modes hUR ξ, reconstructRight_lakeState],
      galerkinProj_const, lakeState_q, ite_self]

/-- Pointwise evaluation of `pcReconstructLeft` on lake-at-rest yields
$[\eta(\xi) - z^\star(\xi), 0]^T$. -/
theorem pcFlowEval_pcReconstructLeft_lakeAtRest {P : ℕ} {UL : ℕ → FlowVec} {η zL zR : ℕ → ℝ}
    (hUL : ∀ r ≤ P, UL r = lakeState (η r) (zL r)) (ξ : ℝ) :
    pcFlowEval P (pcReconstructLeft P UL zL zR) ξ =
      lakeState (pcEval P η ξ) (interfaceBed (pcEval P zL ξ) (pcEval P zR ξ)) := by
  rw [pcFlowEval_lakeState_of_modes (fun r hr ↦ pcReconstructLeft_lakeAtRest hUL hr) ξ,
    pcEval_interfaceBed]

/-- Pointwise evaluation of `pcReconstructRight` on lake-at-rest yields
$[\eta(\xi) - z^\star(\xi), 0]^T$. -/
theorem pcFlowEval_pcReconstructRight_lakeAtRest {P : ℕ} {UR : ℕ → FlowVec} {η zL zR : ℕ → ℝ}
    (hUR : ∀ r ≤ P, UR r = lakeState (η r) (zR r)) (ξ : ℝ) :
    pcFlowEval P (pcReconstructRight P UR zL zR) ξ =
      lakeState (pcEval P η ξ) (interfaceBed (pcEval P zL ξ) (pcEval P zR ξ)) := by
  rw [pcFlowEval_lakeState_of_modes (fun r hr ↦ pcReconstructRight_lakeAtRest hUR hr) ξ,
    pcEval_interfaceBed]

@[simp] theorem pcReconstructLeft_zero_order :
    pcReconstructLeft 0 UL zL zR 0 = reconstructLeft (UL 0) (zL 0) (zR 0) := by
  ext; · rw [pcReconstructLeft_h, pcReconstructDepthLeft_def, reconstructLeft_h]
  · simp [galerkinProj_const]

@[simp] theorem pcReconstructRight_zero_order :
    pcReconstructRight 0 UR zL zR 0 = reconstructRight (UR 0) (zL 0) (zR 0) := by
  ext; · rw [pcReconstructRight_h, pcReconstructDepthRight_def, reconstructRight_h]
  · simp [galerkinProj_const]

end ModalExpansions

/-! ### 2. Random Flux, Random Source, and Stochastic Galerkin Evolution Equations -/

section EvolutionEquations

variable (Ftilde : FlowVec → FlowVec → FlowVec) (g dt dx : ℝ) (P N : ℕ)
  (UL UR U_i : ℕ → FlowVec) (zL zR z_im1 z_i z_ip1 : ℕ → ℝ)
  (U : ℤ → ℕ → FlowVec) (z : ℤ → ℕ → ℝ) (i : ℤ) (l : ℕ) (ξ : ℝ)

/-- Random numerical interface flux $\tilde{\mathbf{F}}_{i+1/2}^{(n)}(\xi)$ (`method.tex`,
lines 183–188). -/
noncomputable def pcInterfaceFlux : FlowVec :=
  Ftilde (pcFlowEval P (pcReconstructLeft P UL zL zR) ξ)
    (pcFlowEval P (pcReconstructRight P UR zL zR) ξ)
theorem pcInterfaceFlux_def : pcInterfaceFlux Ftilde P UL UR zL zR ξ =
    Ftilde (pcFlowEval P (pcReconstructLeft P UL zL zR) ξ)
      (pcFlowEval P (pcReconstructRight P UR zL zR) ξ) := rfl
@[simp] theorem pcInterfaceFlux_zero_order : pcInterfaceFlux Ftilde 0 UL UR zL zR ξ =
    Ftilde (reconstructLeft (UL 0) (zL 0) (zR 0)) (reconstructRight (UR 0) (zL 0) (zR 0)) := by
  simp [pcInterfaceFlux_def]

/-- Random centered bed-slope source vector (`\eqref{eqn:random-source}`). -/
noncomputable def pcRandomSource : FlowVec :=
  ⟨0, -(g / dx) *
    pcEval P (fun p ↦
      (pcReconstructDepthRight U_i z_im1 z_i p + pcReconstructDepthLeft U_i z_i z_ip1 p) / 2) ξ *
    pcEval P (fun s ↦ interfaceBed (z_i s) (z_ip1 s) - interfaceBed (z_im1 s) (z_i s)) ξ⟩
theorem pcRandomSource_def : pcRandomSource g dx P U_i z_im1 z_i z_ip1 ξ = ⟨0, -(g / dx) *
    pcEval P (fun p ↦ (pcReconstructDepthRight U_i z_im1 z_i p +
      pcReconstructDepthLeft U_i z_i z_ip1 p) / 2) ξ *
    pcEval P (fun s ↦ interfaceBed (z_i s) (z_ip1 s) - interfaceBed (z_im1 s) (z_i s)) ξ⟩ := rfl
@[simp] theorem pcRandomSource_h : (pcRandomSource g dx P U_i z_im1 z_i z_ip1 ξ).h = 0 := rfl
@[simp] theorem pcRandomSource_q : (pcRandomSource g dx P U_i z_im1 z_i z_ip1 ξ).q = -(g / dx) *
    pcEval P (fun p ↦ (pcReconstructDepthRight U_i z_im1 z_i p +
      pcReconstructDepthLeft U_i z_i z_ip1 p) / 2) ξ *
    pcEval P (fun s ↦ interfaceBed (z_i s) (z_ip1 s) - interfaceBed (z_im1 s) (z_i s)) ξ := rfl

/-- Pointwise equivalence between `pcRandomSource` and `sgmSource` on order-`P` expansions. -/
theorem pcRandomSource_eq_sgmSource : pcRandomSource g dx P U_i z_im1 z_i z_ip1 ξ =
    sgmSource g dx (pcFlowEval P U_i ξ) (pcEval P z_im1 ξ) (pcEval P z_i ξ) (pcEval P z_ip1 ξ) := by
  ext; · simp
  · rw [pcRandomSource_q, show (fun p ↦ (pcReconstructDepthRight U_i z_im1 z_i p +
        pcReconstructDepthLeft U_i z_i z_ip1 p) / 2) = fun p ↦ (1 / 2 : ℝ) *
        (pcReconstructDepthRight U_i z_im1 z_i p + pcReconstructDepthLeft U_i z_i z_ip1 p) from
      funext fun _ ↦ by ring, pcEval_const_mul, pcEval_add, pcEval_pcReconstructDepthRight,
      pcEval_pcReconstructDepthLeft, pcEval_sub, pcEval_interfaceBed, pcEval_interfaceBed,
      sgmSource_q]; ring

/-- Analytical Galerkin projection $\langle \mathbf{S}_i^{(n)} \Phi_l \rangle$ via `pcTriple`
(`\eqref{eqn:pc-source}`). -/
noncomputable def pcSourceProj : FlowVec :=
  ⟨0, -(g / dx) * ∑ p ∈ range (P + 1), ∑ s ∈ range (P + 1),
    ((pcReconstructDepthRight U_i z_im1 z_i p + pcReconstructDepthLeft U_i z_i z_ip1 p) / 2) *
      (interfaceBed (z_i s) (z_ip1 s) - interfaceBed (z_im1 s) (z_i s)) * pcTriple p s l⟩
theorem pcSourceProj_def : pcSourceProj g dx P U_i z_im1 z_i z_ip1 l =
    ⟨0, -(g / dx) * ∑ p ∈ range (P + 1), ∑ s ∈ range (P + 1),
      ((pcReconstructDepthRight U_i z_im1 z_i p + pcReconstructDepthLeft U_i z_i z_ip1 p) / 2) *
        (interfaceBed (z_i s) (z_ip1 s) - interfaceBed (z_im1 s) (z_i s)) * pcTriple p s l⟩ := rfl
@[simp] theorem pcSourceProj_h : (pcSourceProj g dx P U_i z_im1 z_i z_ip1 l).h = 0 := rfl
@[simp] theorem pcSourceProj_q : (pcSourceProj g dx P U_i z_im1 z_i z_ip1 l).q =
    -(g / dx) * ∑ p ∈ range (P + 1), ∑ s ∈ range (P + 1),
      ((pcReconstructDepthRight U_i z_im1 z_i p + pcReconstructDepthLeft U_i z_i z_ip1 p) / 2) *
        (interfaceBed (z_i s) (z_ip1 s) - interfaceBed (z_im1 s) (z_i s)) * pcTriple p s l := rfl

/-- Exact derivation of `\eqref{eqn:pc-source}` from `\eqref{eqn:random-source}`. -/
theorem pcEnsembleAvg_pcRandomSource_eq_pcSourceProj :
    pcEnsembleAvgFlow (fun ξ ↦ (pcBasis l).eval ξ • pcRandomSource g dx P U_i z_im1 z_i z_ip1 ξ) =
      pcSourceProj g dx P U_i z_im1 z_i z_ip1 l := by
  ext; · simp
  · let A := fun p ↦ (pcReconstructDepthRight U_i z_im1 z_i p +
      pcReconstructDepthLeft U_i z_i z_ip1 p) / 2
    let B := fun s ↦ interfaceBed (z_i s) (z_ip1 s) - interfaceBed (z_im1 s) (z_i s)
    simp only [pcEnsembleAvgFlow_q, FlowVec.smul_q, pcRandomSource_q, pcSourceProj_q]
    rw [show (fun ξ ↦ (pcBasis l).eval ξ * (-(g / dx) * pcEval P A ξ * pcEval P B ξ)) =
      fun ξ ↦ -(g / dx) * (pcEval P A ξ * pcEval P B ξ * (pcBasis l).eval ξ) from
      funext fun _ ↦ by ring, ensembleAvg_const_mul, ensembleAvg_pcEval_mul_pcEval_mul_pcBasis]

@[simp] theorem pcSourceProj_zero_order : pcSourceProj g dx 0 U_i z_im1 z_i z_ip1 0 =
    sgmSource g dx (U_i 0) (z_im1 0) (z_i 0) (z_ip1 0) := by
  ext; · simp
  · rw [pcSourceProj_q, sum_range_one, sum_range_one, pcTriple_zero_left, ite_eq_left rfl,
      pcNormSq_zero, mul_one, pcReconstructDepthRight_def, pcReconstructDepthLeft_def, sgmSource_q,
      reconstructRight_h, reconstructLeft_h]; ring

/-- Exact ensemble-average flux projection (`\eqref{eqn:swe-pc}`). -/
noncomputable def pcFluxProj : FlowVec :=
  ⟨ensembleAvg (fun ξ ↦ (pcInterfaceFlux Ftilde P UL UR zL zR ξ).h * (pcBasis l).eval ξ),
    ensembleAvg (fun ξ ↦ (pcInterfaceFlux Ftilde P UL UR zL zR ξ).q * (pcBasis l).eval ξ)⟩
theorem pcFluxProj_def : pcFluxProj Ftilde P UL UR zL zR l =
    ⟨ensembleAvg (fun ξ ↦ (pcInterfaceFlux Ftilde P UL UR zL zR ξ).h * (pcBasis l).eval ξ),
      ensembleAvg (fun ξ ↦ (pcInterfaceFlux Ftilde P UL UR zL zR ξ).q * (pcBasis l).eval ξ)⟩ := rfl
@[simp] theorem pcFluxProj_h : (pcFluxProj Ftilde P UL UR zL zR l).h =
    ensembleAvg (fun ξ ↦ (pcInterfaceFlux Ftilde P UL UR zL zR ξ).h * (pcBasis l).eval ξ) := rfl
@[simp] theorem pcFluxProj_q : (pcFluxProj Ftilde P UL UR zL zR l).q =
    ensembleAvg (fun ξ ↦ (pcInterfaceFlux Ftilde P UL UR zL zR ξ).q * (pcBasis l).eval ξ) := rfl

/-- Vector ensemble-average characterization of `pcFluxProj`. -/
theorem pcFluxProj_eq_pcEnsembleAvgFlow : pcFluxProj Ftilde P UL UR zL zR l =
    pcEnsembleAvgFlow (fun ξ ↦ (pcBasis l).eval ξ • pcInterfaceFlux Ftilde P UL UR zL zR ξ) := by
  ext <;> simp only [pcFluxProj_h, pcFluxProj_q, pcEnsembleAvgFlow_h, pcEnsembleAvgFlow_q,
    FlowVec.smul_h, FlowVec.smul_q] <;> congr 1 <;> funext ξ <;> ring

@[simp] theorem pcFluxProj_zero_order : pcFluxProj Ftilde 0 UL UR zL zR 0 =
    Ftilde (reconstructLeft (UL 0) (zL 0) (zR 0)) (reconstructRight (UR 0) (zL 0) (zR 0)) := by
  ext <;> simp

/-- `N`-point Gauss–Hermite quadrature flux projection (`\eqref{eqn:pc-flux}` at `N = P + 1`). -/
noncomputable def pcFluxQuadProj : FlowVec :=
  ⟨gaussHermiteQuad N (fun ξ ↦ (pcInterfaceFlux Ftilde P UL UR zL zR ξ).h * (pcBasis l).eval ξ),
    gaussHermiteQuad N (fun ξ ↦ (pcInterfaceFlux Ftilde P UL UR zL zR ξ).q * (pcBasis l).eval ξ)⟩
theorem pcFluxQuadProj_def : pcFluxQuadProj Ftilde P N UL UR zL zR l =
    ⟨gaussHermiteQuad N (fun ξ ↦ (pcInterfaceFlux Ftilde P UL UR zL zR ξ).h * (pcBasis l).eval ξ),
      gaussHermiteQuad N
        (fun ξ ↦ (pcInterfaceFlux Ftilde P UL UR zL zR ξ).q * (pcBasis l).eval ξ)⟩ := rfl
@[simp] theorem pcFluxQuadProj_h : (pcFluxQuadProj Ftilde P N UL UR zL zR l).h =
    gaussHermiteQuad N
      (fun ξ ↦ (pcInterfaceFlux Ftilde P UL UR zL zR ξ).h * (pcBasis l).eval ξ) := rfl
@[simp] theorem pcFluxQuadProj_q : (pcFluxQuadProj Ftilde P N UL UR zL zR l).q =
    gaussHermiteQuad N
      (fun ξ ↦ (pcInterfaceFlux Ftilde P UL UR zL zR ξ).q * (pcBasis l).eval ξ) := rfl

private lemma gaussHermiteQuad_const_mul_pcBasis {N l : ℕ} (hl : l < 2 * N) (c : ℝ) :
    gaussHermiteQuad N (fun ξ ↦ c * (pcBasis l).eval ξ) = if l = 0 then c else 0 := by
  have hex := gaussHermiteQuad_exact (N := N) (q := Polynomial.C c * pcBasis l)
    ((degree_mul_le _ _).trans_lt ((add_le_add degree_C_le (degree_pcBasis l).le).trans_lt
      (by exact_mod_cast (by omega : 0 + l < 2 * N))))
  simp only [eval_mul, eval_C] at hex; rw [hex, ensembleAvg_const_mul]
  rcases Nat.eq_zero_or_pos l with rfl | hpos
  · simp
  · rw [ensembleAvg_pcBasis_of_pos hpos, mul_zero, ite_eq_right hpos.ne']

/-- At `P = 0` and `l = 0` with `1 ≤ N`, `pcFluxQuadProj` reduces to the deterministic flux. -/
theorem pcFluxQuadProj_zero_order {N : ℕ} (hN : 1 ≤ N) : pcFluxQuadProj Ftilde 0 N UL UR zL zR 0 =
    Ftilde (reconstructLeft (UL 0) (zL 0) (zR 0)) (reconstructRight (UR 0) (zL 0) (zR 0)) := by
  ext <;> simpa using gaussHermiteQuad_const_mul_pcBasis (by omega : 0 < 2 * N) _

/-- Exact stochastic Galerkin finite volume evolution operator `\eqref{eqn:swe-pc}`. -/
noncomputable def sgStep : FlowVec :=
  U i l - (dt / pcNormSq l) •
    ((dx⁻¹) • (pcFluxProj Ftilde P (U i) (U (i + 1)) (z i) (z (i + 1)) l -
        pcFluxProj Ftilde P (U (i - 1)) (U i) (z (i - 1)) (z i) l) -
      pcSourceProj g dx P (U i) (z (i - 1)) (z i) (z (i + 1)) l)
theorem sgStep_def : sgStep Ftilde g dt dx P U z i l = U i l - (dt / pcNormSq l) •
    ((dx⁻¹) • (pcFluxProj Ftilde P (U i) (U (i + 1)) (z i) (z (i + 1)) l -
        pcFluxProj Ftilde P (U (i - 1)) (U i) (z (i - 1)) (z i) l) -
      pcSourceProj g dx P (U i) (z (i - 1)) (z i) (z (i + 1)) l) := rfl
@[simp] theorem sgStep_h : (sgStep Ftilde g dt dx P U z i l).h = (U i l).h - (dt / pcNormSq l) *
    (dx⁻¹ * ((pcFluxProj Ftilde P (U i) (U (i + 1)) (z i) (z (i + 1)) l).h -
      (pcFluxProj Ftilde P (U (i - 1)) (U i) (z (i - 1)) (z i) l).h)) := by simp [sgStep_def]
@[simp] theorem sgStep_q : (sgStep Ftilde g dt dx P U z i l).q = (U i l).q - (dt / pcNormSq l) *
    (dx⁻¹ * ((pcFluxProj Ftilde P (U i) (U (i + 1)) (z i) (z (i + 1)) l).q -
        (pcFluxProj Ftilde P (U (i - 1)) (U i) (z (i - 1)) (z i) l).q) -
      (pcSourceProj g dx P (U i) (z (i - 1)) (z i) (z (i + 1)) l).q) := by simp [sgStep_def]

/-- Quadrature-based stochastic Galerkin evolution operator (`\eqref{eqn:swe-pc}`,
`\eqref{eqn:pc-flux}`). -/
noncomputable def sgQuadStep : FlowVec :=
  U i l - (dt / pcNormSq l) •
    ((dx⁻¹) • (pcFluxQuadProj Ftilde P N (U i) (U (i + 1)) (z i) (z (i + 1)) l -
        pcFluxQuadProj Ftilde P N (U (i - 1)) (U i) (z (i - 1)) (z i) l) -
      pcSourceProj g dx P (U i) (z (i - 1)) (z i) (z (i + 1)) l)
theorem sgQuadStep_def : sgQuadStep Ftilde g dt dx P N U z i l = U i l - (dt / pcNormSq l) •
    ((dx⁻¹) • (pcFluxQuadProj Ftilde P N (U i) (U (i + 1)) (z i) (z (i + 1)) l -
        pcFluxQuadProj Ftilde P N (U (i - 1)) (U i) (z (i - 1)) (z i) l) -
      pcSourceProj g dx P (U i) (z (i - 1)) (z i) (z (i + 1)) l) := rfl
@[simp] theorem sgQuadStep_h : (sgQuadStep Ftilde g dt dx P N U z i l).h = (U i l).h -
    (dt / pcNormSq l) *
      (dx⁻¹ * ((pcFluxQuadProj Ftilde P N (U i) (U (i + 1)) (z i) (z (i + 1)) l).h -
        (pcFluxQuadProj Ftilde P N (U (i - 1)) (U i) (z (i - 1)) (z i) l).h)) := by
  simp [sgQuadStep_def]
@[simp] theorem sgQuadStep_q : (sgQuadStep Ftilde g dt dx P N U z i l).q = (U i l).q -
    (dt / pcNormSq l) *
      (dx⁻¹ * ((pcFluxQuadProj Ftilde P N (U i) (U (i + 1)) (z i) (z (i + 1)) l).q -
          (pcFluxQuadProj Ftilde P N (U (i - 1)) (U i) (z (i - 1)) (z i) l).q) -
        (pcSourceProj g dx P (U i) (z (i - 1)) (z i) (z (i + 1)) l).q) := by
  simp [sgQuadStep_def]

/-- Exact `--degree 0` deterministic reduction (`software.tex`, line 23) for `sgStep`. -/
theorem sgStep_zero_order :
    sgStep Ftilde g dt dx 0 U z i 0 =
      detStep Ftilde g dt dx (fun j ↦ U j 0) (fun j ↦ z j 0) i := by
  rw [sgStep_def, detStep_def, pcNormSq_zero, div_one, pcFluxProj_zero_order,
    pcFluxProj_zero_order, pcSourceProj_zero_order]

/-- Exact `--degree 0` deterministic reduction (`software.tex`, line 23) for `sgQuadStep` whenever
`1 ≤ N` (in particular `N = P + 1 = 1`). -/
theorem sgQuadStep_zero_order {N : ℕ} (hN : 1 ≤ N) :
    sgQuadStep Ftilde g dt dx 0 N U z i 0 =
      detStep Ftilde g dt dx (fun j ↦ U j 0) (fun j ↦ z j 0) i := by
  rw [sgQuadStep_def, detStep_def, pcNormSq_zero, div_one,
    pcFluxQuadProj_zero_order Ftilde _ _ _ _ hN, pcFluxQuadProj_zero_order Ftilde _ _ _ _ hN,
    pcSourceProj_zero_order]

end EvolutionEquations

/-! ### 3. Well-Balanced Property with Uncertain Topography -/

section WellBalanced

variable {Ftilde : FlowVec → FlowVec → FlowVec} {g dt dx η₀ : ℝ} {P N : ℕ}
  {U : ℤ → ℕ → FlowVec} {z : ℤ → ℕ → ℝ} {i : ℤ}

/-- Bilinear `pcTriple` difference factorization (`cproperty.tex`,
`\eqref{eqn:momentum-flux-unfactorised}`–`\eqref{eqn:momentum-flux-4term-reordered}`). -/
theorem pcTriple_quadratic_diff_factor (P : ℕ) (a b : ℕ → ℝ) (l : ℕ) :
    (∑ p ∈ range (P + 1), ∑ s ∈ range (P + 1), (a p * a s - b p * b s) * pcTriple p s l) =
      ∑ p ∈ range (P + 1), ∑ s ∈ range (P + 1), (b p + a p) * (a s - b s) * pcTriple p s l := by
  have hcross : (∑ p ∈ range (P + 1), ∑ s ∈ range (P + 1), b p * a s * pcTriple p s l) =
      ∑ p ∈ range (P + 1), ∑ s ∈ range (P + 1), a p * b s * pcTriple p s l := by
    rw [sum_comm]
    exact sum_congr rfl fun p _ ↦ sum_congr rfl fun s _ ↦ by rw [pcTriple_comm_left s p l]; ring
  have hsub : (∑ p ∈ range (P + 1), ∑ s ∈ range (P + 1),
        (b p + a p) * (a s - b s) * pcTriple p s l) -
      (∑ p ∈ range (P + 1), ∑ s ∈ range (P + 1), (a p * a s - b p * b s) * pcTriple p s l) =
      (∑ p ∈ range (P + 1), ∑ s ∈ range (P + 1), b p * a s * pcTriple p s l) -
        ∑ p ∈ range (P + 1), ∑ s ∈ range (P + 1), a p * b s * pcTriple p s l := by
    simp only [← sum_sub_distrib]; exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
  linarith

private lemma hydrostatic_momentum_balance_aux (g dx : ℝ) (P : ℕ) {U_i : ℕ → FlowVec}
    {η z_im1 z_i z_ip1 : ℕ → ℝ} (hU_i : ∀ p ≤ P, U_i p = lakeState (η p) (z_i p)) (l : ℕ) :
    dx⁻¹ * (ensembleAvg (fun ξ ↦
        (g * pcEval P (fun p ↦ η p - interfaceBed (z_i p) (z_ip1 p)) ξ ^ 2 / 2) *
          (pcBasis l).eval ξ) -
      ensembleAvg (fun ξ ↦
        (g * pcEval P (fun p ↦ η p - interfaceBed (z_im1 p) (z_i p)) ξ ^ 2 / 2) *
          (pcBasis l).eval ξ)) =
      (pcSourceProj g dx P U_i z_im1 z_i z_ip1 l).q := by
  let hR : ℕ → ℝ := fun p ↦ η p - interfaceBed (z_i p) (z_ip1 p)
  let hL : ℕ → ℝ := fun p ↦ η p - interfaceBed (z_im1 p) (z_i p)
  have havg (A : ℕ → ℝ) : ensembleAvg (fun ξ ↦ (g * pcEval P A ξ ^ 2 / 2) * (pcBasis l).eval ξ) =
      (g / 2) * ∑ p ∈ range (P + 1), ∑ s ∈ range (P + 1), A p * A s * pcTriple p s l := by
    rw [show (fun ξ ↦ (g * pcEval P A ξ ^ 2 / 2) * (pcBasis l).eval ξ) =
        fun ξ ↦ (g / 2) * (pcEval P A ξ * pcEval P A ξ * (pcBasis l).eval ξ) from
        funext fun _ ↦ by ring, ensembleAvg_const_mul, ensembleAvg_pcEval_mul_pcEval_mul_pcBasis]
  have hdiff : dx⁻¹ * ((g / 2) * (∑ p ∈ range (P + 1), ∑ s ∈ range (P + 1),
          hR p * hR s * pcTriple p s l) -
        (g / 2) * ∑ p ∈ range (P + 1), ∑ s ∈ range (P + 1), hL p * hL s * pcTriple p s l) =
      (g * dx⁻¹ / 2) * ∑ p ∈ range (P + 1), ∑ s ∈ range (P + 1),
        (hR p * hR s - hL p * hL s) * pcTriple p s l := by
    have hinner : (∑ x ∈ range (P + 1), ((∑ s ∈ range (P + 1), hR x * hR s * pcTriple x s l) -
          ∑ s ∈ range (P + 1), hL x * hL s * pcTriple x s l)) =
        ∑ p ∈ range (P + 1), ∑ s ∈ range (P + 1), (hR p * hR s - hL p * hL s) * pcTriple p s l :=
      sum_congr rfl fun _ _ ↦ by rw [← sum_sub_distrib]; exact sum_congr rfl fun _ _ ↦ by ring
    rw [← mul_sub, ← sum_sub_distrib, hinner]; ring
  rw [havg hR, havg hL, hdiff, pcTriple_quadratic_diff_factor, pcSourceProj_q, mul_sum, mul_sum]
  refine sum_congr rfl fun p hp ↦ ?_
  rw [mul_sum, mul_sum]; refine sum_congr rfl fun _ _ ↦ ?_
  rw [pcReconstructDepthRight_def, pcReconstructDepthLeft_def,
    hU_i p (Nat.lt_succ_iff.mp (mem_range.mp hp)),
    reconstructDepth_lakeState, reconstructDepth_lakeState]
  dsimp only [hR, hL]; ring

private lemma pcInterfaceFlux_lakeAtRest_of_restConsistent {UL UR : ℕ → FlowVec}
    {η zL zR : ℕ → ℝ} (hUL : ∀ p ≤ P, UL p = lakeState (η p) (zL p))
    (hUR : ∀ p ≤ P, UR p = lakeState (η p) (zR p)) {ξ : ℝ}
    (hFξ : Ftilde ⟨pcEval P η ξ - interfaceBed (pcEval P zL ξ) (pcEval P zR ξ), 0⟩
      ⟨pcEval P η ξ - interfaceBed (pcEval P zL ξ) (pcEval P zR ξ), 0⟩ =
      ⟨0, g * (pcEval P η ξ - interfaceBed (pcEval P zL ξ) (pcEval P zR ξ)) ^ 2 / 2⟩) :
    pcInterfaceFlux Ftilde P UL UR zL zR ξ =
      ⟨0, g * pcEval P (fun p ↦ η p - interfaceBed (zL p) (zR p)) ξ ^ 2 / 2⟩ := by
  rw [pcInterfaceFlux_def, pcFlowEval_pcReconstructLeft_lakeAtRest hUL ξ,
    pcFlowEval_pcReconstructRight_lakeAtRest hUR ξ, lakeState_def, hFξ, pcEval_sub,
    pcEval_interfaceBed]

/-- Discrete stochastic Galerkin flux–source balance (`cproperty.tex`,
`\eqref{eqn:momentum-balance}` and `\eqref{eqn:momentum-flux}`) at every mode `l : ℕ`. -/
theorem lakeAtRest_momentum_balance {U_im1 U_i U_ip1 : ℕ → FlowVec} {η z_im1 z_i z_ip1 : ℕ → ℝ}
    (hF : IsRestConsistentFlux g Ftilde)
    (hU_im1 : ∀ p ≤ P, U_im1 p = lakeState (η p) (z_im1 p))
    (hU_i : ∀ p ≤ P, U_i p = lakeState (η p) (z_i p))
    (hU_ip1 : ∀ p ≤ P, U_ip1 p = lakeState (η p) (z_ip1 p)) (l : ℕ) :
    (dx⁻¹) • (pcFluxProj Ftilde P U_i U_ip1 z_i z_ip1 l -
        pcFluxProj Ftilde P U_im1 U_i z_im1 z_i l) =
      pcSourceProj g dx P U_i z_im1 z_i z_ip1 l := by
  have hFR := fun ξ ↦ pcInterfaceFlux_lakeAtRest_of_restConsistent hU_i hU_ip1 (hF _) (ξ := ξ)
  have hFL := fun ξ ↦ pcInterfaceFlux_lakeAtRest_of_restConsistent hU_im1 hU_i (hF _) (ξ := ξ)
  ext
  · simp [hFR, hFL]
  · simp only [FlowVec.smul_q, FlowVec.sub_q, pcFluxProj_q, hFR, hFL]
    exact hydrostatic_momentum_balance_aux g dx P hU_i l

/-- Exact stochastic Galerkin well-balanced theorem (`cproperty.tex`): any `IsRestConsistentFlux`
preserves a three-cell stochastic lake-at-rest stencil at every mode `l : ℕ` and order `P : ℕ`. -/
theorem sgStep_lakeAtRest (hF : IsRestConsistentFlux g Ftilde)
    (hU_im1 : ∀ p ≤ P, U (i - 1) p = pcLakeState η₀ (z (i - 1)) p)
    (hU_i : ∀ p ≤ P, U i p = pcLakeState η₀ (z i) p)
    (hU_ip1 : ∀ p ≤ P, U (i + 1) p = pcLakeState η₀ (z (i + 1)) p) (l : ℕ) :
    sgStep Ftilde g dt dx P U z i l = U i l := by
  rw [sgStep_def, lakeAtRest_momentum_balance hF hU_im1 hU_i hU_ip1 l, sub_self, smul_zero,
    sub_zero]

/-- Concrete well-balanced theorem for `sgStep (roeFlux g)` at every mode `l : ℕ`. -/
theorem sgStep_roeFlux_lakeAtRest
    (hU_im1 : ∀ p ≤ P, U (i - 1) p = pcLakeState η₀ (z (i - 1)) p)
    (hU_i : ∀ p ≤ P, U i p = pcLakeState η₀ (z i) p)
    (hU_ip1 : ∀ p ≤ P, U (i + 1) p = pcLakeState η₀ (z (i + 1)) p) (l : ℕ) :
    sgStep (roeFlux g) g dt dx P U z i l = U i l :=
  sgStep_lakeAtRest (isRestConsistentFlux_roeFlux g) hU_im1 hU_i hU_ip1 l

/-- Multi-step stationarity of global stochastic lake-at-rest profiles under `sgStep`. -/
theorem sgStep_iterate_lakeAtRest (hF : IsRestConsistentFlux g Ftilde)
    (hU : ∀ j : ℤ, ∀ p ≤ P, U j p = pcLakeState η₀ (z j) p) (n : ℕ) :
    (fun V ↦ sgStep Ftilde g dt dx P V z)^[n] U = U := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    exact funext fun i ↦ funext fun l ↦ sgStep_lakeAtRest hF (hU (i - 1)) (hU i) (hU (i + 1)) l

private lemma gaussHermiteQuad_congr_nodes {f₁ f₂ : ℝ → ℝ}
    (h : ∀ k : Fin N, f₁ (gaussHermiteNode N k) = f₂ (gaussHermiteNode N k)) :
    gaussHermiteQuad N f₁ = gaussHermiteQuad N f₂ := by
  rw [gaussHermiteQuad_def, gaussHermiteQuad_def]; exact sum_congr rfl fun k _ ↦ by rw [h k]

private def IsNodeHydrostatic (Ftilde : FlowVec → FlowVec → FlowVec) (g η₀ : ℝ) (P N : ℕ)
    (zL zR : ℕ → ℝ) : Prop :=
  ∀ k : Fin N,
    let hStar := η₀ - interfaceBed (pcEval P zL (gaussHermiteNode N k))
      (pcEval P zR (gaussHermiteNode N k))
    Ftilde ⟨hStar, 0⟩ ⟨hStar, 0⟩ = ⟨0, g * hStar ^ 2 / 2⟩

private noncomputable def lakeFluxPoly (g η₀ : ℝ) (P l : ℕ) (zL zR : ℕ → ℝ) : Polynomial ℝ :=
  Polynomial.C (g / 2) * pcPoly P (fun p ↦ detSurfacePcCoeff η₀ p - interfaceBed (zL p) (zR p)) *
    pcPoly P (fun p ↦ detSurfacePcCoeff η₀ p - interfaceBed (zL p) (zR p)) * pcBasis l

private lemma degree_C_mul_sq_mul_pcBasis_lt {q : Polynomial ℝ} {d l M : ℕ}
    (hq : q.degree ≤ (d : WithBot ℕ)) (hM : 2 * d + l < M) (c : ℝ) :
    (Polynomial.C c * q * q * pcBasis l).degree < (M : WithBot ℕ) :=
  (degree_mul_le _ _).trans_lt ((add_le_add ((degree_mul_le _ _).trans
    (add_le_add ((degree_mul_le _ _).trans (add_le_add degree_C_le hq)) hq))
    (degree_pcBasis l).le).trans_lt (by exact_mod_cast (by omega : 0 + d + d + l < M)))

private lemma pcFluxQuadProj_lakeAtRest_eq_ensembleAvg {l : ℕ} {UL UR : ℕ → FlowVec}
    {zL zR : ℕ → ℝ} (hUL : ∀ p ≤ P, UL p = pcLakeState η₀ zL p)
    (hUR : ∀ p ≤ P, UR p = pcLakeState η₀ zR p)
    (hFn : IsNodeHydrostatic Ftilde g η₀ P N zL zR)
    (hd : (lakeFluxPoly g η₀ P l zL zR).degree < (2 * N : ℕ)) :
    pcFluxQuadProj Ftilde P N UL UR zL zR l = ⟨0, ensembleAvg (fun ξ ↦
      (g * pcEval P (fun p ↦ detSurfacePcCoeff η₀ p - interfaceBed (zL p) (zR p)) ξ ^ 2 / 2) *
        (pcBasis l).eval ξ)⟩ := by
  let hStar : ℕ → ℝ := fun p ↦ detSurfacePcCoeff η₀ p - interfaceBed (zL p) (zR p)
  have hnode (k : Fin N) : pcInterfaceFlux Ftilde P UL UR zL zR (gaussHermiteNode N k) =
      ⟨0, g * pcEval P hStar (gaussHermiteNode N k) ^ 2 / 2⟩ := by
    have hFk := hFn k; dsimp only at hFk
    rw [← pcEval_detSurfacePcCoeff P η₀ (gaussHermiteNode N k)] at hFk
    exact pcInterfaceFlux_lakeAtRest_of_restConsistent hUL hUR hFk
  ext
  · rw [pcFluxQuadProj_h, gaussHermiteQuad_congr_nodes (f₂ := fun _ ↦ 0)
      (fun k ↦ by rw [hnode k]; simp), gaussHermiteQuad_def]; simp
  · have hQe (ξ : ℝ) : (lakeFluxPoly g η₀ P l zL zR).eval ξ =
        (g * pcEval P hStar ξ ^ 2 / 2) * (pcBasis l).eval ξ := by
      simp only [lakeFluxPoly, eval_mul, eval_C, eval_pcPoly]; ring
    rw [pcFluxQuadProj_q, gaussHermiteQuad_congr_nodes
      (f₂ := fun ξ ↦ (lakeFluxPoly g η₀ P l zL zR).eval ξ) (fun k ↦ by rw [hnode k, hQe]),
      gaussHermiteQuad_exact hd]
    exact congrArg ensembleAvg (funext hQe)

private lemma sgQuadStep_lakeAtRest_of_degree {l : ℕ}
    (hU_im1 : ∀ p ≤ P, U (i - 1) p = pcLakeState η₀ (z (i - 1)) p)
    (hU_i : ∀ p ≤ P, U i p = pcLakeState η₀ (z i) p)
    (hU_ip1 : ∀ p ≤ P, U (i + 1) p = pcLakeState η₀ (z (i + 1)) p)
    (hF_left : IsNodeHydrostatic Ftilde g η₀ P N (z (i - 1)) (z i))
    (hF_right : IsNodeHydrostatic Ftilde g η₀ P N (z i) (z (i + 1)))
    (hdegL : (lakeFluxPoly g η₀ P l (z (i - 1)) (z i)).degree < (2 * N : ℕ))
    (hdegR : (lakeFluxPoly g η₀ P l (z i) (z (i + 1))).degree < (2 * N : ℕ)) :
    sgQuadStep Ftilde g dt dx P N U z i l = U i l := by
  have hbal : (dx⁻¹) • (pcFluxQuadProj Ftilde P N (U i) (U (i + 1)) (z i) (z (i + 1)) l -
        pcFluxQuadProj Ftilde P N (U (i - 1)) (U i) (z (i - 1)) (z i) l) =
      pcSourceProj g dx P (U i) (z (i - 1)) (z i) (z (i + 1)) l := by
    rw [pcFluxQuadProj_lakeAtRest_eq_ensembleAvg hU_i hU_ip1 hF_right hdegR,
      pcFluxQuadProj_lakeAtRest_eq_ensembleAvg hU_im1 hU_i hF_left hdegL]
    ext
    · simp
    · exact hydrostatic_momentum_balance_aux g dx P hU_i l
  rw [sgQuadStep_def, hbal, sub_self, smul_zero, sub_zero]

/-- Quadrature well-balanced theorem for general order-`P` beds: under `IsPosRestConsistentFlux`
and positive reconstructed depths at all `N` nodes, `3 * P < 2 * N` preserves lake-at-rest across
`0 ≤ l ≤ P`. -/
theorem sgQuadStep_lakeAtRest_of_pos (hN : 3 * P < 2 * N) (hF : IsPosRestConsistentFlux g Ftilde)
    (hpos_left : ∀ k : Fin N, interfaceBed (pcEval P (z (i - 1)) (gaussHermiteNode N k))
      (pcEval P (z i) (gaussHermiteNode N k)) < η₀)
    (hpos_right : ∀ k : Fin N, interfaceBed (pcEval P (z i) (gaussHermiteNode N k))
      (pcEval P (z (i + 1)) (gaussHermiteNode N k)) < η₀)
    (hU_im1 : ∀ p ≤ P, U (i - 1) p = pcLakeState η₀ (z (i - 1)) p)
    (hU_i : ∀ p ≤ P, U i p = pcLakeState η₀ (z i) p)
    (hU_ip1 : ∀ p ≤ P, U (i + 1) p = pcLakeState η₀ (z (i + 1)) p) {l : ℕ} (hl : l ≤ P) :
    sgQuadStep Ftilde g dt dx P N U z i l = U i l :=
  sgQuadStep_lakeAtRest_of_degree hU_im1 hU_i hU_ip1
    (fun k ↦ hF _ (sub_pos.mpr (hpos_left k))) (fun k ↦ hF _ (sub_pos.mpr (hpos_right k)))
    (degree_C_mul_sq_mul_pcBasis_lt (degree_pcPoly_le P _) (by omega) _)
    (degree_C_mul_sq_mul_pcBasis_lt (degree_pcPoly_le P _) (by omega) _)

private lemma gaussian_flux_degree_lt {l : ℕ} (hl : l ≤ P) {zL zR : ℕ → ℝ}
    (hzL : ∀ p, 2 ≤ p → p ≤ P → zL p = 0) (hzR : ∀ p, 2 ≤ p → p ≤ P → zR p = 0) :
    (lakeFluxPoly g η₀ P l zL zR).degree < (2 * (P + 1) : ℕ) := by
  rcases Nat.eq_zero_or_pos P with rfl | _
  · obtain rfl := Nat.le_zero.mp hl
    exact degree_C_mul_sq_mul_pcBasis_lt (degree_pcPoly_le 0 _) (by omega) _
  · refine degree_C_mul_sq_mul_pcBasis_lt (d := 1) ?_ (by omega) _
    rw [pcPoly_def]; refine (degree_sum_le _ _).trans (Finset.sup_le fun p hp ↦ ?_)
    have hp_le := Nat.lt_succ_iff.mp (mem_range.mp hp)
    by_cases hp1 : p ≤ 1
    · exact (degree_mul_le _ _).trans
        ((add_le_add degree_C_le (degree_pcBasis p).le).trans (by simpa using hp1))
    · rw [detSurfacePcCoeff_of_pos (by omega), hzL p (by omega) hp_le, hzR p (by omega) hp_le,
        interfaceBed_self, sub_self, map_zero, zero_mul, degree_zero]; exact bot_le

/-- `(P + 1)`-point quadrature well-balanced theorem for Gaussian topography (`\eqref{eqn:pc-flux}`,
`\eqref{eqn:z-pc-coeffs}`) under `IsPosRestConsistentFlux` and nodal depth positivity across every
order `P : ℕ` and mode `0 ≤ l ≤ P`. -/
theorem sgQuadStep_gaussianBed_lakeAtRest_of_pos (hF : IsPosRestConsistentFlux g Ftilde)
    (hz_im1 : ∀ p, 2 ≤ p → p ≤ P → z (i - 1) p = 0) (hz_i : ∀ p, 2 ≤ p → p ≤ P → z i p = 0)
    (hz_ip1 : ∀ p, 2 ≤ p → p ≤ P → z (i + 1) p = 0)
    (hpos_left : ∀ k : Fin (P + 1), interfaceBed (pcEval P (z (i - 1)) (gaussHermiteNode (P + 1) k))
      (pcEval P (z i) (gaussHermiteNode (P + 1) k)) < η₀)
    (hpos_right : ∀ k : Fin (P + 1), interfaceBed (pcEval P (z i) (gaussHermiteNode (P + 1) k))
      (pcEval P (z (i + 1)) (gaussHermiteNode (P + 1) k)) < η₀)
    (hU_im1 : ∀ p ≤ P, U (i - 1) p = pcLakeState η₀ (z (i - 1)) p)
    (hU_i : ∀ p ≤ P, U i p = pcLakeState η₀ (z i) p)
    (hU_ip1 : ∀ p ≤ P, U (i + 1) p = pcLakeState η₀ (z (i + 1)) p) {l : ℕ} (hl : l ≤ P) :
    sgQuadStep Ftilde g dt dx P (P + 1) U z i l = U i l :=
  sgQuadStep_lakeAtRest_of_degree hU_im1 hU_i hU_ip1
    (fun k ↦ hF _ (sub_pos.mpr (hpos_left k))) (fun k ↦ hF _ (sub_pos.mpr (hpos_right k)))
    (gaussian_flux_degree_lt hl hz_im1 hz_i) (gaussian_flux_degree_lt hl hz_i hz_ip1)

private lemma sgQuadStep_gaussianBed_iterate_aux
    (hz : ∀ j : ℤ, ∀ p, 2 ≤ p → p ≤ P → z j p = 0)
    (hFn : ∀ j : ℤ, IsNodeHydrostatic Ftilde g η₀ P (P + 1) (z j) (z (j + 1)))
    (hU : ∀ j : ℤ, ∀ p ≤ P, U j p = pcLakeState η₀ (z j) p)
    (n : ℕ) (i : ℤ) {l : ℕ} (hl : l ≤ P) :
    ((fun V ↦ sgQuadStep Ftilde g dt dx P (P + 1) V z)^[n] U) i l = U i l := by
  have hall (m : ℕ) : ∀ j : ℤ, ∀ p ≤ P,
      ((fun V ↦ sgQuadStep Ftilde g dt dx P (P + 1) V z)^[m] U) j p = pcLakeState η₀ (z j) p := by
    induction m with
    | zero => exact hU
    | succ m ih =>
      intro j p hp
      rw [Function.iterate_succ_apply', sgQuadStep_lakeAtRest_of_degree (ih (j - 1)) (ih j)
        (ih (j + 1)) (fun k ↦ by simpa [sub_add_cancel] using hFn (j - 1) k) (hFn j)
        (gaussian_flux_degree_lt hp (hz (j - 1)) (hz j))
        (gaussian_flux_degree_lt hp (hz j) (hz (j + 1))), ih j p hp]
  rw [hall n i l hl, hU i l hl]

/-- Multi-step `(P + 1)`-point quadrature well-balanced theorem over Gaussian topography under
`IsPosRestConsistentFlux` and positive reconstructed interface depths at all quadrature nodes. -/
theorem sgQuadStep_gaussianBed_iterate_lakeAtRest_of_pos (hF : IsPosRestConsistentFlux g Ftilde)
    (hz : ∀ j : ℤ, ∀ p, 2 ≤ p → p ≤ P → z j p = 0)
    (hpos : ∀ j : ℤ, ∀ k : Fin (P + 1), interfaceBed (pcEval P (z j) (gaussHermiteNode (P + 1) k))
      (pcEval P (z (j + 1)) (gaussHermiteNode (P + 1) k)) < η₀)
    (hU : ∀ j : ℤ, ∀ p ≤ P, U j p = pcLakeState η₀ (z j) p) (n : ℕ) (i : ℤ) {l : ℕ} (hl : l ≤ P) :
    ((fun V ↦ sgQuadStep Ftilde g dt dx P (P + 1) V z)^[n] U) i l = U i l :=
  sgQuadStep_gaussianBed_iterate_aux hz (fun j k ↦ hF _ (sub_pos.mpr (hpos j k))) hU n i hl

/-- Unconditional multi-step `(P + 1)`-point quadrature well-balanced theorem over Gaussian
topography for any `IsRestConsistentFlux` across all orders `P : ℕ` and timesteps `n : ℕ`. -/
theorem sgQuadStep_gaussianBed_iterate_lakeAtRest (hF : IsRestConsistentFlux g Ftilde)
    (hz : ∀ j : ℤ, ∀ p, 2 ≤ p → p ≤ P → z j p = 0)
    (hU : ∀ j : ℤ, ∀ p ≤ P, U j p = pcLakeState η₀ (z j) p) (n : ℕ) (i : ℤ) {l : ℕ} (hl : l ≤ P) :
    ((fun V ↦ sgQuadStep Ftilde g dt dx P (P + 1) V z)^[n] U) i l = U i l :=
  sgQuadStep_gaussianBed_iterate_aux hz (fun _ _ ↦ hF _) hU n i hl

/-- Concrete multi-step `(P + 1)`-point quadrature well-balanced theorem for `roeFlux g`. -/
theorem sgQuadStep_roeFlux_gaussianBed_iterate_lakeAtRest
    (hz : ∀ j : ℤ, ∀ p, 2 ≤ p → p ≤ P → z j p = 0)
    (hU : ∀ j : ℤ, ∀ p ≤ P, U j p = pcLakeState η₀ (z j) p) (n : ℕ) (i : ℤ) {l : ℕ} (hl : l ≤ P) :
    ((fun V ↦ sgQuadStep (roeFlux g) g dt dx P (P + 1) V z)^[n] U) i l = U i l :=
  sgQuadStep_gaussianBed_iterate_lakeAtRest (isRestConsistentFlux_roeFlux g) hz hU n i hl

/-- Concrete Test 1 multi-step well-balanced specialization (`lakeAtRest.tex`) over
`test1BedPcCoeff`. -/
theorem sgQuadStep_roeFlux_test1Bed_iterate_lakeAtRest (g dt dx η₀ lam rMean σr : ℝ)
    (x : ℤ → ℝ) (P n : ℕ) (i : ℤ) {l : ℕ} (hl : l ≤ P) :
    ((fun V ↦ sgQuadStep (roeFlux g) g dt dx P (P + 1) V
        (fun j ↦ test1BedPcCoeff lam rMean σr (x j)))^[n]
      (fun j ↦ pcLakeState η₀ (test1BedPcCoeff lam rMean σr (x j)))) i l =
      pcLakeState η₀ (test1BedPcCoeff lam rMean σr (x i)) l :=
  sgQuadStep_roeFlux_gaussianBed_iterate_lakeAtRest
    (fun j _ hp2 _ ↦ test1BedPcCoeff_of_two_le hp2 lam rMean σr (x j)) (fun _ _ _ ↦ rfl) n i hl

end WellBalanced

/-! ### 4. Spatially Uniform Bathymetric Uncertainty Invariance -/

section UniformBedUncertainty

variable (Ftilde : FlowVec → FlowVec → FlowVec) (g dt dx : ℝ)

private lemma pcReconstructDepthLeft_of_uniformBed {P : ℕ} {UL : ℕ → FlowVec} {zL zR : ℕ → ℝ}
    (hUL : ∀ p, 1 ≤ p → p ≤ P → UL p = 0) (hz : ∀ p, 1 ≤ p → p ≤ P → zR p = zL p)
    {p : ℕ} (hp : 1 ≤ p) (hpP : p ≤ P) : pcReconstructDepthLeft UL zL zR p = 0 := by
  rw [pcReconstructDepthLeft_def, hUL p hp hpP, hz p hp hpP, interfaceBed_self,
    reconstructDepth_def, freeSurface_def, FlowVec.zero_h, zero_add, sub_self]

private lemma pcReconstructDepthRight_of_uniformBed {P : ℕ} {UR : ℕ → FlowVec} {zL zR : ℕ → ℝ}
    (hUR : ∀ p, 1 ≤ p → p ≤ P → UR p = 0) (hz : ∀ p, 1 ≤ p → p ≤ P → zR p = zL p)
    {p : ℕ} (hp : 1 ≤ p) (hpP : p ≤ P) : pcReconstructDepthRight UR zL zR p = 0 := by
  rw [pcReconstructDepthRight_def, hUR p hp hpP, hz p hp hpP, interfaceBed_self,
    reconstructDepth_def, freeSurface_def, FlowVec.zero_h, zero_add, sub_self]

private lemma pcInterfaceFlux_of_uniformBed {P : ℕ} {UL UR : ℕ → FlowVec} {zL zR : ℕ → ℝ}
    (hUL : ∀ p, 1 ≤ p → p ≤ P → UL p = 0) (hUR : ∀ p, 1 ≤ p → p ≤ P → UR p = 0)
    (hz : ∀ p, 1 ≤ p → p ≤ P → zR p = zL p) (ξ : ℝ) :
    pcInterfaceFlux Ftilde P UL UR zL zR ξ =
      Ftilde (reconstructLeft (UL 0) (zL 0) (zR 0)) (reconstructRight (UR 0) (zL 0) (zR 0)) := by
  have hrecL_q : (fun y ↦
      (reconstructLeft (pcFlowEval P UL y) (pcEval P zL y) (pcEval P zR y)).q) =
      fun _ ↦ (reconstructLeft (UL 0) (zL 0) (zR 0)).q := funext fun y ↦ by
    have hh := pcEval_pcReconstructDepthLeft P UL zL zR y
    rw [pcEval_of_pos_eq_zero (fun p h1 h2 ↦ pcReconstructDepthLeft_of_uniformBed hUL hz h1 h2),
      pcReconstructDepthLeft_def, reconstructLeft_h] at hh
    rw [reconstructLeft_q, ← hh, pcFlowEval_of_pos_eq_zero hUL y, ← reconstructLeft_q]
  have hrecR_q : (fun y ↦
      (reconstructRight (pcFlowEval P UR y) (pcEval P zL y) (pcEval P zR y)).q) =
      fun _ ↦ (reconstructRight (UR 0) (zL 0) (zR 0)).q := funext fun y ↦ by
    have hh := pcEval_pcReconstructDepthRight P UR zL zR y
    rw [pcEval_of_pos_eq_zero (fun p h1 h2 ↦ pcReconstructDepthRight_of_uniformBed hUR hz h1 h2),
      pcReconstructDepthRight_def, reconstructRight_h] at hh
    rw [reconstructRight_q, ← hh, pcFlowEval_of_pos_eq_zero hUR y, ← reconstructRight_q]
  have hL0 : pcReconstructLeft P UL zL zR 0 = reconstructLeft (UL 0) (zL 0) (zR 0) := by
    ext; · rw [pcReconstructLeft_h, pcReconstructDepthLeft_def, reconstructLeft_h]
    · rw [pcReconstructLeft_q, hrecL_q, galerkinProj_const, ite_eq_left rfl]
  have hLpos (p : ℕ) (h1 : 1 ≤ p) (h2 : p ≤ P) : pcReconstructLeft P UL zL zR p = 0 := by
    ext; · rw [pcReconstructLeft_h, pcReconstructDepthLeft_of_uniformBed hUL hz h1 h2]; rfl
    · rw [pcReconstructLeft_q, hrecL_q, galerkinProj_const, ite_eq_right (Nat.ne_of_gt h1)]; rfl
  have hR0 : pcReconstructRight P UR zL zR 0 = reconstructRight (UR 0) (zL 0) (zR 0) := by
    ext; · rw [pcReconstructRight_h, pcReconstructDepthRight_def, reconstructRight_h]
    · rw [pcReconstructRight_q, hrecR_q, galerkinProj_const, ite_eq_left rfl]
  have hRpos (p : ℕ) (h1 : 1 ≤ p) (h2 : p ≤ P) : pcReconstructRight P UR zL zR p = 0 := by
    ext; · rw [pcReconstructRight_h, pcReconstructDepthRight_of_uniformBed hUR hz h1 h2]; rfl
    · rw [pcReconstructRight_q, hrecR_q, galerkinProj_const, ite_eq_right (Nat.ne_of_gt h1)]; rfl
  rw [pcInterfaceFlux_def, pcFlowEval_of_pos_eq_zero hLpos, hL0,
    pcFlowEval_of_pos_eq_zero hRpos, hR0]

private lemma pcSourceProj_of_uniformBed (P : ℕ) {U_i : ℕ → FlowVec} {z_im1 z_i z_ip1 : ℕ → ℝ}
    (hUi : ∀ p, 1 ≤ p → p ≤ P → U_i p = 0) (hzL : ∀ p, 1 ≤ p → p ≤ P → z_i p = z_im1 p)
    (hzR : ∀ p, 1 ≤ p → p ≤ P → z_ip1 p = z_i p) (l : ℕ) :
    pcSourceProj g dx P U_i z_im1 z_i z_ip1 l =
      if l = 0 then sgmSource g dx (U_i 0) (z_im1 0) (z_i 0) (z_ip1 0) else 0 := by
  ext
  · split_ifs <;> simp
  · rw [pcSourceProj_q, sum_eq_single 0 (fun p hp hp0 ↦ by
        have hpP := Nat.lt_succ_iff.mp (mem_range.mp hp)
        rw [pcReconstructDepthRight_of_uniformBed hUi hzL (Nat.pos_of_ne_zero hp0) hpP,
          pcReconstructDepthLeft_of_uniformBed hUi hzR (Nat.pos_of_ne_zero hp0) hpP]; simp)
      (fun hnot ↦ absurd (mem_range.mpr (Nat.succ_pos P)) hnot),
      sum_eq_single 0 (fun s hs hs0 ↦ by
        have hsP := Nat.lt_succ_iff.mp (mem_range.mp hs)
        rw [hzR s (Nat.pos_of_ne_zero hs0) hsP, hzL s (Nat.pos_of_ne_zero hs0) hsP,
          interfaceBed_self, sub_self, mul_zero, zero_mul])
      (fun hnot ↦ absurd (mem_range.mpr (Nat.succ_pos P)) hnot), pcTriple_zero_left]
    rcases Nat.eq_zero_or_pos l with rfl | hl
    · rw [ite_eq_left rfl, ite_eq_left rfl, pcNormSq_zero, mul_one, pcReconstructDepthRight_def,
        pcReconstructDepthLeft_def, sgmSource_q, reconstructRight_h, reconstructLeft_h]; ring
    · rw [ite_eq_right hl.ne, ite_eq_right hl.ne', mul_zero, mul_zero, FlowVec.zero_q]

/-- Under spatially uniform higher-mode topographic uncertainty and vanishing higher flow modes,
`sgStep` reduces at mode `0` to `detStep` and preserves `0` on `1 ≤ l ≤ P` for any `Ftilde`
(`tsengSteadyState.tex`, lines 31–39). -/
theorem sgStep_eq_detStep_of_uniformBedUncertainty (P : ℕ) {U : ℤ → ℕ → FlowVec} {z : ℤ → ℕ → ℝ}
    (hz : ∀ j : ℤ, ∀ p, 1 ≤ p → p ≤ P → z (j + 1) p = z j p)
    (hU : ∀ j : ℤ, ∀ p, 1 ≤ p → p ≤ P → U j p = 0) (i : ℤ) :
    sgStep Ftilde g dt dx P U z i 0 =
        detStep Ftilde g dt dx (fun j ↦ U j 0) (fun j ↦ z j 0) i ∧
      ∀ l, 1 ≤ l → l ≤ P → sgStep Ftilde g dt dx P U z i l = 0 := by
  have hzL (p : ℕ) (h1 : 1 ≤ p) (h2 : p ≤ P) : z i p = z (i - 1) p := by
    simpa [sub_add_cancel] using hz (i - 1) p h1 h2
  have hFR := pcInterfaceFlux_of_uniformBed Ftilde (hU i) (hU (i + 1)) (hz i)
  have hFL := pcInterfaceFlux_of_uniformBed Ftilde (hU (i - 1)) (hU i) hzL
  have hproj {UL UR : ℕ → FlowVec} {zL zR : ℕ → ℝ} {F₀ : FlowVec}
      (hF₀ : ∀ ξ, pcInterfaceFlux Ftilde P UL UR zL zR ξ = F₀) (l : ℕ) :
      pcFluxProj Ftilde P UL UR zL zR l = if l = 0 then F₀ else 0 := by
    rcases Nat.eq_zero_or_pos l with rfl | hl
    · ext <;> simp [hF₀]
    · ext <;> simp only [pcFluxProj_h, pcFluxProj_q, hF₀, ensembleAvg_const_mul,
        ensembleAvg_pcBasis_of_pos hl, mul_zero, ite_eq_right hl.ne', FlowVec.zero_h,
        FlowVec.zero_q]
  refine ⟨?_, fun l hl1 hlP ↦ ?_⟩
  · rw [sgStep_def, detStep_def, pcNormSq_zero, div_one, hproj hFR 0, hproj hFL 0,
      pcSourceProj_of_uniformBed g dx P (hU i) hzL (hz i) 0]; simp
  · rw [sgStep_def, hU i l hl1 hlP, hproj hFR l, hproj hFL l,
      pcSourceProj_of_uniformBed g dx P (hU i) hzL (hz i) l]
    simp only [ite_eq_right (by omega : l ≠ 0), sub_self, smul_zero]

/-- Under spatially uniform higher-mode topographic uncertainty and vanishing higher flow modes,
`sgQuadStep` reduces at mode `0` to `detStep` whenever `1 ≤ N` and preserves `0` on `1 ≤ l ≤ P`
whenever `P < 2 * N` (in particular for `N = P + 1`). -/
theorem sgQuadStep_eq_detStep_of_uniformBedUncertainty (P N : ℕ)
    {U : ℤ → ℕ → FlowVec} {z : ℤ → ℕ → ℝ}
    (hz : ∀ j : ℤ, ∀ p, 1 ≤ p → p ≤ P → z (j + 1) p = z j p)
    (hU : ∀ j : ℤ, ∀ p, 1 ≤ p → p ≤ P → U j p = 0) (i : ℤ) :
    (1 ≤ N → sgQuadStep Ftilde g dt dx P N U z i 0 =
        detStep Ftilde g dt dx (fun j ↦ U j 0) (fun j ↦ z j 0) i) ∧
      (P < 2 * N → ∀ l, 1 ≤ l → l ≤ P → sgQuadStep Ftilde g dt dx P N U z i l = 0) := by
  have hzL (p : ℕ) (h1 : 1 ≤ p) (h2 : p ≤ P) : z i p = z (i - 1) p := by
    simpa [sub_add_cancel] using hz (i - 1) p h1 h2
  have hFR := pcInterfaceFlux_of_uniformBed Ftilde (hU i) (hU (i + 1)) (hz i)
  have hFL := pcInterfaceFlux_of_uniformBed Ftilde (hU (i - 1)) (hU i) hzL
  have hqproj {UL UR : ℕ → FlowVec} {zL zR : ℕ → ℝ} {F₀ : FlowVec}
      (hF₀ : ∀ ξ, pcInterfaceFlux Ftilde P UL UR zL zR ξ = F₀) {l : ℕ} (hlN : l < 2 * N) :
      pcFluxQuadProj Ftilde P N UL UR zL zR l = if l = 0 then F₀ else 0 := by
    ext <;> simp only [pcFluxQuadProj_h, pcFluxQuadProj_q, hF₀,
      gaussHermiteQuad_const_mul_pcBasis hlN] <;> split_ifs <;> rfl
  refine ⟨fun hN ↦ ?_, fun hPN l hl1 hlP ↦ ?_⟩
  · rw [sgQuadStep_def, detStep_def, pcNormSq_zero, div_one, hqproj hFR (by omega),
      hqproj hFL (by omega), pcSourceProj_of_uniformBed g dx P (hU i) hzL (hz i) 0]; simp
  · rw [sgQuadStep_def, hU i l hl1 hlP, hqproj hFR (lt_of_le_of_lt hlP hPN),
      hqproj hFL (lt_of_le_of_lt hlP hPN), pcSourceProj_of_uniformBed g dx P (hU i) hzL (hz i) l]
    simp only [ite_eq_right (by omega : l ≠ 0), sub_self, smul_zero]

/-- **Steady-State Lifting Under Uniform Bathymetric Uncertainty** (`tsengSteadyState.tex`,
lines 31–39): any deterministic steady state `U0` of `detStep` over an irregular mean bed `zMean`
lifts to a multi-step steady state of `sgQuadStep` across `0 ≤ l ≤ P` whenever higher-mode bed
uncertainty is spatially uniform and `P < 2 * N`, with zero depth/discharge variance and
free-surface variance equal to the topographic variance. -/
theorem sgQuadStep_steady_of_detSteady_uniformBedUncertainty {P N : ℕ} (hN : P < 2 * N)
    {U0 : ℤ → FlowVec} {zMean : ℤ → ℝ} (hSteady : ∀ j : ℤ, detStep Ftilde g dt dx U0 zMean j = U0 j)
    {U : ℤ → ℕ → FlowVec} {z : ℤ → ℕ → ℝ} (hz0 : ∀ j : ℤ, z j 0 = zMean j)
    (hz_unif : ∀ j : ℤ, ∀ p, 1 ≤ p → p ≤ P → z (j + 1) p = z j p)
    (hU0 : ∀ j : ℤ, U j 0 = U0 j) (hU_pos : ∀ j : ℤ, ∀ p, 1 ≤ p → p ≤ P → U j p = 0)
    (n : ℕ) (i : ℤ) :
    let Un := (fun V ↦ sgQuadStep Ftilde g dt dx P N V z)^[n] U
    (∀ l ≤ P, Un i l = U i l) ∧ pcMoment 2 (pcEval P (fun p ↦ (Un i p).h)) = 0 ∧
      pcMoment 2 (pcEval P (fun p ↦ (Un i p).q)) = 0 ∧
      pcMoment 2 (pcEval P (pcFreeSurface (Un i) (z i))) = pcMoment 2 (pcEval P (z i)) := by
  have hall (m : ℕ) : ∀ j : ℤ, ∀ l ≤ P,
      ((fun V ↦ sgQuadStep Ftilde g dt dx P N V z)^[m] U) j l = U j l := by
    induction m with
    | zero => exact fun _ _ _ ↦ rfl
    | succ m ih =>
      intro j l hl; rw [Function.iterate_succ_apply']
      set V := (fun W ↦ sgQuadStep Ftilde g dt dx P N W z)^[m] U
      have hstep := sgQuadStep_eq_detStep_of_uniformBedUncertainty Ftilde g dt dx P N hz_unif
        (fun k p hp1 hpP ↦ (ih k p hpP).trans (hU_pos k p hp1 hpP)) j
      rcases Nat.eq_zero_or_pos l with rfl | hl_pos
      · rw [hstep.1 (by omega), show (fun k : ℤ ↦ V k 0) = U0 from
          funext fun k ↦ (ih k 0 (Nat.zero_le P)).trans (hU0 k), funext hz0, hSteady j,
          (hU0 j).symm]
      · rw [hstep.2 hN l hl_pos hl, (hU_pos j l hl_pos hl).symm]
  dsimp only
  have hi := hall n i
  have hUn_pos (p : ℕ) (hp1 : 1 ≤ p) (hpP : p ≤ P) :
      ((fun V ↦ sgQuadStep Ftilde g dt dx P N V z)^[n] U) i p = 0 :=
    (hi p hpP).trans (hU_pos i p hp1 hpP)
  have hvar_zero {A : ℕ → ℝ} (hA : ∀ p, 1 ≤ p → p ≤ P → A p = 0) :
      pcMoment 2 (pcEval P A) = 0 := by
    rw [pcMoment_two_pcEval]
    exact sum_eq_zero fun p hp ↦ by simp [hA p (mem_Icc.mp hp).1 (mem_Icc.mp hp).2]
  exact ⟨hi, hvar_zero fun p h1 h2 ↦ by rw [hUn_pos p h1 h2, FlowVec.zero_h],
    hvar_zero fun p h1 h2 ↦ by rw [hUn_pos p h1 h2, FlowVec.zero_q],
    pcMoment_two_surface_eq_bed_of_det_depth fun p h1 h2 ↦ by rw [hUn_pos p h1 h2, FlowVec.zero_h]⟩

end UniformBedUncertainty

end Papers.arxiv_1907_06421
