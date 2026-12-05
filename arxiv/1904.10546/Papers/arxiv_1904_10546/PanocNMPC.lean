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

public import Papers.arxiv_1904_10546.LbfgsPanoc
public import Papers.arxiv_1904_10546.ObstacleAvoidance
public import Papers.arxiv_1904_10546.SingleShooting
public import Papers.arxiv_1904_10546.TrailerKinematics

/-!
# End-to-End L-BFGS PANOC for Smooth Obstacle-Avoidance NMPC

Capstone integration formalizing the smooth soft-constrained obstacle-avoidance single-shooting
NMPC objective and its reverse-mode automatic differentiation gradient, concrete instantiations on
the mobile-robot trailer obstacle-avoidance problems, and a joint non-vacuity witness linking
single-shooting NMPC with `Papers.arxiv_1904_10546.LbfgsPanoc` for Sathya et al.
(`arXiv:1904.10546v1`).

## Main declarations

* **Smooth soft-constrained obstacle-avoidance single-shooting NMPC**:
  `Papers.arxiv_1904_10546.softObstaclePenalty_eq_sum_obstaclePsi`,
  `Papers.arxiv_1904_10546.softObstaclePenaltyGrad`,
  `Papers.arxiv_1904_10546.hasFDerivAt_softObstaclePenalty`,
  `Papers.arxiv_1904_10546.hasGradientAt_softObstaclePenalty`,
  `Papers.arxiv_1904_10546.contDiff_one_softObstaclePenalty`,
  `Papers.arxiv_1904_10546.exists_hasLipschitzGrad_softObstaclePenalty_of_isBounded`,
  `Papers.arxiv_1904_10546.relaxedStageGradX`, `Papers.arxiv_1904_10546.relaxedStageGradU`,
  `Papers.arxiv_1904_10546.relaxedTermGrad`,
  `Papers.arxiv_1904_10546.hasFDerivAt_relaxedStageCost`,
  `Papers.arxiv_1904_10546.hasFDerivAt_relaxedTermCost`,
  `Papers.arxiv_1904_10546.hasFDerivAt_relaxedSingleShootingCost`,
  `Papers.arxiv_1904_10546.hasGradientAt_relaxedSingleShootingCost`,
  `Papers.arxiv_1904_10546.contDiff_one_shootingRollout`,
  `Papers.arxiv_1904_10546.contDiff_one_relaxedSingleShootingCost`.
* **Trailer obstacle-avoidance NMPC models and joint non-vacuity witness**:
  `Papers.arxiv_1904_10546.trailerPosCLM`, `Papers.arxiv_1904_10546.expStackedControlSet`,
  `Papers.arxiv_1904_10546.hilbertProjection_expStackedControlSet_apply`,
  `Papers.arxiv_1904_10546.stepJacX`,
  `Papers.arxiv_1904_10546.stepJacX_def`, `Papers.arxiv_1904_10546.stepJacU`,
  `Papers.arxiv_1904_10546.stepJacU_def`,
  `Papers.arxiv_1904_10546.stepJacX_eq_of_hasFDerivAt`,
  `Papers.arxiv_1904_10546.stepJacU_eq_of_hasFDerivAt`,
  `Papers.arxiv_1904_10546.hasFDerivAt_step_coprod`, `Papers.arxiv_1904_10546.trailerNMPCCost`,
  `Papers.arxiv_1904_10546.expTrailerNMPCCost`,
  `Papers.arxiv_1904_10546.simTrailerRK4NMPCCost`,
  `Papers.arxiv_1904_10546.trailerNMPCCost_nonneg`,
  `Papers.arxiv_1904_10546.contDiff_one_trailerNMPCCost`,
  `Papers.arxiv_1904_10546.contDiff_one_expTrailerNMPCCost_parabolic`,
  `Papers.arxiv_1904_10546.contDiff_one_expTrailerNMPCCost_trig`,
  `Papers.arxiv_1904_10546.contDiff_one_simTrailerRK4NMPCCost_parabolic`,
  `Papers.arxiv_1904_10546.contDiff_one_simTrailerRK4NMPCCost_trig`,
  `Papers.arxiv_1904_10546.hasGradientAt_trailerNMPCCost`,
  `Papers.arxiv_1904_10546.exists_isMinOn_expTrailerNMPCCost`,
  `Papers.arxiv_1904_10546.exists_hasLipschitzGrad_softObstaclePenalty_parabolic`,
  `Papers.arxiv_1904_10546.exists_hasLipschitzGrad_softObstaclePenalty_trig`,
  `Papers.arxiv_1904_10546.experimental_trailer_lbfgs_panoc_witness`.

## Source correspondence

From `arXiv:1904.10546v1`:

* `obstacle-avoidance.tex` (Equations (9), (12), (13a)–(13d), (16)) and `ad.tex`
  (repaired Algorithm 1):
  `Papers.arxiv_1904_10546.softObstaclePenalty_eq_sum_obstaclePsi`,
  `Papers.arxiv_1904_10546.softObstaclePenaltyGrad`,
  `Papers.arxiv_1904_10546.hasFDerivAt_softObstaclePenalty`,
  `Papers.arxiv_1904_10546.hasGradientAt_softObstaclePenalty`,
  `Papers.arxiv_1904_10546.contDiff_one_softObstaclePenalty`,
  `Papers.arxiv_1904_10546.exists_hasLipschitzGrad_softObstaclePenalty_of_isBounded`,
  `Papers.arxiv_1904_10546.relaxedStageGradX`, `Papers.arxiv_1904_10546.relaxedStageGradU`,
  `Papers.arxiv_1904_10546.relaxedTermGrad`,
  `Papers.arxiv_1904_10546.hasFDerivAt_relaxedStageCost`,
  `Papers.arxiv_1904_10546.hasFDerivAt_relaxedTermCost`,
  `Papers.arxiv_1904_10546.hasFDerivAt_relaxedSingleShootingCost`,
  `Papers.arxiv_1904_10546.hasGradientAt_relaxedSingleShootingCost`,
  `Papers.arxiv_1904_10546.contDiff_one_shootingRollout`,
  `Papers.arxiv_1904_10546.contDiff_one_relaxedSingleShootingCost`.
* `simulations.tex` (Equations (25a)–(25c), Figure 3,
  `μ = 10` RK4 obstacle-avoidance setup) and `experimental.tex` (Euler `10 Hz`, `N = 50`,
  `x_ref = (3.77, 1.40, 0)`, `Q = 0.1 I_3`, `R = 0.01 I_2`, `U = [-0.8, 0.8]^2`):
  `Papers.arxiv_1904_10546.trailerPosCLM`, `Papers.arxiv_1904_10546.expStackedControlSet`,
  `Papers.arxiv_1904_10546.hilbertProjection_expStackedControlSet_apply`,
  `Papers.arxiv_1904_10546.stepJacX`,
  `Papers.arxiv_1904_10546.stepJacX_def`, `Papers.arxiv_1904_10546.stepJacU`,
  `Papers.arxiv_1904_10546.stepJacU_def`,
  `Papers.arxiv_1904_10546.stepJacX_eq_of_hasFDerivAt`,
  `Papers.arxiv_1904_10546.stepJacU_eq_of_hasFDerivAt`,
  `Papers.arxiv_1904_10546.hasFDerivAt_step_coprod`, `Papers.arxiv_1904_10546.trailerNMPCCost`,
  `Papers.arxiv_1904_10546.expTrailerNMPCCost`,
  `Papers.arxiv_1904_10546.simTrailerRK4NMPCCost`,
  `Papers.arxiv_1904_10546.trailerNMPCCost_nonneg`,
  `Papers.arxiv_1904_10546.contDiff_one_trailerNMPCCost`,
  `Papers.arxiv_1904_10546.contDiff_one_expTrailerNMPCCost_parabolic`,
  `Papers.arxiv_1904_10546.contDiff_one_expTrailerNMPCCost_trig`,
  `Papers.arxiv_1904_10546.contDiff_one_simTrailerRK4NMPCCost_parabolic`,
  `Papers.arxiv_1904_10546.contDiff_one_simTrailerRK4NMPCCost_trig`,
  `Papers.arxiv_1904_10546.hasGradientAt_trailerNMPCCost`,
  `Papers.arxiv_1904_10546.exists_isMinOn_expTrailerNMPCCost`,
  `Papers.arxiv_1904_10546.exists_hasLipschitzGrad_softObstaclePenalty_parabolic`,
  `Papers.arxiv_1904_10546.exists_hasLipschitzGrad_softObstaclePenalty_trig`,
  `Papers.arxiv_1904_10546.experimental_trailer_lbfgs_panoc_witness`.
-/

@[expose] public section

open Filter Set
open scoped Matrix RealInnerProductSpace Topology

open Optimization PaperLib.Optimization

namespace Papers.arxiv_1904_10546

/-! ### Smooth Soft-Constrained Obstacle-Avoidance NMPC Calculus -/

section SmoothHelpers

private lemma contDiff_one_finset_prod {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} (s : Finset ι) (f : ι → E → ℝ) (hf : ∀ i ∈ s, ContDiff ℝ 1 (f i)) :
    ContDiff ℝ 1 (fun z ↦ ∏ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using contDiff_const (c := (1 : ℝ))
  | @insert a s ha ih =>
    have heq : (fun z ↦ ∏ i ∈ insert a s, f i z) = fun z ↦ f a z * ∏ i ∈ s, f i z :=
      funext fun z ↦ Finset.prod_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma contDiff_one_of_hasLipschitzGrad {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {L : ℝ} {f : E → ℝ} {g : E → E}
    (h : TauCeti.HasLipschitzGrad L f g) : ContDiff ℝ 1 f := by
  rw [contDiff_one_iff_hasFDerivAt]
  exact ⟨fun x ↦ innerSL ℝ (g x), (innerSL ℝ).continuous.comp h.continuous_grad, h.hasFDerivAt⟩

private lemma hasLipschitzGrad_const_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (c : ℝ) :
    TauCeti.HasLipschitzGrad 0 (fun _ : E ↦ c) (fun _ : E ↦ 0) :=
  ⟨le_rfl, fun x ↦ (hasFDerivAt_const c x).congr_fderiv
    (ContinuousLinearMap.ext fun _ ↦ by simp), fun _ _ ↦ by simp⟩

private lemma hasLipschitzGrad_add {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L₁ L₂ : ℝ} {f₁ f₂ : E → ℝ} {g₁ g₂ : E → E}
    (h₁ : TauCeti.HasLipschitzGrad L₁ f₁ g₁) (h₂ : TauCeti.HasLipschitzGrad L₂ f₂ g₂) :
    TauCeti.HasLipschitzGrad (L₁ + L₂) (fun x ↦ f₁ x + f₂ x) (fun x ↦ g₁ x + g₂ x) := by
  refine ⟨add_nonneg h₁.nonneg h₂.nonneg, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hsum := (h₁.hasFDerivAt x).add (h₂.hasFDerivAt x)
    refine hsum.congr_fderiv ?_
    ext v; simp
  · calc ‖(g₁ x + g₂ x) - (g₁ y + g₂ y)‖
        = ‖(g₁ x - g₁ y) + (g₂ x - g₂ y)‖ := by congr 1; abel
      _ ≤ ‖g₁ x - g₁ y‖ + ‖g₂ x - g₂ y‖ := norm_add_le _ _
      _ ≤ L₁ * ‖x - y‖ + L₂ * ‖x - y‖ := add_le_add (h₁.lipschitz x y) (h₂.lipschitz x y)
      _ = (L₁ + L₂) * ‖x - y‖ := by ring

private lemma hasLipschitzGrad_const_mul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : ℝ} {f : E → ℝ} {g : E → E} (c : ℝ) (h : TauCeti.HasLipschitzGrad L f g) :
    TauCeti.HasLipschitzGrad (|c| * L) (fun x ↦ c * f x) (fun x ↦ c • g x) := by
  refine ⟨mul_nonneg (abs_nonneg c) h.nonneg, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hmul := (h.hasFDerivAt x).const_mul c
    refine hmul.congr_fderiv ?_
    ext v; simp
  · rw [← smul_sub, norm_smul, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.lipschitz x y) (abs_nonneg c)

private lemma hasLipschitzGrad_finset_sum {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ι : Type*} (s : Finset ι) {L : ι → ℝ} {f : ι → E → ℝ}
    {g : ι → E → E} (h : ∀ i ∈ s, TauCeti.HasLipschitzGrad (L i) (f i) (g i)) :
    TauCeti.HasLipschitzGrad (∑ i ∈ s, L i)
      (fun x ↦ ∑ i ∈ s, f i x) (fun x ↦ ∑ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasLipschitzGrad_const_zero (E := E) 0
  | @insert a s ha ih =>
    have hf : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x :=
      funext fun x ↦ Finset.sum_insert ha
    have hg : (fun x ↦ ∑ i ∈ insert a s, g i x) = fun x ↦ g a x + ∑ i ∈ s, g i x :=
      funext fun x ↦ Finset.sum_insert ha
    rw [Finset.sum_insert ha, hf, hg]
    exact hasLipschitzGrad_add (h a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma hasLipschitzGrad_comp_affine {H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
    {L : ℝ} {φ : K → ℝ} {gφ : K → K} (hφ : TauCeti.HasLipschitzGrad L φ gφ)
    (A : H →L[ℝ] K) (b : K) :
    TauCeti.HasLipschitzGrad (L * ‖A.adjoint‖ * ‖A‖)
      (fun u ↦ φ (A u + b)) (fun u ↦ A.adjoint (gφ (A u + b))) := by
  refine ⟨mul_nonneg (mul_nonneg hφ.nonneg (norm_nonneg _)) (norm_nonneg _), fun u ↦ ?_,
    fun x y ↦ ?_⟩
  · have haff : HasFDerivAt (fun w : H ↦ A w + b) A u := A.hasFDerivAt.add_const b
    have hcomp := (hφ.hasFDerivAt (A u + b)).comp u haff
    refine hcomp.congr_fderiv ?_
    ext v
    simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply]
    exact (ContinuousLinearMap.adjoint_inner_left A v (gφ (A u + b))).symm
  · calc ‖A.adjoint (gφ (A x + b)) - A.adjoint (gφ (A y + b))‖
        = ‖A.adjoint (gφ (A x + b) - gφ (A y + b))‖ := by rw [map_sub]
      _ ≤ ‖A.adjoint‖ * ‖gφ (A x + b) - gφ (A y + b)‖ := A.adjoint.le_opNorm _
      _ ≤ ‖A.adjoint‖ * (L * ‖(A x + b) - (A y + b)‖) :=
          mul_le_mul_of_nonneg_left (hφ.lipschitz (A x + b) (A y + b)) (norm_nonneg _)
      _ = ‖A.adjoint‖ * (L * ‖A (x - y)‖) := by rw [add_sub_add_right_eq_sub, map_sub]
      _ ≤ ‖A.adjoint‖ * (L * (‖A‖ * ‖x - y‖)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (A.le_opNorm (x - y)) hφ.nonneg) (norm_nonneg _)
      _ = (L * ‖A.adjoint‖ * ‖A‖) * ‖x - y‖ := by ring

end SmoothHelpers

section SoftObstacleCalculus

variable {E : Type*}

/-- Exact identity linking `Papers.arxiv_1904_10546.softObstaclePenalty` to
`Papers.arxiv_1904_10546.obstaclePsi`:
`softObstaclePenalty η h z = ∑ j, 2 * η j * obstaclePsi (h j) z`. -/
theorem softObstaclePenalty_eq_sum_obstaclePsi {q : ℕ} {m : Fin q → ℕ} (η : Fin q → ℝ)
    (h : ∀ j : Fin q, Fin (m j) → E → ℝ) (z : E) :
    softObstaclePenalty η h z = ∑ j : Fin q, 2 * η j * obstaclePsi (h j) z := by
  rw [softObstaclePenalty_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [obstaclePsi_def]
  have hprod : ∏ i : Fin (m j), posPartSq (h j i z) =
      ∏ i : Fin (m j), (max (h j i z) 0) ^ 2 :=
    Finset.prod_congr rfl fun i _ ↦ posPartSq_def (h j i z)
  rw [hprod]; ring

end SoftObstacleCalculus

section SoftObstacleInner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Explicit gradient field `∑ j, (2 * η j) • obstaclePsiGrad (h j) (gh j) z` for
`Papers.arxiv_1904_10546.softObstaclePenalty`. -/
def softObstaclePenaltyGrad {q : ℕ} {m : Fin q → ℕ} (η : Fin q → ℝ)
    (h : ∀ j : Fin q, Fin (m j) → E → ℝ) (gh : ∀ j : Fin q, Fin (m j) → E → E) (z : E) : E :=
  ∑ j : Fin q, (2 * η j) • obstaclePsiGrad (h j) (gh j) z

/-- Definitional unfolding of `Papers.arxiv_1904_10546.softObstaclePenaltyGrad`. -/
theorem softObstaclePenaltyGrad_def {q : ℕ} {m : Fin q → ℕ} (η : Fin q → ℝ)
    (h : ∀ j : Fin q, Fin (m j) → E → ℝ) (gh : ∀ j : Fin q, Fin (m j) → E → E) (z : E) :
    softObstaclePenaltyGrad η h gh z =
      ∑ j : Fin q, (2 * η j) • obstaclePsiGrad (h j) (gh j) z := rfl

/-- Exact Fréchet derivative of `Papers.arxiv_1904_10546.softObstaclePenalty` on a real inner
product space. -/
theorem hasFDerivAt_softObstaclePenalty {q : ℕ} {m : Fin q → ℕ} (η : Fin q → ℝ)
    {h : ∀ j : Fin q, Fin (m j) → E → ℝ} {gh : ∀ j : Fin q, Fin (m j) → E → E} {z : E}
    (hh : ∀ (j : Fin q) (i : Fin (m j)), HasFDerivAt (h j i) (innerSL ℝ (gh j i z)) z) :
    HasFDerivAt (softObstaclePenalty η h)
      (innerSL ℝ (softObstaclePenaltyGrad η h gh z)) z := by
  have hfun : softObstaclePenalty η h = fun w ↦ ∑ j : Fin q, 2 * η j * obstaclePsi (h j) w :=
    funext fun w ↦ softObstaclePenalty_eq_sum_obstaclePsi η h w
  rw [hfun]
  have hterm : ∀ j : Fin q,
      HasFDerivAt (fun w ↦ 2 * η j * obstaclePsi (h j) w)
        ((2 * η j) • innerSL ℝ (obstaclePsiGrad (h j) (gh j) z)) z := fun j ↦
    (hasFDerivAt_obstaclePsi (hh j)).const_mul (2 * η j)
  have hsum := HasFDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ hterm j
  refine hsum.congr_fderiv ?_
  ext v; simp [softObstaclePenaltyGrad_def]

/-- Exact gradient of `Papers.arxiv_1904_10546.softObstaclePenalty` on a real Hilbert space. -/
theorem hasGradientAt_softObstaclePenalty [CompleteSpace E] {q : ℕ} {m : Fin q → ℕ} (η : Fin q → ℝ)
    {h : ∀ j : Fin q, Fin (m j) → E → ℝ} {gh : ∀ j : Fin q, Fin (m j) → E → E} {z : E}
    (hh : ∀ (j : Fin q) (i : Fin (m j)), HasFDerivAt (h j i) (innerSL ℝ (gh j i z)) z) :
    HasGradientAt (softObstaclePenalty η h) (softObstaclePenaltyGrad η h gh z) z := by
  rw [hasGradientAt_iff_hasFDerivAt]
  exact hasFDerivAt_softObstaclePenalty η hh

/-- Global `C¹` regularity of `Papers.arxiv_1904_10546.softObstaclePenalty` whenever all obstacle
defining
functions `h j i` are `C¹`. -/
theorem contDiff_one_softObstaclePenalty {q : ℕ} {m : Fin q → ℕ} (η : Fin q → ℝ)
    {h : ∀ j : Fin q, Fin (m j) → E → ℝ}
    (hC1 : ∀ (j : Fin q) (i : Fin (m j)), ContDiff ℝ 1 (h j i)) :
    ContDiff ℝ 1 (softObstaclePenalty η h) := by
  have hfun : softObstaclePenalty η h = fun z ↦
      ∑ j : Fin q, η j * ∏ i : Fin (m j), posPartSq (h j i z) := by
    ext z; rw [softObstaclePenalty_def]; simp_rw [← posPartSq_def]
  rw [hfun]
  refine ContDiff.sum fun j _ ↦ contDiff_const.mul (contDiff_one_finset_prod Finset.univ _
    fun i _ ↦ contDiff_one_posPartSq.comp (hC1 j i))

/-- Global `C^{1,1}` smoothness of `Papers.arxiv_1904_10546.softObstaclePenalty` on a
finite-dimensional real
inner product space when every obstacle set `obstacleSet (h j)` is bounded and every defining
function `h j i` is `C^{1,1}`. -/
theorem exists_hasLipschitzGrad_softObstaclePenalty_of_isBounded [FiniteDimensional ℝ E] {q : ℕ}
    {m : Fin q → ℕ} (η : Fin q → ℝ) {L : ∀ j : Fin q, Fin (m j) → ℝ}
    {h : ∀ j : Fin q, Fin (m j) → E → ℝ} {gh : ∀ j : Fin q, Fin (m j) → E → E}
    (hh : ∀ (j : Fin q) (i : Fin (m j)), TauCeti.HasLipschitzGrad (L j i) (h j i) (gh j i))
    (hbdd : ∀ j : Fin q, Bornology.IsBounded (obstacleSet (h j))) :
    ∃ Lh : ℝ, TauCeti.HasLipschitzGrad Lh
      (softObstaclePenalty η h) (softObstaclePenaltyGrad η h gh) := by
  choose Lψ hLψ using
    fun j : Fin q ↦ exists_hasLipschitzGrad_obstaclePsi_of_isBounded (hh j) (hbdd j)
  refine ⟨∑ j : Fin q, |2 * η j| * Lψ j, ?_⟩
  have hfun : softObstaclePenalty η h = fun z ↦ ∑ j : Fin q, 2 * η j * obstaclePsi (h j) z :=
    funext fun z ↦ softObstaclePenalty_eq_sum_obstaclePsi η h z
  have hgrad : softObstaclePenaltyGrad η h gh =
      fun z ↦ ∑ j : Fin q, (2 * η j) • obstaclePsiGrad (h j) (gh j) z :=
    funext fun z ↦ softObstaclePenaltyGrad_def η h gh z
  rw [hfun, hgrad]
  exact hasLipschitzGrad_finset_sum Finset.univ fun j _ ↦
    hasLipschitzGrad_const_mul (2 * η j) (hLψ j)

end SoftObstacleInner

section RelaxedStageNoComplete

variable {H_x H_u : Type*}
  [NormedAddCommGroup H_x] [InnerProductSpace ℝ H_x]
  [NormedAddCommGroup H_u] [InnerProductSpace ℝ H_u]

/-- Control gradient of `Papers.arxiv_1904_10546.relaxedStageCost` combining nominal control
gradient and
domain inequality penalty control gradient. -/
def relaxedStageGradU {n_c : ℕ} (gradU : H_x → H_u → H_u)
    (β : ℝ) (g : H_x × H_u → Fin n_c → ℝ) (dg : Fin n_c → H_x × H_u → H_x × H_u)
    (x : H_x) (u : H_u) : H_u :=
  gradU x u + (ineqPenaltyGrad β g dg (x, u)).2

/-- Definitional unfolding of `Papers.arxiv_1904_10546.relaxedStageGradU`. -/
theorem relaxedStageGradU_def {n_c : ℕ} (gradU : H_x → H_u → H_u)
    (β : ℝ) (g : H_x × H_u → Fin n_c → ℝ) (dg : Fin n_c → H_x × H_u → H_x × H_u)
    (x : H_x) (u : H_u) :
    relaxedStageGradU gradU β g dg x u = gradU x u + (ineqPenaltyGrad β g dg (x, u)).2 := rfl

/-- Terminal gradient of `Papers.arxiv_1904_10546.relaxedTermCost` combining nominal terminal
gradient and
terminal inequality penalty gradient. -/
def relaxedTermGrad {n_c : ℕ} (gradTerm : H_x → H_x) (βN : ℝ)
    (gN : H_x → Fin n_c → ℝ) (dgN : Fin n_c → H_x → H_x) (x : H_x) : H_x :=
  gradTerm x + ineqPenaltyGrad βN gN dgN x

/-- Definitional unfolding of `Papers.arxiv_1904_10546.relaxedTermGrad`. -/
theorem relaxedTermGrad_def {n_c : ℕ} (gradTerm : H_x → H_x) (βN : ℝ)
    (gN : H_x → Fin n_c → ℝ) (dgN : Fin n_c → H_x → H_x) (x : H_x) :
    relaxedTermGrad gradTerm βN gN dgN x = gradTerm x + ineqPenaltyGrad βN gN dgN x := rfl

/-- Exact Fréchet derivative of `Papers.arxiv_1904_10546.relaxedTermCost`. -/
theorem hasFDerivAt_relaxedTermCost {n_c : ℕ} {ℓN : H_x → ℝ} {gradTerm : H_x → H_x}
    (βN : ℝ) {gN : H_x → Fin n_c → ℝ} {dgN : Fin n_c → H_x → H_x} {x : H_x}
    (hℓN : HasFDerivAt ℓN (innerSL ℝ (gradTerm x)) x)
    (hgN : ∀ i : Fin n_c, HasFDerivAt (fun z ↦ gN z i) (innerSL ℝ (dgN i x)) x) :
    HasFDerivAt (relaxedTermCost ℓN βN gN)
      (innerSL ℝ (relaxedTermGrad gradTerm βN gN dgN x)) x := by
  have hfun : relaxedTermCost ℓN βN gN = fun z ↦ ℓN z + ineqPenalty βN gN z :=
    funext fun z ↦ relaxedTermCost_def ℓN βN gN z
  rw [hfun]
  refine (hℓN.add (hasFDerivAt_ineqPenalty βN hgN)).congr_fderiv ?_
  ext δx; simp [relaxedTermGrad_def, ineqPenaltyGrad_def]

end RelaxedStageNoComplete

section RelaxedStageAdjoint

variable {H_x H_u H_d : Type*}
  [NormedAddCommGroup H_x] [InnerProductSpace ℝ H_x] [CompleteSpace H_x]
  [NormedAddCommGroup H_u] [InnerProductSpace ℝ H_u]
  [NormedAddCommGroup H_d] [InnerProductSpace ℝ H_d] [CompleteSpace H_d]

/-- State gradient of `Papers.arxiv_1904_10546.relaxedStageCost` combining nominal stage gradient,
domain
inequality penalty gradient, and adjoint-pulled-back soft obstacle gradient. -/
noncomputable def relaxedStageGradX {n_c q : ℕ} {m : Fin q → ℕ}
    (gradX : H_x → H_u → H_x) (pos : H_x → H_d) (dpos : H_x → (H_x →L[ℝ] H_d))
    (β : ℝ) (g : H_x × H_u → Fin n_c → ℝ) (dg : Fin n_c → H_x × H_u → H_x × H_u)
    (η : Fin q → ℝ) (h : ∀ j : Fin q, Fin (m j) → H_d → ℝ)
    (gh : ∀ j : Fin q, Fin (m j) → H_d → H_d) (x : H_x) (u : H_u) : H_x :=
  gradX x u + (ineqPenaltyGrad β g dg (x, u)).1 +
    ContinuousLinearMap.adjoint (dpos x) (softObstaclePenaltyGrad η h gh (pos x))

/-- Definitional unfolding of `Papers.arxiv_1904_10546.relaxedStageGradX`. -/
theorem relaxedStageGradX_def {n_c q : ℕ} {m : Fin q → ℕ}
    (gradX : H_x → H_u → H_x) (pos : H_x → H_d) (dpos : H_x → (H_x →L[ℝ] H_d))
    (β : ℝ) (g : H_x × H_u → Fin n_c → ℝ) (dg : Fin n_c → H_x × H_u → H_x × H_u)
    (η : Fin q → ℝ) (h : ∀ j : Fin q, Fin (m j) → H_d → ℝ)
    (gh : ∀ j : Fin q, Fin (m j) → H_d → H_d) (x : H_x) (u : H_u) :
    relaxedStageGradX gradX pos dpos β g dg η h gh x u =
      gradX x u + (ineqPenaltyGrad β g dg (x, u)).1 +
        ContinuousLinearMap.adjoint (dpos x) (softObstaclePenaltyGrad η h gh (pos x)) := rfl

/-- Exact joint Fréchet derivative of `Papers.arxiv_1904_10546.relaxedStageCost` in `(x, u)`. -/
theorem hasFDerivAt_relaxedStageCost {n_c q : ℕ} {m : Fin q → ℕ}
    {ℓ : H_x → H_u → ℝ} {gradX : H_x → H_u → H_x} {gradU : H_x → H_u → H_u}
    {pos : H_x → H_d} {dpos : H_x → (H_x →L[ℝ] H_d)}
    (β : ℝ) {g : H_x × H_u → Fin n_c → ℝ} {dg : Fin n_c → H_x × H_u → H_x × H_u}
    (η : Fin q → ℝ) {h : ∀ j : Fin q, Fin (m j) → H_d → ℝ}
    {gh : ∀ j : Fin q, Fin (m j) → H_d → H_d} {x : H_x} {u : H_u}
    (hℓ : HasFDerivAt (fun p : H_x × H_u ↦ ℓ p.1 p.2)
      ((innerSL ℝ (gradX x u)).coprod (innerSL ℝ (gradU x u))) (x, u))
    (hpos : HasFDerivAt pos (dpos x) x)
    (hg : ∀ i : Fin n_c, HasFDerivAt (fun p : H_x × H_u ↦ g p i)
      ((innerSL ℝ (dg i (x, u)).1).coprod (innerSL ℝ (dg i (x, u)).2)) (x, u))
    (hh : ∀ (j : Fin q) (i : Fin (m j)),
      HasFDerivAt (h j i) (innerSL ℝ (gh j i (pos x))) (pos x)) :
    HasFDerivAt (fun p : H_x × H_u ↦ relaxedStageCost ℓ pos β g η h p.1 p.2)
      ((innerSL ℝ (relaxedStageGradX gradX pos dpos β g dg η h gh x u)).coprod
        (innerSL ℝ (relaxedStageGradU gradU β g dg x u))) (x, u) := by
  have hg_pen := hasFDerivAt_ineqPenalty β hg
  have hfst : HasFDerivAt (fun p : H_x × H_u ↦ p.1) (ContinuousLinearMap.fst ℝ H_x H_u) (x, u) :=
    by simpa using (hasFDerivAt_id (𝕜 := ℝ) (x, u)).fst
  have hpos_fst : HasFDerivAt (fun p : H_x × H_u ↦ pos p.1)
      ((dpos x).comp (ContinuousLinearMap.fst ℝ H_x H_u)) (x, u) :=
    hpos.comp (x, u) hfst
  have hobs := hasFDerivAt_softObstaclePenalty η hh
  have hobs_comp := hobs.comp (x, u) hpos_fst
  have hfun : (fun p : H_x × H_u ↦ relaxedStageCost ℓ pos β g η h p.1 p.2) =
      fun p ↦ (ℓ p.1 p.2 + ineqPenalty β g p) + softObstaclePenalty η h (pos p.1) :=
    funext fun p ↦ relaxedStageCost_def ℓ pos β g η h p.1 p.2
  rw [hfun]
  refine ((hℓ.add hg_pen).add hobs_comp).congr_fderiv ?_
  apply ContinuousLinearMap.ext
  rintro ⟨δx, δu⟩
  simp only [add_apply, ContinuousLinearMap.coprod_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', sum_apply, smul_apply, smul_eq_mul, innerSL_apply_apply,
    relaxedStageGradX_def, relaxedStageGradU_def, ineqPenaltyGrad_def, Prod.fst_sum, Prod.snd_sum,
    Prod.smul_fst, Prod.smul_snd, inner_add_left, sum_inner, real_inner_smul_left, mul_add]
  rw [ContinuousLinearMap.adjoint_inner_left (dpos x) δx (softObstaclePenaltyGrad η h gh (pos x)),
    Finset.sum_add_distrib]
  ring

end RelaxedStageAdjoint

section RelaxedSingleShootingCalculus

variable {N : ℕ} {H_x H_u H_d : Type*}
  [NormedAddCommGroup H_x] [InnerProductSpace ℝ H_x] [CompleteSpace H_x]
  [NormedAddCommGroup H_u] [InnerProductSpace ℝ H_u] [CompleteSpace H_u]
  [NormedAddCommGroup H_d] [InnerProductSpace ℝ H_d] [CompleteSpace H_d]

/-- **End-to-end reverse-mode AD Fréchet derivative of the soft-constrained single-shooting NMPC
objective**: expresses the Fréchet derivative in terms of `adjointControlGrad`, `ineqPenaltyGrad`,
and `softObstaclePenaltyGrad` (`obstaclePsiGrad`). -/
theorem hasFDerivAt_relaxedSingleShootingCost {n_c : Fin N → ℕ} {n_cN : ℕ}
    {q : Fin N → ℕ} {m : ∀ k : Fin N, Fin (q k) → ℕ}
    {f : Fin N → H_x → H_u → H_x}
    {dfx : Fin N → H_x → H_u → (H_x →L[ℝ] H_x)}
    {dfu : Fin N → H_x → H_u → (H_u →L[ℝ] H_x)}
    {ℓ : Fin N → H_x → H_u → ℝ}
    {gradX : Fin N → H_x → H_u → H_x} {gradU : Fin N → H_x → H_u → H_u}
    {ℓN : H_x → ℝ} {gradTerm : H_x → H_x}
    {pos : H_x → H_d} {dpos : H_x → (H_x →L[ℝ] H_d)}
    {β : Fin N → ℝ} {g : ∀ k : Fin N, H_x × H_u → Fin (n_c k) → ℝ}
    {dg : ∀ k : Fin N, Fin (n_c k) → H_x × H_u → H_x × H_u}
    {βN : ℝ} {gN : H_x → Fin n_cN → ℝ} {dgN : Fin n_cN → H_x → H_x}
    {η : ∀ k : Fin N, Fin (q k) → ℝ}
    {h : ∀ (k : Fin N) (j : Fin (q k)), Fin (m k j) → H_d → ℝ}
    {gh : ∀ (k : Fin N) (j : Fin (q k)), Fin (m k j) → H_d → H_d}
    {x₀ : H_x} {u : WithLp 2 (Fin N → H_u)}
    (hf : ∀ k : Fin N,
      HasFDerivAt (fun p : H_x × H_u ↦ f k p.1 p.2)
        ((dfx k (shootingRollout f x₀ u k.castSucc) (u.ofLp k)).coprod
          (dfu k (shootingRollout f x₀ u k.castSucc) (u.ofLp k)))
        (shootingRollout f x₀ u k.castSucc, u.ofLp k))
    (hpos : ∀ k : Fin N,
      HasFDerivAt pos (dpos (shootingRollout f x₀ u k.castSucc))
        (shootingRollout f x₀ u k.castSucc))
    (hℓ : ∀ k : Fin N,
      HasFDerivAt (fun p : H_x × H_u ↦ ℓ k p.1 p.2)
        ((innerSL ℝ (gradX k (shootingRollout f x₀ u k.castSucc) (u.ofLp k))).coprod
          (innerSL ℝ (gradU k (shootingRollout f x₀ u k.castSucc) (u.ofLp k))))
        (shootingRollout f x₀ u k.castSucc, u.ofLp k))
    (hg : ∀ (k : Fin N) (i : Fin (n_c k)),
      HasFDerivAt (fun p : H_x × H_u ↦ g k p i)
        ((innerSL ℝ (dg k i (shootingRollout f x₀ u k.castSucc, u.ofLp k)).1).coprod
          (innerSL ℝ (dg k i (shootingRollout f x₀ u k.castSucc, u.ofLp k)).2))
        (shootingRollout f x₀ u k.castSucc, u.ofLp k))
    (hh : ∀ (k : Fin N) (j : Fin (q k)) (i : Fin (m k j)),
      HasFDerivAt (h k j i)
        (innerSL ℝ (gh k j i (pos (shootingRollout f x₀ u k.castSucc))))
        (pos (shootingRollout f x₀ u k.castSucc)))
    (hℓN : HasFDerivAt ℓN
      (innerSL ℝ (gradTerm (shootingRollout f x₀ u (Fin.last N))))
      (shootingRollout f x₀ u (Fin.last N)))
    (hgN : ∀ i : Fin n_cN,
      HasFDerivAt (fun z ↦ gN z i)
        (innerSL ℝ (dgN i (shootingRollout f x₀ u (Fin.last N))))
        (shootingRollout f x₀ u (Fin.last N))) :
    HasFDerivAt
      (singleShootingCost f
        (fun k ↦ relaxedStageCost (ℓ k) pos (β k) (g k) (η k) (h k))
        (relaxedTermCost ℓN βN gN) x₀)
      (innerSL ℝ (adjointControlGrad f dfx dfu
        (fun k ↦ relaxedStageGradX (gradX k) pos dpos (β k) (g k) (dg k) (η k) (h k) (gh k))
        (fun k ↦ relaxedStageGradU (gradU k) (β k) (g k) (dg k))
        (relaxedTermGrad gradTerm βN gN dgN) x₀ u)) u :=
  hasFDerivAt_singleShootingCost hf
    (fun k ↦ hasFDerivAt_relaxedStageCost (β k) (η k) (hℓ k) (hpos k) (hg k) (hh k))
    (hasFDerivAt_relaxedTermCost βN hℓN hgN)

/-- **End-to-end reverse-mode AD Hilbert gradient of the soft-constrained single-shooting NMPC
objective**. -/
theorem hasGradientAt_relaxedSingleShootingCost {n_c : Fin N → ℕ} {n_cN : ℕ}
    {q : Fin N → ℕ} {m : ∀ k : Fin N, Fin (q k) → ℕ}
    {f : Fin N → H_x → H_u → H_x}
    {dfx : Fin N → H_x → H_u → (H_x →L[ℝ] H_x)}
    {dfu : Fin N → H_x → H_u → (H_u →L[ℝ] H_x)}
    {ℓ : Fin N → H_x → H_u → ℝ}
    {gradX : Fin N → H_x → H_u → H_x} {gradU : Fin N → H_x → H_u → H_u}
    {ℓN : H_x → ℝ} {gradTerm : H_x → H_x}
    {pos : H_x → H_d} {dpos : H_x → (H_x →L[ℝ] H_d)}
    {β : Fin N → ℝ} {g : ∀ k : Fin N, H_x × H_u → Fin (n_c k) → ℝ}
    {dg : ∀ k : Fin N, Fin (n_c k) → H_x × H_u → H_x × H_u}
    {βN : ℝ} {gN : H_x → Fin n_cN → ℝ} {dgN : Fin n_cN → H_x → H_x}
    {η : ∀ k : Fin N, Fin (q k) → ℝ}
    {h : ∀ (k : Fin N) (j : Fin (q k)), Fin (m k j) → H_d → ℝ}
    {gh : ∀ (k : Fin N) (j : Fin (q k)), Fin (m k j) → H_d → H_d}
    {x₀ : H_x} {u : WithLp 2 (Fin N → H_u)}
    (hf : ∀ k : Fin N,
      HasFDerivAt (fun p : H_x × H_u ↦ f k p.1 p.2)
        ((dfx k (shootingRollout f x₀ u k.castSucc) (u.ofLp k)).coprod
          (dfu k (shootingRollout f x₀ u k.castSucc) (u.ofLp k)))
        (shootingRollout f x₀ u k.castSucc, u.ofLp k))
    (hpos : ∀ k : Fin N,
      HasFDerivAt pos (dpos (shootingRollout f x₀ u k.castSucc))
        (shootingRollout f x₀ u k.castSucc))
    (hℓ : ∀ k : Fin N,
      HasFDerivAt (fun p : H_x × H_u ↦ ℓ k p.1 p.2)
        ((innerSL ℝ (gradX k (shootingRollout f x₀ u k.castSucc) (u.ofLp k))).coprod
          (innerSL ℝ (gradU k (shootingRollout f x₀ u k.castSucc) (u.ofLp k))))
        (shootingRollout f x₀ u k.castSucc, u.ofLp k))
    (hg : ∀ (k : Fin N) (i : Fin (n_c k)),
      HasFDerivAt (fun p : H_x × H_u ↦ g k p i)
        ((innerSL ℝ (dg k i (shootingRollout f x₀ u k.castSucc, u.ofLp k)).1).coprod
          (innerSL ℝ (dg k i (shootingRollout f x₀ u k.castSucc, u.ofLp k)).2))
        (shootingRollout f x₀ u k.castSucc, u.ofLp k))
    (hh : ∀ (k : Fin N) (j : Fin (q k)) (i : Fin (m k j)),
      HasFDerivAt (h k j i)
        (innerSL ℝ (gh k j i (pos (shootingRollout f x₀ u k.castSucc))))
        (pos (shootingRollout f x₀ u k.castSucc)))
    (hℓN : HasFDerivAt ℓN
      (innerSL ℝ (gradTerm (shootingRollout f x₀ u (Fin.last N))))
      (shootingRollout f x₀ u (Fin.last N)))
    (hgN : ∀ i : Fin n_cN,
      HasFDerivAt (fun z ↦ gN z i)
        (innerSL ℝ (dgN i (shootingRollout f x₀ u (Fin.last N))))
        (shootingRollout f x₀ u (Fin.last N))) :
    HasGradientAt
      (singleShootingCost f
        (fun k ↦ relaxedStageCost (ℓ k) pos (β k) (g k) (η k) (h k))
        (relaxedTermCost ℓN βN gN) x₀)
      (adjointControlGrad f dfx dfu
        (fun k ↦ relaxedStageGradX (gradX k) pos dpos (β k) (g k) (dg k) (η k) (h k) (gh k))
        (fun k ↦ relaxedStageGradU (gradU k) (β k) (g k) (dg k))
        (relaxedTermGrad gradTerm βN gN dgN) x₀ u) u :=
  hasGradientAt_singleShootingCost hf
    (fun k ↦ hasFDerivAt_relaxedStageCost (β k) (η k) (hℓ k) (hpos k) (hg k) (hh k))
    (hasFDerivAt_relaxedTermCost βN hℓN hgN)

end RelaxedSingleShootingCalculus

section RelaxedSingleShootingContDiff

variable {N : ℕ} {H_x H_u H_d : Type*}
  [NormedAddCommGroup H_x] [InnerProductSpace ℝ H_x]
  [NormedAddCommGroup H_u] [InnerProductSpace ℝ H_u]
  [NormedAddCommGroup H_d] [InnerProductSpace ℝ H_d]

/-- Continuous differentiability (`C¹`) of every single-shooting rollout map
`u ↦ shootingRollout f x₀ u i` when each discrete dynamics map `f k` is `C¹`. -/
theorem contDiff_one_shootingRollout {f : Fin N → H_x → H_u → H_x}
    (hf : ∀ k : Fin N, ContDiff ℝ 1 (fun p : H_x × H_u ↦ f k p.1 p.2))
    (x₀ : H_x) (i : Fin (N + 1)) :
    ContDiff ℝ 1 (fun u : WithLp 2 (Fin N → H_u) ↦ shootingRollout f x₀ u i) := by
  refine Fin.induction ?_ ?_ i
  · have h0 : (fun u : WithLp 2 (Fin N → H_u) ↦ shootingRollout f x₀ u 0) = fun _ ↦ x₀ :=
      funext fun u ↦ shootingRollout_zero f x₀ u
    rw [h0]
    exact contDiff_const
  · intro k hk
    have hsucc : (fun u : WithLp 2 (Fin N → H_u) ↦ shootingRollout f x₀ u k.succ) =
        (fun p : H_x × H_u ↦ f k p.1 p.2) ∘
          fun u ↦ (shootingRollout f x₀ u k.castSucc, u.ofLp k) :=
      funext fun u ↦ shootingRollout_succ f x₀ u k
    rw [hsucc]
    have hproj : ContDiff ℝ 1 (fun u : WithLp 2 (Fin N → H_u) ↦ u.ofLp k) :=
      (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin N ↦ H_u) k).contDiff
    exact (hf k).comp (hk.prodMk hproj)

private lemma contDiff_one_ineqPenalty {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} (β : ℝ) {g : E → Fin m → ℝ} (hg : ∀ i : Fin m, ContDiff ℝ 1 (fun w ↦ g w i)) :
    ContDiff ℝ 1 (ineqPenalty β g) := by
  have hfun : ineqPenalty β g = fun w ↦ β * ∑ i : Fin m, posPartSq (g w i) := by
    ext w
    rw [ineqPenalty_def]
    simp_rw [← posPartSq_def]
  rw [hfun]
  exact contDiff_const.mul (ContDiff.sum fun i _ ↦ contDiff_one_posPartSq.comp (hg i))

/-- End-to-end global `C¹` regularity of the soft-constrained single-shooting NMPC objective on
`WithLp 2 (Fin N → H_u)`. -/
theorem contDiff_one_relaxedSingleShootingCost {n_c : Fin N → ℕ} {n_cN : ℕ}
    {q : Fin N → ℕ} {m : ∀ k : Fin N, Fin (q k) → ℕ}
    {f : Fin N → H_x → H_u → H_x}
    (hf : ∀ k : Fin N, ContDiff ℝ 1 (fun p : H_x × H_u ↦ f k p.1 p.2))
    {ℓ : Fin N → H_x → H_u → ℝ}
    (hℓ : ∀ k : Fin N, ContDiff ℝ 1 (fun p : H_x × H_u ↦ ℓ k p.1 p.2))
    {ℓN : H_x → ℝ} (hℓN : ContDiff ℝ 1 ℓN)
    {pos : H_x → H_d} (hpos : ContDiff ℝ 1 pos)
    (β : Fin N → ℝ) {g : ∀ k : Fin N, H_x × H_u → Fin (n_c k) → ℝ}
    (hg : ∀ (k : Fin N) (i : Fin (n_c k)), ContDiff ℝ 1 (fun p ↦ g k p i))
    (βN : ℝ) {gN : H_x → Fin n_cN → ℝ}
    (hgN : ∀ i : Fin n_cN, ContDiff ℝ 1 (fun z ↦ gN z i))
    (η : ∀ k : Fin N, Fin (q k) → ℝ)
    {h : ∀ (k : Fin N) (j : Fin (q k)), Fin (m k j) → H_d → ℝ}
    (hh : ∀ (k : Fin N) (j : Fin (q k)) (i : Fin (m k j)), ContDiff ℝ 1 (h k j i))
    (x₀ : H_x) :
    ContDiff ℝ 1 (singleShootingCost f
      (fun k ↦ relaxedStageCost (ℓ k) pos (β k) (g k) (η k) (h k))
      (relaxedTermCost ℓN βN gN) x₀) := by
  have hfun :
      singleShootingCost f (fun k ↦ relaxedStageCost (ℓ k) pos (β k) (g k) (η k) (h k))
        (relaxedTermCost ℓN βN gN) x₀ =
      fun u ↦ relaxedTermCost ℓN βN gN (shootingRollout f x₀ u (Fin.last N)) +
        ∑ k : Fin N, relaxedStageCost (ℓ k) pos (β k) (g k) (η k) (h k)
          (shootingRollout f x₀ u k.castSucc) (u.ofLp k) :=
    funext fun u ↦ singleShootingCost_def f _ _ x₀ u
  rw [hfun]
  have htermC1 : ContDiff ℝ 1 (relaxedTermCost ℓN βN gN) := by
    have hfun_t : relaxedTermCost ℓN βN gN = fun z ↦ ℓN z + ineqPenalty βN gN z :=
      funext fun z ↦ relaxedTermCost_def ℓN βN gN z
    rw [hfun_t]
    exact hℓN.add (contDiff_one_ineqPenalty βN hgN)
  have hstageC1 : ∀ k : Fin N,
      ContDiff ℝ 1 (fun p : H_x × H_u ↦
        relaxedStageCost (ℓ k) pos (β k) (g k) (η k) (h k) p.1 p.2) := fun k ↦ by
    have hfun_s : (fun p : H_x × H_u ↦
        relaxedStageCost (ℓ k) pos (β k) (g k) (η k) (h k) p.1 p.2) =
        fun p ↦ (ℓ k p.1 p.2 + ineqPenalty (β k) (g k) p) +
          softObstaclePenalty (η k) (h k) (pos p.1) :=
      funext fun p ↦ relaxedStageCost_def (ℓ k) pos (β k) (g k) (η k) (h k) p.1 p.2
    rw [hfun_s]
    exact ((hℓ k).add (contDiff_one_ineqPenalty (β k) (hg k))).add
      ((contDiff_one_softObstaclePenalty (η k) (hh k)).comp (hpos.comp contDiff_fst))
  refine (htermC1.comp (contDiff_one_shootingRollout hf x₀ (Fin.last N))).add
    (ContDiff.sum fun k _ ↦ (hstageC1 k).comp
      ((contDiff_one_shootingRollout hf x₀ k.castSucc).prodMk
        (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin N ↦ H_u) k).contDiff))

end RelaxedSingleShootingContDiff

/-! ### Trailer Obstacle-Avoidance NMPC Instantiations and Capstone Witness -/

section TrailerNMPCModels

/-- Continuous linear position extractor mapping trailer state `(p_x, p_y, θ)` in
`EuclideanSpace ℝ (Fin 3)` to planar coordinates `(p_x, p_y)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def trailerPosCLM :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 ![x.ofLp 0, x.ofLp 1]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp }

/-- Coordinate evaluation of `Papers.arxiv_1904_10546.trailerPosCLM`. -/
@[simp, grind =]
theorem trailerPosCLM_apply (x : EuclideanSpace ℝ (Fin 3)) :
    trailerPosCLM x = WithLp.toLp 2 ![x.ofLp 0, x.ofLp 1] := rfl

/-- Adjoint evaluation of `Papers.arxiv_1904_10546.trailerPosCLM`. -/
@[simp, grind =]
theorem trailerPosCLM_adjoint_apply (z : EuclideanSpace ℝ (Fin 2)) :
    ContinuousLinearMap.adjoint trailerPosCLM z = WithLp.toLp 2 ![z.ofLp 0, z.ofLp 1, 0] := by
  refine ext_inner_right ℝ fun x ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left]
  simp [PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_two]

/-- State Jacobian `D_x step(x, u)` extracted from the joint Fréchet derivative of `step`. -/
noncomputable def stepJacX {H_x H_u : Type*} [NormedAddCommGroup H_x] [NormedSpace ℝ H_x]
    [NormedAddCommGroup H_u] [NormedSpace ℝ H_u]
    (step : H_x → H_u → H_x) (x : H_x) (u : H_u) : H_x →L[ℝ] H_x :=
  (fderiv ℝ (fun p : H_x × H_u ↦ step p.1 p.2) (x, u)).comp (ContinuousLinearMap.inl ℝ H_x H_u)

/-- Definitional unfolding of `Papers.arxiv_1904_10546.stepJacX`. -/
theorem stepJacX_def {H_x H_u : Type*} [NormedAddCommGroup H_x] [NormedSpace ℝ H_x]
    [NormedAddCommGroup H_u] [NormedSpace ℝ H_u]
    (step : H_x → H_u → H_x) (x : H_x) (u : H_u) :
    stepJacX step x u =
      (fderiv ℝ (fun p : H_x × H_u ↦ step p.1 p.2) (x, u)).comp
        (ContinuousLinearMap.inl ℝ H_x H_u) :=
  rfl

/-- Control Jacobian `D_u step(x, u)` extracted from the joint Fréchet derivative of `step`. -/
noncomputable def stepJacU {H_x H_u : Type*} [NormedAddCommGroup H_x] [NormedSpace ℝ H_x]
    [NormedAddCommGroup H_u] [NormedSpace ℝ H_u]
    (step : H_x → H_u → H_x) (x : H_x) (u : H_u) : H_u →L[ℝ] H_x :=
  (fderiv ℝ (fun p : H_x × H_u ↦ step p.1 p.2) (x, u)).comp (ContinuousLinearMap.inr ℝ H_x H_u)

/-- Definitional unfolding of `Papers.arxiv_1904_10546.stepJacU`. -/
theorem stepJacU_def {H_x H_u : Type*} [NormedAddCommGroup H_x] [NormedSpace ℝ H_x]
    [NormedAddCommGroup H_u] [NormedSpace ℝ H_u]
    (step : H_x → H_u → H_x) (x : H_x) (u : H_u) :
    stepJacU step x u =
      (fderiv ℝ (fun p : H_x × H_u ↦ step p.1 p.2) (x, u)).comp
        (ContinuousLinearMap.inr ℝ H_x H_u) :=
  rfl

/-- When `(x, u) ↦ step x u` has joint Fréchet derivative `dfx.coprod dfu` at `(x, u)`,
`Papers.arxiv_1904_10546.stepJacX step x u` evaluates to `dfx`. -/
theorem stepJacX_eq_of_hasFDerivAt {H_x H_u : Type*} [NormedAddCommGroup H_x] [NormedSpace ℝ H_x]
    [NormedAddCommGroup H_u] [NormedSpace ℝ H_u]
    {step : H_x → H_u → H_x} {dfx : H_x →L[ℝ] H_x} {dfu : H_u →L[ℝ] H_x} {x : H_x} {u : H_u}
    (h : HasFDerivAt (fun p : H_x × H_u ↦ step p.1 p.2) (dfx.coprod dfu) (x, u)) :
    stepJacX step x u = dfx := by
  rw [stepJacX_def, h.fderiv]
  ext v
  simp

/-- When `(x, u) ↦ step x u` has joint Fréchet derivative `dfx.coprod dfu` at `(x, u)`,
`Papers.arxiv_1904_10546.stepJacU step x u` evaluates to `dfu`. -/
theorem stepJacU_eq_of_hasFDerivAt {H_x H_u : Type*} [NormedAddCommGroup H_x] [NormedSpace ℝ H_x]
    [NormedAddCommGroup H_u] [NormedSpace ℝ H_u]
    {step : H_x → H_u → H_x} {dfx : H_x →L[ℝ] H_x} {dfu : H_u →L[ℝ] H_x} {x : H_x} {u : H_u}
    (h : HasFDerivAt (fun p : H_x × H_u ↦ step p.1 p.2) (dfx.coprod dfu) (x, u)) :
    stepJacU step x u = dfu := by
  rw [stepJacU_def, h.fderiv]
  ext v
  simp

/-- Joint Fréchet derivative of a `C¹` step map `(x, u) ↦ step x u` expressed via
`Papers.arxiv_1904_10546.stepJacX` and `Papers.arxiv_1904_10546.stepJacU`. -/
theorem hasFDerivAt_step_coprod {H_x H_u : Type*} [NormedAddCommGroup H_x]
    [NormedSpace ℝ H_x] [NormedAddCommGroup H_u] [NormedSpace ℝ H_u]
    {step : H_x → H_u → H_x}
    (hstep : ContDiff ℝ 1 (fun p : H_x × H_u ↦ step p.1 p.2)) (x : H_x) (u : H_u) :
    HasFDerivAt (fun p : H_x × H_u ↦ step p.1 p.2)
      ((stepJacX step x u).coprod (stepJacU step x u)) (x, u) := by
  have hfd := (hstep.differentiable one_ne_zero (x, u)).hasFDerivAt
  refine hfd.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  rintro ⟨δx, δu⟩
  simp only [stepJacX_def, stepJacU_def, ContinuousLinearMap.coprod_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply,
    ← map_add, Prod.mk_add_mk, add_zero, zero_add]

/-- Experimental stacked input box `U₀ × ⋯ × U_{49}` with `U_k = expInputBox = [-0.8, 0.8]^2` in
`WithLp 2 (Fin 50 → EuclideanSpace ℝ (Fin 2))`. -/
def expStackedControlSet :
    Set (WithLp 2 (Fin expHorizon → EuclideanSpace ℝ (Fin 2))) :=
  stackedControlSet (fun _ : Fin expHorizon ↦ expInputBox)

/-- Definitional unfolding of `Papers.arxiv_1904_10546.expStackedControlSet`. -/
theorem expStackedControlSet_def :
    expStackedControlSet = stackedControlSet (fun _ : Fin expHorizon ↦ expInputBox) := rfl

/-- Exact identification of `Papers.arxiv_1904_10546.expInputBox` with
`Papers.arxiv_1904_10546.controlBox`. -/
theorem expInputBox_eq_controlBox :
    expInputBox =
      controlBox (WithLp.toLp 2 ![-(4 / 5 : ℝ), -(4 / 5)]) (WithLp.toLp 2 ![4 / 5, 4 / 5]) := by
  ext u
  rw [mem_expInputBox_iff, mem_controlBox_iff]
  refine forall_congr' fun i ↦ ?_
  fin_cases i <;> simp

/-- Nonemptiness of `Papers.arxiv_1904_10546.expStackedControlSet`. -/
theorem expStackedControlSet_nonempty : expStackedControlSet.Nonempty :=
  nonempty_stackedControlSet fun _ ↦ expInputBox_nonempty

/-- Closedness of `Papers.arxiv_1904_10546.expStackedControlSet`. -/
theorem isClosed_expStackedControlSet : IsClosed expStackedControlSet :=
  isClosed_stackedControlSet fun _ ↦ isClosed_expInputBox

/-- Convexity of `Papers.arxiv_1904_10546.expStackedControlSet`. -/
theorem convex_expStackedControlSet : Convex ℝ expStackedControlSet :=
  convex_stackedControlSet fun _ ↦ convex_expInputBox

/-- Compactness of `Papers.arxiv_1904_10546.expStackedControlSet`. -/
theorem isCompact_expStackedControlSet : IsCompact expStackedControlSet :=
  isCompact_stackedControlSet fun _ ↦ isCompact_expInputBox

/-- Coordinatewise clamping projection onto `Papers.arxiv_1904_10546.expStackedControlSet`. -/
@[simp, grind =]
theorem hilbertProjection_expStackedControlSet_apply
    (v : WithLp 2 (Fin expHorizon → EuclideanSpace ℝ (Fin 2))) (k : Fin expHorizon) (i : Fin 2) :
    ((GameTheory.hilbertProjection expStackedControlSet expStackedControlSet_nonempty
        isClosed_expStackedControlSet.isComplete convex_expStackedControlSet v).ofLp k).ofLp i =
      (Set.projIcc (-(4 / 5 : ℝ)) (4 / 5) (by norm_num) ((v.ofLp k).ofLp i) : ℝ) := by
  let uMin : Fin expHorizon → EuclideanSpace ℝ (Fin 2) :=
    fun _ ↦ WithLp.toLp 2 ![-(4 / 5 : ℝ), -(4 / 5)]
  let uMax : Fin expHorizon → EuclideanSpace ℝ (Fin 2) :=
    fun _ ↦ WithLp.toLp 2 ![4 / 5, 4 / 5]
  have hle : ∀ (j : Fin expHorizon) (m : Fin 2), (uMin j).ofLp m ≤ (uMax j).ofLp m := fun _ m ↦ by
    fin_cases m <;> norm_num [uMin, uMax]
  have hbox := hilbertProjection_stackedControlBox_apply (N := expHorizon)
    (uMin := uMin) (uMax := uMax) hle v k i
  have hproj_eq :
      GameTheory.hilbertProjection expStackedControlSet expStackedControlSet_nonempty
        isClosed_expStackedControlSet.isComplete convex_expStackedControlSet v =
      GameTheory.hilbertProjection
        (stackedControlSet fun j ↦ controlBox (uMin j) (uMax j))
        (nonempty_stackedControlSet fun j ↦ nonempty_controlBox_iff.2 (hle j))
        (isClosed_stackedControlSet fun j ↦ isClosed_controlBox (uMin j) (uMax j)).isComplete
        (convex_stackedControlSet fun j ↦ convex_controlBox (uMin j) (uMax j)) v := by
    rw [GameTheory.eq_hilbertProjection_iff]
    refine ⟨?_, ?_⟩
    · have hmem := GameTheory.hilbertProjection_mem expStackedControlSet
        expStackedControlSet_nonempty isClosed_expStackedControlSet.isComplete
        convex_expStackedControlSet v
      intro j
      dsimp only [uMin, uMax]
      rw [← expInputBox_eq_controlBox]
      exact hmem j
    · intro y hy
      have hy' : y ∈ expStackedControlSet := fun j ↦ by
        have hyj := hy j
        dsimp only [uMin, uMax] at hyj
        rwa [expInputBox_eq_controlBox]
      exact GameTheory.inner_hilbertProjection_le_zero expStackedControlSet_nonempty
        isClosed_expStackedControlSet.isComplete convex_expStackedControlSet v hy'
  rw [hproj_eq, hbox]
  fin_cases i <;> rfl

/-- General smooth soft-constrained trailer single-shooting NMPC objective with discrete
step map `step`, horizon `N`, reference state `xRef`, state/input weights `Q`/`R`, and obstacle
penalties `(η, h)`. -/
noncomputable def trailerNMPCCost (N : ℕ)
    (step : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (xRef : EuclideanSpace ℝ (Fin 3))
    (Q : Matrix (Fin 3) (Fin 3) ℝ) (R : Matrix (Fin 2) (Fin 2) ℝ)
    {q : ℕ} {m : Fin q → ℕ} (η : Fin q → ℝ)
    (h : ∀ j : Fin q, Fin (m j) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 3)) (u : WithLp 2 (Fin N → EuclideanSpace ℝ (Fin 2))) : ℝ :=
  singleShootingCost (fun _ ↦ step)
    (fun _ x v ↦ relaxedStageCost
      (fun a b ↦ quadraticStageCost xRef 0 Q R (WithLp.toLp 2 (a, b)))
      trailerPosCLM 0 (fun _ ↦ Fin.elim0) η h x v)
    (relaxedTermCost (quadraticTermCost xRef Q) 0 (fun _ ↦ Fin.elim0)) x₀ u

/-- Definitional unfolding of `Papers.arxiv_1904_10546.trailerNMPCCost`. -/
theorem trailerNMPCCost_def (N : ℕ)
    (step : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (xRef : EuclideanSpace ℝ (Fin 3))
    (Q : Matrix (Fin 3) (Fin 3) ℝ) (R : Matrix (Fin 2) (Fin 2) ℝ)
    {q : ℕ} {m : Fin q → ℕ} (η : Fin q → ℝ)
    (h : ∀ j : Fin q, Fin (m j) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 3)) (u : WithLp 2 (Fin N → EuclideanSpace ℝ (Fin 2))) :
    trailerNMPCCost N step xRef Q R η h x₀ u =
      singleShootingCost (fun _ ↦ step)
        (fun _ x v ↦ relaxedStageCost
          (fun a b ↦ quadraticStageCost xRef 0 Q R (WithLp.toLp 2 (a, b)))
          trailerPosCLM 0 (fun _ ↦ Fin.elim0) η h x v)
        (relaxedTermCost (quadraticTermCost xRef Q) 0 (fun _ ↦ Fin.elim0)) x₀ u := rfl

/-- Experimental trailer obstacle-avoidance NMPC objective: explicit Euler discretization at
`10 Hz` (`dt = 1 / 10`), `expTrailerLength = 0.5`, horizon `expHorizon = 50`,
`expRefState = (3.77, 1.40, 0)`, `expQ = 0.1 I_3`, and `expR = 0.01 I_2`. -/
noncomputable def expTrailerNMPCCost {q : ℕ} {m : Fin q → ℕ} (η : Fin q → ℝ)
    (h : ∀ j : Fin q, Fin (m j) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 3))
    (u : WithLp 2 (Fin expHorizon → EuclideanSpace ℝ (Fin 2))) : ℝ :=
  trailerNMPCCost expHorizon (trailerEulerStep expTrailerLength (1 / 10))
    expRefState expQ expR η h x₀ u

/-- Definitional unfolding of `Papers.arxiv_1904_10546.expTrailerNMPCCost`. -/
theorem expTrailerNMPCCost_def {q : ℕ} {m : Fin q → ℕ} (η : Fin q → ℝ)
    (h : ∀ j : Fin q, Fin (m j) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 3))
    (u : WithLp 2 (Fin expHorizon → EuclideanSpace ℝ (Fin 2))) :
    expTrailerNMPCCost η h x₀ u =
      trailerNMPCCost expHorizon (trailerEulerStep expTrailerLength (1 / 10))
        expRefState expQ expR η h x₀ u := rfl

/-- Simulation fourth-order Runge–Kutta trailer obstacle-avoidance NMPC objective using
`trailerRK4Step expTrailerLength dt`. -/
noncomputable def simTrailerRK4NMPCCost (N : ℕ) (dt : ℝ) (xRef : EuclideanSpace ℝ (Fin 3))
    (Q : Matrix (Fin 3) (Fin 3) ℝ) (R : Matrix (Fin 2) (Fin 2) ℝ)
    {q : ℕ} {m : Fin q → ℕ} (η : Fin q → ℝ)
    (h : ∀ j : Fin q, Fin (m j) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 3))
    (u : WithLp 2 (Fin N → EuclideanSpace ℝ (Fin 2))) : ℝ :=
  trailerNMPCCost N (trailerRK4Step expTrailerLength dt) xRef Q R η h x₀ u

/-- Definitional unfolding of `Papers.arxiv_1904_10546.simTrailerRK4NMPCCost`. -/
theorem simTrailerRK4NMPCCost_def (N : ℕ) (dt : ℝ) (xRef : EuclideanSpace ℝ (Fin 3))
    (Q : Matrix (Fin 3) (Fin 3) ℝ) (R : Matrix (Fin 2) (Fin 2) ℝ)
    {q : ℕ} {m : Fin q → ℕ} (η : Fin q → ℝ)
    (h : ∀ j : Fin q, Fin (m j) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 3))
    (u : WithLp 2 (Fin N → EuclideanSpace ℝ (Fin 2))) :
    simTrailerRK4NMPCCost N dt xRef Q R η h x₀ u =
      trailerNMPCCost N (trailerRK4Step expTrailerLength dt) xRef Q R η h x₀ u := rfl

private lemma quadraticTermCost_nonneg {d : ℕ} (xRef : EuclideanSpace ℝ (Fin d))
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.PosDef) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ quadraticTermCost xRef Q x := by
  rw [quadraticTermCost_def]
  by_cases h0 : x.ofLp - xRef.ofLp = 0
  · simp [h0]
  · exact (hQ.dotProduct_mulVec_pos h0).le

/-- Nonnegativity of `Papers.arxiv_1904_10546.trailerNMPCCost` when `Q` and `R` are positive
definite and
all obstacle penalty weights `η j` are nonnegative. -/
theorem trailerNMPCCost_nonneg (N : ℕ)
    (step : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (xRef : EuclideanSpace ℝ (Fin 3))
    {Q : Matrix (Fin 3) (Fin 3) ℝ} {R : Matrix (Fin 2) (Fin 2) ℝ}
    (hQ : Q.PosDef) (hR : R.PosDef) {q : ℕ} {m : Fin q → ℕ} {η : Fin q → ℝ}
    (hη : ∀ j : Fin q, 0 ≤ η j)
    (h : ∀ j : Fin q, Fin (m j) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 3)) (u : WithLp 2 (Fin N → EuclideanSpace ℝ (Fin 2))) :
    0 ≤ trailerNMPCCost N step xRef Q R η h x₀ u := by
  rw [trailerNMPCCost_def, singleShootingCost_def]
  refine add_nonneg ?_ (Finset.sum_nonneg fun k _ ↦ ?_)
  · rw [relaxedTermCost_def]
    exact add_nonneg (quadraticTermCost_nonneg xRef hQ _) (ineqPenalty_nonneg le_rfl _ _)
  · rw [relaxedStageCost_def, quadraticStageCost_def]
    refine add_nonneg (add_nonneg ?_ (ineqPenalty_nonneg le_rfl _ _))
      (softObstaclePenalty_nonneg hη h _)
    exact add_nonneg (quadraticTermCost_nonneg xRef hQ _) (quadraticTermCost_nonneg 0 hR _)

/-- Global `C¹` regularity of `Papers.arxiv_1904_10546.trailerNMPCCost` whenever `step` and all
obstacle
constraints `h j i` are `C¹`. -/
theorem contDiff_one_trailerNMPCCost (N : ℕ)
    {step : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    (hstep : ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 2) ↦
      step p.1 p.2))
    (xRef : EuclideanSpace ℝ (Fin 3))
    {Q : Matrix (Fin 3) (Fin 3) ℝ} {R : Matrix (Fin 2) (Fin 2) ℝ}
    (hQ : Q.IsSymm) (hR : R.IsSymm)
    {q : ℕ} {m : Fin q → ℕ} (η : Fin q → ℝ)
    {h : ∀ j : Fin q, Fin (m j) → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hh : ∀ (j : Fin q) (i : Fin (m j)), ContDiff ℝ 1 (h j i))
    (x₀ : EuclideanSpace ℝ (Fin 3)) :
    ContDiff ℝ 1 (trailerNMPCCost N step xRef Q R η h x₀) := by
  have hfun : trailerNMPCCost N step xRef Q R η h x₀ =
      singleShootingCost (fun _ ↦ step)
        (fun _ x v ↦ relaxedStageCost
          (fun a b ↦ quadraticStageCost xRef 0 Q R (WithLp.toLp 2 (a, b)))
          trailerPosCLM 0 (fun _ ↦ Fin.elim0) η h x v)
        (relaxedTermCost (quadraticTermCost xRef Q) 0 (fun _ ↦ Fin.elim0)) x₀ :=
    funext fun u ↦ trailerNMPCCost_def N step xRef Q R η h x₀ u
  rw [hfun]
  have hℓN_C1 : ContDiff ℝ 1 (quadraticTermCost xRef Q) :=
    contDiff_one_of_hasLipschitzGrad (hasLipschitzGrad_quadraticTermCost xRef hQ)
  have hℓ_C1 : ContDiff ℝ 1
      (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 2) ↦
        quadraticStageCost xRef 0 Q R (WithLp.toLp 2 (p.1, p.2))) := by
    have hqR_C1 : ContDiff ℝ 1 (quadraticTermCost 0 R) :=
      contDiff_one_of_hasLipschitzGrad (hasLipschitzGrad_quadraticTermCost 0 hR)
    have hsum : (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 2) ↦
        quadraticStageCost xRef 0 Q R (WithLp.toLp 2 (p.1, p.2))) =
        fun p ↦ quadraticTermCost xRef Q p.1 + quadraticTermCost 0 R p.2 :=
      funext fun p ↦ quadraticStageCost_def xRef 0 Q R (WithLp.toLp 2 (p.1, p.2))
    rw [hsum]
    exact (hℓN_C1.comp contDiff_fst).add (hqR_C1.comp contDiff_snd)
  exact contDiff_one_relaxedSingleShootingCost (fun _ ↦ hstep) (fun _ ↦ hℓ_C1) hℓN_C1
    trailerPosCLM.contDiff (fun _ ↦ 0) (fun _ i ↦ Fin.elim0 i) 0 (fun i ↦ Fin.elim0 i)
    (fun _ ↦ η) (fun _ ↦ hh) x₀

/-- Global `C^{1,1}` smoothness of `Papers.arxiv_1904_10546.softObstaclePenalty` specialized to
the nonconvex
parabolic crescent obstacle `Papers.arxiv_1904_10546.parabolicObstacleConstraints`. -/
theorem exists_hasLipschitzGrad_softObstaclePenalty_parabolic (η₀ : ℝ) :
    ∃ Lh : ℝ, TauCeti.HasLipschitzGrad Lh
      (softObstaclePenalty ![η₀] (fun _ ↦ parabolicObstacleConstraints))
      (softObstaclePenaltyGrad ![η₀] (fun _ ↦ parabolicObstacleConstraints)
        (fun _ ↦ parabolicObstacleGrads)) :=
  exists_hasLipschitzGrad_softObstaclePenalty_of_isBounded ![η₀]
    (fun _ i ↦ hasLipschitzGrad_parabolicObstacleConstraints i)
    (fun _ ↦ by simpa [obstacleSet_def, parabolicObstacleSet_def] using
      isBounded_parabolicObstacleSet)

/-- Global `C^{1,1}` smoothness of `Papers.arxiv_1904_10546.softObstaclePenalty` specialized to
the nonconvex
trigonometric wave obstacle `Papers.arxiv_1904_10546.trigObstacleConstraints`. -/
theorem exists_hasLipschitzGrad_softObstaclePenalty_trig (η₀ : ℝ) :
    ∃ Lh : ℝ, TauCeti.HasLipschitzGrad Lh
      (softObstaclePenalty ![η₀] (fun _ ↦ trigObstacleConstraints))
      (softObstaclePenaltyGrad ![η₀] (fun _ ↦ trigObstacleConstraints)
        (fun _ ↦ trigObstacleGrads)) :=
  exists_hasLipschitzGrad_softObstaclePenalty_of_isBounded ![η₀]
    (fun _ i ↦ hasLipschitzGrad_trigObstacleConstraints i)
    (fun _ ↦ by simpa [obstacleSet_def, trigObstacleSet_def] using isBounded_trigObstacleSet)

private lemma contDiff_one_expTrailerNMPCCost_of {q : ℕ} {m : Fin q → ℕ} (η : Fin q → ℝ)
    {h : ∀ j : Fin q, Fin (m j) → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hh : ∀ (j : Fin q) (i : Fin (m j)), ContDiff ℝ 1 (h j i))
    (x₀ : EuclideanSpace ℝ (Fin 3)) :
    ContDiff ℝ 1 (expTrailerNMPCCost η h x₀) := by
  have heq : expTrailerNMPCCost η h x₀ =
      trailerNMPCCost expHorizon (trailerEulerStep expTrailerLength (1 / 10))
        expRefState expQ expR η h x₀ :=
    funext fun u ↦ expTrailerNMPCCost_def η h x₀ u
  rw [heq]
  exact contDiff_one_trailerNMPCCost expHorizon
    ((contDiff_trailerEulerStep expTrailerLength (1 / 10)).of_le le_top)
    expRefState expQ_posDef.isHermitian expR_posDef.isHermitian η hh x₀

private lemma contDiff_one_simTrailerRK4NMPCCost_of (N : ℕ) (dt : ℝ)
    (xRef : EuclideanSpace ℝ (Fin 3)) {Q : Matrix (Fin 3) (Fin 3) ℝ}
    {R : Matrix (Fin 2) (Fin 2) ℝ} (hQ : Q.IsSymm) (hR : R.IsSymm)
    {q : ℕ} {m : Fin q → ℕ} (η : Fin q → ℝ)
    {h : ∀ j : Fin q, Fin (m j) → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hh : ∀ (j : Fin q) (i : Fin (m j)), ContDiff ℝ 1 (h j i))
    (x₀ : EuclideanSpace ℝ (Fin 3)) :
    ContDiff ℝ 1 (simTrailerRK4NMPCCost N dt xRef Q R η h x₀) := by
  have heq : simTrailerRK4NMPCCost N dt xRef Q R η h x₀ =
      trailerNMPCCost N (trailerRK4Step expTrailerLength dt) xRef Q R η h x₀ :=
    funext fun u ↦ simTrailerRK4NMPCCost_def N dt xRef Q R η h x₀ u
  rw [heq]
  exact contDiff_one_trailerNMPCCost N
    ((contDiff_trailerRK4Step expTrailerLength dt).of_le le_top) xRef hQ hR η hh x₀

/-- Global `C¹` regularity of the `N = 50`, `10 Hz` Euler experimental trailer NMPC objective
`Papers.arxiv_1904_10546.expTrailerNMPCCost` with the nonconvex parabolic obstacle. -/
theorem contDiff_one_expTrailerNMPCCost_parabolic (η₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin 3)) :
    ContDiff ℝ 1
      (expTrailerNMPCCost ![η₀] (fun _ ↦ parabolicObstacleConstraints) x₀) :=
  contDiff_one_expTrailerNMPCCost_of ![η₀]
    (fun _ i ↦ contDiff_one_of_hasLipschitzGrad (hasLipschitzGrad_parabolicObstacleConstraints i))
    x₀

/-- Global `C¹` regularity of the `N = 50`, `10 Hz` Euler experimental trailer NMPC objective
`Papers.arxiv_1904_10546.expTrailerNMPCCost` with the nonconvex trigonometric obstacle. -/
theorem contDiff_one_expTrailerNMPCCost_trig (η₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin 3)) :
    ContDiff ℝ 1
      (expTrailerNMPCCost ![η₀] (fun _ ↦ trigObstacleConstraints) x₀) :=
  contDiff_one_expTrailerNMPCCost_of ![η₀]
    (fun _ i ↦ contDiff_one_of_hasLipschitzGrad (hasLipschitzGrad_trigObstacleConstraints i)) x₀

/-- Global `C¹` regularity of the RK4 simulation trailer NMPC objective
`Papers.arxiv_1904_10546.simTrailerRK4NMPCCost` with the nonconvex parabolic obstacle. -/
theorem contDiff_one_simTrailerRK4NMPCCost_parabolic (N : ℕ) (dt : ℝ)
    (xRef : EuclideanSpace ℝ (Fin 3)) {Q : Matrix (Fin 3) (Fin 3) ℝ}
    {R : Matrix (Fin 2) (Fin 2) ℝ} (hQ : Q.IsSymm) (hR : R.IsSymm)
    (η₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin 3)) :
    ContDiff ℝ 1
      (simTrailerRK4NMPCCost N dt xRef Q R ![η₀] (fun _ ↦ parabolicObstacleConstraints) x₀) :=
  contDiff_one_simTrailerRK4NMPCCost_of N dt xRef hQ hR ![η₀]
    (fun _ i ↦ contDiff_one_of_hasLipschitzGrad (hasLipschitzGrad_parabolicObstacleConstraints i))
    x₀

/-- Global `C¹` regularity of the RK4 simulation trailer NMPC objective
`Papers.arxiv_1904_10546.simTrailerRK4NMPCCost` with the nonconvex trigonometric obstacle. -/
theorem contDiff_one_simTrailerRK4NMPCCost_trig (N : ℕ) (dt : ℝ)
    (xRef : EuclideanSpace ℝ (Fin 3)) {Q : Matrix (Fin 3) (Fin 3) ℝ}
    {R : Matrix (Fin 2) (Fin 2) ℝ} (hQ : Q.IsSymm) (hR : R.IsSymm)
    (η₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin 3)) :
    ContDiff ℝ 1
      (simTrailerRK4NMPCCost N dt xRef Q R ![η₀] (fun _ ↦ trigObstacleConstraints) x₀) :=
  contDiff_one_simTrailerRK4NMPCCost_of N dt xRef hQ hR ![η₀]
    (fun _ i ↦ contDiff_one_of_hasLipschitzGrad (hasLipschitzGrad_trigObstacleConstraints i)) x₀

private lemma hasFDerivAt_quadraticStageCost {d₁ d₂ : ℕ} (xRef : EuclideanSpace ℝ (Fin d₁))
    {Q : Matrix (Fin d₁) (Fin d₁) ℝ} {R : Matrix (Fin d₂) (Fin d₂) ℝ}
    (hQ : Q.IsSymm) (hR : R.IsSymm) (x : EuclideanSpace ℝ (Fin d₁))
    (u : EuclideanSpace ℝ (Fin d₂)) :
    HasFDerivAt
      (fun p : EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂) ↦
        quadraticStageCost xRef 0 Q R (WithLp.toLp 2 (p.1, p.2)))
      ((innerSL ℝ ((2 : ℝ) • Matrix.toEuclideanLin Q (x - xRef))).coprod
        (innerSL ℝ ((2 : ℝ) • Matrix.toEuclideanLin R u))) (x, u) := by
  have hfd1 := ((hasLipschitzGrad_quadraticTermCost xRef hQ).hasFDerivAt x).comp (x, u)
    (ContinuousLinearMap.fst ℝ _ _).hasFDerivAt
  have hfd2 := ((hasLipschitzGrad_quadraticTermCost 0 hR).hasFDerivAt u).comp (x, u)
    (ContinuousLinearMap.snd ℝ _ _).hasFDerivAt
  have hsum : (fun p : EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂) ↦
      quadraticStageCost xRef 0 Q R (WithLp.toLp 2 (p.1, p.2))) =
      fun p ↦ quadraticTermCost xRef Q p.1 + quadraticTermCost 0 R p.2 :=
    funext fun p ↦ quadraticStageCost_def xRef 0 Q R (WithLp.toLp 2 (p.1, p.2))
  rw [hsum]
  refine (hfd1.add hfd2).congr_fderiv ?_
  apply ContinuousLinearMap.ext; rintro ⟨δx, δu⟩
  simp [ContinuousLinearMap.coprod_apply]

/-- Exact reverse-mode AD gradient of `Papers.arxiv_1904_10546.trailerNMPCCost` via
`adjointControlGrad`. -/
theorem hasGradientAt_trailerNMPCCost (N : ℕ)
    {step : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    (hstep : ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 2) ↦
      step p.1 p.2))
    (xRef : EuclideanSpace ℝ (Fin 3))
    {Q : Matrix (Fin 3) (Fin 3) ℝ} {R : Matrix (Fin 2) (Fin 2) ℝ}
    (hQ : Q.IsSymm) (hR : R.IsSymm)
    {q : ℕ} {m : Fin q → ℕ} (η : Fin q → ℝ)
    {h : ∀ j : Fin q, Fin (m j) → EuclideanSpace ℝ (Fin 2) → ℝ}
    {gh : ∀ j : Fin q, Fin (m j) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hh : ∀ (j : Fin q) (i : Fin (m j)) (z : EuclideanSpace ℝ (Fin 2)),
      HasFDerivAt (h j i) (innerSL ℝ (gh j i z)) z)
    (x₀ : EuclideanSpace ℝ (Fin 3)) (u : WithLp 2 (Fin N → EuclideanSpace ℝ (Fin 2))) :
    HasGradientAt (trailerNMPCCost N step xRef Q R η h x₀)
      (adjointControlGrad (fun _ ↦ step) (fun _ ↦ stepJacX step) (fun _ ↦ stepJacU step)
        (fun _ ↦ relaxedStageGradX
          (fun x _ ↦ (2 : ℝ) • Matrix.toEuclideanLin Q (x - xRef))
          trailerPosCLM (fun _ ↦ trailerPosCLM) 0 (fun _ ↦ Fin.elim0) (fun i ↦ Fin.elim0 i)
          η h gh)
        (fun _ ↦ relaxedStageGradU
          (fun _ v ↦ (2 : ℝ) • Matrix.toEuclideanLin R v)
          0 (fun _ ↦ Fin.elim0) (fun i ↦ Fin.elim0 i))
        (relaxedTermGrad (fun x ↦ (2 : ℝ) • Matrix.toEuclideanLin Q (x - xRef))
          0 (fun _ ↦ Fin.elim0) Fin.elim0)
        x₀ u) u := by
  have hfun : trailerNMPCCost N step xRef Q R η h x₀ =
      singleShootingCost (fun _ ↦ step)
        (fun _ x v ↦ relaxedStageCost
          (fun a b ↦ quadraticStageCost xRef 0 Q R (WithLp.toLp 2 (a, b)))
          trailerPosCLM 0 (fun _ ↦ Fin.elim0) η h x v)
        (relaxedTermCost (quadraticTermCost xRef Q) 0 (fun _ ↦ Fin.elim0)) x₀ :=
    funext fun w ↦ trailerNMPCCost_def N step xRef Q R η h x₀ w
  rw [hfun]
  exact hasGradientAt_relaxedSingleShootingCost
    (fun k ↦ hasFDerivAt_step_coprod hstep _ _)
    (fun _ ↦ trailerPosCLM.hasFDerivAt)
    (fun k ↦ hasFDerivAt_quadraticStageCost xRef hQ hR _ _)
    (fun _ i ↦ Fin.elim0 i) (fun _ j i ↦ hh j i _)
    ((hasLipschitzGrad_quadraticTermCost xRef hQ).hasFDerivAt _) (fun i ↦ Fin.elim0 i)

/-- Existence of a global minimizer `uStar ∈ expStackedControlSet` for the `N = 50`, `10 Hz`
Euler experimental trailer obstacle-avoidance NMPC problem and equivalence with the
dynamic-constrained trajectory optimum. -/
theorem exists_isMinOn_expTrailerNMPCCost {q : ℕ} {m : Fin q → ℕ} {η : Fin q → ℝ}
    (hη : ∀ j : Fin q, 0 ≤ η j)
    {h : ∀ j : Fin q, Fin (m j) → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hh : ∀ (j : Fin q) (i : Fin (m j)), ContDiff ℝ 1 (h j i))
    (x₀ : EuclideanSpace ℝ (Fin 3)) :
    ∃ uStar ∈ expStackedControlSet,
      0 ≤ expTrailerNMPCCost η h x₀ uStar ∧
      IsMinOn (expTrailerNMPCCost η h x₀) expStackedControlSet uStar ∧
      IsFeasibleTrajectory (fun _ ↦ trailerEulerStep expTrailerLength (1 / 10))
        (fun _ ↦ expInputBox) x₀
        (shootingRollout (fun _ ↦ trailerEulerStep expTrailerLength (1 / 10)) x₀ uStar) uStar ∧
      IsMinOn
        (fun p : (Fin (expHorizon + 1) → EuclideanSpace ℝ (Fin 3)) ×
            WithLp 2 (Fin expHorizon → EuclideanSpace ℝ (Fin 2)) ↦
          trajectoryCost
            (fun _ x v ↦ relaxedStageCost
              (fun a b ↦ quadraticStageCost expRefState 0 expQ expR (WithLp.toLp 2 (a, b)))
              trailerPosCLM 0 (fun _ ↦ Fin.elim0) η h x v)
            (relaxedTermCost (quadraticTermCost expRefState expQ) 0 (fun _ ↦ Fin.elim0))
              p.1 p.2)
        {p | IsFeasibleTrajectory (fun _ ↦ trailerEulerStep expTrailerLength (1 / 10))
          (fun _ ↦ expInputBox) x₀ p.1 p.2}
        (shootingRollout (fun _ ↦ trailerEulerStep expTrailerLength (1 / 10)) x₀ uStar, uStar) := by
  have hC1 : ContDiff ℝ 1 (expTrailerNMPCCost η h x₀) := by
    have heq : expTrailerNMPCCost η h x₀ =
        trailerNMPCCost expHorizon (trailerEulerStep expTrailerLength (1 / 10))
          expRefState expQ expR η h x₀ :=
      funext fun u ↦ expTrailerNMPCCost_def η h x₀ u
    rw [heq]
    exact contDiff_one_trailerNMPCCost expHorizon
      ((contDiff_trailerEulerStep expTrailerLength (1 / 10)).of_le le_top)
      expRefState expQ_posDef.isHermitian expR_posDef.isHermitian η hh x₀
  obtain ⟨uStar, huStar, hmin⟩ := isCompact_expStackedControlSet.exists_isMinOn
    expStackedControlSet_nonempty hC1.continuous.continuousOn
  have heqv := (isMinOn_singleShootingCost_iff
    (fun _ : Fin expHorizon ↦ trailerEulerStep expTrailerLength (1 / 10))
    (fun _ : Fin expHorizon ↦ expInputBox)
    (fun _ x v ↦ relaxedStageCost
      (fun a b ↦ quadraticStageCost expRefState 0 expQ expR (WithLp.toLp 2 (a, b)))
      trailerPosCLM 0 (fun _ ↦ Fin.elim0) η h x v)
    (relaxedTermCost (quadraticTermCost expRefState expQ) 0 (fun _ ↦ Fin.elim0)) x₀ uStar).1
    ⟨huStar, fun v hv ↦ by
      simpa only [expTrailerNMPCCost_def, trailerNMPCCost_def] using hmin hv⟩
  exact ⟨uStar, huStar,
    trailerNMPCCost_nonneg expHorizon _ expRefState expQ_posDef expR_posDef hη h x₀ uStar,
    hmin, heqv.1, heqv.2⟩

end TrailerNMPCModels

section CapstoneWitness

private noncomputable def trailerControlJac (L dt : ℝ) (x₀ : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ dt • trailerVectorField L x₀ v
      map_add' := fun u v ↦ by rw [trailerVectorField_add_right, smul_add]
      map_smul' := fun c v ↦ by rw [trailerVectorField_smul_right, smul_comm]; rfl }

private lemma hasLipschitzGrad_max_one {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : ℝ} {f : E → ℝ} {g : E → E} (h : TauCeti.HasLipschitzGrad L f g) :
    ∃ L' > 0, TauCeti.HasLipschitzGrad L' f g :=
  ⟨max L 1, lt_of_lt_of_le zero_lt_one (le_max_right L 1), h.mono (le_max_left L 1)⟩

private lemma hasLipschitzGrad_congr_grad {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {L : ℝ} {f : E → ℝ} {g₁ g₂ : E → E}
    (h : TauCeti.HasLipschitzGrad L f g₁) (hfg : ∀ w, HasGradientAt f (g₂ w) w) :
    TauCeti.HasLipschitzGrad L f g₂ := by
  have heq : g₁ = g₂ := funext fun w ↦ ext_inner_right ℝ fun v ↦ by
    have hfd1 := h.hasFDerivAt w
    have hfd2 := (hasGradientAt_iff_hasFDerivAt.1 (hfg w)).congr_fderiv
      (ContinuousLinearMap.ext fun _ ↦ rfl)
    simpa [innerSL_apply_apply] using congrArg (· v) (hfd1.unique hfd2)
  exact heq ▸ h

/-- **Joint end-to-end non-vacuity capstone witness**: instantiates the single-shooting
experimental Euler trailer problem (`N = 1`, `L = 0.5`, `dt = 1 / 10`, `x₀ = (-0.1, -0.2, π/5)`,
`expRefState = (3.77, 1.40, 0)`, `expQ = 0.1 I_3`, `expR = 0.01 I_2`, `expInputBox = [-0.8, 0.8]^2`)
with the nonconvex parabolic obstacle penalty at both initial and terminal states, proving:
1. Exact nonnegativity, exact reverse-mode AD gradient (`adjointControlGrad`), and global `C^{1,1}`
   Lipschitz gradient regularity (`TauCeti.HasLipschitzGrad L cost grad` with `L > 0`);
2. Full fixed-parameter L-BFGS PANOC (`μ = 10`, `H₀ = id`) global convergence: `IsPanocSeq`,
   monotone FBE, square-summable vanishing residuals, finite `ℓ_∞` termination at tolerances
   `1 / 10 ^ 6` and `3 / 1000`, memory invariants (`≤ 10`, `0 < ⟪s, y⟫`), instrumented
   unit-curvature two-loop evaluation equivalence and exact `≤ 4 * 10 * 2` multiplication count
   via `lbfgsTwoLoopEval`, symmetry, strict positive definiteness, and bijectivity;
3. Full adaptive-Lipschitz L-BFGS PANOC convergence with underestimated initial `L₀ = L / 4 < L`
   and finite-difference perturbation estimate `lipschitzInitEst grad 0 δu`: doubling cap
   `k ν ≤ 2`, eventual stabilization, finite line-search termination, square-summable vanishing
   residuals, finite `ℓ_∞` termination, `γ'`-criticality for all `γ' > 0`, and all instrumented
   L-BFGS complexity/operator invariants;
4. Exact constrained FBE infimum preservation and joint global minimizer equivalence with the
   dynamic-constrained NMPC trajectory problem. -/
theorem experimental_trailer_lbfgs_panoc_witness :
    let x₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![(-1 : ℝ) / 10, -1 / 5, Real.pi / 5]
    let step := trailerEulerStep expTrailerLength (1 / 10)
    let U : Set (WithLp 2 (Fin 1 → EuclideanSpace ℝ (Fin 2))) :=
      stackedControlSet (fun _ : Fin 1 ↦ expInputBox)
    let stageCost := relaxedStageCost
      (fun a b ↦ quadraticStageCost expRefState 0 expQ expR (WithLp.toLp 2 (a, b)))
      trailerPosCLM 0 (fun _ ↦ Fin.elim0) ![1] (fun _ ↦ parabolicObstacleConstraints)
    let termCost := relaxedTermCost
      (fun x ↦ quadraticTermCost expRefState expQ x +
        softObstaclePenalty ![1] (fun _ ↦ parabolicObstacleConstraints) (trailerPosCLM x))
      0 (fun _ ↦ Fin.elim0)
    let cost := singleShootingCost (fun _ : Fin 1 ↦ step) (fun _ ↦ stageCost) termCost x₀
    let grad := adjointControlGrad (fun _ ↦ step) (fun _ ↦ stepJacX step)
      (fun _ ↦ stepJacU step)
      (fun _ ↦ relaxedStageGradX (fun x _ ↦ (2 : ℝ) • Matrix.toEuclideanLin expQ (x - expRefState))
        trailerPosCLM (fun _ ↦ trailerPosCLM) 0 (fun _ ↦ Fin.elim0) (fun i ↦ Fin.elim0 i)
        ![1] (fun _ ↦ parabolicObstacleConstraints) (fun _ ↦ parabolicObstacleGrads))
      (fun _ ↦ relaxedStageGradU (fun _ v ↦ (2 : ℝ) • Matrix.toEuclideanLin expR v)
        0 (fun _ ↦ Fin.elim0) (fun i ↦ Fin.elim0 i))
      (relaxedTermGrad
        (fun x ↦ (2 : ℝ) • Matrix.toEuclideanLin expQ (x - expRefState) +
          ContinuousLinearMap.adjoint trailerPosCLM
            (softObstaclePenaltyGrad ![1] (fun _ ↦ parabolicObstacleConstraints)
              (fun _ ↦ parabolicObstacleGrads) (trailerPosCLM x)))
        0 (fun _ ↦ Fin.elim0) Fin.elim0) x₀
    (∀ u, 0 ≤ cost u) ∧
      (∀ u, HasGradientAt cost (grad u) u) ∧
      ∃ L > 0, TauCeti.HasLipschitzGrad L cost grad ∧
        (∀ δu ≠ 0, lipschitzInitEst grad 0 δu ≤ L) ∧
        let γ : ℝ := 1 / (2 * L)
        let σ : ℝ := γ * (1 - γ * L) / 4
        let H₀ := ContinuousLinearMap.id ℝ (WithLp 2 (Fin 1 → EuclideanSpace ℝ (Fin 2)))
        let e := stackedControlEuclideanEquiv 1 2
        let hne := nonempty_stackedControlSet (fun _ : Fin 1 ↦ expInputBox_nonempty)
        let hclosed := isClosed_stackedControlSet (fun _ : Fin 1 ↦ isClosed_expInputBox)
        let hconv := convex_stackedControlSet (fun _ : Fin 1 ↦ convex_expInputBox)
        let state := panocStateIter cost grad U hne hclosed hconv γ σ
          (lbfgsPanocDir H₀) (lbfgsPanocNextState 10) 0 []
        let u := panocIter cost grad U hne hclosed hconv γ σ
          (lbfgsPanocDir H₀) (lbfgsPanocNextState 10) 0 []
        let L₀ : ℝ := L / 4
        let γ₀ : ℝ := 1 / (2 * L₀)
        let σ₀ : ℝ := γ₀ * (1 - γ₀ * L₀) / 4
        let aState := adaptivePanocStateIter cost grad U hne hclosed hconv L₀ γ₀ σ₀
          (lbfgsPanocDir H₀) (lbfgsPanocNextState 10) 0 []
        let au := adaptivePanocIter cost grad U hne hclosed hconv L₀ γ₀ σ₀
          (lbfgsPanocDir H₀) (lbfgsPanocNextState 10) 0 []
        let ak := adaptivePanocDoublings cost grad U hne hclosed hconv L₀ γ₀ σ₀
          (lbfgsPanocDir H₀) (lbfgsPanocNextState 10) 0 []
        (∀ ν : ℕ, (state ν).2.length ≤ 10 ∧ (∀ p ∈ (state ν).2, 0 < ⟪p.1, p.2⟫) ∧
          (∀ q,
            let pairsE := (state ν).2.map fun p ↦ (e p.1, e p.2)
            let eval := lbfgsTwoLoopEval (lbfgsUnitPairs pairsE) (e q)
            e.symm eval.1 = lbfgsTwoLoopOp H₀ (state ν).2 q ∧
              eval.2 = 4 * (state ν).2.length * 2 ∧ eval.2 ≤ 4 * 10 * 2) ∧
          Function.Bijective (lbfgsTwoLoopOp H₀ (state ν).2)) ∧
        (clusterSet u).Nonempty ∧
        Summable (fun ν : ℕ ↦ ‖fixedPointResidual grad U hne hclosed hconv γ (u ν)‖ ^ 2) ∧
        Tendsto (fun ν : ℕ ↦ ‖fixedPointResidual grad U hne hclosed hconv γ (u ν)‖)
          atTop (𝓝 0) ∧
        (∃ ν : ℕ, stackedControlInfNorm
          (fixedPointResidual grad U hne hclosed hconv γ (u ν)) ≤ 1 / 10 ^ 6) ∧
        (∃ ν : ℕ, stackedControlInfNorm
          (fixedPointResidual grad U hne hclosed hconv γ (u ν)) ≤ 3 / 1000) ∧
        (∀ uStar ∈ clusterSet u, IsGammaCritical grad U hne hclosed hconv γ uStar) ∧
        (∀ ν : ℕ, ak ν ≤ 2 ∧ (aState ν).2.2.length ≤ 10 ∧
          (∀ p ∈ (aState ν).2.2, 0 < ⟪p.1, p.2⟫) ∧
          (∀ q,
            let pairsE := (aState ν).2.2.map fun p ↦ (e p.1, e p.2)
            let eval := lbfgsTwoLoopEval (lbfgsUnitPairs pairsE) (e q)
            e.symm eval.1 = lbfgsTwoLoopOp H₀ (aState ν).2.2 q ∧
              eval.2 = 4 * (aState ν).2.2.length * 2 ∧ eval.2 ≤ 4 * 10 * 2) ∧
          Function.Bijective (lbfgsTwoLoopOp H₀ (aState ν).2.2)) ∧
        (∃ ν₀ : ℕ, ∀ ν ≥ ν₀, ak ν = ak ν₀) ∧
        Summable (fun ν : ℕ ↦ ‖fixedPointResidual grad U hne hclosed hconv
          (lipschitzScaleGamma γ₀ (ak ν)) (au ν)‖ ^ 2) ∧
        Tendsto (fun ν : ℕ ↦
          ‖fixedPointResidual grad U hne hclosed hconv (lipschitzScaleGamma γ₀ (ak ν)) (au ν)‖)
          atTop (𝓝 0) ∧
        (∃ ν : ℕ, stackedControlInfNorm (fixedPointResidual grad U hne hclosed hconv
          (lipschitzScaleGamma γ₀ (ak ν)) (au ν)) ≤ 1 / 10 ^ 6) ∧
        (∀ uStar ∈ clusterSet au, ∀ γ' > 0, IsGammaCritical grad U hne hclosed hconv γ' uStar) ∧
        sInf (Set.range (constrainedFBE cost grad U γ)) = sInf (cost '' U) ∧
        ∃ uMin ∈ U, IsMinOn cost U uMin ∧
          IsMinOn (constrainedFBE cost grad U γ) Set.univ uMin ∧
          IsFeasibleTrajectory (fun _ ↦ step) (fun _ ↦ expInputBox) x₀
            (shootingRollout (fun _ ↦ step) x₀ uMin) uMin := by
  intro x₀ step U stageCost termCost cost grad
  have hnonneg : ∀ u, 0 ≤ cost u := fun u ↦ by
    change 0 ≤ singleShootingCost (fun _ : Fin 1 ↦ step) (fun _ ↦ stageCost) termCost x₀ u
    rw [singleShootingCost_def]
    refine add_nonneg ?_ (Finset.sum_nonneg fun k _ ↦ ?_)
    · dsimp only [termCost]; rw [relaxedTermCost_def]
      exact add_nonneg (add_nonneg (quadraticTermCost_nonneg expRefState expQ_posDef _)
        (softObstaclePenalty_nonneg (fun j ↦ by fin_cases j; norm_num) _ _))
        (ineqPenalty_nonneg le_rfl _ _)
    · dsimp only [stageCost]; rw [relaxedStageCost_def, quadraticStageCost_def]
      refine add_nonneg (add_nonneg
        (add_nonneg (quadraticTermCost_nonneg expRefState expQ_posDef _)
          (quadraticTermCost_nonneg 0 expR_posDef _))
        (ineqPenalty_nonneg le_rfl _ _))
        (softObstaclePenalty_nonneg (fun j ↦ by fin_cases j; norm_num) _ _)
  have hQsymm : expQ.IsSymm := expQ_posDef.isHermitian
  have hRsymm : expR.IsSymm := expR_posDef.isHermitian
  have hL_Q := hasLipschitzGrad_quadraticTermCost expRefState hQsymm
  have hL_R := hasLipschitzGrad_quadraticTermCost 0 hRsymm
  have hstep : ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 2) ↦
      step p.1 p.2) := (contDiff_trailerEulerStep expTrailerLength (1 / 10)).of_le le_top
  have hpar_fd : ∀ (j : Fin 1) (i : Fin 2) (z : EuclideanSpace ℝ (Fin 2)),
      HasFDerivAt (parabolicObstacleConstraints i)
        (innerSL ℝ (parabolicObstacleGrads i z)) z := fun _ i z ↦
    (hasLipschitzGrad_parabolicObstacleConstraints i).hasFDerivAt z
  have hgrad : ∀ u, HasGradientAt cost (grad u) u := fun u ↦ by
    refine hasGradientAt_singleShootingCost (fun _ ↦ hasFDerivAt_step_coprod hstep _ _)
      (fun k ↦ hasFDerivAt_relaxedStageCost 0 ![1]
        (hasFDerivAt_quadraticStageCost expRefState hQsymm hRsymm _ _)
        trailerPosCLM.hasFDerivAt (fun i ↦ Fin.elim0 i) (fun j i ↦ hpar_fd j i _)) ?_
    refine hasFDerivAt_relaxedTermCost 0 ?_ (fun i ↦ Fin.elim0 i)
    set xN := shootingRollout (fun _ ↦ step) x₀ u (Fin.last 1)
    have hfd_q := hL_Q.hasFDerivAt xN
    have hfd_obs := (hasFDerivAt_softObstaclePenalty ![1] (fun j i ↦ hpar_fd j i _)).comp xN
      trailerPosCLM.hasFDerivAt
    refine (hfd_q.add hfd_obs).congr_fderiv ?_
    ext δx
    simp only [add_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, inner_add_left]
    rw [ContinuousLinearMap.adjoint_inner_left trailerPosCLM δx
      (softObstaclePenaltyGrad ![1] (fun _ ↦ parabolicObstacleConstraints)
        (fun _ ↦ parabolicObstacleGrads) (trailerPosCLM xN))]
  let proj0 : WithLp 2 (Fin 1 → EuclideanSpace ℝ (Fin 2)) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    PiLp.proj 2 (fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin 2)) 0
  let A₁ : WithLp 2 (Fin 1 → EuclideanSpace ℝ (Fin 2)) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (trailerControlJac expTrailerLength (1 / 10) x₀).comp proj0
  let A_pos : WithLp 2 (Fin 1 → EuclideanSpace ℝ (Fin 2)) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    trailerPosCLM.comp A₁
  have hroll0 : ∀ w, shootingRollout (fun _ : Fin 1 ↦ step) x₀ w 0 = x₀ := fun w ↦
    shootingRollout_zero _ x₀ w
  have hroll1 : ∀ w, shootingRollout (fun _ : Fin 1 ↦ step) x₀ w (Fin.last 1) = A₁ w + x₀ := by
    intro w
    change shootingRollout (fun _ : Fin 1 ↦ step) x₀ w (0 : Fin 1).succ = _
    rw [shootingRollout_succ, Fin.castSucc_zero, hroll0]
    simp only [step, trailerEulerStep_def, A₁, ContinuousLinearMap.comp_apply, proj0,
      PiLp.proj_apply, trailerControlJac]
    rw [add_comm]; rfl
  let c0 : ℝ := quadraticTermCost expRefState expQ x₀ +
    softObstaclePenalty ![1] (fun _ ↦ parabolicObstacleConstraints) (trailerPosCLM x₀)
  have hcost_eq : cost = fun w ↦
      c0 + quadraticTermCost 0 expR (proj0 w + 0) +
        (quadraticTermCost expRefState expQ (A₁ w + x₀) +
          softObstaclePenalty ![1] (fun _ ↦ parabolicObstacleConstraints)
            (A_pos w + trailerPosCLM x₀)) := by
    ext w
    change singleShootingCost (fun _ : Fin 1 ↦ step) (fun _ ↦ stageCost) termCost x₀ w = _
    rw [singleShootingCost_def, Fin.sum_univ_one]
    have h0' : (0 : Fin 1).castSucc = 0 := rfl
    rw [h0', hroll0, hroll1]
    simp only [stageCost, termCost, relaxedStageCost_def, relaxedTermCost_def,
      quadraticStageCost_def, ineqPenalty_def, Finset.univ_eq_empty, Finset.sum_empty,
      mul_zero, add_zero, A_pos, ContinuousLinearMap.comp_apply, map_add, c0, proj0,
      PiLp.proj_apply]
    ring
  obtain ⟨L_obs, hL_obs⟩ := exists_hasLipschitzGrad_softObstaclePenalty_parabolic 1
  have hL_c0 := hasLipschitzGrad_const_zero (E := WithLp 2 (Fin 1 → EuclideanSpace ℝ (Fin 2))) c0
  have hL_t1 := hasLipschitzGrad_comp_affine hL_R proj0 0
  have hL_t2 := hasLipschitzGrad_comp_affine hL_Q A₁ x₀
  have hL_t3 := hasLipschitzGrad_comp_affine hL_obs A_pos (trailerPosCLM x₀)
  have hL_raw := hasLipschitzGrad_add (hasLipschitzGrad_add hL_c0 hL_t1)
    (hasLipschitzGrad_add hL_t2 hL_t3)
  rw [← hcost_eq] at hL_raw
  obtain ⟨L, hL_pos, hL_mono⟩ := hasLipschitzGrad_max_one (hasLipschitzGrad_congr_grad hL_raw hgrad)
  refine ⟨hnonneg, hgrad, L, hL_pos, hL_mono, fun _ hδu ↦ lipschitzInitEst_le hL_mono 0 hδu, ?_⟩
  intro γ σ H₀ e hne hclosed hconv state u L₀ γ₀ σ₀ aState au ak
  have hγ : 0 < γ := by dsimp only [γ]; positivity
  have hγL : γ * L < 1 := by
    dsimp only [γ]; have h1 : 1 / (2 * L) * L = 1 / 2 := by field_simp [hL_pos.ne']
    linarith
  have h1γ : 1 - 1 / (2 * L) * L = 1 / 2 := by field_simp [hL_pos.ne']; ring
  have hσ : 0 < σ := by dsimp only [σ, γ]; rw [h1γ]; positivity
  have hσ_lt : σ < γ * (1 - γ * L) / 2 := by
    dsimp only [σ, γ]; have hpos : 0 < 1 / (2 * L) := by positivity
    rw [h1γ]; linarith
  have hcomp_U : IsCompact U := isCompact_stackedControlSet fun _ ↦ isCompact_expInputBox
  have hH₀_pos : ∀ v : WithLp 2 (Fin 1 → EuclideanSpace ℝ (Fin 2)), v ≠ 0 → 0 < ⟪H₀ v, v⟫ :=
    fun v hv ↦ by simpa only [H₀, ContinuousLinearMap.id_apply] using real_inner_self_pos.mpr hv
  have hfix := lbfgsPanoc_global_convergence_of_isCompact hL_mono hne hcomp_U hconv hγ hσ hσ_lt
    H₀ 10 0
  have hbdd_U : BddBelow (cost '' U) := hfix.1
  have hterm_fix1 := lbfgsPanoc_infNorm_termination hL_mono hne hclosed hconv hγ hσ hσ_lt
    H₀ 10 0 hbdd_U (by norm_num : (0 : ℝ) < 1 / 10 ^ 6)
  have hterm_fix2 := lbfgsPanoc_infNorm_termination hL_mono hne hclosed hconv hγ hσ hσ_lt
    H₀ 10 0 hbdd_U (by norm_num : (0 : ℝ) < 3 / 1000)
  have hL₀_pos : 0 < L₀ := by dsimp only [L₀]; positivity
  have hγ₀_pos : 0 < γ₀ := by dsimp only [γ₀]; positivity
  have h1γ₀ : 1 - 1 / (2 * (L / 4)) * (L / 4) = 1 / 2 := by field_simp [hL_pos.ne']; ring
  have hσ₀_pos : 0 < σ₀ := by dsimp only [σ₀, γ₀, L₀]; rw [h1γ₀]; positivity
  have hσ₀_lt : σ₀ < γ₀ * (1 - γ₀ * L₀) / 2 := by
    dsimp only [σ₀, γ₀, L₀]; have hpos : 0 < 1 / (2 * (L / 4)) := by positivity
    rw [h1γ₀]; linarith
  have hadapt := lbfgsAdaptivePanoc_global_convergence hL_mono hne hclosed hconv hL₀_pos hγ₀_pos
    hσ₀_pos hσ₀_lt H₀ 10 0 hbdd_U
  have hterm_adapt := lbfgsAdaptivePanoc_infNorm_termination hL_mono hne hclosed hconv
    hL₀_pos hγ₀_pos hσ₀_pos hσ₀_lt H₀ 10 0 hbdd_U (by norm_num : (0 : ℝ) < 1 / 10 ^ 6)
  have hK : L ≤ lipschitzScaleL L₀ 2 := by rw [lipschitzScaleL_def]; dsimp only [L₀]; linarith
  have hcap2 : ∀ ν : ℕ, ak ν ≤ 2 :=
    adaptivePanoc_doublings_le_of_le hL_mono hne hclosed hconv hγ₀_pos hK hadapt.1
  obtain ⟨uMin, huMin, hmin_U⟩ := hcomp_U.exists_isMinOn hne hL_mono.continuous.continuousOn
  have hmin_FBE : IsMinOn (constrainedFBE cost grad U γ) Set.univ uMin :=
    (isMinOn_constrainedFBE_univ_iff hL_mono hne hclosed hconv hγ hγL).2 ⟨huMin, hmin_U⟩
  refine ⟨fun ν ↦ ?_, hfix.2.1, hfix.2.2.2.1, hfix.2.2.2.2.1, hterm_fix1, hterm_fix2,
    hfix.2.2.2.2.2, fun ν ↦ ?_, ?_, hadapt.2.2.2.2.1, hadapt.2.2.2.2.2.1, hterm_adapt,
    hadapt.2.2.2.2.2.2.2.1, sInf_constrainedFBE_eq hL_mono hne hclosed hconv hγ hγL hbdd_U,
    uMin, huMin, hmin_U, hmin_FBE, (isFeasibleTrajectory_shootingRollout_iff).2 huMin⟩
  · have hinv := lbfgsPanoc_history_invariants cost grad hne hclosed hconv γ σ H₀ 10 0 ν
    have hcomp := lbfgsPanoc_stacked_complexity cost grad hne hclosed hconv γ σ 10 0 ν
    exact ⟨hinv.1, hinv.2, fun q ↦ by simpa only [show 1 * 2 = 2 from rfl] using hcomp q,
      bijective_lbfgsTwoLoopOp_panocStateIter cost grad hne hclosed hconv γ σ hH₀_pos 10 0 ν⟩
  · have hinv :=
      lbfgsAdaptivePanoc_history_invariants cost grad hne hclosed hconv L₀ γ₀ σ₀ H₀ 10 0 ν
    have hcomp := lbfgsAdaptivePanoc_stacked_complexity cost grad hne hclosed hconv L₀ γ₀ σ₀ 10 0 ν
    exact ⟨hcap2 ν, hinv.1, hinv.2, fun q ↦ by simpa only [show 1 * 2 = 2 from rfl] using hcomp q,
      bijective_lbfgsTwoLoopOp_adaptivePanocStateIter cost grad hne hclosed hconv L₀ γ₀ σ₀
        hH₀_pos 10 0 ν⟩
  · obtain ⟨ν₀, hν₀⟩ := hadapt.2.2.1
    exact ⟨ν₀, fun ν hν ↦ (hν₀ ν hν).1⟩

end CapstoneWitness

end Papers.arxiv_1904_10546
