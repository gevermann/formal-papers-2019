module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiao-Long Peng, Ze-Qiong Zhang, Junyuan
   Yang, Zhen Jin, "An SIS epidemic model with vaccination in a dynamical contact network of
   mobile individuals with heterogeneous spatial constraints", arXiv:1902.06393 (v1),
   https://arxiv.org/abs/1902.06393, DOI: https://doi.org/10.1016/j.cnsns.2019.02.004. Original
   paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1902_06393.DFEStability
public import Papers.arxiv_1902_06393.Defs
public import Papers.arxiv_1902_06393.EEStabilityAndPersistence
public import Papers.arxiv_1902_06393.InvarianceAndEquilibria

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Main Threshold Dichotomy and Non-Vacuity Witnesses (`arXiv:1902.06393v1`)

This module consolidates the main analytical results of `arXiv:1902.06393v1` (Sections 2–6):

1. Critical spatial density threshold `ρ_c` (Section 6): `R₀ > 1 ↔ ρ > ρ_c`, `R₀ < 1 ↔ ρ < ρ_c`,
   and `R₀ = 1 ↔ ρ = ρ_c`.
2. Global threshold dichotomy (`threshold_dichotomy`): combining invariance and well-posedness
   (Lemma 1), equilibrium existence and uniqueness (Theorem 1), local and global asymptotic
   stability of the disease-free equilibrium `E₀` for `R₀ < 1` (Theorems 2 and 3), and nonlinear
   instability of `E₀`, local asymptotic stability of the endemic equilibrium `E*`, and uniform
   disease persistence for `R₀ > 1` (Theorems 2, 4, and 5).
3. Concrete non-vacuity witnesses: an asymmetric directed spatial contact network (`N = 2`,
   `r₀ = 1`, `r₁ = 2`, Section 2.1 / Fig. 1) and heterogeneous (`m = 2`, `r₁ = 1`, `r₂ = 2`)
   parameter tuples in both the subcritical (`R₀ < 1`, `λ ≤ φ`) and supercritical (`R₀ > 1`)
   regimes.

## Source correspondence

* Section 6 (`ρ_c` critical density threshold): `ModelParams.criticalDensity`,
  `ModelParams.basicReprodNum_gt_one_iff_rho_gt_criticalDensity`,
  `ModelParams.basicReprodNum_lt_one_iff_rho_lt_criticalDensity`,
  `ModelParams.basicReprodNum_eq_one_iff_rho_eq_criticalDensity`.
* Sections 2–5 (Lemma 1 and Theorems 1–5): `threshold_dichotomy`.

## Formalization Notes

See `README.md#formalization-notes` and `DFEStability.theorem3_proof_step_counterexample` for
the counterexample to the intermediate claim `s(r, t) ≤ φ / (φ + θ(r))` in the proof of Theorem 3
(Section 4.1); Theorem 3 itself holds verbatim.
-/

namespace Papers.arxiv_1902_06393

open Finset Filter Metric Set Topology

public section

namespace ModelParams

variable {m : ℕ} (p : ModelParams m)

/-- Critical individual density `ρ_c = λ / (β φ π ∑_{j=1}^m P(r_j) r_j² / (φ + θ(r_j)))`
above which `R₀ > 1` and below which `R₀ < 1` (Section 6). -/
noncomputable def criticalDensity : ℝ :=
  p.lam / (p.β * p.φ * Real.pi * ∑ j, p.P j * ((p.r j) ^ 2 / (p.φ + p.vaccRate j)))

lemma criticalDensity_pos [NeZero m] : 0 < p.criticalDensity := by
  rw [criticalDensity]
  have hnum : 0 < p.β * p.φ * Real.pi :=
    mul_pos (mul_pos p.β_pos p.φ_pos) Real.pi_pos
  refine div_pos p.lam_pos (mul_pos hnum ?_)
  refine Finset.sum_pos (fun j _ ↦ ?_) Finset.univ_nonempty
  exact mul_pos (p.P_pos j) (div_pos (sq_pos_of_pos (p.r_pos j)) (p.φ_add_vaccRate_pos j))

/-- Equivalence between `R₀ > 1` and supercritical spatial density `ρ > ρ_c` (Section 6). -/
theorem basicReprodNum_gt_one_iff_rho_gt_criticalDensity [NeZero m] :
    1 < p.basicReprodNum ↔ p.criticalDensity < p.ρ := by
  let S : ℝ := ∑ j, p.P j * ((p.r j) ^ 2 / (p.φ + p.vaccRate j))
  have hS : 0 < S := Finset.sum_pos
    (fun j _ ↦ mul_pos (p.P_pos j) (div_pos (sq_pos_of_pos (p.r_pos j)) (p.φ_add_vaccRate_pos j)))
    Finset.univ_nonempty
  have hA : 0 < p.β * p.φ * Real.pi * S :=
    mul_pos (mul_pos (mul_pos p.β_pos p.φ_pos) Real.pi_pos) hS
  have hR : p.basicReprodNum = (p.ρ * (p.β * p.φ * Real.pi * S)) / p.lam := by
    rw [basicReprodNum_def]; dsimp [S]; ring
  have hρc : p.criticalDensity = p.lam / (p.β * p.φ * Real.pi * S) := rfl
  rw [hR, hρc, one_lt_div p.lam_pos, div_lt_iff₀ hA]

/-- Equivalence between `R₀ < 1` and subcritical spatial density `ρ < ρ_c` (Section 6). -/
theorem basicReprodNum_lt_one_iff_rho_lt_criticalDensity [NeZero m] :
    p.basicReprodNum < 1 ↔ p.ρ < p.criticalDensity := by
  let S : ℝ := ∑ j, p.P j * ((p.r j) ^ 2 / (p.φ + p.vaccRate j))
  have hS : 0 < S := Finset.sum_pos
    (fun j _ ↦ mul_pos (p.P_pos j) (div_pos (sq_pos_of_pos (p.r_pos j)) (p.φ_add_vaccRate_pos j)))
    Finset.univ_nonempty
  have hA : 0 < p.β * p.φ * Real.pi * S :=
    mul_pos (mul_pos (mul_pos p.β_pos p.φ_pos) Real.pi_pos) hS
  have hR : p.basicReprodNum = (p.ρ * (p.β * p.φ * Real.pi * S)) / p.lam := by
    rw [basicReprodNum_def]; dsimp [S]; ring
  have hρc : p.criticalDensity = p.lam / (p.β * p.φ * Real.pi * S) := rfl
  rw [hR, hρc, div_lt_one p.lam_pos, lt_div_iff₀ hA]

/-- Equivalence between `R₀ = 1` and critical spatial density `ρ = ρ_c` (Section 6). -/
theorem basicReprodNum_eq_one_iff_rho_eq_criticalDensity [NeZero m] :
    p.basicReprodNum = 1 ↔ p.ρ = p.criticalDensity := by
  constructor
  · intro h
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · linarith [p.basicReprodNum_lt_one_iff_rho_lt_criticalDensity.mpr hlt]
    · linarith [p.basicReprodNum_gt_one_iff_rho_gt_criticalDensity.mpr hgt]
  · intro h
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · linarith [p.basicReprodNum_lt_one_iff_rho_lt_criticalDensity.mp hlt]
    · linarith [p.basicReprodNum_gt_one_iff_rho_gt_criticalDensity.mp hgt]

end ModelParams

open ModelParams

/-- **Consolidated Threshold Dichotomy (`arXiv:1902.06393v1`, Lemma 1 & Theorems 1–5)**:
for any valid parameter tuple `p : ModelParams m` with `m ≥ 1`:
1. The full `3m`-dimensional system preserves the simplex, and
   the reduced `2m`-dimensional system admits unique global forward solutions in
   the compact feasible region `Γ`.
2. `E₀ ∈ Γ` is always the unique disease-free equilibrium; an endemic equilibrium `E* ∈ Γ \ {E₀}`
   exists if and only if `R₀ > 1`, in which case it is unique.
3. If `R₀ < 1`, `E₀` is locally asymptotically stable, and globally asymptotically stable on `Γ`
   when `λ ≤ φ`.
4. If `R₀ > 1`, `E₀` is nonlinearly Lyapunov unstable in `Γ` and `ℝ^{2m}`, `E*` is locally
   asymptotically stable, and the disease is uniformly persistent in `Γ* = {x ∈ Γ | I(x) > 0}`. -/
theorem threshold_dichotomy {m : ℕ} [NeZero m] (p : ModelParams m) :
    (∀ x : ℝ → FullState m, x 0 ∈ initialSimplex m →
      (∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt x (p.fullSystemField (x t)) t) →
      ∀ t ∈ Set.Ici (0 : ℝ), x t ∈ initialSimplex m) ∧
    (∀ y₀ ∈ feasibleRegion m, ∃ y : ℝ → ReducedState m,
      y 0 = y₀ ∧ (∀ t ∈ Set.Ici (0 : ℝ), y t ∈ feasibleRegion m) ∧
      p.IsReducedSolution y ∧
      ∀ z : ℝ → ReducedState m, z 0 = y₀ → p.IsReducedSolution z → EqOn z y (Set.Ici 0)) ∧
    ((∃ x ∈ feasibleRegion m, p.IsReducedEquilibrium x ∧ x ≠ p.dfePoint) ↔
      1 < p.basicReprodNum) ∧
    (p.basicReprodNum < 1 →
      (∀ r > (0 : ℝ), ∃ δ ∈ Set.Ioo (0 : ℝ) r, ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
        ∀ y : ℝ → ReducedState m, ContinuousOn y (Set.Ici 0) →
          (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt y (p.reducedSystemField (y t)) (Set.Ici 0) t) →
          ‖y 0 - p.dfePoint‖ < δ →
          ∀ t ≥ (0 : ℝ), ‖y t - p.dfePoint‖ < r ∧
            ‖y t - p.dfePoint‖ ≤ K * Real.exp (-α * t) * ‖y 0 - p.dfePoint‖) ∧
      (p.lam ≤ p.φ → ∀ y : ℝ → ReducedState m, y 0 ∈ feasibleRegion m → p.IsReducedSolution y →
        Filter.Tendsto y Filter.atTop (nhds p.dfePoint))) ∧
    (1 < p.basicReprodNum →
      (¬ ODE.IsLyapunovStableIn p.reducedSystemField (feasibleRegion m) p.dfePoint ∧
        ¬ ODE.IsLyapunovStable p.reducedSystemField p.dfePoint ∧
        ¬ ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ y : ℝ → ReducedState m,
          y 0 ∈ feasibleRegion m → p.IsReducedSolution y →
          ‖y 0 - p.dfePoint‖ < δ → ∀ t ≥ (0 : ℝ), ‖y t - p.dfePoint‖ < ε) ∧
      (∀ r > (0 : ℝ), ∃ δ ∈ Set.Ioo (0 : ℝ) r, ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
        ∀ y : ℝ → ReducedState m, ContinuousOn y (Set.Ici 0) →
          (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt y (p.reducedSystemField (y t)) (Set.Ici 0) t) →
          ‖y 0 - p.eePoint‖ < δ →
          ∀ t ≥ (0 : ℝ), ‖y t - p.eePoint‖ < r ∧
            ‖y t - p.eePoint‖ ≤ K * Real.exp (-α * t) * ‖y 0 - p.eePoint‖) ∧
      (∃ ε > (0 : ℝ), ∀ y : ℝ → ReducedState m,
        y 0 ∈ p.positiveInfectedRegion → p.IsReducedSolution y →
        ε < Filter.liminf (fun t ↦ p.totalInfected (y t)) Filter.atTop)) := by
  refine ⟨fun _ hx₀ hx_sol ↦ p.lemma1_fullSystem_invariant hx₀ hx_sol,
    fun y₀ hy₀ ↦ p.existsUnique_reducedSolution_on_Ici hy₀,
    p.theorem1_equilibria.2.1,
    fun hR₀ ↦ ⟨p.theorem2_dfe_local_stability_and_instability.1 hR₀,
      fun hlamφ ↦ (p.theorem3_dfe_global_asymptotic_stability hR₀ hlamφ).2⟩,
    fun hR₀ ↦ ⟨p.theorem2_dfe_local_stability_and_instability.2 hR₀,
      fun _ hr ↦ p.theorem4_ee_local_asymptotic_stability hR₀ hr,
      p.theorem5_uniform_persistence hR₀⟩⟩

/-! ### Joint Non-Vacuity Witnesses -/

/-- Non-vacuity witness for the asymmetric directed contact network of Section 2.1 (Fig. 1):
two individuals at distance `3/2` with radii `r₀ = 1` and `r₁ = 2` form a strictly asymmetric
directed edge (`0 → 1` is absent while `1 → 0` is present). -/
theorem asymmetricDirectedContact_witness :
    let pos : Fin 2 → ℝ × ℝ := ![(0, 0), (3 / 2, 0)]
    let rad : Fin 2 → ℝ := ![1, 2]
    ¬ hasDirectedContact pos rad 0 1 ∧ hasDirectedContact pos rad 1 0 := by
  intro pos rad
  have hdist01 : planarDist (pos 0) (pos 1) = 3 / 2 := by
    rw [planarDist_def]
    simp only [pos, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero, zero_sub, even_two,
      Even.neg_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    rw [Real.sqrt_sq (by norm_num)]
  have hdist10 : planarDist (pos 1) (pos 0) = 3 / 2 := (planarDist_symm _ _).trans hdist01
  simp only [hasDirectedContact_def]
  refine ⟨fun h ↦ ?_, ⟨by decide, ?_⟩⟩
  · have hle := h.2
    rw [hdist01] at hle
    simp only [rad, Matrix.cons_val_zero] at hle
    norm_num at hle
  · rw [hdist10]
    simp only [rad, Matrix.cons_val_one]
    norm_num

/-- Concrete heterogeneous `2`-class witness (`r₁ = 1`, `r₂ = 2`, `P = (1/2, 1/2)`, `α = 0`,
`β = 1/16`, `λ = 1`, `φ = 1`, `ρ = 1`, `θ₀ = 1/2`) in the subcritical regime `R₀ < 1` with
`λ ≤ φ`. -/
noncomputable def subcriticalWitnessParams : ModelParams 2 where
  r := ![1, 2]
  P := ![1 / 2, 1 / 2]
  β := 1 / 16
  lam := 1
  φ := 1
  ρ := 1
  θ₀ := 1 / 2
  α := 0
  r_pos := fun j ↦ by fin_cases j <;> norm_num
  P_pos := fun j ↦ by fin_cases j <;> norm_num
  P_sum := by simp [Fin.sum_univ_two]; norm_num
  β_pos := by norm_num
  lam_pos := by norm_num
  φ_pos := by norm_num
  ρ_pos := by norm_num
  θ₀_pos := by norm_num
  θ₀_lt_one := by norm_num

private lemma subcriticalWitnessParams_vaccRate (j : Fin 2) :
    subcriticalWitnessParams.vaccRate j = 1 / 4 := by
  rw [ModelParams.vaccRate_def]
  simp only [subcriticalWitnessParams, Real.rpow_zero, mul_one, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  fin_cases j <;> norm_num

/-- Joint non-vacuity certificate for the subcritical hypotheses (`R₀ < 1` and `λ ≤ φ`) of
Theorems 1, 2(1), and 3 on `subcriticalWitnessParams`. -/
theorem subcriticalWitnessParams_satisfies_hypotheses :
    subcriticalWitnessParams.basicReprodNum < 1 ∧
      subcriticalWitnessParams.lam ≤ subcriticalWitnessParams.φ := by
  refine ⟨?_, by simp [subcriticalWitnessParams]⟩
  rw [ModelParams.basicReprodNum_def]
  simp only [Fin.sum_univ_two, subcriticalWitnessParams_vaccRate]
  simp only [subcriticalWitnessParams, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hpi : Real.pi < 4 := Real.pi_lt_four
  norm_num
  linarith

/-- Concrete heterogeneous `2`-class witness (`r₁ = 1`, `r₂ = 2`, `P = (1/2, 1/2)`, `α = 0`,
`β = 1`, `λ = 1`, `φ = 1`, `ρ = 1`, `θ₀ = 1/2`) in the supercritical regime `R₀ > 1`. -/
noncomputable def supercriticalWitnessParams : ModelParams 2 where
  r := ![1, 2]
  P := ![1 / 2, 1 / 2]
  β := 1
  lam := 1
  φ := 1
  ρ := 1
  θ₀ := 1 / 2
  α := 0
  r_pos := fun j ↦ by fin_cases j <;> norm_num
  P_pos := fun j ↦ by fin_cases j <;> norm_num
  P_sum := by simp [Fin.sum_univ_two]; norm_num
  β_pos := by norm_num
  lam_pos := by norm_num
  φ_pos := by norm_num
  ρ_pos := by norm_num
  θ₀_pos := by norm_num
  θ₀_lt_one := by norm_num

private lemma supercriticalWitnessParams_vaccRate (j : Fin 2) :
    supercriticalWitnessParams.vaccRate j = 1 / 4 := by
  rw [ModelParams.vaccRate_def]
  simp only [supercriticalWitnessParams, Real.rpow_zero, mul_one, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  fin_cases j <;> norm_num

/-- Non-vacuity certificate for the supercritical hypothesis (`1 < R₀`) of Theorems 1, 2(2), 4,
and 5 on `supercriticalWitnessParams`. -/
theorem supercriticalWitnessParams_satisfies_hypotheses :
    1 < supercriticalWitnessParams.basicReprodNum := by
  rw [ModelParams.basicReprodNum_def]
  simp only [Fin.sum_univ_two, supercriticalWitnessParams_vaccRate]
  simp only [supercriticalWitnessParams, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  norm_num
  linarith

end

end Papers.arxiv_1902_06393
