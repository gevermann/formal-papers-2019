module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Claudio Arancibia-Ibarra, Michael Bode,
José Flores, Graeme Pettet, and Peter van Heijster, "Turing patterns in a diffusive
Holling-Tanner predator-prey model with an alternative food source for the predator",
arXiv:1912.08102 (v1), https://arxiv.org/abs/1912.08102. Original paper copyright (c) 2019
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.TuringInstability
public import Papers.arxiv_1912_08102.TemporalModel

import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.ODE.ScalarLinear

/-!
# Spatio-Temporal Turing Patterns of the Modified Holling–Tanner Model

Spatio-temporal analysis of the diffusive modified Holling–Tanner predator-prey reaction-diffusion
system `(1)` and `(2)` on `EuclideanSpace ℝ (Fin N)`: exact nondimensionalization
equivalence (`Q = q * h / r`), counterexample to the preprint's `Q = q * h / (K * r)` formula,
Turing instability characterization at `P₂`, non-Turing property of `P₁`, concrete Region `(ii)`
witness, Table 2 / Figure 2 dispersion classifications with counterexamples, and Turing
impossibility with exact dispersion spectrum at `(0, C)` (including Figure 8 `(α)/(β)` behavior).

## Main declarations

* `Papers.arxiv_1912_08102.IsDimensionalHTSol`, `Papers.arxiv_1912_08102.IsNondimensionalHTSol`,
  `Papers.arxiv_1912_08102.isNondimensionalHTSol_fin_one_eq`,
  `Papers.arxiv_1912_08102.isNondimensionalHTSol_const_space_iff`,
  `Papers.arxiv_1912_08102.isNondimensionalHTSol_const_iff`,
  `Papers.arxiv_1912_08102.isNondimensionalHTSol_rescale_on_iff`,
  `Papers.arxiv_1912_08102.isNondimensionalHTSol_rescale_Ici_zero_iff`,
  `Papers.arxiv_1912_08102.isNondimensionalHTSol_rescale_iff`,
  `Papers.arxiv_1912_08102.erratum_nondimensional_Q_formula`.
* `Papers.arxiv_1912_08102.htP2_ode_conditions_iff`,
  `Papers.arxiv_1912_08102.htP2_turing_unstable_iff`,
  `Papers.arxiv_1912_08102.htP2_twoDim_dispersion_iff`,
  `Papers.arxiv_1912_08102.not_isTuringUnstable_htP1`,
  `Papers.arxiv_1912_08102.htP2_region_ii_turing_witness`.
* `Papers.arxiv_1912_08102.htLambda0`, `Papers.arxiv_1912_08102.htLambda0_indep_d`,
  `Papers.arxiv_1912_08102.erratum_table2_sup_dispersionRe_ge_lambda0`,
  `Papers.arxiv_1912_08102.htTable2_region_i_witness`,
  `Papers.arxiv_1912_08102.htTable2_region_iii_witness`,
  `Papers.arxiv_1912_08102.htTable2_region_iv_witness`,
  `Papers.arxiv_1912_08102.htTable2_region_v_witness`,
  `Papers.arxiv_1912_08102.htTable2_region_vi_fig6_witness`,
  `Papers.arxiv_1912_08102.erratum_fig2_case_vi_stable`.
* `Papers.arxiv_1912_08102.htPredatorOnly_ode_conditions_iff`,
  `Papers.arxiv_1912_08102.htPredatorOnly_pde_first_iff`,
  `Papers.arxiv_1912_08102.not_isTuringUnstable_htPredatorOnly`,
  `Papers.arxiv_1912_08102.isDispersionRoot_htPredatorOnly_iff`,
  `Papers.arxiv_1912_08102.htPredatorOnly_dispersion_neg_of_htH2_neg`,
  `Papers.arxiv_1912_08102.htPredatorOnly_dispersion_pos_iff_of_htH2_pos`,
  `Papers.arxiv_1912_08102.erratum_fig8_predatorOnly_dispersion`.

## Source correspondence

* `arXiv:1912.08102v1` (`DMHT_preprint.tex`): Section 1 (Eq. `(1)` `eq01` @
  `DMHT_preprint.tex:54-60`), Section 2 (`model`, Eq. `(2)` `eq03` @
  `DMHT_preprint.tex:69-76`), Section 3 (`stem`, Eqs. `(6)`–`(9)` `GENPDE`, `ODE`, `lambda`,
  `PDE` @ `DMHT_preprint.tex:132-158`), Subsection 3.1 (`nusip2`, Eqs. `(10)`–`(11)` `p2ODE1`,
  `p2PDE1`, Table 2 `T02`, Figure 2 `F02` @ `DMHT_preprint.tex:159-205`; `2Dp2`, Eq. `(12)`
  `ic`, Figures 3–7 `F03`–`F07` @ `DMHT_preprint.tex:206-267`), and Subsection 3.2 (`epC`,
  Figure 8 `F08`, Eq. `(13)` `icc`, Figures 9–10 `F09`–`F10` @ `DMHT_preprint.tex:269-309`).

## Formalization Notes

* In `arXiv:1912.08102v1` (`DMHT_preprint.tex`, Section 2 `model`, `DMHT_preprint.tex:69`), the
  nondimensional parameter is stated as `Q := q * h / (K * r)` alongside `u := N / K`,
  `v := P / (h * K)`, `A := a / K`, `τ := r * t`, `x := X * √(r / D₁)`. Substituting these
  scalings into `(1)` (`eq01`) yields `Q = q * h / r` rather than `q * h / (K * r)`; see
  `isNondimensionalHTSol_rescale_on_iff`, `isNondimensionalHTSol_rescale_Ici_zero_iff`,
  `isNondimensionalHTSol_rescale_iff`, and `erratum_nondimensional_Q_formula`.
* In `arXiv:1912.08102v1` (`DMHT_preprint.tex`, Table 2 `T02`, `DMHT_preprint.tex:190-198`),
  regions `(v)` and `(vi)` list `λ₀ > 0` together with `λ_d = max(Re(λ(k))) < 0`, which is
  impossible since `λ₀ = Re(λ(0)) ≤ sup_k Re(λ(k))`; see
  `erratum_table2_sup_dispersionRe_ge_lambda0`.
* In `arXiv:1912.08102v1` (`DMHT_preprint.tex`, Figure 2 `F02`, `DMHT_preprint.tex:203`), the
  parameter pair `(Q, S) = (0.51, 0.18)` labeled as case `(vi)` has `P₂ = (0.36, 0.64)` locally
  asymptotically stable in both the ODE and PDE systems (`λ₀ = -3 / 68 < 0`, `Re(λ_+(k)) < 0` for
  all `k`), whereas Figure 6 `F06` (`DMHT_preprint.tex:251`) uses `(Q, S) = (0.53, 0.085)`; see
  `erratum_fig2_case_vi_stable` and `htTable2_region_vi_fig6_witness`.
* In `arXiv:1912.08102v1` (`DMHT_preprint.tex`, Subsection 3.2 `epC`, Figure 8 `F08`,
  `DMHT_preprint.tex:270-277`), at `(A, C, d, S) = (0.15, 0.28, 5, 0.0701)`, case `(β)`
  (`Q = 0.55`) has `H₂ = -1 / 250 < 0` and all-wavenumber stability `Re(λ_+(k²)) < 0`, while case
  `(α)` (`Q = 0.5`) has `H₂ = 1 / 100 > 0` and the single monotone unstable band `k² < 1 / 15`; see
  `erratum_fig8_predatorOnly_dispersion`.
-/

public section

open Filter InnerProductSpace Laplacian Matrix Metric ODE Set TauCeti.PDE Topology
open scoped ContDiff NNReal RealInnerProductSpace

namespace Papers.arxiv_1912_08102

/-! ### 1. Dimensional and Nondimensional Reaction-Diffusion Systems and Nondimensionalization -/

section ReactionDiffusionSystems

/-- Classical solution predicate for the dimensional modified Holling–Tanner reaction-diffusion
system on `EuclideanSpace ℝ (Fin N)`. -/
@[expose, nolint defsWithUnderscore]
def IsDimensionalHTSol {N : ℕ} (r s h K q a c D₁ D₂ : ℝ) (I : Set ℝ)
    (uN uP : ℝ → EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  ∀ t ∈ I, ∀ X : EuclideanSpace ℝ (Fin N),
    DifferentiableAt ℝ (fun t' ↦ uN t' X) t ∧ DifferentiableAt ℝ (fun t' ↦ uP t' X) t ∧
    ContDiffAt ℝ 2 (uN t) X ∧ ContDiffAt ℝ 2 (uP t) X ∧
    deriv (fun t' ↦ uN t' X) t = htDimPreyReaction r K q a (uN t X, uP t X) + D₁ * Δ (uN t) X ∧
    deriv (fun t' ↦ uP t' X) t =
      htDimPredatorReaction s h c (uN t X, uP t X) + D₂ * Δ (uP t) X

theorem isDimensionalHTSol_def {N : ℕ} (r s h K q a c D₁ D₂ : ℝ) (I : Set ℝ)
    (uN uP : ℝ → EuclideanSpace ℝ (Fin N) → ℝ) :
    IsDimensionalHTSol r s h K q a c D₁ D₂ I uN uP =
      (∀ t ∈ I, ∀ X : EuclideanSpace ℝ (Fin N),
        DifferentiableAt ℝ (fun t' ↦ uN t' X) t ∧ DifferentiableAt ℝ (fun t' ↦ uP t' X) t ∧
        ContDiffAt ℝ 2 (uN t) X ∧ ContDiffAt ℝ 2 (uP t) X ∧
        deriv (fun t' ↦ uN t' X) t =
          htDimPreyReaction r K q a (uN t X, uP t X) + D₁ * Δ (uN t) X ∧
        deriv (fun t' ↦ uP t' X) t =
          htDimPredatorReaction s h c (uN t X, uP t X) + D₂ * Δ (uP t) X) := rfl

@[simp, grind =]
theorem isDimensionalHTSol_iff {N : ℕ} {r s h K q a c D₁ D₂ : ℝ} {I : Set ℝ}
    {uN uP : ℝ → EuclideanSpace ℝ (Fin N) → ℝ} :
    IsDimensionalHTSol r s h K q a c D₁ D₂ I uN uP ↔
      ∀ t ∈ I, ∀ X : EuclideanSpace ℝ (Fin N),
        DifferentiableAt ℝ (fun t' ↦ uN t' X) t ∧ DifferentiableAt ℝ (fun t' ↦ uP t' X) t ∧
        ContDiffAt ℝ 2 (uN t) X ∧ ContDiffAt ℝ 2 (uP t) X ∧
        deriv (fun t' ↦ uN t' X) t =
          htDimPreyReaction r K q a (uN t X, uP t X) + D₁ * Δ (uN t) X ∧
        deriv (fun t' ↦ uP t' X) t =
          htDimPredatorReaction s h c (uN t X, uP t X) + D₂ * Δ (uP t) X := Iff.rfl

/-- Classical solution predicate for the nondimensional modified Holling–Tanner reaction-diffusion
system on `EuclideanSpace ℝ (Fin N)`. -/
@[expose, nolint defsWithUnderscore]
def IsNondimensionalHTSol {N : ℕ} (A C Q S d : ℝ) (I : Set ℝ)
    (u v : ℝ → EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  IsTwoSpeciesRDSol (htPreyReaction A Q) (htPredatorReaction C S) d I u v

theorem isNondimensionalHTSol_def {N : ℕ} (A C Q S d : ℝ) (I : Set ℝ)
    (u v : ℝ → EuclideanSpace ℝ (Fin N) → ℝ) :
    IsNondimensionalHTSol A C Q S d I u v =
      IsTwoSpeciesRDSol (htPreyReaction A Q) (htPredatorReaction C S) d I u v := rfl

@[simp, grind =]
theorem isNondimensionalHTSol_iff {N : ℕ} {A C Q S d : ℝ} {I : Set ℝ}
    {u v : ℝ → EuclideanSpace ℝ (Fin N) → ℝ} :
    IsNondimensionalHTSol A C Q S d I u v ↔
      ∀ t ∈ I, ∀ x : EuclideanSpace ℝ (Fin N),
        DifferentiableAt ℝ (fun s ↦ u s x) t ∧ DifferentiableAt ℝ (fun s ↦ v s x) t ∧
        ContDiffAt ℝ 2 (u t) x ∧ ContDiffAt ℝ 2 (v t) x ∧
        deriv (fun s ↦ u s x) t = htPreyReaction A Q (u t x, v t x) + Δ (u t) x ∧
        deriv (fun s ↦ v s x) t = htPredatorReaction C S (u t x, v t x) + d * Δ (v t) x :=
  isTwoSpeciesRDSol_iff

/-- One-dimensional specialization of `IsNondimensionalHTSol`: on `EuclideanSpace ℝ (Fin 1)`,
the Laplacian equals the second scalar spatial derivative `u_{xx}` and `v_{xx}`. -/
theorem isNondimensionalHTSol_fin_one_eq {A C Q S d : ℝ} {I : Set ℝ}
    {u v : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ} :
    IsNondimensionalHTSol A C Q S d I u v ↔
      ∀ τ ∈ I, ∀ x : EuclideanSpace ℝ (Fin 1),
        DifferentiableAt ℝ (fun s ↦ u s x) τ ∧ DifferentiableAt ℝ (fun s ↦ v s x) τ ∧
        ContDiffAt ℝ 2 (u τ) x ∧ ContDiffAt ℝ 2 (v τ) x ∧
        deriv (fun s ↦ u s x) τ = htPreyReaction A Q (u τ x, v τ x) +
          deriv (deriv (fun r : ℝ ↦ u τ (EuclideanSpace.single 0 r))) (x 0) ∧
        deriv (fun s ↦ v s x) τ = htPredatorReaction C S (u τ x, v τ x) +
          d * deriv (deriv (fun r : ℝ ↦ v τ (EuclideanSpace.single 0 r))) (x 0) := by
  rw [isNondimensionalHTSol_iff]
  refine forall₂_congr fun τ _ ↦ forall_congr' fun x ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun hcu ↦
      and_congr_right fun hcv ↦ ?_
  rw [laplacian_euclideanSpace_fin_one_eq_deriv_deriv hcu,
    laplacian_euclideanSpace_fin_one_eq_deriv_deriv hcv]

/-- Spatially homogeneous ODE–PDE bridge for `IsNondimensionalHTSol`. -/
theorem isNondimensionalHTSol_const_space_iff {N : ℕ} {A C Q S d : ℝ} {I : Set ℝ}
    {u v : ℝ → ℝ} :
    IsNondimensionalHTSol A C Q S d I (fun t (_ : EuclideanSpace ℝ (Fin N)) ↦ u t)
      (fun t (_ : EuclideanSpace ℝ (Fin N)) ↦ v t) ↔
      ∀ t ∈ I, DifferentiableAt ℝ u t ∧ DifferentiableAt ℝ v t ∧
        deriv u t = htPreyReaction A Q (u t, v t) ∧
        deriv v t = htPredatorReaction C S (u t, v t) :=
  isTwoSpeciesRDSol_const_space_iff

/-- Constant-profile equilibrium characterization for `IsNondimensionalHTSol` on nonempty `I`. -/
theorem isNondimensionalHTSol_const_iff {N : ℕ} {A C Q S d : ℝ} {I : Set ℝ}
    (hI : I.Nonempty) {u₀ v₀ : ℝ} :
    IsNondimensionalHTSol A C Q S d I (fun _ (_ : EuclideanSpace ℝ (Fin N)) ↦ u₀)
      (fun _ (_ : EuclideanSpace ℝ (Fin N)) ↦ v₀) ↔
      htPreyReaction A Q (u₀, v₀) = 0 ∧ htPredatorReaction C S (u₀, v₀) = 0 :=
  isTwoSpeciesRDSol_const_iff hI

private lemma htDimPreyReaction_rescale {r h K q a u v : ℝ} (hr : r ≠ 0) (hK : K ≠ 0) :
    htDimPreyReaction r K q a (K * u, h * K * v) / (r * K) =
      htPreyReaction (a / K) (q * h / r) (u, v) := by
  simp only [htDimPreyReaction_mk, htPreyReaction_mk, htPreyPerCapita_mk]
  by_cases hu : K * u + a = 0
  · have hu' : u + a / K = 0 := by
      calc u + a / K = (K * u + a) / K := by field_simp [hK]
        _ = 0 := by rw [hu, zero_div]
    rw [hu, div_zero, sub_zero, hu', div_zero, sub_zero]; field_simp [hr, hK]
  · have hu' : u + a / K ≠ 0 := fun h0 ↦ hu (by
      calc K * u + a = K * (u + a / K) := by field_simp [hK]
        _ = 0 := by rw [h0, mul_zero])
    field_simp [hr, hK, hu, hu']

private lemma htDimPredatorReaction_rescale {r s h K c u v : ℝ} (hr : r ≠ 0) (hh : h ≠ 0)
    (hK : K ≠ 0) :
    htDimPredatorReaction s h c (K * u, h * K * v) / (r * h * K) =
      htPredatorReaction (c / (h * K)) (s / r) (u, v) := by
  simp only [htDimPredatorReaction_mk, htPredatorReaction_mk, htPredatorPerCapita_mk]
  by_cases hv : h * (K * u) + c = 0
  · have hv' : u + c / (h * K) = 0 := by
      calc u + c / (h * K) = (h * (K * u) + c) / (h * K) := by field_simp [hh, hK]
        _ = 0 := by rw [hv, zero_div]
    rw [hv, div_zero, sub_zero, hv', div_zero, sub_zero]; field_simp [hr, hh, hK]
  · have hv' : u + c / (h * K) ≠ 0 := fun h0 ↦ hv (by
      calc h * (K * u) + c = (h * K) * (u + c / (h * K)) := by field_simp [hh, hK]
        _ = 0 := by rw [h0, mul_zero])
    field_simp [hr, hh, hK, hv, hv']

private lemma differentiableAt_time_rescale_iff {α : ℝ} (hα : α ≠ 0) {c : ℝ} (hc : c ≠ 0)
    {f : ℝ → ℝ} {τ : ℝ} :
    DifferentiableAt ℝ (fun s ↦ f (s / α) / c) τ ↔ DifferentiableAt ℝ f (τ / α) := by
  refine ⟨fun h ↦ ?_, fun h ↦ (h.comp τ (differentiableAt_id.div_const α)).div_const c⟩
  have heq : f = fun t ↦ c * ((fun s ↦ f (s / α) / c) (α * t)) := by
    funext t
    calc f t = f ((α * t) / α) := by rw [mul_div_cancel_left₀ t hα]
      _ = c * (f ((α * t) / α) / c) := (mul_div_cancel₀ _ hc).symm
  rw [heq]; have ht : α * (τ / α) = τ := mul_div_cancel₀ τ hα
  exact (differentiableAt_const c).mul ((ht ▸ h).comp (τ / α)
    ((differentiableAt_const α).mul differentiableAt_id))

private lemma contDiffAt_space_rescale_iff {N : ℕ} {β : ℝ} (hβ : β ≠ 0) {c : ℝ} (hc : c ≠ 0)
    {g : EuclideanSpace ℝ (Fin N) → ℝ} {x : EuclideanSpace ℝ (Fin N)} :
    ContDiffAt ℝ 2 (fun y ↦ g (β • y) / c) x ↔ ContDiffAt ℝ 2 g (β • x) := by
  refine ⟨fun h ↦ ?_, fun h ↦ (h.comp x (contDiff_const_smul β).contDiffAt).div_const c⟩
  have heq : g = fun z ↦ c * ((fun y ↦ g (β • y) / c) (β⁻¹ • z)) := by
    funext z
    calc g z = g (β • (β⁻¹ • z)) := by rw [smul_smul, mul_inv_cancel₀ hβ, one_smul]
      _ = c * (g (β • (β⁻¹ • z)) / c) := (mul_div_cancel₀ _ hc).symm
  rw [heq]; have hs : β⁻¹ • (β • x) = x := by rw [smul_smul, inv_mul_cancel₀ hβ, one_smul]
  exact contDiffAt_const.mul ((hs ▸ h).comp (β • x) (contDiff_const_smul β⁻¹).contDiffAt)

private lemma deriv_time_rescale_div {r c : ℝ} (hr : r ≠ 0) (hc : c ≠ 0) {f : ℝ → ℝ} (τ : ℝ) :
    deriv (fun s ↦ f (s / r) / c) τ = deriv f (τ / r) / (r * c) := by
  rw [deriv_div_const]
  have heq : (fun s ↦ f (s / r)) = fun s ↦ f (r⁻¹ * s) := funext fun s ↦ by simp [div_eq_inv_mul]
  rw [heq, deriv_comp_mul_left r⁻¹ f τ, smul_eq_mul, inv_mul_eq_div]; field_simp [hr, hc]

private lemma laplacian_rescale_div {N : ℕ} {r D₁ c : ℝ} (hr : r ≠ 0) (hc : c ≠ 0)
    {β : ℝ} (hβ_sq : β ^ 2 = D₁ / r) {g : EuclideanSpace ℝ (Fin N) → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} (hg : ContDiffAt ℝ 2 g (β • x)) :
    Δ (fun y ↦ g (β • y) / c) x = D₁ / (r * c) * Δ g (β • x) := by
  have hcomp : (fun y ↦ g (β • y) / c) = c⁻¹ • (fun y ↦ g (β • y)) :=
    funext fun y ↦ by simp [div_eq_inv_mul]
  have hsmul := laplacian_smul (v := c⁻¹) (f := fun y ↦ g (β • y)) (x := x)
    (hg.comp x (contDiff_const_smul β).contDiffAt)
  have hdil := congrFun (TauCeti.laplacian_comp_smul_right β g) x
  rw [hcomp, hsmul, hdil, smul_eq_mul, smul_eq_mul, hβ_sq]; field_simp [hr, hc]

/-- **Exact nondimensionalization equivalence (`Q = q * h / r`) on an arbitrary time set `I`**:
under `0 < r, h, K, D₁`, `(uN, uP)` satisfies `IsDimensionalHTSol` on `I` iff the rescaled profiles
`u(τ, x) = uN(τ / r, √(D₁ / r) x) / K` and `v(τ, x) = uP(τ / r, √(D₁ / r) x) / (h * K)` satisfy
`IsNondimensionalHTSol` on `(fun t ↦ r * t) '' I` with `A = a / K`, `C = c / (h * K)`,
`Q = q * h / r`, `S = s / r`, `d = D₂ / D₁`. -/
theorem isNondimensionalHTSol_rescale_on_iff {N : ℕ} {r s h K q a c D₁ D₂ : ℝ}
    (hr : 0 < r) (hh : 0 < h) (hK : 0 < K) (hD₁ : 0 < D₁) (I : Set ℝ)
    (uN uP : ℝ → EuclideanSpace ℝ (Fin N) → ℝ) :
    IsDimensionalHTSol r s h K q a c D₁ D₂ I uN uP ↔
      IsNondimensionalHTSol (a / K) (c / (h * K)) (q * h / r) (s / r) (D₂ / D₁)
        ((fun t ↦ r * t) '' I)
        (fun τ x ↦ uN (τ / r) (Real.sqrt (D₁ / r) • x) / K)
        (fun τ x ↦ uP (τ / r) (Real.sqrt (D₁ / r) • x) / (h * K)) := by
  let β : ℝ := Real.sqrt (D₁ / r)
  have hβ_pos : 0 < β := Real.sqrt_pos.mpr (div_pos hD₁ hr)
  have hβ_sq : β ^ 2 = D₁ / r := Real.sq_sqrt (div_pos hD₁ hr).le
  have hhK : h * K ≠ 0 := mul_ne_zero hh.ne' hK.ne'
  rw [isDimensionalHTSol_iff, isNondimensionalHTSol_iff]
  have hpoint : ∀ τ : ℝ, ∀ x : EuclideanSpace ℝ (Fin N),
      (DifferentiableAt ℝ (fun t' ↦ uN t' (β • x)) (τ / r) ∧
       DifferentiableAt ℝ (fun t' ↦ uP t' (β • x)) (τ / r) ∧
       ContDiffAt ℝ 2 (uN (τ / r)) (β • x) ∧ ContDiffAt ℝ 2 (uP (τ / r)) (β • x) ∧
       deriv (fun t' ↦ uN t' (β • x)) (τ / r) =
         htDimPreyReaction r K q a (uN (τ / r) (β • x), uP (τ / r) (β • x)) +
           D₁ * Δ (uN (τ / r)) (β • x) ∧
       deriv (fun t' ↦ uP t' (β • x)) (τ / r) =
         htDimPredatorReaction s h c (uN (τ / r) (β • x), uP (τ / r) (β • x)) +
           D₂ * Δ (uP (τ / r)) (β • x)) ↔
      (DifferentiableAt ℝ (fun s' ↦ uN (s' / r) (β • x) / K) τ ∧
       DifferentiableAt ℝ (fun s' ↦ uP (s' / r) (β • x) / (h * K)) τ ∧
       ContDiffAt ℝ 2 (fun y ↦ uN (τ / r) (β • y) / K) x ∧
       ContDiffAt ℝ 2 (fun y ↦ uP (τ / r) (β • y) / (h * K)) x ∧
       deriv (fun s' ↦ uN (s' / r) (β • x) / K) τ =
         htPreyReaction (a / K) (q * h / r)
           (uN (τ / r) (β • x) / K, uP (τ / r) (β • x) / (h * K)) +
           Δ (fun y ↦ uN (τ / r) (β • y) / K) x ∧
       deriv (fun s' ↦ uP (s' / r) (β • x) / (h * K)) τ =
         htPredatorReaction (c / (h * K)) (s / r)
           (uN (τ / r) (β • x) / K, uP (τ / r) (β • x) / (h * K)) +
           (D₂ / D₁) * Δ (fun y ↦ uP (τ / r) (β • y) / (h * K)) x) := fun τ x ↦ by
    have hdt1 := differentiableAt_time_rescale_iff hr.ne' hK.ne'
      (f := fun t' ↦ uN t' (β • x)) (τ := τ)
    have hdt2 := differentiableAt_time_rescale_iff hr.ne' hhK
      (f := fun t' ↦ uP t' (β • x)) (τ := τ)
    have hcx1 := contDiffAt_space_rescale_iff hβ_pos.ne' hK.ne' (g := uN (τ / r)) (x := x)
    have hcx2 := contDiffAt_space_rescale_iff hβ_pos.ne' hhK (g := uP (τ / r)) (x := x)
    have hdu := deriv_time_rescale_div hr.ne' hK.ne' (f := fun t' ↦ uN t' (β • x)) τ
    have hdv := deriv_time_rescale_div hr.ne' hhK (f := fun t' ↦ uP t' (β • x)) τ
    have hre1 : htDimPreyReaction r K q a (uN (τ / r) (β • x), uP (τ / r) (β • x)) / (r * K) =
        htPreyReaction (a / K) (q * h / r)
          (uN (τ / r) (β • x) / K, uP (τ / r) (β • x) / (h * K)) := by
      have hrw := htDimPreyReaction_rescale (h := h) (q := q) (a := a)
        (u := uN (τ / r) (β • x) / K) (v := uP (τ / r) (β • x) / (h * K)) hr.ne' hK.ne'
      rwa [mul_div_cancel₀ _ hK.ne', mul_div_cancel₀ _ hhK] at hrw
    have hre2 : htDimPredatorReaction s h c (uN (τ / r) (β • x), uP (τ / r) (β • x)) /
        (r * h * K) = htPredatorReaction (c / (h * K)) (s / r)
          (uN (τ / r) (β • x) / K, uP (τ / r) (β • x) / (h * K)) := by
      have hrw := htDimPredatorReaction_rescale (s := s) (c := c)
        (u := uN (τ / r) (β • x) / K) (v := uP (τ / r) (β • x) / (h * K))
        hr.ne' hh.ne' hK.ne'
      rwa [mul_div_cancel₀ _ hK.ne', mul_div_cancel₀ _ hhK] at hrw
    refine ⟨?_, ?_⟩
    · rintro ⟨ht1, ht2, hc1, hc2, heq1, heq2⟩
      refine ⟨hdt1.mpr ht1, hdt2.mpr ht2, hcx1.mpr hc1, hcx2.mpr hc2, ?_, ?_⟩
      · rw [hdu, heq1, add_div, hre1, laplacian_rescale_div hr.ne' hK.ne' hβ_sq hc1]
        field_simp [hr.ne', hK.ne']
      · rw [hdv, heq2, add_div, show r * (h * K) = r * h * K by ring, hre2,
          laplacian_rescale_div hr.ne' hhK hβ_sq hc2]
        field_simp [hr.ne', hh.ne', hK.ne', hD₁.ne']
    · rintro ⟨ht1, ht2, hc1, hc2, heq1, heq2⟩
      have hc1' := hcx1.mp hc1; have hc2' := hcx2.mp hc2
      refine ⟨hdt1.mp ht1, hdt2.mp ht2, hc1', hc2', ?_, ?_⟩
      · rw [hdu, laplacian_rescale_div hr.ne' hK.ne' hβ_sq hc1', ← hre1] at heq1
        have hmul := congrArg (fun z ↦ (r * K) * z) heq1
        field_simp [hr.ne', hK.ne'] at hmul; linarith
      · rw [hdv, show r * (h * K) = r * h * K by ring,
          show Δ (fun y ↦ uP (τ / r) (β • y) / (h * K)) x =
            D₁ / (r * (h * K)) * Δ (uP (τ / r)) (β • x) from
            laplacian_rescale_div hr.ne' hhK hβ_sq hc2', ← hre2] at heq2
        have hmul := congrArg (fun z ↦ (r * h * K) * z) heq2
        field_simp [hr.ne', hh.ne', hK.ne', hD₁.ne'] at hmul; linarith
  refine ⟨fun h τ hτ x ↦ ?_, fun h t ht X ↦ ?_⟩
  · rcases hτ with ⟨t, ht, rfl⟩
    exact (hpoint (r * t) x).mp
      (by simpa only [mul_div_cancel_left₀ t hr.ne'] using h t ht (β • x))
  · have heq_t : (t * r) / r = t := mul_div_cancel_right₀ t hr.ne'
    have heq_X : β • (β⁻¹ • X) = X := by rw [smul_smul, mul_inv_cancel₀ hβ_pos.ne', one_smul]
    have hmem : t * r ∈ (fun s ↦ r * s) '' I := ⟨t, ht, mul_comm r t⟩
    simpa only [heq_t, heq_X] using (hpoint (t * r) (β⁻¹ • X)).mpr (h (t * r) hmem (β⁻¹ • X))

/-- **Exact nondimensionalization equivalence (`Q = q * h / r`) on `[0, ∞)` (`Set.Ici 0`)**:
matches the nonnegative time domain `t ≥ 0` / `τ ≥ 0` of Eq. `(2)` (`eq03` @
`DMHT_preprint.tex:70-76`). -/
theorem isNondimensionalHTSol_rescale_Ici_zero_iff {N : ℕ} {r s h K q a c D₁ D₂ : ℝ}
    (hr : 0 < r) (hh : 0 < h) (hK : 0 < K) (hD₁ : 0 < D₁)
    (uN uP : ℝ → EuclideanSpace ℝ (Fin N) → ℝ) :
    IsDimensionalHTSol r s h K q a c D₁ D₂ (Set.Ici 0) uN uP ↔
      IsNondimensionalHTSol (a / K) (c / (h * K)) (q * h / r) (s / r) (D₂ / D₁) (Set.Ici 0)
        (fun τ x ↦ uN (τ / r) (Real.sqrt (D₁ / r) • x) / K)
        (fun τ x ↦ uP (τ / r) (Real.sqrt (D₁ / r) • x) / (h * K)) := by
  have himg : (fun t ↦ r * t) '' Set.Ici 0 = Set.Ici 0 := by
    ext τ
    refine ⟨?_, fun hτ ↦ ⟨τ / r, div_nonneg hτ hr.le, mul_div_cancel₀ τ hr.ne'⟩⟩
    rintro ⟨t, ht, rfl⟩; exact mul_nonneg hr.le ht
  simpa only [himg] using isNondimensionalHTSol_rescale_on_iff
    (s := s) (q := q) (a := a) (c := c) (D₂ := D₂) hr hh hK hD₁ (Set.Ici 0) uN uP

/-- **Exact nondimensionalization equivalence (`Q = q * h / r`)**:
under `0 < r, h, K, D₁`, `(uN, uP)` satisfies `IsDimensionalHTSol` on `Set.univ`
iff the rescaled profiles `u(τ, x) = uN(τ / r, √(D₁ / r) x) / K` and
`v(τ, x) = uP(τ / r, √(D₁ / r) x) / (h * K)` satisfy `IsNondimensionalHTSol` on `Set.univ`
with `A = a / K`, `C = c / (h * K)`, `Q = q * h / r`, `S = s / r`, `d = D₂ / D₁`. -/
theorem isNondimensionalHTSol_rescale_iff {N : ℕ} {r s h K q a c D₁ D₂ : ℝ}
    (hr : 0 < r) (hh : 0 < h) (hK : 0 < K) (hD₁ : 0 < D₁)
    (uN uP : ℝ → EuclideanSpace ℝ (Fin N) → ℝ) :
    IsDimensionalHTSol r s h K q a c D₁ D₂ Set.univ uN uP ↔
      IsNondimensionalHTSol (a / K) (c / (h * K)) (q * h / r) (s / r) (D₂ / D₁) Set.univ
        (fun τ x ↦ uN (τ / r) (Real.sqrt (D₁ / r) • x) / K)
        (fun τ x ↦ uP (τ / r) (Real.sqrt (D₁ / r) • x) / (h * K)) := by
  have himg : (fun t ↦ r * t) '' Set.univ = Set.univ := by
    ext τ; exact ⟨fun _ ↦ mem_univ _, fun _ ↦ ⟨τ / r, mem_univ _, mul_div_cancel₀ τ hr.ne'⟩⟩
  simpa only [himg] using isNondimensionalHTSol_rescale_on_iff
    (s := s) (q := q) (a := a) (c := c) (D₂ := D₂) hr hh hK hD₁ Set.univ uN uP

private lemma reverse_ht_pos_of_local {T : ℝ} {y : ℝ → ℝ × ℝ}
    (hy : ODE.IsLocalForwardODESol (fun z ↦ -htVectorField (1 / 2) (1 / 2) 1 1 z)
      {z : ℝ × ℝ | -1 / 2 < z.1} (1 / 8, 1 / 8) T y) :
    ∀ t ∈ Icc 0 T, 0 < (y t).1 ∧ 0 < (y t).2 := by
  have hden : ∀ s ∈ Icc 0 T, (y s).1 + 1 / 2 ≠ 0 := fun s hs ↦ by
    linarith [show -1 / 2 < (y s).1 from hy.mem_domain hs]
  have hc1 : ContinuousOn (fun s ↦ -htPreyPerCapita (1 / 2) 1 (y s)) (Icc 0 T) :=
    ((continuousOn_const.sub (continuous_fst.comp_continuousOn hy.continuousOn)).sub
      ((continuousOn_const.mul (continuous_snd.comp_continuousOn hy.continuousOn)).div
        ((continuous_fst.comp_continuousOn hy.continuousOn).add continuousOn_const) hden)).neg
  have hc2 : ContinuousOn (fun s ↦ -htPredatorPerCapita (1 / 2) 1 (y s)) (Icc 0 T) :=
    (continuousOn_const.mul (continuousOn_const.sub
      ((continuous_snd.comp_continuousOn hy.continuousOn).div
        ((continuous_fst.comp_continuousOn hy.continuousOn).add continuousOn_const) hden))).neg
  intro t ht
  have hv1 := TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul (V := ℝ) ordConnected_Icc hc1
    (P := fun s ↦ (y s).1) (fun u hu ↦ ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
      |>.comp_hasDerivWithinAt u (hy.hasDerivWithinAt hu)).congr_deriv
      (by simp [htVectorField_fst, htPreyReaction_def, smul_eq_mul]; ring))
    ⟨le_rfl, hy.nonneg⟩ ht
  have hv2 := TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul (V := ℝ) ordConnected_Icc hc2
    (P := fun s ↦ (y s).2) (fun u hu ↦ ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
      |>.comp_hasDerivWithinAt u (hy.hasDerivWithinAt hu)).congr_deriv
      (by simp [htVectorField_snd, htPredatorReaction_def, smul_eq_mul]; ring))
    ⟨le_rfl, hy.nonneg⟩ ht
  rw [hv1, hv2, smul_eq_mul, smul_eq_mul, hy.apply_zero]
  exact ⟨mul_pos (Real.exp_pos _) (by norm_num), mul_pos (Real.exp_pos _) (by norm_num)⟩

private lemma ht_reverse_compact_trap {T : ℝ} {y : ℝ → ℝ × ℝ}
    (hy : ODE.IsLocalForwardODESol (fun z ↦ -htVectorField (1 / 2) (1 / 2) 1 1 z)
      {z : ℝ × ℝ | -1 / 2 < z.1} (1 / 8, 1 / 8) T y) :
    ∀ t ∈ Icc 0 T, y t ∈ Icc (0 : ℝ) (1 / 4) ×ˢ Icc (0 : ℝ) (1 / 4) := by
  have hy_pos := reverse_ht_pos_of_local hy
  intro t ht; by_contra hnot
  have hgt : 1 / 4 < (y t).1 ∨ 1 / 4 < (y t).2 := by
    simp only [mem_prod, mem_Icc, not_and_or, not_le] at hnot
    rcases hnot with (h1 | h1) | (h2 | h2)
    · exact False.elim (not_le_of_gt h1 (hy_pos t ht).1.le)
    · exact Or.inl h1
    · exact False.elim (not_le_of_gt h2 (hy_pos t ht).2.le)
    · exact Or.inr h2
  let B : Set ℝ := {s ∈ Icc 0 T | 1 / 4 ≤ (y s).1 ∨ 1 / 4 ≤ (y s).2}
  have hB_closed : IsClosed B := by
    rw [show B = (Icc 0 T ∩ (fun s ↦ (y s).1) ⁻¹' Ici (1 / 4)) ∪
        (Icc 0 T ∩ (fun s ↦ (y s).2) ⁻¹' Ici (1 / 4)) by
      ext s; simp only [B, mem_union, mem_inter_iff, mem_preimage, mem_Ici, mem_ofPred_eq]; tauto]
    exact ((continuous_fst.comp_continuousOn hy.continuousOn).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Ici).union
      ((continuous_snd.comp_continuousOn hy.continuousOn).preimage_isClosed_of_isClosed
        isClosed_Icc isClosed_Ici)
  have ht₁ : sInf B ∈ B := hB_closed.csInf_mem
    ⟨t, ht, hgt.elim (fun h ↦ Or.inl h.le) (fun h ↦ Or.inr h.le)⟩ ⟨0, fun _ hs ↦ hs.1.1⟩
  let t₁ := sInf B
  have ht₁_pos : 0 < t₁ := lt_of_le_of_ne ht₁.1.1 fun h0 ↦ by
    rcases ht₁.2 with h1 | h2
    · have : (1 / 4 : ℝ) ≤ (y 0).1 := h0 ▸ h1; rw [hy.apply_zero] at this; norm_num at this
    · have : (1 / 4 : ℝ) ≤ (y 0).2 := h0 ▸ h2; rw [hy.apply_zero] at this; norm_num at this
  have hsub : Icc 0 t₁ ⊆ Icc 0 T := Icc_subset_Icc_right ht₁.1.2
  have hlt_before : ∀ r ∈ Ico 0 t₁, (y r).1 ≤ 1 / 4 ∧ (y r).2 ≤ 1 / 4 := fun r hr ↦ by
    by_contra hnot'; push Not at hnot'
    have hor : 1 / 4 ≤ (y r).1 ∨ 1 / 4 ≤ (y r).2 :=
      if h1 : 1 / 4 ≤ (y r).1 then Or.inl h1 else Or.inr (hnot' (le_of_not_ge h1)).le
    exact not_le_of_gt hr.2 (csInf_le ⟨0, fun _ hz ↦ hz.1.1⟩ ⟨⟨hr.1, hr.2.le.trans ht₁.1.2⟩, hor⟩)
  have hle_t₁ : ∀ s ∈ Icc 0 t₁, (y s).1 ≤ 1 / 4 ∧ (y s).2 ≤ 1 / 4 := fun s hs ↦ by
    rcases eq_or_lt_of_le hs.2 with rfl | hslt
    · have hc := ((hy.continuousOn.mono hsub).continuousWithinAt ⟨ht₁_pos.le, le_rfl⟩).mono
        Ico_subset_Icc_self
      have : (𝓝[Ico 0 t₁] t₁).NeBot := by rw [nhdsWithin_Ico_eq_nhdsLT ht₁_pos]; infer_instance
      exact ⟨le_of_tendsto (continuous_fst.continuousAt.comp_continuousWithinAt hc)
          (eventually_nhdsWithin_of_forall fun r hr ↦ (hlt_before r hr).1),
        le_of_tendsto (continuous_snd.continuousAt.comp_continuousWithinAt hc)
          (eventually_nhdsWithin_of_forall fun r hr ↦ (hlt_before r hr).2)⟩
    · exact hlt_before s ⟨hs.1, hslt⟩
  have hanti1 : AntitoneOn (fun s ↦ (y s).1) (Icc 0 t₁) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t₁)
      ((continuous_fst.comp_continuousOn hy.continuousOn).mono hsub)
      (f' := fun s ↦ (-htVectorField (1 / 2) (1 / 2) 1 1 (y s)).1) (fun s hs ↦ ?_)
      (fun s hs ↦ ?_)
    · have hs' : s ∈ Ioo 0 t₁ := by rwa [interior_Icc] at hs
      exact (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s
        ((hy.hasDerivWithinAt (hsub (Ioo_subset_Icc_self hs'))).mono (interior_subset.trans hsub))
    · obtain ⟨hu_pos, _⟩ := hy_pos s (hsub (interior_subset hs))
      obtain ⟨hu_le, hv_le⟩ := hle_t₁ s (interior_subset hs)
      have hdiv : (y s).2 / ((y s).1 + 1 / 2) ≤ 1 / 2 :=
        (div_le_iff₀ (by linarith)).mpr (by linarith)
      have hfac : 0 ≤ (1 - (y s).1) - 1 * (y s).2 / ((y s).1 + 1 / 2) := by rw [one_mul]; linarith
      change -((y s).1 * ((1 - (y s).1) - 1 * (y s).2 / ((y s).1 + 1 / 2))) ≤ 0; nlinarith
  have hanti2 : AntitoneOn (fun s ↦ (y s).2) (Icc 0 t₁) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t₁)
      ((continuous_snd.comp_continuousOn hy.continuousOn).mono hsub)
      (f' := fun s ↦ (-htVectorField (1 / 2) (1 / 2) 1 1 (y s)).2) (fun s hs ↦ ?_)
      (fun s hs ↦ ?_)
    · have hs' : s ∈ Ioo 0 t₁ := by rwa [interior_Icc] at hs
      exact (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s
        ((hy.hasDerivWithinAt (hsub (Ioo_subset_Icc_self hs'))).mono (interior_subset.trans hsub))
    · obtain ⟨hu_pos, hv_pos⟩ := hy_pos s (hsub (interior_subset hs))
      obtain ⟨_, hv_le⟩ := hle_t₁ s (interior_subset hs)
      have hdiv : (y s).2 / ((y s).1 + 1 / 2) ≤ 1 / 2 :=
        (div_le_iff₀ (by linarith)).mpr (by linarith)
      change -((y s).2 * (1 * (1 - (y s).2 / ((y s).1 + 1 / 2)))) ≤ 0; nlinarith
  have h1 := hanti1 ⟨le_rfl, ht₁_pos.le⟩ ⟨ht₁_pos.le, le_rfl⟩ ht₁_pos.le
  have h2 := hanti2 ⟨le_rfl, ht₁_pos.le⟩ ⟨ht₁_pos.le, le_rfl⟩ ht₁_pos.le
  dsimp only at h1 h2; rw [hy.apply_zero] at h1 h2
  rcases ht₁.2 with h1' | h2' <;> linarith

private lemma exists_global_pos_ht_trajectory :
    ∃ z : ℝ → ℝ × ℝ, z 0 = (1 / 8, 1 / 8) ∧ (∀ t : ℝ, 0 < (z t).1 ∧ 0 < (z t).2) ∧
      ∀ t : ℝ, HasDerivAt z (htVectorField (1 / 2) (1 / 2) 1 1 (z t)) t := by
  let z₀ : ℝ × ℝ := (1 / 8, 1 / 8)
  obtain ⟨x, hx, _, _⟩ := existsUnique_globalForwardODESol_htVectorField
    (A := 1 / 2) (C := 1 / 2) (Q := 1) (S := 1) (z₀ := z₀)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩
  have hx_pos : ∀ t ≥ 0, (x t).1 > 0 ∧ (x t).2 > 0 := fun t ht ↦
    isPositivelyInvariant_htVectorField_htPosQuadrant (A := 1 / 2) (C := 1 / 2)
      (Q := 1) (S := 1) (by norm_num) (by norm_num) x
      (by rwa [hx.apply_zero]) (by rw [hx.apply_zero]; exact ⟨by norm_num, by norm_num⟩) t ht
  let Ω : Set (ℝ × ℝ) := {z | -1 / 2 < z.1}
  have hlip : LocallyLipschitzOn Ω (fun z ↦ -htVectorField (1 / 2) (1 / 2) 1 1 z) := by
    intro z hz; have hz' : -(1 / 2 : ℝ) < z.1 := by change -1 / 2 < z.1 at hz; linarith
    obtain ⟨K', U, hU, hK'⟩ := ((contDiffAt_htVectorField (A := 1 / 2) (C := 1 / 2)
      (Q := 1) (S := 1) hz' hz').neg.of_le le_top).exists_lipschitzOnWith
    exact ⟨K', U, nhdsWithin_le_nhds hU, hK'⟩
  obtain ⟨y, hy, _⟩ := ODE.exists_globalForwardODESol_of_compact_trap
    (isOpen_lt continuous_const continuous_fst) hlip (isCompact_Icc.prod isCompact_Icc)
    (fun z hz ↦ show -1 / 2 < z.1 by linarith [hz.1.1])
    ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩ fun _ _ _ ↦ ht_reverse_compact_trap
  let z : ℝ → ℝ × ℝ := fun t ↦ if 0 ≤ t then x t else y (-t)
  refine ⟨z, by simp [z, hx.apply_zero, z₀], fun t ↦ ?_, fun t ↦ ?_⟩
  · dsimp [z]; split_ifs with ht
    · exact hx_pos t ht
    · exact reverse_ht_pos_of_local (hy.restrict_Icc (by linarith)) (-t) ⟨by linarith, le_rfl⟩
  · rcases lt_trichotomy t 0 with ht | rfl | ht
    · have hev : z =ᶠ[𝓝 t] fun s ↦ y (-s) := by
        filter_upwards [Iio_mem_nhds ht] with s hs; simp [z, not_le_of_gt (mem_Iio.mp hs)]
      have hneg : HasDerivAt (fun s ↦ y (-s))
          (htVectorField (1 / 2) (1 / 2) 1 1 (y (-t))) t :=
        ((hy.hasDerivAt (by linarith : 0 < -t)).hasFDerivAt.comp t
          (hasDerivAt_id t).neg.hasFDerivAt).hasDerivAt.congr_deriv (by simp)
      rw [show z t = y (-t) by simp [z, not_le_of_gt ht]]; exact hneg.congr_of_eventuallyEq hev
    · have hr : HasDerivWithinAt z (htVectorField (1 / 2) (1 / 2) 1 1 z₀) (Ici 0) 0 := by
        have hx0 := hx.hasDerivWithinAt le_rfl; rw [hx.apply_zero] at hx0
        exact hx0.congr (fun s (hs : 0 ≤ s) ↦ by simp [z, hs]) (by simp [z, hx.apply_zero])
      have hl : HasDerivWithinAt z (htVectorField (1 / 2) (1 / 2) 1 1 z₀) (Iic 0) 0 := by
        have hy0 : HasDerivWithinAt y (-htVectorField (1 / 2) (1 / 2) 1 1 z₀) (Ici 0) 0 := by
          simpa only [hy.apply_zero] using hy.hasDerivWithinAt le_rfl
        have hm : HasDerivWithinAt (fun s ↦ y ((-1 : ℝ) * s))
            ((-1 : ℝ) • (-htVectorField (1 / 2) (1 / 2) 1 1 z₀)) (Iic 0) 0 := by
          rw [hasDerivWithinAt_comp_mul_left_smul_iff, mul_zero]
          refine hy0.mono fun r ⟨u, (hu : u ≤ 0), hr_eq⟩ ↦ ?_
          change 0 ≤ r; have hr_u : r = -u := by simpa using hr_eq.symm
          linarith
        exact (show HasDerivWithinAt (fun s ↦ y (-s))
            (htVectorField (1 / 2) (1 / 2) 1 1 z₀) (Iic 0) 0 by simpa using hm).congr
          (fun τ (hτ : τ ≤ 0) ↦ by
            rcases eq_or_lt_of_le hτ with rfl | hlt
            · simp [z, hx.apply_zero, hy.apply_zero, z₀]
            · simp [z, not_le_of_gt hlt]) (by simp [z, hx.apply_zero, hy.apply_zero, z₀])
      have hu := hl.union hr; rw [Iic_union_Ici, hasDerivWithinAt_univ] at hu
      rwa [show z 0 = z₀ by simp [z, hx.apply_zero]]
    · have hev : z =ᶠ[𝓝 t] x := by
        filter_upwards [Ioi_mem_nhds ht] with s hs; simp [z, le_of_lt (mem_Ioi.mp hs)]
      rw [show z t = x t by simp [z, ht.le]]; exact (hx.hasDerivAt ht).congr_of_eventuallyEq hev

/-- **Counterexample to the scaling formula `Q = q * h / (K * r)`**:
at `(r, s, h, K, q, a, c, D₁, D₂) = (1, 1, 1, 2, 1, 1, 1, 1, 5)` (satisfying all positivity
hypotheses and `a < K`), there exists a strictly positive classical solution `(uN, uP)` of
`IsDimensionalHTSol` on `EuclideanSpace ℝ (Fin 1)` whose rescaled pair `(u, v)` satisfies
`IsNondimensionalHTSol` with `Q = q * h / r` and fails `IsNondimensionalHTSol` with
`Q = q * h / (K * r)`. -/
theorem erratum_nondimensional_Q_formula :
    let r : ℝ := 1; let s : ℝ := 1; let h : ℝ := 1; let K : ℝ := 2; let q : ℝ := 1
    let a : ℝ := 1; let c : ℝ := 1; let D₁ : ℝ := 1; let D₂ : ℝ := 5
    0 < r ∧ 0 < s ∧ 0 < h ∧ 0 < K ∧ 0 < q ∧ 0 < a ∧ 0 < c ∧ 0 < D₁ ∧ 0 < D₂ ∧ a < K ∧
    ∃ uN uP : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ,
      (∀ t X, 0 < uN t X ∧ 0 < uP t X) ∧
      IsDimensionalHTSol r s h K q a c D₁ D₂ Set.univ uN uP ∧
      IsNondimensionalHTSol (a / K) (c / (h * K)) (q * h / r) (s / r) (D₂ / D₁) Set.univ
        (fun τ x ↦ uN (τ / r) (Real.sqrt (D₁ / r) • x) / K)
        (fun τ x ↦ uP (τ / r) (Real.sqrt (D₁ / r) • x) / (h * K)) ∧
      ¬ IsNondimensionalHTSol (a / K) (c / (h * K)) (q * h / (K * r)) (s / r) (D₂ / D₁) Set.univ
        (fun τ x ↦ uN (τ / r) (Real.sqrt (D₁ / r) • x) / K)
        (fun τ x ↦ uP (τ / r) (Real.sqrt (D₁ / r) • x) / (h * K)) := by
  intro r s h K q a c D₁ D₂
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  obtain ⟨z, hz0, hz_pos, hz_deriv⟩ := exists_global_pos_ht_trajectory
  let uN : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun t _ ↦ 2 * (z t).1
  let uP : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun t _ ↦ 2 * (z t).2
  have hu_eq : (fun τ x ↦ uN (τ / r) (Real.sqrt (D₁ / r) • x) / K) = fun τ _ ↦ (z τ).1 := by
    funext τ _; simp [uN, r, K]
  have hv_eq : (fun τ x ↦ uP (τ / r) (Real.sqrt (D₁ / r) • x) / (h * K)) = fun τ _ ↦ (z τ).2 := by
    funext τ _; simp [uP, r, h, K]
  have hnd : IsNondimensionalHTSol (a / K) (c / (h * K)) (q * h / r) (s / r) (D₂ / D₁) Set.univ
      (fun τ x ↦ uN (τ / r) (Real.sqrt (D₁ / r) • x) / K)
      (fun τ x ↦ uP (τ / r) (Real.sqrt (D₁ / r) • x) / (h * K)) := by
    have harith : a / K = 1 / 2 ∧ c / (h * K) = 1 / 2 ∧ q * h / r = 1 ∧ s / r = 1 := by
      norm_num [r, s, h, K, q, a, c]
    rw [hu_eq, hv_eq, harith.1, harith.2.1, harith.2.2.1, harith.2.2.2,
      isNondimensionalHTSol_const_space_iff]
    intro τ _
    have hd1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt τ (hz_deriv τ)
    have hd2 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt τ (hz_deriv τ)
    exact ⟨hd1.differentiableAt, hd2.differentiableAt, hd1.deriv, hd2.deriv⟩
  refine ⟨uN, uP, fun t _ ↦ ⟨mul_pos (by norm_num) (hz_pos t).1,
    mul_pos (by norm_num) (hz_pos t).2⟩,
    (isNondimensionalHTSol_rescale_iff (by norm_num : 0 < r) (by norm_num : 0 < h)
      (by norm_num : 0 < K) (by norm_num : 0 < D₁) uN uP).mpr hnd, hnd, ?_⟩
  intro hfalse
  have heq : a / K = 1 / 2 ∧ c / (h * K) = 1 / 2 ∧ q * h / (K * r) = 1 / 2 ∧ s / r = 1 := by
    norm_num [r, s, h, K, q, a, c]
  rw [hu_eq, hv_eq, heq.1, heq.2.1, heq.2.2.1, heq.2.2.2, isNondimensionalHTSol_const_space_iff]
    at hfalse
  obtain ⟨_, _, hdu_false, _⟩ := hfalse 0 (mem_univ 0)
  have hd1 := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 (hz_deriv 0)).deriv
  rw [hz0] at hdu_false hd1
  have hdiff := hdu_false.symm.trans hd1
  norm_num [htPreyReaction_mk, htPreyPerCapita_mk] at hdiff

end ReactionDiffusionSystems

/-! ### 2. Turing Instability at `P₂`, Non-Turing Property of `P₁`, and 2D Eigenmodes -/

section CoexistenceTuring

private lemma htP2_bounds {A C Q : ℝ} (hA : 0 < A) (hC : 0 < C) (hH1 : 0 < htH1 A Q) :
    -A < htU2 A C Q ∧ -C < htU2 A C Q := by
  have hu2 : 0 < htU2 A C Q := by
    rw [htU2_def]; linarith [Real.sqrt_nonneg (htDelta A C Q)]
  exact ⟨by linarith, by linarith⟩

/-- Explicit trace-negativity and determinant-positivity characterization for Hurwitz stability of
`P₂` when `0 < A, C`, `0 < H₁`, and `0 < Δ`. -/
theorem htP2_ode_conditions_iff {A C Q S : ℝ} (hA : 0 < A) (hC : 0 < C)
    (hH1 : 0 < htH1 A Q) (hΔ : 0 < htDelta A C Q) :
    ((htJacobian A C Q S (htP2 A C Q)).trace < 0 ∧
      0 < (htJacobian A C Q S (htP2 A C Q)).det) ↔
      ((htH1 A Q + Real.sqrt (htDelta A C Q)) * (Q - Real.sqrt (htDelta A C Q)) /
          (htH1 A Q + 2 * A + Real.sqrt (htDelta A C Q)) - S < 0 ∧
        0 < S * (htH1 A Q + Real.sqrt (htDelta A C Q)) * Real.sqrt (htDelta A C Q) /
          (htH1 A Q + 2 * A + Real.sqrt (htDelta A C Q))) := by
  obtain ⟨huA, huC⟩ := htP2_bounds (C := C) hA hC hH1
  rw [htJacobian_htP2_trace hΔ.le huA huC, htJacobian_htP2_det hΔ.le huA huC]

/-- Explicit parameter-inequality characterization of `IsTuringUnstable` at `P₂` when `0 < A, C, d`,
`0 < H₁`, and `0 < Δ`. -/
theorem htP2_turing_unstable_iff {A C Q S d : ℝ} (hA : 0 < A) (hC : 0 < C) (hd : 0 < d)
    (hH1 : 0 < htH1 A Q) (hΔ : 0 < htDelta A C Q) :
    IsTuringUnstable (htJacobian A C Q S (htP2 A C Q)) d ↔
      ((htH1 A Q + Real.sqrt (htDelta A C Q)) * (Q - Real.sqrt (htDelta A C Q)) /
          (htH1 A Q + 2 * A + Real.sqrt (htDelta A C Q)) - S < 0 ∧
        0 < S * (htH1 A Q + Real.sqrt (htDelta A C Q)) * Real.sqrt (htDelta A C Q) /
          (htH1 A Q + 2 * A + Real.sqrt (htDelta A C Q))) ∧
      (0 < d * ((htH1 A Q + Real.sqrt (htDelta A C Q)) *
            (Q - Real.sqrt (htDelta A C Q)) /
            (htH1 A Q + 2 * A + Real.sqrt (htDelta A C Q))) - S ∧
        0 < (d * ((htH1 A Q + Real.sqrt (htDelta A C Q)) *
              (Q - Real.sqrt (htDelta A C Q)) /
              (htH1 A Q + 2 * A + Real.sqrt (htDelta A C Q))) - S) ^ 2 -
          4 * d * S * (htH1 A Q + Real.sqrt (htDelta A C Q)) *
            Real.sqrt (htDelta A C Q) /
            (htH1 A Q + 2 * A + Real.sqrt (htDelta A C Q))) := by
  obtain ⟨huA, huC⟩ := htP2_bounds (C := C) hA hC hH1
  have htr := htJacobian_htP2_trace (S := S) hΔ.le huA huC
  have hdet := htJacobian_htP2_det (S := S) hΔ.le huA huC
  have h00 := htJacobian_htP2_zero_zero (S := S) hΔ.le huA
  have h11 : htJacobian A C Q S (htP2 A C Q) 1 1 = -S := by
    rw [htP2_def]; exact htJacobian_coexistence_one_one (by linarith)
  rw [isTuringUnstable_iff, htr, hdet, h00, h11]
  have heq1 : d * ((htH1 A Q + Real.sqrt (htDelta A C Q)) *
      (Q - Real.sqrt (htDelta A C Q)) /
      (htH1 A Q + 2 * A + Real.sqrt (htDelta A C Q))) + -S =
      d * ((htH1 A Q + Real.sqrt (htDelta A C Q)) *
        (Q - Real.sqrt (htDelta A C Q)) /
        (htH1 A Q + 2 * A + Real.sqrt (htDelta A C Q))) - S := by ring
  have heq2 : 4 * d * (S * (htH1 A Q + Real.sqrt (htDelta A C Q)) *
      Real.sqrt (htDelta A C Q) /
      (htH1 A Q + 2 * A + Real.sqrt (htDelta A C Q))) =
      4 * d * S * (htH1 A Q + Real.sqrt (htDelta A C Q)) *
        Real.sqrt (htDelta A C Q) /
        (htH1 A Q + 2 * A + Real.sqrt (htDelta A C Q)) := by ring
  rw [heq1, heq2]
  exact ⟨fun ⟨_, hode1, hode2, hpde1, hpde2⟩ ↦ ⟨⟨hode1, hode2⟩, hpde1, sub_pos.mpr hpde2⟩,
    fun ⟨⟨hode1, hode2⟩, hpde1, hpde2⟩ ↦ ⟨hd, hode1, hode2, hpde1, sub_pos.mp hpde2⟩⟩

/-- Two-dimensional wavenumber dispersion characterization at `P₂` with squared wavenumber
`m ^ 2 + ℓ ^ 2`. -/
theorem htP2_twoDim_dispersion_iff (A C Q S d m ℓ : ℝ) (μ : ℂ) :
    (∃ w : Fin 2 → ℂ, w ≠ 0 ∧
      IsLinearizedComplexRDSol (htJacobian A C Q S (htP2 A C Q)) d Set.univ
        (fun t x ↦ Complex.exp (μ * (t : ℂ)) *
          (Real.cos ⟪(WithLp.toLp 2 ![m, ℓ] : EuclideanSpace ℝ (Fin 2)), x⟫_ℝ : ℂ) * w 0)
        (fun t x ↦ Complex.exp (μ * (t : ℂ)) *
          (Real.cos ⟪(WithLp.toLp 2 ![m, ℓ] : EuclideanSpace ℝ (Fin 2)), x⟫_ℝ : ℂ) * w 1)) ↔
      IsDispersionRoot (htJacobian A C Q S (htP2 A C Q)) d (m ^ 2 + ℓ ^ 2) μ := by
  rw [exists_ne_zero_isLinearizedComplexRDSol_cos_mode_iff, norm_sq_fin_two]

/-- Coexistence saddle equilibrium `P₁` never admits Turing instability for any diffusivity
ratio `d : ℝ`. -/
theorem not_isTuringUnstable_htP1 {A C Q S : ℝ} (d : ℝ) (hA : 0 < A) (hC : 0 < C)
    (hS : 0 < S) (hΔ : 0 < htDelta A C Q) (hu1 : 0 < htU1 A C Q) :
    ¬ IsTuringUnstable (htJacobian A C Q S (htP1 A C Q)) d := by
  intro hT
  have hdet_pos := (isTuringUnstable_iff.mp hT).2.2.1
  have hdet_neg := (not_isLyapunovStable_htVectorField_htP1 hA hC hS hΔ hu1).1
  linarith

private lemma htP2_j00_bounds {A Q s lo hi : ℝ} (hA : 0 < A) (hH1 : 0 < htH1 A Q)
    (hlo_nn : 0 ≤ lo) (hlo : lo < s) (hhi : s < hi) (hhi_Q : hi ≤ Q) :
    (htH1 A Q + lo) * (Q - hi) / (htH1 A Q + 2 * A + hi) <
      (htH1 A Q + s) * (Q - s) / (htH1 A Q + 2 * A + s) ∧
    (htH1 A Q + s) * (Q - s) / (htH1 A Q + 2 * A + s) <
      (htH1 A Q + hi) * (Q - lo) / (htH1 A Q + 2 * A + lo) := by
  have hD_lo : 0 < htH1 A Q + 2 * A + lo := by linarith
  have hD_s : 0 < htH1 A Q + 2 * A + s := by linarith
  have hnum_lo : (htH1 A Q + lo) * (Q - hi) ≤ (htH1 A Q + s) * (Q - s) := by
    have h1 : 0 ≤ (htH1 A Q + lo) * (hi - s) := by nlinarith
    have h2 : 0 ≤ (s - lo) * (Q - s) := by nlinarith
    linarith
  have hnum_hi : (htH1 A Q + s) * (Q - s) ≤ (htH1 A Q + hi) * (Q - lo) := by
    have h1 : 0 ≤ (htH1 A Q + s) * (s - lo) := by nlinarith
    have h2 : 0 ≤ (hi - s) * (Q - lo) := by nlinarith
    linarith
  refine ⟨?_, ?_⟩
  · rcases eq_or_lt_of_le (by linarith : (0 : ℝ) ≤ Q - hi) with h0 | hpos
    · rw [show (htH1 A Q + lo) * (Q - hi) = 0 by nlinarith, zero_div]
      exact div_pos (by nlinarith) hD_s
    · exact (div_lt_div_of_pos_left (by nlinarith) hD_s (by linarith)).trans_le
        (div_le_div_of_nonneg_right hnum_lo hD_s.le)
  · exact (div_le_div_of_nonneg_right hnum_hi hD_s.le).trans_lt
      (div_lt_div_of_pos_left (by nlinarith) hD_lo (by linarith))

private lemma htP2_det_bounds {A Q S s lo hi : ℝ} (hA : 0 < A) (hS : 0 < S)
    (hH1 : 0 < htH1 A Q) (hlo_nn : 0 ≤ lo) (hlo : lo < s) (hhi : s < hi) :
    S * (htH1 A Q + lo) * lo / (htH1 A Q + 2 * A + hi) <
      S * (htH1 A Q + s) * s / (htH1 A Q + 2 * A + s) ∧
    S * (htH1 A Q + s) * s / (htH1 A Q + 2 * A + s) <
      S * (htH1 A Q + hi) * hi / (htH1 A Q + 2 * A + lo) := by
  have hD_lo : 0 < htH1 A Q + 2 * A + lo := by linarith
  have hD_s : 0 < htH1 A Q + 2 * A + s := by linarith
  have hs_pos : 0 < s := hlo_nn.trans_lt hlo
  have hhi_pos : 0 < hi := hs_pos.trans hhi
  have hHs : 0 < htH1 A Q + s := by linarith
  have hHhi : 0 < htH1 A Q + hi := by linarith
  have hnum_lo : S * (htH1 A Q + lo) * lo < S * (htH1 A Q + s) * s := by
    have h1 : (htH1 A Q + lo) * lo < (htH1 A Q + s) * s := by nlinarith
    nlinarith
  have hnum_hi : S * (htH1 A Q + s) * s < S * (htH1 A Q + hi) * hi := by
    have h1 : (htH1 A Q + s) * s < (htH1 A Q + hi) * hi := by nlinarith
    nlinarith
  refine ⟨?_, ?_⟩
  · rcases eq_or_lt_of_le hlo_nn with rfl | hlo_pos
    · simp only [mul_zero, zero_div]; exact div_pos (mul_pos (mul_pos hS hHs) hs_pos) hD_s
    · have hHlo : 0 < htH1 A Q + lo := by linarith
      exact (div_lt_div_of_pos_left (mul_pos (mul_pos hS hHlo) hlo_pos) hD_s (by linarith)).trans
        (div_lt_div_of_pos_right hnum_lo hD_s)
  · exact (div_lt_div_of_pos_right hnum_hi hD_s).trans
      (div_lt_div_of_pos_left (mul_pos (mul_pos hS hHhi) hhi_pos) hD_lo (by linarith))

private lemma htP2_base_numeric {Q S lo hi jlo jhi dlo dhi : ℝ}
    (hS : 0 < S) (hH1 : 0 < 1 - (3 / 20 : ℝ) - Q) (hlo_nn : 0 ≤ lo)
    (hlo_sq : lo ^ 2 < (1 - (3 / 20 : ℝ) - Q) ^ 2 + 4 * ((3 / 20 : ℝ) - (7 / 25) * Q))
    (hhi_nn : 0 ≤ hi)
    (hhi_sq : (1 - (3 / 20 : ℝ) - Q) ^ 2 + 4 * ((3 / 20 : ℝ) - (7 / 25) * Q) < hi ^ 2)
    (hhi_Q : hi ≤ Q)
    (hjlo : jlo < (1 - 3 / 20 - Q + lo) * (Q - hi) / (1 + 3 / 20 - Q + hi))
    (hjhi : (1 - 3 / 20 - Q + hi) * (Q - lo) / (1 + 3 / 20 - Q + lo) < jhi)
    (hdlo : dlo < S * (1 - 3 / 20 - Q + lo) * lo / (1 + 3 / 20 - Q + hi))
    (hdhi : S * (1 - 3 / 20 - Q + hi) * hi / (1 + 3 / 20 - Q + lo) < dhi) :
    0 < htH1 (3 / 20) Q ∧ 0 < htDelta (3 / 20) (7 / 25) Q ∧
    lo < Real.sqrt (htDelta (3 / 20) (7 / 25) Q) ∧
    jlo < htJacobian (3 / 20) (7 / 25) Q S (htP2 (3 / 20) (7 / 25) Q) 0 0 ∧
    htJacobian (3 / 20) (7 / 25) Q S (htP2 (3 / 20) (7 / 25) Q) 0 0 < jhi ∧
    dlo < (htJacobian (3 / 20) (7 / 25) Q S (htP2 (3 / 20) (7 / 25) Q)).det ∧
    (htJacobian (3 / 20) (7 / 25) Q S (htP2 (3 / 20) (7 / 25) Q)).det < dhi ∧
    htJacobian (3 / 20) (7 / 25) Q S (htP2 (3 / 20) (7 / 25) Q) 1 1 = -S ∧
    (htJacobian (3 / 20) (7 / 25) Q S (htP2 (3 / 20) (7 / 25) Q)).trace =
      htJacobian (3 / 20) (7 / 25) Q S (htP2 (3 / 20) (7 / 25) Q) 0 0 - S := by
  have hH1' : 0 < htH1 (3 / 20) Q := by rwa [htH1_def]
  have hΔ_eq : htDelta (3 / 20) (7 / 25) Q =
      (1 - (3 / 20 : ℝ) - Q) ^ 2 + 4 * ((3 / 20 : ℝ) - (7 / 25) * Q) := by
    rw [htDelta_def, htH1_def, htH2_def]
  have hΔ' : 0 < htDelta (3 / 20) (7 / 25) Q := (sq_nonneg lo).trans_lt (hΔ_eq ▸ hlo_sq)
  have hs_lo : lo < Real.sqrt (htDelta (3 / 20) (7 / 25) Q) :=
    (Real.sqrt_sq hlo_nn).symm.trans_lt (Real.sqrt_lt_sqrt (sq_nonneg lo) (hΔ_eq ▸ hlo_sq))
  have hs_hi : Real.sqrt (htDelta (3 / 20) (7 / 25) Q) < hi :=
    (Real.sqrt_lt_sqrt hΔ'.le (hΔ_eq ▸ hhi_sq)).trans_eq (Real.sqrt_sq hhi_nn)
  obtain ⟨huA, huC⟩ := htP2_bounds (C := 7 / 25) (by norm_num : (0 : ℝ) < 3 / 20)
    (by norm_num : (0 : ℝ) < 7 / 25) hH1'
  obtain ⟨hj1, hj2⟩ := htP2_j00_bounds (by norm_num : (0 : ℝ) < 3 / 20) hH1' hlo_nn hs_lo hs_hi
    hhi_Q
  obtain ⟨hd1, hd2⟩ := htP2_det_bounds (by norm_num : (0 : ℝ) < 3 / 20) hS hH1' hlo_nn hs_lo hs_hi
  rw [show htH1 (3 / 20) Q + 2 * (3 / 20) + hi = 1 + 3 / 20 - Q + hi by
    rw [htH1_def]; ring, htH1_def] at hj1 hd1
  rw [show htH1 (3 / 20) Q + 2 * (3 / 20) + lo = 1 + 3 / 20 - Q + lo by
    rw [htH1_def]; ring, htH1_def] at hj2 hd2
  have h00_eq := htJacobian_htP2_zero_zero (A := 3 / 20) (C := 7 / 25) (Q := Q) (S := S)
    hΔ'.le huA
  have hdet_eq := htJacobian_htP2_det (A := 3 / 20) (C := 7 / 25) (Q := Q) (S := S)
    hΔ'.le huA huC
  have htr_eq := htJacobian_htP2_trace (A := 3 / 20) (C := 7 / 25) (Q := Q) (S := S)
    hΔ'.le huA huC
  have h11 : htJacobian (3 / 20) (7 / 25) Q S (htP2 (3 / 20) (7 / 25) Q) 1 1 = -S := by
    rw [htP2_def]; exact htJacobian_coexistence_one_one (by linarith)
  exact ⟨hH1', hΔ', hs_lo, hjlo.trans (h00_eq.symm ▸ hj1), (h00_eq.symm ▸ hj2).trans hjhi,
    hdlo.trans (hdet_eq.symm ▸ hd1), (hdet_eq.symm ▸ hd2).trans hdhi,
    h11, htr_eq.trans (by rw [h00_eq])⟩

private lemma htP1_P2_mem_box {A C Q : ℝ} (hA : 0 < A) (hC : 0 < C) (hQ : 0 < Q)
    (hH1 : 0 < htH1 A Q) (hH2 : htH2 A C Q < 0) (hΔ : 0 < htDelta A C Q) :
    0 < htU2 A C Q ∧ htP1 A C Q ∈ htAttractingBox C ∧
      htP2 A C Q ∈ htAttractingBox C := by
  have hu1_pos : 0 < htU1 A C Q :=
    ((htDelta_pos_and_htU1_pos_iff A C Q).mpr ⟨hH1, hH2, hΔ⟩).2
  have hu2_pos : 0 < htU2 A C Q := hu1_pos.trans_le (htU1_le_htU2 A C Q)
  refine ⟨hu2_pos, ?_, ?_⟩
  · rw [htP1_def]
    exact (lt_one_and_mem_htAttractingBox_of_coexistence_root hA hC hQ hu1_pos.le
      ((htCoexistence_quad_eq_zero_iff A C Q (htU1 A C Q)).mpr ⟨hΔ.le, Or.inl rfl⟩)).2
  · rw [htP2_def]
    exact (lt_one_and_mem_htAttractingBox_of_coexistence_root hA hC hQ hu2_pos.le
      ((htCoexistence_quad_eq_zero_iff A C Q (htU2 A C Q)).mpr ⟨hΔ.le, Or.inr rfl⟩)).2

/-- **Joint intended-domain Turing instability witness**: at
`(A, C, d, Q, S) = (3 / 20, 7 / 25, 5, 23 / 40, 13 / 50)`, all ecological parameter bounds hold,
`P₁, P₂ ∈ Φ`, `P₂` is locally asymptotically stable in the ODE and Turing unstable for `d = 5`,
`√(3 / 40)` lies in the unstable wavenumber band `(k₁, k₂)`, and exponentially growing classical
cosine modes exist on both `EuclideanSpace ℝ (Fin 1)` and `EuclideanSpace ℝ (Fin 2)`. -/
theorem htP2_region_ii_turing_witness :
    let A : ℝ := 3 / 20; let C : ℝ := 7 / 25; let d : ℝ := 5
    let Q : ℝ := 23 / 40; let S : ℝ := 13 / 50
    (0 < A ∧ A < 1 ∧ 0 < C ∧ 0 < Q ∧ 0 < S ∧ 0 < d) ∧
    (0 < htH1 A Q ∧ htH2 A C Q < 0 ∧ 0 < htDelta A C Q) ∧
    (htP1 A C Q ∈ htAttractingBox C ∧ htP2 A C Q ∈ htAttractingBox C) ∧
    ODE.IsLocallyAsymptoticallyStable (htVectorField A C Q S) (htP2 A C Q) ∧
    IsTuringUnstable (htJacobian A C Q S (htP2 A C Q)) d ∧
    (Real.sqrt (3 / 40) ∈ Set.Ioo
        (turingK1 (htJacobian A C Q S (htP2 A C Q)) d)
        (turingK2 (htJacobian A C Q S (htP2 A C Q)) d) ∧
      (∃ Ψ₁ Ψ₂ : ℝ → EuclideanSpace ℝ (Fin 1) → ℂ,
        IsLinearizedComplexRDSol (htJacobian A C Q S (htP2 A C Q)) d Set.univ Ψ₁ Ψ₂ ∧
        Tendsto (fun t ↦ ‖(Ψ₁ t 0, Ψ₂ t 0)‖) atTop atTop) ∧
      (∃ Φ₁ Φ₂ : ℝ → EuclideanSpace ℝ (Fin 2) → ℂ,
        IsLinearizedComplexRDSol (htJacobian A C Q S (htP2 A C Q)) d Set.univ Φ₁ Φ₂ ∧
        Tendsto (fun t ↦ ‖(Φ₁ t 0, Φ₂ t 0)‖) atTop atTop)) := by
  intro A C d Q S
  have hH2 : htH2 A C Q < 0 := by norm_num [htH2_def, A, C, Q]
  obtain ⟨hH1_pos, hΔ_pos, _, h00_lo, h00_hi, hdet_lo, hdet_hi, h11, htr_eq⟩ :=
    htP2_base_numeric (Q := 23 / 40) (S := 13 / 50) (lo := 17 / 100) (hi := 9 / 50)
      (jlo := 2328 / 10000) (jhi := 2474 / 10000) (dlo := 2605 / 100000) (dhi := 2859 / 100000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hu2_pos, hP1_mem, hP2_mem⟩ := htP1_P2_mem_box (by norm_num : 0 < A)
    (by norm_num : 0 < C) (by norm_num : 0 < Q) hH1_pos hH2 hΔ_pos
  set j00 := htJacobian A C Q S (htP2 A C Q) 0 0
  set jdet := (htJacobian A C Q S (htP2 A C Q)).det
  have hS_val : S = 13 / 50 := rfl; have hd_val : d = 5 := rfl
  have hT : IsTuringUnstable (htJacobian A C Q S (htP2 A C Q)) d := by
    rw [isTuringUnstable_iff, h11, htr_eq]
    refine ⟨by linarith, by linarith, by linarith, by linarith, ?_⟩
    have hblin : (904 : ℝ) / 1000 < d * j00 + -S := by linarith
    nlinarith
  have hstab : ODE.IsLocallyAsymptoticallyStable (htVectorField A C Q S) (htP2 A C Q) := by
    obtain ⟨huA, _⟩ := htP2_bounds (C := C) (by norm_num : 0 < A) (by norm_num : 0 < C) hH1_pos
    refine isLocallyAsymptoticallyStable_htVectorField_htP2 (by norm_num) (by norm_num)
      (by norm_num) hΔ_pos hu2_pos ?_
    rw [← htJacobian_htP2_zero_zero (S := S) hΔ_pos.le huA]; linarith
  have hband : Real.sqrt (3 / 40) ∈ Set.Ioo
      (turingK1 (htJacobian A C Q S (htP2 A C Q)) d)
      (turingK2 (htJacobian A C Q S (htP2 A C Q)) d) := by
    rw [← dispersionBeta_sq_neg_iff_mem_Ioo_turingK hT (Real.sqrt_nonneg _),
      Real.sq_sqrt (by norm_num), dispersionBeta_def, h11]
    change d * (3 / 40) ^ 2 - (d * j00 + -S) * (3 / 40) + jdet < 0; nlinarith
  exact ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩,
    ⟨hH1_pos, hH2, hΔ_pos⟩, ⟨hP1_mem, hP2_mem⟩, hstab, hT,
    ⟨hband, hT.exists_isLinearizedComplexRDSol_tendsto_atTop (N := 1),
      hT.exists_isLinearizedComplexRDSol_tendsto_atTop (N := 2)⟩⟩

end CoexistenceTuring

/-! ### 3. Dispersion Growth-Rate Supremum Bounds and Parameter Regime Witnesses -/

section DispersionRegimes

/-- Temporal growth-rate baseline `λ₀ = Re(λ_+(0))` at `P₂`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def htLambda0 (A C Q S d : ℝ) : ℝ :=
  (dispersionRootPlus (htJacobian A C Q S (htP2 A C Q)) d 0).re

theorem htLambda0_def (A C Q S d : ℝ) :
    htLambda0 A C Q S d =
      (dispersionRootPlus (htJacobian A C Q S (htP2 A C Q)) d 0).re := rfl

/-- `htLambda0 A C Q S d` is independent of the diffusivity ratio `d`. -/
theorem htLambda0_indep_d (A C Q S d : ℝ) : htLambda0 A C Q S d = htLambda0 A C Q S 0 := by
  simp [htLambda0_def, dispersionRootPlus_re]

private lemma dispersionRootPlus_re_le_bound (M : Matrix (Fin 2) (Fin 2) ℝ) {d : ℝ} (hd : 0 < d)
    (k : ℝ) :
    (dispersionRootPlus M d (k ^ 2)).re ≤
      max (M 0 0) (M 1 1) + Real.sqrt (max (4 * M 0 1 * M 1 0) 0) / 2 := by
  rw [dispersionRootPlus_re, dispersionDisc_def, dispersionAlpha_def, dispersionBeta_def,
    Matrix.trace_fin_two, Matrix.det_fin_two]
  set x : ℝ := M 0 0 - k ^ 2; set y : ℝ := M 1 1 - d * k ^ 2
  set C : ℝ := max (4 * M 0 1 * M 1 0) 0
  have hα : M 0 0 + M 1 1 - k ^ 2 * (1 + d) = x + y := by dsimp [x, y]; ring
  have hdisc : (x + y) ^ 2 -
      4 * (d * (k ^ 2) ^ 2 - (d * M 0 0 + M 1 1) * k ^ 2 + (M 0 0 * M 1 1 - M 0 1 * M 1 0)) =
      (x - y) ^ 2 + 4 * M 0 1 * M 1 0 := by dsimp [x, y]; ring
  rw [hα, hdisc]
  have hmax : max ((x - y) ^ 2 + 4 * M 0 1 * M 1 0) 0 ≤ (|x - y| + Real.sqrt C) ^ 2 := by
    refine max_le ?_ (sq_nonneg _)
    have h4 : 4 * M 0 1 * M 1 0 ≤ C := le_max_left _ _
    have hsqC : Real.sqrt C ^ 2 = C := Real.sq_sqrt (le_max_right _ _)
    nlinarith [sq_abs (x - y), abs_nonneg (x - y), Real.sqrt_nonneg C]
  have hsqrt : Real.sqrt (max ((x - y) ^ 2 + 4 * M 0 1 * M 1 0) 0) ≤ |x - y| + Real.sqrt C :=
    (Real.sqrt_le_sqrt hmax).trans_eq
      (Real.sqrt_sq (add_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)))
  have hmax_xy : x + y + |x - y| = 2 * max x y := by
    rcases le_total x y with hxy | hyx
    · rw [abs_of_nonpos (sub_nonpos.mpr hxy), max_eq_right hxy]; ring
    · rw [abs_of_nonneg (sub_nonneg.mpr hyx), max_eq_left hyx]; ring
  have hxy_le : max x y ≤ max (M 0 0) (M 1 1) := max_le_max
    (by dsimp [x]; linarith [sq_nonneg k]) (by dsimp [y]; linarith [mul_nonneg hd.le (sq_nonneg k)])
  linarith

/-- **Dispersion supremum lower bound (`sup_k Re(λ_+(k²)) ≥ Re(λ_+(0))`)**: for any
`M : Matrix (Fin 2) (Fin 2) ℝ` and `0 < d`, `k ↦ (dispersionRootPlus M d (k ^ 2)).re` is bounded
above on `Set.univ` and `Set.Ici 0`, satisfies
`(dispersionRootPlus M d 0).re ≤ ⨆ k : ℝ, (dispersionRootPlus M d (k ^ 2)).re` and
`(dispersionRootPlus M d 0).re ≤ sSup ((fun k : ℝ ↦ (dispersionRootPlus M d (k ^ 2)).re) '' Ici 0)`,
and therefore `0 < (dispersionRootPlus M d 0).re` together with `sSup ... < 0` is impossible. -/
theorem erratum_table2_sup_dispersionRe_ge_lambda0 (M : Matrix (Fin 2) (Fin 2) ℝ) {d : ℝ}
    (hd : 0 < d) :
    BddAbove (range fun k : ℝ ↦ (dispersionRootPlus M d (k ^ 2)).re) ∧
    ((fun k : ℝ ↦ (dispersionRootPlus M d (k ^ 2)).re) '' Ici 0).Nonempty ∧
    BddAbove ((fun k : ℝ ↦ (dispersionRootPlus M d (k ^ 2)).re) '' Ici 0) ∧
    (dispersionRootPlus M d 0).re ≤ ⨆ k : ℝ, (dispersionRootPlus M d (k ^ 2)).re ∧
    (dispersionRootPlus M d 0).re ≤
      sSup ((fun k : ℝ ↦ (dispersionRootPlus M d (k ^ 2)).re) '' Ici 0) ∧
    ¬ (0 < (dispersionRootPlus M d 0).re ∧
        sSup ((fun k : ℝ ↦ (dispersionRootPlus M d (k ^ 2)).re) '' Ici 0) < 0) := by
  let B : ℝ := max (M 0 0) (M 1 1) + Real.sqrt (max (4 * M 0 1 * M 1 0) 0) / 2
  have hbdd_univ : BddAbove (range fun k : ℝ ↦ (dispersionRootPlus M d (k ^ 2)).re) :=
    ⟨B, fun _ ⟨k, hk⟩ ↦ hk ▸ dispersionRootPlus_re_le_bound M hd k⟩
  have hne_ici : ((fun k : ℝ ↦ (dispersionRootPlus M d (k ^ 2)).re) '' Ici 0).Nonempty :=
    ⟨(dispersionRootPlus M d ((0 : ℝ) ^ 2)).re, 0, mem_Ici.mpr le_rfl, rfl⟩
  have hbdd_ici : BddAbove ((fun k : ℝ ↦ (dispersionRootPlus M d (k ^ 2)).re) '' Ici 0) :=
    ⟨B, fun _ ⟨k, _, hk⟩ ↦ hk ▸ dispersionRootPlus_re_le_bound M hd k⟩
  have hle_univ : (dispersionRootPlus M d 0).re ≤
      ⨆ k : ℝ, (dispersionRootPlus M d (k ^ 2)).re := by
    simpa only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] using
      le_ciSup hbdd_univ 0
  have hle_ici : (dispersionRootPlus M d 0).re ≤
      sSup ((fun k : ℝ ↦ (dispersionRootPlus M d (k ^ 2)).re) '' Ici 0) :=
    le_csSup hbdd_ici ⟨0, mem_Ici.mpr le_rfl, by simp⟩
  exact ⟨hbdd_univ, hne_ici, hbdd_ici, hle_univ, hle_ici, fun ⟨hpos, hneg⟩ ↦ by linarith⟩

private lemma dispersionRootPlus_re_neg_of_alpha_neg_beta_pos {M : Matrix (Fin 2) (Fin 2) ℝ}
    {d κ : ℝ} (hα : dispersionAlpha M d κ < 0) (hβ : 0 < dispersionBeta M d κ) :
    (dispersionRootPlus M d κ).re < 0 := by
  rw [dispersionRootPlus_re, dispersionDisc_def]
  set α := dispersionAlpha M d κ; set β := dispersionBeta M d κ
  rcases le_or_gt (α ^ 2 - 4 * β) 0 with hdisc | hdisc
  · rw [max_eq_right hdisc, Real.sqrt_zero, add_zero]; linarith
  · rw [max_eq_left hdisc.le]
    have hlt : Real.sqrt (α ^ 2 - 4 * β) < -α :=
      (Real.sqrt_lt_sqrt hdisc.le (by linarith)).trans_eq
        ((Real.sqrt_sq_eq_abs α).trans (abs_of_neg hα))
    linarith

private lemma dispersionRootPlus_re_pos_of_alpha_pos {M : Matrix (Fin 2) (Fin 2) ℝ}
    {d : ℝ} (hα : 0 < dispersionAlpha M d 0) :
    0 < (dispersionRootPlus M d 0).re := by
  rw [dispersionRootPlus_re]; linarith [Real.sqrt_nonneg (max (dispersionDisc M d 0) 0)]

private lemma dispersionBeta_pos_of_min_pos {M : Matrix (Fin 2) (Fin 2) ℝ} {d S B : ℝ}
    (hd : 0 < d) (h11 : M 1 1 = -S) (hlin_lo : -B ≤ d * M 0 0 - S)
    (hlin_hi : d * M 0 0 - S ≤ B) (hmin : B ^ 2 / (4 * d) < M.det) (κ : ℝ) :
    0 < dispersionBeta M d κ := by
  have hge := dispersionBeta_ge_min (M := M) hd κ
  rw [dispersionBeta_at_min hd, h11] at hge
  have hsq : (d * M 0 0 + -S) ^ 2 ≤ B ^ 2 := by
    simpa [sq_abs, sub_eq_add_neg] using
      pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨hlin_lo, hlin_hi⟩) 2
  have hdiv : (d * M 0 0 + -S) ^ 2 / (4 * d) ≤ B ^ 2 / (4 * d) :=
    div_le_div_of_nonneg_right hsq (by positivity)
  linarith

private lemma htP1_notMem_box_of_lt {A C Q lo : ℝ} (hH1 : htH1 A Q ≤ lo)
    (hs_lo : lo < Real.sqrt (htDelta A C Q)) : htP1 A C Q ∉ htAttractingBox C := by
  have hu1_neg : htU1 A C Q < 0 := by rw [htU1_def]; linarith
  intro hmem; rw [mem_htAttractingBox_iff, htP1_fst] at hmem; linarith

/-- All-wavenumber decay witness at `(A, C, d) = (3 / 20, 7 / 25, 5)`: for
`(Q, S) = (11 / 20, 27 / 100)`, `P₁ ∈ Φ`, `λ₀ < 0`, and `Re(λ_+(k²)) < 0` for all `k : ℝ`; for
`(Q, S) = (1 / 2, 27 / 100)`, `P₁ ∉ Φ`, `λ₀ < 0`, and `Re(λ_+(k²)) < 0` for all `k : ℝ`. -/
theorem htTable2_region_i_witness :
    let A : ℝ := 3 / 20; let C : ℝ := 7 / 25; let d : ℝ := 5
    let Q₁ : ℝ := 11 / 20; let S : ℝ := 27 / 100; let Q₀ : ℝ := 1 / 2
    (htP1 A C Q₁ ∈ htAttractingBox C ∧
      htLambda0 A C Q₁ S d < 0 ∧
      ∀ k : ℝ, (dispersionRootPlus (htJacobian A C Q₁ S (htP2 A C Q₁)) d (k ^ 2)).re < 0) ∧
    (htP1 A C Q₀ ∉ htAttractingBox C ∧
      htLambda0 A C Q₀ S d < 0 ∧
      ∀ k : ℝ,
        (dispersionRootPlus (htJacobian A C Q₀ S (htP2 A C Q₀)) d (k ^ 2)).re < 0) := by
  intro A C d Q₁ S Q₀
  have hS_val : S = 27 / 100 := rfl; have hd_val : d = 5 := rfl
  have hcase1 : htP1 A C Q₁ ∈ htAttractingBox C ∧ htLambda0 A C Q₁ S d < 0 ∧
      ∀ k : ℝ, (dispersionRootPlus (htJacobian A C Q₁ S (htP2 A C Q₁)) d (k ^ 2)).re <
        0 := by
    obtain ⟨hH1_pos, hΔ_pos, _, h00_lo, h00_hi, hdet_lo, _, h11, htr_eq⟩ :=
      htP2_base_numeric (Q := 11 / 20) (S := 27 / 100) (lo := 27 / 100) (hi := 7 / 25)
        (jlo := 1748 / 10000) (jhi := 1867 / 10000) (dlo := 4721 / 100000) (dhi := 1)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    obtain ⟨_, hP1_mem, _⟩ := htP1_P2_mem_box (by norm_num : 0 < A) (by norm_num : 0 < C)
      (by norm_num : 0 < Q₁) hH1_pos (by norm_num [htH2_def, A, C, Q₁]) hΔ_pos
    set j00 := htJacobian A C Q₁ S (htP2 A C Q₁) 0 0
    set jdet := (htJacobian A C Q₁ S (htP2 A C Q₁)).det
    have hall : ∀ k : ℝ, (dispersionRootPlus
        (htJacobian A C Q₁ S (htP2 A C Q₁)) d (k ^ 2)).re < 0 := fun k ↦
      dispersionRootPlus_re_neg_of_alpha_neg_beta_pos
        (by rw [dispersionAlpha_def, htr_eq]; nlinarith [sq_nonneg k])
        (dispersionBeta_pos_of_min_pos (B := 67 / 100) (by linarith) h11
          (by linarith) (by linarith) (by rw [hd_val]; linarith) (k ^ 2))
    exact ⟨hP1_mem,
      by simpa only [htLambda0_def, show (0 : ℝ) ^ 2 = 0 by norm_num] using hall 0, hall⟩
  have hcase0 : htP1 A C Q₀ ∉ htAttractingBox C ∧ htLambda0 A C Q₀ S d < 0 ∧
      ∀ k : ℝ, (dispersionRootPlus (htJacobian A C Q₀ S (htP2 A C Q₀)) d (k ^ 2)).re <
        0 := by
    obtain ⟨_, _, hs_lo, h00_lo, h00_hi, hdet_lo, _, h11, htr_eq⟩ :=
      htP2_base_numeric (Q := 1 / 2) (S := 27 / 100) (lo := 2 / 5) (hi := 41 / 100)
        (jlo := 63 / 1000) (jhi := 73 / 1000) (dlo := 764 / 10000) (dhi := 1)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hP1_out := htP1_notMem_box_of_lt (by norm_num [htH1_def, A, Q₀]) hs_lo
    set j00 := htJacobian A C Q₀ S (htP2 A C Q₀) 0 0
    set jdet := (htJacobian A C Q₀ S (htP2 A C Q₀)).det
    have hall : ∀ k : ℝ, (dispersionRootPlus
        (htJacobian A C Q₀ S (htP2 A C Q₀)) d (k ^ 2)).re < 0 := fun k ↦
      dispersionRootPlus_re_neg_of_alpha_neg_beta_pos
        (by rw [dispersionAlpha_def, htr_eq]; nlinarith [sq_nonneg k])
        (dispersionBeta_pos_of_min_pos (B := 1 / 10) (by linarith) h11
          (by linarith) (by linarith) (by rw [hd_val]; linarith) (k ^ 2))
    exact ⟨hP1_out,
      by simpa only [htLambda0_def, show (0 : ℝ) ^ 2 = 0 by norm_num] using hall 0, hall⟩
  exact ⟨hcase1, hcase0⟩

/-- Temporal-and-diffusive instability witness at `(A, C, d, Q, S) = (3 / 20, 7 / 25, 5, 23 / 40,
47 / 200)`: `P₁ ∈ Φ`, `0 < λ₀`, and some `k > 0` satisfies `dispersionBeta < 0`. -/
theorem htTable2_region_iii_witness :
    let A : ℝ := 3 / 20; let C : ℝ := 7 / 25; let d : ℝ := 5
    let Q : ℝ := 23 / 40; let S : ℝ := 47 / 200
    htP1 A C Q ∈ htAttractingBox C ∧ 0 < htLambda0 A C Q S d ∧
      ∃ k > 0, dispersionBeta (htJacobian A C Q S (htP2 A C Q)) d (k ^ 2) < 0 := by
  intro A C d Q S
  have hS_val : S = 47 / 200 := rfl; have hd_val : d = 5 := rfl
  obtain ⟨hH1_pos, hΔ_pos, _, h00_lo, _, _, hdet_hi, h11, htr_eq⟩ :=
    htP2_base_numeric (Q := 23 / 40) (S := 47 / 200) (lo := 889 / 5000) (hi := 89 / 500)
      (jlo := 2387 / 10000) (jhi := 1) (dlo := 0) (dhi := 252 / 10000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨_, hP1_mem, _⟩ := htP1_P2_mem_box (by norm_num : 0 < A) (by norm_num : 0 < C)
    (by norm_num : 0 < Q) hH1_pos (by norm_num [htH2_def, A, C, Q]) hΔ_pos
  set j00 := htJacobian A C Q S (htP2 A C Q) 0 0
  set jdet := (htJacobian A C Q S (htP2 A C Q)).det
  have hlam0 : 0 < htLambda0 A C Q S d :=
    dispersionRootPlus_re_pos_of_alpha_pos (by rw [dispersionAlpha_def, htr_eq]; linarith)
  refine ⟨hP1_mem, hlam0, Real.sqrt (3 / 40), Real.sqrt_pos.mpr (by norm_num), ?_⟩
  rw [dispersionBeta_def, Real.sq_sqrt (by norm_num), h11]
  change d * (3 / 40) ^ 2 - (d * j00 + -S) * (3 / 40) + jdet < 0; nlinarith

/-- Temporal-and-diffusive instability witness at Figure 2 `(iv)` parameters `(A, C, d, Q, S) =
(3 / 20, 7 / 25, 5, 23 / 40, 1 / 10)`: `P₁ ∈ Φ`, `0 < λ₀`, and some `k > 0` satisfies
`dispersionBeta < 0`. -/
theorem htTable2_region_iv_witness :
    let A : ℝ := 3 / 20; let C : ℝ := 7 / 25; let d : ℝ := 5
    let Q : ℝ := 23 / 40; let S : ℝ := 1 / 10
    htP1 A C Q ∈ htAttractingBox C ∧ 0 < htLambda0 A C Q S d ∧
      ∃ k > 0, dispersionBeta (htJacobian A C Q S (htP2 A C Q)) d (k ^ 2) < 0 := by
  intro A C d Q S
  have hS_val : S = 1 / 10 := rfl; have hd_val : d = 5 := rfl
  obtain ⟨hH1_pos, hΔ_pos, _, h00_lo, _, _, hdet_hi, h11, htr_eq⟩ :=
    htP2_base_numeric (Q := 23 / 40) (S := 1 / 10) (lo := 889 / 5000) (hi := 89 / 500)
      (jlo := 2387 / 10000) (jhi := 1) (dlo := 0) (dhi := 252 / 10000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨_, hP1_mem, _⟩ := htP1_P2_mem_box (by norm_num : 0 < A) (by norm_num : 0 < C)
    (by norm_num : 0 < Q) hH1_pos (by norm_num [htH2_def, A, C, Q]) hΔ_pos
  set j00 := htJacobian A C Q S (htP2 A C Q) 0 0
  set jdet := (htJacobian A C Q S (htP2 A C Q)).det
  have hlam0 : 0 < htLambda0 A C Q S d :=
    dispersionRootPlus_re_pos_of_alpha_pos (by rw [dispersionAlpha_def, htr_eq]; linarith)
  refine ⟨hP1_mem, hlam0, Real.sqrt (3 / 40), Real.sqrt_pos.mpr (by norm_num), ?_⟩
  rw [dispersionBeta_def, Real.sq_sqrt (by norm_num), h11]
  change d * (3 / 40) ^ 2 - (d * j00 + -S) * (3 / 40) + jdet < 0; nlinarith

/-- Long-wavelength-only instability witness at `(A, C, d, Q, S) = (3 / 20, 7 / 25, 5, 13 / 25,
14 / 125)`: `P₁ ∉ Φ`, `0 < λ₀`, `0 < dispersionBeta` for all `κ ≥ 0`, and `Re(λ_+(κ)) < 0` for
all `κ ≥ 1 / 10`. -/
theorem htTable2_region_v_witness :
    let A : ℝ := 3 / 20; let C : ℝ := 7 / 25; let d : ℝ := 5
    let Q : ℝ := 13 / 25; let S : ℝ := 14 / 125
    htP1 A C Q ∉ htAttractingBox C ∧ 0 < htLambda0 A C Q S d ∧
      (∀ κ ≥ 0, 0 < dispersionBeta (htJacobian A C Q S (htP2 A C Q)) d κ) ∧
      (∀ κ ≥ (1 / 10 : ℝ),
        (dispersionRootPlus (htJacobian A C Q S (htP2 A C Q)) d κ).re < 0) := by
  intro A C d Q S
  have hS_val : S = 14 / 125 := rfl; have hd_val : d = 5 := rfl
  obtain ⟨_, _, hs_lo, h00_lo, h00_hi, hdet_lo, _, h11, htr_eq⟩ :=
    htP2_base_numeric (Q := 13 / 25) (S := 14 / 125) (lo := 889 / 2500) (hi := 89 / 250)
      (jlo := 114 / 1000) (jhi := 1145 / 10000) (dlo := 2769 / 100000) (dhi := 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP1_out := htP1_notMem_box_of_lt (by norm_num [htH1_def, A, Q]) hs_lo
  set j00 := htJacobian A C Q S (htP2 A C Q) 0 0
  set jdet := (htJacobian A C Q S (htP2 A C Q)).det
  have hlam0 : 0 < htLambda0 A C Q S d :=
    dispersionRootPlus_re_pos_of_alpha_pos (by rw [dispersionAlpha_def, htr_eq]; linarith)
  have hbeta_pos : ∀ κ : ℝ, 0 < dispersionBeta (htJacobian A C Q S (htP2 A C Q)) d κ :=
    dispersionBeta_pos_of_min_pos (B := 47 / 100) (by linarith) h11
      (by linarith) (by linarith) (by rw [hd_val]; linarith)
  refine ⟨hP1_out, hlam0, fun κ _ ↦ hbeta_pos κ, fun κ hκ ↦ ?_⟩
  exact dispersionRootPlus_re_neg_of_alpha_neg_beta_pos
    (by rw [dispersionAlpha_def, htr_eq]; linarith) (hbeta_pos κ)

/-- Long-wavelength-only instability witness at `(A, C, d, Q, S) = (3 / 20, 7 / 25, 5, 53 / 100,
17 / 200)`: `P₁ ∉ Φ`, `0 < λ₀`, and `0 < dispersionBeta` for all `κ ≥ 0`. -/
theorem htTable2_region_vi_fig6_witness :
    let A : ℝ := 3 / 20; let C : ℝ := 7 / 25; let d : ℝ := 5
    let Q : ℝ := 53 / 100; let S : ℝ := 17 / 200
    htP1 A C Q ∉ htAttractingBox C ∧ 0 < htLambda0 A C Q S d ∧
      ∀ κ ≥ 0, 0 < dispersionBeta (htJacobian A C Q S (htP2 A C Q)) d κ := by
  intro A C d Q S
  have hS_val : S = 17 / 200 := rfl; have hd_val : d = 5 := rfl
  obtain ⟨_, _, hs_lo, h00_lo, h00_hi, hdet_lo, _, h11, htr_eq⟩ :=
    htP2_base_numeric (Q := 53 / 100) (S := 17 / 200) (lo := 329 / 1000) (hi := 33 / 100)
      (jlo := 136 / 1000) (jhi := 138 / 1000) (dlo := 191 / 10000) (dhi := 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP1_out := htP1_notMem_box_of_lt (by norm_num [htH1_def, A, Q]) hs_lo
  set j00 := htJacobian A C Q S (htP2 A C Q) 0 0
  set jdet := (htJacobian A C Q S (htP2 A C Q)).det
  have hlam0 : 0 < htLambda0 A C Q S d :=
    dispersionRootPlus_re_pos_of_alpha_pos (by rw [dispersionAlpha_def, htr_eq]; linarith)
  exact ⟨hP1_out, hlam0, fun κ _ ↦ dispersionBeta_pos_of_min_pos (B := 61 / 100) (by linarith)
    h11 (by linarith) (by linarith) (by rw [hd_val]; linarith) κ⟩

/-- **Temporal and diffusive stability at `(A, C, d, Q, S) = (3 / 20, 7 / 25, 5, 51 / 100,
9 / 50)`**: at these exact rational parameters, `P₂ = (9 / 25, 16 / 25)`, `λ₀ = -3 / 68`, `P₂` is
locally asymptotically stable in the ODE, and `Re(λ_+(k²)) < 0` for all `k : ℝ`. -/
theorem erratum_fig2_case_vi_stable :
    let A : ℝ := 3 / 20; let C : ℝ := 7 / 25; let d : ℝ := 5
    let Q : ℝ := 51 / 100; let S : ℝ := 9 / 50
    0 < A ∧ A < 1 ∧ 0 < C ∧ 0 < Q ∧ 0 < S ∧ 0 < d ∧
      htP2 A C Q = (9 / 25, 16 / 25) ∧
      htLambda0 A C Q S d = -3 / 68 ∧
      ODE.IsLocallyAsymptoticallyStable (htVectorField A C Q S) (htP2 A C Q) ∧
      ∀ k : ℝ, (dispersionRootPlus (htJacobian A C Q S (htP2 A C Q)) d (k ^ 2)).re < 0 := by
  intro A C d Q S
  have hS_val : S = 9 / 50 := rfl; have hd_val : d = 5 := rfl
  have hH1 : htH1 A Q = 17 / 50 := by norm_num [htH1_def, A, Q]
  have hH2 : htH2 A C Q = 9 / 1250 := by norm_num [htH2_def, A, C, Q]
  have hΔ : htDelta A C Q = (19 / 50) ^ 2 := by rw [htDelta_def, hH1, hH2]; norm_num
  have hs : Real.sqrt (htDelta A C Q) = 19 / 50 := by rw [hΔ, Real.sqrt_sq (by norm_num)]
  have hΔ_pos : 0 < htDelta A C Q := by rw [hΔ]; norm_num
  have hu2_eq : htU2 A C Q = 9 / 25 := by rw [htU2_def, hs, hH1]; norm_num
  have hP2_eq : htP2 A C Q = (9 / 25, 16 / 25) := by
    rw [htP2_def, hu2_eq]; ext <;> norm_num [C]
  have huA : -A < htU2 A C Q := by rw [hu2_eq]; norm_num [A]
  have huC : -C < htU2 A C Q := by rw [hu2_eq]; norm_num [C]
  have h00 : htJacobian A C Q S (htP2 A C Q) 0 0 = 39 / 425 := by
    rw [htJacobian_htP2_zero_zero hΔ_pos.le huA, hs, hH1]; norm_num [A, Q]
  have h11 : htJacobian A C Q S (htP2 A C Q) 1 1 = -S := by
    rw [htP2_def]; exact htJacobian_coexistence_one_one (by linarith)
  have htr : (htJacobian A C Q S (htP2 A C Q)).trace = -3 / 34 := by
    rw [htJacobian_htP2_trace hΔ_pos.le huA huC, hs, hH1]; norm_num [A, Q, S]
  have hdet : (htJacobian A C Q S (htP2 A C Q)).det = 513 / 10625 := by
    rw [htJacobian_htP2_det hΔ_pos.le huA huC, hs, hH1]; norm_num [A, S]
  have hlam0 : htLambda0 A C Q S d = -3 / 68 := by
    rw [htLambda0_def, dispersionRootPlus_re, dispersionDisc_def, dispersionAlpha_def,
      dispersionBeta_def, htr, hdet]
    have hdisc_neg : (-3 / 34 - 0 * (1 + d)) ^ 2 -
        4 * (d * 0 ^ 2 - (d * (htJacobian A C Q S (htP2 A C Q)) 0 0 +
          (htJacobian A C Q S (htP2 A C Q)) 1 1) * 0 + 513 / 10625) ≤ 0 := by norm_num
    rw [max_eq_right hdisc_neg, Real.sqrt_zero]; norm_num
  have hstab : ODE.IsLocallyAsymptoticallyStable (htVectorField A C Q S) (htP2 A C Q) :=
    isLocallyAsymptoticallyStable_htVectorField_htP2 (by norm_num) (by norm_num) (by norm_num)
      hΔ_pos (by rw [hu2_eq]; norm_num) (by rw [hs, hH1]; norm_num [A, Q, S])
  have hall : ∀ k : ℝ, (dispersionRootPlus
      (htJacobian A C Q S (htP2 A C Q)) d (k ^ 2)).re < 0 := fun k ↦
    dispersionRootPlus_re_neg_of_alpha_neg_beta_pos
      (by rw [dispersionAlpha_def, htr]; nlinarith [sq_nonneg k, show (0 : ℝ) < d by norm_num])
      (dispersionBeta_pos_of_min_pos (B := 3 / 10) (by linarith) h11
        (by rw [h00, hd_val, hS_val]; norm_num) (by rw [h00, hd_val, hS_val]; norm_num)
        (by rw [hdet, hd_val]; norm_num) (k ^ 2))
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    hP2_eq, hlam0, hstab, hall⟩

end DispersionRegimes

/-! ### 4. Predator-Only Equilibrium `(0, C)`: Turing Impossibility and Dispersion Spectrum -/

section PredatorOnlySpectrum

/-- ODE stability conditions at `(0, C)` (`trace < 0` and `0 < det`), equivalent to `H₂ < 0`
when `0 < A, C, S`. -/
theorem htPredatorOnly_ode_conditions_iff {A C Q S : ℝ} (hA : 0 < A) (hC : 0 < C)
    (hS : 0 < S) :
    (((htJacobian A C Q S (0, C)).trace < 0 ∧
        0 < (htJacobian A C Q S (0, C)).det) ↔
      (htH2 A C Q / A - S < 0 ∧ 0 < -S * htH2 A C Q / A)) ∧
    ((htH2 A C Q / A - S < 0 ∧ 0 < -S * htH2 A C Q / A) ↔
      htH2 A C Q < 0) := by
  have h1 : ((htJacobian A C Q S (0, C)).trace < 0 ∧
      0 < (htJacobian A C Q S (0, C)).det) ↔
      (htH2 A C Q / A - S < 0 ∧ 0 < -S * htH2 A C Q / A) := by
    rw [htJacobian_predatorOnly_trace hA.ne' hC.ne',
      htJacobian_predatorOnly_det hA.ne' hC.ne']
  have h2 : (htH2 A C Q / A - S < 0 ∧ 0 < -S * htH2 A C Q / A) ↔
      htH2 A C Q < 0 := by
    refine ⟨fun ⟨_, hdet⟩ ↦ ?_, fun hH2 ↦ ⟨?_, ?_⟩⟩
    · have hm : 0 < -S * htH2 A C Q := (div_pos_iff_of_pos_right hA).mp hdet
      nlinarith
    · linarith [div_neg_of_neg_of_pos hH2 hA]
    · exact div_pos (by nlinarith) hA
  exact ⟨h1, h2⟩

/-- First PDE condition `0 < d * J₀₀ + J₁₁` at `(0, C)`, equivalent to `A * S < d * H₂`. -/
theorem htPredatorOnly_pde_first_iff {A C Q S d : ℝ} (hA : 0 < A) (hC : 0 < C) :
    0 < d * (htJacobian A C Q S (0, C)) 0 0 + (htJacobian A C Q S (0, C)) 1 1 ↔
      A * S < d * htH2 A C Q := by
  rw [htJacobian_predatorOnly hA.ne' hC.ne']
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [show d * (htH2 A C Q / A) + -S = (d * htH2 A C Q - A * S) / A by
    field_simp [hA.ne']; ring, div_pos_iff_of_pos_right hA, sub_pos]

/-- **Turing impossibility at `(0, C)`**: for all `0 < A, C, S` and all `Q, d : ℝ`, `(0, C)` is
never Turing unstable. -/
theorem not_isTuringUnstable_htPredatorOnly {A C S : ℝ} (Q d : ℝ) (hA : 0 < A) (hC : 0 < C)
    (hS : 0 < S) : ¬ IsTuringUnstable (htJacobian A C Q S (0, C)) d := by
  intro hT
  obtain ⟨hd, htr, hdet, hlin, _⟩ := isTuringUnstable_iff.mp hT
  have hH2 : htH2 A C Q < 0 :=
    ((htPredatorOnly_ode_conditions_iff hA hC hS).2).mp
      (((htPredatorOnly_ode_conditions_iff hA hC hS).1).mp ⟨htr, hdet⟩)
  have hAS : A * S < d * htH2 A C Q := (htPredatorOnly_pde_first_iff hA hC).mp hlin
  nlinarith

/-- **Exact dispersion spectrum at `(0, C)`**: for `0 < A, C`, the dispersion roots at squared
wavenumber `k ^ 2` are exactly `H₂ / A - k ^ 2` and `-S - d * k ^ 2`. -/
theorem isDispersionRoot_htPredatorOnly_iff {A C Q S d k : ℝ} (hA : 0 < A) (hC : 0 < C)
    (μ : ℂ) :
    IsDispersionRoot (htJacobian A C Q S (0, C)) d (k ^ 2) μ ↔
      μ = ((htH2 A C Q / A - k ^ 2 : ℝ) : ℂ) ∨ μ = ((-S - d * k ^ 2 : ℝ) : ℂ) := by
  rw [isDispersionRoot_iff, dispersionAlpha_def, dispersionBeta_def,
    htJacobian_predatorOnly_trace hA.ne' hC.ne', htJacobian_predatorOnly_det hA.ne' hC.ne',
    htJacobian_predatorOnly hA.ne' hC.ne']
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hfac : μ ^ 2 - (((htH2 A C Q / A - S - k ^ 2 * (1 + d) : ℝ) : ℂ)) * μ +
      (((d * (k ^ 2) ^ 2 - (d * (htH2 A C Q / A) + -S) * k ^ 2 +
        -S * htH2 A C Q / A : ℝ) : ℂ)) =
      (μ - ((htH2 A C Q / A - k ^ 2 : ℝ) : ℂ)) * (μ - ((-S - d * k ^ 2 : ℝ) : ℂ)) := by
    push_cast; ring
  rw [hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero]

private lemma dispersionRootPlus_htPredatorOnly_re {A C Q S d k : ℝ} (hA : 0 < A) (hC : 0 < C) :
    (dispersionRootPlus (htJacobian A C Q S (0, C)) d (k ^ 2)).re =
      max (htH2 A C Q / A - k ^ 2) (-S - d * k ^ 2) := by
  rw [dispersionRootPlus_re, dispersionDisc_def, dispersionAlpha_def, dispersionBeta_def,
    htJacobian_predatorOnly_trace hA.ne' hC.ne', htJacobian_predatorOnly_det hA.ne' hC.ne',
    htJacobian_predatorOnly hA.ne' hC.ne']
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  set r₁ : ℝ := htH2 A C Q / A - k ^ 2
  set r₂ : ℝ := -S - d * k ^ 2
  have hα : htH2 A C Q / A - S - k ^ 2 * (1 + d) = r₁ + r₂ := by dsimp [r₁, r₂]; ring
  have hdisc : (r₁ + r₂) ^ 2 -
      4 * (d * (k ^ 2) ^ 2 - (d * (htH2 A C Q / A) + -S) * k ^ 2 +
        -S * htH2 A C Q / A) = (r₁ - r₂) ^ 2 := by dsimp [r₁, r₂]; ring
  rw [hα, hdisc, max_eq_left (sq_nonneg _), Real.sqrt_sq_eq_abs]
  rcases le_total r₁ r₂ with h12 | h21
  · rw [abs_of_nonpos (sub_nonpos.mpr h12), max_eq_right h12]; ring
  · rw [abs_of_nonneg (sub_nonneg.mpr h21), max_eq_left h21]; ring

/-- When `H₂ < 0` and `0 < A, C, S, d`, the upper dispersion branch at `(0, C)` is uniformly
bounded below zero for all wavenumbers `k : ℝ`. -/
theorem htPredatorOnly_dispersion_neg_of_htH2_neg {A C Q S d : ℝ} (hA : 0 < A) (hC : 0 < C)
    (hS : 0 < S) (hd : 0 < d) (hH2 : htH2 A C Q < 0) :
    ∀ k : ℝ, (dispersionRootPlus (htJacobian A C Q S (0, C)) d (k ^ 2)).re ≤
        max (htH2 A C Q / A) (-S) ∧
      max (htH2 A C Q / A) (-S) < 0 := by
  intro k
  rw [dispersionRootPlus_htPredatorOnly_re hA hC]
  exact ⟨max_le_max (by linarith [sq_nonneg k]) (by linarith [mul_nonneg hd.le (sq_nonneg k)]),
    max_lt (div_neg_of_neg_of_pos hH2 hA) (by linarith)⟩

/-- When `0 < H₂` and `0 < A, C, S, d`, `(0, C)` has a nonempty positive-growth wavenumber band
`(0, √(H₂ / A))` with `0 < Re(λ_+(k)) ↔ k ^ 2 < H₂ / A`. -/
theorem htPredatorOnly_dispersion_pos_iff_of_htH2_pos {A C Q S d : ℝ} (hA : 0 < A) (hC : 0 < C)
    (hS : 0 < S) (hd : 0 < d) (hH2 : 0 < htH2 A C Q) :
    0 < htH2 A C Q / A ∧
      ∀ k : ℝ, 0 < (dispersionRootPlus (htJacobian A C Q S (0, C)) d (k ^ 2)).re ↔
        k ^ 2 < htH2 A C Q / A := by
  refine ⟨div_pos hH2 hA, fun k ↦ ?_⟩
  rw [dispersionRootPlus_htPredatorOnly_re hA hC, lt_max_iff,
    or_iff_left (by nlinarith [sq_nonneg k]), sub_pos]

/-- **Dispersion behavior at Figure 8 parameters `(A, C, d, S) = (3 / 20, 7 / 25, 5, 701 /
10000)`**:
1. For case `(β)` (`Q = 11 / 20`), `H₂ = -1 / 250 < 0` and `(0, C)` satisfies `Re(λ_+(k²)) < 0` for
   all wavenumbers `k : ℝ`.
2. For case `(α)` (`Q = 1 / 2`), `H₂ = 1 / 100 > 0` and `(0, C)` has the single unstable
   wavenumber interval `0 < Re(λ_+(k²)) ↔ k ^ 2 < 1 / 15` (monotone decreasing in `k ^ 2`, with no
   detached secondary peak). -/
theorem erratum_fig8_predatorOnly_dispersion :
    let A : ℝ := 3 / 20; let C : ℝ := 7 / 25; let d : ℝ := 5; let S : ℝ := 701 / 10000
    (htH2 A C (11 / 20) = -1 / 250 ∧ htH2 A C (11 / 20) < 0 ∧
      ∀ k : ℝ, (dispersionRootPlus (htJacobian A C (11 / 20) S (0, C)) d (k ^ 2)).re < 0) ∧
    (htH2 A C (1 / 2) = 1 / 100 ∧ 0 < htH2 A C (1 / 2) ∧
      ∀ k : ℝ, 0 < (dispersionRootPlus (htJacobian A C (1 / 2) S (0, C)) d (k ^ 2)).re ↔
        k ^ 2 < 1 / 15) := by
  intro A C d S
  have hA : 0 < A := by norm_num [A]
  have hC : 0 < C := by norm_num [C]
  have hS : 0 < S := by norm_num [S]
  have hd : 0 < d := by norm_num [d]
  have hβ_eq : htH2 A C (11 / 20) = -1 / 250 := by norm_num [htH2_def, A, C]
  have hβ_neg : htH2 A C (11 / 20) < 0 := by linarith
  have hα_eq : htH2 A C (1 / 2) = 1 / 100 := by norm_num [htH2_def, A, C]
  have hα_pos : 0 < htH2 A C (1 / 2) := by linarith
  have hα_div : htH2 A C (1 / 2) / A = 1 / 15 := by dsimp [A] at hα_eq ⊢; rw [hα_eq]; norm_num
  refine ⟨⟨hβ_eq, hβ_neg, fun k ↦ ?_⟩, ⟨hα_eq, hα_pos, fun k ↦ ?_⟩⟩
  · have h := htPredatorOnly_dispersion_neg_of_htH2_neg (Q := 11 / 20) hA hC hS hd hβ_neg k
    exact h.1.trans_lt h.2
  · rw [← hα_div]
    exact (htPredatorOnly_dispersion_pos_iff_of_htH2_pos (Q := 1 / 2) hA hC hS hd hα_pos).2 k

end PredatorOnlySpectrum

end Papers.arxiv_1912_08102

end
