module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Pradovera, "Interpolatory Rational
   Model Order Reduction of Parametric Problems Lacking Uniform Inf-Sup Stability",
   arXiv:1905.12954v2, https://arxiv.org/abs/1905.12954v2,
   DOI: https://doi.org/10.1137/19M1269695. Original paper copyright (c) 2019-2020 Davide Pradovera,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.LogarithmicCapacity.FejerPoints
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Papers.arxiv_1905_12954.MeromorphicMap

/-!
# General Nodal Potentials, Fejér Instantiations, and Parametric Problem Models

Formalizes the general nodal potential interface (`IsNodalPotential`), Walsh Fejér-point and
cyclic repeated-node instantiations, exterior nodal-polynomial tail bounds, and the abstract
parametric problem realizations (normal eigenvalue and Helmholtz mode models) of Davide Pradovera,
*Interpolatory rational model order reduction of parametric problems lacking uniform inf-sup
stability* (`RMOR.tex`, `arXiv:1905.12954v2`).

## Main declarations

* `IsNodalPotential`, `isNodalPotential_def`, `isNodalPotential_iff`,
  `isNodalPotential_fejerFinset`, `IsNodalPotential.tendsto_cobounded_atTop`,
  `IsNodalPotential.tendsto_poles_atTop`, `IsNodalPotential.exists_perm_monotone_poles`,
  `IsNodalPotential.eventually_norm_nodal_le_pow`,
  `IsNodalPotential.eventually_pow_div_le_norm_nodal`,
  `IsNodalPotential.eventually_prod_sub_div_norm_nodal_le`,
  `IsNodalPotential.eventually_prod_sub_div_norm_nodal_le_of_lt`,
  `IsNodalPotential.exists_eventually_eval_div_norm_nodal_le`,
  `IsNodalPotential.exists_eventually_eval_div_norm_nodal_le_of_bound`,
  `prod_norm_sub_mod_rpow_eq`, `prod_norm_sub_fin_one_rpow_eq`, `not_isNodalPotential_of_finite`.
* `IsParametricSolution`, `isParametricSolution_def`, `isParametricSolution_iff`,
  `normalEigenLinearMap`, `normalEigen_sub_smul_id_eq_iff`,
  `pairwise_orthogonal_normalEigenResidues`, `isParametricSolution_normalEigenLinearMap`,
  `helmholtzModeResidual`, `helmholtz_modewise_eq_iff`,
  `pairwise_orthogonal_helmholtzResidues`, `hasSum_norm_helmholtzResidues_sq`,
  `summable_norm_helmholtzResidues_sq`, `tsum_norm_helmholtzResidues_sq`,
  `isParametricSolution_helmholtzModeResidual`.

## Source correspondence

* `RMOR.tex`:
  - Section 2.1 (`\label{eq:parametric_problem}`, `\label{eq:solution_map}`),
    Section 3.1 (`\label{eq:green_potential}`, `\label{eq:nodal_conv}`,
    `\label{eq:nodal_conv_out}`, Remark 3), Section 6.1 (`\label{sec:eigenvalue}`),
    and Section 6.2 (`\label{sec:scattering}`).

-/

@[expose] public section

namespace Papers.arxiv_1905_12954

open Bornology Filter Function Metric Polynomial Set
open scoped ComplexConjugate InnerProductSpace lp NNReal ENNReal Real Topology

/-! ### Section 3: Nodal potentials, Fejér instantiation, and exterior/tail bounds -/

section NodalPotential

/-- `(K, Ξ, Φ)` is an asymptotic nodal potential triple if `K ⊆ ℂ` is nonempty and compact,
each `Ξ S` (`1 ≤ S`) consists of `S` distinct sample nodes in `K`, `Φ : ℂ → ℝ` is continuous and
strictly positive with `sup_K Φ ≤ inf_{ℂ \ K} Φ` and asymptotic linear growth `Φ(z) / ‖z‖ → 1`
at infinity, and the root-scaled nodal moduli `‖ω_{Ξ_S}(z)‖ ^ (1 / S)` satisfy uniform global
compact upper bounds by `(1 + ε) * Φ(z)` and converge uniformly to `Φ` on compact subsets of
`Kᶜ`. -/
def IsNodalPotential (K : Set ℂ) (Ξ : ℕ → Finset ℂ) (Φ : ℂ → ℝ) : Prop :=
  IsCompact K ∧ K.Nonempty ∧
    (∀ S : ℕ, 1 ≤ S → (Ξ S).card = S ∧ ↑(Ξ S) ⊆ K) ∧
    (∀ z : ℂ, 0 < Φ z) ∧ Continuous Φ ∧ (∀ z ∈ K, ∀ w ∉ K, Φ z ≤ Φ w) ∧
    Tendsto (fun z : ℂ ↦ Φ z / ‖z‖) (Bornology.cobounded ℂ) (𝓝 1) ∧
    (∀ E : Set ℂ, IsCompact E → ∀ ε : ℝ, 0 < ε → ∀ᶠ S : ℕ in atTop, ∀ z ∈ E,
      ‖(Lagrange.nodal (Ξ S) id).eval z‖ ^ (S : ℝ)⁻¹ ≤ (1 + ε) * Φ z) ∧
    (∀ E : Set ℂ, IsCompact E → E ⊆ Kᶜ →
      TendstoUniformlyOn
        (fun (S : ℕ) (z : ℂ) ↦ ‖(Lagrange.nodal (Ξ S) id).eval z‖ ^ (S : ℝ)⁻¹) Φ atTop E)

/-- Unapplied unfolding equation for `IsNodalPotential`. -/
theorem isNodalPotential_def :
    IsNodalPotential = fun K Ξ Φ ↦
      IsCompact K ∧ K.Nonempty ∧
        (∀ S : ℕ, 1 ≤ S → (Ξ S).card = S ∧ ↑(Ξ S) ⊆ K) ∧
        (∀ z : ℂ, 0 < Φ z) ∧ Continuous Φ ∧ (∀ z ∈ K, ∀ w ∉ K, Φ z ≤ Φ w) ∧
        Tendsto (fun z : ℂ ↦ Φ z / ‖z‖) (Bornology.cobounded ℂ) (𝓝 1) ∧
        (∀ E : Set ℂ, IsCompact E → ∀ ε : ℝ, 0 < ε → ∀ᶠ S : ℕ in atTop, ∀ z ∈ E,
          ‖(Lagrange.nodal (Ξ S) id).eval z‖ ^ (S : ℝ)⁻¹ ≤ (1 + ε) * Φ z) ∧
        (∀ E : Set ℂ, IsCompact E → E ⊆ Kᶜ →
          TendstoUniformlyOn
            (fun (S : ℕ) (z : ℂ) ↦ ‖(Lagrange.nodal (Ξ S) id).eval z‖ ^ (S : ℝ)⁻¹)
            Φ atTop E) := rfl

@[simp, grind =]
theorem isNodalPotential_iff (K : Set ℂ) (Ξ : ℕ → Finset ℂ) (Φ : ℂ → ℝ) :
    IsNodalPotential K Ξ Φ ↔
      IsCompact K ∧ K.Nonempty ∧
        (∀ S : ℕ, 1 ≤ S → (Ξ S).card = S ∧ ↑(Ξ S) ⊆ K) ∧
        (∀ z : ℂ, 0 < Φ z) ∧ Continuous Φ ∧ (∀ z ∈ K, ∀ w ∉ K, Φ z ≤ Φ w) ∧
        Tendsto (fun z : ℂ ↦ Φ z / ‖z‖) (Bornology.cobounded ℂ) (𝓝 1) ∧
        (∀ E : Set ℂ, IsCompact E → ∀ ε : ℝ, 0 < ε → ∀ᶠ S : ℕ in atTop, ∀ z ∈ E,
          ‖(Lagrange.nodal (Ξ S) id).eval z‖ ^ (S : ℝ)⁻¹ ≤ (1 + ε) * Φ z) ∧
        (∀ E : Set ℂ, IsCompact E → E ⊆ Kᶜ →
          TendstoUniformlyOn
            (fun (S : ℕ) (z : ℂ) ↦ ‖(Lagrange.nodal (Ξ S) id).eval z‖ ^ (S : ℝ)⁻¹)
            Φ atTop E) := Iff.rfl

/-- Uniform `S`-th power nodal upper bound `‖ω_{Ξ_S}(z)‖ ≤ ((1 + ε) * Φ z) ^ S` on any compact
subset `E ⊆ ℂ` for large `S`. -/
theorem IsNodalPotential.eventually_norm_nodal_le_pow {K : Set ℂ} {Ξ : ℕ → Finset ℂ}
    {Φ : ℂ → ℝ} (h : IsNodalPotential K Ξ Φ) {E : Set ℂ} (hE : IsCompact E) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ S : ℕ in atTop, ∀ z ∈ E, ‖(Lagrange.nodal (Ξ S) id).eval z‖ ≤ ((1 + ε) * Φ z) ^ S := by
  obtain ⟨_, _, _, _, _, _, _, h_ub, _⟩ := h
  filter_upwards [eventually_ge_atTop 1, h_ub E hE ε hε] with S hS hub z hz
  have hS_ne : (S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  calc ‖(Lagrange.nodal (Ξ S) id).eval z‖
      = (‖(Lagrange.nodal (Ξ S) id).eval z‖ ^ (S : ℝ)⁻¹) ^ S := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _), inv_mul_cancel₀ hS_ne,
          Real.rpow_one]
    _ ≤ ((1 + ε) * Φ z) ^ S := pow_le_pow_left₀ (by positivity) (hub z hz) S

/-- Coercivity at infinity: for any `IsNodalPotential K Ξ Φ`, `Φ` tends to `+∞` along
`Bornology.cobounded ℂ`. -/
theorem IsNodalPotential.tendsto_cobounded_atTop {K : Set ℂ} {Ξ : ℕ → Finset ℂ} {Φ : ℂ → ℝ}
    (h : IsNodalPotential K Ξ Φ) : Tendsto Φ (Bornology.cobounded ℂ) atTop := by
  obtain ⟨_, _, _, _, _, _, h_growth, _, _⟩ := h
  refine tendsto_atTop.mpr fun B ↦ ?_
  have hev_rat : ∀ᶠ z : ℂ in Bornology.cobounded ℂ, (1 / 2 : ℝ) < Φ z / ‖z‖ :=
    h_growth.eventually (Ioi_mem_nhds (by norm_num))
  have hev_norm : ∀ᶠ z : ℂ in Bornology.cobounded ℂ, max 1 (2 * B) ≤ ‖z‖ :=
    tendsto_norm_cobounded_atTop.eventually (eventually_ge_atTop (max 1 (2 * B)))
  filter_upwards [hev_rat, hev_norm] with z hrat hnorm
  have hz_pos : 0 < ‖z‖ := lt_of_lt_of_le one_pos ((le_max_left 1 (2 * B)).trans hnorm)
  have hhalf : (1 / 2 : ℝ) * ‖z‖ < Φ z := (lt_div_iff₀ hz_pos).mp hrat
  have h2B : 2 * B ≤ ‖z‖ := (le_max_right 1 (2 * B)).trans hnorm
  linarith

/-- Along any pole sequence `pole : ℕ → ℂ` with `‖pole k‖ → +∞`, `k ↦ Φ (pole k)` tends to `+∞`. -/
theorem IsNodalPotential.tendsto_poles_atTop {K : Set ℂ} {Ξ : ℕ → Finset ℂ} {Φ : ℂ → ℝ}
    (h : IsNodalPotential K Ξ Φ) {pole : ℕ → ℂ} (hpole : Tendsto (fun k ↦ ‖pole k‖) atTop atTop) :
    Tendsto (fun k ↦ Φ (pole k)) atTop atTop :=
  h.tendsto_cobounded_atTop.comp (tendsto_norm_atTop_iff_cobounded.mp hpole)

/-- Potential-induced pole ordering: for any `IsNodalPotential K Ξ Φ` and `pole : ℕ → ℂ` with
`‖pole k‖ → +∞`, there exists `σ : Equiv.Perm ℕ` such that `k ↦ Φ (pole (σ k))` is monotone. -/
theorem IsNodalPotential.exists_perm_monotone_poles {K : Set ℂ} {Ξ : ℕ → Finset ℂ} {Φ : ℂ → ℝ}
    (h : IsNodalPotential K Ξ Φ) {pole : ℕ → ℂ} (hpole : Tendsto (fun k ↦ ‖pole k‖) atTop atTop) :
    ∃ σ : Equiv.Perm ℕ, Monotone (fun k ↦ Φ (pole (σ k))) :=
  exists_perm_monotone_of_tendsto_atTop (h.tendsto_poles_atTop hpole)

/-- Walsh's Fejér points `(K, Complex.fejerFinset K, Complex.exteriorGreenPotential K)` form an
`IsNodalPotential` triple for every admissible compact planar domain `K`. -/
theorem isNodalPotential_fejerFinset {K : Set ℂ} (hK : Complex.IsAdmissibleCompactDomain K) :
    IsNodalPotential K (Complex.fejerFinset K) (Complex.exteriorGreenPotential K) := by
  refine ⟨hK.isCompact, hK.nonempty,
    fun S _ ↦ ⟨Complex.card_fejerFinset hK S, Complex.fejerFinset_subset hK S⟩,
    Complex.exteriorGreenPotential_pos hK, Complex.continuous_exteriorGreenPotential hK,
    fun z hz w _ ↦ ?_, Complex.tendsto_div_norm_exteriorGreenPotential_cobounded hK,
    fun _ hE _ hε ↦ Complex.eventually_norm_nodal_fejerFinset_rpow_le_exteriorGreenPotential
      hK hE hε,
    fun _ hE hsub ↦ Complex.tendstoUniformlyOn_norm_nodal_fejerFinset_rpow hK hE hsub⟩
  rw [Complex.exteriorGreenPotential_of_mem hz]
  exact Complex.logCapacity_le_exteriorGreenPotential hK w

/-- Cyclic repeated-node geometric-mean potential identity: for `1 ≤ L`, `1 ≤ n`, and base nodes
`μ₀ : Fin L → ℂ`, repeating `μ₀` `n` times gives `(∏ i : Fin L, ‖z - μ₀ i‖) ^ (1 / L)`. -/
theorem prod_norm_sub_mod_rpow_eq {L : ℕ} (hL : 1 ≤ L) (μ₀ : Fin L → ℂ) {n : ℕ}
    (hn : 1 ≤ n) (z : ℂ) :
    (∏ k : Fin (n * L), ‖z - μ₀ ⟨k.1 % L, Nat.mod_lt k.1 hL⟩‖) ^
        ((1 : ℝ) / ((n * L : ℕ) : ℝ)) =
      (∏ i : Fin L, ‖z - μ₀ i‖) ^ ((1 : ℝ) / (L : ℝ)) := by
  let g : ℕ → ℝ := fun m ↦ ‖z - μ₀ ⟨m % L, Nat.mod_lt m hL⟩‖
  have hprod_range : ∀ m : ℕ, ∏ k ∈ Finset.range (m * L), g k =
      (∏ i : Fin L, ‖z - μ₀ i‖) ^ m := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.succ_mul, Finset.prod_range_add, ih, pow_succ]
      congr 1; rw [← Fin.prod_univ_eq_prod_range]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      dsimp only [g]
      have hmod : (m * L + i.1) % L = i.1 := by
        rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.isLt]
      congr 3; exact Fin.ext hmod
  have hfin_eq : (∏ k : Fin (n * L), ‖z - μ₀ ⟨k.1 % L, Nat.mod_lt k.1 hL⟩‖) =
      (∏ i : Fin L, ‖z - μ₀ i‖) ^ n := by
    rw [← hprod_range n]; exact Fin.prod_univ_eq_prod_range g (n * L)
  have hP_nn : 0 ≤ ∏ i : Fin L, ‖z - μ₀ i‖ := Finset.prod_nonneg fun _ _ ↦ norm_nonneg _
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hL_ne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hfin_eq, ← Real.rpow_natCast, ← Real.rpow_mul hP_nn]
  congr 1; push_cast; field_simp [hn_ne, hL_ne]

/-- Single-center (`L = 1`, fast LS-Padé) specialization of the geometric-mean potential. -/
theorem prod_norm_sub_fin_one_rpow_eq (μ₀ : Fin 1 → ℂ) (z : ℂ) :
    (∏ i : Fin 1, ‖z - μ₀ i‖) ^ ((1 : ℝ) / ((1 : ℕ) : ℝ)) = ‖z - μ₀ 0‖ := by
  simp

/-- Uniform exterior nodal lower bound: if `IsNodalPotential K Ξ Φ` and `sSup (Φ '' K) < r₀`,
then for every `ε > 0`, eventually in `S`, every `z : ℂ` with `r₀ ≤ Φ z` satisfies
`(Φ z / (1 + ε)) ^ S ≤ ‖(Lagrange.nodal (Ξ S) id).eval z‖`. -/
theorem IsNodalPotential.eventually_pow_div_le_norm_nodal {K : Set ℂ} {Ξ : ℕ → Finset ℂ}
    {Φ : ℂ → ℝ} (h : IsNodalPotential K Ξ Φ) {r₀ : ℝ} (hr₀ : sSup (Φ '' K) < r₀) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ S : ℕ in atTop, ∀ z : ℂ, r₀ ≤ Φ z →
      (Φ z / (1 + ε)) ^ S ≤ ‖(Lagrange.nodal (Ξ S) id).eval z‖ := by
  obtain ⟨hK_comp, ⟨z₀, hz₀⟩, hΞ_card, hΦ_pos, hΦ_cont, _, hΦ_lim, _, hΦ_unif⟩ := h
  have hbdd : BddAbove (Φ '' K) := (hK_comp.image hΦ_cont).bddAbove
  have hr₀_pos : 0 < r₀ := ((hΦ_pos z₀).trans_le (le_csSup hbdd ⟨z₀, hz₀, rfl⟩)).trans hr₀
  obtain ⟨R_K0, hR_K0⟩ := hK_comp.isBounded.subset_closedBall (0 : ℂ)
  let R_K : ℝ := max R_K0 0
  have hcob := hΦ_lim.eventually (gt_mem_nhds (by linarith : 1 < 1 + ε / 2))
  rw [Filter.hasBasis_cobounded_norm.eventually_iff] at hcob
  obtain ⟨R₁, -, hR₁⟩ := hcob
  let R : ℝ := max (max R₁ 1) (2 * (1 + ε) * (R_K + 1) / ε)
  let E : Set ℂ := Metric.closedBall (0 : ℂ) R ∩ {z : ℂ | r₀ ≤ Φ z}
  have hE_comp : IsCompact E :=
    (isCompact_closedBall (0 : ℂ) R).inter_right (isClosed_le continuous_const hΦ_cont)
  have hE_compl : E ⊆ Kᶜ := fun z ⟨_, hz_r₀⟩ hzK ↦
    not_le_of_gt (hr₀.trans_le hz_r₀) (le_csSup hbdd ⟨z, hzK, rfl⟩)
  have htend := Metric.tendstoUniformlyOn_iff.mp (hΦ_unif E hE_comp hE_compl)
  filter_upwards [eventually_ge_atTop 1,
    htend (r₀ * ε / (1 + ε)) (by positivity)] with S hS hunif z hz_r₀
  have hφz_pos : 0 < Φ z := hΦ_pos z
  by_cases hzR : R < ‖z‖
  · have hz_R₁ : R₁ ≤ ‖z‖ := ((le_max_left R₁ 1).trans (le_max_left _ _)).trans hzR.le
    have hz_pos : 0 < ‖z‖ :=
      lt_of_lt_of_le one_pos (((le_max_right R₁ 1).trans (le_max_left _ _)).trans hzR.le)
    have hφ_le : Φ z ≤ (1 + ε / 2) * ‖z‖ := ((div_lt_iff₀ hz_pos).mp (hR₁ hz_R₁)).le
    have hRK_le : R_K ≤ (ε / (2 * (1 + ε))) * ‖z‖ := by
      have h1 : 2 * (1 + ε) * (R_K + 1) < ‖z‖ * ε :=
        (div_lt_iff₀ hε).mp (lt_of_le_of_lt (le_max_right _ _) hzR)
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      nlinarith
    have hcard : (Φ z / (1 + ε)) ^ S = ∏ _ ∈ Ξ S, (Φ z / (1 + ε)) := by
      rw [Finset.prod_const, (hΞ_card S hS).1]
    rw [hcard, Lagrange.eval_nodal, norm_prod]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun μ' hμ' ↦ ?_
    dsimp only [id_eq]
    have hμ'_le : ‖μ'‖ ≤ R_K :=
      (mem_closedBall_zero_iff.mp (hR_K0 ((hΞ_card S hS).2 hμ'))).trans (le_max_left R_K0 0)
    have hdiv_le : Φ z / (1 + ε) ≤ ((1 + ε / 2) / (1 + ε)) * ‖z‖ := by
      rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right hφ_le (by positivity)
    have hid : ‖z‖ - (ε / (2 * (1 + ε))) * ‖z‖ = ((1 + ε / 2) / (1 + ε)) * ‖z‖ := by
      have hne : (1 + ε : ℝ) ≠ 0 := by positivity
      field_simp [hne]; ring
    linarith [norm_sub_norm_le z μ']
  · push Not at hzR
    have hd := hunif z ⟨mem_closedBall_zero_iff.mpr hzR, hz_r₀⟩
    rw [Real.dist_eq] at hd
    have hδ_le : r₀ * ε / (1 + ε) ≤ Φ z * ε / (1 + ε) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hz_r₀ hε.le) (by positivity)
    have hrpow_ge : Φ z / (1 + ε) ≤ ‖(Lagrange.nodal (Ξ S) id).eval z‖ ^ (S : ℝ)⁻¹ := by
      have hid : Φ z - Φ z * ε / (1 + ε) = Φ z / (1 + ε) := by
        have hne : (1 + ε : ℝ) ≠ 0 := by positivity
        field_simp [hne]; ring
      linarith [(abs_lt.mp hd).2]
    have hS_ne : (S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    calc (Φ z / (1 + ε)) ^ S
        ≤ (‖(Lagrange.nodal (Ξ S) id).eval z‖ ^ (S : ℝ)⁻¹) ^ S :=
          pow_le_pow_left₀ (by positivity) hrpow_ge S
      _ = ‖(Lagrange.nodal (Ξ S) id).eval z‖ := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _), inv_mul_cancel₀ hS_ne,
            Real.rpow_one]

private lemma exists_one_add_norm_pole_le_mul_potential {K : Set ℂ} {Ξ : ℕ → Finset ℂ}
    {Φ : ℂ → ℝ} (h : IsNodalPotential K Ξ Φ) {pole : ℕ → ℂ}
    (hpole : Tendsto (fun n ↦ ‖pole n‖) atTop atTop) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ n : ℕ, 1 + ‖pole n‖ ≤ M * Φ (pole n) := by
  obtain ⟨_, _, _, hΦ_pos, _, _, hΦ_lim, _, _⟩ := h
  have hratio : Tendsto (fun n ↦ Φ (pole n) / ‖pole n‖) atTop (𝓝 1) :=
    hΦ_lim.comp (tendsto_norm_atTop_iff_cobounded.mp hpole)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp <|
    (hratio.eventually (le_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))).and
      (hpole.eventually (eventually_ge_atTop (1 : ℝ)))
  let M_fin : ℝ := ∑ n ∈ Finset.range N₀, (1 + ‖pole n‖) / Φ (pole n)
  have hMf_nn : 0 ≤ M_fin := Finset.sum_nonneg fun n _ ↦
    div_nonneg (by positivity) (hΦ_pos (pole n)).le
  refine ⟨4 + M_fin, by linarith, fun n ↦ ?_⟩
  have hpos := hΦ_pos (pole n)
  by_cases hn : n < N₀
  · have hle : (1 + ‖pole n‖) / Φ (pole n) ≤ M_fin :=
      Finset.single_le_sum (f := fun m ↦ (1 + ‖pole m‖) / Φ (pole m))
        (fun m _ ↦ div_nonneg (by positivity) (hΦ_pos (pole m)).le) (Finset.mem_range.mpr hn)
    have hmul : 1 + ‖pole n‖ ≤ M_fin * Φ (pole n) := (div_le_iff₀ hpos).mp hle
    nlinarith
  · push Not at hn
    obtain ⟨hdiv, hnorm⟩ := hN₀ n hn
    have hφ_ge : (1 / 2) * ‖pole n‖ ≤ Φ (pole n) :=
      (le_div_iff₀ (lt_of_lt_of_le one_pos hnorm)).mp hdiv
    nlinarith

/-- Uniform-family polynomial-over-potential tail supremum bound (0-indexed: `pole N` is the
`(N + 1)`-st pole): for `B ≥ 0` and any `Q : ℂ[X]` satisfying
`∀ n ≥ N, ‖Q.eval (pole n)‖ ≤ B * (1 + ‖pole n‖) ^ N`, eventually in `S`, all `n ≥ N` satisfy
`‖Q.eval (pole n)‖ / ‖ω_{Ξ_S}(pole n)‖ ≤ (B * K₀) * (1 + ε) ^ S / Φ (pole N) ^ S`. -/
theorem IsNodalPotential.exists_eventually_eval_div_norm_nodal_le_of_bound {K : Set ℂ}
    {Ξ : ℕ → Finset ℂ} {Φ : ℂ → ℝ} (h : IsNodalPotential K Ξ Φ) {pole : ℕ → ℂ}
    (hpole : Tendsto (fun n ↦ ‖pole n‖) atTop atTop) (hmono : Monotone fun n ↦ Φ (pole n))
    {N : ℕ} (hN_pot : sSup (Φ '' K) < Φ (pole N)) :
    ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ S : ℕ in atTop,
      ∀ (B : ℝ) (Q : ℂ[X]), 0 ≤ B →
        (∀ n : ℕ, N ≤ n → ‖Q.eval (pole n)‖ ≤ B * (1 + ‖pole n‖) ^ N) →
        ∀ n : ℕ, N ≤ n →
          ‖Q.eval (pole n)‖ / ‖(Lagrange.nodal (Ξ S) id).eval (pole n)‖ ≤
            (B * K₀) * (1 + ε) ^ S / (Φ (pole N)) ^ S := by
  obtain ⟨M, _, hM⟩ := exists_one_add_norm_pole_le_mul_potential h hpole
  have hΦ_pos := h.2.2.2.1
  have hφN_pos : 0 < Φ (pole N) := hΦ_pos (pole N)
  let K₀ : ℝ := M ^ N * (Φ (pole N)) ^ N
  refine ⟨K₀, by positivity, fun ε hε ↦ ?_⟩
  filter_upwards [eventually_ge_atTop (max N 1),
    h.eventually_pow_div_le_norm_nodal hN_pot hε] with S hS hnod B Q hB hQB n hn
  have hS_ge_N : N ≤ S := (le_max_left N 1).trans hS
  have hφn_ge : Φ (pole N) ≤ Φ (pole n) := hmono hn
  have hφn_pos : 0 < Φ (pole n) := hΦ_pos (pole n)
  have hSN : N + (S - N) = S := Nat.add_sub_of_le hS_ge_N
  have hpow_split : (1 + ‖pole n‖) ^ N * (Φ (pole N)) ^ S ≤ K₀ * (Φ (pole n)) ^ S := by
    calc (1 + ‖pole n‖) ^ N * (Φ (pole N)) ^ S
        ≤ (M * Φ (pole n)) ^ N * (Φ (pole N)) ^ S :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (hM n) N) (by positivity)
      _ = M ^ N * (Φ (pole n)) ^ N * ((Φ (pole N)) ^ N * (Φ (pole N)) ^ (S - N)) := by
          rw [mul_pow, ← pow_add, hSN]
      _ ≤ M ^ N * (Φ (pole n)) ^ N * ((Φ (pole N)) ^ N * (Φ (pole n)) ^ (S - N)) := by gcongr
      _ = K₀ * (Φ (pole n)) ^ S := by
          dsimp only [K₀]
          rw [show M ^ N * (Φ (pole n)) ^ N * ((Φ (pole N)) ^ N * (Φ (pole n)) ^ (S - N)) =
            (M ^ N * (Φ (pole N)) ^ N) * ((Φ (pole n)) ^ N * (Φ (pole n)) ^ (S - N)) by ring,
            ← pow_add, hSN]
  calc ‖Q.eval (pole n)‖ / ‖(Lagrange.nodal (Ξ S) id).eval (pole n)‖
      ≤ (B * (1 + ‖pole n‖) ^ N) / (Φ (pole n) / (1 + ε)) ^ S :=
        div_le_div₀ (by positivity) (hQB n hn) (by positivity) (hnod (pole n) hφn_ge)
    _ = B * (1 + ε) ^ S * ((1 + ‖pole n‖) ^ N / (Φ (pole n)) ^ S) := by
        rw [div_pow, div_div_eq_mul_div]; ring
    _ ≤ B * (1 + ε) ^ S * (K₀ / (Φ (pole N)) ^ S) :=
        mul_le_mul_of_nonneg_left
          ((div_le_div_iff₀ (by positivity) (by positivity)).mpr hpow_split) (by positivity)
    _ = (B * K₀) * (1 + ε) ^ S / (Φ (pole N)) ^ S := by ring

/-- Polynomial-over-potential tail supremum bound for any `P ∈ Polynomial.degreeLE ℂ N`
(0-indexed: `pole N` is the `(N + 1)`-st pole). -/
theorem IsNodalPotential.exists_eventually_eval_div_norm_nodal_le {K : Set ℂ}
    {Ξ : ℕ → Finset ℂ} {Φ : ℂ → ℝ} (h : IsNodalPotential K Ξ Φ) {pole : ℕ → ℂ}
    (hpole : Tendsto (fun n ↦ ‖pole n‖) atTop atTop) (hmono : Monotone fun n ↦ Φ (pole n))
    {N : ℕ} (hN_pot : sSup (Φ '' K) < Φ (pole N)) {P : ℂ[X]}
    (hP : P ∈ Polynomial.degreeLE ℂ N) :
    ∃ C_P : ℝ, 0 ≤ C_P ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ S : ℕ in atTop, ∀ n : ℕ, N ≤ n →
      ‖P.eval (pole n)‖ / ‖(Lagrange.nodal (Ξ S) id).eval (pole n)‖ ≤
        C_P * (1 + ε) ^ S / (Φ (pole N)) ^ S := by
  obtain ⟨K₀, hK₀_nn, hK₀⟩ :=
    h.exists_eventually_eval_div_norm_nodal_le_of_bound hpole hmono hN_pot
  let B : ℝ := ∑ k ∈ Finset.range (N + 1), ‖P.coeff k‖
  have hB_nn : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hPB : ∀ n : ℕ, N ≤ n → ‖P.eval (pole n)‖ ≤ B * (1 + ‖pole n‖) ^ N := fun n _ ↦ by
    have hdeg : P.natDegree < N + 1 := by
      by_cases hP0 : P = 0
      · subst hP0; simp
      · exact Nat.lt_succ_of_le (Polynomial.natDegree_le_of_degree_le
          (Polynomial.mem_degreeLE.mp hP))
    rw [Polynomial.eval_eq_sum_range' hdeg, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left
      ((pow_le_pow_left₀ (norm_nonneg _) (by linarith) k).trans
        (pow_le_pow_right₀ (by linarith [norm_nonneg (pole n)])
          (Nat.le_of_lt_succ (Finset.mem_range.mp hk)))) (norm_nonneg _)
  refine ⟨B * K₀, mul_nonneg hB_nn hK₀_nn, fun ε hε ↦ ?_⟩
  filter_upwards [hK₀ ε hε] with S hS n hn
  exact hS B P hB_nn hPB n hn

/-- Sharp monic pole-product tail supremum bound (0-indexed: `Fin N` indexes the first `N` poles
and `pole N` is the `(N + 1)`-st pole): if `P = ∏ j : Fin N, (X - C (pole j.1))` for injective
`pole`, `Φ (pole N) < Φ (pole (N + ν))`, and `pole N` maximizes `‖P.eval (pole m)‖`
across `N ≤ m < N + ν`, then eventually in `S`, every `n ≥ N` satisfies
`‖P.eval (pole n)‖ / ‖ω_{Ξ_S}(pole n)‖ ≤ (1 + ε) ^ S * ‖P.eval (pole N)‖ / Φ (pole N) ^ S`. -/
theorem IsNodalPotential.eventually_prod_sub_div_norm_nodal_le {K : Set ℂ} {Ξ : ℕ → Finset ℂ}
    {Φ : ℂ → ℝ} (h : IsNodalPotential K Ξ Φ) {pole : ℕ → ℂ} (hpole_inj : Function.Injective pole)
    (hpole : Tendsto (fun n ↦ ‖pole n‖) atTop atTop) (hmono : Monotone fun n ↦ Φ (pole n))
    {N ν : ℕ} (hN_pot : sSup (Φ '' K) < Φ (pole N))
    (hgap : Φ (pole N) < Φ (pole (N + ν)))
    (htie : ∀ m : ℕ, N ≤ m → m < N + ν →
      ‖(∏ j : Fin N, (X - C (pole j.1))).eval (pole m)‖ ≤
        ‖(∏ j : Fin N, (X - C (pole j.1))).eval (pole N)‖)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ S : ℕ in atTop, ∀ n : ℕ, N ≤ n →
      ‖(∏ j : Fin N, (X - C (pole j.1))).eval (pole n)‖ /
          ‖(Lagrange.nodal (Ξ S) id).eval (pole n)‖ ≤
        (1 + ε) ^ S * ‖(∏ j : Fin N, (X - C (pole j.1))).eval (pole N)‖ /
          (Φ (pole N)) ^ S := by
  have hΦ_pos := h.2.2.2.1
  set P : ℂ[X] := ∏ j : Fin N, (X - C (pole j.1))
  have hPN_pos : 0 < ‖P.eval (pole N)‖ := by
    rw [norm_pos_iff, eval_prod, Finset.prod_ne_zero_iff]
    intro j _; simp only [eval_sub, eval_X, eval_C]
    exact sub_ne_zero.mpr (hpole_inj.ne (Nat.ne_of_gt j.isLt))
  obtain ⟨M, hM_ge, hM⟩ := exists_one_add_norm_pole_le_mul_potential h hpole
  have hM_nn : 0 ≤ M := by linarith
  let A : ℝ := 1 + ∑ j : Fin N, ‖pole j.1‖
  have hA_nn : 0 ≤ A := by positivity
  have hP_bound : ∀ n : ℕ, ‖P.eval (pole n)‖ ≤ (A * M) ^ N * (Φ (pole n)) ^ N := fun n ↦ by
    have hcardN : ((A * M) * Φ (pole n)) ^ N = ∏ _ : Fin N, ((A * M) * Φ (pole n)) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [ ← mul_pow, hcardN, eval_prod, norm_prod]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦ ?_
    simp only [eval_sub, eval_X, eval_C]
    have hj_le : ‖pole j.1‖ ≤ ∑ k : Fin N, ‖pole k.1‖ :=
      Finset.single_le_sum (f := fun k : Fin N ↦ ‖pole k.1‖)
        (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ j)
    have h1 : ‖pole n - pole j.1‖ ≤ A * (1 + ‖pole n‖) := by
      have hsum_nn : 0 ≤ ∑ k : Fin N, ‖pole k.1‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      dsimp only [A]; nlinarith [norm_sub_le (pole n) (pole j.1), norm_nonneg (pole n)]
    exact h1.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hM n) hA_nn)
  let C_tail : ℝ := (A * M * Φ (pole N)) ^ N
  have hCt_nn : 0 ≤ C_tail := pow_nonneg (mul_nonneg (mul_nonneg hA_nn hM_nn)
    (hΦ_pos (pole N)).le) N
  let q : ℝ := Φ (pole N) / Φ (pole (N + ν))
  have hq_nn : 0 ≤ q := div_nonneg (hΦ_pos (pole N)).le (hΦ_pos (pole (N + ν))).le
  have hq_lt : q < 1 := (div_lt_one (hΦ_pos (pole (N + ν)))).mpr hgap
  have hq_tend : Tendsto (fun S : ℕ ↦ C_tail * q ^ (S - N)) atTop (𝓝 0) := by
    have h0 := ((tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn hq_lt).comp
      (tendsto_sub_atTop_nat N)).const_mul C_tail
    rw [mul_zero] at h0; exact h0
  filter_upwards [eventually_ge_atTop (max N 1),
    h.eventually_pow_div_le_norm_nodal hN_pot hε,
    hq_tend.eventually (ge_mem_nhds hPN_pos)] with S hS hnod htail n hn
  have hS_ge_N : N ≤ S := (le_max_left N 1).trans hS
  have hφn_pos := hΦ_pos (pole n)
  have hratio_le : ‖P.eval (pole n)‖ / (Φ (pole n)) ^ S ≤
      ‖P.eval (pole N)‖ / (Φ (pole N)) ^ S := by
    by_cases hn_lt : n < N + ν
    · exact div_le_div₀ (norm_nonneg _) (htie n hn hn_lt) (pow_pos (hΦ_pos (pole N)) S)
        (pow_le_pow_left₀ (hΦ_pos (pole N)).le (hmono hn) S)
    · push Not at hn_lt
      have hSN : N + (S - N) = S := Nat.add_sub_of_le hS_ge_N
      have hq_pow : q ^ (S - N) * (Φ (pole n)) ^ (S - N) =
          (Φ (pole N)) ^ (S - N) * (Φ (pole n) / Φ (pole (N + ν))) ^ (S - N) := by
        dsimp only [q]; rw [← mul_pow, div_mul_eq_mul_div, mul_div_assoc, mul_pow]
      have hge_one : 1 ≤ (Φ (pole n) / Φ (pole (N + ν))) ^ (S - N) :=
        one_le_pow₀ ((one_le_div (hΦ_pos (pole (N + ν)))).mpr (hmono hn_lt))
      have h1 : ‖P.eval (pole n)‖ * (Φ (pole N)) ^ S ≤
          (C_tail * q ^ (S - N)) * (Φ (pole n)) ^ S := by
        calc ‖P.eval (pole n)‖ * (Φ (pole N)) ^ S
            ≤ ((A * M) ^ N * (Φ (pole n)) ^ N) *
                ((Φ (pole N)) ^ N * (Φ (pole N)) ^ (S - N)) := by
              rw [← pow_add, hSN]; exact mul_le_mul_of_nonneg_right (hP_bound n)
                (pow_nonneg (hΦ_pos (pole N)).le S)
          _ = C_tail * (Φ (pole n)) ^ N * (Φ (pole N)) ^ (S - N) * 1 := by
              dsimp only [C_tail]; rw [mul_pow, mul_pow, mul_pow]; ring
          _ ≤ C_tail * (Φ (pole n)) ^ N * (Φ (pole N)) ^ (S - N) *
                (Φ (pole n) / Φ (pole (N + ν))) ^ (S - N) :=
              mul_le_mul_of_nonneg_left hge_one
                (mul_nonneg (mul_nonneg hCt_nn (pow_nonneg hφn_pos.le N))
                  (pow_nonneg (hΦ_pos (pole N)).le _))
          _ = (C_tail * q ^ (S - N)) * ((Φ (pole n)) ^ N * (Φ (pole n)) ^ (S - N)) := by
              linear_combination C_tail * (Φ (pole n)) ^ N * (-hq_pow)
          _ = (C_tail * q ^ (S - N)) * (Φ (pole n)) ^ S := by rw [← pow_add, hSN]
      rw [div_le_div_iff₀ (pow_pos hφn_pos S) (pow_pos (hΦ_pos (pole N)) S)]
      exact h1.trans (mul_le_mul_of_nonneg_right htail (pow_nonneg hφn_pos.le S))
  calc ‖P.eval (pole n)‖ / ‖(Lagrange.nodal (Ξ S) id).eval (pole n)‖
      ≤ ‖P.eval (pole n)‖ / (Φ (pole n) / (1 + ε)) ^ S :=
        div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) (hnod (pole n) (hmono hn))
    _ = (1 + ε) ^ S * (‖P.eval (pole n)‖ / (Φ (pole n)) ^ S) := by
        rw [div_pow, div_div_eq_mul_div]; ring
    _ ≤ (1 + ε) ^ S * (‖P.eval (pole N)‖ / (Φ (pole N)) ^ S) :=
        mul_le_mul_of_nonneg_left hratio_le (by positivity)
    _ = (1 + ε) ^ S * ‖P.eval (pole N)‖ / (Φ (pole N)) ^ S := (mul_div_assoc _ _ _).symm

/-- Strict-gap (`ν = 1`, `Φ (pole N) < Φ (pole (N + 1))`) specialization of the sharp monic
pole-product tail supremum bound. -/
theorem IsNodalPotential.eventually_prod_sub_div_norm_nodal_le_of_lt {K : Set ℂ}
    {Ξ : ℕ → Finset ℂ} {Φ : ℂ → ℝ} (h : IsNodalPotential K Ξ Φ) {pole : ℕ → ℂ}
    (hpole_inj : Function.Injective pole) (hpole : Tendsto (fun n ↦ ‖pole n‖) atTop atTop)
    (hmono : Monotone fun n ↦ Φ (pole n)) {N : ℕ} (hN_pot : sSup (Φ '' K) < Φ (pole N))
    (hgap : Φ (pole N) < Φ (pole (N + 1))) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ S : ℕ in atTop, ∀ n : ℕ, N ≤ n →
      ‖(∏ j : Fin N, (X - C (pole j.1))).eval (pole n)‖ /
          ‖(Lagrange.nodal (Ξ S) id).eval (pole n)‖ ≤
        (1 + ε) ^ S * ‖(∏ j : Fin N, (X - C (pole j.1))).eval (pole N)‖ /
          (Φ (pole N)) ^ S :=
  h.eventually_prod_sub_div_norm_nodal_le hpole_inj hpole hmono hN_pot hgap
    (fun m hm1 hm2 ↦ le_of_eq (congrArg
      (fun k ↦ ‖(∏ j : Fin N, (X - C (pole j.1))).eval (pole k)‖) (by omega))) hε

/-- No finite subset `K ⊆ ℂ` admits an `IsNodalPotential` triple with distinct-node `Finset`s. -/
theorem not_isNodalPotential_of_finite {K : Set ℂ} (hfin : K.Finite) (Ξ : ℕ → Finset ℂ)
    (Φ : ℂ → ℝ) : ¬ IsNodalPotential K Ξ Φ := by
  rintro ⟨_, _, hΞ_card, _⟩
  let S : ℕ := hfin.toFinset.card + 1
  obtain ⟨hcard, hsub⟩ := hΞ_card S (Nat.succ_pos _)
  have hle : (Ξ S).card ≤ hfin.toFinset.card :=
    Finset.card_le_card fun z hz ↦ hfin.mem_toFinset.mpr (hsub hz)
  omega

/-- Concrete positive witness for `IsNodalPotential` on the closed unit disc in `ℂ`. -/
theorem exists_isNodalPotential_witness :
    ∃ (K : Set ℂ) (Ξ : ℕ → Finset ℂ) (Φ : ℂ → ℝ), IsNodalPotential K Ξ Φ :=
  ⟨Metric.closedBall 0 1, Complex.fejerFinset (Metric.closedBall 0 1),
    Complex.exteriorGreenPotential (Metric.closedBall 0 1),
    isNodalPotential_fejerFinset (Complex.isAdmissibleCompactDomain_closedBall 0 one_pos)⟩

/-- Concrete negative witness for `IsNodalPotential` on the closed unit disc in `ℂ`. -/
theorem exists_not_isNodalPotential_witness :
    ∃ (K : Set ℂ) (Ξ : ℕ → Finset ℂ) (Φ : ℂ → ℝ),
      IsCompact K ∧ K.Nonempty ∧ ¬ IsNodalPotential K Ξ Φ := by
  refine ⟨Metric.closedBall 0 1, Complex.fejerFinset (Metric.closedBall 0 1), fun _ ↦ 1,
    isCompact_closedBall 0 1, ⟨0, mem_closedBall_self zero_le_one⟩, ?_⟩
  rintro ⟨_, _, _, _, _, _, hlim, _⟩
  have hlim0 : Tendsto (fun z : ℂ ↦ (1 : ℝ) / ‖z‖) (cobounded ℂ) (𝓝 0) :=
    tendsto_norm_cobounded_atTop.inv_tendsto_atTop.congr fun z ↦ (one_div ‖z‖).symm
  have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique hlim0 hlim
  norm_num at h01

end NodalPotential

/-! ### Section 4: Abstract parametric problems, normal eigenvalues, and Helmholtz realizations -/

section ParametricRealizations

/-- `u : P → V` is the unique parametric solution map of `F : P → V → W` over `K_star : Set P` if
for every `μ ∈ K_star`, `F μ (u μ) = 0` and `u μ` is the unique zero of `F μ`. -/
def IsParametricSolution {P V W : Type*} [Zero W] (F : P → V → W) (u : P → V)
    (K_star : Set P) : Prop :=
  ∀ μ ∈ K_star, F μ (u μ) = 0 ∧ ∀ w : V, F μ w = 0 → w = u μ

/-- Unapplied unfolding equation for `IsParametricSolution`. -/
theorem isParametricSolution_def {P V W : Type*} [Zero W] :
    IsParametricSolution (P := P) (V := V) (W := W) =
      fun F u K_star ↦ ∀ μ ∈ K_star, F μ (u μ) = 0 ∧ ∀ w : V, F μ w = 0 → w = u μ := rfl

@[simp, grind =]
theorem isParametricSolution_iff {P V W : Type*} [Zero W] (F : P → V → W) (u : P → V)
    (K_star : Set P) :
    IsParametricSolution F u K_star ↔
      ∀ μ ∈ K_star, F μ (u μ) = 0 ∧ ∀ w : V, F μ w = 0 → w = u μ := Iff.rfl

/-- Normal linear operator `v ↦ ∑ j, (eig j * ⟪e j, v⟫_ℂ) • e j` associated with a finite
orthonormal basis `e : OrthonormalBasis ι ℂ V` and eigenvalue tuple `eig : ι → ℂ`. -/
noncomputable def normalEigenLinearMap {ι V : Type*} [Fintype ι] [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] (e : OrthonormalBasis ι ℂ V) (eig : ι → ℂ) : V →ₗ[ℂ] V where
  toFun v := ∑ j : ι, (eig j * ⟪e j, v⟫_ℂ) • e j
  map_add' x y := by simp only [inner_add_right, mul_add, add_smul, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [inner_smul_right, RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [smul_smul]; congr 1; ring

/-- Unfolding equation for `normalEigenLinearMap`. -/
theorem normalEigenLinearMap_def {ι V : Type*} [Fintype ι] [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] (e : OrthonormalBasis ι ℂ V) (eig : ι → ℂ) (v : V) :
    normalEigenLinearMap e eig v = ∑ j : ι, (eig j * ⟪e j, v⟫_ℂ) • e j := rfl

@[simp, grind =]
theorem normalEigenLinearMap_apply {ι V : Type*} [Fintype ι] [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] (e : OrthonormalBasis ι ℂ V) (eig : ι → ℂ) (v : V) :
    normalEigenLinearMap e eig v = ∑ j : ι, (eig j * ⟪e j, v⟫_ℂ) • e j := rfl

/-- Pairwise orthogonality of the spectral residues `j ↦ ⟪e j, b⟫_ℂ • e j`. -/
theorem pairwise_orthogonal_normalEigenResidues {ι V : Type*} [Fintype ι] [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] (e : OrthonormalBasis ι ℂ V) (b : V) :
    Pairwise fun i j ↦ ⟪⟪e i, b⟫_ℂ • e i, ⟪e j, b⟫_ℂ • e j⟫_ℂ = 0 :=
  fun _ _ hij ↦ by simp only [inner_smul_left, inner_smul_right, e.inner_eq_zero hij, mul_zero]

/-- Normal eigenvalue resolvent characterization: if `A : V →ₗ[ℂ] V` satisfies
`A v = ∑ j, (eig j * ⟪e j, v⟫_ℂ) • e j` in an orthonormal basis `e : OrthonormalBasis ι ℂ V`, then
for every `μ ∉ Set.range eig`, `(A - μ • LinearMap.id) w = b` holds if and only if
`w = meromorphicPoleMap eig (fun j ↦ ⟪e j, b⟫_ℂ • e j) μ`. -/
theorem normalEigen_sub_smul_id_eq_iff {ι V : Type*} [Fintype ι] [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] (e : OrthonormalBasis ι ℂ V) (eig : ι → ℂ) {A : V →ₗ[ℂ] V}
    (hA : ∀ v : V, A v = ∑ j : ι, (eig j * ⟪e j, v⟫_ℂ) • e j) (b : V) {μ : ℂ}
    (hμ : μ ∉ Set.range eig) (w : V) :
    (A - μ • (LinearMap.id : V →ₗ[ℂ] V)) w = b ↔
      w = meromorphicPoleMap eig (fun j ↦ ⟪e j, b⟫_ℂ • e j) μ := by
  have hsub : ∀ v : V, (A - μ • (LinearMap.id : V →ₗ[ℂ] V)) v =
      ∑ j : ι, ((eig j - μ) * ⟪e j, v⟫_ℂ) • e j := fun v ↦ by
    have hμv : μ • v = ∑ j : ι, (μ * ⟪e j, v⟫_ℂ) • e j := by
      conv_lhs => rw [← e.sum_repr' v]
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ smul_smul _ _ _
    rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, hA v, hμv,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [← sub_smul, sub_mul]
  have hmero : meromorphicPoleMap eig (fun j ↦ ⟪e j, b⟫_ℂ • e j) μ =
      ∑ j : ι, ((eig j - μ)⁻¹ * ⟪e j, b⟫_ℂ) • e j := by
    rw [meromorphicPoleMap_eq_sum]; exact Finset.sum_congr rfl fun _ _ ↦ smul_smul _ _ _
  have hcoeff : ∀ (c : ι → ℂ) (k : ι), ⟪e k, ∑ j : ι, c j • e j⟫_ℂ = c k := fun c k ↦ by
    classical
    simp only [inner_sum, inner_smul_right, e.inner_eq_ite, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  constructor
  · intro heq
    rw [hsub w] at heq
    rw [hmero, ← e.sum_repr' w]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk_ne : eig k - μ ≠ 0 := sub_ne_zero.mpr fun h0 ↦ hμ ⟨k, h0⟩
    have hinner := congrArg (fun x : V ↦ ⟪e k, x⟫_ℂ) heq
    rw [hcoeff (fun j ↦ (eig j - μ) * ⟪e j, w⟫_ℂ) k] at hinner
    have hkw : ⟪e k, w⟫_ℂ = (eig k - μ)⁻¹ * ⟪e k, b⟫_ℂ := by
      rw [← hinner, ← mul_assoc, inv_mul_cancel₀ hk_ne, one_mul]
    rw [hkw]
  · rintro rfl
    rw [hsub, hmero]
    conv_rhs => rw [← e.sum_repr' b]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj_ne : eig j - μ ≠ 0 := sub_ne_zero.mpr fun h0 ↦ hμ ⟨j, h0⟩
    rw [hcoeff (fun i ↦ (eig i - μ)⁻¹ * ⟪e i, b⟫_ℂ) j, ← mul_assoc, mul_inv_cancel₀ hj_ne, one_mul]

/-- `meromorphicPoleMap eig (fun j ↦ ⟪e j, b⟫_ℂ • e j)` is the unique parametric solution map of
`(normalEigenLinearMap e eig - μ • id) w - b = 0` over `(Set.range eig)ᶜ`. -/
theorem isParametricSolution_normalEigenLinearMap {ι V : Type*} [Fintype ι]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] (e : OrthonormalBasis ι ℂ V) (eig : ι → ℂ)
    (b : V) :
    IsParametricSolution
      (fun (μ : ℂ) (w : V) ↦ (normalEigenLinearMap e eig - μ • (LinearMap.id : V →ₗ[ℂ] V)) w - b)
      (meromorphicPoleMap eig (fun j ↦ ⟪e j, b⟫_ℂ • e j))
      (Set.range eig)ᶜ := fun _ hμ ↦
  ⟨sub_eq_zero.mpr ((normalEigen_sub_smul_id_eq_iff e eig
      (normalEigenLinearMap_apply e eig) b hμ _).mpr rfl),
    fun w hw ↦ (normalEigen_sub_smul_id_eq_iff e eig
      (normalEigenLinearMap_apply e eig) b hμ w).mp (sub_eq_zero.mp hw)⟩

/-- Pairwise orthogonality in `ℓ²(ℕ, ℂ)` of the Helmholtz residues
`k ↦ f k • lp.single 2 k 1`. -/
theorem pairwise_orthogonal_helmholtzResidues (f : lp (fun _ : ℕ ↦ ℂ) 2) :
    Pairwise fun j k ↦
      ⟪f j • (lp.single 2 j (1 : ℂ) : lp (fun _ : ℕ ↦ ℂ) 2),
        f k • (lp.single 2 k (1 : ℂ) : lp (fun _ : ℕ ↦ ℂ) 2)⟫_ℂ = 0 := by
  intro j k hjk
  change ⟪f j • (lp.single 2 j (1 : ℂ) : lp (fun _ : ℕ ↦ ℂ) 2),
    f k • (lp.single 2 k (1 : ℂ) : lp (fun _ : ℕ ↦ ℂ) 2)⟫_ℂ = 0
  have h0 : (lp.single (E := fun _ : ℕ ↦ ℂ) 2 k (1 : ℂ)) j = 0 := by
    simp [lp.single_apply, Ne.symm hjk]
  rw [inner_smul_left, inner_smul_right, lp.inner_single_left, h0, inner_zero_right, mul_zero,
    mul_zero]

/-- Exact `HasSum` Parseval identity `∑' k, ‖f k • lp.single 2 k 1‖ ^ 2 = ‖f‖ ^ 2` in `ℓ²(ℕ, ℂ)`. -/
theorem hasSum_norm_helmholtzResidues_sq (f : lp (fun _ : ℕ ↦ ℂ) 2) :
    HasSum (fun k : ℕ ↦ ‖f k • (lp.single 2 k (1 : ℂ) : lp (fun _ : ℕ ↦ ℂ) 2)‖ ^ 2) (‖f‖ ^ 2) := by
  have hp : 0 < (2 : ℝ≥0∞).toReal := by simp
  have hp2 : (0 : ℝ≥0∞) < 2 := zero_lt_two
  convert lp.hasSum_norm hp f using 1
  · ext k; rw [norm_smul, lp.norm_single hp2, norm_one, mul_one]; norm_cast
  · norm_cast

/-- Square-summability of the Helmholtz residues `k ↦ f k • lp.single 2 k 1` in `ℓ²(ℕ, ℂ)`. -/
theorem summable_norm_helmholtzResidues_sq (f : lp (fun _ : ℕ ↦ ℂ) 2) :
    Summable fun k : ℕ ↦ ‖f k • (lp.single 2 k (1 : ℂ) : lp (fun _ : ℕ ↦ ℂ) 2)‖ ^ 2 :=
  (hasSum_norm_helmholtzResidues_sq f).summable

/-- Total squared-norm identity `∑' k, ‖f k • lp.single 2 k 1‖ ^ 2 = ‖f‖ ^ 2` in `ℓ²(ℕ, ℂ)`. -/
theorem tsum_norm_helmholtzResidues_sq (f : lp (fun _ : ℕ ↦ ℂ) 2) :
    (∑' k : ℕ, ‖f k • (lp.single 2 k (1 : ℂ) : lp (fun _ : ℕ ↦ ℂ) 2)‖ ^ 2) = ‖f‖ ^ 2 :=
  (hasSum_norm_helmholtzResidues_sq f).tsum_eq

/-- Modewise Helmholtz resolvent characterization on `ℓ²(ℕ, ℂ)`: if `‖eig k‖ → +∞` as `k → ∞` and
`μ ∉ Set.range eig`, then `(∀ k : ℕ, (eig k - μ) * w k = f k)` holds if and only if
`w = meromorphicPoleMap eig (fun k ↦ f k • lp.single 2 k 1) μ`. -/
theorem helmholtz_modewise_eq_iff {eig : ℕ → ℂ}
    (heig : Tendsto (fun k ↦ ‖eig k‖) atTop atTop) (f : lp (fun _ : ℕ ↦ ℂ) 2) {μ : ℂ}
    (hμ : μ ∉ Set.range eig) (w : lp (fun _ : ℕ ↦ ℂ) 2) :
    (∀ k : ℕ, (eig k - μ) * w k = f k) ↔
      w = meromorphicPoleMap eig
        (fun k ↦ f k • (lp.single 2 k (1 : ℂ) : lp (fun _ : ℕ ↦ ℂ) 2)) μ := by
  have heig_cof : Tendsto (fun k ↦ ‖eig k‖) cofinite atTop :=
    Nat.cofinite_eq_atTop.symm ▸ heig
  let v : ℕ → lp (fun _ : ℕ ↦ ℂ) 2 := fun k ↦ f k • lp.single 2 k (1 : ℂ)
  have hsum : Summable (fun k : ℕ ↦ (eig k - μ)⁻¹ • v k) :=
    summable_meromorphicPoleMap_of_orthogonal heig_cof
      (pairwise_orthogonal_helmholtzResidues f) (summable_norm_helmholtzResidues_sq f) hμ
  have hcoord : ∀ m : ℕ, (meromorphicPoleMap eig v μ) m = (eig m - μ)⁻¹ * f m := fun m ↦ by
    let e_m : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 m (1 : ℂ)
    have heval : ∀ x : lp (fun _ : ℕ ↦ ℂ) 2, ⟪e_m, x⟫_ℂ = x m := fun x ↦ by
      rw [lp.inner_single_left, RCLike.inner_apply, map_one, mul_one]
    have htsum : ⟪e_m, ∑' k : ℕ, (eig k - μ)⁻¹ • v k⟫_ℂ =
        ∑' k : ℕ, ⟪e_m, (eig k - μ)⁻¹ • v k⟫_ℂ := (innerSL ℂ e_m).map_tsum hsum
    rw [← heval (meromorphicPoleMap eig v μ), meromorphicPoleMap_apply, htsum, tsum_eq_single m]
    · rw [heval]; simp only [v, lp.coeFn_smul, Pi.smul_apply, lp.single_apply,
        Pi.single_eq_same, smul_eq_mul, mul_one]
    · intro k hkm; rw [heval]; simp only [v, lp.coeFn_smul, Pi.smul_apply, lp.single_apply,
        Pi.single_eq_of_ne (Ne.symm hkm), smul_eq_mul, mul_zero]
  constructor
  · intro hw; refine lp.ext (funext fun m ↦ ?_)
    have hm_ne : eig m - μ ≠ 0 := sub_ne_zero.mpr fun h0 ↦ hμ ⟨m, h0⟩
    rw [hcoord m, ← hw m, ← mul_assoc, inv_mul_cancel₀ hm_ne, one_mul]
  · rintro rfl k
    rw [hcoord k, ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr fun h0 ↦ hμ ⟨k, h0⟩), one_mul]

/-- Modewise Helmholtz residual `fun k ↦ (eig k - μ) * w k - f k` on `ℓ²(ℕ, ℂ)`. -/
def helmholtzModeResidual (eig : ℕ → ℂ) (f : lp (fun _ : ℕ ↦ ℂ) 2) (μ : ℂ)
    (w : lp (fun _ : ℕ ↦ ℂ) 2) : ℕ → ℂ :=
  fun k ↦ (eig k - μ) * w k - f k

/-- Unapplied unfolding equation for `helmholtzModeResidual`. -/
theorem helmholtzModeResidual_def :
    helmholtzModeResidual = fun eig f μ w k ↦ (eig k - μ) * w k - f k := rfl

@[simp, grind =]
theorem helmholtzModeResidual_apply (eig : ℕ → ℂ) (f : lp (fun _ : ℕ ↦ ℂ) 2) (μ : ℂ)
    (w : lp (fun _ : ℕ ↦ ℂ) 2) (k : ℕ) :
    helmholtzModeResidual eig f μ w k = (eig k - μ) * w k - f k := rfl

/-- `meromorphicPoleMap eig (fun k ↦ f k • lp.single 2 k 1)` is the unique parametric solution map
of `helmholtzModeResidual eig f` over `(Set.range eig)ᶜ`. -/
theorem isParametricSolution_helmholtzModeResidual {eig : ℕ → ℂ}
    (heig : Tendsto (fun k ↦ ‖eig k‖) atTop atTop) (f : lp (fun _ : ℕ ↦ ℂ) 2) :
    IsParametricSolution (helmholtzModeResidual eig f)
      (meromorphicPoleMap eig
        (fun k ↦ f k • (lp.single 2 k (1 : ℂ) : lp (fun _ : ℕ ↦ ℂ) 2)))
      (Set.range eig)ᶜ := by
  intro μ hμ
  have hzero_iff : ∀ w : lp (fun _ : ℕ ↦ ℂ) 2,
      helmholtzModeResidual eig f μ w = 0 ↔ ∀ k : ℕ, (eig k - μ) * w k = f k := fun w ↦
    funext_iff.trans (forall_congr' fun _ ↦ sub_eq_zero)
  exact ⟨(hzero_iff _).mpr ((helmholtz_modewise_eq_iff heig f hμ _).mpr rfl),
    fun w hw ↦ (helmholtz_modewise_eq_iff heig f hμ w).mp ((hzero_iff w).mp hw)⟩

/-- Concrete positive witness for `IsParametricSolution` on `EuclideanSpace ℂ (Fin 2)`. -/
theorem exists_isParametricSolution_witness :
    ∃ (F : ℂ → EuclideanSpace ℂ (Fin 2) → EuclideanSpace ℂ (Fin 2))
      (u : ℂ → EuclideanSpace ℂ (Fin 2)) (K_star : Set ℂ),
      K_star.Nonempty ∧ IsParametricSolution F u K_star := by
  let e := EuclideanSpace.basisFun (Fin 2) ℂ
  let eig : Fin 2 → ℂ := ![1, 2]
  let b : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  let idE : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) := LinearMap.id
  refine ⟨fun μ w ↦ (normalEigenLinearMap e eig - μ • idE) w - b,
    meromorphicPoleMap eig (fun j ↦ ⟪e j, b⟫_ℂ • e j), (Set.range eig)ᶜ,
    ⟨0, ?_⟩, isParametricSolution_normalEigenLinearMap e eig b⟩
  rintro ⟨i, hi⟩; fin_cases i <;> simp [eig] at hi

/-- Concrete negative witness for `IsParametricSolution` on `EuclideanSpace ℂ (Fin 2)`. -/
theorem exists_not_isParametricSolution_witness :
    ∃ (F : ℂ → EuclideanSpace ℂ (Fin 2) → EuclideanSpace ℂ (Fin 2))
      (u : ℂ → EuclideanSpace ℂ (Fin 2)) (K_star : Set ℂ),
      K_star.Nonempty ∧ ¬ IsParametricSolution F u K_star := by
  let b : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  refine ⟨fun _ _ ↦ b, fun _ ↦ 0, Set.univ, Set.univ_nonempty, fun h ↦ ?_⟩
  have hc := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) (h 0 (Set.mem_univ 0)).1
  simp [b] at hc

end ParametricRealizations

end Papers.arxiv_1905_12954
