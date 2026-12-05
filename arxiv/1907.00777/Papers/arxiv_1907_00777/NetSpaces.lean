module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: AR. Murugan, J. Dianavinnarasi, C. Ganesa
   Moorthy, "Statistical convergence of nets through directed sets", arXiv:1907.00777,
   https://arxiv.org/abs/1907.00777, DOI: https://doi.org/10.32323/ujma.539127. Original paper
   copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.LocallyConvex.BoundedNetSpace
public import Papers.arxiv_1907_00777.StatCauchy

import Mathlib.Tactic.NormNum

/-!
# Bounded Net Spaces (Murugan–Dianavinnarasi–Moorthy, Section 5)

Formalization of Section 5 of AR. Murugan, J. Dianavinnarasi, and C. Ganesa Moorthy,
*Statistical convergence of nets through directed sets* (`arXiv:1907.00777`), covering the
topological vector space `BoundedNetSpace 𝕜 D X` (`M`) of bounded nets in a TVS `X` over `𝕜`
(`ℝ` or `ℂ`), its statistical subspaces (`M_cy`, `M_ct`, `M_0`), the gauges `recipGauge`
(`p_U`), `minkowskiGauge` (`q_U`), uniform boxes `uniformBoxNhds` (`B_U`), repaired neighborhoods
`correctedNetNhds` (`{x ∈ M | 1 < p_U(x)}`), basis equivalence, TVS structure, completeness,
closedness of `M_cy`, `M_ct`, `M_0`, and concrete `ℕ+ → ℝ` and `DivPNat → ℝ` witnesses.

## Source correspondence (`main.tex`)

- Spaces & subspaces (`ll. 349–355`): `BoundedNetSpace`, `statCauchySubspace`,
  `statConvergentSubspace`, `statNullSubspace`, membership characterizations, `M_0 ≤ M_ct ≤ M_cy`.
- Gauges & local bases (`ll. 356–366`): `recipGauge`, `minkowskiGauge`, `uniformBoxNhds`,
  `correctedNetNhds`, `recipGauge_eq_inv_minkowskiGauge`,
  `correctedNetNhds_eq_minkowskiGauge_lt_one`, `uniformBox_half_subset_correctedNetNhds`,
  `correctedNetNhds_subset_uniformBox`, zero neighborhood bases, `not_mem_recipGauge_lt_one_zero`.
- TVS structure, completeness & closedness (`l. 366`): `boundedNetSpace_continuousAdd`,
  `boundedNetSpace_continuousSMul`, `boundedNetSpace_isTopologicalAddGroup`,
  `boundedNetSpace_t2Space`, `isClosed_statCauchySubspace`, `boundedNetSpace_completeSpace`,
  `isClosed_statConvergentSubspace`, `isClosed_statNullSubspace`.
- Domain witnesses: `pnat_boundedNetSpace_witnesses`, `divPNat_boundedNetSpace_witnesses`.

## Formalization notes

In `main.tex:364–366`, the compiled paper defines `N_U = {x ∈ M | p_U(x) < 1}` and asserts that
the sets `N_U` form a local base at `0` in `M`. Since `p_U(0) = ⊤`, `0 ∉ N_U` and `N_U ∉ 𝓝 0`
(`not_mem_recipGauge_lt_one_zero`); the intended neighborhood basis is `correctedNetNhds`
(`{x ∈ M | 1 < p_U(x)} = {x ∈ M | q_U(x) < 1}`). See `Papers/arxiv_1907_00777/Errata.lean` and
`README.md` (`## Formalization Notes`) for full counterexamples.
-/

public section

namespace Papers.arxiv_1907_00777

open Filter PaperLib.Order Set
open scoped Pointwise Topology Uniformity ENNReal PaperLib.Order

/-! ### Spaces and statistical subspaces (`ll. 349–355`) -/

section SpacesAndSubspaces

/-- The `𝕜`-linear space `M` of von Neumann bounded nets `D → X` endowed with the topology of
uniform convergence on `D`. -/
abbrev BoundedNetSpace (𝕜 D X : Type*) [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [TopologicalSpace X] [ContinuousSMul 𝕜 X] [ContinuousAdd X] :
    Submodule 𝕜 (UniformFun D X) :=
  PaperLib.UniformFun.boundedNetSubmodule 𝕜 D X

/-- The linear subspace `M_cy` of statistically Cauchy bounded nets in `BoundedNetSpace 𝕜 D X`. -/
abbrev statCauchySubspace (𝕜 D X : Type*) [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [UniformSpace X] [IsUniformAddGroup X] [ContinuousSMul 𝕜 X]
    [Preorder D] [HasFiniteIic D] [Nonempty D] [IsDirectedOrder D] :
    Submodule 𝕜 (BoundedNetSpace 𝕜 D X) :=
  PaperLib.UniformFun.statCauchySubmodule 𝕜 D X

/-- The linear subspace `M_ct` of statistically convergent bounded nets in
`BoundedNetSpace 𝕜 D X`. -/
abbrev statConvergentSubspace (𝕜 D X : Type*) [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [UniformSpace X] [IsUniformAddGroup X] [ContinuousSMul 𝕜 X]
    [Preorder D] [HasFiniteIic D] :
    Submodule 𝕜 (BoundedNetSpace 𝕜 D X) :=
  PaperLib.UniformFun.statConvergentSubmodule 𝕜 D X

/-- The linear subspace `M_0` of bounded nets converging statistically to `0` in
`BoundedNetSpace 𝕜 D X`. -/
abbrev statNullSubspace (𝕜 D X : Type*) [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [UniformSpace X] [IsUniformAddGroup X] [ContinuousSMul 𝕜 X]
    [Preorder D] [HasFiniteIic D] :
    Submodule 𝕜 (BoundedNetSpace 𝕜 D X) :=
  PaperLib.UniformFun.statNullSubmodule 𝕜 D X

/-- Membership in `BoundedNetSpace 𝕜 D X` means the range of the net is von Neumann bounded in
`X`. -/
theorem mem_boundedNetSpace_iff {𝕜 D X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [TopologicalSpace X] [ContinuousSMul 𝕜 X] [ContinuousAdd X] {x : UniformFun D X} :
    x ∈ BoundedNetSpace 𝕜 D X ↔ Bornology.IsVonNBounded 𝕜 (Set.range (UniformFun.toFun x)) :=
  PaperLib.UniformFun.mem_boundedNetSubmodule_iff 𝕜 D X

/-- Membership in `statCauchySubspace 𝕜 D X` is equivalent to `IsStatCauchyNet`. -/
theorem mem_statCauchySubspace_iff {𝕜 D X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [UniformSpace X] [IsUniformAddGroup X] [ContinuousSMul 𝕜 X]
    [Preorder D] [HasFiniteIic D] [Nonempty D] [IsDirectedOrder D]
    {x : BoundedNetSpace 𝕜 D X} :
    x ∈ statCauchySubspace 𝕜 D X ↔ IsStatCauchyNet (UniformFun.toFun (x : UniformFun D X)) :=
  PaperLib.UniformFun.mem_statCauchySubmodule_iff 𝕜 D X

/-- Membership in `statConvergentSubspace 𝕜 D X` is equivalent to existence of a statistical limit
in `X` via `IsStatConvergent`. -/
theorem mem_statConvergentSubspace_iff {𝕜 D X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [UniformSpace X] [IsUniformAddGroup X] [ContinuousSMul 𝕜 X]
    [Preorder D] [HasFiniteIic D] {x : BoundedNetSpace 𝕜 D X} :
    x ∈ statConvergentSubspace 𝕜 D X ↔
      ∃ l : X, IsStatConvergent (UniformFun.toFun (x : UniformFun D X)) l :=
  PaperLib.UniformFun.mem_statConvergentSubmodule_iff 𝕜 D X

/-- Membership in `statNullSubspace 𝕜 D X` is equivalent to `IsStatConvergent _ 0`. -/
theorem mem_statNullSubspace_iff {𝕜 D X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [UniformSpace X] [IsUniformAddGroup X] [ContinuousSMul 𝕜 X]
    [Preorder D] [HasFiniteIic D] {x : BoundedNetSpace 𝕜 D X} :
    x ∈ statNullSubspace 𝕜 D X ↔
      IsStatConvergent (UniformFun.toFun (x : UniformFun D X)) 0 :=
  PaperLib.UniformFun.mem_statNullSubmodule_iff 𝕜 D X

/-- Every statistically null bounded net is statistically convergent (`M_0 ≤ M_ct`). -/
theorem statNullSubspace_le_statConvergentSubspace (𝕜 D X : Type*) [RCLike 𝕜] [AddCommGroup X]
    [Module 𝕜 X] [UniformSpace X] [IsUniformAddGroup X] [ContinuousSMul 𝕜 X]
    [Preorder D] [HasFiniteIic D] :
    statNullSubspace 𝕜 D X ≤ statConvergentSubspace 𝕜 D X :=
  PaperLib.UniformFun.statNullSubmodule_le_statConvergentSubmodule 𝕜 D X

/-- Every statistically convergent bounded net is statistically Cauchy (`M_ct ≤ M_cy`). -/
theorem statConvergentSubspace_le_statCauchySubspace (𝕜 D X : Type*) [RCLike 𝕜] [AddCommGroup X]
    [Module 𝕜 X] [UniformSpace X] [IsUniformAddGroup X] [ContinuousSMul 𝕜 X]
    [Preorder D] [HasFiniteIic D] [Nonempty D] [IsDirectedOrder D] :
    statConvergentSubspace 𝕜 D X ≤ statCauchySubspace 𝕜 D X :=
  PaperLib.UniformFun.statConvergentSubmodule_le_statCauchySubmodule 𝕜 D X

end SpacesAndSubspaces

/-! ### Gauges and local neighborhood bases (`ll. 356–366`) -/

section GaugesAndBases

/-- Extended reciprocal gauge `p_U(x) = sup {λ ≥ 0 | ∀ α, λ • x α ∈ U}` in `ℝ≥0∞` on
`BoundedNetSpace 𝕜 D X`. -/
noncomputable abbrev recipGauge (𝕜 D X : Type*) [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [UniformSpace X] [IsUniformAddGroup X] [ContinuousSMul 𝕜 X]
    (U : Set X) (x : BoundedNetSpace 𝕜 D X) : ℝ≥0∞ :=
  PaperLib.UniformFun.netRecipGauge 𝕜 D X U x

/-- Minkowski gauge `q_U(x) = inf {r > 0 | ∀ α, x α ∈ r • U}` on `BoundedNetSpace 𝕜 D X`. -/
noncomputable abbrev minkowskiGauge (𝕜 D X : Type*) [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [UniformSpace X] [IsUniformAddGroup X] [ContinuousSMul 𝕜 X]
    (U : Set X) (x : BoundedNetSpace 𝕜 D X) : ℝ :=
  PaperLib.UniformFun.netGauge 𝕜 D X U x

/-- Uniform box neighborhood `B_U = {x ∈ M | ∀ α, x α ∈ U}` in `BoundedNetSpace 𝕜 D X`. -/
abbrev uniformBoxNhds (𝕜 D X : Type*) [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [UniformSpace X] [IsUniformAddGroup X] [ContinuousSMul 𝕜 X]
    (U : Set X) : Set (BoundedNetSpace 𝕜 D X) :=
  PaperLib.UniformFun.uniformBox 𝕜 D X U

/-- Unfolding formula for `recipGauge`. -/
theorem recipGauge_def (𝕜 D X : Type*) [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [UniformSpace X] [IsUniformAddGroup X] [ContinuousSMul 𝕜 X]
    (U : Set X) (x : BoundedNetSpace 𝕜 D X) :
    recipGauge 𝕜 D X U x =
      ⨆ r ∈ {r : ℝ | 0 ≤ r ∧ ∀ α : D, (r : 𝕜) • UniformFun.toFun (x : UniformFun D X) α ∈ U},
        ENNReal.ofReal r :=
  PaperLib.UniformFun.netRecipGauge_def 𝕜 D X U x

/-- Corrected reciprocal-gauge neighborhood `{x ∈ M | 1 < p_U(x)}` repairing the `< 1` vs `> 1`
typo in `main.tex:364`. -/
@[expose] def correctedNetNhds (𝕜 D X : Type*) [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [UniformSpace X] [IsUniformAddGroup X] [ContinuousSMul 𝕜 X]
    (U : Set X) : Set (BoundedNetSpace 𝕜 D X) :=
  {x : BoundedNetSpace 𝕜 D X | (1 : ℝ≥0∞) < recipGauge 𝕜 D X U x}

/-- Unfolding formula for `correctedNetNhds`. -/
theorem correctedNetNhds_def (𝕜 D X : Type*) [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [UniformSpace X] [IsUniformAddGroup X] [ContinuousSMul 𝕜 X] (U : Set X) :
    correctedNetNhds 𝕜 D X U =
      {x : BoundedNetSpace 𝕜 D X | (1 : ℝ≥0∞) < recipGauge 𝕜 D X U x} :=
  rfl

/-- Membership characterization for `correctedNetNhds`. -/
@[simp]
theorem mem_correctedNetNhds_iff {𝕜 D X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [UniformSpace X] [IsUniformAddGroup X] [ContinuousSMul 𝕜 X]
    {U : Set X} {x : BoundedNetSpace 𝕜 D X} :
    x ∈ correctedNetNhds 𝕜 D X U ↔ (1 : ℝ≥0∞) < recipGauge 𝕜 D X U x :=
  Iff.rfl

/-- Reciprocal duality `p_U(x) = q_U(x)⁻¹` in `ℝ≥0∞` for balanced neighborhoods `U ∈ 𝓝 0`. -/
theorem recipGauge_eq_inv_minkowskiGauge {𝕜 D X : Type*} [RCLike 𝕜] [AddCommGroup X]
    [Module 𝕜 X] [UniformSpace X] [IsUniformAddGroup X] [ContinuousSMul 𝕜 X]
    {U : Set X} (hU : U ∈ 𝓝 (0 : X)) (hUbal : Balanced 𝕜 U) (x : BoundedNetSpace 𝕜 D X) :
    recipGauge 𝕜 D X U x = (ENNReal.ofReal (minkowskiGauge 𝕜 D X U x))⁻¹ :=
  PaperLib.UniformFun.netRecipGauge_eq_inv hU hUbal x

/-- Identification of the corrected superlevel set `{x ∈ M | 1 < p_U(x)}` with the Minkowski unit
ball `{x ∈ M | q_U(x) < 1}` for balanced `U ∈ 𝓝 0`. -/
theorem correctedNetNhds_eq_minkowskiGauge_lt_one {𝕜 D X : Type*} [RCLike 𝕜] [AddCommGroup X]
    [Module 𝕜 X] [UniformSpace X] [IsUniformAddGroup X] [ContinuousSMul 𝕜 X]
    {U : Set X} (hU : U ∈ 𝓝 (0 : X)) (hUbal : Balanced 𝕜 U) :
    correctedNetNhds 𝕜 D X U =
      {x : BoundedNetSpace 𝕜 D X | minkowskiGauge 𝕜 D X U x < 1} := by
  rw [correctedNetNhds_def]
  exact (PaperLib.UniformFun.netGauge_lt_one_eq_netRecipGauge hU hUbal).symm

/-- Inclusion `B_{(1/2) • U} ⊆ {x ∈ M | 1 < p_U(x)}`. -/
theorem uniformBox_half_subset_correctedNetNhds {𝕜 D X : Type*} [RCLike 𝕜] [AddCommGroup X]
    [Module 𝕜 X] [UniformSpace X] [IsUniformAddGroup X] [ContinuousSMul 𝕜 X] (U : Set X) :
    uniformBoxNhds 𝕜 D X (((2⁻¹ : ℝ) : 𝕜) • U) ⊆ correctedNetNhds 𝕜 D X U := by
  intro x hx
  rw [PaperLib.UniformFun.mem_uniformBox_iff] at hx
  have hmem : (2 : ℝ) ∈ {r : ℝ | 0 ≤ r ∧ ∀ α : D,
      (r : 𝕜) • UniformFun.toFun (x : UniformFun D X) α ∈ U} := by
    refine ⟨by norm_num, fun α ↦ ?_⟩
    obtain ⟨w, hwU, hw⟩ := Set.mem_smul_set.mp (hx α)
    have hmul : ((2 : ℝ) : 𝕜) * ((2⁻¹ : ℝ) : 𝕜) = 1 := by rw [← RCLike.ofReal_mul]; norm_num
    rwa [← hw, ← mul_smul, hmul, one_smul]
  rw [mem_correctedNetNhds_iff, recipGauge_def 𝕜 D X U x]
  exact lt_of_lt_of_le (by norm_num : (1 : ℝ≥0∞) < ENNReal.ofReal 2)
    (le_iSup_of_le (2 : ℝ) (le_iSup_of_le hmem le_rfl))

/-- Inclusion `{x ∈ M | 1 < p_U(x)} ⊆ B_U` for any balanced set `U`. -/
theorem correctedNetNhds_subset_uniformBox {𝕜 D X : Type*} [RCLike 𝕜] [AddCommGroup X]
    [Module 𝕜 X] [UniformSpace X] [IsUniformAddGroup X] [ContinuousSMul 𝕜 X]
    {U : Set X} (hUbal : Balanced 𝕜 U) :
    correctedNetNhds 𝕜 D X U ⊆ uniformBoxNhds 𝕜 D X U := by
  intro x hx
  rw [mem_correctedNetNhds_iff, recipGauge_def 𝕜 D X U x] at hx
  obtain ⟨r, hr_lt⟩ := lt_iSup_iff.mp hx
  obtain ⟨⟨_, hr_mem⟩, hr1⟩ := lt_iSup_iff.mp hr_lt
  have h1r : (1 : ℝ) < r := by
    by_contra! hle
    exact not_lt_of_ge (ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hle) hr1
  have hr_pos : 0 < r := zero_lt_one.trans h1r
  have hrk_ne : (r : 𝕜) ≠ 0 := by exact_mod_cast hr_pos.ne'
  have hinv_norm : ‖((r : 𝕜))⁻¹‖ ≤ 1 := by
    rw [norm_inv, RCLike.norm_ofReal, abs_of_pos hr_pos]
    exact inv_le_one_of_one_le₀ h1r.le
  rw [PaperLib.UniformFun.mem_uniformBox_iff]
  exact fun α ↦ by simpa only [inv_smul_smul₀ hrk_ne] using hUbal.smul_mem hinv_norm (hr_mem α)

/-- The uniform boxes `B_U` over balanced `U ∈ 𝓝 0` form a neighborhood basis at `0` in `M`. -/
theorem hasBasis_nhds_zero_uniformBox (𝕜 D X : Type*) [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [UniformSpace X] [IsUniformAddGroup X] [ContinuousSMul 𝕜 X] :
    (𝓝 (0 : BoundedNetSpace 𝕜 D X)).HasBasis
      (fun U : Set X ↦ U ∈ 𝓝 (0 : X) ∧ Balanced 𝕜 U) (uniformBoxNhds 𝕜 D X) :=
  PaperLib.UniformFun.boundedNetSubmodule.hasBasis_nhds_zero_uniformBox 𝕜 D X

/-- The Minkowski unit balls `{x ∈ M | q_U(x) < 1}` over balanced `U ∈ 𝓝 0` form a neighborhood
basis at `0` in `M`. -/
theorem hasBasis_nhds_zero_minkowskiGauge (𝕜 D X : Type*) [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [UniformSpace X] [IsUniformAddGroup X] [ContinuousSMul 𝕜 X] :
    (𝓝 (0 : BoundedNetSpace 𝕜 D X)).HasBasis
      (fun U : Set X ↦ U ∈ 𝓝 (0 : X) ∧ Balanced 𝕜 U)
      (fun U ↦ {x : BoundedNetSpace 𝕜 D X | minkowskiGauge 𝕜 D X U x < 1}) :=
  PaperLib.UniformFun.boundedNetSubmodule.hasBasis_nhds_zero_netGauge 𝕜 D X

/-- The corrected reciprocal-gauge superlevel sets `{x ∈ M | 1 < p_U(x)}` over balanced
`U ∈ 𝓝 0` form a neighborhood basis at `0` in `M`. -/
theorem hasBasis_nhds_zero_correctedNetNhds (𝕜 D X : Type*) [RCLike 𝕜] [AddCommGroup X]
    [Module 𝕜 X] [UniformSpace X] [IsUniformAddGroup X] [ContinuousSMul 𝕜 X] :
    (𝓝 (0 : BoundedNetSpace 𝕜 D X)).HasBasis
      (fun U : Set X ↦ U ∈ 𝓝 (0 : X) ∧ Balanced 𝕜 U) (correctedNetNhds 𝕜 D X) := by
  rw [show correctedNetNhds 𝕜 D X = fun U ↦
    {x : BoundedNetSpace 𝕜 D X | (1 : ℝ≥0∞) < recipGauge 𝕜 D X U x} from
    funext (correctedNetNhds_def 𝕜 D X)]
  exact PaperLib.UniformFun.boundedNetSubmodule.hasBasis_nhds_zero_netRecipGauge 𝕜 D X

/-- Refutation of the literal `{p_U < 1}` definition in `main.tex:364`: `p_U(0) = ⊤`, so
`0 ∉ {x ∈ M | p_U(x) < 1}` and `{x ∈ M | p_U(x) < 1}` is never a neighborhood of `0`. (See
`Papers/arxiv_1907_00777/Errata.lean` for the full refutation and real witness.) -/
theorem not_mem_recipGauge_lt_one_zero {𝕜 D X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [UniformSpace X] [IsUniformAddGroup X] [ContinuousSMul 𝕜 X]
    {U : Set X} (hU : U ∈ 𝓝 (0 : X)) (hUbal : Balanced 𝕜 U) :
    recipGauge 𝕜 D X U 0 = ⊤ ∧
      (0 : BoundedNetSpace 𝕜 D X) ∉
        {x : BoundedNetSpace 𝕜 D X | recipGauge 𝕜 D X U x < 1} ∧
      {x : BoundedNetSpace 𝕜 D X | recipGauge 𝕜 D X U x < 1} ∉
        𝓝 (0 : BoundedNetSpace 𝕜 D X) :=
  PaperLib.UniformFun.not_mem_netRecipGauge_lt_one_zero hU hUbal

end GaugesAndBases

/-! ### Topological vector space structure, completeness, and closed subspaces (`l. 366`) -/

section TVSAndCompleteness

variable (𝕜 D X : Type*) [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]
  [UniformSpace X] [IsUniformAddGroup X] [ContinuousSMul 𝕜 X]

/-- Addition is continuous on `BoundedNetSpace 𝕜 D X`. -/
theorem boundedNetSpace_continuousAdd : ContinuousAdd (BoundedNetSpace 𝕜 D X) :=
  inferInstance

/-- Scalar multiplication is jointly continuous on `BoundedNetSpace 𝕜 D X`. -/
theorem boundedNetSpace_continuousSMul : ContinuousSMul 𝕜 (BoundedNetSpace 𝕜 D X) :=
  inferInstance

/-- `BoundedNetSpace 𝕜 D X` is a topological additive group under pointwise addition. -/
theorem boundedNetSpace_isTopologicalAddGroup : IsTopologicalAddGroup (BoundedNetSpace 𝕜 D X) :=
  inferInstance

/-- Whenever `X` is Hausdorff, `BoundedNetSpace 𝕜 D X` is Hausdorff. -/
theorem boundedNetSpace_t2Space [T2Space X] : T2Space (BoundedNetSpace 𝕜 D X) :=
  inferInstance

/-- The statistically Cauchy subspace `M_cy` is a closed linear subspace of
`BoundedNetSpace 𝕜 D X`. -/
theorem isClosed_statCauchySubspace [Preorder D] [HasFiniteIic D] [Nonempty D]
    [IsDirectedOrder D] :
    IsClosed (statCauchySubspace 𝕜 D X : Set (BoundedNetSpace 𝕜 D X)) :=
  PaperLib.UniformFun.isClosed_statCauchySubmodule

/-- Whenever `X` is complete, `BoundedNetSpace 𝕜 D X` is complete. -/
theorem boundedNetSpace_completeSpace [CompleteSpace X] : CompleteSpace (BoundedNetSpace 𝕜 D X) :=
  inferInstance

/-- Whenever `X` is complete, the statistically convergent subspace `M_ct` is a closed linear
subspace of `BoundedNetSpace 𝕜 D X`. -/
theorem isClosed_statConvergentSubspace [Preorder D] [HasFiniteIic D] [Nonempty D]
    [IsDirectedOrder D] [CompleteSpace X] :
    IsClosed (statConvergentSubspace 𝕜 D X : Set (BoundedNetSpace 𝕜 D X)) :=
  PaperLib.UniformFun.isClosed_statConvergentSubmodule

/-- The statistically null subspace `M_0` is a closed linear subspace of
`BoundedNetSpace 𝕜 D X`. -/
theorem isClosed_statNullSubspace [Preorder D] [HasFiniteIic D] :
    IsClosed (statNullSubspace 𝕜 D X : Set (BoundedNetSpace 𝕜 D X)) :=
  PaperLib.UniformFun.isClosed_statNullSubmodule

end TVSAndCompleteness

/-! ### Non-degenerate intended-domain witnesses (`ℕ+ → ℝ` and `DivPNat → ℝ`) -/

section Witnesses

private lemma isVonNBounded_ball_two {D : Type*} (f : D → ℝ) (hf : ∀ d, |f d| < 2) :
    Bornology.IsVonNBounded ℝ (Set.range (UniformFun.toFun (UniformFun.ofFun f))) :=
  (NormedSpace.isVonNBounded_ball ℝ ℝ 2).subset fun _ ⟨d, hd⟩ ↦ by
    rw [← hd, Metric.mem_ball, Real.dist_eq, sub_zero]
    exact hf d

/-- Concrete intended-domain witnesses in `BoundedNetSpace ℝ ℕ+ ℝ`:
`x₀ n = (n : ℝ)⁻¹` lies in `M_0 \ {0}`, `x₁ n = 1` lies in `M_ct \ M_0`, and
`x₂ n = (-1) ^ n` lies outside `M_cy` (and `M_ct`), establishing strict inclusions
`M_0 < M_ct < M` and `M_cy < M`. -/
theorem pnat_boundedNetSpace_witnesses :
    (∃ (x₀ x₁ x₂ : BoundedNetSpace ℝ ℕ+ ℝ),
      UniformFun.toFun (x₀ : UniformFun ℕ+ ℝ) = (fun n : ℕ+ ↦ (n : ℝ)⁻¹) ∧
      UniformFun.toFun (x₁ : UniformFun ℕ+ ℝ) = (fun _ : ℕ+ ↦ (1 : ℝ)) ∧
      UniformFun.toFun (x₂ : UniformFun ℕ+ ℝ) = (fun n : ℕ+ ↦ (-1 : ℝ) ^ (n : ℕ)) ∧
      x₀ ∈ statNullSubspace ℝ ℕ+ ℝ ∧ x₀ ≠ 0 ∧
      x₁ ∈ statConvergentSubspace ℝ ℕ+ ℝ ∧ x₁ ∉ statNullSubspace ℝ ℕ+ ℝ ∧
      x₂ ∉ statCauchySubspace ℝ ℕ+ ℝ ∧ x₂ ∉ statConvergentSubspace ℝ ℕ+ ℝ) ∧
    statNullSubspace ℝ ℕ+ ℝ < statConvergentSubspace ℝ ℕ+ ℝ ∧
    statCauchySubspace ℝ ℕ+ ℝ < ⊤ ∧
    statConvergentSubspace ℝ ℕ+ ℝ < ⊤ := by
  let x₀ : BoundedNetSpace ℝ ℕ+ ℝ :=
    ⟨UniformFun.ofFun fun n : ℕ+ ↦ (n : ℝ)⁻¹, isVonNBounded_ball_two _ fun n ↦ by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt n.pos
      rw [abs_inv, abs_of_nonneg (Nat.cast_nonneg _)]
      exact (inv_le_one_of_one_le₀ hn1).trans_lt (by norm_num)⟩
  let x₁ : BoundedNetSpace ℝ ℕ+ ℝ :=
    ⟨UniformFun.ofFun fun _ : ℕ+ ↦ (1 : ℝ), isVonNBounded_ball_two _ fun _ ↦ by norm_num⟩
  let x₂ : BoundedNetSpace ℝ ℕ+ ℝ :=
    ⟨UniformFun.ofFun fun n : ℕ+ ↦ (-1 : ℝ) ^ (n : ℕ), isVonNBounded_ball_two _ fun _ ↦ by
      rw [abs_pow, abs_neg, abs_one, one_pow]; norm_num⟩
  have hx₀_null : x₀ ∈ statNullSubspace ℝ ℕ+ ℝ := by
    rw [mem_statNullSubspace_iff]
    refine isStatConvergent_of_tendsto_linearOrder (Metric.tendsto_atTop.mpr fun ε hε ↦ ?_)
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N.succPNat, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
    have hn1 : ((N : ℝ) + 1) ≤ (n : ℝ) := by
      exact_mod_cast (Nat.succPNat_coe N ▸ (hn : (N.succPNat : ℕ) ≤ n) : N.succ ≤ n)
    rw [one_div] at hN
    exact (inv_anti₀ (add_pos_of_nonneg_of_pos (Nat.cast_nonneg N) zero_lt_one) hn1).trans_lt hN
  have hx₀_ne : x₀ ≠ 0 := fun hzero ↦ by
    have h1 := congrArg
      (fun f : BoundedNetSpace ℝ ℕ+ ℝ ↦ UniformFun.toFun (f : UniformFun ℕ+ ℝ) 1) hzero
    simp [x₀] at h1
  have hx₁_conv : x₁ ∈ statConvergentSubspace ℝ ℕ+ ℝ :=
    mem_statConvergentSubspace_iff.mpr
      ⟨1, isStatConvergent_of_tendsto_linearOrder tendsto_const_nhds⟩
  have hx₁_not_null : x₁ ∉ statNullSubspace ℝ ℕ+ ℝ := fun hnull ↦ by
    have h01 : (0 : ℝ) = 1 := isStatConvergent_unique (mem_statNullSubspace_iff.mp hnull)
      (isStatConvergent_of_tendsto_linearOrder tendsto_const_nhds)
    norm_num at h01
  have hx₂_not_cauchy : x₂ ∉ statCauchySubspace ℝ ℕ+ ℝ :=
    mem_statCauchySubspace_iff.not.mpr pnat_negOnePow_not_isStatCauchyNet
  have hx₂_not_conv : x₂ ∉ statConvergentSubspace ℝ ℕ+ ℝ :=
    fun h ↦ hx₂_not_cauchy (statConvergentSubspace_le_statCauchySubspace ℝ ℕ+ ℝ h)
  exact ⟨⟨x₀, x₁, x₂, rfl, rfl, rfl, hx₀_null, hx₀_ne, hx₁_conv, hx₁_not_null,
      hx₂_not_cauchy, hx₂_not_conv⟩,
    lt_of_le_of_ne (statNullSubspace_le_statConvergentSubspace ℝ ℕ+ ℝ)
      fun h ↦ hx₁_not_null (h ▸ hx₁_conv),
    lt_top_iff_ne_top.mpr fun h ↦ hx₂_not_cauchy (h ▸ Submodule.mem_top),
    lt_top_iff_ne_top.mpr fun h ↦ hx₂_not_conv (h ▸ Submodule.mem_top)⟩

/-- Concrete intended-domain witnesses in `BoundedNetSpace ℝ DivPNat ℝ` over the non-linear
divisibility directed set `DivPNat = (ℕ+, ∣)`: `x₀ d = if d = ⟨1⟩ then 1 else 0` lies in
`M_0 \ {0}` and `x₁ d = 1` lies in `M_ct \ M_0` (hence `M_0 < M_ct`). -/
theorem divPNat_boundedNetSpace_witnesses :
    IsDirectedDensityBase DivPNat ∧
      (∃ (x₀ x₁ : BoundedNetSpace ℝ DivPNat ℝ),
        UniformFun.toFun (x₀ : UniformFun DivPNat ℝ) =
          (fun d : DivPNat ↦ if d = ⟨1⟩ then (1 : ℝ) else 0) ∧
        UniformFun.toFun (x₁ : UniformFun DivPNat ℝ) = (fun _ : DivPNat ↦ (1 : ℝ)) ∧
        x₀ ∈ statNullSubspace ℝ DivPNat ℝ ∧ x₀ ≠ 0 ∧
        x₁ ∈ statConvergentSubspace ℝ DivPNat ℝ ∧ x₁ ∉ statNullSubspace ℝ DivPNat ℝ ∧
        x₁ ∈ statCauchySubspace ℝ DivPNat ℝ) ∧
      statNullSubspace ℝ DivPNat ℝ < statConvergentSubspace ℝ DivPNat ℝ := by
  let x₀ : BoundedNetSpace ℝ DivPNat ℝ :=
    ⟨UniformFun.ofFun fun d : DivPNat ↦ if d = ⟨1⟩ then (1 : ℝ) else 0,
      isVonNBounded_ball_two _ fun d ↦ by split_ifs <;> norm_num⟩
  let x₁ : BoundedNetSpace ℝ DivPNat ℝ :=
    ⟨UniformFun.ofFun fun _ : DivPNat ↦ (1 : ℝ), isVonNBounded_ball_two _ fun _ ↦ by norm_num⟩
  have hx₀_null : x₀ ∈ statNullSubspace ℝ DivPNat ℝ :=
    mem_statNullSubspace_iff.mpr divPNat_statConvergent_witness.2.2.2.1
  have hx₀_ne : x₀ ≠ 0 := fun hzero ↦ by
    have h1 := congrArg
      (fun f : BoundedNetSpace ℝ DivPNat ℝ ↦ UniformFun.toFun (f : UniformFun DivPNat ℝ) ⟨1⟩)
      hzero
    simp [x₀] at h1
  have hx₁_conv : x₁ ∈ statConvergentSubspace ℝ DivPNat ℝ :=
    mem_statConvergentSubspace_iff.mpr
      ⟨1, isStatConvergent_of_tendsto divPNat_hasDensity_Ici_one tendsto_const_nhds⟩
  have hx₁_not_null : x₁ ∉ statNullSubspace ℝ DivPNat ℝ := fun hnull ↦ by
    have h01 : (0 : ℝ) = 1 := isStatConvergent_unique (mem_statNullSubspace_iff.mp hnull)
      (isStatConvergent_of_tendsto divPNat_hasDensity_Ici_one tendsto_const_nhds)
    norm_num at h01
  exact ⟨divPNat_isDirectedDensityBase,
    ⟨x₀, x₁, rfl, rfl, hx₀_null, hx₀_ne, hx₁_conv, hx₁_not_null,
      statConvergentSubspace_le_statCauchySubspace ℝ DivPNat ℝ hx₁_conv⟩,
    lt_of_le_of_ne (statNullSubspace_le_statConvergentSubspace ℝ DivPNat ℝ)
      fun h ↦ hx₁_not_null (h ▸ hx₁_conv)⟩

end Witnesses

end Papers.arxiv_1907_00777
