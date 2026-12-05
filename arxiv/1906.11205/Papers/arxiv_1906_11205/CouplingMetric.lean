module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sh. A. Ayupov, A. A. Zaitov, "On a metric
   on the space of monetary risk measures", arXiv:1906.11205v1, https://arxiv.org/abs/1906.11205.
   Original paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1906_11205.Couplings
public import Mathlib.Topology.MetricSpace.Bounded

import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Coupling Metric on the Space of Normed Monetary Risk Measures

This module formalizes Section 3 of Sh. A. Ayupov and A. A. Zaitov, "On a metric on the space of
monetary risk measures" (`arXiv:1906.11205v1`), together with Strassen duality, diameter
preservation, topology comparison, non-Dirac witnesses on `unitInterval`, and counterexamples
refuting Theorem 3.2's claim that the coupling metric generates the pointwise convergence topology:

1. **Coupling diameter and coupling distance**: `couplingMaxDist` (supremum of pairwise distances
   over the support of a coupling) and `couplingDist` (`ρ_O`, infimum of `couplingMaxDist` over
   all admissible couplings `admissibleRiskMeasures μ₁ μ₂`).
2. **Attainment of the coupling infimum**: lower semicontinuity of `couplingMaxDist` on
   `NormedMonetaryRiskMeasure (X × X)` and existence of an optimal admissible coupling attaining
   `couplingDist μ₁ μ₂` (`exists_admissible_couplingDist_eq`).
3. **Metric axioms, Strassen duality, and Dirac extension**: nonnegativity, symmetry,
   definiteness (`couplingDist_eq_zero_iff`), Strassen duality characterization
   (`couplingDist_le_iff_strassen`), triangle inequality (`couplingDist_triangle`) proved via
   Lipschitz envelopes, exact formula on Dirac measures (`couplingDist_dirac`), the bundled metric
   wrapper `CouplingMetricSpace X` avoiding any `TopologicalSpace` diamond on
   `NormedMonetaryRiskMeasure X`, and isometric embedding of `X` (`isometry_dirac`).
4. **Diameter preservation**: `diam_couplingMetricSpace_eq`, showing that
   `Metric.diam (Set.univ : Set (CouplingMetricSpace X)) = Metric.diam (Set.univ : Set X)` for
   every compact metric space `X` (including empty spaces).
5. **Topology comparison and counterexamples**: continuity of the identity map
   `CouplingMetricSpace.toMeasure` into the pointwise convergence topology (`continuous_toMeasure`),
   topological embedding of `dirac` into the pointwise topology (`isEmbedding_dirac_pointwise`),
   exact coupling distance `couplingDist_dirac_convexComb_unitInterval` showing
   `CouplingMetricSpace.ofMeasure` is discontinuous on `unitInterval`
   (`not_continuous_ofMeasure_unitInterval`), and discreteness/non-compactness of
   `CouplingMetricSpace Bool` (`couplingDist_bool_eq_one_of_ne` and
   `not_compactSpace_couplingMetricSpace_bool`).
6. **Non-Dirac metric witnesses**: `couplingDist_dirac_convexComb_scale`, computing
   `couplingDist (dirac 0) ((1/2) dirac 0 + (1/2) dirac t) = t` for every `t : unitInterval`.

## Main declarations

* `Papers.arxiv_1906_11205.couplingMaxDist`,
  `Papers.arxiv_1906_11205.isGreatest_couplingMaxDist`,
  `Papers.arxiv_1906_11205.couplingMaxDist_nonneg`,
  `Papers.arxiv_1906_11205.couplingMaxDist_le_iff`: maximal pairwise distance on the support of
  a coupling.
* `Papers.arxiv_1906_11205.couplingDist`,
  `Papers.arxiv_1906_11205.exists_admissible_couplingDist_eq`: the coupling distance `ρ_O` and
  attainment of the infimum over admissible couplings.
* `Papers.arxiv_1906_11205.couplingDist_nonneg`,
  `Papers.arxiv_1906_11205.couplingDist_self`, `Papers.arxiv_1906_11205.couplingDist_comm`,
  `Papers.arxiv_1906_11205.couplingDist_eq_zero_iff`,
  `Papers.arxiv_1906_11205.couplingDist_le_iff_strassen`,
  `Papers.arxiv_1906_11205.couplingDist_triangle`,
  `Papers.arxiv_1906_11205.couplingDist_dirac`: metric space axioms, Strassen duality, and
  Dirac distance identity.
* `Papers.arxiv_1906_11205.CouplingMetricSpace`,
  `Papers.arxiv_1906_11205.instMetricSpaceCouplingMetricSpace`,
  `Papers.arxiv_1906_11205.isometry_dirac`: metric space structure on `O(X)` and isometric
  Dirac embedding.
* `Papers.arxiv_1906_11205.diam_couplingMetricSpace_eq`: equality of diameters of `O(X)` and `X`.
* `Papers.arxiv_1906_11205.continuous_toMeasure`,
  `Papers.arxiv_1906_11205.isEmbedding_dirac_pointwise`,
  `Papers.arxiv_1906_11205.couplingDist_dirac_convexComb_unitInterval`,
  `Papers.arxiv_1906_11205.not_continuous_ofMeasure_unitInterval`,
  `Papers.arxiv_1906_11205.couplingDist_bool_eq_one_of_ne`,
  `Papers.arxiv_1906_11205.not_compactSpace_couplingMetricSpace_bool`: topology comparison and
  counterexamples on `unitInterval` and `Bool`.
* `Papers.arxiv_1906_11205.couplingDist_dirac_convexComb_scale`: exact non-Dirac coupling
  distance on `unitInterval`.

## Source correspondence

* Section 3 (Equation (4) and Proposition 3.1): `couplingMaxDist`, `couplingDist`,
  `exists_admissible_couplingDist_eq`.
* Section 3 (Theorem 3.1): `couplingDist_nonneg`, `couplingDist_self`, `couplingDist_comm`,
  `couplingDist_eq_zero_iff`, `couplingDist_triangle`, `couplingDist_dirac`,
  `CouplingMetricSpace`, `instMetricSpaceCouplingMetricSpace`, `isometry_dirac`.
* Section 3 (Proposition 3.2): `diam_couplingMetricSpace_eq`.
* Section 3 (Theorem 3.2): `continuous_toMeasure`, `isEmbedding_dirac_pointwise`,
  `couplingDist_dirac_convexComb_unitInterval`, `not_continuous_ofMeasure_unitInterval`,
  `couplingDist_bool_eq_one_of_ne`, `not_compactSpace_couplingMetricSpace_bool`.

## Formalization notes

Two discrepancies occur in Section 3 of `arXiv:1906.11205v1`:

1. **Topological non-equivalence between `ρ_O` and pointwise convergence (Theorem 3.2 in
   `arXiv:1906.11205v1`)**: the paper claims that the metric `ρ_O` generates the pointwise
   convergence topology on `O(X)`, relying on Proposition 2.1. While the identity map
   `CouplingMetricSpace.toMeasure` from `(O(X), ρ_O)` to `(O(X), pointwise)` is always continuous
   (`continuous_toMeasure`), the converse fails:
   - On `X = unitInterval`, the sequence
     `μ n = (1 - 1/(n + 2)) dirac 0 + (1/(n + 2)) dirac 1` converges pointwise to `dirac 0`, yet
     `couplingDist (dirac 0) (μ n) = 1` for every `n`
     (`couplingDist_dirac_convexComb_unitInterval`), so `CouplingMetricSpace.ofMeasure` is not
     continuous (`not_continuous_ofMeasure_unitInterval`).
   - On `X = Bool` equipped with the discrete metric, `couplingDist μ₁ μ₂ = 1` whenever `μ₁ ≠ μ₂`
     (`couplingDist_bool_eq_one_of_ne`), so `CouplingMetricSpace Bool` is discrete and
     non-compact (`not_compactSpace_couplingMetricSpace_bool`), whereas
     `NormedMonetaryRiskMeasure Bool` is compact in the pointwise topology.
2. **Support pushforward step in the triangle inequality proof (Theorem 3.1 in
   `arXiv:1906.11205v1`)**: the paper's proof of the triangle inequality glues optimal couplings
   `μ₁₂` and `μ₂₃` into a triple coupling `μ₁₂₃` on `X^3` and asserts equality between the
   supremum of distances on `supp μ₁₂₃` and on `supp μ₁₂` (whereas pushforward along a projection
   in general satisfies only `supp (O(π)(ξ)) ⊆ π(supp ξ)`). The triangle inequality itself holds
   unconditionally (`couplingDist_triangle`) and is proved here via Strassen duality
   (`couplingDist_le_iff_strassen`) and Lipschitz envelopes.
-/

@[expose] public section

namespace Papers.arxiv_1906_11205

/-! ### Coupling diameter and coupling distance -/

section CouplingDistance

/-- Maximum (supremum) pairwise distance between coordinates on the support of a coupling `ξ` on
`X × X`. -/
noncomputable def couplingMaxDist {X : Type*} [PseudoMetricSpace X]
    (ξ : NormedMonetaryRiskMeasure (X × X)) : ℝ :=
  sSup ((fun p : X × X ↦ dist p.1 p.2) '' support ξ)

/-- Definitional equality for `couplingMaxDist`. -/
lemma couplingMaxDist_def {X : Type*} [PseudoMetricSpace X]
    (ξ : NormedMonetaryRiskMeasure (X × X)) :
    couplingMaxDist ξ = sSup ((fun p : X × X ↦ dist p.1 p.2) '' support ξ) :=
  rfl

/-- On a compact metric space `X`, `couplingMaxDist ξ` is attained and is the greatest distance
between coordinates on `support ξ`. -/
theorem isGreatest_couplingMaxDist {X : Type*} [MetricSpace X] [CompactSpace X]
    (ξ : NormedMonetaryRiskMeasure (X × X)) :
    IsGreatest ((fun p : X × X ↦ dist p.1 p.2) '' support ξ) (couplingMaxDist ξ) := by
  let S : Set ℝ := (fun p : X × X ↦ dist p.1 p.2) '' support ξ
  have hcomp : IsCompact S := (isCompact_support ξ).image (continuous_fst.dist continuous_snd)
  have hne : S.Nonempty := (support_nonempty ξ).image _
  obtain ⟨y, hy, hmax⟩ := hcomp.exists_isMaxOn hne continuousOn_id
  have hsup : couplingMaxDist ξ = y :=
    le_antisymm (csSup_le hne fun z hz ↦ hmax hz) (le_csSup hcomp.bddAbove hy)
  exact hsup ▸ ⟨hy, fun z hz ↦ hmax hz⟩

/-- `couplingMaxDist ξ` is nonnegative for every coupling `ξ`. -/
theorem couplingMaxDist_nonneg {X : Type*} [PseudoMetricSpace X]
    (ξ : NormedMonetaryRiskMeasure (X × X)) : 0 ≤ couplingMaxDist ξ := by
  rw [couplingMaxDist_def]
  refine Real.sSup_nonneg ?_
  rintro y ⟨p, hp, rfl⟩
  exact dist_nonneg

/-- For `0 ≤ r`, `couplingMaxDist ξ ≤ r` if and only if every point `(x, y) ∈ support ξ` has
`dist x y ≤ r`. -/
theorem couplingMaxDist_le_iff {X : Type*} [MetricSpace X] [CompactSpace X]
    (ξ : NormedMonetaryRiskMeasure (X × X)) {r : ℝ} (hr : 0 ≤ r) :
    couplingMaxDist ξ ≤ r ↔ ∀ p ∈ support ξ, dist p.1 p.2 ≤ r := by
  have hbdd : BddAbove ((fun p : X × X ↦ dist p.1 p.2) '' support ξ) :=
    ((isCompact_support ξ).image (continuous_fst.dist continuous_snd)).bddAbove
  rw [couplingMaxDist_def]
  refine ⟨fun h p hp ↦ (le_csSup hbdd ⟨p, hp, rfl⟩).trans h, fun h ↦ ?_⟩
  rcases ((fun p : X × X ↦ dist p.1 p.2) '' support ξ).eq_empty_or_nonempty with hemp | hne
  · rwa [hemp, Real.sSup_empty]
  · refine csSup_le hne ?_
    rintro y ⟨p, hp, rfl⟩
    exact h p hp

/-- The coupling distance `ρ_O(μ₁, μ₂)` between two normed monetary risk measures on `X`, defined
as the infimum of `couplingMaxDist ξ` over all `(μ₁, μ₂)`-admissible couplings `ξ`. -/
noncomputable def couplingDist {X : Type*} [PseudoMetricSpace X]
    (μ₁ μ₂ : NormedMonetaryRiskMeasure X) : ℝ :=
  sInf (couplingMaxDist '' admissibleRiskMeasures μ₁ μ₂)

/-- Definitional equality for `couplingDist`. -/
lemma couplingDist_def {X : Type*} [PseudoMetricSpace X]
    (μ₁ μ₂ : NormedMonetaryRiskMeasure X) :
    couplingDist μ₁ μ₂ = sInf (couplingMaxDist '' admissibleRiskMeasures μ₁ μ₂) :=
  rfl

private lemma lowerSemicontinuous_couplingMaxDist {X : Type*} [MetricSpace X] [CompactSpace X] :
    LowerSemicontinuous (couplingMaxDist : NormedMonetaryRiskMeasure (X × X) → ℝ) := by
  rw [lowerSemicontinuous_iff_isOpen_preimage]
  intro r
  rcases lt_or_ge r 0 with hr | hr
  · have huniv : (couplingMaxDist ⁻¹' Set.Ioi r : Set (NormedMonetaryRiskMeasure (X × X))) =
        Set.univ :=
      Set.eq_univ_iff_forall.mpr fun ξ ↦ hr.trans_le (couplingMaxDist_nonneg ξ)
    rw [huniv]
    exact isOpen_univ
  · let A : Set (X × X) := {p : X × X | dist p.1 p.2 ≤ r}
    have hA : IsClosed A := isClosed_le (continuous_fst.dist continuous_snd) continuous_const
    have heq : (couplingMaxDist ⁻¹' Set.Ioi r : Set (NormedMonetaryRiskMeasure (X × X))) =
        ⋃ (f : C(X × X, ℝ)) (g : C(X × X, ℝ)) (_ : Set.EqOn f g A),
          {ξ : NormedMonetaryRiskMeasure (X × X) | ξ f ≠ ξ g} := by
      ext ξ
      simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
      rw [← not_le, couplingMaxDist_le_iff ξ hr]
      have hsub : (∀ p ∈ support ξ, dist p.1 p.2 ≤ r) ↔ support ξ ⊆ A := Iff.rfl
      rw [hsub, support_subset_iff_eqOn hA]
      push Not
      rfl
    rw [heq]
    refine isOpen_iUnion fun f ↦ isOpen_iUnion fun g ↦ isOpen_iUnion fun heqOn ↦ ?_
    have hne : {ξ : NormedMonetaryRiskMeasure (X × X) | ξ f ≠ ξ g} =
        {ξ | ξ f < ξ g} ∪ {ξ | ξ g < ξ f} := by
      ext ξ
      exact ne_iff_lt_or_gt
    rw [hne]
    exact (isOpen_lt (NormedMonetaryRiskMeasure.continuous_eval f)
      (NormedMonetaryRiskMeasure.continuous_eval g)).union
      (isOpen_lt (NormedMonetaryRiskMeasure.continuous_eval g)
        (NormedMonetaryRiskMeasure.continuous_eval f))

/-- On a compact metric space `X`, the infimum defining `couplingDist μ₁ μ₂` is attained by some
`(μ₁, μ₂)`-admissible coupling `μ₁₂`. -/
theorem exists_admissible_couplingDist_eq {X : Type*} [MetricSpace X] [CompactSpace X]
    (μ₁ μ₂ : NormedMonetaryRiskMeasure X) :
    ∃ μ₁₂ ∈ admissibleRiskMeasures μ₁ μ₂, couplingDist μ₁ μ₂ = couplingMaxDist μ₁₂ := by
  obtain ⟨μ₁₂, hμ₁₂_mem, hμ₁₂_min⟩ :=
    (lowerSemicontinuous_couplingMaxDist.lowerSemicontinuousOn
      (admissibleRiskMeasures μ₁ μ₂)).exists_isMinOn
      (nonempty_admissibleRiskMeasures μ₁ μ₂) (isCompact_admissibleRiskMeasures μ₁ μ₂)
  refine ⟨μ₁₂, hμ₁₂_mem, le_antisymm ?_ ?_⟩
  · have hbdd : BddBelow (couplingMaxDist '' admissibleRiskMeasures μ₁ μ₂) := by
      refine ⟨0, ?_⟩
      rintro y ⟨ξ, hξ, rfl⟩
      exact couplingMaxDist_nonneg ξ
    exact csInf_le hbdd ⟨μ₁₂, hμ₁₂_mem, rfl⟩
  · refine le_csInf ((nonempty_admissibleRiskMeasures μ₁ μ₂).image couplingMaxDist) ?_
    rintro y ⟨ξ, hξ, rfl⟩
    exact hμ₁₂_min hξ

end CouplingDistance

/-! ### Metric axioms, Strassen duality, and Dirac distance -/

section MetricAxiomsAndStrassen

/-- The coupling distance `couplingDist μ₁ μ₂` is always nonnegative. -/
theorem couplingDist_nonneg {X : Type*} [PseudoMetricSpace X]
    (μ₁ μ₂ : NormedMonetaryRiskMeasure X) : 0 ≤ couplingDist μ₁ μ₂ := by
  rw [couplingDist_def]
  refine Real.sInf_nonneg ?_
  rintro y ⟨ξ, hξ, rfl⟩
  exact couplingMaxDist_nonneg ξ

/-- The coupling distance from any normed monetary risk measure `μ` to itself is `0`. -/
theorem couplingDist_self {X : Type*} [MetricSpace X] [CompactSpace X]
    (μ : NormedMonetaryRiskMeasure X) : couplingDist μ μ = 0 := by
  let diagMap : C(X, X × X) := ⟨fun x ↦ (x, x), continuous_id.prodMk continuous_id⟩
  let ξ : NormedMonetaryRiskMeasure (X × X) := functorMap diagMap μ
  have hcomp₁ : (proj12_1 : C(X × X, X)).comp diagMap = ContinuousMap.id X := by
    ext x
    rfl
  have hcomp₂ : (proj12_2 : C(X × X, X)).comp diagMap = ContinuousMap.id X := by
    ext x
    rfl
  have hξ_mem : ξ ∈ admissibleRiskMeasures μ μ := by
    rw [mem_admissibleRiskMeasures_iff]
    refine ⟨?_, ?_⟩
    · rw [← ContinuousMap.comp_apply (functorMap proj12_1) (functorMap diagMap) μ,
        ← functorMap_comp, hcomp₁, functorMap_id, ContinuousMap.id_apply]
    · rw [← ContinuousMap.comp_apply (functorMap proj12_2) (functorMap diagMap) μ,
        ← functorMap_comp, hcomp₂, functorMap_id, ContinuousMap.id_apply]
  have hmax : couplingMaxDist ξ ≤ 0 := by
    rw [couplingMaxDist_le_iff ξ le_rfl]
    intro p hp
    obtain ⟨x, hx, rfl⟩ := support_functorMap_subset diagMap μ hp
    simp [diagMap]
  have hbdd : BddBelow (couplingMaxDist '' admissibleRiskMeasures μ μ) := by
    refine ⟨0, ?_⟩
    rintro y ⟨η, hη, rfl⟩
    exact couplingMaxDist_nonneg η
  have hle : couplingDist μ μ ≤ 0 := (csInf_le hbdd ⟨ξ, hξ_mem, rfl⟩).trans hmax
  exact le_antisymm hle (couplingDist_nonneg μ μ)

private lemma couplingDist_le_symm {X : Type*} [MetricSpace X] [CompactSpace X]
    (μ₁ μ₂ : NormedMonetaryRiskMeasure X) : couplingDist μ₂ μ₁ ≤ couplingDist μ₁ μ₂ := by
  let swapMap : C(X × X, X × X) := ⟨Prod.swap, continuous_swap⟩
  have hcomp₁ : (proj12_1 : C(X × X, X)).comp swapMap = proj12_2 := by
    ext p
    rfl
  have hcomp₂ : (proj12_2 : C(X × X, X)).comp swapMap = proj12_1 := by
    ext p
    rfl
  refine le_csInf ((nonempty_admissibleRiskMeasures μ₁ μ₂).image couplingMaxDist) ?_
  rintro y ⟨ξ, hξ, rfl⟩
  rw [mem_admissibleRiskMeasures_iff] at hξ
  have hswap_mem : functorMap swapMap ξ ∈ admissibleRiskMeasures μ₂ μ₁ := by
    rw [mem_admissibleRiskMeasures_iff]
    refine ⟨?_, ?_⟩
    · rw [← ContinuousMap.comp_apply (functorMap proj12_1) (functorMap swapMap) ξ,
        ← functorMap_comp, hcomp₁, hξ.2]
    · rw [← ContinuousMap.comp_apply (functorMap proj12_2) (functorMap swapMap) ξ,
        ← functorMap_comp, hcomp₂, hξ.1]
  have hmax_le : couplingMaxDist (functorMap swapMap ξ) ≤ couplingMaxDist ξ := by
    rw [couplingMaxDist_le_iff (functorMap swapMap ξ) (couplingMaxDist_nonneg ξ)]
    intro q hq
    obtain ⟨p, hp, rfl⟩ := support_functorMap_subset swapMap ξ hq
    rw [dist_comm]
    exact (isGreatest_couplingMaxDist ξ).2 ⟨p, hp, rfl⟩
  have hbdd : BddBelow (couplingMaxDist '' admissibleRiskMeasures μ₂ μ₁) := by
    refine ⟨0, ?_⟩
    rintro z ⟨η, hη, rfl⟩
    exact couplingMaxDist_nonneg η
  exact (csInf_le hbdd ⟨functorMap swapMap ξ, hswap_mem, rfl⟩).trans hmax_le

/-- Symmetry of the coupling distance: `couplingDist μ₁ μ₂ = couplingDist μ₂ μ₁`. -/
theorem couplingDist_comm {X : Type*} [MetricSpace X] [CompactSpace X]
    (μ₁ μ₂ : NormedMonetaryRiskMeasure X) : couplingDist μ₁ μ₂ = couplingDist μ₂ μ₁ :=
  le_antisymm (couplingDist_le_symm μ₂ μ₁) (couplingDist_le_symm μ₁ μ₂)

/-- Definiteness of the coupling distance: `couplingDist μ₁ μ₂ = 0` if and only if `μ₁ = μ₂`. -/
theorem couplingDist_eq_zero_iff {X : Type*} [MetricSpace X] [CompactSpace X]
    (μ₁ μ₂ : NormedMonetaryRiskMeasure X) : couplingDist μ₁ μ₂ = 0 ↔ μ₁ = μ₂ := by
  refine ⟨fun hzero ↦ ?_, fun heq ↦ heq ▸ couplingDist_self μ₁⟩
  obtain ⟨μ₁₂, hμ₁₂_mem, hμ₁₂_eq⟩ := exists_admissible_couplingDist_eq μ₁ μ₂
  have hmax : couplingMaxDist μ₁₂ ≤ 0 := (hμ₁₂_eq.symm.trans hzero).le
  have hsupp : ∀ p ∈ support μ₁₂, dist p.1 p.2 ≤ 0 :=
    (couplingMaxDist_le_iff μ₁₂ le_rfl).mp hmax
  rw [mem_admissibleRiskMeasures_iff] at hμ₁₂_mem
  refine DFunLike.ext μ₁ μ₂ fun φ ↦ ?_
  have heqOn : Set.EqOn (φ.comp proj12_1) (φ.comp proj12_2) (support μ₁₂) := by
    intro p hp
    have hpeq : p.1 = p.2 := dist_le_zero.mp (hsupp p hp)
    simp [hpeq]
  have hξeq := (support_subset_iff_eqOn (isClosed_support μ₁₂)).mp le_rfl
    (φ.comp proj12_1) (φ.comp proj12_2) heqOn
  calc
    μ₁ φ = functorMap proj12_1 μ₁₂ φ := by rw [hμ₁₂_mem.1]
    _ = μ₁₂ (φ.comp proj12_1) := functorMap_apply proj12_1 μ₁₂ φ
    _ = μ₁₂ (φ.comp proj12_2) := hξeq
    _ = functorMap proj12_2 μ₁₂ φ := (functorMap_apply proj12_2 μ₁₂ φ).symm
    _ = μ₂ φ := by rw [hμ₁₂_mem.2]

/-- Strassen duality characterization of `couplingDist μ₁ μ₂ ≤ r` for `0 ≤ r`. -/
theorem couplingDist_le_iff_strassen {X : Type*} [MetricSpace X] [CompactSpace X]
    (μ₁ μ₂ : NormedMonetaryRiskMeasure X) {r : ℝ} (hr : 0 ≤ r) :
    couplingDist μ₁ μ₂ ≤ r ↔
      (∀ φ ψ : C(X, ℝ), (∀ x y : X, dist x y ≤ r → φ x ≤ ψ y) → μ₁ φ ≤ μ₂ ψ) ∧
      (∀ φ ψ : C(X, ℝ), (∀ x y : X, dist x y ≤ r → ψ y ≤ φ x) → μ₂ ψ ≤ μ₁ φ) := by
  refine ⟨fun hle ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
  · obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_admissible_couplingDist_eq μ₁ μ₂
    have hsupp : ∀ p ∈ support ξ, dist p.1 p.2 ≤ r :=
      (couplingMaxDist_le_iff ξ hr).mp (hξ_eq ▸ hle)
    rw [mem_admissibleRiskMeasures_iff] at hξ_mem
    refine ⟨fun φ ψ hφψ ↦ ?_, fun φ ψ hψφ ↦ ?_⟩
    · have hmono : ξ (φ.comp proj12_1) ≤ ξ (ψ.comp proj12_2) :=
        le_of_leOn_support ξ fun p hp ↦ hφψ p.1 p.2 (hsupp p hp)
      rwa [← functorMap_apply proj12_1 ξ φ, ← functorMap_apply proj12_2 ξ ψ,
        hξ_mem.1, hξ_mem.2] at hmono
    · have hmono : ξ (ψ.comp proj12_2) ≤ ξ (φ.comp proj12_1) :=
        le_of_leOn_support ξ fun p hp ↦ hψφ p.1 p.2 (hsupp p hp)
      rwa [← functorMap_apply proj12_2 ξ ψ, ← functorMap_apply proj12_1 ξ φ,
        hξ_mem.2, hξ_mem.1] at hmono
  · obtain ⟨ξ, hξ_mem, hξ_supp⟩ := exists_admissible_support_subset_dist_le μ₁ μ₂ hr h1 h2
    have hmax : couplingMaxDist ξ ≤ r := (couplingMaxDist_le_iff ξ hr).mpr hξ_supp
    have hbdd : BddBelow (couplingMaxDist '' admissibleRiskMeasures μ₁ μ₂) := by
      refine ⟨0, ?_⟩
      rintro y ⟨η, hη, rfl⟩
      exact couplingMaxDist_nonneg η
    exact (csInf_le hbdd ⟨ξ, hξ_mem, rfl⟩).trans hmax

private lemma exists_mul_max_dist_sub_le {X : Type*} [MetricSpace X] [CompactSpace X]
    {r₁ r₂ : ℝ} (φ ψ : C(X, ℝ))
    (hφψ : ∀ x z : X, dist x z ≤ r₁ + r₂ → φ x ≤ ψ z)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x y z : X, dist y z ≤ r₂ →
      φ x - M * max 0 (dist x y - r₁) ≤ ψ z + ε := by
  by_contra! h
  choose x y z hyz hlt using fun n : ℕ ↦ h (n : ℝ) (Nat.cast_nonneg n)
  let u : ℕ → X × X × X := fun n ↦ (x n, y n, z n)
  obtain ⟨p₀, hp₀, s, hs, hu⟩ := isCompact_univ.tendsto_subseq (fun n ↦ Set.mem_univ (u n))
  have hx : Filter.Tendsto (fun n ↦ x (s n)) Filter.atTop (nhds p₀.1) :=
    continuous_fst.continuousAt.tendsto.comp hu
  have hy : Filter.Tendsto (fun n ↦ y (s n)) Filter.atTop (nhds p₀.2.1) :=
    (continuous_fst.comp continuous_snd).continuousAt.tendsto.comp hu
  have hz : Filter.Tendsto (fun n ↦ z (s n)) Filter.atTop (nhds p₀.2.2) :=
    (continuous_snd.comp continuous_snd).continuousAt.tendsto.comp hu
  have hyz₀ : dist p₀.2.1 p₀.2.2 ≤ r₂ :=
    le_of_tendsto (hy.dist hz) (Filter.Eventually.of_forall fun n ↦ hyz (s n))
  have hxy₀ : dist p₀.1 p₀.2.1 ≤ r₁ := by
    by_contra hnot
    have hpos : 0 < dist p₀.1 p₀.2.1 - r₁ := sub_pos.mpr (not_le.mp hnot)
    have hlim_max : Filter.Tendsto
        (fun n ↦ max (0 : ℝ) (dist (x (s n)) (y (s n)) - r₁))
        Filter.atTop (nhds (dist p₀.1 p₀.2.1 - r₁)) := by
      have hmax_eq : max (0 : ℝ) (dist p₀.1 p₀.2.1 - r₁) = dist p₀.1 p₀.2.1 - r₁ :=
        max_eq_right hpos.le
      rw [← hmax_eq]
      exact tendsto_const_nhds.max ((hx.dist hy).sub tendsto_const_nhds)
    have hlim_nat : Filter.Tendsto (fun n : ℕ ↦ (s n : ℝ)) Filter.atTop Filter.atTop :=
      tendsto_natCast_atTop_atTop.comp hs.tendsto_atTop
    have hlim_prod : Filter.Tendsto
        (fun n ↦ (s n : ℝ) * max (0 : ℝ) (dist (x (s n)) (y (s n)) - r₁))
        Filter.atTop Filter.atTop :=
      hlim_nat.atTop_mul_pos hpos hlim_max
    have hlim_rhs : Filter.Tendsto
        (fun n ↦ φ (x (s n)) - ψ (z (s n)) - ε)
        Filter.atTop (nhds (φ p₀.1 - ψ p₀.2.2 - ε)) :=
      ((φ.continuous.continuousAt.tendsto.comp hx).sub
        (ψ.continuous.continuousAt.tendsto.comp hz)).sub tendsto_const_nhds
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp
      (hlim_prod (Filter.Ici_mem_atTop (φ p₀.1 - ψ p₀.2.2 - ε + 1)))
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hlim_rhs 1 zero_lt_one
    set N := max N₁ N₂
    have h1 := hN₁ N (le_max_left N₁ N₂)
    rw [Set.mem_Ici] at h1
    have h2 := hN₂ N (le_max_right N₁ N₂)
    rw [Real.dist_eq] at h2
    have h3 := hlt (s N)
    linarith [(abs_sub_lt_iff.mp h2).1]
  have hxz₀ : dist p₀.1 p₀.2.2 ≤ r₁ + r₂ :=
    (dist_triangle p₀.1 p₀.2.1 p₀.2.2).trans (add_le_add hxy₀ hyz₀)
  have hφψ₀ : φ p₀.1 ≤ ψ p₀.2.2 := hφψ p₀.1 p₀.2.2 hxz₀
  have hle_lim : ψ p₀.2.2 + ε ≤ φ p₀.1 := by
    refine le_of_tendsto_of_tendsto
      ((ψ.continuous.continuousAt.tendsto.comp hz).add tendsto_const_nhds)
      (φ.continuous.continuousAt.tendsto.comp hx)
      (Filter.Eventually.of_forall fun n ↦ ?_)
    have hnonneg : 0 ≤ (s n : ℝ) * max (0 : ℝ) (dist (x (s n)) (y (s n)) - r₁) :=
      mul_nonneg (Nat.cast_nonneg (s n)) (le_max_left _ _)
    change ψ (z (s n)) + ε ≤ φ (x (s n))
    linarith [hlt (s n)]
  linarith

private lemma continuous_couplingEnvelope {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
    (φ : C(X, ℝ)) (r₁ : ℝ) {M : ℝ} (hM : 0 ≤ M) :
    Continuous fun y : X ↦
      sSup ((fun x : X ↦ φ x - M * max (0 : ℝ) (dist x y - r₁)) '' Set.univ) := by
  let g : X → ℝ := fun y ↦
    sSup ((fun x : X ↦ φ x - M * max (0 : ℝ) (dist x y - r₁)) '' Set.univ)
  have hbdd : ∀ y : X,
      BddAbove ((fun x : X ↦ φ x - M * max (0 : ℝ) (dist x y - r₁)) '' Set.univ) := fun y ↦
    (isCompact_univ.image (φ.continuous.sub (continuous_const.mul (continuous_const.max
      ((continuous_id.dist continuous_const).sub continuous_const))))).bddAbove
  have hle : ∀ y₁ y₂ : X, g y₁ ≤ g y₂ + M * dist y₁ y₂ := by
    intro y₁ y₂
    refine csSup_le (Set.univ_nonempty.image _) ?_
    rintro z ⟨x, hx, rfl⟩
    have hsup₂ : φ x - M * max (0 : ℝ) (dist x y₂ - r₁) ≤ g y₂ :=
      le_csSup (hbdd y₂) ⟨x, Set.mem_univ x, rfl⟩
    have hmax : max (0 : ℝ) (dist x y₂ - r₁) ≤
        max (0 : ℝ) (dist x y₁ - r₁) + dist y₁ y₂ := by
      refine max_le (add_nonneg (le_max_left _ _) dist_nonneg) ?_
      have htri : dist x y₂ ≤ dist x y₁ + dist y₁ y₂ := dist_triangle x y₁ y₂
      have hle₁ : dist x y₁ - r₁ ≤ max (0 : ℝ) (dist x y₁ - r₁) := le_max_right _ _
      linarith
    have hmul : M * max (0 : ℝ) (dist x y₂ - r₁) ≤
        M * max (0 : ℝ) (dist x y₁ - r₁) + M * dist y₁ y₂ := by
      calc
        M * max (0 : ℝ) (dist x y₂ - r₁)
            ≤ M * (max (0 : ℝ) (dist x y₁ - r₁) + dist y₁ y₂) :=
          mul_le_mul_of_nonneg_left hmax hM
        _ = M * max (0 : ℝ) (dist x y₁ - r₁) + M * dist y₁ y₂ := by ring
    linarith
  let Mnn : NNReal := ⟨M, hM⟩
  have hlip : LipschitzWith Mnn g := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro y₁ y₂
    change dist (g y₁) (g y₂) ≤ M * dist y₁ y₂
    rw [Real.dist_eq, abs_sub_le_iff]
    refine ⟨?_, ?_⟩
    · linarith [hle y₁ y₂]
    · have h21 := hle y₂ y₁
      rw [dist_comm] at h21
      linarith
  exact hlip.continuous

private lemma le_of_strassen_add {X : Type*} [MetricSpace X] [CompactSpace X]
    (μ₁ μ₂ μ₃ : NormedMonetaryRiskMeasure X) (φ ψ : C(X, ℝ))
    (hφψ : ∀ x z : X, dist x z ≤ couplingDist μ₁ μ₂ + couplingDist μ₂ μ₃ → φ x ≤ ψ z) :
    μ₁ φ ≤ μ₃ ψ := by
  have hne : Nonempty X := NormedMonetaryRiskMeasure.nonempty_of_exists ⟨μ₁⟩
  set r₁ : ℝ := couplingDist μ₁ μ₂
  set r₂ : ℝ := couplingDist μ₂ μ₃
  have hr₁ : 0 ≤ r₁ := couplingDist_nonneg μ₁ μ₂
  have hr₂ : 0 ≤ r₂ := couplingDist_nonneg μ₂ μ₃
  have hstr₁ := ((couplingDist_le_iff_strassen μ₁ μ₂ hr₁).mp le_rfl).1
  have hstr₂ := ((couplingDist_le_iff_strassen μ₂ μ₃ hr₂).mp le_rfl).1
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨M, hM, hbound⟩ := exists_mul_max_dist_sub_le φ ψ hφψ hε
  let χ : C(X, ℝ) :=
    ⟨fun y ↦ sSup ((fun x : X ↦ φ x - M * max (0 : ℝ) (dist x y - r₁)) '' Set.univ),
      continuous_couplingEnvelope φ r₁ hM⟩
  have hbdd : ∀ y : X,
      BddAbove ((fun x : X ↦ φ x - M * max (0 : ℝ) (dist x y - r₁)) '' Set.univ) := fun y ↦
    (isCompact_univ.image (φ.continuous.sub (continuous_const.mul (continuous_const.max
      ((continuous_id.dist continuous_const).sub continuous_const))))).bddAbove
  have h1 : μ₁ φ ≤ μ₂ χ := by
    refine hstr₁ φ χ fun x y hxy ↦ ?_
    have hmax0 : max (0 : ℝ) (dist x y - r₁) = 0 := max_eq_left (sub_nonpos.mpr hxy)
    have hmem : φ x - M * max (0 : ℝ) (dist x y - r₁) ∈
        (fun u : X ↦ φ u - M * max (0 : ℝ) (dist u y - r₁)) '' Set.univ :=
      ⟨x, Set.mem_univ x, rfl⟩
    have hsup := le_csSup (hbdd y) hmem
    rw [hmax0, mul_zero, sub_zero] at hsup
    exact hsup
  have h2 : μ₂ χ ≤ μ₃ (ψ + ContinuousMap.const X ε) := by
    refine hstr₂ χ (ψ + ContinuousMap.const X ε) fun y z hyz ↦ ?_
    refine csSup_le (Set.univ_nonempty.image _) ?_
    rintro w ⟨x, hx, rfl⟩
    simpa only [ContinuousMap.add_apply, ContinuousMap.const_apply] using hbound x y z hyz
  rw [μ₃.map_add_const] at h2
  exact h1.trans h2

/-- Triangle inequality for the coupling distance `couplingDist`. -/
theorem couplingDist_triangle {X : Type*} [MetricSpace X] [CompactSpace X]
    (μ₁ μ₂ μ₃ : NormedMonetaryRiskMeasure X) :
    couplingDist μ₁ μ₃ ≤ couplingDist μ₁ μ₂ + couplingDist μ₂ μ₃ := by
  have hnonneg : 0 ≤ couplingDist μ₁ μ₂ + couplingDist μ₂ μ₃ :=
    add_nonneg (couplingDist_nonneg μ₁ μ₂) (couplingDist_nonneg μ₂ μ₃)
  rw [couplingDist_le_iff_strassen μ₁ μ₃ hnonneg]
  refine ⟨fun φ ψ hφψ ↦ le_of_strassen_add μ₁ μ₂ μ₃ φ ψ hφψ, fun φ ψ hψφ ↦ ?_⟩
  refine le_of_strassen_add μ₃ μ₂ μ₁ ψ φ fun z x hzx ↦ ?_
  rw [dist_comm, add_comm, couplingDist_comm μ₃ μ₂, couplingDist_comm μ₂ μ₁] at hzx
  exact hψφ x z hzx

/-- On a compact metric space `X`, the coupling distance between two Dirac measures `dirac x` and
`dirac y` equals `dist x y`. -/
theorem couplingDist_dirac {X : Type*} [MetricSpace X] [CompactSpace X] (x y : X) :
    couplingDist (NormedMonetaryRiskMeasure.dirac x) (NormedMonetaryRiskMeasure.dirac y) =
      dist x y := by
  refine le_antisymm ?_ ?_
  · have hmem : NormedMonetaryRiskMeasure.dirac (x, y) ∈
        admissibleRiskMeasures (NormedMonetaryRiskMeasure.dirac x)
          (NormedMonetaryRiskMeasure.dirac y) :=
      dirac_pair_mem_admissibleRiskMeasures x y
    have hmax : couplingMaxDist (NormedMonetaryRiskMeasure.dirac (x, y)) ≤ dist x y := by
      rw [couplingMaxDist_le_iff _ dist_nonneg, support_dirac]
      intro p hp
      rw [Set.mem_singleton_iff] at hp
      rw [hp]
    have hbdd : BddBelow (couplingMaxDist '' admissibleRiskMeasures
        (NormedMonetaryRiskMeasure.dirac x) (NormedMonetaryRiskMeasure.dirac y)) := by
      refine ⟨0, ?_⟩
      rintro z ⟨η, hη, rfl⟩
      exact couplingMaxDist_nonneg η
    exact (csInf_le hbdd ⟨NormedMonetaryRiskMeasure.dirac (x, y), hmem, rfl⟩).trans hmax
  · set r : ℝ :=
      couplingDist (NormedMonetaryRiskMeasure.dirac x) (NormedMonetaryRiskMeasure.dirac y)
    have hr : 0 ≤ r := couplingDist_nonneg _ _
    have hstr := ((couplingDist_le_iff_strassen
      (NormedMonetaryRiskMeasure.dirac x) (NormedMonetaryRiskMeasure.dirac y) hr).mp le_rfl).1
    let φ : C(X, ℝ) := ⟨fun a ↦ -dist x a, (continuous_const.dist continuous_id).neg⟩
    let ψ : C(X, ℝ) :=
      ⟨fun b ↦ r - dist x b, continuous_const.sub (continuous_const.dist continuous_id)⟩
    have hle : NormedMonetaryRiskMeasure.dirac x φ ≤ NormedMonetaryRiskMeasure.dirac y ψ := by
      refine hstr φ ψ fun a b hab ↦ ?_
      have htri : dist x b ≤ dist x a + dist a b := dist_triangle x a b
      change -dist x a ≤ r - dist x b
      linarith
    simp only [NormedMonetaryRiskMeasure.dirac_apply, ContinuousMap.coe_mk, dist_self, neg_zero,
      φ, ψ] at hle
    linarith

end MetricAxiomsAndStrassen

/-! ### Metric space wrapper on `O(X)` and diameter preservation -/

section CouplingMetricSpaceSection

/-- Wrapper type equipping `NormedMonetaryRiskMeasure X` (`O(X)`) with the coupling metric
`couplingDist`, avoiding any `TopologicalSpace` diamond with the pointwise convergence topology on
`NormedMonetaryRiskMeasure X`. -/
@[ext]
structure CouplingMetricSpace (X : Type*) [TopologicalSpace X] where
  /-- The underlying normed monetary risk measure in `O(X)`. -/
  toMeasure : NormedMonetaryRiskMeasure X

/-- Wrap a normed monetary risk measure `μ : NormedMonetaryRiskMeasure X` as an element of
`CouplingMetricSpace X`. -/
def CouplingMetricSpace.ofMeasure {X : Type*} [TopologicalSpace X]
    (μ : NormedMonetaryRiskMeasure X) : CouplingMetricSpace X :=
  ⟨μ⟩

/-- Unwrapping `CouplingMetricSpace.ofMeasure μ` recovers `μ`. -/
@[simp]
lemma CouplingMetricSpace.toMeasure_ofMeasure {X : Type*} [TopologicalSpace X]
    (μ : NormedMonetaryRiskMeasure X) :
    (CouplingMetricSpace.ofMeasure μ).toMeasure = μ :=
  rfl

/-- Wrapping `μ.toMeasure` recovers `μ`. -/
@[simp]
lemma CouplingMetricSpace.ofMeasure_toMeasure {X : Type*} [TopologicalSpace X]
    (μ : CouplingMetricSpace X) :
    CouplingMetricSpace.ofMeasure μ.toMeasure = μ :=
  rfl

/-- Metric space structure on `CouplingMetricSpace X` induced by `couplingDist` for any compact
metric space `X`. -/
noncomputable instance instMetricSpaceCouplingMetricSpace {X : Type*} [MetricSpace X]
    [CompactSpace X] : MetricSpace (CouplingMetricSpace X) where
  dist μ ν := couplingDist μ.toMeasure ν.toMeasure
  dist_self μ := couplingDist_self μ.toMeasure
  dist_comm μ ν := couplingDist_comm μ.toMeasure ν.toMeasure
  dist_triangle μ ν ξ := couplingDist_triangle μ.toMeasure ν.toMeasure ξ.toMeasure
  edist_dist x y := rfl
  eq_of_dist_eq_zero h := CouplingMetricSpace.ext ((couplingDist_eq_zero_iff _ _).mp h)

/-- Distance in `CouplingMetricSpace X` equals `couplingDist` on the underlying measures. -/
@[simp, grind =]
lemma CouplingMetricSpace.dist_eq {X : Type*} [MetricSpace X] [CompactSpace X]
    (μ ν : CouplingMetricSpace X) :
    dist μ ν = couplingDist μ.toMeasure ν.toMeasure :=
  rfl

/-- The Dirac map `x ↦ CouplingMetricSpace.ofMeasure (dirac x)` is an isometry from `X` into
`CouplingMetricSpace X`. -/
theorem isometry_dirac {X : Type*} [MetricSpace X] [CompactSpace X] :
    Isometry (fun x : X ↦ CouplingMetricSpace.ofMeasure (NormedMonetaryRiskMeasure.dirac x)) := by
  rw [isometry_iff_dist_eq]
  intro x y
  simp [couplingDist_dirac]

/-- For every compact metric space `X`, the diameter of `(O(X), ρ_O)` equals the diameter of
`(X, ρ)`. -/
theorem diam_couplingMetricSpace_eq {X : Type*} [MetricSpace X] [CompactSpace X] :
    Metric.diam (Set.univ : Set (CouplingMetricSpace X)) = Metric.diam (Set.univ : Set X) := by
  rcases isEmpty_or_nonempty X with hX | hX
  · have hEmptyCMS : IsEmpty (CouplingMetricSpace X) :=
      ⟨fun μ ↦ hX.false (NormedMonetaryRiskMeasure.nonempty_of_exists ⟨μ.toMeasure⟩).some⟩
    have hu₁ : (Set.univ : Set (CouplingMetricSpace X)) = ∅ := Set.univ_eq_empty_iff.mpr hEmptyCMS
    have hu₂ : (Set.univ : Set X) = ∅ := Set.univ_eq_empty_iff.mpr hX
    rw [hu₁, hu₂, Metric.diam_empty, Metric.diam_empty]
  · set D : ℝ := Metric.diam (Set.univ : Set X)
    have hD : 0 ≤ D := Metric.diam_nonneg
    have hdist_le : ∀ μ ν : CouplingMetricSpace X, dist μ ν ≤ D := by
      intro μ ν
      obtain ⟨ξ, hξ⟩ := nonempty_admissibleRiskMeasures μ.toMeasure ν.toMeasure
      have hmax : couplingMaxDist ξ ≤ D := by
        rw [couplingMaxDist_le_iff ξ hD]
        intro p hp
        exact Metric.dist_le_diam_of_mem isCompact_univ.isBounded (Set.mem_univ p.1)
          (Set.mem_univ p.2)
      have hbdd : BddBelow (couplingMaxDist '' admissibleRiskMeasures μ.toMeasure ν.toMeasure) := by
        refine ⟨0, ?_⟩
        rintro y ⟨η, hη, rfl⟩
        exact couplingMaxDist_nonneg η
      rw [CouplingMetricSpace.dist_eq]
      exact (csInf_le hbdd ⟨ξ, hξ, rfl⟩).trans hmax
    have hbounded : Bornology.IsBounded (Set.univ : Set (CouplingMetricSpace X)) := by
      rw [Metric.isBounded_iff]
      refine ⟨D, fun μ hμ ν hν ↦ hdist_le μ ν⟩
    refine le_antisymm ?_ ?_
    · exact Metric.diam_le_of_forall_dist_le hD fun μ hμ ν hν ↦ hdist_le μ ν
    · let embed : X → CouplingMetricSpace X :=
        fun x ↦ CouplingMetricSpace.ofMeasure (NormedMonetaryRiskMeasure.dirac x)
      have himg : Metric.diam (embed '' Set.univ) = D := isometry_dirac.diam_image Set.univ
      rw [← himg]
      exact Metric.diam_mono (Set.subset_univ _) hbounded

end CouplingMetricSpaceSection

/-! ### Topology comparison, non-Dirac witnesses, and counterexamples -/

section TopologyComparisonAndCounterexamples

/-- The identity map `CouplingMetricSpace.toMeasure` from `(O(X), ρ_O)` to
`NormedMonetaryRiskMeasure X` equipped with the pointwise convergence topology is continuous. -/
theorem continuous_toMeasure {X : Type*} [MetricSpace X] [CompactSpace X] :
    Continuous (CouplingMetricSpace.toMeasure :
      CouplingMetricSpace X → NormedMonetaryRiskMeasure X) := by
  rw [continuous_induced_rng, continuous_pi_iff]
  intro φ
  rw [Metric.continuous_iff]
  intro μ₀ ε hε
  obtain ⟨δ, hδ, hunif⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous φ.continuous) (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun μ hμ ↦ ?_⟩
  rw [dist_comm, CouplingMetricSpace.dist_eq] at hμ
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_admissible_couplingDist_eq μ₀.toMeasure μ.toMeasure
  have hsupp : ∀ p ∈ support ξ, dist p.1 p.2 < δ := fun p hp ↦
    lt_of_le_of_lt ((isGreatest_couplingMaxDist ξ).2 ⟨p, hp, rfl⟩) (hξ_eq ▸ hμ)
  rw [mem_admissibleRiskMeasures_iff] at hξ_mem
  have h1 : μ₀.toMeasure φ ≤ μ.toMeasure φ + ε / 2 := by
    have hmono : ξ (φ.comp proj12_1) ≤
        ξ (φ.comp proj12_2 + ContinuousMap.const (X × X) (ε / 2)) := by
      refine le_of_leOn_support ξ fun p hp ↦ ?_
      have hdist := hunif (hsupp p hp)
      rw [Real.dist_eq] at hdist
      simp only [ContinuousMap.comp_apply, proj12_1_apply, proj12_2_apply,
        ContinuousMap.add_apply, ContinuousMap.const_apply]
      linarith [(abs_sub_lt_iff.mp hdist).1]
    rw [ξ.map_add_const, ← functorMap_apply proj12_1 ξ φ, ← functorMap_apply proj12_2 ξ φ,
      hξ_mem.1, hξ_mem.2] at hmono
    exact hmono
  have h2 : μ.toMeasure φ ≤ μ₀.toMeasure φ + ε / 2 := by
    have hmono : ξ (φ.comp proj12_2) ≤
        ξ (φ.comp proj12_1 + ContinuousMap.const (X × X) (ε / 2)) := by
      refine le_of_leOn_support ξ fun p hp ↦ ?_
      have hdist := hunif (hsupp p hp)
      rw [Real.dist_eq] at hdist
      simp only [ContinuousMap.comp_apply, proj12_1_apply, proj12_2_apply,
        ContinuousMap.add_apply, ContinuousMap.const_apply]
      linarith [(abs_sub_lt_iff.mp hdist).2]
    rw [ξ.map_add_const, ← functorMap_apply proj12_2 ξ φ, ← functorMap_apply proj12_1 ξ φ,
      hξ_mem.2, hξ_mem.1] at hmono
    exact hmono
  change dist (μ.toMeasure φ) (μ₀.toMeasure φ) < ε
  rw [Real.dist_eq, abs_sub_lt_iff]
  exact ⟨by linarith, by linarith⟩

/-- On a compact Hausdorff space `X`, the Dirac map `NormedMonetaryRiskMeasure.dirac` is a
topological embedding into `NormedMonetaryRiskMeasure X` equipped with the pointwise convergence
topology. -/
theorem isEmbedding_dirac_pointwise {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] :
    Topology.IsEmbedding (NormedMonetaryRiskMeasure.dirac : X → NormedMonetaryRiskMeasure X) :=
  (NormedMonetaryRiskMeasure.continuous_dirac.isClosedEmbedding
    NormedMonetaryRiskMeasure.dirac_injective).isEmbedding

/-- On `unitInterval`, the coupling distance between `dirac 0` and
`(1 - 1/(n + 2)) * dirac 0 + (1/(n + 2)) * dirac 1` equals `1` for every `n : ℕ`. -/
theorem couplingDist_dirac_convexComb_unitInterval (n : ℕ)
    (ht0 : 0 ≤ (1 / (n + 2 : ℝ))) (ht1 : (1 / (n + 2 : ℝ)) ≤ 1) :
    couplingDist (NormedMonetaryRiskMeasure.dirac (0 : unitInterval))
      (NormedMonetaryRiskMeasure.convexComb (1 / (n + 2 : ℝ)) ht0 ht1
        (NormedMonetaryRiskMeasure.dirac 0) (NormedMonetaryRiskMeasure.dirac 1)) = 1 := by
  let μ₀ : NormedMonetaryRiskMeasure unitInterval := NormedMonetaryRiskMeasure.dirac 0
  let μ₁ : NormedMonetaryRiskMeasure unitInterval :=
    NormedMonetaryRiskMeasure.convexComb (1 / (n + 2 : ℝ)) ht0 ht1
      (NormedMonetaryRiskMeasure.dirac 0) (NormedMonetaryRiskMeasure.dirac 1)
  refine le_antisymm ?_ ?_
  · obtain ⟨ξ, hξ⟩ := nonempty_admissibleRiskMeasures μ₀ μ₁
    have hmax : couplingMaxDist ξ ≤ 1 := by
      rw [couplingMaxDist_le_iff ξ zero_le_one]
      intro p hp
      rw [Subtype.dist_eq, Real.dist_eq, abs_sub_le_iff]
      refine ⟨?_, ?_⟩
      · linarith [unitInterval.nonneg p.2, unitInterval.le_one p.1]
      · linarith [unitInterval.nonneg p.1, unitInterval.le_one p.2]
    have hbdd : BddBelow (couplingMaxDist '' admissibleRiskMeasures μ₀ μ₁) := by
      refine ⟨0, ?_⟩
      rintro y ⟨η, hη, rfl⟩
      exact couplingMaxDist_nonneg η
    exact (csInf_le hbdd ⟨ξ, hξ, rfl⟩).trans hmax
  · refine le_csInf ((nonempty_admissibleRiskMeasures μ₀ μ₁).image couplingMaxDist) ?_
    rintro y ⟨ξ, hξ, rfl⟩
    have h01 : ((0 : unitInterval), (1 : unitInterval)) ∈ support ξ :=
      mem_support_of_mem_admissible_dirac_zero n ht0 ht1 hξ
    have hdist : dist (0 : unitInterval) (1 : unitInterval) ≤ couplingMaxDist ξ :=
      (isGreatest_couplingMaxDist ξ).2 ⟨((0 : unitInterval), (1 : unitInterval)), h01, rfl⟩
    rw [Subtype.dist_eq, Real.dist_eq] at hdist
    change |(0 : ℝ) - 1| ≤ couplingMaxDist ξ at hdist
    norm_num at hdist
    exact hdist

/-- Counterexample refuting the claim that the coupling metric generates the pointwise convergence
topology: on `unitInterval`, `CouplingMetricSpace.ofMeasure` is not continuous. -/
theorem not_continuous_ofMeasure_unitInterval :
    ¬ Continuous (CouplingMetricSpace.ofMeasure :
      NormedMonetaryRiskMeasure unitInterval → CouplingMetricSpace unitInterval) := by
  intro hcont
  have ht0 : ∀ n : ℕ, 0 ≤ (1 / (n + 2 : ℝ)) := fun n ↦ by positivity
  have ht1 : ∀ n : ℕ, (1 / (n + 2 : ℝ)) ≤ 1 := fun n ↦ by
    have hle : (1 : ℝ) ≤ n + 2 := by linarith
    exact div_le_one_of_le₀ hle (by positivity)
  let μ₀ : NormedMonetaryRiskMeasure unitInterval := NormedMonetaryRiskMeasure.dirac 0
  let μ : ℕ → NormedMonetaryRiskMeasure unitInterval := fun n ↦
    NormedMonetaryRiskMeasure.convexComb (1 / (n + 2 : ℝ)) (ht0 n) (ht1 n)
      (NormedMonetaryRiskMeasure.dirac 0) (NormedMonetaryRiskMeasure.dirac 1)
  have hlim : Filter.Tendsto μ Filter.atTop (nhds μ₀) := by
    rw [NormedMonetaryRiskMeasure.tendsto_iff_forall_eval]
    intro φ
    have hinv : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n + 2 : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hconv : Filter.Tendsto
        (fun n : ℕ ↦ (1 - 1 / (n + 2 : ℝ)) * φ 0 + (1 / (n + 2 : ℝ)) * φ 1)
        Filter.atTop (nhds ((1 - 0) * φ 0 + 0 * φ 1)) :=
      ((tendsto_const_nhds.sub hinv).mul tendsto_const_nhds).add
        (hinv.mul tendsto_const_nhds)
    simpa [μ, μ₀] using hconv
  have hmetric : Filter.Tendsto (fun n ↦ CouplingMetricSpace.ofMeasure (μ n))
      Filter.atTop (nhds (CouplingMetricSpace.ofMeasure μ₀)) :=
    hcont.continuousAt.tendsto.comp hlim
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hmetric (1 / 2) (by norm_num)
  have hdist : dist (CouplingMetricSpace.ofMeasure (μ N)) (CouplingMetricSpace.ofMeasure μ₀) <
      1 / 2 := hN N le_rfl
  rw [dist_comm, CouplingMetricSpace.dist_eq, CouplingMetricSpace.toMeasure_ofMeasure,
    CouplingMetricSpace.toMeasure_ofMeasure] at hdist
  change couplingDist (NormedMonetaryRiskMeasure.dirac (0 : unitInterval))
    (NormedMonetaryRiskMeasure.convexComb (1 / (N + 2 : ℝ)) (ht0 N) (ht1 N)
      (NormedMonetaryRiskMeasure.dirac 0) (NormedMonetaryRiskMeasure.dirac 1)) < 1 / 2 at hdist
  rw [couplingDist_dirac_convexComb_unitInterval N (ht0 N) (ht1 N)] at hdist
  norm_num at hdist

/-- Discrete `0-1` metric space structure on `Bool` compatible with `instTopologicalSpaceBool`. -/
scoped instance instMetricSpaceBoolDiscrete : MetricSpace Bool :=
  MetricSpace.ofDistTopology (fun a b : Bool ↦ if a = b then 0 else 1)
    (fun a ↦ ite_eq_left rfl)
    (fun a b ↦ by cases a <;> cases b <;> rfl)
    (fun a b c ↦ by cases a <;> cases b <;> cases c <;> norm_num)
    (fun s ↦ by
      refine ⟨fun hs x hx ↦ ⟨1, zero_lt_one, fun y hy ↦ ?_⟩, fun hs ↦ isOpen_discrete s⟩
      have hxy : x = y := by
        by_contra hne
        rw [ite_eq_right hne] at hy
        linarith
      rwa [← hxy])
    (fun a b h ↦ by
      by_contra hne
      rw [ite_eq_right hne] at h
      norm_num at h)

private lemma bool_dist_le_one (a b : Bool) : dist a b ≤ 1 := by
  cases a <;> cases b
  · change (if (false : Bool) = false then (0 : ℝ) else 1) ≤ 1
    norm_num
  · change (if (false : Bool) = true then (0 : ℝ) else 1) ≤ 1
    norm_num
  · change (if (true : Bool) = false then (0 : ℝ) else 1) ≤ 1
    norm_num
  · change (if (true : Bool) = true then (0 : ℝ) else 1) ≤ 1
    norm_num

private lemma bool_dist_eq_one_of_ne {a b : Bool} (hne : a ≠ b) : dist a b = 1 :=
  ite_eq_right hne

/-- On `Bool` equipped with the discrete metric, the coupling distance `couplingDist` is the
discrete `0-1` metric: `couplingDist μ₁ μ₂ = 1` whenever `μ₁ ≠ μ₂`. -/
theorem couplingDist_bool_eq_one_of_ne {μ₁ μ₂ : NormedMonetaryRiskMeasure Bool} (hne : μ₁ ≠ μ₂) :
    couplingDist μ₁ μ₂ = 1 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨ξ, hξ⟩ := nonempty_admissibleRiskMeasures μ₁ μ₂
    have hmax : couplingMaxDist ξ ≤ 1 := by
      rw [couplingMaxDist_le_iff ξ zero_le_one]
      intro p hp
      exact bool_dist_le_one p.1 p.2
    have hbdd : BddBelow (couplingMaxDist '' admissibleRiskMeasures μ₁ μ₂) := by
      refine ⟨0, ?_⟩
      rintro y ⟨η, hη, rfl⟩
      exact couplingMaxDist_nonneg η
    exact (csInf_le hbdd ⟨ξ, hξ, rfl⟩).trans hmax
  · obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_admissible_couplingDist_eq μ₁ μ₂
    obtain ⟨p, hp, hy_eq⟩ := (isGreatest_couplingMaxDist ξ).1
    have hne_zero : dist p.1 p.2 ≠ 0 := by
      intro hzero
      have hdist_zero : couplingDist μ₁ μ₂ = 0 := hξ_eq.trans (hy_eq.symm.trans hzero)
      exact hne ((couplingDist_eq_zero_iff μ₁ μ₂).mp hdist_zero)
    have hp_ne : p.1 ≠ p.2 := dist_ne_zero.mp hne_zero
    have h1 : 1 ≤ dist p.1 p.2 := (bool_dist_eq_one_of_ne hp_ne).ge
    exact h1.trans (hy_eq.trans hξ_eq.symm).le

/-- On `Bool` equipped with the discrete metric, `CouplingMetricSpace Bool` is discrete and
infinite, hence not compact (in contrast to `NormedMonetaryRiskMeasure Bool` with the pointwise
topology, which is compact). -/
theorem not_compactSpace_couplingMetricSpace_bool :
    ¬ CompactSpace (CouplingMetricSpace Bool) := by
  intro hcomp
  have hdisc : DiscreteTopology (CouplingMetricSpace Bool) := by
    rw [discreteTopology_iff_isOpen_singleton]
    intro μ
    have hball : ({μ} : Set (CouplingMetricSpace Bool)) = Metric.ball μ (1 / 2) := by
      ext ν
      simp only [Set.mem_singleton_iff, Metric.mem_ball]
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · rw [h, dist_self]
        norm_num
      · by_contra hne
        have hne' : ν.toMeasure ≠ μ.toMeasure := fun hmeas ↦ hne (CouplingMetricSpace.ext hmeas)
        rw [CouplingMetricSpace.dist_eq, couplingDist_bool_eq_one_of_ne hne'] at h
        norm_num at h
    rw [hball]
    exact Metric.isOpen_ball
  have hfin : Finite (CouplingMetricSpace Bool) := finite_of_compact_of_discrete
  have ht0 : ∀ n : ℕ, 0 ≤ (1 / (n + 2 : ℝ)) := fun n ↦ by positivity
  have ht1 : ∀ n : ℕ, (1 / (n + 2 : ℝ)) ≤ 1 := fun n ↦ by
    have hle : (1 : ℝ) ≤ n + 2 := by linarith
    exact div_le_one_of_le₀ hle (by positivity)
  let f : ℕ → CouplingMetricSpace Bool := fun n ↦
    CouplingMetricSpace.ofMeasure
      (NormedMonetaryRiskMeasure.convexComb (1 / (n + 2 : ℝ)) (ht0 n) (ht1 n)
        (NormedMonetaryRiskMeasure.dirac false) (NormedMonetaryRiskMeasure.dirac true))
  let φ : C(Bool, ℝ) := ⟨fun b ↦ cond b 1 0, continuous_of_discreteTopology⟩
  have hfalse : φ false = 0 := rfl
  have htrue : φ true = 1 := rfl
  have hinj : Function.Injective f := by
    intro m n hmn
    have hev : (f m).toMeasure φ = (f n).toMeasure φ :=
      DFunLike.congr_fun (congrArg CouplingMetricSpace.toMeasure hmn) φ
    simp only [f, CouplingMetricSpace.toMeasure_ofMeasure,
      NormedMonetaryRiskMeasure.convexComb_apply, NormedMonetaryRiskMeasure.dirac_apply,
      hfalse, htrue] at hev
    have hinv : (1 : ℝ) / ((m : ℝ) + 2) = 1 / ((n : ℝ) + 2) := by linarith
    have hdiv := (div_eq_div_iff (by positivity) (by positivity)).mp hinv
    exact Nat.cast_injective (R := ℝ) (by linarith)
  have hinf : Infinite (CouplingMetricSpace Bool) := Infinite.of_injective f hinj
  exact @not_finite _ hinf hfin

/-- Intended-domain non-Dirac witness on `unitInterval`: for every `t : unitInterval`, the
coupling distance between `dirac 0` and `(1/2) * dirac 0 + (1/2) * dirac t` equals `(t : ℝ)`. -/
theorem couplingDist_dirac_convexComb_scale (t : unitInterval) :
    couplingDist (NormedMonetaryRiskMeasure.dirac (0 : unitInterval))
      (NormedMonetaryRiskMeasure.convexComb (1 / 2) (by norm_num) (by norm_num)
        (NormedMonetaryRiskMeasure.dirac 0) (NormedMonetaryRiskMeasure.dirac t)) = (t : ℝ) := by
  let μ₀ : NormedMonetaryRiskMeasure unitInterval := NormedMonetaryRiskMeasure.dirac 0
  let μ₁ : NormedMonetaryRiskMeasure unitInterval :=
    NormedMonetaryRiskMeasure.convexComb (1 / 2) (by norm_num) (by norm_num)
      (NormedMonetaryRiskMeasure.dirac 0) (NormedMonetaryRiskMeasure.dirac t)
  refine le_antisymm ?_ ?_
  · rw [couplingDist_le_iff_strassen μ₀ μ₁ (unitInterval.nonneg t)]
    refine ⟨fun φ ψ hφψ ↦ ?_, fun φ ψ hψφ ↦ ?_⟩
    · have h00 : dist (0 : unitInterval) 0 ≤ (t : ℝ) := by
        simpa using unitInterval.nonneg t
      have h0t : dist (0 : unitInterval) t ≤ (t : ℝ) := by
        rw [Subtype.dist_eq, Real.dist_eq]
        change |(0 : ℝ) - (t : ℝ)| ≤ (t : ℝ)
        rw [zero_sub, abs_neg, abs_of_nonneg (unitInterval.nonneg t)]
      have h1 : φ 0 ≤ ψ 0 := hφψ 0 0 h00
      have h2 : φ 0 ≤ ψ t := hφψ 0 t h0t
      simp only [μ₀, μ₁, NormedMonetaryRiskMeasure.dirac_apply,
        NormedMonetaryRiskMeasure.convexComb_apply]
      linarith
    · have h00 : dist (0 : unitInterval) 0 ≤ (t : ℝ) := by
        simpa using unitInterval.nonneg t
      have h0t : dist (0 : unitInterval) t ≤ (t : ℝ) := by
        rw [Subtype.dist_eq, Real.dist_eq]
        change |(0 : ℝ) - (t : ℝ)| ≤ (t : ℝ)
        rw [zero_sub, abs_neg, abs_of_nonneg (unitInterval.nonneg t)]
      have h1 : ψ 0 ≤ φ 0 := hψφ 0 0 h00
      have h2 : ψ t ≤ φ 0 := hψφ 0 t h0t
      simp only [μ₀, μ₁, NormedMonetaryRiskMeasure.dirac_apply,
        NormedMonetaryRiskMeasure.convexComb_apply]
      linarith
  · set r : ℝ := couplingDist μ₀ μ₁
    have hr : 0 ≤ r := couplingDist_nonneg μ₀ μ₁
    have hstr := ((couplingDist_le_iff_strassen μ₀ μ₁ hr).mp le_rfl).2
    let φ : C(unitInterval, ℝ) := ⟨fun x ↦ (x : ℝ), continuous_subtype_val⟩
    let ψ : C(unitInterval, ℝ) :=
      ⟨fun y ↦ max 0 ((y : ℝ) - r),
        continuous_const.max (continuous_subtype_val.sub continuous_const)⟩
    have hle : μ₁ ψ ≤ μ₀ φ := by
      refine hstr φ ψ fun x y hxy ↦ ?_
      rw [Subtype.dist_eq, Real.dist_eq] at hxy
      have hsub : (y : ℝ) - r ≤ (x : ℝ) := by linarith [(abs_sub_le_iff.mp hxy).2]
      exact max_le (unitInterval.nonneg x) hsub
    have h0 : ((0 : unitInterval) : ℝ) = 0 := rfl
    have hψ0 : ψ 0 = 0 := by
      simp only [ψ, ContinuousMap.coe_mk, h0]
      exact max_eq_left (by linarith)
    have hψt : (t : ℝ) - r ≤ ψ t := le_max_right 0 ((t : ℝ) - r)
    simp only [μ₀, μ₁, NormedMonetaryRiskMeasure.dirac_apply,
      NormedMonetaryRiskMeasure.convexComb_apply] at hle
    have hφ0 : φ 0 = 0 := rfl
    rw [hψ0, hφ0] at hle
    linarith

end TopologyComparisonAndCounterexamples

end Papers.arxiv_1906_11205
