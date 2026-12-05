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

public import Papers.arxiv_1906_11205.Defs
public import Papers.arxiv_1906_11205.SupportAndExtension
public import Papers.arxiv_1906_11205.TwoPointExamples
public import Papers.arxiv_1906_11205.Couplings
public import Papers.arxiv_1906_11205.CouplingMetric

/-!
# On a Metric on the Space of Monetary Risk Measures

Formalization in Lean 4 (`v4.36.0`) under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) of Sh. A. Ayupov and A. A. Zaitov, "On a metric on the space of monetary risk
measures" (`arXiv:1906.11205v1`, https://arxiv.org/abs/1906.11205).

## Scope and Overview

All valid theorems, propositions, and corollaries from `arXiv:1906.11205v1` are formalized and
proved unconditionally under standard Lean axioms, while three source discrepancies identified
during formalization (Example 1.1 Equations (1)–(2), Proposition 2.1, and Theorem 3.2) are
documented in `README.md` (`## Formalization Notes`) with compiling counterexamples and repaired
statements:

* `Papers.arxiv_1906_11205.Defs`: monetary and normed monetary risk measure predicates
  (`IsMonetaryRiskMeasure`, `IsNormedMonetaryRiskMeasure`), the bundled space
  `NormedMonetaryRiskMeasure X` (`O(X)`), lattice structure, pointwise convergence topology,
  compactness and Hausdorff separation, Dirac measures `dirac`, convex combinations `convexComb`,
  $O$-convexity (`IsOConvex`) and closure under binary intersections (`IsOConvex.inter`), and
  covariant functoriality `functorMap`.
* `Papers.arxiv_1906_11205.SupportAndExtension`: $A$-subspaces (`IsASubspace`), the
  Hahn–Banach extension theorem (`hahnBanachExtension`, `exists_extension_of_isASubspace`),
  preservation of surjections and embeddings under `functorMap`, concentration (`IsConcentratedOn`)
  and Radul's restriction characterization (`isConcentratedOn_iff_eqOn`), minimal closed support
  `support`, and support equivalence (`restrictToSupport`, `support_equiv_iff`).
* `Papers.arxiv_1906_11205.TwoPointExamples`: formalization of the Section 1 two-point
  example on `Bool` (`exampleAlpha`, `exampleFunctional`), branch-overlap and non-monotonicity
  counterexamples (`exampleAlpha_fourth_fifth_overlap`,
  `not_isNormedMonetaryRiskMeasure_exampleFunctional`), the repaired zero-lag family
  (`isNormedMonetaryRiskMeasure_repairedExampleFunctional`), and uncountability of
  `NormedMonetaryRiskMeasure Bool` (`not_countable_normedMonetaryRiskMeasure_bool`).
* `Papers.arxiv_1906_11205.Couplings`: product projections, admissible couplings
  `admissibleRiskMeasures` (`Λ(μ₁, μ₂)`), coupling existence (`nonempty_admissibleRiskMeasures`),
  triple gluing (`exists_gluing_riskMeasure`), Strassen-type coupling support characterization
  (`exists_admissible_support_subset_dist_le`), repaired sequential diagonal concentration
  (`exists_admissible_support_subset_of_strassen`, `exists_admissible_support_subset_dirac`), and
  counterexamples to sequential diagonal concentration under pointwise convergence alone
  (`not_prop_diagneigh`, `not_prop_diagneigh_constSupport`).
* `Papers.arxiv_1906_11205.CouplingMetric`: coupling diameter `couplingMaxDist`, coupling
  distance `couplingDist` (`ρ_O`), infimum attainment (`exists_admissible_couplingDist_eq`),
  Strassen duality (`couplingDist_le_iff_strassen`), metric space structure `CouplingMetricSpace X`
  (`instMetricSpaceCouplingMetricSpace`), isometric Dirac extension (`isometry_dirac`), diameter
  equality (`diam_couplingMetricSpace_eq`), continuity into the pointwise topology
  (`continuous_toMeasure`), discontinuity of the inverse map
  (`not_continuous_ofMeasure_unitInterval`, `not_compactSpace_couplingMetricSpace_bool`), and
  non-Dirac metric witnesses on `unitInterval` (`couplingDist_dirac_convexComb_scale`).

## Source correspondence

* Section 1: `Papers.arxiv_1906_11205.Defs`, `Papers.arxiv_1906_11205.SupportAndExtension`,
  `Papers.arxiv_1906_11205.TwoPointExamples`.
* Section 2: `Papers.arxiv_1906_11205.Couplings`.
* Section 3: `Papers.arxiv_1906_11205.CouplingMetric`.

## Formalization notes

See `README.md` (`## Formalization Notes`) for full details, compiling Lean counterexamples, and
repaired formulations of Example 1.1 (Equations (1)–(2)), Proposition 2.1, Theorem 3.1's triangle
inequality proof step, and Theorem 3.2.
-/

@[expose] public section

namespace Papers.arxiv_1906_11205

end Papers.arxiv_1906_11205
