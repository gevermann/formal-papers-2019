# Unifying Computational Entropies via Kullback--Leibler Divergence (`arXiv:1902.11202`)

Lean 4 (`v4.36.0`) formalization of Rohit Agrawal, Yi-Hsiu Chen, Thibaut Horel, and Salil Vadhan,
*Unifying computational entropies via Kullback--Leibler divergence* (`arXiv:1902.11202v2`; Advances
in Cryptology – Crypto 2019, LNCS 11693, pp. 831–858).

All definitions, lemmas, propositions, theorems, corollaries, and non-vacuity witnesses compile
with zero `sorry`s strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Unifying computational entropies via Kullback-Leibler divergence*
- **Author(s)**: Rohit Agrawal, Yi-Hsiu Chen, Thibaut Horel, Salil Vadhan
- **Copyright**: Copyright © 2019 Rohit Agrawal, Yi-Hsiu Chen, Thibaut Horel, Salil Vadhan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1902.11202 (`arXiv:1902.11202v2`); DOI: https://doi.org/10.1007/978-3-030-26951-7_28; Advances in Cryptology - Crypto 2019, Lecture Notes in Computer Science 11693, 2019, pp. 831-858
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

| Module | Contents |
| --- | --- |
| `Papers/arxiv_1902_11202.lean` | Thin umbrella re-exporting all submodules |
| `Papers/arxiv_1902_11202/InformationTheory.lean` | Section 2 & Appendix A Lemma A.1: flat distributions, entropy & KL chain rules, data processing, $\delta$-min KL, rejection convexity |
| `Papers/arxiv_1902_11202/ComputationalModel.lean` | Randomized De Morgan Boolean circuits (`Cslib.Circuits.Boolean`), two-block & online $m$-block generators, prefix flattening, explicit Algorithm 1 rejection-sampling circuits |
| `Papers/arxiv_1902_11202/SearchHardness.lean` | Section 3 & Appendix A Theorem 3.8: distributional search problems (`Cslib.Probability.DistributionalSearchProblem`), OWFs, KL hardness, relative pseudoentropy, witness hardness |
| `Papers/arxiv_1902_11202/OnlineSimulation.lean` | Section 4.1 (Part 1): multi-block chain rules, online simulators (Def. 4.1), next-block KL hardness (Def. 4.2), Theorem 4.3 & witness-block note |
| `Papers/arxiv_1902_11202/RejectionSampling.lean` | Section 4.1 (Part 2): $T$-trial rejection-sampling law (Algorithm 1), next-block inaccessible relative entropy (Def. 4.4), Lemmas 4.5 & 4.6 |
| `Papers/arxiv_1902_11202/BlockKLHardness.lean` | Section 4.1 (Part 3): witness-block + rejection-sampling samplewise decomposition and Theorem 4.7 |
| `Papers/arxiv_1902_11202/InaccessibleEntropy.lean` | Section 4.2: inaccessible entropy (Def. 4.8), flat-distribution equivalence (Thm. 4.9), OWF construction (Thm. 4.10), strong OWF corollary (Cor. 4.11), non-vacuity witnesses |

## Paper-to-Lean Theorem Mapping

All declarations live in `namespace Papers.arxiv_1902_11202` and reuse canonical upstream
carriers from `Mathlib`, `Cslib` (`Cslib.Circuits.Boolean`, `Cslib.Foundations.Data.BitString`,
`Cslib.Probability.PMF`, `Cslib.Probability.DistributionalSearchProblem`), and `CslibFrontier`
(`CslibFrontier.Probability.{Conditioning,Divergence,Entropy,PMF}`).

| Source Item | Source Location | Lean Declaration |
| --- | --- | --- |
| Flat distributions & Prop. 2.3 (entropy chain rule) | `sections/preliminaries.tex` | `IsFlat`, `IsFlat.entropy_eq_logb_card`, `sampleEntropy_chain_rule`, `entropy_chain_rule` |
| Prop. 2.6 (KL chain rule) | `sections/preliminaries.tex` (`prop:kl-chain`) | `sampleKLDiv_chain_rule`, `klDivBits_chain_rule`, `klDivBits_multiblock_chain_rule` |
| Prop. 2.7 (data processing) | `sections/preliminaries.tex` (`lemma:dec`) | `klDivBits_map_le`, `klDivBits_map_of_injective` |
| Def. 2.8 ($\delta$-min relative entropy) | `sections/preliminaries.tex` | `minKLDiv`, `lt_minKLDiv_iff`, `minKLDiv_le_iff` |
| Def. 3.1 & Example (search problems & OWFs) | `sections/search.tex` (`defn:search`, `ex:invf`) | `SearchProblem`, `SearchProblem.IsHard`, `owfSearchProblem`, `IsOneWayCircuit`, `owfSearchProblem_isHard_of_isOneWay` |
| Def. 3.2 (KL & $\delta$-min KL hardness) | `sections/search.tex` (`def:kl-hard`) | `HasKLHardness`, `HasKLHardnessStrict`, `HasMinKLHardness`, `HasMinKLHardnessStrict` |
| Theorem 3.3 (search hardness $\Rightarrow$ KL hardness) | `sections/search.tex` (`thm:kl-hard`) | `thm_kl_hard_ge`, `thm_kl_hard_strict_of_strict` |
| Lemma 3.4 (KL-to-solver reduction) | `sections/search.tex` (`lem:kl-hard`) | `lemma_kl_hard_expected`, `lemma_kl_hard_min` |
| Def. 3.5 & Cor. 3.6 (relative pseudoentropy) | `sections/search.tex:195-217` | `HasRelativePseudoentropy`, `corollary_owf_kl_hard_and_relative_pseudoentropy` |
| Def. 3.7 & Thm. 3.8 (witness hardness) | `sections/search.tex:233-269`, `sections/appendix.tex:22-54` | `HasWitnessKLHardness`, `HasWitnessMinKLHardness`, `thm_witness_kl_hard_ge`, `thm_witness_kl_hard_strict_of_strict` |
| Def. 4.1 (online simulator) | `sections/ie.tex:18-30` | `OnlineSimulator`, `onlineSimPrefixPMF`, `sampleKLDiv_onlineSim_eq_flat` |
| Def. 4.2 & Thm. 4.3 (next-block KL hardness) | `sections/ie.tex:48-99` (`def:nb-hire`, `thm:hire-nb-hire`) | `HasNextBlockKLHardness`, `HasNextBlockKLHardnessStrict`, `thm_hire_nb_hire` |
| Algorithm 1 (bounded rejection sampling) | `sections/ie.tex` (`algo:bounded`) | `decodeBlockRej`, `exists_blockRejCircuit`, `OnlineBlockGen.exists_rejSimCircuit`, `blockRejPMF`, `OnlineBlockGen.toRejOnlineSimulator` |
| Def. 4.4 (next-block inaccessible KL) | `sections/ie.tex:150-180` (`def:block-hard`) | `HasNextBlockInaccRelEntropy`, `HasNextBlockInaccMinRelEntropy`, `conditionalSnd_inaccStepPMF_eq`, `conditionalSnd_dummyInaccStepPMF_eq` |
| Lemma 4.5 (rejection-sampling KL split) | `sections/ie.tex` (`lem:bkl-reduction`) | `lemma_bkl_reduction_block`, `lemma_bkl_reduction` |
| Lemma 4.6 & Appendix A Lemma A.1 | `sections/ie.tex` (`lem:stexpectation`), `sections/appendix.tex:2-4` (`claim:convex`) | `rejFun`, `convexOn_rejFun`, `expected_log_inv_one_sub_pow_le`, `lemma_stexpectation` |
| Theorem 4.7 (witness hardness $\Rightarrow$ next-block inaccessible KL) | `sections/ie.tex:291-386` (`thm:bkl-hard`) | `witness_bkl_sample_decomp`, `thm_bkl_hard_expected`, `thm_bkl_hard_min`, `thm_bkl_hard_asymptotic_params` |
| Def. 4.8 (inaccessible entropy) | `sections/ie.tex:402-429` (`def:ie`) | `HasInaccessibleEntropy`, `HasInaccessibleMaxEntropy` |
| Theorem 4.9 (equivalence on flat distributions) | `sections/ie.tex:447-487` (`thm:nb-inacc`) | `thm_nb_inacc_sample`, `thm_nb_inacc_expected`, `thm_nb_inacc` |
| Theorem 4.10 (inaccessible entropy from OWFs) | `sections/ie.tex:495-525` | `owfBlockDist`, `isFlat_owfBlockDist`, `thm_owf_inaccessible_entropy`, `thm_owf_inaccessible_max_entropy`, `thm_owf_inaccessible_entropy_asymptotic`, `thm_owf_inaccessible_max_entropy_asymptotic` |
| Corollary 4.11 (strong OWFs, Thm. 4.2 of [HRVW16]) | `sections/ie.tex:538-545` | `IsStrongOWFFamily`, `cor_strong_owf_inaccessible_entropy` |
| Joint-hypothesis non-vacuity witnesses | — | `nonvacuity_owf_inaccessible_entropy`, `nonvacuity_search_hardness_and_nb_hire` |

## Formalization Notes

1. **Boundary inequalities in Theorem 3.3, Corollary 3.6, and Theorem 3.8 (`sections/search.tex:125-134`, `sections/search.tex:261-269`, `arXiv:1902.11202v2`):**
   Definition 3.2 (`def:kl-hard`) uses strict inequalities (`KL > Δ`, `KL_min^δ > Δ`), whereas the
   introduction (`def:KL-hard-intro`) uses non-strict inequalities (`KL ≥ Δ`). At the boundary
   $\varepsilon = 1$ (where $\log_2(1/\varepsilon) = 0$, achieved with exact equality by a
   zero-divergence simulator on a $(t, 1)$-hard problem) or at $\delta = 0$ (where
   $\mathrm{KL}_{\min}^0 = -\infty$), the strict inequality does not follow from non-strict
   $(t, \varepsilon)$-hardness alone. Both boundary phenomena are verified directly under standard
   Lean axioms by `Papers.arxiv_1902_11202.thm_kl_hard_strict_counterexample_eps_one` and
   `Papers.arxiv_1902_11202.thm_kl_hard_strict_counterexample_delta_zero`. The formalization
   establishes both the sharp non-strict conclusions (`thm_kl_hard_ge`, `thm_witness_kl_hard_ge`)
   under standard $(t, \varepsilon)$-hardness ($\varepsilon > 0, \delta > 0$) and the strict
   conclusions (`thm_kl_hard_strict_of_strict`, `thm_witness_kl_hard_strict_of_strict`) under
   strict $(t, \varepsilon)$-hardness. All downstream theorems in Section 4 (Theorems 4.7, 4.9,
   4.10, and Corollary 4.11) require only the non-strict witness-hardness inequalities and obtain
   strict `>` bounds via the strict rejection-sampling slack $\Delta' > 0$.

2. **Witness block in Definition 4.2 and Theorem 4.3 (`sections/ie.tex:48-99`, `arXiv:1902.11202v2`):**
   In the literal text of Definition 4.2 (`def:nb-hire`) and Theorem 4.3 (`thm:hire-nb-hire`), the
   search relation $\Pi$ is checked on $(Y_1, \dots, Y_m)$ while the online generator
   $\widetilde{\mathsf{G}}$ is stated to output only $m$ blocks without a witness block, leaving no
   relation between $\widetilde{\mathsf{G}}$ and $\Pi$ unless the final witness block is included
   (as done in the proof of Theorem 4.3 and in the rest of Section 4). The compiling counterexample
   `Papers.arxiv_1902_11202.thm_hire_nb_hire_literal_counterexample` (proved under standard Lean
   axioms on a non-vacuous $1$-block instance with $t = 6$) shows that the literal $m$-block
   statement without a witness block fails when a trivial online generator matches $Y$ exactly.
   Including the $(m + 1)$-st witness block yields `HasNextBlockKLHardness` /
   `HasNextBlockKLHardnessStrict` and the repaired Theorem 4.3 (`thm_hire_nb_hire`), matching the
   proof and the witness-augmented $(m + 1)$-block framework of Section 4.
