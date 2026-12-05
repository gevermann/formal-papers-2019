# Adaptive Estimation for Approximate $k$-Nearest-Neighbor Computations (`arXiv:1902.09465`)

Lean 4 (`v4.36.0`) formalization of Daniel LeJeune, Richard G. Baraniuk, and Reinhard Heckel,
*"Adaptive Estimation for Approximate $k$-Nearest-Neighbor Computations"* (`arXiv:1902.09465`,
AISTATS 2019).

## Scope & Status

All proofs in `Papers.arxiv_1902_09465` are verified without `sorry` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) with zero megatheorem axioms:

- **Upper-bound theory (proved unconditionally)**: Algorithm 1 (`alg:HLUCB`), Lemma 3
  (`lem:probound`, both the Footnote 2 regime $\delta \in (0, 0.05)$ and the full regime
  $\delta \in (0, 1)$), Lemma 4 (`lem:oneisbad`), Fact 5 (`fact:uneedy`), Fact 6
  (`fact:bound-T`), Theorem 1 (`thm:$k$-NN`), Section 4.1 heap-update cost model
  (`sec:iteration-complexity`), and Section 4.2 incoherent subspace geometry.
- **Lower-bound theory (KL lemma proved; literal Theorem 2 refuted for $h \ge 1$ and repaired)**:
  Lemma 7 (`lem:changemeasure`) is proved unconditionally for general adaptive sequential
  bandit algorithms. During formalization we found that both the Section 7 LP claim
  (`main.tex:827-836`) and the unscaled literal statement of Theorem 2 (`thm:necessity`,
  `main.tex:516-529`) are false for $h \ge 1$. We prove an explicit counterexample algorithm and
  dataset disproving literal Theorem 2 for $h \ge 1$, establish the sharp $\frac{1}{h+1}$-scaled
  repaired lower bound for all $h < k$, and recover the exact unscaled Theorem 2 at $h = 0$.
- **Non-vacuity**: Unconditional non-degenerate joint-hypothesis witnesses are proved for both
  Theorem 1 (`theorem_knn_nonvacuity`) and the lower-bound framework
  (`theorem_necessity_nonvacuity`).

## Source & Attribution

- **Title**: *Adaptive Estimation for Approximate k-Nearest-Neighbor Computations*
- **Author(s)**: Daniel LeJeune, Richard G. Baraniuk, Reinhard Heckel
- **Copyright**: Copyright © 2019 Daniel LeJeune, Richard G. Baraniuk, Reinhard Heckel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1902.09465 (`arXiv:1902.09465`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

- **Theorem 2 (`thm:necessity`, `main.tex:516-529`, `arXiv:1902.09465`)**:
  Refuted for $h \ge 1$ by `Papers.arxiv_1902_09465.theorem_necessity_disproof` and
  `Papers.arxiv_1902_09465.exists_counterexample_literal_theorem_necessity` (using the
  explicit universally $(10000, e^{-20000})$-correct bandit algorithm
  `Papers.arxiv_1902_09465.detFastApproxKNN` on an $8$-dimensional $\{-1/2, 1/2\}^8$ dataset
  with $n = 30001$, $k = 20000$, $h = 10000$, achieving expected sample complexity at most
  $60{,}200{,}003 < 150{,}000{,}000 < N_{\mathrm{low}}$).
  The exact statement at $h = 0$ holds (`Papers.arxiv_1902_09465.theorem_necessity_exact`), and
  the sharp $\frac{1}{h+1}$-scaled lower bound holds for all $0 \le h < k$
  (`Papers.arxiv_1902_09465.theorem_necessity_repaired`).
- **Section 7 LP optimization claim (`main.tex:827-836`) and Appendix B symmetric bound (`main.tex:1145-1151`, `arXiv:1902.09465`)**:
  Refuted for $h \ge 1$ by `Papers.arxiv_1902_09465.lp_minimization_counterexample` and repaired
  by `Papers.arxiv_1902_09465.lp_minimization_repaired_lower_bound`.

Downstream results not formalized (depend on refuted `thm:necessity`): None (no subsequent
numbered theorem in the paper depends on Theorem 2; the informal remark comparing upper and lower
bounds at `main.tex:531-537` is prose commentary).

## Formalization Notes

1. **Section 7 LP and Theorem 2 (`thm:necessity`, `main.tex:516-529`, `main.tex:827-836`,
   `main.tex:1145-1151`, `arXiv:1902.09465`)**:
   In Section 7 (`main.tex:827-836`), the proof minimizes $\sum_{\ell \in S_2(\nu)} e_\ell$ over
   $e_\ell \ge 0$ subject to $\sum_{\ell \in \mathcal{M}} \mathrm{kl}_\ell e_\ell \ge \log(1/(2\delta))$
   for every subset $\mathcal{M} \subseteq S_2(\nu)$ of cardinality $h + 1$, and states that the
   optimum is $e_{k+1} = \cdots = e_{k+h} = 0$ and $e_\ell = \log(1/(2\delta))/\mathrm{kl}_\ell$
   for $\ell \ge k + 1 + h$. When $h \ge 1$, setting
   $e_\ell = \frac{\log(1/(2\delta))}{(h+1)\mathrm{kl}_\ell}$ for all $\ell \in S_2(\nu)$ (or
   $e_{k+1} = \cdots = e_{k+h} = 0$ with the remaining entries scaled by $1/(h+1)$ on the largest
   indices) already satisfies every $(h+1)$-subset constraint while reducing the objective by a
   factor approaching $h + 1$ (`lp_minimization_counterexample`).

   Moreover, this gap is not merely an artifact of the LP relaxation: an active coordinate-sampling
   algorithm can genuinely exploit the allowance of $h$ false positives to achieve expected sample
   complexity strictly smaller than the unscaled $N_{\mathrm{low}}$ (`theorem_necessity_disproof`,
   `exists_counterexample_literal_theorem_necessity`). Specifically, for $n = 30001$, $k = 20000$,
   $h = 10000$, $m = 8$, and $\delta = e^{-20000} \in (0, 0.14]$, the deterministic fixed-schedule
   algorithm `detFastApproxKNN` runs a $60{,}200{,}000$-sample Phase 1 test that checks whether arm
   $0$ has high empirical distance ($\ge 5/8$, with $2{,}600{,}000$ pulls) and at least $25{,}000$
   other arms have low empirical distance ($\le 1/2$, with $1{,}920$ pulls each), falling back to a
   universal doubling-batch Hoeffding Phase 2 (`phase2HoeffdingAlg`) otherwise. Because returning
   $\{1, \dots, 30000\}$ fails only when arm $0$ is a true $k$-NN (in which case either $d_0$ is
   small or at least $10{,}001$ other arms have large distance, refuted by Hoeffding and a
   disjoint-block Chernoff bound), `detFastApproxKNN` is universally $(10000, \delta)$-correct on
   all binary-half datasets (`detFastApproxKNN_valid`), yet uses at most $60{,}200{,}003$ expected
   samples on the dataset with $d_0 = 3/4$, $20{,}000$ arms at $1/4$, and $10{,}000$ arms at $3/8$,
   whereas $N_{\mathrm{low}} > 150{,}000{,}000$.

   Summing the $(h+1)$-subset constraints and taking the optimal scaling yields the sharp LP lower
   bound `lp_minimization_repaired_lower_bound`, giving the repaired lower bound
   $\frac{1}{h+1} N_{\mathrm{low}}(x, \mathcal{X}, h)$ (`theorem_necessity_repaired`) for all
   $0 \le h < k$, and the exact unscaled Theorem 2 at $h = 0$ (`theorem_necessity_exact`).

2. **Explicit non-asymptotic constants in Lemma 3 and Theorem 1 (`main.tex:473-481`, `main.tex:569-582`, `main.tex:675-685`)**:
   Lemma 3 (`lem:probound`) cites Kaufmann–Cappé–Garivier (2016) Lemma 7 with $\delta \in (0, 0.05)$
   and Footnote 2 notes that a slightly larger constant extends the bound to all $\delta \in (0, 1)$.
   Both regimes are proved from scratch via Ville's inequality (`ville_inequality`) and sub-Gaussian
   exponential supermartingales (`lemma_probound_small_delta` with `betaSmall` for
   $\delta \in (0, 0.05)$, yielding explicit constant $c = 12000$ in `fact_bound_T_small` and
   `theorem_knn_small_delta`; and `lemma_probound_general` with `betaGeneral` for $\delta \in (0, 1)$,
   yielding $c = 60000$ in `fact_bound_T_general` and `theorem_knn_general`).

3. **Tie handling (`IsKNearestNeighbors` vs. `HasUniqueKNN`)**:
   Algorithm 1 is proved correct without assuming distinct distances (`theorem_knn_general`,
   `theorem_knn_small_delta` return a set of size $k + h$ containing some valid $k$-NN set $S^*$)
   and specialized to the unique $k$-NN case $d_{(k)} < d_{(k+1)}$ (`theorem_knn_general_unique`,
   `theorem_knn_small_delta_unique`).

## Source Mapping

| Source item (`main.tex`) | Module | Lean 4 declaration(s) | Status |
| :--- | :--- | :--- | :--- |
| Problem setup, normalized squared distance, $\ell_\infty \le 1/2$ (`main.tex:281-292`) | `Defs` | `IsHalfBounded`, `IsBinaryHalf`, `normalizedSqDist`, `datasetDist`, `sortedDist`, `IsKNearestNeighbors`, `HasUniqueKNN` | Proved |
| Algorithm 1 (`alg:HLUCB`, `main.tex:352-384`) | `Defs` | `KNNState`, `knnStep`, `runAdaptiveKNN`, `adaptiveKNNOutput`, `adaptiveKNNOutput_card`, `runAdaptiveKNN_term` | Proved |
| Section 4.1 7-heap computational cost (`sec:iteration-complexity`, `main.tex:386-392`) | `UpperBound` | `heapComputationalCost`, `heapComputationalCost_le` | Proved |
| Theorem 1 (`thm:$k$-NN`, `main.tex:473-481`) | `UpperBound` | `theorem_knn_general`, `theorem_knn_small_delta`, `theorem_knn_general_unique`, `theorem_knn_small_delta_unique` | Proved |
| Section 4.2 incoherent subspace analysis (`main.tex:489-510`) | `UpperBound` | `subspace_inf_norm_le_half`, `subspace_normalizedSqDist_eq`, `subspace_gap_inv_sq_eq` | Proved |
| Theorem 2 (`thm:necessity`, `main.tex:516-529`) | `LowerBound`, `Counterexample` | `theorem_necessity_disproof`, `exists_counterexample_literal_theorem_necessity`, `theorem_necessity_repaired`, `theorem_necessity_exact` | Refuted ($h \ge 1$) / Repaired & Exact ($h = 0$) |
| Lemma 3 (`lem:probound`, `main.tex:569-582`) | `Concentration` | `ville_inequality`, `lemma_probound_general`, `lemma_probound_small_delta` | Proved |
| Lemma 4 (`lem:oneisbad`, `main.tex:605-609`, `main.tex:986-1072`) | `UpperBound` | `lemma_oneisbad` | Proved |
| Fact 5 (`fact:uneedy`, `main.tex:632-635`, `main.tex:1073-1083`) | `UpperBound` | `fact_uneedy` | Proved |
| Fact 6 (`fact:bound-T`, `main.tex:675-685`, `main.tex:1084-1127`) | `UpperBound` | `fact_bound_T_general`, `fact_bound_T_small` | Proved |
| Lemma 7 (`lem:changemeasure`, `main.tex:736-746`) | `BanditKL` | `BanditAlgorithm`, `lemma_changemeasure`, `lemma_changemeasure_general` | Proved |
| Binary KL bounds (`main.tex:790-813`) | `BinaryKLBounds` | `bernoulliMeasure`, `klDiv_bernoulliMeasure`, `binaryKL_ge_log_inv_two_mul`, `binaryKL_le_sq_div_var` | Proved |
| Section 7 LP & Appendix B (`main.tex:827-836`, `main.tex:1145-1151`) | `LowerBound` | `lp_minimization_counterexample`, `lp_minimization_repaired_lower_bound` | Refuted ($h \ge 1$) / Repaired |
| Universal Phase-2 fallback bandit & non-vacuity witnesses | `Phase2Bandit`, `Counterexample` | `phase2HoeffdingAlg`, `phase2HoeffdingAlg_valid`, `theorem_knn_nonvacuity`, `theorem_necessity_nonvacuity` | Proved |

## Upstream Library Reuse

- **`Mathlib`**: `EuclideanSpace`, `Tuple.sort`, `MeasureTheory.Measure.infinitePi`,
  `ProbabilityTheory.HasSubgaussianMGF`, `MeasureTheory.Supermartingale`,
  `InformationTheory.klDiv` (including data processing `klDiv_map_le` and `klDiv_comp_right_le`),
  `ProbabilityTheory.Kernel.compProd`.
- **`TauCeti`**: `TauCeti.InformationTheory.KullbackLeibler.ChainRule`
  (`klDiv_compProd_eq_add_lintegral`), `TauCeti.Probability.Independence.InfinitePi`
  (`infinitePi_map_pair_comp`, `iIndepFun_eval_infinitePi`, `indepFun_domRestrict_infinitePi`).
- **`Cslib`**: `Cslib.Probability.PMF` (`PMF.uniformOfFintype`).
- **`CslibFrontier`**: `CslibFrontier.Foundations.MeasureTheory.Integral.PiUpdate`,
  `CslibFrontier.Probability.BinaryKL` (`binaryKL`).
