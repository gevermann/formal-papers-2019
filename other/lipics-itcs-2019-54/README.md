# On the Communication Complexity of High-Dimensional Permutations

Lean 4 formalization of `lipics-itcs-2019-54` (*On the Communication Complexity of High-Dimensional Permutations* by Nati Linial, Toniann Pitassi, and Adi Shraibman, LIPIcs ITCS 2019).

## Source & Attribution

- **Title**: *On the Communication Complexity of High-Dimensional Permutations*
- **Author(s)**: Nati Linial, Toniann Pitassi, and Adi Shraibman
- **Copyright**: Copyright © Nati Linial, Toniann Pitassi, and Adi Shraibman (retained under CC BY 3.0).
- **Source**: `lipics-itcs-2019-54`; DOI: https://doi.org/10.4230/LIPIcs.ITCS.2019.54; LIPIcs ITCS 2019
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map & Formalized Results

All public declarations live in `namespace Papers.lipics_itcs_2019_54` and are re-exported by [`Papers/lipics_itcs_2019_54.lean`](Papers/lipics_itcs_2019_54/).

### 1. [`Basic.lean`](Papers/lipics_itcs_2019_54/Basic.lean) — Section 2: Preliminaries & NOF Equivalence

| Paper item | Lean declaration(s) |
| --- | --- |
| Defs 1–4 (`D_k`, `D_k^1`, cylinder intersections, `α(f)`, `χ(f)`) | `Cslib.Communication.NOF.Protocol.ecomplexityFun`, `OneWayProtocol`, `oneWayEcomplexityFun`, `IsOneMonoCylInter`, `alpha`, `chi` |
| **Theorem 5** (`log₂ χ(f) ≤ D_k(f) ≤ D_k^1(f) ≤ ⌈log₂ χ(f)⌉ + k - 1`) | `theorem5_lower`, `theorem5_oneWay_upper`, `theorem5_upper`, `theorem5_real` |
| **Corollary 6** (`D_k(f) ≤ D_k^1(f) ≤ D_k(f) + k`) | `corollary6` |
| Def 7 & **Lemma 8** (cylinder intersections ↔ star-free sets) | `IsStarFree`, `isCylinderIntersection_iff_isStarFree` |
| Def 9 & **Examples 10–11** (high-dimensional permutations, `f_{k,T}^G`) | `IsPermutation`, `groupSumFunc`, `isPermutation_groupSumFunc`, `groupProdFunc`, `isPermutation_groupProdFunc` |
| Defs 12–13 (linjections, `α_k(n, N)`, `χ_k(n, N)`) | `NOFDomain`, `IsLinjection`, `IsLineInjective`, `funcOfMap`, `alphaMax`, `chiMin`, `chiMin_mul_alphaMax_ge` |

### 2. [`GraphHypergraph.lean`](Papers/lipics_itcs_2019_54/GraphHypergraph.lean) — Section 3.1 (Part A): Graphs & Hypergraphs

| Paper item | Lean declaration(s) |
| --- | --- |
| Tripartite graph `K_{n,n,N}` & `ᾱ_3(n, N)` | `TriVertex`, `completeTripartite`, `IsEdgeDisjointTriFamily`, `IsGStarFree`, `barAlpha3`, `barAlpha3_eq_sSup_triFamily` |
| `k`-partite hypergraph & `ᾱ_k(n, N)` | `PartiteHyperedge`, `MeetsLineAtMostOnce`, `IsValidCliqueFamily`, `barAlphaK`, `barAlphaK_eq_sSup_starFree` |
| **Theorem 14** (`α_3(n, N) ≤ ᾱ_3(n, N)` and equality for `N ≥ n^2`) | `theorem14_le`, `theorem14_eq` |
| **Theorem 15** (`α_{m+1}(n, N) ≤ ᾱ_{m+1}(n, N)` and equality for `N ≥ n^m`) | `theorem15_le`, `theorem15_eq`, `exists_lineInjective_extension` |

### 3. [`RuzsaSzemeredi.lean`](Papers/lipics_itcs_2019_54/RuzsaSzemeredi.lean) — Section 3.1 (Part B) & Section 3.1.1

| Paper item | Lean declaration(s) |
| --- | --- |
| Induced matchings & `(r, t)`-Ruzsa–Szemerédi graphs | `IsInducedMatching`, `IsRuzsaSzemeredi`, `completeBipartite`, `IsBipartiteInducedMatchingDecomp` |
| **Observation 16** (`ᾱ_3(n, N)` as union of `N` induced matchings in `K_{n,n}`) | `observation16` |
| **Lemma 17, Part 1** (Ruzsa–Szemerédi → `ᾱ_3`) | `lemma17_part1_ceil`, `lemma17_part1_even`, `lemma17_part1_odd_floor_counterexample` |
| **Lemma 17, Part 2** (`ᾱ_3` → Ruzsa–Szemerédi on `2n` vertices) | `lemma17_part2`, `lemma17_part2_n_vertices_counterexample` |
| **Section 3.1.1** (shared directional multi-channels ↔ 3-party NOF covers) | `IsMultiChannelSchedule`, `multichannel_of_linjection`, `chiMin_le_of_multichannel` |

### 4. [`Z2Characterization.lean`](Papers/lipics_itcs_2019_54/Z2Characterization.lean) — Section 3.2: `ℤ_2^n` and Pattern-Free Sets in `ℤ_4^n`

| Paper item | Lean declaration(s) |
| --- | --- |
| Target-invariance of `α(f_{k,T}^G)` | `alpha_groupSumFunc_indep_target` |
| Forbidden pattern `X` in `ℤ_4^n` & `X`-free sets | `IsPatternFree`, `maxPatternFree`, `linialX3`, `psi1`, `linialXk` |
| **Theorem 19** (`α(f_{3,T}^{ℤ_2^n})` = max size of `X`-free set in `ℤ_4^n`) | `theorem19`, `theorem19_general_k` |
| Hales–Jewett & cap-set comparisons | `theorem19_le_halesJewett`, `capSetZ4_le_theorem19` |

### 5. [`ExactProtocols.lean`](Papers/lipics_itcs_2019_54/ExactProtocols.lean) — Sections 4.1–4.2: Explicit NOF Protocols

| Paper item | Lean declaration(s) |
| --- | --- |
| **Lemma 20** (Exact-`T` over `ℤ^d` via squared Euclidean norm) | `exactTZ`, `exactTZProtocol`, `lemma20_sqNorm_iff`, `lemma20_correct`, `exactTZProtocol_depth_le` |
| Section 4.1 Remark (general quadratic forms `v D vᵀ`) | `section4_1_posDef_remark` |
| **Lemma 21** (explicit base-`m` carry-vector protocol for `Exactly-N`) | `exactlyNProtocol`, `lemma21_correct`, `exactlyNProtocol_depth_le`, `lemma21_m2_N4_carry_overflow_witness` |
| Section 4.2 `O(√(log N))` upper bound for `Cslib.Communication.NOF.exactlyN N` | `ecomplexityFun_exactlyN_le_sqrt_log` |
| Section 4.2 Remark (algorithmic protocol for `f_{3,T}^{ℤ_m^n}`) | `modCarry`, `section4_2_zmod_remark` |

### 6. [`GroupBounds.lean`](Papers/lipics_itcs_2019_54/GroupBounds.lean) — Section 4.3: Group Permutations & Exponential Bounds

| Paper item | Lean declaration(s) |
| --- | --- |
| **Lemma 22** (supermultiplicativity / tensor product of star-free sets) | `tensorSet`, `lemma22_tensor_starFree`, `alpha_groupSumFunc_prod_ge`, `alpha_z2_add_ge`, `lemma22_z2_double` |
| **Lemma 23** (`ᾱ_3(4, 4) = 9`, `α(f_{3,T}^{ℤ_2^2}) = α_3(4, 4) = 8`) | `lemma23_barAlpha3_4_4`, `lemma23_alpha_z2_two_and_alphaMax` |
| **Corollary 24** (`α(f_{3,T}^{ℤ_2^n}) ≥ Ω(2.828^n)` for all `n ≥ 2`) | `witnessZ4_2`, `witnessZ4_3`, `corollary24_nat`, `corollary24` |
| **Theorem 25** (`α(f_{k,T}^G) * χ(f_{k,T}^G) ≤ |G|^{k-1} * (1 + k * log|G|)` for all finite groups) | `theorem25_groupProd`, `theorem25_groupSum` |
| **Corollary 26** (`D_3(f_{3,T}^{ℤ_2^n}) ≤ (1/2) n + O(log n)`) | `corollary26` |

### 7. [`LowerBounds.lean`](Papers/lipics_itcs_2019_54/LowerBounds.lean) — Section 5: Lower Bounds

| Paper item | Lean declaration(s) |
| --- | --- |
| **Theorem 28** & **Corollary 29** (counting bound `≤ χ^{k n^{k-1}}` & `≤ 2^{d k n^{k-1}}`) | `theorem28_counting_bound`, `corollary29_counting_bound`, `theorem28_exists_high_chi` |
| **Theorem 30** (unconditional `α_3(n, n) = o(n^2)` via Mathlib's `SimpleGraph.triangle_removal`) | `triFamilyGraph_triangles_and_removal`, `theorem30_mathlib_triangle_removal`, `theorem30_subquadratic_unconditional` |
| **Theorem 30 / Lemma 31** (quantitative `O(n^2 / 2^{Ω(log* n)})` from tower-height removal) | `theorem30_from_tower_removal` |
| **Section 5.3** elementary rectangle-shrinking induction (`n^{2^L} ≤ (4 L N)^{2^L - 1}`) | `section5_3_power_bound_of_map`, `section5_3_power_bound` |
| **Corollary 34** (`n^{1 + 1/(2^L - 1)} / (4 L) ≤ N`) | `corollary34` |
| **Lemma 33** (`χ_3(n, n) = Ω(log log n)`) | `lemma33_log_bound`, `lemma33_chi3_nn_lower` |
| **Section 5.3 headline** (`D_3(f) = Ω(log log log n)` for all 2D permutations) | `nof_lower_bound_all_2d_permutations` |
| **Theorem 18 (lower bound)** (`χ_3(n, ⌊n^{1+ε}⌋) ≥ Ω(log(1/ε))`) | `theorem18_lower_bound` |

## Formalization Notes

During formalization, a few boundary conditions and presentation conventions were made explicit and verified directly in Lean:

1. **Lemma 17, Part 1 (odd `n`)**: The bipartite cut argument takes a random balanced bipartition of an `n`-vertex graph into parts of sizes `⌊n/2⌋` and `⌈n/2⌉`, embedding into `K_{⌈n/2⌉, ⌈n/2⌉}` and yielding `r * t ≤ 2 * ᾱ_3(⌈n/2⌉, t)` (`lemma17_part1_ceil`, specializing to `lemma17_part1_even` when `n = 2m`). For odd `n`, `⌊n/2⌋` is slightly too small: `lemma17_part1_odd_floor_counterexample` witnesses `K_3` as a `(1, 3)`-Ruzsa–Szemerédi graph on `3` vertices with `2 * ᾱ_3(⌊3/2⌋, 3) = 2 < 3 = 1 * 3`.
2. **Lemma 17, Part 2 (`2n` vertices)**: Extracting `t` induced matchings of size `⌊r/2⌋` from a subgraph of `K_{n,n}` produces an `(⌊r/2⌋, t)`-Ruzsa–Szemerédi graph on the `2n` vertices of `K_{n,n}` (`lemma17_part2`). On literally `n` vertices this can fail for small `n`: `lemma17_part2_n_vertices_counterexample` exhibits `ᾱ_3(2, 4) ≥ 4` while no simple graph on `2` vertices has `4` disjoint nonempty induced matchings.
3. **Lemma 21 (top-carry overflow on `[0, N]`)**: When representing inputs `x, y, z ∈ {0, …, N}` in base `m` with `n` digits (`m^n > N`), it is possible for `x + y + z = N + m^n` to match all `n` digits modulo `m` with agreeing carry vectors `C_x = C_y = C_z` whose final carry is `1` rather than `0`. The witness `lemma21_m2_N4_carry_overflow_witness` demonstrates this for `m = 2`, `N = 4`, `n = 3`, `x = y = z = 4`. In `exactlyNProtocol`, player 1 checks `lastCarry C = 0` inside their single verification bit at zero extra communication cost, making `lemma21_correct` hold unconditionally for all `m ≥ 2` and `N < m^n`.
4. **Corollary 24 (all `n ≥ 2`)**: Tensoring the 8-element `X`-free set in `ℤ_4^2` (`witnessZ4_2`) covers even `n` directly. To cover all odd `n ≥ 3` uniformly with the same constant factor, `GroupBounds.lean` additionally certifies an explicit 24-element `X`-free set in `ℤ_4^3` (`witnessZ4_3`, verified by kernel reduction via `checkX3Free`), yielding `8 ^ (n / 2) ≤ alpha (groupSumFunc (G := Fin n → ZMod 2) 3 T)` for every `n ≥ 2` (`corollary24_nat`, `corollary24`).
5. **Section 3.1.1 (multi-channel parameter)**: A `c`-receiver, `N`-round shared directional multi-channel schedule corresponds directly to a cover of `K_{n,n}` by `c` 1-monochromatic cylinder intersections (`multichannel_of_linjection` and `chiMin_le_of_multichannel`), which translates by Theorem 5 into `⌈log₂ c⌉ + O(1)`-bit 3-party NOF protocols.
6. **External cited results**: Several quantitative statements in the paper invoke external results proved elsewhere in the literature — specifically Alon–Moitra–Sudakov [4] for the upper bound in Theorem 18, Keevash [25] / van Lint–Wilson [39] for asymptotic counts of high-dimensional permutations in Theorem 28, Fox's tower-height `405 log(1/ε)` triangle removal bound [18] (Lemma 31), and general `k ≥ 4` hypergraph removal (omitted from the conference text of Theorem 32). Rather than postulating any external theorem as an axiom, this formalization proves the unconditional core theorems directly (including `theorem28_counting_bound`, `theorem30_mathlib_triangle_removal` and `theorem30_subquadratic_unconditional` via Mathlib's `SimpleGraph.triangle_removal`, and the `k = 3` / Section 5.3 lower bounds) and states the quantitative tower-height deduction `theorem30_from_tower_removal` parametrically in the removal hypothesis.
