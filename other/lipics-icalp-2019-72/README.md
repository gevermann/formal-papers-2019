# Lower Bounds on Balancing Sets and Depth-2 Threshold Circuits

Lean 4 formalization of *Lower Bounds on Balancing Sets and Depth-2 Threshold Circuits* by Pavel Hrubeš, Sivaramakrishnan Natarajan Ramamoorthy, Anup Rao, and Amir Yehudayoff (LIPIcs ICALP 2019, Article 72), proved **unconditionally under standard Lean axioms**.

## Source & Attribution

- **Title**: *Lower Bounds on Balancing Sets and Depth-2 Threshold Circuits*
- **Author(s)**: Pavel Hrubeš, Sivaramakrishnan Natarajan Ramamoorthy, Anup Rao, and Amir Yehudayoff
- **Copyright**: Copyright © Pavel Hrubeš, Sivaramakrishnan Natarajan Ramamoorthy, Anup Rao, and Amir Yehudayoff (retained under CC BY 3.0).
- **Source**: `lipics-icalp-2019-72`; DOI: https://doi.org/10.4230/LIPIcs.ICALP.2019.72; LIPIcs ICALP 2019
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Architecture & Upstream Reuse

The formalization is organized into eight modules under `namespace Papers.lipics_icalp_2019_72`, exported via `Papers/lipics_icalp_2019_72.lean`:

| Module | Contents |
|---|---|
| `PolynomialDegree.lean` | Multilinearization on `{0, 1}`-vectors and **Lemma 1** (degree lower bound over `ZMod p`). |
| `PrimeGaps.lean` | Largest prime $\mu(n)$ (`largestPrimeLe`), Bertrand's bound, and the unconditional $\mu(n) \ge n - o(n)$ bound from Mathlib's Weak Prime Number Theorem. |
| `BalancingSets.lean` | **Definition 2**, **Lemma 16**, **Theorem 3**, **Lemma 17**, the finite probabilistic alteration lemma, **Claim 18**, and **Theorem 4** (exact $\mu(n/2)$ and asymptotic $n/2 - o(n)$ forms). |
| `GalvinAndJansen.lean` | **Definition 14**, Galvin's upper bound, **Theorem 5** (exact and asymptotic), **Definition 15**, **Theorem 6(1)** (odd-set counterexample and sharp repairs), **Claim 19**, and **Theorem 6(2)**. |
| `OctahedralTucker.lean` | Purely combinatorial **Ky Fan's Lemma** and **Octahedral Tucker's Lemma** (`octahedral_tucker`). |
| `KneserChromatic.lean` | Kneser graph $K_{n, \alpha}$ and **Theorem 22** (Lovász's chromatic number theorem via Matoušek's reduction). |
| `UnbalancingSets.lean` | **Definition 7**, the boundary nonexistence witness at $t = n / 2$, and **Theorem 8**. |
| `ThresholdCircuits.lean` | Depth-2 unweighted threshold and majority circuits on `Cslib.BitString`, `Cslib.BooleanFunction`, and `Cslib.majority` (from `CslibFrontier.Foundations.Data.BitString.Threshold`): Section 1.2 construction, **Theorem 9**, **Corollaries 10–11**, **Theorem 20**, **Corollary 21**, and **Theorem 12**. |

## Result-to-Declaration Map

| Paper Result | Lean Declaration (`Papers.lipics_icalp_2019_72.*`) | Module |
|---|---|---|
| **Lemma 1** | `lemma1_degree_lower_bound` | `PolynomialDegree` |
| **Definition 2** ($\mathrm{B}(n)$) | `IsBalancingFamily`, `balancingNum` | `BalancingSets` |
| **Lemma 16** (upper bounds) | `lemma16_upper_bound_div_four`, `lemma16_upper_bound_even` | `BalancingSets` |
| **Theorem 3** ($\mathrm{B}(2p) = p$) | `theorem3_balancingNum_two_mul_prime` | `BalancingSets` |
| **Lemma 17** (general degree lower bound) | `lemma17_general_degree_lower_bound` | `BalancingSets` |
| **Claim 18** (probabilistic alteration) | `exists_subset_avoiding_large_intersections`, `claim18_exists_avoiding_set_exact` | `BalancingSets` |
| **Theorem 4** (general $\mathrm{B}(n)$) | `theorem4_balancingNum_exact`, `theorem4_balancingNum_asymptotic` | `BalancingSets` |
| **Definition 14** ($\mathrm{G}(n)$) | `IsExactlyBalancingFamily`, `galvinNum` | `GalvinAndJansen` |
| Galvin's upper bound ($\mathrm{G}(n) \le n/2$) | `galvinNum_le_half` | `GalvinAndJansen` |
| **Theorem 5** ($\mathrm{G}(n)$ lower bound) | `theorem5_galvinNum_exact`, `theorem5_galvinNum_asymptotic` | `GalvinAndJansen` |
| **Definition 15** ($\mathrm{J}(n, \tau)$) | `IsTauBalancingFamily`, `jansenNum`, `exists_tauBalancingFamily` | `GalvinAndJansen` |
| **Theorem 6(1)** (counterexample & sharp repairs) | `theorem6_part1_counterexample_odd_sets`, `theorem6_part1_even_sets`, `theorem6_part1_general` | `GalvinAndJansen` |
| **Claim 19** (probabilistic alteration) | `claim19_exists_avoiding_set` | `GalvinAndJansen` |
| **Theorem 6(2)** ($\mathrm{J}(n, \tau) \ge n / (7\tau)$) | `theorem6_part2_jansenNum_lower_bound` | `GalvinAndJansen` |
| **Theorem 22** (Kneser chromatic number) | `kneserGraph`, `kneserGraph_not_colorable`, `kneserGraph_colorable`, `theorem22_kneser_chromaticNumber` | `KneserChromatic` |
| **Definition 7** ($U(n, t)$) | `IsUnbalancingFamily`, `unbalancingNum`, `not_exists_unbalancingFamily_half` | `UnbalancingSets` |
| **Theorem 8** ($U(n, t) = 2t + 2$) | `theorem8_unbalancingNum_eq` | `UnbalancingSets` |
| Section 1.2 construction (balancing $\to$ $\mathrm{MAJ} \circ \mathrm{MAJ}$) | `exists_depth2MajorityCircuit_of_balancingFamily` | `ThresholdCircuits` |
| **Theorem 9** (prime majority depth-2 threshold) | `depth2_threshold_majority_prime_core`, `theorem9_depth2_threshold_majority_prime` | `ThresholdCircuits` |
| **Corollary 10** (prime fan-in $\ge p$) | `corollary10_depth2_threshold_fanIn_prime` | `ThresholdCircuits` |
| **Corollary 11** (prime depth-2 majority) | `corollary11_depth2_majority_prime` | `ThresholdCircuits` |
| **Theorem 20** (general $n$ depth-2 threshold) | `theorem20_depth2_threshold_majority` | `ThresholdCircuits` |
| **Corollary 21** (general $n$ fan-in) | `corollary21_depth2_threshold_fanIn_exact`, `corollary21_depth2_threshold_fanIn_asymptotic` | `ThresholdCircuits` |
| **Theorem 12** (weighted threshold top fan-in) | `weightedThresholdFunc`, `theorem12_weighted_threshold_topFanIn` | `ThresholdCircuits` |

## Formalization Notes

1. **Theorem 6(1) and odd-sized sets in Definition 15** (`paper.md:80, 208, 310-313`):
   Definition 15 defines a $\tau$-balancing family via the size bounds $2\tau \le |S_i| \le n - 2\tau$ without requiring $|S_i|$ to be even, whereas the proof of Theorem 6(1) counts $|T_i| \le 2\tau - 1$ integers strictly inside $(|S_i|/2 - \tau, |S_i|/2 + \tau)$. That count $2\tau - 1$ holds when $|S_i|$ is even, while for odd $|S_i|$ the open interval contains $2\tau$ integers. At $n = 6 = 2 \cdot 3$ (prime $p = 3$) and $\tau = 1$, the two-set family $S = (\{0,1,2\}, \{0,1,3\})$ satisfies every condition of Definition 15 and yields $\mathrm{J}(6, 1) \le 2 < 3 = 6 / (4 \cdot 1 - 2)$, formalized as `Papers.lipics_icalp_2019_72.theorem6_part1_counterexample_odd_sets` (with standing non-vacuity witnessed by `Papers.lipics_icalp_2019_72.exists_tauBalancingFamily`). We formalize both sharp bounds:
   - For families of even-sized sets (matching the paper's proof), `Papers.lipics_icalp_2019_72.theorem6_part1_even_sets` proves $2p / (4\tau - 2) \le k$.
   - For unrestricted Definition 15 (allowing odd-sized sets), `Papers.lipics_icalp_2019_72.theorem6_part1_general` proves $2p / (4\tau) \le \mathrm{J}(2p, \tau)$, which is tight at $p = 3, \tau = 1$.

2. **Definition 7 and Theorem 8 boundary at $t = n / 2$** (`paper.md:85, 89`):
   Definition 7 writes $0 \le t \le n / 2$, but at the endpoint $t = n / 2$ the required test subsets $X$ have cardinality $n / 2 - t = 0$ (i.e., $X = \emptyset$), and no subset $S_i$ can satisfy $|S_i \cap \emptyset| > |S_i| / 2$. We record this boundary witness as `Papers.lipics_icalp_2019_72.not_exists_unbalancingFamily_half`, and formalize Theorem 8 (`Papers.lipics_icalp_2019_72.theorem8_unbalancingNum_eq`) for every positive even $n$ and every $0 \le t < n / 2$.

3. **Prime gaps (Theorem 13) and unconditional asymptotic bounds** (`paper.md:196`):
   The paper cites Baker–Harman–Pintz (2001), $\mu(n) \ge n - O(n^{0.53})$, to express the lower-order error terms in Theorems 4, 5, 6(2), and Corollary 21. To keep the entire formalization unconditional under standard Lean axioms without introducing analytic-number-theory axioms, we formalize:
   - the exact $\mu(n/2)$-parametrized bounds (`theorem4_balancingNum_exact`, `theorem5_galvinNum_exact`, `theorem20_depth2_threshold_majority`, `corollary21_depth2_threshold_fanIn_exact`), into which any prime-gap bound $\mu(n) \ge n - g(n)$ substitutes directly;
   - the unconditional $n / 2 - o(n)$ asymptotic forms (`theorem4_balancingNum_asymptotic`, `theorem5_galvinNum_asymptotic`, `corollary21_depth2_threshold_fanIn_asymptotic`) via Mathlib's Weak Prime Number Theorem (`Nat.eventually_exists_prime_mem_Ioc_sub`);
   - for Theorem 6(2), the strictly stronger unconditional bound $\mathrm{J}(n, \tau) \ge n / (7\tau)$ for all sufficiently large even $n$ and $1 \le \tau \le n / 4$ (`theorem6_part2_jansenNum_lower_bound`), using only Weak PNT and our complete proof of Claim 19 (`claim19_exists_avoiding_set`), with zero additive error term and valid for both even- and odd-sized sets.

4. **Complete proofs of Claims 18–19 and Theorem 22**:
   The proofs of Claims 18 and 19 (deferred from the ICALP proceedings to the full version) are formalized in full via a finite weighted-average probabilistic alteration lemma (`exists_subset_avoiding_large_intersections`). Lovász's Kneser chromatic number theorem (Theorem 22) is proved completely from first principles via a purely combinatorial modulo-$2$ double-counting proof of Ky Fan's lemma and Octahedral Tucker's lemma (`octahedral_tucker`).
