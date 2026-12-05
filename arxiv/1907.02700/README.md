# Constructive Proof of Herschfeld's Convergence Theorem (`arXiv:1907.02700`)

## Formalization Notes

All references below are to the compiled LaTeX source `constructive-herschfeld.tex` of Ran Gutin's preprint *Constructive proof of Herschfeld's Convergence Theorem* (`arXiv:1907.02700`, submitted `2019-07-05`, revised `2020-05-22`; see `formalization.yaml`). Each discrepancy noted below is paired with a compiling Lean 4 counterexample or witness on genuine mathematical carriers satisfying the paper's standing assumptions and a sharp amended theorem in `namespace Papers.arxiv_1907_02700`.

---

### 1. Strict vs. Non-Strict Inequality in Corollary 1.1 (Section 3)

- **Source location**: Section 3, Corollary 1.1 (`constructive-herschfeld.tex`, line 195; proof lines 200–205).
- **Note**: The printed statement writes strict inequality
  $$h(b + u) - h(b + l) < h(s + u) - h(s + l)$$
  for an arbitrary concave function $h$, $u > l$, and $b > s$. The proof immediately below deduces $h(s + u) - h(s + l) \ge h(b + u) - h(b + l)$ from Lemma 1, which is non-strict ($\le$ after swapping sides). For affine concave self-maps of $\mathbb{R}^+ = [0, \infty)$ such as $h = \mathrm{id}$ at $s = 1 < 2 = b$ and $l = 1 < 2 = u$, both differences equal $1$, so strict inequality fails.
- **Lean counterexample**: `Papers.arxiv_1907_02700.corollary_one_one_strict_counterexample` (`Papers/arxiv_1907_02700/ConcaveContinued.lean`).
- **Sharp amended statements**:
  - `Papers.arxiv_1907_02700.herschfeld_concave_four_point_le`: non-strict inequality $h(b + u) - h(b + l) \le h(s + u) - h(s + l)$ for concave $h$ on $[0, \infty)$ (which suffices for Lemma 3).
  - `Papers.arxiv_1907_02700.herschfeld_strictConcave_four_point_lt`: strict inequality $h(b + u) - h(b + l) < h(s + u) - h(s + l)$ when $h$ is strictly concave on $[0, \infty)$.

---

### 2. Omitted Continuity Hypothesis in Section 4 Contractive Iteration (Section 4)

- **Source location**: Section 4, Example of using Lemma 3 (`constructive-herschfeld.tex`, line 267).
- **Note**: When paraphrasing Proposition 3.3.4 of Diener (2018) from Bishop-style constructive analysis (where functions on intervals are continuous by definition), the text states: *"For any function $f$ such that for all $x \neq 0$, we have $|f(x)| < |x|$, it follows that iterates of $f$ always converge to $0$."* Without continuity of $f$, this fails for self-maps of $[0, \infty)$: for example, setting $f(x) = \frac{x + 1}{2}$ for $x > 1$ and $f(x) = \max(x, 0) / 2$ for $x \le 1$ (so $f(x) = x / 2$ on $[0, 1]$, in particular $f(1) = 1 / 2$) satisfies $|f(x)| < |x|$ for all $x \neq 0$ and maps $[0, \infty)$ into $[0, \infty)$, yet $f^{[n]}(2) = 1 + 2^{-n} \to 1 \neq 0$.
- **Lean counterexample**: `Papers.arxiv_1907_02700.herschfeld_not_tendsto_iterate_zero_of_discontinuous` (`Papers/arxiv_1907_02700/ConcaveContinued.lean`).
- **Sharp amended statement**: `Papers.arxiv_1907_02700.herschfeld_tendsto_iterate_zero_of_abs_lt`, which includes `Continuous f` and yields `Tendsto (fun n ↦ f^[n] x) atTop (𝓝 0)` for all $x \in \mathbb{R}$, applied directly to `Real.arctan` in `Papers.arxiv_1907_02700.herschfeld_tendsto_iterate_arctan_pi_div_two`.

---

### 3. Dyadic Exponent Shift ($2^n$ vs. $2^{n-1}$) in Lemma 6(5) and Lemma 8 (Section 6)

- **Source location**: Section 6, Lemma 6(5) (`constructive-herschfeld.tex`, line 369; Corollary 7.1 proof lines 407–410) and Lemma 8 (`constructive-herschfeld.tex`, line 417; proof lines 424–430).
- **Note**: In the paper's definition of $\mathcal{K}_i(\alpha_i)$ (Section 5, lines 274–276), the $n$-th entry $\alpha_n$ ($n \ge 1$) appears inside $n$ nested square roots raised to the power $2^n$. When splitting a sequence at index $n \ge 1$ into $\alpha_1, \dots, \alpha_{n-1}$ followed by the shifted tail $\beta_j = \alpha_{j+n-1}$ ($j \ge 1$), the $j$-th tail entry $\beta_j$ sits at depth $j + n - 1$, where its exponent is $2^{j+n-1} = 2^j \cdot 2^{n-1}$, so $\beta_j^{2^{j+n-1}} = (\beta_j^{2^{n-1}})^{2^j}$ rather than $(\beta_j^{2^n})^{2^j}$. Consequently:
  - In Lemma 6(5), the recursive weight at index $n$ is $(\mathcal{K}_j(\beta_j^{2^{n-1}}))^{2^{-(n-1)}}$ rather than $(\mathcal{K}_j(\beta_j^{2^n}))^{2^{-n}}$.
  - In Lemma 8, the upper bound at index $n$ is $\mathcal{K}_i(\alpha_i[i < n] + M_n \phi^{2^{-(n-1)}}[i = n])$ rather than $\mathcal{K}_i(\alpha_i[i < n] + M_n \phi^{2^{-n}}[i = n])$.
  For the constant sequence $\alpha_i = 1$ ($\beta_j = 1$, $M_n = 1$, $\mathcal{K}_i(1) = \phi$), the unshifted formulas evaluate to $\mathcal{K}_i([i < n] + \phi^{2^{-n}}[i = n]) < \phi = \mathcal{K}_i(1)$ for every $n \ge 1$.
- **Lean counterexamples**:
  - `Papers.arxiv_1907_02700.lemma_six_five_unrepaired_counterexample` (`Papers/arxiv_1907_02700/KappaSufficiency.lean`).
  - `Papers.arxiv_1907_02700.lemma_eight_unrepaired_counterexample` (`Papers/arxiv_1907_02700/KappaSufficiency.lean`).
- **Sharp amended statements**:
  - `Papers.arxiv_1907_02700.kap_kapSplice_eq` (amended Lemma 6(5) with exponents $2^{n-1}$ and $2^{-(n-1)}$).
  - `Papers.arxiv_1907_02700.kap_le_kap_kapCutoff_mul_goldenRatio` (amended Lemma 8 with exponent $2^{-(n-1)}$).

---

### 4. Swapped Lower/Upper Bound Citations in Lemma 9 and Corollary 9.1 (Section 7)

- **Source location**: Section 7, proofs of Lemma 9 (`constructive-herschfeld.tex`, lines 473–475) and Corollary 9.1 (`constructive-herschfeld.tex`, lines 493–494 and line 497).
- **Note**:
  1. In the proof of Lemma 9 (lines 473–475), the inequalities $U(r) \le \mathcal{K}_i([i < n] + r\phi^{2^{-n}}[i = n])$ (which comes from Lemma 8) and $U(s) \ge \mathcal{K}_i([i < n] + s[i = n])$ (which comes from Corollary 7.1) have their citations swapped, and carry over the unshifted exponent $2^{-n}$ instead of $2^{-(n-1)}$ (as does the Lipschitz estimate on lines 493–494 of Corollary 9.1's proof).
  2. In the proof of Corollary 9.1 (line 497), the strict inequality $U(r) > r$ is attributed to Lemma 8, whereas Lemma 8 is an upper bound. Lemma 6(3) (`le_kap`) yields only the non-strict lower bound $U(r) \ge r$; the strict bound $U(r) \ge \sqrt{1 + r^2} > r$ (`sqrt_one_add_sq_le_transfiniteU`, `lt_transfiniteU`) follows from strict monotonicity of the depth approximants (`strictMono_kapApprox_transfiniteUSeq` for all $r \ge 0$, or Corollary 7.1 at $n = 2$ for $r \ge 1$).
- **Sharp amended statements**: `Papers.arxiv_1907_02700.transfiniteU_lt_transfiniteU`, `Papers.arxiv_1907_02700.sqrt_one_add_sq_le_transfiniteU`, and `Papers.arxiv_1907_02700.lt_transfiniteU` (`Papers/arxiv_1907_02700/TransfiniteU.lean`).

---

### 5. Degenerate $M_H = 0$ Case in Lemma 11 (Section 8)

- **Source location**: Section 8, proof of Lemma 11 (`constructive-herschfeld.tex`, lines 565–572).
- **Note**: The proof divides by $M_H = \max_{k \in H} \alpha_k$ to form $M_K / M_H$ and $\epsilon / M_H$ (and prints $\alpha_K$ for $M_K = \alpha_k$). For a valid nonnegative sequence such as $\alpha \equiv 0$ and $H = \{1\}$, $M_H = 0$, so dividing by $M_H$ is undefined (and in Lean real division $x / 0 = 0$, the product $M_H \cdot U^{-1}(\epsilon / M_H + U(1))$ collapses to $0$).
- **Lean witness**: `Papers.arxiv_1907_02700.lemma_eleven_zero_maxFinset_witness` (`Papers/arxiv_1907_02700/KappaNecessity.lean`).
- **Sharp amended statements**: `Papers.arxiv_1907_02700.exists_isLUB_range_pnat_of_kapFinsetCauchy` and `Papers.arxiv_1907_02700.exists_isLUB_range_pnat_enclosure_of_kapConverges` split cleanly into $M_H > 0$, giving $M \in [M_{H \setminus \{\omega\}}, M_H \cdot U^{-1}(\epsilon / M_H + U(1))]$, and $M_H = 0$, giving $M \in [0, \epsilon]$.

---

### 6. Printed Symbol Mismatch in Theorem 2 (Section 8)

- **Source location**: Section 8, Theorem 2 (`constructive-herschfeld.tex`, line 576; proof line 582).
- **Note**: Theorem 2 takes a transfinite sequence $(\alpha_k)_{k=1}^\infty$ and assumes that $\mathcal{K}_i(\alpha_i)$ converges, yet its printed conclusion writes $s_n = \sup_{k=n}^\infty a_k^{2^{-k}}$ (using the ordinary-radical variable $a_k^{2^{-k}}$ from Section 2) rather than $s_n = \sup_{k=n}^\infty \alpha_k$. Its proof immediately below (line 582) applies Lemma 11 to $\beta_i = \alpha_i [i \ge n]$, establishing $s_n = \sup_{k \ge n} \alpha_k$.
- **Lean formalizations**: Both forms are proved in `Papers/arxiv_1907_02700/KappaNecessity.lean`:
  - `Papers.arxiv_1907_02700.exists_nat_tail_isLUB_of_kapConverges` for general transfinite radicals $\alpha$ ($s_n = \sup_{k \ge n} \alpha_k$).
  - `Papers.arxiv_1907_02700.exists_dyadic_tail_isLUB_of_ordinaryRadicalConverges` for ordinary infinite radicals $a$ ($s_n = \sup_{k \ge n} a_k^{2^{-k}}$ via `ordinaryToKap a`).

---

### 7. Indexing, Masking, and $\phi^2$ Weight in Theorem 3 (Section 9)

- **Source location**: Section 9, proof of Theorem 3 (`constructive-herschfeld.tex`, lines 627–643).
- **Note**: The printed proof defines $(c_n)$ from $(b_n)_{n \in \mathbb{N}}$ by $c_n = 1$ if $b_n = 1$, $c_n = \phi$ if $b_{n-1} = 1$ and $b_n = 0$, and $c_n = 0$ otherwise, and asserts that $\sqrt{c_1 + \sqrt{c_2 + \dotsb}}$ converges to $\phi$ while $M = \limsup_k c_k^{2^{-k}}$ satisfies $M < 1 \implies \neg(\forall n,\, b_n = 1)$ and $M > 0 \implies \forall n,\, b_n = 1$. As written without masking after the first $0$, three issues arise:
  1. **Re-entry on non-monotone sequences**: On the alternating binary sequence $b_k = k \bmod 2$ ($1, 0, 1, 0, \dots$), $b_2 = 0$, yet $c = (1, \phi, 1, \phi, \dots)$ is periodic so $M = \limsup_k c_k^{2^{-k}} = 1 > 0$ and $\sqrt{c_1 + \sqrt{c_2 + \dotsb}} > \phi$.
  2. **Under-weighted transition term ($\phi$ vs. $\phi^2$)**: On $b = (1, 0, 0, \dots)$, the raw formula gives $c = (1, \phi, 0, 0, \dots)$, whose infinite radical equals $\sqrt{1 + \sqrt{\phi}} < \phi$ rather than $\phi$; replacing $\phi$ by $\phi^2$ gives $\sqrt{1 + \sqrt{\phi^2}} = \sqrt{1 + \phi} = \phi$.
  3. **Boundary index at $n = 1$**: Reading $b_{n-1}$ at $n = 1$ accesses $b_0$ outside the $1$-indexed radical sequence $(c_n)_{n \ge 1}$.
- **Lean counterexamples**:
  - `Papers.arxiv_1907_02700.rawGutinBinarySeq_alternating_counterexample` (`Papers/arxiv_1907_02700/Constructivity.lean`).
  - `Papers.arxiv_1907_02700.rawGutinBinarySeq_singleOne_counterexample` (`Papers/arxiv_1907_02700/Constructivity.lean`).
- **Sharp repaired construction and theorem**: `Papers.arxiv_1907_02700.herschfeldBinarySeq` (`Papers/arxiv_1907_02700/Constructivity.lean`) indexes $b : \mathbb{N}^+ \to \mathrm{Bool}$, sets $c_n = 1$ while all $b_1, \dots, b_n$ are `true`, sets $c_n = \phi^2$ at the first index where $b_n = \mathrm{false}$ (while all preceding terms are `true`), and sets $c_n = 0$ thereafter. Then `ordinaryRadical_herschfeldBinarySeq` proves $\sqrt{c_1 + \sqrt{c_2 + \dotsb}} = \phi$ for every $b$, and `strongHCTb_imp_wlpo` deduces `WLPO` from `StrongHCTb`. Because Lean 4 / Mathlib is classical, Theorem 3's constructive reduction content is captured explicitly by the computable `Type`-level witness eliminator `Papers.arxiv_1907_02700.herschfeldWLPOEliminator` (converting any finite real limit superior $M$ together with a cotransitivity witness `PSum (M < 1) (0 < M)` into a decision for $b$) and by the proof of `Papers.arxiv_1907_02700.strongHCTb_imp_wlpo`, which genuinely consumes its hypothesis `h : StrongHCTb` on `herschfeldBinarySeq b` rather than bypassing `h` via classical excluded middle.

## Source & Attribution

- **Title**: *Constructive proof of Herschfeld's Convergence Theorem*
- **Author(s)**: Ran Gutin
- **Copyright**: Copyright © 2019 Ran Gutin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1907.02700 (`arXiv:1907.02700`; arXiv `math.CA` / `math.LO`, submitted `2019-07-05`, revised `2020-05-22`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Overview & Scope

This directory contains a complete, `sorry`-free Lean 4 formalization of Ran Gutin's paper *Constructive proof of Herschfeld's Convergence Theorem* (`arXiv:1907.02700`, submitted `2019-07-05`, revised `2020-05-22`, compiled source `constructive-herschfeld.tex`). Every definition, lemma, proposition, corollary, and theorem in Sections 3–9 of the paper is formalized inside `namespace Papers.arxiv_1907_02700` and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms (Section 7's two illustrative figures `u_values.png` and `u_derivative_values.png` are non-theorem plots absent from the source archive).

Shared reusable lemmas on concave functions, prefix continued compositions (`Real.continuedComp`), continued arctangents, and Herschfeld's convergence criterion live in `PaperLib.Analysis.Convex.ContinuedComposition`, reusing the canonical affine nested radical `Real.nestedSqrt` from `PaperLib.Analysis.SpecificLimits.NestedRadical`.

## Module Structure

| Module | Paper Sections | Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_1907_02700/ConcaveContinued.lean` | Sections 3–4, Lemma 4 | Automatic monotonicity of concave self-maps of `[0, ∞)` (`monotoneOn_of_mapsTo_Ici`), Lemma 1 (`herschfeld_concave_increment_le`), Corollary 1.1 (`herschfeld_concave_four_point_le`, `herschfeld_strictConcave_four_point_lt`), Lemma 2 (`herschfeld_concave_comp_nondecreasing`), Lemma 3 (`herschfeld_continuedComp_sub_ge`, `finContinuedComp`, `herschfeld_finContinuedComp_sub_le`), continued `arctan` convergence & explicit error bound (`herschfeld_continued_arctan_converges`), contractive iteration (`herschfeld_tendsto_iterate_zero_of_abs_lt`), and Lemma 4 (`herschfeld_strictConcaveOn_root_Ici`, `herschfeld_strictConcaveOn_rpow_inv_Ici`). |
| `Papers/arxiv_1907_02700/KappaSufficiency.lean` | Sections 5–6 | Ordinal-indexed transfinite radical `kap` on `OmegaIdx := WithTop ℕ+`, cutoff/splice operators (`kapCutoff`, `kapCutoffOmega`, `kapSplice`, `kapMaskAfter`), Lemma 5 (`kap_kapCutoff_sub_le`), Lemma 6(1)–(6) (`kap_mono`, `kap_const_mul`, `le_kap`, `kap_const_one`, `kap_kapSplice_eq`, `kap_kapCutoff_eq_kapCutoffOmega`), Lemma 7 (`le_kap_of_isLUB`, `le_kap_of_isLUB_range_pnat`), Corollary 7.1 (`kap_kapCutoff_le_kap`), Lemma 8 (`kap_le_kap_kapCutoff_mul_goldenRatio`), and Theorem 1 (`kapConverges_of_tail_isLUB`, `kapConverges_of_nat_tail_isLUB`). |
| `Papers/arxiv_1907_02700/TransfiniteU.lean` | Section 7 | Special transfinite radical `transfiniteU r = kap (transfiniteUSeq r)`, flatness `transfiniteU r = Real.goldenRatio` on `[0, 1]`, Lemma 9 (`transfiniteU_lt_transfiniteU`), `1`-Lipschitz continuity (`lipschitzOnWith_one_transfiniteU_Ici`), Corollary 9.1 (`image_transfiniteU_Ici`, `bijOn_transfiniteU_Ici`, `transfiniteUOrderIso`, `transfiniteUHomeomorph`), and inverse `transfiniteUInv`. |
| `Papers/arxiv_1907_02700/KappaNecessity.lean` | Section 8 | Adjacent-transposition monotonicity (`kapSwapAdjacent`, Lemma 10 `kapConverges_kapSwapAdjacent`, `kap_kapSwapAdjacent_le`), finite-subset radical `kapFinset`, Cauchy equivalence (`KapFinsetCauchy`, `kapConverges_iff_kapFinsetCauchy`), Lemma 11 (`kapFinset_insert_gt_sub_ge`, `exists_isLUB_range_pnat_of_kapFinsetCauchy`, `exists_isLUB_range_pnat_enclosure_of_kapConverges`), Theorem 2 (`exists_nat_tail_isLUB_of_kapConverges`, `exists_dyadic_tail_isLUB_of_ordinaryRadicalConverges`), and full equivalence `constructive_hct_iff`. |
| `Papers/arxiv_1907_02700/Constructivity.lean` | Section 9 | Ordinary infinite radical (`ordinaryRadicalApprox`, `OrdinaryRadicalConverges`, `ordinaryRadical`), classical Herschfeld equivalences (`StrongHCT`, `StrongHCTa`, `StrongHCTb`), Weak Limited Principle of Omniscience (`WLPO`), reduction `strongHCTb_imp_wlpo` (Theorem 3), and constructive witness eliminator `herschfeldWLPOEliminator`. |
| `## Formalization Notes` | Sections 3, 4, 6, 7, 8, 9 | Detailed documentation of seven source discrepancies together with Lean counterexamples and amended statements. |

## Main Results

- **Constructive Herschfeld's Convergence Theorem (`constructive_hct_iff`)**: For any nonnegative sequence $a : \mathbb{N}^+ \to \mathbb{R}$, the ordinary infinite radical $\sqrt{a_1 + \sqrt{a_2 + \dotsb}}$ converges if and only if there exists a sequence $s : \mathbb{N}^+ \to \mathbb{R}$ such that $s_n = \sup_{k \ge n} a_k^{2^{-k}}$ for every $n \in \mathbb{N}^+$.
- **Transfinite Sufficiency & Necessity (`kapConverges_of_nat_tail_isLUB`, `exists_nat_tail_isLUB_of_kapConverges`)**: Theorems 1 and 2 establish the same equivalence for transfinite radicals $\mathcal{K}_i(\alpha_i)$ indexed by $\omega + 1$ (`OmegaIdx := WithTop ℕ+`), with explicit quantitative error bounds via `Real.goldenRatio` and `transfiniteUInv`.
- **Non-Constructivity of Classical $\limsup$ Formulation (`strongHCTb_imp_wlpo`)**: Theorem 3 proves that `StrongHCTb` (inferring existence of a real $\limsup_{k \to \infty} a_k^{2^{-k}}$ from convergence of $\sqrt{a_1 + \sqrt{a_2 + \dotsb}}$) implies `WLPO`.
