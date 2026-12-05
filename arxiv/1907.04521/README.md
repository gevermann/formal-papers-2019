# Formalization of `arXiv:1907.04521`: *The complexity of the first-order theory of pure equality*

This directory contains a Lean 4 formalization of Ivan V. Latkin, *"The complexity of the
first-order theory of pure equality"* (`arXiv:1907.04521`), verified under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) with zero megatheorem or conjecture axioms.

**Scope summary.** The formalization proves all well-posed definitions, generalized Fischer–Rabin
complexity theorems (Section 2), Boolean tuple circuits and syntactic length bounds (Sections 3–4
and 6), forward step-simulation soundness results (Propositions 2 and 4(i), and the soundness
directions of Propositions 4(ii) and 5), polynomial-time constructibility of $\Omega(X, P)$
(Corollary 5), equivalence-relativization reductions and linear Boolean-operation elimination
(Section 7), and `PSPACE`-hardness of the first-order theory of pure equality and of
equivalence-nontrivial theories. For Proposition 3 (`main.tex:1063`), Proposition 4(ii)
(`main.tex:1139`), and Proposition 5 (`main.tex:1312`), the converse simulation-completeness
direction does not hold under the free-variable clause architecture $\psi_t(\widehat{\mu} \to
\widehat{\varepsilon})$; public disproof theorems under all standing hypotheses of Sections 3–4 are
proved in `StepRefutation.lean`, and strictly dependent downstream claims (`Theorem 1`,
`Corollary 2`, `Corollary 3`, the exponential-step Turing-machine half of `Theorem 2`, and
`Corollary 6`) are omitted without conditional wrappers.

## Source & Attribution

- **Title**: *The complexity of the first-order theory of pure equality*
- **Author(s)**: Ivan V. Latkin
- **Copyright**: Copyright © 2019 Ivan V. Latkin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1907.04521 (`arXiv:1907.04521`); DOI: https://doi.org/10.32523/2077-9879-2022-13-1-44-68; I. V. Latkin, The recognition complexity of decidable theories, Eurasian Math. J., 2022, Volume 13, Number 1, 44--68
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

- `Defs.lean` — Iterated exponentials (`iteratedExp`, `expStep`), inaccessible states and
  irreducible clones (`IsInaccessibleState`, `irreducibleClone`, `AreMonoclonal`), limit upper
  bounds for all polynomials (`IsLUBP`), generalized Fischer–Rabin simulation hypotheses
  (`FischerRabinHyp`), Boolean algebra terms and formulas (`BATerm`, `BAFormula`) with decimal
  subscript symbol lengths (`decDigitsLen`, `BAFormula.symLen`) and free-variable sets, and
  single-tape deterministic Turing machines (`SingleTapeTM`, `runSingleCfg`).
- `SimulatingFormulas.lean` — Simulating Boolean algebra formulas of Sections 4–6 (`psiClause`,
  `piTimer`, `phiInstr`, `phiZero`, `phiIter`, `psiCfg`, `omegaZero`, `omegaIter`, `chiInit`,
  `chiAccept`, `omegaSentence`), sentencehood (`closed_omegaSentence`), alphabet-uniform
  builder (`UniformSingleTMInput`, `buildOmegaUniform`, `buildOmegaUniform_eq_omegaSentence`), and
  equivalence-nontrivial theories (`IsEquivRelNontrivialTheory`, `IsEquationalNontrivialTheory`,
  building on `PaperLib.ModelTheory.Semantics.EquivalenceRelativization`).
- `MonoclonalLUBP.lean` — Section 2.1 (`main.tex:267-331`): Lemma 1 (`lemma_1_i`, `lemma_1_ii`,
  `lemma_1_iii`), Definition 1 initial-state guard witness (`unguarded_prune_diverges`), and LUBP
  growth theorems (`iteratedExp_isLUBP`, `isLUBP_frequently_gt_mul_add_poly`).
- `FischerRabin.lean` — Section 2.2 (`main.tex:334-459`): Proposition 1 (`proposition_1_part1`,
  `proposition_1_part2`), Corollary 1 (`corollary_1_repaired`, `not_mem_P_of_fischerRabin`),
  joint hypothesis witness (`nonvacuity_fischer_rabin`), and boundary counterexample
  (`corollary_1_boundary_counterexample`).
- `BooleanEval.lean` — Sections 3.3 and 4–5: binary tuple arithmetic over the two-element Boolean
  algebra $\mathcal{B}$ (`eval_baTupleEq`, `eval_baTupleLt`, `bitsToNat_baIncTuple`,
  `bitsToNat_baDecTuple`) and value-level characterizations of $\Psi L(t)$, $\varphi(k)$, and
  $\Phi^{(0)}(P)$ (`eval_psiCfg_iff`, `eval_phiInstr_iff`, `eval_phiZero_iff`).
- `StepSimulation.lean` — Sections 5.2, 6.1, and 6.3: reachable machine invariants
  (`runSingleCfg_invariants`, `exists_unique_matching_instr`), Proposition 2 (`proposition_2_i`,
  `proposition_2_ii`), Proposition 4(i) (`proposition_4_i`), and the forward soundness implications
  of Proposition 4(ii) (`proposition_4_ii_soundness`) and Proposition 5
  (`proposition_5_soundness`).
- `StepRefutation.lean` — Sections 5.3, 6.1, and 6.3: joint standing-hypothesis witness
  (`nonvacuity_standing_hypotheses`) and disproof theorems (`not_proposition_3`,
  `not_proposition_4_ii`, `not_proposition_5`).
- `FormulaBounds.lean` — Sections 3.3 and 4.1–4.3: Lemma 2 (`lemma_2_i`, `lemma_2_ii`), Lemma 3
  (`lemma_3`), Lemma 4 (`lemma_4_i`, `lemma_4_ii`), and Lemma 5 (`lemma_5_i`, `lemma_5_ii`,
  `lemma_5_ii_order_counterexample`).
- `OmegaBounds.lean` — Sections 6.2 and 6.4: Lemma 6 (`lemma_6_i_imp`, `lemma_6_i_guarded_iff`,
  `lemma_6_i_counterexample`, `lemma_6_ii`), Lemma 7 (`lemma_7`), and Corollary 4
  (`corollary_4_per_program`, `corollary_4_uniform_repaired`, `corollary_4_counterexample`).
- `PolyTimeBAEncoding.lean` — Prefix-token bit encodings `encBAVar`, `encBATerm`, `encBAFormula`
  and `@[fun_prop]` polynomial-time constructors for Boolean algebra terms, tuple circuits, and
  quantifiers.
- `PolyTimeOmega.lean` — Section 6.4: Corollary 5 (`buildOmegaUniform_eq_omegaSentence`,
  `corollary_5`).
- `EquivalenceReduction.lean` — Section 7 (`main.tex:1462-1618`): sentencehood of $\Omega(X, P)$
  (`closed_omegaSentence`), model-theoretic translations $\varphi^{(2.0)}$, $\varphi^{(2.1)}$,
  $\varphi^{(2.2)}$ (`realize_phi20_iff`, `realize_phi21_iff`, `class_models_phi21Univ_iff`,
  `theory_models_phi21Univ_iff`, `realize_phi22_iff`, `theory_models_phi22Univ_iff`,
  `pureEquality_models_iff`), and syntactic Boolean elimination with linear symbol-length bounds
  (`symLen_elimOmega20_le`, `symLen_elimOmega21_le`, `symLen_elimOmega22_le`, `elimBA21_eval_iff`).
- `PureEqualityHardness.lean` — Section 7: polynomial-time two-class equivalence relativization on
  raw first-order syntax (`computableInPolyTime_qbfToEquivRaw`,
  `computableInPolyTime_qbfToPureEquality`) and `PSPACE`-hardness of pure equality
  (`pureEqualityValid_pspaceHard`) and of equivalence-nontrivial raw theories
  (`pspaceHard_of_equivNontrivialRaw`).

## Refuted Key Results

- **Proposition 3 (`main.tex:1063`, `arXiv:1907.04521`)**: refuted by
  `Papers.arxiv_1907_04521.not_proposition_3` (with standing-hypothesis witness
  `Papers.arxiv_1907_04521.nonvacuity_standing_hypotheses`).
- **Proposition 4(ii) (`main.tex:1139`, `arXiv:1907.04521`)**: refuted by
  `Papers.arxiv_1907_04521.not_proposition_4_ii` (forward soundness proved in
  `Papers.arxiv_1907_04521.proposition_4_ii_soundness`).
- **Proposition 5 (`main.tex:1312`, `arXiv:1907.04521`)**: refuted by
  `Papers.arxiv_1907_04521.not_proposition_5` (forward soundness proved in
  `Papers.arxiv_1907_04521.proposition_5_soundness`).

Downstream results not formalized (depend on refuted Proposition 3, Proposition 4(ii), and
Proposition 5): Theorem 1 (`main.tex:549`), Corollary 2 (`main.tex:574`), Corollary 3
(`main.tex:585`), Theorem 2 exponential-step Turing-machine simulation wrapper (`main.tex:1483`;
the Section 7 Boolean-to-equivalence reductions and `PSPACE`-hardness of equivalence-nontrivial
theories are formalized in `EquivalenceReduction.lean` and `PureEqualityHardness.lean`), and
Corollary 6 (`main.tex:1620`).

## Formalization Notes

1. **Free-variable cell-address decoupling in Propositions 3, 4(ii), and 5 (`main.tex:1063`,
   `main.tex:1139`, `main.tex:1312`, `arXiv:1907.04521`)**:
   In Section 4.1 (`main.tex:703-715`), each step color $t$ carries a single free cell-address
   tuple $\widehat{x}_t$ and cell-symbol tuple $\widehat{f}_t$, so a configuration formula
   $\Psi L(t)(\widehat{y}_t)$ constrains $\widehat{f}_t$ only at the single cell address selected
   by $\widehat{x}_t$ under a given Boolean valuation. In `StepRefutation.lean`, the deterministic
   single-tape Turing machine `ceMachine` on input `ceInput = [3, 3]` satisfies all standing
   conventions of Sections 3.1 and 4.1 (`Papers.arxiv_1907_04521.nonvacuity_standing_hypotheses`)
   and accepts within $T = 2^{|X|} = 4$ steps, yet choosing distinct cell addresses $\widehat{x}_0 =
   (1)_2$ and $\widehat{x}_1 = (2)_2$ satisfies $\Psi K(0)(\widehat{y}_0)$ and
   $\Phi^{(0)}(P)(\widehat{y}_0, \widehat{y}_1)$ while assigning a false symbol at cell $2$ in
   $\widehat{y}_1$. This refutes Proposition 3 (`Papers.arxiv_1907_04521.not_proposition_3`),
   Proposition 4(ii) (`Papers.arxiv_1907_04521.not_proposition_4_ii`), and Proposition 5
   (`Papers.arxiv_1907_04521.not_proposition_5`). When the machine does not accept within $T$
   steps, instantiating all step colors at the true computation trace shows $\mathrm{Th}(\mathcal{B})
   \not\models \Omega(X, P)$ (`Papers.arxiv_1907_04521.proposition_5_soundness`).

2. **Initial-state guard in Definition 1 (`main.tex:270-276`, `arXiv:1907.04521`)**:
   Definition 1 defines a state $b$ to be inaccessible when no instruction transitions into $q_b$.
   When $q_0$ has no incoming transition, omitting $b \neq q_0$ removes transitions out of the
   start state and alters machine execution (`Papers.arxiv_1907_04521.unguarded_prune_diverges`).
   `IsInaccessibleState` includes $b \neq q_0$, under which all three parts of Lemma 1 hold
   (`lemma_1_i`, `lemma_1_ii`, `lemma_1_iii`).

3. **Strict parameter inequality in Corollary 1 (`main.tex:451-459`, `arXiv:1907.04521`)**:
   Proposition 1(2) holds for every $\delta > 0$ and $a > 1$, which implies
   $\mathcal{L} \notin \mathrm{DTIME}(F((a D_1)^{-1/s_1} n^{1/s_1}))$ for all $\delta > 0$ and
   $a > 1$ (`Papers.arxiv_1907_04521.corollary_1_repaired`) and $\mathcal{L} \notin \mathbf{P}$
   (`Papers.arxiv_1907_04521.not_mem_P_of_fischerRabin`). Passing directly to the limit
   $\delta = 0, a = 1$ in Case (a) does not hold in general because $DTIME$ fixes a single program
   whereas the $|c_O P|^b$ factor in Condition (iii)(a) grows with the diagonal clone:
   `Papers.arxiv_1907_04521.corollary_1_boundary_counterexample` exhibits a padded halting
   language satisfying `FischerRabinHyp` in Case (a) ($D = 8, b = 6, s = 1, F(m) = 2^m$) that
   belongs to $\mathrm{DTIME}(2^{\lfloor n/8 \rfloor})$.

4. **Final-instruction hypothesis in Lemma 5(ii) (`main.tex:869-871`, `arXiv:1907.04521`)**:
   Move instructions ($R, L$) have quadratic length $\Theta(n^2)$ via binary $\pm 1$ tuples whereas
   write instructions ($\beta \in A$) have length $O((n + r)\log(n + r))$. If the final instruction
   $M(N)$ is a write instruction while an earlier instruction is a move instruction,
   $|\Phi^{(0)}(P)| \le D_1 |P| |\varphi(N)|$ cannot hold with an $n$-independent constant $D_1$
   (`Papers.arxiv_1907_04521.lemma_5_ii_order_counterexample`). `Papers.arxiv_1907_04521.lemma_5_ii`
   proves both the unconditional bound $|\Phi^{(0)}(P)| \le 2 |P| \max_k |\varphi(k)|$ and the
   literal $|\varphi(N)|$ bound whenever $M(N)$ is a move instruction.

5. **Address-range guard in Lemma 6(i) (`main.tex:1248-1262`, `arXiv:1907.04521`)**:
   The $(n + 1)$-bit tuple $\widehat{u}_0$ ranges over $0 \le \mu < 2^{n+1} = 2T$, whereas
   $\Psi K(0)$ lists clauses for $0 \le \mu \le T = 2^n$. Thus $\chi(0) \to \Psi K(0)$ holds for
   every valuation (`Papers.arxiv_1907_04521.lemma_6_i_imp`), while the converse fails at cell
   $\mu = T + 1$ for $X \neq []$ (`Papers.arxiv_1907_04521.lemma_6_i_counterexample`) and holds as
   an equivalence once $\widehat{u}_0 \le (T)_2$ is added
   (`Papers.arxiv_1907_04521.lemma_6_i_guarded_iff`).

6. **Program-dependent threshold in Corollary 4 (`main.tex:1424-1433`, `arXiv:1907.04521`)**:
   In Lemma 7 (`Papers.arxiv_1907_04521.lemma_7`), the constant $D$ is independent of $P, n,
   \varepsilon$, while the threshold $N_0$ from $|X| > |P|$ depends on $P$. Consequently,
   eliminating $N_0$ on small non-empty inputs yields either a $P$-dependent constant $D_{P,
   \varepsilon}$ (`Papers.arxiv_1907_04521.corollary_4_per_program`) or a polynomial factor in
   $|P|$ (`Papers.arxiv_1907_04521.corollary_4_uniform_repaired`); no $P$-independent constant
   $D_\varepsilon$ satisfies $|\Omega(X, P)| \le D_\varepsilon |P| |X|^{2+\varepsilon}$ across all
   $P$ (`Papers.arxiv_1907_04521.corollary_4_counterexample`, witnessed at $|X| = 1$ with decimal
   state indices $U = 2^m$).
