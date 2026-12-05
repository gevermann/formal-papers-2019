# Differentially Private Distributed Optimal Power Flow (`arXiv:1910.10136v1`)

Lean 4 formalization of Sections II–V of *Differentially Private Distributed Optimal Power Flow*, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axioms.

## Formalization Notes

The notes below record four statement discrepancies identified in the compiled LaTeX source of Vladimir Dvorkin, Pascal Van Hentenryck, Jalal Kazempour, and Pierre Pinson, *Differentially Private Distributed Optimal Power Flow* (`arXiv:1910.10136v1`, `root.tex`). Every discrepancy is witnessed by a compiling counterexample on a concrete DC-OPF network satisfying all standing assumptions (`BaseAssumption`), paired with a sharp amended theorem proved under standard Lean axioms.

### 1. Unqualified Global Sensitivity Upper Bound (Proposition 1)

- **Source location**: Section IV-A, Proposition 1 (`root.tex` lines 478–502).
- **Note**: Proposition 1 states without hypotheses on line susceptances $\beta_\ell$ or the number of boundary nodes $|M_z|$ that the global $\ell_1$-sensitivity $\Delta_z^k$ of the zonal ADMM sub-problem $\mathcal{Q}_z^k$ is upper-bounded by $\max_{D_z \in \mathcal{D}_z} \max_{i \in R_z} d_i$. The informal proof reduces to a two-bus network and invokes $\beta_\ell \gg 1$, neither of which is implied by Assumption 1 (`BaseAssumption`). Two obstructions arise under `BaseAssumption`:
  1. On a two-bus network with susceptance $\beta_0 < 1$, a unit load change shifts the boundary voltage angle by more than $1$.
  2. Even when $\beta_\ell > 1$ on every transmission line, a zone with multiple non-reference boundary nodes can accumulate $\ell_1$-sensitivity across those nodes exceeding $\max_{D_z \in \mathcal{D}_z} \max_{i \in R_z} d_i$.
- **Formalized counterexamples** (`Papers/arxiv_1910_10136/Sensitivity.lean`):
  - `Papers.arxiv_1910_10136.counterexample_prop_global_sensitivity_twoBus`: on `twoBusLowSusceptanceNetwork` ($\beta_0 = 1/4$), every dataset in $U = [1, 2]$ satisfies `BaseAssumption` and $d_1 \le 2$, yet $\Delta_1 \ge 100/27 > 2$.
  - `Papers.arxiv_1910_10136.counterexample_prop_global_sensitivity_fourBus`: on `fourBusRingNetwork` ($\beta_\ell = 2 > 1$ on every line), both load datasets in $U$ satisfy `BaseAssumption` and $d_i \le 11/10$, yet $\Delta_1 \ge 113/50 > 11/10$.
- **Amended theorems** (`Papers/arxiv_1910_10136/Sensitivity.lean`):
  - `Papers.arxiv_1910_10136.prop_global_sensitivity_twoBus_repaired`: on `twoBusNetwork` with $\beta_0 \ge 1$ and feasible loads in $[0, M]$, the global sensitivity satisfies $\Delta_1 \le \min(\alpha, M) / \beta_0 \le M$, uniformly over all coordination signals $(\bar\theta, \mu_1)$.
  - `Papers.arxiv_1910_10136.prop_global_sensitivity_general_bound`: on any general DC-OPF network and zone where grounded feasible boundary angles satisfy $|\theta_m| \le B$, the global sensitivity satisfies $\Delta_z \le 2 |M_z| B$ uniformly in $(\bar\theta, \mu_z)$ (instantiated on `threeBusNetwork` in `threeBus_globalSensitivity_uniform_bound`).

### 2. Single-Iteration Privacy with Dataset-Dependent Local Sensitivity (Theorem 3)

- **Source location**: Section IV-C, Theorem 3 (`root.tex` lines 564–591, specifically the density ratio in Eq. (4), lines 575–584).
- **Note**: Theorem 3 asserts that calibrating the Laplace noise scale in DP-ADMM using the dataset-dependent local sensitivity $\delta_z^k = \delta_z^k(D_z)$ yields $\varepsilon$-differential privacy at iteration $k$. In Eq. (4) (lines 575–584), the same scale $\delta_z^k$ is substituted into both the numerator (for $D_z$) and the denominator (for $D_z'$). However, when $\delta_z^k(D_z) \neq \delta_z^k(D_z')$, two product Laplace distributions with distinct positive scales $b_1 \neq b_2$ have unbounded tail likelihood ratios and are not $(\varepsilon', 0)$-indistinguishable for any finite $\varepsilon' \in \mathbb{R}$ (`InformationTheory.not_isApproxIndistinguishable_laplacePiMeasure_of_ne_scale`).
- **Formalized counterexample** (`Papers/arxiv_1910_10136/PrivateADMM.lean`):
  - `Papers.arxiv_1910_10136.counterexample_dp_admm_local_sensitivity_not_dp`: on `twoBusConcreteNetwork` with load universe `twoBusCounterexampleUniverse` ($[1, 7]$, every element satisfying `BaseAssumption`), the $1$-adjacent loads $3.5$ and $4.5$ have distinct positive local sensitivities $1/10$ and $3/40$, so `dpAdmmLocalScaleMechanism` fails relational $(\varepsilon', 0)$-differential privacy for every $\varepsilon > 0$ and every $\varepsilon' \in \mathbb{R}$.
- **Amended theorems** (`Papers/arxiv_1910_10136/PrivateADMM.lean`):
  - `Papers.arxiv_1910_10136.theorem_dp_privacy_fixed_scale`: when a common dataset-independent scale $\delta / \varepsilon$ with $\delta \ge \delta_z^k(D_z)$ is applied to both $D_z$ and an $\alpha$-adjacent $D_z'$, the resulting product Laplace distributions are $(\varepsilon, 0)$-indistinguishable (recovering the calculation in Eq. (4)).
  - `Papers.arxiv_1910_10136.theorem_dp_privacy_global`: calibrating with any dataset-independent upper bound $\Delta \ge \Delta_z^k$ yields genuine relational $(\varepsilon, 0)$-differential privacy over the entire load universe $U$ (also covering Remarks 2 and 3).

### 3. Multi-Iteration Privacy with Dataset-Dependent Local Sensitivity (Theorem 4)

- **Source location**: Section IV-C, Theorem 4 (`root.tex` lines 612–620).
- **Note**: Theorem 4 invokes Theorem 3 together with sequential composition (Theorem 2) to conclude that scaling DP-ADMM noise to $\mathrm{Lap}(T \delta_z^k / \varepsilon)$ preserves $\varepsilon$-differential privacy across $T$ iterations. Because the scale $T \delta_z^k(D_z) / \varepsilon$ still depends on $D_z$, projecting the $T$-step transcript onto its first round already exhibits unequal positive Laplace scales on adjacent datasets and breaks $(\varepsilon', 0)$-differential privacy for every $T > 0$ and every $\varepsilon' \in \mathbb{R}$.
- **Formalized counterexamples** (`Papers/arxiv_1910_10136/PrivateADMM.lean`):
  - `Papers.arxiv_1910_10136.counterexample_dp_admm_multi_iter_local_not_dp`: refutes relational $(\varepsilon', 0)$-differential privacy for any $T$-step transcript on `twoBusConcreteNetwork` whose round-0 marginal uses scale $T \delta_1^0(d) / \varepsilon$.
  - `Papers.arxiv_1910_10136.counterexample_dp_admm_twoBus_local_transcript_not_dp`: refutes relational $(\varepsilon', 0)$-differential privacy for the concrete closed-loop $T$-step Algorithm 2 transcript `dpAdmmTwoBusLocalTranscript` on `twoBusConcreteNetwork` for every $T > 0$, $\varepsilon > 0$, measurable peer policy, and $\varepsilon' \in \mathbb{R}$.
- **Amended theorem** (`Papers/arxiv_1910_10136/PrivateADMM.lean`):
  - `Papers.arxiv_1910_10136.theorem_dp_admm_composition_global`: with dataset-independent per-round sensitivity upper bounds $\Delta_t > 0$ ($t < T$) and scales $T \Delta_t / \varepsilon$, the closed-loop $T$-step adaptive transcript `dpAdmmFixedScaleTranscript` satisfies relational $(\varepsilon, 0)$-differential privacy across all $T$ iterations.

### 4. Multi-Iteration Uniform Privacy of Static-Perturbation SP-ADMM

- **Source location**: Section I (`root.tex` lines 235–237: *"On the other hand, the SP-ADMM preserves differential privacy across all iterations uniformly"*) and Section IV, Algorithm 1 (`root.tex` lines 445–470).
- **Note**: Algorithm 1 draws a single static Laplace noise vector $\xi_z \sim \mathrm{Lap}(\Delta_z / \varepsilon)$ before the ADMM loop (line 2) and adds that same $\xi_z$ to every iteration's boundary angle response $\theta_z^{k+1}$ (line 5). An adversary observing two consecutive releases can subtract them to cancel $\xi_z$ identically: $\tilde\theta_z^{2} - \tilde\theta_z^{1} = \theta_z^{2} - \theta_z^{1}$. When this deterministic difference varies between adjacent load datasets, the multi-iteration transcript distinguishes them with probability $1$ versus $0$, violating $(\varepsilon', 0)$-differential privacy for every $\Delta > 0$, $\varepsilon > 0$, and $\varepsilon' \in \mathbb{R}$.
- **Formalized counterexample** (`Papers/arxiv_1910_10136/PrivateADMM.lean`):
  - `Papers.arxiv_1910_10136.counterexample_sp_admm_two_iter_not_dp`: on `twoBusConcreteNetwork` with `spAdmmCounterexamplePeer`, the $1$-adjacent loads $d_a = 1$ and $d_b = 2$ both satisfy `BaseAssumption`, yet the noise-canceling difference $y_1(1) - y_0(1)$ equals $3/20$ identically for $d_a$ and $1/5$ identically for $d_b$, giving a counterexample to relational $(\varepsilon', 0)$-differential privacy of `spAdmmTranscript` at $T = 2$ for all $\Delta, \varepsilon > 0$ and $\varepsilon' \in \mathbb{R}$.
- **Repaired scope** (`Papers/arxiv_1910_10136/PrivateADMM.lean`):
  - `Papers.arxiv_1910_10136.theorem_dp_privacy_global` establishes single-iteration ($T = 1$) relational $(\varepsilon, 0)$-differential privacy of SP-ADMM under a global sensitivity upper bound $\Delta$, and `Papers.arxiv_1910_10136.theorem_dp_admm_composition_global` establishes $T$-iteration relational $(\varepsilon, 0)$-differential privacy when fresh independent per-round Laplace perturbations of scale $T \Delta / \varepsilon$ are drawn instead of reusing a single static draw.

## Source & Attribution

- **Title**: *Differentially Private Distributed Optimal Power Flow*
- **Author(s)**: Vladimir Dvorkin, Pascal Van Hentenryck, Jalal Kazempour, Pierre Pinson
- **Copyright**: Copyright © 2019 Vladimir Dvorkin, Pascal Van Hentenryck, Jalal Kazempour, Pierre Pinson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1910.10136 (`arXiv:1910.10136v1`); arXiv math.OC (2019)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Summary

This formalization covers all mathematical definitions, assumptions, propositions, theorems, remarks, algorithms, and proofs in Sections II–V of `arXiv:1910.10136v1` (`root.tex`), built on canonical electrical-network susceptance matrices (`PaperLib.Combinatorics.ElectricalNetwork.SusceptancePTDF`) and measure-theoretic differential privacy (`PaperLib.InformationTheory.DifferentialPrivacy.AdaptiveComposition`). All theorems are proved under standard Lean axioms.

- **Section II (Distributed DC-OPF & Consensus ADMM)**: centralized and zonal DC-OPF feasible sets, generation-cost convexity and strict monotonicity, reference-angle gauge invariance, Slater interior characterization, exact central--zonal equivalence under consensus, closed-form consensus-step global optimality, and well-posedness, continuity, and Borel measurability of the zonal ADMM sub-problem query under `BaseAssumption`, together with concrete 2-bus and 3-bus instantiations.
- **Section III (Differential Privacy for OPF)**: single-bus $\alpha$-adjacency (`opfLoadAdj`) and $\ell_1$-ball adjacency (`opfLoadL1Adj`), global and local $\ell_1$-sensitivity (`opfGlobalSensitivity`, `opfLocalSensitivity`), topology dependence of local sensitivity (Remark 1), scalar and vector Laplace mechanisms (Theorem 1), and measure-theoretic adaptive sequential composition (Theorem 2).
- **Section IV (SP-ADMM, DP-ADMM, and Privacy Properties)**: closed-loop ADMM state recursion, Algorithm 1 (SP-ADMM) and Algorithm 2 (DP-ADMM) release mechanisms and transcripts, repaired global-sensitivity bounds (Proposition 1), repaired single-iteration and $T$-iteration privacy theorems (Theorems 3–4, Remarks 2–3), and zonal feasibility preservation under arbitrary noisy coordination signals.
- **Section V (Adversarial Inference Problem)**: multi-iteration adversarial empirical risk minimization model (`adversarialFeasibleSet`, `adversarialObj`), convexity of both feasible set and objective, exact load recovery at a pure load bus in the noiseless regime (including an explicit exact-penalty threshold on the 2-bus network), and post-processing differential-privacy defense against worst-case all-but-one side information.
- **Empirical boundary**: Section VI (Figures 1–4 and Table I, reporting numerical simulation experiments on the 3-zone IEEE 118-node test case) is an empirical evaluation and is outside the formalization scope.

Four statement discrepancies in the compiled preprint—concerning the unqualified global sensitivity bound in Proposition 1, dataset-dependent local-sensitivity calibration in Theorems 3 and 4, and multi-iteration uniform privacy of static-perturbation SP-ADMM—are documented in `## Formalization Notes` alongside compiling counterexamples under `BaseAssumption` and sharp amended theorems.

## Module Structure

All paper declarations live in `namespace Papers.arxiv_1910_10136`.

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_1910_10136/Defs.lean` | `DCOPFNetwork`, `ZonalPartition`, centralized/zonal feasible sets, Lagrangians, ADMM updates, `BaseAssumption`, OPF adjacency and sensitivity |
| `Papers/arxiv_1910_10136/DistributedOPF.lean` | Section II DC-OPF convexity, consensus equivalence, ADMM sub-problem query uniqueness/continuity/measurability, 2-bus closed form, 2-bus and 3-bus `BaseAssumption` witnesses |
| `Papers/arxiv_1910_10136/Sensitivity.lean` | Section III adjacency/sensitivity calculus, Remark 1 topology witness, Theorems 1–2, Section IV-A Proposition 1 amended bounds and two counterexamples |
| `Papers/arxiv_1910_10136/PrivateADMM.lean` | Section IV closed-loop ADMM recursion, SP-ADMM and DP-ADMM mechanisms/transcripts, amended Theorems 3–4, Remarks 2–3, feasibility preservation, and three privacy counterexamples |
| `Papers/arxiv_1910_10136/Adversarial.lean` | Section V adversarial ERM model, convexity, noiseless exact load recovery, and all-but-one post-processing privacy defense |

Reusable measure-theoretic differential-privacy infrastructure (metric adjacencies, global/local $\ell_1$-sensitivity, Laplace scale rigidity, and Markov-kernel adaptive sequential composition) is factored into `PaperLib.InformationTheory.DifferentialPrivacy.AdaptiveComposition`.

## Verification

```bash
lake build Papers_arxiv_1910_10136
```
