# Study of New Class of $q$-fractional Derivative Operator and its Properties (`arXiv:1905.11115v1`)

Formalization in Lean 4 of all definitions, propositions, lemmas, theorems, corollaries, and
worked examples from M. Momenzadeh and S. Norouzpoor, *Study of New Class of $q$-fractional
Derivative Operator and its Properties* (`arXiv:1905.11115v1`).

## Scope

All declarations live inside `namespace Papers.arxiv_1905_11115` and are proved under **standard
Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms and zero
`sorry`s, built directly on canonical $q$-calculus, $q$-fractional calculus, and $q$-Mittag-Leffler
definitions in `PaperLib.Analysis.QCalculus.{Basic, QFractional, QMittagLeffler}`.

Minor index, prefactor, kernel-argument, and local domain/convergence clarifications in the
compiled preprint (`Proposition 2`, `Corollary 3`, `Proposition 4`, `Proposition 5`, `Lemma 6`,
`Theorem 7`, and `Eq. (30)` in Section 4) are documented with machine-checked counterexamples and
amended formulations in `## Formalization Notes`.

## Module Map

| Module | Source Reference (`arXiv:1905.11115v1`) | Main Contents |
|:--- |:--- |:--- |
| `Papers.arxiv_1905_11115.Defs` | Section 1, Eqs. (1)–(2), (7)–(10), Definition 1 (Eq. (11)) | `qNumberReal`, `jacksonIntegralOn`, `pqSubPow`, `pqFracInt`, `pqDiffOp`, `pqRLDeriv`, `caputoPQDeriv`, power-substitution conjugacy at $a = 0$ |
| `Papers.arxiv_1905_11115.CaputoSimplification` | Section 1, Eqs. (3)–(4), (12), Proposition 2 (Eq. (13)), Corollary 3 (Eqs. (14)–(15)), Eqs. (16)–(18) | $q$-derivatives of `pqSubPow`, Caputo vs. Riemann--Liouville identity, repaired `caputoPQDeriv` integral and `pqFracInt` representations |
| `Papers.arxiv_1905_11115.OperatorProperties` | Section 2, Proposition 4 (Eq. (19)), Proposition 5 (Eqs. (20)–(21)) | Linearity, continuity, and norm bounds for `pqFracInt`; left and right inversion identities for `caputoPQDeriv` and `pqFracInt` |
| `Papers.arxiv_1905_11115.CauchyProblem` | Section 3, Lemma 6 (Eqs. (22)–(24)), Eq. (25), Theorem 7 (Eq. (26)) | Cauchy problem equivalence with Volterra $q$-integral equation, Picard successive approximations, contraction bounds, existence and uniqueness |
| `Papers.arxiv_1905_11115.MittagLefflerExample` | Section 4, Eqs. (27)–(30) | Explicit partial sums for $({}^c D_{0^+, p, q}^\alpha u)(t) = u(t)$, $u(0) = 1$, uniform convergence to `pqMittagLeffler`, formalization notes counterexamples |

## Formalization Notes

The notes below record mathematical adjustments and typographical clarifications relative to the
compiled LaTeX source (`main.tex`, `arXiv:1905.11115v1`, submitted `2019-05-27`, `LastRevised`
`2020-01-29`) of M. Momenzadeh and S. Norouzpoor, *Study of New Class of $q$-fractional Derivative
Operator and its Properties*, together with their amended statements and compiling counterexamples
in `Papers.arxiv_1905_11115`.

### 1. Section 1, Proposition 2, Eq. (13) (`main.tex` lines 279–316)

- **Source statement**: For $0 < \alpha < 1$, Proposition 2 writes
  $$({}^c D_{a^+, p, q}^\alpha f)(x) = \frac{([p]_q)^\alpha}{\Gamma_{q^p}(1-\alpha)} \int_a^x [D_q f(w)] (x^p - w^p)_{q^p}^{(-\alpha)}\,d_q w,$$
  and in the proof (line 313) invokes $((xq)^p - (xq)^p)_{q^p}^{(1-\alpha)} = 0$ when evaluating the
  boundary difference of $\int_a^x (x^p - (wq)^p)_{q^p}^{(1-\alpha)} [D_q f(w)]\,d_q w$ under
  $D_q$.
- **Note**: Differentiating $G(x) = \int_a^x (x^p - (wq)^p)_{q^p}^{(1-\alpha)} [D_q f(w)]\,d_q w$
  with respect to $x$ via Eq. (3) preserves the shifted second argument $(wq)^p$, producing
  $(x^p - (wq)^p)_{q^p}^{(-\alpha)}$ rather than $(x^p - w^p)_{q^p}^{(-\alpha)}$. Replacing $(wq)^p$
  by $w^p$ drops the $w = x$ Jackson node (since $(x^p - x^p)_{q^p}^{(-\alpha)} = 0$) and shifts
  all remaining nodes by $q$.
- **Counterexample (`Papers.arxiv_1905_11115.erratum_prop1_counterexample`)**: For $p = 1$,
  $q = 1/2$, $\alpha = 1/2$, $a = 0$, $x = 1$, and $f(w) = w$,
  $$({}^c D_{0^+, 1, 1/2}^{1/2}\,\mathrm{id})(1) = \frac{1}{\Gamma_{1/2}(3/2)},$$
  whereas the integral in Eq. (13) with $(x^p - w^p)_{q^p}^{(-\alpha)}$ equals
  $\frac{1}{2\Gamma_{1/2}(3/2)} \ne \frac{1}{\Gamma_{1/2}(3/2)}$.
- **Amended formalization**: `Papers.arxiv_1905_11115.caputoPQDeriv_eq_jacksonIntegralOn`
  (and `caputoPQDeriv_geom_eq_jacksonIntegralOn`, `caputoPQDeriv_zero_eq_jacksonIntegralOn`)
  proves the identity with the shifted kernel $(x^p - (wq)^p)_{q^p}^{(-\alpha)}$.

### 2. Section 1, Corollary 3, Eqs. (14)–(15) (`main.tex` lines 317–330)

- **Source statement**: Corollary 3 writes
  $$({}^c D_{a^+, p, q}^\alpha f)(x) = \frac{1}{[p(1-\alpha)]_q} (x^{1-p} D_q)\left(J_{a^+, p, q}^{1-\alpha}(w^{1-p} D_q f)\right)(x) = \frac{1}{[p(1-\alpha)]_q} (D_{a^+, p, q}^\alpha)(w^{1-p} D_q f)(x).$$
- **Note**: By definition of $J_{a^+, p, q}^{1-\alpha}$, the integral
  $J_{a^+, p, q}^{1-\alpha}(w^{1-p} D_q f)(x) = \frac{([p]_q)^\alpha}{\Gamma_{q^p}(1-\alpha)} \int_a^x [D_q f(w)] (x^p - (wq)^p)_{q^p}^{(-\alpha)}\,d_q w$
  already equals $({}^c D_{a^+, p, q}^\alpha f)(x)$ without applying $\frac{1}{[p(1-\alpha)]_q}(x^{1-p} D_q)$
  a second time. The paper itself uses the unprefixed identity
  $({}^c D_{a^+, p, q}^\alpha f)(x) = J_{a^+, p, q}^{1-\alpha}(w^{1-p} D_q f)(x)$ in Section 2,
  line 456.
- **Counterexample (`Papers.arxiv_1905_11115.erratum_cor1_counterexample`)**: For $p = 1$,
  $q = 1/2$, $\alpha = 1/2$, $a = 0$, $x = 4$, and $f(w) = w$,
  $$({}^c D_{0^+, 1, 1/2}^{1/2}\,\mathrm{id})(4) = \frac{2}{\Gamma_{1/2}(3/2)},$$
  whereas the expression in Eq. (14) evaluates to
  $\frac{1}{2\Gamma_{1/2}(3/2)} \ne \frac{2}{\Gamma_{1/2}(3/2)}$.
- **Amended formalization**: `Papers.arxiv_1905_11115.caputoPQDeriv_eq_pqFracInt_pqDiffOp`
  (and `caputoPQDeriv_geom_eq_pqFracInt_pqDiffOp`, `caputoPQDeriv_zero_eq_pqFracInt_pqDiffOp`)
  establishes $({}^c D_{a^+, p, q}^\alpha f)(x) = J_{a^+, p, q}^{1-\alpha}(w \mapsto w^{1-p} D_q f(w))(x)$.

### 3. Section 4, Eq. (30) (`main.tex` lines 673–681)

- **Source statement**: For the 1-indexed successive approximations $\varphi_1(x) = 1$ and
  $\varphi_n(x) = 1 + J_{0^+, p, q}^\alpha \varphi_{n-1}(x)$ ($n \ge 2$) in Eq. (29), Eq. (30) writes
  $$\varphi_m(x) = \sum_{n=0}^m \frac{([p]_q)^{-n\alpha}}{\Gamma_{q^p}(n\alpha + 1)} (x^p - 0^p)_{q^p}^{(n\alpha)}.$$
- **Note**: For $m \ge 1$, $\varphi_m(x)$ is an $m$-term partial sum ($0 \le n \le m - 1$),
  matching $\varphi_1(x) = 1$ (1 term), $\varphi_2(x) = 1 + \dots$ (2 terms), and $\varphi_3(x)$ (3
  terms) in lines 641–667. Summing up to $n = m$ includes $m + 1$ terms and shifts the upper index
  by $1$.
- **Counterexample (`Papers.arxiv_1905_11115.erratum_example_sum_index_counterexample`)**: At
  $m = 1$, $p = 1$, $q = 1/2$, $\alpha = 1/2$, and $x = 1$, $\varphi_1(1) = 1$, whereas summing
  Eq. (30) from $n = 0$ to $n = 1$ yields $1 + (\Gamma_{1/2}(3/2))^{-1} \ne 1$.
- **Amended formalization**: `Papers.arxiv_1905_11115.linearPicardApprox_eq_sum` proves
  $$\varphi_m(x) = \sum_{n=0}^{m-1} \frac{([p]_q)^{-n\alpha}}{\Gamma_{q^p}(n\alpha + 1)} (x^p - 0^p)_{q^p}^{(n\alpha)} \qquad (m \ge 1).$$

### 4. Section 3, Theorem 7, Eqs. (25)–(26) (`main.tex` lines 527–602) — Local Tube and Contraction Guards

- **Note**: In Theorem 7, the proof of Picard--Lindelöf convergence requires both that every
  iterate $\varphi_n$ remains inside the local neighborhood $|y - \zeta| < r$ and that the series
  controlled by Eq. (26) converges via the Weierstrass $M$-test. In $q$-fractional calculus, Picard
  iterates do not converge globally for arbitrary interval size; explicit smallness conditions are
  needed.
- **Formalization**: `Papers.arxiv_1905_11115.existsUnique_cauchyProblem_zero`,
  `Papers.arxiv_1905_11115.existsUnique_integralEq_zero`, and
  `Papers.arxiv_1905_11115.existsUnique_cauchyProblem_grid` state the local tube guard (`h_tube`)
  and contraction guard (`h_contr`) explicitly: $K C < r$ and $A C < 1$, where
  $C = \frac{([p]_q)^{-\alpha}}{\Gamma_{q^p}(\alpha + 1)} T^{p\alpha}$ at $a = 0$ and
  $C = \frac{([p]_q)^{1-\alpha}}{[p\alpha]_q \Gamma_{q^p}(\alpha)} (b^p - a^p)_{q^p}^{(\alpha)}$ on
  $a = b q^N$.

### 5. Sections 1–3, Lower Endpoint $a = 0$ and $q$-Geometric Grid $a = b q^N$ (`main.tex` lines 279–602)

- **Note**: Definite Jackson integrals $\int_a^x g(w)\,d_q w = \int_0^x g(w)\,d_q w - \int_0^a g(w)\,d_q w$
  cancel tail nodes cleanly when $a = 0$ or when $a$ lies on the $q$-orbit of the upper point
  ($a = x q^N$ or $a = b q^N$). For arbitrary $0 < a < x$ off the $q$-orbit, the Jackson orbits
  $\{x q^k\}$ and $\{a q^k\}$ do not align and the finite-difference boundary / kernel identities do
  not telescope.
- **Formalization**: Propositions 2, 4, 5, Lemma 6, and Theorem 7 are formalized both at $a = 0$ and
  on the $q$-geometric grid $a = x q^N$ / $a = b q^N$ (requiring $N \ge 1$ for Proposition 5,
  Eq. (20), since at $N = 0$ we have $a = x$ and $({}^c D_{x^+, p, q}^\alpha (J_{x^+, p, q}^\alpha f))(x) = 0$).
  In addition, Lemma 6 (`cauchyProblem_zero_iff_integralEq`, `cauchyProblem_grid_iff_integralEq`)
  is proved for arbitrary initial values $\zeta \in \mathbb{R}$, relaxing the paper's unused
  $0 < \zeta < 1$ hypothesis.

### 6. Section 4 Example, Eqs. (27)–(30) (`main.tex` lines 604–689) — Exact Convergence Disk

- **Note**: The limiting $(p, q)$-Mittag-Leffler series
  $E_\alpha^{(p, q)}(x) = \sum_{n=0}^\infty \frac{([p]_q)^{-n\alpha} x^{pn\alpha}}{\Gamma_{q^p}(n\alpha + 1)}$
  converges only within the finite $q$-Mittag-Leffler radius determined by $\Gamma_{q^p}(n\alpha + 1)$
  as $n \to \infty$, and diverges on and outside the boundary.
- **Formalization**: `Papers.arxiv_1905_11115.tendstoUniformlyOn_linearPicardApprox`,
  `Papers.arxiv_1905_11115.pqFracInt_zero_pqMittagLeffler`, and
  `Papers.arxiv_1905_11115.caputoPQDeriv_zero_pqMittagLeffler` state the exact open disk condition
  $([p]_q)^{-\alpha} R^{p\alpha} < (1 - q^p)^{-\alpha}$ (resp. $([p]_q)^{-\alpha} x^{p\alpha} < (1 - q^p)^{-\alpha}$).

### 7. Minor Notation & Index Misprints Clarified in Context

- **Section 1, line 85**: The recurrence for $[n]_q!$ omits the factorial symbol on $[n-1]_q!$.
- **Section 1, Definition 1, Eq. (11) (`main.tex` line 255)**: The left-hand side writes
  $({}^c D_{a^+, p, q}^\alpha f)(t)$ while the right-hand side differentiates with respect to $x$;
  formalized in `Papers.arxiv_1905_11115.caputoPQDeriv` with both sides evaluated at $x$.
- **Section 1, Eq. (12) (`main.tex` line 272)**: The constant term writes $[f(0)]$ in place of
  $f(a)$ when expanding $(D_{a^+, p, q}^\alpha)(f(a))(x)$; formalized with $f(a)$ in
  `Papers.arxiv_1905_11115.caputoPQDeriv_eq_pqRLDeriv_sub_kernel`.
- **Section 2, Proposition 5 proof (`main.tex` line 458)**: The lower limit of the final Jackson
  integral is printed as $0$ instead of $a$ before evaluating to $f(x) - f(a)$; formalized with
  lower limit $a$ in `Papers.arxiv_1905_11115.pqFracInt_caputoPQDeriv_grid`.
- **Section 3, Theorem 7 proof (`main.tex` line 552)**: The local neighborhood around $w = a$ is
  written $0 < w < \gamma$ in place of $|w - a| < \gamma$; formalized on a neighborhood of
  $(a, \zeta)$ in `Papers.arxiv_1905_11115.exists_local_bound_of_continuousAt_lip`.

## Source & Attribution

- **Title**: *Study of New Class of $q$-fractional Derivative Operator and its Properties*
- **Author(s)**: M. Momenzadeh, S. Norouzpoor
- **Copyright**: Copyright © 2019 M. Momenzadeh, S. Norouzpoor (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1905.11115 (`arXiv:1905.11115v1`, submitted `2019-05-27`; LaTeX source `main.tex` `LastRevised` `2020-01-29`); arXiv `math.GM`
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
