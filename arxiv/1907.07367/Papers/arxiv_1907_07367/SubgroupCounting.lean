module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zekun Ye, Yunqi Huang, Lvzhou Li, and
   Yuyi Wang, "Query complexity of generalized Simon's problem", arXiv:1907.07367v6
   (Information and Computation, 104790, 2021; DOI: 10.1016/j.ic.2021.104790),
   https://arxiv.org/abs/1907.07367v6. Original paper copyright (c) 2019-2021 the authors,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomial
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.SetLike.Fintype
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomialBounds
import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
import Mathlib.Algebra.Field.ZMod

/-!
# Subgroup Counting for Generalized Simon's Problem

This module formalizes the subgroup-counting identities, Gaussian $q$-binomial ratios and bounds,
double-counting intersection estimates, and prescribed-intersection lower bounds over
$\mathbb{F}_p^n = (\mathrm{Fin}\, n \to \mathrm{ZMod}\, p)$ (for prime $p$) used in the query
complexity lower bounds for generalized Simon's problem (`arXiv:1907.07367v6`).

## Main declarations

- `Papers.arxiv_1907_07367.rankSubgroups`, `Papers.arxiv_1907_07367.rankSubgroups_def`,
  `Papers.arxiv_1907_07367.mem_rankSubgroups_iff`: the finite set of $k$-dimensional subspaces
  (rank-$k$ subgroups) of $\mathbb{F}_p^n$.
- `Papers.arxiv_1907_07367.rankSubgroupsContaining`,
  `Papers.arxiv_1907_07367.rankSubgroupsContaining_def`,
  `Papers.arxiv_1907_07367.mem_rankSubgroupsContaining_iff`: the finite set of $k$-dimensional
  subspaces of $\mathbb{F}_p^n$ containing a given element $e$.
- `Papers.arxiv_1907_07367.card_rankSubgroups_eq_qBinom`,
  `Papers.arxiv_1907_07367.claim_numsubgroup1_mul`,
  `Papers.arxiv_1907_07367.claim_numsubgroup1_real`: exact count $T_1 = \binom{n}{k}_p$ of
  rank-$k$ subgroups of $\mathbb{F}_p^n$ and its multiplicative and real-quotient product forms.
- `Papers.arxiv_1907_07367.card_rankSubgroupsContaining_eq_qBinom`,
  `Papers.arxiv_1907_07367.claim_numsubgroup2_mul`,
  `Papers.arxiv_1907_07367.claim_numsubgroup2_real`: exact count $T_2 = \binom{n-1}{k-1}_p$ of
  rank-$k$ subgroups containing a given nonzero element $e$, and its multiplicative and
  real-quotient product forms.
- `Papers.arxiv_1907_07367.qBinom_mul_sub_one_eq`,
  `Papers.arxiv_1907_07367.qBinom_sub_one_ge_pow_mul`,
  `Papers.arxiv_1907_07367.two_mul_qBinom_pred_lt`,
  `Papers.arxiv_1907_07367.pow_sub_lt_qBinom_div`,
  `Papers.arxiv_1907_07367.pow_sub_le_qBinom_sub_one_div`,
  `Papers.arxiv_1907_07367.pow_mul_le_card_rankSubgroups`: exact ratio identities and lower
  bounds comparing $T_1 = \binom{n}{k}_p$ and $T_2 = \binom{n-1}{k-1}_p$.
- `Papers.arxiv_1907_07367.sum_card_filter_mem_rankSubgroups`,
  `Papers.arxiv_1907_07367.claim_numjoin1`,
  `Papers.arxiv_1907_07367.sum_card_lines_le_rankSubgroups`: double-counting identities for
  nonzero vectors and $1$-dimensional subspaces across rank-$k$ subgroups, yielding a rank-$k$
  subgroup with small intersection against a bounded set $D \subseteq \mathbb{F}_p^n \setminus
  \{0\}$.
- `Papers.arxiv_1907_07367.card_rankSubgroups_inf_eq`,
  `Papers.arxiv_1907_07367.card_rankSubgroups_inf_eq_ge`: exact formula and exponential lower
  bound $p^{(k - \dim U)(n - k)}$ for the number of rank-$k$ subgroups meeting a fixed subspace
  $S_1$ in a prescribed subspace $U \le S_1$.
- `Papers.arxiv_1907_07367.card_rankSubgroups_two_four_two`,
  `Papers.arxiv_1907_07367.card_rankSubgroupsContaining_two_four_two`: concrete witnesses over
  $\mathbb{F}_2^4$ ($T_1 = 35$ and $T_2 = 7$).

## Source correspondence

- `GSP_new.tex` (`arXiv:1907.07367v6`):
  -  (`GSP_new.tex:403-414`):
    `Papers.arxiv_1907_07367.card_rankSubgroups_eq_qBinom`,
    `Papers.arxiv_1907_07367.claim_numsubgroup1_mul`,
    `Papers.arxiv_1907_07367.claim_numsubgroup1_real`.
  -  (`GSP_new.tex:416-427`):
    `Papers.arxiv_1907_07367.card_rankSubgroupsContaining_eq_qBinom`,
    `Papers.arxiv_1907_07367.claim_numsubgroup2_mul`,
    `Papers.arxiv_1907_07367.claim_numsubgroup2_real`.
  -  (`GSP_new.tex:493-581`, ratio identities and lower bounds on
    $T_1, T_2$):
    `Papers.arxiv_1907_07367.qBinom_mul_sub_one_eq`,
    `Papers.arxiv_1907_07367.qBinom_sub_one_ge_pow_mul`,
    `Papers.arxiv_1907_07367.two_mul_qBinom_pred_lt`,
    `Papers.arxiv_1907_07367.pow_sub_lt_qBinom_div`,
    `Papers.arxiv_1907_07367.pow_sub_le_qBinom_sub_one_div`,
    `Papers.arxiv_1907_07367.pow_mul_le_card_rankSubgroups`.
  -  (`GSP_new.tex:586-603`, prescribed-intersection counting step):
    `Papers.arxiv_1907_07367.card_rankSubgroups_inf_eq`,
    `Papers.arxiv_1907_07367.card_rankSubgroups_inf_eq_ge`.
  -  (`GSP_new.tex:609-620`):
    `Papers.arxiv_1907_07367.sum_card_filter_mem_rankSubgroups`,
    `Papers.arxiv_1907_07367.claim_numjoin1`,
    `Papers.arxiv_1907_07367.sum_card_lines_le_rankSubgroups`.

## Formalization notes

- In the proof of  (`GSP_new.tex:594-595`), the displayed product writes
  the last exponent as $y + (k - x + 1)$ instead of $y + (k - x - 1)$ and omits the feasibility
  hypothesis $\dim S_1 - \dim U \le n - k$ (with $k \le n$), without which the family of rank-$k$
  subgroups $S$ satisfying $S \sqcap S_1 = U$ can be empty.
  `Papers.arxiv_1907_07367.card_rankSubgroups_inf_eq_ge` supplies this exact feasibility
  hypothesis and derives the lower bound $p^{(k - \dim U)(n - k)}$ from the exact
  subspace-intersection count `Papers.arxiv_1907_07367.card_rankSubgroups_inf_eq`.
- In  (`GSP_new.tex:609-612`), the hypothesis $1 \le d \le k$ is not
  needed for the double-counting argument; `Papers.arxiv_1907_07367.claim_numjoin1` holds for
  all $d \in \mathbb{N}$ (vacuously for $d = 0$) and $1 \le k \le n$.
-/

public section

namespace Papers.arxiv_1907_07367

section RankSubgroups

/-- The finite set of $k$-dimensional subspaces (rank-$k$ subgroups) of $\mathbb{F}_p^n$. -/
noncomputable def rankSubgroups (p n k : ℕ) [Fact p.Prime] :
    Finset (Submodule (ZMod p) (Fin n → ZMod p)) := by
  classical
  exact Finset.univ.filter (fun S ↦ Module.finrank (ZMod p) S = k)

/-- Definitional characterization of `rankSubgroups`. -/
theorem rankSubgroups_def (p n k : ℕ) [Fact p.Prime] :
    rankSubgroups p n k =
      by classical exact Finset.univ.filter (fun S ↦ Module.finrank (ZMod p) S = k) := by
  rfl

/-- Membership characterization for `rankSubgroups`. -/
@[simp, grind =]
theorem mem_rankSubgroups_iff {p n k : ℕ} [Fact p.Prime]
    {S : Submodule (ZMod p) (Fin n → ZMod p)} :
    S ∈ rankSubgroups p n k ↔ Module.finrank (ZMod p) S = k := by
  classical
  rw [rankSubgroups_def]
  simp

/-- The finite set of $k$-dimensional subspaces (rank-$k$ subgroups) of $\mathbb{F}_p^n$
containing a given vector $e \in \mathbb{F}_p^n$. -/
noncomputable def rankSubgroupsContaining (p n k : ℕ) [Fact p.Prime] (e : Fin n → ZMod p) :
    Finset (Submodule (ZMod p) (Fin n → ZMod p)) := by
  classical
  exact (rankSubgroups p n k).filter (fun S ↦ e ∈ S)

/-- Definitional characterization of `rankSubgroupsContaining`. -/
theorem rankSubgroupsContaining_def (p n k : ℕ) [Fact p.Prime] (e : Fin n → ZMod p) :
    rankSubgroupsContaining p n k e =
      by classical exact (rankSubgroups p n k).filter (fun S ↦ e ∈ S) := by
  rfl

/-- Membership characterization for `rankSubgroupsContaining`. -/
@[simp, grind =]
theorem mem_rankSubgroupsContaining_iff {p n k : ℕ} [Fact p.Prime]
    {e : Fin n → ZMod p} {S : Submodule (ZMod p) (Fin n → ZMod p)} :
    S ∈ rankSubgroupsContaining p n k e ↔ Module.finrank (ZMod p) S = k ∧ e ∈ S := by
  classical
  rw [rankSubgroupsContaining_def]
  simp

end RankSubgroups

section SubgroupCounts

private lemma qBinom_mul_prod_range (p : ℕ) {n k : ℕ} (hkn : k ≤ n) :
    qBinom p n k * ∏ i ∈ Finset.range k, (p ^ k - p ^ i) =
      ∏ i ∈ Finset.range k, (p ^ n - p ^ i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hshift :
        ∏ i ∈ Finset.range k, (p ^ (k + 1) - p ^ (i + 1)) =
          p ^ k * ∏ i ∈ Finset.range k, (p ^ k - p ^ i) := by
      calc ∏ i ∈ Finset.range k, (p ^ (k + 1) - p ^ (i + 1))
          = ∏ i ∈ Finset.range k, (p * (p ^ k - p ^ i)) := by
              refine Finset.prod_congr rfl fun i _ ↦ ?_
              rw [pow_succ', pow_succ', Nat.mul_sub_left_distrib]
        _ = p ^ k * ∏ i ∈ Finset.range k, (p ^ k - p ^ i) := by
              rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    have hpow_sub : p ^ k * (p ^ (n - k) - 1) = p ^ n - p ^ k := by
      rw [Nat.mul_sub_left_distrib, mul_one, ← pow_add, Nat.add_sub_of_le (Nat.le_of_succ_le hkn)]
    calc qBinom p n (k + 1) * ∏ i ∈ Finset.range (k + 1), (p ^ (k + 1) - p ^ i)
        = qBinom p n (k + 1) *
            ((∏ i ∈ Finset.range k, (p ^ (k + 1) - p ^ (i + 1))) * (p ^ (k + 1) - 1)) := by
            rw [Finset.prod_range_succ', pow_zero]
      _ = (qBinom p n (k + 1) * (p ^ (k + 1) - 1)) *
            (p ^ k * ∏ i ∈ Finset.range k, (p ^ k - p ^ i)) := by
            rw [hshift]
            ring
      _ = (qBinom p n k * (p ^ (n - k) - 1)) *
            (p ^ k * ∏ i ∈ Finset.range k, (p ^ k - p ^ i)) := by
            rw [qBinom_mul_pow_sub_one]
      _ = (qBinom p n k * ∏ i ∈ Finset.range k, (p ^ k - p ^ i)) *
            (p ^ k * (p ^ (n - k) - 1)) := by
            ring
      _ = (∏ i ∈ Finset.range k, (p ^ n - p ^ i)) * (p ^ n - p ^ k) := by
            rw [ih (Nat.le_of_succ_le hkn), hpow_sub]
      _ = ∏ i ∈ Finset.range (k + 1), (p ^ n - p ^ i) := by
            rw [Finset.prod_range_succ]

private lemma prod_Ico_one_pow_sub (p : ℕ) {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    ∏ i ∈ Finset.Ico 1 k, (p ^ m - p ^ i) =
      p ^ (k - 1) * ∏ j ∈ Finset.range (k - 1), (p ^ (m - 1) - p ^ j) := by
  have hbij :
      ∏ i ∈ Finset.Ico 1 k, (p ^ m - p ^ i) =
        ∏ j ∈ Finset.range (k - 1), (p ^ m - p ^ (j + 1)) := by
    refine Finset.prod_bij (fun i _ ↦ i - 1) ?_ ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_Ico] at hi
      rw [Finset.mem_range]
      omega
    · intro i₁ hi₁ i₂ hi₂ heq
      rw [Finset.mem_Ico] at hi₁ hi₂
      omega
    · intro j hj
      rw [Finset.mem_range] at hj
      exact ⟨j + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro i hi
      rw [Finset.mem_Ico] at hi
      rw [Nat.sub_add_cancel hi.1]
  rw [hbij]
  calc ∏ j ∈ Finset.range (k - 1), (p ^ m - p ^ (j + 1))
      = ∏ j ∈ Finset.range (k - 1), (p * (p ^ (m - 1) - p ^ j)) := by
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          rw [Nat.mul_sub_left_distrib, ← pow_succ', ← pow_succ', Nat.sub_add_cancel hm]
    _ = p ^ (k - 1) * ∏ j ∈ Finset.range (k - 1), (p ^ (m - 1) - p ^ j) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]

private lemma prod_pow_sub_cast {p m : ℕ} (hp : 1 < p) {s : Finset ℕ}
    (hs : ∀ i ∈ s, i < m) :
    ((∏ i ∈ s, (p ^ m - p ^ i) : ℕ) : ℝ) =
      ∏ i ∈ s, ((p : ℝ) ^ m - (p : ℝ) ^ i) := by
  rw [Nat.cast_prod]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  have hle : p ^ i ≤ p ^ m := Nat.pow_le_pow_right (by omega) (Nat.le_of_lt (hs i hi))
  rw [Nat.cast_sub hle, Nat.cast_pow, Nat.cast_pow]

/-- The number of $k$-dimensional subspaces (rank-$k$ subgroups) of $\mathbb{F}_p^n$ equals the
Gaussian $q$-binomial coefficient $\binom{n}{k}_p$. -/
theorem card_rankSubgroups_eq_qBinom (p n k : ℕ) [Fact p.Prime] :
    (rankSubgroups p n k).card = qBinom p n k := by
  classical
  rw [rankSubgroups_def, Submodule.card_finrank_eq, ZMod.card, Module.finrank_fin_fun]

/-- Multiplicative product identity for the number of rank-$k$ subgroups of $\mathbb{F}_p^n$:
for prime $p$ and $k \le n$,
$|\mathrm{rankSubgroups}(p, n, k)| \cdot \prod_{i=0}^{k-1} (p^k - p^i) =
\prod_{i=0}^{k-1} (p^n - p^i)$. -/
theorem claim_numsubgroup1_mul (p : ℕ) [Fact p.Prime] {n k : ℕ} (hkn : k ≤ n) :
    (rankSubgroups p n k).card * ∏ i ∈ Finset.range k, (p ^ k - p ^ i) =
      ∏ i ∈ Finset.range k, (p ^ n - p ^ i) := by
  rw [card_rankSubgroups_eq_qBinom]
  exact qBinom_mul_prod_range p hkn

/-- Real quotient product formula for the number of rank-$k$ subgroups of $\mathbb{F}_p^n$:
for prime $p$ and $k \le n$,
$|\mathrm{rankSubgroups}(p, n, k)| =
\prod_{i=0}^{k-1} (p^n - p^i) / \prod_{i=0}^{k-1} (p^k - p^i)$. -/
theorem claim_numsubgroup1_real (p : ℕ) [Fact p.Prime] {n k : ℕ} (hkn : k ≤ n) :
    ((rankSubgroups p n k).card : ℝ) =
      (∏ i ∈ Finset.range k, ((p : ℝ) ^ n - (p : ℝ) ^ i)) /
        (∏ i ∈ Finset.range k, ((p : ℝ) ^ k - (p : ℝ) ^ i)) := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have hpr : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hden_pos : 0 < ∏ i ∈ Finset.range k, ((p : ℝ) ^ k - (p : ℝ) ^ i) := by
    refine Finset.prod_pos fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    exact sub_pos.mpr (pow_lt_pow_right₀ hpr hi)
  rw [eq_div_iff hden_pos.ne']
  have hmul : (((rankSubgroups p n k).card * ∏ i ∈ Finset.range k, (p ^ k - p ^ i) : ℕ) : ℝ) =
      ((∏ i ∈ Finset.range k, (p ^ n - p ^ i) : ℕ) : ℝ) := by
    exact_mod_cast claim_numsubgroup1_mul p hkn
  rw [Nat.cast_mul,
    prod_pow_sub_cast hp (fun i hi ↦ Finset.mem_range.mp hi),
    prod_pow_sub_cast hp (fun i hi ↦ lt_of_lt_of_le (Finset.mem_range.mp hi) hkn)] at hmul
  exact hmul

/-- For prime $p$, $1 \le k$, and any nonzero vector $e \in \mathbb{F}_p^n$, the number of
$k$-dimensional subspaces (rank-$k$ subgroups) containing $e$ equals $\binom{n - 1}{k - 1}_p$. -/
theorem card_rankSubgroupsContaining_eq_qBinom {p n k : ℕ} [Fact p.Prime] (hk : 1 ≤ k)
    {e : Fin n → ZMod p} (he : e ≠ 0) :
    (rankSubgroupsContaining p n k e).card = qBinom p (n - 1) (k - 1) := by
  classical
  have hline : Module.finrank (ZMod p) (ZMod p ∙ e) = 1 := finrank_span_singleton he
  have heq :
      rankSubgroupsContaining p n k e =
        Finset.univ.filter (fun S : Submodule (ZMod p) (Fin n → ZMod p) ↦
          ZMod p ∙ e ≤ S ∧ S ≤ ⊤ ∧
            Module.finrank (ZMod p) S = Module.finrank (ZMod p) (ZMod p ∙ e) + (k - 1)) := by
    ext S
    simp only [mem_rankSubgroupsContaining_iff, Finset.mem_filter, Finset.mem_univ, true_and,
      le_top, Submodule.span_singleton_le_iff_mem, hline, Nat.add_sub_of_le hk, and_comm]
  rw [heq, Submodule.card_le_and_le_and_finrank_eq (u := ZMod p ∙ e) (a := ⊤) le_top (k - 1),
    ZMod.card, finrank_top, Module.finrank_fin_fun, hline]

/-- Multiplicative product identity for the number of rank-$k$ subgroups of $\mathbb{F}_p^n$
containing a given nonzero vector $e$: for prime $p$, $1 \le k \le n$, and $e \ne 0$,
$|\mathrm{rankSubgroupsContaining}(p, n, k, e)| \cdot \prod_{i=1}^{k-1} (p^k - p^i) =
\prod_{i=1}^{k-1} (p^n - p^i)$. -/
theorem claim_numsubgroup2_mul {p n k : ℕ} [Fact p.Prime] (hk : 1 ≤ k) (hkn : k ≤ n)
    {e : Fin n → ZMod p} (he : e ≠ 0) :
    (rankSubgroupsContaining p n k e).card * ∏ i ∈ Finset.Ico 1 k, (p ^ k - p ^ i) =
      ∏ i ∈ Finset.Ico 1 k, (p ^ n - p ^ i) := by
  have hn : 1 ≤ n := hk.trans hkn
  rw [card_rankSubgroupsContaining_eq_qBinom hk he,
    prod_Ico_one_pow_sub p hk hk, prod_Ico_one_pow_sub p hn hk]
  calc qBinom p (n - 1) (k - 1) *
        (p ^ (k - 1) * ∏ j ∈ Finset.range (k - 1), (p ^ (k - 1) - p ^ j))
      = p ^ (k - 1) *
          (qBinom p (n - 1) (k - 1) * ∏ j ∈ Finset.range (k - 1), (p ^ (k - 1) - p ^ j)) := by
          ring
    _ = p ^ (k - 1) * ∏ j ∈ Finset.range (k - 1), (p ^ (n - 1) - p ^ j) := by
          rw [qBinom_mul_prod_range p (Nat.sub_le_sub_right hkn 1)]

/-- Real quotient product formula for the number of rank-$k$ subgroups of $\mathbb{F}_p^n$
containing a given nonzero vector $e$: for prime $p$, $1 \le k \le n$, and $e \ne 0$,
$|\mathrm{rankSubgroupsContaining}(p, n, k, e)| =
\prod_{i=1}^{k-1} (p^n - p^i) / \prod_{i=1}^{k-1} (p^k - p^i)$. -/
theorem claim_numsubgroup2_real {p n k : ℕ} [Fact p.Prime] (hk : 1 ≤ k) (hkn : k ≤ n)
    {e : Fin n → ZMod p} (he : e ≠ 0) :
    ((rankSubgroupsContaining p n k e).card : ℝ) =
      (∏ i ∈ Finset.Ico 1 k, ((p : ℝ) ^ n - (p : ℝ) ^ i)) /
        (∏ i ∈ Finset.Ico 1 k, ((p : ℝ) ^ k - (p : ℝ) ^ i)) := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have hpr : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hden_pos : 0 < ∏ i ∈ Finset.Ico 1 k, ((p : ℝ) ^ k - (p : ℝ) ^ i) := by
    refine Finset.prod_pos fun i hi ↦ ?_
    rw [Finset.mem_Ico] at hi
    exact sub_pos.mpr (pow_lt_pow_right₀ hpr hi.2)
  rw [eq_div_iff hden_pos.ne']
  have hmul :
      (((rankSubgroupsContaining p n k e).card *
          ∏ i ∈ Finset.Ico 1 k, (p ^ k - p ^ i) : ℕ) : ℝ) =
        ((∏ i ∈ Finset.Ico 1 k, (p ^ n - p ^ i) : ℕ) : ℝ) := by
    exact_mod_cast claim_numsubgroup2_mul hk hkn he
  rw [Nat.cast_mul,
    prod_pow_sub_cast hp (fun i hi ↦ (Finset.mem_Ico.mp hi).2),
    prod_pow_sub_cast hp (fun i hi ↦ lt_of_lt_of_le (Finset.mem_Ico.mp hi).2 hkn)] at hmul
  exact hmul

end SubgroupCounts

section QBinomRatios

/-- Exact absorption identity for natural-number Gaussian $q$-binomial coefficients: for all
$p, n, k \in \mathbb{N}$ with $1 \le k \le n$,
$\binom{n}{k}_p (p^k - 1) = \binom{n - 1}{k - 1}_p (p^n - 1)$. -/
theorem qBinom_mul_sub_one_eq (p : ℕ) {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    qBinom p n k * (p ^ k - 1) = qBinom p (n - 1) (k - 1) * (p ^ n - 1) := by
  cases k with
  | zero => omega
  | succ k' =>
    cases n with
    | zero => omega
    | succ n' =>
      simp only [Nat.add_sub_cancel]
      rcases eq_or_ne p 0 with rfl | hp0
      · simp
      · have hp1 : 1 ≤ p := Nat.one_le_iff_ne_zero.mpr hp0
        have h1 : 1 ≤ p ^ (n' - k') := Nat.one_le_pow _ p hp1
        have h2 : 1 ≤ p ^ (k' + 1) := Nat.one_le_pow _ p hp1
        have hcomb :
            p ^ (n' - k') * (p ^ (k' + 1) - 1) + (p ^ (n' - k') - 1) = p ^ (n' + 1) - 1 := by
          rw [Nat.mul_sub_left_distrib, mul_one, ← pow_add,
            (by omega : n' - k' + (k' + 1) = n' + 1)]
          have hle : p ^ (n' - k') ≤ p ^ (n' + 1) :=
            Nat.pow_le_pow_right hp1 (by omega)
          omega
        calc qBinom p (n' + 1) (k' + 1) * (p ^ (k' + 1) - 1)
            = (p ^ (n' - k') * qBinom p n' k' + qBinom p n' (k' + 1)) * (p ^ (k' + 1) - 1) := by
                rw [qBinom_succ_succ_dual]
          _ = p ^ (n' - k') * qBinom p n' k' * (p ^ (k' + 1) - 1) +
                qBinom p n' (k' + 1) * (p ^ (k' + 1) - 1) := by
                rw [add_mul]
          _ = p ^ (n' - k') * qBinom p n' k' * (p ^ (k' + 1) - 1) +
                qBinom p n' k' * (p ^ (n' - k') - 1) := by
                rw [qBinom_mul_pow_sub_one]
          _ = qBinom p n' k' * (p ^ (n' - k') * (p ^ (k' + 1) - 1) + (p ^ (n' - k') - 1)) := by
                ring
          _ = qBinom p n' k' * (p ^ (n' + 1) - 1) := by
                rw [hcomb]

/-- Lower bound from the dual $q$-Pascal recurrence: for all $p, n, k \in \mathbb{N}$ with
$1 \le k < n$, $p^{n - k} \binom{n - 1}{k - 1}_p \le \binom{n}{k}_p - 1$. -/
theorem qBinom_sub_one_ge_pow_mul (p : ℕ) {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    p ^ (n - k) * qBinom p (n - 1) (k - 1) ≤ qBinom p n k - 1 := by
  cases k with
  | zero => omega
  | succ k' =>
    cases n with
    | zero => omega
    | succ n' =>
      rw [Nat.add_sub_cancel, Nat.add_sub_cancel, Nat.succ_sub_succ_eq_sub, qBinom_succ_succ_dual]
      have hpos : 0 < qBinom p n' (k' + 1) := Nat.qBinom_pos p (by omega)
      omega

/-- Strict factor-of-two separation between adjacent Gaussian $q$-binomial coefficients: for all
$p, n, k \in \mathbb{N}$ with $2 \le p$ and $1 \le k < n$,
$2 \binom{n - 1}{k - 1}_p < \binom{n}{k}_p$. -/
theorem two_mul_qBinom_pred_lt {p n k : ℕ} (hp : 2 ≤ p) (hk : 1 ≤ k) (hkn : k < n) :
    2 * qBinom p (n - 1) (k - 1) < qBinom p n k := by
  have hge := qBinom_sub_one_ge_pow_mul p hk hkn
  have hpow : 2 ≤ p ^ (n - k) := by
    calc 2 ≤ p := hp
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ (n - k) := Nat.pow_le_pow_right (by omega) (by omega)
  have hmul : 2 * qBinom p (n - 1) (k - 1) ≤ p ^ (n - k) * qBinom p (n - 1) (k - 1) :=
    Nat.mul_le_mul_right _ hpow
  have hpos : 0 < qBinom p n k := Nat.qBinom_pos p (Nat.le_of_lt hkn)
  omega

/-- Strict ratio lower bound in $\mathbb{R}$: for all $p, n, k \in \mathbb{N}$ with $1 \le k < n$,
$p^{n - k} < \binom{n}{k}_p / \binom{n - 1}{k - 1}_p$. -/
theorem pow_sub_lt_qBinom_div (p : ℕ) {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    (p : ℝ) ^ (n - k) < ((qBinom p n k : ℕ) : ℝ) / ((qBinom p (n - 1) (k - 1) : ℕ) : ℝ) := by
  have hden : (0 : ℝ) < ((qBinom p (n - 1) (k - 1) : ℕ) : ℝ) := by
    exact_mod_cast Nat.qBinom_pos p (by omega : k - 1 ≤ n - 1)
  rw [lt_div_iff₀ hden]
  have hge := qBinom_sub_one_ge_pow_mul p hk hkn
  have hpos : 0 < qBinom p n k := Nat.qBinom_pos p (Nat.le_of_lt hkn)
  have hnat : p ^ (n - k) * qBinom p (n - 1) (k - 1) < qBinom p n k := by omega
  exact_mod_cast hnat

/-- Ratio lower bound with numerator decremented by $1$ in $\mathbb{R}$: for all
$p, n, k \in \mathbb{N}$ with $1 \le k < n$,
$p^{n - k} \le (\binom{n}{k}_p - 1) / \binom{n - 1}{k - 1}_p$. -/
theorem pow_sub_le_qBinom_sub_one_div (p : ℕ) {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    (p : ℝ) ^ (n - k) ≤
      (((qBinom p n k : ℕ) : ℝ) - 1) / ((qBinom p (n - 1) (k - 1) : ℕ) : ℝ) := by
  have hden : (0 : ℝ) < ((qBinom p (n - 1) (k - 1) : ℕ) : ℝ) := by
    exact_mod_cast Nat.qBinom_pos p (by omega : k - 1 ≤ n - 1)
  rw [le_div_iff₀ hden]
  have hge := qBinom_sub_one_ge_pow_mul p hk hkn
  have hpos : 1 ≤ qBinom p n k := Nat.qBinom_pos p (Nat.le_of_lt hkn)
  have hnat : p ^ (n - k) * qBinom p (n - 1) (k - 1) + 1 ≤ qBinom p n k := by omega
  have hreal :
      (p : ℝ) ^ (n - k) * ((qBinom p (n - 1) (k - 1) : ℕ) : ℝ) + 1 ≤ ((qBinom p n k : ℕ) : ℝ) := by
    exact_mod_cast hnat
  linarith

/-- Exponential lower bound on the number of rank-$k$ subgroups of $\mathbb{F}_p^n$: for prime $p$
and $k \le n$, $p^{k(n - k)} \le |\mathrm{rankSubgroups}(p, n, k)|$. -/
theorem pow_mul_le_card_rankSubgroups (p : ℕ) [Fact p.Prime] {n k : ℕ} (hkn : k ≤ n) :
    p ^ (k * (n - k)) ≤ (rankSubgroups p n k).card := by
  rw [card_rankSubgroups_eq_qBinom]
  have hreal : (p : ℝ) ^ (k * (n - k)) ≤ ((qBinom p n k : ℕ) : ℝ) :=
    natCast_pow_mul_sub_le_qBinom (Fact.out : p.Prime).two_le hkn
  exact_mod_cast hreal

end QBinomRatios

section DoubleCounting

/-- Double-counting incidence sum for a finite set $D \subseteq \mathbb{F}_p^n \setminus \{0\}$
across all rank-$k$ subgroups: for prime $p$ and $1 \le k$,
$\sum_{S \in \mathrm{rankSubgroups}(p, n, k)} |D \cap S| = |D| \binom{n - 1}{k - 1}_p$. -/
theorem sum_card_filter_mem_rankSubgroups {p n k : ℕ} [Fact p.Prime] (hk : 1 ≤ k)
    {D : Finset (Fin n → ZMod p)} (h0 : (0 : Fin n → ZMod p) ∉ D) :
    ∑ S ∈ rankSubgroups p n k, (by classical exact (D.filter (· ∈ S)).card) =
      D.card * qBinom p (n - 1) (k - 1) := by
  classical
  calc ∑ S ∈ rankSubgroups p n k, (by classical exact (D.filter (· ∈ S)).card)
      = ∑ S ∈ rankSubgroups p n k, ∑ e ∈ D, (if e ∈ S then 1 else 0) := by
          refine Finset.sum_congr rfl fun S _ ↦ ?_
          rw [Finset.card_filter]
    _ = ∑ e ∈ D, ∑ S ∈ rankSubgroups p n k, (if e ∈ S then 1 else 0) := Finset.sum_comm
    _ = ∑ e ∈ D, (rankSubgroupsContaining p n k e).card := by
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          rw [rankSubgroupsContaining_def, Finset.card_filter]
    _ = ∑ _e ∈ D, qBinom p (n - 1) (k - 1) := by
          refine Finset.sum_congr rfl fun e he ↦ ?_
          exact card_rankSubgroupsContaining_eq_qBinom hk (fun h ↦ h0 (h ▸ he))
    _ = D.card * qBinom p (n - 1) (k - 1) := by
          rw [Finset.sum_const, smul_eq_mul]

/-- Double-counting avoidance lemma: for prime $p$, $1 \le k \le n$, $d \in \mathbb{N}$, and any
finite set $D \subseteq \mathbb{F}_p^n \setminus \{0\}$ satisfying
$|D| < d (p^n - 1) / (p^k - 1)$, there exists a rank-$k$ subgroup $S$ of $\mathbb{F}_p^n$ with
$|D \cap S| < d$. -/
theorem claim_numjoin1 {p n k d : ℕ} [Fact p.Prime] (hk : 1 ≤ k) (hkn : k ≤ n)
    {D : Finset (Fin n → ZMod p)} (h0 : (0 : Fin n → ZMod p) ∉ D)
    (hD : (D.card : ℝ) < (d : ℝ) * ((p : ℝ) ^ n - 1) / ((p : ℝ) ^ k - 1)) :
    ∃ S ∈ rankSubgroups p n k, (by classical exact (D.filter (· ∈ S)).card) < d := by
  by_contra hcontra
  push Not at hcontra
  have hsum_ge :
      (rankSubgroups p n k).card * d ≤
        ∑ S ∈ rankSubgroups p n k, (by classical exact (D.filter (· ∈ S)).card) := by
    rw [← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun S hS ↦ ?_
    simpa only [Finset.filter_congr_decidable] using hcontra S hS
  rw [card_rankSubgroups_eq_qBinom, sum_card_filter_mem_rankSubgroups hk h0] at hsum_ge
  have hmul :
      qBinom p (n - 1) (k - 1) * (d * (p ^ n - 1)) ≤
        qBinom p (n - 1) (k - 1) * (D.card * (p ^ k - 1)) := by
    calc qBinom p (n - 1) (k - 1) * (d * (p ^ n - 1))
        = qBinom p (n - 1) (k - 1) * (p ^ n - 1) * d := by ring
      _ = qBinom p n k * (p ^ k - 1) * d := by rw [← qBinom_mul_sub_one_eq p hk hkn]
      _ = qBinom p n k * d * (p ^ k - 1) := by ring
      _ ≤ D.card * qBinom p (n - 1) (k - 1) * (p ^ k - 1) := Nat.mul_le_mul_right _ hsum_ge
      _ = qBinom p (n - 1) (k - 1) * (D.card * (p ^ k - 1)) := by ring
  have hqpos : 0 < qBinom p (n - 1) (k - 1) := Nat.qBinom_pos p (Nat.sub_le_sub_right hkn 1)
  have hnat : d * (p ^ n - 1) ≤ D.card * (p ^ k - 1) := Nat.le_of_mul_le_mul_left hmul hqpos
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have hpr : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hpk1 : 1 ≤ p ^ k := Nat.one_le_pow k p (by omega)
  have hpn1 : 1 ≤ p ^ n := Nat.one_le_pow n p (by omega)
  have hden_pos : (0 : ℝ) < (p : ℝ) ^ k - 1 :=
    sub_pos.mpr (one_lt_pow₀ hpr (by omega))
  have hreal : (d : ℝ) * ((p : ℝ) ^ n - 1) ≤ (D.card : ℝ) * ((p : ℝ) ^ k - 1) := by
    have hcast : ((d * (p ^ n - 1) : ℕ) : ℝ) ≤ ((D.card * (p ^ k - 1) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    rwa [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hpn1, Nat.cast_sub hpk1,
      Nat.cast_pow, Nat.cast_pow, Nat.cast_one] at hcast
  have hle : (d : ℝ) * ((p : ℝ) ^ n - 1) / ((p : ℝ) ^ k - 1) ≤ (D.card : ℝ) :=
    (div_le_iff₀ hden_pos).mpr hreal
  linarith

/-- Line-level double-counting identity: for prime $p$, $1 \le k$, and any finite set $L$ of
$1$-dimensional subspaces of $\mathbb{F}_p^n$,
$\sum_{S \in \mathrm{rankSubgroups}(p, n, k)} |\{\ell \in L : \ell \le S\}| =
|L| \binom{n - 1}{k - 1}_p$. -/
theorem sum_card_lines_le_rankSubgroups {p n k : ℕ} [Fact p.Prime] (hk : 1 ≤ k)
    {L : Finset (Submodule (ZMod p) (Fin n → ZMod p))}
    (hL : ∀ ℓ ∈ L, Module.finrank (ZMod p) ℓ = 1) :
    ∑ S ∈ rankSubgroups p n k, (by classical exact (L.filter (fun ℓ ↦ ℓ ≤ S)).card) =
      L.card * qBinom p (n - 1) (k - 1) := by
  classical
  calc ∑ S ∈ rankSubgroups p n k, (by classical exact (L.filter (fun ℓ ↦ ℓ ≤ S)).card)
      = ∑ S ∈ rankSubgroups p n k, ∑ ℓ ∈ L, (if ℓ ≤ S then 1 else 0) := by
          refine Finset.sum_congr rfl fun S _ ↦ ?_
          rw [Finset.card_filter]
    _ = ∑ ℓ ∈ L, ∑ S ∈ rankSubgroups p n k, (if ℓ ≤ S then 1 else 0) := Finset.sum_comm
    _ = ∑ ℓ ∈ L, ((rankSubgroups p n k).filter (fun S ↦ ℓ ≤ S)).card := by
          refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
          rw [Finset.card_filter]
    _ = ∑ _ℓ ∈ L, qBinom p (n - 1) (k - 1) := by
          refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
          have hdim : Module.finrank (ZMod p) ℓ = 1 := hL ℓ hℓ
          have heq :
              (rankSubgroups p n k).filter (fun S ↦ ℓ ≤ S) =
                Finset.univ.filter (fun S : Submodule (ZMod p) (Fin n → ZMod p) ↦
                  ℓ ≤ S ∧ S ≤ ⊤ ∧
                    Module.finrank (ZMod p) S = Module.finrank (ZMod p) ℓ + (k - 1)) := by
            ext S
            simp only [Finset.mem_filter, mem_rankSubgroups_iff, Finset.mem_univ, true_and,
              le_top, hdim, Nat.add_sub_of_le hk, and_comm]
          rw [heq, Submodule.card_le_and_le_and_finrank_eq (u := ℓ) (a := ⊤) le_top (k - 1),
            ZMod.card, finrank_top, Module.finrank_fin_fun, hdim]
    _ = L.card * qBinom p (n - 1) (k - 1) := by
          rw [Finset.sum_const, smul_eq_mul]

end DoubleCounting

section IntersectionCounting

/-- Exact count of rank-$k$ subgroups of $\mathbb{F}_p^n$ having prescribed intersection
$S \sqcap S_1 = U$ with a fixed subspace $S_1 \ge U$: when $\dim U \le k$, the count equals
$\binom{n - \dim S_1}{k - \dim U}_p \, p^{(\dim S_1 - \dim U)(k - \dim U)}$. -/
theorem card_rankSubgroups_inf_eq {p n k : ℕ} [Fact p.Prime]
    {S₁ U : Submodule (ZMod p) (Fin n → ZMod p)} (hUS : U ≤ S₁)
    (hUk : Module.finrank (ZMod p) U ≤ k) :
    (by classical exact ((rankSubgroups p n k).filter (fun S ↦ S ⊓ S₁ = U)).card) =
      qBinom p (n - Module.finrank (ZMod p) S₁) (k - Module.finrank (ZMod p) U) *
        p ^ ((Module.finrank (ZMod p) S₁ - Module.finrank (ZMod p) U) *
          (k - Module.finrank (ZMod p) U)) := by
  classical
  have heq :
      (by classical exact (rankSubgroups p n k).filter (fun S ↦ S ⊓ S₁ = U)) =
        Finset.univ.filter (fun S : Submodule (ZMod p) (Fin n → ZMod p) ↦
          Module.finrank (ZMod p) S =
            Module.finrank (ZMod p) U + (k - Module.finrank (ZMod p) U) ∧ S ⊓ S₁ = U) := by
    ext S
    simp only [Finset.mem_filter, mem_rankSubgroups_iff, Finset.mem_univ, true_and,
      Nat.add_sub_of_le hUk]
  rw [heq, Submodule.card_finrank_eq_add_and_inf_eq S₁ U hUS (k - Module.finrank (ZMod p) U),
    ZMod.card, Module.finrank_fin_fun]

/-- Exponential lower bound on the number of rank-$k$ subgroups of $\mathbb{F}_p^n$ having
prescribed intersection $S \sqcap S_1 = U$ with a fixed subspace $S_1 \ge U$: assuming
$\dim U \le k \le n$ and $\dim S_1 - \dim U \le n - k$, at least $p^{(k - \dim U)(n - k)}$
rank-$k$ subgroups satisfy $S \sqcap S_1 = U$. -/
theorem card_rankSubgroups_inf_eq_ge {p n k : ℕ} [Fact p.Prime]
    {S₁ U : Submodule (ZMod p) (Fin n → ZMod p)} (hUS : U ≤ S₁)
    (hUk : Module.finrank (ZMod p) U ≤ k) (hkn : k ≤ n)
    (hdiff : Module.finrank (ZMod p) S₁ - Module.finrank (ZMod p) U ≤ n - k) :
    p ^ ((k - Module.finrank (ZMod p) U) * (n - k)) ≤
      (by classical exact ((rankSubgroups p n k).filter (fun S ↦ S ⊓ S₁ = U)).card) := by
  rw [card_rankSubgroups_inf_eq hUS hUk]
  set x := Module.finrank (ZMod p) U
  set y := Module.finrank (ZMod p) S₁
  have hxy : x ≤ y := Submodule.finrank_mono hUS
  have hyn : y ≤ n := by
    simpa [Module.finrank_fin_fun] using Submodule.finrank_le S₁
  have hd : k - x ≤ n - y := by omega
  have hq : p ^ ((k - x) * (n - y - (k - x))) ≤ qBinom p (n - y) (k - x) := by
    have hreal : (p : ℝ) ^ ((k - x) * (n - y - (k - x))) ≤ ((qBinom p (n - y) (k - x) : ℕ) : ℝ) :=
      natCast_pow_mul_sub_le_qBinom (Fact.out : p.Prime).two_le hd
    exact_mod_cast hreal
  have hexp : (k - x) * (n - y - (k - x)) + (y - x) * (k - x) = (k - x) * (n - k) := by
    rw [mul_comm (y - x) (k - x), ← mul_add]
    congr 1
    omega
  calc p ^ ((k - x) * (n - k))
      = p ^ ((k - x) * (n - y - (k - x)) + (y - x) * (k - x)) := by rw [hexp]
    _ = p ^ ((k - x) * (n - y - (k - x))) * p ^ ((y - x) * (k - x)) := pow_add _ _ _
    _ ≤ qBinom p (n - y) (k - x) * p ^ ((y - x) * (k - x)) := Nat.mul_le_mul_right _ hq

end IntersectionCounting

section Witnesses

/-- Concrete witness over $\mathbb{F}_2^4$: there are $35$ two-dimensional subspaces
(rank-$2$ subgroups) of $\mathbb{F}_2^4$. -/
theorem card_rankSubgroups_two_four_two : (rankSubgroups 2 4 2).card = 35 := by
  rw [card_rankSubgroups_eq_qBinom]
  exact qBinom_two_four_two

/-- Concrete witness over $\mathbb{F}_2^4$: every nonzero vector $e \in \mathbb{F}_2^4$ belongs to
exactly $7$ two-dimensional subspaces (rank-$2$ subgroups) of $\mathbb{F}_2^4$. -/
theorem card_rankSubgroupsContaining_two_four_two {e : Fin 4 → ZMod 2} (he : e ≠ 0) :
    (rankSubgroupsContaining 2 4 2 e).card = 7 := by
  rw [card_rankSubgroupsContaining_eq_qBinom (by decide : 1 ≤ 2) he]
  exact qBinom_two_three_one

end Witnesses

end Papers.arxiv_1907_07367
