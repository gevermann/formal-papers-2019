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

public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_1907_07367.CharReduction
public import Papers.arxiv_1907_07367.Preliminaries
public import Papers.arxiv_1907_07367.SubgroupCounting

import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomialBounds
import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Classical Lower Bounds for Generalized Simon's Problem

This module formalizes all classical lower bounds in Section 3 of Ye, Huang, Li, and Wang,
*Query complexity of generalized Simon's problem* (`arXiv:1907.07367v6`), under standard Lean
axioms, building on the characteristic-function decision tree reduction
`Papers.arxiv_1907_07367.CharReduction`:
1. The $\Omega(\sqrt{p^{n - k}})$ randomized (and deterministic) lower bound via reduction to the
   characteristic-function promise problem and Aaronson's relational adversary method
   `PaperLib.QueryComplexity.FinRandDTree.relAdversary_queryBound_ge`
   (`Papers.arxiv_1907_07367.lemma_lower1_ran`).
2. The $\Omega(k)$ randomized (and deterministic) lower bound via Yao-style counting of rank-$k$
   subgroups consistent with a $q$-query execution trace
   (`Papers.arxiv_1907_07367.lemma_lower2_ran`,
   `Papers.arxiv_1907_07367.lemma_lower2_ran_ge`).
3. The combined randomized and deterministic lower bounds
   $\Omega(\max\{k, \sqrt{p^{n - k}}\})$ (`Papers.arxiv_1907_07367.th_lower_rand`,
   `Papers.arxiv_1907_07367.th_lower_det`).
4. The stronger nonadaptive deterministic lower bound
   $\Omega(\max\{k, \sqrt{k \cdot p^{n - k}}\})$ via difference-set double-counting using
   `Papers.arxiv_1907_07367.claim_numjoin1` (`Papers.arxiv_1907_07367.th_lower_non`,
   `Papers.arxiv_1907_07367.th_lower_non_pow`).
5. Joint non-vacuity checks on `Papers.arxiv_1907_07367.exhaustiveNonadaptiveAlg`, exact
   disagreement-weight identities, and the counterexample witness for the counting step in the
   proof of .

## Main results

- `Papers.arxiv_1907_07367.lemma_lower1_ran`: for prime $p$, $1 \le k < n$, $q \in \mathbb{N}$,
  $\varepsilon \in \mathbb{R}$, and any finite codomain $X$ with $p^{n - k} \le |X|$, every
  randomized algorithm solving $\mathsf{GSP}(p, n, k)$ with error at most $\varepsilon$ and
  worst-case query bound $q$ satisfies $\frac{1 - 2\varepsilon}{2} p^{n - k} \le q(q - 1)/2$.
- `Papers.arxiv_1907_07367.lemma_lower2_ran`, `Papers.arxiv_1907_07367.lemma_lower2_ran_ge`:
  under $k \le n$ and $p^{n - k} \le |X|$, every randomized $\mathsf{GSP}(p, n, k)$ solver with
  worst-case query bound $q$ and error at most $\varepsilon$ satisfies
  $p^{(k - q)(n - k)} (1 - \varepsilon) \le 1$, so when $k < n$ and $\varepsilon < 1 - 1/p$, we
  have $k \le q$.
- `Papers.arxiv_1907_07367.th_lower_rand`, `Papers.arxiv_1907_07367.th_lower_det`: combined
  $\Omega(\max\{k, \sqrt{p^{n - k}}\})$ randomized ($\varepsilon < 1/2$) and deterministic query
  complexity lower bounds.
- `Papers.arxiv_1907_07367.th_lower_non`, `Papers.arxiv_1907_07367.th_lower_non_pow`: every
  nonadaptive deterministic algorithm solving $\mathsf{GSP}(p, n, k)$ over a codomain $X$ with
  $p^{n - k} \le |X|$ makes at least
  $\max\{k, \sqrt{k(p^n - 1) / (p^{k+1} - 1)}\}$ queries (hence at least
  $\max\{k, \sqrt{k \cdot p^{n - k} / p}\}$).
- `Papers.arxiv_1907_07367.lower_bounds_example1_nonvacuous`,
  `Papers.arxiv_1907_07367.relDisagreeWeight_charFunc_zero`,
  `Papers.arxiv_1907_07367.relDisagreeWeight_charFunc_mem`,
  `Papers.arxiv_1907_07367.relDisagreeWeight_charFunc_notMem`,
  `Papers.arxiv_1907_07367.erratum_lemma_lower2_ran_witness`: intended-domain non-vacuity check,
  exact disagreement-weight formulas, and a concrete counterexample witness for the counting step
  in .

## Source correspondence

- `GSP_new.tex` (`arXiv:1907.07367v6`):
  -  (`GSP_new.tex:212-215`): `Papers.arxiv_1907_07367.th_lower_rand`,
    `Papers.arxiv_1907_07367.th_lower_det`.
  -  (`GSP_new.tex:218-221`, `625-640`):
    `Papers.arxiv_1907_07367.th_lower_non`, `Papers.arxiv_1907_07367.th_lower_non_pow`.
  -  (`GSP_new.tex:493-581`):
    `Papers.arxiv_1907_07367.lemma_lower1_ran`.
  -  (`GSP_new.tex:586-603`):
    `Papers.arxiv_1907_07367.lemma_lower2_ran`,
    `Papers.arxiv_1907_07367.lemma_lower2_ran_ge`,
    `Papers.arxiv_1907_07367.erratum_lemma_lower2_ran_witness`.
  -  (`GSP_new.tex:609-620`, proved in
    `Papers.arxiv_1907_07367.SubgroupCounting`): applied in
    `Papers.arxiv_1907_07367.th_lower_non`.

## Formalization notes

- In `arXiv:1907.07367v6` (`GSP_new.tex:493-581`),  is proved via a
  Simon-style collision argument; `Papers.arxiv_1907_07367.lemma_lower1_ran` establishes the
  same $\Omega(\sqrt{p^{n - k}})$ lower bound via the characteristic-function reduction
  (`Papers.arxiv_1907_07367.CharReduction`) and Aaronson's relational adversary method
  (`PaperLib.QueryComplexity.FinRandDTree.relAdversary_queryBound_ge`).
- In the proof of  (`GSP_new.tex:594-595`, `arXiv:1907.07367v6`):
  - The displayed product writes the last exponent as $y + (k - x + 1)$ instead of
    $y + (k - x - 1)$.
  - More substantially, when $y = \dim S_1$ satisfies $y + (k - x - 1) \ge n$ (equivalently
    $y - x > n - k$), the counting bound claiming at least $p^{(k - x)(n - k)}$ rank-$k$
    subgroups $S'$ with $S' \sqcap S_1 = S_2$ fails. At $(p, n, k) = (3, 7, 6)$ with
    $Q = \{0, e_0, e_1\}$ ($|Q| = 3 = k/2$) and $S = \{v \mid v_0 = v_1\}$, all standing and local
    assumptions hold with $S_2 = \bot$ ($x = 0$) and $S_1 = \mathrm{span}\{e_0, e_1\}$ ($y = 2$),
    yet $p^n - p^{y + k - x - 1} = 0$, $y + (k - x + 1) = 9 > 7 = n$, and zero rank-$6$
    subgroups satisfy $S' \sqcap S_1 = S_2$
    (`Papers.arxiv_1907_07367.erratum_lemma_lower2_ran_witness`).
    `Papers.arxiv_1907_07367.lemma_lower2_ran` avoids this gap by partitioning directly over
    $(tr, S \sqcap S_1(tr))$ on nonempty fibers, where $y - x \le n - k$ holds automatically.
-/

public section

namespace Papers.arxiv_1907_07367

open PaperLib.QueryComplexity

section RelationalAdversaryLowerBound

variable {p n k : ℕ} [Fact p.Prime]

private lemma card_filter_mem_rankSubgroups_eq (hk : 1 ≤ k) {x : Fin n → ZMod p} (hx : x ≠ 0) :
    (by
      classical
      exact (Finset.univ.filter fun u : {S : Submodule (ZMod p) (Fin n → ZMod p) //
        S ∈ rankSubgroups p n k} ↦ x ∈ u.1).card) =
      qBinom p (n - 1) (k - 1) := by
  classical
  rw [← card_rankSubgroupsContaining_eq_qBinom hk hx]
  refine Finset.card_bij (fun u _ ↦ u.1) ?_ ?_ ?_
  · intro u hu
    rw [Finset.mem_filter] at hu
    exact mem_rankSubgroupsContaining_iff.mpr ⟨mem_rankSubgroups_iff.mp u.2, hu.2⟩
  · intro _ _ _ _ heq
    exact Subtype.ext heq
  · intro S hS
    rw [mem_rankSubgroupsContaining_iff] at hS
    exact ⟨⟨S, mem_rankSubgroups_iff.mpr hS.1⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS.2⟩, rfl⟩

/-- Exact subgroup relational adversary lower bound for randomized (and hence deterministic)
algorithms solving $\mathsf{GSP}(p, n, k)$ (`GSP_new.tex:493-581`, ):
assuming $p$ is prime, $1 \le k < n$, and $|X| \ge p^{n - k}$, any randomized decision tree solving
$\mathsf{GSP}(p, n, k)$ with error at most $\varepsilon < 1/2$ and worst-case query bound $q$
satisfies $\frac{1 - 2\varepsilon}{2} p^{n - k} \le q(q - 1)/2$, hence
$q = \Omega(\sqrt{p^{n - k}})$. -/
theorem lemma_lower1_ran {X : Type*} [Fintype X]
    (hk : 1 ≤ k) (hkn : k < n) (hX : p ^ (n - k) ≤ Fintype.card X)
    {R : FinRandDTree (Fin n → ZMod p) X (Submodule (ZMod p) (Fin n → ZMod p))}
    {ε : ℝ} {q : ℕ} (hsolve : SolvesGSPRand p n k X R ε)
    (hq : R.HasQueryBoundOn (HasGSPPromise p n k) q) :
    ((1 - 2 * ε) / 2) * (p : ℝ) ^ (n - k) ≤ ((q * (q - 1) / 2 : ℕ) : ℝ) := by
  classical
  let ι := {S : Submodule (ZMod p) (Fin n → ZMod p) // S ∈ rankSubgroups p n k}
  let F : ι → ((Fin n → ZMod p) → Bool) := fun S ↦ charFunc S.1
  let P : ι → Submodule (ZMod p) (Fin n → ZMod p) := fun S ↦ S.1
  let Rmat : ι → ι → ℝ := fun S₁ S₂ ↦ if S₁ = S₂ then 0 else 1
  let PermSet := Fin (Fintype.card X) ≃ X
  have _ : Nonempty PermSet := ⟨(Fintype.equivFin X).symm⟩
  let eqvSeed := finProdFinEquiv (m := R.numSeeds) (n := Fintype.card PermSet)
  let πEquiv : Fin (Fintype.card PermSet) ≃ PermSet := (Fintype.equivFin PermSet).symm
  let Alg' : FinRandDTree (Fin n → ZMod p) Bool
      (Submodule (ZMod p) (Fin n → ZMod p)) :=
    { numSeeds := R.numSeeds * Fintype.card PermSet
      weights := fun s ↦
        let p := eqvSeed.symm s
        R.weights p.1 * (Fintype.card PermSet : ℝ)⁻¹
      isProb := by
        refine ⟨fun s ↦ mul_nonneg (R.isProb.nonneg _) (inv_nonneg.mpr (Nat.cast_nonneg _)), ?_⟩
        rw [← Equiv.sum_comp eqvSeed, Fintype.sum_prod_type]
        simp_rw [Equiv.symm_apply_apply, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul]
        have hne_z : (Fintype.card PermSet : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := PermSet))
        simp [hne_z, R.isProb.sum_eq_one]
      tree := fun s ↦
        let p := eqvSeed.symm s
        compileTreeToChar (πEquiv p.2) (R.tree p.1) [] }
  have hnonneg : ∀ y z, 0 ≤ Rmat y z := fun y z ↦ by
    dsimp [Rmat]; split_ifs <;> norm_num
  have hsymm : ∀ y z, Rmat y z = Rmat z y := fun y z ↦ by
    dsimp [Rmat]
    by_cases h : y = z <;> simp [h, eq_comm]
  have hzero : ∀ y z, P y = P z → Rmat y z = 0 := fun y z hP ↦ by
    have heq : y = z := Subtype.ext hP
    dsimp [Rmat]; simp [heq]
  have hcard_univ : Fintype.card ι = qBinom p n k := by
    rw [Fintype.card_coe, card_rankSubgroups_eq_qBinom]
  have hrow_eq : ∀ y : ι, relRowWeight Rmat y = ((qBinom p n k : ℕ) : ℝ) - 1 := by
    intro y
    rw [relRowWeight_eq_sum]
    have hsum : (∑ z : ι, Rmat y z) = ∑ z ∈ Finset.univ.erase y, (1 : ℝ) := by
      rw [← Finset.add_sum_erase Finset.univ (fun z ↦ Rmat y z) (Finset.mem_univ y)]
      have h0 : Rmat y y = 0 := by simp [Rmat]
      rw [h0, zero_add]
      refine Finset.sum_congr rfl fun z hz ↦ ?_
      have hne : y ≠ z := Ne.symm (Finset.mem_erase.mp hz).1
      simp [Rmat, hne]
    rw [hsum, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ y),
      Finset.card_univ, hcard_univ, nsmul_eq_mul, mul_one]
    have hq_pos : 1 ≤ qBinom p n k := Nat.qBinom_pos p (Nat.le_of_lt hkn)
    rw [Nat.cast_sub hq_pos, Nat.cast_one]
  have htot : 0 < relTotalWeight Rmat := by
    rw [relTotalWeight_eq_sum]
    simp_rw [hrow_eq]
    have hge2 : 2 ≤ qBinom p n k := by
      have h2 := two_mul_qBinom_pred_lt (Fact.out : p.Prime).two_le hk hkn
      have hpos := Nat.qBinom_pos p (by omega : k - 1 ≤ n - 1)
      omega
    have hterm_pos : (0 : ℝ) < ((qBinom p n k : ℕ) : ℝ) - 1 := by
      have : (2 : ℝ) ≤ ((qBinom p n k : ℕ) : ℝ) := by exact_mod_cast hge2
      linarith
    have hne : (Finset.univ : Finset ι).Nonempty := by
      rw [← Finset.card_pos, Finset.card_univ, hcard_univ]
      exact Nat.qBinom_pos p (Nat.le_of_lt hkn)
    exact Finset.sum_pos (fun _ _ ↦ hterm_pos) hne
  have hcond : ∀ y z x, 0 < Rmat y z → F y x ≠ F z x →
      (p : ℝ) ^ (n - k) ≤ max (relRatio F Rmat y x) (relRatio F Rmat z x) := by
    intro y z x hR hFne
    have hx_ne : x ≠ 0 := by
      intro hx0; subst hx0
      simp only [F, charFunc_zero, ne_eq, not_true_eq_false] at hFne
    have hdis_le : ∀ w : ι, F w x = false →
        relDisagreeWeight F Rmat w x ≤ ((qBinom p (n - 1) (k - 1) : ℕ) : ℝ) := by
      intro w hfw
      rw [relDisagreeWeight_eq_sum_ite]
      have hle : (∑ u : ι, if F w x ≠ F u x then Rmat w u else 0) ≤
          ∑ u : ι, if x ∈ u.1 then (1 : ℝ) else 0 := by
        refine Finset.sum_le_sum fun u _ ↦ ?_
        by_cases hwu : F w x ≠ F u x
        · have hfu : F u x = true := by
            cases h1 : F u x
            · exfalso; exact hwu (hfw.trans h1.symm)
            · rfl
          have hxu : x ∈ u.1 := charFunc_eq_true_iff.mp hfu
          simp only [↓reduceIte, hxu]
          dsimp [Rmat]; split_ifs <;> norm_num
        · simp only [hwu, ↓reduceIte]
          split_ifs <;> norm_num
      have hcnt : (∑ u : ι, if x ∈ u.1 then (1 : ℝ) else 0) =
          ((qBinom p (n - 1) (k - 1) : ℕ) : ℝ) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        congr 1
        exact card_filter_mem_rankSubgroups_eq hk hx_ne
      exact hle.trans (le_of_eq hcnt)
    rcases hyf : F y x
    · have hdis_pos : 0 < relDisagreeWeight F Rmat y x :=
        relDisagreeWeight_pos_of_pos_of_ne hnonneg hR hFne
      refine le_trans ?_ (le_max_left _ _)
      rw [relRatio_eq_div, hrow_eq]
      exact (pow_sub_le_qBinom_sub_one_div p hk hkn).trans
        (div_le_div_of_nonneg_left
          (sub_nonneg.mpr (by exact_mod_cast Nat.qBinom_pos p (Nat.le_of_lt hkn)))
          hdis_pos (hdis_le y hyf))
    · have hzf : F z x = false := by
        cases hz : F z x
        · rfl
        · exfalso; exact hFne (hyf.trans hz.symm)
      have hRzy : 0 < Rmat z y := by rwa [hsymm z y]
      have hdis_pos : 0 < relDisagreeWeight F Rmat z x :=
        relDisagreeWeight_pos_of_pos_of_ne hnonneg hRzy hFne.symm
      refine le_trans ?_ (le_max_right _ _)
      rw [relRatio_eq_div, hrow_eq]
      exact (pow_sub_le_qBinom_sub_one_div p hk hkn).trans
        (div_le_div_of_nonneg_left
          (sub_nonneg.mpr (by exact_mod_cast Nat.qBinom_pos p (Nat.le_of_lt hkn)))
          hdis_pos (hdis_le z hzf))
  have hε_alg' : ∀ y : ι, Alg'.errorProb (F y) (P y) ≤ ε := by
    intro y
    have hS : Module.finrank (ZMod p) y.1 = k := mem_rankSubgroups_iff.mp y.2
    let SigSet := ((Fin n → ZMod p) ⧸ y.1) ↪ X
    have hcard_sig : Fintype.card SigSet = Nat.descFactorial (Fintype.card X) (p ^ (n - k)) := by
      rw [Fintype.card_embedding_eq, card_quotient_eq, hS]
    have hsig_pos : (0 : ℝ) < (Fintype.card SigSet : ℝ) := by
      rw [hcard_sig]
      exact_mod_cast Nat.descFactorial_pos.mpr hX
    have hpi_pos : (0 : ℝ) < (Fintype.card PermSet : ℝ) := by
      exact_mod_cast Fintype.card_pos (α := PermSet)
    have havg :
        Alg'.errorProb (F y) (P y) =
          (Fintype.card SigSet : ℝ)⁻¹ *
            ∑ σ : SigSet, R.errorProb (fun x ↦ σ (Submodule.Quotient.mk x)) y.1 := by
      rw [FinRandDTree.errorProb_eq_sum_ite]
      rw [← Equiv.sum_comp eqvSeed, Fintype.sum_prod_type]
      simp_rw [Alg', Equiv.symm_apply_apply]
      have hswap :
          (∑ s : Fin R.numSeeds, ∑ j : Fin (Fintype.card PermSet),
              R.weights s * (Fintype.card PermSet : ℝ)⁻¹ *
                if (compileTreeToChar (πEquiv j) (R.tree s) []).eval (F y) = P y
                then (0 : ℝ) else 1) =
            ∑ s : Fin R.numSeeds, R.weights s *
              ((Fintype.card PermSet : ℝ)⁻¹ *
                (((Finset.univ.filter fun π : PermSet ↦
                    (compileTreeToChar π (R.tree s) []).eval (charFunc y.1) ≠ y.1).card : ℕ) :
                  ℝ)) := by
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [Finset.sum_congr rfl (fun j _ ↦ mul_assoc (R.weights s) _ _), ← Finset.mul_sum,
          ← Finset.mul_sum]
        congr 2
        rw [← Equiv.sum_comp πEquiv.symm]
        simp_rw [Equiv.apply_symm_apply, Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun π _ ↦ ?_
        by_cases h : (compileTreeToChar π (R.tree s) []).eval (charFunc y.1) = y.1 <;>
          simp [F, P, h]
      have hrhs_eq :
          (Fintype.card SigSet : ℝ)⁻¹ *
            ∑ σ : SigSet, R.errorProb (fun x ↦ σ (Submodule.Quotient.mk x)) y.1 =
          ∑ s : Fin R.numSeeds, R.weights s *
            ((Fintype.card SigSet : ℝ)⁻¹ *
              (((Finset.univ.filter fun σ : SigSet ↦
                  (R.tree s).eval (fun x ↦ σ (Submodule.Quotient.mk x)) ≠ y.1).card : ℕ) : ℝ)) := by
        simp_rw [FinRandDTree.errorProb_eq_sum_ite, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        have hperm_sum :
            (∑ σ : SigSet, (Fintype.card SigSet : ℝ)⁻¹ *
                (R.weights s * if (R.tree s).eval (fun x ↦ σ (Submodule.Quotient.mk x)) = y.1
                  then (0 : ℝ) else 1)) =
              R.weights s * ((Fintype.card SigSet : ℝ)⁻¹ *
                (((Finset.univ.filter fun σ : SigSet ↦
                  (R.tree s).eval (fun x ↦ σ (Submodule.Quotient.mk x)) ≠ y.1).card : ℕ) : ℝ)) := by
          have hmul_comm :
              (∑ σ : SigSet, (Fintype.card SigSet : ℝ)⁻¹ *
                  (R.weights s * if (R.tree s).eval (fun x ↦ σ (Submodule.Quotient.mk x)) = y.1
                    then (0 : ℝ) else 1)) =
                ((Fintype.card SigSet : ℝ)⁻¹ * R.weights s) *
                  ∑ σ : SigSet, if (R.tree s).eval (fun x ↦ σ (Submodule.Quotient.mk x)) = y.1
                    then (0 : ℝ) else 1 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun σ _ ↦ ?_
            ring
          rw [hmul_comm, Finset.card_filter, Nat.cast_sum]
          have hind :
              (∑ σ : SigSet,
                  if (R.tree s).eval (fun x ↦ σ (Submodule.Quotient.mk x)) = y.1
                  then (0 : ℝ) else 1) =
                ∑ σ : SigSet,
                  ((if (R.tree s).eval (fun x ↦ σ (Submodule.Quotient.mk x)) ≠ y.1
                    then (1 : ℕ) else 0 : ℕ) : ℝ) := by
            refine Finset.sum_congr rfl fun σ _ ↦ ?_
            by_cases h : (R.tree s).eval (fun x ↦ σ (Submodule.Quotient.mk x)) = y.1 <;> simp [h]
          rw [hind]
          ring
        exact hperm_sum
      rw [hswap, hrhs_eq]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      congr 1
      have hbridge' :
          Nat.factorial (Fintype.card X - p ^ (n - k)) *
              (Finset.univ.filter fun σ : SigSet ↦
                (R.tree s).eval (fun x ↦ σ (Submodule.Quotient.mk x)) ≠ y.1).card =
            (Finset.univ.filter fun π : PermSet ↦
              (compileTreeToChar π (R.tree s) []).eval (charFunc y.1) ≠ y.1).card := by
        simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype] using
          compileTreeToChar_error_card_eq hX hS (R.tree s)
      have hbridge_r :
          ((Nat.factorial (Fintype.card X - p ^ (n - k)) : ℕ) : ℝ) *
              (((Finset.univ.filter fun σ : SigSet ↦
                (R.tree s).eval (fun x ↦ σ (Submodule.Quotient.mk x)) ≠ y.1).card : ℕ) : ℝ) =
            (((Finset.univ.filter fun π : PermSet ↦
              (compileTreeToChar π (R.tree s) []).eval (charFunc y.1) ≠ y.1).card : ℕ) : ℝ) := by
        exact_mod_cast hbridge'
      have hcard_perm : Fintype.card PermSet = Nat.factorial (Fintype.card X) := by
        let eP : PermSet ≃ Equiv.Perm X :=
          Equiv.equivCongr (Fintype.equivFin X).symm (Equiv.refl X)
        rw [Fintype.card_congr eP, Fintype.card_perm]
      have hratio :
          ((Nat.factorial (Fintype.card X - p ^ (n - k)) : ℕ) : ℝ) * (Fintype.card SigSet : ℝ) =
            (Fintype.card PermSet : ℝ) := by
        rw [hcard_perm, hcard_sig]
        have hnat : Nat.factorial (Fintype.card X - p ^ (n - k)) *
            Nat.descFactorial (Fintype.card X) (p ^ (n - k)) = Nat.factorial (Fintype.card X) := by
          have h1 := Nat.descFactorial_mul_descFactorial
            (k := p ^ (n - k)) (m := Fintype.card X) (n := Fintype.card X) hX
          rwa [Nat.descFactorial_self, Nat.descFactorial_self] at h1
        exact_mod_cast hnat
      rw [inv_mul_eq_div, inv_mul_eq_div, div_eq_div_iff hpi_pos.ne' hsig_pos.ne', ← hbridge_r,
        ← hratio]
      ring
    rw [havg, inv_mul_le_iff₀ hsig_pos, mul_comm]
    calc ∑ σ : SigSet, R.errorProb (fun x ↦ σ (Submodule.Quotient.mk x)) y.1
        ≤ ∑ _σ : SigSet, ε := Finset.sum_le_sum fun σ _ ↦
            hsolve y.1 _ (isGSPFunction_comp_mkQ hS σ)
      _ = ε * (Fintype.card SigSet : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  have hq_alg' : Alg'.HasQueryBoundOn (fun x ↦ ∃ y, x = F y) (q * (q - 1) / 2) := by
    rw [FinRandDTree.hasQueryBoundOn_iff]
    rintro s x ⟨y, rfl⟩
    have hS : Module.finrank (ZMod p) y.1 = k := mem_rankSubgroups_iff.mp y.2
    obtain ⟨f, hf, _, hcost_f⟩ :=
      compileTreeToChar_exists_cost_le (πEquiv (eqvSeed.symm s).2) hX
        (R.tree (eqvSeed.symm s).1) hS
    have hle_q : (R.tree (eqvSeed.symm s).1).cost f ≤ q :=
      hq.cost_le (eqvSeed.symm s).1 ⟨y.1, hf⟩
    have hmul_le : (R.tree (eqvSeed.symm s).1).cost f *
        ((R.tree (eqvSeed.symm s).1).cost f - 1) ≤ q * (q - 1) :=
      Nat.mul_le_mul hle_q (Nat.sub_le_sub_right hle_q 1)
    have hdiv_le := Nat.div_le_div_right (c := 2) hmul_le
    dsimp only [Alg']
    exact hcost_f.trans hdiv_le
  exact Alg'.relAdversary_queryBound_ge F P Rmat hnonneg hsymm hzero
    (pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _) hcond htot hε_alg' hq_alg'

end RelationalAdversaryLowerBound

section TraceLowerBound

variable {p n k : ℕ} [Fact p.Prime]

/-- Execution trace of a deterministic decision tree $T$ on oracle $f$, recording the queried
coordinate and observed answer pairs along the root-to-leaf path. -/
private def dtreeTrace {I A O : Type*} :
    QueryComplexity.DTree I A O → (I → A) → List (I × A)
  | .leaf _, _ => []
  | .node i next, f => (i, f i) :: dtreeTrace (next (f i)) f

private lemma dtreeTrace_length {I A O : Type*} (T : QueryComplexity.DTree I A O) (f : I → A) :
    (dtreeTrace T f).length = T.cost f := by
  induction T with
  | leaf _ => rfl
  | node i next ih =>
    simp only [dtreeTrace, List.length_cons, QueryComplexity.DTree.cost_node, ih (f i),
      Nat.add_comm]

private lemma dtreeTrace_mem_snd {I A O : Type*} {T : QueryComplexity.DTree I A O}
    {f : I → A} {q : I} {a : A} (hmem : (q, a) ∈ dtreeTrace T f) :
    f q = a := by
  induction T with
  | leaf _ => cases hmem
  | node i next ih =>
    rw [dtreeTrace, List.mem_cons] at hmem
    rcases hmem with heq | htail
    · cases heq
      rfl
    · exact ih (f i) htail

private lemma eval_eq_of_dtreeTrace_eq {I A O : Type*} {T : QueryComplexity.DTree I A O}
    {f₁ f₂ : I → A} (h : dtreeTrace T f₁ = dtreeTrace T f₂) :
    T.eval f₁ = T.eval f₂ := by
  induction T with
  | leaf _ => rfl
  | node i next ih =>
    simp only [dtreeTrace, List.cons.injEq, Prod.mk.injEq] at h
    rcases h with ⟨⟨_, hval⟩, htail⟩
    rw [QueryComplexity.DTree.eval_node, QueryComplexity.DTree.eval_node, hval]
    rw [hval] at htail
    exact ih (f₂ i) htail

private lemma dtreeTrace_eq_of_eq_on {I A O : Type*} [DecidableEq I]
    {T : QueryComplexity.DTree I A O} {f₁ f₂ : I → A}
    (h : ∀ q ∈ ((dtreeTrace T f₁).map Prod.fst).toFinset, f₁ q = f₂ q) :
    dtreeTrace T f₁ = dtreeTrace T f₂ := by
  induction T with
  | leaf _ => rfl
  | node i next ih =>
    have hi : f₁ i = f₂ i := h i (by simp [dtreeTrace])
    simp only [dtreeTrace, hi]
    congr 1
    exact ih (f₂ i) fun q hq ↦ h q (by
      simp only [dtreeTrace, List.map_cons, List.toFinset_cons, Finset.mem_insert] at hq ⊢
      exact Or.inr (hi ▸ hq))

/-- Yao-style trace-partition lower bound for $\mathsf{GSP}(p, n, k)$
(`GSP_new.tex:586-603`, ): for prime $p$, $k \le n$, and
$|X| \ge p^{n - k}$, any randomized decision tree solving $\mathsf{GSP}(p, n, k)$ with error at
most $\varepsilon$ and worst-case query bound $q$ satisfies
$p^{(k - q)(n - k)} (1 - \varepsilon) \le 1$. -/
theorem lemma_lower2_ran {X : Type*} [Fintype X]
    (hkn : k ≤ n) (hX : p ^ (n - k) ≤ Fintype.card X)
    {R : FinRandDTree (Fin n → ZMod p) X (Submodule (ZMod p) (Fin n → ZMod p))}
    {ε : ℝ} {q : ℕ} (hsolve : SolvesGSPRand p n k X R ε)
    (hq : R.HasQueryBoundOn (HasGSPPromise p n k) q) :
    (p : ℝ) ^ ((k - q) * (n - k)) * (1 - ε) ≤ 1 := by
  classical
  let ι := {S : Submodule (ZMod p) (Fin n → ZMod p) // S ∈ rankSubgroups p n k}
  let Ω := Σ S : ι, ((Fin n → ZMod p) ⧸ S.1) ↪ X
  let inp : Ω → (Fin n → ZMod p) → X := fun ω x ↦ ω.2 (Submodule.Quotient.mk x)
  have hcard_pos : 0 < Fintype.card Ω := by
    rw [Fintype.card_sigma]
    have hι_pos : (Finset.univ : Finset ι).Nonempty := by
      rw [← Finset.card_pos, Finset.card_univ, Fintype.card_coe, card_rankSubgroups_eq_qBinom]
      exact Nat.qBinom_pos p hkn
    refine Finset.sum_pos (fun S _ ↦ ?_) hι_pos
    have hS : Module.finrank (ZMod p) S.1 = k := mem_rankSubgroups_iff.mp S.2
    rw [Fintype.card_embedding_eq, card_quotient_eq, hS]
    exact Nat.descFactorial_pos.mpr hX
  let queries (tr : List ((Fin n → ZMod p) × X)) : Finset (Fin n → ZMod p) :=
    (tr.map Prod.fst).toFinset
  let spanDiff (tr : List ((Fin n → ZMod p) × X)) : Submodule (ZMod p) (Fin n → ZMod p) :=
    Submodule.span (ZMod p) (diffSet (queries tr) : Set (Fin n → ZMod p))
  have hseed : ∀ s : Fin R.numSeeds,
      p ^ ((k - q) * (n - k)) *
          (Finset.univ.filter (fun ω : Ω ↦ (R.tree s).eval (inp ω) = ω.1.1)).card ≤
        Fintype.card Ω := by
    intro s
    let T := R.tree s
    let Succ : Finset Ω := Finset.univ.filter fun ω : Ω ↦ T.eval (inp ω) = ω.1.1
    let key : Ω → List ((Fin n → ZMod p) × X) × Submodule (ZMod p) (Fin n → ZMod p) :=
      fun ω ↦
        let tr := dtreeTrace T (inp ω)
        (tr, ω.1.1 ⊓ spanDiff tr)
    let Keys : Finset (List ((Fin n → ZMod p) × X) × Submodule (ZMod p) (Fin n → ZMod p)) :=
      Finset.univ.image key
    have hsucc_part : Succ.card = ∑ kv ∈ Keys, (Succ.filter fun ω ↦ key ω = kv).card :=
      Finset.card_eq_sum_card_fiberwise fun ω _ ↦ Finset.mem_image_of_mem key (Finset.mem_univ ω)
    have huniv_part : (Finset.univ : Finset Ω).card =
        ∑ kv ∈ Keys, (Finset.univ.filter fun ω ↦ key ω = kv).card :=
      Finset.card_eq_sum_card_fiberwise fun ω _ ↦ Finset.mem_image_of_mem key (Finset.mem_univ ω)
    change p ^ ((k - q) * (n - k)) * Succ.card ≤ Fintype.card Ω
    rw [hsucc_part, Finset.mul_sum, ← Finset.card_univ (α := Ω), huniv_part]
    refine Finset.sum_le_sum fun kv _ ↦ ?_
    rcases Nat.eq_zero_or_pos (Succ.filter fun ω ↦ key ω = kv).card with hzero | hpos
    · rw [hzero, mul_zero]
      exact Nat.zero_le _
    · obtain ⟨ω₀, hω₀⟩ := Finset.card_pos.mp hpos
      rcases kv with ⟨tr, U⟩
      rw [Finset.mem_filter, Finset.mem_filter] at hω₀
      have hwin₀ : T.eval (inp ω₀) = ω₀.1.1 := hω₀.1.2
      have hkey₀ : key ω₀ = (tr, U) := hω₀.2
      have htr₀ : dtreeTrace T (inp ω₀) = tr := congrArg Prod.fst hkey₀
      have hU₀ : ω₀.1.1 ⊓ spanDiff tr = U := by
        simpa only [key, htr₀] using congrArg Prod.snd hkey₀
      set S₀ : Submodule (ZMod p) (Fin n → ZMod p) := ω₀.1.1
      have hS₀ : Module.finrank (ZMod p) S₀ = k := mem_rankSubgroups_iff.mp ω₀.1.2
      let Q : Finset (Fin n → ZMod p) := queries tr
      let Cand : (S : Submodule (ZMod p) (Fin n → ZMod p)) →
          Finset (((Fin n → ZMod p) ⧸ S) ↪ X) := fun S ↦
        Finset.univ.filter fun σ : ((Fin n → ZMod p) ⧸ S) ↪ X ↦
          ∀ x ∈ Q, σ (Submodule.Quotient.mk x) = inp ω₀ x
      let eC (S : Submodule (ZMod p) (Fin n → ZMod p)) :
          ↥(Cand S) ≃ {σ : ((Fin n → ZMod p) ⧸ S) ↪ X //
            ∀ x ∈ Q, σ (Submodule.Quotient.mk x) = inp ω₀ x} :=
        { toFun := fun ⟨σ, h⟩ ↦ ⟨σ, (Finset.mem_filter.mp h).2⟩
          invFun := fun ⟨σ, h⟩ ↦ ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
          left_inv := fun ⟨_, _⟩ ↦ rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl }
      have hsucc_le : (Succ.filter fun ω ↦ key ω = (tr, U)).card ≤ (Cand S₀).card := by
        have hmem_succ : ∀ ω ∈ Succ.filter (fun ω ↦ key ω = (tr, U)),
            ω.1.1 = S₀ ∧ ∀ x ∈ Q, inp ω x = inp ω₀ x := by
          intro ω hω
          rw [Finset.mem_filter, Finset.mem_filter] at hω
          have htr_ω : dtreeTrace T (inp ω) = tr := congrArg Prod.fst hω.2
          have heval_ω : T.eval (inp ω) = T.eval (inp ω₀) :=
            eval_eq_of_dtreeTrace_eq (htr_ω.trans htr₀.symm)
          have hS_ω : ω.1.1 = S₀ := by
            calc ω.1.1 = T.eval (inp ω) := hω.1.2.symm
              _ = T.eval (inp ω₀) := heval_ω
              _ = S₀ := hwin₀
          refine ⟨hS_ω, fun x hxQ ↦ ?_⟩
          have hx_map : x ∈ tr.map Prod.fst := List.mem_toFinset.mp hxQ
          rw [List.mem_map] at hx_map
          obtain ⟨⟨x', a⟩, hxa_tr, hx_eq⟩ := hx_map
          dsimp only at hx_eq
          subst hx_eq
          have h1 : inp ω x' = a := dtreeTrace_mem_snd (htr_ω.symm ▸ hxa_tr)
          have h2 : inp ω₀ x' = a := dtreeTrace_mem_snd (htr₀.symm ▸ hxa_tr)
          exact h1.trans h2.symm
        let fMap : {ω : Ω // ω ∈ Succ.filter (fun ω ↦ key ω = (tr, U))} →
            {σ : ((Fin n → ZMod p) ⧸ S₀) ↪ X // σ ∈ Cand S₀} := fun ω ↦
          ⟨(Submodule.quotEquivOfEq S₀ ω.1.1.1 (hmem_succ ω.1 ω.2).1.symm).toEquiv.toEmbedding.trans
            ω.1.2, by
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, fun x hxQ ↦ ?_⟩
            simp only [Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
              LinearEquiv.coe_toEquiv, Submodule.quotEquivOfEq_mk]
            exact (hmem_succ ω.1 ω.2).2 x hxQ⟩
        have hinj_map : Function.Injective fMap := by
          rintro ⟨⟨⟨S₁, hm₁⟩, σ₁⟩, h₁⟩ ⟨⟨⟨S₂, hm₂⟩, σ₂⟩, h₂⟩ heq
          have hS₁ : S₁ = S₀ := (hmem_succ _ h₁).1
          have hS₂ : S₂ = S₀ := (hmem_succ _ h₂).1
          have hS₁₂ : S₁ = S₂ := hS₁.trans hS₂.symm
          subst hS₁₂
          have hsub_eq := congrArg Subtype.val heq
          have hσ₁₂ : σ₁ = σ₂ := by
            ext q
            induction q using Quotient.inductionOn with
            | h x =>
              have hfun := DFunLike.congr_fun hsub_eq (Submodule.Quotient.mk (p := S₀) x)
              change σ₁ (Submodule.Quotient.mk x) = σ₂ (Submodule.Quotient.mk x)
              simpa only [fMap, Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
                LinearEquiv.coe_toEquiv, Submodule.quotEquivOfEq_mk] using hfun
          subst hσ₁₂
          rfl
        have hle_f := Fintype.card_le_of_injective fMap hinj_map
        simpa only [Fintype.card_coe] using hle_f
      have hcons₀ : ∀ x ∈ Q, ∀ y ∈ Q, inp ω₀ x = inp ω₀ y ↔ x - y ∈ S₀ :=
        fun x _ y _ ↦ (isGSPFunction_comp_mkQ hS₀ ω₀.2).eq_iff x y
      have hcard_cand₀ : (Cand S₀).card =
          Nat.descFactorial (Fintype.card X - (Q.image (inp ω₀)).card)
            (p ^ (n - k) - (Q.image (inp ω₀)).card) := by
        rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card, Nat.card_congr (eC S₀)]
        exact card_quotient_embedding_agree_on hS₀ Q (inp ω₀) hcons₀
      let Goodι : Finset ι := Finset.univ.filter fun S : ι ↦ S.1 ⊓ spanDiff tr = U
      let GoodS : Finset (Submodule (ZMod p) (Fin n → ZMod p)) :=
        (rankSubgroups p n k).filter fun S ↦ S ⊓ spanDiff tr = U
      have hcard_good : Goodι.card = GoodS.card := by
        refine Finset.card_bij (fun S _ ↦ S.1) ?_ ?_ ?_
        · intro S hS
          rw [Finset.mem_filter] at hS ⊢
          exact ⟨S.2, hS.2⟩
        · intro S₁ _ S₂ _ heq
          exact Subtype.ext heq
        · intro S hS
          rw [Finset.mem_filter] at hS
          exact ⟨⟨S, hS.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS.2⟩, rfl⟩
      have hsub_fib : Goodι.sigma (fun S ↦ Cand S.1) ⊆
          Finset.univ.filter (fun ω : Ω ↦ key ω = (tr, U)) := by
        intro ω hω
        rw [Finset.mem_sigma] at hω
        rcases hω with ⟨hS_good, hσ_cand⟩
        rw [Finset.mem_filter] at hS_good hσ_cand ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        have htr_ω : dtreeTrace T (inp ω) = tr := by
          rw [← htr₀]
          refine (dtreeTrace_eq_of_eq_on ?_).symm
          intro x hxQ
          have hxQ' : x ∈ Q := by simpa only [Q, queries, htr₀] using hxQ
          exact (hσ_cand.2 x hxQ').symm
        dsimp only [key]
        rw [htr_ω, hS_good.2]
      have hcard_cand_S : ∀ S ∈ Goodι, (Cand S.1).card = (Cand S₀).card := by
        intro S hS_good
        rw [Finset.mem_filter] at hS_good
        have hS_rk : Module.finrank (ZMod p) S.1 = k := mem_rankSubgroups_iff.mp S.2
        have hcons_S : ∀ x ∈ Q, ∀ y ∈ Q, inp ω₀ x = inp ω₀ y ↔ x - y ∈ S.1 := by
          intro x hx y hy
          rw [hcons₀ x hx y hy]
          have hxy_span : x - y ∈ spanDiff tr :=
            Submodule.subset_span (Finset.mem_coe.mpr (mem_diffSet_iff.mpr ⟨x, hx, y, hy, rfl⟩))
          constructor
          · intro hmem
            have hmemU : x - y ∈ U := hU₀ ▸ ⟨hmem, hxy_span⟩
            have hmemS : x - y ∈ S.1 ⊓ spanDiff tr := hS_good.2.symm ▸ hmemU
            exact hmemS.1
          · intro hmem
            have hmemU : x - y ∈ U := hS_good.2 ▸ ⟨hmem, hxy_span⟩
            have hmemS₀ : x - y ∈ S₀ ⊓ spanDiff tr := hU₀.symm ▸ hmemU
            exact hmemS₀.1
        rw [← Fintype.card_coe (Cand S.1), ← Nat.card_eq_fintype_card, Nat.card_congr (eC S.1),
          card_quotient_embedding_agree_on hS_rk Q (inp ω₀) hcons_S, hcard_cand₀]
      have hfib_ge : GoodS.card * (Cand S₀).card ≤
          (Finset.univ.filter fun ω : Ω ↦ key ω = (tr, U)).card := by
        calc GoodS.card * (Cand S₀).card
            = Goodι.card * (Cand S₀).card := by rw [hcard_good]
          _ = ∑ _S ∈ Goodι, (Cand S₀).card := by rw [Finset.sum_const, smul_eq_mul]
          _ = ∑ S ∈ Goodι, (Cand S.1).card := Finset.sum_congr rfl fun S hS ↦
              (hcard_cand_S S hS).symm
          _ = (Goodι.sigma (fun S ↦ Cand S.1)).card := (Finset.card_sigma _ _).symm
          _ ≤ (Finset.univ.filter fun ω : Ω ↦ key ω = (tr, U)).card :=
              Finset.card_le_card hsub_fib
      have hUS_le : U ≤ spanDiff tr := hU₀ ▸ inf_le_right
      have hUk_le : Module.finrank (ZMod p) U ≤ k :=
        (Submodule.finrank_mono (hU₀ ▸ inf_le_left)).trans hS₀.le
      have hdiff_le :
          Module.finrank (ZMod p) (spanDiff tr) - Module.finrank (ZMod p) U ≤ n - k := by
        have hsum := Submodule.finrank_sup_add_finrank_inf_eq S₀ (spanDiff tr)
        have hsup_le : Module.finrank (ZMod p) ↥(S₀ ⊔ spanDiff tr) ≤ n := by
          simpa only [Module.finrank_fin_fun] using Submodule.finrank_le (S₀ ⊔ spanDiff tr)
        rw [hS₀, hU₀] at hsum
        omega
      have hU_le_q : Module.finrank (ZMod p) U ≤ q := by
        have htr_le : tr.length ≤ q := by
          rw [← htr₀, dtreeTrace_length]
          exact hq.cost_le s ⟨S₀, isGSPFunction_comp_mkQ hS₀ ω₀.2⟩
        have hQ_le : Q.card ≤ tr.length := by
          calc Q.card = (tr.map Prod.fst).toFinset.card := rfl
            _ ≤ (tr.map Prod.fst).length := List.toFinset_card_le _
            _ = tr.length := List.length_map _
        calc Module.finrank (ZMod p) U
            ≤ Module.finrank (ZMod p) (spanDiff tr) := Submodule.finrank_mono hUS_le
          _ ≤ Q.card - 1 := finrank_span_diffSet_le Q
          _ ≤ Q.card := Nat.sub_le Q.card 1
          _ ≤ tr.length := hQ_le
          _ ≤ q := htr_le
      have hexp_le : (k - q) * (n - k) ≤ (k - Module.finrank (ZMod p) U) * (n - k) :=
        Nat.mul_le_mul_right _ (Nat.sub_le_sub_left hU_le_q k)
      have hgood_ge : p ^ ((k - q) * (n - k)) ≤ GoodS.card := by
        calc p ^ ((k - q) * (n - k))
            ≤ p ^ ((k - Module.finrank (ZMod p) U) * (n - k)) :=
              Nat.pow_le_pow_right (Fact.out : p.Prime).one_le hexp_le
          _ ≤ GoodS.card := card_rankSubgroups_inf_eq_ge hUS_le hUk_le hkn hdiff_le
      calc p ^ ((k - q) * (n - k)) * (Succ.filter fun ω ↦ key ω = (tr, U)).card
          ≤ GoodS.card * (Cand S₀).card := Nat.mul_le_mul hgood_ge hsucc_le
        _ ≤ (Finset.univ.filter fun ω ↦ key ω = (tr, U)).card := hfib_ge
  have havg_succ :
      (Fintype.card Ω : ℝ) * (1 - ε) ≤
        ∑ s : Fin R.numSeeds, R.weights s *
          (((Finset.univ.filter (fun ω : Ω ↦ (R.tree s).eval (inp ω) = ω.1.1)).card : ℕ) : ℝ) := by
    have hpt : ∀ ω : Ω, 1 - ε ≤ R.successProb (inp ω) ω.1.1 := fun ω ↦ by
      have hε_ω := hsolve ω.1.1 (inp ω)
        (isGSPFunction_comp_mkQ (mem_rankSubgroups_iff.mp ω.1.2) ω.2)
      linarith [R.errorProb_add_successProb_eq_one (inp ω) ω.1.1]
    calc (Fintype.card Ω : ℝ) * (1 - ε)
        = ∑ _ω : Ω, (1 - ε) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ ∑ ω : Ω, R.successProb (inp ω) ω.1.1 := Finset.sum_le_sum fun ω _ ↦ hpt ω
      _ = ∑ ω : Ω, ∑ s : Fin R.numSeeds,
            R.weights s * if (R.tree s).eval (inp ω) = ω.1.1 then 1 else 0 := by
          refine Finset.sum_congr rfl fun ω _ ↦ ?_
          exact R.successProb_eq_sum_ite (inp ω) ω.1.1
      _ = ∑ s : Fin R.numSeeds, ∑ ω : Ω,
            R.weights s * if (R.tree s).eval (inp ω) = ω.1.1 then 1 else 0 := Finset.sum_comm
      _ = ∑ s : Fin R.numSeeds, R.weights s *
            (((Finset.univ.filter (fun ω : Ω ↦ (R.tree s).eval (inp ω) = ω.1.1)).card : ℕ) :
              ℝ) := by
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [← Finset.mul_sum, Finset.card_filter, Nat.cast_sum]
          refine congrArg (R.weights s * ·) (Finset.sum_congr rfl fun ω _ ↦ ?_)
          split_ifs <;> simp
  have hpow_nonneg : (0 : ℝ) ≤ (p : ℝ) ^ ((k - q) * (n - k)) := by positivity
  have hbound :
      (p : ℝ) ^ ((k - q) * (n - k)) * ((Fintype.card Ω : ℝ) * (1 - ε)) ≤
        (Fintype.card Ω : ℝ) := by
    calc (p : ℝ) ^ ((k - q) * (n - k)) * ((Fintype.card Ω : ℝ) * (1 - ε))
        ≤ (p : ℝ) ^ ((k - q) * (n - k)) *
            ∑ s : Fin R.numSeeds, R.weights s *
              (((Finset.univ.filter (fun ω : Ω ↦ (R.tree s).eval (inp ω) = ω.1.1)).card : ℕ) :
                ℝ) := mul_le_mul_of_nonneg_left havg_succ hpow_nonneg
      _ = ∑ s : Fin R.numSeeds, R.weights s *
            ((p : ℝ) ^ ((k - q) * (n - k)) *
              (((Finset.univ.filter (fun ω : Ω ↦ (R.tree s).eval (inp ω) = ω.1.1)).card : ℕ) :
                ℝ)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          ring
      _ ≤ ∑ s : Fin R.numSeeds, R.weights s * (Fintype.card Ω : ℝ) := by
          refine Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left ?_ (R.isProb.nonneg s)
          exact_mod_cast hseed s
      _ = (∑ s : Fin R.numSeeds, R.weights s) * (Fintype.card Ω : ℝ) := (Finset.sum_mul _ _ _).symm
      _ = (Fintype.card Ω : ℝ) := by rw [R.isProb.sum_eq_one, one_mul]
  have hcard_pos_r : (0 : ℝ) < (Fintype.card Ω : ℝ) := by exact_mod_cast hcard_pos
  have hmul_le : ((p : ℝ) ^ ((k - q) * (n - k)) * (1 - ε)) * (Fintype.card Ω : ℝ) ≤
      1 * (Fintype.card Ω : ℝ) := by
    nlinarith [hbound]
  exact le_of_mul_le_mul_right hmul_le hcard_pos_r

/-- Consequence of `Papers.arxiv_1907_07367.lemma_lower2_ran`: when $k < n$ and
$|X| \ge p^{n - k}$, any randomized algorithm solving $\mathsf{GSP}(p, n, k)$ with error
$\varepsilon < 1 - 1/p$ and worst-case query bound $q$ must satisfy $k \le q$. -/
theorem lemma_lower2_ran_ge {X : Type*} [Fintype X]
    (hkn : k < n) (hX : p ^ (n - k) ≤ Fintype.card X)
    {R : FinRandDTree (Fin n → ZMod p) X (Submodule (ZMod p) (Fin n → ZMod p))}
    {ε : ℝ} {q : ℕ} (hsolve : SolvesGSPRand p n k X R ε)
    (hq : R.HasQueryBoundOn (HasGSPPromise p n k) q)
    (hε : ε < 1 - (p : ℝ)⁻¹) :
    k ≤ q := by
  by_contra! hqk
  have hbound := lemma_lower2_ran (Nat.le_of_lt hkn) hX hsolve hq
  have hexp_pos : 1 ≤ (k - q) * (n - k) :=
    Nat.mul_pos (Nat.sub_pos_of_lt hqk) (Nat.sub_pos_of_lt hkn)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_le
  have hpow_ge : (p : ℝ) ≤ (p : ℝ) ^ ((k - q) * (n - k)) := by
    calc (p : ℝ) = (p : ℝ) ^ 1 := (pow_one (p : ℝ)).symm
      _ ≤ (p : ℝ) ^ ((k - q) * (n - k)) := pow_le_pow_right₀ hp_ge1 hexp_pos
  have hε_pos : 0 < 1 - ε := by
    have : 0 ≤ (p : ℝ)⁻¹ := inv_nonneg.mpr hp_pos.le
    linarith
  have hmul : (p : ℝ) * (1 - ε) ≤ 1 :=
    (mul_le_mul_of_nonneg_right hpow_ge hε_pos.le).trans hbound
  have hinv : 1 - ε ≤ (p : ℝ)⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hp_pos]
    linarith
  linarith

end TraceLowerBound

section CombinedAndNonadaptiveLowerBounds

variable {p n k : ℕ} [Fact p.Prime]

/-- Combined classical randomized query complexity lower bound (`GSP_new.tex:212-215`,
): for prime $p$, $1 \le k < n$, and $|X| \ge p^{n - k}$, any randomized decision
tree solving $\mathsf{GSP}(p, n, k)$ with error $\varepsilon < 1/2$ and worst-case query bound $q$
satisfies $\max\{k, \sqrt{1 - 2\varepsilon}\sqrt{p^{n - k}}\} \le q$. -/
theorem th_lower_rand {X : Type*} [Fintype X]
    (hk : 1 ≤ k) (hkn : k < n) (hX : p ^ (n - k) ≤ Fintype.card X)
    {R : FinRandDTree (Fin n → ZMod p) X (Submodule (ZMod p) (Fin n → ZMod p))}
    {ε : ℝ} {q : ℕ} (hsolve : SolvesGSPRand p n k X R ε)
    (hq : R.HasQueryBoundOn (HasGSPPromise p n k) q) (hε : ε < 1 / 2) :
    max (k : ℝ) (Real.sqrt (1 - 2 * ε) * Real.sqrt ((p : ℝ) ^ (n - k))) ≤ (q : ℝ) := by
  have h1 := lemma_lower1_ran hk hkn hX hsolve hq
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hinv_le : (p : ℝ)⁻¹ ≤ 1 / 2 := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) hp2
  have h2 : k ≤ q := lemma_lower2_ran_ge hkn hX hsolve hq (by linarith)
  have hnat_sq : 2 * (q * (q - 1) / 2) ≤ q * q := by
    calc 2 * (q * (q - 1) / 2)
        ≤ q * (q - 1) := Nat.mul_div_le _ 2
      _ ≤ q * q := Nat.mul_le_mul_left q (Nat.sub_le q 1)
  have hreal_sq : ((q * (q - 1) / 2 : ℕ) : ℝ) ≤ (q : ℝ) ^ 2 / 2 := by
    have hcast : (2 : ℝ) * ((q * (q - 1) / 2 : ℕ) : ℝ) ≤ (q : ℝ) * (q : ℝ) := by
      exact_mod_cast hnat_sq
    linarith [sq (q : ℝ)]
  have hsq : (1 - 2 * ε) * (p : ℝ) ^ (n - k) ≤ (q : ℝ) ^ 2 := by linarith
  have hsqrt : Real.sqrt ((1 - 2 * ε) * (p : ℝ) ^ (n - k)) ≤ (q : ℝ) := by
    calc Real.sqrt ((1 - 2 * ε) * (p : ℝ) ^ (n - k))
        ≤ Real.sqrt ((q : ℝ) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = (q : ℝ) := Real.sqrt_sq (Nat.cast_nonneg q)
  rw [Real.sqrt_mul (by linarith)] at hsqrt
  exact max_le (Nat.cast_le.mpr h2) hsqrt

/-- Combined classical deterministic query complexity lower bound (`GSP_new.tex:212-215`,
): for prime $p$, $1 \le k < n$, and $|X| \ge p^{n - k}$, any deterministic
decision tree solving $\mathsf{GSP}(p, n, k)$ with worst-case query bound $q$ satisfies
$\max\{k, \sqrt{p^{n - k}}\} \le q$. -/
theorem th_lower_det {X : Type*} [Fintype X]
    (hk : 1 ≤ k) (hkn : k < n) (hX : p ^ (n - k) ≤ Fintype.card X)
    {T : QueryComplexity.DTree (Fin n → ZMod p) X (Submodule (ZMod p) (Fin n → ZMod p))}
    {q : ℕ} (hsolve : SolvesGSPDet p n k X T)
    (hq : ∀ f, HasGSPPromise p n k f → T.cost f ≤ q) :
    max (k : ℝ) (Real.sqrt ((p : ℝ) ^ (n - k))) ≤ (q : ℝ) := by
  have hrand : (FinRandDTree.ofDTree T).HasQueryBoundOn (HasGSPPromise p n k) q :=
    FinRandDTree.hasQueryBoundOn_iff.mpr fun _ f hf ↦ by
      rw [FinRandDTree.ofDTree_tree]
      exact hq f hf
  have h := th_lower_rand hk hkn hX hsolve.solvesGSPRand hrand (by norm_num : (0 : ℝ) < 1 / 2)
  simpa only [mul_zero, sub_zero, Real.sqrt_one, one_mul] using h

/-- Nonadaptive deterministic query complexity lower bound (`GSP_new.tex:218-221`, `625-640`,
): for prime $p$, $1 \le k < n$, and $|X| \ge p^{n - k}$, every nonadaptive
deterministic algorithm solving $\mathsf{GSP}(p, n, k)$ makes at least
$\max\left\{k, \sqrt{\frac{k(p^n - 1)}{p^{k+1} - 1}}\right\}$ queries. -/
theorem th_lower_non {X : Type*} [Fintype X]
    (hk : 1 ≤ k) (hkn : k < n) (hX : p ^ (n - k) ≤ Fintype.card X)
    {alg : NonadaptiveAlg (Fin n → ZMod p) X (Submodule (ZMod p) (Fin n → ZMod p))}
    (halg : SolvesGSPNonadaptive p n k X alg) :
    max (k : ℝ) (Real.sqrt ((k : ℝ) * ((p : ℝ) ^ n - 1) / ((p : ℝ) ^ (k + 1) - 1))) ≤
      (alg.queryCount : ℝ) := by
  classical
  have hk_le : (k : ℝ) ≤ (alg.queryCount : ℝ) := by
    have hdet := th_lower_det hk hkn hX halg.solvesGSPDet (q := alg.queryCount)
      fun f _ ↦ by
        rw [NonadaptiveAlg.cost_toDTree, NonadaptiveAlg.queryCount_eq_card]
    exact (le_max_left _ _).trans hdet
  refine max_le hk_le ?_
  by_contra! hlt
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hden_pos : (0 : ℝ) < (p : ℝ) ^ (k + 1) - 1 :=
    sub_pos.mpr (one_lt_pow₀ hp_gt1 (Nat.succ_ne_zero k))
  have hnum_nonneg : 0 ≤ (k : ℝ) * ((p : ℝ) ^ n - 1) :=
    mul_nonneg (Nat.cast_nonneg k) (sub_nonneg.mpr (one_le_pow₀ hp_gt1.le))
  have hrhs_nonneg : 0 ≤ (k : ℝ) * ((p : ℝ) ^ n - 1) / ((p : ℝ) ^ (k + 1) - 1) :=
    div_nonneg hnum_nonneg hden_pos.le
  have hnn : (0 : ℝ) ≤ (alg.queryCount : ℝ) := Nat.cast_nonneg _
  have hsq : (alg.queryCount : ℝ) ^ 2 <
      (k : ℝ) * ((p : ℝ) ^ n - 1) / ((p : ℝ) ^ (k + 1) - 1) := by
    calc (alg.queryCount : ℝ) ^ 2
        < (Real.sqrt ((k : ℝ) * ((p : ℝ) ^ n - 1) / ((p : ℝ) ^ (k + 1) - 1))) ^ 2 :=
          sq_lt_sq' (by linarith) hlt
      _ = (k : ℝ) * ((p : ℝ) ^ n - 1) / ((p : ℝ) ^ (k + 1) - 1) := Real.sq_sqrt hrhs_nonneg
  let D : Finset (Fin n → ZMod p) := (diffSet alg.querySet).erase 0
  have h0 : (0 : Fin n → ZMod p) ∉ D := Finset.notMem_erase 0 _
  have hD_le_nat : D.card ≤ alg.queryCount * alg.queryCount := by
    calc D.card
        ≤ alg.querySet.card * (alg.querySet.card - 1) := card_diffSet_erase_zero_le alg.querySet
      _ ≤ alg.querySet.card * alg.querySet.card := Nat.mul_le_mul_left _ (Nat.sub_le _ 1)
      _ = alg.queryCount * alg.queryCount := by rw [NonadaptiveAlg.queryCount_eq_card]
  have hD_lt : (D.card : ℝ) < (k : ℝ) * ((p : ℝ) ^ n - 1) / ((p : ℝ) ^ (k + 1) - 1) := by
    have hD_sq : (D.card : ℝ) ≤ (alg.queryCount : ℝ) ^ 2 := by
      have : (D.card : ℝ) ≤ (alg.queryCount : ℝ) * (alg.queryCount : ℝ) := by
        exact_mod_cast hD_le_nat
      simpa only [sq] using this
    exact hD_sq.trans_lt hsq
  obtain ⟨S_hat, hS_hat_mem, hS_hat_lt⟩ :=
    claim_numjoin1 (p := p) (n := n) (k := k + 1) (d := k) (by omega) hkn h0 hD_lt
  have hS_hat_rk : Module.finrank (ZMod p) S_hat = k + 1 := mem_rankSubgroups_iff.mp hS_hat_mem
  let D_in : Finset (Fin n → ZMod p) := D.filter (· ∈ S_hat)
  let S_hat' : Submodule (ZMod p) (Fin n → ZMod p) :=
    Submodule.span (ZMod p) (D_in : Set (Fin n → ZMod p))
  have hS'_le : S_hat' ≤ S_hat :=
    Submodule.span_le.mpr fun x hx ↦ (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
  have hS'_lt : Module.finrank (ZMod p) S_hat' < k := by
    have h1 : Module.finrank (ZMod p) S_hat' ≤ D_in.card := by
      calc Module.finrank (ZMod p) S_hat'
          ≤ (D_in : Set (Fin n → ZMod p)).toFinset.card :=
            finrank_span_le_card (D_in : Set (Fin n → ZMod p))
        _ = D_in.card := by simp
    exact h1.trans_lt (by simpa only [D_in, Finset.filter_congr_decidable] using hS_hat_lt)
  set r := Module.finrank (ZMod p) S_hat'
  let cands : Finset (Submodule (ZMod p) (Fin n → ZMod p)) :=
    Finset.univ.filter fun S ↦ S_hat' ≤ S ∧ S ≤ S_hat ∧ Module.finrank (ZMod p) S = k
  have hcands_card : cands.card = qBinom p (k + 1 - r) (k - r) := by
    have heq : cands = Finset.univ.filter fun S : Submodule (ZMod p) (Fin n → ZMod p) ↦
        S_hat' ≤ S ∧ S ≤ S_hat ∧ Module.finrank (ZMod p) S = r + (k - r) := by
      ext S
      simp only [cands, Finset.mem_filter, Finset.mem_univ, true_and, Nat.add_sub_of_le hS'_lt.le]
    rw [heq, Submodule.card_le_and_le_and_finrank_eq hS'_le (k - r), ZMod.card, hS_hat_rk]
  have hcands_ge2 : 2 ≤ cands.card := by
    have hkr_le : k - r ≤ k + 1 - r := by omega
    have hq_real : (p : ℝ) ^ ((k - r) * (k + 1 - r - (k - r))) ≤
        ((qBinom p (k + 1 - r) (k - r) : ℕ) : ℝ) :=
      natCast_pow_mul_sub_le_qBinom (Fact.out : p.Prime).two_le hkr_le
    have hq_nat : p ^ ((k - r) * (k + 1 - r - (k - r))) ≤ qBinom p (k + 1 - r) (k - r) := by
      exact_mod_cast hq_real
    have hexp_ge1 : 1 ≤ (k - r) * (k + 1 - r - (k - r)) := by
      have : k + 1 - r - (k - r) = 1 := by omega
      rw [this, mul_one]
      omega
    calc 2 ≤ p := (Fact.out : p.Prime).two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ ((k - r) * (k + 1 - r - (k - r))) :=
          Nat.pow_le_pow_right (Fact.out : p.Prime).one_le hexp_ge1
      _ ≤ qBinom p (k + 1 - r) (k - r) := hq_nat
      _ = cands.card := hcands_card.symm
  obtain ⟨S₁, hS₁_mem, S₂, hS₂_mem, hS_ne⟩ := Finset.one_lt_card.mp (by omega : 1 < cands.card)
  rw [Finset.mem_filter] at hS₁_mem hS₂_mem
  rcases hS₁_mem with ⟨_, hS'_le₁, hS₁_le_hat, hS₁_rk⟩
  rcases hS₂_mem with ⟨_, hS'_le₂, hS₂_le_hat, hS₂_rk⟩
  obtain ⟨f₁, hf₁⟩ := (exists_isGSPFunction_iff (X := X) hS₁_rk).mpr hX
  have hcons : ∀ x ∈ alg.querySet, ∀ y ∈ alg.querySet, f₁ x = f₁ y ↔ x - y ∈ S₂ := by
    intro x hx y hy
    rw [hf₁.eq_iff x y]
    by_cases hxy0 : x - y = 0
    · simp only [hxy0, Submodule.zero_mem]
    · have hxyD : x - y ∈ D :=
        Finset.mem_erase.mpr ⟨hxy0, mem_diffSet_iff.mpr ⟨x, hx, y, hy, rfl⟩⟩
      constructor
      · intro hmem₁
        exact hS'_le₂ (Submodule.subset_span (Finset.mem_coe.mpr
          (Finset.mem_filter.mpr ⟨hxyD, hS₁_le_hat hmem₁⟩)))
      · intro hmem₂
        exact hS'_le₁ (Submodule.subset_span (Finset.mem_coe.mpr
          (Finset.mem_filter.mpr ⟨hxyD, hS₂_le_hat hmem₂⟩)))
  obtain ⟨f₂, hf₂, hagree⟩ := exists_isGSPFunction_of_eq_on hX hS₂_rk alg.querySet f₁ hcons
  have heval_eq : alg.eval f₁ = alg.eval f₂ :=
    alg.eval_eq_of_eqOn fun x hx ↦ (hagree x hx).symm
  have hcontra : S₁ = S₂ := by
    calc S₁ = alg.eval f₁ := (halg S₁ f₁ hf₁).symm
      _ = alg.eval f₂ := heval_eq
      _ = S₂ := halg S₂ f₂ hf₂
  exact hS_ne hcontra

/-- Asymptotic form of `Papers.arxiv_1907_07367.th_lower_non` (`GSP_new.tex:218-221`,
`625-640`, ): for prime $p$, $1 \le k < n$, and $|X| \ge p^{n - k}$, every
nonadaptive deterministic $\mathsf{GSP}(p, n, k)$ solver makes at least
$\max\{k, \sqrt{k \cdot p^{n - k} / p}\}$ queries. -/
theorem th_lower_non_pow {X : Type*} [Fintype X]
    (hk : 1 ≤ k) (hkn : k < n) (hX : p ^ (n - k) ≤ Fintype.card X)
    {alg : NonadaptiveAlg (Fin n → ZMod p) X (Submodule (ZMod p) (Fin n → ZMod p))}
    (halg : SolvesGSPNonadaptive p n k X alg) :
    max (k : ℝ) (Real.sqrt ((k : ℝ) * (p : ℝ) ^ (n - k) / (p : ℝ))) ≤
      (alg.queryCount : ℝ) := by
  have h := th_lower_non hk hkn hX halg
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hden1_pos : (0 : ℝ) < (p : ℝ) ^ (k + 1) - 1 :=
    sub_pos.mpr (one_lt_pow₀ hp_gt1 (Nat.succ_ne_zero k))
  have hratio : (p : ℝ) ^ (n - k) / (p : ℝ) ≤ ((p : ℝ) ^ n - 1) / ((p : ℝ) ^ (k + 1) - 1) := by
    rw [div_le_div_iff₀ hp_pos hden1_pos]
    have hpow_le : (p : ℝ) ≤ (p : ℝ) ^ (n - k) := by
      calc (p : ℝ) = (p : ℝ) ^ 1 := (pow_one (p : ℝ)).symm
        _ ≤ (p : ℝ) ^ (n - k) := pow_le_pow_right₀ hp_gt1.le (by omega)
    have hadd_n : (n - k) + (k + 1) = n + 1 := by omega
    have hmul_lhs : (p : ℝ) ^ (n - k) * ((p : ℝ) ^ (k + 1) - 1) =
        (p : ℝ) ^ (n + 1) - (p : ℝ) ^ (n - k) := by
      rw [mul_sub, mul_one, ← pow_add, hadd_n]
    have hmul_rhs : ((p : ℝ) ^ n - 1) * (p : ℝ) = (p : ℝ) ^ (n + 1) - (p : ℝ) := by
      rw [sub_mul, one_mul, ← pow_succ]
    rw [hmul_lhs, hmul_rhs]
    linarith
  have hmul : (k : ℝ) * (p : ℝ) ^ (n - k) / (p : ℝ) ≤
      (k : ℝ) * ((p : ℝ) ^ n - 1) / ((p : ℝ) ^ (k + 1) - 1) := by
    simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left hratio (Nat.cast_nonneg k)
  exact max_le ((le_max_left _ _).trans h)
    ((Real.sqrt_le_sqrt hmul).trans ((le_max_right _ _).trans h))

end CombinedAndNonadaptiveLowerBounds

section WitnessesAndErrata

/-- Intended-domain joint non-vacuity witness for `th_lower_rand`, `th_lower_det`, and
`th_lower_non` on `exhaustiveNonadaptiveAlg 2 4 2 (Fin 4 → ZMod 2)` and the $4$-bit binary
example `example1Subgroup`, `example1Func`. -/
theorem lower_bounds_example1_nonvacuous :
    let alg := exhaustiveNonadaptiveAlg 2 4 2 (Fin 4 → ZMod 2)
    IsGSPFunction 2 4 2 example1Subgroup example1Func ∧
      SolvesGSPNonadaptive 2 4 2 (Fin 4 → ZMod 2) alg ∧
      SolvesGSPDet 2 4 2 (Fin 4 → ZMod 2) alg.toDTree ∧
      SolvesGSPRand 2 4 2 (Fin 4 → ZMod 2) (FinRandDTree.ofDTree alg.toDTree) 0 ∧
      max (2 : ℝ) (Real.sqrt ((2 : ℝ) ^ (4 - 2))) ≤ (alg.queryCount : ℝ) ∧
      max (2 : ℝ) (Real.sqrt ((2 : ℝ) * ((2 : ℝ) ^ 4 - 1) / ((2 : ℝ) ^ (2 + 1) - 1))) ≤
        (alg.queryCount : ℝ) := by
  intro alg
  have hna := solvesGSPNonadaptive_exhaustiveNonadaptiveAlg 2 4 2 (Fin 4 → ZMod 2)
  have hdet := hna.solvesGSPDet
  have hrand := hdet.solvesGSPRand
  have hX : 2 ^ (4 - 2) ≤ Fintype.card (Fin 4 → ZMod 2) := by simp
  refine ⟨isGSPFunction_example1, hna, hdet, hrand, ?_, ?_⟩
  · exact th_lower_det (p := 2) (n := 4) (k := 2) (by decide) (by decide) hX hdet
      fun f _ ↦ by
        rw [NonadaptiveAlg.cost_toDTree, NonadaptiveAlg.queryCount_eq_card]
  · exact th_lower_non (p := 2) (n := 4) (k := 2) (by decide) (by decide) hX hna

/-- Relational adversary disagreement weight at $x = 0$ for characteristic functions: since every
subspace contains $0$, `charFunc` agrees at $0$ across all rank-$k$ subgroups, so the disagreement
weight vanishes. -/
theorem relDisagreeWeight_charFunc_zero {p n k : ℕ} [Fact p.Prime]
    (y : {S : Submodule (ZMod p) (Fin n → ZMod p) // S ∈ rankSubgroups p n k}) :
    let ι := {S : Submodule (ZMod p) (Fin n → ZMod p) // S ∈ rankSubgroups p n k}
    let F : ι → ((Fin n → ZMod p) → Bool) := fun S ↦ charFunc S.1
    let Rmat : ι → ι → ℝ := fun S₁ S₂ ↦ if S₁ = S₂ then 0 else 1
    relDisagreeWeight F Rmat y 0 = 0 := by
  classical
  intro ι F Rmat
  rw [relDisagreeWeight_eq_sum_ite]
  simp only [F, charFunc_zero, ne_eq, not_true_eq_false, ↓reduceIte, Finset.sum_const_zero]

/-- Exact relational adversary disagreement weight at $x \in y \setminus \{0\}$ for characteristic
functions: for prime $p$, $1 \le k$, $x \ne 0$, and $x \in y$, the disagreement weight equals
$T_1 - T_2 = \binom{n}{k}_p - \binom{n-1}{k-1}_p$. -/
theorem relDisagreeWeight_charFunc_mem {p n k : ℕ} [Fact p.Prime] (hk : 1 ≤ k)
    (y : {S : Submodule (ZMod p) (Fin n → ZMod p) // S ∈ rankSubgroups p n k})
    {x : Fin n → ZMod p} (hx0 : x ≠ 0) (hxy : x ∈ y.1) :
    let ι := {S : Submodule (ZMod p) (Fin n → ZMod p) // S ∈ rankSubgroups p n k}
    let F : ι → ((Fin n → ZMod p) → Bool) := fun S ↦ charFunc S.1
    let Rmat : ι → ι → ℝ := fun S₁ S₂ ↦ if S₁ = S₂ then 0 else 1
    relDisagreeWeight F Rmat y x =
      ((qBinom p n k : ℕ) : ℝ) - ((qBinom p (n - 1) (k - 1) : ℕ) : ℝ) := by
  classical
  intro ι F Rmat
  rw [relDisagreeWeight_eq_sum_ite]
  have hcnt_in := card_filter_mem_rankSubgroups_eq hk hx0
  have hterm : ∀ u : ι,
      (if F y x ≠ F u x then Rmat y u else 0) = if x ∉ u.1 then (1 : ℝ) else 0 := by
    intro u
    by_cases hxu : x ∈ u.1
    · have hy_t : F y x = true := charFunc_eq_true_iff.mpr hxy
      have hu_t : F u x = true := charFunc_eq_true_iff.mpr hxu
      simp [hy_t, hu_t, hxu]
    · have hy_t : F y x = true := charFunc_eq_true_iff.mpr hxy
      have hu_f : F u x = false := charFunc_eq_false_iff.mpr hxu
      have hne : y ≠ u := fun heq ↦ hxu (heq ▸ hxy)
      simp [hy_t, hu_f, hxu, Rmat, hne]
  rw [Finset.sum_congr rfl fun u _ ↦ hterm u, ← Finset.sum_filter, Finset.sum_const,
    nsmul_eq_mul, mul_one]
  have hpart : (Finset.univ.filter fun u : ι ↦ x ∉ u.1) =
      Finset.univ \ (Finset.univ.filter fun u : ι ↦ x ∈ u.1) := by
    ext u
    simp
  have hsub_le : (Finset.univ.filter fun u : ι ↦ x ∈ u.1) ⊆ Finset.univ :=
    Finset.filter_subset _ _
  have hsub_nat : (Finset.univ.filter fun u : ι ↦ x ∉ u.1).card =
      qBinom p n k - qBinom p (n - 1) (k - 1) := by
    rw [hpart, Finset.card_sdiff_of_subset hsub_le, Finset.card_univ, Fintype.card_coe,
      card_rankSubgroups_eq_qBinom, hcnt_in]
  have hle_q : qBinom p (n - 1) (k - 1) ≤ qBinom p n k := by
    have hle := Finset.card_le_card hsub_le
    rwa [hcnt_in, Finset.card_univ, Fintype.card_coe, card_rankSubgroups_eq_qBinom] at hle
  rw [hsub_nat, Nat.cast_sub hle_q]

/-- Exact relational adversary disagreement weight at $x \notin y$ for characteristic functions: for
prime $p$, $1 \le k$, and $x \notin y$, the disagreement weight equals
$T_2 = \binom{n-1}{k-1}_p$. -/
theorem relDisagreeWeight_charFunc_notMem {p n k : ℕ} [Fact p.Prime] (hk : 1 ≤ k)
    (y : {S : Submodule (ZMod p) (Fin n → ZMod p) // S ∈ rankSubgroups p n k})
    {x : Fin n → ZMod p} (hxy : x ∉ y.1) :
    let ι := {S : Submodule (ZMod p) (Fin n → ZMod p) // S ∈ rankSubgroups p n k}
    let F : ι → ((Fin n → ZMod p) → Bool) := fun S ↦ charFunc S.1
    let Rmat : ι → ι → ℝ := fun S₁ S₂ ↦ if S₁ = S₂ then 0 else 1
    relDisagreeWeight F Rmat y x = ((qBinom p (n - 1) (k - 1) : ℕ) : ℝ) := by
  classical
  intro ι F Rmat
  have hx0 : x ≠ 0 := fun h ↦ hxy (h ▸ y.1.zero_mem)
  rw [relDisagreeWeight_eq_sum_ite]
  have hcnt_in := card_filter_mem_rankSubgroups_eq hk hx0
  have hterm : ∀ u : ι,
      (if F y x ≠ F u x then Rmat y u else 0) = if x ∈ u.1 then (1 : ℝ) else 0 := by
    intro u
    by_cases hxu : x ∈ u.1
    · have hy_f : F y x = false := charFunc_eq_false_iff.mpr hxy
      have hu_t : F u x = true := charFunc_eq_true_iff.mpr hxu
      have hne : y ≠ u := fun heq ↦ hxy (heq ▸ hxu)
      simp [hy_f, hu_t, hxu, Rmat, hne]
    · have hy_f : F y x = false := charFunc_eq_false_iff.mpr hxy
      have hu_f : F u x = false := charFunc_eq_false_iff.mpr hxu
      simp [hy_f, hu_f, hxu]
  rw [Finset.sum_congr rfl fun u _ ↦ hterm u, ← Finset.sum_filter, Finset.sum_const,
    nsmul_eq_mul, mul_one, hcnt_in]

/-- Concrete counterexample on genuine carriers ($p = 3, n = 7, k = 6$) refuting the counting step
in the proof of  (`GSP_new.tex:594-595`, `arXiv:1907.07367v6`): taking
$Q = \{0, e_0, e_1\}$ ($|Q| = 3 = k/2$) and
$S = \{v \in \mathbb{F}_3^7 \mid v_0 - v_1 = 0\}$ ($\dim S = 6$), all standing and local
assumptions of the proof hold ($S_2 = \langle T_Q \cap S \rangle = \bot$ has $x = 0$,
$S_1 = \langle T_Q \rangle = \mathrm{span}\{e_0, e_1\}$ has $y = 2 \le k/2$), yet
$y + (k - x - 1) = 7 = n$ makes the paper's bound $(p^n - p^{y + k - x - 1}) / (p^k - p^{k-1}) >
p^{n-k}$ become $0 > 3$, the printed last exponent $y + (k - x + 1) = 9 > 7 = n$, and the family
of rank-$6$ subgroups $S'$ satisfying $S' \sqcap S_1 = S_2$ is empty. -/
theorem erratum_lemma_lower2_ran_witness :
    let e₀ : Fin 7 → ZMod 3 := Pi.single 0 1
    let e₁ : Fin 7 → ZMod 3 := Pi.single 1 1
    let Q : Finset (Fin 7 → ZMod 3) := {0, e₀, e₁}
    let φ : (Fin 7 → ZMod 3) →ₗ[ZMod 3] ZMod 3 :=
      { toFun := fun v ↦ v 0 - v 1
        map_add' := fun u v ↦ (sub_add_sub_comm (u 0) (u 1) (v 0) (v 1)).symm
        map_smul' := fun _ _ ↦ (mul_sub _ _ _).symm }
    let S : Submodule (ZMod 3) (Fin 7 → ZMod 3) := LinearMap.ker φ
    let S₁ : Submodule (ZMod 3) (Fin 7 → ZMod 3) :=
      Submodule.span (ZMod 3) (diffSet Q : Set (Fin 7 → ZMod 3))
    let S₂ : Submodule (ZMod 3) (Fin 7 → ZMod 3) :=
      Submodule.span (ZMod 3) ((diffSet Q : Set (Fin 7 → ZMod 3)) ∩ (S : Set (Fin 7 → ZMod 3)))
    Q.card = 3 ∧
      Q.card ≤ 6 / 2 ∧
      S ∈ rankSubgroups 3 7 6 ∧
      S₂ = ⊥ ∧
      Module.finrank (ZMod 3) S₂ = 0 ∧
      Module.finrank (ZMod 3) S₁ = 2 ∧
      Module.finrank (ZMod 3) S₁ ≤ 6 / 2 ∧
      Module.finrank (ZMod 3) S₁ + (6 - Module.finrank (ZMod 3) S₂ - 1) = 7 ∧
      ((3 : ℝ) ^ 7 - (3 : ℝ) ^ (Module.finrank (ZMod 3) S₁ +
          (6 - Module.finrank (ZMod 3) S₂ - 1))) /
        ((3 : ℝ) ^ 6 - (3 : ℝ) ^ (6 - 1)) = 0 ∧
      7 < Module.finrank (ZMod 3) S₁ + (6 - Module.finrank (ZMod 3) S₂ + 1) ∧
      (by classical exact ((rankSubgroups 3 7 6).filter (fun S' ↦ S' ⊓ S₁ = S₂)).card) = 0 := by
  classical
  intro e₀ e₁ Q φ S S₁ S₂
  have he₀0 : e₀ ≠ 0 := by
    intro h
    exact (by decide : (1 : ZMod 3) ≠ 0) (congr_fun h 0)
  have he₁0 : e₁ ≠ 0 := by
    intro h
    exact (by decide : (1 : ZMod 3) ≠ 0) (congr_fun h 1)
  have he₀₁ : e₀ ≠ e₁ := by
    intro h
    exact (by decide : (1 : ZMod 3) ≠ 0) (congr_fun h 0)
  have hQ_card : Q.card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp only [Finset.mem_singleton]
      exact he₀₁
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨he₀0.symm, he₁0.symm⟩
  have hS_rk : Module.finrank (ZMod 3) S = 6 := by
    have hsurj : Function.Surjective φ := fun c ↦
      ⟨c • e₀, by simp [φ, e₀]⟩
    have hnull := LinearMap.finrank_range_add_finrank_ker φ
    have hrange : LinearMap.range φ = ⊤ := LinearMap.range_eq_top.mpr hsurj
    rw [hrange, finrank_top, Module.finrank_fin_fun, Module.finrank_self] at hnull
    change 1 + Module.finrank (ZMod 3) S = 7 at hnull
    omega
  have hS₂_eq : S₂ = ⊥ := by
    rw [eq_bot_iff, Submodule.span_le]
    intro x hx
    simp only [Set.mem_inter_iff, SetLike.mem_coe, mem_diffSet_iff] at hx
    rcases hx with ⟨⟨q₁, hq₁, q₂, hq₂, rfl⟩, hqS⟩
    have hS_iff : ∀ v : Fin 7 → ZMod 3, v ∈ S ↔ v 0 = v 1 := fun v ↦ by
      simp [S, φ, LinearMap.mem_ker, sub_eq_zero]
    rw [hS_iff] at hqS
    simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hq₁ hq₂
    rcases hq₁ with rfl | rfl | rfl <;> rcases hq₂ with rfl | rfl | rfl
    · simp
    · simp [e₀] at hqS
    · simp [e₁] at hqS
    · simp [e₀] at hqS
    · simp
    · exfalso; exact (by decide : (1 : ZMod 3) ≠ -1) (by simpa [e₀, e₁] using hqS)
    · simp [e₁] at hqS
    · exfalso; exact (by decide : (-1 : ZMod 3) ≠ 1) (by simpa [e₀, e₁] using hqS)
    · simp
  have hS₁_eq : S₁ = Submodule.span (ZMod 3) ({e₀, e₁} : Set (Fin 7 → ZMod 3)) := by
    refine le_antisymm ?_ ?_
    · rw [Submodule.span_le]
      intro x hx
      simp only [SetLike.mem_coe, mem_diffSet_iff] at hx
      obtain ⟨q₁, hq₁, q₂, hq₂, rfl⟩ := hx
      have hmemQ : ∀ q ∈ Q, q ∈ Submodule.span (ZMod 3) ({e₀, e₁} : Set (Fin 7 → ZMod 3)) := by
        intro q hq
        simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl
        · exact Submodule.zero_mem _
        · exact Submodule.subset_span (Set.mem_insert _ _)
        · exact Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      exact Submodule.sub_mem _ (hmemQ q₁ hq₁) (hmemQ q₂ hq₂)
    · rw [Submodule.span_le]
      intro x hx
      rcases hx with rfl | rfl
      · exact Submodule.subset_span (Finset.mem_coe.mpr
          (mem_diffSet_iff.mpr ⟨e₀, by simp [Q], 0, by simp [Q], (sub_zero e₀).symm⟩))
      · exact Submodule.subset_span (Finset.mem_coe.mpr
          (mem_diffSet_iff.mpr ⟨e₁, by simp [Q], 0, by simp [Q], (sub_zero e₁).symm⟩))
  have hS₁_rk : Module.finrank (ZMod 3) S₁ = 2 := by
    let v : Fin 2 → (Fin 7 → ZMod 3) := ![e₀, e₁]
    have hli : LinearIndependent (ZMod 3) v := by
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      have h0 := congr_fun hg 0
      have h1 := congr_fun hg 1
      simp only [v, Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, Pi.zero_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, e₀, e₁, Pi.single_apply] at h0 h1
      have hg0 : g 0 = 0 := by simpa using h0
      have hg1 : g 1 = 0 := by simpa using h1
      fin_cases i
      · exact hg0
      · exact hg1
    have hrange : Set.range v = ({e₀, e₁} : Set (Fin 7 → ZMod 3)) := by
      ext z
      simp [v, or_comm]
    rw [hS₁_eq, ← hrange, finrank_span_eq_card hli, Fintype.card_fin]
  have hx_rk : Module.finrank (ZMod 3) S₂ = 0 := by rw [hS₂_eq, finrank_bot]
  have hempty : ((rankSubgroups 3 7 6).filter (fun S' ↦ S' ⊓ S₁ = S₂)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro S' hS' heq
    have hS'_rk : Module.finrank (ZMod 3) S' = 6 := mem_rankSubgroups_iff.mp hS'
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq S' S₁
    have hsup_le : Module.finrank (ZMod 3) ↥(S' ⊔ S₁) ≤ 7 := by
      simpa only [Module.finrank_fin_fun] using Submodule.finrank_le (S' ⊔ S₁)
    rw [hS'_rk, hS₁_rk, heq, hx_rk] at hsum
    omega
  refine ⟨hQ_card, by omega, mem_rankSubgroups_iff.mpr hS_rk, hS₂_eq, hx_rk, hS₁_rk, by omega,
    by rw [hS₁_rk, hx_rk], ?_, by rw [hS₁_rk, hx_rk]; omega, hempty⟩
  rw [hS₁_rk, hx_rk]
  norm_num

end WitnessesAndErrata

end Papers.arxiv_1907_07367
