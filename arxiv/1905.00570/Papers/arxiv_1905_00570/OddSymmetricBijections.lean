module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sherry H. F. Yan, Yao Yu, Hao Zhou, "On
   self-conjugate $(s, s+1,\ldots, s+k)$-core partitions", arXiv:1905.00570,
   https://arxiv.org/abs/1905.00570v1. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1905_00570.SymmetricBijections

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.Pairwise
import Mathlib.Data.List.Sort

/-!
# Odd-Width Symmetric Dyck Path Bijections $\gamma$, $\eta$, and Boundary Bijections

This module formalizes the explicit bijections $\gamma : \mathcal{Q}'(m, k) \simeq
\mathcal{SD}(2m, 2k + 1)$ for $k \le m$ and $\eta : \mathcal{Q}^*(m + 1, k) \simeq
\mathcal{SD}(2m + 1, 2k + 1)$ for $1 \le k \le m + 1$, the $k = 0$ odd-span bijection
$\mathcal{FB}_{-1}(m + 1/2, 1) \simeq \mathcal{SD}(2m + 1, 1)$, the small-span powerset
bijection $\mathcal{SD}(s, K) \simeq \mathcal{P}(\mathrm{Fin}(\lfloor s / 2 \rfloor))$ for
$1 \le K$ and $s < K$, and sharpness counterexamples outside the parameter bounds of $\gamma$ and
$\eta$, in Lean with standard axioms.

## Main declarations

- `Papers.arxiv_1905_00570.gammaEquiv`: explicit bijection $\gamma : \mathcal{Q}'(m, k) \simeq
  \mathcal{SD}(2m, 2k + 1)$ for all $k \le m$ (including $k = 0$).
- `Papers.arxiv_1905_00570.etaEquiv`: explicit bijection $\eta : \mathcal{Q}^*(m + 1, k) \simeq
  \mathcal{SD}(2m + 1, 2k + 1)$ for $1 \le k \le m + 1$.
- `Papers.arxiv_1905_00570.symmDyckKOneOddEquiv`: explicit bijection
  $\mathcal{FB}_{-1}(m + 1/2, 1) \simeq \mathcal{SD}(2m + 1, 1)$ for all $m \ge 0$.
- `Papers.arxiv_1905_00570.symmDyckSmallEquivPowerset`: explicit powerset bijection
  $\mathcal{SD}(s, K) \simeq \mathcal{P}(\mathrm{Fin}(\lfloor s / 2 \rfloor))$ for $1 \le K$ and
  $s < K$.
- `Papers.arxiv_1905_00570.card_qOddSet_one_two`,
  `Papers.arxiv_1905_00570.not_nonempty_gamma_one_two`,
  `Papers.arxiv_1905_00570.card_qOddStarSet_one_zero`,
  `Papers.arxiv_1905_00570.card_symmDyckPath_one_one`,
  `Papers.arxiv_1905_00570.not_nonempty_eta_zero_zero`,
  `Papers.arxiv_1905_00570.isEmpty_qOddStarSet_one_two`,
  `Papers.arxiv_1905_00570.nonempty_symmDyckPath_one_five`,
  `Papers.arxiv_1905_00570.not_nonempty_eta_zero_two`: sharpness counterexamples witnessing the
  exact parameter bounds for $\gamma$ and $\eta$.

## Source correspondence

Source file: `main.tex` (Section 2.2, lines 1246–1322):

- Bijection $\gamma$ (`gammaEquiv`, lines 1248–1273) for $\mathcal{Q}'(m, k) \simeq
  \mathcal{SD}(2m, 2k + 1)$ under $k \le m$.
- Bijection $\eta$ (`etaEquiv`, lines 1296–1321) for $\mathcal{Q}^*(m + 1, k) \simeq
  \mathcal{SD}(2m + 1, 2k + 1)$ under $1 \le k \le m + 1$.

## Formalization Notes

In `arXiv:1905.00570v1`:

1. Theorem  (`\gamma : \mathcal{Q}'(m, k) \to \mathcal{SD}(2m, 2k + 1)`) omits
   the bound $k \le m$: at $(m, k) = (1, 2)$,
   $|\mathcal{Q}'(1, 2)| = 1 < 2 \le |\mathcal{SD}(2, 5)|$ (witnessed by
   `not_nonempty_gamma_one_two`).
2. Theorem  (`\eta : \mathcal{Q}^*(m + 1, k) \to \mathcal{SD}(2m + 1, 2k + 1)`) omits
   both $1 \le k$ and $k \le m + 1$: at $(m, k) = (0, 0)$, $|\mathcal{Q}^*(1, 0)| = 2 \ne 1 =
   |\mathcal{SD}(1, 1)|$ (`not_nonempty_eta_zero_zero`), and at $(m, k) = (0, 2)$,
   $\mathcal{Q}^*(1, 2)$ is empty while $\mathcal{SD}(1, 5)$ is nonempty
   (`not_nonempty_eta_zero_two`).
-/

@[expose] public section

namespace Papers.arxiv_1905_00570

/-! ### Bijection $\gamma : \mathcal{Q}'(m, k) \simeq \mathcal{SD}(2m, 2k + 1)$ ($k \le m$) -/

/-- Helper for case `(iv)` of `gammaToMid`: embeds an `OddBallotPath` from $\mathcal{FB}'_{-1}$
above threshold $k$ into `SymmDyckMid (2 * m) (2 * k + 1)`. -/
def gammaToMidInrAbove (m k : ℕ) (hkm : k ≤ m) (i : Fin k)
    (hle : 2 * k + 1 ≤ 2 * (m - i.1))
    (q' : OddBallotPath (2 * (m - i.1) - (2 * k + 1)) (2 * k + 1)) :
    SymmDyckMid (2 * m) (2 * k + 1) :=
  let e := evenBallotJoinLast (2 * (m - i.1)) (2 * k + 1) (.inr (.inr ⟨⟨hle⟩, q'⟩))
  let c : { c : ℕ // c < 2 * k + 1 ∧ c ≤ 2 * m } := ⟨2 * i.1, by omega, by omega⟩
  ⟨c, 2 * e.1, e.2.castTwoS (by dsimp only [c]; omega)⟩

private theorem gammaToMidInrAbove_cast (m k : ℕ) (hkm : k ≤ m)
    (i : Fin k) (hle : 2 * k + 1 ≤ 2 * (m - i.1))
    (q' : OddBallotPath (2 * (m - i.1) - (2 * k + 1)) (2 * k + 1))
    {i' : Fin k} {hle' : 2 * k + 1 ≤ 2 * (m - i'.1)}
    {q'' : OddBallotPath (2 * (m - i'.1) - (2 * k + 1)) (2 * k + 1)}
    (hi : i' = i) (hf : q''.1 = q'.1) (hs : q''.2.steps = q'.2.steps) :
    gammaToMidInrAbove m k hkm i' hle' q'' = gammaToMidInrAbove m k hkm i hle q' := by
  subst hi
  exact congrArg (gammaToMidInrAbove m k hkm i' hle') (OddBallotPath.ext_steps hf hs)

/-- Forward middle-decomposition map for $\gamma : \mathcal{Q}'(m, k) \to \mathrm{SymmDyckMid}(2m,
2k + 1)$ ($k \le m$). -/
def gammaToMid (m k : ℕ) (hkm : k ≤ m) (x : QOddSet m k) : SymmDyckMid (2 * m) (2 * k + 1) :=
  match x with
  | .inl ⟨i, p⟩ =>
    match freeBallotPrimeZeroEquiv (2 * (m - i.1)) (2 * k + 1) p with
    | .inl ⟨⟨hle⟩, q⟩ =>
      let e := evenBallotJoinLast (2 * (m - i.1)) (2 * k + 1) (.inr (.inl ⟨⟨hle⟩, q⟩))
      let c : { c : ℕ // c < 2 * k + 1 ∧ c ≤ 2 * m } := ⟨2 * i.1, by omega, by omega⟩
      ⟨c, 2 * e.1, e.2.castTwoS (by dsimp only [c]; omega)⟩
    | .inr ⟨l, q⟩ =>
      let e := evenBallotJoinLast (2 * (m - i.1)) (2 * k + 1) (.inl ⟨l, q⟩)
      let c : { c : ℕ // c < 2 * k + 1 ∧ c ≤ 2 * m } := ⟨2 * i.1, by omega, by omega⟩
      ⟨c, 2 * e.1, e.2.castTwoS (by dsimp only [c]; omega)⟩
  | .inr p =>
    match freeBallotPrimeNegOneEquiv (2 * m + 1) (2 * k + 1) p with
    | .inl ⟨_, q⟩ =>
      let c : { c : ℕ // c < 2 * k + 1 ∧ c ≤ 2 * m } := ⟨2 * k, by omega, by omega⟩
      ⟨c, 2 * q.1, q.2.castTwoS (by dsimp only [c]; omega)⟩
    | .inr ⟨l, q⟩ =>
      have hp := l.2.1
      have hl := l.2.2.1
      have h2l := l.2.2.2
      if hle : l.1 ≤ k then
        let c : { c : ℕ // c < 2 * k + 1 ∧ c ≤ 2 * m } := ⟨2 * l.1 - 1, by omega, by omega⟩
        ⟨c, 2 * q.1 + 1, q.2.castTwoS (by dsimp only [c]; omega)⟩
      else
        let i : Fin k := ⟨l.1 - k - 1, by omega⟩
        gammaToMidInrAbove m k hkm i (by dsimp only [i]; omega)
          (q.castTwoS (by dsimp only [i]; omega))

/-- Helper for the non-top even-height branch of `gammaFromMid`. -/
def gammaFromMidNonTop (m k : ℕ) (hkm : k ≤ m) (i : Fin k)
    (qEven' : EvenBallotPath (2 * (m - i.1)) (2 * k + 1)) : QOddSet m k :=
  match evenBallotSplitLastEquiv (2 * (m - i.1)) (2 * k + 1) (by have := i.isLt; omega) qEven' with
  | .inl ⟨l, q'⟩ =>
    Sum.inl ⟨i, (freeBallotPrimeZeroEquiv (2 * (m - i.1)) (2 * k + 1)).symm (.inr ⟨l, q'⟩)⟩
  | .inr (.inl ⟨⟨hle⟩, q'⟩) =>
    Sum.inl ⟨i, (freeBallotPrimeZeroEquiv (2 * (m - i.1)) (2 * k + 1)).symm (.inl ⟨⟨hle⟩, q'⟩)⟩
  | .inr (.inr ⟨⟨hle⟩, q'⟩) =>
    let l : { l : ℕ // 1 ≤ l ∧ l < 2 * k + 1 ∧ 2 * l ≤ 2 * m + 1 } :=
      ⟨k + 1 + i.1, by omega, by have := i.isLt; omega, by have := i.isLt; omega⟩
    Sum.inr ((freeBallotPrimeNegOneEquiv (2 * m + 1) (2 * k + 1)).symm
      (.inr ⟨l, q'.castTwoS (by dsimp only [l]; omega)⟩))

private theorem gammaFromMidNonTop_cast (m k : ℕ) (hkm : k ≤ m)
    (i : Fin k) (e : EvenBallotPath (2 * (m - i.1)) (2 * k + 1))
    {i' : Fin k} {e' : EvenBallotPath (2 * (m - i'.1)) (2 * k + 1)}
    (hi : i' = i) (hf : e'.1 = e.1) (hs : e'.2.steps = e.2.steps) :
    gammaFromMidNonTop m k hkm i' e' = gammaFromMidNonTop m k hkm i e := by
  subst hi
  exact congrArg (gammaFromMidNonTop m k hkm i') (EvenBallotPath.ext_steps hf hs)

/-- Inverse middle-decomposition map for $\gamma : \mathrm{SymmDyckMid}(2m, 2k + 1) \to
\mathcal{Q}'(m, k)$ ($k \le m$). -/
def gammaFromMid (m k : ℕ) (hkm : k ≤ m) (d : SymmDyckMid (2 * m) (2 * k + 1)) : QOddSet m k :=
  let ⟨c, h, q⟩ := d
  have hc_lt := c.2.1
  have hc_le := c.2.2
  match ballotParityEquiv (2 * m - c.1) (2 * k + 1) ⟨h, q⟩ with
  | .inr qOdd =>
    have hodd_c : c.1 % 2 = 1 := by
      have htw := qOdd.2.toFreeBallotPath.twiceLen_eq
      have hht := qOdd.2.toFreeBallotPath.height_eq
      have hm := twiceLen_mod_two_two_mul_add_one qOdd.2.steps
      change twiceLen qOdd.2.steps = 2 * m - c.1 at htw
      change pathHeight qOdd.2.steps = (2 * qOdd.1 + 1 : ℤ) at hht
      omega
    let l : { l : ℕ // 1 ≤ l ∧ l < 2 * k + 1 ∧ 2 * l ≤ 2 * m + 1 } :=
      ⟨(c.1 + 1) / 2, by omega, by omega, by omega⟩
    Sum.inr ((freeBallotPrimeNegOneEquiv (2 * m + 1) (2 * k + 1)).symm
      (.inr ⟨l, qOdd.castTwoS (by dsimp only [l]; omega)⟩))
  | .inl qEven =>
    have hev_c : c.1 % 2 = 0 := by
      have htw := qEven.2.toFreeBallotPath.twiceLen_eq
      have hht := qEven.2.toFreeBallotPath.height_eq
      have hm := twiceLen_mod_two_two_mul_add_one qEven.2.steps
      change twiceLen qEven.2.steps = 2 * m - c.1 at htw
      change pathHeight qEven.2.steps = (2 * qEven.1 : ℤ) at hht
      omega
    if htop : c.1 / 2 = k then
      Sum.inr ((freeBallotPrimeNegOneEquiv (2 * m + 1) (2 * k + 1)).symm
        (.inl ⟨PLift.up (by omega), qEven.castTwoS (by omega)⟩))
    else
      let i : Fin k := ⟨c.1 / 2, by omega⟩
      gammaFromMidNonTop m k hkm i (qEven.castTwoS (by dsimp only [i]; omega))

private theorem gammaFromMid_of_inl {m k t : ℕ} (hkm : k ≤ m)
    (c : { c : ℕ // c < 2 * k + 1 ∧ c ≤ 2 * m }) (hc : c.1 % 2 = 0)
    (ht : t = 2 * m - c.1) (e : EvenBallotPath t (2 * k + 1)) :
    gammaFromMid m k hkm ⟨c, 2 * e.1, e.2.castTwoS ht⟩ =
      if htop : c.1 / 2 = k then
        Sum.inr ((freeBallotPrimeNegOneEquiv (2 * m + 1) (2 * k + 1)).symm
          (.inl ⟨PLift.up (by omega), e.castTwoS (by have := c.2.1; have := c.2.2; omega)⟩))
      else
        let i : Fin k := ⟨c.1 / 2, by have := c.2.1; omega⟩
        gammaFromMidNonTop m k hkm i (e.castTwoS (by
          have := c.2.1; have := c.2.2; dsimp only [i]; omega)) := by
  have hc_lt := c.2.1
  have hc_le := c.2.2
  dsimp only [gammaFromMid]
  rw [ballotParityEquiv_inl_cast ht e]
  dsimp only
  split_ifs with htop
  · apply congrArg Sum.inr
    exact congrArg (freeBallotPrimeNegOneEquiv (2 * m + 1) (2 * k + 1)).symm
      (congrArg Sum.inl (congrArg (Prod.mk (PLift.up _)) (EvenBallotPath.ext_steps rfl rfl)))
  · exact gammaFromMidNonTop_cast m k hkm _ _ rfl rfl rfl

private theorem gammaFromMid_of_inr {m k t : ℕ} (hkm : k ≤ m)
    (c : { c : ℕ // c < 2 * k + 1 ∧ c ≤ 2 * m }) (hc : c.1 % 2 = 1)
    (ht : t = 2 * m - c.1) (e : OddBallotPath t (2 * k + 1)) :
    gammaFromMid m k hkm ⟨c, 2 * e.1 + 1, e.2.castTwoS ht⟩ =
      let l : { l : ℕ // 1 ≤ l ∧ l < 2 * k + 1 ∧ 2 * l ≤ 2 * m + 1 } :=
        ⟨(c.1 + 1) / 2, by omega, by have := c.2.1; omega, by have := c.2.2; omega⟩
      Sum.inr ((freeBallotPrimeNegOneEquiv (2 * m + 1) (2 * k + 1)).symm
        (.inr ⟨l, e.castTwoS (by have := c.2.2; dsimp only [l]; omega)⟩)) := by
  have hc_lt := c.2.1
  have hc_le := c.2.2
  dsimp only [gammaFromMid]
  rw [ballotParityEquiv_inr_cast ht e]
  dsimp only
  apply congrArg Sum.inr
  apply congrArg (freeBallotPrimeNegOneEquiv (2 * m + 1) (2 * k + 1)).symm
  apply congrArg Sum.inr
  exact Sigma.ext rfl (heq_of_eq (OddBallotPath.ext_steps rfl rfl))

private theorem gammaFromMid_gammaToMid_inl (m k : ℕ) (hkm : k ≤ m)
    (i : Fin k) (p : FreeBallotPath' (2 * (m - i.1)) (2 * k + 1) 0) :
    gammaFromMid m k hkm (gammaToMid m k hkm (Sum.inl ⟨i, p⟩)) = Sum.inl ⟨i, p⟩ := by
  dsimp only [gammaToMid]
  cases hfp : freeBallotPrimeZeroEquiv (2 * (m - i.1)) (2 * k + 1) p with
  | inl a =>
    rcases a with ⟨⟨hle⟩, q⟩
    dsimp only
    let c : { c : ℕ // c < 2 * k + 1 ∧ c ≤ 2 * m } := ⟨2 * i.1, by omega, by omega⟩
    rw [gammaFromMid_of_inl hkm c (by dsimp only [c]; omega) (by dsimp only [c]; omega)
      (evenBallotJoinLast (2 * (m - i.1)) (2 * k + 1) (Sum.inr (Sum.inl ⟨⟨hle⟩, q⟩)))]
    have hnot : ¬ c.1 / 2 = k := by dsimp only [c]; omega
    simp only [hnot, ↓reduceDIte]
    rw [gammaFromMidNonTop_cast m k hkm i
      (evenBallotJoinLast (2 * (m - i.1)) (2 * k + 1) (Sum.inr (Sum.inl ⟨⟨hle⟩, q⟩)))]
    · dsimp only [gammaFromMidNonTop]
      rw [show evenBallotJoinLast (2 * (m - i.1)) (2 * k + 1) =
        (evenBallotSplitLastEquiv (2 * (m - i.1)) (2 * k + 1)
          (by have := i.isLt; omega)).symm from rfl,
        Equiv.apply_symm_apply]
      dsimp only
      rw [← hfp, Equiv.symm_apply_apply]
    · exact Fin.ext (by dsimp only [c]; omega)
    · rfl
    · rfl
  | inr b =>
    rcases b with ⟨l, q⟩
    dsimp only
    let c : { c : ℕ // c < 2 * k + 1 ∧ c ≤ 2 * m } := ⟨2 * i.1, by omega, by omega⟩
    rw [gammaFromMid_of_inl hkm c (by dsimp only [c]; omega) (by dsimp only [c]; omega)
      (evenBallotJoinLast (2 * (m - i.1)) (2 * k + 1) (Sum.inl ⟨l, q⟩))]
    have hnot : ¬ c.1 / 2 = k := by dsimp only [c]; omega
    simp only [hnot, ↓reduceDIte]
    rw [gammaFromMidNonTop_cast m k hkm i
      (evenBallotJoinLast (2 * (m - i.1)) (2 * k + 1) (Sum.inl ⟨l, q⟩))]
    · dsimp only [gammaFromMidNonTop]
      rw [show evenBallotJoinLast (2 * (m - i.1)) (2 * k + 1) =
        (evenBallotSplitLastEquiv (2 * (m - i.1)) (2 * k + 1)
          (by have := i.isLt; omega)).symm from rfl,
        Equiv.apply_symm_apply]
      dsimp only
      rw [← hfp, Equiv.symm_apply_apply]
    · exact Fin.ext (by dsimp only [c]; omega)
    · rfl
    · rfl

private theorem gammaFromMid_gammaToMid_inr (m k : ℕ) (hkm : k ≤ m)
    (p : FreeBallotPath' (2 * m + 1) (2 * k + 1) (-1)) :
    gammaFromMid m k hkm (gammaToMid m k hkm (Sum.inr p)) = Sum.inr p := by
  dsimp only [gammaToMid]
  cases hfp : freeBallotPrimeNegOneEquiv (2 * m + 1) (2 * k + 1) p with
  | inl a =>
    rcases a with ⟨⟨hle⟩, q⟩
    dsimp only
    let c : { c : ℕ // c < 2 * k + 1 ∧ c ≤ 2 * m } := ⟨2 * k, by omega, by omega⟩
    rw [gammaFromMid_of_inl hkm c (by dsimp only [c]; omega) (by dsimp only [c]; omega) q]
    have htop : c.1 / 2 = k := by dsimp only [c]; omega
    simp only [htop, ↓reduceDIte]
    have hq : q.castTwoS (by omega) = q := EvenBallotPath.ext_steps rfl rfl
    rw [hq, ← hfp, Equiv.symm_apply_apply]
  | inr b =>
    rcases b with ⟨l, q⟩
    have hp := l.2.1
    have hl := l.2.2.1
    have h2l := l.2.2.2
    dsimp only
    by_cases hle : l.1 ≤ k
    · simp only [hle, ↓reduceDIte]
      let c : { c : ℕ // c < 2 * k + 1 ∧ c ≤ 2 * m } := ⟨2 * l.1 - 1, by omega, by omega⟩
      rw [gammaFromMid_of_inr hkm c (by dsimp only [c]; omega) (by dsimp only [c]; omega) q]
      dsimp only
      let l' : { l : ℕ // 1 ≤ l ∧ l < 2 * k + 1 ∧ 2 * l ≤ 2 * m + 1 } :=
        ⟨(c.1 + 1) / 2, by dsimp only [c]; omega, by dsimp only [c]; omega,
          by dsimp only [c]; omega⟩
      have hl_eq : l' = l := Subtype.ext (by dsimp only [l', c]; omega)
      have hsig :
          (⟨l', q.castTwoS (by dsimp only [l', c]; omega)⟩ :
              Σ l : { l : ℕ // 1 ≤ l ∧ l < 2 * k + 1 ∧ 2 * l ≤ 2 * m + 1 },
                OddBallotPath (2 * m + 1 - 2 * l.1) (2 * k + 1)) = ⟨l, q⟩ :=
        Sigma.ext hl_eq (OddBallotPath.heq_of_steps (by dsimp only [l', c]; omega) rfl rfl)
      rw [hsig, ← hfp, Equiv.symm_apply_apply]
    · simp only [hle, ↓reduceDIte]
      dsimp only [gammaToMidInrAbove]
      set i : Fin k := ⟨l.1 - k - 1, by omega⟩
      set q' : OddBallotPath (2 * (m - i.1) - (2 * k + 1)) (2 * k + 1) :=
        q.castTwoS (by dsimp only [i]; omega)
      let c : { c : ℕ // c < 2 * k + 1 ∧ c ≤ 2 * m } := ⟨2 * i.1, by omega, by omega⟩
      rw [gammaFromMid_of_inl hkm c (by dsimp only [c]; omega) (by dsimp only [c, i]; omega)
        (evenBallotJoinLast (2 * (m - i.1)) (2 * k + 1)
          (Sum.inr (Sum.inr ⟨⟨by dsimp only [i]; omega⟩, q'⟩)))]
      have hnot : ¬ c.1 / 2 = k := by dsimp only [c]; omega
      simp only [hnot, ↓reduceDIte]
      rw [gammaFromMidNonTop_cast m k hkm i
        (evenBallotJoinLast (2 * (m - i.1)) (2 * k + 1)
          (Sum.inr (Sum.inr ⟨⟨by dsimp only [i]; omega⟩, q'⟩)))]
      · dsimp only [gammaFromMidNonTop]
        rw [show evenBallotJoinLast (2 * (m - i.1)) (2 * k + 1) =
          (evenBallotSplitLastEquiv (2 * (m - i.1)) (2 * k + 1)
            (by dsimp only [i]; omega)).symm from rfl,
          Equiv.apply_symm_apply]
        dsimp only
        let l' : { l : ℕ // 1 ≤ l ∧ l < 2 * k + 1 ∧ 2 * l ≤ 2 * m + 1 } :=
          ⟨k + 1 + i.1, by omega, by omega, by dsimp only [i]; omega⟩
        have hl_eq : l' = l := Subtype.ext (by dsimp only [l', i]; omega)
        have hsig :
            (⟨l', q'.castTwoS (by dsimp only [l', i]; omega)⟩ :
                Σ l : { l : ℕ // 1 ≤ l ∧ l < 2 * k + 1 ∧ 2 * l ≤ 2 * m + 1 },
                  OddBallotPath (2 * m + 1 - 2 * l.1) (2 * k + 1)) = ⟨l, q⟩ :=
          Sigma.ext hl_eq (OddBallotPath.heq_of_steps (by dsimp only [l', i]; omega) rfl rfl)
        rw [hsig, ← hfp, Equiv.symm_apply_apply]
      · exact Fin.ext (by dsimp only [c]; omega)
      · rfl
      · rfl

theorem gammaFromMid_gammaToMid (m k : ℕ) (hkm : k ≤ m) (x : QOddSet m k) :
    gammaFromMid m k hkm (gammaToMid m k hkm x) = x := by
  rcases x with ⟨i, p⟩ | p
  · exact gammaFromMid_gammaToMid_inl m k hkm i p
  · exact gammaFromMid_gammaToMid_inr m k hkm p

theorem gammaToMid_gammaFromMid (m k : ℕ) (hkm : k ≤ m)
    (d : SymmDyckMid (2 * m) (2 * k + 1)) :
    gammaToMid m k hkm (gammaFromMid m k hkm d) = d := by
  rcases d with ⟨⟨c, hc_lt, hc_le⟩, h, q⟩
  dsimp only [gammaFromMid]
  cases hbp : ballotParityEquiv (2 * m - c) (2 * k + 1) ⟨h, q⟩ with
  | inr qOdd =>
    obtain ⟨hfst, hsteps⟩ := ballotParityEquiv_eq_inr hbp
    have htw := qOdd.2.toFreeBallotPath.twiceLen_eq
    have hht := qOdd.2.toFreeBallotPath.height_eq
    have hm := twiceLen_mod_two_two_mul_add_one qOdd.2.steps
    have hodd_c : c % 2 = 1 := by
      change twiceLen qOdd.2.steps = 2 * m - c at htw
      change pathHeight qOdd.2.steps = (2 * qOdd.1 + 1 : ℤ) at hht
      omega
    dsimp only [gammaToMid]
    rw [Equiv.apply_symm_apply]
    dsimp only
    have hle : (c + 1) / 2 ≤ k := by omega
    simp only [hle, ↓reduceDIte]
    apply SymmDyckMid.ext (by dsimp only; omega) _ hsteps
    change 2 * qOdd.1 + 1 = h
    exact hfst
  | inl qEven =>
    obtain ⟨hfst, hsteps⟩ := ballotParityEquiv_eq_inl hbp
    have htw := qEven.2.toFreeBallotPath.twiceLen_eq
    have hht := qEven.2.toFreeBallotPath.height_eq
    have hm := twiceLen_mod_two_two_mul_add_one qEven.2.steps
    have hev_c : c % 2 = 0 := by
      change twiceLen qEven.2.steps = 2 * m - c at htw
      change pathHeight qEven.2.steps = (2 * qEven.1 : ℤ) at hht
      omega
    by_cases htop : c / 2 = k
    · simp only [htop, ↓reduceDIte]
      dsimp only [gammaToMid]
      rw [Equiv.apply_symm_apply]
      apply SymmDyckMid.ext (by dsimp only; omega) _ hsteps
      change 2 * qEven.1 = h
      exact hfst
    · simp only [htop, ↓reduceDIte]
      set i : Fin k := ⟨c / 2, by omega⟩
      set qEven' : EvenBallotPath (2 * (m - i.1)) (2 * k + 1) :=
        qEven.castTwoS (by dsimp only [i]; omega)
      dsimp only [gammaFromMidNonTop]
      cases hs : evenBallotSplitLastEquiv (2 * (m - i.1)) (2 * k + 1)
          (by dsimp only [i]; omega) qEven' with
      | inl a =>
        rcases a with ⟨l, q'⟩
        dsimp only [gammaToMid]
        rw [Equiv.apply_symm_apply]
        dsimp only
        have hs' := congrArg
          (evenBallotSplitLastEquiv (2 * (m - i.1)) (2 * k + 1) (by dsimp only [i]; omega)).symm hs
        rw [Equiv.symm_apply_apply] at hs'
        change qEven' = evenBallotJoinLast (2 * (m - i.1)) (2 * k + 1) (.inl ⟨l, q'⟩) at hs'
        have h1 : (evenBallotJoinLast (2 * (m - i.1)) (2 * k + 1) (.inl ⟨l, q'⟩)).1 = qEven'.1 :=
          (congrArg Sigma.fst hs').symm
        have h2 := congrArg (fun x : EvenBallotPath (2 * (m - i.1)) (2 * k + 1) => x.2.steps) hs'
        apply SymmDyckMid.ext (by dsimp only [i]; omega)
        · change 2 * (evenBallotJoinLast (2 * (m - i.1)) (2 * k + 1) (.inl ⟨l, q'⟩)).1 = h
          rw [h1]; exact hfst
        · exact h2.symm.trans hsteps
      | inr b =>
        rcases b with ⟨⟨hle⟩, q'⟩ | ⟨⟨hle⟩, q'⟩
        · dsimp only [gammaToMid]
          rw [Equiv.apply_symm_apply]
          dsimp only
          have hs' := congrArg
            (evenBallotSplitLastEquiv (2 * (m - i.1)) (2 * k + 1) (by dsimp only [i]; omega)).symm
            hs
          rw [Equiv.symm_apply_apply] at hs'
          change qEven' = evenBallotJoinLast (2 * (m - i.1)) (2 * k + 1)
            (.inr (.inl ⟨⟨hle⟩, q'⟩)) at hs'
          have h1 :
              (evenBallotJoinLast (2 * (m - i.1)) (2 * k + 1) (.inr (.inl ⟨⟨hle⟩, q'⟩))).1 =
                qEven'.1 :=
            (congrArg Sigma.fst hs').symm
          have h2 := congrArg
            (fun x : EvenBallotPath (2 * (m - i.1)) (2 * k + 1) => x.2.steps) hs'
          apply SymmDyckMid.ext (by dsimp only [i]; omega)
          · change 2 *
                (evenBallotJoinLast (2 * (m - i.1)) (2 * k + 1) (.inr (.inl ⟨⟨hle⟩, q'⟩))).1 = h
            rw [h1]; exact hfst
          · exact h2.symm.trans hsteps
        · dsimp only [gammaToMid]
          rw [Equiv.apply_symm_apply]
          dsimp only
          split_ifs with hle_k
          · exfalso; omega
          · rw [gammaToMidInrAbove_cast m k hkm i hle q']
            · dsimp only [gammaToMidInrAbove]
              have hs' := congrArg
                (evenBallotSplitLastEquiv (2 * (m - i.1)) (2 * k + 1)
                  (by dsimp only [i]; omega)).symm hs
              rw [Equiv.symm_apply_apply] at hs'
              change qEven' = evenBallotJoinLast (2 * (m - i.1)) (2 * k + 1)
                (.inr (.inr ⟨⟨hle⟩, q'⟩)) at hs'
              have h1 :
                  (evenBallotJoinLast (2 * (m - i.1)) (2 * k + 1) (.inr (.inr ⟨⟨hle⟩, q'⟩))).1 =
                    qEven'.1 :=
                (congrArg Sigma.fst hs').symm
              have h2 := congrArg
                (fun x : EvenBallotPath (2 * (m - i.1)) (2 * k + 1) => x.2.steps) hs'
              apply SymmDyckMid.ext (by dsimp only [i]; omega)
              · change 2 *
                    (evenBallotJoinLast (2 * (m - i.1)) (2 * k + 1)
                      (.inr (.inr ⟨⟨hle⟩, q'⟩))).1 = h
                rw [h1]; exact hfst
              · exact h2.symm.trans hsteps
            · exact Fin.ext (by dsimp only [i]; omega)
            · rfl
            · rfl

/-- For all $m, k \in \mathbb{N}$ with $k \le m$ (including $k = 0$), there is an explicit
bijection $\gamma : \mathcal{Q}'(m, k) \simeq \mathcal{SD}(2m, 2k + 1)$. -/
def gammaEquiv (m k : ℕ) (hkm : k ≤ m) : QOddSet m k ≃ SymmDyckPath (2 * m) (2 * k + 1) :=
  Equiv.trans
    { toFun := gammaToMid m k hkm
      invFun := gammaFromMid m k hkm
      left_inv := gammaFromMid_gammaToMid m k hkm
      right_inv := gammaToMid_gammaFromMid m k hkm }
    (symmDyckMidEquiv (2 * m) (2 * k + 1) (by omega)).symm

/-! ### Bijection $\eta : \mathcal{Q}^*(m + 1, k) \simeq \mathcal{SD}(2m + 1, 2k + 1)$ ($1 \le k \le
m + 1$) -/

/-- Helper for case `(iv)` of `etaToMid`: embeds an `OddBallotPath` from $\mathcal{FB}'_{-1}$
above threshold $k + 1$ into `SymmDyckMid (2 * m + 1) (2 * k + 1)`. -/
def etaToMidInrAbove (m k : ℕ) (hkm : k ≤ m + 1) (i : {i : Fin k // 1 ≤ i.1})
    (hle : 2 * k + 1 ≤ 2 * (m + 1 - i.1.1))
    (q' : OddBallotPath (2 * (m + 1 - i.1.1) - (2 * k + 1)) (2 * k + 1)) :
    SymmDyckMid (2 * m + 1) (2 * k + 1) :=
  let e := evenBallotJoinLast (2 * (m + 1 - i.1.1)) (2 * k + 1) (.inr (.inr ⟨⟨hle⟩, q'⟩))
  let c : { c : ℕ // c < 2 * k + 1 ∧ c ≤ 2 * m + 1 } :=
    ⟨2 * i.1.1 - 1, by have := i.1.isLt; omega, by have := i.1.isLt; omega⟩
  ⟨c, 2 * e.1, e.2.castTwoS (by have := i.1.isLt; have := i.2; dsimp only [c]; omega)⟩

private theorem etaToMidInrAbove_cast (m k : ℕ) (hkm : k ≤ m + 1)
    (i : {i : Fin k // 1 ≤ i.1}) (hle : 2 * k + 1 ≤ 2 * (m + 1 - i.1.1))
    (q' : OddBallotPath (2 * (m + 1 - i.1.1) - (2 * k + 1)) (2 * k + 1))
    {i' : {i : Fin k // 1 ≤ i.1}} {hle' : 2 * k + 1 ≤ 2 * (m + 1 - i'.1.1)}
    {q'' : OddBallotPath (2 * (m + 1 - i'.1.1) - (2 * k + 1)) (2 * k + 1)}
    (hi : i' = i) (hf : q''.1 = q'.1) (hs : q''.2.steps = q'.2.steps) :
    etaToMidInrAbove m k hkm i' hle' q'' = etaToMidInrAbove m k hkm i hle q' := by
  subst hi
  exact congrArg (etaToMidInrAbove m k hkm i' hle') (OddBallotPath.ext_steps hf hs)

/-- Forward middle-decomposition map for $\eta : \mathcal{Q}^*(m + 1, k) \to
\mathrm{SymmDyckMid}(2m + 1, 2k + 1)$ ($1 \le k \le m + 1$). -/
def etaToMid (m k : ℕ) (hk : 1 ≤ k) (hkm : k ≤ m + 1) (x : QOddStarSet (m + 1) k) :
    SymmDyckMid (2 * m + 1) (2 * k + 1) :=
  match x with
  | .inl ⟨i, p⟩ =>
    have hi1 := i.2
    have hik := i.1.isLt
    match freeBallotPrimeZeroEquiv (2 * (m + 1 - i.1.1)) (2 * k + 1) p with
    | .inl ⟨⟨hle⟩, q⟩ =>
      let e := evenBallotJoinLast (2 * (m + 1 - i.1.1)) (2 * k + 1) (.inr (.inl ⟨⟨hle⟩, q⟩))
      let c : { c : ℕ // c < 2 * k + 1 ∧ c ≤ 2 * m + 1 } :=
        ⟨2 * i.1.1 - 1, by omega, by omega⟩
      ⟨c, 2 * e.1, e.2.castTwoS (by dsimp only [c]; omega)⟩
    | .inr ⟨l, q⟩ =>
      let e := evenBallotJoinLast (2 * (m + 1 - i.1.1)) (2 * k + 1) (.inl ⟨l, q⟩)
      let c : { c : ℕ // c < 2 * k + 1 ∧ c ≤ 2 * m + 1 } :=
        ⟨2 * i.1.1 - 1, by omega, by omega⟩
      ⟨c, 2 * e.1, e.2.castTwoS (by dsimp only [c]; omega)⟩
  | .inr p =>
    match freeBallotPrimeNegOneEquiv (2 * (m + 1) + 1) (2 * k + 1) p with
    | .inl ⟨_, q⟩ =>
      let c : { c : ℕ // c < 2 * k + 1 ∧ c ≤ 2 * m + 1 } := ⟨2 * k - 1, by omega, by omega⟩
      ⟨c, 2 * q.1, q.2.castTwoS (by dsimp only [c]; omega)⟩
    | .inr ⟨l, q⟩ =>
      have hp := l.2.1
      have hl := l.2.2.1
      have h2l := l.2.2.2
      if hle : l.1 ≤ k + 1 then
        let c : { c : ℕ // c < 2 * k + 1 ∧ c ≤ 2 * m + 1 } := ⟨2 * l.1 - 2, by omega, by omega⟩
        ⟨c, 2 * q.1 + 1, q.2.castTwoS (by dsimp only [c]; omega)⟩
      else
        let i : {i : Fin k // 1 ≤ i.1} := ⟨⟨l.1 - k - 1, by omega⟩, by dsimp only; omega⟩
        etaToMidInrAbove m k hkm i (by dsimp only [i]; omega)
          (q.castTwoS (by dsimp only [i]; omega))

/-- Helper for the non-top even-height branch of `etaFromMid`. -/
def etaFromMidNonTop (m k : ℕ) (hk : 1 ≤ k) (hkm : k ≤ m + 1) (i : {i : Fin k // 1 ≤ i.1})
    (qEven' : EvenBallotPath (2 * (m + 1 - i.1.1)) (2 * k + 1)) : QOddStarSet (m + 1) k :=
  match evenBallotSplitLastEquiv (2 * (m + 1 - i.1.1)) (2 * k + 1)
      (by have := i.1.isLt; omega) qEven' with
  | .inl ⟨l, q'⟩ =>
    Sum.inl ⟨i, (freeBallotPrimeZeroEquiv (2 * (m + 1 - i.1.1)) (2 * k + 1)).symm (.inr ⟨l, q'⟩)⟩
  | .inr (.inl ⟨⟨hle⟩, q'⟩) =>
    Sum.inl ⟨i,
      (freeBallotPrimeZeroEquiv (2 * (m + 1 - i.1.1)) (2 * k + 1)).symm (.inl ⟨⟨hle⟩, q'⟩)⟩
  | .inr (.inr ⟨⟨hle⟩, q'⟩) =>
    let l : { l : ℕ // 1 ≤ l ∧ l < 2 * k + 1 ∧ 2 * l ≤ 2 * (m + 1) + 1 } :=
      ⟨k + 1 + i.1.1, by omega, by have := i.1.isLt; omega, by have := i.1.isLt; omega⟩
    Sum.inr ((freeBallotPrimeNegOneEquiv (2 * (m + 1) + 1) (2 * k + 1)).symm
      (.inr ⟨l, q'.castTwoS (by dsimp only [l]; omega)⟩))

private theorem etaFromMidNonTop_cast (m k : ℕ) (hk : 1 ≤ k) (hkm : k ≤ m + 1)
    (i : {i : Fin k // 1 ≤ i.1}) (e : EvenBallotPath (2 * (m + 1 - i.1.1)) (2 * k + 1))
    {i' : {i : Fin k // 1 ≤ i.1}} {e' : EvenBallotPath (2 * (m + 1 - i'.1.1)) (2 * k + 1)}
    (hi : i' = i) (hf : e'.1 = e.1) (hs : e'.2.steps = e.2.steps) :
    etaFromMidNonTop m k hk hkm i' e' = etaFromMidNonTop m k hk hkm i e := by
  subst hi
  exact congrArg (etaFromMidNonTop m k hk hkm i') (EvenBallotPath.ext_steps hf hs)

/-- Inverse middle-decomposition map for $\eta : \mathrm{SymmDyckMid}(2m + 1, 2k + 1) \to
\mathcal{Q}^*(m + 1, k)$ ($1 \le k \le m + 1$). -/
def etaFromMid (m k : ℕ) (hk : 1 ≤ k) (hkm : k ≤ m + 1)
    (d : SymmDyckMid (2 * m + 1) (2 * k + 1)) : QOddStarSet (m + 1) k :=
  let ⟨c, h, q⟩ := d
  have hc_lt := c.2.1
  have hc_le := c.2.2
  match ballotParityEquiv (2 * m + 1 - c.1) (2 * k + 1) ⟨h, q⟩ with
  | .inr qOdd =>
    have hev_c : c.1 % 2 = 0 := by
      have htw := qOdd.2.toFreeBallotPath.twiceLen_eq
      have hht := qOdd.2.toFreeBallotPath.height_eq
      have hm := twiceLen_mod_two_two_mul_add_one qOdd.2.steps
      change twiceLen qOdd.2.steps = 2 * m + 1 - c.1 at htw
      change pathHeight qOdd.2.steps = (2 * qOdd.1 + 1 : ℤ) at hht
      omega
    let l : { l : ℕ // 1 ≤ l ∧ l < 2 * k + 1 ∧ 2 * l ≤ 2 * (m + 1) + 1 } :=
      ⟨c.1 / 2 + 1, by omega, by omega, by omega⟩
    Sum.inr ((freeBallotPrimeNegOneEquiv (2 * (m + 1) + 1) (2 * k + 1)).symm
      (.inr ⟨l, qOdd.castTwoS (by dsimp only [l]; omega)⟩))
  | .inl qEven =>
    have hodd_c : c.1 % 2 = 1 := by
      have htw := qEven.2.toFreeBallotPath.twiceLen_eq
      have hht := qEven.2.toFreeBallotPath.height_eq
      have hm := twiceLen_mod_two_two_mul_add_one qEven.2.steps
      change twiceLen qEven.2.steps = 2 * m + 1 - c.1 at htw
      change pathHeight qEven.2.steps = (2 * qEven.1 : ℤ) at hht
      omega
    if htop : (c.1 + 1) / 2 = k then
      Sum.inr ((freeBallotPrimeNegOneEquiv (2 * (m + 1) + 1) (2 * k + 1)).symm
        (.inl ⟨PLift.up (by omega), qEven.castTwoS (by omega)⟩))
    else
      let i : {i : Fin k // 1 ≤ i.1} := ⟨⟨(c.1 + 1) / 2, by omega⟩, by dsimp only; omega⟩
      etaFromMidNonTop m k hk hkm i (qEven.castTwoS (by dsimp only [i]; omega))

private theorem etaFromMid_of_inl {m k t : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m + 1)
    (c : { c : ℕ // c < 2 * k + 1 ∧ c ≤ 2 * m + 1 }) (hc : c.1 % 2 = 1)
    (ht : t = 2 * m + 1 - c.1) (e : EvenBallotPath t (2 * k + 1)) :
    etaFromMid m k hk hkm ⟨c, 2 * e.1, e.2.castTwoS ht⟩ =
      if htop : (c.1 + 1) / 2 = k then
        Sum.inr ((freeBallotPrimeNegOneEquiv (2 * (m + 1) + 1) (2 * k + 1)).symm
          (.inl ⟨PLift.up (by omega), e.castTwoS (by have := c.2.1; have := c.2.2; omega)⟩))
      else
        let i : {i : Fin k // 1 ≤ i.1} :=
          ⟨⟨(c.1 + 1) / 2, by have := c.2.1; omega⟩, by dsimp only; omega⟩
        etaFromMidNonTop m k hk hkm i (e.castTwoS (by
          have := c.2.1; have := c.2.2; dsimp only [i]; omega)) := by
  have hc_lt := c.2.1
  have hc_le := c.2.2
  dsimp only [etaFromMid]
  rw [ballotParityEquiv_inl_cast ht e]
  dsimp only
  split_ifs with htop
  · apply congrArg Sum.inr
    exact congrArg (freeBallotPrimeNegOneEquiv (2 * (m + 1) + 1) (2 * k + 1)).symm
      (congrArg Sum.inl (congrArg (Prod.mk (PLift.up _)) (EvenBallotPath.ext_steps rfl rfl)))
  · exact etaFromMidNonTop_cast m k hk hkm _ _ rfl rfl rfl

private theorem etaFromMid_of_inr {m k t : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m + 1)
    (c : { c : ℕ // c < 2 * k + 1 ∧ c ≤ 2 * m + 1 }) (hc : c.1 % 2 = 0)
    (ht : t = 2 * m + 1 - c.1) (e : OddBallotPath t (2 * k + 1)) :
    etaFromMid m k hk hkm ⟨c, 2 * e.1 + 1, e.2.castTwoS ht⟩ =
      let l : { l : ℕ // 1 ≤ l ∧ l < 2 * k + 1 ∧ 2 * l ≤ 2 * (m + 1) + 1 } :=
        ⟨c.1 / 2 + 1, by omega, by have := c.2.1; omega, by have := c.2.2; omega⟩
      Sum.inr ((freeBallotPrimeNegOneEquiv (2 * (m + 1) + 1) (2 * k + 1)).symm
        (.inr ⟨l, e.castTwoS (by have := c.2.2; dsimp only [l]; omega)⟩)) := by
  have hc_lt := c.2.1
  have hc_le := c.2.2
  dsimp only [etaFromMid]
  rw [ballotParityEquiv_inr_cast ht e]
  dsimp only
  apply congrArg Sum.inr
  apply congrArg (freeBallotPrimeNegOneEquiv (2 * (m + 1) + 1) (2 * k + 1)).symm
  apply congrArg Sum.inr
  exact Sigma.ext rfl (heq_of_eq (OddBallotPath.ext_steps rfl rfl))

private theorem etaFromMid_etaToMid_inl (m k : ℕ) (hk : 1 ≤ k) (hkm : k ≤ m + 1)
    (i : {i : Fin k // 1 ≤ i.1}) (p : FreeBallotPath' (2 * (m + 1 - i.1.1)) (2 * k + 1) 0) :
    etaFromMid m k hk hkm (etaToMid m k hk hkm (Sum.inl ⟨i, p⟩)) = Sum.inl ⟨i, p⟩ := by
  have hi1 := i.2
  have hik := i.1.isLt
  dsimp only [etaToMid]
  cases hfp : freeBallotPrimeZeroEquiv (2 * (m + 1 - i.1.1)) (2 * k + 1) p with
  | inl a =>
    rcases a with ⟨⟨hle⟩, q⟩
    dsimp only
    let c : { c : ℕ // c < 2 * k + 1 ∧ c ≤ 2 * m + 1 } := ⟨2 * i.1.1 - 1, by omega, by omega⟩
    rw [etaFromMid_of_inl hk hkm c (by dsimp only [c]; omega) (by dsimp only [c]; omega)
      (evenBallotJoinLast (2 * (m + 1 - i.1.1)) (2 * k + 1) (Sum.inr (Sum.inl ⟨⟨hle⟩, q⟩)))]
    have hnot : ¬ (c.1 + 1) / 2 = k := by dsimp only [c]; omega
    simp only [hnot, ↓reduceDIte]
    rw [etaFromMidNonTop_cast m k hk hkm i
      (evenBallotJoinLast (2 * (m + 1 - i.1.1)) (2 * k + 1) (Sum.inr (Sum.inl ⟨⟨hle⟩, q⟩)))]
    · dsimp only [etaFromMidNonTop]
      rw [show evenBallotJoinLast (2 * (m + 1 - i.1.1)) (2 * k + 1) =
        (evenBallotSplitLastEquiv (2 * (m + 1 - i.1.1)) (2 * k + 1) (by omega)).symm from rfl,
        Equiv.apply_symm_apply]
      dsimp only
      rw [← hfp, Equiv.symm_apply_apply]
    · exact Subtype.ext (Fin.ext (by dsimp only [c]; omega))
    · rfl
    · rfl
  | inr b =>
    rcases b with ⟨l, q⟩
    dsimp only
    let c : { c : ℕ // c < 2 * k + 1 ∧ c ≤ 2 * m + 1 } := ⟨2 * i.1.1 - 1, by omega, by omega⟩
    rw [etaFromMid_of_inl hk hkm c (by dsimp only [c]; omega) (by dsimp only [c]; omega)
      (evenBallotJoinLast (2 * (m + 1 - i.1.1)) (2 * k + 1) (Sum.inl ⟨l, q⟩))]
    have hnot : ¬ (c.1 + 1) / 2 = k := by dsimp only [c]; omega
    simp only [hnot, ↓reduceDIte]
    rw [etaFromMidNonTop_cast m k hk hkm i
      (evenBallotJoinLast (2 * (m + 1 - i.1.1)) (2 * k + 1) (Sum.inl ⟨l, q⟩))]
    · dsimp only [etaFromMidNonTop]
      rw [show evenBallotJoinLast (2 * (m + 1 - i.1.1)) (2 * k + 1) =
        (evenBallotSplitLastEquiv (2 * (m + 1 - i.1.1)) (2 * k + 1) (by omega)).symm from rfl,
        Equiv.apply_symm_apply]
      dsimp only
      rw [← hfp, Equiv.symm_apply_apply]
    · exact Subtype.ext (Fin.ext (by dsimp only [c]; omega))
    · rfl
    · rfl

private theorem etaFromMid_etaToMid_inr (m k : ℕ) (hk : 1 ≤ k) (hkm : k ≤ m + 1)
    (p : FreeBallotPath' (2 * (m + 1) + 1) (2 * k + 1) (-1)) :
    etaFromMid m k hk hkm (etaToMid m k hk hkm (Sum.inr p)) = Sum.inr p := by
  dsimp only [etaToMid]
  cases hfp : freeBallotPrimeNegOneEquiv (2 * (m + 1) + 1) (2 * k + 1) p with
  | inl a =>
    rcases a with ⟨⟨hle⟩, q⟩
    dsimp only
    let c : { c : ℕ // c < 2 * k + 1 ∧ c ≤ 2 * m + 1 } := ⟨2 * k - 1, by omega, by omega⟩
    rw [etaFromMid_of_inl hk hkm c (by dsimp only [c]; omega) (by dsimp only [c]; omega) q]
    have htop : (c.1 + 1) / 2 = k := by dsimp only [c]; omega
    simp only [htop, ↓reduceDIte]
    have hq : q.castTwoS (by omega) = q := EvenBallotPath.ext_steps rfl rfl
    rw [hq, ← hfp, Equiv.symm_apply_apply]
  | inr b =>
    rcases b with ⟨l, q⟩
    have hp := l.2.1
    have hl := l.2.2.1
    have h2l := l.2.2.2
    dsimp only
    by_cases hle : l.1 ≤ k + 1
    · simp only [hle, ↓reduceDIte]
      let c : { c : ℕ // c < 2 * k + 1 ∧ c ≤ 2 * m + 1 } := ⟨2 * l.1 - 2, by omega, by omega⟩
      rw [etaFromMid_of_inr hk hkm c (by dsimp only [c]; omega) (by dsimp only [c]; omega) q]
      dsimp only
      let l' : { l : ℕ // 1 ≤ l ∧ l < 2 * k + 1 ∧ 2 * l ≤ 2 * (m + 1) + 1 } :=
        ⟨c.1 / 2 + 1, by omega, by dsimp only [c]; omega, by dsimp only [c]; omega⟩
      have hl_eq : l' = l := Subtype.ext (by dsimp only [l', c]; omega)
      have hsig :
          (⟨l', q.castTwoS (by dsimp only [l', c]; omega)⟩ :
              Σ l : { l : ℕ // 1 ≤ l ∧ l < 2 * k + 1 ∧ 2 * l ≤ 2 * (m + 1) + 1 },
                OddBallotPath (2 * (m + 1) + 1 - 2 * l.1) (2 * k + 1)) = ⟨l, q⟩ :=
        Sigma.ext hl_eq (OddBallotPath.heq_of_steps (by dsimp only [l', c]; omega) rfl rfl)
      rw [hsig, ← hfp, Equiv.symm_apply_apply]
    · simp only [hle, ↓reduceDIte]
      dsimp only [etaToMidInrAbove]
      set i : {i : Fin k // 1 ≤ i.1} := ⟨⟨l.1 - k - 1, by omega⟩, by dsimp only; omega⟩
      set q' : OddBallotPath (2 * (m + 1 - i.1.1) - (2 * k + 1)) (2 * k + 1) :=
        q.castTwoS (by dsimp only [i]; omega)
      let c : { c : ℕ // c < 2 * k + 1 ∧ c ≤ 2 * m + 1 } :=
        ⟨2 * i.1.1 - 1, by dsimp only [i]; omega, by dsimp only [i]; omega⟩
      rw [etaFromMid_of_inl hk hkm c (by dsimp only [c, i]; omega) (by dsimp only [c, i]; omega)
        (evenBallotJoinLast (2 * (m + 1 - i.1.1)) (2 * k + 1)
          (Sum.inr (Sum.inr ⟨⟨by dsimp only [i]; omega⟩, q'⟩)))]
      have hnot : ¬ (c.1 + 1) / 2 = k := by dsimp only [c, i]; omega
      simp only [hnot, ↓reduceDIte]
      rw [etaFromMidNonTop_cast m k hk hkm i
        (evenBallotJoinLast (2 * (m + 1 - i.1.1)) (2 * k + 1)
          (Sum.inr (Sum.inr ⟨⟨by dsimp only [i]; omega⟩, q'⟩)))]
      · dsimp only [etaFromMidNonTop]
        rw [show evenBallotJoinLast (2 * (m + 1 - i.1.1)) (2 * k + 1) =
          (evenBallotSplitLastEquiv (2 * (m + 1 - i.1.1)) (2 * k + 1)
            (by dsimp only [i]; omega)).symm from rfl,
          Equiv.apply_symm_apply]
        dsimp only
        let l' : { l : ℕ // 1 ≤ l ∧ l < 2 * k + 1 ∧ 2 * l ≤ 2 * (m + 1) + 1 } :=
          ⟨k + 1 + i.1.1, by omega, by dsimp only [i]; omega, by dsimp only [i]; omega⟩
        have hl_eq : l' = l := Subtype.ext (by dsimp only [l', i]; omega)
        have hsig :
            (⟨l', q'.castTwoS (by dsimp only [l', i]; omega)⟩ :
                Σ l : { l : ℕ // 1 ≤ l ∧ l < 2 * k + 1 ∧ 2 * l ≤ 2 * (m + 1) + 1 },
                  OddBallotPath (2 * (m + 1) + 1 - 2 * l.1) (2 * k + 1)) = ⟨l, q⟩ :=
          Sigma.ext hl_eq (OddBallotPath.heq_of_steps (by dsimp only [l', i]; omega) rfl rfl)
        rw [hsig, ← hfp, Equiv.symm_apply_apply]
      · exact Subtype.ext (Fin.ext (by dsimp only [c, i]; omega))
      · rfl
      · rfl

theorem etaFromMid_etaToMid (m k : ℕ) (hk : 1 ≤ k) (hkm : k ≤ m + 1)
    (x : QOddStarSet (m + 1) k) :
    etaFromMid m k hk hkm (etaToMid m k hk hkm x) = x := by
  rcases x with ⟨i, p⟩ | p
  · exact etaFromMid_etaToMid_inl m k hk hkm i p
  · exact etaFromMid_etaToMid_inr m k hk hkm p

theorem etaToMid_etaFromMid (m k : ℕ) (hk : 1 ≤ k) (hkm : k ≤ m + 1)
    (d : SymmDyckMid (2 * m + 1) (2 * k + 1)) :
    etaToMid m k hk hkm (etaFromMid m k hk hkm d) = d := by
  rcases d with ⟨⟨c, hc_lt, hc_le⟩, h, q⟩
  dsimp only [etaFromMid]
  cases hbp : ballotParityEquiv (2 * m + 1 - c) (2 * k + 1) ⟨h, q⟩ with
  | inr qOdd =>
    obtain ⟨hfst, hsteps⟩ := ballotParityEquiv_eq_inr hbp
    have htw := qOdd.2.toFreeBallotPath.twiceLen_eq
    have hht := qOdd.2.toFreeBallotPath.height_eq
    have hm := twiceLen_mod_two_two_mul_add_one qOdd.2.steps
    have hev_c : c % 2 = 0 := by
      change twiceLen qOdd.2.steps = 2 * m + 1 - c at htw
      change pathHeight qOdd.2.steps = (2 * qOdd.1 + 1 : ℤ) at hht
      omega
    dsimp only [etaToMid]
    rw [Equiv.apply_symm_apply]
    dsimp only
    have hle : c / 2 + 1 ≤ k + 1 := by omega
    simp only [hle, ↓reduceDIte]
    apply SymmDyckMid.ext (by dsimp only; omega) _ hsteps
    change 2 * qOdd.1 + 1 = h
    exact hfst
  | inl qEven =>
    obtain ⟨hfst, hsteps⟩ := ballotParityEquiv_eq_inl hbp
    have htw := qEven.2.toFreeBallotPath.twiceLen_eq
    have hht := qEven.2.toFreeBallotPath.height_eq
    have hm := twiceLen_mod_two_two_mul_add_one qEven.2.steps
    have hodd_c : c % 2 = 1 := by
      change twiceLen qEven.2.steps = 2 * m + 1 - c at htw
      change pathHeight qEven.2.steps = (2 * qEven.1 : ℤ) at hht
      omega
    by_cases htop : (c + 1) / 2 = k
    · simp only [htop, ↓reduceDIte]
      dsimp only [etaToMid]
      rw [Equiv.apply_symm_apply]
      apply SymmDyckMid.ext (by dsimp only; omega) _ hsteps
      change 2 * qEven.1 = h
      exact hfst
    · simp only [htop, ↓reduceDIte]
      set i : {i : Fin k // 1 ≤ i.1} := ⟨⟨(c + 1) / 2, by omega⟩, by dsimp only; omega⟩
      set qEven' : EvenBallotPath (2 * (m + 1 - i.1.1)) (2 * k + 1) :=
        qEven.castTwoS (by dsimp only [i]; omega)
      dsimp only [etaFromMidNonTop]
      cases hs : evenBallotSplitLastEquiv (2 * (m + 1 - i.1.1)) (2 * k + 1)
          (by dsimp only [i]; omega) qEven' with
      | inl a =>
        rcases a with ⟨l, q'⟩
        dsimp only [etaToMid]
        rw [Equiv.apply_symm_apply]
        dsimp only
        have hs' := congrArg
          (evenBallotSplitLastEquiv (2 * (m + 1 - i.1.1)) (2 * k + 1)
            (by dsimp only [i]; omega)).symm hs
        rw [Equiv.symm_apply_apply] at hs'
        change qEven' = evenBallotJoinLast (2 * (m + 1 - i.1.1)) (2 * k + 1) (.inl ⟨l, q'⟩) at hs'
        have h1 :
            (evenBallotJoinLast (2 * (m + 1 - i.1.1)) (2 * k + 1) (.inl ⟨l, q'⟩)).1 = qEven'.1 :=
          (congrArg Sigma.fst hs').symm
        have h2 := congrArg
          (fun x : EvenBallotPath (2 * (m + 1 - i.1.1)) (2 * k + 1) => x.2.steps) hs'
        apply SymmDyckMid.ext (by dsimp only [i]; omega)
        · change 2 * (evenBallotJoinLast (2 * (m + 1 - i.1.1)) (2 * k + 1) (.inl ⟨l, q'⟩)).1 = h
          rw [h1]; exact hfst
        · exact h2.symm.trans hsteps
      | inr b =>
        rcases b with ⟨⟨hle⟩, q'⟩ | ⟨⟨hle⟩, q'⟩
        · dsimp only [etaToMid]
          rw [Equiv.apply_symm_apply]
          dsimp only
          have hs' := congrArg
            (evenBallotSplitLastEquiv (2 * (m + 1 - i.1.1)) (2 * k + 1)
              (by dsimp only [i]; omega)).symm hs
          rw [Equiv.symm_apply_apply] at hs'
          change qEven' = evenBallotJoinLast (2 * (m + 1 - i.1.1)) (2 * k + 1)
            (.inr (.inl ⟨⟨hle⟩, q'⟩)) at hs'
          have h1 :
              (evenBallotJoinLast (2 * (m + 1 - i.1.1)) (2 * k + 1) (.inr (.inl ⟨⟨hle⟩, q'⟩))).1 =
                qEven'.1 :=
            (congrArg Sigma.fst hs').symm
          have h2 := congrArg
            (fun x : EvenBallotPath (2 * (m + 1 - i.1.1)) (2 * k + 1) => x.2.steps) hs'
          apply SymmDyckMid.ext (by dsimp only [i]; omega)
          · change 2 *
                (evenBallotJoinLast (2 * (m + 1 - i.1.1)) (2 * k + 1)
                  (.inr (.inl ⟨⟨hle⟩, q'⟩))).1 = h
            rw [h1]; exact hfst
          · exact h2.symm.trans hsteps
        · dsimp only [etaToMid]
          rw [Equiv.apply_symm_apply]
          dsimp only
          split_ifs with hle_k
          · exfalso; omega
          · rw [etaToMidInrAbove_cast m k hkm i hle q']
            · dsimp only [etaToMidInrAbove]
              have hs' := congrArg
                (evenBallotSplitLastEquiv (2 * (m + 1 - i.1.1)) (2 * k + 1)
                  (by dsimp only [i]; omega)).symm hs
              rw [Equiv.symm_apply_apply] at hs'
              change qEven' = evenBallotJoinLast (2 * (m + 1 - i.1.1)) (2 * k + 1)
                (.inr (.inr ⟨⟨hle⟩, q'⟩)) at hs'
              have h1 :
                  (evenBallotJoinLast (2 * (m + 1 - i.1.1)) (2 * k + 1)
                    (.inr (.inr ⟨⟨hle⟩, q'⟩))).1 = qEven'.1 :=
                (congrArg Sigma.fst hs').symm
              have h2 := congrArg
                (fun x : EvenBallotPath (2 * (m + 1 - i.1.1)) (2 * k + 1) => x.2.steps) hs'
              apply SymmDyckMid.ext (by dsimp only [i]; omega)
              · change 2 *
                    (evenBallotJoinLast (2 * (m + 1 - i.1.1)) (2 * k + 1)
                      (.inr (.inr ⟨⟨hle⟩, q'⟩))).1 = h
                rw [h1]; exact hfst
              · exact h2.symm.trans hsteps
            · exact Subtype.ext (Fin.ext (by dsimp only [i]; omega))
            · rfl
            · rfl

/-- For $1 \le k \le m + 1$, there is an explicit bijection
$\eta : \mathcal{Q}^*(m + 1, k) \simeq \mathcal{SD}(2m + 1, 2k + 1)$. -/
def etaEquiv (m k : ℕ) (hk : 1 ≤ k) (hkm : k ≤ m + 1) :
    QOddStarSet (m + 1) k ≃ SymmDyckPath (2 * m + 1) (2 * k + 1) :=
  Equiv.trans
    { toFun := etaToMid m k hk hkm
      invFun := etaFromMid m k hk hkm
      left_inv := etaFromMid_etaToMid m k hk hkm
      right_inv := etaToMid_etaFromMid m k hk hkm }
    (symmDyckMidEquiv (2 * m + 1) (2 * k + 1) (by omega)).symm

/-! ### Boundary Bijections: $k = 0$ Odd Span and $s < K$ Powerset Bijection -/

/-- Middle-decomposition equivalence between `OddBallotPath (2 * m + 1) 1` and
`SymmDyckMid (2 * m + 1) 1`. -/
def oddBallotOneEquivMid (m : ℕ) :
    OddBallotPath (2 * m + 1) 1 ≃ SymmDyckMid (2 * m + 1) 1 where
  toFun q :=
    let c : { c : ℕ // c < 1 ∧ c ≤ 2 * m + 1 } := ⟨0, by decide, by omega⟩
    ⟨c, 2 * q.1 + 1, q.2.castTwoS (by dsimp only [c]; omega)⟩
  invFun d :=
    have hc0 : d.1.1 = 0 := Nat.lt_one_iff.mp d.1.2.1
    have hodd : d.2.1 % 2 = 1 := by
      have htw := d.2.2.toFreeBallotPath.twiceLen_eq
      have hht := d.2.2.toFreeBallotPath.height_eq
      have hm := twiceLen_mod_two_two_mul_add_one (k := 0) d.2.2.steps
      change twiceLen d.2.2.steps = 2 * m + 1 - d.1.1 at htw
      change pathHeight d.2.2.steps = (d.2.1 : ℤ) at hht
      omega
    ⟨d.2.1 / 2, d.2.2.cast (by omega) (by omega)⟩
  left_inv q := OddBallotPath.ext_steps (by dsimp only; omega) rfl
  right_inv d := by
    rcases d with ⟨⟨c, hc1, hcm⟩, h, q⟩
    have hc0 : c = 0 := Nat.lt_one_iff.mp hc1
    have hodd : h % 2 = 1 := by
      have htw := q.toFreeBallotPath.twiceLen_eq
      have hht := q.toFreeBallotPath.height_eq
      have hm := twiceLen_mod_two_two_mul_add_one (k := 0) q.steps
      change twiceLen q.steps = 2 * m + 1 - c at htw
      change pathHeight q.steps = (h : ℤ) at hht
      omega
    apply SymmDyckMid.ext
    · exact hc0.symm
    · dsimp only; omega
    · rfl

/-- Boundary bijection for $k = 0$ and odd $s = 2m + 1$:
$\mathcal{FB}_{-1}(m + 1/2, 1) \simeq \mathcal{SD}(2m + 1, 1)$. -/
def symmDyckKOneOddEquiv (m : ℕ) :
    FreeBallotPath (2 * m + 1) 1 (-1) ≃ SymmDyckPath (2 * m + 1) 1 :=
  ((betaEquiv (2 * m + 1) 1).trans (oddBallotOneEquivMid m)).trans
    (symmDyckMidEquiv (2 * m + 1) 1 (by decide)).symm

theorem symmDyckSmall_twiceDx_le_twiceLen {K : ℕ} {s : BallotStep K}
    {steps : List (BallotStep K)} (hs : s ∈ steps) : s.twiceDx ≤ twiceLen steps := by
  induction steps with
  | nil => simp at hs
  | cons a rest ih =>
    rw [twiceLen_cons]
    rcases List.mem_cons.mp hs with rfl | hrest
    · exact Nat.le_add_right _ _
    · exact le_trans (ih hrest) (Nat.le_add_left _ _)

theorem symmDyckSmall_eq_horiz_of_twiceDx_lt {K : ℕ} (s : BallotStep K) (h : s.twiceDx < K) :
    ∃ len hp hl, s = BallotStep.horiz len hp hl := by
  cases s with
  | up | down => simp at h
  | horiz len hp hl => exact ⟨len, hp, hl, rfl⟩

theorem symmDyckSmall_twiceLen_of_forall_horiz {K : ℕ} (steps : List (BallotStep K))
    (hall : ∀ s ∈ steps, ∃ len hp hl, s = BallotStep.horiz len hp hl) :
    twiceLen steps = 2 * (steps.map horizLenOrZero).sum := by
  induction steps with
  | nil => simp
  | cons a rest ih =>
    obtain ⟨len, hp, hl, rfl⟩ := hall a List.mem_cons_self
    simp only [twiceLen_cons, BallotStep.twiceDx_horiz, List.map_cons, horizLenOrZero_horiz,
      List.sum_cons]
    have hrest := ih fun b hb => hall b (List.mem_cons_of_mem _ hb)
    omega

theorem symmDyckSmall_pathHeight_eq_zero_of_forall_horiz {K : ℕ} (steps : List (BallotStep K))
    (hall : ∀ s ∈ steps, ∃ len hp hl, s = BallotStep.horiz len hp hl) :
    pathHeight steps = 0 := by
  induction steps with
  | nil => simp
  | cons a rest ih =>
    obtain ⟨len, hp, hl, rfl⟩ := hall a List.mem_cons_self
    simp only [pathHeight_cons, BallotStep.dy_horiz, zero_add]
    exact ih fun b hb => hall b (List.mem_cons_of_mem _ hb)

theorem symmDyckSmall_forall_pos_map_horizLenOrZero {K : ℕ} (steps : List (BallotStep K))
    (hall : ∀ s ∈ steps, ∃ len hp hl, s = BallotStep.horiz len hp hl) :
    ∀ x ∈ steps.map horizLenOrZero, 1 ≤ x := by
  intro x hx
  simp only [List.mem_map] at hx
  obtain ⟨s, hs, rfl⟩ := hx
  obtain ⟨len, hp, _, rfl⟩ := hall s hs
  simpa using hp

theorem symmDyckSmall_mem_le_list_sum {x : ℕ} {l : List ℕ} (hx : x ∈ l) : x ≤ l.sum := by
  induction l with
  | nil => simp at hx
  | cons a rest ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp hx with rfl | hrest
    · exact Nat.le_add_right _ _
    · exact le_trans (ih hrest) (Nat.le_add_left _ _)

/-- Build horizontal ballot steps from a list of positive horizontal lengths bounded by `K`. -/
def symmDyckSmallLensToSteps (K : ℕ) :
    (lens : List ℕ) → (∀ x ∈ lens, 1 ≤ x) → (∀ x ∈ lens, x < K) → List (BallotStep K)
  | [], _, _ => []
  | x :: xs, hpos, hlt =>
    .horiz x (hpos x List.mem_cons_self) (hlt x List.mem_cons_self) ::
      symmDyckSmallLensToSteps K xs (fun y hy => hpos y (List.mem_cons_of_mem x hy))
        (fun y hy => hlt y (List.mem_cons_of_mem x hy))

theorem symmDyckSmall_map_horizLenOrZero_lensToSteps {K : ℕ} (lens : List ℕ)
    (hpos : ∀ x ∈ lens, 1 ≤ x) (hlt : ∀ x ∈ lens, x < K) :
    (symmDyckSmallLensToSteps K lens hpos hlt).map horizLenOrZero = lens := by
  induction lens with
  | nil => rfl
  | cons x xs ih =>
    simp only [symmDyckSmallLensToSteps, List.map_cons, horizLenOrZero_horiz]
    exact congrArg (x :: ·) (ih _ _)

theorem symmDyckSmall_twiceLen_lensToSteps {K : ℕ} (lens : List ℕ)
    (hpos : ∀ x ∈ lens, 1 ≤ x) (hlt : ∀ x ∈ lens, x < K) :
    twiceLen (symmDyckSmallLensToSteps K lens hpos hlt) = 2 * lens.sum := by
  induction lens with
  | nil => simp [symmDyckSmallLensToSteps]
  | cons x xs ih =>
    simp only [symmDyckSmallLensToSteps, twiceLen_cons, BallotStep.twiceDx_horiz, List.sum_cons]
    have hrest := ih (fun y hy => hpos y (List.mem_cons_of_mem x hy))
      (fun y hy => hlt y (List.mem_cons_of_mem x hy))
    omega

theorem symmDyckSmall_pathHeight_lensToSteps {K : ℕ} (lens : List ℕ)
    (hpos : ∀ x ∈ lens, 1 ≤ x) (hlt : ∀ x ∈ lens, x < K) :
    pathHeight (symmDyckSmallLensToSteps K lens hpos hlt) = 0 := by
  induction lens with
  | nil => simp [symmDyckSmallLensToSteps]
  | cons x xs ih =>
    simp only [symmDyckSmallLensToSteps, pathHeight_cons, BallotStep.dy_horiz, zero_add]
    exact ih _ _

theorem symmDyckSmall_isNonnegPath_lensToSteps {K : ℕ} (lens : List ℕ)
    (hpos : ∀ x ∈ lens, 1 ≤ x) (hlt : ∀ x ∈ lens, x < K) :
    IsNonnegPath (symmDyckSmallLensToSteps K lens hpos hlt) := by
  induction lens with
  | nil => exact isNonnegPath_nil
  | cons x xs ih =>
    have hstep : IsNonnegPath [BallotStep.horiz x (hpos x List.mem_cons_self)
        (hlt x List.mem_cons_self)] := by
      rw [isNonnegPath_iff_forall_take]
      rintro (_ | _) _ <;> simp
    exact hstep.append_of_nonneg (ih _ _)

theorem symmDyckSmall_lensToSteps_map_horizLenOrZero {K : ℕ}
    (steps : List (BallotStep K)) (hall : ∀ s ∈ steps, ∃ len hp hl, s = BallotStep.horiz len hp hl)
    (hpos : ∀ x ∈ steps.map horizLenOrZero, 1 ≤ x)
    (hlt : ∀ x ∈ steps.map horizLenOrZero, x < K) :
    symmDyckSmallLensToSteps K (steps.map horizLenOrZero) hpos hlt = steps := by
  induction steps with
  | nil => rfl
  | cons s rest ih =>
    obtain ⟨len, hp, hl, rfl⟩ := hall s List.mem_cons_self
    simp only [List.map_cons, symmDyckSmallLensToSteps, horizLenOrZero_horiz]
    exact congrArg (BallotStep.horiz len hp hl :: ·)
      (ih (fun b hb => hall b (List.mem_cons_of_mem _ hb)) _ _)

/-- Equivalence between `SymmDyckMid s K` (for `s < K`) and lists of positive horizontal lengths
whose sum is at most `s / 2`. -/
def symmDyckSmallMidEquivPosList (s K : ℕ) (hsK : s < K) :
    SymmDyckMid s K ≃ { lens : List ℕ // (∀ x ∈ lens, 1 ≤ x) ∧ lens.sum ≤ s / 2 } where
  toFun d :=
    let hall : ∀ st ∈ d.2.2.steps, ∃ len hp hl, st = BallotStep.horiz len hp hl := fun st hst =>
      symmDyckSmall_eq_horiz_of_twiceDx_lt st (by
        have h1 := symmDyckSmall_twiceDx_le_twiceLen hst
        have h2 := d.2.2.toFreeBallotPath.twiceLen_eq
        change twiceLen d.2.2.steps = s - d.1.1 at h2
        omega)
    have htw := symmDyckSmall_twiceLen_of_forall_horiz d.2.2.steps hall
    ⟨d.2.2.steps.map horizLenOrZero,
      symmDyckSmall_forall_pos_map_horizLenOrZero d.2.2.steps hall,
      by
        have h2 := d.2.2.toFreeBallotPath.twiceLen_eq
        change twiceLen d.2.2.steps = s - d.1.1 at h2
        omega⟩
  invFun
    | ⟨lens, hpos, hsum⟩ =>
      let hlt : ∀ y ∈ lens, y < K := fun y hy =>
        lt_of_le_of_lt (le_trans (symmDyckSmall_mem_le_list_sum hy) (by omega)) hsK
      let steps := symmDyckSmallLensToSteps K lens hpos hlt
      let c : { c : ℕ // c < K ∧ c ≤ s } := ⟨s - 2 * lens.sum, by omega, by omega⟩
      ⟨c, 0,
        ⟨⟨steps,
          by
            rw [symmDyckSmall_twiceLen_lensToSteps]
            dsimp only [c]
            omega,
          by rw [symmDyckSmall_pathHeight_lensToSteps]; rfl⟩,
         symmDyckSmall_isNonnegPath_lensToSteps lens hpos hlt⟩⟩
  left_inv d := by
    rcases d with ⟨⟨c, hc_lt, hc_le⟩, h, q⟩
    have hall : ∀ st ∈ q.steps, ∃ len hp hl, st = BallotStep.horiz len hp hl := fun st hst =>
      symmDyckSmall_eq_horiz_of_twiceDx_lt st (by
        have h1 := symmDyckSmall_twiceDx_le_twiceLen hst
        have h2 := q.toFreeBallotPath.twiceLen_eq
        change twiceLen q.steps = s - c at h2
        omega)
    have htw := symmDyckSmall_twiceLen_of_forall_horiz q.steps hall
    have h2 := q.toFreeBallotPath.twiceLen_eq
    change twiceLen q.steps = s - c at h2
    have hht := symmDyckSmall_pathHeight_eq_zero_of_forall_horiz q.steps hall
    have hqht := q.toFreeBallotPath.height_eq
    change pathHeight q.steps = (h : ℤ) at hqht
    apply SymmDyckMid.ext
    · dsimp only
      omega
    · dsimp only
      omega
    · dsimp only
      exact symmDyckSmall_lensToSteps_map_horizLenOrZero q.steps hall _ _
  right_inv
    | ⟨lens, hpos, hsum⟩ => by
      apply Subtype.ext
      dsimp only
      exact symmDyckSmall_map_horizLenOrZero_lensToSteps lens hpos _

/-- Strict prefix-sum list `(acc + l₁ - 1, acc + l₁ + l₂ - 1, ...)` for positive lengths `lᵢ`. -/
def symmDyckSmallPrefixSums (acc : ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: xs => (acc + x - 1) :: symmDyckSmallPrefixSums (acc + x) xs

/-- Successive-difference list recovering positive lengths from a strictly increasing list. -/
def symmDyckSmallDiffList (acc : ℕ) : List ℕ → List ℕ
  | [] => []
  | a :: as => (a + 1 - acc) :: symmDyckSmallDiffList (a + 1) as

theorem symmDyckSmall_mem_prefixSums_bounds {acc : ℕ} {lens : List ℕ}
    (hpos : ∀ x ∈ lens, 1 ≤ x) :
    ∀ y ∈ symmDyckSmallPrefixSums acc lens, acc ≤ y ∧ y < acc + lens.sum := by
  induction lens generalizing acc with
  | nil => simp [symmDyckSmallPrefixSums]
  | cons x xs ih =>
    intro y hy
    simp only [symmDyckSmallPrefixSums, List.mem_cons] at hy
    have hx := hpos x List.mem_cons_self
    rcases hy with rfl | hrest
    · simp only [List.sum_cons]; omega
    · have hih := ih (acc := acc + x) (fun z hz => hpos z (List.mem_cons_of_mem x hz)) y hrest
      simp only [List.sum_cons]; omega

theorem symmDyckSmall_pairwise_prefixSums {acc : ℕ} {lens : List ℕ}
    (hpos : ∀ x ∈ lens, 1 ≤ x) : (symmDyckSmallPrefixSums acc lens).Pairwise (· < ·) := by
  induction lens generalizing acc with
  | nil => simp [symmDyckSmallPrefixSums]
  | cons x xs ih =>
    rw [symmDyckSmallPrefixSums, List.pairwise_cons]
    refine ⟨fun y hy => ?_, ih (fun z hz => hpos z (List.mem_cons_of_mem x hz))⟩
    have hx := hpos x List.mem_cons_self
    have hyb := symmDyckSmall_mem_prefixSums_bounds
      (fun z hz => hpos z (List.mem_cons_of_mem x hz)) y hy
    omega

theorem symmDyckSmall_mem_diffList_pos {acc : ℕ} {as : List ℕ}
    (hpw : as.Pairwise (· < ·)) (hge : ∀ a ∈ as, acc ≤ a) :
    ∀ x ∈ symmDyckSmallDiffList acc as, 1 ≤ x := by
  induction as generalizing acc with
  | nil => simp [symmDyckSmallDiffList]
  | cons a rest ih =>
    intro x hx
    simp only [symmDyckSmallDiffList, List.mem_cons] at hx
    rcases List.pairwise_cons.mp hpw with ⟨hrel, hpw_rest⟩
    rcases hx with rfl | hrest
    · have ha := hge a List.mem_cons_self; omega
    · exact ih hpw_rest (fun b hb => hrel b hb) x hrest

theorem symmDyckSmall_sum_diffList_le {acc bound : ℕ} {as : List ℕ}
    (hacc : acc ≤ bound) (hpw : as.Pairwise (· < ·))
    (hge : ∀ a ∈ as, acc ≤ a) (hlt : ∀ a ∈ as, a < bound) :
    (symmDyckSmallDiffList acc as).sum + acc ≤ bound := by
  induction as generalizing acc with
  | nil => simpa [symmDyckSmallDiffList] using hacc
  | cons a rest ih =>
    rcases List.pairwise_cons.mp hpw with ⟨hrel, hpw_rest⟩
    have ha_ge := hge a List.mem_cons_self
    have ha_lt := hlt a List.mem_cons_self
    have hih := ih (acc := a + 1) (by omega) hpw_rest (fun b hb => hrel b hb)
      (fun b hb => hlt b (List.mem_cons_of_mem a hb))
    simp only [symmDyckSmallDiffList, List.sum_cons]
    omega

theorem symmDyckSmall_diffList_prefixSums {acc : ℕ} {lens : List ℕ}
    (hpos : ∀ x ∈ lens, 1 ≤ x) :
    symmDyckSmallDiffList acc (symmDyckSmallPrefixSums acc lens) = lens := by
  induction lens generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    have hx := hpos x List.mem_cons_self
    simp only [symmDyckSmallPrefixSums, symmDyckSmallDiffList]
    have hhead : acc + x - 1 + 1 - acc = x := by omega
    have hnext : acc + x - 1 + 1 = acc + x := by omega
    rw [hhead, hnext]
    exact congrArg (x :: ·) (ih fun y hy => hpos y (List.mem_cons_of_mem x hy))

theorem symmDyckSmall_prefixSums_diffList {acc : ℕ} {as : List ℕ}
    (hpw : as.Pairwise (· < ·)) (hge : ∀ a ∈ as, acc ≤ a) :
    symmDyckSmallPrefixSums acc (symmDyckSmallDiffList acc as) = as := by
  induction as generalizing acc with
  | nil => rfl
  | cons a rest ih =>
    rcases List.pairwise_cons.mp hpw with ⟨hrel, hpw_rest⟩
    have ha := hge a List.mem_cons_self
    simp only [symmDyckSmallDiffList, symmDyckSmallPrefixSums]
    have hhead : acc + (a + 1 - acc) - 1 = a := by omega
    have hnext : acc + (a + 1 - acc) = a + 1 := by omega
    rw [hhead, hnext]
    exact congrArg (a :: ·) (ih hpw_rest fun b hb => hrel b hb)

/-- Equivalence between positive integer lists with sum at most `n` and strictly increasing
sequences in `{0, ..., n - 1}`. -/
def symmDyckSmallPosListEquivSorted (n : ℕ) :
    { lens : List ℕ // (∀ x ∈ lens, 1 ≤ x) ∧ lens.sum ≤ n } ≃
      { l : List ℕ // l.Pairwise (· < ·) ∧ ∀ x ∈ l, x < n } where
  toFun x :=
    ⟨symmDyckSmallPrefixSums 0 x.1,
      symmDyckSmall_pairwise_prefixSums x.2.1,
      fun y hy => by
        have hb := symmDyckSmall_mem_prefixSums_bounds x.2.1 y hy
        omega⟩
  invFun y :=
    ⟨symmDyckSmallDiffList 0 y.1,
      symmDyckSmall_mem_diffList_pos y.2.1 (fun _ _ => Nat.zero_le _),
      by
        have hle := symmDyckSmall_sum_diffList_le (Nat.zero_le n) y.2.1
          (fun _ _ => Nat.zero_le _) y.2.2
        omega⟩
  left_inv x := Subtype.ext (symmDyckSmall_diffList_prefixSums x.2.1)
  right_inv y :=
    Subtype.ext (symmDyckSmall_prefixSums_diffList y.2.1 (fun _ _ => Nat.zero_le _))

/-- Convert a list of naturals bounded by `n` to the corresponding `Finset (Fin n)`. -/
def symmDyckSmallSortedToFinset (n : ℕ) (l : List ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun i : Fin n => i.1 ∈ l)

/-- Extract the strictly increasing list of natural indices in a `Finset (Fin n)`. -/
def symmDyckSmallFinsetToSorted (n : ℕ) (S : Finset (Fin n)) : List ℕ :=
  (List.range n).filter (fun x => if h : x < n then (⟨x, h⟩ : Fin n) ∈ S else false)

theorem symmDyckSmall_pairwise_finsetToSorted (n : ℕ) (S : Finset (Fin n)) :
    (symmDyckSmallFinsetToSorted n S).Pairwise (· < ·) :=
  List.pairwise_lt_range.sublist List.filter_sublist

theorem symmDyckSmall_mem_finsetToSorted_iff (n : ℕ) (S : Finset (Fin n)) (x : ℕ) :
    x ∈ symmDyckSmallFinsetToSorted n S ↔ ∃ h : x < n, (⟨x, h⟩ : Fin n) ∈ S := by
  simp only [symmDyckSmallFinsetToSorted, List.mem_filter, List.mem_range]
  constructor
  · rintro ⟨hx, hif⟩
    simp only [hx, ↓reduceDIte, decide_eq_true_eq] at hif
    exact ⟨hx, hif⟩
  · rintro ⟨hx, hmem⟩
    exact ⟨hx, by simp [hx, hmem]⟩

/-- Equivalence between strictly increasing lists in `{0, ..., n - 1}` and `Finset (Fin n)`. -/
def symmDyckSmallSortedEquivFinset (n : ℕ) :
    { l : List ℕ // l.Pairwise (· < ·) ∧ ∀ x ∈ l, x < n } ≃ Finset (Fin n) where
  toFun x := symmDyckSmallSortedToFinset n x.1
  invFun S :=
    ⟨symmDyckSmallFinsetToSorted n S,
      symmDyckSmall_pairwise_finsetToSorted n S,
      fun x hx => ((symmDyckSmall_mem_finsetToSorted_iff n S x).mp hx).1⟩
  left_inv x := by
    apply Subtype.ext
    set l' := symmDyckSmallFinsetToSorted n (symmDyckSmallSortedToFinset n x.1)
    have hl'_pw : l'.Pairwise (· < ·) := symmDyckSmall_pairwise_finsetToSorted n _
    have hl'_le : l'.Pairwise (· ≤ ·) := hl'_pw.imp Nat.le_of_lt
    have hl_le : x.1.Pairwise (· ≤ ·) := x.2.1.imp Nat.le_of_lt
    have hl'_nodup : l'.Nodup := List.nodup_iff_pairwise_ne.mpr (hl'_pw.imp Nat.ne_of_lt)
    have hl_nodup : x.1.Nodup := List.nodup_iff_pairwise_ne.mpr (x.2.1.imp Nat.ne_of_lt)
    have hmem : ∀ a, a ∈ l' ↔ a ∈ x.1 := by
      intro a
      rw [symmDyckSmall_mem_finsetToSorted_iff]
      simp only [symmDyckSmallSortedToFinset, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨_, ha⟩ => ha, fun ha => ⟨x.2.2 a ha, ha⟩⟩
    have hperm : List.Perm l' x.1 := (List.perm_ext_iff_of_nodup hl'_nodup hl_nodup).mpr hmem
    exact hperm.eq_of_pairwise' hl'_le hl_le
  right_inv S := by
    ext i
    simp only [symmDyckSmallSortedToFinset, Finset.mem_filter, Finset.mem_univ, true_and,
      symmDyckSmall_mem_finsetToSorted_iff]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨i.isLt, h⟩⟩

/-- Powerset bijection for small horizontal span (`s < K`): every symmetric `(s, K)`-Dyck path
consists solely of horizontal steps and corresponds to a subset of `Fin (s / 2)`. -/
def symmDyckSmallEquivPowerset (s K : ℕ) (hK : 1 ≤ K) (hsK : s < K) :
    SymmDyckPath s K ≃ Finset (Fin (s / 2)) :=
  ((symmDyckMidEquiv s K hK).trans (symmDyckSmallMidEquivPosList s K hsK)).trans
    ((symmDyckSmallPosListEquivSorted (s / 2)).trans (symmDyckSmallSortedEquivFinset (s / 2)))

/-! ### Sharpness Counterexamples for $\gamma$ and $\eta$ -/

private theorem isEmpty_freeBallotPath'_three_five_neg_one :
    IsEmpty (FreeBallotPath' 3 5 (-1)) :=
  ⟨fun p => by
    rcases (freeBallotPrimeEquiv 3 5 (-1)) p with ⟨⟨h⟩, _⟩ | ⟨l, q⟩
    · omega
    · have hp := l.2.1
      have h2l := l.2.2.2
      have ht := q.twiceLen_eq
      have hh := q.height_eq
      rcases hq : q.steps with _ | ⟨s, rest⟩
      · rw [hq] at hh; simp at hh
      · rw [hq, twiceLen_cons] at ht
        cases s with
        | up | down => simp at ht; omega
        | horiz l' hl'1 _ => simp at ht; omega⟩

/-- Explicit cardinality of `QOddSet 1 2` (equal to `1`), witnessing the sharpness of `k ≤ m` in
`gammaEquiv`. -/
theorem card_qOddSet_one_two : Fintype.card (QOddSet 1 2) = 1 := by
  have h1 : IsEmpty (FreeBallotPath' 0 5 0) := isEmpty_freeBallotPath'_zero (by omega) 0
  have h2 : IsEmpty (FreeBallotPath' 3 5 (-1)) := isEmpty_freeBallotPath'_three_five_neg_one
  let only : FreeBallotPath' 2 5 0 :=
    ⟨⟨[BallotStep.horiz 1 (by decide) (by decide)], by simp, by simp⟩,
     ⟨.horiz 1 (by decide) (by decide), rfl, by simp⟩⟩
  rw [Fintype.card_eq_one_iff]
  refine ⟨Sum.inl ⟨0, only⟩, fun x => ?_⟩
  rcases x with ⟨i, p⟩ | p
  · rcases i with ⟨_ | _ | _, hi⟩
    · apply congrArg Sum.inl
      refine Sigma.ext rfl (heq_of_eq ?_)
      apply Subtype.ext
      apply FreeBallotPath.ext
      rcases p with ⟨⟨steps, htw, hht⟩, hp⟩
      rcases steps with _ | ⟨s, rest⟩
      · simp at htw
      · cases s with
        | up =>
          obtain ⟨a, ha, hne⟩ := hp
          simp at ha
          exact absurd ha.symm hne
        | down => rw [twiceLen_cons] at htw; simp at htw; omega
        | horiz l hl1 hl5 =>
          rw [twiceLen_cons, BallotStep.twiceDx_horiz] at htw
          have hl : l = 1 := by omega
          subst hl
          rcases rest with _ | ⟨s', rest'⟩
          · rfl
          · rw [twiceLen_cons] at htw
            cases s' <;> simp at htw; omega
    · exact False.elim (h1.false p)
    · omega
  · exact False.elim (h2.false p)

/-- Counterexample showing `k ≤ m` is sharp in `gammaEquiv`: `QOddSet 1 2` has cardinality `1`
whereas `SymmDyckPath 2 5` contains at least two distinct paths (`H_2` and `H_1 H_1`). -/
theorem not_nonempty_gamma_one_two : IsEmpty (QOddSet 1 2 ≃ SymmDyckPath 2 5) :=
  ⟨fun e => by
    let p₁ : SymmDyckPath 2 5 :=
      ⟨⟨⟨[.horiz 2 (by decide) (by decide)], by decide, by decide⟩, by decide⟩, by decide⟩
    let p₂ : SymmDyckPath 2 5 :=
      ⟨⟨⟨[.horiz 1 (by decide) (by decide), .horiz 1 (by decide) (by decide)],
          by decide, by decide⟩, by decide⟩, by decide⟩
    have hlt : 1 < Fintype.card (SymmDyckPath 2 5) :=
      Fintype.one_lt_card_iff.mpr ⟨p₁, p₂, by decide⟩
    have heq := Fintype.card_congr e
    rw [card_qOddSet_one_two] at heq
    omega⟩

/-- Explicit cardinality of `QOddStarSet 1 0` (equal to `2`), witnessing the sharpness of `1 ≤ k`
in `etaEquiv`. -/
theorem card_qOddStarSet_one_zero : Fintype.card (QOddStarSet 1 0) = 2 := by
  let p₁ : FreeBallotPath' 3 1 (-1) :=
    ⟨⟨[.down, .up, .down], by decide, by decide⟩, ⟨.down, rfl, by decide⟩⟩
  let p₂ : FreeBallotPath' 3 1 (-1) :=
    ⟨⟨[.down, .down, .up], by decide, by decide⟩, ⟨.down, rfl, by decide⟩⟩
  have hne : (Sum.inr p₁ : QOddStarSet 1 0) ≠ Sum.inr p₂ := by decide
  have hall : ∀ x : QOddStarSet 1 0, x = Sum.inr p₁ ∨ x = Sum.inr p₂ := by
    rintro (⟨⟨⟨_, hlt⟩, _⟩, _⟩ | p)
    · omega
    · rcases p with ⟨⟨steps, htw, hht⟩, hp⟩
      rcases steps with _ | ⟨s₁, _ | ⟨s₂, _ | ⟨s₃, _ | ⟨s₄, rest⟩⟩⟩⟩
      · simp at htw
      · have h1 := BallotStep.eq_up_or_down_of_one s₁
        rcases h1 with rfl | rfl <;> simp at htw
      · have h1 := BallotStep.eq_up_or_down_of_one s₁
        have h2 := BallotStep.eq_up_or_down_of_one s₂
        rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> simp at htw
      · obtain ⟨a, ha, hne_a⟩ := hp
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at ha
        subst ha
        have hs₁ : s₁ = .down := by
          rcases BallotStep.eq_up_or_down_of_one s₁ with rfl | rfl
          · exact absurd rfl hne_a
          · rfl
        subst hs₁
        rcases BallotStep.eq_up_or_down_of_one s₂ with rfl | rfl <;>
          rcases BallotStep.eq_up_or_down_of_one s₃ with rfl | rfl
        · simp at hht
        · left; apply congrArg Sum.inr; apply Subtype.ext; apply FreeBallotPath.ext; rfl
        · right; apply congrArg Sum.inr; apply Subtype.ext; apply FreeBallotPath.ext; rfl
        · simp at hht
      · have h1 := BallotStep.eq_up_or_down_of_one s₁
        have h2 := BallotStep.eq_up_or_down_of_one s₂
        have h3 := BallotStep.eq_up_or_down_of_one s₃
        have h4 := BallotStep.eq_up_or_down_of_one s₄
        rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
          rcases h3 with rfl | rfl <;> rcases h4 with rfl | rfl <;>
          simp [twiceLen_cons] at htw <;> omega
  have heq : (Finset.univ : Finset (QOddStarSet 1 0)) = {Sum.inr p₁, Sum.inr p₂} := by
    ext x
    simp [hall x]
  rw [Fintype.card, heq, Finset.card_pair hne]

/-- Explicit cardinality of `SymmDyckPath 1 1` (equal to `1`), witnessing the sharpness of `1 ≤ k`
in `etaEquiv`. -/
theorem card_symmDyckPath_one_one : Fintype.card (SymmDyckPath 1 1) = 1 := by
  let only : SymmDyckPath 1 1 :=
    ⟨⟨⟨[.up, .down], by decide, by decide⟩, by decide⟩, by decide⟩
  rw [Fintype.card_eq_one_iff]
  refine ⟨only, fun p => ?_⟩
  apply Subtype.ext
  apply BallotPath.ext_steps
  have htw := p.1.toFreeBallotPath.twiceLen_eq
  have hht := p.1.toFreeBallotPath.height_eq
  have hnn := p.1.nonneg
  change twiceLen p.1.toFreeBallotPath.steps = 2 at htw
  change pathHeight p.1.toFreeBallotPath.steps = 0 at hht
  rcases hsteps : p.1.toFreeBallotPath.steps with _ | ⟨s₁, _ | ⟨s₂, _ | ⟨s₃, rest⟩⟩⟩
  · simp [hsteps] at htw
  · rw [hsteps] at htw
    rcases BallotStep.eq_up_or_down_of_one s₁ with rfl | rfl <;> simp at htw
  · rw [hsteps] at htw hht
    rcases BallotStep.eq_up_or_down_of_one s₁ with rfl | rfl <;>
      rcases BallotStep.eq_up_or_down_of_one s₂ with rfl | rfl
    · simp at hht
    · rfl
    · have h1 := hnn.take_height_nonneg 1
      rw [hsteps] at h1
      simp at h1
    · simp at hht
  · rw [hsteps] at htw
    rcases BallotStep.eq_up_or_down_of_one s₁ with rfl | rfl <;>
      rcases BallotStep.eq_up_or_down_of_one s₂ with rfl | rfl <;>
      rcases BallotStep.eq_up_or_down_of_one s₃ with rfl | rfl <;>
      simp [twiceLen_cons] at htw <;> omega

/-- Counterexample showing `1 ≤ k` is sharp in `etaEquiv`: `QOddStarSet 1 0` has cardinality `2`
whereas `SymmDyckPath 1 1` has cardinality `1`. -/
theorem not_nonempty_eta_zero_zero : IsEmpty (QOddStarSet 1 0 ≃ SymmDyckPath 1 1) :=
  ⟨fun e => by
    have heq := Fintype.card_congr e
    rw [card_qOddStarSet_one_zero, card_symmDyckPath_one_one] at heq
    omega⟩

/-- Emptiness of `QOddStarSet 1 2`, witnessing the sharpness of `k ≤ m + 1` in `etaEquiv`. -/
theorem isEmpty_qOddStarSet_one_two : IsEmpty (QOddStarSet 1 2) :=
  ⟨by
    have h1 : IsEmpty (FreeBallotPath' 0 5 0) := isEmpty_freeBallotPath'_zero (by omega) 0
    have h2 : IsEmpty (FreeBallotPath' 3 5 (-1)) := isEmpty_freeBallotPath'_three_five_neg_one
    rintro (⟨⟨⟨i, hi_lt⟩, hi1⟩, p⟩ | p)
    · have hi : i = 1 := by dsimp only at hi1; omega
      have hzero : 2 * (1 - i) = 0 := by omega
      exact h1.false ⟨p.1.castTwoS hzero, p.2⟩
    · exact h2.false p⟩

/-- Nonemptiness of `SymmDyckPath 1 5` (witnessed by `[H_1]`). -/
theorem nonempty_symmDyckPath_one_five : Nonempty (SymmDyckPath 1 5) :=
  ⟨⟨⟨⟨[.horiz 1 (by decide) (by decide)], by decide, by decide⟩, by decide⟩, by decide⟩⟩

/-- Counterexample showing `k ≤ m + 1` is sharp in `etaEquiv`: `QOddStarSet 1 2` is empty
whereas `SymmDyckPath 1 5` is nonempty. -/
theorem not_nonempty_eta_zero_two : IsEmpty (QOddStarSet 1 2 ≃ SymmDyckPath 1 5) :=
  ⟨fun e =>
    nonempty_symmDyckPath_one_five.elim fun p => isEmpty_qOddStarSet_one_two.false (e.symm p)⟩

end Papers.arxiv_1905_00570

end
