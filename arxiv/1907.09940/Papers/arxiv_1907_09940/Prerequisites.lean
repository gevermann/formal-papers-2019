module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Priyanka Roy, Geetanjali Panda, "On
   Critical Point for Functions with Bounded Parameters", arXiv:1907.09940v1,
   https://arxiv.org/abs/1907.09940. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.IntervalCalculus.Basic
public import PaperLib.Analysis.IntervalCalculus.MarkovDeriv
public import PaperLib.Analysis.IntervalCalculus.Multivariate

import Mathlib.Tactic.Linarith

/-!
# Interval Prerequisites and One-Dimensional Markov Calculus (`arXiv:1907.09940v1`, Section 2)

This module formalizes Section 2 ("Prerequisites") of Priyanka Roy and Geetanjali Panda,
*On Critical Point for Functions with Bounded Parameters* (`arXiv:1907.09940v1`), using
`PaperLib.Analysis.IntervalCalculus` on Mathlib's `NonemptyInterval ℝ`:

* Compact intervals `K(ℝ)` (`NonemptyInterval ℝ`), unordered intervals `[a ∨ b]`
  (`NonemptyInterval.unordered`), degenerate real embeddings `NonemptyInterval.pure r`,
  interval norm `‖a‖` and supremum metric `dist a b`.
* Componentwise interval orderings (`compStrictLe` `⪯ᵢ`, `compLt` `≺ᵢ`, and their dual relations
  `compStrictGe` `⪰ᵢ`, `compGt` `≻ᵢ`) and the Markov difference `markovSub` (`⊖ₘ`) with
  cancellation `a ⊖ₘ a = 0` and negation `0 ⊖ₘ a = (-1 : ℝ) • a = -a`.
* Sharp remainder characterization of one-dimensional Markov differentiability (Definition 1)
  together with counterexamples to the unscaled and Minkowski-additive remainder formulations, and
  Markov's Mean-Value Inclusion Theorem (Theorem 2.1).

## Main declarations

* `Papers.arxiv_1907_09940.compStrictGe`, `Papers.arxiv_1907_09940.compGt`.
* `Papers.arxiv_1907_09940.markovSub_self_and_zero_sub`.
* `Papers.arxiv_1907_09940.hasMarkovDerivAt_iff_remainder`.
* `Papers.arxiv_1907_09940.erratum1a_unscaled_remainder_not_diff`,
  `Papers.arxiv_1907_09940.erratum1a_additive_remainder_fails`.
* `Papers.arxiv_1907_09940.markovMeanValue_Icc_of_Ioo`.

## Source correspondence

* `arxiv-ieee.tex` (`arXiv:1907.09940v1`), Section 2:
  * lines 181–190 -> `NonemptyInterval.unordered`, `NonemptyInterval.compStrictLe`,
    `NonemptyInterval.compLt`, `compStrictGe`, `compGt`
  * Eq. (1) & lines 198–199 `(i)`–`(ii)` -> `NonemptyInterval.markovSub`,
    `markovSub_self_and_zero_sub`
  * Definition 1 and Eq. (2) -> `NonemptyInterval.HasMarkovDerivAt`,
    `hasMarkovDerivAt_iff_remainder`, `erratum1a_unscaled_remainder_not_diff`,
    `erratum1a_additive_remainder_fails`
  * Theorem 2.1 -> `markovMeanValue_Icc_of_Ioo`

## Formalization notes

* Definition 1 and Eq. (2) (lines 217–222): the alternative characterization drops `|h|` scaling
  on `E_{x₀}(h)` and uses Minkowski addition `=` + `+` instead of `⊖ₘ`; both are refuted in
  `erratum1a_unscaled_remainder_not_diff` and `erratum1a_additive_remainder_fails`, and replaced
  by `hasMarkovDerivAt_iff_remainder`. See `README.md` (`## Formalization Notes`).
-/

public section

open Filter Set Topology NonemptyInterval
open scoped NonemptyInterval

namespace Papers.arxiv_1907_09940

/-- Scoped infix notation `⊖ₘ` for `NonemptyInterval.markovSub`. -/
scoped infixl:65 " ⊖ₘ " => NonemptyInterval.markovSub
/-- Scoped infix notation `⪯ᵢ` for `NonemptyInterval.compStrictLe`. -/
scoped infix:50 " ⪯ᵢ " => NonemptyInterval.compStrictLe
/-- Scoped infix notation `≺ᵢ` for `NonemptyInterval.compLt`. -/
scoped infix:50 " ≺ᵢ " => NonemptyInterval.compLt

/-- Dual componentwise irreflexive interval ordering (`a ⪰ b`), defined as `b ⪯ᵢ a`. -/
@[expose] def compStrictGe (a b : NonemptyInterval ℝ) : Prop :=
  b ⪯ᵢ a

/-- Dual componentwise strict interval ordering (`a ≻ b`), defined as `b ≺ᵢ a`. -/
@[expose] def compGt (a b : NonemptyInterval ℝ) : Prop :=
  b ≺ᵢ a

/-- Scoped infix notation `⪰ᵢ` for `Papers.arxiv_1907_09940.compStrictGe`. -/
scoped infix:50 " ⪰ᵢ " => Papers.arxiv_1907_09940.compStrictGe
/-- Scoped infix notation `≻ᵢ` for `Papers.arxiv_1907_09940.compGt`. -/
scoped infix:50 " ≻ᵢ " => Papers.arxiv_1907_09940.compGt

@[simp]
theorem compStrictGe_iff (a b : NonemptyInterval ℝ) : a ⪰ᵢ b ↔ b ⪯ᵢ a := Iff.rfl

@[simp]
theorem compGt_iff (a b : NonemptyInterval ℝ) : a ≻ᵢ b ↔ b ≺ᵢ a := Iff.rfl

/-- Reflexivity cancellation and negation laws for the Markov difference: `a ⊖ₘ a = 0` and
`0 ⊖ₘ a = (-1 : ℝ) • a = -a`. -/
theorem markovSub_self_and_zero_sub (a : NonemptyInterval ℝ) :
    (a ⊖ₘ a = 0) ∧ (0 ⊖ₘ a = (-1 : ℝ) • a) ∧ ((-1 : ℝ) • a = -a) :=
  ⟨markovSub_self a, zero_markovSub a, neg_one_smul a⟩

/-- Remainder characterization of one-dimensional Markov differentiability: `f` has Markov
derivative `f'` at `x₀` if and only if there exists `E : ℝ → NonemptyInterval ℝ` with `E h → 0`
as `h → 0` such that `(f (x₀ + h) ⊖ₘ f x₀) ⊖ₘ (h • f') = |h| • E h` near `0`. -/
theorem hasMarkovDerivAt_iff_remainder {f : ℝ → NonemptyInterval ℝ}
    {f' : NonemptyInterval ℝ} {x₀ : ℝ} :
    HasMarkovDerivAt f f' x₀ ↔
      ∃ E : ℝ → NonemptyInterval ℝ, Tendsto E (𝓝 0) (𝓝 0) ∧
        ∀ᶠ h in 𝓝 0, markovSub (markovSub (f (x₀ + h)) (f x₀)) (h • f') = |h| • E h :=
  hasMarkovDerivAt_iff_markovSub_remainder

/-- Counterexample showing that an unscaled additive remainder condition
`f h ⊖ₘ f 0 = h • 0 + E h` (`E h → 0`) does not imply Markov differentiability at `0`:
`t ↦ pure |t|` is continuous and satisfies the unscaled condition yet fails
`MarkovDifferentiableAt f 0`. -/
theorem erratum1a_unscaled_remainder_not_diff :
    ∃ f : ℝ → NonemptyInterval ℝ, Continuous f ∧
      (∃ E : ℝ → NonemptyInterval ℝ, Tendsto E (𝓝 0) (𝓝 0) ∧
        ∀ h, markovSub (f h) (f 0) = h • 0 + E h) ∧
      ¬ MarkovDifferentiableAt f 0 :=
  exists_continuous_not_hasMarkovDerivAt

/-- Counterexample showing that a Minkowski-additive remainder equality `f h ⊖ₘ f 0 = h • f'(0) + E`
fails even for smooth Markov differentiable functions: `f t = [0, t² + t + 1]` is Markov
differentiable at `0` with `f'(0) = [0, 1]`, yet for every `h ∈ (-1, 0)` no `E : NonemptyInterval ℝ`
satisfies `f h ⊖ₘ f 0 = h • f'(0) + E`. -/
theorem erratum1a_additive_remainder_fails :
    ∃ (f : ℝ → NonemptyInterval ℝ) (f' : NonemptyInterval ℝ),
      HasMarkovDerivAt f f' 0 ∧
      ∀ h ∈ Ioo (-1 : ℝ) 0, ¬ ∃ E : NonemptyInterval ℝ, markovSub (f h) (f 0) = h • f' + E :=
  exists_hasMarkovDerivAt_no_add_remainder

/-- **Markov's Mean-Value Inclusion Theorem**: if `p < q`, `f : ℝ → NonemptyInterval ℝ` is
continuous on `[p, q]`, and `f` has Markov derivative `f' ξ` at every `ξ ∈ (p, q)`, then
`f q ⊖ₘ f p ⊆ ⋃ ξ ∈ [p, q], (q - p) • f' ξ`. -/
theorem markovMeanValue_Icc_of_Ioo {f f' : ℝ → NonemptyInterval ℝ} {p q : ℝ}
    (hpq : p < q) (hc : ContinuousOn f (Icc p q))
    (hd : ∀ ξ ∈ Ioo p q, HasMarkovDerivAt f (f' ξ) ξ) :
    ((markovSub (f q) (f p) : NonemptyInterval ℝ) : Set ℝ) ⊆
      ⋃ ξ ∈ Icc p q, (((q - p) • f' ξ : NonemptyInterval ℝ) : Set ℝ) := by
  intro z hz
  obtain ⟨ξ, hξ, hzξ⟩ := mem_iUnion₂.mp (markovSub_subset_iUnion_smul_markovDeriv_Ioo hpq hc hd hz)
  exact mem_iUnion₂.mpr ⟨ξ, Ioo_subset_Icc_self hξ, hzξ⟩

end Papers.arxiv_1907_09940
