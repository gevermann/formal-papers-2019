module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kean Fallon, Colin Giles, Hunter Rehm, Simon Wagner, Nathan Warnberg, "Rainbow numbers of [n] for
sum_{i=1}^{k-1} x_i = x_k", arXiv:1901.08613 (Australasian Journal of Combinatorics 77(1) (2020),
1-8), https://arxiv.org/abs/1901.08613. Original paper copyright (c) 2019-2020 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Data.Rat.Floor
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Papers.arxiv_1901_08613.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# General Lower Bound for $\sum_{i=1}^{k-1} x_i = x_k$

Formalizes the first part of Section 3 of Fallon, Giles, Rehm, Wagner, and
Warnberg, *Rainbow numbers of $[n]$ for $\sum_{i=1}^{k-1} x_i = x_k$* (arXiv:1901.08613;
*Australasian Journal of Combinatorics* 77(1) (2020), 1–8): Lemma 3.1, Theorem 3.2,
and Corollary 3.3.

## Main declarations

- `Papers.arxiv_1901_08613.minsThreshold`: the ceiling expression
  $L = \left\lceil \frac{2n - \ell(\ell - 1)}{2\ell} \right\rceil$ (with rational and real
  equivalences).
- `Papers.arxiv_1901_08613.minLastFeasible`, `Papers.arxiv_1901_08613.maxFirstFeasible`,
  `Papers.arxiv_1901_08613.maxFirstFeasible_eq_max_one_minsThreshold`,
  `Papers.arxiv_1901_08613.maxFirstFeasible_eq_minsThreshold`: sharp repaired forms of
  Lemma 3.1 for all $2 \le \ell \le n$ and for $\ell(\ell - 1)/2 < n$.
- `Papers.arxiv_1901_08613.lemma_three_one_counterexample`: compiling counterexample at
  $\ell = 3, n = 3$ showing why $\ell(\ell - 1)/2 < n$ (or $\max(1, \cdot)$) is required in
  Lemma 3.1.
- `Papers.arxiv_1901_08613.lowerBoundColoring`,
  `Papers.arxiv_1901_08613.isExactColoring_lowerBoundColoring`,
  `Papers.arxiv_1901_08613.not_hasRainbowSolution_lowerBoundColoring`: the extremal lower-bound
  coloring assigning color $0$ (`1` in 1-based indexing) to $[1, L - 1]$ and distinct colors
  $x - L + 1$ (`x - L + 2` in 1-based indexing) to $x \in [L, n]$.
- `Papers.arxiv_1901_08613.rainbowNumber_schurEq_ge_of_le`,
  `Papers.arxiv_1901_08613.rainbowNumber_schurEq_ge`: Theorem 3.2 for all $k \ge 4$.
- `Papers.arxiv_1901_08613.theorem_three_two_proof_sum_eq_n_witness`: witness at $k = 4, n = 9$
  showing that the sum of $\ell = k - 2$ elements $\ge L$ can equal $n$ rather than strictly
  exceeding $n$ (repaired in `not_hasRainbowSolution_lowerBoundColoring` by adding the remaining
  summand $\ge 1$).
- `Papers.arxiv_1901_08613.le_rainbowNumber_schurEq_four`,
  `Papers.arxiv_1901_08613.natFloor_half_add_seven_le_rainbowNumber`: Corollary 3.3 proving
  $\lfloor (n + 7) / 2 \rfloor \le \mathrm{rb}([n], x_1 + x_2 + x_3 = x_4)$ for all $n \ge 5$.

## Source correspondence

- Lemma 3.1 (`main.tex` lines 254–287): `minsThreshold`, `minLastFeasible`,
  `maxFirstFeasible`, `maxFirstFeasible_eq_max_one_minsThreshold`,
  `maxFirstFeasible_eq_minsThreshold`, `lemma_three_one_counterexample`.
- Theorem 3.2 (`main.tex` lines 296–322): `lowerBoundColoring`,
  `isExactColoring_lowerBoundColoring`, `not_hasRainbowSolution_lowerBoundColoring`,
  `rainbowNumber_schurEq_ge_of_le`, `rainbowNumber_schurEq_ge`,
  `theorem_three_two_proof_sum_eq_n_witness`.
- Corollary 3.3 (`main.tex` lines 335–339):
  `le_rainbowNumber_schurEq_four`, `natFloor_half_add_seven_le_rainbowNumber`.

## Formalization notes

- Lemma 3.1 (`main.tex` lines 254–258) omits the lower threshold $\ell(\ell - 1)/2 < n$: at
  $\ell = 3, n = 3$, the unique feasible subset $\{1, 2, 3\} \subseteq [3]$ has $b_3 = 3$ and
  $b_1 = 1$, whereas $\lceil (2 \cdot 3 - 3 \cdot 2) / (2 \cdot 3) \rceil = 0 \ne 1$
  (`lemma_three_one_counterexample`). The sharp formula for $2 \le \ell \le n$ is
  $\max(1, \lceil (2n - \ell(\ell-1))/(2\ell) \rceil)$
  (`maxFirstFeasible_eq_max_one_minsThreshold`), matching the paper whenever
  $\ell(\ell - 1)/2 < n$ (`maxFirstFeasible_eq_minsThreshold`).
- Theorem 3.2 (`main.tex` line 320) writes that $\ell = k - 2$ elements greater than $L$ have sum
  $> n$; in fact elements outside color $1$ satisfy $\ge L$ and at $k = 4, n = 9$ ($\ell = 2,
  L = 4$) we have $4 + 5 = 9 = n$ (`theorem_three_two_proof_sum_eq_n_witness`), with the strict
  contradiction $> n$ coming from the remaining summand $\ge 1$.
-/

@[expose] public section

namespace Papers.arxiv_1901_08613

/-! ### Threshold $L = \lceil (2n - \ell(\ell - 1)) / (2\ell) \rceil$ and Lemma 3.1 -/

section MinsLemma

/-- The integer ceiling $L(\ell, n) = \left\lceil \frac{2n - \ell(\ell - 1)}{2\ell} \right\rceil$
giving the lower threshold for feasible strictly increasing `ℓ`-tuples in `[n]`. -/
def minsThreshold (ℓ n : ℕ) : ℤ :=
  Int.ceil ((2 * (n : ℚ) - (ℓ : ℚ) * ((ℓ : ℚ) - 1)) / (2 * (ℓ : ℚ)))

theorem minsThreshold_def (ℓ n : ℕ) :
    minsThreshold ℓ n =
      Int.ceil ((2 * (n : ℚ) - (ℓ : ℚ) * ((ℓ : ℚ) - 1)) / (2 * (ℓ : ℚ))) :=
  rfl

theorem minsThreshold_eq_real_ceil (ℓ n : ℕ) :
    minsThreshold ℓ n =
      Int.ceil ((2 * (n : ℝ) - (ℓ : ℝ) * ((ℓ : ℝ) - 1)) / (2 * (ℓ : ℝ))) := by
  rw [minsThreshold_def]
  symm
  let q : ℚ := (2 * (n : ℚ) - (ℓ : ℚ) * ((ℓ : ℚ) - 1)) / (2 * (ℓ : ℚ))
  have hcast :
      ((2 * (n : ℝ) - (ℓ : ℝ) * ((ℓ : ℝ) - 1)) / (2 * (ℓ : ℝ))) = (q : ℝ) := by
    dsimp [q]; push_cast; ring
  rw [hcast, Int.ceil_eq_iff]
  have h1q : (Int.ceil q : ℚ) < q + 1 := Int.ceil_lt_add_one q
  have h1r : ((Int.ceil q : ℤ) : ℝ) - 1 < (q : ℝ) := by
    exact_mod_cast (by linarith : (Int.ceil q : ℚ) - 1 < q)
  have h2r : (q : ℝ) ≤ ((Int.ceil q : ℤ) : ℝ) := by exact_mod_cast Int.le_ceil q
  exact ⟨h1r, h2r⟩

/-- Inequality characterization of `minsThreshold ℓ n` for `1 ≤ ℓ`. -/
theorem minsThreshold_le_iff {ℓ n : ℕ} (hℓ : 1 ≤ ℓ) (z : ℤ) :
    minsThreshold ℓ n ≤ z ↔ 2 * (n : ℤ) - (ℓ : ℤ) * ((ℓ : ℤ) - 1) ≤ 2 * (ℓ : ℤ) * z := by
  rw [minsThreshold_def, Int.ceil_le]
  have hden : (0 : ℚ) < 2 * (ℓ : ℚ) := by positivity
  rw [div_le_iff₀ hden, mul_comm (z : ℚ)]
  have hq :
      (2 * (n : ℚ) - (ℓ : ℚ) * ((ℓ : ℚ) - 1) ≤ 2 * (ℓ : ℚ) * (z : ℚ)) ↔
        (((2 * (n : ℤ) - (ℓ : ℤ) * ((ℓ : ℤ) - 1) : ℤ) : ℚ) ≤
          ((2 * (ℓ : ℤ) * z : ℤ) : ℚ)) := by
    push_cast
    rfl
  rw [hq, Int.cast_le]

theorem minsThreshold_two (n : ℕ) : minsThreshold 2 n = ((n / 2 : ℕ) : ℤ) := by
  apply le_antisymm
  · rw [minsThreshold_le_iff (by omega)]
    omega
  · by_contra hlt
    have hle : minsThreshold 2 n ≤ ((n / 2 : ℕ) : ℤ) - 1 := by omega
    rw [minsThreshold_le_iff (by omega)] at hle
    omega

theorem one_le_minsThreshold_iff {ℓ n : ℕ} (hℓ : 2 ≤ ℓ) :
    1 ≤ minsThreshold ℓ n ↔ ℓ * (ℓ - 1) / 2 < n := by
  have h0 : minsThreshold ℓ n ≤ 0 ↔ 2 * (n : ℤ) ≤ (ℓ : ℤ) * ((ℓ : ℤ) - 1) := by
    rw [minsThreshold_le_iff (by omega)]
    omega
  have h1 : (ℓ : ℤ) * ((ℓ : ℤ) - 1) = ((ℓ * (ℓ - 1) : ℕ) : ℤ) := by
    have : 1 ≤ ℓ := by omega
    zify [this]
  have heven : 2 ∣ ℓ * (ℓ - 1) := (Nat.even_mul_pred_self ℓ).two_dvd
  have hdiv : 2 * (ℓ * (ℓ - 1) / 2) = ℓ * (ℓ - 1) := Nat.mul_div_cancel' heven
  constructor <;> intro h
  · by_contra hle
    have : minsThreshold ℓ n ≤ 0 := h0.2 (by omega)
    omega
  · by_contra hlt
    have hle0 : minsThreshold ℓ n ≤ 0 := by omega
    have h2n := h0.1 hle0
    omega

/-- For `k ≥ 4` and `k * (k - 1) / 2 ≤ n`, the threshold `minsThreshold (k - 2) n` is at least
`3`. -/
theorem three_le_minsThreshold_of_tri {k n : ℕ} (hk : 4 ≤ k) (hn : k * (k - 1) / 2 ≤ n) :
    3 ≤ minsThreshold (k - 2) n := by
  by_contra hlt
  have hle : minsThreshold (k - 2) n ≤ 2 := by omega
  rw [minsThreshold_le_iff (by omega)] at hle
  have heven : 2 ∣ k * (k - 1) := (Nat.even_mul_pred_self k).two_dvd
  have h2n : k * (k - 1) ≤ 2 * n := by
    rcases heven with ⟨q, hq⟩
    rw [hq] at hn ⊢
    omega
  zify [show 2 ≤ k by omega, show 1 ≤ k by omega] at h2n
  have hmul : ((k - 2 : ℕ) : ℤ) = (k : ℤ) - 2 := by omega
  rw [hmul] at hle
  linarith

/-- For `k ≥ 4`, `minsThreshold (k - 2) n ≤ n`. -/
theorem minsThreshold_le_n_of_tri {k n : ℕ} (hk : 4 ≤ k) :
    minsThreshold (k - 2) n ≤ n := by
  rw [minsThreshold_le_iff (by omega)]
  have hk2 : (2 : ℤ) ≤ ((k - 2 : ℕ) : ℤ) := by exact_mod_cast (by omega : 2 ≤ k - 2)
  have hpos : (0 : ℤ) ≤ ((k - 2 : ℕ) : ℤ) * (((k - 2 : ℕ) : ℤ) - 1) := by nlinarith
  have hkn : 2 * (n : ℤ) ≤ 2 * ((k - 2 : ℕ) : ℤ) * (n : ℤ) := by nlinarith
  linarith

/-- Helper identity for the sum of `ℓ` consecutive naturals `a, a+1, ..., a+ℓ-1`. -/
private theorem sum_add_fin (ℓ a : ℕ) :
    2 * ∑ i : Fin ℓ, (a + i.1) = 2 * ℓ * a + ℓ * (ℓ - 1) := by
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul,
    Fin.sum_univ_eq_sum_range (fun x ↦ x) ℓ, mul_add,
    mul_comm 2 (∑ x ∈ Finset.range ℓ, x), Finset.sum_range_id_mul_two]
  ring

/-- Helper lower bound: any `Finset ℕ` of size `ℓ` whose elements are all `≥ L` has sum at least
`ℓ * L + ℓ * (ℓ - 1) / 2` (in doubled form: `2 * ∑ x ∈ S, x ≥ 2 * ℓ * L + ℓ * (ℓ - 1)`). -/
private theorem two_mul_sum_ge_of_card_of_ge {S : Finset ℕ} {ℓ L : ℕ} (hcard : S.card = ℓ)
    (hge : ∀ x ∈ S, L ≤ x) :
    2 * ℓ * L + ℓ * (ℓ - 1) ≤ 2 * ∑ x ∈ S, x := by
  let f := S.orderEmbOfFin hcard
  have hf_ge : ∀ m (hm : m < ℓ), L + m ≤ f ⟨m, hm⟩ := by
    intro m
    induction m with
    | zero =>
      intro hm
      exact hge _ (S.orderEmbOfFin_mem hcard ⟨0, hm⟩)
    | succ m ih =>
      intro hm
      have hm' : m < ℓ := by omega
      have hlt := f.strictMono (show (⟨m, hm'⟩ : Fin ℓ) < ⟨m + 1, hm⟩ from by simp [Fin.lt_def])
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih hm') hlt)
  have hsum_eq : ∑ x ∈ S, x = ∑ i : Fin ℓ, f i := by
    rw [← Finset.image_orderEmbOfFin_univ S hcard, Finset.sum_image]
    intro _ _ _ _ h
    exact f.injective h
  have hsum_le : ∑ i : Fin ℓ, (L + i.1) ≤ ∑ x ∈ S, x := by
    rw [hsum_eq]
    exact Finset.sum_le_sum fun i _ ↦ hf_ge i.1 i.2
  calc 2 * ℓ * L + ℓ * (ℓ - 1) = 2 * ∑ i : Fin ℓ, (L + i.1) := (sum_add_fin ℓ L).symm
    _ ≤ 2 * ∑ x ∈ S, x := Nat.mul_le_mul_left 2 hsum_le

/-- Feasible strictly increasing `ℓ`-tuples in `[n]` with sum `≥ n`. -/
def IsFeasibleTuple (ℓ n : ℕ) (b : Fin ℓ → ℕ) : Prop :=
  (∀ i : Fin ℓ, b i ∈ Finset.Icc 1 n) ∧ StrictMono b ∧ n ≤ ∑ i : Fin ℓ, b i

theorem isFeasibleTuple_def (ℓ n : ℕ) (b : Fin ℓ → ℕ) :
    IsFeasibleTuple ℓ n b ↔
      (∀ i : Fin ℓ, b i ∈ Finset.Icc 1 n) ∧ StrictMono b ∧ n ≤ ∑ i : Fin ℓ, b i :=
  Iff.rfl

@[simp, grind =]
theorem isFeasibleTuple_iff {ℓ n : ℕ} {b : Fin ℓ → ℕ} :
    IsFeasibleTuple ℓ n b ↔
      (∀ i : Fin ℓ, b i ∈ Finset.Icc 1 n) ∧ StrictMono b ∧ n ≤ ∑ i : Fin ℓ, b i :=
  Iff.rfl

/-- Minimum value of `b_{ℓ-1}` among all feasible tuples `b : Fin ℓ → ℕ` in `[n]`. -/
noncomputable def minLastFeasible (ℓ n : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ b : Fin ℓ → ℕ, IsFeasibleTuple ℓ n b ∧
    ∃ hℓ : 0 < ℓ, b ⟨ℓ - 1, Nat.sub_lt hℓ Nat.zero_lt_one⟩ = m}

theorem minLastFeasible_def (ℓ n : ℕ) :
    minLastFeasible ℓ n =
      sInf {m : ℕ | ∃ b : Fin ℓ → ℕ, IsFeasibleTuple ℓ n b ∧
        ∃ hℓ : 0 < ℓ, b ⟨ℓ - 1, Nat.sub_lt hℓ Nat.zero_lt_one⟩ = m} :=
  rfl

/-- Maximum value of `b_0` among feasible tuples achieving `b_{ℓ-1} = minLastFeasible ℓ n`. -/
noncomputable def maxFirstFeasible (ℓ n : ℕ) : ℕ :=
  sSup {a : ℕ | ∃ b : Fin ℓ → ℕ, IsFeasibleTuple ℓ n b ∧
    ∃ hℓ : 0 < ℓ, b ⟨ℓ - 1, Nat.sub_lt hℓ Nat.zero_lt_one⟩ = minLastFeasible ℓ n ∧
      b ⟨0, hℓ⟩ = a}

theorem maxFirstFeasible_def (ℓ n : ℕ) :
    maxFirstFeasible ℓ n =
      sSup {a : ℕ | ∃ b : Fin ℓ → ℕ, IsFeasibleTuple ℓ n b ∧
        ∃ hℓ : 0 < ℓ, b ⟨ℓ - 1, Nat.sub_lt hℓ Nat.zero_lt_one⟩ = minLastFeasible ℓ n ∧
          b ⟨0, hℓ⟩ = a} :=
  rfl

private lemma feasible_consec {ℓ n b₁ : ℕ} (hb₁ : 1 ≤ b₁)
    (hb_end : b₁ + ℓ - 1 ≤ n) (hmin : n ≤ ℓ * b₁ + ℓ * (ℓ - 1) / 2) :
    IsFeasibleTuple ℓ n (fun i : Fin ℓ ↦ b₁ + i.1) := by
  refine ⟨fun i ↦ ?_, fun i j hij ↦ Nat.add_lt_add_left hij b₁, ?_⟩
  · dsimp only
    have hi : i.1 < ℓ := i.isLt
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · dsimp only
    have hsum := sum_add_fin ℓ b₁
    set P := ℓ * b₁
    set T := ℓ * (ℓ - 1) / 2
    have heven : 2 ∣ ℓ * (ℓ - 1) := (Nat.even_mul_pred_self ℓ).two_dvd
    have hdiv : 2 * T = ℓ * (ℓ - 1) := Nat.mul_div_cancel' heven
    have h2 : 2 * ∑ i : Fin ℓ, (b₁ + i.1) = 2 * P + 2 * T := by
      rw [hsum, hdiv]; ring
    omega

private lemma minsThreshold_sum_and_end {ℓ n : ℕ} (hℓ : 2 ≤ ℓ) (hn : ℓ ≤ n) :
    let b₁ := max 1 (minsThreshold ℓ n).toNat
    n ≤ ℓ * b₁ + ℓ * (ℓ - 1) / 2 ∧ b₁ + ℓ - 1 ≤ n := by
  set b₁ := max 1 (minsThreshold ℓ n).toNat
  have hb₁_pos : 1 ≤ b₁ := le_max_left _ _
  have heven : 2 ∣ ℓ * (ℓ - 1) := (Nat.even_mul_pred_self ℓ).two_dvd
  have hdiv : 2 * (ℓ * (ℓ - 1) / 2) = ℓ * (ℓ - 1) := Nat.mul_div_cancel' heven
  have h_sum_ge : n ≤ ℓ * b₁ + ℓ * (ℓ - 1) / 2 := by
    have hb₁_ge_int : minsThreshold ℓ n ≤ (b₁ : ℤ) := by
      have : (minsThreshold ℓ n).toNat ≤ b₁ := le_max_right _ _
      omega
    have hmul_int := (minsThreshold_le_iff (by omega) (b₁ : ℤ)).1 hb₁_ge_int
    have h2 : 2 * n ≤ 2 * (ℓ * b₁) + ℓ * (ℓ - 1) := by
      have : 1 ≤ ℓ := by omega
      zify [this] at *
      linarith
    omega
  refine ⟨h_sum_ge, ?_⟩
  by_cases h1 : minsThreshold ℓ n ≤ 1
  · have hb1_eq : b₁ = 1 := by
      have : (minsThreshold ℓ n).toNat ≤ 1 := by omega
      omega
    rw [hb1_eq]; omega
  · have hle_b1 : ¬ minsThreshold ℓ n ≤ (b₁ : ℤ) - 1 := by
      have : 1 < minsThreshold ℓ n := not_le.mp h1
      have : b₁ = (minsThreshold ℓ n).toNat := by omega
      omega
    rw [minsThreshold_le_iff (by omega)] at hle_b1
    have h2n_gt : 2 * (ℓ * (b₁ - 1)) + ℓ * (ℓ - 1) < 2 * n := by
      have : 1 ≤ ℓ := by omega
      zify [this, hb₁_pos] at *
      linarith
    set M := ℓ * (b₁ - 1)
    set T := ℓ * (ℓ - 1) / 2
    have hsub_lt : M + T < n := by omega
    have h_l_mul : 2 * (b₁ - 1) ≤ M := Nat.mul_le_mul_right _ hℓ
    have h_tri : ℓ - 1 ≤ T + 1 := by
      have : 2 * (ℓ - 1) ≤ ℓ * (ℓ - 1) := Nat.mul_le_mul_right _ hℓ
      omega
    omega

/-- Exact value of `minLastFeasible ℓ n` for `2 ≤ ℓ ≤ n`. -/
theorem minLastFeasible_eq {ℓ n : ℕ} (hℓ : 2 ≤ ℓ) (hn : ℓ ≤ n) :
    minLastFeasible ℓ n = max 1 (minsThreshold ℓ n).toNat + ℓ - 1 := by
  set b₁ := max 1 (minsThreshold ℓ n).toNat
  have hb₁_pos : 1 ≤ b₁ := le_max_left _ _
  obtain ⟨h_sum_ge, hb_end⟩ := minsThreshold_sum_and_end hℓ hn
  have heven : 2 ∣ ℓ * (ℓ - 1) := (Nat.even_mul_pred_self ℓ).two_dvd
  have hdiv : 2 * (ℓ * (ℓ - 1) / 2) = ℓ * (ℓ - 1) := Nat.mul_div_cancel' heven
  have hfeas : IsFeasibleTuple ℓ n (fun i : Fin ℓ ↦ b₁ + i.1) :=
    feasible_consec hb₁_pos hb_end h_sum_ge
  apply le_antisymm
  · refine Nat.sInf_le ⟨fun i : Fin ℓ ↦ b₁ + i.1, hfeas, by omega, ?_⟩
    simp only
    omega
  · refine le_csInf ⟨b₁ + ℓ - 1, fun i ↦ b₁ + i.1, hfeas, by omega, by simp; omega⟩ ?_
    rintro m ⟨b, ⟨hbIcc, hbMono, hbsum⟩, _, rfl⟩
    by_contra hlt
    have hlast_le : b ⟨ℓ - 1, by omega⟩ ≤ b₁ + ℓ - 2 := by omega
    have hb_le : ∀ i : Fin ℓ, b i ≤ (b₁ - 1) + i.1 := by
      intro i
      have hinc : ∀ d (hd : i.1 + d < ℓ), b i + d ≤ b ⟨i.1 + d, hd⟩ := by
        intro d
        induction d with
        | zero => intro _; simp
        | succ d ih =>
          intro hd
          have hd' : i.1 + d < ℓ := by omega
          have hstep : b ⟨i.1 + d, hd'⟩ < b ⟨i.1 + (d + 1), hd⟩ :=
            hbMono (Fin.lt_def.mpr (by simp))
          have ih' := ih hd'
          omega
      have hsub := hinc (ℓ - 1 - i.1) (by omega)
      have hidx : (⟨i.1 + (ℓ - 1 - i.1), by omega⟩ : Fin ℓ) = ⟨ℓ - 1, by omega⟩ :=
        Fin.ext (by simp; omega)
      rw [hidx] at hsub
      omega
    have hsum_le : ∑ i : Fin ℓ, b i ≤ ∑ i : Fin ℓ, ((b₁ - 1) + i.1) :=
      Finset.sum_le_sum fun i _ ↦ hb_le i
    have hsum_add := sum_add_fin ℓ (b₁ - 1)
    by_cases h1 : minsThreshold ℓ n ≤ 1
    · have hb1_eq : b₁ = 1 := by
        have : (minsThreshold ℓ n).toNat ≤ 1 := by omega
        omega
      have hb_pos : 1 ≤ b ⟨0, by omega⟩ := (Finset.mem_Icc.mp (hbIcc ⟨0, by omega⟩)).1
      have hmono_all : ∀ k (hk : k < ℓ), b ⟨0, by omega⟩ + k ≤ b ⟨k, hk⟩ := by
        intro k
        induction k with
        | zero => intro _; simp
        | succ k ih =>
          intro hk
          have hk' : k < ℓ := by omega
          have hstep : b ⟨k, hk'⟩ < b ⟨k + 1, hk⟩ :=
            hbMono (Fin.lt_def.mpr (by simp))
          have := ih hk'
          omega
      have := hmono_all (ℓ - 1) (by omega)
      omega
    · have hle_b1 : ¬ minsThreshold ℓ n ≤ (b₁ : ℤ) - 1 := by
        have : 1 < minsThreshold ℓ n := not_le.mp h1
        have : b₁ = (minsThreshold ℓ n).toNat := by omega
        omega
      rw [minsThreshold_le_iff (by omega)] at hle_b1
      have h2n_gt : 2 * (ℓ * (b₁ - 1)) + ℓ * (ℓ - 1) < 2 * n := by
        have : 1 ≤ ℓ := by omega
        zify [this, hb₁_pos] at *
        linarith
      have h2_sum : 2 * ∑ i : Fin ℓ, b i ≤ 2 * (ℓ * (b₁ - 1)) + ℓ * (ℓ - 1) := by
        have := Nat.mul_le_mul_left 2 hsum_le
        linarith
      omega

/-- For all $2 \le \ell \le n$, the maximum first element `b_0` among feasible strictly increasing
`ℓ`-tuples achieving the minimum last element `b_{ℓ-1}` equals
$\max(1, \lceil (2n - \ell(\ell - 1)) / (2\ell) \rceil)$. -/
theorem maxFirstFeasible_eq_max_one_minsThreshold {ℓ n : ℕ} (hℓ : 2 ≤ ℓ) (hn : ℓ ≤ n) :
    maxFirstFeasible ℓ n = max 1 (minsThreshold ℓ n).toNat := by
  set b₁ := max 1 (minsThreshold ℓ n).toNat
  have hb₁_pos : 1 ≤ b₁ := le_max_left _ _
  have hmin_last := minLastFeasible_eq hℓ hn
  obtain ⟨h_sum_ge, hb_end⟩ := minsThreshold_sum_and_end hℓ hn
  have hmem : b₁ ∈ {a : ℕ | ∃ b : Fin ℓ → ℕ, IsFeasibleTuple ℓ n b ∧
      ∃ hℓ' : 0 < ℓ, b ⟨ℓ - 1, Nat.sub_lt hℓ' Nat.zero_lt_one⟩ = minLastFeasible ℓ n ∧
        b ⟨0, hℓ'⟩ = a} := by
    refine ⟨fun i : Fin ℓ ↦ b₁ + i.1, feasible_consec hb₁_pos hb_end h_sum_ge,
      by omega, ?_, ?_⟩
    · simp only [hmin_last]
      omega
    · simp
  have hbdd : BddAbove {a : ℕ | ∃ b : Fin ℓ → ℕ, IsFeasibleTuple ℓ n b ∧
      ∃ hℓ' : 0 < ℓ, b ⟨ℓ - 1, Nat.sub_lt hℓ' Nat.zero_lt_one⟩ = minLastFeasible ℓ n ∧
        b ⟨0, hℓ'⟩ = a} :=
    ⟨n, fun a ⟨b, ⟨hbIcc, _, _⟩, hℓ', _, ha⟩ ↦ ha ▸ (Finset.mem_Icc.mp (hbIcc ⟨0, hℓ'⟩)).2⟩
  apply le_antisymm
  · refine csSup_le ⟨b₁, hmem⟩ ?_
    rintro a ⟨b, ⟨_, hbMono, _⟩, hℓ', hlast, rfl⟩
    have hinc : ∀ k (hk : k < ℓ), b ⟨0, hℓ'⟩ + k ≤ b ⟨k, hk⟩ := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        have hk' : k < ℓ := by omega
        have := hbMono (show (⟨k, hk'⟩ : Fin ℓ) < ⟨k + 1, hk⟩ from by simp [Fin.lt_def])
        have := ih hk'
        omega
    have := hinc (ℓ - 1) (by omega)
    omega
  · exact le_csSup hbdd hmem

/-- Whenever $\ell \ge 2$ and $\ell(\ell - 1)/2 < n$, the maximum first element `b_0` among feasible
strictly increasing `ℓ`-tuples achieving `minLastFeasible ℓ n` equals
$\lceil (2n - \ell(\ell - 1)) / (2\ell) \rceil$. -/
theorem maxFirstFeasible_eq_minsThreshold {ℓ n : ℕ} (hℓ : 2 ≤ ℓ) (hn : ℓ * (ℓ - 1) / 2 < n) :
    (maxFirstFeasible ℓ n : ℤ) =
      Int.ceil ((2 * (n : ℚ) - (ℓ : ℚ) * ((ℓ : ℚ) - 1)) / (2 * (ℓ : ℚ))) := by
  have hle : ℓ ≤ n := by
    have htri : ℓ - 1 ≤ ℓ * (ℓ - 1) / 2 := by
      have : 2 * (ℓ - 1) ≤ ℓ * (ℓ - 1) := Nat.mul_le_mul_right _ hℓ
      exact (Nat.le_div_iff_mul_le (by decide : 0 < 2)).2 (by omega)
    omega
  have hpos : 1 ≤ minsThreshold ℓ n := (one_le_minsThreshold_iff hℓ).2 hn
  rw [maxFirstFeasible_eq_max_one_minsThreshold hℓ hle]
  have hmax : max 1 (minsThreshold ℓ n).toNat = (minsThreshold ℓ n).toNat := by omega
  rw [hmax, Int.ofNat_toNat, ← minsThreshold_def, max_eq_left (by omega)]

/-- Real-ceiling form of `maxFirstFeasible_eq_minsThreshold` for $\ell \ge 2$ and
$\ell(\ell - 1)/2 < n$. -/
theorem maxFirstFeasible_eq_real_ceil {ℓ n : ℕ} (hℓ : 2 ≤ ℓ) (hn : ℓ * (ℓ - 1) / 2 < n) :
    (maxFirstFeasible ℓ n : ℤ) =
      Int.ceil ((2 * (n : ℝ) - (ℓ : ℝ) * ((ℓ : ℝ) - 1)) / (2 * (ℓ : ℝ))) := by
  rw [maxFirstFeasible_eq_minsThreshold hℓ hn, ← minsThreshold_def, minsThreshold_eq_real_ceil]

/-- Boundary witness at `ℓ = 3, n = 3`: `{1, 2, 3} ⊆ [3]` is feasible (`1 < 2 < 3`,
`1 + 2 + 3 = 6 ≥ 3`), giving `maxFirstFeasible 3 3 = 1 ≠ 0 = ⌈(2*3 - 3*(3-1)) / (2*3)⌉`. -/
theorem lemma_three_one_counterexample :
    IsFeasibleTuple 3 3 (fun i : Fin 3 ↦ i.1 + 1) ∧
      maxFirstFeasible 3 3 = 1 ∧
      Int.ceil ((2 * (3 : ℚ) - 3 * (3 - 1)) / (2 * 3)) = 0 ∧
      (maxFirstFeasible 3 3 : ℤ) ≠ Int.ceil ((2 * (3 : ℚ) - 3 * (3 - 1)) / (2 * 3)) := by
  have hfeas : IsFeasibleTuple 3 3 (fun i : Fin 3 ↦ i.1 + 1) := by
    refine (isFeasibleTuple_iff).2 ⟨fun i ↦ ?_, fun _ _ hij ↦ Nat.add_lt_add_right hij 1,
      by decide⟩
    have hi := i.isLt
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hmax : maxFirstFeasible 3 3 = 1 := by
    rw [maxFirstFeasible_eq_max_one_minsThreshold (by decide) (by decide)]
    have h0 : minsThreshold 3 3 = 0 := by
      rw [minsThreshold_def]
      norm_num
    rw [h0]
    decide
  have hceil : Int.ceil ((2 * (3 : ℚ) - 3 * (3 - 1)) / (2 * 3)) = 0 := by norm_num
  refine ⟨hfeas, hmax, hceil, ?_⟩
  rw [hmax, hceil]
  decide

end MinsLemma

/-! ### Theorem 3.2 and Corollary 3.3 -/

section GeneralLowerBound

/-- Threshold coloring of `[n]` for `schurEq k`: assigns color `0` (`1` in 1-based indexing) to
`x < L` and color `x - L + 1` (`x - L + 2` in 1-based indexing) to `L ≤ x ≤ n`, where
`L = (minsThreshold (k - 2) n).toNat`. -/
def lowerBoundColoring (n k x : ℕ) : Fin (n - (minsThreshold (k - 2) n).toNat + 2) :=
  let L := (minsThreshold (k - 2) n).toNat
  if x < L then ⟨0, by omega⟩ else ⟨min (x - L + 1) (n - L + 1), by omega⟩

theorem lowerBoundColoring_def (n k x : ℕ) :
    lowerBoundColoring n k x =
      let L := (minsThreshold (k - 2) n).toNat
      if x < L then ⟨0, by omega⟩ else ⟨min (x - L + 1) (n - L + 1), by omega⟩ :=
  rfl

theorem lowerBoundColoring_lt {n k x : ℕ} (hx : x < (minsThreshold (k - 2) n).toNat) :
    lowerBoundColoring n k x = ⟨0, by omega⟩ := by
  simp [lowerBoundColoring, hx]

theorem lowerBoundColoring_ge {n k x : ℕ} (hLx : (minsThreshold (k - 2) n).toNat ≤ x)
    (hxn : x ≤ n) :
    lowerBoundColoring n k x =
      ⟨x - (minsThreshold (k - 2) n).toNat + 1, by omega⟩ := by
  have hnot : ¬ x < (minsThreshold (k - 2) n).toNat := not_lt.mpr hLx
  simp only [lowerBoundColoring, hnot, ↓reduceIte]
  exact Fin.ext (Nat.min_eq_left (by omega))

/-- For `k ≥ 4` and `k * (k - 1) / 2 ≤ n`, `lowerBoundColoring n k` is an exact
`(n - L + 2)`-coloring of `[n]`. -/
theorem isExactColoring_lowerBoundColoring {k n : ℕ} (hk : 4 ≤ k) (hn : k * (k - 1) / 2 ≤ n) :
    IsExactColoring n (n - (minsThreshold (k - 2) n).toNat + 2) (lowerBoundColoring n k) := by
  have hL3 : 3 ≤ (minsThreshold (k - 2) n).toNat := by
    have := three_le_minsThreshold_of_tri hk hn
    omega
  have hLn : (minsThreshold (k - 2) n).toNat ≤ n := by
    have := minsThreshold_le_n_of_tri (n := n) hk
    omega
  intro j
  by_cases hj : j.1 = 0
  · refine ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, Fin.ext ?_⟩
    rw [lowerBoundColoring_lt (by omega), hj]
  · refine ⟨(minsThreshold (k - 2) n).toNat + (j.1 - 1),
      Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Fin.ext ?_⟩
    rw [lowerBoundColoring_ge (by omega) (by omega)]
    simp only
    omega

/-- `lowerBoundColoring n k` avoids rainbow solutions to `schurEq k` in `[n]`. -/
theorem not_hasRainbowSolution_lowerBoundColoring {k n : ℕ} (hk : 4 ≤ k)
    (hn : k * (k - 1) / 2 ≤ n) :
    ¬ HasRainbowSolution (schurEq k) n (lowerBoundColoring n k) := by
  set L := (minsThreshold (k - 2) n).toNat
  have hL3 : 3 ≤ L := by
    have := three_le_minsThreshold_of_tri hk hn
    omega
  have hLn : L ≤ n := by
    have := minsThreshold_le_n_of_tri (n := n) hk
    omega
  rintro ⟨s, hs_sol, hs_col⟩
  rw [isSolution_schurEq_iff (by omega)] at hs_sol
  rcases hs_sol with ⟨hIcc, hs_inj, hsum⟩
  let A : Finset (Fin (k - 1)) := Finset.univ.filter fun i ↦ L ≤ s ⟨i.1, by omega⟩
  have h_small_card : (Finset.univ.filter fun i : Fin k ↦ s i < L).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro i hi j hj
    rw [Finset.mem_filter] at hi hj
    have hci : lowerBoundColoring n k (s i) = ⟨0, by omega⟩ := lowerBoundColoring_lt hi.2
    have hcj : lowerBoundColoring n k (s j) = ⟨0, by omega⟩ := lowerBoundColoring_lt hj.2
    exact hs_col (hci.trans hcj.symm)
  let B : Finset (Fin k) := Finset.univ.filter fun i : Fin k ↦ L ≤ s i
  have hB_eq : B = (Finset.univ.filter fun i : Fin k ↦ s i < L)ᶜ := by
    ext i
    simp [B, not_lt]
  have hB_card : k - 1 ≤ B.card := by
    rw [hB_eq, Finset.card_compl, Fintype.card_fin]
    omega
  have hA_card : k - 2 ≤ A.card := by
    let g : Fin (k - 1) → Fin k := fun i ↦ ⟨i.1, by omega⟩
    have hg_inj : Function.Injective g :=
      fun i j h ↦ Fin.ext (by simpa [g] using congrArg Fin.val h)
    have hsub : B.erase ⟨k - 1, by omega⟩ ⊆ A.image g := by
      intro i hi
      rw [Finset.mem_erase, Finset.mem_filter] at hi
      rw [Finset.mem_image]
      have hlt_k : i.1 < k := i.isLt
      have hne_val : i.1 ≠ k - 1 := fun h ↦ hi.1 (Fin.ext h)
      have hi_lt : i.1 < k - 1 := by omega
      refine ⟨⟨i.1, hi_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi.2.2⟩, Fin.ext rfl⟩
    have h_card_er : k - 2 ≤ (B.erase ⟨k - 1, by omega⟩).card := by
      have := Finset.pred_card_le_card_erase (s := B) (a := ⟨k - 1, by omega⟩)
      omega
    have hle := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hg_inj] at hle
    omega
  obtain ⟨T, hTA, hT_card⟩ := Finset.exists_subset_card_eq hA_card
  let S : Finset ℕ := T.image fun i : Fin (k - 1) ↦ s ⟨i.1, by omega⟩
  have hS_inj : Function.Injective fun i : Fin (k - 1) ↦ s ⟨i.1, by omega⟩ :=
    fun i j h ↦ Fin.ext (by simpa using congrArg Fin.val (hs_inj h))
  have hS_card : S.card = k - 2 := by
    rw [Finset.card_image_of_injective _ hS_inj, hT_card]
  have hS_ge : ∀ x ∈ S, L ≤ x := by
    intro x hx
    obtain ⟨i, hiT, rfl⟩ := Finset.mem_image.mp hx
    exact (Finset.mem_filter.mp (hTA hiT)).2
  have h_two_sum := two_mul_sum_ge_of_card_of_ge hS_card hS_ge
  have heven : 2 ∣ (k - 2) * (k - 2 - 1) := (Nat.even_mul_pred_self (k - 2)).two_dvd
  have hdiv : 2 * ((k - 2) * (k - 2 - 1) / 2) = (k - 2) * (k - 2 - 1) :=
    Nat.mul_div_cancel' heven
  have h_L_ge_two : 2 * n ≤ 2 * ((k - 2) * L) + (k - 2) * (k - 2 - 1) := by
    have h1 : minsThreshold (k - 2) n ≤ (L : ℤ) := by omega
    have h2 := (minsThreshold_le_iff (by omega) (L : ℤ)).1 h1
    have hk2 : 1 ≤ k - 2 := by omega
    zify [hk2] at *
    linarith
  set halfTri := (k - 2) * (k - 2 - 1) / 2
  set prodL := (k - 2) * L
  have h_two_sum' : 2 * prodL + 2 * halfTri ≤ 2 * ∑ x ∈ S, x := by
    calc 2 * prodL + 2 * halfTri = 2 * (k - 2) * L + (k - 2) * (k - 2 - 1) := by
          dsimp [prodL, halfTri]; rw [hdiv]; ring
      _ ≤ 2 * ∑ x ∈ S, x := h_two_sum
  have h_L_ge_two' : 2 * n ≤ 2 * prodL + 2 * halfTri := by
    dsimp [prodL, halfTri]; rw [hdiv]; exact h_L_ge_two
  have hS_sum_ge_n : n ≤ ∑ x ∈ S, x := by omega
  have h_rem_nonempty : (Finset.univ \ T).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff]
    have hsub : T ⊆ Finset.univ := Finset.subset_univ T
    rw [Finset.inter_eq_left.mpr hsub, Finset.card_fin, hT_card]
    omega
  obtain ⟨j₀, hj₀⟩ := h_rem_nonempty
  have h_sum_split :
      ∑ i : Fin (k - 1), s ⟨i.1, by omega⟩ =
        ∑ i ∈ T, s ⟨i.1, by omega⟩ + ∑ i ∈ Finset.univ \ T, s ⟨i.1, by omega⟩ := by
    rw [← Finset.sum_sdiff (Finset.subset_univ T)]
    ring
  have h_rem_ge1 : 1 ≤ ∑ i ∈ Finset.univ \ T, s ⟨i.1, by omega⟩ := by
    have hj₀_ge1 : 1 ≤ s ⟨j₀.1, by omega⟩ := (Finset.mem_Icc.mp (hIcc _)).1
    exact le_trans hj₀_ge1
      (Finset.single_le_sum (f := fun i : Fin (k - 1) ↦ s ⟨i.1, by omega⟩)
        (fun _ _ ↦ Nat.zero_le _) hj₀)
  have hS_sum_eq : ∑ x ∈ S, x = ∑ i ∈ T, s ⟨i.1, by omega⟩ :=
    Finset.sum_image fun _ _ _ _ h ↦ hS_inj h
  have hlast_le : s ⟨k - 1, by omega⟩ ≤ n := (Finset.mem_Icc.mp (hIcc _)).2
  omega

/-- For $k \ge 4$ and $n < \frac{(k - 1)k}{2}$,
$\mathrm{rb}([n], \sum_{i=1}^{k-1} x_i = x_k) = n + 1$. -/
theorem rainbowNumber_schurEq_eq_succ_of_lt {k n : ℕ} (hk : 4 ≤ k) (hn : n < k * (k - 1) / 2) :
    rainbowNumber (schurEq k) n = n + 1 :=
  rainbowNumber_eq_succ_of_not_hasSolution (schurEq k) n
    (fun h ↦ absurd ((hasSolution_schurEq_iff (by omega)).mp h) (not_le.mpr hn))

/-- Lower bound when solutions exist: for $k \ge 4$ and $\frac{(k - 1)k}{2} \le n$,
$n - L + 3 \le \mathrm{rb}([n], \sum_{i=1}^{k-1} x_i = x_k)$ where
$L = \left\lceil \frac{2n - (k-2)(k-3)}{2(k-2)} \right\rceil$. -/
theorem rainbowNumber_schurEq_ge_of_le {k n : ℕ} (hk : 4 ≤ k) (hn : k * (k - 1) / 2 ≤ n) :
    n - (minsThreshold (k - 2) n).toNat + 3 ≤ rainbowNumber (schurEq k) n := by
  refine le_rainbowNumber_of_exists_exact_not_hasRainbow
    (r := n - (minsThreshold (k - 2) n).toNat + 3) ?_
    (not_hasRainbowSolution_lowerBoundColoring hk hn)
  simpa using isExactColoring_lowerBoundColoring hk hn

/-- Unified piecewise lower bound on $\mathrm{rb}([n], \sum_{i=1}^{k-1} x_i = x_k)$ for all
$k \ge 4$. -/
theorem rainbowNumber_schurEq_ge {k n : ℕ} (hk : 4 ≤ k) :
    (if n < k * (k - 1) / 2 then n + 1 else n - (minsThreshold (k - 2) n).toNat + 3) ≤
      rainbowNumber (schurEq k) n := by
  split_ifs with h
  · rw [rainbowNumber_schurEq_eq_succ_of_lt hk h]
  · exact rainbowNumber_schurEq_ge_of_le hk (not_lt.mp h)

/-- Piecewise lower bound on $\mathrm{rb}([n], \sum_{i=1}^{k-1} x_i = x_k)$ for $k \ge 4$ in
integer `Real.ceil` form. -/
theorem rainbowNumber_schurEq_ge_int {k n : ℕ} (hk : 4 ≤ k) :
    (if n < k * (k - 1) / 2 then (n : ℤ) + 1
     else (n : ℤ) - Int.ceil ((2 * (n : ℝ) - ((k - 2 : ℕ) : ℝ) * (((k - 2 : ℕ) : ℝ) - 1)) /
       (2 * ((k - 2 : ℕ) : ℝ))) + 3) ≤ (rainbowNumber (schurEq k) n : ℤ) := by
  split_ifs with h
  · exact_mod_cast (rainbowNumber_schurEq_eq_succ_of_lt hk h).ge
  · have hn := not_lt.mp h
    have hL3 := three_le_minsThreshold_of_tri hk hn
    have hLn := minsThreshold_le_n_of_tri (n := n) hk
    rw [← minsThreshold_eq_real_ceil (k - 2) n]
    have hnat := rainbowNumber_schurEq_ge_of_le hk hn
    zify [show (minsThreshold (k - 2) n).toNat ≤ n by omega] at hnat
    omega

/-- Witness at `k = 4, n = 9` (`ℓ = 2`, `L = 4`) where the `ℓ` elements `{4, 5} ⊆ [9]` are both
`≥ L` and satisfy `4 + 5 = 9 ≤ 9` (equal to `n`, not strictly greater than `n`). -/
theorem theorem_three_two_proof_sum_eq_n_witness :
    (minsThreshold (4 - 2) 9).toNat = 4 ∧ 4 ≤ 4 ∧ 4 ≤ 5 ∧ 4 + 5 = 9 := by
  rw [show (4 - 2 : ℕ) = 2 by decide, minsThreshold_two]
  decide

/-- Lower bound for `x₁ + x₂ + x₃ = x₄` on `[n]` for `n ≥ 5`:
$\left\lfloor \frac{1}{2}(n + 7) \right\rfloor \le \mathrm{rb}([n], x_1 + x_2 + x_3 = x_4)$. -/
theorem le_rainbowNumber_schurEq_four {n : ℕ} (hn : 5 ≤ n) :
    (n + 7) / 2 ≤ rainbowNumber (schurEq 4) n := by
  by_cases h5 : n = 5
  · subst h5
    rw [rainbowNumber_schurEq_eq_succ_of_lt (by decide) (by decide)]
  · have h6 : 4 * (4 - 1) / 2 ≤ n := by omega
    have hge := rainbowNumber_schurEq_ge_of_le (k := 4) (by decide) h6
    rw [show (4 - 2 : ℕ) = 2 by decide, minsThreshold_two] at hge
    simp only [Int.toNat_natCast] at hge
    omega

/-- Lower bound $\left\lfloor \frac{1}{2}(n + 7) \right\rfloor \le
\mathrm{rb}([n], x_1 + x_2 + x_3 = x_4)$ in real floor form for `n ≥ 5`. -/
theorem natFloor_half_add_seven_le_rainbowNumber {n : ℕ} (hn : 5 ≤ n) :
    ⌊(1 / 2 : ℝ) * ((n : ℝ) + 7)⌋₊ ≤ rainbowNumber (schurEq 4) n := by
  have hfloor : ⌊(1 / 2 : ℝ) * ((n : ℝ) + 7)⌋₊ = (n + 7) / 2 := by
    rw [Nat.floor_eq_iff (by positivity)]
    have hdiv := Nat.div_add_mod (n + 7) 2
    have hmod : (n + 7) % 2 < 2 := Nat.mod_lt _ (by decide)
    have h1 : (((n + 7) / 2 : ℕ) : ℝ) ≤ (1 / 2 : ℝ) * ((n : ℝ) + 7) := by
      have : 2 * ((n + 7) / 2) ≤ n + 7 := by omega
      have : (2 : ℝ) * (((n + 7) / 2 : ℕ) : ℝ) ≤ (n : ℝ) + 7 := by exact_mod_cast this
      linarith
    have h2 : (1 / 2 : ℝ) * ((n : ℝ) + 7) < (((n + 7) / 2 : ℕ) : ℝ) + 1 := by
      have : n + 7 < 2 * ((n + 7) / 2) + 2 := by omega
      have : (n : ℝ) + 7 < 2 * (((n + 7) / 2 : ℕ) : ℝ) + 2 := by exact_mod_cast this
      linarith
    exact ⟨h1, h2⟩
  rw [hfloor]
  exact le_rainbowNumber_schurEq_four hn

end GeneralLowerBound

end Papers.arxiv_1901_08613
