module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kean Fallon, Colin Giles, Hunter Rehm, Simon Wagner, Nathan Warnberg, "Rainbow numbers of [n] for
sum_{i=1}^{k-1} x_i = x_k", arXiv:1901.08613 (Australasian Journal of Combinatorics 77(1) (2020),
1-8), https://arxiv.org/abs/1901.08613. Original paper copyright (c) 2019-2020 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Multiplicity
public import Papers.arxiv_1901_08613.Defs

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Rainbow Number of `[n]` for $x_1 + x_2 = x_3$

Formalizes Section 2 of Fallon, Giles, Rehm, Wagner, and Warnberg,
*Rainbow numbers of $[n]$ for $\sum_{i=1}^{k-1} x_i = x_k$* (arXiv:1901.08613;
*Australasian Journal of Combinatorics* 77(1) (2020), 1–8).

## Main declarations

- `Papers.arxiv_1901_08613.trailingZerosColoring`,
  `Papers.arxiv_1901_08613.trailingZerosFinColoring`: the binary trailing-zeros coloring
  $c(x) = v_2(x)$ (`multiplicity 2 x`) and its exact restriction to `[n]` using
  $\lfloor \log_2 n \rfloor + 1$ colors (`0, ..., Nat.log 2 n`).
- `Papers.arxiv_1901_08613.trailingZerosColoring_example_two_two`: Example 2.2
  evaluating $c(1), \dots, c(8)$.
- `Papers.arxiv_1901_08613.isExactColoring_trailingZerosFinColoring`,
  `Papers.arxiv_1901_08613.not_hasRainbowSolution_trailingZerosFinColoring`,
  `Papers.arxiv_1901_08613.le_rainbowNumber_schurEq_three`,
  `Papers.arxiv_1901_08613.natFloor_logb_two_add_two_le_rainbowNumber`: Lemma 2.1
  proving $\lfloor \log_2(n) + 2 \rfloor \le \mathrm{rb}([n], x_1 + x_2 = x_3)$ for all
  $n \ge 3$ (and all $n \ge 1$).
- `Papers.arxiv_1901_08613.two_mul_firstOcc_le_firstOcc_succ`,
  `Papers.arxiv_1901_08613.two_pow_le_firstOcc`: Lemma 2.3 proving
  $2 s_i \le s_{i+1}$ and $2^i \le s_i$ for any ordered rainbow-free exact $r$-coloring.
- `Papers.arxiv_1901_08613.rainbowNumber_schurEq_three_le`,
  `Papers.arxiv_1901_08613.rainbowNumber_schurEq_three`,
  `Papers.arxiv_1901_08613.rainbowNumber_schurEq_three_real`: Theorem 2.4
  establishing $\mathrm{rb}([n], x_1 + x_2 = x_3) = \lfloor \log_2(n) + 2 \rfloor$ for all
  $n \ge 3$ in both `Nat.log 2` and `Real.logb 2` forms.

## Source correspondence

- Lemma 2.1 (`main.tex` lines 151–160):
  `trailingZerosColoring`, `trailingZerosFinColoring`,
  `isExactColoring_trailingZerosFinColoring`, `not_hasRainbowSolution_trailingZerosFinColoring`,
  `le_rainbowNumber_schurEq_three`, `natFloor_logb_two_add_two_le_rainbowNumber`.
- Example 2.2 (`main.tex` lines 162–190):
  `trailingZerosColoring_example_two_two`.
- Lemma 2.3 (`main.tex` lines 200–211):
  `two_mul_firstOcc_le_firstOcc_succ`, `two_pow_le_firstOcc`.
- Theorem 2.4 (`main.tex` lines 218–234):
  `rainbowNumber_schurEq_three_le`, `rainbowNumber_schurEq_three`,
  `rainbowNumber_schurEq_three_real`, `rainbowNumber_schurEq_three_intFloor`.

## Formalization notes

- In Lemma 2.3, color indices are ordered via the Section 1 convention `IsOrderedColoring`, and
  line 208's `$s_2 = m$` is a minor prose indexing slip for `$s_1 = m$`.
-/

@[expose] public section

namespace Papers.arxiv_1901_08613

/-! ### Trailing-zeros coloring and Lemma 2.1 -/

section LowerBound

/-- Number of trailing zeros in the binary representation of `x : ℕ`, given by
`multiplicity 2 x`. -/
noncomputable def trailingZerosColoring (x : ℕ) : ℕ :=
  multiplicity 2 x

theorem trailingZerosColoring_def (x : ℕ) :
    trailingZerosColoring x = multiplicity 2 x :=
  rfl

@[simp]
theorem trailingZerosColoring_one : trailingZerosColoring 1 = 0 := by
  simp [trailingZerosColoring]

@[simp]
theorem trailingZerosColoring_two_pow (k : ℕ) : trailingZerosColoring (2 ^ k) = k := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  simp [trailingZerosColoring]

theorem trailingZerosColoring_of_odd {x : ℕ} (hx : x % 2 = 1) : trailingZerosColoring x = 0 := by
  rw [trailingZerosColoring_def]
  exact multiplicity_eq_zero_of_not_dvd (by omega)

/-- Binary trailing-zero counts evaluated on `{1, ..., 8}`. -/
theorem trailingZerosColoring_example_two_two :
    trailingZerosColoring 1 = 0 ∧ trailingZerosColoring 2 = 1 ∧
    trailingZerosColoring 3 = 0 ∧ trailingZerosColoring 4 = 2 ∧
    trailingZerosColoring 5 = 0 ∧ trailingZerosColoring 6 = 1 ∧
    trailingZerosColoring 7 = 0 ∧ trailingZerosColoring 8 = 3 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h1 : trailingZerosColoring 1 = 0 := trailingZerosColoring_one
  have h2 : trailingZerosColoring 2 = 1 := by simpa using trailingZerosColoring_two_pow 1
  have h3 : trailingZerosColoring 3 = 0 := trailingZerosColoring_of_odd (by decide)
  have h4 : trailingZerosColoring 4 = 2 := by simpa using trailingZerosColoring_two_pow 2
  have h5 : trailingZerosColoring 5 = 0 := trailingZerosColoring_of_odd (by decide)
  have h6 : trailingZerosColoring 6 = 1 := by
    rw [trailingZerosColoring_def, show (6 : ℕ) = 2 * 3 by decide,
      Nat.multiplicity_mul (by decide) (by decide), Nat.Prime.multiplicity_self,
      multiplicity_eq_zero_of_not_dvd (by decide)]
  have h7 : trailingZerosColoring 7 = 0 := trailingZerosColoring_of_odd (by decide)
  have h8 : trailingZerosColoring 8 = 3 := by simpa using trailingZerosColoring_two_pow 3
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

/-- The bounded binary trailing-zeros coloring on `[n]` taking values in
`Fin (Nat.log 2 n + 1)`. -/
noncomputable def trailingZerosFinColoring (n x : ℕ) : Fin (Nat.log 2 n + 1) :=
  ⟨min (trailingZerosColoring x) (Nat.log 2 n), by omega⟩

theorem trailingZerosFinColoring_def (n x : ℕ) :
    trailingZerosFinColoring n x =
      ⟨min (trailingZerosColoring x) (Nat.log 2 n), by omega⟩ :=
  rfl

/-- For `x ∈ {1, ..., n}`, the bounded coloring `trailingZerosFinColoring n x` agrees in value with
`trailingZerosColoring x`. -/
theorem trailingZerosFinColoring_val_of_mem_Icc {n x : ℕ} (hx : x ∈ Finset.Icc 1 n) :
    (trailingZerosFinColoring n x).1 = trailingZerosColoring x := by
  rw [trailingZerosFinColoring_def]
  have hxn : x ≤ n := (Finset.mem_Icc.mp hx).2
  have hle : trailingZerosColoring x ≤ Nat.log 2 n :=
    (multiplicity_le_nat_log x).trans (Nat.log_mono_right hxn)
  exact Nat.min_eq_left hle

/-- For `n ≥ 1`, `trailingZerosFinColoring n` is an exact `(Nat.log 2 n + 1)`-coloring of
`[n]`. -/
theorem isExactColoring_trailingZerosFinColoring {n : ℕ} (hn : 1 ≤ n) :
    IsExactColoring n (Nat.log 2 n + 1) (trailingZerosFinColoring n) := by
  intro j
  refine ⟨2 ^ j.1, Finset.mem_Icc.mpr ⟨Nat.one_le_two_pow, ?_⟩, Fin.ext ?_⟩
  · have hj : j.1 ≤ Nat.log 2 n := Nat.lt_succ_iff.mp j.isLt
    exact (Nat.pow_le_pow_right (by decide) hj).trans (Nat.pow_log_le_self 2 (by omega))
  · rw [trailingZerosFinColoring_val_of_mem_Icc
      (Finset.mem_Icc.mpr ⟨Nat.one_le_two_pow, (Nat.pow_le_pow_right (by decide)
        (Nat.lt_succ_iff.mp j.isLt)).trans (Nat.pow_log_le_self 2 (by omega))⟩),
      trailingZerosColoring_two_pow]

private lemma multiplicity_two_add_eq_min {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hne : multiplicity 2 a ≠ multiplicity 2 b) :
    multiplicity 2 (a + b) = min (multiplicity 2 a) (multiplicity 2 b) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  suffices hlt : ∀ u v : ℕ, u ≠ 0 → v ≠ 0 → multiplicity 2 u < multiplicity 2 v →
      multiplicity 2 (u + v) = multiplicity 2 u by
    rcases lt_or_gt_of_ne hne with h | h
    · rw [hlt a b ha hb h, min_eq_left h.le]
    · rw [add_comm, hlt b a hb ha h, min_eq_right h.le]
  intro u v hu hv huv
  set k := multiplicity 2 u
  have hku : 2 ^ k ∣ u := pow_multiplicity_dvd 2 u
  have hkv1 : 2 ^ (k + 1) ∣ v := (multiplicity_dvd_iff_le hv).2 huv
  have hkv : 2 ^ k ∣ v := dvd_trans (pow_dvd_pow 2 (Nat.le_succ k)) hkv1
  have hge : k ≤ multiplicity 2 (u + v) :=
    (multiplicity_dvd_iff_le (by omega)).1 (dvd_add hku hkv)
  have hnot : ¬ 2 ^ (k + 1) ∣ u + v := by
    intro hdvd
    have hdu : 2 ^ (k + 1) ∣ u := (Nat.dvd_add_left hkv1).1 hdvd
    exact pow_succ_multiplicity_not_dvd (p := 2) hu hdu
  have hlt_succ : multiplicity 2 (u + v) < k + 1 := by
    by_contra hge1
    exact hnot ((multiplicity_dvd_iff_le (by omega)).2 (not_lt.mp hge1))
  omega

/-- `trailingZerosColoring` avoids rainbow solutions to `x₁ + x₂ = x₃` in `[n]`. -/
theorem not_hasRainbowSolution_trailingZerosColoring (n : ℕ) :
    ¬ HasRainbowSolution (schurEq 3) n trailingZerosColoring := by
  rintro ⟨s, hs_sol, hs_inj⟩
  rw [isSolution_schurEq_three_iff] at hs_sol
  rcases hs_sol with ⟨hIcc, _, hsum⟩
  have ha0 : s 0 ≠ 0 := by have := (Finset.mem_Icc.mp (hIcc 0)).1; omega
  have hb0 : s 1 ≠ 0 := by have := (Finset.mem_Icc.mp (hIcc 1)).1; omega
  have hne : multiplicity 2 (s 0) ≠ multiplicity 2 (s 1) := by
    intro heq
    have := hs_inj heq
    exact absurd this (by decide)
  have hadd := multiplicity_two_add_eq_min ha0 hb0 hne
  rw [hsum] at hadd
  rcases min_cases (multiplicity 2 (s 0)) (multiplicity 2 (s 1)) with ⟨hm, _⟩ | ⟨hm, _⟩
  · have heq02 : trailingZerosColoring (s 0) = trailingZerosColoring (s 2) := by
      simpa [trailingZerosColoring_def, hm] using hadd.symm
    exact absurd (hs_inj heq02) (by decide)
  · have heq12 : trailingZerosColoring (s 1) = trailingZerosColoring (s 2) := by
      simpa [trailingZerosColoring_def, hm] using hadd.symm
    exact absurd (hs_inj heq12) (by decide)

/-- `trailingZerosFinColoring n` avoids rainbow solutions to `x₁ + x₂ = x₃` in `[n]`. -/
theorem not_hasRainbowSolution_trailingZerosFinColoring (n : ℕ) :
    ¬ HasRainbowSolution (schurEq 3) n (trailingZerosFinColoring n) := by
  rintro ⟨s, hs_sol, hs_inj⟩
  apply not_hasRainbowSolution_trailingZerosColoring n
  refine ⟨s, hs_sol, fun i j hij ↦ hs_inj (Fin.ext ?_)⟩
  have hsi := trailingZerosFinColoring_val_of_mem_Icc (hs_sol.1 i)
  have hsj := trailingZerosFinColoring_val_of_mem_Icc (hs_sol.1 j)
  dsimp only [Function.comp_apply] at hij ⊢
  omega

/-- Lower bound for `schurEq 3` valid for all `n ≥ 1`. -/
theorem le_rainbowNumber_schurEq_three_of_pos {n : ℕ} (hn : 1 ≤ n) :
    Nat.log 2 n + 2 ≤ rainbowNumber (schurEq 3) n := by
  refine le_rainbowNumber_of_exists_exact_not_hasRainbow
    (r := Nat.log 2 n + 2) ?_ (not_hasRainbowSolution_trailingZerosFinColoring n)
  simpa using isExactColoring_trailingZerosFinColoring hn

/-- Lower bound for `x₁ + x₂ = x₃` on `[n]` for `n ≥ 3`:
$\lfloor \log_2(n) + 2 \rfloor \le \mathrm{rb}([n], x_1 + x_2 = x_3)$. -/
theorem le_rainbowNumber_schurEq_three {n : ℕ} (hn : 3 ≤ n) :
    Nat.log 2 n + 2 ≤ rainbowNumber (schurEq 3) n :=
  le_rainbowNumber_schurEq_three_of_pos (by omega)

/-- Equivalence between `Nat.log 2 n + 2` and `⌊Real.logb 2 (n : ℝ) + 2⌋₊` for `1 ≤ n`. -/
theorem natFloor_logb_two_add_two_eq {n : ℕ} (hn : 1 ≤ n) :
    ⌊Real.logb 2 (n : ℝ) + 2⌋₊ = Nat.log 2 n + 2 := by
  have hlog_nn : 0 ≤ Real.logb 2 (n : ℝ) :=
    Real.logb_nonneg (by norm_num) (Nat.one_le_cast.mpr hn)
  have hcast : Real.logb 2 (n : ℝ) + 2 = Real.logb 2 (n : ℝ) + ((2 : ℕ) : ℝ) := by norm_num
  rw [hcast, Nat.floor_add_natCast hlog_nn, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
    Real.natFloor_logb_natCast]

/-- Lower bound $\lfloor \log_2(n) + 2 \rfloor \le \mathrm{rb}([n], x_1 + x_2 = x_3)$ in
`Real.logb` floor form for `n ≥ 3`. -/
theorem natFloor_logb_two_add_two_le_rainbowNumber {n : ℕ} (hn : 3 ≤ n) :
    ⌊Real.logb 2 (n : ℝ) + 2⌋₊ ≤ rainbowNumber (schurEq 3) n := by
  rw [natFloor_logb_two_add_two_eq (by omega)]
  exact le_rainbowNumber_schurEq_three hn

end LowerBound

/-! ### Lemma 2.3 and Theorem 2.4 -/

section UpperBound

/-- If `c` is an ordered exact `r`-coloring of `[n]` (`s₀ < s₁ < ... < s_{r-1}`) avoiding rainbow
solutions to `x₁ + x₂ = x₃`, then `2 * s_i ≤ s_{i+1}` for all `0 ≤ i ≤ r - 2`. -/
theorem two_mul_firstOcc_le_firstOcc_succ {n r : ℕ} {c : ℕ → Fin r}
    (hc : IsOrderedColoring n r c) (hno : ¬ HasRainbowSolution (schurEq 3) n c)
    (i : Fin r) (hi : i.1 + 1 < r) :
    2 * firstOcc n c i ≤ firstOcc n c ⟨i.1 + 1, hi⟩ := by
  set j : Fin r := ⟨i.1 + 1, hi⟩
  have hij : i < j := Fin.lt_def.mpr (by dsimp [j]; omega)
  have hlt_occ : firstOcc n c i < firstOcc n c j := hc.2 hij
  have h1_le : 1 ≤ firstOcc n c i := one_le_firstOcc hc.1 i
  have hj_le : firstOcc n c j ≤ n := firstOcc_le_n hc.1 j
  by_cases h_one : firstOcc n c i = 1
  · have : 1 < firstOcc n c j := by rw [← h_one]; exact hlt_occ
    rw [h_one]; omega
  · have h_ge2 : 2 ≤ firstOcc n c i := by omega
    by_contra hlt2
    have h_lt_2l : firstOcc n c j < 2 * firstOcc n c i := not_le.mp hlt2
    let a := firstOcc n c j - firstOcc n c i
    have ha_ge1 : 1 ≤ a := by omega
    have ha_lt_l : a < firstOcc n c i := by omega
    have ha_mem : a ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨ha_ge1, by omega⟩
    have hl_mem : firstOcc n c i ∈ Finset.Icc 1 n := firstOcc_mem_Icc hc.1 i
    have hj_mem : firstOcc n c j ∈ Finset.Icc 1 n := firstOcc_mem_Icc hc.1 j
    have hca : c a < i := hc.color_lt_of_lt_firstOcc ha_mem ha_lt_l
    have hcl : c (firstOcc n c i) = i := apply_firstOcc hc.1 i
    have hcm : c (firstOcc n c j) = j := apply_firstOcc hc.1 j
    apply hno
    let s : Fin 3 → ℕ := ![a, firstOcc n c i, firstOcc n c j]
    refine ⟨s, (isSolution_schurEq_three_iff).2 ⟨fun u ↦ ?_, fun u v huv ↦ ?_, by dsimp [s]; omega⟩,
      fun u v huv ↦ ?_⟩
    · fin_cases u
      · exact ha_mem
      · exact hl_mem
      · exact hj_mem
    · fin_cases u <;> fin_cases v <;> dsimp [s] at huv <;> first | rfl | omega
    · fin_cases u <;> fin_cases v <;> dsimp [s] at huv
      all_goals try rfl
      · exact absurd (huv.trans hcl) (ne_of_lt hca)
      · exact absurd (huv.trans hcm) (ne_of_lt (lt_trans hca hij))
      · exact absurd (hcl.symm.trans huv) (ne_of_gt hca)
      · exact absurd (hcl.symm.trans (huv.trans hcm)) (ne_of_lt hij)
      · exact absurd (hcm.symm.trans huv) (ne_of_gt (lt_trans hca hij))
      · exact absurd (hcm.symm.trans (huv.trans hcl)) (ne_of_gt hij)

/-- If `c` is an ordered exact `r`-coloring of `[n]` avoiding rainbow solutions to `x₁ + x₂ = x₃`,
then `2 ^ i ≤ s_i` for all `0 ≤ i ≤ r - 1`. -/
theorem two_pow_le_firstOcc {n r : ℕ} {c : ℕ → Fin r}
    (hc : IsOrderedColoring n r c) (hno : ¬ HasRainbowSolution (schurEq 3) n c)
    (i : Fin r) :
    2 ^ i.1 ≤ firstOcc n c i := by
  rcases i with ⟨m, hm⟩
  induction m with
  | zero =>
    simpa using one_le_firstOcc hc.1 ⟨0, hm⟩
  | succ m ih =>
    have hm' : m < r := by omega
    have hstep := two_mul_firstOcc_le_firstOcc_succ hc hno ⟨m, hm'⟩ hm
    have ih' := ih hm'
    calc 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ']
      _ ≤ 2 * firstOcc n c ⟨m, hm'⟩ := Nat.mul_le_mul_left 2 ih'
      _ ≤ firstOcc n c ⟨m + 1, hm⟩ := hstep

/-- Upper bound for `x₁ + x₂ = x₃` valid for all `n : ℕ`:
$\mathrm{rb}([n], x_1 + x_2 = x_3) \le \lfloor \log_2 n \rfloor + 2$. -/
theorem rainbowNumber_schurEq_three_le (n : ℕ) :
    rainbowNumber (schurEq 3) n ≤ Nat.log 2 n + 2 := by
  refine rainbowNumber_le_of_forall_exact_hasRainbow (by omega) fun c hc ↦ ?_
  by_contra hno
  obtain ⟨σ, hσ_ord⟩ := exists_perm_isOrderedColoring hc
  have hno' : ¬ HasRainbowSolution (schurEq 3) n (σ ∘ c) :=
    fun h ↦ hno ((hasRainbowSolution_comp_equiv_iff σ).mp h)
  have hpow := two_pow_le_firstOcc hσ_ord hno' ⟨Nat.log 2 n + 1, by omega⟩
  have hle_n := firstOcc_le_n hσ_ord.1 ⟨Nat.log 2 n + 1, by omega⟩
  have hlt := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  have hle_pow : 2 ^ (Nat.log 2 n + 1) ≤ n := le_trans hpow hle_n
  omega

/-- Exact rainbow number for `x₁ + x₂ = x₃` on `[n]` for all `n ≥ 1`:
$\mathrm{rb}([n], x_1 + x_2 = x_3) = \lfloor \log_2 n \rfloor + 2$. -/
theorem rainbowNumber_schurEq_three_of_pos {n : ℕ} (hn : 1 ≤ n) :
    rainbowNumber (schurEq 3) n = Nat.log 2 n + 2 :=
  le_antisymm (rainbowNumber_schurEq_three_le n)
    (le_rainbowNumber_schurEq_three_of_pos hn)

/-- Exact rainbow number for `x₁ + x₂ = x₃` on `[n]` for `n ≥ 3`:
$\mathrm{rb}([n], x_1 + x_2 = x_3) = \lfloor \log_2 n \rfloor + 2$. -/
theorem rainbowNumber_schurEq_three {n : ℕ} (hn : 3 ≤ n) :
    rainbowNumber (schurEq 3) n = Nat.log 2 n + 2 :=
  rainbowNumber_schurEq_three_of_pos (by omega)

/-- Exact rainbow number for `x₁ + x₂ = x₃` on `[n]` (`n ≥ 3`) in `Real.logb` natural-floor form. -/
theorem rainbowNumber_schurEq_three_real {n : ℕ} (hn : 3 ≤ n) :
    rainbowNumber (schurEq 3) n = ⌊Real.logb 2 (n : ℝ) + 2⌋₊ := by
  rw [natFloor_logb_two_add_two_eq (by omega)]
  exact rainbowNumber_schurEq_three hn

/-- Exact rainbow number for `x₁ + x₂ = x₃` on `[n]` (`n ≥ 3`) in `Real.logb` integer-floor form. -/
theorem rainbowNumber_schurEq_three_intFloor {n : ℕ} (hn : 3 ≤ n) :
    (rainbowNumber (schurEq 3) n : ℤ) = ⌊Real.logb 2 (n : ℝ) + 2⌋ := by
  have hlog_nn : 0 ≤ Real.logb 2 (n : ℝ) :=
    Real.logb_nonneg (by norm_num) (Nat.one_le_cast.mpr (by omega))
  have hnn : 0 ≤ Real.logb 2 (n : ℝ) + 2 := by linarith
  rw [← Int.natCast_floor_eq_floor hnn, rainbowNumber_schurEq_three_real hn]

end UpperBound

end Papers.arxiv_1901_08613
