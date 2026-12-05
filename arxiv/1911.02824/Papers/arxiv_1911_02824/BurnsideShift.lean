module

public import Papers.arxiv_1911_02824.BurnsideApprox

/-!
# Batir's Burnside Shift Sequence, Monotonicity, and Asymptotic Limit

This module formalizes the implicitly defined Burnside shift sequence `a_n`
(`Papers.arxiv_1911_02824.burnsideShift`), its strict monotonicity, the root characterization of
`a_1`, the Stirling-formula evaluation of `lim_{n → ∞} a_n = 1 / 2`, and the resulting two-sided
sequence bounds from the middle portion of Section 2 of Necdet Batir, *An alternating proof of
sharp inequalities related with Burnside's formula* (`arXiv:1911.02824v1`).

Specifically, we establish:
1. **Existence, uniqueness, and API for `burnsideShift`**: for every `1 ≤ n`, there is a unique
   `a ≥ 0` (which automatically lies in `Set.Ioo 0 (1 / 2)`) satisfying `burnsideFun n a = n!`,
   defining `burnsideShift n` (with `burnsideShift 0 = 0`) and relating it to
   `burnsideProfileOrderIso`.
2. **Strict monotonicity and inverse-shift analysis**: `burnsideShift n < burnsideShift (n + 1)`
   for every `1 ≤ n` (`burnsideShift_lt_succ`, `strictMonoOn_burnsideShift`), together with the
   exact shifted evaluation `burnsideFun n (1 + burnsideShift (n + 1)) = (n + 1)!` and the strict
   inequality `burnsideFun n (burnsideShift (n + 1)) < (n + 1)!`.
3. **Characterization of `burnsideShift 1`**: both the exponential-power equation
   `√(2 * π) * ((burnsideShift 1 + 1) / exp 1) ^ (burnsideShift 1 + 1) = 1` and its logarithmic
   form
   `burnsideShift 1 + 1 - (burnsideShift 1 + 1) * log (burnsideShift 1 + 1) - log (√(2 * π)) = 0`.
4. **Asymptotic evaluation `lim_{n → ∞} burnsideShift n = 1 / 2` and sharp sequence bounds**:
   each intermediate limit in Batir's Stirling-reduction argument, culminating in
   `tendsto_burnsideShift`, together with `burnsideShift 1 ≤ burnsideShift n < 1 / 2` for `1 ≤ n`
   and `burnsideShift 1 < burnsideShift n < 1 / 2` for `2 ≤ n`.

## Main declarations

* `existsUnique_burnsideFun_eq_factorial`, `existsUnique_mem_Ioo_burnsideFun_eq_factorial`.
* `burnsideShift`, `burnsideShift_def`, `burnsideShift_zero`, `burnsideShift_pos`,
  `burnsideShift_nonneg`, `burnsideShift_lt_one_half`, `burnsideShift_le_one_half`,
  `burnsideShift_mem_Ioo`, `burnsideFun_burnsideShift`, `burnsideProfile_add_burnsideShift`,
  `eq_burnsideShift_iff`, `eq_burnsideShift_iff_mem_Ioo`,
  `burnsideShift_eq_burnsideProfileOrderIso_symm_sub`.
* `burnsideShift_lt_succ`, `strictMonoOn_burnsideShift`,
  `burnsideFun_one_add_burnsideShift_succ`, `burnsideFun_burnsideShift_succ_lt_factorial_succ`,
  `burnsideFun_burnsideShift_succ_ne_factorial_succ`.
* `burnsideShift_one_rpow_eq`, `burnsideShift_one_log_eq`.
* `tendsto_burnsideFun_burnsideShift_div_factorial`, `tendsto_stirling_reduced_burnsideShift`,
  `tendsto_exp_neg_mul_one_add_div_pow_burnsideShift`, `tendsto_rpow_div_sqrt_burnsideShift`,
  `tendsto_one_add_div_rpow_burnsideShift`, `tendsto_natCast_rpow_burnsideShift_sub_half`,
  `tendsto_burnsideShift`.
* `burnsideShift_one_le`, `burnsideShift_one_lt`, `burnsideShift_eq_burnsideShift_one_iff`,
  `burnsideShift_one_le_and_lt_one_half`, `burnsideShift_one_lt_and_lt_one_half`,
  `not_burnsideShift_one_lt_self`.

## Source correspondence

* `arXiv:1911.02824v1` (`main.tex`):
  * Section 2, Eq. (2.2) (lines 99–106): `existsUnique_burnsideFun_eq_factorial`,
    `existsUnique_mem_Ioo_burnsideFun_eq_factorial`, `burnsideShift`, `burnsideShift_mem_Ioo`,
    `burnsideFun_burnsideShift`, `burnsideProfile_add_burnsideShift`,
    `burnsideShift_eq_burnsideProfileOrderIso_symm_sub`.
  * Section 2 (monotonicity of `a_n`, lines 107–111): `burnsideShift_lt_succ`,
    `strictMonoOn_burnsideShift`, `burnsideFun_one_add_burnsideShift_succ`,
    `burnsideFun_burnsideShift_succ_lt_factorial_succ`,
    `burnsideFun_burnsideShift_succ_ne_factorial_succ`.
  * Section 2, Eq. (2.3) (lines 111–114): `burnsideShift_one_le`, `burnsideShift_one_lt`,
    `burnsideShift_eq_burnsideShift_one_iff`, `burnsideShift_one_le_and_lt_one_half`,
    `burnsideShift_one_lt_and_lt_one_half`, `not_burnsideShift_one_lt_self`.
  * Section 2 (root equation for `a_1`, lines 115–122): `burnsideShift_one_rpow_eq`,
    `burnsideShift_one_log_eq`.
  * Section 2, Eq. (2.4) (limit `lim_{n → ∞} a_n = 1 / 2`, lines 124–139):
    `tendsto_burnsideFun_burnsideShift_div_factorial`, `tendsto_stirling_reduced_burnsideShift`,
    `tendsto_exp_neg_mul_one_add_div_pow_burnsideShift`, `tendsto_rpow_div_sqrt_burnsideShift`,
    `tendsto_one_add_div_rpow_burnsideShift`, `tendsto_natCast_rpow_burnsideShift_sub_half`,
    `tendsto_burnsideShift`.

## Formalization notes

Two statement and proof-step discrepancies in Section 2 of `arXiv:1911.02824v1` (`main.tex`) are
recorded here (see also `README.md`, `## Formalization Notes`):
1. **Inverse-shift step (line 109)**: Because `f(x) = √(2 * π) * ((x + n) / e) ^ (x + n)` depends
   on `n`, `(n + 1)!` equals `burnsideFun (n + 1) (burnsideShift (n + 1)) =
   burnsideFun n (1 + burnsideShift (n + 1))` (`burnsideFun_one_add_burnsideShift_succ`), whereas
   for every `1 ≤ n` one has `burnsideFun n (burnsideShift (n + 1)) < (n + 1)!`
   (`burnsideFun_burnsideShift_succ_lt_factorial_succ`,
   `burnsideFun_burnsideShift_succ_ne_factorial_succ`). Thus applying the inverse of the
   fixed-`n` function `f` to `(n + 1)!` yields `1 + a_{n+1}` rather than `a_{n+1}`. The claimed
   strict monotonicity `a_n < a_{n+1}` for `1 ≤ n` holds nonetheless and is established via strict
   convexity of `t ↦ t * log t - t` (yielding increasing unit steps of `log ∘ burnsideProfile`)
   together with strict concavity of `log` (`burnsideShift_lt_succ`, `strictMonoOn_burnsideShift`).
2. **Boundary index `n = 1` in Eq. (2.3) (line 113)**: At `n = 1`, the displayed strict inequality
   `a_1 < a_n < lim_{k → ∞} a_k` specializes to `a_1 < a_1`, which fails by irreflexivity
   (`not_burnsideShift_one_lt_self`). The repaired bounds are `a_1 ≤ a_n < 1 / 2` for all `1 ≤ n`
   (`burnsideShift_one_le_and_lt_one_half`, with equality iff `n = 1` by
   `burnsideShift_eq_burnsideShift_one_iff`) and strict inequality `a_1 < a_n < 1 / 2` for all
   `2 ≤ n` (`burnsideShift_one_lt_and_lt_one_half`).
-/

public section

open scoped Asymptotics Nat Real Topology
open Filter Real Set

namespace Papers.arxiv_1911_02824

/-! ### Existence, uniqueness, and definition of Batir's Burnside shift sequence -/

/-- For every `1 ≤ n`, there exists a unique nonnegative real number `a` satisfying
`burnsideFun n a = n!`. -/
theorem existsUnique_burnsideFun_eq_factorial {n : ℕ} (hn : 1 ≤ n) :
    ∃! a : ℝ, 0 ≤ a ∧ burnsideFun n a = (n ! : ℝ) := by
  have hcont : ContinuousOn (burnsideFun n) (Set.Icc 0 (1 / 2)) :=
    (continuousOn_burnsideFun hn).mono Icc_subset_Ici_self
  have hmem : (n ! : ℝ) ∈ Set.Icc (burnsideFun n 0) (burnsideFun n (1 / 2)) :=
    ⟨(burnsideFun_zero_lt_factorial hn).le, (factorial_lt_burnsideFun_one_half n).le⟩
  obtain ⟨a, ha_mem, hfa⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2) hcont hmem
  refine ⟨a, ⟨ha_mem.1, hfa⟩, fun b ⟨hb0, hfb⟩ ↦ ?_⟩
  exact (strictMonoOn_burnsideFun hn).injOn hb0 ha_mem.1 (hfb.trans hfa.symm)

/-- For every `1 ≤ n`, there exists a unique `a ∈ Set.Ioo 0 (1 / 2)` satisfying
`burnsideFun n a = n!`. -/
theorem existsUnique_mem_Ioo_burnsideFun_eq_factorial {n : ℕ} (hn : 1 ≤ n) :
    ∃! a : ℝ, a ∈ Set.Ioo 0 (1 / 2) ∧ burnsideFun n a = (n ! : ℝ) := by
  have hcont : ContinuousOn (burnsideFun n) (Set.Icc 0 (1 / 2)) :=
    (continuousOn_burnsideFun hn).mono Icc_subset_Ici_self
  have hmem : (n ! : ℝ) ∈ Set.Icc (burnsideFun n 0) (burnsideFun n (1 / 2)) :=
    ⟨(burnsideFun_zero_lt_factorial hn).le, (factorial_lt_burnsideFun_one_half n).le⟩
  obtain ⟨a, ha_mem, hfa⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2) hcont hmem
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact (burnsideFun_zero_lt_factorial hn).ne hfa
  have ha_half : a ≠ 1 / 2 := by
    rintro rfl
    exact (factorial_lt_burnsideFun_one_half n).ne' hfa
  have ha_ioo : a ∈ Set.Ioo 0 (1 / 2) :=
    ⟨lt_of_le_of_ne ha_mem.1 ha0.symm, lt_of_le_of_ne ha_mem.2 ha_half⟩
  refine ⟨a, ⟨ha_ioo, hfa⟩, fun b ⟨hb_ioo, hfb⟩ ↦ ?_⟩
  exact (strictMonoOn_burnsideFun hn).injOn hb_ioo.1.le ha_ioo.1.le (hfb.trans hfa.symm)

/-- Batir's Burnside shift sequence `a_n`: for `1 ≤ n`, the unique nonnegative real root of
`burnsideFun n a = n!`, and `0` at `n = 0`. -/
noncomputable def burnsideShift (n : ℕ) : ℝ :=
  if hn : 1 ≤ n then (existsUnique_burnsideFun_eq_factorial hn).choose else 0

/-- Definitional unfolding of `burnsideShift`. -/
theorem burnsideShift_def (n : ℕ) :
    burnsideShift n =
      if hn : 1 ≤ n then (existsUnique_burnsideFun_eq_factorial hn).choose else 0 := by
  rfl

@[simp, grind =]
theorem burnsideShift_zero : burnsideShift 0 = 0 := by
  simp [burnsideShift_def]

private lemma burnsideShift_spec {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ burnsideShift n ∧ burnsideFun n (burnsideShift n) = (n ! : ℝ) := by
  simp only [burnsideShift_def, hn, ↓reduceDIte]
  exact (existsUnique_burnsideFun_eq_factorial hn).choose_spec.1

/-- For every `1 ≤ n`, `0 < burnsideShift n`. -/
theorem burnsideShift_pos {n : ℕ} (hn : 1 ≤ n) : 0 < burnsideShift n := by
  obtain ⟨ha0, hfa⟩ := burnsideShift_spec hn
  refine lt_of_le_of_ne ha0 ?_
  intro hzero
  rw [← hzero] at hfa
  exact (burnsideFun_zero_lt_factorial hn).ne hfa

/-- For every natural number `n`, `0 ≤ burnsideShift n`. -/
theorem burnsideShift_nonneg (n : ℕ) : 0 ≤ burnsideShift n := by
  by_cases hn : 1 ≤ n
  · exact (burnsideShift_pos hn).le
  · obtain rfl : n = 0 := by omega
    simp

/-- For every `1 ≤ n`, `burnsideShift n < 1 / 2`. -/
theorem burnsideShift_lt_one_half {n : ℕ} (hn : 1 ≤ n) : burnsideShift n < 1 / 2 := by
  obtain ⟨ha0, hfa⟩ := burnsideShift_spec hn
  by_contra! hge
  have hle : burnsideFun n (1 / 2) ≤ burnsideFun n (burnsideShift n) :=
    (strictMonoOn_burnsideFun hn).monotoneOn (by norm_num : (0 : ℝ) ≤ 1 / 2) ha0 hge
  linarith [factorial_lt_burnsideFun_one_half n]

/-- Global upper bound `burnsideShift n ≤ 1 / 2` for every natural number `n`. -/
theorem burnsideShift_le_one_half (n : ℕ) : burnsideShift n ≤ 1 / 2 := by
  by_cases hn : 1 ≤ n
  · exact (burnsideShift_lt_one_half hn).le
  · obtain rfl : n = 0 := by omega
    norm_num [burnsideShift_zero]

/-- For every `1 ≤ n`, `burnsideShift n` belongs to the open interval `(0, 1 / 2)`. -/
theorem burnsideShift_mem_Ioo {n : ℕ} (hn : 1 ≤ n) :
    burnsideShift n ∈ Set.Ioo 0 (1 / 2) :=
  ⟨burnsideShift_pos hn, burnsideShift_lt_one_half hn⟩

@[simp, grind =]
theorem burnsideFun_burnsideShift {n : ℕ} (hn : 1 ≤ n) :
    burnsideFun n (burnsideShift n) = (n ! : ℝ) :=
  (burnsideShift_spec hn).2

/-- Evaluation of `burnsideProfile` at `n + burnsideShift n` for `1 ≤ n`. -/
theorem burnsideProfile_add_burnsideShift {n : ℕ} (hn : 1 ≤ n) :
    burnsideProfile ((n : ℝ) + burnsideShift n) = (n ! : ℝ) := by
  rw [add_comm, ← burnsideFun_eq_burnsideProfile, burnsideFun_burnsideShift hn]

/-- Uniqueness characterization of `burnsideShift n` among nonnegative reals for `1 ≤ n`.
-/
theorem eq_burnsideShift_iff {n : ℕ} (hn : 1 ≤ n) {a : ℝ} (ha : 0 ≤ a) :
    a = burnsideShift n ↔ burnsideFun n a = (n ! : ℝ) := by
  constructor
  · rintro rfl
    exact burnsideFun_burnsideShift hn
  · intro hfa
    exact (strictMonoOn_burnsideFun hn).injOn ha (burnsideShift_nonneg n)
      (hfa.trans (burnsideFun_burnsideShift hn).symm)

/-- Uniqueness characterization of `burnsideShift n` on `Set.Ioo 0 (1 / 2)` for `1 ≤ n`. -/
theorem eq_burnsideShift_iff_mem_Ioo {n : ℕ} (hn : 1 ≤ n) {a : ℝ} :
    a = burnsideShift n ↔ a ∈ Set.Ioo 0 (1 / 2) ∧ burnsideFun n a = (n ! : ℝ) := by
  constructor
  · rintro rfl
    exact ⟨burnsideShift_mem_Ioo hn, burnsideFun_burnsideShift hn⟩
  · rintro ⟨ha, hfa⟩
    exact (eq_burnsideShift_iff hn ha.1.le).mpr hfa

/-- Explicit formula for `burnsideShift n` (`1 ≤ n`) in terms of the inverse order
isomorphism `burnsideProfileOrderIso.symm` on `(√(2 * π) * exp (-1), ∞)`. -/
theorem burnsideShift_eq_burnsideProfileOrderIso_symm_sub {n : ℕ} (hn : 1 ≤ n) :
    burnsideShift n =
      (burnsideProfileOrderIso.symm
        ⟨(n ! : ℝ), lt_of_lt_of_le
          (burnsideProfile_one_eq_mul_exp_neg ▸ burnsideProfile_one_lt_one)
          (Nat.one_le_cast.mpr (Nat.factorial_pos n))⟩ : ℝ) - n := by
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have ha_pos : 0 < burnsideShift n := burnsideShift_pos hn
  have hinv :
      (burnsideProfileOrderIso.symm
        ⟨(n ! : ℝ), lt_of_lt_of_le
          (burnsideProfile_one_eq_mul_exp_neg ▸ burnsideProfile_one_lt_one)
          (Nat.one_le_cast.mpr (Nat.factorial_pos n))⟩ : ℝ) =
        (n : ℝ) + burnsideShift n :=
    (burnsideProfileOrderIso_symm_eq_iff _).mpr
      ⟨by linarith, burnsideProfile_add_burnsideShift hn⟩
  linarith

/-! ### Strict monotonicity of `burnsideShift` and inverse-shift analysis -/

/-- Batir's Burnside shift sequence is strictly increasing step-by-step: for every `1 ≤ n`,
`burnsideShift n < burnsideShift (n + 1)`. -/
theorem burnsideShift_lt_succ {n : ℕ} (hn : 1 ≤ n) :
    burnsideShift n < burnsideShift (n + 1) := by
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hmem := burnsideShift_mem_Ioo hn
  let t : ℝ := (n : ℝ) + burnsideShift n
  have ht_pos : 0 < t := by dsimp only [t]; linarith [hmem.1]
  have ht_lt : t < (n : ℝ) + 1 / 2 := by dsimp only [t]; linarith [hmem.2]
  have hnhalf_pos : 0 < (n : ℝ) + 1 / 2 := by linarith
  have hstep := strictMonoOn_log_burnsideProfile_step ht_pos hnhalf_pos ht_lt
  let u : ℝ := (n : ℝ) + 1
  have hu : 1 / 2 < u := by dsimp only [u]; linarith
  have hmid := mul_log_add_half_sub_mul_log_sub_half_lt hu
  have hrhs :
      log (burnsideProfile ((n : ℝ) + 1 / 2 + 1)) - log (burnsideProfile ((n : ℝ) + 1 / 2)) =
        (u + 1 / 2) * log (u + 1 / 2) - (u - 1 / 2) * log (u - 1 / 2) - 1 := by
    rw [log_burnsideProfile (by linarith : 0 < (n : ℝ) + 1 / 2 + 1),
      log_burnsideProfile hnhalf_pos]
    dsimp only [u]
    rw [show (n : ℝ) + 1 + 1 / 2 = (n : ℝ) + 1 / 2 + 1 by ring,
      show (n : ℝ) + 1 - 1 / 2 = (n : ℝ) + 1 / 2 by ring]
    ring
  have hlog_step : log (burnsideProfile (t + 1)) - log (burnsideProfile t) < log ((n : ℝ) + 1) := by
    dsimp only [u] at hmid hrhs
    linarith
  have hbt : burnsideProfile t = (n ! : ℝ) := burnsideProfile_add_burnsideShift hn
  have hbt1 :
      burnsideProfile (((n + 1 : ℕ) : ℝ) + burnsideShift (n + 1)) = ((n + 1) ! : ℝ) :=
    burnsideProfile_add_burnsideShift (by omega)
  have hfac_pos : 0 < (n ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hu_pos : 0 < (n : ℝ) + 1 := by linarith
  have hlog_fac : log ((n + 1) ! : ℝ) = log (n ! : ℝ) + log ((n : ℝ) + 1) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      log_mul hu_pos.ne' hfac_pos.ne', add_comm]
  have hlog_lt :
      log (burnsideProfile (t + 1)) <
        log (burnsideProfile (((n + 1 : ℕ) : ℝ) + burnsideShift (n + 1))) := by
    rw [hbt] at hlog_step
    rw [hbt1, hlog_fac]
    linarith
  have ht1_pos : 0 < t + 1 := by linarith
  have ht1_ge : 1 ≤ t + 1 := by linarith
  have hs1_ge : 1 ≤ ((n + 1 : ℕ) : ℝ) + burnsideShift (n + 1) := by
    have hns : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast (by omega : 1 ≤ n + 1)
    linarith [burnsideShift_nonneg (n + 1)]
  have hs1_pos : 0 < ((n + 1 : ℕ) : ℝ) + burnsideShift (n + 1) := by linarith
  have hprof_lt :
      burnsideProfile (t + 1) < burnsideProfile (((n + 1 : ℕ) : ℝ) + burnsideShift (n + 1)) :=
    (log_lt_log_iff (burnsideProfile_pos ht1_pos) (burnsideProfile_pos hs1_pos)).mp hlog_lt
  have harg_lt : t + 1 < ((n + 1 : ℕ) : ℝ) + burnsideShift (n + 1) := by
    by_contra! hle
    exact not_le_of_gt hprof_lt (strictMonoOn_burnsideProfile.monotoneOn hs1_ge ht1_ge hle)
  dsimp only [t] at harg_lt
  rw [Nat.cast_add, Nat.cast_one] at harg_lt
  linarith

/-- `burnsideShift` is strictly increasing on `[1, ∞)`. -/
theorem strictMonoOn_burnsideShift : StrictMonoOn burnsideShift (Set.Ici 1) := by
  intro m hm k hk hmk
  rw [Set.mem_Ici] at hm
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hmk
  clear hk hmk
  induction d with
  | zero =>
    simpa using burnsideShift_lt_succ hm
  | succ d ih =>
    have h2 : burnsideShift (m + d + 1) < burnsideShift (m + d + 1 + 1) :=
      burnsideShift_lt_succ (by omega)
    simpa [Nat.add_assoc] using lt_trans ih h2

/-- Shifted factorial identity `burnsideFun n (1 + burnsideShift (n + 1)) = (n + 1)!` for every
natural number `n`: the preimage of `(n + 1)!` under `burnsideFun n` is `1 + burnsideShift (n + 1)`.
-/
theorem burnsideFun_one_add_burnsideShift_succ (n : ℕ) :
    burnsideFun n (1 + burnsideShift (n + 1)) = ((n + 1) ! : ℝ) := by
  rw [burnsideFun_one_add, burnsideFun_burnsideShift (by omega)]

/-- For every `1 ≤ n`, evaluating the fixed-`n` function `burnsideFun n` at the unshifted next term
`burnsideShift (n + 1)` is strictly smaller than `(n + 1)!`. -/
theorem burnsideFun_burnsideShift_succ_lt_factorial_succ {n : ℕ} (hn : 1 ≤ n) :
    burnsideFun n (burnsideShift (n + 1)) < ((n + 1) ! : ℝ) := by
  rw [← burnsideFun_one_add_burnsideShift_succ n]
  have h0 : 0 ≤ burnsideShift (n + 1) := burnsideShift_nonneg (n + 1)
  exact strictMonoOn_burnsideFun hn h0 (Set.mem_Ici.mpr (by linarith)) (by linarith)

/-- Counterexample to the literal unshifted inverse relation `a_{n+1} = f_n⁻¹((n + 1)!)`: for every
`1 ≤ n`, `burnsideFun n (burnsideShift (n + 1)) ≠ (n + 1)!`. -/
theorem burnsideFun_burnsideShift_succ_ne_factorial_succ {n : ℕ} (hn : 1 ≤ n) :
    burnsideFun n (burnsideShift (n + 1)) ≠ ((n + 1) ! : ℝ) :=
  (burnsideFun_burnsideShift_succ_lt_factorial_succ hn).ne

/-! ### Characterization of `burnsideShift 1` -/

/-- Defining power equation for `a_1 = burnsideShift 1`:
`√(2 * π) * ((burnsideShift 1 + 1) / exp 1) ^ (burnsideShift 1 + 1) = 1`. -/
theorem burnsideShift_one_rpow_eq :
    √(2 * π) * ((burnsideShift 1 + 1) / exp 1) ^ (burnsideShift 1 + 1) = 1 := by
  have h := burnsideFun_burnsideShift (le_rfl : 1 ≤ 1)
  rw [burnsideFun_def, Nat.cast_one, Nat.factorial_one, Nat.cast_one] at h
  exact h

/-- Logarithmic root equation for `a_1 = burnsideShift 1`:
`burnsideShift 1 + 1 - (burnsideShift 1 + 1) * log (burnsideShift 1 + 1) - log (√(2 * π)) = 0`. -/
theorem burnsideShift_one_log_eq :
    burnsideShift 1 + 1 - (burnsideShift 1 + 1) * log (burnsideShift 1 + 1) - log (√(2 * π)) =
      0 := by
  have hpos : 0 < burnsideShift 1 + (1 : ℕ) := by
    rw [Nat.cast_one]
    linarith [burnsideShift_pos (le_rfl : 1 ≤ 1)]
  have hlog := log_burnsideFun (n := 1) (x := burnsideShift 1) hpos
  rw [burnsideFun_burnsideShift (le_rfl : 1 ≤ 1), Nat.factorial_one, Nat.cast_one, log_one,
    ← log_sqrt (by positivity : (0 : ℝ) ≤ 2 * π)] at hlog
  linarith

/-! ### Convergence `lim_{n → ∞} burnsideShift n = 1 / 2` via Stirling's formula -/

/-- Limit form of the defining equation `f(a_n) = n!`:
`√(2 * π) * ((n + burnsideShift n) / exp 1) ^ (n + burnsideShift n) / n! → 1` as `n → ∞`. -/
theorem tendsto_burnsideFun_burnsideShift_div_factorial :
    Filter.Tendsto
      (fun n : ℕ ↦
        √(2 * π) * (((n : ℝ) + burnsideShift n) / exp 1) ^ ((n : ℝ) + burnsideShift n) /
          (n ! : ℝ))
      Filter.atTop (nhds 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hfac_ne : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [← burnsideProfile_def, burnsideProfile_add_burnsideShift hn, div_self hfac_ne]

/-- Stirling-reduced limit for `burnsideShift`:
`((n + burnsideShift n) ^ burnsideShift n * exp (-burnsideShift n) *
  (1 + burnsideShift n / n) ^ n) / √n → 1` as `n → ∞`. -/
theorem tendsto_stirling_reduced_burnsideShift :
    Filter.Tendsto
      (fun n : ℕ ↦
        ((n : ℝ) + burnsideShift n) ^ burnsideShift n * exp (-burnsideShift n) *
          (1 + burnsideShift n / (n : ℝ)) ^ n / √(n : ℝ))
      Filter.atTop (nhds 1) := by
  have hnz : ∀ᶠ n : ℕ in Filter.atTop, (n : ℝ) ^ n * exp (-(n : ℝ)) * √(2 * π * n) ≠ 0 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    positivity
  have hst :
      Tendsto (fun n : ℕ ↦ (n ! : ℝ) / ((n : ℝ) ^ n * exp (-(n : ℝ)) * √(2 * π * n)))
        atTop (𝓝 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one hnz).mp factorial_isEquivalent_stirling_formula
  refine hst.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have ha_nonneg : 0 ≤ burnsideShift n := burnsideShift_nonneg n
  have hna_pos : 0 < (n : ℝ) + burnsideShift n := by linarith
  have hdiv_pos : 0 < ((n : ℝ) + burnsideShift n) / exp 1 := div_pos hna_pos (exp_pos 1)
  rw [← burnsideProfile_add_burnsideShift hn, burnsideProfile_def,
    rpow_add hdiv_pos, rpow_natCast, div_pow,
    div_rpow hna_pos.le (exp_pos 1).le, exp_one_rpow,
    ← exp_nat_mul, mul_one,
    show (n : ℝ) + burnsideShift n = (n : ℝ) * (1 + burnsideShift n / (n : ℝ)) by
      field_simp [hn_pos.ne'],
    mul_pow, show 2 * π * (n : ℝ) = (2 * π) * (n : ℝ) by ring,
    sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * π),
    show ((n : ℝ) * (1 + burnsideShift n / (n : ℝ))) = (n : ℝ) + burnsideShift n by
      field_simp [hn_pos.ne']]
  have hsq2pi : √(2 * π) ≠ 0 := by positivity
  have hnpow : (n : ℝ) ^ n ≠ 0 := pow_ne_zero n hn_pos.ne'
  have hexpn : exp (n : ℝ) ≠ 0 := (exp_pos (n : ℝ)).ne'
  have hexp_neg_n : exp (-(n : ℝ)) = (exp (n : ℝ))⁻¹ := exp_neg (n : ℝ)
  have hexp_neg_a : exp (-burnsideShift n) = (exp (burnsideShift n))⁻¹ :=
    exp_neg (burnsideShift n)
  rw [hexp_neg_n, hexp_neg_a]
  field_simp [hsq2pi, hnpow, hexpn, (exp_pos (burnsideShift n)).ne', (sqrt_pos.mpr hn_pos).ne']

/-- Quadratic lower bound `u - u ^ 2 / 2 ≤ log (1 + u)` for `0 ≤ u`. -/
private lemma sub_sq_div_two_le_log_one_add {u : ℝ} (hu : 0 ≤ u) :
    u - u ^ 2 / 2 ≤ log (1 + u) := by
  let g : ℝ → ℝ := fun t ↦ log (1 + t) - (t - t ^ 2 / 2)
  have hd {t : ℝ} (ht : 0 ≤ t) : HasDerivAt g (t ^ 2 / (1 + t)) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ log (1 + s)) ((1 + t)⁻¹) t := by
      have hc := (hasDerivAt_log (by linarith : 1 + t ≠ 0)).comp t ((hasDerivAt_id t).const_add 1)
      simpa [Function.comp_def] using hc
    have h2 : HasDerivAt (fun s : ℝ ↦ s - s ^ 2 / 2) (1 - t) t := by
      have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
        have hc := ((hasDerivAt_pow 2 t).div_const 2)
        refine hc.congr_deriv ?_
        ring
      exact (hasDerivAt_id t).sub hsq
    refine (h1.sub h2).congr_deriv ?_
    have hpos : 1 + t ≠ 0 := by linarith
    field_simp [hpos]
    ring
  have hmono : MonotoneOn g (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t ht ↦ (hd ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    · rw [interior_Ici] at ht
      exact (hd ht.le).differentiableAt.differentiableWithinAt
    · rw [interior_Ici] at ht
      change 0 < t at ht
      rw [(hd ht.le).deriv]
      exact div_nonneg (sq_nonneg t) (by linarith)
  have h0 : g 0 ≤ g u := hmono (le_refl 0) hu hu
  dsimp only [g] at h0
  simp only [add_zero, log_one, zero_pow (by norm_num : 2 ≠ 0), zero_div, sub_zero] at h0
  linarith

/-- Exponential cancelation limit `exp (-burnsideShift n) * (1 + burnsideShift n / n) ^ n → 1` as
`n → ∞`. -/
theorem tendsto_exp_neg_mul_one_add_div_pow_burnsideShift :
    Filter.Tendsto
      (fun n : ℕ ↦ exp (-burnsideShift n) * (1 + burnsideShift n / (n : ℝ)) ^ n)
      Filter.atTop (nhds 1) := by
  have hlog :
      Tendsto (fun n : ℕ ↦ -burnsideShift n + (n : ℝ) * log (1 + burnsideShift n / (n : ℝ)))
        atTop (𝓝 0) := by
    have hlow : Tendsto (fun n : ℕ ↦ -(1 / (8 * (n : ℝ)))) atTop (𝓝 0) := by
      have h := (tendsto_const_nhds (x := (1 : ℝ)).div_atTop
        (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 8))).neg
      simpa using h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have ha0 : 0 ≤ burnsideShift n := burnsideShift_nonneg n
      have ha_half : burnsideShift n ≤ 1 / 2 := burnsideShift_le_one_half n
      have hu0 : 0 ≤ burnsideShift n / (n : ℝ) := div_nonneg ha0 hn_pos.le
      have hquad := sub_sq_div_two_le_log_one_add hu0
      have hmul := mul_le_mul_of_nonneg_left hquad hn_pos.le
      have hsq : burnsideShift n ^ 2 ≤ 1 / 4 := by nlinarith
      have hstep1 :
          (n : ℝ) * (burnsideShift n / (n : ℝ) - (burnsideShift n / (n : ℝ)) ^ 2 / 2) =
            burnsideShift n - burnsideShift n ^ 2 / (2 * (n : ℝ)) := by
        field_simp [hn_pos.ne']
      have hstep2 : burnsideShift n ^ 2 / (2 * (n : ℝ)) ≤ 1 / (8 * (n : ℝ)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      linarith
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hu0 : 0 ≤ burnsideShift n / (n : ℝ) := div_nonneg (burnsideShift_nonneg n) hn_pos.le
      have hle : log (1 + burnsideShift n / (n : ℝ)) ≤ burnsideShift n / (n : ℝ) := by
        have hexp : 1 + burnsideShift n / (n : ℝ) ≤ exp (burnsideShift n / (n : ℝ)) := by
          linarith [add_one_le_exp (burnsideShift n / (n : ℝ))]
        exact (log_le_iff_le_exp (by linarith)).mpr hexp
      have hmul : (n : ℝ) * log (1 + burnsideShift n / (n : ℝ)) ≤ burnsideShift n := by
        calc
          (n : ℝ) * log (1 + burnsideShift n / (n : ℝ)) ≤
              (n : ℝ) * (burnsideShift n / (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hle hn_pos.le
          _ = burnsideShift n := mul_div_cancel₀ _ hn_pos.ne'
      linarith
  have hexp := (Real.continuous_exp.tendsto 0).comp hlog
  rw [exp_zero] at hexp
  refine hexp.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have h1pos : 0 < 1 + burnsideShift n / (n : ℝ) := by
    have : 0 ≤ burnsideShift n / (n : ℝ) := div_nonneg (burnsideShift_nonneg n) hn_pos.le
    linarith
  rw [Function.comp_apply, exp_add, exp_nat_mul, exp_log h1pos]

/-- Power-to-square-root ratio limit `((n + burnsideShift n) ^ burnsideShift n) / √n → 1` as
`n → ∞`. -/
theorem tendsto_rpow_div_sqrt_burnsideShift :
    Filter.Tendsto
      (fun n : ℕ ↦ ((n : ℝ) + burnsideShift n) ^ burnsideShift n / √(n : ℝ))
      Filter.atTop (nhds 1) := by
  have hdiv := tendsto_stirling_reduced_burnsideShift.div
    tendsto_exp_neg_mul_one_add_div_pow_burnsideShift one_ne_zero
  rw [div_one] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have h1pos : 0 < 1 + burnsideShift n / (n : ℝ) := by
    have : 0 ≤ burnsideShift n / (n : ℝ) := div_nonneg (burnsideShift_nonneg n) hn_pos.le
    linarith
  have hpow_ne : (1 + burnsideShift n / (n : ℝ)) ^ n ≠ 0 := pow_ne_zero n h1pos.ne'
  have hexp_ne : exp (-burnsideShift n) ≠ 0 := (exp_pos _).ne'
  dsimp only [Pi.div_apply]
  rw [mul_assoc (((n : ℝ) + burnsideShift n) ^ burnsideShift n), div_right_comm,
    mul_div_cancel_right₀ _ (mul_ne_zero hexp_ne hpow_ne)]

/-- Auxiliary factor limit `(1 + burnsideShift n / n) ^ burnsideShift n → 1` as `n → ∞`. -/
theorem tendsto_one_add_div_rpow_burnsideShift :
    Filter.Tendsto
      (fun n : ℕ ↦ (1 + burnsideShift n / (n : ℝ)) ^ burnsideShift n)
      Filter.atTop (nhds 1) := by
  have hup : Tendsto (fun n : ℕ ↦ 1 + (1 / 2 : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
    have h := tendsto_const_nhds (x := (1 : ℝ)).add
      ((tendsto_const_nhds (x := (1 / 2 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
    simpa using h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hbase : 1 ≤ 1 + burnsideShift n / (n : ℝ) := by
      have : 0 ≤ burnsideShift n / (n : ℝ) := div_nonneg (burnsideShift_nonneg n) hn_pos.le
      linarith
    exact one_le_rpow hbase (burnsideShift_nonneg n)
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hdiv_nonneg : 0 ≤ burnsideShift n / (n : ℝ) :=
      div_nonneg (burnsideShift_nonneg n) hn_pos.le
    have hbase : 1 ≤ 1 + burnsideShift n / (n : ℝ) := by linarith
    have ha1 : burnsideShift n ≤ 1 := by linarith [burnsideShift_le_one_half n]
    calc
      (1 + burnsideShift n / (n : ℝ)) ^ burnsideShift n ≤
          (1 + burnsideShift n / (n : ℝ)) ^ (1 : ℝ) :=
        rpow_le_rpow_of_exponent_le hbase ha1
      _ = 1 + burnsideShift n / (n : ℝ) := rpow_one _
      _ ≤ 1 + (1 / 2) / (n : ℝ) := by
        gcongr
        exact burnsideShift_le_one_half n

/-- Residual power limit `n ^ (burnsideShift n - 1 / 2) → 1` as `n → ∞`. -/
theorem tendsto_natCast_rpow_burnsideShift_sub_half :
    Filter.Tendsto
      (fun n : ℕ ↦ (n : ℝ) ^ (burnsideShift n - 1 / 2))
      Filter.atTop (nhds 1) := by
  have hdiv := tendsto_rpow_div_sqrt_burnsideShift.div
    tendsto_one_add_div_rpow_burnsideShift one_ne_zero
  rw [div_one] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have h1pos : 0 < 1 + burnsideShift n / (n : ℝ) := by
    have : 0 ≤ burnsideShift n / (n : ℝ) := div_nonneg (burnsideShift_nonneg n) hn_pos.le
    linarith
  have hrpow_ne : (1 + burnsideShift n / (n : ℝ)) ^ burnsideShift n ≠ 0 :=
    (rpow_pos_of_pos h1pos _).ne'
  dsimp only [Pi.div_apply]
  rw [show (n : ℝ) + burnsideShift n = (n : ℝ) * (1 + burnsideShift n / (n : ℝ)) by
    field_simp [hn_pos.ne'],
    mul_rpow hn_pos.le h1pos.le, sqrt_eq_rpow, rpow_sub hn_pos, div_right_comm,
    mul_div_cancel_right₀ _ hrpow_ne]

/-- Batir's Burnside shift sequence `burnsideShift` converges to `1 / 2` as `n → ∞`. -/
theorem tendsto_burnsideShift :
    Filter.Tendsto burnsideShift Filter.atTop (nhds (1 / 2)) := by
  have hlog_pow :
      Tendsto (fun n : ℕ ↦ log ((n : ℝ) ^ (burnsideShift n - 1 / 2))) atTop (𝓝 0) := by
    have h := (continuousAt_log one_ne_zero).tendsto.comp
      tendsto_natCast_rpow_burnsideShift_sub_half
    simpa only [Function.comp_def, log_one] using h
  have hprod : Tendsto (fun n : ℕ ↦ (burnsideShift n - 1 / 2) * log (n : ℝ)) atTop (𝓝 0) := by
    refine hlog_pow.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    rw [log_rpow hn_pos]
  have hlog2_pos : 0 < log (2 : ℝ) := log_pos one_lt_two
  have hub :
      Tendsto (fun n : ℕ ↦ |(burnsideShift n - 1 / 2) * log (n : ℝ)| / log (2 : ℝ))
        atTop (𝓝 0) := by
    simpa using (tendsto_zero_iff_norm_tendsto_zero.mp hprod).div_const (log (2 : ℝ))
  have hsub : Tendsto (fun n : ℕ ↦ burnsideShift n - 1 / 2) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hub
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn2 : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
    have hlog_le : log (2 : ℝ) ≤ log (n : ℝ) := log_le_log zero_lt_two hn2
    have hlogn_nonneg : 0 ≤ log (n : ℝ) := le_trans hlog2_pos.le hlog_le
    rw [Real.norm_eq_abs, le_div_iff₀ hlog2_pos, abs_mul, abs_of_nonneg hlogn_nonneg]
    exact mul_le_mul_of_nonneg_left hlog_le (abs_nonneg _)
  have hlim := hsub.add_const (1 / 2 : ℝ)
  simpa only [sub_add_cancel, zero_add] using hlim

/-! ### Sharp two-sided bounds on `burnsideShift` and the `n = 1` boundary -/

/-- Lower bound `burnsideShift 1 ≤ burnsideShift n` for every `1 ≤ n`. -/
theorem burnsideShift_one_le {n : ℕ} (hn : 1 ≤ n) :
    burnsideShift 1 ≤ burnsideShift n :=
  strictMonoOn_burnsideShift.monotoneOn (le_refl 1) hn hn

/-- Strict lower bound `burnsideShift 1 < burnsideShift n` for every `2 ≤ n`. -/
theorem burnsideShift_one_lt {n : ℕ} (hn : 2 ≤ n) :
    burnsideShift 1 < burnsideShift n :=
  strictMonoOn_burnsideShift (le_refl 1) (by omega : 1 ≤ n) (by omega : 1 < n)

/-- For `1 ≤ n`, `burnsideShift n = burnsideShift 1` holds if and only if `n = 1`. -/
theorem burnsideShift_eq_burnsideShift_one_iff {n : ℕ} (hn : 1 ≤ n) :
    burnsideShift n = burnsideShift 1 ↔ n = 1 := by
  constructor
  · intro h
    exact strictMonoOn_burnsideShift.injOn hn (le_refl 1) h
  · rintro rfl
    rfl

/-- Repaired two-sided bound on Batir's Burnside shift sequence for all `1 ≤ n`:
`burnsideShift 1 ≤ burnsideShift n ∧ burnsideShift n < 1 / 2`. -/
theorem burnsideShift_one_le_and_lt_one_half {n : ℕ} (hn : 1 ≤ n) :
    burnsideShift 1 ≤ burnsideShift n ∧ burnsideShift n < 1 / 2 :=
  ⟨burnsideShift_one_le hn, burnsideShift_lt_one_half hn⟩

/-- Strict two-sided bound on Batir's Burnside shift sequence for all `2 ≤ n`:
`burnsideShift 1 < burnsideShift n ∧ burnsideShift n < 1 / 2`. -/
theorem burnsideShift_one_lt_and_lt_one_half {n : ℕ} (hn : 2 ≤ n) :
    burnsideShift 1 < burnsideShift n ∧ burnsideShift n < 1 / 2 :=
  ⟨burnsideShift_one_lt hn, burnsideShift_lt_one_half (by omega)⟩

/-- Boundary witness at `n = 1` showing that the literal strict inequality
`burnsideShift 1 < burnsideShift n` does not hold at `n = 1`. -/
theorem not_burnsideShift_one_lt_self : ¬ burnsideShift 1 < burnsideShift 1 :=
  lt_irrefl (burnsideShift 1)

end Papers.arxiv_1911_02824
