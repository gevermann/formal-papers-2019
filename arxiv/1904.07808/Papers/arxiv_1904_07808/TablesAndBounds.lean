module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas B. G. Blobel, "An Asymptotic Form of
   the Generating Function \prod_{k=1}^\infty (1+x^k/k)", arXiv:1904.07808 (v1, 2019-04-15),
   https://arxiv.org/abs/1904.07808. Original paper copyright (c) 2019 Andreas B. G. Blobel,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md.
-/

public import Papers.arxiv_1904_07808.SequenceLimit

import PaperLib.NumberTheory.Harmonic.OddHarmonic
import PaperLib.NumberTheory.Harmonic.OddZetaBound
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Approximations `Δ_m` and `C_m`, Alternating Brackets, and Certified Numerical Tables

This module formalizes the correction sequence `Δ_m`, the resulting approximants
`C_m = 2 / \exp(1 + Δ_m)`, convergence `Δ_m → Δ` and `C_m → C`, strict alternating brackets
`C_{2j} < C < C_{2j+1}` for all `j ≥ 1`, the exact rational evaluation `\zeta(10) =
\pi^{10} / 93555`, the certified 6-decimal zeta table (`k = 2..11`,
`Papers.arxiv_1904_07808.table_field_zeta` ), the certified 7-decimal approximation table (`m =
1..13`,
`Papers.arxiv_1904_07808.table_field_C`), and the tight enclosure `C ∈ (0.56145, 0.56147)`.

## Main declarations

- `Papers.arxiv_1904_07808.deltaApprox` , `Papers.arxiv_1904_07808.deltaApprox_def` ,
  `Papers.arxiv_1904_07808.deltaApprox_zero` ,
  `Papers.arxiv_1904_07808.deltaApprox_one`, `Papers.arxiv_1904_07808.deltaApprox_succ`,
  `Papers.arxiv_1904_07808.deltaApprox_eq_sum_range`: finite alternating sums `\Delta_m`.
- `Papers.arxiv_1904_07808.cApprox` , `Papers.arxiv_1904_07808.cApprox_def` ,
  `Papers.arxiv_1904_07808.cApprox_one` ,
  `Papers.arxiv_1904_07808.tendsto_deltaApprox`, `Papers.arxiv_1904_07808.tendsto_cApprox`:
  approximants `C_m` and convergence to `\Delta` and `C`.
- `Papers.arxiv_1904_07808.deltaApprox_odd_lt_deltaConst` ,
  `Papers.arxiv_1904_07808.deltaConst_lt_deltaApprox_even` ,
  `Papers.arxiv_1904_07808.cApprox_even_lt_asymptoticC` ,
  `Papers.arxiv_1904_07808.asymptoticC_lt_cApprox_odd` ,
  `Papers.arxiv_1904_07808.cApprox_alternating_lt` : strict alternating brackets around `\Delta` and
  `C` .
- `Papers.arxiv_1904_07808.riemannZeta_ten_re`, `Papers.arxiv_1904_07808.table_field_zeta`:
  closed form `\mathrm{Re}\,\zeta(10) = \pi^{10} / 93555` and certified 6-decimal enclosures for
  `\mathrm{Re}\,\zeta(k) - 1` (`k = 2..11`).
- `Papers.arxiv_1904_07808.table_field_C`, `Papers.arxiv_1904_07808.asymptoticC_mem_Ioo`:
  certified `10^{-7}` enclosures for `\Delta_m` and `C_m` (`m = 1..13`) and the enclosure
  `0.56145 < C < 0.56147`.

## Source correspondence

Corresponds to `BlobelPapers.arxiv_1904_07808.tex` (lines 165–188, 222–264, 373–377):
- Unnumbered Zeta Table: `Papers.arxiv_1904_07808.riemannZeta_ten_re` ,
  `Papers.arxiv_1904_07808.table_field_zeta` .
- `Eqs. (15)–(16)`: `Papers.arxiv_1904_07808.deltaApprox`, `Papers.arxiv_1904_07808.cApprox`,
  `Papers.arxiv_1904_07808.tendsto_deltaApprox`, `Papers.arxiv_1904_07808.tendsto_cApprox`.
- `Table 1`: `Papers.arxiv_1904_07808.table_field_C`.
- Conclusion (`C = 0.56146\dots`): `Papers.arxiv_1904_07808.asymptoticC_mem_Ioo`.
-/

@[expose] public section

open Filter
open scoped Finset Nat Topology

namespace Papers.arxiv_1904_07808

/-! ### Finite Zeta Corrections `\Delta_m`, Approximants `C_m`, and Alternating Brackets -/

/-- Partial zeta correction `\Delta_m`: `0` for `m ≤ 1` and
`∑_{k=2}^m ((-1)^k / k) (Re ζ(k) - 1)` for `m ≥ 2`. -/
noncomputable def deltaApprox (m : ℕ) : ℝ :=
  if m ≤ 1 then 0
  else ∑ k ∈ Finset.Ico 2 (m + 1), (-1 : ℝ) ^ k / (k : ℝ) * ((riemannZeta (k : ℂ)).re - 1)

/-- Definitional unfolding of `Papers.arxiv_1904_07808.deltaApprox`. -/
theorem deltaApprox_def (m : ℕ) :
    deltaApprox m = if m ≤ 1 then 0 else
      ∑ k ∈ Finset.Ico 2 (m + 1), (-1 : ℝ) ^ k / (k : ℝ) * ((riemannZeta (k : ℂ)).re - 1) :=
  rfl

/-- At `m = 0`, `deltaApprox 0 = 0`. -/
@[simp, grind =]
theorem deltaApprox_zero : deltaApprox 0 = 0 := by
  simp [deltaApprox_def]

/-- At `m = 1`, `deltaApprox 1 = 0`. -/
@[simp, grind =]
theorem deltaApprox_one : deltaApprox 1 = 0 := by
  simp [deltaApprox_def]

/-- Step recurrence `Δ_{m+1} = Δ_m + ((-1)^{m+1} / (m + 1)) (Re ζ(m + 1) - 1)` for `1 ≤ m`. -/
theorem deltaApprox_succ {m : ℕ} (hm : 1 ≤ m) :
    deltaApprox (m + 1) =
      deltaApprox m +
        (-1 : ℝ) ^ (m + 1) / (m + 1 : ℝ) * ((riemannZeta ((m + 1 : ℕ) : ℂ)).re - 1) := by
  by_cases hm1 : m = 1
  · subst hm1
    rw [deltaApprox_def, deltaApprox_one, zero_add]
    simp only [show ¬(1 + 1 ≤ 1) by decide, ↓reduceIte]
    rw [Finset.sum_Ico_succ_top (by decide), Finset.Ico_self, Finset.sum_empty, zero_add]
    push_cast
    norm_num
  · have hm2 : 2 ≤ m := by omega
    rw [deltaApprox_def, ite_eq_right_iff.mpr (fun h ↦ by omega),
      deltaApprox_def, ite_eq_right_iff.mpr (fun h ↦ by omega),
      Finset.sum_Ico_succ_top (by omega)]
    push_cast
    rfl

private noncomputable def deltaTerm (j : ℕ) : ℝ :=
  ((riemannZeta ((j + 2 : ℕ) : ℂ)).re - 1) / (j + 2 : ℝ)

/-- Shifted range form `Δ_m = ∑_{j=0}^{m-2} (-1)^j (Re ζ(j + 2) - 1) / (j + 2)` for `1 ≤ m`. -/
theorem deltaApprox_eq_sum_range {m : ℕ} (hm : 1 ≤ m) :
    deltaApprox m =
      ∑ j ∈ Finset.range (m - 1),
        (-1 : ℝ) ^ j * (((riemannZeta ((j + 2 : ℕ) : ℂ)).re - 1) / (j + 2 : ℝ)) := by
  by_cases hm1 : m = 1
  · subst hm1; simp
  · have hm2 : 2 ≤ m := by omega
    rw [deltaApprox_def, ite_eq_right_iff.mpr (fun h ↦ by omega), Finset.sum_Ico_eq_sum_range]
    rw [show m + 1 - 2 = m - 1 by omega]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hpow : (-1 : ℝ) ^ (2 + j) = (-1 : ℝ) ^ j := by rw [pow_add]; norm_num
    rw [hpow, Nat.add_comm 2 j]
    push_cast
    ring

/-- Finite approximant `C_m = 2 / \exp(1 + Δ_m)`. -/
noncomputable def cApprox (m : ℕ) : ℝ :=
  2 / Real.exp (1 + deltaApprox m)

/-- Definitional unfolding of `Papers.arxiv_1904_07808.cApprox`. -/
theorem cApprox_def (m : ℕ) : cApprox m = 2 / Real.exp (1 + deltaApprox m) :=
  rfl

/-- At `m = 1`, `C_1 = 2 / e`. -/
theorem cApprox_one : cApprox 1 = 2 / Real.exp 1 := by
  simp [cApprox_def]

/-- Convergence `Δ_m → Δ` as `m → ∞`. -/
theorem tendsto_deltaApprox : Tendsto deltaApprox atTop (𝓝 deltaConst) := by
  have hsub : Tendsto (fun m : ℕ ↦ m - 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b + 1, fun _ ha ↦ by omega⟩
  have hhas : HasSum
      (fun j : ℕ ↦ (-1 : ℝ) ^ j * (((riemannZeta ((j + 2 : ℕ) : ℂ)).re - 1) / (j + 2 : ℝ)))
      deltaConst := by
    rw [deltaConst_def]
    simpa only [div_mul_eq_mul_div, mul_div_assoc] using summable_deltaConst_term.hasSum
  have hlim := hhas.tendsto_sum_nat.comp hsub
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  exact (deltaApprox_eq_sum_range hm).symm

/-- Convergence `C_m → C` as `m → ∞`. -/
theorem tendsto_cApprox : Tendsto cApprox atTop (𝓝 asymptoticC) := by
  have hden : Tendsto (fun m : ℕ ↦ Real.exp (1 + deltaApprox m)) atTop
      (𝓝 (Real.exp (1 + deltaConst))) :=
    Real.continuous_exp.continuousAt.tendsto.comp (tendsto_const_nhds.add tendsto_deltaApprox)
  have hlim : Tendsto (fun m : ℕ ↦ (2 : ℝ) / Real.exp (1 + deltaApprox m))
      atTop (𝓝 (2 / Real.exp (1 + deltaConst))) :=
    ((tendsto_const_nhds (x := (2 : ℝ))).div hden (Real.exp_ne_zero _)).congr (fun _ ↦ rfl)
  change Tendsto (fun m ↦ cApprox m) atTop (𝓝 asymptoticC)
  rw [asymptoticC_def]
  exact hlim.congr fun m ↦ (cApprox_def m).symm

private theorem hasSum_deltaTerm_alt :
    HasSum (fun j : ℕ ↦ (-1 : ℝ) ^ j * deltaTerm j) deltaConst := by
  rw [deltaConst_def]
  simpa only [deltaTerm, div_mul_eq_mul_div, mul_div_assoc] using summable_deltaConst_term.hasSum

/-- Strict odd alternating lower bound `Δ_{2j+1} < Δ` for all `j : ℕ`. -/
theorem deltaApprox_odd_lt_deltaConst (j : ℕ) : deltaApprox (2 * j + 1) < deltaConst := by
  have hstep : deltaApprox (2 * j + 1) < deltaApprox (2 * (j + 1) + 1) := by
    rw [deltaApprox_eq_sum_range (by omega), deltaApprox_eq_sum_range (by omega)]
    rw [show 2 * (j + 1) + 1 - 1 = 2 * j + 2 by omega,
      show 2 * j + 1 - 1 = 2 * j by omega, Finset.sum_range_succ, Finset.sum_range_succ]
    have hpow0 : (-1 : ℝ) ^ (2 * j) = 1 := by simp [pow_mul]
    have hpow1 : (-1 : ℝ) ^ (2 * j + 1) = -1 := by simp [pow_succ, hpow0]
    rw [hpow0, hpow1, one_mul, neg_one_mul]
    have hlt := strictAnti_zeta_sub_one_div (Nat.lt_succ_self (2 * j))
    linarith
  have hle : deltaApprox (2 * (j + 1) + 1) ≤ deltaConst := by
    rw [deltaApprox_eq_sum_range (by omega), show 2 * (j + 1) + 1 - 1 = 2 * (j + 1) by omega]
    exact strictAnti_zeta_sub_one_div.antitone.alternating_series_le_tendsto
      hasSum_deltaTerm_alt.tendsto_sum_nat (j + 1)
  exact lt_of_lt_of_le hstep hle

/-- Strict even alternating upper bound `Δ < Δ_{2j}` for all `j ≥ 1`. -/
theorem deltaConst_lt_deltaApprox_even {j : ℕ} (hj : 1 ≤ j) : deltaConst < deltaApprox (2 * j) := by
  have hstep : deltaApprox (2 * (j + 1)) < deltaApprox (2 * j) := by
    rw [deltaApprox_eq_sum_range (by omega), deltaApprox_eq_sum_range (by omega)]
    rw [show 2 * (j + 1) - 1 = 2 * j + 1 by omega,
      show 2 * j - 1 = 2 * j - 1 by rfl]
    have hlen : 2 * j + 1 = (2 * j - 1) + 2 := by omega
    rw [hlen, Finset.sum_range_succ, Finset.sum_range_succ]
    have hodd : ∃ m : ℕ, 2 * j - 1 = 2 * m + 1 := ⟨j - 1, by omega⟩
    obtain ⟨m, hm⟩ := hodd
    have hpow1 : (-1 : ℝ) ^ (2 * j - 1) = -1 := by rw [hm]; simp [pow_succ, pow_mul]
    have hpow2 : (-1 : ℝ) ^ ((2 * j - 1) + 1) = 1 := by rw [pow_succ, hpow1]; norm_num
    rw [hpow1, hpow2, neg_one_mul, one_mul]
    have hlt := strictAnti_zeta_sub_one_div (Nat.lt_succ_self (2 * j - 1))
    linarith
  have hle : deltaConst ≤ deltaApprox (2 * (j + 1)) := by
    rw [deltaApprox_eq_sum_range (by omega), show 2 * (j + 1) - 1 = 2 * j + 1 by omega]
    exact strictAnti_zeta_sub_one_div.antitone.tendsto_le_alternating_series
      hasSum_deltaTerm_alt.tendsto_sum_nat j
  exact lt_of_le_of_lt hle hstep

/-- Strict lower bracket `C_{2j} < C` for all `j ≥ 1`. -/
theorem cApprox_even_lt_asymptoticC {j : ℕ} (hj : 1 ≤ j) : cApprox (2 * j) < asymptoticC := by
  rw [cApprox_def, asymptoticC_def]
  exact div_lt_div_of_pos_left (by norm_num) (Real.exp_pos _)
    (Real.exp_lt_exp.mpr (by linarith [deltaConst_lt_deltaApprox_even hj]))

/-- Strict upper bracket `C < C_{2j+1}` for all `j : ℕ`. -/
theorem asymptoticC_lt_cApprox_odd (j : ℕ) : asymptoticC < cApprox (2 * j + 1) := by
  rw [cApprox_def, asymptoticC_def]
  exact div_lt_div_of_pos_left (by norm_num) (Real.exp_pos _)
    (Real.exp_lt_exp.mpr (by linarith [deltaApprox_odd_lt_deltaConst j]))

/-- Combined strict alternating bracket `C_{2j} < C < C_{2j+1}` for `j ≥ 1`. -/
theorem cApprox_alternating_lt {j : ℕ} (hj : 1 ≤ j) :
    cApprox (2 * j) < asymptoticC ∧ asymptoticC < cApprox (2 * j + 1) :=
  ⟨cApprox_even_lt_asymptoticC hj, asymptoticC_lt_cApprox_odd j⟩

/-! ### Exact Closed Form `\zeta(10)` and Telescoping Zeta Tail Bounds -/

private lemma bernoulli_six : bernoulli 6 = 1 / 42 := by
  have h := sum_bernoulli 7
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, bernoulli_zero, bernoulli_one,
    bernoulli_two] at h
  rw [bernoulli_eq_zero_of_odd (by decide) (by decide : 1 < 3),
    bernoulli_eq_zero_of_odd (by decide) (by decide : 1 < 5),
    bernoulli_eq_bernoulli'_of_ne_one (by decide : 4 ≠ 1), bernoulli'_four] at h
  norm_num [Nat.choose] at h
  linarith

private lemma bernoulli_eight : bernoulli 8 = -1 / 30 := by
  have h := sum_bernoulli 9
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, bernoulli_zero, bernoulli_one,
    bernoulli_two, bernoulli_six] at h
  rw [bernoulli_eq_zero_of_odd (by decide) (by decide : 1 < 3),
    bernoulli_eq_zero_of_odd (by decide) (by decide : 1 < 5),
    bernoulli_eq_zero_of_odd (by decide) (by decide : 1 < 7),
    bernoulli_eq_bernoulli'_of_ne_one (by decide : 4 ≠ 1), bernoulli'_four] at h
  norm_num [Nat.choose] at h
  linarith

private lemma bernoulli_ten : bernoulli 10 = 5 / 66 := by
  have h := sum_bernoulli 11
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, bernoulli_zero, bernoulli_one,
    bernoulli_two, bernoulli_six, bernoulli_eight] at h
  rw [bernoulli_eq_zero_of_odd (by decide) (by decide : 1 < 3),
    bernoulli_eq_zero_of_odd (by decide) (by decide : 1 < 5),
    bernoulli_eq_zero_of_odd (by decide) (by decide : 1 < 7),
    bernoulli_eq_zero_of_odd (by decide) (by decide : 1 < 9),
    bernoulli_eq_bernoulli'_of_ne_one (by decide : 4 ≠ 1), bernoulli'_four] at h
  norm_num [Nat.choose] at h
  linarith

/-- Closed form `\mathrm{Re}\,\zeta(10) = \pi^{10} / 93555`. -/
theorem riemannZeta_ten_re : (riemannZeta 10).re = Real.pi ^ 10 / 93555 := by
  have h10 : (10 : ℂ) = 2 * ((5 : ℕ) : ℂ) := by norm_num
  rw [h10, Harmonic.riemannZeta_two_mul_nat_re (by decide)]
  norm_num [bernoulli_ten, Nat.factorial]
  ring

private theorem pow_add_one_ge_succ {a : ℝ} (ha : 1 ≤ a) (r : ℕ) :
    a ^ (r + 1) + (r + 1 : ℝ) * a ^ r ≤ (a + 1) ^ (r + 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hmul : (a ^ (r + 1) + (r + 1 : ℝ) * a ^ r) * (a + 1) ≤ (a + 1) ^ (r + 2) := by
      rw [pow_succ (a + 1) (r + 1)]
      exact mul_le_mul_of_nonneg_right ih (by positivity)
    have hle : a ^ (r + 2) + ((r + 1 : ℕ) + 1 : ℝ) * a ^ (r + 1) ≤
        (a ^ (r + 1) + (r + 1 : ℝ) * a ^ r) * (a + 1) := by
      have hr_nn : (0 : ℝ) ≤ (r + 1 : ℝ) * a ^ r := by positivity
      have h1 : (a ^ (r + 1) + (r + 1 : ℝ) * a ^ r) * (a + 1) =
          a ^ (r + 2) + ((r + 1 : ℕ) + 1 : ℝ) * a ^ (r + 1) + (r + 1 : ℝ) * a ^ r := by
        push_cast
        rw [pow_succ a (r + 1), pow_succ a r]
        ring
      linarith
    exact hle.trans hmul

private theorem zeta_tail_term_le {r m : ℕ} :
    1 / ((m : ℝ) + 2) ^ (r + 2) ≤
      (1 / (r + 1 : ℝ)) * (1 / ((m : ℝ) + 1) ^ (r + 1) - 1 / ((m : ℝ) + 2) ^ (r + 1)) := by
  let a : ℝ := (m : ℝ) + 1
  have ha1 : 1 ≤ a := by dsimp only [a]; linarith [m.cast_nonneg (α := ℝ)]
  have ha_pos : 0 < a := by positivity
  have ha1_pos : 0 < a + 1 := by positivity
  have hr_pos : (0 : ℝ) < (r + 1 : ℝ) := by positivity
  have hbase := pow_add_one_ge_succ ha1 r
  have hstep1 : (r + 1 : ℝ) * a ^ (r + 1) ≤ (a + 1) ^ (r + 2) - a ^ (r + 1) * (a + 1) := by
    have h1 : (a ^ (r + 1) + (r + 1 : ℝ) * a ^ r) * (a + 1) ≤ (a + 1) ^ (r + 2) := by
      rw [pow_succ (a + 1) (r + 1)]
      exact mul_le_mul_of_nonneg_right hbase ha1_pos.le
    have h2 : a ^ (r + 1) ≤ a ^ r * (a + 1) := by
      rw [pow_succ']
      nlinarith [pow_nonneg ha_pos.le r]
    nlinarith
  have hcross : (r + 1 : ℝ) * a ^ (r + 1) ≤ (a + 1) * ((a + 1) ^ (r + 1) - a ^ (r + 1)) := by
    nlinarith [pow_succ' (a + 1) (r + 1)]
  have hdiv : 1 / (a + 1) ^ (r + 2) ≤
      (1 / (r + 1 : ℝ)) * (1 / a ^ (r + 1) - 1 / (a + 1) ^ (r + 1)) := by
    rw [div_sub_div _ _ (pow_ne_zero _ ha_pos.ne') (pow_ne_zero _ ha1_pos.ne'), one_mul, mul_one,
      div_mul_div_comm, one_mul, div_le_div_iff₀ (pow_pos ha1_pos _) (by positivity)]
    calc
      1 * ((r + 1 : ℝ) * (a ^ (r + 1) * (a + 1) ^ (r + 1)))
          = ((r + 1 : ℝ) * a ^ (r + 1)) * (a + 1) ^ (r + 1) := by ring
      _ ≤ ((a + 1) * ((a + 1) ^ (r + 1) - a ^ (r + 1))) * (a + 1) ^ (r + 1) :=
        mul_le_mul_of_nonneg_right hcross (by positivity)
      _ = ((a + 1) ^ (r + 1) - a ^ (r + 1)) * (a + 1) ^ (r + 2) := by
        rw [pow_succ' (a + 1) (r + 1)]
        ring
  simpa only [a, show (m : ℝ) + 1 + 1 = (m : ℝ) + 2 by ring] using hdiv

private theorem zeta_sub_one_bounds_of_partial {r N : ℕ} :
    (∑ m ∈ Finset.range N, 1 / ((m : ℝ) + 2) ^ (r + 2)) <
        (riemannZeta ((r + 2 : ℕ) : ℂ)).re - 1 ∧
      (riemannZeta ((r + 2 : ℕ) : ℂ)).re - 1 ≤
        (∑ m ∈ Finset.range N, 1 / ((m : ℝ) + 2) ^ (r + 2)) +
          1 / ((r + 1 : ℝ) * ((N : ℝ) + 1) ^ (r + 1)) := by
  have hs := hasSum_riemannZeta_re_sub_one (k := r + 2) (by omega)
  have hsplit : (riemannZeta ((r + 2 : ℕ) : ℂ)).re - 1 =
      (∑ m ∈ Finset.range N, 1 / ((m : ℝ) + 2) ^ (r + 2)) +
        ∑' m : ℕ, 1 / (((m + N : ℕ) : ℝ) + 2) ^ (r + 2) := by
    rw [← hs.tsum_eq, ← hs.summable.sum_add_tsum_nat_add N]
  have htail_sum : Summable fun m : ℕ ↦ 1 / (((m + N : ℕ) : ℝ) + 2) ^ (r + 2) := by
    simpa only [Nat.cast_add] using (summable_nat_add_iff N).mpr hs.summable
  have htail_pos : 0 < ∑' m : ℕ, 1 / (((m + N : ℕ) : ℝ) + 2) ^ (r + 2) := by
    refine lt_of_lt_of_le (by positivity : (0 : ℝ) < 1 / (((0 + N : ℕ) : ℝ) + 2) ^ (r + 2)) ?_
    exact htail_sum.le_tsum 0 fun _ _ ↦ by positivity
  have htail_ub : (∑' m : ℕ, 1 / (((m + N : ℕ) : ℝ) + 2) ^ (r + 2)) ≤
      1 / ((r + 1 : ℝ) * ((N : ℝ) + 1) ^ (r + 1)) := by
    refine le_of_tendsto htail_sum.hasSum.tendsto_sum_nat (Eventually.of_forall fun M ↦ ?_)
    have htel : ∑ m ∈ Finset.range M, 1 / (((m + N : ℕ) : ℝ) + 2) ^ (r + 2) ≤
        (1 / (r + 1 : ℝ)) *
          (1 / ((N : ℝ) + 1) ^ (r + 1) - 1 / (((M + N : ℕ) : ℝ) + 1) ^ (r + 1)) := by
      have hsum_le : ∑ m ∈ Finset.range M, 1 / (((m + N : ℕ) : ℝ) + 2) ^ (r + 2) ≤
          ∑ m ∈ Finset.range M, (1 / (r + 1 : ℝ)) *
            (1 / (((m + N : ℕ) : ℝ) + 1) ^ (r + 1) -
              1 / (((m + 1 + N : ℕ) : ℝ) + 1) ^ (r + 1)) := by
        refine Finset.sum_le_sum fun m _ ↦ ?_
        have h := zeta_tail_term_le (r := r) (m := m + N)
        push_cast at h ⊢
        rwa [show (m : ℝ) + 1 + (N : ℝ) + 1 = (m : ℝ) + (N : ℝ) + 2 by ring]
      rw [← Finset.mul_sum, Finset.sum_range_sub' (fun m ↦ 1 / (((m + N : ℕ) : ℝ) + 1) ^ (r + 1)) M]
        at hsum_le
      simpa only [Nat.cast_zero, zero_add] using hsum_le
    refine htel.trans ?_
    calc
      (1 / (r + 1 : ℝ)) *
          (1 / ((N : ℝ) + 1) ^ (r + 1) - 1 / (((M + N : ℕ) : ℝ) + 1) ^ (r + 1))
          ≤ (1 / (r + 1 : ℝ)) * (1 / ((N : ℝ) + 1) ^ (r + 1)) :=
        mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity)
      _ = 1 / ((r + 1 : ℝ) * ((N : ℝ) + 1) ^ (r + 1)) := by rw [div_mul_div_comm, one_mul]
  exact ⟨by linarith, by linarith⟩

/-! ### Certified `10^{-11}` Zeta Enclosures and Zeta Table (`k = 2..11`) -/

private lemma zeta2_bounds :
    (64493406684 : ℝ) / 10 ^ 11 < (riemannZeta 2).re - 1 ∧
      (riemannZeta 2).re - 1 < (64493406685 : ℝ) / 10 ^ 11 :=
  ⟨by linarith [Harmonic.riemannZeta_two_re_gt_d20],
    by linarith [Harmonic.riemannZeta_two_re_lt_d20]⟩

private lemma zeta3_bounds :
    (20205690315 : ℝ) / 10 ^ 11 < (riemannZeta 3).re - 1 ∧
      (riemannZeta 3).re - 1 < (20205690316 : ℝ) / 10 ^ 11 :=
  ⟨by linarith [Harmonic.riemannZeta_three_re_gt_d20],
    by linarith [Harmonic.riemannZeta_three_re_lt_d20]⟩

private lemma zeta4_bounds :
    (8232323371 : ℝ) / 10 ^ 11 < (riemannZeta 4).re - 1 ∧
      (riemannZeta 4).re - 1 < (8232323372 : ℝ) / 10 ^ 11 :=
  ⟨by linarith [Harmonic.riemannZeta_four_re_gt_d20],
    by linarith [Harmonic.riemannZeta_four_re_lt_d20]⟩

private lemma zeta5_bounds :
    (3692775514 : ℝ) / 10 ^ 11 < (riemannZeta 5).re - 1 ∧
      (riemannZeta 5).re - 1 < (3692775515 : ℝ) / 10 ^ 11 :=
  ⟨by linarith [Harmonic.riemannZeta_five_re_gt_d20],
    by linarith [Harmonic.riemannZeta_five_re_lt_d20]⟩

private lemma zeta6_bounds :
    (1734306198 : ℝ) / 10 ^ 11 < (riemannZeta 6).re - 1 ∧
      (riemannZeta 6).re - 1 < (1734306199 : ℝ) / 10 ^ 11 := by
  rw [Harmonic.riemannZeta_six_re]
  have hp_lo : ((314159265358979323846 : ℝ) / 10 ^ 20) ^ 6 < Real.pi ^ 6 :=
    pow_lt_pow_left₀ Harmonic.pi_gt_d20_rat (by positivity) (by decide)
  have hp_hi : Real.pi ^ 6 < ((314159265358979323847 : ℝ) / 10 ^ 20) ^ 6 :=
    pow_lt_pow_left₀ Harmonic.pi_lt_d20_rat Real.pi_pos.le (by decide)
  have hlo : (1734306198 : ℝ) / 10 ^ 11 <
      ((314159265358979323846 : ℝ) / 10 ^ 20) ^ 6 / 945 - 1 := by norm_num
  have hhi : ((314159265358979323847 : ℝ) / 10 ^ 20) ^ 6 / 945 - 1 <
      (1734306199 : ℝ) / 10 ^ 11 := by norm_num
  exact ⟨by linarith, by linarith⟩

private lemma zeta7_bounds :
    (834927738 : ℝ) / 10 ^ 11 < (riemannZeta 7).re - 1 ∧
      (riemannZeta 7).re - 1 < (834927739 : ℝ) / 10 ^ 11 :=
  ⟨by linarith [Harmonic.riemannZeta_seven_re_gt_d20],
    by linarith [Harmonic.riemannZeta_seven_re_lt_d20]⟩

private lemma zeta8_bounds :
    (407735619 : ℝ) / 10 ^ 11 < (riemannZeta 8).re - 1 ∧
      (riemannZeta 8).re - 1 < (407735620 : ℝ) / 10 ^ 11 := by
  rw [Harmonic.riemannZeta_eight_re]
  have hp_lo : ((314159265358979323846 : ℝ) / 10 ^ 20) ^ 8 < Real.pi ^ 8 :=
    pow_lt_pow_left₀ Harmonic.pi_gt_d20_rat (by positivity) (by decide)
  have hp_hi : Real.pi ^ 8 < ((314159265358979323847 : ℝ) / 10 ^ 20) ^ 8 :=
    pow_lt_pow_left₀ Harmonic.pi_lt_d20_rat Real.pi_pos.le (by decide)
  have hlo : (407735619 : ℝ) / 10 ^ 11 <
      ((314159265358979323846 : ℝ) / 10 ^ 20) ^ 8 / 9450 - 1 := by norm_num
  have hhi : ((314159265358979323847 : ℝ) / 10 ^ 20) ^ 8 / 9450 - 1 <
      (407735620 : ℝ) / 10 ^ 11 := by norm_num
  exact ⟨by linarith, by linarith⟩

private lemma zeta9_bounds :
    (200839282 : ℝ) / 10 ^ 11 < (riemannZeta 9).re - 1 ∧
      (riemannZeta 9).re - 1 < (200839283 : ℝ) / 10 ^ 11 :=
  ⟨by linarith [Harmonic.riemannZeta_nine_re_gt_d20],
    by linarith [Harmonic.riemannZeta_nine_re_lt_d20]⟩

private lemma zeta10_bounds :
    (99457512 : ℝ) / 10 ^ 11 < (riemannZeta 10).re - 1 ∧
      (riemannZeta 10).re - 1 < (99457513 : ℝ) / 10 ^ 11 := by
  rw [riemannZeta_ten_re]
  have hp_lo : ((314159265358979323846 : ℝ) / 10 ^ 20) ^ 10 < Real.pi ^ 10 :=
    pow_lt_pow_left₀ Harmonic.pi_gt_d20_rat (by positivity) (by decide)
  have hp_hi : Real.pi ^ 10 < ((314159265358979323847 : ℝ) / 10 ^ 20) ^ 10 :=
    pow_lt_pow_left₀ Harmonic.pi_lt_d20_rat Real.pi_pos.le (by decide)
  have hlo : (99457512 : ℝ) / 10 ^ 11 <
      ((314159265358979323846 : ℝ) / 10 ^ 20) ^ 10 / 93555 - 1 := by norm_num
  have hhi : ((314159265358979323847 : ℝ) / 10 ^ 20) ^ 10 / 93555 - 1 <
      (99457513 : ℝ) / 10 ^ 11 := by norm_num
  exact ⟨by linarith, by linarith⟩

private lemma zeta11_bounds :
    (49418860 : ℝ) / 10 ^ 11 < (riemannZeta 11).re - 1 ∧
      (riemannZeta 11).re - 1 < (49418861 : ℝ) / 10 ^ 11 := by
  have hb := zeta_sub_one_bounds_of_partial (r := 9) (N := 10)
  have hb1 : (49418860 : ℝ) / 10 ^ 11 < ∑ m ∈ Finset.range 10, 1 / ((m : ℝ) + 2) ^ 11 := by
    norm_num [Finset.sum_range_succ]
  have hb2 : (∑ m ∈ Finset.range 10, 1 / ((m : ℝ) + 2) ^ 11) +
      1 / ((9 + 1 : ℝ) * ((10 : ℝ) + 1) ^ (9 + 1)) < (49418861 : ℝ) / 10 ^ 11 := by
    norm_num [Finset.sum_range_succ]
  exact ⟨lt_trans hb1 hb.1, lt_of_le_of_lt hb.2 hb2⟩

private lemma zeta12_bounds :
    (24608655 : ℝ) / 10 ^ 11 < (riemannZeta 12).re - 1 ∧
      (riemannZeta 12).re - 1 < (24608656 : ℝ) / 10 ^ 11 := by
  have hb := zeta_sub_one_bounds_of_partial (r := 10) (N := 8)
  have hb1 : (24608655 : ℝ) / 10 ^ 11 < ∑ m ∈ Finset.range 8, 1 / ((m : ℝ) + 2) ^ 12 := by
    norm_num [Finset.sum_range_succ]
  have hb2 : (∑ m ∈ Finset.range 8, 1 / ((m : ℝ) + 2) ^ 12) +
      1 / ((10 + 1 : ℝ) * ((8 : ℝ) + 1) ^ (10 + 1)) < (24608656 : ℝ) / 10 ^ 11 := by
    norm_num [Finset.sum_range_succ]
  exact ⟨lt_trans hb1 hb.1, lt_of_le_of_lt hb.2 hb2⟩

private lemma zeta13_bounds :
    (12271334 : ℝ) / 10 ^ 11 < (riemannZeta 13).re - 1 ∧
      (riemannZeta 13).re - 1 < (12271335 : ℝ) / 10 ^ 11 := by
  have hb := zeta_sub_one_bounds_of_partial (r := 11) (N := 8)
  have hb1 : (12271334 : ℝ) / 10 ^ 11 < ∑ m ∈ Finset.range 8, 1 / ((m : ℝ) + 2) ^ 13 := by
    norm_num [Finset.sum_range_succ]
  have hb2 : (∑ m ∈ Finset.range 8, 1 / ((m : ℝ) + 2) ^ 13) +
      1 / ((11 + 1 : ℝ) * ((8 : ℝ) + 1) ^ (11 + 1)) < (12271335 : ℝ) / 10 ^ 11 := by
    norm_num [Finset.sum_range_succ]
  exact ⟨lt_trans hb1 hb.1, lt_of_le_of_lt hb.2 hb2⟩

/-- Certified zeta table (`k = 2..11`): exact closed forms for even weights
`k ∈ {2, 4, 6, 8, 10}` and certified 6-decimal enclosures `|Re ζ(k) - 1 - d_k| < 5 * 10^{-7}`. -/
theorem table_field_zeta :
    ((riemannZeta 2).re - 1 = Real.pi ^ 2 / 6 - 1 ∧
        |(riemannZeta 2).re - 1 - 0.644934| < 5 * 10 ^ (-7 : ℤ)) ∧
      |(riemannZeta 3).re - 1 - 0.202057| < 5 * 10 ^ (-7 : ℤ) ∧
      ((riemannZeta 4).re - 1 = Real.pi ^ 4 / 90 - 1 ∧
        |(riemannZeta 4).re - 1 - 0.082323| < 5 * 10 ^ (-7 : ℤ)) ∧
      |(riemannZeta 5).re - 1 - 0.036928| < 5 * 10 ^ (-7 : ℤ) ∧
      ((riemannZeta 6).re - 1 = Real.pi ^ 6 / 945 - 1 ∧
        |(riemannZeta 6).re - 1 - 0.017343| < 5 * 10 ^ (-7 : ℤ)) ∧
      |(riemannZeta 7).re - 1 - 0.008349| < 5 * 10 ^ (-7 : ℤ) ∧
      ((riemannZeta 8).re - 1 = Real.pi ^ 8 / 9450 - 1 ∧
        |(riemannZeta 8).re - 1 - 0.004077| < 5 * 10 ^ (-7 : ℤ)) ∧
      |(riemannZeta 9).re - 1 - 0.002008| < 5 * 10 ^ (-7 : ℤ) ∧
      ((riemannZeta 10).re - 1 = Real.pi ^ 10 / 93555 - 1 ∧
        |(riemannZeta 10).re - 1 - 0.000995| < 5 * 10 ^ (-7 : ℤ)) ∧
      |(riemannZeta 11).re - 1 - 0.000494| < 5 * 10 ^ (-7 : ℤ) := by
  refine ⟨⟨by rw [Harmonic.riemannZeta_two_re], ?_⟩, ?_,
    ⟨by rw [Harmonic.riemannZeta_four_re], ?_⟩, ?_,
    ⟨by rw [Harmonic.riemannZeta_six_re], ?_⟩, ?_,
    ⟨by rw [Harmonic.riemannZeta_eight_re], ?_⟩, ?_,
    ⟨by rw [riemannZeta_ten_re], ?_⟩, ?_⟩
  · have h := zeta2_bounds; rw [abs_lt]; norm_num at h ⊢; constructor <;> linarith
  · have h := zeta3_bounds; rw [abs_lt]; norm_num at h ⊢; constructor <;> linarith
  · have h := zeta4_bounds; rw [abs_lt]; norm_num at h ⊢; constructor <;> linarith
  · have h := zeta5_bounds; rw [abs_lt]; norm_num at h ⊢; constructor <;> linarith
  · have h := zeta6_bounds; rw [abs_lt]; norm_num at h ⊢; constructor <;> linarith
  · have h := zeta7_bounds; rw [abs_lt]; norm_num at h ⊢; constructor <;> linarith
  · have h := zeta8_bounds; rw [abs_lt]; norm_num at h ⊢; constructor <;> linarith
  · have h := zeta9_bounds; rw [abs_lt]; norm_num at h ⊢; constructor <;> linarith
  · have h := zeta10_bounds; rw [abs_lt]; norm_num at h ⊢; constructor <;> linarith
  · have h := zeta11_bounds; rw [abs_lt]; norm_num at h ⊢; constructor <;> linarith

/-! ### Certified Approximations (`m = 1..13`) and `C ∈ (0.56145, 0.56147)` -/

private theorem delta_step_even {m : ℕ} (hm : 1 ≤ m) (he : (-1 : ℝ) ^ (m + 1) = 1)
    {dl dh zl zh : ℝ}
    (hdl : dl < deltaApprox m) (hdh : deltaApprox m < dh)
    (hzl : zl < (riemannZeta ((m + 1 : ℕ) : ℂ)).re - 1)
    (hzh : (riemannZeta ((m + 1 : ℕ) : ℂ)).re - 1 < zh) :
    dl + zl / (m + 1 : ℝ) < deltaApprox (m + 1) ∧
      deltaApprox (m + 1) < dh + zh / (m + 1 : ℝ) := by
  rw [deltaApprox_succ hm, he, one_div_mul_eq_div]
  have hm_pos : (0 : ℝ) < (m + 1 : ℝ) := by positivity
  constructor
  · linarith [div_lt_div_of_pos_right hzl hm_pos]
  · linarith [div_lt_div_of_pos_right hzh hm_pos]

private theorem delta_step_odd {m : ℕ} (hm : 1 ≤ m) (ho : (-1 : ℝ) ^ (m + 1) = -1)
    {dl dh zl zh : ℝ}
    (hdl : dl < deltaApprox m) (hdh : deltaApprox m < dh)
    (hzl : zl < (riemannZeta ((m + 1 : ℕ) : ℂ)).re - 1)
    (hzh : (riemannZeta ((m + 1 : ℕ) : ℂ)).re - 1 < zh) :
    dl - zh / (m + 1 : ℝ) < deltaApprox (m + 1) ∧
      deltaApprox (m + 1) < dh - zl / (m + 1 : ℝ) := by
  rw [deltaApprox_succ hm, ho, neg_div, neg_mul, one_div_mul_eq_div, ← sub_eq_add_neg]
  have hm_pos : (0 : ℝ) < (m + 1 : ℝ) := by positivity
  constructor
  · linarith [div_lt_div_of_pos_right hzh hm_pos]
  · linarith [div_lt_div_of_pos_right hzl hm_pos]

private lemma delta2_bounds :
    (322467033 : ℝ) / 10 ^ 9 < deltaApprox 2 ∧ deltaApprox 2 < (322467034 : ℝ) / 10 ^ 9 := by
  have h := delta_step_even (m := 1) (by decide) (by norm_num) (dl := -1e-20) (dh := 1e-20)
    (by simp; norm_num) (by simp; norm_num) zeta2_bounds.1 zeta2_bounds.2
  norm_num at h ⊢
  exact ⟨lt_trans (by norm_num) h.1, lt_trans h.2 (by norm_num)⟩

private lemma delta3_bounds :
    (255114731 : ℝ) / 10 ^ 9 < deltaApprox 3 ∧ deltaApprox 3 < (255114733 : ℝ) / 10 ^ 9 := by
  have h := delta_step_odd (m := 2) (by decide) (by norm_num) delta2_bounds.1 delta2_bounds.2
    zeta3_bounds.1 zeta3_bounds.2
  norm_num at h ⊢
  exact ⟨lt_trans (by norm_num) h.1, lt_trans h.2 (by norm_num)⟩

private lemma delta4_bounds :
    (275695539 : ℝ) / 10 ^ 9 < deltaApprox 4 ∧ deltaApprox 4 < (275695542 : ℝ) / 10 ^ 9 := by
  have h := delta_step_even (m := 3) (by decide) (by norm_num) delta3_bounds.1 delta3_bounds.2
    zeta4_bounds.1 zeta4_bounds.2
  norm_num at h ⊢
  exact ⟨lt_trans (by norm_num) h.1, lt_trans h.2 (by norm_num)⟩

private lemma delta5_bounds :
    (268309987 : ℝ) / 10 ^ 9 < deltaApprox 5 ∧ deltaApprox 5 < (268309991 : ℝ) / 10 ^ 9 := by
  have h := delta_step_odd (m := 4) (by decide) (by norm_num) delta4_bounds.1 delta4_bounds.2
    zeta5_bounds.1 zeta5_bounds.2
  norm_num at h ⊢
  exact ⟨lt_trans (by norm_num) h.1, lt_trans h.2 (by norm_num)⟩

private lemma delta6_bounds :
    (271200497 : ℝ) / 10 ^ 9 < deltaApprox 6 ∧ deltaApprox 6 < (271200502 : ℝ) / 10 ^ 9 := by
  have h := delta_step_even (m := 5) (by decide) (by norm_num) delta5_bounds.1 delta5_bounds.2
    zeta6_bounds.1 zeta6_bounds.2
  norm_num at h ⊢
  exact ⟨lt_trans (by norm_num) h.1, lt_trans h.2 (by norm_num)⟩

private lemma delta7_bounds :
    (270007743 : ℝ) / 10 ^ 9 < deltaApprox 7 ∧ deltaApprox 7 < (270007749 : ℝ) / 10 ^ 9 := by
  have h := delta_step_odd (m := 6) (by decide) (by norm_num) delta6_bounds.1 delta6_bounds.2
    zeta7_bounds.1 zeta7_bounds.2
  norm_num at h ⊢
  exact ⟨lt_trans (by norm_num) h.1, lt_trans h.2 (by norm_num)⟩

private lemma delta8_bounds :
    (270517412 : ℝ) / 10 ^ 9 < deltaApprox 8 ∧ deltaApprox 8 < (270517419 : ℝ) / 10 ^ 9 := by
  have h := delta_step_even (m := 7) (by decide) (by norm_num) delta7_bounds.1 delta7_bounds.2
    zeta8_bounds.1 zeta8_bounds.2
  norm_num at h ⊢
  exact ⟨lt_trans (by norm_num) h.1, lt_trans h.2 (by norm_num)⟩

private lemma delta9_bounds :
    (270294257 : ℝ) / 10 ^ 9 < deltaApprox 9 ∧ deltaApprox 9 < (270294265 : ℝ) / 10 ^ 9 := by
  have h := delta_step_odd (m := 8) (by decide) (by norm_num) delta8_bounds.1 delta8_bounds.2
    zeta9_bounds.1 zeta9_bounds.2
  norm_num at h ⊢
  exact ⟨lt_trans (by norm_num) h.1, lt_trans h.2 (by norm_num)⟩

private lemma delta10_bounds :
    (270393714 : ℝ) / 10 ^ 9 < deltaApprox 10 ∧ deltaApprox 10 < (270393723 : ℝ) / 10 ^ 9 := by
  have h := delta_step_even (m := 9) (by decide) (by norm_num) delta9_bounds.1 delta9_bounds.2
    zeta10_bounds.1 zeta10_bounds.2
  norm_num at h ⊢
  exact ⟨lt_trans (by norm_num) h.1, lt_trans h.2 (by norm_num)⟩

private lemma delta11_bounds :
    (270348787 : ℝ) / 10 ^ 9 < deltaApprox 11 ∧ deltaApprox 11 < (270348797 : ℝ) / 10 ^ 9 := by
  have h := delta_step_odd (m := 10) (by decide) (by norm_num) delta10_bounds.1 delta10_bounds.2
    zeta11_bounds.1 zeta11_bounds.2
  norm_num at h ⊢
  exact ⟨lt_trans (by norm_num) h.1, lt_trans h.2 (by norm_num)⟩

private lemma delta12_bounds :
    (270369294 : ℝ) / 10 ^ 9 < deltaApprox 12 ∧ deltaApprox 12 < (270369305 : ℝ) / 10 ^ 9 := by
  have h := delta_step_even (m := 11) (by decide) (by norm_num) delta11_bounds.1 delta11_bounds.2
    zeta12_bounds.1 zeta12_bounds.2
  norm_num at h ⊢
  exact ⟨lt_trans (by norm_num) h.1, lt_trans h.2 (by norm_num)⟩

private lemma delta13_bounds :
    (270359854 : ℝ) / 10 ^ 9 < deltaApprox 13 ∧ deltaApprox 13 < (270359866 : ℝ) / 10 ^ 9 := by
  have h := delta_step_odd (m := 12) (by decide) (by norm_num) delta12_bounds.1 delta12_bounds.2
    zeta13_bounds.1 zeta13_bounds.2
  norm_num at h ⊢
  exact ⟨lt_trans (by norm_num) h.1, lt_trans h.2 (by norm_num)⟩

private theorem cApprox_bounds_of_delta' {m : ℕ} {dl dh c_lo c_hi : ℝ}
    (hdl : dl ≤ deltaApprox m) (hdh : deltaApprox m ≤ dh) (hdl0 : 0 ≤ dl) (hdh1 : dh ≤ 1)
    (hclo : c_lo < 2 / ((2.7182818286 : ℝ) *
      ((∑ i ∈ Finset.range 9, dh ^ i / (i ! : ℝ)) + dh ^ 9 * 10 / ((9! : ℝ) * 9))))
    (hchi : 2 / ((2.7182818283 : ℝ) * ∑ i ∈ Finset.range 9, dl ^ i / (i ! : ℝ)) < c_hi) :
    c_lo < cApprox m ∧ cApprox m < c_hi := by
  have hexp_lo : (∑ i ∈ Finset.range 9, dl ^ i / (i ! : ℝ)) ≤ Real.exp (deltaApprox m) :=
    (Real.sum_le_exp_of_nonneg hdl0 9).trans (Real.exp_le_exp.mpr hdl)
  have hexp_hi : Real.exp (deltaApprox m) ≤
      (∑ i ∈ Finset.range 9, dh ^ i / (i ! : ℝ)) + dh ^ 9 * 10 / ((9! : ℝ) * 9) := by
    have hb := Real.exp_bound' (x := dh) (hdl0.trans (hdl.trans hdh)) hdh1 (by decide : 0 < 9)
    have hb' : Real.exp dh ≤
        (∑ i ∈ Finset.range 9, dh ^ i / (i ! : ℝ)) + dh ^ 9 * 10 / ((9! : ℝ) * 9) := by
      simpa only [Nat.cast_ofNat, show (9 : ℝ) + 1 = 10 by norm_num] using hb
    exact (Real.exp_le_exp.mpr hdh).trans hb'
  have hexp1_lo := Real.exp_one_gt_d9
  have hexp1_hi := Real.exp_one_lt_d9
  have hpoly_pos : 0 < ∑ i ∈ Finset.range 9, dl ^ i / (i ! : ℝ) := by
    refine lt_of_lt_of_le (by norm_num : (0 : ℝ) < dl ^ 0 / ((0! : ℕ) : ℝ)) ?_
    exact Finset.single_le_sum (f := fun i ↦ dl ^ i / (i ! : ℝ)) (fun _ _ ↦ by positivity)
      (Finset.mem_range.mpr (by decide : 0 < 9))
  have hden_lo : (2.7182818283 : ℝ) * (∑ i ∈ Finset.range 9, dl ^ i / (i ! : ℝ)) <
      Real.exp 1 * Real.exp (deltaApprox m) :=
    mul_lt_mul hexp1_lo hexp_lo hpoly_pos (by positivity)
  have hden_hi : Real.exp 1 * Real.exp (deltaApprox m) <
      (2.7182818286 : ℝ) *
        ((∑ i ∈ Finset.range 9, dh ^ i / (i ! : ℝ)) + dh ^ 9 * 10 / ((9! : ℝ) * 9)) :=
    (mul_le_mul_of_nonneg_left hexp_hi (Real.exp_pos 1).le).trans_lt
      (mul_lt_mul_of_pos_right hexp1_hi ((Real.exp_pos (deltaApprox m)).trans_le hexp_hi))
  have hc_eq : cApprox m = 2 / (Real.exp 1 * Real.exp (deltaApprox m)) := by
    rw [cApprox_def, Real.exp_add]
  rw [hc_eq]
  exact ⟨lt_trans hclo (div_lt_div_of_pos_left (by norm_num) (by positivity) hden_hi),
    lt_trans (div_lt_div_of_pos_left (by norm_num) (by positivity) hden_lo) hchi⟩

private lemma cApprox1_bounds :
    (0.73575885 : ℝ) < cApprox 1 ∧ cApprox 1 < (0.73575895 : ℝ) := by
  rw [cApprox_one]
  exact ⟨lt_trans (by norm_num) (div_lt_div_of_pos_left (by norm_num) (Real.exp_pos _)
      Real.exp_one_lt_d9),
    lt_trans (div_lt_div_of_pos_left (by norm_num) (by norm_num) Real.exp_one_gt_d9)
      (by norm_num)⟩

private lemma cApprox2_bounds :
    (0.5329541 : ℝ) < cApprox 2 ∧ cApprox 2 < (0.5329543 : ℝ) :=
  cApprox_bounds_of_delta' delta2_bounds.1.le delta2_bounds.2.le (by norm_num) (by norm_num)
    (by norm_num [Finset.sum_range_succ, Nat.factorial])
    (by norm_num [Finset.sum_range_succ, Nat.factorial])

private lemma cApprox3_bounds :
    (0.5700862 : ℝ) < cApprox 3 ∧ cApprox 3 < (0.5700864 : ℝ) :=
  cApprox_bounds_of_delta' delta3_bounds.1.le delta3_bounds.2.le (by norm_num) (by norm_num)
    (by norm_num [Finset.sum_range_succ, Nat.factorial])
    (by norm_num [Finset.sum_range_succ, Nat.factorial])

private lemma cApprox4_bounds :
    (0.5584733 : ℝ) < cApprox 4 ∧ cApprox 4 < (0.5584735 : ℝ) :=
  cApprox_bounds_of_delta' delta4_bounds.1.le delta4_bounds.2.le (by norm_num) (by norm_num)
    (by norm_num [Finset.sum_range_succ, Nat.factorial])
    (by norm_num [Finset.sum_range_succ, Nat.factorial])

private lemma cApprox5_bounds :
    (0.5626132 : ℝ) < cApprox 5 ∧ cApprox 5 < (0.5626134 : ℝ) :=
  cApprox_bounds_of_delta' delta5_bounds.1.le delta5_bounds.2.le (by norm_num) (by norm_num)
    (by norm_num [Finset.sum_range_succ, Nat.factorial])
    (by norm_num [Finset.sum_range_succ, Nat.factorial])

private lemma cApprox6_bounds :
    (0.5609893 : ℝ) < cApprox 6 ∧ cApprox 6 < (0.5609895 : ℝ) :=
  cApprox_bounds_of_delta' delta6_bounds.1.le delta6_bounds.2.le (by norm_num) (by norm_num)
    (by norm_num [Finset.sum_range_succ, Nat.factorial])
    (by norm_num [Finset.sum_range_succ, Nat.factorial])

private lemma cApprox7_bounds :
    (0.5616588 : ℝ) < cApprox 7 ∧ cApprox 7 < (0.5616590 : ℝ) :=
  cApprox_bounds_of_delta' delta7_bounds.1.le delta7_bounds.2.le (by norm_num) (by norm_num)
    (by norm_num [Finset.sum_range_succ, Nat.factorial])
    (by norm_num [Finset.sum_range_succ, Nat.factorial])

private lemma cApprox8_bounds :
    (0.5613726 : ℝ) < cApprox 8 ∧ cApprox 8 < (0.5613728 : ℝ) :=
  cApprox_bounds_of_delta' delta8_bounds.1.le delta8_bounds.2.le (by norm_num) (by norm_num)
    (by norm_num [Finset.sum_range_succ, Nat.factorial])
    (by norm_num [Finset.sum_range_succ, Nat.factorial])

private lemma cApprox9_bounds :
    (0.5614979 : ℝ) < cApprox 9 ∧ cApprox 9 < (0.5614981 : ℝ) :=
  cApprox_bounds_of_delta' delta9_bounds.1.le delta9_bounds.2.le (by norm_num) (by norm_num)
    (by norm_num [Finset.sum_range_succ, Nat.factorial])
    (by norm_num [Finset.sum_range_succ, Nat.factorial])

private lemma cApprox10_bounds :
    (0.5614420 : ℝ) < cApprox 10 ∧ cApprox 10 < (0.5614422 : ℝ) :=
  cApprox_bounds_of_delta' delta10_bounds.1.le delta10_bounds.2.le (by norm_num) (by norm_num)
    (by norm_num [Finset.sum_range_succ, Nat.factorial])
    (by norm_num [Finset.sum_range_succ, Nat.factorial])

private lemma cApprox11_bounds :
    (0.5614673 : ℝ) < cApprox 11 ∧ cApprox 11 < (0.5614675 : ℝ) :=
  cApprox_bounds_of_delta' delta11_bounds.1.le delta11_bounds.2.le (by norm_num) (by norm_num)
    (by norm_num [Finset.sum_range_succ, Nat.factorial])
    (by norm_num [Finset.sum_range_succ, Nat.factorial])

private lemma cApprox12_bounds :
    (0.5614558 : ℝ) < cApprox 12 ∧ cApprox 12 < (0.5614560 : ℝ) :=
  cApprox_bounds_of_delta' delta12_bounds.1.le delta12_bounds.2.le (by norm_num) (by norm_num)
    (by norm_num [Finset.sum_range_succ, Nat.factorial])
    (by norm_num [Finset.sum_range_succ, Nat.factorial])

private lemma cApprox13_bounds :
    (0.5614611 : ℝ) < cApprox 13 ∧ cApprox 13 < (0.5614613 : ℝ) :=
  cApprox_bounds_of_delta' delta13_bounds.1.le delta13_bounds.2.le (by norm_num) (by norm_num)
    (by norm_num [Finset.sum_range_succ, Nat.factorial])
    (by norm_num [Finset.sum_range_succ, Nat.factorial])

/-- Certified approximation table (`1 ≤ m ≤ 13`): every row matches the
7-decimal entries for `\Delta_m` and `C_m` within `10^{-7}`. -/
theorem table_field_C :
    (deltaApprox 1 = 0 ∧ |cApprox 1 - 0.7357589| < 10 ^ (-7 : ℤ)) ∧
      (|deltaApprox 2 - 0.3224670| < 10 ^ (-7 : ℤ) ∧ |cApprox 2 - 0.5329542| < 10 ^ (-7 : ℤ)) ∧
      (|deltaApprox 3 - 0.2551147| < 10 ^ (-7 : ℤ) ∧ |cApprox 3 - 0.5700863| < 10 ^ (-7 : ℤ)) ∧
      (|deltaApprox 4 - 0.2756955| < 10 ^ (-7 : ℤ) ∧ |cApprox 4 - 0.5584734| < 10 ^ (-7 : ℤ)) ∧
      (|deltaApprox 5 - 0.2683100| < 10 ^ (-7 : ℤ) ∧ |cApprox 5 - 0.5626133| < 10 ^ (-7 : ℤ)) ∧
      (|deltaApprox 6 - 0.2712005| < 10 ^ (-7 : ℤ) ∧ |cApprox 6 - 0.5609894| < 10 ^ (-7 : ℤ)) ∧
      (|deltaApprox 7 - 0.2700078| < 10 ^ (-7 : ℤ) ∧ |cApprox 7 - 0.5616589| < 10 ^ (-7 : ℤ)) ∧
      (|deltaApprox 8 - 0.2705174| < 10 ^ (-7 : ℤ) ∧ |cApprox 8 - 0.5613727| < 10 ^ (-7 : ℤ)) ∧
      (|deltaApprox 9 - 0.2702943| < 10 ^ (-7 : ℤ) ∧ |cApprox 9 - 0.5614980| < 10 ^ (-7 : ℤ)) ∧
      (|deltaApprox 10 - 0.2703937| < 10 ^ (-7 : ℤ) ∧ |cApprox 10 - 0.5614421| < 10 ^ (-7 : ℤ)) ∧
      (|deltaApprox 11 - 0.2703488| < 10 ^ (-7 : ℤ) ∧ |cApprox 11 - 0.5614674| < 10 ^ (-7 : ℤ)) ∧
      (|deltaApprox 12 - 0.2703693| < 10 ^ (-7 : ℤ) ∧ |cApprox 12 - 0.5614559| < 10 ^ (-7 : ℤ)) ∧
      (|deltaApprox 13 - 0.2703599| < 10 ^ (-7 : ℤ) ∧
        |cApprox 13 - 0.5614612| < 10 ^ (-7 : ℤ)) := by
  refine ⟨⟨deltaApprox_one, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩,
    ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · have h := cApprox1_bounds; rw [abs_lt]; norm_num at h ⊢; constructor <;> linarith
  · have h := delta2_bounds; rw [abs_lt]; norm_num at h ⊢; constructor <;> linarith
  · have h := cApprox2_bounds; rw [abs_lt]; norm_num at h ⊢; constructor <;> linarith
  · have h := delta3_bounds; rw [abs_lt]; norm_num at h ⊢; constructor <;> linarith
  · have h := cApprox3_bounds; rw [abs_lt]; norm_num at h ⊢; constructor <;> linarith
  · have h := delta4_bounds; rw [abs_lt]; norm_num at h ⊢; constructor <;> linarith
  · have h := cApprox4_bounds; rw [abs_lt]; norm_num at h ⊢; constructor <;> linarith
  · have h := delta5_bounds; rw [abs_lt]; norm_num at h ⊢; constructor <;> linarith
  · have h := cApprox5_bounds; rw [abs_lt]; norm_num at h ⊢; constructor <;> linarith
  · have h := delta6_bounds; rw [abs_lt]; norm_num at h ⊢; constructor <;> linarith
  · have h := cApprox6_bounds; rw [abs_lt]; norm_num at h ⊢; constructor <;> linarith
  · have h := delta7_bounds; rw [abs_lt]; norm_num at h ⊢; constructor <;> linarith
  · have h := cApprox7_bounds; rw [abs_lt]; norm_num at h ⊢; constructor <;> linarith
  · have h := delta8_bounds; rw [abs_lt]; norm_num at h ⊢; constructor <;> linarith
  · have h := cApprox8_bounds; rw [abs_lt]; norm_num at h ⊢; constructor <;> linarith
  · have h := delta9_bounds; rw [abs_lt]; norm_num at h ⊢; constructor <;> linarith
  · have h := cApprox9_bounds; rw [abs_lt]; norm_num at h ⊢; constructor <;> linarith
  · have h := delta10_bounds; rw [abs_lt]; norm_num at h ⊢; constructor <;> linarith
  · have h := cApprox10_bounds; rw [abs_lt]; norm_num at h ⊢; constructor <;> linarith
  · have h := delta11_bounds; rw [abs_lt]; norm_num at h ⊢; constructor <;> linarith
  · have h := cApprox11_bounds; rw [abs_lt]; norm_num at h ⊢; constructor <;> linarith
  · have h := delta12_bounds; rw [abs_lt]; norm_num at h ⊢; constructor <;> linarith
  · have h := cApprox12_bounds; rw [abs_lt]; norm_num at h ⊢; constructor <;> linarith
  · have h := delta13_bounds; rw [abs_lt]; norm_num at h ⊢; constructor <;> linarith
  · have h := cApprox13_bounds; rw [abs_lt]; norm_num at h ⊢; constructor <;> linarith

/-- Tight numerical enclosure `C ∈ (0.56145, 0.56147)` justifying `C = 0.56146…`. -/
theorem asymptoticC_mem_Ioo : asymptoticC ∈ Set.Ioo (0.56145 : ℝ) (0.56147 : ℝ) := by
  have hbr := cApprox_alternating_lt (j := 6) (by decide)
  norm_num at hbr
  have h12 := cApprox12_bounds
  have h13 := cApprox13_bounds
  exact ⟨by linarith, by linarith⟩

end Papers.arxiv_1904_07808
