module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
József Balogh, Wojciech Samotij, "An efficient container lemma", arXiv:1910.09208 (v2),
https://arxiv.org/abs/1910.09208. Original paper copyright (c) 2019 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_1910_09208.EpsNetsGrid
public import Papers.arxiv_1910_09208.PackagedContainer
public import Papers.arxiv_1910_09208.ProbIneq

import PaperLib.Probability.Combinatorics.SetBernoulli.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lower Bounds on `ε`-Nets for Planar Straight Lines

This module completes the formalization of Section 1.2 (Theorem 1.3) and
Section 7.2 (Claim 7.1, Lemma 7.2) of Balogh and Samotij,
*An efficient container lemma* (`arXiv:1910.09208v2`):

1. **Sampling-probability regime (Section 7.2)**: explicit absolute constant
   `epsNetConstK = 10 ^ 14`, admissibility predicate `IsEpsNetProb`, and canonical witness
   `epsNetCanonicalProb` (`isEpsNetProb_canonical`).
2. **Hypergraph containers for `ε`-nets** (`lemma_containers_for_eps_nets`,
   Lemma 7.2): combining `thm_main_packaged` with
   `lemma_eps_nets_supersaturation` produces at most `exp(p n² / 300)` containers of size at most
   `n² / 2` covering all independent sets of `epsNetHypergraph s M`.
3. **Random grid sampling and probabilistic alteration** (`claim_eps_net_containers`,
   Claim 7.1, and `prob_maxCollinearFreeSubset_large`): on the uniform
   `p`-Bernoulli measure `setBer(Set.univ, p)` over `↥(gridFinset n)`, with probability `≥ 1 / 2`
   every subset `I` of size `≥ 3 n² p / 5` contains an `s`-element `ℒ`-collinear subset, and with
   probability `≥ 4 / 5` a maximum `(s + 1)`-`ℒ`-collinear-free subset `X ⊆ R` has size
   `≥ 4 n² p / 5`.
4. **Main planar `ε`-net theorem** (`thm_eps_nets`, Theorem 1.3, together with the
   self-witness non-vacuity check `thm_eps_nets_nonvacuous`): for every `ε₀ > 0`, there exist
   `ε ∈ (0, ε₀)` and a nonempty finite planar point set `X : Finset (EuclideanSpace ℝ (Fin 2))`
   every `ε`-net `N` of whose straight-line range space `lineRangeSpace X` satisfies
   `1 / (80 * ε) * √(log(1 / ε) / log(log(1 / ε))) ≤ N.card`.

## Main declarations

- `Papers.arxiv_1910_09208.epsNetConstK`, `Papers.arxiv_1910_09208.IsEpsNetProb`,
  `Papers.arxiv_1910_09208.epsNetCanonicalProb`,
  `Papers.arxiv_1910_09208.isEpsNetProb_canonical`.
- `Papers.arxiv_1910_09208.lemma_containers_for_eps_nets`
  (Lemma 7.2).
- `Papers.arxiv_1910_09208.gridSampleFinset`,
  `Papers.arxiv_1910_09208.claim_eps_net_containers` (Claim 7.1),
  `Papers.arxiv_1910_09208.maxCollinearFreeSubset`,
  `Papers.arxiv_1910_09208.prob_maxCollinearFreeSubset_large`.
- `Papers.arxiv_1910_09208.thm_eps_nets` (Theorem 1.3),
  `Papers.arxiv_1910_09208.thm_eps_nets_nonvacuous`.

## Source correspondence

`balogh2020.tex` (`arXiv:1910.09208v2`):
- Section 7.2: `epsNetConstK`, `IsEpsNetProb`, `epsNetCanonicalProb`, `isEpsNetProb_canonical`.
- Lemma 7.2: `lemma_containers_for_eps_nets`.
- Claim 7.1: `claim_eps_net_containers`.
- Alteration step (Section 7.2): `maxCollinearFreeSubset`, `prob_maxCollinearFreeSubset_large`.
- Theorem 1.3 (Sections 1.2 and 7.2): `thm_eps_nets`, `thm_eps_nets_nonvacuous`.
-/

@[expose] public section

namespace Papers.arxiv_1910_09208

open Finset MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory ENNReal

/-! ### 1. Sampling-Probability Regime Section 7.2 -/

section EpsNetParams

/-- Explicit absolute constant `K = 10 ^ 14` for the sampling window Section 7.2. -/
def epsNetConstK : ℝ :=
  10 ^ 14

/-- Definitional unfolding of `epsNetConstK`. -/
@[simp]
lemma epsNetConstK_def : epsNetConstK = 10 ^ 14 :=
  rfl

/-- Admissibility condition Section 7.2 on the Bernoulli sampling probability `p`:
`K * m^10 * n^(-1/(s-1)) * log n ≤ p ≤ m⁻¹ * n^(-1/s)` with `m = 10 * s` and `n = 10 * s * M`. -/
def IsEpsNetProb (s M : ℕ) (p : ℝ) : Prop :=
  let m : ℝ := (10 * s : ℕ)
  let n : ℝ := (10 * s * M : ℕ)
  epsNetConstK * m ^ 10 * n ^ (-(1 / ((s - 1 : ℕ) : ℝ))) * Real.log n ≤ p ∧
    p ≤ m⁻¹ * n ^ (-(1 / (s : ℝ)))

/-- Definitional unfolding of `IsEpsNetProb`. -/
lemma isEpsNetProb_def (s M : ℕ) (p : ℝ) :
    IsEpsNetProb s M p ↔
      epsNetConstK * ((10 * s : ℕ) : ℝ) ^ 10 *
          ((10 * s * M : ℕ) : ℝ) ^ (-(1 / ((s - 1 : ℕ) : ℝ))) *
          Real.log ((10 * s * M : ℕ) : ℝ) ≤ p ∧
        p ≤ ((10 * s : ℕ) : ℝ)⁻¹ * ((10 * s * M : ℕ) : ℝ) ^ (-(1 / (s : ℝ))) :=
  Iff.rfl

/-- Characterization of `IsEpsNetProb`. -/
@[simp]
lemma isEpsNetProb_iff {s M : ℕ} {p : ℝ} :
    IsEpsNetProb s M p ↔
      epsNetConstK * ((10 * s : ℕ) : ℝ) ^ 10 *
          ((10 * s * M : ℕ) : ℝ) ^ (-(1 / ((s - 1 : ℕ) : ℝ))) *
          Real.log ((10 * s * M : ℕ) : ℝ) ≤ p ∧
        p ≤ ((10 * s : ℕ) : ℝ)⁻¹ * ((10 * s * M : ℕ) : ℝ) ^ (-(1 / (s : ℝ))) :=
  Iff.rfl

/-- Upper-endpoint sampling probability `p = m⁻¹ * n^(-1/s)` in Section 7.2. -/
noncomputable def epsNetCanonicalProb (s M : ℕ) : ℝ :=
  ((10 * s : ℕ) : ℝ)⁻¹ * ((10 * s * M : ℕ) : ℝ) ^ (-(1 / (s : ℝ)))

/-- Definitional unfolding of `epsNetCanonicalProb`. -/
lemma epsNetCanonicalProb_def (s M : ℕ) :
    epsNetCanonicalProb s M =
      ((10 * s : ℕ) : ℝ)⁻¹ * ((10 * s * M : ℕ) : ℝ) ^ (-(1 / (s : ℝ))) :=
  rfl

private lemma two_le_exp_one : (2 : ℝ) ≤ Real.exp 1 := by
  have h := Real.add_one_le_exp (1 : ℝ)
  linarith

private lemma exp_one_le_three : Real.exp 1 ≤ 3 := by
  have h6 : (5 / 6 : ℝ) ≤ Real.exp (-(1 / 6 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 6 : ℝ))]
  have hp6 : Real.exp (1 / 6 : ℝ) * Real.exp (-(1 / 6 : ℝ)) = 1 := by
    rw [← Real.exp_add]; norm_num
  have he6 : Real.exp (1 / 6 : ℝ) ≤ 6 / 5 := by
    nlinarith [Real.exp_pos (1 / 6 : ℝ)]
  have hpow6 : Real.exp 1 = (Real.exp (1 / 6 : ℝ)) ^ 6 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [hpow6]
  exact (pow_le_pow_left₀ (Real.exp_pos _).le he6 6).trans (by norm_num)

private lemma epsNet_n_ge_twenty_thousand {s M : ℕ} (hs : 2 ≤ s)
    (hM_lo : (10 * s) ^ ((10 * s) ^ 2 - 1) ≤ M) :
    20000 ≤ 10 * s * M := by
  have hm20 : 20 ≤ 10 * s := by omega
  have h400 : 400 ≤ (10 * s) ^ 2 := by nlinarith
  have hexp : 3 ≤ (10 * s) ^ 2 - 1 := by omega
  have hM1000 : 1000 ≤ M := by
    calc 1000 ≤ 20 ^ 3 := by norm_num
      _ ≤ (10 * s) ^ 3 := Nat.pow_le_pow_left hm20 3
      _ ≤ (10 * s) ^ ((10 * s) ^ 2 - 1) := Nat.pow_le_pow_right (by omega) hexp
      _ ≤ M := hM_lo
  calc 20000 = 20 * 1000 := by norm_num
    _ ≤ (10 * s) * M := Nat.mul_le_mul hm20 hM1000

private lemma epsNet_log_n_ge_four {s M : ℕ} (hs : 2 ≤ s)
    (hM_lo : (10 * s) ^ ((10 * s) ^ 2 - 1) ≤ M) :
    4 ≤ Real.log ((10 * s * M : ℕ) : ℝ) := by
  have hn20k : (20000 : ℝ) ≤ ((10 * s * M : ℕ) : ℝ) := by
    exact_mod_cast epsNet_n_ge_twenty_thousand hs hM_lo
  have hexp4 : Real.exp 4 ≤ 20000 := by
    have hpow4 : Real.exp 4 = (Real.exp 1) ^ 4 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [hpow4]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le exp_one_le_three 4).trans (by norm_num)
  rw [← Real.log_exp 4]
  exact Real.log_le_log (Real.exp_pos 4) (hexp4.trans hn20k)

/-- Existence of an admissible probability `p` in Section 7.2 (lines 1777–1780): for
`2 ≤ s` and `M ∈ [m^(m^2 - 1), 2 * m^(m^2 - 1)]`, `epsNetCanonicalProb s M` satisfies
`IsEpsNetProb s M`. -/
theorem isEpsNetProb_canonical {s M : ℕ} (hs : 2 ≤ s)
    (hM_lo : (10 * s) ^ ((10 * s) ^ 2 - 1) ≤ M)
    (hM_hi : M ≤ 2 * (10 * s) ^ ((10 * s) ^ 2 - 1)) :
    IsEpsNetProb s M (epsNetCanonicalProb s M) := by
  let m : ℕ := 10 * s
  let n : ℕ := m * M
  have hm20 : 20 ≤ m := by omega
  have hm_rpos : (0 : ℝ) < (m : ℝ) := by positivity
  have hn_lo : m ^ (m ^ 2) ≤ n := epsNet_n_ge_pow (by omega) hM_lo
  have hm2_pos : 1 ≤ m ^ 2 := Nat.one_le_pow 2 m (by omega)
  have hn_hi : n ≤ m ^ (m ^ 2 + 1) := by
    calc n = m * M := rfl
      _ ≤ m * (2 * m ^ (m ^ 2 - 1)) := Nat.mul_le_mul_left m hM_hi
      _ = 2 * (m * m ^ (m ^ 2 - 1)) := by ring
      _ = 2 * m ^ (m ^ 2) := by
          rw [← pow_succ', show m ^ 2 - 1 + 1 = m ^ 2 by omega]
      _ ≤ m * m ^ (m ^ 2) := Nat.mul_le_mul_right _ (by omega)
      _ = m ^ (m ^ 2 + 1) := by rw [← pow_succ']
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
    have : 20000 ≤ n := epsNet_n_ge_twenty_thousand hs hM_lo
    have hr : (20000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlogn_le : Real.log (n : ℝ) ≤ 2 * (m : ℝ) ^ 3 := by
    have hn_rhi : (n : ℝ) ≤ (m : ℝ) ^ (m ^ 2 + 1) := by exact_mod_cast hn_hi
    have h1 : Real.log (n : ℝ) ≤ ((m : ℝ) ^ 2 + 1) * Real.log (m : ℝ) := by
      have h := Real.log_le_log hn_pos hn_rhi
      rwa [Real.log_pow, Nat.cast_add, Nat.cast_pow, Nat.cast_one] at h
    have hlogm : Real.log (m : ℝ) ≤ (m : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos hm_rpos]
    have hm1 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by exact_mod_cast hm2_pos
    calc Real.log (n : ℝ) ≤ ((m : ℝ) ^ 2 + 1) * Real.log (m : ℝ) := h1
      _ ≤ (2 * (m : ℝ) ^ 2) * (m : ℝ) :=
          mul_le_mul (by linarith) hlogm (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m)))
            (by positivity)
      _ = 2 * (m : ℝ) ^ 3 := by ring
  have hlhs_m100 : epsNetConstK * (m : ℝ) ^ 11 * Real.log (n : ℝ) ≤ (m : ℝ) ^ 100 := by
    have hm20_r : (20 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm20
    have hpow86 : 2 * epsNetConstK ≤ (m : ℝ) ^ 86 := by
      calc 2 * epsNetConstK = 2 * (10 : ℝ) ^ 14 := by rw [epsNetConstK_def]
        _ ≤ (20 : ℝ) ^ 86 := by norm_num
        _ ≤ (m : ℝ) ^ 86 := pow_le_pow_left₀ (by positivity) hm20_r 86
    calc epsNetConstK * (m : ℝ) ^ 11 * Real.log (n : ℝ)
        ≤ epsNetConstK * (m : ℝ) ^ 11 * (2 * (m : ℝ) ^ 3) :=
          mul_le_mul_of_nonneg_left hlogn_le (by rw [epsNetConstK_def]; positivity)
      _ = (2 * epsNetConstK) * (m : ℝ) ^ 14 := by ring
      _ ≤ (m : ℝ) ^ 86 * (m : ℝ) ^ 14 := mul_le_mul_of_nonneg_right hpow86 (by positivity)
      _ = (m : ℝ) ^ 100 := by ring
  have hm100_le_rpow : (m : ℝ) ^ 100 ≤
      (n : ℝ) ^ (1 / ((s - 1 : ℕ) : ℝ) - 1 / (s : ℝ)) := by
    have hn_pow : ((m : ℝ) ^ 100) ^ (s ^ 2) ≤ (n : ℝ) := by
      have hm_eq : m ^ 2 = 100 * s ^ 2 := by dsimp only [m]; ring
      have hn_rlo : (m : ℝ) ^ (m ^ 2) ≤ (n : ℝ) := by exact_mod_cast hn_lo
      rwa [hm_eq, pow_mul] at hn_rlo
    have hs2_pos : (0 : ℝ) < ((s ^ 2 : ℕ) : ℝ) := by positivity
    have hroot : (m : ℝ) ^ 100 ≤ (n : ℝ) ^ (1 / ((s ^ 2 : ℕ) : ℝ)) := by
      have h1 := Real.rpow_le_rpow (by positivity) hn_pow
        (by positivity : 0 ≤ 1 / ((s ^ 2 : ℕ) : ℝ))
      rwa [← Real.rpow_natCast ((m : ℝ) ^ 100) (s ^ 2),
        ← Real.rpow_mul (by positivity), mul_one_div_cancel hs2_pos.ne', Real.rpow_one] at h1
    have hexp_ge : 1 / ((s ^ 2 : ℕ) : ℝ) ≤ 1 / ((s - 1 : ℕ) : ℝ) - 1 / (s : ℝ) := by
      have hs_pos : (0 : ℝ) < (s : ℝ) := by positivity
      have hs1_pos : (0 : ℝ) < ((s - 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 0 < s - 1)
      have hs1_eq : ((s - 1 : ℕ) : ℝ) = (s : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_one]
      have hdiff : 1 / ((s - 1 : ℕ) : ℝ) - 1 / (s : ℝ) =
          1 / (((s - 1 : ℕ) : ℝ) * (s : ℝ)) := by
        rw [div_sub_div _ _ hs1_pos.ne' hs_pos.ne', hs1_eq]
        congr 1
        ring
      rw [hdiff, Nat.cast_pow]
      refine one_div_le_one_div_of_le (mul_pos hs1_pos hs_pos) ?_
      rw [hs1_eq]
      nlinarith
    exact hroot.trans (Real.rpow_le_rpow_of_exponent_le hn1 hexp_ge)
  rw [isEpsNetProb_def, epsNetCanonicalProb_def]
  refine ⟨?_, le_rfl⟩
  have hn_eq : ((10 * s * M : ℕ) : ℝ) = (n : ℝ) := rfl
  have hm_eq : ((10 * s : ℕ) : ℝ) = (m : ℝ) := rfl
  rw [hn_eq, hm_eq]
  have hsplit : (n : ℝ) ^ (-(1 / (s : ℝ))) =
      (n : ℝ) ^ (1 / ((s - 1 : ℕ) : ℝ) - 1 / (s : ℝ)) *
        (n : ℝ) ^ (-(1 / ((s - 1 : ℕ) : ℝ))) := by
    rw [← Real.rpow_add hn_pos]
    congr 1
    ring
  rw [hsplit]
  have hchain := hlhs_m100.trans hm100_le_rpow
  have hrpow_pos : (0 : ℝ) < (n : ℝ) ^ (-(1 / ((s - 1 : ℕ) : ℝ))) :=
    Real.rpow_pos_of_pos hn_pos _
  calc epsNetConstK * (m : ℝ) ^ 10 * (n : ℝ) ^ (-(1 / ((s - 1 : ℕ) : ℝ))) * Real.log (n : ℝ)
      = (m : ℝ)⁻¹ * (epsNetConstK * (m : ℝ) ^ 11 * Real.log (n : ℝ)) *
          (n : ℝ) ^ (-(1 / ((s - 1 : ℕ) : ℝ))) := by
        field_simp [hm_rpos.ne']
    _ ≤ (m : ℝ)⁻¹ * (n : ℝ) ^ (1 / ((s - 1 : ℕ) : ℝ) - 1 / (s : ℝ)) *
          (n : ℝ) ^ (-(1 / ((s - 1 : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hchain (by positivity)) hrpow_pos.le
    _ = (m : ℝ)⁻¹ * ((n : ℝ) ^ (1 / ((s - 1 : ℕ) : ℝ) - 1 / (s : ℝ)) *
          (n : ℝ) ^ (-(1 / ((s - 1 : ℕ) : ℝ)))) := by ring

/-- Positivity, `< 1`, and `n * p` lower bounds for any `p` satisfying `IsEpsNetProb s M p`. -/
lemma epsNetProb_bounds {s M : ℕ} {p : ℝ} (hs : 2 ≤ s)
    (hM_lo : (10 * s) ^ ((10 * s) ^ 2 - 1) ≤ M) (hp : IsEpsNetProb s M p) :
    0 < p ∧ p < 1 ∧
      epsNetConstK * ((10 * s : ℕ) : ℝ) ^ 10 * ((10 * s * M : ℕ) : ℝ) ≤
        ((10 * s * M : ℕ) : ℝ) ^ 2 * p := by
  let m : ℕ := 10 * s
  let n : ℕ := m * M
  rw [isEpsNetProb_def] at hp
  obtain ⟨hp_lo, hp_hi⟩ := hp
  have hn20k : (20000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast epsNet_n_ge_twenty_thousand hs hM_lo
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by linarith
  have hm20 : (20 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 20 ≤ m)
  have hlog4 : 4 ≤ Real.log (n : ℝ) := epsNet_log_n_ge_four hs hM_lo
  have hrpow_pos : 0 < (n : ℝ) ^ (-(1 / ((s - 1 : ℕ) : ℝ))) := Real.rpow_pos_of_pos hn_pos _
  have hp_pos : 0 < p := by
    have hpos_lhs : 0 < epsNetConstK * (m : ℝ) ^ 10 *
        (n : ℝ) ^ (-(1 / ((s - 1 : ℕ) : ℝ))) * Real.log (n : ℝ) := by
      rw [epsNetConstK_def]
      exact mul_pos (mul_pos (by positivity) hrpow_pos) (by linarith)
    exact hpos_lhs.trans_le hp_lo
  have hp_lt1 : p < 1 := by
    have hrpow_le1 : (n : ℝ) ^ (-(1 / (s : ℝ))) ≤ 1 := by
      calc (n : ℝ) ^ (-(1 / (s : ℝ))) ≤ (n : ℝ) ^ (0 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hn1 (neg_nonpos.mpr (by positivity))
        _ = 1 := Real.rpow_zero _
    have hminv : (m : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    calc p ≤ (m : ℝ)⁻¹ * (n : ℝ) ^ (-(1 / (s : ℝ))) := hp_hi
      _ ≤ (m : ℝ)⁻¹ * 1 := mul_le_mul_of_nonneg_left hrpow_le1 (by positivity)
      _ < 1 := by linarith
  have hrpow_ge_inv : (n : ℝ)⁻¹ ≤ (n : ℝ) ^ (-(1 / ((s - 1 : ℕ) : ℝ))) := by
    have hs1_ge1 : (1 : ℝ) ≤ ((s - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ s - 1)
    have hexp : (-1 : ℝ) ≤ -(1 / ((s - 1 : ℕ) : ℝ)) := by
      rw [neg_le_neg_iff]
      exact div_le_one_of_le₀ hs1_ge1 (by positivity)
    rw [← Real.rpow_neg_one (n : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hn1 hexp
  have hnp : epsNetConstK * (m : ℝ) ^ 10 * (n : ℝ) ≤ (n : ℝ) ^ 2 * p := by
    have hp_ge : epsNetConstK * (m : ℝ) ^ 10 * (n : ℝ)⁻¹ ≤ p := by
      calc epsNetConstK * (m : ℝ) ^ 10 * (n : ℝ)⁻¹
          ≤ epsNetConstK * (m : ℝ) ^ 10 * (n : ℝ) ^ (-(1 / ((s - 1 : ℕ) : ℝ))) * 1 := by
            rw [mul_one]
            exact mul_le_mul_of_nonneg_left hrpow_ge_inv (by rw [epsNetConstK_def]; positivity)
        _ ≤ epsNetConstK * (m : ℝ) ^ 10 * (n : ℝ) ^ (-(1 / ((s - 1 : ℕ) : ℝ))) *
              Real.log (n : ℝ) :=
            mul_le_mul_of_nonneg_left (by linarith)
              (mul_nonneg (by rw [epsNetConstK_def]; positivity) hrpow_pos.le)
        _ ≤ p := hp_lo
    calc epsNetConstK * (m : ℝ) ^ 10 * (n : ℝ)
        = (n : ℝ) ^ 2 * (epsNetConstK * (m : ℝ) ^ 10 * (n : ℝ)⁻¹) := by
          field_simp [hn_pos.ne']
      _ ≤ (n : ℝ) ^ 2 * p := mul_le_mul_of_nonneg_left hp_ge (by positivity)
  exact ⟨hp_pos, hp_lt1, hnp⟩

end EpsNetParams

/-! ### 2. Containers for `ε`-Nets (Lemma 7.2) -/

section ContainersForEpsNets

private lemma choose_le_two_pow (n k : ℕ) : n.choose k ≤ 2 ^ n := by
  by_cases hk : k ≤ n
  · rw [← Nat.sum_range_choose n]
    exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by omega))
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    exact Nat.zero_le _

private lemma codeg_exp_dominates :
    ∀ d : ℕ, 12 * (10 * (d + 2)) ^ 2 * 1024 ^ (d + 2) ≤ (3 * 10 ^ 10) ^ (d + 1)
  | 0 => by decide
  | d + 1 => by
    have ih := codeg_exp_dominates d
    have hsq : (10 * (d + 3)) ^ 2 ≤ 4 * (10 * (d + 2)) ^ 2 := by
      have h1 : (d + 3) ^ 2 ≤ 4 * (d + 2) ^ 2 := by
        calc (d + 3) ^ 2 = d ^ 2 + 6 * d + 9 := by ring
          _ ≤ 4 * d ^ 2 + 16 * d + 16 := by omega
          _ = 4 * (d + 2) ^ 2 := by ring
      calc (10 * (d + 3)) ^ 2 = 100 * (d + 3) ^ 2 := by ring
        _ ≤ 100 * (4 * (d + 2) ^ 2) := Nat.mul_le_mul_left 100 h1
        _ = 4 * (10 * (d + 2)) ^ 2 := by ring
    calc 12 * (10 * (d + 3)) ^ 2 * 1024 ^ (d + 3)
        = 1024 * (12 * (10 * (d + 3)) ^ 2 * 1024 ^ (d + 2)) := by ring
      _ ≤ 1024 * (12 * (4 * (10 * (d + 2)) ^ 2) * 1024 ^ (d + 2)) := by gcongr
      _ = 4096 * (12 * (10 * (d + 2)) ^ 2 * 1024 ^ (d + 2)) := by ring
      _ ≤ (3 * 10 ^ 10) * (3 * 10 ^ 10) ^ (d + 1) :=
          Nat.mul_le_mul (by decide) ih
      _ = (3 * 10 ^ 10) ^ (d + 2) := by ring

/-- **Containers for `ε`-nets** (Lemma 7.2, lines 1823–1826 &
1876–1898): for `2 ≤ s`, `(10 * s) ^ ((10 * s) ^ 2 - 1) ≤ M`, and `p` satisfying
Section 7.2, there is a container family `𝒞` of size at most `exp(p * n^2 / 300)`
covering all independent sets of `epsNetHypergraph s M` with `C.card ≤ n^2 / 2` for every
`C ∈ 𝒞`. -/
theorem lemma_containers_for_eps_nets {s M : ℕ} {p : ℝ} (hs : 2 ≤ s)
    (hM_lo : (10 * s) ^ ((10 * s) ^ 2 - 1) ≤ M) (hp : IsEpsNetProb s M p) :
    ∃ 𝒞 : Finset (Finset ↥(gridFinset (10 * s * M))),
      (𝒞.card : ℝ) ≤ Real.exp (p * ((10 * s * M : ℕ) : ℝ) ^ 2 / 300) ∧
      (∀ I : Finset ↥(gridFinset (10 * s * M)),
        (epsNetHypergraph s M).IsIndep I → ∃ C ∈ 𝒞, I ⊆ C) ∧
      (∀ C ∈ 𝒞, (C.card : ℝ) ≤ ((10 * s * M : ℕ) : ℝ) ^ 2 / 2) := by
  let m : ℕ := 10 * s
  let n : ℕ := m * M
  let H := epsNetHypergraph s M
  let ℒ := gridLineFamily n m M
  obtain ⟨hp_pos, hp_lt1, _⟩ := epsNetProb_bounds hs hM_lo hp
  rw [isEpsNetProb_def] at hp
  obtain ⟨hp_lo, _⟩ := hp
  have hn20k : 20000 ≤ n := epsNet_n_ge_twenty_thousand hs hM_lo
  have hM1 : 1 ≤ M := by
    have : 20000 ≤ m * M := hn20k
    by_contra h0
    have hM0 : M = 0 := by omega
    rw [hM0, mul_zero] at this
    omega
  have hm20 : 20 ≤ m := by omega
  have hm_rpos : (0 : ℝ) < (m : ℝ) := by positivity
  have hn_rpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hlog4 : 4 ≤ Real.log (n : ℝ) := epsNet_log_n_ge_four hs hM_lo
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  have hV_card : (Fintype.card ↥(gridFinset n) : ℝ) = (n : ℝ) ^ 2 := by
    rw [card_coe_gridFinset, Nat.cast_pow]
  obtain ⟨hc1, hc2, _, _⟩ := gridLineFamily_card_bounds (by omega : 1 ≤ s) hM_lo
  have hL_lo : (n : ℝ) ^ 3 / (12 * (m : ℝ) ^ 2) ≤ (ℒ.card : ℝ) := hc1.trans hc2
  -- Parameters for `thm_main_packaged`.
  let α : ℝ := 1 / 2
  let β : ℝ := 1 / 3
  let q : ℝ := p / (300 * (m : ℝ) ^ 5 * Real.log (n : ℝ))
  let E : ℝ := (ℒ.card : ℝ)
  have hH_ne : H.IsNonempty := by
    rw [UniformMultiHypergraph.isNonempty_iff, numEdges_epsNetHypergraph hs hM1]
    have hL_pos : 0 < ℒ.card := by
      have : (0 : ℝ) < (ℒ.card : ℝ) :=
        (div_pos (pow_pos hn_rpos 3) (by positivity)).trans_le hL_lo
      exact_mod_cast this
    exact Nat.mul_pos hL_pos (Nat.choose_pos (by omega))
  have hq_pos : 0 < q := div_pos hp_pos (by positivity)
  have hq_lt1 : q < 1 := by
    have hden_ge1 : (1 : ℝ) ≤ 300 * (m : ℝ) ^ 5 * Real.log (n : ℝ) := by
      have hm1 : (1 : ℝ) ≤ (m : ℝ) ^ 5 := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ m))
      nlinarith
    calc q ≤ p / 1 := div_le_div_of_nonneg_left hp_pos.le zero_lt_one hden_ge1
      _ < 1 := by linarith
  have hVE : (Fintype.card ↥(gridFinset n) : ℝ) ≤ E := by
    rw [hV_card]
    have hn_ge_12m2 : 12 * (m : ℝ) ^ 2 ≤ (n : ℝ) := by
      have hn_pow := epsNet_n_ge_pow (by omega : 1 ≤ m) hM_lo
      have hm4 : 12 * m ^ 2 ≤ n := by
        calc 12 * m ^ 2 ≤ m ^ 2 * m ^ 2 := Nat.mul_le_mul_right _ (by nlinarith)
          _ = m ^ 4 := by ring
          _ ≤ n := (Nat.pow_le_pow_right (by omega) (by nlinarith : 4 ≤ m ^ 2)).trans hn_pow
      exact_mod_cast hm4
    calc (n : ℝ) ^ 2 = (n : ℝ) ^ 2 * (12 * (m : ℝ) ^ 2) / (12 * (m : ℝ) ^ 2) := by
          field_simp [hm_rpos.ne']
      _ ≤ (n : ℝ) ^ 2 * (n : ℝ) / (12 * (m : ℝ) ^ 2) := by gcongr
      _ = (n : ℝ) ^ 3 / (12 * (m : ℝ) ^ 2) := by ring
      _ ≤ E := hL_lo
  have hq_lo : epsNetConstK / 300 * (m : ℝ) ^ 5 *
      (n : ℝ) ^ (-(1 / ((s - 1 : ℕ) : ℝ))) ≤ q := by
    dsimp only [q]
    rw [le_div_iff₀ (by positivity)]
    calc epsNetConstK / 300 * (m : ℝ) ^ 5 * (n : ℝ) ^ (-(1 / ((s - 1 : ℕ) : ℝ))) *
          (300 * (m : ℝ) ^ 5 * Real.log (n : ℝ))
        = epsNetConstK * (m : ℝ) ^ 10 * (n : ℝ) ^ (-(1 / ((s - 1 : ℕ) : ℝ))) *
            Real.log (n : ℝ) := by ring
      _ ≤ p := hp_lo
  have hq_ge_inv_n : epsNetConstK / 300 * (m : ℝ) ^ 5 * (n : ℝ)⁻¹ ≤ q := by
    have hs1_ge1 : (1 : ℝ) ≤ ((s - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ s - 1)
    have hexp : (-1 : ℝ) ≤ -(1 / ((s - 1 : ℕ) : ℝ)) := by
      rw [neg_le_neg_iff]
      exact div_le_one_of_le₀ hs1_ge1 (by positivity)
    have hrpow : (n : ℝ)⁻¹ ≤ (n : ℝ) ^ (-(1 / ((s - 1 : ℕ) : ℝ))) := by
      rw [← Real.rpow_neg_one (n : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le hn1 hexp
    exact (mul_le_mul_of_nonneg_left hrpow (by rw [epsNetConstK_def]; positivity)).trans hq_lo
  have hm_eq_10s : (m : ℝ) = 10 * (s : ℝ) := by dsimp only [m]; push_cast; ring
  have hαβq : 10 ^ 9 * (s : ℝ) ^ 7 ≤ α * β * q * (Fintype.card ↥(gridFinset n) : ℝ) := by
    rw [hV_card]
    have hn_ge_s2 : (s : ℝ) ^ 2 ≤ (n : ℝ) := by
      have hn_pow := epsNet_n_ge_pow (by omega : 1 ≤ m) hM_lo
      have hs_le_m : s ^ 2 ≤ m ^ (m ^ 2) := by
        calc s ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left (by omega) 2
          _ ≤ m ^ (m ^ 2) := Nat.pow_le_pow_right (by omega) (by nlinarith)
      exact_mod_cast hs_le_m.trans hn_pow
    have hs5_pos : (0 : ℝ) ≤ (s : ℝ) ^ 5 := by positivity
    calc 10 ^ 9 * (s : ℝ) ^ 7
        = 10 ^ 9 * ((s : ℝ) ^ 5 * (s : ℝ) ^ 2) := by ring
      _ ≤ (1 / 6 * (epsNetConstK / 300) * 10 ^ 5) * ((s : ℝ) ^ 5 * (n : ℝ)) := by
          rw [epsNetConstK_def]
          have hcoef : (10 ^ 9 : ℝ) ≤ 1 / 6 * (10 ^ 14 / 300) * 10 ^ 5 := by norm_num
          exact mul_le_mul hcoef (mul_le_mul_of_nonneg_left hn_ge_s2 hs5_pos)
            (by positivity) (by positivity)
      _ = α * β * (epsNetConstK / 300 * (m : ℝ) ^ 5 * (n : ℝ)⁻¹) * (n : ℝ) ^ 2 := by
          dsimp only [α, β]
          rw [hm_eq_10s]
          field_simp [hn_rpos.ne']
          ring
      _ ≤ α * β * q * (n : ℝ) ^ 2 := by
          dsimp only [α, β]; gcongr
  have hqβ : 10 ^ 4 * (s : ℝ) ^ 5 * q ≤ β := by
    dsimp only [q, β]
    have hrew : 10 ^ 4 * (s : ℝ) ^ 5 * (p / (300 * (m : ℝ) ^ 5 * Real.log (n : ℝ))) =
        p / (3000 * Real.log (n : ℝ)) := by
      rw [hm_eq_10s]
      have hs_ne : (s : ℝ) ≠ 0 := by positivity
      field_simp [hs_ne, hlog_pos.ne']
      ring
    rw [hrew, div_le_iff₀ (by positivity)]
    linarith [hp_lt1.le]
  have hDelta : ∀ t : ℕ, 2 ≤ t → t ≤ s →
      (H.maxDeg t : ℝ) ≤
        (q / (10 ^ 6 * (s : ℝ) ^ 5)) ^ (t - 1) * E / (Fintype.card ↥(gridFinset n) : ℝ) := by
    intro t ht2 hts
    rw [hV_card]
    have hmax_nat := maxDeg_epsNetHypergraph_le (s := s) hM1 ht2
    have hchoose_le : (m - t).choose (s - t) ≤ 1024 ^ s := by
      calc (m - t).choose (s - t) ≤ 2 ^ (m - t) := choose_le_two_pow _ _
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (Nat.sub_le m t)
        _ = (2 ^ 10) ^ s := by dsimp only [m]; rw [pow_mul]
        _ = 1024 ^ s := by norm_num
    have hdom_nat : 12 * m ^ 2 * 1024 ^ s ≤ (3 * 10 ^ 10) ^ (s - 1) := by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hs
      simpa [m, Nat.add_sub_cancel] using codeg_exp_dominates d
    have hdom_r : ((m - t).choose (s - t) : ℝ) ≤
        ((3 * 10 ^ 10 : ℝ) ^ (s - 1)) / (12 * (m : ℝ) ^ 2) := by
      rw [le_div_iff₀ (by positivity), show (3 * 10 ^ 10 : ℝ) = 30000000000 by norm_num]
      have h1 : (((m - t).choose (s - t) * (12 * m ^ 2) : ℕ) : ℝ) ≤
          (((3 * 10 ^ 10) ^ (s - 1) : ℕ) : ℝ) := by
        exact_mod_cast (Nat.mul_comm _ (12 * m ^ 2) ▸
          (Nat.mul_le_mul_left (12 * m ^ 2) hchoose_le).trans hdom_nat)
      simpa [Nat.cast_mul, Nat.cast_pow] using h1
    have hbase_lt1 : q / (10 ^ 6 * (s : ℝ) ^ 5) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have hs1 : (1 : ℝ) ≤ 10 ^ 6 * (s : ℝ) ^ 5 := by
        have : (1 : ℝ) ≤ (s : ℝ) ^ 5 := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ s))
        linarith
      linarith [hq_lt1.le]
    have hbase_pos : 0 < q / (10 ^ 6 * (s : ℝ) ^ 5) := div_pos hq_pos (by positivity)
    have hpow_antitone : (q / (10 ^ 6 * (s : ℝ) ^ 5)) ^ (s - 1) ≤
        (q / (10 ^ 6 * (s : ℝ) ^ 5)) ^ (t - 1) :=
      pow_le_pow_of_le_one hbase_pos.le hbase_lt1 (by omega)
    have hbase_lo : (3 * 10 ^ 10 : ℝ) * (n : ℝ) ^ (-(1 / ((s - 1 : ℕ) : ℝ))) ≤
        q / (10 ^ 6 * (s : ℝ) ^ 5) := by
      rw [le_div_iff₀ (by positivity)]
      calc (3 * 10 ^ 10 : ℝ) * (n : ℝ) ^ (-(1 / ((s - 1 : ℕ) : ℝ))) * (10 ^ 6 * (s : ℝ) ^ 5)
          = (3 * 10 ^ 11 : ℝ) * (m : ℝ) ^ 5 * (n : ℝ) ^ (-(1 / ((s - 1 : ℕ) : ℝ))) := by
            rw [hm_eq_10s]; ring
        _ ≤ epsNetConstK / 300 * (m : ℝ) ^ 5 * (n : ℝ) ^ (-(1 / ((s - 1 : ℕ) : ℝ))) := by
            rw [epsNetConstK_def]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
              (Real.rpow_pos_of_pos hn_rpos _).le
        _ ≤ q := hq_lo
    have hrpow_s1 : ((n : ℝ) ^ (-(1 / ((s - 1 : ℕ) : ℝ)))) ^ (s - 1) = (n : ℝ)⁻¹ := by
      have hs1_pos : (0 : ℝ) < ((s - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < s - 1)
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_rpos.le,
        show -(1 / ((s - 1 : ℕ) : ℝ)) * ((s - 1 : ℕ) : ℝ) = -1 by field_simp [hs1_pos.ne'],
        Real.rpow_neg_one]
    have hpow_lo : (3 * 10 ^ 10 : ℝ) ^ (s - 1) * (n : ℝ)⁻¹ ≤
        (q / (10 ^ 6 * (s : ℝ) ^ 5)) ^ (t - 1) := by
      calc (3 * 10 ^ 10 : ℝ) ^ (s - 1) * (n : ℝ)⁻¹
          = ((3 * 10 ^ 10 : ℝ) * (n : ℝ) ^ (-(1 / ((s - 1 : ℕ) : ℝ)))) ^ (s - 1) := by
            rw [← hrpow_s1, ← mul_pow]
        _ ≤ (q / (10 ^ 6 * (s : ℝ) ^ 5)) ^ (s - 1) :=
            pow_le_pow_left₀ (by positivity) hbase_lo (s - 1)
        _ ≤ (q / (10 ^ 6 * (s : ℝ) ^ 5)) ^ (t - 1) := hpow_antitone
    have hE_div : (n : ℝ) / (12 * (m : ℝ) ^ 2) ≤ E / (n : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc (n : ℝ) * (n : ℝ) ^ 2 = (n : ℝ) ^ 3 := by ring
        _ ≤ E * (12 * (m : ℝ) ^ 2) := (div_le_iff₀ (by positivity)).mp hL_lo
    calc (H.maxDeg t : ℝ) ≤ ((m - t).choose (s - t) : ℝ) := by exact_mod_cast hmax_nat
      _ ≤ ((3 * 10 ^ 10 : ℝ) ^ (s - 1)) / (12 * (m : ℝ) ^ 2) := hdom_r
      _ = ((3 * 10 ^ 10 : ℝ) ^ (s - 1) * (n : ℝ)⁻¹) * ((n : ℝ) / (12 * (m : ℝ) ^ 2)) := by
          field_simp [hn_rpos.ne', hm_rpos.ne']
      _ ≤ (q / (10 ^ 6 * (s : ℝ) ^ 5)) ^ (t - 1) * (E / (n : ℝ) ^ 2) :=
          mul_le_mul hpow_lo hE_div (by positivity) (by positivity)
      _ = (q / (10 ^ 6 * (s : ℝ) ^ 5)) ^ (t - 1) * E / (n : ℝ) ^ 2 := by ring
  rcases thm_main_packaged (by omega : 1 ≤ s) hH_ne (by norm_num : 0 < α) (by norm_num : α < 1)
      (by norm_num : 0 < β) (by norm_num : β < 1) hq_pos hq_lt1 hVE hαβq hqβ hDelta
    with ⟨𝒞, h𝒞_card, h𝒞_cov, h𝒞_good⟩
  refine ⟨𝒞, ?_, h𝒞_cov, ?_⟩
  · -- Bound container count by `exp(p * n^2 / 300)`.
    refine h𝒞_card.trans (Real.exp_le_exp.mpr ?_)
    rw [hV_card]
    have hlog_e_div_α : Real.log (Real.exp 1 / α) ≤ 2 := by
      have hdiv : Real.exp 1 / α = 2 * Real.exp 1 := by dsimp only [α]; ring
      rw [hdiv, Real.log_mul two_ne_zero (Real.exp_pos 1).ne', Real.log_exp]
      have hlog2 : Real.log 2 ≤ 1 := by
        rw [← Real.log_exp 1]
        exact Real.log_le_log zero_lt_two two_le_exp_one
      linarith
    have hq_ge_en : Real.exp 1 / (n : ℝ) ≤ q := by
      have he3 := exp_one_le_three
      have hcoef : Real.exp 1 ≤ epsNetConstK / 300 * (m : ℝ) ^ 5 := by
        rw [epsNetConstK_def]
        have hm1 : (1 : ℝ) ≤ (m : ℝ) ^ 5 := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ m))
        nlinarith
      calc Real.exp 1 / (n : ℝ) = Real.exp 1 * (n : ℝ)⁻¹ := div_eq_mul_inv _ _
        _ ≤ (epsNetConstK / 300 * (m : ℝ) ^ 5) * (n : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_right hcoef (by positivity)
        _ ≤ q := hq_ge_inv_n
    have hlog_eq : Real.log (Real.exp 1 / q) ≤ Real.log (n : ℝ) := by
      have heq_le : Real.exp 1 / q ≤ (n : ℝ) := by
        rw [div_le_iff₀ hq_pos]
        calc Real.exp 1 = (Real.exp 1 / (n : ℝ)) * (n : ℝ) := by field_simp [hn_rpos.ne']
          _ ≤ q * (n : ℝ) := mul_le_mul_of_nonneg_right hq_ge_en hn_rpos.le
          _ = (n : ℝ) * q := mul_comm _ _
      exact Real.log_le_log (div_pos (Real.exp_pos 1) hq_pos) heq_le
    have hlog_eq_nn : 0 ≤ Real.log (Real.exp 1 / q) := by
      refine Real.log_nonneg ?_
      rw [one_le_div hq_pos]
      exact hq_lt1.le.trans (two_le_exp_one.trans' (by norm_num))
    have hprod_logs : β⁻¹ * Real.log (Real.exp 1 / α) * Real.log (Real.exp 1 / q) ≤
        10 * Real.log (n : ℝ) := by
      have hβ_inv : β⁻¹ = 3 := by dsimp only [β]; norm_num
      rw [hβ_inv]
      calc 3 * Real.log (Real.exp 1 / α) * Real.log (Real.exp 1 / q)
          ≤ (3 * 2) * Real.log (n : ℝ) := by
            exact mul_le_mul (by linarith) hlog_eq hlog_eq_nn (by norm_num)
        _ ≤ 10 * Real.log (n : ℝ) := by linarith
    calc 10 ^ 4 * (s : ℝ) ^ 5 * β⁻¹ * Real.log (Real.exp 1 / α) *
          q * Real.log (Real.exp 1 / q) * (n : ℝ) ^ 2
        = 10 ^ 4 * (s : ℝ) ^ 5 * q * (n : ℝ) ^ 2 *
            (β⁻¹ * Real.log (Real.exp 1 / α) * Real.log (Real.exp 1 / q)) := by ring
      _ ≤ 10 ^ 4 * (s : ℝ) ^ 5 * q * (n : ℝ) ^ 2 * (10 * Real.log (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hprod_logs (by positivity)
      _ = p * (n : ℝ) ^ 2 / 300 := by
          dsimp only [q]
          rw [hm_eq_10s]
          have hs_ne : (s : ℝ) ≠ 0 := by positivity
          field_simp [hs_ne, hlog_pos.ne']
  · -- Eliminate the sparse-subset disjunct via `lemma_eps_nets_supersaturation`.
    intro C hC
    rcases h𝒞_good C hC with hsmall | ⟨W, _, hW_card, hW_edges⟩
    · rw [hV_card] at hsmall
      dsimp only [α] at hsmall
      linarith
    · by_contra hgt
      push Not at hgt
      have hW_ge : ((10 * s * M : ℕ) : ℝ) ^ 2 / 3 ≤ (W.card : ℝ) := by
        have hn_eq : ((10 * s * M : ℕ) : ℝ) = (n : ℝ) := rfl
        rw [hn_eq]
        dsimp only [β] at hW_card
        linarith
      have hsup := lemma_eps_nets_supersaturation hs hM_lo hW_ge
      exact absurd hW_edges (not_lt.mpr hsup)

end ContainersForEpsNets

/-! ### 3. Random Grid Sampling, `claim_eps_net_containers`, and Alteration -/

section RandomGridAlteration

/-- Finite subset of `↥(gridFinset n)` cut out by a sampled set `S : Set ↥(gridFinset n)`. -/
noncomputable def gridSampleFinset (n : ℕ) (S : Set ↥(gridFinset n)) : Finset ↥(gridFinset n) :=
  @Finset.filter ↥(gridFinset n) (· ∈ S) (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `gridSampleFinset`. -/
lemma gridSampleFinset_def (n : ℕ) (S : Set ↥(gridFinset n)) :
    gridSampleFinset n S =
      @Finset.filter ↥(gridFinset n) (· ∈ S) (Classical.decPred _) Finset.univ :=
  rfl

/-- Membership characterization for `gridSampleFinset`. -/
@[simp, grind =]
lemma mem_gridSampleFinset_iff {n : ℕ} {S : Set ↥(gridFinset n)} {x : ↥(gridFinset n)} :
    x ∈ gridSampleFinset n S ↔ x ∈ S := by
  rw [gridSampleFinset_def, @Finset.mem_filter _ _ (Classical.decPred _)]
  simp

private lemma measurableSet_set_of_finite {ι : Type*} [Finite ι]
    (E : Set (Set ι)) : MeasurableSet E := by
  classical
  cases nonempty_fintype ι
  let atoms : Finset (Finset ι) := (Finset.univ : Finset (Finset ι)).filter fun A ↦ (A : Set ι) ∈ E
  have heq : E = ⋃ A ∈ atoms,
      {S : Set ι | (A : Set ι) ⊆ S ∧ Disjoint ((Finset.univ \ A : Finset ι) : Set ι) S} := by
    ext S
    simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, atoms,
      Set.mem_ofPred_eq]
    constructor
    · intro hS
      let A₀ : Finset ι := Finset.univ.filter (· ∈ S)
      have hA₀_coe : (A₀ : Set ι) = S := by ext x; simp [A₀]
      refine ⟨A₀, hA₀_coe ▸ hS, hA₀_coe.le, ?_⟩
      rw [Set.disjoint_left]
      intro x hx hxS
      rw [Finset.mem_coe, Finset.mem_sdiff] at hx
      exact hx.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxS⟩)
    · rintro ⟨A, hAE, hsub, hdisj⟩
      have hAS : (A : Set ι) = S := by
        ext x
        refine ⟨fun hx ↦ hsub hx, fun hxS ↦ ?_⟩
        by_contra hxA
        exact Set.disjoint_left.mp hdisj
          (Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxA⟩)) hxS
      exact hAS ▸ hAE
  rw [heq]
  exact atoms.measurableSet_biUnion fun A _ ↦
    (measurableSet_subset_finset A).inter (measurableSet_disjoint_finset (Finset.univ \ A))

/-- Under the uniform `p`-Bernoulli measure on `↥(gridFinset (10 * s * M))`, with probability at
least `1 / 2`, every subset `I` of the sampled grid set with
`3 * (10 * s * M) ^ 2 * p / 5 ≤ I.card` contains an `s`-element collinear grid subset. -/
theorem claim_eps_net_containers {s M : ℕ} (hs : 2 ≤ s)
    (hM_lo : (10 * s) ^ ((10 * s) ^ 2 - 1) ≤ M)
    (p : unitInterval) (hp : IsEpsNetProb s M (p : ℝ)) :
    (1 / 2 : ℝ) ≤
      (setBer((Set.univ : Set ↥(gridFinset (10 * s * M))), p)).real
        {S : Set ↥(gridFinset (10 * s * M)) |
          ∀ I ⊆ gridSampleFinset (10 * s * M) S,
            3 * ((10 * s * M : ℕ) : ℝ) ^ 2 * (p : ℝ) / 5 ≤ (I.card : ℝ) →
            ∃ e ∈ gridCollinearSubsets s s M, e ⊆ I} := by
  let n : ℕ := 10 * s * M
  let P_grid := ↥(gridFinset n)
  let μ := setBer((Set.univ : Set P_grid), p)
  obtain ⟨_, _, hnp⟩ := epsNetProb_bounds hs hM_lo hp
  obtain ⟨𝒞, h𝒞_card, h𝒞_cov, h𝒞_size⟩ := lemma_containers_for_eps_nets hs hM_lo hp
  let goodEvent : Set (Set P_grid) :=
    {S : Set P_grid | ∀ I ⊆ gridSampleFinset n S,
      3 * (n : ℝ) ^ 2 * (p : ℝ) / 5 ≤ (I.card : ℝ) → ∃ e ∈ gridCollinearSubsets s s M, e ⊆ I}
  let badC : Finset P_grid → Set (Set P_grid) := fun C ↦
    {S : Set P_grid | (1 + (1 / 5 : ℝ)) * ((n : ℝ) ^ 2 / 2) * (p : ℝ) ≤
      ((by classical exact #(C.filter (· ∈ S)) : ℕ) : ℝ)}
  have hcompl_sub : goodEventᶜ ⊆ ⋃ C ∈ 𝒞, badC C := by
    intro S hS
    simp only [goodEvent, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_exists,
      not_and] at hS
    obtain ⟨I, hIS, hI_card, hI_avoid⟩ := hS
    have hI_indep : (epsNetHypergraph s M).IsIndep I :=
      epsNetHypergraph_isIndep_iff.mpr hI_avoid
    obtain ⟨C, hC_mem, hIC⟩ := h𝒞_cov I hI_indep
    refine Set.mem_iUnion₂.mpr ⟨C, hC_mem, ?_⟩
    simp only [badC, Set.mem_ofPred_eq]
    have hsub_filt : I ⊆ (by classical exact C.filter (· ∈ S)) := by
      intro x hx
      rw [@Finset.mem_filter _ _ (Classical.decPred _)]
      exact ⟨hIC hx, mem_gridSampleFinset_iff.mp (hIS hx)⟩
    have hcard_le : (I.card : ℝ) ≤ ((by classical exact #(C.filter (· ∈ S)) : ℕ) : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub_filt
    linarith
  have hbadC_le : ∀ C ∈ 𝒞, μ.real (badC C) ≤ Real.exp (-((n : ℝ) ^ 2 * (p : ℝ)) / 150) := by
    intro C hC
    have htail := setBernoulli_card_filter_upper_tail_of_le (u := (Set.univ : Set P_grid)) p
      (Set.subset_univ _) (h𝒞_size C hC) (by norm_num : (0 : ℝ) ≤ 1 / 5)
      (by norm_num : (1 / 5 : ℝ) ≤ 1)
    refine htail.trans_eq ?_
    congr 1
    ring
  have hbad_prob : μ.real goodEventᶜ ≤ 1 / 2 := by
    have hunion : μ.real goodEventᶜ ≤ ∑ C ∈ 𝒞, μ.real (badC C) :=
      (measureReal_mono hcompl_sub (measure_ne_top μ _)).trans
        (measureReal_biUnion_finset_le 𝒞 badC)
    have hsum_le : ∑ C ∈ 𝒞, μ.real (badC C) ≤
        (𝒞.card : ℝ) * Real.exp (-((n : ℝ) ^ 2 * (p : ℝ)) / 150) := by
      calc ∑ C ∈ 𝒞, μ.real (badC C)
          ≤ ∑ _ ∈ 𝒞, Real.exp (-((n : ℝ) ^ 2 * (p : ℝ)) / 150) := Finset.sum_le_sum hbadC_le
        _ = (𝒞.card : ℝ) * Real.exp (-((n : ℝ) ^ 2 * (p : ℝ)) / 150) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    have hprod_exp : (𝒞.card : ℝ) * Real.exp (-((n : ℝ) ^ 2 * (p : ℝ)) / 150) ≤
        Real.exp (-((n : ℝ) ^ 2 * (p : ℝ)) / 300) := by
      calc (𝒞.card : ℝ) * Real.exp (-((n : ℝ) ^ 2 * (p : ℝ)) / 150)
          ≤ Real.exp ((p : ℝ) * (n : ℝ) ^ 2 / 300) *
              Real.exp (-((n : ℝ) ^ 2 * (p : ℝ)) / 150) :=
            mul_le_mul_of_nonneg_right h𝒞_card (Real.exp_pos _).le
        _ = Real.exp (-((n : ℝ) ^ 2 * (p : ℝ)) / 300) := by
            rw [← Real.exp_add]; congr 1; ring
    have hexp_half : Real.exp (-((n : ℝ) ^ 2 * (p : ℝ)) / 300) ≤ 1 / 2 := by
      have hn20k : (20000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast epsNet_n_ge_twenty_thousand hs hM_lo
      have hm1 : (1 : ℝ) ≤ ((10 * s : ℕ) : ℝ) ^ 10 :=
        one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ 10 * s))
      have hnp_ge : (20000 : ℝ) ≤ (n : ℝ) ^ 2 * (p : ℝ) := by
        rw [epsNetConstK_def] at hnp
        have hn_eq : ((10 * s * M : ℕ) : ℝ) = (n : ℝ) := rfl
        rw [hn_eq] at hnp
        nlinarith
      have hexp_le1 : Real.exp (-((n : ℝ) ^ 2 * (p : ℝ)) / 300) ≤ Real.exp (-1) :=
        Real.exp_le_exp.mpr (by linarith)
      have hexp_neg1 : Real.exp (-1) ≤ 1 / 2 := by
        rw [Real.exp_neg, inv_eq_one_div]
        exact one_div_le_one_div_of_le zero_lt_two two_le_exp_one
      exact hexp_le1.trans hexp_neg1
    exact hunion.trans (hsum_le.trans (hprod_exp.trans hexp_half))
  have hsum1 : μ.real goodEvent + μ.real goodEventᶜ = 1 := by
    rw [measureReal_add_measureReal_compl (measurableSet_set_of_finite goodEvent)]
    simp [measureReal_def]
  linarith

/-- Maximum-cardinality subset `X ⊆ R` avoiding all `(s + 1)`-element `ℒ`-collinear subsets. -/
noncomputable def maxCollinearFreeSubset (s M : ℕ)
    (R : Finset ↥(gridFinset (10 * s * M))) : Finset ↥(gridFinset (10 * s * M)) :=
  let ℱ := R.powerset.filter fun Y ↦ ∀ e ∈ gridCollinearSubsets (s + 1) s M, ¬ e ⊆ Y
  have hne : ℱ.Nonempty := ⟨∅, Finset.mem_filter.mpr
    ⟨Finset.empty_mem_powerset R, fun e he hsub ↦ by
      have hcard := (mem_gridCollinearSubsets_iff.mp he).1
      rw [Finset.subset_empty.mp hsub, Finset.card_empty] at hcard
      omega⟩⟩
  Classical.choose (Finset.exists_max_image ℱ Finset.card hne)

private lemma maxCollinearFreeSubset_spec (s M : ℕ)
    (R : Finset ↥(gridFinset (10 * s * M))) :
    let X := maxCollinearFreeSubset s M R
    X ⊆ R ∧ (∀ e ∈ gridCollinearSubsets (s + 1) s M, ¬ e ⊆ X) ∧
      ∀ Y ⊆ R, (∀ e ∈ gridCollinearSubsets (s + 1) s M, ¬ e ⊆ Y) → Y.card ≤ X.card := by
  let ℱ := R.powerset.filter fun Y ↦ ∀ e ∈ gridCollinearSubsets (s + 1) s M, ¬ e ⊆ Y
  have hne : ℱ.Nonempty := ⟨∅, Finset.mem_filter.mpr
    ⟨Finset.empty_mem_powerset R, fun e he hsub ↦ by
      have hcard := (mem_gridCollinearSubsets_iff.mp he).1
      rw [Finset.subset_empty.mp hsub, Finset.card_empty] at hcard
      omega⟩⟩
  have hspec := Classical.choose_spec (Finset.exists_max_image ℱ Finset.card hne)
  change (let X := Classical.choose (Finset.exists_max_image ℱ Finset.card hne)
    X ⊆ R ∧ (∀ e ∈ gridCollinearSubsets (s + 1) s M, ¬ e ⊆ X) ∧
      ∀ Y ⊆ R, (∀ e ∈ gridCollinearSubsets (s + 1) s M, ¬ e ⊆ Y) → Y.card ≤ X.card)
  obtain ⟨hmem, hmax⟩ := hspec
  rw [Finset.mem_filter, Finset.mem_powerset] at hmem
  exact ⟨hmem.1, hmem.2, fun Y hYR hYfree ↦
    hmax Y (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hYR, hYfree⟩)⟩

/-- `maxCollinearFreeSubset s M R` is a subset of `R`. -/
lemma maxCollinearFreeSubset_subset (s M : ℕ) (R : Finset ↥(gridFinset (10 * s * M))) :
    maxCollinearFreeSubset s M R ⊆ R :=
  (maxCollinearFreeSubset_spec s M R).1

/-- `maxCollinearFreeSubset s M R` avoids all `(s + 1)`-element `ℒ`-collinear subsets. -/
lemma maxCollinearFreeSubset_free (s M : ℕ) (R : Finset ↥(gridFinset (10 * s * M))) :
    ∀ e ∈ gridCollinearSubsets (s + 1) s M, ¬ e ⊆ maxCollinearFreeSubset s M R :=
  (maxCollinearFreeSubset_spec s M R).2.1

/-- Deterministic alteration bound (line 1782): `|R \ X|` is at most the number of `(s + 1)`-element
`ℒ`-collinear subsets of `R`. -/
lemma card_sdiff_maxCollinearFreeSubset_le (s M : ℕ) (R : Finset ↥(gridFinset (10 * s * M))) :
    (R \ maxCollinearFreeSubset s M R).card ≤
      ((gridCollinearSubsets (s + 1) s M).filter (· ⊆ R)).card := by
  let X := maxCollinearFreeSubset s M R
  obtain ⟨hXR, hXfree, hXmax⟩ := maxCollinearFreeSubset_spec s M R
  have hex : ∀ v : ↥(gridFinset (10 * s * M)),
      ∃ e : Finset ↥(gridFinset (10 * s * M)),
        v ∈ R \ X → e ∈ (gridCollinearSubsets (s + 1) s M).filter (· ⊆ R) ∧
          e ⊆ insert v X ∧ v ∈ e := by
    intro v
    by_cases hv : v ∈ R \ X
    · rw [Finset.mem_sdiff] at hv
      have hins_sub : insert v X ⊆ R := Finset.insert_subset hv.1 hXR
      have hcard_gt : ¬ (insert v X).card ≤ X.card := by
        rw [Finset.card_insert_of_notMem hv.2]
        omega
      have hnot_free : ¬ ∀ e ∈ gridCollinearSubsets (s + 1) s M, ¬ e ⊆ insert v X :=
        fun hfree ↦ hcard_gt (hXmax (insert v X) hins_sub hfree)
      push Not at hnot_free
      obtain ⟨e, he_mem, he_sub⟩ := hnot_free
      have hve : v ∈ e := by
        by_contra hv_not
        have heX : e ⊆ X := fun u hu ↦ by
          rcases Finset.mem_insert.mp (he_sub hu) with rfl | huX
          · exact absurd hu hv_not
          · exact huX
        exact hXfree e he_mem heX
      exact ⟨e, fun _ ↦ ⟨Finset.mem_filter.mpr ⟨he_mem, he_sub.trans hins_sub⟩, he_sub, hve⟩⟩
    · exact ⟨∅, fun h ↦ absurd h hv⟩
  let f : ↥(gridFinset (10 * s * M)) → Finset ↥(gridFinset (10 * s * M)) :=
    fun v ↦ Classical.choose (hex v)
  refine Finset.card_le_card_of_injOn f (fun v hv ↦ ?_) (fun v₁ hv₁ v₂ hv₂ heq ↦ ?_)
  · rw [Finset.mem_coe] at hv
    exact Finset.mem_coe.mpr (Classical.choose_spec (hex v) hv).1
  · rw [Finset.mem_coe] at hv₁ hv₂
    dsimp only [f] at heq
    have h₁ := (Classical.choose_spec (hex v₁) hv₁).2
    have h₂ := (Classical.choose_spec (hex v₂) hv₂).2
    have hv₂_in : v₂ ∈ insert v₁ X := h₁.1 (heq ▸ h₂.2)
    rcases Finset.mem_insert.mp hv₂_in with rfl | hv₂X
    · rfl
    · exact absurd hv₂X (Finset.mem_sdiff.mp hv₂).2

/-- Probabilistic alteration bound (`\Pr(|X| ≥ 4 n^2 p / 5) ≥ 4 / 5`, lines 1783–1796): under the
uniform `p`-Bernoulli measure on `↥(gridFinset n)`, with probability at least `4 / 5`,
`maxCollinearFreeSubset s M (gridSampleFinset n S)` has at least `4 * n^2 * p / 5` elements. -/
theorem prob_maxCollinearFreeSubset_large {s M : ℕ} (hs : 2 ≤ s)
    (hM_lo : (10 * s) ^ ((10 * s) ^ 2 - 1) ≤ M)
    (p : unitInterval) (hp : IsEpsNetProb s M (p : ℝ)) :
    (4 / 5 : ℝ) ≤
      (setBer((Set.univ : Set ↥(gridFinset (10 * s * M))), p)).real
        {S : Set ↥(gridFinset (10 * s * M)) |
          4 * ((10 * s * M : ℕ) : ℝ) ^ 2 * (p : ℝ) / 5 ≤
            ((maxCollinearFreeSubset s M (gridSampleFinset (10 * s * M) S)).card : ℝ)} := by
  let m : ℕ := 10 * s
  let n : ℕ := m * M
  let P_grid := ↥(gridFinset n)
  let μ := setBer((Set.univ : Set P_grid), p)
  obtain ⟨hp_pos, _, hnp⟩ := epsNetProb_bounds hs hM_lo hp
  rw [isEpsNetProb_def] at hp
  obtain ⟨_, hp_hi⟩ := hp
  have hn20k : 20000 ≤ n := epsNet_n_ge_twenty_thousand hs hM_lo
  have hM1 : 1 ≤ M := by
    by_contra h0
    have hM0 : M = 0 := by omega
    have : 20000 ≤ m * M := hn20k
    rw [hM0, mul_zero] at this
    omega
  have hm20_r : (20 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 20 ≤ m)
  have hm_rpos : (0 : ℝ) < (m : ℝ) := by positivity
  have hn_rpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  -- 1. Markov bound on `Z(S) = #{e ∈ gridCollinearSubsets (s + 1) s M | e ⊆ R(S)}`.
  let edgesS1 := gridCollinearSubsets (s + 1) s M
  let Z : Set P_grid → ℝ := fun S ↦
    ∑ e ∈ edgesS1, ({T : Set P_grid | (e : Set P_grid) ⊆ T}).indicator (fun _ ↦ (1 : ℝ)) S
  have hZ_eq : ∀ S : Set P_grid,
      Z S = ((edgesS1.filter (· ⊆ gridSampleFinset n S)).card : ℝ) := fun S ↦ by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    have hsub_iff : (e : Set P_grid) ⊆ S ↔ e ⊆ gridSampleFinset n S := by
      rw [Set.subset_def, Finset.subset_iff]
      exact forall₂_congr fun x _ ↦ mem_gridSampleFinset_iff.symm
    by_cases h : (e : Set P_grid) ⊆ S
    · have h' : e ⊆ gridSampleFinset n S := hsub_iff.mp h
      simp [h, h']
    · have h' : ¬ e ⊆ gridSampleFinset n S := fun hc ↦ h (hsub_iff.mpr hc)
      simp [h, h']
  have hZ_int : Integrable Z μ :=
    integrable_finsetSum edgesS1 fun e _ ↦
      (integrable_const (1 : ℝ)).indicator (measurableSet_subset_finset e)
  have hZ_nn : ∀ S : Set P_grid, 0 ≤ Z S := fun S ↦ by
    rw [hZ_eq]; exact Nat.cast_nonneg _
  have hZ_exp : ∫ S, Z S ∂μ = (edgesS1.card : ℝ) * (p : ℝ) ^ (s + 1) := by
    dsimp only [Z]
    rw [integral_finsetSum edgesS1 fun e _ ↦
      (integrable_const (1 : ℝ)).indicator (measurableSet_subset_finset e)]
    have hterm : ∀ e ∈ edgesS1,
        ∫ S, ({T : Set P_grid | (e : Set P_grid) ⊆ T}).indicator (fun _ ↦ (1 : ℝ)) S ∂μ =
          (p : ℝ) ^ (s + 1) := fun e he ↦ by
      rw [integral_indicator_const (1 : ℝ) (measurableSet_subset_finset e), smul_eq_mul, mul_one,
        setBernoulli_real_subset_finset p (Set.subset_univ _),
        (mem_gridCollinearSubsets_iff.mp he).1]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  have hZ_exp_le : ∫ S, Z S ∂μ ≤ (n : ℝ) ^ 2 * (p : ℝ) / (10 * (m : ℝ)) := by
    rw [hZ_exp]
    have hcard_edges : edgesS1.card = (gridLineFamily n m M).card * m.choose (s + 1) :=
      card_gridCollinearSubsets hM1 (by omega)
    obtain ⟨_, _, hc3, hc4⟩ := gridLineFamily_card_bounds (by omega : 1 ≤ s) hM_lo
    have hL_hi : ((gridLineFamily n m M).card : ℝ) ≤ (n : ℝ) ^ 3 / (10 * (m : ℝ) ^ 2) :=
      hc3.trans hc4
    have hchoose_pow : (m.choose (s + 1) : ℝ) ≤ (m : ℝ) ^ (s + 1) := by
      have hnat : m.choose (s + 1) ≤ m ^ (s + 1) := by
        calc m.choose (s + 1)
            ≤ (s + 1).factorial * m.choose (s + 1) :=
              Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)
          _ = m.descFactorial (s + 1) := (Nat.descFactorial_eq_factorial_mul_choose m (s + 1)).symm
          _ ≤ m ^ (s + 1) := Nat.descFactorial_le_pow m (s + 1)
      exact_mod_cast hnat
    have hmp_le : (m : ℝ) * (p : ℝ) ≤ (n : ℝ) ^ (-(1 / (s : ℝ))) := by
      calc (m : ℝ) * (p : ℝ)
          ≤ (m : ℝ) * ((m : ℝ)⁻¹ * (n : ℝ) ^ (-(1 / (s : ℝ)))) :=
            mul_le_mul_of_nonneg_left hp_hi hm_rpos.le
        _ = (n : ℝ) ^ (-(1 / (s : ℝ))) := by field_simp [hm_rpos.ne']
    have hrpow_s : ((n : ℝ) ^ (-(1 / (s : ℝ)))) ^ s = (n : ℝ)⁻¹ := by
      have hs_pos : (0 : ℝ) < (s : ℝ) := by positivity
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_rpos.le,
        show -(1 / (s : ℝ)) * (s : ℝ) = -1 by field_simp [hs_pos.ne'],
        Real.rpow_neg_one]
    have hmps : ((m : ℝ) * (p : ℝ)) ^ s ≤ (n : ℝ)⁻¹ := by
      calc ((m : ℝ) * (p : ℝ)) ^ s ≤ ((n : ℝ) ^ (-(1 / (s : ℝ)))) ^ s :=
            pow_le_pow_left₀ (by positivity) hmp_le s
        _ = (n : ℝ)⁻¹ := hrpow_s
    rw [hcard_edges, Nat.cast_mul]
    calc ((gridLineFamily n m M).card : ℝ) * (m.choose (s + 1) : ℝ) * (p : ℝ) ^ (s + 1)
        ≤ ((n : ℝ) ^ 3 / (10 * (m : ℝ) ^ 2)) * (m : ℝ) ^ (s + 1) * (p : ℝ) ^ (s + 1) := by
          gcongr
      _ = ((n : ℝ) ^ 3 / (10 * (m : ℝ) ^ 2)) *
            (((m : ℝ) * (p : ℝ)) ^ s * ((m : ℝ) * (p : ℝ))) := by
          rw [mul_assoc _ ((m : ℝ) ^ (s + 1)), ← mul_pow, pow_succ ((m : ℝ) * (p : ℝ)) s]
      _ ≤ ((n : ℝ) ^ 3 / (10 * (m : ℝ) ^ 2)) * ((n : ℝ)⁻¹ * ((m : ℝ) * (p : ℝ))) := by
          gcongr
      _ = (n : ℝ) ^ 2 * (p : ℝ) / (10 * (m : ℝ)) := by
          field_simp [hn_rpos.ne', hm_rpos.ne']
  let badDiff : Set (Set P_grid) :=
    {S : Set P_grid | (n : ℝ) ^ 2 * (p : ℝ) / 10 ≤
      (((gridSampleFinset n S \ maxCollinearFreeSubset s M (gridSampleFinset n S)).card : ℕ) : ℝ)}
  have hbadDiff_le : μ.real badDiff ≤ 1 / 10 := by
    have hsub : badDiff ⊆ {S : Set P_grid | (n : ℝ) ^ 2 * (p : ℝ) / 10 ≤ Z S} := by
      intro S hS
      simp only [badDiff, Set.mem_ofPred_eq] at hS ⊢
      rw [hZ_eq]
      have hdet : (((gridSampleFinset n S \
          maxCollinearFreeSubset s M (gridSampleFinset n S)).card : ℕ) : ℝ) ≤
          ((edgesS1.filter (· ⊆ gridSampleFinset n S)).card : ℝ) := by
        exact_mod_cast card_sdiff_maxCollinearFreeSubset_le s M (gridSampleFinset n S)
      exact hS.trans hdet
    have ht_pos : 0 < (n : ℝ) ^ 2 * (p : ℝ) / 10 := by positivity
    calc μ.real badDiff
        ≤ μ.real {S : Set P_grid | (n : ℝ) ^ 2 * (p : ℝ) / 10 ≤ Z S} := measureReal_mono hsub
      _ ≤ (∫ S, Z S ∂μ) / ((n : ℝ) ^ 2 * (p : ℝ) / 10) :=
          markov_ge_le hZ_int (ae_of_all _ hZ_nn) ht_pos
      _ ≤ ((n : ℝ) ^ 2 * (p : ℝ) / (10 * (m : ℝ))) /
            ((n : ℝ) ^ 2 * (p : ℝ) / 10) := by gcongr
      _ = 1 / (m : ℝ) := by field_simp [hn_rpos.ne', hp_pos.ne', hm_rpos.ne']
      _ ≤ 1 / 20 := one_div_le_one_div_of_le (by norm_num) hm20_r
      _ ≤ 1 / 10 := by norm_num
  -- 2. Binomial lower tail on `|R(S)|`.
  let badSample : Set (Set P_grid) :=
    {S : Set P_grid |
      ((by classical exact #((Finset.univ : Finset P_grid).filter (· ∈ S)) : ℕ) : ℝ) ≤
        (1 - (1 / 10 : ℝ)) * (#(Finset.univ : Finset P_grid) : ℝ) * (p : ℝ)}
  have hbadSample_le : μ.real badSample ≤ 1 / 10 := by
    have htail := setBernoulli_card_filter_lower_tail (u := (Set.univ : Set P_grid)) p
      (T := (Finset.univ : Finset P_grid)) (Set.subset_univ _) (by norm_num : (0 : ℝ) ≤ 1 / 10)
    have hcard_univ : (#(Finset.univ : Finset P_grid) : ℝ) = (n : ℝ) ^ 2 := by
      rw [Finset.card_univ, card_coe_gridFinset, Nat.cast_pow]
    have hnp_ge : (20000 : ℝ) ≤ (n : ℝ) ^ 2 * (p : ℝ) := by
      have hm1 : (1 : ℝ) ≤ (m : ℝ) ^ 10 := one_le_pow₀ (by linarith)
      have hn20k_r : (20000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn20k
      rw [epsNetConstK_def] at hnp
      have hn_eq : ((10 * s * M : ℕ) : ℝ) = (n : ℝ) := rfl
      have hm_eq : ((10 * s : ℕ) : ℝ) = (m : ℝ) := rfl
      rw [hn_eq, hm_eq] at hnp
      nlinarith
    have hexp_le4 : Real.exp (-((1 / 10 : ℝ) ^ 2 * (#(Finset.univ : Finset P_grid) : ℝ) *
        (p : ℝ)) / 2) ≤ Real.exp (-4) := by
      rw [hcard_univ]
      exact Real.exp_le_exp.mpr (by linarith)
    have hexp4_le : Real.exp (-4) ≤ 1 / 10 := by
      have hpow : Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
      have h16 : (16 : ℝ) ≤ Real.exp 4 := by
        rw [hpow]
        calc (16 : ℝ) = 2 ^ 4 := by norm_num
          _ ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ zero_le_two two_le_exp_one 4
      rw [Real.exp_neg, inv_eq_one_div]
      exact (one_div_le_one_div_of_le (by norm_num) h16).trans (by norm_num)
    exact htail.trans (hexp_le4.trans hexp4_le)
  -- 3. Union bound to get `Pr(|X(S)| ≥ 4 n^2 p / 5) ≥ 4 / 5`.
  let goodX : Set (Set P_grid) :=
    {S : Set P_grid | 4 * (n : ℝ) ^ 2 * (p : ℝ) / 5 ≤
      ((maxCollinearFreeSubset s M (gridSampleFinset n S)).card : ℝ)}
  have hcompl_sub : goodXᶜ ⊆ badSample ∪ badDiff := by
    intro S hS
    simp only [goodX, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hS
    by_contra hnot
    rw [Set.mem_union, not_or] at hnot
    obtain ⟨hS_good, hD_good⟩ := hnot
    simp only [badSample, badDiff, Set.mem_ofPred_eq, not_le] at hS_good hD_good
    have hcard_univ : (#(Finset.univ : Finset P_grid) : ℝ) = (n : ℝ) ^ 2 := by
      rw [Finset.card_univ, card_coe_gridFinset, Nat.cast_pow]
    rw [hcard_univ] at hS_good
    have hfilt_eq : (by classical exact #((Finset.univ : Finset P_grid).filter (· ∈ S))) =
        (gridSampleFinset n S).card := by
      refine congrArg Finset.card ?_
      ext x
      rw [mem_gridSampleFinset_iff]
      simp only [@Finset.mem_filter _ _ _ _ _, Finset.mem_univ, true_and]
    rw [hfilt_eq] at hS_good
    have hpart : (maxCollinearFreeSubset s M (gridSampleFinset n S)).card +
        (gridSampleFinset n S \ maxCollinearFreeSubset s M (gridSampleFinset n S)).card =
        (gridSampleFinset n S).card := by
      rw [add_comm]
      exact Finset.card_sdiff_add_card_eq_card (maxCollinearFreeSubset_subset s M _)
    have hpart_r : ((maxCollinearFreeSubset s M (gridSampleFinset n S)).card : ℝ) +
        ((gridSampleFinset n S \ maxCollinearFreeSubset s M (gridSampleFinset n S)).card : ℝ) =
        ((gridSampleFinset n S).card : ℝ) := by exact_mod_cast hpart
    linarith
  have hbad_le : μ.real goodXᶜ ≤ 1 / 5 := by
    calc μ.real goodXᶜ ≤ μ.real (badSample ∪ badDiff) := measureReal_mono hcompl_sub
      _ ≤ μ.real badSample + μ.real badDiff := measureReal_union_le _ _
      _ ≤ 1 / 10 + 1 / 10 := add_le_add hbadSample_le hbadDiff_le
      _ = 1 / 5 := by norm_num
  have hsum1 : μ.real goodX + μ.real goodXᶜ = 1 := by
    rw [measureReal_add_measureReal_compl (measurableSet_set_of_finite goodX)]
    simp [measureReal_def]
  linarith

end RandomGridAlteration

/-! ### 4. Main `ε`-Net Lower Bound (Theorem 1.3) and Non-Vacuity -/

section MainTheorem

/-- **Main lower bound on `ε`-nets for planar straight lines**: for every `ε₀ > 0`, there exist
`ε ∈ (0, ε₀)` and a nonempty finite point set `X` in `EuclideanSpace ℝ (Fin 2)` such that every
`ε`-net `N` for the straight-line range space `lineRangeSpace X` has size at least
`1 / (80 * ε) * √(log(1 / ε) / log(log(1 / ε)))`. -/
theorem thm_eps_nets {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ (ε : ℝ) (X : Finset (EuclideanSpace ℝ (Fin 2))),
      0 < ε ∧ ε < ε₀ ∧ X.Nonempty ∧
      ∀ N : Finset (EuclideanSpace ℝ (Fin 2)),
        IsEpsNet X (lineRangeSpace X) ε N →
        1 / (80 * ε) *
          Real.sqrt (Real.log (1 / ε) / Real.log (Real.log (1 / ε))) ≤ (N.card : ℝ) := by
  -- Choose `s ≥ 2` large enough so `1 / n < ε₀`.
  let s : ℕ := max 2 (Nat.ceil (1 / ε₀) + 1)
  have hs2 : 2 ≤ s := le_max_left _ _
  have hs_gt : 1 / ε₀ < (s : ℝ) := by
    have h1 : Nat.ceil (1 / ε₀) + 1 ≤ s := le_max_right _ _
    have h2 : (Nat.ceil (1 / ε₀) : ℝ) + 1 ≤ (s : ℝ) := by exact_mod_cast h1
    linarith [Nat.le_ceil (1 / ε₀)]
  obtain ⟨M, hMp, hM_lo, hM_hi⟩ := exists_epsNet_prime (by omega : 1 ≤ s)
  let m : ℕ := 10 * s
  let n : ℕ := m * M
  let P_grid := ↥(gridFinset n)
  have hp_adm : IsEpsNetProb s M (epsNetCanonicalProb s M) :=
    isEpsNetProb_canonical hs2 hM_lo hM_hi
  obtain ⟨hp_pos, hp_lt1, hnp⟩ := epsNetProb_bounds hs2 hM_lo hp_adm
  let p_ui : unitInterval := ⟨epsNetCanonicalProb s M, ⟨hp_pos.le, hp_lt1.le⟩⟩
  have hp_ui_adm : IsEpsNetProb s M (p_ui : ℝ) := hp_adm
  -- Combine `prob_maxCollinearFreeSubset_large` (`≥ 4 / 5`) and `claim_eps_net_containers`.
  let μ := setBer((Set.univ : Set P_grid), p_ui)
  let E₁ : Set (Set P_grid) :=
    {S : Set P_grid | 4 * (n : ℝ) ^ 2 * (p_ui : ℝ) / 5 ≤
      ((maxCollinearFreeSubset s M (gridSampleFinset n S)).card : ℝ)}
  let E₂ : Set (Set P_grid) :=
    {S : Set P_grid | ∀ I ⊆ gridSampleFinset n S,
      3 * (n : ℝ) ^ 2 * (p_ui : ℝ) / 5 ≤ (I.card : ℝ) →
      ∃ e ∈ gridCollinearSubsets s s M, e ⊆ I}
  have hE₁ : (4 / 5 : ℝ) ≤ μ.real E₁ := prob_maxCollinearFreeSubset_large hs2 hM_lo p_ui hp_ui_adm
  have hE₂ : (1 / 2 : ℝ) ≤ μ.real E₂ := claim_eps_net_containers hs2 hM_lo p_ui hp_ui_adm
  have hinter_ne : (E₁ ∩ E₂).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hadd := measureReal_union_add_inter₀ (μ := μ) (s := E₁)
      (measurableSet_set_of_finite E₂).nullMeasurableSet
    rw [hemp, measureReal_empty, add_zero] at hadd
    have hunion_le1 : μ.real (E₁ ∪ E₂) ≤ 1 := by
      calc μ.real (E₁ ∪ E₂) ≤ μ.real Set.univ := measureReal_mono (Set.subset_univ _)
        _ = 1 := by simp [measureReal_def]
    linarith
  obtain ⟨S₀, hS₀₁, hS₀₂⟩ := hinter_ne
  let X_grid : Finset P_grid := maxCollinearFreeSubset s M (gridSampleFinset n S₀)
  have hX_grid_card_lo : 4 * (n : ℝ) ^ 2 * (p_ui : ℝ) / 5 ≤ (X_grid.card : ℝ) := hS₀₁
  have hX_grid_free : ∀ e ∈ gridCollinearSubsets (s + 1) s M, ¬ e ⊆ X_grid :=
    maxCollinearFreeSubset_free s M _
  have hX_grid_dense : ∀ I ⊆ X_grid,
      3 * (n : ℝ) ^ 2 * (p_ui : ℝ) / 5 ≤ (I.card : ℝ) →
      ∃ e ∈ gridCollinearSubsets s s M, e ⊆ I :=
    fun I hIX hIcard ↦ hS₀₂ I (hIX.trans (maxCollinearFreeSubset_subset s M _)) hIcard
  -- Map `X_grid` injectively to `EuclideanSpace ℝ (Fin 2)`.
  let emb : P_grid → EuclideanSpace ℝ (Fin 2) := fun q ↦ gridPt q.1
  have hemb_inj : Function.Injective emb := gridPt_injective.comp Subtype.val_injective
  let X : Finset (EuclideanSpace ℝ (Fin 2)) := X_grid.image emb
  have hX_card_eq : X.card = X_grid.card := Finset.card_image_of_injective X_grid hemb_inj
  have hn20k : 20000 ≤ n := epsNet_n_ge_twenty_thousand hs2 hM_lo
  have hn_rpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hs_rpos : (0 : ℝ) < (s : ℝ) := by positivity
  have hX_gt_sn : (s : ℝ) * (n : ℝ) < (X.card : ℝ) := by
    rw [hX_card_eq]
    have hm_ge_20 : (20 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 20 ≤ m)
    have hm10_ge_s : (s : ℝ) ≤ (m : ℝ) ^ 10 := by
      calc (s : ℝ) ≤ (m : ℝ) ^ 1 := by rw [pow_one]; dsimp only [m]; push_cast; linarith
        _ ≤ (m : ℝ) ^ 10 := pow_le_pow_right₀ (by linarith) (by decide)
    have hnp_gt : 2 * (s : ℝ) * (n : ℝ) < 4 * (n : ℝ) ^ 2 * (p_ui : ℝ) / 5 := by
      have hnp' : epsNetConstK * (m : ℝ) ^ 10 * (n : ℝ) ≤ (n : ℝ) ^ 2 * (p_ui : ℝ) := hnp
      rw [epsNetConstK_def] at hnp'
      have h1 : (10 : ℝ) ^ 14 * ((s : ℝ) * (n : ℝ)) ≤
          (10 : ℝ) ^ 14 * ((m : ℝ) ^ 10 * (n : ℝ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm10_ge_s hn_rpos.le) (by norm_num)
      linarith [mul_pos hs_rpos hn_rpos]
    linarith [mul_pos hs_rpos hn_rpos]
  have hX_rpos : (0 : ℝ) < (X.card : ℝ) := (mul_pos hs_rpos hn_rpos).trans hX_gt_sn
  have hX_ne : X.Nonempty := Finset.card_pos.mp (by exact_mod_cast hX_rpos)
  let ε : ℝ := (s : ℝ) / (X.card : ℝ)
  have hε_pos : 0 < ε := div_pos hs_rpos hX_rpos
  have hε_lt_inv_n : ε < 1 / (n : ℝ) := by
    dsimp only [ε]
    rw [div_lt_div_iff₀ hX_rpos hn_rpos, one_mul]
    exact hX_gt_sn
  have hε_lt_ε₀ : ε < ε₀ := by
    have hn_ge_s : (s : ℝ) ≤ (n : ℝ) := by
      have hM1 : 1 ≤ M := hMp.pos
      have : s ≤ 10 * s * M := by nlinarith
      exact_mod_cast this
    have hinv_s : 1 / (n : ℝ) ≤ 1 / (s : ℝ) := one_div_le_one_div_of_le hs_rpos hn_ge_s
    have hs_lt_ε₀ : 1 / (s : ℝ) < ε₀ := (div_lt_iff₀ hs_rpos).mpr
      ((div_lt_iff₀ hε₀).mp hs_gt |> fun h ↦ by linarith)
    exact hε_lt_inv_n.trans (hinv_s.trans_lt hs_lt_ε₀)
  refine ⟨ε, X, hε_pos, hε_lt_ε₀, hX_ne, fun N hN ↦ ?_⟩
  rw [isEpsNet_iff] at hN
  obtain ⟨hNX, hN_hit⟩ := hN
  -- Let `I_grid = {q ∈ X_grid | emb q ∉ N}`.
  let I_grid : Finset P_grid := X_grid.filter (fun q ↦ emb q ∉ N)
  have hI_sub : I_grid ⊆ X_grid := Finset.filter_subset _ X_grid
  have hI_card : I_grid.card + N.card = X.card := by
    let hit_grid : Finset P_grid := X_grid.filter (fun q ↦ emb q ∈ N)
    have hhit_img : hit_grid.image emb = N := by
      ext z
      rw [Finset.mem_image]
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact (Finset.mem_filter.mp hq).2
      · intro hzN
        have hzX : z ∈ X := hNX hzN
        rw [Finset.mem_image] at hzX
        obtain ⟨q, hqX, rfl⟩ := hzX
        exact ⟨q, Finset.mem_filter.mpr ⟨hqX, hzN⟩, rfl⟩
    have hhit_card : hit_grid.card = N.card := by
      rw [← hhit_img]
      exact (Finset.card_image_of_injective hit_grid hemb_inj).symm
    have hI_sdiff : I_grid = X_grid \ hit_grid := by
      ext q
      simp only [I_grid, hit_grid, Finset.mem_filter, Finset.mem_sdiff]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun h ↦ h2 h.2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, fun h ↦ h2 ⟨h1, h⟩⟩⟩
    have hsum_filt : hit_grid.card + I_grid.card = X_grid.card := by
      rw [hI_sdiff, add_comm]
      exact Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
    rw [← hhit_card, add_comm, hsum_filt, hX_card_eq]
  have hI_avoid : ∀ e ∈ gridCollinearSubsets s s M, ¬ e ⊆ I_grid := by
    intro e he heI
    rw [mem_gridCollinearSubsets_iff] at he
    obtain ⟨he_card, ℓ, hℓ_mem, heℓ⟩ := he
    let L_X : Finset P_grid := (ℓ.subtype (· ∈ gridFinset n)) ∩ X_grid
    have he_sub_LX : e ⊆ L_X := fun q hq ↦
      Finset.mem_inter.mpr ⟨Finset.mem_subtype.mpr (heℓ q hq), hI_sub (heI hq)⟩
    have hLX_le_s : L_X.card ≤ s := by
      by_contra hgt
      push Not at hgt
      obtain ⟨e', he'_sub, he'_card⟩ := Finset.exists_subset_card_eq hgt
      have he'_mem : e' ∈ gridCollinearSubsets (s + 1) s M :=
        mem_gridCollinearSubsets_iff.mpr ⟨he'_card, ℓ, hℓ_mem, fun q hq ↦
          Finset.mem_subtype.mp (Finset.mem_inter.mp (he'_sub hq)).1⟩
      have he'_X : e' ⊆ X_grid := fun q hq ↦ (Finset.mem_inter.mp (he'_sub hq)).2
      exact hX_grid_free e' he'_mem he'_X
    have he_eq_LX : e = L_X := Finset.eq_of_subset_of_card_le he_sub_LX (by omega)
    let A : Finset (EuclideanSpace ℝ (Fin 2)) := L_X.image emb
    have hA_range : A ∈ lineRangeSpace X :=
      image_inter_gridLine_mem_lineRangeSpace (by omega : 1 ≤ s) hMp hM_lo X_grid hℓ_mem
    have hA_card : (A.card : ℝ) = ε * (X.card : ℝ) := by
      have hAc : A.card = s := by
        rw [Finset.card_image_of_injective L_X hemb_inj, ← he_eq_LX, he_card]
      rw [hAc]
      dsimp only [ε]
      field_simp [hX_rpos.ne']
    obtain ⟨z, hzN, hzA⟩ := hN_hit A hA_range hA_card.ge
    rw [Finset.mem_image] at hzA
    obtain ⟨q, hqLX, rfl⟩ := hzA
    rw [← he_eq_LX] at hqLX
    exact (Finset.mem_filter.mp (heI hqLX)).2 hzN
  have hI_lt : (I_grid.card : ℝ) < 3 * (n : ℝ) ^ 2 * (p_ui : ℝ) / 5 := by
    by_contra hge
    push Not at hge
    obtain ⟨e, he_mem, heI⟩ := hX_grid_dense I_grid hI_sub hge
    exact hI_avoid e he_mem heI
  have hN_ge_quarter : (s : ℝ) / (4 * ε) ≤ (N.card : ℝ) := by
    have hsum_r : (I_grid.card : ℝ) + (N.card : ℝ) = (X.card : ℝ) := by exact_mod_cast hI_card
    have hX_lo : 4 * (n : ℝ) ^ 2 * (p_ui : ℝ) / 5 ≤ (X.card : ℝ) := by
      rwa [hX_card_eq]
    have hN_ge : (X.card : ℝ) / 4 ≤ (N.card : ℝ) := by linarith
    have hs_eq : (s : ℝ) / (4 * ε) = (X.card : ℝ) / 4 := by
      dsimp only [ε]
      field_simp [hX_rpos.ne', hs_rpos.ne']
    rwa [hs_eq]
  -- Relate `1 / ε ∈ (n, n^2]` to `√(log n / log log n) ≤ m = 10 * s`.
  have hinv_gt_n : (n : ℝ) < 1 / ε := by
    rw [lt_one_div hn_rpos hε_pos]
    exact hε_lt_inv_n
  have hinv_le_n2 : 1 / ε ≤ (n : ℝ) ^ 2 := by
    have hX_le_n2 : X.card ≤ n ^ 2 := by
      rw [hX_card_eq, ← card_coe_gridFinset n]
      exact Finset.card_le_univ X_grid
    have hX_rle : (X.card : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hX_le_n2
    have hinv_eq : 1 / ε = (X.card : ℝ) / (s : ℝ) := by
      dsimp only [ε]; field_simp [hs_rpos.ne', hX_rpos.ne']
    rw [hinv_eq]
    calc (X.card : ℝ) / (s : ℝ) ≤ (X.card : ℝ) / 1 :=
          div_le_div_of_nonneg_left hX_rpos.le zero_lt_one (by exact_mod_cast (by omega : 1 ≤ s))
      _ ≤ (n : ℝ) ^ 2 := by linarith
  have hlogn_ge4 : 4 ≤ Real.log (n : ℝ) := epsNet_log_n_ge_four hs2 hM_lo
  have hlog_inv_hi : Real.log (1 / ε) ≤ 2 * Real.log (n : ℝ) := by
    have h := Real.log_le_log (one_div_pos.mpr hε_pos) hinv_le_n2
    rwa [Real.log_pow, Nat.cast_ofNat] at h
  have hlog_inv_lo : Real.log (n : ℝ) < Real.log (1 / ε) :=
    Real.log_lt_log hn_rpos hinv_gt_n
  have hloglog_n_pos : 0 < Real.log (Real.log (n : ℝ)) :=
    Real.log_pos (by linarith)
  have hloglog_lo : Real.log (Real.log (n : ℝ)) ≤ Real.log (Real.log (1 / ε)) :=
    Real.log_le_log (by linarith) hlog_inv_lo.le
  have hquot_le : Real.log (1 / ε) / Real.log (Real.log (1 / ε)) ≤
      4 * (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) := by
    calc Real.log (1 / ε) / Real.log (Real.log (1 / ε))
        ≤ (2 * Real.log (n : ℝ)) / Real.log (Real.log (n : ℝ)) :=
          div_le_div₀ (by linarith) hlog_inv_hi hloglog_n_pos hloglog_lo
      _ = 2 * (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) := by ring
      _ ≤ 4 * (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) := by
          have : 0 ≤ Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) :=
            div_nonneg (by linarith) hloglog_n_pos.le
          linarith
  have hsqrt_le_2m :
      Real.sqrt (Real.log (1 / ε) / Real.log (Real.log (1 / ε))) ≤ 2 * (m : ℝ) := by
    have hm_ge_sqrt := epsNet_m_ge_sqrt_log (m := m) (M := M) (by omega) hM_lo hM_hi
    calc Real.sqrt (Real.log (1 / ε) / Real.log (Real.log (1 / ε)))
        ≤ Real.sqrt (4 * (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)))) :=
          Real.sqrt_le_sqrt hquot_le
      _ = 2 * Real.sqrt (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) := by
          rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
            Real.sqrt_sq zero_le_two]
      _ ≤ 2 * (m : ℝ) := mul_le_mul_of_nonneg_left hm_ge_sqrt zero_le_two
  calc 1 / (80 * ε) * Real.sqrt (Real.log (1 / ε) / Real.log (Real.log (1 / ε)))
      ≤ 1 / (80 * ε) * (2 * (m : ℝ)) :=
        mul_le_mul_of_nonneg_left hsqrt_le_2m (by positivity)
    _ = (s : ℝ) / (4 * ε) := by
        have hm_eq : (m : ℝ) = 10 * (s : ℝ) := by dsimp only [m]; push_cast; ring
        rw [hm_eq]
        field_simp [hε_pos.ne']
        ring
    _ ≤ (N.card : ℝ) := hN_ge_quarter

/-- **Non-vacuity of `thm_eps_nets`**: for every `ε₀ > 0`, the planar point set `X` and parameter
`ε ∈ (0, ε₀)` supplied by `thm_eps_nets` admit a genuine `ε`-net (`X` itself satisfies
`IsEpsNet X (lineRangeSpace X) ε X`) witnessing the universal quantification over `N` with
`1 / (80 * ε) * √(log(1 / ε) / log(log(1 / ε))) ≤ X.card`. -/
theorem thm_eps_nets_nonvacuous {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ (ε : ℝ) (X : Finset (EuclideanSpace ℝ (Fin 2))),
      0 < ε ∧ ε < ε₀ ∧ X.Nonempty ∧
      IsEpsNet X (lineRangeSpace X) ε X ∧
      1 / (80 * ε) *
        Real.sqrt (Real.log (1 / ε) / Real.log (Real.log (1 / ε))) ≤ (X.card : ℝ) := by
  obtain ⟨ε, X, hε_pos, hε_lt, hX_ne, hbound⟩ := thm_eps_nets hε₀
  have hself : IsEpsNet X (lineRangeSpace X) ε X :=
    isEpsNet_self hX_ne (fun _ hA ↦ subset_of_mem_lineRangeSpace hA) hε_pos
  exact ⟨ε, X, hε_pos, hε_lt, hX_ne, hself, hbound X hself⟩

end MainTheorem

end Papers.arxiv_1910_09208
