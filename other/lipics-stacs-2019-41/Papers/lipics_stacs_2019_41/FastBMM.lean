module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stasys Jukna and Andrzej Lingas, "Lower Bounds
   for DeMorgan Circuits of Bounded Negation Width", lipics-stacs-2019-41, DOI:
   https://doi.org/10.4230/LIPIcs.STACS.2019.41. Original paper copyright (c) Stasys Jukna and
   Andrzej Lingas, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.lipics_stacs_2019_41.DeMorganAdapters
public import Papers.lipics_stacs_2019_41.CliqueSmallMod
import CslibFrontier.Computability.Circuit.Arithmetic.MatrixMultiplication.Exponent
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Round
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fast Boolean Matrix Multiplication and Triangle Upper Bounds (Claims A.3, A.4, Corollary 6.1)

This module proves:
1. `exists_fast_bmm_boolean`: `m × m` Boolean matrix multiplication has Boolean circuits of size
   `O(m ^ 2.4)` via `Cslib.Tensor.exists_rank_mm_lt_rpow` (`ω ≤ 9/4 < 2.3`) lifted to
   `Localization.Away (D : ℤ)`, mapped to `ZMod (D * m + 1)`, and simulated with
   `exists_boolean_nonzero_of_arith_zmod`.
2. **Claim A.3 (`claim_a_3`)**: `BMM(n)` has a multi-output DeMorgan circuit of negation width at
   most `⌊n ^ (2 * ε)⌋` and size `O(n ^ (3 - ε / 2))` for every `0 < ε ≤ 1` and `n ≥ 1`.
3. **Claim A.4 (`claim_a_4`)**: `CLIQUE(n, 3)` has a DeMorgan circuit of negation width at most
   `⌊n ^ (2 * ε)⌋` and size `O(n ^ (3 - ε / 2))`.
4. **Corollary 6.1 (`corollary_6_1`)**: full two-sided statement combining `claim_a_4` with
   `corollary_6_1_lower`.
-/

public section

namespace Papers.lipics_stacs_2019_41

open Cslib Cslib.Circuits Cslib.BitString.Graph Cslib.Circuits.Clique
open Cslib.Circuits.Monotone Finset

/-! ### Part 1: Fast Boolean Matrix Multiplication (`O(m ^ 2.4)`) from `ω ≤ 9/4` -/

section FastSmallBMM

open Cslib.Circuits.Arithmetic.MatrixMultiplication Cslib.Tensor

/-- Boolean matrix multiplication `BMM(n)` on two `n × n` Boolean matrices packed row-major. -/
@[expose] def bmm (n : ℕ) : BitString (n * n + n * n) → BitString (n * n) :=
  fun x t =>
    let ij := finProdFinEquiv.symm t
    decide (∃ k : Fin n,
      x (Fin.castAdd (n * n) (finProdFinEquiv (ij.1, k))) = true ∧
      x (Fin.natAdd (n * n) (finProdFinEquiv (k, ij.2))) = true)

/-- The `t`-th output Boolean function of `BMM(n)`. -/
@[expose] def bmmCoord (n : ℕ) (t : Fin (n * n)) : BooleanFunction (n * n + n * n) :=
  fun x => bmm n x t

theorem monotone_bmmCoord (n : ℕ) (t : Fin (n * n)) : Monotone (bmmCoord n t) := by
  intro x y hxy
  simp only [bmmCoord, bmm, Bool.le_iff_imp, decide_eq_true_eq]
  rintro ⟨k, h1, h2⟩
  exact ⟨k, Bool.eq_true_of_true_le (h1 ▸ hxy _), Bool.eq_true_of_true_le (h2 ▸ hxy _)⟩

private noncomputable def awayToRat {D : ℕ} (hD : 0 < D) : Localization.Away (D : ℤ) →+* ℚ :=
  IsLocalization.Away.lift (D : ℤ) (g := Int.castRingHom ℚ)
    (isUnit_iff_ne_zero.mpr (by rw [eq_intCast, Int.cast_natCast]; exact_mod_cast hD.ne'))

private theorem awayToRat_injective {D : ℕ} (hD : 0 < D) :
    Function.Injective (awayToRat hD) := by
  rw [injective_iff_map_eq_zero]
  intro r hr
  obtain ⟨⟨a, s⟩, hsurj⟩ := IsLocalization.surj (Submonoid.powers (D : ℤ)) r
  have hmap := congrArg (awayToRat hD) hsurj
  rw [map_mul, hr, zero_mul] at hmap
  have ha0 : (a : ℚ) = 0 := by
    simpa [awayToRat, IsLocalization.Away.lift_eq] using hmap.symm
  have haZ : a = 0 := by exact_mod_cast ha0
  rw [haZ, map_zero] at hsurj
  have hs_unit : IsUnit (algebraMap ℤ (Localization.Away (D : ℤ)) s.1) :=
    IsLocalization.map_units (Localization.Away (D : ℤ)) s
  exact hs_unit.mul_left_eq_zero.mp hsurj

private theorem rat_lift_to_away {D : ℕ} (hD : 0 < D) (x : ℚ) (hden : x.den ∣ D) :
    ∃ r : Localization.Away (D : ℤ), awayToRat hD r = x := by
  obtain ⟨k, hk⟩ := hden
  let r : Localization.Away (D : ℤ) :=
    IsLocalization.mk' (Localization.Away (D : ℤ)) (x.num * (k : ℤ))
      ⟨(D : ℤ), Submonoid.mem_powers (D : ℤ)⟩
  refine ⟨r, ?_⟩
  have hDne : ((D : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  have hmk := IsLocalization.mk'_spec' (Localization.Away (D : ℤ)) (x.num * (k : ℤ))
    ⟨(D : ℤ), Submonoid.mem_powers (D : ℤ)⟩
  have hmap := congrArg (awayToRat hD) hmk
  have hlift : awayToRat hD r * ((D : ℤ) : ℚ) = ((x.num * (k : ℤ) : ℤ) : ℚ) := by
    simpa [r, map_mul, awayToRat, IsLocalization.Away.lift_eq, mul_comm] using hmap
  apply mul_right_cancel₀ hDne
  rw [hlift]
  have hx : x * (x.den : ℚ) = (x.num : ℚ) := Rat.mul_den_eq_num x
  have hDcast : ((D : ℤ) : ℚ) = (x.den : ℚ) * (k : ℚ) := by exact_mod_cast hk
  push_cast
  calc (x.num : ℚ) * (k : ℚ) = (x * (x.den : ℚ)) * (k : ℚ) := by rw [hx]
    _ = x * ((x.den : ℚ) * (k : ℚ)) := by ring
    _ = x * ((D : ℤ) : ℚ) := by rw [← hDcast]

/-- Fast Boolean circuit for `m × m` Boolean matrix multiplication of size `O(m ^ 2.4)`. -/
theorem exists_fast_bmm_boolean :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ m : ℕ, 1 ≤ m →
      ∃ B : Circuit Boolean.signature (m * m + m * m) (m * m),
        (B.size : ℝ) ≤ c₀ * (m : ℝ) ^ ((24 : ℝ) / 10) ∧
        ∀ x, B.eval Boolean.interpretation x = bmm m x := by
  classical
  obtain ⟨v, r, hv, hrv, hrankQ⟩ := exists_rank_mm_lt_rpow (K := ℚ) (τ := (23 : ℝ) / 10)
    (by norm_num)
  obtain ⟨α, β, γ, hQeq⟩ := hrankQ
  let Dα : ℕ := ∏ p : Fin r × (Fin v × Fin v), (α p.1 p.2).den
  let Dβ : ℕ := ∏ p : Fin r × (Fin v × Fin v), (β p.1 p.2).den
  let Dγ : ℕ := ∏ p : Fin v × Fin v × Fin r, (γ (p.1, p.2.1) p.2.2).den
  let D : ℕ := Dα * Dβ * Dγ
  have hDpos : 0 < D := by
    refine Nat.mul_pos (Nat.mul_pos ?_ ?_) ?_ <;>
      exact Finset.prod_pos fun _ _ => Rat.den_pos _
  let R := Localization.Away (D : ℤ)
  have hα_lift : ∀ p : Fin r × (Fin v × Fin v),
      ∃ a : R, awayToRat hDpos a = α p.1 p.2 := fun p => by
    have h1 : (α p.1 p.2).den ∣ Dα :=
      Finset.dvd_prod_of_mem (fun q : Fin r × (Fin v × Fin v) => (α q.1 q.2).den)
        (Finset.mem_univ p)
    exact rat_lift_to_away hDpos (α p.1 p.2) (h1.trans (dvd_mul_of_dvd_left (dvd_mul_right _ _) _))
  have hβ_lift : ∀ p : Fin r × (Fin v × Fin v),
      ∃ b : R, awayToRat hDpos b = β p.1 p.2 := fun p => by
    have h1 : (β p.1 p.2).den ∣ Dβ :=
      Finset.dvd_prod_of_mem (fun q : Fin r × (Fin v × Fin v) => (β q.1 q.2).den)
        (Finset.mem_univ p)
    exact rat_lift_to_away hDpos (β p.1 p.2) (h1.trans (dvd_mul_of_dvd_left (dvd_mul_left _ _) _))
  have hγ_lift : ∀ p : Fin v × Fin v × Fin r,
      ∃ c : R, awayToRat hDpos c = γ (p.1, p.2.1) p.2.2 := fun p => by
    have h1 : (γ (p.1, p.2.1) p.2.2).den ∣ Dγ :=
      Finset.dvd_prod_of_mem (fun q : Fin v × Fin v × Fin r => (γ (q.1, q.2.1) q.2.2).den)
        (Finset.mem_univ p)
    exact rat_lift_to_away hDpos (γ (p.1, p.2.1) p.2.2) (h1.trans (dvd_mul_left _ _))
  let αR : Matrix (Fin r) (Fin v × Fin v) R := fun k ij => (hα_lift (k, ij)).choose
  let βR : Matrix (Fin r) (Fin v × Fin v) R := fun k ij => (hβ_lift (k, ij)).choose
  let γR : Matrix (Fin v × Fin v) (Fin r) R := fun ij k => (hγ_lift (ij.1, ij.2, k)).choose
  have hrankR : Rank r (mm v v v : Tensor R _ _ _) := by
    refine ⟨αR, βR, γR, ?_⟩
    funext x y z
    apply awayToRat_injective hDpos
    rw [restrict_unit, map_sum]
    have hQ := congrFun (congrFun (congrFun hQeq x) y) z
    rw [restrict_unit] at hQ
    have hlhs : awayToRat hDpos ((mm v v v : Tensor R _ _ _) x y z) =
        (mm v v v : Tensor ℚ _ _ _) x y z := by
      simp only [mm]
      split_ifs <;> simp
    rw [hlhs, ← hQ]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only [αR, βR, γR]
    rw [map_mul, map_mul, (hα_lift (k, x)).choose_spec, (hβ_lift (k, y)).choose_spec,
      (hγ_lift (z.1, z.2, k)).choose_spec]
  have hadm : AdmissibleExponent R ((23 : ℝ) / 10) :=
    admissibleExponent_of_rank hv hrankR hrv.le (by norm_num)
  obtain ⟨c₁, hc₁, hC_arith⟩ := hadm ((1 : ℝ) / 20) (by norm_num)
  have hlog_bound : ∃ c₂ : ℝ, 0 < c₂ ∧ ∀ m : ℕ, 1 ≤ m →
      ((zmodGateCost (Nat.clog 2 (D * m + 1)) : ℕ) : ℝ) ≤ c₂ * (m : ℝ) ^ ((1 : ℝ) / 20) ∧
      ((Nat.clog 2 (D * m + 1) + 1 : ℕ) : ℝ) ≤ c₂ * (m : ℝ) ^ ((1 : ℝ) / 20) := by
    let A : ℝ := 4 + Real.log ((D : ℝ) + 1) / Real.log 2 + 40 / Real.log 2
    have hApos : 0 < A := by
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hlogD : 0 ≤ Real.log ((D : ℝ) + 1) :=
        Real.log_nonneg (by linarith [show (0 : ℝ) ≤ D by positivity])
      positivity
    refine ⟨300 * (A + 1) ^ 2, by positivity, fun m hm => ?_⟩
    have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hmpos : (0 : ℝ) < m := by positivity
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hclog_le : ((Nat.clog 2 (D * m + 1) : ℕ) : ℝ) ≤
        Real.log ((D * m + 1 : ℕ) : ℝ) / Real.log 2 + 1 := by
      by_cases h1 : Nat.clog 2 (D * m + 1) = 0
      · rw [h1]; simp only [Nat.cast_zero]
        have : 0 ≤ Real.log ((D * m + 1 : ℕ) : ℝ) :=
          Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ D * m + 1))
        positivity
      · have hDm_pos : 1 ≤ D * m := Nat.mul_pos hDpos hm
        have hpow : 2 ^ (Nat.clog 2 (D * m + 1) - 1) < D * m + 1 :=
          Nat.pow_pred_clog_lt_self 2 (by omega : 1 < D * m + 1)
        have hpowR : (2 : ℝ) ^ (Nat.clog 2 (D * m + 1) - 1) < ((D * m + 1 : ℕ) : ℝ) := by
          exact_mod_cast hpow
        have hlog_lt := Real.log_lt_log (by positivity) hpowR
        rw [Real.log_pow] at hlog_lt
        have hdiv : ((Nat.clog 2 (D * m + 1) - 1 : ℕ) : ℝ) <
            Real.log ((D * m + 1 : ℕ) : ℝ) / Real.log 2 :=
          (lt_div_iff₀ hlog2).mpr hlog_lt
        have hcast : ((Nat.clog 2 (D * m + 1) - 1 : ℕ) : ℝ) =
            ((Nat.clog 2 (D * m + 1) : ℕ) : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega)]; simp
        linarith
    have hlog_m : Real.log (m : ℝ) ≤ 40 * (m : ℝ) ^ ((1 : ℝ) / 40) := by
      have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hmpos ((1 : ℝ) / 40))
      rw [Real.log_rpow hmpos] at h
      linarith
    have hDm : ((D * m + 1 : ℕ) : ℝ) ≤ ((D : ℝ) + 1) * (m : ℝ) := by
      push_cast; nlinarith
    have hlog_Dm : Real.log ((D * m + 1 : ℕ) : ℝ) ≤
        Real.log ((D : ℝ) + 1) + Real.log (m : ℝ) := by
      rw [← Real.log_mul (by positivity) hmpos.ne']
      exact Real.log_le_log (by positivity) hDm
    have hm40 : (1 : ℝ) ≤ (m : ℝ) ^ ((1 : ℝ) / 40) := Real.one_le_rpow hmR (by norm_num)
    have hm20 : (m : ℝ) ^ ((1 : ℝ) / 40) * (m : ℝ) ^ ((1 : ℝ) / 40) = (m : ℝ) ^ ((1 : ℝ) / 20) := by
      rw [← Real.rpow_add hmpos]; norm_num
    have hclog1 : ((Nat.clog 2 (D * m + 1) + 1 : ℕ) : ℝ) ≤ A * (m : ℝ) ^ ((1 : ℝ) / 40) := by
      have hstep : ((Nat.clog 2 (D * m + 1) + 1 : ℕ) : ℝ) ≤
          (Real.log ((D : ℝ) + 1) + 40 * (m : ℝ) ^ ((1 : ℝ) / 40)) / Real.log 2 + 2 := by
        have hdiv : Real.log ((D * m + 1 : ℕ) : ℝ) / Real.log 2 ≤
            (Real.log ((D : ℝ) + 1) + 40 * (m : ℝ) ^ ((1 : ℝ) / 40)) / Real.log 2 :=
          div_le_div_of_nonneg_right (by linarith) hlog2.le
        push_cast; linarith
      have h1 : (Real.log ((D : ℝ) + 1) + 40 * (m : ℝ) ^ ((1 : ℝ) / 40)) / Real.log 2 + 2 =
          2 + Real.log ((D : ℝ) + 1) / Real.log 2 +
            (40 / Real.log 2) * (m : ℝ) ^ ((1 : ℝ) / 40) := by
        ring
      have hlogD : 0 ≤ Real.log ((D : ℝ) + 1) / Real.log 2 :=
        div_nonneg (Real.log_nonneg (by linarith [show (0 : ℝ) ≤ D by positivity])) hlog2.le
      nlinarith
    have hsq : (((Nat.clog 2 (D * m + 1) + 1 : ℕ) : ℝ)) ^ 2 ≤
        A ^ 2 * (m : ℝ) ^ ((1 : ℝ) / 20) := by
      calc (((Nat.clog 2 (D * m + 1) + 1 : ℕ) : ℝ)) ^ 2
          ≤ (A * (m : ℝ) ^ ((1 : ℝ) / 40)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hclog1 2
        _ = A ^ 2 * ((m : ℝ) ^ ((1 : ℝ) / 40) * (m : ℝ) ^ ((1 : ℝ) / 40)) := by ring
        _ = A ^ 2 * (m : ℝ) ^ ((1 : ℝ) / 20) := by rw [hm20]
    constructor
    · simp only [zmodGateCost_eq]
      push_cast at hsq ⊢
      have hm20_nn : (0 : ℝ) ≤ (m : ℝ) ^ ((1 : ℝ) / 20) := by positivity
      nlinarith
    · have h40_le_20 : (m : ℝ) ^ ((1 : ℝ) / 40) ≤ (m : ℝ) ^ ((1 : ℝ) / 20) :=
        Real.rpow_le_rpow_of_exponent_le hmR (by norm_num)
      nlinarith
  obtain ⟨c₂, hc₂, hcost⟩ := hlog_bound
  refine ⟨c₁ * c₂ + c₂ + 1, by positivity, fun m hm => ?_⟩
  obtain ⟨C, hC_mm, hC_size⟩ := hC_arith m hm
  let q : ℕ := D * m + 1
  have hq2 : 2 ≤ q := by
    have : 1 ≤ D * m := Nat.mul_pos hDpos hm
    omega
  have hcop : Nat.Coprime D q := by
    dsimp only [q]
    rw [Nat.coprime_mul_left_add_right]
    exact Nat.coprime_one_right D
  have hunit : IsUnit ((Int.castRingHom (ZMod q)) (D : ℤ)) := by
    rw [eq_intCast, Int.cast_natCast]
    exact (ZMod.isUnit_iff_coprime D q).mpr hcop
  let φ : R →+* ZMod q := IsLocalization.Away.lift (D : ℤ) hunit
  obtain ⟨B, hBsize, hBeval⟩ := exists_boolean_nonzero_of_arith_zmod hq2 φ C
  refine ⟨B, ?_, fun x => funext fun t => ?_⟩
  · have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hmpos : (0 : ℝ) < m := by positivity
    have h235 : (23 : ℝ) / 10 + (1 : ℝ) / 20 = (47 : ℝ) / 20 := by norm_num
    rw [h235] at hC_size
    have ⟨hc_gate, hc_out⟩ := hcost m hm
    have h1 : (C.size : ℝ) * ((zmodGateCost (Nat.clog 2 q) : ℕ) : ℝ) ≤
        (c₁ * c₂) * (m : ℝ) ^ ((24 : ℝ) / 10) := by
      calc (C.size : ℝ) * ((zmodGateCost (Nat.clog 2 q) : ℕ) : ℝ)
          ≤ (c₁ * (m : ℝ) ^ ((47 : ℝ) / 20)) * (c₂ * (m : ℝ) ^ ((1 : ℝ) / 20)) :=
            mul_le_mul hC_size hc_gate (by positivity) (by positivity)
        _ = (c₁ * c₂) * ((m : ℝ) ^ ((47 : ℝ) / 20) * (m : ℝ) ^ ((1 : ℝ) / 20)) := by ring
        _ = (c₁ * c₂) * (m : ℝ) ^ ((24 : ℝ) / 10) := by
            rw [← Real.rpow_add hmpos]; norm_num
    have h2 : ((m * m : ℕ) : ℝ) * ((Nat.clog 2 q + 1 : ℕ) : ℝ) ≤
        c₂ * (m : ℝ) ^ ((24 : ℝ) / 10) := by
      calc ((m * m : ℕ) : ℝ) * ((Nat.clog 2 q + 1 : ℕ) : ℝ)
          ≤ (m : ℝ) ^ (2 : ℝ) * (c₂ * (m : ℝ) ^ ((1 : ℝ) / 20)) := by
            rw [Real.rpow_two, sq, Nat.cast_mul]
            exact mul_le_mul_of_nonneg_left hc_out (by positivity)
        _ = c₂ * ((m : ℝ) ^ (2 : ℝ) * (m : ℝ) ^ ((1 : ℝ) / 20)) := by ring
        _ = c₂ * (m : ℝ) ^ ((41 : ℝ) / 20) := by
            rw [← Real.rpow_add hmpos]; norm_num
        _ ≤ c₂ * (m : ℝ) ^ ((24 : ℝ) / 10) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hmR (by norm_num)) hc₂.le
    have h3 : (1 : ℝ) ≤ (m : ℝ) ^ ((24 : ℝ) / 10) := Real.one_le_rpow hmR (by norm_num)
    have hBsizeR : (B.size : ℝ) ≤
        (C.size : ℝ) * ((zmodGateCost (Nat.clog 2 q) : ℕ) : ℝ) +
        ((m * m : ℕ) : ℝ) * ((Nat.clog 2 q + 1 : ℕ) : ℝ) + 1 := by
      exact_mod_cast hBsize
    linarith
  · rw [hBeval x t]
    let A : Matrix (Fin m) (Fin m) R :=
      Matrix.of fun i j => ((x (Fin.castAdd (m * m) (finProdFinEquiv (i, j)))).toNat : R)
    let Bmat : Matrix (Fin m) (Fin m) R :=
      Matrix.of fun i j => ((x (Fin.natAdd (m * m) (finProdFinEquiv (i, j)))).toNat : R)
    let hom : Homomorphism (arithInterpretation R) (arithInterpretationWith R φ) :=
      ⟨φ, fun op y => by
        cases op with
        | add => exact map_add φ _ _
        | mul => exact map_mul φ _ _
        | const c => rfl⟩
    have hinp_eq : (fun i => ((x i).toNat : ZMod q)) = φ ∘ matrixInputs R A Bmat := by
      funext idx
      refine Fin.addCases (fun a => ?_) (fun b => ?_) idx
      · simp only [Function.comp_apply, matrixInputs, Fin.append_left, entry, A, Matrix.of_apply,
          Prod.mk.eta, Equiv.apply_symm_apply, map_natCast]
      · simp only [Function.comp_apply, matrixInputs, Fin.append_right, entry, Bmat,
          Matrix.of_apply, Prod.mk.eta, Equiv.apply_symm_apply, map_natCast]
    set ij := finProdFinEquiv.symm t
    set S : ℕ := ∑ k : Fin m,
      (x (Fin.castAdd (m * m) (finProdFinEquiv (ij.1, k)))).toNat *
      (x (Fin.natAdd (m * m) (finProdFinEquiv (k, ij.2)))).toNat
    have heval_eq : C.eval (arithInterpretationWith R φ) (fun i => ((x i).toNat : ZMod q)) t =
        (S : ZMod q) := by
      rw [hinp_eq, ← Circuit.map_eval C hom, hC_mm A Bmat]
      change φ (entry R (A * Bmat) t) = (S : ZMod q)
      simp only [entry, Matrix.mul_apply, map_sum, map_mul, A, Bmat, Matrix.of_apply, map_natCast]
      simp [S, ij]
    rw [heval_eq]
    have hS_le : S ≤ m := by
      calc S ≤ ∑ _k : Fin m, 1 := Finset.sum_le_sum fun k _ => by
            cases x (Fin.castAdd (m * m) (finProdFinEquiv (ij.1, k))) <;>
            cases x (Fin.natAdd (m * m) (finProdFinEquiv (k, ij.2))) <;> decide
        _ = m := by simp
    have hS_lt_q : S < q := by
      have : m ≤ D * m := Nat.le_mul_of_pos_left m hDpos
      omega
    have hzero_iff : (S : ZMod q) ≠ 0 ↔ 0 < S := by
      constructor
      · intro hne
        exact Nat.pos_of_ne_zero fun h0 => hne (by simp [h0])
      · intro hpos h0
        have : NeZero q := ⟨by omega⟩
        have hval := congrArg ZMod.val h0
        rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt hS_lt_q] at hval
        omega
    have hpos_iff : 0 < S ↔ ∃ k : Fin m,
        x (Fin.castAdd (m * m) (finProdFinEquiv (ij.1, k))) = true ∧
        x (Fin.natAdd (m * m) (finProdFinEquiv (k, ij.2))) = true := by
      rw [Finset.sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
      constructor
      · rintro ⟨k, -, hk⟩
        cases h1 : x (Fin.castAdd (m * m) (finProdFinEquiv (ij.1, k))) <;>
        cases h2 : x (Fin.natAdd (m * m) (finProdFinEquiv (k, ij.2)))
        · rw [h1, h2] at hk; simp at hk
        · rw [h1, h2] at hk; simp at hk
        · rw [h1, h2] at hk; simp at hk
        · exact ⟨k, h1, h2⟩
      · rintro ⟨k, h1, h2⟩
        exact ⟨k, Finset.mem_univ k, by rw [h1, h2]; decide⟩
    rw [bmm, Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq, hzero_iff, hpos_iff]

end FastSmallBMM

/-! ### Part 2: Claim A.3 (`BMM(n)`), Claim A.4 (`CLIQUE(n, 3)`), and Full Corollary 6.1 -/

section ClaimsA3A4

/-- Compose an `Option`-embedding `ψ` after an `Option`-embedding `φ`. -/
private def optComp {n₁ n₂ n₃ : ℕ} (ψ : Fin n₂ → Option (Fin n₃))
    (φ : Fin n₁ → Option (Fin n₂)) : Fin n₁ → Option (Fin n₃) :=
  fun i => (φ i).bind ψ

/-- Monotone embedded `n × n` Boolean matrix multiplication circuit of size `≤ 2 * n ^ 3 + 3`
and negation width `0`. -/
private theorem exists_monotone_bmm_embedded {n N : ℕ} (_hn : 1 ≤ n)
    (ψ : Fin (n * n + n * n) → Option (Fin N)) :
    ∃ C : DeMorganCircuit N (n * n),
      C.size ≤ 2 * n ^ 3 + 3 ∧
      (∀ x t, C.eval Monotone.interpretation (dualInput x) t =
        bmm n (fun i => (ψ i).elim false x) t) ∧
      (∀ t, ∀ term ∈ C.producedTermsAt t, term.negCount = 0) := by
  let singleProd (t : Fin (n * n)) (k : Fin n) : DeMorganCircuit N 1 :=
    let ij := finProdFinEquiv.symm t
    let a := ψ (Fin.castAdd (n * n) (finProdFinEquiv (ij.1, k)))
    let b := ψ (Fin.natAdd (n * n) (finProdFinEquiv (k, ij.2)))
    match a, b with
    | some u, some v =>
      (Circuit.oneGate Op.and (fun i : Fin 2 => i)).comp
        (Circuit.wiring Monotone.signature fun i : Fin 2 =>
          if i = 0 then Fin.castAdd N u else Fin.castAdd N v)
    | _, _ => Circuit.oneGate (Op.const false) Fin.elim0
  let layer (k : Fin n) : DeMorganCircuit N (n * n) :=
    (Circuit.wiring Monotone.signature fun t : Fin (n * n) =>
      finProdFinEquiv (t, (0 : Fin 1))).comp
      (concatDeMorgan fun t : Fin (n * n) => singleProd t k)
  let C : DeMorganCircuit N (n * n) := orListDeMorgan (List.ofFn layer)
  have hsp_size : ∀ t k, (singleProd t k).size ≤ 1 := by
    intro t k
    dsimp only [singleProd]
    cases ψ (Fin.castAdd (n * n) (finProdFinEquiv ((finProdFinEquiv.symm t).1, k))) <;>
    cases ψ (Fin.natAdd (n * n) (finProdFinEquiv (k, (finProdFinEquiv.symm t).2))) <;>
      simp
  have hlayer_size : ∀ k : Fin n, (layer k).size ≤ n * n := fun k => by
    simp only [layer, Circuit.size_comp, Circuit.size_wiring, size_concatDeMorgan]
    calc ∑ t : Fin (n * n), (singleProd t k).size
        ≤ ∑ _t : Fin (n * n), 1 := Finset.sum_le_sum fun t _ => hsp_size t k
      _ = n * n := by simp
  have hlayer_eval : ∀ k x t,
      (layer k).eval Monotone.interpretation (dualInput x) t =
        ((ψ (Fin.castAdd (n * n) (finProdFinEquiv ((finProdFinEquiv.symm t).1, k)))).elim false x
          && (ψ (Fin.natAdd (n * n)
              (finProdFinEquiv (k, (finProdFinEquiv.symm t).2)))).elim false x) := by
    intro k x t
    simp only [layer, Circuit.eval_comp, Circuit.eval_wiring, Function.comp_apply]
    rw [eval_concatDeMorgan]
    dsimp only [singleProd]
    cases ψ (Fin.castAdd (n * n) (finProdFinEquiv ((finProdFinEquiv.symm t).1, k))) <;>
    cases ψ (Fin.natAdd (n * n) (finProdFinEquiv (k, (finProdFinEquiv.symm t).2))) <;>
      simp [Circuit.eval_comp, Circuit.eval_oneGate, Circuit.eval_wiring,
        Monotone.interpretation, dualInput_castAdd]
  have hlayer_neg : ∀ k t, ∀ term ∈ (layer k).producedTermsAt t, term.negCount = 0 := by
    intro k t term ht
    rw [DeMorganCircuit.producedTermsAt_eq] at ht
    simp only [layer, Circuit.eval_comp, Circuit.eval_wiring, Function.comp_apply] at ht
    rw [eval_concatDeMorgan] at ht
    dsimp only [singleProd] at ht
    cases h1 : ψ (Fin.castAdd (n * n) (finProdFinEquiv ((finProdFinEquiv.symm t).1, k))) <;>
    cases h2 : ψ (Fin.natAdd (n * n) (finProdFinEquiv (k, (finProdFinEquiv.symm t).2))) <;>
      rw [h1, h2] at ht
    · simp [Circuit.eval_oneGate, termInterpretation_const_false] at ht
    · simp [Circuit.eval_oneGate, termInterpretation_const_false] at ht
    · simp [Circuit.eval_oneGate, termInterpretation_const_false] at ht
    · simp only [Circuit.eval_comp, Circuit.eval_oneGate, Circuit.eval_wiring,
        Function.comp_apply, termInterpretation_and, mem_termMul] at ht
      obtain ⟨t₁, ht₁, t₂, ht₂, rfl⟩ := ht
      simp only [↓reduceIte, literalTerms_castAdd, Finset.mem_singleton] at ht₁
      simp only [Fin.one_eq_zero_iff, Nat.succ_ne_self, ↓reduceIte, literalTerms_castAdd,
        Finset.mem_singleton] at ht₂
      subst ht₁; subst ht₂
      simp [Term.negCount_eq, Term.mul_neg, Term.posLit_neg]
  refine ⟨C, ?_, ?_, ?_⟩
  · have hsz := size_orListDeMorgan_le (List.ofFn layer)
    have hsum : ((List.ofFn layer).map Circuit.size).sum ≤ n * (n * n) := by
      rw [List.map_ofFn, List.sum_ofFn]
      calc ∑ k : Fin n, (layer k).size ≤ ∑ _k : Fin n, (n * n) :=
            Finset.sum_le_sum fun k _ => hlayer_size k
        _ = n * (n * n) := by simp
    rw [List.length_ofFn] at hsz
    have hcube : n * (n * n) = n ^ 3 := by ring
    change (orListDeMorgan (List.ofFn layer)).size ≤ 2 * n ^ 3 + 3
    omega
  · intro x t
    rw [eval_orListDeMorgan, Bool.eq_iff_iff, List.any_eq_true]
    simp only [List.mem_ofFn, exists_exists_eq_and, hlayer_eval, bmm, decide_eq_true_eq,
      Bool.and_eq_true]
  · intro t term ht
    obtain ⟨L, hL, htL⟩ := mem_producedTermsAt_orListDeMorgan (List.ofFn layer) t ht
    rw [List.mem_ofFn] at hL
    obtain ⟨k, rfl⟩ := hL
    exact hlayer_neg k t term htL

/-- Embedded block-multiplication BMM construction with absolute constant `C₀ > 0` independent of
both `n` and `ε`. Every produced term at every output has `negCount ≤ ⌊n ^ (2 * ε)⌋`. -/
private theorem exists_block_bmm_embedded :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → ∀ {n N : ℕ}, 1 ≤ n →
      ∀ ψ : Fin (n * n + n * n) → Option (Fin N),
      ∃ C : DeMorganCircuit N (n * n),
        (C.size : ℝ) ≤ C₀ * (n : ℝ) ^ (3 - ε / 2) ∧
        (∀ x t, C.eval Monotone.interpretation (dualInput x) t =
          bmm n (fun i => (ψ i).elim false x) t) ∧
        (∀ t, ∀ term ∈ C.producedTermsAt t, term.negCount ≤ Nat.floor ((n : ℝ) ^ (2 * ε))) := by
  obtain ⟨c₀, hc₀, hfast⟩ := exists_fast_bmm_boolean
  refine ⟨10 + 16 * (2 * c₀ + 5), by positivity, fun {ε} hε hε1 {n N} hn ψ => ?_⟩
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by positivity
  by_cases hsmall : (n : ℝ) ^ ε < 4
  · obtain ⟨C, hCsz, hCeval, hCneg⟩ := exists_monotone_bmm_embedded hn ψ
    refine ⟨C, ?_, hCeval, fun t term ht => by rw [hCneg t term ht]; exact Nat.zero_le _⟩
    have heps2 : (n : ℝ) ^ (ε / 2) ≤ 2 := by
      have hsq : ((n : ℝ) ^ (ε / 2)) ^ 2 = (n : ℝ) ^ ε := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hnpos.le]; congr 1; ring
      nlinarith [Real.rpow_pos_of_pos hnpos (ε / 2)]
    have hsplit : (n : ℝ) ^ (3 : ℝ) = (n : ℝ) ^ (3 - ε / 2) * (n : ℝ) ^ (ε / 2) := by
      rw [← Real.rpow_add hnpos]; congr 1; ring
    have h3 : (1 : ℝ) ≤ (n : ℝ) ^ (3 - ε / 2) := Real.one_le_rpow hnR (by linarith)
    have hCszR : (C.size : ℝ) ≤ 2 * (n : ℝ) ^ (3 : ℝ) + 3 := by
      have : (C.size : ℝ) ≤ 2 * (n : ℝ) ^ (3 : ℕ) + 3 := by exact_mod_cast hCsz
      simpa [Real.rpow_natCast] using this
    have h2n3 : 2 * (n : ℝ) ^ (3 : ℝ) ≤ 4 * (n : ℝ) ^ (3 - ε / 2) := by
      rw [hsplit]
      have : 0 ≤ (n : ℝ) ^ (3 - ε / 2) := by positivity
      nlinarith
    have hC0 : (10 : ℝ) ≤ 10 + 16 * (2 * c₀ + 5) := by linarith
    nlinarith
  · push Not at hsmall
    set m : ℕ := Nat.floor ((n : ℝ) ^ ε / 2)
    have hm_ge2 : 2 ≤ m := Nat.le_floor (by norm_num; linarith)
    have hm_pos : 1 ≤ m := by omega
    have hm_le_half : (m : ℝ) ≤ (n : ℝ) ^ ε / 2 := Nat.floor_le (by positivity)
    have hm_ge_quarter : (n : ℝ) ^ ε / 4 ≤ (m : ℝ) := by
      have hlt := Nat.lt_floor_add_one ((n : ℝ) ^ ε / 2)
      linarith
    have hm_le_n : m ≤ n := by
      have hne : (n : ℝ) ^ ε ≤ (n : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hnR hε1
      rw [Real.rpow_one] at hne
      exact_mod_cast (show (m : ℝ) ≤ n by linarith)
    have h2m2 : 2 * m * m ≤ Nat.floor ((n : ℝ) ^ (2 * ε)) := by
      refine Nat.le_floor ?_
      have hsq : ((n : ℝ) ^ ε) ^ 2 = (n : ℝ) ^ (2 * ε) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hnpos.le]; congr 1; ring
      push_cast
      nlinarith
    set r : ℕ := (n + m - 1) / m
    have hr_pos : 1 ≤ r := by
      have : m ≤ n + m - 1 := by omega
      exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    have hrm_ge : n ≤ r * m := by
      have hmod := Nat.div_add_mod (n + m - 1) m
      have hlt := Nat.mod_lt (n + m - 1) (by omega : 0 < m)
      have hmul : m * r = r * m := Nat.mul_comm m r
      have hdiv_eq : m * r + (n + m - 1) % m = n + m - 1 := hmod
      omega
    have hr_le_real : (r : ℝ) ≤ 2 * (n : ℝ) / (m : ℝ) := by
      have h1 : r ≤ n / m + 1 := by
        have : n + m - 1 < (n / m + 2) * m := by
          have := Nat.lt_div_mul_add (a := n) (b := m) (by omega)
          have : (n / m + 2) * m = n / m * m + m + m := by ring
          omega
        exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega)).mpr this)
      have h2 : (n / m : ℕ) * m ≤ n := Nat.div_mul_le_self n m
      have h2R : ((n / m : ℕ) : ℝ) * (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2
      have hmR_pos : (0 : ℝ) < m := by positivity
      have hdiv : ((n / m : ℕ) : ℝ) ≤ (n : ℝ) / (m : ℝ) := (le_div_iff₀ hmR_pos).mpr h2R
      have hone : (1 : ℝ) ≤ (n : ℝ) / (m : ℝ) :=
        (le_div_iff₀ hmR_pos).mpr (by rw [one_mul]; exact_mod_cast hm_le_n)
      have h1R : (r : ℝ) ≤ ((n / m : ℕ) : ℝ) + 1 := by exact_mod_cast h1
      have h2nm : 2 * (n : ℝ) / (m : ℝ) = (n : ℝ) / (m : ℝ) + (n : ℝ) / (m : ℝ) := by ring
      linarith
    obtain ⟨Bm, hBm_size, hBm_eval⟩ := hfast m hm_pos
    let Dm : DeMorganCircuit (m * m + m * m) (m * m) := booleanToDeMorgan Bm
    let blockEmbed (a b c : Fin r) : Fin (m * m + m * m) → Option (Fin (n * n + n * n)) :=
      fun idx =>
        Fin.addCases
          (fun p =>
            let iq := finProdFinEquiv.symm p
            let row := a.1 * m + iq.1.1
            let col := c.1 * m + iq.2.1
            if h : row < n ∧ col < n then
              some (Fin.castAdd (n * n) (finProdFinEquiv (⟨row, h.1⟩, ⟨col, h.2⟩)))
            else none)
          (fun p =>
            let qj := finProdFinEquiv.symm p
            let row := c.1 * m + qj.1.1
            let col := b.1 * m + qj.2.1
            if h : row < n ∧ col < n then
              some (Fin.natAdd (n * n) (finProdFinEquiv (⟨row, h.1⟩, ⟨col, h.2⟩)))
            else none)
          idx
    let blockCirc (a b c : Fin r) : DeMorganCircuit N (m * m) :=
      embedDeMorgan (optComp ψ (blockEmbed a b c)) Dm
    let packedLayer (c : Fin r) : DeMorganCircuit N ((r * r) * (m * m)) :=
      concatDeMorgan fun ab : Fin (r * r) =>
        let p := finProdFinEquiv.symm ab
        blockCirc p.1 p.2 c
    let layer (c : Fin r) : DeMorganCircuit N (n * n) :=
      (Circuit.wiring Monotone.signature fun t : Fin (n * n) =>
        let ij := finProdFinEquiv.symm t
        let a : Fin r := ⟨ij.1.1 / m,
          (Nat.div_lt_iff_lt_mul (by omega)).mpr (ij.1.2.trans_le hrm_ge)⟩
        let b : Fin r := ⟨ij.2.1 / m,
          (Nat.div_lt_iff_lt_mul (by omega)).mpr (ij.2.2.trans_le hrm_ge)⟩
        let ii : Fin m := ⟨ij.1.1 % m, Nat.mod_lt _ (by omega)⟩
        let jj : Fin m := ⟨ij.2.1 % m, Nat.mod_lt _ (by omega)⟩
        finProdFinEquiv (finProdFinEquiv (a, b), finProdFinEquiv (ii, jj))).comp
        (packedLayer c)
    let C : DeMorganCircuit N (n * n) := orListDeMorgan (List.ofFn layer)
    refine ⟨C, ?_, ?_, ?_⟩
    · have hlayer_sz : ∀ c : Fin r, (layer c).size = r * r * (2 * Bm.size + 3) := fun c => by
        simp only [layer, packedLayer, Circuit.size_comp, Circuit.size_wiring, size_concatDeMorgan,
          blockCirc, size_embedDeMorgan, Dm, size_booleanToDeMorgan]
        simp [Finset.sum_const, smul_eq_mul]
      have hC_sz := size_orListDeMorgan_le (List.ofFn layer)
      have hsum : ((List.ofFn layer).map Circuit.size).sum = r * (r * r * (2 * Bm.size + 3)) := by
        rw [List.map_ofFn, List.sum_ofFn]
        simp [hlayer_sz]
      rw [hsum, List.length_ofFn] at hC_sz
      have hC_szR : (C.size : ℝ) ≤
          (r : ℝ) ^ 3 * (2 * (Bm.size : ℝ) + 3) + (r : ℝ) * (n : ℝ) ^ 2 + 1 := by
        have h' : (C.size : ℝ) ≤
            ((r * (r * r * (2 * Bm.size + 3)) + r * (n * n) + 1 : ℕ) : ℝ) := by
          exact_mod_cast hC_sz
        push_cast at h'
        linarith
      have hmR_pos : (0 : ℝ) < m := by positivity
      have hmR_ge1 : (1 : ℝ) ≤ m := by exact_mod_cast hm_pos
      have hm24_ge1 : (1 : ℝ) ≤ (m : ℝ) ^ ((24 : ℝ) / 10) := Real.one_le_rpow hmR_ge1 (by norm_num)
      have hDm_bound : 2 * (Bm.size : ℝ) + 3 ≤ (2 * c₀ + 3) * (m : ℝ) ^ ((24 : ℝ) / 10) := by
        nlinarith
      have hm_pow_05 : (m : ℝ) ^ ((1 : ℝ) / 2) ≤ (m : ℝ) ^ ((6 : ℝ) / 10) :=
        Real.rpow_le_rpow_of_exponent_le hmR_ge1 (by norm_num)
      have hm_div_3 : (m : ℝ) ^ ((24 : ℝ) / 10) / (m : ℝ) ^ (3 : ℕ) ≤
          1 / (m : ℝ) ^ ((1 : ℝ) / 2) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
        calc (m : ℝ) ^ ((24 : ℝ) / 10) * (m : ℝ) ^ ((1 : ℝ) / 2)
            ≤ (m : ℝ) ^ ((24 : ℝ) / 10) * (m : ℝ) ^ ((6 : ℝ) / 10) :=
              mul_le_mul_of_nonneg_left hm_pow_05 (by positivity)
          _ = (m : ℝ) ^ (3 : ℝ) := by rw [← Real.rpow_add hmR_pos]; norm_num
          _ = (m : ℝ) ^ (3 : ℕ) := Real.rpow_natCast (m : ℝ) 3
      have hm_half_ge : (n : ℝ) ^ (ε / 2) / 2 ≤ (m : ℝ) ^ ((1 : ℝ) / 2) := by
        have h1 : ((n : ℝ) ^ ε / 4) ^ ((1 : ℝ) / 2) ≤ (m : ℝ) ^ ((1 : ℝ) / 2) :=
          Real.rpow_le_rpow (by positivity) hm_ge_quarter (by norm_num)
        have h2 : ((n : ℝ) ^ ε / 4) ^ ((1 : ℝ) / 2) = (n : ℝ) ^ (ε / 2) / 2 := by
          rw [Real.div_rpow (by positivity) (by norm_num),
            ← Real.rpow_mul hnpos.le]
          have h4 : (4 : ℝ) ^ ((1 : ℝ) / 2) = 2 := by
            rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
              ← Real.rpow_mul (by norm_num)]
            norm_num
          rw [h4]; ring_nf
        linarith
      have hinv_m_half : 1 / (m : ℝ) ^ ((1 : ℝ) / 2) ≤ 2 / (n : ℝ) ^ (ε / 2) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith
      have hn3_div : (n : ℝ) ^ (3 : ℕ) / (n : ℝ) ^ (ε / 2) = (n : ℝ) ^ (3 - ε / 2) := by
        rw [← Real.rpow_natCast, ← Real.rpow_sub hnpos]; norm_num
      have hterm1 : (r : ℝ) ^ 3 * (2 * (Bm.size : ℝ) + 3) ≤
          16 * (2 * c₀ + 3) * (n : ℝ) ^ (3 - ε / 2) := by
        have hr3 : (r : ℝ) ^ 3 ≤ 8 * (n : ℝ) ^ (3 : ℕ) / (m : ℝ) ^ (3 : ℕ) := by
          calc (r : ℝ) ^ 3 ≤ (2 * (n : ℝ) / (m : ℝ)) ^ 3 :=
                pow_le_pow_left₀ (by positivity) hr_le_real 3
            _ = 8 * (n : ℝ) ^ (3 : ℕ) / (m : ℝ) ^ (3 : ℕ) := by ring
        calc (r : ℝ) ^ 3 * (2 * (Bm.size : ℝ) + 3)
            ≤ (8 * (n : ℝ) ^ (3 : ℕ) / (m : ℝ) ^ (3 : ℕ)) *
                ((2 * c₀ + 3) * (m : ℝ) ^ ((24 : ℝ) / 10)) :=
              mul_le_mul hr3 hDm_bound (by positivity) (by positivity)
          _ = 8 * (2 * c₀ + 3) * (n : ℝ) ^ (3 : ℕ) *
                ((m : ℝ) ^ ((24 : ℝ) / 10) / (m : ℝ) ^ (3 : ℕ)) := by ring
          _ ≤ 8 * (2 * c₀ + 3) * (n : ℝ) ^ (3 : ℕ) * (2 / (n : ℝ) ^ (ε / 2)) :=
              mul_le_mul_of_nonneg_left (hm_div_3.trans hinv_m_half) (by positivity)
          _ = 16 * (2 * c₀ + 3) * ((n : ℝ) ^ (3 : ℕ) / (n : ℝ) ^ (ε / 2)) := by ring
          _ = 16 * (2 * c₀ + 3) * (n : ℝ) ^ (3 - ε / 2) := by rw [hn3_div]
      have hterm2 : (r : ℝ) * (n : ℝ) ^ 2 ≤ 8 * (n : ℝ) ^ (3 - ε / 2) := by
        have hm_ge_mhalf : (m : ℝ) ^ ((1 : ℝ) / 2) ≤ (m : ℝ) := by
          calc (m : ℝ) ^ ((1 : ℝ) / 2) ≤ (m : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le hmR_ge1 (by norm_num)
            _ = (m : ℝ) := Real.rpow_one _
        have hinv_m : 1 / (m : ℝ) ≤ 2 / (n : ℝ) ^ (ε / 2) := by
          calc 1 / (m : ℝ) ≤ 1 / (m : ℝ) ^ ((1 : ℝ) / 2) :=
                one_div_le_one_div_of_le (by positivity) hm_ge_mhalf
            _ ≤ 2 / (n : ℝ) ^ (ε / 2) := hinv_m_half
        calc (r : ℝ) * (n : ℝ) ^ 2
            ≤ (2 * (n : ℝ) / (m : ℝ)) * (n : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_right hr_le_real (by positivity)
          _ = 2 * (n : ℝ) ^ (3 : ℕ) * (1 / (m : ℝ)) := by ring
          _ ≤ 2 * (n : ℝ) ^ (3 : ℕ) * (2 / (n : ℝ) ^ (ε / 2)) :=
              mul_le_mul_of_nonneg_left hinv_m (by positivity)
          _ = 4 * ((n : ℝ) ^ (3 : ℕ) / (n : ℝ) ^ (ε / 2)) := by ring
          _ = 4 * (n : ℝ) ^ (3 - ε / 2) := by rw [hn3_div]
          _ ≤ 8 * (n : ℝ) ^ (3 - ε / 2) := by
              have : 0 ≤ (n : ℝ) ^ (3 - ε / 2) := by positivity
              linarith
      have hone_le : (1 : ℝ) ≤ (n : ℝ) ^ (3 - ε / 2) := Real.one_le_rpow hnR (by linarith)
      nlinarith
    · intro x t
      rw [eval_orListDeMorgan, Bool.eq_iff_iff, List.any_eq_true]
      simp only [List.mem_ofFn, exists_exists_eq_and]
      set ij := finProdFinEquiv.symm t
      let a : Fin r := ⟨ij.1.1 / m, (Nat.div_lt_iff_lt_mul (by omega)).mpr (ij.1.2.trans_le hrm_ge)⟩
      let b : Fin r := ⟨ij.2.1 / m, (Nat.div_lt_iff_lt_mul (by omega)).mpr (ij.2.2.trans_le hrm_ge)⟩
      let ii : Fin m := ⟨ij.1.1 % m, Nat.mod_lt _ (by omega)⟩
      let jj : Fin m := ⟨ij.2.1 % m, Nat.mod_lt _ (by omega)⟩
      have hlayer_ev : ∀ c : Fin r,
          (layer c).eval Monotone.interpretation (dualInput x) t =
            bmm m (fun idx => (optComp ψ (blockEmbed a b c) idx).elim false x)
              (finProdFinEquiv (ii, jj)) := by
        intro c
        simp only [layer, packedLayer, Circuit.eval_comp, Circuit.eval_wiring, Function.comp_apply]
        rw [eval_concatDeMorgan]
        simp only [Equiv.symm_apply_apply, blockCirc, eval_embedDeMorgan, Dm,
          eval_booleanToDeMorgan]
        exact congrFun (hBm_eval _) _
      simp only [hlayer_ev, bmm, Equiv.symm_apply_apply, decide_eq_true_eq]
      constructor
      · rintro ⟨c, q, h1, h2⟩
        simp only [optComp, blockEmbed, Fin.addCases_left, Fin.addCases_right,
          Equiv.symm_apply_apply] at h1 h2
        have ha_eq : a.1 * m + ii.1 = ij.1.1 := by
          have := Nat.div_add_mod ij.1.1 m; dsimp only [a, ii]; linarith
        have hb_eq : b.1 * m + jj.1 = ij.2.1 := by
          have := Nat.div_add_mod ij.2.1 m; dsimp only [b, jj]; linarith
        split_ifs at h1 with hr1
        · split_ifs at h2 with hr2
          · refine ⟨⟨c.1 * m + q.1, hr1.2⟩, ?_, ?_⟩
            · have hrow : (⟨a.1 * m + ii.1, hr1.1⟩ : Fin n) = ij.1 := Fin.ext ha_eq
              rw [Option.bind_some, hrow] at h1
              exact h1
            · have hcol : (⟨b.1 * m + jj.1, hr2.2⟩ : Fin n) = ij.2 := Fin.ext hb_eq
              rw [Option.bind_some, hcol] at h2
              exact h2
          · simp at h2
        · simp at h1
      · rintro ⟨k, h1, h2⟩
        let c : Fin r := ⟨k.1 / m, (Nat.div_lt_iff_lt_mul (by omega)).mpr (k.2.trans_le hrm_ge)⟩
        let q : Fin m := ⟨k.1 % m, Nat.mod_lt _ (by omega)⟩
        have ha_eq : a.1 * m + ii.1 = ij.1.1 := by
          have := Nat.div_add_mod ij.1.1 m; dsimp only [a, ii]; linarith
        have hb_eq : b.1 * m + jj.1 = ij.2.1 := by
          have := Nat.div_add_mod ij.2.1 m; dsimp only [b, jj]; linarith
        have hc_eq : c.1 * m + q.1 = k.1 := by
          have := Nat.div_add_mod k.1 m; dsimp only [c, q]; linarith
        refine ⟨c, q, ?_, ?_⟩
        · simp only [optComp, blockEmbed, Fin.addCases_left, Equiv.symm_apply_apply]
          have hcond : a.1 * m + ii.1 < n ∧ c.1 * m + q.1 < n := ⟨ha_eq ▸ ij.1.2, hc_eq ▸ k.2⟩
          simp only [hcond.1, hcond.2, and_self, ↓reduceDIte, Option.bind_some]
          have hrow : (⟨a.1 * m + ii.1, hcond.1⟩ : Fin n) = ij.1 := Fin.ext ha_eq
          have hcol : (⟨c.1 * m + q.1, hcond.2⟩ : Fin n) = k := Fin.ext hc_eq
          rw [hrow, hcol]
          exact h1
        · simp only [optComp, blockEmbed, Fin.addCases_right, Equiv.symm_apply_apply]
          have hcond : c.1 * m + q.1 < n ∧ b.1 * m + jj.1 < n := ⟨hc_eq ▸ k.2, hb_eq ▸ ij.2.2⟩
          simp only [hcond.1, hcond.2, and_self, ↓reduceDIte, Option.bind_some]
          have hrow : (⟨c.1 * m + q.1, hcond.1⟩ : Fin n) = k := Fin.ext hc_eq
          have hcol : (⟨b.1 * m + jj.1, hcond.2⟩ : Fin n) = ij.2 := Fin.ext hb_eq
          rw [hrow, hcol]
          exact h2
    · intro t term ht
      obtain ⟨L, hL, htL⟩ := mem_producedTermsAt_orListDeMorgan (List.ofFn layer) t ht
      rw [List.mem_ofFn] at hL
      obtain ⟨c, rfl⟩ := hL
      rw [DeMorganCircuit.producedTermsAt_eq] at htL
      simp only [layer, packedLayer, Circuit.eval_comp, Circuit.eval_wiring,
        Function.comp_apply] at htL
      rw [eval_concatDeMorgan] at htL
      simp only [Equiv.symm_apply_apply] at htL
      have hle := negCount_le_of_mem_producedTermsAt_embedDeMorgan _ Dm _ htL
      have h2m : m * m + m * m = 2 * m * m := by ring
      omega

/-- **Claim A.3 (Appendix A.2)**: For every `0 < ε ≤ 1` and `n ≥ 1`, the Boolean matrix
multiplication operator `BMM(n)` can be computed by a multi-output DeMorgan circuit of negation
width at most `⌊n ^ (2 * ε)⌋` and size `O(n ^ (3 - ε / 2))` (with a universal constant `C₀`). -/
theorem claim_a_3 :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → ∀ n : ℕ, 1 ≤ n →
      ∃ C : DeMorganCircuit (n * n + n * n) (n * n),
        (C.size : ℝ) ≤ C₀ * (n : ℝ) ^ (3 - ε / 2) ∧
        (∀ x t, C.eval Monotone.interpretation (dualInput x) t = bmm n x t) ∧
        C.HasNegWidthMulti (bmmCoord n) (Nat.floor ((n : ℝ) ^ (2 * ε))) := by
  obtain ⟨C₀, hC₀, hblock⟩ := exists_block_bmm_embedded
  refine ⟨C₀, hC₀, fun hε hε1 n hn => ?_⟩
  obtain ⟨C, hsz, heval, hneg⟩ := hblock hε hε1 hn (fun i => some i)
  refine ⟨C, hsz, fun x t => by simpa using heval x t,
    hasNegWidthMulti_of_forall_negCount_le C (bmmCoord n)
      (fun t x => by simpa [bmmCoord] using heval x t) hneg⟩

/-- Helper: pack `k` single-output monotone circuits sharing `N` inputs into one `k`-output
circuit of size `≤ ∑ (gs i).size`. -/
private def packSingleCircuits {N : ℕ} :
    ∀ {k : ℕ}, (Fin k → Circuit Monotone.signature N 1) → Circuit Monotone.signature N k
  | 0, _ => Circuit.wiring Monotone.signature Fin.elim0
  | k + 1, gs =>
    (Circuit.wiring Monotone.signature fun i : Fin (k + 1) =>
      Fin.cases (Fin.castAdd k 0) (Fin.natAdd 1) i).comp
      ((gs 0).append (packSingleCircuits (fun i => gs i.succ)))

private theorem size_packSingleCircuits_le {N : ℕ} :
    ∀ {k : ℕ} (gs : Fin k → Circuit Monotone.signature N 1),
      (∀ i, (gs i).size ≤ 1) → (packSingleCircuits gs).size ≤ k
  | 0, _, _ => by simp [packSingleCircuits]
  | k + 1, gs, hgs => by
    simp only [packSingleCircuits, Circuit.size_comp, Circuit.size_wiring, Circuit.size_append]
    have h0 := hgs 0
    have h1 := size_packSingleCircuits_le (fun i => gs i.succ) (fun i => hgs i.succ)
    omega

private theorem eval_packSingleCircuits {N : ℕ} {U : Type*}
    (I : Interpretation Monotone.signature U) :
    ∀ {k : ℕ} (gs : Fin k → Circuit Monotone.signature N 1) (inp : Fin N → U) (i : Fin k),
      (packSingleCircuits gs).eval I inp i = (gs i).eval I inp 0
  | 0, _, _, i => i.elim0
  | k + 1, gs, inp, i => by
    simp only [packSingleCircuits, Circuit.eval_comp, Circuit.eval_wiring, Circuit.eval_append,
      Function.comp_apply]
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [Fin.append_left]
    · simp only [Fin.cases_succ, Fin.append_right]
      exact eval_packSingleCircuits I (fun r => gs r.succ) inp j

/-- Helper: OR-tree over `m` monotone wires of size `≤ m + 1`. -/
private def orWires : (m : ℕ) → Circuit Monotone.signature m 1
  | 0 => Circuit.oneGate (Op.const false) Fin.elim0
  | 1 => Circuit.id Monotone.signature 1
  | m + 2 =>
    (Circuit.oneGate Op.or (fun k : Fin 2 => k)).comp
      ((Circuit.wiring Monotone.signature fun _ : Fin 1 => (0 : Fin (m + 2))).append
        ((orWires (m + 1)).comp
          (Circuit.wiring Monotone.signature fun i : Fin (m + 1) => i.succ)))

private theorem size_orWires_le : ∀ m, (orWires m).size ≤ m + 1
  | 0 => by simp [orWires]
  | 1 => by simp [orWires]
  | m + 2 => by
    have ih := size_orWires_le (m + 1)
    simp only [orWires, Circuit.size_comp, Circuit.size_oneGate, Circuit.size_append,
      Circuit.size_wiring] at ih ⊢
    omega

private theorem eval_orWires_bool : ∀ (m : ℕ) (v : Fin m → Bool),
    (orWires m).eval Monotone.interpretation v 0 = decide (∃ i : Fin m, v i = true)
  | 0, v => by simp [orWires, Monotone.interpretation]
  | 1, v => by
    rw [Bool.eq_iff_iff]
    simp only [orWires, Circuit.eval_wiring, Function.comp_id, decide_eq_true_eq]
    exact ⟨fun h => ⟨0, h⟩, fun ⟨i, hi⟩ => by simpa [Fin.eq_zero i] using hi⟩
  | m + 2, v => by
    simp only [orWires, Circuit.eval_comp, Circuit.eval_oneGate, Circuit.eval_append,
      Circuit.eval_wiring, Monotone.interpretation]
    rw [show (0 : Fin (1 + 1)) = Fin.castAdd 1 0 from rfl,
      show (1 : Fin (1 + 1)) = Fin.natAdd 1 0 from rfl,
      Fin.append_left, Fin.append_right, Function.comp_apply,
      eval_orWires_bool (m + 1) (v ∘ fun i => i.succ),
      Bool.eq_iff_iff, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]
    constructor
    · rintro (h0 | ⟨i, hi⟩)
      · exact ⟨0, h0⟩
      · exact ⟨i.succ, hi⟩
    · rintro ⟨i, hi⟩
      refine Fin.cases (fun h => Or.inl h) (fun j h => Or.inr ⟨j, h⟩) i hi

private theorem mem_eval_orWires_terms {N : ℕ} :
    ∀ (m : ℕ) (v : Fin m → Finset (Term N)) (term : Term N),
      term ∈ (orWires m).eval (termInterpretation N) v 0 → ∃ i : Fin m, term ∈ v i
  | 0, _, _, ht => by simp [orWires, termInterpretation_const_false] at ht
  | 1, v, _, ht => ⟨0, by simpa [orWires, Circuit.eval_wiring] using ht⟩
  | m + 2, v, term, ht => by
    simp only [orWires, Circuit.eval_comp, Circuit.eval_oneGate, Circuit.eval_append,
      Circuit.eval_wiring, termInterpretation_or, Finset.mem_union] at ht
    rw [show (0 : Fin (1 + 1)) = Fin.castAdd 1 0 from rfl,
      show (1 : Fin (1 + 1)) = Fin.natAdd 1 0 from rfl,
      Fin.append_left, Fin.append_right] at ht
    rcases ht with h0 | h1
    · exact ⟨0, h0⟩
    · obtain ⟨i, hi⟩ := mem_eval_orWires_terms (m + 1) (fun j => v j.succ) term h1
      exact ⟨i.succ, hi⟩

/-- **Claim A.4 (Appendix A.2)**: For every `0 < ε ≤ 1` and `n ≥ 1`, the triangle function
`CLIQUE(n, 3)` can be computed by a DeMorgan circuit of negation width at most `⌊n ^ (2 * ε)⌋`
and size `O(n ^ (3 - ε / 2))` (with a universal constant `C₁`). -/
theorem claim_a_4 :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → ∀ n : ℕ, 1 ≤ n →
      ∃ C : DeMorganCircuit (edgeCount n) 1,
        (C.size : ℝ) ≤ C₁ * (n : ℝ) ^ (3 - ε / 2) ∧
        C.ComputesBool (clique n 3) ∧
        C.HasNegWidth (clique n 3) (Nat.floor ((n : ℝ) ^ (2 * ε))) := by
  classical
  obtain ⟨C₀, hC₀, hblock⟩ := exists_block_bmm_embedded
  refine ⟨C₀ + 4, by positivity, fun {ε} hε hε1 n hn => ?_⟩
  let adjEntry (i j : Fin n) : Option (Fin (edgeCount n)) :=
    if h : i = j then none
    else some (edgeEquiv n ⟨s(i, j), by simp [Sym2.mk_isDiag_iff, h]⟩)
  let ψ : Fin (n * n + n * n) → Option (Fin (edgeCount n)) :=
    Fin.addCases
      (fun t => let ij := finProdFinEquiv.symm t; adjEntry ij.1 ij.2)
      (fun t => let ij := finProdFinEquiv.symm t; adjEntry ij.1 ij.2)
  obtain ⟨Y, hYsz, hYeval, hYneg⟩ := hblock hε hε1 hn ψ
  let pairGates : Fin (n * n) → Circuit Monotone.signature (n * n + edgeCount n) 1 := fun t =>
    let ij := finProdFinEquiv.symm t
    match adjEntry ij.1 ij.2 with
    | none => Circuit.oneGate (Op.const false) Fin.elim0
    | some e =>
      (Circuit.oneGate Op.and (fun k : Fin 2 => k)).comp
        (Circuit.wiring Monotone.signature fun k : Fin 2 =>
          if k = 0 then Fin.castAdd (edgeCount n) t else Fin.natAdd (n * n) e)
  let pairAndLayer : Circuit Monotone.signature (n * n + edgeCount n) (n * n) :=
    packSingleCircuits pairGates
  let posLits : Circuit Monotone.signature (edgeCount n + edgeCount n) (edgeCount n) :=
    Circuit.wiring Monotone.signature fun e : Fin (edgeCount n) => Fin.castAdd (edgeCount n) e
  let C : DeMorganCircuit (edgeCount n) 1 :=
    (orWires (n * n)).comp (pairAndLayer.comp (Y.append posLits))
  have hpair_size : pairAndLayer.size ≤ n * n := by
    refine size_packSingleCircuits_le pairGates fun t => ?_
    dsimp only [pairGates]
    cases adjEntry (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2 <;> simp
  have hpair_eval : ∀ (y : Fin (n * n) → Bool) (x : BitString (edgeCount n)) (t : Fin (n * n)),
      pairAndLayer.eval Monotone.interpretation (Fin.append y x) t =
        (y t && (adjEntry (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2).elim false x) := by
    intro y x t
    rw [eval_packSingleCircuits]
    dsimp only [pairGates]
    cases adjEntry (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2 <;>
      simp [Circuit.eval_comp, Circuit.eval_oneGate, Circuit.eval_wiring, Function.comp_apply,
        Monotone.interpretation, Fin.append_left, Fin.append_right]
  have hpair_terms : ∀ (yT : Fin (n * n) → Finset (Term (edgeCount n))) (t : Fin (n * n))
      (term : Term (edgeCount n)),
      term ∈ pairAndLayer.eval (termInterpretation (edgeCount n))
        (Fin.append yT (fun e => {Term.posLit e})) t →
        ∃ t₁ ∈ yT t, term.neg = t₁.neg := by
    intro yT t term ht
    rw [eval_packSingleCircuits] at ht
    dsimp only [pairGates] at ht
    cases h : adjEntry (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2 with
    | none =>
      rw [h] at ht
      simp [Circuit.eval_oneGate, termInterpretation_const_false] at ht
    | some e =>
      rw [h] at ht
      simp only [Circuit.eval_comp, Circuit.eval_oneGate, Circuit.eval_wiring,
        Function.comp_apply, termInterpretation_and, mem_termMul] at ht
      obtain ⟨t₁, ht₁, t₂, ht₂, rfl⟩ := ht
      simp only [↓reduceIte, Fin.append_left] at ht₁
      simp only [Fin.one_eq_zero_iff, Nat.succ_ne_self, ↓reduceIte, Fin.append_right,
        Finset.mem_singleton] at ht₂
      subst ht₂
      exact ⟨t₁, ht₁, by simp [Term.mul_neg, Term.posLit_neg]⟩
  have hC_eval : C.ComputesBool (clique n 3) := by
    intro x
    simp only [DeMorganCircuit.evalBool_eq, C, Circuit.eval_comp, eval_orWires_bool,
      Circuit.eval_append]
    have hpos_eval : posLits.eval Monotone.interpretation (dualInput x) = x := by
      funext e; simp [posLits, Circuit.eval_wiring, dualInput_castAdd]
    rw [hpos_eval, Bool.eq_iff_iff]
    simp only [hpair_eval, hYeval, bmm, decide_eq_true_eq, Bool.and_eq_true]
    rw [clique_eq_true_iff]
    constructor
    · rintro ⟨t, ⟨k, h1, h2⟩, h3⟩
      set i := (finProdFinEquiv.symm t).1
      set j := (finProdFinEquiv.symm t).2
      simp only [ψ, Fin.addCases_left, Fin.addCases_right, Equiv.symm_apply_apply] at h1 h2
      have hne_ik : i ≠ k := by intro h; simp [adjEntry, h] at h1
      have hne_kj : k ≠ j := by intro h; simp [adjEntry, h] at h2
      have hne_ij : i ≠ j := by intro h; simp [adjEntry, h] at h3
      have hed : ∀ u v : Fin n, (huv : u ≠ v) → (adjEntry u v).elim false x = true →
          (graph x).Adj u v := by
        intro u v huv hux
        simp only [adjEntry, huv, ↓reduceDIte, Option.elim_some] at hux
        exact (graph_adj huv).mpr hux
      refine ⟨{i, j, k}, ?_, ?_⟩
      · intro u hu v hv huv
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hu hv
        rcases hu with hu | hu | hu <;> rcases hv with hv | hv | hv <;> rw [hu, hv] at huv ⊢
        · exact (huv rfl).elim
        · exact hed i j hne_ij h3
        · exact hed i k hne_ik h1
        · exact (hed i j hne_ij h3).symm
        · exact (huv rfl).elim
        · exact (hed k j hne_kj h2).symm
        · exact (hed i k hne_ik h1).symm
        · exact hed k j hne_kj h2
        · exact (huv rfl).elim
      · rw [Finset.card_insert_of_notMem (by simp [hne_ij, hne_ik]),
          Finset.card_insert_of_notMem (by simp [hne_kj.symm]), Finset.card_singleton]
    · rintro ⟨s, hclq, hcard⟩
      obtain ⟨i, j, k, hij, hik, hjk, rfl⟩ := Finset.card_eq_three.mp hcard
      have hed : ∀ u v : Fin n, (huv : u ≠ v) → (graph x).Adj u v →
          (adjEntry u v).elim false x = true := by
        intro u v huv hadj
        simp only [adjEntry, huv, ↓reduceDIte, Option.elim_some]
        exact (graph_adj huv).mp hadj
      refine ⟨finProdFinEquiv (i, j), ⟨k, ?_, ?_⟩, ?_⟩
      · simp only [ψ, Fin.addCases_left, Equiv.symm_apply_apply]
        exact hed i k hik (hclq (by simp) (by simp) hik)
      · simp only [ψ, Fin.addCases_right, Equiv.symm_apply_apply]
        exact hed k j hjk.symm (hclq (by simp) (by simp) hjk.symm)
      · simp only [Equiv.symm_apply_apply]
        exact hed i j hij (hclq (by simp) (by simp) hij)
  refine ⟨C, ?_, hC_eval, ?_⟩
  · have hC_sz : C.size ≤ Y.size + 2 * n * n + 1 := by
      simp only [C, Circuit.size_comp, Circuit.size_append, posLits, Circuit.size_wiring, add_zero]
      have h1 := size_orWires_le (n * n)
      have h2n : 2 * n * n = n * n + n * n := by ring
      omega
    have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h2_le : (n : ℝ) ^ (2 : ℝ) ≤ (n : ℝ) ^ (3 - ε / 2) :=
      Real.rpow_le_rpow_of_exponent_le hnR (by linarith)
    have h1_le : (1 : ℝ) ≤ (n : ℝ) ^ (3 - ε / 2) := Real.one_le_rpow hnR (by linarith)
    have hC_szR : (C.size : ℝ) ≤ (Y.size : ℝ) + 2 * (n : ℝ) ^ (2 : ℝ) + 1 := by
      rw [Real.rpow_two]
      have : (C.size : ℝ) ≤ (Y.size : ℝ) + 2 * (n : ℝ) * (n : ℝ) + 1 := by exact_mod_cast hC_sz
      linarith
    linarith
  · refine DeMorganCircuit.hasNegWidth_of_forall_nonzero hC_eval fun term ht _ => ?_
    rw [DeMorganCircuit.producedTerms_eq, DeMorganCircuit.producedTermsAt_eq] at ht
    simp only [C, Circuit.eval_comp, Circuit.eval_append] at ht
    obtain ⟨t, ht_pair⟩ := mem_eval_orWires_terms (n * n) _ term ht
    have hpos_terms : posLits.eval (termInterpretation (edgeCount n)) (literalTerms (edgeCount n)) =
        fun e => {Term.posLit e} := by
      funext e; simp [posLits, Circuit.eval_wiring, literalTerms_castAdd]
    rw [hpos_terms] at ht_pair
    obtain ⟨t₁, ht₁, hneg_eq⟩ := hpair_terms _ t term ht_pair
    rw [Term.negCount_eq, hneg_eq]
    exact hYneg t t₁ ht₁

/-- **Corollary 6.1 (Small cliques / triangles, full two-sided statement)**:
There exists a universal constant `C_up > 0` such that for every `0 < ε < 1 / 4`:
1. (**Upper bound**, Claim A.4): For all `n ≥ 1`, `CLIQUE(n, 3)` is computed by a DeMorgan circuit
   of negation width at most `⌊n ^ ε⌋` and size at most `C_up * n ^ (3 - ε / 4)`.
2. (**Lower bound**, Theorem 1.6 + Alon–Boppana): For all sufficiently large `n`, every DeMorgan
   circuit of negation width `w ≤ n ^ ε` computing `CLIQUE(n, 3)` has size at least
   `n ^ (3 - 4 * ε) / 2 ^ 28`. -/
theorem corollary_6_1 :
    ∃ C_up : ℝ, 0 < C_up ∧ ∀ {ε : ℝ}, 0 < ε → ε < 1 / 4 →
      (∀ n : ℕ, 1 ≤ n →
        ∃ C : DeMorganCircuit (edgeCount n) 1,
          (C.size : ℝ) ≤ C_up * (n : ℝ) ^ (3 - ε / 4) ∧
          C.ComputesBool (clique n 3) ∧
          C.HasNegWidth (clique n 3) (Nat.floor ((n : ℝ) ^ ε))) ∧
      (∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ∀ w : ℕ, (w : ℝ) ≤ (n : ℝ) ^ ε →
        ∀ C : DeMorganCircuit (edgeCount n) 1,
          C.ComputesBool (clique n 3) → C.HasNegWidth (clique n 3) w →
          (n : ℝ) ^ (3 - 4 * ε) / 2 ^ 28 ≤ (C.size : ℝ)) := by
  obtain ⟨C₁, hC₁, hA4⟩ := claim_a_4
  refine ⟨C₁, hC₁, fun {ε} hε hε4 => ⟨fun n hn => ?_, ?_⟩⟩
  · obtain ⟨C, hsz, heval, hnw⟩ := hA4 (ε := ε / 2) (by linarith) (by linarith) n hn
    refine ⟨C, ?_, heval, ?_⟩
    · simpa [show (3 : ℝ) - ε / 2 / 2 = 3 - ε / 4 by ring] using hsz
    · simpa [show 2 * (ε / 2) = ε by ring] using hnw
  · obtain ⟨N₀, hlo⟩ := corollary_6_1_lower hε
    exact ⟨N₀, fun n hn w hw => hlo n w hn hw⟩

end ClaimsA3A4

end Papers.lipics_stacs_2019_41
