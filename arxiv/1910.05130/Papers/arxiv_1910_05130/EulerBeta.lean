module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinfa Cheng, "On the Definitions of
   Fractional Sum and Difference on Non-uniform Lattices", arXiv:1910.05130 (v1),
   https://arxiv.org/abs/1910.05130. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1910_05130.Lattices
public import Papers.arxiv_1910_05130.ModQGamma
public import Papers.arxiv_1910_05130.GenPower
public import Papers.arxiv_1910_05130.EulerBetaPochhammer

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Complex-Order Euler Beta Formula on Non-uniform Lattices

Complex-order shifted and unshifted Euler Beta formulas on non-uniform lattices and intended-domain
non-vacuity witnesses from Jinfa Cheng, *On the Definitions of Fractional Sum and Difference on
Non-uniform Lattices* (`arXiv:1910.05130v1`, Section 3).

## Main declarations

* `Papers.«arxiv-1910.05130».eulerBeta_nabla_shift`,
  `Papers.«arxiv-1910.05130».eulerBeta_nabla_shift_self`,
  `Papers.«arxiv-1910.05130».eulerBeta_nabla`,
  `Papers.«arxiv-1910.05130».eulerBeta_nabla_shift_of_re_pos`,
  `Papers.«arxiv-1910.05130».eulerBeta_nabla_of_re_pos`: Complex-order shifted and unshifted
  Euler Beta formulas on non-uniform lattices.
* `Papers.«arxiv-1910.05130».eulerBeta_witness_standardQuadratic`,
  `Papers.«arxiv-1910.05130».eulerBeta_witness_standardQQuadratic`: Joint non-vacuity witnesses on
  `standardQuadratic` and `standardQQuadratic`.

## Source correspondence

* `main.tex` (`arXiv:1910.05130v1`):
  - Section 3 Theorem (`\label{eulerbeta}`, L735–1033): `eulerBeta_nabla_shift`,
    `eulerBeta_nabla_shift_self`, `eulerBeta_nabla`, `eulerBeta_nabla_shift_of_re_pos`,
    `eulerBeta_nabla_of_re_pos`.

## Formalization notes

* `\label{eulerbeta}` (L735–1033): stated for all `α, β ∈ ℂ` without excluding Gamma-pole
  singularities, requiring `z ≠ a` when `α + β = 0` (`0 ≠ 1`), or guarding against zeros of
  `[2a + ν + 2 + c']_L`, `[2a + ν + 2 + β + c']_L`, and `[2a + ν + 2 - α + c']_L` (e.g. on
  `standardQuadratic` at `a = -1, z = 0, α = β = 1/2`, LHS `= 0 ≠ -1/2 =` RHS). The general
  complex theorems include the sharp `latticeNonPole` hypotheses and `α + β ≠ 0` at `z = a`.
-/

public section

namespace Papers.arxiv_1910_05130

open Finset

/-! ## Complex-order Euler Beta theorems and non-vacuity witnesses -/

section ComplexEulerBeta

private lemma genPower_self_succ_local (L : NonuniformLattice) (ν a : ℂ) (k : ℕ) :
    genPower L ν a a ((k + 1 : ℕ) : ℂ) = 0 := by
  rw [genPower_natCast]
  exact Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.succ_pos k)) (by simp)

/-- Shifted Euler Beta formula on non-uniform lattices for complex orders `α, β` at
`z = a + (n + 1 : ℕ)` under non-pole guards. -/
theorem eulerBeta_nabla_shift (L : NonuniformLattice) (ν a α β : ℂ) (n : ℕ)
    (hβ : latticeNonPole L β) (hα : latticeNonPole L (α + 1))
    (hαβ : latticeNonPole L (α + β + 1))
    (hu : latticeNonPole L (2 * a + ν + 2 + latticeAsym L))
    (huβ : latticeNonPole L (2 * a + ν + 2 + β + latticeAsym L))
    (huα : latticeNonPole L (2 * a + ν + 2 - α + latticeAsym L)) :
    let z := a + (n + 1 : ℕ)
    nablaInt L (ν + 1)
        (fun t ↦ (genPower L (ν + β) z (t - 1) (β - 1) / latticeGamma L β) *
          (genPower L ν t a α / latticeGamma L (α + 1))) a z =
      genPower L (ν + β) z a (α + β) / latticeGamma L (α + β + 1) := by
  intro z
  let N : ℕ := n + 1
  let u : ℂ := 2 * a + ν + 1 + latticeAsym L
  have hz : z = a + N := rfl
  have hu1 : latticeNonPole L (u + 1) := by
    convert hu using 1; dsimp [u]; ring
  have huβ1 : latticeNonPole L (u + 1 + β) := by
    convert huβ using 1; dsimp [u]; ring
  have huα1 : latticeNonPole L (u + 1 - α) := by
    convert huα using 1; dsimp [u]; ring
  have huNβ : latticeNonPole L (u + N + β) := by
    convert huβ1.shift_nat n using 1; dsimp [N]; push_cast; ring
  have huNα : latticeNonPole L (u + N - α) := by
    convert huα1.shift_nat n using 1; dsimp [N]; push_cast; ring
  have hPoch_u : latticePochhammer L (u + 1) (2 * N - 1) ≠ 0 :=
    latticePochhammer_ne_zero fun j _ ↦ hu1 j
  have hg_β : latticeGamma L β ≠ 0 := latticeGamma_ne_zero hβ
  have hg_α : latticeGamma L (α + 1) ≠ 0 := latticeGamma_ne_zero hα
  have hg_αβ : latticeGamma L (α + β + 1) ≠ 0 := latticeGamma_ne_zero hαβ
  have hg_uNα : latticeGamma L (u + N - α) ≠ 0 := latticeGamma_ne_zero huNα
  have hsc : (latticeScale L) ^ (β - 1) * (latticeScale L) ^ α * latticeScale L =
      (latticeScale L) ^ (α + β) := by
    have hne := latticeScale_ne_zero L
    conv_rhs => rw [show α + β = (β - 1) + (α + 1) by ring, Complex.cpow_add _ _ hne,
      Complex.cpow_add _ _ hne, Complex.cpow_one]
    ring
  rw [hz, nablaInt_add_nat]
  have hsum_term : ∀ k ∈ Finset.range N,
      ((genPower L (ν + β) (a + N) (a + 1 + k - 1) (β - 1) / latticeGamma L β) *
          (genPower L ν (a + 1 + k) a α / latticeGamma L (α + 1))) *
        bwdDiff (L.shift (ν + 1)) (a + 1 + k) =
      ((latticeScale L) ^ (α + β) * (latticeGamma L (u + N + β) / latticeGamma L (u + N - α)) /
          latticePochhammer L (u + 1) (2 * N - 1)) *
        ((latticePochhammer L β (N - 1 - k) / latticeFactorial L (N - 1 - k)) *
          (latticePochhammer L (α + 1) k / latticeFactorial L k) *
          latticeNum L (u + 2 * k + 1) *
          latticePochhammer L (u + 1) k *
          latticePochhammer L (u + N + k + 1) (N - 1 - k) *
          latticePochhammer L (u + N + β) k *
          latticePochhammer L (u + k + 1 - α) (N - 1 - k)) := by
    intro k hk
    have hkN : k < N := Finset.mem_range.mp hk
    have hkN1 : k ≤ N - 1 := by omega
    have hN1 : 1 ≤ N := by omega
    rw [show a + 1 + (k : ℂ) - 1 = a + k by ring]
    have hreg1 : latticeNonPole L ((a + N) - (a + k)) ∧
        latticeNonPole L ((a + N) - (a + k) + (β - 1)) ∧
        latticeNonPole L ((a + N) + (a + k) + (ν + β) + latticeAsym L + 1) ∧
        latticeNonPole L ((a + N) + (a + k) + (ν + β) - (β - 1) + latticeAsym L + 1) := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [show (a + N) - (a + k) = ((N - 1 - k + 1 : ℕ) : ℂ) by
          push_cast; rw [Nat.cast_sub hkN1, Nat.cast_sub hN1, Nat.cast_one]; ring]
        exact latticeNonPole_natCast_succ L (N - 1 - k)
      · rw [show (a + N) - (a + k) + (β - 1) = β + (N - 1 - k : ℕ) by
          rw [Nat.cast_sub hkN1, Nat.cast_sub hN1, Nat.cast_one]; ring]
        exact hβ.shift_nat (N - 1 - k)
      · rw [show (a + N) + (a + k) + (ν + β) + latticeAsym L + 1 =
            (u + 1 + β) + ((n + k : ℕ) : ℂ) by dsimp [u, N]; push_cast; ring]
        exact huβ1.shift_nat (n + k)
      · rw [show (a + N) + (a + k) + (ν + β) - (β - 1) + latticeAsym L + 1 =
            (u + 1) + ((N + k : ℕ) : ℂ) by dsimp [u]; push_cast; ring]
        exact hu1.shift_nat (N + k)
    have hreg2 : latticeNonPole L ((a + 1 + k) - a) ∧
        latticeNonPole L ((a + 1 + k) - a + α) ∧
        latticeNonPole L ((a + 1 + k) + a + ν + latticeAsym L + 1) ∧
        latticeNonPole L ((a + 1 + k) + a + ν - α + latticeAsym L + 1) := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [show (a + 1 + (k : ℂ)) - a = ((k + 1 : ℕ) : ℂ) by push_cast; ring]
        exact latticeNonPole_natCast_succ L k
      · rw [show (a + 1 + (k : ℂ)) - a + α = (α + 1) + k by ring]
        exact hα.shift_nat k
      · rw [show (a + 1 + (k : ℂ)) + a + ν + latticeAsym L + 1 = (u + 1) + k by
          dsimp [u]; ring]
        exact hu1.shift_nat k
      · rw [show (a + 1 + (k : ℂ)) + a + ν - α + latticeAsym L + 1 = (u + 1 - α) + k by
          dsimp [u]; ring]
        exact huα1.shift_nat k
    rw [genPower_eq_gammaRatio L (ν + β) (a + N) (a + k) (β - 1) (Or.inr hreg1),
      genPower_eq_gammaRatio L ν (a + 1 + k) a α (Or.inr hreg2),
      bwdDiff_shift_eq_latticeScale_mul]
    rw [show (a + N) - (a + k) + (β - 1) = β + (N - 1 - k : ℕ) by
        rw [Nat.cast_sub hkN1, Nat.cast_sub hN1, Nat.cast_one]; ring,
      show (a + N) - (a + k) = ((N - 1 - k + 1 : ℕ) : ℂ) by
        push_cast; rw [Nat.cast_sub hkN1, Nat.cast_sub hN1, Nat.cast_one]; ring,
      show (a + N) + (a + k) + (ν + β) + latticeAsym L + 1 = (u + N + β) + k by
        dsimp [u]; ring,
      show (a + N) + (a + k) + (ν + β) - (β - 1) + latticeAsym L + 1 = (u + k + 1) + N by
        dsimp [u]; ring,
      show (a + 1 + (k : ℂ)) - a + α = (α + 1) + k by ring,
      show (a + 1 + (k : ℂ)) - a = ((k + 1 : ℕ) : ℂ) by push_cast; ring,
      show (a + 1 + (k : ℂ)) + a + ν + latticeAsym L + 1 = u + k + 1 by dsimp [u]; ring,
      show (a + 1 + (k : ℂ)) + a + ν - α + latticeAsym L + 1 = u + k + 1 - α by dsimp [u]; ring,
      show 2 * (a + 1 + (k : ℂ)) + (ν + 1) - 1 + latticeAsym L = u + 2 * k + 1 by dsimp [u]; ring]
    have hgr1 := latticeGamma_add_nat_div_latticeGamma (N - 1 - k) hβ
    have hgr2 := latticeGamma_add_nat_div_latticeGamma k hα
    have hgn1 : latticeGamma L ((N - 1 - k + 1 : ℕ) : ℂ) = latticeFactorial L (N - 1 - k) :=
      latticeGamma_natCast_add_one L (N - 1 - k)
    have hgn2 : latticeGamma L ((k + 1 : ℕ) : ℂ) = latticeFactorial L k :=
      latticeGamma_natCast_add_one L k
    have hguβ : latticeGamma L (u + N + β + k) =
        latticePochhammer L (u + N + β) k * latticeGamma L (u + N + β) :=
      latticeGamma_add_nat k fun j _ ↦ huNβ j
    have hgu : latticeGamma L (u + k + 1 + N) =
        latticePochhammer L (u + k + 1) N * latticeGamma L (u + k + 1) :=
      latticeGamma_add_nat N fun j _ ↦ by
        convert hu1.shift_nat k j using 2; ring
    have hguα : latticeGamma L (u + N - α) =
        latticePochhammer L (u + k + 1 - α) (N - 1 - k) * latticeGamma L (u + k + 1 - α) := by
      have h : latticeGamma L ((u + 1 - α + k) + ((N - 1 - k : ℕ) : ℂ)) =
          latticePochhammer L (u + 1 - α + k) (N - 1 - k) * latticeGamma L (u + 1 - α + k) :=
        latticeGamma_add_nat (N - 1 - k) fun j _ ↦ huα1.shift_nat k j
      rw [show u + 1 - α + (k : ℂ) = u + k + 1 - α by ring] at h
      rwa [show u + k + 1 - α + ((N - 1 - k : ℕ) : ℂ) = u + N - α by
        rw [Nat.cast_sub hkN1, Nat.cast_sub hN1, Nat.cast_one]; ring] at h
    have hpoch_u_split :
        latticePochhammer L (u + 1) (2 * N - 1) =
          latticePochhammer L (u + 1) k * latticePochhammer L (u + k + 1) N *
            latticePochhammer L (u + N + k + 1) (N - 1 - k) := by
      rw [show 2 * N - 1 = k + N + (N - 1 - k) by omega,
        latticePochhammer_add, latticePochhammer_add,
        show u + 1 + (k : ℂ) = u + k + 1 by ring,
        show u + 1 + ((k + N : ℕ) : ℂ) = u + N + k + 1 by push_cast; ring]
    have hp_u1 : latticePochhammer L (u + 1) k ≠ 0 :=
      fun h0 ↦ hPoch_u (by rw [hpoch_u_split, h0, zero_mul, zero_mul])
    have hp_uNk : latticePochhammer L (u + N + k + 1) (N - 1 - k) ≠ 0 :=
      fun h0 ↦ hPoch_u (by rw [hpoch_u_split, h0, mul_zero])
    have hg_uk1 : latticeGamma L (u + k + 1) ≠ 0 :=
      latticeGamma_ne_zero (by convert hu1.shift_nat k using 1; ring)
    have hg_uk1α : latticeGamma L (u + k + 1 - α) ≠ 0 :=
      latticeGamma_ne_zero (by convert huα1.shift_nat k using 1; ring)
    have hp_ukN : latticePochhammer L (u + k + 1) N ≠ 0 :=
      latticePochhammer_ne_zero fun j _ ↦ by convert hu1.shift_nat k j using 2; ring
    have hfnk : latticeFactorial L (N - 1 - k) ≠ 0 := latticeFactorial_ne_zero L (N - 1 - k)
    have hfk : latticeFactorial L k ≠ 0 := latticeFactorial_ne_zero L k
    have hp_ne : latticePochhammer L (u + k + 1 - α) (N - 1 - k) ≠ 0 :=
      latticePochhammer_ne_zero fun j _ ↦ by convert huα1.shift_nat k j using 2; ring
    rw [hgn1, hgn2, hguβ, hgu, ← hgr1, ← hgr2, hpoch_u_split, hguα, ← hsc]
    field_simp [hg_β, hg_α, hg_uk1, hg_uk1α, hp_ukN, hp_u1, hp_uNk, hfnk, hfk, hp_ne]
  rw [Finset.sum_congr rfl hsum_term, ← Finset.mul_sum, ← eulerBetaPochLHS_def,
    eulerBetaPoch_eq L (by omega : 1 ≤ N) u α β, eulerBetaPochRHS_def]
  have hregR : latticeNonPole L ((a + N) - a) ∧
      latticeNonPole L ((a + N) - a + (α + β)) ∧
      latticeNonPole L ((a + N) + a + (ν + β) + latticeAsym L + 1) ∧
      latticeNonPole L ((a + N) + a + (ν + β) - (α + β) + latticeAsym L + 1) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [show (a + N) - a = (N : ℂ) by ring]; exact latticeNonPole_natCast_succ L n
    · rw [show (a + N) - a + (α + β) = (α + β + 1) + n by dsimp [N]; push_cast; ring]
      exact hαβ.shift_nat n
    · rw [show (a + N) + a + (ν + β) + latticeAsym L + 1 = (u + 1 + β) + n by
        dsimp [u, N]; push_cast; ring]
      exact huβ1.shift_nat n
    · rw [show (a + N) + a + (ν + β) - (α + β) + latticeAsym L + 1 = (u + 1 - α) + n by
        dsimp [u, N]; push_cast; ring]
      exact huα1.shift_nat n
  rw [genPower_eq_gammaRatio L (ν + β) (a + N) a (α + β) (Or.inr hregR),
    show (a + N) - a + (α + β) = (α + β + 1) + (N - 1 : ℕ) by
      dsimp [N]; push_cast; ring,
    show (a + N) - a = ((N - 1 + 1 : ℕ) : ℂ) by dsimp [N]; push_cast; ring,
    show (a + N) + a + (ν + β) + latticeAsym L + 1 = u + N + β by dsimp [u]; ring,
    show (a + N) + a + (ν + β) - (α + β) + latticeAsym L + 1 = u + N - α by dsimp [u]; ring,
    ← latticeGamma_add_nat_div_latticeGamma (N - 1) hαβ,
    latticeGamma_natCast_add_one L (N - 1)]
  have hfn : latticeFactorial L (N - 1) ≠ 0 := latticeFactorial_ne_zero L (N - 1)
  field_simp [hPoch_u, hg_αβ, hg_uNα, hfn]

/-- Degenerate `z = a` endpoint of the shifted Euler Beta formula when `α + β ≠ 0`. -/
theorem eulerBeta_nabla_shift_self (L : NonuniformLattice) (ν a α β : ℂ)
    (hαβ : latticeNonPole L (α + β + 1)) (hsum : α + β ≠ 0) :
    nablaInt L (ν + 1)
        (fun t ↦ (genPower L (ν + β) a (t - 1) (β - 1) / latticeGamma L β) *
          (genPower L ν t a α / latticeGamma L (α + 1))) a a =
      genPower L (ν + β) a a (α + β) / latticeGamma L (α + β + 1) := by
  rw [nablaInt_self]
  symm
  refine div_eq_zero_iff.mpr (Or.inl ?_)
  by_cases hpos : ∃ k : ℕ, α + β = k
  · rcases hpos with ⟨k, hk⟩
    cases k with
    | zero => exact absurd (by simpa using hk) hsum
    | succ k => rw [hk]; exact genPower_self_succ_local L (ν + β) a k
  · have hnotint : ∀ k : ℤ, α + β ≠ k := by
      intro k hk
      rcases Int.eq_nat_or_neg k with ⟨m, rfl | rfl⟩
      · exact hpos ⟨m, by simpa using hk⟩
      · cases m with
        | zero => exact hsum (by simpa using hk)
        | succ m =>
          have h0 : latticeNum L ((α + β + 1) + m) = 0 := by
            rw [show (α + β + 1) + m = 0 by rw [hk]; push_cast; ring, latticeNum_zero]
          exact hαβ m h0
    rw [genPower_of_not_int L (ν + β) a a hnotint, sub_self]
    have hg0 : latticeGamma L 0 = 0 := by
      simpa using latticeGamma_neg_nat_eq_zero L 0
    simp [hg0]

/-- Unshifted Euler Beta formula on non-uniform lattices (`ν = 0`). -/
theorem eulerBeta_nabla (L : NonuniformLattice) (a α β : ℂ) (n : ℕ)
    (hβ : latticeNonPole L β) (hα : latticeNonPole L (α + 1))
    (hαβ : latticeNonPole L (α + β + 1))
    (hu : latticeNonPole L (2 * a + 2 + latticeAsym L))
    (huβ : latticeNonPole L (2 * a + 2 + β + latticeAsym L))
    (huα : latticeNonPole L (2 * a + 2 - α + latticeAsym L)) :
    let z := a + (n + 1 : ℕ)
    nablaInt L 1
        (fun t ↦ (genPower L β z (t - 1) (β - 1) / latticeGamma L β) *
          (genPower L 0 t a α / latticeGamma L (α + 1))) a z =
      genPower L β z a (α + β) / latticeGamma L (α + β + 1) := by
  simpa using eulerBeta_nabla_shift L 0 a α β n hβ hα hαβ
    (by simpa using hu) (by simpa using huβ) (by simpa using huα)

/-- Shifted Euler Beta formula on non-uniform lattices when `0 < α.re` and `0 < β.re`. -/
theorem eulerBeta_nabla_shift_of_re_pos (L : NonuniformLattice) (ν a α β : ℂ) (n : ℕ)
    (hα : 0 < α.re) (hβ : 0 < β.re)
    (hu : latticeNonPole L (2 * a + ν + 2 + latticeAsym L))
    (huβ : latticeNonPole L (2 * a + ν + 2 + β + latticeAsym L))
    (huα : latticeNonPole L (2 * a + ν + 2 - α + latticeAsym L)) :
    let z := a + (n + 1 : ℕ)
    nablaInt L (ν + 1)
        (fun t ↦ (genPower L (ν + β) z (t - 1) (β - 1) / latticeGamma L β) *
          (genPower L ν t a α / latticeGamma L (α + 1))) a z =
      genPower L (ν + β) z a (α + β) / latticeGamma L (α + β + 1) := by
  refine eulerBeta_nabla_shift L ν a α β n
    (latticeNonPole_of_re_pos L hβ)
    (latticeNonPole_of_re_pos L (by simp; linarith))
    (latticeNonPole_of_re_pos L (by simp; linarith)) hu huβ huα

/-- Unshifted Euler Beta formula on non-uniform lattices when `0 < α.re` and `0 < β.re`. -/
theorem eulerBeta_nabla_of_re_pos (L : NonuniformLattice) (a α β : ℂ) (n : ℕ)
    (hα : 0 < α.re) (hβ : 0 < β.re)
    (hu : latticeNonPole L (2 * a + 2 + latticeAsym L))
    (huβ : latticeNonPole L (2 * a + 2 + β + latticeAsym L))
    (huα : latticeNonPole L (2 * a + 2 - α + latticeAsym L)) :
    let z := a + (n + 1 : ℕ)
    nablaInt L 1
        (fun t ↦ (genPower L β z (t - 1) (β - 1) / latticeGamma L β) *
          (genPower L 0 t a α / latticeGamma L (α + 1))) a z =
      genPower L β z a (α + β) / latticeGamma L (α + β + 1) := by
  simpa using eulerBeta_nabla_shift_of_re_pos L 0 a α β n hα hβ
    (by simpa using hu) (by simpa using huβ) (by simpa using huα)

/-! ### Joint non-vacuity witnesses -/

/-- Joint non-vacuity witness on `standardQuadratic` at `a = 1, ν = 0, α = 1/2, β = 1/3, n = 1`
with nonvanishing evaluation. -/
theorem eulerBeta_witness_standardQuadratic :
    let z := (1 : ℂ) + (1 + 1 : ℕ)
    nablaInt standardQuadratic 1
        (fun t ↦ (genPower standardQuadratic (1 / 3) z (t - 1) ((1 / 3 : ℂ) - 1) /
            latticeGamma standardQuadratic (1 / 3)) *
          (genPower standardQuadratic 0 t 1 (1 / 2) /
            latticeGamma standardQuadratic ((1 / 2 : ℂ) + 1))) 1 z =
      genPower standardQuadratic (1 / 3) z 1 ((1 / 2 : ℂ) + 1 / 3) /
        latticeGamma standardQuadratic ((1 / 2 : ℂ) + 1 / 3 + 1) ∧
      genPower standardQuadratic (1 / 3) z 1 ((1 / 2 : ℂ) + 1 / 3) /
        latticeGamma standardQuadratic ((1 / 2 : ℂ) + 1 / 3 + 1) ≠ 0 := by
  have hasym : latticeAsym standardQuadratic = 0 := by
    rw [standardQuadratic_def, latticeAsym_quadratic, zero_div]
  have hu : latticeNonPole standardQuadratic (2 * 1 + 2 + latticeAsym standardQuadratic) :=
    latticeNonPole_of_re_pos _ (by rw [hasym]; norm_num)
  have huβ : latticeNonPole standardQuadratic
      (2 * 1 + 2 + (1 / 3 : ℂ) + latticeAsym standardQuadratic) :=
    latticeNonPole_of_re_pos _ (by rw [hasym]; norm_num)
  have huα : latticeNonPole standardQuadratic
      (2 * 1 + 2 - (1 / 2 : ℂ) + latticeAsym standardQuadratic) :=
    latticeNonPole_of_re_pos _ (by rw [hasym]; norm_num)
  refine ⟨eulerBeta_nabla_of_re_pos standardQuadratic 1 (1 / 2) (1 / 3) 1
    (by norm_num) (by norm_num) hu huβ huα, ?_⟩
  have hg1 : latticeGamma standardQuadratic ((1 / 2 : ℂ) + 1 / 3 + 1) ≠ 0 :=
    latticeGamma_ne_zero (latticeNonPole_of_re_pos _ (by norm_num))
  have hgp : genPower standardQuadratic (1 / 3) ((1 : ℂ) + (1 + 1 : ℕ)) 1
      ((1 / 2 : ℂ) + 1 / 3) ≠ 0 := by
    rw [genPower_standardQuadratic _ _ _ _ (Or.inl fun k hk ↦ by
      have hre := congrArg Complex.re hk
      norm_num at hre
      have : ((k : ℤ) : ℝ) = 5 / 6 := by linarith
      have : (6 : ℝ) * k = 5 := by linarith
      have h6 : (6 : ℤ) * k = 5 := by exact_mod_cast this
      omega)]
    refine div_ne_zero (mul_ne_zero (Complex.Gamma_ne_zero_of_re_pos (by norm_num))
      (Complex.Gamma_ne_zero_of_re_pos (by norm_num)))
      (mul_ne_zero (Complex.Gamma_ne_zero_of_re_pos (by norm_num))
        (Complex.Gamma_ne_zero_of_re_pos (by norm_num)))
  exact div_ne_zero hgp hg1

/-- Joint non-vacuity witness on `standardQQuadratic (1 / 2)` at
`a = 1, ν = 0, α = 1/2, β = 1/3, n = 1` with nonvanishing evaluation. -/
theorem eulerBeta_witness_standardQQuadratic :
    let L := standardQQuadratic (1 / 2) (by norm_num) (by norm_num)
    let z := (1 : ℂ) + (1 + 1 : ℕ)
    nablaInt L 1
        (fun t ↦ (genPower L (1 / 3) z (t - 1) ((1 / 3 : ℂ) - 1) / latticeGamma L (1 / 3)) *
          (genPower L 0 t 1 (1 / 2) / latticeGamma L ((1 / 2 : ℂ) + 1))) 1 z =
      genPower L (1 / 3) z 1 ((1 / 2 : ℂ) + 1 / 3) /
        latticeGamma L ((1 / 2 : ℂ) + 1 / 3 + 1) ∧
      genPower L (1 / 3) z 1 ((1 / 2 : ℂ) + 1 / 3) /
        latticeGamma L ((1 / 2 : ℂ) + 1 / 3 + 1) ≠ 0 := by
  intro L z
  have hasym : latticeAsym L = 0 := by
    dsimp [L]
    rw [standardQQuadratic_def, latticeAsym_qQuadratic, div_self (by norm_num), Complex.log_one,
      zero_div]
  have hu : latticeNonPole L (2 * 1 + 2 + latticeAsym L) :=
    latticeNonPole_of_re_pos _ (by rw [hasym]; norm_num)
  have huβ : latticeNonPole L (2 * 1 + 2 + (1 / 3 : ℂ) + latticeAsym L) :=
    latticeNonPole_of_re_pos _ (by rw [hasym]; norm_num)
  have huα : latticeNonPole L (2 * 1 + 2 - (1 / 2 : ℂ) + latticeAsym L) :=
    latticeNonPole_of_re_pos _ (by rw [hasym]; norm_num)
  refine ⟨eulerBeta_nabla_of_re_pos L 1 (1 / 2) (1 / 3) 1
    (by norm_num) (by norm_num) hu huβ huα, ?_⟩
  have hg_den : latticeGamma L ((1 / 2 : ℂ) + 1 / 3 + 1) ≠ 0 :=
    latticeGamma_ne_zero (latticeNonPole_of_re_pos _ (by norm_num))
  have hnotint : ∀ k : ℤ, (1 / 2 : ℂ) + 1 / 3 ≠ k := fun k hk ↦ by
    have hre := congrArg Complex.re hk
    norm_num at hre
    have h6 : (6 : ℤ) * k = 5 := by exact_mod_cast (by linarith : (6 : ℝ) * k = 5)
    omega
  rw [genPower_of_not_int L (1 / 3) z 1 hnotint]
  refine div_ne_zero (div_ne_zero
    (mul_ne_zero (latticeScale_cpow_ne_zero L _) (mul_ne_zero
      (latticeGamma_ne_zero (latticeNonPole_of_re_pos _ (by dsimp [z]; norm_num)))
      (latticeGamma_ne_zero (latticeNonPole_of_re_pos _ (by dsimp [z]; rw [hasym]; norm_num)))))
    (mul_ne_zero
      (latticeGamma_ne_zero (latticeNonPole_of_re_pos _ (by dsimp [z]; norm_num)))
      (latticeGamma_ne_zero (latticeNonPole_of_re_pos _ (by dsimp [z]; rw [hasym]; norm_num)))))
    hg_den

end ComplexEulerBeta

end Papers.arxiv_1910_05130
