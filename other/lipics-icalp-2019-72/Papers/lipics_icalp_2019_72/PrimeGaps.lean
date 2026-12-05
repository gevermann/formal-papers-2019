module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pavel Hrubeš, Sivaramakrishnan Natarajan
   Ramamoorthy, Anup Rao, and Amir Yehudayoff, "Lower Bounds on Balancing Sets and Depth-2
   Threshold Circuits", lipics-icalp-2019-72, DOI: https://doi.org/10.4230/LIPIcs.ICALP.2019.72.
   Original paper copyright (c) the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Nat.Prime.Defs

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.LSeries.WeakPNT
import Mathlib.Tactic.Linarith

/-!
# Largest Prime Below `n` (`μ(n)`) and Asymptotic Prime-Gap Bounds

Defines `largestPrimeLe n` ($\mu(n)$, the largest prime $p \le n$, returning `0` for $n < 2$),
proves its basic arithmetic properties and Bertrand's bound `n / 2 < largestPrimeLe n` for `2 ≤ n`,
and derives the unconditional asymptotic bound `(1 - ε) * n ≤ largestPrimeLe n` (i.e.
$\mu(n) \ge n - o(n)$) from Mathlib's Weak Prime Number Theorem
(`Nat.eventually_exists_prime_mem_Ioc_sub`).
-/

public section

namespace Papers.lipics_icalp_2019_72

open Finset Filter

/-- The largest prime `p ≤ n` (`μ(n)` in the paper), returning `0` when `n < 2`. -/
@[expose] def largestPrimeLe (n : ℕ) : ℕ :=
  ((Finset.range (n + 1)).filter Nat.Prime).sup id

/-- `largestPrimeLe n ≤ n` for all `n`. -/
theorem largestPrimeLe_le (n : ℕ) : largestPrimeLe n ≤ n := by
  unfold largestPrimeLe
  refine Finset.sup_le fun p hp => ?_
  rw [Finset.mem_filter, Finset.mem_range] at hp
  dsimp
  omega

/-- Every prime `p ≤ n` satisfies `p ≤ largestPrimeLe n`. -/
theorem le_largestPrimeLe {n p : ℕ} (hp : p.Prime) (hpn : p ≤ n) :
    p ≤ largestPrimeLe n := by
  unfold largestPrimeLe
  have hmem : p ∈ (Finset.range (n + 1)).filter Nat.Prime := by
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, hp⟩
  exact Finset.le_sup (f := id) hmem

/-- For `2 ≤ n`, `largestPrimeLe n` is prime. -/
theorem largestPrimeLe_prime {n : ℕ} (hn : 2 ≤ n) : (largestPrimeLe n).Prime := by
  have hne : ((Finset.range (n + 1)).filter Nat.Prime).Nonempty :=
    ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Nat.prime_two⟩⟩
  have hmem : largestPrimeLe n ∈ (Finset.range (n + 1)).filter Nat.Prime := by
    unfold largestPrimeLe
    obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup _ hne id
    simpa [hmax] using hm
  exact (Finset.mem_filter.mp hmem).2

/-- When `p` is prime, `largestPrimeLe p = p`. -/
theorem largestPrimeLe_of_prime {p : ℕ} (hp : p.Prime) : largestPrimeLe p = p :=
  le_antisymm (largestPrimeLe_le p) (le_largestPrimeLe hp le_rfl)

/-- By Bertrand's postulate, `n / 2 < largestPrimeLe n` for every `n ≥ 2`. -/
theorem div_two_lt_largestPrimeLe {n : ℕ} (hn : 2 ≤ n) : n / 2 < largestPrimeLe n := by
  have hpos : n / 2 ≠ 0 := by omega
  obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (n / 2) hpos
  have hpn : p ≤ n := by omega
  exact lt_of_lt_of_le hlt (le_largestPrimeLe hp hpn)

/-- By the Weak Prime Number Theorem (`Nat.eventually_exists_prime_mem_Ioc_sub`), for every
`ε > 0`, eventually `(1 - ε) * n ≤ largestPrimeLe n`. -/
theorem eventually_largestPrimeLe_ge {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (1 - ε) * (n : ℝ) ≤ (largestPrimeLe n : ℝ) := by
  have hev := Nat.eventually_exists_prime_mem_Ioc_sub hε
  rw [Filter.eventually_atTop] at hev
  rcases hev with ⟨X, hX⟩
  refine ⟨max 2 (Nat.ceil X), fun n hn => ?_⟩
  have hXn : X ≤ (n : ℝ) :=
    le_trans (Nat.le_ceil X) (by exact_mod_cast le_trans (le_max_right _ _) hn)
  obtain ⟨p, hp, hlo, hhi⟩ := hX (n : ℝ) hXn
  have hpn : p ≤ n := by exact_mod_cast hhi
  have hple : (p : ℝ) ≤ (largestPrimeLe n : ℝ) := by
    exact_mod_cast le_largestPrimeLe hp hpn
  linarith

end Papers.lipics_icalp_2019_72
