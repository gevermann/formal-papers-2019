module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sumegha Garg and Jon Schneider, "The Space
   Complexity of Mirror Games", lipics-itcs-2019-36, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2019.36. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2019_36.Defs
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.ZMod.Defs

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.NumberTheory.Bertrand
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import TauCeti.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import TauCeti.RingTheory.Polynomial.PrescribedPowerSums

/-!
# Missing-`k`-Numbers Streaming Algorithm (Lemma 17)

Formalizes Definition 16 and Lemma 17: a deterministic `O(k log N)`-space streaming algorithm
(`Cslib.Streaming.Algorithm`) solving the missing-`k`-numbers problem on `Fin N` using Bertrand's
postulate to pick a prime `q ∈ (N, 2 * N]`, maintaining the first `k` power sums over `ZMod q`,
and recovering the missing elements via Newton's identities (`TauCeti.newtonCoeff`,
`TauCeti.newtonPolynomial`) and root evaluation over `Fin N`.
-/

public section

namespace Papers.lipics_itcs_2019_36

open Finset Polynomial

/-! ### Newton's Identities over Prime Fields `ZMod q` -/

/-- If two sequences `M₁, M₂ : ℕ → K` agree on `1, ..., k`, their Newton coefficients agree on
`0, ..., k`. -/
private theorem newtonCoeff_congr {K : Type*} [Field K] {M₁ M₂ : ℕ → K} {k : ℕ}
    (h : ∀ j, 1 ≤ j → j ≤ k → M₁ j = M₂ j) :
    ∀ j ≤ k, TauCeti.newtonCoeff M₁ j = TauCeti.newtonCoeff M₂ j := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hjk
    rcases eq_or_ne j 0 with rfl | hj0
    · simp
    rw [TauCeti.newtonCoeff_of_ne_zero M₁ hj0, TauCeti.newtonCoeff_of_ne_zero M₂ hj0]
    congr 2
    refine sum_congr rfl fun a ha => ?_
    rw [mem_filter, mem_antidiagonal] at ha
    rw [ih a.1 ha.2 (by omega), h a.2 (by omega) (by omega)]

/-- Over `ZMod q` with `q` prime, the `j`-th Newton coefficient of the power sums of a multiset
`s` equals `s.esymm j` whenever `j < q`. -/
private theorem newtonCoeff_sum_map_pow_zmod {q : ℕ} [Fact q.Prime]
    (s : Multiset (ZMod q)) :
    ∀ j < q, TauCeti.newtonCoeff (fun r => (s.map (· ^ r)).sum) j = s.esymm j := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hjq
    rcases eq_or_ne j 0 with rfl | hj0
    · simp
    have hjne : (j : ZMod q) ≠ 0 := by
      intro h0
      have hdvd : q ∣ j := (ZMod.natCast_eq_zero_iff j q).mp h0
      have hle : q ≤ j := Nat.le_of_dvd (Nat.pos_of_ne_zero hj0) hdvd
      omega
    apply mul_left_cancel₀ hjne
    rw [TauCeti.newtonCoeff_of_ne_zero _ hj0, ← mul_assoc, mul_inv_cancel₀ hjne, one_mul,
      Multiset.mul_esymm_eq_sum]
    congr 1
    refine sum_congr rfl fun a ha => ?_
    rw [mem_filter] at ha
    rw [ih a.1 ha.2 (lt_trans ha.2 hjq)]

/-- Over `ZMod q` with `q` prime, if `s.card < q` and `M` agrees with the first `s.card` power
sums of `s`, then `TauCeti.newtonPolynomial M s.card = (s.map (fun t => X - C t)).prod`. -/
private theorem newtonPolynomial_eq_prod_zmod {q : ℕ} [Fact q.Prime]
    (s : Multiset (ZMod q)) (hs : Multiset.card s < q) (M : ℕ → ZMod q)
    (hM : ∀ j, 1 ≤ j → j ≤ Multiset.card s → M j = (s.map (· ^ j)).sum) :
    TauCeti.newtonPolynomial M (Multiset.card s) = (s.map fun t => X - C t).prod := by
  have hmonic : (s.map fun t => X - C t).prod.Monic :=
    monic_multiset_prod_of_monic _ _ fun t _ => monic_X_sub_C t
  rw [TauCeti.newtonPolynomial_eq_monicOfCoeff, ← TauCeti.Polynomial.monicOfCoeff_coeff hmonic
    (natDegree_multiset_prod_X_sub_C_eq_card s)]
  congr 1
  funext i
  rw [Multiset.prod_X_sub_C_coeff s i.2.le]
  congr 1
  rw [newtonCoeff_congr hM (Multiset.card s - i) (Nat.sub_le _ _),
    newtonCoeff_sum_map_pow_zmod s (Multiset.card s - i) (by omega)]

/-! ### Recovering a Subset of `Fin N` from its Power Sums over `ZMod q` -/

/-- Recover a subset of `Fin N` of cardinality `t` from its first `t` power sums `ps` over
`ZMod q` by evaluating the Newton polynomial at every `x : Fin N`. -/
noncomputable def recoverFromPowerSums (N q t : ℕ) [Fact q.Prime] (ps : ℕ → ZMod q) :
    Finset (Fin N) := by
  classical
  exact univ.filter fun x : Fin N =>
    (TauCeti.newtonPolynomial ps t).eval (x.val : ZMod q) = 0

/-- Exact recovery theorem: if `q` is prime with `N < q`, `T ⊆ Fin N` has cardinality `t`, and
`ps j = ∑ x ∈ T, (x.val : ZMod q) ^ j` for `1 ≤ j ≤ t`, then `recoverFromPowerSums N q t ps = T`.
-/
theorem recoverFromPowerSums_eq {N q t : ℕ} [Fact q.Prime] (hq : N < q)
    {T : Finset (Fin N)} (hT : T.card = t) {ps : ℕ → ZMod q}
    (hps : ∀ j, 1 ≤ j → j ≤ t → ps j = ∑ x ∈ T, (x.val : ZMod q) ^ j) :
    recoverFromPowerSums N q t ps = T := by
  classical
  let s : Multiset (ZMod q) := T.val.map fun x : Fin N => (x.val : ZMod q)
  have hscard : Multiset.card s = t := by
    simp [s, hT]
  have hltq : Multiset.card s < q := by
    rw [hscard, ← hT]
    have hle : T.card ≤ N := by simpa using card_le_univ T
    omega
  have hM : ∀ j, 1 ≤ j → j ≤ Multiset.card s → ps j = (s.map (· ^ j)).sum := by
    intro j hj1 hjt
    rw [hscard] at hjt
    rw [hps j hj1 hjt]
    simp only [s, Multiset.map_map, Function.comp_def]
    rfl
  have hpoly : TauCeti.newtonPolynomial ps t = ∏ x ∈ T, (X - C (x.val : ZMod q)) := by
    rw [← hscard, newtonPolynomial_eq_prod_zmod s hltq ps hM]
    simp only [s, Multiset.map_map, Function.comp_def]
    rfl
  ext y
  simp only [recoverFromPowerSums, mem_filter, mem_univ, true_and, hpoly, eval_prod, eval_sub,
    eval_X, eval_C, prod_eq_zero_iff, sub_eq_zero]
  constructor
  · rintro ⟨x, hxT, hxy⟩
    have hmod := (ZMod.natCast_eq_natCast_iff' y.val x.val q).mp hxy
    rw [Nat.mod_eq_of_lt (lt_trans y.2 hq), Nat.mod_eq_of_lt (lt_trans x.2 hq)] at hmod
    have : y = x := Fin.ext hmod
    rwa [this]
  · intro hyT
    exact ⟨y, hyT, rfl⟩

/-! ### Bertrand Prime Selection and Streaming Algorithm (Lemma 17) -/

/-- A prime `q ∈ (N, 2 * N]` guaranteed by Bertrand's postulate for `N > 0`. -/
noncomputable def bertrandPrime (N : ℕ) (hN : 0 < N) : ℕ :=
  Classical.choose (Nat.exists_prime_lt_and_le_two_mul N hN.ne')

theorem bertrandPrime_prime (N : ℕ) (hN : 0 < N) : (bertrandPrime N hN).Prime :=
  (Classical.choose_spec (Nat.exists_prime_lt_and_le_two_mul N hN.ne')).1

theorem lt_bertrandPrime (N : ℕ) (hN : 0 < N) : N < bertrandPrime N hN :=
  (Classical.choose_spec (Nat.exists_prime_lt_and_le_two_mul N hN.ne')).2.1

theorem bertrandPrime_le_two_mul (N : ℕ) (hN : 0 < N) : bertrandPrime N hN ≤ 2 * N :=
  (Classical.choose_spec (Nat.exists_prime_lt_and_le_two_mul N hN.ne')).2.2

/-- Deterministic streaming algorithm solving the missing-`k`-numbers problem on `Fin N` by
maintaining the first `k` power sums modulo `q = bertrandPrime N hN`. -/
noncomputable def missingKAlgorithm (N k : ℕ) (hN : 0 < N) :
    Cslib.Streaming.Algorithm (Fin k → ZMod (bertrandPrime N hN)) (Fin N) (Finset (Fin N)) :=
  let : Fact (bertrandPrime N hN).Prime := ⟨bertrandPrime_prime N hN⟩
  { init := fun _ => 0
    update := fun st x i => st i + (x.val : ZMod (bertrandPrime N hN)) ^ (i.val + 1)
    output := fun st =>
      recoverFromPowerSums N (bertrandPrime N hN) k fun j =>
        if h : 1 ≤ j ∧ j ≤ k then
          (∑ x : Fin N, (x.val : ZMod (bertrandPrime N hN)) ^ j) - st ⟨j - 1, by omega⟩
        else 0 }

private theorem missingKAlgorithm_stateFrom {N k : ℕ} (hN : 0 < N)
    (st : Fin k → ZMod (bertrandPrime N hN)) (s : List (Fin N)) (i : Fin k) :
    (missingKAlgorithm N k hN).stateFrom st s i =
      st i + (s.map fun x : Fin N => (x.val : ZMod (bertrandPrime N hN)) ^ (i.val + 1)).sum := by
  induction s generalizing st with
  | nil => simp [Cslib.Streaming.Algorithm.stateFrom_nil]
  | cons a t ih =>
    rw [Cslib.Streaming.Algorithm.stateFrom_cons, ih]
    simp [missingKAlgorithm, add_assoc]

/-- Lemma 17 (correctness and `O(k log N)` space bound): For every `N > 0` and `k ≤ N`,
`missingKAlgorithm N k hN` solves the missing-`k`-numbers problem on `Fin N` and uses at most
`k * Nat.clog 2 (2 * N)` bits of memory on streams of any length `m`. -/
theorem lemma17_missingKNumbers {N k : ℕ} (hN : 0 < N) (hk : k ≤ N) :
    SolvesMissingKNumbers N k (missingKAlgorithm N k hN) ∧
    ∀ m : ℕ, (missingKAlgorithm N k hN).SpaceLE m (k * Nat.clog 2 (2 * N)) := by
  have hprime : Fact (bertrandPrime N hN).Prime := ⟨bertrandPrime_prime N hN⟩
  have hq_gt : N < bertrandPrime N hN := lt_bertrandPrime N hN
  have hq_le : bertrandPrime N hN ≤ 2 * N := bertrandPrime_le_two_mul N hN
  refine ⟨?_, ?_⟩
  · intro s hnd hlen
    set q := bertrandPrime N hN
    have hcard_s : s.toFinset.card = N - k := by
      rw [List.toFinset_card_of_nodup hnd, hlen]
    have hTcard : (univ \ s.toFinset).card = k := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hcard_s]
      omega
    have hstate : ∀ i : Fin k,
        (missingKAlgorithm N k hN).state s i =
          ∑ x ∈ s.toFinset, (x.val : ZMod q) ^ (i.val + 1) := by
      intro i
      rw [Cslib.Streaming.Algorithm.state, missingKAlgorithm_stateFrom]
      have hinit : (missingKAlgorithm N k hN).init i = 0 := rfl
      rw [hinit, zero_add, ← List.sum_toFinset _ hnd]
    change recoverFromPowerSums N q k _ = univ \ s.toFinset
    apply recoverFromPowerSums_eq hq_gt hTcard
    intro j hj1 hjk
    rw [dite_eq_left ⟨hj1, hjk⟩, hstate ⟨j - 1, by omega⟩]
    have hj_eq : j - 1 + 1 = j := by omega
    rw [hj_eq]
    have hsplit : (∑ x ∈ univ \ s.toFinset, (x.val : ZMod q) ^ j) +
        (∑ x ∈ s.toFinset, (x.val : ZMod q) ^ j) = ∑ x : Fin N, (x.val : ZMod q) ^ j := by
      rw [← sum_union disjoint_sdiff_self_left, sdiff_union_of_subset (subset_univ _)]
    exact (eq_sub_of_add_eq hsplit).symm
  · intro m
    have hne : NeZero (bertrandPrime N hN) := ⟨(bertrandPrime_prime N hN).ne_zero⟩
    apply Cslib.Streaming.Algorithm.spaceLE_of_card_le
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, mul_comm k (Nat.clog 2 (2 * N)), pow_mul]
    exact Nat.pow_le_pow_left (hq_le.trans (Nat.le_pow_clog (b := 2) (by norm_num) (2 * N))) k

end Papers.lipics_itcs_2019_36

end
