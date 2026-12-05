module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tai Do Duc, Bernhard Schmidt, "Unique
   Differences in Symmetric Subsets of $\mathbb{F}_p$", arXiv:1902.05195 (v1),
   https://arxiv.org/abs/1902.05195. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.GroupTheory.OrderOfElement
public import Papers.arxiv_1902_05195.CyclotomicMean

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.ZMod.Units
import Mathlib.Tactic
import Papers.arxiv_1902_05195.CyclotomicGalois
import Papers.arxiv_1902_05195.Defs
import Papers.arxiv_1902_05195.MainTheorem

/-!
# Application to Weil Numbers

This module completes Section 7 of *Unique Differences in Symmetric Subsets of $\mathbb{F}_p$*,
proving Theorem 7.2 (field descent for $q^b$-Weil numbers in $\mathbb{Z}[\zeta_{pr}]$) via
Cassels's identity, the cyclotomic group-ring kernel, and Theorem 1.2, together with the paper's
worked example ($p = 107$, $q = 2$, $n = 8$) and explicit non-vacuity witnesses showing that the
hypotheses of Theorem 7.2 are jointly satisfiable on genuine non-trivial Weil numbers.

## Main declarations

- `Papers.arxiv_1902_05195.weil_field_descent`: Theorem 7.2: for distinct primes
  $p, q$, positive integers $r, b$ with $\gcd(r, pq) = 1$, $n = q^b$, even multiplicative order
  $\mathrm{ord}_p(q)$, and $p > \max\{3^{n/2}, n^2 + n + 1\}$, every $n$-Weil number
  $Y \in \mathbb{Z}[\zeta_{pr}]$ satisfies $Y\eta \in \mathbb{Z}[\zeta_r]$ for some root of unity
  $\eta$.
- `Papers.arxiv_1902_05195.weil_example_107`: the Section 7 worked example with $p = 107$,
  $q = 2$, $n = 8$ for any positive integer $r$ coprime to $214$.
- `Papers.arxiv_1902_05195.weil_example_107_odd_prime`: the exact Section 7 example statement
  for any odd prime $r$ (covering $r \ne 107$ via Theorem 7.2 and $r = 107$ via
  `not_isWeilNumber_eight_of_frob_neg_one`).
- `Papers.arxiv_1902_05195.weil_field_descent_nonvacuous`: non-vacuity witness for
  Theorem 7.2 at $(p, q, r, b) = (11, 2, 7, 1)$, $n = 2$, using the genuine $2$-Weil
  number $Y = (1 + \zeta_7 + \zeta_7^2 + \zeta_7^4)\zeta_{11} \in
  \mathbb{Z}[\zeta_{77}] \setminus \mathbb{Z}[\zeta_7]$.

## Source correspondence

Corresponds to Section 7 (Theorem 7.2 and the following Example) of `arXiv:1902.05195v1`. All
results are proved under standard Lean axioms. For the Section 7 Example ("any odd prime $r$"),
the case $r = 107$ where $\gcd(r, 107) \neq 1$ also holds because $\mathbb{Z}[\zeta_{107^2}]$
contains no $8$-Weil number.
-/

public section

namespace Papers.arxiv_1902_05195

/-! ### Helper lemmas for the proof of Theorem `weil` -/

/-- If `p` is prime and `q` is coprime to `p` with even multiplicative order
`orderOf (q : ZMod p) = 2 * f`, then `(q : ZMod p) ^ f = -1`. -/
private lemma zmod_pow_half_orderOf_eq_neg_one {p q f : ℕ} [Fact p.Prime]
    (hcop : q.Coprime p) (hord : orderOf (q : ZMod p) = 2 * f) :
    (q : ZMod p) ^ f = -1 := by
  have hsq : ((q : ZMod p) ^ f) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, ← hord]
    exact pow_orderOf_eq_one _
  rcases sq_eq_one_iff.mp hsq with h1 | hm1
  · exfalso
    have hdvd : orderOf (q : ZMod p) ∣ f := orderOf_dvd_of_pow_eq_one h1
    rw [hord] at hdvd
    have hfin : IsOfFinOrder (q : ZMod p) := by
      let u : (ZMod p)ˣ := ZMod.unitOfCoprime q hcop
      have hu : (u : ZMod p) = (q : ZMod p) := ZMod.coe_unitOfCoprime q hcop
      exact isOfFinOrder_iff_pow_eq_one.mpr ⟨Fintype.card (ZMod p)ˣ, Fintype.card_pos, by
        rw [← hu, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one]⟩
    have hpos : 0 < orderOf (q : ZMod p) := orderOf_pos_iff.mpr hfin
    have hf0 : f ≠ 0 := by omega
    have hle : 2 * f ≤ f := Nat.le_of_dvd (Nat.pos_of_ne_zero hf0) hdvd
    omega
  · exact hm1

/-- Given `p > n^2 + n + 1` with `n ≥ 1`, any `Fin p`-indexed family `a : Fin p → ℂ` in
`\mathbb{Z}[\zeta_r]` whose pairwise-difference mean-square-norm sum is `(p - 1) * n` has a value
occurring at least `p - n` times. -/
private lemma exists_frequent_value_of_cassels {p r n : ℕ} [Fact p.Prime] [NeZero r]
    (hn : 1 ≤ n) (hp_gt : n ^ 2 + n + 1 < p) (a : Fin p → ℂ)
    (ha : ∀ i : Fin p, a i ∈ cyclotomicInt r)
    (hcas : ((p : ℝ) - 1) * (n : ℝ) =
      ∑ i : Fin p, ∑ j ∈ Finset.univ.filter (i < ·), meanSqNorm r (a i - a j)) :
    ∃ i₀ : Fin p, p - n ≤ (Finset.univ.filter (fun i : Fin p ↦ a i = a i₀)).card := by
  classical
  have hp : p.Prime := Fact.out
  let fib (i : Fin p) : Finset (Fin p) := Finset.univ.filter (fun j : Fin p ↦ a j = a i)
  have hne : (Finset.univ : Finset (Fin p)).Nonempty := ⟨⟨0, hp.pos⟩, Finset.mem_univ _⟩
  obtain ⟨i₀, -, hi₀_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin p))
    (fun i ↦ (fib i).card) hne
  set t : ℕ := (fib i₀).card with ht_def
  have ht_pos : 1 ≤ t := by
    have : i₀ ∈ fib i₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    exact Finset.card_pos.mpr ⟨i₀, this⟩
  have ht_le_p : t ≤ p := by
    calc t = (fib i₀).card := rfl
      _ ≤ (Finset.univ : Finset (Fin p)).card := Finset.card_le_univ _
      _ = p := Fintype.card_fin p
  let diffPairs : Finset (Fin p × Fin p) :=
    (Finset.univ : Finset (Fin p × Fin p)).filter (fun q ↦ q.1 < q.2 ∧ a q.1 ≠ a q.2)
  have hdiff_le_cas : (diffPairs.card : ℝ) ≤ ((p : ℝ) - 1) * (n : ℝ) := by
    rw [hcas]
    have hsum_prod :
        ∑ i : Fin p, ∑ j ∈ Finset.univ.filter (i < ·), meanSqNorm r (a i - a j) =
          ∑ q ∈ (Finset.univ : Finset (Fin p × Fin p)).filter (fun q ↦ q.1 < q.2),
            meanSqNorm r (a q.1 - a q.2) := by
      rw [Finset.sum_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_filter]
    rw [hsum_prod]
    calc (diffPairs.card : ℝ)
        = ∑ _q ∈ diffPairs, (1 : ℝ) := by simp
      _ ≤ ∑ q ∈ diffPairs, meanSqNorm r (a q.1 - a q.2) := by
          refine Finset.sum_le_sum fun q hq ↦ ?_
          have hne_a : a q.1 - a q.2 ≠ 0 := sub_ne_zero.mpr (Finset.mem_filter.mp hq).2.2
          exact one_le_meanSqNorm (sub_mem (ha q.1) (ha q.2)) hne_a
      _ ≤ ∑ q ∈ (Finset.univ : Finset (Fin p × Fin p)).filter (fun q ↦ q.1 < q.2),
            meanSqNorm r (a q.1 - a q.2) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ meanSqNorm_nonneg r _
          intro q hq
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2.1⟩
  let ordDiff : Finset (Fin p × Fin p) :=
    (Finset.univ : Finset (Fin p × Fin p)).filter (fun q ↦ a q.1 ≠ a q.2)
  have hord_eq : ordDiff.card = 2 * diffPairs.card := by
    let upper := (Finset.univ : Finset (Fin p × Fin p)).filter (fun q ↦ q.2 < q.1 ∧ a q.1 ≠ a q.2)
    have hdisj : Disjoint diffPairs upper := by
      rw [Finset.disjoint_left]
      intro q h1 h2
      have hlt1 := (Finset.mem_filter.mp h1).2.1
      have hlt2 := (Finset.mem_filter.mp h2).2.1
      exact lt_asymm hlt1 hlt2
    have hunion : ordDiff = diffPairs ∪ upper := by
      ext q
      simp only [ordDiff, diffPairs, upper, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and]
      constructor
      · intro hne_a
        rcases lt_trichotomy q.1 q.2 with h | heq | h
        · exact Or.inl ⟨h, hne_a⟩
        · exact absurd (congrArg a heq) hne_a
        · exact Or.inr ⟨h, hne_a⟩
      · rintro (⟨-, h⟩ | ⟨-, h⟩) <;> exact h
    have hcard_upper : upper.card = diffPairs.card := by
      refine Finset.card_bij (fun q _ ↦ (q.2, q.1)) ?_ ?_ ?_
      · intro q hq
        obtain ⟨-, hlt, hne_a⟩ := Finset.mem_filter.mp hq
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hne_a.symm⟩
      · intro q₁ _ q₂ _ h
        exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
      · intro q hq
        obtain ⟨-, hlt, hne_a⟩ := Finset.mem_filter.mp hq
        exact ⟨(q.2, q.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hne_a.symm⟩, rfl⟩
    rw [hunion, Finset.card_union_of_disjoint hdisj, hcard_upper, two_mul]
  have hord_ge : p * (p - t) ≤ ordDiff.card := by
    have hsum : ordDiff.card = ∑ i : Fin p, (p - (fib i).card) := by
      have h1 : ordDiff.card = ∑ i : Fin p,
          ((Finset.univ : Finset (Fin p)).filter (fun j ↦ a i ≠ a j)).card := by
        rw [← Finset.card_sigma]
        refine Finset.card_bij (fun q _ ↦ ⟨q.1, q.2⟩) ?_ ?_ ?_
        · intro q hq
          exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2⟩⟩
        · intro q₁ _ q₂ _ h
          have hpair : q₁.1 = q₂.1 ∧ q₁.2 = q₂.2 := by simpa using h
          exact Prod.ext hpair.1 hpair.2
        · intro s hs
          have hne_a := (Finset.mem_filter.mp (Finset.mem_sigma.mp hs).2).2
          exact ⟨(s.1, s.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne_a⟩, rfl⟩
      rw [h1]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hcomp : ((Finset.univ : Finset (Fin p)).filter (fun j ↦ a i ≠ a j)).card +
          (fib i).card = p := by
        have hdisj : Disjoint ((Finset.univ : Finset (Fin p)).filter (fun j ↦ a i ≠ a j))
            (fib i) := by
          rw [Finset.disjoint_left]
          intro j h1' h2'
          exact (Finset.mem_filter.mp h1').2 (Finset.mem_filter.mp h2').2.symm
        have hun : (Finset.univ : Finset (Fin p)).filter (fun j ↦ a i ≠ a j) ∪ fib i =
            Finset.univ := by
          ext j
          simp only [fib, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          by_cases h : a j = a i
          · exact Or.inr h
          · exact Or.inl (Ne.symm h)
        rw [← Finset.card_union_of_disjoint hdisj, hun, Finset.card_univ, Fintype.card_fin]
      omega
    rw [hsum]
    calc p * (p - t) = ∑ _i : Fin p, (p - t) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      _ ≤ ∑ i : Fin p, (p - (fib i).card) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hle : (fib i).card ≤ t := hi₀_max i (Finset.mem_univ i)
            omega
  have hprod_le_diff : t * (p - t) ≤ diffPairs.card := by
    let comp : Finset (Fin p) := (Finset.univ : Finset (Fin p)).filter (fun j ↦ a j ≠ a i₀)
    have hcomp_card : comp.card = p - t := by
      have hdisj : Disjoint comp (fib i₀) := by
        rw [Finset.disjoint_left]
        intro j h1 h2
        exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
      have hun : comp ∪ fib i₀ = Finset.univ := by
        ext j
        simp only [comp, fib, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          iff_true]
        tauto
      have hsum := Finset.card_union_of_disjoint hdisj
      rw [hun, Finset.card_univ, Fintype.card_fin] at hsum
      omega
    have hcard_prod : (fib i₀ ×ˢ comp).card = t * (p - t) := by
      rw [Finset.card_product, ← ht_def, hcomp_card]
    rw [← hcard_prod]
    refine Finset.card_le_card_of_injOn
      (fun q : Fin p × Fin p ↦ if q.1 < q.2 then (q.1, q.2) else (q.2, q.1)) ?_ ?_
    · intro q hq
      obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hq
      have h1 : a q.1 = a i₀ := (Finset.mem_filter.mp hq1).2
      have h2 : a q.2 ≠ a i₀ := (Finset.mem_filter.mp hq2).2
      have hne_q : q.1 ≠ q.2 := fun h ↦ h2 (h ▸ h1)
      dsimp only
      split_ifs with hlt
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, by rw [h1]; exact Ne.symm h2⟩
      · have hgt : q.2 < q.1 := lt_of_le_of_ne (not_lt.mp hlt) hne_q.symm
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt, by rw [h1]; exact h2⟩
    · intro q₁ hq₁ q₂ hq₂ heq
      obtain ⟨hq₁1, hq₁2⟩ := Finset.mem_product.mp hq₁
      obtain ⟨hq₂1, hq₂2⟩ := Finset.mem_product.mp hq₂
      have ha11 : a q₁.1 = a i₀ := (Finset.mem_filter.mp hq₁1).2
      have ha12 : a q₁.2 ≠ a i₀ := (Finset.mem_filter.mp hq₁2).2
      have ha21 : a q₂.1 = a i₀ := (Finset.mem_filter.mp hq₂1).2
      have ha22 : a q₂.2 ≠ a i₀ := (Finset.mem_filter.mp hq₂2).2
      dsimp only at heq
      split_ifs at heq with h1 h2 h2
      · exact heq
      · exfalso
        have hfst : q₁.1 = q₂.2 := congrArg Prod.fst heq
        exact ha22 (hfst ▸ ha11)
      · exfalso
        have hfst : q₁.2 = q₂.1 := congrArg Prod.fst heq
        exact ha12 (hfst.symm ▸ ha21)
      · exact Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)
  have hdiff_le_nat : diffPairs.card ≤ (p - 1) * n := by
    have hcast : (diffPairs.card : ℝ) ≤ (((p - 1) * n : ℕ) : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_sub hp.one_lt.le, Nat.cast_one]
      exact hdiff_le_cas
    exact_mod_cast hcast
  have ht_half : p < 2 * t := by
    by_contra hle
    push Not at hle
    have h1 : p * (p - t) ≤ 2 * ((p - 1) * n) := by omega
    have h2 : p * p ≤ 2 * (p * (p - t)) := by
      have : p ≤ 2 * (p - t) := by omega
      calc p * p ≤ p * (2 * (p - t)) := Nat.mul_le_mul_left p this
        _ = 2 * (p * (p - t)) := by ring
    have h3 : p * p ≤ 4 * ((p - 1) * n) := by omega
    have h4 : p < 4 * n := by
      by_contra hge
      push Not at hge
      have hmul : 4 * n * p ≤ p * p := Nat.mul_le_mul_right p hge
      have hlt' : 4 * ((p - 1) * n) < 4 * n * p := by
        have hp1 : 1 ≤ p := hp.pos
        have hsub : (p - 1) + 1 = p := Nat.sub_add_cancel hp1
        nlinarith
      omega
    rcases eq_or_ne n 1 with rfl | hn1
    · have hp5 : 5 ≤ p := by
        rcases eq_or_ne p 4 with rfl | h4'
        · exact absurd hp (by decide)
        · omega
      omega
    · rcases eq_or_ne n 2 with rfl | hn2
      · have hp11 : 11 ≤ p := by
          have : p ≠ 8 ∧ p ≠ 9 ∧ p ≠ 10 := by
            refine ⟨?_, ?_, ?_⟩ <;> (intro h; subst h; exact absurd hp (by decide))
          omega
        omega
      · have hn3 : 3 ≤ n := by omega
        nlinarith
  refine ⟨i₀, ?_⟩
  change p - n ≤ t
  by_contra hlt
  push Not at hlt
  have hle_t : t ≤ p - n - 1 := by omega
  have hquad : (n + 1) * (p - n - 1) ≤ t * (p - t) := by
    have hZ : ((n : ℤ) + 1) * ((p : ℤ) - (n : ℤ) - 1) ≤ (t : ℤ) * ((p : ℤ) - (t : ℤ)) := by
      have h1 : ((p : ℤ) - (n : ℤ) - 1) - (t : ℤ) ≥ 0 := by omega
      have h2 : (t : ℤ) - ((n : ℤ) + 1) ≥ 0 := by omega
      nlinarith
    have hcast1 : (((n + 1) * (p - n - 1) : ℕ) : ℤ) =
        ((n : ℤ) + 1) * ((p : ℤ) - (n : ℤ) - 1) := by
      push_cast [Nat.cast_sub (by omega : n ≤ p), Nat.cast_sub (by omega : 1 ≤ p - n)]
      ring
    have hcast2 : ((t * (p - t) : ℕ) : ℤ) = (t : ℤ) * ((p : ℤ) - (t : ℤ)) := by
      push_cast [Nat.cast_sub ht_le_p]
      ring
    have hZ' : (((n + 1) * (p - n - 1) : ℕ) : ℤ) ≤ ((t * (p - t) : ℕ) : ℤ) := by
      rw [hcast1, hcast2]
      exact hZ
    exact_mod_cast hZ'
  have hcontra : (n + 1) * (p - n - 1) ≤ (p - 1) * n := le_trans hquad (le_trans hprod_le_diff
    hdiff_le_nat)
  have hcontraZ : ((n : ℤ) + 1) * ((p : ℤ) - (n : ℤ) - 1) ≤ ((p : ℤ) - 1) * (n : ℤ) := by
    have hcast1 : (((n + 1) * (p - n - 1) : ℕ) : ℤ) =
        ((n : ℤ) + 1) * ((p : ℤ) - (n : ℤ) - 1) := by
      push_cast [Nat.cast_sub (by omega : n ≤ p), Nat.cast_sub (by omega : 1 ≤ p - n)]
      ring
    have hcast2 : (((p - 1) * n : ℕ) : ℤ) = ((p : ℤ) - 1) * (n : ℤ) := by
      push_cast [Nat.cast_sub hp.one_lt.le]
      ring
    have : (((n + 1) * (p - n - 1) : ℕ) : ℤ) ≤ (((p - 1) * n : ℕ) : ℤ) := by
      exact_mod_cast hcontra
    rwa [hcast1, hcast2] at this
  nlinarith

/-! ### Theorem `weil` (Section 7) -/

/-- Field descent for prime-power Weil numbers: let `p`, `q` be distinct primes and `r`, `b`
positive integers with `gcd(r, p * q) = 1`. Set `n = q ^ b`, and suppose
`Y ∈ \mathbb{Z}[\zeta_{pr}]` satisfies `Y * \overline{Y} = n` (equivalently
`IsWeilNumber (p * r) n Y`). If `orderOf (q : ZMod p)` is even and
`p > max (3 ^ (n / 2 : ℝ)) (n ^ 2 + n + 1)`, then `Y * η ∈ \mathbb{Z}[\zeta_r]` for some root
of unity `η` (satisfying `η ^ k = 1` for some `k > 0`). -/
theorem weil_field_descent {p q r b : ℕ} [Fact p.Prime] (hq : q.Prime) (hpq : p ≠ q)
    (hr : 0 < r) (hb : 0 < b) (hcop : r.Coprime (p * q))
    {Y : ℂ} (hY : IsWeilNumber (p * r) (q ^ b) Y)
    (hord_even : Even (orderOf (q : ZMod p)))
    (hp_gt : max ((3 : ℝ) ^ (((q ^ b : ℕ) : ℝ) / 2)) (((q ^ b) ^ 2 + q ^ b + 1 : ℕ) : ℝ) <
      (p : ℝ)) :
    ∃ η : ℂ, (∃ k : ℕ, 0 < k ∧ η ^ k = 1) ∧ Y * η ∈ cyclotomicInt r := by
  classical
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero r := ⟨hr.ne'⟩
  have : NeZero (p * r) := ⟨mul_ne_zero hp.ne_zero hr.ne'⟩
  set n : ℕ := q ^ b with hn_def
  have hn_pos : 1 ≤ n := Nat.one_le_pow b q hq.pos
  have hn_ge2 : 2 ≤ n := by
    calc 2 ≤ q := hq.two_le
      _ = q ^ 1 := (pow_one q).symm
      _ ≤ q ^ b := Nat.pow_le_pow_right hq.pos hb
  have hcop_pr : p.Coprime r := (Nat.coprime_mul_iff_right.mp hcop).1.symm
  have hcop_qr : q.Coprime r := (Nat.coprime_mul_iff_right.mp hcop).2.symm
  have hcop_qp : q.Coprime p := (hq.coprime_iff_not_dvd).mpr fun hdvd ↦
    hpq ((hp.eq_one_or_self_of_dvd q hdvd).resolve_left hq.ne_one).symm
  have hcop_qpr : q.Coprime (p * r) := hcop_qp.mul_right hcop_qr
  have hp_gt_quad_R : ((n ^ 2 + n + 1 : ℕ) : ℝ) < (p : ℝ) :=
    lt_of_le_of_lt (le_max_right _ _) hp_gt
  have hp_gt_quad : n ^ 2 + n + 1 < p := by exact_mod_cast hp_gt_quad_R
  have hp_gt_exp : (3 : ℝ) ^ ((n : ℝ) / 2) < (p : ℝ) :=
    lt_of_le_of_lt (le_max_left _ _) hp_gt
  have hp5 : 5 ≤ p := by
    have : 7 < p := by nlinarith
    omega
  have hp_odd : p ≠ 2 := by omega
  obtain ⟨hY_int, hY_mul⟩ := isWeilNumber_iff_mul_conj.mp hY
  obtain ⟨f, hf_eq⟩ := hord_even
  have hord_2f : orderOf (q : ZMod p) = 2 * f := by omega
  have hqf_mod_p : (q : ZMod p) ^ f = -1 := zmod_pow_half_orderOf_eq_neg_one hcop_qp hord_2f
  let uσ : (ZMod (p * r))ˣ := ZMod.unitOfCoprime (q ^ f) (hcop_qpr.pow_left f)
  let σ : ℂ →+* ℂ := Complex.cyclotomicRingHom (p * r) uσ
  have hσ_zeta_p : σ (zeta p) = (zeta p)⁻¹ := by
    have hzp_pow : zeta p ^ (p * r) = 1 := by
      rw [pow_mul, zeta_pow_eq_one, one_pow]
    have happly := Complex.cyclotomicRingHom_apply_of_pow_eq_one uσ hzp_pow
    change σ (zeta p) = _ at happly
    rw [happly]
    have hval_mod : ((uσ : ZMod (p * r)).val : ZMod p) = -1 := by
      have h1 : ((uσ : ZMod (p * r)).val : ZMod (p * r)) = ((q ^ f : ℕ) : ZMod (p * r)) := by
        rw [ZMod.natCast_zmod_val]
        exact ZMod.coe_unitOfCoprime (q ^ f) (hcop_qpr.pow_left f)
      have h2 := congrArg (ZMod.castHom (dvd_mul_right p r) (ZMod p)) h1
      simpa [map_natCast, Nat.cast_pow, hqf_mod_p] using h2
    have hmod_neg : (uσ : ZMod (p * r)).val + 1 ≡ 0 [MOD p] := by
      rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_add, Nat.cast_one, Nat.cast_zero, hval_mod,
        neg_add_cancel]
    refine (inv_eq_of_mul_eq_one_right ?_).symm
    rw [mul_comm, ← pow_succ, pow_eq_pow_of_modEq hmod_neg (zeta_pow_eq_one p), pow_zero]
  -- `σ` restricts to a Galois automorphism of `\mathbb{Q}(\zeta_r)`.
  let ur : (ZMod r)ˣ := ZMod.unitsMap (dvd_mul_left r p) uσ
  have hσ_on_r : ∀ z ∈ Complex.cyclotomicIntermediateField r,
      σ z = Complex.cyclotomicRingHom r ur z := fun z hz ↦
    cyclotomicRingHom_eq_of_dvd (dvd_mul_left r p) uσ hz
  have hσ_inj_on_r : ∀ z ∈ Complex.cyclotomicIntermediateField r, σ z = 0 → z = 0 := by
    intro z hz h0
    rw [hσ_on_r z hz, Complex.cyclotomicRingHom_apply] at h0
    exact (Complex.cyclotomicRingEquiv r ur).injective (h0.trans (map_zero _).symm)
  -- Step 2: Obtain `σ(Y) = Y * (ε * ζ_p^c * ζ_r^d)` and adjust `Y₁ = Y * ζ_p^e`.
  obtain ⟨ε, c, d, hε, hYσ⟩ := exists_sign_zeta_mul_zeta_of_frob_pow hcop_pr hq hcop_qpr hY_int
    hY_mul (f := f)
  -- Solve `2 * e ≡ c [MOD p]`.
  have h2p : (2 : ℕ).Coprime p := Nat.prime_two.coprime_iff_not_dvd.mpr fun hdvd ↦
    hp_odd ((hp.eq_one_or_self_of_dvd 2 hdvd).resolve_left (by decide)).symm
  let u2 : (ZMod p)ˣ := ZMod.unitOfCoprime 2 h2p
  let e : ℕ := ((c : ZMod p) * ((u2⁻¹ : (ZMod p)ˣ) : ZMod p)).val
  have h2e_mod : 2 * e ≡ c [MOD p] := by
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, Nat.cast_ofNat]
    simp only [e, ZMod.natCast_zmod_val]
    have h2u : (2 : ZMod p) = (u2 : ZMod p) := (ZMod.coe_unitOfCoprime 2 h2p).symm
    rw [h2u, mul_left_comm, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
  -- Define `Y₁ = Y * ζ_p^e`.
  let Y₁ : ℂ := Y * zeta p ^ e
  have hzp_mem : zeta p ∈ cyclotomicInt (p * r) :=
    cyclotomicInt_le_of_dvd (NeZero.ne (p * r)) (dvd_mul_right p r) (zeta_mem_cyclotomicInt p)
  have hY₁_int : Y₁ ∈ cyclotomicInt (p * r) := mul_mem hY_int (pow_mem hzp_mem e)
  have hY₁_mul : Y₁ * starRingEnd ℂ Y₁ = (n : ℂ) := by
    have hzp_norm : zeta p ^ e * starRingEnd ℂ (zeta p ^ e) = 1 := by
      rw [map_pow, ← mul_pow, starRingEnd_zeta, mul_inv_cancel₀ (zeta_ne_zero p), one_pow]
    dsimp only [Y₁]
    rw [map_mul]
    calc Y * zeta p ^ e * (starRingEnd ℂ Y * starRingEnd ℂ (zeta p ^ e))
        = (Y * starRingEnd ℂ Y) * (zeta p ^ e * starRingEnd ℂ (zeta p ^ e)) := by ring
      _ = (n : ℂ) := by rw [hY_mul, hzp_norm, mul_one]
  have hY₁_weil : IsWeilNumber (p * r) n Y₁ :=
    isWeilNumber_iff_mul_conj.mpr ⟨hY₁_int, hY₁_mul⟩
  -- Equation `eq2`: `σ(Y₁) = ((ε : ℂ) * ζ_r^d) * Y₁`.
  have hY₁_σ : σ Y₁ = ((ε : ℂ) * zeta r ^ d) * Y₁ := by
    have hpow_ce : zeta p ^ c * (zeta p)⁻¹ ^ e = zeta p ^ e := by
      have h1 : zeta p ^ c = zeta p ^ (2 * e) :=
        (pow_eq_pow_of_modEq h2e_mod (zeta_pow_eq_one p)).symm
      rw [h1, two_mul, pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ (zeta_ne_zero p), one_pow,
        mul_one]
    dsimp only [Y₁]
    rw [map_mul, map_pow, hσ_zeta_p]
    change (Complex.cyclotomicRingHom (p * r) uσ Y) * (zeta p)⁻¹ ^ e = _
    rw [hYσ]
    calc Y * ((ε : ℂ) * zeta p ^ c * zeta r ^ d) * (zeta p)⁻¹ ^ e
        = ((ε : ℂ) * zeta r ^ d) * (Y * (zeta p ^ c * (zeta p)⁻¹ ^ e)) := by ring
      _ = ((ε : ℂ) * zeta r ^ d) * (Y * zeta p ^ e) := by rw [hpow_ce]
  -- Step 3: Expand `Y₁ = ∑ a_i ζ_p^i` with `a_i ∈ \mathbb{Z}[\zeta_r]`, apply Cassels & shift.
  obtain ⟨a, ha_int, hY₁_sum⟩ := exists_sum_zeta_of_mem_cyclotomicInt_mul hcop_pr hY₁_int
  have hmean_Y₁ : meanSqNorm (p * r) Y₁ = (n : ℝ) := meanSqNorm_of_isWeilNumber hY₁_weil
  have hcas := cassels_meanSqNorm_eq_sum hcop_pr a ha_int
  rw [← hY₁_sum, hmean_Y₁] at hcas
  obtain ⟨i₀, hi₀_card⟩ := exists_frequent_value_of_cassels hn_pos hp_gt_quad a ha_int hcas
  let b_coeff : Fin p → ℂ := fun i ↦ a i - a i₀
  have hb_int : ∀ i : Fin p, b_coeff i ∈ cyclotomicInt r := fun i ↦ sub_mem (ha_int i) (ha_int i₀)
  have hY₁_bsum : Y₁ = ∑ i : Fin p, b_coeff i * zeta p ^ (i : ℕ) := by
    have hzero : ∑ i : Fin p, a i₀ * zeta p ^ (i : ℕ) = 0 := by
      rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range,
        (isPrimitiveRoot_zeta hp.ne_zero).geom_sum_eq_zero hp.one_lt, mul_zero]
    rw [hY₁_sum]
    calc ∑ i : Fin p, a i * zeta p ^ (i : ℕ)
        = (∑ i : Fin p, a i * zeta p ^ (i : ℕ)) - ∑ i : Fin p, a i₀ * zeta p ^ (i : ℕ) := by
            rw [hzero, sub_zero]
      _ = ∑ i : Fin p, (a i - a i₀) * zeta p ^ (i : ℕ) := by
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun i _ ↦ (sub_mul _ _ _).symm
  -- Count nonzero coefficients `S_fin = {i : Fin p | b_coeff i ≠ 0}`.
  let S_fin : Finset (Fin p) := Finset.univ.filter (fun i : Fin p ↦ b_coeff i ≠ 0)
  have hS_card_le : S_fin.card ≤ n := by
    have hdisj : Disjoint S_fin (Finset.univ.filter (fun i : Fin p ↦ a i = a i₀)) := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      have hne0 := (Finset.mem_filter.mp h1).2
      have heq0 := (Finset.mem_filter.mp h2).2
      exact hne0 (sub_eq_zero.mpr heq0)
    have hun : S_fin ∪ Finset.univ.filter (fun i : Fin p ↦ a i = a i₀) = Finset.univ := by
      ext i
      simp only [S_fin, b_coeff, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        sub_ne_zero, iff_true]
      tauto
    have hsum := Finset.card_union_of_disjoint hdisj
    rw [hun, Finset.card_univ, Fintype.card_fin] at hsum
    omega
  -- Check `S_fin.card ≠ 0` (since `Y₁ ≠ 0`).
  have hY₁_ne0 : Y₁ ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hY₁_mul
    have : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact this hY₁_mul.symm
  have hS_pos : 1 ≤ S_fin.card := by
    by_contra h0
    have hcard0 : S_fin.card = 0 := by omega
    have hall0 : ∀ i : Fin p, b_coeff i = 0 := by
      intro i
      by_contra hi
      have hmem : i ∈ S_fin := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
      exact absurd (Finset.card_pos.mpr ⟨i, hmem⟩) (by omega)
    apply hY₁_ne0
    rw [hY₁_bsum]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [hall0 i, zero_mul]
  -- Case 1: `S_fin.card = 1` gives the desired conclusion directly!
  by_cases hS1 : S_fin.card = 1
  · obtain ⟨i₁, hi₁_eq⟩ := Finset.card_eq_one.mp hS1
    have hY₁_single : Y₁ = b_coeff i₁ * zeta p ^ (i₁ : ℕ) := by
      rw [hY₁_bsum, Finset.sum_eq_single i₁]
      · intro i _ hi
        have hnot : i ∉ S_fin := by rw [hi₁_eq, Finset.mem_singleton]; exact hi
        have hzero : b_coeff i = 0 := by
          by_contra hne0
          exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne0⟩)
        rw [hzero, zero_mul]
      · intro h
        exact absurd (Finset.mem_univ i₁) h
    -- Take `η = ζ_p ^ (e + (p - i₁))` so `Y * η = b_coeff i₁ ∈ \mathbb{Z}[\zeta_r]`.
    -- Wait: `Y₁ = Y * ζ_p^e = b_coeff i₁ * ζ_p^{i₁}`, so `Y * ζ_p^e * ζ_p^{p - i₁} = b_coeff i₁`!
    let η : ℂ := zeta p ^ (e + (p - (i₁ : ℕ)))
    refine ⟨η, ⟨p, hp.pos, ?_⟩, ?_⟩
    · dsimp only [η]
      rw [← pow_mul, mul_comm, pow_mul, zeta_pow_eq_one, one_pow]
    · have hprod : Y * η = b_coeff i₁ := by
        dsimp only [η]
        rw [pow_add, ← mul_assoc]
        change Y₁ * zeta p ^ (p - (i₁ : ℕ)) = b_coeff i₁
        rw [hY₁_single, mul_assoc, ← pow_add, Nat.add_sub_cancel' (le_of_lt i₁.isLt),
          zeta_pow_eq_one, mul_one]
      rw [hprod]
      exact hb_int i₁
  -- Case 2: `2 ≤ S_fin.card ≤ n` leads to a contradiction via group ring and Theorem `main`.
  · exfalso
    have hS_ge2 : 2 ≤ S_fin.card := by omega
    -- Step 4: Construct `X = ∑ b_i g^i ∈ ℂ[C_p]` and show `X * X^{(-1)} = n`.
    let X : MonoidAlgebra ℂ (Multiplicative (ZMod p)) :=
      ∑ i : Fin p, MonoidAlgebra.single (Multiplicative.ofAdd (i : ZMod p)) (b_coeff i)
    have hX_coeff : ∀ g : Multiplicative (ZMod p),
        X.coeff g = b_coeff ⟨(Multiplicative.toAdd g).val, ZMod.val_lt _⟩ := by
      intro g
      let i_g : Fin p := ⟨(Multiplicative.toAdd g).val, ZMod.val_lt _⟩
      have hi_g : Multiplicative.ofAdd (i_g : ZMod p) = g := by
        change Multiplicative.ofAdd (((Multiplicative.toAdd g).val : ℕ) : ZMod p) = g
        rw [ZMod.natCast_zmod_val]
        rfl
      dsimp only [X]
      rw [MonoidAlgebra.coeff_sum]
      have hsum :
          (∑ i : Fin p,
            (MonoidAlgebra.single (Multiplicative.ofAdd (i : ZMod p)) (b_coeff i)).coeff) g =
          ∑ i : Fin p,
            (MonoidAlgebra.single (Multiplicative.ofAdd (i : ZMod p)) (b_coeff i)).coeff g := by
        simp
      rw [hsum, Finset.sum_eq_single i_g]
      · rw [hi_g, MonoidAlgebra.coeff_single, Finsupp.single_eq_same]
      · intro i _ hi
        rw [MonoidAlgebra.coeff_single, Finsupp.single_apply]
        have hne : Multiplicative.ofAdd (i : ZMod p) ≠ g := by
          intro h
          apply hi
          have h1 : (i : ZMod p) = Multiplicative.toAdd g := by
            simpa using congrArg Multiplicative.toAdd h
          apply Fin.ext
          have h2 := congrArg ZMod.val h1
          rwa [ZMod.val_natCast_of_lt i.isLt] at h2
        simp [hne]
      · intro h
        exact absurd (Finset.mem_univ i_g) h
    have hX_coeff_fin : ∀ i : Fin p,
        X.coeff (Multiplicative.ofAdd (i : ZMod p)) = b_coeff i := by
      intro i
      rw [hX_coeff]
      congr 1
      apply Fin.ext
      exact ZMod.val_natCast_of_lt i.isLt
    have hX_int : ∀ g, X.coeff g ∈ cyclotomicInt r := fun g ↦ by
      rw [hX_coeff]
      exact hb_int _
    -- Evaluate `\rho(X) = Y₁`.
    have hρX : evalCyclotomic p X = Y₁ := by
      rw [hY₁_bsum]
      dsimp only [X]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [evalCyclotomic_single]
      congr 2
      exact ZMod.val_natCast_of_lt i.isLt
    -- Compute `\rho(X * X^{(-1)} - n • 1) = 0`.
    let D : MonoidAlgebra ℂ (Multiplicative (ZMod p)) :=
      X * groupRingStar X - MonoidAlgebra.single (1 : Multiplicative (ZMod p)) (n : ℂ)
    have hρD : evalCyclotomic p D = 0 := by
      dsimp only [D]
      rw [map_sub, map_mul, evalCyclotomic_star, hρX, hY₁_mul, evalCyclotomic_single]
      simp
    have hD_int : ∀ g, D.coeff g ∈ cyclotomicInt r := by
      intro g
      dsimp only [D]
      rw [MonoidAlgebra.coeff_sub, Finsupp.sub_apply, coeff_mul_groupRingStar,
        MonoidAlgebra.coeff_single, Finsupp.single_apply]
      refine sub_mem (sum_mem fun h _ ↦ mul_mem (hX_int _)
        (starRingEnd_mem_cyclotomicInt hr.ne' (hX_int _))) ?_
      split_ifs
      · exact natCast_mem (cyclotomicInt r) n
      · exact zero_mem (cyclotomicInt r)
    obtain ⟨c₀, -, hc₀⟩ := (evalCyclotomic_eq_zero_iff_cyclotomicInt hcop_pr hD_int).mp hρD
    have hc₀_zero : c₀ = 0 := by
      let img : Finset (Multiplicative (ZMod p)) :=
        (S_fin ×ˢ S_fin).image (fun q : Fin p × Fin p ↦
          Multiplicative.ofAdd ((q.1 : ZMod p) - (q.2 : ZMod p)))
      have hsupp : ∀ g : Multiplicative (ZMod p),
          (X * groupRingStar X).coeff g ≠ 0 → g ∈ img := by
        intro g hg
        rw [coeff_mul_groupRingStar] at hg
        obtain ⟨h, -, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hg
        have h1 : X.coeff (g * h) ≠ 0 := left_ne_zero_of_mul hterm
        have h2 : X.coeff h ≠ 0 := fun hz ↦ right_ne_zero_of_mul hterm (by rw [hz, map_zero])
        let i : Fin p := ⟨(Multiplicative.toAdd (g * h)).val, ZMod.val_lt _⟩
        let j : Fin p := ⟨(Multiplicative.toAdd h).val, ZMod.val_lt _⟩
        have hi : i ∈ S_fin := by
          rw [hX_coeff] at h1
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
        have hj : j ∈ S_fin := by
          rw [hX_coeff] at h2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩
        refine Finset.mem_image.mpr ⟨(i, j), Finset.mem_product.mpr ⟨hi, hj⟩, ?_⟩
        have hi_cast : (i : ZMod p) = Multiplicative.toAdd g + Multiplicative.toAdd h := by
          change (((Multiplicative.toAdd (g * h)).val : ℕ) : ZMod p) = _
          rw [ZMod.natCast_zmod_val, toAdd_mul]
        have hj_cast : (j : ZMod p) = Multiplicative.toAdd h := by
          change (((Multiplicative.toAdd h).val : ℕ) : ZMod p) = _
          rw [ZMod.natCast_zmod_val]
        rw [hi_cast, hj_cast, add_sub_cancel_right]
        rfl
      have himg_card : (img ∪ {1}).card < Fintype.card (Multiplicative (ZMod p)) := by
        have h1 : (img ∪ {1}).card ≤ img.card + 1 := Finset.card_union_le img {1}
        have h2 : img.card ≤ (S_fin ×ˢ S_fin).card := Finset.card_image_le
        have h3 : (S_fin ×ˢ S_fin).card = S_fin.card * S_fin.card := Finset.card_product _ _
        have h4 : S_fin.card * S_fin.card ≤ n * n := Nat.mul_le_mul hS_card_le hS_card_le
        have h5 : Fintype.card (Multiplicative (ZMod p)) = p := by
          rw [Fintype.card_congr Multiplicative.toAdd, ZMod.card p]
        rw [h5]
        nlinarith
      have hssub : img ∪ {1} ⊂ (Finset.univ : Finset (Multiplicative (ZMod p))) :=
        Finset.ssubset_univ_iff.mpr fun h ↦ by
          rw [h, Finset.card_univ] at himg_card
          exact lt_irrefl _ himg_card
      obtain ⟨g₀, -, hg₀_not⟩ := Finset.exists_of_ssubset hssub
      have hg₀_not_img : g₀ ∉ img := fun h ↦ hg₀_not (Finset.mem_union_left _ h)
      have hg₀_ne1 : g₀ ≠ 1 := fun h ↦
        hg₀_not (Finset.mem_union_right _ (Finset.mem_singleton.mpr h))
      have hcoeff0 : (X * groupRingStar X).coeff g₀ = 0 := by
        by_contra hne0
        exact hg₀_not_img (hsupp g₀ hne0)
      have hD0 : D.coeff g₀ = 0 := by
        dsimp only [D]
        rw [MonoidAlgebra.coeff_sub, Finsupp.sub_apply, hcoeff0, zero_sub,
          MonoidAlgebra.coeff_single, Finsupp.single_apply]
        have hne : (1 : Multiplicative (ZMod p)) ≠ g₀ := hg₀_ne1.symm
        split_ifs with h
        · exact absurd h hne
        · exact neg_zero
      rw [← hc₀ g₀, hD0]
    have hXX_off : ∀ k : ZMod p, k ≠ 0 →
        (X * groupRingStar X).coeff (Multiplicative.ofAdd k) = 0 := by
      intro k hk
      have hDk := hc₀ (Multiplicative.ofAdd k)
      rw [hc₀_zero] at hDk
      dsimp only [D] at hDk
      rw [MonoidAlgebra.coeff_sub, Finsupp.sub_apply, MonoidAlgebra.coeff_single,
        Finsupp.single_apply] at hDk
      have hne1 : (1 : Multiplicative (ZMod p)) ≠ Multiplicative.ofAdd k := fun h ↦
        hk (by simpa using congrArg Multiplicative.toAdd h.symm)
      split_ifs at hDk with h
      · exact absurd h hne1
      · rwa [sub_zero] at hDk
    let S : Finset (ZMod p) := S_fin.image (fun i : Fin p ↦ (i : ZMod p))
    have hS_inj : Function.Injective (fun i : Fin p ↦ (i : ZMod p)) := by
      intro i j hij
      apply Fin.ext
      have := congrArg ZMod.val hij
      rwa [ZMod.val_natCast_of_lt i.isLt, ZMod.val_natCast_of_lt j.isLt] at this
    have hS_card : S.card = S_fin.card := Finset.card_image_of_injective S_fin hS_inj
    have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
    have hmem_S : ∀ i : Fin p, (i : ZMod p) ∈ S ↔ b_coeff i ≠ 0 := by
      intro i
      simp only [S, S_fin, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨j, hj, hji⟩
        have := hS_inj hji
        rwa [← this]
      · intro hi
        exact ⟨i, hi, rfl⟩
    have hS_no_ud : ¬ HasUniqueDifference S := by
      intro hud
      rw [hasUniqueDifference_iff] at hud
      rcases hud with ⟨k, ⟨x₁, x₂⟩, ⟨hx₁, hx₂, hk_eq⟩, huniq⟩
      have hk0 : k ≠ 0 := by
        intro hk
        subst hk
        have h12 : x₁ = x₂ := sub_eq_zero.mp hk_eq
        subst h12
        obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
        have hpair_u := huniq (u, u) ⟨hu, hu, sub_self u⟩
        have hpair_v := huniq (v, v) ⟨hv, hv, sub_self v⟩
        exact huv ((congrArg Prod.fst hpair_u).trans (congrArg Prod.fst hpair_v).symm)
      have hcoeff_zero := hXX_off k hk0
      rw [coeff_mul_groupRingStar] at hcoeff_zero
      have hsum_zmod :
          (∑ g : Multiplicative (ZMod p),
            X.coeff (Multiplicative.ofAdd k * g) * starRingEnd ℂ (X.coeff g)) =
          ∑ y : ZMod p,
            X.coeff (Multiplicative.ofAdd (k + y)) *
              starRingEnd ℂ (X.coeff (Multiplicative.ofAdd y)) := by
        refine Fintype.sum_equiv Multiplicative.toAdd _ _ fun g ↦ ?_
        rfl
      rw [hsum_zmod] at hcoeff_zero
      have hsingle :
          (∑ y : ZMod p,
            X.coeff (Multiplicative.ofAdd (k + y)) *
              starRingEnd ℂ (X.coeff (Multiplicative.ofAdd y))) =
          X.coeff (Multiplicative.ofAdd (k + x₂)) *
            starRingEnd ℂ (X.coeff (Multiplicative.ofAdd x₂)) := by
        refine Finset.sum_eq_single x₂ ?_ fun h ↦ absurd (Finset.mem_univ x₂) h
        intro y _ hy
        by_contra hterm_ne
        have h1 : X.coeff (Multiplicative.ofAdd (k + y)) ≠ 0 := left_ne_zero_of_mul hterm_ne
        have h2 : X.coeff (Multiplicative.ofAdd y) ≠ 0 :=
          fun hz ↦ right_ne_zero_of_mul hterm_ne (by rw [hz, map_zero])
        let i₁ : Fin p := ⟨(k + y).val, ZMod.val_lt _⟩
        let i₂ : Fin p := ⟨y.val, ZMod.val_lt _⟩
        have hi₁_cast : (i₁ : ZMod p) = k + y := ZMod.natCast_zmod_val (k + y)
        have hi₂_cast : (i₂ : ZMod p) = y := ZMod.natCast_zmod_val y
        have h1' : b_coeff i₁ ≠ 0 := by rwa [← hX_coeff_fin i₁, hi₁_cast]
        have h2' : b_coeff i₂ ≠ 0 := by rwa [← hX_coeff_fin i₂, hi₂_cast]
        have hmem1 : k + y ∈ S := by rw [← hi₁_cast]; exact (hmem_S i₁).mpr h1'
        have hmem2 : y ∈ S := by rw [← hi₂_cast]; exact (hmem_S i₂).mpr h2'
        have hpair := huniq (k + y, y) ⟨hmem1, hmem2, add_sub_cancel_right k y⟩
        exact hy (congrArg Prod.snd hpair)
      rw [hsingle, show k + x₂ = x₁ by rw [← hk_eq, sub_add_cancel]] at hcoeff_zero
      let i₁ : Fin p := ⟨x₁.val, ZMod.val_lt _⟩
      let i₂ : Fin p := ⟨x₂.val, ZMod.val_lt _⟩
      have hi₁_cast : (i₁ : ZMod p) = x₁ := ZMod.natCast_zmod_val x₁
      have hi₂_cast : (i₂ : ZMod p) = x₂ := ZMod.natCast_zmod_val x₂
      have hb₁ : b_coeff i₁ ≠ 0 := (hmem_S i₁).mp (hi₁_cast.symm ▸ hx₁)
      have hb₂ : b_coeff i₂ ≠ 0 := (hmem_S i₂).mp (hi₂_cast.symm ▸ hx₂)
      rw [← hi₁_cast, ← hi₂_cast, hX_coeff_fin i₁, hX_coeff_fin i₂] at hcoeff_zero
      rcases mul_eq_zero.mp hcoeff_zero with h1 | h2
      · exact hb₁ h1
      · exact hb₂ (star_eq_zero.mp h2)
    have hS_sym : IsSymmetric S := by
      let negFin : Fin p → Fin p := fun j ↦ ⟨(-(j : ZMod p)).val, ZMod.val_lt _⟩
      have hnegFin_invol : ∀ j : Fin p, negFin (negFin j) = j := by
        intro j
        apply Fin.ext
        dsimp only [negFin]
        rw [ZMod.natCast_zmod_val, neg_neg, ZMod.val_natCast_of_lt j.isLt]
      have hnegFin_cast : ∀ j : Fin p, (negFin j : ZMod p) = -(j : ZMod p) := fun j ↦
        ZMod.natCast_zmod_val (-(j : ZMod p))
      have hnegFin_bij : Function.Bijective negFin :=
        Function.Involutive.bijective hnegFin_invol
      have hσY₁_way1 : σ Y₁ = ∑ j : Fin p, σ (b_coeff (negFin j)) * zeta p ^ (j : ℕ) := by
        rw [hY₁_bsum, map_sum]
        refine Fintype.sum_equiv (Equiv.ofBijective negFin hnegFin_bij) _ _ fun i ↦ ?_
        rw [map_mul, map_pow, hσ_zeta_p]
        change σ (b_coeff i) * (zeta p)⁻¹ ^ (i : ℕ) =
          σ (b_coeff (negFin (negFin i))) * zeta p ^ (negFin i : ℕ)
        congr 1
        · rw [hnegFin_invol]
        · have h1 : zeta p ^ (i : ℕ) * zeta p ^ (negFin i : ℕ) = 1 := by
            rw [← pow_add]
            have hmod : (i : ℕ) + (negFin i : ℕ) ≡ 0 [MOD p] := by
              rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_add, Nat.cast_zero, hnegFin_cast,
                add_neg_cancel]
            rw [pow_eq_pow_of_modEq hmod (zeta_pow_eq_one p), pow_zero]
          have h2 : zeta p ^ (i : ℕ) * (zeta p)⁻¹ ^ (i : ℕ) = 1 := by
            rw [← mul_pow, mul_inv_cancel₀ (zeta_ne_zero p), one_pow]
          exact mul_left_cancel₀ (pow_ne_zero _ (zeta_ne_zero p)) (h2.trans h1.symm)
      have hσY₁_way2 :
          σ Y₁ = ∑ j : Fin p, ((ε : ℂ) * zeta r ^ d * b_coeff j) * zeta p ^ (j : ℕ) := by
        rw [hY₁_σ, hY₁_bsum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      let diff : Fin p → ℂ := fun j ↦ σ (b_coeff (negFin j)) - (ε : ℂ) * zeta r ^ d * b_coeff j
      have hdiff_field : ∀ j : Fin p, diff j ∈ Complex.cyclotomicIntermediateField r := by
        intro j
        dsimp only [diff]
        have hbj_field : b_coeff j ∈ Complex.cyclotomicIntermediateField r :=
          cyclotomicInt_le_cyclotomicIntermediateField _ (hb_int j)
        have hbneg_field : b_coeff (negFin j) ∈ Complex.cyclotomicIntermediateField r :=
          cyclotomicInt_le_cyclotomicIntermediateField _ (hb_int (negFin j))
        have hσ_mem : σ (b_coeff (negFin j)) ∈ Complex.cyclotomicIntermediateField r := by
          rw [hσ_on_r _ hbneg_field]
          exact cyclotomicInt_le_cyclotomicIntermediateField _
            (cyclotomicRingHom_mem_cyclotomicInt ur (hb_int (negFin j)))
        have hε_mem : (ε : ℂ) ∈ Complex.cyclotomicIntermediateField r :=
          intCast_mem _ ε
        have hzr_mem : zeta r ^ d ∈ Complex.cyclotomicIntermediateField r :=
          pow_mem zeta_mem_cyclotomicIntermediateField d
        exact sub_mem hσ_mem (mul_mem (mul_mem hε_mem hzr_mem) hbj_field)
      have hdiff_sum : ∑ j : Fin p, diff j * zeta p ^ (j : ℕ) = 0 := by
        simp_rw [diff, sub_mul, Finset.sum_sub_distrib, ← hσY₁_way1, ← hσY₁_way2, sub_self]
      have hdiff_const := (sum_mul_zeta_eq_zero_iff hcop_pr hdiff_field).mp hdiff_sum
      have h2n_lt_p : 2 * n < p := by nlinarith
      let bad : Finset (Fin p) := S_fin ∪ S_fin.image negFin
      have hbad_lt : bad.card < p := by
        have h1 : bad.card ≤ S_fin.card + (S_fin.image negFin).card := Finset.card_union_le _ _
        have h2 : (S_fin.image negFin).card ≤ S_fin.card := Finset.card_image_le
        omega
      have hbad_ssub : bad ⊂ (Finset.univ : Finset (Fin p)) :=
        Finset.ssubset_univ_iff.mpr fun h ↦ by
          rw [h, Finset.card_univ, Fintype.card_fin] at hbad_lt
          exact lt_irrefl _ hbad_lt
      obtain ⟨k₀, -, hk₀_not⟩ := Finset.exists_of_ssubset hbad_ssub
      have hbk₀ : b_coeff k₀ = 0 := by
        by_contra hne
        exact hk₀_not (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩))
      have hbneg_k₀ : b_coeff (negFin k₀) = 0 := by
        by_contra hne
        have hmem : negFin k₀ ∈ S_fin := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
        have himg : k₀ ∈ S_fin.image negFin :=
          Finset.mem_image.mpr ⟨negFin k₀, hmem, hnegFin_invol k₀⟩
        exact hk₀_not (Finset.mem_union_right _ himg)
      have hdiff_k₀ : diff k₀ = 0 := by
        dsimp only [diff]
        rw [hbneg_k₀, hbk₀, map_zero, mul_zero, sub_self]
      have hdiff_zero : ∀ j : Fin p, diff j = 0 := fun j ↦ (hdiff_const j k₀).trans hdiff_k₀
      have hunit_ne0 : (ε : ℂ) * zeta r ^ d ≠ 0 := by
        have hε_ne : (ε : ℂ) ≠ 0 := by
          rcases hε with rfl | rfl <;> norm_num
        exact mul_ne_zero hε_ne (pow_ne_zero d (zeta_ne_zero r))
      have hsym_fin : ∀ j : Fin p, b_coeff j ≠ 0 ↔ b_coeff (negFin j) ≠ 0 := by
        intro j
        have heq : σ (b_coeff (negFin j)) = (ε : ℂ) * zeta r ^ d * b_coeff j :=
          sub_eq_zero.mp (hdiff_zero j)
        constructor
        · intro hbj hneg
          rw [hneg, map_zero] at heq
          exact mul_ne_zero hunit_ne0 hbj heq.symm
        · intro hneg hbj
          rw [hbj, mul_zero] at heq
          exact hneg (hσ_inj_on_r _
            (cyclotomicInt_le_cyclotomicIntermediateField _ (hb_int (negFin j))) heq)
      rw [isSymmetric_iff]
      intro x
      let j : Fin p := ⟨x.val, ZMod.val_lt _⟩
      have hj_cast : (j : ZMod p) = x := ZMod.natCast_zmod_val x
      rw [← hj_cast, ← hnegFin_cast j, hmem_S j, hmem_S (negFin j)]
      exact hsym_fin j
    have hS_bound : ((S.erase 0).card : ℝ) ≤ 2 * Real.logb 3 (p : ℝ) := by
      have h1 : (S.erase 0).card ≤ n := le_trans (Finset.card_erase_le) (by omega)
      have h2 : ((S.erase 0).card : ℝ) ≤ (n : ℝ) := by exact_mod_cast h1
      have hlog : (n : ℝ) / 2 < Real.logb 3 (p : ℝ) :=
        (Real.lt_logb_iff_rpow_lt (by norm_num) (by positivity)).mpr hp_gt_exp
      linarith
    exact hS_no_ud (hasUniqueDifference_of_card_sdiff_zero_le hp5 hS_ne hS_sym hS_bound)

/-! ### Section 7 Worked Example (`p = 107`, `q = 2`, `n = 8`) -/

/-- Verification that `orderOf (2 : ZMod 107) = 106` (which is even). -/
private lemma orderOf_two_zmod_107 : orderOf (2 : ZMod 107) = 106 := by
  have h106 : (2 : ZMod 107) ^ 106 = 1 := by decide
  have h53 : (2 : ZMod 107) ^ 53 ≠ 1 := by decide
  have h2 : (2 : ZMod 107) ^ 2 ≠ 1 := by decide
  have h1 : (2 : ZMod 107) ^ 1 ≠ 1 := by decide
  have h53_prime : (53 : ℕ).Prime := by decide
  have hdvd : orderOf (2 : ZMod 107) ∣ 106 := orderOf_dvd_of_pow_eq_one h106
  have hpos : 0 < orderOf (2 : ZMod 107) :=
    orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨106, by omega, h106⟩)
  have hdiv_cases : orderOf (2 : ZMod 107) = 1 ∨ orderOf (2 : ZMod 107) = 2 ∨
      orderOf (2 : ZMod 107) = 53 ∨ orderOf (2 : ZMod 107) = 106 := by
    have hfac : 106 = 2 * 53 := by norm_num
    rw [hfac] at hdvd
    rcases Nat.prime_two.eq_one_or_self_of_dvd _
        (Nat.gcd_dvd_right (orderOf (2 : ZMod 107)) 2) with hgcd1 | hgcd2
    · have hd53 : orderOf (2 : ZMod 107) ∣ 53 :=
        Nat.Coprime.dvd_of_dvd_mul_left hgcd1 hdvd
      rcases h53_prime.eq_one_or_self_of_dvd _ hd53 with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inl h))
    · have h2d : 2 ∣ orderOf (2 : ZMod 107) := by
        rw [← hgcd2]
        exact Nat.gcd_dvd_left _ _
      obtain ⟨k, hk⟩ := h2d
      have hk53 : k ∣ 53 := by
        rw [hk] at hdvd
        exact (Nat.mul_dvd_mul_iff_left (by omega : 0 < 2)).mp hdvd
      rcases h53_prime.eq_one_or_self_of_dvd _ hk53 with h | h
      · exact Or.inr (Or.inl (by omega))
      · exact Or.inr (Or.inr (Or.inr (by omega)))
  have hpow := pow_orderOf_eq_one (2 : ZMod 107)
  rcases hdiv_cases with h | h | h | h
  · rw [h] at hpow; exact absurd hpow h1
  · rw [h] at hpow; exact absurd hpow h2
  · rw [h] at hpow; exact absurd hpow h53
  · exact h

/-- Field descent for `8`-Weil numbers at `p = 107`: for any positive integer `r` coprime to
`214 = 107 * 2`, every `8`-Weil number `Y ∈ \mathbb{Z}[\zeta_{107 r}]` satisfies
`Y * η ∈ \mathbb{Z}[\zeta_r]` for some root of unity `η`. -/
theorem weil_example_107 {r : ℕ} (hr : 0 < r) (hcop : r.Coprime (107 * 2))
    {Y : ℂ} (hY : IsWeilNumber (107 * r) 8 Y) :
    ∃ η : ℂ, (∃ k : ℕ, 0 < k ∧ η ^ k = 1) ∧ Y * η ∈ cyclotomicInt r := by
  have : Fact (Nat.Prime 107) := ⟨by decide⟩
  have hord : Even (orderOf (2 : ZMod 107)) := by
    rw [orderOf_two_zmod_107]
    exact ⟨53, by norm_num⟩
  have hgt : max ((3 : ℝ) ^ (((2 ^ 3 : ℕ) : ℝ) / 2)) (((2 ^ 3) ^ 2 + 2 ^ 3 + 1 : ℕ) : ℝ) <
      (107 : ℝ) := by
    have hpow : (3 : ℝ) ^ (((2 ^ 3 : ℕ) : ℝ) / 2) = 81 := by
      have h4 : (((2 ^ 3 : ℕ) : ℝ) / 2) = (4 : ℕ) := by norm_num
      rw [h4, Real.rpow_natCast]
      norm_num
    rw [hpow]
    norm_num
  exact weil_field_descent (p := 107) (q := 2) (b := 3) Nat.prime_two (by decide) hr (by omega)
    hcop (by simpa using hY) hord hgt

/-- Helper: `2 ^ (53 * 107) ≡ 107 * 107 - 1 [MOD 107 * 107]` via binomial lifting from
`2 ^ 53 ≡ -1 [MOD 107]`. -/
private lemma two_pow_53_mul_107_modEq :
    2 ^ (53 * 107) ≡ 107 * 107 - 1 [MOD 107 * 107] := by
  rw [← ZMod.natCast_eq_natCast_iff]
  have h53 : (2 : ZMod (107 * 107)) ^ 53 = -1 + 107 * (47 : ZMod (107 * 107)) := by decide
  have hsq : ((107 : ZMod (107 * 107)) * 47) ^ 2 = 0 := by decide
  have hpow_lift : ∀ k : ℕ, ∀ a : ZMod (107 * 107), a ^ 2 = 0 →
      (-1 + a) ^ k = (-1 : ZMod (107 * 107)) ^ k +
        (k : ZMod (107 * 107)) * (-1) ^ (k - 1) * a := by
    intro k a ha
    induction k with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, ih]
      cases m with
      | zero => simp
      | succ m' =>
        have h1 : (-1 + a) * a = -a := by
          have : a * a = 0 := by rwa [sq] at ha
          calc (-1 + a) * a = -a + a * a := by ring
            _ = -a := by rw [this, add_zero]
        have hstep : (-1 : ZMod (107 * 107)) ^ (m' + 1) * (-1) = (-1) ^ (m' + 2) :=
          (pow_succ (-1 : ZMod (107 * 107)) (m' + 1)).symm
        have hneg : (-1 : ZMod (107 * 107)) ^ (m' + 1) = -(-1) ^ m' := by
          rw [pow_succ]; ring
        have hsub : m' + 1 - 1 = m' := rfl
        have hsub2 : m' + 1 + 1 - 1 = m' + 1 := rfl
        rw [hsub, hsub2]
        calc ((-1) ^ (m' + 1) + ↑(m' + 1) * (-1) ^ m' * a) * (-1 + a)
            = (-1) ^ (m' + 1) * (-1) + (-1) ^ (m' + 1) * a +
                ↑(m' + 1) * (-1) ^ m' * ((-1 + a) * a) := by ring
          _ = (-1) ^ (m' + 2) + (-1) ^ (m' + 1) * a +
                ↑(m' + 1) * (-1) ^ m' * (-a) := by rw [hstep, h1]
          _ = (-1) ^ (m' + 2) + ↑(m' + 1 + 1) * (-1) ^ (m' + 1) * a := by
                push_cast; rw [hneg]; ring
  have h107_term : (107 : ZMod (107 * 107)) * (-1) ^ 106 * (107 * 47) = 0 := by decide
  have hneg107 : (-1 : ZMod (107 * 107)) ^ 107 = ((107 * 107 - 1 : ℕ) : ZMod (107 * 107)) := by
    decide
  rw [Nat.cast_pow, Nat.cast_ofNat, pow_mul, h53, hpow_lift 107 _ hsq,
    show (107 - 1 : ℕ) = 106 by rfl, Nat.cast_ofNat, h107_term, add_zero, hneg107]

/-- Field descent for `8`-Weil numbers at `p = 107` and any odd prime `r`: if
`Y ∈ \mathbb{Z}[\zeta_{107 r}]` satisfies `|Y|^2 = 8`, then `Y * η ∈ \mathbb{Z}[\zeta_r]` for
some root of unity `η`. When `r ≠ 107` this follows directly from `weil_example_107`; when
`r = 107` it holds vacuously since `2 ^ (53 * 107) ≡ -1 [MOD 107 * 107]` rules out any `8`-Weil
number in `\mathbb{Z}[\zeta_{107^2}]`. -/
theorem weil_example_107_odd_prime {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2)
    {Y : ℂ} (hY : IsWeilNumber (107 * r) 8 Y) :
    ∃ η : ℂ, (∃ k : ℕ, 0 < k ∧ η ^ k = 1) ∧ Y * η ∈ cyclotomicInt r := by
  by_cases hr107 : r = 107
  · subst hr107
    exfalso
    have : NeZero (107 * 107) := ⟨by decide⟩
    have hodd : Odd (107 * 107) := by decide
    exact not_isWeilNumber_eight_of_frob_neg_one hodd ⟨53 * 107, two_pow_53_mul_107_modEq⟩ ⟨Y, hY⟩
  · have hcop107 : r.Coprime 107 :=
      (hr.coprime_iff_not_dvd).mpr fun hdvd ↦
        hr107 (((by decide : Nat.Prime 107).eq_one_or_self_of_dvd r hdvd).resolve_left hr.ne_one)
    have hcop2 : r.Coprime 2 :=
      (hr.coprime_iff_not_dvd).mpr fun hdvd ↦
        hr2 ((Nat.prime_two.eq_one_or_self_of_dvd r hdvd).resolve_left hr.ne_one)
    exact weil_example_107 hr.pos (hcop107.mul_right hcop2) hY

/-! ### Non-vacuity witness for Theorem `weil` -/

private lemma orderOf_two_zmod_11 : orderOf (2 : ZMod 11) = 10 := by
  have h10 : (2 : ZMod 11) ^ 10 = 1 := by decide
  have h5 : (2 : ZMod 11) ^ 5 ≠ 1 := by decide
  have h2 : (2 : ZMod 11) ^ 2 ≠ 1 := by decide
  have h1 : (2 : ZMod 11) ^ 1 ≠ 1 := by decide
  have hdvd : orderOf (2 : ZMod 11) ∣ 10 := orderOf_dvd_of_pow_eq_one h10
  have hpos : 0 < orderOf (2 : ZMod 11) :=
    orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨10, by omega, h10⟩)
  have hle : orderOf (2 : ZMod 11) ≤ 10 := Nat.le_of_dvd (by omega) hdvd
  have hpow := pow_orderOf_eq_one (2 : ZMod 11)
  interval_cases h : orderOf (2 : ZMod 11)
  · exact absurd hpow h1
  · exact absurd hpow h2
  · omega
  · omega
  · exact absurd hpow h5
  · omega
  · omega
  · omega
  · omega
  · rfl

/-- Explicit non-vacuity witness for `weil_field_descent`: at `p = 11`, `q = 2`, `r = 7`, `b = 1`
(`n = 2`), all hypotheses of `weil_field_descent` hold jointly on a genuine `2`-Weil number
`Y = (1 + \zeta_7 + \zeta_7^2 + \zeta_7^4) * \zeta_{11} \in \mathbb{Z}[\zeta_{77}]`
(a quadratic Gauss-sum lift that does not lie in `\mathbb{Z}[\zeta_7]` until multiplied by the
root of unity `\eta = \zeta_{11}^{-1}`). -/
theorem weil_field_descent_nonvacuous :
    ∃ (p q r b : ℕ) (_ : Fact p.Prime) (Y : ℂ),
      q.Prime ∧ p ≠ q ∧ 0 < r ∧ 0 < b ∧ r.Coprime (p * q) ∧
      IsWeilNumber (p * r) (q ^ b) Y ∧
      Even (orderOf (q : ZMod p)) ∧
      max ((3 : ℝ) ^ (((q ^ b : ℕ) : ℝ) / 2)) (((q ^ b) ^ 2 + q ^ b + 1 : ℕ) : ℝ) < (p : ℝ) ∧
      Y ∉ cyclotomicInt r := by
  have hp11 : Fact (Nat.Prime 11) := ⟨by decide⟩
  let g7 : ℂ := 1 + zeta 7 + zeta 7 ^ 2 + zeta 7 ^ 4
  let Y : ℂ := g7 * zeta 11
  have hg7_int : g7 ∈ cyclotomicInt 7 := by
    refine add_mem (add_mem (add_mem (one_mem _) (zeta_mem_cyclotomicInt 7))
      (pow_mem (zeta_mem_cyclotomicInt 7) 2)) (pow_mem (zeta_mem_cyclotomicInt 7) 4)
  have hg7_norm : g7 * starRingEnd ℂ g7 = 2 := by
    have hz7_pow : zeta 7 ^ 7 = 1 := zeta_pow_eq_one 7
    have hz7_conj : starRingEnd ℂ (zeta 7) = zeta 7 ^ 6 := starRingEnd_zeta_eq_pow (by decide)
    have hz7_sum :
        1 + zeta 7 + zeta 7 ^ 2 + zeta 7 ^ 3 + zeta 7 ^ 4 + zeta 7 ^ 5 + zeta 7 ^ 6 = 0 := by
      have h := (isPrimitiveRoot_zeta (m := 7) (by decide)).geom_sum_eq_zero (by decide)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one] at h
      exact h
    dsimp only [g7]
    simp only [map_add, map_one, map_pow, hz7_conj]
    set z : ℂ := zeta 7
    have hz7 : z ^ 7 = 1 := hz7_pow
    have h1 : z ^ 8 = z := by rw [show (8 : ℕ) = 7 + 1 by rfl, pow_add, hz7, one_mul, pow_one]
    have h3 : z ^ 10 = z ^ 3 := by rw [show (10 : ℕ) = 7 + 3 by rfl, pow_add, hz7, one_mul]
    have h4 : z ^ 12 = z ^ 5 := by rw [show (12 : ℕ) = 7 + 5 by rfl, pow_add, hz7, one_mul]
    have h5 : z ^ 13 = z ^ 6 := by rw [show (13 : ℕ) = 7 + 6 by rfl, pow_add, hz7, one_mul]
    have h6 : z ^ 14 = 1 := by rw [show (14 : ℕ) = 7 * 2 by rfl, pow_mul, hz7, one_pow]
    have h7 : z ^ 16 = z ^ 2 := by rw [show (16 : ℕ) = 14 + 2 by rfl, pow_add, h6, one_mul]
    have h8 : z ^ 24 = z ^ 3 := by
      rw [show (24 : ℕ) = 7 * 3 + 3 by rfl, pow_add, pow_mul, hz7, one_pow, one_mul]
    have h9 : z ^ 25 = z ^ 4 := by
      rw [show (25 : ℕ) = 7 * 3 + 4 by rfl, pow_add, pow_mul, hz7, one_pow, one_mul]
    have h10 : z ^ 26 = z ^ 5 := by
      rw [show (26 : ℕ) = 7 * 3 + 5 by rfl, pow_add, pow_mul, hz7, one_pow, one_mul]
    have h11 : z ^ 28 = 1 := by
      rw [show (28 : ℕ) = 7 * 4 by rfl, pow_mul, hz7, one_pow]
    have hexp :
        (1 + z + z ^ 2 + z ^ 4) * (1 + z ^ 6 + (z ^ 6) ^ 2 + (z ^ 6) ^ 4) =
          4 + 2 * (z + z ^ 2 + z ^ 3 + z ^ 4 + z ^ 5 + z ^ 6) := by
      calc (1 + z + z ^ 2 + z ^ 4) * (1 + z ^ 6 + (z ^ 6) ^ 2 + (z ^ 6) ^ 4)
          = 1 + z ^ 6 + z ^ 12 + z ^ 24 +
            z + z ^ 7 + z ^ 13 + z ^ 25 +
            z ^ 2 + z ^ 8 + z ^ 14 + z ^ 26 +
            z ^ 4 + z ^ 10 + z ^ 16 + z ^ 28 := by ring
        _ = 1 + z ^ 6 + z ^ 5 + z ^ 3 +
            z + 1 + z ^ 6 + z ^ 4 +
            z ^ 2 + z + 1 + z ^ 5 +
            z ^ 4 + z ^ 3 + z ^ 2 + 1 := by
            rw [hz7, h1, h3, h4, h5, h6, h7, h8, h9, h10, h11]
        _ = 4 + 2 * (z + z ^ 2 + z ^ 3 + z ^ 4 + z ^ 5 + z ^ 6) := by ring
    rw [hexp]
    linear_combination 2 * hz7_sum
  refine ⟨11, 2, 7, 1, hp11, Y, Nat.prime_two, by decide, by omega, by omega, by decide, ?_, ?_,
    ?_, ?_⟩
  · rw [isWeilNumber_iff_mul_conj]
    have hY_int : Y ∈ cyclotomicInt (11 * 7) := by
      refine mul_mem (cyclotomicInt_le_of_dvd (by decide) (dvd_mul_left 7 11) hg7_int)
        (cyclotomicInt_le_of_dvd (by decide) (dvd_mul_right 11 7) (zeta_mem_cyclotomicInt 11))
    refine ⟨hY_int, ?_⟩
    have hz11_norm : zeta 11 * starRingEnd ℂ (zeta 11) = 1 := by
      rw [starRingEnd_zeta, mul_inv_cancel₀ (zeta_ne_zero 11)]
    dsimp only [Y]
    rw [map_mul]
    calc g7 * zeta 11 * (starRingEnd ℂ g7 * starRingEnd ℂ (zeta 11))
        = (g7 * starRingEnd ℂ g7) * (zeta 11 * starRingEnd ℂ (zeta 11)) := by ring
      _ = 2 := by rw [hg7_norm, hz11_norm, mul_one]
      _ = ((2 ^ 1 : ℕ) : ℂ) := by norm_num
  · change Even (orderOf (2 : ZMod 11))
    rw [orderOf_two_zmod_11]
    exact ⟨5, by norm_num⟩
  · have h1 : (((2 ^ 1 : ℕ) : ℝ) / 2) = 1 := by norm_num
    rw [h1, Real.rpow_one]
    norm_num
  · intro hY7
    have : NeZero (7 : ℕ) := ⟨by decide⟩
    let c : Fin 11 → ℂ := fun i ↦
      if i.1 = 0 then -Y else if i.1 = 1 then g7 else 0
    have hc_field : ∀ i : Fin 11, c i ∈ Complex.cyclotomicIntermediateField 7 := by
      intro i
      dsimp only [c]
      split_ifs
      · exact neg_mem (cyclotomicInt_le_cyclotomicIntermediateField _ hY7)
      · exact cyclotomicInt_le_cyclotomicIntermediateField _ hg7_int
      · exact zero_mem _
    have hsum : ∑ i : Fin 11, c i * zeta 11 ^ (i : ℕ) = 0 := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      have htail :
          ∑ i : Fin 9, c i.succ.succ * zeta 11 ^ ((i.succ.succ : Fin 11) : ℕ) = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hci : c i.succ.succ = 0 := by
          dsimp only [c]
          have hval : (i.succ.succ : ℕ) = (i : ℕ) + 2 := by simp [Fin.val_succ]
          split_ifs with h0 h1
          · exfalso; change (i.succ.succ : ℕ) = 0 at h0; omega
          · exfalso; change (i.succ.succ : ℕ) = 1 at h1; omega
          · rfl
        rw [hci, zero_mul]
      rw [htail, add_zero]
      have h0 : c 0 = -Y := by simp [c]
      have h1 : c (Fin.succ 0) = g7 := by simp [c]
      rw [h0, h1]
      simp [Y]
    have hconst := (sum_mul_zeta_eq_zero_iff (p := 11) (r := 7) (by decide) hc_field).mp hsum
    have h12 : c ⟨1, by decide⟩ = c ⟨2, by decide⟩ := hconst ⟨1, by decide⟩ ⟨2, by decide⟩
    have hg7_eq0 : g7 = 0 := by simpa [c] using h12
    rw [hg7_eq0, zero_mul] at hg7_norm
    norm_num at hg7_norm

end Papers.arxiv_1902_05195
