module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nitya Mani, Simon Rubinstein-Salzedo,
   "Diophantine Tuples over $\mathbb{Z}_p$", arXiv:1902.09048 (v1),
   https://arxiv.org/abs/1902.09048. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1902_09048.Reduction

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Totient
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.FinCases
import TauCeti.RingTheory.DiscreteValuationRing.Basic

/-!
# $\mathbb{Z}_2$ Diophantine Pairs and Pair Valuation Strata over $\mathcal{O}_K$

This module formalizes Proposition 2.3 ($\mathrm{dioph}_2^1(\mathbb{Z}_2) = 1/3$) of
`arXiv:1902.09048v1`, the zero-measure property of the curve $ab + r = 0$ over $\mathcal{O}_K$
for $r \ne 0$, and the exact product Haar measure formula for every even-valuation stratum
$B_{2k}(r) = \{(a, b) \in \mathcal{O}_K^2 : ab + r \ne 0,\, v_\pi(ab + r) = 2k,\,
ab + r \in \square(\mathcal{O}_K)\}$ in odd residue characteristic, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1902_09048.diophPadic_two_two_one`: exact Haar measure
  $\mathrm{dioph}_2^1(\mathbb{Z}_2) = 1 / 3$.
* `Papers.arxiv_1902_09048.localRingProdMeasure_real_mul_add_eq_zero`: nullity of the locus
  $a_0 a_1 + r = 0$ over $\mathcal{O}_K$ when $r \ne 0$.
* `Papers.arxiv_1902_09048.pairValStratumLocalRing`,
  `Papers.arxiv_1902_09048.pairValStratumPadic`: valuation strata of $D(r)$ pairs over
  $\mathcal{O}_K$ and $\mathbb{Z}_p$.
* `Papers.arxiv_1902_09048.localRingProdMeasure_pairValStratum`: unified exact measure formula
  for `pairValStratumLocalRing K r k` covering the regimes $v_\pi(r) < 2k$, $2k < v_\pi(r)$, and
  $v_\pi(r) = 2k$.

## Source correspondence

* §2, Proposition 2.3 (`main.tex` lines 223–240): `diophPadic_two_two_one`.
* §3, Lemmas 3.5–3.7 (`main.tex` lines 319–396) and §4 Case 3a (`main.tex` lines 467–472):
  `pairValStratumLocalRing`, `pairValStratumPadic`, `localRingProdMeasure_pairValStratum`.

## Formalization notes

* In §3, Lemma 3.5 (`main.tex` line 322), lifting $b' \pmod{p^{\beta + 1 - \alpha}}$ to
  $\pmod{p^{\beta + 1 - e_b}}$ produces $p^{e_a}$ lifts rather than $p^{\alpha}$, giving the true
  stratum measure $(\alpha + 1)(q - 1)^2 / (2 q^{\beta + 2})$ in
  `localRingProdMeasure_pairValStratum` when $\alpha < 2k$ rather than
  $(q - 1)(q^{\alpha + 1} - 1) / (2 q^{\beta + 2})$.
* In §3, Lemma 3.7 (`main.tex` lines 364–365), the two branches $\chi(s) = 1$ and $\chi(s) = -1$
  were transposed relative to the proof of Lemma 3.7 (`main.tex` lines 378–395) and Theorem 7.1
  (`main.tex` lines 746–752).
-/

public section

open MeasureTheory ValuativeRel IsNonarchimedeanLocalField
open scoped ENNReal BigOperators

namespace Papers.arxiv_1902_09048

/-! ### Common Series and Combinatorial Helpers -/

/-- Exact evaluation of `∑' k : ℕ, (2 * (k : ℝ) + 1) * q⁻¹ ^ (2 * k + 2)` for `1 < q`. -/
private theorem tsum_two_mul_add_one_mul_inv_pow {q : ℝ} (hq : 1 < q) :
    (∑' k : ℕ, (2 * (k : ℝ) + 1) * q⁻¹ ^ (2 * k + 2)) = (q ^ 2 + 1) / (q ^ 2 - 1) ^ 2 := by
  let x : ℝ := (q ^ 2)⁻¹
  have hx_nonneg : 0 ≤ x := by positivity
  have hx_lt : x < 1 := inv_lt_one_of_one_lt₀ (one_lt_pow₀ hq (by norm_num))
  have hx_norm : ‖x‖ < 1 := by simpa [Real.norm_of_nonneg hx_nonneg] using hx_lt
  have h1 : HasSum (fun n : ℕ ↦ (n : ℝ) * x ^ n) (x / (1 - x) ^ 2) :=
    hasSum_coe_mul_geometric_of_norm_lt_one hx_norm
  have h2 : HasSum (fun n : ℕ ↦ x ^ n) (1 - x)⁻¹ :=
    hasSum_geometric_of_lt_one hx_nonneg hx_lt
  have hcomb := ((h1.mul_left 2).add h2).mul_left x
  have hterm (k : ℕ) :
      x * (2 * ((k : ℝ) * x ^ k) + x ^ k) = (2 * (k : ℝ) + 1) * q⁻¹ ^ (2 * k + 2) := by
    have hpow : x ^ k = q⁻¹ ^ (2 * k) := by simp [x, pow_mul, inv_pow]
    have hxpow : x = q⁻¹ ^ 2 := by simp [x, inv_pow]
    rw [hpow, hxpow]
    have heq : q⁻¹ ^ 2 * q⁻¹ ^ (2 * k) = q⁻¹ ^ (2 * k + 2) := by rw [← pow_add]; ring_nf
    calc q⁻¹ ^ 2 * (2 * ((k : ℝ) * q⁻¹ ^ (2 * k)) + q⁻¹ ^ (2 * k))
        = (2 * (k : ℝ) + 1) * (q⁻¹ ^ 2 * q⁻¹ ^ (2 * k)) := by ring
      _ = (2 * (k : ℝ) + 1) * q⁻¹ ^ (2 * k + 2) := by rw [heq]
  simp_rw [hterm] at hcomb
  rw [hcomb.tsum_eq]
  have hq0 : q ≠ 0 := by linarith
  have hq2 : q ^ 2 - 1 ≠ 0 := by nlinarith
  have hx1 : 1 - x ≠ 0 := sub_ne_zero.mpr hx_lt.ne'
  simp only [x]
  field_simp [hq0, hq2, hx1]
  ring

/-- Odd-index `Fin 2 → α` pair product formula for finite filters:
`#{b : Fin 2 → α | P (b 0) (b 1)} = ∑ a : α, #{b : α | P a b}`. -/
private theorem card_filter_finTwo {α : Type*} [Fintype α] (P : α → α → Prop)
    [∀ a, DecidablePred (P a)] [DecidablePred (fun b : Fin 2 → α ↦ P (b 0) (b 1))] :
    (Finset.univ.filter fun b : Fin 2 → α ↦ P (b 0) (b 1)).card =
      ∑ a : α, (Finset.univ.filter (P a)).card := by
  classical
  let e2 : (Fin 2 → α) ≃ α × α :=
    ⟨fun f ↦ (f 0, f 1), fun p ↦ ![p.1, p.2],
      fun f ↦ by ext i; fin_cases i <;> rfl, fun ⟨_, _⟩ ↦ rfl⟩
  have h1 : (Finset.univ.filter fun b : Fin 2 → α ↦ P (b 0) (b 1)).card =
      (Finset.univ.filter fun p : α × α ↦ P p.1 p.2).card := by
    rw [← Fintype.card_coe, ← Fintype.card_coe]
    refine Fintype.card_congr
      ⟨fun x ↦ ⟨e2 x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp x.2).2⟩⟩,
       fun y ↦ ⟨e2.symm y.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
         simpa [e2] using (Finset.mem_filter.mp y.2).2⟩⟩,
       fun x ↦ Subtype.ext (e2.symm_apply_apply x.1),
       fun y ↦ Subtype.ext (e2.apply_symm_apply y.1)⟩
  rw [h1, Finset.card_filter, Fintype.sum_prod_type]
  congr 1; ext a
  rw [Finset.card_filter]

/-! ### Section 2: Haar Measure of Diophantine Pairs over $\mathbb{Z}_2$ -/

/-- The locus `{a : Fin 2 → ℤ_[2] | a 0 * a 1 + 1 = 0}` has `(padicProdMeasure 2 2).real`
equal to `0`. -/
private theorem padicProdMeasure_real_mul_add_one_eq_zero :
    (padicProdMeasure 2 2).real {a : Fin 2 → ℤ_[2] | a 0 * a 1 + 1 = 0} = 0 := by
  let _ : MeasurableSpace ℤ_[2] := borel ℤ_[2]
  have _ := padicProdMeasure_isProbabilityMeasure 2 2
  set S : Set (Fin 2 → ℤ_[2]) := {a | a 0 * a 1 + 1 = 0}
  have hle (n : ℕ) (hn : 1 ≤ n) :
      (padicProdMeasure 2 2).real S ≤ (2 : ℝ)⁻¹ ^ (n + 1) := by
    let P (b : Fin 2 → ZMod (2 ^ n)) : Prop := b 0 * b 1 + 1 = 0
    have hsub : S ⊆ {a : Fin 2 → ℤ_[2] | P (fun i ↦ PadicInt.toZModPow n (a i))} := by
      intro a ha
      have h0 : a 0 * a 1 + 1 = 0 := ha
      have hm := congrArg (PadicInt.toZModPow n) h0
      simpa [P, map_add, map_mul, map_one, map_zero] using hm
    have hmeas_le :
        (padicProdMeasure 2 2).real S ≤
          ((Finset.univ.filter P).card : ℝ) / (2 : ℝ) ^ (2 * n) := by
      calc (padicProdMeasure 2 2).real S
          ≤ (padicProdMeasure 2 2).real
              {a : Fin 2 → ℤ_[2] | P (fun i ↦ PadicInt.toZModPow n (a i))} :=
            measureReal_mono hsub
        _ = ((Finset.univ.filter P).card : ℝ) / (2 : ℝ) ^ (2 * n) :=
            padicProdMeasure_real_preimage_toZModPow_filter 2 2 n P
    have _ : NeZero (2 ^ n) := ⟨pow_ne_zero n two_ne_zero⟩
    have hcard_P :
        (Finset.univ.filter P).card ≤ 2 ^ (n - 1) := by
      rw [card_filter_finTwo (fun x y : ZMod (2 ^ n) ↦ x * y + 1 = 0)]
      have hunit_card :
          (Finset.univ.filter fun x : ZMod (2 ^ n) ↦ IsUnit x).card = 2 ^ (n - 1) := by
        have htot := Nat.totient_prime_pow Nat.prime_two hn
        rw [← ZMod.card_units_eq_totient (2 ^ n)] at htot
        have heq :
            (Finset.univ.filter fun x : ZMod (2 ^ n) ↦ IsUnit x).card =
              Fintype.card (ZMod (2 ^ n))ˣ := by
          rw [← Fintype.card_coe]
          exact Fintype.card_congr
            ⟨fun x ↦ (Finset.mem_filter.mp x.2).2.unit,
             fun u ↦ ⟨(u : ZMod (2 ^ n)),
               Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.isUnit⟩⟩,
             fun x ↦ Subtype.ext ((Finset.mem_filter.mp x.2).2.unit_spec),
             fun _ ↦ Units.ext rfl⟩
        rw [heq, htot]
        omega
      have hterm (x : ZMod (2 ^ n)) :
          (Finset.univ.filter fun y : ZMod (2 ^ n) ↦ x * y + 1 = 0).card ≤
            if IsUnit x then 1 else 0 := by
        split_ifs with hx
        · refine Finset.card_le_one.mpr fun y₁ hy₁ y₂ hy₂ ↦ ?_
          have h1 : x * y₁ = -1 := eq_neg_of_add_eq_zero_left (Finset.mem_filter.mp hy₁).2
          have h2 : x * y₂ = -1 := eq_neg_of_add_eq_zero_left (Finset.mem_filter.mp hy₂).2
          exact hx.mul_left_cancel (h1.trans h2.symm)
        · rw [le_zero_iff, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro y _ hy
          have h1 : x * (-y) = 1 := by linear_combination -hy
          exact hx (IsUnit.of_mul_eq_one (-y) h1)
      calc ∑ x : ZMod (2 ^ n), (Finset.univ.filter fun y : ZMod (2 ^ n) ↦ x * y + 1 = 0).card
          ≤ ∑ x : ZMod (2 ^ n), (if IsUnit x then 1 else 0) :=
            Finset.sum_le_sum fun x _ ↦ hterm x
        _ = (Finset.univ.filter fun x : ZMod (2 ^ n) ↦ IsUnit x).card := by
            simp only [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
              nsmul_eq_mul, mul_one]
            rfl
        _ = 2 ^ (n - 1) := hunit_card
    have hdiv :
        ((Finset.univ.filter P).card : ℝ) / (2 : ℝ) ^ (2 * n) ≤ (2 : ℝ)⁻¹ ^ (n + 1) := by
      calc ((Finset.univ.filter P).card : ℝ) / (2 : ℝ) ^ (2 * n)
          ≤ (2 : ℝ) ^ (n - 1) / (2 : ℝ) ^ (2 * n) := by
            gcongr; exact_mod_cast hcard_P
        _ = (2 : ℝ)⁻¹ ^ (n + 1) := by
            rw [inv_pow, div_eq_mul_inv, eq_comm]
            have h2n : (2 : ℝ) ^ (2 * n) = (2 : ℝ) ^ (n - 1) * (2 : ℝ) ^ (n + 1) := by
              rw [← pow_add]; congr 1; omega
            rw [h2n, mul_inv]
            have hp0 : (2 : ℝ) ^ (n - 1) ≠ 0 := by positivity
            field_simp [hp0]
    exact hmeas_le.trans hdiv
  refine le_antisymm ?_ measureReal_nonneg
  have hlim : Filter.Tendsto (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ (n + 1)) Filter.atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (2 : ℝ)⁻¹ < 1)).comp
      (Filter.tendsto_add_atTop_nat 1)
  refine le_of_tendsto_of_tendsto tendsto_const_nhds hlim ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  exact hle n hn

/-- Partition of `diophTupleSet 2 (1 : ℤ_[2]) \ {a | a 0 * a 1 + 1 = 0}` into the even-valuation
strata `A k = {a : Fin 2 → ℤ_[2] | a 0 * a 1 + 1 ≠ 0 ∧ (a 0 * a 1 + 1).valuation = 2 * k ∧
IsSquare (a 0 * a 1 + 1)}`. -/
private theorem diophTupleSet_two_one_padic_two_sdiff_eq_iUnion :
    diophTupleSet 2 (1 : ℤ_[2]) \ {a : Fin 2 → ℤ_[2] | a 0 * a 1 + 1 = 0} =
      ⋃ k : ℕ, {a : Fin 2 → ℤ_[2] |
        a 0 * a 1 + 1 ≠ 0 ∧ (a 0 * a 1 + 1).valuation = 2 * k ∧ IsSquare (a 0 * a 1 + 1)} := by
  ext a
  simp only [Set.mem_sdiff, mem_diophTupleSet, isDrTuple_two_iff, Set.mem_ofPred_eq, Set.mem_iUnion]
  constructor
  · rintro ⟨⟨y, hy⟩, hne⟩
    have hy0 : y ≠ 0 := fun h0 ↦ hne (by simp [hy, h0])
    have hv : (a 0 * a 1 + 1).valuation = 2 * y.valuation := by
      rw [hy, PadicInt.valuation_mul hy0 hy0]; omega
    exact ⟨y.valuation, hne, hv, ⟨y, hy⟩⟩
  · rintro ⟨_, hne, _, hsq⟩
    exact ⟨hsq, hne⟩

/-- Measure of the `k = 0` stratum for `D(1)` pairs over `ℤ_[2]`, computed over `ZMod 8`. -/
private theorem padicProdMeasure_real_two_one_stratum_zero :
    (padicProdMeasure 2 2).real
        {a : Fin 2 → ℤ_[2] |
          a 0 * a 1 + 1 ≠ 0 ∧ (a 0 * a 1 + 1).valuation = 2 * 0 ∧ IsSquare (a 0 * a 1 + 1)} =
      5 / 16 := by
  let P (b : Fin 2 → ZMod (2 ^ 3)) : Prop := b 0 * b 1 + 1 = 1
  have hset :
      {a : Fin 2 → ℤ_[2] |
        a 0 * a 1 + 1 ≠ 0 ∧ (a 0 * a 1 + 1).valuation = 2 * 0 ∧ IsSquare (a 0 * a 1 + 1)} =
        {a : Fin 2 → ℤ_[2] | P (fun i ↦ PadicInt.toZModPow 3 (a i))} := by
    ext a
    rw [Set.mem_ofPred_eq, ne_zero_and_valuation_eq_two_mul_and_isSquare_padicInt_two_iff 0]
    simp [P, map_add, map_mul, map_one]
  rw [hset, padicProdMeasure_real_preimage_toZModPow_filter 2 2 3 P]
  have hcard : (Finset.univ.filter P).card = 20 := by
    rw [card_filter_finTwo (fun x y : ZMod (2 ^ 3) ↦ x * y + 1 = 1)]
    decide
  rw [hcard]
  norm_num

/-- Measure of the `k + 1` (`k ≥ 0`) stratum for `D(1)` pairs over `ℤ_[2]`. -/
private theorem padicProdMeasure_real_two_one_stratum_succ (k : ℕ) :
    (padicProdMeasure 2 2).real
        {a : Fin 2 → ℤ_[2] |
          a 0 * a 1 + 1 ≠ 0 ∧ (a 0 * a 1 + 1).valuation = 2 * (k + 1) ∧
            IsSquare (a 0 * a 1 + 1)} =
      (1 / 16 : ℝ) * (1 / 4 : ℝ) ^ (k + 1) := by
  let n : ℕ := 2 * (k + 1) + 3
  let target : ZMod (2 ^ n) := (2 : ZMod (2 ^ n)) ^ (2 * (k + 1)) - 1
  let P (b : Fin 2 → ZMod (2 ^ n)) : Prop := b 0 * b 1 = target
  have hset :
      {a : Fin 2 → ℤ_[2] |
        a 0 * a 1 + 1 ≠ 0 ∧ (a 0 * a 1 + 1).valuation = 2 * (k + 1) ∧
          IsSquare (a 0 * a 1 + 1)} =
        {a : Fin 2 → ℤ_[2] | P (fun i ↦ PadicInt.toZModPow n (a i))} := by
    ext a
    rw [Set.mem_ofPred_eq,
      ne_zero_and_valuation_eq_two_mul_and_isSquare_padicInt_two_iff (k + 1)]
    simp only [P, target, Set.mem_ofPred_eq, map_add, map_mul, map_one, eq_sub_iff_add_eq, n]
  rw [hset, padicProdMeasure_real_preimage_toZModPow_filter 2 2 n P]
  have _ : NeZero (2 ^ n) := ⟨pow_ne_zero n two_ne_zero⟩
  have ht_unit : IsUnit target := by
    have h2m : 4 ≤ 2 ^ (2 * (k + 1)) := by
      have hpow : (2 : ℕ) ^ 2 ≤ 2 ^ (2 * (k + 1)) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hlt : 2 ^ (2 * (k + 1)) - 1 < 2 ^ n := by
      have hlt1 : 2 ^ (2 * (k + 1)) < 2 ^ n :=
        Nat.pow_lt_pow_right (by norm_num) (by omega)
      omega
    have hval : target.val = 2 ^ (2 * (k + 1)) - 1 := by
      have hcast : target = (((2 ^ (2 * (k + 1)) - 1 : ℕ) : ZMod (2 ^ n))) := by
        simp only [target, Nat.cast_sub (by omega : 1 ≤ 2 ^ (2 * (k + 1))), Nat.cast_pow,
          Nat.cast_ofNat, Nat.cast_one]
      rw [hcast, ZMod.val_natCast_of_lt hlt]
    have hcop : Nat.Coprime target.val (2 ^ n) := by
      rw [hval]
      refine Nat.Coprime.pow_right n ?_
      rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
      intro hdvd
      have heven : 2 ∣ 2 ^ (2 * (k + 1)) := dvd_pow_self 2 (by omega)
      have h1 : 2 ∣ 2 ^ (2 * (k + 1)) - (2 ^ (2 * (k + 1)) - 1) := Nat.dvd_sub heven hdvd
      rw [Nat.sub_sub_self (by omega)] at h1
      omega
    rw [← ZMod.natCast_zmod_val target, ← ZMod.coe_unitOfCoprime target.val hcop]
    exact Units.isUnit _
  have hcard_P : (Finset.univ.filter P).card = 2 ^ (n - 1) := by
    rw [card_filter_finTwo (fun x y : ZMod (2 ^ n) ↦ x * y = target)]
    have hterm (x : ZMod (2 ^ n)) :
        (Finset.univ.filter fun y : ZMod (2 ^ n) ↦ x * y = target).card =
          if IsUnit x then 1 else 0 := by
      split_ifs with hx
      · rw [Finset.card_eq_one]
        refine ⟨(hx.unit⁻¹ : (ZMod (2 ^ n))ˣ) * target, ?_⟩
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        refine ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩
        · have hmul : (hx.unit⁻¹ : (ZMod (2 ^ n))ˣ) * (x * y) =
              (hx.unit⁻¹ : (ZMod (2 ^ n))ˣ) * target := congrArg _ hy
          simpa [← mul_assoc] using hmul
        · rw [hy, ← mul_assoc]; simp
      · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro y _ hxy
        rcases ht_unit with ⟨u, hu⟩
        have h1 : x * (y * (u⁻¹ : (ZMod (2 ^ n))ˣ)) = 1 := by
          calc x * (y * (u⁻¹ : (ZMod (2 ^ n))ˣ)) = (x * y) * (u⁻¹ : (ZMod (2 ^ n))ˣ) := by
                ring
            _ = (u : ZMod (2 ^ n)) * (u⁻¹ : (ZMod (2 ^ n))ˣ) := by rw [hxy, hu]
            _ = 1 := u.mul_inv
        exact hx (IsUnit.of_mul_eq_one _ h1)
    simp_rw [hterm]
    have htot := Nat.totient_prime_pow Nat.prime_two (by omega : 0 < n)
    rw [← ZMod.card_units_eq_totient (2 ^ n)] at htot
    have hsum :
        (∑ x : ZMod (2 ^ n), (if IsUnit x then (1 : ℕ) else 0)) =
          (Finset.univ.filter fun x : ZMod (2 ^ n) ↦ IsUnit x).card := by
      simp only [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
        mul_one]
      rfl
    rw [hsum]
    have heq :
        (Finset.univ.filter fun x : ZMod (2 ^ n) ↦ IsUnit x).card =
          Fintype.card (ZMod (2 ^ n))ˣ := by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr
        ⟨fun x ↦ (Finset.mem_filter.mp x.2).2.unit,
         fun u ↦ ⟨(u : ZMod (2 ^ n)), Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.isUnit⟩⟩,
         fun x ↦ Subtype.ext ((Finset.mem_filter.mp x.2).2.unit_spec),
         fun _ ↦ Units.ext rfl⟩
    rw [heq, htot]
    omega
  rw [hcard_P]
  have h2n : 2 * n = (n - 1) + (2 * (k + 1) + 4) := by omega
  rw [Nat.cast_pow, Nat.cast_ofNat, h2n, pow_add, div_eq_mul_inv]
  have hpow0 : (2 : ℝ) ^ (n - 1) ≠ 0 := by positivity
  rw [mul_inv]
  have hexp : 2 * (k + 1) + 4 = 4 + 2 * (k + 1) := by ring
  rw [hexp, pow_add, pow_mul, mul_inv]
  have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
  have h16 : (16 : ℝ) = 2 ^ 4 := by norm_num
  rw [h4, h16]
  field_simp [hpow0]
  simp [inv_pow]

/-- Exact Haar measure of Diophantine pairs over $\mathbb{Z}_2$: $\mathrm{dioph}_2^1(\mathbb{Z}_2) =
1 / 3$. -/
theorem diophPadic_two_two_one : diophPadic 2 2 1 = 1 / 3 := by
  let _ : MeasurableSpace ℤ_[2] := borel ℤ_[2]
  have _ := padicProdMeasure_isProbabilityMeasure 2 2
  have hzero := padicProdMeasure_real_mul_add_one_eq_zero
  let Z : Set (Fin 2 → ℤ_[2]) := {a | a 0 * a 1 + 1 = 0}
  let A (k : ℕ) : Set (Fin 2 → ℤ_[2]) :=
    {a | a 0 * a 1 + 1 ≠ 0 ∧ (a 0 * a 1 + 1).valuation = 2 * k ∧ IsSquare (a 0 * a 1 + 1)}
  have hA_meas (k : ℕ) :
      @MeasurableSet (Fin 2 → ℤ_[2])
        (@MeasurableSpace.pi (Fin 2) (fun _ ↦ ℤ_[2]) (fun _ ↦ borel ℤ_[2])) (A k) := by
    let P (b : Fin 2 → ZMod (2 ^ (2 * k + 3))) : Prop :=
      b 0 * b 1 + 1 = (2 : ZMod (2 ^ (2 * k + 3))) ^ (2 * k)
    have hset : A k = {a : Fin 2 → ℤ_[2] | P (fun i ↦ PadicInt.toZModPow (2 * k + 3) (a i))} := by
      ext a
      rw [Set.mem_ofPred_eq, ne_zero_and_valuation_eq_two_mul_and_isSquare_padicInt_two_iff k]
      simp [P, map_add, map_mul, map_one]
    rw [hset, measurableSpace_pi_padic_eq_borel]
    have hc :
        Continuous (fun a : Fin 2 → ℤ_[2] ↦ fun i ↦ PadicInt.toZModPow (2 * k + 3) (a i)) :=
      continuous_pi fun i ↦ Continuous.comp (PadicInt.continuous_toZModPow (2 * k + 3))
        (continuous_apply i)
    let _ : MeasurableSpace (Fin 2 → ℤ_[2]) := borel (Fin 2 → ℤ_[2])
    let _ : BorelSpace (Fin 2 → ℤ_[2]) := ⟨rfl⟩
    exact ((isOpen_discrete {b : Fin 2 → ZMod (2 ^ (2 * k + 3)) | P b}).preimage hc).measurableSet
  have hdisj : Pairwise (Function.onFun Disjoint A) := fun i j hij ↦ by
    rw [Function.onFun, Set.disjoint_left]
    rintro a ⟨_, hi, _⟩ ⟨_, hj, _⟩
    exact hij (by omega)
  have hdioph :
      diophPadic 2 2 1 = ∑' k : ℕ, (padicProdMeasure 2 2).real (A k) := by
    rw [diophPadic_eq_prodMeasure_real]
    have hsdiff :
        (padicProdMeasure 2 2).real (diophTupleSet 2 (1 : ℤ_[2]) \ Z) =
          (padicProdMeasure 2 2).real (diophTupleSet 2 (1 : ℤ_[2])) :=
      measureReal_sdiff_null hzero
    rw [← hsdiff, diophTupleSet_two_one_padic_two_sdiff_eq_iUnion,
      padicProdMeasure_real_iUnion_nat 2 2 hA_meas hdisj]
  have hA_eq (k : ℕ) :
      (padicProdMeasure 2 2).real (A (k + 1)) = (1 / 16 : ℝ) * (1 / 4 : ℝ) ^ (k + 1) :=
    padicProdMeasure_real_two_one_stratum_succ k
  have hsumm_tail : Summable fun k : ℕ ↦ (1 / 16 : ℝ) * (1 / 4 : ℝ) ^ (k + 1) := by
    refine Summable.mul_left _ ?_
    simpa [pow_succ'] using
      (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 4 : ℝ) < 1)).mul_left
        (1 / 4 : ℝ)
  have hsumm : Summable fun k : ℕ ↦ (padicProdMeasure 2 2).real (A k) := by
    rw [← summable_nat_add_iff 1]
    simpa only [hA_eq] using hsumm_tail
  rw [hdioph, ← hsumm.sum_add_tsum_nat_add 1, Finset.sum_range_one]
  change (padicProdMeasure 2 2).real (A 0) +
      (∑' k : ℕ, (padicProdMeasure 2 2).real (A (k + 1))) = 1 / 3
  rw [padicProdMeasure_real_two_one_stratum_zero]
  simp_rw [hA_eq]
  have htsum : (∑' k : ℕ, (1 / 16 : ℝ) * (1 / 4 : ℝ) ^ (k + 1)) = 1 / 48 := by
    have hpow (k : ℕ) : (1 / 16 : ℝ) * (1 / 4 : ℝ) ^ (k + 1) = (1 / 64 : ℝ) * (1 / 4 : ℝ) ^ k := by
      rw [pow_succ']; ring
    simp_rw [hpow, tsum_mul_left,
      tsum_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 4 : ℝ) < 1)]
    norm_num
  rw [htsum]
  norm_num

/-! ### Section 3 & Theorem 7.1: Uniform Pair-Stratum Measures over $\mathcal{O}_K$ -/

/-- Exact evaluation of `Nat.card (𝒪[K] ⧸ 𝓂[K] ^ n)` for a nonarchimedean local field `K`. -/
private theorem natCard_quot_pow_eq (K : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (n : ℕ) :
    Nat.card (𝒪[K] ⧸ IsLocalRing.maximalIdeal 𝒪[K] ^ n) = Nat.card 𝓀[K] ^ n :=
  natCard_quotient_maximalIdeal_pow_localRing K n

/-- Every quotient `𝒪[K] ⧸ 𝓂[K] ^ n` is finite. -/
private theorem finite_quot_pow (K : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (n : ℕ) :
    Finite (𝒪[K] ⧸ IsLocalRing.maximalIdeal 𝒪[K] ^ n) :=
  Nat.finite_of_card_ne_zero <| by
    rw [natCard_quot_pow_eq]; exact pow_ne_zero n Nat.card_pos.ne'

@[instance_reducible]
private noncomputable def fintypeQuotPow (K : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (n : ℕ) :
    Fintype (𝒪[K] ⧸ IsLocalRing.maximalIdeal 𝒪[K] ^ n) :=
  let _ := finite_quot_pow K n
  Fintype.ofFinite _

/-- Cardinality of the image of `𝓂[K] ^ k` in `𝒪[K] ⧸ 𝓂[K] ^ n` (`k ≤ n`) equals
`|κ_K| ^ (n - k)`. -/
private theorem card_idealPow_image_quot {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {k n : ℕ} (hkn : k ≤ n) :
    Nat.card {x : 𝒪[K] ⧸ IsLocalRing.maximalIdeal 𝒪[K] ^ n |
        ∃ y ∈ IsLocalRing.maximalIdeal 𝒪[K] ^ k,
          Ideal.Quotient.mk (IsLocalRing.maximalIdeal 𝒪[K] ^ n) y = x} =
      Nat.card 𝓀[K] ^ (n - k) := by
  let _ : Finite (𝒪[K] ⧸ IsLocalRing.maximalIdeal 𝒪[K] ^ n) := finite_quot_pow K n
  let mk : 𝒪[K] →+* (𝒪[K] ⧸ IsLocalRing.maximalIdeal 𝒪[K] ^ n) :=
    Ideal.Quotient.mk (IsLocalRing.maximalIdeal 𝒪[K] ^ n)
  let Ikn : Ideal (𝒪[K] ⧸ IsLocalRing.maximalIdeal 𝒪[K] ^ n) :=
    Ideal.map mk (IsLocalRing.maximalIdeal 𝒪[K] ^ k)
  let f : (𝒪[K] ⧸ IsLocalRing.maximalIdeal 𝒪[K] ^ n) →+*
      (𝒪[K] ⧸ IsLocalRing.maximalIdeal 𝒪[K] ^ k) :=
    Ideal.Quotient.factor (Ideal.pow_le_pow_right hkn)
  have hker : RingHom.ker f = Ikn := by
    ext x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [RingHom.mem_ker]
    change Ideal.Quotient.mk (IsLocalRing.maximalIdeal 𝒪[K] ^ k) a = 0 ↔ _
    rw [Ideal.Quotient.eq_zero_iff_mem]
    refine ⟨fun ha ↦ Ideal.mem_map_of_mem mk ha, fun ha ↦ ?_⟩
    rw [Ideal.mem_map_iff_of_surjective mk Ideal.Quotient.mk_surjective] at ha
    obtain ⟨y, hy, hyx⟩ := ha
    have hsub : y - a ∈ IsLocalRing.maximalIdeal 𝒪[K] ^ n :=
      Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub, sub_eq_zero]; exact hyx)
    have hmem_k : y - a ∈ IsLocalRing.maximalIdeal 𝒪[K] ^ k :=
      Ideal.pow_le_pow_right hkn hsub
    simpa using (IsLocalRing.maximalIdeal 𝒪[K] ^ k).sub_mem hy hmem_k
  let e : ((𝒪[K] ⧸ IsLocalRing.maximalIdeal 𝒪[K] ^ n) ⧸ Ikn) ≃+*
      (𝒪[K] ⧸ IsLocalRing.maximalIdeal 𝒪[K] ^ k) :=
    (Ideal.quotEquivOfEq hker.symm).trans
      (RingHom.quotientKerEquivOfSurjective (Ideal.Quotient.factor_surjective _))
  have hmul := Ikn.toAddSubgroup.index_mul_card
  have hidx : Ikn.toAddSubgroup.index = Nat.card 𝓀[K] ^ k := by
    rw [AddSubgroup.index_eq_card]
    change Nat.card ((𝒪[K] ⧸ IsLocalRing.maximalIdeal 𝒪[K] ^ n) ⧸ Ikn) = _
    rw [Nat.card_congr e.toEquiv, natCard_quot_pow_eq]
  rw [hidx] at hmul
  have hnk : Nat.card 𝓀[K] ^ k * Nat.card Ikn = Nat.card 𝓀[K] ^ (k + (n - k)) := by
    have hmul' :
        Nat.card 𝓀[K] ^ k * Nat.card Ikn =
          Nat.card (𝒪[K] ⧸ IsLocalRing.maximalIdeal 𝒪[K] ^ n) := hmul
    rw [natCard_quot_pow_eq] at hmul'
    rw [hmul']
    congr 2
    omega
  rw [pow_add] at hnk
  have hcard_eq : Nat.card Ikn =
      Nat.card {x : 𝒪[K] ⧸ IsLocalRing.maximalIdeal 𝒪[K] ^ n |
        ∃ y ∈ IsLocalRing.maximalIdeal 𝒪[K] ^ k, mk y = x} := by
    have hset_eq : (Ikn : Set (𝒪[K] ⧸ IsLocalRing.maximalIdeal 𝒪[K] ^ n)) =
        {x : 𝒪[K] ⧸ IsLocalRing.maximalIdeal 𝒪[K] ^ n |
          ∃ y ∈ IsLocalRing.maximalIdeal 𝒪[K] ^ k, mk y = x} := by
      ext x
      change x ∈ Ikn ↔ _
      rw [Ideal.mem_map_iff_of_surjective mk Ideal.Quotient.mk_surjective]; rfl
    exact congrArg (fun s : Set _ ↦ Nat.card s) hset_eq
  rw [← hcard_eq]
  exact Nat.eq_of_mul_eq_mul_left (pow_pos Nat.card_pos k) hnk

/-- Exact measure of the zero locus `{a : Fin 2 → 𝒪[K] | a 0 * a 1 + r = 0}` for `r ≠ 0` over
`𝒪[K]`: it equals `0`. -/
theorem localRingProdMeasure_real_mul_add_eq_zero {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {r : 𝒪[K]} (hr : r ≠ 0) :
    (localRingProdMeasure K 2).real {a : Fin 2 → 𝒪[K] | a 0 * a 1 + r = 0} = 0 := by
  let _ : MeasurableSpace 𝒪[K] := borel 𝒪[K]
  have _ := localRingProdMeasure_isProbabilityMeasure K 2
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  obtain ⟨α, s, hrs⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hr hπ
  have hr_val : IsDiscreteValuationRing.addVal 𝒪[K] r = α :=
    IsDiscreteValuationRing.addVal_def r s hπ α hrs
  set q : ℕ := Nat.card 𝓀[K]
  have hq_gt : 1 < q := Finite.one_lt_card
  set S : Set (Fin 2 → 𝒪[K]) := {a | a 0 * a 1 + r = 0}
  have hle (n : ℕ) (hn : α < n) :
      (localRingProdMeasure K 2).real S ≤ ((α + 1 : ℕ) : ℝ) * (q : ℝ)⁻¹ ^ n := by
    let In := IsLocalRing.maximalIdeal 𝒪[K] ^ n
    let Q := 𝒪[K] ⧸ In
    let _ : Fintype Q := fintypeQuotPow K n
    let mk : 𝒪[K] →+* Q := Ideal.Quotient.mk In
    let P (b : Fin 2 → Q) : Prop := b 0 * b 1 + mk r = 0
    have hsub : S ⊆ {a : Fin 2 → 𝒪[K] | P (fun i ↦ mk (a i))} := by
      intro a ha
      have h0 : a 0 * a 1 + r = 0 := ha
      have hm := congrArg mk h0
      simpa [P, map_add, map_mul, map_zero] using hm
    have hmeas_le :
        (localRingProdMeasure K 2).real S ≤
          (Nat.card {b : Fin 2 → Q | P b} : ℝ) / (q : ℝ) ^ (2 * n) := by
      calc (localRingProdMeasure K 2).real S
          ≤ (localRingProdMeasure K 2).real {a : Fin 2 → 𝒪[K] | (fun i ↦ mk (a i)) ∈ {b | P b}} :=
            measureReal_mono hsub
        _ = (Nat.card {b : Fin 2 → Q | P b} : ℝ) / (q : ℝ) ^ (2 * n) :=
            localRingProdMeasure_real_preimage_quotient K 2 n {b | P b}
    have hcard_S : Nat.card {b : Fin 2 → Q | P b} ≤ (α + 1) * q ^ n := by
      classical
      rw [Nat.card_eq_fintype_card]
      have hfilt : Fintype.card {b : Fin 2 → Q | P b} = (Finset.univ.filter P).card := by
        rw [← Fintype.card_coe]
        exact Fintype.card_congr
          ⟨fun b ↦ ⟨b.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩⟩,
           fun b ↦ ⟨b.1, (Finset.mem_filter.mp b.2).2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
      rw [hfilt, card_filter_finTwo (fun x y : Q ↦ x * y + mk r = 0)]
      let coset (e : ℕ) : Finset Q :=
        Finset.univ.filter fun y : Q ↦ ∃ z ∈ IsLocalRing.maximalIdeal 𝒪[K] ^ (n - e), mk z = y
      have hcoset_card (e : ℕ) (he : e ≤ n) : (coset e).card = q ^ e := by
        have hc := card_idealPow_image_quot (K := K) (k := n - e) (n := n) (Nat.sub_le n e)
        have hnn : n - (n - e) = e := Nat.sub_sub_self he
        rw [hnn] at hc
        rw [← hc, Nat.card_eq_fintype_card, ← Fintype.card_coe]
        exact Fintype.card_congr
          ⟨fun y ↦ ⟨y.1, (Finset.mem_filter.mp y.2).2⟩,
           fun y ↦ ⟨y.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩⟩,
           fun _ ↦ rfl, fun _ ↦ rfl⟩
      have hx_le (x : Q) :
          (Finset.univ.filter fun y : Q ↦ x * y + mk r = 0).card ≤
            ∑ e ∈ Finset.range (α + 1),
              if ∃ a : 𝒪[K], mk a = x ∧ IsDiscreteValuationRing.addVal 𝒪[K] a = e
              then q ^ e else 0 := by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
        by_cases ha0 : a = 0
        · subst ha0
          have hemp : (Finset.univ.filter fun y : Q ↦ mk 0 * y + mk r = 0) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro y _ hy
            rw [map_zero, zero_mul, zero_add, Ideal.Quotient.eq_zero_iff_mem,
              TauCeti.IsDiscreteValuationRing.mem_maximalIdeal_pow_iff_le_addVal, hr_val] at hy
            have hle_n : n ≤ α := by exact_mod_cast hy
            omega
          rw [hemp, Finset.card_empty]; exact Nat.zero_le _
        · obtain ⟨e, u, hau⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha0 hπ
          have hva : IsDiscreteValuationRing.addVal 𝒪[K] a = e :=
            IsDiscreteValuationRing.addVal_def a u hπ e hau
          by_cases he : e ≤ α
          · have hmem : e ∈ Finset.range (α + 1) := Finset.mem_range.mpr (by omega)
            have hcard_y : (Finset.univ.filter fun y : Q ↦ mk a * y + mk r = 0).card ≤ q ^ e := by
              rcases (Finset.univ.filter fun y : Q ↦ mk a * y + mk r = 0).eq_empty_or_nonempty with
                  hemp | ⟨y₀, hy₀⟩
              · rw [hemp, Finset.card_empty]; exact Nat.zero_le _
              · have hy₀' : mk a * y₀ + mk r = 0 := (Finset.mem_filter.mp hy₀).2
                rw [← hcoset_card e (by omega)]
                refine Finset.card_le_card_of_injOn (fun y ↦ y - y₀) ?_ ?_
                · intro y hy
                  have hy' : mk a * y + mk r = 0 := (Finset.mem_filter.mp hy).2
                  have hmul0 : mk a * (y - y₀) = 0 := by linear_combination hy' - hy₀'
                  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (y - y₀)
                  have hmem_n : a * b ∈ In := by
                    rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, hb]
                    exact hmul0
                  rw [show In = IsLocalRing.maximalIdeal 𝒪[K] ^ n from rfl,
                    hπ.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton,
                    hau, mul_assoc] at hmem_n
                  have hpow_n : π ^ n ∣ π ^ e * b := (Units.dvd_mul_left).mp hmem_n
                  have hne : n = e + (n - e) := by omega
                  rw [hne, pow_add, mul_dvd_mul_iff_left (pow_ne_zero e hπ.ne_zero)] at hpow_n
                  refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, b, ?_, hb⟩)
                  rwa [hπ.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
                · intro y₁ _ y₂ _ h12
                  exact sub_left_inj.mp h12
            let term (e' : ℕ) : ℕ :=
              if ∃ a' : 𝒪[K], mk a' = mk a ∧ IsDiscreteValuationRing.addVal 𝒪[K] a' = e'
              then q ^ e' else 0
            have hterm_e : term e = q ^ e := ite_eq_left_iff.mpr fun h ↦ absurd ⟨a, rfl, hva⟩ h
            calc (Finset.univ.filter fun y : Q ↦ mk a * y + mk r = 0).card
                ≤ q ^ e := hcard_y
              _ = term e := hterm_e.symm
              _ ≤ ∑ e' ∈ Finset.range (α + 1), term e' :=
                  Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hmem
          · have hemp : (Finset.univ.filter fun y : Q ↦ mk a * y + mk r = 0) = ∅ := by
              rw [Finset.filter_eq_empty_iff]
              intro y _ hy
              obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
              rw [← map_mul, ← map_add, Ideal.Quotient.eq_zero_iff_mem,
                TauCeti.IsDiscreteValuationRing.mem_maximalIdeal_pow_iff_le_addVal] at hy
              have hdv : π ^ (α + 1) ∣ a * b := by
                rw [hau, mul_assoc]
                exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (pow_dvd_pow π (by omega)) b) _
              have hmem_ab : a * b ∈ IsLocalRing.maximalIdeal 𝒪[K] ^ (α + 1) := by
                rwa [hπ.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
              have hmem_r : a * b + r ∈ IsLocalRing.maximalIdeal 𝒪[K] ^ (α + 1) :=
                (TauCeti.IsDiscreteValuationRing.mem_maximalIdeal_pow_iff_le_addVal).mpr
                  (le_trans (by exact_mod_cast hn) hy)
              have hr_mem : r ∈ IsLocalRing.maximalIdeal 𝒪[K] ^ (α + 1) := by
                simpa using (IsLocalRing.maximalIdeal 𝒪[K] ^ (α + 1)).sub_mem hmem_r hmem_ab
              rw [TauCeti.IsDiscreteValuationRing.mem_maximalIdeal_pow_iff_le_addVal,
                hr_val] at hr_mem
              have hle_a : α + 1 ≤ α := by exact_mod_cast hr_mem
              omega
            rw [hemp, Finset.card_empty]; exact Nat.zero_le _
      have he_le (e : ℕ) (he : e ≤ α) :
          (Finset.univ.filter fun x : Q ↦
            ∃ a : 𝒪[K], mk a = x ∧ IsDiscreteValuationRing.addVal 𝒪[K] a = e).card ≤
              q ^ (n - e) := by
        rw [← hcoset_card (n - e) (Nat.sub_le n e)]
        refine Finset.card_le_card fun x hx ↦ ?_
        obtain ⟨a, hax, hva⟩ := (Finset.mem_filter.mp hx).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, ?_, hax⟩
        rw [TauCeti.IsDiscreteValuationRing.mem_maximalIdeal_pow_iff_le_addVal, hva,
          Nat.sub_sub_self (by omega)]
      calc ∑ x : Q, (Finset.univ.filter fun y : Q ↦ x * y + mk r = 0).card
          ≤ ∑ x : Q, ∑ e ∈ Finset.range (α + 1),
              (if ∃ a : 𝒪[K], mk a = x ∧ IsDiscreteValuationRing.addVal 𝒪[K] a = e
              then q ^ e else 0) := Finset.sum_le_sum fun x _ ↦ hx_le x
        _ = ∑ e ∈ Finset.range (α + 1), ∑ x : Q,
              (if ∃ a : 𝒪[K], mk a = x ∧ IsDiscreteValuationRing.addVal 𝒪[K] a = e
              then q ^ e else 0) := Finset.sum_comm
        _ = ∑ e ∈ Finset.range (α + 1),
              (Finset.univ.filter fun x : Q ↦
                ∃ a : 𝒪[K], mk a = x ∧ IsDiscreteValuationRing.addVal 𝒪[K] a = e).card * q ^ e := by
            congr 1; ext e
            simp only [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
              nsmul_eq_mul]
            rfl
        _ ≤ ∑ e ∈ Finset.range (α + 1), q ^ (n - e) * q ^ e := by
            refine Finset.sum_le_sum fun e he' ↦ ?_
            exact Nat.mul_le_mul_right _ (he_le e (Nat.lt_succ_iff.mp (Finset.mem_range.mp he')))
        _ = ∑ _ ∈ Finset.range (α + 1), q ^ n := by
            refine Finset.sum_congr rfl fun e he' ↦ ?_
            rw [← pow_add, Nat.sub_add_cancel (by have := Finset.mem_range.mp he'; omega)]
        _ = (α + 1) * q ^ n := by simp
    calc (localRingProdMeasure K 2).real S
        ≤ (Nat.card {b : Fin 2 → Q | P b} : ℝ) / (q : ℝ) ^ (2 * n) := hmeas_le
      _ ≤ (((α + 1) * q ^ n : ℕ) : ℝ) / (q : ℝ) ^ (2 * n) := by gcongr
      _ = ((α + 1 : ℕ) : ℝ) * (q : ℝ)⁻¹ ^ n := by
          have h2n : (q : ℝ) ^ (2 * n) = (q : ℝ) ^ n * (q : ℝ) ^ n := by rw [← pow_add]; ring_nf
          have hq_ne : (q : ℝ) ^ n ≠ 0 := pow_ne_zero n (by exact_mod_cast Nat.card_pos.ne')
          rw [Nat.cast_mul, Nat.cast_pow, h2n, inv_pow, div_eq_mul_inv, mul_inv]
          field_simp [hq_ne]
  refine le_antisymm ?_ measureReal_nonneg
  have hq_gt_real : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hq_gt
  have hlim : Filter.Tendsto (fun n : ℕ ↦ ((α + 1 : ℕ) : ℝ) * (q : ℝ)⁻¹ ^ n)
      Filter.atTop (nhds 0) := by
    have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      (inv_lt_one_of_one_lt₀ hq_gt_real)
    simpa using h0.const_mul ((α + 1 : ℕ) : ℝ)
  refine le_of_tendsto_of_tendsto tendsto_const_nhds hlim ?_
  filter_upwards [Filter.eventually_ge_atTop (α + 1)] with n hn
  exact hle n (by omega)

/-- Even-valuation stratum $B_{2k}(r) = \{(a, b) \in \mathcal{O}_K^2 : ab + r \ne 0,\,
v_\pi(ab + r) = 2k,\, ab + r \in \square(\mathcal{O}_K)\}$ for `D(r)` pairs over $\mathcal{O}_K$. -/
def pairValStratumLocalRing (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (r : 𝒪[K]) (k : ℕ) : Set (Fin 2 → 𝒪[K]) :=
  {a | a 0 * a 1 + r ≠ 0 ∧
    IsDiscreteValuationRing.addVal 𝒪[K] (a 0 * a 1 + r) = (2 * k : ℕ) ∧
    IsSquare (a 0 * a 1 + r)}

/-- Unfolding equation for `pairValStratumLocalRing`. -/
theorem pairValStratumLocalRing_def (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (r : 𝒪[K]) (k : ℕ) :
    pairValStratumLocalRing K r k =
      {a | a 0 * a 1 + r ≠ 0 ∧
        IsDiscreteValuationRing.addVal 𝒪[K] (a 0 * a 1 + r) = (2 * k : ℕ) ∧
        IsSquare (a 0 * a 1 + r)} := by rfl

/-- Membership characterization for `pairValStratumLocalRing`. -/
@[simp, grind =]
theorem mem_pairValStratumLocalRing {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] {r : 𝒪[K]} {k : ℕ} {a : Fin 2 → 𝒪[K]} :
    a ∈ pairValStratumLocalRing K r k ↔
      a 0 * a 1 + r ≠ 0 ∧
        IsDiscreteValuationRing.addVal 𝒪[K] (a 0 * a 1 + r) = (2 * k : ℕ) ∧
        IsSquare (a 0 * a 1 + r) := Iff.rfl

/-- Even-valuation stratum $B_{2k}(r) = \{(a, b) \in \mathbb{Z}_p^2 : ab + r \ne 0,\,
v_p(ab + r) = 2k,\, ab + r \in \square(\mathbb{Z}_p)\}$ for `D(r)` pairs over $\mathbb{Z}_p$. -/
def pairValStratumPadic (p : ℕ) [Fact p.Prime] (r : ℤ_[p]) (k : ℕ) : Set (Fin 2 → ℤ_[p]) :=
  {a | a 0 * a 1 + r ≠ 0 ∧ (a 0 * a 1 + r).valuation = 2 * k ∧ IsSquare (a 0 * a 1 + r)}

/-- Unfolding equation for `pairValStratumPadic`. -/
theorem pairValStratumPadic_def (p : ℕ) [Fact p.Prime] (r : ℤ_[p]) (k : ℕ) :
    pairValStratumPadic p r k =
      {a | a 0 * a 1 + r ≠ 0 ∧ (a 0 * a 1 + r).valuation = 2 * k ∧
        IsSquare (a 0 * a 1 + r)} := by rfl

/-- Membership characterization for `pairValStratumPadic`. -/
@[simp, grind =]
theorem mem_pairValStratumPadic {p : ℕ} [Fact p.Prime] {r : ℤ_[p]} {k : ℕ}
    {a : Fin 2 → ℤ_[p]} :
    a ∈ pairValStratumPadic p r k ↔
      a 0 * a 1 + r ≠ 0 ∧ (a 0 * a 1 + r).valuation = 2 * k ∧
        IsSquare (a 0 * a 1 + r) := Iff.rfl

/-- Exact pair-count in `𝒪[K] ⧸ 𝓂[K] ^ n` for `x * y = w` when `w` has exact layer `e < n`
or `w = 0`. -/
private theorem card_mul_eq_in_quot_cases {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {π : 𝒪[K]} (hπ : Irreducible π)
    (n : ℕ) (hn : 1 ≤ n) (w : 𝒪[K] ⧸ IsLocalRing.maximalIdeal 𝒪[K] ^ n) :
    (w = 0 → Nat.card {b : Fin 2 → 𝒪[K] ⧸ IsLocalRing.maximalIdeal 𝒪[K] ^ n //
        b 0 * b 1 = w} =
      (n * (Nat.card 𝓀[K] - 1) + Nat.card 𝓀[K]) * Nat.card 𝓀[K] ^ (n - 1)) ∧
    (∀ (a : 𝒪[K]) (ew : ℕ),
      Ideal.Quotient.mk (IsLocalRing.maximalIdeal 𝒪[K] ^ n) a = w →
      w ≠ 0 → IsDiscreteValuationRing.addVal 𝒪[K] a = ew →
      Nat.card {b : Fin 2 → 𝒪[K] ⧸ IsLocalRing.maximalIdeal 𝒪[K] ^ n //
        b 0 * b 1 = w} =
      (ew + 1) * (Nat.card 𝓀[K] - 1) * Nat.card 𝓀[K] ^ (n - 1)) := by
  classical
  let In := IsLocalRing.maximalIdeal 𝒪[K] ^ n
  let Q := 𝒪[K] ⧸ In
  let _ : Fintype Q := fintypeQuotPow K n
  let mk : 𝒪[K] →+* Q := Ideal.Quotient.mk In
  set q : ℕ := Nat.card 𝓀[K]
  have hq_pos : 0 < q := Nat.card_pos
  let layer (e : ℕ) : Finset Q :=
    Finset.univ.filter fun x : Q ↦
      (∃ y ∈ IsLocalRing.maximalIdeal 𝒪[K] ^ e, mk y = x) ∧
        ¬ (∃ y ∈ IsLocalRing.maximalIdeal 𝒪[K] ^ (e + 1), mk y = x)
  let coset (k : ℕ) : Finset Q :=
    Finset.univ.filter fun x : Q ↦ ∃ y ∈ IsLocalRing.maximalIdeal 𝒪[K] ^ k, mk y = x
  have hcoset_card {k : ℕ} (hk : k ≤ n) : (coset k).card = q ^ (n - k) := by
    have hc := card_idealPow_image_quot (K := K) hk
    rw [← hc, Nat.card_eq_fintype_card, ← Fintype.card_coe]
    exact Fintype.card_congr
      ⟨fun x ↦ ⟨x.1, (Finset.mem_filter.mp x.2).2⟩,
       fun x ↦ ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩,
       fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hlayer_card {e : ℕ} (he : e < n) : (layer e).card = (q - 1) * q ^ (n - 1 - e) := by
    have hsub : coset (e + 1) ⊆ coset e := by
      intro x hx
      obtain ⟨y, hy, hyx⟩ := (Finset.mem_filter.mp hx).2
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, y, Ideal.pow_le_pow_right (by omega) hy, hyx⟩
    have hdiff : layer e = coset e \ coset (e + 1) := by
      ext x; simp [layer, coset, Finset.mem_sdiff]
    have hsub_eq : n - (e + 1) = n - 1 - e := by omega
    have hadd_eq : n - e = (n - 1 - e) + 1 := by omega
    rw [hdiff, Finset.card_sdiff_of_subset hsub, hcoset_card (by omega), hcoset_card (by omega),
      hsub_eq, hadd_eq, pow_succ]
    calc q ^ (n - 1 - e) * q - q ^ (n - 1 - e)
        = q ^ (n - 1 - e) * q - q ^ (n - 1 - e) * 1 := by rw [mul_one]
      _ = q ^ (n - 1 - e) * (q - 1) := (Nat.mul_sub_left_distrib _ _ _).symm
      _ = (q - 1) * q ^ (n - 1 - e) := Nat.mul_comm _ _
  have hmem_layer {x : Q} {a : 𝒪[K]} (ha0 : a ≠ 0) (hax : mk a = x) {e : ℕ}
      (he : e < n) (hval : IsDiscreteValuationRing.addVal 𝒪[K] a = e) : x ∈ layer e := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ⟨a, (TauCeti.IsDiscreteValuationRing.mem_maximalIdeal_pow_iff_le_addVal).mpr
        (by rw [hval]), hax⟩, ?_⟩
    rintro ⟨y, hy, hyx⟩
    have hsub_mem : a - y ∈ In :=
      Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub, hax, hyx, sub_self])
    have hy_mem : y ∈ IsLocalRing.maximalIdeal 𝒪[K] ^ (e + 1) := hy
    have hsub_le : a - y ∈ IsLocalRing.maximalIdeal 𝒪[K] ^ (e + 1) :=
      Ideal.pow_le_pow_right (by omega) hsub_mem
    have ha_mem : a ∈ IsLocalRing.maximalIdeal 𝒪[K] ^ (e + 1) := by
      simpa using (IsLocalRing.maximalIdeal 𝒪[K] ^ (e + 1)).add_mem hsub_le hy_mem
    rw [TauCeti.IsDiscreteValuationRing.mem_maximalIdeal_pow_iff_le_addVal, hval] at ha_mem
    have hlt : e + 1 ≤ e := by exact_mod_cast ha_mem
    omega
  have hlayer_zero_or {x : Q} (hx : x ≠ 0) : ∃ e < n, x ∈ layer e := by
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective x
    have ha0 : a ≠ 0 := fun h0 ↦ hx (by rw [← ha, h0, map_zero])
    obtain ⟨e, u, hau⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha0 hπ
    have hval : IsDiscreteValuationRing.addVal 𝒪[K] a = e :=
      IsDiscreteValuationRing.addVal_def a u hπ e hau
    have he_lt : e < n := by
      by_contra hge
      have ha_mem : a ∈ In :=
        (TauCeti.IsDiscreteValuationRing.mem_maximalIdeal_pow_iff_le_addVal).mpr
          (by rw [hval]; exact_mod_cast (by omega : n ≤ e))
      exact hx (by rw [← ha, Ideal.Quotient.eq_zero_iff_mem]; exact ha_mem)
    exact ⟨e, he_lt, hmem_layer ha0 ha he_lt hval⟩
  have hlayer_disj : Set.PairwiseDisjoint (Finset.range n : Set ℕ) layer := by
    intro i hi j hj hij
    change Disjoint (layer i) (layer j)
    rcases Nat.lt_or_gt_of_ne hij with hlt | hlt
    · rw [Finset.disjoint_left]
      intro x hxi hxj
      have h1 := (Finset.mem_filter.mp hxi).2.2
      obtain ⟨y, hy, hyx⟩ := (Finset.mem_filter.mp hxj).2.1
      exact h1 ⟨y, Ideal.pow_le_pow_right (by omega) hy, hyx⟩
    · rw [Finset.disjoint_left]
      intro x hxi hxj
      have h1 := (Finset.mem_filter.mp hxj).2.2
      obtain ⟨y, hy, hyx⟩ := (Finset.mem_filter.mp hxi).2.1
      exact h1 ⟨y, Ideal.pow_le_pow_right (by omega) hy, hyx⟩
  have hfiber_layer {e : ℕ} (he : e < n) {x : Q} (hx : x ∈ layer e) {z : Q}
      (hz : ∃ y : Q, x * y = z) :
      (Finset.univ.filter fun y : Q ↦ x * y = z).card = q ^ e := by
    obtain ⟨y₀, hy₀⟩ := hz
    obtain ⟨a, ha_mem, hax⟩ := (Finset.mem_filter.mp hx).2.1
    have hnot : ¬ (∃ y ∈ IsLocalRing.maximalIdeal 𝒪[K] ^ (e + 1), mk y = x) :=
      (Finset.mem_filter.mp hx).2.2
    have ha0 : a ≠ 0 := fun h0 ↦ hnot ⟨0, zero_mem _, by rw [map_zero, ← hax, h0, map_zero]⟩
    obtain ⟨e', u, hau⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha0 hπ
    have hval : IsDiscreteValuationRing.addVal 𝒪[K] a = e' :=
      IsDiscreteValuationRing.addVal_def a u hπ e' hau
    have he'_ge : e ≤ e' := by
      rw [TauCeti.IsDiscreteValuationRing.mem_maximalIdeal_pow_iff_le_addVal, hval] at ha_mem
      exact_mod_cast ha_mem
    have he'_lt : e' < e + 1 := by
      by_contra hge
      exact hnot ⟨a, (TauCeti.IsDiscreteValuationRing.mem_maximalIdeal_pow_iff_le_addVal).mpr
        (by rw [hval]; exact_mod_cast (by omega : e + 1 ≤ e')), hax⟩
    have hee' : e' = e := by omega
    rw [hee'] at hau hval
    have hcard_coset : (coset (n - e)).card = q ^ e := by
      rw [hcoset_card (Nat.sub_le n e), Nat.sub_sub_self (by omega)]
    rw [← hcard_coset]
    refine Finset.card_bij (fun y _ ↦ y - y₀) ?_ (fun y₁ _ y₂ _ h12 ↦ sub_left_inj.mp h12) ?_
    · intro y hy
      have hy' : x * y = z := (Finset.mem_filter.mp hy).2
      have hmul0 : x * (y - y₀) = 0 := by linear_combination hy' - hy₀
      obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (y - y₀)
      have hmem_n : a * b ∈ In := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, hax, hb]; exact hmul0
      rw [show In = IsLocalRing.maximalIdeal 𝒪[K] ^ n from rfl, hπ.maximalIdeal_eq,
        Ideal.span_singleton_pow, Ideal.mem_span_singleton, hau, mul_assoc] at hmem_n
      have hpow_n : π ^ n ∣ π ^ e * b := Units.dvd_mul_left.mp hmem_n
      rw [show n = e + (n - e) by omega, pow_add,
        mul_dvd_mul_iff_left (pow_ne_zero e hπ.ne_zero)] at hpow_n
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, b, ?_, hb⟩
      rwa [hπ.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    · intro d hd
      obtain ⟨b, hb, hbd⟩ := (Finset.mem_filter.mp hd).2
      refine ⟨y₀ + d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by ring⟩
      have hmul0 : x * d = 0 := by
        rw [← hax, ← hbd, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
        have hmem_a : a ∈ IsLocalRing.maximalIdeal 𝒪[K] ^ e :=
          (TauCeti.IsDiscreteValuationRing.mem_maximalIdeal_pow_iff_le_addVal).mpr (by rw [hval])
        have hmul_mem := Ideal.mul_mem_mul hmem_a hb
        rwa [← pow_add, Nat.add_sub_cancel' (by omega)] at hmul_mem
      linear_combination hy₀ + hmul0
  have huniv_eq : (Finset.univ : Finset Q) = insert 0 ((Finset.range n).biUnion layer) := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_range,
      true_iff]
    rcases eq_or_ne x 0 with rfl | hx
    · left; rfl
    · right; exact hlayer_zero_or hx
  have hzero_notMem : (0 : Q) ∉ (Finset.range n).biUnion layer := by
    simp only [Finset.mem_biUnion, Finset.mem_range, not_exists, not_and]
    intro e _ hx
    exact (Finset.mem_filter.mp hx).2.2 ⟨0, zero_mem _, map_zero _⟩
  refine ⟨fun hw0 ↦ ?_, fun a ew haw hw0 hval_a ↦ ?_⟩
  · subst hw0
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype,
      card_filter_finTwo (fun x y : Q ↦ x * y = 0)]
    have hx0 : (Finset.univ.filter fun y : Q ↦ (0 : Q) * y = 0).card = q ^ n := by
      have hfilt : (Finset.univ.filter fun y : Q ↦ (0 : Q) * y = 0) = Finset.univ := by
        ext y; simp
      rw [hfilt, Finset.card_univ, ← Nat.card_eq_fintype_card, natCard_quot_pow_eq]
    have hlayer_sum (e : ℕ) (he : e ∈ Finset.range n) :
        ∑ x ∈ layer e, (Finset.univ.filter fun y : Q ↦ x * y = 0).card =
          (q - 1) * q ^ (n - 1) := by
      have he_lt : e < n := Finset.mem_range.mp he
      have hterm : ∀ x ∈ layer e,
          (Finset.univ.filter fun y : Q ↦ x * y = 0).card = q ^ e := fun x hx ↦
        hfiber_layer he_lt hx ⟨0, mul_zero x⟩
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, hlayer_card he_lt,
        mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega)]
    have hsum_univ :
        ∑ x : Q, (Finset.univ.filter fun y : Q ↦ x * y = 0).card =
          ∑ x ∈ insert 0 ((Finset.range n).biUnion layer),
            (Finset.univ.filter fun y : Q ↦ x * y = 0).card :=
      Finset.sum_congr huniv_eq fun _ _ ↦ rfl
    rw [hsum_univ, Finset.sum_insert hzero_notMem, hx0, Finset.sum_biUnion hlayer_disj]
    rw [Finset.sum_congr rfl hlayer_sum, Finset.sum_const, Finset.card_range, smul_eq_mul]
    rw [show q ^ n = q * q ^ (n - 1) by rw [← pow_succ', Nat.sub_add_cancel hn]]
    ring
  · change Nat.card {b : Fin 2 → Q // b 0 * b 1 = w} = _
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype,
      card_filter_finTwo (fun x y : Q ↦ x * y = w)]
    have ha0 : a ≠ 0 := fun h0 ↦ hw0 (by rw [← haw, h0, map_zero])
    obtain ⟨ew', uw, hau⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha0 hπ
    have hval_a' : IsDiscreteValuationRing.addVal 𝒪[K] a = ew' :=
      IsDiscreteValuationRing.addVal_def a uw hπ ew' hau
    have hew_eq : ew' = ew := Nat.cast_injective (hval_a'.symm.trans hval_a)
    rw [hew_eq] at hau hval_a'
    have hew_lt : ew < n := by
      by_contra hge
      have ha_mem : a ∈ In :=
        (TauCeti.IsDiscreteValuationRing.mem_maximalIdeal_pow_iff_le_addVal).mpr
          (by rw [hval_a]; exact_mod_cast (by omega : n ≤ ew))
      exact hw0 (by rw [← haw, Ideal.Quotient.eq_zero_iff_mem]; exact ha_mem)
    have hx_empty_of_gt {e : ℕ} (he : ew < e) {x : Q} (hx : x ∈ layer e) :
        (Finset.univ.filter fun y : Q ↦ x * y = w).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro y _ hxy
      obtain ⟨ax, hax_mem, hax⟩ := (Finset.mem_filter.mp hx).2.1
      obtain ⟨by_, rfl⟩ := Ideal.Quotient.mk_surjective y
      have hax_mem' : ax ∈ IsLocalRing.maximalIdeal 𝒪[K] ^ (ew + 1) :=
        Ideal.pow_le_pow_right (by omega) hax_mem
      have hmul_mem : ax * by_ ∈ IsLocalRing.maximalIdeal 𝒪[K] ^ (ew + 1) :=
        Ideal.mul_mem_right by_ _ hax_mem'
      have hsub_mem : a - ax * by_ ∈ In :=
        Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub, map_mul, haw, hax, hxy, sub_self])
      have hsub_le : a - ax * by_ ∈ IsLocalRing.maximalIdeal 𝒪[K] ^ (ew + 1) :=
        Ideal.pow_le_pow_right (by omega) hsub_mem
      have ha_mem : a ∈ IsLocalRing.maximalIdeal 𝒪[K] ^ (ew + 1) := by
        simpa using (IsLocalRing.maximalIdeal 𝒪[K] ^ (ew + 1)).add_mem hsub_le hmul_mem
      rw [TauCeti.IsDiscreteValuationRing.mem_maximalIdeal_pow_iff_le_addVal, hval_a] at ha_mem
      have hle : ew + 1 ≤ ew := by exact_mod_cast ha_mem
      omega
    have hx_sol_of_le {e : ℕ} (he : e ≤ ew) {x : Q} (hx : x ∈ layer e) :
        ∃ y : Q, x * y = w := by
      obtain ⟨ax, hax_mem, hax⟩ := (Finset.mem_filter.mp hx).2.1
      have hnot := (Finset.mem_filter.mp hx).2.2
      have hax0 : ax ≠ 0 := fun h0 ↦ hnot ⟨0, zero_mem _, by rw [map_zero, ← hax, h0, map_zero]⟩
      obtain ⟨ex, ux, hax_eq⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hax0 hπ
      have hvx : IsDiscreteValuationRing.addVal 𝒪[K] ax = ex :=
        IsDiscreteValuationRing.addVal_def ax ux hπ ex hax_eq
      have hex_ge : e ≤ ex := by
        rw [TauCeti.IsDiscreteValuationRing.mem_maximalIdeal_pow_iff_le_addVal, hvx] at hax_mem
        exact_mod_cast hax_mem
      have hex_lt : ex < e + 1 := by
        by_contra hge
        exact hnot ⟨ax, (TauCeti.IsDiscreteValuationRing.mem_maximalIdeal_pow_iff_le_addVal).mpr
          (by rw [hvx]; exact_mod_cast (by omega : e + 1 ≤ ex)), hax⟩
      have hex_eq : ex = e := by omega
      rw [hex_eq] at hax_eq
      refine ⟨mk (((ux⁻¹ * uw : 𝒪[K]ˣ) : 𝒪[K]) * π ^ (ew - e)), ?_⟩
      rw [← hax, ← haw, ← map_mul]
      congr 1
      calc ax * (((ux⁻¹ * uw : 𝒪[K]ˣ) : 𝒪[K]) * π ^ (ew - e))
          = ((ux : 𝒪[K]) * π ^ e) * ((ux⁻¹ : 𝒪[K]ˣ) * (uw : 𝒪[K]) * π ^ (ew - e)) := by
              rw [hax_eq]; push_cast; ring
        _ = (uw : 𝒪[K]) * (π ^ e * π ^ (ew - e)) := by
              rw [show (ux : 𝒪[K]) * π ^ e * ((ux⁻¹ : 𝒪[K]ˣ) * (uw : 𝒪[K]) * π ^ (ew - e))
                  = ((ux : 𝒪[K]) * (ux⁻¹ : 𝒪[K]ˣ)) * (uw : 𝒪[K]) * (π ^ e * π ^ (ew - e)) by
                    ring]
              simp
        _ = a := by rw [← pow_add, Nat.add_sub_cancel' he, hau]
    have hx0 : (Finset.univ.filter fun y : Q ↦ (0 : Q) * y = w).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro y _ hy; exact hw0 (by simpa using hy.symm)
    have hsum_layer (e : ℕ) (he : e ∈ Finset.range n) :
        ∑ x ∈ layer e, (Finset.univ.filter fun y : Q ↦ x * y = w).card =
          if e ≤ ew then (q - 1) * q ^ (n - 1) else 0 := by
      have he_lt : e < n := Finset.mem_range.mp he
      split_ifs with hle
      · have hterm : ∀ x ∈ layer e,
            (Finset.univ.filter fun y : Q ↦ x * y = w).card = q ^ e := fun x hx ↦
          hfiber_layer he_lt hx (hx_sol_of_le hle hx)
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, hlayer_card he_lt,
          mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega)]
      · rw [Finset.sum_eq_zero]
        intro x hx; exact hx_empty_of_gt (by omega) hx
    have hsum_univ :
        ∑ x : Q, (Finset.univ.filter fun y : Q ↦ x * y = w).card =
          ∑ x ∈ insert 0 ((Finset.range n).biUnion layer),
            (Finset.univ.filter fun y : Q ↦ x * y = w).card :=
      Finset.sum_congr huniv_eq fun _ _ ↦ rfl
    rw [hsum_univ, Finset.sum_insert hzero_notMem, hx0, zero_add,
      Finset.sum_biUnion hlayer_disj, Finset.sum_congr rfl hsum_layer, Finset.sum_ite,
      Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
    have hfilt_card : ((Finset.range n).filter (· ≤ ew)).card = ew + 1 := by
      have hsub : (Finset.range n).filter (· ≤ ew) = Finset.range (ew + 1) := by
        ext e; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [hsub, Finset.card_range]
    rw [hfilt_card]
    ring

/-- Unified exact Haar product measure of `pairValStratumLocalRing K r k` in odd residue
characteristic, writing $r = s \pi^\alpha$ ($s \in \mathcal{O}_K^\times$) and splitting into the
regimes $\alpha < 2k$, $2k < \alpha$, and $\alpha = 2k$ ($\chi(s) = \pm 1$). -/
theorem localRingProdMeasure_pairValStratum {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (hchar : ringChar 𝓀[K] ≠ 2)
    {π : 𝒪[K]} (hπ : Irreducible π) {r : 𝒪[K]} {α : ℕ} {s : 𝒪[K]ˣ}
    (hrs : r = (s : 𝒪[K]) * π ^ α) (k : ℕ) :
    (localRingProdMeasure K 2).real (pairValStratumLocalRing K r k) =
      if α < 2 * k then
        ((α + 1 : ℕ) : ℝ) * ((Nat.card 𝓀[K] : ℝ) - 1) ^ 2 /
          (2 * (Nat.card 𝓀[K] : ℝ) ^ (2 * k + 2))
      else if 2 * k < α then
        ((2 * k + 1 : ℕ) : ℝ) * ((Nat.card 𝓀[K] : ℝ) - 1) ^ 2 /
          (2 * (Nat.card 𝓀[K] : ℝ) ^ (2 * k + 2))
      else if residueQuadChar K s = 1 then
        ((α : ℝ) * ((Nat.card 𝓀[K] : ℝ) - 1) ^ 2 + (Nat.card 𝓀[K] : ℝ) ^ 2 + 1) /
          (2 * (Nat.card 𝓀[K] : ℝ) ^ (α + 2))
      else
        ((α + 1 : ℕ) : ℝ) * ((Nat.card 𝓀[K] : ℝ) - 1) ^ 2 /
          (2 * (Nat.card 𝓀[K] : ℝ) ^ (α + 2)) := by
  classical
  let n : ℕ := 2 * k + 1
  let In := IsLocalRing.maximalIdeal 𝒪[K] ^ n
  let Q := 𝒪[K] ⧸ In
  let _ : Fintype Q := fintypeQuotPow K n
  let mk : 𝒪[K] →+* Q := Ideal.Quotient.mk In
  let SqSet : Finset Q :=
    Finset.univ.filter fun y : Q ↦
      ∃ u : 𝒪[K], IsLocalRing.residue 𝒪[K] u ≠ 0 ∧
        IsSquare (IsLocalRing.residue 𝒪[K] u) ∧ mk (π ^ (2 * k) * u) = y
  let P (b : Fin 2 → Q) : Prop := b 0 * b 1 + mk r ∈ SqSet
  have hset :
      pairValStratumLocalRing K r k = {a : Fin 2 → 𝒪[K] | (fun i ↦ mk (a i)) ∈ {b | P b}} := by
    ext a
    rw [mem_pairValStratumLocalRing, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
    have hiff := addVal_eq_two_mul_and_isSquare_localRing_iff hchar hπ k (a 0 * a 1 + r)
    constructor
    · rintro ⟨_, hval, hsq⟩
      obtain ⟨u, hune, husq, hmem⟩ := hiff.mp ⟨hval, hsq⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, hune, husq, ?_⟩
      rw [← map_mul, ← map_add]
      exact ((Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr hmem).symm
    · intro hp
      obtain ⟨u, hune, husq, hu_eq⟩ := (Finset.mem_filter.mp hp).2
      have hmem : a 0 * a 1 + r - π ^ (2 * k) * u ∈ In := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_add, map_mul, map_mul]
        exact sub_eq_zero.mpr (by simpa [mk] using hu_eq.symm)
      obtain ⟨hval, hsq⟩ := hiff.mpr ⟨u, hune, husq, hmem⟩
      have hne : a 0 * a 1 + r ≠ 0 := fun h0 ↦ by
        rw [h0, IsDiscreteValuationRing.addVal_zero] at hval
        exact absurd hval.symm WithTop.coe_ne_top
      exact ⟨hne, hval, hsq⟩
  rw [hset, localRingProdMeasure_real_preimage_quotient K 2 n {b | P b}]
  set q : ℕ := Nat.card 𝓀[K]
  have hq_odd : q % 2 = 1 := by
    let _ : Fintype 𝓀[K] := Fintype.ofFinite 𝓀[K]
    rw [show q = Fintype.card 𝓀[K] from Nat.card_eq_fintype_card]
    exact FiniteField.odd_card_of_char_ne_two hchar
  have hsq_card : SqSet.card = (q - 1) / 2 := by
    have hc : Nat.card {c : 𝓀[K] // c ≠ 0 ∧ IsSquare c} = (q - 1) / 2 :=
      card_isSquare_ne_zero_eq hchar
    let _ : Fintype {c : 𝓀[K] // c ≠ 0 ∧ IsSquare c} := Fintype.ofFinite _
    rw [← hc, Nat.card_eq_fintype_card, ← Fintype.card_coe]
    refine Fintype.card_congr ?_
    refine
      { toFun := fun y ↦
          let u := (Finset.mem_filter.mp y.2).2.choose
          ⟨IsLocalRing.residue 𝒪[K] u, (Finset.mem_filter.mp y.2).2.choose_spec.1,
            (Finset.mem_filter.mp y.2).2.choose_spec.2.1⟩
        invFun := fun c ↦
          let u := (IsLocalRing.residue_surjective (R := 𝒪[K]) c.1).choose
          ⟨mk (π ^ (2 * k) * u), Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, by
            have hu := (IsLocalRing.residue_surjective (R := 𝒪[K]) c.1).choose_spec
            exact ⟨hu.symm ▸ c.2.1, hu.symm ▸ c.2.2, rfl⟩⟩⟩
        left_inv := fun y ↦ Subtype.ext ?_
        right_inv := fun c ↦ Subtype.ext ?_ }
    · set u := (Finset.mem_filter.mp y.2).2.choose
      have hu := (Finset.mem_filter.mp y.2).2.choose_spec
      set c := IsLocalRing.residue 𝒪[K] u
      set u' := (IsLocalRing.residue_surjective (R := 𝒪[K]) c).choose
      have hu' : IsLocalRing.residue 𝒪[K] u' = c :=
        (IsLocalRing.residue_surjective (R := 𝒪[K]) c).choose_spec
      have hdiff : u' - u ∈ IsLocalRing.maximalIdeal 𝒪[K] :=
        (IsLocalRing.residue_eq_zero_iff _).mp (by rw [map_sub, hu', sub_self])
      have hmul : π ^ (2 * k) * u' - π ^ (2 * k) * u ∈ In := by
        have hp : π ^ (2 * k) ∈ IsLocalRing.maximalIdeal 𝒪[K] ^ (2 * k) := by
          rw [hπ.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
        have hm := Ideal.mul_mem_mul hp hdiff
        rw [← pow_succ] at hm
        simpa [mul_sub] using hm
      rw [← hu.2.2]
      exact (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr hmul
    · set u := (IsLocalRing.residue_surjective (R := 𝒪[K]) c.1).choose
      have hu : IsLocalRing.residue 𝒪[K] u = c.1 :=
        (IsLocalRing.residue_surjective (R := 𝒪[K]) c.1).choose_spec
      have hex : ∃ u' : 𝒪[K], IsLocalRing.residue 𝒪[K] u' ≠ 0 ∧
          IsSquare (IsLocalRing.residue 𝒪[K] u') ∧
          mk (π ^ (2 * k) * u') = mk (π ^ (2 * k) * u) :=
        ⟨u, hu.symm ▸ c.2.1, hu.symm ▸ c.2.2, rfl⟩
      set u' := hex.choose
      have hu'_eq : mk (π ^ (2 * k) * u') = mk (π ^ (2 * k) * u) := hex.choose_spec.2.2
      have hmem : π ^ (2 * k) * (u' - u) ∈ In := by
        rw [mul_sub, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, hu'_eq, sub_self]
      rw [show In = IsLocalRing.maximalIdeal 𝒪[K] ^ (2 * k + 1) from rfl,
        hπ.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton, pow_succ] at hmem
      have hdvd : π ∣ u' - u := by
        rcases hmem with ⟨z, hz⟩
        exact ⟨z, mul_left_cancel₀ (pow_ne_zero (2 * k) hπ.ne_zero)
          (by linear_combination hz)⟩
      have hres_eq : IsLocalRing.residue 𝒪[K] u' = IsLocalRing.residue 𝒪[K] u := by
        rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, hπ.maximalIdeal_eq,
          Ideal.mem_span_singleton]
        exact hdvd
      exact hres_eq.trans hu
  have hcard_S : Nat.card {b : Fin 2 → Q | P b} =
      ∑ y ∈ SqSet, (Finset.univ.filter fun b : Fin 2 → Q ↦ b 0 * b 1 = y - mk r).card := by
    rw [Nat.card_eq_fintype_card]
    have hfilt : Fintype.card {b : Fin 2 → Q | P b} = (Finset.univ.filter P).card := by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr
        ⟨fun b ↦ ⟨b.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩⟩,
         fun b ↦ ⟨b.1, (Finset.mem_filter.mp b.2).2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    have hfib := Finset.card_eq_sum_card_fiberwise
      (f := fun b : Fin 2 → Q ↦ b 0 * b 1 + mk r) (s := Finset.univ.filter P) (t := SqSet)
      (fun b hb ↦ (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2)
    rw [hfilt, hfib]
    refine Finset.sum_congr rfl fun y hy ↦ congrArg Finset.card ?_
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, P, eq_sub_iff_add_eq]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.symm ▸ hy, h⟩⟩
  have hval_diff {y : Q} (_ : y ∈ SqSet) {e : ℕ} (_ : e < n)
      (hw_ne : y - mk r ≠ 0) (hw_eq : ∃ a : 𝒪[K], mk a = y - mk r ∧
        IsDiscreteValuationRing.addVal 𝒪[K] a = e) :
      (Finset.univ.filter fun b : Fin 2 → Q ↦ b 0 * b 1 = y - mk r).card =
        (e + 1) * (q - 1) * q ^ (2 * k) := by
    obtain ⟨a, ha_eq, ha_val⟩ := hw_eq
    have hc := (card_mul_eq_in_quot_cases hπ n (by omega) (y - mk r)).2 a e ha_eq hw_ne ha_val
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hc
    rw [hc, show n - 1 = 2 * k by omega]
  have hcast_div (M : ℕ) : (M : ℝ) / (q : ℝ) ^ (2 * n) =
      ((2 * M : ℕ) : ℝ) / (2 * (q : ℝ) ^ (2 * n)) := by
    rw [Nat.cast_mul, Nat.cast_ofNat]; ring
  rw [hcard_S]
  split_ifs with hgt hlt hchi
  · -- Case `α < 2 * k`
    have hterm (y : Q) (hy : y ∈ SqSet) :
        (Finset.univ.filter fun b : Fin 2 → Q ↦ b 0 * b 1 = y - mk r).card =
          (α + 1) * (q - 1) * q ^ (2 * k) := by
      obtain ⟨u, hune, _, hu_eq⟩ := (Finset.mem_filter.mp hy).2
      let w0 : 𝒪[K] := π ^ (2 * k) * u - r
      have hw0_eq : mk w0 = y - mk r := by simp [w0, map_sub, hu_eq]
      have hw0_ne0 : w0 ≠ 0 := by
        intro h0
        have heq : r = π ^ (2 * k) * u := by linear_combination -h0
        have hr_mem : r ∈ IsLocalRing.maximalIdeal 𝒪[K] ^ (2 * k) := by
          rw [heq, hπ.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
          exact dvd_mul_right _ _
        have hr_val := IsDiscreteValuationRing.addVal_def r s hπ α hrs
        rw [TauCeti.IsDiscreteValuationRing.mem_maximalIdeal_pow_iff_le_addVal, hr_val] at hr_mem
        have hle : 2 * k ≤ α := by exact_mod_cast hr_mem
        omega
      have hw0_val : IsDiscreteValuationRing.addVal 𝒪[K] w0 = α := by
        have hfac' : w0 = (π ^ (2 * k - α) * u - (s : 𝒪[K])) * π ^ α := by
          calc w0 = π ^ (2 * k) * u - (s : 𝒪[K]) * π ^ α := by simp [w0, hrs]
            _ = π ^ (2 * k - α) * π ^ α * u - (s : 𝒪[K]) * π ^ α := by
                rw [← pow_add, Nat.sub_add_cancel (by omega)]
            _ = (π ^ (2 * k - α) * u - (s : 𝒪[K])) * π ^ α := by ring
        have hunit : IsUnit (π ^ (2 * k - α) * u - (s : 𝒪[K])) := by
          rw [← IsLocalRing.residue_ne_zero_iff_isUnit, map_sub, map_mul, map_pow,
            (hπ.residue_eq_zero_iff_dvd π).mpr dvd_rfl, zero_pow (by omega), zero_mul, zero_sub,
            neg_ne_zero, IsLocalRing.residue_ne_zero_iff_isUnit]
          exact s.isUnit
        exact IsDiscreteValuationRing.addVal_def w0 hunit.unit hπ α hfac'
      have hy_ne : y - mk r ≠ 0 := by
        intro h0
        have hw0_mem : w0 ∈ In := Ideal.Quotient.eq_zero_iff_mem.mp (hw0_eq.trans h0)
        rw [TauCeti.IsDiscreteValuationRing.mem_maximalIdeal_pow_iff_le_addVal, hw0_val] at hw0_mem
        have hle : n ≤ α := by exact_mod_cast hw0_mem
        omega
      exact hval_diff hy (by omega) hy_ne ⟨w0, hw0_eq, hw0_val⟩
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, hsq_card]
    have hq_ne : (q : ℝ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
    have h2_q : (q - 1 : ℕ) = 2 * ((q - 1) / 2) := by omega
    have hcast_eq :
        2 * ((q - 1) / 2 * ((α + 1) * (q - 1) * q ^ (2 * k)) : ℕ) =
          (α + 1) * (q - 1) ^ 2 * q ^ (2 * k) := by
      calc 2 * ((q - 1) / 2 * ((α + 1) * (q - 1) * q ^ (2 * k)))
          = (2 * ((q - 1) / 2)) * ((α + 1) * (q - 1) * q ^ (2 * k)) := by ring
        _ = (q - 1) * ((α + 1) * (q - 1) * q ^ (2 * k)) := by rw [← h2_q]
        _ = (α + 1) * (q - 1) ^ 2 * q ^ (2 * k) := by ring
    rw [hcast_div, hcast_eq]
    have hpow : (q : ℝ) ^ (2 * n) = (q : ℝ) ^ (2 * k) * (q : ℝ) ^ (2 * k + 2) := by
      rw [← pow_add]; congr 1; omega
    have hq_sub : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
      have hq1 : 1 ≤ q := Nat.card_pos
      simp [Nat.cast_sub hq1]
    push_cast
    rw [hq_sub, hpow]
    have hqk_ne : (q : ℝ) ^ (2 * k) ≠ 0 := pow_ne_zero _ hq_ne
    have hq2k_ne : (q : ℝ) ^ (2 * k + 2) ≠ 0 := pow_ne_zero _ hq_ne
    change _ = _
    rw [show (Nat.card 𝓀[K] : ℝ) = q from rfl]
    field_simp [hq_ne, hqk_ne, hq2k_ne]
  · -- Case `2 * k < α`
    have hmkr : mk r = 0 := by
      rw [Ideal.Quotient.eq_zero_iff_mem,
        TauCeti.IsDiscreteValuationRing.mem_maximalIdeal_pow_iff_le_addVal,
        IsDiscreteValuationRing.addVal_def r s hπ α hrs]
      exact_mod_cast (by omega : n ≤ α)
    have hterm (y : Q) (hy : y ∈ SqSet) :
        (Finset.univ.filter fun b : Fin 2 → Q ↦ b 0 * b 1 = y - mk r).card =
          (2 * k + 1) * (q - 1) * q ^ (2 * k) := by
      obtain ⟨u, hune, _, hu_eq⟩ := (Finset.mem_filter.mp hy).2
      have hunit_u : IsUnit u := (IsLocalRing.residue_ne_zero_iff_isUnit _).mp hune
      have hu_val : IsDiscreteValuationRing.addVal 𝒪[K] (π ^ (2 * k) * u) = (2 * k : ℕ) :=
        IsDiscreteValuationRing.addVal_def _ hunit_u.unit hπ (2 * k) (mul_comm _ _)
      have hy_ne : y - mk r ≠ 0 := by
        rw [hmkr, sub_zero, ← hu_eq]
        intro h0
        have hmem : π ^ (2 * k) * u ∈ In := Ideal.Quotient.eq_zero_iff_mem.mp h0
        rw [TauCeti.IsDiscreteValuationRing.mem_maximalIdeal_pow_iff_le_addVal, hu_val] at hmem
        have hle : n ≤ 2 * k := by exact_mod_cast hmem
        omega
      exact hval_diff hy (by omega) hy_ne
        ⟨π ^ (2 * k) * u, by rw [hmkr, sub_zero, hu_eq], hu_val⟩
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, hsq_card]
    have hq_ne : (q : ℝ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
    have h2_q : (q - 1 : ℕ) = 2 * ((q - 1) / 2) := by omega
    have hcast_eq :
        2 * ((q - 1) / 2 * ((2 * k + 1) * (q - 1) * q ^ (2 * k)) : ℕ) =
          (2 * k + 1) * (q - 1) ^ 2 * q ^ (2 * k) := by
      calc 2 * ((q - 1) / 2 * ((2 * k + 1) * (q - 1) * q ^ (2 * k)))
          = (2 * ((q - 1) / 2)) * ((2 * k + 1) * (q - 1) * q ^ (2 * k)) := by ring
        _ = (q - 1) * ((2 * k + 1) * (q - 1) * q ^ (2 * k)) := by rw [← h2_q]
        _ = (2 * k + 1) * (q - 1) ^ 2 * q ^ (2 * k) := by ring
    rw [hcast_div, hcast_eq]
    have hpow : (q : ℝ) ^ (2 * n) = (q : ℝ) ^ (2 * k) * (q : ℝ) ^ (2 * k + 2) := by
      rw [← pow_add]; congr 1; omega
    have hq_sub : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
      have hq1 : 1 ≤ q := Nat.card_pos
      simp [Nat.cast_sub hq1]
    push_cast
    rw [hq_sub, hpow]
    have hqk_ne : (q : ℝ) ^ (2 * k) ≠ 0 := pow_ne_zero _ hq_ne
    have hq2k_ne : (q : ℝ) ^ (2 * k + 2) ≠ 0 := pow_ne_zero _ hq_ne
    rw [show (Nat.card 𝓀[K] : ℝ) = q from rfl]
    field_simp [hq_ne, hqk_ne, hq2k_ne]
  · -- Case `2 * k = α` and `residueQuadChar K s = 1`
    have hα : 2 * k = α := by omega
    have hsq_s : IsSquare (IsLocalRing.residue 𝒪[K] (s : 𝒪[K])) :=
      (isSquare_localRing_of_isUnit_iff hchar s.isUnit).mp
        ((residueQuadChar_eq_one_iff hchar).mp hchi).2
    have hmkr_mem : mk r ∈ SqSet := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (s : 𝒪[K]), (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr s.isUnit,
        hsq_s, by rw [hrs, hα, mul_comm]⟩
    have hterm (y : Q) (hy : y ∈ SqSet) :
        (Finset.univ.filter fun b : Fin 2 → Q ↦ b 0 * b 1 = y - mk r).card =
          (2 * k + 1) * (q - 1) * q ^ (2 * k) + if y = mk r then q * q ^ (2 * k) else 0 := by
      split_ifs with hyr
      · subst hyr
        rw [sub_self]
        have hc := (card_mul_eq_in_quot_cases hπ n (by omega) 0).1 rfl
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hc
        rw [hc, show n - 1 = 2 * k by omega, show n = 2 * k + 1 by rfl]
        ring
      · obtain ⟨u, hune, _, hu_eq⟩ := (Finset.mem_filter.mp hy).2
        have hy_ne : y - mk r ≠ 0 := sub_ne_zero.mpr hyr
        have hu_res_ne : IsLocalRing.residue 𝒪[K] (u - (s : 𝒪[K])) ≠ 0 := by
          intro hres
          have hdiff_m : u - (s : 𝒪[K]) ∈ IsLocalRing.maximalIdeal 𝒪[K] :=
            (IsLocalRing.residue_eq_zero_iff _).mp hres
          have hmul_in : π ^ (2 * k) * (u - (s : 𝒪[K])) ∈ In := by
            have hp : π ^ (2 * k) ∈ IsLocalRing.maximalIdeal 𝒪[K] ^ (2 * k) := by
              rw [hπ.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
            have hm := Ideal.mul_mem_mul hp hdiff_m
            rwa [← pow_succ] at hm
          apply hyr
          rw [← hu_eq, hrs, ← hα, mul_comm (s : 𝒪[K])]
          exact (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr (by simpa [mul_sub] using hmul_in)
        have hunit_us : IsUnit (u - (s : 𝒪[K])) :=
          (IsLocalRing.residue_ne_zero_iff_isUnit _).mp hu_res_ne
        have hw0_val : IsDiscreteValuationRing.addVal 𝒪[K] (π ^ (2 * k) * u - r) = (2 * k : ℕ) := by
          have heq : π ^ (2 * k) * u - r = hunit_us.unit * π ^ (2 * k) := by
            rw [hrs, ← hα]; simp only [IsUnit.unit_spec]; ring
          exact IsDiscreteValuationRing.addVal_def _ hunit_us.unit hπ (2 * k) heq
        have hvc := hval_diff hy (by omega) hy_ne
          ⟨π ^ (2 * k) * u - r, by simp [map_sub, hu_eq], hw0_val⟩
        rw [hvc, add_zero]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
      Finset.sum_ite_eq', ite_eq_left_iff.mpr fun h ↦ absurd hmkr_mem h, hsq_card]
    have hq_ne : (q : ℝ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
    have h2_q : (q - 1 : ℕ) = 2 * ((q - 1) / 2) := by omega
    have hcast_eq :
        2 * ((q - 1) / 2 * ((2 * k + 1) * (q - 1) * q ^ (2 * k)) + q * q ^ (2 * k)) =
          (α * (q - 1) ^ 2 + q ^ 2 + 1) * q ^ (2 * k) := by
      have hsub_sq : (2 * ((q - 1) / 2)) * (q - 1) = (q - 1) ^ 2 := by
        rw [← h2_q, sq]
      calc 2 * ((q - 1) / 2 * ((2 * k + 1) * (q - 1) * q ^ (2 * k)) + q * q ^ (2 * k))
          = (2 * ((q - 1) / 2)) * (q - 1) * (2 * k + 1) * q ^ (2 * k) + 2 * q * q ^ (2 * k) := by
              ring
        _ = (q - 1) ^ 2 * (α + 1) * q ^ (2 * k) + 2 * q * q ^ (2 * k) := by
              rw [hsub_sq, hα]
        _ = (α * (q - 1) ^ 2 + ((q - 1) ^ 2 + 2 * q)) * q ^ (2 * k) := by ring
        _ = (α * (q - 1) ^ 2 + (q ^ 2 + 1)) * q ^ (2 * k) := by
              have hq1 : 1 ≤ q := Nat.card_pos
              have hq_id : (q - 1) ^ 2 + 2 * q = q ^ 2 + 1 := by zify [hq1]; ring
              rw [hq_id]
        _ = (α * (q - 1) ^ 2 + q ^ 2 + 1) * q ^ (2 * k) := by ring
    rw [hcast_div, hcast_eq]
    have hpow : (q : ℝ) ^ (2 * n) = (q : ℝ) ^ (2 * k) * (q : ℝ) ^ (α + 2) := by
      rw [← pow_add]; congr 1; omega
    have hq_sub : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
      have hq1 : 1 ≤ q := Nat.card_pos
      simp [Nat.cast_sub hq1]
    push_cast
    rw [hq_sub, hpow]
    have hqk_ne : (q : ℝ) ^ (2 * k) ≠ 0 := pow_ne_zero _ hq_ne
    have hqa_ne : (q : ℝ) ^ (α + 2) ≠ 0 := pow_ne_zero _ hq_ne
    rw [show (Nat.card 𝓀[K] : ℝ) = q from rfl]
    field_simp [hq_ne, hqk_ne, hqa_ne]
  · -- Case `2 * k = α` and `residueQuadChar K s ≠ 1`
    have hα : 2 * k = α := by omega
    have hnot_sq : ¬ IsSquare (IsLocalRing.residue 𝒪[K] (s : 𝒪[K])) := by
      intro hsq
      exact hchi ((residueQuadChar_eq_one_iff hchar).mpr
        ⟨s.isUnit, (isSquare_localRing_of_isUnit_iff hchar s.isUnit).mpr hsq⟩)
    have hterm (y : Q) (hy : y ∈ SqSet) :
        (Finset.univ.filter fun b : Fin 2 → Q ↦ b 0 * b 1 = y - mk r).card =
          (α + 1) * (q - 1) * q ^ (2 * k) := by
      obtain ⟨u, hune, husq, hu_eq⟩ := (Finset.mem_filter.mp hy).2
      have hu_res_ne : IsLocalRing.residue 𝒪[K] (u - (s : 𝒪[K])) ≠ 0 := by
        intro hres
        have hres_eq : IsLocalRing.residue 𝒪[K] u = IsLocalRing.residue 𝒪[K] (s : 𝒪[K]) :=
          sub_eq_zero.mp (by rw [← map_sub]; exact hres)
        exact hnot_sq (hres_eq ▸ husq)
      have hunit_us : IsUnit (u - (s : 𝒪[K])) :=
        (IsLocalRing.residue_ne_zero_iff_isUnit _).mp hu_res_ne
      have hw0_val : IsDiscreteValuationRing.addVal 𝒪[K] (π ^ (2 * k) * u - r) = (α : ℕ) := by
        have heq : π ^ (2 * k) * u - r = hunit_us.unit * π ^ α := by
          rw [hrs, hα]; simp only [IsUnit.unit_spec]; ring
        exact IsDiscreteValuationRing.addVal_def _ hunit_us.unit hπ α heq
      have hy_ne : y - mk r ≠ 0 := by
        intro h0
        have hmem : π ^ (2 * k) * u - r ∈ In :=
          Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub, hu_eq]; exact h0)
        rw [TauCeti.IsDiscreteValuationRing.mem_maximalIdeal_pow_iff_le_addVal, hw0_val] at hmem
        have hle : n ≤ α := by exact_mod_cast hmem
        omega
      exact hval_diff hy (by omega) hy_ne
        ⟨π ^ (2 * k) * u - r, by simp [map_sub, hu_eq], hw0_val⟩
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, hsq_card]
    have hq_ne : (q : ℝ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
    have h2_q : (q - 1 : ℕ) = 2 * ((q - 1) / 2) := by omega
    have hcast_eq :
        2 * ((q - 1) / 2 * ((α + 1) * (q - 1) * q ^ (2 * k)) : ℕ) =
          (α + 1) * (q - 1) ^ 2 * q ^ (2 * k) := by
      calc 2 * ((q - 1) / 2 * ((α + 1) * (q - 1) * q ^ (2 * k)))
          = (2 * ((q - 1) / 2)) * ((α + 1) * (q - 1) * q ^ (2 * k)) := by ring
        _ = (q - 1) * ((α + 1) * (q - 1) * q ^ (2 * k)) := by rw [← h2_q]
        _ = (α + 1) * (q - 1) ^ 2 * q ^ (2 * k) := by ring
    rw [hcast_div, hcast_eq]
    have hpow : (q : ℝ) ^ (2 * n) = (q : ℝ) ^ (2 * k) * (q : ℝ) ^ (α + 2) := by
      rw [← pow_add]; congr 1; omega
    have hq_sub : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
      have hq1 : 1 ≤ q := Nat.card_pos
      simp [Nat.cast_sub hq1]
    push_cast
    rw [hq_sub, hpow]
    have hqk_ne : (q : ℝ) ^ (2 * k) ≠ 0 := pow_ne_zero _ hq_ne
    have hqa_ne : (q : ℝ) ^ (α + 2) ≠ 0 := pow_ne_zero _ hq_ne
    rw [show (Nat.card 𝓀[K] : ℝ) = q from rfl]
    field_simp [hq_ne, hqk_ne, hqa_ne]

end Papers.arxiv_1902_09048
