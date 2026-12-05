module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rohit Agrawal, "Finite-Sample Concentration
   of the Multinomial in Relative Entropy", arXiv:1904.02291 (v4),
   https://arxiv.org/abs/1904.02291, DOI: https://doi.org/10.1109/TIT.2020.2996134. Original
   paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1904_02291.BinomialBound
public import Papers.arxiv_1904_02291.Defs

import Mathlib.Data.Nat.Choose.Multinomial
import TauCeti.Geometry.Convex.ConvexSpace.Defs
import TauCeti.Probability.Distributions.Multinomial.Support

/-!
# Multinomial-to-Binomial MGF Reduction, Unconditional MGF Bound, and Tail Bound

Formalization of Theorems I.2 and I.3 and Proposition II.2 of Rohit Agrawal, *Finite-Sample
Concentration of the Multinomial in Relative Entropy* (`arXiv:1904.02291v4`, under standard Lean
axioms):

1. **Multinomial-to-binomial MGF reduction** (Proposition II.2):
   $\mathbb{E}[\exp(t \cdot V_{n,k,P})] \le f(t/n)^{k-1}$ for every $k \ge 2$ and every
   sample-independent MGF bound $f$ for the binomial KL.
2. **Unconditional MGF bound** (Theorem I.3): combining Proposition II.2 with Proposition II.3
   gives $\mathbb{E}[\exp(t \cdot V_{n,k,P})] \le (1 - t / n)^{-(k - 1)}$ for all
   $n \in \mathbb{N}$, $k \ge 1$, and $0 \le t < n$.
3. **Unconditional tail bound** (Theorem I.2): optimizing the Chernoff bound yields
   $\Pr[V_{n,k,P} \ge \varepsilon] \le e^{-n \varepsilon} (e \varepsilon n / (k - 1))^{k - 1}$
   for all $\varepsilon > (k - 1) / n$.

## Source correspondence

* Agrawal (`arXiv:1904.02291v4`):
  * Proposition II.2:
    `mgf_empiricalKLDiv_le_pow_of_isSampleIndepBinomialKLMGFBound`.
  * Theorem I.3: `mgf_empiricalKLDiv_le`, `mgf_likelihoodRatioStat_le`.
  * Theorem I.2:
    `measureReal_empiricalKLDiv_ge_le_of_isSampleIndepBinomialKLMGFBound`,
    `measureReal_empiricalKLDiv_ge_le`.
-/

public section

open Convexity MeasureTheory ProbabilityTheory InformationTheory TauCeti.Probability
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_1904_02291

/-! ### Multinomial-to-binomial MGF reduction -/

section MultinomialReduction

/-- Every probability simplex on `Fin 2` equals `binomialSimplex (P.weights 0 : ℝ)`. -/
private theorem stdSimplex_fin_two_eq_binomialSimplex (P : StdSimplex NNReal (Fin 2)) :
    P = binomialSimplex (P.weights 0 : ℝ) := by
  have hp0 : 0 ≤ (P.weights 0 : ℝ) := (P.weights 0).coe_nonneg
  have hp1 : (P.weights 0 : ℝ) ≤ 1 := NNReal.coe_le_one.mpr (StdSimplex.weights_apply_le_one P 0)
  have hsum : (P.weights 0 : ℝ) + (P.weights 1 : ℝ) = 1 := by
    simpa only [Fin.sum_univ_two] using sum_stdSimplex_weights_eq_one P
  cases P with
  | mk w hnn htot =>
    congr 1
    ext i
    fin_cases i
    · simpa using (binomialSimplex_apply_zero hp0 hp1).symm
    · have hw1 : (w 1 : ℝ) = 1 - (w 0 : ℝ) := by linarith
      simpa [hw1] using (binomialSimplex_apply_one hp0 hp1).symm

/-- Degenerate `Fin (k + 1)` simplex whose entire mass lies on `Fin.last k` gives MGF equal to
`1`. -/
private theorem mgf_empiricalKLDiv_fin_succ_of_last_eq_one {k n : ℕ} (hn : 1 ≤ n)
    (P : StdSimplex NNReal (Fin (k + 1))) (hlast : (P.weights (Fin.last k) : ℝ) = 1) (t : ℝ) :
    mgf (empiricalKLDiv n P) (multinomialMeasure n P) t = 1 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hzero_init : ∀ i : Fin k, (P.weights i.castSucc : ℝ) = 0 := by
    have hsum := sum_stdSimplex_weights_eq_one P
    rw [Fin.sum_univ_castSucc, hlast] at hsum
    have h0 : ∑ i : Fin k, (P.weights i.castSucc : ℝ) = 0 := by linarith
    have hall := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ ↦ (P.weights i.castSucc).coe_nonneg)).mp h0
    exact fun i ↦ hall i (Finset.mem_univ i)
  let c₀ : Fin (k + 1) → ℕ := fun j ↦ if j = Fin.last k then n else 0
  have hc₀_mem : c₀ ∈ Finset.piAntidiag (Finset.univ : Finset (Fin (k + 1))) n := by
    simp [Finset.mem_piAntidiag, c₀]
  have hw_zero : ∀ c ∈ Finset.piAntidiag (Finset.univ : Finset (Fin (k + 1))) n,
      c ≠ c₀ → multinomialWeightReal P.weights c = 0 := by
    intro c hc hne
    rw [Finset.mem_piAntidiag] at hc
    have hex : ∃ i : Fin k, c i.castSucc ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hne
      ext j
      refine Fin.lastCases ?_ ?_ j
      · have hsum : ∑ l : Fin (k + 1), c l = n := hc.1
        rw [Fin.sum_univ_castSucc] at hsum
        simp only [hall, Finset.sum_const_zero, zero_add] at hsum
        simp [c₀, hsum]
      · intro i
        simp [c₀, hall i]
    rcases hex with ⟨i, hci⟩
    rw [multinomialWeightReal_def]
    have hprod0 : ∏ j : Fin (k + 1), (P.weights j : ℝ) ^ c j = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i.castSucc) (by simp [hzero_init i, hci])
    simp [hprod0]
  have hw_c₀ : multinomialWeightReal P.weights c₀ = 1 := by
    have htot : ∑ c ∈ Finset.piAntidiag (Finset.univ : Finset (Fin (k + 1))) n,
        multinomialWeightReal P.weights c = 1 := by
      convert sum_multinomialWeightReal_eq_one n P
    rw [← Finset.add_sum_erase _ _ hc₀_mem,
      Finset.sum_eq_zero (fun c hc ↦ hw_zero c (Finset.mem_of_mem_erase hc)
        (Finset.ne_of_mem_erase hc)), add_zero] at htot
    exact htot
  have hkl_c₀ : empiricalKLDiv n P c₀ = 0 := by
    rw [empiricalKLDiv_eq_sum, Fin.sum_univ_castSucc]
    have hsum0 : ∑ i : Fin k, ((c₀ i.castSucc : ℝ) / (n : ℝ)) *
        Real.log (((c₀ i.castSucc : ℝ) / (n : ℝ)) / (P.weights i.castSucc : ℝ)) = 0 :=
      Finset.sum_eq_zero (fun i _ ↦ by simp [c₀])
    rw [hsum0, zero_add]
    simp [c₀, hlast, div_self hn0]
  rw [mgf_empiricalKLDiv_eq_sum, ← Finset.add_sum_erase _ _ hc₀_mem]
  have herase : ∑ c ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin (k + 1))) n).erase c₀,
      multinomialWeightReal P.weights c * Real.exp (t * empiricalKLDiv n P c) = 0 :=
    Finset.sum_eq_zero (fun c hc ↦ by
      rw [hw_zero c (Finset.mem_of_mem_erase hc) (Finset.ne_of_mem_erase hc), zero_mul])
  rw [herase, add_zero, hw_c₀, hkl_c₀, mul_zero, Real.exp_zero, mul_one]

/-- Split a sum over `Finset.piAntidiag Finset.univ n` on `Fin (k + 1)` by the final coordinate
`m = c (Fin.last k) ∈ Finset.range (n + 1)` and initial coordinates `c' : Fin k → ℕ` summing to
`n - m`. -/
private theorem sum_piAntidiag_fin_succ {k n : ℕ} (g : (Fin (k + 1) → ℕ) → ℝ) :
    ∑ c ∈ Finset.piAntidiag (Finset.univ : Finset (Fin (k + 1))) n, g c =
      ∑ m ∈ Finset.range (n + 1),
        ∑ c' ∈ Finset.piAntidiag (Finset.univ : Finset (Fin k)) (n - m),
          g (Fin.snoc c' m) := by
  have hsig : ∑ m ∈ Finset.range (n + 1),
      ∑ c' ∈ Finset.piAntidiag (Finset.univ : Finset (Fin k)) (n - m),
        g (Fin.snoc c' m) =
      ∑ p ∈ (Finset.range (n + 1)).sigma
        (fun m ↦ Finset.piAntidiag (Finset.univ : Finset (Fin k)) (n - m)),
        g (Fin.snoc p.2 p.1) :=
    Finset.sum_sigma' _ _ _
  rw [hsig]
  refine Finset.sum_nbij' (fun c ↦ ⟨c (Fin.last k), fun i : Fin k ↦ c i.castSucc⟩)
    (fun p ↦ Fin.snoc p.2 p.1) ?_ ?_ ?_ ?_ ?_
  · intro c hc
    rw [Finset.mem_piAntidiag] at hc
    have hsum : ∑ l : Fin (k + 1), c l = n := hc.1
    rw [Fin.sum_univ_castSucc] at hsum
    rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_piAntidiag]
    dsimp only
    exact ⟨by omega, by omega, fun i _ ↦ Finset.mem_univ i⟩
  · rintro ⟨m, c'⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_piAntidiag] at hp
    rcases hp with ⟨hp1, hp2, _⟩
    rw [Finset.mem_piAntidiag]
    refine ⟨?_, fun j _ ↦ Finset.mem_univ j⟩
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    rw [hp2]
    omega
  · intro c _
    ext j
    refine Fin.lastCases ?_ ?_ j <;> simp
  · intro p _
    cases p
    simp
  · intro c _
    congr 1
    ext j
    refine Fin.lastCases ?_ ?_ j <;> simp

/-- Multinomial coefficient identity `Nat.multinomial Finset.univ (Fin.snoc c' m) =
Nat.choose n m * Nat.multinomial Finset.univ c'` when `m ≤ n` and `∑ i, c' i = n - m`. -/
private theorem multinomial_fin_succ_snoc {k n m : ℕ} (hm : m ≤ n) {c' : Fin k → ℕ}
    (hc' : ∑ i, c' i = n - m) :
    Nat.multinomial (Finset.univ : Finset (Fin (k + 1))) (Fin.snoc c' m) =
      Nat.choose n m * Nat.multinomial (Finset.univ : Finset (Fin k)) c' := by
  let c : Fin (k + 1) → ℕ := Fin.snoc c' m
  have huniv : (Finset.univ : Finset (Fin (k + 1))) =
      insert (Fin.last k) ((Finset.univ : Finset (Fin k)).map Fin.castSuccEmb) := by
    ext j
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_map, Fin.coe_castSuccEmb, true_and,
      true_iff]
    refine Fin.lastCases ?_ ?_ j
    · exact Or.inl rfl
    · intro i
      exact Or.inr ⟨i, rfl⟩
  have hnotmem : Fin.last k ∉ (Finset.univ : Finset (Fin k)).map Fin.castSuccEmb := by
    simp [Fin.castSucc_ne_last]
  change Nat.multinomial Finset.univ c = _
  rw [huniv, Nat.multinomial_insert hnotmem c]
  have hsum_map : ∑ j ∈ (Finset.univ : Finset (Fin k)).map Fin.castSuccEmb, c j = n - m := by
    simp [c, hc']
  have hmn : c (Fin.last k) +
      ∑ j ∈ (Finset.univ : Finset (Fin k)).map Fin.castSuccEmb, c j = n := by
    rw [hsum_map]
    simp only [c, Fin.snoc_last]
    omega
  rw [hmn]
  simp only [c, Fin.snoc_last]
  congr 1
  have hspec1 := Nat.multinomial_spec
    ((Finset.univ : Finset (Fin k)).map Fin.castSuccEmb) c
  have hspec2 := Nat.multinomial_spec (Finset.univ : Finset (Fin k)) c'
  rw [Finset.prod_map, Finset.sum_map] at hspec1
  simp only [c, Fin.coe_castSuccEmb, Fin.snoc_castSucc] at hspec1
  have hpos : 0 < ∏ i : Fin k, (c' i).factorial :=
    Finset.prod_pos (fun i _ ↦ Nat.factorial_pos (c' i))
  exact Nat.eq_of_mul_eq_mul_left hpos (hspec1.trans hspec2.symm)

/-- Factorization of `multinomialWeightReal P.weights (Fin.snoc c' m)` into the binomial weight on
`![m, n - m]` and the conditional tail multinomial weight on `c'`. -/
private theorem multinomialWeightReal_fin_succ_snoc {k n m : ℕ} (hm : m ≤ n)
    (P : StdSimplex NNReal (Fin (k + 1))) (hlast : (P.weights (Fin.last k) : ℝ) < 1)
    {c' : Fin k → ℕ} (hc' : ∑ i, c' i = n - m) :
    multinomialWeightReal P.weights (Fin.snoc c' m) =
      multinomialWeightReal (binomialSimplex (P.weights (Fin.last k) : ℝ)).weights ![m, n - m] *
        multinomialWeightReal (condTailSimplex P hlast).weights c' := by
  let p : ℝ := (P.weights (Fin.last k) : ℝ)
  have hp0 : 0 ≤ p := (P.weights (Fin.last k)).coe_nonneg
  have hp1 : p ≤ 1 := hlast.le
  have h1p_ne : 1 - p ≠ 0 := sub_ne_zero.mpr (ne_of_gt hlast)
  have hbin_mult : Nat.multinomial (Finset.univ : Finset (Fin 2)) ![m, n - m] = Nat.choose n m := by
    have hu2 : (Finset.univ : Finset (Fin 2)) = insert 0 ({1} : Finset (Fin 2)) := by
      ext j; fin_cases j <;> simp
    rw [hu2, Nat.multinomial_insert (by decide) ![m, n - m], Nat.multinomial_singleton]
    simp [Nat.add_sub_of_le hm]
  have hbin_w : multinomialWeightReal (binomialSimplex p).weights ![m, n - m] =
      (Nat.choose n m : ℝ) * p ^ m * (1 - p) ^ (n - m) := by
    rw [multinomialWeightReal_def, hbin_mult, Fin.prod_univ_two]
    simp [binomialSimplex_apply_zero hp0 hp1, binomialSimplex_apply_one hp0 hp1, mul_assoc]
  have hprod_init : ∏ i : Fin k, (P.weights i.castSucc : ℝ) ^ c' i =
      (1 - p) ^ (n - m) * ∏ i : Fin k, ((condTailSimplex P hlast).weights i : ℝ) ^ c' i := by
    have hterm : ∀ i : Fin k, (P.weights i.castSucc : ℝ) ^ c' i =
        (1 - p) ^ c' i * ((condTailSimplex P hlast).weights i : ℝ) ^ c' i := by
      intro i
      rw [condTailSimplex_apply, ← mul_pow, mul_div_cancel₀ _ h1p_ne]
    simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hc']
  rw [multinomialWeightReal_def, multinomial_fin_succ_snoc hm hc', Nat.cast_mul,
    Fin.prod_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  rw [hprod_init, hbin_w, multinomialWeightReal_def]
  ring

/-- Factorization of each summand `multinomialWeightReal P.weights (Fin.snoc c' m) *
Real.exp (t * empiricalKLDiv n P (Fin.snoc c' m))`. -/
private theorem summand_fin_succ_snoc {k n m : ℕ} (hn : 1 ≤ n) (hm : m ≤ n)
    (P : StdSimplex NNReal (Fin (k + 1))) (hlast : (P.weights (Fin.last k) : ℝ) < 1)
    {c' : Fin k → ℕ} (hc' : ∑ i, c' i = n - m) (t : ℝ) :
    multinomialWeightReal P.weights (Fin.snoc c' m) *
        Real.exp (t * empiricalKLDiv n P (Fin.snoc c' m)) =
      (multinomialWeightReal (binomialSimplex (P.weights (Fin.last k) : ℝ)).weights ![m, n - m] *
          Real.exp (t * empiricalKLDiv n (binomialSimplex (P.weights (Fin.last k) : ℝ))
            ![m, n - m])) *
        (multinomialWeightReal (condTailSimplex P hlast).weights c' *
          Real.exp ((t * (((n - m : ℕ) : ℝ) / (n : ℝ))) *
            empiricalKLDiv (n - m) (condTailSimplex P hlast) c')) := by
  let p : ℝ := (P.weights (Fin.last k) : ℝ)
  let c : Fin (k + 1) → ℕ := Fin.snoc c' m
  have hp0 : 0 ≤ p := (P.weights (Fin.last k)).coe_nonneg
  have hp1 : p ≤ 1 := hlast.le
  change multinomialWeightReal P.weights c * Real.exp (t * empiricalKLDiv n P c) = _
  by_cases hsupp : ∀ j : Fin (k + 1), c j ≠ 0 → P.weights j ≠ 0
  · have hsum_snoc : ∑ j : Fin (k + 1), c j = n := by
      rw [Fin.sum_univ_castSucc]
      simp only [c, Fin.snoc_castSucc, Fin.snoc_last, hc']
      omega
    have hkl := empiricalKLDiv_fin_succ_eq hn P hlast hsum_snoc hsupp
    simp only [c, Fin.snoc_last, Fin.snoc_castSucc] at hkl
    have hsum_bin : ∑ j : Fin 2, (![m, n - m] : Fin 2 → ℕ) j = n := by
      rw [Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      omega
    have hbin_kl := empiricalKLDiv_binomialSimplex_eq_binaryKLDiv hn hp0 hp1 hsum_bin
    simp only [Matrix.cons_val_zero] at hbin_kl
    change multinomialWeightReal P.weights (Fin.snoc c' m) *
      Real.exp (t * empiricalKLDiv n P (Fin.snoc c' m)) = _
    rw [multinomialWeightReal_fin_succ_snoc hm P hlast hc', hkl]
    rw [← hbin_kl, mul_add, Real.exp_add]
    dsimp only [p]
    ring
  · push Not at hsupp
    rcases hsupp with ⟨j, hcj, hpj⟩
    have hw_zero : multinomialWeightReal P.weights c = 0 := by
      rw [multinomialWeightReal_def]
      have hprod0 : ∏ l : Fin (k + 1), (P.weights l : ℝ) ^ c l = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hpj, hcj])
      simp [hprod0]
    rw [hw_zero, zero_mul]
    revert hcj hpj
    refine Fin.lastCases ?_ ?_ j
    · intro hcj hpj
      have hcj' : m ≠ 0 := by simpa only [c, Fin.snoc_last] using hcj
      have hp_zero : p = 0 := NNReal.coe_eq_zero.mpr hpj
      have hbin_zero : multinomialWeightReal (binomialSimplex p).weights ![m, n - m] = 0 := by
        rw [multinomialWeightReal_def]
        have hprod0 : ∏ l : Fin 2, ((binomialSimplex p).weights l : ℝ) ^ (![m, n - m] l) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ (0 : Fin 2)) (by simp [hp_zero, hcj'])
        rw [hprod0, mul_zero]
      simp [p, hbin_zero]
    · intro i hcj hpj
      have hcj' : c' i ≠ 0 := by simpa only [c, Fin.snoc_castSucc] using hcj
      have htail_zero : multinomialWeightReal (condTailSimplex P hlast).weights c' = 0 := by
        rw [multinomialWeightReal_def]
        have hprod0 : ∏ l : Fin k, ((condTailSimplex P hlast).weights l : ℝ) ^ c' l = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hpj, hcj'])
        rw [hprod0, mul_zero]
      simp [htail_zero]

/-- Re-indexing `mgf_empiricalKLDiv_eq_sum` on `Fin 2` by `m ∈ Finset.range (n + 1)` via
`m ↦ ![m, n - m]`. -/
private theorem mgf_binomialSimplex_eq_sum_range (n : ℕ) (p : ℝ) (t : ℝ) :
    mgf (empiricalKLDiv n (binomialSimplex p)) (multinomialMeasure n (binomialSimplex p)) t =
      ∑ m ∈ Finset.range (n + 1),
        multinomialWeightReal (binomialSimplex p).weights ![m, n - m] *
          Real.exp (t * empiricalKLDiv n (binomialSimplex p) ![m, n - m]) := by
  rw [mgf_empiricalKLDiv_eq_sum]
  refine (Finset.sum_nbij' (fun m ↦ ![m, n - m]) (fun c ↦ c 0) ?_ ?_ ?_ ?_ ?_).symm
  · intro m hm
    have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    simp only [Finset.mem_piAntidiag, Finset.mem_univ, implies_true, and_true, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    exact Nat.add_sub_of_le hmn
  · intro c hc
    rw [Finset.mem_piAntidiag, Fin.sum_univ_two] at hc
    rw [Finset.mem_range]
    omega
  · intro m _
    simp
  · intro c hc
    rw [Finset.mem_piAntidiag, Fin.sum_univ_two] at hc
    ext j
    fin_cases j
    · simp
    · simp only [Fin.isValue, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      omega
  · intro m _
    rfl

/-- Multinomial-to-binomial MGF reduction on `Fin k` for `2 ≤ k`. -/
private theorem mgf_empiricalKLDiv_fin_le_pow_of_isSampleIndepBinomialKLMGFBound
    {k : ℕ} (hk : 2 ≤ k) :
    ∀ {n : ℕ}, 1 ≤ n → ∀ (P : StdSimplex NNReal (Fin k)) {f : ℝ → ℝ},
      IsSampleIndepBinomialKLMGFBound f → ∀ {t : ℝ}, 0 ≤ t → t < (n : ℝ) →
        mgf (empiricalKLDiv n P) (multinomialMeasure n P) t ≤
          (f (t / (n : ℝ))) ^ (k - 1) := by
  induction k, hk using Nat.le_induction with
  | base =>
    intro n hn P f hf t ht0 htn
    rw [isSampleIndepBinomialKLMGFBound_def] at hf
    rw [stdSimplex_fin_two_eq_binomialSimplex P]
    simpa using hf n hn t ht0 htn (P.weights 0 : ℝ) (P.weights 0).coe_nonneg
      (NNReal.coe_le_one.mpr (StdSimplex.weights_apply_le_one P 0))
  | succ k hk ih =>
    intro n hn P f hf t ht0 htn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hf_ge_one : 1 ≤ f (t / (n : ℝ)) :=
      one_le_of_isSampleIndepBinomialKLMGFBound hf
        (div_nonneg ht0 (Nat.cast_nonneg n)) ((div_lt_one hn_pos).mpr htn)
    by_cases hlast_eq : (P.weights (Fin.last k) : ℝ) = 1
    · rw [mgf_empiricalKLDiv_fin_succ_of_last_eq_one hn P hlast_eq t, Nat.add_sub_cancel]
      exact one_le_pow₀ hf_ge_one
    · have hlast : (P.weights (Fin.last k) : ℝ) < 1 :=
        lt_of_le_of_ne (NNReal.coe_le_one.mpr (StdSimplex.weights_apply_le_one P (Fin.last k)))
          hlast_eq
      rw [mgf_empiricalKLDiv_eq_sum, sum_piAntidiag_fin_succ]
      have hterm_le : ∀ m ∈ Finset.range (n + 1),
          (∑ c' ∈ Finset.piAntidiag (Finset.univ : Finset (Fin k)) (n - m),
            multinomialWeightReal P.weights (Fin.snoc c' m) *
              Real.exp (t * empiricalKLDiv n P (Fin.snoc c' m))) ≤
          (multinomialWeightReal (binomialSimplex (P.weights (Fin.last k) : ℝ)).weights
              ![m, n - m] *
            Real.exp (t * empiricalKLDiv n (binomialSimplex (P.weights (Fin.last k) : ℝ))
              ![m, n - m])) * (f (t / (n : ℝ))) ^ (k - 1) := by
        intro m hm
        rw [Finset.mem_range] at hm
        have hm_le : m ≤ n := by omega
        have hfactor : ∑ c' ∈ Finset.piAntidiag (Finset.univ : Finset (Fin k)) (n - m),
            multinomialWeightReal P.weights (Fin.snoc c' m) *
              Real.exp (t * empiricalKLDiv n P (Fin.snoc c' m)) =
            (multinomialWeightReal (binomialSimplex (P.weights (Fin.last k) : ℝ)).weights
                ![m, n - m] *
              Real.exp (t * empiricalKLDiv n (binomialSimplex (P.weights (Fin.last k) : ℝ))
                ![m, n - m])) *
            ∑ c' ∈ Finset.piAntidiag (Finset.univ : Finset (Fin k)) (n - m),
              multinomialWeightReal (condTailSimplex P hlast).weights c' *
                Real.exp ((t * (((n - m : ℕ) : ℝ) / (n : ℝ))) *
                  empiricalKLDiv (n - m) (condTailSimplex P hlast) c') := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun c' hc' ↦ ?_)
          rw [Finset.mem_piAntidiag] at hc'
          exact summand_fin_succ_snoc hn hm_le P hlast hc'.1 t
        rw [hfactor]
        refine mul_le_mul_of_nonneg_left ?_
          (mul_nonneg (multinomialWeightReal_nonneg _ _) (Real.exp_nonneg _))
        by_cases hmn : m = n
        · subst hmn
          simp only [Nat.sub_self, Finset.piAntidiag_zero, Finset.sum_singleton, Nat.cast_zero,
            zero_div, mul_zero, zero_mul, Real.exp_zero, mul_one]
          have hw0 : multinomialWeightReal (condTailSimplex P hlast).weights 0 = 1 := by
            simpa only [Finset.piAntidiag_zero, Finset.sum_singleton] using
              sum_multinomialWeightReal_eq_one 0 (condTailSimplex P hlast)
          rw [hw0]
          exact one_le_pow₀ hf_ge_one
        · have hrem_pos_nat : 1 ≤ n - m := by omega
          have hrem_pos : (0 : ℝ) < ((n - m : ℕ) : ℝ) := Nat.cast_pos.mpr hrem_pos_nat
          let t' : ℝ := t * (((n - m : ℕ) : ℝ) / (n : ℝ))
          have ht'0 : 0 ≤ t' := by positivity
          have ht'n : t' < ((n - m : ℕ) : ℝ) := by
            dsimp only [t']
            rw [mul_div_assoc', div_lt_iff₀ hn_pos, mul_comm ((n - m : ℕ) : ℝ) (n : ℝ)]
            exact mul_lt_mul_of_pos_right htn hrem_pos
          have ht'_div : t' / ((n - m : ℕ) : ℝ) = t / (n : ℝ) := by
            dsimp only [t']
            field_simp [hn_pos.ne', hrem_pos.ne']
          rw [← mgf_empiricalKLDiv_eq_sum]
          have hih := ih hrem_pos_nat (condTailSimplex P hlast) hf ht'0 ht'n
          rwa [ht'_div] at hih
      have hf_bin := (isSampleIndepBinomialKLMGFBound_def f).mp hf n hn t ht0 htn
        (P.weights (Fin.last k) : ℝ) (P.weights (Fin.last k)).coe_nonneg hlast.le
      calc
        ∑ m ∈ Finset.range (n + 1),
            ∑ c' ∈ Finset.piAntidiag (Finset.univ : Finset (Fin k)) (n - m),
              multinomialWeightReal P.weights (Fin.snoc c' m) *
                Real.exp (t * empiricalKLDiv n P (Fin.snoc c' m))
          ≤ ∑ m ∈ Finset.range (n + 1),
              (multinomialWeightReal (binomialSimplex (P.weights (Fin.last k) : ℝ)).weights
                  ![m, n - m] *
                Real.exp (t * empiricalKLDiv n (binomialSimplex (P.weights (Fin.last k) : ℝ))
                  ![m, n - m])) * (f (t / (n : ℝ))) ^ (k - 1) :=
            Finset.sum_le_sum hterm_le
        _ = mgf (empiricalKLDiv n (binomialSimplex (P.weights (Fin.last k) : ℝ)))
              (multinomialMeasure n (binomialSimplex (P.weights (Fin.last k) : ℝ))) t *
              (f (t / (n : ℝ))) ^ (k - 1) := by
            rw [← Finset.sum_mul, mgf_binomialSimplex_eq_sum_range]
        _ ≤ f (t / (n : ℝ)) * (f (t / (n : ℝ))) ^ (k - 1) :=
            mul_le_mul_of_nonneg_right hf_bin (pow_nonneg (by linarith) _)
        _ = (f (t / (n : ℝ))) ^ (k + 1 - 1) := by
            have hk_eq : k + 1 - 1 = (k - 1) + 1 := by omega
            rw [hk_eq, pow_succ']

/-- Transport of `empiricalKLDiv` along an equivalence `e : ι ≃ κ`. -/
private theorem empiricalKLDiv_map_equiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (n : ℕ) (P : StdSimplex NNReal ι) (c : ι → ℕ) :
    empiricalKLDiv n (P.map e) (fun j ↦ c (e.symm j)) = empiricalKLDiv n P c := by
  classical
  have hweight_map : ∀ j : κ, ((P.map e).weights j : ℝ) = (P.weights (e.symm j) : ℝ) := by
    intro j
    have h := StdSimplex.weights_map_apply_of_injective e.injective P (e.symm j)
    simp only [Equiv.apply_symm_apply] at h
    exact congrArg NNReal.toReal h
  rw [empiricalKLDiv_eq_sum, empiricalKLDiv_eq_sum]
  simp_rw [hweight_map]
  exact Equiv.sum_comp e.symm (fun i ↦
    ((c i : ℝ) / (n : ℝ)) * Real.log (((c i : ℝ) / (n : ℝ)) / (P.weights i : ℝ)))

/-- Re-indexing `mgf (empiricalKLDiv n P) (multinomialMeasure n P) t` along `e : ι ≃ Fin k`. -/
private theorem mgf_empiricalKLDiv_map_equiv {ι : Type*} [Fintype ι] {k : ℕ} (e : ι ≃ Fin k)
    (n : ℕ) (P : StdSimplex NNReal ι) (t : ℝ) :
    mgf (empiricalKLDiv n P) (multinomialMeasure n P) t =
      mgf (empiricalKLDiv n (P.map e)) (multinomialMeasure n (P.map e)) t := by
  classical
  have hweight_map : ∀ j : Fin k, ((P.map e).weights j : ℝ) = (P.weights (e.symm j) : ℝ) := by
    intro j
    have h := StdSimplex.weights_map_apply_of_injective e.injective P (e.symm j)
    simp only [Equiv.apply_symm_apply] at h
    exact congrArg NNReal.toReal h
  rw [mgf_empiricalKLDiv_eq_sum, mgf_empiricalKLDiv_eq_sum]
  refine Finset.sum_nbij' (fun c j ↦ c (e.symm j)) (fun d i ↦ d (e i)) ?_ ?_ ?_ ?_ ?_
  · intro c hc
    rw [Finset.mem_piAntidiag] at hc ⊢
    refine ⟨?_, fun j _ ↦ Finset.mem_univ j⟩
    rw [Equiv.sum_comp e.symm c]
    exact hc.1
  · intro d hd
    rw [Finset.mem_piAntidiag] at hd ⊢
    refine ⟨?_, fun i _ ↦ Finset.mem_univ i⟩
    rw [Equiv.sum_comp e d]
    exact hd.1
  · intro c _
    ext i
    simp
  · intro d _
    ext j
    simp
  · intro c _
    have hmult : Nat.multinomial (Finset.univ : Finset (Fin k)) (fun j ↦ c (e.symm j)) =
        Nat.multinomial (Finset.univ : Finset ι) c := by
      have hspec1 := Nat.multinomial_spec (Finset.univ : Finset (Fin k)) (fun j ↦ c (e.symm j))
      have hspec2 := Nat.multinomial_spec (Finset.univ : Finset ι) c
      rw [Equiv.prod_comp e.symm (fun i ↦ (c i).factorial), Equiv.sum_comp e.symm c] at hspec1
      have hpos : 0 < ∏ i : ι, (c i).factorial :=
        Finset.prod_pos (fun i _ ↦ Nat.factorial_pos (c i))
      exact Nat.eq_of_mul_eq_mul_left hpos (hspec1.trans hspec2.symm)
    have hw : multinomialWeightReal (P.map e).weights (fun j ↦ c (e.symm j)) =
        multinomialWeightReal P.weights c := by
      rw [multinomialWeightReal_def, multinomialWeightReal_def, hmult]
      congr 1
      simp_rw [hweight_map]
      exact Equiv.prod_comp e.symm (fun i ↦ (P.weights i : ℝ) ^ c i)
    rw [hw, empiricalKLDiv_map_equiv]

/-- Multinomial-to-binomial MGF reduction (Proposition II.2): for any alphabet
`ι` of cardinality `k ≥ 2`, sample size `n ≥ 1`, simplex `P`, sample-independent binomial KL MGF
bound `f`, and `0 ≤ t < n`,
$$\mathbb{E}[\exp(t \cdot V_{n, k, P})] \le f(t / n)^{k - 1}.$$ -/
theorem mgf_empiricalKLDiv_le_pow_of_isSampleIndepBinomialKLMGFBound
    {ι : Type*} [Fintype ι] {n : ℕ} (hk : 2 ≤ Fintype.card ι) (hn : 1 ≤ n)
    (P : StdSimplex NNReal ι) {f : ℝ → ℝ} (hf : IsSampleIndepBinomialKLMGFBound f)
    {t : ℝ} (ht0 : 0 ≤ t) (htn : t < (n : ℝ)) :
    mgf (empiricalKLDiv n P) (multinomialMeasure n P) t ≤
      (f (t / (n : ℝ))) ^ (Fintype.card ι - 1) := by
  let e := Fintype.equivFin ι
  rw [mgf_empiricalKLDiv_map_equiv e n P t]
  exact mgf_empiricalKLDiv_fin_le_pow_of_isSampleIndepBinomialKLMGFBound hk hn (P.map e) hf
    ht0 htn

end MultinomialReduction

/-! ### Chernoff upper tail bound at optimal tilt -/

section TailBound

/-- Chernoff tail inequality at optimal tilt `t = n - (k - 1) / ε` (Theorem I.2):
given the Gamma-type MGF bound `(1 - t / n)^{-(k - 1)}` for `0 ≤ t < n` and `ε > (k - 1) / n`,
$$\Pr[V_{n, k, P} \ge \varepsilon] \le
e^{-n \varepsilon} \left(\frac{e \varepsilon n}{k - 1}\right)^{k - 1}.$$ -/
private theorem measureReal_empiricalKLDiv_ge_le_of_mgf_bound
    {ι : Type*} [Fintype ι] {n : ℕ} (hk : 2 ≤ Fintype.card ι) (hn : 1 ≤ n)
    (P : StdSimplex NNReal ι)
    (hmgf : ∀ {t : ℝ}, 0 ≤ t → t < (n : ℝ) →
      mgf (empiricalKLDiv n P) (multinomialMeasure n P) t ≤
        (1 / (1 - t / (n : ℝ))) ^ (Fintype.card ι - 1))
    {ε : ℝ} (hε : ((Fintype.card ι : ℝ) - 1) / (n : ℝ) < ε) :
    (multinomialMeasure n P).real {c | ε ≤ empiricalKLDiv n P c} ≤
      Real.exp (-(n : ℝ) * ε) *
        ((Real.exp 1 * ε * (n : ℝ)) / ((Fintype.card ι : ℝ) - 1)) ^ (Fintype.card ι - 1) := by
  have hprob := isProbabilityMeasure_multinomialMeasure n P
  let k : ℕ := Fintype.card ι
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_cast : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hk1_lt : (k : ℝ) - 1 < ε * (n : ℝ) := (div_lt_iff₀ hn_pos).mp hε
  have hε_pos : 0 < ε := by
    have h0 : 0 < ((k : ℝ) - 1) / (n : ℝ) := div_pos hk1_pos hn_pos
    linarith
  let t : ℝ := (n : ℝ) - ((k : ℝ) - 1) / ε
  have ht0 : 0 ≤ t := by
    dsimp only [t]
    have hle : ((k : ℝ) - 1) / ε ≤ (n : ℝ) := (div_le_iff₀ hε_pos).mpr (by linarith)
    linarith
  have htn : t < (n : ℝ) := by
    dsimp only [t]
    have hpos : 0 < ((k : ℝ) - 1) / ε := div_pos hk1_pos hε_pos
    linarith
  have hchernoff := ProbabilityTheory.measure_ge_le_exp_mul_mgf
    (μ := multinomialMeasure n P) (X := empiricalKLDiv n P) ε ht0
    (integrable_exp_mul_empiricalKLDiv n P t)
  have hstep : Real.exp (-t * ε) * mgf (empiricalKLDiv n P) (multinomialMeasure n P) t ≤
      Real.exp (-t * ε) * (1 / (1 - t / (n : ℝ))) ^ (k - 1) :=
    mul_le_mul_of_nonneg_left (hmgf ht0 htn) (Real.exp_nonneg _)
  have hexp_eq : Real.exp (-t * ε) = Real.exp (-(n : ℝ) * ε) * (Real.exp 1) ^ (k - 1) := by
    have harg : -t * ε = -(n : ℝ) * ε + ((k : ℝ) - 1) := by
      dsimp only [t]
      field_simp [hε_pos.ne']
      ring
    have hk1_nat : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    rw [harg, Real.exp_add, ← hk1_nat, ← mul_one ((k - 1 : ℕ) : ℝ), Real.exp_nat_mul]
  have hbase_eq : 1 / (1 - t / (n : ℝ)) = (ε * (n : ℝ)) / ((k : ℝ) - 1) := by
    have hden : 1 - t / (n : ℝ) = ((k : ℝ) - 1) / (ε * (n : ℝ)) := by
      dsimp only [t]
      field_simp [hn_pos.ne', hε_pos.ne']
      ring
    rw [hden, one_div_div]
  calc
    (multinomialMeasure n P).real {c | ε ≤ empiricalKLDiv n P c}
      ≤ Real.exp (-t * ε) * mgf (empiricalKLDiv n P) (multinomialMeasure n P) t := hchernoff
    _ ≤ Real.exp (-t * ε) * (1 / (1 - t / (n : ℝ))) ^ (k - 1) := hstep
    _ = Real.exp (-(n : ℝ) * ε) *
          ((Real.exp 1) ^ (k - 1) * ((ε * (n : ℝ)) / ((k : ℝ) - 1)) ^ (k - 1)) := by
        rw [hexp_eq, hbase_eq, mul_assoc]
    _ = Real.exp (-(n : ℝ) * ε) *
          ((Real.exp 1 * ε * (n : ℝ)) / ((k : ℝ) - 1)) ^ (k - 1) := by
        rw [← mul_pow, ← mul_div_assoc, ← mul_assoc]

/-- Corollary of the multinomial-to-binomial reduction and Chernoff tail bound
(Theorem I.2): if `f` is a sample-independent binomial KL MGF bound dominated by
`1 / (1 - x)` on `[0, 1)`, then `V_{n, k, P}` satisfies the finite-sample tail bound. -/
theorem measureReal_empiricalKLDiv_ge_le_of_isSampleIndepBinomialKLMGFBound
    {ι : Type*} [Fintype ι] {n : ℕ} (hk : 2 ≤ Fintype.card ι) (hn : 1 ≤ n)
    (P : StdSimplex NNReal ι) {f : ℝ → ℝ} (hf : IsSampleIndepBinomialKLMGFBound f)
    (hf_le : ∀ {x : ℝ}, 0 ≤ x → x < 1 → f x ≤ 1 / (1 - x))
    {ε : ℝ} (hε : ((Fintype.card ι : ℝ) - 1) / (n : ℝ) < ε) :
    (multinomialMeasure n P).real {c | ε ≤ empiricalKLDiv n P c} ≤
      Real.exp (-(n : ℝ) * ε) *
        ((Real.exp 1 * ε * (n : ℝ)) / ((Fintype.card ι : ℝ) - 1)) ^ (Fintype.card ι - 1) := by
  refine measureReal_empiricalKLDiv_ge_le_of_mgf_bound hk hn P (fun {t} ht0 htn ↦ ?_) hε
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hf_nn : 0 ≤ f (t / (n : ℝ)) :=
    zero_le_one.trans (one_le_of_isSampleIndepBinomialKLMGFBound hf
      (div_nonneg ht0 hn_pos.le) ((div_lt_one hn_pos).mpr htn))
  calc
    mgf (empiricalKLDiv n P) (multinomialMeasure n P) t
      ≤ (f (t / (n : ℝ))) ^ (Fintype.card ι - 1) :=
        mgf_empiricalKLDiv_le_pow_of_isSampleIndepBinomialKLMGFBound hk hn P hf ht0 htn
    _ ≤ (1 / (1 - t / (n : ℝ))) ^ (Fintype.card ι - 1) :=
        pow_le_pow_left₀ hf_nn (hf_le (div_nonneg ht0 hn_pos.le) ((div_lt_one hn_pos).mpr htn)) _

end TailBound

/-! ### Unconditional Theorems I.2 and I.3 -/

section UnconditionalBounds

/-- A finite type carrying a `StdSimplex NNReal ι` is nonempty. -/
private theorem card_pos_of_stdSimplex {ι : Type*} [Fintype ι] (P : StdSimplex NNReal ι) :
    1 ≤ Fintype.card ι := by
  by_contra h0
  have hcard0 : Fintype.card ι = 0 := by omega
  have hsum : ∑ i : ι, (P.weights i : ℝ) = 1 := sum_stdSimplex_weights_eq_one P
  have hempty : ∀ i : ι, False := (Fintype.card_eq_zero_iff.mp hcard0).false
  rw [Finset.sum_eq_zero (fun i _ ↦ (hempty i).elim)] at hsum
  exact one_ne_zero hsum.symm

/-- Theorem I.3: for any finite alphabet $\iota$ ($k = |\iota| \ge 1$),
sample size $n \in \mathbb{N}$, distribution $P \in \Delta(\iota)$, and $0 \le t < n$,
$$\mathbb{E}[\exp(t \cdot V_{n,k,P})] \le \left(\frac{1}{1 - t / n}\right)^{k - 1}.$$ -/
theorem mgf_empiricalKLDiv_le
    {ι : Type*} [Fintype ι] {n : ℕ}
    (P : StdSimplex NNReal ι) {t : ℝ} (ht0 : 0 ≤ t) (htn : t < (n : ℝ)) :
    mgf (empiricalKLDiv n P) (multinomialMeasure n P) t ≤
      (1 / (1 - t / (n : ℝ))) ^ (Fintype.card ι - 1) := by
  have hn : 1 ≤ n := Nat.pos_of_ne_zero (by rintro rfl; simp at htn; linarith)
  have hk_pos : 1 ≤ Fintype.card ι := card_pos_of_stdSimplex P
  rcases eq_or_lt_of_le hk_pos with hk1 | hk2
  · have heq1 : Fintype.card ι - 1 = 0 := by omega
    rw [heq1, pow_zero]
    let e : ι ≃ Fin 1 := Fintype.equivFinOfCardEq hk1.symm
    rw [mgf_empiricalKLDiv_map_equiv e n P t, mgf_empiricalKLDiv_eq_sum]
    have hsum1 : ∑ c ∈ Finset.piAntidiag (Finset.univ : Finset (Fin 1)) n,
        multinomialWeightReal (P.map e).weights c *
          Real.exp (t * empiricalKLDiv n (P.map e) c) = 1 := by
      calc
        ∑ c ∈ Finset.piAntidiag (Finset.univ : Finset (Fin 1)) n,
            multinomialWeightReal (P.map e).weights c *
              Real.exp (t * empiricalKLDiv n (P.map e) c)
          = ∑ c ∈ Finset.piAntidiag (Finset.univ : Finset (Fin 1)) n,
              multinomialWeightReal (P.map e).weights c := by
              refine Finset.sum_congr rfl fun c hc ↦ ?_
              rw [Finset.mem_piAntidiag] at hc
              rw [empiricalKLDiv_fin_one_eq_zero hn (P.map e) hc.1, mul_zero, Real.exp_zero,
                mul_one]
        _ = 1 := by convert sum_multinomialWeightReal_eq_one n (P.map e)
    exact hsum1.le
  · exact mgf_empiricalKLDiv_le_pow_of_isSampleIndepBinomialKLMGFBound hk2 hn P
      isSampleIndepBinomialKLMGFBound_inv_one_sub ht0 htn

/-- Likelihood-ratio formulation of Theorem I.3: for any finite
alphabet $\iota$, sample size $n \in \mathbb{N}$, distribution $P \in \Delta(\iota)$, and
$0 \le s < 1/2$,
$$\mathbb{E}[\exp(s \cdot 2 n V_{n,k,P})] \le (1 - 2 s)^{-(k - 1)}.$$ -/
theorem mgf_likelihoodRatioStat_le
    {ι : Type*} [Fintype ι] {n : ℕ}
    (P : StdSimplex NNReal ι) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1 / 2) :
    mgf (likelihoodRatioStat n P) (multinomialMeasure n P) s ≤
      (1 / (1 - 2 * s)) ^ (Fintype.card ι - 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hzero : ∀ c : ι → ℕ, likelihoodRatioStat 0 P c = 0 := fun c ↦ by
      simp [likelihoodRatioStat_def]
    have hmgf0 : mgf (likelihoodRatioStat 0 P) (multinomialMeasure 0 P) s = 1 := by
      simp [mgf, multinomialMeasure_zero, hzero]
    rw [hmgf0]
    exact one_le_pow₀ (one_le_one_div (by linarith) (by linarith))
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hmgf := mgf_empiricalKLDiv_le P (t := s * (2 * (n : ℝ))) (by positivity)
      (by nlinarith)
    have hfun : (fun c ↦ Real.exp (s * likelihoodRatioStat n P c)) =
        fun c ↦ Real.exp ((s * (2 * (n : ℝ))) * empiricalKLDiv n P c) := by
      ext c
      rw [likelihoodRatioStat_def]
      ring_nf
    have hdiv : s * (2 * (n : ℝ)) / (n : ℝ) = 2 * s := by
      field_simp [hn_pos.ne']
    rw [mgf, hfun]
    rw [mgf, hdiv] at hmgf
    exact hmgf

/-- Theorem I.2: for any finite alphabet $\iota$ with
$k = |\iota| \ge 1$, sample size $n \in \mathbb{N}$, $P \in \Delta(\iota)$, and
$\varepsilon > (k - 1)/n$,
$$\Pr[V_{n, k, P} \ge \varepsilon] \le
e^{-n \varepsilon} \left(\frac{e \varepsilon n}{k - 1}\right)^{k - 1}.$$ -/
theorem measureReal_empiricalKLDiv_ge_le
    {ι : Type*} [Fintype ι] {n : ℕ}
    (P : StdSimplex NNReal ι) {ε : ℝ} (hε : ((Fintype.card ι : ℝ) - 1) / (n : ℝ) < ε) :
    (multinomialMeasure n P).real {c | ε ≤ empiricalKLDiv n P c} ≤
      Real.exp (-(n : ℝ) * ε) *
        ((Real.exp 1 * ε * (n : ℝ)) / ((Fintype.card ι : ℝ) - 1)) ^ (Fintype.card ι - 1) := by
  have hk_pos : 1 ≤ Fintype.card ι := card_pos_of_stdSimplex P
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.cast_zero, div_zero] at hε
    have hkl0 : ∀ c : ι → ℕ, empiricalKLDiv 0 P c = 0 := fun c ↦ by
      simp [empiricalKLDiv_eq_sum]
    have hset : ({c | ε ≤ empiricalKLDiv 0 P c} : Set (ι → ℕ)) = ∅ := by
      ext c
      simp [hkl0 c, hε]
    rw [hset, measureReal_empty]
    simp only [Nat.cast_zero, neg_zero, zero_mul, Real.exp_zero, mul_zero, zero_div, one_mul]
    positivity
  · rcases eq_or_lt_of_le hk_pos with hk1 | hk2
    · have hε_pos : 0 < ε := by simpa [← hk1] using hε
      have hae_zero : empiricalKLDiv n P =ᵐ[multinomialMeasure n P] 0 := by
        have hsupp := (multinomialMeasure n P).support_mem_ae
        rw [support_multinomialMeasure] at hsupp
        filter_upwards [hsupp] with c hc
        let e : ι ≃ Fin 1 := Fintype.equivFinOfCardEq hk1.symm
        rw [Pi.zero_apply, ← empiricalKLDiv_map_equiv e n P c]
        refine empiricalKLDiv_fin_one_eq_zero hn (P.map e) ?_
        rw [Equiv.sum_comp e.symm c]
        exact hc.1
      have hset_ae : ({c | ε ≤ empiricalKLDiv n P c} : Set (ι → ℕ)) =ᵐ[multinomialMeasure n P]
          (∅ : Set (ι → ℕ)) := by
        filter_upwards [hae_zero] with c hc
        simp [hc, hε_pos]
      rw [measureReal_congr hset_ae, measureReal_empty]
      have hk_sub : Fintype.card ι - 1 = 0 := by omega
      rw [hk_sub, pow_zero, mul_one]
      exact Real.exp_nonneg _
    · exact measureReal_empiricalKLDiv_ge_le_of_isSampleIndepBinomialKLMGFBound hk2 hn P
        isSampleIndepBinomialKLMGFBound_inv_one_sub (fun _ _ ↦ le_rfl) hε

end UnconditionalBounds

end Papers.arxiv_1904_02291

end
