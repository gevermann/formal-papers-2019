module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Annalisa Cerquetti, "Exact Good-Turing
   characterization of the two-parameter Poisson-Dirichlet superpopulation model",
   arXiv:1901.09665, https://arxiv.org/abs/1901.09665. Original paper copyright (c) 2019 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.UniformOn
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import TauCeti.Probability.ConditionalProbability
public import TauCeti.Probability.Distributions.Categorical.Basic
public import TauCeti.Probability.Distributions.Multinomial.Marginal
import TauCeti.Probability.Distributions.Multinomial.Sampling

/-!
# Finite-Population Good-Turing Estimation and Size-Biased Reformulation

This module formalizes the finite-population foundations and exact Good-Turing discovery-probability
identities from Sections 1 and 2 of Annalisa Cerquetti, *Exact Good-Turing characterization of the
two-parameter Poisson-Dirichlet superpopulation model* (`arXiv:1901.09665v1`), proved in Lean with
standard axioms.

Given a finite population of `s` species with relative abundance vector
`p : Convexity.StdSimplex ℝ≥0 (Fin s)`, an independent sample `x : Fin n → Fin s` of size `n` has
product law `multinomialSampleMeasure n p`. We define the species abundances `sampleAbundance x j`,
the number of distinct observed species `distinctSpeciesCount x`, and the frequency-of-frequencies
counts `freqCount l x`, derive their marginal binomial laws and expectations, and formalize both
Good's (1953) uniform-species Bayesian model (`goodUniformJointMeasure n p`) and Cerquetti's
size-biased first-pick reformulation (`firstEncounteredSpecies`, `firstSpeciesFreq`,
`firstSpeciesCount`). We prove that the two formulations induce identical posterior distributions
and identical posterior expected discovery probabilities, yielding the exact Good-Turing ratio of
expected frequency counts as well as the algebraic smoothing identities of Favaro et al. (2016).

## Main declarations

* `Papers.arxiv_1901_09665.approxGoodTuringTotal`,
  `Papers.arxiv_1901_09665.turingPerSpecies`,
  `Papers.arxiv_1901_09665.favaroSmoothedCount`,
  `Papers.arxiv_1901_09665.approxGoodTuringTotal_favaroSmoothedCount`:
  approximated Good-Turing total and per-species estimators and Favaro et al. (2016)
  rising-factorial smoothing algebraic identities.
* `Papers.arxiv_1901_09665.multinomialSampleMeasure`,
  `Papers.arxiv_1901_09665.sampleAbundance`,
  `Papers.arxiv_1901_09665.distinctSpeciesCount`,
  `Papers.arxiv_1901_09665.freqCount`:
  i.i.d. categorical sample law and sample species-abundance statistics on `Fin n → Fin s`.
* `Papers.arxiv_1901_09665.hasLaw_sampleAbundance`,
  `Papers.arxiv_1901_09665.integral_distinctSpeciesCount`,
  `Papers.arxiv_1901_09665.integral_freqCount`:
  marginal binomial law of species abundances and exact expectations of `distinctSpeciesCount` and
  `freqCount`.
* `Papers.arxiv_1901_09665.goodUniformJointMeasure`,
  `Papers.arxiv_1901_09665.cond_goodUniformJointMeasure_real_fst_eq`:
  Good's (1953) joint measure pairing a uniformly chosen species with an independent multinomial
  sample, and its exact posterior species distribution given abundance `l`.
* `Papers.arxiv_1901_09665.firstEncounteredSpecies`,
  `Papers.arxiv_1901_09665.firstSpeciesFreq`,
  `Papers.arxiv_1901_09665.firstSpeciesCount`:
  Cerquetti's size-biased first-pick species index, relative frequency, and total sample abundance.
* `Papers.arxiv_1901_09665.cond_firstEncounteredSpecies_real_firstSpeciesCount_eq`,
  `Papers.arxiv_1901_09665.cond_firstSpeciesCount_real_firstEncounteredSpecies_eq`,
  `Papers.arxiv_1901_09665.cond_firstSpeciesCount_real_eq_cond_goodUniformJointMeasure`,
  `Papers.arxiv_1901_09665.cond_firstSpeciesCount_real_firstSpeciesFreq_eq`:
  shifted-binomial likelihood `Bin(n - 1, p_μ)` for additional occurrences of the first pick,
  exact posterior species and frequency laws, and posterior equivalence with Good's uniform-prior
  formulation.
* `Papers.arxiv_1901_09665.integral_firstSpeciesFreq_cond_eq_sum`,
  `Papers.arxiv_1901_09665.integral_firstSpeciesFreq_cond_eq_freqCount_ratio`,
  `Papers.arxiv_1901_09665.integral_firstSpeciesFreq_cond_eq_integral_goodUniformJointMeasure`:
  exact Good-Turing posterior expectation as a ratio of power sums and as `(l + 1) / (n + 1)` times
  the ratio of expected frequency counts in samples of size `n + 1` and `n`.

## Source correspondence

* Section 1, Eq. (1) — `approxGoodTuringTotal`
* Section 1, Eq. (2) — `favaroSmoothedCount`
* Section 1, Eq. (3) — `approxGoodTuringTotal_favaroSmoothedCount_unreduced`,
  `approxGoodTuringTotal_favaroSmoothedCount`
* Section 1, Eq. (4) — `hasLaw_sampleAbundance`, `measureReal_sampleAbundance_pos`,
  `integral_distinctSpeciesCount`, `integral_distinctSpeciesCount_eq_sub`
* Section 1, Eq. (5) — `measureReal_sampleAbundance_eq`, `integral_freqCount`
* Section 2, Good's uniform-prior model and size-biased reformulation —
  `goodUniformJointMeasure`, `cond_goodUniformJointMeasure_real_fst_eq`,
  `cond_firstEncounteredSpecies_real_firstSpeciesCount_eq`, `measureReal_firstSpeciesCount_eq`,
  `cond_firstSpeciesCount_real_firstEncounteredSpecies_eq`,
  `cond_firstSpeciesCount_real_eq_cond_goodUniformJointMeasure`,
  `cond_firstSpeciesCount_real_firstSpeciesFreq_eq`
* Section 2, Eq. (15) — `integral_firstSpeciesFreq_cond_eq_sum`,
  `integral_firstSpeciesFreq_cond_eq_freqCount_ratio`,
  `integral_weights_fst_cond_goodUniformJointMeasure_eq_sum`,
  `integral_weights_fst_cond_goodUniformJointMeasure_eq_freqCount_ratio`,
  `integral_firstSpeciesFreq_cond_eq_integral_goodUniformJointMeasure`
* Section 2, Eq. (16) — `turingPerSpecies`, `mul_turingPerSpecies_eq_approxGoodTuringTotal`

## Implementation notes

In Section 2 (unnumbered posterior display), writing the posterior event
`{firstSpeciesFreq = p_μ}` in terms of the single-species numerator `p_μ ^ l * (1 - p_μ) ^ (n - l)`
implicitly treats distinct species as having distinct population frequencies
(`Function.Injective p.weights`). We formalize both the general fibre-summed formula
(`cond_firstSpeciesCount_real_firstSpeciesFreq_eq_sum`) and the injective specialization
(`cond_firstSpeciesCount_real_firstSpeciesFreq_eq`), while the species posterior
(`cond_firstSpeciesCount_real_firstEncounteredSpecies_eq`) and the exact Good-Turing posterior
expectation (`integral_firstSpeciesFreq_cond_eq_sum`) hold without any injectivity assumption on
`p.weights`.
-/

public section

open Convexity Finset Function MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_1901_09665

/-! ### Section 1A: Approximated Good-Turing and Favaro et al. (2016) smoothing -/

/-- The approximated Good-Turing estimator `((l + 1) / n) * cNext` for the total probability mass
of all species observed `l` times in a sample of size `n`, expressed in terms of the count `cNext`
of species observed `l + 1` times. -/
noncomputable def approxGoodTuringTotal (n l : ℕ) (cNext : ℝ) : ℝ :=
  ((l + 1 : ℝ) / (n : ℝ)) * cNext

/-- Explicit formula for `approxGoodTuringTotal`. -/
theorem approxGoodTuringTotal_def (n l : ℕ) (cNext : ℝ) :
    approxGoodTuringTotal n l cNext = ((l + 1 : ℝ) / (n : ℝ)) * cNext := by
  rfl

@[simp, grind =]
theorem approxGoodTuringTotal_zero_left (l : ℕ) (cNext : ℝ) :
    approxGoodTuringTotal 0 l cNext = 0 := by
  simp [approxGoodTuringTotal_def]

@[simp, grind =]
theorem approxGoodTuringTotal_zero_right (n l : ℕ) :
    approxGoodTuringTotal n l 0 = 0 := by
  simp [approxGoodTuringTotal_def]

@[simp, grind =]
theorem approxGoodTuringTotal_eq_zero_iff {n l : ℕ} {cNext : ℝ} :
    approxGoodTuringTotal n l cNext = 0 ↔ n = 0 ∨ cNext = 0 := by
  rw [approxGoodTuringTotal_def, mul_eq_zero, div_eq_zero_iff]
  have hl : (l + 1 : ℝ) ≠ 0 := by positivity
  simp [hl]

/-- Turing's empirical per-species discovery-probability estimator `((l + 1) / n) * (cNext / cCurr)`
for a single species observed `l` times in a sample of size `n`, given empirical frequency counts
`cCurr` and `cNext` at multiplicities `l` and `l + 1`. -/
noncomputable def turingPerSpecies (n l : ℕ) (cCurr cNext : ℝ) : ℝ :=
  ((l + 1 : ℝ) / (n : ℝ)) * (cNext / cCurr)

/-- Explicit formula for `turingPerSpecies`. -/
theorem turingPerSpecies_def (n l : ℕ) (cCurr cNext : ℝ) :
    turingPerSpecies n l cCurr cNext = ((l + 1 : ℝ) / (n : ℝ)) * (cNext / cCurr) := by
  rfl

@[simp, grind =]
theorem turingPerSpecies_zero_left (l : ℕ) (cCurr cNext : ℝ) :
    turingPerSpecies 0 l cCurr cNext = 0 := by
  simp [turingPerSpecies_def]

@[simp, grind =]
theorem turingPerSpecies_zero_curr (n l : ℕ) (cNext : ℝ) :
    turingPerSpecies n l 0 cNext = 0 := by
  simp [turingPerSpecies_def]

@[simp, grind =]
theorem turingPerSpecies_zero_next (n l : ℕ) (cCurr : ℝ) :
    turingPerSpecies n l cCurr 0 = 0 := by
  simp [turingPerSpecies_def]

@[simp, grind =]
theorem turingPerSpecies_eq_zero_iff {n l : ℕ} {cCurr cNext : ℝ} :
    turingPerSpecies n l cCurr cNext = 0 ↔ n = 0 ∨ cNext = 0 ∨ cCurr = 0 := by
  rw [turingPerSpecies_def, mul_eq_zero, div_eq_zero_iff, div_eq_zero_iff]
  have hl : (l + 1 : ℝ) ≠ 0 := by positivity
  simp [hl]

/-- Multiplying the per-species Turing estimator by a nonzero count `cCurr` of species seen `l`
times recovers the approximated Good-Turing total discovery-probability estimator. -/
theorem mul_turingPerSpecies_eq_approxGoodTuringTotal (n l : ℕ) {cCurr : ℝ} (hc : cCurr ≠ 0)
    (cNext : ℝ) :
    cCurr * turingPerSpecies n l cCurr cNext = approxGoodTuringTotal n l cNext := by
  rw [turingPerSpecies_def, approxGoodTuringTotal_def, ← mul_assoc, mul_comm cCurr, mul_assoc,
    mul_div_cancel₀ _ hc]

/-- The Favaro et al. (2016) smoothed frequency count `(α * (1 - α)_{l - 1} / l!) * k_n` for
multiplicity `l ≥ 1`, motivated by two-parameter Poisson-Dirichlet priors with discount parameter
`α` and `k_n` distinct observed species. -/
noncomputable def favaroSmoothedCount (α k_n : ℝ) (l : ℕ) : ℝ :=
  (α * (ascPochhammer ℝ (l - 1)).eval (1 - α) / (l.factorial : ℝ)) * k_n

/-- Explicit formula for `favaroSmoothedCount`. -/
theorem favaroSmoothedCount_def (α k_n : ℝ) (l : ℕ) :
    favaroSmoothedCount α k_n l =
      (α * (ascPochhammer ℝ (l - 1)).eval (1 - α) / (l.factorial : ℝ)) * k_n := by
  rfl

@[simp, grind =]
theorem favaroSmoothedCount_zero_alpha (k_n : ℝ) (l : ℕ) :
    favaroSmoothedCount 0 k_n l = 0 := by
  simp [favaroSmoothedCount_def]

@[simp, grind =]
theorem favaroSmoothedCount_zero_species (α : ℝ) (l : ℕ) :
    favaroSmoothedCount α 0 l = 0 := by
  simp [favaroSmoothedCount_def]

@[simp, grind =]
theorem favaroSmoothedCount_one (α k_n : ℝ) :
    favaroSmoothedCount α k_n 1 = α * k_n := by
  simp [favaroSmoothedCount_def]

/-- Evaluation of `favaroSmoothedCount` at shifted multiplicity `l + 1`. -/
theorem favaroSmoothedCount_succ (α k_n : ℝ) (l : ℕ) :
    favaroSmoothedCount α k_n (l + 1) =
      (α * (ascPochhammer ℝ l).eval (1 - α) / ((l + 1).factorial : ℝ)) * k_n := by
  simp [favaroSmoothedCount_def]

/-- Substituting the Favaro et al. (2016) smoothed count at multiplicity `l + 1` into the
approximated Good-Turing total estimator yields the unreduced rising-factorial expression before
canceling `l + 1` against `(l + 1)!`. -/
theorem approxGoodTuringTotal_favaroSmoothedCount_unreduced (n l : ℕ) (α k_n : ℝ) :
    approxGoodTuringTotal n l (favaroSmoothedCount α k_n (l + 1)) =
      ((l + 1 : ℝ) / (n : ℝ)) *
        (α * (ascPochhammer ℝ l).eval (1 - α) * k_n / ((l + 1).factorial : ℝ)) := by
  rw [approxGoodTuringTotal_def, favaroSmoothedCount_def]
  simp only [Nat.add_sub_cancel]
  ring

/-- Substituting the Favaro et al. (2016) smoothed count at multiplicity `l + 1` into the
approximated Good-Turing total estimator simplifies to `(k_n / n) * (α * (1 - α)_l / l!)`. -/
theorem approxGoodTuringTotal_favaroSmoothedCount (n l : ℕ) (α k_n : ℝ) :
    approxGoodTuringTotal n l (favaroSmoothedCount α k_n (l + 1)) =
      (k_n / (n : ℝ)) * (α * (ascPochhammer ℝ l).eval (1 - α) / (l.factorial : ℝ)) := by
  rw [approxGoodTuringTotal_favaroSmoothedCount_unreduced, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_add_one]
  have hl : (l : ℝ) + 1 ≠ 0 := by positivity
  set P := (ascPochhammer ℝ l).eval (1 - α)
  calc
    (((l : ℝ) + 1) / (n : ℝ)) * (α * P * k_n / (((l : ℝ) + 1) * (l.factorial : ℝ))) =
        (((l : ℝ) + 1) * (α * P * k_n)) / (((l : ℝ) + 1) * ((n : ℝ) * (l.factorial : ℝ))) := by
      rw [div_mul_div_comm]
      congr 1
      ring
    _ = (α * P * k_n) / ((n : ℝ) * (l.factorial : ℝ)) := mul_div_mul_left _ _ hl
    _ = (k_n / (n : ℝ)) * (α * P / (l.factorial : ℝ)) := by
      rw [div_mul_div_comm]
      congr 1
      ring

/-! ### Section 1B: Finite `s`-species multinomial sampling -/

/-- The joint probability measure on ordered samples `Fin n → Fin s` of size `n` drawn
independently with replacement from the `s`-species categorical distribution `p`. -/
noncomputable def multinomialSampleMeasure {s : ℕ} (n : ℕ)
    (p : StdSimplex ℝ≥0 (Fin s)) : Measure (Fin n → Fin s) :=
  Measure.pi fun _ : Fin n ↦ TauCeti.Probability.categoricalMeasure p

/-- Explicit product-measure definition of `multinomialSampleMeasure`. -/
theorem multinomialSampleMeasure_def {s : ℕ} (n : ℕ) (p : StdSimplex ℝ≥0 (Fin s)) :
    multinomialSampleMeasure n p =
      Measure.pi fun _ : Fin n ↦ TauCeti.Probability.categoricalMeasure p := by
  rfl

/-- An `n`-step i.i.d. categorical sample measure is a probability measure for every sample size
`n` and simplex vector `p`. -/
instance instIsProbabilityMeasureMultinomialSampleMeasure {s : ℕ} (n : ℕ)
    (p : StdSimplex ℝ≥0 (Fin s)) :
    IsProbabilityMeasure (multinomialSampleMeasure n p) := by
  rw [multinomialSampleMeasure_def]
  infer_instance

@[simp, grind =]
theorem multinomialSampleMeasure_singleton {s n : ℕ} (p : StdSimplex ℝ≥0 (Fin s))
    (x : Fin n → Fin s) :
    multinomialSampleMeasure n p {x} = ∏ i : Fin n, (p.weights (x i) : ℝ≥0∞) := by
  simp [multinomialSampleMeasure_def]

/-- The probability of observing an exact ordered sequence `x : Fin n → Fin s` under
`multinomialSampleMeasure n p` is the product of the corresponding species weights. -/
@[simp, grind =]
theorem multinomialSampleMeasure_real_singleton {s n : ℕ} (p : StdSimplex ℝ≥0 (Fin s))
    (x : Fin n → Fin s) :
    (multinomialSampleMeasure n p).real {x} = ∏ i : Fin n, (p.weights (x i) : ℝ) := by
  rw [measureReal_def, multinomialSampleMeasure_singleton, ENNReal.toReal_prod]
  simp

/-- The empirical abundance `N_{j, n}` of species `j` in an ordered sample `x : Fin n → Fin s`,
counting the sample positions at which species `j` occurs. -/
def sampleAbundance {s n : ℕ} (x : Fin n → Fin s) (j : Fin s) : ℕ :=
  #{i : Fin n | x i = j}

/-- Explicit finset-cardinality definition of `sampleAbundance`. -/
theorem sampleAbundance_def {s n : ℕ} (x : Fin n → Fin s) (j : Fin s) :
    sampleAbundance x j = #{i : Fin n | x i = j} := by
  rfl

@[simp, grind =]
theorem sampleAbundance_zero {s : ℕ} (x : Fin 0 → Fin s) (j : Fin s) :
    sampleAbundance x j = 0 := by
  simp [sampleAbundance_def]

@[simp]
theorem sampleAbundance_const {s n : ℕ} (c j : Fin s) :
    sampleAbundance (fun _ : Fin n ↦ c) j = if c = j then n else 0 := by
  rw [sampleAbundance_def]
  split_ifs with h <;> simp [h]

@[simp, grind =]
theorem sampleAbundance_eq_zero_iff {s n : ℕ} {x : Fin n → Fin s} {j : Fin s} :
    sampleAbundance x j = 0 ↔ ∀ i : Fin n, x i ≠ j := by
  simp [sampleAbundance_def, Finset.filter_eq_empty_iff]

@[simp, grind =]
theorem sampleAbundance_pos_iff {s n : ℕ} {x : Fin n → Fin s} {j : Fin s} :
    0 < sampleAbundance x j ↔ ∃ i : Fin n, x i = j := by
  simp [sampleAbundance_def, Finset.card_pos, Finset.Nonempty]

/-- Every species abundance in a sample of size `n` is bounded above by `n`. -/
theorem sampleAbundance_le {s n : ℕ} (x : Fin n → Fin s) (j : Fin s) :
    sampleAbundance x j ≤ n := by
  rw [sampleAbundance_def]
  exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)

/-- Summing the sample abundances across all `s` species recovers the total sample size `n`. -/
@[simp]
theorem sum_sampleAbundance {s n : ℕ} (x : Fin n → Fin s) :
    ∑ j : Fin s, sampleAbundance x j = n := by
  simp_rw [sampleAbundance_def, Finset.card_filter]
  rw [Finset.sum_comm]
  simp

/-- The number `K_n` of distinct species observed at least once in `x : Fin n → Fin s`. -/
def distinctSpeciesCount {s n : ℕ} (x : Fin n → Fin s) : ℕ :=
  #{j : Fin s | 0 < sampleAbundance x j}

/-- Explicit finset-cardinality definition of `distinctSpeciesCount`. -/
theorem distinctSpeciesCount_def {s n : ℕ} (x : Fin n → Fin s) :
    distinctSpeciesCount x = #{j : Fin s | 0 < sampleAbundance x j} := by
  rfl

@[simp, grind =]
theorem distinctSpeciesCount_zero_samples {s : ℕ} (x : Fin 0 → Fin s) :
    distinctSpeciesCount x = 0 := by
  simp [distinctSpeciesCount_def]

@[simp, grind =]
theorem distinctSpeciesCount_zero_species {n : ℕ} (x : Fin n → Fin 0) :
    distinctSpeciesCount x = 0 := by
  rw [distinctSpeciesCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro j
  exact Fin.elim0 j

@[simp, grind =]
theorem distinctSpeciesCount_eq_zero_iff {s n : ℕ} {x : Fin n → Fin s} :
    distinctSpeciesCount x = 0 ↔ s = 0 ∨ n = 0 := by
  rw [distinctSpeciesCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h
    by_contra hsn
    push Not at hsn
    have hn' : 0 < n := Nat.pos_of_ne_zero hsn.2
    exact (h (Finset.mem_univ (x ⟨0, hn'⟩)))
      (sampleAbundance_pos_iff.mpr ⟨⟨0, hn'⟩, rfl⟩)
  · rintro (rfl | rfl) j _
    · exact Fin.elim0 j
    · simp

@[simp, grind =]
theorem distinctSpeciesCount_pos_iff {s n : ℕ} {x : Fin n → Fin s} :
    0 < distinctSpeciesCount x ↔ 0 < s ∧ 0 < n := by
  rw [Nat.pos_iff_ne_zero, Nat.pos_iff_ne_zero, Nat.pos_iff_ne_zero, ← not_or, not_iff_not,
    distinctSpeciesCount_eq_zero_iff]

/-- The number of distinct observed species never exceeds the population richness `s`. -/
theorem distinctSpeciesCount_le_species {s n : ℕ} (x : Fin n → Fin s) :
    distinctSpeciesCount x ≤ s := by
  rw [distinctSpeciesCount_def]
  exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin s)

/-- The number of distinct observed species never exceeds the sample size `n`. -/
theorem distinctSpeciesCount_le_samples {s n : ℕ} (x : Fin n → Fin s) :
    distinctSpeciesCount x ≤ n := by
  calc
    distinctSpeciesCount x = ∑ j : Fin s, if 0 < sampleAbundance x j then 1 else 0 := by
      rw [distinctSpeciesCount_def, Finset.card_filter]
    _ ≤ ∑ j : Fin s, sampleAbundance x j := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      split_ifs with hj
      · exact hj
      · exact Nat.zero_le _
    _ = n := sum_sampleAbundance x

/-- The frequency-of-frequencies count `C_{l, n}` giving the number of species observed with exact
multiplicity `l` in the sample `x : Fin n → Fin s`. -/
def freqCount {s n : ℕ} (l : ℕ) (x : Fin n → Fin s) : ℕ :=
  #{j : Fin s | sampleAbundance x j = l}

/-- Explicit finset-cardinality definition of `freqCount`. -/
theorem freqCount_def {s n : ℕ} (l : ℕ) (x : Fin n → Fin s) :
    freqCount l x = #{j : Fin s | sampleAbundance x j = l} := by
  rfl

@[simp, grind =]
theorem freqCount_eq_zero_iff {s n l : ℕ} {x : Fin n → Fin s} :
    freqCount l x = 0 ↔ ∀ j : Fin s, sampleAbundance x j ≠ l := by
  simp [freqCount_def, Finset.filter_eq_empty_iff]

@[simp, grind =]
theorem freqCount_pos_iff {s n l : ℕ} {x : Fin n → Fin s} :
    0 < freqCount l x ↔ ∃ j : Fin s, sampleAbundance x j = l := by
  simp [freqCount_def, Finset.card_pos, Finset.Nonempty]

/-- No species can occur more than `n` times in a sample of size `n`. -/
theorem freqCount_eq_zero_of_gt {s n l : ℕ} (hl : n < l) (x : Fin n → Fin s) :
    freqCount l x = 0 := by
  rw [freqCount_eq_zero_iff]
  intro j
  have hj := sampleAbundance_le x j
  omega

/-- Summing the frequency counts `C_{l, n}` over `l ∈ {1, ..., n}` yields the number `K_n` of
distinct observed species. -/
@[simp]
theorem sum_freqCount_Icc {s n : ℕ} (x : Fin n → Fin s) :
    ∑ l ∈ Finset.Icc 1 n, freqCount l x = distinctSpeciesCount x := by
  simp_rw [freqCount_def, distinctSpeciesCount_def, Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj : sampleAbundance x j ≤ n := sampleAbundance_le x j
  by_cases hpos : 0 < sampleAbundance x j
  · have hmem : sampleAbundance x j ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨hpos, hj⟩
    rw [Finset.sum_eq_single (sampleAbundance x j)]
    · simp [hpos]
    · intro l _ hne
      simp [hne.symm]
    · intro hnot
      exact absurd hmem hnot
  · rw [Finset.sum_eq_zero]
    · simp [hpos]
    · intro l hl
      have hl1 : 1 ≤ l := (Finset.mem_Icc.mp hl).1
      have hne : sampleAbundance x j ≠ l := by omega
      simp [hne]

/-- Summing the frequency counts `C_{l, n}` over `l ∈ {0, ..., n}` counts all `s` population
species. -/
@[simp]
theorem sum_freqCount_Iic {s n : ℕ} (x : Fin n → Fin s) :
    ∑ l ∈ Finset.Iic n, freqCount l x = s := by
  simp_rw [freqCount_def, Finset.card_filter]
  rw [Finset.sum_comm]
  have hterm (j : Fin s) :
      (∑ l ∈ Finset.Iic n, if sampleAbundance x j = l then 1 else 0) = 1 := by
    have hmem : sampleAbundance x j ∈ Finset.Iic n := Finset.mem_Iic.mpr (sampleAbundance_le x j)
    rw [Finset.sum_eq_single (sampleAbundance x j)]
    · simp
    · intro l _ hne
      simp [hne.symm]
    · intro hnot
      exact absurd hmem hnot
  simp [hterm]

/-- Weighting each multiplicity `l ∈ {1, ..., n}` by `freqCount l x` recovers the sample size
`n`. -/
@[simp]
theorem sum_mul_freqCount_Icc {s n : ℕ} (x : Fin n → Fin s) :
    ∑ l ∈ Finset.Icc 1 n, l * freqCount l x = n := by
  calc
    ∑ l ∈ Finset.Icc 1 n, l * freqCount l x =
        ∑ l ∈ Finset.Icc 1 n, ∑ j : Fin s, if sampleAbundance x j = l then l else 0 := by
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [freqCount_def, Finset.card_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> simp
    _ = ∑ j : Fin s, ∑ l ∈ Finset.Icc 1 n, if sampleAbundance x j = l then l else 0 :=
      Finset.sum_comm
    _ = ∑ j : Fin s, sampleAbundance x j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj : sampleAbundance x j ≤ n := sampleAbundance_le x j
      by_cases hpos : 0 < sampleAbundance x j
      · have hmem : sampleAbundance x j ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨hpos, hj⟩
        rw [Finset.sum_eq_single (sampleAbundance x j)]
        · simp
        · intro l _ hne
          simp [hne.symm]
        · intro hnot
          exact absurd hmem hnot
      · have hz : sampleAbundance x j = 0 := by omega
        simp [hz]
    _ = n := sum_sampleAbundance x

/-- The joint vector of species abundances `sampleAbundance x : Fin s → ℕ` under
`multinomialSampleMeasure n p` has the `n`-trial multinomial law `multinomialMeasure n p`. -/
theorem hasLaw_multinomialMeasure_sampleAbundance {s : ℕ} (n : ℕ)
    (p : StdSimplex ℝ≥0 (Fin s)) :
    HasLaw (fun x : Fin n → Fin s ↦ sampleAbundance x)
      (TauCeti.Probability.multinomialMeasure n p) (multinomialSampleMeasure n p) := by
  refine ⟨(measurable_of_finite _).aemeasurable, ?_⟩
  have hfun :
      (fun x : Fin n → Fin s ↦ sampleAbundance x) =
        fun x j ↦ #{i : Fin n | x i = j} := by
    funext x j
    rfl
  rw [multinomialSampleMeasure_def, hfun,
    TauCeti.Probability.map_card_filter_pi_categoricalMeasure (J := Fin n) p, Fintype.card_fin]

/-- Each individual species abundance `sampleAbundance x j` has the marginal binomial law
`Bin(n, p.multinomialCellProbability j)` under `multinomialSampleMeasure n p`. -/
theorem hasLaw_sampleAbundance {s : ℕ} (n : ℕ) (p : StdSimplex ℝ≥0 (Fin s)) (j : Fin s) :
    HasLaw (fun x : Fin n → Fin s ↦ sampleAbundance x j)
      (ProbabilityTheory.binomial n (p.multinomialCellProbability j))
      (multinomialSampleMeasure n p) := by
  have heval :
      HasLaw (fun k : Fin s → ℕ ↦ k j)
        (ProbabilityTheory.binomial n (p.multinomialCellProbability j))
        (TauCeti.Probability.multinomialMeasure n p) :=
    ⟨(measurable_pi_apply j).aemeasurable, TauCeti.Probability.map_eval_multinomialMeasure n p j⟩
  simpa [Function.comp_def] using heval.comp (hasLaw_multinomialMeasure_sampleAbundance n p)

/-- The probability that species `j` occurs exactly `l` times in a sample of size `n` is given by
the binomial mass `n.choose l * p_j ^ l * (1 - p_j) ^ (n - l)`. -/
theorem measureReal_sampleAbundance_eq {s : ℕ} (n l : ℕ) (p : StdSimplex ℝ≥0 (Fin s))
    (j : Fin s) :
    (multinomialSampleMeasure n p).real {x | sampleAbundance x j = l} =
      (n.choose l : ℝ) * (p.weights j : ℝ) ^ l * (1 - (p.weights j : ℝ)) ^ (n - l) := by
  have hpre :
      {x : Fin n → Fin s | sampleAbundance x j = l} =
        (fun x : Fin n → Fin s ↦ sampleAbundance x j) ⁻¹' {l} := rfl
  rw [hpre, ← map_measureReal_apply (measurable_of_finite _) (measurableSet_singleton l),
    (hasLaw_sampleAbundance n p j).map_eq, ProbabilityTheory.binomial_real_singleton,
    StdSimplex.coe_multinomialCellProbability]

/-- The probability that species `j` is observed at least once in a sample of size `n` equals
`1 - (1 - p_j) ^ n`. -/
theorem measureReal_sampleAbundance_pos {s : ℕ} (n : ℕ) (p : StdSimplex ℝ≥0 (Fin s))
    (j : Fin s) :
    (multinomialSampleMeasure n p).real {x | 0 < sampleAbundance x j} =
      1 - (1 - (p.weights j : ℝ)) ^ n := by
  have hcompl :
      {x : Fin n → Fin s | 0 < sampleAbundance x j} =
        {x : Fin n → Fin s | sampleAbundance x j = 0}ᶜ := by
    ext x
    simp [Nat.pos_iff_ne_zero]
  rw [hcompl, probReal_compl_eq_one_sub MeasurableSet.of_discrete, measureReal_sampleAbundance_eq]
  simp

/-- The expected number of distinct species in a multinomial sample of size `n` is
`∑ j, (1 - (1 - p_j) ^ n)`. -/
theorem integral_distinctSpeciesCount {s : ℕ} (n : ℕ) (p : StdSimplex ℝ≥0 (Fin s)) :
    ∫ x, (distinctSpeciesCount x : ℝ) ∂(multinomialSampleMeasure n p) =
      ∑ j : Fin s, (1 - (1 - (p.weights j : ℝ)) ^ n) := by
  have hind (x : Fin n → Fin s) :
      (distinctSpeciesCount x : ℝ) =
        ∑ j : Fin s,
          ({x' : Fin n → Fin s | 0 < sampleAbundance x' j}.indicator (fun _ ↦ (1 : ℝ)) x) := by
    rw [distinctSpeciesCount_def, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Set.indicator_apply]
  simp_rw [hind]
  rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_indicator_const _ MeasurableSet.of_discrete, smul_eq_mul, mul_one,
    measureReal_sampleAbundance_pos]

/-- Subtracting the non-discovery probabilities `(1 - p_j) ^ n` from the total richness `s` gives
the expected number of distinct observed species. -/
theorem integral_distinctSpeciesCount_eq_sub {s : ℕ} (n : ℕ) (p : StdSimplex ℝ≥0 (Fin s)) :
    ∫ x, (distinctSpeciesCount x : ℝ) ∂(multinomialSampleMeasure n p) =
      (s : ℝ) - ∑ j : Fin s, (1 - (p.weights j : ℝ)) ^ n := by
  rw [integral_distinctSpeciesCount, Finset.sum_sub_distrib]
  simp

/-- The expected number of species represented `l` times in a multinomial sample of size `n` is
`∑ j, n.choose l * p_j ^ l * (1 - p_j) ^ (n - l)`. -/
theorem integral_freqCount {s : ℕ} (n l : ℕ) (p : StdSimplex ℝ≥0 (Fin s)) :
    ∫ x, (freqCount l x : ℝ) ∂(multinomialSampleMeasure n p) =
      ∑ j : Fin s,
        (n.choose l : ℝ) * (p.weights j : ℝ) ^ l * (1 - (p.weights j : ℝ)) ^ (n - l) := by
  have hind (x : Fin n → Fin s) :
      (freqCount l x : ℝ) =
        ∑ j : Fin s,
          ({x' : Fin n → Fin s | sampleAbundance x' j = l}.indicator (fun _ ↦ (1 : ℝ)) x) := by
    rw [freqCount_def, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Set.indicator_apply]
  simp_rw [hind]
  rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_indicator_const _ MeasurableSet.of_discrete, smul_eq_mul, mul_one,
    measureReal_sampleAbundance_eq]

/-! ### Section 2A: Good's (1953) uniform-species joint model -/

private lemma cond_real_apply_discrete {Ω : Type*} [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
    (μ : Measure Ω) (s t : Set Ω) :
    (μ[|s]).real t = μ.real (s ∩ t) / μ.real s := by
  rw [measureReal_def, ProbabilityTheory.cond_apply MeasurableSet.of_discrete, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def, div_eq_inv_mul]

private lemma integral_comp_fin {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] (ν : Measure Ω) [IsFiniteMeasure ν] {s : ℕ}
    (f : Ω → Fin s) (g : Fin s → ℝ) :
    ∫ ω, g (f ω) ∂ν = ∑ j : Fin s, ν.real {ω | f ω = j} * g j := by
  have hdecomp (ω : Ω) :
      g (f ω) = ∑ j : Fin s, ({ω' : Ω | f ω' = j}.indicator (fun _ ↦ g j) ω) := by
    rw [Finset.sum_eq_single (f ω)]
    · simp
    · intro j _ hne
      simp [hne.symm]
    · simp
  simp_rw [hdecomp]
  rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_indicator_const _ MeasurableSet.of_discrete, smul_eq_mul]

private lemma nonempty_of_measure_ne_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {A : Set Ω} (hA : μ A ≠ 0) : A.Nonempty := by
  rw [Set.nonempty_iff_ne_empty]
  rintro rfl
  exact hA measure_empty

private lemma uniformOn_univ_real_singleton {s : ℕ} (j : Fin s) :
    (ProbabilityTheory.uniformOn (Set.univ : Set (Fin s))).real {j} = 1 / (s : ℝ) := by
  rw [measureReal_def, ProbabilityTheory.uniformOn_univ, Measure.count_singleton, Fintype.card_fin,
    ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_natCast]

/-- Good's (1953) joint probability measure on `Fin s × (Fin n → Fin s)` selecting a focal species
uniformly from `Fin s` and independently drawing an `n`-step categorical sample with replacement
from `p`. -/
noncomputable def goodUniformJointMeasure {s : ℕ} (n : ℕ)
    (p : StdSimplex ℝ≥0 (Fin s)) : Measure (Fin s × (Fin n → Fin s)) :=
  (ProbabilityTheory.uniformOn Set.univ).prod (multinomialSampleMeasure n p)

/-- Explicit product-measure definition of `goodUniformJointMeasure`. -/
theorem goodUniformJointMeasure_def {s : ℕ} (n : ℕ) (p : StdSimplex ℝ≥0 (Fin s)) :
    goodUniformJointMeasure n p =
      (ProbabilityTheory.uniformOn Set.univ).prod (multinomialSampleMeasure n p) := by
  rfl

/-- Good's joint measure is a probability measure for every simplex vector `p` and sample size
`n`. -/
instance instIsProbabilityMeasureGoodUniformJointMeasure {s : ℕ} (n : ℕ)
    (p : StdSimplex ℝ≥0 (Fin s)) :
    IsProbabilityMeasure (goodUniformJointMeasure n p) := by
  have : Nonempty (Fin s) := p.nonempty
  rw [goodUniformJointMeasure_def]
  infer_instance

@[simp, grind =]
theorem goodUniformJointMeasure_singleton {s n : ℕ} (p : StdSimplex ℝ≥0 (Fin s))
    (ω : Fin s × (Fin n → Fin s)) :
    goodUniformJointMeasure n p {ω} =
      (∏ i : Fin n, (p.weights (ω.2 i) : ℝ≥0∞)) / (s : ℝ≥0∞) := by
  have hprod : ({ω} : Set (Fin s × (Fin n → Fin s))) = {ω.1} ×ˢ {ω.2} := by
    ext ⟨j, x⟩
    simp [Prod.ext_iff]
  rw [goodUniformJointMeasure_def, hprod, Measure.prod_prod, ProbabilityTheory.uniformOn_univ,
    Measure.count_singleton, Fintype.card_fin, multinomialSampleMeasure_singleton,
    ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, mul_one]

@[simp, grind =]
theorem goodUniformJointMeasure_real_singleton {s n : ℕ} (p : StdSimplex ℝ≥0 (Fin s))
    (ω : Fin s × (Fin n → Fin s)) :
    (goodUniformJointMeasure n p).real {ω} =
      (∏ i : Fin n, (p.weights (ω.2 i) : ℝ)) / (s : ℝ) := by
  rw [measureReal_def, goodUniformJointMeasure_singleton, ENNReal.toReal_div,
    ENNReal.toReal_prod, ENNReal.toReal_natCast]
  simp

private lemma goodUniformJointMeasure_real_inter_fst {s n l : ℕ}
    (p : StdSimplex ℝ≥0 (Fin s)) (μ : Fin s) :
    (goodUniformJointMeasure n p).real
        ({ω | sampleAbundance ω.2 ω.1 = l} ∩ {ω | ω.1 = μ}) =
      ((n.choose l : ℝ) / (s : ℝ)) *
        ((p.weights μ : ℝ) ^ l * (1 - (p.weights μ : ℝ)) ^ (n - l)) := by
  have hset :
      ({ω : Fin s × (Fin n → Fin s) | sampleAbundance ω.2 ω.1 = l} ∩ {ω | ω.1 = μ}) =
        ({μ} : Set (Fin s)) ×ˢ {x : Fin n → Fin s | sampleAbundance x μ = l} := by
    ext ⟨j, x⟩
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_singleton_iff]
    grind
  rw [hset, goodUniformJointMeasure_def, measureReal_def, Measure.prod_prod, ENNReal.toReal_mul,
    ← measureReal_def, ← measureReal_def, uniformOn_univ_real_singleton,
    measureReal_sampleAbundance_eq]
  ring

/-- Under Good's uniform-species joint law, the marginal probability that the uniformly chosen
focal species occurs `l` times in the sample equals `(1 / s)` times the expected frequency count
`((n.choose l) / s) * ∑ j, p_j ^ l * (1 - p_j) ^ (n - l)`. -/
theorem measureReal_goodUniformJointMeasure_sampleAbundance_eq {s n l : ℕ}
    (p : StdSimplex ℝ≥0 (Fin s)) :
    (goodUniformJointMeasure n p).real {ω | sampleAbundance ω.2 ω.1 = l} =
      ((n.choose l : ℝ) / (s : ℝ)) *
        ∑ j : Fin s, (p.weights j : ℝ) ^ l * (1 - (p.weights j : ℝ)) ^ (n - l) := by
  have hunion :
      {ω : Fin s × (Fin n → Fin s) | sampleAbundance ω.2 ω.1 = l} =
        ⋃ j : Fin s, ({ω | sampleAbundance ω.2 ω.1 = l} ∩ {ω | ω.1 = j}) := by
    ext ⟨j, x⟩
    simp
  have hdisj :
      Pairwise (Disjoint on fun j : Fin s ↦
        ({ω : Fin s × (Fin n → Fin s) | sampleAbundance ω.2 ω.1 = l} ∩ {ω | ω.1 = j})) := by
    intro i j hij
    refine Set.disjoint_left.mpr fun ω hωi hωj ↦ hij ?_
    exact hωi.2.symm.trans hωj.2
  rw [hunion, measureReal_iUnion_fintype hdisj (fun _ ↦ MeasurableSet.of_discrete)]
  simp_rw [goodUniformJointMeasure_real_inter_fst, ← Finset.mul_sum]

/-- For `l ≤ n`, the conditioning event `{ω | sampleAbundance ω.2 ω.1 = l}` under Good's uniform
joint measure has nonzero mass if and only if `∑ j, p_j ^ l * (1 - p_j) ^ (n - l) ≠ 0`. -/
theorem measure_goodUniformJointMeasure_sampleAbundance_ne_zero_iff {s n l : ℕ} [NeZero s]
    (hl : l ≤ n) (p : StdSimplex ℝ≥0 (Fin s)) :
    goodUniformJointMeasure n p {ω | sampleAbundance ω.2 ω.1 = l} ≠ 0 ↔
      ∑ j : Fin s, (p.weights j : ℝ) ^ l * (1 - (p.weights j : ℝ)) ^ (n - l) ≠ 0 := by
  rw [← measureReal_ne_zero_iff, measureReal_goodUniformJointMeasure_sampleAbundance_eq]
  have hchoose : (n.choose l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hl).ne'
  have hs : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne s)
  have hfac : (n.choose l : ℝ) / (s : ℝ) ≠ 0 := div_ne_zero hchoose hs
  exact mul_ne_zero_iff.trans (and_iff_right hfac)

/-- Good's (1953) exact posterior probability under a uniform species prior: given that the
uniformly selected species appears `l` times in a sample of size `n`, the posterior probability
that it is species `μ` equals `p_μ ^ l * (1 - p_μ) ^ (n - l) / ∑ j, p_j ^ l * (1 - p_j) ^ (n - l)`.
-/
theorem cond_goodUniformJointMeasure_real_fst_eq {s n l : ℕ} [NeZero s] (hl : l ≤ n)
    {p : StdSimplex ℝ≥0 (Fin s)}
    (hsum : ∑ j : Fin s, (p.weights j : ℝ) ^ l * (1 - (p.weights j : ℝ)) ^ (n - l) ≠ 0)
    (μ : Fin s) :
    ((goodUniformJointMeasure n p)[|{ω | sampleAbundance ω.2 ω.1 = l}]).real {ω | ω.1 = μ} =
      (p.weights μ : ℝ) ^ l * (1 - (p.weights μ : ℝ)) ^ (n - l) /
        ∑ j : Fin s, (p.weights j : ℝ) ^ l * (1 - (p.weights j : ℝ)) ^ (n - l) := by
  have hcond : goodUniformJointMeasure n p {ω | sampleAbundance ω.2 ω.1 = l} ≠ 0 :=
    (measure_goodUniformJointMeasure_sampleAbundance_ne_zero_iff hl p).mpr hsum
  have hden : (goodUniformJointMeasure n p).real {ω | sampleAbundance ω.2 ω.1 = l} ≠ 0 :=
    (measureReal_ne_zero_iff (measure_ne_top _ _)).mpr hcond
  rw [cond_real_apply_discrete, div_eq_iff hden, goodUniformJointMeasure_real_inter_fst,
    measureReal_goodUniformJointMeasure_sampleAbundance_eq]
  set F := (n.choose l : ℝ) / (s : ℝ)
  set A := (p.weights μ : ℝ) ^ l * (1 - (p.weights μ : ℝ)) ^ (n - l)
  set B := ∑ j : Fin s, (p.weights j : ℝ) ^ l * (1 - (p.weights j : ℝ)) ^ (n - l)
  calc
    F * A = F * (A / B * B) := by rw [div_mul_cancel₀ A hsum]
    _ = A / B * (F * B) := by ring

/-! ### Section 2B: Cerquetti's size-biased first-pick reformulation -/

/-- The first encountered species `x ⟨0, hn⟩` in a nonempty ordered sample `x : Fin n → Fin s`,
realizing a single size-biased draw from the population frequencies `p`. -/
def firstEncounteredSpecies {s n : ℕ} (hn : 0 < n) (x : Fin n → Fin s) : Fin s :=
  x ⟨0, hn⟩

/-- Explicit coordinate-evaluation definition of `firstEncounteredSpecies`. -/
theorem firstEncounteredSpecies_def {s n : ℕ} (hn : 0 < n) (x : Fin n → Fin s) :
    firstEncounteredSpecies hn x = x ⟨0, hn⟩ := by
  rfl

@[simp]
theorem firstEncounteredSpecies_const {s n : ℕ} (hn : 0 < n) (j : Fin s) :
    firstEncounteredSpecies hn (fun _ : Fin n ↦ j) = j := by
  rfl

/-- Under `multinomialSampleMeasure n p`, the first encountered species has prior law
`categoricalMeasure p`. -/
theorem hasLaw_firstEncounteredSpecies {s n : ℕ} (hn : 0 < n) (p : StdSimplex ℝ≥0 (Fin s)) :
    HasLaw (firstEncounteredSpecies hn) (TauCeti.Probability.categoricalMeasure p)
      (multinomialSampleMeasure n p) := by
  have heq : firstEncounteredSpecies (s := s) hn = Function.eval ⟨0, hn⟩ := by
    funext x
    rfl
  rw [heq, multinomialSampleMeasure_def]
  exact (measurePreserving_eval (fun _ : Fin n ↦ TauCeti.Probability.categoricalMeasure p)
    ⟨0, hn⟩).hasLaw

/-- The prior probability that the first encountered species is `μ` equals `p_μ`. -/
theorem measureReal_firstEncounteredSpecies_eq {s n : ℕ} (hn : 0 < n)
    (p : StdSimplex ℝ≥0 (Fin s)) (μ : Fin s) :
    (multinomialSampleMeasure n p).real {x | firstEncounteredSpecies hn x = μ} =
      (p.weights μ : ℝ) := by
  have hpre :
      {x : Fin n → Fin s | firstEncounteredSpecies hn x = μ} =
        firstEncounteredSpecies hn ⁻¹' {μ} := rfl
  rw [hpre, ← map_measureReal_apply (measurable_of_finite _) (measurableSet_singleton μ),
    (hasLaw_firstEncounteredSpecies hn p).map_eq,
    TauCeti.Probability.categoricalMeasure_real_singleton]

/-- The random population relative frequency `P̃₁ = p_{x(0)}` of the first encountered species in a
nonempty ordered sample `x : Fin n → Fin s`. -/
noncomputable def firstSpeciesFreq {s n : ℕ} (hn : 0 < n) (p : StdSimplex ℝ≥0 (Fin s))
    (x : Fin n → Fin s) : ℝ :=
  (p.weights (x ⟨0, hn⟩) : ℝ)

/-- Explicit definition of `firstSpeciesFreq`. -/
theorem firstSpeciesFreq_def {s n : ℕ} (hn : 0 < n) (p : StdSimplex ℝ≥0 (Fin s))
    (x : Fin n → Fin s) :
    firstSpeciesFreq hn p x = (p.weights (x ⟨0, hn⟩) : ℝ) := by
  rfl

/-- `firstSpeciesFreq` is the population weight evaluated at `firstEncounteredSpecies`. -/
theorem firstSpeciesFreq_eq_weights {s n : ℕ} (hn : 0 < n) (p : StdSimplex ℝ≥0 (Fin s))
    (x : Fin n → Fin s) :
    firstSpeciesFreq hn p x = (p.weights (firstEncounteredSpecies hn x) : ℝ) := by
  rfl

@[simp]
theorem firstSpeciesFreq_const {s n : ℕ} (hn : 0 < n) (p : StdSimplex ℝ≥0 (Fin s)) (j : Fin s) :
    firstSpeciesFreq hn p (fun _ : Fin n ↦ j) = (p.weights j : ℝ) := by
  rfl

/-- The relative frequency of the first encountered species is nonnegative. -/
theorem firstSpeciesFreq_nonneg {s n : ℕ} (hn : 0 < n) (p : StdSimplex ℝ≥0 (Fin s))
    (x : Fin n → Fin s) :
    0 ≤ firstSpeciesFreq hn p x := by
  rw [firstSpeciesFreq_def]
  positivity

/-- The relative frequency of the first encountered species is at most `1`. -/
theorem firstSpeciesFreq_le_one {s n : ℕ} (hn : 0 < n) (p : StdSimplex ℝ≥0 (Fin s))
    (x : Fin n → Fin s) :
    firstSpeciesFreq hn p x ≤ 1 := by
  rw [firstSpeciesFreq_def]
  exact_mod_cast p.weights_apply_le_one _

/-- The prior distribution of `firstSpeciesFreq hn p` under `multinomialSampleMeasure n p` is the
size-biased structural law pushing `categoricalMeasure p` forward along `j ↦ (p.weights j : ℝ)`. -/
theorem hasLaw_firstSpeciesFreq {s n : ℕ} (hn : 0 < n) (p : StdSimplex ℝ≥0 (Fin s)) :
    HasLaw (firstSpeciesFreq hn p)
      ((TauCeti.Probability.categoricalMeasure p).map fun j : Fin s ↦ (p.weights j : ℝ))
      (multinomialSampleMeasure n p) := by
  have hw :
      HasLaw (fun j : Fin s ↦ (p.weights j : ℝ))
        ((TauCeti.Probability.categoricalMeasure p).map fun j : Fin s ↦ (p.weights j : ℝ))
        (TauCeti.Probability.categoricalMeasure p) :=
    ⟨(measurable_of_finite _).aemeasurable, rfl⟩
  have heq :
      firstSpeciesFreq hn p =
        (fun j : Fin s ↦ (p.weights j : ℝ)) ∘ firstEncounteredSpecies hn := by
    funext x
    rfl
  rw [heq]
  exact hw.comp (hasLaw_firstEncounteredSpecies hn p)

/-- The total sample multiplicity `N_{1, n}` of the first encountered species across all `n`
observations of `x : Fin n → Fin s`. -/
def firstSpeciesCount {s n : ℕ} (hn : 0 < n) (x : Fin n → Fin s) : ℕ :=
  sampleAbundance x (x ⟨0, hn⟩)

/-- Explicit definition of `firstSpeciesCount`. -/
theorem firstSpeciesCount_def {s n : ℕ} (hn : 0 < n) (x : Fin n → Fin s) :
    firstSpeciesCount hn x = sampleAbundance x (x ⟨0, hn⟩) := by
  rfl

@[simp]
theorem firstSpeciesCount_const {s n : ℕ} (hn : 0 < n) (j : Fin s) :
    firstSpeciesCount hn (fun _ : Fin n ↦ j) = n := by
  simp [firstSpeciesCount_def]

/-- Because the first sampled individual belongs to its own species, `firstSpeciesCount` is always
strictly positive. -/
@[simp]
theorem firstSpeciesCount_pos {s n : ℕ} (hn : 0 < n) (x : Fin n → Fin s) :
    0 < firstSpeciesCount hn x := by
  rw [firstSpeciesCount_def, sampleAbundance_pos_iff]
  exact ⟨⟨0, hn⟩, rfl⟩

@[simp]
theorem firstSpeciesCount_ne_zero {s n : ℕ} (hn : 0 < n) (x : Fin n → Fin s) :
    firstSpeciesCount hn x ≠ 0 :=
  (firstSpeciesCount_pos hn x).ne'

/-- `firstSpeciesCount hn x` is at least `1`. -/
theorem one_le_firstSpeciesCount {s n : ℕ} (hn : 0 < n) (x : Fin n → Fin s) :
    1 ≤ firstSpeciesCount hn x :=
  firstSpeciesCount_pos hn x

/-- `firstSpeciesCount hn x` is at most `n`. -/
theorem firstSpeciesCount_le {s n : ℕ} (hn : 0 < n) (x : Fin n → Fin s) :
    firstSpeciesCount hn x ≤ n :=
  sampleAbundance_le x (x ⟨0, hn⟩)

private lemma sampleAbundance_succ_eq {s m : ℕ} (x : Fin (m + 1) → Fin s) (j : Fin s) :
    sampleAbundance x j =
      (if x 0 = j then 1 else 0) + sampleAbundance (Fin.tail x) j := by
  simp_rw [sampleAbundance_def, Finset.card_filter]
  rw [Fin.sum_univ_succ]
  rfl

/-- Joint probability that the first encountered species is `μ` and its total sample count equals
`l` (for `1 ≤ l`), factoring into the first pick `p_μ` times `Bin(n - 1, p_μ)` at `l - 1`. -/
theorem measureReal_firstEncounteredSpecies_inter_firstSpeciesCount {s n l : ℕ} (hn : 0 < n)
    (hl : 1 ≤ l) (p : StdSimplex ℝ≥0 (Fin s)) (μ : Fin s) :
    (multinomialSampleMeasure n p).real
        ({x | firstEncounteredSpecies hn x = μ} ∩ {x | firstSpeciesCount hn x = l}) =
      ((n - 1).choose (l - 1) : ℝ) * (p.weights μ : ℝ) ^ l *
        (1 - (p.weights μ : ℝ)) ^ (n - l) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let ν : Fin (m + 1) → Measure (Fin s) := fun _ ↦ TauCeti.Probability.categoricalMeasure p
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ Fin s) 0
  have hmp :
      MeasurePreserving e (multinomialSampleMeasure (m + 1) p)
        ((TauCeti.Probability.categoricalMeasure p).prod (multinomialSampleMeasure m p)) := by
    change MeasurePreserving e (Measure.pi ν)
      ((ν 0).prod (Measure.pi fun j : Fin m ↦ ν ((0 : Fin (m + 1)).succAbove j)))
    exact measurePreserving_piFinSuccAbove ν 0
  have hpre :
      ({x : Fin (m + 1) → Fin s | firstEncounteredSpecies hn x = μ} ∩
          {x | firstSpeciesCount hn x = l}) =
        e ⁻¹' (({μ} : Set (Fin s)) ×ˢ
          {y : Fin m → Fin s | sampleAbundance y μ = l - 1}) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_prod,
      Set.mem_singleton_iff, firstEncounteredSpecies_def, firstSpeciesCount_def]
    have h0 : (⟨0, hn⟩ : Fin (m + 1)) = 0 := rfl
    rw [h0]
    have he : e x = (x 0, Fin.tail x) := by
      simp [e, MeasurableEquiv.piFinSuccAbove_apply]
    rw [he]
    simp only
    constructor
    · rintro ⟨hx0, hcnt⟩
      refine ⟨hx0, ?_⟩
      rw [hx0, sampleAbundance_succ_eq] at hcnt
      simp only [hx0, ↓reduceIte] at hcnt
      omega
    · rintro ⟨hx0, htail⟩
      refine ⟨hx0, ?_⟩
      rw [hx0, sampleAbundance_succ_eq]
      simp only [hx0, ↓reduceIte, htail]
      omega
  rw [hpre, ← map_measureReal_apply e.measurable MeasurableSet.of_discrete, hmp.map_eq,
    measureReal_def, Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def,
    TauCeti.Probability.categoricalMeasure_real_singleton, measureReal_sampleAbundance_eq]
  have hsub1 : m + 1 - 1 = m := Nat.add_sub_cancel m 1
  have hsub2 : m - (l - 1) = m + 1 - l := by omega
  have hpow : (p.weights μ : ℝ) * (p.weights μ : ℝ) ^ (l - 1) = (p.weights μ : ℝ) ^ l := by
    rw [← pow_succ', Nat.sub_add_cancel hl]
  rw [hsub1, hsub2]
  calc
    (p.weights μ : ℝ) *
        ((m.choose (l - 1) : ℝ) * (p.weights μ : ℝ) ^ (l - 1) *
          (1 - (p.weights μ : ℝ)) ^ (m + 1 - l)) =
        (m.choose (l - 1) : ℝ) * ((p.weights μ : ℝ) * (p.weights μ : ℝ) ^ (l - 1)) *
          (1 - (p.weights μ : ℝ)) ^ (m + 1 - l) := by
      ring
    _ = (m.choose (l - 1) : ℝ) * (p.weights μ : ℝ) ^ l *
          (1 - (p.weights μ : ℝ)) ^ (m + 1 - l) := by
      rw [hpow]

/-- Conditional on the first encountered species being `μ` (with `p_μ ≠ 0`), the total multiplicity
`firstSpeciesCount hn x` has the shifted binomial likelihood
`((n - 1).choose (l - 1)) * p_μ ^ (l - 1) * (1 - p_μ) ^ (n - l)` for every `1 ≤ l`. -/
theorem cond_firstEncounteredSpecies_real_firstSpeciesCount_eq {s n l : ℕ} (hn : 0 < n)
    (hl : 1 ≤ l) {p : StdSimplex ℝ≥0 (Fin s)} {μ : Fin s} (hpμ : (p.weights μ : ℝ) ≠ 0) :
    ((multinomialSampleMeasure n p)[|{x | firstEncounteredSpecies hn x = μ}]).real
        {x | firstSpeciesCount hn x = l} =
      ((n - 1).choose (l - 1) : ℝ) * (p.weights μ : ℝ) ^ (l - 1) *
        (1 - (p.weights μ : ℝ)) ^ (n - l) := by
  rw [cond_real_apply_discrete, measureReal_firstEncounteredSpecies_inter_firstSpeciesCount hn hl,
    measureReal_firstEncounteredSpecies_eq]
  have hpow : (p.weights μ : ℝ) ^ l = (p.weights μ : ℝ) ^ (l - 1) * (p.weights μ : ℝ) := by
    rw [← pow_succ, Nat.sub_add_cancel hl]
  rw [hpow]
  calc
    ((n - 1).choose (l - 1) : ℝ) * ((p.weights μ : ℝ) ^ (l - 1) * (p.weights μ : ℝ)) *
        (1 - (p.weights μ : ℝ)) ^ (n - l) / (p.weights μ : ℝ) =
        (((n - 1).choose (l - 1) : ℝ) * (p.weights μ : ℝ) ^ (l - 1) *
          (1 - (p.weights μ : ℝ)) ^ (n - l) * (p.weights μ : ℝ)) / (p.weights μ : ℝ) := by
      ring
    _ = ((n - 1).choose (l - 1) : ℝ) * (p.weights μ : ℝ) ^ (l - 1) *
          (1 - (p.weights μ : ℝ)) ^ (n - l) :=
      mul_div_cancel_right₀ _ hpμ

/-- For `1 ≤ l`, the marginal probability that the first encountered species occurs `l` times in
total across a sample of size `n` is
`((n - 1).choose (l - 1)) * ∑ j, p_j ^ l * (1 - p_j) ^ (n - l)`. -/
theorem measureReal_firstSpeciesCount_eq {s n l : ℕ} (hn : 0 < n) (hl : 1 ≤ l)
    (p : StdSimplex ℝ≥0 (Fin s)) :
    (multinomialSampleMeasure n p).real {x | firstSpeciesCount hn x = l} =
      ((n - 1).choose (l - 1) : ℝ) *
        ∑ j : Fin s, (p.weights j : ℝ) ^ l * (1 - (p.weights j : ℝ)) ^ (n - l) := by
  have hunion :
      {x : Fin n → Fin s | firstSpeciesCount hn x = l} =
        ⋃ j : Fin s,
          ({x | firstEncounteredSpecies hn x = j} ∩ {x | firstSpeciesCount hn x = l}) := by
    ext x
    simp
  have hdisj :
      Pairwise (Disjoint on fun j : Fin s ↦
        ({x : Fin n → Fin s | firstEncounteredSpecies hn x = j} ∩
          {x | firstSpeciesCount hn x = l})) := by
    intro i j hij
    refine Set.disjoint_left.mpr fun x hxi hxj ↦ hij ?_
    exact hxi.1.symm.trans hxj.1
  rw [hunion, measureReal_iUnion_fintype hdisj (fun _ ↦ MeasurableSet.of_discrete)]
  simp_rw [measureReal_firstEncounteredSpecies_inter_firstSpeciesCount hn hl,
    mul_assoc ((n - 1).choose (l - 1) : ℝ), ← Finset.mul_sum]

/-- Exact size-biasing bridge between the expected frequency count `E[C_{l, n}]` and the marginal
probability `P(N_{1, n} = l)`: for `0 < n` and `1 ≤ l`, `l * E[C_{l, n}] = n * P(N_{1, n} = l)`. -/
theorem mul_integral_freqCount_eq_mul_measureReal_firstSpeciesCount {s n l : ℕ} (hn : 0 < n)
    (hl : 1 ≤ l) (p : StdSimplex ℝ≥0 (Fin s)) :
    (l : ℝ) * ∫ x, (freqCount l x : ℝ) ∂(multinomialSampleMeasure n p) =
      (n : ℝ) * (multinomialSampleMeasure n p).real {x | firstSpeciesCount hn x = l} := by
  rw [integral_freqCount, measureReal_firstSpeciesCount_eq hn hl]
  simp_rw [mul_assoc (n.choose l : ℝ), ← Finset.mul_sum]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hl0 : l ≠ 0 := Nat.pos_iff_ne_zero.mp hl
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl0
  have hchoose : (k + 1) * (m + 1).choose (k + 1) = (m + 1) * m.choose k := by
    rw [mul_comm (k + 1), ← Nat.add_one_mul_choose_eq m k]
  have hchooseR :
      ((k + 1 : ℕ) : ℝ) * ((m + 1).choose (k + 1) : ℝ) =
        ((m + 1 : ℕ) : ℝ) * (m.choose k : ℝ) := by
    exact_mod_cast hchoose
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
  rw [← mul_assoc, hchooseR, mul_assoc]

/-- For `1 ≤ l ≤ n`, the conditioning event `{x | firstSpeciesCount hn x = l}` has nonzero measure
if and only if `∑ j, p_j ^ l * (1 - p_j) ^ (n - l) ≠ 0`. -/
theorem measure_firstSpeciesCount_ne_zero_iff {s n l : ℕ} (hn : 0 < n) (hl₁ : 1 ≤ l)
    (hl₂ : l ≤ n) (p : StdSimplex ℝ≥0 (Fin s)) :
    multinomialSampleMeasure n p {x | firstSpeciesCount hn x = l} ≠ 0 ↔
      ∑ j : Fin s, (p.weights j : ℝ) ^ l * (1 - (p.weights j : ℝ)) ^ (n - l) ≠ 0 := by
  rw [← measureReal_ne_zero_iff, measureReal_firstSpeciesCount_eq hn hl₁]
  have hle : l - 1 ≤ n - 1 := Nat.sub_le_sub_right hl₂ 1
  have hchoose : ((n - 1).choose (l - 1) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos hle).ne'
  exact mul_ne_zero_iff.trans (and_iff_right hchoose)

/-- For `0 < n` and `1 ≤ l`, the event `{x | firstSpeciesCount hn x = l}` has nonzero probability
if and only if the expected frequency count `E[C_{l, n}]` is nonzero. -/
theorem measure_firstSpeciesCount_ne_zero_iff_integral_freqCount_ne_zero {s n l : ℕ} (hn : 0 < n)
    (hl : 1 ≤ l) (p : StdSimplex ℝ≥0 (Fin s)) :
    multinomialSampleMeasure n p {x | firstSpeciesCount hn x = l} ≠ 0 ↔
      ∫ x, (freqCount l x : ℝ) ∂(multinomialSampleMeasure n p) ≠ 0 := by
  rw [← measureReal_ne_zero_iff]
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hlR : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hid := mul_integral_freqCount_eq_mul_measureReal_firstSpeciesCount hn hl p
  constructor
  · intro hmeas hint
    rw [hint, mul_zero] at hid
    exact (mul_ne_zero hnR hmeas) hid.symm
  · intro hint hmeas
    rw [hmeas, mul_zero] at hid
    exact (mul_ne_zero hlR hint) hid

private lemma bounds_of_measure_firstSpeciesCount_ne_zero {s n l : ℕ} (hn : 0 < n)
    {p : StdSimplex ℝ≥0 (Fin s)}
    (hcond : multinomialSampleMeasure n p {x | firstSpeciesCount hn x = l} ≠ 0) :
    1 ≤ l ∧ l ≤ n := by
  obtain ⟨x, hx⟩ := nonempty_of_measure_ne_zero hcond
  rw [Set.mem_ofPred_eq] at hx
  exact ⟨hx ▸ one_le_firstSpeciesCount hn x, hx ▸ firstSpeciesCount_le hn x⟩

/-! ### Section 2C: Posterior equivalence and exact Good-Turing expectation -/

/-- Under Cerquetti's size-biased first-pick formulation, given `firstSpeciesCount hn x = l` (with
`1 ≤ l ≤ n`), the posterior probability that the first encountered species is `μ` equals
`p_μ ^ l * (1 - p_μ) ^ (n - l) / ∑ j, p_j ^ l * (1 - p_j) ^ (n - l)`. -/
theorem cond_firstSpeciesCount_real_firstEncounteredSpecies_eq {s n l : ℕ} (hn : 0 < n)
    (hl₁ : 1 ≤ l) (hl₂ : l ≤ n) {p : StdSimplex ℝ≥0 (Fin s)}
    (hsum : ∑ j : Fin s, (p.weights j : ℝ) ^ l * (1 - (p.weights j : ℝ)) ^ (n - l) ≠ 0)
    (μ : Fin s) :
    ((multinomialSampleMeasure n p)[|{x | firstSpeciesCount hn x = l}]).real
        {x | firstEncounteredSpecies hn x = μ} =
      (p.weights μ : ℝ) ^ l * (1 - (p.weights μ : ℝ)) ^ (n - l) /
        ∑ j : Fin s, (p.weights j : ℝ) ^ l * (1 - (p.weights j : ℝ)) ^ (n - l) := by
  have hcond : multinomialSampleMeasure n p {x | firstSpeciesCount hn x = l} ≠ 0 :=
    (measure_firstSpeciesCount_ne_zero_iff hn hl₁ hl₂ p).mpr hsum
  have hden : (multinomialSampleMeasure n p).real {x | firstSpeciesCount hn x = l} ≠ 0 :=
    (measureReal_ne_zero_iff (measure_ne_top _ _)).mpr hcond
  rw [cond_real_apply_discrete, div_eq_iff hden, Set.inter_comm,
    measureReal_firstEncounteredSpecies_inter_firstSpeciesCount hn hl₁,
    measureReal_firstSpeciesCount_eq hn hl₁]
  set C := ((n - 1).choose (l - 1) : ℝ)
  set A := (p.weights μ : ℝ) ^ l * (1 - (p.weights μ : ℝ)) ^ (n - l)
  set B := ∑ j : Fin s, (p.weights j : ℝ) ^ l * (1 - (p.weights j : ℝ)) ^ (n - l)
  calc
    C * (p.weights μ : ℝ) ^ l * (1 - (p.weights μ : ℝ)) ^ (n - l) = C * A := by ring
    _ = C * (A / B * B) := by rw [div_mul_cancel₀ A hsum]
    _ = A / B * (C * B) := by ring

/-- Posterior equivalence between Cerquetti's size-biased first-pick experiment and Good's (1953)
uniform-species experiment: for `0 < n` and `1 ≤ l ≤ n`, conditioning on `firstSpeciesCount = l`
induces the exact same posterior species distribution as conditioning Good's uniform-species model
on `sampleAbundance = l`. -/
theorem cond_firstSpeciesCount_real_eq_cond_goodUniformJointMeasure {s n l : ℕ} [NeZero s]
    (hn : 0 < n) (hl₁ : 1 ≤ l) (hl₂ : l ≤ n) (p : StdSimplex ℝ≥0 (Fin s)) (μ : Fin s) :
    ((multinomialSampleMeasure n p)[|{x | firstSpeciesCount hn x = l}]).real
        {x | firstEncounteredSpecies hn x = μ} =
      ((goodUniformJointMeasure n p)[|{ω | sampleAbundance ω.2 ω.1 = l}]).real
        {ω | ω.1 = μ} := by
  by_cases hsum : ∑ j : Fin s, (p.weights j : ℝ) ^ l * (1 - (p.weights j : ℝ)) ^ (n - l) = 0
  · have hc1 : multinomialSampleMeasure n p {x | firstSpeciesCount hn x = l} = 0 := by
      exact not_not.mp ((measure_firstSpeciesCount_ne_zero_iff hn hl₁ hl₂ p).not.mpr
        (not_not.mpr hsum))
    have hc2 : goodUniformJointMeasure n p {ω | sampleAbundance ω.2 ω.1 = l} = 0 := by
      exact not_not.mp ((measure_goodUniformJointMeasure_sampleAbundance_ne_zero_iff hl₂ p).not.mpr
        (not_not.mpr hsum))
    simp [ProbabilityTheory.cond_eq_zero_of_meas_eq_zero hc1,
      ProbabilityTheory.cond_eq_zero_of_meas_eq_zero hc2]
  · rw [cond_firstSpeciesCount_real_firstEncounteredSpecies_eq hn hl₁ hl₂ hsum,
      cond_goodUniformJointMeasure_real_fst_eq hl₂ hsum]

/-- Posterior probability that the first encountered species has population frequency `q`, summing
over all species sharing weight `q`. -/
theorem cond_firstSpeciesCount_real_firstSpeciesFreq_eq_sum {s n l : ℕ} (hn : 0 < n)
    (hl₁ : 1 ≤ l) (hl₂ : l ≤ n) {p : StdSimplex ℝ≥0 (Fin s)}
    (hsum : ∑ j : Fin s, (p.weights j : ℝ) ^ l * (1 - (p.weights j : ℝ)) ^ (n - l) ≠ 0)
    (q : ℝ) :
    ((multinomialSampleMeasure n p)[|{x | firstSpeciesCount hn x = l}]).real
        {x | firstSpeciesFreq hn p x = q} =
      (∑ j : Fin s with (p.weights j : ℝ) = q,
          (p.weights j : ℝ) ^ l * (1 - (p.weights j : ℝ)) ^ (n - l)) /
        ∑ j : Fin s, (p.weights j : ℝ) ^ l * (1 - (p.weights j : ℝ)) ^ (n - l) := by
  classical
  have hunion :
      {x : Fin n → Fin s | firstSpeciesFreq hn p x = q} =
        ⋃ j ∈ ({j : Fin s | (p.weights j : ℝ) = q} : Finset (Fin s)),
          {x : Fin n → Fin s | firstEncounteredSpecies hn x = j} := by
    ext x
    simp [firstSpeciesFreq_eq_weights]
  have hdisj :
      Set.PairwiseDisjoint
        (({j : Fin s | (p.weights j : ℝ) = q} : Finset (Fin s)) : Set (Fin s))
        (fun j : Fin s ↦ {x : Fin n → Fin s | firstEncounteredSpecies hn x = j}) := by
    intro i _ j _ hij
    refine Set.disjoint_left.mpr fun x hxi hxj ↦ hij ?_
    exact hxi.symm.trans hxj
  rw [hunion, measureReal_biUnion_finset hdisj (fun _ _ ↦ MeasurableSet.of_discrete)]
  simp_rw [cond_firstSpeciesCount_real_firstEncounteredSpecies_eq hn hl₁ hl₂ hsum,
    ← Finset.sum_div]

/-- When all `s` species have distinct population frequencies (`Function.Injective p.weights`), the
posterior probability that `firstSpeciesFreq hn p x = p_μ` given `firstSpeciesCount hn x = l`
equals `p_μ ^ l * (1 - p_μ) ^ (n - l) / ∑ j, p_j ^ l * (1 - p_j) ^ (n - l)`. -/
theorem cond_firstSpeciesCount_real_firstSpeciesFreq_eq {s n l : ℕ} (hn : 0 < n)
    (hl₁ : 1 ≤ l) (hl₂ : l ≤ n) {p : StdSimplex ℝ≥0 (Fin s)}
    (hinj : Function.Injective p.weights)
    (hsum : ∑ j : Fin s, (p.weights j : ℝ) ^ l * (1 - (p.weights j : ℝ)) ^ (n - l) ≠ 0)
    (μ : Fin s) :
    ((multinomialSampleMeasure n p)[|{x | firstSpeciesCount hn x = l}]).real
        {x | firstSpeciesFreq hn p x = (p.weights μ : ℝ)} =
      (p.weights μ : ℝ) ^ l * (1 - (p.weights μ : ℝ)) ^ (n - l) /
        ∑ j : Fin s, (p.weights j : ℝ) ^ l * (1 - (p.weights j : ℝ)) ^ (n - l) := by
  have hevent :
      {x : Fin n → Fin s | firstSpeciesFreq hn p x = (p.weights μ : ℝ)} =
        {x : Fin n → Fin s | firstEncounteredSpecies hn x = μ} := by
    ext x
    simp [firstSpeciesFreq_eq_weights, NNReal.coe_inj, hinj.eq_iff]
  rw [hevent, cond_firstSpeciesCount_real_firstEncounteredSpecies_eq hn hl₁ hl₂ hsum]

/-- Exact Good-Turing posterior expectation of the relative abundance `firstSpeciesFreq hn p` given
`firstSpeciesCount hn x = l`, expressed as the ratio of population power sums
`(∑ j, p_j ^ (l + 1) * (1 - p_j) ^ (n - l)) / (∑ j, p_j ^ l * (1 - p_j) ^ (n - l))`. -/
theorem integral_firstSpeciesFreq_cond_eq_sum {s n l : ℕ} (hn : 0 < n)
    {p : StdSimplex ℝ≥0 (Fin s)}
    (hcond : multinomialSampleMeasure n p {x | firstSpeciesCount hn x = l} ≠ 0) :
    ∫ x, firstSpeciesFreq hn p x
        ∂((multinomialSampleMeasure n p)[|{x | firstSpeciesCount hn x = l}]) =
      (∑ j : Fin s, (p.weights j : ℝ) ^ (l + 1) * (1 - (p.weights j : ℝ)) ^ (n - l)) /
        (∑ j : Fin s, (p.weights j : ℝ) ^ l * (1 - (p.weights j : ℝ)) ^ (n - l)) := by
  obtain ⟨hl₁, hl₂⟩ := bounds_of_measure_firstSpeciesCount_ne_zero hn hcond
  have hsum : ∑ j : Fin s, (p.weights j : ℝ) ^ l * (1 - (p.weights j : ℝ)) ^ (n - l) ≠ 0 :=
    (measure_firstSpeciesCount_ne_zero_iff hn hl₁ hl₂ p).mp hcond
  simp_rw [firstSpeciesFreq_eq_weights]
  rw [integral_comp_fin _ (firstEncounteredSpecies hn) (fun j ↦ (p.weights j : ℝ))]
  simp_rw [cond_firstSpeciesCount_real_firstEncounteredSpecies_eq hn hl₁ hl₂ hsum]
  have hterm (j : Fin s) :
      ((p.weights j : ℝ) ^ l * (1 - (p.weights j : ℝ)) ^ (n - l) /
          ∑ i : Fin s, (p.weights i : ℝ) ^ l * (1 - (p.weights i : ℝ)) ^ (n - l)) *
        (p.weights j : ℝ) =
      ((p.weights j : ℝ) ^ (l + 1) * (1 - (p.weights j : ℝ)) ^ (n - l)) /
        ∑ i : Fin s, (p.weights i : ℝ) ^ l * (1 - (p.weights i : ℝ)) ^ (n - l) := by
    rw [div_mul_eq_mul_div, pow_succ]
    ring
  simp_rw [hterm, ← Finset.sum_div]

private lemma sum_pow_succ_div_eq_freqCount_ratio {s n l : ℕ} (hl : l ≤ n)
    (p : StdSimplex ℝ≥0 (Fin s)) :
    (∑ j : Fin s, (p.weights j : ℝ) ^ (l + 1) * (1 - (p.weights j : ℝ)) ^ (n - l)) /
        (∑ j : Fin s, (p.weights j : ℝ) ^ l * (1 - (p.weights j : ℝ)) ^ (n - l)) =
      ((l + 1 : ℝ) / (n + 1 : ℝ)) *
        ((∫ y, (freqCount (l + 1) y : ℝ) ∂(multinomialSampleMeasure (n + 1) p)) /
          (∫ x, (freqCount l x : ℝ) ∂(multinomialSampleMeasure n p))) := by
  rw [integral_freqCount (n + 1) (l + 1) p, integral_freqCount n l p]
  simp_rw [Nat.add_sub_add_right, mul_assoc ((n + 1).choose (l + 1) : ℝ),
    mul_assoc (n.choose l : ℝ), ← Finset.mul_sum]
  have hchoose_id :
      ((n + 1).choose (l + 1) : ℝ) * (l + 1 : ℝ) = (n + 1 : ℝ) * (n.choose l : ℝ) := by
    exact_mod_cast (Nat.add_one_mul_choose_eq n l).symm
  have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
  have hc0 : (n.choose l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hl).ne'
  set A := ∑ j : Fin s, (p.weights j : ℝ) ^ (l + 1) * (1 - (p.weights j : ℝ)) ^ (n - l)
  set B := ∑ j : Fin s, (p.weights j : ℝ) ^ l * (1 - (p.weights j : ℝ)) ^ (n - l)
  calc
    A / B = (((n + 1 : ℝ) * (n.choose l : ℝ)) * A) / ((n + 1 : ℝ) * ((n.choose l : ℝ) * B)) := by
      rw [← mul_assoc (n + 1 : ℝ) (n.choose l : ℝ) B,
        mul_div_mul_left A B (mul_ne_zero hn1 hc0)]
    _ = ((((n + 1).choose (l + 1) : ℝ) * (l + 1 : ℝ)) * A) /
          ((n + 1 : ℝ) * ((n.choose l : ℝ) * B)) := by
      rw [hchoose_id]
    _ = ((l + 1 : ℝ) / (n + 1 : ℝ)) *
          ((((n + 1).choose (l + 1) : ℝ) * A) / ((n.choose l : ℝ) * B)) := by
      rw [div_mul_div_comm]
      congr 1
      ring

/-- Exact Good-Turing theorem: conditional on `firstSpeciesCount hn x = l`, the posterior expected
relative frequency of the first encountered species equals `((l + 1) / (n + 1))` times the ratio of
expected frequency counts `E[C_{l + 1, n + 1}] / E[C_{l, n}]`. -/
theorem integral_firstSpeciesFreq_cond_eq_freqCount_ratio {s n l : ℕ} (hn : 0 < n)
    {p : StdSimplex ℝ≥0 (Fin s)}
    (hcond : multinomialSampleMeasure n p {x | firstSpeciesCount hn x = l} ≠ 0) :
    ∫ x, firstSpeciesFreq hn p x
        ∂((multinomialSampleMeasure n p)[|{x | firstSpeciesCount hn x = l}]) =
      ((l + 1 : ℝ) / (n + 1 : ℝ)) *
        ((∫ y, (freqCount (l + 1) y : ℝ) ∂(multinomialSampleMeasure (n + 1) p)) /
          (∫ x, (freqCount l x : ℝ) ∂(multinomialSampleMeasure n p))) := by
  obtain ⟨_, hl₂⟩ := bounds_of_measure_firstSpeciesCount_ne_zero hn hcond
  rw [integral_firstSpeciesFreq_cond_eq_sum hn hcond, sum_pow_succ_div_eq_freqCount_ratio hl₂ p]

/-- Under Good's (1953) uniform-species joint measure conditioned on `sampleAbundance ω.2 ω.1 = l`,
the posterior expectation of the focal species frequency `p_{ω.1}` equals the exact power-sum ratio
`(∑ j, p_j ^ (l + 1) * (1 - p_j) ^ (n - l)) / (∑ j, p_j ^ l * (1 - p_j) ^ (n - l))`. -/
theorem integral_weights_fst_cond_goodUniformJointMeasure_eq_sum {s n l : ℕ} [NeZero s]
    {p : StdSimplex ℝ≥0 (Fin s)}
    (hcond : goodUniformJointMeasure n p {ω | sampleAbundance ω.2 ω.1 = l} ≠ 0) :
    ∫ ω, (p.weights ω.1 : ℝ)
        ∂((goodUniformJointMeasure n p)[|{ω | sampleAbundance ω.2 ω.1 = l}]) =
      (∑ j : Fin s, (p.weights j : ℝ) ^ (l + 1) * (1 - (p.weights j : ℝ)) ^ (n - l)) /
        (∑ j : Fin s, (p.weights j : ℝ) ^ l * (1 - (p.weights j : ℝ)) ^ (n - l)) := by
  obtain ⟨ω₀, hω₀⟩ := nonempty_of_measure_ne_zero hcond
  rw [Set.mem_ofPred_eq] at hω₀
  have hl : l ≤ n := hω₀ ▸ sampleAbundance_le ω₀.2 ω₀.1
  have hsum : ∑ j : Fin s, (p.weights j : ℝ) ^ l * (1 - (p.weights j : ℝ)) ^ (n - l) ≠ 0 :=
    (measure_goodUniformJointMeasure_sampleAbundance_ne_zero_iff hl p).mp hcond
  rw [integral_comp_fin _ Prod.fst (fun j ↦ (p.weights j : ℝ))]
  simp_rw [cond_goodUniformJointMeasure_real_fst_eq hl hsum]
  have hterm (j : Fin s) :
      ((p.weights j : ℝ) ^ l * (1 - (p.weights j : ℝ)) ^ (n - l) /
          ∑ i : Fin s, (p.weights i : ℝ) ^ l * (1 - (p.weights i : ℝ)) ^ (n - l)) *
        (p.weights j : ℝ) =
      ((p.weights j : ℝ) ^ (l + 1) * (1 - (p.weights j : ℝ)) ^ (n - l)) /
        ∑ i : Fin s, (p.weights i : ℝ) ^ l * (1 - (p.weights i : ℝ)) ^ (n - l) := by
    rw [div_mul_eq_mul_div, pow_succ]
    ring
  simp_rw [hterm, ← Finset.sum_div]

/-- Under Good's (1953) uniform-species joint measure conditioned on `sampleAbundance ω.2 ω.1 = l`,
the posterior expected frequency of the focal species equals `((l + 1) / (n + 1))` times
`E[C_{l + 1, n + 1}] / E[C_{l, n}]`. -/
theorem integral_weights_fst_cond_goodUniformJointMeasure_eq_freqCount_ratio {s n l : ℕ}
    [NeZero s] {p : StdSimplex ℝ≥0 (Fin s)}
    (hcond : goodUniformJointMeasure n p {ω | sampleAbundance ω.2 ω.1 = l} ≠ 0) :
    ∫ ω, (p.weights ω.1 : ℝ)
        ∂((goodUniformJointMeasure n p)[|{ω | sampleAbundance ω.2 ω.1 = l}]) =
      ((l + 1 : ℝ) / (n + 1 : ℝ)) *
        ((∫ y, (freqCount (l + 1) y : ℝ) ∂(multinomialSampleMeasure (n + 1) p)) /
          (∫ x, (freqCount l x : ℝ) ∂(multinomialSampleMeasure n p))) := by
  obtain ⟨ω₀, hω₀⟩ := nonempty_of_measure_ne_zero hcond
  rw [Set.mem_ofPred_eq] at hω₀
  have hl : l ≤ n := hω₀ ▸ sampleAbundance_le ω₀.2 ω₀.1
  rw [integral_weights_fst_cond_goodUniformJointMeasure_eq_sum hcond,
    sum_pow_succ_div_eq_freqCount_ratio hl p]

/-- For every `0 < n` and `1 ≤ l`, Cerquetti's conditional expectation of `firstSpeciesFreq` given
`firstSpeciesCount = l` coincides unconditionally with Good's conditional expectation of `p_{ω.1}`
given `sampleAbundance ω.2 ω.1 = l`. -/
theorem integral_firstSpeciesFreq_cond_eq_integral_goodUniformJointMeasure {s n l : ℕ} [NeZero s]
    (hn : 0 < n) (hl : 1 ≤ l) (p : StdSimplex ℝ≥0 (Fin s)) :
    ∫ x, firstSpeciesFreq hn p x
        ∂((multinomialSampleMeasure n p)[|{x | firstSpeciesCount hn x = l}]) =
      ∫ ω, (p.weights ω.1 : ℝ)
        ∂((goodUniformJointMeasure n p)[|{ω | sampleAbundance ω.2 ω.1 = l}]) := by
  by_cases hl₂ : l ≤ n
  · by_cases hsum : ∑ j : Fin s, (p.weights j : ℝ) ^ l * (1 - (p.weights j : ℝ)) ^ (n - l) = 0
    · have hc1 : multinomialSampleMeasure n p {x | firstSpeciesCount hn x = l} = 0 :=
        not_not.mp ((measure_firstSpeciesCount_ne_zero_iff hn hl hl₂ p).not.mpr
          (not_not.mpr hsum))
      have hc2 : goodUniformJointMeasure n p {ω | sampleAbundance ω.2 ω.1 = l} = 0 :=
        not_not.mp ((measure_goodUniformJointMeasure_sampleAbundance_ne_zero_iff hl₂ p).not.mpr
          (not_not.mpr hsum))
      simp [ProbabilityTheory.cond_eq_zero_of_meas_eq_zero hc1,
        ProbabilityTheory.cond_eq_zero_of_meas_eq_zero hc2]
    · have hc1 : multinomialSampleMeasure n p {x | firstSpeciesCount hn x = l} ≠ 0 :=
        (measure_firstSpeciesCount_ne_zero_iff hn hl hl₂ p).mpr hsum
      have hc2 : goodUniformJointMeasure n p {ω | sampleAbundance ω.2 ω.1 = l} ≠ 0 :=
        (measure_goodUniformJointMeasure_sampleAbundance_ne_zero_iff hl₂ p).mpr hsum
      rw [integral_firstSpeciesFreq_cond_eq_sum hn hc1,
        integral_weights_fst_cond_goodUniformJointMeasure_eq_sum hc2]
  · have hc1 : {x : Fin n → Fin s | firstSpeciesCount hn x = l} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      have hx := firstSpeciesCount_le hn x
      omega
    have hc2 : {ω : Fin s × (Fin n → Fin s) | sampleAbundance ω.2 ω.1 = l} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      have hω := sampleAbundance_le ω.2 ω.1
      omega
    simp [hc1, hc2]

/-! ### Section 2D: Non-vanishing criteria and concrete benchmark verification -/

/-- Whenever some species `j` has strictly positive weight `p_j > 0` (and `p_j < 1` if `l < n`), the
population power sum `∑ i, p_i ^ l * (1 - p_i) ^ (n - l)` is strictly positive. -/
theorem sum_pow_mul_one_sub_pow_pos {s n l : ℕ} {p : StdSimplex ℝ≥0 (Fin s)}
    (hj : ∃ j : Fin s, 0 < p.weights j ∧ (l < n → p.weights j < 1)) :
    0 < ∑ i : Fin s, (p.weights i : ℝ) ^ l * (1 - (p.weights i : ℝ)) ^ (n - l) := by
  obtain ⟨j, hjpos, hjlt⟩ := hj
  refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨j, Finset.mem_univ j, ?_⟩
  · have h1 : 0 ≤ 1 - (p.weights i : ℝ) :=
      sub_nonneg.mpr (by exact_mod_cast p.weights_apply_le_one i)
    exact mul_nonneg (pow_nonneg (by positivity) l) (pow_nonneg h1 (n - l))
  · have hpl : 0 < (p.weights j : ℝ) ^ l := pow_pos (by exact_mod_cast hjpos) l
    by_cases hln : l < n
    · have h1 : 0 < 1 - (p.weights j : ℝ) := sub_pos.mpr (by exact_mod_cast hjlt hln)
      exact mul_pos hpl (pow_pos h1 (n - l))
    · have hsub : n - l = 0 := by omega
      simp [hsub, hpl]

/-- Every non-degenerate interior weight witnesses non-vanishing of the conditioning event
`{x | firstSpeciesCount hn x = l}` for all `1 ≤ l ≤ n`. -/
theorem measure_firstSpeciesCount_ne_zero_of_exists_pos {s n l : ℕ} (hn : 0 < n) (hl₁ : 1 ≤ l)
    (hl₂ : l ≤ n) {p : StdSimplex ℝ≥0 (Fin s)}
    (hj : ∃ j : Fin s, 0 < p.weights j ∧ (l < n → p.weights j < 1)) :
    multinomialSampleMeasure n p {x | firstSpeciesCount hn x = l} ≠ 0 :=
  (measure_firstSpeciesCount_ne_zero_iff hn hl₁ hl₂ p).mpr (sum_pow_mul_one_sub_pow_pos hj).ne'

/-- Asymmetric two-species benchmark simplex point with relative abundances `(1 / 3, 2 / 3)` on
`Fin 2`. -/
noncomputable def asymmetricTwoSpeciesSimplex : StdSimplex ℝ≥0 (Fin 2) :=
  StdSimplex.duple 0 1 (s := (1 : ℝ≥0) / 3) (t := (2 : ℝ≥0) / 3) (by positivity) (by positivity)
    (by norm_num)

/-- Concrete non-vacuity and exact evaluation check on `asymmetricTwoSpeciesSimplex` (`s = 2`,
`n = 3`, `l = 2`): weights are injective, the conditioning event `{firstSpeciesCount = 2}` has
positive probability, and the exact Good-Turing posterior expected discovery probability evaluates
to `5 / 9`. -/
theorem asymmetricTwoSpeciesSimplex_goodTuring_eval :
    Function.Injective asymmetricTwoSpeciesSimplex.weights ∧
      multinomialSampleMeasure 3 asymmetricTwoSpeciesSimplex
          {x | firstSpeciesCount (by decide) x = 2} ≠ 0 ∧
      ∫ x, firstSpeciesFreq (by decide) asymmetricTwoSpeciesSimplex x
          ∂((multinomialSampleMeasure 3 asymmetricTwoSpeciesSimplex)[|
            {x | firstSpeciesCount (by decide) x = 2}]) = 5 / 9 := by
  have hw0 : (asymmetricTwoSpeciesSimplex.weights 0 : ℝ) = 1 / 3 := by
    simp [asymmetricTwoSpeciesSimplex]
  have hw1 : (asymmetricTwoSpeciesSimplex.weights 1 : ℝ) = 2 / 3 := by
    simp [asymmetricTwoSpeciesSimplex]
  have hinj : Function.Injective asymmetricTwoSpeciesSimplex.weights := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · have hR : (asymmetricTwoSpeciesSimplex.weights 0 : ℝ) =
          (asymmetricTwoSpeciesSimplex.weights 1 : ℝ) := congrArg NNReal.toReal hij
      linarith [hw0, hw1]
    · have hR : (asymmetricTwoSpeciesSimplex.weights 1 : ℝ) =
          (asymmetricTwoSpeciesSimplex.weights 0 : ℝ) := congrArg NNReal.toReal hij
      linarith [hw0, hw1]
    · rfl
  have hcond :
      multinomialSampleMeasure 3 asymmetricTwoSpeciesSimplex
          {x | firstSpeciesCount (by decide) x = 2} ≠ 0 := by
    refine measure_firstSpeciesCount_ne_zero_of_exists_pos (by decide) (by decide) (by decide)
      ⟨0, ?_, fun _ ↦ ?_⟩
    · rw [← NNReal.coe_pos, hw0]
      norm_num
    · rw [← NNReal.coe_lt_one, hw0]
      norm_num
  refine ⟨hinj, hcond, ?_⟩
  rw [integral_firstSpeciesFreq_cond_eq_sum (by decide) hcond, Fin.sum_univ_two, Fin.sum_univ_two,
    hw0, hw1]
  norm_num

end Papers.arxiv_1901_09665
