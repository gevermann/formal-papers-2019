module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alaa H. El-Qadeem, Mohamed A. Mamon, "Upper
   bound of second Hankel determinant of subclass of bi-univalent functions defined by
   subordination", arXiv:1908.07350v1, https://arxiv.org/abs/1908.07350. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.UnivalentFunctions.BiUnivalent
public import Papers.arxiv_1908_07350.Defs

import PaperLib.Analysis.Complex.WeightedDirichlet.Basic
import PaperLib.Analysis.UnivalentFunctions.SchwarzCoeff
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Analysis.Complex.Conformal.Moebius

/-!
# Schwarz Class Lemmas and Target-Symbol Expansions for `arXiv:1908.07350v1`

This module formalizes Lemma 1.2 (including a concrete counterexample for non-real $c_1$, the
verbatim real-$c_1$ special case, and the conjugated Schur representation valid for all Schwarz
functions), Lemma 1.3 (Schwarz Taylor-coefficient bound `‖cₙ‖ ≤ 1` and equality
characterization $u(z) = e^{i\theta} z^n$), and standing target-symbol membership plus Taylor
coefficients up to order 3 for `Complex.cayleyCaratheodoryKernel`, `cayleyPowSymbol α`, and
`janowskiSymbol A B`.

## Main declarations

- `not_forall_isSchwarzMap_unconjugated_kanas`: counterexample to the unconjugated complex
  statement of Lemma 1.2 at $c_1 = i/4$.
- `lemma_1_repaired`: universally valid conjugated Schur parameterization of $(c_2, c_3)$ for
  all `u ∈ Complex.IsSchwarzMap`.
- `lemma_1_of_im_zero`: verbatim Lemma 1.2 when `(Complex.taylorCoeffZero u 1).im = 0`.
- `lemma_2_norm_le`, `lemma_2_eq_one_iff`, `lemma_2_eq_one_coeffs`: Lemma 1.3.
- `isSymmetricCaratheodorySymbol_cayleyCaratheodoryKernel`,
  `taylorCoeffZero_cayleyCaratheodoryKernel`: symbol membership and coefficients for $(1+z)/(1-z)$.
- `isSymmetricCaratheodorySymbol_cayleyPowSymbol`,
  `taylorCoeffZero_cayleyPowSymbol_one_two_three`: symbol membership and coefficients for
  `cayleyPowSymbol α`.
- `isSymmetricCaratheodorySymbol_janowskiSymbol`,
  `taylorCoeffZero_janowskiSymbol_one_two_three`: symbol membership and coefficients for
  `janowskiSymbol A B`.

## Source correspondence

- `main.tex` lines 205–222 (Lemmas 1.2 and 1.3), lines 174–178 (Equation `(1.3)`), and
  Section 3 (Corollaries 3.2–3.7).

## Formalization notes

- Lemma 1.2 (`main.tex:205-212`) omits complex conjugation on `c₁` in the Schur formula;
  `not_forall_isSchwarzMap_unconjugated_kanas` illustrates the unconjugated complex case and
  `lemma_1_repaired` / `lemma_1_of_im_zero` supply the exact repairs (see `README.md`).
-/

public section

open Filter Metric Set Topology

namespace Papers.arxiv_1908_07350

/-! ### Lemma 1.3: Schwarz Taylor bounds and extremal characterization -/

/-- First part of Lemma 1.3 (`main.tex:213-222`): every Schwarz map satisfies
`‖taylorCoeffZero u n‖ ≤ 1` for all `n : ℕ`. -/
theorem lemma_2_norm_le {u : ℂ → ℂ} (hu : Complex.IsSchwarzMap u) (n : ℕ) :
    ‖Complex.taylorCoeffZero u n‖ ≤ 1 :=
  hu.norm_taylorCoeffZero_le_one n

/-- Second part of Lemma 1.3 (`main.tex:213-222`): for `1 ≤ n`, a Schwarz map `u` has
`‖taylorCoeffZero u n‖ = 1` if and only if `u z = exp (I * θ) * z ^ n` on `Metric.ball 0 1`
for some `θ : ℝ`. -/
theorem lemma_2_eq_one_iff {u : ℂ → ℂ} (hu : Complex.IsSchwarzMap u) {n : ℕ} (hn : 1 ≤ n) :
    ‖Complex.taylorCoeffZero u n‖ = 1 ↔
      ∃ θ : ℝ, Set.EqOn u (fun z ↦ Complex.exp (Complex.I * (θ : ℂ)) * z ^ n)
        (Metric.ball 0 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | _
  · exact absurd hn (by decide)
  constructor
  · intro hc_n
    have hcoeff_zero : ∀ k : ℕ, k ≠ n → Complex.taylorCoeffZero u k = 0 := by
      intro k hkn
      have hle : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
          ‖Complex.taylorCoeffZero u k‖ ^ 2 * r ^ (2 * k) ≤ 1 - r ^ (2 * n) := by
        intro r hr
        have hparseval := Complex.circleAverage_norm_sq_eq_tsum_diskTaylorCoeff
          hu.differentiableOn hr.1.le hr.2
        have hsum_kn :
            (∑ j ∈ ({k, n} : Finset ℕ), ‖Complex.diskTaylorCoeff u j‖ ^ 2 * r ^ (2 * j)) ≤
              Real.circleAverage (fun z ↦ ‖u z‖ ^ 2) 0 r :=
          hparseval.summable.sum_le_tsum ({k, n} : Finset ℕ)
            (fun j _ ↦ mul_nonneg (sq_nonneg _) (pow_nonneg hr.1.le _)) |>.trans_eq
              hparseval.tsum_eq
        have hci : CircleIntegrable (fun z ↦ ‖u z‖ ^ 2) 0 r :=
          ContinuousOn.circleIntegrable hr.1.le
            ((hu.differentiableOn.continuousOn.mono (Metric.sphere_subset_ball hr.2)).norm.pow 2)
        have havg_le : Real.circleAverage (fun z ↦ ‖u z‖ ^ 2) 0 r ≤ 1 := by
          refine Real.circleAverage_mono_on_of_le_circle hci fun z hz ↦ ?_
          rw [abs_of_pos hr.1] at hz
          have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 := Metric.sphere_subset_ball hr.2 hz
          have huz : ‖u z‖ < 1 := mem_ball_zero_iff.mp (hu.mapsTo hz_ball)
          nlinarith [norm_nonneg (u z)]
        have hsum_eq :
            (∑ j ∈ ({k, n} : Finset ℕ), ‖Complex.diskTaylorCoeff u j‖ ^ 2 * r ^ (2 * j)) =
              ‖Complex.taylorCoeffZero u k‖ ^ 2 * r ^ (2 * k) +
                ‖Complex.taylorCoeffZero u n‖ ^ 2 * r ^ (2 * n) := by
          rw [Finset.sum_pair hkn]
          simp only [Complex.diskTaylorCoeff_def, Complex.taylorCoeffZero_def]
        rw [hsum_eq, hc_n, one_pow, one_mul] at hsum_kn
        linarith
      have hcont_l : ContinuousAt (fun r : ℝ ↦ ‖Complex.taylorCoeffZero u k‖ ^ 2 * r ^ (2 * k)) 1 :=
        by fun_prop
      have hcont_r : ContinuousAt (fun r : ℝ ↦ 1 - r ^ (2 * n)) 1 := by fun_prop
      have hlim := le_of_tendsto_of_tendsto
        (hcont_l.tendsto.mono_left nhdsWithin_le_nhds)
        (hcont_r.tendsto.mono_left nhdsWithin_le_nhds)
        (Filter.eventually_of_mem (Ioo_mem_nhdsLT one_pos) hle)
      simp only [one_pow, mul_one, sub_self] at hlim
      have hsq0 : ‖Complex.taylorCoeffZero u k‖ ^ 2 = 0 :=
        le_antisymm hlim (sq_nonneg _)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    obtain ⟨θ, hθ⟩ := (Complex.norm_eq_one_iff (Complex.taylorCoeffZero u n)).mp hc_n
    refine ⟨θ, fun z hz ↦ ?_⟩
    have hsum := Complex.hasSum_taylorCoeffZero_mul_pow hu.differentiableOn hz
    have hsingle : HasSum (fun k : ℕ ↦ Complex.taylorCoeffZero u k * z ^ k)
        (Complex.taylorCoeffZero u n * z ^ n) := by
      refine hasSum_single n fun k hk ↦ ?_
      rw [hcoeff_zero k hk, zero_mul]
    rw [hsum.unique hsingle, ← hθ, mul_comm (θ : ℂ) Complex.I]
  · rintro ⟨θ, heq⟩
    have hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1,
        HasSum (fun k : ℕ ↦
          (if k = n then Complex.exp (Complex.I * (θ : ℂ)) else 0) * z ^ k) (u z) := by
      intro z hz
      rw [heq hz]
      simpa using (hasSum_single n fun k hk ↦ by simp [hk] :
        HasSum (fun k : ℕ ↦ (if k = n then Complex.exp (Complex.I * (θ : ℂ)) else 0) * z ^ k)
          ((if n = n then Complex.exp (Complex.I * (θ : ℂ)) else 0) * z ^ n))
    have hc : Complex.taylorCoeffZero u n = Complex.exp (Complex.I * (θ : ℂ)) := by
      simpa using Complex.taylorCoeffZero_eq_of_hasSum_on_ball hsum n
    rw [hc, Complex.norm_exp_I_mul_ofReal θ]

/-- When `u ∈ Complex.IsSchwarzMap` satisfies `‖taylorCoeffZero u 1‖ = 1`, all higher Taylor
coefficients vanish (`taylorCoeffZero u k = 0` for `2 ≤ k`). -/
theorem lemma_2_eq_one_coeffs {u : ℂ → ℂ} (hu : Complex.IsSchwarzMap u)
    (hc1 : ‖Complex.taylorCoeffZero u 1‖ = 1) {k : ℕ} (hk : 2 ≤ k) :
    Complex.taylorCoeffZero u k = 0 := by
  obtain ⟨θ, heq⟩ := (lemma_2_eq_one_iff hu le_rfl).mp hc1
  have hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun m : ℕ ↦ (if m = 1 then Complex.exp (Complex.I * (θ : ℂ)) else 0) * z ^ m)
        (u z) := by
    intro z hz
    rw [heq hz]
    simpa using (hasSum_single (1 : ℕ) fun m hm ↦ by simp [hm] :
      HasSum (fun m : ℕ ↦ (if m = 1 then Complex.exp (Complex.I * (θ : ℂ)) else 0) * z ^ m)
        ((if (1 : ℕ) = 1 then Complex.exp (Complex.I * (θ : ℂ)) else 0) * z ^ 1))
  have hc := Complex.taylorCoeffZero_eq_of_hasSum_on_ball hsum k
  have hne : k ≠ 1 := by omega
  simpa [hne] using hc

/-! ### Lemma 1.2: Counterexample for complex `c₁`, real repair, and Schur repair -/

private noncomputable def kanasCounterexample (z : ℂ) : ℂ :=
  z * (z + Complex.I / 4) / (1 - Complex.I * z / 4)

private lemma isSchwarzMap_kanasCounterexample : Complex.IsSchwarzMap kanasCounterexample := by
  let a : ℂ := -(Complex.I / 4)
  have ha : ‖a‖ < 1 := by
    simp only [a, norm_neg, norm_div, Complex.norm_I, Complex.norm_ofNat]
    norm_num
  let ψ : ℂ → ℂ := fun z ↦ (z - a) / (1 - starRingEnd ℂ a * z)
  have hψ_diff : DifferentiableOn ℂ ψ (Metric.ball 0 1) :=
    TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one ha
  have hψ_maps : Set.MapsTo ψ (Metric.ball 0 1) (Metric.ball 0 1) :=
    TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one ha
  have hEq : kanasCounterexample = fun z ↦ z * ψ z := by
    ext z
    dsimp only [kanasCounterexample, ψ, a]
    have hconj : starRingEnd ℂ (-(Complex.I / 4)) = Complex.I / 4 := by
      simp only [map_neg, map_div₀, Complex.conj_I, map_ofNat]
      ring
    rw [hconj, sub_neg_eq_add]
    ring
  rw [hEq]
  refine Complex.isSchwarzMap_iff.mpr
    ⟨differentiableOn_id.mul hψ_diff, fun z hz ↦ ?_, by simp⟩
  rw [mem_ball_zero_iff, norm_mul]
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hψ1 : ‖ψ z‖ < 1 := mem_ball_zero_iff.mp (hψ_maps hz)
  nlinarith [norm_nonneg z, norm_nonneg (ψ z)]

private lemma taylorCoeffZero_kanasCounterexample_one_two_three :
    Complex.taylorCoeffZero kanasCounterexample 1 = Complex.I / 4 ∧
      Complex.taylorCoeffZero kanasCounterexample 2 = 15 / 16 ∧
      Complex.taylorCoeffZero kanasCounterexample 3 = 15 * Complex.I / 64 := by
  let r : ℂ := Complex.I / 4
  let a : ℕ → ℂ := fun m ↦ match m with
    | 0 => 0
    | 1 => r
    | k + 2 => r ^ (k + 2) + r ^ k
  have hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun m : ℕ ↦ a m * z ^ m) (kanasCounterexample z) := by
    intro z hz
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hnorm : ‖r * z‖ < 1 := by
      rw [norm_mul]
      have hr : ‖r‖ = 1 / 4 := by
        simp [r, Complex.norm_I]
      rw [hr]
      nlinarith [norm_nonneg z]
    have hgeom : HasSum (fun m : ℕ ↦ r ^ m * z ^ m) ((1 - r * z)⁻¹) := by
      simpa [mul_pow] using hasSum_geometric_of_norm_lt_one hnorm
    have h1 : HasSum (fun m : ℕ ↦ (if m = 0 then (0 : ℂ) else r ^ m) * z ^ m)
        ((r * z) * (1 - r * z)⁻¹) := by
      rw [← hasSum_nat_add_iff' 1]
      simp only [Finset.sum_range_one, pow_zero, mul_one, ↓reduceIte, sub_zero]
      refine (hgeom.mul_left (r * z)).congr_fun fun m ↦ ?_
      simp [pow_succ']
      ring
    have h2 : HasSum (fun m : ℕ ↦ (if m < 2 then (0 : ℂ) else r ^ (m - 2)) * z ^ m)
        (z ^ 2 * (1 - r * z)⁻¹) := by
      rw [← hasSum_nat_add_iff' 2]
      have hzero :
          (∑ x ∈ Finset.range 2, (if x < 2 then (0 : ℂ) else r ^ (x - 2)) * z ^ x) = 0 := by
        simp [Finset.sum_range_succ]
      rw [hzero, sub_zero]
      refine (hgeom.mul_left (z ^ 2)).congr_fun fun m ↦ ?_
      have hnot : ¬ (m + 2 < 2) := by omega
      simp [hnot, pow_add]
      ring
    have hadd := h1.add h2
    have hlim : r * z * (1 - r * z)⁻¹ + z ^ 2 * (1 - r * z)⁻¹ = kanasCounterexample z := by
      dsimp only [kanasCounterexample, r]
      ring
    rw [hlim] at hadd
    refine hadd.congr_fun fun m ↦ ?_
    rcases m with _ | _ | k
    · simp [a]
    · simp [a]
    · simp [a, Nat.add_eq_zero_iff]
      ring
  have hc1 := Complex.taylorCoeffZero_eq_of_hasSum_on_ball hsum 1
  have hc2 := Complex.taylorCoeffZero_eq_of_hasSum_on_ball hsum 2
  have hc3 := Complex.taylorCoeffZero_eq_of_hasSum_on_ball hsum 3
  refine ⟨?_, ?_, ?_⟩
  · simpa [a, r] using hc1
  · rw [hc2]
    dsimp [a, r]
    rw [show (Complex.I / 4) ^ 2 = -(1 / 16 : ℂ) by
      rw [div_pow, Complex.I_sq]; norm_num]
    norm_num
  · rw [hc3]
    dsimp [a, r]
    rw [show (Complex.I / 4) ^ 3 = -(Complex.I / 64) by
      rw [div_pow, show (Complex.I : ℂ) ^ 3 = -Complex.I by
        rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, Complex.I_sq]; ring]
      norm_num
      ring]
    ring

/-- Counterexample to the unconjugated complex statement of Lemma 1.2 (`main.tex:205-212`):
$u(z) = z(z + i/4)/(1 - iz/4)$ is a Schwarz map with $c_1 = i/4$, $c_2 = 15/16$, $c_3 = 15i/64$,
forcing $x = 15/17$ and $\xi = 15i/8$ with $\|\xi\| = 15/8 > 1$. -/
theorem not_forall_isSchwarzMap_unconjugated_kanas :
    ¬ ∀ u : ℂ → ℂ, Complex.IsSchwarzMap u →
      ∃ x ξ : ℂ, ‖x‖ ≤ 1 ∧ ‖ξ‖ ≤ 1 ∧
        Complex.taylorCoeffZero u 2 = (1 - Complex.taylorCoeffZero u 1 ^ 2) * x ∧
        Complex.taylorCoeffZero u 3 =
          (1 - Complex.taylorCoeffZero u 1 ^ 2) * (1 - ((‖x‖ ^ 2 : ℝ) : ℂ)) * ξ -
            Complex.taylorCoeffZero u 1 * (1 - Complex.taylorCoeffZero u 1 ^ 2) * x ^ 2 := by
  intro hall
  obtain ⟨x, ξ, _, hξ_le, h2, h3⟩ :=
    hall kanasCounterexample isSchwarzMap_kanasCounterexample
  obtain ⟨hc1, hc2, hc3⟩ := taylorCoeffZero_kanasCounterexample_one_two_three
  rw [hc1, hc2] at h2
  have h1c1 : (1 - (Complex.I / 4) ^ 2 : ℂ) = 17 / 16 := by
    rw [div_pow, Complex.I_sq]
    norm_num
  rw [h1c1] at h2
  have hx : x = 15 / 17 := by linear_combination -(16 / 17 : ℂ) * h2
  rw [hc1, hc3, h1c1, hx] at h3
  have hξ : ξ = 15 * Complex.I / 8 := by
    norm_num at h3
    linear_combination -(17 / 4 : ℂ) * h3
  have hnorm_ξ : ‖ξ‖ = 15 / 8 := by
    rw [hξ, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_I, Complex.norm_ofNat]
    norm_num
  linarith

/-- Universally valid conjugated repair of Lemma 1.2 (`main.tex:205-212`) for every
Schwarz map `u : ℂ → ℂ`: replacing `c₁²` by `‖c₁‖²` and `c₁` by `starRingEnd ℂ c₁` gives a
parameterization valid without assuming `c₁ ∈ ℝ`. -/
theorem lemma_1_repaired {u : ℂ → ℂ} (hu : Complex.IsSchwarzMap u) :
    ∃ x ξ : ℂ, ‖x‖ ≤ 1 ∧ ‖ξ‖ ≤ 1 ∧
      Complex.taylorCoeffZero u 2 =
        (1 - ((‖Complex.taylorCoeffZero u 1‖ ^ 2 : ℝ) : ℂ)) * x ∧
      Complex.taylorCoeffZero u 3 =
        (1 - ((‖Complex.taylorCoeffZero u 1‖ ^ 2 : ℝ) : ℂ)) *
            (1 - ((‖x‖ ^ 2 : ℝ) : ℂ)) * ξ -
          starRingEnd ℂ (Complex.taylorCoeffZero u 1) *
            (1 - ((‖Complex.taylorCoeffZero u 1‖ ^ 2 : ℝ) : ℂ)) * x ^ 2 := by
  have hc1_le : ‖Complex.taylorCoeffZero u 1‖ ≤ 1 := hu.norm_taylorCoeffZero_le_one 1
  rcases hc1_le.eq_or_lt with hc1_eq | hc1_lt
  · refine ⟨0, 0, by simp, by simp, ?_, ?_⟩
    · rw [lemma_2_eq_one_coeffs hu hc1_eq (by decide), hc1_eq]
      simp
    · rw [lemma_2_eq_one_coeffs hu hc1_eq (by decide), hc1_eq]
      simp
  · have hlt_d : ‖deriv u 0‖ < 1 := by simpa [Complex.taylorCoeffZero_one] using hc1_lt
    obtain ⟨g, _, hd1_le, hd2_le, h2_rep, h3_rep⟩ :=
      hu.exists_schur_coeff_two_three_repr hlt_d
    set d₁ : ℂ := deriv g 0
    set d₂ : ℂ := iteratedDeriv 2 g 0 / 2
    have h2_eq : Complex.taylorCoeffZero u 2 =
        (1 - ((‖Complex.taylorCoeffZero u 1‖ ^ 2 : ℝ) : ℂ)) * d₁ := by
      simpa [Complex.taylorCoeffZero_def, Nat.factorial] using h2_rep
    have h3_eq : Complex.taylorCoeffZero u 3 =
        (1 - ((‖Complex.taylorCoeffZero u 1‖ ^ 2 : ℝ) : ℂ)) * d₂ -
          starRingEnd ℂ (Complex.taylorCoeffZero u 1) *
            (1 - ((‖Complex.taylorCoeffZero u 1‖ ^ 2 : ℝ) : ℂ)) * d₁ ^ 2 := by
      simpa [Complex.taylorCoeffZero_def, Nat.factorial] using h3_rep
    rcases hd1_le.eq_or_lt with hd1_eq | hd1_lt
    · have hd2_0 : d₂ = 0 := by
        have hle0 : ‖d₂‖ ≤ 0 := by linarith [hd2_le, show 1 - ‖d₁‖ ^ 2 = 0 by rw [hd1_eq]; ring]
        exact norm_eq_zero.mp (le_antisymm hle0 (norm_nonneg d₂))
      refine ⟨d₁, 0, hd1_le, by simp, h2_eq, ?_⟩
      rw [h3_eq, hd2_0, hd1_eq]
      simp
    · have hpos : 0 < 1 - ‖d₁‖ ^ 2 := by nlinarith [norm_nonneg d₁]
      let ξ : ℂ := d₂ / ((1 - ‖d₁‖ ^ 2 : ℝ) : ℂ)
      have hξ_le : ‖ξ‖ ≤ 1 := by
        dsimp only [ξ]
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hpos.le]
        exact (div_le_one hpos).mpr hd2_le
      have hne : (1 - (‖d₁‖ : ℂ) ^ 2) ≠ 0 := by exact_mod_cast hpos.ne'
      refine ⟨d₁, ξ, hd1_le, hξ_le, h2_eq, ?_⟩
      rw [h3_eq]
      dsimp only [ξ]
      push_cast
      field_simp [hne]

/-- Verbatim statement of Lemma 1.2 (`main.tex:205-212`) when `c₁` is real
(`(Complex.taylorCoeffZero u 1).im = 0`). -/
theorem lemma_1_of_im_zero {u : ℂ → ℂ} (hu : Complex.IsSchwarzMap u)
    (him : (Complex.taylorCoeffZero u 1).im = 0) :
    ∃ x ξ : ℂ, ‖x‖ ≤ 1 ∧ ‖ξ‖ ≤ 1 ∧
      Complex.taylorCoeffZero u 2 = (1 - Complex.taylorCoeffZero u 1 ^ 2) * x ∧
      Complex.taylorCoeffZero u 3 =
        (1 - Complex.taylorCoeffZero u 1 ^ 2) * (1 - ((‖x‖ ^ 2 : ℝ) : ℂ)) * ξ -
          Complex.taylorCoeffZero u 1 * (1 - Complex.taylorCoeffZero u 1 ^ 2) * x ^ 2 := by
  obtain ⟨x, ξ, hx, hξ, h2, h3⟩ := lemma_1_repaired hu
  have hc1_real : Complex.taylorCoeffZero u 1 = ((Complex.taylorCoeffZero u 1).re : ℂ) :=
    Complex.ext rfl him
  have hconj : starRingEnd ℂ (Complex.taylorCoeffZero u 1) = Complex.taylorCoeffZero u 1 := by
    rw [hc1_real, Complex.conj_ofReal]
  have hnorm_sq : ((‖Complex.taylorCoeffZero u 1‖ ^ 2 : ℝ) : ℂ) =
      Complex.taylorCoeffZero u 1 ^ 2 := by
    rw [hc1_real, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    push_cast
    ring
  rw [hnorm_sq] at h2
  rw [hconj, hnorm_sq] at h3
  exact ⟨x, ξ, hx, hξ, h2, h3⟩

/-! ### Standing target symbols: Cayley kernel, power Cayley symbol, and Janowski symbol -/

/-- `Complex.cayleyCaratheodoryKernel` belongs to `IsSymmetricCaratheodorySymbol`. -/
theorem isSymmetricCaratheodorySymbol_cayleyCaratheodoryKernel :
    IsSymmetricCaratheodorySymbol Complex.cayleyCaratheodoryKernel := by
  refine isSymmetricCaratheodorySymbol_iff.mpr
    ⟨Complex.isNormalizedCaratheodory_cayleyCaratheodoryKernel, ?_, fun z _ ↦ ?_⟩
  · have h1 := Complex.iteratedDeriv_cayleyCaratheodoryKernel_zero (n := 1) le_rfl
    simp only [iteratedDeriv_one, Nat.factorial_one, Nat.cast_one, div_one] at h1
    rw [h1]
    norm_num
  · rw [Complex.cayleyCaratheodoryKernel_apply, Complex.cayleyCaratheodoryKernel_apply,
      map_div₀, map_add, map_sub, map_one]

/-- Origin Taylor coefficients of `Complex.cayleyCaratheodoryKernel` for `1 ≤ n`: `Bₙ = 2`. -/
theorem taylorCoeffZero_cayleyCaratheodoryKernel {n : ℕ} (hn : 1 ≤ n) :
    Complex.taylorCoeffZero Complex.cayleyCaratheodoryKernel n = 2 := by
  rw [Complex.taylorCoeffZero_def]
  exact Complex.iteratedDeriv_cayleyCaratheodoryKernel_zero hn

/-- For `0 < α ≤ 1`, `cayleyPowSymbol α` belongs to `IsSymmetricCaratheodorySymbol`. -/
theorem isSymmetricCaratheodorySymbol_cayleyPowSymbol {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    IsSymmetricCaratheodorySymbol (cayleyPowSymbol α) := by
  have hK := Complex.isNormalizedCaratheodory_cayleyCaratheodoryKernel
  have hK_diff : DifferentiableOn ℂ Complex.cayleyCaratheodoryKernel (Metric.ball 0 1) :=
    (Complex.isCaratheodoryOnDisc_iff.mp (Complex.isNormalizedCaratheodory_iff.mp hK).1).1
  have hK_slit : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      Complex.cayleyCaratheodoryKernel z ∈ Complex.slitPlane := fun z hz ↦
    Complex.mem_slitPlane_iff.mpr (Or.inl (hK.re_pos hz))
  have hφ_diff : DifferentiableOn ℂ (cayleyPowSymbol α) (Metric.ball 0 1) := by
    rw [cayleyPowSymbol_def]
    exact hK_diff.cpow_const hK_slit
  have hφ_re : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 ≤ (cayleyPowSymbol α z).re := by
    intro z hz
    have hw : 0 < (Complex.cayleyCaratheodoryKernel z).re := hK.re_pos hz
    have hw_ne : Complex.cayleyCaratheodoryKernel z ≠ 0 := hK.ne_zero hz
    have harg : |(Complex.cayleyCaratheodoryKernel z).arg| < Real.pi / 2 :=
      Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw)
    have him : |(Complex.log (Complex.cayleyCaratheodoryKernel z) * (α : ℂ)).im| < Real.pi / 2 := by
      have him_eq : (Complex.log (Complex.cayleyCaratheodoryKernel z) * (α : ℂ)).im =
          (Complex.cayleyCaratheodoryKernel z).arg * α := by
        simp [Complex.mul_im, Complex.log_im]
      rw [him_eq, abs_mul, abs_of_pos hα0]
      nlinarith [Real.pi_pos]
    rw [cayleyPowSymbol_apply, Complex.cpow_def_of_ne_zero hw_ne, Complex.exp_re]
    exact mul_nonneg (Real.exp_pos _).le (Real.cos_pos_of_mem_Ioo (abs_lt.mp him)).le
  have hφ_nc : Complex.IsNormalizedCaratheodory (cayleyPowSymbol α) :=
    Complex.isNormalizedCaratheodory_iff.mpr
      ⟨Complex.isCaratheodoryOnDisc_iff.mpr ⟨hφ_diff, hφ_re⟩, by simp [cayleyPowSymbol_apply]⟩
  have hK_d0 : deriv Complex.cayleyCaratheodoryKernel 0 = 2 := by
    have h1 := taylorCoeffZero_cayleyCaratheodoryKernel (n := 1) le_rfl
    rwa [Complex.taylorCoeffZero_one] at h1
  have hd0 : deriv (cayleyPowSymbol α) 0 = 2 * (α : ℂ) := by
    have hK_at : HasDerivAt Complex.cayleyCaratheodoryKernel 2 0 := by
      rw [← hK_d0]
      exact (hK_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))).hasDerivAt
    have hc_at : HasDerivAt (fun z ↦ Complex.cayleyCaratheodoryKernel z ^ (α : ℂ))
        ((α : ℂ) * Complex.cayleyCaratheodoryKernel 0 ^ ((α : ℂ) - 1) * 2) 0 :=
      hK_at.cpow_const (hK_slit 0 (mem_ball_self one_pos))
    have hderiv := hc_at.deriv
    rw [Complex.cayleyCaratheodoryKernel_zero, Complex.one_cpow, mul_one, mul_comm] at hderiv
    rw [cayleyPowSymbol_def]
    exact hderiv
  refine isSymmetricCaratheodorySymbol_iff.mpr ⟨hφ_nc, ?_, fun z hz ↦ ?_⟩
  · rw [hd0]
    norm_num [hα0]
  · have hK_conj : Complex.cayleyCaratheodoryKernel (starRingEnd ℂ z) =
        starRingEnd ℂ (Complex.cayleyCaratheodoryKernel z) :=
      (isSymmetricCaratheodorySymbol_iff.mp
        isSymmetricCaratheodorySymbol_cayleyCaratheodoryKernel).2.2 z hz
    have harg_ne : (Complex.cayleyCaratheodoryKernel z).arg ≠ Real.pi := by
      have harg := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (hK.re_pos hz))
      intro heq
      rw [heq, abs_of_pos Real.pi_pos] at harg
      linarith [Real.pi_pos]
    have hcpow := congrArg (starRingEnd ℂ)
      (Complex.cpow_conj (Complex.cayleyCaratheodoryKernel z) (α : ℂ) harg_ne)
    simp only [Complex.conj_ofReal, RingHomCompTriple.comp_apply, RingHom.id_apply] at hcpow
    rw [cayleyPowSymbol_apply, cayleyPowSymbol_apply, hK_conj, hcpow]

/-- Explicit 1st, 2nd, and 3rd origin Taylor coefficients of `cayleyPowSymbol α`:
`B₁ = 2α`, `B₂ = 2α²`, and `B₃ = (4α³ + 2α) / 3`. -/
theorem taylorCoeffZero_cayleyPowSymbol_one_two_three (α : ℝ) :
    Complex.taylorCoeffZero (cayleyPowSymbol α) 1 = 2 * (α : ℂ) ∧
      Complex.taylorCoeffZero (cayleyPowSymbol α) 2 = 2 * (α : ℂ) ^ 2 ∧
      Complex.taylorCoeffZero (cayleyPowSymbol α) 3 = (4 * (α : ℂ) ^ 3 + 2 * (α : ℂ)) / 3 := by
  have hK := Complex.isNormalizedCaratheodory_cayleyCaratheodoryKernel
  have hK_diff : DifferentiableOn ℂ Complex.cayleyCaratheodoryKernel (Metric.ball 0 1) :=
    (Complex.isCaratheodoryOnDisc_iff.mp (Complex.isNormalizedCaratheodory_iff.mp hK).1).1
  have hK_slit : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      Complex.cayleyCaratheodoryKernel z ∈ Complex.slitPlane := fun z hz ↦
    Complex.mem_slitPlane_iff.mpr (Or.inl (hK.re_pos hz))
  let p := Complex.cayleyCaratheodoryKernel
  let u := cayleyPowSymbol α
  have hu_diff : DifferentiableOn ℂ u (Metric.ball 0 1) := by
    dsimp only [u]
    rw [cayleyPowSymbol_def]
    exact hK_diff.cpow_const hK_slit
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hd : ∀ {G : ℂ → ℂ}, DifferentiableOn ℂ G (Metric.ball 0 1) →
      ∀ z ∈ Metric.ball (0 : ℂ) 1, HasDerivAt G (deriv G z) z :=
    fun hG _ hz ↦ (hG.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  have hp1_diff := hK_diff.deriv isOpen_ball
  have hp2_diff := hp1_diff.deriv isOpen_ball
  have hp3_diff := hp2_diff.deriv isOpen_ball
  have hu1_diff := hu_diff.deriv isOpen_ball
  have hu2_diff := hu1_diff.deriv isOpen_ball
  have hpu0 : (fun z ↦ p z * deriv u z) =ᶠ[𝓝 (0 : ℂ)] fun z ↦ (α : ℂ) * deriv p z * u z := by
    filter_upwards [isOpen_ball.mem_nhds h0] with z hz
    have hdu := ((hd hK_diff z hz).cpow_const (c := (α : ℂ)) (hK_slit z hz)).deriv
    have hdu' : deriv u z = (α : ℂ) * p z ^ ((α : ℂ) - 1) * deriv p z := by
      dsimp only [u, p]
      rw [cayleyPowSymbol_def]
      exact hdu
    rw [hdu']
    have hpow : p z * p z ^ ((α : ℂ) - 1) = u z := by
      dsimp only [u, p]
      rw [cayleyPowSymbol_apply]
      calc p z * p z ^ ((α : ℂ) - 1)
          = p z ^ (1 : ℂ) * p z ^ ((α : ℂ) - 1) := by rw [Complex.cpow_one]
        _ = p z ^ ((1 : ℂ) + ((α : ℂ) - 1)) := (Complex.cpow_add _ _ (hK.ne_zero hz)).symm
        _ = p z ^ (α : ℂ) := by ring_nf
    linear_combination (α : ℂ) * deriv p z * hpow
  have hpu1 : (fun z ↦ deriv p z * deriv u z + p z * deriv (deriv u) z) =ᶠ[𝓝 (0 : ℂ)]
      fun z ↦ (α : ℂ) * deriv (deriv p) z * u z + (α : ℂ) * deriv p z * deriv u z := by
    filter_upwards [isOpen_ball.mem_nhds h0, hpu0.eventuallyEq_nhds] with z hz hev
    have hL := (hd hK_diff z hz).fun_mul (hd hu1_diff z hz)
    have hR := ((hd hp1_diff z hz).const_mul (α : ℂ)).fun_mul (hd hu_diff z hz)
    linear_combination hL.deriv.symm.trans (hev.deriv_eq.trans hR.deriv)
  have hp0 : p 0 = 1 := Complex.cayleyCaratheodoryKernel_zero
  have hu0 : u 0 = 1 := by simp [u, cayleyPowSymbol_apply]
  have hp1_val : deriv p 0 = 2 := by
    have h := taylorCoeffZero_cayleyCaratheodoryKernel (n := 1) le_rfl
    rwa [Complex.taylorCoeffZero_one] at h
  have hp2_val : deriv (deriv p) 0 = 4 := by
    have h := taylorCoeffZero_cayleyCaratheodoryKernel (n := 2) (by decide)
    rw [Complex.taylorCoeffZero_def, iteratedDeriv_succ, iteratedDeriv_one] at h
    norm_num at h
    linear_combination 2 * h
  have hp3_val : deriv (deriv (deriv p)) 0 = 12 := by
    have h := taylorCoeffZero_cayleyCaratheodoryKernel (n := 3) (by decide)
    rw [Complex.taylorCoeffZero_def,
      show iteratedDeriv 3 p 0 = deriv (deriv (deriv p)) 0 by
        simp only [iteratedDeriv_succ, iteratedDeriv_zero]] at h
    norm_num at h
    linear_combination 6 * h
  have hu1_val : deriv u 0 = 2 * (α : ℂ) := by
    have h := hpu0.self_of_nhds
    dsimp only at h
    rw [hp0, hu0, hp1_val] at h
    linear_combination h
  have hu2_val : deriv (deriv u) 0 = 4 * (α : ℂ) ^ 2 := by
    have h := hpu1.self_of_nhds
    dsimp only at h
    rw [hp0, hu0, hp1_val, hp2_val, hu1_val] at h
    linear_combination h
  have hu3_val : deriv (deriv (deriv u)) 0 = 8 * (α : ℂ) ^ 3 + 4 * (α : ℂ) := by
    have hL := ((hd hp1_diff 0 h0).fun_mul (hd hu1_diff 0 h0)).fun_add
      ((hd hK_diff 0 h0).fun_mul (hd hu2_diff 0 h0))
    have hR := (((hd hp2_diff 0 h0).const_mul (α : ℂ)).fun_mul (hd hu_diff 0 h0)).fun_add
      (((hd hp1_diff 0 h0).const_mul (α : ℂ)).fun_mul (hd hu1_diff 0 h0))
    have hEq := hL.deriv.symm.trans (hpu1.deriv_eq.trans hR.deriv)
    dsimp only [p] at hp0 hp1_val hp2_val hp3_val
    rw [hp0, hu0, hp1_val, hp2_val, hp3_val, hu1_val, hu2_val] at hEq
    linear_combination hEq
  refine ⟨?_, ?_, ?_⟩
  · rw [Complex.taylorCoeffZero_one]
    exact hu1_val
  · rw [Complex.taylorCoeffZero_def, iteratedDeriv_succ, iteratedDeriv_one]
    change deriv (deriv u) 0 / ((2 : ℕ).factorial : ℂ) = _
    rw [hu2_val]
    norm_num
    ring
  · rw [Complex.taylorCoeffZero_def,
      show iteratedDeriv 3 u 0 = deriv (deriv (deriv u)) 0 by
        simp only [iteratedDeriv_succ, iteratedDeriv_zero]]
    rw [hu3_val]
    norm_num
    ring

/-- For `-1 ≤ B < A ≤ 1`, `janowskiSymbol A B` belongs to `IsSymmetricCaratheodorySymbol`. -/
theorem isSymmetricCaratheodorySymbol_janowskiSymbol {A B : ℝ} (hB : -1 ≤ B) (hBA : B < A)
    (hA : A ≤ 1) : IsSymmetricCaratheodorySymbol (janowskiSymbol A B) := by
  have hden_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, 1 + (B : ℂ) * z ≠ 0 := by
    intro z hz
    have hBz : ‖(B : ℂ) * z‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hB_abs : |B| ≤ 1 := abs_le.mpr ⟨hB, by linarith⟩
      have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
      calc |B| * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right hB_abs (norm_nonneg z)
        _ < 1 := by linarith
    intro h0
    have h1 : -((B : ℂ) * z) = 1 := by linear_combination -h0
    have hnorm : ‖(B : ℂ) * z‖ = 1 := by rw [← norm_neg, h1, norm_one]
    linarith
  have hdiff : DifferentiableOn ℂ (janowskiSymbol A B) (Metric.ball 0 1) := by
    rw [janowskiSymbol_def]
    exact ((differentiableOn_const 1).add ((differentiableOn_const (A : ℂ)).mul
      differentiableOn_id)).div
      ((differentiableOn_const 1).add ((differentiableOn_const (B : ℂ)).mul
        differentiableOn_id)) hden_ne
  have hre : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 ≤ (janowskiSymbol A B z).re := by
    intro z hz
    rw [janowskiSymbol_apply, Complex.div_re, ← add_div]
    have hns : 0 < Complex.normSq (1 + (B : ℂ) * z) := Complex.normSq_pos.mpr (hden_ne z hz)
    refine div_nonneg ?_ hns.le
    have hnum_eq :
        (1 + (A : ℂ) * z).re * (1 + (B : ℂ) * z).re +
            (1 + (A : ℂ) * z).im * (1 + (B : ℂ) * z).im =
          1 + (A + B) * z.re + A * B * ‖z‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.add_im, Complex.one_im, Complex.mul_im]
      ring
    rw [hnum_eq]
    set r : ℝ := ‖z‖
    have hr1 : r < 1 := mem_ball_zero_iff.mp hz
    rcases (norm_nonneg z).eq_or_lt with hr0 | hr_pos
    · have hz0 : z = 0 := norm_eq_zero.mp hr0.symm
      have hr_zero : r = 0 := hr0.symm
      rw [hz0, hr_zero]
      simp
    · have hcomb :
          (r + z.re) * (1 + A * r) * (1 + B * r) + (r - z.re) * (1 - A * r) * (1 - B * r) =
            2 * r * (1 + (A + B) * z.re + A * B * r ^ 2) := by ring
      have hre_abs : |z.re| ≤ r := Complex.abs_re_le_norm z
      have hrz1 : 0 ≤ r + z.re := by linarith [(abs_le.mp hre_abs).1]
      have hrz2 : 0 ≤ r - z.re := by linarith [(abs_le.mp hre_abs).2]
      have h1Ar_p : 0 < 1 + A * r := by nlinarith
      have h1Br_p : 0 < 1 + B * r := by nlinarith
      have h1Ar_m : 0 < 1 - A * r := by nlinarith
      have h1Br_m : 0 < 1 - B * r := by nlinarith
      have hprod_nn : 0 ≤ 2 * r * (1 + (A + B) * z.re + A * B * r ^ 2) := by
        rw [← hcomb]
        exact add_nonneg (mul_nonneg (mul_nonneg hrz1 h1Ar_p.le) h1Br_p.le)
          (mul_nonneg (mul_nonneg hrz2 h1Ar_m.le) h1Br_m.le)
      exact nonneg_of_mul_nonneg_right hprod_nn (by linarith)
  have hnc : Complex.IsNormalizedCaratheodory (janowskiSymbol A B) :=
    Complex.isNormalizedCaratheodory_iff.mpr
      ⟨Complex.isCaratheodoryOnDisc_iff.mpr ⟨hdiff, hre⟩, by simp [janowskiSymbol_apply]⟩
  have hd0 : deriv (janowskiSymbol A B) 0 = ((A - B : ℝ) : ℂ) := by
    have h1 : HasDerivAt (fun z : ℂ ↦ 1 + (A : ℂ) * z) (A : ℂ) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℂ)).const_mul (A : ℂ)).const_add 1
    have h2 : HasDerivAt (fun z : ℂ ↦ 1 + (B : ℂ) * z) (B : ℂ) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℂ)).const_mul (B : ℂ)).const_add 1
    have hd := (h1.fun_div h2 (by simp)).deriv
    simp only [mul_zero, add_zero, div_one, one_mul, one_pow] at hd
    rw [janowskiSymbol_def]
    simpa [Complex.ofReal_sub] using hd
  refine isSymmetricCaratheodorySymbol_iff.mpr ⟨hnc, ?_, fun z _ ↦ ?_⟩
  · rw [hd0, Complex.ofReal_re]
    linarith
  · rw [janowskiSymbol_apply, janowskiSymbol_apply, map_div₀, map_add, map_add, map_one,
      map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal]

/-- Explicit 1st, 2nd, and 3rd origin Taylor coefficients of `janowskiSymbol A B`:
`B₁ = A - B`, `B₂ = -B(A - B)`, and `B₃ = B²(A - B)` when `|B| ≤ 1`. -/
theorem taylorCoeffZero_janowskiSymbol_one_two_three {A B : ℝ} (hB_lo : -1 ≤ B) (hB_hi : B ≤ 1) :
    Complex.taylorCoeffZero (janowskiSymbol A B) 1 = ((A - B : ℝ) : ℂ) ∧
      Complex.taylorCoeffZero (janowskiSymbol A B) 2 = ((-B * (A - B) : ℝ) : ℂ) ∧
      Complex.taylorCoeffZero (janowskiSymbol A B) 3 = ((B ^ 2 * (A - B) : ℝ) : ℂ) := by
  have hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun m : ℕ ↦
        (if m = 0 then (1 : ℂ)
        else (-(B : ℂ)) ^ (m - 1) * ((A : ℂ) - (B : ℂ)) ) * z ^ m)
        (janowskiSymbol A B z) := by
    intro z hz
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hBz : ‖-(B : ℂ) * z‖ < 1 := by
      rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
      have hB_abs : |B| ≤ 1 := abs_le.mpr ⟨hB_lo, hB_hi⟩
      calc |B| * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right hB_abs (norm_nonneg z)
        _ < 1 := by linarith
    have hgeom : HasSum (fun m : ℕ ↦ (-(B : ℂ)) ^ m * z ^ m) ((1 + (B : ℂ) * z)⁻¹) := by
      have hg := hasSum_geometric_of_norm_lt_one hBz
      simpa [sub_neg_eq_add, neg_mul, ← mul_pow] using hg
    have htail : HasSum
        (fun m : ℕ ↦ (if m = 0 then (0 : ℂ)
          else (-(B : ℂ)) ^ (m - 1) * ((A : ℂ) - (B : ℂ))) * z ^ m)
        (((A : ℂ) - (B : ℂ)) * z * (1 + (B : ℂ) * z)⁻¹) := by
      rw [← hasSum_nat_add_iff' 1]
      simp only [Finset.sum_range_one, pow_zero, mul_one, ↓reduceIte, sub_zero]
      refine (hgeom.mul_left (((A : ℂ) - (B : ℂ)) * z)).congr_fun fun m ↦ ?_
      simp [pow_succ']
      ring
    have h1 := (hasSum_single (0 : ℕ) (fun m hm ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hm) :
      HasSum (fun m : ℕ ↦ if m = 0 then (1 : ℂ) else 0) 1).add htail
    simp only [↓reduceIte] at h1
    have hlim : 1 + ((A : ℂ) - (B : ℂ)) * z * (1 + (B : ℂ) * z)⁻¹ = janowskiSymbol A B z := by
      have hden : 1 + (B : ℂ) * z ≠ 0 := by
        intro h0
        have hneg : -(B : ℂ) * z = 1 := by linear_combination -h0
        have hnorm : ‖-(B : ℂ) * z‖ = 1 := by rw [hneg, norm_one]
        linarith
      rw [janowskiSymbol_apply]
      field_simp [hden]
      ring
    rw [hlim] at h1
    refine h1.congr_fun fun m ↦ ?_
    rcases m with _ | m
    · simp
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      ring
  have hc1 := Complex.taylorCoeffZero_eq_of_hasSum_on_ball hsum 1
  have hc2 := Complex.taylorCoeffZero_eq_of_hasSum_on_ball hsum 2
  have hc3 := Complex.taylorCoeffZero_eq_of_hasSum_on_ball hsum 3
  refine ⟨?_, ?_, ?_⟩
  · simpa using hc1
  · simpa [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_neg] using hc2
  · simpa [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_pow] using hc3

end Papers.arxiv_1908_07350
