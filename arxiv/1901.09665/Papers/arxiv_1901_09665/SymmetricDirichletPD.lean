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

public import Papers.arxiv_1901_09665.PDCharacterization
public import TauCeti.Probability.Distributions.Dirichlet.Aggregation
public import TauCeti.Probability.Distributions.Dirichlet.Marginal
public import TauCeti.Probability.Distributions.Dirichlet.MixedMoments

/-!
# Symmetric Dirichlet Instantiation of the Poisson–Dirichlet Superpopulation Model

This module proves under standard Lean axioms that the finite-dimensional symmetric Dirichlet
model $\mathrm{Dir}(|\alpha|, \dots, |\alpha|)$ on the $(s - 1)$-simplex (for $\alpha < 0$,
$s \ge 2$, $\theta = |\alpha| s$) genuinely instantiates `IsRandomDiscreteDist`,
`IsGibbsSuperpopulation`, and `IsPDSuperpopulation`, and proves that the conditioning event
`superpopJointMeasure μ P n {z | superpopFirstCount hn z.2 = l}` has strictly positive
probability for every $1 \le l \le n$ when $s \ge 2$, establishing joint non-vacuity of the main
theorems in `PDCharacterization` and `SuperpopulationGoodTuring`.

## Main declarations

* `symmDirichletWeights`: embeds `w ∈ EuclideanSpace ℝ (Fin s)` into `ℕ → ℝ` padded by `0`.
* `symmDirichlet_isRandomDiscreteDist`: `IsRandomDiscreteDist` witness for `dirichletMeasure`.
* `symmDirichlet_one_structuralMeasure_eq_dirac`,
  `not_symmDirichlet_one_isPDSuperpopulation`: proves that at $s = 1$ ($\alpha < 0$),
  `structuralMeasure` is `Measure.dirac 1` rather than a Beta law.
* `symmDirichlet_structuralMeasure_eq_betaMeasure`: proves
  `structuralMeasure = betaMeasure (1 - α) (|α| * s + α)` for $\alpha < 0$ and $s \ge 2$.
* `symmDirichlet_isGibbsSuperpopulation`: proves `IsGibbsSuperpopulation` with Gibbs weights
  `pdGibbsWeight α (|α| * s)`.
* `symmDirichlet_isPDSuperpopulation`: full `IsPDSuperpopulation` witness for symmetric Dirichlet
  superpopulations ($\alpha < 0$, $\theta = |\alpha| s$, $s \ge 2$).
* `symmDirichlet_firstCount_ne_zero`,
  `symmDirichlet_exactGoodTuring_eq_bayesianSequential`,
  `symmDirichlet_exactGoodTuring_eq_cond_orderedSpeciesFreq`: proves that $\{N_{1,n} = l\}$ has
  nonzero measure for all $1 \le l \le n$ when $s \ge 2$, and instantiates both forms of the
  Good–Turing / Bayesian nonparametric agreement theorem.

## Source correspondence

* Section 3, Proposition 2 and Remark 2 (`main.tex`, lines 291–313):
  `symmDirichlet_isGibbsSuperpopulation`,
  `symmDirichlet_one_structuralMeasure_eq_dirac`,
  `symmDirichlet_structuralMeasure_eq_betaMeasure`,
  `symmDirichlet_isPDSuperpopulation`,
  `symmDirichlet_exactGoodTuring_eq_bayesianSequential`,
  `symmDirichlet_exactGoodTuring_eq_cond_orderedSpeciesFreq`.
-/

public section

open MeasureTheory ProbabilityTheory Filter TauCeti.Probability
open scoped ENNReal NNReal Topology Finset

namespace Papers.arxiv_1901_09665

/-- Species probability weights on `ℕ` induced by a finite-dimensional simplex vector
`w : EuclideanSpace ℝ (Fin s)`, padded with `0` for indices `k ≥ s`. -/
def symmDirichletWeights (s : ℕ) (w : EuclideanSpace ℝ (Fin s)) (k : ℕ) : ℝ :=
  if hk : k < s then w ⟨k, hk⟩ else 0

@[simp, grind =]
theorem symmDirichletWeights_of_lt {s : ℕ} (w : EuclideanSpace ℝ (Fin s)) {k : ℕ} (hk : k < s) :
    symmDirichletWeights s w k = w ⟨k, hk⟩ :=
  dite_eq_left hk

@[simp, grind =]
theorem symmDirichletWeights_of_ge {s : ℕ} (w : EuclideanSpace ℝ (Fin s)) {k : ℕ} (hk : s ≤ k) :
    symmDirichletWeights s w k = 0 :=
  dite_eq_right (not_lt.mpr hk)

theorem measurable_symmDirichletWeights (s : ℕ) : Measurable (symmDirichletWeights s) := by
  rw [measurable_pi_iff]
  intro k
  by_cases hk : k < s
  · simpa [symmDirichletWeights, hk] using
      (PiLp.continuous_apply 2 (fun _ : Fin s ↦ ℝ) ⟨k, hk⟩).measurable
  · simp [symmDirichletWeights, hk]

/-- Any symmetric Dirichlet law on `Fin s` ($s \ge 1$) with parameter $|\alpha| > 0$ forms a
valid `IsRandomDiscreteDist`. -/
theorem symmDirichlet_isRandomDiscreteDist {s : ℕ} (hs : 1 ≤ s) {α : ℝ} (hα : α < 0) :
    IsRandomDiscreteDist (dirichletMeasure (fun _ : Fin s ↦ |α|)) (symmDirichletWeights s) := by
  let _ : Nonempty (Fin s) := ⟨⟨0, hs⟩⟩
  have ha : ∀ _ : Fin s, 0 < |α| := fun _ ↦ abs_pos.mpr hα.ne
  let _ : IsProbabilityMeasure (dirichletMeasure (fun _ : Fin s ↦ |α|)) :=
    isProbabilityMeasure_dirichletMeasure ha
  rw [isRandomDiscreteDist_def]
  refine ⟨inferInstance, measurable_symmDirichletWeights s, ?_⟩
  filter_upwards [ae_pos_dirichletMeasure (a := fun _ : Fin s ↦ |α|),
      ae_sum_eq_one_dirichletMeasure (a := fun _ : Fin s ↦ |α|)] with w hw hsum
  refine ⟨fun k ↦ ?_, ?_⟩
  · by_cases hk : k < s
    · rw [symmDirichletWeights_of_lt w hk]
      exact (hw ⟨k, hk⟩).le
    · rw [symmDirichletWeights_of_ge w (not_lt.mp hk)]
  · have hfin : HasSum (fun k : ℕ ↦ symmDirichletWeights s w k)
        (∑ k ∈ Finset.range s, symmDirichletWeights s w k) :=
      hasSum_sum_of_ne_finset_zero fun k hk ↦
        symmDirichletWeights_of_ge w (not_lt.mp (Finset.mem_range.not.mp hk))
    have hsum' : (∑ k ∈ Finset.range s, symmDirichletWeights s w k) = 1 := by
      calc
        (∑ k ∈ Finset.range s, symmDirichletWeights s w k)
          = ∑ k : Fin s, symmDirichletWeights s w k.1 :=
              (Fin.sum_univ_eq_sum_range (fun k ↦ symmDirichletWeights s w k) s).symm
        _ = ∑ k : Fin s, w k := Finset.sum_congr rfl fun k _ ↦ symmDirichletWeights_of_lt w k.2
        _ = 1 := hsum
    exact hsum' ▸ hfin

/-- **Structural distribution of the finite symmetric Dirichlet superpopulation**: for $\alpha < 0$
and $s \ge 2$, the size-biased pick $\tilde{P}_1$ has distribution
$\mathrm{Beta}(1 - \alpha, |\alpha| s + \alpha)$. -/
theorem symmDirichlet_structuralMeasure_eq_betaMeasure {s : ℕ} (hs : 2 ≤ s) {α : ℝ}
    (hα : α < 0) :
    structuralMeasure (dirichletMeasure (fun _ : Fin s ↦ |α|)) (symmDirichletWeights s) =
      betaMeasure (1 - α) (|α| * (s : ℝ) + α) := by
  have hs1 : 1 ≤ s := le_trans (by decide : 1 ≤ 2) hs
  have hP := symmDirichlet_isRandomDiscreteDist hs1 hα
  let μ := dirichletMeasure (fun _ : Fin s ↦ |α|)
  have ha : ∀ _ : Fin s, 0 < |α| := fun _ ↦ abs_pos.mpr hα.ne
  let _ : Nonempty (Fin s) := ⟨⟨0, hs1⟩⟩
  let _ : Nontrivial (Fin s) := Fin.nontrivial_iff_two_le.mpr hs
  have hmarg : μ.map (fun w ↦ w ⟨0, hs1⟩) = betaMeasure |α| (|α| * ((s : ℝ) - 1)) := by
    have hmap := map_eval_dirichletMeasure ha ⟨0, hs1⟩
    have hsum : (∑ j : Fin s with j ≠ ⟨0, hs1⟩, |α|) = |α| * ((s : ℝ) - 1) := by
      rw [Finset.sum_const, Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hs1, Nat.cast_one]
      ring
    rwa [hsum] at hmap
  have hα_pos : 0 < |α| := abs_pos.mpr hα.ne
  have hba_pos : 0 < |α| * ((s : ℝ) - 1) := by
    have hs2 : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
    nlinarith
  ext A hA
  have hlhs :
      structuralMeasure μ (symmDirichletWeights s) A =
        ∫⁻ w, ENNReal.ofReal ((s : ℝ) * w ⟨0, hs1⟩) * A.indicator 1 (w ⟨0, hs1⟩) ∂μ := by
    rw [← lintegral_indicator_one hA, hP.lintegral_structuralMeasure (measurable_one.indicator hA)]
    have htsum_eq : ∀ w : EuclideanSpace ℝ (Fin s),
        (∑' j : ℕ, ENNReal.ofReal (symmDirichletWeights s w j) *
            A.indicator 1 (symmDirichletWeights s w j)) =
          ∑ k : Fin s, ENNReal.ofReal (w k) * A.indicator 1 (w k) := by
      intro w
      have hfin : (∑' j : ℕ, ENNReal.ofReal (symmDirichletWeights s w j) *
            A.indicator 1 (symmDirichletWeights s w j)) =
          ∑ j ∈ Finset.range s, ENNReal.ofReal (symmDirichletWeights s w j) *
            A.indicator 1 (symmDirichletWeights s w j) := by
        refine tsum_eq_sum fun j hj ↦ ?_
        rw [symmDirichletWeights_of_ge w (not_lt.mp (Finset.mem_range.not.mp hj)),
          ENNReal.ofReal_zero, zero_mul]
      rw [hfin, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [symmDirichletWeights_of_lt w k.2]
    simp_rw [htsum_eq]
    have hsum_lint : ∀ (T : Finset (Fin s)),
        (∫⁻ w, ∑ k ∈ T, ENNReal.ofReal (w k) * A.indicator 1 (w k) ∂μ) =
          ∑ k ∈ T, ∫⁻ w, ENNReal.ofReal (w k) * A.indicator 1 (w k) ∂μ := by
      intro T
      induction T using Finset.induction_on with
      | empty => simp
      | @insert a T haT ih =>
        simp_rw [Finset.sum_insert haT]
        rw [lintegral_add_left ?_, ih]
        exact ((PiLp.continuous_apply 2 (fun _ : Fin s ↦ ℝ) a).measurable.ennreal_ofReal.mul
          ((measurable_one.indicator hA).comp
            (PiLp.continuous_apply 2 (fun _ : Fin s ↦ ℝ) a).measurable))
    rw [hsum_lint Finset.univ]
    have hcoord : ∀ k : Fin s,
        (∫⁻ w, ENNReal.ofReal (w k) * A.indicator 1 (w k) ∂μ) =
          ∫⁻ w, ENNReal.ofReal (w ⟨0, hs1⟩) * A.indicator 1 (w ⟨0, hs1⟩) ∂μ := by
      intro k
      let e : Equiv.Perm (Fin s) := Equiv.swap k ⟨0, hs1⟩
      have hmap : μ.map (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e) = μ := by
        have hcomp : (fun _ : Fin s ↦ |α|) ∘ ⇑e.symm = fun _ : Fin s ↦ |α| := rfl
        simpa [μ, hcomp] using map_reindex_dirichletMeasure (e := e) (a := fun _ : Fin s ↦ |α|)
      conv_lhs => rw [← hmap]
      have hlm := lintegral_map (μ := μ)
        (f := fun w : EuclideanSpace ℝ (Fin s) ↦ ENNReal.ofReal (w k) * A.indicator 1 (w k))
        ((PiLp.continuous_apply 2 (fun _ : Fin s ↦ ℝ) k).measurable.ennreal_ofReal.mul
          ((measurable_one.indicator hA).comp
            (PiLp.continuous_apply 2 (fun _ : Fin s ↦ ℝ) k).measurable))
        (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e).continuous.measurable
      rw [hlm]
      congr 1 with w
      have heval : (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e w) k = w ⟨0, hs1⟩ := by
        simp [e]
      rw [heval]
    simp_rw [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hlcm := lintegral_const_mul (μ := μ) (s : ℝ≥0∞)
      ((PiLp.continuous_apply 2 (fun _ : Fin s ↦ ℝ) ⟨0, hs1⟩).measurable.ennreal_ofReal.mul
        ((measurable_one.indicator hA).comp
          (PiLp.continuous_apply 2 (fun _ : Fin s ↦ ℝ) ⟨0, hs1⟩).measurable))
    have hlcm' :
        (s : ℝ≥0∞) * ∫⁻ w, ENNReal.ofReal (w ⟨0, hs1⟩) * A.indicator 1 (w ⟨0, hs1⟩) ∂μ =
          ∫⁻ w, (s : ℝ≥0∞) * (ENNReal.ofReal (w ⟨0, hs1⟩) * A.indicator 1 (w ⟨0, hs1⟩)) ∂μ :=
      hlcm.symm
    rw [hlcm']
    refine lintegral_congr_ae ?_
    filter_upwards [ae_pos_dirichletMeasure (a := fun _ : Fin s ↦ |α|)] with w _hw
    rw [← mul_assoc, ← ENNReal.ofReal_natCast s, ← ENNReal.ofReal_mul (Nat.cast_nonneg s)]
  rw [hlhs]
  have hpush :
      ∫⁻ w, ENNReal.ofReal ((s : ℝ) * w ⟨0, hs1⟩) * A.indicator 1 (w ⟨0, hs1⟩) ∂μ =
        ∫⁻ q, ENNReal.ofReal ((s : ℝ) * q) * A.indicator 1 q
          ∂betaMeasure |α| (|α| * ((s : ℝ) - 1)) := by
    rw [← hmarg]
    symm
    exact lintegral_map
      (((measurable_const.mul measurable_id).ennreal_ofReal).mul (measurable_one.indicator hA))
      (PiLp.continuous_apply 2 (fun _ : Fin s ↦ ℝ) ⟨0, hs1⟩).measurable
  rw [hpush, betaMeasure, betaMeasure, withDensity_apply _ hA]
  have hwd := lintegral_withDensity_eq_lintegral_mul volume
    (f := betaPDF |α| (|α| * ((s : ℝ) - 1)))
    (g := fun q : ℝ ↦ ENNReal.ofReal ((s : ℝ) * q) * A.indicator 1 q)
    (measurable_betaPDFReal _ _).ennreal_ofReal
    (((measurable_const.mul measurable_id).ennreal_ofReal).mul (measurable_one.indicator hA))
  change ∫⁻ q, ENNReal.ofReal ((s : ℝ) * q) * A.indicator 1 q
      ∂volume.withDensity (betaPDF |α| (|α| * ((s : ℝ) - 1))) = _
  rw [hwd]
  have h1 :
      (∫⁻ a, (betaPDF |α| (|α| * ((s : ℝ) - 1)) *
          fun q ↦ ENNReal.ofReal ((s : ℝ) * q) * A.indicator 1 q) a) =
        ∫⁻ q in A, ENNReal.ofReal (betaPDFReal |α| (|α| * ((s : ℝ) - 1)) q * ((s : ℝ) * q)) := by
    rw [← lintegral_indicator hA]
    refine lintegral_congr_ae (ae_of_all _ fun q ↦ ?_)
    dsimp only [Pi.mul_apply]
    by_cases hq : q ∈ A
    · rw [Set.indicator_of_mem hq, Set.indicator_of_mem hq, Pi.one_apply, mul_one, betaPDF,
        ← ENNReal.ofReal_mul (betaPDFReal_nonneg hα_pos hba_pos q)]
    · rw [Set.indicator_of_notMem hq, Set.indicator_of_notMem hq, mul_zero, mul_zero]
  rw [h1]
  refine setLIntegral_congr_fun hA (fun q _ ↦ ?_)
  rw [betaPDF]
  congr 1
  by_cases hq : 0 < q ∧ q < 1
  · rw [betaPDFReal, ite_eq_left hq, betaPDFReal, ite_eq_left hq]
    have h1α_eq : 1 - α - 1 = -α := by ring
    have hsum_eq : |α| + |α| * ((s : ℝ) - 1) = |α| * (s : ℝ) := by ring
    have hsum2_eq : 1 - α + (|α| * (s : ℝ) + α) = |α| * (s : ℝ) + 1 := by ring
    have hb_eq : |α| * (s : ℝ) + α - 1 = |α| * ((s : ℝ) - 1) - 1 := by
      rw [abs_of_neg hα]; ring
    have hbeta_rel :
        beta (1 - α) (|α| * (s : ℝ) + α) =
          beta |α| (|α| * ((s : ℝ) - 1)) / (s : ℝ) := by
      rw [beta, beta, hsum_eq, hsum2_eq,
        show 1 - α = |α| + 1 by rw [abs_of_neg hα]; ring,
        show |α| * (s : ℝ) + α = |α| * ((s : ℝ) - 1) by rw [abs_of_neg hα]; ring,
        Real.Gamma_add_one hα_pos.ne',
        Real.Gamma_add_one (mul_pos hα_pos (by exact_mod_cast hs1 : (0 : ℝ) < (s : ℝ))).ne']
      have hs0 : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hG1 : Real.Gamma |α| ≠ 0 := (Real.Gamma_pos_of_pos hα_pos).ne'
      have hG2 : Real.Gamma (|α| * ((s : ℝ) - 1)) ≠ 0 := (Real.Gamma_pos_of_pos hba_pos).ne'
      have hG3 : Real.Gamma (|α| * (s : ℝ)) ≠ 0 :=
        (Real.Gamma_pos_of_pos (mul_pos hα_pos (by exact_mod_cast hs1 : (0 : ℝ) < (s : ℝ)))).ne'
      field_simp [hs0, hα_pos.ne', hG1, hG2, hG3]
    rw [hbeta_rel, hb_eq, h1α_eq,
      show |α| - 1 = -α - 1 by rw [abs_of_neg hα],
      show q ^ (-α) = q ^ (-α - 1) * q by
        rw [← Real.rpow_add_one hq.1.ne']; ring_nf]
    have hs0 : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hbp : beta |α| (|α| * ((s : ℝ) - 1)) ≠ 0 := (beta_pos hα_pos hba_pos).ne'
    field_simp [hs0, hbp]
  · rw [betaPDFReal, ite_eq_right hq, betaPDFReal, ite_eq_right hq, zero_mul]

private lemma gamma_add_nat_eq_ascPochhammer {x : ℝ} (hx : 0 < x) (r : ℕ) :
    Real.Gamma (x + (r : ℝ)) = (ascPochhammer ℝ r).eval x * Real.Gamma x := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc, Real.Gamma_add_one (by positivity), ih,
      ascPochhammer_succ_eval]
    ring

private lemma descFactorial_mul_abs_div_eq_prod {s k : ℕ} (hs : 1 ≤ s) (hk : 1 ≤ k)
    {α : ℝ} (hα : α < 0) :
    (s.descFactorial k : ℝ) * |α| ^ k / (|α| * (s : ℝ)) =
      ∏ i ∈ Finset.range (k - 1), (|α| * (s : ℝ) + α + (i : ℝ) * α) := by
  have hα_pos : 0 < |α| := abs_pos.mpr hα.ne
  have hα1 : |α| = -α := abs_of_neg hα
  have hθ0 : |α| * (s : ℝ) ≠ 0 := (mul_pos hα_pos (by exact_mod_cast hs)).ne'
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_one.mpr hk
  rw [Nat.add_sub_cancel]
  induction k' with
  | zero =>
    simp only [zero_add, Nat.descFactorial_one, pow_one, Finset.range_zero, Finset.prod_empty]
    rw [div_eq_one_iff_eq hθ0, mul_comm]
  | succ k' ih =>
    rw [Finset.prod_range_succ, Nat.descFactorial_succ s (k' + 1), Nat.cast_mul, pow_succ]
    by_cases hks : k' + 1 ≤ s
    · rw [← ih (by omega), Nat.cast_sub hks, Nat.cast_add, Nat.cast_one, hα1]
      field_simp [hθ0]
      ring
    · have hzero1 : s - (k' + 1) = 0 := by omega
      rw [hzero1, Nat.cast_zero, zero_mul, zero_mul, zero_div]
      have hzero2 : (∏ i ∈ Finset.range (k' + 1), (|α| * (s : ℝ) + α + (i : ℝ) * α)) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_range.mpr (by omega : s - 1 < k' + 1)) ?_
        rw [Nat.cast_sub hs, Nat.cast_one, hα1]; ring
      rw [← Finset.prod_range_succ, hzero2]

/-- Mixed Dirichlet moment evaluation for `kingmanEPPF` under the symmetric Dirichlet prior
$\mathrm{Dir}(|\alpha|, \dots, |\alpha|)$: for $\alpha < 0$, $s \ge 1$, $k \ge 1$, and any
block-size tuple $m : \mathrm{Fin}\,k \to \mathbb{N}$ of nonempty blocks (`∀ j, 1 ≤ m j`),
`kingmanEPPF (dirichletMeasure (fun _ : Fin s ↦ |α|)) (symmDirichletWeights s) m =
  pdGibbsWeight α (|α| * s) (∑ j, m j) k * ∏ j, (ascPochhammer ℝ (m j - 1)).eval (1 - α)`. -/
theorem symmDirichlet_kingmanEPPF_eq {s : ℕ} (hs : 1 ≤ s) {α : ℝ} (hα : α < 0)
    {k : ℕ} (hk : 1 ≤ k) (m : Fin k → ℕ) (hm : ∀ j, 1 ≤ m j) :
    kingmanEPPF (dirichletMeasure (fun _ : Fin s ↦ |α|)) (symmDirichletWeights s) m =
      pdGibbsWeight α (|α| * (s : ℝ)) (∑ j, m j) k *
        ∏ j : Fin k, (ascPochhammer ℝ (m j - 1)).eval (1 - α) := by
  let _ : Nonempty (Fin s) := ⟨⟨0, hs⟩⟩
  have ha : ∀ _ : Fin s, 0 < |α| := fun _ ↦ abs_pos.mpr hα.ne
  let μ := dirichletMeasure (fun _ : Fin s ↦ |α|)
  have hα_pos : 0 < |α| := abs_pos.mpr hα.ne
  have hα1 : |α| = -α := abs_of_neg hα
  have h_one_sub_α : 1 - α = |α| + 1 := by rw [hα1]; ring
  rw [kingmanEPPF_def]
  have hn_pos : 1 ≤ ∑ j : Fin k, m j := by
    have hj0 : (⟨0, hk⟩ : Fin k) ∈ Finset.univ := Finset.mem_univ _
    exact le_trans (hm ⟨0, hk⟩) (Finset.single_le_sum (fun j _ ↦ Nat.zero_le (m j)) hj0)
  have h_out : ∀ f : Fin k ↪ ℕ, (¬ ∀ j, f j < s) →
      (∫ w, (∏ j : Fin k, symmDirichletWeights s w (f j) ^ m j) ∂μ) = 0 := by
    intro f hnot
    push Not at hnot
    obtain ⟨j₀, hj₀⟩ := hnot
    have hzero : (fun w : EuclideanSpace ℝ (Fin s) ↦
        ∏ j : Fin k, symmDirichletWeights s w (f j) ^ m j) = fun _ ↦ 0 := by
      ext w
      refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
      rw [symmDirichletWeights_of_ge w hj₀, zero_pow (Nat.ne_of_gt (hm j₀))]
    rw [hzero]
    exact integral_zero _ _
  have h_in : ∀ g : Fin k ↪ Fin s,
      (∫ w, (∏ j : Fin k, symmDirichletWeights s w (g j).1 ^ m j) ∂μ) =
        (|α| ^ k * (∏ j : Fin k, (ascPochhammer ℝ (m j - 1)).eval (1 - α))) /
          ((|α| * (s : ℝ)) * (ascPochhammer ℝ ((∑ j, m j) - 1)).eval (|α| * (s : ℝ) + 1)) := by
    intro g
    let q : Fin s → ℕ := fun i ↦ if hi : ∃ j : Fin k, g j = i then m hi.choose else 0
    have hprod_eq : ∀ w : EuclideanSpace ℝ (Fin s),
        (∏ j : Fin k, symmDirichletWeights s w (g j).1 ^ m j) = ∏ i : Fin s, w i ^ q i := by
      intro w
      have h1 : ∀ j : Fin k, symmDirichletWeights s w (g j).1 ^ m j = w (g j) ^ q (g j) := by
        intro j
        rw [symmDirichletWeights_of_lt w (g j).2]
        have hex : ∃ j' : Fin k, g j' = g j := ⟨j, rfl⟩
        have hch : hex.choose = j := g.injective hex.choose_spec
        simp only [q, dite_eq_left hex, hch]
      simp_rw [h1]
      symm
      calc
        ∏ i : Fin s, w i ^ q i
          = ∏ i ∈ Finset.univ.image g, w i ^ q i := by
              symm
              refine Finset.prod_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
              have hnot : ¬ ∃ j : Fin k, g j = i := by simpa using hi
              simp [q, dite_eq_right hnot]
        _ = ∏ j : Fin k, w (g j) ^ q (g j) :=
              Finset.prod_image fun a _ b _ hab ↦ g.injective hab
    simp_rw [hprod_eq]
    rw [integral_prod_pow_dirichletMeasure ha q]
    have hsum_q : ∑ i : Fin s, (q i : ℝ) = ∑ j : Fin k, (m j : ℝ) := by
      have hsub :
          ∑ i : Fin s, (q i : ℝ) = ∑ i ∈ Finset.univ.image g, (q i : ℝ) := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
        have hnot : ¬ ∃ j : Fin k, g j = i := by simpa using hi
        simp [q, dite_eq_right hnot]
      rw [hsub, Finset.sum_image fun a _ b _ hab ↦ g.injective hab]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hex : ∃ j' : Fin k, g j' = g j := ⟨j, rfl⟩
      simp [q, dite_eq_left hex]
    have hsum_a : ∑ _i : Fin s, |α| = |α| * (s : ℝ) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hprod_gamma :
        (∏ i : Fin s, Real.Gamma (|α| + (q i : ℝ)) / Real.Gamma |α|) =
          |α| ^ k * (∏ j : Fin k, (ascPochhammer ℝ (m j - 1)).eval (1 - α)) := by
      have hout :
          (∏ i : Fin s, Real.Gamma (|α| + (q i : ℝ)) / Real.Gamma |α|) =
            ∏ i ∈ Finset.univ.image g, Real.Gamma (|α| + (q i : ℝ)) / Real.Gamma |α| := by
        symm
        refine Finset.prod_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
        have hnot : ¬ ∃ j : Fin k, g j = i := by simpa using hi
        simp [q, dite_eq_right hnot, (Real.Gamma_pos_of_pos hα_pos).ne']
      rw [hout, Finset.prod_image fun a _ b _ hab ↦ g.injective hab]
      have hterm : ∀ j : Fin k,
          Real.Gamma (|α| + (q (g j) : ℝ)) / Real.Gamma |α| =
            |α| * (ascPochhammer ℝ (m j - 1)).eval (1 - α) := by
        intro j
        have hex : ∃ j' : Fin k, g j' = g j := ⟨j, rfl⟩
        have hqgj : q (g j) = m j := by simp [q, dite_eq_left hex]
        rw [hqgj]
        obtain ⟨r, hr⟩ := Nat.exists_eq_add_one.mpr (hm j)
        rw [hr, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one,
          show |α| + ((r : ℝ) + 1) = (|α| + 1) + (r : ℝ) by ring,
          gamma_add_nat_eq_ascPochhammer (by linarith : 0 < |α| + 1) r,
          ← h_one_sub_α, h_one_sub_α, Real.Gamma_add_one hα_pos.ne']
        have hG1 : Real.Gamma (|α|) ≠ 0 := (Real.Gamma_pos_of_pos hα_pos).ne'
        field_simp [hG1]
      simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
    have hden_gamma :
        Real.Gamma (∑ i : Fin s, |α|) /
            Real.Gamma ((∑ i : Fin s, |α|) + ∑ i : Fin s, (q i : ℝ)) =
          1 / ((|α| * (s : ℝ)) *
            (ascPochhammer ℝ ((∑ j, m j) - 1)).eval (|α| * (s : ℝ) + 1)) := by
      rw [hsum_a, hsum_q, ← Nat.cast_sum]
      obtain ⟨r, hr⟩ := Nat.exists_eq_add_one.mpr hn_pos
      rw [hr, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one,
        show |α| * (s : ℝ) + ((r : ℝ) + 1) = (|α| * (s : ℝ) + 1) + (r : ℝ) by ring,
        gamma_add_nat_eq_ascPochhammer (by positivity : 0 < |α| * (s : ℝ) + 1) r]
      have hθ0 : 0 < |α| * (s : ℝ) := mul_pos hα_pos (by exact_mod_cast hs)
      have hG1 : Real.Gamma (|α| * (s : ℝ)) ≠ 0 := (Real.Gamma_pos_of_pos hθ0).ne'
      have hG_rec : Real.Gamma (|α| * (s : ℝ) + 1) = (|α| * (s : ℝ)) * Real.Gamma (|α| * (s : ℝ)) :=
        Real.Gamma_add_one hθ0.ne'
      rw [hG_rec]
      field_simp [hθ0.ne', hG1]
    rw [hden_gamma, hprod_gamma]
    ring
  have htsum_eq :
      (∑' f : Fin k ↪ ℕ, ∫ w, (∏ j : Fin k, symmDirichletWeights s w (f j) ^ m j) ∂μ) =
        ∑' g : Fin k ↪ Fin s,
          ∫ w, (∏ j : Fin k, symmDirichletWeights s w (g j).1 ^ m j) ∂μ := by
    let incl : (Fin k ↪ Fin s) → (Fin k ↪ ℕ) := fun g ↦ g.trans ⟨Fin.val, Fin.val_injective⟩
    have hinj : Function.Injective incl := by
      intro g₁ g₂ heq
      ext1 j
      exact Fin.val_injective (DFunLike.congr_fun heq j)
    have hzero : ∀ f : Fin k ↪ ℕ, f ∉ Set.range incl →
        (∫ w, (∏ j : Fin k, symmDirichletWeights s w (f j) ^ m j) ∂μ) = 0 := by
      intro f hf
      refine h_out f ?_
      intro hlt
      apply hf
      refine ⟨⟨fun j ↦ ⟨f j, hlt j⟩, fun a b hab ↦ f.injective (congrArg Fin.val hab)⟩, ?_⟩
      ext j
      rfl
    have hsum_in : Summable
        (fun g : Fin k ↪ Fin s ↦ ∫ w, (∏ j : Fin k, symmDirichletWeights s w (g j).1 ^ m j) ∂μ) :=
      Summable.of_finite
    exact (hinj.hasSum_iff hzero).mp hsum_in.hasSum |>.tsum_eq.symm ▸ rfl
  rw [htsum_eq, tsum_fintype]
  simp_rw [h_in]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_fin,
    Fintype.card_fin, nsmul_eq_mul, pdGibbsWeight_def, ascStepFactorial_def]
  have hdesc_eq := descFactorial_mul_abs_div_eq_prod hs hk hα
  have hpoch_ne : (ascPochhammer ℝ ((∑ j, m j) - 1)).eval (|α| * (s : ℝ) + 1) ≠ 0 :=
    (ascPochhammer_pos _ _ (by positivity)).ne'
  have hθ0 : |α| * (s : ℝ) ≠ 0 := (mul_pos hα_pos (by exact_mod_cast hs)).ne'
  rw [← hdesc_eq]
  field_simp [hθ0, hpoch_ne]

/-- The finite symmetric Dirichlet prior $\mathrm{Dir}(|\alpha|, \dots, |\alpha|)$ on `Fin s`
($s \ge 1$, $\alpha < 0$) induces a `IsGibbsSuperpopulation` with Poisson–Dirichlet Gibbs weights
`pdGibbsWeight α (|α| * s)`. -/
theorem symmDirichlet_isGibbsSuperpopulation {s : ℕ} (hs : 1 ≤ s) {α : ℝ} (hα : α < 0) :
    IsGibbsSuperpopulation (dirichletMeasure (fun _ : Fin s ↦ |α|)) (symmDirichletWeights s) α
      (pdGibbsWeight α (|α| * (s : ℝ))) := by
  have hP := symmDirichlet_isRandomDiscreteDist hs hα
  have hPD : IsPDParameter α (|α| * (s : ℝ)) := by
    rw [isPDParameter_iff]
    exact Or.inr ⟨hα, s, hs, rfl⟩
  refine ⟨hP, hPD.isGibbsWeights, fun n hn π ↦ ?_⟩
  have hn0 : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one hn
  let _ : Nonempty (Fin n) := ⟨⟨0, hn0⟩⟩
  rw [hP.measureReal_sampleFinpartition_eq_kingmanEPPF π]
  let m : Fin π.parts.card → ℕ := fun j ↦ (orderedPartsEquiv π j).1.card
  have hm : ∀ j, 1 ≤ m j := fun j ↦
    Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr
      (π.ne_bot (orderedPartsEquiv π j).2))
  have hk : 1 ≤ π.parts.card := (π.parts_nonempty (Finset.univ_nonempty.ne_empty)).card_pos
  have hsum_m : ∑ j : Fin π.parts.card, m j = n := by
    have h1 : (∑ j : Fin π.parts.card, m j) = ∑ B : ↥π.parts, B.1.card :=
      Fintype.sum_equiv (orderedPartsEquiv π) _ (fun B : ↥π.parts ↦ B.1.card) (fun _ ↦ rfl)
    have h2 : (∑ B : ↥π.parts, B.1.card) = ∑ B ∈ π.parts, B.card :=
      Finset.univ_eq_attach (s := π.parts) ▸ Finset.sum_attach π.parts (fun B ↦ B.card)
    exact h1.trans (h2.trans (π.sum_card_parts.trans (by simp)))
  rw [symmDirichlet_kingmanEPPF_eq hs hα hk m hm, hsum_m, gibbsEPPF_def]
  simp only [Finset.card_univ, Fintype.card_fin]
  congr 1
  have hprod :
      (∏ j : Fin π.parts.card, (ascPochhammer ℝ (m j - 1)).eval (1 - α)) =
        ∏ B : ↥π.parts, (ascPochhammer ℝ (B.1.card - 1)).eval (1 - α) :=
    Fintype.prod_equiv (orderedPartsEquiv π)
      (fun j ↦ (ascPochhammer ℝ (m j - 1)).eval (1 - α))
      (fun B : ↥π.parts ↦ (ascPochhammer ℝ (B.1.card - 1)).eval (1 - α)) (fun _ ↦ rfl)
  rw [hprod]
  exact Finset.univ_eq_attach (s := π.parts) ▸
    Finset.prod_attach π.parts (fun B ↦ (ascPochhammer ℝ (B.card - 1)).eval (1 - α))

/-- **Full concrete `IsPDSuperpopulation` witness**: for any $\alpha < 0$ and integer $s \ge 2$,
the symmetric Dirichlet distribution $\mathrm{Dir}(|\alpha|, \dots, |\alpha|)$ on `Fin s` is a
two-parameter Poisson–Dirichlet superpopulation with $\theta = |\alpha| s$. -/
theorem symmDirichlet_isPDSuperpopulation {s : ℕ} (hs : 2 ≤ s) {α : ℝ} (hα : α < 0) :
    IsPDSuperpopulation (dirichletMeasure (fun _ : Fin s ↦ |α|)) (symmDirichletWeights s) α
      (|α| * (s : ℝ)) := by
  have hs1 : 1 ≤ s := le_trans (by decide : 1 ≤ 2) hs
  have hPD : IsPDParameter α (|α| * (s : ℝ)) := by
    rw [isPDParameter_iff]
    exact Or.inr ⟨hα, s, hs1, rfl⟩
  exact ⟨hPD,
    symmDirichlet_isGibbsSuperpopulation hs1 hα,
    symmDirichlet_structuralMeasure_eq_betaMeasure hs hα⟩

/-- In the degenerate one-species case $s = 1$ ($\alpha < 0$, $\theta = |\alpha|$), the structural
distribution of $\mathrm{Dir}(|\alpha|)$ is the Dirac point mass at $1$, contrasting with the
$\mathrm{Beta}(1 - \alpha, |\alpha| s + \alpha)$ structural law for $s \ge 2$. -/
theorem symmDirichlet_one_structuralMeasure_eq_dirac {α : ℝ} (hα : α < 0) :
    structuralMeasure (dirichletMeasure (fun _ : Fin 1 ↦ |α|)) (symmDirichletWeights 1) =
      Measure.dirac 1 := by
  have hP := symmDirichlet_isRandomDiscreteDist le_rfl hα
  have ha : ∀ _ : Fin 1, 0 < |α| := fun _ ↦ abs_pos.mpr hα.ne
  have hdirac := dirichletMeasure_eq_dirac_of_card_eq_one ha (Fintype.card_fin 1)
  set w₁ : EuclideanSpace ℝ (Fin 1) := (EuclideanSpace.equiv (Fin 1) ℝ).symm fun _ ↦ 1
  ext A hA
  rw [← lintegral_indicator_one hA,
    hP.lintegral_structuralMeasure (measurable_one.indicator hA), hdirac]
  have hm_sum : Measurable fun w : EuclideanSpace ℝ (Fin 1) ↦
      ∑' j : ℕ, ENNReal.ofReal (symmDirichletWeights 1 w j) *
        A.indicator 1 (symmDirichletWeights 1 w j) :=
    Measurable.tsum fun j ↦
      (((measurable_pi_apply j).comp (measurable_symmDirichletWeights 1)).ennreal_ofReal).mul
        ((measurable_one.indicator hA).comp
          ((measurable_pi_apply j).comp (measurable_symmDirichletWeights 1)))
  rw [lintegral_dirac' w₁ hm_sum, tsum_eq_single 0]
  · have hw0 : symmDirichletWeights 1 w₁ 0 = 1 := by
      rw [symmDirichletWeights_of_lt w₁ Nat.one_pos]
      simp [w₁]
    rw [hw0, ENNReal.ofReal_one, one_mul, Measure.dirac_apply' 1 hA]
  · intro j hj
    have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hj
    rw [symmDirichletWeights_of_ge w₁ hj1, ENNReal.ofReal_zero, zero_mul]

/-- Because $s = 1$ yields a Dirac structural law rather than a Beta distribution on $(0, 1)$,
`(dirichletMeasure (fun _ : Fin 1 ↦ |α|), symmDirichletWeights 1)` does not satisfy
`IsPDSuperpopulation` at $\theta = |\alpha|$. -/
theorem not_symmDirichlet_one_isPDSuperpopulation {α : ℝ} (hα : α < 0) :
    ¬ IsPDSuperpopulation (dirichletMeasure (fun _ : Fin 1 ↦ |α|)) (symmDirichletWeights 1) α
      |α| := by
  intro hPD
  have hpos := hPD.theta_add_alpha_pos
  rw [abs_of_neg hα] at hpos
  linarith

/-- **Joint non-vacuity of the Good–Turing conditioning event**: under the symmetric Dirichlet
superpopulation with $\alpha < 0$ and $s \ge 2$, the conditioning event $\{N_{1,n} = l\}$ has
strictly positive probability for every $1 \le l \le n$. -/
theorem symmDirichlet_firstCount_ne_zero {s : ℕ} (hs : 2 ≤ s) {α : ℝ} (hα : α < 0)
    {n l : ℕ} (hl : 1 ≤ l) (hln : l ≤ n) :
    superpopJointMeasure (dirichletMeasure (fun _ : Fin s ↦ |α|)) (symmDirichletWeights s) n
      {z | superpopFirstCount (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_trans hl hln)) z.2 = l} ≠
      0 :=
  (symmDirichlet_isPDSuperpopulation hs hα).firstCount_ne_zero hl hln

/-- Jointly inhabited non-vacuity witness for
`IsPDSuperpopulation.exactGoodTuring_eq_bayesianSequential` and
`IsPDSuperpopulation.exactGoodTuring_johnson_case`: for any $\alpha < 0$, $s \ge 2$,
$1 \le k \le s$, and $1 \le l \le n$, the symmetric Dirichlet model satisfies every hypothesis
simultaneously and yields $(l + |\alpha|) / (n + |\alpha| s)$. -/
theorem symmDirichlet_exactGoodTuring_eq_bayesianSequential
    {s : ℕ} (hs : 2 ≤ s) {α : ℝ} (hα : α < 0)
    {n k l : ℕ} (hl : 1 ≤ l) (hln : l ≤ n) (hk : 1 ≤ k) (hks : k ≤ s) :
    ∫ z, superpopFirstPickFreq (symmDirichletWeights s)
        (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_trans hl hln)) z
        ∂((superpopJointMeasure (dirichletMeasure (fun _ : Fin s ↦ |α|))
          (symmDirichletWeights s) n)[|{z | superpopFirstCount
          (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_trans hl hln)) z.2 = l}]) =
      gibbsOldSpeciesProb α (pdGibbsWeight α (|α| * (s : ℝ))) n k l ∧
      gibbsOldSpeciesProb α (pdGibbsWeight α (|α| * (s : ℝ))) n k l =
        ((l : ℝ) + |α|) / ((n : ℝ) + |α| * (s : ℝ)) := by
  have hPD := symmDirichlet_isPDSuperpopulation hs hα
  have hV_ne : pdGibbsWeight α (|α| * (s : ℝ)) n k ≠ 0 :=
    (pdGibbsWeight_pos_of_neg hα hk hks n).ne'
  have h1 := hPD.exactGoodTuring_eq_bayesianSequential hl hln hV_ne
  have h2 := hPD.exactGoodTuring_johnson_case hα hl hln
  exact ⟨h1, h1.symm.trans h2⟩

/-- Concrete symmetric-Dirichlet instantiation of the full conditional-expectation agreement
`IsPDSuperpopulation.exactGoodTuring_eq_cond_orderedSpeciesFreq`: for any $\alpha < 0$, $s \ge 2$,
any sample partition $\pi$ of `Fin n` with at most $s$ blocks, and any block index
$r < \pi.\mathrm{parts.card}$, the exact Good–Turing conditional expectation agrees with the
partition-conditioned posterior expectation of $\tilde{P}_{r+1}$ and equals
$(|\pi_{r+1}| + |\alpha|) / (n + |\alpha| s)$. -/
theorem symmDirichlet_exactGoodTuring_eq_cond_orderedSpeciesFreq
    {s : ℕ} (hs : 2 ≤ s) {α : ℝ} (hα : α < 0)
    {n : ℕ} (π : Finpartition (Finset.univ : Finset (Fin n))) (hks : π.parts.card ≤ s)
    {r : ℕ} (hr : r < π.parts.card) :
    ∫ z, superpopFirstPickFreq (symmDirichletWeights s) (pos_of_lt_parts_card hr) z
        ∂((superpopJointMeasure (dirichletMeasure (fun _ : Fin s ↦ |α|))
          (symmDirichletWeights s) n)[|{z | superpopFirstCount
          (pos_of_lt_parts_card hr) z.2 = (orderedPartsEquiv π ⟨r, hr⟩).1.card}]) =
      ∫ z, orderedSpeciesFreq (symmDirichletWeights s) z.1 z.2 r
        ∂((superpopJointMeasure (dirichletMeasure (fun _ : Fin s ↦ |α|))
          (symmDirichletWeights s) n)[|{z | sampleFinpartition z.2 = π}]) ∧
    ∫ z, orderedSpeciesFreq (symmDirichletWeights s) z.1 z.2 r
        ∂((superpopJointMeasure (dirichletMeasure (fun _ : Fin s ↦ |α|))
          (symmDirichletWeights s) n)[|{z | sampleFinpartition z.2 = π}]) =
      (((orderedPartsEquiv π ⟨r, hr⟩).1.card : ℝ) + |α|) / ((n : ℝ) + |α| * (s : ℝ)) := by
  have hPD := symmDirichlet_isPDSuperpopulation hs hα
  have hk : 1 ≤ π.parts.card := Nat.one_le_of_lt hr
  have hV_ne : pdGibbsWeight α (|α| * (s : ℝ)) n π.parts.card ≠ 0 :=
    (pdGibbsWeight_pos_of_neg hα hk hks n).ne'
  refine ⟨hPD.exactGoodTuring_eq_cond_orderedSpeciesFreq π hV_ne hr, ?_⟩
  rw [hPD.integral_orderedSpeciesFreq_cond_sampleFinpartition_pd π hV_ne hr, abs_of_neg hα]
  congr 1; ring

end Papers.arxiv_1901_09665
