module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: PierGianLuca Porta Mana, "A relation
   between log-likelihood and cross-validation log-scores", arXiv:1908.08741 (v1),
   https://arxiv.org/abs/1908.08741. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_1908_08741.ProbabilityRules

/-!
# Log-Likelihood, Leave-One-Out Log-Scores, and Recursive Product Expansions

This module formalizes the definitions of log-likelihood and leave-one-out cross-validation
log-score from Section 1 together with the root-product identity, product rule, one-step
expansion, and explicit $d = 3$ recursive expansion from Section 2 of PierGianLuca Porta Mana,
*A relation between log-likelihood and cross-validation log-scores* (`arXiv:1908.08741v1`).

## Main declarations

* `Papers.arxiv_1908_08741.dataEvent`: conjunction $\bigcap_{i \in S} D_i$ of a finite
  subset of data propositions.
* `Papers.arxiv_1908_08741.logLikelihood`: base-$b$ log-likelihood
  $\log_b \mathrm{P}(D \mid H \cap I)$.
* `Papers.arxiv_1908_08741.looLogScore` and `Papers.arxiv_1908_08741.looLogScoreFin`:
  leave-one-out cross-validation log-score
  $\frac{1}{\lvert S \rvert} \sum_{i \in S}
    \log_b \mathrm{P}(D_i \mid D_{S \setminus \{i\}} \cap H \cap I)$.
* `Papers.arxiv_1908_08741.looLogScore_eq_geometricMean_logb`: characterization of the
  leave-one-out log-score as the logarithm of the geometric mean of conditional probabilities.
* `Papers.arxiv_1908_08741.rootProductIdentity` (Equation (6)),
  `Papers.arxiv_1908_08741.dataProductRule` (Equation (7)),
  `Papers.arxiv_1908_08741.oneStepMultiplicativeExpansion` (Equation (8)), and
  `Papers.arxiv_1908_08741.oneStepLogExpansion`.
* `Papers.arxiv_1908_08741.threeDataRecursiveExpansion` and
  `Papers.arxiv_1908_08741.threeDataLogExpansion` (Equation (9)).

## Source correspondence

* Equation (3) (`pglpm190808-evidence_vs_scores.tex`, line 817): `logLikelihood`.
* Equation (5) and lines 885–888 (line 878): `looLogScore`, `looLogScoreFin`, and
  `looLogScore_eq_geometricMean_logb`.
* Equation (6) (line 989): `rootProductIdentity`.
* Equation (7) (line 998): `dataProductRule`.
* Equation (8) (line 1009): `oneStepMultiplicativeExpansion` and `oneStepLogExpansion`.
* Equation (9) and lines 1052–1060 (line 1033):
  `threeDataRecursiveExpansion` and `threeDataLogExpansion`.
-/

public section

open MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_1908_08741

section DataEvents

variable {Ω α : Type*}

/-- Conjunction $\bigwedge_{i \in S} D_i = \bigcap_{i \in S} D_i$ of the data propositions indexed
by a finite set `S : Finset α`. When `S = ∅`, this evaluates to `Set.univ`. -/
def dataEvent (D : α → Set Ω) (S : Finset α) : Set Ω :=
  ⋂ i ∈ S, D i

theorem dataEvent_def (D : α → Set Ω) (S : Finset α) :
    dataEvent D S = ⋂ i ∈ S, D i := by
  rfl

@[simp]
theorem dataEvent_empty (D : α → Set Ω) :
    dataEvent D ∅ = Set.univ := by
  simp [dataEvent_def]

@[simp]
theorem dataEvent_singleton (D : α → Set Ω) (a : α) :
    dataEvent D {a} = D a := by
  simp [dataEvent_def]

@[simp]
theorem dataEvent_insert [DecidableEq α] (D : α → Set Ω) (a : α) (S : Finset α) :
    dataEvent D (insert a S) = D a ∩ dataEvent D S := by
  ext x
  simp [dataEvent_def]

/-- Removing `i ∈ S` from `S` and intersecting with `D i` recovers `dataEvent D S`. -/
theorem dataEvent_erase_inter_self [DecidableEq α] (D : α → Set Ω) {S : Finset α} {i : α}
    (hi : i ∈ S) :
    dataEvent D (S.erase i) ∩ D i = dataEvent D S := by
  rw [Set.inter_comm, ← dataEvent_insert, Finset.insert_erase hi]

/-- Measurability of `dataEvent D S` when every constituent `D i` (`i ∈ S`) is measurable. -/
theorem measurableSet_dataEvent [MeasurableSpace Ω] {D : α → Set Ω} {S : Finset α}
    (hD : ∀ i ∈ S, MeasurableSet (D i)) :
    MeasurableSet (dataEvent D S) := by
  rw [dataEvent_def]
  exact Finset.measurableSet_biInter S hD

/-- Antitonicity of `dataEvent D`: enlarging the index set shrinks the intersection event. -/
theorem dataEvent_mono (D : α → Set Ω) {T S : Finset α} (hTS : T ⊆ S) :
    dataEvent D S ⊆ dataEvent D T := by
  intro x hx
  simp only [dataEvent_def, Set.mem_iInter] at hx ⊢
  exact fun i hi ↦ hx i (hTS hi)

/-- If `dataEvent D S ∩ H ∩ I` has non-zero measure, then `dataEvent D T ∩ H ∩ I` has non-zero
measure for every subset `T ⊆ S`. -/
theorem dataEvent_inter_measure_ne_zero [MeasurableSpace Ω] (μ : Measure Ω)
    {D : α → Set Ω} {T S : Finset α} (hTS : T ⊆ S) {H I : Set Ω}
    (hS : μ (dataEvent D S ∩ H ∩ I) ≠ 0) :
    μ (dataEvent D T ∩ H ∩ I) ≠ 0 := by
  intro h0
  apply hS
  refine measure_mono_null ?_ h0
  intro x hx
  exact ⟨⟨dataEvent_mono D hTS hx.1.1, hx.1.2⟩, hx.2⟩

/-- For any subset `T ⊆ S`, the likelihood `condProb μ (dataEvent D T) (H ∩ I)` is strictly
positive whenever `μ (dataEvent D S ∩ H ∩ I) ≠ 0`. -/
theorem condProb_dataEvent_pos [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {D : α → Set Ω} {T S : Finset α} (hTS : T ⊆ S) {H I : Set Ω}
    (hH : MeasurableSet H) (hI : MeasurableSet I)
    (hS : μ (dataEvent D S ∩ H ∩ I) ≠ 0) :
    0 < condProb μ (dataEvent D T) (H ∩ I) := by
  refine condProb_pos μ (hH.inter hI) ?_
  have hT := dataEvent_inter_measure_ne_zero μ hTS hS
  intro h0
  apply hT
  refine measure_mono_null ?_ h0
  intro x hx
  exact ⟨⟨hx.1.2, hx.2⟩, hx.1.1⟩

/-- For any subset `T ⊆ S` and element `i ∈ T`, the leave-one-out conditional probability
`condProb μ (D i) (dataEvent D (T.erase i) ∩ H ∩ I)` is strictly positive whenever
`μ (dataEvent D S ∩ H ∩ I) ≠ 0`. -/
theorem condProb_datum_given_erase_pos [MeasurableSpace Ω] [DecidableEq α]
    (μ : Measure Ω) [IsFiniteMeasure μ]
    {D : α → Set Ω} {T S : Finset α} (hTS : T ⊆ S) {i : α} (hi : i ∈ T) {H I : Set Ω}
    (hD : ∀ j ∈ S, MeasurableSet (D j)) (hH : MeasurableSet H) (hI : MeasurableSet I)
    (hS : μ (dataEvent D S ∩ H ∩ I) ≠ 0) :
    0 < condProb μ (D i) (dataEvent D (T.erase i) ∩ H ∩ I) := by
  have hmeas_erase : MeasurableSet (dataEvent D (T.erase i)) :=
    measurableSet_dataEvent (fun j hj ↦ hD j (hTS (Finset.mem_of_mem_erase hj)))
  refine condProb_pos μ ((hmeas_erase.inter hH).inter hI) ?_
  have hT := dataEvent_inter_measure_ne_zero μ hTS hS
  intro h0
  apply hT
  refine measure_mono_null ?_ h0
  intro x hx
  have hx' : x ∈ (dataEvent D (T.erase i) ∩ D i) ∩ H ∩ I := by
    rwa [dataEvent_erase_inter_self D hi]
  exact ⟨⟨⟨hx'.1.1.1, hx'.1.2⟩, hx'.2⟩, hx'.1.1.2⟩

end DataEvents

section DefinitionsAndIdentities

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Base-$b$ log-likelihood** (Equation (3)):
$\log_b \mathrm{P}(D \mid H \cap I)$, where $b$ is an arbitrary logarithm base. -/
noncomputable def logLikelihood (b : ℝ) (μ : Measure Ω) (D H I : Set Ω) : ℝ :=
  Real.logb b (condProb μ D (H ∩ I))

@[simp]
theorem logLikelihood_apply (b : ℝ) (μ : Measure Ω) (D H I : Set Ω) :
    logLikelihood b μ D H I = Real.logb b (condProb μ D (H ∩ I)) := by
  rfl

theorem logLikelihood_def (b : ℝ) (μ : Measure Ω) (D H I : Set Ω) :
    logLikelihood b μ D H I = Real.logb b (condProb μ D (H ∩ I)) := by
  rfl

/-- Natural-base specialization of `logLikelihood` at $b = \exp(1)$. -/
theorem logLikelihood_exp_one (μ : Measure Ω) (D H I : Set Ω) :
    logLikelihood (Real.exp 1) μ D H I = Real.log (condProb μ D (H ∩ I)) := by
  rw [logLikelihood_def, Real.logb, Real.log_exp, div_one]

/-- **Leave-one-out cross-validation log-score** (Equation (5)) on a finite data subset `S`:
$$\frac{1}{\lvert S \rvert} \sum_{i \in S}
  \log_b \mathrm{P}(D_i \mid D_{S \setminus \{i\}} \cap H \cap I).$$ -/
noncomputable def looLogScore {α : Type*}
    (b : ℝ) (μ : Measure Ω) (D : α → Set Ω) (H I : Set Ω) (S : Finset α) : ℝ :=
  (S.card : ℝ)⁻¹ *
    ∑ i ∈ S, Real.logb b
      (condProb μ (D i) (dataEvent D (@Finset.erase α (Classical.decEq α) S i) ∩ H ∩ I))

theorem looLogScore_def {α : Type*} [inst : DecidableEq α]
    (b : ℝ) (μ : Measure Ω) (D : α → Set Ω) (H I : Set Ω) (S : Finset α) :
    looLogScore b μ D H I S =
      (S.card : ℝ)⁻¹ *
        ∑ i ∈ S, Real.logb b (condProb μ (D i) (dataEvent D (S.erase i) ∩ H ∩ I)) := by
  unfold looLogScore
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 5
  ext x
  simp

@[simp]
theorem looLogScore_empty {α : Type*}
    (b : ℝ) (μ : Measure Ω) (D : α → Set Ω) (H I : Set Ω) :
    looLogScore b μ D H I ∅ = 0 := by
  simp [looLogScore]

@[simp]
theorem looLogScore_singleton {α : Type*}
    (b : ℝ) (μ : Measure Ω) (D : α → Set Ω) (H I : Set Ω) (a : α) :
    looLogScore b μ D H I {a} = logLikelihood b μ (D a) H I := by
  classical
  simp [looLogScore_def]

/-- Leave-one-out cross-validation log-score on `Fin d` (Equation (5)):
$\frac{1}{d} \sum_{i : \mathrm{Fin}\, d} \log_b \mathrm{P}(D_i \mid D_{-i} \cap H \cap I)$. -/
noncomputable def looLogScoreFin (d : ℕ) (b : ℝ) (μ : Measure Ω)
    (D : Fin d → Set Ω) (H I : Set Ω) : ℝ :=
  looLogScore b μ D H I Finset.univ

theorem looLogScoreFin_def (d : ℕ) (b : ℝ) (μ : Measure Ω)
    (D : Fin d → Set Ω) (H I : Set Ω) :
    looLogScoreFin d b μ D H I = looLogScore b μ D H I Finset.univ := by
  rfl

/-- **Geometric-mean characterization of the leave-one-out log-score** (Section 1, lines 886–888):
the leave-one-out log-score equals the base-$b$ logarithm of the geometric mean of the
leave-one-out conditional probabilities:
$$\mathrm{looLogScore}(b, \mu, D, H, I, S) =
  \log_b \Bigl(\Bigl(\prod_{i \in S}
    \mathrm{P}(D_i \mid D_{S \setminus \{i\}} \cap H \cap I)\Bigr)^{1 / \lvert S \rvert}\Bigr).$$ -/
theorem looLogScore_eq_geometricMean_logb {α : Type*} [DecidableEq α]
    (b : ℝ) (μ : Measure Ω) [IsFiniteMeasure μ]
    {D : α → Set Ω} {H I : Set Ω} {S : Finset α}
    (hD : ∀ i ∈ S, MeasurableSet (D i)) (hH : MeasurableSet H) (hI : MeasurableSet I)
    (hS : μ (dataEvent D S ∩ H ∩ I) ≠ 0) :
    looLogScore b μ D H I S =
      Real.logb b
        ((∏ i ∈ S, condProb μ (D i) (dataEvent D (S.erase i) ∩ H ∩ I)) ^
          ((1 : ℝ) / (S.card : ℝ))) := by
  have hpos : ∀ i ∈ S, 0 < condProb μ (D i) (dataEvent D (S.erase i) ∩ H ∩ I) :=
    fun i hi ↦ condProb_datum_given_erase_pos μ (Finset.Subset.refl S) hi hD hH hI hS
  have hprod_pos :
      0 < ∏ i ∈ S, condProb μ (D i) (dataEvent D (S.erase i) ∩ H ∩ I) :=
    Finset.prod_pos hpos
  rw [looLogScore_def, Real.logb, Real.log_rpow hprod_pos,
    Real.log_prod (fun i hi ↦ (hpos i hi).ne')]
  simp only [Real.logb, div_eq_mul_inv, ← Finset.sum_mul]
  ring

/-- **Root-product identity** (Equation (6)): for any $p \ge 0$ and $d \ge 1$,
$$p = \Bigl(\prod_{m=0}^{d-1} p\Bigr)^{1 / d}.$$ -/
theorem rootProductIdentity {p : ℝ} (hp : 0 ≤ p) {d : ℕ} (hd : 0 < d) :
    p = (∏ _ ∈ Finset.range d, p) ^ ((1 : ℝ) / (d : ℝ)) := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  rw [Finset.prod_const, Finset.card_range, ← Real.rpow_natCast,
    ← Real.rpow_mul hp, mul_one_div_cancel hd_ne, Real.rpow_one]

/-- **Product rule for a datum and its complement** (Equation (7)): for any $i \in S$,
$$\mathrm{P}(D_S \mid H \cap I) =
  \mathrm{P}(D_i \mid D_{S \setminus \{i\}} \cap H \cap I) \cdot
  \mathrm{P}(D_{S \setminus \{i\}} \mid H \cap I).$$ -/
theorem dataProductRule {α : Type*} [DecidableEq α]
    (μ : Measure Ω) [IsFiniteMeasure μ]
    {D : α → Set Ω} {H I : Set Ω} {S : Finset α} {i : α} (hi : i ∈ S)
    (hD : ∀ j ∈ S, MeasurableSet (D j)) (hH : MeasurableSet H) (hI : MeasurableSet I)
    (hS : μ (dataEvent D S ∩ H ∩ I) ≠ 0) :
    condProb μ (dataEvent D S) (H ∩ I) =
      condProb μ (D i) (dataEvent D (S.erase i) ∩ H ∩ I) *
        condProb μ (dataEvent D (S.erase i)) (H ∩ I) := by
  have hmeas_erase : MeasurableSet (dataEvent D (S.erase i)) :=
    measurableSet_dataEvent (fun j hj ↦ hD j (Finset.mem_of_mem_erase hj))
  have hHI_ne : μ (H ∩ I) ≠ 0 := by
    have hsub := dataEvent_inter_measure_ne_zero μ (Finset.empty_subset S) hS
    simpa using hsub
  have herase_ne : μ (dataEvent D (S.erase i) ∩ H ∩ I) ≠ 0 :=
    dataEvent_inter_measure_ne_zero μ (Finset.erase_subset i S) hS
  have hHI_pos : 0 < (μ (H ∩ I)).toReal := ENNReal.toReal_pos hHI_ne (measure_ne_top μ _)
  have herase_pos : 0 < (μ (dataEvent D (S.erase i) ∩ H ∩ I)).toReal :=
    ENNReal.toReal_pos herase_ne (measure_ne_top μ _)
  rw [condProb_eq_div μ (hH.inter hI),
    condProb_eq_div μ ((hmeas_erase.inter hH).inter hI),
    condProb_eq_div μ (hH.inter hI)]
  have hset1 : (dataEvent D (S.erase i) ∩ H ∩ I) ∩ D i =
      dataEvent D S ∩ H ∩ I := by
    ext x
    have hmem := dataEvent_erase_inter_self D hi
    simp only [Set.mem_inter_iff]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      have hx : x ∈ dataEvent D S := hmem ▸ ⟨h1, h4⟩
      exact ⟨⟨hx, h2⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      have hx : x ∈ dataEvent D (S.erase i) ∩ D i := hmem ▸ h1
      exact ⟨⟨⟨hx.1, h2⟩, h3⟩, hx.2⟩
  have hset2 : H ∩ I ∩ dataEvent D S = dataEvent D S ∩ H ∩ I := by
    ext x; simp only [Set.mem_inter_iff]; tauto
  have hset3 : H ∩ I ∩ dataEvent D (S.erase i) =
      dataEvent D (S.erase i) ∩ H ∩ I := by
    ext x; simp only [Set.mem_inter_iff]; tauto
  rw [hset1, hset2, hset3]
  field_simp [hHI_pos.ne', herase_pos.ne']

/-- **One-step multiplicative expansion** (Equation (8)):
$$\mathrm{P}(D_S \mid H \cap I) =
  \Bigl(\prod_{i \in S}
    \bigl(\mathrm{P}(D_i \mid D_{S \setminus \{i\}} \cap H \cap I) \cdot
      \mathrm{P}(D_{S \setminus \{i\}} \mid H \cap I)\bigr)\Bigr)^{1 / \lvert S \rvert}.$$ -/
theorem oneStepMultiplicativeExpansion {α : Type*} [DecidableEq α]
    (μ : Measure Ω) [IsFiniteMeasure μ]
    {D : α → Set Ω} {H I : Set Ω} {S : Finset α} (hS_ne : S.Nonempty)
    (hD : ∀ j ∈ S, MeasurableSet (D j)) (hH : MeasurableSet H) (hI : MeasurableSet I)
    (hS : μ (dataEvent D S ∩ H ∩ I) ≠ 0) :
    condProb μ (dataEvent D S) (H ∩ I) =
      (∏ i ∈ S,
        (condProb μ (D i) (dataEvent D (S.erase i) ∩ H ∩ I) *
          condProb μ (dataEvent D (S.erase i)) (H ∩ I))) ^
        ((1 : ℝ) / (S.card : ℝ)) := by
  have hcard_pos : 0 < S.card := Finset.card_pos.mpr hS_ne
  have hcard_ne : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hcard_pos.ne'
  have hprod :
      ∏ i ∈ S,
        (condProb μ (D i) (dataEvent D (S.erase i) ∩ H ∩ I) *
          condProb μ (dataEvent D (S.erase i)) (H ∩ I)) =
      (condProb μ (dataEvent D S) (H ∩ I)) ^ S.card := by
    calc ∏ i ∈ S,
          (condProb μ (D i) (dataEvent D (S.erase i) ∩ H ∩ I) *
            condProb μ (dataEvent D (S.erase i)) (H ∩ I))
        = ∏ _ ∈ S, condProb μ (dataEvent D S) (H ∩ I) :=
          Finset.prod_congr rfl (fun i hi ↦ (dataProductRule μ hi hD hH hI hS).symm)
      _ = (condProb μ (dataEvent D S) (H ∩ I)) ^ S.card := Finset.prod_const _
  rw [hprod, ← Real.rpow_natCast, ← Real.rpow_mul (condProb_nonneg μ _ _),
    mul_one_div_cancel hcard_ne, Real.rpow_one]

/-- **One-step logarithmic expansion** (logarithm of Equation (8)):
$$\log_b \mathrm{P}(D_S \mid H \cap I) =
  \mathrm{looLogScore}(b, \mu, D, H, I, S) +
    \frac{1}{\lvert S \rvert} \sum_{i \in S}
      \log_b \mathrm{P}(D_{S \setminus \{i\}} \mid H \cap I).$$ -/
theorem oneStepLogExpansion {α : Type*} [DecidableEq α]
    (b : ℝ) (μ : Measure Ω) [IsFiniteMeasure μ]
    {D : α → Set Ω} {H I : Set Ω} {S : Finset α} (hS_ne : S.Nonempty)
    (hD : ∀ j ∈ S, MeasurableSet (D j)) (hH : MeasurableSet H) (hI : MeasurableSet I)
    (hS : μ (dataEvent D S ∩ H ∩ I) ≠ 0) :
    logLikelihood b μ (dataEvent D S) H I =
      looLogScore b μ D H I S +
        (S.card : ℝ)⁻¹ * ∑ i ∈ S, logLikelihood b μ (dataEvent D (S.erase i)) H I := by
  have hcard_ne : (S.card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hS_ne).ne'
  have hterm : ∀ i ∈ S,
      logLikelihood b μ (dataEvent D S) H I =
        Real.logb b (condProb μ (D i) (dataEvent D (S.erase i) ∩ H ∩ I)) +
          logLikelihood b μ (dataEvent D (S.erase i)) H I := by
    intro i hi
    have hpos1 := condProb_datum_given_erase_pos μ (Finset.Subset.refl S) hi hD hH hI hS
    have hpos2 := condProb_dataEvent_pos μ (Finset.erase_subset i S) hH hI hS
    rw [logLikelihood_def, dataProductRule μ hi hD hH hI hS,
      Real.logb, Real.log_mul hpos1.ne' hpos2.ne', add_div, ← Real.logb, ← Real.logb,
      logLikelihood_def]
  have hsum :
      ∑ _ ∈ S, logLikelihood b μ (dataEvent D S) H I =
        ∑ i ∈ S,
          (Real.logb b (condProb μ (D i) (dataEvent D (S.erase i) ∩ H ∩ I)) +
            logLikelihood b μ (dataEvent D (S.erase i)) H I) :=
    Finset.sum_congr rfl hterm
  rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_add_distrib] at hsum
  have hmul := congrArg (fun x ↦ (S.card : ℝ)⁻¹ * x) hsum
  rw [← mul_assoc, inv_mul_cancel₀ hcard_ne, one_mul, mul_add] at hmul
  simpa only [looLogScore_def] using hmul

/-- **Explicit $d = 3$ recursive expansion** (Equation (9), multiplicative form):
for three data events $D_1, D_2, D_3$,
$$\mathrm{P}(D_1 \cap D_2 \cap D_3 \mid H \cap I) =
  \Bigl\{
    \mathrm{P}(D_1 \mid D_2 \cap D_3 \cap H \cap I) \cdot
      [\mathrm{P}(D_2 \mid D_3 \cap H \cap I)\,\mathrm{P}(D_3 \mid H \cap I) \cdot
       \mathrm{P}(D_3 \mid D_2 \cap H \cap I)\,\mathrm{P}(D_2 \mid H \cap I)]^{1/2} \cdot
    \mathrm{P}(D_2 \mid D_1 \cap D_3 \cap H \cap I) \cdot
      [\mathrm{P}(D_1 \mid D_3 \cap H \cap I)\,\mathrm{P}(D_3 \mid H \cap I) \cdot
       \mathrm{P}(D_3 \mid D_1 \cap H \cap I)\,\mathrm{P}(D_1 \mid H \cap I)]^{1/2} \cdot
    \mathrm{P}(D_3 \mid D_1 \cap D_2 \cap H \cap I) \cdot
      [\mathrm{P}(D_1 \mid D_2 \cap H \cap I)\,\mathrm{P}(D_2 \mid H \cap I) \cdot
       \mathrm{P}(D_2 \mid D_1 \cap H \cap I)\,\mathrm{P}(D_1 \mid H \cap I)]^{1/2}
  \Bigr\}^{1/3}.$$ -/
theorem threeDataRecursiveExpansion
    (μ : Measure Ω) [IsFiniteMeasure μ] {D₁ D₂ D₃ H I : Set Ω}
    (hD₁ : MeasurableSet D₁) (hD₂ : MeasurableSet D₂) (hD₃ : MeasurableSet D₃)
    (hH : MeasurableSet H) (hI : MeasurableSet I)
    (hD : μ (D₁ ∩ D₂ ∩ D₃ ∩ H ∩ I) ≠ 0) :
    condProb μ (D₁ ∩ D₂ ∩ D₃) (H ∩ I) =
      ((condProb μ D₁ (D₂ ∩ D₃ ∩ H ∩ I) *
          (condProb μ D₂ (D₃ ∩ H ∩ I) * condProb μ D₃ (H ∩ I) *
            condProb μ D₃ (D₂ ∩ H ∩ I) * condProb μ D₂ (H ∩ I)) ^ ((1 : ℝ) / 2)) *
        (condProb μ D₂ (D₁ ∩ D₃ ∩ H ∩ I) *
          (condProb μ D₁ (D₃ ∩ H ∩ I) * condProb μ D₃ (H ∩ I) *
            condProb μ D₃ (D₁ ∩ H ∩ I) * condProb μ D₁ (H ∩ I)) ^ ((1 : ℝ) / 2)) *
        (condProb μ D₃ (D₁ ∩ D₂ ∩ H ∩ I) *
          (condProb μ D₁ (D₂ ∩ H ∩ I) * condProb μ D₂ (H ∩ I) *
            condProb μ D₂ (D₁ ∩ H ∩ I) * condProb μ D₁ (H ∩ I)) ^ ((1 : ℝ) / 2))) ^
        ((1 : ℝ) / 3) := by
  let D : Fin 3 → Set Ω := ![D₁, D₂, D₃]
  have hD_meas : ∀ j ∈ (Finset.univ : Finset (Fin 3)), MeasurableSet (D j) := by
    intro j _
    fin_cases j <;> simp [D, hD₁, hD₂, hD₃]
  have hdata_univ : dataEvent D Finset.univ = D₁ ∩ D₂ ∩ D₃ := by
    ext x
    simp only [dataEvent_def, Fin.forall_fin_succ, Fin.isValue, Finset.mem_univ,
      iInter_true, IsEmpty.forall_iff, Set.mem_iInter, Set.mem_inter_iff]
    simp [D]
    tauto
  have hS : μ (dataEvent D Finset.univ ∩ H ∩ I) ≠ 0 := by rwa [hdata_univ]
  have hp0 :
      condProb μ (dataEvent D (Finset.univ.erase (0 : Fin 3))) (H ∩ I) =
        (condProb μ D₂ (D₃ ∩ H ∩ I) * condProb μ D₃ (H ∩ I) *
          condProb μ D₃ (D₂ ∩ H ∩ I) * condProb μ D₂ (H ∩ I)) ^ ((1 : ℝ) / 2) := by
    have hcard : (Finset.univ.erase (0 : Fin 3)).card = 2 := by decide
    have hne : (Finset.univ.erase (0 : Fin 3)).Nonempty := Finset.card_pos.mp (by omega)
    have hstep := oneStepMultiplicativeExpansion μ hne
      (fun j hj ↦ hD_meas j (Finset.mem_of_mem_erase hj)) hH hI
      (dataEvent_inter_measure_ne_zero μ (Finset.erase_subset 0 Finset.univ) hS)
    rw [hcard, Nat.cast_ofNat] at hstep
    have he : (Finset.univ.erase (0 : Fin 3)) = {1, 2} := by decide
    rw [hstep, he, Finset.prod_pair (by decide)]
    have he1 : ({1, 2} : Finset (Fin 3)).erase 1 = {2} := by decide
    have he2 : ({1, 2} : Finset (Fin 3)).erase 2 = {1} := by decide
    rw [he1, he2, dataEvent_singleton, dataEvent_singleton]
    simp [D]
    ring_nf
  have hp1 :
      condProb μ (dataEvent D (Finset.univ.erase (1 : Fin 3))) (H ∩ I) =
        (condProb μ D₁ (D₃ ∩ H ∩ I) * condProb μ D₃ (H ∩ I) *
          condProb μ D₃ (D₁ ∩ H ∩ I) * condProb μ D₁ (H ∩ I)) ^ ((1 : ℝ) / 2) := by
    have hcard : (Finset.univ.erase (1 : Fin 3)).card = 2 := by decide
    have hne : (Finset.univ.erase (1 : Fin 3)).Nonempty := Finset.card_pos.mp (by omega)
    have hstep := oneStepMultiplicativeExpansion μ hne
      (fun j hj ↦ hD_meas j (Finset.mem_of_mem_erase hj)) hH hI
      (dataEvent_inter_measure_ne_zero μ (Finset.erase_subset 1 Finset.univ) hS)
    rw [hcard, Nat.cast_ofNat] at hstep
    have he : (Finset.univ.erase (1 : Fin 3)) = {0, 2} := by decide
    rw [hstep, he, Finset.prod_pair (by decide)]
    have he0 : ({0, 2} : Finset (Fin 3)).erase 0 = {2} := by decide
    have he2 : ({0, 2} : Finset (Fin 3)).erase 2 = {0} := by decide
    rw [he0, he2, dataEvent_singleton, dataEvent_singleton]
    simp [D]
    ring_nf
  have hp2 :
      condProb μ (dataEvent D (Finset.univ.erase (2 : Fin 3))) (H ∩ I) =
        (condProb μ D₁ (D₂ ∩ H ∩ I) * condProb μ D₂ (H ∩ I) *
          condProb μ D₂ (D₁ ∩ H ∩ I) * condProb μ D₁ (H ∩ I)) ^ ((1 : ℝ) / 2) := by
    have hcard : (Finset.univ.erase (2 : Fin 3)).card = 2 := by decide
    have hne : (Finset.univ.erase (2 : Fin 3)).Nonempty := Finset.card_pos.mp (by omega)
    have hstep := oneStepMultiplicativeExpansion μ hne
      (fun j hj ↦ hD_meas j (Finset.mem_of_mem_erase hj)) hH hI
      (dataEvent_inter_measure_ne_zero μ (Finset.erase_subset 2 Finset.univ) hS)
    rw [hcard, Nat.cast_ofNat] at hstep
    have he : (Finset.univ.erase (2 : Fin 3)) = {0, 1} := by decide
    rw [hstep, he, Finset.prod_pair (by decide)]
    have he0 : ({0, 1} : Finset (Fin 3)).erase 0 = {1} := by decide
    have he1 : ({0, 1} : Finset (Fin 3)).erase 1 = {0} := by decide
    rw [he0, he1, dataEvent_singleton, dataEvent_singleton]
    simp [D]
    ring_nf
  have hstep3 := oneStepMultiplicativeExpansion μ Finset.univ_nonempty hD_meas hH hI hS
  rw [hdata_univ] at hstep3
  have hcard3 : (Finset.univ : Finset (Fin 3)).card = 3 := by simp
  rw [hcard3, Nat.cast_ofNat, Fin.prod_univ_three] at hstep3
  have he0 : dataEvent D (Finset.univ.erase (0 : Fin 3)) = D₂ ∩ D₃ := by
    rw [show (Finset.univ.erase (0 : Fin 3)) = {1, 2} by decide,
      dataEvent_insert, dataEvent_singleton]
    simp [D]
  have he1 : dataEvent D (Finset.univ.erase (1 : Fin 3)) = D₁ ∩ D₃ := by
    rw [show (Finset.univ.erase (1 : Fin 3)) = {0, 2} by decide,
      dataEvent_insert, dataEvent_singleton]
    simp [D]
  have he2 : dataEvent D (Finset.univ.erase (2 : Fin 3)) = D₁ ∩ D₂ := by
    rw [show (Finset.univ.erase (2 : Fin 3)) = {0, 1} by decide,
      dataEvent_insert, dataEvent_singleton]
    simp [D]
  rw [hstep3]
  congr 1
  rw [hp0, hp1, hp2, he0, he1, he2]
  simp [D]

/-- **Explicit $d = 3$ logarithmic decomposition** (Section 2, lines 1052–1060):
$$\log_b \mathrm{P}(D_1 \cap D_2 \cap D_3 \mid H \cap I) =
  \frac{1}{3}\bigl(\log_b \mathrm{P}(D_1 \mid D_2 \cap D_3 \cap H \cap I) +
    \log_b \mathrm{P}(D_2 \mid D_1 \cap D_3 \cap H \cap I) +
    \log_b \mathrm{P}(D_3 \mid D_1 \cap D_2 \cap H \cap I)\bigr) +
  \frac{1}{3}\sum_{\{a,b\}} \frac{1}{2}\bigl(\log_b \mathrm{P}(D_a \mid D_b \cap H \cap I) +
    \log_b \mathrm{P}(D_b \mid D_a \cap H \cap I)\bigr) +
  \frac{1}{3}\bigl(\log_b \mathrm{P}(D_1 \mid H \cap I) +
    \log_b \mathrm{P}(D_2 \mid H \cap I) + \log_b \mathrm{P}(D_3 \mid H \cap I)\bigr).$$ -/
theorem threeDataLogExpansion
    (b : ℝ) (μ : Measure Ω) [IsFiniteMeasure μ] {D₁ D₂ D₃ H I : Set Ω}
    (hD₁ : MeasurableSet D₁) (hD₂ : MeasurableSet D₂) (hD₃ : MeasurableSet D₃)
    (hH : MeasurableSet H) (hI : MeasurableSet I)
    (hD : μ (D₁ ∩ D₂ ∩ D₃ ∩ H ∩ I) ≠ 0) :
    logLikelihood b μ (D₁ ∩ D₂ ∩ D₃) H I =
      (1 / 3 : ℝ) *
        (Real.logb b (condProb μ D₁ (D₂ ∩ D₃ ∩ H ∩ I)) +
          Real.logb b (condProb μ D₂ (D₁ ∩ D₃ ∩ H ∩ I)) +
          Real.logb b (condProb μ D₃ (D₁ ∩ D₂ ∩ H ∩ I))) +
      (1 / 3 : ℝ) *
        ((1 / 2 : ℝ) *
            (Real.logb b (condProb μ D₁ (D₂ ∩ H ∩ I)) +
              Real.logb b (condProb μ D₂ (D₁ ∩ H ∩ I))) +
          (1 / 2 : ℝ) *
            (Real.logb b (condProb μ D₁ (D₃ ∩ H ∩ I)) +
              Real.logb b (condProb μ D₃ (D₁ ∩ H ∩ I))) +
          (1 / 2 : ℝ) *
            (Real.logb b (condProb μ D₂ (D₃ ∩ H ∩ I)) +
              Real.logb b (condProb μ D₃ (D₂ ∩ H ∩ I)))) +
      (1 / 3 : ℝ) *
        (logLikelihood b μ D₁ H I + logLikelihood b μ D₂ H I +
          logLikelihood b μ D₃ H I) := by
  let D : Fin 3 → Set Ω := ![D₁, D₂, D₃]
  have hD_meas : ∀ j ∈ (Finset.univ : Finset (Fin 3)), MeasurableSet (D j) := by
    intro j _; fin_cases j <;> simp [D, hD₁, hD₂, hD₃]
  have hdata_univ : dataEvent D Finset.univ = D₁ ∩ D₂ ∩ D₃ := by
    ext x
    simp only [dataEvent_def, Fin.forall_fin_succ, Fin.isValue, Finset.mem_univ,
      iInter_true, IsEmpty.forall_iff, Set.mem_iInter, Set.mem_inter_iff]
    simp [D]
    tauto
  have hS : μ (dataEvent D Finset.univ ∩ H ∩ I) ≠ 0 := by rwa [hdata_univ]
  have he0 : dataEvent D (Finset.univ.erase (0 : Fin 3)) = D₂ ∩ D₃ := by
    rw [show (Finset.univ.erase (0 : Fin 3)) = {1, 2} by decide,
      dataEvent_insert, dataEvent_singleton]
    simp [D]
  have he1 : dataEvent D (Finset.univ.erase (1 : Fin 3)) = D₁ ∩ D₃ := by
    rw [show (Finset.univ.erase (1 : Fin 3)) = {0, 2} by decide,
      dataEvent_insert, dataEvent_singleton]
    simp [D]
  have he2 : dataEvent D (Finset.univ.erase (2 : Fin 3)) = D₁ ∩ D₂ := by
    rw [show (Finset.univ.erase (2 : Fin 3)) = {0, 1} by decide,
      dataEvent_insert, dataEvent_singleton]
    simp [D]
  have hp0 :
      logLikelihood b μ (dataEvent D (Finset.univ.erase (0 : Fin 3))) H I =
        (1 / 2 : ℝ) *
          (Real.logb b (condProb μ D₂ (D₃ ∩ H ∩ I)) +
            Real.logb b (condProb μ D₃ (D₂ ∩ H ∩ I))) +
        (1 / 2 : ℝ) * (logLikelihood b μ D₂ H I + logLikelihood b μ D₃ H I) := by
    have hcard : (Finset.univ.erase (0 : Fin 3)).card = 2 := by decide
    have hne : (Finset.univ.erase (0 : Fin 3)).Nonempty := Finset.card_pos.mp (by omega)
    have h2 := oneStepLogExpansion b μ hne
      (fun j hj ↦ hD_meas j (Finset.mem_of_mem_erase hj)) hH hI
      (dataEvent_inter_measure_ne_zero μ (Finset.erase_subset 0 Finset.univ) hS)
    have hs1 : (Finset.univ.erase (0 : Fin 3)) = {1, 2} := by decide
    have he_a : ({1, 2} : Finset (Fin 3)).erase 1 = {2} := by decide
    have he_b : ({1, 2} : Finset (Fin 3)).erase 2 = {1} := by decide
    rw [h2, looLogScore_def, hcard, Nat.cast_ofNat, hs1, Finset.sum_pair (by decide),
      Finset.sum_pair (by decide), he_a, he_b, dataEvent_singleton, dataEvent_singleton]
    simp [D]
    ring
  have hp1 :
      logLikelihood b μ (dataEvent D (Finset.univ.erase (1 : Fin 3))) H I =
        (1 / 2 : ℝ) *
          (Real.logb b (condProb μ D₁ (D₃ ∩ H ∩ I)) +
            Real.logb b (condProb μ D₃ (D₁ ∩ H ∩ I))) +
        (1 / 2 : ℝ) * (logLikelihood b μ D₁ H I + logLikelihood b μ D₃ H I) := by
    have hcard : (Finset.univ.erase (1 : Fin 3)).card = 2 := by decide
    have hne : (Finset.univ.erase (1 : Fin 3)).Nonempty := Finset.card_pos.mp (by omega)
    have h2 := oneStepLogExpansion b μ hne
      (fun j hj ↦ hD_meas j (Finset.mem_of_mem_erase hj)) hH hI
      (dataEvent_inter_measure_ne_zero μ (Finset.erase_subset 1 Finset.univ) hS)
    have hs1 : (Finset.univ.erase (1 : Fin 3)) = {0, 2} := by decide
    have he_a : ({0, 2} : Finset (Fin 3)).erase 0 = {2} := by decide
    have he_b : ({0, 2} : Finset (Fin 3)).erase 2 = {0} := by decide
    rw [h2, looLogScore_def, hcard, Nat.cast_ofNat, hs1, Finset.sum_pair (by decide),
      Finset.sum_pair (by decide), he_a, he_b, dataEvent_singleton, dataEvent_singleton]
    simp [D]
    ring
  have hp2 :
      logLikelihood b μ (dataEvent D (Finset.univ.erase (2 : Fin 3))) H I =
        (1 / 2 : ℝ) *
          (Real.logb b (condProb μ D₁ (D₂ ∩ H ∩ I)) +
            Real.logb b (condProb μ D₂ (D₁ ∩ H ∩ I))) +
        (1 / 2 : ℝ) * (logLikelihood b μ D₁ H I + logLikelihood b μ D₂ H I) := by
    have hcard : (Finset.univ.erase (2 : Fin 3)).card = 2 := by decide
    have hne : (Finset.univ.erase (2 : Fin 3)).Nonempty := Finset.card_pos.mp (by omega)
    have h2 := oneStepLogExpansion b μ hne
      (fun j hj ↦ hD_meas j (Finset.mem_of_mem_erase hj)) hH hI
      (dataEvent_inter_measure_ne_zero μ (Finset.erase_subset 2 Finset.univ) hS)
    have hs1 : (Finset.univ.erase (2 : Fin 3)) = {0, 1} := by decide
    have he_a : ({0, 1} : Finset (Fin 3)).erase 0 = {1} := by decide
    have he_b : ({0, 1} : Finset (Fin 3)).erase 1 = {0} := by decide
    rw [h2, looLogScore_def, hcard, Nat.cast_ofNat, hs1, Finset.sum_pair (by decide),
      Finset.sum_pair (by decide), he_a, he_b, dataEvent_singleton, dataEvent_singleton]
    simp [D]
    ring
  have h3 := oneStepLogExpansion b μ Finset.univ_nonempty hD_meas hH hI hS
  rw [hdata_univ] at h3
  have hcard3 : (Finset.univ : Finset (Fin 3)).card = 3 := by simp
  rw [h3, looLogScore_def, hcard3, Nat.cast_ofNat, Fin.sum_univ_three, Fin.sum_univ_three,
    hp0, hp1, hp2, he0, he1, he2]
  simp [D]
  ring

end DefinitionsAndIdentities

end Papers.arxiv_1908_08741
