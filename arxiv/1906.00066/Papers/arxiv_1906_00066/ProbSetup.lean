module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dennis Wei, Karthikeyan Natesan Ramamurthy,
   Flavio du Pin Calmon, "Optimized Score Transformation for Consistent Fair Classification",
   Journal of Machine Learning Research 22 (2021) 1-78 / arXiv:1906.00066 (v3),
   https://arxiv.org/abs/1906.00066. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1906_00066.DualSurrogate
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# Probabilistic Setup, Conditional Means, and KL-Divergence Utility Equivalence

This module formalizes the probabilistic classification setup of `arXiv:1906.00066v3`: conditional
probability functions obtained via Doob–Dynkin factorization of `MeasureTheory.condExp`,
conditional expectations on events, Bayes factorization for $p_{A,Y \mid X}$, and the equivalence
between log-loss / cross-entropy utility and joint Kullback–Leibler divergence.

## Main declarations

- `Papers.arxiv_1906_00066.condProbEventFun`, `Papers.arxiv_1906_00066.condMean`,
  `Papers.arxiv_1906_00066.origScore`, `Papers.arxiv_1906_00066.condProbY`,
  `Papers.arxiv_1906_00066.condProbAGivenXY`: conditional probability functions and Bayes
  factorization (`condProbAY_ae_eq_condProbY_mul_condProbAGivenXY`).
- `Papers.arxiv_1906_00066.jointScoreMeasure`,
  `Papers.arxiv_1906_00066.expectation_neg_log_condProb_eq_binaryCrossEntropy`,
  `Papers.arxiv_1906_00066.toReal_klDiv_jointScoreMeasure_eq`: utility cross-entropy and
  KL-divergence equivalences (`eqn:utility`, `eqn:utilityKL`).

## Source correspondence

Corresponds to `arXiv:1906.00066v3` (`20-1143.tex` Section 2 intro and Section 2.1, Eqs.
`(eqn:utility)`–`(eqn:utilityKL)`).

## Formalization notes

None in this module; see `Papers/arxiv-1906.00066/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_1906_00066

open Filter MeasureTheory Real Set
open scoped Topology ENNReal

section ConditionalProbability

variable {Ω 𝒳 𝒜 : Type*} [mΩ : MeasurableSpace Ω] [m𝒳 : MeasurableSpace 𝒳]

/-- Conditional probability function $x \mapsto \Pr(E \mid X = x)$ obtained via Doob–Dynkin
factorization of `MeasureTheory.condExp` with respect to `MeasurableSpace.comap X`, clamped to
$[0, 1]$ everywhere. -/
noncomputable def condProbEventFun (P : Measure Ω) (X : Ω → 𝒳)
    (E : Set Ω) : 𝒳 → ℝ :=
  fun x ↦ max 0 (min 1 ((stronglyMeasurable_condExp (m := MeasurableSpace.comap X m𝒳)
    (μ := P) (f := E.indicator fun _ ↦ (1 : ℝ))).exists_eq_measurable_comp.choose x))

/-- Measurability of `condProbEventFun`. -/
@[fun_prop] theorem condProbEventFun_measurable (P : Measure Ω)
    (X : Ω → 𝒳) (E : Set Ω) : Measurable (condProbEventFun P X E) := by
  unfold condProbEventFun
  have hm := (stronglyMeasurable_condExp (m := MeasurableSpace.comap X m𝒳)
    (μ := P) (f := E.indicator fun _ ↦ (1 : ℝ))).exists_eq_measurable_comp.choose_spec.1
  exact measurable_const.max (measurable_const.min hm.measurable)

/-- Range bound: `condProbEventFun` always lies in `[0, 1]`. -/
theorem condProbEventFun_mem_Icc (P : Measure Ω) (X : Ω → 𝒳) (E : Set Ω)
    (x : 𝒳) : condProbEventFun P X E x ∈ Icc 0 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- `condProbEventFun P X E ∘ X` agrees `P`-a.e. with `P[E.indicator 1 | comap X _]`. -/
theorem condProbEventFun_comp_ae_eq_condExp (P : Measure Ω) [IsFiniteMeasure P] {X : Ω → 𝒳}
    (hX : Measurable X) {E : Set Ω} (hE : MeasurableSet E) :
    (fun ω ↦ condProbEventFun P X E (X ω)) =ᵐ[P]
      P[E.indicator (fun _ ↦ (1 : ℝ)) | MeasurableSpace.comap X m𝒳] := by
  let f : Ω → ℝ := E.indicator fun _ ↦ 1
  have hm : MeasurableSpace.comap X m𝒳 ≤ mΩ := hX.comap_le
  have hspec := (stronglyMeasurable_condExp (m := MeasurableSpace.comap X m𝒳) (μ := P)
    (f := f)).exists_eq_measurable_comp.choose_spec
  have hce_eq : (fun ω ↦
      (stronglyMeasurable_condExp (m := MeasurableSpace.comap X m𝒳) (μ := P)
        (f := f)).exists_eq_measurable_comp.choose (X ω)) =
      P[f | MeasurableSpace.comap X m𝒳] := hspec.2.symm
  have h0 : (0 : Ω → ℝ) ≤ᵐ[P] P[f | MeasurableSpace.comap X m𝒳] :=
    condExp_nonneg (ae_of_all P fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)
  have h1 : P[f | MeasurableSpace.comap X m𝒳] ≤ᵐ[P] (fun _ ↦ (1 : ℝ)) := by
    have hle : f ≤ᵐ[P] fun _ ↦ (1 : ℝ) :=
      ae_of_all P fun ω ↦ by by_cases hω : ω ∈ E <;> simp [f, hω]
    have hc := condExp_mono (m := MeasurableSpace.comap X m𝒳)
      ((integrable_const (1 : ℝ)).indicator hE) (integrable_const 1) hle
    exact hc.trans (EventuallyEq.le (EventuallyEq.of_eq (condExp_const hm 1)))
  filter_upwards [h0, h1] with ω hω0 hω1
  unfold condProbEventFun
  have hval : (stronglyMeasurable_condExp (m := MeasurableSpace.comap X m𝒳) (μ := P)
      (f := f)).exists_eq_measurable_comp.choose (X ω) =
      P[f | MeasurableSpace.comap X m𝒳] ω :=
    congrFun hce_eq ω
  have h0' : (0 : ℝ) ≤ P[f | MeasurableSpace.comap X m𝒳] ω := hω0
  have h1' : P[f | MeasurableSpace.comap X m𝒳] ω ≤ 1 := hω1
  rw [hval, min_eq_right h1', max_eq_right h0']

/-- Integrating `g (X ω) * condProbEventFun P X E (X ω)` over `Ω` equals integrating `g (X ω)` over
`E`. -/
theorem integral_mul_condProbEventFun_eq_setIntegral (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → 𝒳} (hX : Measurable X) {E : Set Ω} (hE : MeasurableSet E) {g : 𝒳 → ℝ}
    (hg : Measurable g) (hg_bdd : ∃ C, ∀ x, |g x| ≤ C) :
    ∫ ω, g (X ω) * condProbEventFun P X E (X ω) ∂P = ∫ ω in E, g (X ω) ∂P := by
  have hm : MeasurableSpace.comap X m𝒳 ≤ mΩ := hX.comap_le
  obtain ⟨C, hC⟩ := hg_bdd
  have hgX_meas : StronglyMeasurable[MeasurableSpace.comap X m𝒳] (fun ω ↦ g (X ω)) :=
    (hg.comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable
  have hind_int : Integrable (E.indicator fun _ ↦ (1 : ℝ)) P :=
    (integrable_const (1 : ℝ)).indicator hE
  have hprod_int : Integrable (fun ω ↦ g (X ω) * E.indicator (fun _ ↦ (1 : ℝ)) ω) P := by
    refine Integrable.of_bound
      ((hg.comp hX).mul (measurable_const.indicator hE)).aestronglyMeasurable
      C (ae_of_all P fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    calc |g (X ω)| * |E.indicator (fun _ ↦ (1 : ℝ)) ω|
        ≤ C * 1 := mul_le_mul (hC (X ω)) (by by_cases hω : ω ∈ E <;> simp [hω])
          (abs_nonneg _) ((abs_nonneg _).trans (hC (X ω)))
      _ = C := mul_one C
  have hpull := condExp_mul_of_stronglyMeasurable_left (μ := P)
    (m := MeasurableSpace.comap X m𝒳) hgX_meas hprod_int hind_int
  have hae : (fun ω ↦ g (X ω) * condProbEventFun P X E (X ω)) =ᵐ[P]
      P[(fun ω ↦ g (X ω) * E.indicator (fun _ ↦ (1 : ℝ)) ω) | MeasurableSpace.comap X m𝒳] := by
    filter_upwards [condProbEventFun_comp_ae_eq_condExp P hX hE, hpull] with ω h1 h2
    exact (congrArg (g (X ω) * ·) h1).trans h2.symm
  rw [integral_congr_ae hae, integral_condExp hm, ← integral_indicator hE]
  refine integral_congr_ae (ae_of_all P fun ω ↦ ?_)
  by_cases hω : ω ∈ E <;> simp [hω]

/-- Conditional expectation $\mathbb{E}[f \mid E]$ of a real random variable given event $E$,
defined as $(\int_E f\, dP) / P(E)$ (totalized to $0$ when $P(E) = 0$). -/
noncomputable def condMean (P : Measure Ω) (E : Set Ω) (f : Ω → ℝ) : ℝ :=
  (∫ ω in E, f ω ∂P) / P.real E

/-- Definitional expansion of `condMean`. -/
lemma condMean_def (P : Measure Ω) (E : Set Ω) (f : Ω → ℝ) :
    condMean P E f = (∫ ω in E, f ω ∂P) / P.real E := by
  unfold condMean; rfl

/-- Tower identity relating conditional mean $\mathbb{E}[g(X) \mid E]$ to $\Pr(E \mid X)$
when $\Pr(E) > 0$. -/
theorem condMean_eq_integral_condProbEventFun (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → 𝒳} (hX : Measurable X) {E : Set Ω} (hE : MeasurableSet E)
    (hE_pos : 0 < P.real E) {g : 𝒳 → ℝ} (hg : Measurable g)
    (hg_bdd : ∃ C, ∀ x, |g x| ≤ C) :
    condMean P E (fun ω ↦ g (X ω)) =
      ∫ ω, g (X ω) * (condProbEventFun P X E (X ω) / P.real E) ∂P := by
  rw [condMean_def, div_eq_iff hE_pos.ne',
    ← integral_mul_condProbEventFun_eq_setIntegral P hX hE hg hg_bdd, ← integral_mul_const]
  refine integral_congr_ae (ae_of_all P fun ω ↦ ?_)
  dsimp only
  rw [mul_assoc, div_mul_cancel₀ _ hE_pos.ne']

/-- On `Set.univ`, `condMean` equals the unconditional expectation when $P$ is a probability
measure. -/
@[simp] theorem condMean_univ (P : Measure Ω) [IsProbabilityMeasure P] (f : Ω → ℝ) :
    condMean P Set.univ f = ∫ ω, f ω ∂P := by
  simp [condMean_def]

/-- Original score $r(x) = p_{Y \mid X}(1 \mid x)$ (`20-1143.tex` Section 2). -/
noncomputable def origScore (P : Measure Ω) (X : Ω → 𝒳)
    (Y : Ω → Fin 2) : 𝒳 → ℝ :=
  condProbEventFun P X {ω | Y ω = 1}

/-- Definitional expansion of `origScore`. -/
lemma origScore_def (P : Measure Ω) (X : Ω → 𝒳) (Y : Ω → Fin 2) :
    origScore P X Y = condProbEventFun P X {ω | Y ω = 1} := by
  unfold origScore; rfl

/-- Measurability of `origScore`. -/
@[fun_prop] theorem origScore_measurable (P : Measure Ω) (X : Ω → 𝒳)
    (Y : Ω → Fin 2) : Measurable (origScore P X Y) :=
  condProbEventFun_measurable P X _

/-- `origScore P X Y x ∈ [0, 1]` everywhere. -/
theorem origScore_mem_Icc (P : Measure Ω) (X : Ω → 𝒳) (Y : Ω → Fin 2)
    (x : 𝒳) : origScore P X Y x ∈ Icc 0 1 :=
  condProbEventFun_mem_Icc P X _ x

/-- Conditional class probability $p_{Y \mid X}(y \mid x)$ expressed in terms of $r(x)$. -/
def condProbY (r : 𝒳 → ℝ) (y : Fin 2) (x : 𝒳) : ℝ :=
  if y = 1 then r x else 1 - r x

omit m𝒳 in
@[simp] theorem condProbY_zero (r : 𝒳 → ℝ) (x : 𝒳) : condProbY r 0 x = 1 - r x := by
  simp [condProbY]

omit m𝒳 in
@[simp] theorem condProbY_one (r : 𝒳 → ℝ) (x : 𝒳) : condProbY r 1 x = r x := by
  simp [condProbY]

/-- `condProbY (origScore P X Y) y ∘ X` agrees `P`-a.e. with
`condProbEventFun P X {ω | Y ω = y}`. -/
theorem condProbY_origScore_comp_ae_eq (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → 𝒳}
    (hX : Measurable X) {Y : Ω → Fin 2} (hY : Measurable Y) (y : Fin 2) :
    (fun ω ↦ condProbY (origScore P X Y) y (X ω)) =ᵐ[P]
      fun ω ↦ condProbEventFun P X {ω' | Y ω' = y} (X ω) := by
  have hm : MeasurableSpace.comap X m𝒳 ≤ mΩ := hX.comap_le
  have hE1 : MeasurableSet {ω : Ω | Y ω = 1} := hY (measurableSet_singleton 1)
  have hE0 : MeasurableSet {ω : Ω | Y ω = 0} := hY (measurableSet_singleton 0)
  fin_cases y
  · have hsum_ind : ({ω : Ω | Y ω = 0}.indicator (fun _ ↦ (1 : ℝ))) +
        ({ω : Ω | Y ω = 1}.indicator (fun _ ↦ (1 : ℝ))) = fun _ ↦ (1 : ℝ) := by
      ext ω
      have hy : Y ω = 0 ∨ Y ω = 1 := by
        rcases (by omega : (Y ω).val = 0 ∨ (Y ω).val = 1) with h | h <;>
          [exact Or.inl (Fin.ext h); exact Or.inr (Fin.ext h)]
      rcases hy with h | h <;> simp [h]
    have hadd := condExp_add ((integrable_const (μ := P) (1 : ℝ)).indicator hE0)
      ((integrable_const (μ := P) (1 : ℝ)).indicator hE1) (MeasurableSpace.comap X m𝒳)
    have hc_const : P[fun _ : Ω ↦ (1 : ℝ) | MeasurableSpace.comap X m𝒳] = fun _ ↦ 1 :=
      condExp_const hm (1 : ℝ)
    rw [hsum_ind, hc_const] at hadd
    filter_upwards [condProbEventFun_comp_ae_eq_condExp P hX hE0,
      condProbEventFun_comp_ae_eq_condExp P hX hE1, hadd] with ω ha0 ha1 hsum
    simp only [Fin.zero_eta, condProbY_zero, origScore_def, Pi.add_apply] at ⊢ hsum
    linarith
  · simp [condProbY_one, origScore_def]

/-- Conditional probability $p_{A \mid X, Y}(a \mid x, y)$ via Doob–Dynkin factorization with
respect to $(X, Y)$, clamped to $[0, 1]$ everywhere. -/
noncomputable def condProbAGivenXY (P : Measure Ω) (X : Ω → 𝒳)
    (Y : Ω → Fin 2) (A : Ω → 𝒜) (a : 𝒜) (y : Fin 2) : 𝒳 → ℝ :=
  fun x ↦ max 0 (min 1 ((stronglyMeasurable_condExp
    (m := MeasurableSpace.comap (fun ω ↦ (X ω, Y ω)) inferInstance) (μ := P)
    (f := {ω | A ω = a}.indicator fun _ ↦ (1 : ℝ))).exists_eq_measurable_comp.choose (x, y)))

/-- Measurability of `condProbAGivenXY P X Y A a y`. -/
@[fun_prop] theorem condProbAGivenXY_measurable (P : Measure Ω)
    (X : Ω → 𝒳) (Y : Ω → Fin 2) (A : Ω → 𝒜) (a : 𝒜) (y : Fin 2) :
    Measurable (condProbAGivenXY P X Y A a y) := by
  unfold condProbAGivenXY
  have hm := (stronglyMeasurable_condExp
    (m := MeasurableSpace.comap (fun ω ↦ (X ω, Y ω)) inferInstance) (μ := P)
    (f := {ω | A ω = a}.indicator fun _ ↦ (1 : ℝ))).exists_eq_measurable_comp.choose_spec.1
  exact measurable_const.max
    (measurable_const.min (hm.measurable.comp (measurable_id.prodMk measurable_const)))

/-- Range bound: `condProbAGivenXY` lies in `[0, 1]` everywhere. -/
theorem condProbAGivenXY_mem_Icc (P : Measure Ω) (X : Ω → 𝒳)
    (Y : Ω → Fin 2) (A : Ω → 𝒜) (a : 𝒜) (y : Fin 2) (x : 𝒳) :
    condProbAGivenXY P X Y A a y x ∈ Icc 0 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- `condProbAGivenXY` agrees `P`-a.e. with `P[{A = a}.indicator 1 | comap (X, Y) _]`. -/
theorem condProbAGivenXY_comp_ae_eq_condExp (P : Measure Ω) [IsFiniteMeasure P]
    {X : Ω → 𝒳} (hX : Measurable X) {Y : Ω → Fin 2} (hY : Measurable Y)
    {A : Ω → 𝒜} [MeasurableSpace 𝒜] (hA : Measurable A) (a : 𝒜) [MeasurableSingletonClass 𝒜] :
    (fun ω ↦ condProbAGivenXY P X Y A a (Y ω) (X ω)) =ᵐ[P]
      P[{ω | A ω = a}.indicator (fun _ ↦ (1 : ℝ)) |
        MeasurableSpace.comap (fun ω ↦ (X ω, Y ω)) inferInstance] := by
  let f : Ω → ℝ := {ω | A ω = a}.indicator fun _ ↦ 1
  have hm : MeasurableSpace.comap (fun ω ↦ (X ω, Y ω)) inferInstance ≤ mΩ :=
    (hX.prodMk hY).comap_le
  have hE : MeasurableSet {ω : Ω | A ω = a} := hA (measurableSet_singleton a)
  have hspec := (stronglyMeasurable_condExp
    (m := MeasurableSpace.comap (fun ω ↦ (X ω, Y ω)) inferInstance) (μ := P)
    (f := f)).exists_eq_measurable_comp.choose_spec
  have h0 : (0 : Ω → ℝ) ≤ᵐ[P]
      P[f | MeasurableSpace.comap (fun ω ↦ (X ω, Y ω)) inferInstance] :=
    condExp_nonneg (ae_of_all P fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)
  have h1 : P[f | MeasurableSpace.comap (fun ω ↦ (X ω, Y ω)) inferInstance] ≤ᵐ[P]
      (fun _ ↦ (1 : ℝ)) := by
    have hle : f ≤ᵐ[P] fun _ ↦ (1 : ℝ) :=
      ae_of_all P fun ω ↦ by by_cases hω : A ω = a <;> simp [f, hω]
    have hc := condExp_mono (m := MeasurableSpace.comap (fun ω ↦ (X ω, Y ω)) inferInstance)
      ((integrable_const (1 : ℝ)).indicator hE) (integrable_const 1) hle
    exact hc.trans (EventuallyEq.le (EventuallyEq.of_eq (condExp_const hm 1)))
  filter_upwards [h0, h1] with ω hω0 hω1
  unfold condProbAGivenXY
  have hval : (stronglyMeasurable_condExp
      (m := MeasurableSpace.comap (fun ω ↦ (X ω, Y ω)) inferInstance) (μ := P)
      (f := f)).exists_eq_measurable_comp.choose (X ω, Y ω) =
      P[f | MeasurableSpace.comap (fun ω ↦ (X ω, Y ω)) inferInstance] ω :=
    congrFun hspec.2.symm ω
  have h0' : (0 : ℝ) ≤ P[f | MeasurableSpace.comap (fun ω ↦ (X ω, Y ω)) inferInstance] ω := hω0
  have h1' : P[f | MeasurableSpace.comap (fun ω ↦ (X ω, Y ω)) inferInstance] ω ≤ 1 := hω1
  rw [hval, min_eq_right h1', max_eq_right h0']

/-- Bayes factorization identity:
$p_{A,Y \mid X}(a, y \mid X) = p_{Y \mid X}(y \mid X)\, p_{A \mid X, Y}(a \mid X, y)$ `P`-a.e. -/
theorem condProbAY_ae_eq_condProbY_mul_condProbAGivenXY (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → 𝒳} (hX : Measurable X) {Y : Ω → Fin 2} (hY : Measurable Y)
    {A : Ω → 𝒜} [MeasurableSpace 𝒜] (hA : Measurable A) [MeasurableSingletonClass 𝒜]
    (a : 𝒜) (y : Fin 2) :
    (fun ω ↦ condProbEventFun P X {ω' | A ω' = a ∧ Y ω' = y} (X ω)) =ᵐ[P]
      fun ω ↦ condProbY (origScore P X Y) y (X ω) * condProbAGivenXY P X Y A a y (X ω) := by
  have hmX : MeasurableSpace.comap X m𝒳 ≤ mΩ := hX.comap_le
  have hmXY : MeasurableSpace.comap (fun ω ↦ (X ω, Y ω)) inferInstance ≤ mΩ :=
    (hX.prodMk hY).comap_le
  have hEA : MeasurableSet {ω : Ω | A ω = a} := hA (measurableSet_singleton a)
  have hEY : MeasurableSet {ω : Ω | Y ω = y} := hY (measurableSet_singleton y)
  have hEAY : MeasurableSet {ω : Ω | A ω = a ∧ Y ω = y} := hEA.inter hEY
  let g₂ : Ω → ℝ := fun ω ↦
    condProbY (origScore P X Y) y (X ω) * condProbAGivenXY P X Y A a y (X ω)
  have hcondY_meas : Measurable (condProbY (origScore P X Y) y) := by
    by_cases hy : y = 1
    · have hfn : condProbY (origScore P X Y) y = origScore P X Y := by ext x; simp [condProbY, hy]
      rw [hfn]; exact origScore_measurable P X Y
    · have hfn : condProbY (origScore P X Y) y = fun x ↦ 1 - origScore P X Y x := by
        ext x; simp [condProbY, hy]
      rw [hfn]; exact measurable_const.sub (origScore_measurable P X Y)
  have hg₂_sm : StronglyMeasurable[MeasurableSpace.comap X m𝒳] g₂ :=
    ((hcondY_meas.mul (condProbAGivenXY_measurable P X Y A a y)).comp
      (Measurable.of_comap_le le_rfl)).stronglyMeasurable
  have hg₂_int : Integrable g₂ P := by
    refine Integrable.of_bound ((hg₂_sm.mono hmX).aestronglyMeasurable) 1 (ae_of_all P fun ω ↦ ?_)
    have h1 := origScore_mem_Icc P X Y (X ω)
    have h2 := condProbAGivenXY_mem_Icc P X Y A a y (X ω)
    have hcY : condProbY (origScore P X Y) y (X ω) ∈ Icc 0 1 := by
      by_cases hy : y = 1
      · simp only [condProbY, hy, ↓reduceIte]; exact h1
      · simp only [condProbY, hy, ↓reduceIte]; exact ⟨sub_nonneg.mpr h1.2, by linarith [h1.1]⟩
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hcY.1, abs_of_nonneg h2.1]
    exact (mul_le_mul hcY.2 h2.2 h2.1 zero_le_one).trans_eq (one_mul 1)
  have hg₂_ae_ce : g₂ =ᵐ[P]
      P[{ω' | A ω' = a ∧ Y ω' = y}.indicator (fun _ ↦ (1 : ℝ)) | MeasurableSpace.comap X m𝒳] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hmX
      ((integrable_const (1 : ℝ)).indicator hEAY) (fun s _ _ ↦ hg₂_int.integrableOn)
      (fun s hs _ ↦ ?_) (hg₂_sm.aestronglyMeasurable)
    obtain ⟨t, ht, rfl⟩ := hs
    let gt : 𝒳 → ℝ := t.indicator fun _ ↦ 1
    let h_fun : 𝒳 → ℝ := fun x ↦ gt x * condProbAGivenXY P X Y A a y x
    have hgt : Measurable gt := measurable_const.indicator ht
    have hh_meas : Measurable h_fun := hgt.mul (condProbAGivenXY_measurable P X Y A a y)
    have hh_bdd : ∃ C, ∀ x, |h_fun x| ≤ C := ⟨1, fun x ↦ by
      have h2 := condProbAGivenXY_mem_Icc P X Y A a y x
      have h1 : |gt x| ≤ 1 := by by_cases hx : x ∈ t <;> simp [gt, hx]
      rw [abs_mul, abs_of_nonneg h2.1]
      exact (mul_le_mul h1 h2.2 h2.1 zero_le_one).trans_eq (one_mul 1)⟩
    have hL1 : ∫ ω in X ⁻¹' t, g₂ ω ∂P =
        ∫ ω, h_fun (X ω) * condProbEventFun P X {ω' | Y ω' = y} (X ω) ∂P := by
      rw [← integral_indicator (hX ht)]
      refine integral_congr_ae ?_
      filter_upwards [condProbY_origScore_comp_ae_eq P hX hY y] with ω hω
      dsimp [g₂, h_fun, gt]
      by_cases hx : X ω ∈ t
      · simp [hx, hω]; ring
      · simp [hx]
    rw [hL1, integral_mul_condProbEventFun_eq_setIntegral P hX hEY hh_meas hh_bdd]
    have hEYt : MeasurableSet[MeasurableSpace.comap (fun ω ↦ (X ω, Y ω)) inferInstance]
        (X ⁻¹' t ∩ {ω | Y ω = y}) := by
      have hm1 : MeasurableSet[MeasurableSpace.comap (fun ω ↦ (X ω, Y ω)) inferInstance]
          (X ⁻¹' t) := ⟨t ×ˢ univ, ht.prod MeasurableSet.univ, by ext ω; simp⟩
      have hm2 : MeasurableSet[MeasurableSpace.comap (fun ω ↦ (X ω, Y ω)) inferInstance]
          {ω | Y ω = y} :=
        ⟨univ ×ˢ {y}, MeasurableSet.univ.prod (measurableSet_singleton y), by ext ω; simp⟩
      exact hm1.inter hm2
    let k : Ω → ℝ := (X ⁻¹' t ∩ {ω | Y ω = y}).indicator fun _ ↦ 1
    have hk_sm : StronglyMeasurable[MeasurableSpace.comap (fun ω ↦ (X ω, Y ω)) inferInstance] k :=
      (stronglyMeasurable_const :
        StronglyMeasurable[MeasurableSpace.comap (fun ω ↦ (X ω, Y ω)) inferInstance]
          (fun _ : Ω ↦ (1 : ℝ))).indicator hEYt
    have hL2 : ∫ ω in {ω | Y ω = y}, h_fun (X ω) ∂P =
        ∫ ω, k ω * condProbAGivenXY P X Y A a (Y ω) (X ω) ∂P := by
      rw [← integral_indicator hEY]
      refine integral_congr_ae (ae_of_all P fun ω ↦ ?_)
      dsimp [k, h_fun, gt]
      by_cases hy : Y ω = y <;> by_cases hx : X ω ∈ t <;> simp [hy, hx]
    have hprod_int : Integrable (fun ω ↦ k ω * {ω' | A ω' = a}.indicator (fun _ ↦ (1 : ℝ)) ω) P :=
      Integrable.of_bound ((hk_sm.mono hmXY).mul
        (stronglyMeasurable_const.indicator hEA)).aestronglyMeasurable 1 (ae_of_all P fun ω ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          have hk1 : |k ω| ≤ 1 := by by_cases h : ω ∈ X ⁻¹' t ∩ {ω | Y ω = y} <;> simp [k, h]
          have ha1 : |{ω' | A ω' = a}.indicator (fun _ ↦ (1 : ℝ)) ω| ≤ 1 := by
            by_cases h : A ω = a <;> simp [h]
          exact (mul_le_mul hk1 ha1 (abs_nonneg _) zero_le_one).trans_eq (one_mul 1))
    have hpull := condExp_mul_of_stronglyMeasurable_left (μ := P)
      (m := MeasurableSpace.comap (fun ω ↦ (X ω, Y ω)) inferInstance) hk_sm hprod_int
      ((integrable_const (1 : ℝ)).indicator hEA)
    have hae_ce : (fun ω ↦ k ω * condProbAGivenXY P X Y A a (Y ω) (X ω)) =ᵐ[P]
        P[(fun ω ↦ k ω * {ω' | A ω' = a}.indicator (fun _ ↦ (1 : ℝ)) ω) |
          MeasurableSpace.comap (fun ω ↦ (X ω, Y ω)) inferInstance] := by
      filter_upwards [condProbAGivenXY_comp_ae_eq_condExp P hX hY hA a, hpull] with ω h1 h2
      exact (congrArg (k ω * ·) h1).trans h2.symm
    rw [hL2, integral_congr_ae hae_ce, integral_condExp hmXY, ← integral_indicator (hX ht)]
    refine integral_congr_ae (ae_of_all P fun ω ↦ ?_)
    dsimp [k]
    by_cases hx : X ω ∈ t <;> by_cases hy : Y ω = y <;> by_cases ha : A ω = a <;>
      simp [hx, hy, ha]
  exact (condProbEventFun_comp_ae_eq_condExp P hX hEAY).trans hg₂_ae_ce.symm

end ConditionalProbability

section UtilityAndKL

variable {Ω 𝒳 : Type*} [mΩ : MeasurableSpace Ω] [m𝒳 : MeasurableSpace 𝒳]

/-- Cross-entropy equivalence (`eqn:utility`, `20-1143.tex:142-144`) for interior score functions
$q : \mathcal{X} \to (0, 1)$:
$\mathbb{E}[-\log p_{Y'|X}(Y \mid X)] = \mathbb{E}[H_b(r(X), r'(X))]$. -/
theorem expectation_neg_log_condProb_eq_binaryCrossEntropy (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → 𝒳} (hX : Measurable X) {Y : Ω → Fin 2} (hY : Measurable Y)
    {q : 𝒳 → ℝ} (hq_meas : Measurable q) (hq_mem : ∀ x, q x ∈ Ioo 0 1)
    (hq_int1 : Integrable (fun ω ↦ Real.log (q (X ω))) P)
    (hq_int0 : Integrable (fun ω ↦ Real.log (1 - q (X ω))) P) :
    ∫ ω, -(if Y ω = 1 then Real.log (q (X ω)) else Real.log (1 - q (X ω))) ∂P =
      ∫ ω, binaryCrossEntropy (origScore P X Y (X ω)) (q (X ω)) ∂P := by
  have hmX : MeasurableSpace.comap X m𝒳 ≤ mΩ := hX.comap_le
  have hE1 : MeasurableSet {ω : Ω | Y ω = 1} := hY (measurableSet_singleton 1)
  have hE0 : MeasurableSet {ω : Ω | Y ω = 0} := hY (measurableSet_singleton 0)
  have hl1_sm : StronglyMeasurable[MeasurableSpace.comap X m𝒳] (fun ω ↦ Real.log (q (X ω))) :=
    ((Real.measurable_log.comp hq_meas).comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable
  have hl0_sm : StronglyMeasurable[MeasurableSpace.comap X m𝒳]
      (fun ω ↦ Real.log (1 - q (X ω))) :=
    ((Real.measurable_log.comp (measurable_const.sub hq_meas)).comp
      (Measurable.of_comap_le le_rfl)).stronglyMeasurable
  have hprod1 : Integrable (fun ω ↦ {ω' | Y ω' = 1}.indicator (fun _ ↦ (1 : ℝ)) ω *
      Real.log (q (X ω))) P :=
    Integrable.bdd_mul (c := (1 : ℝ)) hq_int1
      (measurable_const.indicator hE1).aestronglyMeasurable
      (ae_of_all P fun ω ↦ by by_cases h : Y ω = 1 <;> simp [h])
  have hprod0 : Integrable (fun ω ↦ {ω' | Y ω' = 0}.indicator (fun _ ↦ (1 : ℝ)) ω *
      Real.log (1 - q (X ω))) P :=
    Integrable.bdd_mul (c := (1 : ℝ)) hq_int0
      (measurable_const.indicator hE0).aestronglyMeasurable
      (ae_of_all P fun ω ↦ by by_cases h : Y ω = 0 <;> simp [h])
  have hpull1 := condExp_mul_of_stronglyMeasurable_right (μ := P)
    (m := MeasurableSpace.comap X m𝒳) hl1_sm hprod1 ((integrable_const (1 : ℝ)).indicator hE1)
  have hpull0 := condExp_mul_of_stronglyMeasurable_right (μ := P)
    (m := MeasurableSpace.comap X m𝒳) hl0_sm hprod0 ((integrable_const (1 : ℝ)).indicator hE0)
  have hprod1_neg : Integrable (fun ω ↦
      -({ω' | Y ω' = 1}.indicator (fun _ ↦ (1 : ℝ)) ω * Real.log (q (X ω)))) P := hprod1.neg
  have hrewrite :
      ∫ ω, -(if Y ω = 1 then Real.log (q (X ω)) else Real.log (1 - q (X ω))) ∂P =
        ∫ ω, (-({ω' | Y ω' = 1}.indicator (fun _ ↦ (1 : ℝ)) ω * Real.log (q (X ω))) -
          {ω' | Y ω' = 0}.indicator (fun _ ↦ (1 : ℝ)) ω * Real.log (1 - q (X ω))) ∂P := by
    refine integral_congr_ae (ae_of_all P fun ω ↦ ?_)
    have hy : Y ω = 0 ∨ Y ω = 1 := by
      rcases (by omega : (Y ω).val = 0 ∨ (Y ω).val = 1) with h | h <;>
        [exact Or.inl (Fin.ext h); exact Or.inr (Fin.ext h)]
    rcases hy with h | h <;> simp [h]
  rw [hrewrite, integral_sub hprod1_neg hprod0, integral_neg,
    ← integral_condExp hmX (f := fun ω ↦
      {ω' | Y ω' = 1}.indicator (fun _ ↦ (1 : ℝ)) ω * Real.log (q (X ω))),
    ← integral_condExp hmX (f := fun ω ↦
      {ω' | Y ω' = 0}.indicator (fun _ ↦ (1 : ℝ)) ω * Real.log (1 - q (X ω)))]
  have h1' : ∫ ω, P[(fun ω ↦ {ω' | Y ω' = 1}.indicator (fun _ ↦ (1 : ℝ)) ω *
      Real.log (q (X ω))) | MeasurableSpace.comap X m𝒳] ω ∂P =
      ∫ ω, origScore P X Y (X ω) * Real.log (q (X ω)) ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [hpull1, condProbEventFun_comp_ae_eq_condExp P hX hE1] with ω ha hb
    have ha' : P[(fun ω ↦ {ω' | Y ω' = 1}.indicator (fun _ ↦ (1 : ℝ)) ω *
        Real.log (q (X ω))) | MeasurableSpace.comap X m𝒳] ω =
        P[{ω' | Y ω' = 1}.indicator (fun _ ↦ (1 : ℝ)) | MeasurableSpace.comap X m𝒳] ω *
          Real.log (q (X ω)) := ha
    rw [ha', ← hb, ← origScore_def]
  have h0' : ∫ ω, P[(fun ω ↦ {ω' | Y ω' = 0}.indicator (fun _ ↦ (1 : ℝ)) ω *
      Real.log (1 - q (X ω))) | MeasurableSpace.comap X m𝒳] ω ∂P =
      ∫ ω, (1 - origScore P X Y (X ω)) * Real.log (1 - q (X ω)) ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [hpull0, condProbEventFun_comp_ae_eq_condExp P hX hE0,
      condProbY_origScore_comp_ae_eq P hX hY 0] with ω ha hb hc
    have ha' : P[(fun ω ↦ {ω' | Y ω' = 0}.indicator (fun _ ↦ (1 : ℝ)) ω *
        Real.log (1 - q (X ω))) | MeasurableSpace.comap X m𝒳] ω =
        P[{ω' | Y ω' = 0}.indicator (fun _ ↦ (1 : ℝ)) | MeasurableSpace.comap X m𝒳] ω *
          Real.log (1 - q (X ω)) := ha
    rw [ha', ← hb, ← hc, condProbY_zero]
  rw [h1', h0']
  have hint_a : Integrable (fun ω ↦ -(origScore P X Y (X ω) * Real.log (q (X ω)))) P := by
    refine (Integrable.bdd_mul (c := (1 : ℝ)) hq_int1
      ((origScore_measurable P X Y).comp hX).aestronglyMeasurable
      (ae_of_all P fun ω ↦ ?_)).neg
    have hmem := origScore_mem_Icc P X Y (X ω)
    rw [Real.norm_eq_abs, Function.comp_apply, abs_of_nonneg hmem.1]
    exact hmem.2
  have hint_b : Integrable (fun ω ↦ (1 - origScore P X Y (X ω)) * Real.log (1 - q (X ω))) P := by
    refine Integrable.bdd_mul (c := (1 : ℝ)) hq_int0
      ((measurable_const.sub (origScore_measurable P X Y)).comp hX).aestronglyMeasurable
      (ae_of_all P fun ω ↦ ?_)
    have hmem := origScore_mem_Icc P X Y (X ω)
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hmem.2)]
    linarith [hmem.1]
  have hneg_a : -(∫ ω, origScore P X Y (X ω) * Real.log (q (X ω)) ∂P) =
      ∫ ω, -(origScore P X Y (X ω) * Real.log (q (X ω))) ∂P := (integral_neg _).symm
  rw [hneg_a, ← integral_sub hint_a hint_b]
  refine integral_congr_ae (ae_of_all P fun ω ↦ ?_)
  dsimp only
  have hmem := hq_mem (X ω)
  rw [← EReal.toReal_coe (binaryCrossEntropy (origScore P X Y (X ω)) (q (X ω))),
    ← binaryCrossEntropyEReal_of_mem_Ioo _ hmem, binaryCrossEntropyEReal_def]
  simp only [hmem.1.ne', hmem.2.ne, ↓reduceIte, EReal.toReal_coe, binaryCrossEntropy_def]
  ring

/-- Joint probability measure on $\mathcal{X} \times \{0, 1\}$ with marginal `P_X` on $\mathcal{X}$
and conditional positive-class score `q : 𝒳 → [0, 1]`. -/
noncomputable def jointScoreMeasure (P_X : Measure 𝒳) (q : 𝒳 → ℝ) : Measure (𝒳 × Fin 2) :=
  (P_X.prod (Measure.count : Measure (Fin 2))).withDensity
    fun p ↦ ENNReal.ofReal (condProbY q p.2 p.1)

/-- Definitional expansion of `jointScoreMeasure`. -/
lemma jointScoreMeasure_def (P_X : Measure 𝒳) (q : 𝒳 → ℝ) :
    jointScoreMeasure P_X q = (P_X.prod (Measure.count : Measure (Fin 2))).withDensity
      fun p ↦ ENNReal.ofReal (condProbY q p.2 p.1) := by
  unfold jointScoreMeasure; rfl

/-- `jointScoreMeasure P_X q` is a probability measure whenever `P_X` is a probability measure
and `q x ∈ [0, 1]`. -/
theorem isProbabilityMeasure_jointScoreMeasure (P_X : Measure 𝒳) [IsProbabilityMeasure P_X]
    {q : 𝒳 → ℝ} (hq_meas : Measurable q) (hq_mem : ∀ x, q x ∈ Icc 0 1) :
    IsProbabilityMeasure (jointScoreMeasure P_X q) := by
  refine ⟨?_⟩
  rw [jointScoreMeasure_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  have hw_meas : Measurable (fun p : 𝒳 × Fin 2 ↦ ENNReal.ofReal (condProbY q p.2 p.1)) := by
    refine ENNReal.measurable_ofReal.comp ?_
    exact Measurable.ite (measurable_snd (measurableSet_singleton 1)) (hq_meas.comp measurable_fst)
      (measurable_const.sub (hq_meas.comp measurable_fst))
  rw [lintegral_prod _ hw_meas.aemeasurable]
  have hinner : ∀ x : 𝒳, ∫⁻ y : Fin 2, ENNReal.ofReal (condProbY q y x) ∂Measure.count = 1 := by
    intro x
    rw [lintegral_count, tsum_fintype, Fin.sum_univ_two, condProbY_zero, condProbY_one]
    have hx := hq_mem x
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr hx.2) hx.1, sub_add_cancel, ENNReal.ofReal_one]
  simp_rw [hinner, lintegral_const, measure_univ, one_mul]

/-- KL-divergence utility identity (`eqn:utilityKL`, `20-1143.tex:168-170`):
for $r : \mathcal{X} \to [0, 1]$ and $r' : \mathcal{X} \to (0, 1)$,
$D_{\mathrm{KL}}(p_{X,Y} \,\Vert\, p_{X,Y'}) = \mathbb{E}[H_b(r(X), r'(X))] -
\mathbb{E}[H_b(r(X))]$. -/
theorem toReal_klDiv_jointScoreMeasure_eq (P_X : Measure 𝒳) [IsProbabilityMeasure P_X]
    {r r' : 𝒳 → ℝ} (hr_meas : Measurable r) (hr'_meas : Measurable r')
    (hr_mem : ∀ x, r x ∈ Icc 0 1) (hr'_mem : ∀ x, r' x ∈ Ioo 0 1)
    (hint : Integrable (fun x ↦ binaryCrossEntropy (r x) (r' x)) P_X) :
    (InformationTheory.klDiv (jointScoreMeasure P_X r) (jointScoreMeasure P_X r')).toReal =
      (∫ x, binaryCrossEntropy (r x) (r' x) ∂P_X) - ∫ x, Real.binEntropy (r x) ∂P_X := by
  let ξ : Measure (𝒳 × Fin 2) := P_X.prod (Measure.count : Measure (Fin 2))
  let w : 𝒳 × Fin 2 → ℝ := fun p ↦ condProbY r p.2 p.1
  let w' : 𝒳 × Fin 2 → ℝ := fun p ↦ condProbY r' p.2 p.1
  let μ := jointScoreMeasure P_X r
  let ν := jointScoreMeasure P_X r'
  have hw_meas : Measurable w :=
    Measurable.ite (measurable_snd (measurableSet_singleton 1)) (hr_meas.comp measurable_fst)
      (measurable_const.sub (hr_meas.comp measurable_fst))
  have hw'_meas : Measurable w' :=
    Measurable.ite (measurable_snd (measurableSet_singleton 1)) (hr'_meas.comp measurable_fst)
      (measurable_const.sub (hr'_meas.comp measurable_fst))
  have hw'_pos : ∀ p : 𝒳 × Fin 2, 0 < w' p := fun ⟨x, y⟩ ↦ by
    fin_cases y <;> simp [w', condProbY, sub_pos.mpr (hr'_mem x).2, (hr'_mem x).1]
  have hw_nonneg : ∀ p : 𝒳 × Fin 2, 0 ≤ w p := fun ⟨x, y⟩ ↦ by
    fin_cases y <;> simp [w, condProbY, sub_nonneg.mpr (hr_mem x).2, (hr_mem x).1]
  have hw'_ne0 : ∀ᵐ p ∂ξ, ENNReal.ofReal (w' p) ≠ 0 :=
    ae_of_all ξ fun p ↦ (ENNReal.ofReal_pos.mpr (hw'_pos p)).ne'
  have hξν : ξ ≪ ν := withDensity_absolutelyContinuous'
    (ENNReal.measurable_ofReal.comp hw'_meas).aemeasurable hw'_ne0
  have hμξ : μ ≪ ξ := withDensity_absolutelyContinuous ξ fun p ↦ ENNReal.ofReal (w p)
  have hνξ : ν ≪ ξ := withDensity_absolutelyContinuous ξ fun p ↦ ENNReal.ofReal (w' p)
  have hμν : μ ≪ ν := hμξ.trans hξν
  have : IsProbabilityMeasure μ :=
    isProbabilityMeasure_jointScoreMeasure P_X hr_meas hr_mem
  have : IsProbabilityMeasure ν :=
    isProbabilityMeasure_jointScoreMeasure P_X hr'_meas fun x ↦ ⟨(hr'_mem x).1.le, (hr'_mem x).2.le⟩
  have hrn_left : μ.rnDeriv ξ =ᵐ[ξ] fun p ↦ ENNReal.ofReal (w p) :=
    Measure.rnDeriv_withDensity ξ (ENNReal.measurable_ofReal.comp hw_meas)
  have hrn_right : ν.rnDeriv ξ =ᵐ[ξ] fun p ↦ ENNReal.ofReal (w' p) :=
    Measure.rnDeriv_withDensity ξ (ENNReal.measurable_ofReal.comp hw'_meas)
  have hrn_div : μ.rnDeriv ν =ᵐ[ν] fun p ↦ ENNReal.ofReal (w p / w' p) := by
    have hdiv := Measure.rnDeriv_eq_div hμξ hνξ
    filter_upwards [hdiv, hνξ.ae_eq hrn_left, hνξ.ae_eq hrn_right] with p hp hL hR
    rw [hp, hL, hR, ENNReal.ofReal_div_of_pos (hw'_pos p)]
  rw [InformationTheory.toReal_klDiv_eq_integral_klFun hμν]
  have hbin_int : Integrable (fun x ↦ Real.binEntropy (r x)) P_X :=
    Integrable.of_bound ((Real.binEntropy_continuous.measurable.comp hr_meas).aestronglyMeasurable)
      (Real.log 2) (ae_of_all P_X fun x ↦ by
        have h0 := Real.binEntropy_nonneg (hr_mem x).1 (hr_mem x).2
        rw [Real.norm_eq_abs, abs_of_nonneg h0]
        exact Real.binEntropy_le_log_two)
  have hint_kl_ν : Integrable (fun p ↦ InformationTheory.klFun ((μ.rnDeriv ν p).toReal)) ν := by
    have hcongr : (fun p ↦ InformationTheory.klFun ((μ.rnDeriv ν p).toReal)) =ᵐ[ν]
        fun p ↦ InformationTheory.klFun (w p / w' p) := by
      filter_upwards [hrn_div] with p hp
      rw [hp, ENNReal.toReal_ofReal (div_nonneg (hw_nonneg p) (hw'_pos p).le)]
    rw [integrable_congr hcongr]
    rw [← integrable_toReal_rnDeriv_mul_iff hνξ]
    have hmul_eq : (fun p ↦ (ν.rnDeriv ξ p).toReal * InformationTheory.klFun (w p / w' p)) =ᵐ[ξ]
        fun p ↦ w' p * InformationTheory.klFun (w p / w' p) := by
      filter_upwards [hrn_right] with p hp
      rw [hp, ENNReal.toReal_ofReal (hw'_pos p).le]
    rw [integrable_congr hmul_eq]
    have hint_bin : Integrable (fun x ↦ InformationTheory.binaryKLDiv (r x) (r' x)) P_X := by
      have heq_b : (fun x ↦ InformationTheory.binaryKLDiv (r x) (r' x)) =
          fun x ↦ binaryCrossEntropy (r x) (r' x) - Real.binEntropy (r x) := by
        ext x
        have h := binaryCrossEntropy_eq_binEntropy_add_binaryKLDiv (r x)
          (hr'_mem x).1.ne' (hr'_mem x).2.ne
        linarith
      rw [heq_b]
      exact hint.sub hbin_int
    refine (integrable_prod_iff ?_).2 ⟨ae_of_all P_X fun _ ↦ .of_finite, ?_⟩
    · exact ((hw'_meas.mul (InformationTheory.continuous_klFun.measurable.comp
        (hw_meas.div hw'_meas))).aestronglyMeasurable)
    · have hnorm_int : ∀ x, ∫ y : Fin 2,
          ‖w' (x, y) * InformationTheory.klFun (w (x, y) / w' (x, y))‖ ∂Measure.count =
          InformationTheory.binaryKLDiv (r x) (r' x) := by
        intro x
        rw [integral_fintype .of_finite]
        have hnn0 : 0 ≤ w' (x, 0) * InformationTheory.klFun (w (x, 0) / w' (x, 0)) :=
          mul_nonneg (hw'_pos _).le
            (InformationTheory.klFun_nonneg (div_nonneg (hw_nonneg _) (hw'_pos _).le))
        have hnn1 : 0 ≤ w' (x, 1) * InformationTheory.klFun (w (x, 1) / w' (x, 1)) :=
          mul_nonneg (hw'_pos _).le
            (InformationTheory.klFun_nonneg (div_nonneg (hw_nonneg _) (hw'_pos _).le))
        simp only [Measure.real_def, Measure.count_singleton, ENNReal.toReal_one, one_smul,
          Real.norm_eq_abs, Fin.sum_univ_two, abs_of_nonneg hnn0, abs_of_nonneg hnn1]
        dsimp [w, w']
        rw [condProbY_zero, condProbY_zero, condProbY_one, condProbY_one,
          InformationTheory.klFun_apply, InformationTheory.klFun_apply,
          InformationTheory.binaryKLDiv_def]
        have h1x : 1 - r' x ≠ 0 := (sub_pos.mpr (hr'_mem x).2).ne'
        have hx0 : r' x ≠ 0 := (hr'_mem x).1.ne'
        field_simp [h1x, hx0]
        ring
      simp_rw [hnorm_int]
      exact hint_bin
  have hcongr_val : ∫ p, InformationTheory.klFun ((μ.rnDeriv ν p).toReal) ∂ν =
      ∫ p, InformationTheory.klFun (w p / w' p) ∂ν := by
    refine integral_congr_ae ?_
    filter_upwards [hrn_div] with p hp
    rw [hp, ENNReal.toReal_ofReal (div_nonneg (hw_nonneg p) (hw'_pos p).le)]
  rw [hcongr_val, ← integral_toReal_rnDeriv_mul hνξ]
  have hcongr_ξ : (fun p ↦ (ν.rnDeriv ξ p).toReal * InformationTheory.klFun (w p / w' p)) =ᵐ[ξ]
      fun p ↦ w' p * InformationTheory.klFun (w p / w' p) := by
    filter_upwards [hrn_right] with p hp
    rw [hp, ENNReal.toReal_ofReal (hw'_pos p).le]
  rw [integral_congr_ae hcongr_ξ, integral_prod _ ?_]
  swap
  · rw [← integrable_congr hcongr_ξ, integrable_toReal_rnDeriv_mul_iff hνξ]
    have hcongr2 : (fun p ↦ InformationTheory.klFun ((μ.rnDeriv ν p).toReal)) =ᵐ[ν]
        fun p ↦ InformationTheory.klFun (w p / w' p) := by
      filter_upwards [hrn_div] with p hp
      rw [hp, ENNReal.toReal_ofReal (div_nonneg (hw_nonneg p) (hw'_pos p).le)]
    exact (integrable_congr hcongr2).mp hint_kl_ν
  have hinner_val : ∀ x, ∫ y : Fin 2, w' (x, y) * InformationTheory.klFun (w (x, y) / w' (x, y))
      ∂Measure.count = binaryCrossEntropy (r x) (r' x) - Real.binEntropy (r x) := by
    intro x
    rw [integral_fintype .of_finite]
    simp only [Measure.real_def, Measure.count_singleton, ENNReal.toReal_one, one_smul,
      Fin.sum_univ_two]
    dsimp [w, w']
    rw [condProbY_zero, condProbY_zero, condProbY_one, condProbY_one,
      InformationTheory.klFun_apply, InformationTheory.klFun_apply]
    have h1x : 1 - r' x ≠ 0 := (sub_pos.mpr (hr'_mem x).2).ne'
    have hx0 : r' x ≠ 0 := (hr'_mem x).1.ne'
    have hsum_kl : (1 - r' x) * ((1 - r x) / (1 - r' x) * Real.log ((1 - r x) / (1 - r' x)) + 1 -
        (1 - r x) / (1 - r' x)) +
        r' x * (r x / r' x * Real.log (r x / r' x) + 1 - r x / r' x) =
        InformationTheory.binaryKLDiv (r x) (r' x) := by
      rw [InformationTheory.binaryKLDiv_def]
      field_simp [h1x, hx0]
      ring
    rw [hsum_kl]
    linarith [binaryCrossEntropy_eq_binEntropy_add_binaryKLDiv (r x) hx0 (hr'_mem x).2.ne]
  simp_rw [hinner_val]
  exact integral_sub hint hbin_int

end UtilityAndKL

end Papers.arxiv_1906_00066
