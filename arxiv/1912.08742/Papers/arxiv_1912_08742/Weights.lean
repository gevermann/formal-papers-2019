module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nima Moshayedi, Fabio Musio, "Computation
   of Kontsevich Weights of Connection and Curvature Graphs for Symplectic Poisson Structures",
   arXiv:1912.08742, https://arxiv.org/abs/1912.08742, DOI:
   https://doi.org/10.4310/ATMP.2021.v25.n5.a5. Original paper copyright (c) 2019 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.KontsevichWeights.AngleFunction
public import PaperLib.Analysis.Complex.KontsevichWeights.WedgeIntegral
public import PaperLib.Analysis.Complex.KontsevichWeights.WheelIntegral
public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_1912_08742.Graphs
public import Papers.arxiv_1912_08742.BinomialSums

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Kontsevich Weight Integrals on Symplectic Configuration Spaces

Complete formalization of the configuration-space Kontsevich weight integrals, closed-form
evaluations for the three canonical top-form symplectic graph families $\Gamma_n$, $\Upsilon_n$,
and $\Lambda_n$, and the Section 2.4 cross-family relation
$w_{\Gamma_n} = \frac{1}{n+1} w_{\Upsilon_{n+1}}$ from Moshayedi and Musio
(`arXiv:1912.08742v2`, Section 2), proved under standard Lean axioms.

## Main declarations

- **Configuration-space integration domains & null-set equivalences**: `uhpPiSet`,
  `bulkConfigSet`, `configSpaceBulkSetEquiv`, `bulkConfigSet_ae_eq`, `oneBdryConfigSet`,
  `configSpaceOneBdrySetEquiv`, `oneBdryConfigSet_ae_eq`, `twoBdryConfigSet`,
  `configSpaceTwoBdrySetEquiv`, `twoBdryConfigSet_ae_eq`.
- **Case 1 (`\Gamma_n` on `C_{n+2,0}`)**: `gammaIntegrand`, `gammaWeightAt`, `gammaWeight`,
  `integrableOn_gammaIntegrand`, `integrableOn_gammaIntegrand_prod`,
  `gammaWeightAt_eq_prod_integral`, `gammaWeightAt_eq_of_im_pos`, `gammaWeight_eq_wheel_integral`,
  `gammaWeight_eq_sum_stepCoeff`, `gammaWeight_eq_hypergeom`, `gammaWeight_even_sum`,
  `gammaWeight_even`, `gammaWeight_eq_closed`, `gammaWeight_zero`–`gammaWeight_nine`.
- **Case 2 (`\Upsilon_n` on `C_{n+1,1}`)**: `upsilonIntegrand`, `upsilonWeightAt`,
  `upsilonWeight`, `integrableOn_upsilonIntegrand`, `integrableOn_upsilonIntegrand_prod`,
  `upsilonWeightAt_eq_prod_integral`, `upsilonWeightAt_eq`, `upsilonWeight_eq_semicircle_integral`,
  `upsilonWeight_eq_sumA_sub_sumB_add_sumC`, `upsilonWeight_eq`, `upsilonWeight_eq_formula`,
  `upsilonWeight_odd`, `upsilonWeight_zero`–`upsilonWeight_nine`.
- **Case 3 (`\Lambda_n` on `C_{n,2}`)**: `lambdaIntegrand`, `lambdaWeightAt`, `lambdaWeight`,
  `integrableOn_lambdaIntegrand`, `integrableOn_lambdaIntegrand_uhpPi`,
  `lambdaWeightAt_eq_prod_integral`, `lambdaWeightAt_eq`, `lambdaWeight_zero`, `lambdaWeight_one`,
  `lambdaWeight_eq`.
- **Cross-family identity (Section 2.4, Eq. `(86)`)**: `gammaWeight_eq_div_upsilonWeight`.

## Source correspondence

From `Kontsevich_weights.tex` (`arXiv:1912.08742v2`, Section 2, lines `753–1544`):
- Convergence on non-compactified `C_{n,m}` (Remark 2.1, lines `823–826`):
  `integrableOn_gammaIntegrand`, `integrableOn_upsilonIntegrand`, `integrableOn_lambdaIntegrand`.
- Section 2.1 (`\Gamma_n`, Eqs. `(19)`–`(50)`, Table 1 `\label{table: Kontsevich weights 1}`):
  `gammaWeightAt`, `gammaWeight`, `gammaWeightAt_eq_of_im_pos`, `gammaWeight_eq_wheel_integral`,
  `gammaWeight_eq_sum_stepCoeff`, `gammaWeight_eq_hypergeom`, `gammaWeight_even_sum`,
  `gammaWeight_even`, `gammaWeight_eq_closed`, `gammaWeight_zero`–`gammaWeight_nine`.
- Section 2.2 (`\Upsilon_n`, Eqs. `(51)`–`(70)`, Table 2 `\label{table: Kontsevich weights 2}`):
  `upsilonWeightAt`, `upsilonWeight`, `upsilonWeightAt_eq`, `upsilonWeight_eq_semicircle_integral`,
  `upsilonWeight_eq_sumA_sub_sumB_add_sumC`, `upsilonWeight_eq`, `upsilonWeight_odd`,
  `upsilonWeight_zero`–`upsilonWeight_nine`.
- Section 2.3 (`\Lambda_n`, Eqs. `(71)`–`(78)`): `lambdaWeightAt`, `lambdaWeight`,
  `lambdaWeightAt_eq`, `lambdaWeight_zero`, `lambdaWeight_one`, `lambdaWeight_eq`.
- Section 2.4 (`\label{subsec:another_explicit_approach}`, Eq. `(86)`):
  `gammaWeight_eq_div_upsilonWeight`.

## Formalization notes

In `arXiv:1912.08742v2` Section 2.2 (prose after Table 2, line `1400`), the sanity-check sentence
writes that `\Upsilon_0` has weight "zero", whereas Eq. `(69)` (line `1378`), Table 2 (lines
`1385–1398`), and Section 3.4 Eq. `(97)` (lines `1609–1612`) all evaluate `w_{\Upsilon_0} = 1`
(so that `\mathcal{D}_G = D_G + O(\hbar^2)`).
-/

public section

noncomputable section

namespace Papers.arxiv_1912_08742

open KontsevichWeights MeasureTheory Metric Set
open UpperHalfPlane (upperHalfPlaneSet)

/-! ### 1. Configuration-Space Integration Domains and Null-Set Removal -/

/-- Product upper half-plane domain `\mathbb{H}^n` inside `Fin n → ℂ`. -/
def uhpPiSet (n : ℕ) : Set (Fin n → ℂ) := Set.univ.pi fun _ : Fin n ↦ upperHalfPlaneSet

theorem uhpPiSet_def (n : ℕ) : uhpPiSet n = Set.univ.pi fun _ : Fin n ↦ upperHalfPlaneSet := by rfl

@[simp] theorem mem_uhpPiSet {n : ℕ} {z : Fin n → ℂ} :
    z ∈ uhpPiSet n ↔ ∀ i, z i ∈ upperHalfPlaneSet := by simp [uhpPiSet_def]

/-- Measurability of the `n`-fold upper half-plane `uhpPiSet n`. -/
theorem measurableSet_uhpPiSet (n : ℕ) : MeasurableSet (uhpPiSet n) := by
  rw [uhpPiSet_def]; exact MeasurableSet.univ_pi fun _ ↦ measurableSet_upperHalfPlaneSet

/-- Punctured configuration-space slice in `ℂ × (Fin n → ℂ)` for `C_{n+2,0}` with first `R`-vertex
gauge-fixed at `x`. -/
def bulkConfigSet (x : ℂ) (n : ℕ) : Set (ℂ × (Fin n → ℂ)) :=
  {p | p.1 ∈ upperHalfPlaneSet ∧ (∀ k, p.2 k ∈ upperHalfPlaneSet) ∧
    p.1 ≠ x ∧ (∀ k, p.2 k ≠ x) ∧ (∀ k, p.2 k ≠ p.1) ∧ Function.Injective p.2}

theorem bulkConfigSet_def (x : ℂ) (n : ℕ) :
    bulkConfigSet x n = {p | p.1 ∈ upperHalfPlaneSet ∧ (∀ k, p.2 k ∈ upperHalfPlaneSet) ∧
      p.1 ≠ x ∧ (∀ k, p.2 k ≠ x) ∧ (∀ k, p.2 k ≠ p.1) ∧ Function.Injective p.2} := by rfl

@[simp] theorem mem_bulkConfigSet {x : ℂ} {n : ℕ} {p : ℂ × (Fin n → ℂ)} :
    p ∈ bulkConfigSet x n ↔ p.1 ∈ upperHalfPlaneSet ∧ (∀ k, p.2 k ∈ upperHalfPlaneSet) ∧
      p.1 ≠ x ∧ (∀ k, p.2 k ≠ x) ∧ (∀ k, p.2 k ≠ p.1) ∧ Function.Injective p.2 := by rfl

/-- Canonical bijection between `ConfigSpace (n + 2) 0` and `bulkConfigSet Complex.I n`. -/
def configSpaceBulkSetEquiv (n : ℕ) : ConfigSpace (n + 2) 0 ≃ bulkConfigSet Complex.I n :=
  (configSpaceBulkEquiv n).trans
    { toFun := fun p ↦ ⟨((p.1.1 : ℂ), fun k ↦ (p.1.2 k : ℂ)),
        mem_bulkConfigSet.mpr ⟨p.1.1.im_pos, fun k ↦ (p.1.2 k).im_pos,
          fun h ↦ p.2.1 (UpperHalfPlane.ext h), fun k h ↦ p.2.2.1 k (UpperHalfPlane.ext h),
          fun k h ↦ p.2.2.2.1 k (UpperHalfPlane.ext h),
          fun _ _ h ↦ p.2.2.2.2 (UpperHalfPlane.ext h)⟩⟩
      invFun := fun q ↦ let hq := mem_bulkConfigSet.mp q.2
        ⟨(⟨q.1.1, hq.1⟩, fun k ↦ ⟨q.1.2 k, hq.2.1 k⟩),
          fun h ↦ hq.2.2.1 (congrArg UpperHalfPlane.coe h),
          fun k h ↦ hq.2.2.2.1 k (congrArg UpperHalfPlane.coe h),
          fun k h ↦ hq.2.2.2.2.1 k (congrArg UpperHalfPlane.coe h),
          fun _ _ h ↦ hq.2.2.2.2.2 (congrArg UpperHalfPlane.coe h)⟩
      left_inv := fun _ ↦ Subtype.ext (Prod.ext (UpperHalfPlane.ext rfl)
        (funext fun _ ↦ UpperHalfPlane.ext rfl))
      right_inv := fun _ ↦ Subtype.ext (Prod.ext rfl (funext fun _ ↦ rfl)) }

/-- Punctured configuration-space slice in `ℝ × (Fin n → ℂ)` for `C_{n+1,1}` with boundary vertex
gauge-fixed at `q` and `R`-vertex on the upper unit semicircle `semicirclePoint q α`. -/
def oneBdryConfigSet (q : ℝ) (n : ℕ) : Set (ℝ × (Fin n → ℂ)) :=
  {p | p.1 ∈ Ioo (0 : ℝ) Real.pi ∧ (∀ k, p.2 k ∈ upperHalfPlaneSet) ∧
    (∀ k, p.2 k ≠ semicirclePoint q p.1) ∧ Function.Injective p.2}

theorem oneBdryConfigSet_def (q : ℝ) (n : ℕ) :
    oneBdryConfigSet q n = {p | p.1 ∈ Ioo (0 : ℝ) Real.pi ∧ (∀ k, p.2 k ∈ upperHalfPlaneSet) ∧
      (∀ k, p.2 k ≠ semicirclePoint q p.1) ∧ Function.Injective p.2} := by rfl

@[simp] theorem mem_oneBdryConfigSet {q : ℝ} {n : ℕ} {p : ℝ × (Fin n → ℂ)} :
    p ∈ oneBdryConfigSet q n ↔ p.1 ∈ Ioo (0 : ℝ) Real.pi ∧ (∀ k, p.2 k ∈ upperHalfPlaneSet) ∧
      (∀ k, p.2 k ≠ semicirclePoint q p.1) ∧ Function.Injective p.2 := by rfl

/-- Canonical bijection between `ConfigSpace (n + 1) 1` and `oneBdryConfigSet 0 n`. -/
def configSpaceOneBdrySetEquiv (n : ℕ) : ConfigSpace (n + 1) 1 ≃ oneBdryConfigSet 0 n :=
  (configSpaceOneBdryEquiv n).trans
    { toFun := fun p ↦ ⟨(p.1.1.1, fun k ↦ (p.1.2 k : ℂ)),
        mem_oneBdryConfigSet.mpr ⟨p.1.1.2, fun k ↦ (p.1.2 k).im_pos,
          fun k ↦ by simpa [semicirclePoint_def] using p.2.1 k,
          fun _ _ h ↦ p.2.2 (UpperHalfPlane.ext h)⟩⟩
      invFun := fun q ↦ let hq := mem_oneBdryConfigSet.mp q.2
        ⟨(⟨q.1.1, hq.1⟩, fun k ↦ ⟨q.1.2 k, hq.2.1 k⟩),
          fun k ↦ by simpa [semicirclePoint_def] using hq.2.2.1 k,
          fun _ _ h ↦ hq.2.2.2 (congrArg UpperHalfPlane.coe h)⟩
      left_inv := fun _ ↦ Subtype.ext (Prod.ext (Subtype.ext rfl)
        (funext fun _ ↦ UpperHalfPlane.ext rfl))
      right_inv := fun _ ↦ Subtype.ext (Prod.ext rfl (funext fun _ ↦ rfl)) }

/-- Injective configuration-space slice in `Fin n → ℂ` for `C_{n,2}`. -/
def twoBdryConfigSet (n : ℕ) : Set (Fin n → ℂ) :=
  {z | (∀ k, z k ∈ upperHalfPlaneSet) ∧ Function.Injective z}

theorem twoBdryConfigSet_def (n : ℕ) :
    twoBdryConfigSet n = {z | (∀ k, z k ∈ upperHalfPlaneSet) ∧ Function.Injective z} := by rfl

@[simp] theorem mem_twoBdryConfigSet {n : ℕ} {z : Fin n → ℂ} :
    z ∈ twoBdryConfigSet n ↔ (∀ k, z k ∈ upperHalfPlaneSet) ∧ Function.Injective z := by rfl

/-- Canonical bijection between `ConfigSpace n 2` and `twoBdryConfigSet n`. -/
def configSpaceTwoBdrySetEquiv (n : ℕ) : ConfigSpace n 2 ≃ twoBdryConfigSet n :=
  (configSpaceTwoBdryEquiv n).trans
    { toFun := fun z ↦ ⟨fun k ↦ (z.1 k : ℂ), mem_twoBdryConfigSet.mpr
        ⟨fun k ↦ (z.1 k).im_pos, fun _ _ h ↦ z.2 (UpperHalfPlane.ext h)⟩⟩
      invFun := fun z ↦ let hz := mem_twoBdryConfigSet.mp z.2
        ⟨fun k ↦ ⟨z.1 k, hz.1 k⟩, fun _ _ h ↦ hz.2 (congrArg UpperHalfPlane.coe h)⟩
      left_inv := fun _ ↦ Subtype.ext (funext fun _ ↦ UpperHalfPlane.ext rfl)
      right_inv := fun _ ↦ Subtype.ext (funext fun _ ↦ rfl) }

private lemma measure_prod_fst_eq_zero {β : Type*} [MeasurableSpace β] (ν : Measure β) [SFinite ν]
    {f : β → ℂ} (hf : Measurable f) :
    ((volume : Measure ℂ).prod ν) {p : ℂ × β | p.1 = f p.2} = 0 := by
  have hm : MeasurableSet {p : ℂ × β | p.1 = f p.2} :=
    measurableSet_eq_fun measurable_fst (hf.comp measurable_snd)
  rw [Measure.prod_apply_symm hm]
  simp [preimage, ofPred_eq_eq_singleton]

private lemma volume_pi_eval_eq_other {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    (volume : Measure (Fin n → ℂ)) {z | z i = z j} = 0 := by
  cases n with
  | zero => exact i.elim0
  | succ m =>
    rw [volume_pi]
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hij.symm
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℂ) i
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ (volume : Measure ℂ)) i
    have hpre : {z : Fin (m + 1) → ℂ | z i = z (i.succAbove k)} =
        e ⁻¹' {p : ℂ × (Fin m → ℂ) | p.1 = p.2 k} := by
      ext z; simp [e, MeasurableEquiv.piFinSuccAbove_apply, Fin.removeNth_apply]
    rw [hpre, hmp.measure_preimage_equiv]
    exact measure_prod_fst_eq_zero (Measure.pi fun _ : Fin m ↦ (volume : Measure ℂ))
      (measurable_pi_apply k)

private lemma volume_prod_snd_eval_eq_fst {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {n : ℕ} (k : Fin n) {g : α → ℂ} (hg : Measurable g) :
    (μ.prod (volume : Measure (Fin n → ℂ))) {p : α × (Fin n → ℂ) | p.2 k = g p.1} = 0 := by
  cases n with
  | zero => exact k.elim0
  | succ m =>
    have hm : MeasurableSet {p : α × (Fin (m + 1) → ℂ) | p.2 k = g p.1} :=
      measurableSet_eq_fun ((measurable_pi_apply k).comp measurable_snd) (hg.comp measurable_fst)
    rw [Measure.prod_apply hm]
    have hpt : ∀ x : α, (volume : Measure (Fin (m + 1) → ℂ))
        ((fun y : Fin (m + 1) → ℂ ↦ (x, y)) ⁻¹'
          {p : α × (Fin (m + 1) → ℂ) | p.2 k = g p.1}) = 0 := fun x ↦ by
      rw [volume_pi]
      let e₁ := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℂ) k
      have hmp₁ := measurePreserving_piFinSuccAbove
        (fun _ : Fin (m + 1) ↦ (volume : Measure ℂ)) k
      have hpre : (fun y : Fin (m + 1) → ℂ ↦ (x, y)) ⁻¹'
          {p : α × (Fin (m + 1) → ℂ) | p.2 k = g p.1} = e₁ ⁻¹' ({g x} ×ˢ univ) := by
        ext y; simp [e₁]
      rw [hpre, hmp₁.measure_preimage_equiv, Measure.prod_prod]; simp
    simp_rw [hpt, lintegral_zero]

private lemma volume_not_injective_zero (n : ℕ) :
    (volume : Measure (Fin n → ℂ)) {z | ¬ Function.Injective z} = 0 := by
  have hsub : {z : Fin n → ℂ | ¬ Function.Injective z} ⊆
      ⋃ p : {q : Fin n × Fin n // q.1 ≠ q.2}, {z | z p.1.1 = z p.1.2} := fun z hz ↦ by
    simp only [mem_ofPred_eq, Function.Injective, not_forall] at hz
    obtain ⟨i, j, hij, hne⟩ := hz
    exact mem_iUnion.mpr ⟨⟨(i, j), hne⟩, hij⟩
  exact measure_mono_null hsub (measure_iUnion_null fun p ↦ volume_pi_eval_eq_other p.2)

/-- Almost-everywhere equality between `twoBdryConfigSet n` and `uhpPiSet n`. -/
theorem twoBdryConfigSet_ae_eq (n : ℕ) : twoBdryConfigSet n =ᵐ[volume] uhpPiSet n := by
  rw [ae_eq_set]
  refine ⟨measure_mono_null (fun z ⟨hz, hnot⟩ ↦
    False.elim (hnot (mem_uhpPiSet.mpr (mem_twoBdryConfigSet.mp hz).1)))
    (measure_empty (μ := volume)),
    measure_mono_null (by intro z ⟨hz, hnot⟩ hinj
                          exact hnot (mem_twoBdryConfigSet.mpr ⟨mem_uhpPiSet.mp hz, hinj⟩))
      (volume_not_injective_zero n)⟩

/-- Almost-everywhere equality between `oneBdryConfigSet q n` and `Ioo 0 π ×ˢ uhpPiSet n`. -/
theorem oneBdryConfigSet_ae_eq (q : ℝ) (n : ℕ) :
    oneBdryConfigSet q n =ᵐ[volume] Ioo (0 : ℝ) Real.pi ×ˢ uhpPiSet n := by
  rw [ae_eq_set, Measure.volume_eq_prod]
  refine ⟨measure_mono_null (fun p ⟨hp, hnot⟩ ↦
    let hp' := mem_oneBdryConfigSet.mp hp
    False.elim (hnot ⟨hp'.1, mem_uhpPiSet.mpr hp'.2.1⟩)) (measure_empty (μ := _)), ?_⟩
  have hnull₁ : ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℂ)))
      (⋃ k : Fin n, {p | p.2 k = semicirclePoint q p.1}) = 0 :=
    measure_iUnion_null fun k ↦ volume_prod_snd_eval_eq_fst volume k <| by
      rw [show semicirclePoint q = fun α : ℝ ↦ (q : ℂ) + Complex.exp (Complex.I * α) from
        funext (semicirclePoint_def q)]; fun_prop
  have hnull₂ : ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℂ)))
      (univ ×ˢ {z : Fin n → ℂ | ¬ Function.Injective z}) = 0 := by
    rw [Measure.prod_prod, volume_not_injective_zero, mul_zero]
  refine measure_mono_null (fun p ⟨⟨hp1, hp2⟩, hnot⟩ ↦ ?_) (measure_union_null hnull₁ hnull₂)
  by_contra hnone
  simp only [mem_union, mem_iUnion, mem_prod, mem_univ, true_and, not_or, not_exists,
    mem_ofPred_eq, not_not] at hnone
  exact hnot (mem_oneBdryConfigSet.mpr ⟨hp1, mem_uhpPiSet.mp hp2, hnone.1, hnone.2⟩)

/-- Almost-everywhere equality between `bulkConfigSet x n` and `upperHalfPlaneSet ×ˢ uhpPiSet n`. -/
theorem bulkConfigSet_ae_eq (x : ℂ) (n : ℕ) :
    bulkConfigSet x n =ᵐ[volume] upperHalfPlaneSet ×ˢ uhpPiSet n := by
  rw [ae_eq_set, Measure.volume_eq_prod]
  refine ⟨measure_mono_null (fun p ⟨hp, hnot⟩ ↦
    let hp' := mem_bulkConfigSet.mp hp
    False.elim (hnot ⟨hp'.1, mem_uhpPiSet.mpr hp'.2.1⟩)) (measure_empty (μ := _)), ?_⟩
  have hn1 := measure_prod_fst_eq_zero (volume : Measure (Fin n → ℂ)) (f := fun _ ↦ x)
    measurable_const
  have hn2 : ((volume : Measure ℂ).prod (volume : Measure (Fin n → ℂ)))
      (⋃ k : Fin n, {p | p.2 k = x}) = 0 :=
    measure_iUnion_null fun k ↦ volume_prod_snd_eval_eq_fst volume k measurable_const
  have hn3 : ((volume : Measure ℂ).prod (volume : Measure (Fin n → ℂ)))
      (⋃ k : Fin n, {p | p.2 k = p.1}) = 0 :=
    measure_iUnion_null fun k ↦ volume_prod_snd_eval_eq_fst volume k measurable_id
  have hn4 : ((volume : Measure ℂ).prod (volume : Measure (Fin n → ℂ)))
      (univ ×ˢ {z : Fin n → ℂ | ¬ Function.Injective z}) = 0 := by
    rw [Measure.prod_prod, volume_not_injective_zero, mul_zero]
  refine measure_mono_null (fun p ⟨⟨hp1, hp2⟩, hnot⟩ ↦ ?_)
    (measure_union_null (measure_union_null hn1 hn2) (measure_union_null hn3 hn4))
  by_contra hnone
  simp only [mem_union, mem_iUnion, mem_prod, mem_univ, true_and, not_or, not_exists,
    mem_ofPred_eq, not_not] at hnone
  exact hnot (mem_bulkConfigSet.mpr
    ⟨hp1, mem_uhpPiSet.mp hp2, hnone.1.1, hnone.1.2, hnone.2.1, hnone.2.2⟩)

private lemma restrict_uhpPiSet (n : ℕ) :
    (volume : Measure (Fin n → ℂ)).restrict (uhpPiSet n) =
      Measure.pi fun _ : Fin n ↦ (volume : Measure ℂ).restrict upperHalfPlaneSet := by
  rw [uhpPiSet_def, volume_pi, Measure.restrict_pi_pi]

private lemma integrableOn_uhpPiSet_prod {f : ℂ → ℝ} (hf : IntegrableOn f upperHalfPlaneSet)
    (n : ℕ) : IntegrableOn (fun z : Fin n → ℂ ↦ ∏ i : Fin n, f (z i)) (uhpPiSet n) := by
  rw [IntegrableOn, restrict_uhpPiSet]; exact Integrable.fintype_prod fun _ ↦ hf

private lemma integral_uhpPiSet_prod (f : ℂ → ℝ) (n : ℕ) :
    (∫ z in uhpPiSet n, ∏ i : Fin n, f (z i)) = (∫ w in upperHalfPlaneSet, f w) ^ n := by
  rw [restrict_uhpPiSet]
  simpa using integral_fintype_prod_eq_pow f
    (ι := Fin n) (μ := (volume : Measure ℂ).restrict upperHalfPlaneSet)

/-! ### 2. Uniform `L¹` Bound for Wedge Densities and Global Integrability -/

private def wedgeL1Bound : ℝ :=
  8 * (∫ z in closedBall (0 : ℂ) 2, ‖z‖⁻¹) + 8 * (∫ z in closedBall (0 : ℂ) 3, ‖z‖⁻¹) +
    4 * (∫ z in {z : ℂ | 1 ≤ ‖z‖}, (‖z‖ ^ 3)⁻¹)

private lemma wedgeL1Bound_nonneg : 0 ≤ wedgeL1Bound := by
  have h1 : 0 ≤ ∫ z in closedBall (0 : ℂ) 2, ‖z‖⁻¹ := integral_nonneg fun z ↦ by positivity
  have h2 : 0 ≤ ∫ z in closedBall (0 : ℂ) 3, ‖z‖⁻¹ := integral_nonneg fun z ↦ by positivity
  have h3 : 0 ≤ ∫ z in {z : ℂ | 1 ≤ ‖z‖}, (‖z‖ ^ 3)⁻¹ := integral_nonneg fun z ↦ by positivity
  dsimp only [wedgeL1Bound]; positivity

private lemma norm_conj_sub_ge {w z : ℂ} (hw : 0 ≤ w.im) (hz : 0 ≤ z.im) :
    ‖w - z‖ ≤ ‖starRingEnd ℂ w - z‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.conj_re, Complex.conj_im]
  nlinarith [mul_nonneg hw hz]

private lemma norm_propKernel_le_two_inv {u z : ℂ} (hu : 0 ≤ u.im) (hz : 0 < z.im) (hzu : z ≠ u) :
    ‖propKernel u z‖ ≤ 2 * ‖z - u‖⁻¹ := by
  have hle : ‖z - u‖ ≤ ‖starRingEnd ℂ u - z‖ := by
    rw [norm_sub_rev z u]; exact norm_conj_sub_ge hu hz.le
  rw [propKernel_def]; refine (norm_add_le _ _).trans ?_
  rw [norm_inv, norm_inv, norm_sub_rev u z]
  linarith [inv_anti₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hzu)) hle]

private lemma hasFDerivWithinAt_scale_shift (r : ℝ) (c : ℂ) (s : Set ℂ) (w : ℂ) :
    HasFDerivWithinAt (fun z : ℂ ↦ (r : ℂ) * z + c)
      (r • ContinuousLinearMap.id ℝ ℂ) s w := by
  rw [show (fun z : ℂ ↦ (r : ℂ) * z + c) =
      fun z : ℂ ↦ (r • ContinuousLinearMap.id ℝ ℂ) z + c by ext z; simp [Complex.real_smul]]
  simpa using (((r • ContinuousLinearMap.id ℝ ℂ).hasFDerivAt).add_const c).hasFDerivWithinAt

private lemma injOn_scale_shift {r : ℝ} (hr : 0 < r) (c : ℂ) (s : Set ℂ) :
    InjOn (fun z : ℂ ↦ (r : ℂ) * z + c) s :=
  fun _ _ _ _ h ↦ mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr.ne') (add_right_cancel h)

private lemma abs_det_scale_clm {r : ℝ} (hr : 0 < r) :
    |(r • ContinuousLinearMap.id ℝ ℂ).det| = r ^ 2 := by
  change |LinearMap.det (r • (LinearMap.id : ℂ →ₗ[ℝ] ℂ))| = r ^ 2
  have hfr : Module.finrank ℝ ℂ = 2 := by
    rw [Module.finrank_eq_card_basis Complex.basisOneI, Fintype.card_fin]
  rw [LinearMap.det_smul, hfr, LinearMap.det_id, mul_one, abs_of_pos (pow_pos hr 2)]

private lemma integral_closedBall_inv_norm_sub (c : ℂ) (r : ℝ) :
    (∫ z in closedBall c r, ‖z - c‖⁻¹) = ∫ z in closedBall (0 : ℂ) r, ‖z‖⁻¹ := by
  have himg : (fun z : ℂ ↦ z + c) '' closedBall (0 : ℂ) r = closedBall c r := by
    ext w; simp only [mem_image, mem_closedBall, dist_eq_norm, sub_zero]
    exact ⟨fun ⟨z, hz, hw⟩ ↦ by rw [← hw, add_sub_cancel_right]; exact hz,
      fun hw ↦ ⟨w - c, hw, sub_add_cancel w c⟩⟩
  rw [← himg, (measurePreserving_add_right volume c).setIntegral_image_emb
    (Homeomorph.addRight c).measurableEmbedding]
  simp

private lemma integral_norm_wedgeDensity_near_le {u v : ℂ} (hu : 0 ≤ u.im) (hv : 0 ≤ v.im)
    (huv : u ≠ v) :
    (∫ z in upperHalfPlaneSet ∩ closedBall u (2 * ‖v - u‖), ‖wedgeDensity u v z‖) ≤
      8 * (∫ z in closedBall (0 : ℂ) 2, ‖z‖⁻¹) + 8 * (∫ z in closedBall (0 : ℂ) 3, ‖z‖⁻¹) := by
  set δ : ℝ := ‖v - u‖
  have hδ : 0 < δ := norm_pos_iff.mpr (sub_ne_zero.mpr huv.symm)
  set u₀ : ℂ := ((δ⁻¹ : ℝ) : ℂ) * (v - u)
  have hu₀ : ‖u₀‖ = 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hδ.le)]
    exact inv_mul_cancel₀ hδ.ne'
  let g : ℂ → ℝ := fun z ↦ 4 * ‖z - u‖⁻¹ * ‖z - v‖⁻¹
  have himg : (fun w : ℂ ↦ (δ : ℂ) * w + u) '' closedBall 0 2 = closedBall u (2 * δ) := by
    ext z; simp only [mem_image, mem_closedBall, dist_eq_norm, sub_zero]
    refine ⟨fun ⟨w, hw, hz⟩ ↦ ?_, fun hz ↦ ⟨((δ⁻¹ : ℝ) : ℂ) * (z - u), ?_, ?_⟩⟩
    · rw [← hz, show (δ : ℂ) * w + u - u = (δ : ℂ) * w by ring, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg hδ.le, mul_comm 2 δ]
      exact mul_le_mul_of_nonneg_left hw hδ.le
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hδ.le)]
      exact (inv_mul_le_iff₀ hδ).mpr (by linarith)
    · push_cast; field_simp [Complex.ofReal_ne_zero.mpr hδ.ne']; ring
  have h02_int : IntegrableOn (fun w : ℂ ↦ 8 * ‖w‖⁻¹) (closedBall (0 : ℂ) 2) := by
    simpa only [IntegrableOn, sub_zero] using
      (integrableOn_inv_norm_sub_closedBall (0 : ℂ) 2).const_mul 8
  have hu3_int : IntegrableOn (fun w : ℂ ↦ 8 * ‖w - u₀‖⁻¹) (closedBall u₀ 3) :=
    (integrableOn_inv_norm_sub_closedBall u₀ 3).const_mul 8
  let hDom : ℂ → ℝ := fun w ↦
    (closedBall (0 : ℂ) 2).indicator (fun w ↦ 8 * ‖w‖⁻¹) w +
      (closedBall u₀ 3).indicator (fun w ↦ 8 * ‖w - u₀‖⁻¹) w
  have hi1 := (integrable_indicator_iff measurableSet_closedBall).mpr h02_int
  have hi2 := (integrable_indicator_iff measurableSet_closedBall).mpr hu3_int
  have hhDom_int : IntegrableOn hDom (closedBall (0 : ℂ) 2) := (hi1.add hi2).integrableOn
  have hpull_bound : ∀ w ∈ closedBall (0 : ℂ) 2,
      |(δ • ContinuousLinearMap.id ℝ ℂ).det| • g ((δ : ℂ) * w + u) ≤ hDom w := by
    intro w hw
    rw [mem_closedBall, dist_zero_right] at hw
    rw [abs_det_scale_clm hδ, smul_eq_mul]
    have h2 : (δ : ℂ) * w + u - v = (δ : ℂ) * (w - u₀) := by
      simp only [u₀]; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hδ.ne']; ring
    have hscale : δ ^ 2 * g ((δ : ℂ) * w + u) = 4 * ‖w‖⁻¹ * ‖w - u₀‖⁻¹ := by
      simp only [g, show (δ : ℂ) * w + u - u = (δ : ℂ) * w by ring, h2, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg hδ.le]
      field_simp [hδ.ne']
    rw [hscale]
    by_cases hw_half : ‖w‖ ≤ 1 / 2
    · have hwu : 1 / 2 ≤ ‖w - u₀‖ := by
        have htri := norm_sub_norm_le u₀ w; rw [norm_sub_rev u₀ w, hu₀] at htri; linarith
      have hinv : ‖w - u₀‖⁻¹ ≤ 2 := by simpa using inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hwu
      have hm1 : w ∈ closedBall (0 : ℂ) 2 := by simpa [mem_closedBall] using hw
      have hnn2 := indicator_nonneg (s := closedBall u₀ 3)
        (fun w _ ↦ (by positivity : 0 ≤ 8 * ‖w - u₀‖⁻¹)) w
      dsimp only [hDom]; rw [indicator_of_mem hm1]
      nlinarith [inv_nonneg.mpr (norm_nonneg w)]
    · rw [not_le] at hw_half
      have hm2 : w ∈ closedBall u₀ 3 := by
        rw [mem_closedBall, dist_eq_norm]; exact (norm_sub_le w u₀).trans (by rw [hu₀]; linarith)
      have hinv : ‖w‖⁻¹ ≤ 2 := by simpa using inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hw_half.le
      have hnn1 := indicator_nonneg (s := closedBall (0 : ℂ) 2)
        (fun w _ ↦ (by positivity : 0 ≤ 8 * ‖w‖⁻¹)) w
      dsimp only [hDom]; rw [indicator_of_mem hm2]
      nlinarith [inv_nonneg.mpr (norm_nonneg (w - u₀))]
  have hg_pull_int : IntegrableOn
      (fun w ↦ |(δ • ContinuousLinearMap.id ℝ ℂ).det| • g ((δ : ℂ) * w + u))
      (closedBall (0 : ℂ) 2) := by
    have hm : Measurable fun w : ℂ ↦
        |(δ • ContinuousLinearMap.id ℝ ℂ).det| • g ((δ : ℂ) * w + u) := by
      dsimp only [g]; fun_prop
    refine hhDom_int.mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with w hw
    rw [Real.norm_of_nonneg (smul_nonneg (abs_nonneg _) (by dsimp [g]; positivity))]
    exact hpull_bound w hw
  have hg_int : IntegrableOn g (closedBall u (2 * δ)) := by
    rwa [← himg, integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
      measurableSet_closedBall (fun w _ ↦ hasFDerivWithinAt_scale_shift δ u _ w)
      (injOn_scale_shift hδ u _)]
  have hae_ne : ∀ᵐ z ∂volume.restrict (upperHalfPlaneSet ∩ closedBall u (2 * δ)),
      z ≠ u ∧ z ≠ v := by
    refine ae_restrict_of_ae ?_
    rw [ae_iff]
    have hsub : {z : ℂ | ¬(z ≠ u ∧ z ≠ v)} = {u} ∪ {v} := by
      ext z; simp only [mem_ofPred_eq, mem_union, mem_singleton_iff]; tauto
    rw [hsub, measure_union_null (by simp) (by simp)]
  have hle_g : (∫ z in upperHalfPlaneSet ∩ closedBall u (2 * δ), ‖wedgeDensity u v z‖) ≤
      ∫ z in closedBall u (2 * δ), g z := by
    refine (setIntegral_mono_ae_restrict
      (((integrableOn_wedgeDensity u v hu hv).mono_set inter_subset_left).norm)
      (hg_int.mono_set inter_subset_right) ?_).trans
      (setIntegral_mono_set hg_int (Filter.Eventually.of_forall fun z ↦ by dsimp [g]; positivity)
        (Filter.Eventually.of_forall inter_subset_right))
    filter_upwards [ae_restrict_mem (measurableSet_upperHalfPlaneSet.inter
      measurableSet_closedBall), hae_ne] with z ⟨hzH, _⟩ ⟨hzu, hzv⟩
    rw [wedgeDensity_eq_im_mul_conj, Real.norm_eq_abs]
    calc |(propKernel u z * starRingEnd ℂ (propKernel v z)).im|
        ≤ ‖propKernel u z‖ * ‖propKernel v z‖ := by
          simpa [norm_mul, Complex.norm_conj] using
            Complex.abs_im_le_norm (propKernel u z * starRingEnd ℂ (propKernel v z))
      _ ≤ (2 * ‖z - u‖⁻¹) * (2 * ‖z - v‖⁻¹) :=
          mul_le_mul (norm_propKernel_le_two_inv hu hzH hzu)
            (norm_propKernel_le_two_inv hv hzH hzv) (norm_nonneg _) (by positivity)
      _ = g z := by dsimp [g]; ring
  refine hle_g.trans ?_
  rw [← himg, integral_image_eq_integral_abs_det_fderiv_smul volume measurableSet_closedBall
    (fun w _ ↦ hasFDerivWithinAt_scale_shift δ u _ w) (injOn_scale_shift hδ u _)]
  refine (setIntegral_mono_on hg_pull_int hhDom_int measurableSet_closedBall hpull_bound).trans ?_
  refine (setIntegral_le_integral (hi1.add hi2) (Filter.Eventually.of_forall fun w ↦
    add_nonneg (indicator_nonneg (fun _ _ ↦ by positivity) w)
      (indicator_nonneg (fun _ _ ↦ by positivity) w))).trans_eq ?_
  simp_rw [Pi.add_apply]
  rw [integral_add hi1 hi2, integral_indicator measurableSet_closedBall,
    integral_indicator measurableSet_closedBall, integral_const_mul, integral_const_mul,
    integral_closedBall_inv_norm_sub]

private lemma norm_propKernel_diff_le {u v z : ℂ} (hu : 0 ≤ u.im) (hv : 0 ≤ v.im) (hz : 0 < z.im)
    (hdist : 2 * ‖v - u‖ ≤ ‖z - u‖) (huv : u ≠ v) :
    ‖propKernel v z - propKernel u z‖ ≤ 4 * ‖v - u‖ / ‖z - u‖ ^ 2 := by
  have hδ : 0 < ‖v - u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr huv.symm)
  have hzu_pos : 0 < ‖z - u‖ := by linarith
  have hzv_ge : ‖z - u‖ / 2 ≤ ‖z - v‖ := by
    have htri := norm_add_le (z - v) (v - u); rw [sub_add_sub_cancel] at htri; linarith
  have hzv_pos : 0 < ‖z - v‖ := by linarith
  have h1 : (v - z)⁻¹ - (u - z)⁻¹ = (u - v) / ((v - z) * (u - z)) := by
    have hvz : v - z ≠ 0 := sub_ne_zero.mpr fun h ↦ hzv_pos.ne' (by simp [h])
    have huz : u - z ≠ 0 := sub_ne_zero.mpr fun h ↦ hzu_pos.ne' (by simp [h])
    field_simp; ring
  have h2 : (starRingEnd ℂ v - z)⁻¹ - (starRingEnd ℂ u - z)⁻¹ =
      starRingEnd ℂ (u - v) / ((starRingEnd ℂ v - z) * (starRingEnd ℂ u - z)) := by
    have hcv : starRingEnd ℂ v - z ≠ 0 := fun h ↦ by
      have := norm_conj_sub_ge hv hz.le; rw [h, norm_zero, norm_sub_rev v z] at this; linarith
    have hcu : starRingEnd ℂ u - z ≠ 0 := fun h ↦ by
      have := norm_conj_sub_ge hu hz.le; rw [h, norm_zero, norm_sub_rev u z] at this; linarith
    rw [map_sub]; field_simp; ring
  rw [propKernel_def, propKernel_def,
    show ((v - z)⁻¹ + (starRingEnd ℂ v - z)⁻¹) - ((u - z)⁻¹ + (starRingEnd ℂ u - z)⁻¹) =
      ((v - z)⁻¹ - (u - z)⁻¹) + ((starRingEnd ℂ v - z)⁻¹ - (starRingEnd ℂ u - z)⁻¹) by ring,
    h1, h2]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_div, norm_mul, Complex.norm_conj, norm_sub_rev u v, norm_sub_rev v z,
    norm_sub_rev u z]
  have hb1 : ‖v - u‖ / (‖z - v‖ * ‖z - u‖) ≤ 2 * ‖v - u‖ / ‖z - u‖ ^ 2 :=
    (div_le_div_of_nonneg_left hδ.le (by positivity)
      (mul_le_mul_of_nonneg_right hzv_ge hzu_pos.le)).trans_eq (by ring)
  have hcv : ‖z - u‖ / 2 ≤ ‖starRingEnd ℂ v - z‖ :=
    hzv_ge.trans (by rw [norm_sub_rev z v]; exact norm_conj_sub_ge hv hz.le)
  have hcu : ‖z - u‖ ≤ ‖starRingEnd ℂ u - z‖ := by
    rw [norm_sub_rev z u]; exact norm_conj_sub_ge hu hz.le
  have hb2 : ‖v - u‖ / (‖starRingEnd ℂ v - z‖ * ‖starRingEnd ℂ u - z‖) ≤
      2 * ‖v - u‖ / ‖z - u‖ ^ 2 :=
    (div_le_div_of_nonneg_left hδ.le (by positivity)
      (mul_le_mul hcv hcu hzu_pos.le (by positivity))).trans_eq (by ring)
  exact (add_le_add hb1 hb2).trans_eq (by ring)

private lemma integral_norm_wedgeDensity_far_le {u v : ℂ} (hu : 0 ≤ u.im) (hv : 0 ≤ v.im)
    (huv : u ≠ v) :
    (∫ z in upperHalfPlaneSet ∩ {z : ℂ | 2 * ‖v - u‖ ≤ ‖z - u‖}, ‖wedgeDensity u v z‖) ≤
      4 * (∫ z in {z : ℂ | 1 ≤ ‖z‖}, (‖z‖ ^ 3)⁻¹) := by
  set δ : ℝ := ‖v - u‖
  have hδ : 0 < δ := norm_pos_iff.mpr (sub_ne_zero.mpr huv.symm)
  have h2δ : 0 < 2 * δ := by positivity
  let S : Set ℂ := {z : ℂ | 2 * δ ≤ ‖z - u‖}
  have hS : MeasurableSet S :=
    (isClosed_le continuous_const (continuous_id.sub continuous_const).norm).measurableSet
  have hS1 : MeasurableSet {w : ℂ | 1 ≤ ‖w‖} :=
    (isClosed_le continuous_const continuous_norm).measurableSet
  have himg : (fun w : ℂ ↦ ((2 * δ : ℝ) : ℂ) * w + u) '' {w : ℂ | 1 ≤ ‖w‖} = S := by
    ext z; simp only [S, mem_image, mem_ofPred_eq]
    refine ⟨fun ⟨w, hw, hz⟩ ↦ ?_, fun hz ↦ ⟨(((2 * δ)⁻¹ : ℝ) : ℂ) * (z - u), ?_, ?_⟩⟩
    · rw [← hz, show ((2 * δ : ℝ) : ℂ) * w + u - u = ((2 * δ : ℝ) : ℂ) * w by ring,
        norm_mul, Complex.norm_real, Real.norm_of_nonneg h2δ.le]; nlinarith
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr h2δ.le)]
      exact (one_le_inv_mul₀ h2δ).mpr hz
    · have h2c : ((2 * δ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h2δ.ne'
      rw [Complex.ofReal_inv, ← mul_assoc, mul_inv_cancel₀ h2c, one_mul, sub_add_cancel]
  let g : ℂ → ℝ := fun z ↦ 8 * δ * (‖z - u‖ ^ 3)⁻¹
  have hg_pull_eq : EqOn
      (fun w : ℂ ↦ |((2 * δ) • ContinuousLinearMap.id ℝ ℂ).det| •
        g (((2 * δ : ℝ) : ℂ) * w + u))
      (fun w : ℂ ↦ 4 * (‖w‖ ^ 3)⁻¹) {w : ℂ | 1 ≤ ‖w‖} := fun w _ ↦ by
    dsimp only [g]
    rw [abs_det_scale_clm h2δ, smul_eq_mul,
      show ((2 * δ : ℝ) : ℂ) * w + u - u = ((2 * δ : ℝ) : ℂ) * w by ring,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg h2δ.le]
    field_simp [hδ.ne']; ring
  have hg_int : IntegrableOn g S := by
    rw [← himg, integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hS1
      (fun w _ ↦ hasFDerivWithinAt_scale_shift (2 * δ) u _ w) (injOn_scale_shift h2δ u _)]
    have h4 : IntegrableOn (fun w : ℂ ↦ 4 * (‖w‖ ^ 3)⁻¹) {w : ℂ | 1 ≤ ‖w‖} :=
      (integrableOn_inv_norm_pow_three_compl zero_lt_one).const_mul 4
    exact h4.congr_fun hg_pull_eq.symm hS1
  have hle_g : (∫ z in upperHalfPlaneSet ∩ S, ‖wedgeDensity u v z‖) ≤ ∫ z in S, g z := by
    refine (setIntegral_mono_ae_restrict
      (((integrableOn_wedgeDensity u v hu hv).mono_set inter_subset_left).norm)
      (hg_int.mono_set inter_subset_right) ?_).trans
      (setIntegral_mono_set hg_int (Filter.Eventually.of_forall fun z ↦ by dsimp [g]; positivity)
        (Filter.Eventually.of_forall inter_subset_right))
    filter_upwards [ae_restrict_mem (measurableSet_upperHalfPlaneSet.inter hS)] with z ⟨hzH, hzS⟩
    have hzu : z ≠ u := fun h ↦ by simp [S, h] at hzS; linarith
    have him_diff : wedgeDensity u v z =
        (propKernel u z * starRingEnd ℂ (propKernel v z - propKernel u z)).im := by
      have hself_im : (propKernel u z * starRingEnd ℂ (propKernel u z)).im = 0 := by
        rw [Complex.mul_conj', ← Complex.ofReal_pow]; exact Complex.ofReal_im _
      rw [wedgeDensity_eq_im_mul_conj, map_sub, mul_sub, Complex.sub_im, hself_im, sub_zero]
    rw [him_diff, Real.norm_eq_abs]
    calc |(propKernel u z * starRingEnd ℂ (propKernel v z - propKernel u z)).im|
        ≤ ‖propKernel u z‖ * ‖propKernel v z - propKernel u z‖ := by
          have hc := Complex.abs_im_le_norm
            (propKernel u z * starRingEnd ℂ (propKernel v z - propKernel u z))
          rwa [norm_mul, Complex.norm_conj] at hc
      _ ≤ (2 * ‖z - u‖⁻¹) * (4 * δ / ‖z - u‖ ^ 2) :=
          mul_le_mul (norm_propKernel_le_two_inv hu hzH hzu)
            (norm_propKernel_diff_le hu hv hzH hzS huv) (norm_nonneg _) (by positivity)
      _ = g z := by dsimp [g]; ring
  refine hle_g.trans ?_
  rw [← himg, integral_image_eq_integral_abs_det_fderiv_smul volume hS1
    (fun w _ ↦ hasFDerivWithinAt_scale_shift (2 * δ) u _ w) (injOn_scale_shift h2δ u _),
    setIntegral_congr_fun hS1 hg_pull_eq, integral_const_mul]

private lemma integral_norm_wedgeDensity_le {u v : ℂ} (hu : 0 ≤ u.im) (hv : 0 ≤ v.im) :
    (∫ z in upperHalfPlaneSet, ‖wedgeDensity u v z‖) ≤ wedgeL1Bound := by
  by_cases huv : u = v
  · subst huv; simp [wedgeDensity_self, wedgeL1Bound_nonneg]
  · set A : Set ℂ := upperHalfPlaneSet ∩ closedBall u (2 * ‖v - u‖)
    set B₀ : Set ℂ := upperHalfPlaneSet ∩ {z : ℂ | 2 * ‖v - u‖ < ‖z - u‖}
    set B : Set ℂ := upperHalfPlaneSet ∩ {z : ℂ | 2 * ‖v - u‖ ≤ ‖z - u‖}
    have hB₀_meas : MeasurableSet B₀ := measurableSet_upperHalfPlaneSet.inter
      (isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).measurableSet
    have hdisj : Disjoint A B₀ := disjoint_left.mpr fun z ⟨_, hzA⟩ ⟨_, hzB⟩ ↦ by
      rw [mem_closedBall, dist_eq_norm] at hzA; exact not_lt_of_ge hzA hzB
    have hunion_eq : A ∪ B₀ = upperHalfPlaneSet := by
      ext z; simp only [A, B₀, mem_union, mem_inter_iff, mem_closedBall, dist_eq_norm,
        mem_ofPred_eq]
      exact ⟨fun h ↦ h.elim (·.1) (·.1), fun hz ↦
        (le_or_gt ‖z - u‖ (2 * ‖v - u‖)).imp (⟨hz, ·⟩) (⟨hz, ·⟩)⟩
    have hintA : IntegrableOn (fun z ↦ ‖wedgeDensity u v z‖) A :=
      ((integrableOn_wedgeDensity u v hu hv).mono_set inter_subset_left).norm
    have hintB₀ : IntegrableOn (fun z ↦ ‖wedgeDensity u v z‖) B₀ :=
      ((integrableOn_wedgeDensity u v hu hv).mono_set inter_subset_left).norm
    have hintB : IntegrableOn (fun z ↦ ‖wedgeDensity u v z‖) B :=
      ((integrableOn_wedgeDensity u v hu hv).mono_set inter_subset_left).norm
    have hsplit : (∫ z in upperHalfPlaneSet, ‖wedgeDensity u v z‖) ≤
        (∫ z in A, ‖wedgeDensity u v z‖) + (∫ z in B, ‖wedgeDensity u v z‖) := by
      rw [← hunion_eq, setIntegral_union hdisj hB₀_meas hintA hintB₀]
      have hsub : B₀ ⊆ B := fun z hz ↦ ⟨hz.1, show 2 * ‖v - u‖ ≤ ‖z - u‖ from le_of_lt hz.2⟩
      exact add_le_add le_rfl (setIntegral_mono_set hintB
        (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) (Filter.Eventually.of_forall hsub))
    have hnear := integral_norm_wedgeDensity_near_le hu hv huv
    have hfar := integral_norm_wedgeDensity_far_le hu hv huv
    dsimp only [wedgeL1Bound, A, B] at hsplit hnear hfar ⊢
    linarith

private lemma integral_uhpPiSet_norm_wedge_le {u v : ℂ} (hu : 0 ≤ u.im) (hv : 0 ≤ v.im) (n : ℕ) :
    (∫ z in uhpPiSet n, ‖∏ i : Fin n, wedgeDensity u v (z i)‖) ≤ wedgeL1Bound ^ n := by
  have hnorm : ∀ z : Fin n → ℂ,
      ‖∏ i : Fin n, wedgeDensity u v (z i)‖ = ∏ i : Fin n, ‖wedgeDensity u v (z i)‖ :=
    fun _ ↦ by simp [Real.norm_eq_abs]
  simp_rw [hnorm]; rw [integral_uhpPiSet_prod (fun w ↦ ‖wedgeDensity u v w‖) n]
  exact pow_le_pow_left₀ (integral_nonneg fun _ ↦ norm_nonneg _)
    (integral_norm_wedgeDensity_le hu hv) n

private lemma measurable_wedgeDensity_uncurry :
    Measurable fun p : ℂ × ℂ × ℂ ↦ wedgeDensity p.1 p.2.1 p.2.2 := by
  rw [show (fun p : ℂ × ℂ × ℂ ↦ wedgeDensity p.1 p.2.1 p.2.2) = fun p : ℂ × ℂ × ℂ ↦
      (((p.1 - p.2.2)⁻¹ + (starRingEnd ℂ p.1 - p.2.2)⁻¹) *
        starRingEnd ℂ ((p.2.1 - p.2.2)⁻¹ + (starRingEnd ℂ p.2.1 - p.2.2)⁻¹)).im from
    funext fun p ↦ by rw [wedgeDensity_eq_im_mul_conj, propKernel_def, propKernel_def]]
  fun_prop

private lemma measurable_wheelDensity_right (x : ℂ) : Measurable (wheelDensity x) := by
  rw [show wheelDensity x = fun y : ℂ ↦
      (-(y.im - x.im) / ‖y - x‖ ^ 2 + (y.im + x.im) / ‖y - starRingEnd ℂ x‖ ^ 2) *
        (-((x - y)⁻¹ + (starRingEnd ℂ x - y)⁻¹).re) -
      ((y.re - x.re) / ‖y - x‖ ^ 2 - (y.re - x.re) / ‖y - starRingEnd ℂ x‖ ^ 2) *
        (-((x - y)⁻¹ + (starRingEnd ℂ x - y)⁻¹).im) from funext fun y ↦ by
    rw [wheelDensity_def, dHarmonicAngleRightRe_def, dHarmonicAngleRightIm_def,
      dHarmonicAngleLeftIm_def, dHarmonicAngleLeftRe_def, propKernel_def]]
  fun_prop

private lemma affine_uhp_image_real {a : ℝ} (ha : 0 < a) (b : ℝ) :
    (fun z : ℂ ↦ (a : ℂ) * z + b) '' upperHalfPlaneSet = upperHalfPlaneSet := by
  ext w; constructor
  · rintro ⟨z, hz, rfl⟩; change 0 < z.im at hz; simpa using mul_pos ha hz
  · intro hw; change 0 < w.im at hw
    refine ⟨((a⁻¹ : ℝ) : ℂ) * (w - b), ?_, ?_⟩
    · change 0 < (((a⁻¹ : ℝ) : ℂ) * (w - b)).im; simpa using mul_pos (inv_pos.mpr ha) hw
    · push_cast; field_simp [Complex.ofReal_ne_zero.mpr ha.ne']; ring

private lemma integral_wedgeDensity_affine {a b : ℝ} (ha : 0 < a) (u v : ℂ) :
    (∫ z in upperHalfPlaneSet, wedgeDensity ((a : ℂ) * u + b) ((a : ℂ) * v + b) z) =
      ∫ z in upperHalfPlaneSet, wedgeDensity u v z := by
  conv_lhs => rw [← affine_uhp_image_real ha b]
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume measurableSet_upperHalfPlaneSet
    (fun z _ ↦ hasFDerivWithinAt_scale_shift a b _ z) (injOn_scale_shift ha b _)]
  refine setIntegral_congr_fun measurableSet_upperHalfPlaneSet fun z _ ↦ ?_
  rw [abs_det_scale_clm ha, smul_eq_mul, wedgeDensity_affine ha u v z]
  have ha0 : a ≠ 0 := ha.ne'
  field_simp

/-! ### 3. Case 1: No-Boundary Wheel-with-Wedges Weights `w_{\Gamma_n}` -/

/-- Integrand of the Kontsevich weight `w_{\Gamma_n}` on `C_{n+2,0}` with first `R`-vertex
fixed at `x`. -/
def gammaIntegrand (x : ℂ) (n : ℕ) (p : ℂ × (Fin n → ℂ)) : ℝ :=
  (1 / (2 * Real.pi) ^ (2 * n + 2)) * wheelDensity x p.1 * ∏ i : Fin n, wedgeDensity x p.1 (p.2 i)

theorem gammaIntegrand_def (x : ℂ) (n : ℕ) :
    gammaIntegrand x n = fun p ↦ (1 / (2 * Real.pi) ^ (2 * n + 2)) * wheelDensity x p.1 *
      ∏ i : Fin n, wedgeDensity x p.1 (p.2 i) := by rfl

@[simp] theorem gammaIntegrand_apply (x : ℂ) (n : ℕ) (p : ℂ × (Fin n → ℂ)) :
    gammaIntegrand x n p = (1 / (2 * Real.pi) ^ (2 * n + 2)) * wheelDensity x p.1 *
      ∏ i : Fin n, wedgeDensity x p.1 (p.2 i) := by rfl

/-- Kontsevich weight integral `w_{\Gamma_n}` at gauge choice `x ∈ ℍ` over the punctured
configuration space `bulkConfigSet x n`. -/
def gammaWeightAt (x : ℂ) (n : ℕ) : ℝ := ∫ p in bulkConfigSet x n, gammaIntegrand x n p

theorem gammaWeightAt_def (x : ℂ) (n : ℕ) :
    gammaWeightAt x n = ∫ p in bulkConfigSet x n, gammaIntegrand x n p := by rfl

/-- Canonical Kontsevich weight `w_{\Gamma_n}` evaluated at `x = Complex.I`. -/
def gammaWeight (n : ℕ) : ℝ := gammaWeightAt Complex.I n

theorem gammaWeight_def (n : ℕ) : gammaWeight n = gammaWeightAt Complex.I n := by rfl

/-- Global Bochner integrability of `gammaIntegrand x n` on `upperHalfPlaneSet ×ˢ uhpPiSet n`
for every `x ∈ ℍ`. -/
theorem integrableOn_gammaIntegrand_prod {x : ℂ} (hx : 0 < x.im) (n : ℕ) :
    IntegrableOn (gammaIntegrand x n) (upperHalfPlaneSet ×ˢ uhpPiSet n) := by
  let c : ℝ := 1 / (2 * Real.pi) ^ (2 * n + 2)
  have hm : Measurable (gammaIntegrand x n) := by
    rw [gammaIntegrand_def]
    refine (measurable_const.mul ((measurable_wheelDensity_right x).comp measurable_fst)).mul ?_
    refine Finset.measurable_prod _ fun i _ ↦ measurable_wedgeDensity_uncurry.comp
      (measurable_const.prodMk
        (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)))
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict,
    integrable_prod_iff hm.aestronglyMeasurable]
  have hwheel : IntegrableOn (wheelDensity x) upperHalfPlaneSet := by
    simpa using integrableOn_wheelPowerDensity hx 1 1
  refine ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_upperHalfPlaneSet] with y hy
    change IntegrableOn (fun z : Fin n → ℂ ↦ gammaIntegrand x n (y, z)) (uhpPiSet n)
    simp_rw [gammaIntegrand_apply]
    exact (integrableOn_uhpPiSet_prod (integrableOn_wedgeDensity x y hx.le hy.le) n).const_mul _
  · have hdom : Integrable (fun y : ℂ ↦ ‖c‖ * wedgeL1Bound ^ n * ‖wheelDensity x y‖)
        (volume.restrict upperHalfPlaneSet) := hwheel.norm.const_mul (‖c‖ * wedgeL1Bound ^ n)
    have hinner_meas : AEStronglyMeasurable
        (fun y : ℂ ↦ ∫ z in uhpPiSet n, ‖gammaIntegrand x n (y, z)‖)
        (volume.restrict upperHalfPlaneSet) :=
      (hm.norm.aestronglyMeasurable (μ := (volume.restrict upperHalfPlaneSet).prod
        (volume.restrict (uhpPiSet n)))).integral_prod_right'
    refine hdom.mono' hinner_meas ?_
    filter_upwards [ae_restrict_mem measurableSet_upperHalfPlaneSet] with y hy
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    have hpull : (∫ z in uhpPiSet n, ‖gammaIntegrand x n (y, z)‖) =
        (‖c‖ * ‖wheelDensity x y‖) * ∫ z in uhpPiSet n, ‖∏ i : Fin n, wedgeDensity x y (z i)‖ := by
      simp_rw [gammaIntegrand_apply, norm_mul]
      rw [integral_const_mul]
    rw [hpull]
    calc (‖c‖ * ‖wheelDensity x y‖) * ∫ z in uhpPiSet n, ‖∏ i : Fin n, wedgeDensity x y (z i)‖
        ≤ (‖c‖ * ‖wheelDensity x y‖) * wedgeL1Bound ^ n :=
          mul_le_mul_of_nonneg_left (integral_uhpPiSet_norm_wedge_le hx.le hy.le n) (by positivity)
      _ = ‖c‖ * wedgeL1Bound ^ n * ‖wheelDensity x y‖ := by ring

/-- Global Bochner integrability (convergence) of `gammaIntegrand x n` over the non-compactified
configuration space `bulkConfigSet x n`. -/
theorem integrableOn_gammaIntegrand {x : ℂ} (hx : 0 < x.im) (n : ℕ) :
    IntegrableOn (gammaIntegrand x n) (bulkConfigSet x n) :=
  (integrableOn_gammaIntegrand_prod hx n).congr_set_ae (bulkConfigSet_ae_eq x n)

/-- Null-set removal identifying `gammaWeightAt x n` with the product integral over
`upperHalfPlaneSet ×ˢ uhpPiSet n`. -/
theorem gammaWeightAt_eq_prod_integral (x : ℂ) (n : ℕ) :
    gammaWeightAt x n = ∫ p in upperHalfPlaneSet ×ˢ uhpPiSet n, gammaIntegrand x n p := by
  rw [gammaWeightAt_def]; exact setIntegral_congr_set (bulkConfigSet_ae_eq x n)

private lemma gammaWeightAt_eq_iterated {x : ℂ} (hx : 0 < x.im) (n : ℕ) :
    gammaWeightAt x n = (1 / (2 * Real.pi) ^ (2 * n + 2)) *
      ∫ y in upperHalfPlaneSet,
        wheelDensity x y * (∫ z in upperHalfPlaneSet, wedgeDensity x y z) ^ n := by
  have hint := integrableOn_gammaIntegrand_prod hx n
  rw [gammaWeightAt_eq_prod_integral, Measure.volume_eq_prod,
    setIntegral_prod _ (by rwa [← Measure.volume_eq_prod])]
  have hinner : ∀ y : ℂ, (∫ z in uhpPiSet n, gammaIntegrand x n (y, z)) =
      (1 / (2 * Real.pi) ^ (2 * n + 2)) *
        (wheelDensity x y * (∫ w in upperHalfPlaneSet, wedgeDensity x y w) ^ n) := fun y ↦ by
    simp_rw [gammaIntegrand_apply]; rw [integral_const_mul, integral_uhpPiSet_prod, mul_assoc]
  simp_rw [hinner]; rw [integral_const_mul]

/-- `G^(1)`-gauge independence of `gammaWeightAt x n` for all `x ∈ ℍ`. -/
theorem gammaWeightAt_eq_of_im_pos {x : ℂ} (hx : 0 < x.im) (n : ℕ) :
    gammaWeightAt x n = gammaWeight n := by
  rw [gammaWeightAt_eq_iterated hx, gammaWeight_def,
    gammaWeightAt_eq_iterated (by simp : 0 < Complex.I.im)]
  congr 1
  let W : ℂ → ℝ := fun y ↦ wheelDensity x y * (∫ z in upperHalfPlaneSet, wedgeDensity x y z) ^ n
  change (∫ y in upperHalfPlaneSet, W y) = _
  conv_lhs => rw [← affine_uhp_image_real hx x.re]
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume measurableSet_upperHalfPlaneSet
      (fun z _ ↦ hasFDerivWithinAt_scale_shift x.im x.re _ z) (injOn_scale_shift hx x.re _)]
  refine setIntegral_congr_fun measurableSet_upperHalfPlaneSet fun y _ ↦ ?_
  dsimp only [W]
  have hx_eq : (x.im : ℂ) * Complex.I + (x.re : ℂ) = x := by
    rw [add_comm]; exact Complex.re_add_im x
  have hw : wheelDensity x ((x.im : ℂ) * y + x.re) = x.im⁻¹ ^ 2 * wheelDensity Complex.I y := by
    have h := wheelDensity_affine (b := x.re) hx Complex.I y; rwa [hx_eq] at h
  have hwedge : (∫ z in upperHalfPlaneSet, wedgeDensity x ((x.im : ℂ) * y + x.re) z) =
      ∫ z in upperHalfPlaneSet, wedgeDensity Complex.I y z := by
    have h := integral_wedgeDensity_affine (b := x.re) hx Complex.I y; rwa [hx_eq] at h
  rw [abs_det_scale_clm hx, smul_eq_mul, hw, hwedge]
  have ha0 : x.im ≠ 0 := hx.ne'
  field_simp

/-- Fubini reduction of `gammaWeight n` by integrating out the `n` wedge vertices
`z_1, ..., z_n`. -/
theorem gammaWeight_eq_wheel_integral (n : ℕ) :
    gammaWeight n = (1 / (2 * Real.pi) ^ (n + 2)) *
      ∫ y in upperHalfPlaneSet,
        (harmonicAngle Complex.I y - harmonicAngle y Complex.I +
          reSign Complex.I y * Real.pi) ^ n * wheelDensity Complex.I y := by
  rw [gammaWeight_def, gammaWeightAt_eq_iterated (by simp : 0 < Complex.I.im)]
  have hae : ∀ᵐ y ∂volume.restrict upperHalfPlaneSet, Complex.I.re ≠ y.re :=
    ae_restrict_of_ae <| by
      rw [ae_iff]; exact measure_mono_null (fun y hy ↦ by simpa [eq_comm] using hy)
        (Complex.volume_setOf_re_eq 0)
  have hcongr : (∫ y in upperHalfPlaneSet,
        wheelDensity Complex.I y * (∫ z in upperHalfPlaneSet, wedgeDensity Complex.I y z) ^ n) =
      (2 * Real.pi) ^ n * ∫ y in upperHalfPlaneSet,
        (harmonicAngle Complex.I y - harmonicAngle y Complex.I +
          reSign Complex.I y * Real.pi) ^ n * wheelDensity Complex.I y := by
    rw [← integral_const_mul]; refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_upperHalfPlaneSet, hae] with y hy hy_re
    rw [integral_wedgeDensity_bulk (by simp) hy hy_re, mul_pow]; ring
  rw [hcongr, ← mul_assoc, show 2 * n + 2 = n + (n + 2) by omega, pow_add]
  have h2pi : (2 * Real.pi) ^ n ≠ 0 := pow_ne_zero n Real.two_pi_pos.ne'
  field_simp

private lemma trinomial_expand (a b c : ℝ) (n : ℕ) :
    (c - b + a) ^ n = ∑ k ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (n - k + 1),
      (n.choose k : ℝ) * ((n - k).choose l : ℝ) * (-1 : ℝ) ^ l *
        a ^ k * b ^ l * c ^ (n - k - l) := by
  rw [show c - b + a = a + ((-b) + c) by ring, add_pow a ((-b) + c) n]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [add_pow (-b) c (n - k), Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [show (-b) ^ l = (-1 : ℝ) ^ l * b ^ l by rw [← mul_pow, neg_one_mul]]; ring

private lemma wheel_step_integral (k : ℕ) {m r : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r) :
    (∫ y in upperHalfPlaneSet, reSign Complex.I y ^ k *
      ((m : ℝ) * (r : ℝ) * harmonicAngle Complex.I y ^ (m - 1) *
        harmonicAngle y Complex.I ^ (r - 1) * wheelDensity Complex.I y)) =
      (if Even k then step2Coeff m r else step3Coeff m r) * Real.pi ^ (m + r) := by
  have hae : ∀ᵐ y ∂volume.restrict upperHalfPlaneSet, Complex.I.re ≠ y.re :=
    ae_restrict_of_ae <| by
      rw [ae_iff]; exact measure_mono_null (fun y hy ↦ by simpa [eq_comm] using hy)
        (Complex.volume_setOf_re_eq 0)
  split_ifs with hev
  · obtain ⟨q, hq⟩ := hev
    have hc : (∫ y in upperHalfPlaneSet, reSign Complex.I y ^ k *
          ((m : ℝ) * (r : ℝ) * harmonicAngle Complex.I y ^ (m - 1) *
            harmonicAngle y Complex.I ^ (r - 1) * wheelDensity Complex.I y)) =
        ∫ y in upperHalfPlaneSet, (m : ℝ) * (r : ℝ) * harmonicAngle Complex.I y ^ (m - 1) *
          harmonicAngle y Complex.I ^ (r - 1) * wheelDensity Complex.I y := by
      refine integral_congr_ae ?_; filter_upwards [hae] with y hy
      rw [hq, ← two_mul, pow_mul, reSign_sq hy, one_pow, one_mul]
    rw [hc, integral_wheelPowerDensity (by simp) hm hr, ← step2Coeff_def]
  · obtain ⟨q, hq⟩ := Nat.not_even_iff_odd.mp hev
    have hc : (∫ y in upperHalfPlaneSet, reSign Complex.I y ^ k *
          ((m : ℝ) * (r : ℝ) * harmonicAngle Complex.I y ^ (m - 1) *
            harmonicAngle y Complex.I ^ (r - 1) * wheelDensity Complex.I y)) =
        ∫ y in upperHalfPlaneSet, reSign Complex.I y *
          ((m : ℝ) * (r : ℝ) * harmonicAngle Complex.I y ^ (m - 1) *
            harmonicAngle y Complex.I ^ (r - 1) * wheelDensity Complex.I y) := by
      refine integral_congr_ae ?_; filter_upwards [hae] with y hy
      rw [hq, pow_add, pow_mul, reSign_sq hy, one_pow, one_mul, pow_one]
    rw [hc, integral_reSign_wheelPowerDensity (by simp) hm hr, ← step3Coeff_def]

/-- Trinomial expansion and Step 2 / Step 3 wheel-integral evaluation of `gammaWeight n`. -/
theorem gammaWeight_eq_sum_stepCoeff (n : ℕ) :
    gammaWeight n = (1 / (2 : ℝ) ^ (n + 2)) *
      ∑ k ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (n - k + 1),
        (n.choose k : ℝ) * ((n - k).choose l : ℝ) *
          ((-1 : ℝ) ^ l / (((n - k - l + 1 : ℕ) : ℝ) * ((l + 1 : ℕ) : ℝ))) *
          (if Even k then step2Coeff (n - k - l + 1) (l + 1)
            else step3Coeff (n - k - l + 1) (l + 1)) := by
  rw [gammaWeight_eq_wheel_integral]
  let term : ℕ → ℕ → ℂ → ℝ := fun k l y ↦
    (n.choose k : ℝ) * ((n - k).choose l : ℝ) * (-1 : ℝ) ^ l * Real.pi ^ k /
      (((n - k - l + 1 : ℕ) : ℝ) * ((l + 1 : ℕ) : ℝ)) *
      (reSign Complex.I y ^ k * ((((n - k - l + 1 : ℕ) : ℝ) * ((l + 1 : ℕ) : ℝ) *
        harmonicAngle Complex.I y ^ (n - k - l) *
        harmonicAngle y Complex.I ^ l * wheelDensity Complex.I y)))
  have hpoint : ∀ y : ℂ,
      (harmonicAngle Complex.I y - harmonicAngle y Complex.I + reSign Complex.I y * Real.pi) ^ n *
        wheelDensity Complex.I y =
      ∑ k ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (n - k + 1), term k l y := fun y ↦ by
    rw [trinomial_expand, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hm0 : ((n - k - l + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hr0 : ((l + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    dsimp only [term]; rw [mul_pow (reSign Complex.I y) Real.pi k]; field_simp [hm0, hr0]
  have hint_kl : ∀ k l : ℕ, IntegrableOn (term k l) upperHalfPlaneSet := fun k l ↦ by
    simpa only [IntegrableOn, term, Nat.add_sub_cancel] using
      (integrableOn_reSign_pow_wheelPowerDensity (x := Complex.I) (by simp)
        k (n - k - l + 1) (l + 1)).const_mul
        ((n.choose k : ℝ) * ((n - k).choose l : ℝ) * (-1 : ℝ) ^ l * Real.pi ^ k /
          (((n - k - l + 1 : ℕ) : ℝ) * ((l + 1 : ℕ) : ℝ)))
  simp_rw [hpoint]
  rw [integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦ hint_kl k l,
    show (1 / (2 * Real.pi) ^ (n + 2)) =
      (1 / (2 : ℝ) ^ (n + 2)) * (1 / Real.pi ^ (n + 2)) by rw [mul_pow]; ring,
    mul_assoc, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [integral_finsetSum _ fun l _ ↦ hint_kl k l, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hln : l ≤ n - k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  dsimp only [term]; rw [integral_const_mul]
  have hstep := wheel_step_integral k (Nat.le_add_left 1 (n - k - l)) (Nat.le_add_left 1 l)
  rw [Nat.add_sub_cancel, Nat.add_sub_cancel] at hstep
  have hexp_pi : Real.pi ^ k * Real.pi ^ (n - k - l + 1 + (l + 1)) = Real.pi ^ (n + 2) := by
    rw [← pow_add]; congr 1; omega
  rw [hstep, show (1 / Real.pi ^ (n + 2)) *
      ((n.choose k : ℝ) * ((n - k).choose l : ℝ) * (-1 : ℝ) ^ l * Real.pi ^ k /
        (((n - k - l + 1 : ℕ) : ℝ) * ((l + 1 : ℕ) : ℝ)) *
        ((if Even k then step2Coeff (n - k - l + 1) (l + 1)
          else step3Coeff (n - k - l + 1) (l + 1)) *
          Real.pi ^ (n - k - l + 1 + (l + 1)))) =
      (n.choose k : ℝ) * ((n - k).choose l : ℝ) *
        ((-1 : ℝ) ^ l / (((n - k - l + 1 : ℕ) : ℝ) * ((l + 1 : ℕ) : ℝ))) *
        (if Even k then step2Coeff (n - k - l + 1) (l + 1)
          else step3Coeff (n - k - l + 1) (l + 1)) *
        ((Real.pi ^ k * Real.pi ^ (n - k - l + 1 + (l + 1))) / Real.pi ^ (n + 2)) by ring,
    hexp_pi, div_self (pow_ne_zero _ Real.pi_ne_zero), mul_one]

/-- Hypergeometric formula for `gammaWeight n` (`_2 F_1` representation for all `n : ℕ`). -/
theorem gammaWeight_eq_hypergeom (n : ℕ) : gammaWeight n = gammaWeightHypergeom n := by
  rw [gammaWeight_eq_sum_stepCoeff, gammaWeightHypergeom_eq_sum_stepCoeff]

private lemma sum_step3Coeff_odd_eq_zero {m : ℕ} (hm : Odd m) :
    ∑ l ∈ Finset.range (m + 1),
      (m.choose l : ℝ) * ((-1 : ℝ) ^ l / (((m - l + 1 : ℕ) : ℝ) * ((l + 1 : ℕ) : ℝ))) *
        step3Coeff (m - l + 1) (l + 1) = 0 := by
  set S : ℕ → ℝ := fun l ↦
    (m.choose l : ℝ) * ((-1 : ℝ) ^ l / (((m - l + 1 : ℕ) : ℝ) * ((l + 1 : ℕ) : ℝ))) *
      step3Coeff (m - l + 1) (l + 1)
  have hrefl := Finset.sum_range_reflect S (m + 1)
  simp only [Nat.add_sub_cancel] at hrefl
  have hneg : ∑ l ∈ Finset.range (m + 1), S (m - l) = -∑ l ∈ Finset.range (m + 1), S l := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hlm : l ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    have hsign : (-1 : ℝ) ^ (m - l) = -(-1 : ℝ) ^ l := by
      apply mul_right_cancel₀ (pow_ne_zero l (by norm_num : (-1 : ℝ) ≠ 0))
      rw [← pow_add, Nat.sub_add_cancel hlm, hm.neg_one_pow, neg_mul, ← mul_pow,
        neg_one_mul, neg_neg, one_pow]
    dsimp only [S]
    rw [Nat.sub_sub_self hlm, Nat.choose_symm hlm, hsign,
      step3Coeff_swap (l + 1) (m - l + 1) (Nat.le_add_left 1 _) (Nat.le_add_left 1 _)]; ring
  linarith

private lemma sum_step2Coeff_even_eq_mid {q : ℕ} :
    ∑ l ∈ Finset.range (2 * q + 1), ((2 * q).choose l : ℝ) *
        ((-1 : ℝ) ^ l / (((2 * q - l + 1 : ℕ) : ℝ) * ((l + 1 : ℕ) : ℝ))) *
        step2Coeff (2 * q - l + 1) (l + 1) =
      ((2 * q).choose q : ℝ) * ((-1 : ℝ) ^ q / (((q + 1 : ℕ) : ℝ) ^ 2)) *
        step2Coeff (q + 1) (q + 1) := by
  set S : ℕ → ℝ := fun l ↦ ((2 * q).choose l : ℝ) *
    ((-1 : ℝ) ^ l / (((2 * q - l + 1 : ℕ) : ℝ) * ((l + 1 : ℕ) : ℝ))) *
    step2Coeff (2 * q - l + 1) (l + 1)
  have hanti : ∀ l ≤ 2 * q, S (2 * q - l) = -S l := fun l hl ↦ by
    have hsign : (-1 : ℝ) ^ (2 * q - l) = (-1 : ℝ) ^ l := by
      apply mul_right_cancel₀ (pow_ne_zero l (by norm_num : (-1 : ℝ) ≠ 0))
      rw [← pow_add, Nat.sub_add_cancel hl, pow_mul, neg_one_sq, one_pow,
        ← mul_pow, neg_one_mul, neg_neg, one_pow]
    dsimp only [S]
    rw [Nat.sub_sub_self hl, Nat.choose_symm hl, hsign,
      step2Coeff_swap (l + 1) (2 * q - l + 1) (Nat.le_add_left 1 _) (Nat.le_add_left 1 _)]; ring
  have hsplit : Finset.range (2 * q + 1) =
      Finset.range q ∪ ({q} ∪ Finset.Ico (q + 1) (2 * q + 1)) := by
    ext l; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton, Finset.mem_Ico]
    omega
  have hd1 : Disjoint (Finset.range q) ({q} ∪ Finset.Ico (q + 1) (2 * q + 1)) := by
    rw [Finset.disjoint_left]; intro l hl1 hl2
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton, Finset.mem_Ico] at hl1 hl2
    omega
  have hd2 : Disjoint ({q} : Finset ℕ) (Finset.Ico (q + 1) (2 * q + 1)) := by simp [Finset.mem_Ico]
  have hbij : ∑ l ∈ Finset.Ico (q + 1) (2 * q + 1), S l = -∑ l ∈ Finset.range q, S l := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun l _ ↦ 2 * q - l)
      (fun l hl ↦ by simp only [Finset.mem_Ico, Finset.mem_range] at hl ⊢; omega)
      (fun l₁ hl₁ l₂ hl₂ h ↦ by simp only [Finset.mem_Ico] at hl₁ hl₂; omega)
      (fun j hj ↦ ⟨2 * q - j, by simp only [Finset.mem_range, Finset.mem_Ico] at hj ⊢; omega,
        by simp only [Finset.mem_range] at hj; omega⟩)
      (fun l hl ↦ ?_)
    simp only [Finset.mem_Ico] at hl
    have ha := hanti (2 * q - l) (by omega); rwa [show 2 * q - (2 * q - l) = l by omega] at ha
  rw [hsplit, Finset.sum_union hd1, Finset.sum_union hd2, Finset.sum_singleton, hbij]
  have hq_eq : S q = ((2 * q).choose q : ℝ) * ((-1 : ℝ) ^ q / (((q + 1 : ℕ) : ℝ) ^ 2)) *
      step2Coeff (q + 1) (q + 1) := by dsimp only [S]; rw [show 2 * q - q = q by omega, sq]
  linarith

/-- Even-`n` cancellation formula reducing `gammaWeight n` to the midpoint diagonal wheel integrals
for even `k`. -/
theorem gammaWeight_even_sum {n : ℕ} (hn : Even n) {x : ℂ} (hx : 0 < x.im) :
    gammaWeight n = (1 / (2 : ℝ) ^ (n + 2)) *
      ∑ k ∈ (Finset.range (n + 1)).filter Even,
        (n.choose k : ℝ) * ((n - k).choose ((n - k) / 2) : ℝ) *
          ((-1 : ℝ) ^ ((n - k) / 2) /
            (Real.pi ^ (n - k + 2) * (((n - k) / 2 + 1 : ℕ) : ℝ) ^ 2)) *
          ∫ y in upperHalfPlaneSet,
            (((n - k) / 2 + 1 : ℕ) : ℝ) * (((n - k) / 2 + 1 : ℕ) : ℝ) *
              harmonicAngle x y ^ ((n - k) / 2) *
              harmonicAngle y x ^ ((n - k) / 2) * wheelDensity x y := by
  rw [gammaWeight_eq_sum_stepCoeff]; congr 1
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (n + 1)) Even]
  have hodd_zero : ∑ k ∈ (Finset.range (n + 1)).filter (fun k ↦ ¬ Even k),
      ∑ l ∈ Finset.range (n - k + 1),
        (n.choose k : ℝ) * ((n - k).choose l : ℝ) *
          ((-1 : ℝ) ^ l / (((n - k - l + 1 : ℕ) : ℝ) * ((l + 1 : ℕ) : ℝ))) *
          (if Even k then step2Coeff (n - k - l + 1) (l + 1)
            else step3Coeff (n - k - l + 1) (l + 1)) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_range] at hk
    have hodd_nk : Odd (n - k) := by
      obtain ⟨a, rfl⟩ := hn; obtain ⟨b, rfl⟩ := Nat.not_even_iff_odd.mp hk.2
      exact ⟨a - b - 1, by omega⟩
    have hc : ∑ l ∈ Finset.range (n - k + 1), (n.choose k : ℝ) * ((n - k).choose l : ℝ) *
        ((-1 : ℝ) ^ l / (((n - k - l + 1 : ℕ) : ℝ) * ((l + 1 : ℕ) : ℝ))) *
        (if Even k then step2Coeff (n - k - l + 1) (l + 1)
          else step3Coeff (n - k - l + 1) (l + 1)) =
        (n.choose k : ℝ) * ∑ l ∈ Finset.range (n - k + 1), ((n - k).choose l : ℝ) *
          ((-1 : ℝ) ^ l / (((n - k - l + 1 : ℕ) : ℝ) * ((l + 1 : ℕ) : ℝ))) *
          step3Coeff (n - k - l + 1) (l + 1) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk.2]; ring
    rw [hc, sum_step3Coeff_odd_eq_zero hodd_nk, mul_zero]
  rw [hodd_zero, add_zero]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_range] at hk
  have hev_nk : n - k = 2 * ((n - k) / 2) := by
    obtain ⟨a, rfl⟩ := hn; obtain ⟨b, rfl⟩ := hk.2; omega
  set q := (n - k) / 2
  have hc : ∑ l ∈ Finset.range (n - k + 1), (n.choose k : ℝ) * ((n - k).choose l : ℝ) *
      ((-1 : ℝ) ^ l / (((n - k - l + 1 : ℕ) : ℝ) * ((l + 1 : ℕ) : ℝ))) *
      (if Even k then step2Coeff (n - k - l + 1) (l + 1)
        else step3Coeff (n - k - l + 1) (l + 1)) =
      (n.choose k : ℝ) * ∑ l ∈ Finset.range (2 * q + 1), ((2 * q).choose l : ℝ) *
        ((-1 : ℝ) ^ l / (((2 * q - l + 1 : ℕ) : ℝ) * ((l + 1 : ℕ) : ℝ))) *
        step2Coeff (2 * q - l + 1) (l + 1) := by
    rw [hev_nk, Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hk.2 h]; ring
  have hint_eq : (∫ y in upperHalfPlaneSet, ((q + 1 : ℕ) : ℝ) * ((q + 1 : ℕ) : ℝ) *
      harmonicAngle x y ^ q * harmonicAngle y x ^ q * wheelDensity x y) =
      step2Coeff (q + 1) (q + 1) * Real.pi ^ (n - k + 2) := by
    have h0 := integral_wheelPowerDensity hx (m := q + 1) (n := q + 1)
      (Nat.le_add_left 1 q) (Nat.le_add_left 1 q)
    have hdef := step2Coeff_def (q + 1) (q + 1)
    rw [Nat.add_sub_cancel] at h0 hdef
    rw [h0, hdef, show q + 1 + (q + 1) = n - k + 2 by omega]
  have hpi_ne : Real.pi ^ (n - k + 2) ≠ 0 := pow_ne_zero _ Real.pi_ne_zero
  rw [hc, sum_step2Coeff_even_eq_mid, hint_eq, ← hev_nk]; field_simp [hpi_ne]

/-- Vanishing of `gammaWeight n` for all even `n`. -/
theorem gammaWeight_even {n : ℕ} (hn : Even n) : gammaWeight n = 0 := by
  rw [gammaWeight_even_sum hn (x := Complex.I) (by simp)]
  have hz : ∀ k ∈ (Finset.range (n + 1)).filter Even,
      (n.choose k : ℝ) * ((n - k).choose ((n - k) / 2) : ℝ) *
        ((-1 : ℝ) ^ ((n - k) / 2) /
          (Real.pi ^ (n - k + 2) * (((n - k) / 2 + 1 : ℕ) : ℝ) ^ 2)) *
        (∫ y in upperHalfPlaneSet, (((n - k) / 2 + 1 : ℕ) : ℝ) * (((n - k) / 2 + 1 : ℕ) : ℝ) *
          harmonicAngle Complex.I y ^ ((n - k) / 2) *
          harmonicAngle y Complex.I ^ ((n - k) / 2) * wheelDensity Complex.I y) = 0 := by
    intro k _
    have h0 := integral_wheelPowerDensity_self (x := Complex.I) (by simp)
      (m := (n - k) / 2 + 1) (Nat.le_add_left 1 _)
    rw [Nat.add_sub_cancel] at h0; rw [h0, mul_zero]
  rw [Finset.sum_eq_zero hz, mul_zero]

/-- Closed-form evaluation of `gammaWeight n` for all `n : ℕ`. -/
theorem gammaWeight_eq_closed (n : ℕ) :
    gammaWeight n = (1 - (-1 : ℝ) ^ n) / ((2 : ℝ) ^ (n + 2) * (n + 1) * (n + 2)) := by
  rw [gammaWeight_eq_hypergeom, gammaWeightHypergeom_eq_closed]

/-- Explicit value `w_{\Gamma_0} = 0`. -/
theorem gammaWeight_zero : gammaWeight 0 = 0 := by rw [gammaWeight_eq_closed]; norm_num
/-- Explicit value `w_{\Gamma_1} = 1 / 24`. -/
theorem gammaWeight_one : gammaWeight 1 = 1 / 24 := by rw [gammaWeight_eq_closed]; norm_num
/-- Explicit value `w_{\Gamma_2} = 0`. -/
theorem gammaWeight_two : gammaWeight 2 = 0 := by rw [gammaWeight_eq_closed]; norm_num
/-- Explicit value `w_{\Gamma_3} = 1 / 320`. -/
theorem gammaWeight_three : gammaWeight 3 = 1 / 320 := by rw [gammaWeight_eq_closed]; norm_num
/-- Explicit value `w_{\Gamma_4} = 0`. -/
theorem gammaWeight_four : gammaWeight 4 = 0 := by rw [gammaWeight_eq_closed]; norm_num
/-- Explicit value `w_{\Gamma_5} = 1 / 2688`. -/
theorem gammaWeight_five : gammaWeight 5 = 1 / 2688 := by rw [gammaWeight_eq_closed]; norm_num
/-- Explicit value `w_{\Gamma_6} = 0`. -/
theorem gammaWeight_six : gammaWeight 6 = 0 := by rw [gammaWeight_eq_closed]; norm_num
/-- Explicit value `w_{\Gamma_7} = 1 / 18432`. -/
theorem gammaWeight_seven : gammaWeight 7 = 1 / 18432 := by rw [gammaWeight_eq_closed]; norm_num
/-- Explicit value `w_{\Gamma_8} = 0`. -/
theorem gammaWeight_eight : gammaWeight 8 = 0 := by rw [gammaWeight_eq_closed]; norm_num
/-- Explicit value `w_{\Gamma_9} = 1 / 112640`. -/
theorem gammaWeight_nine : gammaWeight 9 = 1 / 112640 := by rw [gammaWeight_eq_closed]; norm_num

/-! ### 4. Case 2: One-Boundary Weights `w_{\Upsilon_n}` -/

/-- Integrand of the Kontsevich weight `w_{\Upsilon_n}` on `C_{n+1,1}` with boundary vertex `q`
and semicircular parameter `α = p.1`. -/
def upsilonIntegrand (q : ℝ) (n : ℕ) (p : ℝ × (Fin n → ℂ)) : ℝ :=
  (1 / (2 * Real.pi) ^ (2 * n + 1)) * 2 *
    ∏ i : Fin n, wedgeDensity (semicirclePoint q p.1) q (p.2 i)

theorem upsilonIntegrand_def (q : ℝ) (n : ℕ) :
    upsilonIntegrand q n = fun p ↦ (1 / (2 * Real.pi) ^ (2 * n + 1)) * 2 *
      ∏ i : Fin n, wedgeDensity (semicirclePoint q p.1) q (p.2 i) := by rfl

@[simp] theorem upsilonIntegrand_apply (q : ℝ) (n : ℕ) (p : ℝ × (Fin n → ℂ)) :
    upsilonIntegrand q n p = (1 / (2 * Real.pi) ^ (2 * n + 1)) * 2 *
      ∏ i : Fin n, wedgeDensity (semicirclePoint q p.1) q (p.2 i) := by rfl

/-- Kontsevich weight integral `w_{\Upsilon_n}` at boundary gauge `q ∈ ℝ` over the punctured
configuration space `oneBdryConfigSet q n`. -/
def upsilonWeightAt (q : ℝ) (n : ℕ) : ℝ :=
  ∫ p in oneBdryConfigSet q n, upsilonIntegrand q n p

theorem upsilonWeightAt_def (q : ℝ) (n : ℕ) :
    upsilonWeightAt q n = ∫ p in oneBdryConfigSet q n, upsilonIntegrand q n p := by rfl

/-- Canonical Kontsevich weight `w_{\Upsilon_n}` evaluated at `q = 0`. -/
def upsilonWeight (n : ℕ) : ℝ := upsilonWeightAt 0 n

theorem upsilonWeight_def (n : ℕ) : upsilonWeight n = upsilonWeightAt 0 n := by rfl

/-- Global Bochner integrability of `upsilonIntegrand q n` on `Ioo 0 π ×ˢ uhpPiSet n`. -/
theorem integrableOn_upsilonIntegrand_prod (q : ℝ) (n : ℕ) :
    IntegrableOn (upsilonIntegrand q n) (Ioo (0 : ℝ) Real.pi ×ˢ uhpPiSet n) := by
  let c : ℝ := (1 / (2 * Real.pi) ^ (2 * n + 1)) * 2
  have hm_semi : Measurable (semicirclePoint q) := by
    rw [show semicirclePoint q = fun α : ℝ ↦ (q : ℂ) + Complex.exp (Complex.I * α) from
      funext (semicirclePoint_def q)]; fun_prop
  have hm : Measurable (upsilonIntegrand q n) := by
    rw [upsilonIntegrand_def]
    exact measurable_const.mul (Finset.measurable_prod _ fun i _ ↦
      measurable_wedgeDensity_uncurry.comp ((hm_semi.comp measurable_fst).prodMk
        (measurable_const.prodMk ((measurable_pi_apply i).comp measurable_snd))))
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict,
    integrable_prod_iff hm.aestronglyMeasurable]
  refine ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with α hα
    change IntegrableOn (fun z : Fin n → ℂ ↦ upsilonIntegrand q n (α, z)) (uhpPiSet n)
    simp_rw [upsilonIntegrand_apply]
    have him : 0 ≤ (semicirclePoint q α).im := by
      rw [semicirclePoint_im]; exact (Real.sin_pos_of_mem_Ioo hα).le
    exact (integrableOn_uhpPiSet_prod
      (integrableOn_wedgeDensity (semicirclePoint q α) q him (by simp)) n).const_mul _
  · have hconst : Integrable (fun _ : ℝ ↦ ‖c‖ * wedgeL1Bound ^ n)
        (volume.restrict (Ioo (0 : ℝ) Real.pi)) := integrableOn_const (by simp [Real.volume_Ioo])
    have hinner_meas : AEStronglyMeasurable
        (fun α : ℝ ↦ ∫ z in uhpPiSet n, ‖upsilonIntegrand q n (α, z)‖)
        (volume.restrict (Ioo (0 : ℝ) Real.pi)) :=
      (hm.norm.aestronglyMeasurable (μ := (volume.restrict (Ioo (0 : ℝ) Real.pi)).prod
        (volume.restrict (uhpPiSet n)))).integral_prod_right'
    refine hconst.mono' hinner_meas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with α hα
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    have him : 0 ≤ (semicirclePoint q α).im := by
      rw [semicirclePoint_im]; exact (Real.sin_pos_of_mem_Ioo hα).le
    have hpull : (∫ z in uhpPiSet n, ‖upsilonIntegrand q n (α, z)‖) =
        ‖c‖ * ∫ z in uhpPiSet n, ‖∏ i : Fin n, wedgeDensity (semicirclePoint q α) q (z i)‖ := by
      change (∫ z in uhpPiSet n, ‖c * ∏ i : Fin n, wedgeDensity (semicirclePoint q α) q (z i)‖) = _
      simp_rw [norm_mul]; exact integral_const_mul _ _
    rw [hpull]
    exact mul_le_mul_of_nonneg_left (integral_uhpPiSet_norm_wedge_le him (by simp) n)
      (norm_nonneg c)

/-- Global Bochner integrability (convergence) of `upsilonIntegrand q n` over the non-compactified
configuration space `oneBdryConfigSet q n`. -/
theorem integrableOn_upsilonIntegrand (q : ℝ) (n : ℕ) :
    IntegrableOn (upsilonIntegrand q n) (oneBdryConfigSet q n) :=
  (integrableOn_upsilonIntegrand_prod q n).congr_set_ae (oneBdryConfigSet_ae_eq q n)

/-- Null-set removal identifying `upsilonWeightAt q n` with the product integral over
`Ioo 0 π ×ˢ uhpPiSet n`. -/
theorem upsilonWeightAt_eq_prod_integral (q : ℝ) (n : ℕ) :
    upsilonWeightAt q n = ∫ p in Ioo (0 : ℝ) Real.pi ×ˢ uhpPiSet n, upsilonIntegrand q n p := by
  rw [upsilonWeightAt_def]; exact setIntegral_congr_set (oneBdryConfigSet_ae_eq q n)

private lemma upsilonWeightAt_eq_iterated (q : ℝ) (n : ℕ) :
    upsilonWeightAt q n = (1 / (2 * Real.pi) ^ (2 * n + 1)) *
      ∫ α in Ioo (0 : ℝ) Real.pi,
        2 * (∫ z in upperHalfPlaneSet, wedgeDensity (semicirclePoint q α) q z) ^ n := by
  have hint := integrableOn_upsilonIntegrand_prod q n
  rw [upsilonWeightAt_eq_prod_integral, Measure.volume_eq_prod,
    setIntegral_prod _ (by rwa [← Measure.volume_eq_prod])]
  have hinner : ∀ α : ℝ, (∫ z in uhpPiSet n, upsilonIntegrand q n (α, z)) =
      (1 / (2 * Real.pi) ^ (2 * n + 1)) *
        (2 * (∫ w in upperHalfPlaneSet, wedgeDensity (semicirclePoint q α) q w) ^ n) := fun α ↦ by
    simp_rw [upsilonIntegrand_apply]; rw [integral_const_mul, integral_uhpPiSet_prod, mul_assoc]
  simp_rw [hinner]; rw [integral_const_mul]

/-- `G^(1)`-translation independence of `upsilonWeightAt q n` for all `q ∈ ℝ`. -/
theorem upsilonWeightAt_eq (q : ℝ) (n : ℕ) : upsilonWeightAt q n = upsilonWeight n := by
  rw [upsilonWeightAt_eq_iterated, upsilonWeight_def, upsilonWeightAt_eq_iterated]
  congr 1; refine setIntegral_congr_fun measurableSet_Ioo fun α _ ↦ ?_
  congr 2
  have h := integral_wedgeDensity_affine (a := 1) (b := q) zero_lt_one (semicirclePoint 0 α) 0
  have hs : ((1 : ℝ) : ℂ) * semicirclePoint 0 α + q = semicirclePoint q α := by
    rw [semicirclePoint_def, semicirclePoint_def]; push_cast; ring
  have h0 : ((1 : ℝ) : ℂ) * (0 : ℂ) + q = q := by simp
  rwa [hs, h0] at h

/-- Fubini reduction of `upsilonWeight n` to the one-dimensional semicircular integral over
`α ∈ (0, π)`. -/
theorem upsilonWeight_eq_semicircle_integral (n : ℕ) :
    upsilonWeight n = (1 / (2 * Real.pi) ^ (n + 1)) *
      ∫ α in Ioo (0 : ℝ) Real.pi,
        (harmonicAngle (semicirclePoint 0 α) 0 - boundaryHarmonicAngle 0 (semicirclePoint 0 α) -
          Real.pi + 2 * Real.pi * reStep (semicirclePoint 0 α) 0) ^ n * 2 := by
  rw [upsilonWeight_def, upsilonWeightAt_eq_iterated]
  have hae : ∀ᵐ α ∂volume.restrict (Ioo (0 : ℝ) Real.pi), α ≠ Real.pi / 2 :=
    ae_restrict_of_ae (by rw [ae_iff]; simp [ofPred_eq_eq_singleton])
  have hcongr : (∫ α in Ioo (0 : ℝ) Real.pi,
        2 * (∫ z in upperHalfPlaneSet, wedgeDensity (semicirclePoint 0 α) (0 : ℝ) z) ^ n) =
      (2 * Real.pi) ^ n * ∫ α in Ioo (0 : ℝ) Real.pi,
        (harmonicAngle (semicirclePoint 0 α) 0 - boundaryHarmonicAngle 0 (semicirclePoint 0 α) -
          Real.pi + 2 * Real.pi * reStep (semicirclePoint 0 α) 0) ^ n * 2 := by
    rw [← integral_const_mul]; refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hae] with α hα hne
    have him : 0 < (semicirclePoint 0 α).im := by
      rw [semicirclePoint_im]; exact Real.sin_pos_of_mem_Ioo hα
    have hre : (semicirclePoint 0 α).re ≠ 0 := by
      rw [semicirclePoint_re, zero_add]
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [hα.1, Real.pi_pos], hlt⟩).ne'
      · have hpos : 0 < Real.cos (Real.pi - α) :=
          Real.cos_pos_of_mem_Ioo ⟨by linarith [hα.2, Real.pi_pos], by linarith [hgt]⟩
        rw [Real.cos_pi_sub] at hpos; linarith
    rw [integral_wedgeDensity_boundary_reStep him hre, Complex.ofReal_zero, mul_pow]; ring
  rw [hcongr, ← mul_assoc, show 2 * n + 1 = n + (n + 1) by omega, pow_add]
  have h2pi : (2 * Real.pi) ^ n ≠ 0 := pow_ne_zero n Real.two_pi_pos.ne'
  field_simp

private lemma quadnomial_expand (a b c d : ℝ) (n : ℕ) :
    (d - c - b + a) ^ n = ∑ k ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (n - k + 1),
      ∑ s ∈ Finset.range (n - k - l + 1),
        (n.choose k : ℝ) * ((n - k).choose l : ℝ) * ((n - k - l).choose s : ℝ) *
          (-1 : ℝ) ^ (l + s) * a ^ k * b ^ l * c ^ s * d ^ (n - k - l - s) := by
  have h1 := add_pow a ((-b) + ((-c) + d)) n
  rw [show d - c - b + a = a + ((-b) + ((-c) + d)) by ring, h1]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h2 := add_pow (-b) ((-c) + d) (n - k)
  rw [h2, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have h3 := add_pow (-c) d (n - k - l)
  rw [h3]
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [pow_add (-1 : ℝ) l s,
    show (-b) ^ l = (-1 : ℝ) ^ l * b ^ l by rw [← mul_pow, neg_one_mul],
    show (-c) ^ s = (-1 : ℝ) ^ s * c ^ s by rw [← mul_pow, neg_one_mul]]
  ring

private lemma semicircle_step_integral (k s : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    (∫ α in Ioo (0 : ℝ) Real.pi,
      reStep (semicirclePoint 0 α) 0 ^ k * boundaryHarmonicAngle 0 (semicirclePoint 0 α) ^ s *
        ((r : ℝ) * harmonicAngle (semicirclePoint 0 α) 0 ^ (r - 1) * 2)) =
      if k = 0 ∧ s = 0 then (2 * Real.pi) ^ r else (2 : ℝ) ^ s * Real.pi ^ (s + r) := by
  by_cases hk0 : k = 0
  · subst hk0; simp only [true_and]
    simpa [pow_zero, one_mul, Complex.ofReal_zero] using
      integral_semicircle_boundaryHarmonicAngle_pow 0 s hr
  · simp only [hk0, false_and, ↓reduceIte]
    simpa [Complex.ofReal_zero] using
      integral_semicircle_reStep_boundaryHarmonicAngle_pow 0 (Nat.one_le_iff_ne_zero.mpr hk0) s hr

/-- Multinomial expansion and semicircular `C_{1,1}` evaluation expressing `upsilonWeight n` as
`sumA n - sumB n + sumC n`. -/
theorem upsilonWeight_eq_sumA_sub_sumB_add_sumC (n : ℕ) :
    upsilonWeight n = sumA n - sumB n + sumC n := by
  rw [upsilonWeight_eq_semicircle_integral]
  let term : ℕ → ℕ → ℕ → ℝ → ℝ := fun k l s α ↦
    (n.choose k : ℝ) * ((n - k).choose l : ℝ) * ((n - k - l).choose s : ℝ) *
      (-1 : ℝ) ^ (l + s) * (2 : ℝ) ^ k * Real.pi ^ (k + l) /
        ((n - k - l - s + 1 : ℕ) : ℝ) *
      (reStep (semicirclePoint 0 α) 0 ^ k * boundaryHarmonicAngle 0 (semicirclePoint 0 α) ^ s *
        (((n - k - l - s + 1 : ℕ) : ℝ) *
          harmonicAngle (semicirclePoint 0 α) 0 ^ (n - k - l - s) * 2))
  have hpoint : ∀ α : ℝ,
      (harmonicAngle (semicirclePoint 0 α) 0 - boundaryHarmonicAngle 0 (semicirclePoint 0 α) -
        Real.pi + 2 * Real.pi * reStep (semicirclePoint 0 α) 0) ^ n * 2 =
      ∑ k ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (n - k + 1),
        ∑ s ∈ Finset.range (n - k - l + 1), term k l s α := fun α ↦ by
    rw [quadnomial_expand, Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hr0 : ((n - k - l - s + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    dsimp only [term]
    rw [mul_pow (2 * Real.pi) (reStep (semicirclePoint 0 α) 0) k, mul_pow 2 Real.pi k,
      pow_add Real.pi k l]
    field_simp [hr0]
  have hint_kls : ∀ k l s : ℕ, IntegrableOn (term k l s) (Ioo (0 : ℝ) Real.pi) := fun k l s ↦ by
    simpa only [IntegrableOn, Complex.ofReal_zero, term, Nat.add_sub_cancel] using
      (integrableOn_semicircle_reStep_boundaryHarmonicAngle_pow 0 k s
        (n - k - l - s + 1)).const_mul
        ((n.choose k : ℝ) * ((n - k).choose l : ℝ) * ((n - k - l).choose s : ℝ) *
          (-1 : ℝ) ^ (l + s) * (2 : ℝ) ^ k * Real.pi ^ (k + l) /
          ((n - k - l - s + 1 : ℕ) : ℝ))
  simp_rw [hpoint]
  let T : ℕ → ℕ → ℕ → ℝ := fun k l s ↦
    (1 / (2 * Real.pi) ^ (n + 1)) * ∫ α in Ioo (0 : ℝ) Real.pi, term k l s α
  have hsum_T : (1 / (2 * Real.pi) ^ (n + 1)) *
      (∫ α in Ioo (0 : ℝ) Real.pi, ∑ k ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (n - k + 1),
        ∑ s ∈ Finset.range (n - k - l + 1), term k l s α) =
      ∑ k ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (n - k + 1),
        ∑ s ∈ Finset.range (n - k - l + 1), T k l s := by
    rw [integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦
      integrable_finsetSum _ fun s _ ↦ hint_kls k l s, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_finsetSum _ fun l _ ↦ integrable_finsetSum _ fun s _ ↦ hint_kls k l s,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [integral_finsetSum _ fun s _ ↦ hint_kls k l s, Finset.mul_sum]
  rw [hsum_T]
  let A_t : ℕ → ℕ → ℕ → ℝ := fun k l s ↦
    (n.choose k : ℝ) * ((n - k).choose l : ℝ) * ((n - k - l).choose s : ℝ) *
      ((-1 : ℝ) ^ (l + s) / ((2 : ℝ) ^ (n - k - s + 1) * ((n - k - l - s + 1 : ℕ) : ℝ)))
  let diff : ℕ → ℝ := fun l ↦
    (n.choose l : ℝ) * ((-1 : ℝ) ^ l / ((2 : ℝ) ^ l * ((n - l + 1 : ℕ) : ℝ))) -
      (n.choose l : ℝ) * ((-1 : ℝ) ^ l / ((2 : ℝ) ^ (n + 1) * ((n - l + 1 : ℕ) : ℝ)))
  have hT_eval : ∀ k ∈ Finset.range (n + 1), ∀ l ∈ Finset.range (n - k + 1),
      ∀ s ∈ Finset.range (n - k - l + 1),
        T k l s = A_t k l s + (if k = 0 ∧ s = 0 then diff l else 0) := by
    intro k hk l hl s hs
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hln : l ≤ n - k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    have hsn : s ≤ n - k - l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    set r := n - k - l - s + 1
    dsimp only [T, term]; rw [integral_const_mul]
    have hstep := semicircle_step_integral k s (Nat.le_add_left 1 (n - k - l - s))
    rw [Nat.add_sub_cancel] at hstep; rw [hstep]
    have hpi0 : Real.pi ^ (n + 1) ≠ 0 := pow_ne_zero _ Real.pi_ne_zero
    have hpi_exp : Real.pi ^ (k + l) * Real.pi ^ (s + r) = Real.pi ^ (n + 1) := by
      rw [← pow_add]; congr 1; dsimp [r]; omega
    by_cases hks : k = 0 ∧ s = 0
    · obtain ⟨rfl, rfl⟩ := hks
      simp only [and_self, ↓reduceIte, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one,
        pow_zero, mul_one, one_mul, add_zero, zero_add, mul_pow, A_t, diff, r] at hpi_exp ⊢
      rw [show (1 / ((2 : ℝ) ^ (n + 1) * Real.pi ^ (n + 1))) *
          ((n.choose l : ℝ) * (-1 : ℝ) ^ l * Real.pi ^ l / ((n - l + 1 : ℕ) : ℝ) *
            ((2 : ℝ) ^ (n - l + 1) * Real.pi ^ (n - l + 1))) =
          (n.choose l : ℝ) * ((-1 : ℝ) ^ l * (2 : ℝ) ^ (n - l + 1) /
            ((2 : ℝ) ^ (n + 1) * ((n - l + 1 : ℕ) : ℝ))) *
            ((Real.pi ^ l * Real.pi ^ (n - l + 1)) / Real.pi ^ (n + 1)) by ring,
        hpi_exp, div_self hpi0, mul_one,
        show (2 : ℝ) ^ (n + 1) = (2 : ℝ) ^ l * (2 : ℝ) ^ (n - l + 1) by
          rw [← pow_add]; congr 1; omega]
      field_simp; ring
    · simp only [hks, ↓reduceIte, add_zero, A_t]
      have h2_exp : (2 : ℝ) ^ (n + 1) = (2 : ℝ) ^ k * (2 : ℝ) ^ s * (2 : ℝ) ^ (n - k - s + 1) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      rw [mul_pow 2 Real.pi (n + 1),
        show (1 / ((2 : ℝ) ^ (n + 1) * Real.pi ^ (n + 1))) *
          ((n.choose k : ℝ) * ((n - k).choose l : ℝ) * ((n - k - l).choose s : ℝ) *
            (-1 : ℝ) ^ (l + s) * (2 : ℝ) ^ k * Real.pi ^ (k + l) /
              (r : ℝ) * ((2 : ℝ) ^ s * Real.pi ^ (s + r))) =
          ((n.choose k : ℝ) * ((n - k).choose l : ℝ) * ((n - k - l).choose s : ℝ) *
            ((-1 : ℝ) ^ (l + s) * ((2 : ℝ) ^ k * (2 : ℝ) ^ s) / ((2 : ℝ) ^ (n + 1) * (r : ℝ)))) *
            ((Real.pi ^ (k + l) * Real.pi ^ (s + r)) / Real.pi ^ (n + 1)) by ring,
        hpi_exp, div_self hpi0, mul_one, h2_exp]
      dsimp only [r]
      field_simp
  have hrewrite : (∑ k ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (n - k + 1),
        ∑ s ∈ Finset.range (n - k - l + 1), T k l s) =
      sumA n + ∑ k ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (n - k + 1),
        ∑ s ∈ Finset.range (n - k - l + 1), if k = 0 ∧ s = 0 then diff l else 0 := by
    rw [sumA_def, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun s hs ↦ hT_eval k hk l hl s hs
  have hrem : (∑ k ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (n - k + 1),
        ∑ s ∈ Finset.range (n - k - l + 1), if k = 0 ∧ s = 0 then diff l else 0) =
      sumC n - sumB n := by
    have hk_collapse : ∀ k ∈ Finset.range (n + 1),
        (∑ l ∈ Finset.range (n - k + 1), ∑ s ∈ Finset.range (n - k - l + 1),
          if k = 0 ∧ s = 0 then diff l else 0) =
        if k = 0 then ∑ l ∈ Finset.range (n + 1), diff l else 0 := fun k _ ↦ by
      by_cases hk0 : k = 0
      · subst hk0; simp only [true_and, ↓reduceIte, Nat.sub_zero]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [Finset.sum_ite_eq']; simp
      · simp [hk0]
    rw [Finset.sum_congr rfl hk_collapse, Finset.sum_ite_eq',
      ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mpr (Nat.succ_pos n)) h,
      sumC_def, sumB_def, ← Finset.sum_sub_distrib]
  rw [hrewrite, hrem]; ring

/-- Closed-form evaluation of `upsilonWeight n` for all `n : ℕ`. -/
theorem upsilonWeight_eq (n : ℕ) :
    upsilonWeight n = (1 + (-1 : ℝ) ^ n) / ((2 : ℝ) ^ (n + 1) * (n + 1)) := by
  rw [upsilonWeight_eq_sumA_sub_sumB_add_sumC, sumA_sub_sumB_add_sumC]

/-- Identification of `upsilonWeight n` with `upsilonWeightFormula n`. -/
theorem upsilonWeight_eq_formula (n : ℕ) : upsilonWeight n = upsilonWeightFormula n := by
  rw [upsilonWeight_eq, upsilonWeightFormula_def]

/-- Odd-index vanishing of `upsilonWeight n`. -/
theorem upsilonWeight_odd {n : ℕ} (hn : Odd n) : upsilonWeight n = 0 := by
  rw [upsilonWeight_eq_sumA_sub_sumB_add_sumC, sumA_sub_sumB_add_sumC_odd hn]

/-- Explicit value `w_{\Upsilon_0} = 1`. -/
theorem upsilonWeight_zero : upsilonWeight 0 = 1 := by rw [upsilonWeight_eq]; norm_num
/-- Explicit value `w_{\Upsilon_1} = 0`. -/
theorem upsilonWeight_one : upsilonWeight 1 = 0 := by rw [upsilonWeight_eq]; norm_num
/-- Explicit value `w_{\Upsilon_2} = 1 / 12`. -/
theorem upsilonWeight_two : upsilonWeight 2 = 1 / 12 := by rw [upsilonWeight_eq]; norm_num
/-- Explicit value `w_{\Upsilon_3} = 0`. -/
theorem upsilonWeight_three : upsilonWeight 3 = 0 := by rw [upsilonWeight_eq]; norm_num
/-- Explicit value `w_{\Upsilon_4} = 1 / 80`. -/
theorem upsilonWeight_four : upsilonWeight 4 = 1 / 80 := by rw [upsilonWeight_eq]; norm_num
/-- Explicit value `w_{\Upsilon_5} = 0`. -/
theorem upsilonWeight_five : upsilonWeight 5 = 0 := by rw [upsilonWeight_eq]; norm_num
/-- Explicit value `w_{\Upsilon_6} = 1 / 448`. -/
theorem upsilonWeight_six : upsilonWeight 6 = 1 / 448 := by rw [upsilonWeight_eq]; norm_num
/-- Explicit value `w_{\Upsilon_7} = 0`. -/
theorem upsilonWeight_seven : upsilonWeight 7 = 0 := by rw [upsilonWeight_eq]; norm_num
/-- Explicit value `w_{\Upsilon_8} = 1 / 2304`. -/
theorem upsilonWeight_eight : upsilonWeight 8 = 1 / 2304 := by rw [upsilonWeight_eq]; norm_num
/-- Explicit value `w_{\Upsilon_9} = 0`. -/
theorem upsilonWeight_nine : upsilonWeight 9 = 0 := by rw [upsilonWeight_eq]; norm_num

/-! ### 5. Case 3: Two-Boundary Weights `w_{\Lambda_n}` -/

/-- Integrand of the Kontsevich weight `w_{\Lambda_n}` on `C_{n,2}` with boundary points `p, q`. -/
def lambdaIntegrand (p q : ℝ) (n : ℕ) (z : Fin n → ℂ) : ℝ :=
  (1 / (2 * Real.pi) ^ (2 * n)) * ∏ i : Fin n, wedgeDensity p q (z i)

theorem lambdaIntegrand_def (p q : ℝ) (n : ℕ) :
    lambdaIntegrand p q n = fun z ↦
      (1 / (2 * Real.pi) ^ (2 * n)) * ∏ i : Fin n, wedgeDensity p q (z i) := by rfl

@[simp] theorem lambdaIntegrand_apply (p q : ℝ) (n : ℕ) (z : Fin n → ℂ) :
    lambdaIntegrand p q n z =
      (1 / (2 * Real.pi) ^ (2 * n)) * ∏ i : Fin n, wedgeDensity p q (z i) := by rfl

/-- Kontsevich weight integral `w_{\Lambda_n}` at boundary gauge `p, q ∈ ℝ` over the injective
configuration space `twoBdryConfigSet n`. -/
def lambdaWeightAt (p q : ℝ) (n : ℕ) : ℝ :=
  ∫ z in twoBdryConfigSet n, lambdaIntegrand p q n z

theorem lambdaWeightAt_def (p q : ℝ) (n : ℕ) :
    lambdaWeightAt p q n = ∫ z in twoBdryConfigSet n, lambdaIntegrand p q n z := by rfl

/-- Canonical Kontsevich weight `w_{\Lambda_n}` evaluated at `(p, q) = (0, 1)`. -/
def lambdaWeight (n : ℕ) : ℝ := lambdaWeightAt 0 1 n

theorem lambdaWeight_def (n : ℕ) : lambdaWeight n = lambdaWeightAt 0 1 n := by rfl

/-- Global Bochner integrability of `lambdaIntegrand p q n` on `uhpPiSet n`. -/
theorem integrableOn_lambdaIntegrand_uhpPi (p q : ℝ) (n : ℕ) :
    IntegrableOn (lambdaIntegrand p q n) (uhpPiSet n) := by
  rw [lambdaIntegrand_def]
  exact (integrableOn_uhpPiSet_prod
    (integrableOn_wedgeDensity p q (by simp) (by simp)) n).const_mul _

/-- Global Bochner integrability (convergence) of `lambdaIntegrand p q n` over the non-compactified
configuration space `twoBdryConfigSet n`. -/
theorem integrableOn_lambdaIntegrand (p q : ℝ) (n : ℕ) :
    IntegrableOn (lambdaIntegrand p q n) (twoBdryConfigSet n) :=
  (integrableOn_lambdaIntegrand_uhpPi p q n).congr_set_ae (twoBdryConfigSet_ae_eq n)

/-- Null-set removal identifying `lambdaWeightAt p q n` with the product integral over
`uhpPiSet n`. -/
theorem lambdaWeightAt_eq_prod_integral (p q : ℝ) (n : ℕ) :
    lambdaWeightAt p q n = ∫ z in uhpPiSet n, lambdaIntegrand p q n z := by
  rw [lambdaWeightAt_def]; exact setIntegral_congr_set (twoBdryConfigSet_ae_eq n)

private lemma lambdaWeightAt_eq_pow (p q : ℝ) (n : ℕ) :
    lambdaWeightAt p q n =
      (1 / (2 * Real.pi) ^ (2 * n)) * (∫ z in upperHalfPlaneSet, wedgeDensity p q z) ^ n := by
  rw [lambdaWeightAt_eq_prod_integral]; simp_rw [lambdaIntegrand_apply]
  rw [integral_const_mul, integral_uhpPiSet_prod]

/-- `G^(1)`-gauge independence of `lambdaWeightAt p q n` for all `p < q` in `ℝ`. -/
theorem lambdaWeightAt_eq {p q : ℝ} (hpq : p < q) (n : ℕ) :
    lambdaWeightAt p q n = lambdaWeight n := by
  rw [lambdaWeightAt_eq_pow, lambdaWeight_def, lambdaWeightAt_eq_pow]; congr 2
  have h := integral_wedgeDensity_affine (a := q - p) (b := p) (sub_pos.mpr hpq) 0 1
  have h0 : ((q - p : ℝ) : ℂ) * 0 + p = p := by simp
  have h1 : ((q - p : ℝ) : ℂ) * 1 + p = q := by push_cast; ring
  rwa [h0, h1] at h

/-- Closed-form evaluation `lambdaWeight n = 1 / 2 ^ n` for all `n : ℕ`. -/
theorem lambdaWeight_eq (n : ℕ) : lambdaWeight n = 1 / (2 : ℝ) ^ n := by
  rw [lambdaWeight_def, lambdaWeightAt_eq_pow,
    integral_wedgeDensity_real (by norm_num : (0 : ℝ) < 1),
    pow_mul (2 * Real.pi) 2 n, mul_pow 2 Real.pi 2, mul_pow, mul_pow,
    show ((2 : ℝ) ^ 2) ^ n = (2 : ℝ) ^ n * (2 : ℝ) ^ n by rw [sq, mul_pow]]
  have hpi2 : (Real.pi ^ 2) ^ n ≠ 0 := pow_ne_zero _ (pow_ne_zero _ Real.pi_ne_zero)
  field_simp

/-- Single-point configuration-space weight `lambdaWeight 0 = 1`. -/
theorem lambdaWeight_zero : lambdaWeight 0 = 1 := by simpa using lambdaWeight_eq 0

/-- Single-wedge configuration-space weight `lambdaWeight 1 = 1 / 2`. -/
theorem lambdaWeight_one : lambdaWeight 1 = 1 / 2 := by simpa using lambdaWeight_eq 1

/-- Cross-family weight identity `w_{\Gamma_n} = (1 / (n + 1)) * w_{\Upsilon_{n+1}}`
(Section 2.4, Eq. `(86)`). -/
theorem gammaWeight_eq_div_upsilonWeight (n : ℕ) :
    gammaWeight n = (1 / ((n : ℝ) + 1)) * upsilonWeight (n + 1) := by
  rw [gammaWeight_eq_closed, upsilonWeight_eq]
  have hpow : (-1 : ℝ) ^ (n + 1) = -((-1 : ℝ) ^ n) := by ring
  have h2 : (2 : ℝ) ^ (n + 1 + 1) = (2 : ℝ) ^ (n + 2) := by ring
  have h1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  have h2' : ((n : ℝ) + 2) ≠ 0 := by positivity
  have h2p : (2 : ℝ) ^ (n + 2) ≠ 0 := by positivity
  push_cast; rw [hpow, h2]; field_simp [h1, h2', h2p]; ring

end Papers.arxiv_1912_08742
