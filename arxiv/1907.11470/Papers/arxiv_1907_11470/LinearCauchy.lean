module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anjali Jaiswal, D. Bahuguna, "Study of
   fractional evolution equations involving Hilfer fractional derivative of order $1<\gamma<2$
   and type $0 \leq \delta \leq 1$", arXiv:1907.11470, https://arxiv.org/abs/1907.11470.
   Original paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1907_11470.CosineOperator

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Abstract Linear Hilfer Cauchy Problem, Companion Operator, and Fractional Sine Family

Homogeneous mild and strong solutions, Caputo companion solution operators, and associated general
fractional sine families with two-datum mild solutions for `arXiv:1907.11470` (Anjali Jaiswal and
D. Bahuguna, *Study of fractional evolution equations involving Hilfer fractional derivative of
order $1 < \gamma < 2$ and type $0 \leq \delta \leq 1$*), proved under standard Lean axioms.

## Main declarations

- `graph_mem_extract`, `setIntegral_mem_and_apply_of_isClosed`,
  `opRLIntegralVal_mem_and_apply_of_isClosed`: closed-operator graph and Bochner integral helpers.
- `isHomogeneousMildSolution_cosine`, `hilferCompanionIntegral_cosine_eq`,
  `tendsto_hilferCompanionIntegral_cosine`, `hasDerivAt_hilferCompanionIntegral_cosine`,
  `tendsto_deriv_hilferCompanionIntegral_cosine`, `isHomogeneousStrongSolution_cosine_zero_type`,
  `isHomogeneousStrongSolution_cosine_of_contDiffOn`,
  `isHomogeneousStrongSolution_cosine_of_mem_domain_sq`: mild/strong solutions (Theorem 1).
- `rlCosineCLM`, `rlCosineCLM_zero`, `rlCosineCLM_apply_pos`, `continuousOn_rlCosineCLM`,
  `rlCosineCLM_mem_domain`, `generator_rlCosineCLM`, `rlCosineCLM_integral_eq`,
  `isHilferSolutionOperator_rlCosineCLM`: Caputo companion solution operator (Lemma 3).
- `opRLIntegralCLM_one_apply_eq_associatedSineFamilyVal`,
  `sine_opRLIntegralVal_mem_domain_generator`, `sine_eq_rlKernel_add_generator_opRLIntegral`,
  `isFractionalSineFamily_opRLIntegralCLM_one`, `mem_domain_generator_iff_tendsto_sine`,
  `isTwoTermMildSolution_cosine_add_sine`: sine family and two-datum mild solution (Lemma 4, Thm 3).

## Source correspondence

`main.tex` (`arXiv:1907.11470`, Section 4, lines 388–478, 521–542): Defs 5–8, Theorem 1 (405–435),
Lemma 3 (436–457), Lemma 4 (459–478), and Theorem 3 (540–542).

## Formalization notes

Theorem 1 (`arXiv:1907.11470`, line 406) has a bracket typo $\delta \in [0, 1$ and claims strong
solutions on all of $D(\mathcal{A})$; the initial limits and $\delta = 0$ case hold on
$D(\mathcal{A})$, while $\delta > 0$ requires higher regularity (`StrongCounterexamples.lean`),
proved here on $D(\mathcal{A}^2)$ and under weighted-$C^1$ regularity of
$t \mapsto (J_t^{1 - \delta(2 - \gamma)} C)(\mathcal{A}x)$.
-/

@[expose] public section

namespace Papers.arxiv_1907_11470

open Filter Function MeasureTheory Set
open scoped Topology

/-! ### Shared Helpers -/

section SharedHelpers
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Extract domain membership and evaluation from graph membership of a linear partial map. -/
lemma graph_mem_extract {B : X →ₗ.[ℝ] X} {x y : X} (h : (x, y) ∈ B.graph) :
    ∃ hx : x ∈ B.domain, B ⟨x, hx⟩ = y := by
  obtain ⟨z, hz1, hz2⟩ := (B.mem_graph_iff).mp h; dsimp only at hz1 hz2
  have hz : (⟨x, hz1 ▸ z.2⟩ : B.domain) = z := by ext; exact hz1.symm
  exact ⟨hz1 ▸ z.2, by rw [hz, hz2]⟩
private lemma contDiffOn_two_of_hasDerivAt_Ioi {u g : ℝ → X}
    (hu : ∀ t > 0, HasDerivAt u (g t) t) (hg : ContDiffOn ℝ 1 g (Ioi 0)) :
    ContDiffOn ℝ 2 u (Ioi 0) := by
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num,
    contDiffOn_succ_iff_derivWithin isOpen_Ioi.uniqueDiffOn]
  exact ⟨fun t (ht : 0 < t) ↦ (hu t ht).differentiableAt.differentiableWithinAt,
    fun h ↦ by simp at h,
    hg.congr fun t (ht : 0 < t) ↦ by rw [derivWithin_of_isOpen isOpen_Ioi ht, (hu t ht).deriv]⟩
private lemma memWeightedContinuousOn_rlKernel_smul {ν t : ℝ} (x : X) :
    MemWeightedContinuousOn (1 - ν) 0 t (fun s ↦ rlKernel ν s • x) :=
  (memWeightedContinuousOn_sub_rpow_div_gamma_smul ν 0 t x).congr fun _ _ ↦ by simp [rlKernel_def]

variable [CompleteSpace X]

private lemma riemannLiouvilleIntegral_rlKernel_smul {α ν t : ℝ}
    (hα : 0 < α) (hν : 0 < ν) (ht : 0 < t) (x : X) :
    riemannLiouvilleIntegral α 0 (fun s ↦ rlKernel ν s • x) t = rlKernel (α + ν) t • x := by
  rw [riemannLiouvilleIntegral_def, setIntegral_congr_fun measurableSet_Ioo (fun s _ ↦
    show ((t - s) ^ (α - 1) / Real.Gamma α) • (rlKernel ν s • x) =
        (((t - s) ^ (α - 1) / Real.Gamma α) * (s - 0) ^ (ν - 1)) • ((Real.Gamma ν)⁻¹ • x) by
      rw [rlKernel_def, sub_zero, smul_smul, smul_smul, div_eq_mul_inv (s ^ _)]; ring_nf),
    integral_smul_const]
  have hb := riemannLiouvilleIntegral_sub_rpow hα (by linarith : -1 < ν - 1) ht
  rw [riemannLiouvilleIntegral_def, sub_zero, sub_add_cancel] at hb
  rw [show (∫ s in Ioo 0 t, ((t - s) ^ (α - 1) / Real.Gamma α) * (s - 0) ^ (ν - 1)) =
      Real.Gamma ν / Real.Gamma (α + ν) * t ^ (α + ν - 1) by
    simpa [smul_eq_mul, show α + (ν - 1) = α + ν - 1 by ring,
      show α + (ν - 1) + 1 = α + ν by ring] using hb, smul_smul, rlKernel_def]
  congr 1; field_simp [(Real.Gamma_pos_of_pos hν).ne']
/-- Closed-operator commutation with Bochner set integrals on measurable sets. -/
lemma setIntegral_mem_and_apply_of_isClosed {B : X →ₗ.[ℝ] X} {s : Set ℝ}
    (hB : B.IsClosed) (hs : MeasurableSet s) {g h : ℝ → X}
    (hmem : ∀ t ∈ s, ∃ hm : g t ∈ B.domain, B ⟨g t, hm⟩ = h t)
    (hg : IntegrableOn g s) (hh : IntegrableOn h s) :
    ∃ hm : (∫ t in s, g t) ∈ B.domain, B ⟨∫ t in s, g t, hm⟩ = ∫ t in s, h t := by
  let f : ℝ → X := s.indicator g
  have hdom : ∀ t, f t ∈ B.domain := fun t ↦ by
    by_cases ht : t ∈ s
    · simpa [f, ht] using (hmem t ht).1
    · simp [f, ht]
  have hpt : ∀ t, B ⟨f t, hdom t⟩ = s.indicator h t := fun t ↦ by
    by_cases ht : t ∈ s
    · have : (⟨f t, hdom t⟩ : B.domain) = ⟨g t, (hmem t ht).1⟩ := by ext; simp [f, ht]
      rw [this, (hmem t ht).2, indicator_of_mem ht]
    · have : (⟨f t, hdom t⟩ : B.domain) = 0 := by ext; simp [f, ht]
      rw [this, B.map_zero, indicator_of_notMem ht]
  have hf_int : Integrable f volume := (integrable_indicator_iff hs).mpr hg
  have hBf_int : Integrable (fun t ↦ B ⟨f t, hdom t⟩) volume :=
    ((integrable_indicator_iff hs).mpr hh).congr (.of_forall fun t ↦ (hpt t).symm)
  have hval : (∫ t in s, g t) = ∫ t, f t := (integral_indicator hs).symm
  have hm := integral_mem_domain_of_isClosed hB hdom hf_int hBf_int
  refine ⟨hval ▸ hm, ?_⟩
  have : (⟨∫ t in s, g t, hval ▸ hm⟩ : B.domain) = ⟨∫ t, f t, hm⟩ := by ext; exact hval
  rw [this, apply_integral_of_isClosed hB hdom hf_int hBf_int,
    show (fun t ↦ B ⟨f t, hdom t⟩) = s.indicator h from funext hpt, integral_indicator hs]
/-- Closed-operator commutation with operator-valued Riemann–Liouville integrals. -/
lemma opRLIntegralVal_mem_and_apply_of_isClosed {α t : ℝ} {B : X →ₗ.[ℝ] X}
    {T : ℝ → (X →L[ℝ] X)} {x : X} (hB : B.IsClosed) (hx : x ∈ B.domain)
    (hcomm : ∀ s ∈ Ioo 0 t, ∃ hTs : T s x ∈ B.domain, B ⟨T s x, hTs⟩ = T s (B ⟨x, hx⟩))
    (hint1 : RiemannLiouvilleIntegrable α 0 (fun s ↦ T s x) t)
    (hint2 : RiemannLiouvilleIntegrable α 0 (fun s ↦ T s (B ⟨x, hx⟩)) t) :
    ∃ hm : opRLIntegralVal α T t x ∈ B.domain, B ⟨opRLIntegralVal α T t x, hm⟩ =
      opRLIntegralVal α T t (B ⟨x, hx⟩) :=
  setIntegral_mem_and_apply_of_isClosed hB measurableSet_Ioo (fun s hs ↦
    ⟨Submodule.smul_mem _ _ (hcomm s hs).1, by
      have : (⟨((t - s) ^ (α - 1) / Real.Gamma α) • T s x,
            Submodule.smul_mem _ _ (hcomm s hs).1⟩ : B.domain) =
          ((t - s) ^ (α - 1) / Real.Gamma α) • ⟨T s x, (hcomm s hs).1⟩ := rfl
      rw [this, B.map_smul, (hcomm s hs).2]⟩) hint1 hint2
end SharedHelpers

/-! ### Homogeneous Mild Solutions, Initial Limits, and Strong Solutions -/

section HomogeneousSolutions
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

omit [CompleteSpace X] in
private lemma tendsto_opRLIntegralVal_zero_of_gt_compExp {γ δ α : ℝ} {C : ℝ → (X →L[ℝ] X)}
    (hγ₁ : 1 < γ) (hγ₂ : γ < 2) (hδ₀ : 0 ≤ δ) (hC : IsFractionalCosineFamily γ δ C)
    (hα : 0 < α) (hlt : (1 - δ) * (2 - γ) < α) (y : X) :
    Tendsto (fun t ↦ opRLIntegralVal α C t y) (𝓝[>] 0) (𝓝 0) := by
  simpa [opRLIntegralVal_def, riemannLiouvilleIntegral_same] using
    ((continuousOn_Icc_riemannLiouvilleIntegral_of_lt hα (hilferCompExp_lt_one hγ₁ hγ₂ hδ₀) hlt
      (memWeightedContinuousOn_cosine hC 1 y)) 0 ⟨le_rfl, zero_le_one⟩).mono_left
      (nhdsWithin_le_iff.mpr (mem_of_superset (Ioc_mem_nhdsGT zero_lt_one) Ioc_subset_Icc_self))
/-- Every trajectory $t \mapsto C(t)x$ ($x \in X$) is a homogeneous mild solution on $(0, \infty)$
for the generator $\mathcal{A}$. -/
theorem isHomogeneousMildSolution_cosine {γ δ : ℝ} {C : ℝ → (X →L[ℝ] X)}
    (hγ₁ : 1 < γ) (hγ₂ : γ < 2) (hδ₀ : 0 ≤ δ) (hC : IsFractionalCosineFamily γ δ C) (x : X) :
    IsHomogeneousMildSolution γ δ (fractionalCosineGenerator γ δ C) x (fun t ↦ C t x) :=
  isHomogeneousMildSolution_iff.mpr ⟨hC.strongCont x, fun _ ht ↦
    ⟨opRLIntegralVal_mem_domain_generator hγ₁ hγ₂ hδ₀ hC ht x,
      cosine_eq_rlKernel_add_generator_opRLIntegral hγ₁ hγ₂ hδ₀ hC ht x⟩⟩
/-- Companion fractional integral evaluation on $D(\mathcal{A})$: for $t > 0$ and
$x \in D(\mathcal{A})$, $\widetilde{I}_{0^+}^{(1 - \delta)(2 - \gamma)} (C(\cdot)x)(t) =
x + (J_t^{2 - \delta(2 - \gamma)} C)(\mathcal{A}x)$. -/
theorem hilferCompanionIntegral_cosine_eq {γ δ t : ℝ} {C : ℝ → (X →L[ℝ] X)} {x : X}
    (hγ₁ : 1 < γ) (hγ₂ : γ < 2) (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (hC : IsFractionalCosineFamily γ δ C)
    (hx : x ∈ (fractionalCosineGenerator γ δ C).domain) (ht : 0 < t) :
    hilferCompanionIntegral γ δ (fun s ↦ C s x) t =
      x + opRLIntegralVal (2 - δ * (2 - γ)) C t (fractionalCosineGenerator γ δ C ⟨x, hx⟩) := by
  let z := fractionalCosineGenerator γ δ C ⟨x, hx⟩
  rcases hδ₁.eq_or_lt with rfl | hδ_lt
  · rw [hilferCompanionIntegral_one_right,
      cosine_eq_rlKernel_add_opRLIntegral_generator hγ₁ hγ₂ hδ₀ hC ht hx,
      show γ + 1 * (2 - γ) - 1 = 1 by ring, rlKernel_one, one_smul,
      show 2 - 1 * (2 - γ) = γ by ring]
  · let μ : ℝ := (1 - δ) * (2 - γ); let ν : ℝ := γ + δ * (2 - γ) - 1
    have hμ_pos : 0 < μ := mul_pos (sub_pos.mpr hδ_lt) (sub_pos.mpr hγ₂)
    have hμ_lt : μ < 1 := hilferCompExp_lt_one hγ₁ hγ₂ hδ₀
    have hν_pos : 0 < ν := hilferSinExp_pos hγ₁ hγ₂ hδ₀
    rw [hilferCompanionIntegral_of_lt_one hγ₂ hδ_lt,
      riemannLiouvilleIntegral_congr (g := (fun s ↦ rlKernel ν s • x) +
        fun s ↦ opRLIntegralVal γ C s z) fun s hs ↦
          cosine_eq_rlKernel_add_opRLIntegral_generator hγ₁ hγ₂ hδ₀ hC hs.1 hx,
      riemannLiouvilleIntegral_add (riemannLiouvilleIntegrable_of_memWeightedContinuousOn hμ_pos
        hμ_lt ((show 1 - ν = μ by dsimp [μ, ν]; ring) ▸ memWeightedContinuousOn_rlKernel_smul x)
        ⟨ht.le, le_rfl⟩) (riemannLiouvilleIntegrable_of_memWeightedContinuousOn hμ_pos hμ_lt
        (memWeightedContinuousOn_opRLIntegralVal_cosine hγ₁ hγ₂ hδ₀ hC (zero_lt_one.trans hγ₁) t z)
        ⟨ht.le, le_rfl⟩), riemannLiouvilleIntegral_rlKernel_smul hμ_pos hν_pos ht x,
      riemannLiouvilleIntegral_opRLIntegralVal_cosine hγ₁ hγ₂ hδ₀ hC hμ_pos
        (zero_lt_one.trans hγ₁) t z, show μ + ν = 1 by dsimp [μ, ν]; ring, rlKernel_one, one_smul,
      show μ + γ = 2 - δ * (2 - γ) by dsimp [μ]; ring]
/-- First initial-value limit on $D(\mathcal{A})$: as $t \to 0^+$,
$\widetilde{I}_{0^+}^{(1 - \delta)(2 - \gamma)} (C(\cdot)x)(t) \to x$. -/
theorem tendsto_hilferCompanionIntegral_cosine {γ δ : ℝ} {C : ℝ → (X →L[ℝ] X)} {x : X}
    (hγ₁ : 1 < γ) (hγ₂ : γ < 2) (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (hC : IsFractionalCosineFamily γ δ C) (hx : x ∈ (fractionalCosineGenerator γ δ C).domain) :
    Tendsto (hilferCompanionIntegral γ δ (fun s ↦ C s x)) (𝓝[>] 0) (𝓝 x) := by
  have hpos : 0 < 2 - δ * (2 - γ) := by linarith [one_sub_mul_two_sub_pos hγ₁ hγ₂ hδ₁]
  have hlim : Tendsto (fun t ↦ x + opRLIntegralVal (2 - δ * (2 - γ)) C t
      (fractionalCosineGenerator γ δ C ⟨x, hx⟩)) (𝓝[>] 0) (𝓝 x) := by
    simpa using (tendsto_const_nhds (x := x)).add (tendsto_opRLIntegralVal_zero_of_gt_compExp hγ₁
      hγ₂ hδ₀ hC hpos (by linarith) (fractionalCosineGenerator γ δ C ⟨x, hx⟩))
  exact hlim.congr' (eventuallyEq_of_mem self_mem_nhdsWithin fun t (ht : 0 < t) ↦
    (hilferCompanionIntegral_cosine_eq hγ₁ hγ₂ hδ₀ hδ₁ hC hx ht).symm)
/-- Derivative of the companion fractional integral of $C(\cdot)x$ at $t > 0$ for
$x \in D(\mathcal{A})$. -/
theorem hasDerivAt_hilferCompanionIntegral_cosine {γ δ t : ℝ} {C : ℝ → (X →L[ℝ] X)} {x : X}
    (hγ₁ : 1 < γ) (hγ₂ : γ < 2) (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (hC : IsFractionalCosineFamily γ δ C)
    (hx : x ∈ (fractionalCosineGenerator γ δ C).domain) (ht : 0 < t) :
    HasDerivAt (hilferCompanionIntegral γ δ (fun s ↦ C s x))
      (opRLIntegralVal (1 - δ * (2 - γ)) C t (fractionalCosineGenerator γ δ C ⟨x, hx⟩)) t := by
  have hgt : 1 < 2 - δ * (2 - γ) := by linarith [one_sub_mul_two_sub_pos hγ₁ hγ₂ hδ₁]
  exact (((hasDerivAt_opRLIntegralVal_cosine hγ₁ hγ₂ hδ₀ hC hgt ht
    (fractionalCosineGenerator γ δ C ⟨x, hx⟩)).const_add x).congr_deriv
      (by rw [show 2 - δ * (2 - γ) - 1 = 1 - δ * (2 - γ) by ring])).congr_of_eventuallyEq
    (eventuallyEq_of_mem (Ioi_mem_nhds ht) fun s (hs : 0 < s) ↦
      hilferCompanionIntegral_cosine_eq hγ₁ hγ₂ hδ₀ hδ₁ hC hx hs)
/-- Second initial-value limit on $D(\mathcal{A})$: as $t \to 0^+$,
$\frac{\mathrm{d}}{\mathrm{d}t} \widetilde{I}_{0^+}^{(1 - \delta)(2 - \gamma)} (C(\cdot)x)(t)
\to 0$. -/
theorem tendsto_deriv_hilferCompanionIntegral_cosine {γ δ : ℝ} {C : ℝ → (X →L[ℝ] X)} {x : X}
    (hγ₁ : 1 < γ) (hγ₂ : γ < 2) (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (hC : IsFractionalCosineFamily γ δ C) (hx : x ∈ (fractionalCosineGenerator γ δ C).domain) :
    Tendsto (deriv (hilferCompanionIntegral γ δ (fun s ↦ C s x))) (𝓝[>] 0) (𝓝 0) :=
  (tendsto_opRLIntegralVal_zero_of_gt_compExp hγ₁ hγ₂ hδ₀ hC
    (one_sub_mul_two_sub_pos hγ₁ hγ₂ hδ₁) (by linarith)
    (fractionalCosineGenerator γ δ C ⟨x, hx⟩)).congr' <|
    eventuallyEq_of_mem self_mem_nhdsWithin fun t (ht : 0 < t) ↦
      (hasDerivAt_hilferCompanionIntegral_cosine hγ₁ hγ₂ hδ₀ hδ₁ hC hx ht).deriv.symm
/-- Type-$\delta = 0$ homogeneous strong solution theorem: for every $x \in D(\mathcal{A})$,
$t \mapsto C_{\gamma, 0}(t)x$ is a strong solution of the Riemann–Liouville Cauchy problem. -/
theorem isHomogeneousStrongSolution_cosine_zero_type {γ : ℝ} {C : ℝ → (X →L[ℝ] X)} {x : X}
    (hγ₁ : 1 < γ) (hγ₂ : γ < 2) (hC : IsFractionalCosineFamily γ 0 C)
    (hx : x ∈ (fractionalCosineGenerator γ 0 C).domain) :
    IsHomogeneousStrongSolution γ 0 (fractionalCosineGenerator γ 0 C) x (fun t ↦ C t x) := by
  let z := fractionalCosineGenerator γ 0 C ⟨x, hx⟩
  have hu_d1 : ∀ t > 0, HasDerivAt (hilferCompanionIntegral γ 0 (fun s ↦ C s x))
      (opRLIntegralVal 1 C t z) t := fun t ht ↦ by
    simpa using hasDerivAt_hilferCompanionIntegral_cosine hγ₁ hγ₂ le_rfl zero_le_one hC hx ht
  have hg_d : ∀ t > 0, HasDerivAt (fun s ↦ opRLIntegralVal 1 C s z) (C t z) t := fun t ht ↦
    (intervalIntegral.integral_hasDerivAt_right
      ((memWeightedContinuousOn_cosine hC t z).intervalIntegrable
        (hilferCompExp_lt_one hγ₁ hγ₂ le_rfl) ⟨ht.le, le_rfl⟩)
      ((hC.strongCont z).stronglyMeasurableAtFilter isOpen_Ioi t ht)
      ((hC.strongCont z).continuousAt (Ioi_mem_nhds ht))).congr_of_eventuallyEq
      (eventuallyEq_of_mem (Ioi_mem_nhds ht) fun s (hs : 0 < s) ↦ by
        rw [opRLIntegralVal_def, riemannLiouvilleIntegral_one, ← integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le hs.le])
  have hD : ∀ t > 0, hilferDerivTwo γ 0 (fun s ↦ C s x) t = C t z := fun t ht ↦ by
    rw [hilferDerivTwo_apply, zero_mul, unitalRiemannLiouvilleIntegral_zero_order,
      iteratedDeriv_succ, iteratedDeriv_one]
    exact ((eventuallyEq_of_mem (Ioi_mem_nhds ht) fun s (hs : 0 < s) ↦
      (hu_d1 s hs).deriv).deriv_eq).trans (hg_d t ht).deriv
  exact isHomogeneousStrongSolution_iff.mpr ⟨hC.strongCont x,
    contDiffOn_two_of_hasDerivAt_Ioi hu_d1 ((contDiffOn_one_iff_derivWithin
      isOpen_Ioi.uniqueDiffOn).mpr
      ⟨fun t (ht : 0 < t) ↦ (hg_d t ht).differentiableAt.differentiableWithinAt,
        (hC.strongCont z).congr fun t (ht : 0 < t) ↦ by
          rw [derivWithin_of_isOpen isOpen_Ioi ht, (hg_d t ht).deriv]⟩),
    (hC.strongCont z).congr fun t (ht : 0 < t) ↦ hD t ht,
    fun t ht ↦ ⟨cosine_mem_domain_generator hC ht hx,
      (hD t ht).trans (fractionalCosineGenerator_cosine_eq hC ht hx).symm⟩,
    tendsto_hilferCompanionIntegral_cosine hγ₁ hγ₂ le_rfl zero_le_one hC hx,
    tendsto_deriv_hilferCompanionIntegral_cosine hγ₁ hγ₂ le_rfl zero_le_one hC hx⟩
/-- Regularity criterion on $D(\mathcal{A})$ for homogeneous strong solutions: if
$x \in D(\mathcal{A})$ and $t \mapsto (J_t^{1 - \delta(2 - \gamma)} C)(\mathcal{A}x)$ is $C^1$ on
$(0, \infty)$ with $\mu$-weighted continuous derivative ($\mu < 1$), then $t \mapsto C(t)x$ is a
strong solution on $(0, \infty)$. -/
theorem isHomogeneousStrongSolution_cosine_of_contDiffOn {γ δ μ : ℝ} {C : ℝ → (X →L[ℝ] X)}
    {x : X} (hγ₁ : 1 < γ) (hγ₂ : γ < 2) (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hμ : μ < 1)
    (hC : IsFractionalCosineFamily γ δ C) (hx : x ∈ (fractionalCosineGenerator γ δ C).domain)
    (hc1 : ContDiffOn ℝ 1 (fun t ↦ opRLIntegralVal (1 - δ * (2 - γ)) C t
      (fractionalCosineGenerator γ δ C ⟨x, hx⟩)) (Ioi 0))
    (hwt : ∀ T > 0, MemWeightedContinuousOn μ 0 T
      (deriv (fun t ↦ opRLIntegralVal (1 - δ * (2 - γ)) C t
        (fractionalCosineGenerator γ δ C ⟨x, hx⟩)))) :
    IsHomogeneousStrongSolution γ δ (fractionalCosineGenerator γ δ C) x (fun t ↦ C t x) := by
  rcases hδ₀.eq_or_lt with rfl | hδ_pos
  · exact isHomogeneousStrongSolution_cosine_zero_type hγ₁ hγ₂ hC hx
  · let z := fractionalCosineGenerator γ δ C ⟨x, hx⟩
    let u := hilferCompanionIntegral γ δ (fun s ↦ C s x)
    let g := fun t ↦ opRLIntegralVal (1 - δ * (2 - γ)) C t z
    have hα_pos : 0 < δ * (2 - γ) := mul_pos hδ_pos (sub_pos.mpr hγ₂)
    have h1α_pos : 0 < 1 - δ * (2 - γ) := one_sub_mul_two_sub_pos hγ₁ hγ₂ hδ₁
    have hu_d1 : ∀ t > 0, HasDerivAt u (g t) t := fun _ ht ↦
      hasDerivAt_hilferCompanionIntegral_cosine hγ₁ hγ₂ hδ_pos.le hδ₁ hC hx ht
    have hD : ∀ t > 0, hilferDerivTwo γ δ (fun s ↦ C s x) t = C t z := fun t ht ↦ by
      rw [hilferDerivTwo_apply, unitalRiemannLiouvilleIntegral_of_pos hα_pos,
        riemannLiouvilleIntegral_congr fun s hs ↦ show iteratedDeriv 2 u s = deriv g s by
          rw [iteratedDeriv_succ, iteratedDeriv_one]
          exact (eventuallyEq_of_mem (Ioi_mem_nhds hs.1) fun τ (hτ : 0 < τ) ↦
            (hu_d1 τ hτ).deriv).deriv_eq]
      have hftc := riemannLiouvilleIntegral_riemannLiouvilleDeriv_of_tendsto (a := 0) (b := t)
        hα_pos (by linarith) (max_lt hμ (hilferCompExp_lt_one hγ₁ hγ₂ hδ_pos.le))
        ((memWeightedContinuousOn_cosine hC t z).mono_weight (le_max_right _ _))
        (fun s hs ↦ (hc1.differentiableOn one_ne_zero s hs.1).differentiableAt (Ioi_mem_nhds hs.1))
        ((hwt t ht).mono_weight (le_max_left _ _))
        (tendsto_opRLIntegralVal_zero_of_gt_compExp hγ₁ hγ₂ hδ_pos.le hC h1α_pos (by linarith) z)
        ⟨ht, le_rfl⟩
      rw [smul_zero, sub_zero] at hftc
      exact (riemannLiouvilleIntegral_congr fun _ _ ↦ rfl).trans hftc
    exact isHomogeneousStrongSolution_iff.mpr ⟨hC.strongCont x,
      contDiffOn_two_of_hasDerivAt_Ioi hu_d1 hc1,
      (hC.strongCont z).congr fun t (ht : 0 < t) ↦ hD t ht,
      fun t ht ↦ ⟨cosine_mem_domain_generator hC ht hx,
        (hD t ht).trans (fractionalCosineGenerator_cosine_eq hC ht hx).symm⟩,
      tendsto_hilferCompanionIntegral_cosine hγ₁ hγ₂ hδ_pos.le hδ₁ hC hx,
      tendsto_deriv_hilferCompanionIntegral_cosine hγ₁ hγ₂ hδ_pos.le hδ₁ hC hx⟩
/-- General-type strong solution theorem on $D(\mathcal{A}^2)$: for any $1 < \gamma < 2$,
$0 \le \delta \le 1$, and $x \in D(\mathcal{A})$ with $\mathcal{A}x \in D(\mathcal{A})$,
$t \mapsto C_{\gamma, \delta}(t)x$ is a strong solution of the homogeneous Hilfer Cauchy problem. -/
theorem isHomogeneousStrongSolution_cosine_of_mem_domain_sq {γ δ : ℝ} {C : ℝ → (X →L[ℝ] X)}
    {x : X} (hγ₁ : 1 < γ) (hγ₂ : γ < 2) (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (hC : IsFractionalCosineFamily γ δ C) (hx : x ∈ (fractionalCosineGenerator γ δ C).domain)
    (hAx : fractionalCosineGenerator γ δ C ⟨x, hx⟩ ∈ (fractionalCosineGenerator γ δ C).domain) :
    IsHomogeneousStrongSolution γ δ (fractionalCosineGenerator γ δ C) x (fun t ↦ C t x) := by
  let z := fractionalCosineGenerator γ δ C ⟨x, hx⟩
  let w := fractionalCosineGenerator γ δ C ⟨z, hAx⟩
  let p : ℝ := 1 - δ * (2 - γ); let ν : ℝ := γ + δ * (2 - γ) - 1; let μ : ℝ := (1 - δ) * (2 - γ)
  have hp_pos : 0 < p := one_sub_mul_two_sub_pos hγ₁ hγ₂ hδ₁
  have hν_pos : 0 < ν := hilferSinExp_pos hγ₁ hγ₂ hδ₀
  have hμ_lt : μ < 1 := hilferCompExp_lt_one hγ₁ hγ₂ hδ₀
  have hγ_pos : 0 < γ := zero_lt_one.trans hγ₁
  have hpγ_gt : 1 < p + γ := by dsimp [p]; linarith [hp_pos]
  have hsplit : ∀ t > 0, opRLIntegralVal p C t z =
      rlKernel γ t • z + opRLIntegralVal (p + γ) C t w := fun t ht ↦ by
    rw [opRLIntegralVal_def,
      riemannLiouvilleIntegral_congr (g := (fun s ↦ rlKernel ν s • z) +
        fun s ↦ opRLIntegralVal γ C s w) fun s hs ↦
          cosine_eq_rlKernel_add_opRLIntegral_generator hγ₁ hγ₂ hδ₀ hC hs.1 hAx,
      riemannLiouvilleIntegral_add (riemannLiouvilleIntegrable_of_memWeightedContinuousOn hp_pos
        hμ_lt ((show 1 - ν = μ by dsimp [μ, ν]; ring) ▸ memWeightedContinuousOn_rlKernel_smul z)
        ⟨ht.le, le_rfl⟩) (riemannLiouvilleIntegrable_of_memWeightedContinuousOn hp_pos hμ_lt
        (memWeightedContinuousOn_opRLIntegralVal_cosine hγ₁ hγ₂ hδ₀ hC hγ_pos t w) ⟨ht.le, le_rfl⟩),
      riemannLiouvilleIntegral_rlKernel_smul hp_pos hν_pos ht z,
      riemannLiouvilleIntegral_opRLIntegralVal_cosine hγ₁ hγ₂ hδ₀ hC hp_pos hγ_pos t w,
      show p + ν = γ by dsimp [p, ν]; ring]
  have hderiv : ∀ t > 0, HasDerivAt (fun s ↦ opRLIntegralVal p C s z)
      (rlKernel (γ - 1) t • z + opRLIntegralVal (p + γ - 1) C t w) t := fun t ht ↦ by
    have hk : HasDerivAt (fun s : ℝ ↦ rlKernel γ s • z) (rlKernel (γ - 1) t • z) t := by
      have hG : Real.Gamma (γ - 1) ≠ 0 := (Real.Gamma_pos_of_pos (sub_pos.mpr hγ₁)).ne'
      have hγ1_ne : γ - 1 ≠ 0 := (sub_pos.mpr hγ₁).ne'
      refine (((Real.hasDerivAt_rpow_const (x := t) (p := γ - 1) (Or.inl ht.ne')).div_const
        (Real.Gamma γ)).smul_const z).congr_deriv ?_
      dsimp only [rlKernel_def]; congr 1
      rw [show γ = (γ - 1) + 1 by ring, Real.Gamma_add_one hγ1_ne, add_sub_cancel_right]
      field_simp [hγ1_ne, hG]
    refine (hk.add (hasDerivAt_opRLIntegralVal_cosine hγ₁ hγ₂ hδ₀ hC hpγ_gt ht w))
      |>.congr_of_eventuallyEq
        (eventuallyEq_of_mem (Ioi_mem_nhds ht) fun s (hs : 0 < s) ↦ hsplit s hs)
  have hk_cont : ContinuousOn (fun t ↦ rlKernel (γ - 1) t • z) (Ioi 0) :=
    (((((continuousOn_id (s := Ioi 0)).rpow_const (p := γ - 1 - 1)
      fun t (ht : 0 < t) ↦ Or.inl ht.ne').div_const (Real.Gamma (γ - 1))).smul
        (continuousOn_const (c := z))).congr fun _ _ ↦ by simp [rlKernel_def])
  refine isHomogeneousStrongSolution_cosine_of_contDiffOn (μ := 2 - γ) hγ₁ hγ₂ hδ₀ hδ₁ (by linarith)
    hC hx ((contDiffOn_one_iff_derivWithin isOpen_Ioi.uniqueDiffOn).mpr
      ⟨fun t (ht : 0 < t) ↦ (hderiv t ht).differentiableAt.differentiableWithinAt,
        (hk_cont.add (continuousOn_opRLIntegralVal_cosine hγ₁ hγ₂ hδ₀ hC
          (sub_pos.mpr hpγ_gt) w)).congr fun t (ht : 0 < t) ↦ by
            rw [derivWithin_of_isOpen isOpen_Ioi ht, (hderiv t ht).deriv]; rfl⟩)
    fun T _ ↦ (((show 1 - (γ - 1) = 2 - γ by ring) ▸
      memWeightedContinuousOn_rlKernel_smul (ν := γ - 1) (t := T) z).add
      ((memWeightedContinuousOn_opRLIntegralVal_cosine hγ₁ hγ₂ hδ₀ hC (sub_pos.mpr hpγ_gt) T w)
        |>.mono_weight (by nlinarith))).congr fun t ht ↦ (hderiv t ht.1).deriv.symm
end HomogeneousSolutions

/-! ### Companion Caputo Solution Operator -/

section CompanionCaputoOperator
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Companion Caputo solution operator family $S_\gamma(t) =
\widetilde{I}_{0^+}^{(1 - \delta)(2 - \gamma)} C(t)$ for $t > 0$, with $S_\gamma(t) = I_X$ for
$t \le 0$. -/
noncomputable def rlCosineCLM (γ δ : ℝ) (C : ℝ → (X →L[ℝ] X)) (t : ℝ) : X →L[ℝ] X := by
  classical
  exact if t ≤ 0 then ContinuousLinearMap.id ℝ X
    else if δ = 1 then C t else opRLIntegralCLM ((1 - δ) * (2 - γ)) C t
lemma rlCosineCLM_def (γ δ : ℝ) (C : ℝ → (X →L[ℝ] X)) (t : ℝ) :
    rlCosineCLM γ δ C t = by
      classical
      exact if t ≤ 0 then ContinuousLinearMap.id ℝ X
        else if δ = 1 then C t else opRLIntegralCLM ((1 - δ) * (2 - γ)) C t := rfl
@[simp, grind =] theorem rlCosineCLM_zero (γ δ : ℝ) (C : ℝ → (X →L[ℝ] X)) :
    rlCosineCLM γ δ C 0 = ContinuousLinearMap.id ℝ X := by classical simp [rlCosineCLM_def]

variable [CompleteSpace X]

/-- Pointwise evaluation of `rlCosineCLM` on $(0, \infty)$ agrees with `hilferCompanionIntegral`. -/
theorem rlCosineCLM_apply_pos {γ δ t : ℝ} {C : ℝ → (X →L[ℝ] X)}
    (hγ₁ : 1 < γ) (hγ₂ : γ < 2) (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (hC : IsFractionalCosineFamily γ δ C) (ht : 0 < t) (x : X) :
    rlCosineCLM γ δ C t x = hilferCompanionIntegral γ δ (fun s ↦ C s x) t := by
  classical
  rw [rlCosineCLM_def, ite_eq_right_iff.mpr fun h ↦ (h.not_gt ht).elim]
  rcases hδ₁.eq_or_lt with rfl | hδ_lt
  · simp [hilferCompanionIntegral_one_right]
  · rw [ite_eq_right_iff.mpr fun h ↦ (hδ_lt.ne h).elim,
      opRLIntegralCLM_cosine_apply hγ₁ hγ₂ hδ₀ hC
        (mul_pos (sub_pos.mpr hδ_lt) (sub_pos.mpr hγ₂)) t x,
      hilferCompanionIntegral_of_lt_one hγ₂ hδ_lt, opRLIntegralVal_def]
/-- Strong continuity of $\{S_\gamma(t)\}_{t \ge 0}$ on $[0, \infty)$, including
$\lim_{t \to 0^+} S_\gamma(t)x = x$. -/
theorem continuousOn_rlCosineCLM {γ δ : ℝ} {C : ℝ → (X →L[ℝ] X)}
    (hγ₁ : 1 < γ) (hγ₂ : γ < 2) (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (hC : IsFractionalCosineFamily γ δ C) (x : X) :
    ContinuousOn (fun t ↦ rlCosineCLM γ δ C t x) (Ici 0) := by
  intro t (ht : 0 ≤ t); rcases ht.eq_or_lt with rfl | ht0
  · rw [show Ici (0 : ℝ) = insert 0 (Ioi 0) from Set.ext fun s ↦ by
        simp only [mem_Ici, mem_insert_iff, mem_Ioi]
        exact le_iff_eq_or_lt.trans ⟨fun h ↦ h.imp Eq.symm id, fun h ↦ h.imp Eq.symm id⟩,
      continuousWithinAt_insert_self, ContinuousWithinAt, rlCosineCLM_zero,
      ContinuousLinearMap.id_apply]
    rcases hδ₁.eq_or_lt with rfl | hδ_lt
    · have h0 : Tendsto (fun t ↦ C t x) (𝓝[>] 0) (𝓝 x) := by
        have h1 := (hC.initLimit x).congr' (eventuallyEq_of_mem self_mem_nhdsWithin fun t _ ↦ by
          rw [show 2 - γ - 1 * (2 - γ) = 0 by ring, Real.rpow_zero, one_smul])
        rwa [show γ + 1 * (2 - γ) - 1 = 1 by ring, Real.Gamma_one, inv_one, one_smul] at h1
      exact h0.congr' (eventuallyEq_of_mem self_mem_nhdsWithin fun t (ht : 0 < t) ↦ by
        rw [rlCosineCLM_apply_pos hγ₁ hγ₂ hδ₀ le_rfl hC ht x, hilferCompanionIntegral_one_right])
    · have h0 : Tendsto (fun s ↦ opRLIntegralVal ((1 - δ) * (2 - γ)) C s x) (𝓝[>] 0) (𝓝 x) := by
        simpa [show (1 - δ) * (2 - γ) + γ + δ * (2 - γ) - 1 = 1 by ring,
          show 2 - (1 - δ) * (2 - γ) - γ - δ * (2 - γ) = 0 by ring] using
          tendsto_rpow_smul_opRLIntegralVal_cosine hγ₁ hγ₂ hδ₀ hC
            (mul_pos (sub_pos.mpr hδ_lt) (sub_pos.mpr hγ₂)) x
      exact h0.congr' (eventuallyEq_of_mem self_mem_nhdsWithin fun t (ht : 0 < t) ↦ by
        rw [rlCosineCLM_apply_pos hγ₁ hγ₂ hδ₀ hδ₁ hC ht x,
          hilferCompanionIntegral_of_lt_one hγ₂ hδ_lt, opRLIntegralVal_def])
  · refine (ContinuousOn.continuousAt ?_ (Ioi_mem_nhds ht0)).continuousWithinAt
    rcases hδ₁.eq_or_lt with rfl | hδ_lt
    · exact (hC.strongCont x).congr fun s (hs : 0 < s) ↦ by
        rw [rlCosineCLM_apply_pos hγ₁ hγ₂ hδ₀ le_rfl hC hs x, hilferCompanionIntegral_one_right]
    · exact (continuousOn_opRLIntegralVal_cosine hγ₁ hγ₂ hδ₀ hC
        (mul_pos (sub_pos.mpr hδ_lt) (sub_pos.mpr hγ₂)) x).congr fun s (hs : 0 < s) ↦ by
        dsimp only; rw [rlCosineCLM_apply_pos hγ₁ hγ₂ hδ₀ hδ₁ hC hs x,
          hilferCompanionIntegral_of_lt_one hγ₂ hδ_lt, opRLIntegralVal_def]
private lemma rlCosineCLM_mem_and_apply {γ δ t : ℝ} {C : ℝ → (X →L[ℝ] X)} {x : X}
    (hγ₁ : 1 < γ) (hγ₂ : γ < 2) (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (hC : IsFractionalCosineFamily γ δ C) (ht : 0 ≤ t)
    (hx : x ∈ (fractionalCosineGenerator γ δ C).domain) :
    ∃ hm : rlCosineCLM γ δ C t x ∈ (fractionalCosineGenerator γ δ C).domain,
      fractionalCosineGenerator γ δ C ⟨rlCosineCLM γ δ C t x, hm⟩ =
        rlCosineCLM γ δ C t (fractionalCosineGenerator γ δ C ⟨x, hx⟩) := by
  rcases ht.eq_or_lt with rfl | ht0
  · exact ⟨by simpa using hx, by simp⟩
  · rcases hδ₁.eq_or_lt with rfl | hδ_lt
    · have h1 : ∀ u, rlCosineCLM γ 1 C t u = C t u := fun u ↦ by
        rw [rlCosineCLM_apply_pos hγ₁ hγ₂ hδ₀ le_rfl hC ht0 u, hilferCompanionIntegral_one_right]
      refine ⟨(h1 x).symm ▸ cosine_mem_domain_generator hC ht0 hx, ?_⟩
      rw [h1 (fractionalCosineGenerator γ 1 C ⟨x, hx⟩),
        ← fractionalCosineGenerator_cosine_eq hC ht0 hx]; congr 1; ext; exact h1 x
    · have hμ_pos : 0 < (1 - δ) * (2 - γ) := mul_pos (sub_pos.mpr hδ_lt) (sub_pos.mpr hγ₂)
      have h1 : ∀ u, rlCosineCLM γ δ C t u = opRLIntegralVal ((1 - δ) * (2 - γ)) C t u := fun u ↦ by
        rw [rlCosineCLM_apply_pos hγ₁ hγ₂ hδ₀ hδ₁ hC ht0 u,
          hilferCompanionIntegral_of_lt_one hγ₂ hδ_lt, opRLIntegralVal_def]
      obtain ⟨hm, happ⟩ := opRLIntegralVal_mem_and_apply_of_isClosed
        (isClosed_fractionalCosineGenerator hγ₁ hγ₂ hδ₀ hC) hx
        (fun s hs ↦ ⟨cosine_mem_domain_generator hC hs.1 hx,
          fractionalCosineGenerator_cosine_eq hC hs.1 hx⟩)
        (riemannLiouvilleIntegrable_cosine hγ₁ hγ₂ hδ₀ hC hμ_pos t x)
        (riemannLiouvilleIntegrable_cosine hγ₁ hγ₂ hδ₀ hC hμ_pos t _)
      refine ⟨(h1 x).symm ▸ hm, ?_⟩
      rw [h1 (fractionalCosineGenerator γ δ C ⟨x, hx⟩), ← happ]; congr 1; ext; exact h1 x
/-- Domain invariance of `rlCosineCLM`: for $t \ge 0$ and $x \in D(\mathcal{A})$,
$S_\gamma(t)x \in D(\mathcal{A})$. -/
theorem rlCosineCLM_mem_domain {γ δ t : ℝ} {C : ℝ → (X →L[ℝ] X)} {x : X}
    (hγ₁ : 1 < γ) (hγ₂ : γ < 2) (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (hC : IsFractionalCosineFamily γ δ C) (ht : 0 ≤ t)
    (hx : x ∈ (fractionalCosineGenerator γ δ C).domain) :
    rlCosineCLM γ δ C t x ∈ (fractionalCosineGenerator γ δ C).domain :=
  (rlCosineCLM_mem_and_apply hγ₁ hγ₂ hδ₀ hδ₁ hC ht hx).1
/-- Generator commutation with `rlCosineCLM`: for $t \ge 0$ and $x \in D(\mathcal{A})$,
$\mathcal{A} S_\gamma(t)x = S_\gamma(t) \mathcal{A}x$. -/
theorem generator_rlCosineCLM {γ δ t : ℝ} {C : ℝ → (X →L[ℝ] X)} {x : X}
    (hγ₁ : 1 < γ) (hγ₂ : γ < 2) (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (hC : IsFractionalCosineFamily γ δ C) (ht : 0 ≤ t)
    (hx : x ∈ (fractionalCosineGenerator γ δ C).domain) :
    fractionalCosineGenerator γ δ C
        ⟨rlCosineCLM γ δ C t x, rlCosineCLM_mem_domain hγ₁ hγ₂ hδ₀ hδ₁ hC ht hx⟩ =
      rlCosineCLM γ δ C t (fractionalCosineGenerator γ δ C ⟨x, hx⟩) :=
  (rlCosineCLM_mem_and_apply hγ₁ hγ₂ hδ₀ hδ₁ hC ht hx).2
/-- Volterra integral identity for `rlCosineCLM`: for $t > 0$ and $x \in D(\mathcal{A})$,
$S_\gamma(t)x = x + (J_t^\gamma S_\gamma)(\mathcal{A}x)$. -/
theorem rlCosineCLM_integral_eq {γ δ t : ℝ} {C : ℝ → (X →L[ℝ] X)} {x : X}
    (hγ₁ : 1 < γ) (hγ₂ : γ < 2) (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (hC : IsFractionalCosineFamily γ δ C)
    (hx : x ∈ (fractionalCosineGenerator γ δ C).domain) (ht : 0 < t) :
    rlCosineCLM γ δ C t x = x + opRLIntegralVal γ (rlCosineCLM γ δ C) t
      (fractionalCosineGenerator γ δ C ⟨x, hx⟩) := by
  let z := fractionalCosineGenerator γ δ C ⟨x, hx⟩
  rw [rlCosineCLM_apply_pos hγ₁ hγ₂ hδ₀ hδ₁ hC ht x,
    hilferCompanionIntegral_cosine_eq hγ₁ hγ₂ hδ₀ hδ₁ hC hx ht]
  congr 1; change opRLIntegralVal (2 - δ * (2 - γ)) C t z =
    riemannLiouvilleIntegral γ 0 (fun s ↦ rlCosineCLM γ δ C s z) t
  rw [riemannLiouvilleIntegral_congr fun s hs ↦ rlCosineCLM_apply_pos hγ₁ hγ₂ hδ₀ hδ₁ hC hs.1 z]
  rcases hδ₁.eq_or_lt with rfl | hδ_lt
  · rw [show 2 - 1 * (2 - γ) = γ by ring, opRLIntegralVal_def]
    exact riemannLiouvilleIntegral_congr fun s _ ↦
      (hilferCompanionIntegral_one_right γ (fun τ ↦ C τ z) s).symm
  · rw [riemannLiouvilleIntegral_congr (g := fun s ↦ opRLIntegralVal ((1 - δ) * (2 - γ)) C s z)
        fun s _ ↦ hilferCompanionIntegral_of_lt_one hγ₂ hδ_lt (fun τ ↦ C τ z) s,
      riemannLiouvilleIntegral_opRLIntegralVal_cosine hγ₁ hγ₂ hδ₀ hC (zero_lt_one.trans hγ₁)
        (mul_pos (sub_pos.mpr hδ_lt) (sub_pos.mpr hγ₂)) t z,
      show γ + (1 - δ) * (2 - γ) = 2 - δ * (2 - γ) by ring]
/-- The companion family `rlCosineCLM γ δ C` is a Caputo ($\delta = 1$) Hilfer solution operator
for the generator $\mathcal{A}$ of $C$. -/
theorem isHilferSolutionOperator_rlCosineCLM {γ δ : ℝ} {C : ℝ → (X →L[ℝ] X)}
    (hγ₁ : 1 < γ) (hγ₂ : γ < 2) (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (hC : IsFractionalCosineFamily γ δ C) :
    IsHilferSolutionOperator γ 1 (fractionalCosineGenerator γ δ C) (rlCosineCLM γ δ C) := by
  refine isHilferSolutionOperator_iff.mpr ⟨fun x ↦
    (continuousOn_rlCosineCLM hγ₁ hγ₂ hδ₀ hδ₁ hC x).mono Ioi_subset_Ici_self, fun x ↦ ?_,
    fun t ht x ↦ ⟨rlCosineCLM_mem_domain hγ₁ hγ₂ hδ₀ hδ₁ hC ht.le x.2,
      generator_rlCosineCLM hγ₁ hγ₂ hδ₀ hδ₁ hC ht.le x.2⟩, fun t ht x ↦ by
      rw [show γ + 1 * (2 - γ) - 1 = 1 by ring, rlKernel_one, one_smul]
      exact rlCosineCLM_integral_eq hγ₁ hγ₂ hδ₀ hδ₁ hC x.2 ht⟩
  have hc := continuousOn_rlCosineCLM hγ₁ hγ₂ hδ₀ hδ₁ hC x 0 le_rfl
  rw [ContinuousWithinAt, rlCosineCLM_zero, ContinuousLinearMap.id_apply] at hc
  refine (hc.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)).congr'
    (eventuallyEq_of_mem self_mem_nhdsWithin fun t _ ↦ ?_)
  rw [show γ + 1 * (2 - γ) - 1 = 1 by ring, show 2 - γ - 1 * (2 - γ) = 0 by ring,
    Real.Gamma_one, Real.rpow_zero, mul_one, one_smul]
end CompanionCaputoOperator

/-! ### Associated General Fractional Sine Family and Two-Datum Mild Solutions -/

section FractionalSineFamily
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- Agreement of `opRLIntegralCLM 1 C t x` with `associatedSineFamilyVal C t x` for all $t$. -/
theorem opRLIntegralCLM_one_apply_eq_associatedSineFamilyVal {γ δ t : ℝ} {C : ℝ → (X →L[ℝ] X)}
    (hγ₁ : 1 < γ) (hγ₂ : γ < 2) (hδ₀ : 0 ≤ δ) (hC : IsFractionalCosineFamily γ δ C) (x : X) :
    opRLIntegralCLM 1 C t x = associatedSineFamilyVal C t x := by
  rw [opRLIntegralCLM_cosine_apply hγ₁ hγ₂ hδ₀ hC zero_lt_one t x, opRLIntegralVal_def,
    riemannLiouvilleIntegral_one, ← integral_Ioc_eq_integral_Ioo, associatedSineFamilyVal_def]
private lemma sine_opRLIntegralVal_mem_and_apply {γ δ t : ℝ} {C : ℝ → (X →L[ℝ] X)}
    (hγ₁ : 1 < γ) (hγ₂ : γ < 2) (hδ₀ : 0 ≤ δ) (hC : IsFractionalCosineFamily γ δ C)
    (ht : 0 < t) (x : X) :
    ∃ hm : opRLIntegralVal γ (opRLIntegralCLM 1 C) t x ∈ (fractionalCosineGenerator γ δ C).domain,
      fractionalCosineGenerator γ δ C ⟨opRLIntegralVal γ (opRLIntegralCLM 1 C) t x, hm⟩ =
        opRLIntegralCLM 1 C t x - rlKernel (γ + δ * (2 - γ)) t • x := by
  have hγ_pos : 0 < γ := zero_lt_one.trans hγ₁
  have hμ_lt : (1 - δ) * (2 - γ) < 1 := hilferCompExp_lt_one hγ₁ hγ₂ hδ₀
  have hν_pos : 0 < γ + δ * (2 - γ) - 1 := hilferSinExp_pos hγ₁ hγ₂ hδ₀
  have hk_mem : MemWeightedContinuousOn ((1 - δ) * (2 - γ)) 0 t
      (fun τ ↦ rlKernel (γ + δ * (2 - γ) - 1) τ • x) :=
    (show 1 - (γ + δ * (2 - γ) - 1) = (1 - δ) * (2 - γ) by ring) ▸
      memWeightedContinuousOn_rlKernel_smul x
  obtain ⟨hm, happ⟩ := setIntegral_mem_and_apply_of_isClosed
    (isClosed_fractionalCosineGenerator hγ₁ hγ₂ hδ₀ hC) measurableSet_Ioo
    (fun τ hτ ↦ ⟨opRLIntegralVal_mem_domain_generator hγ₁ hγ₂ hδ₀ hC hτ.1 x,
      fractionalCosineGenerator_opRLIntegralVal hγ₁ hγ₂ hδ₀ hC hτ.1 x⟩)
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le).mp
      ((memWeightedContinuousOn_opRLIntegralVal_cosine hγ₁ hγ₂ hδ₀ hC hγ_pos t x).intervalIntegrable
        hμ_lt ⟨ht.le, le_rfl⟩))
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le).mp
      (((memWeightedContinuousOn_cosine hC t x).sub hk_mem).intervalIntegrable hμ_lt
        ⟨ht.le, le_rfl⟩))
  have hval : opRLIntegralVal γ (opRLIntegralCLM 1 C) t x =
      ∫ τ in Ioo 0 t, opRLIntegralVal γ C τ x := by
    rw [opRLIntegralVal_opRLIntegralCLM_cosine hγ₁ hγ₂ hδ₀ hC hγ_pos zero_lt_one t x, add_comm,
      ← riemannLiouvilleIntegral_opRLIntegralVal_cosine hγ₁ hγ₂ hδ₀ hC zero_lt_one hγ_pos t x,
      riemannLiouvilleIntegral_one]
  refine ⟨hval ▸ hm, ?_⟩
  have harg : (⟨opRLIntegralVal γ (opRLIntegralCLM 1 C) t x, hval ▸ hm⟩ :
      (fractionalCosineGenerator γ δ C).domain) = ⟨_, hm⟩ := by ext; exact hval
  rw [harg, happ, integral_sub ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le).mp
      ((memWeightedContinuousOn_cosine hC t x).intervalIntegrable hμ_lt ⟨ht.le, le_rfl⟩))
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le).mp
        (hk_mem.intervalIntegrable hμ_lt ⟨ht.le, le_rfl⟩)),
    ← riemannLiouvilleIntegral_one 0 (fun τ ↦ C τ x) t, ← opRLIntegralVal_def,
    ← opRLIntegralCLM_cosine_apply hγ₁ hγ₂ hδ₀ hC zero_lt_one t x,
    ← riemannLiouvilleIntegral_one 0 (fun τ ↦ rlKernel (γ + δ * (2 - γ) - 1) τ • x) t,
    riemannLiouvilleIntegral_rlKernel_smul zero_lt_one hν_pos ht x,
    show 1 + (γ + δ * (2 - γ) - 1) = γ + δ * (2 - γ) by ring]
/-- Domain membership of $(J_t^\gamma S_{\gamma, \delta})(x)$ for all $t > 0$ and $x \in X$. -/
theorem sine_opRLIntegralVal_mem_domain_generator {γ δ t : ℝ} {C : ℝ → (X →L[ℝ] X)}
    (hγ₁ : 1 < γ) (hγ₂ : γ < 2) (hδ₀ : 0 ≤ δ) (hC : IsFractionalCosineFamily γ δ C)
    (ht : 0 < t) (x : X) :
    opRLIntegralVal γ (opRLIntegralCLM 1 C) t x ∈ (fractionalCosineGenerator γ δ C).domain :=
  (sine_opRLIntegralVal_mem_and_apply hγ₁ hγ₂ hδ₀ hC ht x).1
/-- Volterra generator identity for the associated fractional sine family:
$S_{\gamma, \delta}(t)x = g_{\gamma + \delta(2 - \gamma)}(t) x +
\mathcal{A} (J_t^\gamma S_{\gamma, \delta})(x)$ for $t > 0$. -/
theorem sine_eq_rlKernel_add_generator_opRLIntegral {γ δ t : ℝ} {C : ℝ → (X →L[ℝ] X)}
    (hγ₁ : 1 < γ) (hγ₂ : γ < 2) (hδ₀ : 0 ≤ δ) (hC : IsFractionalCosineFamily γ δ C)
    (ht : 0 < t) (x : X) :
    opRLIntegralCLM 1 C t x = rlKernel (γ + δ * (2 - γ)) t • x +
      fractionalCosineGenerator γ δ C ⟨opRLIntegralVal γ (opRLIntegralCLM 1 C) t x,
        sine_opRLIntegralVal_mem_domain_generator hγ₁ hγ₂ hδ₀ hC ht x⟩ := by
  rw [(sine_opRLIntegralVal_mem_and_apply hγ₁ hγ₂ hδ₀ hC ht x).2, add_sub_cancel]
private lemma generator_sine_opRLIntegralVal_of_mem_domain {γ δ t : ℝ} {C : ℝ → (X →L[ℝ] X)}
    {x : X} (hγ₁ : 1 < γ) (hγ₂ : γ < 2) (hδ₀ : 0 ≤ δ) (hC : IsFractionalCosineFamily γ δ C)
    (ht : 0 < t) (hx : x ∈ (fractionalCosineGenerator γ δ C).domain) :
    fractionalCosineGenerator γ δ C ⟨opRLIntegralVal γ (opRLIntegralCLM 1 C) t x,
        sine_opRLIntegralVal_mem_domain_generator hγ₁ hγ₂ hδ₀ hC ht x⟩ =
      opRLIntegralVal γ (opRLIntegralCLM 1 C) t (fractionalCosineGenerator γ δ C ⟨x, hx⟩) := by
  have hγ_pos : 0 < γ := zero_lt_one.trans hγ₁
  obtain ⟨hm, happ⟩ := opRLIntegralVal_mem_and_apply_of_isClosed (α := γ + 1) (t := t)
    (isClosed_fractionalCosineGenerator hγ₁ hγ₂ hδ₀ hC) hx
    (fun τ hτ ↦ ⟨cosine_mem_domain_generator hC hτ.1 hx,
      fractionalCosineGenerator_cosine_eq hC hτ.1 hx⟩)
    (riemannLiouvilleIntegrable_cosine hγ₁ hγ₂ hδ₀ hC (by linarith) t x)
    (riemannLiouvilleIntegrable_cosine hγ₁ hγ₂ hδ₀ hC (by linarith) t _)
  have harg : (⟨opRLIntegralVal γ (opRLIntegralCLM 1 C) t x,
        sine_opRLIntegralVal_mem_domain_generator hγ₁ hγ₂ hδ₀ hC ht x⟩ :
      (fractionalCosineGenerator γ δ C).domain) = ⟨_, hm⟩ := by
    ext; exact opRLIntegralVal_opRLIntegralCLM_cosine hγ₁ hγ₂ hδ₀ hC hγ_pos zero_lt_one t x
  rw [harg, happ]
  exact (opRLIntegralVal_opRLIntegralCLM_cosine hγ₁ hγ₂ hδ₀ hC hγ_pos zero_lt_one t _).symm
/-- If $\mathcal{A}$ generates a general fractional cosine family $C$, then $S(t) = J_t^1 C$ is a
general fractional sine family of the same order $\gamma$ and type $\delta$. -/
theorem isFractionalSineFamily_opRLIntegralCLM_one {γ δ : ℝ} {C : ℝ → (X →L[ℝ] X)}
    (hγ₁ : 1 < γ) (hγ₂ : γ < 2) (hδ₀ : 0 ≤ δ) (hC : IsFractionalCosineFamily γ δ C) :
    IsFractionalSineFamily γ δ (opRLIntegralCLM 1 C) := by
  have hγ_pos : 0 < γ := zero_lt_one.trans hγ₁
  have hμ_lt : (1 - δ) * (2 - γ) < 1 := hilferCompExp_lt_one hγ₁ hγ₂ hδ₀
  refine isFractionalSineFamily_iff.mpr ⟨fun x t (ht : 0 ≤ t) ↦ ?_, opRLIntegralCLM_zero 1 C,
    fun y ↦ by
      simpa [opRLIntegralCLM_cosine_apply hγ₁ hγ₂ hδ₀ hC zero_lt_one, smul_smul,
        show 1 + γ + δ * (2 - γ) - 1 = γ + δ * (2 - γ) by ring,
        show 2 - 1 - γ - δ * (2 - γ) = 1 - γ - δ * (2 - γ) by ring] using
        tendsto_rpow_smul_opRLIntegralVal_cosine hγ₁ hγ₂ hδ₀ hC zero_lt_one y,
    fun t s ht hs ↦ ?_, fun t s ht hs x ↦ ?_⟩
  · exact (((continuousOn_Icc_riemannLiouvilleIntegral_of_lt zero_lt_one hμ_lt hμ_lt
        (memWeightedContinuousOn_cosine hC (t + 1) x)).congr fun τ _ ↦
          opRLIntegralCLM_cosine_apply hγ₁ hγ₂ hδ₀ hC zero_lt_one τ x) t ⟨ht, by linarith⟩)
      |>.mono_of_mem_nhdsWithin <| mem_of_superset (inter_mem
        (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (lt_add_one t))) self_mem_nhdsWithin)
        fun τ hτ ↦ ⟨hτ.2, hτ.1.le⟩
  · ext x; simp only [ContinuousLinearMap.comp_apply, opRLIntegralCLM_cosine_apply hγ₁ hγ₂ hδ₀ hC
      zero_lt_one t, opRLIntegralVal_def, riemannLiouvilleIntegral_one]
    rw [← (opRLIntegralCLM 1 C s).integral_comp_comm
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le).mp
        ((memWeightedContinuousOn_cosine hC t x).intervalIntegrable hμ_lt ⟨ht.le, le_rfl⟩))]
    refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
    simp only [opRLIntegralCLM_cosine_apply hγ₁ hγ₂ hδ₀ hC zero_lt_one, opRLIntegralVal_def,
      riemannLiouvilleIntegral_one]
    rw [← (C τ).integral_comp_comm ((intervalIntegrable_iff_integrableOn_Ioo_of_le hs.le).mp
      ((memWeightedContinuousOn_cosine hC s x).intervalIntegrable hμ_lt ⟨hs.le, le_rfl⟩))]
    exact setIntegral_congr_fun measurableSet_Ioo fun σ hσ ↦
      DFunLike.congr_fun (hC.comm hτ.1 hσ.1) x
  · have hz := sine_opRLIntegralVal_mem_domain_generator hγ₁ hγ₂ hδ₀ hC ht x
    have h2 := sine_eq_rlKernel_add_generator_opRLIntegral hγ₁ hγ₂ hδ₀ hC hs
      (opRLIntegralVal γ (opRLIntegralCLM 1 C) t x)
    rw [generator_sine_opRLIntegralVal_of_mem_domain hγ₁ hγ₂ hδ₀ hC hs hz,
      (sine_opRLIntegralVal_mem_and_apply hγ₁ hγ₂ hδ₀ hC ht x).2,
      opRLIntegralVal_opRLIntegralCLM_cosine hγ₁ hγ₂ hδ₀ hC hγ_pos zero_lt_one s,
      opRLIntegralVal_map_sub
        (riemannLiouvilleIntegrable_cosine hγ₁ hγ₂ hδ₀ hC (by linarith) s _)
        (riemannLiouvilleIntegrable_cosine hγ₁ hγ₂ hδ₀ hC (by linarith) s _),
      opRLIntegralVal_map_smul,
      ← opRLIntegralVal_opRLIntegralCLM_cosine hγ₁ hγ₂ hδ₀ hC hγ_pos zero_lt_one s,
      ← opRLIntegralVal_opRLIntegralCLM_cosine hγ₁ hγ₂ hδ₀ hC hγ_pos zero_lt_one s] at h2
    exact sub_eq_sub_iff_add_eq_add.mpr (by rw [h2]; abel)
/-- Sine-family generator characterization: $x \in D(\mathcal{A})$ with $\mathcal{A}x = y$ iff
$\Gamma(2\gamma + \delta(2 - \gamma))\, t^{1 - 2\gamma - \delta(2 - \gamma)}
(S_{\gamma, \delta}(t)x - g_{\gamma + \delta(2 - \gamma)}(t)x) \to y$ as $t \to 0^+$. -/
theorem mem_domain_generator_iff_tendsto_sine {γ δ : ℝ} {C : ℝ → (X →L[ℝ] X)} {x y : X}
    (hγ₁ : 1 < γ) (hγ₂ : γ < 2) (hδ₀ : 0 ≤ δ) (hC : IsFractionalCosineFamily γ δ C) :
    (∃ hx : x ∈ (fractionalCosineGenerator γ δ C).domain,
        fractionalCosineGenerator γ δ C ⟨x, hx⟩ = y) ↔
      Tendsto (fun t ↦ Real.Gamma (2 * γ + δ * (2 - γ)) • t ^ (1 - 2 * γ - δ * (2 - γ)) •
        (opRLIntegralCLM 1 C t x - rlKernel (γ + δ * (2 - γ)) t • x)) (𝓝[>] 0) (𝓝 y) := by
  have hlim_J : ∀ z : X, Tendsto (fun t ↦ Real.Gamma (2 * γ + δ * (2 - γ)) •
      t ^ (1 - 2 * γ - δ * (2 - γ)) • opRLIntegralVal γ (opRLIntegralCLM 1 C) t z)
      (𝓝[>] 0) (𝓝 z) := fun z ↦ by
    simpa [opRLIntegralVal_opRLIntegralCLM_cosine hγ₁ hγ₂ hδ₀ hC (zero_lt_one.trans hγ₁)
        zero_lt_one, show γ + 1 + γ + δ * (2 - γ) - 1 = 2 * γ + δ * (2 - γ) by ring,
      show 2 - (γ + 1) - γ - δ * (2 - γ) = 1 - 2 * γ - δ * (2 - γ) by ring] using
      tendsto_rpow_smul_opRLIntegralVal_cosine hγ₁ hγ₂ hδ₀ hC (by linarith : 0 < γ + 1) z
  refine ⟨fun ⟨hx, hy⟩ ↦ hy ▸ (hlim_J (fractionalCosineGenerator γ δ C ⟨x, hx⟩)).congr'
    (eventuallyEq_of_mem self_mem_nhdsWithin fun t (ht : 0 < t) ↦ by
      rw [← generator_sine_opRLIntegralVal_of_mem_domain hγ₁ hγ₂ hδ₀ hC ht hx,
        (sine_opRLIntegralVal_mem_and_apply hγ₁ hγ₂ hδ₀ hC ht x).2]), fun hlim ↦ ?_⟩
  have : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  refine graph_mem_extract <| (isClosed_fractionalCosineGenerator hγ₁ hγ₂ hδ₀ hC).mem_of_tendsto
    ((hlim_J x).prodMk_nhds hlim) (eventually_of_mem self_mem_nhdsWithin fun t (ht : 0 < t) ↦ ?_)
  let c : ℝ := Real.Gamma (2 * γ + δ * (2 - γ)) * t ^ (1 - 2 * γ - δ * (2 - γ))
  exact ((fractionalCosineGenerator γ δ C).mem_graph_iff).mpr
    ⟨c • ⟨opRLIntegralVal γ (opRLIntegralCLM 1 C) t x,
      sine_opRLIntegralVal_mem_domain_generator hγ₁ hγ₂ hδ₀ hC ht x⟩, by simp [c, smul_smul], by
      rw [(fractionalCosineGenerator γ δ C).map_smul,
        (sine_opRLIntegralVal_mem_and_apply hγ₁ hγ₂ hδ₀ hC ht x).2]; simp [c, smul_smul]⟩
/-- For all $x, y \in X$, $t \mapsto C(t)x + S_{\gamma, \delta}(t)y$ is a mild solution of the
two-datum homogeneous Hilfer Cauchy problem on $(0, \infty)$. -/
theorem isTwoTermMildSolution_cosine_add_sine {γ δ : ℝ} {C : ℝ → (X →L[ℝ] X)}
    (hγ₁ : 1 < γ) (hγ₂ : γ < 2) (hδ₀ : 0 ≤ δ) (hC : IsFractionalCosineFamily γ δ C) (x y : X) :
    IsTwoTermMildSolution γ δ (fractionalCosineGenerator γ δ C) x y
      (fun t ↦ C t x + associatedSineFamilyVal C t y) := by
  have hγ_pos : 0 < γ := zero_lt_one.trans hγ₁
  have hS := isFractionalSineFamily_opRLIntegralCLM_one hγ₁ hγ₂ hδ₀ hC
  have hS_fun : (fun t ↦ associatedSineFamilyVal C t y) = fun t ↦ opRLIntegralCLM 1 C t y :=
    funext fun _ ↦ (opRLIntegralCLM_one_apply_eq_associatedSineFamilyVal hγ₁ hγ₂ hδ₀ hC y).symm
  refine isTwoTermMildSolution_iff.mpr
    ⟨(hC.strongCont x).add (hS_fun ▸ (hS.1 y).mono Ioi_subset_Ici_self), fun t ht ↦ ?_⟩
  have hadd : riemannLiouvilleIntegral γ 0 (fun s ↦ C s x + associatedSineFamilyVal C s y) t =
      opRLIntegralVal γ C t x + opRLIntegralVal γ (opRLIntegralCLM 1 C) t y := by
    rw [show (fun s ↦ C s x + associatedSineFamilyVal C s y) =
        (fun s ↦ C s x) + (fun s ↦ associatedSineFamilyVal C s y) from rfl,
      riemannLiouvilleIntegral_add (riemannLiouvilleIntegrable_cosine hγ₁ hγ₂ hδ₀ hC hγ_pos t x)
        (hS_fun ▸ ContinuousOn.riemannLiouvilleIntegrable hγ_pos ((hS.1 y).mono fun _ h ↦ h.1)),
      hS_fun, opRLIntegralVal_def, opRLIntegralVal_def]
  have hm1 := opRLIntegralVal_mem_domain_generator hγ₁ hγ₂ hδ₀ hC ht x
  have hm2 := sine_opRLIntegralVal_mem_domain_generator hγ₁ hγ₂ hδ₀ hC ht y
  refine ⟨hadd ▸ Submodule.add_mem _ hm1 hm2, ?_⟩
  have hlin : fractionalCosineGenerator γ δ C ⟨_, hadd ▸ Submodule.add_mem _ hm1 hm2⟩ =
      fractionalCosineGenerator γ δ C ⟨_, hm1⟩ + fractionalCosineGenerator γ δ C ⟨_, hm2⟩ := by
    rw [← (fractionalCosineGenerator γ δ C).map_add ⟨_, hm1⟩ ⟨_, hm2⟩]; congr 1; ext; exact hadd
  rw [hlin, ← opRLIntegralCLM_one_apply_eq_associatedSineFamilyVal hγ₁ hγ₂ hδ₀ hC y,
    cosine_eq_rlKernel_add_generator_opRLIntegral hγ₁ hγ₂ hδ₀ hC ht x,
    sine_eq_rlKernel_add_generator_opRLIntegral hγ₁ hγ₂ hδ₀ hC ht y]; abel
end FractionalSineFamily

end Papers.arxiv_1907_11470
