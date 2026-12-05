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

public import Papers.arxiv_1907_11470.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# General Fractional Cosine Operator Families and Infinitesimal Generator Theory

Structural, uniqueness, and regularity properties of general fractional cosine operator families
$\{C_{\gamma, \delta}(t)\}_{t > 0}$ ($1 < \gamma < 2$, $0 \le \delta \le 1$) and their generators
$\mathcal{A}$ on real Banach spaces $X$ for `arXiv:1907.11470` (Anjali Jaiswal and D. Bahuguna,
*Study of fractional evolution equations involving Hilfer fractional derivative of order
$1 < \gamma < 2$ and type $0 \leq \delta \leq 1$*), proved under standard Lean axioms.

## Main declarations

- `memWeightedContinuousOn_cosine`, `memHilferWeightedSpace_cosine`, `exists_norm_cosine_le_on_Ioc`,
  `riemannLiouvilleIntegrable_cosine`, `continuousOn_opRLIntegralVal_cosine`, `opRLIntegralCLM`,
  `opRLIntegralCLM_cosine_apply`, `riemannLiouvilleIntegral_opRLIntegralVal_cosine`: weighted
  trajectory bounds, bundled operator fractional integrals, and semigroup composition.
- `tendsto_rpow_smul_opRLIntegralVal_cosine`, `tendsto_opRLIntegralVal_cosine`,
  `integral_mem_domain_of_isClosed`, `apply_integral_of_isClosed`: small-time right-hand asymptotics
  and Hille closed-graph Bochner integral commutation.
- `cosine_mem_domain_generator`, `fractionalCosineGenerator_cosine_eq`,
  `opRLIntegralVal_mem_domain_generator`, `cosine_eq_rlKernel_add_generator_opRLIntegral`,
  `cosine_eq_rlKernel_add_opRLIntegral_generator`, `isClosed_fractionalCosineGenerator`,
  `dense_domain_fractionalCosineGenerator`, `eq_zero_of_mild_homogeneous_zero`,
  `eq_of_fractionalCosineGenerator_eq`, `hasDerivAt_cosine_of_mem_domain`,
  `contDiffOn_one_cosine_of_mem_domain`, `isHilferSolutionOperator_of_isFractionalCosineFamily`,
  `isFractionalCosineFamily_rlKernel_id`: generator properties, uniqueness, regularity, and witness.

## Source correspondence

`main.tex` (`arXiv:1907.11470`, Section 4, lines 271–387): Proposition 4 (parts (a)–(f),
lines 308–387) and asymptotic identity Eq. (4.5) (lines 338–350).

## Formalization notes

Typographical convention in `arXiv:1907.11470`: lines 329–331 write $t^{2\gamma + \delta(2 -
\gamma) - 2}$ in the denominator of the $s \to 0^+$ difference quotient where $s^{2\gamma +
\delta(2 - \gamma) - 2}$ is meant by the generator definition on line 304.
-/

@[expose] public section

namespace Papers.arxiv_1907_11470

open Filter Function MeasureTheory Set
open scoped Topology

/-! ### Weighted Continuity, Local Norm Bound, and Bundled Operator Fractional Integral -/

section BundledFractionalIntegral

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Every trajectory $s \mapsto C(s)x$ belongs to $C_{(1 - \delta)(2 - \gamma)}([0, T]; X)$. -/
theorem memWeightedContinuousOn_cosine {γ δ : ℝ} {C : ℝ → (X →L[ℝ] X)}
    (hC : IsFractionalCosineFamily γ δ C) (T : ℝ) (x : X) :
    MemWeightedContinuousOn ((1 - δ) * (2 - γ)) 0 T (fun s ↦ C s x) := by
  rcases le_or_gt T 0 with hT | hT
  · exact ⟨fun _ ↦ 0, continuousOn_const, fun t ht ↦ False.elim ((ht.1.trans_le ht.2).not_ge hT)⟩
  · let μ : ℝ := (1 - δ) * (2 - γ); let x₀ : X := (Real.Gamma (γ + δ * (2 - γ) - 1))⁻¹ • x
    let g : ℝ → X := fun t ↦ if 0 < t then t ^ μ • C t x else x₀
    have hg_pos : ContinuousOn (fun t : ℝ ↦ t ^ μ • C t x) (Ioi 0) :=
      ((continuousOn_id (s := Ioi 0)).rpow_const fun t (ht : 0 < t) ↦ Or.inl ht.ne').smul
        (hC.strongCont x)
    refine ⟨g, fun t ht ↦ ?_, fun t ht ↦ by simp [g, ht.1, sub_zero, μ]⟩
    rcases ht.1.eq_or_lt with rfl | ht0
    · rw [show Icc 0 T = insert 0 (Ioc 0 T) from (insert_left_Ioc hT.le).symm,
        continuousWithinAt_insert_self, ContinuousWithinAt, nhdsWithin_Ioc_eq_nhdsGT hT,
        show g 0 = x₀ by simp [g]]
      exact (hC.initLimit x).congr' (eventuallyEq_of_mem self_mem_nhdsWithin fun s (hs : 0 < s) ↦
        by simp only [g, hs, ↓reduceIte, μ]
           rw [show 2 - γ - δ * (2 - γ) = (1 - δ) * (2 - γ) by ring])
    · have hmem : Ioi (0 : ℝ) ∈ 𝓝[Icc 0 T] t := mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ht0)
      exact ((hg_pos t ht0).mono_of_mem_nhdsWithin hmem).congr_of_eventuallyEq
        (eventuallyEq_of_mem hmem fun s (hs : 0 < s) ↦ by simp [g, hs]) (by simp [g, ht0])
/-- Every trajectory $s \mapsto C(s)x$ belongs to `MemHilferWeightedSpace γ δ T`. -/
theorem memHilferWeightedSpace_cosine {γ δ : ℝ} {C : ℝ → (X →L[ℝ] X)}
    (hC : IsFractionalCosineFamily γ δ C) (T : ℝ) (x : X) :
    MemHilferWeightedSpace γ δ T (fun s ↦ C s x) := memWeightedContinuousOn_cosine hC T x

/-- Local uniform weighted operator-norm bound via Banach–Steinhaus on $(0, T]$. -/
theorem exists_norm_cosine_le_on_Ioc [CompleteSpace X] {γ δ : ℝ} {C : ℝ → (X →L[ℝ] X)}
    (hC : IsFractionalCosineFamily γ δ C) (T : ℝ) :
    ∃ M > 0, ∀ t ∈ Ioc 0 T, ‖C t‖ ≤ M * t ^ (γ + δ * (2 - γ) - 2) := by
  let L : Ioc 0 T → (X →L[ℝ] X) := fun s ↦ (s : ℝ) ^ ((1 - δ) * (2 - γ)) • C (s : ℝ)
  have hpt : ∀ x : X, ∃ K : ℝ, ∀ s : Ioc 0 T, ‖L s x‖ ≤ K := fun x ↦ by
    obtain ⟨g, hg, hfg⟩ := memWeightedContinuousOn_cosine hC T x
    obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
    exact ⟨K, fun s ↦ by
      rw [show L s x = g s by dsimp only [L]; rw [hfg s s.2, sub_zero, smul_apply]]
      exact hK s (Ioc_subset_Icc_self s.2)⟩
  obtain ⟨C', hC'⟩ := banach_steinhaus (g := L) hpt
  refine ⟨max C' 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun t ht ↦ ?_⟩
  have hCt : C t = t ^ (γ + δ * (2 - γ) - 2) • L ⟨t, ht⟩ := by
    dsimp only [L]; rw [smul_smul, ← Real.rpow_add ht.1,
      show γ + δ * (2 - γ) - 2 + (1 - δ) * (2 - γ) = 0 by ring, Real.rpow_zero, one_smul]
  rw [hCt, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _), mul_comm]
  exact mul_le_mul_of_nonneg_right ((hC' ⟨t, ht⟩).trans (le_max_left _ _))
    (Real.rpow_nonneg ht.1.le _)

/-- Trajectories of a fractional cosine family are Riemann–Liouville integrable for $\alpha > 0$. -/
theorem riemannLiouvilleIntegrable_cosine {γ δ α : ℝ} {C : ℝ → (X →L[ℝ] X)} (hγ₁ : 1 < γ)
    (hγ₂ : γ < 2) (hδ₀ : 0 ≤ δ) (hC : IsFractionalCosineFamily γ δ C) (hα : 0 < α) (t : ℝ) (x : X) :
    RiemannLiouvilleIntegrable α 0 (fun s ↦ C s x) t := by
  rcases le_or_gt t 0 with ht | ht
  · exact riemannLiouvilleIntegrable_of_le ht _
  · exact riemannLiouvilleIntegrable_of_memWeightedContinuousOn hα
      (hilferCompExp_lt_one hγ₁ hγ₂ hδ₀) (memWeightedContinuousOn_cosine hC t x) ⟨ht.le, le_rfl⟩
/-- Subtraction linearity of `opRLIntegralVal` under Riemann–Liouville integrability. -/
theorem opRLIntegralVal_map_sub {α t : ℝ} {F : ℝ → (X →L[ℝ] X)} {x y : X}
    (hx : RiemannLiouvilleIntegrable α 0 (fun s ↦ F s x) t)
    (hy : RiemannLiouvilleIntegrable α 0 (fun s ↦ F s y) t) :
    opRLIntegralVal α F t (x - y) = opRLIntegralVal α F t x - opRLIntegralVal α F t y := by
  rw [sub_eq_add_neg, opRLIntegralVal_map_add hx (by simpa [neg_one_smul] using hy.smul (-1 : ℝ)),
    show -y = (-1 : ℝ) • y from (neg_one_smul ℝ y).symm, opRLIntegralVal_map_smul, neg_one_smul,
    ← sub_eq_add_neg]
/-- For $\alpha > 0$, $t \mapsto (J_t^\alpha C)(x) \in C_{(1 - \delta)(2 - \gamma)}([0, T]; X)$. -/
theorem memWeightedContinuousOn_opRLIntegralVal_cosine {γ δ α : ℝ} {C : ℝ → (X →L[ℝ] X)}
    (hγ₁ : 1 < γ) (hγ₂ : γ < 2) (hδ₀ : 0 ≤ δ) (hC : IsFractionalCosineFamily γ δ C) (hα : 0 < α)
    (T : ℝ) (x : X) :
    MemWeightedContinuousOn ((1 - δ) * (2 - γ)) 0 T (fun t ↦ opRLIntegralVal α C t x) :=
  memWeightedContinuousOn_riemannLiouvilleIntegral hα (hilferCompExp_lt_one hγ₁ hγ₂ hδ₀)
    (memWeightedContinuousOn_cosine hC T x)
/-- For $\alpha > 0$, $t \mapsto (J_t^\alpha C)(x)$ is continuous on $(0, \infty)$. -/
theorem continuousOn_opRLIntegralVal_cosine {γ δ α : ℝ} {C : ℝ → (X →L[ℝ] X)} (hγ₁ : 1 < γ)
    (hγ₂ : γ < 2) (hδ₀ : 0 ≤ δ) (hC : IsFractionalCosineFamily γ δ C) (hα : 0 < α) (x : X) :
    ContinuousOn (fun t ↦ opRLIntegralVal α C t x) (Ioi 0) := fun t (ht : 0 < t) ↦
  ((memWeightedContinuousOn_opRLIntegralVal_cosine hγ₁ hγ₂ hδ₀ hC hα (t + 1) x
    |>.continuousOn_Ioc).continuousAt (Ioc_mem_nhds ht (by linarith))).continuousWithinAt

/-- Pointwise norm estimate for `opRLIntegralVal α C t x` from a weighted bound on $C$. -/
theorem norm_opRLIntegralVal_cosine_le_of_norm_le {γ δ α t M : ℝ} {C : ℝ → (X →L[ℝ] X)}
    (hγ₁ : 1 < γ) (hγ₂ : γ < 2) (hδ₀ : 0 ≤ δ) (hC : IsFractionalCosineFamily γ δ C)
    (hα : 0 < α) (ht : 0 < t) (hM₀ : 0 ≤ M)
    (hM : ∀ s ∈ Ioc 0 t, ‖C s‖ ≤ M * s ^ (γ + δ * (2 - γ) - 2)) (x : X) :
    ‖opRLIntegralVal α C t x‖ ≤ M * Real.Gamma (γ + δ * (2 - γ) - 1) /
      Real.Gamma (γ + δ * (2 - γ) - 1 + α) * t ^ (α + γ + δ * (2 - γ) - 2) * ‖x‖ := by
  let μ : ℝ := (1 - δ) * (2 - γ)
  have hμ : μ < 1 := hilferCompExp_lt_one hγ₁ hγ₂ hδ₀
  have hf : MemWeightedContinuousOn μ 0 t (fun s ↦ C s x) := memWeightedContinuousOn_cosine hC t x
  have hwn : weightedContinuousNorm μ 0 t (fun s ↦ C s x) ≤ M * ‖x‖ :=
    (weightedContinuousNorm_le_iff hf (mul_nonneg hM₀ (norm_nonneg x))).mpr fun s hs ↦ by
      rw [sub_zero, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hs.1.le _)]
      refine (mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm (C s) x).trans
        (mul_le_mul_of_nonneg_right (hM s hs) (norm_nonneg x)))
        (Real.rpow_nonneg hs.1.le _)).trans_eq ?_
      rw [show s ^ μ * (M * s ^ (γ + δ * (2 - γ) - 2) * ‖x‖) =
          M * (s ^ μ * s ^ (γ + δ * (2 - γ) - 2)) * ‖x‖ by ring,
        ← Real.rpow_add hs.1, show μ + (γ + δ * (2 - γ) - 2) = 0 by dsimp [μ]; ring,
        Real.rpow_zero, mul_one]
  have h1 := norm_rpow_smul_riemannLiouvilleIntegral_le hα hμ hf ⟨ht, le_rfl⟩
  rw [sub_zero, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg ht.le _)] at h1
  have hmul := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg ht.le (-μ))
  rw [← mul_assoc, ← Real.rpow_add ht, neg_add_cancel, Real.rpow_zero, one_mul] at hmul
  refine (hmul.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hwn
    (mul_nonneg (div_nonneg (Real.Gamma_pos_of_pos (by linarith)).le
      (Real.Gamma_pos_of_pos (by linarith)).le) (Real.rpow_nonneg ht.le _)))
    (Real.rpow_nonneg ht.le _))).trans_eq ?_
  rw [show t ^ (-μ) * (Real.Gamma (1 - μ) / Real.Gamma (1 - μ + α) * t ^ α * (M * ‖x‖)) =
      M * (Real.Gamma (1 - μ) / Real.Gamma (1 - μ + α)) * (t ^ (-μ) * t ^ α) * ‖x‖ by ring,
    ← Real.rpow_add ht, show -μ + α = α + γ + δ * (2 - γ) - 2 by dsimp [μ]; ring,
    show 1 - μ = γ + δ * (2 - γ) - 1 by dsimp [μ]; ring, mul_div_assoc']

/-- Bundled continuous linear operator $J_t^\alpha F \in \mathcal{L}(X)$ associated with
`opRLIntegralVal α F t` (returning `0` when unbounded or non-additive). -/
noncomputable def opRLIntegralCLM (α : ℝ) (F : ℝ → (X →L[ℝ] X)) (t : ℝ) : X →L[ℝ] X := by
  classical
  exact if h : (∀ x y : X, opRLIntegralVal α F t (x + y) =
      opRLIntegralVal α F t x + opRLIntegralVal α F t y) ∧
    ∃ B : ℝ, ∀ x : X, ‖opRLIntegralVal α F t x‖ ≤ B * ‖x‖
  then LinearMap.mkContinuous
    { toFun := opRLIntegralVal α F t, map_add' := h.1, map_smul' := opRLIntegralVal_map_smul α F t }
    h.2.choose h.2.choose_spec
  else 0
lemma opRLIntegralCLM_def (α : ℝ) (F : ℝ → (X →L[ℝ] X)) (t : ℝ) :
    opRLIntegralCLM α F t = by
      classical
      exact if h : (∀ x y : X, opRLIntegralVal α F t (x + y) =
          opRLIntegralVal α F t x + opRLIntegralVal α F t y) ∧
        ∃ B : ℝ, ∀ x : X, ‖opRLIntegralVal α F t x‖ ≤ B * ‖x‖
      then LinearMap.mkContinuous
        { toFun := opRLIntegralVal α F t, map_add' := h.1,
          map_smul' := opRLIntegralVal_map_smul α F t } h.2.choose h.2.choose_spec
      else 0 := rfl
/-- For $t \le 0$, `opRLIntegralCLM α F t = 0`. -/
theorem opRLIntegralCLM_of_nonpos {α t : ℝ} (ht : t ≤ 0) (F : ℝ → (X →L[ℝ] X)) :
    opRLIntegralCLM α F t = 0 := by
  ext x; classical rw [opRLIntegralCLM_def]; split_ifs
  · exact riemannLiouvilleIntegral_of_le ht (fun s ↦ F s x)
  · rfl
@[simp, grind =] theorem opRLIntegralCLM_zero (α : ℝ) (F : ℝ → (X →L[ℝ] X)) :
    opRLIntegralCLM α F 0 = 0 := opRLIntegralCLM_of_nonpos le_rfl F
/-- Evaluation of `opRLIntegralCLM α C t` on a Banach space for $\alpha > 0$. -/
theorem opRLIntegralCLM_cosine_apply [CompleteSpace X] {γ δ α : ℝ} {C : ℝ → (X →L[ℝ] X)}
    (hγ₁ : 1 < γ) (hγ₂ : γ < 2) (hδ₀ : 0 ≤ δ) (hC : IsFractionalCosineFamily γ δ C)
    (hα : 0 < α) (t : ℝ) (x : X) : opRLIntegralCLM α C t x = opRLIntegralVal α C t x := by
  rcases le_or_gt t 0 with ht | ht
  · rw [opRLIntegralCLM_of_nonpos ht, zero_apply, opRLIntegralVal_def,
      riemannLiouvilleIntegral_of_le ht]
  · obtain ⟨M, hM_pos, hM⟩ := exists_norm_cosine_le_on_Ioc hC t
    have hcond : (∀ u v : X, opRLIntegralVal α C t (u + v) =
        opRLIntegralVal α C t u + opRLIntegralVal α C t v) ∧
      ∃ B : ℝ, ∀ u : X, ‖opRLIntegralVal α C t u‖ ≤ B * ‖u‖ :=
      ⟨fun u v ↦ opRLIntegralVal_map_add (riemannLiouvilleIntegrable_cosine hγ₁ hγ₂ hδ₀ hC hα t u)
        (riemannLiouvilleIntegrable_cosine hγ₁ hγ₂ hδ₀ hC hα t v),
        _, norm_opRLIntegralVal_cosine_le_of_norm_le hγ₁ hγ₂ hδ₀ hC hα ht hM_pos.le hM⟩
    classical rw [opRLIntegralCLM_def, dite_eq_left_of_eq_true (eq_true hcond)]; rfl
/-- Operator-norm bound for `opRLIntegralCLM α C t` from a weighted norm bound on $C$. -/
theorem norm_opRLIntegralCLM_cosine_le_of_norm_le [CompleteSpace X] {γ δ α t M : ℝ}
    {C : ℝ → (X →L[ℝ] X)} (hγ₁ : 1 < γ) (hγ₂ : γ < 2) (hδ₀ : 0 ≤ δ)
    (hC : IsFractionalCosineFamily γ δ C) (hα : 0 < α) (ht : 0 < t) (hM₀ : 0 ≤ M)
    (hM : ∀ s ∈ Ioc 0 t, ‖C s‖ ≤ M * s ^ (γ + δ * (2 - γ) - 2)) :
    ‖opRLIntegralCLM α C t‖ ≤ M * Real.Gamma (γ + δ * (2 - γ) - 1) /
      Real.Gamma (γ + δ * (2 - γ) - 1 + α) * t ^ (α + γ + δ * (2 - γ) - 2) := by
  have hα_sin : 0 < γ + δ * (2 - γ) - 1 + α := by
    linarith [hilferSinExp_pos hγ₁ hγ₂ hδ₀, hilferSinExp_def γ δ]
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (div_nonneg (mul_nonneg hM₀ (Gamma_hilferSinExp_pos hγ₁ hγ₂ hδ₀).le)
      (Real.Gamma_pos_of_pos hα_sin).le) (Real.rpow_nonneg ht.le _)) fun x ↦ ?_
  rw [opRLIntegralCLM_cosine_apply hγ₁ hγ₂ hδ₀ hC hα t x]
  exact norm_opRLIntegralVal_cosine_le_of_norm_le hγ₁ hγ₂ hδ₀ hC hα ht hM₀ hM x
/-- Riemann–Liouville semigroup composition law for `opRLIntegralVal` on trajectories of $C$. -/
theorem riemannLiouvilleIntegral_opRLIntegralVal_cosine [CompleteSpace X] {γ δ α β : ℝ}
    {C : ℝ → (X →L[ℝ] X)} (hγ₁ : 1 < γ) (hγ₂ : γ < 2) (hδ₀ : 0 ≤ δ)
    (hC : IsFractionalCosineFamily γ δ C) (hα : 0 < α) (hβ : 0 < β) (t : ℝ) (x : X) :
    riemannLiouvilleIntegral α 0 (fun s ↦ opRLIntegralVal β C s x) t =
      opRLIntegralVal (α + β) C t x := by
  rcases le_or_gt t 0 with ht | ht
  · rw [riemannLiouvilleIntegral_of_le ht, opRLIntegralVal_def, riemannLiouvilleIntegral_of_le ht]
  · exact riemannLiouvilleIntegral_comp_of_memWeightedContinuousOn hα hβ
      (hilferCompExp_lt_one hγ₁ hγ₂ hδ₀) (memWeightedContinuousOn_cosine hC t x) ⟨ht.le, le_rfl⟩
/-- Operator-level semigroup identity for `opRLIntegralCLM`. -/
theorem opRLIntegralVal_opRLIntegralCLM_cosine [CompleteSpace X] {γ δ α β : ℝ}
    {C : ℝ → (X →L[ℝ] X)} (hγ₁ : 1 < γ) (hγ₂ : γ < 2) (hδ₀ : 0 ≤ δ)
    (hC : IsFractionalCosineFamily γ δ C) (hα : 0 < α) (hβ : 0 < β) (t : ℝ) (x : X) :
    opRLIntegralVal α (opRLIntegralCLM β C) t x = opRLIntegralVal (α + β) C t x := by
  rw [opRLIntegralVal_def, show (fun s ↦ opRLIntegralCLM β C s x) = fun s ↦ opRLIntegralVal β C s x
      from funext fun s ↦ opRLIntegralCLM_cosine_apply hγ₁ hγ₂ hδ₀ hC hβ s x,
    riemannLiouvilleIntegral_opRLIntegralVal_cosine hγ₁ hγ₂ hδ₀ hC hα hβ t x]
end BundledFractionalIntegral

/-! ### Small-Time Asymptotic Limit and Hille Closed-Graph Integral -/

section AsymptoticsAndClosedGraph
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

private lemma riemannLiouvilleIntegral_rlKernel_smul {α ν t : ℝ}
    (hα : 0 < α) (hν : 0 < ν) (ht : 0 < t) (x : X) :
    riemannLiouvilleIntegral α 0 (fun s ↦ rlKernel ν s • x) t = rlKernel (α + ν) t • x := by
  rw [riemannLiouvilleIntegral_def]
  have heq : ∀ s ∈ Ioo 0 t, ((t - s) ^ (α - 1) / Real.Gamma α) • (rlKernel ν s • x) =
      (((t - s) ^ (α - 1) / Real.Gamma α) * (s - 0) ^ (ν - 1)) • ((Real.Gamma ν)⁻¹ • x) :=
    fun s _ ↦ by rw [rlKernel_def, sub_zero, smul_smul, smul_smul, div_eq_mul_inv (s ^ _)]; ring_nf
  rw [setIntegral_congr_fun measurableSet_Ioo heq, integral_smul_const]
  have hb := riemannLiouvilleIntegral_sub_rpow hα (by linarith : -1 < ν - 1) ht
  rw [riemannLiouvilleIntegral_def, sub_zero, sub_add_cancel] at hb
  have hb' : (∫ s in Ioo 0 t, ((t - s) ^ (α - 1) / Real.Gamma α) * (s - 0) ^ (ν - 1)) =
      Real.Gamma ν / Real.Gamma (α + ν) * t ^ (α + ν - 1) := by
    simpa [smul_eq_mul, show α + (ν - 1) = α + ν - 1 by ring,
      show α + (ν - 1) + 1 = α + ν by ring] using hb
  rw [hb', smul_smul, rlKernel_def]; congr 1
  have hGν : Real.Gamma ν ≠ 0 := (Real.Gamma_pos_of_pos hν).ne'
  field_simp [hGν]
/-- General small-time rescaled right-hand limit: for every $\alpha > 0$ and $x \in X$,
$\Gamma(\alpha + \gamma + \delta(2 - \gamma) - 1)\, s^{2 - \alpha - \gamma - \delta(2 - \gamma)}
(J_s^\alpha C)(x) \to x$ as $s \to 0^+$. -/
theorem tendsto_rpow_smul_opRLIntegralVal_cosine {γ δ α : ℝ} {C : ℝ → (X →L[ℝ] X)}
    (hγ₁ : 1 < γ) (hγ₂ : γ < 2) (hδ₀ : 0 ≤ δ) (hC : IsFractionalCosineFamily γ δ C)
    (hα : 0 < α) (x : X) :
    Tendsto (fun s ↦ Real.Gamma (α + γ + δ * (2 - γ) - 1) •
      s ^ (2 - α - γ - δ * (2 - γ)) • opRLIntegralVal α C s x) (𝓝[>] 0) (𝓝 x) := by
  let ν : ℝ := γ + δ * (2 - γ) - 1; let μ : ℝ := (1 - δ) * (2 - γ)
  have hν : 0 < ν := hilferSinExp_pos hγ₁ hγ₂ hδ₀
  have hμ : μ < 1 := hilferCompExp_lt_one hγ₁ hγ₂ hδ₀
  let k : ℝ → X := fun t ↦ rlKernel ν t • x; let r : ℝ → X := fun t ↦ C t x - k t
  have hk_mem : ∀ b : ℝ, MemWeightedContinuousOn μ 0 b k := fun b ↦
    (show 1 - ν = μ by dsimp [μ, ν]; ring) ▸
      (memWeightedContinuousOn_sub_rpow_div_gamma_smul ν 0 b x).congr fun _ _ ↦ by
        simp [k, rlKernel_def]
  have hr_mem : ∀ b : ℝ, MemWeightedContinuousOn μ 0 b r := fun b ↦
    (memWeightedContinuousOn_cosine hC b x).sub (hk_mem b)
  have hr_lim : Tendsto (fun t ↦ t ^ μ • r t) (𝓝[>] 0) (𝓝 0) := by
    rw [← sub_self ((Real.Gamma ν)⁻¹ • x)]
    refine ((hC.initLimit x).sub_const _).congr'
      (eventuallyEq_of_mem self_mem_nhdsWithin fun t (ht : 0 < t) ↦ ?_)
    dsimp only [r, k, rlKernel_def]
    rw [smul_sub, show 2 - γ - δ * (2 - γ) = μ by dsimp [μ]; ring, smul_smul, div_eq_mul_inv,
      ← mul_assoc, ← Real.rpow_add ht, show μ + (ν - 1) = 0 by dsimp [μ, ν]; ring,
      Real.rpow_zero, one_mul]
  let K : ℝ := Real.Gamma (1 - μ) / Real.Gamma (1 - μ + α)
  have hK : 0 < K := div_pos (Real.Gamma_pos_of_pos (by linarith))
    (Real.Gamma_pos_of_pos (by linarith))
  have hJr_lim : Tendsto (fun s ↦ s ^ (μ - α) • riemannLiouvilleIntegral α 0 r s)
      (𝓝[>] 0) (𝓝 0) := by
    rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
    obtain ⟨δ₀, hδ₀_pos, hδ₀_bd⟩ :=
      Metric.tendsto_nhdsWithin_nhds.mp hr_lim (ε / (2 * K)) (by positivity)
    refine ⟨δ₀, hδ₀_pos, fun s (hs : 0 < s) hs_lt ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos hs] at hs_lt
    have hwn : weightedContinuousNorm μ 0 s r ≤ ε / (2 * K) :=
      (weightedContinuousNorm_le_iff (hr_mem s) (by positivity)).mpr fun t ht ↦ by
        have ht_bd := hδ₀_bd ht.1 (by
          rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]; exact ht.2.trans_lt hs_lt)
        rw [sub_zero]; rw [dist_zero_right] at ht_bd; exact ht_bd.le
    have h1 := norm_rpow_smul_riemannLiouvilleIntegral_le hα hμ (hr_mem s) ⟨hs, le_rfl⟩
    rw [sub_zero] at h1
    have hmul := mul_le_mul_of_nonneg_left
      (h1.trans (mul_le_mul_of_nonneg_left hwn (mul_nonneg hK.le (Real.rpow_nonneg hs.le _))))
      (Real.rpow_nonneg hs.le (-α))
    rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hs.le _), ← mul_assoc,
      ← Real.rpow_add hs, show -α + μ = μ - α by ring,
      show s ^ (-α) * (K * s ^ α * (ε / (2 * K))) =
        (s ^ (-α) * s ^ α) * (K * (ε / (2 * K))) by ring,
      ← Real.rpow_add hs, neg_add_cancel, Real.rpow_zero, one_mul] at hmul
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hs.le _)]
    have hKε : K * (ε / (2 * K)) = ε / 2 := by field_simp
    linarith [hKε ▸ hmul]
  have hsum : Tendsto (fun s ↦ x + Real.Gamma (α + ν) •
      (s ^ (μ - α) • riemannLiouvilleIntegral α 0 r s)) (𝓝[>] 0) (𝓝 x) := by
    simpa using tendsto_const_nhds.add (hJr_lim.const_smul (Real.Gamma (α + ν)))
  refine hsum.congr' (eventuallyEq_of_mem self_mem_nhdsWithin fun s (hs : 0 < s) ↦ ?_)
  have hsplit : opRLIntegralVal α C s x =
      rlKernel (α + ν) s • x + riemannLiouvilleIntegral α 0 r s := by
    rw [opRLIntegralVal_def, show (fun t ↦ C t x) = k + r by ext t; simp [k, r],
      riemannLiouvilleIntegral_add
        (riemannLiouvilleIntegrable_of_memWeightedContinuousOn hα hμ (hk_mem s) ⟨hs.le, le_rfl⟩)
        (riemannLiouvilleIntegrable_of_memWeightedContinuousOn hα hμ (hr_mem s) ⟨hs.le, le_rfl⟩),
      riemannLiouvilleIntegral_rlKernel_smul hα hν hs x]
  have hG : Real.Gamma (α + ν) ≠ 0 := (Real.Gamma_pos_of_pos (add_pos hα hν)).ne'
  rw [hsplit, show α + γ + δ * (2 - γ) - 1 = α + ν by dsimp [ν]; ring,
    show 2 - α - γ - δ * (2 - γ) = μ - α by dsimp [μ]; ring, smul_add, smul_add]; congr 1
  rw [rlKernel_def, smul_smul, smul_smul, div_eq_mul_inv,
    show Real.Gamma (α + ν) * s ^ (μ - α) * (s ^ (α + ν - 1) * (Real.Gamma (α + ν))⁻¹) =
      (Real.Gamma (α + ν) * (Real.Gamma (α + ν))⁻¹) * (s ^ (μ - α) * s ^ (α + ν - 1)) by ring,
    mul_inv_cancel₀ hG, one_mul, ← Real.rpow_add hs,
    show μ - α + (α + ν - 1) = 0 by dsimp [μ, ν]; ring, Real.rpow_zero, one_smul]
/-- Small-time asymptotic identity at order $\gamma$: for every $x \in X$,
$\Gamma(2\gamma + \delta(2 - \gamma) - 1)\, s^{2 - 2\gamma - \delta(2 - \gamma)} (J_s^\gamma C)(x)
\to x$ as $s \to 0^+$. -/
theorem tendsto_opRLIntegralVal_cosine {γ δ : ℝ} {C : ℝ → (X →L[ℝ] X)}
    (hγ₁ : 1 < γ) (hγ₂ : γ < 2) (hδ₀ : 0 ≤ δ) (hC : IsFractionalCosineFamily γ δ C) (x : X) :
    Tendsto (fun s ↦ Real.Gamma (2 * γ + δ * (2 - γ) - 1) •
      s ^ (2 - 2 * γ - δ * (2 - γ)) • opRLIntegralVal γ C s x) (𝓝[>] 0) (𝓝 x) := by
  simpa [show γ + γ + δ * (2 - γ) - 1 = 2 * γ + δ * (2 - γ) - 1 by ring,
    show 2 - γ - γ - δ * (2 - γ) = 2 - 2 * γ - δ * (2 - γ) by ring] using
    tendsto_rpow_smul_opRLIntegralVal_cosine hγ₁ hγ₂ hδ₀ hC (zero_lt_one.trans hγ₁) x

private lemma integral_mem_graph_of_isClosed {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {A : X →ₗ.[ℝ] X} (hA : A.IsClosed) {g h : Ω → X}
    (hg : Integrable g ν) (hh : Integrable h ν) (hgh : ∀ᵐ ω ∂ν, (g ω, h ω) ∈ A.graph) :
    (∫ ω, g ω ∂ν, ∫ ω, h ω ∂ν) ∈ A.graph := by
  classical
  have : CompleteSpace A.graph := hA.completeSpace_coe
  let p : Ω → A.graph := fun ω ↦ if hp : (g ω, h ω) ∈ A.graph then ⟨(g ω, h ω), hp⟩ else 0
  have hp_ae : (fun ω ↦ (A.graph.subtypeₗᵢ : A.graph → X × X) (p ω)) =ᵐ[ν] fun ω ↦ (g ω, h ω) := by
    filter_upwards [hgh] with ω hω; simp only [p, hω, ↓reduceDIte]; rfl
  have hprod : Integrable (fun ω ↦ (g ω, h ω)) ν := hg.prodMk hh
  have hpair : (∫ ω, g ω ∂ν, ∫ ω, h ω ∂ν) = ∫ ω, (g ω, h ω) ∂ν :=
    Prod.ext (fst_integral hprod).symm (snd_integral hprod).symm
  rw [hpair, ← integral_congr_ae hp_ae, A.graph.subtypeₗᵢ.integral_comp_comm p]
  exact (∫ ω, p ω ∂ν).property
/-- Domain membership of the Bochner integral under a closed partial linear operator. -/
theorem integral_mem_domain_of_isClosed {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {A : X →ₗ.[ℝ] X} (hA : A.IsClosed) {g : Ω → X} (hg_mem : ∀ ω, g ω ∈ A.domain)
    (hg : Integrable g ν) (hAg : Integrable (fun ω ↦ A ⟨g ω, hg_mem ω⟩) ν) :
    (∫ ω, g ω ∂ν) ∈ A.domain :=
  LinearPMap.mem_domain_of_mem_graph <|
    integral_mem_graph_of_isClosed hA hg hAg (.of_forall fun ω ↦ A.mem_graph ⟨g ω, hg_mem ω⟩)
/-- Commutation of a closed partial linear operator with the Bochner integral. -/
theorem apply_integral_of_isClosed {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {A : X →ₗ.[ℝ] X} (hA : A.IsClosed) {g : Ω → X} (hg_mem : ∀ ω, g ω ∈ A.domain)
    (hg : Integrable g ν) (hAg : Integrable (fun ω ↦ A ⟨g ω, hg_mem ω⟩) ν) :
    A ⟨∫ ω, g ω ∂ν, integral_mem_domain_of_isClosed hA hg_mem hg hAg⟩ =
      ∫ ω, A ⟨g ω, hg_mem ω⟩ ∂ν :=
  ((A.image_iff (integral_mem_domain_of_isClosed hA hg_mem hg hAg)).2 <|
    integral_mem_graph_of_isClosed hA hg hAg (.of_forall fun ω ↦ A.mem_graph ⟨g ω, hg_mem ω⟩)).symm
end AsymptoticsAndClosedGraph

/-! ### Infinitesimal Generator Properties and Uniqueness -/

section GeneratorProperties
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

omit [CompleteSpace X] in
private lemma hasFractionalCosineGenLimit_cosine {γ δ t : ℝ} {C : ℝ → (X →L[ℝ] X)} {x : X}
    (hC : IsFractionalCosineFamily γ δ C) (ht : 0 < t)
    (hx : x ∈ (fractionalCosineGenerator γ δ C).domain) :
    HasFractionalCosineGenLimit γ δ C (C t x) (C t (fractionalCosineGenerator γ δ C ⟨x, hx⟩)) := by
  refine ((C t).continuous.tendsto _ |>.comp
    (hasFractionalCosineGenLimit_fractionalCosineGenerator ⟨x, hx⟩)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  have hcomm : C s (C t x) = C t (C s x) := DFunLike.congr_fun (hC.comm hs ht) x
  dsimp only [Function.comp_def]; rw [map_smul, map_smul, map_sub, map_smul, hcomm]
omit [CompleteSpace X] in
/-- Domain invariance: for $t > 0$ and $x \in D(\mathcal{A})$, $C(t)x \in D(\mathcal{A})$. -/
theorem cosine_mem_domain_generator {γ δ t : ℝ} {C : ℝ → (X →L[ℝ] X)} {x : X}
    (hC : IsFractionalCosineFamily γ δ C) (ht : 0 < t)
    (hx : x ∈ (fractionalCosineGenerator γ δ C).domain) :
    C t x ∈ (fractionalCosineGenerator γ δ C).domain :=
  ⟨_, hasFractionalCosineGenLimit_cosine hC ht hx⟩
omit [CompleteSpace X] in
/-- Generator commutation: for $t > 0$ and $x \in D(\mathcal{A})$,
$\mathcal{A} C(t) x = C(t) \mathcal{A} x$. -/
theorem fractionalCosineGenerator_cosine_eq {γ δ t : ℝ} {C : ℝ → (X →L[ℝ] X)} {x : X}
    (hC : IsFractionalCosineFamily γ δ C) (ht : 0 < t)
    (hx : x ∈ (fractionalCosineGenerator γ δ C).domain) :
    fractionalCosineGenerator γ δ C ⟨C t x, cosine_mem_domain_generator hC ht hx⟩ =
      C t (fractionalCosineGenerator γ δ C ⟨x, hx⟩) :=
  fractionalCosineGenerator_apply_iff.mpr (hasFractionalCosineGenLimit_cosine hC ht hx)

private lemma hasFractionalCosineGenLimit_opRLIntegralVal {γ δ t : ℝ} {C : ℝ → (X →L[ℝ] X)}
    (hγ₁ : 1 < γ) (hγ₂ : γ < 2) (hδ₀ : 0 ≤ δ) (hC : IsFractionalCosineFamily γ δ C)
    (ht : 0 < t) (x : X) :
    HasFractionalCosineGenLimit γ δ C (opRLIntegralVal γ C t x)
      (C t x - rlKernel (γ + δ * (2 - γ) - 1) t • x) := by
  have hγ_pos : 0 < γ := zero_lt_one.trans hγ₁
  refine (tendsto_opRLIntegralVal_cosine hγ₁ hγ₂ hδ₀ hC
    (C t x - rlKernel (γ + δ * (2 - γ) - 1) t • x)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s); congr 2
  rw [opRLIntegralVal_map_sub (riemannLiouvilleIntegrable_cosine hγ₁ hγ₂ hδ₀ hC hγ_pos s (C t x))
      (riemannLiouvilleIntegrable_cosine hγ₁ hγ₂ hδ₀ hC hγ_pos s _), opRLIntegralVal_map_smul]
  exact (sub_eq_sub_iff_sub_eq_sub.mp (hC.funcEq ht hs x)).symm
/-- Every fractional integral $(J_t^\gamma C)(x)$ ($t > 0$, $x \in X$) belongs to
$D(\mathcal{A})$. -/
theorem opRLIntegralVal_mem_domain_generator {γ δ t : ℝ} {C : ℝ → (X →L[ℝ] X)} (hγ₁ : 1 < γ)
    (hγ₂ : γ < 2) (hδ₀ : 0 ≤ δ) (hC : IsFractionalCosineFamily γ δ C) (ht : 0 < t) (x : X) :
    opRLIntegralVal γ C t x ∈ (fractionalCosineGenerator γ δ C).domain :=
  ⟨_, hasFractionalCosineGenLimit_opRLIntegralVal hγ₁ hγ₂ hδ₀ hC ht x⟩
/-- Evaluation of $\mathcal{A}$ on $(J_t^\gamma C)(x)$ for $t > 0$ and $x \in X$. -/
theorem fractionalCosineGenerator_opRLIntegralVal {γ δ t : ℝ} {C : ℝ → (X →L[ℝ] X)} (hγ₁ : 1 < γ)
    (hγ₂ : γ < 2) (hδ₀ : 0 ≤ δ) (hC : IsFractionalCosineFamily γ δ C) (ht : 0 < t) (x : X) :
    fractionalCosineGenerator γ δ C
        ⟨opRLIntegralVal γ C t x, opRLIntegralVal_mem_domain_generator hγ₁ hγ₂ hδ₀ hC ht x⟩ =
      C t x - rlKernel (γ + δ * (2 - γ) - 1) t • x :=
  fractionalCosineGenerator_apply_iff.mpr
    (hasFractionalCosineGenLimit_opRLIntegralVal hγ₁ hγ₂ hδ₀ hC ht x)
/-- Volterra generator identity on all of $X$: for $t > 0$ and $x \in X$,
$C(t)x = g_{\gamma + \delta(2 - \gamma) - 1}(t) x + \mathcal{A} (J_t^\gamma C)(x)$. -/
theorem cosine_eq_rlKernel_add_generator_opRLIntegral {γ δ t : ℝ} {C : ℝ → (X →L[ℝ] X)}
    (hγ₁ : 1 < γ) (hγ₂ : γ < 2) (hδ₀ : 0 ≤ δ) (hC : IsFractionalCosineFamily γ δ C)
    (ht : 0 < t) (x : X) : C t x = rlKernel (γ + δ * (2 - γ) - 1) t • x +
      fractionalCosineGenerator γ δ C
        ⟨opRLIntegralVal γ C t x, opRLIntegralVal_mem_domain_generator hγ₁ hγ₂ hδ₀ hC ht x⟩ := by
  rw [fractionalCosineGenerator_opRLIntegralVal hγ₁ hγ₂ hδ₀ hC ht x, add_sub_cancel]

/-- Commutation $\mathcal{A} (J_t^\gamma C)(x) = (J_t^\gamma C)(\mathcal{A} x)$ for
$x \in D(\mathcal{A})$ and $t > 0$. -/
theorem fractionalCosineGenerator_opRLIntegralVal_of_mem_domain {γ δ t : ℝ} {C : ℝ → (X →L[ℝ] X)}
    {x : X} (hγ₁ : 1 < γ) (hγ₂ : γ < 2) (hδ₀ : 0 ≤ δ) (hC : IsFractionalCosineFamily γ δ C)
    (ht : 0 < t) (hx : x ∈ (fractionalCosineGenerator γ δ C).domain) :
    fractionalCosineGenerator γ δ C
        ⟨opRLIntegralVal γ C t x, opRLIntegralVal_mem_domain_generator hγ₁ hγ₂ hδ₀ hC ht x⟩ =
      opRLIntegralVal γ C t (fractionalCosineGenerator γ δ C ⟨x, hx⟩) := by
  have hγ_pos : 0 < γ := zero_lt_one.trans hγ₁
  let Q : ℝ → (X →L[ℝ] X) := fun s ↦ Real.Gamma (2 * γ + δ * (2 - γ) - 1) •
    s ^ (2 - 2 * γ - δ * (2 - γ)) • (C s - rlKernel (γ + δ * (2 - γ) - 1) s • .id ℝ X)
  refine fractionalCosineGenerator_apply_iff.mpr ?_
  rw [hasFractionalCosineGenLimit_iff, ← opRLIntegralCLM_cosine_apply hγ₁ hγ₂ hδ₀ hC hγ_pos t
    (fractionalCosineGenerator γ δ C ⟨x, hx⟩)]
  refine ((opRLIntegralCLM γ C t).continuous.tendsto _ |>.comp
    (hasFractionalCosineGenLimit_fractionalCosineGenerator ⟨x, hx⟩)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  dsimp only [Function.comp_def]; rw [opRLIntegralCLM_cosine_apply hγ₁ hγ₂ hδ₀ hC hγ_pos t]
  have hQs : ∀ z : X, Real.Gamma (2 * γ + δ * (2 - γ) - 1) • s ^ (2 - 2 * γ - δ * (2 - γ)) •
      (C s z - rlKernel (γ + δ * (2 - γ) - 1) s • z) = Q s z := fun _ ↦ rfl
  rw [hQs (opRLIntegralVal γ C t x), hQs x, opRLIntegralVal_def, opRLIntegralVal_def,
    riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def,
    ← (Q s).integral_comp_comm (riemannLiouvilleIntegrable_cosine hγ₁ hγ₂ hδ₀ hC hγ_pos t x)]
  refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
  have hcomm : C s (C τ x) = C τ (C s x) := DFunLike.congr_fun (hC.comm hs hτ.1) x
  rw [map_smul]; congr 1
  simp only [Q, smul_apply, sub_apply, ContinuousLinearMap.id_apply, map_smul, map_sub, hcomm]
/-- Volterra generator identity on $D(\mathcal{A})$: for $t > 0$ and $x \in D(\mathcal{A})$,
$C(t)x = g_{\gamma + \delta(2 - \gamma) - 1}(t) x + (J_t^\gamma C)(\mathcal{A} x)$. -/
theorem cosine_eq_rlKernel_add_opRLIntegral_generator {γ δ t : ℝ} {C : ℝ → (X →L[ℝ] X)} {x : X}
    (hγ₁ : 1 < γ) (hγ₂ : γ < 2) (hδ₀ : 0 ≤ δ) (hC : IsFractionalCosineFamily γ δ C)
    (ht : 0 < t) (hx : x ∈ (fractionalCosineGenerator γ δ C).domain) :
    C t x = rlKernel (γ + δ * (2 - γ) - 1) t • x +
      opRLIntegralVal γ C t (fractionalCosineGenerator γ δ C ⟨x, hx⟩) := by
  rw [cosine_eq_rlKernel_add_generator_opRLIntegral hγ₁ hγ₂ hδ₀ hC ht x,
    fractionalCosineGenerator_opRLIntegralVal_of_mem_domain hγ₁ hγ₂ hδ₀ hC ht hx]
/-- Every general fractional cosine family is a Hilfer solution operator for its generator. -/
theorem isHilferSolutionOperator_of_isFractionalCosineFamily {γ δ : ℝ} {C : ℝ → (X →L[ℝ] X)}
    (hγ₁ : 1 < γ) (hγ₂ : γ < 2) (hδ₀ : 0 ≤ δ) (hC : IsFractionalCosineFamily γ δ C) :
    IsHilferSolutionOperator γ δ (fractionalCosineGenerator γ δ C) C := by
  refine ⟨hC.strongCont, fun x ↦ ?_, fun t ht x ↦ ?_, fun t ht x ↦ ?_⟩
  · have hG : Real.Gamma (γ + δ * (2 - γ) - 1) ≠ 0 := (Gamma_hilferSinExp_pos hγ₁ hγ₂ hδ₀).ne'
    simpa [smul_smul, mul_inv_cancel₀ hG, one_smul] using
      (hC.initLimit x).const_smul (Real.Gamma (γ + δ * (2 - γ) - 1))
  · exact ⟨cosine_mem_domain_generator hC ht x.2, fractionalCosineGenerator_cosine_eq hC ht x.2⟩
  · exact cosine_eq_rlKernel_add_opRLIntegral_generator hγ₁ hγ₂ hδ₀ hC ht x.2

/-- The infinitesimal generator $\mathcal{A}$ of a fractional cosine family is closed. -/
theorem isClosed_fractionalCosineGenerator {γ δ : ℝ} {C : ℝ → (X →L[ℝ] X)}
    (hγ₁ : 1 < γ) (hγ₂ : γ < 2) (hδ₀ : 0 ≤ δ) (hC : IsFractionalCosineFamily γ δ C) :
    (fractionalCosineGenerator γ δ C).IsClosed := by
  let A := fractionalCosineGenerator γ δ C; have hγ_pos : 0 < γ := zero_lt_one.trans hγ₁
  change IsClosed (A.graph : Set (X × X)); rw [← isSeqClosed_iff_isClosed]; intro u p hu_mem hu_lim
  have hu1 : Tendsto (fun n ↦ (u n).1) atTop (𝓝 p.1) :=
    continuous_fst.continuousAt.tendsto.comp hu_lim
  have hu2 : Tendsto (fun n ↦ (u n).2) atTop (𝓝 p.2) :=
    continuous_snd.continuousAt.tendsto.comp hu_lim
  have hident : ∀ t > 0, C t p.1 - rlKernel (γ + δ * (2 - γ) - 1) t • p.1 =
      opRLIntegralVal γ C t p.2 := fun t ht ↦ by
    have hlhs := (((C t).continuous.tendsto p.1).comp hu1).sub
      (hu1.const_smul (rlKernel (γ + δ * (2 - γ) - 1) t))
    have hrhs := ((opRLIntegralCLM γ C t).continuous.tendsto p.2).comp hu2
    rw [← opRLIntegralCLM_cosine_apply hγ₁ hγ₂ hδ₀ hC hγ_pos t]
    refine tendsto_nhds_unique hlhs (hrhs.congr fun n ↦ ?_); dsimp only [Function.comp_def]
    obtain ⟨y, hy1, hy2⟩ := (A.mem_graph_iff).mp (hu_mem n)
    rw [opRLIntegralCLM_cosine_apply hγ₁ hγ₂ hδ₀ hC hγ_pos t, ← hy1, ← hy2,
      cosine_eq_rlKernel_add_opRLIntegral_generator hγ₁ hγ₂ hδ₀ hC ht y.2, add_sub_cancel_left]
  obtain ⟨hx, hAx⟩ := eq_fractionalCosineGenerator_of_hasFractionalCosineGenLimit
    ((tendsto_opRLIntegralVal_cosine hγ₁ hγ₂ hδ₀ hC p.2).congr'
      (eventuallyEq_of_mem self_mem_nhdsWithin fun t (ht : 0 < t) ↦ by rw [hident t ht]))
  exact (A.mem_graph_iff).mpr ⟨⟨p.1, hx⟩, rfl, hAx⟩
/-- The infinitesimal generator $\mathcal{A}$ of a fractional cosine family is densely defined. -/
theorem dense_domain_fractionalCosineGenerator {γ δ : ℝ} {C : ℝ → (X →L[ℝ] X)}
    (hγ₁ : 1 < γ) (hγ₂ : γ < 2) (hδ₀ : 0 ≤ δ) (hC : IsFractionalCosineFamily γ δ C) :
    Dense ((fractionalCosineGenerator γ δ C).domain : Set X) := fun x ↦
  have : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  mem_closure_of_tendsto (tendsto_opRLIntegralVal_cosine hγ₁ hγ₂ hδ₀ hC x)
    (eventually_of_mem self_mem_nhdsWithin fun s (hs : 0 < s) ↦ Submodule.smul_mem _ _
      (Submodule.smul_mem _ _ (opRLIntegralVal_mem_domain_generator hγ₁ hγ₂ hδ₀ hC hs x)))

private lemma integral_cosine_conv_riemannLiouville_eq {γ δ t : ℝ} {C : ℝ → (X →L[ℝ] X)}
    {w : ℝ → X} (hγ₁ : 1 < γ) (hγ₂ : γ < 2) (hδ₀ : 0 ≤ δ) (hC : IsFractionalCosineFamily γ δ C)
    (ht : 0 < t) (hw : MemWeightedContinuousOn ((1 - δ) * (2 - γ)) 0 t w) :
    IntegrableOn (fun s ↦ C (t - s) (riemannLiouvilleIntegral γ 0 w s)) (Ioo 0 t) ∧
    IntegrableOn (fun τ ↦ opRLIntegralVal γ C (t - τ) (w τ)) (Ioo 0 t) ∧
    (∫ s in Ioo 0 t, C (t - s) (riemannLiouvilleIntegral γ 0 w s)) =
      ∫ τ in Ioo 0 t, opRLIntegralVal γ C (t - τ) (w τ) := by
  let μ : ℝ := (1 - δ) * (2 - γ)
  have hμ : μ < 1 := hilferCompExp_lt_one hγ₁ hγ₂ hδ₀
  have hγ_pos : 0 < γ := zero_lt_one.trans hγ₁
  obtain ⟨M, hM_pos, hM⟩ := exists_norm_cosine_le_on_Ioc hC t
  let Δ : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1 ∧ p.1 < t}
  have hΔ_open : IsOpen Δ := (isOpen_lt continuous_const continuous_snd).inter
    ((isOpen_lt continuous_snd continuous_fst).inter (isOpen_lt continuous_fst continuous_const))
  let G : ℝ × ℝ → X := fun p ↦ ((p.1 - p.2) ^ (γ - 1) / Real.Gamma γ) • C (t - p.1) (w p.2)
  have hG_cont : ContinuousOn G Δ := fun p₀ hp₀ ↦ by
    have hts₀ : 0 < t - p₀.1 := sub_pos.mpr hp₀.2.2
    have hCw : ContinuousAt (fun p : ℝ × ℝ ↦ C (t - p.1) (w p.2)) p₀ := by
      rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
      have hU : Ioo 0 t ×ˢ Ioo 0 t ∈ 𝓝 p₀ := (isOpen_Ioo.prod isOpen_Ioo).mem_nhds
        ⟨⟨hp₀.1.trans hp₀.2.1, hp₀.2.2⟩, ⟨hp₀.1, hp₀.2.1.trans hp₀.2.2⟩⟩
      have hsub_c : ContinuousAt (fun p : ℝ × ℝ ↦ t - p.1) p₀ :=
        (continuous_const.sub continuous_fst).continuousAt
      have hw_at : Tendsto (fun p : ℝ × ℝ ↦ ‖w p.2 - w p₀.2‖) (𝓝 p₀) (𝓝 0) := by
        simpa using tendsto_iff_norm_sub_tendsto_zero.mp ((hw.continuousOn_Ioc.continuousAt
          (Ioc_mem_nhds hp₀.1 (hp₀.2.1.trans hp₀.2.2))).comp continuous_snd.continuousAt)
      have hC_at : Tendsto (fun p : ℝ × ℝ ↦ ‖C (t - p.1) (w p₀.2) - C (t - p₀.1) (w p₀.2)‖)
          (𝓝 p₀) (𝓝 0) := by
        simpa using tendsto_iff_norm_sub_tendsto_zero.mp ((((hC.strongCont (w p₀.2)).continuousAt
          (Ioi_mem_nhds hts₀)).tendsto).comp hsub_c.tendsto)
      have hrp_at := ((hsub_c.rpow_const (p := γ + δ * (2 - γ) - 2)
        (Or.inl hts₀.ne')).const_mul M).tendsto
      refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_
        (by simpa using (hrp_at.mul hw_at).add hC_at)
      filter_upwards [hU] with p hp
      calc ‖C (t - p.1) (w p.2) - C (t - p₀.1) (w p₀.2)‖
          ≤ ‖C (t - p.1) (w p.2 - w p₀.2)‖ + ‖C (t - p.1) (w p₀.2) - C (t - p₀.1) (w p₀.2)‖ := by
            simpa [map_sub, sub_add_sub_cancel] using norm_add_le (C (t - p.1) (w p.2 - w p₀.2))
              (C (t - p.1) (w p₀.2) - C (t - p₀.1) (w p₀.2))
        _ ≤ M * (t - p.1) ^ (γ + δ * (2 - γ) - 2) * ‖w p.2 - w p₀.2‖ +
              ‖C (t - p.1) (w p₀.2) - C (t - p₀.1) (w p₀.2)‖ := by
            gcongr; exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
              (hM _ ⟨sub_pos.mpr hp.1.2, by linarith [hp.1.1]⟩) (norm_nonneg _))
    exact (((((continuous_fst.sub continuous_snd).continuousAt.rpow_const
      (Or.inl (sub_pos.mpr hp₀.2.1).ne')).div_const _).smul hCw)).continuousWithinAt
  let K : ℝ → ℝ → X := fun s τ ↦ Δ.indicator G (s, τ)
  let W : ℝ := weightedContinuousNorm μ 0 t w; let C_bd : ℝ := t ^ (γ - 1) / Real.Gamma γ * M * W
  let b₁ : ℝ → ℝ := (Ioo 0 t).indicator fun s ↦ (t - s) ^ (-μ)
  let b₂ : ℝ → ℝ := (Ioo 0 t).indicator fun τ ↦ C_bd * τ ^ (-μ)
  have hb₁ : Integrable b₁ volume := (integrable_indicator_iff measurableSet_Ioo).mpr <|
    (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le).mp <| by
      simpa [sub_self] using ((intervalIntegral.intervalIntegrable_rpow'
        (a := 0) (b := t) (by linarith : -1 < -μ)).comp_sub_left t).symm
  have hb₂ : Integrable b₂ volume := (integrable_indicator_iff measurableSet_Ioo).mpr <|
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le).mp
      (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < -μ))).const_mul C_bd
  have hK_int : Integrable (uncurry K) (volume.prod volume) := by
    refine (hb₁.mul_prod hb₂).mono' ((aestronglyMeasurable_indicator_iff hΔ_open.measurableSet).mpr
      (hG_cont.aestronglyMeasurable hΔ_open.measurableSet)) (.of_forall fun p ↦ ?_)
    have hCbd_nn : 0 ≤ C_bd := mul_nonneg (mul_nonneg
      (div_nonneg (Real.rpow_nonneg ht.le _) (Real.Gamma_pos_of_pos hγ_pos).le) hM_pos.le)
      (weightedContinuousNorm_nonneg μ 0 t w)
    by_cases hp : p ∈ Δ
    · have hs : p.1 ∈ Ioo 0 t := ⟨hp.1.trans hp.2.1, hp.2.2⟩
      have hτ : p.2 ∈ Ioo 0 t := ⟨hp.1, hp.2.1.trans hp.2.2⟩
      have hGγ : 0 < Real.Gamma γ := Real.Gamma_pos_of_pos hγ_pos
      have hwτ : ‖w p.2‖ ≤ W * p.2 ^ (-μ) := by
        have h1 := mul_le_mul_of_nonneg_left
          (norm_rpow_smul_le_weightedContinuousNorm hw ⟨hτ.1, hτ.2.le⟩)
          (Real.rpow_nonneg hτ.1.le (-μ))
        rwa [sub_zero, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hτ.1.le _), ← mul_assoc,
          ← Real.rpow_add hτ.1, neg_add_cancel, Real.rpow_zero, one_mul, mul_comm (p.2 ^ (-μ))]
          at h1
      have hCts : ‖C (t - p.1)‖ ≤ M * (t - p.1) ^ (-μ) := by
        simpa [show -μ = γ + δ * (2 - γ) - 2 by dsimp [μ]; ring] using
          hM (t - p.1) ⟨sub_pos.mpr hp.2.2, by linarith [hs.1]⟩
      change ‖Δ.indicator G p‖ ≤ b₁ p.1 * b₂ p.2; rw [indicator_of_mem hp]
      dsimp only [G, b₁, b₂, C_bd]; rw [indicator_of_mem hs, indicator_of_mem hτ, norm_smul,
        Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg (sub_pos.mpr hp.2.1).le _) hGγ.le)]
      exact (mul_le_mul (div_le_div_of_nonneg_right (Real.rpow_le_rpow (sub_pos.mpr hp.2.1).le
          (by linarith [hp.1, hp.2.2]) (by linarith)) hGγ.le)
        ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul hCts hwτ (norm_nonneg _)
          (mul_nonneg hM_pos.le (Real.rpow_nonneg (sub_pos.mpr hp.2.2).le _))))
        (norm_nonneg _) (div_nonneg (Real.rpow_nonneg ht.le _) hGγ.le)).trans_eq (by ring)
    · change ‖Δ.indicator G p‖ ≤ b₁ p.1 * b₂ p.2; rw [indicator_of_notMem hp, norm_zero]
      exact mul_nonneg
        (indicator_nonneg (s := Ioo 0 t) (fun _ h ↦ Real.rpow_nonneg (sub_pos.mpr h.2).le _) p.1)
        (indicator_nonneg (s := Ioo 0 t)
          (fun _ h ↦ mul_nonneg hCbd_nn (Real.rpow_nonneg h.1.le _)) p.2)
  have hslice_s : ∀ s ∈ Ioo 0 t, ∫ τ, K s τ = C (t - s) (riemannLiouvilleIntegral γ 0 w s) :=
    fun s hs ↦ by
      have heq : (fun τ ↦ K s τ) = (Ioo 0 s).indicator
          (fun τ ↦ ((s - τ) ^ (γ - 1) / Real.Gamma γ) • C (t - s) (w τ)) := by
        ext τ; change Δ.indicator G (s, τ) = _; by_cases hτ : τ ∈ Ioo 0 s
        · rw [indicator_of_mem (show (s, τ) ∈ Δ from ⟨hτ.1, hτ.2, hs.2⟩), indicator_of_mem hτ]
        · rw [indicator_of_notMem (fun (h : (s, τ) ∈ Δ) ↦ hτ ⟨h.1, h.2.1⟩), indicator_of_notMem hτ]
      rw [heq, integral_indicator measurableSet_Ioo, riemannLiouvilleIntegral_def,
        ← (C (t - s)).integral_comp_comm
          (riemannLiouvilleIntegrable_of_memWeightedContinuousOn hγ_pos hμ hw ⟨hs.1.le, hs.2.le⟩)]
      exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ (map_smul _ _ _).symm
  have hslice_τ : ∀ τ ∈ Ioo 0 t, ∫ s, K s τ = opRLIntegralVal γ C (t - τ) (w τ) :=
    fun τ hτ ↦ by
      have heq : (fun s ↦ K s τ) = (Ioo τ t).indicator
          (fun s ↦ ((s - τ) ^ (γ - 1) / Real.Gamma γ) • C (t - s) (w τ)) := by
        ext s; change Δ.indicator G (s, τ) = _; by_cases hs : s ∈ Ioo τ t
        · rw [indicator_of_mem (show (s, τ) ∈ Δ from ⟨hτ.1, hs.1, hs.2⟩), indicator_of_mem hs]
        · rw [indicator_of_notMem (fun (h : (s, τ) ∈ Δ) ↦ hs ⟨h.2.1, h.2.2⟩),
            indicator_of_notMem hs]
      rw [heq, integral_indicator measurableSet_Ioo, opRLIntegralVal_def,
        riemannLiouvilleIntegral_def, ← integral_Ioc_eq_integral_Ioo,
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hτ.2.le,
        ← intervalIntegral.integral_of_le (sub_pos.mpr hτ.2).le]
      have hcomp := intervalIntegral.integral_comp_sub_left
        (fun u ↦ ((t - τ - u) ^ (γ - 1) / Real.Gamma γ) • C u (w τ)) t (a := τ) (b := t)
      simp only [sub_self] at hcomp; rw [← hcomp]
      exact intervalIntegral.integral_congr fun s _ ↦ by rw [show t - τ - (t - s) = s - τ by ring]
  refine ⟨(hK_int.integral_prod_left.integrableOn).congr_fun hslice_s measurableSet_Ioo,
    (hK_int.integral_prod_right.integrableOn).congr_fun hslice_τ measurableSet_Ioo, ?_⟩
  have hl : (∫ s, ∫ τ, K s τ) = ∫ s in Ioo 0 t, C (t - s) (riemannLiouvilleIntegral γ 0 w s) := by
    rw [← integral_indicator measurableSet_Ioo]; congr 1; ext s; by_cases hs : s ∈ Ioo 0 t
    · rw [indicator_of_mem hs, hslice_s s hs]
    · rw [indicator_of_notMem hs, show (fun τ ↦ K s τ) = fun _ ↦ 0 from funext fun _ ↦
        indicator_of_notMem (s := Δ) (fun h ↦ hs ⟨h.1.trans h.2.1, h.2.2⟩) G, integral_zero]
  have hr : (∫ τ, ∫ s, K s τ) = ∫ τ in Ioo 0 t, opRLIntegralVal γ C (t - τ) (w τ) := by
    rw [← integral_indicator measurableSet_Ioo]; congr 1; ext τ; by_cases hτ : τ ∈ Ioo 0 t
    · rw [indicator_of_mem hτ, hslice_τ τ hτ]
    · rw [indicator_of_notMem hτ, show (fun s ↦ K s τ) = fun _ ↦ 0 from funext fun _ ↦
        indicator_of_notMem (s := Δ) (fun h ↦ hτ ⟨h.1, h.2.1.trans h.2.2⟩) G, integral_zero]
  rw [← hl, ← hr, integral_integral_swap hK_int]
/-- Homogeneous mild uniqueness: if $w \in C_{(1 - \delta)(2 - \gamma)}([0, T]; X)$ for every
$T > 0$ satisfies $I_{0^+}^\gamma w(t) \in D(\mathcal{A})$ and
$w(t) = \mathcal{A} (I_{0^+}^\gamma w(t))$ for all $t > 0$, then $w(t) = 0$ for all $t > 0$. -/
theorem eq_zero_of_mild_homogeneous_zero {γ δ : ℝ} {C : ℝ → (X →L[ℝ] X)} {w : ℝ → X}
    (hγ₁ : 1 < γ) (hγ₂ : γ < 2) (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hC : IsFractionalCosineFamily γ δ C)
    (hw_mem : ∀ T > 0, MemWeightedContinuousOn ((1 - δ) * (2 - γ)) 0 T w)
    (hw_eq : ∀ t > 0, ∃ hm : riemannLiouvilleIntegral γ 0 w t ∈
      (fractionalCosineGenerator γ δ C).domain,
      w t = fractionalCosineGenerator γ δ C ⟨riemannLiouvilleIntegral γ 0 w t, hm⟩) :
    ∀ t > 0, w t = 0 := by
  let μ : ℝ := (1 - δ) * (2 - γ); let β : ℝ := 2 * γ + δ * (2 - γ) - 1
  have hμ : μ < 1 := hilferCompExp_lt_one hγ₁ hγ₂ hδ₀
  have hγ_pos : 0 < γ := zero_lt_one.trans hγ₁
  have hsin_pos : 0 < γ + δ * (2 - γ) - 1 := hilferSinExp_pos hγ₁ hγ₂ hδ₀
  have hβ_pos : 0 < β := by linarith [hsin_pos, hilferSinExp_def γ δ]
  have h3β_pos : 0 < 3 - β := by
    rw [show 3 - β = (2 - γ) * (2 - δ) by dsimp [β]; ring]; exact mul_pos (sub_pos.mpr hγ₂) (by
      linarith)
  have hRL_β_zero : ∀ s > 0, riemannLiouvilleIntegral β 0 w s = 0 := fun s hs ↦ by
    obtain ⟨hint₁, hint₂, hconv⟩ :=
      integral_cosine_conv_riemannLiouville_eq hγ₁ hγ₂ hδ₀ hC hs (hw_mem s hs)
    have hpt : ∀ τ ∈ Ioo 0 s,
        ((s - τ) ^ ((γ + δ * (2 - γ) - 1) - 1) / Real.Gamma (γ + δ * (2 - γ) - 1)) •
          riemannLiouvilleIntegral γ 0 w τ =
        C (s - τ) (riemannLiouvilleIntegral γ 0 w τ) - opRLIntegralVal γ C (s - τ) (w τ) :=
      fun τ hτ ↦ by
        obtain ⟨hm, hwτ⟩ := hw_eq τ hτ.1
        have hc := cosine_eq_rlKernel_add_opRLIntegral_generator hγ₁ hγ₂ hδ₀ hC
          (sub_pos.mpr hτ.2) hm
        rw [← hwτ, rlKernel_def] at hc; rw [hc, add_sub_cancel_right]
    have hcomp : riemannLiouvilleIntegral (γ + δ * (2 - γ) - 1) 0
        (riemannLiouvilleIntegral γ 0 w) s = riemannLiouvilleIntegral β 0 w s := by
      rw [riemannLiouvilleIntegral_comp_of_memWeightedContinuousOn
        hsin_pos hγ_pos hμ (hw_mem s hs) ⟨hs.le, le_rfl⟩]; congr 1; dsimp [β]; ring
    rw [← hcomp, riemannLiouvilleIntegral_def,
      setIntegral_congr_fun measurableSet_Ioo hpt, integral_sub hint₁ hint₂, hconv, sub_self]
  intro t ht
  have hRL_3_zero : ∀ s ∈ Ioc 0 t, riemannLiouvilleIntegral 3 0 w s = 0 := fun s hs ↦ by
    have hc := riemannLiouvilleIntegral_comp_of_memWeightedContinuousOn h3β_pos hβ_pos hμ
      (hw_mem t ht) ⟨hs.1.le, hs.2⟩
    rw [sub_add_cancel] at hc
    rw [← hc, riemannLiouvilleIntegral_congr (g := 0) (fun u hu ↦ hRL_β_zero u hu.1),
      riemannLiouvilleIntegral_zero]
  let J : (ℝ → X) → (ℝ → X) := riemannLiouvilleIntegral (3 / 4) 0
  have h34_0 : 0 < (3 : ℝ) / 4 := by norm_num
  have hinj : ∀ g : ℝ → X, MemWeightedContinuousOn μ 0 t g → EqOn (J g) 0 (Ioc 0 t) →
      EqOn g 0 (Ioc 0 t) := fun g hg hJg ↦
    eqOn_zero_of_riemannLiouvilleIntegral_eq_zero_of_memWeightedContinuousOn h34_0 (by norm_num) hμ
      hg hJg
  have hw₀ := hw_mem t ht
  have hw₁ := memWeightedContinuousOn_riemannLiouvilleIntegral h34_0 hμ hw₀
  have hw₂ := memWeightedContinuousOn_riemannLiouvilleIntegral h34_0 hμ hw₁
  have hw₃ := memWeightedContinuousOn_riemannLiouvilleIntegral h34_0 hμ hw₂
  refine hinj w hw₀ (hinj _ hw₁ (hinj _ hw₂ (hinj _ hw₃ fun s hs ↦ ?_))) ⟨ht, le_rfl⟩
  dsimp only [J]
  rw [riemannLiouvilleIntegral_comp_of_memWeightedContinuousOn h34_0 h34_0 hμ hw₂ ⟨hs.1.le, hs.2⟩,
    riemannLiouvilleIntegral_comp_of_memWeightedContinuousOn (by norm_num) h34_0 hμ hw₁
      ⟨hs.1.le, hs.2⟩,
    riemannLiouvilleIntegral_comp_of_memWeightedContinuousOn (by norm_num) h34_0 hμ hw₀
      ⟨hs.1.le, hs.2⟩, show (3 : ℝ) / 4 + 3 / 4 + 3 / 4 + 3 / 4 = 3 by norm_num]
  exact hRL_3_zero s hs
/-- Generator uniqueness: a generator $\mathcal{A}$ corresponds to at most one general fractional
cosine operator family of order $1 < \gamma < 2$ and type $0 \le \delta \le 1$. -/
theorem eq_of_fractionalCosineGenerator_eq {γ δ : ℝ} {C₁ C₂ : ℝ → (X →L[ℝ] X)}
    (hγ₁ : 1 < γ) (hγ₂ : γ < 2) (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (hC₁ : IsFractionalCosineFamily γ δ C₁) (hC₂ : IsFractionalCosineFamily γ δ C₂)
    (hA : fractionalCosineGenerator γ δ C₁ = fractionalCosineGenerator γ δ C₂) :
    ∀ t > 0, C₁ t = C₂ t := by
  have hγ_pos : 0 < γ := zero_lt_one.trans hγ₁
  obtain ⟨hdom_eq, hfun_eq⟩ := LinearPMap.ext_iff.mp hA
  intro t ht; ext x; rw [← sub_eq_zero]; let w : ℝ → X := fun s ↦ C₁ s x - C₂ s x
  refine eq_zero_of_mild_homogeneous_zero (w := w) hγ₁ hγ₂ hδ₀ hδ₁ hC₁
    (fun T _ ↦ (memWeightedContinuousOn_cosine hC₁ T x).sub
      (memWeightedContinuousOn_cosine hC₂ T x)) (fun s hs ↦ ?_) t ht
  have hsub : riemannLiouvilleIntegral γ 0 w s =
      opRLIntegralVal γ C₁ s x - opRLIntegralVal γ C₂ s x :=
    riemannLiouvilleIntegral_sub (riemannLiouvilleIntegrable_cosine hγ₁ hγ₂ hδ₀ hC₁ hγ_pos s x)
      (riemannLiouvilleIntegrable_cosine hγ₁ hγ₂ hδ₀ hC₂ hγ_pos s x)
  have hm₁ := opRLIntegralVal_mem_domain_generator hγ₁ hγ₂ hδ₀ hC₁ hs x
  have hm₂' := opRLIntegralVal_mem_domain_generator hγ₁ hγ₂ hδ₀ hC₂ hs x
  have hm₂ : opRLIntegralVal γ C₂ s x ∈ (fractionalCosineGenerator γ δ C₁).domain :=
    hdom_eq.symm ▸ hm₂'
  refine ⟨hsub ▸ Submodule.sub_mem _ hm₁ hm₂, ?_⟩
  have hlin : fractionalCosineGenerator γ δ C₁
      ⟨riemannLiouvilleIntegral γ 0 w s, hsub ▸ Submodule.sub_mem _ hm₁ hm₂⟩ =
      fractionalCosineGenerator γ δ C₁ ⟨opRLIntegralVal γ C₁ s x, hm₁⟩ -
        fractionalCosineGenerator γ δ C₁ ⟨opRLIntegralVal γ C₂ s x, hm₂⟩ := by
    rw [← (fractionalCosineGenerator γ δ C₁).map_sub ⟨_, hm₁⟩ ⟨_, hm₂⟩]; congr 1; ext; exact hsub
  rw [hlin, fractionalCosineGenerator_opRLIntegralVal hγ₁ hγ₂ hδ₀ hC₁ hs x,
    (hfun_eq (hf := hm₂) (hg := hm₂')).trans
      (fractionalCosineGenerator_opRLIntegralVal hγ₁ hγ₂ hδ₀ hC₂ hs x)]; dsimp only [w]; abel

/-- Differentiability of $s \mapsto (J_s^\alpha C)(y)$ on $(0, \infty)$ for $\alpha > 1$. -/
theorem hasDerivAt_opRLIntegralVal_cosine {γ δ α t : ℝ} {C : ℝ → (X →L[ℝ] X)} (hγ₁ : 1 < γ)
    (hγ₂ : γ < 2) (hδ₀ : 0 ≤ δ) (hC : IsFractionalCosineFamily γ δ C) (hα : 1 < α) (ht : 0 < t)
    (y : X) : HasDerivAt (fun s ↦ opRLIntegralVal α C s y) (opRLIntegralVal (α - 1) C t y) t := by
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have hg_cont := continuousOn_opRLIntegralVal_cosine hγ₁ hγ₂ hδ₀ hC hα1 y
  refine (intervalIntegral.integral_hasDerivAt_right
    ((memWeightedContinuousOn_opRLIntegralVal_cosine hγ₁ hγ₂ hδ₀ hC hα1 t y).intervalIntegrable
      (hilferCompExp_lt_one hγ₁ hγ₂ hδ₀) ⟨ht.le, le_rfl⟩)
    (hg_cont.stronglyMeasurableAtFilter isOpen_Ioi t ht)
    (hg_cont.continuousAt (Ioi_mem_nhds ht))).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with s (hs : 0 < s)
  rw [intervalIntegral.integral_of_le hs.le, integral_Ioc_eq_integral_Ioo,
    ← riemannLiouvilleIntegral_one 0 (fun τ ↦ opRLIntegralVal (α - 1) C τ y) s,
    riemannLiouvilleIntegral_opRLIntegralVal_cosine hγ₁ hγ₂ hδ₀ hC zero_lt_one hα1 s y,
    add_sub_cancel]
/-- Explicit derivative of $s \mapsto C(s)x$ at $t > 0$ for $x \in D(\mathcal{A})$. -/
theorem hasDerivAt_cosine_of_mem_domain {γ δ t : ℝ} {C : ℝ → (X →L[ℝ] X)} {x : X}
    (hγ₁ : 1 < γ) (hγ₂ : γ < 2) (hδ₀ : 0 ≤ δ) (hC : IsFractionalCosineFamily γ δ C)
    (hx : x ∈ (fractionalCosineGenerator γ δ C).domain) (ht : 0 < t) :
    HasDerivAt (fun s ↦ C s x) (((γ + δ * (2 - γ) - 2) / Real.Gamma (γ + δ * (2 - γ) - 1) *
      t ^ (γ + δ * (2 - γ) - 3)) • x +
      opRLIntegralVal (γ - 1) C t (fractionalCosineGenerator γ δ C ⟨x, hx⟩)) t := by
  have hk : HasDerivAt (fun s : ℝ ↦ rlKernel (γ + δ * (2 - γ) - 1) s • x)
      (((γ + δ * (2 - γ) - 2) / Real.Gamma (γ + δ * (2 - γ) - 1) *
        t ^ (γ + δ * (2 - γ) - 3)) • x) t := by
    have hrp := ((Real.hasDerivAt_rpow_const (x := t) (p := γ + δ * (2 - γ) - 2)
      (Or.inl ht.ne')).div_const (Real.Gamma (γ + δ * (2 - γ) - 1))).smul_const x
    refine (hrp.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
    · dsimp only [rlKernel_def]; rw [show γ + δ * (2 - γ) - 1 - 1 = γ + δ * (2 - γ) - 2 by ring]
    · congr 1; rw [show γ + δ * (2 - γ) - 2 - 1 = γ + δ * (2 - γ) - 3 by ring, mul_div_right_comm]
  exact (hk.add (hasDerivAt_opRLIntegralVal_cosine hγ₁ hγ₂ hδ₀ hC hγ₁ ht
    (fractionalCosineGenerator γ δ C ⟨x, hx⟩))).congr_of_eventuallyEq
    (eventuallyEq_of_mem (Ioi_mem_nhds ht) fun s (hs : 0 < s) ↦
      cosine_eq_rlKernel_add_opRLIntegral_generator hγ₁ hγ₂ hδ₀ hC hs hx)
/-- $C^1$ regularity on $(0, \infty)$: for $x \in D(\mathcal{A})$, $t \mapsto C(t)x$ belongs to
$C^1((0, \infty); X)$. -/
theorem contDiffOn_one_cosine_of_mem_domain {γ δ : ℝ} {C : ℝ → (X →L[ℝ] X)} {x : X}
    (hγ₁ : 1 < γ) (hγ₂ : γ < 2) (hδ₀ : 0 ≤ δ) (hC : IsFractionalCosineFamily γ δ C)
    (hx : x ∈ (fractionalCosineGenerator γ δ C).domain) :
    ContDiffOn ℝ 1 (fun t ↦ C t x) (Ioi 0) := by
  rw [contDiffOn_one_iff_derivWithin isOpen_Ioi.uniqueDiffOn]
  have hcont_f' : ContinuousOn (fun t : ℝ ↦ ((γ + δ * (2 - γ) - 2) /
      Real.Gamma (γ + δ * (2 - γ) - 1) * t ^ (γ + δ * (2 - γ) - 3)) • x +
      opRLIntegralVal (γ - 1) C t (fractionalCosineGenerator γ δ C ⟨x, hx⟩)) (Ioi 0) :=
    ((continuousOn_const.mul ((continuousOn_id (s := Ioi 0)).rpow_const
      fun t (ht : 0 < t) ↦ Or.inl ht.ne')).smul continuousOn_const).add
      (continuousOn_opRLIntegralVal_cosine hγ₁ hγ₂ hδ₀ hC (sub_pos.mpr hγ₁) _)
  exact ⟨fun t (ht : 0 < t) ↦
    (hasDerivAt_cosine_of_mem_domain hγ₁ hγ₂ hδ₀ hC hx ht).differentiableAt.differentiableWithinAt,
    hcont_f'.congr fun t (ht : 0 < t) ↦ by
      rw [derivWithin_of_isOpen isOpen_Ioi ht,
        (hasDerivAt_cosine_of_mem_domain hγ₁ hγ₂ hδ₀ hC hx ht).deriv]⟩

/-- Concrete model: on any real Banach space $X$, the scalar-kernel identity family
$C_0(t) = g_{\gamma + \delta(2 - \gamma) - 1}(t)\, I_X$ is a general fractional cosine operator
family of order $1 < \gamma < 2$ and type $\delta \ge 0$. -/
theorem isFractionalCosineFamily_rlKernel_id {γ δ : ℝ} (hγ₁ : 1 < γ) (hγ₂ : γ < 2) (hδ₀ : 0 ≤ δ) :
    IsFractionalCosineFamily γ δ
      (fun t ↦ rlKernel (γ + δ * (2 - γ) - 1) t • ContinuousLinearMap.id ℝ X) := by
  let ν : ℝ := γ + δ * (2 - γ) - 1; have hν : 0 < ν := hilferSinExp_pos hγ₁ hγ₂ hδ₀
  have hγ_pos : 0 < γ := zero_lt_one.trans hγ₁
  let C₀ : ℝ → (X →L[ℝ] X) := fun t ↦ rlKernel ν t • ContinuousLinearMap.id ℝ X
  refine ⟨fun _ ↦ (((continuousOn_id (s := Ioi 0)).rpow_const
    fun t (ht : 0 < t) ↦ Or.inl ht.ne').div_const _).smul continuousOn_const, fun x ↦ ?_,
    fun _ _ _ _ ↦ ?_, fun t s ht hs x ↦ ?_⟩
  · refine tendsto_const_nhds.congr'
      (eventuallyEq_of_mem self_mem_nhdsWithin fun t (ht : 0 < t) ↦ ?_)
    dsimp only [C₀, rlKernel_def]; rw [smul_apply, ContinuousLinearMap.id_apply, smul_smul]; congr 1
    rw [div_eq_mul_inv, ← mul_assoc, ← Real.rpow_add ht,
      show 2 - γ - δ * (2 - γ) + (ν - 1) = 0 by dsimp [ν]; ring, Real.rpow_zero, one_mul]
  · ext x; dsimp only [C₀]
    simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply]
    exact smul_comm _ _ x
  · change C₀ s (opRLIntegralVal γ C₀ t x) - opRLIntegralVal γ C₀ s (C₀ t x) =
      rlKernel ν s • opRLIntegralVal γ C₀ t x - rlKernel ν t • opRLIntegralVal γ C₀ s x
    have hJ : ∀ r > 0, ∀ z : X, opRLIntegralVal γ C₀ r z = rlKernel (γ + ν) r • z := fun r hr z ↦
      riemannLiouvilleIntegral_rlKernel_smul hγ_pos hν hr z
    rw [hJ t ht x, show C₀ t x = rlKernel ν t • x from rfl, opRLIntegralVal_map_smul, hJ s hs x]
    rfl
end GeneratorProperties

end Papers.arxiv_1907_11470
