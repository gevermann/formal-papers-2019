module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debbie Leung, Andreas Winter, Nengkun Yu,
   "LOCC protocols with bounded width per round optimize convex functions", arXiv:1904.10985,
   https://arxiv.org/abs/1904.10985, DOI: https://doi.org/10.1142/S0129055X21500136. Original
   paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.POVM
public import Mathlib.Analysis.Convex.Extreme
import Papers.arxiv_1904_10985.MatrixSum
import Papers.arxiv_1904_10985.SparseDecomp
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Module

/-!
# Extremal POVMs (Lemma 6) and proportional sparse POVM decompositions

This module formalizes **Lemma 6** (`main.tex:810-815`, Watrous Corollary 2.48) of Leung, Winter,
and Yu (`arXiv:1904.10985`) and the proportional sparse POVM decompositions powering both finite-
and infinite-width branches of Theorem 4 (`main.tex:736-753`):

- `povmSet` and `countablePOVMSet`: the convex sets of finite-outcome (bridging directly to
  `Cslib.Quantum.POVM`) and arbitrary-outcome POVMs on `ℂ^ι`.
- `extremal_povm_card_support_le` and `extremal_countable_povm_ncard_support_le`
  (**Lemma 6**, `main.tex:810-815`): any extremal POVM on a `d`-dimensional Hilbert space has at
  most `d^2` nonzero POVM elements.
- `exists_finite_proportional_sparse_povm_decomp` and
  `exists_countable_proportional_sparse_povm_decomp`: any finite (respectively arbitrary/countable)
  POVM `(E_a)` decomposes as a finite (respectively countable) convex combination of POVMs whose
  elements are nonnegative scalar multiples `c_{k,a} • E_a` and each of which has at most `d^2`
  nonzero elements.
-/

public section

namespace Papers.arxiv_1904_10985

open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.L2Operator ENNReal
open Matrix Finset Set

/-! ### 1. Trace positivity helper for PSD matrices -/

section PSDTraceHelper

/-- For a nonzero positive semidefinite complex matrix `M`, the real part of its trace is
strictly positive. -/
theorem posSemidef_re_trace_pos {ι : Type*} [Fintype ι] {M : Matrix ι ι ℂ}
    (hM : M.PosSemidef) (hne : M ≠ 0) : 0 < M.trace.re := by
  have htr_nn : 0 ≤ M.trace.re := (Complex.nonneg_iff.mp hM.trace_nonneg).1
  refine lt_of_le_of_ne htr_nn ?_
  intro h0
  have htr0 : M.trace = 0 := by
    rw [← IsHermitian.ofReal_re_trace hM.isHermitian, ← h0, Complex.ofReal_zero]
  exact hne (hM.trace_eq_zero_iff.mp htr0)

/-- A real nonnegative scalar multiple of a positive semidefinite complex matrix is positive
semidefinite. -/
theorem posSemidef_real_smul {ι : Type*} {M : Matrix ι ι ℂ} (hM : M.PosSemidef)
    {c : ℝ} (hc : 0 ≤ c) : (c • M).PosSemidef :=
  hM.smul hc

private noncomputable def maxMixedState (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Matrix ι ι ℂ :=
  (Fintype.card ι : ℝ)⁻¹ • (1 : Matrix ι ι ℂ)

private noncomputable def normalizedEffect {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  if M = 0 then maxMixedState ι else (M.trace.re)⁻¹ • M

private theorem maxMixed_mem_traceOneHermitianAffine (ι : Type*) [Fintype ι] [Nonempty ι]
    [DecidableEq ι] :
    maxMixedState ι ∈ traceOneHermitianAffine ι := by
  have hd_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  refine mem_traceOneHermitianAffine_iff.mpr ⟨?_, ?_⟩
  · change (((Fintype.card ι : ℝ)⁻¹ • (1 : Matrix ι ι ℂ))).IsHermitian
    rw [IsHermitian, conjTranspose_smul, star_trivial, conjTranspose_one]
  · rw [maxMixedState, Matrix.trace_smul, Complex.real_smul, Matrix.trace_one,
      ← Complex.ofReal_natCast, ← Complex.ofReal_mul, inv_mul_cancel₀ hd_pos.ne',
      Complex.ofReal_one]

private theorem normalizedEffect_mem_traceOneHermitianAffine {ι : Type*} [Fintype ι] [Nonempty ι]
    [DecidableEq ι] {M : Matrix ι ι ℂ} (hM : M.PosSemidef) :
    normalizedEffect M ∈ traceOneHermitianAffine ι := by
  unfold normalizedEffect
  split_ifs with h0
  · exact maxMixed_mem_traceOneHermitianAffine ι
  · have ht_pos : 0 < M.trace.re := posSemidef_re_trace_pos hM h0
    refine mem_traceOneHermitianAffine_iff.mpr ⟨?_, ?_⟩
    · rw [IsHermitian, conjTranspose_smul, star_trivial, hM.isHermitian.eq]
    · rw [Matrix.trace_smul, Complex.real_smul, ← IsHermitian.ofReal_re_trace hM.isHermitian,
        Complex.ofReal_re, ← Complex.ofReal_mul, inv_mul_cancel₀ ht_pos.ne', Complex.ofReal_one]

private theorem prob_smul_normalizedEffect {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : M.PosSemidef) :
    (M.trace.re / (Fintype.card ι : ℝ)) • normalizedEffect M =
      (Fintype.card ι : ℝ)⁻¹ • M := by
  unfold normalizedEffect
  split_ifs with h0
  · rw [h0, Matrix.trace_zero, Complex.zero_re, zero_div, zero_smul, smul_zero]
  · have ht_pos : 0 < M.trace.re := posSemidef_re_trace_pos hM h0
    rw [smul_smul, div_eq_mul_inv, mul_comm _ (Fintype.card ι : ℝ)⁻¹, mul_assoc,
      mul_inv_cancel₀ ht_pos.ne', mul_one]

private theorem hasSum_povm_trace_div_card {A ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {E : A → Matrix ι ι ℂ} (hE_sum : HasSum E 1) :
    HasSum (fun a => (E a).trace.re / (Fintype.card ι : ℝ)) 1 := by
  have hd_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let L : Matrix ι ι ℂ →ₗ[ℝ] ℝ :=
    { toFun := fun M => M.trace.re
      map_add' := fun X Y => by simp [Matrix.trace_add]
      map_smul' := fun c X => by simp [Matrix.trace_smul] }
  have hdiv := (hE_sum.map L L.continuous_of_finiteDimensional).mul_right (Fintype.card ι : ℝ)⁻¹
  simp only [L, Function.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, Matrix.trace_one,
    Complex.natCast_re, mul_inv_cancel₀ hd_pos.ne'] at hdiv
  exact hdiv.congr_fun fun a => by simp [div_eq_mul_inv]

private theorem card_smul_maxMixedState (ι : Type*) [Fintype ι] [Nonempty ι] [DecidableEq ι] :
    (Fintype.card ι : ℝ) • maxMixedState ι = 1 := by
  have hd_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [maxMixedState, smul_smul, mul_inv_cancel₀ hd_pos.ne', one_smul]

private theorem normalizedEffect_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : M.PosSemidef) : (normalizedEffect M).PosSemidef := by
  unfold normalizedEffect
  split_ifs with h0
  · exact PosSemidef.one.smul (inv_nonneg.mpr (Nat.cast_nonneg _))
  · exact hM.smul (inv_nonneg.mpr (posSemidef_re_trace_pos hM h0).le)

private theorem finite_povm_barycentre_data {A ι : Type*} [Fintype A] [Fintype ι] [Nonempty ι]
    [DecidableEq ι] {E : A → Matrix ι ι ℂ} (hE_psd : ∀ a, (E a).PosSemidef)
    (hE_sum : ∑ a, E a = 1) :
    (∀ a, normalizedEffect (E a) ∈ traceOneHermitianAffine ι) ∧
    (fun a => (E a).trace.re / (Fintype.card ι : ℝ)) ∈
      barycentreDistSet (fun a => normalizedEffect (E a)) (maxMixedState ι) := by
  have hd_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨fun a => normalizedEffect_mem_traceOneHermitianAffine (hE_psd a),
    mem_barycentreDistSet_iff.mpr ⟨fun a =>
      div_nonneg (Complex.nonneg_iff.mp (hE_psd a).trace_nonneg).1 hd_pos.le, ?_, ?_⟩⟩
  · simp only [← Finset.sum_div, ← Complex.re_sum, ← Matrix.trace_sum, hE_sum,
      Matrix.trace_one, Complex.natCast_re]
    exact div_self hd_pos.ne'
  · simp_rw [show ∀ a, ((E a).trace.re / (Fintype.card ι : ℝ)) • normalizedEffect (E a) =
        (Fintype.card ι : ℝ)⁻¹ • E a from fun a => prob_smul_normalizedEffect (hE_psd a),
      ← Finset.smul_sum, hE_sum]
    rfl

private theorem countable_povm_barycentre_data {A ι : Type*} [Fintype ι] [Nonempty ι]
    [DecidableEq ι] {E : A → Matrix ι ι ℂ} (hE_psd : ∀ a, (E a).PosSemidef)
    (hE_sum : HasSum E 1) :
    (∀ a, normalizedEffect (E a) ∈ traceOneHermitianAffine ι) ∧
    (∀ a, 0 ≤ (E a).trace.re / (Fintype.card ι : ℝ)) ∧
    HasSum (fun a => (E a).trace.re / (Fintype.card ι : ℝ)) 1 ∧
    HasSum (fun a => ((E a).trace.re / (Fintype.card ι : ℝ)) • normalizedEffect (E a))
      (maxMixedState ι) := by
  have hd_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  exact ⟨fun a => normalizedEffect_mem_traceOneHermitianAffine (hE_psd a),
    fun a => div_nonneg (Complex.nonneg_iff.mp (hE_psd a).trace_nonneg).1 hd_pos.le,
    hasSum_povm_trace_div_card hE_sum,
    (hE_sum.const_smul (Fintype.card ι : ℝ)⁻¹).congr_fun fun a =>
      prob_smul_normalizedEffect (hE_psd a)⟩

end PSDTraceHelper

/-! ### 2. Convex set of POVMs and Lemma 6 -/

section ExtremalPOVM

/-- The set of finite-outcome POVMs on `ℂ^ι` with outcome type `A`, viewed as functions
`A → Matrix ι ι ℂ`. This is in 1-to-1 correspondence with `Cslib.Quantum.POVM A ι`. -/
def povmSet (A ι : Type*) [Fintype A] [DecidableEq ι] : Set (A → Matrix ι ι ℂ) :=
  {E | (∀ a, (E a).PosSemidef) ∧ ∑ a, E a = 1}

theorem mem_povmSet_iff {A ι : Type*} [Fintype A] [DecidableEq ι]
    {E : A → Matrix ι ι ℂ} :
    E ∈ povmSet A ι ↔ (∀ a, (E a).PosSemidef) ∧ ∑ a, E a = 1 :=
  Iff.rfl

/-- Every `Cslib.Quantum.POVM A ι` gives an element of `povmSet A ι`. -/
theorem effect_mem_povmSet {A ι : Type*} [Fintype A] [Fintype ι] [DecidableEq ι]
    (M : Cslib.Quantum.POVM A ι) : M.effect ∈ povmSet A ι :=
  ⟨M.posSemidef, M.sum_effect⟩

/-- `povmSet A ι` is convex. -/
theorem convex_povmSet (A ι : Type*) [Fintype A] [DecidableEq ι] :
    Convex ℝ (povmSet A ι) := by
  intro E hE F hF a b ha hb hab
  refine ⟨fun x => (hE.1 x).smul ha |>.add ((hF.1 x).smul hb), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_add_distrib, ← Finset.smul_sum,
    hE.2, hF.2, ← add_smul, hab, one_smul]

/-- The set of arbitrary-outcome (possibly countably infinite) POVMs on `ℂ^ι`: families of
positive semidefinite matrices whose unconditional sum is `1`. -/
def countablePOVMSet (A ι : Type*) [DecidableEq ι] : Set (A → Matrix ι ι ℂ) :=
  {E | (∀ a, (E a).PosSemidef) ∧ HasSum E 1}

theorem mem_countablePOVMSet_iff {A ι : Type*} [DecidableEq ι]
    {E : A → Matrix ι ι ℂ} :
    E ∈ countablePOVMSet A ι ↔ (∀ a, (E a).PosSemidef) ∧ HasSum E 1 :=
  Iff.rfl

/-- `countablePOVMSet A ι` is convex. -/
theorem convex_countablePOVMSet (A ι : Type*) [DecidableEq ι] :
    Convex ℝ (countablePOVMSet A ι) := by
  intro E hE F hF a b ha hb hab
  refine ⟨fun x => (hE.1 x).smul ha |>.add ((hF.1 x).smul hb), ?_⟩
  have h1 := (hE.2.const_smul a).add (hF.2.const_smul b)
  rw [← add_smul, hab, one_smul] at h1
  exact h1

/-- **Lemma 6 (`main.tex:810-815`, Watrous Corollary 2.48 — finite-outcome form)**:
any extremal POVM on a finite-dimensional Hilbert space `ℂ^ι` has at most `|ι|^2` nonzero
POVM elements. -/
theorem extremal_povm_card_support_le {A ι : Type*} [Fintype A] [Fintype ι] [DecidableEq ι]
    {E : A → Matrix ι ι ℂ} (hE : E ∈ (povmSet A ι).extremePoints ℝ) :
    (Finset.univ.filter fun a => E a ≠ 0).card ≤ (Fintype.card ι) ^ 2 := by
  classical
  by_cases hι : IsEmpty ι
  · have hzero : ∀ a, E a = 0 := fun a => Subsingleton.elim _ _
    simp [hzero]
  have : Nonempty ι := not_isEmpty_iff.mp hι
  let d : ℝ := (Fintype.card ι : ℝ)
  have hd_pos : 0 < d := Nat.cast_pos.mpr Fintype.card_pos
  let v : A → Matrix ι ι ℂ := fun a => normalizedEffect (E a)
  let p : A → ℝ := fun a => (E a).trace.re / d
  obtain ⟨hv_aff, hp_mem⟩ := finite_povm_barycentre_data hE.1.1 hE.1.2
  -- Show `p` is an extreme point of `barycentreDistSet v (maxMixedState ι)`!
  have hp_ext : p ∈ (barycentreDistSet v (maxMixedState ι)).extremePoints ℝ := by
    refine ⟨hp_mem, fun r₁ hr₁ r₂ hr₂ hseg => ?_⟩
    have hr₁' := mem_barycentreDistSet_iff.mp hr₁
    have hr₂' := mem_barycentreDistSet_iff.mp hr₂
    obtain ⟨t₁, t₂, ht₁, ht₂, _, hcomb⟩ := hseg
    have hr_zero_of_E_zero : ∀ a, E a = 0 → r₁ a = 0 ∧ r₂ a = 0 := fun a h0 => by
      have hp0 : p a = 0 := by simp [p, h0]
      have hc : t₁ * r₁ a + t₂ * r₂ a = 0 := by
        have := congrFun hcomb a
        simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hp0] using this
      have h1 : 0 ≤ t₁ * r₁ a := mul_nonneg ht₁.le (hr₁'.1 a)
      have h2 : 0 ≤ t₂ * r₂ a := mul_nonneg ht₂.le (hr₂'.1 a)
      exact ⟨(mul_eq_zero.mp (by linarith)).resolve_left ht₁.ne',
             (mul_eq_zero.mp (by linarith)).resolve_left ht₂.ne'⟩
    let F₁ : A → Matrix ι ι ℂ := fun a => (d * r₁ a) • v a
    let F₂ : A → Matrix ι ι ℂ := fun a => (d * r₂ a) • v a
    have hv_psd : ∀ a, (v a).PosSemidef := fun a => normalizedEffect_posSemidef (hE.1.1 a)
    have hF₁_mem : F₁ ∈ povmSet A ι := by
      refine ⟨fun a => (hv_psd a).smul (mul_nonneg hd_pos.le (hr₁'.1 a)), ?_⟩
      simp_rw [F₁, mul_smul, ← Finset.smul_sum, hr₁'.2.2, d, card_smul_maxMixedState]
    have hF₂_mem : F₂ ∈ povmSet A ι := by
      refine ⟨fun a => (hv_psd a).smul (mul_nonneg hd_pos.le (hr₂'.1 a)), ?_⟩
      simp_rw [F₂, mul_smul, ← Finset.smul_sum, hr₂'.2.2, d, card_smul_maxMixedState]
    have hE_seg : E ∈ openSegment ℝ F₁ F₂ := by
      refine ⟨t₁, t₂, ht₁, ht₂, ‹t₁ + t₂ = 1›, ?_⟩
      ext a i j
      have hca : t₁ * r₁ a + t₂ * r₂ a = p a := by
        simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using congrFun hcomb a
      have hcombE : (t₁ • F₁ + t₂ • F₂) a = E a := by
        simp only [Pi.add_apply, Pi.smul_apply, F₁, F₂, smul_smul, ← add_smul]
        have hcoeff : t₁ * (d * r₁ a) + t₂ * (d * r₂ a) = d * p a := by
          rw [← hca]; ring
        rw [hcoeff]
        by_cases h0 : E a = 0
        · simp [p, h0]
        · have ht_pos : 0 < (E a).trace.re := posSemidef_re_trace_pos (hE.1.1 a) h0
          simp only [p, v, normalizedEffect, h0, ↓reduceIte, mul_div_cancel₀ _ hd_pos.ne',
            smul_smul, mul_inv_cancel₀ ht_pos.ne', one_smul]
      exact congrFun (congrFun hcombE i) j
    have hF₁_eq : F₁ = E := hE.2 hF₁_mem hF₂_mem hE_seg
    ext a
    by_cases h0 : E a = 0
    · rw [(hr_zero_of_E_zero a h0).1]
      simp [p, h0]
    · have htr := congrArg (fun M : Matrix ι ι ℂ => M.trace.re) (congrFun hF₁_eq a)
      have hv_tr : (v a).trace.re = 1 := by
        rw [(mem_traceOneHermitianAffine_iff.mp (hv_aff a)).2, Complex.one_re]
      simp only [F₁, Matrix.trace_smul, Complex.smul_re, smul_eq_mul, hv_tr, mul_one] at htr
      dsimp only [p]
      rw [eq_div_iff hd_pos.ne', mul_comm, htr]
  -- Apply Corollary 5 in `traceOneHermitianAffine ι` (real dimension `|ι|^2 - 1`)!
  have hcard := card_support_le_of_mem_extremePoints_barycentreDistSet_affineSubspace hv_aff hp_ext
  rw [finrank_direction_traceOneHermitianAffine] at hcard
  have hsupp_eq :
      (Finset.univ.filter fun a => E a ≠ 0) = (Finset.univ.filter fun a => p a ≠ 0) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hne hp0
      have hpos : 0 < p a := div_pos (posSemidef_re_trace_pos (hE.1.1 a) hne) hd_pos
      linarith
    · intro hpne h0
      exact hpne (by simp [p, h0])
  rw [hsupp_eq]
  have hd_sq : 1 ≤ (Fintype.card ι) ^ 2 := by
    have : 1 ≤ Fintype.card ι := Fintype.card_pos
    nlinarith
  omega

/-- Direct `Cslib.Quantum.POVM` phrasing of **Lemma 6** (`main.tex:810-815`, Watrous
Corollary 2.48). -/
theorem Cslib_POVM_extremal_card_support_le {A ι : Type*} [Fintype A] [Fintype ι] [DecidableEq ι]
    (M : Cslib.Quantum.POVM A ι) (hM : M.effect ∈ (povmSet A ι).extremePoints ℝ) :
    (Finset.univ.filter fun a => M.effect a ≠ 0).card ≤ (Fintype.card ι) ^ 2 :=
  extremal_povm_card_support_le hM

/-- **Lemma 6 (`main.tex:810-815`, Watrous Corollary 2.48 — arbitrary/countable outcome form)**:
any extremal POVM in `countablePOVMSet A ι` on `ℂ^ι` has finite support of cardinality at most
`|ι|^2`. -/
theorem extremal_countable_povm_ncard_support_le {A ι : Type*} [Fintype ι] [DecidableEq ι]
    {E : A → Matrix ι ι ℂ} (hE : E ∈ (countablePOVMSet A ι).extremePoints ℝ) :
    (Function.support E).Finite ∧ (Function.support E).ncard ≤ (Fintype.card ι) ^ 2 := by
  classical
  by_cases hι : IsEmpty ι
  · have hzero : Function.support E = ∅ := by
      ext a; simp [Subsingleton.elim (E a) 0]
    rw [hzero]
    exact ⟨Set.finite_empty, by simp⟩
  have : Nonempty ι := not_isEmpty_iff.mp hι
  let d : ℝ := (Fintype.card ι : ℝ)
  have hd_pos : 0 < d := Nat.cast_pos.mpr Fintype.card_pos
  let v : A → Matrix ι ι ℂ := fun a => normalizedEffect (E a)
  let pf : A → ℝ := fun a => (E a).trace.re / d
  obtain ⟨hv_aff, hpf_nonneg, hpf_sum1, hpf_bary⟩ :=
    countable_povm_barycentre_data hE.1.1 hE.1.2
  have hpf_memℓp : Memℓp pf 1 := by
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]
    simp only [ENNReal.toReal_one, Real.rpow_one]
    exact hpf_sum1.summable.congr fun a => (Real.norm_of_nonneg (hpf_nonneg a)).symm
  let p : lp (fun _ : A => ℝ) 1 := ⟨pf, hpf_memℓp⟩
  have hp_mem : p ∈ barycentreL1Set v (maxMixedState ι) :=
    mem_barycentreL1Set_iff.mpr ⟨hpf_nonneg, hpf_sum1, hpf_bary⟩
  have hp_ext : p ∈ (barycentreL1Set v (maxMixedState ι)).extremePoints ℝ := by
    refine ⟨hp_mem, fun r₁ hr₁ r₂ hr₂ hseg => ?_⟩
    have hr₁' := mem_barycentreL1Set_iff.mp hr₁
    have hr₂' := mem_barycentreL1Set_iff.mp hr₂
    obtain ⟨t₁, t₂, ht₁, ht₂, htsum, hcomb⟩ := hseg
    have hr_zero_of_E_zero : ∀ a, E a = 0 → r₁ a = 0 ∧ r₂ a = 0 := fun a h0 => by
      have hp0 : p a = 0 := by simp [p, pf, h0]
      have hc : t₁ * r₁ a + t₂ * r₂ a = 0 := by
        have := congrArg (fun f : lp (fun _ : A => ℝ) 1 => f a) hcomb
        simpa only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          hp0] using this
      have h1 : 0 ≤ t₁ * r₁ a := mul_nonneg ht₁.le (hr₁'.1 a)
      have h2 : 0 ≤ t₂ * r₂ a := mul_nonneg ht₂.le (hr₂'.1 a)
      exact ⟨(mul_eq_zero.mp (by linarith)).resolve_left ht₁.ne',
             (mul_eq_zero.mp (by linarith)).resolve_left ht₂.ne'⟩
    let F₁ : A → Matrix ι ι ℂ := fun a => (d * r₁ a) • v a
    let F₂ : A → Matrix ι ι ℂ := fun a => (d * r₂ a) • v a
    have hv_psd : ∀ a, (v a).PosSemidef := fun a => normalizedEffect_posSemidef (hE.1.1 a)
    have hF₁_mem : F₁ ∈ countablePOVMSet A ι := by
      refine ⟨fun a => (hv_psd a).smul (mul_nonneg hd_pos.le (hr₁'.1 a)), ?_⟩
      have h1 := hr₁'.2.2.const_smul d
      rw [show d • maxMixedState ι = 1 from card_smul_maxMixedState ι] at h1
      exact h1.congr_fun fun a => by simp only [F₁, mul_smul]
    have hF₂_mem : F₂ ∈ countablePOVMSet A ι := by
      refine ⟨fun a => (hv_psd a).smul (mul_nonneg hd_pos.le (hr₂'.1 a)), ?_⟩
      have h1 := hr₂'.2.2.const_smul d
      rw [show d • maxMixedState ι = 1 from card_smul_maxMixedState ι] at h1
      exact h1.congr_fun fun a => by simp only [F₂, mul_smul]
    have hE_seg : E ∈ openSegment ℝ F₁ F₂ := by
      refine ⟨t₁, t₂, ht₁, ht₂, htsum, ?_⟩
      ext a i j
      have hca : t₁ * r₁ a + t₂ * r₂ a = p a := by
        simpa only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
          congrArg (fun f : lp (fun _ : A => ℝ) 1 => f a) hcomb
      have hcombE : (t₁ • F₁ + t₂ • F₂) a = E a := by
        simp only [Pi.add_apply, Pi.smul_apply, F₁, F₂, smul_smul, ← add_smul]
        have hcoeff : t₁ * (d * r₁ a) + t₂ * (d * r₂ a) = d * pf a := by
          change t₁ * (d * r₁ a) + t₂ * (d * r₂ a) = d * p a
          rw [← hca]; ring
        rw [hcoeff]
        by_cases h0 : E a = 0
        · simp [pf, h0]
        · have ht_pos : 0 < (E a).trace.re := posSemidef_re_trace_pos (hE.1.1 a) h0
          simp only [pf, v, normalizedEffect, h0, ↓reduceIte, mul_div_cancel₀ _ hd_pos.ne',
            smul_smul, mul_inv_cancel₀ ht_pos.ne', one_smul]
      exact congrFun (congrFun hcombE i) j
    have hF₁_eq : F₁ = E := hE.2 hF₁_mem hF₂_mem hE_seg
    ext a
    by_cases h0 : E a = 0
    · rw [(hr_zero_of_E_zero a h0).1]
      simp [p, pf, h0]
    · have htr := congrArg (fun M : Matrix ι ι ℂ => M.trace.re) (congrFun hF₁_eq a)
      have hv_tr : (v a).trace.re = 1 := by
        rw [(mem_traceOneHermitianAffine_iff.mp (hv_aff a)).2, Complex.one_re]
      simp only [F₁, Matrix.trace_smul, Complex.smul_re, smul_eq_mul, hv_tr, mul_one] at htr
      change r₁ a = (E a).trace.re / d
      rw [eq_div_iff hd_pos.ne', mul_comm, htr]
  obtain ⟨hfin, hncard⟩ :=
    ncard_support_le_of_mem_extremePoints_barycentreL1Set hv_aff hp_ext
  rw [finrank_direction_traceOneHermitianAffine] at hncard
  have hsupp_eq : Function.support E = Function.support (fun a => p a) := by
    ext a
    simp only [Function.mem_support, ne_eq]
    constructor
    · intro hne hp0
      have hpos : 0 < p a := div_pos (posSemidef_re_trace_pos (hE.1.1 a) hne) hd_pos
      linarith
    · intro hpne h0
      exact hpne (by simp [p, pf, h0])
  rw [hsupp_eq]
  have hd_sq : 1 ≤ (Fintype.card ι) ^ 2 := by
    have : 1 ≤ Fintype.card ι := Fintype.card_pos
    nlinarith
  exact ⟨hfin, by omega⟩

end ExtremalPOVM

/-! ### 3. Proportional sparse POVM decompositions (finite and countable) -/

section SparsePOVMDecomp

/-- **Finite proportional sparse POVM decomposition**: any finite POVM `M : Cslib.Quantum.POVM A ι`
decomposes as a finite convex combination `∑ k, lam k • (c k a • M.effect a) = M.effect a` of
valid POVMs whose effects are nonnegative scalar multiples `c k a • M.effect a` and each of which
has at most `|ι|^2` nonzero scaling factors. -/
theorem exists_finite_proportional_sparse_povm_decomp {A ι : Type*}
    [Fintype A] [Fintype ι] [DecidableEq ι] (M : Cslib.Quantum.POVM A ι) :
    ∃ (K : ℕ) (lam : Fin K → ℝ) (c : Fin K → A → ℝ),
      (∀ k, 0 < lam k) ∧
      ∑ k, lam k = 1 ∧
      (∀ k a, 0 ≤ c k a) ∧
      (∀ k, ∑ a, c k a • M.effect a = 1) ∧
      (∀ k, (Finset.univ.filter fun a => c k a ≠ 0).card ≤ (Fintype.card ι) ^ 2) ∧
      (∀ a, ∑ k, (lam k * c k a) • M.effect a = M.effect a) := by
  classical
  by_cases hι : IsEmpty ι
  · refine ⟨1, fun _ => 1, fun _ _ => 0, fun _ => zero_lt_one, by simp, fun _ _ => le_rfl,
      fun _ => Subsingleton.elim _ _, fun _ => by simp, fun _ => Subsingleton.elim _ _⟩
  have : Nonempty ι := not_isEmpty_iff.mp hι
  let d : ℝ := (Fintype.card ι : ℝ)
  have hd_pos : 0 < d := Nat.cast_pos.mpr Fintype.card_pos
  let p : A → ℝ := fun a => (M.effect a).trace.re / d
  obtain ⟨hv_aff, hp_mem⟩ := finite_povm_barycentre_data M.posSemidef M.sum_effect
  obtain ⟨K, lam, q, hlam_pos, hlam1, hq_ext, hq_card, hq_supp, hq_sum⟩ :=
    exists_finite_sparse_decomp hv_aff hp_mem
  let c : Fin K → A → ℝ := fun k a =>
    if M.effect a = 0 then 0 else q k a / p a
  have hc_nonneg : ∀ k a, 0 ≤ c k a := fun k a => by
    dsimp only [c]
    split_ifs with h0
    · exact le_rfl
    · exact div_nonneg ((mem_barycentreDistSet_iff.mp (hq_ext k).1).1 a)
        (div_nonneg (Complex.nonneg_iff.mp (M.posSemidef a).trace_nonneg).1 hd_pos.le)
  have hc_effect : ∀ k a, c k a • M.effect a = (d * q k a) • normalizedEffect (M.effect a) :=
    fun k a => by
      dsimp only [c, normalizedEffect]
      split_ifs with h0
      · have hp0 : p a = 0 := by simp [p, h0]
        have hq0 : q k a = 0 := by
          by_contra hne
          exact absurd hp0 (hq_supp k a hne)
        rw [h0, hq0, mul_zero, smul_zero, zero_smul]
      · have ht_pos : 0 < (M.effect a).trace.re := posSemidef_re_trace_pos (M.posSemidef a) h0
        rw [smul_smul]
        congr 1
        dsimp only [p]
        field_simp [hd_pos.ne', ht_pos.ne']
  refine ⟨K, lam, c, hlam_pos, hlam1, hc_nonneg, ?_, ?_, ?_⟩
  · intro k
    have hq_bary := (mem_barycentreDistSet_iff.mp (hq_ext k).1).2.2
    simp_rw [hc_effect, mul_smul, ← Finset.smul_sum, hq_bary, d, card_smul_maxMixedState]
  · intro k
    have hsub : (Finset.univ.filter fun a => c k a ≠ 0) ⊆
        (Finset.univ.filter fun a => q k a ≠ 0) := by
      intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, c] at ha ⊢
      split_ifs at ha with h0
      · exact absurd rfl ha
      · intro hq0; exact ha (by rw [hq0, zero_div])
    have hd_sq : 1 ≤ (Fintype.card ι) ^ 2 := by
      have : 1 ≤ Fintype.card ι := Fintype.card_pos
      nlinarith
    have h1 := hq_card k
    rw [finrank_direction_traceOneHermitianAffine] at h1
    have h2 := Finset.card_le_card hsub
    omega
  · intro a
    by_cases h0 : M.effect a = 0
    · simp [h0]
    · have hp_pos : 0 < p a := div_pos (posSemidef_re_trace_pos (M.posSemidef a) h0) hd_pos
      rw [← Finset.sum_smul]
      have hsumc : ∑ k, lam k * c k a = 1 := by
        simp only [c, h0, ↓reduceIte, mul_div_assoc', ← Finset.sum_div, hq_sum a]
        exact div_self hp_pos.ne'
      rw [hsumc, one_smul]

/-- **Countable proportional sparse POVM decomposition**: for ANY index type `A` (finite or
countably infinite) and any POVM `E : A → Matrix ι ι ℂ` (`∀ a, (E a).PosSemidef`, `HasSum E 1`),
there exist probabilities `lam : ℕ → ℝ` (`0 ≤ lam k`, `HasSum lam 1`), finite supports
`S : ℕ → Finset A` of cardinality `≤ |ι|^2`, and nonnegative scaling factors `c : ℕ → A → ℝ`
vanishing outside `S k` such that:
1. For each `k`, `∑ a ∈ S k, c k a • E a = 1` (and `HasSum (fun a => c k a • E a) 1`);
2. For each `a`, `HasSum (fun k => (lam k * c k a) • E a) (E a)` (and if `E a ≠ 0`,
   `HasSum (fun k => lam k * c k a) 1`). -/
theorem exists_countable_proportional_sparse_povm_decomp {A ι : Type*}
    [Fintype ι] [DecidableEq ι] {E : A → Matrix ι ι ℂ}
    (hE_psd : ∀ a, (E a).PosSemidef) (hE_sum : HasSum E 1) :
    ∃ (lam : ℕ → ℝ) (S : ℕ → Finset A) (c : ℕ → A → ℝ),
      (∀ k, 0 ≤ lam k) ∧
      HasSum lam 1 ∧
      (∀ k, (S k).card ≤ (Fintype.card ι) ^ 2) ∧
      (∀ k a, 0 ≤ c k a) ∧
      (∀ k a, a ∉ S k → c k a = 0) ∧
      (∀ k, ∑ a ∈ S k, c k a • E a = 1) ∧
      (∀ k, HasSum (fun a => c k a • E a) 1) ∧
      (∀ a, E a ≠ 0 → HasSum (fun k => lam k * c k a) 1) ∧
      (∀ a, HasSum (fun k => (lam k * c k a) • E a) (E a)) := by
  classical
  by_cases hι : IsEmpty ι
  · refine ⟨fun k => if k = 0 then 1 else 0, fun _ => ∅, fun _ _ => 0,
      fun k => by dsimp only; split_ifs <;> norm_num,
      by simpa using hasSum_ite_eq (0 : ℕ) (1 : ℝ),
      fun _ => by simp, fun _ _ => le_rfl, fun _ _ _ => rfl,
      fun _ => Subsingleton.elim _ _,
      fun _ => by
        have : (fun a : A => (0 : ℝ) • E a) = fun _ => 0 := funext fun _ => zero_smul _ _
        rw [this, Subsingleton.elim (1 : Matrix ι ι ℂ) 0]
        exact hasSum_zero,
      fun a hne => absurd (Subsingleton.elim (E a) 0) hne,
      fun a => by
        rw [Subsingleton.elim (E a) 0]
        simpa only [smul_zero] using hasSum_zero⟩
  have : Nonempty ι := not_isEmpty_iff.mp hι
  let d : ℝ := (Fintype.card ι : ℝ)
  have hd_pos : 0 < d := Nat.cast_pos.mpr Fintype.card_pos
  let p : A → ℝ := fun a => (E a).trace.re / d
  obtain ⟨hv_aff, hp0, hp1, hpx⟩ := countable_povm_barycentre_data hE_psd hE_sum
  obtain ⟨lam, q, S, hlam0, hlam1, hScard, hq0, hq_out, hq_supp, _, hq_bary, hq_sum⟩ :=
    exists_countable_sparse_decomp hv_aff hp0 hp1 hpx
  let c : ℕ → A → ℝ := fun k a =>
    if E a = 0 then 0 else q k a / p a
  have hc0 : ∀ k a, 0 ≤ c k a := fun k a => by
    dsimp only [c]
    split_ifs with h0
    · exact le_rfl
    · exact div_nonneg (hq0 k a) (hp0 a)
  have hc_out : ∀ k a, a ∉ S k → c k a = 0 := fun k a ha => by
    dsimp only [c]
    split_ifs with h0
    · rfl
    · rw [hq_out k a ha, zero_div]
  have hc_effect : ∀ k a, c k a • E a = (d * q k a) • normalizedEffect (E a) := fun k a => by
    dsimp only [c, normalizedEffect]
    split_ifs with h0
    · have hpz : p a = 0 := by simp [p, h0]
      have hqz : q k a = 0 := by
        by_contra hne
        exact absurd hpz (hq_supp k a hne)
      rw [h0, hqz, mul_zero, smul_zero, zero_smul]
    · have ht_pos : 0 < (E a).trace.re := posSemidef_re_trace_pos (hE_psd a) h0
      rw [smul_smul]
      congr 1
      dsimp only [p]
      field_simp [hd_pos.ne', ht_pos.ne']
  have hsum_fin : ∀ k, ∑ a ∈ S k, c k a • E a = 1 := fun k => by
    simp_rw [hc_effect, mul_smul, ← Finset.smul_sum, hq_bary k, d, card_smul_maxMixedState]
  have hcard_le : ∀ k, (S k).card ≤ (Fintype.card ι) ^ 2 := fun k => by
    have h1 := hScard k
    rw [finrank_direction_traceOneHermitianAffine] at h1
    have hd_sq : 1 ≤ (Fintype.card ι) ^ 2 := by
      have : 1 ≤ Fintype.card ι := Fintype.card_pos
      nlinarith
    omega
  refine ⟨lam, S, c, hlam0, hlam1, hcard_le, hc0, hc_out, hsum_fin, ?_, ?_, ?_⟩
  · intro k
    have hs : HasSum (fun a => c k a • E a) (∑ a ∈ S k, c k a • E a) :=
      hasSum_sum_of_ne_finset_zero (s := S k) fun a ha => by
        rw [hc_out k a ha, zero_smul]
    rwa [hsum_fin k] at hs
  · intro a hne
    have hp_pos : 0 < p a := div_pos (posSemidef_re_trace_pos (hE_psd a) hne) hd_pos
    have h1 := (hq_sum a).mul_right (p a)⁻¹
    rw [mul_inv_cancel₀ hp_pos.ne'] at h1
    exact h1.congr_fun fun k => by simp [c, hne, div_eq_mul_inv, mul_assoc]
  · intro a
    by_cases h0 : E a = 0
    · simp only [h0, smul_zero]
      exact hasSum_zero
    · have hp_pos : 0 < p a := div_pos (posSemidef_re_trace_pos (hE_psd a) h0) hd_pos
      have h1 : HasSum (fun k => lam k * c k a) 1 := by
        have h' := (hq_sum a).mul_right (p a)⁻¹
        rw [mul_inv_cancel₀ hp_pos.ne'] at h'
        exact h'.congr_fun fun k => by simp [c, h0, div_eq_mul_inv, mul_assoc]
      simpa only [one_smul] using h1.smul_const (E a)

end SparsePOVMDecomp

end Papers.arxiv_1904_10985
