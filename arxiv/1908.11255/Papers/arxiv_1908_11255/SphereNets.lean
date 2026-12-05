module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vishesh Jain, "Quantitative invertibility of random matrices: a combinatorial perspective",
arXiv:1908.11255v3 (2021-09-03), https://arxiv.org/abs/1908.11255, published in Discrete Analysis
2021:10 (doi:10.19086/da.27994, published 2021-09-06). Original paper copyright (c) 2019-2021
Vishesh Jain, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_1908_11255.Defs

import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Independence.Integration
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.MetricSpace.Sequences
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Complex Unit-Sphere Nets, Lévy Right-Continuity, and Row-Exposure Elimination

Volumetric `ε`-nets on the complex unit sphere and sparse complex unit sphere, operator-norm
reduction to a `(1/2)`-net, right-continuity of the complex Lévy concentration function, and the
measurable row-exposure conditioning engine eliminating poor vectors in both the subgaussian and
heavy-tailed smoothed-analysis regimes for Vishesh Jain, *Quantitative invertibility of random
matrices: a combinatorial perspective* (`arXiv:1908.11255v3`).

## Main declarations

* `exists_net_unitSphere_complex`: volumetric `ε`-net of `{x : Fin n → ℂ | ‖x‖₂ = 1}` of
  cardinality at most `(1 + 4 / ε) ^ (2 * n)`.
* `exists_net_sparse_unitSphere_complex`: volumetric `ε`-net of `s`-sparse unit vectors in `ℂ^n`
  of cardinality at most `n.choose s * (1 + 4 / ε) ^ (2 * s)`.
* `exists_unit_sparse_of_mem_complexCompressibleVectors`: every `(δ₁, δ₂)`-compressible unit
  vector (`δ₂ < 1`) lies within Euclidean distance `√2 * δ₂` of a unit `δ₁`-sparse vector.
* `l2_opNorm_le_two_mul_of_net_bound`: bounding `‖A *ᵥ y‖₂ ≤ B` on a `(1/2)`-net of the complex
  unit sphere yields `‖A‖ ≤ 2 * B`.
* `exists_pos_complexLevyConc_add_le`, `tendsto_complexLevyConc_nhdsGT`: right-continuity of
  `r ↦ complexLevyConc X P r` for any measurable complex random variable on a probability space.
* `indepFun_row_rest_of_iIndepFun_rows`, `IsIIDComplexMatrix.indepFun_row_rest`: independence of
  row `i` from the remaining `n - 1` rows whenever the rows are mutually independent.
* `eliminate_poor_row_exposure`, `eliminate_poor_unconditional`,
  `eliminate_poor_incompressible`: general measurable row-exposure elimination bound and its
  direct specializations to unconditional i.i.d. matrices and conditioned incompressible-transpose
  events.

## Source correspondence

Corresponds to `main.tex` (`arXiv:1908.11255v3`):
- Lemma 3.6: `exists_net_unitSphere_complex`,
  `l2_opNorm_le_two_mul_of_net_bound`.
- Proposition 3.7: `eliminate_poor_unconditional`.
- Lemma 4.12: `exists_net_sparse_unitSphere_complex`,
  `exists_unit_sparse_of_mem_complexCompressibleVectors`.
- Proposition 4.7: `eliminate_poor_row_exposure`, `eliminate_poor_incompressible`.

-/

public section
noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_1908_11255

open ProbabilityTheory

/-! ### 1. Volumetric `ε`-nets on the complex unit sphere and sparse unit sphere -/

section ComplexSphereNets

private def idxEquiv (n : ℕ) : Fin n ⊕ Fin n ≃ Fin (2 * n) :=
  finSumFinEquiv.trans (finCongr (two_mul n).symm)

private def toRealEuc {n : ℕ} (x : Fin n → ℂ) : EuclideanSpace ℝ (Fin (2 * n)) :=
  WithLp.toLp 2 fun k ↦
    match (idxEquiv n).symm k with
    | Sum.inl i => (x i).re
    | Sum.inr i => (x i).im

private def ofRealEuc {n : ℕ} (u : EuclideanSpace ℝ (Fin (2 * n))) : Fin n → ℂ :=
  fun i ↦ ⟨u.ofLp (idxEquiv n (Sum.inl i)), u.ofLp (idxEquiv n (Sum.inr i))⟩

private lemma toRealEuc_ofRealEuc {n : ℕ} (u : EuclideanSpace ℝ (Fin (2 * n))) :
    toRealEuc (ofRealEuc u) = u := by
  ext k
  simp only [toRealEuc, WithLp.ofLp_toLp]
  rcases h : (idxEquiv n).symm k with i | i
  · have hk : idxEquiv n (Sum.inl i) = k := (idxEquiv n).eq_symm_apply.mp h.symm
    simp [ofRealEuc, hk]
  · have hk : idxEquiv n (Sum.inr i) = k := (idxEquiv n).eq_symm_apply.mp h.symm
    simp [ofRealEuc, hk]

private lemma toRealEuc_sub {n : ℕ} (x y : Fin n → ℂ) :
    toRealEuc (x - y) = toRealEuc x - toRealEuc y := by
  ext k
  simp only [toRealEuc, WithLp.ofLp_sub, WithLp.ofLp_toLp, Pi.sub_apply]
  rcases (idxEquiv n).symm k with i | i <;> simp

private lemma norm_toRealEuc {n : ℕ} (x : Fin n → ℂ) :
    ‖toRealEuc x‖ = ‖WithLp.toLp 2 x‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  have hsum := (idxEquiv n).sum_comp fun k ↦ ‖(toRealEuc x).ofLp k‖ ^ 2
  rw [← hsum, Fintype.sum_sum_type]
  simp only [toRealEuc, WithLp.ofLp_toLp, Equiv.symm_apply_apply, Real.norm_eq_abs, sq_abs]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

private lemma norm_ofRealEuc {n : ℕ} (u : EuclideanSpace ℝ (Fin (2 * n))) :
    ‖WithLp.toLp 2 (ofRealEuc u)‖ = ‖u‖ := by
  rw [← norm_toRealEuc, toRealEuc_ofRealEuc]

/-- **Volumetric `ε`-net of the complex unit sphere.** For every `n : ℕ` and `ε > 0`, there exists
a finite subset `N` of `{x : Fin n → ℂ | ‖x‖₂ = 1}` that `ε`-covers the complex unit sphere and
has cardinality at most `(1 + 4 / ε) ^ (2 * n)`. -/
theorem exists_net_unitSphere_complex (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : Finset (Fin n → ℂ),
      (∀ x ∈ N, ‖WithLp.toLp 2 x‖ = 1) ∧
      (∀ x : Fin n → ℂ, ‖WithLp.toLp 2 x‖ = 1 → ∃ y ∈ N, ‖WithLp.toLp 2 (x - y)‖ ≤ ε) ∧
      (N.card : ℝ) ≤ (1 + 4 / ε) ^ (2 * n) := by
  classical
  obtain ⟨N₀, hunit₀, hcov₀, hcard₀⟩ := exists_net_unitSphere_euclidean (2 * n) hε
  refine ⟨N₀.image ofRealEuc, ?_, ?_, ?_⟩
  · intro y hy
    rcases Finset.mem_image.mp hy with ⟨u, hu, rfl⟩
    rw [norm_ofRealEuc]
    exact hunit₀ u hu
  · intro x hx
    obtain ⟨u, hu, hdist⟩ := hcov₀ (toRealEuc x) (by rw [norm_toRealEuc]; exact hx)
    refine ⟨ofRealEuc u, Finset.mem_image_of_mem ofRealEuc hu, ?_⟩
    rw [← norm_toRealEuc, toRealEuc_sub, toRealEuc_ofRealEuc]
    exact hdist
  · exact (Nat.cast_le.mpr Finset.card_image_le).trans hcard₀

private def subEquiv {n s : ℕ} (I : Finset (Fin n)) (hI : I.card = s) : Fin s ≃ ↥I :=
  Fintype.equivOfCardEq (by simp [hI])

private def embedSub {n s : ℕ} (I : Finset (Fin n)) (hI : I.card = s) (u : Fin s → ℂ) :
    Fin n → ℂ :=
  fun i ↦ if hi : i ∈ I then u ((subEquiv I hI).symm ⟨i, hi⟩) else 0

private def projSub {n s : ℕ} (I : Finset (Fin n)) (hI : I.card = s) (x : Fin n → ℂ) :
    Fin s → ℂ :=
  fun k ↦ x (subEquiv I hI k)

private lemma norm_embedSub {n s : ℕ} (I : Finset (Fin n)) (hI : I.card = s) (u : Fin s → ℂ) :
    ‖WithLp.toLp 2 (embedSub I hI u)‖ = ‖WithLp.toLp 2 u‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  rw [← Finset.sum_subset (Finset.subset_univ I)]
  · rw [← Finset.sum_coe_sort I]
    have hsum : ∑ x : ↥I, ‖(WithLp.toLp 2 (embedSub I hI u)) x.1‖ ^ 2 =
        ∑ x : ↥I, ‖(WithLp.toLp 2 u) ((subEquiv I hI).symm x)‖ ^ 2 := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp [embedSub, x.2]
    rw [hsum]
    exact (subEquiv I hI).symm.sum_comp fun k ↦ ‖(WithLp.toLp 2 u) k‖ ^ 2
  · intro i _ hi
    simp [embedSub, hi]

private lemma embedSub_mem_sparse {n s : ℕ} (I : Finset (Fin n)) (hI : I.card = s)
    (u : Fin s → ℂ) :
    embedSub I hI u ∈ complexSparseVectors n (s : ℝ) := by
  rw [mem_complexSparseVectors]
  have hsub : (Finset.univ.filter fun i ↦ embedSub I hI u i ≠ 0) ⊆ I := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    by_contra hiI
    exact hi (by simp [embedSub, hiI])
  exact Nat.cast_le.mpr ((Finset.card_le_card hsub).trans_eq hI)

private lemma embedSub_projSub_of_supp {n s : ℕ} (I : Finset (Fin n)) (hI : I.card = s)
    {x : Fin n → ℂ} (hx : ∀ i, i ∉ I → x i = 0) :
    embedSub I hI (projSub I hI x) = x := by
  ext i
  by_cases hi : i ∈ I
  · simp [embedSub, projSub, hi]
  · simp [embedSub, hi, hx i hi]

private lemma embedSub_sub {n s : ℕ} (I : Finset (Fin n)) (hI : I.card = s)
    (u v : Fin s → ℂ) :
    embedSub I hI (u - v) = embedSub I hI u - embedSub I hI v := by
  ext i
  by_cases hi : i ∈ I <;> simp [embedSub, hi]

/-- **Volumetric `ε`-net of `s`-sparse complex unit vectors.** For `s ≤ n` and `ε > 0`, there
exists a finite subset `N` of `s`-sparse unit vectors in `Fin n → ℂ` that `ε`-covers all
`s`-sparse unit vectors and satisfies `(N.card : ℝ) ≤ n.choose s * (1 + 4 / ε) ^ (2 * s)`. -/
theorem exists_net_sparse_unitSphere_complex {n s : ℕ} (hs : s ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : Finset (Fin n → ℂ),
      (∀ x ∈ N, ‖WithLp.toLp 2 x‖ = 1 ∧ x ∈ complexSparseVectors n (s : ℝ)) ∧
      (∀ x : Fin n → ℂ, ‖WithLp.toLp 2 x‖ = 1 → x ∈ complexSparseVectors n (s : ℝ) →
        ∃ y ∈ N, ‖WithLp.toLp 2 (x - y)‖ ≤ ε) ∧
      (N.card : ℝ) ≤ (Nat.choose n s : ℝ) * (1 + 4 / ε) ^ (2 * s) := by
  classical
  obtain ⟨Ns, hNs_unit, hNs_cov, hNs_card⟩ := exists_net_unitSphere_complex s hε
  let powS : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard s
  let netOf : Finset (Fin n) → Finset (Fin n → ℂ) :=
    fun I ↦ if hI : I.card = s then Ns.image (embedSub I hI) else ∅
  refine ⟨powS.biUnion netOf, ?_, ?_, ?_⟩
  · intro y hy
    rcases Finset.mem_biUnion.mp hy with ⟨I, hI_mem, hyI⟩
    have hI : I.card = s := (Finset.mem_powersetCard.mp hI_mem).2
    simp only [netOf, hI, ↓reduceDIte, Finset.mem_image] at hyI
    rcases hyI with ⟨u, hu, rfl⟩
    exact ⟨(norm_embedSub I hI u).trans (hNs_unit u hu), embedSub_mem_sparse I hI u⟩
  · intro x hx_unit hx_sparse
    let supp : Finset (Fin n) := Finset.univ.filter fun i ↦ x i ≠ 0
    have hsupp_card : supp.card ≤ s := Nat.cast_le.mp (mem_complexSparseVectors.mp hx_sparse)
    obtain ⟨I, hsupp_sub, hI⟩ :=
      Finset.exists_superset_card_eq hsupp_card (by simpa [Fintype.card_fin] using hs)
    have hI_mem : I ∈ powS := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ I, hI⟩
    have hx_zero : ∀ i, i ∉ I → x i = 0 := fun i hiI ↦ by
      by_contra hxi; exact hiI (hsupp_sub (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hxi⟩))
    have hproj_unit : ‖WithLp.toLp 2 (projSub I hI x)‖ = 1 := by
      rw [← norm_embedSub I hI, embedSub_projSub_of_supp I hI hx_zero]; exact hx_unit
    obtain ⟨v, hv, hdist⟩ := hNs_cov (projSub I hI x) hproj_unit
    refine ⟨embedSub I hI v, Finset.mem_biUnion.mpr ⟨I, hI_mem, ?_⟩, ?_⟩
    · simp only [netOf, hI, ↓reduceDIte]; exact Finset.mem_image_of_mem (embedSub I hI) hv
    · conv_lhs => rw [← embedSub_projSub_of_supp I hI hx_zero, ← embedSub_sub I hI]
      rwa [norm_embedSub]
  · have hnat : (powS.biUnion netOf).card ≤ n.choose s * Ns.card := by
      calc (powS.biUnion netOf).card
          ≤ ∑ I ∈ powS, (netOf I).card := Finset.card_biUnion_le
        _ ≤ ∑ _I ∈ powS, Ns.card := Finset.sum_le_sum fun I hI_mem ↦ by
            simp [netOf, (Finset.mem_powersetCard.mp hI_mem).2, Finset.card_image_le]
        _ = n.choose s * Ns.card := by simp [powS, Finset.card_powersetCard]
    exact ((Nat.cast_le.mpr hnat).trans_eq (Nat.cast_mul _ _)).trans
      (mul_le_mul_of_nonneg_left hNs_card (Nat.cast_nonneg _))

/-- Every `(δ₁, δ₂)`-compressible complex unit vector with `δ₂ < 1` lies within Euclidean distance
`√2 * δ₂` of a **unit** `δ₁`-sparse vector. -/
theorem exists_unit_sparse_of_mem_complexCompressibleVectors {n : ℕ} {δ₁ δ₂ : ℝ} (hδ₂ : δ₂ < 1)
    {x : Fin n → ℂ} (hx : x ∈ complexCompressibleVectors n δ₁ δ₂) :
    ∃ y ∈ complexSparseVectors n δ₁,
      ‖WithLp.toLp 2 y‖ = 1 ∧ ‖WithLp.toLp 2 (x - y)‖ ≤ Real.sqrt 2 * δ₂ := by
  classical
  rcases mem_complexCompressibleVectors.mp hx with ⟨hx_unit, z, hz_sparse, hxz⟩
  have hδ₂_nn : 0 ≤ δ₂ := (norm_nonneg _).trans hxz
  let S : Finset (Fin n) := Finset.univ.filter fun i ↦ z i ≠ 0
  let p : Fin n → ℂ := fun i ↦ if i ∈ S then x i else 0
  have hxp_sq : ‖WithLp.toLp 2 (x - p)‖ ^ 2 ≤ δ₂ ^ 2 := by
    refine (?_ : ‖WithLp.toLp 2 (x - p)‖ ^ 2 ≤ ‖WithLp.toLp 2 (x - z)‖ ^ 2).trans
      (pow_le_pow_left₀ (norm_nonneg _) hxz 2)
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    by_cases hiS : i ∈ S
    · simp [p, hiS]
    · have hzi : z i = 0 := by simpa [S] using hiS
      simp [p, hiS, hzi]
  have hpyth : ‖WithLp.toLp 2 p‖ ^ 2 + ‖WithLp.toLp 2 (x - p)‖ ^ 2 = 1 := by
    have hunit_sq : ‖WithLp.toLp 2 x‖ ^ 2 = 1 := by rw [hx_unit, one_pow]
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, ← Finset.sum_add_distrib, ← hunit_sq,
      EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by by_cases hiS : i ∈ S <;> simp [p, hiS]
  have hp_pos : 0 < ‖WithLp.toLp 2 p‖ := by
    have : δ₂ ^ 2 < 1 := by nlinarith
    nlinarith [norm_nonneg (WithLp.toLp 2 p)]
  let r : ℝ := ‖WithLp.toLp 2 p‖
  let y : Fin n → ℂ := (r⁻¹ : ℂ) • p
  have hy_sparse : y ∈ complexSparseVectors n δ₁ := by
    rw [mem_complexSparseVectors]
    have hsub : (Finset.univ.filter fun i ↦ y i ≠ 0) ⊆ S := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, y, p, Pi.smul_apply, smul_eq_mul]
        at hi
      by_contra hiS; exact hi (by simp [hiS])
    exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (mem_complexSparseVectors.mp hz_sparse)
  have hy_unit : ‖WithLp.toLp 2 y‖ = 1 := by
    change ‖(r⁻¹ : ℂ) • WithLp.toLp 2 p‖ = 1
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hp_pos.le]
    exact inv_mul_cancel₀ hp_pos.ne'
  refine ⟨y, hy_sparse, hy_unit, ?_⟩
  have hxy_sq : ‖WithLp.toLp 2 (x - y)‖ ^ 2 = 2 * (1 - r) := by
    have hdecomp : ‖WithLp.toLp 2 (x - y)‖ ^ 2 =
        (1 - r⁻¹) ^ 2 * r ^ 2 + ‖WithLp.toLp 2 (x - p)‖ ^ 2 := by
      change ‖WithLp.toLp 2 (x - y)‖ ^ 2 =
        (1 - r⁻¹) ^ 2 * ‖WithLp.toLp 2 p‖ ^ 2 + ‖WithLp.toLp 2 (x - p)‖ ^ 2
      simp only [EuclideanSpace.norm_sq_eq, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : i ∈ S
      · have hxi : x i - y i = ((1 - r⁻¹ : ℝ) : ℂ) * x i := by
          simp only [y, p, hi, ↓reduceIte, Pi.smul_apply, smul_eq_mul, Complex.ofReal_sub,
            Complex.ofReal_one, Complex.ofReal_inv]; ring
        rw [Pi.sub_apply, hxi, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
        simp [p, hi]
      · simp [y, p, hi]
    have hmul : (1 - r⁻¹) ^ 2 * r ^ 2 = (r - 1) ^ 2 := by
      have hne : r ≠ 0 := hp_pos.ne'; field_simp
    have hr_pyth : r ^ 2 + ‖WithLp.toLp 2 (x - p)‖ ^ 2 = 1 := hpyth
    nlinarith
  have hr_le_one : r ≤ 1 := by nlinarith [sq_nonneg ‖WithLp.toLp 2 (x - p)‖, hp_pos, hpyth]
  have hle_two : ‖WithLp.toLp 2 (x - y)‖ ^ 2 ≤ (Real.sqrt 2 * δ₂) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num), hxy_sq]
    have hpyth' : r ^ 2 + ‖WithLp.toLp 2 (x - p)‖ ^ 2 = 1 := hpyth
    nlinarith [hp_pos, hr_le_one, hxp_sq]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hle_two

/-- **Operator-norm discretization via a `(1/2)`-net.** If `N` `(1/2)`-covers the complex unit
sphere in `ℂ^n` and `‖A *ᵥ y‖₂ ≤ B` (`0 ≤ B`) holds for every `y ∈ N`, then `‖A‖ ≤ 2 * B`. -/
theorem l2_opNorm_le_two_mul_of_net_bound {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    {N : Finset (Fin n → ℂ)}
    (hN : ∀ x : Fin n → ℂ, ‖WithLp.toLp 2 x‖ = 1 → ∃ y ∈ N, ‖WithLp.toLp 2 (x - y)‖ ≤ 1 / 2)
    {B : ℝ} (hB : 0 ≤ B) (hbound : ∀ y ∈ N, ‖WithLp.toLp 2 (A *ᵥ y)‖ ≤ B) :
    ‖A‖ ≤ 2 * B := by
  let L := A.toEuclideanLin.toContinuousLinearMap
  have hL_norm : ‖L‖ = ‖A‖ := rfl
  have hstep : ‖L‖ ≤ B + (1 / 2) * ‖A‖ := by
    refine ContinuousLinearMap.opNorm_le_bound L (by positivity) fun u ↦ ?_
    by_cases hu : u = 0
    · simp [hu]
    · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
      let u₁ : EuclideanSpace ℂ (Fin n) := ((‖u‖⁻¹ : ℝ) : ℂ) • u
      have hu₁_norm : ‖u₁‖ = 1 := by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le),
          inv_mul_cancel₀ hu_pos.ne']
      obtain ⟨y, hyN, hxy⟩ := hN u₁.ofLp (by simpa using hu₁_norm)
      let y_euc : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 y
      have hyB : ‖L y_euc‖ ≤ B := by simpa [L, y_euc, Matrix.toLpLin_apply] using hbound y hyN
      have hrem : ‖L (u₁ - y_euc)‖ ≤ ‖A‖ * (1 / 2) :=
        (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left hxy (norm_nonneg A))
      have hLu₁ : ‖L u₁‖ ≤ B + (1 / 2) * ‖A‖ := by
        have htri : ‖L u₁‖ ≤ ‖L y_euc‖ + ‖L (u₁ - y_euc)‖ := by
          rw [show L u₁ = L y_euc + L (u₁ - y_euc) by rw [← map_add, add_sub_cancel]]
          exact norm_add_le _ _
        linarith
      have hu_eq : u = (‖u‖ : ℂ) • u₁ := by
        dsimp only [u₁]
        rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hu_pos.ne',
          Complex.ofReal_one, one_smul]
      calc ‖L u‖ = ‖u‖ * ‖L u₁‖ := by
            conv_lhs => rw [hu_eq]
            rw [map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg hu_pos.le]
        _ ≤ (B + (1 / 2) * ‖A‖) * ‖u‖ := by
            nlinarith [mul_le_mul_of_nonneg_left hLu₁ hu_pos.le]
  linarith [hL_norm, hstep]

end ComplexSphereNets

/-! ### 2. Right-continuity of the complex Lévy concentration function -/

section LevyRightContinuity

/-- **Quantitative right-continuity of `complexLevyConc`.** For any measurable complex random
variable `X` on a probability space `(Ω, P)`, radius `r : ℝ`, and `ε > 0`, there exists `δ > 0`
such that `complexLevyConc X P (r + δ) ≤ complexLevyConc X P r + ε`. -/
theorem exists_pos_complexLevyConc_add_le {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℂ}
    (hX : Measurable X) (P : Measure Ω) [IsProbabilityMeasure P] (r : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, complexLevyConc X P (r + δ) ≤ complexLevyConc X P r + ε := by
  by_cases hr : r < 0
  · refine ⟨-r / 2, by linarith, ?_⟩
    rw [complexLevyConc_eq_zero_of_neg X P (by linarith), complexLevyConc_eq_zero_of_neg X P hr]
    linarith
  · push Not at hr
    by_contra! hcontra
    let α : ℝ := complexLevyConc X P r + ε / 2
    have hα_def : α = complexLevyConc X P r + ε / 2 := rfl
    have hα_pos : 0 < α := add_pos_of_nonneg_of_pos (complexLevyConc_nonneg X P r) (half_pos hε)
    have hex_x : ∀ m : ℕ, ∃ x : ℂ, α < P.real {ω | ‖X ω - x‖ ≤ r + 1 / ((m : ℝ) + 1)} := by
      intro m
      have hm_pos : 0 < 1 / ((m : ℝ) + 1) := by positivity
      have hlt : α < complexLevyConc X P (r + 1 / ((m : ℝ) + 1)) := by
        linarith [hcontra (1 / ((m : ℝ) + 1)) hm_pos, hα_def]
      rw [complexLevyConc_def] at hlt
      exact exists_lt_of_lt_ciSup hlt
    choose x hx using hex_x
    let tail : ℕ → Set Ω := fun R ↦ {ω | (R : ℝ) < ‖X ω‖}
    have htail_null : ∀ R, NullMeasurableSet (tail R) P := fun R ↦
      (hX.norm measurableSet_Ioi).nullMeasurableSet
    have htail_anti : Antitone tail := fun R₁ R₂ hR ω (hω : (R₂ : ℝ) < ‖X ω‖) ↦
      lt_of_le_of_lt (Nat.cast_le.mpr hR) hω
    have htail_inter : (⋂ R : ℕ, tail R) = ∅ := by
      ext ω
      simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall, tail,
        Set.mem_ofPred_eq, not_lt]
      obtain ⟨R, hR⟩ := exists_nat_gt ‖X ω‖
      exact ⟨R, hR.le⟩
    have htail_tendsto : Tendsto (fun R ↦ P.real (tail R)) atTop (𝓝 0) := by
      have h1 := tendsto_measure_iInter_atTop htail_null htail_anti ⟨0, measure_ne_top P _⟩
      rw [htail_inter, measure_empty] at h1
      simpa [measureReal_def, Function.comp_def] using
        (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h1
    obtain ⟨R, hR_lt⟩ := (htail_tendsto.eventually (gt_mem_nhds hα_pos)).exists
    have hx_bdd : ∀ m : ℕ, x m ∈ Metric.closedBall (0 : ℂ) ((R : ℝ) + r + 1) := by
      intro m
      rw [Metric.mem_closedBall, dist_zero_right]
      by_contra! hgt
      have hsub : {ω | ‖X ω - x m‖ ≤ r + 1 / ((m : ℝ) + 1)} ⊆ tail R := by
        intro ω hω
        simp only [Set.mem_ofPred_eq, tail] at hω ⊢
        have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        have h1 : 1 / ((m : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
        have htri : ‖x m‖ ≤ ‖X ω‖ + ‖X ω - x m‖ := by
          calc ‖x m‖ = ‖X ω - (X ω - x m)‖ := by ring_nf
            _ ≤ ‖X ω‖ + ‖X ω - x m‖ := norm_sub_le _ _
        linarith
      have hle := (hx m).trans_le (measureReal_mono hsub (measure_ne_top P _))
      linarith
    obtain ⟨x₀, _, φ, hφ, hxφ⟩ :=
      (isCompact_closedBall (0 : ℂ) ((R : ℝ) + r + 1)).tendsto_subseq hx_bdd
    let ballAt : ℕ → Set Ω := fun j ↦ {ω | ‖X ω - x₀‖ ≤ r + 1 / ((j : ℝ) + 1)}
    have hball_ge : ∀ j : ℕ, α ≤ P.real (ballAt j) := by
      intro j
      have hsum_zero :
          Tendsto (fun k : ℕ ↦ ‖x (φ k) - x₀‖ + 1 / ((φ k : ℝ) + 1)) atTop (𝓝 0) := by
        simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hxφ).add
          (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)
      have hj_pos : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
      obtain ⟨k, hk⟩ := (hsum_zero.eventually (gt_mem_nhds hj_pos)).exists
      have hsub : {ω | ‖X ω - x (φ k)‖ ≤ r + 1 / ((φ k : ℝ) + 1)} ⊆ ballAt j := by
        intro ω hω
        simp only [Set.mem_ofPred_eq, ballAt] at hω ⊢
        have htri : ‖X ω - x₀‖ ≤ ‖X ω - x (φ k)‖ + ‖x (φ k) - x₀‖ := by
          simpa [sub_add_sub_cancel] using norm_add_le (X ω - x (φ k)) (x (φ k) - x₀)
        linarith
      exact (hx (φ k)).le.trans (measureReal_mono hsub (measure_ne_top P _))
    have hball_null : ∀ j, NullMeasurableSet (ballAt j) P := fun j ↦
      ((hX.sub_const x₀).norm measurableSet_Iic).nullMeasurableSet
    have hball_anti : Antitone ballAt := fun j₁ j₂ hj ω hω ↦ by
      simp only [Set.mem_ofPred_eq, ballAt] at hω ⊢
      have hdiv : 1 / ((j₂ : ℝ) + 1) ≤ 1 / ((j₁ : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hj 1)
      linarith
    have hball_inter : (⋂ j : ℕ, ballAt j) = {ω | ‖X ω - x₀‖ ≤ r} := by
      ext ω
      simp only [Set.mem_iInter, Set.mem_ofPred_eq, ballAt]
      constructor
      · intro hall
        by_contra! hgt
        obtain ⟨j, hj⟩ := exists_nat_one_div_lt (sub_pos.mpr hgt)
        linarith [hall j]
      · intro hle j
        have : (0 : ℝ) ≤ 1 / ((j : ℝ) + 1) := by positivity
        linarith
    have hball_tendsto :
        Tendsto (fun j ↦ P.real (ballAt j)) atTop (𝓝 (P.real {ω | ‖X ω - x₀‖ ≤ r})) := by
      have h1 := tendsto_measure_iInter_atTop hball_null hball_anti ⟨0, measure_ne_top P _⟩
      rw [hball_inter] at h1
      simpa [measureReal_def, Function.comp_def] using
        (ENNReal.continuousAt_toReal (measure_ne_top P _)).tendsto.comp h1
    have hlim_ge : α ≤ P.real {ω | ‖X ω - x₀‖ ≤ r} :=
      ge_of_tendsto hball_tendsto (Filter.Eventually.of_forall hball_ge)
    have hlim_le : P.real {ω | ‖X ω - x₀‖ ≤ r} ≤ complexLevyConc X P r :=
      measureReal_norm_sub_le_complexLevyConc X P r x₀
    linarith [hα_def]

/-- **Right-continuity of `complexLevyConc`.** For any measurable `X : Ω → ℂ` on a probability
space `(Ω, P)` and any `r : ℝ`, `δ ↦ complexLevyConc X P (r + δ)` tends to
`complexLevyConc X P r` as `δ → 0⁺`. -/
theorem tendsto_complexLevyConc_nhdsGT {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℂ}
    (hX : Measurable X) (P : Measure Ω) [IsProbabilityMeasure P] (r : ℝ) :
    Tendsto (fun δ : ℝ ↦ complexLevyConc X P (r + δ)) (𝓝[>] 0) (𝓝 (complexLevyConc X P r)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ_le⟩ := exists_pos_complexLevyConc_add_le hX P r (half_pos hε)
  refine ⟨δ, hδ_pos, fun t ht_pos ht_dist ↦ ?_⟩
  simp only [Set.mem_Ioi] at ht_pos
  rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos] at ht_dist
  have hlo : complexLevyConc X P r ≤ complexLevyConc X P (r + t) :=
    complexLevyConc_mono X P (by linarith)
  have hhi : complexLevyConc X P (r + t) ≤ complexLevyConc X P (r + δ) :=
    complexLevyConc_mono X P (by linarith)
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hlo)]
  linarith

end LevyRightContinuity

/-! ### 3. Row-vs-rest independence and measurable row-exposure elimination -/

section RowExposureElimination

/-- If the rows of a random matrix `N` are mutually independent under `Q`, then any fixed row `i`
is independent of the `(n - 1) × n` submatrix of remaining rows `{j // j ≠ i}`. -/
theorem indepFun_row_rest_of_iIndepFun_rows {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {N : Ω → Matrix (Fin n) (Fin n) ℂ} {Q : Measure Ω}
    (hmeas : ∀ i j, Measurable fun ω ↦ N ω i j)
    (hrows : iIndepFun (fun l : Fin n ↦ fun ω k ↦ N ω l k) Q) (i : Fin n) :
    IndepFun (fun ω k ↦ N ω i k) (fun ω (j : {j : Fin n // j ≠ i}) k ↦ N ω j.1 k) Q := by
  have hmeas_row : ∀ l : Fin n, Measurable fun ω k ↦ N ω l k := fun l ↦
    measurable_pi_iff.mpr fun k ↦ hmeas l k
  have hdisj : Disjoint ({i} : Finset (Fin n)) ({i}ᶜ : Finset (Fin n)) := disjoint_compl_right
  have hfin := hrows.indepFun_finset ({i} : Finset (Fin n)) ({i}ᶜ : Finset (Fin n)) hdisj hmeas_row
  let idx₁ : ↥({i} : Finset (Fin n)) := ⟨i, Finset.mem_singleton_self i⟩
  let idx₂ : {j : Fin n // j ≠ i} → ↥({i}ᶜ : Finset (Fin n)) :=
    fun j ↦ ⟨j.1, Finset.mem_compl.mpr (Finset.notMem_singleton.mpr j.2)⟩
  let f₁ : (↥({i} : Finset (Fin n)) → Fin n → ℂ) → (Fin n → ℂ) := fun g ↦ g idx₁
  let f₂ : (↥({i}ᶜ : Finset (Fin n)) → Fin n → ℂ) → ({j : Fin n // j ≠ i} → Fin n → ℂ) :=
    fun g j ↦ g (idx₂ j)
  have hf₁ : Measurable f₁ := measurable_pi_apply idx₁
  have hf₂ : Measurable f₂ := measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (idx₂ j)
  exact hfin.comp hf₁ hf₂

/-- For an i.i.d. complex random matrix on a probability space, row `i` is independent of the
submatrix of all other rows `{j // j ≠ i}`. -/
theorem IsIIDComplexMatrix.indepFun_row_rest {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {N : Ω → Matrix (Fin n) (Fin n) ℂ} {μ : Measure ℂ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hN : IsIIDComplexMatrix N μ P) (i : Fin n) :
    IndepFun (fun ω k ↦ N ω i k) (fun ω (j : {j : Fin n // j ≠ i}) k ↦ N ω j.1 k) P := by
  obtain ⟨hmeas, _, _⟩ := isIIDComplexMatrix_iff.mp hN
  exact indepFun_row_rest_of_iIndepFun_rows hmeas hN.iIndepFun_rows i

private lemma measureReal_indep_prod_le {Ω α γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace γ] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {X : Ω → α} {Y : Ω → γ} (hX : Measurable X) (hY : Measurable Y) (hind : IndepFun X Y Q)
    {G : Set (α × γ)} (hG : MeasurableSet G) {b : ℝ} (hb : 0 ≤ b)
    (hsec : ∀ y : γ, Q.real {ω | (X ω, y) ∈ G} ≤ b) :
    Q.real {ω | (X ω, Y ω) ∈ G} ≤ b := by
  have hpre : {ω | (X ω, Y ω) ∈ G} = (fun ω ↦ (X ω, Y ω)) ⁻¹' G := rfl
  have hmap : Q.map (fun ω ↦ (X ω, Y ω)) = (Q.map X).prod (Q.map Y) :=
    hind.map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable
  have hmeas_eq : Q {ω | (X ω, Y ω) ∈ G} = ((Q.map X).prod (Q.map Y)) G := by
    rw [hpre, ← Measure.map_apply (hX.prodMk hY) hG, hmap]
  have hle : ((Q.map X).prod (Q.map Y)) G ≤ ENNReal.ofReal b := by
    rw [Measure.prod_apply_symm hG]
    calc ∫⁻ y, (Q.map X) ((fun x ↦ (x, y)) ⁻¹' G) ∂(Q.map Y)
        ≤ ∫⁻ _, ENNReal.ofReal b ∂(Q.map Y) := by
          refine lintegral_mono fun y ↦ ?_
          rw [Measure.map_apply hX (hG.preimage measurable_prodMk_right),
            ← ENNReal.ofReal_toReal (measure_ne_top Q _)]
          exact ENNReal.ofReal_le_ofReal (hsec y)
      _ = ENNReal.ofReal b := by simp
  rw [measureReal_def, hmeas_eq]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq (ENNReal.toReal_ofReal hb)

private lemma norm_sum_mul_le_l2 {ι : Type*} [Fintype ι] (a b : ι → ℂ) :
    ‖∑ k : ι, a k * b k‖ ≤
      Real.sqrt (∑ k : ι, ‖a k‖ ^ 2) * Real.sqrt (∑ k : ι, ‖b k‖ ^ 2) := by
  have h1 : ‖∑ k : ι, a k * b k‖ ≤ ∑ k : ι, ‖a k‖ * ‖b k‖ :=
    (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun k _ ↦ norm_mul (a k) (b k))
  have h2 : (∑ k : ι, ‖a k‖ * ‖b k‖) ^ 2 ≤
      (∑ k : ι, ‖a k‖ ^ 2) * ∑ k : ι, ‖b k‖ ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k ↦ ‖a k‖) (fun k ↦ ‖b k‖)
  have hsum_nn : 0 ≤ ∑ k : ι, ‖a k‖ * ‖b k‖ :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have ha_nn : 0 ≤ ∑ k : ι, ‖a k‖ ^ 2 := Finset.sum_nonneg fun k _ ↦ sq_nonneg _
  have h3 : ∑ k : ι, ‖a k‖ * ‖b k‖ ≤
      Real.sqrt (∑ k : ι, ‖a k‖ ^ 2) * Real.sqrt (∑ k : ι, ‖b k‖ ^ 2) := by
    rw [← Real.sqrt_mul ha_nn, ← Real.sqrt_sq hsum_nn]
    exact Real.sqrt_le_sqrt h2
  exact h1.trans h3

private lemma sum_subtype_ne_eq_erase {n : ℕ} {α : Type*} [AddCommMonoid α] (i : Fin n)
    (f : Fin n → α) :
    (∑ j : {j : Fin n // j ≠ i}, f j.1) = ∑ j ∈ Finset.univ.erase i, f j := by
  rw [← Finset.sum_coe_sort (Finset.univ.erase i)]
  exact Fintype.sum_equiv
    { toFun := fun j ↦ ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ j.1⟩⟩
      invFun := fun j ↦ ⟨j.1, (Finset.mem_erase.mp j.2).1⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
    _ _ fun _ ↦ rfl

private lemma sum_compl_row_sq {n : ℕ} (i : Fin n) (w : Fin n → ℂ) :
    ‖w i‖ ^ 2 + ∑ j : {j : Fin n // j ≠ i}, ‖w j.1‖ ^ 2 = ‖WithLp.toLp 2 w‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, sum_subtype_ne_eq_erase i (fun l ↦ ‖w l‖ ^ 2)]
  simp

private lemma bilinear_row_split {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (i : Fin n)
    (w y : Fin n → ℂ) :
    w i * (A *ᵥ y) i =
      (∑ k : Fin n, (Aᵀ *ᵥ w) k * y k) -
        ∑ j : {j : Fin n // j ≠ i}, w j.1 * (A *ᵥ y) j.1 := by
  have htot : ∑ k : Fin n, (Aᵀ *ᵥ w) k * y k = ∑ l : Fin n, w l * (A *ᵥ y) l := by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  rw [htot, sum_subtype_ne_eq_erase i (fun l ↦ w l * (A *ᵥ y) l),
    ← Finset.add_sum_erase Finset.univ (fun l ↦ w l * (A *ᵥ y) l) (Finset.mem_univ i)]
  ring

private lemma row_dot_bound_of_rest {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (i : Fin n)
    {w' y : Fin n → ℂ} {η c₀ : ℝ} (hc₀ : 0 < c₀)
    (hw'_unit : ‖WithLp.toLp 2 w'‖ = 1) (hw'_T : ‖WithLp.toLp 2 (Aᵀ *ᵥ w')‖ ≤ η)
    (hw'_i : c₀ ≤ ‖w' i‖) (hy_unit : ‖WithLp.toLp 2 y‖ = 1)
    (hy_rest : Real.sqrt (∑ j : {j : Fin n // j ≠ i}, ‖(A *ᵥ y) j.1‖ ^ 2) ≤
      η + (1 - Real.sqrt (1 - c₀ ^ 2)) * η) :
    ‖(A *ᵥ y) i‖ ≤ 2 * η / c₀ := by
  have hη : 0 ≤ η := (norm_nonneg _).trans hw'_T
  let θ : ℝ := Real.sqrt (1 - c₀ ^ 2)
  have hw'_rest : Real.sqrt (∑ j : {j : Fin n // j ≠ i}, ‖w' j.1‖ ^ 2) ≤ θ := by
    have hcompl := sum_compl_row_sq i w'
    rw [hw'_unit, one_pow] at hcompl
    have : c₀ ^ 2 ≤ ‖w' i‖ ^ 2 := pow_le_pow_left₀ hc₀.le hw'_i 2
    exact Real.sqrt_le_sqrt (by linarith)
  have hcs1 : ‖∑ k : Fin n, (Aᵀ *ᵥ w') k * y k‖ ≤ η := by
    have h1 := norm_sum_mul_le_l2 (Aᵀ *ᵥ w') y
    have hT : Real.sqrt (∑ k : Fin n, ‖(Aᵀ *ᵥ w') k‖ ^ 2) ≤ η := by
      rwa [EuclideanSpace.norm_eq] at hw'_T
    have hy : Real.sqrt (∑ k : Fin n, ‖y k‖ ^ 2) = 1 := by
      rwa [EuclideanSpace.norm_eq] at hy_unit
    rw [hy, mul_one] at h1
    exact h1.trans hT
  have hcs2 : ‖∑ j : {j : Fin n // j ≠ i}, w' j.1 * (A *ᵥ y) j.1‖ ≤
      θ * (η + (1 - θ) * η) := by
    refine (norm_sum_mul_le_l2 (fun j : {j : Fin n // j ≠ i} ↦ w' j.1)
      (fun j ↦ (A *ᵥ y) j.1)).trans ?_
    exact mul_le_mul hw'_rest hy_rest (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hprod_le : ‖w' i‖ * ‖(A *ᵥ y) i‖ ≤ 2 * η := by
    have htri : ‖w' i * (A *ᵥ y) i‖ ≤
        ‖∑ k : Fin n, (Aᵀ *ᵥ w') k * y k‖ +
          ‖∑ j : {j : Fin n // j ≠ i}, w' j.1 * (A *ᵥ y) j.1‖ := by
      rw [bilinear_row_split A i w' y]; exact norm_sub_le _ _
    rw [norm_mul] at htri
    exact htri.trans ((add_le_add hcs1 hcs2).trans (by nlinarith [sq_nonneg (1 - θ)]))
  rw [le_div_iff₀ hc₀]
  calc ‖(A *ᵥ y) i‖ * c₀ ≤ ‖(A *ᵥ y) i‖ * ‖w' i‖ :=
        mul_le_mul_of_nonneg_left hw'_i (norm_nonneg _)
    _ = ‖w' i‖ * ‖(A *ᵥ y) i‖ := mul_comm _ _
    _ ≤ 2 * η := hprod_le

/-- **General row-exposure elimination bound.** Let `M` be a deterministic `n × n` complex matrix,
`N` a random `n × n` complex matrix on `(Ω, Q)` such that each row `i ∈ I` is independent of the
remaining `n - 1` rows, and `S` a set of complex unit vectors with row-`i` Lévy concentration at
radius `2 * η / c₀` at most `β` (`η, c₀ > 0`, `0 ≤ β`). On any auxiliary event `E_aux` where the
existence of a near-null vector in `S` guarantees a unit vector `w'` with `‖(M + N ω)ᵀ w'‖₂ ≤ η`
and `c₀ ≤ ‖w' i‖` for some `i ∈ I`, we have
`Q.real ({ω | ∃ v ∈ S, ‖(M + N ω) v‖₂ ≤ η} ∩ E_aux) ≤ |I| * β`. -/
theorem eliminate_poor_row_exposure {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℂ) {N : Ω → Matrix (Fin n) (Fin n) ℂ}
    {Q : Measure Ω} [IsProbabilityMeasure Q]
    (hmeas : ∀ i j, Measurable fun ω ↦ N ω i j)
    (I : Finset (Fin n))
    (hind : ∀ i ∈ I,
      IndepFun (fun ω k ↦ N ω i k) (fun ω (j : {j : Fin n // j ≠ i}) k ↦ N ω j.1 k) Q)
    {S : Set (Fin n → ℂ)} (hS_unit : ∀ v ∈ S, ‖WithLp.toLp 2 v‖ = 1)
    {η c₀ β : ℝ} (hη : 0 < η) (hc₀ : 0 < c₀) (hβ : 0 ≤ β)
    (hS_poor : ∀ i ∈ I, ∀ v ∈ S, vecLevyConc v (fun k ω ↦ N ω i k) Q (2 * η / c₀) ≤ β)
    (E_aux : Set Ω)
    (hw' : ∀ ω ∈ E_aux, (∃ v ∈ S, ‖WithLp.toLp 2 ((M + N ω) *ᵥ v)‖ ≤ η) →
      ∃ i ∈ I, ∃ w' : Fin n → ℂ,
        ‖WithLp.toLp 2 w'‖ = 1 ∧ ‖WithLp.toLp 2 ((M + N ω)ᵀ *ᵥ w')‖ ≤ η ∧ c₀ ≤ ‖w' i‖) :
    Q.real ({ω | ∃ v ∈ S, ‖WithLp.toLp 2 ((M + N ω) *ᵥ v)‖ ≤ η} ∩ E_aux) ≤
      (I.card : ℝ) * β := by
  classical
  by_cases hS_ne : S.Nonempty
  · have : Nonempty ↥S := hS_ne.to_subtype
    obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq ↥S
    let θ : ℝ := Real.sqrt (1 - c₀ ^ 2)
    have hθ_lt : θ < 1 := by
      have hc₀_sq : 0 < c₀ ^ 2 := sq_pos_of_pos hc₀
      rcases le_or_gt (1 - c₀ ^ 2) 0 with hle0 | hgt0
      · exact (Real.sqrt_eq_zero_of_nonpos hle0).trans_lt zero_lt_one
      · exact (Real.sqrt_lt_sqrt hgt0.le (by linarith)).trans_eq Real.sqrt_one
    let δ : ℝ := (1 - θ) * η
    have hδ_pos : 0 < δ := mul_pos (sub_pos.mpr hθ_lt) hη
    let A_ev : Fin n → Set Ω := fun i ↦
      {ω | (∃ v ∈ S, ‖WithLp.toLp 2 ((M + N ω) *ᵥ v)‖ ≤ η) ∧
        ∃ w' : Fin n → ℂ,
          ‖WithLp.toLp 2 w'‖ = 1 ∧ ‖WithLp.toLp 2 ((M + N ω)ᵀ *ᵥ w')‖ ≤ η ∧ c₀ ≤ ‖w' i‖}
    have hcover :
        {ω | ∃ v ∈ S, ‖WithLp.toLp 2 ((M + N ω) *ᵥ v)‖ ≤ η} ∩ E_aux ⊆ ⋃ i ∈ I, A_ev i := by
      rintro ω ⟨hωS, hωE⟩
      obtain ⟨i, hiI, w', hw'1, hw'2, hw'3⟩ := hw' ω hωE hωS
      exact Set.mem_biUnion hiI ⟨hωS, w', hw'1, hw'2, hw'3⟩
    have hrow_bound : ∀ i ∈ I, Q.real (A_ev i) ≤ β := by
      intro i hiI
      let row_i : Ω → Fin n → ℂ := fun ω k ↦ N ω i k
      let rest_i : Ω → {j : Fin n // j ≠ i} → Fin n → ℂ := fun ω j k ↦ N ω j.1 k
      have hmeas_row : Measurable row_i := measurable_pi_iff.mpr fun k ↦ hmeas i k
      have hmeas_rest : Measurable rest_i :=
        measurable_pi_iff.mpr fun j ↦ measurable_pi_iff.mpr fun k ↦ hmeas j.1 k
      let goodNat : ({j : Fin n // j ≠ i} → Fin n → ℂ) → ℕ → Prop := fun B m ↦
        Real.sqrt (∑ j : {j : Fin n // j ≠ i},
          ‖∑ k : Fin n, (M j.1 k + B j k) * (d m).1 k‖ ^ 2) ≤ η + δ
      have hmeas_good : ∀ m : ℕ, MeasurableSet {B | goodNat B m} := fun m ↦
        (isClosed_le (by fun_prop) continuous_const).measurableSet
      let hasGood : ({j : Fin n // j ≠ i} → Fin n → ℂ) → Prop := fun B ↦ ∃ m : ℕ, goodNat B m
      have hmeas_hasGood : MeasurableSet {B | hasGood B} := by
        rw [show {B | hasGood B} = ⋃ m : ℕ, {B | goodNat B m} by ext; simp [hasGood]]
        exact MeasurableSet.iUnion hmeas_good
      let natSel : ({j : Fin n // j ≠ i} → Fin n → ℂ) → ℕ :=
        fun B ↦ if h : hasGood B then Nat.find h else 0
      have hmeas_natSel : Measurable natSel := by
        refine measurable_to_countable' fun m ↦ ?_
        rcases eq_or_ne m 0 with rfl | hm0
        · have heq : natSel ⁻¹' {0} = {B | hasGood B}ᶜ ∪ {B | goodNat B 0} := by
            ext B
            by_cases h : hasGood B <;> simp [natSel, h, Nat.find_eq_zero]
          exact heq ▸ hmeas_hasGood.compl.union (hmeas_good 0)
        · have heq : natSel ⁻¹' {m} =
              {B | goodNat B m} ∩ ⋂ k : Fin m, {B | goodNat B k.1}ᶜ := by
            ext B
            simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff,
              Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_compl_iff, natSel]
            constructor
            · intro hsel
              have h : hasGood B := by by_contra hnot; simp [hnot, hm0.symm] at hsel
              simp only [h, ↓reduceDIte, Nat.find_eq_iff] at hsel
              exact ⟨hsel.1, fun k ↦ hsel.2 k.1 k.2⟩
            · rintro ⟨hgm, hlt⟩
              have h : hasGood B := ⟨m, hgm⟩
              simp only [h, ↓reduceDIte]
              exact (Nat.find_eq_iff h).mpr ⟨hgm, fun k hk ↦ hlt ⟨k, hk⟩⟩
          exact heq ▸ (hmeas_good m).inter (MeasurableSet.iInter fun k ↦ (hmeas_good k.1).compl)
      let ySel : ({j : Fin n // j ≠ i} → Fin n → ℂ) → (Fin n → ℂ) :=
        (fun m : ℕ ↦ (d m).1) ∘ natSel
      have hmeas_ySel : Measurable ySel := (measurable_of_countable _).comp hmeas_natSel
      let G : Set ((Fin n → ℂ) × ({j : Fin n // j ≠ i} → Fin n → ℂ)) :=
        {p | ‖(∑ k : Fin n, ySel p.2 k * p.1 k) - (-(M *ᵥ ySel p.2) i)‖ ≤ 2 * η / c₀}
      have hmeas_G : MeasurableSet G := by
        let g : (Fin n → ℂ) × (Fin n → ℂ) → ℝ :=
          fun q ↦ ‖(∑ k : Fin n, q.2 k * q.1 k) - (-(∑ k : Fin n, M i k * q.2 k))‖
        have hg_cont : Continuous g := by fun_prop
        exact (hg_cont.measurable.comp (measurable_fst.prodMk (hmeas_ySel.comp measurable_snd)))
          measurableSet_Iic
      have hsub_G : A_ev i ⊆ {ω | (row_i ω, rest_i ω) ∈ G} := by
        rintro ω ⟨⟨v, hvS, hv_norm⟩, w', hw'_unit, hw'_T, hw'_i⟩
        have hex_m : ∃ m : ℕ, ‖WithLp.toLp 2 ((M + N ω) *ᵥ (d m).1)‖ < η + δ := by
          let U : Set ↥S := {u | ‖WithLp.toLp 2 ((M + N ω) *ᵥ u.1)‖ < η + δ}
          have hcont_vec : Continuous fun w : Fin n → ℂ ↦
              Real.sqrt (∑ l : Fin n, ‖∑ k : Fin n, (M l k + N ω l k) * w k‖ ^ 2) := by fun_prop
          have heq_norm : (fun u : ↥S ↦ ‖WithLp.toLp 2 ((M + N ω) *ᵥ u.1)‖) =
              (fun w : Fin n → ℂ ↦
                Real.sqrt (∑ l : Fin n, ‖∑ k : Fin n, (M l k + N ω l k) * w k‖ ^ 2)) ∘
              Subtype.val := by
            ext u; rw [EuclideanSpace.norm_eq]; simp [Matrix.mulVec, dotProduct, Matrix.add_apply]
          have hU_open : IsOpen U := by
            refine isOpen_lt ?_ continuous_const
            rw [heq_norm]; exact hcont_vec.comp continuous_subtype_val
          exact hd.exists_mem_open hU_open
            ⟨⟨v, hvS⟩, lt_of_le_of_lt hv_norm (lt_add_of_pos_right η hδ_pos)⟩
        obtain ⟨m, hm⟩ := hex_m
        have hgood_m : goodNat (rest_i ω) m := by
          have hrow_eq : ∀ j : {j : Fin n // j ≠ i},
              (∑ k : Fin n, (M j.1 k + rest_i ω j k) * (d m).1 k) =
                ((M + N ω) *ᵥ (d m).1) j.1 := fun j ↦ by
            simp [rest_i, Matrix.mulVec, dotProduct, Matrix.add_apply]
          dsimp only [goodNat]
          simp_rw [hrow_eq]
          have hcompl := sum_compl_row_sq i ((M + N ω) *ᵥ (d m).1)
          have hsq_le : ∑ j : {j : Fin n // j ≠ i}, ‖((M + N ω) *ᵥ (d m).1) j.1‖ ^ 2 ≤
              ‖WithLp.toLp 2 ((M + N ω) *ᵥ (d m).1)‖ ^ 2 := by
            linarith [sq_nonneg ‖((M + N ω) *ᵥ (d m).1) i‖]
          exact ((Real.sqrt_le_sqrt hsq_le).trans_eq (Real.sqrt_sq (norm_nonneg _))).trans hm.le
        have hhas : hasGood (rest_i ω) := ⟨m, hgood_m⟩
        have hgood_sel : goodNat (rest_i ω) (natSel (rest_i ω)) := by
          simp only [natSel, hhas, ↓reduceDIte]; exact Nat.find_spec hhas
        let y : Fin n → ℂ := ySel (rest_i ω)
        have hy_rest : Real.sqrt (∑ j : {j : Fin n // j ≠ i},
            ‖((M + N ω) *ᵥ y) j.1‖ ^ 2) ≤ η + δ := by
          dsimp only [goodNat] at hgood_sel
          have hrow_eq : ∀ j : {j : Fin n // j ≠ i},
              (∑ k : Fin n, (M j.1 k + rest_i ω j k) * y k) = ((M + N ω) *ᵥ y) j.1 := fun j ↦ by
            simp [rest_i, Matrix.mulVec, dotProduct, Matrix.add_apply]
          change Real.sqrt (∑ j : {j : Fin n // j ≠ i},
            ‖∑ k : Fin n, (M j.1 k + rest_i ω j k) * y k‖ ^ 2) ≤ η + δ at hgood_sel
          simpa only [hrow_eq] using hgood_sel
        have hdiv := row_dot_bound_of_rest (M + N ω) i hc₀ hw'_unit hw'_T hw'_i
          (hS_unit y (d (natSel (rest_i ω))).2) hy_rest
        have hentry : ((M + N ω) *ᵥ y) i =
            (∑ k : Fin n, y k * row_i ω k) - (-(M *ᵥ y) i) := by
          simp only [row_i, Matrix.mulVec, dotProduct, Matrix.add_apply, add_mul,
            Finset.sum_add_distrib, sub_neg_eq_add]
          rw [add_comm]
          exact congrArg (· + (M *ᵥ y) i) (Finset.sum_congr rfl fun k _ ↦ mul_comm _ _)
        change ‖(∑ k : Fin n, y k * row_i ω k) - (-(M *ᵥ y) i)‖ ≤ 2 * η / c₀
        rwa [← hentry]
      have hG_le : Q.real {ω | (row_i ω, rest_i ω) ∈ G} ≤ β := by
        refine measureReal_indep_prod_le hmeas_row hmeas_rest (hind i hiI) hmeas_G hβ fun B ↦ ?_
        calc Q.real {ω | ‖(∑ k : Fin n, ySel B k * row_i ω k) - (-(M *ᵥ ySel B) i)‖ ≤
                2 * η / c₀}
            ≤ vecLevyConc (ySel B) (fun k ω ↦ N ω i k) Q (2 * η / c₀) := by
              rw [vecLevyConc_def]
              exact measureReal_norm_sub_le_complexLevyConc _ Q _ _
          _ ≤ β := hS_poor i hiI (ySel B) (d (natSel B)).2
      exact (measureReal_mono hsub_G (measure_ne_top Q _)).trans hG_le
    calc Q.real ({ω | ∃ v ∈ S, ‖WithLp.toLp 2 ((M + N ω) *ᵥ v)‖ ≤ η} ∩ E_aux)
        ≤ Q.real (⋃ i ∈ I, A_ev i) := measureReal_mono hcover (measure_ne_top Q _)
      _ ≤ ∑ i ∈ I, Q.real (A_ev i) := measureReal_biUnion_finset_le I A_ev
      _ ≤ ∑ _i ∈ I, β := Finset.sum_le_sum hrow_bound
      _ = (I.card : ℝ) * β := by simp [nsmul_eq_mul]
  · have hempty : {ω | ∃ v ∈ S, ‖WithLp.toLp 2 ((M + N ω) *ᵥ v)‖ ≤ η} ∩ E_aux = ∅ := by
      rw [Set.not_nonempty_iff_eq_empty] at hS_ne
      simp [hS_ne]
    rw [hempty, measureReal_empty]
    exact mul_nonneg (Nat.cast_nonneg _) hβ

private lemma exists_coord_ge_inv_sqrt {n : ℕ} [NeZero n] {w : Fin n → ℂ}
    (hw : ‖WithLp.toLp 2 w‖ = 1) :
    ∃ i : Fin n, 1 / Real.sqrt n ≤ ‖w i‖ := by
  by_contra! hall
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hsq : ∑ i : Fin n, ‖w i‖ ^ 2 < ∑ _i : Fin n, (1 / (n : ℝ)) := by
    refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ ?_
    have hi := pow_lt_pow_left₀ (hall i) (norm_nonneg _) two_ne_zero
    rwa [div_pow, one_pow, Real.sq_sqrt hn_pos.le] at hi
  have hunit : ∑ i : Fin n, ‖w i‖ ^ 2 = 1 := by
    have := congrArg (· ^ 2) hw
    rwa [EuclideanSpace.norm_sq_eq, one_pow] at this
  have hrhs : (∑ _i : Fin n, (1 / (n : ℝ))) = 1 := by
    simp [Finset.sum_const, nsmul_eq_mul, hn_pos.ne']
  linarith

/-- **Unconditional poor-vector elimination.** For an i.i.d. `n × n` complex random matrix `N`
(`n > 0`) with entry law `μ`, if every unit vector `v ∈ S` satisfies
`lawLevyConc v μ (2 * η * √n) ≤ β` (`η > 0`, `0 ≤ β`), then
`P.real {ω | ∃ v ∈ S, ‖(M + N ω) v‖₂ ≤ η} ≤ n * β`. -/
theorem eliminate_poor_unconditional {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} [NeZero n]
    (M : Matrix (Fin n) (Fin n) ℂ) {N : Ω → Matrix (Fin n) (Fin n) ℂ}
    {μ : Measure ℂ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hN : IsIIDComplexMatrix N μ P)
    {S : Set (Fin n → ℂ)} (hS_unit : ∀ v ∈ S, ‖WithLp.toLp 2 v‖ = 1)
    {η β : ℝ} (hη : 0 < η) (hβ : 0 ≤ β)
    (hS_poor : ∀ v ∈ S, lawLevyConc v μ (2 * η * Real.sqrt n) ≤ β) :
    P.real {ω | ∃ v ∈ S, ‖WithLp.toLp 2 ((M + N ω) *ᵥ v)‖ ≤ η} ≤ (n : ℝ) * β := by
  obtain ⟨hmeas, _, hlaw⟩ := isIIDComplexMatrix_iff.mp hN
  have hn_sqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos n))
  have hc₀_pos : 0 < 1 / Real.sqrt n := one_div_pos.mpr hn_sqrt_pos
  have hrad : 2 * η / (1 / Real.sqrt n) = 2 * η * Real.sqrt n := by
    field_simp
  have hpoor_row : ∀ i ∈ (Finset.univ : Finset (Fin n)), ∀ v ∈ S,
      vecLevyConc v (fun k ω ↦ N ω i k) P (2 * η / (1 / Real.sqrt n)) ≤ β := by
    intro i _ v hvS
    rw [hrad, vecLevyConc_eq_lawLevyConc v (fun k ↦ hmeas i k) (hN.iIndepFun_row i)
      (fun k ↦ hlaw i k)]
    exact hS_poor v hvS
  have hmain := eliminate_poor_row_exposure M hmeas Finset.univ
    (fun i _ ↦ hN.indepFun_row_rest i) hS_unit hη hc₀_pos hβ hpoor_row Set.univ ?_
  · simpa [Set.inter_univ, Fintype.card_fin] using hmain
  · intro ω _ ⟨v, hvS, hv_le⟩
    have hmsv : (M + N ω).minSingularValue ≤ η :=
      (minSingularValue_le_iff_exists_unit (M + N ω)).mpr ⟨v, hS_unit v hvS, hv_le⟩
    rw [← minSingularValue_transpose] at hmsv
    obtain ⟨w', hw'_unit, hw'_le⟩ := (minSingularValue_le_iff_exists_unit (M + N ω)ᵀ).mp hmsv
    obtain ⟨i, hi⟩ := exists_coord_ge_inv_sqrt hw'_unit
    exact ⟨i, Finset.mem_univ i, w', hw'_unit, hw'_le, hi⟩

/-- **Conditioned poor-vector elimination outside the compressible-transpose event.** Let `Q` be a
probability measure under which every row `i ∈ I` of `N` is independent of the remaining `n - 1`
rows, with `|Iᶜ| ≤ δ₁`. If every unit vector `v ∈ S` satisfies
`vecLevyConc v (row_i) Q (2 * η * sβ * √n) ≤ β` (`sβ, η > 0`, `0 ≤ β`), then
`Q.real ({∃ v ∈ S, ‖(M + N ω) v‖₂ ≤ η} ∩ {¬ ∃ w ∈ Comp(δ₁, sβ⁻¹), ‖(M + N ω)ᵀ w‖₂ ≤ η}) ≤
|I| * β`. -/
theorem eliminate_poor_incompressible {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} [NeZero n]
    (M : Matrix (Fin n) (Fin n) ℂ) {N : Ω → Matrix (Fin n) (Fin n) ℂ}
    {Q : Measure Ω} [IsProbabilityMeasure Q]
    (hmeas : ∀ i j, Measurable fun ω ↦ N ω i j)
    (I : Finset (Fin n)) {δ₁ sβ η β : ℝ}
    (hI : ((Iᶜ : Finset (Fin n)).card : ℝ) ≤ δ₁)
    (hind : ∀ i ∈ I,
      IndepFun (fun ω k ↦ N ω i k) (fun ω (j : {j : Fin n // j ≠ i}) k ↦ N ω j.1 k) Q)
    {S : Set (Fin n → ℂ)} (hS_unit : ∀ v ∈ S, ‖WithLp.toLp 2 v‖ = 1)
    (hsβ : 0 < sβ) (hη : 0 < η) (hβ : 0 ≤ β)
    (hS_poor : ∀ i ∈ I, ∀ v ∈ S,
      vecLevyConc v (fun k ω ↦ N ω i k) Q (2 * η * sβ * Real.sqrt n) ≤ β) :
    Q.real ({ω | ∃ v ∈ S, ‖WithLp.toLp 2 ((M + N ω) *ᵥ v)‖ ≤ η} ∩
      {ω | ¬ ∃ w ∈ complexCompressibleVectors n δ₁ sβ⁻¹,
        ‖WithLp.toLp 2 ((M + N ω)ᵀ *ᵥ w)‖ ≤ η}) ≤ (I.card : ℝ) * β := by
  have hn_sqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos n))
  let c₀ : ℝ := sβ⁻¹ / Real.sqrt n
  have hc₀_pos : 0 < c₀ := div_pos (inv_pos.mpr hsβ) hn_sqrt_pos
  have hrad : 2 * η / c₀ = 2 * η * sβ * Real.sqrt n := by
    dsimp [c₀]
    have hsβ_ne : sβ ≠ 0 := hsβ.ne'
    have hsq_ne : Real.sqrt n ≠ 0 := hn_sqrt_pos.ne'
    field_simp
  have hpoor_c₀ : ∀ i ∈ I, ∀ v ∈ S,
      vecLevyConc v (fun k ω ↦ N ω i k) Q (2 * η / c₀) ≤ β := by
    intro i hiI v hvS
    rw [hrad]
    exact hS_poor i hiI v hvS
  refine eliminate_poor_row_exposure M hmeas I hind hS_unit hη hc₀_pos hβ hpoor_c₀ _ ?_
  intro ω hω_nocomp ⟨v, hvS, hv_le⟩
  have hmsv : (M + N ω).minSingularValue ≤ η :=
    (minSingularValue_le_iff_exists_unit (M + N ω)).mpr ⟨v, hS_unit v hvS, hv_le⟩
  rw [← minSingularValue_transpose] at hmsv
  obtain ⟨w', hw'_unit, hw'_le⟩ := (minSingularValue_le_iff_exists_unit (M + N ω)ᵀ).mp hmsv
  have hw'_incomp : w' ∈ complexIncompressibleVectors n δ₁ sβ⁻¹ := by
    rw [mem_complexIncompressibleVectors]
    refine ⟨hw'_unit, fun hw'_comp ↦ hω_nocomp ⟨w', hw'_comp, hw'_le⟩⟩
  obtain ⟨i, hi_not_compl, hi_ge⟩ :=
    exists_not_mem_of_mem_complexIncompressibleVectors (inv_pos.mpr hsβ) hw'_incomp hI
  have hiI : i ∈ I := not_not.mp (Finset.mem_compl.not.mp hi_not_compl)
  exact ⟨i, hiI, w', hw'_unit, hw'_le, hi_ge⟩

end RowExposureElimination

end Papers.arxiv_1908_11255
