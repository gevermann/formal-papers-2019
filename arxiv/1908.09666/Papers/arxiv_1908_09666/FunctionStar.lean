module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhou Mai, "From Kontsevich Graphs to
   Feynman graphs, a Viewpoint from the Star Products of Scalar Fields", arXiv:1908.09666 (v4),
   https://arxiv.org/abs/1908.09666. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.QuantizationMomentumMap.FormalStar
public import Papers.arxiv_1908_09666.Adjacency
public import Papers.arxiv_1908_09666.Defs

import Mathlib.Tactic.Abel

/-!
# Star Products at the Level of Functions

This module formalizes Section 2.1 and the core definitions of Section 2.2 of `arXiv:1908.09666v4`:
the tensor-form star product `(F_m(x) ⋆_K G_n(y))_⊗` associated with an `𝒜`-valued propagator
matrix `K`, its associativity via the triple exponential formula, the induced normalized star
product `f ⋆_K g` on `C^∞_𝒜`, and low-degree cochain expansions `starCoeffs K 0/1/2`.

## Main declarations
- `Papers.arxiv_1908_09666.constSeries`, `formalExpSeriesLinear`, `cauchyTensorSeries`
- `Papers.arxiv_1908_09666.tensorPartialDeriv_succ`
- `Papers.arxiv_1908_09666.tensorStar`, `tensorStar_eq_sum_pairBivectorOp`, `tensorStarSeries`
- `Papers.arxiv_1908_09666.tensorAssocEquiv`, `tripleBivectorXY`, `tripleBivectorXZ`,
  `tripleBivectorYZ`, `tensorStar_assoc_left_eq_triple`, `tensorStar_assoc_right_eq_triple`,
  `tensorStar_assoc`
- `Papers.arxiv_1908_09666.starCoeffs`, `starCoeffs_zero_apply`, `starCoeffs_one_apply`,
  `starCoeffs_two_apply`, `isStarProductCoeffs_starCoeffs`, `ordinaryStar`,
  `ordinaryStar_tensorMul`, `evalAt_ordinaryStar`, `paramStarCoeffs`

## Source correspondence
- Section 2.1 (`main.tex`, lines 265–438): Eq. (2.2) (`tensorPartialDeriv_succ`), Definition 2.1
  (`tensorStar`, Eq. (2.3)), Remark 2.1 (`tensorStarSeries`, Eq. (2.4)
  `tensorStar_eq_sum_pairBivectorOp`), associativity (`tensorStar_assoc`, Eqs. (2.5)–(2.6)),
  and Remark 2.2 (`paramStarCoeffs`).
- Section 2.2 (`main.tex`, lines 448–563): Definition 2.2 (`ordinaryStar_tensorMul`,
  Eqs. (2.7)–(2.8)), Definition 2.3 (`ordinaryStar`, `evalAt_ordinaryStar`, Eq. (2.9)),
  Remark 2.3, and low-degree `starCoeffs` expansions (`main.tex`, lines 548–563).
-/

public section

namespace Papers.arxiv_1908_09666

open scoped TensorProduct
open TopologicalSpace

/-! ### Power Series Linearity Helpers and Iterated Coproduct Splitting (Eq. 2.2) -/

section SeriesHelpers

theorem seriesCoeff_add {M : Type*} [AddCommMonoid M] (k : ℕ) (s t : PowerSeries M) :
    seriesCoeff k (s + t) = seriesCoeff k s + seriesCoeff k t := by
  rw [seriesCoeff_def, seriesCoeff_def, seriesCoeff_def]; rfl

theorem seriesCoeff_smul {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (k : ℕ) (r : R) (s : PowerSeries M) :
    seriesCoeff k (r • s) = r • seriesCoeff k s := by
  rw [seriesCoeff_def, seriesCoeff_def]; rfl

theorem mapSeries_id {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (s : PowerSeries M) : mapSeries (LinearMap.id : M →ₗ[R] M) s = s :=
  powerSeries_ext_seriesCoeff fun k ↦ by simp

theorem formalExpSeries_zero {R M : Type*} [CommRing R] [Algebra ℝ R] [AddCommGroup M]
    [Module R M] (s : PowerSeries M) : formalExpSeries (0 : Module.End R M) s = s := by
  refine powerSeries_ext_seriesCoeff fun n ↦ ?_
  rw [seriesCoeff_formalExpSeries, Finset.sum_eq_single (0, n)]
  · simp
  · rintro ⟨_ | u, v⟩ hm hne
    · rw [Finset.mem_antidiagonal, zero_add] at hm; exact (hne (Prod.ext rfl hm)).elim
    · simp [zero_pow (Nat.succ_ne_zero u)]
  · exact fun hn ↦ (hn (Finset.mem_antidiagonal.mpr (zero_add n))).elim

theorem sum_antidiag_fst_zero {M : Type*} [AddCommMonoid M] (k : ℕ) (f : ℕ → ℕ → M)
    (h : ∀ u v, f (u + 1) v = 0) : (∑ p ∈ Finset.antidiagonal k, f p.1 p.2) = f 0 k := by
  rw [Finset.sum_eq_single (0, k)]
  · rintro ⟨_ | u, v⟩ hm hne
    · rw [Finset.mem_antidiagonal, zero_add] at hm; exact (hne (Prod.ext rfl hm)).elim
    · exact h u v
  · exact fun hn ↦ (hn (Finset.mem_antidiagonal.mpr (zero_add k))).elim

theorem sum_antidiag_snd_zero {M : Type*} [AddCommMonoid M] (k : ℕ) (f : ℕ → ℕ → M)
    (h : ∀ u v, f u (v + 1) = 0) : (∑ p ∈ Finset.antidiagonal k, f p.1 p.2) = f k 0 := by
  rw [Finset.sum_eq_single (k, 0)]
  · rintro ⟨u, _ | v⟩ hm hne
    · rw [Finset.mem_antidiagonal, add_zero] at hm; exact (hne (Prod.ext hm rfl)).elim
    · exact h u v
  · exact fun hn ↦ (hn (Finset.mem_antidiagonal.mpr (add_zero k))).elim

theorem sum_antidiag_assoc {M : Type*} [AddCommMonoid M] (n : ℕ) (F : ℕ → ℕ → ℕ → M) :
    ∑ x ∈ Finset.antidiagonal n, ∑ y ∈ Finset.antidiagonal x.2, F x.1 y.1 y.2 =
      ∑ z ∈ Finset.antidiagonal n, ∑ w ∈ Finset.antidiagonal z.1, F w.1 w.2 z.2 := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij'
    (fun x : Σ _ : ℕ × ℕ, ℕ × ℕ ↦ (⟨(x.1.1 + x.2.1, x.2.2), (x.1.1, x.2.1)⟩ : _))
    (fun z : Σ _ : ℕ × ℕ, ℕ × ℕ ↦ (⟨(z.2.1, z.2.2 + z.1.2), (z.2.2, z.1.2)⟩ : _))
    (fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ hx ↦ by
      simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hx ⊢; exact ⟨by omega, trivial⟩)
    (fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ hz ↦ by
      simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hz ⊢; exact ⟨by omega, trivial⟩)
    (fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ hx ↦ by
      simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hx
      exact Sigma.ext (Prod.ext rfl (by dsimp only; omega)) (heq_of_eq rfl))
    (fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ hz ↦ by
      simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hz
      exact Sigma.ext (Prod.ext (by dsimp only; omega) rfl) (heq_of_eq rfl))
    (fun _ _ ↦ rfl)

theorem sum_antidiag_assoc_right {M : Type*} [AddCommMonoid M] (n : ℕ)
    (F : ℕ → ℕ → ℕ → M) :
    ∑ x ∈ Finset.antidiagonal n, ∑ y ∈ Finset.antidiagonal x.2, F y.1 x.1 y.2 =
      ∑ z ∈ Finset.antidiagonal n, ∑ w ∈ Finset.antidiagonal z.2, F z.1 w.1 w.2 := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij'
    (fun x : Σ _ : ℕ × ℕ, ℕ × ℕ ↦ (⟨(x.2.1, x.1.1 + x.2.2), (x.1.1, x.2.2)⟩ : _))
    (fun z : Σ _ : ℕ × ℕ, ℕ × ℕ ↦ (⟨(z.2.1, z.1.1 + z.2.2), (z.1.1, z.2.2)⟩ : _))
    (fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ hx ↦ by
      simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hx ⊢; exact ⟨by omega, trivial⟩)
    (fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ hz ↦ by
      simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hz ⊢; exact ⟨by omega, trivial⟩)
    (fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ hx ↦ by
      simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hx
      exact Sigma.ext (Prod.ext rfl (by dsimp only; omega)) (heq_of_eq rfl))
    (fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ hz ↦ by
      simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hz
      exact Sigma.ext (Prod.ext rfl (by dsimp only; omega)) (heq_of_eq rfl))
    (fun _ _ ↦ rfl)

theorem sum4_swap {α β γ δ M : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [AddCommMonoid M] (F : α → β → γ → δ → M) :
    (∑ a, ∑ b, ∑ c, ∑ e, F a b c e) = ∑ c, ∑ e, ∑ a, ∑ b, F a b c e := by
  trans ∑ p : α × β, ∑ q : γ × δ, F p.1 p.2 q.1 q.2
  · rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
      (Fintype.sum_prod_type fun q : γ × δ ↦ F a b q.1 q.2).symm
  · rw [Finset.sum_comm, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun e _ ↦
      Fintype.sum_prod_type fun p : α × β ↦ F p.1 p.2 c e

theorem upperPairs_sum {M : Type*} [AddCommMonoid M] (N : ℕ) (g : Fin N → Fin N → M) :
    ∑ p ∈ upperPairs N, g p.1 p.2 = ∑ i : Fin N, ∑ j : Fin N, if i < j then g i j else 0 := by
  have hfilt : upperPairs N = Finset.univ.filter fun p : Fin N × Fin N ↦ p.1 < p.2 := by
    ext ⟨a, b⟩; simp [mem_upperPairs]
  rw [hfilt, Finset.sum_filter, Fintype.sum_prod_type]

/-- Embed an element `x : M` as a degree-zero constant formal power series in `PowerSeries M`. -/
noncomputable def constSeries {M : Type*} [Zero M] (x : M) : PowerSeries M :=
  PowerSeries.mk fun k ↦ if k = 0 then x else 0

@[simp]
theorem seriesCoeff_constSeries {M : Type*} [Zero M] (k : ℕ) (x : M) :
    seriesCoeff k (constSeries x) = if k = 0 then x else 0 := by simp [constSeries]

theorem mapSeries_constSeries {R M N : Type*} [Semiring R] [AddCommMonoid M] [AddCommMonoid N]
    [Module R M] [Module R N] (L : M →ₗ[R] N) (x : M) :
    mapSeries L (constSeries x) = constSeries (L x) :=
  powerSeries_ext_seriesCoeff fun k ↦ by rcases k with _ | k <;> simp

private noncomputable def mapSeriesLinear {R M N : Type*} [Semiring R] [AddCommMonoid M]
    [AddCommMonoid N] [Module R M] [Module R N] (L : M →ₗ[R] N) :
    PowerSeries M →ₗ[R] PowerSeries N where
  toFun := mapSeries L
  map_add' s t := powerSeries_ext_seriesCoeff fun k ↦ by simp [seriesCoeff_add]
  map_smul' r s := powerSeries_ext_seriesCoeff fun k ↦ by simp [seriesCoeff_smul]

private noncomputable def formalExpLinear {R M : Type*} [CommRing R] [Algebra ℝ R]
    [AddCommGroup M] [Module R M] (T : Module.End R M) : M →ₗ[R] PowerSeries M where
  toFun := formalExp T
  map_add' x y := powerSeries_ext_seriesCoeff fun k ↦ by simp [seriesCoeff_add]
  map_smul' r x := powerSeries_ext_seriesCoeff fun k ↦ by
    rw [RingHom.id_apply, seriesCoeff_smul, seriesCoeff_formalExp, seriesCoeff_formalExp,
      map_smul, smul_comm]

/-- `formalExpSeries T` packaged as an `R`-linear endomorphism of `PowerSeries M`. -/
noncomputable def formalExpSeriesLinear {R M : Type*} [CommRing R] [Algebra ℝ R]
    [AddCommGroup M] [Module R M] (T : Module.End R M) :
    PowerSeries M →ₗ[R] PowerSeries M where
  toFun := formalExpSeries T
  map_add' s t := powerSeries_ext_seriesCoeff fun n ↦ by
    rw [seriesCoeff_add, seriesCoeff_formalExpSeries, seriesCoeff_formalExpSeries,
      seriesCoeff_formalExpSeries, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ ↦ by rw [seriesCoeff_add, map_add, smul_add]
  map_smul' r s := powerSeries_ext_seriesCoeff fun n ↦ by
    rw [RingHom.id_apply, seriesCoeff_smul, seriesCoeff_formalExpSeries,
      seriesCoeff_formalExpSeries, Finset.smul_sum]
    exact Finset.sum_congr rfl fun p _ ↦ by rw [seriesCoeff_smul, map_smul, smul_comm]

@[simp]
theorem formalExpSeriesLinear_apply {R M : Type*} [CommRing R] [Algebra ℝ R]
    [AddCommGroup M] [Module R M] (T : Module.End R M) (s : PowerSeries M) :
    formalExpSeriesLinear T s = formalExpSeries T s := by rfl

/-- Tensor Cauchy product `PowerSeries M →ₗ[R] PowerSeries N →ₗ[R] PowerSeries (M ⊗[R] N)`. -/
noncomputable def cauchyTensorSeries {R M N : Type*} [CommRing R] [AddCommGroup M]
    [AddCommGroup N] [Module R M] [Module R N] :
    PowerSeries M →ₗ[R] PowerSeries N →ₗ[R] PowerSeries (M ⊗[R] N) where
  toFun s :=
    { toFun := fun t ↦ PowerSeries.mk fun k ↦
        ∑ q ∈ Finset.antidiagonal k, seriesCoeff q.1 s ⊗ₜ[R] seriesCoeff q.2 t
      map_add' := fun t₁ t₂ ↦ powerSeries_ext_seriesCoeff fun k ↦ by
        simp [seriesCoeff_add, TensorProduct.tmul_add, Finset.sum_add_distrib]
      map_smul' := fun r t ↦ powerSeries_ext_seriesCoeff fun k ↦ by
        simp [seriesCoeff_smul, TensorProduct.tmul_smul, Finset.smul_sum] }
  map_add' s₁ s₂ := LinearMap.ext fun t ↦ powerSeries_ext_seriesCoeff fun k ↦ by
    simp [seriesCoeff_add, TensorProduct.add_tmul, Finset.sum_add_distrib]
  map_smul' r s := LinearMap.ext fun t ↦ powerSeries_ext_seriesCoeff fun k ↦ by
    simp [seriesCoeff_smul, TensorProduct.smul_tmul', Finset.smul_sum]

@[simp]
theorem seriesCoeff_cauchyTensorSeries {R M N : Type*} [CommRing R] [AddCommGroup M]
    [AddCommGroup N] [Module R M] [Module R N]
    (s : PowerSeries M) (t : PowerSeries N) (k : ℕ) :
    seriesCoeff k (cauchyTensorSeries s t) =
      ∑ q ∈ Finset.antidiagonal k, seriesCoeff q.1 s ⊗ₜ[R] seriesCoeff q.2 t := by
  simp [cauchyTensorSeries]

theorem cauchyTensorSeries_constSeries_right {R M N : Type*} [CommRing R] [AddCommGroup M]
    [AddCommGroup N] [Module R M] [Module R N] (s : PowerSeries M) (y : N) :
    cauchyTensorSeries s (constSeries y) = mapSeries ((TensorProduct.mk R M N).flip y) s :=
  powerSeries_ext_seriesCoeff fun k ↦ by
    simp only [seriesCoeff_cauchyTensorSeries, seriesCoeff_constSeries, seriesCoeff_mapSeries,
      LinearMap.flip_apply, TensorProduct.mk_apply]
    rw [sum_antidiag_snd_zero k (fun u v ↦ seriesCoeff u s ⊗ₜ[R] (if v = 0 then y else 0))
      fun _ _ ↦ by simp]; simp

theorem cauchyTensorSeries_constSeries_left {R M N : Type*} [CommRing R] [AddCommGroup M]
    [AddCommGroup N] [Module R M] [Module R N] (x : M) (t : PowerSeries N) :
    cauchyTensorSeries (constSeries x) t = mapSeries (TensorProduct.mk R M N x) t :=
  powerSeries_ext_seriesCoeff fun k ↦ by
    simp only [seriesCoeff_cauchyTensorSeries, seriesCoeff_constSeries, seriesCoeff_mapSeries,
      TensorProduct.mk_apply]
    rw [sum_antidiag_fst_zero k (fun u v ↦ (if u = 0 then x else 0) ⊗ₜ[R] seriesCoeff v t)
      fun _ _ ↦ by simp]; simp

end SeriesHelpers

section TensorStarProduct

variable {d : ℕ} {𝒜 : Type*} [CommRing 𝒜] [Algebra ℝ 𝒜]

/-- Iterated coproduct step for tensor partial derivations on `TensorSmooth d 𝒜 (m + 1)`,
identifying `∂_{i, ⊗^{m+1}}` on `F ⊗ f` with `(∂_{i, ⊗^m} F) ⊗ f + F ⊗ (∂_i f)`. -/
theorem tensorPartialDeriv_succ {m : ℕ} (i : Fin d) (F : TensorSmooth d 𝒜 m)
    (f : SmoothFunAlg d 𝒜) :
    tensorPartialDeriv i (tensorSplitEquiv m 1 (F ⊗ₜ[𝒜] ofTensor1 f)) =
      tensorSplitEquiv m 1
        (tensorPartialDeriv i F ⊗ₜ[𝒜] ofTensor1 f + F ⊗ₜ[𝒜] ofTensor1 (partialDeriv i f)) := by
  rw [tensorPartialDeriv_split, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
    tensorPartialDeriv_ofTensor1]

/-! ### Tensor-Form Star Product (Definition 2.1, Remark 2.1, Eqs. 2.3–2.6) -/

/-- The tensor-form star product `(F ⋆_K G)_⊗` sending `F ∈ TensorSmooth d 𝒜 m` and
`G ∈ TensorSmooth d 𝒜 n` to `exp(ℏ 𝒦)(F ⊗ G)` in `PowerSeries (TensorSmooth d 𝒜 (m + n))`. -/
noncomputable def tensorStar {m n : ℕ} (K : Matrix (Fin d) (Fin d) 𝒜) :
    TensorSmooth d 𝒜 m →ₗ[𝒜] TensorSmooth d 𝒜 n →ₗ[𝒜]
      PowerSeries (TensorSmooth d 𝒜 (m + n)) :=
  (TensorProduct.mk 𝒜 (TensorSmooth d 𝒜 m) (TensorSmooth d 𝒜 n)).compr₂
    ((mapSeriesLinear (tensorSplitEquiv m n).toLinearMap).comp
      (formalExpLinear (bivectorOp (m := m) (n := n) K)))

@[simp]
theorem tensorStar_apply {m n : ℕ} (K : Matrix (Fin d) (Fin d) 𝒜)
    (F : TensorSmooth d 𝒜 m) (G : TensorSmooth d 𝒜 n) :
    tensorStar K F G =
      mapSeries (tensorSplitEquiv m n).toLinearMap
        (formalExp (bivectorOp (m := m) (n := n) K) (F ⊗ₜ[𝒜] G)) := by rfl

/-- Decomposition of `(F ⋆_K G)_⊗` as the formal exponential of `∑_{a, b} 𝒦_{a, b}`
acting on `tensorSplitEquiv m n (F ⊗ G)` (Eq. 2.4). -/
theorem tensorStar_eq_sum_pairBivectorOp {m n : ℕ} (K : Matrix (Fin d) (Fin d) 𝒜)
    (F : TensorSmooth d 𝒜 m) (G : TensorSmooth d 𝒜 n) :
    tensorStar K F G =
      formalExp
        (∑ a : Fin m, ∑ b : Fin n,
          pairBivectorOp K (finSumFinEquiv (.inl a)) (finSumFinEquiv (.inr b)))
        (tensorSplitEquiv m n (F ⊗ₜ[𝒜] G)) := by
  rw [tensorStar_apply]
  exact mapSeries_formalExp (tensorSplitEquiv m n).toLinearMap (bivectorOp (m := m) (n := n) K) _
    (LinearMap.ext (tensorSplitEquiv_bivectorOp K)) (F ⊗ₜ[𝒜] G)

/-- Bilinear extension of the tensor-form star product to formal power series in `ℏ` with
coefficients in `TensorSmooth d 𝒜 m` and `TensorSmooth d 𝒜 n`. -/
noncomputable def tensorStarSeries {m n : ℕ} (K : Matrix (Fin d) (Fin d) 𝒜) :
    PowerSeries (TensorSmooth d 𝒜 m) →ₗ[𝒜] PowerSeries (TensorSmooth d 𝒜 n) →ₗ[𝒜]
      PowerSeries (TensorSmooth d 𝒜 (m + n)) :=
  cauchyTensorSeries.compr₂
    ((mapSeriesLinear (tensorSplitEquiv m n).toLinearMap).comp
      (formalExpSeriesLinear (bivectorOp (m := m) (n := n) K)))

@[simp]
theorem tensorStarSeries_apply {m n : ℕ} (K : Matrix (Fin d) (Fin d) 𝒜)
    (S₁ : PowerSeries (TensorSmooth d 𝒜 m)) (S₂ : PowerSeries (TensorSmooth d 𝒜 n)) :
    tensorStarSeries K S₁ S₂ =
      mapSeries (tensorSplitEquiv m n).toLinearMap
        (formalExpSeries (bivectorOp (m := m) (n := n) K) (cauchyTensorSeries S₁ S₂)) := by rfl

theorem tensorStarSeries_constSeries {m n : ℕ} (K : Matrix (Fin d) (Fin d) 𝒜)
    (F : TensorSmooth d 𝒜 m) (G : TensorSmooth d 𝒜 n) :
    tensorStarSeries K (constSeries F) (constSeries G) = tensorStar K F G := by
  change mapSeries (tensorSplitEquiv m n).toLinearMap
    (formalExpSeries (bivectorOp (m := m) (n := n) K)
      (cauchyTensorSeries (constSeries F) (constSeries G))) = _
  rw [cauchyTensorSeries_constSeries_left, mapSeries_constSeries, TensorProduct.mk_apply,
    constSeries, formalExpSeries_const, tensorStar_apply]

theorem seriesCoeff_tensorStarSeries {m n : ℕ} (K : Matrix (Fin d) (Fin d) 𝒜)
    (S₁ : PowerSeries (TensorSmooth d 𝒜 m)) (S₂ : PowerSeries (TensorSmooth d 𝒜 n)) (k : ℕ) :
    seriesCoeff k (tensorStarSeries K S₁ S₂) =
      ∑ p ∈ Finset.antidiagonal k, ∑ q ∈ Finset.antidiagonal p.2,
        seriesCoeff p.1 (tensorStar K (seriesCoeff q.1 S₁) (seriesCoeff q.2 S₂)) := by
  change seriesCoeff k (mapSeries (tensorSplitEquiv m n).toLinearMap
    (formalExpSeries (bivectorOp (m := m) (n := n) K) (cauchyTensorSeries S₁ S₂))) = _
  rw [seriesCoeff_mapSeries, seriesCoeff_formalExpSeries, map_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hc : seriesCoeff p.2 (cauchyTensorSeries S₁ S₂) =
      ∑ q ∈ Finset.antidiagonal p.2, seriesCoeff q.1 S₁ ⊗ₜ[𝒜] seriesCoeff q.2 S₂ := by
    simp [cauchyTensorSeries]
  rw [hc, map_sum, Finset.smul_sum, map_sum]
  exact Finset.sum_congr rfl fun q _ ↦ by simp [tensorStar_apply]

/-! ### Associativity of the Tensor-Form Star Product (Eqs. 2.8–2.9) -/

/-- Canonical `𝒜`-linear reindexing isomorphism between `(m + n) + p` and `m + (n + p)` tensor
factors. -/
noncomputable def tensorAssocEquiv (m n p : ℕ) :
    TensorSmooth d 𝒜 ((m + n) + p) ≃ₗ[𝒜] TensorSmooth d 𝒜 (m + (n + p)) :=
  PiTensorProduct.reindex 𝒜 (fun _ ↦ SmoothFunAlg d 𝒜) (finCongr (Nat.add_assoc m n p))

@[simp]
theorem tensorAssocEquiv_tprod {m n p : ℕ} (f : Fin ((m + n) + p) → SmoothFunAlg d 𝒜) :
    tensorAssocEquiv m n p (⨂ₜ[𝒜] k, f k) =
      ⨂ₜ[𝒜] k, f ((finCongr (Nat.add_assoc m n p)).symm k) := by simp [tensorAssocEquiv]

private lemma reindex_pairBivectorOp {M N : ℕ} (e : Fin M ≃ Fin N)
    (K : Matrix (Fin d) (Fin d) 𝒜) (u v : Fin M) (T : TensorSmooth d 𝒜 M) :
    PiTensorProduct.reindex 𝒜 (fun _ ↦ SmoothFunAlg d 𝒜) e (pairBivectorOp K u v T) =
      pairBivectorOp K (e u) (e v)
        (PiTensorProduct.reindex 𝒜 (fun _ ↦ SmoothFunAlg d 𝒜) e T) := by
  have hs (w : Fin M) (i : Fin d) (X : TensorSmooth d 𝒜 M) :
      PiTensorProduct.reindex 𝒜 (fun _ ↦ SmoothFunAlg d 𝒜) e (slotPartialDeriv w i X) =
        slotPartialDeriv (e w) i (PiTensorProduct.reindex 𝒜 (fun _ ↦ SmoothFunAlg d 𝒜) e X) := by
    induction X using PiTensorProduct.induction_on with
    | smul_tprod r f =>
      simp only [map_smul, PiTensorProduct.reindex_tprod, slotPartialDeriv_tprod]
      congr 2; funext k
      by_cases hk : e.symm k = w
      · simp [(Equiv.symm_apply_eq e).mp hk]
      · simp [hk, show k ≠ e w from fun h ↦ hk ((Equiv.symm_apply_eq e).mpr h)]
    | add x y hx hy => simp [hx, hy]
  simp only [pairBivectorOp_def, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    map_sum, map_smul, hs]

theorem split_inl_pairBivectorOp {m n : ℕ} (K : Matrix (Fin d) (Fin d) 𝒜)
    (u v : Fin m) (F : TensorSmooth d 𝒜 m) (G : TensorSmooth d 𝒜 n) :
    tensorSplitEquiv m n ((pairBivectorOp K u v F) ⊗ₜ[𝒜] G) =
      pairBivectorOp K (finSumFinEquiv (.inl u)) (finSumFinEquiv (.inl v))
        (tensorSplitEquiv m n (F ⊗ₜ[𝒜] G)) := by
  simp only [pairBivectorOp_def, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    TensorProduct.sum_tmul, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← TensorProduct.smul_tmul', map_smul, slotPartialDeriv_inl_tensorSplitEquiv,
    LinearMap.rTensor_tmul, slotPartialDeriv_inl_tensorSplitEquiv, LinearMap.rTensor_tmul]

private lemma split_inr_pairBivectorOp {m n : ℕ} (K : Matrix (Fin d) (Fin d) 𝒜)
    (u v : Fin n) (F : TensorSmooth d 𝒜 m) (G : TensorSmooth d 𝒜 n) :
    tensorSplitEquiv m n (F ⊗ₜ[𝒜] (pairBivectorOp K u v G)) =
      pairBivectorOp K (finSumFinEquiv (.inr u)) (finSumFinEquiv (.inr v))
        (tensorSplitEquiv m n (F ⊗ₜ[𝒜] G)) := by
  simp only [pairBivectorOp_def, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    TensorProduct.tmul_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [TensorProduct.tmul_smul, map_smul, slotPartialDeriv_inr_tensorSplitEquiv,
    LinearMap.lTensor_tmul, slotPartialDeriv_inr_tensorSplitEquiv, LinearMap.lTensor_tmul]

/-- Triple-tensor bivector operator `𝒦_{x, y}` on `TensorSmooth d 𝒜 (m + (n + p))`. -/
noncomputable def tripleBivectorXY {m n p : ℕ} (K : Matrix (Fin d) (Fin d) 𝒜) :
    Module.End 𝒜 (TensorSmooth d 𝒜 (m + (n + p))) :=
  ∑ a : Fin m, ∑ b : Fin n,
    pairBivectorOp K (finSumFinEquiv (.inl a)) (finSumFinEquiv (.inr (finSumFinEquiv (.inl b))))

/-- Triple-tensor bivector operator `𝒦_{x, z}` on `TensorSmooth d 𝒜 (m + (n + p))`. -/
noncomputable def tripleBivectorXZ {m n p : ℕ} (K : Matrix (Fin d) (Fin d) 𝒜) :
    Module.End 𝒜 (TensorSmooth d 𝒜 (m + (n + p))) :=
  ∑ a : Fin m, ∑ c : Fin p,
    pairBivectorOp K (finSumFinEquiv (.inl a)) (finSumFinEquiv (.inr (finSumFinEquiv (.inr c))))

/-- Triple-tensor bivector operator `𝒦_{y, z}` on `TensorSmooth d 𝒜 (m + (n + p))`. -/
noncomputable def tripleBivectorYZ {m n p : ℕ} (K : Matrix (Fin d) (Fin d) 𝒜) :
    Module.End 𝒜 (TensorSmooth d 𝒜 (m + (n + p))) :=
  ∑ b : Fin n, ∑ c : Fin p,
    pairBivectorOp K (finSumFinEquiv (.inr (finSumFinEquiv (.inl b))))
      (finSumFinEquiv (.inr (finSumFinEquiv (.inr c))))

private lemma commute_sum_pairBivector {M : ℕ} (K : Matrix (Fin d) (Fin d) 𝒜)
    {ι₁ ι₂ κ₁ κ₂ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype κ₁] [Fintype κ₂]
    (u₁ : ι₁ → Fin M) (v₁ : ι₂ → Fin M) (u₂ : κ₁ → Fin M) (v₂ : κ₂ → Fin M) :
    Commute (∑ a, ∑ b, pairBivectorOp K (u₁ a) (v₁ b))
      (∑ c, ∑ e, pairBivectorOp K (u₂ c) (v₂ e)) :=
  Commute.sum_left _ _ _ fun _ _ ↦ Commute.sum_left _ _ _ fun _ _ ↦
    Commute.sum_right _ _ _ fun _ _ ↦ Commute.sum_right _ _ _ fun _ _ ↦
      commute_pairBivectorOp K K _ _ _ _

private lemma finAssoc_inl_inl (m n p : ℕ) (a : Fin m) :
    finCongr (Nat.add_assoc m n p) (finSumFinEquiv (.inl (finSumFinEquiv (.inl a)))) =
      finSumFinEquiv (.inl a) := by ext; simp [finSumFinEquiv]

private lemma finAssoc_inl_inr (m n p : ℕ) (b : Fin n) :
    finCongr (Nat.add_assoc m n p) (finSumFinEquiv (.inl (finSumFinEquiv (.inr b)))) =
      finSumFinEquiv (.inr (finSumFinEquiv (.inl b))) := by ext; simp [finSumFinEquiv]

private lemma finAssoc_inr (m n p : ℕ) (c : Fin p) :
    finCongr (Nat.add_assoc m n p) (finSumFinEquiv (.inr c)) =
      finSumFinEquiv (.inr (finSumFinEquiv (.inr c))) := by
  ext; simp [finSumFinEquiv, Nat.add_assoc]

private lemma tensorAssocEquiv_split {m n p : ℕ} (F : TensorSmooth d 𝒜 m)
    (G : TensorSmooth d 𝒜 n) (H : TensorSmooth d 𝒜 p) :
    tensorAssocEquiv m n p
        (tensorSplitEquiv (m + n) p (tensorSplitEquiv m n (F ⊗ₜ[𝒜] G) ⊗ₜ[𝒜] H)) =
      tensorSplitEquiv m (n + p) (F ⊗ₜ[𝒜] tensorSplitEquiv n p (G ⊗ₜ[𝒜] H)) := by
  induction F using PiTensorProduct.induction_on with
  | add u v hu hv => simp only [TensorProduct.add_tmul, map_add, hu, hv]
  | smul_tprod r f => induction G using PiTensorProduct.induction_on with
    | add u v hu hv => simp only [TensorProduct.tmul_add, TensorProduct.add_tmul, map_add, hu, hv]
    | smul_tprod s g => induction H using PiTensorProduct.induction_on with
      | add u v hu hv => simp only [TensorProduct.tmul_add, map_add, hu, hv]
      | smul_tprod t h =>
        simp only [← TensorProduct.smul_tmul', TensorProduct.tmul_smul, map_smul,
          tensorSplitEquiv_tmul_tprod, tensorAssocEquiv_tprod]
        congr 4; funext k
        rcases hk : finSumFinEquiv.symm k with a | bc
        · rw [(Equiv.symm_apply_eq _).mp hk]
          rw [(Equiv.symm_apply_eq _).mpr (finAssoc_inl_inl m n p a).symm]; simp
        · rcases hbc : finSumFinEquiv.symm bc with b | c
          · rw [(Equiv.symm_apply_eq _).mp hk, (Equiv.symm_apply_eq _).mp hbc,
              (Equiv.symm_apply_eq _).mpr (finAssoc_inl_inr m n p b).symm]; simp
          · rw [(Equiv.symm_apply_eq _).mp hk, (Equiv.symm_apply_eq _).mp hbc,
              (Equiv.symm_apply_eq _).mpr (finAssoc_inr m n p c).symm]; simp

/-- Left-associated triple tensor star product equals `exp(ℏ(𝒦_{xy} + 𝒦_{xz} + 𝒦_{yz}))`
acting on `F ⊗ G ⊗ H` (Eq. 2.6). -/
theorem tensorStar_assoc_left_eq_triple {m n p : ℕ} (K : Matrix (Fin d) (Fin d) 𝒜)
    (F : TensorSmooth d 𝒜 m) (G : TensorSmooth d 𝒜 n) (H : TensorSmooth d 𝒜 p) :
    mapSeries (tensorAssocEquiv m n p).toLinearMap
        (tensorStarSeries K (tensorStar K F G) (constSeries H)) =
      formalExp (tripleBivectorXY K + tripleBivectorXZ K + tripleBivectorYZ K)
        (tensorSplitEquiv m (n + p) (F ⊗ₜ[𝒜] tensorSplitEquiv n p (G ⊗ₜ[𝒜] H))) := by
  change mapSeries (tensorAssocEquiv m n p).toLinearMap
    (mapSeries (tensorSplitEquiv (m + n) p).toLinearMap
      (formalExpSeries (bivectorOp (m := m + n) (n := p) K)
        (cauchyTensorSeries (tensorStar K F G) (constSeries H)))) = _
  rw [cauchyTensorSeries_constSeries_right,
    mapSeries_formalExpSeries (tensorSplitEquiv (m + n) p).toLinearMap
      (bivectorOp (m := m + n) (n := p) K) _ (LinearMap.ext (tensorSplitEquiv_bivectorOp K))]
  have hsum_op : (tensorAssocEquiv m n p).toLinearMap.comp
      (∑ u : Fin (m + n), ∑ c : Fin p,
        pairBivectorOp K (finSumFinEquiv (.inl u)) (finSumFinEquiv (.inr c))) =
      (tripleBivectorXZ (m := m) (n := n) (p := p) K + tripleBivectorYZ K).comp
        (tensorAssocEquiv m n p).toLinearMap := by
    apply LinearMap.ext; intro T
    simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.add_apply,
      ← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type, tripleBivectorXZ, tripleBivectorYZ,
      map_add, map_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ ?_ <;>
      exact Finset.sum_congr rfl fun _ _ ↦ by
        simp only [LinearEquiv.coe_coe, tensorAssocEquiv, reindex_pairBivectorOp,
          finAssoc_inl_inl, finAssoc_inl_inr, finAssoc_inr]
  rw [mapSeries_formalExpSeries (tensorAssocEquiv m n p).toLinearMap _ _ hsum_op,
    tensorStar_eq_sum_pairBivectorOp, mapSeries_comp, mapSeries_comp]
  let L_H : TensorSmooth d 𝒜 (m + n) →ₗ[𝒜] TensorSmooth d 𝒜 (m + (n + p)) :=
    (tensorAssocEquiv m n p).toLinearMap.comp
      ((tensorSplitEquiv (m + n) p).toLinearMap.comp ((TensorProduct.mk 𝒜 _ _).flip H))
  have hLH : L_H.comp (∑ a : Fin m, ∑ b : Fin n,
      pairBivectorOp K (finSumFinEquiv (.inl a)) (finSumFinEquiv (.inr b))) =
      (tripleBivectorXY (m := m) (n := n) (p := p) K).comp L_H := by
    apply LinearMap.ext; intro X
    simp only [L_H, LinearMap.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply,
      LinearMap.sum_apply, map_sum, tripleBivectorXY]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by
      simp only [split_inl_pairBivectorOp, LinearEquiv.coe_coe, tensorAssocEquiv,
        reindex_pairBivectorOp, finAssoc_inl_inl, finAssoc_inl_inr]
  change formalExpSeries (tripleBivectorXZ K + tripleBivectorYZ K)
      (mapSeries L_H (formalExp _ _)) = _
  have hcomm : Commute (tripleBivectorXZ (m := m) (n := n) (p := p) K + tripleBivectorYZ K)
      (tripleBivectorXY K) := by
    dsimp only [tripleBivectorXY, tripleBivectorXZ, tripleBivectorYZ]
    exact (commute_sum_pairBivector K _ _ _ _).add_left (commute_sum_pairBivector K _ _ _ _)
  rw [mapSeries_formalExp L_H _ (tripleBivectorXY K) hLH, formalExpSeries_formalExp hcomm,
    show tripleBivectorXZ K + tripleBivectorYZ K + tripleBivectorXY K =
      tripleBivectorXY K + tripleBivectorXZ K + tripleBivectorYZ (m := m) (n := n) (p := p) K
      by abel]
  exact congrArg _ (tensorAssocEquiv_split F G H)

/-- Right-associated triple tensor star product equals `exp(ℏ(𝒦_{xy} + 𝒦_{xz} + 𝒦_{yz}))`
acting on `F ⊗ G ⊗ H` (Eq. 2.6). -/
theorem tensorStar_assoc_right_eq_triple {m n p : ℕ} (K : Matrix (Fin d) (Fin d) 𝒜)
    (F : TensorSmooth d 𝒜 m) (G : TensorSmooth d 𝒜 n) (H : TensorSmooth d 𝒜 p) :
    tensorStarSeries K (constSeries F) (tensorStar K G H) =
      formalExp (tripleBivectorXY K + tripleBivectorXZ K + tripleBivectorYZ K)
        (tensorSplitEquiv m (n + p) (F ⊗ₜ[𝒜] tensorSplitEquiv n p (G ⊗ₜ[𝒜] H))) := by
  change mapSeries (tensorSplitEquiv m (n + p)).toLinearMap
    (formalExpSeries (bivectorOp (m := m) (n := n + p) K)
      (cauchyTensorSeries (constSeries F) (tensorStar K G H))) = _
  rw [cauchyTensorSeries_constSeries_left,
    mapSeries_formalExpSeries (tensorSplitEquiv m (n + p)).toLinearMap
      (bivectorOp (m := m) (n := n + p) K) _ (LinearMap.ext (tensorSplitEquiv_bivectorOp K))]
  have hsum_op : (∑ a : Fin m, ∑ v : Fin (n + p),
      pairBivectorOp K (finSumFinEquiv (.inl a)) (finSumFinEquiv (.inr v))) =
      tripleBivectorXY (m := m) (n := n) (p := p) K + tripleBivectorXZ K := by
    apply LinearMap.ext; intro T
    simp only [tripleBivectorXY, tripleBivectorXZ, LinearMap.add_apply, LinearMap.sum_apply,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    change (∑ x : Fin (n + p), pairBivectorOp K _ _ T) =
      (∑ b : Fin n, pairBivectorOp K _ _ T) + ∑ c : Fin p, pairBivectorOp K _ _ T
    rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
  let R_F : TensorSmooth d 𝒜 (n + p) →ₗ[𝒜] TensorSmooth d 𝒜 (m + (n + p)) :=
    (tensorSplitEquiv m (n + p)).toLinearMap.comp (TensorProduct.mk 𝒜 _ _ F)
  have hRF : R_F.comp (∑ b : Fin n, ∑ c : Fin p,
      pairBivectorOp K (finSumFinEquiv (.inl b)) (finSumFinEquiv (.inr c))) =
      (tripleBivectorYZ (m := m) (n := n) (p := p) K).comp R_F := by
    apply LinearMap.ext; intro Y
    simp only [R_F, LinearMap.comp_apply, TensorProduct.mk_apply, LinearMap.sum_apply,
      map_sum, tripleBivectorYZ]
    exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦ by
      simpa only [LinearEquiv.coe_coe] using split_inr_pairBivectorOp K
        (finSumFinEquiv (.inl b)) (finSumFinEquiv (.inr c)) F Y
  have hcomm : Commute (tripleBivectorXY (m := m) (n := n) (p := p) K + tripleBivectorXZ K)
      (tripleBivectorYZ K) := by
    dsimp only [tripleBivectorXY, tripleBivectorXZ, tripleBivectorYZ]
    exact (commute_sum_pairBivector K _ _ _ _).add_left (commute_sum_pairBivector K _ _ _ _)
  rw [hsum_op, tensorStar_eq_sum_pairBivectorOp, mapSeries_comp,
    mapSeries_formalExp R_F _ (tripleBivectorYZ K) hRF, formalExpSeries_formalExp hcomm]
  rfl

/-- Associativity of the tensor-form star product up to `tensorAssocEquiv` (Eq. 2.5). -/
theorem tensorStar_assoc {m n p : ℕ} (K : Matrix (Fin d) (Fin d) 𝒜)
    (F : TensorSmooth d 𝒜 m) (G : TensorSmooth d 𝒜 n) (H : TensorSmooth d 𝒜 p) :
    mapSeries (tensorAssocEquiv m n p).toLinearMap
        (tensorStarSeries K (tensorStar K F G) (constSeries H)) =
      tensorStarSeries K (constSeries F) (tensorStar K G H) := by
  rw [tensorStar_assoc_left_eq_triple, tensorStar_assoc_right_eq_triple]

/-! ### Ordinary Star Product and Normalized Star-Product Cochains (Definitions 2.2–2.3) -/

/-- The `k`-th bidifferential star-product cochain on `SmoothFunAlg d 𝒜` determined by `K`. -/
noncomputable def starCoeffs (K : Matrix (Fin d) (Fin d) 𝒜) (k : ℕ) :
    SmoothFunAlg d 𝒜 →ₗ[𝒜] SmoothFunAlg d 𝒜 →ₗ[𝒜] SmoothFunAlg d 𝒜 :=
  algebraMap ℝ 𝒜 ((k.factorial : ℝ)⁻¹) •
    ((TensorProduct.mk 𝒜 (TensorSmooth d 𝒜 1) (TensorSmooth d 𝒜 1)
      |>.compl₁₂ ofTensor1.toLinearMap ofTensor1.toLinearMap).compr₂
      ((tensorMul.comp (tensorSplitEquiv 1 1).toLinearMap).comp
        ((bivectorOp (m := 1) (n := 1) K) ^ k)))

@[simp]
theorem starCoeffs_apply (K : Matrix (Fin d) (Fin d) 𝒜) (k : ℕ) (f g : SmoothFunAlg d 𝒜) :
    starCoeffs K k f g =
      algebraMap ℝ 𝒜 ((k.factorial : ℝ)⁻¹) •
        tensorMul (tensorSplitEquiv 1 1
          (((bivectorOp (m := 1) (n := 1) K) ^ k) (ofTensor1 f ⊗ₜ[𝒜] ofTensor1 g))) := by rfl

/-- The ordinary star product `f ⋆_K g` in `PowerSeries (SmoothFunAlg d 𝒜)`. -/
noncomputable def ordinaryStar (K : Matrix (Fin d) (Fin d) 𝒜) :
    SmoothFunAlg d 𝒜 →ₗ[𝒜] SmoothFunAlg d 𝒜 →ₗ[𝒜] PowerSeries (SmoothFunAlg d 𝒜) :=
  ((tensorStar (m := 1) (n := 1) K).compl₁₂ ofTensor1.toLinearMap ofTensor1.toLinearMap).compr₂
    (mapSeriesLinear tensorMul)

@[simp]
theorem ordinaryStar_apply (K : Matrix (Fin d) (Fin d) 𝒜) (f g : SmoothFunAlg d 𝒜) :
    ordinaryStar K f g =
      mapSeries tensorMul (tensorStar K (ofTensor1 f) (ofTensor1 g)) := by rfl

theorem seriesCoeff_ordinaryStar (K : Matrix (Fin d) (Fin d) 𝒜) (f g : SmoothFunAlg d 𝒜)
    (k : ℕ) : seriesCoeff k (ordinaryStar K f g) = starCoeffs K k f g := by
  rw [ordinaryStar_apply, tensorStar_apply, seriesCoeff_mapSeries, seriesCoeff_mapSeries,
    seriesCoeff_formalExp, map_smul, map_smul, starCoeffs_apply]; rfl

/-- Pointwise multiplication intertwines `tensorStar K` with `ordinaryStar K` (Def. 2.2). -/
theorem ordinaryStar_tensorMul {m n : ℕ} (K : Matrix (Fin d) (Fin d) 𝒜)
    (F : TensorSmooth d 𝒜 m) (G : TensorSmooth d 𝒜 n) :
    ordinaryStar K (tensorMul F) (tensorMul G) = mapSeries tensorMul (tensorStar K F G) := by
  let M_mn : TensorSmooth d 𝒜 m ⊗[𝒜] TensorSmooth d 𝒜 n →ₗ[𝒜]
      TensorSmooth d 𝒜 1 ⊗[𝒜] TensorSmooth d 𝒜 1 :=
    TensorProduct.map (ofTensor1.toLinearMap.comp tensorMul)
      (ofTensor1.toLinearMap.comp tensorMul)
  have hbiv : M_mn.comp (bivectorOp (m := m) (n := n) K) =
      (bivectorOp (m := 1) (n := 1) K).comp M_mn := by
    apply TensorProduct.ext'; intro X Y
    simp only [LinearMap.comp_apply, M_mn, TensorProduct.map_tmul, bivectorOp_tmul, map_sum,
      map_smul, LinearEquiv.coe_coe, tensorMul_tensorPartialDeriv, tensorPartialDeriv_ofTensor1]
  have hmul : (tensorMul.comp (tensorSplitEquiv 1 1).toLinearMap).comp M_mn =
      tensorMul.comp (tensorSplitEquiv m n).toLinearMap := by
    apply TensorProduct.ext'; intro X Y
    simp only [LinearMap.comp_apply, M_mn, TensorProduct.map_tmul, LinearEquiv.coe_coe,
      tensorMul_tensorSplitEquiv, tensorMul_ofTensor1]
  rw [ordinaryStar_apply, tensorStar_apply, tensorStar_apply, mapSeries_comp, mapSeries_comp]
  change mapSeries _ (formalExp _ (M_mn (F ⊗ₜ[𝒜] G))) = _
  rw [← mapSeries_formalExp M_mn _ _ hbiv, mapSeries_comp, hmul]

theorem seriesCoeff_mapSeries_tensorStarSeries_left {m p : ℕ}
    (K : Matrix (Fin d) (Fin d) 𝒜) (S₁ : PowerSeries (TensorSmooth d 𝒜 m))
    (H : TensorSmooth d 𝒜 p) (k : ℕ) :
    seriesCoeff k (mapSeries tensorMul (tensorStarSeries K S₁ (constSeries H))) =
      ∑ p ∈ Finset.antidiagonal k,
        seriesCoeff p.1 (ordinaryStar K (tensorMul (seriesCoeff p.2 S₁)) (tensorMul H)) := by
  rw [seriesCoeff_mapSeries, seriesCoeff_tensorStarSeries, map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [map_sum, sum_antidiag_snd_zero a.2 (fun u v ↦ tensorMul (seriesCoeff a.1 (tensorStar K
    (seriesCoeff u S₁) (seriesCoeff v (constSeries H))))) fun _ _ ↦ by simp,
    seriesCoeff_constSeries, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
    ← seriesCoeff_mapSeries, ← ordinaryStar_tensorMul]

private lemma seriesCoeff_mapSeries_tensorStarSeries_right {m np : ℕ}
    (K : Matrix (Fin d) (Fin d) 𝒜) (F : TensorSmooth d 𝒜 m)
    (S₂ : PowerSeries (TensorSmooth d 𝒜 np)) (k : ℕ) :
    seriesCoeff k (mapSeries tensorMul (tensorStarSeries K (constSeries F) S₂)) =
      ∑ p ∈ Finset.antidiagonal k,
        seriesCoeff p.1 (ordinaryStar K (tensorMul F) (tensorMul (seriesCoeff p.2 S₂))) := by
  rw [seriesCoeff_mapSeries, seriesCoeff_tensorStarSeries, map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [map_sum, sum_antidiag_fst_zero a.2 (fun u v ↦ tensorMul (seriesCoeff a.1 (tensorStar K
    (seriesCoeff u (constSeries F)) (seriesCoeff v S₂)))) fun u v ↦ by
      have hz : seriesCoeff (u + 1) (constSeries F) = 0 := by simp
      have ht : tensorStar K (0 : TensorSmooth d 𝒜 m) (seriesCoeff v S₂) = 0 := by
        rw [(tensorStar K).map_zero, LinearMap.zero_apply]
      rw [hz, ht, show seriesCoeff a.1 (0 : PowerSeries (TensorSmooth d 𝒜 (m + np))) = 0 from by
        rw [seriesCoeff_def]; rfl, map_zero],
    seriesCoeff_constSeries, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
    ← seriesCoeff_mapSeries, ← ordinaryStar_tensorMul]

/-- `starCoeffs K` satisfies `LinearMap.IsStarProductCoeffs`, making
`FormalStarSeries (starCoeffs K)` a unital associative `𝒜`-algebra. -/
theorem isStarProductCoeffs_starCoeffs (K : Matrix (Fin d) (Fin d) 𝒜) :
    LinearMap.IsStarProductCoeffs (starCoeffs K) := by
  rw [LinearMap.isStarProductCoeffs_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply LinearMap.ext; intro f; apply LinearMap.ext; intro g
    rw [starCoeffs_apply, pow_zero, one_apply_eq_self, Nat.factorial_zero, Nat.cast_one, inv_one,
      map_one, one_smul, tensorMul_tensorSplitEquiv, tensorMul_ofTensor1, tensorMul_ofTensor1,
      LinearMap.mul_apply']
  · intro m a
    rw [starCoeffs_apply, pow_succ, mul_apply_eq_comp, bivectorOp_tmul]
    simp [-ofTensor1_apply, tensorPartialDeriv_ofTensor1]
  · intro m a
    rw [starCoeffs_apply, pow_succ, mul_apply_eq_comp, bivectorOp_tmul]
    simp [-ofTensor1_apply, tensorPartialDeriv_ofTensor1]
  · intro n f g h
    have hassoc := congrArg (fun s ↦ seriesCoeff n (mapSeries tensorMul s))
      (tensorStar_assoc K (ofTensor1 f) (ofTensor1 g) (ofTensor1 h))
    have hLmul : tensorMul.comp (tensorAssocEquiv 1 1 1).toLinearMap =
        tensorMul (d := d) (𝒜 := 𝒜) (m := (1 + 1) + 1) := by
      apply PiTensorProduct.ext; refine MultilinearMap.ext fun u ↦ ?_
      simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
        tensorAssocEquiv_tprod, tensorMul_tprod]
      exact Equiv.prod_comp (finCongr (Nat.add_assoc 1 1 1)).symm u
    rw [mapSeries_comp, hLmul, seriesCoeff_mapSeries_tensorStarSeries_left,
      seriesCoeff_mapSeries_tensorStarSeries_right] at hassoc
    have hL : (∑ p ∈ Finset.antidiagonal n,
        seriesCoeff p.1 (ordinaryStar K (tensorMul (seriesCoeff p.2
          (tensorStar K (ofTensor1 f) (ofTensor1 g)))) (tensorMul (ofTensor1 h)))) =
        ∑ i ∈ Finset.antidiagonal n, starCoeffs K i.1 (starCoeffs K i.2 f g) h :=
      Finset.sum_congr rfl fun p _ ↦ by
        rw [tensorMul_ofTensor1, seriesCoeff_ordinaryStar, ← seriesCoeff_mapSeries,
          ← ordinaryStar_apply, seriesCoeff_ordinaryStar]
    have hR : (∑ p ∈ Finset.antidiagonal n,
        seriesCoeff p.1 (ordinaryStar K (tensorMul (ofTensor1 f))
          (tensorMul (seriesCoeff p.2 (tensorStar K (ofTensor1 g) (ofTensor1 h)))))) =
        ∑ i ∈ Finset.antidiagonal n, starCoeffs K i.1 f (starCoeffs K i.2 g h) :=
      Finset.sum_congr rfl fun p _ ↦ by
        rw [tensorMul_ofTensor1, seriesCoeff_ordinaryStar, ← seriesCoeff_mapSeries,
          ← ordinaryStar_apply, seriesCoeff_ordinaryStar]
    rwa [hL, hR] at hassoc

/-- `Fact` instance for `LinearMap.IsStarProductCoeffs (starCoeffs K)`. -/
noncomputable scoped instance instFactIsStarProductCoeffsStarCoeffs
    (K : Matrix (Fin d) (Fin d) 𝒜) : Fact (LinearMap.IsStarProductCoeffs (starCoeffs K)) :=
  ⟨isStarProductCoeffs_starCoeffs K⟩

/-- Zeroth-order star-product cochain equals pointwise multiplication (`main.tex`, line 553). -/
theorem starCoeffs_zero_apply (K : Matrix (Fin d) (Fin d) 𝒜) (f g : SmoothFunAlg d 𝒜) :
    starCoeffs K 0 f g = f * g :=
  (isStarProductCoeffs_starCoeffs K).coeff_zero_apply f g

/-- First-order star-product cochain `∑_{i,j} K_{ij} ∂_i f · ∂_j g` (`main.tex`, lines 554–556). -/
theorem starCoeffs_one_apply (K : Matrix (Fin d) (Fin d) 𝒜) (f g : SmoothFunAlg d 𝒜) :
    starCoeffs K 1 f g =
      ∑ i : Fin d, ∑ j : Fin d, K i j • (partialDeriv i f * partialDeriv j g) := by
  rw [starCoeffs_apply, Nat.factorial_one, Nat.cast_one, inv_one, map_one, one_smul, pow_one,
    bivectorOp_tmul, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [map_sum, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [map_smul, map_smul, tensorMul_tensorSplitEquiv, tensorPartialDeriv_ofTensor1,
      tensorPartialDeriv_ofTensor1, tensorMul_ofTensor1, tensorMul_ofTensor1]

/-- Second-order star-product cochain `(1/2) ∑ K_{i₁j₁} K_{i₂j₂} ∂_{i₁}∂_{i₂}f · ∂_{j₁}∂_{j₂}g`
(`main.tex`, lines 557–561). -/
theorem starCoeffs_two_apply (K : Matrix (Fin d) (Fin d) 𝒜) (f g : SmoothFunAlg d 𝒜) :
    starCoeffs K 2 f g =
      algebraMap ℝ 𝒜 ((2 : ℝ)⁻¹) •
        ∑ i₁ : Fin d, ∑ j₁ : Fin d, ∑ i₂ : Fin d, ∑ j₂ : Fin d,
          (K i₁ j₁ * K i₂ j₂) •
            (partialDeriv i₁ (partialDeriv i₂ f) * partialDeriv j₁ (partialDeriv j₂ g)) := by
  rw [starCoeffs_apply, Nat.factorial_two, Nat.cast_ofNat, pow_two, mul_apply_eq_comp,
    bivectorOp_tmul]
  congr 1
  have h1 (i₁ j₁ : Fin d) :
      bivectorOp (m := 1) (n := 1) K
          (K i₁ j₁ • (tensorPartialDeriv i₁ (ofTensor1 f) ⊗ₜ[𝒜]
            tensorPartialDeriv j₁ (ofTensor1 g))) =
        ∑ i₂ : Fin d, ∑ j₂ : Fin d, (K i₁ j₁ * K i₂ j₂) •
          (ofTensor1 (partialDeriv i₁ (partialDeriv i₂ f)) ⊗ₜ[𝒜]
            ofTensor1 (partialDeriv j₁ (partialDeriv j₂ g))) := by
    rw [map_smul, tensorPartialDeriv_ofTensor1, tensorPartialDeriv_ofTensor1, bivectorOp_tmul,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun j₂ _ ↦ by
      rw [smul_smul, tensorPartialDeriv_ofTensor1, tensorPartialDeriv_ofTensor1,
        partialDeriv_comm i₁ i₂, partialDeriv_comm j₁ j₂]
  simp only [map_sum, map_smul, h1, tensorMul_tensorSplitEquiv, tensorMul_ofTensor1]

/-- Multiplication of constant series in `FormalStarSeries (starCoeffs K)` matches
`ordinaryStar K f g`. -/
theorem ordinaryStar_eq_toPowerSeries_constLinear_mul (K : Matrix (Fin d) (Fin d) 𝒜)
    (f g : SmoothFunAlg d 𝒜) :
    ordinaryStar K f g =
      (FormalStarSeries.constLinear (starCoeffs K) f *
        FormalStarSeries.constLinear (starCoeffs K) g).toPowerSeries := by
  apply powerSeries_ext_seriesCoeff; intro n
  rw [seriesCoeff_ordinaryStar, seriesCoeff_eq_coeff, ← FormalStarSeries.coeff_def,
    FormalStarSeries.coeff_mul]
  symm
  rw [sum_antidiag_snd_zero n (fun a b ↦ ∑ j ∈ Finset.antidiagonal b,
    starCoeffs K a ((FormalStarSeries.constLinear (starCoeffs K) f).coeff j.1)
      ((FormalStarSeries.constLinear (starCoeffs K) g).coeff j.2)) fun a b ↦
    Finset.sum_eq_zero fun ⟨u, v⟩ huv ↦ by
      rw [Finset.mem_antidiagonal] at huv
      rcases u with _ | u <;> rcases v with _ | v
      · omega
      · rw [FormalStarSeries.coeff_succ_constLinear, map_zero]
      · rw [FormalStarSeries.coeff_succ_constLinear, map_zero, LinearMap.zero_apply]
      · rw [FormalStarSeries.coeff_succ_constLinear, map_zero, LinearMap.zero_apply]]
  simp

/-- Multiplication in `FormalStarSeries (starCoeffs K)` of `tensorMul F` and `tensorMul G` agrees
with `mapSeries tensorMul (tensorStar K F G)` (Definition 2.2, Eqs. (2.7)–(2.8)). -/
theorem ordinaryStar_tensorMul_formalStar {m n : ℕ} (K : Matrix (Fin d) (Fin d) 𝒜)
    (F : TensorSmooth d 𝒜 m) (G : TensorSmooth d 𝒜 n) :
    (FormalStarSeries.constLinear (starCoeffs K) (tensorMul F) *
        FormalStarSeries.constLinear (starCoeffs K) (tensorMul G)).toPowerSeries =
      mapSeries tensorMul (tensorStar K F G) := by
  rw [← ordinaryStar_eq_toPowerSeries_constLinear_mul, ordinaryStar_tensorMul]

/-- Diagonal restriction `(f(x) ⋆_K g(y))|_{x = y}` recovers evaluation of `ordinaryStar K f g`
(Definition 2.3, Eq. (2.9)). -/
theorem evalAt_ordinaryStar (K : Matrix (Fin d) (Fin d) 𝒜) (f g : SmoothFunAlg d 𝒜)
    (x : EuclideanSpace ℝ (Fin d)) :
    mapSeries (evalAt x).toLinearMap (ordinaryStar K f g) =
      mapSeries (evalAt x).toLinearMap
        (mapSeries tensorMul (tensorStar K (ofTensor1 f) (ofTensor1 g))) := by
  rw [ordinaryStar_apply]

/-- Parameter-dependent specialization (Remark 2.2) with `𝒜 := SmoothFun k`. -/
noncomputable def paramStarCoeffs (k : ℕ) (K : Matrix (Fin d) (Fin d) (SmoothFun k)) :
    ℕ → SmoothFunAlg d (SmoothFun k) →ₗ[SmoothFun k] SmoothFunAlg d (SmoothFun k) →ₗ[SmoothFun k]
      SmoothFunAlg d (SmoothFun k) :=
  starCoeffs K

theorem isStarProductCoeffs_paramStarCoeffs (k : ℕ)
    (K : Matrix (Fin d) (Fin d) (SmoothFun k)) :
    LinearMap.IsStarProductCoeffs (paramStarCoeffs k K) :=
  isStarProductCoeffs_starCoeffs K

end TensorStarProduct

end Papers.arxiv_1908_09666
