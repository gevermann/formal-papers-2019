module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhou Mai, "From Kontsevich Graphs to
   Feynman graphs, a Viewpoint from the Star Products of Scalar Fields", arXiv:1908.09666 (v4),
   https://arxiv.org/abs/1908.09666. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.RingTheory.PowerSeries.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Formal Exponentials and Symmetric Zero-Diagonal Adjacency Matrices

This module provides two algebraic-combinatorial engines shared across Sections 2–5 of
`arXiv:1908.09666v4`:
- Formal exponentials `formalExp` and `formalExpSeries` of linear endomorphisms into formal power
  series `PowerSeries M`, including exponential composition for commuting operators, difference
  factorization `exp(ℏ T₁) = exp(ℏ (T₁ - T₂)) ∘ exp(ℏ T₂)`, and intertwining under linear maps.
- Symmetric nonnegative integer matrices with zero main diagonal `AdjacencyMatrix m`
  (Definition 3.5, `main.tex:876–887`), their edge-count degree `upperSum M = ∑_{i < j} m_{ij}`
  (matching Definition 3.5's `(1/2) ∑_{i, j} m_{ij}`) and total entry sum `deg M = 2 * upperSum M`,
  row sums `rowSum M i`, factorial products `factorialProd M = ∏_{i < j} m_{ij}!`, multinomial
  coefficients, finite enumeration `adjMatricesOfDeg m k`, Proposition 3.2 (`eq_sum_unit`), and the
  commuting-operator multinomial expansion `sum_upperPairs_pow_eq_adjMatrices`.
- Genuine-carrier counterexamples to three Section 3.2 remarks (`main.tex:891`, `main.tex:917–922`):
  `unit_not_permMatrix_of_three_le`, `adjMatrix_permMul_not_adj`, and
  `adjMatrixPermEquiv_not_congr_add`.

## Main declarations
- `Papers.arxiv_1908_09666.seriesCoeff`, `mapSeries`, `formalExp`, `formalExpSeries`
- `Papers.arxiv_1908_09666.formalExpSeries_formalExp`, `formalExpSeries_comp`,
  `formalExp_sub_factor`, `mapSeries_formalExp`
- `Papers.arxiv_1908_09666.upperPairs`, `AdjacencyMatrix`, `AdjacencyMatrix.factorialProd`,
  `AdjacencyMatrix.eq_sum_unit`, `adjMatricesOfDeg`, `sum_upperPairs_pow_eq_adjMatrices`,
  `sum_upperPairs_pow_eq_adjMatrices_comm`
- `Papers.arxiv_1908_09666.AdjMatrixPermEquiv`, `unit_not_permMatrix_of_three_le`,
  `adjMatrix_permMul_not_adj`, `adjMatrixPermEquiv_not_congr_add`

## Source correspondence
- Section 2 (`main.tex`, lines 275–430, 629–641): formal exponential identities.
- Section 3.2 (`main.tex`, lines 874–923, 1113–1188, 1231–1235): Definition 3.5 (`AdjacencyMatrix`),
  Proposition 3.2 (`AdjacencyMatrix.eq_sum_unit`), Lemma 3.1 / Eq. (3.9), Theorem 3.1 / Eq. (3.10),
  and Eq. (3.12) multinomial expansion.

## Formalization notes
- Definition 3.5 (`main.tex`, lines 883–884) defines `deg M = (1/2) ∑_{i, j} m_{ij}`, which equals
  `M.upperSum = ∑_{i < j} m_{ij}`, whereas four residual passages (`main.tex`, lines 1363, 1603,
  1614, 1944) use the doubled total entry sum `M.deg = ∑_{i, j} m_{ij} = 2 * M.upperSum`.
- `main.tex`, line 891 states that `M(i, j)` is a permutation matrix (false for `m ≥ 3`,
  `unit_not_permMatrix_of_three_le`), line 920 writes `M₁ = P M₂ P` instead of `P M₂ Pᵀ`
  (`adjMatrix_permMul_not_adj`), and lines 921–922 claim `M_adj(m, ℕ) / ~` is a monoid (false for
  `m ≥ 3`, `adjMatrixPermEquiv_not_congr_add`).
-/

public section

namespace Papers.arxiv_1908_09666

/-! ### Formal Exponentials of Linear Endomorphisms -/

section FormalExp

/-- Extract the `k`-th coefficient of a formal power series `s : PowerSeries M` for any type `M`. -/
noncomputable def seriesCoeff {M : Type*} (k : ℕ) (s : PowerSeries M) : M :=
  s (Finsupp.single () k)

theorem seriesCoeff_def {M : Type*} (k : ℕ) (s : PowerSeries M) :
    seriesCoeff k s = s (Finsupp.single () k) := by rfl

@[simp]
theorem seriesCoeff_mk {M : Type*} (k : ℕ) (f : ℕ → M) :
    seriesCoeff k (PowerSeries.mk f) = f k := by
  simp [seriesCoeff, PowerSeries.mk]

theorem seriesCoeff_eq_coeff {R : Type*} [Semiring R] (k : ℕ) (s : PowerSeries R) :
    seriesCoeff k s = PowerSeries.coeff k s := by
  rw [← PowerSeries.coeff_coeToMvPowerSeries, MvPowerSeries.coeff_apply, seriesCoeff]

theorem powerSeries_ext_seriesCoeff {M : Type*} {s t : PowerSeries M}
    (h : ∀ k, seriesCoeff k s = seriesCoeff k t) : s = t := by
  funext u
  have hu : u = Finsupp.single () (u ()) := by
    ext; simp
  rw [hu]
  exact h (u ())

/-- Apply a linear map coefficientwise to a formal power series. -/
noncomputable def mapSeries {R M N : Type*} [Semiring R] [AddCommMonoid M] [AddCommMonoid N]
    [Module R M] [Module R N] (L : M →ₗ[R] N) (s : PowerSeries M) : PowerSeries N :=
  PowerSeries.mk fun k ↦ L (seriesCoeff k s)

@[simp]
theorem seriesCoeff_mapSeries {R M N : Type*} [Semiring R] [AddCommMonoid M] [AddCommMonoid N]
    [Module R M] [Module R N] (L : M →ₗ[R] N) (s : PowerSeries M) (k : ℕ) :
    seriesCoeff k (mapSeries L s) = L (seriesCoeff k s) := by
  simp [mapSeries]

theorem mapSeries_comp {R M N P : Type*} [Semiring R] [AddCommMonoid M] [AddCommMonoid N]
    [AddCommMonoid P] [Module R M] [Module R N] [Module R P]
    (L₂ : N →ₗ[R] P) (L₁ : M →ₗ[R] N) (s : PowerSeries M) :
    mapSeries L₂ (mapSeries L₁ s) = mapSeries (L₂.comp L₁) s := by
  apply powerSeries_ext_seriesCoeff
  intro k; simp

/-- Action of the formal exponential `exp(ℏ T) = ∑_{k ≥ 0} (ℏ^k / k!) T^k` on a vector `x ∈ M`,
producing a formal power series in `PowerSeries M`. -/
noncomputable def formalExp {R M : Type*} [CommRing R] [Algebra ℝ R] [AddCommGroup M]
    [Module R M] (T : Module.End R M) (x : M) : PowerSeries M :=
  PowerSeries.mk fun k ↦ algebraMap ℝ R ((k.factorial : ℝ)⁻¹) • (T ^ k) x

@[simp]
theorem seriesCoeff_formalExp {R M : Type*} [CommRing R] [Algebra ℝ R] [AddCommGroup M]
    [Module R M] (T : Module.End R M) (x : M) (k : ℕ) :
    seriesCoeff k (formalExp T x) = algebraMap ℝ R ((k.factorial : ℝ)⁻¹) • (T ^ k) x := by
  simp [formalExp]

theorem seriesCoeff_formalExp_zero {R M : Type*} [CommRing R] [Algebra ℝ R] [AddCommGroup M]
    [Module R M] (T : Module.End R M) (x : M) :
    seriesCoeff 0 (formalExp T x) = x := by
  simp

/-- Action of `exp(ℏ T)` on an entire formal power series `s = ∑_b ℏ^b s_b`, defined by the
Cauchy product `coeff_n(exp(ℏ T) s) = ∑_{a+b=n} (1/a!) T^a (s_b)`. -/
noncomputable def formalExpSeries {R M : Type*} [CommRing R] [Algebra ℝ R] [AddCommGroup M]
    [Module R M] (T : Module.End R M) (s : PowerSeries M) : PowerSeries M :=
  PowerSeries.mk fun n ↦
    ∑ p ∈ Finset.antidiagonal n,
      algebraMap ℝ R ((p.1.factorial : ℝ)⁻¹) • (T ^ p.1) (seriesCoeff p.2 s)

@[simp]
theorem seriesCoeff_formalExpSeries {R M : Type*} [CommRing R] [Algebra ℝ R] [AddCommGroup M]
    [Module R M] (T : Module.End R M) (s : PowerSeries M) (n : ℕ) :
    seriesCoeff n (formalExpSeries T s) =
      ∑ p ∈ Finset.antidiagonal n,
        algebraMap ℝ R ((p.1.factorial : ℝ)⁻¹) • (T ^ p.1) (seriesCoeff p.2 s) := by
  simp [formalExpSeries]

theorem seriesCoeff_formalExpSeries_zero {R M : Type*} [CommRing R] [Algebra ℝ R] [AddCommGroup M]
    [Module R M] (T : Module.End R M) (s : PowerSeries M) :
    seriesCoeff 0 (formalExpSeries T s) = seriesCoeff 0 s := by
  simp

/-- Applying `exp(ℏ T)` to a constant series `x` (concentrated in degree 0) recovers
`formalExp T x`. -/
theorem formalExpSeries_const {R M : Type*} [CommRing R] [Algebra ℝ R] [AddCommGroup M]
    [Module R M] (T : Module.End R M) (x : M) :
    formalExpSeries T (PowerSeries.mk fun k ↦ if k = 0 then x else 0) = formalExp T x := by
  apply powerSeries_ext_seriesCoeff
  intro n
  rw [seriesCoeff_formalExpSeries, seriesCoeff_formalExp, Finset.sum_eq_single (n, 0)]
  · simp
  · intro p hp hne
    have hp2 : p.2 ≠ 0 := by
      intro h0
      apply hne
      ext
      · have := Finset.mem_antidiagonal.mp hp; omega
      · exact h0
    simp [hp2]
  · intro hmem
    exfalso
    exact hmem (Finset.mem_antidiagonal.mpr (add_zero n))

/-- Exponential law for commuting operators: `exp(ℏ T₁) (exp(ℏ T₂) x) = exp(ℏ (T₁ + T₂)) x`. -/
theorem formalExpSeries_formalExp {R M : Type*} [CommRing R] [Algebra ℝ R] [AddCommGroup M]
    [Module R M] {T₁ T₂ : Module.End R M} (hcomm : Commute T₁ T₂) (x : M) :
    formalExpSeries T₁ (formalExp T₂ x) = formalExp (T₁ + T₂) x := by
  apply powerSeries_ext_seriesCoeff
  intro n
  simp only [seriesCoeff_formalExpSeries, seriesCoeff_formalExp]
  rw [hcomm.add_pow, LinearMap.sum_apply, Finset.smul_sum,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ algebraMap ℝ R ((a.factorial : ℝ)⁻¹) •
        (T₁ ^ a) (algebraMap ℝ R ((b.factorial : ℝ)⁻¹) • (T₂ ^ b) x))]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have han : a ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
  rw [map_smul, smul_smul, mul_apply_eq_comp, mul_apply_eq_comp]
  have hch : (↑(n.choose a) : Module.End R M) x = (n.choose a : R) • x := by
    simp [Nat.cast_smul_eq_nsmul]
  rw [hch, map_smul, map_smul, smul_smul]
  change (algebraMap ℝ R ((a.factorial : ℝ)⁻¹) *
      algebraMap ℝ R (((n - a).factorial : ℝ)⁻¹)) • (T₁ ^ a) ((T₂ ^ (n - a)) x) =
    (algebraMap ℝ R ((n.factorial : ℝ)⁻¹) * (n.choose a : R)) • (T₁ ^ a) ((T₂ ^ (n - a)) x)
  rw [← map_mul]
  congr 1
  have hchoose := Nat.add_choose_mul_factorial_mul_factorial a (n - a)
  rw [Nat.add_sub_of_le han, Nat.choose_symm han] at hchoose
  have hchooseR : (n.choose a : ℝ) * (a.factorial : ℝ) * ((n - a).factorial : ℝ) =
      (n.factorial : ℝ) := by exact_mod_cast hchoose
  have ha0 : (a.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)
  have hb0 : ((n - a).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - a))
  have hn0 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hrat : (a.factorial : ℝ)⁻¹ * ((n - a).factorial : ℝ)⁻¹ =
      (n.factorial : ℝ)⁻¹ * (n.choose a : ℝ) := by
    field_simp
    linarith [hchooseR]
  rw [hrat, map_mul, map_natCast]

/-- Exponential law on series: `exp(ℏ T₁) (exp(ℏ T₂) s) = exp(ℏ (T₁ + T₂)) s` for commuting
`T₁, T₂`. -/
theorem formalExpSeries_comp {R M : Type*} [CommRing R] [Algebra ℝ R] [AddCommGroup M]
    [Module R M] {T₁ T₂ : Module.End R M} (hcomm : Commute T₁ T₂) (s : PowerSeries M) :
    formalExpSeries T₁ (formalExpSeries T₂ s) = formalExpSeries (T₁ + T₂) s := by
  apply powerSeries_ext_seriesCoeff
  intro n
  simp only [seriesCoeff_formalExpSeries]
  have hlin : ∀ a b c : ℕ,
      algebraMap ℝ R ((a.factorial : ℝ)⁻¹) •
        (T₁ ^ a) (algebraMap ℝ R ((b.factorial : ℝ)⁻¹) • (T₂ ^ b) (seriesCoeff c s)) =
      (algebraMap ℝ R ((a.factorial : ℝ)⁻¹) * algebraMap ℝ R ((b.factorial : ℝ)⁻¹)) •
        ((T₁ ^ a * T₂ ^ b) (seriesCoeff c s)) := by
    intro a b c
    rw [map_smul, smul_smul]; rfl
  have hL : ∑ p ∈ Finset.antidiagonal n,
      algebraMap ℝ R ((p.1.factorial : ℝ)⁻¹) • (T₁ ^ p.1)
        (∑ q ∈ Finset.antidiagonal p.2,
          algebraMap ℝ R ((q.1.factorial : ℝ)⁻¹) • (T₂ ^ q.1) (seriesCoeff q.2 s)) =
      ∑ p ∈ Finset.antidiagonal n,
        ∑ q ∈ Finset.antidiagonal p.2,
          (algebraMap ℝ R ((p.1.factorial : ℝ)⁻¹) * algebraMap ℝ R ((q.1.factorial : ℝ)⁻¹)) •
            ((T₁ ^ p.1 * T₂ ^ q.1) (seriesCoeff q.2 s)) := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [map_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun q _ ↦ hlin p.1 q.1 q.2
  rw [hL]
  have hreidx :
      ∑ p ∈ Finset.antidiagonal n,
        ∑ q ∈ Finset.antidiagonal p.2,
          (algebraMap ℝ R ((p.1.factorial : ℝ)⁻¹) * algebraMap ℝ R ((q.1.factorial : ℝ)⁻¹)) •
            ((T₁ ^ p.1 * T₂ ^ q.1) (seriesCoeff q.2 s)) =
      ∑ r ∈ Finset.antidiagonal n,
        ∑ a ∈ Finset.antidiagonal r.1,
          (algebraMap ℝ R ((a.1.factorial : ℝ)⁻¹) * algebraMap ℝ R ((a.2.factorial : ℝ)⁻¹)) •
            ((T₁ ^ a.1 * T₂ ^ a.2) (seriesCoeff r.2 s)) := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_nbij
      (fun x : Σ p : ℕ × ℕ, ℕ × ℕ ↦
        (⟨(x.1.1 + x.2.1, x.2.2), (x.1.1, x.2.1)⟩ : Σ _ : ℕ × ℕ, ℕ × ℕ))
      ?_ ?_ ?_ ?_
    · rintro ⟨⟨x1, x2⟩, ⟨x3, x4⟩⟩ hx
      simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hx ⊢
      exact ⟨by omega, trivial⟩
    · rintro ⟨⟨x1, x2⟩, ⟨x3, x4⟩⟩ hx ⟨⟨y1, y2⟩, ⟨y3, y4⟩⟩ hy hxy
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_antidiagonal] at hx hy
      dsimp only at hxy
      rw [Sigma.mk.inj_iff] at hxy
      obtain ⟨h1, h2⟩ := hxy
      have h1' := Prod.mk.inj h1
      have h2' := eq_of_heq h2
      have h2'' := Prod.mk.inj h2'
      have hx2 : x2 = y2 := by omega
      subst hx2
      have hx1 : x1 = y1 := h2''.1
      have hx3 : x3 = y3 := h2''.2
      have hx4 : x4 = y4 := h1'.2
      subst hx1 hx3 hx4
      rfl
    · rintro ⟨⟨y1, y2⟩, ⟨y3, y4⟩⟩ hy
      rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_antidiagonal,
        Finset.mem_antidiagonal] at hy
      dsimp only at hy
      refine ⟨⟨(y3, y4 + y2), (y4, y2)⟩, ?_, ?_⟩
      · rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_antidiagonal]
        dsimp only
        exact ⟨by omega, rfl⟩
      · dsimp only
        have h1 : y3 + y4 = y1 := by omega
        rw [h1]
    · intro x _; rfl
  rw [hreidx]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have := congrArg (seriesCoeff r.1) (formalExpSeries_formalExp hcomm (seriesCoeff r.2 s))
  simp only [seriesCoeff_formalExpSeries, seriesCoeff_formalExp] at this
  rw [← this]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  exact (hlin a.1 a.2 r.2).symm

/-- Difference exponential factorization: `exp(ℏ T₁) x = exp(ℏ (T₁ - T₂)) (exp(ℏ T₂) x)` when
`T₁` and `T₂` commute (used for Theorem 2.1 and Wick's theorem). -/
theorem formalExp_sub_factor {R M : Type*} [CommRing R] [Algebra ℝ R] [AddCommGroup M]
    [Module R M] {T₁ T₂ : Module.End R M} (hcomm : Commute T₁ T₂) (x : M) :
    formalExp T₁ x = formalExpSeries (T₁ - T₂) (formalExp T₂ x) := by
  have hsub : Commute (T₁ - T₂) T₂ := hcomm.sub_left (Commute.refl T₂)
  rw [formalExpSeries_formalExp hsub, sub_add_cancel]

/-- Intertwining of `formalExp` under a linear map `L` satisfying `L ∘ T = T' ∘ L`. -/
theorem mapSeries_formalExp {R M N : Type*} [CommRing R] [Algebra ℝ R] [AddCommGroup M]
    [AddCommGroup N] [Module R M] [Module R N]
    (L : M →ₗ[R] N) (T : Module.End R M) (T' : Module.End R N)
    (hL : L.comp T = T'.comp L) (x : M) :
    mapSeries L (formalExp T x) = formalExp T' (L x) := by
  apply powerSeries_ext_seriesCoeff
  intro k
  simp only [seriesCoeff_mapSeries, seriesCoeff_formalExp, map_smul]
  congr 1
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
    have hstep : L (T ((T ^ k) x)) = T' (L ((T ^ k) x)) := LinearMap.congr_fun hL ((T ^ k) x)
    rw [hstep, ih]

/-- Intertwining of `formalExpSeries` under a linear map `L` satisfying `L ∘ T = T' ∘ L`. -/
theorem mapSeries_formalExpSeries {R M N : Type*} [CommRing R] [Algebra ℝ R] [AddCommGroup M]
    [AddCommGroup N] [Module R M] [Module R N]
    (L : M →ₗ[R] N) (T : Module.End R M) (T' : Module.End R N)
    (hL : L.comp T = T'.comp L) (s : PowerSeries M) :
    mapSeries L (formalExpSeries T s) = formalExpSeries T' (mapSeries L s) := by
  apply powerSeries_ext_seriesCoeff
  intro n
  simp only [seriesCoeff_mapSeries, seriesCoeff_formalExpSeries, map_sum, map_smul]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  congr 2
  induction p.1 with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
    have hstep : L (T ((T ^ k) (seriesCoeff p.2 s))) = T' (L ((T ^ k) (seriesCoeff p.2 s))) :=
      LinearMap.congr_fun hL ((T ^ k) (seriesCoeff p.2 s))
    rw [hstep, ih]

@[simp]
theorem formalExp_zero {R M : Type*} [CommRing R] [Algebra ℝ R] [AddCommGroup M]
    [Module R M] (x : M) :
    formalExp (0 : Module.End R M) x = PowerSeries.mk fun k ↦ if k = 0 then x else 0 := by
  apply powerSeries_ext_seriesCoeff
  intro k
  cases k with
  | zero => simp
  | succ k => simp [zero_pow (Nat.succ_ne_zero k)]

end FormalExp

/-! ### Adjacency Matrices (Definition 3.5) and Commuting Multinomial Expansion -/

/-- The finite set of strictly upper-triangular pairs `(i, j)` with `i < j` in `Fin m`. -/
def upperPairs (m : ℕ) : Finset (Fin m × Fin m) :=
  Finset.univ.filter fun p ↦ p.1 < p.2

@[simp]
theorem mem_upperPairs {m : ℕ} {p : Fin m × Fin m} :
    p ∈ upperPairs m ↔ p.1 < p.2 := by
  simp [upperPairs]

/-- An `m × m` adjacency matrix in the sense of Definition 3.5: a symmetric matrix with
nonnegative integer entries and zeros along the main diagonal. -/
@[ext]
structure AdjacencyMatrix (m : ℕ) where
  /-- The underlying `m × m` matrix of nonnegative integers. -/
  val : Matrix (Fin m) (Fin m) ℕ
  /-- Symmetry: `m_{ij} = m_{ji}`. -/
  isSymm : ∀ i j, val i j = val j i
  /-- Zero main diagonal: `m_{ii} = 0`. -/
  diag_zero : ∀ i, val i i = 0

namespace AdjacencyMatrix

instance (m : ℕ) : DecidableEq (AdjacencyMatrix m) := fun M N ↦
  decidable_of_iff (M.val = N.val) ⟨AdjacencyMatrix.ext, congrArg val⟩

instance (m : ℕ) : Zero (AdjacencyMatrix m) where
  zero := ⟨0, fun _ _ ↦ rfl, fun _ ↦ rfl⟩

instance (m : ℕ) : Add (AdjacencyMatrix m) where
  add M N := ⟨M.val + N.val,
    fun i j ↦ by simp [M.isSymm i j, N.isSymm i j],
    fun i ↦ by simp [M.diag_zero i, N.diag_zero i]⟩

instance (m : ℕ) : SMul ℕ (AdjacencyMatrix m) where
  smul c M := ⟨c • M.val,
    fun i j ↦ by simp [M.isSymm i j],
    fun i ↦ by simp [M.diag_zero i]⟩

@[simp]
theorem val_zero {m : ℕ} : (0 : AdjacencyMatrix m).val = 0 := by rfl

@[simp]
theorem val_add {m : ℕ} (M N : AdjacencyMatrix m) : (M + N).val = M.val + N.val := by rfl

@[simp]
theorem val_nsmul {m : ℕ} (c : ℕ) (M : AdjacencyMatrix m) : (c • M).val = c • M.val := by rfl

instance (m : ℕ) : AddCommMonoid (AdjacencyMatrix m) where
  add_assoc A B C := by ext i j; exact add_assoc _ _ _
  zero_add A := by ext i j; exact zero_add _
  add_zero A := by ext i j; exact add_zero _
  add_comm A B := by ext i j; exact add_comm _ _
  nsmul := (· • ·)
  nsmul_zero A := by ext i j; exact zero_mul _
  nsmul_succ n A := by
    ext i j
    change (n + 1) * A.val i j = n * A.val i j + A.val i j
    rw [add_mul, one_mul]

/-- Construct an `AdjacencyMatrix m` from values on strictly upper-triangular pairs `p.1 < p.2`. -/
def ofUpper {m : ℕ} (f : Fin m × Fin m → ℕ) : AdjacencyMatrix m where
  val i j := if i < j then f (i, j) else if j < i then f (j, i) else 0
  isSymm i j := by
    by_cases h1 : i < j
    · have h2 : ¬ j < i := not_lt.mpr (le_of_lt h1)
      simp [h1, h2]
    · by_cases h2 : j < i
      · simp [h1, h2]
      · simp [h1, h2]
  diag_zero i := by simp

@[simp]
theorem ofUpper_val_of_lt {m : ℕ} (f : Fin m × Fin m → ℕ) {i j : Fin m} (hij : i < j) :
    (ofUpper f).val i j = f (i, j) := by
  simp [ofUpper, hij]

/-- Elementary adjacency matrix `M(i, j)` with `m_{ij} = m_{ji} = 1` for `i ≠ j` (and `0` if
`i = j`), and all other entries `0`. -/
def unit {m : ℕ} (i j : Fin m) : AdjacencyMatrix m where
  val a b := if i ≠ j ∧ ((a = i ∧ b = j) ∨ (a = j ∧ b = i)) then 1 else 0
  isSymm a b := by
    by_cases h : i ≠ j ∧ ((a = i ∧ b = j) ∨ (a = j ∧ b = i))
    · have h' : i ≠ j ∧ ((b = i ∧ a = j) ∨ (b = j ∧ a = i)) := by tauto
      simp [h, h']
    · have h' : ¬ (i ≠ j ∧ ((b = i ∧ a = j) ∨ (b = j ∧ a = i))) := by tauto
      simp [h, h']
  diag_zero a := by
    have : ¬ (i ≠ j ∧ ((a = i ∧ a = j) ∨ (a = j ∧ a = i))) := by
      rintro ⟨hij, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> exact hij rfl
    simp [this]

/-- Entry formula for the elementary adjacency matrix `AdjacencyMatrix.unit i j`. -/
theorem unit_val {m : ℕ} (i j a b : Fin m) :
    (unit i j).val a b = if i ≠ j ∧ ((a = i ∧ b = j) ∨ (a = j ∧ b = i)) then 1 else 0 := by rfl

/-- The total entry sum `∑_{i, j} m_{ij} = 2 * upperSum M` of an adjacency matrix (twice the
Definition 3.5 edge-count degree `deg M = (1/2) ∑_{i, j} m_{ij}`, matching the residual
`deg M = 2k`/`2m` phrasing in `main.tex`, lines 1363, 1603, 1614, 1944). -/
def deg {m : ℕ} (M : AdjacencyMatrix m) : ℕ :=
  ∑ i : Fin m, ∑ j : Fin m, M.val i j

/-- The Definition 3.5 edge-count degree `deg M = (1/2) ∑_{i, j} m_{ij} = ∑_{i < j} m_{ij}`
(`main.tex`, lines 883–884). -/
def upperSum {m : ℕ} (M : AdjacencyMatrix m) : ℕ :=
  ∑ p ∈ upperPairs m, M.val p.1 p.2

/-- The `i`-th row sum `α_i = ∑_j m_{ij}`. -/
def rowSum {m : ℕ} (M : AdjacencyMatrix m) (i : Fin m) : ℕ :=
  ∑ j : Fin m, M.val i j

theorem deg_eq_sum_rowSum {m : ℕ} (M : AdjacencyMatrix m) :
    M.deg = ∑ i : Fin m, M.rowSum i := by rfl

/-- Every adjacency matrix has even degree `deg M = 2 ∑_{i < j} m_{ij}`. -/
theorem deg_eq_two_mul_upperSum {m : ℕ} (M : AdjacencyMatrix m) :
    M.deg = 2 * M.upperSum := by
  have hsplit : ∀ i : Fin m,
      ∑ j : Fin m, M.val i j =
        (∑ j : Fin m, if i < j then M.val i j else 0) +
        (∑ j : Fin m, if j < i then M.val i j else 0) := by
    intro i
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [hij, not_lt.mpr (le_of_lt hij)]
    · simp [M.diag_zero]
    · simp [hji, not_lt.mpr (le_of_lt hji)]
  have h1 : (∑ i : Fin m, ∑ j : Fin m, if i < j then M.val i j else 0) = M.upperSum := by
    rw [upperSum, upperPairs, Finset.sum_filter, Fintype.sum_prod_type]
  have h2 : (∑ i : Fin m, ∑ j : Fin m, if j < i then M.val i j else 0) = M.upperSum := by
    rw [upperSum, upperPairs, Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp [M.isSymm i j]
  simp only [deg, hsplit, Finset.sum_add_distrib, h1, h2, two_mul]

/-- The row sum `α_i` equals the sum of upper-triangular entries incident to `i`. -/
theorem rowSum_eq_sum_upper {m : ℕ} (M : AdjacencyMatrix m) (i : Fin m) :
    M.rowSum i =
      (∑ p ∈ upperPairs m, if p.1 = i then M.val p.1 p.2 else 0) +
      (∑ p ∈ upperPairs m, if p.2 = i then M.val p.1 p.2 else 0) := by
  have h1 : (∑ p ∈ upperPairs m, if p.1 = i then M.val p.1 p.2 else 0) =
      ∑ j : Fin m, if i < j then M.val i j else 0 := by
    rw [upperPairs, Finset.sum_filter, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single i]
    · refine Finset.sum_congr rfl fun j _ ↦ by
        split_ifs with h1 h2
        · rfl
        · exact (h2 rfl).elim
        · rfl
    · intro a _ hai
      refine Finset.sum_eq_zero fun j _ ↦ by simp [hai]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  have h2 : (∑ p ∈ upperPairs m, if p.2 = i then M.val p.1 p.2 else 0) =
      ∑ j : Fin m, if j < i then M.val i j else 0 := by
    rw [upperPairs, Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_comm]
    rw [Finset.sum_eq_single i]
    · refine Finset.sum_congr rfl fun j _ ↦ by
        split_ifs with h1 h2
        · exact M.isSymm j i
        · exact (h2 rfl).elim
        · rfl
    · intro b _ hbi
      refine Finset.sum_eq_zero fun a _ ↦ by simp [hbi]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  rw [h1, h2, ← Finset.sum_add_distrib, rowSum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp [hij, not_lt.mpr (le_of_lt hij)]
  · simp [M.diag_zero]
  · simp [hji, not_lt.mpr (le_of_lt hji)]

/-- The upper-triangular factorial product `M! = ∏_{1 ≤ i < j ≤ m} m_{ij}!` (Lemma 3.1,
Eq. (3.9), `main.tex`, line 1119). -/
def factorialProd {m : ℕ} (M : AdjacencyMatrix m) : ℕ :=
  ∏ p ∈ upperPairs m, (M.val p.1 p.2).factorial

theorem factorialProd_pos {m : ℕ} (M : AdjacencyMatrix m) : 0 < M.factorialProd :=
  Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _

/-- Multinomial coefficient `(k ; m_{12}, ..., m_{m-1,m})` where `k = ∑_{i < j} m_{ij}`. -/
def multinomialCoeff {m : ℕ} (M : AdjacencyMatrix m) : ℕ :=
  Nat.multinomial (upperPairs m) (fun p ↦ M.val p.1 p.2)

theorem multinomialCoeff_spec {m : ℕ} (M : AdjacencyMatrix m) :
    (∏ p ∈ upperPairs m, (M.val p.1 p.2).factorial) * M.multinomialCoeff =
      M.upperSum.factorial :=
  Nat.multinomial_spec (upperPairs m) (fun p ↦ M.val p.1 p.2)

theorem factorialProd_mul_multinomialCoeff {m : ℕ} (M : AdjacencyMatrix m) :
    M.factorialProd * M.multinomialCoeff = M.upperSum.factorial :=
  M.multinomialCoeff_spec

@[simp]
theorem upperSum_unit {m : ℕ} {i j : Fin m} (hij : i < j) :
    (unit i j).upperSum = 1 := by
  rw [upperSum, Finset.sum_eq_single (i, j)]
  · simp [unit, ne_of_lt hij]
  · intro p hp hne
    have hlt : p.1 < p.2 := mem_upperPairs.mp hp
    have hcond : ¬ (i ≠ j ∧ ((p.1 = i ∧ p.2 = j) ∨ (p.1 = j ∧ p.2 = i))) := by
      rintro ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact hne rfl
      · exact lt_asymm hij hlt
    simp [unit, hcond]
  · intro hmem
    exact (hmem (mem_upperPairs.mpr hij)).elim

@[simp]
theorem deg_zero {m : ℕ} : (0 : AdjacencyMatrix m).deg = 0 := by
  simp [deg]

@[simp]
theorem upperSum_zero {m : ℕ} : (0 : AdjacencyMatrix m).upperSum = 0 := by
  simp [upperSum]

@[simp]
theorem rowSum_zero {m : ℕ} (i : Fin m) : (0 : AdjacencyMatrix m).rowSum i = 0 := by
  simp [rowSum]

@[simp]
theorem multinomialCoeff_zero {m : ℕ} : (0 : AdjacencyMatrix m).multinomialCoeff = 1 := by
  simpa using multinomialCoeff_spec (0 : AdjacencyMatrix m)

theorem deg_add {m : ℕ} (M N : AdjacencyMatrix m) : (M + N).deg = M.deg + N.deg := by
  simp [deg, Finset.sum_add_distrib]

theorem upperSum_add {m : ℕ} (M N : AdjacencyMatrix m) :
    (M + N).upperSum = M.upperSum + N.upperSum := by
  simp [upperSum, Finset.sum_add_distrib]

theorem rowSum_add {m : ℕ} (M N : AdjacencyMatrix m) (i : Fin m) :
    (M + N).rowSum i = M.rowSum i + N.rowSum i := by
  simp [rowSum, Finset.sum_add_distrib]

theorem val_sum {ι : Type*} {m : ℕ} (s : Finset ι) (f : ι → AdjacencyMatrix m) (a b : Fin m) :
    (∑ x ∈ s, f x).val a b = ∑ x ∈ s, (f x).val a b := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    rfl
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx, val_add, Matrix.add_apply, ih]

/-- Decomposition of an adjacency matrix into elementary matrices `M(i, j)` for `i < j`. -/
theorem eq_sum_unit {m : ℕ} (M : AdjacencyMatrix m) :
    M = ∑ p ∈ upperPairs m, M.val p.1 p.2 • unit p.1 p.2 := by
  ext a b
  rw [val_sum]
  rcases lt_trichotomy a b with hab | rfl | hba
  · rw [Finset.sum_eq_single (a, b)]
    · change M.val a b = M.val a b * (unit a b).val a b
      simp [unit, ne_of_lt hab]
    · intro p hp hne
      change M.val p.1 p.2 * (unit p.1 p.2).val a b = 0
      have hlt : p.1 < p.2 := mem_upperPairs.mp hp
      have hcond : ¬ (p.1 ≠ p.2 ∧ ((a = p.1 ∧ b = p.2) ∨ (a = p.2 ∧ b = p.1))) := by
        rintro ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact hne rfl
        · exact lt_asymm hab hlt
      simp [unit, hcond]
    · intro hmem; exact (hmem (mem_upperPairs.mpr hab)).elim
  · rw [M.diag_zero]
    symm
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    change M.val p.1 p.2 * (unit p.1 p.2).val a a = 0
    simp [(unit p.1 p.2).diag_zero]
  · rw [M.isSymm a b, Finset.sum_eq_single (b, a)]
    · change M.val b a = M.val b a * (unit b a).val a b
      simp [unit, ne_of_lt hba]
    · intro p hp hne
      change M.val p.1 p.2 * (unit p.1 p.2).val a b = 0
      have hlt : p.1 < p.2 := mem_upperPairs.mp hp
      have hcond : ¬ (p.1 ≠ p.2 ∧ ((a = p.1 ∧ b = p.2) ∨ (a = p.2 ∧ b = p.1))) := by
        rintro ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact lt_asymm hba hlt
        · exact hne rfl
      simp [unit, hcond]
    · intro hmem; exact (hmem (mem_upperPairs.mpr hba)).elim

end AdjacencyMatrix

/-- The finite set of all `m × m` adjacency matrices of degree `2k`
(equivalently `upperSum = k`). -/
def adjMatricesOfDeg (m k : ℕ) : Finset (AdjacencyMatrix m) :=
  (Finset.piAntidiag (upperPairs m) k).image AdjacencyMatrix.ofUpper

theorem mem_adjMatricesOfDeg {m k : ℕ} {M : AdjacencyMatrix m} :
    M ∈ adjMatricesOfDeg m k ↔ M.deg = 2 * k := by
  constructor
  · intro hM
    rcases Finset.mem_image.mp hM with ⟨f, hf, rfl⟩
    rw [AdjacencyMatrix.deg_eq_two_mul_upperSum]
    congr 1
    rw [AdjacencyMatrix.upperSum]
    have hsum := (Finset.mem_piAntidiag.mp hf).1
    rw [← hsum]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    exact AdjacencyMatrix.ofUpper_val_of_lt f (mem_upperPairs.mp hp)
  · intro hdeg
    rw [AdjacencyMatrix.deg_eq_two_mul_upperSum] at hdeg
    have hk : M.upperSum = k := by omega
    refine Finset.mem_image.mpr ⟨fun p ↦ if p ∈ upperPairs m then M.val p.1 p.2 else 0, ?_, ?_⟩
    · rw [Finset.mem_piAntidiag]
      refine ⟨?_, fun p hp ↦ by by_contra h; simp [h] at hp⟩
      rw [← hk, AdjacencyMatrix.upperSum]
      exact Finset.sum_congr rfl fun p hp ↦ by simp [hp]
    · ext i j
      rcases lt_trichotomy i j with hij | rfl | hji
      · simp [AdjacencyMatrix.ofUpper, hij]
      · simp [AdjacencyMatrix.ofUpper, M.diag_zero]
      · simp [AdjacencyMatrix.ofUpper, hji, not_lt.mpr (le_of_lt hji), M.isSymm i j]

/-- Commuting-operator multinomial expansion indexed by `m × m` adjacency matrices of degree `2k`:
`(∑_{i < j} T_{ij})^k = ∑_{deg M = 2k} C(k; m) ∏_{i < j} T_{ij}^{m_{ij}}`. -/
theorem sum_upperPairs_pow_eq_adjMatrices {R : Type*} [Ring R] {m : ℕ}
    (T : Fin m → Fin m → R) (hcomm : ∀ a b c e, Commute (T a b) (T c e)) (k : ℕ) :
    (∑ p ∈ upperPairs m, T p.1 p.2) ^ k =
      ∑ M ∈ adjMatricesOfDeg m k,
        (M.multinomialCoeff : R) *
          (upperPairs m).noncommProd (fun p ↦ T p.1 p.2 ^ M.val p.1 p.2)
            (fun p _ q _ _ ↦ ((hcomm p.1 p.2 q.1 q.2).pow_left _).pow_right _) := by
  have hpair : ((upperPairs m : Finset (Fin m × Fin m)) : Set (Fin m × Fin m)).Pairwise
      (Function.onFun Commute fun p : Fin m × Fin m ↦ T p.1 p.2) :=
    fun p _ q _ _ ↦ hcomm p.1 p.2 q.1 q.2
  rw [Finset.sum_pow_eq_sum_piAntidiag_of_commute (upperPairs m) (fun p ↦ T p.1 p.2) hpair k,
    adjMatricesOfDeg, Finset.sum_image]
  · refine Finset.sum_congr rfl fun f hf ↦ ?_
    have hcoeff : (AdjacencyMatrix.ofUpper f).multinomialCoeff =
        Nat.multinomial (upperPairs m) f :=
      Nat.multinomial_congr fun p hp ↦
        AdjacencyMatrix.ofUpper_val_of_lt f (mem_upperPairs.mp hp)
    rw [hcoeff]
    congr 1
    refine Finset.noncommProd_congr rfl (fun p hp ↦ ?_) _
    rw [AdjacencyMatrix.ofUpper_val_of_lt f (mem_upperPairs.mp hp)]
  · intro f hf g hg hfg
    funext p
    by_cases hp : p ∈ upperPairs m
    · have := congrArg (fun M : AdjacencyMatrix m ↦ M.val p.1 p.2) hfg
      simpa [AdjacencyMatrix.ofUpper_val_of_lt _ (mem_upperPairs.mp hp)] using this
    · have hfp : f p = 0 := by_contra fun h ↦ hp ((Finset.mem_piAntidiag.mp hf).2 p h)
      have hgp : g p = 0 := by_contra fun h ↦ hp ((Finset.mem_piAntidiag.mp hg).2 p h)
      rw [hfp, hgp]

/-- Commutative-ring version of the adjacency-matrix multinomial expansion. -/
theorem sum_upperPairs_pow_eq_adjMatrices_comm {R : Type*} [CommRing R] {m : ℕ}
    (T : Fin m → Fin m → R) (k : ℕ) :
    (∑ p ∈ upperPairs m, T p.1 p.2) ^ k =
      ∑ M ∈ adjMatricesOfDeg m k,
        (M.multinomialCoeff : R) * ∏ p ∈ upperPairs m, T p.1 p.2 ^ M.val p.1 p.2 := by
  rw [sum_upperPairs_pow_eq_adjMatrices T (fun _ _ _ _ ↦ Commute.all _ _) k]
  refine Finset.sum_congr rfl fun M _ ↦ ?_
  rw [Finset.noncommProd_eq_prod]

/-- Membership in `adjMatricesOfDeg m k` in terms of the Definition 3.5 edge-count degree
`upperSum`. -/
theorem mem_adjMatricesOfDeg_iff_upperSum {m k : ℕ} {M : AdjacencyMatrix m} :
    M ∈ adjMatricesOfDeg m k ↔ M.upperSum = k := by
  rw [mem_adjMatricesOfDeg, M.deg_eq_two_mul_upperSum]
  omega

/-- Conversion between the multinomial weight `(k!)⁻¹ * C(k; m)` and the reciprocal matrix
factorial `(M!)⁻¹` for `M ∈ adjMatricesOfDeg m k` (Lemma 3.1, Eq. (3.9)). -/
theorem inv_factorial_mul_multinomialCoeff {m k : ℕ} {M : AdjacencyMatrix m}
    (hM : M ∈ adjMatricesOfDeg m k) :
    ((k.factorial : ℝ)⁻¹) * (M.multinomialCoeff : ℝ) = ((M.factorialProd : ℝ)⁻¹) := by
  have hk : M.upperSum = k := mem_adjMatricesOfDeg_iff_upperSum.mp hM
  have hspec : (M.factorialProd : ℝ) * (M.multinomialCoeff : ℝ) = (k.factorial : ℝ) := by
    exact_mod_cast (hk ▸ M.factorialProd_mul_multinomialCoeff)
  have hfp : (M.factorialProd : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt M.factorialProd_pos)
  have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  field_simp [hfp, hkf]
  linarith

/-! ### Section 3.2 Discrepancy Witnesses (`main.tex`, lines 891, 917–922) -/

/-- Counterexample to the claim (`main.tex`, line 891) that every elementary adjacency matrix
`M(i, j)` (`i < j`) is a permutation matrix: for `3 ≤ m`, `M(i, j)` has a zero row, hence equals
no permutation matrix. -/
theorem unit_not_permMatrix_of_three_le {m : ℕ} (hm : 3 ≤ m) {i j : Fin m} (hij : i < j) :
    (∃ k : Fin m, (AdjacencyMatrix.unit i j).rowSum k = 0) ∧
    ¬ ∃ σ : Equiv.Perm (Fin m), ∀ a b : Fin m,
      (AdjacencyMatrix.unit i j).val a b = if σ a = b then 1 else 0 := by
  have hlt : ({i, j} : Finset (Fin m)).card < (Finset.univ : Finset (Fin m)).card := by
    have hle : ({i, j} : Finset (Fin m)).card ≤ 2 := Finset.card_le_two
    have hu : (Finset.univ : Finset (Fin m)).card = m := by simp
    omega
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hki : k ≠ i := fun h ↦ hk (by subst h; exact Finset.mem_insert_self _ _)
  have hkj : k ≠ j := fun h ↦
    hk (by subst h; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hval : ∀ b : Fin m, (AdjacencyMatrix.unit i j).val k b = 0 := fun b ↦ by
    have hcond : ¬ (i ≠ j ∧ ((k = i ∧ b = j) ∨ (k = j ∧ b = i))) := by
      rintro ⟨_, ⟨h1, _⟩ | ⟨h1, _⟩⟩
      · exact hki h1
      · exact hkj h1
    simp [AdjacencyMatrix.unit, hcond]
  refine ⟨⟨k, by simp [AdjacencyMatrix.rowSum, hval]⟩, ?_⟩
  rintro ⟨σ, hσ⟩
  have h0 := hval (σ k)
  have h1 := hσ k (σ k)
  simp [h0] at h1

/-- Counterexample to the literal formula `M₁ = P M₂ P` (`main.tex`, line 920): for the 3-cycle
permutation matrix `P` (`P * Pᵀ = 1`) and `M₂ = M(0, 1)`, `P * M₂ * P` is neither symmetric nor
zero-diagonal (whereas `P * M₂ * Pᵀ` is both). -/
theorem adjMatrix_permMul_not_adj :
    let P : Matrix (Fin 3) (Fin 3) ℕ :=
      Matrix.of fun a b ↦ if (a = 0 ∧ b = 2) ∨ (a = 1 ∧ b = 0) ∨ (a = 2 ∧ b = 1) then 1 else 0
    let M₂ : Matrix (Fin 3) (Fin 3) ℕ := (AdjacencyMatrix.unit (0 : Fin 3) 1).val
    P * P.transpose = 1 ∧ P.transpose * P = 1 ∧
      (P * M₂ * P) 2 2 ≠ 0 ∧ (P * M₂ * P) 1 0 ≠ (P * M₂ * P) 0 1 ∧
      (∀ i j, (P * M₂ * P.transpose) i j = (P * M₂ * P.transpose) j i) ∧
      (∀ i, (P * M₂ * P.transpose) i i = 0) := by
  intro P M₂
  have hPPt : P * P.transpose = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [P, Matrix.mul_apply]
  have hPtP : P.transpose * P = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [P, Matrix.mul_apply]
  have hdiag : (P * M₂ * P) 2 2 ≠ 0 := by
    simp only [Matrix.mul_apply]
    simp [P, M₂, AdjacencyMatrix.unit]
  have hnsym : (P * M₂ * P) 1 0 ≠ (P * M₂ * P) 0 1 := by
    simp only [Matrix.mul_apply]
    simp [P, M₂, AdjacencyMatrix.unit]
  have hsym : ∀ i j, (P * M₂ * P.transpose) i j = (P * M₂ * P.transpose) j i := by
    intro i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    fin_cases i <;> fin_cases j <;>
      simp [P, M₂, AdjacencyMatrix.unit]
  have hzero : ∀ i, (P * M₂ * P.transpose) i i = 0 := by
    intro i
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    fin_cases i <;>
      simp [P, M₂, AdjacencyMatrix.unit]
  exact ⟨hPPt, hPtP, hdiag, hnsym, hsym, hzero⟩

/-- Vertex-permutation equivalence `M₁ ~ M₂` on `AdjacencyMatrix m` (`main.tex`, lines 917–921,
under the intended conjugation `M₁ = P M₂ Pᵀ`): `M₁.val i j = M₂.val (σ i) (σ j)` for some
`σ : Equiv.Perm (Fin m)`. -/
def AdjMatrixPermEquiv {m : ℕ} (M₁ M₂ : AdjacencyMatrix m) : Prop :=
  ∃ σ : Equiv.Perm (Fin m), ∀ i j : Fin m, M₁.val i j = M₂.val (σ i) (σ j)

theorem adjMatrixPermEquiv_iff {m : ℕ} {M₁ M₂ : AdjacencyMatrix m} :
    AdjMatrixPermEquiv M₁ M₂ ↔
      ∃ σ : Equiv.Perm (Fin m), ∀ i j : Fin m, M₁.val i j = M₂.val (σ i) (σ j) := by rfl

theorem AdjMatrixPermEquiv.refl {m : ℕ} (M : AdjacencyMatrix m) : AdjMatrixPermEquiv M M :=
  ⟨Equiv.refl _, fun _ _ ↦ rfl⟩

theorem AdjMatrixPermEquiv.symm {m : ℕ} {M₁ M₂ : AdjacencyMatrix m}
    (h : AdjMatrixPermEquiv M₁ M₂) : AdjMatrixPermEquiv M₂ M₁ := by
  obtain ⟨σ, hσ⟩ := h
  exact ⟨σ.symm, fun i j ↦ by simpa using (hσ (σ.symm i) (σ.symm j)).symm⟩

theorem AdjMatrixPermEquiv.trans {m : ℕ} {M₁ M₂ M₃ : AdjacencyMatrix m}
    (h₁₂ : AdjMatrixPermEquiv M₁ M₂) (h₂₃ : AdjMatrixPermEquiv M₂ M₃) :
    AdjMatrixPermEquiv M₁ M₃ := by
  obtain ⟨σ₁, h₁⟩ := h₁₂
  obtain ⟨σ₂, h₂⟩ := h₂₃
  exact ⟨σ₁.trans σ₂, fun i j ↦ (h₁ i j).trans (h₂ (σ₁ i) (σ₁ j))⟩

/-- Counterexample to the claim (`main.tex`, lines 921–922) that `M_adj(m, ℕ) / ~` inherits a
monoid structure for `3 ≤ m`: `M(0, 1) ~ M(1, 2)`, yet `M(0, 1) + M(0, 1)` is not equivalent to
`M(0, 1) + M(1, 2)` because the former has an entry `2` while every entry of the latter is `≤ 1`. -/
theorem adjMatrixPermEquiv_not_congr_add {m : ℕ} (hm : 3 ≤ m) :
    let i0 : Fin m := ⟨0, by omega⟩
    let i1 : Fin m := ⟨1, by omega⟩
    let i2 : Fin m := ⟨2, by omega⟩
    AdjMatrixPermEquiv (AdjacencyMatrix.unit i0 i1) (AdjacencyMatrix.unit i1 i2) ∧
    ¬ AdjMatrixPermEquiv (AdjacencyMatrix.unit i0 i1 + AdjacencyMatrix.unit i0 i1)
        (AdjacencyMatrix.unit i0 i1 + AdjacencyMatrix.unit i1 i2) := by
  intro i0 i1 i2
  have h01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
  have h12 : i1 ≠ i2 := by intro h; have := congrArg Fin.val h; simp [i1, i2] at this
  have h02 : i0 ≠ i2 := by intro h; have := congrArg Fin.val h; simp [i0, i2] at this
  refine ⟨⟨Equiv.swap i0 i2, fun a b ↦ ?_⟩, ?_⟩
  · have hiff : (i0 ≠ i1 ∧ ((a = i0 ∧ b = i1) ∨ (a = i1 ∧ b = i0))) ↔
        (i1 ≠ i2 ∧ ((Equiv.swap i0 i2 a = i1 ∧ Equiv.swap i0 i2 b = i2) ∨
          (Equiv.swap i0 i2 a = i2 ∧ Equiv.swap i0 i2 b = i1))) := by
      have hs0 : Equiv.swap i0 i2 i0 = i2 := Equiv.swap_apply_left i0 i2
      have hs1 : Equiv.swap i0 i2 i1 = i1 := Equiv.swap_apply_of_ne_of_ne h01.symm h12
      constructor
      · rintro ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact ⟨h12, Or.inr ⟨hs0, hs1⟩⟩
        · exact ⟨h12, Or.inl ⟨hs1, hs0⟩⟩
      · rintro ⟨_, ⟨ha, hb⟩ | ⟨ha, hb⟩⟩
        · have ha' : a = i1 := (Equiv.swap i0 i2).injective (ha.trans hs1.symm)
          have hb' : b = i0 := (Equiv.swap i0 i2).injective (hb.trans hs0.symm)
          exact ⟨h01, Or.inr ⟨ha', hb'⟩⟩
        · have ha' : a = i0 := (Equiv.swap i0 i2).injective (ha.trans hs0.symm)
          have hb' : b = i1 := (Equiv.swap i0 i2).injective (hb.trans hs1.symm)
          exact ⟨h01, Or.inl ⟨ha', hb'⟩⟩
    exact ite_congr (propext hiff) (fun _ ↦ rfl) (fun _ ↦ rfl)
  · rintro ⟨σ, hσ⟩
    have h2 : (AdjacencyMatrix.unit i0 i1 + AdjacencyMatrix.unit i0 i1).val i0 i1 = 2 := by
      rw [AdjacencyMatrix.val_add, Matrix.add_apply]
      simp [AdjacencyMatrix.unit, h01]
    have hle : ∀ a b : Fin m,
        (AdjacencyMatrix.unit i0 i1 + AdjacencyMatrix.unit i1 i2).val a b ≤ 1 := by
      intro a b
      rw [AdjacencyMatrix.val_add, Matrix.add_apply]
      by_cases hA : i0 ≠ i1 ∧ ((a = i0 ∧ b = i1) ∨ (a = i1 ∧ b = i0))
      · have hB : ¬ (i1 ≠ i2 ∧ ((a = i1 ∧ b = i2) ∨ (a = i2 ∧ b = i1))) := by
          rcases hA.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rintro ⟨_, ⟨h, _⟩ | ⟨h, _⟩⟩
            · exact h01 h
            · exact h02 h
          · rintro ⟨_, ⟨_, h⟩ | ⟨h, _⟩⟩
            · exact h02 h
            · exact h12 h
        simp [AdjacencyMatrix.unit, hA, hB]
      · simp only [AdjacencyMatrix.unit, hA, ite_false, zero_add]
        split_ifs <;> omega
    have hEq := hσ i0 i1
    have hbound := hle (σ i0) (σ i1)
    omega

end Papers.arxiv_1908_09666
