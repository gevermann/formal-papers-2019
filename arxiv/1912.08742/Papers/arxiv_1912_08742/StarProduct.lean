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

public import Mathlib.RingTheory.PowerSeries.Basic
public import Papers.arxiv_1912_08742.GrothendieckCohomology
public import Papers.arxiv_1912_08742.Weights

import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Data.Nat.Factorial.Basic

/-!
# Explicit Symplectic Star Product, Deformed Connection, and Weyl Curvature 2-Form

Formalization of Sections 3.1–3.3 explicit graph-weight expansions from Moshayedi and Musio
(`arXiv:1912.08742v2`): the symplectic star product `P(\mathsf{T}\phi^*\pi)` (Eq. `(87)`) with
unitality, Poisson-bracket limit, and all-orders associativity for constant bivectors; the deformed
Grothendieck connection `A(R, \mathsf{T}\phi^*\pi)` (Eqs. `(90)`, `(91)`, and `(97)`); and the Weyl
curvature 2-form `F(R, R, \mathsf{T}\phi^*\pi)` (Eqs. `(93)` and `(98)`).

## Main declarations

- **Bivector contractions & pullback (Section 3.1)**: `iterPDerivFin`, `pullbackBivector`,
  `pullbackBivector_skew`, `smoothPullback_const`, `bivectorContract`, `bivectorContract_succ`,
  `bivectorContract_skew`.
- **Symplectic star product (Section 3.1)**: `symplecticStarTerm`,
  `symplecticStarTerm_eq_lambdaWeight`, `symplecticStar`, `symplecticStar_one_left`,
  `symplecticStar_one_right`, `symplecticStar_X_mul_left`, `symplecticStar_X_mul_right`,
  `coeff_one_symplecticStar_sub`, `sum_symplecticStarTerm_assoc`, `symplecticStar_assoc_const`.
- **Deformed Grothendieck connection (Section 3.2)**: `deformedConnTerm`,
  `deformedConnTerm_eq_formula`, `deformedConnTerm_zero`, `deformedConnTerm_odd`, `baseDerivPS`,
  `deformedConn`, `coeff_zero_deformedConn`, `coeff_odd_deformedConn_C`.
- **Weyl curvature 2-form (Section 3.3)**: `weylCurvTerm`, `weylCurvTerm_eq_formula`,
  `weylCurvTerm_even`, `weylCurvTerm_one`, `weylCurvTerm_skew`, `weylCurv`, `weylCurv_skew`,
  `coeff_even_weylCurv`.

## Source correspondence

Corresponds to `Kontsevich_weights.tex` (`arXiv:1912.08742v2`):
- Section 3.1 (`\label{star product explicit}`, Eq. `(87)`): `pullbackBivector`,
  `symplecticStarTerm`, `symplecticStar`, `symplecticStar_assoc_const`.
- Section 3.2 (`\label{deformed Grothendieck explicit}`, Eqs. `(90)`–`(91)`, and Section 3.4
  Eq. `(97)`): `deformedConnTerm`, `deformedConn`, `deformedConnTerm_odd`.
- Section 3.3 (`\label{Weyl curvature explicit}`, Eq. `(93)`, and Section 3.4 Eq. `(98)`):
  `weylCurvTerm`, `weylCurv`, `weylCurvTerm_even`, `weylCurvTerm_one`, `weylCurvTerm_skew`.

## Formalization notes

None for these explicit formulas.
-/

public section

noncomputable section

namespace Papers.arxiv_1912_08742

open MvPowerSeries

/-! ### 1. Multi-Index Formal Derivatives and Bivector Contractions -/

section Contractions
variable {ι : Type*}

/-- Iterated formal partial derivative indexed by `I : Fin n → ι`. -/
def iterPDerivFin (n : ℕ) (I : Fin n → ι) (σ : MvPowerSeries ι ℝ) : MvPowerSeries ι ℝ :=
  iterPDeriv (List.ofFn I) σ

@[simp] theorem iterPDerivFin_zero (I : Fin 0 → ι) (σ : MvPowerSeries ι ℝ) :
    iterPDerivFin 0 I σ = σ := by rfl

theorem iterPDerivFin_succ (n : ℕ) (I : Fin (n + 1) → ι) (σ : MvPowerSeries ι ℝ) :
    iterPDerivFin (n + 1) I σ =
      pderiv (R := ℝ) (I 0) (iterPDerivFin n (Fin.tail I) σ) := by
  rw [iterPDerivFin, List.ofFn_succ, iterPDeriv_cons]; rfl

theorem iterPDerivFin_cons (n : ℕ) (i : ι) (I : Fin n → ι) (σ : MvPowerSeries ι ℝ) :
    iterPDerivFin (n + 1) (Fin.cons i I) σ = pderiv (R := ℝ) i (iterPDerivFin n I σ) := by
  rw [iterPDerivFin_succ]; simp

theorem iterPDerivFin_add (n : ℕ) (I : Fin n → ι) (σ τ : MvPowerSeries ι ℝ) :
    iterPDerivFin n I (σ + τ) = iterPDerivFin n I σ + iterPDerivFin n I τ := by
  rw [iterPDerivFin, iterPDeriv_add]; rfl

theorem iterPDerivFin_smul (n : ℕ) (I : Fin n → ι) (c : ℝ) (σ : MvPowerSeries ι ℝ) :
    iterPDerivFin n I (c • σ) = c • iterPDerivFin n I σ := by
  rw [iterPDerivFin, iterPDeriv_smul]; rfl

theorem iterPDerivFin_C {n : ℕ} (hn : n ≠ 0) (I : Fin n → ι) (c : ℝ) :
    iterPDerivFin n I (C c) = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [iterPDerivFin, iterPDeriv_C (by simp)]

@[simp] theorem iterPDerivFin_zero_arg (n : ℕ) (I : Fin n → ι) :
    iterPDerivFin n I 0 = 0 := by
  induction n with
  | zero => rfl
  | succ m ih => rw [iterPDerivFin_succ, ih (Fin.tail I), map_zero]

theorem iterPDerivFin_C_mul (n : ℕ) (I : Fin n → ι) (c : ℝ) (σ : MvPowerSeries ι ℝ) :
    iterPDerivFin n I (C c * σ) = C c * iterPDerivFin n I σ := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [iterPDerivFin_succ, iterPDerivFin_succ, ih (Fin.tail I), Derivation.leibniz, pderiv_C,
      smul_zero, add_zero, smul_eq_mul]

theorem pderiv_iterPDerivFin (n : ℕ) (I : Fin n → ι) (k : ι) (σ : MvPowerSeries ι ℝ) :
    pderiv (R := ℝ) k (iterPDerivFin n I σ) = iterPDerivFin n I (pderiv (R := ℝ) k σ) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterPDerivFin_succ, iterPDerivFin_succ, pderiv_comm, ih]

section
variable [Fintype ι] [DecidableEq ι]

/-- Pullback Poisson bivector `(\mathsf{T}\phi^*_x \pi)^{ij}` defined via `(∂φ/∂y)⁻¹` and
`smoothPullback φ`. -/
def pullbackBivector (φ : FormalExpMap ι) (π : (ι → ℝ) → ι → ι → ℝ) (x : ι → ℝ) (i j : ι) :
    MvPowerSeries ι ℝ :=
  ∑ a : ι, ∑ b : ι, fiberJacobianInv φ x i a * fiberJacobianInv φ x j b *
    smoothPullback φ (fun y ↦ π y a b) x

theorem pullbackBivector_def (φ : FormalExpMap ι) (π : (ι → ℝ) → ι → ι → ℝ) (x : ι → ℝ)
    (i j : ι) :
    pullbackBivector φ π x i j = ∑ a : ι, ∑ b : ι, fiberJacobianInv φ x i a *
      fiberJacobianInv φ x j b * smoothPullback φ (fun y ↦ π y a b) x := by rfl

theorem pullbackBivector_skew (φ : FormalExpMap ι) {π : (ι → ℝ) → ι → ι → ℝ}
    (hπ : ∀ y a b, π y b a = -π y a b) (x : ι → ℝ) (i j : ι) :
    pullbackBivector φ π x j i = -pullbackBivector φ π x i j := by
  have hneg : ∀ (l : List ι) (f : (ι → ℝ) → ℝ) (z : ι → ℝ),
      iterBaseDeriv l (fun y ↦ -f y) z = -iterBaseDeriv l f z := by
    intro l f z; induction l generalizing z with
    | nil => rfl
    | cons r t ih =>
      simp only [iterBaseDeriv_cons, baseScalarDeriv_apply]
      rw [show (iterBaseDeriv t fun y ↦ -f y) = -iterBaseDeriv t f from funext (ih ·),
        fderiv_neg, neg_apply]
  rw [pullbackBivector_def, pullbackBivector_def, Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hs : smoothPullback φ (fun y ↦ π y b a) x = -smoothPullback φ (fun y ↦ π y a b) x := by
    have ha := hasSubst_centeredSeries φ x
    have hsm : smoothTaylor (fun y ↦ π y b a) x = -smoothTaylor (fun y ↦ π y a b) x := by
      ext α; simp only [coeff_smoothTaylor, map_neg]
      rw [show (fun y ↦ π y b a) = fun y ↦ -π y a b from funext (hπ · a b), hneg]; ring
    simp only [smoothPullback_def]
    rw [hsm, show -smoothTaylor (fun y ↦ π y a b) x =
        C (-1 : ℝ) * smoothTaylor (fun y ↦ π y a b) x by ext α; simp,
      subst_mul ha, subst_C, map_neg, map_one, neg_one_mul]
  rw [hs]; ring

theorem smoothPullback_const (φ : FormalExpMap ι) (c : ℝ) (x : ι → ℝ) :
    smoothPullback φ (fun _ ↦ c) x = C c := by
  simpa [polyPullback_C, show (fun y : ι → ℝ ↦ MvPolynomial.eval y (MvPolynomial.C c)) =
    fun _ ↦ c from funext fun _ ↦ by simp] using
    smoothPullback_eq_polyPullback φ (MvPolynomial.C c) x

end

section
variable [Fintype ι]

/-- `n`-th order bidifferential contraction along a bivector `P`. -/
def bivectorContract (n : ℕ) (P : ι → ι → MvPowerSeries ι ℝ)
    (σ τ : MvPowerSeries ι ℝ) : MvPowerSeries ι ℝ :=
  ∑ I : Fin n → ι, ∑ J : Fin n → ι,
    (∏ k : Fin n, P (I k) (J k)) * iterPDerivFin n I σ * iterPDerivFin n J τ

theorem bivectorContract_def (n : ℕ) (P : ι → ι → MvPowerSeries ι ℝ)
    (σ τ : MvPowerSeries ι ℝ) :
    bivectorContract n P σ τ = ∑ I : Fin n → ι, ∑ J : Fin n → ι,
      (∏ k : Fin n, P (I k) (J k)) * iterPDerivFin n I σ * iterPDerivFin n J τ := by rfl

@[simp] theorem bivectorContract_zero (P : ι → ι → MvPowerSeries ι ℝ)
    (σ τ : MvPowerSeries ι ℝ) : bivectorContract 0 P σ τ = σ * τ := by
  simp [bivectorContract_def]

theorem bivectorContract_one (P : ι → ι → MvPowerSeries ι ℝ)
    (σ τ : MvPowerSeries ι ℝ) :
    bivectorContract 1 P σ τ = ∑ i : ι, ∑ j : ι,
      P i j * pderiv (R := ℝ) i σ * pderiv (R := ℝ) j τ := by
  rw [bivectorContract_def]
  rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) ι) _
      (fun i ↦ ∑ J : Fin 1 → ι, (∏ k : Fin 1, P i (J k)) *
        iterPDerivFin 1 (fun _ ↦ i) σ * iterPDerivFin 1 J τ) (fun I ↦ by
      have hI : I = fun _ ↦ (Equiv.funUnique (Fin 1) ι) I :=
        funext fun k ↦ congrArg I (Subsingleton.elim k 0)
      conv_lhs => rw [hI])]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) ι) _
      (fun j ↦ P i j * pderiv (R := ℝ) i σ * pderiv (R := ℝ) j τ) (fun J ↦ by
      have hJ : J = fun _ ↦ (Equiv.funUnique (Fin 1) ι) J :=
        funext fun k ↦ congrArg J (Subsingleton.elim k 0)
      conv_lhs => rw [hJ]
      simp [iterPDerivFin_succ])]

private def consFin {n : ℕ} (i : ι) (I : Fin n → ι) : Fin (n + 1) → ι := Fin.cons i I

theorem bivectorContract_succ (n : ℕ) (P : ι → ι → MvPowerSeries ι ℝ)
    (σ τ : MvPowerSeries ι ℝ) :
    bivectorContract (n + 1) P σ τ = ∑ i : ι, ∑ j : ι,
      P i j * bivectorContract n P (pderiv (R := ℝ) i σ) (pderiv (R := ℝ) j τ) := by
  rw [bivectorContract_def]
  let e : (Fin (n + 1) → ι) ≃ ι × (Fin n → ι) :=
    { toFun := fun I ↦ (I 0, Fin.tail I)
      invFun := fun p ↦ consFin p.1 p.2
      left_inv := fun I ↦ by simp [consFin]
      right_inv := fun ⟨i, I⟩ ↦ by simp [consFin] }
  rw [Fintype.sum_equiv e
      (fun I : Fin (n + 1) → ι ↦ ∑ J : Fin (n + 1) → ι, (∏ k : Fin (n + 1), P (I k) (J k)) *
        iterPDerivFin (n + 1) I σ * iterPDerivFin (n + 1) J τ)
      (fun p ↦ ∑ J : Fin (n + 1) → ι, (∏ k : Fin (n + 1), P (consFin p.1 p.2 k) (J k)) *
        iterPDerivFin (n + 1) (consFin p.1 p.2) σ * iterPDerivFin (n + 1) J τ)
      (fun I ↦ by simp only [e, Equiv.coe_fn_mk, consFin, Fin.cons_self_tail]),
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  rw [Fintype.sum_equiv e
      (fun J : Fin (n + 1) → ι ↦ ∑ I : Fin n → ι,
        (∏ k : Fin (n + 1), P (consFin i I k) (J k)) *
          iterPDerivFin (n + 1) (consFin i I) σ * iterPDerivFin (n + 1) J τ)
      (fun q ↦ ∑ I : Fin n → ι,
        (∏ k : Fin (n + 1), P (consFin i I k) (consFin q.1 q.2 k)) *
          iterPDerivFin (n + 1) (consFin i I) σ *
          iterPDerivFin (n + 1) (consFin q.1 q.2) τ)
      (fun J ↦ by simp only [e, Equiv.coe_fn_mk, consFin, Fin.cons_self_tail]),
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [bivectorContract_def, Finset.mul_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  simp only [consFin, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
  rw [iterPDerivFin_cons, iterPDerivFin_cons, pderiv_iterPDerivFin, pderiv_iterPDerivFin]; ring

theorem bivectorContract_add_left (n : ℕ) (P : ι → ι → MvPowerSeries ι ℝ)
    (σ₁ σ₂ τ : MvPowerSeries ι ℝ) :
    bivectorContract n P (σ₁ + σ₂) τ =
      bivectorContract n P σ₁ τ + bivectorContract n P σ₂ τ := by
  simp only [bivectorContract_def, iterPDerivFin_add, mul_add, add_mul, Finset.sum_add_distrib]

theorem bivectorContract_add_right (n : ℕ) (P : ι → ι → MvPowerSeries ι ℝ)
    (σ τ₁ τ₂ : MvPowerSeries ι ℝ) :
    bivectorContract n P σ (τ₁ + τ₂) =
      bivectorContract n P σ τ₁ + bivectorContract n P σ τ₂ := by
  simp only [bivectorContract_def, iterPDerivFin_add, mul_add, Finset.sum_add_distrib]

theorem bivectorContract_smul_left (n : ℕ) (P : ι → ι → MvPowerSeries ι ℝ)
    (c : ℝ) (σ τ : MvPowerSeries ι ℝ) :
    bivectorContract n P (c • σ) τ = c • bivectorContract n P σ τ := by
  simp only [bivectorContract_def, iterPDerivFin_smul, smul_mul_assoc, mul_smul_comm,
    Finset.smul_sum]

theorem bivectorContract_smul_right (n : ℕ) (P : ι → ι → MvPowerSeries ι ℝ)
    (c : ℝ) (σ τ : MvPowerSeries ι ℝ) :
    bivectorContract n P σ (c • τ) = c • bivectorContract n P σ τ := by
  simp only [bivectorContract_def, iterPDerivFin_smul, mul_smul_comm, Finset.smul_sum]

theorem bivectorContract_C_left {n : ℕ} (hn : n ≠ 0) (P : ι → ι → MvPowerSeries ι ℝ)
    (c : ℝ) (τ : MvPowerSeries ι ℝ) : bivectorContract n P (C c) τ = 0 := by
  simp [bivectorContract_def, iterPDerivFin_C hn]

theorem bivectorContract_C_right {n : ℕ} (hn : n ≠ 0) (P : ι → ι → MvPowerSeries ι ℝ)
    (σ : MvPowerSeries ι ℝ) (c : ℝ) : bivectorContract n P σ (C c) = 0 := by
  simp [bivectorContract_def, iterPDerivFin_C hn]

theorem bivectorContract_skew (n : ℕ) {P : ι → ι → MvPowerSeries ι ℝ}
    (hP : ∀ i j, P j i = -P i j) (σ τ : MvPowerSeries ι ℝ) :
    bivectorContract n P τ σ = (-1 : ℝ) ^ n • bivectorContract n P σ τ := by
  rw [bivectorContract_def, bivectorContract_def, Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  have hprod : (∏ k : Fin n, P (J k) (I k)) = ((-1 : ℝ) ^ n) • ∏ k : Fin n, P (I k) (J k) := by
    rw [Finset.prod_congr rfl fun k _ ↦ show P (J k) (I k) = C (-1 : ℝ) * P (I k) (J k) by
        rw [hP, map_neg, map_one, neg_one_mul],
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, ← map_pow, smul_eq_C_mul]
  rw [hprod, smul_mul_assoc, smul_mul_assoc]; congr 1; ring

theorem pderiv_bivectorContract_const (n : ℕ) (π₀ : ι → ι → ℝ) (k : ι)
    (σ τ : MvPowerSeries ι ℝ) :
    pderiv (R := ℝ) k (bivectorContract n (fun i j ↦ C (π₀ i j)) σ τ) =
      bivectorContract n (fun i j ↦ C (π₀ i j)) (pderiv (R := ℝ) k σ) τ +
        bivectorContract n (fun i j ↦ C (π₀ i j)) σ (pderiv (R := ℝ) k τ) := by
  induction n generalizing σ τ with
  | zero =>
    simp only [bivectorContract_zero, Derivation.leibniz, smul_eq_mul]; ring
  | succ n ih =>
    simp only [bivectorContract_succ, map_sum, Derivation.leibniz, pderiv_C, mul_zero,
      smul_eq_mul, ih, mul_add, add_zero, Finset.sum_add_distrib]
    have hL : (∑ i : ι, ∑ j : ι, C (π₀ i j) * bivectorContract n (fun i j ↦ C (π₀ i j))
          (pderiv (R := ℝ) k (pderiv (R := ℝ) i σ)) (pderiv (R := ℝ) j τ)) =
        ∑ i : ι, ∑ j : ι, C (π₀ i j) * bivectorContract n (fun i j ↦ C (π₀ i j))
          (pderiv (R := ℝ) i (pderiv (R := ℝ) k σ)) (pderiv (R := ℝ) j τ) :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [pderiv_comm k i]
    have hR : (∑ i : ι, ∑ j : ι, C (π₀ i j) * bivectorContract n (fun i j ↦ C (π₀ i j))
          (pderiv (R := ℝ) i σ) (pderiv (R := ℝ) k (pderiv (R := ℝ) j τ))) =
        ∑ i : ι, ∑ j : ι, C (π₀ i j) * bivectorContract n (fun i j ↦ C (π₀ i j))
          (pderiv (R := ℝ) i σ) (pderiv (R := ℝ) j (pderiv (R := ℝ) k τ)) :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [pderiv_comm k j]
    rw [hL, hR]

end
end Contractions

/-! ### 2. Symplectic Star Product (Section 3.1) -/

section StarProduct
variable {ι : Type*} [Fintype ι]

/-- Degree-`n` coefficient bidifferential operator of `symplecticStar` (Section 3.1, Eq. `(87)`). -/
def symplecticStarTerm (n : ℕ) (P : ι → ι → MvPowerSeries ι ℝ)
    (σ τ : MvPowerSeries ι ℝ) : MvPowerSeries ι ℝ :=
  ((2 : ℝ) ^ (2 * n) * (n.factorial : ℝ))⁻¹ • bivectorContract n P σ τ

theorem symplecticStarTerm_def (n : ℕ) (P : ι → ι → MvPowerSeries ι ℝ)
    (σ τ : MvPowerSeries ι ℝ) :
    symplecticStarTerm n P σ τ =
      ((2 : ℝ) ^ (2 * n) * (n.factorial : ℝ))⁻¹ • bivectorContract n P σ τ := by rfl

/-- Identification of the `n`-th star-product weight factor with `w_{\Lambda_n} / (2^n n!)`. -/
theorem symplecticStarTerm_eq_lambdaWeight (n : ℕ) (P : ι → ι → MvPowerSeries ι ℝ)
    (σ τ : MvPowerSeries ι ℝ) :
    (lambdaWeight n / ((2 : ℝ) ^ n * (n.factorial : ℝ))) • bivectorContract n P σ τ =
      symplecticStarTerm n P σ τ := by
  rw [symplecticStarTerm_def, lambdaWeight_eq]; congr 1
  rw [show 2 * n = n + n by omega, pow_add]; field_simp

@[simp] theorem symplecticStarTerm_zero (P : ι → ι → MvPowerSeries ι ℝ)
    (σ τ : MvPowerSeries ι ℝ) : symplecticStarTerm 0 P σ τ = σ * τ := by
  simp [symplecticStarTerm_def]

/-- Symplectic star product `σ ⋆ τ` on `PowerSeries (MvPowerSeries ι ℝ)` (Section 3.1). -/
def symplecticStar (P : ι → ι → MvPowerSeries ι ℝ)
    (σ τ : PowerSeries (MvPowerSeries ι ℝ)) : PowerSeries (MvPowerSeries ι ℝ) :=
  PowerSeries.mk fun n ↦
    ∑ p ∈ Finset.antidiagonal n, ∑ q ∈ Finset.antidiagonal p.2,
      symplecticStarTerm p.1 P (PowerSeries.coeff q.1 σ) (PowerSeries.coeff q.2 τ)

theorem symplecticStar_def (P : ι → ι → MvPowerSeries ι ℝ)
    (σ τ : PowerSeries (MvPowerSeries ι ℝ)) :
    symplecticStar P σ τ = PowerSeries.mk fun n ↦
      ∑ p ∈ Finset.antidiagonal n, ∑ q ∈ Finset.antidiagonal p.2,
        symplecticStarTerm p.1 P (PowerSeries.coeff q.1 σ) (PowerSeries.coeff q.2 τ) := by rfl

@[simp] theorem coeff_symplecticStar (P : ι → ι → MvPowerSeries ι ℝ)
    (σ τ : PowerSeries (MvPowerSeries ι ℝ)) (n : ℕ) :
    PowerSeries.coeff n (symplecticStar P σ τ) =
      ∑ p ∈ Finset.antidiagonal n, ∑ q ∈ Finset.antidiagonal p.2,
        symplecticStarTerm p.1 P (PowerSeries.coeff q.1 σ) (PowerSeries.coeff q.2 τ) := by
  rw [symplecticStar_def, PowerSeries.coeff_mk]

theorem coeff_zero_symplecticStar (P : ι → ι → MvPowerSeries ι ℝ)
    (σ τ : PowerSeries (MvPowerSeries ι ℝ)) :
    PowerSeries.coeff 0 (symplecticStar P σ τ) =
      PowerSeries.coeff 0 σ * PowerSeries.coeff 0 τ := by
  simp

theorem coeff_symplecticStar_C (P : ι → ι → MvPowerSeries ι ℝ)
    (σ τ : MvPowerSeries ι ℝ) (n : ℕ) :
    PowerSeries.coeff n (symplecticStar P (PowerSeries.C σ) (PowerSeries.C τ)) =
      symplecticStarTerm n P σ τ := by
  rw [coeff_symplecticStar]
  refine (Finset.sum_eq_single (n, 0) ?_ ?_).trans ?_
  · rintro ⟨a, b⟩ hab hne
    have hb : b ≠ 0 := fun hb0 ↦ by
      subst hb0; simp only [Finset.mem_antidiagonal, add_zero] at hab; exact hne (by simp [hab])
    refine Finset.sum_eq_zero fun q hq ↦ ?_
    have hq0 : q.1 ≠ 0 ∨ q.2 ≠ 0 := by have hadd := Finset.mem_antidiagonal.mp hq; omega
    rcases hq0 with hq1 | hq2
    · simp [PowerSeries.coeff_C_of_ne_zero hq1, symplecticStarTerm_def, bivectorContract_def]
    · simp [PowerSeries.coeff_C_of_ne_zero hq2, symplecticStarTerm_def, bivectorContract_def]
  · simp
  · simp

private lemma bivectorContract_one_left_ne_zero {n : ℕ} (hn : n ≠ 0)
    (P : ι → ι → MvPowerSeries ι ℝ) (τ : MvPowerSeries ι ℝ) :
    bivectorContract n P 1 τ = 0 := by
  rw [show (1 : MvPowerSeries ι ℝ) = C (1 : ℝ) from rfl]
  exact bivectorContract_C_left hn P 1 τ

private lemma bivectorContract_one_right_ne_zero {n : ℕ} (hn : n ≠ 0)
    (P : ι → ι → MvPowerSeries ι ℝ) (σ : MvPowerSeries ι ℝ) :
    bivectorContract n P σ 1 = 0 := by
  rw [show (1 : MvPowerSeries ι ℝ) = C (1 : ℝ) from rfl]
  exact bivectorContract_C_right hn P σ 1

@[simp] theorem symplecticStar_one_left (P : ι → ι → MvPowerSeries ι ℝ)
    (τ : PowerSeries (MvPowerSeries ι ℝ)) : symplecticStar P 1 τ = τ := by
  apply PowerSeries.ext; intro n
  rw [coeff_symplecticStar]
  refine (Finset.sum_eq_single (0, n) ?_ ?_).trans ?_
  · rintro ⟨k, m⟩ hkm hne
    have hk : k ≠ 0 := fun hk0 ↦ hne (by subst hk0; simp_all)
    refine Finset.sum_eq_zero fun q _ ↦ ?_
    by_cases hq1 : q.1 = 0
    · simp [hq1, PowerSeries.coeff_one, symplecticStarTerm_def,
        bivectorContract_one_left_ne_zero hk]
    · simp [PowerSeries.coeff_one, hq1, symplecticStarTerm_def, bivectorContract_def]
  · simp
  · rw [Finset.sum_eq_single (0, n)]
    · simp [PowerSeries.coeff_one]
    · rintro ⟨a, b⟩ hab hne
      have ha : a ≠ 0 := fun ha0 ↦ hne (by subst ha0; simp_all)
      simp [PowerSeries.coeff_one, ha]
    · simp

@[simp] theorem symplecticStar_one_right (P : ι → ι → MvPowerSeries ι ℝ)
    (σ : PowerSeries (MvPowerSeries ι ℝ)) : symplecticStar P σ 1 = σ := by
  apply PowerSeries.ext; intro n
  rw [coeff_symplecticStar]
  refine (Finset.sum_eq_single (0, n) ?_ ?_).trans ?_
  · rintro ⟨k, m⟩ hkm hne
    have hk : k ≠ 0 := fun hk0 ↦ hne (by subst hk0; simp_all)
    refine Finset.sum_eq_zero fun q _ ↦ ?_
    by_cases hq2 : q.2 = 0
    · simp [hq2, PowerSeries.coeff_one, symplecticStarTerm_def,
        bivectorContract_one_right_ne_zero hk]
    · simp [PowerSeries.coeff_one, hq2, symplecticStarTerm_def, bivectorContract_def]
  · simp
  · rw [Finset.sum_eq_single (n, 0)]
    · simp [PowerSeries.coeff_one]
    · rintro ⟨a, b⟩ hab hne
      have hb : b ≠ 0 := fun hb0 ↦ hne (by subst hb0; simp_all)
      simp [PowerSeries.coeff_one, hb]
    · simp

theorem symplecticStar_add_left (P : ι → ι → MvPowerSeries ι ℝ)
    (σ₁ σ₂ τ : PowerSeries (MvPowerSeries ι ℝ)) :
    symplecticStar P (σ₁ + σ₂) τ = symplecticStar P σ₁ τ + symplecticStar P σ₂ τ := by
  apply PowerSeries.ext; intro n
  simp only [coeff_symplecticStar, map_add, symplecticStarTerm_def, bivectorContract_add_left,
    smul_add, Finset.sum_add_distrib]

theorem symplecticStar_add_right (P : ι → ι → MvPowerSeries ι ℝ)
    (σ τ₁ τ₂ : PowerSeries (MvPowerSeries ι ℝ)) :
    symplecticStar P σ (τ₁ + τ₂) = symplecticStar P σ τ₁ + symplecticStar P σ τ₂ := by
  apply PowerSeries.ext; intro n
  simp only [coeff_symplecticStar, map_add, symplecticStarTerm_def, bivectorContract_add_right,
    smul_add, Finset.sum_add_distrib]

theorem symplecticStar_smul_left (P : ι → ι → MvPowerSeries ι ℝ)
    (c : ℝ) (σ τ : PowerSeries (MvPowerSeries ι ℝ)) :
    symplecticStar P (c • σ) τ = c • symplecticStar P σ τ := by
  apply PowerSeries.ext; intro n
  simp only [coeff_symplecticStar, PowerSeries.coeff_smul, symplecticStarTerm_def,
    bivectorContract_smul_left, smul_comm _ c, Finset.smul_sum]

theorem symplecticStar_smul_right (P : ι → ι → MvPowerSeries ι ℝ)
    (c : ℝ) (σ τ : PowerSeries (MvPowerSeries ι ℝ)) :
    symplecticStar P σ (c • τ) = c • symplecticStar P σ τ := by
  apply PowerSeries.ext; intro n
  simp only [coeff_symplecticStar, PowerSeries.coeff_smul, symplecticStarTerm_def,
    bivectorContract_smul_right, smul_comm _ c, Finset.smul_sum]

@[simp] theorem symplecticStar_zero_left (P : ι → ι → MvPowerSeries ι ℝ)
    (τ : PowerSeries (MvPowerSeries ι ℝ)) : symplecticStar P 0 τ = 0 := by
  simpa using symplecticStar_smul_left P 0 0 τ

@[simp] theorem symplecticStar_zero_right (P : ι → ι → MvPowerSeries ι ℝ)
    (σ : PowerSeries (MvPowerSeries ι ℝ)) : symplecticStar P σ 0 = 0 := by
  simpa using symplecticStar_smul_right P 0 σ 0

omit [Fintype ι] in
private lemma sum_antidiagonal_double (n : ℕ) (f : ℕ → ℕ → ℕ → MvPowerSeries ι ℝ) :
    (∑ p ∈ Finset.antidiagonal n, ∑ q ∈ Finset.antidiagonal p.2, f p.1 q.1 q.2) =
      ∑ k ∈ Finset.range (n + 1), ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1),
        if k + a + b = n then f k a b else 0 := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun k r ↦ ∑ q ∈ Finset.antidiagonal r,
    f k q.1 q.2)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkm : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ]
  have ha_eq : ∀ a ∈ Finset.range (n - k + 1), f k a (n - k - a) =
      ∑ b ∈ Finset.range (n + 1), if k + a + b = n then f k a b else 0 := fun a ha ↦ by
    have hak : a ≤ n - k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    rw [Finset.sum_eq_single (n - k - a)]
    · rw [ite_eq_left (by omega)]
    · intro b _ hne; rw [ite_eq_right (by omega)]
    · intro hmem; exfalso; exact hmem (Finset.mem_range.mpr (by omega))
  rw [Finset.sum_congr rfl ha_eq]; symm
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (n + 1)) (· < n - k + 1)]
  have hrest : (∑ a ∈ (Finset.range (n + 1)).filter (fun a ↦ ¬ a < n - k + 1),
      ∑ b ∈ Finset.range (n + 1), if k + a + b = n then f k a b else 0) = 0 :=
    Finset.sum_eq_zero fun a ha ↦ Finset.sum_eq_zero fun b _ ↦ by
      simp only [Finset.mem_filter] at ha; rw [ite_eq_right (by omega)]
  rw [hrest, add_zero, show (Finset.range (n + 1)).filter (· < n - k + 1) =
    Finset.range (n - k + 1) by ext x; simp only [Finset.mem_filter, Finset.mem_range]; omega]

omit [Fintype ι] in
private lemma coeff_X_mul_ps (f : PowerSeries (MvPowerSeries ι ℝ)) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.X * f) =
      if n = 0 then 0 else PowerSeries.coeff (n - 1) f := by
  cases n with
  | zero => simp [PowerSeries.coeff_mul, PowerSeries.coeff_X]
  | succ m =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    rw [PowerSeries.coeff_mul, Finset.sum_eq_single (1, m)]
    · simp
    · rintro ⟨a, b⟩ hab hne
      have ha : a ≠ 1 := fun ha1 ↦ hne (by
        subst ha1; simp only [Finset.mem_antidiagonal] at hab; exact Prod.ext rfl (by omega))
      simp [PowerSeries.coeff_X, ha]
    · simp [Finset.mem_antidiagonal, add_comm]

theorem symplecticStar_X_mul_left (P : ι → ι → MvPowerSeries ι ℝ)
    (σ τ : PowerSeries (MvPowerSeries ι ℝ)) :
    symplecticStar P (PowerSeries.X * σ) τ = PowerSeries.X * symplecticStar P σ τ := by
  apply PowerSeries.ext; intro n
  cases n with
  | zero => simp [coeff_symplecticStar, coeff_X_mul_ps, symplecticStarTerm_def]
  | succ m =>
    rw [coeff_X_mul_ps]; simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel, coeff_symplecticStar]
    simp_rw [coeff_X_mul_ps]
    rw [sum_antidiagonal_double (m + 1) (fun k a b ↦
      symplecticStarTerm k P (if a = 0 then 0 else PowerSeries.coeff (a - 1) σ)
        (PowerSeries.coeff b τ)),
      sum_antidiagonal_double m (fun k a b ↦
        symplecticStarTerm k P (PowerSeries.coeff a σ) (PowerSeries.coeff b τ))]
    rw [Finset.sum_range_succ]
    have hlast_k : (∑ a ∈ Finset.range (m + 1 + 1), ∑ b ∈ Finset.range (m + 1 + 1),
        if m + 1 + a + b = m + 1 then symplecticStarTerm (m + 1) P
          (if a = 0 then 0 else PowerSeries.coeff (a - 1) σ) (PowerSeries.coeff b τ) else 0) = 0 :=
      Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ by
        by_cases ha : a = 0
        · subst ha; simp [symplecticStarTerm_def, bivectorContract_def]
        · rw [ite_eq_right (by omega)]
    rw [hlast_k, add_zero]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_range_succ']
    have h0 : (∑ b ∈ Finset.range (m + 1 + 1), if k + 0 + b = m + 1 then
        symplecticStarTerm k P (if (0 : ℕ) = 0 then 0 else PowerSeries.coeff (0 - 1) σ)
          (PowerSeries.coeff b τ) else 0) = 0 :=
      Finset.sum_eq_zero fun b _ ↦ by simp [symplecticStarTerm_def, bivectorContract_def]
    rw [h0, add_zero]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_range_succ]
    have hlast : (if k + (a + 1) + (m + 1) = m + 1 then symplecticStarTerm k P
        (if a + 1 = 0 then 0 else PowerSeries.coeff (a + 1 - 1) σ)
        (PowerSeries.coeff (m + 1) τ) else 0) = 0 := ite_eq_right (by omega)
    rw [hlast, add_zero]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    by_cases h : k + a + b = m <;> simp [h, show k + (a + 1) + b = m + 1 ↔ k + a + b = m by omega]

theorem symplecticStar_X_mul_right (P : ι → ι → MvPowerSeries ι ℝ)
    (σ τ : PowerSeries (MvPowerSeries ι ℝ)) :
    symplecticStar P σ (PowerSeries.X * τ) = PowerSeries.X * symplecticStar P σ τ := by
  apply PowerSeries.ext; intro n
  cases n with
  | zero => simp [coeff_symplecticStar, coeff_X_mul_ps, symplecticStarTerm_def]
  | succ m =>
    rw [coeff_X_mul_ps]; simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel, coeff_symplecticStar]
    simp_rw [coeff_X_mul_ps]
    rw [sum_antidiagonal_double (m + 1) (fun k a b ↦
      symplecticStarTerm k P (PowerSeries.coeff a σ)
        (if b = 0 then 0 else PowerSeries.coeff (b - 1) τ)),
      sum_antidiagonal_double m (fun k a b ↦
        symplecticStarTerm k P (PowerSeries.coeff a σ) (PowerSeries.coeff b τ))]
    rw [Finset.sum_range_succ]
    have hlast_k : (∑ a ∈ Finset.range (m + 1 + 1), ∑ b ∈ Finset.range (m + 1 + 1),
        if m + 1 + a + b = m + 1 then symplecticStarTerm (m + 1) P
          (PowerSeries.coeff a σ) (if b = 0 then 0 else PowerSeries.coeff (b - 1) τ) else 0) =
        0 :=
      Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ by
        by_cases hb : b = 0
        · subst hb; simp [symplecticStarTerm_def, bivectorContract_def]
        · rw [ite_eq_right (by omega)]
    rw [hlast_k, add_zero]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_range_succ]
    have hlast_a : (∑ b ∈ Finset.range (m + 1 + 1), if k + (m + 1) + b = m + 1 then
        symplecticStarTerm k P (PowerSeries.coeff (m + 1) σ)
          (if b = 0 then 0 else PowerSeries.coeff (b - 1) τ) else 0) = 0 :=
      Finset.sum_eq_zero fun b _ ↦ by
        by_cases hb : b = 0
        · subst hb; simp [symplecticStarTerm_def, bivectorContract_def]
        · rw [ite_eq_right (by omega)]
    rw [hlast_a, add_zero]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_range_succ']
    have h0 : (if k + a + 0 = m + 1 then symplecticStarTerm k P (PowerSeries.coeff a σ)
        (if (0 : ℕ) = 0 then 0 else PowerSeries.coeff (0 - 1) τ) else 0) = 0 := by
      simp [symplecticStarTerm_def, bivectorContract_def]
    rw [h0, add_zero]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    by_cases h : k + a + b = m <;> simp [h, show k + a + (b + 1) = m + 1 ↔ k + a + b = m by omega]

/-- First-order commutator of `symplecticStar` recovers the Poisson bracket (`[σ, τ]_⋆ / ħ` at
order `ħ^0`). -/
theorem coeff_one_symplecticStar_sub {P : ι → ι → MvPowerSeries ι ℝ}
    (hP : ∀ i j, P j i = -P i j) (σ τ : PowerSeries (MvPowerSeries ι ℝ)) :
    PowerSeries.coeff 1 (symplecticStar P σ τ - symplecticStar P τ σ) =
      (1 / 2 : ℝ) • ∑ i : ι, ∑ j : ι, P i j * pderiv (R := ℝ) i (PowerSeries.coeff 0 σ) *
        pderiv (R := ℝ) j (PowerSeries.coeff 0 τ) := by
  have ha1 : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := by decide
  simp only [map_sub, coeff_symplecticStar, ha1, Finset.Nat.antidiagonal_zero,
    Finset.sum_pair (by decide : (0, 1) ≠ (1, 0)), Finset.sum_singleton, symplecticStarTerm_zero]
  simp only [symplecticStarTerm_def, mul_one, Nat.cast_one, Nat.factorial_one,
    show (2 : ℝ) ^ (2 * 1) * 1 = 4 by norm_num]
  have hskew : bivectorContract 1 P (PowerSeries.coeff 0 τ) (PowerSeries.coeff 0 σ) =
      -bivectorContract 1 P (PowerSeries.coeff 0 σ) (PowerSeries.coeff 0 τ) := by
    simpa using bivectorContract_skew 1 hP (PowerSeries.coeff 0 σ) (PowerSeries.coeff 0 τ)
  have hcomm : PowerSeries.coeff 0 σ * PowerSeries.coeff 1 τ +
      PowerSeries.coeff 1 σ * PowerSeries.coeff 0 τ =
      PowerSeries.coeff 0 τ * PowerSeries.coeff 1 σ +
        PowerSeries.coeff 1 τ * PowerSeries.coeff 0 σ := by ring
  have hdiff : ((PowerSeries.coeff 0 σ * PowerSeries.coeff 1 τ +
          PowerSeries.coeff 1 σ * PowerSeries.coeff 0 τ) +
        (4 : ℝ)⁻¹ • bivectorContract 1 P (PowerSeries.coeff 0 σ) (PowerSeries.coeff 0 τ)) -
       ((PowerSeries.coeff 0 τ * PowerSeries.coeff 1 σ +
          PowerSeries.coeff 1 τ * PowerSeries.coeff 0 σ) +
        (4 : ℝ)⁻¹ • (-bivectorContract 1 P (PowerSeries.coeff 0 σ) (PowerSeries.coeff 0 τ))) =
      (2⁻¹ : ℝ) • bivectorContract 1 P (PowerSeries.coeff 0 σ) (PowerSeries.coeff 0 τ) := by
    rw [hcomm, smul_neg]
    calc _ = (4 : ℝ)⁻¹ • bivectorContract 1 P (PowerSeries.coeff 0 σ) (PowerSeries.coeff 0 τ) +
          (4 : ℝ)⁻¹ • bivectorContract 1 P (PowerSeries.coeff 0 σ)
            (PowerSeries.coeff 0 τ) := by abel
      _ = (2⁻¹ : ℝ) • bivectorContract 1 P (PowerSeries.coeff 0 σ) (PowerSeries.coeff 0 τ) := by
          rw [← add_smul, show (4 : ℝ)⁻¹ + (4 : ℝ)⁻¹ = (2⁻¹ : ℝ) by norm_num]
  calc _ = (2⁻¹ : ℝ) • bivectorContract 1 P (PowerSeries.coeff 0 σ) (PowerSeries.coeff 0 τ) := by
        rw [hskew]; exact hdiff
    _ = _ := by rw [bivectorContract_one, one_div]

section AssocConst
private abbrev TriFn (ι : Type*) :=
  MvPowerSeries ι ℝ → MvPowerSeries ι ℝ → MvPowerSeries ι ℝ → MvPowerSeries ι ℝ

private def p12Op (π₀ : ι → ι → ℝ) : Module.End ℝ (TriFn ι) where
  toFun F σ τ ρ :=
    ∑ i : ι, ∑ j : ι, C (π₀ i j) * F (pderiv (R := ℝ) i σ) (pderiv (R := ℝ) j τ) ρ
  map_add' F G := by ext σ τ ρ α; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c F := by ext σ τ ρ α; simp [smul_eq_C_mul, mul_left_comm, Finset.mul_sum]

private def p23Op (π₀ : ι → ι → ℝ) : Module.End ℝ (TriFn ι) where
  toFun F σ τ ρ :=
    ∑ i : ι, ∑ j : ι, C (π₀ i j) * F σ (pderiv (R := ℝ) i τ) (pderiv (R := ℝ) j ρ)
  map_add' F G := by ext σ τ ρ α; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c F := by ext σ τ ρ α; simp [smul_eq_C_mul, mul_left_comm, Finset.mul_sum]

private def p13Op (π₀ : ι → ι → ℝ) : Module.End ℝ (TriFn ι) where
  toFun F σ τ ρ :=
    ∑ i : ι, ∑ j : ι, C (π₀ i j) * F (pderiv (R := ℝ) i σ) τ (pderiv (R := ℝ) j ρ)
  map_add' F G := by ext σ τ ρ α; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c F := by ext σ τ ρ α; simp [smul_eq_C_mul, mul_left_comm, Finset.mul_sum]

private lemma sum4_swap_pairs {α : Type*} [AddCommMonoid α] (f : ι → ι → ι → ι → α) :
    (∑ i : ι, ∑ j : ι, ∑ u : ι, ∑ v : ι, f i j u v) =
      ∑ u : ι, ∑ v : ι, ∑ i : ι, ∑ j : ι, f i j u v := by
  have h1 : ∀ i : ι, (∑ j : ι, ∑ u : ι, ∑ v : ι, f i j u v) =
      ∑ u : ι, ∑ v : ι, ∑ j : ι, f i j u v := fun i ↦ by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_comm
  simp_rw [h1]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_comm

private lemma commute_p12_p23 (π₀ : ι → ι → ℝ) : Commute (p12Op π₀) (p23Op π₀) := by
  apply LinearMap.ext; intro F; funext σ τ ρ
  change (∑ i : ι, ∑ j : ι, C (π₀ i j) * ∑ u : ι, ∑ v : ι, C (π₀ u v) *
      F (pderiv (R := ℝ) i σ) (pderiv (R := ℝ) u (pderiv (R := ℝ) j τ)) (pderiv (R := ℝ) v ρ)) =
    ∑ u : ι, ∑ v : ι, C (π₀ u v) * ∑ i : ι, ∑ j : ι, C (π₀ i j) *
      F (pderiv (R := ℝ) i σ) (pderiv (R := ℝ) j (pderiv (R := ℝ) u τ)) (pderiv (R := ℝ) v ρ)
  simp_rw [Finset.mul_sum]; rw [sum4_swap_pairs]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [pderiv_comm u j, mul_left_comm]

private lemma commute_p12_p13 (π₀ : ι → ι → ℝ) : Commute (p12Op π₀) (p13Op π₀) := by
  apply LinearMap.ext; intro F; funext σ τ ρ
  change (∑ i : ι, ∑ j : ι, C (π₀ i j) * ∑ u : ι, ∑ v : ι, C (π₀ u v) *
      F (pderiv (R := ℝ) u (pderiv (R := ℝ) i σ)) (pderiv (R := ℝ) j τ) (pderiv (R := ℝ) v ρ)) =
    ∑ u : ι, ∑ v : ι, C (π₀ u v) * ∑ i : ι, ∑ j : ι, C (π₀ i j) *
      F (pderiv (R := ℝ) i (pderiv (R := ℝ) u σ)) (pderiv (R := ℝ) j τ) (pderiv (R := ℝ) v ρ)
  simp_rw [Finset.mul_sum]; rw [sum4_swap_pairs]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [pderiv_comm u i, mul_left_comm]

private lemma commute_p23_p13 (π₀ : ι → ι → ℝ) : Commute (p23Op π₀) (p13Op π₀) := by
  apply LinearMap.ext; intro F; funext σ τ ρ
  change (∑ i : ι, ∑ j : ι, C (π₀ i j) * ∑ u : ι, ∑ v : ι, C (π₀ u v) *
      F (pderiv (R := ℝ) u σ) (pderiv (R := ℝ) i τ) (pderiv (R := ℝ) v (pderiv (R := ℝ) j ρ))) =
    ∑ u : ι, ∑ v : ι, C (π₀ u v) * ∑ i : ι, ∑ j : ι, C (π₀ i j) *
      F (pderiv (R := ℝ) u σ) (pderiv (R := ℝ) i τ) (pderiv (R := ℝ) j (pderiv (R := ℝ) v ρ))
  simp_rw [Finset.mul_sum]; rw [sum4_swap_pairs]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [pderiv_comm v j, mul_left_comm]

private def mul3Fn : TriFn ι := fun σ τ ρ ↦ σ * τ * ρ

private lemma p12Op_pow_mul3 (π₀ : ι → ι → ℝ) (q : ℕ) (σ τ ρ : MvPowerSeries ι ℝ) :
    ((p12Op π₀ ^ q) (mul3Fn : TriFn ι)) σ τ ρ =
      bivectorContract q (fun i j ↦ C (π₀ i j)) σ τ * ρ := by
  induction q generalizing σ τ ρ with
  | zero => simp [mul3Fn]
  | succ q ih =>
    rw [pow_succ', mul_apply_eq_comp]
    change ∑ i : ι, ∑ j : ι, C (π₀ i j) *
        ((p12Op π₀ ^ q) (mul3Fn : TriFn ι)) (pderiv (R := ℝ) i σ) (pderiv (R := ℝ) j τ) ρ = _
    simp_rw [ih]; rw [bivectorContract_succ, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ by rw [mul_assoc]

private lemma p23Op_pow_mul3 (π₀ : ι → ι → ℝ) (q : ℕ) (σ τ ρ : MvPowerSeries ι ℝ) :
    ((p23Op π₀ ^ q) (mul3Fn : TriFn ι)) σ τ ρ =
      σ * bivectorContract q (fun i j ↦ C (π₀ i j)) τ ρ := by
  induction q generalizing σ τ ρ with
  | zero => simp [mul3Fn, mul_assoc]
  | succ q ih =>
    rw [pow_succ', mul_apply_eq_comp]
    change ∑ i : ι, ∑ j : ι, C (π₀ i j) *
        ((p23Op π₀ ^ q) (mul3Fn : TriFn ι)) σ (pderiv (R := ℝ) i τ) (pderiv (R := ℝ) j ρ) = _
    simp_rw [ih]; rw [bivectorContract_succ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring

private lemma p13_add_p23_pow (π₀ : ι → ι → ℝ) (p q : ℕ) (σ τ ρ : MvPowerSeries ι ℝ) :
    bivectorContract p (fun i j ↦ C (π₀ i j))
        (bivectorContract q (fun i j ↦ C (π₀ i j)) σ τ) ρ =
      (((p13Op π₀ + p23Op π₀) ^ p * p12Op π₀ ^ q) (mul3Fn : TriFn ι)) σ τ ρ := by
  induction p generalizing σ τ ρ with
  | zero => simp [p12Op_pow_mul3]
  | succ p ih =>
    rw [pow_succ', mul_assoc, mul_apply_eq_comp, bivectorContract_succ]
    change _ = ∑ i : ι, ∑ j : ι, C (π₀ i j) *
        (((p13Op π₀ + p23Op π₀) ^ p * p12Op π₀ ^ q) (mul3Fn : TriFn ι))
          (pderiv (R := ℝ) i σ) τ (pderiv (R := ℝ) j ρ) +
      ∑ i : ι, ∑ j : ι, C (π₀ i j) *
        (((p13Op π₀ + p23Op π₀) ^ p * p12Op π₀ ^ q) (mul3Fn : TriFn ι))
          σ (pderiv (R := ℝ) i τ) (pderiv (R := ℝ) j ρ)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [pderiv_bivectorContract_const, bivectorContract_add_left, ih, ih, mul_add]

private lemma p12_add_p13_pow (π₀ : ι → ι → ℝ) (p q : ℕ) (σ τ ρ : MvPowerSeries ι ℝ) :
    bivectorContract p (fun i j ↦ C (π₀ i j))
        σ (bivectorContract q (fun i j ↦ C (π₀ i j)) τ ρ) =
      (((p12Op π₀ + p13Op π₀) ^ p * p23Op π₀ ^ q) (mul3Fn : TriFn ι)) σ τ ρ := by
  induction p generalizing σ τ ρ with
  | zero => simp [p23Op_pow_mul3]
  | succ p ih =>
    rw [pow_succ', mul_assoc, mul_apply_eq_comp, bivectorContract_succ]
    change _ = ∑ i : ι, ∑ j : ι, C (π₀ i j) *
        (((p12Op π₀ + p13Op π₀) ^ p * p23Op π₀ ^ q) (mul3Fn : TriFn ι))
          (pderiv (R := ℝ) i σ) (pderiv (R := ℝ) j τ) ρ +
      ∑ i : ι, ∑ j : ι, C (π₀ i j) *
        (((p12Op π₀ + p13Op π₀) ^ p * p23Op π₀ ^ q) (mul3Fn : TriFn ι))
          (pderiv (R := ℝ) i σ) τ (pderiv (R := ℝ) j ρ)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [pderiv_bivectorContract_const, bivectorContract_add_right, ih, ih, mul_add]

omit [Fintype ι] in
private lemma end_mul_natCast_apply (f : Module.End ℝ (TriFn ι)) (k : ℕ) (F : TriFn ι)
    (u v w : MvPowerSeries ι ℝ) :
    ((f * (k : Module.End ℝ (TriFn ι))) F) u v w = (k : ℝ) • (f F u v w) := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ, mul_add, mul_one, LinearMap.add_apply, Pi.add_apply, Pi.add_apply,
      Pi.add_apply, ih]; rw [Nat.cast_succ, add_smul, one_smul]

/-- Order-by-order Moyal associativity identity for a constant bivector `π₀`. -/
theorem sum_symplecticStarTerm_assoc (π₀ : ι → ι → ℝ) (m : ℕ)
    (u v w : MvPowerSeries ι ℝ) :
    (∑ p ∈ Finset.antidiagonal m,
      symplecticStarTerm p.1 (fun i j ↦ C (π₀ i j))
        (symplecticStarTerm p.2 (fun i j ↦ C (π₀ i j)) u v) w) =
    (∑ p ∈ Finset.antidiagonal m,
      symplecticStarTerm p.1 (fun i j ↦ C (π₀ i j))
        u (symplecticStarTerm p.2 (fun i j ↦ C (π₀ i j)) v w)) := by
  let P₀ : ι → ι → MvPowerSeries ι ℝ := fun i j ↦ C (π₀ i j)
  let c : ℝ := ((2 : ℝ) ^ (2 * m) * (m.factorial : ℝ))⁻¹
  have hcoeff_eq : ∀ k ≤ m, ((2 : ℝ) ^ (2 * k) * (k.factorial : ℝ))⁻¹ *
      ((2 : ℝ) ^ (2 * (m - k)) * ((m - k).factorial : ℝ))⁻¹ = c * (m.choose k : ℝ) := by
    intro k hkm
    have hpow : (2 : ℝ) ^ (2 * k) * (2 : ℝ) ^ (2 * (m - k)) = (2 : ℝ) ^ (2 * m) := by
      rw [← pow_add]; congr 1; omega
    have hfacR : (m.choose k : ℝ) * (k.factorial : ℝ) * ((m - k).factorial : ℝ) =
        (m.factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkm
    have hneL : ((2 : ℝ) ^ (2 * k) * (k.factorial : ℝ)) *
        ((2 : ℝ) ^ (2 * (m - k)) * ((m - k).factorial : ℝ)) ≠ 0 := by positivity
    have hneR : (2 : ℝ) ^ (2 * m) * (m.factorial : ℝ) ≠ 0 := by positivity
    dsimp only [c]
    rw [← mul_inv, mul_comm ((2 : ℝ) ^ (2 * m) * (m.factorial : ℝ))⁻¹ _, ← div_eq_mul_inv,
      ← one_div, div_eq_div_iff hneL hneR, one_mul, ← hpow, ← hfacR]; ring
  have hL : (∑ p ∈ Finset.antidiagonal m,
      symplecticStarTerm p.1 P₀ (symplecticStarTerm p.2 P₀ u v) w) =
      c • ((((p13Op π₀ + p23Op π₀) + p12Op π₀) ^ m) (mul3Fn : TriFn ι)) u v w := by
    have hcomm : Commute (p13Op π₀ + p23Op π₀) (p12Op π₀) :=
      (commute_p12_p13 π₀).symm.add_left (commute_p12_p23 π₀).symm
    rw [hcomm.add_pow, LinearMap.sum_apply, Finset.sum_apply, Finset.sum_apply, Finset.sum_apply,
      Finset.smul_sum, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b ↦ symplecticStarTerm a P₀ (symplecticStarTerm b P₀ u v) w)]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [symplecticStarTerm_def, symplecticStarTerm_def, bivectorContract_smul_left, smul_smul,
      end_mul_natCast_apply, p13_add_p23_pow, smul_smul]
    congr 1; exact hcoeff_eq k hkm
  have hR : (∑ p ∈ Finset.antidiagonal m,
      symplecticStarTerm p.1 P₀ u (symplecticStarTerm p.2 P₀ v w)) =
      c • ((((p12Op π₀ + p13Op π₀) + p23Op π₀) ^ m) (mul3Fn : TriFn ι)) u v w := by
    have hcomm : Commute (p12Op π₀ + p13Op π₀) (p23Op π₀) :=
      (commute_p12_p23 π₀).add_left (commute_p23_p13 π₀).symm
    rw [hcomm.add_pow, LinearMap.sum_apply, Finset.sum_apply, Finset.sum_apply, Finset.sum_apply,
      Finset.smul_sum, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b ↦ symplecticStarTerm a P₀ u (symplecticStarTerm b P₀ v w))]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [symplecticStarTerm_def, symplecticStarTerm_def, bivectorContract_smul_right, smul_smul,
      end_mul_natCast_apply, p12_add_p13_pow, smul_smul]
    congr 1; exact hcoeff_eq k hkm
  rw [hL, hR, show (p13Op π₀ + p23Op π₀) + p12Op π₀ = (p12Op π₀ + p13Op π₀) + p23Op π₀ by abel]

private lemma symplecticStarTerm_sum_left (p : ℕ) (P : ι → ι → MvPowerSeries ι ℝ) {κ : Type*}
    (S : Finset κ) (f : κ → MvPowerSeries ι ℝ) (w : MvPowerSeries ι ℝ) :
    symplecticStarTerm p P (∑ k ∈ S, f k) w = ∑ k ∈ S, symplecticStarTerm p P (f k) w := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [symplecticStarTerm_def, bivectorContract_def]
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk, symplecticStarTerm_def,
      bivectorContract_add_left, smul_add]
    simp_rw [← symplecticStarTerm_def, ih]

private lemma symplecticStarTerm_sum_right (p : ℕ) (P : ι → ι → MvPowerSeries ι ℝ)
    (u : MvPowerSeries ι ℝ) {κ : Type*} (S : Finset κ) (f : κ → MvPowerSeries ι ℝ) :
    symplecticStarTerm p P u (∑ k ∈ S, f k) = ∑ k ∈ S, symplecticStarTerm p P u (f k) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [symplecticStarTerm_def, bivectorContract_def]
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk, symplecticStarTerm_def,
      bivectorContract_add_right, smul_add]
    simp_rw [← symplecticStarTerm_def, ih]

omit [Fintype ι] in
private lemma sum_antidiagonal_split (n : ℕ) (g : ℕ → ℕ → ℕ → ℕ → ℕ → MvPowerSeries ι ℝ) :
    (∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1), ∑ c ∈ Finset.range (n + 1),
      ∑ p ∈ Finset.range (n + 1), ∑ q ∈ Finset.range (n + 1),
        if p + q + a + b + c = n then g p q a b c else 0) =
    ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1), ∑ c ∈ Finset.range (n + 1),
      if a + b + c ≤ n then
        ∑ r ∈ Finset.antidiagonal (n - (a + b + c)), g r.1 r.2 a b c
      else 0 := by
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
    Finset.sum_congr rfl fun c _ ↦ ?_
  by_cases hle : a + b + c ≤ n
  · rw [ite_eq_left hle]; set m := n - (a + b + c)
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun p q ↦ g p q a b c)]
    have h1 : ∀ p ∈ Finset.range (m + 1), g p (m - p) a b c =
        ∑ q ∈ Finset.range (n + 1), if p + q + a + b + c = n then g p q a b c else 0 :=
      fun p hp ↦ by
        have hpm : p ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
        rw [Finset.sum_eq_single (m - p)]
        · rw [ite_eq_left (by omega)]
        · intro q _ hne; rw [ite_eq_right (by omega)]
        · intro hmem; exfalso; exact hmem (Finset.mem_range.mpr (by omega))
    rw [Finset.sum_congr rfl h1]; symm
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (n + 1)) (· < m + 1)]
    have h0 : (∑ p ∈ (Finset.range (n + 1)).filter (fun p ↦ ¬ p < m + 1),
        ∑ q ∈ Finset.range (n + 1), if p + q + a + b + c = n then g p q a b c else 0) = 0 :=
      Finset.sum_eq_zero fun p hp ↦ Finset.sum_eq_zero fun q _ ↦ by
        simp only [Finset.mem_filter] at hp; rw [ite_eq_right (by omega)]
    rw [h0, add_zero, show (Finset.range (n + 1)).filter (· < m + 1) = Finset.range (m + 1) by
      ext x; simp only [Finset.mem_filter, Finset.mem_range]; omega]
  · rw [ite_eq_right hle]
    exact Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun q _ ↦ by
      rw [ite_eq_right (by omega)]

/-- Full associativity `(σ ⋆ τ) ⋆ ρ = σ ⋆ (τ ⋆ ρ)` of the symplectic star product for any
constant bivector `π₀`. -/
theorem symplecticStar_assoc_const (π₀ : ι → ι → ℝ)
    (σ τ ρ : PowerSeries (MvPowerSeries ι ℝ)) :
    symplecticStar (fun i j ↦ C (π₀ i j)) (symplecticStar (fun i j ↦ C (π₀ i j)) σ τ) ρ =
      symplecticStar (fun i j ↦ C (π₀ i j)) σ (symplecticStar (fun i j ↦ C (π₀ i j)) τ ρ) := by
  let P₀ : ι → ι → MvPowerSeries ι ℝ := fun i j ↦ C (π₀ i j)
  let T : ℕ → ℕ → ℕ → ℕ → ℕ → MvPowerSeries ι ℝ := fun p q a b c ↦
    symplecticStarTerm p P₀ (symplecticStarTerm q P₀ (PowerSeries.coeff a σ)
      (PowerSeries.coeff b τ)) (PowerSeries.coeff c ρ)
  let U : ℕ → ℕ → ℕ → ℕ → ℕ → MvPowerSeries ι ℝ := fun p q a b c ↦
    symplecticStarTerm p P₀ (PowerSeries.coeff a σ) (symplecticStarTerm q P₀
      (PowerSeries.coeff b τ) (PowerSeries.coeff c ρ))
  have hL : ∀ n, PowerSeries.coeff n (symplecticStar P₀ (symplecticStar P₀ σ τ) ρ) =
      ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1), ∑ c ∈ Finset.range (n + 1),
        ∑ p ∈ Finset.range (n + 1), ∑ q ∈ Finset.range (n + 1),
          if p + q + a + b + c = n then T p q a b c else 0 := fun n ↦ by
    rw [coeff_symplecticStar]
    simp_rw [coeff_symplecticStar, symplecticStarTerm_sum_left]
    have hexp : ∀ p ∈ Finset.range (n + 1), ∀ r ∈ Finset.range (n + 1),
        ∀ c ∈ Finset.range (n + 1),
          (if p + r + c = n then ∑ i ∈ Finset.antidiagonal r, ∑ j ∈ Finset.antidiagonal i.2,
            T p i.1 j.1 j.2 c else 0) =
          ∑ q ∈ Finset.range (n + 1), ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1),
            if p + q + a + b + c = n ∧ q + a + b = r then T p q a b c else 0 :=
      fun p hp r hr c hc ↦ by
        by_cases hpr : p + r + c = n
        · rw [ite_eq_left hpr]
          have hrn : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
          have hcut : ∀ (f : ℕ → MvPowerSeries ι ℝ), (∑ x ∈ Finset.range (r + 1), f x) =
              ∑ x ∈ Finset.range (n + 1), if x ≤ r then f x else 0 := fun f ↦ by
            symm
            rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (n + 1)) (· ≤ r)]
            have h0 : (∑ x ∈ (Finset.range (n + 1)).filter (fun x ↦ ¬ x ≤ r),
                if x ≤ r then f x else 0) = 0 :=
              Finset.sum_eq_zero fun x hx ↦ ite_eq_right (Finset.mem_filter.mp hx).2
            rw [h0, add_zero, show (Finset.range (n + 1)).filter (· ≤ r) = Finset.range (r + 1) by
              ext x; simp only [Finset.mem_filter, Finset.mem_range]; omega]
            exact Finset.sum_congr rfl fun x hx ↦
              ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hx))
          rw [sum_antidiagonal_double r (fun q a b ↦ T p q a b c), hcut]
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          by_cases hqr : q ≤ r
          · rw [ite_eq_left hqr, hcut]; refine Finset.sum_congr rfl fun a _ ↦ ?_
            by_cases har : a ≤ r
            · rw [ite_eq_left har, hcut]; refine Finset.sum_congr rfl fun b _ ↦ ?_
              by_cases hbr : b ≤ r
              · rw [ite_eq_left hbr]
                by_cases hqab : q + a + b = r
                · rw [ite_eq_left hqab, ite_eq_left ⟨by omega, hqab⟩]
                · rw [ite_eq_right hqab, ite_eq_right (fun h ↦ hqab h.2)]
              · rw [ite_eq_right hbr]; symm; exact ite_eq_right (fun h ↦ hbr (by omega))
            · rw [ite_eq_right har]; symm
              exact Finset.sum_eq_zero fun b _ ↦ ite_eq_right (fun h ↦ har (by omega))
          · rw [ite_eq_right hqr]; symm
            exact Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦
              ite_eq_right (fun h ↦ hqr (by omega))
        · rw [ite_eq_right hpr]; symm
          exact Finset.sum_eq_zero fun q _ ↦ Finset.sum_eq_zero fun a _ ↦
            Finset.sum_eq_zero fun b _ ↦ ite_eq_right (fun h ↦ hpr (by omega))
    calc (∑ p ∈ Finset.antidiagonal n, ∑ x ∈ Finset.antidiagonal p.2,
            ∑ i ∈ Finset.antidiagonal x.1, ∑ j ∈ Finset.antidiagonal i.2,
              symplecticStarTerm p.1 P₀ (symplecticStarTerm i.1 P₀ (PowerSeries.coeff j.1 σ)
                (PowerSeries.coeff j.2 τ)) (PowerSeries.coeff x.2 ρ))
        = ∑ p ∈ Finset.range (n + 1), ∑ r ∈ Finset.range (n + 1), ∑ c ∈ Finset.range (n + 1),
            if p + r + c = n then ∑ i ∈ Finset.antidiagonal r, ∑ j ∈ Finset.antidiagonal i.2,
              T p i.1 j.1 j.2 c else 0 :=
          sum_antidiagonal_double n (fun p r c ↦
            ∑ i ∈ Finset.antidiagonal r, ∑ j ∈ Finset.antidiagonal i.2, T p i.1 j.1 j.2 c)
      _ = ∑ p ∈ Finset.range (n + 1), ∑ r ∈ Finset.range (n + 1), ∑ c ∈ Finset.range (n + 1),
            ∑ q ∈ Finset.range (n + 1), ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1),
              if p + q + a + b + c = n ∧ q + a + b = r then T p q a b c else 0 := by
          refine Finset.sum_congr rfl fun p hp ↦ Finset.sum_congr rfl fun r hr ↦
            Finset.sum_congr rfl fun c hc ↦ hexp p hp r hr c hc
      _ = ∑ p ∈ Finset.range (n + 1), ∑ c ∈ Finset.range (n + 1), ∑ q ∈ Finset.range (n + 1),
            ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1),
              if p + q + a + b + c = n then T p q a b c else 0 := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q _ ↦ ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ ↦ ?_
          by_cases hsum : p + q + a + b + c = n
          · by_cases hle : q + a + b ≤ n
            · rw [Finset.sum_eq_single (q + a + b)]
              · simp [hsum]
              · intro r _ hne; exact ite_eq_right (fun h ↦ hne h.2.symm)
              · intro hmem; exfalso; exact hmem (Finset.mem_range.mpr (by omega))
            · rw [ite_eq_left hsum, Finset.sum_eq_zero fun r hr ↦ ite_eq_right (fun h ↦ by
                have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr); omega)]
              exfalso; omega
          · rw [ite_eq_right hsum]
            exact Finset.sum_eq_zero fun r _ ↦ ite_eq_right (fun h ↦ hsum h.1)
      _ = ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1), ∑ c ∈ Finset.range (n + 1),
            ∑ p ∈ Finset.range (n + 1), ∑ q ∈ Finset.range (n + 1),
              if p + q + a + b + c = n then T p q a b c else 0 := by
          have h1 : ∀ p c : ℕ, (∑ q ∈ Finset.range (n + 1), ∑ a ∈ Finset.range (n + 1),
              ∑ b ∈ Finset.range (n + 1), if p + q + a + b + c = n then T p q a b c else 0) =
              ∑ a ∈ Finset.range (n + 1), ∑ q ∈ Finset.range (n + 1),
              ∑ b ∈ Finset.range (n + 1), if p + q + a + b + c = n then T p q a b c else 0 :=
            fun _ _ ↦ Finset.sum_comm
          simp_rw [h1]
          have h2 : ∀ p : ℕ, (∑ c ∈ Finset.range (n + 1), ∑ a ∈ Finset.range (n + 1),
              ∑ q ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1),
                if p + q + a + b + c = n then T p q a b c else 0) =
              ∑ a ∈ Finset.range (n + 1), ∑ c ∈ Finset.range (n + 1),
              ∑ q ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1),
                if p + q + a + b + c = n then T p q a b c else 0 := fun _ ↦ Finset.sum_comm
          simp_rw [h2]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          have h3' : ∀ p c : ℕ, (∑ q ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1),
              if p + q + a + b + c = n then T p q a b c else 0) =
              ∑ b ∈ Finset.range (n + 1), ∑ q ∈ Finset.range (n + 1),
                if p + q + a + b + c = n then T p q a b c else 0 := fun _ _ ↦ Finset.sum_comm
          simp_rw [h3']
          have h4 : ∀ p : ℕ, (∑ c ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1),
              ∑ q ∈ Finset.range (n + 1), if p + q + a + b + c = n then T p q a b c else 0) =
              ∑ b ∈ Finset.range (n + 1), ∑ c ∈ Finset.range (n + 1),
              ∑ q ∈ Finset.range (n + 1), if p + q + a + b + c = n then T p q a b c else 0 :=
            fun _ ↦ Finset.sum_comm
          simp_rw [h4]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_comm
  have hR : ∀ n, PowerSeries.coeff n (symplecticStar P₀ σ (symplecticStar P₀ τ ρ)) =
      ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1), ∑ c ∈ Finset.range (n + 1),
        ∑ p ∈ Finset.range (n + 1), ∑ q ∈ Finset.range (n + 1),
          if p + q + a + b + c = n then U p q a b c else 0 := fun n ↦ by
    rw [coeff_symplecticStar]
    simp_rw [coeff_symplecticStar, symplecticStarTerm_sum_right]
    have hexp : ∀ p ∈ Finset.range (n + 1), ∀ a ∈ Finset.range (n + 1),
        ∀ r ∈ Finset.range (n + 1),
          (if p + a + r = n then ∑ i ∈ Finset.antidiagonal r, ∑ j ∈ Finset.antidiagonal i.2,
            U p i.1 a j.1 j.2 else 0) =
          ∑ q ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1), ∑ c ∈ Finset.range (n + 1),
            if p + q + a + b + c = n ∧ q + b + c = r then U p q a b c else 0 :=
      fun p hp a ha r hr ↦ by
        by_cases hpr : p + a + r = n
        · rw [ite_eq_left hpr]
          have hrn : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
          have hcut : ∀ (f : ℕ → MvPowerSeries ι ℝ), (∑ x ∈ Finset.range (r + 1), f x) =
              ∑ x ∈ Finset.range (n + 1), if x ≤ r then f x else 0 := fun f ↦ by
            symm
            rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (n + 1)) (· ≤ r)]
            have h0 : (∑ x ∈ (Finset.range (n + 1)).filter (fun x ↦ ¬ x ≤ r),
                if x ≤ r then f x else 0) = 0 :=
              Finset.sum_eq_zero fun x hx ↦ ite_eq_right (Finset.mem_filter.mp hx).2
            rw [h0, add_zero, show (Finset.range (n + 1)).filter (· ≤ r) = Finset.range (r + 1) by
              ext x; simp only [Finset.mem_filter, Finset.mem_range]; omega]
            exact Finset.sum_congr rfl fun x hx ↦
              ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hx))
          rw [sum_antidiagonal_double r (fun q b c ↦ U p q a b c), hcut]
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          by_cases hqr : q ≤ r
          · rw [ite_eq_left hqr, hcut]; refine Finset.sum_congr rfl fun b _ ↦ ?_
            by_cases hbr : b ≤ r
            · rw [ite_eq_left hbr, hcut]; refine Finset.sum_congr rfl fun c _ ↦ ?_
              by_cases hcr : c ≤ r
              · rw [ite_eq_left hcr]
                by_cases hqbc : q + b + c = r
                · rw [ite_eq_left hqbc, ite_eq_left ⟨by omega, hqbc⟩]
                · rw [ite_eq_right hqbc, ite_eq_right (fun h ↦ hqbc h.2)]
              · rw [ite_eq_right hcr]; symm; exact ite_eq_right (fun h ↦ hcr (by omega))
            · rw [ite_eq_right hbr]; symm
              exact Finset.sum_eq_zero fun c _ ↦ ite_eq_right (fun h ↦ hbr (by omega))
          · rw [ite_eq_right hqr]; symm
            exact Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun c _ ↦
              ite_eq_right (fun h ↦ hqr (by omega))
        · rw [ite_eq_right hpr]; symm
          exact Finset.sum_eq_zero fun q _ ↦ Finset.sum_eq_zero fun b _ ↦
            Finset.sum_eq_zero fun c _ ↦ ite_eq_right (fun h ↦ hpr (by omega))
    calc (∑ p ∈ Finset.antidiagonal n, ∑ x ∈ Finset.antidiagonal p.2,
            ∑ i ∈ Finset.antidiagonal x.2, ∑ j ∈ Finset.antidiagonal i.2,
              symplecticStarTerm p.1 P₀ (PowerSeries.coeff x.1 σ)
                (symplecticStarTerm i.1 P₀ (PowerSeries.coeff j.1 τ) (PowerSeries.coeff j.2 ρ)))
        = ∑ p ∈ Finset.range (n + 1), ∑ a ∈ Finset.range (n + 1), ∑ r ∈ Finset.range (n + 1),
            if p + a + r = n then ∑ i ∈ Finset.antidiagonal r, ∑ j ∈ Finset.antidiagonal i.2,
              U p i.1 a j.1 j.2 else 0 :=
          sum_antidiagonal_double n (fun p a r ↦
            ∑ i ∈ Finset.antidiagonal r, ∑ j ∈ Finset.antidiagonal i.2, U p i.1 a j.1 j.2)
      _ = ∑ p ∈ Finset.range (n + 1), ∑ a ∈ Finset.range (n + 1), ∑ r ∈ Finset.range (n + 1),
            ∑ q ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1), ∑ c ∈ Finset.range (n + 1),
              if p + q + a + b + c = n ∧ q + b + c = r then U p q a b c else 0 := by
          refine Finset.sum_congr rfl fun p hp ↦ Finset.sum_congr rfl fun a ha ↦
            Finset.sum_congr rfl fun r hr ↦ hexp p hp a ha r hr
      _ = ∑ p ∈ Finset.range (n + 1), ∑ a ∈ Finset.range (n + 1), ∑ q ∈ Finset.range (n + 1),
            ∑ b ∈ Finset.range (n + 1), ∑ c ∈ Finset.range (n + 1),
              if p + q + a + b + c = n then U p q a b c else 0 := by
          refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q _ ↦ ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ ↦ ?_
          by_cases hsum : p + q + a + b + c = n
          · by_cases hle : q + b + c ≤ n
            · rw [Finset.sum_eq_single (q + b + c)]
              · simp [hsum]
              · intro r _ hne; exact ite_eq_right (fun h ↦ hne h.2.symm)
              · intro hmem; exfalso; exact hmem (Finset.mem_range.mpr (by omega))
            · rw [ite_eq_left hsum, Finset.sum_eq_zero fun r hr ↦ ite_eq_right (fun h ↦ by
                have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr); omega)]
              exfalso; omega
          · rw [ite_eq_right hsum]
            exact Finset.sum_eq_zero fun r _ ↦ ite_eq_right (fun h ↦ hsum h.1)
      _ = _ := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ ↦ ?_
          have h1 : ∀ p : ℕ, (∑ q ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1),
              ∑ c ∈ Finset.range (n + 1), if p + q + a + b + c = n then U p q a b c else 0) =
              ∑ b ∈ Finset.range (n + 1), ∑ q ∈ Finset.range (n + 1),
              ∑ c ∈ Finset.range (n + 1), if p + q + a + b + c = n then U p q a b c else 0 :=
            fun _ ↦ Finset.sum_comm
          simp_rw [h1]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          have h3 : ∀ p : ℕ, (∑ q ∈ Finset.range (n + 1), ∑ c ∈ Finset.range (n + 1),
              if p + q + a + b + c = n then U p q a b c else 0) =
              ∑ c ∈ Finset.range (n + 1), ∑ q ∈ Finset.range (n + 1),
                if p + q + a + b + c = n then U p q a b c else 0 := fun _ ↦ Finset.sum_comm
          simp_rw [h3]; rw [Finset.sum_comm]
  apply PowerSeries.ext; intro n
  rw [hL, hR, sum_antidiagonal_split, sum_antidiagonal_split]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
    Finset.sum_congr rfl fun c _ ↦ ?_
  split_ifs
  · exact sum_symplecticStarTerm_assoc π₀ (n - (a + b + c))
      (PowerSeries.coeff a σ) (PowerSeries.coeff b τ) (PowerSeries.coeff c ρ)
  · rfl

end AssocConst
end StarProduct

/-! ### 3. Deformed Connection `A(R, T\phi^*\pi)` and Weyl Curvature `F` (Sections 3.2–3.3) -/

section DeformedAndCurv
variable {ι : Type*} [Fintype ι]

/-- Order-`n` action of the deformed connection 1-form `A_n(R_x, P)` (Section 3.2, Eq. `(90)`). -/
def deformedConnTerm (n : ℕ) (R P : ι → ι → MvPowerSeries ι ℝ)
    (σ : MvPowerSeries ι ℝ) (i : ι) : MvPowerSeries ι ℝ :=
  (((2 : ℝ) ^ n * (n.factorial : ℝ))⁻¹ * upsilonWeight n) •
    ∑ k : ι, ∑ I : Fin n → ι, ∑ J : Fin n → ι,
      (∏ r : Fin n, P (I r) (J r)) * iterPDerivFin n I (R i k) *
        pderiv (R := ℝ) k (iterPDerivFin n J σ)

theorem deformedConnTerm_def (n : ℕ) (R P : ι → ι → MvPowerSeries ι ℝ)
    (σ : MvPowerSeries ι ℝ) (i : ι) :
    deformedConnTerm n R P σ i =
      (((2 : ℝ) ^ n * (n.factorial : ℝ))⁻¹ * upsilonWeight n) •
        ∑ k : ι, ∑ I : Fin n → ι, ∑ J : Fin n → ι,
          (∏ r : Fin n, P (I r) (J r)) * iterPDerivFin n I (R i k) *
            pderiv (R := ℝ) k (iterPDerivFin n J σ) := by rfl

/-- Closed-form prefactor using `upsilonWeight_eq` (Section 3.2, Eq. `(90)`). -/
theorem deformedConnTerm_eq_formula (n : ℕ) (R P : ι → ι → MvPowerSeries ι ℝ)
    (σ : MvPowerSeries ι ℝ) (i : ι) :
    deformedConnTerm n R P σ i =
      ((1 + (-1 : ℝ) ^ n) / ((2 : ℝ) ^ (2 * n + 1) * ((n + 1).factorial : ℝ))) •
        ∑ k : ι, ∑ I : Fin n → ι, ∑ J : Fin n → ι,
          (∏ r : Fin n, P (I r) (J r)) * iterPDerivFin n I (R i k) *
            pderiv (R := ℝ) k (iterPDerivFin n J σ) := by
  rw [deformedConnTerm_def, upsilonWeight_eq]; congr 1
  rw [Nat.factorial_succ, Nat.cast_mul, show 2 * n + 1 = n + (n + 1) by omega, pow_add]
  have hne : (2 : ℝ) ^ n * (2 : ℝ) ^ (n + 1) * (n.factorial : ℝ) * ((n + 1 : ℕ) : ℝ) ≠ 0 := by
    positivity
  field_simp [hne]; push_cast; ring

@[simp] theorem deformedConnTerm_zero (R P : ι → ι → MvPowerSeries ι ℝ)
    (σ : MvPowerSeries ι ℝ) (i : ι) :
    deformedConnTerm 0 R P σ i = ∑ k : ι, R i k * pderiv (R := ℝ) k σ := by
  simp [deformedConnTerm_def, upsilonWeight_zero]

theorem deformedConnTerm_odd {n : ℕ} (hn : Odd n) (R P : ι → ι → MvPowerSeries ι ℝ)
    (σ : MvPowerSeries ι ℝ) (i : ι) : deformedConnTerm n R P σ i = 0 := by
  simp [deformedConnTerm_def, upsilonWeight_odd hn]

theorem deformedConnTerm_add (n : ℕ) (R P : ι → ι → MvPowerSeries ι ℝ)
    (σ τ : MvPowerSeries ι ℝ) (i : ι) :
    deformedConnTerm n R P (σ + τ) i = deformedConnTerm n R P σ i + deformedConnTerm n R P τ i := by
  simp only [deformedConnTerm_def, iterPDerivFin_add, map_add, mul_add, Finset.sum_add_distrib,
    smul_add]

theorem deformedConnTerm_smul (n : ℕ) (R P : ι → ι → MvPowerSeries ι ℝ)
    (c : ℝ) (σ : MvPowerSeries ι ℝ) (i : ι) :
    deformedConnTerm n R P (c • σ) i = c • deformedConnTerm n R P σ i := by
  simp only [deformedConnTerm_def, iterPDerivFin_smul, Derivation.map_smul, mul_smul_comm,
    Finset.smul_sum, smul_comm _ c]

section
variable [DecidableEq ι]

/-- Coefficientwise base partial derivative `∂ / ∂x^l` on `PowerSeries (MvPowerSeries ι ℝ)`. -/
def baseDerivPS (l : ι) (σ : (ι → ℝ) → PowerSeries (MvPowerSeries ι ℝ))
    (x : ι → ℝ) : PowerSeries (MvPowerSeries ι ℝ) :=
  PowerSeries.mk fun n ↦ baseDeriv l (fun y ↦ PowerSeries.coeff n (σ y)) x

omit [Fintype ι] in
@[simp] theorem coeff_baseDerivPS (l : ι) (σ : (ι → ℝ) → PowerSeries (MvPowerSeries ι ℝ))
    (x : ι → ℝ) (n : ℕ) :
    PowerSeries.coeff n (baseDerivPS l σ x) =
      baseDeriv l (fun y ↦ PowerSeries.coeff n (σ y)) x := by
  rw [baseDerivPS, PowerSeries.coeff_mk]

/-- Deformed Grothendieck connection `(\mathcal{D}_G)_l σ` (Section 3.2, Eq. `(91)`). -/
def deformedConn (φ : FormalExpMap ι) (P : (ι → ℝ) → ι → ι → MvPowerSeries ι ℝ)
    (σ : (ι → ℝ) → PowerSeries (MvPowerSeries ι ℝ)) (x : ι → ℝ) (l : ι) :
    PowerSeries (MvPowerSeries ι ℝ) :=
  baseDerivPS l σ x + PowerSeries.mk fun n ↦
    ∑ p ∈ Finset.antidiagonal n,
      deformedConnTerm p.1 (grothendieckR φ x) (P x) (PowerSeries.coeff p.2 (σ x)) l

theorem deformedConn_def (φ : FormalExpMap ι) (P : (ι → ℝ) → ι → ι → MvPowerSeries ι ℝ)
    (σ : (ι → ℝ) → PowerSeries (MvPowerSeries ι ℝ)) (x : ι → ℝ) (l : ι) :
    deformedConn φ P σ x l = baseDerivPS l σ x + PowerSeries.mk fun n ↦
      ∑ p ∈ Finset.antidiagonal n,
        deformedConnTerm p.1 (grothendieckR φ x) (P x) (PowerSeries.coeff p.2 (σ x)) l := by rfl

@[simp] theorem coeff_deformedConn (φ : FormalExpMap ι)
    (P : (ι → ℝ) → ι → ι → MvPowerSeries ι ℝ)
    (σ : (ι → ℝ) → PowerSeries (MvPowerSeries ι ℝ)) (x : ι → ℝ) (l : ι) (n : ℕ) :
    PowerSeries.coeff n (deformedConn φ P σ x l) =
      baseDeriv l (fun y ↦ PowerSeries.coeff n (σ y)) x +
      ∑ p ∈ Finset.antidiagonal n,
        deformedConnTerm p.1 (grothendieckR φ x) (P x) (PowerSeries.coeff p.2 (σ x)) l := by
  rw [deformedConn_def, map_add, coeff_baseDerivPS, PowerSeries.coeff_mk]

/-- Order-`ħ^0` part of `deformedConn` coincides with `grothendieckConn` (Section 3.4, Eq. `(97)`).
-/
theorem coeff_zero_deformedConn (φ : FormalExpMap ι)
    (P : (ι → ℝ) → ι → ι → MvPowerSeries ι ℝ)
    (σ : (ι → ℝ) → PowerSeries (MvPowerSeries ι ℝ)) (x : ι → ℝ) (l : ι) :
    PowerSeries.coeff 0 (deformedConn φ P σ x l) =
      grothendieckConn φ (fun y ↦ PowerSeries.coeff 0 (σ y)) x l := by
  simp [grothendieckConn_apply]

/-- Odd orders in `ħ` vanish in `deformedConn φ P (fun y ↦ PowerSeries.C (σ₀ y)) x l`
(Section 3.4, Eq. `(97)`). -/
theorem coeff_odd_deformedConn_C (φ : FormalExpMap ι)
    (P : (ι → ℝ) → ι → ι → MvPowerSeries ι ℝ) (σ₀ : (ι → ℝ) → MvPowerSeries ι ℝ)
    (x : ι → ℝ) (l : ι) {n : ℕ} (hn : Odd n) :
    PowerSeries.coeff n (deformedConn φ P (fun y ↦ PowerSeries.C (σ₀ y)) x l) = 0 := by
  rw [coeff_deformedConn]
  have hb0 : baseDeriv l (fun y ↦ PowerSeries.coeff n (PowerSeries.C (σ₀ y))) x = 0 := by
    have hne : n ≠ 0 := by obtain ⟨k, rfl⟩ := hn; omega
    simp_rw [PowerSeries.coeff_C_of_ne_zero hne]; ext α; simp
  rw [hb0, zero_add]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  by_cases hp2 : p.2 = 0
  · have hp1 : p.1 = n := by have h := Finset.mem_antidiagonal.mp hp; omega
    rw [hp1, deformedConnTerm_odd hn]
  · simp [PowerSeries.coeff_C_of_ne_zero hp2, deformedConnTerm_def]

end

/-- Order-`n` coefficient of the Weyl curvature 2-form `F_n(R_x, R_x, P)` (Section 3.3, Eq. `(93)`).
-/
def weylCurvTerm (n : ℕ) (R P : ι → ι → MvPowerSeries ι ℝ) (i j : ι) : MvPowerSeries ι ℝ :=
  (((2 : ℝ) ^ n * (n.factorial : ℝ))⁻¹ * gammaWeight n) •
    ∑ k : ι, ∑ l : ι, ∑ I : Fin n → ι, ∑ J : Fin n → ι,
      (∏ r : Fin n, P (I r) (J r)) * pderiv (R := ℝ) l (iterPDerivFin n I (R i k)) *
        pderiv (R := ℝ) k (iterPDerivFin n J (R j l))

theorem weylCurvTerm_def (n : ℕ) (R P : ι → ι → MvPowerSeries ι ℝ) (i j : ι) :
    weylCurvTerm n R P i j = (((2 : ℝ) ^ n * (n.factorial : ℝ))⁻¹ * gammaWeight n) •
      ∑ k : ι, ∑ l : ι, ∑ I : Fin n → ι, ∑ J : Fin n → ι,
        (∏ r : Fin n, P (I r) (J r)) * pderiv (R := ℝ) l (iterPDerivFin n I (R i k)) *
          pderiv (R := ℝ) k (iterPDerivFin n J (R j l)) := by rfl

/-- Closed-form prefactor of `weylCurvTerm` using `gammaWeight_eq_closed`. -/
theorem weylCurvTerm_eq_formula (n : ℕ) (R P : ι → ι → MvPowerSeries ι ℝ) (i j : ι) :
    weylCurvTerm n R P i j =
      ((1 - (-1 : ℝ) ^ n) / ((2 : ℝ) ^ (2 * n + 2) * ((n + 2).factorial : ℝ))) •
        ∑ k : ι, ∑ l : ι, ∑ I : Fin n → ι, ∑ J : Fin n → ι,
          (∏ r : Fin n, P (I r) (J r)) * pderiv (R := ℝ) l (iterPDerivFin n I (R i k)) *
            pderiv (R := ℝ) k (iterPDerivFin n J (R j l)) := by
  rw [weylCurvTerm_def, gammaWeight_eq_closed]; congr 1
  rw [Nat.factorial_succ (n + 1), Nat.factorial_succ n, Nat.cast_mul, Nat.cast_mul,
    show 2 * n + 2 = n + (n + 2) by omega, pow_add]
  have hne : (2 : ℝ) ^ n * (2 : ℝ) ^ (n + 2) * (n.factorial : ℝ) *
      ((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hne]; push_cast; ring

/-- Even-order vanishing of `weylCurvTerm` (Section 3.4, Eq. `(98)`). -/
theorem weylCurvTerm_even {n : ℕ} (hn : Even n) (R P : ι → ι → MvPowerSeries ι ℝ) (i j : ι) :
    weylCurvTerm n R P i j = 0 := by
  simp [weylCurvTerm_def, gammaWeight_even hn]

/-- Order-`1` curvature coefficient (`w_{\Gamma_1} = 1/24` divided by `2`). -/
theorem weylCurvTerm_one (R P : ι → ι → MvPowerSeries ι ℝ) (i j : ι) :
    weylCurvTerm 1 R P i j = (1 / 48 : ℝ) • ∑ k : ι, ∑ l : ι, ∑ r : ι, ∑ s : ι,
      P r s * pderiv (R := ℝ) r (pderiv (R := ℝ) l (R i k)) *
        pderiv (R := ℝ) s (pderiv (R := ℝ) k (R j l)) := by
  rw [weylCurvTerm_def, gammaWeight_one]
  congr 1
  · norm_num
  · refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) ι) _
        (fun r ↦ ∑ s : ι, P r s * pderiv (R := ℝ) r (pderiv (R := ℝ) l (R i k)) *
          pderiv (R := ℝ) s (pderiv (R := ℝ) k (R j l))) (fun I ↦ by
        rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) ι) _
            (fun s ↦ P (I 0) s * pderiv (R := ℝ) (I 0) (pderiv (R := ℝ) l (R i k)) *
              pderiv (R := ℝ) s (pderiv (R := ℝ) k (R j l))) (fun J ↦ by
            have hI : I = fun _ ↦ (Equiv.funUnique (Fin 1) ι) I :=
              funext fun u ↦ congrArg I (Subsingleton.elim u 0)
            have hJ : J = fun _ ↦ (Equiv.funUnique (Fin 1) ι) J :=
              funext fun u ↦ congrArg J (Subsingleton.elim u 0)
            have h1 : iterPDerivFin 1 I (R i k) =
                pderiv (R := ℝ) ((Equiv.funUnique (Fin 1) ι) I) (R i k) := by
              conv_lhs => rw [hI]
              simp [iterPDerivFin_succ]
            have h2 : iterPDerivFin 1 J (R j l) =
                pderiv (R := ℝ) ((Equiv.funUnique (Fin 1) ι) J) (R j l) := by
              conv_lhs => rw [hJ]
              simp [iterPDerivFin_succ]
            rw [h1, h2, pderiv_comm l _, pderiv_comm k _, Fin.prod_univ_one]
            rfl)]
        rfl)]

/-- Skew-symmetry `F_n(R_j, R_i, P) = -F_n(R_i, R_j, P)` for skew-symmetric `P`. -/
theorem weylCurvTerm_skew (n : ℕ) (R : ι → ι → MvPowerSeries ι ℝ) {P : ι → ι → MvPowerSeries ι ℝ}
    (hP : ∀ a b, P b a = -P a b) (i j : ι) :
    weylCurvTerm n R P j i = -weylCurvTerm n R P i j := by
  by_cases hn : Even n
  · simp [weylCurvTerm_even hn]
  · have hodd : Odd n := Nat.not_even_iff_odd.mp hn
    rw [weylCurvTerm_def, weylCurvTerm_def, ← smul_neg]
    congr 1; rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    have hprod : (∏ r : Fin n, P (J r) (I r)) = (-1 : ℝ) ^ n • ∏ r : Fin n, P (I r) (J r) := by
      rw [Finset.prod_congr rfl fun r _ ↦ show P (J r) (I r) = C (-1 : ℝ) * P (I r) (J r) by
          rw [hP, map_neg, map_one, neg_one_mul],
        Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, ← map_pow, smul_eq_C_mul]
    rw [hprod, hodd.neg_one_pow, neg_one_smul]; ring

section
variable [DecidableEq ι]

/-- Weyl curvature 2-form `F^M_{ij} = ∑_n ħ^n weylCurvTerm n (R_x) (P x) i j` (Eq. `(93)`). -/
def weylCurv (φ : FormalExpMap ι) (P : (ι → ℝ) → ι → ι → MvPowerSeries ι ℝ)
    (x : ι → ℝ) (i j : ι) : PowerSeries (MvPowerSeries ι ℝ) :=
  PowerSeries.mk fun n ↦ weylCurvTerm n (grothendieckR φ x) (P x) i j

theorem weylCurv_def (φ : FormalExpMap ι) (P : (ι → ℝ) → ι → ι → MvPowerSeries ι ℝ)
    (x : ι → ℝ) (i j : ι) :
    weylCurv φ P x i j = PowerSeries.mk fun n ↦ weylCurvTerm n (grothendieckR φ x) (P x) i j := by
  rfl

@[simp] theorem coeff_weylCurv (φ : FormalExpMap ι) (P : (ι → ℝ) → ι → ι → MvPowerSeries ι ℝ)
    (x : ι → ℝ) (i j : ι) (n : ℕ) :
    PowerSeries.coeff n (weylCurv φ P x i j) =
      weylCurvTerm n (grothendieckR φ x) (P x) i j := by
  rw [weylCurv_def, PowerSeries.coeff_mk]

theorem weylCurv_skew (φ : FormalExpMap ι) {P : (ι → ℝ) → ι → ι → MvPowerSeries ι ℝ}
    (hP : ∀ x a b, P x b a = -P x a b) (x : ι → ℝ) (i j : ι) :
    weylCurv φ P x j i = -weylCurv φ P x i j := by
  apply PowerSeries.ext; intro n
  simp [weylCurvTerm_skew n _ (hP x) i j]

theorem coeff_even_weylCurv (φ : FormalExpMap ι) (P : (ι → ℝ) → ι → ι → MvPowerSeries ι ℝ)
    (x : ι → ℝ) (i j : ι) {n : ℕ} (hn : Even n) :
    PowerSeries.coeff n (weylCurv φ P x i j) = 0 := by
  simp [weylCurvTerm_even hn]

end

end DeformedAndCurv

end Papers.arxiv_1912_08742
