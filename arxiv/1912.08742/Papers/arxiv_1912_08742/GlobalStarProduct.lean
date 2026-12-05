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

public import Papers.arxiv_1912_08742.FedosovGlobalization

import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add

/-!
# Bullet Product, Non-Associativity, Quantization Map, and Global Star Product

Formalization of Section 3.4 Remark 3.1 of Moshayedi and Musio (`arXiv:1912.08742v2`,
Eqs. `(102)`–`(105)`): the naive global bullet product `f • g`, an explicit proof that `•` fails
associativity on a symplectic formal exponential map preserving the Darboux Poisson bivector, the
all-orders Fedosov quantization map `ρ`, and the associative global star product `⋆_M`.

## Main declarations

- `bulletProduct`, `bulletProductSeries`, `coeff_bulletProduct`, `coeff_zero_bulletProduct`,
  `smooth_coeff_bulletProduct`, `smooth_coeff_bulletProductSeries`.
- `bulletProduct_not_assoc`: explicit failure of associativity of `bulletProductSeries` at order
  `ħ^3` for a symplectic cubic shear preserving `darbouxPoisson 1`.
- `eq_zero_of_modifiedDeformedConn_eq_zero`, `quantizationLift`, `quantizationSeriesLift`:
  all-orders Fedosov quantization map `ρ` with smoothness, flatness, and uniqueness.
- `globalStarProduct`, `globalStarSeries`, `quantizationSeriesLift_globalStarSeries`,
  `globalStarSeries_one_left`, `globalStarSeries_one_right`, `globalStarSeries_assoc`,
  `globalStarProduct_assoc`.

## Source correspondence

Corresponds to `Kontsevich_weights.tex` (`arXiv:1912.08742v2`), Section 3.4 Remark 3.1
(Eqs. `(102)`–`(105)`, lines `1634–1653`).
-/

public section

noncomputable section

namespace Papers.arxiv_1912_08742

open MvPowerSeries

/-! ## Section 1: The Bullet Product -/

section BulletProduct
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The naive global bullet product `(f • g)(x) = (Tφ^* f ⋆ Tφ^* g)(x; 0)` (Eq. `(102)`). -/
def bulletProduct (φ : FormalExpMap ι) (P : (ι → ℝ) → ι → ι → MvPowerSeries ι ℝ)
    (f g : (ι → ℝ) → ℝ) (x : ι → ℝ) : PowerSeries ℝ :=
  PowerSeries.map (constantCoeff : MvPowerSeries ι ℝ →+* ℝ)
    (symplecticStar (P x) (PowerSeries.C (smoothPullback φ f x))
      (PowerSeries.C (smoothPullback φ g x)))

theorem bulletProduct_def (φ : FormalExpMap ι) (P : (ι → ℝ) → ι → ι → MvPowerSeries ι ℝ)
    (f g : (ι → ℝ) → ℝ) (x : ι → ℝ) :
    bulletProduct φ P f g x =
      PowerSeries.map (constantCoeff : MvPowerSeries ι ℝ →+* ℝ)
        (symplecticStar (P x) (PowerSeries.C (smoothPullback φ f x))
          (PowerSeries.C (smoothPullback φ g x))) := by rfl

/-- Explicit `ħ^n`-coefficient formula for the bullet product (Eq. `(105)`). -/
theorem coeff_bulletProduct (φ : FormalExpMap ι) (P : (ι → ℝ) → ι → ι → MvPowerSeries ι ℝ)
    (f g : (ι → ℝ) → ℝ) (x : ι → ℝ) (n : ℕ) :
    PowerSeries.coeff n (bulletProduct φ P f g x) =
      ((2 : ℝ) ^ (2 * n) * (n.factorial : ℝ))⁻¹ •
        constantCoeff (∑ I : Fin n → ι, ∑ J : Fin n → ι,
          (∏ r : Fin n, P x (I r) (J r)) *
            iterPDerivFin n I (smoothPullback φ f x) *
            iterPDerivFin n J (smoothPullback φ g x)) := by
  rw [bulletProduct_def, PowerSeries.coeff_map, coeff_symplecticStar_C, symplecticStarTerm_def,
    bivectorContract_def, ← coeff_zero_eq_constantCoeff_apply, coeff_smul,
    coeff_zero_eq_constantCoeff_apply, smul_eq_mul]

/-- Order-`ħ^0` coefficient of `bulletProduct` is the pointwise product `f x * g x`. -/
@[simp] theorem coeff_zero_bulletProduct (φ : FormalExpMap ι)
    (P : (ι → ℝ) → ι → ι → MvPowerSeries ι ℝ) (f g : (ι → ℝ) → ℝ) (x : ι → ℝ) :
    PowerSeries.coeff 0 (bulletProduct φ P f g x) = f x * g x := by
  rw [bulletProduct_def, PowerSeries.coeff_map, coeff_zero_symplecticStar,
    PowerSeries.coeff_zero_C, PowerSeries.coeff_zero_C, map_mul,
    constantCoeff_smoothPullback, constantCoeff_smoothPullback]

/-- Bilinear extension of the bullet product to formal power series in `C^∞(M)[[ħ]]`. -/
def bulletProductSeries (φ : FormalExpMap ι) (P : (ι → ℝ) → ι → ι → MvPowerSeries ι ℝ)
    (f g : (ι → ℝ) → PowerSeries ℝ) (x : ι → ℝ) : PowerSeries ℝ :=
  PowerSeries.map (constantCoeff : MvPowerSeries ι ℝ →+* ℝ)
    (symplecticStar (P x)
      (PowerSeries.mk fun k ↦ smoothPullback φ (fun y ↦ PowerSeries.coeff k (f y)) x)
      (PowerSeries.mk fun k ↦ smoothPullback φ (fun y ↦ PowerSeries.coeff k (g y)) x))

theorem bulletProductSeries_def (φ : FormalExpMap ι) (P : (ι → ℝ) → ι → ι → MvPowerSeries ι ℝ)
    (f g : (ι → ℝ) → PowerSeries ℝ) (x : ι → ℝ) :
    bulletProductSeries φ P f g x =
      PowerSeries.map (constantCoeff : MvPowerSeries ι ℝ →+* ℝ)
        (symplecticStar (P x)
          (PowerSeries.mk fun k ↦ smoothPullback φ (fun y ↦ PowerSeries.coeff k (f y)) x)
          (PowerSeries.mk fun k ↦ smoothPullback φ (fun y ↦ PowerSeries.coeff k (g y)) x)) := by rfl

/-- Explicit `ħ^n`-coefficient formula for `bulletProductSeries`. -/
theorem coeff_bulletProductSeries (φ : FormalExpMap ι) (P : (ι → ℝ) → ι → ι → MvPowerSeries ι ℝ)
    (f g : (ι → ℝ) → PowerSeries ℝ) (x : ι → ℝ) (n : ℕ) :
    PowerSeries.coeff n (bulletProductSeries φ P f g x) =
      ∑ p ∈ Finset.antidiagonal n, ∑ q ∈ Finset.antidiagonal p.2,
        constantCoeff (symplecticStarTerm p.1 (P x)
          (smoothPullback φ (fun y ↦ PowerSeries.coeff q.1 (f y)) x)
          (smoothPullback φ (fun y ↦ PowerSeries.coeff q.2 (g y)) x)) := by
  simp only [bulletProductSeries_def, PowerSeries.coeff_map, coeff_symplecticStar,
    PowerSeries.coeff_mk, map_sum]

/-- On constant power series `C (f ·)` and `C (g ·)`, `bulletProductSeries` agrees with
`bulletProduct`. -/
@[simp] theorem bulletProductSeries_C (φ : FormalExpMap ι)
    (P : (ι → ℝ) → ι → ι → MvPowerSeries ι ℝ) (f g : (ι → ℝ) → ℝ) (x : ι → ℝ) :
    bulletProductSeries φ P (fun y ↦ PowerSeries.C (f y)) (fun y ↦ PowerSeries.C (g y)) x =
      bulletProduct φ P f g x := by
  have hmk : ∀ h : (ι → ℝ) → ℝ,
      (PowerSeries.mk fun k ↦ smoothPullback φ (fun y ↦ PowerSeries.coeff k (PowerSeries.C (h y)))
        x) = PowerSeries.C (smoothPullback φ h x) := fun h ↦ by
    apply PowerSeries.ext; intro k; cases k with
    | zero => simp
    | succ m =>
      simp only [PowerSeries.coeff_mk, PowerSeries.coeff_C_of_ne_zero (Nat.succ_ne_zero m)]
      simpa using smoothPullback_const φ 0 x
  rw [bulletProductSeries_def, bulletProduct_def, hmk f, hmk g]

omit [DecidableEq ι] in
private lemma contDiff_coeff_mul_ps {A B : (ι → ℝ) → MvPowerSeries ι ℝ}
    (hA : ∀ α, ContDiff ℝ ⊤ (fun x ↦ coeff α (A x)))
    (hB : ∀ α, ContDiff ℝ ⊤ (fun x ↦ coeff α (B x))) (α : ι →₀ ℕ) :
    ContDiff ℝ ⊤ (fun x ↦ coeff α (A x * B x)) := by
  classical simp_rw [coeff_mul]; exact ContDiff.sum fun p _ ↦ (hA p.1).mul (hB p.2)

omit [DecidableEq ι] in
private lemma contDiff_coeff_prod_ps {κ : Type*} (s : Finset κ)
    {F : κ → (ι → ℝ) → MvPowerSeries ι ℝ}
    (hF : ∀ r ∈ s, ∀ α, ContDiff ℝ ⊤ (fun x ↦ coeff α (F r x))) :
    ∀ α, ContDiff ℝ ⊤ (fun x ↦ coeff α (∏ r ∈ s, F r x)) := by
  induction s using Finset.cons_induction with
  | empty => intro α; simp only [Finset.prod_empty]; exact contDiff_const
  | cons a s ha ih =>
    intro α; simp_rw [Finset.prod_cons]
    exact contDiff_coeff_mul_ps (hF a (Finset.mem_cons_self a s))
      (ih fun r hr ↦ hF r (Finset.mem_cons_of_mem hr)) α

omit [DecidableEq ι] in
private lemma contDiff_iterPDerivFin_ps {k : ℕ} (I : Fin k → ι)
    {F : (ι → ℝ) → MvPowerSeries ι ℝ}
    (hF : ∀ α, ContDiff ℝ ⊤ (fun y ↦ coeff α (F y))) (β : ι →₀ ℕ) :
    ContDiff ℝ ⊤ (fun y ↦ coeff β (iterPDerivFin k I (F y))) := by
  induction k generalizing β with
  | zero => simp only [iterPDerivFin_zero]; exact hF β
  | succ t ih =>
    simp_rw [iterPDerivFin_succ, coeff_pderiv]; exact (ih (Fin.tail I) _).mul contDiff_const

/-- Smoothness of every `ħ^n`-coefficient of `bulletProductSeries`. -/
theorem smooth_coeff_bulletProductSeries (φ : FormalExpMap ι)
    {P : (ι → ℝ) → ι → ι → MvPowerSeries ι ℝ}
    (hP : ∀ i j α, ContDiff ℝ ⊤ (fun x ↦ coeff α (P x i j)))
    {f g : (ι → ℝ) → PowerSeries ℝ}
    (hf : ∀ k, ContDiff ℝ ⊤ (fun x ↦ PowerSeries.coeff k (f x)))
    (hg : ∀ k, ContDiff ℝ ⊤ (fun x ↦ PowerSeries.coeff k (g x))) (n : ℕ) :
    ContDiff ℝ ⊤ (fun x ↦ PowerSeries.coeff n (bulletProductSeries φ P f g x)) := by
  simp_rw [coeff_bulletProductSeries, ← coeff_zero_eq_constantCoeff_apply]
  refine ContDiff.sum fun p _ ↦ ContDiff.sum fun q _ ↦ ?_
  simp_rw [symplecticStarTerm_def, coeff_smul, bivectorContract_def, map_sum]
  refine ContDiff.mul contDiff_const (ContDiff.sum fun I _ ↦ ContDiff.sum fun J _ ↦ ?_)
  exact contDiff_coeff_mul_ps
    (contDiff_coeff_mul_ps (contDiff_coeff_prod_ps Finset.univ fun r _ ↦ hP (I r) (J r))
      (contDiff_iterPDerivFin_ps I (smooth_coeff_smoothPullback φ (hf q.1))))
    (contDiff_iterPDerivFin_ps J (smooth_coeff_smoothPullback φ (hg q.2))) 0

/-- Smoothness of every `ħ^n`-coefficient of `bulletProduct`. -/
theorem smooth_coeff_bulletProduct (φ : FormalExpMap ι)
    {P : (ι → ℝ) → ι → ι → MvPowerSeries ι ℝ}
    (hP : ∀ i j α, ContDiff ℝ ⊤ (fun x ↦ coeff α (P x i j)))
    {f g : (ι → ℝ) → ℝ} (hf : ContDiff ℝ ⊤ f) (hg : ContDiff ℝ ⊤ g) (n : ℕ) :
    ContDiff ℝ ⊤ (fun x ↦ PowerSeries.coeff n (bulletProduct φ P f g x)) := by
  have hC : ∀ h : (ι → ℝ) → ℝ, ContDiff ℝ ⊤ h →
      ∀ k, ContDiff ℝ ⊤ (fun x ↦ PowerSeries.coeff k (PowerSeries.C (h x))) := fun h hh k ↦ by
    cases k with
    | zero => simpa using hh
    | succ m => simp [PowerSeries.coeff_C_of_ne_zero (Nat.succ_ne_zero m), contDiff_const]
  simpa only [bulletProductSeries_C] using
    smooth_coeff_bulletProductSeries φ hP (hC f hf) (hC g hg) n

end BulletProduct

/-! ## Section 2: Non-Associativity of the Bullet Product -/

section BulletNonAssoc

private abbrev Sympl2 := Fin 1 ⊕ Fin 1
private abbrev qCoord : Sympl2 := Sum.inl 0
private abbrev pCoord : Sympl2 := Sum.inr 0

private lemma sympl2_eq_or (i : Sympl2) : i = qCoord ∨ i = pCoord := by
  rcases i with a | b
  · exact Or.inl (congrArg Sum.inl (Subsingleton.elim a 0))
  · exact Or.inr (congrArg Sum.inr (Subsingleton.elim b 0))

private lemma sympl2_sum (F : Sympl2 → MvPowerSeries Sympl2 ℝ) :
    (∑ i : Sympl2, F i) = F qCoord + F pCoord := by
  rw [Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton, Finset.sum_singleton]; rfl

private lemma sympl2_card_p_add_q {n : ℕ} (I : Fin n → Sympl2) :
    (Finset.univ.filter fun r : Fin n ↦ I r = pCoord).card +
      (Finset.univ.filter fun r : Fin n ↦ I r = qCoord).card = n := by
  have hdisj : Disjoint (Finset.univ.filter fun r : Fin n ↦ I r = pCoord)
      (Finset.univ.filter fun r : Fin n ↦ I r = qCoord) := by
    rw [Finset.disjoint_filter]; intro r _ h1 h2; rw [h1] at h2; exact absurd h2 (by decide)
  rw [← Finset.card_union_of_disjoint hdisj]
  have hunion : (Finset.univ.filter fun r : Fin n ↦ I r = pCoord) ∪
      (Finset.univ.filter fun r : Fin n ↦ I r = qCoord) = Finset.univ := by
    ext r; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact (sympl2_eq_or (I r)).symm
  rw [hunion, Finset.card_univ, Fintype.card_fin]

private lemma coeff_X_pow_three (α : Sympl2 →₀ ℕ) :
    coeff α ((X pCoord : MvPowerSeries Sympl2 ℝ) ^ 3) =
      if α = Finsupp.single pCoord 3 then 1 else 0 := by
  have h1 : (X pCoord : MvPowerSeries Sympl2 ℝ) ^ 3 =
      monomial (Finsupp.single pCoord 3) (1 : ℝ) := by
    rw [pow_succ, pow_succ, pow_one, X, monomial_mul_monomial, monomial_mul_monomial]
    simp [← Finsupp.single_add]
  rw [h1, coeff_monomial, eq_comm]

private def cubicShearExpMap : FormalExpMap Sympl2 where
  series x
    | Sum.inl _ => C (x qCoord) + X qCoord + X pCoord ^ 3
    | Sum.inr _ => C (x pCoord) + X pCoord
  smooth_coeff i α := by
    rcases i with a | b
    · simp only [map_add, coeff_C, coeff_X, coeff_X_pow_three]
      refine ContDiff.add (ContDiff.add ?_ contDiff_const) contDiff_const
      split_ifs
      · exact contDiff_apply ℝ (fun _ : Sympl2 ↦ ℝ) qCoord
      · exact contDiff_const
    · simp only [map_add, coeff_C, coeff_X]
      refine ContDiff.add ?_ contDiff_const
      split_ifs
      · exact contDiff_apply ℝ (fun _ : Sympl2 ↦ ℝ) pCoord
      · exact contDiff_const
  constantCoeff_eq x i := by
    rcases i with a | b
    · obtain rfl : a = 0 := Subsingleton.elim a 0; simp
    · obtain rfl : b = 0 := Subsingleton.elim b 0; simp
  linear_eq x i j := by
    have h0 : Finsupp.single j 1 ≠ (0 : Sympl2 →₀ ℕ) := fun h ↦ by
      simpa using DFunLike.congr_fun h j
    have h3 : Finsupp.single j 1 ≠ Finsupp.single pCoord 3 := fun h ↦ by
      have hp := DFunLike.congr_fun h pCoord
      by_cases hjp : j = pCoord
      · subst hjp; simp at hp
      · simp [Finsupp.single_eq_of_ne (Ne.symm hjp)] at hp
    rcases i with a | b
    · obtain rfl : a = 0 := Subsingleton.elim a 0
      have heq : (Finsupp.single j 1 = Finsupp.single qCoord 1) ↔ qCoord = j := by
        rw [Finsupp.single_left_inj one_ne_zero, eq_comm]
      simp [map_add, coeff_C, coeff_X, coeff_X_pow_three, h0, h3, heq]
    · obtain rfl : b = 0 := Subsingleton.elim b 0
      have heq : (Finsupp.single j 1 = Finsupp.single pCoord 1) ↔ pCoord = j := by
        rw [Finsupp.single_left_inj one_ne_zero, eq_comm]
      simp [map_add, coeff_C, coeff_X, h0, heq]

private lemma pderiv_cubicShear (x : Sympl2 → ℝ) :
    pderiv (R := ℝ) qCoord (cubicShearExpMap.series x qCoord) = 1 ∧
    pderiv (R := ℝ) pCoord (cubicShearExpMap.series x qCoord) = 3 * X pCoord ^ 2 ∧
    pderiv (R := ℝ) qCoord (cubicShearExpMap.series x pCoord) = 0 ∧
    pderiv (R := ℝ) pCoord (cubicShearExpMap.series x pCoord) = 1 := by
  have hqp : qCoord ≠ pCoord := by decide
  exact ⟨by change pderiv (R := ℝ) qCoord (C (x qCoord) + X qCoord + X pCoord ^ 3) = 1
            simp [map_add, hqp.symm],
    by change pderiv (R := ℝ) pCoord (C (x qCoord) + X qCoord + X pCoord ^ 3) = 3 * X pCoord ^ 2
       simp [map_add, hqp],
    by change pderiv (R := ℝ) qCoord (C (x pCoord) + X pCoord) = 0; simp [map_add, hqp.symm],
    by change pderiv (R := ℝ) pCoord (C (x pCoord) + X pCoord) = 1; simp [map_add]⟩

private lemma fiberJacobianInv_cubicShear (x : Sympl2 → ℝ) :
    fiberJacobianInv cubicShearExpMap x = Matrix.of fun i j : Sympl2 ↦
      match i, j with
      | Sum.inl _, Sum.inl _ => (1 : MvPowerSeries Sympl2 ℝ)
      | Sum.inl _, Sum.inr _ => -(3 * X pCoord ^ 2)
      | Sum.inr _, Sum.inl _ => 0
      | Sum.inr _, Sum.inr _ => 1 := by
  let M : Matrix Sympl2 Sympl2 (MvPowerSeries Sympl2 ℝ) := Matrix.of fun i j ↦
    match i, j with
    | Sum.inl _, Sum.inl _ => 1
    | Sum.inl _, Sum.inr _ => -(3 * X pCoord ^ 2)
    | Sum.inr _, Sum.inl _ => 0
    | Sum.inr _, Sum.inr _ => 1
  have hMJ : M * fiberJacobian cubicShearExpMap x = 1 := by
    have hp := pderiv_cubicShear x; ext i j
    simp only [Matrix.mul_apply, sympl2_sum, Matrix.one_apply, fiberJacobian_apply]
    rcases sympl2_eq_or i with rfl | rfl <;> rcases sympl2_eq_or j with rfl | rfl <;>
      simp [M, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2]
  calc
    fiberJacobianInv cubicShearExpMap x
        = (M * fiberJacobian cubicShearExpMap x) * fiberJacobianInv cubicShearExpMap x := by
          rw [hMJ, Matrix.one_mul]
    _ = M := by rw [Matrix.mul_assoc, mul_fiberJacobianInv, Matrix.mul_one]

private lemma darbouxPoisson1_qp : darbouxPoisson 1 qCoord pCoord = 1 := by
  change (if (0 : Fin 1) = 0 then (1 : ℝ) else 0) = 1; simp

private lemma darbouxPoisson1_pq : darbouxPoisson 1 pCoord qCoord = -1 := by
  change (if (0 : Fin 1) = 0 then (-1 : ℝ) else 0) = -1; simp

private lemma pullbackBivector_cubicShear (x : Sympl2 → ℝ) (i j : Sympl2) :
    pullbackBivector cubicShearExpMap (fun _ ↦ darbouxPoisson 1) x i j =
      C (darbouxPoisson 1 i j) := by
  rw [pullbackBivector_def]
  simp_rw [smoothPullback_const, fiberJacobianInv_cubicShear, sympl2_sum]
  rcases sympl2_eq_or i with rfl | rfl <;> rcases sympl2_eq_or j with rfl | rfl <;>
    simp [darbouxPoisson1_qp, darbouxPoisson1_pq, darbouxPoisson_inl_inl, darbouxPoisson_inr_inr]

private def HasDivThreeP (k : ℕ) (σ : MvPowerSeries Sympl2 ℝ) : Prop :=
  ∀ α : Sympl2 →₀ ℕ, coeff α σ ≠ 0 → 3 ∣ α pCoord ∧ α qCoord ≤ k

private lemma HasDivThreeP.mul {a b : ℕ} {σ τ : MvPowerSeries Sympl2 ℝ}
    (hσ : HasDivThreeP a σ) (hτ : HasDivThreeP b τ) : HasDivThreeP (a + b) (σ * τ) := by
  intro α hα; rw [coeff_mul] at hα
  obtain ⟨⟨β, γ⟩, hmem, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hα
  have h1 := hσ β (left_ne_zero_of_mul hne)
  have h2 := hτ γ (right_ne_zero_of_mul hne)
  rw [← Finset.mem_antidiagonal.mp hmem, Finsupp.add_apply, Finsupp.add_apply]
  exact ⟨dvd_add h1.1 h2.1, Nat.add_le_add h1.2 h2.2⟩

private lemma hasDivThreeP_shearQ_pow (x : Sympl2 → ℝ) (m : ℕ) :
    HasDivThreeP m (cubicShearExpMap.series x qCoord ^ m) := by
  induction m with
  | zero =>
    intro α hα; simp only [pow_zero, coeff_one] at hα
    have hα0 : α = 0 := by by_contra h; exact hα (by simp [h])
    subst hα0; simp
  | succ k ih =>
    rw [pow_succ]; refine ih.mul fun α hα ↦ ?_
    change coeff α (C (x qCoord) + X qCoord + X pCoord ^ 3) ≠ 0 at hα
    simp only [map_add, coeff_C, coeff_X, coeff_X_pow_three] at hα
    by_cases h0 : α = 0
    · subst h0; simp
    · by_cases hq : α = Finsupp.single qCoord 1
      · subst hq; simp
      · by_cases hp : α = Finsupp.single pCoord 3
        · subst hp; simp
        · exact (hα (by simp [h0, hq, hp])).elim

private lemma coeff_iterPDerivFin_eq_zero_of_coeff_zero {n : ℕ} (I : Fin n → Sympl2)
    (σ : MvPowerSeries Sympl2 ℝ) (β : Sympl2 →₀ ℕ)
    (h : coeff (β + ∑ r : Fin n, Finsupp.single (I r) 1) σ = 0) :
    coeff β (iterPDerivFin n I σ) = 0 := by
  induction n generalizing β with
  | zero => simpa using h
  | succ k ih =>
    rw [iterPDerivFin_succ, coeff_pderiv]
    have hsum : (β + Finsupp.single (I 0) 1) +
        ∑ r : Fin k, Finsupp.single (Fin.tail I r) 1 =
        β + ∑ r : Fin (k + 1), Finsupp.single (I r) 1 := by
      rw [Fin.sum_univ_succ, add_assoc]; rfl
    rw [ih (Fin.tail I) (β + Finsupp.single (I 0) 1) (by rwa [hsum]), zero_mul]

private lemma constantCoeff_iterPDerivFin_eq_zero_of_hasDivThreeP {n m : ℕ} (I : Fin n → Sympl2)
    {σ : MvPowerSeries Sympl2 ℝ} (hσ : HasDivThreeP m σ)
    (hcond : ¬(3 ∣ (∑ r : Fin n, Finsupp.single (I r) 1) pCoord ∧
      (∑ r : Fin n, Finsupp.single (I r) 1) qCoord ≤ m)) :
    constantCoeff (iterPDerivFin n I σ) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  refine coeff_iterPDerivFin_eq_zero_of_coeff_zero I σ 0 ?_
  rw [zero_add]; by_contra hne; exact hcond (hσ _ hne)

private lemma count_single_eq_card {n : ℕ} (I : Fin n → Sympl2) (c : Sympl2) :
    (∑ r : Fin n, Finsupp.single (I r) 1) c =
      (Finset.univ.filter fun r : Fin n ↦ I r = c).card := by
  rw [show (∑ r : Fin n, Finsupp.single (I r) 1) c =
      Finsupp.applyAddHom c (∑ r : Fin n, Finsupp.single (I r) 1) from rfl,
    map_sum, Finset.card_filter]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  change (Finsupp.single (I r) 1) c = _
  by_cases h : I r = c <;> simp [h]

private lemma constantCoeff_bivectorContract_shearQ_eq_zero {n a b : ℕ} (x : Sympl2 → ℝ)
    (h1 : n = 1 ∨ n = 2 ∨ (n = 3 ∧ a < 3 ∧ b < 3)) :
    constantCoeff (bivectorContract n (fun i j ↦ C (darbouxPoisson 1 i j))
      (cubicShearExpMap.series x qCoord ^ a) (cubicShearExpMap.series x qCoord ^ b)) = 0 := by
  rw [bivectorContract_def, map_sum]
  refine Finset.sum_eq_zero fun I _ ↦ ?_; rw [map_sum]
  refine Finset.sum_eq_zero fun J _ ↦ ?_; simp only [map_mul]
  by_cases hprod : ∀ r : Fin n, darbouxPoisson 1 (I r) (J r) ≠ 0
  · have hswap : ∀ r : Fin n, J r = pCoord ↔ I r = qCoord := fun r ↦ by
      have hr := hprod r
      rcases sympl2_eq_or (I r) with hi | hi <;> rcases sympl2_eq_or (J r) with hj | hj <;>
        simp [hi, hj, darbouxPoisson1_qp, darbouxPoisson1_pq, darbouxPoisson_inl_inl,
          darbouxPoisson_inr_inr, qCoord, pCoord] at hr ⊢
    have hswap' : ∀ r : Fin n, J r = qCoord ↔ I r = pCoord := fun r ↦ by
      have hr := hprod r
      rcases sympl2_eq_or (I r) with hi | hi <;> rcases sympl2_eq_or (J r) with hj | hj <;>
        simp [hi, hj, darbouxPoisson1_qp, darbouxPoisson1_pq, darbouxPoisson_inl_inl,
          darbouxPoisson_inr_inr, qCoord, pCoord] at hr ⊢
    have hJp : (∑ r : Fin n, Finsupp.single (J r) 1) pCoord =
        (Finset.univ.filter fun r : Fin n ↦ I r = qCoord).card := by
      rw [count_single_eq_card]; congr 1; ext r; simp [hswap r]
    have hJq : (∑ r : Fin n, Finsupp.single (J r) 1) qCoord =
        (Finset.univ.filter fun r : Fin n ↦ I r = pCoord).card := by
      rw [count_single_eq_card]; congr 1; ext r; simp [hswap' r]
    by_cases hIok : 3 ∣ (∑ r : Fin n, Finsupp.single (I r) 1) pCoord ∧
        (∑ r : Fin n, Finsupp.single (I r) 1) qCoord ≤ a
    · have hJnot : ¬(3 ∣ (∑ r : Fin n, Finsupp.single (J r) 1) pCoord ∧
          (∑ r : Fin n, Finsupp.single (J r) 1) qCoord ≤ b) := by
        intro hJok
        rw [count_single_eq_card, count_single_eq_card] at hIok
        rw [hJp, hJq] at hJok
        have hsum := sympl2_card_p_add_q I
        have hdvd : 3 ∣ n := by rw [← hsum]; exact dvd_add hIok.1 hJok.1
        rcases h1 with rfl | rfl | ⟨rfl, ha, hb⟩ <;> omega
      rw [constantCoeff_iterPDerivFin_eq_zero_of_hasDivThreeP J (hasDivThreeP_shearQ_pow x b) hJnot,
        mul_zero]
    · rw [constantCoeff_iterPDerivFin_eq_zero_of_hasDivThreeP I (hasDivThreeP_shearQ_pow x a) hIok,
        mul_zero, zero_mul]
  · push Not at hprod; obtain ⟨r₀, hr₀⟩ := hprod
    have hzp : (∏ r : Fin n, C (darbouxPoisson 1 (I r) (J r)) : MvPowerSeries Sympl2 ℝ) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ r₀) (by simp [hr₀])
    rw [hzp, map_zero, zero_mul, zero_mul]

private lemma smoothPullback_cubicShear_pow (m : ℕ) (x : Sympl2 → ℝ) :
    smoothPullback cubicShearExpMap (fun y : Sympl2 → ℝ ↦ (y qCoord) ^ m) x =
      cubicShearExpMap.series x qCoord ^ m := by
  have hpoly : (fun y : Sympl2 → ℝ ↦ (y qCoord) ^ m) =
      fun y ↦ MvPolynomial.eval y ((MvPolynomial.X qCoord : MvPolynomial Sympl2 ℝ) ^ m) := by
    ext y; simp
  rw [hpoly, smoothPullback_eq_polyPullback, polyPullback_apply, map_pow, MvPolynomial.aeval_X]

private lemma coeff_bulletProduct_pow_eq_zero {a b k : ℕ}
    (hk : k = 1 ∨ k = 2 ∨ (k = 3 ∧ a < 3 ∧ b < 3)) (x : Sympl2 → ℝ) :
    PowerSeries.coeff k (bulletProduct cubicShearExpMap (fun _ i j ↦ C (darbouxPoisson 1 i j))
      (fun y ↦ (y qCoord) ^ a) (fun y ↦ (y qCoord) ^ b) x) = 0 := by
  rw [bulletProduct_def, PowerSeries.coeff_map, coeff_symplecticStar_C, symplecticStarTerm_def,
    ← coeff_zero_eq_constantCoeff_apply, coeff_smul, coeff_zero_eq_constantCoeff_apply,
    smoothPullback_cubicShear_pow, smoothPullback_cubicShear_pow,
    constantCoeff_bivectorContract_shearQ_eq_zero x hk, mul_zero]

private lemma constantCoeff_bivectorContract_three_q_q3 (x : Sympl2 → ℝ) :
    constantCoeff (bivectorContract 3 (fun i j ↦ C (darbouxPoisson 1 i j))
      (cubicShearExpMap.series x qCoord ^ 1) (cubicShearExpMap.series x qCoord ^ 3)) = -36 := by
  let I₀ : Fin 3 → Sympl2 := fun _ ↦ pCoord
  let J₀ : Fin 3 → Sympl2 := fun _ ↦ qCoord
  rw [bivectorContract_def, map_sum, Finset.sum_eq_single I₀]
  · rw [map_sum, Finset.sum_eq_single J₀]
    · simp only [map_mul, map_prod, constantCoeff_C, pow_one]
      have hprod : (∏ r : Fin 3, darbouxPoisson 1 (I₀ r) (J₀ r)) = -1 := by
        simp [I₀, J₀, darbouxPoisson1_pq]; norm_num
      have hC3 : (3 : MvPowerSeries Sympl2 ℝ) = C (3 : ℝ) := rfl
      have hC2 : (2 : MvPowerSeries Sympl2 ℝ) = C (2 : ℝ) := rfl
      have hI : constantCoeff (iterPDerivFin 3 I₀ (cubicShearExpMap.series x qCoord)) = 6 := by
        have hstep : iterPDerivFin 3 I₀ (cubicShearExpMap.series x qCoord) =
            pderiv (R := ℝ) pCoord (pderiv (R := ℝ) pCoord
              (pderiv (R := ℝ) pCoord (cubicShearExpMap.series x qCoord))) := by
          rw [iterPDerivFin_succ, iterPDerivFin_succ, iterPDerivFin_succ, iterPDerivFin_zero]; rfl
        rw [hstep, (pderiv_cubicShear x).2.1, hC3]
        simp [Derivation.leibniz, pderiv_C, hC2, smul_eq_mul]; norm_num
      have hJ : constantCoeff (iterPDerivFin 3 J₀ (cubicShearExpMap.series x qCoord ^ 3)) = 6 := by
        have hq := (pderiv_cubicShear x).1
        have hstep : iterPDerivFin 3 J₀ (cubicShearExpMap.series x qCoord ^ 3) =
            pderiv (R := ℝ) qCoord (pderiv (R := ℝ) qCoord
              (pderiv (R := ℝ) qCoord (cubicShearExpMap.series x qCoord ^ 3))) := by
          rw [iterPDerivFin_succ, iterPDerivFin_succ, iterPDerivFin_succ, iterPDerivFin_zero]; rfl
        have hd1 : pderiv (R := ℝ) qCoord (cubicShearExpMap.series x qCoord ^ 3) =
            C (3 : ℝ) * cubicShearExpMap.series x qCoord ^ 2 := by
          rw [pderiv_pow, hq, mul_one]; rfl
        have hd2 : pderiv (R := ℝ) qCoord (C (3 : ℝ) * cubicShearExpMap.series x qCoord ^ 2) =
            C (6 : ℝ) * cubicShearExpMap.series x qCoord := by
          rw [Derivation.leibniz, pderiv_C, smul_zero, add_zero, smul_eq_mul, pderiv_pow, hq,
            mul_one, pow_one, Nat.cast_ofNat, hC2, ← mul_assoc, ← map_mul]
          norm_num
        have hd3 : pderiv (R := ℝ) qCoord (C (6 : ℝ) * cubicShearExpMap.series x qCoord) =
            C (6 : ℝ) := by
          rw [Derivation.leibniz, pderiv_C, smul_zero, add_zero, smul_eq_mul, hq, mul_one]
        rw [hstep, hd1, hd2, hd3, constantCoeff_C]
      rw [hprod, hI, hJ]; norm_num
    · intro J _ hJne; simp only [map_mul]
      by_cases hJ : ∀ r : Fin 3, J r = qCoord
      · exact (hJne (funext hJ)).elim
      · push Not at hJ; obtain ⟨r₀, hr₀⟩ := hJ
        have hrp : J r₀ = pCoord := (sympl2_eq_or (J r₀)).resolve_left hr₀
        have hzp : (∏ r : Fin 3, C (darbouxPoisson 1 (I₀ r) (J r)) : MvPowerSeries Sympl2 ℝ) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ r₀)
            (by simp [I₀, hrp, pCoord, darbouxPoisson_inr_inr])
        rw [hzp, map_zero, zero_mul, zero_mul]
    · simp
  · intro I _ hIne; rw [map_sum]; refine Finset.sum_eq_zero fun J _ ↦ ?_; simp only [map_mul]
    have hInot : ¬(3 ∣ (∑ r : Fin 3, Finsupp.single (I r) 1) pCoord ∧
        (∑ r : Fin 3, Finsupp.single (I r) 1) qCoord ≤ 1) := by
      rw [count_single_eq_card, count_single_eq_card]
      have hsum := sympl2_card_p_add_q I
      intro ⟨hdvd, hle⟩
      have hcard : (Finset.univ.filter fun r : Fin 3 ↦ I r = pCoord).card = 3 := by omega
      have hlt := Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
        (by rw [hcard, Finset.card_univ, Fintype.card_fin])
      have hall : ∀ r : Fin 3, I r = pCoord := fun r ↦ by
        have hmem : r ∈ Finset.univ.filter (fun u : Fin 3 ↦ I u = pCoord) :=
          hlt.symm ▸ Finset.mem_univ r
        exact (Finset.mem_filter.mp hmem).2
      exact hIne (funext hall)
    rw [constantCoeff_iterPDerivFin_eq_zero_of_hasDivThreeP I (hasDivThreeP_shearQ_pow x 1) hInot,
      mul_zero, zero_mul]
  · simp

/-- Non-associativity of the naive bullet product `bulletProductSeries` (Section 3.4 Remark 3.1,
line `1639`):
there exists a symplectic formal exponential map `φ` preserving `darbouxPoisson 1`, smooth
functions `f, g, h`, and a point `x` where `(f • g) • h ≠ f • (g • h)`. -/
theorem bulletProduct_not_assoc :
    ∃ (φ : FormalExpMap (Fin 1 ⊕ Fin 1)),
      (∀ x i j, pullbackBivector φ (fun _ ↦ darbouxPoisson 1) x i j =
        C (darbouxPoisson 1 i j)) ∧
      ∃ (f g h : (Fin 1 ⊕ Fin 1 → ℝ) → ℝ) (x : Fin 1 ⊕ Fin 1 → ℝ),
        ContDiff ℝ ⊤ f ∧ ContDiff ℝ ⊤ g ∧ ContDiff ℝ ⊤ h ∧
        bulletProductSeries φ (fun _ i j ↦ C (darbouxPoisson 1 i j))
          (bulletProductSeries φ (fun _ i j ↦ C (darbouxPoisson 1 i j))
            (fun y ↦ PowerSeries.C (f y)) (fun y ↦ PowerSeries.C (g y)))
          (fun y ↦ PowerSeries.C (h y)) x ≠
        bulletProductSeries φ (fun _ i j ↦ C (darbouxPoisson 1 i j))
          (fun y ↦ PowerSeries.C (f y))
          (bulletProductSeries φ (fun _ i j ↦ C (darbouxPoisson 1 i j))
            (fun y ↦ PowerSeries.C (g y)) (fun y ↦ PowerSeries.C (h y))) x := by
  let f : (Sympl2 → ℝ) → ℝ := fun y ↦ y qCoord
  let g : (Sympl2 → ℝ) → ℝ := fun y ↦ y qCoord
  let h : (Sympl2 → ℝ) → ℝ := fun y ↦ (y qCoord) ^ 2
  let P₀ : (Sympl2 → ℝ) → Sympl2 → Sympl2 → MvPowerSeries Sympl2 ℝ :=
    fun _ i j ↦ C (darbouxPoisson 1 i j)
  refine ⟨cubicShearExpMap, pullbackBivector_cubicShear, f, g, h, 0,
    contDiff_apply ℝ (fun _ : Sympl2 ↦ ℝ) qCoord,
    contDiff_apply ℝ (fun _ : Sympl2 ↦ ℝ) qCoord,
    (contDiff_apply ℝ (fun _ : Sympl2 ↦ ℝ) qCoord).pow 2, ?_⟩
  intro heq; have hc3 := congrArg (PowerSeries.coeff 3) heq
  have hfg0 : ∀ y, PowerSeries.coeff 0 (bulletProductSeries cubicShearExpMap P₀
      (fun z ↦ PowerSeries.C (f z)) (fun z ↦ PowerSeries.C (g z)) y) = (y qCoord) ^ 2 := fun y ↦ by
    rw [bulletProductSeries_C, coeff_zero_bulletProduct]; simp [f, g, sq]
  have hfg_pos : ∀ k, 1 ≤ k → k ≤ 3 → ∀ y, PowerSeries.coeff k (bulletProductSeries
      cubicShearExpMap P₀ (fun z ↦ PowerSeries.C (f z)) (fun z ↦ PowerSeries.C (g z)) y) = 0 := by
    intro k hk1 hk3 y; rw [bulletProductSeries_C]
    have h1 : f = fun z ↦ (z qCoord) ^ 1 := funext fun z ↦ by simp [f]
    rw [show g = f from rfl, h1]; exact coeff_bulletProduct_pow_eq_zero (by omega) y
  have hgh0 : ∀ y, PowerSeries.coeff 0 (bulletProductSeries cubicShearExpMap P₀
      (fun z ↦ PowerSeries.C (g z)) (fun z ↦ PowerSeries.C (h z)) y) = (y qCoord) ^ 3 := fun y ↦ by
    rw [bulletProductSeries_C, coeff_zero_bulletProduct]; simp [g, h]; ring
  have hgh_pos : ∀ k, 1 ≤ k → k ≤ 3 → ∀ y, PowerSeries.coeff k (bulletProductSeries
      cubicShearExpMap P₀ (fun z ↦ PowerSeries.C (g z)) (fun z ↦ PowerSeries.C (h z)) y) = 0 := by
    intro k hk1 hk3 y; rw [bulletProductSeries_C]
    have hg1 : g = fun z ↦ (z qCoord) ^ 1 := funext fun z ↦ by simp [g]
    rw [hg1]; exact coeff_bulletProduct_pow_eq_zero (by omega) y
  have hL : PowerSeries.coeff 3 (bulletProductSeries cubicShearExpMap P₀
      (bulletProductSeries cubicShearExpMap P₀
        (fun y ↦ PowerSeries.C (f y)) (fun y ↦ PowerSeries.C (g y)))
      (fun y ↦ PowerSeries.C (h y)) 0) = 0 := by
    rw [coeff_bulletProductSeries]
    refine Finset.sum_eq_zero fun p hp ↦ Finset.sum_eq_zero fun q hq ↦ ?_
    have hp_add := Finset.mem_antidiagonal.mp hp; have hq_add := Finset.mem_antidiagonal.mp hq
    by_cases hq2 : q.2 = 0
    · by_cases hq1 : q.1 = 0
      · have hp1 : p.1 = 3 := by omega
        rw [hq1, hq2, hp1, show (fun y ↦ PowerSeries.coeff 0 (bulletProductSeries cubicShearExpMap
            P₀ (fun z ↦ PowerSeries.C (f z)) (fun z ↦ PowerSeries.C (g z)) y)) =
            fun y ↦ (y qCoord) ^ 2 from funext hfg0,
          show (fun y ↦ PowerSeries.coeff 0 (PowerSeries.C (h y))) = fun y ↦ (y qCoord) ^ 2 from
            funext fun y ↦ by simp [h],
          symplecticStarTerm_def, ← coeff_zero_eq_constantCoeff_apply, coeff_smul,
          coeff_zero_eq_constantCoeff_apply, smoothPullback_cubicShear_pow,
          constantCoeff_bivectorContract_shearQ_eq_zero (n := 3) (a := 2) (b := 2) 0 (by omega),
          mul_zero]
      · rw [show (fun y ↦ PowerSeries.coeff q.1 (bulletProductSeries cubicShearExpMap P₀
            (fun z ↦ PowerSeries.C (f z)) (fun z ↦ PowerSeries.C (g z)) y)) = fun _ ↦ 0 from
            funext (hfg_pos q.1 (by omega) (by omega)), smoothPullback_const]
        simp [symplecticStarTerm_def, bivectorContract_def]
    · rw [show (fun y ↦ PowerSeries.coeff q.2 (PowerSeries.C (h y))) = fun _ ↦ 0 from
          funext fun y ↦ PowerSeries.coeff_C_of_ne_zero hq2, smoothPullback_const]
      simp [symplecticStarTerm_def, bivectorContract_def]
  have hR : PowerSeries.coeff 3 (bulletProductSeries cubicShearExpMap P₀
      (fun y ↦ PowerSeries.C (f y))
      (bulletProductSeries cubicShearExpMap P₀
        (fun y ↦ PowerSeries.C (g y)) (fun y ↦ PowerSeries.C (h y))) 0) = -(3 / 32 : ℝ) := by
    rw [coeff_bulletProductSeries, Finset.sum_eq_single (3, 0)]
    · rw [Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
        show (fun y ↦ PowerSeries.coeff 0 (bulletProductSeries cubicShearExpMap P₀
          (fun z ↦ PowerSeries.C (g z)) (fun z ↦ PowerSeries.C (h z)) y)) =
          fun y ↦ (y qCoord) ^ 3 from funext hgh0,
        show (fun y ↦ PowerSeries.coeff 0 (PowerSeries.C (f y))) = fun y ↦ (y qCoord) ^ 1 from
          funext fun y ↦ by simp [f],
        symplecticStarTerm_def, ← coeff_zero_eq_constantCoeff_apply, coeff_smul,
        coeff_zero_eq_constantCoeff_apply, smoothPullback_cubicShear_pow,
        smoothPullback_cubicShear_pow, constantCoeff_bivectorContract_three_q_q3]
      norm_num
    · rintro ⟨p1, p2⟩ hp hne; refine Finset.sum_eq_zero fun q hq ↦ ?_
      have hp_add := Finset.mem_antidiagonal.mp hp; have hq_add := Finset.mem_antidiagonal.mp hq
      have hp2 : p2 ≠ 0 := fun h0 ↦ hne (Prod.ext (by omega) h0)
      by_cases hq1 : q.1 = 0
      · rw [show (fun y ↦ PowerSeries.coeff q.2 (bulletProductSeries cubicShearExpMap P₀
            (fun z ↦ PowerSeries.C (g z)) (fun z ↦ PowerSeries.C (h z)) y)) = fun _ ↦ 0 from
            funext (hgh_pos q.2 (by omega) (by omega)), smoothPullback_const]
        simp [symplecticStarTerm_def, bivectorContract_def]
      · rw [show (fun y ↦ PowerSeries.coeff q.1 (PowerSeries.C (f y))) = fun _ ↦ 0 from
            funext fun y ↦ PowerSeries.coeff_C_of_ne_zero hq1, smoothPullback_const]
        simp [symplecticStarTerm_def, bivectorContract_def]
    · simp
  rw [hL, hR] at hc3; norm_num at hc3

end BulletNonAssoc

/-! ## Section 3: All-Orders Fedosov Quantization Map `ρ` -/

section QuantizationMap
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma coeff_modifiedDeformedConn_of_vanish_lt (φ : FormalExpMap ι)
    (P : (ι → ℝ) → ι → ι → MvPowerSeries ι ℝ)
    (γ : (ι → ℝ) → ι → PowerSeries (MvPowerSeries ι ℝ))
    {σ : (ι → ℝ) → PowerSeries (MvPowerSeries ι ℝ)} {k : ℕ}
    (hlt : ∀ m < k, ∀ y, PowerSeries.coeff m (σ y) = 0) (x : ι → ℝ) (l : ι) :
    PowerSeries.coeff k (modifiedDeformedConn φ P γ σ x l) =
      grothendieckConn φ (fun y ↦ PowerSeries.coeff k (σ y)) x l := by
  simp only [modifiedDeformedConn_def, map_add, map_sub, coeff_deformedConn]
  have hD : (∑ p ∈ Finset.antidiagonal k, deformedConnTerm p.1 (grothendieckR φ x) (P x)
      (PowerSeries.coeff p.2 (σ x)) l) =
      ∑ j : ι, grothendieckR φ x l j * pderiv (R := ℝ) j (PowerSeries.coeff k (σ x)) := by
    rw [Finset.sum_eq_single (0, k)]
    · simp [deformedConnTerm_zero]
    · rintro ⟨p1, p2⟩ hp hne
      have hp2 : p2 < k := by
        have := Finset.mem_antidiagonal.mp hp
        rcases Nat.eq_zero_or_pos p1 with rfl | hp1
        · exact (hne (Prod.ext rfl (by omega))).elim
        · omega
      simp [hlt p2 hp2 x, deformedConnTerm_def]
    · simp
  have hS : PowerSeries.coeff k (symplecticStar (P x) (γ x l) (σ x)) -
      PowerSeries.coeff k (symplecticStar (P x) (σ x) (γ x l)) = 0 := by
    have hsplit : ∀ A B : PowerSeries (MvPowerSeries ι ℝ),
        (∑ p ∈ Finset.antidiagonal k, ∑ q ∈ Finset.antidiagonal p.2,
          symplecticStarTerm p.1 (P x) (PowerSeries.coeff q.1 A) (PowerSeries.coeff q.2 B)) =
        (∑ t ∈ Finset.range k, ∑ q ∈ Finset.antidiagonal (k - (t + 1)),
          symplecticStarTerm (t + 1) (P x) (PowerSeries.coeff q.1 A) (PowerSeries.coeff q.2 B)) +
        ∑ q ∈ Finset.antidiagonal k, PowerSeries.coeff q.1 A * PowerSeries.coeff q.2 B := by
      intro A B
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun p₁ p₂ ↦
          ∑ q ∈ Finset.antidiagonal p₂,
            symplecticStarTerm p₁ (P x) (PowerSeries.coeff q.1 A) (PowerSeries.coeff q.2 B)),
        Finset.sum_range_succ']
      simp only [Nat.sub_zero, symplecticStarTerm_zero]
    have h1 : ∀ t ∈ Finset.range k, (∑ q ∈ Finset.antidiagonal (k - (t + 1)),
        symplecticStarTerm (t + 1) (P x) (PowerSeries.coeff q.1 (γ x l))
          (PowerSeries.coeff q.2 (σ x))) = 0 := fun t ht ↦ Finset.sum_eq_zero fun q hq ↦ by
      have ht' := Finset.mem_range.mp ht; have hq' := Finset.mem_antidiagonal.mp hq
      simp [hlt q.2 (by omega) x, symplecticStarTerm_def, bivectorContract_def]
    have h2 : ∀ t ∈ Finset.range k, (∑ q ∈ Finset.antidiagonal (k - (t + 1)),
        symplecticStarTerm (t + 1) (P x) (PowerSeries.coeff q.1 (σ x))
          (PowerSeries.coeff q.2 (γ x l))) = 0 := fun t ht ↦ Finset.sum_eq_zero fun q hq ↦ by
      have ht' := Finset.mem_range.mp ht; have hq' := Finset.mem_antidiagonal.mp hq
      simp [hlt q.1 (by omega) x, symplecticStarTerm_def, bivectorContract_def]
    have hs : (∑ q ∈ Finset.antidiagonal k,
        PowerSeries.coeff q.1 (γ x l) * PowerSeries.coeff q.2 (σ x)) =
        ∑ q ∈ Finset.antidiagonal k,
          PowerSeries.coeff q.2 (γ x l) * PowerSeries.coeff q.1 (σ x) :=
      (Finset.sum_equiv (Equiv.prodComm ℕ ℕ) (by simp [add_comm]) (fun _ _ ↦ rfl)).symm
    rw [coeff_symplecticStar, coeff_symplecticStar, hsplit, hsplit,
      Finset.sum_congr rfl h1, Finset.sum_congr rfl h2]
    simp only [Finset.sum_const_zero, zero_add]
    rw [hs, ← Finset.sum_sub_distrib]; exact Finset.sum_eq_zero fun q _ ↦ by ring
  rw [hD, hS, add_zero, grothendieckConn_apply]

private lemma coeff_modifiedDeformedConn_congr_le (φ : FormalExpMap ι)
    (P : (ι → ℝ) → ι → ι → MvPowerSeries ι ℝ)
    (γ : (ι → ℝ) → ι → PowerSeries (MvPowerSeries ι ℝ))
    {σ₁ σ₂ : (ι → ℝ) → PowerSeries (MvPowerSeries ι ℝ)} {m : ℕ}
    (h : ∀ r ≤ m, ∀ y, PowerSeries.coeff r (σ₁ y) = PowerSeries.coeff r (σ₂ y))
    (x : ι → ℝ) (l : ι) :
    PowerSeries.coeff m (modifiedDeformedConn φ P γ σ₁ x l) =
      PowerSeries.coeff m (modifiedDeformedConn φ P γ σ₂ x l) := by
  simp only [modifiedDeformedConn_def, map_add, map_sub, coeff_deformedConn, coeff_symplecticStar]
  congr 1
  · rw [show (fun y ↦ PowerSeries.coeff m (σ₁ y)) = fun y ↦ PowerSeries.coeff m (σ₂ y) from
      funext (h m le_rfl)]
    congr 1; refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [h p.2 (by have := Finset.mem_antidiagonal.mp hp; omega) x]
  · congr 1
    · refine Finset.sum_congr rfl fun p hp ↦ Finset.sum_congr rfl fun q hq ↦ ?_
      have hp' := Finset.mem_antidiagonal.mp hp; have hq' := Finset.mem_antidiagonal.mp hq
      rw [h q.2 (by omega) x]
    · refine Finset.sum_congr rfl fun p hp ↦ Finset.sum_congr rfl fun q hq ↦ ?_
      have hp' := Finset.mem_antidiagonal.mp hp; have hq' := Finset.mem_antidiagonal.mp hq
      rw [h q.1 (by omega) x]

private lemma modifiedDeformedConn_add (φ : FormalExpMap ι)
    (P : (ι → ℝ) → ι → ι → MvPowerSeries ι ℝ)
    (γ : (ι → ℝ) → ι → PowerSeries (MvPowerSeries ι ℝ))
    {σ τ : (ι → ℝ) → PowerSeries (MvPowerSeries ι ℝ)} {x : ι → ℝ} {l : ι}
    (hσ : ∀ m α, DifferentiableAt ℝ (fun y ↦ coeff α (PowerSeries.coeff m (σ y))) x)
    (hτ : ∀ m α, DifferentiableAt ℝ (fun y ↦ coeff α (PowerSeries.coeff m (τ y))) x) :
    modifiedDeformedConn φ P γ (fun y ↦ σ y + τ y) x l =
      modifiedDeformedConn φ P γ σ x l + modifiedDeformedConn φ P γ τ x l := by
  simp only [modifiedDeformedConn_def, deformedConn_add_const φ P hσ hτ,
    symplecticStar_add_right, symplecticStar_add_left]; abel

private lemma modifiedDeformedConn_sub (φ : FormalExpMap ι)
    (P : (ι → ℝ) → ι → ι → MvPowerSeries ι ℝ)
    (γ : (ι → ℝ) → ι → PowerSeries (MvPowerSeries ι ℝ))
    {σ τ : (ι → ℝ) → PowerSeries (MvPowerSeries ι ℝ)} {x : ι → ℝ} {l : ι}
    (hσ : ∀ m α, DifferentiableAt ℝ (fun y ↦ coeff α (PowerSeries.coeff m (σ y))) x)
    (hτ : ∀ m α, DifferentiableAt ℝ (fun y ↦ coeff α (PowerSeries.coeff m (τ y))) x) :
    modifiedDeformedConn φ P γ (fun y ↦ σ y - τ y) x l =
      modifiedDeformedConn φ P γ σ x l - modifiedDeformedConn φ P γ τ x l := by
  have hsubR : ∀ A B C : PowerSeries (MvPowerSeries ι ℝ),
      symplecticStar (P x) A (B - C) = symplecticStar (P x) A B - symplecticStar (P x) A C :=
    fun A B C ↦ eq_sub_of_add_eq (by rw [← symplecticStar_add_right, sub_add_cancel])
  have hsubL : ∀ A B C : PowerSeries (MvPowerSeries ι ℝ),
      symplecticStar (P x) (A - B) C = symplecticStar (P x) A C - symplecticStar (P x) B C :=
    fun A B C ↦ eq_sub_of_add_eq (by rw [← symplecticStar_add_left, sub_add_cancel])
  simp only [modifiedDeformedConn_def, deformedConn_sub_const φ P hσ hτ, hsubR, hsubL]; abel

private lemma deformedConn_const_scalar_series (φ : FormalExpMap ι)
    (P : (ι → ℝ) → ι → ι → MvPowerSeries ι ℝ) (c : ℕ → ℝ) (x : ι → ℝ) (l : ι) :
    deformedConn φ P (fun _ ↦ PowerSeries.mk fun n ↦ C (c n)) x l = 0 := by
  apply PowerSeries.ext; intro n; rw [coeff_deformedConn, map_zero]
  have hb0 : baseDeriv l (fun _ : ι → ℝ ↦ (C (c n) : MvPowerSeries ι ℝ)) x = 0 := by
    ext α; simp [coeff_baseDeriv]
  simp only [PowerSeries.coeff_mk, hb0, zero_add]
  refine Finset.sum_eq_zero fun p _ ↦ ?_; rcases p with ⟨p1, p2⟩
  rw [deformedConnTerm_def]
  refine smul_eq_zero.mpr (Or.inr (Finset.sum_eq_zero fun k _ ↦
    Finset.sum_eq_zero fun I _ ↦ Finset.sum_eq_zero fun J _ ↦ ?_))
  cases p1 with
  | zero => simp
  | succ t => simp [iterPDerivFin_C (Nat.succ_ne_zero t)]

/-- Uniqueness of `\overline{\mathcal{D}}_G`-flat sections: any smooth flat section vanishing
along `y = 0` at all orders in `ħ` vanishes identically. -/
theorem eq_zero_of_modifiedDeformedConn_eq_zero (φ : FormalExpMap ι)
    (P : (ι → ℝ) → ι → ι → MvPowerSeries ι ℝ)
    (γ : (ι → ℝ) → ι → PowerSeries (MvPowerSeries ι ℝ))
    {σ : (ι → ℝ) → PowerSeries (MvPowerSeries ι ℝ)}
    (hσ : ∀ m α, ContDiff ℝ ⊤ (fun y ↦ coeff α (PowerSeries.coeff m (σ y))))
    (hflat : ∀ x l, modifiedDeformedConn φ P γ σ x l = 0)
    (hconst : ∀ k x, constantCoeff (PowerSeries.coeff k (σ x)) = 0) :
    ∀ x, σ x = 0 := by
  have hk : ∀ k : ℕ, ∀ x, PowerSeries.coeff k (σ x) = 0 := by
    intro k; induction k using Nat.strong_induction_on with
    | ind k ih =>
      refine eq_zero_of_grothendieckConn_eq_zero φ (fun x l ↦ ?_) (hconst k)
        (fun α ↦ (hσ k α).differentiable (by simp))
      rw [← coeff_modifiedDeformedConn_of_vanish_lt φ P γ ih x l, hflat x l, map_zero]
  intro x; apply PowerSeries.ext; intro k; rw [hk k x, map_zero]

private lemma smooth_coeff_modifiedDeformedConn_const (φ : FormalExpMap ι) (π₀ : ι → ι → ℝ)
    {γ : (ι → ℝ) → ι → PowerSeries (MvPowerSeries ι ℝ)}
    (hγ : ∀ u m α, ContDiff ℝ ⊤ (fun y ↦ coeff α (PowerSeries.coeff m (γ y u))))
    {σ : (ι → ℝ) → PowerSeries (MvPowerSeries ι ℝ)}
    (hσ : ∀ m α, ContDiff ℝ ⊤ (fun y ↦ coeff α (PowerSeries.coeff m (σ y))))
    (l : ι) (m : ℕ) (α : ι →₀ ℕ) :
    ContDiff ℝ ⊤ (fun y ↦ coeff α (PowerSeries.coeff m
      (modifiedDeformedConn φ (fun _ i j ↦ C (π₀ i j)) γ σ y l))) := by
  simp only [modifiedDeformedConn_def, map_add, map_sub]
  exact (smooth_coeff_deformedConn_const φ π₀ hσ l m α).add
    ((smooth_coeff_symplecticStar_const π₀ (hγ l) hσ m α).sub
      (smooth_coeff_symplecticStar_const π₀ hσ (hγ l) m α))

private structure QuantLiftApprox (φ : FormalExpMap ι) (π₀ : ι → ι → ℝ)
    (γ : (ι → ℝ) → ι → PowerSeries (MvPowerSeries ι ℝ)) (f : (ι → ℝ) → ℝ) (k : ℕ) where
  seq : ℕ → (ι → ℝ) → MvPowerSeries ι ℝ
  smooth : ∀ m α, ContDiff ℝ ⊤ (fun x ↦ coeff α (seq m x))
  vanish_gt : ∀ m > k, ∀ x, seq m x = 0
  coeff_zero : ∀ x, seq 0 x = smoothPullback φ f x
  cc_pos : ∀ m, 1 ≤ m → ∀ x, constantCoeff (seq m x) = 0
  flat_le : ∀ m ≤ k, ∀ x l,
    PowerSeries.coeff m (modifiedDeformedConn φ (fun _ i j ↦ C (π₀ i j)) γ
      (fun y ↦ PowerSeries.mk fun r ↦ seq r y) x l) = 0

private lemma grothendieckConn_neg' (φ : FormalExpMap ι)
    {σ : (ι → ℝ) → MvPowerSeries ι ℝ} {x : ι → ℝ} {l : ι}
    (hσ : ∀ α, DifferentiableAt ℝ (fun y ↦ coeff α (σ y)) x) :
    grothendieckConn φ (fun y ↦ -σ y) x l = -grothendieckConn φ σ x l := by
  have hneg : ∀ α, DifferentiableAt ℝ (fun y ↦ coeff α (-σ y)) x := fun α ↦ by
    simpa only [map_neg] using (hσ α).fun_neg
  apply sub_eq_zero.mp; rw [sub_neg_eq_add]
  have h0 := grothendieckConn_add φ hσ hneg (l := l)
  rw [show σ + (fun y ↦ -σ y) = fun _ ↦ (0 : MvPowerSeries ι ℝ) from
      funext fun y ↦ add_neg_cancel _,
    show (fun _ : ι → ℝ ↦ (0 : MvPowerSeries ι ℝ)) = fun _ ↦ C (0 : ℝ) from
      funext fun _ ↦ (map_zero (C : ℝ →+* MvPowerSeries ι ℝ)).symm,
    grothendieckConn_C] at h0
  rw [add_comm] at h0; exact h0.symm

/-- All-orders Fedosov quantization map `ρ(f)` lifting a smooth function `f : C^∞(M)` to the
unique `\overline{\mathcal{D}}_G`-flat section restricting to `f` along `y = 0` (Eq. `(103)`). -/
def quantizationLift (φ : FormalExpMap ι) (π₀ : ι → ι → ℝ)
    (γ : (ι → ℝ) → ι → PowerSeries (MvPowerSeries ι ℝ))
    (f : (ι → ℝ) → ℝ) : (ι → ℝ) → PowerSeries (MvPowerSeries ι ℝ) := by
  classical
  exact if h : ∃ σ : (ι → ℝ) → PowerSeries (MvPowerSeries ι ℝ),
      (∀ m α, ContDiff ℝ ⊤ (fun x ↦ coeff α (PowerSeries.coeff m (σ x)))) ∧
      (∀ m x, constantCoeff (PowerSeries.coeff m (σ x)) = if m = 0 then f x else 0) ∧
      (∀ x l, modifiedDeformedConn φ (fun _ i j ↦ C (π₀ i j)) γ σ x l = 0)
    then Classical.choose h
    else 0

/-- Uniqueness of `quantizationLift`: any smooth `\overline{\mathcal{D}}_G`-flat section whose
restriction to `y = 0` is `PowerSeries.C (f ·)` equals `quantizationLift φ π₀ γ f`. -/
theorem quantizationLift_unique (φ : FormalExpMap ι) (π₀ : ι → ι → ℝ)
    (γ : (ι → ℝ) → ι → PowerSeries (MvPowerSeries ι ℝ))
    {f : (ι → ℝ) → ℝ} {σ : (ι → ℝ) → PowerSeries (MvPowerSeries ι ℝ)}
    (hσ : ∀ m α, ContDiff ℝ ⊤ (fun x ↦ coeff α (PowerSeries.coeff m (σ x))))
    (hcc : ∀ m x, constantCoeff (PowerSeries.coeff m (σ x)) = if m = 0 then f x else 0)
    (hflat : ∀ x l, modifiedDeformedConn φ (fun _ i j ↦ C (π₀ i j)) γ σ x l = 0) :
    σ = quantizationLift φ π₀ γ f := by
  have hex : ∃ τ : (ι → ℝ) → PowerSeries (MvPowerSeries ι ℝ),
      (∀ m α, ContDiff ℝ ⊤ (fun x ↦ coeff α (PowerSeries.coeff m (τ x)))) ∧
      (∀ m x, constantCoeff (PowerSeries.coeff m (τ x)) = if m = 0 then f x else 0) ∧
      (∀ x l, modifiedDeformedConn φ (fun _ i j ↦ C (π₀ i j)) γ τ x l = 0) :=
    ⟨σ, hσ, hcc, hflat⟩
  have hq : quantizationLift φ π₀ γ f = Classical.choose hex := by
    dsimp only [quantizationLift]; rw [dite_eq_left_of_eq_true (eq_true hex)]
  rw [hq]; have hspec := Classical.choose_spec hex; funext x; apply sub_eq_zero.mp
  exact eq_zero_of_modifiedDeformedConn_eq_zero φ (fun _ i j ↦ C (π₀ i j)) γ
    (σ := fun y ↦ σ y - Classical.choose hex y)
    (fun m α ↦ by simpa only [map_sub] using (hσ m α).sub (hspec.1 m α))
    (fun y l ↦ by
      rw [modifiedDeformedConn_sub φ _ γ
        (fun m α ↦ (hσ m α).differentiable (by simp) y)
        (fun m α ↦ (hspec.1 m α).differentiable (by simp) y),
        hflat y l, hspec.2.2 y l, sub_self])
    (fun m y ↦ by simp [hcc m y, hspec.2.1 m y]) x

private lemma quantizationLift_zero (φ : FormalExpMap ι) (π₀ : ι → ι → ℝ)
    (γ : (ι → ℝ) → ι → PowerSeries (MvPowerSeries ι ℝ)) :
    quantizationLift φ π₀ γ (fun _ ↦ 0) = fun _ ↦ 0 := by
  symm; refine quantizationLift_unique φ π₀ γ (fun _ _ ↦ by simpa using contDiff_const)
    (fun m _ ↦ by simp) (fun x l ↦ ?_)
  have hz : (fun _ : ι → ℝ ↦ (0 : PowerSeries (MvPowerSeries ι ℝ))) =
      fun _ ↦ PowerSeries.mk fun _ ↦ C (0 : ℝ) := funext fun _ ↦ by ext n; simp
  rw [modifiedDeformedConn_def, hz, deformedConn_const_scalar_series,
    symplecticStar_zero_right, symplecticStar_zero_left, sub_self, add_zero]

/-- Extension of the Fedosov quantization map `ρ` to formal power series in `C^∞(M)[[ħ]]`. -/
def quantizationSeriesLift (φ : FormalExpMap ι) (π₀ : ι → ι → ℝ)
    (γ : (ι → ℝ) → ι → PowerSeries (MvPowerSeries ι ℝ))
    (f : (ι → ℝ) → PowerSeries ℝ) (x : ι → ℝ) : PowerSeries (MvPowerSeries ι ℝ) :=
  PowerSeries.mk fun n ↦
    ∑ p ∈ Finset.antidiagonal n,
      PowerSeries.coeff p.1 (quantizationLift φ π₀ γ (fun y ↦ PowerSeries.coeff p.2 (f y)) x)

theorem quantizationSeriesLift_def (φ : FormalExpMap ι) (π₀ : ι → ι → ℝ)
    (γ : (ι → ℝ) → ι → PowerSeries (MvPowerSeries ι ℝ))
    (f : (ι → ℝ) → PowerSeries ℝ) (x : ι → ℝ) :
    quantizationSeriesLift φ π₀ γ f x =
      PowerSeries.mk fun n ↦
        ∑ p ∈ Finset.antidiagonal n,
          PowerSeries.coeff p.1 (quantizationLift φ π₀ γ (fun y ↦ PowerSeries.coeff p.2 (f y)) x) :=
  by rfl

/-- On constant power series `C (f ·)`, `quantizationSeriesLift` coincides with
`quantizationLift`. -/
@[simp] theorem quantizationSeriesLift_C (φ : FormalExpMap ι) (π₀ : ι → ι → ℝ)
    (γ : (ι → ℝ) → ι → PowerSeries (MvPowerSeries ι ℝ))
    (f : (ι → ℝ) → ℝ) (x : ι → ℝ) :
    quantizationSeriesLift φ π₀ γ (fun y ↦ PowerSeries.C (f y)) x =
      quantizationLift φ π₀ γ f x := by
  apply PowerSeries.ext; intro n
  rw [quantizationSeriesLift_def, PowerSeries.coeff_mk, Finset.sum_eq_single (n, 0)]
  · simp
  · rintro ⟨a, b⟩ hab hne
    have hb : b ≠ 0 := fun hb0 ↦
      hne (Prod.ext (by have := Finset.mem_antidiagonal.mp hab; omega) hb0)
    rw [show (fun y ↦ PowerSeries.coeff b (PowerSeries.C (f y))) = fun _ ↦ 0 from
      funext fun y ↦ PowerSeries.coeff_C_of_ne_zero hb, quantizationLift_zero]; simp
  · simp

private lemma modifiedDeformedConn_X (φ : FormalExpMap ι)
    (P : (ι → ℝ) → ι → ι → MvPowerSeries ι ℝ)
    (γ : (ι → ℝ) → ι → PowerSeries (MvPowerSeries ι ℝ)) (x : ι → ℝ) (l : ι) :
    modifiedDeformedConn φ P γ (fun _ ↦ (PowerSeries.X : PowerSeries (MvPowerSeries ι ℝ))) x l =
      0 := by
  have h1 : symplecticStar (P x) (γ x l) PowerSeries.X = PowerSeries.X * γ x l := by
    simpa using symplecticStar_X_mul_right (P x) (γ x l) 1
  have h2 : symplecticStar (P x) PowerSeries.X (γ x l) = PowerSeries.X * γ x l := by
    simpa using symplecticStar_X_mul_left (P x) 1 (γ x l)
  have hX : (fun _ : ι → ℝ ↦ (PowerSeries.X : PowerSeries (MvPowerSeries ι ℝ))) =
      fun _ ↦ PowerSeries.mk fun n ↦ C (if n = 1 then (1 : ℝ) else 0) :=
    funext fun _ ↦ by
      apply PowerSeries.ext; intro n; rw [PowerSeries.coeff_mk]
      by_cases hn : n = 1 <;> simp [PowerSeries.coeff_X, hn]
  rw [modifiedDeformedConn_def, h1, h2, sub_self, add_zero, hX, deformedConn_const_scalar_series]

private lemma modifiedDeformedConn_sum {κ : Type*} (s : Finset κ) (φ : FormalExpMap ι)
    (P : (ι → ℝ) → ι → ι → MvPowerSeries ι ℝ)
    (γ : (ι → ℝ) → ι → PowerSeries (MvPowerSeries ι ℝ))
    {F : κ → (ι → ℝ) → PowerSeries (MvPowerSeries ι ℝ)} {x : ι → ℝ} {l : ι}
    (hF : ∀ r ∈ s, ∀ m α, DifferentiableAt ℝ (fun y ↦ coeff α (PowerSeries.coeff m (F r y))) x) :
    modifiedDeformedConn φ P γ (fun y ↦ ∑ r ∈ s, F r y) x l =
      ∑ r ∈ s, modifiedDeformedConn φ P γ (F r) x l := by
  induction s using Finset.cons_induction with
  | empty =>
    simp only [Finset.sum_empty]
    have hz : (fun _ : ι → ℝ ↦ (0 : PowerSeries (MvPowerSeries ι ℝ))) =
        fun _ ↦ PowerSeries.mk fun _ ↦ C (0 : ℝ) := funext fun _ ↦ by ext n; simp
    rw [modifiedDeformedConn_def, hz, deformedConn_const_scalar_series,
      symplecticStar_zero_right, symplecticStar_zero_left, sub_self, add_zero]
  | cons a s ha ih =>
    simp_rw [Finset.sum_cons]
    have hsum_diff : ∀ m α, DifferentiableAt ℝ
        (fun y ↦ coeff α (PowerSeries.coeff m (∑ r ∈ s, F r y))) x := fun m α ↦ by
      simp_rw [map_sum]
      exact DifferentiableAt.fun_sum fun r hr ↦ hF r (Finset.mem_cons_of_mem hr) m α
    rw [modifiedDeformedConn_add φ P γ (hF a (Finset.mem_cons_self a s)) hsum_diff,
      ih fun r hr ↦ hF r (Finset.mem_cons_of_mem hr)]

section WithFlatConn
variable (φ : FormalExpMap ι) {π₀ ω₀ : ι → ι → ℝ}
  (hπ_skew : ∀ i j, π₀ j i = -π₀ i j) (hω_skew : ∀ i j, ω₀ j i = -ω₀ i j)
  (hinv : ∀ i j, ∑ k : ι, π₀ i k * ω₀ k j = if i = j then 1 else 0)
  (hpres : ∀ x i j, pullbackBivector φ (fun _ ↦ π₀) x i j = C (π₀ i j))
  {γ : (ι → ℝ) → ι → PowerSeries (MvPowerSeries ι ℝ)}
  (hγ_smooth : ∀ u m α, ContDiff ℝ ⊤ (fun y ↦ coeff α (PowerSeries.coeff m (γ y u))))
  (hγ_curv : ∀ x a b, fedosovCurvature φ (fun _ i j ↦ C (π₀ i j)) γ x a b = 0)
include hπ_skew hω_skew hinv hpres hγ_smooth hγ_curv

private def quantLiftStep {f : (ι → ℝ) → ℝ} (k : ℕ) (prev : QuantLiftApprox φ π₀ γ f k) :
    { next : QuantLiftApprox φ π₀ γ f (k + 1) //
        ∀ m ≤ k, ∀ x, next.seq m x = prev.seq m x } := by
  let P₀ : (ι → ℝ) → ι → ι → MvPowerSeries ι ℝ := fun _ i j ↦ C (π₀ i j)
  let σP : (ι → ℝ) → PowerSeries (MvPowerSeries ι ℝ) := fun y ↦ PowerSeries.mk fun r ↦ prev.seq r y
  have hσP_smooth : ∀ m α, ContDiff ℝ ⊤ (fun y ↦ coeff α (PowerSeries.coeff m (σP y))) :=
    fun m α ↦ by simpa [σP] using prev.smooth m α
  let θ : (ι → ℝ) → ι → MvPowerSeries ι ℝ := fun x l ↦
    -PowerSeries.coeff (k + 1) (modifiedDeformedConn φ P₀ γ σP x l)
  have hθ_smooth : ∀ l α, ContDiff ℝ ⊤ (fun x ↦ coeff α (θ x l)) := fun l α ↦ by
    simpa [θ, map_neg] using
      (smooth_coeff_modifiedDeformedConn_const φ π₀ hγ_smooth hσP_smooth l (k + 1) α).neg
  have hθ_closed : ∀ x a b, grothendieckConnOneForm φ θ x a b = 0 := fun x a b ↦ by
    have hfl := congrArg (PowerSeries.coeff (k + 1))
      (modifiedDeformedConn_flat_of_curvature_eq_zero φ hπ_skew hω_skew hinv hpres
        hγ_smooth hγ_curv hσP_smooth x a b)
    have hvan : ∀ u : ι, ∀ m < k + 1, ∀ y,
        PowerSeries.coeff m (modifiedDeformedConn φ P₀ γ σP y u) = 0 :=
      fun u m hm y ↦ prev.flat_le m (by omega) y u
    rw [coeff_modifiedDeformedConn_of_vanish_lt φ P₀ γ (hvan b) x a,
      coeff_modifiedDeformedConn_of_vanish_lt φ P₀ γ (hvan a) x b] at hfl
    have hneg_eq : ∀ u : ι, (fun y ↦ PowerSeries.coeff (k + 1)
        (modifiedDeformedConn φ P₀ γ σP y u)) =
        fun y ↦ -θ y u := fun u ↦ funext fun y ↦ by simp [θ]
    rw [hneg_eq b, hneg_eq a,
      grothendieckConn_neg' φ (fun α ↦ (hθ_smooth b α).differentiable (by simp) x),
      grothendieckConn_neg' φ (fun α ↦ (hθ_smooth a α).differentiable (by simp) x),
      neg_inj] at hfl
    rw [grothendieckConnOneForm_def, hfl, sub_self]
  let hex := exists_grothendieckConn_eq_of_closed_oneForm φ hθ_smooth hθ_closed
  let δ := Classical.choose hex
  have hδ_spec := Classical.choose_spec hex
  let seqNext : ℕ → (ι → ℝ) → MvPowerSeries ι ℝ :=
    fun m y ↦ if m = k + 1 then δ y else prev.seq m y
  refine ⟨⟨seqNext, fun m α ↦ ?_, fun m hm y ↦ ?_, fun y ↦ ?_, fun m hm y ↦ ?_,
    fun m hm y l ↦ ?_⟩, fun m hm y ↦ ?_⟩
  · by_cases hm : m = k + 1
    · rw [show (fun x ↦ coeff α (seqNext m x)) = fun x ↦ coeff α (δ x) from
        funext fun x ↦ by simp [seqNext, hm]]
      exact hδ_spec.1 α
    · rw [show (fun x ↦ coeff α (seqNext m x)) = fun x ↦ coeff α (prev.seq m x) from
        funext fun x ↦ by simp [seqNext, hm]]
      exact prev.smooth m α
  · simp [seqNext, show m ≠ k + 1 by omega, prev.vanish_gt m (by omega) y]
  · simp [seqNext, prev.coeff_zero y]
  · by_cases hmk : m = k + 1
    · simp only [seqNext, hmk, ↓reduceIte]; exact hδ_spec.2.1 y
    · simp [seqNext, hmk, prev.cc_pos m hm y]
  · rcases (by omega : m ≤ k ∨ m = k + 1) with hle | rfl
    · rw [coeff_modifiedDeformedConn_congr_le φ P₀ γ (σ₂ := σP)
        (fun r hr z ↦ by simp [seqNext, σP, show r ≠ k + 1 by omega]) y l]
      exact prev.flat_le m hle y l
    · let τ : (ι → ℝ) → PowerSeries (MvPowerSeries ι ℝ) :=
        fun z ↦ PowerSeries.mk fun r ↦ if r = k + 1 then δ z else 0
      have hτ_smooth : ∀ m α, ContDiff ℝ ⊤ (fun z ↦ coeff α (PowerSeries.coeff m (τ z))) :=
        fun m α ↦ by
          by_cases hm : m = k + 1
          · simpa [τ, hm] using hδ_spec.1 α
          · simpa [τ, hm] using (contDiff_const : ContDiff ℝ ⊤ (fun _ : ι → ℝ ↦ (0 : ℝ)))
      have hsplit : (fun z ↦ PowerSeries.mk fun r ↦ seqNext r z) = fun z ↦ σP z + τ z := by
        ext z r; simp only [PowerSeries.coeff_mk, map_add, seqNext, σP, τ]
        by_cases hr : r = k + 1
        · subst hr; simp [prev.vanish_gt (k + 1) (by omega) z]
        · simp [hr]
      rw [hsplit, modifiedDeformedConn_add φ P₀ γ
        (fun m α ↦ (hσP_smooth m α).differentiable (by simp) y)
        (fun m α ↦ (hτ_smooth m α).differentiable (by simp) y), map_add,
        coeff_modifiedDeformedConn_of_vanish_lt φ P₀ γ (σ := τ)
          (fun m hm z ↦ by simp [τ, show m ≠ k + 1 by omega]) y l,
        show (fun z ↦ PowerSeries.coeff (k + 1) (τ z)) = δ from funext fun z ↦ by simp [τ],
        hδ_spec.2.2 y l]
      dsimp only [θ]; exact add_neg_cancel _
  · simp [seqNext, show m ≠ k + 1 by omega]

private def quantLiftTower {f : (ι → ℝ) → ℝ} (hf : ContDiff ℝ ⊤ f) :
    ∀ k : ℕ, QuantLiftApprox φ π₀ γ f k
  | 0 =>
    { seq := fun m y ↦ if m = 0 then smoothPullback φ f y else 0
      smooth := fun m α ↦ by
        by_cases hm : m = 0
        · rw [show (fun x ↦ coeff α (if m = 0 then smoothPullback φ f x else 0)) =
            fun x ↦ coeff α (smoothPullback φ f x) from funext fun x ↦ by simp [hm]]
          exact smooth_coeff_smoothPullback φ hf α
        · rw [show (fun x ↦ coeff α (if m = 0 then smoothPullback φ f x else 0)) =
            fun _ ↦ (0 : ℝ) from funext fun x ↦ by simp [hm]]
          exact contDiff_const
      vanish_gt := fun m hm y ↦ by simp [show m ≠ 0 by omega]
      coeff_zero := fun y ↦ by simp
      cc_pos := fun m hm y ↦ by simp [show m ≠ 0 by omega]
      flat_le := fun m hm x l ↦ by
        obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hm
        rw [coeff_modifiedDeformedConn_of_vanish_lt φ _ γ (fun r hr _ ↦ by omega) x l]
        simpa using grothendieckConn_smoothPullback φ hf x l }
  | k + 1 =>
    (quantLiftStep φ hπ_skew hω_skew hinv hpres hγ_smooth hγ_curv k
      (quantLiftTower hf k)).1

private lemma exists_quantizationLift {f : (ι → ℝ) → ℝ} (hf : ContDiff ℝ ⊤ f) :
    ∃ σ : (ι → ℝ) → PowerSeries (MvPowerSeries ι ℝ),
      (∀ m α, ContDiff ℝ ⊤ (fun x ↦ coeff α (PowerSeries.coeff m (σ x)))) ∧
      (∀ x, PowerSeries.coeff 0 (σ x) = smoothPullback φ f x) ∧
      (∀ m x, constantCoeff (PowerSeries.coeff m (σ x)) = if m = 0 then f x else 0) ∧
      (∀ x l, modifiedDeformedConn φ (fun _ i j ↦ C (π₀ i j)) γ σ x l = 0) := by
  let tower := quantLiftTower φ hπ_skew hω_skew hinv hpres hγ_smooth hγ_curv hf
  have hagree : ∀ {m k : ℕ}, m ≤ k → ∀ r ≤ m, ∀ x, (tower k).seq r x = (tower m).seq r x := by
    intro m k hmk; induction k, hmk using Nat.le_induction with
    | base => intro _ _ _; rfl
    | succ k hmk ih =>
      intro r hr x
      exact ((quantLiftStep φ hπ_skew hω_skew hinv hpres hγ_smooth hγ_curv k (tower k)).2 r
        (hr.trans hmk) x).trans (ih r hr x)
  let σ : (ι → ℝ) → PowerSeries (MvPowerSeries ι ℝ) :=
    fun x ↦ PowerSeries.mk fun m ↦ (tower m).seq m x
  refine ⟨σ, fun m α ↦ by simpa [σ] using (tower m).smooth m α,
    fun x ↦ by simpa [σ] using (tower 0).coeff_zero x, fun m x ↦ ?_, fun x l ↦ ?_⟩
  · cases m with
    | zero =>
      simp only [σ, PowerSeries.coeff_mk, ↓reduceIte, (tower 0).coeff_zero x,
        constantCoeff_smoothPullback]
    | succ k =>
      simp only [σ, PowerSeries.coeff_mk, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      exact (tower (k + 1)).cc_pos (k + 1) (by omega) x
  · apply PowerSeries.ext; intro m
    rw [coeff_modifiedDeformedConn_congr_le φ (fun _ i j ↦ C (π₀ i j)) γ
      (σ₂ := fun y ↦ PowerSeries.mk fun r ↦ (tower m).seq r y)
      (fun r hr y ↦ by simp [σ, hagree hr r le_rfl y]) x l, map_zero]
    exact (tower m).flat_le m le_rfl x l

/-- Smoothness of all Taylor coefficients of `quantizationLift`. -/
theorem smooth_coeff_quantizationLift {f : (ι → ℝ) → ℝ} (hf : ContDiff ℝ ⊤ f)
    (m : ℕ) (α : ι →₀ ℕ) :
    ContDiff ℝ ⊤ (fun x ↦ coeff α (PowerSeries.coeff m (quantizationLift φ π₀ γ f x))) := by
  obtain ⟨σ, h1, _, h3, h4⟩ :=
    exists_quantizationLift φ hπ_skew hω_skew hinv hpres hγ_smooth hγ_curv hf
  rw [← quantizationLift_unique φ π₀ γ h1 h3 h4]; exact h1 m α

/-- Order-`ħ^0` part of `quantizationLift` is the classical pullback `\mathsf{T}\phi^* f`. -/
theorem coeff_zero_quantizationLift {f : (ι → ℝ) → ℝ} (hf : ContDiff ℝ ⊤ f) (x : ι → ℝ) :
    PowerSeries.coeff 0 (quantizationLift φ π₀ γ f x) = smoothPullback φ f x := by
  obtain ⟨σ, h1, h2, h3, h4⟩ :=
    exists_quantizationLift φ hπ_skew hω_skew hinv hpres hγ_smooth hγ_curv hf
  rw [← quantizationLift_unique φ π₀ γ h1 h3 h4]; exact h2 x

/-- Evaluating `quantizationLift` at `y = 0` recovers `f` at order `ħ^0` and `0` at higher
orders. -/
theorem constantCoeff_quantizationLift {f : (ι → ℝ) → ℝ} (hf : ContDiff ℝ ⊤ f)
    (m : ℕ) (x : ι → ℝ) :
    constantCoeff (PowerSeries.coeff m (quantizationLift φ π₀ γ f x)) =
      if m = 0 then f x else 0 := by
  obtain ⟨σ, h1, _, h3, h4⟩ :=
    exists_quantizationLift φ hπ_skew hω_skew hinv hpres hγ_smooth hγ_curv hf
  rw [← quantizationLift_unique φ π₀ γ h1 h3 h4]; exact h3 m x

/-- Flatness of `quantizationLift`: `\overline{\mathcal{D}}_G(\rho(f)) = 0`. -/
theorem modifiedDeformedConn_quantizationLift {f : (ι → ℝ) → ℝ} (hf : ContDiff ℝ ⊤ f)
    (x : ι → ℝ) (l : ι) :
    modifiedDeformedConn φ (fun _ i j ↦ C (π₀ i j)) γ (quantizationLift φ π₀ γ f) x l = 0 := by
  obtain ⟨σ, h1, _, h3, h4⟩ :=
    exists_quantizationLift φ hπ_skew hω_skew hinv hpres hγ_smooth hγ_curv hf
  rw [← quantizationLift_unique φ π₀ γ h1 h3 h4]; exact h4 x l

/-- Smoothness of all Taylor coefficients of `quantizationSeriesLift`. -/
theorem smooth_coeff_quantizationSeriesLift {f : (ι → ℝ) → PowerSeries ℝ}
    (hf : ∀ k, ContDiff ℝ ⊤ (fun x ↦ PowerSeries.coeff k (f x))) (m : ℕ) (α : ι →₀ ℕ) :
    ContDiff ℝ ⊤ (fun x ↦ coeff α (PowerSeries.coeff m (quantizationSeriesLift φ π₀ γ f x))) := by
  simp only [quantizationSeriesLift_def, PowerSeries.coeff_mk, map_sum]
  exact ContDiff.sum fun p _ ↦
    smooth_coeff_quantizationLift φ hπ_skew hω_skew hinv hpres hγ_smooth hγ_curv (hf p.2) p.1 α

/-- Evaluating `quantizationSeriesLift` along `y = 0` recovers `f` identically. -/
theorem constantCoeff_quantizationSeriesLift {f : (ι → ℝ) → PowerSeries ℝ}
    (hf : ∀ k, ContDiff ℝ ⊤ (fun x ↦ PowerSeries.coeff k (f x))) (x : ι → ℝ) :
    PowerSeries.map (constantCoeff : MvPowerSeries ι ℝ →+* ℝ)
      (quantizationSeriesLift φ π₀ γ f x) = f x := by
  apply PowerSeries.ext; intro n
  rw [PowerSeries.coeff_map, quantizationSeriesLift_def, PowerSeries.coeff_mk, map_sum,
    Finset.sum_eq_single (0, n)]
  · simpa using constantCoeff_quantizationLift φ hπ_skew hω_skew hinv hpres hγ_smooth hγ_curv
      (hf n) 0 x
  · rintro ⟨a, b⟩ hab hne
    have ha : a ≠ 0 := fun ha0 ↦
      hne (Prod.ext ha0 (by have := Finset.mem_antidiagonal.mp hab; omega))
    simp [constantCoeff_quantizationLift φ hπ_skew hω_skew hinv hpres hγ_smooth hγ_curv
      (hf b) a x, ha]
  · simp

omit hγ_smooth hγ_curv in
private lemma modifiedDeformedConn_X_pow_mul {σ : (ι → ℝ) → PowerSeries (MvPowerSeries ι ℝ)}
    (hσ : ∀ m α, ContDiff ℝ ⊤ (fun y ↦ coeff α (PowerSeries.coeff m (σ y))))
    (k : ℕ) (x : ι → ℝ) (l : ι) :
    modifiedDeformedConn φ (fun _ i j ↦ C (π₀ i j)) γ (fun y ↦ PowerSeries.X ^ k * σ y) x l =
      PowerSeries.X ^ k * modifiedDeformedConn φ (fun _ i j ↦ C (π₀ i j)) γ σ x l := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hpow : (fun y ↦ PowerSeries.X ^ (k + 1) * σ y) =
        fun y ↦ symplecticStar (fun i j ↦ C (π₀ i j)) PowerSeries.X (PowerSeries.X ^ k * σ y) :=
      funext fun y ↦ by
        rw [pow_succ', mul_assoc]
        have h1 : symplecticStar (fun i j ↦ C (π₀ i j)) (PowerSeries.X * 1)
            (PowerSeries.X ^ k * σ y) = PowerSeries.X * (PowerSeries.X ^ k * σ y) := by
          rw [symplecticStar_X_mul_left, symplecticStar_one_left]
        rw [mul_one] at h1; exact h1.symm
    have hdiff_k : ∀ m α, DifferentiableAt ℝ
        (fun y ↦ coeff α (PowerSeries.coeff m (PowerSeries.X ^ k * σ y))) x := fun m α ↦ by
      by_cases hkm : k ≤ m
      · simp_rw [show ∀ y, PowerSeries.coeff m (PowerSeries.X ^ k * σ y) =
            PowerSeries.coeff (m - k) (σ y) from fun y ↦ by
              simp [PowerSeries.coeff_X_pow_mul', hkm]]
        exact (hσ (m - k) α).differentiable (by simp) x
      · simp_rw [show ∀ y, PowerSeries.coeff m (PowerSeries.X ^ k * σ y) = 0 from fun y ↦ by
            simp [PowerSeries.coeff_X_pow_mul', hkm], map_zero]
        exact differentiableAt_const _
    rw [hpow, modifiedDeformedConn_star_const φ hπ_skew hω_skew hinv hpres γ x l
      (fun _ _ ↦ differentiableAt_const _) hdiff_k,
      modifiedDeformedConn_X, symplecticStar_zero_left, add_zero, ih]
    have h1 : symplecticStar (fun i j ↦ C (π₀ i j)) (PowerSeries.X * 1)
        (PowerSeries.X ^ k * modifiedDeformedConn φ (fun _ i j ↦ C (π₀ i j)) γ σ x l) =
        PowerSeries.X *
          (PowerSeries.X ^ k * modifiedDeformedConn φ (fun _ i j ↦ C (π₀ i j)) γ σ x l) := by
      rw [symplecticStar_X_mul_left, symplecticStar_one_left]
    rw [mul_one] at h1; rw [pow_succ', mul_assoc, h1]

/-- Flatness of `quantizationSeriesLift`: `\overline{\mathcal{D}}_G(\rho(f)) = 0`. -/
theorem modifiedDeformedConn_quantizationSeriesLift {f : (ι → ℝ) → PowerSeries ℝ}
    (hf : ∀ k, ContDiff ℝ ⊤ (fun x ↦ PowerSeries.coeff k (f x))) (x : ι → ℝ) (l : ι) :
    modifiedDeformedConn φ (fun _ i j ↦ C (π₀ i j)) γ
      (quantizationSeriesLift φ π₀ γ f) x l = 0 := by
  apply PowerSeries.ext; intro n
  let S_n : (ι → ℝ) → PowerSeries (MvPowerSeries ι ℝ) := fun y ↦
    ∑ k ∈ Finset.range (n + 1),
      PowerSeries.X ^ k * quantizationLift φ π₀ γ (fun z ↦ PowerSeries.coeff k (f z)) y
  have hagree : ∀ r ≤ n, ∀ y,
      PowerSeries.coeff r (quantizationSeriesLift φ π₀ γ f y) =
        PowerSeries.coeff r (S_n y) := by
    intro r hr y
    simp only [quantizationSeriesLift_def, PowerSeries.coeff_mk, S_n, map_sum]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦
      PowerSeries.coeff a (quantizationLift φ π₀ γ (fun z ↦ PowerSeries.coeff b (f z)) y))]
    have hsplit : ∑ k ∈ Finset.range (n + 1),
        PowerSeries.coeff r (PowerSeries.X ^ k *
          quantizationLift φ π₀ γ (fun z ↦ PowerSeries.coeff k (f z)) y) =
        ∑ k ∈ Finset.range (r + 1),
          PowerSeries.coeff (r - k)
            (quantizationLift φ π₀ γ (fun z ↦ PowerSeries.coeff k (f z)) y) := by
      rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hr))]
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkr : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [PowerSeries.coeff_X_pow_mul']; simp [hkr]
      · intro k _ hk
        have hkr : ¬k ≤ r := fun h ↦ hk (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
        rw [PowerSeries.coeff_X_pow_mul']; simp [hkr]
    rw [hsplit, ← Finset.sum_range_reflect (fun k ↦ PowerSeries.coeff (r - k)
      (quantizationLift φ π₀ γ (fun z ↦ PowerSeries.coeff k (f z)) y)) (r + 1)]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkr : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    simp [show r - (r - k) = k by omega]
  rw [coeff_modifiedDeformedConn_congr_le φ (fun _ i j ↦ C (π₀ i j)) γ hagree x l, map_zero]
  have hSn : modifiedDeformedConn φ (fun _ i j ↦ C (π₀ i j)) γ S_n x l = 0 := by
    rw [modifiedDeformedConn_sum (Finset.range (n + 1)) φ (fun _ i j ↦ C (π₀ i j)) γ]
    · refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [modifiedDeformedConn_X_pow_mul φ hπ_skew hω_skew hinv hpres
        (smooth_coeff_quantizationLift φ hπ_skew hω_skew hinv hpres hγ_smooth hγ_curv (hf k)),
        modifiedDeformedConn_quantizationLift φ hπ_skew hω_skew hinv hpres hγ_smooth hγ_curv
          (hf k), mul_zero]
    · intro k _ m α
      by_cases hkm : k ≤ m
      · simp_rw [show ∀ y, PowerSeries.coeff m (PowerSeries.X ^ k *
            quantizationLift φ π₀ γ (fun z ↦ PowerSeries.coeff k (f z)) y) =
            PowerSeries.coeff (m - k)
              (quantizationLift φ π₀ γ (fun z ↦ PowerSeries.coeff k (f z)) y) from fun y ↦ by
            rw [PowerSeries.coeff_X_pow_mul']; simp [hkm]]
        exact (smooth_coeff_quantizationLift φ hπ_skew hω_skew hinv hpres hγ_smooth hγ_curv
          (hf k) (m - k) α).differentiable (by simp) x
      · simp_rw [show ∀ y, PowerSeries.coeff m (PowerSeries.X ^ k *
            quantizationLift φ π₀ γ (fun z ↦ PowerSeries.coeff k (f z)) y) = 0 from fun y ↦ by
            rw [PowerSeries.coeff_X_pow_mul']; simp [hkm], map_zero]
        exact differentiableAt_const _
  rw [hSn, map_zero]

/-- Uniqueness of `quantizationSeriesLift`: any smooth `\overline{\mathcal{D}}_G`-flat section
restricting to `f` along `y = 0` equals `quantizationSeriesLift φ π₀ γ f`. -/
theorem quantizationSeriesLift_unique {f : (ι → ℝ) → PowerSeries ℝ}
    (hf : ∀ k, ContDiff ℝ ⊤ (fun x ↦ PowerSeries.coeff k (f x)))
    {σ : (ι → ℝ) → PowerSeries (MvPowerSeries ι ℝ)}
    (hσ : ∀ m α, ContDiff ℝ ⊤ (fun x ↦ coeff α (PowerSeries.coeff m (σ x))))
    (hcc : ∀ x, PowerSeries.map (constantCoeff : MvPowerSeries ι ℝ →+* ℝ) (σ x) = f x)
    (hflat : ∀ x l, modifiedDeformedConn φ (fun _ i j ↦ C (π₀ i j)) γ σ x l = 0) :
    σ = quantizationSeriesLift φ π₀ γ f := by
  have hρ_s :=
    smooth_coeff_quantizationSeriesLift φ hπ_skew hω_skew hinv hpres hγ_smooth hγ_curv hf
  have hρ_cc :=
    constantCoeff_quantizationSeriesLift φ hπ_skew hω_skew hinv hpres hγ_smooth hγ_curv hf
  have hρ_fl :=
    modifiedDeformedConn_quantizationSeriesLift φ hπ_skew hω_skew hinv hpres hγ_smooth hγ_curv hf
  funext x; apply sub_eq_zero.mp
  exact eq_zero_of_modifiedDeformedConn_eq_zero φ (fun _ i j ↦ C (π₀ i j)) γ
    (σ := fun y ↦ σ y - quantizationSeriesLift φ π₀ γ f y)
    (fun m α ↦ by simpa only [map_sub] using (hσ m α).sub (hρ_s m α))
    (fun y l ↦ by
      rw [modifiedDeformedConn_sub φ _ γ
        (fun m α ↦ (hσ m α).differentiable (by simp) y)
        (fun m α ↦ (hρ_s m α).differentiable (by simp) y),
        hflat y l, hρ_fl y l, sub_self])
    (fun m y ↦ by
      have h1 := congrArg (PowerSeries.coeff m) (hcc y)
      have h2 := congrArg (PowerSeries.coeff m) (hρ_cc y)
      simp only [PowerSeries.coeff_map] at h1 h2; simp [h1, h2]) x

/-- `quantizationSeriesLift` sends the constant unit series `1` to `1`. -/
theorem quantizationSeriesLift_one (x : ι → ℝ) :
    quantizationSeriesLift φ π₀ γ (fun _ ↦ 1) x = 1 := by
  have hone_flat : ∀ y l, modifiedDeformedConn φ (fun _ i j ↦ C (π₀ i j)) γ
      (fun _ ↦ (1 : PowerSeries (MvPowerSeries ι ℝ))) y l = 0 := fun y l ↦ by
    have h1 : (fun _ : ι → ℝ ↦ (1 : PowerSeries (MvPowerSeries ι ℝ))) =
        fun _ ↦ PowerSeries.mk fun n ↦ C (if n = 0 then (1 : ℝ) else 0) :=
      funext fun _ ↦ by
        apply PowerSeries.ext; intro n; rw [PowerSeries.coeff_mk]
        by_cases hn : n = 0 <;> simp [PowerSeries.coeff_one, hn]
    rw [modifiedDeformedConn_def, symplecticStar_one_right, symplecticStar_one_left,
      sub_self, add_zero, h1, deformedConn_const_scalar_series]
  exact (congrFun (quantizationSeriesLift_unique φ hπ_skew hω_skew hinv hpres hγ_smooth hγ_curv
    (fun _ ↦ contDiff_const) (fun _ _ ↦ contDiff_const) (fun _ ↦ map_one _) hone_flat) x).symm

end WithFlatConn

end QuantizationMap

/-! ## Section 4: Global Star Product `⋆_M` and Associativity -/

section GlobalStarProduct
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Global star product `f ⋆_M g = (ρ(f) ⋆ ρ(g))|_{y = 0}` on smooth functions (Eq. `(104)`). -/
def globalStarProduct (φ : FormalExpMap ι) (π₀ : ι → ι → ℝ)
    (γ : (ι → ℝ) → ι → PowerSeries (MvPowerSeries ι ℝ))
    (f g : (ι → ℝ) → ℝ) (x : ι → ℝ) : PowerSeries ℝ :=
  PowerSeries.map (constantCoeff : MvPowerSeries ι ℝ →+* ℝ)
    (symplecticStar (fun i j ↦ C (π₀ i j))
      (quantizationLift φ π₀ γ f x) (quantizationLift φ π₀ γ g x))

theorem globalStarProduct_def (φ : FormalExpMap ι) (π₀ : ι → ι → ℝ)
    (γ : (ι → ℝ) → ι → PowerSeries (MvPowerSeries ι ℝ))
    (f g : (ι → ℝ) → ℝ) (x : ι → ℝ) :
    globalStarProduct φ π₀ γ f g x =
      PowerSeries.map (constantCoeff : MvPowerSeries ι ℝ →+* ℝ)
        (symplecticStar (fun i j ↦ C (π₀ i j))
          (quantizationLift φ π₀ γ f x) (quantizationLift φ π₀ γ g x)) := by rfl

/-- Global star product `f ⋆_M g = (ρ(f) ⋆ ρ(g))|_{y = 0}` on formal series `C^∞(M)[[ħ]]`. -/
def globalStarSeries (φ : FormalExpMap ι) (π₀ : ι → ι → ℝ)
    (γ : (ι → ℝ) → ι → PowerSeries (MvPowerSeries ι ℝ))
    (f g : (ι → ℝ) → PowerSeries ℝ) (x : ι → ℝ) : PowerSeries ℝ :=
  PowerSeries.map (constantCoeff : MvPowerSeries ι ℝ →+* ℝ)
    (symplecticStar (fun i j ↦ C (π₀ i j))
      (quantizationSeriesLift φ π₀ γ f x) (quantizationSeriesLift φ π₀ γ g x))

theorem globalStarSeries_def (φ : FormalExpMap ι) (π₀ : ι → ι → ℝ)
    (γ : (ι → ℝ) → ι → PowerSeries (MvPowerSeries ι ℝ))
    (f g : (ι → ℝ) → PowerSeries ℝ) (x : ι → ℝ) :
    globalStarSeries φ π₀ γ f g x =
      PowerSeries.map (constantCoeff : MvPowerSeries ι ℝ →+* ℝ)
        (symplecticStar (fun i j ↦ C (π₀ i j))
          (quantizationSeriesLift φ π₀ γ f x) (quantizationSeriesLift φ π₀ γ g x)) := by rfl

/-- On constant power series, `globalStarSeries` agrees with `globalStarProduct`. -/
@[simp] theorem globalStarSeries_C (φ : FormalExpMap ι) (π₀ : ι → ι → ℝ)
    (γ : (ι → ℝ) → ι → PowerSeries (MvPowerSeries ι ℝ))
    (f g : (ι → ℝ) → ℝ) (x : ι → ℝ) :
    globalStarSeries φ π₀ γ (fun y ↦ PowerSeries.C (f y)) (fun y ↦ PowerSeries.C (g y)) x =
      globalStarProduct φ π₀ γ f g x := by
  simp [globalStarSeries_def, globalStarProduct_def]

section WithFlatConnStar
variable (φ : FormalExpMap ι) {π₀ ω₀ : ι → ι → ℝ}
  (hπ_skew : ∀ i j, π₀ j i = -π₀ i j) (hω_skew : ∀ i j, ω₀ j i = -ω₀ i j)
  (hinv : ∀ i j, ∑ k : ι, π₀ i k * ω₀ k j = if i = j then 1 else 0)
  (hpres : ∀ x i j, pullbackBivector φ (fun _ ↦ π₀) x i j = C (π₀ i j))
  {γ : (ι → ℝ) → ι → PowerSeries (MvPowerSeries ι ℝ)}
  (hγ_smooth : ∀ u m α, ContDiff ℝ ⊤ (fun y ↦ coeff α (PowerSeries.coeff m (γ y u))))
  (hγ_curv : ∀ x a b, fedosovCurvature φ (fun _ i j ↦ C (π₀ i j)) γ x a b = 0)
include hπ_skew hω_skew hinv hpres hγ_smooth hγ_curv

/-- Smoothness of every `ħ^n`-coefficient of `globalStarSeries`. -/
theorem smooth_coeff_globalStarSeries {f g : (ι → ℝ) → PowerSeries ℝ}
    (hf : ∀ k, ContDiff ℝ ⊤ (fun x ↦ PowerSeries.coeff k (f x)))
    (hg : ∀ k, ContDiff ℝ ⊤ (fun x ↦ PowerSeries.coeff k (g x))) (n : ℕ) :
    ContDiff ℝ ⊤ (fun x ↦ PowerSeries.coeff n (globalStarSeries φ π₀ γ f g x)) := by
  simp_rw [globalStarSeries_def, PowerSeries.coeff_map, ← coeff_zero_eq_constantCoeff_apply]
  exact smooth_coeff_symplecticStar_const π₀
    (smooth_coeff_quantizationSeriesLift φ hπ_skew hω_skew hinv hpres hγ_smooth hγ_curv hf)
    (smooth_coeff_quantizationSeriesLift φ hπ_skew hω_skew hinv hpres hγ_smooth hγ_curv hg) n 0

/-- Smoothness of every `ħ^n`-coefficient of `globalStarProduct`. -/
theorem smooth_coeff_globalStarProduct {f g : (ι → ℝ) → ℝ}
    (hf : ContDiff ℝ ⊤ f) (hg : ContDiff ℝ ⊤ g) (n : ℕ) :
    ContDiff ℝ ⊤ (fun x ↦ PowerSeries.coeff n (globalStarProduct φ π₀ γ f g x)) := by
  simp_rw [globalStarProduct_def, PowerSeries.coeff_map, ← coeff_zero_eq_constantCoeff_apply]
  exact smooth_coeff_symplecticStar_const π₀
    (smooth_coeff_quantizationLift φ hπ_skew hω_skew hinv hpres hγ_smooth hγ_curv hf)
    (smooth_coeff_quantizationLift φ hπ_skew hω_skew hinv hpres hγ_smooth hγ_curv hg) n 0

/-- Algebra isomorphism property of `ρ`: `ρ(f ⋆_M g) = ρ(f) ⋆ ρ(g)`. -/
theorem quantizationSeriesLift_globalStarSeries {f g : (ι → ℝ) → PowerSeries ℝ}
    (hf : ∀ k, ContDiff ℝ ⊤ (fun x ↦ PowerSeries.coeff k (f x)))
    (hg : ∀ k, ContDiff ℝ ⊤ (fun x ↦ PowerSeries.coeff k (g x))) (x : ι → ℝ) :
    quantizationSeriesLift φ π₀ γ (globalStarSeries φ π₀ γ f g) x =
      symplecticStar (fun i j ↦ C (π₀ i j))
        (quantizationSeriesLift φ π₀ γ f x) (quantizationSeriesLift φ π₀ γ g x) := by
  have hρf_s :=
    smooth_coeff_quantizationSeriesLift φ hπ_skew hω_skew hinv hpres hγ_smooth hγ_curv hf
  have hρg_s :=
    smooth_coeff_quantizationSeriesLift φ hπ_skew hω_skew hinv hpres hγ_smooth hγ_curv hg
  have hρf_fl :=
    modifiedDeformedConn_quantizationSeriesLift φ hπ_skew hω_skew hinv hpres hγ_smooth hγ_curv hf
  have hρg_fl :=
    modifiedDeformedConn_quantizationSeriesLift φ hπ_skew hω_skew hinv hpres hγ_smooth hγ_curv hg
  exact (congrFun (quantizationSeriesLift_unique φ hπ_skew hω_skew hinv hpres hγ_smooth hγ_curv
    (smooth_coeff_globalStarSeries φ hπ_skew hω_skew hinv hpres hγ_smooth hγ_curv hf hg)
    (smooth_coeff_symplecticStar_const π₀ hρf_s hρg_s) (fun _ ↦ rfl)
    (fun y l ↦ by
      rw [modifiedDeformedConn_star_const φ hπ_skew hω_skew hinv hpres γ y l
        (fun m α ↦ (hρf_s m α).differentiable (by simp) y)
        (fun m α ↦ (hρg_s m α).differentiable (by simp) y),
        hρf_fl y l, hρg_fl y l, symplecticStar_zero_left, symplecticStar_zero_right, add_zero]))
    x).symm

/-- Order-`ħ^0` part of `globalStarProduct` is the pointwise product `f x * g x`. -/
theorem coeff_zero_globalStarProduct {f g : (ι → ℝ) → ℝ}
    (hf : ContDiff ℝ ⊤ f) (hg : ContDiff ℝ ⊤ g) (x : ι → ℝ) :
    PowerSeries.coeff 0 (globalStarProduct φ π₀ γ f g x) = f x * g x := by
  rw [globalStarProduct_def, PowerSeries.coeff_map, coeff_zero_symplecticStar, map_mul,
    constantCoeff_quantizationLift φ hπ_skew hω_skew hinv hpres hγ_smooth hγ_curv hf 0 x,
    constantCoeff_quantizationLift φ hπ_skew hω_skew hinv hpres hγ_smooth hγ_curv hg 0 x]
  simp

/-- Left unit law `1 ⋆_M g = g`. -/
theorem globalStarSeries_one_left {g : (ι → ℝ) → PowerSeries ℝ}
    (hg : ∀ k, ContDiff ℝ ⊤ (fun x ↦ PowerSeries.coeff k (g x))) (x : ι → ℝ) :
    globalStarSeries φ π₀ γ (fun _ ↦ 1) g x = g x := by
  rw [globalStarSeries_def,
    quantizationSeriesLift_one φ hπ_skew hω_skew hinv hpres hγ_smooth hγ_curv x,
    symplecticStar_one_left,
    constantCoeff_quantizationSeriesLift φ hπ_skew hω_skew hinv hpres hγ_smooth hγ_curv hg x]

/-- Right unit law `f ⋆_M 1 = f`. -/
theorem globalStarSeries_one_right {f : (ι → ℝ) → PowerSeries ℝ}
    (hf : ∀ k, ContDiff ℝ ⊤ (fun x ↦ PowerSeries.coeff k (f x))) (x : ι → ℝ) :
    globalStarSeries φ π₀ γ f (fun _ ↦ 1) x = f x := by
  rw [globalStarSeries_def,
    quantizationSeriesLift_one φ hπ_skew hω_skew hinv hpres hγ_smooth hγ_curv x,
    symplecticStar_one_right,
    constantCoeff_quantizationSeriesLift φ hπ_skew hω_skew hinv hpres hγ_smooth hγ_curv hf x]

/-- Associativity of the global star product `⋆_M` on formal power series `C^∞(M)[[ħ]]`
(Section 3.4 Remark 3.1, Eq. `(104)`). -/
theorem globalStarSeries_assoc {f g h : (ι → ℝ) → PowerSeries ℝ}
    (hf : ∀ k, ContDiff ℝ ⊤ (fun x ↦ PowerSeries.coeff k (f x)))
    (hg : ∀ k, ContDiff ℝ ⊤ (fun x ↦ PowerSeries.coeff k (g x)))
    (hh : ∀ k, ContDiff ℝ ⊤ (fun x ↦ PowerSeries.coeff k (h x))) (x : ι → ℝ) :
    globalStarSeries φ π₀ γ (globalStarSeries φ π₀ γ f g) h x =
      globalStarSeries φ π₀ γ f (globalStarSeries φ π₀ γ g h) x := by
  rw [globalStarSeries_def, globalStarSeries_def,
    quantizationSeriesLift_globalStarSeries φ hπ_skew hω_skew hinv hpres hγ_smooth hγ_curv hf hg x,
    quantizationSeriesLift_globalStarSeries φ hπ_skew hω_skew hinv hpres hγ_smooth hγ_curv hg hh x,
    symplecticStar_assoc_const]

/-- Associativity of the global star product `⋆_M` on smooth functions `f, g, h ∈ C^∞(M)`. -/
theorem globalStarProduct_assoc {f g h : (ι → ℝ) → ℝ}
    (hf : ContDiff ℝ ⊤ f) (hg : ContDiff ℝ ⊤ g) (hh : ContDiff ℝ ⊤ h) (x : ι → ℝ) :
    globalStarSeries φ π₀ γ (globalStarProduct φ π₀ γ f g) (fun y ↦ PowerSeries.C (h y)) x =
      globalStarSeries φ π₀ γ (fun y ↦ PowerSeries.C (f y)) (globalStarProduct φ π₀ γ g h) x := by
  have hC : ∀ u : (ι → ℝ) → ℝ, ContDiff ℝ ⊤ u →
      ∀ k, ContDiff ℝ ⊤ (fun y ↦ PowerSeries.coeff k (PowerSeries.C (u y))) := fun u hu k ↦ by
    cases k with
    | zero => simpa using hu
    | succ m => simp [PowerSeries.coeff_C_of_ne_zero (Nat.succ_ne_zero m), contDiff_const]
  rw [show globalStarProduct φ π₀ γ f g =
        globalStarSeries φ π₀ γ (fun y ↦ PowerSeries.C (f y)) (fun y ↦ PowerSeries.C (g y)) from
        funext fun y ↦ (globalStarSeries_C φ π₀ γ f g y).symm,
      show globalStarProduct φ π₀ γ g h =
        globalStarSeries φ π₀ γ (fun y ↦ PowerSeries.C (g y)) (fun y ↦ PowerSeries.C (h y)) from
        funext fun y ↦ (globalStarSeries_C φ π₀ γ g h y).symm]
  exact globalStarSeries_assoc φ hπ_skew hω_skew hinv hpres hγ_smooth hγ_curv
    (hC f hf) (hC g hg) (hC h hh) x

end WithFlatConnStar

/-- Unconditional non-vacuity witness on the curved symplectic cubic shear
`cubicShearExpMap` (`ℝ²`, `darbouxPoisson 1`): all flatness and Darboux-preservation hypotheses
hold simultaneously, yielding an associative global star product `⋆_M`. -/
theorem globalStarProduct_assoc_nonvacuity_cubicShear :
    ∃ (φ : FormalExpMap (Fin 1 ⊕ Fin 1))
      (γ : (Fin 1 ⊕ Fin 1 → ℝ) → (Fin 1 ⊕ Fin 1) →
        PowerSeries (MvPowerSeries (Fin 1 ⊕ Fin 1) ℝ)),
      (∀ x i j, pullbackBivector φ (fun _ ↦ darbouxPoisson 1) x i j =
        C (darbouxPoisson 1 i j)) ∧
      (∀ a m α, ContDiff ℝ ⊤ (fun x ↦ coeff α (PowerSeries.coeff m (γ x a)))) ∧
      (∀ x a b, fedosovCurvature φ (fun _ i j ↦ C (darbouxPoisson 1 i j)) γ x a b = 0) ∧
      (∀ {f g h : (Fin 1 ⊕ Fin 1 → ℝ) → ℝ},
        ContDiff ℝ ⊤ f → ContDiff ℝ ⊤ g → ContDiff ℝ ⊤ h → ∀ x,
          globalStarSeries φ (darbouxPoisson 1) γ
            (globalStarProduct φ (darbouxPoisson 1) γ f g)
            (fun y ↦ PowerSeries.C (h y)) x =
          globalStarSeries φ (darbouxPoisson 1) γ (fun y ↦ PowerSeries.C (f y))
            (globalStarProduct φ (darbouxPoisson 1) γ g h) x) := by
  have hπ_skew : ∀ i j : Sympl2, darbouxPoisson 1 j i = -darbouxPoisson 1 i j :=
    fun i j ↦ darbouxPoisson_skew 1 j i
  have hω_skew : ∀ i j : Sympl2, (-darbouxPoisson 1 j i) = -(-darbouxPoisson 1 i j) :=
    fun i j ↦ by rw [hπ_skew i j]
  have hinv : ∀ i j : Sympl2,
      ∑ k : Sympl2, darbouxPoisson 1 i k * (-darbouxPoisson 1 k j) =
        if i = j then 1 else 0 := by
    intro i j; rw [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_one]
    rcases sympl2_eq_or i with rfl | rfl <;> rcases sympl2_eq_or j with rfl | rfl <;>
      simp [darbouxPoisson1_qp, darbouxPoisson1_pq]
  obtain ⟨γ, hγ_sm, _, _, hγ_curv, _⟩ :=
    exists_flat_modifiedDeformedConn cubicShearExpMap hπ_skew hω_skew hinv
      pullbackBivector_cubicShear
  exact ⟨cubicShearExpMap, γ, pullbackBivector_cubicShear, hγ_sm, hγ_curv,
    fun hf hg hh x ↦ globalStarProduct_assoc cubicShearExpMap hπ_skew hω_skew hinv
      pullbackBivector_cubicShear hγ_sm hγ_curv hf hg hh x⟩

end GlobalStarProduct

end Papers.arxiv_1912_08742
