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

public import Mathlib.Data.Finsupp.Multiset
public import Mathlib.RingTheory.MvPowerSeries.Substitution
public import Papers.arxiv_1912_08742.FormalGeometry

import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Finsupp.WellFounded
import Mathlib.Data.Matrix.Block
import Mathlib.RingTheory.MvPowerSeries.Trunc
import TauCeti.RingTheory.MvPowerSeries.Derivative

/-!
# Classical Grothendieck Cohomology, Smooth Formal Pullbacks, and Flatness

Formal-geometry cohomology, smooth Taylor pullbacks, generalized exponential maps, flatness of the
classical Grothendieck connection, and degree-1 Poincaré lemma from Moshayedi and Musio
(`arXiv:1912.08742v2`), Sections 1.2 and 3.4, proved under standard Lean axioms.

## Main declarations

- **Smooth Taylor series & pullbacks**: `baseScalarDeriv`, `iterBaseDeriv`, `smoothTaylor`,
  `constantCoeff_smoothTaylor`, `baseDeriv_smoothTaylor`, `smoothTaylor_eval_poly`,
  `centeredSeries`, `smoothPullback`, `constantCoeff_smoothPullback`,
  `smoothPullback_eq_polyPullback`, `smooth_coeff_smoothPullback`,
  `grothendieckConn_smoothPullback`, `grothendieckConn_eq_zero_iff_exists_smoothPullback`.
- **Generalized exponential maps**: `IsGeneralizedExpMap`, `FormalExpMap.ofGeneralizedExpMap`,
  `ofGeneralizedExpMap_eq_iff`, `smoothPullback_ofGeneralizedExpMap_congr`.
- **Flatness and Poincaré exactness of `D_G`**: `grothendieckCurvature`,
  `grothendieckCurvature_eq_zero`, `grothendieckConn_comm`, `grothendieckConnOneForm`,
  `grothendieckConnOneForm_exact`, `exists_grothendieckConn_eq_of_closed_oneForm`.

## Source correspondence & formalization notes

Corresponds to `Kontsevich_weights.tex` (`arXiv:1912.08742v2`), Sections 1.2 (Eqs. `(6)`–`(10)`)
and 3.4 (Eqs. `(99)`–`(100)`). Formalization notes: none.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_1912_08742

open scoped ContDiff

section FormalGeometryAPI
open MvPowerSeries
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Matrix inverse characterization of `fiberJacobianInv`. -/
theorem fiberJacobianInv_def (φ : FormalExpMap ι) (x : ι → ℝ) :
    fiberJacobianInv φ x = (fiberJacobian φ x)⁻¹ := rfl
/-- Coordinate formula for `grothendieckR`. -/
theorem grothendieckR_apply (φ : FormalExpMap ι) (x : ι → ℝ) (l j : ι) : grothendieckR φ x l j =
    -∑ k : ι, fiberJacobianInv φ x j k * baseDeriv l (fun x' ↦ φ.series x' k) x := rfl
/-- Coordinate formula for `grothendieckConn`. -/
theorem grothendieckConn_apply (φ : FormalExpMap ι) (σ : (ι → ℝ) → MvPowerSeries ι ℝ)
    (x : ι → ℝ) (l : ι) : grothendieckConn φ σ x l =
      baseDeriv l σ x + ∑ j : ι, grothendieckR φ x l j * pderiv (R := ℝ) j (σ x) := rfl
/-- Polynomial algebra-evaluation formula for `polyPullback`. -/
theorem polyPullback_apply (φ : FormalExpMap ι) (p : MvPolynomial ι ℝ) (x : ι → ℝ) :
    polyPullback φ p x = MvPolynomial.aeval (φ.series x) p := rfl
/-- Explicit formula for `cotangentLiftInrFactor`. -/
theorem cotangentLiftInrFactor_apply {d : ℕ} (φ : FormalExpMap (Fin d))
    (x : (Fin d ⊕ Fin d) → ℝ) (b : Fin d) :
    cotangentLiftInrFactor φ x b = C (x (Sum.inr b)) + X (Sum.inr b) + ∑ k : Fin d, ∑ c : Fin d,
      C (x (Sum.inr k) * constantCoeff (pderiv (R := ℝ) c (pderiv (R := ℝ) b
        (φ.series (x ∘ Sum.inl) k)))) * X (Sum.inl c) := rfl

@[simp] private lemma darbouxPoisson_inl_inr (d : ℕ) (a b : Fin d) :
    darbouxPoisson d (Sum.inl a) (Sum.inr b) = if a = b then 1 else 0 := rfl
@[simp] private lemma darbouxPoisson_inr_inl (d : ℕ) (a b : Fin d) :
    darbouxPoisson d (Sum.inr a) (Sum.inl b) = if a = b then -1 else 0 := rfl
private lemma grothendieckConn_sub (φ : FormalExpMap ι) {σ τ : (ι → ℝ) → MvPowerSeries ι ℝ}
    {x : ι → ℝ} {l : ι} (hσ : ∀ α, DifferentiableAt ℝ (fun x' ↦ coeff α (σ x')) x)
    (hτ : ∀ α, DifferentiableAt ℝ (fun x' ↦ coeff α (τ x')) x) :
    grothendieckConn φ (fun y ↦ σ y - τ y) x l =
      grothendieckConn φ σ x l - grothendieckConn φ τ x l := by
  have hneg : (fun y ↦ -τ y) = (fun _ ↦ C (-1 : ℝ)) * τ := by ext y α; simp
  have hfn : (fun y ↦ σ y - τ y) = σ + (fun y ↦ -τ y) := by ext y α; simp [sub_eq_add_neg]
  have hτ_neg : ∀ α, DifferentiableAt ℝ (fun x' ↦ coeff α (-τ x')) x := fun α ↦ by
    rw [show (fun x' ↦ coeff α (-τ x')) = fun x' ↦ -coeff α (τ x') from
      funext fun _ ↦ map_neg _ _]; exact (hτ α).neg
  rw [hfn, grothendieckConn_add φ hσ hτ_neg, hneg,
    grothendieckConn_mul φ (fun _ ↦ by simp) hτ, grothendieckConn_C, zero_mul, add_zero]
  ext α; simp [sub_eq_add_neg]
end FormalGeometryAPI

/-! ### Iterated base derivatives and smooth formal Taylor series -/

section SmoothTaylor
open MvPowerSeries

section
variable {ι : Type*} [DecidableEq ι]

/-- Scalar partial derivative along coordinate `i` on `ι → ℝ`. -/
def baseScalarDeriv (i : ι) (f : (ι → ℝ) → ℝ) (x : ι → ℝ) : ℝ := fderiv ℝ f x (Pi.single i 1)
theorem baseScalarDeriv_def (i : ι) (f : (ι → ℝ) → ℝ) :
    baseScalarDeriv i f = fun x ↦ fderiv ℝ f x (Pi.single i 1) := rfl
@[simp] theorem baseScalarDeriv_apply (i : ι) (f : (ι → ℝ) → ℝ) (x : ι → ℝ) :
    baseScalarDeriv i f x = fderiv ℝ f x (Pi.single i 1) := rfl

/-- Iterated scalar partial derivative along a list of coordinate directions on `ι → ℝ`. -/
def iterBaseDeriv (l : List ι) (f : (ι → ℝ) → ℝ) : (ι → ℝ) → ℝ := l.foldr baseScalarDeriv f
@[simp] theorem iterBaseDeriv_nil (f : (ι → ℝ) → ℝ) : iterBaseDeriv ([] : List ι) f = f := rfl
@[simp] theorem iterBaseDeriv_cons (i : ι) (l : List ι) (f : (ι → ℝ) → ℝ) :
    iterBaseDeriv (i :: l) f = baseScalarDeriv i (iterBaseDeriv l f) := rfl

/-- Appending two coordinate lists composes iterated scalar partial derivatives. -/
theorem iterBaseDeriv_append (l₁ l₂ : List ι) (f : (ι → ℝ) → ℝ) :
    iterBaseDeriv (l₁ ++ l₂) f = iterBaseDeriv l₁ (iterBaseDeriv l₂ f) := List.foldr_append
end

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma contDiffAt_baseScalarDeriv (i : ι) {f : (ι → ℝ) → ℝ} {x : ι → ℝ}
    (hf : ContDiffAt ℝ ⊤ f x) : ContDiffAt ℝ ⊤ (baseScalarDeriv i f) x :=
  (hf.fderiv_right (le_top : (⊤ : ℕ∞ω) + 1 ≤ ⊤)).clm_apply contDiffAt_const

/-- Pointwise smoothness is preserved under iterated scalar partial differentiation. -/
theorem contDiffAt_iterBaseDeriv (l : List ι) {f : (ι → ℝ) → ℝ} {x : ι → ℝ}
    (hf : ContDiffAt ℝ ⊤ f x) : ContDiffAt ℝ ⊤ (iterBaseDeriv l f) x := by
  induction l with
  | nil => exact hf
  | cons i _ ih => exact contDiffAt_baseScalarDeriv i ih

/-- Global smoothness is preserved under iterated scalar partial differentiation. -/
theorem contDiff_iterBaseDeriv (l : List ι) {f : (ι → ℝ) → ℝ} (hf : ContDiff ℝ ⊤ f) :
    ContDiff ℝ ⊤ (iterBaseDeriv l f) :=
  contDiff_iff_contDiffAt.mpr fun _ ↦ contDiffAt_iterBaseDeriv l hf.contDiffAt

private lemma baseScalarDeriv_comm_at (i j : ι) {f : (ι → ℝ) → ℝ} {x : ι → ℝ}
    (hf : ContDiffAt ℝ ⊤ f x) :
    baseScalarDeriv i (baseScalarDeriv j f) x = baseScalarDeriv j (baseScalarDeriv i f) x := by
  have hfd := (hf.fderiv_right (le_top : (⊤ : ℕ∞ω) + 1 ≤ ⊤)).differentiableAt (by simp)
  have happ : ∀ a b : ι, baseScalarDeriv a (baseScalarDeriv b f) x =
      fderiv ℝ (fderiv ℝ f) x (Pi.single a 1) (Pi.single b 1) := fun a b ↦ by
    let L : ((ι → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (Pi.single b 1)
    have hcomp : HasFDerivAt (baseScalarDeriv b f) (L.comp (fderiv ℝ (fderiv ℝ f) x)) x :=
      L.hasFDerivAt.comp x hfd.hasFDerivAt
    simp [baseScalarDeriv, hcomp.fderiv, L]
  rw [happ i j, happ j i]; exact (hf.isSymmSndFDerivAt (by simp)).eq (Pi.single i 1) (Pi.single j 1)

/-- Pointwise permutation invariance of `iterBaseDeriv` for functions smooth at `x`. -/
theorem iterBaseDeriv_perm_at {l₁ l₂ : List ι} (hperm : l₁.Perm l₂) {f : (ι → ℝ) → ℝ} {x : ι → ℝ}
    (hf : ContDiffAt ℝ ⊤ f x) : iterBaseDeriv l₁ f x = iterBaseDeriv l₂ f x := by
  induction hperm generalizing x with
  | nil => rfl
  | cons i _ ih =>
    obtain ⟨U, hU_cd, hU_open, hxU⟩ := eventually_nhds_iff.mp (hf.eventually (by simp))
    have hev : iterBaseDeriv _ f =ᶠ[nhds x] iterBaseDeriv _ f :=
      eventually_nhds_iff.mpr ⟨U, fun y hy ↦ ih (hU_cd y hy), hU_open, hxU⟩
    simp only [iterBaseDeriv_cons, baseScalarDeriv_apply, hev.fderiv_eq]
  | swap i j l => exact baseScalarDeriv_comm_at j i (contDiffAt_iterBaseDeriv l hf)
  | trans _ _ ih₁ ih₂ => exact (ih₁ hf).trans (ih₂ hf)

/-- Iterated scalar partial derivatives are permutation-invariant on smooth functions. -/
theorem iterBaseDeriv_perm {l₁ l₂ : List ι} (hperm : l₁.Perm l₂) {f : (ι → ℝ) → ℝ}
    (hf : ContDiff ℝ ⊤ f) (x : ι → ℝ) : iterBaseDeriv l₁ f x = iterBaseDeriv l₂ f x :=
  iterBaseDeriv_perm_at hperm hf.contDiffAt

/-- Formal Taylor expansion of `f : (ι → ℝ) → ℝ` around base point `x`. -/
def smoothTaylor (f : (ι → ℝ) → ℝ) (x : ι → ℝ) : MvPowerSeries ι ℝ :=
  fun α ↦ (∏ i : ι, ((α i).factorial : ℝ))⁻¹ * iterBaseDeriv (Finsupp.toMultiset α).toList f x
theorem smoothTaylor_def (f : (ι → ℝ) → ℝ) (x : ι → ℝ) : smoothTaylor f x =
    fun α ↦ (∏ i : ι, ((α i).factorial : ℝ))⁻¹ * iterBaseDeriv (Finsupp.toMultiset α).toList f x :=
  rfl
@[simp] theorem coeff_smoothTaylor (f : (ι → ℝ) → ℝ) (x : ι → ℝ) (α : ι →₀ ℕ) :
    coeff α (smoothTaylor f x) =
      (∏ i : ι, ((α i).factorial : ℝ))⁻¹ * iterBaseDeriv (Finsupp.toMultiset α).toList f x := rfl

/-- Evaluating the formal Taylor series of `f` at `y = 0` yields `f x`. -/
@[simp] theorem constantCoeff_smoothTaylor (f : (ι → ℝ) → ℝ) (x : ι → ℝ) :
    constantCoeff (smoothTaylor f x) = f x := by simp [← coeff_zero_eq_constantCoeff_apply]
end

private lemma perm_toList_add_single {ι : Type*} (α : ι →₀ ℕ) (j : ι) :
    (Finsupp.toMultiset (α + Finsupp.single j 1)).toList.Perm
      (j :: (Finsupp.toMultiset α).toList) := by
  classical
  rw [List.perm_iff_count]; intro i
  rw [← Multiset.coe_count, ← Multiset.coe_count, Multiset.coe_toList,
    show ((j :: (Finsupp.toMultiset α).toList : List ι) : Multiset ι) =
      j ::ₘ ((Finsupp.toMultiset α).toList : Multiset ι) from rfl,
    Multiset.coe_toList, map_add, Finsupp.toMultiset_single, one_smul, add_comm]; rfl
private lemma prod_factorial_add_single {ι : Type*} [Fintype ι] (α : ι →₀ ℕ) (j : ι) :
    (∏ i : ι, (((α + Finsupp.single j (1 : ℕ)) i).factorial : ℝ)) =
      (∏ i : ι, ((α i).factorial : ℝ)) * ((α j : ℝ) + 1) := by
  classical
  let β : ι →₀ ℕ := α + Finsupp.single j 1
  change (∏ i : ι, ((β i).factorial : ℝ)) = (∏ i : ι, ((α i).factorial : ℝ)) * ((α j : ℝ) + 1)
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
    Finset.prod_congr rfl fun i hi ↦ (by
      simp [β, Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hi)] :
        ((β i).factorial : ℝ) = ((α i).factorial : ℝ)),
    show β j = α j + 1 by simp [β], Nat.factorial_succ]; push_cast; ring

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Formal partial derivative of `smoothTaylor f x` for a function smooth at `x`. -/
theorem pderiv_smoothTaylor_at {f : (ι → ℝ) → ℝ} {x : ι → ℝ} (hf : ContDiffAt ℝ ⊤ f x) (j : ι) :
    pderiv (R := ℝ) j (smoothTaylor f x) = smoothTaylor (baseScalarDeriv j f) x := by
  ext α; rw [coeff_pderiv, coeff_smoothTaylor, coeff_smoothTaylor, prod_factorial_add_single,
    mul_inv]
  have hperm := (iterBaseDeriv_perm_at (perm_toList_add_single α j) hf).trans
    (iterBaseDeriv_perm_at (List.perm_append_singleton j _).symm hf)
  rw [iterBaseDeriv_append] at hperm; simp only [iterBaseDeriv_cons, iterBaseDeriv_nil] at hperm
  have hpos : ((α j : ℝ) + 1) ≠ 0 := by positivity
  rw [hperm]; field_simp [hpos]

/-- Formal partial derivative of `smoothTaylor f x` commutes with `baseScalarDeriv`. -/
theorem pderiv_smoothTaylor {f : (ι → ℝ) → ℝ} (hf : ContDiff ℝ ⊤ f) (x : ι → ℝ) (j : ι) :
    pderiv (R := ℝ) j (smoothTaylor f x) = smoothTaylor (baseScalarDeriv j f) x :=
  pderiv_smoothTaylor_at hf.contDiffAt j

/-- Evaluating `iterPDeriv l (smoothTaylor f x)` at `y = 0` recovers `iterBaseDeriv l f x`. -/
theorem constantCoeff_iterPDeriv_smoothTaylor_at {f : (ι → ℝ) → ℝ} {x : ι → ℝ}
    (hf : ContDiffAt ℝ ⊤ f x) (l : List ι) :
    constantCoeff (iterPDeriv l (smoothTaylor f x)) = iterBaseDeriv l f x := by
  induction l generalizing f with
  | nil => simp
  | cons i l ih =>
    have hiter : iterPDeriv (i :: l) (smoothTaylor f x) =
        iterPDeriv l (pderiv (R := ℝ) i (smoothTaylor f x)) := by
      simpa [iterPDeriv_append] using (iterPDeriv_perm (List.perm_append_singleton i l) _).symm
    rw [hiter, pderiv_smoothTaylor_at hf i, ih (contDiffAt_baseScalarDeriv i hf)]
    simpa [iterBaseDeriv_append] using iterBaseDeriv_perm_at (List.perm_append_singleton i l) hf

/-- Smoothness of all Taylor coefficients of `smoothTaylor f` when `f` is smooth. -/
theorem smooth_coeff_smoothTaylor {f : (ι → ℝ) → ℝ} (hf : ContDiff ℝ ⊤ f) (α : ι →₀ ℕ) :
    ContDiff ℝ ⊤ (fun x ↦ coeff α (smoothTaylor f x)) :=
  contDiff_const.mul (contDiff_iterBaseDeriv _ hf)

/-- Base differentiation of `smoothTaylor f` equals fiber differentiation. -/
theorem baseDeriv_smoothTaylor {f : (ι → ℝ) → ℝ} (hf : ContDiff ℝ ⊤ f) (x : ι → ℝ) (l : ι) :
    baseDeriv l (smoothTaylor f) x = pderiv (R := ℝ) l (smoothTaylor f x) := by
  ext α; rw [coeff_baseDeriv, coeff_pderiv]; simp only [coeff_smoothTaylor]
  rw [prod_factorial_add_single, mul_inv]
  have hdiff := (contDiff_iterBaseDeriv (Finsupp.toMultiset α).toList hf).differentiable (by simp) x
  have hcm : fderiv ℝ (fun x' ↦ (∏ i : ι, ((α i).factorial : ℝ))⁻¹ *
      iterBaseDeriv (Finsupp.toMultiset α).toList f x') x (Pi.single l 1) =
      (∏ i : ι, ((α i).factorial : ℝ))⁻¹ *
        iterBaseDeriv (l :: (Finsupp.toMultiset α).toList) f x := by
    rw [fderiv_const_mul hdiff, smul_apply, smul_eq_mul]; rfl
  have hpos : ((α l : ℝ) + 1) ≠ 0 := by positivity
  rw [hcm, iterBaseDeriv_perm (perm_toList_add_single α l) hf x]; field_simp [hpos]
end

private lemma contDiff_coeff_mul' {ι : Type*} [Fintype ι] {F G : (ι → ℝ) → MvPowerSeries ι ℝ}
    (hF : ∀ α, ContDiff ℝ ⊤ (fun x ↦ coeff α (F x)))
    (hG : ∀ α, ContDiff ℝ ⊤ (fun x ↦ coeff α (G x))) :
    ∀ α, ContDiff ℝ ⊤ (fun x ↦ coeff α (F x * G x)) := by
  classical intro α; simp only [coeff_mul]; exact ContDiff.sum fun p _ ↦ (hF p.1).mul (hG p.2)
private lemma contDiff_coeff_aeval_fixed {ι : Type*} [Fintype ι]
    {a : (ι → ℝ) → ι → MvPowerSeries ι ℝ}
    (ha : ∀ i α, ContDiff ℝ ⊤ (fun x ↦ coeff α (a x i))) (Q : MvPolynomial ι ℝ) :
    ∀ α, ContDiff ℝ ⊤ (fun x ↦ coeff α (MvPolynomial.aeval (a x) Q)) := by
  induction Q using MvPolynomial.induction_on with
  | C r => intro α; simp only [MvPolynomial.aeval_C, algebraMap_apply]; exact contDiff_const
  | add p q hp hq => intro α; simpa [map_add] using (hp α).add (hq α)
  | mul_X p m hp =>
    intro α; simp only [map_mul, MvPolynomial.aeval_X]; exact contDiff_coeff_mul' hp (ha m) α
private lemma grothendieckR_stdFormalExpMap {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → ℝ) (l j : ι) :
    grothendieckR (stdFormalExpMap ι) x l j = if j = l then -1 else 0 := by
  have hJ : fiberJacobian (stdFormalExpMap ι) x = 1 := by
    ext k m; simp [fiberJacobian_apply, pderiv_X, Matrix.one_apply, Pi.single_apply]
  have hbase : ∀ k : ι, baseDeriv l (fun x' ↦ (stdFormalExpMap ι).series x' k) x =
      if k = l then 1 else 0 := fun k ↦ by
    ext α; rw [coeff_baseDeriv]; by_cases hα : α = 0
    · subst hα
      rw [show (fun x' : ι → ℝ ↦ coeff (0 : ι →₀ ℕ) ((stdFormalExpMap ι).series x' k)) =
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) k from
          funext fun x' ↦ (stdFormalExpMap ι).constantCoeff_eq x' k,
        ContinuousLinearMap.fderiv, ContinuousLinearMap.proj_apply, Pi.single_apply, eq_comm]
      split_ifs <;> simp
    · rw [show (fun x' : ι → ℝ ↦ coeff α ((stdFormalExpMap ι).series x' k)) =
          Function.const (ι → ℝ) (coeff α (X k)) by ext x'; simp [coeff_C_of_ne_zero hα],
        fderiv_const, Pi.zero_apply, zero_apply]; split_ifs <;> simp [coeff_one, hα]
  rw [grothendieckR_apply, fiberJacobianInv_def, hJ, inv_one]
  simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte, hbase]; split_ifs <;> simp
private lemma contDiff_eval_poly {ι : Type*} [Fintype ι] (p : MvPolynomial ι ℝ) :
    ContDiff ℝ ⊤ (fun x : ι → ℝ ↦ MvPolynomial.eval x p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp only [MvPolynomial.eval_C]; exact contDiff_const
  | add p q hp hq => simp only [MvPolynomial.eval_add]; exact hp.add hq
  | mul_X p i hp =>
    simp only [MvPolynomial.eval_mul, MvPolynomial.eval_X]
    exact hp.mul (contDiff_apply ℝ (fun _ : ι ↦ ℝ) i)

/-- Formal Taylor expansion of `y ↦ MvPolynomial.eval y p` around `x`. -/
theorem smoothTaylor_eval_poly {ι : Type*} [Fintype ι] [DecidableEq ι] (p : MvPolynomial ι ℝ)
    (x : ι → ℝ) : smoothTaylor (fun y ↦ MvPolynomial.eval y p) x =
      MvPolynomial.aeval (fun i ↦ C (x i) + X i) p := by
  let g : (ι → ℝ) → ℝ := fun y ↦ MvPolynomial.eval y p
  have hg : ContDiff ℝ ⊤ g := contDiff_eval_poly p
  have hp_sm : ∀ α, ContDiff ℝ ⊤
      (fun y ↦ coeff α (polyPullback (stdFormalExpMap ι) p y)) := fun α ↦ by
    simpa [polyPullback_apply] using contDiff_coeff_aeval_fixed (stdFormalExpMap ι).smooth_coeff p α
  have hconn : ∀ y l, grothendieckConn (stdFormalExpMap ι)
      (fun z ↦ smoothTaylor g z - polyPullback (stdFormalExpMap ι) p z) y l = 0 := fun y l ↦ by
    rw [grothendieckConn_sub (stdFormalExpMap ι)
      (fun α ↦ (smooth_coeff_smoothTaylor hg α).differentiable (by simp) y)
      (fun α ↦ (hp_sm α).differentiable (by simp) y), grothendieckConn_polyPullback, sub_zero]
    simp [grothendieckConn_apply, grothendieckR_stdFormalExpMap, baseDeriv_smoothTaylor hg]
  exact sub_eq_zero.mp (eq_zero_of_grothendieckConn_eq_zero (stdFormalExpMap ι) hconn
    (fun y ↦ by simp [g, constantCoeff_polyPullback])
    (fun α ↦ ((smooth_coeff_smoothTaylor hg α).sub (hp_sm α)).differentiable (by simp)) x)
end SmoothTaylor

/-! ### Smooth formal Taylor pullback and `H^0` of the Grothendieck connection -/

section SmoothPullback
open MvPowerSeries

private lemma baseDeriv_add' {ι : Type*} [Finite ι] [DecidableEq ι] (l : ι)
    {σ τ : (ι → ℝ) → MvPowerSeries ι ℝ} {x : ι → ℝ}
    (hσ : ∀ α, DifferentiableAt ℝ (fun x' ↦ coeff α (σ x')) x)
    (hτ : ∀ α, DifferentiableAt ℝ (fun x' ↦ coeff α (τ x')) x) :
    baseDeriv l (σ + τ) x = baseDeriv l σ x + baseDeriv l τ x := by
  let _ : Fintype ι := Fintype.ofFinite ι; ext α; simp only [coeff_baseDeriv, Pi.add_apply, map_add]
  change fderiv ℝ ((fun x' ↦ coeff α (σ x')) + fun x' ↦ coeff α (τ x')) x (Pi.single l 1) = _
  rw [fderiv_add (hσ α) (hτ α), add_apply]
private lemma baseDeriv_sum' {ι κ : Type*} [Finite ι] [DecidableEq ι] (l : ι) (s : Finset κ)
    {F : κ → (ι → ℝ) → MvPowerSeries ι ℝ} {x : ι → ℝ}
    (hF : ∀ k ∈ s, ∀ α, DifferentiableAt ℝ (fun x' ↦ coeff α (F k x')) x) :
    baseDeriv l (fun x' ↦ ∑ k ∈ s, F k x') x = ∑ k ∈ s, baseDeriv l (F k) x := by
  let _ : Fintype ι := Fintype.ofFinite ι; classical
  induction s using Finset.induction_on with
  | empty => ext α; simp [coeff_baseDeriv]
  | insert a s ha ih =>
    have hdiff_s : ∀ α, DifferentiableAt ℝ (fun x' ↦ coeff α (∑ k ∈ s, F k x')) x := fun α ↦ by
      rw [show (fun x' ↦ coeff α (∑ k ∈ s, F k x')) = ∑ k ∈ s, fun x' ↦ coeff α (F k x') by
        ext x'; simp]
      exact DifferentiableAt.sum fun k hk ↦ hF k (Finset.mem_insert_of_mem hk) α
    rw [show (fun x' ↦ ∑ k ∈ insert a s, F k x') = F a + fun x' ↦ ∑ k ∈ s, F k x' by
        ext x' α; simp [Finset.sum_insert ha],
      baseDeriv_add' l (hF a (Finset.mem_insert_self a s)) hdiff_s,
      ih (fun k hk ↦ hF k (Finset.mem_insert_of_mem hk)), Finset.sum_insert ha]
private lemma baseDeriv_mul' {ι : Type*} [Finite ι] [DecidableEq ι] (l : ι)
    {σ τ : (ι → ℝ) → MvPowerSeries ι ℝ} {x : ι → ℝ}
    (hσ : ∀ α, DifferentiableAt ℝ (fun x' ↦ coeff α (σ x')) x)
    (hτ : ∀ α, DifferentiableAt ℝ (fun x' ↦ coeff α (τ x')) x) :
    baseDeriv l (σ * τ) x = σ x * baseDeriv l τ x + baseDeriv l σ x * τ x := by
  let _ : Fintype ι := Fintype.ofFinite ι
  ext α; simp only [coeff_baseDeriv, Pi.mul_apply, map_add, coeff_mul]
  rw [show (fun x' ↦ ∑ p ∈ Finset.antidiagonal α, coeff p.1 (σ x') * coeff p.2 (τ x')) =
      ∑ p ∈ Finset.antidiagonal α, (fun x' ↦ coeff p.1 (σ x')) * (fun x' ↦ coeff p.2 (τ x')) by
      ext x'; simp, fderiv_sum fun p _ ↦ (hσ p.1).mul (hτ p.2), sum_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [fderiv_mul (hσ p.1) (hτ p.2)]; simp [smul_eq_mul, mul_comm]
private lemma baseDeriv_aeval_fixed {ι : Type*} [Fintype ι] [DecidableEq ι] (l : ι)
    {a : (ι → ℝ) → ι → MvPowerSeries ι ℝ} {x : ι → ℝ}
    (ha : ∀ i α, ContDiff ℝ ⊤ (fun x' ↦ coeff α (a x' i))) (Q : MvPolynomial ι ℝ) :
    baseDeriv l (fun x' ↦ MvPolynomial.aeval (a x') Q) x =
      ∑ j : ι, MvPolynomial.aeval (a x) (MvPolynomial.pderiv j Q) *
        baseDeriv l (fun x' ↦ a x' j) x := by
  induction Q using MvPolynomial.induction_on with
  | C r =>
    have h0 : baseDeriv l (fun _ : ι → ℝ ↦ (C r : MvPowerSeries ι ℝ)) x = 0 := by
      ext α; simp [coeff_baseDeriv]
    simp [algebraMap_apply, h0]
  | add p q hp hq =>
    rw [show (fun x' ↦ MvPolynomial.aeval (a x') (p + q)) =
        (fun x' ↦ MvPolynomial.aeval (a x') p) + (fun x' ↦ MvPolynomial.aeval (a x') q) by
        ext x' α; simp,
      baseDeriv_add' l (fun α ↦ (contDiff_coeff_aeval_fixed ha p α).differentiable (by simp) x)
        (fun α ↦ (contDiff_coeff_aeval_fixed ha q α).differentiable (by simp) x), hp, hq]
    simp [map_add, add_mul, Finset.sum_add_distrib]
  | mul_X p m hp =>
    rw [show (fun x' ↦ MvPolynomial.aeval (a x') (p * MvPolynomial.X m)) =
        (fun x' ↦ MvPolynomial.aeval (a x') p) * (fun x' ↦ a x' m) by ext x' α; simp,
      baseDeriv_mul' l (fun α ↦ (contDiff_coeff_aeval_fixed ha p α).differentiable (by simp) x)
        (fun α ↦ (ha m α).differentiable (by simp) x), hp]
    simp only [Derivation.leibniz, MvPolynomial.pderiv_X, Pi.single_apply, smul_eq_mul, map_add,
      map_mul, MvPolynomial.aeval_X, add_mul, Finset.sum_add_distrib]
    have h1 : (∑ j : ι, MvPolynomial.aeval (a x) p *
        MvPolynomial.aeval (a x) (if m = j then (1 : MvPolynomial ι ℝ) else 0) *
        baseDeriv l (fun x' ↦ a x' j) x) =
        MvPolynomial.aeval (a x) p * baseDeriv l (fun x' ↦ a x' m) x := by
      rw [Finset.sum_eq_single m (fun j _ hjm ↦ by simp [Ne.symm hjm]) (fun hm ↦ by simp at hm)]
      simp
    rw [h1, show (∑ j : ι, a x m * MvPolynomial.aeval (a x) (MvPolynomial.pderiv j p) *
        baseDeriv l (fun x' ↦ a x' j) x) = (∑ j : ι, MvPolynomial.aeval (a x)
        (MvPolynomial.pderiv j p) * baseDeriv l (fun x' ↦ a x' j) x) * a x m by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring]
private lemma coeff_subst_eq_truncFinset_sum {ι : Type*} [Finite ι]
    {a : ι → MvPowerSeries ι ℝ} (ha₀ : ∀ i, constantCoeff (a i) = 0)
    (G : MvPowerSeries ι ℝ) {k : ℕ} {β : ι →₀ ℕ} (hβ : β.degree < k) :
    coeff β (subst a G) = coeff β (∑ d ∈ (Finsupp.finite_of_degree_lt (σ := ι) k).toFinset,
      C (coeff d G) * MvPolynomial.aeval a (MvPolynomial.monomial d (1 : ℝ))) := by
  rw [← coeff_truncTotal (subst a G) hβ, truncTotal_subst_eq_truncTotal_truncTotal_subst ha₀,
    coeff_truncTotal _ hβ, subst_coe, truncTotal, truncFinset_apply, map_sum]
  refine congrArg (coeff β) (Finset.sum_congr rfl fun d _ ↦ ?_)
  rw [show MvPolynomial.monomial d (coeff d G) =
      MvPolynomial.C (coeff d G) * MvPolynomial.monomial d (1 : ℝ) by
      rw [MvPolynomial.C_mul_monomial, mul_one],
    map_mul, MvPolynomial.aeval_C, algebraMap_apply]; simp
private lemma smooth_coeff_subst {ι : Type*} [Fintype ι]
    {a : (ι → ℝ) → ι → MvPowerSeries ι ℝ} {F : (ι → ℝ) → MvPowerSeries ι ℝ}
    (ha₀ : ∀ x i, constantCoeff (a x i) = 0)
    (ha : ∀ i α, ContDiff ℝ ⊤ (fun x ↦ coeff α (a x i)))
    (hF : ∀ α, ContDiff ℝ ⊤ (fun x ↦ coeff α (F x))) :
    ∀ β, ContDiff ℝ ⊤ (fun x ↦ coeff β (subst (a x) (F x))) := fun β ↦ by
  rw [show (fun x ↦ coeff β (subst (a x) (F x))) =
      fun x ↦ ∑ d ∈ (Finsupp.finite_of_degree_lt (σ := ι) (β.degree + 1)).toFinset,
        coeff d (F x) * coeff β (MvPolynomial.aeval (a x) (MvPolynomial.monomial d (1 : ℝ))) by
    ext x; rw [coeff_subst_eq_truncFinset_sum (ha₀ x) (F x) (Nat.lt_succ_self _), map_sum]
    exact Finset.sum_congr rfl fun d _ ↦ coeff_C_mul _ _ _]
  generalize (Finsupp.finite_of_degree_lt (σ := ι) (β.degree + 1)).toFinset = S
  exact ContDiff.sum fun d _ ↦ (hF d).mul (contDiff_coeff_aeval_fixed ha _ β)
private lemma contDiff_coeff_C_fn {ι : Type*} [Fintype ι] {c : (ι → ℝ) → ℝ}
    (hc : ContDiff ℝ ⊤ c) (α : ι →₀ ℕ) : ContDiff ℝ ⊤ (fun x ↦ coeff α (C (c x))) := by
  by_cases hα : α = 0
  · subst hα; simpa using hc
  · rw [show (fun x ↦ coeff α (C (c x))) = fun _ ↦ 0 from
      funext fun _ ↦ coeff_C_of_ne_zero hα _]; exact contDiff_const
private lemma baseDeriv_subst {ι : Type*} [Fintype ι] [DecidableEq ι] (l : ι)
    {a : (ι → ℝ) → ι → MvPowerSeries ι ℝ} {F : (ι → ℝ) → MvPowerSeries ι ℝ}
    (ha₀ : ∀ x i, constantCoeff (a x i) = 0)
    (ha : ∀ i α, ContDiff ℝ ⊤ (fun x ↦ coeff α (a x i)))
    (hF : ∀ α, ContDiff ℝ ⊤ (fun x ↦ coeff α (F x))) (x : ι → ℝ) :
    baseDeriv l (fun x' ↦ subst (a x') (F x')) x = subst (a x) (baseDeriv l F x) +
      ∑ j : ι, subst (a x) (pderiv (R := ℝ) j (F x)) * baseDeriv l (fun x' ↦ a x' j) x := by
  ext β; let k := β.degree + 2; have hβk : β.degree < k := by omega
  let S₀ := (Finsupp.finite_of_degree_lt (σ := ι) k).toFinset
  have hbase_C : ∀ d : ι →₀ ℕ,
      baseDeriv l (fun x' ↦ (C (coeff d (F x')) : MvPowerSeries ι ℝ)) x =
        C (coeff d (baseDeriv l F x)) := fun d ↦ by
    ext γ; rw [coeff_baseDeriv]; by_cases hγ : γ = 0
    · subst hγ; simp [coeff_baseDeriv]
    · rw [show (fun x' ↦ coeff γ (C (coeff d (F x')) : MvPowerSeries ι ℝ)) =
          Function.const (ι → ℝ) 0 by ext x'; simp [coeff_C_of_ne_zero hγ],
        fderiv_const, Pi.zero_apply, zero_apply, coeff_C_of_ne_zero hγ]
  have hT_eq : (fun x' ↦ coeff β (subst (a x') (F x'))) = fun x' ↦ coeff β (∑ d ∈ S₀,
      C (coeff d (F x')) * MvPolynomial.aeval (a x') (MvPolynomial.monomial d (1 : ℝ))) :=
    funext fun x' ↦ coeff_subst_eq_truncFinset_sum (ha₀ x') (F x') hβk
  have hlhs : coeff β (baseDeriv l (fun x' ↦ subst (a x') (F x')) x) =
      coeff β (baseDeriv l (fun x' ↦ ∑ d ∈ S₀,
        C (coeff d (F x')) * MvPolynomial.aeval (a x') (MvPolynomial.monomial d (1 : ℝ))) x) := by
    simp only [coeff_baseDeriv, hT_eq]
  have hleib : ∀ d ∈ S₀, baseDeriv l (fun x' ↦ C (coeff d (F x')) *
      MvPolynomial.aeval (a x') (MvPolynomial.monomial d (1 : ℝ))) x =
      C (coeff d (baseDeriv l F x)) * MvPolynomial.aeval (a x) (MvPolynomial.monomial d (1 : ℝ)) +
      C (coeff d (F x)) * (∑ j : ι, MvPolynomial.aeval (a x)
        (MvPolynomial.pderiv j (MvPolynomial.monomial d (1 : ℝ))) *
          baseDeriv l (fun x' ↦ a x' j) x) := fun d _ ↦ by
    have hmul := baseDeriv_mul' l
      (fun α ↦ (contDiff_coeff_C_fn (hF d) α).differentiable (by simp) x)
      (fun α ↦ (contDiff_coeff_aeval_fixed ha (MvPolynomial.monomial d (1 : ℝ)) α).differentiable
        (by simp) x)
    rw [Pi.mul_def] at hmul; rw [hmul, hbase_C d, baseDeriv_aeval_fixed l ha]; abel
  rw [hlhs, baseDeriv_sum' l S₀ fun d _ α ↦ (contDiff_coeff_mul' (contDiff_coeff_C_fn (hF d))
      (contDiff_coeff_aeval_fixed ha _) α).differentiable (by simp) x,
    Finset.sum_congr rfl hleib, Finset.sum_add_distrib, map_add, map_add,
    ← coeff_subst_eq_truncFinset_sum (ha₀ x) (baseDeriv l F x) hβk]
  congr 1; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show (∑ x_1 ∈ S₀, C (coeff x_1 (F x)) *
        (MvPolynomial.aeval (a x) (MvPolynomial.pderiv j (MvPolynomial.monomial x_1 (1 : ℝ))) *
          baseDeriv l (fun x' ↦ a x' j) x)) =
      (∑ d ∈ S₀, C (coeff d (F x)) *
        MvPolynomial.aeval (a x) (MvPolynomial.pderiv j (MvPolynomial.monomial d (1 : ℝ)))) *
        baseDeriv l (fun x' ↦ a x' j) x by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun d _ ↦ by ring, coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun p hp ↦ ?_; congr 1
  have hp1 : p.1.degree < β.degree + 1 := by
    have hdeg := congrArg Finsupp.degree (Finset.mem_antidiagonal.mp hp)
    rw [map_add] at hdeg; omega
  let Q : MvPolynomial ι ℝ := MvPolynomial.pderiv j ((F x).truncTotal k)
  have hQ_sum : (∑ d ∈ S₀, C (coeff d (F x)) *
      MvPolynomial.aeval (a x) (MvPolynomial.pderiv j (MvPolynomial.monomial d (1 : ℝ)))) =
      subst (a x) (Q : MvPowerSeries ι ℝ) := by
    rw [subst_coe]; simp only [Q, S₀, truncTotal, truncFinset_apply, map_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [show MvPolynomial.monomial d (coeff d (F x)) =
        MvPolynomial.C (coeff d (F x)) * MvPolynomial.monomial d (1 : ℝ) by
          rw [MvPolynomial.C_mul_monomial, mul_one],
      Derivation.leibniz, MvPolynomial.pderiv_C, smul_zero, add_zero, smul_eq_mul, map_mul,
      MvPolynomial.aeval_C, algebraMap_apply]; simp
  have htr_eq : (Q : MvPowerSeries ι ℝ).truncTotal (β.degree + 1) =
      (pderiv (R := ℝ) j (F x)).truncTotal (β.degree + 1) := by
    ext γ; by_cases hγ : γ.degree < β.degree + 1
    · rw [coeff_truncTotal _ hγ, coeff_truncTotal _ hγ, MvPolynomial.coeff_coe,
        MvPolynomial.coeff_pderiv, coeff_pderiv,
        coeff_truncTotal _ (by rw [map_add, Finsupp.degree_single]; omega)]
    · rw [coeff_truncTotal_eq_zero _ (not_lt.mp hγ), coeff_truncTotal_eq_zero _ (not_lt.mp hγ)]
  rw [hQ_sum, ← coeff_truncTotal _ hp1, truncTotal_subst_eq_truncTotal_truncTotal_subst (ha₀ x),
    htr_eq, ← truncTotal_subst_eq_truncTotal_truncTotal_subst (ha₀ x), coeff_truncTotal _ hp1]

section
open MvPowerSeries
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Centered formal exponential series `φ_x^i(y) - x^i` with zero constant term. -/
def centeredSeries (φ : FormalExpMap ι) (x : ι → ℝ) (i : ι) : MvPowerSeries ι ℝ :=
  φ.series x i - C (x i)
theorem centeredSeries_def (φ : FormalExpMap ι) (x : ι → ℝ) (i : ι) :
    centeredSeries φ x i = φ.series x i - C (x i) := rfl

/-- The centered formal exponential series vanishes at `y = 0`. -/
@[simp] theorem constantCoeff_centeredSeries (φ : FormalExpMap ι) (x : ι → ℝ) (i : ι) :
    constantCoeff (centeredSeries φ x i) = 0 := by simp [centeredSeries, φ.constantCoeff_eq]

/-- The centered formal exponential series satisfies `MvPowerSeries.HasSubst`. -/
theorem hasSubst_centeredSeries (φ : FormalExpMap ι) (x : ι → ℝ) : HasSubst (centeredSeries φ x) :=
  hasSubst_of_constantCoeff_zero (constantCoeff_centeredSeries φ x)

/-- Fiber partial derivatives of `centeredSeries φ x i` coincide with those of `φ.series x i`. -/
@[simp] theorem pderiv_centeredSeries (φ : FormalExpMap ι) (x : ι → ℝ) (i j : ι) :
    pderiv (R := ℝ) j (centeredSeries φ x i) = pderiv (R := ℝ) j (φ.series x i) := by
  simp [centeredSeries]
private lemma smooth_coeff_centeredSeries (φ : FormalExpMap ι) (i : ι) (α : ι →₀ ℕ) :
    ContDiff ℝ ⊤ (fun x ↦ coeff α (centeredSeries φ x i)) := by
  simp only [centeredSeries, map_sub]
  exact (φ.smooth_coeff i α).sub (contDiff_coeff_C_fn (contDiff_apply ℝ (fun _ : ι ↦ ℝ) i) α)

/-- Smooth formal Taylor pullback `\mathsf{T}\phi^* f` along a formal exponential map `φ`. -/
def smoothPullback (φ : FormalExpMap ι) (f : (ι → ℝ) → ℝ) (x : ι → ℝ) : MvPowerSeries ι ℝ :=
  subst (centeredSeries φ x) (smoothTaylor f x)
theorem smoothPullback_def (φ : FormalExpMap ι) (f : (ι → ℝ) → ℝ) :
    smoothPullback φ f = fun x ↦ subst (centeredSeries φ x) (smoothTaylor f x) := rfl

/-- Evaluating `\mathsf{T}\phi^* f` at `y = 0` recovers `f x`. -/
@[simp] theorem constantCoeff_smoothPullback (φ : FormalExpMap ι) (f : (ι → ℝ) → ℝ) (x : ι → ℝ) :
    constantCoeff (smoothPullback φ f x) = f x := by
  have ha := hasSubst_centeredSeries φ x
  rw [smoothPullback, show smoothTaylor f x = C (f x) + (smoothTaylor f x - C (f x)) by abel,
    subst_add ha, subst_C, map_add, constantCoeff_C,
    constantCoeff_subst_eq_zero ha (constantCoeff_centeredSeries φ x) (by simp), add_zero]

/-- On polynomial functions, `smoothPullback` coincides with `polyPullback`. -/
theorem smoothPullback_eq_polyPullback (φ : FormalExpMap ι) (p : MvPolynomial ι ℝ) (x : ι → ℝ) :
    smoothPullback φ (fun y ↦ MvPolynomial.eval y p) x = polyPullback φ p x := by
  have ha := hasSubst_centeredSeries φ x
  rw [smoothPullback, smoothTaylor_eval_poly, ← substAlgHom_apply ha, polyPullback_apply]
  let ψ₁ : MvPolynomial ι ℝ →ₐ[ℝ] MvPowerSeries ι ℝ :=
    (substAlgHom ha).comp (MvPolynomial.aeval fun i ↦ C (x i) + X i)
  change ψ₁ p = MvPolynomial.aeval (φ.series x) p
  refine AlgHom.congr_fun (MvPolynomial.algHom_ext fun i ↦ ?_) p
  simp [ψ₁, subst_add ha, subst_C, subst_X ha, centeredSeries]

/-- Smoothness of all Taylor coefficients of `smoothPullback φ f` when `f` is smooth. -/
theorem smooth_coeff_smoothPullback (φ : FormalExpMap ι) {f : (ι → ℝ) → ℝ} (hf : ContDiff ℝ ⊤ f) :
    ∀ α, ContDiff ℝ ⊤ (fun x ↦ coeff α (smoothPullback φ f x)) :=
  smooth_coeff_subst (constantCoeff_centeredSeries φ) (smooth_coeff_centeredSeries φ)
    (smooth_coeff_smoothTaylor hf)

private lemma baseDeriv_centeredSeries (φ : FormalExpMap ι) (x : ι → ℝ) (l k : ι) :
    baseDeriv l (fun x' ↦ centeredSeries φ x' k) x =
      baseDeriv l (fun x' ↦ φ.series x' k) x - (if k = l then 1 else 0) := by
  ext α; rw [coeff_baseDeriv, map_sub, coeff_baseDeriv]; by_cases hα : α = 0
  · subst hα; have hdiff := (φ.smooth_coeff k 0).differentiable (by simp) x
    rw [show (fun x' ↦ coeff (0 : ι →₀ ℕ) (centeredSeries φ x' k)) =
        (fun x' ↦ coeff (0 : ι →₀ ℕ) (φ.series x' k)) -
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) k by ext x'; simp [centeredSeries],
      fderiv_sub hdiff (ContinuousLinearMap.differentiableAt _), sub_apply,
      ContinuousLinearMap.fderiv, ContinuousLinearMap.proj_apply, Pi.single_apply, eq_comm]
    split_ifs <;> simp
  · rw [show (fun x' ↦ coeff α (centeredSeries φ x' k)) = fun x' ↦ coeff α (φ.series x' k) by
        ext x'; simp [centeredSeries, coeff_C_of_ne_zero hα]]
    split_ifs <;> simp [coeff_one, hα]

/-- Every smooth formal pullback `\mathsf{T}\phi^* f` is `D_G`-flat. -/
theorem grothendieckConn_smoothPullback (φ : FormalExpMap ι) {f : (ι → ℝ) → ℝ}
    (hf : ContDiff ℝ ⊤ f) (x : ι → ℝ) (l : ι) :
    grothendieckConn φ (smoothPullback φ f) x l = 0 := by
  have ha := hasSubst_centeredSeries φ x
  rw [grothendieckConn_apply, smoothPullback_def, baseDeriv_subst l
    (constantCoeff_centeredSeries φ) (smooth_coeff_centeredSeries φ)
    (smooth_coeff_smoothTaylor hf) x, baseDeriv_smoothTaylor hf x l]
  simp_rw [pderiv_subst ha (smoothTaylor f x), pderiv_centeredSeries, baseDeriv_centeredSeries]
  have htel : subst (centeredSeries φ x) (pderiv (R := ℝ) l (smoothTaylor f x)) +
      (∑ k : ι, subst (centeredSeries φ x) (pderiv (R := ℝ) k (smoothTaylor f x)) *
        (baseDeriv l (fun x' ↦ φ.series x' k) x - if k = l then 1 else 0)) =
      ∑ k : ι, subst (centeredSeries φ x) (pderiv (R := ℝ) k (smoothTaylor f x)) *
        baseDeriv l (fun x' ↦ φ.series x' k) x := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    have hdelta : (∑ k : ι, subst (centeredSeries φ x) (pderiv (R := ℝ) k (smoothTaylor f x)) *
        (if k = l then 1 else 0)) =
        subst (centeredSeries φ x) (pderiv (R := ℝ) l (smoothTaylor f x)) := by
      rw [Finset.sum_eq_single l (fun k _ hkl ↦ by simp [hkl]) (fun hl ↦ by simp at hl)]; simp
    rw [hdelta]; abel
  have hswap : (∑ j : ι, grothendieckR φ x l j * ∑ k : ι,
        subst (centeredSeries φ x) (pderiv (R := ℝ) k (smoothTaylor f x)) *
        pderiv (R := ℝ) j (φ.series x k)) =
      ∑ k : ι, subst (centeredSeries φ x) (pderiv (R := ℝ) k (smoothTaylor f x)) *
        (∑ j : ι, grothendieckR φ x l j * pderiv (R := ℝ) j (φ.series x k)) := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [htel, hswap, ← Finset.sum_add_distrib]; refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [← mul_add, ← grothendieckConn_apply φ (fun x' ↦ φ.series x' k) x l,
    grothendieckConn_series, mul_zero]

/-- Injectivity of the smooth formal Taylor pullback `\mathsf{T}\phi^*`. -/
theorem smoothPullback_injective (φ : FormalExpMap ι) : Function.Injective (smoothPullback φ) :=
  fun _ _ hfg ↦ funext fun x ↦ by simpa using congrArg constantCoeff (congrFun hfg x)

/-- Degree-0 cohomology of `D_G`: smooth `D_G`-flat sections are smooth formal pullbacks. -/
theorem grothendieckConn_eq_zero_iff_exists_smoothPullback (φ : FormalExpMap ι)
    {σ : (ι → ℝ) → MvPowerSeries ι ℝ} (hσ : ∀ α, ContDiff ℝ ⊤ (fun x ↦ coeff α (σ x))) :
    (∀ x l, grothendieckConn φ σ x l = 0) ↔
      ∃ f : (ι → ℝ) → ℝ, ContDiff ℝ ⊤ f ∧ σ = smoothPullback φ f := by
  constructor
  · intro hflat
    let f : (ι → ℝ) → ℝ := fun x ↦ constantCoeff (σ x)
    have hf : ContDiff ℝ ⊤ f := by simpa [f] using hσ 0
    refine ⟨f, hf, ?_⟩
    have hτ_flat : ∀ x l, grothendieckConn φ (fun y ↦ σ y - smoothPullback φ f y) x l = 0 :=
      fun x l ↦ by
        rw [grothendieckConn_sub φ (fun α ↦ (hσ α).differentiable (by simp) x)
          (fun α ↦ (smooth_coeff_smoothPullback φ hf α).differentiable (by simp) x),
          hflat x l, grothendieckConn_smoothPullback φ hf x l, sub_self]
    have h0 := eq_zero_of_grothendieckConn_eq_zero φ hτ_flat (fun x ↦ by simp [f]) (fun α ↦ by
      rw [show (fun x ↦ coeff α (σ x - smoothPullback φ f x)) =
        fun x ↦ coeff α (σ x) - coeff α (smoothPullback φ f x) from funext fun _ ↦ map_sub _ _ _]
      exact ((hσ α).sub (smooth_coeff_smoothPullback φ hf α)).differentiable (by simp))
    ext x α; rw [sub_eq_zero.mp (h0 x)]
  · rintro ⟨f, hf, rfl⟩; exact grothendieckConn_smoothPullback φ hf
end
end SmoothPullback

/-! ### Generalized exponential maps and jet equivalence -/

section GeneralizedExpMap
open MvPowerSeries

/-- Smooth generalized exponential map on an open neighborhood `U` of the zero section. -/
structure IsGeneralizedExpMap {ι : Type*} [Fintype ι] (U : Set ((ι → ℝ) × (ι → ℝ)))
    (φ_map : (ι → ℝ) × (ι → ℝ) → (ι → ℝ)) : Prop where
  /-- Openness of the domain neighborhood `U`. -/
  isOpen_dom : IsOpen U
  /-- Containment of the zero section `(x, 0) ∈ U`. -/
  zero_mem : ∀ x, (x, 0) ∈ U
  /-- Smoothness of `φ_map` on `U`. -/
  contDiffOn : ContDiffOn ℝ ⊤ φ_map U
  /-- Basepoint identity `φ_map (x, 0) = x`. -/
  apply_zero : ∀ x, φ_map (x, 0) = x
  /-- First-order fiber derivative identity `d(φ_map(x, ·))(0) = id`. -/
  fderiv_zero : ∀ x, fderiv ℝ (fun y ↦ φ_map (x, y)) 0 = ContinuousLinearMap.id ℝ (ι → ℝ)

private def fiberPartial {ι : Type*} [DecidableEq ι] (j : ι)
    (F : (ι → ℝ) × (ι → ℝ) → ℝ) (p : (ι → ℝ) × (ι → ℝ)) : ℝ := fderiv ℝ F p (0, Pi.single j 1)
private def iterFiberPartial {ι : Type*} [DecidableEq ι] (l : List ι)
    (F : (ι → ℝ) × (ι → ℝ) → ℝ) : (ι → ℝ) × (ι → ℝ) → ℝ := l.foldr fiberPartial F
private lemma contDiffOn_iterFiberPartial {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Set ((ι → ℝ) × (ι → ℝ))} (hU : IsOpen U) {F : (ι → ℝ) × (ι → ℝ) → ℝ}
    (hF : ContDiffOn ℝ ⊤ F U) (l : List ι) : ContDiffOn ℝ ⊤ (iterFiberPartial l F) U := by
  induction l with
  | nil => exact hF
  | cons _ _ ih => intro p hp; exact (((ih.contDiffAt (hU.mem_nhds hp)).fderiv_right
      (le_top : (⊤ : ℕ∞ω) + 1 ≤ ⊤)).clm_apply contDiffAt_const).contDiffWithinAt
private lemma iterFiberPartial_eq_iterBaseDeriv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Set ((ι → ℝ) × (ι → ℝ))} (hU : IsOpen U) {F : (ι → ℝ) × (ι → ℝ) → ℝ}
    (hF : ContDiffOn ℝ ⊤ F U) (l : List ι) {x y : ι → ℝ} (hp : (x, y) ∈ U) :
    iterFiberPartial l F (x, y) = iterBaseDeriv l (fun y' ↦ F (x, y')) y := by
  induction l generalizing y with
  | nil => rfl
  | cons j l ih =>
    let G := iterFiberPartial l F; have hG := contDiffOn_iterFiberPartial hU hF l
    have hev : (fun y' ↦ G (x, y')) =ᶠ[nhds y] iterBaseDeriv l (fun y' ↦ F (x, y')) :=
      eventually_nhds_iff.mpr ⟨{y' | (x, y') ∈ U}, fun _ hy' ↦ ih hy',
        hU.preimage (continuous_const.prodMk continuous_id), hp⟩
    have hGd := (hG.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)
    have hcomp : HasFDerivAt (fun y' ↦ G (x, y')) ((fderiv ℝ G (x, y)).comp
        ((0 : (ι → ℝ) →L[ℝ] (ι → ℝ)).prod (ContinuousLinearMap.id ℝ (ι → ℝ)))) y :=
      hGd.hasFDerivAt.comp y ((hasFDerivAt_const x y).prodMk (hasFDerivAt_id y))
    simp only [iterFiberPartial, List.foldr_cons, fiberPartial, iterBaseDeriv_cons,
      baseScalarDeriv_apply, ← hev.fderiv_eq]; rw [hcomp.fderiv]; rfl
private lemma contDiffAt_slice_zero {ι : Type*} [Fintype ι] {U : Set ((ι → ℝ) × (ι → ℝ))}
    {φ_map : (ι → ℝ) × (ι → ℝ) → (ι → ℝ)} (hφ : IsGeneralizedExpMap U φ_map) (x : ι → ℝ)
    (i : ι) : ContDiffAt ℝ ⊤ (fun y ↦ φ_map (x, y) i) 0 :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).contDiff.contDiffAt.comp 0
    ((hφ.contDiffOn.contDiffAt (hφ.isOpen_dom.mem_nhds (hφ.zero_mem x))).comp 0
      (contDiffAt_const.prodMk contDiffAt_id))

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Formal exponential map induced by fiberwise Taylor expansion of `(U, φ_map)` at `y = 0`. -/
def FormalExpMap.ofGeneralizedExpMap {U : Set ((ι → ℝ) × (ι → ℝ))}
    {φ_map : (ι → ℝ) × (ι → ℝ) → (ι → ℝ)} (hφ : IsGeneralizedExpMap U φ_map) : FormalExpMap ι where
  series x i := smoothTaylor (fun y ↦ φ_map (x, y) i) 0
  smooth_coeff i α := by
    let F : (ι → ℝ) × (ι → ℝ) → ℝ := fun p ↦ φ_map p i
    have hF : ContDiffOn ℝ ⊤ F U :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).contDiff.comp_contDiffOn
        hφ.contDiffOn
    let l := (Finsupp.toMultiset α).toList
    rw [show (fun x ↦ coeff α (smoothTaylor (fun y ↦ φ_map (x, y) i) 0)) =
        fun x ↦ (∏ m : ι, ((α m).factorial : ℝ))⁻¹ * iterFiberPartial l F (x, 0) by
      ext x
      rw [coeff_smoothTaylor, iterFiberPartial_eq_iterBaseDeriv hφ.isOpen_dom hF l (hφ.zero_mem x)]]
    exact contDiff_const.mul ((contDiffOn_iterFiberPartial hφ.isOpen_dom hF l).comp_contDiff
      (contDiff_id.prodMk contDiff_const) hφ.zero_mem)
  constantCoeff_eq x i := by simp [hφ.apply_zero]
  linear_eq x i j := by
    have hcd := contDiffAt_slice_zero hφ x i
    rw [show coeff (Finsupp.single j 1) (smoothTaylor (fun y ↦ φ_map (x, y) i) 0) =
        constantCoeff (pderiv (R := ℝ) j (smoothTaylor (fun y ↦ φ_map (x, y) i) 0)) by
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_pderiv]; simp,
      pderiv_smoothTaylor_at hcd j, constantCoeff_smoothTaylor, baseScalarDeriv_apply]
    have hsd : DifferentiableAt ℝ (fun y ↦ φ_map (x, y)) 0 :=
      ((hφ.contDiffOn.contDiffAt (hφ.isOpen_dom.mem_nhds (hφ.zero_mem x))).comp 0
        (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
    let proj_i := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i
    have hcomp : HasFDerivAt (fun y ↦ φ_map (x, y) i)
        (proj_i.comp (fderiv ℝ (fun y ↦ φ_map (x, y)) 0)) 0 :=
      proj_i.hasFDerivAt.comp 0 hsd.hasFDerivAt
    rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, hφ.fderiv_zero x,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.proj_apply, Pi.single_apply, eq_comm]
@[simp] theorem ofGeneralizedExpMap_series {U : Set ((ι → ℝ) × (ι → ℝ))}
    {φ_map : (ι → ℝ) × (ι → ℝ) → (ι → ℝ)} (hφ : IsGeneralizedExpMap U φ_map) (x : ι → ℝ) (i : ι) :
    (FormalExpMap.ofGeneralizedExpMap hφ).series x i = smoothTaylor (fun y ↦ φ_map (x, y) i) 0 :=
  rfl

/-- Jet characterization of equality of induced `FormalExpMap`s at `y = 0`. -/
theorem ofGeneralizedExpMap_eq_iff {U₁ U₂ : Set ((ι → ℝ) × (ι → ℝ))}
    {φ₁ φ₂ : (ι → ℝ) × (ι → ℝ) → (ι → ℝ)}
    (hφ₁ : IsGeneralizedExpMap U₁ φ₁) (hφ₂ : IsGeneralizedExpMap U₂ φ₂) :
    FormalExpMap.ofGeneralizedExpMap hφ₁ = FormalExpMap.ofGeneralizedExpMap hφ₂ ↔
      ∀ x i (l : List ι),
        iterBaseDeriv l (fun y ↦ φ₁ (x, y) i) 0 = iterBaseDeriv l (fun y ↦ φ₂ (x, y) i) 0 := by
  constructor
  · intro heq x i l
    have hser : smoothTaylor (fun y ↦ φ₁ (x, y) i) 0 = smoothTaylor (fun y ↦ φ₂ (x, y) i) 0 :=
      congrArg (fun ψ : FormalExpMap ι ↦ ψ.series x i) heq
    rw [← constantCoeff_iterPDeriv_smoothTaylor_at (contDiffAt_slice_zero hφ₁ x i) l, hser,
      constantCoeff_iterPDeriv_smoothTaylor_at (contDiffAt_slice_zero hφ₂ x i) l]
  · intro hjets; ext x i α; simp [ofGeneralizedExpMap_series, coeff_smoothTaylor, hjets x i]

/-- Jet-invariance of smooth formal Taylor pullbacks along generalized exponential maps. -/
theorem smoothPullback_ofGeneralizedExpMap_congr {U₁ U₂ : Set ((ι → ℝ) × (ι → ℝ))}
    {φ₁ φ₂ : (ι → ℝ) × (ι → ℝ) → (ι → ℝ)}
    (hφ₁ : IsGeneralizedExpMap U₁ φ₁) (hφ₂ : IsGeneralizedExpMap U₂ φ₂)
    (hjets : ∀ x i (l : List ι),
      iterBaseDeriv l (fun y ↦ φ₁ (x, y) i) 0 = iterBaseDeriv l (fun y ↦ φ₂ (x, y) i) 0)
    (f : (ι → ℝ) → ℝ) : smoothPullback (FormalExpMap.ofGeneralizedExpMap hφ₁) f =
      smoothPullback (FormalExpMap.ofGeneralizedExpMap hφ₂) f := by
  rw [(ofGeneralizedExpMap_eq_iff hφ₁ hφ₂).mpr hjets]
end

/-- The flat addition map `(x, y) ↦ x + y` is a generalized exponential map on `Set.univ`. -/
theorem isGeneralizedExpMap_add (ι : Type*) [Fintype ι] :
    IsGeneralizedExpMap (Set.univ : Set ((ι → ℝ) × (ι → ℝ))) (fun p ↦ p.1 + p.2) where
  isOpen_dom := isOpen_univ
  zero_mem _ := Set.mem_univ _
  contDiffOn := (contDiff_fst.add contDiff_snd).contDiffOn
  apply_zero x := add_zero x
  fderiv_zero x := by
    have hfd : HasFDerivAt (fun y : ι → ℝ ↦ x + y) (ContinuousLinearMap.id ℝ (ι → ℝ)) 0 := by
      simpa using (hasFDerivAt_const (𝕜 := ℝ) x (0 : ι → ℝ)).add
        (hasFDerivAt_id (𝕜 := ℝ) (0 : ι → ℝ))
    exact hfd.fderiv

/-- The formal exponential map induced by `(x, y) ↦ x + y` is `stdFormalExpMap ι`. -/
theorem ofGeneralizedExpMap_add_eq_std (ι : Type*) [Fintype ι] [DecidableEq ι] :
    FormalExpMap.ofGeneralizedExpMap (isGeneralizedExpMap_add ι) = stdFormalExpMap ι := by
  ext x i α; rw [ofGeneralizedExpMap_series]; dsimp only
  have hpoly : (fun y : ι → ℝ ↦ (x + y) i) =
      fun y ↦ MvPolynomial.eval y (MvPolynomial.C (x i) + MvPolynomial.X i) := by ext y; simp
  rw [hpoly, smoothTaylor_eval_poly]; simp [stdFormalExpMap_series, algebraMap_apply]

/-- A curved generalized exponential map on `ℝ²` (`Fin 2`), witnessing that
`IsGeneralizedExpMap` is inhabited by non-flat maps. -/
theorem isGeneralizedExpMap_shear :
    IsGeneralizedExpMap (Set.univ : Set ((Fin 2 → ℝ) × (Fin 2 → ℝ)))
      (fun p i ↦ p.1 i + p.2 i + if i = 1 then p.2 0 ^ 2 else 0) where
  isOpen_dom := isOpen_univ
  zero_mem _ := Set.mem_univ _
  contDiffOn := by
    refine ContDiff.contDiffOn (contDiff_pi.mpr fun i ↦ ?_)
    have h1 : ContDiff ℝ ⊤ (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ p.1 i + p.2 i) :=
      ((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) i).comp contDiff_fst).add
        ((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) i).comp contDiff_snd)
    by_cases hi : i = 1
    · subst hi; simp only [↓reduceIte]
      exact h1.add (((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).comp contDiff_snd).pow 2)
    · simp only [hi, ↓reduceIte, add_zero]; exact h1
  apply_zero x := by ext i; split_ifs <;> simp
  fderiv_zero x := by
    have hbase : HasFDerivAt (fun y : Fin 2 → ℝ ↦ x + y)
        (ContinuousLinearMap.id ℝ (Fin 2 → ℝ)) 0 := by
      simpa using (hasFDerivAt_const (𝕜 := ℝ) x (0 : Fin 2 → ℝ)).add
        (hasFDerivAt_id (𝕜 := ℝ) (0 : Fin 2 → ℝ))
    have hquad : HasFDerivAt (fun y : Fin 2 → ℝ ↦ fun i : Fin 2 ↦
        if i = 1 then y 0 ^ 2 else 0) (0 : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) 0 := by
      have hpi : HasFDerivAt (fun y : Fin 2 → ℝ ↦ fun i : Fin 2 ↦
          if i = 1 then y 0 ^ 2 else 0)
          (ContinuousLinearMap.pi fun _ : Fin 2 ↦ (0 : (Fin 2 → ℝ) →L[ℝ] ℝ)) 0 := by
        refine hasFDerivAt_pi.mpr fun i ↦ ?_
        by_cases hi : i = 1
        · subst hi; simp only [↓reduceIte]
          have hp0 : HasFDerivAt (fun y : Fin 2 → ℝ ↦ y 0)
              (ContinuousLinearMap.proj (R := ℝ) 0) 0 := hasFDerivAt_apply 0 0
          simpa [sq] using hp0.fun_mul hp0
        · simp only [hi, ↓reduceIte]
          exact hasFDerivAt_const (0 : ℝ) (0 : Fin 2 → ℝ)
      rwa [show (ContinuousLinearMap.pi fun _ : Fin 2 ↦ (0 : (Fin 2 → ℝ) →L[ℝ] ℝ)) = 0 by
        ext; simp] at hpi
    have hsum : (fun y : Fin 2 → ℝ ↦ fun i : Fin 2 ↦
        (x, y).1 i + (x, y).2 i + if i = 1 then (x, y).2 0 ^ 2 else 0) =
        (fun y ↦ x + y) + fun y i ↦ if i = 1 then y 0 ^ 2 else 0 := rfl
    rw [hsum]
    simpa using (hbase.add hquad).fderiv
end GeneralizedExpMap

/-! ### Flatness of `D_G` and degree-1 Poincaré lemma for the Grothendieck connection -/

section MaurerCartanAndPoincare
open MvPowerSeries
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
private lemma contDiff_coeff_prod' {τ : Type*} (s : Finset τ) (F : τ → (ι → ℝ) → MvPowerSeries ι ℝ)
    (hF : ∀ t ∈ s, ∀ α, ContDiff ℝ ⊤ (fun x ↦ coeff α (F t x))) :
    ∀ α, ContDiff ℝ ⊤ (fun x ↦ coeff α (∏ t ∈ s, F t x)) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro α; simp only [Finset.prod_empty]; exact contDiff_const
  | insert a s ha ih =>
    intro α; simp only [Finset.prod_insert ha]
    exact contDiff_coeff_mul' (hF a (Finset.mem_insert_self a s))
      (ih fun t ht ↦ hF t (Finset.mem_insert_of_mem ht)) α
private lemma contDiff_coeff_det' (M : (ι → ℝ) → Matrix ι ι (MvPowerSeries ι ℝ))
    (hM : ∀ i j α, ContDiff ℝ ⊤ (fun x ↦ coeff α (M x i j))) :
    ∀ α, ContDiff ℝ ⊤ (fun x ↦ coeff α (M x).det) := by
  intro α; simp only [Matrix.det_apply, map_sum]; refine ContDiff.sum fun π _ ↦ ?_
  rw [show (fun x ↦ coeff α (Equiv.Perm.sign π • ∏ i : ι, M x (π i) i)) =
      fun x ↦ ((Equiv.Perm.sign π : ℤ) : ℝ) * coeff α (∏ i : ι, M x (π i) i) by
    ext x; rw [Units.smul_def, map_zsmul, zsmul_eq_mul]]
  exact contDiff_const.mul (contDiff_coeff_prod' Finset.univ (fun i x ↦ M x (π i) i)
    (fun i _ β ↦ hM (π i) i β) α)
omit [DecidableEq ι] in
private lemma contDiff_coeff_inv_unit (D : (ι → ℝ) → MvPowerSeries ι ℝ)
    (hD : ∀ α, ContDiff ℝ ⊤ (fun x ↦ coeff α (D x)))
    (hconst : ∀ x, constantCoeff (D x) = 1) :
    ∀ α, ContDiff ℝ ⊤ (fun x ↦ coeff α (D x)⁻¹) := by
  classical
  intro α; induction α using WellFoundedLT.induction with
  | ind α ih =>
    by_cases hα0 : α = 0
    · subst hα0
      rw [show (fun x ↦ coeff (0 : ι →₀ ℕ) (D x)⁻¹) = fun _ ↦ 1 by
        ext x; rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_inv, hconst x, inv_one]]
      exact contDiff_const
    · rw [show (fun x ↦ coeff α (D x)⁻¹) = fun x ↦ (-1 : ℝ) * ∑ p ∈ Finset.antidiagonal α,
          if p.2 < α then coeff p.1 (D x) * coeff p.2 (D x)⁻¹ else 0 by
        ext x; rw [coeff_inv, ite_eq_right_iff.mpr (fun h ↦ (hα0 h).elim), hconst x, inv_one]]
      refine contDiff_const.mul (ContDiff.sum fun p _ ↦ ?_)
      split_ifs with hlt <;> [exact (hD p.1).mul (ih p.2 hlt); exact contDiff_const]

/-- Smoothness of all Taylor coefficients of `fiberJacobianInv φ`. -/
theorem smooth_coeff_fiberJacobianInv (φ : FormalExpMap ι) (i j : ι) (α : ι →₀ ℕ) :
    ContDiff ℝ ⊤ (fun x ↦ coeff α (fiberJacobianInv φ x i j)) := by
  have hJ : ∀ r s β, ContDiff ℝ ⊤ (fun x ↦ coeff β (fiberJacobian φ x r s)) := fun r s β ↦ by
    simp only [fiberJacobian_apply, coeff_pderiv]
    exact (φ.smooth_coeff r (β + Finsupp.single s 1)).mul contDiff_const
  have hdet_inv := contDiff_coeff_inv_unit _ (contDiff_coeff_det' (fiberJacobian φ) hJ) fun x ↦ by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, constantCoeff_fiberJacobian, Matrix.det_one]
  rw [show (fun x ↦ coeff α (fiberJacobianInv φ x i j)) =
      fun x ↦ coeff α (((fiberJacobian φ x).det)⁻¹ * (fiberJacobian φ x).adjugate i j) by
    ext x; have hd := isUnit_det_fiberJacobian φ x
    rw [fiberJacobianInv_def, Matrix.inv_def, Matrix.smul_apply, smul_eq_mul,
      left_inv_eq_right_inv (Ring.inverse_mul_cancel _ hd)
        (MvPowerSeries.mul_inv_cancel _ (isUnit_iff_constantCoeff.mp hd).ne_zero)]]
  refine contDiff_coeff_mul' hdet_inv (fun β ↦ ?_) α; simp_rw [Matrix.adjugate_apply]
  refine contDiff_coeff_det' (fun x ↦ (fiberJacobian φ x).updateRow j (Pi.single i 1))
    (fun r s γ ↦ ?_) β
  by_cases hrs : r = j
  · subst hrs; simp only [Matrix.updateRow_self]; exact contDiff_const
  · simp only [Matrix.updateRow_ne hrs]; exact hJ r s γ

private lemma smooth_coeff_baseDeriv (l : ι) {σ : (ι → ℝ) → MvPowerSeries ι ℝ}
    (hσ : ∀ α, ContDiff ℝ ⊤ (fun x ↦ coeff α (σ x))) (α : ι →₀ ℕ) :
    ContDiff ℝ ⊤ (fun x ↦ coeff α (baseDeriv l σ x)) := contDiff_iterBaseDeriv [l] (hσ α)

/-- Smoothness of all Taylor coefficients of `grothendieckR φ`. -/
theorem smooth_coeff_grothendieckR (φ : FormalExpMap ι) (l j : ι) (α : ι →₀ ℕ) :
    ContDiff ℝ ⊤ (fun x ↦ coeff α (grothendieckR φ x l j)) := by
  simp only [grothendieckR_apply, map_neg, map_sum]
  exact (ContDiff.sum fun k _ ↦ contDiff_coeff_mul' (smooth_coeff_fiberJacobianInv φ j k)
    (smooth_coeff_baseDeriv l (φ.smooth_coeff k)) α).neg

/-- Smoothness of all Taylor coefficients of `grothendieckConn φ σ` when `σ` is smooth. -/
theorem smooth_coeff_grothendieckConn (φ : FormalExpMap ι) {σ : (ι → ℝ) → MvPowerSeries ι ℝ}
    (hσ : ∀ α, ContDiff ℝ ⊤ (fun x ↦ coeff α (σ x))) (l : ι) (α : ι →₀ ℕ) :
    ContDiff ℝ ⊤ (fun x ↦ coeff α (grothendieckConn φ σ x l)) := by
  simp only [grothendieckConn_apply, map_add, map_sum]
  refine (smooth_coeff_baseDeriv l hσ α).add (ContDiff.sum fun j _ ↦
    contDiff_coeff_mul' (smooth_coeff_grothendieckR φ l j) (fun β ↦ ?_) α)
  simp only [coeff_pderiv]; exact (hσ (β + Finsupp.single j 1)).mul contDiff_const

private lemma baseDeriv_comm {σ : (ι → ℝ) → MvPowerSeries ι ℝ}
    (hσ : ∀ α, ContDiff ℝ ⊤ (fun x ↦ coeff α (σ x))) (a b : ι) (x : ι → ℝ) :
    baseDeriv a (baseDeriv b σ) x = baseDeriv b (baseDeriv a σ) x := by
  ext α; exact baseScalarDeriv_comm_at a b (hσ α).contDiffAt
private lemma baseDeriv_pderiv {σ : (ι → ℝ) → MvPowerSeries ι ℝ}
    (hσ : ∀ α, ContDiff ℝ ⊤ (fun x ↦ coeff α (σ x))) (a j : ι) (x : ι → ℝ) :
    baseDeriv a (fun y ↦ pderiv (R := ℝ) j (σ y)) x = pderiv (R := ℝ) j (baseDeriv a σ x) := by
  ext α; simp only [coeff_baseDeriv, coeff_pderiv]
  rw [fderiv_mul_const ((hσ (α + Finsupp.single j 1)).differentiable (by simp) x), smul_apply,
    smul_eq_mul, mul_comm]

/-- Maurer–Cartan curvature components of the Grothendieck connection 1-form `grothendieckR`. -/
def grothendieckCurvature (φ : FormalExpMap ι) (x : ι → ℝ) (a b j : ι) : MvPowerSeries ι ℝ :=
  baseDeriv a (fun x' ↦ grothendieckR φ x' b j) x -
    baseDeriv b (fun x' ↦ grothendieckR φ x' a j) x +
    ∑ k : ι, (grothendieckR φ x a k * pderiv (R := ℝ) k (grothendieckR φ x b j) -
      grothendieckR φ x b k * pderiv (R := ℝ) k (grothendieckR φ x a j))

theorem grothendieckCurvature_def (φ : FormalExpMap ι) (x : ι → ℝ) (a b j : ι) :
    grothendieckCurvature φ x a b j = baseDeriv a (fun x' ↦ grothendieckR φ x' b j) x -
      baseDeriv b (fun x' ↦ grothendieckR φ x' a j) x +
      ∑ k : ι, (grothendieckR φ x a k * pderiv (R := ℝ) k (grothendieckR φ x b j) -
        grothendieckR φ x b k * pderiv (R := ℝ) k (grothendieckR φ x a j)) := rfl

private lemma grothendieckConn_comm_sub (φ : FormalExpMap ι) {σ : (ι → ℝ) → MvPowerSeries ι ℝ}
    (hσ : ∀ α, ContDiff ℝ ⊤ (fun x ↦ coeff α (σ x))) (x : ι → ℝ) (a b : ι) :
    grothendieckConn φ (fun y ↦ grothendieckConn φ σ y b) x a -
      grothendieckConn φ (fun y ↦ grothendieckConn φ σ y a) x b =
      ∑ j : ι, grothendieckCurvature φ x a b j * pderiv (R := ℝ) j (σ x) := by
  have hpd_sm : ∀ j α, ContDiff ℝ ⊤ (fun y ↦ coeff α (pderiv (R := ℝ) j (σ y))) := fun j α ↦ by
    simp only [coeff_pderiv]; exact (hσ (α + Finsupp.single j 1)).mul contDiff_const
  have hexpand : ∀ u v : ι, grothendieckConn φ (fun y ↦ grothendieckConn φ σ y v) x u =
      baseDeriv u (baseDeriv v σ) x +
      (∑ j : ι, grothendieckR φ x v j * pderiv (R := ℝ) j (baseDeriv u σ x)) +
      (∑ k : ι, grothendieckR φ x u k * pderiv (R := ℝ) k (baseDeriv v σ x)) +
      (∑ j : ι, baseDeriv u (fun y ↦ grothendieckR φ y v j) x * pderiv (R := ℝ) j (σ x)) +
      (∑ k : ι, ∑ j : ι, grothendieckR φ x u k * pderiv (R := ℝ) k (grothendieckR φ x v j) *
        pderiv (R := ℝ) j (σ x)) +
      ∑ k : ι, ∑ j : ι, grothendieckR φ x u k * grothendieckR φ x v j *
        pderiv (R := ℝ) k (pderiv (R := ℝ) j (σ x)) := fun u v ↦ by
    have hsum_diff : ∀ α, DifferentiableAt ℝ (fun y ↦ coeff α
        (∑ j : ι, grothendieckR φ y v j * pderiv (R := ℝ) j (σ y))) x := fun α ↦ by
      rw [show (fun y ↦ coeff α (∑ j : ι, grothendieckR φ y v j * pderiv (R := ℝ) j (σ y))) =
          fun y ↦ ∑ j, coeff α (grothendieckR φ y v j * pderiv (R := ℝ) j (σ y)) by ext y; simp]
      exact (ContDiff.sum fun j _ ↦ contDiff_coeff_mul'
        (smooth_coeff_grothendieckR φ v j) (hpd_sm j) α).differentiable (by simp) x
    rw [grothendieckConn_apply, show (fun y ↦ grothendieckConn φ σ y v) = baseDeriv v σ +
        fun y ↦ ∑ j : ι, grothendieckR φ y v j * pderiv (R := ℝ) j (σ y) from
        funext fun y ↦ grothendieckConn_apply φ σ y v,
      baseDeriv_add' u (fun α ↦ (smooth_coeff_baseDeriv v hσ α).differentiable (by simp) x)
        hsum_diff,
      baseDeriv_sum' u Finset.univ fun j _ α ↦ (contDiff_coeff_mul'
        (smooth_coeff_grothendieckR φ v j) (hpd_sm j) α).differentiable (by simp) x]
    have hterm : ∀ j ∈ (Finset.univ : Finset ι),
        baseDeriv u (fun y ↦ grothendieckR φ y v j * pderiv (R := ℝ) j (σ y)) x =
        grothendieckR φ x v j * pderiv (R := ℝ) j (baseDeriv u σ x) +
          baseDeriv u (fun y ↦ grothendieckR φ y v j) x * pderiv (R := ℝ) j (σ x) := fun j _ ↦ by
      have hm := baseDeriv_mul' u
        (fun α ↦ (smooth_coeff_grothendieckR φ v j α).differentiable (by simp) x)
        (fun α ↦ (hpd_sm j α).differentiable (by simp) x)
      rw [Pi.mul_def] at hm; rw [hm, baseDeriv_pderiv hσ u j x]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    simp only [grothendieckConn_apply, map_add, map_sum, Derivation.leibniz, smul_eq_mul, mul_add,
      Finset.mul_sum, Finset.sum_add_distrib]
    have hr1 : ∀ k : ι, (∑ j : ι, grothendieckR φ x u k * (grothendieckR φ x v j *
        pderiv (R := ℝ) k (pderiv (R := ℝ) j (σ x)))) = ∑ j : ι, grothendieckR φ x u k *
          grothendieckR φ x v j * pderiv (R := ℝ) k (pderiv (R := ℝ) j (σ x)) := fun k ↦
      Finset.sum_congr rfl fun j _ ↦ by ring
    have hr2 : ∀ k : ι, (∑ j : ι, grothendieckR φ x u k * (pderiv (R := ℝ) j (σ x) *
        pderiv (R := ℝ) k (grothendieckR φ x v j))) = ∑ j : ι, grothendieckR φ x u k *
          pderiv (R := ℝ) k (grothendieckR φ x v j) * pderiv (R := ℝ) j (σ x) := fun k ↦
      Finset.sum_congr rfl fun j _ ↦ by ring
    simp only [hr1, hr2]; abel
  have h2nd : (∑ k : ι, ∑ j : ι, grothendieckR φ x a k * grothendieckR φ x b j *
      pderiv (R := ℝ) k (pderiv (R := ℝ) j (σ x))) = ∑ k : ι, ∑ j : ι, grothendieckR φ x b k *
        grothendieckR φ x a j * pderiv (R := ℝ) k (pderiv (R := ℝ) j (σ x)) := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [pderiv_comm j k]; ring
  rw [hexpand a b, hexpand b a, baseDeriv_comm hσ a b x, h2nd]
  simp only [grothendieckCurvature_def, add_mul, sub_mul, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.sum_mul]
  rw [Finset.sum_comm (f := fun j k ↦ grothendieckR φ x a k *
      pderiv (R := ℝ) k (grothendieckR φ x b j) * pderiv (R := ℝ) j (σ x)),
    Finset.sum_comm (f := fun j k ↦ grothendieckR φ x b k *
      pderiv (R := ℝ) k (grothendieckR φ x a j) * pderiv (R := ℝ) j (σ x))]; abel

/-- Maurer–Cartan flatness equation for the Grothendieck connection coefficients `grothendieckR`. -/
theorem grothendieckCurvature_eq_zero (φ : FormalExpMap ι) (x : ι → ℝ) (a b r : ι) :
    grothendieckCurvature φ x a b r = 0 := by
  have h0 : ∀ m : ι, ∑ j, grothendieckCurvature φ x a b j * fiberJacobian φ x m j = 0 := fun m ↦ by
    have hcomm := grothendieckConn_comm_sub φ (φ.smooth_coeff m) x a b
    have hc0 : ∀ u : ι, grothendieckConn φ (fun _ ↦ (0 : MvPowerSeries ι ℝ)) x u = 0 := fun u ↦ by
      simpa using grothendieckConn_C φ 0 x u
    rw [show (fun y ↦ grothendieckConn φ (fun z ↦ φ.series z m) y b) = fun _ ↦ 0 from
        funext fun y ↦ grothendieckConn_series φ m y b,
      show (fun y ↦ grothendieckConn φ (fun z ↦ φ.series z m) y a) = fun _ ↦ 0 from
        funext fun y ↦ grothendieckConn_series φ m y a, hc0 a, hc0 b, sub_self] at hcomm
    simpa [fiberJacobian_apply] using hcomm.symm
  have hsum : (∑ m : ι, fiberJacobianInv φ x r m *
      ∑ j : ι, grothendieckCurvature φ x a b j * fiberJacobian φ x m j) = 0 :=
    Finset.sum_eq_zero fun m _ ↦ by rw [h0 m, mul_zero]
  simp_rw [Finset.mul_sum] at hsum; rw [Finset.sum_comm] at hsum
  have hcollapse : ∀ j : ι, (∑ m : ι, fiberJacobianInv φ x r m *
      (grothendieckCurvature φ x a b j * fiberJacobian φ x m j)) =
      if r = j then grothendieckCurvature φ x a b j else 0 := fun j ↦ by
    have hinv : (∑ m : ι, fiberJacobianInv φ x r m * fiberJacobian φ x m j) =
        if r = j then 1 else 0 := by
      simpa [Matrix.mul_apply, Matrix.one_apply] using
        congrArg (fun M : Matrix ι ι _ ↦ M r j) (fiberJacobianInv_mul φ x)
    calc (∑ m : ι, fiberJacobianInv φ x r m *
          (grothendieckCurvature φ x a b j * fiberJacobian φ x m j))
        = grothendieckCurvature φ x a b j *
            ∑ m : ι, fiberJacobianInv φ x r m * fiberJacobian φ x m j := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ ↦ by ring
      _ = if r = j then grothendieckCurvature φ x a b j else 0 := by rw [hinv]; split_ifs <;> simp
  rw [Finset.sum_congr rfl fun j _ ↦ hcollapse j, Finset.sum_ite_eq,
    ite_eq_left_iff.mpr fun h ↦ (h (Finset.mem_univ r)).elim] at hsum; exact hsum

/-- Flatness (`D_G^2 = 0`) of the classical Grothendieck connection on smooth formal sections. -/
theorem grothendieckConn_comm (φ : FormalExpMap ι) {σ : (ι → ℝ) → MvPowerSeries ι ℝ}
    (hσ : ∀ α, ContDiff ℝ ⊤ (fun x ↦ coeff α (σ x))) (x : ι → ℝ) (a b : ι) :
    grothendieckConn φ (fun y ↦ grothendieckConn φ σ y b) x a =
      grothendieckConn φ (fun y ↦ grothendieckConn φ σ y a) x b := by
  refine sub_eq_zero.mp ?_
  rw [grothendieckConn_comm_sub φ hσ x a b]; simp [grothendieckCurvature_eq_zero]

/-- Exterior covariant derivative `d_G` on formal-power-series-valued 1-forms. -/
def grothendieckConnOneForm (φ : FormalExpMap ι) (θ : (ι → ℝ) → ι → MvPowerSeries ι ℝ)
    (x : ι → ℝ) (a b : ι) : MvPowerSeries ι ℝ :=
  grothendieckConn φ (fun y ↦ θ y b) x a - grothendieckConn φ (fun y ↦ θ y a) x b

theorem grothendieckConnOneForm_def (φ : FormalExpMap ι) (θ : (ι → ℝ) → ι → MvPowerSeries ι ℝ)
    (x : ι → ℝ) (a b : ι) : grothendieckConnOneForm φ θ x a b =
      grothendieckConn φ (fun y ↦ θ y b) x a - grothendieckConn φ (fun y ↦ θ y a) x b := rfl

/-- Skew-symmetry of `grothendieckConnOneForm`. -/
theorem grothendieckConnOneForm_skew (φ : FormalExpMap ι) (θ : (ι → ℝ) → ι → MvPowerSeries ι ℝ)
    (x : ι → ℝ) (a b : ι) :
    grothendieckConnOneForm φ θ x b a = -grothendieckConnOneForm φ θ x a b := by
  simp [grothendieckConnOneForm_def]

/-- Exact 1-forms `D_G σ` are `d_G`-closed (`d_G (D_G σ) = 0`). -/
theorem grothendieckConnOneForm_exact (φ : FormalExpMap ι) {σ : (ι → ℝ) → MvPowerSeries ι ℝ}
    (hσ : ∀ α, ContDiff ℝ ⊤ (fun x ↦ coeff α (σ x))) (x : ι → ℝ) (a b : ι) :
    grothendieckConnOneForm φ (grothendieckConn φ σ) x a b = 0 :=
  sub_eq_zero.mpr (grothendieckConn_comm φ hσ x a b)

private def fiberPoincare (η : ι → MvPowerSeries ι ℝ) : MvPowerSeries ι ℝ := fun α ↦
  if α = 0 then 0 else (α.degree : ℝ)⁻¹ * ∑ a ∈ α.support, coeff (α - Finsupp.single a 1) (η a)
omit [Fintype ι] in
@[simp] private lemma coeff_fiberPoincare (η : ι → MvPowerSeries ι ℝ) (α : ι →₀ ℕ) :
    coeff α (fiberPoincare η) = if α = 0 then 0 else
      (α.degree : ℝ)⁻¹ * ∑ a ∈ α.support, coeff (α - Finsupp.single a 1) (η a) := rfl
omit [Fintype ι] in
@[simp] private lemma constantCoeff_fiberPoincare (η : ι → MvPowerSeries ι ℝ) :
    constantCoeff (fiberPoincare η) = 0 := by rw [← coeff_zero_eq_constantCoeff_apply]; simp
omit [Fintype ι] in
private lemma coeff_pderiv_fiberPoincare (η : ι → MvPowerSeries ι ℝ) (β : ι →₀ ℕ) (b : ι) :
    coeff β (pderiv (R := ℝ) b (fiberPoincare η)) = coeff β (η b) - ((β.degree : ℝ) + 1)⁻¹ *
      ∑ a ∈ β.support, coeff (β - Finsupp.single a 1)
        (pderiv (R := ℝ) a (η b) - pderiv (R := ℝ) b (η a)) := by
  let α : ι →₀ ℕ := β + Finsupp.single b 1
  have hα0 : α ≠ 0 := fun h ↦ by simpa [α] using DFunLike.congr_fun h b
  have hαdeg : (α.degree : ℝ) = (β.degree : ℝ) + 1 := by
    rw [show α.degree = β.degree + 1 by simp [α, map_add, Finsupp.degree_single]]; push_cast; rfl
  have hsupp : α.support = insert b (β.support.erase b) := by
    ext a; by_cases hab : a = b <;> simp [α, hab, Finsupp.mem_support_iff]
  have h_euler : ∀ (g : MvPowerSeries ι ℝ) (a : ι), a ∈ β.support →
      coeff (β - Finsupp.single a 1) (pderiv (R := ℝ) a g) = coeff β g * (β a : ℝ) :=
    fun g a ha ↦ by
      have hne := Finsupp.mem_support_iff.mp ha
      rw [coeff_pderiv, Finsupp.sub_add_single_one_cancel hne]
      congr 1; simp [Finsupp.single_eq_same, Nat.cast_sub (Nat.pos_of_ne_zero hne)]
  have h_erase : ∀ a ∈ β.support.erase b, ((β b : ℝ) + 1) * coeff (α - Finsupp.single a 1) (η a) =
      coeff (β - Finsupp.single a 1) (pderiv (R := ℝ) b (η a)) := fun a ha ↦ by
    have hab : a ≠ b := Finset.ne_of_mem_erase ha
    have hsub : α - Finsupp.single a 1 = (β - Finsupp.single a 1) + Finsupp.single b 1 := by
      ext c; by_cases hca : c = a
      · subst hca; simp [α, hab.symm]
      · by_cases hcb : c = b <;> simp [α, hab, Ne.symm hca, hcb]
    rw [coeff_pderiv, hsub, show ((β - Finsupp.single a 1 : ι →₀ ℕ) b) = β b by simp [hab],
      mul_comm]
  have h_comb : ((β b : ℝ) * coeff β (η b) + ∑ a ∈ β.support.erase b,
      coeff (β - Finsupp.single a 1) (pderiv (R := ℝ) b (η a))) = ∑ a ∈ β.support,
        coeff (β - Finsupp.single a 1) (pderiv (R := ℝ) b (η a)) := by
    by_cases hb : b ∈ β.support
    · rw [← Finset.add_sum_erase _ _ hb, h_euler (η b) b hb, mul_comm]
    · rw [Finsupp.notMem_support_iff.mp hb, Nat.cast_zero, zero_mul, zero_add,
        Finset.erase_eq_of_notMem hb]
  have hpos : ((β.degree : ℝ) + 1) ≠ 0 := by positivity
  have hlhs : ((β.degree : ℝ) + 1) * coeff β (pderiv (R := ℝ) b (fiberPoincare η)) =
      coeff β (η b) + ∑ a ∈ β.support,
        coeff (β - Finsupp.single a 1) (pderiv (R := ℝ) b (η a)) := by
    rw [coeff_pderiv, show β + Finsupp.single b 1 = α from rfl, coeff_fiberPoincare]
    simp only [hα0, ↓reduceIte, hαdeg]
    have hcancel : ((β.degree : ℝ) + 1) * (((β.degree : ℝ) + 1)⁻¹ *
        (∑ a ∈ α.support, coeff (α - Finsupp.single a 1) (η a)) * ((β b : ℝ) + 1)) =
        ((β b : ℝ) + 1) * ∑ a ∈ α.support, coeff (α - Finsupp.single a 1) (η a) := by
      field_simp [hpos]
    rw [hcancel, hsupp, Finset.sum_insert (Finset.notMem_erase b _), mul_add, Finset.mul_sum,
      Finset.sum_congr rfl h_erase, show α - Finsupp.single b 1 = β by ext c; simp [α]]
    linarith [h_comb]
  have hrhs : ((β.degree : ℝ) + 1) * (coeff β (η b) - ((β.degree : ℝ) + 1)⁻¹ *
      ∑ a ∈ β.support, coeff (β - Finsupp.single a 1)
        (pderiv (R := ℝ) a (η b) - pderiv (R := ℝ) b (η a))) =
      coeff β (η b) + ∑ a ∈ β.support,
        coeff (β - Finsupp.single a 1) (pderiv (R := ℝ) b (η a)) := by
    rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hpos, one_mul,
      Finset.sum_congr rfl fun a _ ↦ map_sub _ _ _, Finset.sum_sub_distrib,
      Finset.sum_congr rfl fun a ha ↦ h_euler (η b) a ha, ← Finset.mul_sum, Finsupp.degree_apply,
      Nat.cast_sum]; ring
  exact mul_left_cancel₀ hpos (hlhs.trans hrhs.symm)
private def tildeR (φ : FormalExpMap ι) (x : ι → ℝ) (a j : ι) : MvPowerSeries ι ℝ :=
  grothendieckR φ x a j - C (if j = a then -1 else 0)
private lemma constantCoeff_tildeR (φ : FormalExpMap ι) (x : ι → ℝ) (a j : ι) :
    constantCoeff (tildeR φ x a j) = 0 := by simp [tildeR, constantCoeff_grothendieckR]
private def grothendieckPerturb (φ : FormalExpMap ι) (σ : (ι → ℝ) → MvPowerSeries ι ℝ)
    (x : ι → ℝ) (a : ι) : MvPowerSeries ι ℝ :=
  baseDeriv a σ x + ∑ j : ι, tildeR φ x a j * pderiv (R := ℝ) j (σ x)
private lemma grothendieckConn_eq_perturb_sub_pderiv (φ : FormalExpMap ι)
    (σ : (ι → ℝ) → MvPowerSeries ι ℝ) (x : ι → ℝ) (a : ι) :
    grothendieckConn φ σ x a = grothendieckPerturb φ σ x a - pderiv (R := ℝ) a (σ x) := by
  rw [grothendieckConn_apply, grothendieckPerturb]
  have hr : ∀ j : ι, grothendieckR φ x a j = tildeR φ x a j + C (if j = a then -1 else 0) :=
    fun j ↦ by simp [tildeR]
  simp_rw [hr, add_mul, Finset.sum_add_distrib]
  have hdelta : (∑ j : ι, C (if j = a then (-1 : ℝ) else 0) * pderiv (R := ℝ) j (σ x)) =
      -pderiv (R := ℝ) a (σ x) := by
    rw [Finset.sum_eq_single a (fun j _ hja ↦ by simp [hja]) (fun ha ↦ by simp at ha)]; simp
  rw [hdelta]; abel
private lemma coeff_grothendieckPerturb_congr_of_le (φ : FormalExpMap ι)
    {σ₁ σ₂ : (ι → ℝ) → MvPowerSeries ι ℝ} {δ : ι →₀ ℕ}
    (heq : ∀ γ : ι →₀ ℕ, γ.degree ≤ δ.degree → ∀ y, coeff γ (σ₁ y) = coeff γ (σ₂ y))
    (x : ι → ℝ) (a : ι) :
    coeff δ (grothendieckPerturb φ σ₁ x a) = coeff δ (grothendieckPerturb φ σ₂ x a) := by
  simp only [grothendieckPerturb, map_add, map_sum, coeff_baseDeriv,
    show (fun x' ↦ coeff δ (σ₁ x')) = fun x' ↦ coeff δ (σ₂ x') from funext (heq δ le_rfl)]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [coeff_mul, coeff_mul]; refine Finset.sum_congr rfl fun p hp ↦ ?_
  by_cases hp1 : p.1 = 0
  · rw [hp1, coeff_zero_eq_constantCoeff_apply, constantCoeff_tildeR, zero_mul, zero_mul]
  · have hdeg : (p.2 + Finsupp.single j 1).degree ≤ δ.degree := by
      have hp_deg := congrArg Finsupp.degree (Finset.mem_antidiagonal.mp hp)
      have hp1_pos : 1 ≤ p.1.degree :=
        Nat.pos_of_ne_zero fun h0 ↦ hp1 ((Finsupp.degree_eq_zero_iff _).mp h0)
      rw [map_add] at hp_deg; rw [map_add, Finsupp.degree_single]; omega
    simp only [coeff_pderiv, heq _ hdeg x]
private def poincareApprox (φ : FormalExpMap ι) (θ : (ι → ℝ) → ι → MvPowerSeries ι ℝ) :
    ℕ → (ι → ℝ) → MvPowerSeries ι ℝ
  | 0 => fun _ ↦ 0
  | N + 1 => fun x ↦ fiberPoincare fun a ↦ grothendieckPerturb φ (poincareApprox φ θ N) x a - θ x a
private lemma smooth_coeff_poincareApprox (φ : FormalExpMap ι)
    {θ : (ι → ℝ) → ι → MvPowerSeries ι ℝ}
    (hθ : ∀ a α, ContDiff ℝ ⊤ (fun x ↦ coeff α (θ x a))) (N : ℕ) :
    ∀ α, ContDiff ℝ ⊤ (fun x ↦ coeff α (poincareApprox φ θ N x)) := by
  induction N with
  | zero => intro α; simp [poincareApprox, contDiff_const]
  | succ N ih =>
    have htr : ∀ a j α, ContDiff ℝ ⊤ (fun x ↦ coeff α (tildeR φ x a j)) := fun a j α ↦ by
      simp only [tildeR, map_sub]; exact (smooth_coeff_grothendieckR φ a j α).sub contDiff_const
    have hpert : ∀ a β, ContDiff ℝ ⊤
        (fun x ↦ coeff β (grothendieckPerturb φ (poincareApprox φ θ N) x a)) := fun a β ↦ by
      simp only [grothendieckPerturb, map_add, map_sum]
      refine (smooth_coeff_baseDeriv a ih β).add (ContDiff.sum fun j _ ↦
        contDiff_coeff_mul' (htr a j) (fun γ ↦ ?_) β)
      simp only [coeff_pderiv]; exact (ih (γ + Finsupp.single j 1)).mul contDiff_const
    intro α; by_cases hα : α = 0
    · subst hα
      rw [show (fun x ↦ coeff (0 : ι →₀ ℕ) (poincareApprox φ θ (N + 1) x)) = fun _ ↦ 0 by
        ext x; simp [poincareApprox]]; exact contDiff_const
    · rw [show (fun x ↦ coeff α (poincareApprox φ θ (N + 1) x)) = fun x ↦ (α.degree : ℝ)⁻¹ *
          ∑ a ∈ α.support, (coeff (α - Finsupp.single a 1)
            (grothendieckPerturb φ (poincareApprox φ θ N) x a) -
            coeff (α - Finsupp.single a 1) (θ x a)) by ext x; simp [poincareApprox, hα]]
      exact contDiff_const.mul (ContDiff.sum fun a _ ↦ (hpert a _).sub (hθ a _))
private lemma poincareApprox_eq_succ (φ : FormalExpMap ι) (θ : (ι → ℝ) → ι → MvPowerSeries ι ℝ) :
    ∀ (N : ℕ) {α : ι →₀ ℕ}, α.degree ≤ N → ∀ x,
      coeff α (poincareApprox φ θ (N + 1) x) = coeff α (poincareApprox φ θ N x) := by
  intro N; induction N with
  | zero =>
    intro α hα x
    obtain rfl : α = 0 := (Finsupp.degree_eq_zero_iff α).mp (Nat.eq_zero_of_le_zero hα)
    simp [poincareApprox]
  | succ N ih =>
    intro α hα x; by_cases hα0 : α = 0
    · subst hα0; simp [poincareApprox]
    · simp only [poincareApprox, coeff_fiberPoincare, hα0, ↓reduceIte, map_sub]; congr 1
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      have hdeg : (α - Finsupp.single a 1).degree ≤ N := by
        have hd := congrArg Finsupp.degree
          (Finsupp.sub_add_single_one_cancel (Finsupp.mem_support_iff.mp ha))
        rw [map_add, Finsupp.degree_single] at hd; omega
      exact congrArg (· - _) (coeff_grothendieckPerturb_congr_of_le φ
        (fun γ hγ y ↦ ih (hγ.trans hdeg) y) x a)
private lemma poincareApprox_stabilizes (φ : FormalExpMap ι)
    (θ : (ι → ℝ) → ι → MvPowerSeries ι ℝ) {N M : ℕ} (hNM : N ≤ M) {α : ι →₀ ℕ}
    (hα : α.degree ≤ N) (x : ι → ℝ) :
    coeff α (poincareApprox φ θ M x) = coeff α (poincareApprox φ θ N x) := by
  induction M, hNM using Nat.le_induction with
  | base => rfl
  | succ k hNk ih => rw [poincareApprox_eq_succ φ θ k (hα.trans hNk) x, ih]

/-- Degree-1 Poincaré lemma for `D_G`: smooth `d_G`-closed 1-forms are `D_G`-exact. -/
theorem exists_grothendieckConn_eq_of_closed_oneForm (φ : FormalExpMap ι)
    {θ : (ι → ℝ) → ι → MvPowerSeries ι ℝ}
    (hθ_smooth : ∀ a α, ContDiff ℝ ⊤ (fun x ↦ coeff α (θ x a)))
    (hθ_closed : ∀ x a b, grothendieckConnOneForm φ θ x a b = 0) :
    ∃ σ : (ι → ℝ) → MvPowerSeries ι ℝ,
      (∀ α, ContDiff ℝ ⊤ (fun x ↦ coeff α (σ x))) ∧
      (∀ x, constantCoeff (σ x) = 0) ∧
      (∀ x a, grothendieckConn φ σ x a = θ x a) := by
  let σ : (ι → ℝ) → MvPowerSeries ι ℝ := fun x α ↦ coeff α (poincareApprox φ θ α.degree x)
  have hσ_smooth : ∀ α, ContDiff ℝ ⊤ (fun x ↦ coeff α (σ x)) := fun α ↦
    smooth_coeff_poincareApprox φ hθ_smooth α.degree α
  have hσ_cc : ∀ x, constantCoeff (σ x) = 0 := fun x ↦ by
    rw [← coeff_zero_eq_constantCoeff_apply]
    change coeff 0 (poincareApprox φ θ 0 x) = 0; simp [poincareApprox]
  have hσ_approx : ∀ (N : ℕ) {γ : ι →₀ ℕ}, γ.degree ≤ N → ∀ y,
      coeff γ (σ y) = coeff γ (poincareApprox φ θ N y) :=
    fun N _ hγ y ↦ (poincareApprox_stabilizes φ θ hγ le_rfl y).symm
  have hfp : ∀ x, σ x = fiberPoincare fun a ↦ grothendieckPerturb φ σ x a - θ x a := fun x ↦ by
    ext α; by_cases hα0 : α = 0
    · subst hα0; rw [coeff_fiberPoincare]; simpa using hσ_cc x
    · obtain ⟨N, hN⟩ : ∃ N, α.degree = N + 1 :=
        Nat.exists_eq_succ_of_ne_zero fun h0 ↦ hα0 ((Finsupp.degree_eq_zero_iff α).mp h0)
      change coeff α (poincareApprox φ θ α.degree x) = _
      rw [hN]; simp only [poincareApprox, coeff_fiberPoincare, hα0, ↓reduceIte, map_sub]; congr 1
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      have hdeg : (α - Finsupp.single a 1).degree ≤ N := by
        have hd := congrArg Finsupp.degree
          (Finsupp.sub_add_single_one_cancel (Finsupp.mem_support_iff.mp ha))
        rw [map_add, Finsupp.degree_single] at hd; omega
      exact congrArg (· - _) (coeff_grothendieckPerturb_congr_of_le φ
        (fun γ hγ y ↦ (hσ_approx N (hγ.trans hdeg) y).symm) x a)
  let r : (ι → ℝ) → ι → MvPowerSeries ι ℝ := fun x b ↦ grothendieckConn φ σ x b - θ x b
  have hr_closed : ∀ x a b, grothendieckConnOneForm φ r x a b = 0 := fun x a b ↦ by
    have hex := sub_eq_zero.mp (grothendieckConnOneForm_exact φ hσ_smooth x a b)
    have hcl := sub_eq_zero.mp (hθ_closed x a b)
    rw [grothendieckConnOneForm_def,
      grothendieckConn_sub φ
        (fun α ↦ (smooth_coeff_grothendieckConn φ hσ_smooth b α).differentiable (by simp) x)
        (fun α ↦ (hθ_smooth b α).differentiable (by simp) x),
      grothendieckConn_sub φ
        (fun α ↦ (smooth_coeff_grothendieckConn φ hσ_smooth a α).differentiable (by simp) x)
        (fun α ↦ (hθ_smooth a α).differentiable (by simp) x), hex, hcl]; abel
  have hr_zero : ∀ N : ℕ, ∀ β : ι →₀ ℕ, β.degree = N → ∀ x b, coeff β (r x b) = 0 := by
    intro N; induction N using Nat.strong_induction_on with
    | ind N ih =>
      intro β hβ x b
      let η : ι → MvPowerSeries ι ℝ := fun a ↦ grothendieckPerturb φ σ x a - θ x a
      have hr_eq : ∀ c : ι, r x c = η c - pderiv (R := ℝ) c (σ x) := fun c ↦ by
        simp only [r, η, grothendieckConn_eq_perturb_sub_pderiv]; abel
      have hfp_η : σ x = fiberPoincare η := hfp x
      have hcurl : ∀ a : ι, pderiv (R := ℝ) a (η b) - pderiv (R := ℝ) b (η a) =
          pderiv (R := ℝ) a (r x b) - pderiv (R := ℝ) b (r x a) := fun a ↦ by
        simp only [hr_eq b, hr_eq a, map_sub, pderiv_comm a b (σ x)]; abel
      have hr_coeff : coeff β (r x b) = ((β.degree : ℝ) + 1)⁻¹ * ∑ a ∈ β.support,
          coeff (β - Finsupp.single a 1)
            (pderiv (R := ℝ) a (r x b) - pderiv (R := ℝ) b (r x a)) := by
        calc coeff β (r x b)
            = coeff β (η b) - coeff β (pderiv (R := ℝ) b (fiberPoincare η)) := by
              rw [hr_eq b, map_sub, hfp_η]
          _ = _ := by rw [coeff_pderiv_fiberPoincare]; simp_rw [hcurl]; ring
      rw [hr_coeff]
      suffices hsum : (∑ a ∈ β.support, coeff (β - Finsupp.single a 1)
          (pderiv (R := ℝ) a (r x b) - pderiv (R := ℝ) b (r x a))) = 0 by rw [hsum, mul_zero]
      refine Finset.sum_eq_zero fun a ha ↦ ?_
      let δ := β - Finsupp.single a 1
      have hδ_lt : δ.degree < N := by
        have hd := congrArg Finsupp.degree
          (Finsupp.sub_add_single_one_cancel (Finsupp.mem_support_iff.mp ha))
        dsimp only [δ]; rw [map_add, Finsupp.degree_single] at hd; omega
      have hcl := hr_closed x a b
      rw [grothendieckConnOneForm_def, grothendieckConn_eq_perturb_sub_pderiv,
        grothendieckConn_eq_perturb_sub_pderiv] at hcl
      have hp_eq : pderiv (R := ℝ) a (r x b) - pderiv (R := ℝ) b (r x a) =
          grothendieckPerturb φ (fun y ↦ r y b) x a -
            grothendieckPerturb φ (fun y ↦ r y a) x b := by
        have h0 := sub_eq_zero.mp hcl
        calc pderiv (R := ℝ) a (r x b) - pderiv (R := ℝ) b (r x a)
            = grothendieckPerturb φ (fun y ↦ r y b) x a -
                (grothendieckPerturb φ (fun y ↦ r y b) x a - pderiv (R := ℝ) a (r x b)) -
                pderiv (R := ℝ) b (r x a) := by abel
          _ = grothendieckPerturb φ (fun y ↦ r y b) x a -
                grothendieckPerturb φ (fun y ↦ r y a) x b := by rw [h0]; abel
      have hpert0 : ∀ c u : ι, coeff δ (grothendieckPerturb φ (fun y ↦ r y c) x u) = 0 :=
        fun c u ↦ by
          rw [coeff_grothendieckPerturb_congr_of_le φ (σ₁ := fun y ↦ r y c) (σ₂ := fun _ ↦ 0)
              (fun γ hγ y ↦ ih γ.degree (hγ.trans_lt hδ_lt) γ rfl y c) x u,
            show grothendieckPerturb φ (fun _ ↦ 0) x u = 0 by
              have hb0 : baseDeriv u (fun _ : ι → ℝ ↦ (0 : MvPowerSeries ι ℝ)) x = 0 := by
                ext γ; simp [coeff_baseDeriv]
              simp [grothendieckPerturb, hb0], map_zero]
      rw [hp_eq, map_sub, hpert0 b a, hpert0 a b, sub_self]
  refine ⟨σ, hσ_smooth, hσ_cc, fun x a ↦ sub_eq_zero.mp ?_⟩
  ext β; exact hr_zero β.degree β rfl x a
end MaurerCartanAndPoincare

end Papers.arxiv_1912_08742
