module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miguel Rodríguez Peña, "The Poincar\'e
   Problem for foliations on Compact Toric Orbifolds", arXiv:1904.12229v2,
   https://arxiv.org/abs/1904.12229. Original paper copyright (c) 2019-2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.KoszulComplex.HeightExactness
public import Papers.arxiv_1904_12229.Foliations

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Order.Minimal
import TauCeti.RingTheory.KoszulComplex.Regular
import TauCeti.RingTheory.Regular.RegularSequence

/-!
# Cox Suborbifold Slice Criterion, Normal Forms, and the Poincaré Problem on Toric Orbifolds

This module formalizes the Cox quotient and quasi-smooth suborbifold slice theorems together with
the Koszul normal-form theorems and degree bounds for the Poincaré problem on complete toric
varieties and orbifolds, under standard Lean axioms.

## Main declarations

- **Cox quotient, slices, and graded derivations**: `cox_quotient_theorem`,
  `exists_fullDim_cone_ge`, `isQuasiSmoothHypersurface_iff_forall_fullDim_slice`,
  `pderiv_mem_coxHomogeneousSubmodule`,
  `QuasiHomogeneousVectorField.toDerivation_mem_coxHomogeneousSubmodule`,
  `IsFoliationInvariantHypersurface.exists_homogeneous_cofactor`, `koszulHamiltonianDerivation`,
  `koszulHamiltonianVectorField`.
- **Normal Form 1 and Poincaré Problem 1**: `normal_form_one_of_eulerWeight_ne_zero`,
  `exists_normal_form_one`, `exists_nonzero_koszulCoeff_of_notMem_radialModule`,
  `poincare_problem_one_pair`, `poincare_problem_one`, `poincare_problem_one_coord`.
- **Normal Form 2 and Poincaré Problem 2**: `normal_form_two`, `normal_form_two_of_isRegular`,
  `normal_form_two_of_le_height`, `poincare_problem_two_pair`, `poincare_problem_two`,
  `poincare_problem_two_of_isRegular`, `poincare_problem_two_of_le_height`,
  `poincare_problem_two_coord`.

## Formalization Notes

Compiled source `main.tex` (`arXiv:1904.12229v2`), Sections 2.2–2.3
(Theorems 2.1 and 2.2) and Section 4 (Theorems 4.1–4.4 and Remark 4.1). In Theorem 4.1, `θ_i(α)`
appears in the denominator for all `i = 1, ..., r`, whereas an individual basis ray relation can
satisfy `θ_i(α) = 0` (e.g., on `ℙ¹ × ℙ¹`). Here `normal_form_one_of_eulerWeight_ne_zero` proves the
decomposition whenever `θ(α) ≠ 0`, and `exists_normal_form_one` shows every `ℤ`-basis of integral
ray relations on a complete fan has some `b i₀` with `θ_{i₀}(α) ≠ 0`, sufficing for Theorem 4.2
and Remark 4.1.
-/

public section

namespace Papers.arxiv_1904_12229

open TauCeti.Toric

/-! ### 1. Cox Quotient, Suborbifold Slice Criterion, and Graded Derivations -/

section CoxQuotientTheorem

variable {N : Type} {V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

/-- **Cox Quotient Theorem**: for `Φ` with spanning rays, `Φ.coxRegularOpen ℂ` is `Φ.CoxGroup ℂ`-
invariant, `Φ.coxQuotientToComplexPoint` is surjective, and bijective iff `Φ.IsSimplicial`. -/
theorem cox_quotient_theorem {Φ : Fan i} (hspan : Φ.HasSpanningRays) :
    (∀ (g : Φ.CoxGroup ℂ) (z : Φ.Ray → ℂ),
      g • z ∈ Φ.coxRegularOpen ℂ ↔ z ∈ Φ.coxRegularOpen ℂ) ∧
    Function.Surjective (Φ.coxQuotientToComplexPoint hspan) ∧
    (Function.Bijective (Φ.coxQuotientToComplexPoint hspan) ↔ Φ.IsSimplicial) :=
  ⟨fun g _ ↦ Φ.smul_mem_coxRegularOpen_iff g, Φ.surjective_coxQuotientToComplexPoint hspan,
    Φ.bijective_coxQuotientToComplexPoint_iff_isSimplicial hspan⟩

end CoxQuotientTheorem

section SuborbifoldSliceAndGradedDerivations

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

private theorem mem_hull_of_forall_inv_add_smul_mem {σ : PointedCone ℝ V} (hσ : σ.IsSimplicial)
    {x₀ y : V} {S : Set ℕ} (hS : S.Infinite) (hmem : ∀ m ∈ S, x₀ + ((m : ℝ) + 1)⁻¹ • y ∈ σ) :
    x₀ ∈ σ ∧ y ∈ Submodule.span ℝ (σ : Set V) := by
  obtain ⟨s, hs, hli, hsσ⟩ := hσ; have _ : Finite s := hs.to_subtype
  let v : s → V := Subtype.val; have hv : LinearIndependent ℝ v := hli
  have hhull : PointedCone.hull ℝ (v '' Set.univ) = σ := by
    rw [Set.image_univ, Subtype.range_coe, hsσ]
  obtain ⟨m₁, hm₁⟩ := hS.nonempty; obtain ⟨m₂, hm₂, hlt⟩ := hS.exists_gt m₁
  have hx₁ := Submodule.subset_span (R := ℝ) (hmem m₁ hm₁)
  have hx₂ := Submodule.subset_span (R := ℝ) (hmem m₂ hm₂)
  have hdiff : (((m₁ : ℝ) + 1)⁻¹ - ((m₂ : ℝ) + 1)⁻¹) • y ∈ Submodule.span ℝ (σ : Set V) := by
    simpa [add_sub_add_left_eq_sub, sub_smul] using Submodule.sub_mem _ hx₁ hx₂
  have hc_ne : ((m₁ : ℝ) + 1)⁻¹ - ((m₂ : ℝ) + 1)⁻¹ ≠ 0 := sub_ne_zero.2 <| ne_of_gt <|
    inv_strictAnti₀ (by positivity) (by exact_mod_cast Nat.succ_lt_succ hlt)
  have hy_span : y ∈ Submodule.span ℝ (σ : Set V) := by
    simpa [hc_ne] using Submodule.smul_mem _ (((m₁ : ℝ) + 1)⁻¹ - ((m₂ : ℝ) + 1)⁻¹)⁻¹ hdiff
  have hx₀_span : x₀ ∈ Submodule.span ℝ (σ : Set V) := by
    simpa using Submodule.sub_mem _ hx₁ (Submodule.smul_mem _ ((m₁ : ℝ) + 1)⁻¹ hy_span)
  have hspan_eq : Submodule.span ℝ (σ : Set V) = Submodule.span ℝ (Set.range v) := by
    rw [Subtype.range_coe, ← hsσ]; exact le_antisymm
      (Submodule.span_le.2 (PointedCone.hull_le_span ℝ s))
      (Submodule.span_mono PointedCone.subset_hull)
  obtain ⟨c₀, hc₀⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 (hspan_eq ▸ hx₀_span)
  obtain ⟨d, hd⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 (hspan_eq ▸ hy_span)
  refine ⟨?_, hy_span⟩; rw [← hhull, PointedCone.mem_hull_image_iff_linearCombination]
  refine ⟨c₀, (Finsupp.mem_supported ℝ c₀).2 (Set.subset_univ _), fun j ↦ ?_, ?_⟩
  · by_contra hneg; push Not at hneg
    obtain ⟨M, hM⟩ := exists_nat_gt (|d j| / (-c₀ j)); obtain ⟨m, hmS, hmM⟩ := hS.exists_gt M
    obtain ⟨e, -, he0, he⟩ := PointedCone.mem_hull_image_iff_linearCombination.1
      (hhull.symm ▸ hmem m hmS)
    have he_eq : e = c₀ + ((m : ℝ) + 1)⁻¹ • d := hv.finsuppLinearCombination_injective <| by
      rw [he, map_add, map_smul, Finsupp.linearCombination_apply, hc₀,
        Finsupp.linearCombination_apply, hd]
    have hnonneg : 0 ≤ c₀ j + ((m : ℝ) + 1)⁻¹ * d j := by simpa [he_eq] using he0 j
    have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hMm : (M : ℝ) < (m : ℝ) + 1 := by exact_mod_cast Nat.lt_succ_of_lt hmM
    have hlt_prod : |d j| < ((m : ℝ) + 1) * (-c₀ j) :=
      (div_lt_iff₀ (neg_pos.2 hneg)).1 (hM.trans hMm)
    have hprod := mul_le_mul_of_nonneg_left (le_abs_self (d j)) (inv_nonneg.2 hm_pos.le)
    have hstrict : ((m : ℝ) + 1)⁻¹ * |d j| < -c₀ j := (inv_mul_lt_iff₀ hm_pos).2 hlt_prod
    linarith
  · rw [Finsupp.linearCombination_apply, hc₀]

/-- Every cone `τ` of a complete simplicial fan `Φ` is contained in a full-dimensional cone `σ`. -/
theorem exists_fullDim_cone_ge {Φ : Fan i} (hcomp : Φ.IsComplete) (hsim : Φ.IsSimplicial)
    (τ : Φ.cones) : ∃ σ : Φ.cones, τ ≤ σ ∧ (Φ.coneRayFinset σ).card = Module.finrank ℝ V := by
  classical
  let _ : Fintype Φ.cones := Fintype.ofFinite Φ.cones
  obtain ⟨σ, hτσ, hmax⟩ := (Finset.univ.filter fun c : Φ.cones ↦ τ ≤ c).exists_maximal
    ⟨τ, Finset.mem_filter.2 ⟨Finset.mem_univ τ, le_rfl⟩⟩
  rw [Finset.mem_filter] at hτσ; refine ⟨σ, hτσ.2, ?_⟩
  have hspan_top : Submodule.span ℝ (σ.1 : Set V) = ⊤ := by
    by_contra hne_top
    obtain ⟨y, hy⟩ : ∃ y : V, y ∉ Submodule.span ℝ (σ.1 : Set V) := by
      by_contra hall; push Not at hall; exact hne_top (eq_top_iff.2 fun y _ ↦ hall y)
    let x₀ : V := ∑ ρ ∈ Φ.coneRayFinset σ, i (Φ.rayGenerator ρ)
    have hx₀_σ : x₀ ∈ σ.1 := Submodule.sum_mem _ fun ρ hρ ↦
      Φ.rayGenerator_mem_of_le ((Φ.mem_coneRayFinset σ ρ).1 hρ)
    have hex : ∀ m : ℕ, ∃ c : Φ.cones, x₀ + ((m : ℝ) + 1)⁻¹ • y ∈ c.1 := fun m ↦
      let ⟨c, hc, hmem⟩ := Φ.isComplete_iff.1 hcomp (x₀ + ((m : ℝ) + 1)⁻¹ • y); ⟨⟨c, hc⟩, hmem⟩
    choose f hf using hex; obtain ⟨σ', hσ'_inf⟩ := Finite.exists_infinite_fiber f
    have hσ'_sim : IsSimplicialCone i σ'.1 := (Φ.isSimplicial_iff.1 hsim) σ'.1 σ'.2
    obtain ⟨hx₀_σ', hy_σ'⟩ := mem_hull_of_forall_inv_add_smul_mem hσ'_sim.isSimplicial
      (Set.infinite_coe_iff.1 hσ'_inf) fun m hm ↦ (show f m = σ' from hm) ▸ hf m
    have hx₀_inf : (∑ ρ : Φ.coneRayFinset σ, i (Φ.rayGenerator ρ.1)) ∈ σ.1 ⊓ σ'.1 := by
      rw [Finset.sum_coe_sort (Φ.coneRayFinset σ) (fun ρ ↦ i (Φ.rayGenerator ρ))]
      exact ⟨hx₀_σ, hx₀_σ'⟩
    have hsub : Φ.coneRayFinset σ ⊆ Φ.coneRayFinset σ' := fun ρ hρ ↦ by
      have hmem_inf := (Φ.inf_isFaceOf_left σ.2 σ'.2).mem_of_sum_mem
        (fun r : Φ.coneRayFinset σ ↦ Φ.rayGenerator_mem_of_le ((Φ.mem_coneRayFinset σ r.1).1 r.2))
        hx₀_inf ⟨ρ, hρ⟩
      rw [Φ.mem_coneRayFinset]; change ρ.toCone.1 ≤ σ'.1; rw [Φ.toCone_eq_hull_rayGenerator ρ]
      exact Submodule.span_le.2 (Set.singleton_subset_iff.2 hmem_inf.2)
    have hle : σ ≤ σ' := (Φ.coneRayFinset_subset_iff).1 hsub
    exact hy (le_antisymm hle
      (hmax (Finset.mem_filter.2 ⟨Finset.mem_univ σ', hτσ.2.trans hle⟩) hle) ▸ hy_σ')
  have _ : FiniteDimensional ℝ V := Φ.lattice.finiteDimensional
  have hσ_sim : IsSimplicialCone i σ.1 := (Φ.isSimplicial_iff.1 hsim) σ.1 σ.2
  let eRay : Φ.coneRayFinset σ ≃ ToricRay σ.1 :=
    (Equiv.subtypeEquivRight fun ρ ↦ Φ.mem_coneRayFinset σ ρ).trans (Φ.rayEquiv σ)
  rw [show (Φ.coneRayFinset σ).card = Nat.card (ToricRay σ.1) by
    rw [← Nat.card_congr eRay, Nat.card_eq_fintype_card, Fintype.card_coe],
    ← hσ_sim.finrank_span, hspan_top]
  exact Submodule.topEquiv.finrank_eq

/-- **Batyrev–Cox Quasi-Smooth Suborbifold Criterion**: on a complete simplicial fan `Φ`, `f ∈ S_α`
is quasi-smooth iff every full-dimensional cone slice `u ↦ f(extendByOne σ u)` is nonsingular. -/
theorem isQuasiSmoothHypersurface_iff_forall_fullDim_slice {Φ : Fan i}
    (hcomp : Φ.IsComplete) (hsim : Φ.IsSimplicial) {α : Φ.ToricClassGroup} {f : Φ.CoxRing ℂ}
    (hhom : f ∈ Φ.coxHomogeneousSubmodule ℂ α) :
    IsQuasiSmoothHypersurface Φ f ↔
      ∀ σ : Φ.cones, (Φ.coneRayFinset σ).card = Module.finrank ℝ V →
        {u : Φ.coneRayFinset σ → ℂ | MvPolynomial.eval (Φ.extendByOne σ u) f = 0 ∧
          ∀ ρ : Φ.coneRayFinset σ,
            MvPolynomial.eval (Φ.extendByOne σ u) (MvPolynomial.pderiv ρ.1 f) = 0} = ∅ := by
  refine ⟨fun hf σ hdim ↦ hf.slice_singularLocus_eq_empty hsim hhom hdim, fun hslice ↦ ?_⟩
  rw [isQuasiSmoothHypersurface_iff_forall_coxChartOpen]; intro τ
  obtain ⟨σ, hτσ, hdim⟩ := exists_fullDim_cone_ge hcomp hsim τ
  have hσ : σ.1.IsSimplicial := ((Φ.isSimplicial_iff.1 hsim) σ.1 σ.2).isSimplicial
  have hemp := (Φ.coxChartSingularLocus_eq_empty_iff_slice hσ hdim hhom).2 (hslice σ hdim)
  refine Set.eq_empty_of_subset_empty fun z hz ↦ hemp ▸ ⟨?_, hz.2⟩
  have hzτ := (Φ.mem_coxChartOpen_iff_forall_ne_zero τ).1 hz.1
  exact (Φ.mem_coxChartOpen_iff_forall_ne_zero σ).2 fun ρ hρ ↦ hzτ ρ fun h ↦ hρ (h.trans hτσ)

/-- Partial differentiation along `ρ : Φ.Ray` shifts Cox degree by `-Φ.coxRayWeight ρ`. -/
theorem pderiv_mem_coxHomogeneousSubmodule {R : Type*} [CommSemiring R] {Φ : Fan i}
    {α : Φ.ToricClassGroup} {f : MvPolynomial Φ.Ray R}
    (hf : f ∈ Φ.coxHomogeneousSubmodule R α) (ρ : Φ.Ray) :
    MvPolynomial.pderiv ρ f ∈ Φ.coxHomogeneousSubmodule R (α - Φ.coxRayWeight ρ) := by
  rw [Φ.mem_coxHomogeneousSubmodule_iff] at hf ⊢; intro b hb
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hb
  have hdeg := hf (b + Finsupp.single ρ 1)
    (MvPolynomial.mem_support_iff.2 fun h0 ↦ hb (by simp [h0]))
  rw [map_add, Φ.coxDegreeHom_single, one_smul, ← Φ.coxRayWeight_apply] at hdeg
  exact eq_sub_of_add_eq hdeg

/-- A degree-`δ` quasi-homogeneous vector field maps `S_α` into `S_{δ + α}`. -/
theorem QuasiHomogeneousVectorField.toDerivation_mem_coxHomogeneousSubmodule {Φ : Fan i}
    {δ α : Φ.ToricClassGroup} (X : QuasiHomogeneousVectorField Φ δ) {f : Φ.CoxRing ℂ}
    (hf : f ∈ Φ.coxHomogeneousSubmodule ℂ α) :
    X.toDerivation f ∈ Φ.coxHomogeneousSubmodule ℂ (δ + α) := by
  let _ := Fintype.ofFinite Φ.Ray; rw [X.toDerivation_apply]
  exact Submodule.sum_mem _ fun ρ _ ↦ (by abel : (δ + Φ.coxRayWeight ρ) +
    (α - Φ.coxRayWeight ρ) = δ + α) ▸
    SetLike.mul_mem_graded (X.homogeneous ρ) (pderiv_mem_coxHomogeneousSubmodule hf ρ)

private theorem decompose_mul_coxHomogeneous_right {Φ : Fan i} [DecidableEq Φ.ToricClassGroup]
    {α : Φ.ToricClassGroup} {f : Φ.CoxRing ℂ} (hf : f ∈ Φ.coxHomogeneousSubmodule ℂ α)
    (b : Φ.CoxRing ℂ) (μ : Φ.ToricClassGroup) :
    (DirectSum.decompose (Φ.coxHomogeneousSubmodule ℂ) (b * f) μ : Φ.CoxRing ℂ) =
      (DirectSum.decompose (Φ.coxHomogeneousSubmodule ℂ) b (μ - α) : Φ.CoxRing ℂ) * f := by
  let 𝒜 := Φ.coxHomogeneousSubmodule ℂ
  induction b using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | @homogeneous β u =>
    rcases u with ⟨u, hu⟩; have huf : u * f ∈ 𝒜 (β + α) := SetLike.mul_mem_graded hu hf
    by_cases h : β = μ - α
    · rw [DirectSum.decompose_of_mem_same 𝒜 ((by rw [h, sub_add_cancel] : β + α = μ) ▸ huf),
        DirectSum.decompose_of_mem_same 𝒜 (h ▸ hu)]
    · rw [DirectSum.decompose_of_mem_ne 𝒜 huf (fun heq ↦ h (eq_sub_of_add_eq heq)),
        DirectSum.decompose_of_mem_ne 𝒜 hu h, zero_mul]
  | add _ _ ih₁ ih₂ =>
    simp only [add_mul, DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add, ih₁, ih₂]

/-- If `f ∈ S_α` is invariant under `X : QuasiHomogeneousVectorField Φ δ`, then `X(f) = g · f` for
some homogeneous `g ∈ S_δ`. -/
theorem IsFoliationInvariantHypersurface.exists_homogeneous_cofactor {Φ : Fan i}
    {δ α : Φ.ToricClassGroup} {X : QuasiHomogeneousVectorField Φ δ} {f : Φ.CoxRing ℂ}
    (hf : f ∈ Φ.coxHomogeneousSubmodule ℂ α) (hinv : IsFoliationInvariantHypersurface Φ X f) :
    ∃ g ∈ Φ.coxHomogeneousSubmodule ℂ δ, X.toDerivation f = g * f := by
  classical
  obtain ⟨g₀, hg₀⟩ := (isFoliationInvariantHypersurface_def Φ X f).1 hinv
  let 𝒜 := Φ.coxHomogeneousSubmodule ℂ
  refine ⟨(DirectSum.decompose 𝒜 g₀ δ : Φ.CoxRing ℂ), (DirectSum.decompose 𝒜 g₀ δ).2, ?_⟩
  rw [(DirectSum.decompose_of_mem_same 𝒜 (X.toDerivation_mem_coxHomogeneousSubmodule hf)).symm,
    hg₀, decompose_mul_coxHomogeneous_right hf g₀ (δ + α), add_sub_cancel_right]

/-- The Hamiltonian Koszul derivation `(∂f/∂z_{ρ₁}) ∂/∂z_{ρ₂} - (∂f/∂z_{ρ₂}) ∂/∂z_{ρ₁}`. -/
noncomputable def koszulHamiltonianDerivation {Φ : Fan i} (f : Φ.CoxRing ℂ) (ρ₁ ρ₂ : Φ.Ray) :
    Derivation ℂ (Φ.CoxRing ℂ) (Φ.CoxRing ℂ) :=
  MvPolynomial.pderiv ρ₁ f • MvPolynomial.pderiv ρ₂ -
    MvPolynomial.pderiv ρ₂ f • MvPolynomial.pderiv ρ₁

/-- Definitional unfolding of `koszulHamiltonianDerivation`. -/
theorem koszulHamiltonianDerivation_def {Φ : Fan i} (f : Φ.CoxRing ℂ) (ρ₁ ρ₂ : Φ.Ray) :
    koszulHamiltonianDerivation f ρ₁ ρ₂ = MvPolynomial.pderiv ρ₁ f • MvPolynomial.pderiv ρ₂ -
      MvPolynomial.pderiv ρ₂ f • MvPolynomial.pderiv ρ₁ := (rfl)

/-- Pointwise action of `koszulHamiltonianDerivation f ρ₁ ρ₂` on a polynomial `h`. -/
@[simp, grind =] theorem koszulHamiltonianDerivation_apply {Φ : Fan i} (f : Φ.CoxRing ℂ)
    (ρ₁ ρ₂ : Φ.Ray) (h : Φ.CoxRing ℂ) :
    koszulHamiltonianDerivation f ρ₁ ρ₂ h = MvPolynomial.pderiv ρ₁ f * MvPolynomial.pderiv ρ₂ h -
      MvPolynomial.pderiv ρ₂ f * MvPolynomial.pderiv ρ₁ h := by
  simp [koszulHamiltonianDerivation_def]

/-- Every Hamiltonian Koszul derivation `koszulHamiltonianDerivation f ρ₁ ρ₂` annihilates `f`. -/
theorem koszulHamiltonianDerivation_self_apply {Φ : Fan i} (f : Φ.CoxRing ℂ) (ρ₁ ρ₂ : Φ.Ray) :
    koszulHamiltonianDerivation f ρ₁ ρ₂ f = 0 := by
  rw [koszulHamiltonianDerivation_apply, mul_comm, sub_self]

/-- Action of `koszulHamiltonianDerivation f ρ₁ ρ₂` on `MvPolynomial.X r`. -/
theorem koszulHamiltonianDerivation_X {Φ : Fan i} [DecidableEq Φ.Ray] (f : Φ.CoxRing ℂ)
    (ρ₁ ρ₂ r : Φ.Ray) :
    koszulHamiltonianDerivation f ρ₁ ρ₂ (MvPolynomial.X r) =
      (if r = ρ₂ then MvPolynomial.pderiv ρ₁ f else 0) -
        (if r = ρ₁ then MvPolynomial.pderiv ρ₂ f else 0) := by
  rw [koszulHamiltonianDerivation_apply, MvPolynomial.pderiv_X, MvPolynomial.pderiv_X,
    Pi.single_apply, Pi.single_apply]; split_ifs <;> simp

/-- A homogeneous multiple `P • koszulHamiltonianDerivation f ρ₁ ρ₂` with
`P ∈ S_{δ + [D_{ρ₁}] + [D_{ρ₂}] - α}` defines a degree-`δ` quasi-homogeneous vector field. -/
noncomputable def koszulHamiltonianVectorField {Φ : Fan i} {α δ : Φ.ToricClassGroup}
    {f P : Φ.CoxRing ℂ} (ρ₁ ρ₂ : Φ.Ray) (hf : f ∈ Φ.coxHomogeneousSubmodule ℂ α)
    (hP : P ∈ Φ.coxHomogeneousSubmodule ℂ (δ + Φ.coxRayWeight ρ₁ + Φ.coxRayWeight ρ₂ - α)) :
    QuasiHomogeneousVectorField Φ δ where
  coeff r := P * (MvPolynomial.pderiv ρ₁ f * MvPolynomial.pderiv ρ₂ (MvPolynomial.X r) -
    MvPolynomial.pderiv ρ₂ f * MvPolynomial.pderiv ρ₁ (MvPolynomial.X r))
  homogeneous r := by
    classical
    rw [← koszulHamiltonianDerivation_apply, koszulHamiltonianDerivation_X, mul_sub]
    refine Submodule.sub_mem _ ?_ ?_
    · split_ifs with h2; swap; · simp
      subst h2; exact (by abel : (δ + Φ.coxRayWeight ρ₁ + Φ.coxRayWeight r - α) +
        (α - Φ.coxRayWeight ρ₁) = δ + Φ.coxRayWeight r) ▸
        SetLike.mul_mem_graded hP (pderiv_mem_coxHomogeneousSubmodule hf ρ₁)
    · split_ifs with h1; swap; · simp
      subst h1; exact (by abel : (δ + Φ.coxRayWeight r + Φ.coxRayWeight ρ₂ - α) +
        (α - Φ.coxRayWeight ρ₂) = δ + Φ.coxRayWeight r) ▸
        SetLike.mul_mem_graded hP (pderiv_mem_coxHomogeneousSubmodule hf ρ₂)

/-- Underlying derivation of `koszulHamiltonianVectorField`. -/
@[simp, grind =] theorem toDerivation_koszulHamiltonianVectorField {Φ : Fan i}
    {α δ : Φ.ToricClassGroup} {f P : Φ.CoxRing ℂ} (ρ₁ ρ₂ : Φ.Ray)
    (hf : f ∈ Φ.coxHomogeneousSubmodule ℂ α)
    (hP : P ∈ Φ.coxHomogeneousSubmodule ℂ (δ + Φ.coxRayWeight ρ₁ + Φ.coxRayWeight ρ₂ - α)) :
    (koszulHamiltonianVectorField ρ₁ ρ₂ hf hP).toDerivation =
      P • koszulHamiltonianDerivation f ρ₁ ρ₂ := by
  apply MvPolynomial.derivation_ext; intro r; simp [koszulHamiltonianVectorField]

end SuborbifoldSliceAndGradedDerivations

/-! ### 2. Normal Form 1, Remark on Nonzero Syzygy Coefficients, and Poincaré Problem 1 -/

section PoincareProblemOne

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

private theorem derivation_sum_apply {ι R A M : Type*} [CommSemiring R] [CommSemiring A]
    [AddCommMonoid M] [Algebra R A] [Module A M] [Module R M]
    (s : Finset ι) (D : ι → Derivation R A M) (x : A) : (∑ j ∈ s, D j) x = ∑ j ∈ s, D j x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ hnot ih => simp [Finset.sum_insert hnot, ih]

private theorem sum_koszulHamiltonianDerivation_X_mem {Φ : Fan i} {k : ℕ} (ι : Fin k ↪ Φ.Ray)
    (f : Φ.CoxRing ℂ) (P : Fin k → Fin k → Φ.CoxRing ℂ) (l : Fin k) :
    ((∑ j₁ : Fin k, ∑ j₂ ∈ Finset.univ.filter (j₁ < ·),
        P j₁ j₂ • koszulHamiltonianDerivation f (ι j₁) (ι j₂)) (MvPolynomial.X (ι l))) =
      (∑ j₁ ∈ Finset.univ.filter (· < l), P j₁ l * MvPolynomial.pderiv (ι j₁) f) -
        (∑ j₂ ∈ Finset.univ.filter (l < ·), P l j₂ * MvPolynomial.pderiv (ι j₂) f) := by
  classical
  simp only [derivation_sum_apply, smul_apply, smul_eq_mul, koszulHamiltonianDerivation_X,
    mul_sub, Finset.sum_sub_distrib, ι.injective.eq_iff, mul_ite, mul_zero]; congr 1
  · trans ∑ j₁ : Fin k, if j₁ < l then P j₁ l * MvPolynomial.pderiv (ι j₁) f else 0
    · exact Finset.sum_congr rfl fun j₁ _ ↦ by rw [Finset.sum_ite_eq]; simp [Finset.mem_filter]
    · rw [Finset.sum_filter]
  · trans ∑ j₁ : Fin k,
      if l = j₁ then ∑ j₂ ∈ Finset.univ.filter (j₁ < ·), P j₁ j₂ * MvPolynomial.pderiv (ι j₂) f
      else 0
    · exact Finset.sum_congr rfl fun j₁ _ ↦ by split_ifs <;> simp
    · simp

private theorem sum_koszulHamiltonianDerivation_X_notMem {Φ : Fan i} {k : ℕ} (ι : Fin k ↪ Φ.Ray)
    (f : Φ.CoxRing ℂ) (P : Fin k → Fin k → Φ.CoxRing ℂ) {r : Φ.Ray} (hr : r ∉ Set.range ι) :
    ((∑ j₁ : Fin k, ∑ j₂ ∈ Finset.univ.filter (j₁ < ·),
        P j₁ j₂ • koszulHamiltonianDerivation f (ι j₁) (ι j₂)) (MvPolynomial.X r)) = 0 := by
  classical
  have hne : ∀ j : Fin k, r ≠ ι j := fun j hj ↦ hr ⟨j, hj.symm⟩
  simp only [derivation_sum_apply, smul_apply, smul_eq_mul, koszulHamiltonianDerivation_X, hne,
    ↓reduceIte, sub_self, mul_zero, Finset.sum_const_zero]

private theorem sum_comp_eq_sum_of_supp {R α : Type*} [AddCommMonoid R] [Fintype α] {k : ℕ}
    (ι : Fin k ↪ α) (F : α → R) (hF : ∀ r ∉ Set.range ι, F r = 0) :
    (∑ j : Fin k, F (ι j)) = ∑ r : α, F r := by
  classical
  rw [← Finset.sum_image (f := F) fun _ _ _ _ h ↦ ι.injective h]
  exact Finset.sum_subset (Finset.subset_univ _) fun r _ hr ↦
    hF r fun ⟨j, hj⟩ ↦ hr (Finset.mem_image.2 ⟨j, Finset.mem_univ _, hj⟩)

private theorem normal_form_of_exactAt_one {Φ : Fan i} {k : ℕ} (ι : Fin k ↪ Φ.Ray)
    {α δ : Φ.ToricClassGroup} {f : Φ.CoxRing ℂ} (hhom : f ∈ Φ.coxHomogeneousSubmodule ℂ α)
    {X₁ : QuasiHomogeneousVectorField Φ δ} (hsupp : ∀ r ∉ Set.range ι, X₁.coeff r = 0)
    (hinv : IsFoliationInvariantHypersurface Φ X₁ f) {a : Φ.Ray → ℂ} (ha : Φ.IsRayRelation ℂ a)
    (ha_supp : ∀ r ∉ Set.range ι, a r = 0) (hw : Φ.eulerWeight a ha α ≠ 0)
    (hex : (TauCeti.koszulComplex (Fintype.linearCombination (Φ.CoxRing ℂ)
      (fun j : Fin k ↦ MvPolynomial.pderiv (ι j) f))).ExactAt 1) :
    ∃ (g : Φ.CoxRing ℂ) (P : Fin k → Fin k → Φ.CoxRing ℂ),
      g ∈ Φ.coxHomogeneousSubmodule ℂ δ ∧ X₁.toDerivation f = g * f ∧
      (∀ j₁ j₂ : Fin k, P j₁ j₂ ∈ Φ.coxHomogeneousSubmodule ℂ
        (δ + Φ.coxRayWeight (ι j₁) + Φ.coxRayWeight (ι j₂) - α)) ∧
      X₁.toDerivation = (∑ j₁ : Fin k, ∑ j₂ ∈ Finset.univ.filter (j₁ < ·),
          P j₁ j₂ • koszulHamiltonianDerivation f (ι j₁) (ι j₂)) +
        ((Φ.eulerWeight a ha α)⁻¹ • g) • Φ.radialDerivation a ∧
      ∀ l : Fin k, X₁.coeff (ι l) =
        (∑ j₁ ∈ Finset.univ.filter (· < l), P j₁ l * MvPolynomial.pderiv (ι j₁) f) -
        (∑ j₂ ∈ Finset.univ.filter (l < ·), P l j₂ * MvPolynomial.pderiv (ι j₂) f) +
        ((Φ.eulerWeight a ha α)⁻¹ • g) * (a (ι l) • MvPolynomial.X (ι l)) := by
  classical
  let _ := Fintype.ofFinite Φ.Ray
  obtain ⟨g, hg_hom, hg_eq⟩ := hinv.exists_homogeneous_cofactor hhom
  let x : Fin k → Φ.CoxRing ℂ := fun j ↦ MvPolynomial.pderiv (ι j) f
  let c : Fin k → Φ.CoxRing ℂ := fun j ↦
    X₁.coeff (ι j) - ((Φ.eulerWeight a ha α)⁻¹ • g) * (a (ι j) • MvPolynomial.X (ι j))
  have hx_hom : ∀ j, x j ∈ Φ.coxHomogeneousSubmodule ℂ (α - Φ.coxRayWeight (ι j)) :=
    fun j ↦ pderiv_mem_coxHomogeneousSubmodule hhom (ι j)
  have hc_hom : ∀ j, c j ∈ Φ.coxHomogeneousSubmodule ℂ ((δ + α) - (α - Φ.coxRayWeight (ι j))) :=
    fun j ↦ by
      rw [show (δ + α) - (α - Φ.coxRayWeight (ι j)) = δ + Φ.coxRayWeight (ι j) by abel]
      refine Submodule.sub_mem _ (X₁.homogeneous (ι j))
        (SetLike.mul_mem_graded (Submodule.smul_mem _ _ hg_hom) ?_)
      rw [Φ.coxRayWeight_apply]; exact Submodule.smul_mem _ _ (Φ.X_mem_coxHomogeneousSubmodule ℂ _)
  have hsum_X₁ : (∑ j : Fin k, X₁.coeff (ι j) * x j) = g * f := by
    rw [← hg_eq, X₁.toDerivation_apply]
    exact sum_comp_eq_sum_of_supp ι (fun r ↦ X₁.coeff r * MvPolynomial.pderiv r f)
      fun r hr ↦ by rw [hsupp r hr, zero_mul]
  have hsum_a : (∑ j : Fin k, (a (ι j) • MvPolynomial.X (ι j)) * x j) =
      Φ.eulerWeight a ha α • f := by
    rw [← Φ.radialDerivation_eq_eulerWeight_smul a ha hhom, Φ.radialDerivation_eq_sum_pderiv]
    exact sum_comp_eq_sum_of_supp ι (fun r ↦ (a r • MvPolynomial.X r) * MvPolynomial.pderiv r f)
      fun r hr ↦ by rw [ha_supp r hr, zero_smul, zero_mul]
  have hsum_c : ∑ j : Fin k, c j * x j = 0 := by
    simp only [c, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, hsum_X₁, hsum_a]
    rw [Algebra.mul_smul_comm, smul_mul_assoc, smul_smul, mul_inv_cancel₀ hw, one_smul, sub_self]
  obtain ⟨P, hP_hom, -, hcoord⟩ :=
    RingTheory.Sequence.exists_homogeneous_koszulFirstSyzygy_of_exactAt_one
      (Φ.coxHomogeneousSubmodule ℂ) hex hx_hom hc_hom hsum_c
  have hP_deg : ∀ j₁ j₂, P j₁ j₂ ∈ Φ.coxHomogeneousSubmodule ℂ
      (δ + Φ.coxRayWeight (ι j₁) + Φ.coxRayWeight (ι j₂) - α) := fun j₁ j₂ ↦
    (by abel : (δ + α) - (α - Φ.coxRayWeight (ι j₁)) - (α - Φ.coxRayWeight (ι j₂)) =
      δ + Φ.coxRayWeight (ι j₁) + Φ.coxRayWeight (ι j₂) - α) ▸ hP_hom j₁ j₂
  have hcoeff : ∀ l : Fin k, X₁.coeff (ι l) =
      (∑ j₁ ∈ Finset.univ.filter (· < l), P j₁ l * MvPolynomial.pderiv (ι j₁) f) -
        (∑ j₂ ∈ Finset.univ.filter (l < ·), P l j₂ * MvPolynomial.pderiv (ι j₂) f) +
        ((Φ.eulerWeight a ha α)⁻¹ • g) * (a (ι l) • MvPolynomial.X (ι l)) :=
    fun l ↦ eq_add_of_sub_eq (hcoord l)
  refine ⟨g, P, hg_hom, hg_eq, hP_deg, MvPolynomial.derivation_ext fun r ↦ ?_, hcoeff⟩
  rw [QuasiHomogeneousVectorField.toDerivation_X, add_apply, smul_apply,
    Φ.radialDerivation_X, smul_eq_mul]
  by_cases hr : r ∈ Set.range ι
  · obtain ⟨l, rfl⟩ := hr; rw [sum_koszulHamiltonianDerivation_X_mem, hcoeff l]
  · rw [hsupp r hr, sum_koszulHamiltonianDerivation_X_notMem ι f P hr, ha_supp r hr,
      zero_smul, mul_zero, zero_add]

private theorem exists_nonzero_koszulCoeff_of_exactAt_one {Φ : Fan i} {k : ℕ} (ι : Fin k ↪ Φ.Ray)
    {α δ : Φ.ToricClassGroup} {f : Φ.CoxRing ℂ} (hhom : f ∈ Φ.coxHomogeneousSubmodule ℂ α)
    {X₁ : QuasiHomogeneousVectorField Φ δ} (hsupp : ∀ r ∉ Set.range ι, X₁.coeff r = 0)
    (hinv : IsFoliationInvariantHypersurface Φ X₁ f) (hX : X₁.toDerivation ∉ Φ.radialModule ℂ)
    {a : Φ.Ray → ℂ} (ha : Φ.IsRayRelation ℂ a) (ha_supp : ∀ r ∉ Set.range ι, a r = 0)
    (hw : Φ.eulerWeight a ha α ≠ 0)
    (hex : (TauCeti.koszulComplex (Fintype.linearCombination (Φ.CoxRing ℂ)
      (fun j : Fin k ↦ MvPolynomial.pderiv (ι j) f))).ExactAt 1) :
    ∃ (j₁ j₂ : Fin k) (P : Φ.CoxRing ℂ), j₁ < j₂ ∧
      P ∈ Φ.coxHomogeneousSubmodule ℂ
        (δ + Φ.coxRayWeight (ι j₁) + Φ.coxRayWeight (ι j₂) - α) ∧ P ≠ 0 := by
  obtain ⟨g, P, -, -, hP_hom, hX_eq, -⟩ :=
    normal_form_of_exactAt_one ι hhom hsupp hinv ha ha_supp hw hex
  by_contra hall; push Not at hall
  have hsum0 : (∑ j₁ : Fin k, ∑ j₂ ∈ Finset.univ.filter (j₁ < ·),
      P j₁ j₂ • koszulHamiltonianDerivation f (ι j₁) (ι j₂)) = 0 :=
    Finset.sum_eq_zero fun j₁ _ ↦ Finset.sum_eq_zero fun j₂ hj₂ ↦ by
      rw [hall j₁ j₂ (P j₁ j₂) (Finset.mem_filter.1 hj₂).2 (hP_hom j₁ j₂), zero_smul]
  rw [hsum0, zero_add] at hX_eq
  exact hX (hX_eq ▸
    Submodule.smul_mem (Φ.radialModule ℂ) _ (Φ.radialDerivation_mem_radialModule ha))

private theorem degree_le_add_sup_of_exactAt_one {Φ : Fan i} {k : ℕ} (ι : Fin k ↪ Φ.Ray)
    (hpairs : (Finset.univ.filter fun p : Fin k × Fin k ↦ p.1 < p.2).Nonempty)
    {α δ : Φ.ToricClassGroup} {f : Φ.CoxRing ℂ} (hhom : f ∈ Φ.coxHomogeneousSubmodule ℂ α)
    {X₁ : QuasiHomogeneousVectorField Φ δ} (hsupp : ∀ r ∉ Set.range ι, X₁.coeff r = 0)
    (hinv : IsFoliationInvariantHypersurface Φ X₁ f) (hX : X₁.toDerivation ∉ Φ.radialModule ℂ)
    {a : Φ.Ray → ℂ} (ha : Φ.IsRayRelation ℂ a) (ha_supp : ∀ r ∉ Set.range ι, a r = 0)
    (hw : Φ.eulerWeight a ha α ≠ 0)
    (hex : (TauCeti.koszulComplex (Fintype.linearCombination (Φ.CoxRing ℂ)
      (fun j : Fin k ↦ MvPolynomial.pderiv (ι j) f))).ExactAt 1)
    {degCoord : Φ.ToricClassGroup →+ ℤ}
    (hpos : ∀ β (P : Φ.CoxRing ℂ), P ∈ Φ.coxHomogeneousSubmodule ℂ β → P ≠ 0 → 0 ≤ degCoord β) :
    degCoord α ≤ degCoord δ + (Finset.univ.filter fun p : Fin k × Fin k ↦ p.1 < p.2).sup' hpairs
      fun p ↦ degCoord (Φ.coxRayWeight (ι p.1)) + degCoord (Φ.coxRayWeight (ι p.2)) := by
  obtain ⟨j₁, j₂, P, hlt, hP_hom, hP0⟩ :=
    exists_nonzero_koszulCoeff_of_exactAt_one ι hhom hsupp hinv hX ha ha_supp hw hex
  have h0 := hpos _ P hP_hom hP0; rw [map_sub, map_add, map_add] at h0
  have hsup := Finset.le_sup' (s := Finset.univ.filter fun p : Fin k × Fin k ↦ p.1 < p.2)
    (f := fun p ↦ degCoord (Φ.coxRayWeight (ι p.1)) + degCoord (Φ.coxRayWeight (ι p.2)))
    (Finset.mem_filter.2 ⟨Finset.mem_univ (j₁, j₂), hlt⟩)
  dsimp only at hsup; omega

private theorem exactAt_one_pderiv_of_eulerWeight_ne_zero {Φ : Fan i} {m : ℕ} (ρ : Fin m ≃ Φ.Ray)
    {α : Φ.ToricClassGroup} {f : Φ.CoxRing ℂ} (hhom : f ∈ Φ.coxHomogeneousSubmodule ℂ α)
    (hf : IsStronglyQuasiSmoothHypersurface Φ f) {a : Φ.Ray → ℂ} (ha : Φ.IsRayRelation ℂ a)
    (hw : Φ.eulerWeight a ha α ≠ 0) :
    (TauCeti.koszulComplex (Fintype.linearCombination (Φ.CoxRing ℂ)
      (fun j : Fin m ↦ MvPolynomial.pderiv (ρ j) f))).ExactAt 1 := by
  have _ : TauCeti.Ring.IsCohenMacaulay (Φ.CoxRing ℂ) := MvPolynomial.isCohenMacaulay_of_field ℂ _
  let x : Fin m → Φ.CoxRing ℂ := fun j ↦ MvPolynomial.pderiv (ρ j) f
  have hV : MvPolynomial.zeroLocus ℂ (Ideal.span (Set.range x)) ⊆ {0} :=
    (MvPolynomial.zeroLocus_span_range_subset_zero_iff x).2 fun z hz ↦
      hf.eq_zero_of_forall_pderiv_eq_zero_of_eulerWeight_ne_zero hhom ha hw fun r ↦ by
        simpa [x] using hz (ρ.symm r)
  have hht : Ideal.ofList (List.ofFn x) = ⊤ ∨ (m : ℕ∞) ≤ (Ideal.ofList (List.ofFn x)).height := by
    rw [Ideal.ofList_ofFn]
    exact (MvPolynomial.eq_top_or_height_eq_natCard_of_zeroLocus_subset_singleton hV).imp id
      fun h ↦ le_of_eq (by rw [h, ← Nat.card_congr ρ, Nat.card_fin])
  exact TauCeti.Ring.IsCohenMacaulay.exactAt_koszulComplex_of_eq_top_or_le_height hht 0

/-- **Normal Form 1 (nonzero Euler weight)**: if `{f = 0}` is strongly quasi-smooth and invariant
under `X`, and `Φ.eulerWeight a ha α ≠ 0`, `X` decomposes into Koszul Hamiltonians plus `R_a`. -/
theorem normal_form_one_of_eulerWeight_ne_zero {Φ : Fan i} {m : ℕ} (ρ : Fin m ≃ Φ.Ray)
    {α δ : Φ.ToricClassGroup} {f : Φ.CoxRing ℂ} (hhom : f ∈ Φ.coxHomogeneousSubmodule ℂ α)
    (hf : IsStronglyQuasiSmoothHypersurface Φ f) (X : QuasiHomogeneousVectorField Φ δ)
    (hinv : IsFoliationInvariantHypersurface Φ X f) {a : Φ.Ray → ℂ} (ha : Φ.IsRayRelation ℂ a)
    (hw : Φ.eulerWeight a ha α ≠ 0) :
    ∃ (g : Φ.CoxRing ℂ) (P : Fin m → Fin m → Φ.CoxRing ℂ),
      g ∈ Φ.coxHomogeneousSubmodule ℂ δ ∧ X.toDerivation f = g * f ∧
      (∀ j k, P j k ∈ Φ.coxHomogeneousSubmodule ℂ
        (δ + Φ.coxRayWeight (ρ j) + Φ.coxRayWeight (ρ k) - α)) ∧
      X.toDerivation = (∑ j : Fin m, ∑ k ∈ Finset.univ.filter (j < ·),
          P j k • koszulHamiltonianDerivation f (ρ j) (ρ k)) +
        ((Φ.eulerWeight a ha α)⁻¹ • g) • Φ.radialDerivation a ∧
      ∀ l : Fin m, X.coeff (ρ l) =
        (∑ j ∈ Finset.univ.filter (· < l), P j l * MvPolynomial.pderiv (ρ j) f) -
        (∑ k ∈ Finset.univ.filter (l < ·), P l k * MvPolynomial.pderiv (ρ k) f) +
        ((Φ.eulerWeight a ha α)⁻¹ • g) * (a (ρ l) • MvPolynomial.X (ρ l)) :=
  normal_form_of_exactAt_one ρ.toEmbedding hhom
    (fun r hr ↦ (hr ⟨ρ.symm r, ρ.apply_symm_apply r⟩).elim) hinv ha
    (fun r hr ↦ (hr ⟨ρ.symm r, ρ.apply_symm_apply r⟩).elim) hw
    (exactAt_one_pderiv_of_eulerWeight_ne_zero ρ hhom hf ha hw)

/-- An additive degree functional `degCoord : Φ.ToricClassGroup →+ ℤ` is nonnegative on all nonzero
homogeneous Cox polynomials iff it is nonnegative on every ray weight `Φ.coxRayWeight r`. -/
@[simp] theorem forall_coxHomogeneous_degree_nonneg_iff {Φ : Fan i}
    (degCoord : Φ.ToricClassGroup →+ ℤ) :
    (∀ β (P : Φ.CoxRing ℂ), P ∈ Φ.coxHomogeneousSubmodule ℂ β → P ≠ 0 → 0 ≤ degCoord β) ↔
      ∀ r : Φ.Ray, 0 ≤ degCoord (Φ.coxRayWeight r) := by
  refine ⟨fun h r ↦ h (Φ.coxRayWeight r) (MvPolynomial.X r)
      (by rw [Φ.coxRayWeight_apply]; exact Φ.X_mem_coxHomogeneousSubmodule ℂ r)
      (MvPolynomial.X_ne_zero r), fun hray β P hP hP0 ↦ ?_⟩
  obtain ⟨b, hb⟩ := MvPolynomial.support_nonempty.2 hP0
  rw [((Φ.mem_coxHomogeneousSubmodule_iff).1 hP b hb).symm, ← Φ.weight_coxRayWeight_apply,
    Finsupp.weight_apply, Finsupp.sum, map_sum]
  exact Finset.sum_nonneg fun r _ ↦ by rw [map_nsmul]; exact nsmul_nonneg (hray r) (b r)

/-- Every complete fan on a real vector space `V` of positive dimension has at least two rays. -/
theorem two_le_card_ray_of_isComplete {Φ : Fan i} (hcomp : Φ.IsComplete)
    (hdim : 1 ≤ Module.finrank ℝ V) : 2 ≤ Nat.card Φ.Ray := by
  let _ := Fintype.ofFinite Φ.Ray; have _ : Nontrivial V := Module.nontrivial_of_finrank_pos hdim
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have hne_ray : Nonempty Φ.Ray := by
    by_contra hemp; rw [not_nonempty_iff] at hemp
    have hspan := (Φ.hasSpanningRays_def).1 hcomp.hasSpanningRays
    rw [Set.range_eq_empty, Submodule.span_empty] at hspan
    exact hv ((Submodule.mem_bot ℝ).1 (hspan ▸ Submodule.mem_top))
  obtain ⟨ρ₀⟩ := hne_ray; obtain ⟨σ, hσ, hneg⟩ := Φ.isComplete_iff.1 hcomp (-i (Φ.rayGenerator ρ₀))
  have hex_ne : ∃ ρ₁ : Φ.Ray, ρ₁ ≠ ρ₀ := by
    by_contra hall; push Not at hall
    have hsub : ((i ∘ Φ.rayGenerator) '' {r : Φ.Ray | r.toCone ≤ (⟨σ, hσ⟩ : Φ.cones)}) ⊆
        {i (Φ.rayGenerator ρ₀)} := by
      rintro _ ⟨r, -, rfl⟩; dsimp only [Function.comp_apply]; rw [hall r, Set.mem_singleton_iff]
    have hle : σ ≤ ρ₀.toCone.1 := by
      have hcone := Φ.hull_rayGenerator_eq_cone ⟨σ, hσ⟩; change PointedCone.hull ℝ _ = σ at hcone
      rw [← hcone, Φ.toCone_eq_hull_rayGenerator ρ₀]; exact Submodule.span_mono hsub
    exact (Φ.isToricCone ρ₀.toCone.2).salient (i (Φ.rayGenerator ρ₀))
      (Φ.rayGenerator_mem ρ₀) (Φ.map_rayGenerator_ne_zero ρ₀) (hle hneg)
  obtain ⟨ρ₁, hne⟩ := hex_ne
  rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card_iff.2 ⟨ρ₁, ρ₀, hne⟩

/-- When `2 ≤ m`, the finset of strictly ordered pairs in `Fin m × Fin m` is nonempty. -/
theorem orderedPairs_nonempty_of_two_le {m : ℕ} (hm : 2 ≤ m) :
    (Finset.univ.filter fun p : Fin m × Fin m ↦ p.1 < p.2).Nonempty :=
  ⟨(⟨0, by omega⟩, ⟨1, by omega⟩),
    Finset.mem_filter.2 ⟨Finset.mem_univ _, Fin.mk_lt_mk.2 (by omega)⟩⟩

/-- On a complete fan of positive dimension, strictly ordered ray index pairs are nonempty. -/
theorem orderedPairs_nonempty_of_isComplete {Φ : Fan i} (hcomp : Φ.IsComplete)
    (hdim : 1 ≤ Module.finrank ℝ V) {m : ℕ} (ρ : Fin m ≃ Φ.Ray) :
    (Finset.univ.filter fun p : Fin m × Fin m ↦ p.1 < p.2).Nonempty := by
  have hcard := two_le_card_ray_of_isComplete hcomp hdim
  rw [← Nat.card_congr ρ, Nat.card_fin] at hcard; exact orderedPairs_nonempty_of_two_le hcard

private def toricDegreeCoord {Φ : Fan i} {r : ℕ} {Tors : Type*} [AddZeroClass Tors]
    (e : Φ.ToricClassGroup ≃+ (Fin r → ℤ) × Tors) (ℓ : Fin r) : Φ.ToricClassGroup →+ ℤ :=
  { toFun := fun α ↦ (e α).1 ℓ, map_zero' := by simp, map_add' := fun _ _ ↦ by simp }

section CompleteStrong

variable {Φ : Fan i} (hcomp : Φ.IsComplete) {m : ℕ} (ρ : Fin m ≃ Φ.Ray)
  {α δ : Φ.ToricClassGroup} {f : Φ.CoxRing ℂ} (hhom : f ∈ Φ.coxHomogeneousSubmodule ℂ α)
  (hf_nc : f ∉ Set.range (MvPolynomial.C : ℂ → Φ.CoxRing ℂ))
  (hf : IsStronglyQuasiSmoothHypersurface Φ f) {X : QuasiHomogeneousVectorField Φ δ}
  (hinv : IsFoliationInvariantHypersurface Φ X f)
include hcomp hhom hf_nc hf hinv

/-- **Normal Form 1 (complete-fan basis form)**: for any `ℤ`-basis `b` of `Φ.intRayRelationSubgroup`
and non-constant strongly quasi-smooth `f ∈ S_α` invariant under `X`, some `b i₀` yields Normal
Form 1 with `θ_{i₀}(α) ≠ 0`. -/
theorem exists_normal_form_one {ι : Type*} (b : Module.Basis ι ℤ Φ.intRayRelationSubgroup) :
    ∃ (i₀ : ι) (g : Φ.CoxRing ℂ) (P : Fin m → Fin m → Φ.CoxRing ℂ),
      Φ.eulerWeight (fun r ↦ ((b i₀).1 r : ℂ)) ((b i₀).2.intCast ℂ) α ≠ 0 ∧
      g ∈ Φ.coxHomogeneousSubmodule ℂ δ ∧ X.toDerivation f = g * f ∧
      (∀ j k, P j k ∈ Φ.coxHomogeneousSubmodule ℂ
        (δ + Φ.coxRayWeight (ρ j) + Φ.coxRayWeight (ρ k) - α)) ∧
      X.toDerivation = (∑ j : Fin m, ∑ k ∈ Finset.univ.filter (j < ·),
          P j k • koszulHamiltonianDerivation f (ρ j) (ρ k)) +
        ((Φ.eulerWeight (fun r ↦ ((b i₀).1 r : ℂ)) ((b i₀).2.intCast ℂ) α)⁻¹ • g) •
          Φ.radialDerivation (fun r ↦ ((b i₀).1 r : ℂ)) := by
  obtain ⟨i₀, hw, -⟩ := hcomp.exists_basis_eulerWeight_ne_zero b hhom hf_nc
  obtain ⟨g, P, hg, hXf, hP, hX, -⟩ :=
    normal_form_one_of_eulerWeight_ne_zero ρ hhom hf X hinv ((b i₀).2.intCast ℂ) hw
  exact ⟨i₀, g, P, hw, hg, hXf, hP, hX⟩

/-- **Existence of a Nonzero Koszul Syzygy Coefficient**: if `X.toDerivation ∉ Φ.radialModule ℂ`,
there exist `j < k` and a nonzero `P ∈ S_{δ + [D_{ρ j}] + [D_{ρ k}] - α}`. -/
theorem exists_nonzero_koszulCoeff_of_notMem_radialModule
    (hX : X.toDerivation ∉ Φ.radialModule ℂ) :
    ∃ (j k : Fin m) (P : Φ.CoxRing ℂ), j < k ∧
      P ∈ Φ.coxHomogeneousSubmodule ℂ (δ + Φ.coxRayWeight (ρ j) + Φ.coxRayWeight (ρ k) - α) ∧
      P ≠ 0 := by
  obtain ⟨a, ha, hw⟩ := hcomp.exists_int_rayRelation_eulerWeight_ne_zero hhom hf_nc
  exact exists_nonzero_koszulCoeff_of_exactAt_one ρ.toEmbedding hhom
    (fun r hr ↦ (hr ⟨ρ.symm r, ρ.apply_symm_apply r⟩).elim) hinv hX (ha.intCast ℂ)
    (fun r hr ↦ (hr ⟨ρ.symm r, ρ.apply_symm_apply r⟩).elim) hw
    (exactAt_one_pderiv_of_eulerWeight_ne_zero ρ hhom hf (ha.intCast ℂ) hw)

/-- **Pairwise Poincaré Bound**: a single ray pair `j < k` bounds all nonnegative `degCoord`. -/
theorem poincare_problem_one_pair (hX : X.toDerivation ∉ Φ.radialModule ℂ) :
    ∃ j k : Fin m, j < k ∧ ∀ degCoord : Φ.ToricClassGroup →+ ℤ,
      (∀ β (P : Φ.CoxRing ℂ), P ∈ Φ.coxHomogeneousSubmodule ℂ β → P ≠ 0 → 0 ≤ degCoord β) →
      degCoord α ≤
        degCoord δ + degCoord (Φ.coxRayWeight (ρ j)) + degCoord (Φ.coxRayWeight (ρ k)) := by
  obtain ⟨j, k, P, hjk, hP_hom, hP0⟩ :=
    exists_nonzero_koszulCoeff_of_notMem_radialModule hcomp ρ hhom hf_nc hf hinv hX
  exact ⟨j, k, hjk, fun degCoord hpos ↦ by
    have h0 := hpos _ P hP_hom hP0; rw [map_sub, map_add, map_add] at h0; omega⟩

/-- **Poincaré Problem 1** (complete fans of dimension `≥ 1`, without requiring simpliciality):
every nonnegative `degCoord` satisfies `degCoord α ≤ degCoord δ + max_{j < k} (d_j + d_k)`. -/
theorem poincare_problem_one (hdim : 1 ≤ Module.finrank ℝ V)
    (hX : X.toDerivation ∉ Φ.radialModule ℂ) {degCoord : Φ.ToricClassGroup →+ ℤ}
    (hpos : ∀ β (P : Φ.CoxRing ℂ), P ∈ Φ.coxHomogeneousSubmodule ℂ β → P ≠ 0 → 0 ≤ degCoord β) :
    degCoord α ≤ degCoord δ + (Finset.univ.filter fun p : Fin m × Fin m ↦ p.1 < p.2).sup'
      (orderedPairs_nonempty_of_isComplete hcomp hdim ρ)
      fun p ↦ degCoord (Φ.coxRayWeight (ρ p.1)) + degCoord (Φ.coxRayWeight (ρ p.2)) := by
  obtain ⟨a, ha, hw⟩ := hcomp.exists_int_rayRelation_eulerWeight_ne_zero hhom hf_nc
  exact degree_le_add_sup_of_exactAt_one ρ.toEmbedding _ hhom
    (fun r hr ↦ (hr ⟨ρ.symm r, ρ.apply_symm_apply r⟩).elim) hinv hX (ha.intCast ℂ)
    (fun r hr ↦ (hr ⟨ρ.symm r, ρ.apply_symm_apply r⟩).elim) hw
    (exactAt_one_pderiv_of_eulerWeight_ne_zero ρ hhom hf (ha.intCast ℂ) hw) hpos

/-- **Poincaré Problem 1 (multidegree coordinate form)** under `e : Φ.ToricClassGroup ≃+ (Fin r → ℤ)
× Tors` for any nonnegative coordinate `ℓ : Fin r`. -/
theorem poincare_problem_one_coord (hdim : 1 ≤ Module.finrank ℝ V) {r : ℕ} {Tors : Type*}
    [AddZeroClass Tors] (e : Φ.ToricClassGroup ≃+ (Fin r → ℤ) × Tors) (ℓ : Fin r)
    (hX : X.toDerivation ∉ Φ.radialModule ℂ)
    (hpos : ∀ β (P : Φ.CoxRing ℂ), P ∈ Φ.coxHomogeneousSubmodule ℂ β → P ≠ 0 → 0 ≤ (e β).1 ℓ) :
    (e α).1 ℓ ≤ (e δ).1 ℓ + (Finset.univ.filter fun p : Fin m × Fin m ↦ p.1 < p.2).sup'
      (orderedPairs_nonempty_of_isComplete hcomp hdim ρ)
      fun p ↦ (e (Φ.coxRayWeight (ρ p.1))).1 ℓ + (e (Φ.coxRayWeight (ρ p.2))).1 ℓ :=
  poincare_problem_one hcomp ρ hhom hf_nc hf hinv hdim hX (degCoord := toricDegreeCoord e ℓ) hpos

end CompleteStrong
end PoincareProblemOne

/-! ### 3. Normal Form 2 and Poincaré Problem 2 on Distinguished Ray Subfamilies -/

section PoincareProblemTwo

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}
  {Φ : Fan i} {k : ℕ} (ι : Fin k ↪ Φ.Ray) {α δ : Φ.ToricClassGroup} {f : Φ.CoxRing ℂ}
  (hhom : f ∈ Φ.coxHomogeneousSubmodule ℂ α) {a : Φ.Ray → ℂ} (ha : Φ.IsRayRelation ℂ a)
  (ha_supp : ∀ r ∉ Set.range ι, a r = 0) (hw : Φ.eulerWeight a ha α ≠ 0)
include hhom ha ha_supp hw

/-- **Normal Form 2 (weakly regular partial-derivative subsequence)**: for `f ∈ S_α` (generalizing
quasi-smoothness) and `X = X₁ + X₂` with `X₁` supported on `Set.range ι` leaving `{f = 0}`
invariant, `X₁` and `X` admit Normal Form 2. -/
theorem normal_form_two (hreg : RingTheory.Sequence.IsWeaklyRegular (Φ.CoxRing ℂ)
      (List.ofFn fun j : Fin k ↦ MvPolynomial.pderiv (ι j) f))
    {X X₁ X₂ : QuasiHomogeneousVectorField Φ δ} (hdecomp : X = X₁ + X₂)
    (hsupp : ∀ r ∉ Set.range ι, X₁.coeff r = 0) (hinv : IsFoliationInvariantHypersurface Φ X₁ f) :
    ∃ (g : Φ.CoxRing ℂ) (P : Fin k → Fin k → Φ.CoxRing ℂ),
      g ∈ Φ.coxHomogeneousSubmodule ℂ δ ∧ X₁.toDerivation f = g * f ∧
      (∀ j₁ j₂, P j₁ j₂ ∈ Φ.coxHomogeneousSubmodule ℂ
        (δ + Φ.coxRayWeight (ι j₁) + Φ.coxRayWeight (ι j₂) - α)) ∧
      X₁.toDerivation = (∑ j₁ : Fin k, ∑ j₂ ∈ Finset.univ.filter (j₁ < ·),
          P j₁ j₂ • koszulHamiltonianDerivation f (ι j₁) (ι j₂)) +
        ((Φ.eulerWeight a ha α)⁻¹ • g) • Φ.radialDerivation a ∧
      X.toDerivation = X₁.toDerivation + X₂.toDerivation ∧
      ∀ l : Fin k, X₁.coeff (ι l) =
        (∑ j₁ ∈ Finset.univ.filter (· < l), P j₁ l * MvPolynomial.pderiv (ι j₁) f) -
        (∑ j₂ ∈ Finset.univ.filter (l < ·), P l j₂ * MvPolynomial.pderiv (ι j₂) f) +
        ((Φ.eulerWeight a ha α)⁻¹ • g) * (a (ι l) • MvPolynomial.X (ι l)) := by
  obtain ⟨g, P, hg, hXf, hP, hX₁, hcoord⟩ := normal_form_of_exactAt_one ι hhom hsupp hinv ha
    ha_supp hw (TauCeti.koszulComplex.exactAt_of_isWeaklyRegular _ hreg 0)
  refine ⟨g, P, hg, hXf, hP, hX₁, ?_, hcoord⟩
  rw [hdecomp, QuasiHomogeneousVectorField.toDerivation_add]

/-- **Normal Form 2 (`IsRegular` form)**: specialization of `normal_form_two`. -/
theorem normal_form_two_of_isRegular (hreg : RingTheory.Sequence.IsRegular (Φ.CoxRing ℂ)
      (List.ofFn fun j : Fin k ↦ MvPolynomial.pderiv (ι j) f))
    {X X₁ X₂ : QuasiHomogeneousVectorField Φ δ} (hdecomp : X = X₁ + X₂)
    (hsupp : ∀ r ∉ Set.range ι, X₁.coeff r = 0) (hinv : IsFoliationInvariantHypersurface Φ X₁ f) :
    ∃ (g : Φ.CoxRing ℂ) (P : Fin k → Fin k → Φ.CoxRing ℂ),
      g ∈ Φ.coxHomogeneousSubmodule ℂ δ ∧ X₁.toDerivation f = g * f ∧
      (∀ j₁ j₂, P j₁ j₂ ∈ Φ.coxHomogeneousSubmodule ℂ
        (δ + Φ.coxRayWeight (ι j₁) + Φ.coxRayWeight (ι j₂) - α)) ∧
      X₁.toDerivation = (∑ j₁ : Fin k, ∑ j₂ ∈ Finset.univ.filter (j₁ < ·),
          P j₁ j₂ • koszulHamiltonianDerivation f (ι j₁) (ι j₂)) +
        ((Φ.eulerWeight a ha α)⁻¹ • g) • Φ.radialDerivation a ∧
      X.toDerivation = X₁.toDerivation + X₂.toDerivation := by
  obtain ⟨g, P, hg, hXf, hP, hX₁, hX, -⟩ :=
    normal_form_two ι hhom ha ha_supp hw hreg.toIsWeaklyRegular hdecomp hsupp hinv
  exact ⟨g, P, hg, hXf, hP, hX₁, hX⟩

/-- **Normal Form 2 (ideal-height form)**: holds whenever `(∂f/∂z_{ι j})` has height `≥ k`. -/
theorem normal_form_two_of_le_height (hht : (k : ℕ∞) ≤
      (Ideal.ofList (List.ofFn fun j : Fin k ↦ MvPolynomial.pderiv (ι j) f)).height)
    {X X₁ X₂ : QuasiHomogeneousVectorField Φ δ} (hdecomp : X = X₁ + X₂)
    (hsupp : ∀ r ∉ Set.range ι, X₁.coeff r = 0) (hinv : IsFoliationInvariantHypersurface Φ X₁ f) :
    ∃ (g : Φ.CoxRing ℂ) (P : Fin k → Fin k → Φ.CoxRing ℂ),
      g ∈ Φ.coxHomogeneousSubmodule ℂ δ ∧ X₁.toDerivation f = g * f ∧
      (∀ j₁ j₂, P j₁ j₂ ∈ Φ.coxHomogeneousSubmodule ℂ
        (δ + Φ.coxRayWeight (ι j₁) + Φ.coxRayWeight (ι j₂) - α)) ∧
      X₁.toDerivation = (∑ j₁ : Fin k, ∑ j₂ ∈ Finset.univ.filter (j₁ < ·),
          P j₁ j₂ • koszulHamiltonianDerivation f (ι j₁) (ι j₂)) +
        ((Φ.eulerWeight a ha α)⁻¹ • g) • Φ.radialDerivation a ∧
      X.toDerivation = X₁.toDerivation + X₂.toDerivation := by
  have _ : TauCeti.Ring.IsCohenMacaulay (Φ.CoxRing ℂ) := MvPolynomial.isCohenMacaulay_of_field ℂ _
  obtain ⟨g, P, hg, hXf, hP, hX₁, -⟩ := normal_form_of_exactAt_one ι hhom hsupp hinv ha ha_supp hw
    (TauCeti.Ring.IsCohenMacaulay.exactAt_koszulComplex_of_le_height hht 0)
  exact ⟨g, P, hg, hXf, hP, hX₁, by rw [hdecomp, QuasiHomogeneousVectorField.toDerivation_add]⟩

section BoundTwo

variable {X₁ : QuasiHomogeneousVectorField Φ δ} (hsupp : ∀ r ∉ Set.range ι, X₁.coeff r = 0)
  (hinv : IsFoliationInvariantHypersurface Φ X₁ f) (hX₁ : X₁.toDerivation ∉ Φ.radialModule ℂ)
include hsupp hinv hX₁

/-- **Pairwise Poincaré Bound 2**: some `j₁ < j₂` in `Fin k` has nonzero `P ∈ S_{δ + [D_{ι j₁}] +
[D_{ι j₂}] - α}` (forcing `2 ≤ k`) and bounds `degCoord α` for all nonnegative `degCoord`. -/
theorem poincare_problem_two_pair (hreg : RingTheory.Sequence.IsWeaklyRegular (Φ.CoxRing ℂ)
      (List.ofFn fun j : Fin k ↦ MvPolynomial.pderiv (ι j) f)) :
    ∃ (j₁ j₂ : Fin k) (P : Φ.CoxRing ℂ), j₁ < j₂ ∧
      P ∈ Φ.coxHomogeneousSubmodule ℂ (δ + Φ.coxRayWeight (ι j₁) + Φ.coxRayWeight (ι j₂) - α) ∧
      P ≠ 0 ∧ ∀ degCoord : Φ.ToricClassGroup →+ ℤ,
        (∀ β (P : Φ.CoxRing ℂ), P ∈ Φ.coxHomogeneousSubmodule ℂ β → P ≠ 0 → 0 ≤ degCoord β) →
        degCoord α ≤
          degCoord δ + degCoord (Φ.coxRayWeight (ι j₁)) + degCoord (Φ.coxRayWeight (ι j₂)) := by
  obtain ⟨j₁, j₂, P, hlt, hP_hom, hP0⟩ := exists_nonzero_koszulCoeff_of_exactAt_one ι hhom hsupp
    hinv hX₁ ha ha_supp hw (TauCeti.koszulComplex.exactAt_of_isWeaklyRegular _ hreg 0)
  exact ⟨j₁, j₂, P, hlt, hP_hom, hP0, fun degCoord hpos ↦ by
    have h0 := hpos _ P hP_hom hP0; rw [map_sub, map_add, map_add] at h0; omega⟩

/-- **Poincaré Problem 2** (generalizing quasi-smoothness and `IsRegular` to `IsWeaklyRegular`):
every nonnegative `degCoord` satisfies `degCoord α ≤ degCoord δ + max_{j₁ < j₂} (d_{j₁} + d_{j₂})`.
-/
theorem poincare_problem_two (hk : 2 ≤ k)
    (hreg : RingTheory.Sequence.IsWeaklyRegular (Φ.CoxRing ℂ)
      (List.ofFn fun j : Fin k ↦ MvPolynomial.pderiv (ι j) f)) {degCoord : Φ.ToricClassGroup →+ ℤ}
    (hpos : ∀ β (P : Φ.CoxRing ℂ), P ∈ Φ.coxHomogeneousSubmodule ℂ β → P ≠ 0 → 0 ≤ degCoord β) :
    degCoord α ≤ degCoord δ + (Finset.univ.filter fun p : Fin k × Fin k ↦ p.1 < p.2).sup'
      (orderedPairs_nonempty_of_two_le hk)
      fun p ↦ degCoord (Φ.coxRayWeight (ι p.1)) + degCoord (Φ.coxRayWeight (ι p.2)) :=
  degree_le_add_sup_of_exactAt_one ι _ hhom hsupp hinv hX₁ ha ha_supp hw
    (TauCeti.koszulComplex.exactAt_of_isWeaklyRegular _ hreg 0) hpos

/-- **Poincaré Problem 2 (`IsRegular` form)**: specialization of `poincare_problem_two`. -/
theorem poincare_problem_two_of_isRegular (hk : 2 ≤ k)
    (hreg : RingTheory.Sequence.IsRegular (Φ.CoxRing ℂ)
      (List.ofFn fun j : Fin k ↦ MvPolynomial.pderiv (ι j) f)) {degCoord : Φ.ToricClassGroup →+ ℤ}
    (hpos : ∀ β (P : Φ.CoxRing ℂ), P ∈ Φ.coxHomogeneousSubmodule ℂ β → P ≠ 0 → 0 ≤ degCoord β) :
    degCoord α ≤ degCoord δ + (Finset.univ.filter fun p : Fin k × Fin k ↦ p.1 < p.2).sup'
      (orderedPairs_nonempty_of_two_le hk)
      fun p ↦ degCoord (Φ.coxRayWeight (ι p.1)) + degCoord (Φ.coxRayWeight (ι p.2)) :=
  poincare_problem_two ι hhom ha ha_supp hw hsupp hinv hX₁ hk hreg.toIsWeaklyRegular hpos

/-- **Poincaré Problem 2 (ideal-height form)**: degree bound when `(∂f/∂z_{ι j})` has height `≥ k`.
-/
theorem poincare_problem_two_of_le_height (hk : 2 ≤ k) (hht : (k : ℕ∞) ≤
      (Ideal.ofList (List.ofFn fun j : Fin k ↦ MvPolynomial.pderiv (ι j) f)).height)
    {degCoord : Φ.ToricClassGroup →+ ℤ}
    (hpos : ∀ β (P : Φ.CoxRing ℂ), P ∈ Φ.coxHomogeneousSubmodule ℂ β → P ≠ 0 → 0 ≤ degCoord β) :
    degCoord α ≤ degCoord δ + (Finset.univ.filter fun p : Fin k × Fin k ↦ p.1 < p.2).sup'
      (orderedPairs_nonempty_of_two_le hk)
      fun p ↦ degCoord (Φ.coxRayWeight (ι p.1)) + degCoord (Φ.coxRayWeight (ι p.2)) := by
  have _ : TauCeti.Ring.IsCohenMacaulay (Φ.CoxRing ℂ) := MvPolynomial.isCohenMacaulay_of_field ℂ _
  exact degree_le_add_sup_of_exactAt_one ι _ hhom hsupp hinv hX₁ ha ha_supp hw
    (TauCeti.Ring.IsCohenMacaulay.exactAt_koszulComplex_of_le_height hht 0) hpos

/-- **Poincaré Problem 2 (multidegree coordinate form)** under `e : Φ.ToricClassGroup ≃+ (Fin r → ℤ)
× Tors` for every nonnegative coordinate `ℓ : Fin r`. -/
theorem poincare_problem_two_coord {r : ℕ} {Tors : Type*} [AddZeroClass Tors] (hk : 2 ≤ k)
    (e : Φ.ToricClassGroup ≃+ (Fin r → ℤ) × Tors) (ℓ : Fin r)
    (hreg : RingTheory.Sequence.IsWeaklyRegular (Φ.CoxRing ℂ)
      (List.ofFn fun j : Fin k ↦ MvPolynomial.pderiv (ι j) f))
    (hpos : ∀ β (P : Φ.CoxRing ℂ), P ∈ Φ.coxHomogeneousSubmodule ℂ β → P ≠ 0 → 0 ≤ (e β).1 ℓ) :
    (e α).1 ℓ ≤ (e δ).1 ℓ + (Finset.univ.filter fun p : Fin k × Fin k ↦ p.1 < p.2).sup'
      (orderedPairs_nonempty_of_two_le hk)
      fun p ↦ (e (Φ.coxRayWeight (ι p.1))).1 ℓ + (e (Φ.coxRayWeight (ι p.2))).1 ℓ :=
  poincare_problem_two ι hhom ha ha_supp hw hsupp hinv hX₁ hk hreg
    (degCoord := toricDegreeCoord e ℓ) hpos

end BoundTwo
end PoincareProblemTwo
end Papers.arxiv_1904_12229
