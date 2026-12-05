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

public import Papers.arxiv_1904_12229.Multiprojective
public import Papers.arxiv_1904_12229.PoincareProblem
public import Papers.arxiv_1904_12229.WeightedProjective

/-!
# Applications to Weighted Projective Spaces and Multiprojective Spaces

Degree bounds for the Poincaré problem on well-formed weighted projective spaces `ℙ(ω)` and
multiprojective spaces `ℙ^{n₁} × ⋯ × ℙ^{nᵣ}`, together with the odd- and even-dimensional
sharpness families on `ℙ(ω)` and the invariant quadric family on `ℙ^{2m+1} × ℙ^{2m+1}`, under
standard Lean axioms.

## Main declarations and formalization notes

Compiled source `main.tex` (`arXiv:1904.12229v2`), Section 5:
- Corollary 5.1 (lines 904–908): `weightedProjective_poincare`,
  `weightedProjective_poincare_foliation`.
- Example 5.1 (lines 919–947): `wps2OddVectorField`, `wps2OddPoly`, `wps2Odd_invariant`,
  `wps2Odd_notMem_radialModule`, `wps2Odd_isQuasiSmooth`, `wps2Odd_sharpness`,
  `wps2Odd_stdProj_sharpness`, `wps2EvenVectorField`, `wps2EvenPoly`, `wps2Even_sharpness`.
  Quasi-smoothness requires `∀ k, c k ≠ 0` and `∀ j, 1 ≤ d j`.
- Corollary 5.2 (lines 949–953) & Example 5.2 (lines 965–974):
  `multiprojective_poincare`, `multiprojective_poincare_foliation`, `ms2CoordEquiv`, `ms2RayEquiv`,
  `ms2VectorField`, `ms2QuadricPoly`, `ms2_invariant`, `ms2_notMem_radialModule`,
  `ms2_degree_bound`.
- Corollaries 5.1 and 5.2 assume a 1-dimensional foliation (and the vector-field statements
  formalize `X ∉ S · Lie(G)`); see `Papers.arxiv_1904_12229.Errata`.
-/

public section
namespace Papers.arxiv_1904_12229
open TauCeti.Toric

/-! ### 1. Poincaré Problem on Weighted Projective Spaces -/

/-- **Poincaré Bound on Weighted Projective Spaces**: for a non-constant quasi-smooth invariant
hypersurface `{f = 0}` on `ℙ(ω)` and `X.toDerivation ∉ (weightedProjectiveFan hω).radialModule ℂ`,
`deg(f) ≤ deg(X) + max_{i < j} (ω_i + ω_j)`. -/
theorem weightedProjective_poincare {n : ℕ} {ω : Fin (n + 1) → ℕ} (hω : IsWellFormedWeights ω)
    {α δ : (weightedProjectiveFan hω).ToricClassGroup} {f : (weightedProjectiveFan hω).CoxRing ℂ}
    (hhom : f ∈ (weightedProjectiveFan hω).coxHomogeneousSubmodule ℂ α)
    (hf_nc : f ∉ Set.range (MvPolynomial.C : ℂ → (weightedProjectiveFan hω).CoxRing ℂ))
    (hf : IsQuasiSmoothHypersurface (weightedProjectiveFan hω) f)
    {X : QuasiHomogeneousVectorField (weightedProjectiveFan hω) δ}
    (hinv : IsFoliationInvariantHypersurface (weightedProjectiveFan hω) X f)
    (hX : X.toDerivation ∉ (weightedProjectiveFan hω).radialModule ℂ) :
    weightedProjectiveClassGroupEquiv hω α ≤ weightedProjectiveClassGroupEquiv hω δ +
      (Finset.univ.filter fun p : Fin (n + 1) × Fin (n + 1) ↦ p.1 < p.2).sup'
        (orderedPairs_nonempty_of_two_le (by have := hω.one_le; omega))
        (fun p ↦ (ω p.1 : ℤ) + (ω p.2 : ℤ)) := by
  have hf_s := (isQuasiSmoothHypersurface_weightedProjective_iff hω f).1 hf
  have hdim : 1 ≤ Module.finrank ℝ (WeightedProjSpace ω) :=
    (finrank_weightedProjSpace hω).symm ▸ hω.one_le
  have hb := poincare_problem_one (isComplete_weightedProjectiveFan hω)
    (weightedProjectiveRayEquiv hω) hhom hf_nc hf_s hinv hdim hX
    (degCoord := (weightedProjectiveClassGroupEquiv hω).toAddMonoidHom)
    (fun _ _ hP hP0 ↦ weightedProjective_degree_nonneg hω hP hP0)
  simp_rw [AddEquiv.coe_toAddMonoidHom, weightedProjectiveClassGroupEquiv_coxRayWeight hω] at hb
  exact hb

/-- **Poincaré Bound on Weighted Projective Spaces (foliation form)** for a nontrivial
`ℱ : ToricFoliation (weightedProjectiveFan hω) δ`. -/
theorem weightedProjective_poincare_foliation {n : ℕ} {ω : Fin (n + 1) → ℕ}
    (hω : IsWellFormedWeights ω) {α δ : (weightedProjectiveFan hω).ToricClassGroup}
    {f : (weightedProjectiveFan hω).CoxRing ℂ}
    (hhom : f ∈ (weightedProjectiveFan hω).coxHomogeneousSubmodule ℂ α)
    (hf_nc : f ∉ Set.range (MvPolynomial.C : ℂ → (weightedProjectiveFan hω).CoxRing ℂ))
    (hf : IsQuasiSmoothHypersurface (weightedProjectiveFan hω) f)
    (ℱ : ToricFoliation (weightedProjectiveFan hω) δ) (hℱ : ℱ.IsNontrivial)
    (hinv : IsFoliationInvariantByFoliation (weightedProjectiveFan hω) ℱ f) :
    weightedProjectiveClassGroupEquiv hω α ≤ weightedProjectiveClassGroupEquiv hω δ +
      (Finset.univ.filter fun p : Fin (n + 1) × Fin (n + 1) ↦ p.1 < p.2).sup'
        (orderedPairs_nonempty_of_two_le (by have := hω.one_le; omega))
        (fun p ↦ (ω p.1 : ℤ) + (ω p.2 : ℤ)) := by
  obtain ⟨X, hXℱ, hX⟩ := (ToricFoliation.isNontrivial_def ℱ).1 hℱ
  rw [← hXℱ, isFoliationInvariantByFoliation_mk_iff X hhom] at hinv
  exact weightedProjective_poincare hω hhom hf_nc hf hinv hX

/-! ### 2. Shared Helpers for Radial Vanishing, Derivations, and Fermat Hypersurfaces -/

section SharedFanHelpers
variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V} {Φ : Fan i}
private lemma eval_apply_X_eq_zero_of_mem_radialModule
    {D : Derivation ℂ (Φ.CoxRing ℂ) (Φ.CoxRing ℂ)} (hD : D ∈ Φ.radialModule ℂ)
    {ρ : Φ.Ray} {z : Φ.Ray → ℂ} (hz : z ρ = 0) :
    MvPolynomial.eval z (D (MvPolynomial.X ρ)) = 0 := by
  rw [Φ.radialModule_def] at hD
  refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ h₁ h₂ ↦ by simp [h₁, h₂])
    (fun _ _ _ h ↦ by simp [h]) hD
  intro R hR; obtain ⟨a, _, rfl⟩ := Φ.mem_lieAlgebraSpan_iff.1 hR; simp [Φ.radialDerivation_X, hz]
private lemma sum_coeff_qhvf {ι : Type*} {δ : Φ.ToricClassGroup} (s : Finset ι)
    (F : ι → QuasiHomogeneousVectorField Φ δ) (ρ : Φ.Ray) :
    (∑ k ∈ s, F k).coeff ρ = ∑ k ∈ s, (F k).coeff ρ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ hnot ih => simp [Finset.sum_insert hnot, ih]
private lemma toDerivation_sum {ι : Type*} {δ : Φ.ToricClassGroup} (s : Finset ι)
    (F : ι → QuasiHomogeneousVectorField Φ δ) :
    (∑ k ∈ s, F k).toDerivation = ∑ k ∈ s, (F k).toDerivation := by
  simp_rw [← QuasiHomogeneousVectorField.toDerivationLinearMap_apply]
  exact map_sum (QuasiHomogeneousVectorField.toDerivationLinearMap Φ δ) F s
private lemma derivation_sum_apply_poly {ι R A : Type*} [CommSemiring R] [CommSemiring A]
    [Algebra R A] (s : Finset ι) (D : ι → Derivation R A A) (f : A) :
    (∑ k ∈ s, D k) f = ∑ k ∈ s, D k f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ hnot ih => simp [Finset.sum_insert hnot, ih]
private lemma pderiv_X_pow {σ : Type*} [DecidableEq σ] (r s : σ) (k : ℕ) :
    MvPolynomial.pderiv r ((MvPolynomial.X s : MvPolynomial σ ℂ) ^ k) =
      if s = r then (k : ℂ) • (MvPolynomial.X s : MvPolynomial σ ℂ) ^ (k - 1) else 0 := by
  rw [MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X, Pi.single_apply]; split_ifs with h
  · subst h; rw [mul_one, Algebra.smul_def, MvPolynomial.algebraMap_eq, map_natCast]
  · simp
private noncomputable def fermatCoxPoly {M : ℕ} (ρ : Fin M ≃ Φ.Ray) (a : Fin M → ℂ)
    (d : Fin M → ℕ) : Φ.CoxRing ℂ := ∑ l : Fin M, a l • (MvPolynomial.X (ρ l) : Φ.CoxRing ℂ) ^ d l
private lemma pderiv_fermatCoxPoly {M : ℕ} (ρ : Fin M ≃ Φ.Ray) (a : Fin M → ℂ) (d : Fin M → ℕ)
    (l₀ : Fin M) : MvPolynomial.pderiv (ρ l₀) (fermatCoxPoly ρ a d) =
      (a l₀ * (d l₀ : ℂ)) • (MvPolynomial.X (ρ l₀) : Φ.CoxRing ℂ) ^ (d l₀ - 1) := by
  classical
  simp only [fermatCoxPoly, map_sum, Derivation.map_smul, pderiv_X_pow, ρ.injective.eq_iff]
  rw [Finset.sum_eq_single l₀]
  · simp [mul_smul]
  · intro _ _ hne; simp [hne]
  · intro hnot; exact (hnot (Finset.mem_univ l₀)).elim
private lemma fermatCoxPoly_notMem_range_C {M : ℕ} (hM : 1 ≤ M) (ρ : Fin M ≃ Φ.Ray)
    {a : Fin M → ℂ} {d : Fin M → ℕ} (ha : ∀ l, a l ≠ 0) (hd : ∀ l, 1 ≤ d l) :
    fermatCoxPoly ρ a d ∉ Set.range (MvPolynomial.C : ℂ → Φ.CoxRing ℂ) := by
  rintro ⟨γ, hγ⟩; let l₀ : Fin M := ⟨0, hM⟩
  have hp := congrArg (fun p ↦ MvPolynomial.eval (fun _ ↦ (1 : ℂ)) (MvPolynomial.pderiv (ρ l₀) p))
    hγ.symm
  rw [pderiv_fermatCoxPoly, MvPolynomial.pderiv_C] at hp
  simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul, MvPolynomial.eval_C, map_pow,
    MvPolynomial.eval_X, one_pow, mul_one, map_zero] at hp
  exact mul_ne_zero (ha l₀) (Nat.cast_ne_zero.2 (by have := hd l₀; omega)) hp
private lemma fermatCoxPoly_isStronglyQuasiSmooth {M : ℕ} (ρ : Fin M ≃ Φ.Ray)
    {a : Fin M → ℂ} {d : Fin M → ℕ} (ha : ∀ l, a l ≠ 0) (hd : ∀ l, 1 ≤ d l) :
    IsStronglyQuasiSmoothHypersurface Φ (fermatCoxPoly ρ a d) := by
  rw [isStronglyQuasiSmoothHypersurface_def]; intro z hz _ hp
  refine hz (funext fun r ↦ ?_); obtain ⟨l, rfl⟩ := ρ.surjective r; have hpl := hp (ρ l)
  rw [pderiv_fermatCoxPoly, Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul,
    MvPolynomial.eval_C, map_pow, MvPolynomial.eval_X] at hpl
  have hcoef : a l * (d l : ℂ) ≠ 0 :=
    mul_ne_zero (ha l) (Nat.cast_ne_zero.2 (by have := hd l; omega))
  exact eq_zero_of_pow_eq_zero ((mul_eq_zero.1 hpl).resolve_left hcoef)
end SharedFanHelpers

private lemma X_pow_mem_wp_hom {n : ℕ} {ω : Fin (n + 1) → ℕ} (hω : IsWellFormedWeights ω)
    (j : Fin (n + 1)) (k : ℕ) {β : (weightedProjectiveFan hω).ToricClassGroup}
    (hβ : weightedProjectiveClassGroupEquiv hω β = (ω j : ℤ) * (k : ℤ)) :
    (MvPolynomial.X (weightedProjectiveRayEquiv hω j) :
      (weightedProjectiveFan hω).CoxRing ℂ) ^ k ∈
        (weightedProjectiveFan hω).coxHomogeneousSubmodule ℂ β := by
  have hX : (MvPolynomial.X (weightedProjectiveRayEquiv hω j) :
      (weightedProjectiveFan hω).CoxRing ℂ) ∈ (weightedProjectiveFan hω).coxHomogeneousSubmodule ℂ
        ((weightedProjectiveFan hω).coxRayWeight (weightedProjectiveRayEquiv hω j)) := by
    rw [Fan.coxRayWeight_apply]; exact (weightedProjectiveFan hω).X_mem_coxHomogeneousSubmodule ℂ _
  have hdeg : k • (weightedProjectiveFan hω).coxRayWeight (weightedProjectiveRayEquiv hω j) = β :=
    (weightedProjectiveClassGroupEquiv hω).injective <| by
      rw [map_nsmul, weightedProjectiveClassGroupEquiv_coxRayWeight, hβ, nsmul_eq_mul, mul_comm]
  exact hdeg ▸ SetLike.pow_mem_graded k hX

section Wps2SharedVec
variable {n m : ℕ} (hnm : 2 * m + 1 ≤ n) {ω d : Fin (n + 1) → ℕ} {ξ ζ : ℕ}
  (hω : IsWellFormedWeights ω)
  (hξ : ∀ j : Fin (m + 1), ω ⟨2 * j.1, by omega⟩ + ω ⟨2 * j.1 + 1, by omega⟩ = ξ)
  (hd : ∀ l : Fin (n + 1), 1 ≤ d l) (hζ : ∀ l : Fin (n + 1), ω l * d l = ζ)
include hnm hω hξ hd hζ
private noncomputable def wps2PairTerm (k : Fin (m + 1)) :
    QuasiHomogeneousVectorField (weightedProjectiveFan hω)
      ((weightedProjectiveClassGroupEquiv hω).symm ((ζ : ℤ) - (ξ : ℤ))) where
  coeff r :=
    let ρ := weightedProjectiveRayEquiv hω
    if ρ.symm r = ⟨2 * k.1, by omega⟩ then (d ⟨2 * k.1 + 1, by omega⟩ : ℂ) •
      (MvPolynomial.X (R := ℂ) (ρ ⟨2 * k.1 + 1, by omega⟩)) ^ (d ⟨2 * k.1 + 1, by omega⟩ - 1)
    else if ρ.symm r = ⟨2 * k.1 + 1, by omega⟩ then -((d ⟨2 * k.1, by omega⟩ : ℂ) •
      (MvPolynomial.X (R := ℂ) (ρ ⟨2 * k.1, by omega⟩)) ^ (d ⟨2 * k.1, by omega⟩ - 1))
    else 0
  homogeneous r := by
    obtain ⟨j, rfl⟩ := (weightedProjectiveRayEquiv hω).surjective r
    dsimp only; rw [Equiv.symm_apply_apply]
    by_cases hj0 : j = ⟨2 * k.1, by omega⟩
    · simp only [hj0, ↓reduceIte]; refine Submodule.smul_mem _ _ (X_pow_mem_wp_hom hω _ _ ?_)
      rw [map_add, AddEquiv.apply_symm_apply, weightedProjectiveClassGroupEquiv_coxRayWeight,
        Nat.cast_sub (hd ⟨2 * k.1 + 1, by omega⟩), Nat.cast_one]
      have hmul : (ω ⟨2 * k.1 + 1, by omega⟩ : ℤ) * (d ⟨2 * k.1 + 1, by omega⟩ : ℤ) = (ζ : ℤ) := by
        exact_mod_cast hζ ⟨2 * k.1 + 1, by omega⟩
      have hadd : (ω ⟨2 * k.1, by omega⟩ : ℤ) + (ω ⟨2 * k.1 + 1, by omega⟩ : ℤ) = (ξ : ℤ) := by
        exact_mod_cast hξ k
      linarith
    · simp only [hj0, ↓reduceIte]; by_cases hj1 : j = ⟨2 * k.1 + 1, by omega⟩
      · simp only [hj1, ↓reduceIte]
        refine Submodule.neg_mem _ (Submodule.smul_mem _ _ (X_pow_mem_wp_hom hω _ _ ?_))
        rw [map_add, AddEquiv.apply_symm_apply, weightedProjectiveClassGroupEquiv_coxRayWeight,
          Nat.cast_sub (hd ⟨2 * k.1, by omega⟩), Nat.cast_one]
        have hmul : (ω ⟨2 * k.1, by omega⟩ : ℤ) * (d ⟨2 * k.1, by omega⟩ : ℤ) = (ζ : ℤ) := by
          exact_mod_cast hζ ⟨2 * k.1, by omega⟩
        have hadd : (ω ⟨2 * k.1, by omega⟩ : ℤ) + (ω ⟨2 * k.1 + 1, by omega⟩ : ℤ) = (ξ : ℤ) := by
          exact_mod_cast hξ k
        linarith
      · simp only [hj1, ↓reduceIte]; exact Submodule.zero_mem _
private lemma toDerivation_wps2PairTerm (k : Fin (m + 1)) :
    (wps2PairTerm hnm hω hξ hd hζ k).toDerivation =
      ((d ⟨2 * k.1 + 1, by omega⟩ : ℂ) •
        (MvPolynomial.X (R := ℂ) (weightedProjectiveRayEquiv hω ⟨2 * k.1 + 1, by omega⟩)) ^
          (d ⟨2 * k.1 + 1, by omega⟩ - 1)) •
        MvPolynomial.pderiv (R := ℂ) (weightedProjectiveRayEquiv hω ⟨2 * k.1, by omega⟩) -
      ((d ⟨2 * k.1, by omega⟩ : ℂ) •
        (MvPolynomial.X (R := ℂ) (weightedProjectiveRayEquiv hω ⟨2 * k.1, by omega⟩)) ^
          (d ⟨2 * k.1, by omega⟩ - 1)) •
        MvPolynomial.pderiv (R := ℂ) (weightedProjectiveRayEquiv hω ⟨2 * k.1 + 1, by omega⟩) := by
  classical
  apply MvPolynomial.derivation_ext; intro r
  obtain ⟨j, rfl⟩ := (weightedProjectiveRayEquiv hω).surjective r
  rw [QuasiHomogeneousVectorField.toDerivation_X, sub_apply, smul_apply, smul_apply,
    MvPolynomial.pderiv_X, MvPolynomial.pderiv_X, Pi.single_apply, Pi.single_apply]
  simp only [(weightedProjectiveRayEquiv hω).injective.eq_iff]; dsimp only [wps2PairTerm]
  rw [Equiv.symm_apply_apply]
  have hne : (⟨2 * k.1, by omega⟩ : Fin (n + 1)) ≠ ⟨2 * k.1 + 1, by omega⟩ := by
    intro h; simp [Fin.ext_iff] at h
  by_cases h0 : j = ⟨2 * k.1, by omega⟩
  · subst h0; simp [hne]
  · by_cases h1 : j = ⟨2 * k.1 + 1, by omega⟩
    · subst h1; simp [hne.symm]
    · simp [h0, h1]
private lemma wps2PairTerm_apply_X_pow (k j : Fin (m + 1)) :
    (wps2PairTerm hnm hω hξ hd hζ k).toDerivation
      ((MvPolynomial.X (R := ℂ) (weightedProjectiveRayEquiv hω ⟨2 * j.1, by omega⟩)) ^
          d ⟨2 * j.1, by omega⟩ +
        (MvPolynomial.X (R := ℂ) (weightedProjectiveRayEquiv hω ⟨2 * j.1 + 1, by omega⟩)) ^
          d ⟨2 * j.1 + 1, by omega⟩) = 0 := by
  classical
  rw [toDerivation_wps2PairTerm, map_add, sub_apply, sub_apply, smul_apply, smul_apply,
    smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    pderiv_X_pow, pderiv_X_pow, pderiv_X_pow, pderiv_X_pow]
  simp only [(weightedProjectiveRayEquiv hω).injective.eq_iff, Fin.ext_iff]
  by_cases hjk : j = k
  · subst hjk; simp only [↓reduceIte, show ¬ (2 * j.1 = 2 * j.1 + 1) by omega,
      show ¬ (2 * j.1 + 1 = 2 * j.1) by omega, mul_zero, sub_zero, zero_sub, Algebra.smul_def,
      MvPolynomial.algebraMap_eq]; ring
  · have hkj : j.1 ≠ k.1 := fun h ↦ hjk (Fin.ext h)
    simp [show ¬ (2 * j.1 = 2 * k.1) by omega, show ¬ (2 * j.1 = 2 * k.1 + 1) by omega,
      show ¬ (2 * j.1 + 1 = 2 * k.1) by omega]
private lemma wps2Sum_notMem_radialModule :
    (∑ k : Fin (m + 1), wps2PairTerm hnm hω hξ hd hζ k).toDerivation ∉
      (weightedProjectiveFan hω).radialModule ℂ := by
  intro hmem
  let z : (weightedProjectiveFan hω).Ray → ℂ :=
    fun r ↦ if r = weightedProjectiveRayEquiv hω 0 then 0 else 1
  have hrad := eval_apply_X_eq_zero_of_mem_radialModule hmem
    (ρ := weightedProjectiveRayEquiv hω 0) (z := z) (by simp [z])
  rw [QuasiHomogeneousVectorField.toDerivation_X, sum_coeff_qhvf,
    Finset.sum_eq_single (0 : Fin (m + 1))] at hrad
  · dsimp only [wps2PairTerm] at hrad; rw [Equiv.symm_apply_apply] at hrad
    have h00 : (⟨2 * (0 : Fin (m + 1)).1, by omega⟩ : Fin (n + 1)) = 0 := by simp
    have h11 : (⟨2 * (0 : Fin (m + 1)).1 + 1, by omega⟩ : Fin (n + 1)) = ⟨1, by omega⟩ := by simp
    rw [h00, h11] at hrad; simp only [↓reduceIte] at hrad
    have hz1 : z (weightedProjectiveRayEquiv hω ⟨1, by omega⟩) = 1 := by
      have hne := (weightedProjectiveRayEquiv hω).injective.ne (show (⟨1, by omega⟩ : Fin (n + 1))
        ≠ 0 by intro h; simp only [Fin.ext_iff, Fin.val_zero] at h; omega)
      simp [z, hne]
    simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul, MvPolynomial.eval_C,
      map_pow, MvPolynomial.eval_X, hz1, one_pow, mul_one] at hrad
    exact Nat.cast_ne_zero.2 (by have := hd ⟨1, by omega⟩; omega) hrad
  · intro k _ hk0; dsimp only [wps2PairTerm]; rw [Equiv.symm_apply_apply]
    have hk : k.1 ≠ 0 := fun h ↦ hk0 (Fin.ext h)
    simp [show (0 : Fin (n + 1)) ≠ ⟨2 * k.1, by omega⟩ by
      intro h; simp only [Fin.ext_iff, Fin.val_zero] at h; omega,
      show (0 : Fin (n + 1)) ≠ ⟨2 * k.1 + 1, by omega⟩ by
        intro h; simp only [Fin.ext_iff, Fin.val_zero] at h; omega]
  · intro hnot; exact (hnot (Finset.mem_univ 0)).elim
end Wps2SharedVec

private lemma wps2_sharpness_aux {n m : ℕ} (hnm : 2 * m + 1 ≤ n) {ω : Fin (n + 1) → ℕ} {ξ : ℕ}
    (hω : IsWellFormedWeights ω)
    (hξ : ∀ j : Fin (m + 1), ω ⟨2 * j.1, by omega⟩ + ω ⟨2 * j.1 + 1, by omega⟩ = ξ) (ζ : ℕ) :
    weightedProjectiveClassGroupEquiv hω ((weightedProjectiveClassGroupEquiv hω).symm (ζ : ℤ)) -
        weightedProjectiveClassGroupEquiv hω
          ((weightedProjectiveClassGroupEquiv hω).symm ((ζ : ℤ) - (ξ : ℤ))) = (ξ : ℤ) ∧
      (ξ : ℤ) ≤ (Finset.univ.filter fun p : Fin (n + 1) × Fin (n + 1) ↦ p.1 < p.2).sup'
        (orderedPairs_nonempty_of_two_le (by omega)) (fun p ↦ (ω p.1 : ℤ) + (ω p.2 : ℤ)) ∧
      ((∀ i j, ω i = ω j) →
        (ξ : ℤ) = (Finset.univ.filter fun p : Fin (n + 1) × Fin (n + 1) ↦ p.1 < p.2).sup'
          (orderedPairs_nonempty_of_two_le (by omega)) (fun p ↦ (ω p.1 : ℤ) + (ω p.2 : ℤ))) := by
  have hdiff : weightedProjectiveClassGroupEquiv hω
      ((weightedProjectiveClassGroupEquiv hω).symm (ζ : ℤ)) - weightedProjectiveClassGroupEquiv hω
        ((weightedProjectiveClassGroupEquiv hω).symm ((ζ : ℤ) - (ξ : ℤ))) = (ξ : ℤ) := by
    simp only [AddEquiv.apply_symm_apply]; ring
  have h0 : (⟨2 * (0 : Fin (m + 1)).1, by omega⟩ : Fin (n + 1)) = ⟨0, by omega⟩ := by simp
  have h1 : (⟨2 * (0 : Fin (m + 1)).1 + 1, by omega⟩ : Fin (n + 1)) = ⟨1, by omega⟩ := by simp
  have hξ0 : (ω ⟨0, by omega⟩ : ℤ) + (ω ⟨1, by omega⟩ : ℤ) = (ξ : ℤ) := by
    have h := hξ 0; rw [h0, h1] at h; exact_mod_cast h
  have hle : (ξ : ℤ) ≤ (Finset.univ.filter fun p : Fin (n + 1) × Fin (n + 1) ↦ p.1 < p.2).sup'
      (orderedPairs_nonempty_of_two_le (by omega)) (fun p ↦ (ω p.1 : ℤ) + (ω p.2 : ℤ)) := by
    rw [← hξ0]; let p₀ : Fin (n + 1) × Fin (n + 1) := (⟨0, by omega⟩, ⟨1, by omega⟩)
    exact Finset.le_sup' (s := Finset.univ.filter fun p : Fin (n + 1) × Fin (n + 1) ↦ p.1 < p.2)
      (f := fun p ↦ (ω p.1 : ℤ) + (ω p.2 : ℤ)) (b := p₀)
      (Finset.mem_filter.2 ⟨Finset.mem_univ p₀, Fin.mk_lt_mk.2 (by omega)⟩)
  refine ⟨hdiff, hle, fun heq ↦ le_antisymm hle (Finset.sup'_le _ _ fun p _ ↦ ?_)⟩
  rw [heq p.1 ⟨0, by omega⟩, heq p.2 ⟨1, by omega⟩, hξ0]
private lemma finPairBoolEquiv_sum {m : ℕ} {M : Type*} [AddCommMonoid M]
    (F : Fin (2 * m + 2) → M) : (∑ l : Fin (2 * m + 2), F l) =
      ∑ k : Fin (m + 1), (F ⟨2 * k.1, by omega⟩ + F ⟨2 * k.1 + 1, by omega⟩) := by
  let e : Fin (m + 1) × Bool ≃ Fin (2 * m + 2) :=
    { toFun := fun ⟨k, b⟩ ↦ if b then ⟨2 * k.1 + 1, by omega⟩ else ⟨2 * k.1, by omega⟩
      invFun := fun l ↦ (⟨l.1 / 2, by omega⟩, l.1 % 2 == 1)
      left_inv := fun ⟨k, b⟩ ↦ by
        cases b
        · exact Prod.ext (Fin.ext (by dsimp; omega)) (beq_false_of_ne (by dsimp; omega))
        · exact Prod.ext (Fin.ext (by dsimp; omega)) (beq_iff_eq.2 (by dsimp; omega))
      right_inv := fun l ↦ by
        dsimp; by_cases h : l.1 % 2 = 1
        · rw [beq_iff_eq.2 h]; exact Fin.ext (by dsimp; omega)
        · rw [beq_false_of_ne h]; exact Fin.ext (by dsimp; omega) }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [Fintype.sum_bool, add_comm]; rfl

/-! ### 3. Sharpness Families on Weighted Projective Spaces (Odd and Even Dimensions) -/

/-- Odd-dimensional invariant pencil `∑_{k=0}^m c_k (z_{2k}^{d_{2k}} + z_{2k+1}^{d_{2k+1}})`. -/
noncomputable def wps2OddPoly {m : ℕ} {ω : Fin (2 * m + 2) → ℕ} (hω : IsWellFormedWeights ω)
    (d : Fin (2 * m + 2) → ℕ) (c : Fin (m + 1) → ℂ) : (weightedProjectiveFan hω).CoxRing ℂ :=
  ∑ k : Fin (m + 1), c k •
    ((MvPolynomial.X (R := ℂ) (weightedProjectiveRayEquiv hω ⟨2 * k.1, by omega⟩)) ^
        d ⟨2 * k.1, by omega⟩ +
      (MvPolynomial.X (R := ℂ) (weightedProjectiveRayEquiv hω ⟨2 * k.1 + 1, by omega⟩)) ^
        d ⟨2 * k.1 + 1, by omega⟩)
/-- Definitional unfolding of `wps2OddPoly`. -/
theorem wps2OddPoly_def {m : ℕ} {ω : Fin (2 * m + 2) → ℕ} (hω : IsWellFormedWeights ω)
    (d : Fin (2 * m + 2) → ℕ) (c : Fin (m + 1) → ℂ) : wps2OddPoly hω d c = ∑ k : Fin (m + 1), c k •
      ((MvPolynomial.X (R := ℂ) (weightedProjectiveRayEquiv hω ⟨2 * k.1, by omega⟩)) ^
          d ⟨2 * k.1, by omega⟩ +
        (MvPolynomial.X (R := ℂ) (weightedProjectiveRayEquiv hω ⟨2 * k.1 + 1, by omega⟩)) ^
          d ⟨2 * k.1 + 1, by omega⟩) := (rfl)
private lemma wps2OddPoly_eq_fermatCoxPoly {m : ℕ} {ω : Fin (2 * m + 2) → ℕ}
    (hω : IsWellFormedWeights ω) (d : Fin (2 * m + 2) → ℕ) (c : Fin (m + 1) → ℂ) :
    wps2OddPoly hω d c =
      fermatCoxPoly (weightedProjectiveRayEquiv hω) (fun l ↦ c ⟨l.1 / 2, by omega⟩) d := by
  rw [wps2OddPoly_def, fermatCoxPoly, finPairBoolEquiv_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk0 : (⟨(2 * k.1) / 2, by omega⟩ : Fin (m + 1)) = k := Fin.ext (by dsimp; omega)
  have hk1 : (⟨(2 * k.1 + 1) / 2, by omega⟩ : Fin (m + 1)) = k := Fin.ext (by dsimp; omega)
  rw [hk0, hk1, smul_add]

section OddVec
variable {m : ℕ} {ω d : Fin (2 * m + 2) → ℕ} {ξ ζ : ℕ} (hω : IsWellFormedWeights ω)
  (hξ : ∀ j : Fin (m + 1), ω ⟨2 * j.1, by omega⟩ + ω ⟨2 * j.1 + 1, by omega⟩ = ξ)
  (hd : ∀ k : Fin (2 * m + 2), 1 ≤ d k) (hζ : ∀ k : Fin (2 * m + 2), ω k * d k = ζ)
include hω hξ hd hζ
/-- Odd-dimensional sharpness vector field of weighted degree `ζ - ξ` on `ℙ(ω₀, …, ω_{2m+1})`. -/
noncomputable def wps2OddVectorField : QuasiHomogeneousVectorField (weightedProjectiveFan hω)
    ((weightedProjectiveClassGroupEquiv hω).symm ((ζ : ℤ) - (ξ : ℤ))) :=
  ∑ k : Fin (m + 1), wps2PairTerm (n := 2 * m + 1) le_rfl hω hξ hd hζ k
/-- Underlying derivation of `wps2OddVectorField`. -/
theorem toDerivation_wps2OddVectorField :
    (wps2OddVectorField hω hξ hd hζ).toDerivation = ∑ k : Fin (m + 1),
      (((d ⟨2 * k.1 + 1, by omega⟩ : ℂ) •
          (MvPolynomial.X (R := ℂ) (weightedProjectiveRayEquiv hω ⟨2 * k.1 + 1, by omega⟩)) ^
            (d ⟨2 * k.1 + 1, by omega⟩ - 1)) •
        MvPolynomial.pderiv (R := ℂ) (weightedProjectiveRayEquiv hω ⟨2 * k.1, by omega⟩) -
      ((d ⟨2 * k.1, by omega⟩ : ℂ) •
          (MvPolynomial.X (R := ℂ) (weightedProjectiveRayEquiv hω ⟨2 * k.1, by omega⟩)) ^
            (d ⟨2 * k.1, by omega⟩ - 1)) •
        MvPolynomial.pderiv (R := ℂ) (weightedProjectiveRayEquiv hω ⟨2 * k.1 + 1, by omega⟩)) := by
  rw [wps2OddVectorField, toDerivation_sum]
  exact Finset.sum_congr rfl fun k _ ↦ toDerivation_wps2PairTerm le_rfl hω hξ hd hζ k
/-- `wps2OddVectorField` annihilates `wps2OddPoly hω d c` identically. -/
@[simp] theorem wps2Odd_toDerivation_apply_poly (c : Fin (m + 1) → ℂ) :
    (wps2OddVectorField hω hξ hd hζ).toDerivation (wps2OddPoly hω d c) = 0 := by
  rw [wps2OddVectorField, toDerivation_sum, wps2OddPoly_def, derivation_sum_apply_poly]
  refine Finset.sum_eq_zero fun k _ ↦ ?_; rw [map_sum]
  exact Finset.sum_eq_zero fun j _ ↦ by
    rw [Derivation.map_smul, wps2PairTerm_apply_X_pow, smul_zero]
/-- Every member of `wps2OddPoly hω d c` is invariant under `wps2OddVectorField`. -/
theorem wps2Odd_invariant (c : Fin (m + 1) → ℂ) : IsFoliationInvariantHypersurface
    (weightedProjectiveFan hω) (wps2OddVectorField hω hξ hd hζ) (wps2OddPoly hω d c) :=
  (isFoliationInvariantHypersurface_def _ _ _).2 ⟨0, by simp⟩
/-- `wps2OddVectorField` does not lie in `(weightedProjectiveFan hω).radialModule ℂ`. -/
theorem wps2Odd_notMem_radialModule :
    (wps2OddVectorField hω hξ hd hζ).toDerivation ∉ (weightedProjectiveFan hω).radialModule ℂ :=
  wps2Sum_notMem_radialModule (n := 2 * m + 1) le_rfl hω hξ hd hζ
end OddVec

/-- `wps2OddPoly hω d c` is Cox-homogeneous of weighted degree `ζ`. -/
theorem wps2Odd_mem_coxHomogeneousSubmodule {m : ℕ} {ω d : Fin (2 * m + 2) → ℕ} {ζ : ℕ}
    (hω : IsWellFormedWeights ω) (hζ : ∀ k : Fin (2 * m + 2), ω k * d k = ζ)
    (c : Fin (m + 1) → ℂ) : wps2OddPoly hω d c ∈
      (weightedProjectiveFan hω).coxHomogeneousSubmodule ℂ
        ((weightedProjectiveClassGroupEquiv hω).symm (ζ : ℤ)) := by
  rw [wps2OddPoly_eq_fermatCoxPoly]
  refine Submodule.sum_mem _ fun l _ ↦ Submodule.smul_mem _ _
    (X_pow_mem_wp_hom (n := 2 * m + 1) hω l (d l) ?_)
  rw [AddEquiv.apply_symm_apply]; exact_mod_cast (hζ l).symm
section OddSmooth
variable {m : ℕ} {ω d : Fin (2 * m + 2) → ℕ} (hω : IsWellFormedWeights ω)
  (hd : ∀ k : Fin (2 * m + 2), 1 ≤ d k) {c : Fin (m + 1) → ℂ} (hc : ∀ k, c k ≠ 0)
include hω hd hc
/-- When `∀ k, c k ≠ 0`, `wps2OddPoly hω d c` is non-constant. -/
theorem wps2Odd_notMem_range_C :
    wps2OddPoly hω d c ∉ Set.range (MvPolynomial.C : ℂ → (weightedProjectiveFan hω).CoxRing ℂ) :=
  wps2OddPoly_eq_fermatCoxPoly hω d c ▸ fermatCoxPoly_notMem_range_C (by omega) _ (fun _ ↦ hc _) hd
/-- When `∀ k, c k ≠ 0`, `wps2OddPoly hω d c` defines a strongly quasi-smooth hypersurface. -/
theorem wps2Odd_isStronglyQuasiSmooth :
    IsStronglyQuasiSmoothHypersurface (weightedProjectiveFan hω) (wps2OddPoly hω d c) :=
  wps2OddPoly_eq_fermatCoxPoly hω d c ▸ fermatCoxPoly_isStronglyQuasiSmooth _ (fun _ ↦ hc _) hd
/-- When `∀ k, c k ≠ 0`, `wps2OddPoly hω d c` defines a quasi-smooth hypersurface on `ℙ(ω)`. -/
theorem wps2Odd_isQuasiSmooth :
    IsQuasiSmoothHypersurface (weightedProjectiveFan hω) (wps2OddPoly hω d c) :=
  (isQuasiSmoothHypersurface_weightedProjective_iff hω _).2
    (wps2Odd_isStronglyQuasiSmooth hω hd hc)
end OddSmooth
/-- **Odd-Dimensional Sharpness Identity and Bound**: `deg(V_c) - deg(ℱ) = ξ ≤ max_{i < j}(ω_i +
ω_j)`, with equality whenever all weights `ω_i` are equal. -/
theorem wps2Odd_sharpness {m : ℕ} {ω : Fin (2 * m + 2) → ℕ} {ξ : ℕ} (hω : IsWellFormedWeights ω)
    (hξ : ∀ j : Fin (m + 1), ω ⟨2 * j.1, by omega⟩ + ω ⟨2 * j.1 + 1, by omega⟩ = ξ) (ζ : ℕ) :
    weightedProjectiveClassGroupEquiv hω ((weightedProjectiveClassGroupEquiv hω).symm (ζ : ℤ)) -
        weightedProjectiveClassGroupEquiv hω
          ((weightedProjectiveClassGroupEquiv hω).symm ((ζ : ℤ) - (ξ : ℤ))) = (ξ : ℤ) ∧
      (ξ : ℤ) ≤ (Finset.univ.filter fun p : Fin (2 * m + 2) × Fin (2 * m + 2) ↦ p.1 < p.2).sup'
        (orderedPairs_nonempty_of_two_le (by omega)) (fun p ↦ (ω p.1 : ℤ) + (ω p.2 : ℤ)) ∧
      ((∀ i j, ω i = ω j) →
        (ξ : ℤ) = (Finset.univ.filter fun p : Fin (2 * m + 2) × Fin (2 * m + 2) ↦ p.1 < p.2).sup'
          (orderedPairs_nonempty_of_two_le (by omega)) (fun p ↦ (ω p.1 : ℤ) + (ω p.2 : ℤ))) :=
  wps2_sharpness_aux (n := 2 * m + 1) le_rfl hω hξ ζ
/-- **Concrete Unconditional Sharpness Instantiation** on `ℙ^{2m+1} = ℙ(1, …, 1)` with `d_k = 2`
and `c_k = 1`, verifying all hypotheses of `weightedProjective_poincare` with equality. -/
theorem wps2Odd_stdProj_sharpness (m : ℕ) :
    let hω := IsWellFormedWeights.stdProj (n := 2 * m + 1) (by omega)
    let f := wps2OddPoly hω (fun _ ↦ 2) (fun _ ↦ 1)
    let X := wps2OddVectorField (d := fun _ ↦ 2) (ξ := 2) (ζ := 2) hω (fun _ ↦ rfl)
      (fun _ ↦ by omega) (fun _ ↦ rfl)
    f ∈ (weightedProjectiveFan hω).coxHomogeneousSubmodule ℂ
        ((weightedProjectiveClassGroupEquiv hω).symm 2) ∧
      f ∉ Set.range (MvPolynomial.C : ℂ → (weightedProjectiveFan hω).CoxRing ℂ) ∧
      IsQuasiSmoothHypersurface (weightedProjectiveFan hω) f ∧
      IsFoliationInvariantHypersurface (weightedProjectiveFan hω) X f ∧
      X.toDerivation ∉ (weightedProjectiveFan hω).radialModule ℂ ∧
      weightedProjectiveClassGroupEquiv hω ((weightedProjectiveClassGroupEquiv hω).symm 2) =
        weightedProjectiveClassGroupEquiv hω
            ((weightedProjectiveClassGroupEquiv hω).symm ((2 : ℤ) - (2 : ℤ))) +
          (Finset.univ.filter fun p : Fin (2 * m + 2) × Fin (2 * m + 2) ↦ p.1 < p.2).sup'
            (orderedPairs_nonempty_of_two_le (by omega)) (fun _ ↦ (1 : ℤ) + (1 : ℤ)) := by
  dsimp only; let hω := IsWellFormedWeights.stdProj (n := 2 * m + 1) (by omega)
  have hd : ∀ k : Fin (2 * m + 2), 1 ≤ (fun _ : Fin (2 * m + 2) ↦ 2) k := fun _ ↦ by dsimp; omega
  have hc : ∀ k : Fin (m + 1), (fun _ : Fin (m + 1) ↦ (1 : ℂ)) k ≠ 0 := fun _ ↦ one_ne_zero
  obtain ⟨_, _, heq⟩ := wps2Odd_sharpness (ξ := 2) hω (fun _ ↦ rfl) 2
  refine ⟨wps2Odd_mem_coxHomogeneousSubmodule hω (fun _ ↦ rfl) _,
    wps2Odd_notMem_range_C hω hd hc, wps2Odd_isQuasiSmooth hω hd hc,
    wps2Odd_invariant hω (fun _ ↦ rfl) hd (fun _ ↦ rfl) _,
    wps2Odd_notMem_radialModule hω (fun _ ↦ rfl) hd (fun _ ↦ rfl), ?_⟩
  have hS := heq fun _ _ ↦ rfl; push_cast at hS
  rw [AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply, sub_self, zero_add]; exact hS

/-- Even-dimensional invariant family
`(∑_{k=0}^m c_k (z_{2k}^{d_{2k}} + z_{2k+1}^{d_{2k+1}})) + c_{m+1} z_{2m+2}^{d_{2m+2}}`. -/
noncomputable def wps2EvenPoly {m : ℕ} {ω : Fin (2 * m + 3) → ℕ} (hω : IsWellFormedWeights ω)
    (d : Fin (2 * m + 3) → ℕ) (c : Fin (m + 2) → ℂ) : (weightedProjectiveFan hω).CoxRing ℂ :=
  (∑ k : Fin (m + 1), c k.castSucc •
    ((MvPolynomial.X (R := ℂ) (weightedProjectiveRayEquiv hω ⟨2 * k.1, by omega⟩)) ^
        d ⟨2 * k.1, by omega⟩ +
      (MvPolynomial.X (R := ℂ) (weightedProjectiveRayEquiv hω ⟨2 * k.1 + 1, by omega⟩)) ^
        d ⟨2 * k.1 + 1, by omega⟩)) + c (Fin.last (m + 1)) •
      (MvPolynomial.X (R := ℂ) (weightedProjectiveRayEquiv hω ⟨2 * m + 2, by omega⟩)) ^
        d ⟨2 * m + 2, by omega⟩
/-- Definitional unfolding of `wps2EvenPoly`. -/
theorem wps2EvenPoly_def {m : ℕ} {ω : Fin (2 * m + 3) → ℕ} (hω : IsWellFormedWeights ω)
    (d : Fin (2 * m + 3) → ℕ) (c : Fin (m + 2) → ℂ) : wps2EvenPoly hω d c =
      (∑ k : Fin (m + 1), c k.castSucc •
        ((MvPolynomial.X (R := ℂ) (weightedProjectiveRayEquiv hω ⟨2 * k.1, by omega⟩)) ^
            d ⟨2 * k.1, by omega⟩ +
          (MvPolynomial.X (R := ℂ) (weightedProjectiveRayEquiv hω ⟨2 * k.1 + 1, by omega⟩)) ^
            d ⟨2 * k.1 + 1, by omega⟩)) + c (Fin.last (m + 1)) •
          (MvPolynomial.X (R := ℂ) (weightedProjectiveRayEquiv hω ⟨2 * m + 2, by omega⟩)) ^
            d ⟨2 * m + 2, by omega⟩ := (rfl)
private lemma wps2EvenPoly_eq_fermatCoxPoly {m : ℕ} {ω : Fin (2 * m + 3) → ℕ}
    (hω : IsWellFormedWeights ω) (d : Fin (2 * m + 3) → ℕ) (c : Fin (m + 2) → ℂ) :
    wps2EvenPoly hω d c =
      fermatCoxPoly (weightedProjectiveRayEquiv hω) (fun l ↦ c ⟨l.1 / 2, by omega⟩) d := by
  symm; rw [fermatCoxPoly, Fin.sum_univ_castSucc, finPairBoolEquiv_sum, wps2EvenPoly_def]; congr 1
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk0 : (⟨(2 * k.1) / 2, by omega⟩ : Fin (m + 2)) = k.castSucc := Fin.ext (by dsimp; omega)
    have hk1 : (⟨(2 * k.1 + 1) / 2, by omega⟩ : Fin (m + 2)) = k.castSucc :=
      Fin.ext (by dsimp; omega)
    have hr0 : (⟨2 * k.1, by omega⟩ : Fin (2 * m + 2)).castSucc = ⟨2 * k.1, by omega⟩ := rfl
    have hr1 : (⟨2 * k.1 + 1, by omega⟩ : Fin (2 * m + 2)).castSucc = ⟨2 * k.1 + 1, by omega⟩ := rfl
    rw [hr0, hr1, hk0, hk1, smul_add]
  · have hlast : (⟨(2 * m + 2) / 2, by omega⟩ : Fin (m + 2)) = Fin.last (m + 1) :=
      Fin.ext (by dsimp [Fin.last]; omega)
    have hrlast : Fin.last (2 * m + 2) = (⟨2 * m + 2, by omega⟩ : Fin (2 * m + 3)) := rfl
    rw [hrlast, hlast]

section EvenVec
variable {m : ℕ} {ω d : Fin (2 * m + 3) → ℕ} {ξ ζ : ℕ} (hω : IsWellFormedWeights ω)
  (hξ : ∀ k : Fin (m + 1), ω ⟨2 * k.1, by omega⟩ + ω ⟨2 * k.1 + 1, by omega⟩ = ξ)
  (hd : ∀ k : Fin (2 * m + 3), 1 ≤ d k) (hζ : ∀ k : Fin (2 * m + 3), ω k * d k = ζ)
include hω hξ hd hζ
/-- Even-dimensional sharpness vector field on `ℙ(ω₀, …, ω_{2m+2})` with coeff `0` on `z_{2m+2}`. -/
noncomputable def wps2EvenVectorField : QuasiHomogeneousVectorField (weightedProjectiveFan hω)
    ((weightedProjectiveClassGroupEquiv hω).symm ((ζ : ℤ) - (ξ : ℤ))) :=
  ∑ k : Fin (m + 1), wps2PairTerm (n := 2 * m + 2) (by omega) hω hξ hd hζ k
/-- The last ray `⟨2 * m + 2, _⟩` has coefficient `0` in `wps2EvenVectorField`. -/
@[simp, grind =] theorem wps2EvenVectorField_coeff_last :
    (wps2EvenVectorField hω hξ hd hζ).coeff
      (weightedProjectiveRayEquiv hω ⟨2 * m + 2, by omega⟩) = 0 := by
  rw [wps2EvenVectorField, sum_coeff_qhvf]; refine Finset.sum_eq_zero fun k _ ↦ ?_
  dsimp only [wps2PairTerm]; rw [Equiv.symm_apply_apply]
  simp [show (⟨2 * m + 2, by omega⟩ : Fin (2 * m + 3)) ≠ ⟨2 * k.1, by omega⟩ by
    intro h; simp only [Fin.ext_iff] at h; omega,
    show (⟨2 * m + 2, by omega⟩ : Fin (2 * m + 3)) ≠ ⟨2 * k.1 + 1, by omega⟩ by
      intro h; simp only [Fin.ext_iff] at h; omega]
/-- `wps2EvenVectorField` annihilates `wps2EvenPoly hω d c` identically. -/
@[simp] theorem wps2Even_toDerivation_apply_poly (c : Fin (m + 2) → ℂ) :
    (wps2EvenVectorField hω hξ hd hζ).toDerivation (wps2EvenPoly hω d c) = 0 := by
  rw [wps2EvenPoly_def, map_add, Derivation.map_smul, Derivation.leibniz_pow,
    QuasiHomogeneousVectorField.toDerivation_X, wps2EvenVectorField_coeff_last, smul_zero,
    nsmul_zero, smul_zero, add_zero, wps2EvenVectorField, toDerivation_sum,
    derivation_sum_apply_poly]
  refine Finset.sum_eq_zero fun k _ ↦ ?_; rw [map_sum]
  exact Finset.sum_eq_zero fun j _ ↦ by
    rw [Derivation.map_smul, wps2PairTerm_apply_X_pow, smul_zero]
/-- Every member of `wps2EvenPoly hω d c` is invariant under `wps2EvenVectorField`. -/
theorem wps2Even_invariant (c : Fin (m + 2) → ℂ) : IsFoliationInvariantHypersurface
    (weightedProjectiveFan hω) (wps2EvenVectorField hω hξ hd hζ) (wps2EvenPoly hω d c) :=
  (isFoliationInvariantHypersurface_def _ _ _).2 ⟨0, by simp⟩
/-- `wps2EvenVectorField` does not lie in `(weightedProjectiveFan hω).radialModule ℂ`. -/
theorem wps2Even_notMem_radialModule :
    (wps2EvenVectorField hω hξ hd hζ).toDerivation ∉
      (weightedProjectiveFan hω).radialModule ℂ :=
  wps2Sum_notMem_radialModule (n := 2 * m + 2) (by omega) hω hξ hd hζ
end EvenVec

/-- `wps2EvenPoly hω d c` is Cox-homogeneous of weighted degree `ζ`. -/
theorem wps2Even_mem_coxHomogeneousSubmodule {m : ℕ} {ω d : Fin (2 * m + 3) → ℕ} {ζ : ℕ}
    (hω : IsWellFormedWeights ω) (hζ : ∀ k : Fin (2 * m + 3), ω k * d k = ζ)
    (c : Fin (m + 2) → ℂ) : wps2EvenPoly hω d c ∈
      (weightedProjectiveFan hω).coxHomogeneousSubmodule ℂ
        ((weightedProjectiveClassGroupEquiv hω).symm (ζ : ℤ)) := by
  rw [wps2EvenPoly_eq_fermatCoxPoly]
  refine Submodule.sum_mem _ fun l _ ↦ Submodule.smul_mem _ _
    (X_pow_mem_wp_hom (n := 2 * m + 2) hω l (d l) ?_)
  rw [AddEquiv.apply_symm_apply]; exact_mod_cast (hζ l).symm
section EvenSmooth
variable {m : ℕ} {ω d : Fin (2 * m + 3) → ℕ} (hω : IsWellFormedWeights ω)
  (hd : ∀ k : Fin (2 * m + 3), 1 ≤ d k) {c : Fin (m + 2) → ℂ} (hc : ∀ k, c k ≠ 0)
include hω hd hc
/-- When `∀ k, c k ≠ 0`, `wps2EvenPoly hω d c` is non-constant. -/
theorem wps2Even_notMem_range_C :
    wps2EvenPoly hω d c ∉ Set.range (MvPolynomial.C : ℂ → (weightedProjectiveFan hω).CoxRing ℂ) :=
  wps2EvenPoly_eq_fermatCoxPoly hω d c ▸ fermatCoxPoly_notMem_range_C (by omega) _ (fun _ ↦ hc _) hd
/-- When `∀ k, c k ≠ 0`, `wps2EvenPoly hω d c` defines a strongly quasi-smooth hypersurface. -/
theorem wps2Even_isStronglyQuasiSmooth :
    IsStronglyQuasiSmoothHypersurface (weightedProjectiveFan hω) (wps2EvenPoly hω d c) :=
  wps2EvenPoly_eq_fermatCoxPoly hω d c ▸ fermatCoxPoly_isStronglyQuasiSmooth _ (fun _ ↦ hc _) hd
/-- When `∀ k, c k ≠ 0`, `wps2EvenPoly hω d c` defines a quasi-smooth hypersurface on `ℙ(ω)`. -/
theorem wps2Even_isQuasiSmooth :
    IsQuasiSmoothHypersurface (weightedProjectiveFan hω) (wps2EvenPoly hω d c) :=
  (isQuasiSmoothHypersurface_weightedProjective_iff hω _).2
    (wps2Even_isStronglyQuasiSmooth hω hd hc)
end EvenSmooth
/-- **Even-Dimensional Sharpness Identity and Bound**: `deg(V_c) - deg(ℱ) = ξ ≤ max_{i < j}(ω_i +
ω_j)`, with equality whenever all weights `ω_i` are equal. -/
theorem wps2Even_sharpness {m : ℕ} {ω : Fin (2 * m + 3) → ℕ} {ξ : ℕ} (hω : IsWellFormedWeights ω)
    (hξ : ∀ k : Fin (m + 1), ω ⟨2 * k.1, by omega⟩ + ω ⟨2 * k.1 + 1, by omega⟩ = ξ) (ζ : ℕ) :
    weightedProjectiveClassGroupEquiv hω ((weightedProjectiveClassGroupEquiv hω).symm (ζ : ℤ)) -
        weightedProjectiveClassGroupEquiv hω
          ((weightedProjectiveClassGroupEquiv hω).symm ((ζ : ℤ) - (ξ : ℤ))) = (ξ : ℤ) ∧
      (ξ : ℤ) ≤ (Finset.univ.filter fun p : Fin (2 * m + 3) × Fin (2 * m + 3) ↦ p.1 < p.2).sup'
        (orderedPairs_nonempty_of_two_le (by omega)) (fun p ↦ (ω p.1 : ℤ) + (ω p.2 : ℤ)) ∧
      ((∀ i j, ω i = ω j) →
        (ξ : ℤ) = (Finset.univ.filter fun p : Fin (2 * m + 3) × Fin (2 * m + 3) ↦ p.1 < p.2).sup'
          (orderedPairs_nonempty_of_two_le (by omega)) (fun p ↦ (ω p.1 : ℤ) + (ω p.2 : ℤ))) :=
  wps2_sharpness_aux (n := 2 * m + 2) (by omega) hω hξ ζ

/-! ### 4. Poincaré Problem on Multiprojective Spaces -/

private lemma multiprojective_coxRayWeight_le_one {r : ℕ} {dims : Fin r → ℕ}
    (hdims : ∀ k, 1 ≤ dims k) (ρ : (multiprojectiveFan dims).Ray) (k : Fin r) :
    multiprojectiveClassGroupEquiv hdims ((multiprojectiveFan dims).coxRayWeight ρ) k ≤ 1 := by
  classical
  obtain ⟨⟨k', j'⟩, rfl⟩ := (multiprojectiveRayEquiv hdims).surjective ρ
  rw [multiprojectiveClassGroupEquiv_coxRayWeight, Pi.single_apply]; split_ifs <;> omega

/-- **Poincaré Bound on Multiprojective Spaces**: for any non-constant strongly quasi-smooth
invariant hypersurface `{f = 0}` on `ℙ^{n₁} × ⋯ × ℙ^{nᵣ}` and `X` not in `radialModule ℂ`,
`deg(f)_k ≤ deg(X)_k + 2` for every factor `k : Fin r`. -/
theorem multiprojective_poincare {r : ℕ} {dims : Fin r → ℕ} (hdims : ∀ k, 1 ≤ dims k)
    {α δ : (multiprojectiveFan dims).ToricClassGroup} {f : (multiprojectiveFan dims).CoxRing ℂ}
    (hhom : f ∈ (multiprojectiveFan dims).coxHomogeneousSubmodule ℂ α)
    (hf_nc : f ∉ Set.range (MvPolynomial.C : ℂ → (multiprojectiveFan dims).CoxRing ℂ))
    (hf : IsStronglyQuasiSmoothHypersurface (multiprojectiveFan dims) f)
    {X : QuasiHomogeneousVectorField (multiprojectiveFan dims) δ}
    (hinv : IsFoliationInvariantHypersurface (multiprojectiveFan dims) X f)
    (hX : X.toDerivation ∉ (multiprojectiveFan dims).radialModule ℂ) : ∀ k : Fin r,
      multiprojectiveClassGroupEquiv hdims α k ≤ multiprojectiveClassGroupEquiv hdims δ k + 2 := by
  let _ := Fintype.ofFinite (multiprojectiveFan dims).Ray
  let ρ := (Fintype.equivFin (multiprojectiveFan dims).Ray).symm
  obtain ⟨j₁, j₂, _, hpair⟩ := poincare_problem_one_pair (isComplete_multiprojectiveFan dims) ρ
    hhom hf_nc hf hinv hX
  intro k
  let degCoord : (multiprojectiveFan dims).ToricClassGroup →+ ℤ :=
    (Pi.evalAddMonoidHom (fun _ : Fin r ↦ ℤ) k).comp
      (multiprojectiveClassGroupEquiv hdims).toAddMonoidHom
  have hbound := hpair degCoord (fun _ _ hP hP0 ↦ multiprojective_degree_nonneg hdims k hP hP0)
  change multiprojectiveClassGroupEquiv hdims α k ≤ multiprojectiveClassGroupEquiv hdims δ k +
    multiprojectiveClassGroupEquiv hdims ((multiprojectiveFan dims).coxRayWeight (ρ j₁)) k +
    multiprojectiveClassGroupEquiv hdims ((multiprojectiveFan dims).coxRayWeight (ρ j₂)) k at hbound
  linarith [multiprojective_coxRayWeight_le_one hdims (ρ j₁) k,
    multiprojective_coxRayWeight_le_one hdims (ρ j₂) k]

/-- **Poincaré Bound on Multiprojective Spaces (foliation form)** for a nontrivial
`ℱ : ToricFoliation (multiprojectiveFan dims) δ`. -/
theorem multiprojective_poincare_foliation {r : ℕ} {dims : Fin r → ℕ} (hdims : ∀ k, 1 ≤ dims k)
    {α δ : (multiprojectiveFan dims).ToricClassGroup} {f : (multiprojectiveFan dims).CoxRing ℂ}
    (hhom : f ∈ (multiprojectiveFan dims).coxHomogeneousSubmodule ℂ α)
    (hf_nc : f ∉ Set.range (MvPolynomial.C : ℂ → (multiprojectiveFan dims).CoxRing ℂ))
    (hf : IsStronglyQuasiSmoothHypersurface (multiprojectiveFan dims) f)
    (ℱ : ToricFoliation (multiprojectiveFan dims) δ) (hℱ : ℱ.IsNontrivial)
    (hinv : IsFoliationInvariantByFoliation (multiprojectiveFan dims) ℱ f) : ∀ k : Fin r,
      multiprojectiveClassGroupEquiv hdims α k ≤ multiprojectiveClassGroupEquiv hdims δ k + 2 := by
  obtain ⟨X, hXℱ, hX⟩ := (ToricFoliation.isNontrivial_def ℱ).1 hℱ
  rw [← hXℱ, isFoliationInvariantByFoliation_mk_iff X hhom] at hinv
  exact multiprojective_poincare hdims hhom hf_nc hf hinv hX

/-! ### 5. Invariant Quadric Family on `ℙ^{2m+1} × ℙ^{2m+1}` -/

/-- Positivity of factor dimensions `1 ≤ 2 * m + 1` on `ℙ^{2m+1} × ℙ^{2m+1}`. -/
theorem ms2_one_le_dims (m : ℕ) : ∀ i : Fin 2, 1 ≤ (![2 * m + 1, 2 * m + 1] : Fin 2 → ℕ) i := by
  intro i; fin_cases i <;> simp
private lemma ms2_dim_eq (m : ℕ) (i : Fin 2) :
    (![2 * m + 1, 2 * m + 1] : Fin 2 → ℕ) i = 2 * m + 1 := by fin_cases i <;> rfl
/-- Coordinate index bijection `Fin (2 * m + 2) ≃ Option (Fin (2 * m + 1))`. -/
def ms2CoordEquiv (m : ℕ) : Fin (2 * m + 2) ≃ Option (Fin (2 * m + 1)) := finSuccEquiv (2 * m + 1)
/-- Definitional unfolding of `ms2CoordEquiv`. -/
theorem ms2CoordEquiv_def (m : ℕ) : ms2CoordEquiv m = finSuccEquiv (2 * m + 1) := (rfl)
/-- Action of `ms2CoordEquiv m` on `0`. -/
@[simp, grind =] theorem ms2CoordEquiv_zero (m : ℕ) : ms2CoordEquiv m 0 = none := finSuccEquiv_zero
/-- Action of `ms2CoordEquiv m` on `j.succ`. -/
@[simp, grind =] theorem ms2CoordEquiv_succ (m : ℕ) (j : Fin (2 * m + 1)) :
    ms2CoordEquiv m j.succ = some j := finSuccEquiv_succ j
/-- Homogeneous coordinate bijection `Fin 2 × Fin (2 * m + 2) ≃ Ray` for `ℙ^{2m+1} × ℙ^{2m+1}`. -/
noncomputable def ms2RayEquiv (m : ℕ) :
    Fin 2 × Fin (2 * m + 2) ≃ (multiprojectiveFan ![2 * m + 1, 2 * m + 1]).Ray :=
  (Equiv.sigmaEquivProd (Fin 2) (Fin (2 * m + 2))).symm.trans <|
    (Equiv.sigmaCongrRight fun i ↦
      (ms2CoordEquiv m).trans (Equiv.optionCongr (finCongr (ms2_dim_eq m i).symm))).trans
      (multiprojectiveRayEquiv (ms2_one_le_dims m))
private lemma ms2_coxRayWeight (m : ℕ) (i : Fin 2) (l : Fin (2 * m + 2)) :
    multiprojectiveClassGroupEquiv (ms2_one_le_dims m)
      ((multiprojectiveFan ![2 * m + 1, 2 * m + 1]).coxRayWeight (ms2RayEquiv m (i, l))) =
      Pi.single i 1 := by
  dsimp [ms2RayEquiv]; exact multiprojectiveClassGroupEquiv_coxRayWeight (ms2_one_le_dims m) i _
private lemma ms2_X_mem_homogeneous (m : ℕ) (i : Fin 2) (l : Fin (2 * m + 2)) :
    (MvPolynomial.X (ms2RayEquiv m (i, l)) :
      (multiprojectiveFan ![2 * m + 1, 2 * m + 1]).CoxRing ℂ) ∈
        (multiprojectiveFan ![2 * m + 1, 2 * m + 1]).coxHomogeneousSubmodule ℂ
          ((multiprojectiveFan ![2 * m + 1, 2 * m + 1]).coxRayWeight (ms2RayEquiv m (i, l))) := by
  rw [Fan.coxRayWeight_apply]
  exact (multiprojectiveFan ![2 * m + 1, 2 * m + 1]).X_mem_coxHomogeneousSubmodule ℂ _
/-- The invariant quadric polynomial `∑_{l=0}^{2m+1} z_{0,l} z_{1,l}` on `ℙ^{2m+1} × ℙ^{2m+1}`. -/
noncomputable def ms2QuadricPoly (m : ℕ) :
    (multiprojectiveFan ![2 * m + 1, 2 * m + 1]).CoxRing ℂ :=
  ∑ l : Fin (2 * m + 2),
    MvPolynomial.X (ms2RayEquiv m (0, l)) * MvPolynomial.X (ms2RayEquiv m (1, l))
/-- Definitional unfolding of `ms2QuadricPoly m`. -/
theorem ms2QuadricPoly_def (m : ℕ) : ms2QuadricPoly m = ∑ l : Fin (2 * m + 2),
    MvPolynomial.X (ms2RayEquiv m (0, l)) * MvPolynomial.X (ms2RayEquiv m (1, l)) := (rfl)
private lemma pderiv_ms2QuadricPoly (m : ℕ) (i : Fin 2) (l₀ : Fin (2 * m + 2)) :
    MvPolynomial.pderiv (ms2RayEquiv m (i, l₀)) (ms2QuadricPoly m) =
      MvPolynomial.X (ms2RayEquiv m (i.rev, l₀)) := by
  classical
  rw [ms2QuadricPoly_def, map_sum, Finset.sum_eq_single l₀]
  · simp only [Derivation.leibniz, MvPolynomial.pderiv_X, Pi.single_apply,
      (ms2RayEquiv m).injective.eq_iff]; fin_cases i <;> simp [Fin.rev]
  · intro l _ hne; simp [Derivation.leibniz, MvPolynomial.pderiv_X,
      (ms2RayEquiv m).injective.eq_iff, hne]
  · intro hnot; exact (hnot (Finset.mem_univ l₀)).elim
/-- `ms2QuadricPoly m` is bihomogeneous of bidegree `(1, 1)`. -/
theorem ms2QuadricPoly_mem_coxHomogeneousSubmodule (m : ℕ) :
    ms2QuadricPoly m ∈ (multiprojectiveFan ![2 * m + 1, 2 * m + 1]).coxHomogeneousSubmodule ℂ
      ((multiprojectiveClassGroupEquiv (ms2_one_le_dims m)).symm ![1, 1]) := by
  rw [ms2QuadricPoly_def]; refine Submodule.sum_mem _ fun l _ ↦ ?_
  have hprod := SetLike.mul_mem_graded (ms2_X_mem_homogeneous m 0 l) (ms2_X_mem_homogeneous m 1 l)
  have hdeg : (multiprojectiveFan ![2 * m + 1, 2 * m + 1]).coxRayWeight (ms2RayEquiv m (0, l)) +
      (multiprojectiveFan ![2 * m + 1, 2 * m + 1]).coxRayWeight (ms2RayEquiv m (1, l)) =
      (multiprojectiveClassGroupEquiv (ms2_one_le_dims m)).symm ![1, 1] :=
    (multiprojectiveClassGroupEquiv (ms2_one_le_dims m)).injective <| by
      rw [map_add, ms2_coxRayWeight, ms2_coxRayWeight, AddEquiv.apply_symm_apply]
      ext j; fin_cases j <;> decide
  exact hdeg ▸ hprod
/-- `ms2QuadricPoly m` is non-constant. -/
theorem ms2QuadricPoly_notMem_range_C (m : ℕ) : ms2QuadricPoly m ∉ Set.range
    (MvPolynomial.C : ℂ → (multiprojectiveFan ![2 * m + 1, 2 * m + 1]).CoxRing ℂ) := by
  rintro ⟨γ, hγ⟩; have hp := congrArg (MvPolynomial.pderiv (ms2RayEquiv m (0, 0))) hγ.symm
  rw [pderiv_ms2QuadricPoly, MvPolynomial.pderiv_C] at hp; exact MvPolynomial.X_ne_zero _ hp
/-- `ms2QuadricPoly m` defines a strongly quasi-smooth hypersurface on `ℙ^{2m+1} × ℙ^{2m+1}`. -/
theorem ms2QuadricPoly_isStronglyQuasiSmooth (m : ℕ) : IsStronglyQuasiSmoothHypersurface
    (multiprojectiveFan ![2 * m + 1, 2 * m + 1]) (ms2QuadricPoly m) := by
  rw [isStronglyQuasiSmoothHypersurface_def]; intro z hz _ hp; refine hz (funext fun r ↦ ?_)
  obtain ⟨⟨i, l⟩, rfl⟩ := (ms2RayEquiv m).surjective r; have hpl := hp (ms2RayEquiv m (i.rev, l))
  rwa [pderiv_ms2QuadricPoly, Fin.rev_rev, MvPolynomial.eval_X] at hpl
/-- `ms2QuadricPoly m` defines a quasi-smooth hypersurface on `ℙ^{2m+1} × ℙ^{2m+1}`. -/
theorem ms2QuadricPoly_isQuasiSmooth (m : ℕ) :
    IsQuasiSmoothHypersurface (multiprojectiveFan ![2 * m + 1, 2 * m + 1]) (ms2QuadricPoly m) := by
  have _ : Nonempty (multiprojectiveFan ![2 * m + 1, 2 * m + 1]).Ray := ⟨ms2RayEquiv m (0, 0)⟩
  exact (ms2QuadricPoly_isStronglyQuasiSmooth m).isQuasiSmoothHypersurface
    (isComplete_multiprojectiveFan _)
private lemma ms2_cubic_mem_homogeneous (m : ℕ) (i : Fin 2) (l₁ l₂ l₀ : Fin (2 * m + 2)) :
    ((MvPolynomial.X (ms2RayEquiv m (i, l₁)) :
      (multiprojectiveFan ![2 * m + 1, 2 * m + 1]).CoxRing ℂ) ^ 2 *
        MvPolynomial.X (ms2RayEquiv m (i.rev, l₂))) ∈
      (multiprojectiveFan ![2 * m + 1, 2 * m + 1]).coxHomogeneousSubmodule ℂ
        ((multiprojectiveClassGroupEquiv (ms2_one_le_dims m)).symm ![1, 1] +
          (multiprojectiveFan ![2 * m + 1, 2 * m + 1]).coxRayWeight (ms2RayEquiv m (i, l₀))) := by
  have hmul := SetLike.mul_mem_graded (SetLike.pow_mem_graded 2 (ms2_X_mem_homogeneous m i l₁))
    (ms2_X_mem_homogeneous m i.rev l₂)
  have hdeg :
      2 • (multiprojectiveFan ![2 * m + 1, 2 * m + 1]).coxRayWeight (ms2RayEquiv m (i, l₁)) +
        (multiprojectiveFan ![2 * m + 1, 2 * m + 1]).coxRayWeight (ms2RayEquiv m (i.rev, l₂)) =
        (multiprojectiveClassGroupEquiv (ms2_one_le_dims m)).symm ![1, 1] +
          (multiprojectiveFan ![2 * m + 1, 2 * m + 1]).coxRayWeight (ms2RayEquiv m (i, l₀)) :=
    (multiprojectiveClassGroupEquiv (ms2_one_le_dims m)).injective <| by
      rw [map_add, map_nsmul, map_add, ms2_coxRayWeight, ms2_coxRayWeight,
        AddEquiv.apply_symm_apply, ms2_coxRayWeight]; ext j; fin_cases i <;> fin_cases j <;> decide
  exact hdeg ▸ hmul
private noncomputable def ms2FactorTerm (m : ℕ) (i : Fin 2) (c : Fin (m + 1) → ℂ)
    (k : Fin (m + 1)) : QuasiHomogeneousVectorField (multiprojectiveFan ![2 * m + 1, 2 * m + 1])
      ((multiprojectiveClassGroupEquiv (ms2_one_le_dims m)).symm ![1, 1]) where
  coeff r :=
    let ρ := ms2RayEquiv m
    if ρ.symm r = (i, ⟨2 * k.1, by omega⟩) then c k •
      ((MvPolynomial.X (R := ℂ) (ρ (i, ⟨2 * k.1, by omega⟩))) ^ 2 *
        MvPolynomial.X (R := ℂ) (ρ (i.rev, ⟨2 * k.1 + 1, by omega⟩)))
    else if ρ.symm r = (i, ⟨2 * k.1 + 1, by omega⟩) then -(c k •
      ((MvPolynomial.X (R := ℂ) (ρ (i, ⟨2 * k.1, by omega⟩))) ^ 2 *
        MvPolynomial.X (R := ℂ) (ρ (i.rev, ⟨2 * k.1, by omega⟩))))
    else 0
  homogeneous r := by
    obtain ⟨⟨i', l'⟩, rfl⟩ := (ms2RayEquiv m).surjective r; dsimp only; rw [Equiv.symm_apply_apply]
    by_cases h0 : (i', l') = (i, ⟨2 * k.1, by omega⟩)
    · simp only [h0, ↓reduceIte]; exact Submodule.smul_mem _ _ (ms2_cubic_mem_homogeneous m i _ _ _)
    · simp only [h0, ↓reduceIte]; by_cases h1 : (i', l') = (i, ⟨2 * k.1 + 1, by omega⟩)
      · simp only [h1, ↓reduceIte]
        exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (ms2_cubic_mem_homogeneous m i _ _ _))
      · simp only [h1, ↓reduceIte]; exact Submodule.zero_mem _
private lemma toDerivation_ms2FactorTerm (m : ℕ) (i : Fin 2) (c : Fin (m + 1) → ℂ)
    (k : Fin (m + 1)) : (ms2FactorTerm m i c k).toDerivation =
      (c k • ((MvPolynomial.X (R := ℂ) (ms2RayEquiv m (i, ⟨2 * k.1, by omega⟩))) ^ 2 *
          MvPolynomial.X (R := ℂ) (ms2RayEquiv m (i.rev, ⟨2 * k.1 + 1, by omega⟩)))) •
        MvPolynomial.pderiv (R := ℂ) (ms2RayEquiv m (i, ⟨2 * k.1, by omega⟩)) -
      (c k • ((MvPolynomial.X (R := ℂ) (ms2RayEquiv m (i, ⟨2 * k.1, by omega⟩))) ^ 2 *
          MvPolynomial.X (R := ℂ) (ms2RayEquiv m (i.rev, ⟨2 * k.1, by omega⟩)))) •
        MvPolynomial.pderiv (R := ℂ) (ms2RayEquiv m (i, ⟨2 * k.1 + 1, by omega⟩)) := by
  classical
  apply MvPolynomial.derivation_ext; intro r; obtain ⟨p, rfl⟩ := (ms2RayEquiv m).surjective r
  rw [QuasiHomogeneousVectorField.toDerivation_X, sub_apply, smul_apply, smul_apply,
    MvPolynomial.pderiv_X, MvPolynomial.pderiv_X, Pi.single_apply, Pi.single_apply]
  simp only [(ms2RayEquiv m).injective.eq_iff]; dsimp only [ms2FactorTerm]
  rw [Equiv.symm_apply_apply]
  have hne : (i, (⟨2 * k.1, by omega⟩ : Fin (2 * m + 2))) ≠ (i, ⟨2 * k.1 + 1, by omega⟩) := by
    intro h; simp [Fin.ext_iff] at h
  by_cases h0 : p = (i, ⟨2 * k.1, by omega⟩)
  · subst h0; simp [hne]
  · by_cases h1 : p = (i, ⟨2 * k.1 + 1, by omega⟩)
    · subst h1; simp [hne.symm]
    · simp [h0, h1]
/-- Bidegree-`(1, 1)` quasi-homogeneous vector field on `ℙ^{2m+1} × ℙ^{2m+1}` parameterized by
`a, b : Fin (m + 1) → ℂ`, leaving `ms2QuadricPoly m` invariant. -/
noncomputable def ms2VectorField (m : ℕ) (a b : Fin (m + 1) → ℂ) :
    QuasiHomogeneousVectorField (multiprojectiveFan ![2 * m + 1, 2 * m + 1])
      ((multiprojectiveClassGroupEquiv (ms2_one_le_dims m)).symm ![1, 1]) :=
  (∑ k : Fin (m + 1), ms2FactorTerm m 0 a k) + (∑ k : Fin (m + 1), ms2FactorTerm m 1 b k)
/-- Explicit derivation expansion of `ms2VectorField m a b`. -/
theorem toDerivation_ms2VectorField (m : ℕ) (a b : Fin (m + 1) → ℂ) :
    (ms2VectorField m a b).toDerivation =
      (∑ k : Fin (m + 1),
        ((a k • ((MvPolynomial.X (R := ℂ) (ms2RayEquiv m (0, ⟨2 * k.1, by omega⟩))) ^ 2 *
            MvPolynomial.X (R := ℂ) (ms2RayEquiv m (1, ⟨2 * k.1 + 1, by omega⟩)))) •
          MvPolynomial.pderiv (R := ℂ) (ms2RayEquiv m (0, ⟨2 * k.1, by omega⟩)) -
        (a k • ((MvPolynomial.X (R := ℂ) (ms2RayEquiv m (0, ⟨2 * k.1, by omega⟩))) ^ 2 *
            MvPolynomial.X (R := ℂ) (ms2RayEquiv m (1, ⟨2 * k.1, by omega⟩)))) •
          MvPolynomial.pderiv (R := ℂ) (ms2RayEquiv m (0, ⟨2 * k.1 + 1, by omega⟩)))) +
      (∑ k : Fin (m + 1),
        ((b k • ((MvPolynomial.X (R := ℂ) (ms2RayEquiv m (1, ⟨2 * k.1, by omega⟩))) ^ 2 *
            MvPolynomial.X (R := ℂ) (ms2RayEquiv m (0, ⟨2 * k.1 + 1, by omega⟩)))) •
          MvPolynomial.pderiv (R := ℂ) (ms2RayEquiv m (1, ⟨2 * k.1, by omega⟩)) -
        (b k • ((MvPolynomial.X (R := ℂ) (ms2RayEquiv m (1, ⟨2 * k.1, by omega⟩))) ^ 2 *
            MvPolynomial.X (R := ℂ) (ms2RayEquiv m (0, ⟨2 * k.1, by omega⟩)))) •
          MvPolynomial.pderiv (R := ℂ) (ms2RayEquiv m (1, ⟨2 * k.1 + 1, by omega⟩)))) := by
  rw [ms2VectorField, QuasiHomogeneousVectorField.toDerivation_add, toDerivation_sum,
    toDerivation_sum]; congr 1
  · exact Finset.sum_congr rfl fun k _ ↦ toDerivation_ms2FactorTerm m 0 a k
  · exact Finset.sum_congr rfl fun k _ ↦ toDerivation_ms2FactorTerm m 1 b k
/-- `ms2VectorField m a b` annihilates `ms2QuadricPoly m` identically. -/
@[simp] theorem ms2_toDerivation_apply_quadric (m : ℕ) (a b : Fin (m + 1) → ℂ) :
    (ms2VectorField m a b).toDerivation (ms2QuadricPoly m) = 0 := by
  have hkill (i : Fin 2) (c : Fin (m + 1) → ℂ) (k : Fin (m + 1)) :
      (ms2FactorTerm m i c k).toDerivation (ms2QuadricPoly m) = 0 := by
    rw [toDerivation_ms2FactorTerm, sub_apply, smul_apply, smul_apply, pderiv_ms2QuadricPoly,
      pderiv_ms2QuadricPoly, smul_eq_mul, smul_eq_mul, Algebra.smul_def, Algebra.smul_def,
      MvPolynomial.algebraMap_eq]; ring
  rw [ms2VectorField, QuasiHomogeneousVectorField.toDerivation_add, toDerivation_sum,
    toDerivation_sum, add_apply, derivation_sum_apply_poly, derivation_sum_apply_poly]; simp [hkill]
/-- The quadric `{ms2QuadricPoly m = 0}` is invariant under `ms2VectorField m a b` for all `a` and
`b`. -/
theorem ms2_invariant (m : ℕ) (a b : Fin (m + 1) → ℂ) : IsFoliationInvariantHypersurface
    (multiprojectiveFan ![2 * m + 1, 2 * m + 1]) (ms2VectorField m a b) (ms2QuadricPoly m) :=
  (isFoliationInvariantHypersurface_def _ _ _).2 ⟨0, by simp⟩
private lemma ms2VectorField_coeff_odd (m : ℕ) (a b : Fin (m + 1) → ℂ) (i : Fin 2)
    (k : Fin (m + 1)) :
    (ms2VectorField m a b).coeff (ms2RayEquiv m (i, ⟨2 * k.1 + 1, by omega⟩)) =
      -((if i = 0 then a k else b k) •
        ((MvPolynomial.X (R := ℂ) (ms2RayEquiv m (i, ⟨2 * k.1, by omega⟩))) ^ 2 *
          MvPolynomial.X (R := ℂ) (ms2RayEquiv m (i.rev, ⟨2 * k.1, by omega⟩)))) := by
  rw [ms2VectorField, QuasiHomogeneousVectorField.add_coeff, sum_coeff_qhvf, sum_coeff_qhvf]
  have hsum (j : Fin 2) (c : Fin (m + 1) → ℂ) :
      (∑ k' : Fin (m + 1),
        (ms2FactorTerm m j c k').coeff (ms2RayEquiv m (i, ⟨2 * k.1 + 1, by omega⟩))) =
        if i = j then -(c k •
          ((MvPolynomial.X (R := ℂ) (ms2RayEquiv m (j, ⟨2 * k.1, by omega⟩))) ^ 2 *
            MvPolynomial.X (R := ℂ) (ms2RayEquiv m (j.rev, ⟨2 * k.1, by omega⟩)))) else 0 := by
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]; rw [Finset.sum_eq_single k]
      · dsimp only [ms2FactorTerm]; rw [Equiv.symm_apply_apply]
        simp [show (i, (⟨2 * k.1 + 1, by omega⟩ : Fin (2 * m + 2))) ≠ (i, ⟨2 * k.1, by omega⟩) by
          intro h; simp [Fin.ext_iff] at h]
      · intro k' _ hk'; dsimp only [ms2FactorTerm]; rw [Equiv.symm_apply_apply]
        have hkk : k.1 ≠ k'.1 := fun h ↦ hk' (Fin.ext h.symm)
        simp [show (i, (⟨2 * k.1 + 1, by omega⟩ : Fin (2 * m + 2))) ≠ (i, ⟨2 * k'.1, by omega⟩) by
          intro h; simp [Fin.ext_iff] at h; omega,
          show (i, (⟨2 * k.1 + 1, by omega⟩ : Fin (2 * m + 2))) ≠ (i, ⟨2 * k'.1 + 1, by omega⟩) by
            intro h; simp [Fin.ext_iff] at h; omega]
      · intro hnot; exact (hnot (Finset.mem_univ k)).elim
    · simp only [hij, ↓reduceIte]; refine Finset.sum_eq_zero fun k' _ ↦ ?_
      dsimp only [ms2FactorTerm]; rw [Equiv.symm_apply_apply]
      simp [show (i, (⟨2 * k.1 + 1, by omega⟩ : Fin (2 * m + 2))) ≠ (j, ⟨2 * k'.1, by omega⟩) from
        fun h ↦ hij (congrArg Prod.fst h),
        show (i, (⟨2 * k.1 + 1, by omega⟩ : Fin (2 * m + 2))) ≠ (j, ⟨2 * k'.1 + 1, by omega⟩) from
          fun h ↦ hij (congrArg Prod.fst h)]
  rw [hsum 0 a, hsum 1 b]; fin_cases i <;> simp
/-- Whenever `(∃ k, a k ≠ 0) ∨ (∃ k, b k ≠ 0)`, `ms2VectorField m a b` does not belong to
`(multiprojectiveFan ![2 * m + 1, 2 * m + 1]).radialModule ℂ`. -/
theorem ms2_notMem_radialModule (m : ℕ) {a b : Fin (m + 1) → ℂ}
    (hab : (∃ k, a k ≠ 0) ∨ (∃ k, b k ≠ 0)) : (ms2VectorField m a b).toDerivation ∉
      (multiprojectiveFan ![2 * m + 1, 2 * m + 1]).radialModule ℂ := by
  intro hmem
  have hcase (i : Fin 2) (k : Fin (m + 1)) (hc : (if i = 0 then a k else b k) ≠ 0) : False := by
    let ρ₀ := ms2RayEquiv m (i, ⟨2 * k.1 + 1, by omega⟩)
    let z : (multiprojectiveFan ![2 * m + 1, 2 * m + 1]).Ray → ℂ := fun r ↦ if r = ρ₀ then 0 else 1
    have hrad := eval_apply_X_eq_zero_of_mem_radialModule hmem (ρ := ρ₀) (z := z) (by simp [z])
    rw [QuasiHomogeneousVectorField.toDerivation_X, ms2VectorField_coeff_odd] at hrad
    have hz1 : z (ms2RayEquiv m (i, ⟨2 * k.1, by omega⟩)) = 1 := by
      have hne := (ms2RayEquiv m).injective.ne (show (i, (⟨2 * k.1, by omega⟩ : Fin (2 * m + 2))) ≠
        (i, ⟨2 * k.1 + 1, by omega⟩) by intro h; simp [Fin.ext_iff] at h)
      simp [z, ρ₀, hne]
    have hz2 : z (ms2RayEquiv m (i.rev, ⟨2 * k.1, by omega⟩)) = 1 := by
      have hne := (ms2RayEquiv m).injective.ne
        (show (i.rev, (⟨2 * k.1, by omega⟩ : Fin (2 * m + 2))) ≠ (i, ⟨2 * k.1 + 1, by omega⟩) by
          intro h; have hi := congrArg Prod.fst h; fin_cases i <;> simp [Fin.rev] at hi)
      simp [z, ρ₀, hne]
    simp only [map_neg, Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul, MvPolynomial.eval_C,
      map_pow, MvPolynomial.eval_X, hz1, hz2, one_pow, mul_one, neg_eq_zero] at hrad
    exact hc hrad
  rcases hab with ⟨k, hak⟩ | ⟨k, hbk⟩
  · exact hcase 0 k (by simpa using hak)
  · exact hcase 1 k (by simpa using hbk)
/-- **Bidegree Verification and Multiprojective Poincaré Bound on `ℙ^{2m+1} × ℙ^{2m+1}`**: whenever
`(∃ k, a k ≠ 0) ∨ (∃ k, b k ≠ 0)`, `ms2QuadricPoly m` and `ms2VectorField m a b` satisfy all
hypotheses of `multiprojective_poincare` with `deg(V)_i = 1 ≤ 1 + 2 = deg(ℱ)_i + 2` (`i = 0, 1`). -/
theorem ms2_degree_bound (m : ℕ) {a b : Fin (m + 1) → ℂ} (hab : (∃ k, a k ≠ 0) ∨ (∃ k, b k ≠ 0)) :
    let hdims := ms2_one_le_dims m
    let α := (multiprojectiveClassGroupEquiv hdims).symm ![1, 1]
    ms2QuadricPoly m ∈ (multiprojectiveFan ![2 * m + 1, 2 * m + 1]).coxHomogeneousSubmodule ℂ α ∧
      ms2QuadricPoly m ∉ Set.range
        (MvPolynomial.C : ℂ → (multiprojectiveFan ![2 * m + 1, 2 * m + 1]).CoxRing ℂ) ∧
      IsStronglyQuasiSmoothHypersurface
        (multiprojectiveFan ![2 * m + 1, 2 * m + 1]) (ms2QuadricPoly m) ∧
      IsFoliationInvariantHypersurface (multiprojectiveFan ![2 * m + 1, 2 * m + 1])
        (ms2VectorField m a b) (ms2QuadricPoly m) ∧
      (ms2VectorField m a b).toDerivation ∉
        (multiprojectiveFan ![2 * m + 1, 2 * m + 1]).radialModule ℂ ∧
      ∀ i : Fin 2, multiprojectiveClassGroupEquiv hdims α i = 1 ∧
        multiprojectiveClassGroupEquiv hdims α i ≤
          multiprojectiveClassGroupEquiv hdims α i + 2 := by
  dsimp only
  refine ⟨ms2QuadricPoly_mem_coxHomogeneousSubmodule m, ms2QuadricPoly_notMem_range_C m,
    ms2QuadricPoly_isStronglyQuasiSmooth m, ms2_invariant m a b, ms2_notMem_radialModule m hab,
    fun i ↦ ⟨?_, multiprojective_poincare (ms2_one_le_dims m)
      (ms2QuadricPoly_mem_coxHomogeneousSubmodule m) (ms2QuadricPoly_notMem_range_C m)
      (ms2QuadricPoly_isStronglyQuasiSmooth m) (ms2_invariant m a b)
      (ms2_notMem_radialModule m hab) i⟩⟩
  rw [AddEquiv.apply_symm_apply]; fin_cases i <;> rfl

end Papers.arxiv_1904_12229
