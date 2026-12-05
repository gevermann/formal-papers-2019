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
public import Papers.arxiv_1904_12229.RationalScroll
public import Papers.arxiv_1904_12229.ScrollEmbedding
public import Papers.arxiv_1904_12229.ToricSurface
public import Papers.arxiv_1904_12229.WeightedProjective

import PaperLib.RingTheory.Regular.Transformation
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.RingTheory.MvPolynomial.RegularSequence

/-!
# Genuine-Carrier Witnesses for Statement Discrepancies and Hypothesis Clarifications

Explicit witnesses on canonical `TauCeti.Toric.Fan` and `Projectivization` carriers documenting
nine statement discrepancies and hypothesis clarifications in `arXiv:1904.12229v2` under standard
Lean axioms.

## Main declarations

- `errata_weightedProj_not_isPrimitive_122`: Section 2.4, Example 1 (`(1, 2, 2)` is not
  well-formed).
- `errata_normal_form_eulerWeight_zero`: Theorem 4.1 (`θ_{b₀}(1, 1) = 0` on `ℙ¹ × ℙ¹`).
- `errata_poincare_lieAlgebraSpan_vs_radialModule_projPlane`: Theorem 4.2 proof (`Lie(G)` vs.
  `S·Lie(G)` on `ℙ²`).
- `errata_poincare_two_multiproj`: Theorem 4.4 (`X₁ ∈ S·Lie(G) \ Lie(G)` on `ℙ² × ℙ²` with
  nonempty `Sing(ℱ)` of codimension `≥ 2`).
- `errata_poincare_two_rationalScroll`: Theorem 4.4 (`X₁ ∈ S·Lie(G) \ Lie(G)` on `𝔽(0, 0, 0)`
  with nonempty `Sing(ℱ)` of codimension `≥ 2`).
- `errata_tor1_lieAlgebraSpan`: Corollary 5.4 (`X ∈ S·Lie(G) \ Lie(G)` on `ℙ_{Δ(0,2,1)}`).
- `errata_wps2_not_quasiSmooth_when_coeff_zero`: Example 5.1 (`c_k = 0` gives singular `{f_c = 0}`).
- `errata_tor2_singularLocus_even_m_and_boundary`: Example 5.3 (boundary points and even-`m` sign
  in `Sing(ℱ)`).
- `errata_exe3_projective_dimension_and_closure_typo`: Section 2.4, Example 3 (`ℙ^{a+b+2}`,
  `ℙ^{a+1}`, `ℙ^{b+1}`, `P_{a,b}` Zariski closure, and missing infinity points on `𝒞_a`, `𝒞_b`).

## Formalization Notes

Compiled source `main.tex` (`arXiv:1904.12229v2`): Section 2.4
(Examples 1 and 3), Section 4 (Theorems 4.1, 4.2, and 4.4), and Section 5 (Corollary 5.4,
Examples 5.1 and 5.3).
-/

public section
namespace Papers.arxiv_1904_12229
open TauCeti TauCeti.Toric

section Helpers
variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}
private theorem homogeneous_degree_unique {Φ : Fan i} {R : Type*} [CommSemiring R]
    {α β : Φ.ToricClassGroup} {P : Φ.CoxRing R} (hα : P ∈ Φ.coxHomogeneousSubmodule R α)
    (hβ : P ∈ Φ.coxHomogeneousSubmodule R β) (hP : P ≠ 0) : α = β := by
  obtain ⟨b, hb⟩ := MvPolynomial.support_nonempty.2 hP
  exact ((Φ.mem_coxHomogeneousSubmodule_iff.1 hα) b hb).symm.trans
    ((Φ.mem_coxHomogeneousSubmodule_iff.1 hβ) b hb)
private theorem X_pow_mem_coxHomogeneousSubmodule (Φ : Fan i) (r : Φ.Ray) (d : ℕ) :
    (MvPolynomial.X r : Φ.CoxRing ℂ) ^ d ∈ Φ.coxHomogeneousSubmodule ℂ (d • Φ.coxRayWeight r) := by
  induction d with
  | zero => simpa only [zero_smul, pow_zero, map_zero, ← MvPolynomial.one_def] using
      Φ.monomial_mem_coxHomogeneousSubmodule ℂ 0 (1 : ℂ)
  | succ d ih =>
    rw [pow_succ, succ_nsmul]
    exact SetLike.mul_mem_graded ih
      (by rw [Φ.coxRayWeight_apply]; exact Φ.X_mem_coxHomogeneousSubmodule ℂ r)
private theorem notMem_range_C_of_eval_ne {σ : Type*} {f : MvPolynomial σ ℂ} {z₁ z₂ : σ → ℂ}
    (hne : MvPolynomial.eval z₁ f ≠ MvPolynomial.eval z₂ f) :
    f ∉ Set.range (MvPolynomial.C : ℂ → MvPolynomial σ ℂ) := by rintro ⟨c, rfl⟩; exact hne (by simp)
private theorem X_sq_ne_smul_X {σ : Type*} (r : σ) (c : ℂ) :
    (MvPolynomial.X r : MvPolynomial σ ℂ) ^ 2 ≠ c • MvPolynomial.X r := fun h ↦ by
  have h1 := congrArg (MvPolynomial.eval (fun _ : σ ↦ (1 : ℂ))) h
  have h2 := congrArg (MvPolynomial.eval (fun _ : σ ↦ (2 : ℂ))) h
  simp only [map_pow, MvPolynomial.eval_X, Algebra.smul_def, map_mul, MvPolynomial.algebraMap_eq,
    MvPolynomial.eval_C, one_pow, mul_one] at h1 h2; rw [← h1] at h2; norm_num at h2
private theorem eval_apply_X_eq_zero_of_mem_radialModule {Φ : Fan i}
    {D : Derivation ℂ (Φ.CoxRing ℂ) (Φ.CoxRing ℂ)} (hD : D ∈ Φ.radialModule ℂ)
    {z : Φ.Ray → ℂ} {r : Φ.Ray} (hzr : z r = 0) :
    MvPolynomial.eval z (D (MvPolynomial.X r)) = 0 := by
  rw [Φ.radialModule_def] at hD
  refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ h₁ h₂ ↦ by simp [h₁, h₂])
    (fun _ _ _ hE ↦ by simp [hE]) hD
  rintro R hR; obtain ⟨a, _, rfl⟩ := Φ.mem_lieAlgebraSpan_iff.1 hR
  simp [Algebra.smul_def, MvPolynomial.algebraMap_eq, hzr]
private theorem derivation_sum_apply_aux {ι : Type*} {Φ : Fan i} (s : Finset ι)
    (D : ι → Derivation ℂ (Φ.CoxRing ℂ) (Φ.CoxRing ℂ)) (f : Φ.CoxRing ℂ) :
    (∑ j ∈ s, D j) f = ∑ j ∈ s, D j f := by
  classical induction s using Finset.induction_on with
  | empty => simp | insert _ _ hnot ih => simp [Finset.sum_insert hnot, ih]
private theorem isRegular_const_mul_X_pow {σ : Type*} {k : ℕ} (ι : Fin k ↪ σ) {c : ℂ}
    (hc : c ≠ 0) {d : ℕ} (hd : d ≠ 0) : RingTheory.Sequence.IsRegular (MvPolynomial σ ℂ)
      (List.ofFn fun j : Fin k ↦ MvPolynomial.C c * (MvPolynomial.X (ι j)) ^ d) := by
  have hX := MvPolynomial.isRegular_map_X (R := ℂ) (List.ofFn ι) (List.nodup_ofFn.2 ι.injective)
  have hpow : RingTheory.Sequence.IsRegular (MvPolynomial σ ℂ)
      (List.ofFn fun j : Fin k ↦ (MvPolynomial.X (ι j) : MvPolynomial σ ℂ) ^ d) := by
    simpa [List.map_ofFn, Function.comp_def] using
      (RingTheory.Sequence.isRegular_map_pow_iff (MvPolynomial σ ℂ) _ hd).2 hX
  exact (RingTheory.Sequence.isRegular_iff_of_triangular (MvPolynomial σ ℂ)
    (rs := List.ofFn fun j : Fin k ↦ (MvPolynomial.X (ι j) : MvPolynomial σ ℂ) ^ d)
    (ss := List.ofFn fun j : Fin k ↦ MvPolynomial.C c * (MvPolynomial.X (ι j)) ^ d)
    (by simp) fun _ _ ↦ ⟨MvPolynomial.C c, (Ne.isUnit hc).map MvPolynomial.C, by simp⟩).2 hpow
private noncomputable def fermatPoly {σ : Type*} {k : ℕ} (ι : Fin k ↪ σ) (d : ℕ) :
    MvPolynomial σ ℂ :=
  ∑ j : Fin k, MvPolynomial.X (ι j) ^ (d + 1)
private theorem fermatPoly_pderiv {σ : Type*} {k : ℕ} (ι : Fin k ↪ σ) (d : ℕ) (j : Fin k) :
    MvPolynomial.pderiv (ι j) (fermatPoly ι d) =
      MvPolynomial.C ((d + 1 : ℕ) : ℂ) * MvPolynomial.X (ι j) ^ d := by
  classical
  simp [fermatPoly, MvPolynomial.pderiv_X, Pi.single_apply, ι.injective.eq_iff]
private theorem eval_fermatPoly_pderiv_eq_zero {σ : Type*} {k : ℕ} (ι : Fin k ↪ σ) (d : ℕ)
    {z : σ → ℂ} {j : Fin k}
    (hp : MvPolynomial.eval z (MvPolynomial.pderiv (ι j) (fermatPoly ι d)) = 0) :
    z (ι j) = 0 := by
  rw [fermatPoly_pderiv ι d j, map_mul, MvPolynomial.eval_C, map_pow, MvPolynomial.eval_X] at hp
  by_contra h; exact mul_ne_zero (Nat.cast_ne_zero.2 (Nat.succ_ne_zero d)) (pow_ne_zero d h) hp
private theorem fermat3_stronglyQuasiSmooth {Φ : Fan i} (ρ : Fin 3 ≃ Φ.Ray) (d : ℕ) :
    IsStronglyQuasiSmoothHypersurface Φ (fermatPoly ρ.toEmbedding d) := by
  rw [isStronglyQuasiSmoothHypersurface_def]; intro z hz _ hp; apply hz; ext r
  obtain ⟨j, rfl⟩ := ρ.surjective r; exact eval_fermatPoly_pderiv_eq_zero ρ.toEmbedding d (hp (ρ j))
private theorem sup_fin3_pair_eq {g : Fin 3 × Fin 3 → ℤ}
    (hg : ∀ p : Fin 3 × Fin 3, p.1 < p.2 → g p = 2) :
    (Finset.univ.filter fun p : Fin 3 × Fin 3 ↦ p.1 < p.2).sup'
      (orderedPairs_nonempty_of_two_le (by decide)) g = 2 :=
  le_antisymm (Finset.sup'_le _ _ fun p hp ↦ (hg p (Finset.mem_filter.1 hp).2).le)
    ((hg (0, 1) (by decide)).symm ▸ Finset.le_sup' g (by decide))
private noncomputable def fermatSubspaceField (Φ : Fan i) {k : ℕ} (hk : 0 < k)
    {δ : Φ.ToricClassGroup} (ι : Fin k ↪ Φ.Ray) (hwt0 : Φ.coxRayWeight (ι ⟨0, hk⟩) = δ) :
    QuasiHomogeneousVectorField Φ δ := by
  classical exact
    { coeff := fun r ↦ if r ∈ Set.range ι then MvPolynomial.X (ι ⟨0, hk⟩) * MvPolynomial.X r else 0
      homogeneous := fun r ↦ by
        split_ifs
        · exact SetLike.mul_mem_graded
            (hwt0 ▸ Φ.coxRayWeight_apply (ι ⟨0, hk⟩) ▸ Φ.X_mem_coxHomogeneousSubmodule ℂ _)
            (Φ.coxRayWeight_apply r ▸ Φ.X_mem_coxHomogeneousSubmodule ℂ r)
        · exact Submodule.zero_mem _ }
private theorem fermatSubspaceField_spec {Φ : Fan i} {k : ℕ} (hk : 0 < k)
    {α δ : Φ.ToricClassGroup} (ι : Fin k ↪ Φ.Ray) (hwt0 : Φ.coxRayWeight (ι ⟨0, hk⟩) = δ)
    (d : ℕ) (hd : 1 ≤ d) (hα : ∀ j : Fin k, (d + 1 : ℕ) • Φ.coxRayWeight (ι j) = α)
    {a : Φ.Ray → ℂ} (ha : Φ.IsRayRelation ℂ a) (ha_mem : ∀ j : Fin k, a (ι j) = 1)
    (ha_out : ∀ r ∉ Set.range ι, a r = 0) (hew : Φ.eulerWeight a ha α = ((d + 1 : ℕ) : ℂ)) :
    let f : Φ.CoxRing ℂ := fermatPoly ι d
    let X₁ := fermatSubspaceField Φ hk ι hwt0
    f ∈ Φ.coxHomogeneousSubmodule ℂ α ∧ f ∉ Set.range (MvPolynomial.C : ℂ → Φ.CoxRing ℂ) ∧
    RingTheory.Sequence.IsRegular (Φ.CoxRing ℂ)
      (List.ofFn fun j : Fin k ↦ MvPolynomial.pderiv (ι j) f) ∧
    (∀ r ∉ Set.range ι, X₁.coeff r = 0) ∧
    X₁.toDerivation = (MvPolynomial.X (ι ⟨0, hk⟩) : Φ.CoxRing ℂ) • Φ.radialDerivation a ∧
    IsFoliationInvariantHypersurface Φ X₁ f ∧ X₁.toDerivation ∉ Φ.lieAlgebraSpan ℂ ∧
    X₁.toDerivation ∈ Φ.radialModule ℂ := by
  intro f X₁
  have hhom : f ∈ Φ.coxHomogeneousSubmodule ℂ α :=
    Submodule.sum_mem _ fun j _ ↦ hα j ▸ X_pow_mem_coxHomogeneousSubmodule Φ (ι j) (d + 1)
  have hc_in (j : Fin k) : X₁.coeff (ι j) = MvPolynomial.X (ι ⟨0, hk⟩) * MvPolynomial.X (ι j) :=
    ite_eq_left_iff.mpr fun h ↦ (h ⟨j, rfl⟩).elim
  have hc_out {r : Φ.Ray} (hr : r ∉ Set.range ι) : X₁.coeff r = 0 :=
    ite_eq_right_iff.mpr fun h ↦ (hr h).elim
  have hX₁_eq :
      X₁.toDerivation = (MvPolynomial.X (ι ⟨0, hk⟩) : Φ.CoxRing ℂ) • Φ.radialDerivation a := by
    apply MvPolynomial.derivation_ext; intro r; by_cases hr : r ∈ Set.range ι
    · obtain ⟨j, rfl⟩ := hr; rw [QuasiHomogeneousVectorField.toDerivation_X, hc_in j, smul_apply,
        Φ.radialDerivation_X, ha_mem j, one_smul, smul_eq_mul]
    · rw [QuasiHomogeneousVectorField.toDerivation_X, hc_out hr, smul_apply, Φ.radialDerivation_X,
        ha_out r hr, zero_smul, smul_zero]
  have hinv : IsFoliationInvariantHypersurface Φ X₁ f := by
    rw [isFoliationInvariantHypersurface_def]
    refine ⟨((d + 1 : ℕ) : ℂ) • MvPolynomial.X (ι ⟨0, hk⟩), ?_⟩
    rw [hX₁_eq, smul_apply, Φ.radialDerivation_eq_eulerWeight_smul a ha hhom, hew]
    simp [smul_eq_mul, Algebra.smul_mul_assoc]
  have hnot_lie : X₁.toDerivation ∉ Φ.lieAlgebraSpan ℂ := fun hmem ↦ by
    obtain ⟨b, _, hb⟩ := Φ.mem_lieAlgebraSpan_iff.1 hmem
    have h0 := Derivation.congr_fun hb.symm (MvPolynomial.X (ι ⟨0, hk⟩))
    rw [QuasiHomogeneousVectorField.toDerivation_X, hc_in ⟨0, hk⟩, ← pow_two,
      Φ.radialDerivation_X] at h0
    exact X_sq_ne_smul_X (ι ⟨0, hk⟩) (b (ι ⟨0, hk⟩)) h0
  refine ⟨hhom, notMem_range_C_of_eval_ne (z₁ := 0) (z₂ := fun _ ↦ 1) (by
      simp only [f, fermatPoly, map_sum, map_pow, MvPolynomial.eval_X, Pi.zero_apply, one_pow,
        Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one, ne_eq]
      rw [zero_pow (Nat.succ_ne_zero d), mul_zero]
      exact (Nat.cast_ne_zero (R := ℂ)).2 hk.ne' |>.symm),
    congrArg List.ofFn (funext (fermatPoly_pderiv ι d)) ▸ isRegular_const_mul_X_pow ι
      (Nat.cast_ne_zero.2 (Nat.succ_ne_zero d)) (Nat.pos_iff_ne_zero.1 hd),
    fun _ hr ↦ hc_out hr, hX₁_eq, hinv, hnot_lie,
    hX₁_eq ▸ Submodule.smul_mem _ _ (Φ.radialDerivation_mem_radialModule ha)⟩
private noncomputable def fermatShear2Field (Φ : Fan i) {δ : Φ.ToricClassGroup}
    (r₁ r₂ u₀ u₁ u₂ : Φ.Ray) (hr₁ : Φ.coxRayWeight r₁ = δ) (hr₂ : Φ.coxRayWeight r₂ = δ)
    (hu₀₁ : Φ.coxRayWeight u₀ = Φ.coxRayWeight u₁)
    (hu₁₂ : Φ.coxRayWeight u₁ = Φ.coxRayWeight u₂) :
    QuasiHomogeneousVectorField Φ δ := by
  classical exact
    { coeff := fun r ↦
        if r = u₀ then MvPolynomial.X r₁ * MvPolynomial.X u₁
        else if r = u₁ then MvPolynomial.X r₂ * MvPolynomial.X u₂ else 0
      homogeneous := fun r ↦ by
        split_ifs with h0 h1
        · subst h0; rw [hu₀₁]; exact SetLike.mul_mem_graded
            (hr₁ ▸ Φ.coxRayWeight_apply r₁ ▸ Φ.X_mem_coxHomogeneousSubmodule ℂ r₁)
            (Φ.coxRayWeight_apply u₁ ▸ Φ.X_mem_coxHomogeneousSubmodule ℂ u₁)
        · subst h1; rw [hu₁₂]; exact SetLike.mul_mem_graded
            (hr₂ ▸ Φ.coxRayWeight_apply r₂ ▸ Φ.X_mem_coxHomogeneousSubmodule ℂ r₂)
            (Φ.coxRayWeight_apply u₂ ▸ Φ.X_mem_coxHomogeneousSubmodule ℂ u₂)
        · exact Submodule.zero_mem _ }
private theorem fermatShear2Field_spec {Φ : Fan i} {k : ℕ} {δ : Φ.ToricClassGroup}
    (ι : Fin k ↪ Φ.Ray) {r₁ r₂ u₀ u₁ u₂ : Φ.Ray}
    (hr₁ : Φ.coxRayWeight r₁ = δ) (hr₂ : Φ.coxRayWeight r₂ = δ)
    (hu₀₁_wt : Φ.coxRayWeight u₀ = Φ.coxRayWeight u₁)
    (hu₁₂_wt : Φ.coxRayWeight u₁ = Φ.coxRayWeight u₂)
    (hu₀₁ : u₀ ≠ u₁) (_hu₀₂ : u₀ ≠ u₂) (_hu₁₂ : u₁ ≠ u₂)
    (hr₁_u₀ : r₁ ≠ u₀) (_hr₂_u₀ : r₂ ≠ u₀)
    (hu₀_out : u₀ ∉ Set.range ι) (hu₁_out : u₁ ∉ Set.range ι)
    (d : ℕ) {X₁ : QuasiHomogeneousVectorField Φ δ} (hX₁_rad : X₁.toDerivation ∈ Φ.radialModule ℂ)
    (hinv₁ : IsFoliationInvariantHypersurface Φ X₁ (fermatPoly ι d)) :
    let X₂ := fermatShear2Field Φ r₁ r₂ u₀ u₁ u₂ hr₁ hr₂ hu₀₁_wt hu₁₂_wt
    (∀ r ∈ Set.range ι, X₂.coeff r = 0) ∧
    IsFoliationInvariantHypersurface Φ (X₁ + X₂) (fermatPoly ι d) ∧
    ToricFoliation.IsNontrivial (⟦X₁ + X₂⟧ : ToricFoliation Φ δ) := by
  classical intro X₂
  have hne₀ (j : Fin k) : ι j ≠ u₀ := fun h ↦ hu₀_out ⟨j, h⟩
  have hne₁ (j : Fin k) : ι j ≠ u₁ := fun h ↦ hu₁_out ⟨j, h⟩
  have hX₂_f : X₂.toDerivation (fermatPoly ι d) = 0 := by
    have hp (u : Φ.Ray) (hu : ∀ j : Fin k, ι j ≠ u) :
        MvPolynomial.pderiv u (fermatPoly ι d) = 0 := by
      rw [fermatPoly, map_sum]
      exact Finset.sum_eq_zero fun j _ ↦ by
        simp [MvPolynomial.pderiv_X_of_ne (hu j)]
    rw [X₂.toDerivation_apply]
    exact Finset.sum_eq_zero fun r _ ↦ by
      by_cases h0 : r = u₀
      · rw [h0]; simp [hp u₀ hne₀]
      · by_cases h1 : r = u₁
        · rw [h1]; simp [hp u₁ hne₁]
        · simp [X₂, fermatShear2Field, h0, h1]
  refine ⟨fun r hr ↦ by
      have h0 : r ≠ u₀ := fun h ↦ hu₀_out (h ▸ hr)
      have h1 : r ≠ u₁ := fun h ↦ hu₁_out (h ▸ hr)
      simp [X₂, fermatShear2Field, h0, h1],
    isFoliationInvariantHypersurface_def Φ (X₁ + X₂) (fermatPoly ι d) |>.2
      (let ⟨g, hg⟩ := (isFoliationInvariantHypersurface_def Φ X₁ (fermatPoly ι d)).1 hinv₁
       ⟨g, by rw [QuasiHomogeneousVectorField.toDerivation_add, add_apply, hX₂_f, add_zero, hg]⟩),
    ?_⟩
  rw [ToricFoliation.isNontrivial_mk_iff]; intro hmem
  rw [QuasiHomogeneousVectorField.toDerivation_add] at hmem
  let z : Φ.Ray → ℂ := fun r ↦ if r = u₀ then 0 else 1
  have hz0 := eval_apply_X_eq_zero_of_mem_radialModule
    ((Φ.radialModule ℂ).sub_mem hmem hX₁_rad) (z := z) (r := u₀) (by simp [z])
  simp [QuasiHomogeneousVectorField.toDerivation_X, X₂, fermatShear2Field, z, hu₀₁.symm,
    hr₁_u₀] at hz0
private theorem fermatShear2_singularLocus_pairs {Φ : Fan i} {δ : Φ.ToricClassGroup}
    {r₁ r₂ u₀ u₁ u₂ : Φ.Ray} (_hu₀₁ : u₀ ≠ u₁) (_hu₀₂ : u₀ ≠ u₂) (_hu₁₂ : u₁ ≠ u₂)
    {X X₁ X₂ : QuasiHomogeneousVectorField Φ δ} (hX : X = X₁ + X₂)
    (hX₁ : X₁.coeff u₀ = 0 ∧ X₁.coeff u₁ = 0 ∧ X₁.coeff u₂ = 0)
    (hX₂_0 : X₂.coeff u₀ = MvPolynomial.X r₁ * MvPolynomial.X u₁)
    (hX₂_1 : X₂.coeff u₁ = MvPolynomial.X r₂ * MvPolynomial.X u₂)
    (hX₂_2 : X₂.coeff u₂ = 0)
    {z : Φ.Ray → ℂ} {b : Φ.Ray → ℂ} (hb : b u₀ = b u₁ ∧ b u₀ = b u₂)
    (hEval : ∀ r : Φ.Ray, MvPolynomial.eval z (Φ.radialDerivation b (MvPolynomial.X r)) =
      MvPolynomial.eval z (X.coeff r)) :
    (z u₁ = 0 ∧ z u₂ = 0) ∨ (z r₁ = 0 ∧ z u₂ = 0) ∨
      (z r₂ = 0 ∧ z u₁ = 0) ∨ (z r₁ = 0 ∧ z r₂ = 0) := by
  have he0 := hEval u₀; have he1 := hEval u₁; have he2 := hEval u₂
  rw [Φ.radialDerivation_X, hX, QuasiHomogeneousVectorField.add_coeff, hX₁.1, hX₂_0,
    zero_add] at he0
  rw [Φ.radialDerivation_X, hX, QuasiHomogeneousVectorField.add_coeff, hX₁.2.1, hX₂_1,
    zero_add] at he1
  rw [Φ.radialDerivation_X, hX, QuasiHomogeneousVectorField.add_coeff, hX₁.2.2, hX₂_2,
    zero_add] at he2
  simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul, MvPolynomial.eval_C,
    MvPolynomial.eval_X, map_zero, ← hb.1, ← hb.2] at he0 he1 he2
  by_cases hc : b u₀ = 0
  · rw [hc, zero_mul] at he0 he1
    rcases mul_eq_zero.1 he0.symm with hz_r₁ | hz_u₁ <;>
      rcases mul_eq_zero.1 he1.symm with hz_r₂ | hz_u₂
    · exact Or.inr (Or.inr (Or.inr ⟨hz_r₁, hz_r₂⟩))
    · exact Or.inr (Or.inl ⟨hz_r₁, hz_u₂⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨hz_r₂, hz_u₁⟩))
    · exact Or.inl ⟨hz_u₁, hz_u₂⟩
  · have hzu₂ : z u₂ = 0 := (mul_eq_zero.1 he2).resolve_left hc
    rw [hzu₂, mul_zero] at he1
    exact Or.inl ⟨(mul_eq_zero.1 he1).resolve_left hc, hzu₂⟩
private theorem isRegular_pair_X {Φ : Fan i} (r₁ r₂ : Φ.Ray) (hne : r₁ ≠ r₂) :
    RingTheory.Sequence.IsRegular (Φ.CoxRing ℂ)
      [(MvPolynomial.X r₁ : Φ.CoxRing ℂ), MvPolynomial.X r₂] :=
  MvPolynomial.isRegular_map_X [r₁, r₂] (by simp [hne])
end Helpers

/-- For `ω = ![1, 2, 2]`, every weight is positive and `Finset.univ.gcd ω = 1`, yet `ω` is not
well-formed (`(Finset.univ.erase 0).gcd ω = 2`) and `weightedProjGenerator ![1, 2, 2] 0` is twice
`-weightedProjGenerator ![1, 2, 2] 1 - weightedProjGenerator ![1, 2, 2] 2`, hence not primitive. -/
theorem errata_weightedProj_not_isPrimitive_122 :
    (∀ j : Fin 3, 0 < (![1, 2, 2] : Fin 3 → ℕ) j) ∧
    Finset.univ.gcd (![1, 2, 2] : Fin 3 → ℕ) = 1 ∧
    (Finset.univ.erase (0 : Fin 3)).gcd (![1, 2, 2] : Fin 3 → ℕ) = 2 ∧
    ¬ IsWellFormedWeights (![1, 2, 2] : Fin 3 → ℕ) ∧
    weightedProjGenerator ![1, 2, 2] 0 =
      (2 : ℤ) • (-weightedProjGenerator ![1, 2, 2] 1 - weightedProjGenerator ![1, 2, 2] 2) ∧
    ¬ IsPrimitive (weightedProjGenerator ![1, 2, 2] 0) := by
  have hrel : weightedProjGenerator ![1, 2, 2] 0 =
      (2 : ℤ) • (-weightedProjGenerator ![1, 2, 2] 1 - weightedProjGenerator ![1, 2, 2] 2) := by
    have hsum := sum_weightedProjGenerator (![1, 2, 2] : Fin 3 → ℕ); rw [Fin.sum_univ_three] at hsum
    change (1 : ℤ) • weightedProjGenerator ![1, 2, 2] 0 +
      (2 : ℤ) • weightedProjGenerator ![1, 2, 2] 1 +
      (2 : ℤ) • weightedProjGenerator ![1, 2, 2] 2 = 0 at hsum; rw [one_smul] at hsum
    have h0 : weightedProjGenerator ![1, 2, 2] 0 = -((2 : ℤ) • weightedProjGenerator ![1, 2, 2] 1 +
        (2 : ℤ) • weightedProjGenerator ![1, 2, 2] 2) :=
      eq_neg_of_add_eq_zero_left (by abel_nf at hsum ⊢; exact hsum)
    rw [h0, smul_sub, smul_neg]; abel
  refine ⟨fun j ↦ by fin_cases j <;> decide, by decide, by decide,
    fun h ↦ by have := h.gcd_erase_eq_one 0; revert this; decide, hrel, ?_⟩
  rw [isPrimitive_def]; rintro ⟨φ, hφ⟩; have h2 := congrArg φ hrel
  rw [hφ, map_zsmul, zsmul_eq_mul] at h2; exact (by decide : ¬ ((2 : ℤ) ∣ 1)) ⟨_, h2⟩

private def p1xp1IdxEquiv :
    Fin 4 ≃ ((k : Fin 2) × Option (Fin ((![1, 1] : Fin 2 → ℕ) k))) where
  toFun | 0 => ⟨0, none⟩ | 1 => ⟨0, some ⟨0, by decide⟩⟩
        | 2 => ⟨1, none⟩ | 3 => ⟨1, some ⟨0, by decide⟩⟩
  invFun | ⟨0, none⟩ => 0 | ⟨0, some _⟩ => 1 | ⟨1, none⟩ => 2 | ⟨1, some _⟩ => 3
  left_inv i := by fin_cases i <;> rfl
  right_inv := by
    rintro ⟨k, j⟩; fin_cases k <;> cases j with
    | none => rfl
    | some l => rcases l with ⟨v, h⟩; have hv : v = 0 := by dsimp at h; omega
                subst hv; rfl
private noncomputable def shearBasisFinTwo {M : Type*} [AddCommGroup M]
    (b₀ : Module.Basis (Fin 2) ℤ M) : Module.Basis (Fin 2) ℤ M :=
  Module.Basis.mk (v := ![b₀ 0 - b₀ 1, b₀ 1])
    (Fintype.linearIndependent_iff.2 fun c hc ↦ by
      have hc' : c 0 • b₀ 0 + (c 1 - c 0) • b₀ 1 = 0 := by
        calc c 0 • b₀ 0 + (c 1 - c 0) • b₀ 1
            = c 0 • (b₀ 0 - b₀ 1) + c 1 • b₀ 1 := by rw [smul_sub, sub_smul]; abel
          _ = 0 := by simpa [Fin.sum_univ_two] using hc
      have hli := Fintype.linearIndependent_iff.1 b₀.linearIndependent
        ![c 0, c 1 - c 0] (by simpa [Fin.sum_univ_two] using hc')
      have h0 : c 0 = 0 := by simpa using hli 0
      have h1 : c 1 - c 0 = 0 := by simpa using hli 1
      intro i; fin_cases i
      · exact h0
      · exact (sub_eq_zero.1 h1).trans h0)
    (fun x _ ↦ by
      rw [← b₀.sum_repr x, Fin.sum_univ_two]
      let S := Submodule.span ℤ (Set.range ![b₀ 0 - b₀ 1, b₀ 1])
      have hb1 : b₀ 1 ∈ S := Submodule.subset_span ⟨(1 : Fin 2), rfl⟩
      have hb0 : b₀ 0 ∈ S :=
        sub_add_cancel (b₀ 0) (b₀ 1) ▸ S.add_mem (Submodule.subset_span ⟨(0 : Fin 2), rfl⟩) hb1
      exact S.add_mem (S.smul_mem _ hb0) (S.smul_mem _ hb1))

/-- On `ℙ¹ × ℙ¹ = multiprojectiveFan ![1, 1]`, there exist a `ℤ`-basis `b` of integral ray
relations, a ray enumeration `ρ`, a strongly quasi-smooth quadric `f` of bidegree `(1, 1)` with
regular gradient sequence, and a degree-`0` field `X` leaving `{f = 0}` invariant such that `b 0`
has Euler weight `0` on `(1, 1)` and `X` has no Koszul-plus-radial decomposition along `b 0`. -/
theorem errata_normal_form_eulerWeight_zero :
    let hdims : ∀ k : Fin 2, 1 ≤ (![1, 1] : Fin 2 → ℕ) k := by decide
    let Φ := multiprojectiveFan (![1, 1] : Fin 2 → ℕ)
    let α := (multiprojectiveClassGroupEquiv hdims).symm ![1, 1]
    ∃ (ρ : Fin 4 ≃ Φ.Ray) (b : Module.Basis (Fin 2) ℤ Φ.intRayRelationSubgroup)
      (f : Φ.CoxRing ℂ) (X : QuasiHomogeneousVectorField Φ 0),
      Φ.IsComplete ∧ Φ.IsSimplicial ∧ f ∈ Φ.coxHomogeneousSubmodule ℂ α ∧
      f ∉ Set.range (MvPolynomial.C : ℂ → Φ.CoxRing ℂ) ∧ IsStronglyQuasiSmoothHypersurface Φ f ∧
      RingTheory.Sequence.IsRegular (Φ.CoxRing ℂ)
        (List.ofFn fun j : Fin 4 ↦ MvPolynomial.pderiv (ρ j) f) ∧
      IsFoliationInvariantHypersurface Φ X f ∧
      Φ.eulerWeight (fun r ↦ ((b 0).1 r : ℂ)) ((b 0).2.intCast ℂ) α = 0 ∧
      ¬ ∃ (P : Fin 4 → Fin 4 → Φ.CoxRing ℂ) (h : Φ.CoxRing ℂ),
        X.toDerivation = (∑ j : Fin 4, ∑ k ∈ Finset.univ.filter (j < ·),
            P j k • koszulHamiltonianDerivation f (ρ j) (ρ k)) +
          h • Φ.radialDerivation (fun r ↦ ((b 0).1 r : ℂ)) := by
  intro hdims Φ α; let ρ : Fin 4 ≃ Φ.Ray := p1xp1IdxEquiv.trans (multiprojectiveRayEquiv hdims)
  let b := shearBasisFinTwo (multiprojectiveIntRayRelationBasis hdims)
  let f : Φ.CoxRing ℂ :=
    MvPolynomial.X (ρ 0) * MvPolynomial.X (ρ 2) + MvPolynomial.X (ρ 1) * MvPolynomial.X (ρ 3)
  let X : QuasiHomogeneousVectorField Φ 0 := QuasiHomogeneousVectorField.ofRadialDerivation Φ
    (fun r ↦ (multiprojectiveRadialRelation hdims 1 r : ℂ))
  have hp (j : Fin 4) : MvPolynomial.pderiv (ρ j) f = MvPolynomial.X (ρ (![2, 3, 0, 1] j)) := by
    fin_cases j <;> simp [f, ρ.injective.eq_iff]
  have hhom : f ∈ Φ.coxHomogeneousSubmodule ℂ α := by
    have hm (i j : Fin 4) (hi : (p1xp1IdxEquiv i).1 = 0) (hj : (p1xp1IdxEquiv j).1 = 1) :
        MvPolynomial.X (ρ i) * MvPolynomial.X (ρ j) ∈ Φ.coxHomogeneousSubmodule ℂ α := by
      have hdeg : Φ.coxRayWeight (ρ i) + Φ.coxRayWeight (ρ j) = α :=
        (multiprojectiveClassGroupEquiv hdims).injective (by
          dsimp only [Φ, ρ, Equiv.trans_apply, α]
          rw [map_add, AddEquiv.apply_symm_apply, multiprojectiveClassGroupEquiv_coxRayWeight,
            multiprojectiveClassGroupEquiv_coxRayWeight, hi, hj]; ext k; fin_cases k <;> decide)
      exact hdeg ▸ SetLike.mul_mem_graded
        (Φ.coxRayWeight_apply (ρ i) ▸ Φ.X_mem_coxHomogeneousSubmodule ℂ _)
        (Φ.coxRayWeight_apply (ρ j) ▸ Φ.X_mem_coxHomogeneousSubmodule ℂ _)
    exact Submodule.add_mem _ (hm 0 2 rfl rfl) (hm 1 3 rfl rfl)
  have hf_nc : f ∉ Set.range (MvPolynomial.C : ℂ → Φ.CoxRing ℂ) :=
    notMem_range_C_of_eval_ne (z₁ := 0) (z₂ := fun _ ↦ 1) (by simp [f]; norm_num)
  have hsqs : IsStronglyQuasiSmoothHypersurface Φ f := by
    rw [isStronglyQuasiSmoothHypersurface_def]; intro z hz _ hpd; apply hz; ext r
    obtain ⟨j, rfl⟩ := ρ.surjective r
    fin_cases j <;> [simpa [hp 2] using hpd (ρ 2); simpa [hp 3] using hpd (ρ 3);
      simpa [hp 0] using hpd (ρ 0); simpa [hp 1] using hpd (ρ 1)]
  have hreg : RingTheory.Sequence.IsRegular (Φ.CoxRing ℂ)
      (List.ofFn fun j : Fin 4 ↦ MvPolynomial.pderiv (ρ j) f) := by
    have hlist : (List.ofFn fun j : Fin 4 ↦ MvPolynomial.pderiv (ρ j) f) =
        (([2, 3, 0, 1] : List (Fin 4)).map ρ).map (MvPolynomial.X (R := ℂ)) := by
      simp [List.ofFn_succ, hp 0, hp 1, hp 2, hp 3]
    exact hlist ▸ MvPolynomial.isRegular_map_X _ ((List.nodup_map_iff ρ.injective).2 (by decide))
  have hXf : X.toDerivation f = f := by
    rw [QuasiHomogeneousVectorField.toDerivation_ofRadialDerivation,
      Φ.radialDerivation_eq_eulerWeight_smul _
        ((isRayRelation_multiprojectiveRadialRelation hdims 1).intCast ℂ) hhom,
      Φ.eulerWeight_intCast (isRayRelation_multiprojectiveRadialRelation hdims 1) ℂ α,
      eulerWeight_multiprojectiveRadialRelation, AddEquiv.apply_symm_apply]; simp
  have hw0 : Φ.eulerWeight (fun r ↦ ((b 0).1 r : ℂ)) ((b 0).2.intCast ℂ) α = 0 := by
    have hb0_rel : Φ.IsRayRelation ℤ (b 0).1 := Φ.mem_intRayRelationSubgroup_iff.1 (b 0).2
    have hb0_coe : ((b 0).1 : Φ.Ray → ℤ) = multiprojectiveRadialRelation hdims 0 -
        multiprojectiveRadialRelation hdims 1 := by simp [b, shearBasisFinTwo]
    rw [Φ.eulerWeight_intCast hb0_rel ℂ α]; obtain ⟨D, hD⟩ := Φ.toToricClassGroup_surjective α
    have hsub : Φ.eulerWeight (b 0).1 hb0_rel α =
        Φ.eulerWeight (multiprojectiveRadialRelation hdims 0)
          (isRayRelation_multiprojectiveRadialRelation hdims 0) α -
        Φ.eulerWeight (multiprojectiveRadialRelation hdims 1)
          (isRayRelation_multiprojectiveRadialRelation hdims 1) α := by
      rw [← hD, Φ.eulerWeight_toToricClassGroup, Φ.eulerWeight_toToricClassGroup,
        Φ.eulerWeight_toToricClassGroup, ← Finsupp.sum_sub]
      exact Finsupp.sum_congr fun r _ ↦ by rw [hb0_coe, Pi.sub_apply, smul_sub]
    rw [hsub, eulerWeight_multiprojectiveRadialRelation, eulerWeight_multiprojectiveRadialRelation,
      AddEquiv.apply_symm_apply]; simp
  refine ⟨ρ, b, f, X, isComplete_multiprojectiveFan _, isSimplicial_multiprojectiveFan _,
    hhom, hf_nc, hsqs, hreg, isFoliationInvariantHypersurface_def Φ X f |>.2 ⟨1, by simp [hXf]⟩,
    hw0, ?_⟩
  rintro ⟨P, h, hEq⟩; have happ := Derivation.congr_fun hEq f
  rw [hXf, add_apply, smul_apply,
    Φ.radialDerivation_eq_eulerWeight_smul _ ((b 0).2.intCast ℂ) hhom, hw0, zero_smul,
    smul_zero, add_zero, derivation_sum_apply_aux] at happ
  have hsum0 : (∑ j : Fin 4, (∑ k ∈ Finset.univ.filter (j < ·),
      P j k • koszulHamiltonianDerivation f (ρ j) (ρ k)) f) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by
      rw [derivation_sum_apply_aux]
      exact Finset.sum_eq_zero fun _ _ ↦ by
        rw [smul_apply, koszulHamiltonianDerivation_self_apply, smul_zero]
  rw [hsum0] at happ; exact hf_nc ⟨0, by simp [happ]⟩

/-- On `ℙ² = weightedProjectiveFan hω`, the Fermat quintic `z₀⁵ + z₁⁵ + z₂⁵` is strongly
quasi-smooth and invariant under `X = z₀ • R` of degree `1`, with `X.toDerivation ∉ lieAlgebraSpan`
and `X.toDerivation ∈ radialModule`, while `deg(V) = 5 > 3 = deg(ℱ) + max_{i < j} (ω_i + ω_j)`. -/
theorem errata_poincare_lieAlgebraSpan_vs_radialModule_projPlane :
    let hω := IsWellFormedWeights.stdProj (n := 2) (by decide)
    let Φ := weightedProjectiveFan hω; let ρ := weightedProjectiveRayEquiv hω
    let α₅ := (weightedProjectiveClassGroupEquiv hω).symm 5
    let δ₁ := (weightedProjectiveClassGroupEquiv hω).symm 1
    ∃ (f : Φ.CoxRing ℂ) (X : QuasiHomogeneousVectorField Φ δ₁),
      Φ.IsComplete ∧ Φ.IsSimplicial ∧ Module.finrank ℝ (WeightedProjSpace (fun _ : Fin 3 ↦ 1)) = 2 ∧
      f ∈ Φ.coxHomogeneousSubmodule ℂ α₅ ∧ f ∉ Set.range (MvPolynomial.C : ℂ → Φ.CoxRing ℂ) ∧
      IsStronglyQuasiSmoothHypersurface Φ f ∧ IsFoliationInvariantHypersurface Φ X f ∧
      X.toDerivation ∉ Φ.lieAlgebraSpan ℂ ∧ X.toDerivation ∈ Φ.radialModule ℂ ∧
      ¬ (weightedProjectiveClassGroupEquiv hω α₅ ≤ weightedProjectiveClassGroupEquiv hω δ₁ +
          (Finset.univ.filter fun p : Fin 3 × Fin 3 ↦ p.1 < p.2).sup'
            (orderedPairs_nonempty_of_two_le (by decide))
            fun p ↦ weightedProjectiveClassGroupEquiv hω (Φ.coxRayWeight (ρ p.1)) +
              weightedProjectiveClassGroupEquiv hω (Φ.coxRayWeight (ρ p.2))) := by
  intro hω Φ ρ α₅ δ₁
  have hwt (j : Fin 3) : Φ.coxRayWeight (ρ j) = δ₁ :=
    (weightedProjectiveClassGroupEquiv hω).injective (by
      dsimp only [Φ, ρ, δ₁]
      rw [weightedProjectiveClassGroupEquiv_coxRayWeight, AddEquiv.apply_symm_apply]; rfl)
  have hα (j : Fin 3) : (5 : ℕ) • Φ.coxRayWeight (ρ.toEmbedding j) = α₅ :=
    (weightedProjectiveClassGroupEquiv hω).injective (by
      rw [Equiv.toEmbedding_apply, map_nsmul, hwt j, AddEquiv.apply_symm_apply,
        AddEquiv.apply_symm_apply]; rfl)
  let a : Φ.Ray → ℂ := fun r ↦ (weightedProjectiveRadialRelation hω r : ℂ)
  have ha : Φ.IsRayRelation ℂ a := (isRayRelation_weightedProjectiveRadialRelation hω).intCast ℂ
  have hew : Φ.eulerWeight a ha α₅ = 5 := by
    rw [Φ.eulerWeight_intCast (isRayRelation_weightedProjectiveRadialRelation hω) ℂ α₅,
      eulerWeight_weightedProjectiveRadialRelation, AddEquiv.apply_symm_apply]; rfl
  obtain ⟨hhom, hf_nc, -, -, -, hinv, hnot_lie, hmem_rad⟩ :=
    fermatSubspaceField_spec (by decide) ρ.toEmbedding (hwt 0) 4 (by decide) hα ha
      (fun j ↦ by dsimp only [a, Φ, ρ, Equiv.toEmbedding_apply]; simp)
      (fun r hr ↦ (hr ⟨ρ.symm r, ρ.apply_symm_apply r⟩).elim) hew
  refine ⟨_, fermatSubspaceField Φ (by decide) ρ.toEmbedding (hwt 0),
    isComplete_weightedProjectiveFan hω,
    isSimplicial_weightedProjectiveFan hω, finrank_weightedProjSpace hω, hhom, hf_nc,
    fermat3_stronglyQuasiSmooth ρ 4, hinv, hnot_lie, hmem_rad, ?_⟩
  rw [sup_fin3_pair_eq fun p _ ↦ by rw [hwt p.1, hwt p.2, AddEquiv.apply_symm_apply]; rfl,
    AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]; omega

private def p2xp2Idx : Fin 3 → Option (Fin ((![2, 2] : Fin 2 → ℕ) 0))
  | 0 => none | 1 => some ⟨0, by decide⟩ | 2 => some ⟨1, by decide⟩
private noncomputable def p2xp2FirstFactorEmb (hdims : ∀ k : Fin 2, 1 ≤ (![2, 2] : Fin 2 → ℕ) k) :
    Fin 3 ↪ (multiprojectiveFan (![2, 2] : Fin 2 → ℕ)).Ray where
  toFun j := multiprojectiveRayEquiv hdims ⟨0, p2xp2Idx j⟩
  inj' i j hij := by
    have h := eq_of_heq (Sigma.mk.inj ((multiprojectiveRayEquiv hdims).injective hij)).2
    fin_cases i <;> fin_cases j <;> first | rfl | nomatch h
@[simp] private theorem p2xp2FirstFactorEmb_apply
    (hdims : ∀ k : Fin 2, 1 ≤ (![2, 2] : Fin 2 → ℕ) k) (j : Fin 3) :
    p2xp2FirstFactorEmb hdims j = multiprojectiveRayEquiv hdims ⟨0, p2xp2Idx j⟩ := rfl
private theorem mem_range_p2xp2FirstFactorEmb_iff (hdims : ∀ k : Fin 2, 1 ≤ (![2, 2] : Fin 2 → ℕ) k)
    (r : (multiprojectiveFan (![2, 2] : Fin 2 → ℕ)).Ray) :
    r ∈ Set.range (p2xp2FirstFactorEmb hdims) ↔
      ((multiprojectiveRayEquiv hdims).symm r).1 = 0 := by
  refine ⟨by rintro ⟨j, rfl⟩; simp, fun h0 ↦ ?_⟩
  obtain ⟨⟨k, none | ⟨val, isLt⟩⟩, rfl⟩ := (multiprojectiveRayEquiv hdims).surjective r
  · simp only [Equiv.symm_apply_apply] at h0; subst h0; exact ⟨0, rfl⟩
  · simp only [Equiv.symm_apply_apply] at h0; subst h0
    rcases (by dsimp at isLt; omega : val = 0 ∨ val = 1) with rfl | rfl
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
private theorem isRayRelation_p2xp2_factor1 (hdims : ∀ k : Fin 2, 1 ≤ (![2, 2] : Fin 2 → ℕ) k)
    {b : (multiprojectiveFan ![2, 2]).Ray → ℂ} (hb : (multiprojectiveFan ![2, 2]).IsRayRelation ℂ b)
    (l : Fin 2) :
    b (multiprojectiveRayEquiv hdims ⟨1, none⟩) =
      b (multiprojectiveRayEquiv hdims ⟨1, some ⟨l.1, lt_of_lt_of_eq l.2 rfl⟩⟩) := by
  let Φ := multiprojectiveFan (![2, 2] : Fin 2 → ℕ)
  let _ := Fintype.ofFinite Φ.Ray
  let l' : Fin ((![2, 2] : Fin 2 → ℕ) 1) := ⟨l.1, lt_of_lt_of_eq l.2 rfl⟩
  let m : MultiprojLattice ![2, 2] →+ ℤ :=
    (Pi.evalAddMonoidHom (fun _ : Fin ((![2, 2] : Fin 2 → ℕ) 1) ↦ ℤ) l').comp
      (Pi.evalAddMonoidHom (fun k : Fin 2 ↦ Fin ((![2, 2] : Fin 2 → ℕ) k) → ℤ) 1)
  have hm := (Fan.isRayRelation_iff Φ).1 hb m
  rw [← Equiv.sum_comp (multiprojectiveRayEquiv hdims), Fintype.sum_sigma, Finset.sum_eq_single 1,
    Fintype.sum_option] at hm
  · have hm0 : m (Φ.rayGenerator (multiprojectiveRayEquiv hdims ⟨1, none⟩)) = -1 := by
      dsimp only [Φ, m]
      rw [rayGenerator_multiprojectiveRayEquiv, multiprojGenerator_def, AddMonoidHom.comp_apply,
        Pi.evalAddMonoidHom_apply, Pi.evalAddMonoidHom_apply]
      dsimp only
      rw [Pi.single_eq_same, projectiveSpaceGenerator_none,
        Pi.neg_apply, Finset.sum_apply, Finset.sum_eq_single l']
      · change -((Pi.basisFun ℤ (Fin ((![2, 2] : Fin 2 → ℕ) 1)) l') l') = -1
        rw [Pi.basisFun_apply, Pi.single_eq_same]
      · intro j _ hjl
        change (Pi.basisFun ℤ (Fin ((![2, 2] : Fin 2 → ℕ) 1)) j) l' = 0
        rw [Pi.basisFun_apply, Pi.single_eq_of_ne hjl.symm]
      · intro hl; exact absurd (Finset.mem_univ l') hl
    have hms (j : Fin ((![2, 2] : Fin 2 → ℕ) 1)) :
        m (Φ.rayGenerator (multiprojectiveRayEquiv hdims ⟨1, some j⟩)) =
          if j = l' then 1 else 0 := by
      dsimp only [Φ, m]
      rw [rayGenerator_multiprojectiveRayEquiv, multiprojGenerator_def, AddMonoidHom.comp_apply,
        Pi.evalAddMonoidHom_apply, Pi.evalAddMonoidHom_apply]
      dsimp only
      rw [Pi.single_eq_same, projectiveSpaceGenerator_some]
      change (Pi.basisFun ℤ (Fin ((![2, 2] : Fin 2 → ℕ) 1)) j) l' = if j = l' then 1 else 0
      rw [Pi.basisFun_apply, Pi.single_apply]
      by_cases h : j = l'
      · subst h; simp only [↓reduceIte]
      · simp only [h, Ne.symm h, ↓reduceIte]
    rw [Finset.sum_eq_single l'] at hm
    · rw [hm0, hms l'] at hm
      simp only [↓reduceIte, neg_one_zsmul, one_zsmul] at hm
      exact eq_of_neg_add_eq_zero hm
    · intro j _ hjl; rw [hms j, ite_eq_right (fun h ↦ (hjl h).elim), zero_smul]
    · intro hl; exact absurd (Finset.mem_univ l') hl
  · intro k' _ hkk; refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hk0 : m (Φ.rayGenerator (multiprojectiveRayEquiv hdims ⟨k', j⟩)) = 0 := by
      dsimp only [Φ, m]
      rw [rayGenerator_multiprojectiveRayEquiv, multiprojGenerator_def, AddMonoidHom.comp_apply,
        Pi.evalAddMonoidHom_apply, Pi.evalAddMonoidHom_apply]
      dsimp only
      rw [Pi.single_eq_of_ne hkk.symm, Pi.zero_apply]
    simp [hk0]
  · intro hk; exact absurd (Finset.mem_univ 1) hk

/-- On `ℙ² × ℙ² = multiprojectiveFan ![2, 2]`, there exist a first-factor ray subfamily `ι`, a
quasi-smooth quintic `f` of bidegree `(5, 0)` with regular gradient sequence along `ι`, and a
bidegree-`(1, 0)` decomposition `X = X₁ + X₂` defining a nontrivial foliation `⟦X⟧` with
nonempty singular locus `Sing(X)` of codimension `≥ 2` (covered by four codimension-`2` regular
coordinate strata), where `X₁` is supported on `Set.range ι`, leaves `{f = 0}` invariant, and has
`X₁.toDerivation ∉ lieAlgebraSpan`, yet `deg(V)₀ = 5 > 3`. -/
theorem errata_poincare_two_multiproj :
    let hdims : ∀ k : Fin 2, 1 ≤ (![2, 2] : Fin 2 → ℕ) k := by decide
    let Φ := multiprojectiveFan (![2, 2] : Fin 2 → ℕ)
    let α := (multiprojectiveClassGroupEquiv hdims).symm ![5, 0]
    let δ := (multiprojectiveClassGroupEquiv hdims).symm ![1, 0]
    ∃ (ι : Fin 3 ↪ Φ.Ray) (a : Φ.Ray → ℂ) (ha : Φ.IsRayRelation ℂ a)
      (f : Φ.CoxRing ℂ) (X X₁ X₂ : QuasiHomogeneousVectorField Φ δ),
      Φ.IsComplete ∧ Φ.IsSimplicial ∧ f ∈ Φ.coxHomogeneousSubmodule ℂ α ∧
      f ∉ Set.range (MvPolynomial.C : ℂ → Φ.CoxRing ℂ) ∧ IsQuasiSmoothHypersurface Φ f ∧
      RingTheory.Sequence.IsRegular (Φ.CoxRing ℂ)
        (List.ofFn fun j : Fin 3 ↦ MvPolynomial.pderiv (ι j) f) ∧
      (∀ r ∉ Set.range ι, a r = 0) ∧ Φ.eulerWeight a ha α ≠ 0 ∧ X = X₁ + X₂ ∧
      (∀ r ∉ Set.range ι, X₁.coeff r = 0) ∧ (∀ r ∈ Set.range ι, X₂.coeff r = 0) ∧
      IsFoliationInvariantHypersurface Φ X₁ f ∧ IsFoliationInvariantHypersurface Φ X f ∧
      X₁.toDerivation ∉ Φ.lieAlgebraSpan ℂ ∧
      ToricFoliation.IsNontrivial (⟦X⟧ : ToricFoliation Φ δ) ∧
      (toricFoliationSingularLocus Φ X).Nonempty ∧
      (∃ pairs : Fin 4 → Φ.Ray × Φ.Ray,
        (∀ t, (pairs t).1 ≠ (pairs t).2 ∧
          RingTheory.Sequence.IsRegular (Φ.CoxRing ℂ)
            [(MvPolynomial.X (pairs t).1 : Φ.CoxRing ℂ), MvPolynomial.X (pairs t).2]) ∧
        ∀ q ∈ toricFoliationSingularLocus Φ X,
          ∃ z : Φ.coxRegularOpen ℂ, Quotient.mk'' z = q ∧
            ∃ t, z.1 (pairs t).1 = 0 ∧ z.1 (pairs t).2 = 0) ∧
      ¬ (multiprojectiveClassGroupEquiv hdims α 0 ≤ multiprojectiveClassGroupEquiv hdims δ 0 +
          (Finset.univ.filter fun p : Fin 3 × Fin 3 ↦ p.1 < p.2).sup'
            (orderedPairs_nonempty_of_two_le (by decide))
            fun p ↦ multiprojectiveClassGroupEquiv hdims (Φ.coxRayWeight (ι p.1)) 0 +
              multiprojectiveClassGroupEquiv hdims (Φ.coxRayWeight (ι p.2)) 0) := by
  intro hdims Φ α δ
  let ι := p2xp2FirstFactorEmb hdims
  let y₀ : Φ.Ray := multiprojectiveRayEquiv hdims ⟨1, none⟩
  let y₁ : Φ.Ray := multiprojectiveRayEquiv hdims ⟨1, some ⟨0, by decide⟩⟩
  let y₂ : Φ.Ray := multiprojectiveRayEquiv hdims ⟨1, some ⟨1, by decide⟩⟩
  let a : Φ.Ray → ℂ := fun r ↦ (multiprojectiveRadialRelation hdims 0 r : ℂ)
  have ha : Φ.IsRayRelation ℂ a := (isRayRelation_multiprojectiveRadialRelation hdims 0).intCast ℂ
  have hwt (j : Fin 3) : Φ.coxRayWeight (ι j) = δ :=
    (multiprojectiveClassGroupEquiv hdims).injective (by
      change multiprojectiveClassGroupEquiv hdims ((multiprojectiveFan ![2, 2]).coxRayWeight
        (multiprojectiveRayEquiv hdims ⟨0, p2xp2Idx j⟩)) = multiprojectiveClassGroupEquiv hdims δ
      rw [multiprojectiveClassGroupEquiv_coxRayWeight, AddEquiv.apply_symm_apply]
      ext m; fin_cases m <;> decide)
  have hα (j : Fin 3) : (5 : ℕ) • Φ.coxRayWeight (ι j) = α :=
    (multiprojectiveClassGroupEquiv hdims).injective (by
      rw [map_nsmul, hwt j, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
      ext m; fin_cases m <;> decide)
  have ha_out : ∀ r ∉ Set.range ι, a r = 0 := fun r hr ↦ by
    simp [a, mt (mem_range_p2xp2FirstFactorEmb_iff hdims r).2 hr]
  have hew : Φ.eulerWeight a ha α = 5 := by
    rw [Φ.eulerWeight_intCast (isRayRelation_multiprojectiveRadialRelation hdims 0) ℂ α,
      eulerWeight_multiprojectiveRadialRelation, AddEquiv.apply_symm_apply]; rfl
  obtain ⟨hhom, hf_nc, hreg, hX₁_supp, -, hinv₁, hnot_lie₁, hX₁_rad⟩ :=
    fermatSubspaceField_spec (by decide) ι (hwt 0) 4 (by decide) hα ha (fun j ↦ by simp [a, ι])
      ha_out hew
  have hy₀₁ : Φ.coxRayWeight y₀ = Φ.coxRayWeight y₁ :=
    (multiprojectiveClassGroupEquiv hdims).injective (by dsimp only [Φ, y₀, y₁]; rw [
      multiprojectiveClassGroupEquiv_coxRayWeight, multiprojectiveClassGroupEquiv_coxRayWeight])
  have hy₁₂ : Φ.coxRayWeight y₁ = Φ.coxRayWeight y₂ :=
    (multiprojectiveClassGroupEquiv hdims).injective (by dsimp only [Φ, y₁, y₂]; rw [
      multiprojectiveClassGroupEquiv_coxRayWeight, multiprojectiveClassGroupEquiv_coxRayWeight])
  have hy₀_out : y₀ ∉ Set.range ι := fun hr ↦ by
    have h := (mem_range_p2xp2FirstFactorEmb_iff hdims y₀).1 hr; simp [y₀] at h
  have hy₁_out : y₁ ∉ Set.range ι := fun hr ↦ by
    have h := (mem_range_p2xp2FirstFactorEmb_iff hdims y₁).1 hr; simp [y₁] at h
  have hy₂_out : y₂ ∉ Set.range ι := fun hr ↦ by
    have h := (mem_range_p2xp2FirstFactorEmb_iff hdims y₂).1 hr; simp [y₂] at h
  have hy₀₁_ne : y₀ ≠ y₁ := (multiprojectiveRayEquiv hdims).injective.ne (fun h ↦ by cases h)
  have hy₀₂_ne : y₀ ≠ y₂ := (multiprojectiveRayEquiv hdims).injective.ne (fun h ↦ by cases h)
  have hy₁₂_ne : y₁ ≠ y₂ := (multiprojectiveRayEquiv hdims).injective.ne (by decide)
  obtain ⟨hX₂_supp, hinv, hnontriv⟩ := fermatShear2Field_spec ι (hwt 1) (hwt 2) hy₀₁ hy₁₂
    hy₀₁_ne hy₀₂_ne hy₁₂_ne (fun h ↦ hy₀_out ⟨1, h⟩) (fun h ↦ hy₀_out ⟨2, h⟩) hy₀_out hy₁_out
    4 hX₁_rad hinv₁
  let X₁ := fermatSubspaceField Φ (by decide) ι (hwt 0)
  let X₂ := fermatShear2Field Φ (ι 1) (ι 2) y₀ y₁ y₂ (hwt 1) (hwt 2) hy₀₁ hy₁₂
  let X := X₁ + X₂
  let f : Φ.CoxRing ℂ := fermatPoly ι 4
  have hqs : IsQuasiSmoothHypersurface Φ f := by
    rw [isQuasiSmoothHypersurface_def]; intro z hz _ hp
    rw [Fan.mem_coxRegularOpen_iff, mem_coxIrrelevantLocus_multiprojectiveFan_iff hdims] at hz
    push Not at hz; obtain ⟨l, hl⟩ := hz 0
    obtain ⟨j, hj⟩ := (mem_range_p2xp2FirstFactorEmb_iff hdims
      (multiprojectiveRayEquiv hdims ⟨0, l⟩)).2 (by simp)
    exact hl (hj ▸ eval_fermatPoly_pderiv_eq_zero ι 4 (hp (ι j)))
  have hsing_ne : (toricFoliationSingularLocus Φ X).Nonempty := by
    let z₀ : Φ.Ray → ℂ := fun r ↦ if r = ι 0 ∨ r = y₀ then 1 else 0
    have hz₀_reg : z₀ ∈ Φ.coxRegularOpen ℂ := by
      rw [Fan.mem_coxRegularOpen_iff, mem_coxIrrelevantLocus_multiprojectiveFan_iff hdims]
      push Not; intro k; fin_cases k
      · exact ⟨none, by change z₀ (ι 0) ≠ 0; simp [z₀]⟩
      · exact ⟨none, by change z₀ y₀ ≠ 0; simp [z₀]⟩
    refine ⟨Quotient.mk'' ⟨z₀, hz₀_reg⟩, (mem_toricFoliationSingularLocus_iff Φ X _).2
      ⟨⟨z₀, hz₀_reg⟩, Φ.radialDerivation a, Φ.mem_lieAlgebraSpan_iff.2 ⟨a, ha, rfl⟩,
        fun r ↦ ?_, rfl⟩⟩
    have hz₀_val : z₀ (ι 0) = 1 := by simp [z₀]
    have hzy₁ : z₀ y₁ = 0 := by
      have h10 : y₁ ≠ ι 0 := fun h ↦ hy₁_out ⟨0, h.symm⟩
      simp [z₀, hy₀₁_ne.symm, h10]
    have hzy₂ : z₀ y₂ = 0 := by
      have h20 : y₂ ≠ ι 0 := fun h ↦ hy₂_out ⟨0, h.symm⟩
      simp [z₀, hy₀₂_ne.symm, h20]
    obtain ⟨⟨k, j⟩, rfl⟩ := (multiprojectiveRayEquiv hdims).surjective r
    rw [Φ.radialDerivation_X, QuasiHomogeneousVectorField.add_coeff]
    rcases (by revert k; decide : k = 0 ∨ k = 1) with rfl | rfl
    · have ha1 : a (multiprojectiveRayEquiv hdims ⟨0, j⟩) = 1 := by simp [a]
      have hX₂_0 : X₂.coeff (multiprojectiveRayEquiv hdims ⟨0, j⟩) = 0 :=
        hX₂_supp _ ((mem_range_p2xp2FirstFactorEmb_iff hdims _).2 (by simp))
      obtain ⟨t, ht⟩ := (mem_range_p2xp2FirstFactorEmb_iff hdims
        (multiprojectiveRayEquiv hdims ⟨0, j⟩)).2 (by simp)
      rw [hX₂_0, add_zero, ha1, ← ht]
      change MvPolynomial.eval z₀ ((1 : ℂ) • MvPolynomial.X (ι t)) = MvPolynomial.eval z₀
        (if ι t ∈ Set.range ι then MvPolynomial.X (ι 0) * MvPolynomial.X (ι t) else 0)
      rw [ite_eq_left_iff.2 fun h ↦ (h ⟨t, rfl⟩).elim]
      simp [hz₀_val]
    · have ha0 : a (multiprojectiveRayEquiv hdims ⟨1, j⟩) = 0 := by simp [a]
      have hX₁_0 : X₁.coeff (multiprojectiveRayEquiv hdims ⟨1, j⟩) = 0 :=
        hX₁_supp _ (fun hr ↦ by
          have := (mem_range_p2xp2FirstFactorEmb_iff hdims _).1 hr; simp at this)
      rw [ha0, zero_smul, map_zero, hX₁_0, zero_add]
      cases j with
      | none =>
        change 0 = MvPolynomial.eval z₀
          (if y₀ = y₀ then MvPolynomial.X (ι 1) * MvPolynomial.X y₁
          else if y₀ = y₁ then MvPolynomial.X (ι 2) * MvPolynomial.X y₂ else 0)
        rw [ite_eq_left rfl, map_mul, MvPolynomial.eval_X,
          MvPolynomial.eval_X, hzy₁, mul_zero]
      | some l =>
        fin_cases l
        · change 0 = MvPolynomial.eval z₀
            (if y₁ = y₀ then MvPolynomial.X (ι 1) * MvPolynomial.X y₁
            else if y₁ = y₁ then MvPolynomial.X (ι 2) * MvPolynomial.X y₂ else 0)
          rw [ite_eq_right (fun h ↦ (hy₀₁_ne h.symm).elim), ite_eq_left rfl,
            map_mul, MvPolynomial.eval_X, MvPolynomial.eval_X, hzy₂, mul_zero]
        · change 0 = MvPolynomial.eval z₀
            (if y₂ = y₀ then MvPolynomial.X (ι 1) * MvPolynomial.X y₁
            else if y₂ = y₁ then MvPolynomial.X (ι 2) * MvPolynomial.X y₂ else 0)
          rw [ite_eq_right (fun h ↦ (hy₀₂_ne h.symm).elim),
            ite_eq_right (fun h ↦ (hy₁₂_ne h.symm).elim), map_zero]
  have hsing_codim : ∃ pairs : Fin 4 → Φ.Ray × Φ.Ray,
      (∀ t, (pairs t).1 ≠ (pairs t).2 ∧
        RingTheory.Sequence.IsRegular (Φ.CoxRing ℂ)
          [(MvPolynomial.X (pairs t).1 : Φ.CoxRing ℂ), MvPolynomial.X (pairs t).2]) ∧
      ∀ q ∈ toricFoliationSingularLocus Φ X,
        ∃ z : Φ.coxRegularOpen ℂ, Quotient.mk'' z = q ∧
          ∃ t, z.1 (pairs t).1 = 0 ∧ z.1 (pairs t).2 = 0 := by
    let pairs : Fin 4 → Φ.Ray × Φ.Ray :=
      ![(y₁, y₂), (ι 1, y₂), (ι 2, y₁), (ι 1, ι 2)]
    refine ⟨pairs, fun t ↦ ?_, fun q hq ↦ ?_⟩
    · fin_cases t <;> dsimp [pairs]
      · exact ⟨hy₁₂_ne, isRegular_pair_X y₁ y₂ hy₁₂_ne⟩
      · exact ⟨fun h ↦ hy₂_out ⟨1, h⟩, isRegular_pair_X (ι 1) y₂ (fun h ↦ hy₂_out ⟨1, h⟩)⟩
      · exact ⟨fun h ↦ hy₁_out ⟨2, h⟩, isRegular_pair_X (ι 2) y₁ (fun h ↦ hy₁_out ⟨2, h⟩)⟩
      · exact ⟨ι.injective.ne (by decide),
          isRegular_pair_X (ι 1) (ι 2) (ι.injective.ne (by decide))⟩
    · obtain ⟨z, R, hR, hEval, hqz⟩ := (mem_toricFoliationSingularLocus_iff Φ X q).1 hq
      obtain ⟨b, hb, rfl⟩ := Φ.mem_lieAlgebraSpan_iff.1 hR
      have hpair := fermatShear2_singularLocus_pairs (r₁ := ι 1) (r₂ := ι 2)
        hy₀₁_ne hy₀₂_ne hy₁₂_ne rfl
        ⟨hX₁_supp y₀ hy₀_out, hX₁_supp y₁ hy₁_out, hX₁_supp y₂ hy₂_out⟩
        (by simp [X₂, fermatShear2Field])
        (by simp [X₂, fermatShear2Field, hy₀₁_ne.symm])
        (by simp [X₂, fermatShear2Field, hy₀₂_ne.symm, hy₁₂_ne.symm])
        ⟨isRayRelation_p2xp2_factor1 hdims hb 0, isRayRelation_p2xp2_factor1 hdims hb 1⟩ hEval
      refine ⟨z, hqz, ?_⟩
      rcases hpair with h | h | h | h
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
      · exact ⟨2, h⟩
      · exact ⟨3, h⟩
  refine ⟨ι, a, ha, f, X, X₁, X₂, isComplete_multiprojectiveFan _,
    isSimplicial_multiprojectiveFan _,
    hhom, hf_nc, hqs, hreg, ha_out, hew ▸ by norm_num, rfl, hX₁_supp, hX₂_supp, hinv₁, hinv,
    hnot_lie₁, hnontriv, hsing_ne, hsing_codim, ?_⟩
  rw [sup_fin3_pair_eq fun p _ ↦ by rw [hwt p.1, hwt p.2, AddEquiv.apply_symm_apply]; rfl,
    AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]; decide

private theorem isRayRelation_rationalScroll000_fiber {hn : 2 ≤ 3}
    {b : (rationalScrollFan hn (![0, 0, 0] : Fin 3 → ℤ)).Ray → ℂ}
    (hb : (rationalScrollFan hn (![0, 0, 0] : Fin 3 → ℤ)).IsRayRelation ℂ b) (j : Fin 3) :
    b (rationalScrollRayEquiv hn (![0, 0, 0] : Fin 3 → ℤ) (Sum.inr 0)) =
      b (rationalScrollRayEquiv hn (![0, 0, 0] : Fin 3 → ℤ) (Sum.inr j)) := by
  let _ := Fintype.ofFinite (rationalScrollFan hn (![0, 0, 0] : Fin 3 → ℤ)).Ray
  fin_cases j <;> dsimp only
  · rfl
  · let m : (Fin 3 → ℤ) →+ ℤ := Pi.evalAddMonoidHom (fun _ : Fin 3 ↦ ℤ) 1
    have hm := (Fan.isRayRelation_iff (rationalScrollFan hn (![0, 0, 0] : Fin 3 → ℤ))).1 hb m
    rw [← Equiv.sum_comp (rationalScrollRayEquiv hn (![0, 0, 0] : Fin 3 → ℤ)),
      Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_three] at hm
    simp only [m, Pi.evalAddMonoidHom_apply, rayGenerator_rationalScrollRayEquiv,
      scrollGenerator_inl_zero, scrollGenerator_inl_one, scrollGenerator_inr, Pi.single_apply,
      Fin.sum_univ_three] at hm
    norm_num at hm; exact eq_of_neg_add_eq_zero hm
  · let m : (Fin 3 → ℤ) →+ ℤ := Pi.evalAddMonoidHom (fun _ : Fin 3 ↦ ℤ) 2
    have hm := (Fan.isRayRelation_iff (rationalScrollFan hn (![0, 0, 0] : Fin 3 → ℤ))).1 hb m
    rw [← Equiv.sum_comp (rationalScrollRayEquiv hn (![0, 0, 0] : Fin 3 → ℤ)),
      Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_three] at hm
    simp only [m, Pi.evalAddMonoidHom_apply, rayGenerator_rationalScrollRayEquiv,
      scrollGenerator_inl_zero, scrollGenerator_inl_one, scrollGenerator_inr, Pi.single_apply,
      Fin.sum_univ_three] at hm
    norm_num at hm; exact eq_of_neg_add_eq_zero hm

/-- On `𝔽(0, 0, 0) = rationalScrollFan _ ![0, 0, 0]`, there exist a base ray subfamily `ι`, a
quasi-smooth base quintic `f` of bidegree `(5, 0)` with regular gradient sequence along `ι`, and a
bidegree-`(1, 0)` decomposition `X = X₁ + X₂` with `ToricFoliation.IsNontrivial ⟦X⟧`, nonempty
singular locus `Sing(X)` of codimension `≥ 2` (covered by codimension-`2` regular coordinate
strata), `X₁` supported on `Set.range ι`, and `X₁.toDerivation ∉ lieAlgebraSpan ℂ` leaving
`{f = 0}` invariant while `deg(V)₁ = 5 > 3`. -/
theorem errata_poincare_two_rationalScroll :
    let hn : 2 ≤ 3 := by decide
    let a₀ : Fin 3 → ℤ := ![0, 0, 0]
    let Φ := rationalScrollFan hn a₀
    let α := (rationalScrollClassGroupEquiv hn a₀).symm (5, 0)
    let δ := (rationalScrollClassGroupEquiv hn a₀).symm (1, 0)
    let a : Φ.Ray → ℂ := fun r ↦ (rationalScrollRadialRelation1 hn a₀ r : ℂ)
    let ha : Φ.IsRayRelation ℂ a := (isRayRelation_rationalScrollRadialRelation1 hn a₀).intCast ℂ
    ∃ (ι : Fin 2 ↪ Φ.Ray) (f : Φ.CoxRing ℂ) (X X₁ X₂ : QuasiHomogeneousVectorField Φ δ),
      IsQuasiSmoothHypersurface Φ f ∧ f ∈ Φ.coxHomogeneousSubmodule ℂ α ∧
      RingTheory.Sequence.IsRegular (Φ.CoxRing ℂ)
        (List.ofFn fun j : Fin 2 ↦ MvPolynomial.pderiv (ι j) f) ∧
      (∀ r ∉ Set.range ι, a r = 0) ∧ Φ.eulerWeight a ha α ≠ 0 ∧ X = X₁ + X₂ ∧
      (∀ r ∉ Set.range ι, X₁.coeff r = 0) ∧ (∀ r ∈ Set.range ι, X₂.coeff r = 0) ∧
      IsFoliationInvariantHypersurface Φ X₁ f ∧
      IsFoliationInvariantHypersurface Φ X f ∧ X₁.toDerivation ∉ Φ.lieAlgebraSpan ℂ ∧
      ToricFoliation.IsNontrivial (⟦X⟧ : ToricFoliation Φ δ) ∧
      (toricFoliationSingularLocus Φ X).Nonempty ∧
      (∃ pairs : Fin 4 → Φ.Ray × Φ.Ray,
        (∀ t, (pairs t).1 ≠ (pairs t).2 ∧
          RingTheory.Sequence.IsRegular (Φ.CoxRing ℂ)
            [(MvPolynomial.X (pairs t).1 : Φ.CoxRing ℂ), MvPolynomial.X (pairs t).2]) ∧
        ∀ q ∈ toricFoliationSingularLocus Φ X,
          ∃ z : Φ.coxRegularOpen ℂ, Quotient.mk'' z = q ∧
            ∃ t, z.1 (pairs t).1 = 0 ∧ z.1 (pairs t).2 = 0) ∧
      ¬ ((rationalScrollClassGroupEquiv hn a₀ α).1 ≤
          (rationalScrollClassGroupEquiv hn a₀ δ).1 + 2) := by
  intro hn a₀ Φ α δ a ha
  let ι : Fin 2 ↪ Φ.Ray := ⟨fun j ↦ rationalScrollRayEquiv hn a₀ (Sum.inl j),
    fun _ _ hij ↦ Sum.inl.inj ((rationalScrollRayEquiv hn a₀).injective hij)⟩
  let y₀ := rationalScrollRayEquiv hn a₀ (Sum.inr 0)
  let y₁ := rationalScrollRayEquiv hn a₀ (Sum.inr 1)
  let y₂ := rationalScrollRayEquiv hn a₀ (Sum.inr 2)
  have hwt (j : Fin 2) : Φ.coxRayWeight (ι j) = δ :=
    (rationalScrollClassGroupEquiv hn a₀).injective (by
      change rationalScrollClassGroupEquiv hn a₀ ((rationalScrollFan hn a₀).coxRayWeight
        (rationalScrollRayEquiv hn a₀ (Sum.inl j))) = rationalScrollClassGroupEquiv hn a₀ δ
      rw [rationalScrollClassGroupEquiv_coxRayWeight_inl, AddEquiv.apply_symm_apply])
  have hα (j : Fin 2) : (5 : ℕ) • Φ.coxRayWeight (ι j) = α :=
    (rationalScrollClassGroupEquiv hn a₀).injective (by
      rw [map_nsmul, hwt j, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]; rfl)
  have ha_out : ∀ r ∉ Set.range ι, a r = 0 := fun r hr ↦ by
    obtain ⟨s | j, rfl⟩ := (rationalScrollRayEquiv hn a₀).surjective r
    · exact (hr ⟨s, rfl⟩).elim
    · fin_cases j <;> simp [a, a₀]
  have hew : Φ.eulerWeight a ha α = 5 := by
    rw [Φ.eulerWeight_intCast (isRayRelation_rationalScrollRadialRelation1 hn a₀) ℂ α,
      eulerWeight_rationalScrollRadialRelation1, AddEquiv.apply_symm_apply]; rfl
  obtain ⟨hhom, -, hreg, hX₁_supp, -, hinv₁, hnot_lie₁, hX₁_rad⟩ :=
    fermatSubspaceField_spec (by decide) ι (hwt 0) 4 (by decide) hα ha
      (fun j ↦ by change ((rationalScrollRadialRelation1 hn a₀
        (rationalScrollRayEquiv hn a₀ (Sum.inl j)) : ℤ) : ℂ) = 1; simp) ha_out hew
  have hy₀₁ : Φ.coxRayWeight y₀ = Φ.coxRayWeight y₁ :=
    (rationalScrollClassGroupEquiv hn a₀).injective (by
      dsimp only [Φ, y₀, y₁]
      rw [rationalScrollClassGroupEquiv_coxRayWeight_inr,
        rationalScrollClassGroupEquiv_coxRayWeight_inr]; simp [a₀])
  have hy₁₂ : Φ.coxRayWeight y₁ = Φ.coxRayWeight y₂ :=
    (rationalScrollClassGroupEquiv hn a₀).injective (by
      dsimp only [Φ, y₁, y₂]
      rw [rationalScrollClassGroupEquiv_coxRayWeight_inr,
        rationalScrollClassGroupEquiv_coxRayWeight_inr]; simp [a₀])
  have hy₀_out : y₀ ∉ Set.range ι := by
    rintro ⟨j, hj⟩; cases (rationalScrollRayEquiv hn a₀).injective hj
  have hy₁_out : y₁ ∉ Set.range ι := by
    rintro ⟨j, hj⟩; cases (rationalScrollRayEquiv hn a₀).injective hj
  have hy₂_out : y₂ ∉ Set.range ι := by
    rintro ⟨j, hj⟩; cases (rationalScrollRayEquiv hn a₀).injective hj
  have hy₀₁_ne : y₀ ≠ y₁ := (rationalScrollRayEquiv hn a₀).injective.ne (by decide)
  have hy₀₂_ne : y₀ ≠ y₂ := (rationalScrollRayEquiv hn a₀).injective.ne (by decide)
  have hy₁₂_ne : y₁ ≠ y₂ := (rationalScrollRayEquiv hn a₀).injective.ne (by decide)
  obtain ⟨hX₂_supp, hinv, hnontriv⟩ := fermatShear2Field_spec ι (hwt 1) (hwt 0) hy₀₁ hy₁₂
    hy₀₁_ne hy₀₂_ne hy₁₂_ne (fun h ↦ hy₀_out ⟨1, h⟩) (fun h ↦ hy₀_out ⟨0, h⟩) hy₀_out hy₁_out
    4 hX₁_rad hinv₁
  let X₁ := fermatSubspaceField Φ (by decide) ι (hwt 0)
  let X₂ := fermatShear2Field Φ (ι 1) (ι 0) y₀ y₁ y₂ (hwt 1) (hwt 0) hy₀₁ hy₁₂
  let X := X₁ + X₂
  let f : Φ.CoxRing ℂ := fermatPoly ι 4
  have hqs : IsQuasiSmoothHypersurface Φ f := by
    rw [isQuasiSmoothHypersurface_def]; intro z hz _ hp
    rw [Fan.mem_coxRegularOpen_iff, mem_coxIrrelevantLocus_rationalScrollFan_iff hn a₀] at hz
    push Not at hz; obtain ⟨j, hj⟩ := hz.1; exact hj (eval_fermatPoly_pderiv_eq_zero ι 4 (hp (ι j)))
  have hsing_ne : (toricFoliationSingularLocus Φ X).Nonempty := by
    let z₀ : Φ.Ray → ℂ := fun r ↦ if r = ι 0 ∨ r = y₀ then 1 else 0
    have hz₀_reg : z₀ ∈ Φ.coxRegularOpen ℂ := by
      rw [Fan.mem_coxRegularOpen_iff, mem_coxIrrelevantLocus_rationalScrollFan_iff hn a₀]
      push Not; refine ⟨⟨0, by change z₀ (ι 0) ≠ 0; simp [z₀]⟩, ⟨0, by change z₀ y₀ ≠ 0; simp [z₀]⟩⟩
    refine ⟨Quotient.mk'' ⟨z₀, hz₀_reg⟩, (mem_toricFoliationSingularLocus_iff Φ X _).2
      ⟨⟨z₀, hz₀_reg⟩, Φ.radialDerivation a, Φ.mem_lieAlgebraSpan_iff.2 ⟨a, ha, rfl⟩,
        fun r ↦ ?_, rfl⟩⟩
    have hz₀_val : z₀ (ι 0) = 1 := by simp [z₀]
    have hzy₁ : z₀ y₁ = 0 := by
      have h10 : y₁ ≠ ι 0 := fun h ↦ hy₁_out ⟨0, h.symm⟩
      simp [z₀, hy₀₁_ne.symm, h10]
    have hzy₂ : z₀ y₂ = 0 := by
      have h20 : y₂ ≠ ι 0 := fun h ↦ hy₂_out ⟨0, h.symm⟩
      simp [z₀, hy₀₂_ne.symm, h20]
    obtain ⟨s | j, rfl⟩ := (rationalScrollRayEquiv hn a₀).surjective r
    · rw [Φ.radialDerivation_X, QuasiHomogeneousVectorField.add_coeff,
        show (rationalScrollRayEquiv hn a₀) (Sum.inl s) = ι s from rfl,
        hX₂_supp _ ⟨s, rfl⟩, add_zero]
      have ha1 : a (ι s) = 1 := by
        change ((rationalScrollRadialRelation1 hn a₀ (rationalScrollRayEquiv hn a₀ (Sum.inl s)) :
          ℤ) : ℂ) = 1
        rw [rationalScrollRadialRelation1_apply_ray]; norm_num
      rw [ha1]
      change MvPolynomial.eval z₀ ((1 : ℂ) • MvPolynomial.X (ι s)) = MvPolynomial.eval z₀
        (if ι s ∈ Set.range ι then MvPolynomial.X (ι 0) * MvPolynomial.X (ι s) else 0)
      rw [ite_eq_left_iff.2 fun h ↦ (h ⟨s, rfl⟩).elim]
      simp [hz₀_val]
    · rw [Φ.radialDerivation_X, QuasiHomogeneousVectorField.add_coeff,
        ha_out _ (by rintro ⟨s, hs⟩; cases (rationalScrollRayEquiv hn a₀).injective hs),
        zero_smul, map_zero,
        hX₁_supp _ (by rintro ⟨s, hs⟩; cases (rationalScrollRayEquiv hn a₀).injective hs),
        zero_add]
      fin_cases j
      · change 0 = MvPolynomial.eval z₀
          (if y₀ = y₀ then MvPolynomial.X (ι 1) * MvPolynomial.X y₁
          else if y₀ = y₁ then MvPolynomial.X (ι 0) * MvPolynomial.X y₂ else 0)
        rw [ite_eq_left rfl, map_mul, MvPolynomial.eval_X,
          MvPolynomial.eval_X, hzy₁, mul_zero]
      · change 0 = MvPolynomial.eval z₀
          (if y₁ = y₀ then MvPolynomial.X (ι 1) * MvPolynomial.X y₁
          else if y₁ = y₁ then MvPolynomial.X (ι 0) * MvPolynomial.X y₂ else 0)
        rw [ite_eq_right (fun h ↦ (hy₀₁_ne h.symm).elim), ite_eq_left rfl,
          map_mul, MvPolynomial.eval_X, MvPolynomial.eval_X, hzy₂, mul_zero]
      · change 0 = MvPolynomial.eval z₀
          (if y₂ = y₀ then MvPolynomial.X (ι 1) * MvPolynomial.X y₁
          else if y₂ = y₁ then MvPolynomial.X (ι 0) * MvPolynomial.X y₂ else 0)
        rw [ite_eq_right (fun h ↦ (hy₀₂_ne h.symm).elim),
          ite_eq_right (fun h ↦ (hy₁₂_ne h.symm).elim), map_zero]
  have hsing_codim : ∃ pairs : Fin 4 → Φ.Ray × Φ.Ray,
      (∀ t, (pairs t).1 ≠ (pairs t).2 ∧
        RingTheory.Sequence.IsRegular (Φ.CoxRing ℂ)
          [(MvPolynomial.X (pairs t).1 : Φ.CoxRing ℂ), MvPolynomial.X (pairs t).2]) ∧
      ∀ q ∈ toricFoliationSingularLocus Φ X,
        ∃ z : Φ.coxRegularOpen ℂ, Quotient.mk'' z = q ∧
          ∃ t, z.1 (pairs t).1 = 0 ∧ z.1 (pairs t).2 = 0 := by
    let pairs : Fin 4 → Φ.Ray × Φ.Ray :=
      ![(y₁, y₂), (ι 1, y₂), (ι 0, y₁), (ι 1, ι 0)]
    refine ⟨pairs, fun t ↦ ?_, fun q hq ↦ ?_⟩
    · fin_cases t <;> dsimp [pairs]
      · exact ⟨hy₁₂_ne, isRegular_pair_X y₁ y₂ hy₁₂_ne⟩
      · exact ⟨fun h ↦ hy₂_out ⟨1, h⟩, isRegular_pair_X (ι 1) y₂ (fun h ↦ hy₂_out ⟨1, h⟩)⟩
      · exact ⟨fun h ↦ hy₁_out ⟨0, h⟩, isRegular_pair_X (ι 0) y₁ (fun h ↦ hy₁_out ⟨0, h⟩)⟩
      · exact ⟨ι.injective.ne (by decide),
          isRegular_pair_X (ι 1) (ι 0) (ι.injective.ne (by decide))⟩
    · obtain ⟨z, R, hR, hEval, hqz⟩ := (mem_toricFoliationSingularLocus_iff Φ X q).1 hq
      obtain ⟨b, hb, rfl⟩ := Φ.mem_lieAlgebraSpan_iff.1 hR
      have hpair := fermatShear2_singularLocus_pairs (r₁ := ι 1) (r₂ := ι 0)
        hy₀₁_ne hy₀₂_ne hy₁₂_ne rfl
        ⟨hX₁_supp y₀ hy₀_out, hX₁_supp y₁ hy₁_out, hX₁_supp y₂ hy₂_out⟩
        (by simp [X₂, fermatShear2Field])
        (by simp [X₂, fermatShear2Field, hy₀₁_ne.symm])
        (by simp [X₂, fermatShear2Field, hy₀₂_ne.symm, hy₁₂_ne.symm])
        ⟨isRayRelation_rationalScroll000_fiber hb 1, isRayRelation_rationalScroll000_fiber hb 2⟩
        hEval
      refine ⟨z, hqz, ?_⟩
      rcases hpair with h | h | h | h
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
      · exact ⟨2, h⟩
      · exact ⟨3, h⟩
  exact ⟨ι, f, X, X₁, X₂, hqs, hhom, hreg, ha_out, hew ▸ by norm_num, rfl, hX₁_supp, hX₂_supp,
    hinv₁, hinv, hnot_lie₁, hnontriv, hsing_ne, hsing_codim,
    by rw [AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]; decide⟩

/-- On `ℙ_{Δ(0,2,1)} = toricSurface021Fan`, the Fermat sextic `z₁⁶ + z₂⁶ + z₃⁶` of bidegree
`(6, 0)` is strongly quasi-smooth and invariant under `X = z₁ • R` of bidegree `(1, 0)`, with
`X.toDerivation ∉ lieAlgebraSpan ℂ`, `X.toDerivation ∈ radialModule ℂ`, and `deg(V)₁ = 6 > 3`. -/
theorem errata_tor1_lieAlgebraSpan :
    let Φ := toricSurface021Fan; let α₆ := toricSurface021ClassGroupEquiv.symm (6, 0)
    let δ₁ := toricSurface021ClassGroupEquiv.symm (1, 0)
    ∃ (f : Φ.CoxRing ℂ) (X : QuasiHomogeneousVectorField Φ δ₁),
      Φ.IsComplete ∧ Φ.IsSimplicial ∧ ¬ Φ.IsRegular ∧ f ∈ Φ.coxHomogeneousSubmodule ℂ α₆ ∧
      f ∉ Set.range (MvPolynomial.C : ℂ → Φ.CoxRing ℂ) ∧ IsStronglyQuasiSmoothHypersurface Φ f ∧
      IsFoliationInvariantHypersurface Φ X f ∧ X.toDerivation ∉ Φ.lieAlgebraSpan ℂ ∧
      X.toDerivation ∈ Φ.radialModule ℂ ∧
      ¬ ((toricSurface021ClassGroupEquiv α₆).1 ≤ (toricSurface021ClassGroupEquiv δ₁).1 + 2) := by
  intro Φ α₆ δ₁; let ρ := toricSurface021RayEquiv
  have hw0 : Φ.coxRayWeight (ρ.toEmbedding 0) = δ₁ := toricSurface021ClassGroupEquiv.injective (by
    dsimp only [Φ, ρ, Equiv.toEmbedding_apply, δ₁]
    rw [toricSurface021ClassGroupEquiv_coxRayWeight_zero, AddEquiv.apply_symm_apply])
  have hα (j : Fin 3) : (6 : ℕ) • Φ.coxRayWeight (ρ.toEmbedding j) = α₆ := by
    apply toricSurface021ClassGroupEquiv.injective; rw [map_nsmul, AddEquiv.apply_symm_apply]
    fin_cases j <;> dsimp [Φ, ρ] <;> [rw [toricSurface021ClassGroupEquiv_coxRayWeight_zero];
      rw [toricSurface021ClassGroupEquiv_coxRayWeight_one];
      rw [toricSurface021ClassGroupEquiv_coxRayWeight_two]] <;> decide
  let a : Φ.Ray → ℂ := fun r ↦ (toricSurface021RadialRelation r : ℂ)
  have ha : Φ.IsRayRelation ℂ a := isRayRelation_toricSurface021RadialRelation.intCast ℂ
  have hew : Φ.eulerWeight a ha α₆ = 6 := by
    rw [Φ.eulerWeight_intCast isRayRelation_toricSurface021RadialRelation ℂ α₆,
      eulerWeight_toricSurface021RadialRelation, AddEquiv.apply_symm_apply]; rfl
  obtain ⟨hhom, hf_nc, -, -, -, hinv, hnot_lie, hmem_rad⟩ :=
    fermatSubspaceField_spec (by decide) ρ.toEmbedding hw0 5 (by decide) hα ha (fun _ ↦ by simp [a])
      (fun r hr ↦ (hr ⟨ρ.symm r, ρ.apply_symm_apply r⟩).elim) hew
  exact ⟨_, fermatSubspaceField Φ (by decide) ρ.toEmbedding hw0, isComplete_toricSurface021Fan,
    isSimplicial_toricSurface021Fan, not_isRegular_toricSurface021Fan, hhom, hf_nc,
    fermat3_stronglyQuasiSmooth ρ 5, hinv, hnot_lie, hmem_rad,
    by rw [AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]; decide⟩

/-- On `ℙ³ = weightedProjectiveFan hω`, for `c = ![1, 0]` (`c ≠ 0`, `c 1 = 0`), the Fermat pencil
member `f_c = z₀² + z₁²` is homogeneous of degree `2` and nonzero yet not quasi-smooth. -/
theorem errata_wps2_not_quasiSmooth_when_coeff_zero :
    let hω := IsWellFormedWeights.stdProj (n := 3) (by decide)
    let Φ := weightedProjectiveFan hω; let ρ := weightedProjectiveRayEquiv hω
    let α₂ := (weightedProjectiveClassGroupEquiv hω).symm 2; let c : Fin 2 → ℂ := ![1, 0]
    let f_c : Φ.CoxRing ℂ := ∑ k : Fin 2, MvPolynomial.C (c k) *
      (MvPolynomial.X (ρ ⟨2 * k.1, by omega⟩) ^ 2 + MvPolynomial.X (ρ ⟨2 * k.1 + 1, by omega⟩) ^ 2)
    c ≠ 0 ∧ f_c = MvPolynomial.X (ρ 0) ^ 2 + MvPolynomial.X (ρ 1) ^ 2 ∧
    f_c ∈ Φ.coxHomogeneousSubmodule ℂ α₂ ∧ f_c ≠ 0 ∧ ¬ IsQuasiSmoothHypersurface Φ f_c := by
  intro hω Φ ρ α₂ c f_c
  have hf_eq : f_c = MvPolynomial.X (ρ 0) ^ 2 + MvPolynomial.X (ρ 1) ^ 2 := by
    simp [f_c, c, Fin.sum_univ_two]
  have ht (j : Fin 4) : (MvPolynomial.X (ρ j) : Φ.CoxRing ℂ) ^ 2 ∈
      Φ.coxHomogeneousSubmodule ℂ α₂ := by
    have h2 : (2 : ℕ) • Φ.coxRayWeight (ρ j) = α₂ :=
      (weightedProjectiveClassGroupEquiv hω).injective (by dsimp only [Φ, ρ, α₂]; rw [map_nsmul,
        weightedProjectiveClassGroupEquiv_coxRayWeight, AddEquiv.apply_symm_apply]; rfl)
    exact h2 ▸ X_pow_mem_coxHomogeneousSubmodule Φ (ρ j) 2
  have hf_ne : f_c ≠ 0 := fun h0 ↦ by
    have hev := congrArg (MvPolynomial.eval (fun r : Φ.Ray ↦ if r = ρ 0 then (1 : ℂ) else 0)) h0
    rw [hf_eq] at hev; simp [ρ.injective.eq_iff] at hev
  refine ⟨fun h ↦ by simpa [c] using congrFun h 0, hf_eq,
    hf_eq ▸ Submodule.add_mem _ (ht 0) (ht 1), hf_ne, ?_⟩
  rw [isQuasiSmoothHypersurface_iff, hf_eq]; push Not
  let z : Φ.Ray → ℂ := fun r ↦ if r = ρ 2 then 1 else 0
  have hz_reg : z ∈ Φ.coxRegularOpen ℂ := by
    rw [Fan.mem_coxRegularOpen_iff, coxIrrelevantLocus_weightedProjectiveFan hω]
    exact fun hz0 ↦ by simpa [z] using congrFun hz0 (ρ 2)
  refine ⟨z, hz_reg, by simp [z, ρ.injective.eq_iff], fun r ↦ ?_⟩
  obtain ⟨j, rfl⟩ := ρ.surjective r; fin_cases j <;> simp [z, ρ.injective.eq_iff]

private noncomputable def tor2SexticVectorField :
    QuasiHomogeneousVectorField toricSurface021Fan
      (toricSurface021ClassGroupEquiv.symm (5, 0)) where
  coeff r := match toricSurface021RayEquiv.symm r with
    | 0 => MvPolynomial.X (toricSurface021RayEquiv 1) ^ 6
    | 1 => MvPolynomial.X (toricSurface021RayEquiv 0) *
        (MvPolynomial.X (toricSurface021RayEquiv 2) ^ 5 -
          MvPolynomial.X (toricSurface021RayEquiv 0) ^ 4 *
            MvPolynomial.X (toricSurface021RayEquiv 1))
    | 2 => -(MvPolynomial.X (toricSurface021RayEquiv 0) *
        MvPolynomial.X (toricSurface021RayEquiv 1) ^ 5)
  homogeneous r := by
    let Φ := toricSurface021Fan; let ρ := toricSurface021RayEquiv
    have hx (j : Fin 3) : (MvPolynomial.X (ρ j) : Φ.CoxRing ℂ) ∈
        Φ.coxHomogeneousSubmodule ℂ (Φ.coxRayWeight (ρ j)) :=
      Φ.coxRayWeight_apply (ρ j) ▸ Φ.X_mem_coxHomogeneousSubmodule ℂ _
    have hmem {P : Φ.CoxRing ℂ} {α β : Φ.ToricClassGroup} (hP : P ∈ Φ.coxHomogeneousSubmodule ℂ α)
        (hEq : toricSurface021ClassGroupEquiv α = toricSurface021ClassGroupEquiv β) :
        P ∈ Φ.coxHomogeneousSubmodule ℂ β := toricSurface021ClassGroupEquiv.injective hEq ▸ hP
    obtain ⟨j, rfl⟩ := ρ.surjective r
    rcases (by fin_cases j <;> decide : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;>
      dsimp only [Φ, ρ] <;> rw [Equiv.symm_apply_apply] <;> dsimp only
    · refine hmem (X_pow_mem_coxHomogeneousSubmodule Φ (ρ 1) 6) ?_
      simp only [map_nsmul, map_add, AddEquiv.apply_symm_apply]
      change (6 : ℕ) • toricSurface021ClassGroupEquiv
        (toricSurface021Fan.coxRayWeight (toricSurface021RayEquiv 1)) =
        (5, 0) + toricSurface021ClassGroupEquiv
          (toricSurface021Fan.coxRayWeight (toricSurface021RayEquiv 0))
      rw [toricSurface021ClassGroupEquiv_coxRayWeight_one,
        toricSurface021ClassGroupEquiv_coxRayWeight_zero]
      decide
    · rw [mul_sub]; refine Submodule.sub_mem _
        (hmem (SetLike.mul_mem_graded (hx 0) (X_pow_mem_coxHomogeneousSubmodule Φ (ρ 2) 5)) ?_)
        (hmem (SetLike.mul_mem_graded (hx 0)
          (SetLike.mul_mem_graded (X_pow_mem_coxHomogeneousSubmodule Φ (ρ 0) 4) (hx 1))) ?_)
      · simp only [map_add, map_nsmul, AddEquiv.apply_symm_apply]
        change toricSurface021ClassGroupEquiv
            (toricSurface021Fan.coxRayWeight (toricSurface021RayEquiv 0)) +
          5 • toricSurface021ClassGroupEquiv
            (toricSurface021Fan.coxRayWeight (toricSurface021RayEquiv 2)) =
          (5, 0) + toricSurface021ClassGroupEquiv
            (toricSurface021Fan.coxRayWeight (toricSurface021RayEquiv 1))
        rw [toricSurface021ClassGroupEquiv_coxRayWeight_zero,
          toricSurface021ClassGroupEquiv_coxRayWeight_two,
          toricSurface021ClassGroupEquiv_coxRayWeight_one]
        decide
      · simp only [map_add, map_nsmul, AddEquiv.apply_symm_apply]
        change toricSurface021ClassGroupEquiv
            (toricSurface021Fan.coxRayWeight (toricSurface021RayEquiv 0)) +
          (4 • toricSurface021ClassGroupEquiv
            (toricSurface021Fan.coxRayWeight (toricSurface021RayEquiv 0)) +
          toricSurface021ClassGroupEquiv
            (toricSurface021Fan.coxRayWeight (toricSurface021RayEquiv 1))) =
          (5, 0) + toricSurface021ClassGroupEquiv
            (toricSurface021Fan.coxRayWeight (toricSurface021RayEquiv 1))
        rw [toricSurface021ClassGroupEquiv_coxRayWeight_zero,
          toricSurface021ClassGroupEquiv_coxRayWeight_one]
        decide
    · refine Submodule.neg_mem _ (hmem (SetLike.mul_mem_graded (hx 0)
        (X_pow_mem_coxHomogeneousSubmodule Φ (ρ 1) 5)) ?_)
      simp only [map_add, map_nsmul, AddEquiv.apply_symm_apply]
      change toricSurface021ClassGroupEquiv
          (toricSurface021Fan.coxRayWeight (toricSurface021RayEquiv 0)) +
        5 • toricSurface021ClassGroupEquiv
          (toricSurface021Fan.coxRayWeight (toricSurface021RayEquiv 1)) =
        (5, 0) + toricSurface021ClassGroupEquiv
          (toricSurface021Fan.coxRayWeight (toricSurface021RayEquiv 2))
      rw [toricSurface021ClassGroupEquiv_coxRayWeight_zero,
        toricSurface021ClassGroupEquiv_coxRayWeight_one,
        toricSurface021ClassGroupEquiv_coxRayWeight_two]
      decide

/-- On `ℙ_{Δ(0,2,1)} = toricSurface021Fan` (`m = 6`), the degree-`(5, 0)` vector field
`X = z₂⁶ ∂₁ + z₁(z₃⁵ - z₁⁴ z₂) ∂₂ - z₁ z₂⁵ ∂₃` leaves `z₁⁶ + z₂⁶ + z₃⁶` invariant, every `a : ℂˣ`
with `a ^ 12 + a ^ 6 - 1 = 0` yields `[1 : a : -a⁻¹] ∉ toricFoliationSingularLocus _ X`, and
`[1 : 0 : 0] ∈ toricFoliationSingularLocus _ X` outside the open torus. -/
theorem errata_tor2_singularLocus_even_m_and_boundary :
    let Φ := toricSurface021Fan; let ρ := toricSurface021RayEquiv
    let δ := toricSurface021ClassGroupEquiv.symm (5, 0)
    let ptTorus (a : ℂˣ) : Φ.coxRegularOpen ℂ :=
      ⟨fun r ↦ match ρ.symm r with | 0 => 1 | 1 => (a : ℂ) | 2 => -((a⁻¹ : ℂˣ) : ℂ), by
        rw [Fan.mem_coxRegularOpen_iff, coxIrrelevantLocus_toricSurface021Fan]
        exact fun h0 ↦ by simpa using congrFun h0 (ρ 0)⟩
    let ptBdry : Φ.coxRegularOpen ℂ := ⟨fun r ↦ if r = ρ 0 then 1 else 0, by
      rw [Fan.mem_coxRegularOpen_iff, coxIrrelevantLocus_toricSurface021Fan]
      exact fun h0 ↦ by simpa using congrFun h0 (ρ 0)⟩
    ∃ X : QuasiHomogeneousVectorField Φ δ, X.coeff (ρ 0) = MvPolynomial.X (ρ 1) ^ 6 ∧
      X.coeff (ρ 1) = MvPolynomial.X (ρ 0) * (MvPolynomial.X (ρ 2) ^ 5 -
        MvPolynomial.X (ρ 0) ^ 4 * MvPolynomial.X (ρ 1)) ∧
      X.coeff (ρ 2) = -(MvPolynomial.X (ρ 0) * MvPolynomial.X (ρ 1) ^ 5) ∧
      IsFoliationInvariantHypersurface Φ X
        (MvPolynomial.X (ρ 0) ^ 6 + MvPolynomial.X (ρ 1) ^ 6 + MvPolynomial.X (ρ 2) ^ 6) ∧
      (∃ a : ℂˣ, (a : ℂ) ^ 12 + (a : ℂ) ^ 6 - 1 = 0) ∧
      (∀ a : ℂˣ, (a : ℂ) ^ 12 + (a : ℂ) ^ 6 - 1 = 0 →
        (Quotient.mk'' (ptTorus a) : Φ.CoxQuotient ℂ) ∉ toricFoliationSingularLocus Φ X) ∧
      (Quotient.mk'' ptBdry : Φ.CoxQuotient ℂ) ∈ toricFoliationSingularLocus Φ X ∧
      ¬ ∃ z : Φ.coxRegularOpen ℂ, (∀ r : Φ.Ray, z.1 r ≠ 0) ∧
        (Quotient.mk'' z : Φ.CoxQuotient ℂ) = Quotient.mk'' ptBdry := by
  intro Φ ρ δ ptTorus ptBdry; let X := tor2SexticVectorField
  have hinv : IsFoliationInvariantHypersurface Φ X
      (MvPolynomial.X (ρ 0) ^ 6 + MvPolynomial.X (ρ 1) ^ 6 + MvPolynomial.X (ρ 2) ^ 6) := by
    rw [isFoliationInvariantHypersurface_def]; refine ⟨0, ?_⟩; let _ := Fintype.ofFinite Φ.Ray
    rw [X.toDerivation_apply, zero_mul, ← Equiv.sum_comp ρ, Fin.sum_univ_three]
    dsimp only [Φ, ρ, X, tor2SexticVectorField]
    simp only [Equiv.symm_apply_apply, map_add, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X,
      Pi.single_apply, toricSurface021RayEquiv.injective.eq_iff]; norm_num; ring
  have hex_root : ∃ a : ℂˣ, (a : ℂ) ^ 12 + (a : ℂ) ^ 6 - 1 = 0 := by
    let p : Polynomial ℂ := Polynomial.X ^ 12 + Polynomial.X ^ 6 - 1
    have hp_deg : p.degree ≠ 0 := fun hdeg ↦ by
      have hc := Polynomial.eq_C_of_degree_le_zero hdeg.le
      have hev : Polynomial.eval (0 : ℂ) p = Polynomial.eval (1 : ℂ) p := by rw [hc]; simp
      simp [p] at hev; norm_num at hev
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_root p hp_deg
    have hx_eq : x ^ 12 + x ^ 6 - 1 = 0 := by simpa [p, Polynomial.IsRoot] using hx
    exact ⟨Units.mk0 x fun h0 ↦ by rw [h0] at hx_eq; norm_num at hx_eq, by simpa using hx_eq⟩
  refine ⟨X, by simp [X, tor2SexticVectorField, ρ], by simp [X, tor2SexticVectorField, ρ],
    by simp [X, tor2SexticVectorField, ρ], hinv, hex_root, ?_, ?_, ?_⟩
  · intro a ha hmem
    obtain ⟨z, R, hR, hEval, hq⟩ := (mem_toricFoliationSingularLocus_iff Φ X _).1 hmem
    obtain ⟨c, rfl⟩ := mem_lieAlgebraSpan_toricSurface021_iff.1 hR
    obtain ⟨g, hg⟩ := Quotient.exact' hq; let w : Φ.Ray → ℂ := (ptTorus a).1
    have hzw : z.1 = g • w := (congrArg Subtype.val hg).symm
    have hprop (j : Fin 3) :
        (c * ((g.evalClass δ : ℂˣ) : ℂ)⁻¹) * w (ρ j) = MvPolynomial.eval w (X.coeff (ρ j)) := by
      have he := hEval (ρ j)
      rw [smul_apply, Φ.radialDerivation_X, one_smul, Algebra.smul_def, map_mul,
        MvPolynomial.algebraMap_eq, MvPolynomial.eval_C, MvPolynomial.eval_X, hzw,
        Φ.smul_coxGroup_apply, Φ.eval_smul_of_mem_coxHomogeneousSubmodule (X.homogeneous (ρ j)) g w,
        Fan.CoxGroup.evalClass_add, Units.val_mul] at he
      have hu : (((g.evalClass (Φ.coxRayWeight (ρ j)) : ℂˣ) : ℂ)) ≠ 0 := Units.ne_zero _
      have hd : (((g.evalClass δ : ℂˣ) : ℂ)) ≠ 0 := Units.ne_zero _
      have hcw := mul_left_cancel₀ hu (by linear_combination he :
        ((g.evalClass (Φ.coxRayWeight (ρ j)) : ℂˣ) : ℂ) * (c * w (ρ j)) =
          ((g.evalClass (Φ.coxRayWeight (ρ j)) : ℂˣ) : ℂ) *
            (((g.evalClass δ : ℂˣ) : ℂ) * MvPolynomial.eval w (X.coeff (ρ j))))
      calc (c * ((g.evalClass δ : ℂˣ) : ℂ)⁻¹) * w (ρ j)
          = ((g.evalClass δ : ℂˣ) : ℂ)⁻¹ * (c * w (ρ j)) := by ring
        _ = ((g.evalClass δ : ℂˣ) : ℂ)⁻¹ *
              (((g.evalClass δ : ℂˣ) : ℂ) * MvPolynomial.eval w (X.coeff (ρ j))) := by rw [hcw]
        _ = MvPolynomial.eval w (X.coeff (ρ j)) := inv_mul_cancel_left₀ hd _
    have h0 := hprop 0; have h1 := hprop 1
    dsimp only [w, ptTorus, Φ, ρ, X, tor2SexticVectorField] at h0 h1
    simp only [Equiv.symm_apply_apply, mul_one, map_pow, map_mul, map_sub, MvPolynomial.eval_X,
      Units.val_inv_eq_inv_val] at h0 h1
    have hplus : (a : ℂ) ^ 12 + (a : ℂ) ^ 6 + 1 = 0 := by
      rw [h0] at h1; have hmul := congrArg ((a : ℂ) ^ 5 * ·) h1
      have hinv5 : (a : ℂ) ^ 5 * (-(a : ℂ)⁻¹) ^ 5 = -1 := by
        calc (a : ℂ) ^ 5 * (-(a : ℂ)⁻¹) ^ 5 = -((a : ℂ) * (a : ℂ)⁻¹) ^ 5 := by ring
          _ = -1 := by rw [mul_inv_cancel₀ (Units.ne_zero a)]; norm_num
      linear_combination hmul + hinv5
    have htwo : (2 : ℂ) = 0 := by linear_combination hplus - ha
    norm_num at htwo
  · refine (mem_toricFoliationSingularLocus_iff Φ X _).2 ⟨ptBdry, 0, Submodule.zero_mem _,
      fun r ↦ ?_, rfl⟩
    obtain ⟨j, rfl⟩ := ρ.surjective r
    fin_cases j <;> simp [ptBdry, X, tor2SexticVectorField, ρ,
      toricSurface021RayEquiv.injective.eq_iff]
  · rintro ⟨z, hz, hq⟩; obtain ⟨g, hg⟩ := Quotient.exact' hq
    have hg1 : (g • ptBdry.1) (ρ 1) = z.1 (ρ 1) := congrFun (congrArg Subtype.val hg) (ρ 1)
    rw [Φ.smul_coxGroup_apply] at hg1; simp [ptBdry, ρ.injective.eq_iff] at hg1
    exact hz (ρ 1) hg1.symm

section

open scoped LinearAlgebra.Projectivization

/-- For Section 2.4, Example 3 (lines 481–486):
(1) the ambient and rational normal curve projective spaces have dimensions `a + b + 1`, `a`, and
`b` rather than `a + b + 2`, `a + 1`, and `b + 1`;
(2) `projZariskiClosure (Set.range (scrollTorusMap a b))` has projective dimension `2` and
strictly contains `Set.range (scrollTorusMap a b)` (not `P_{a,b}`, and not already closed);
(3) for `1 ≤ a` (resp. `1 ≤ b`), the affine curve chart `s ↦ φ̃(s, [1 : 0])` (resp.
`s ↦ φ̃(s, [0 : 1])`) omits the point at infinity in its projective Zariski closure `𝒞_a`
(resp. `𝒞_b`). -/
theorem errata_exe3_projective_dimension_and_closure_typo :
    (∀ a b : ℕ,
      Module.finrank ℂ (Fin (a + b + 2) → ℂ) - 1 ≠ a + b + 2 ∧
        Module.finrank ℂ (Fin (a + 1) → ℂ) - 1 ≠ a + 1 ∧
        Module.finrank ℂ (Fin (b + 1) → ℂ) - 1 ≠ b + 1) ∧
    (∀ {a b : ℕ}, 1 ≤ a → 1 ≤ b →
      Projectivization.projDim ℂ
          (Projectivization.projZariskiClosure (Set.range (scrollTorusMap a b))) = 2 ∧
        Projectivization.projZariskiClosure (Set.range (scrollTorusMap a b)) ≠
          Set.range (scrollTorusMap a b)) ∧
    (∀ {a b : ℕ}, 1 ≤ a →
      ∃ p : ℙ ℂ (Fin (a + b + 2) → ℂ),
        p ∈ Projectivization.projZariskiClosure (Set.range fun s : ℂ ↦
          scrollChartMap a b (s, Projectivization.mk ℂ ![1, 0]
            (fun h ↦ one_ne_zero (α := ℂ) (by simpa using congrFun h 0)))) ∧
        p ∉ Set.range fun s : ℂ ↦
          scrollChartMap a b (s, Projectivization.mk ℂ ![1, 0]
            (fun h ↦ one_ne_zero (α := ℂ) (by simpa using congrFun h 0)))) ∧
    (∀ {a b : ℕ}, 1 ≤ b →
      ∃ p : ℙ ℂ (Fin (a + b + 2) → ℂ),
        p ∈ Projectivization.projZariskiClosure (Set.range fun s : ℂ ↦
          scrollChartMap a b (s, Projectivization.mk ℂ ![0, 1]
            (fun h ↦ one_ne_zero (α := ℂ) (by simpa using congrFun h 1)))) ∧
        p ∉ Set.range fun s : ℂ ↦
          scrollChartMap a b (s, Projectivization.mk ℂ ![0, 1]
            (fun h ↦ one_ne_zero (α := ℂ) (by simpa using congrFun h 1)))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b; simp
  · intro a b ha hb
    refine ⟨?_, fun hcl ↦ ?_⟩
    · rw [projZariskiClosure_scrollTorusMap_eq_zeroLocus ha hb]
      exact projDim_zeroLocus_scrollMinorQuadric ha hb
    · let q := scrollChartMap a b (0, Projectivization.mk ℂ ![1, 0]
        (fun h ↦ one_ne_zero (α := ℂ) (by simpa using congrFun h 0)))
      have hq_mem :
          q ∈ Projectivization.projZariskiClosure (Set.range (scrollTorusMap a b)) := by
        rw [projZariskiClosure_scrollTorusMap_eq_zeroLocus ha hb,
          ← projZariskiClosure_scrollChartMap_eq_zeroLocus ha hb]
        exact Projectivization.subset_projZariskiClosure _ ⟨_, rfl⟩
      rw [hcl] at hq_mem
      rcases hq_mem with ⟨⟨s, t⟩, hst⟩
      dsimp only [q] at hst
      rw [scrollChartMap_mk, scrollTorusMap_def, Projectivization.mk_eq_mk_iff'] at hst
      obtain ⟨c, hc⟩ := hst
      have hr := congrFun hc (scrollCoordEquiv a b (Sum.inr 0))
      simp only [Pi.smul_apply, smul_eq_mul, scrollChartVec_apply_inr,
        scrollTorusVec_apply_inr, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero] at hr
      exact t.ne_zero (by simpa using hr.symm)
  · intro a b ha
    let p₀ : Projectivization ℂ (Fin 2 → ℂ) := Projectivization.mk ℂ ![0, 1]
      (fun h ↦ one_ne_zero (α := ℂ) (by simpa using congrFun h 1))
    refine ⟨Projectivization.map (scrollLeftEmbed a b) (scrollLeftEmbed_injective a b)
        (Projectivization.rationalNormalCurve ℂ a p₀), ?_, ?_⟩
    · rw [projZariskiClosure_scrollChartMap_one_zero ha]
      exact ⟨_, ⟨p₀, rfl⟩, rfl⟩
    · rintro ⟨s, hs⟩
      dsimp only at hs
      rw [scrollChartMap_one_zero_eq_rationalNormalCurve] at hs
      have h1 := Projectivization.rationalNormalCurve_injective (K := ℂ) ha
        (Projectivization.map_injective (scrollLeftEmbed a b)
          (scrollLeftEmbed_injective a b) hs)
      obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).1 h1
      have h0 := congrFun hc 0
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, mul_zero] at h0
      exact one_ne_zero (α := ℂ) h0.symm
  · intro a b hb
    let p₀ : Projectivization ℂ (Fin 2 → ℂ) := Projectivization.mk ℂ ![0, 1]
      (fun h ↦ one_ne_zero (α := ℂ) (by simpa using congrFun h 1))
    refine ⟨Projectivization.map (scrollRightEmbed a b) (scrollRightEmbed_injective a b)
        (Projectivization.rationalNormalCurve ℂ b p₀), ?_, ?_⟩
    · rw [projZariskiClosure_scrollChartMap_zero_one hb]
      exact ⟨_, ⟨p₀, rfl⟩, rfl⟩
    · rintro ⟨s, hs⟩
      dsimp only at hs
      rw [scrollChartMap_zero_one_eq_rationalNormalCurve] at hs
      have h1 := Projectivization.rationalNormalCurve_injective (K := ℂ) hb
        (Projectivization.map_injective (scrollRightEmbed a b)
          (scrollRightEmbed_injective a b) hs)
      obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).1 h1
      have h0 := congrFun hc 0
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, mul_zero] at h0
      exact one_ne_zero (α := ℂ) h0.symm

end

end Papers.arxiv_1904_12229
