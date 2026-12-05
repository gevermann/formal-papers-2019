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

public import Papers.arxiv_1904_12229.PoincareProblem
public import Papers.arxiv_1904_12229.RationalScroll
public import Papers.arxiv_1904_12229.ToricSurface

import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Poincaré Problem Applications on Rational Scrolls and `ℙ_{Δ(0,2,1)}`

This module formalizes the Section 5 corollaries and foliation families on rational scrolls
`𝔽(a_1, ..., a_n)` (shift invariance, bidegree bounds for `2 ≤ n`, and the degenerate `n = 1`
bigraded GIT scroll `𝔽(a_1)`) and on the `3`-torsion toric orbifold surface `ℙ_{Δ(0,2,1)}`,
under standard Lean axioms.

## Main declarations
- `scrollGenerator_add_const`, `rationalScrollFan_add_const`, `rationalScroll_poincare_snd`,
  `rationalScroll_poincare_fst_of_all_zero`, `rationalScroll_poincare_fst_of_unique_neg`,
  `rationalScroll_poincare_fst_of_first_neg`, `rationalScroll_poincare_fst_of_two_neg`,
  `scrollDimOneWeight`, `scrollDimOneRadial1`, `scrollDimOneRadial2`, `scrollDimOneRadialModule`,
  `rationalScroll_dim_one_poincare`.
- `toricSurface021_poincare`, `tor2FermatPoly`, `tor2VectorField`, `tor2_normal_form_one`,
  `tor2_invariance_notMem_radialModule_and_gap`, `tor2Coord`, `tor2Point`,
  `mem_toricFoliationSingularLocus_tor2_iff`, `mem_toricFoliationSingularLocus_tor2_odd_iff`.

## Formalization Notes
Compiled source `main.tex` (`arXiv:1904.12229v2`), Section 2.4
(Example 3, lines 491–505) and Section 5 (Corollary 5.3, Corollary 5.4, and Example 5.3,
lines 976–1028). In Example 5.3 (line 1017), `Sing(ℱ)` omits `[1 : 0 : 0]` and `[0 : 0 : 1]` and
writes `a^{2m} + a^m - 1 = 0` rather than `a^{2m} + a^m - (-1)^{m - 1} = 0`.
-/

public section

namespace Papers.arxiv_1904_12229

open TauCeti TauCeti.Toric

private lemma fin2_or (ε : Fin 2) : ε = 0 ∨ ε = 1 := by revert ε; decide
private lemma fin3_or (j : Fin 3) : j = 0 ∨ j = 1 ∨ j = 2 := by revert j; decide

/-! ### 1. Shift Invariance and Poincaré Bounds on Rational Scrolls -/

section RationalScrollApplications

/-- Adding `c : ℤ` to every scroll parameter leaves `scrollGenerator hn a` unchanged. -/
@[simp] theorem scrollGenerator_add_const {n : ℕ} (hn : 2 ≤ n) (a : Fin n → ℤ) (c : ℤ) :
    scrollGenerator hn (fun i ↦ a i + c) = scrollGenerator hn a := by
  ext r k; cases r with
  | inl ε =>
    rcases fin2_or ε with rfl | rfl <;>
      [simp; (rw [scrollGenerator_inl_one, scrollGenerator_inl_one]; split_ifs <;> ring)]
  | inr i => rw [scrollGenerator_inr, scrollGenerator_inr]

private theorem cones_subset_of_scrollGenerator_eq {n : ℕ} {hn : 2 ≤ n} {a b : Fin n → ℤ}
    (hgen : scrollGenerator hn b = scrollGenerator hn a) :
    (rationalScrollFan hn b).cones ⊆ (rationalScrollFan hn a).cones := by
  classical
  intro σ hσ
  let eb := rationalScrollRayEquiv hn b; let ea := rationalScrollRayEquiv hn a
  let S : Set (ScrollRayIdx n) := {r | (eb r).toCone ≤ (⟨σ, hσ⟩ : (rationalScrollFan hn b).cones)}
  have hσ_hull : σ = PointedCone.hull ℝ ((intCastVec ∘ scrollGenerator hn a) '' S) := by
    have hhull := (rationalScrollFan hn b).hull_rayGenerator_eq_cone ⟨σ, hσ⟩
    change PointedCone.hull ℝ _ = σ at hhull; rw [← hhull]; congr 1; ext v
    simp only [Set.mem_image, Function.comp_apply, S, Set.mem_ofPred_eq]
    refine ⟨fun ⟨ρ, hρ, hρv⟩ ↦ ⟨eb.symm ρ, by simpa [eb] using hρ, ?_⟩,
      fun ⟨r, hr, hrv⟩ ↦ ⟨eb r, hr, ?_⟩⟩
    · rw [← hρv, ← eb.apply_symm_apply ρ, rayGenerator_rationalScrollRayEquiv, hgen]; simp [eb]
    · rw [← hrv, rayGenerator_rationalScrollRayEquiv, hgen]
  let zb : (rationalScrollFan hn b).Ray → ℂ := fun ρ ↦ if eb.symm ρ ∈ S then 0 else 1
  have hzb_reg : zb ∈ (rationalScrollFan hn b).coxRegularOpen ℂ := by
    rw [← (rationalScrollFan hn b).iUnion_coxChartOpen_eq_coxRegularOpen ℂ, Set.mem_iUnion]
    refine ⟨⟨σ, hσ⟩, ((rationalScrollFan hn b).mem_coxChartOpen_iff_forall_ne_zero ⟨σ, hσ⟩).2
      fun ρ hρ ↦ ?_⟩
    simp [zb, show eb.symm ρ ∉ S from fun hm ↦ hρ (by simpa [S, eb] using hm)]
  let za : (rationalScrollFan hn a).Ray → ℂ := fun ρ ↦ if ea.symm ρ ∈ S then 0 else 1
  have hza_reg : za ∈ (rationalScrollFan hn a).coxRegularOpen ℂ := by
    rw [Fan.mem_coxRegularOpen_iff, mem_coxIrrelevantLocus_rationalScrollFan_iff] at hzb_reg ⊢
    simpa [zb, za, eb, ea] using hzb_reg
  rw [← (rationalScrollFan hn a).iUnion_coxChartOpen_eq_coxRegularOpen ℂ, Set.mem_iUnion]
    at hza_reg
  obtain ⟨τ, hza_τ⟩ := hza_reg
  let T : Set (ScrollRayIdx n) := {r | (ea r).toCone ≤ τ}
  have hST : S ⊆ T := fun r hr ↦ by
    by_contra hnot
    have hne := ((rationalScrollFan hn a).mem_coxChartOpen_iff_forall_ne_zero τ).1 hza_τ (ea r) hnot
    simp [za, ea, hr] at hne
  have hτ_hull : τ.1 = PointedCone.hull ℝ
      (Set.range fun r : T ↦ intCastVec (scrollGenerator hn a r.1)) := by
    have hhull := (rationalScrollFan hn a).hull_rayGenerator_eq_cone τ
    change PointedCone.hull ℝ _ = τ.1 at hhull; rw [← hhull]; congr 1; ext v
    simp only [Set.mem_image, Function.comp_apply, Set.mem_range, T, Set.mem_ofPred_eq]
    refine ⟨fun ⟨ρ, hρ, hρv⟩ ↦ ⟨⟨ea.symm ρ, by simpa [ea] using hρ⟩, ?_⟩,
      fun ⟨⟨r, hr⟩, hrv⟩ ↦ ⟨ea r, hr, ?_⟩⟩
    · rw [← hρv, ← rayGenerator_rationalScrollRayEquiv hn a (ea.symm ρ), ea.apply_symm_apply ρ]
    · rw [← hrv, rayGenerator_rationalScrollRayEquiv]
  obtain ⟨_, hli_ray⟩ := (isSimplicialCone_iff_linearIndependent_primitiveGenerator
    (rationalScrollFan hn a).lattice).1
    (((rationalScrollFan hn a).isSimplicial_iff.1 (isSimplicial_rationalScrollFan hn a)) τ.1 τ.2)
  let embT : T → ToricRay τ.1 := fun r ↦ (rationalScrollFan hn a).rayEquiv τ ⟨ea r.1, r.2⟩
  have hemb_inj : Function.Injective embT := fun r₁ r₂ h ↦ Subtype.ext <| ea.injective <|
    congrArg Subtype.val (((rationalScrollFan hn a).rayEquiv τ).injective h)
  have hli_T : LinearIndependent ℝ (fun r : T ↦ intCastVec (scrollGenerator hn a r.1)) := by
    convert hli_ray.comp embT hemb_inj using 1; ext r
    rw [Function.comp_apply, ← rayGenerator_rationalScrollRayEquiv hn a r.1,
      ← (rationalScrollFan hn a).primitiveGenerator_rayEquiv τ ⟨ea r.1, r.2⟩]
  have hface : σ.IsFaceOf τ.1 := by
    rw [hσ_hull]
    convert PointedCone.isFaceOf_hull_image hli_T hτ_hull {r : T | r.1 ∈ S} using 2
    ext v; simp only [Set.mem_image, Function.comp_apply, Set.mem_ofPred_eq, Subtype.exists]
    exact ⟨fun ⟨r, hrS, hrv⟩ ↦ ⟨r, hST hrS, hrS, hrv⟩, fun ⟨r, _, hrS, hrv⟩ ↦ ⟨r, hrS, hrv⟩⟩
  exact (rationalScrollFan hn a).mem_of_isFaceOf τ.2 hface

/-- Shift invariance of rational scrolls: `𝔽(a_1 + c, ..., a_n + c) = 𝔽(a_1, ..., a_n)`. -/
@[simp] theorem rationalScrollFan_add_const {n : ℕ} (hn : 2 ≤ n) (a : Fin n → ℤ) (c : ℤ) :
    rationalScrollFan hn (fun i ↦ a i + c) = rationalScrollFan hn a :=
  Fan.ext <| Set.Subset.antisymm
    (cones_subset_of_scrollGenerator_eq (scrollGenerator_add_const hn a c))
    (cones_subset_of_scrollGenerator_eq (scrollGenerator_add_const hn a c).symm)

private noncomputable def scrollFstDegHom {n : ℕ} (hn : 2 ≤ n) (a : Fin n → ℤ) :
    (rationalScrollFan hn a).ToricClassGroup →+ ℤ where
  toFun β := (rationalScrollClassGroupEquiv hn a β).1
  map_zero' := by simp
  map_add' _ _ := by simp

private noncomputable def scrollSndDegHom {n : ℕ} (hn : 2 ≤ n) (a : Fin n → ℤ) :
    (rationalScrollFan hn a).ToricClassGroup →+ ℤ where
  toFun β := (rationalScrollClassGroupEquiv hn a β).2
  map_zero' := by simp
  map_add' _ _ := by simp

private lemma scrollRay_deg_snd {n : ℕ} (hn : 2 ≤ n) (a : Fin n → ℤ) (r : ScrollRayIdx n) :
    scrollSndDegHom hn a ((rationalScrollFan hn a).coxRayWeight (rationalScrollRayEquiv hn a r)) =
      match r with | Sum.inl _ => 0 | Sum.inr _ => 1 := by
  dsimp [scrollSndDegHom]; cases r with
  | inl _ => rw [rationalScrollClassGroupEquiv_coxRayWeight_inl]
  | inr _ => rw [rationalScrollClassGroupEquiv_coxRayWeight_inr]

private lemma scrollRay_deg_fst {n : ℕ} (hn : 2 ≤ n) (a : Fin n → ℤ) (r : ScrollRayIdx n) :
    scrollFstDegHom hn a ((rationalScrollFan hn a).coxRayWeight (rationalScrollRayEquiv hn a r)) =
      match r with | Sum.inl _ => 1 | Sum.inr i => -a i := by
  dsimp [scrollFstDegHom]; cases r with
  | inl _ => rw [rationalScrollClassGroupEquiv_coxRayWeight_inl]
  | inr _ => rw [rationalScrollClassGroupEquiv_coxRayWeight_inr]

private theorem exists_distinct_scrollRay_poincare_pair {n : ℕ} (hn : 2 ≤ n) (a : Fin n → ℤ)
    {α δ : (rationalScrollFan hn a).ToricClassGroup} {f : (rationalScrollFan hn a).CoxRing ℂ}
    (hhom : f ∈ (rationalScrollFan hn a).coxHomogeneousSubmodule ℂ α)
    (hf_nc : f ∉ Set.range (MvPolynomial.C : ℂ → (rationalScrollFan hn a).CoxRing ℂ))
    (hf : IsStronglyQuasiSmoothHypersurface (rationalScrollFan hn a) f)
    {X : QuasiHomogeneousVectorField (rationalScrollFan hn a) δ}
    (hinv : IsFoliationInvariantHypersurface (rationalScrollFan hn a) X f)
    (hX : X.toDerivation ∉ (rationalScrollFan hn a).radialModule ℂ) :
    ∃ r₁ r₂ : ScrollRayIdx n, r₁ ≠ r₂ ∧
      ∀ degCoord : (rationalScrollFan hn a).ToricClassGroup →+ ℤ,
        (∀ β (P : (rationalScrollFan hn a).CoxRing ℂ),
          P ∈ (rationalScrollFan hn a).coxHomogeneousSubmodule ℂ β → P ≠ 0 → 0 ≤ degCoord β) →
        degCoord α ≤ degCoord δ +
          degCoord ((rationalScrollFan hn a).coxRayWeight (rationalScrollRayEquiv hn a r₁)) +
          degCoord ((rationalScrollFan hn a).coxRayWeight (rationalScrollRayEquiv hn a r₂)) := by
  obtain ⟨j, k, hjk, hbound⟩ := poincare_problem_one_pair (isComplete_rationalScrollFan hn a)
    (finSumFinEquiv.symm.trans (rationalScrollRayEquiv hn a)) hhom hf_nc hf hinv hX
  exact ⟨finSumFinEquiv.symm j, finSumFinEquiv.symm k,
    finSumFinEquiv.symm.injective.ne (ne_of_lt hjk), hbound⟩

private theorem scroll_fst_pair_bound_of_nonpos {n : ℕ} (hn : 2 ≤ n) {a : Fin n → ℤ}
    (ha : ∀ i, a i ≤ 0)
    {α δ : (rationalScrollFan hn a).ToricClassGroup} {f : (rationalScrollFan hn a).CoxRing ℂ}
    (hhom : f ∈ (rationalScrollFan hn a).coxHomogeneousSubmodule ℂ α)
    (hf_nc : f ∉ Set.range (MvPolynomial.C : ℂ → (rationalScrollFan hn a).CoxRing ℂ))
    (hf : IsStronglyQuasiSmoothHypersurface (rationalScrollFan hn a) f)
    {X : QuasiHomogeneousVectorField (rationalScrollFan hn a) δ}
    (hinv : IsFoliationInvariantHypersurface (rationalScrollFan hn a) X f)
    (hX : X.toDerivation ∉ (rationalScrollFan hn a).radialModule ℂ) :
    ∃ r₁ r₂ : ScrollRayIdx n, r₁ ≠ r₂ ∧
      (rationalScrollClassGroupEquiv hn a α).1 ≤ (rationalScrollClassGroupEquiv hn a δ).1 +
        (match r₁ with | Sum.inl _ => 1 | Sum.inr i => -a i) +
        (match r₂ with | Sum.inl _ => 1 | Sum.inr i => -a i) := by
  obtain ⟨r₁, r₂, hne, hbound⟩ := exists_distinct_scrollRay_poincare_pair hn a hhom hf_nc hf hinv hX
  have hle := hbound (scrollFstDegHom hn a) fun _ _ hP hP0 ↦
    rationalScroll_fst_degree_nonneg_of_nonpos hn ha hP hP0
  rw [scrollRay_deg_fst, scrollRay_deg_fst] at hle
  exact ⟨r₁, r₂, hne, hle⟩

/-- **Poincaré Bound on Rational Scrolls (fiber degree, `2 ≤ n`)**: `deg(V)_2 ≤ deg(ℱ)_2 + 2`. -/
theorem rationalScroll_poincare_snd {n : ℕ} (hn : 2 ≤ n) (a : Fin n → ℤ)
    {α δ : (rationalScrollFan hn a).ToricClassGroup} {f : (rationalScrollFan hn a).CoxRing ℂ}
    (hhom : f ∈ (rationalScrollFan hn a).coxHomogeneousSubmodule ℂ α)
    (hf_nc : f ∉ Set.range (MvPolynomial.C : ℂ → (rationalScrollFan hn a).CoxRing ℂ))
    (hf : IsStronglyQuasiSmoothHypersurface (rationalScrollFan hn a) f)
    {X : QuasiHomogeneousVectorField (rationalScrollFan hn a) δ}
    (hinv : IsFoliationInvariantHypersurface (rationalScrollFan hn a) X f)
    (hX : X.toDerivation ∉ (rationalScrollFan hn a).radialModule ℂ) :
    (rationalScrollClassGroupEquiv hn a α).2 ≤ (rationalScrollClassGroupEquiv hn a δ).2 + 2 := by
  obtain ⟨r₁, r₂, -, hbound⟩ := exists_distinct_scrollRay_poincare_pair hn a hhom hf_nc hf hinv hX
  have hle := hbound (scrollSndDegHom hn a) fun _ _ hP hP0 ↦
    rationalScroll_snd_degree_nonneg hn a hP hP0
  rw [scrollRay_deg_snd, scrollRay_deg_snd] at hle
  cases r₁ <;> cases r₂ <;> dsimp [scrollSndDegHom] at hle <;> omega

/-- **Poincaré Bound on Rational Scrolls (base degree, all `a_i = 0`)**: `deg(V)_1 ≤ deg(ℱ)_1 + 2`.
-/
theorem rationalScroll_poincare_fst_of_all_zero {n : ℕ} (hn : 2 ≤ n) {a : Fin n → ℤ}
    (ha : ∀ i, a i = 0) {α δ : (rationalScrollFan hn a).ToricClassGroup}
    {f : (rationalScrollFan hn a).CoxRing ℂ}
    (hhom : f ∈ (rationalScrollFan hn a).coxHomogeneousSubmodule ℂ α)
    (hf_nc : f ∉ Set.range (MvPolynomial.C : ℂ → (rationalScrollFan hn a).CoxRing ℂ))
    (hf : IsStronglyQuasiSmoothHypersurface (rationalScrollFan hn a) f)
    {X : QuasiHomogeneousVectorField (rationalScrollFan hn a) δ}
    (hinv : IsFoliationInvariantHypersurface (rationalScrollFan hn a) X f)
    (hX : X.toDerivation ∉ (rationalScrollFan hn a).radialModule ℂ) :
    (rationalScrollClassGroupEquiv hn a α).1 ≤ (rationalScrollClassGroupEquiv hn a δ).1 + 2 := by
  obtain ⟨r₁, r₂, -, hle⟩ := scroll_fst_pair_bound_of_nonpos hn (fun i ↦ (ha i).le)
    hhom hf_nc hf hinv hX
  cases r₁ <;> cases r₂ <;> simp only [ha] at hle <;> omega

/-- **Poincaré Bound on Rational Scrolls (base degree, unique negative `a_{i₀}`)** (`2 ≤ n`). -/
theorem rationalScroll_poincare_fst_of_unique_neg {n : ℕ} (hn : 2 ≤ n) {a : Fin n → ℤ}
    {i₀ : Fin n} (ha₀ : a i₀ < 0) (ha_zero : ∀ i, i ≠ i₀ → a i = 0)
    {α δ : (rationalScrollFan hn a).ToricClassGroup} {f : (rationalScrollFan hn a).CoxRing ℂ}
    (hhom : f ∈ (rationalScrollFan hn a).coxHomogeneousSubmodule ℂ α)
    (hf_nc : f ∉ Set.range (MvPolynomial.C : ℂ → (rationalScrollFan hn a).CoxRing ℂ))
    (hf : IsStronglyQuasiSmoothHypersurface (rationalScrollFan hn a) f)
    {X : QuasiHomogeneousVectorField (rationalScrollFan hn a) δ}
    (hinv : IsFoliationInvariantHypersurface (rationalScrollFan hn a) X f)
    (hX : X.toDerivation ∉ (rationalScrollFan hn a).radialModule ℂ) :
    (rationalScrollClassGroupEquiv hn a α).1 ≤
      (rationalScrollClassGroupEquiv hn a δ).1 + 1 - a i₀ := by
  have ha_nonpos : ∀ i, a i ≤ 0 := fun i ↦ by
    by_cases hi : i = i₀ <;> [exact hi ▸ ha₀.le; exact (ha_zero i hi).le]
  have hai_ge (i : Fin n) : a i₀ ≤ a i := by
    by_cases hi : i = i₀ <;> [exact hi ▸ le_rfl; (rw [ha_zero i hi]; omega)]
  obtain ⟨r₁, r₂, hne, hle⟩ := scroll_fst_pair_bound_of_nonpos hn ha_nonpos hhom hf_nc hf hinv hX
  cases r₁ with
  | inl _ => cases r₂ with
    | inl _ => dsimp at hle; omega
    | inr i₂ => dsimp at hle; have := hai_ge i₂; omega
  | inr i₁ => cases r₂ with
    | inl _ => dsimp at hle; have := hai_ge i₁; omega
    | inr i₂ =>
      dsimp at hle; have hi12 : i₁ ≠ i₂ := fun h ↦ hne (congrArg Sum.inr h)
      by_cases h1 : i₁ = i₀
      · rw [h1, ha_zero i₂ (h1 ▸ hi12.symm)] at hle; omega
      · have := hai_ge i₂; rw [ha_zero i₁ h1] at hle; omega

/-- Specialization of `rationalScroll_poincare_fst_of_unique_neg` to `a_1 < 0`. -/
theorem rationalScroll_poincare_fst_of_first_neg {n : ℕ} (hn : 2 ≤ n) {a : Fin n → ℤ}
    (ha₀ : a ⟨0, by omega⟩ < 0) (ha_zero : ∀ i, i ≠ ⟨0, by omega⟩ → a i = 0)
    {α δ : (rationalScrollFan hn a).ToricClassGroup} {f : (rationalScrollFan hn a).CoxRing ℂ}
    (hhom : f ∈ (rationalScrollFan hn a).coxHomogeneousSubmodule ℂ α)
    (hf_nc : f ∉ Set.range (MvPolynomial.C : ℂ → (rationalScrollFan hn a).CoxRing ℂ))
    (hf : IsStronglyQuasiSmoothHypersurface (rationalScrollFan hn a) f)
    {X : QuasiHomogeneousVectorField (rationalScrollFan hn a) δ}
    (hinv : IsFoliationInvariantHypersurface (rationalScrollFan hn a) X f)
    (hX : X.toDerivation ∉ (rationalScrollFan hn a).radialModule ℂ) :
    (rationalScrollClassGroupEquiv hn a α).1 ≤
      (rationalScrollClassGroupEquiv hn a δ).1 + 1 - a ⟨0, by omega⟩ :=
  rationalScroll_poincare_fst_of_unique_neg hn ha₀ ha_zero hhom hf_nc hf hinv hX

/-- **Poincaré Bound on Rational Scrolls (base degree, at least two negative `a_i`)** (`2 ≤ n`). -/
theorem rationalScroll_poincare_fst_of_two_neg {n : ℕ} (hn : 2 ≤ n) {a : Fin n → ℤ}
    (ha : ∀ i, a i ≤ 0) (hneg : ∃ i₁ i₂ : Fin n, i₁ < i₂ ∧ a i₁ < 0 ∧ a i₂ < 0)
    {α δ : (rationalScrollFan hn a).ToricClassGroup} {f : (rationalScrollFan hn a).CoxRing ℂ}
    (hhom : f ∈ (rationalScrollFan hn a).coxHomogeneousSubmodule ℂ α)
    (hf_nc : f ∉ Set.range (MvPolynomial.C : ℂ → (rationalScrollFan hn a).CoxRing ℂ))
    (hf : IsStronglyQuasiSmoothHypersurface (rationalScrollFan hn a) f)
    {X : QuasiHomogeneousVectorField (rationalScrollFan hn a) δ}
    (hinv : IsFoliationInvariantHypersurface (rationalScrollFan hn a) X f)
    (hX : X.toDerivation ∉ (rationalScrollFan hn a).radialModule ℂ) :
    (rationalScrollClassGroupEquiv hn a α).1 ≤ (rationalScrollClassGroupEquiv hn a δ).1 -
      (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2).inf'
        (orderedPairs_nonempty_of_two_le hn) (fun p ↦ a p.1 + a p.2) := by
  obtain ⟨j₀, k₀, hjk₀, haj₀, hak₀⟩ := hneg
  obtain ⟨r₁, r₂, hne, hle⟩ := scroll_fst_pair_bound_of_nonpos hn ha hhom hf_nc hf hinv hX
  set mInf : ℤ := (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2).inf'
    (orderedPairs_nonempty_of_two_le hn) (fun p ↦ a p.1 + a p.2)
  have hinf_le {u v : Fin n} (huv : u ≠ v) : mInf ≤ a u + a v := by
    rcases lt_trichotomy u v with hlt | rfl | hgt
    · exact Finset.inf'_le _ (Finset.mem_filter.2 ⟨Finset.mem_univ (u, v), hlt⟩)
    · exact (huv rfl).elim
    · have h := Finset.inf'_le (s := Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2)
        (f := fun p ↦ a p.1 + a p.2) (Finset.mem_filter.2 ⟨Finset.mem_univ (v, u), hgt⟩)
      dsimp at h; omega
  have hinf_jk : mInf ≤ a j₀ + a k₀ := hinf_le (ne_of_lt hjk₀)
  have hsingle (i : Fin n) : 1 - a i ≤ -mInf := by
    by_cases hij : i = j₀ <;>
      [ (have := hinf_le (show i ≠ k₀ from hij ▸ ne_of_lt hjk₀); omega);
        (have := hinf_le hij; omega) ]
  cases r₁ with
  | inl _ => cases r₂ with
    | inl _ => dsimp at hle; omega
    | inr i₂ => dsimp at hle; have := hsingle i₂; omega
  | inr i₁ => cases r₂ with
    | inl _ => dsimp at hle; have := hsingle i₁; omega
    | inr i₂ =>
      dsimp at hle; have := hinf_le (fun h : i₁ = i₂ ↦ hne (congrArg Sum.inr h)); omega

/-! ### 2. Degenerate `n = 1` GIT Bigraded Scroll `𝔽(a₁)` -/

/-- Bigrading weight map `![(1, 0), (1, 0), (-a₁, 1)]` on `MvPolynomial (Fin 3) ℂ` for `𝔽(a₁)`. -/
def scrollDimOneWeight (a₁ : ℤ) : Fin 3 → ℤ × ℤ := ![(1, 0), (1, 0), (-a₁, 1)]
theorem scrollDimOneWeight_def (a₁ : ℤ) : scrollDimOneWeight a₁ = ![(1, 0), (1, 0), (-a₁, 1)] := by
  rfl
@[simp, grind =] theorem scrollDimOneWeight_zero (a₁ : ℤ) : scrollDimOneWeight a₁ 0 = (1, 0) := by
  rfl
@[simp, grind =] theorem scrollDimOneWeight_one (a₁ : ℤ) : scrollDimOneWeight a₁ 1 = (1, 0) := by
  rfl
@[simp, grind =] theorem scrollDimOneWeight_two (a₁ : ℤ) : scrollDimOneWeight a₁ 2 = (-a₁, 1) := by
  rfl

/-- First radial derivation `R₁ = z₀ ∂₀ + z₁ ∂₁ - a₁ z₂ ∂₂` on `MvPolynomial (Fin 3) ℂ`. -/
noncomputable def scrollDimOneRadial1 (a₁ : ℤ) :
    Derivation ℂ (MvPolynomial (Fin 3) ℂ) (MvPolynomial (Fin 3) ℂ) :=
  (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℂ) • MvPolynomial.pderiv 0 +
    (MvPolynomial.X 1 : MvPolynomial (Fin 3) ℂ) • MvPolynomial.pderiv 1 -
    ((a₁ : ℂ) • (MvPolynomial.X 2 : MvPolynomial (Fin 3) ℂ)) • MvPolynomial.pderiv 2
theorem scrollDimOneRadial1_def (a₁ : ℤ) : scrollDimOneRadial1 a₁ =
    (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℂ) • MvPolynomial.pderiv 0 +
      (MvPolynomial.X 1 : MvPolynomial (Fin 3) ℂ) • MvPolynomial.pderiv 1 -
      ((a₁ : ℂ) • (MvPolynomial.X 2 : MvPolynomial (Fin 3) ℂ)) • MvPolynomial.pderiv 2 := by rfl

/-- Second radial derivation `R₂ = z₂ ∂₂` on `MvPolynomial (Fin 3) ℂ`. -/
noncomputable def scrollDimOneRadial2 :
    Derivation ℂ (MvPolynomial (Fin 3) ℂ) (MvPolynomial (Fin 3) ℂ) :=
  (MvPolynomial.X 2 : MvPolynomial (Fin 3) ℂ) • MvPolynomial.pderiv 2
theorem scrollDimOneRadial2_def :
    scrollDimOneRadial2 = (MvPolynomial.X 2 : MvPolynomial (Fin 3) ℂ) • MvPolynomial.pderiv 2 := by
  rfl

/-- The radial `MvPolynomial (Fin 3) ℂ`-submodule `S · R₁ + S · R₂` on `𝔽(a₁)`. -/
noncomputable def scrollDimOneRadialModule (a₁ : ℤ) :
    Submodule (MvPolynomial (Fin 3) ℂ)
      (Derivation ℂ (MvPolynomial (Fin 3) ℂ) (MvPolynomial (Fin 3) ℂ)) :=
  Submodule.span (MvPolynomial (Fin 3) ℂ) {scrollDimOneRadial1 a₁, scrollDimOneRadial2}
theorem scrollDimOneRadialModule_def (a₁ : ℤ) : scrollDimOneRadialModule a₁ =
    Submodule.span (MvPolynomial (Fin 3) ℂ) {scrollDimOneRadial1 a₁, scrollDimOneRadial2} := by rfl

private theorem finsumm_scrollDimOneWeight (a₁ : ℤ) (d : Fin 3 →₀ ℕ) :
    Finsupp.weight (scrollDimOneWeight a₁) d =
      ((d 0 : ℤ) + (d 1 : ℤ) - a₁ * (d 2 : ℤ), (d 2 : ℤ)) := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype d (fun i c ↦ c • scrollDimOneWeight a₁ i)
      (fun _ ↦ zero_smul ℕ _), Fin.sum_univ_three]
  ext <;> [ (simp; ring); simp ]

private theorem scrollDimOne_euler {a₁ : ℤ} {α : ℤ × ℤ} {f : MvPolynomial (Fin 3) ℂ}
    (hf : f ∈ MvPolynomial.weightedHomogeneousSubmodule ℂ (scrollDimOneWeight a₁) α) :
    scrollDimOneRadial1 a₁ f = (α.1 : ℂ) • f ∧ scrollDimOneRadial2 f = (α.2 : ℂ) • f := by
  rw [MvPolynomial.weightedHomogeneousSubmodule_eq_finsupp_supported,
    AddMonoidAlgebra.supported_eq_span_single] at hf
  refine Submodule.span_induction ?_ (by simp)
    (fun _ _ _ _ h₁ h₂ ↦ ⟨by simp [h₁.1, h₂.1, smul_add], by simp [h₁.2, h₂.2, smul_add]⟩)
    (fun c _ _ h ↦ ⟨by rw [Derivation.map_smul, h.1, smul_comm],
      by rw [Derivation.map_smul, h.2, smul_comm]⟩) hf
  rintro _ ⟨d, hd, rfl⟩; rw [Set.mem_ofPred_eq, finsumm_scrollDimOneWeight] at hd
  have hα1 : α.1 = (d 0 : ℤ) + (d 1 : ℤ) - a₁ * (d 2 : ℤ) := (congrArg Prod.fst hd).symm
  have hα2 : α.2 = (d 2 : ℤ) := (congrArg Prod.snd hd).symm
  dsimp only; rw [MvPolynomial.single_eq_monomial]; constructor
  · rw [scrollDimOneRadial1_def, sub_apply, add_apply, smul_apply, smul_apply, smul_apply]
    simp only [smul_eq_mul, mul_assoc, MvPolynomial.X_mul_pderiv_monomial, hα1,
      Algebra.smul_def, MvPolynomial.algebraMap_eq, eq_natCast]
    push_cast; simp only [map_add, map_sub, map_mul, MvPolynomial.C_eq_natCast]; ring
  · rw [scrollDimOneRadial2_def, smul_apply, smul_eq_mul, MvPolynomial.X_mul_pderiv_monomial, hα2]
    simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq, eq_natCast]
    push_cast; simp only [MvPolynomial.C_eq_natCast]

private theorem scrollDimOne_pderiv_mem {a₁ : ℤ} {α : ℤ × ℤ} {f : MvPolynomial (Fin 3) ℂ}
    (hf : f ∈ MvPolynomial.weightedHomogeneousSubmodule ℂ (scrollDimOneWeight a₁) α) (j : Fin 3) :
    MvPolynomial.pderiv j f ∈ MvPolynomial.weightedHomogeneousSubmodule ℂ (scrollDimOneWeight a₁)
      (α - scrollDimOneWeight a₁ j) := fun d hd ↦ by
  rw [MvPolynomial.coeff_pderiv] at hd
  have hw := hf (d := d + Finsupp.single j 1) (fun h0 ↦ hd (by simp [h0]))
  rw [map_add, Finsupp.weight_single, one_smul] at hw; exact eq_sub_of_add_eq hw

/-- **Degenerate `n = 1` Rational Scroll Poincaré Bound** on `MvPolynomial (Fin 3) ℂ`. -/
theorem rationalScroll_dim_one_poincare (a₁ : ℤ) {α δ : ℤ × ℤ} {f : MvPolynomial (Fin 3) ℂ}
    (hhom : f ∈ MvPolynomial.weightedHomogeneousSubmodule ℂ (scrollDimOneWeight a₁) α)
    (hf_nc : f ∉ Set.range (MvPolynomial.C : ℂ → MvPolynomial (Fin 3) ℂ))
    (hf_smooth : ∀ z : Fin 3 → ℂ, z ≠ 0 → MvPolynomial.eval z f = 0 →
      ¬ ∀ j : Fin 3, MvPolynomial.eval z (MvPolynomial.pderiv j f) = 0)
    {P : Fin 3 → MvPolynomial (Fin 3) ℂ}
    (hP : ∀ j : Fin 3, P j ∈ MvPolynomial.weightedHomogeneousSubmodule ℂ (scrollDimOneWeight a₁)
      (δ + scrollDimOneWeight a₁ j))
    (hinv : ∃ g : MvPolynomial (Fin 3) ℂ, (∑ j : Fin 3, P j • MvPolynomial.pderiv j) f = g * f)
    (hX : (∑ j : Fin 3, P j • MvPolynomial.pderiv j) ∉ scrollDimOneRadialModule a₁) :
    α.2 ≤ δ.2 + 1 ∧ (a₁ = 0 → α.1 ≤ δ.1 + 2) ∧ (a₁ < 0 → α.1 ≤ δ.1 + 1 - a₁) := by
  classical
  let 𝒜 := MvPolynomial.weightedHomogeneousSubmodule ℂ (scrollDimOneWeight a₁)
  let _ : GradedAlgebra 𝒜 := MvPolynomial.weightedGradedAlgebra ℂ (scrollDimOneWeight a₁)
  have hα_ne : α ≠ 0 := fun hα0 ↦ hf_nc <| ⟨f.coeff 0, MvPolynomial.ext _ _ fun d ↦ by
    rw [MvPolynomial.coeff_C]; by_cases hd0 : d = 0; · subst hd0; simp
    rw [ite_eq_right_iff.mpr fun h ↦ (hd0 h.symm).elim]; symm; by_contra hne
    have hw := hhom hne; rw [hα0, finsumm_scrollDimOneWeight] at hw
    have hd2 : d 2 = 0 := by have := congrArg Prod.snd hw; dsimp at this; omega
    have hd01 : (d 0 : ℤ) + (d 1 : ℤ) = 0 := by
      have := congrArg Prod.fst hw; dsimp at this; rw [hd2] at this; omega
    exact hd0 (Finsupp.ext fun j ↦ by rcases fin3_or j with rfl | rfl | rfl <;> (simp; omega))⟩
  obtain ⟨r, R, w, hR_mem, hR_coeff, hw0, hRf⟩ :
      ∃ (r : Fin 3 → ℂ) (R : Derivation ℂ (MvPolynomial (Fin 3) ℂ) (MvPolynomial (Fin 3) ℂ))
        (w : ℂ), R ∈ scrollDimOneRadialModule a₁ ∧
        (∀ j, R (MvPolynomial.X j) = r j • MvPolynomial.X j) ∧ w ≠ 0 ∧ R f = w • f := by
    have heul := scrollDimOne_euler hhom
    by_cases h1 : α.1 ≠ 0
    · refine ⟨![1, 1, -(a₁ : ℂ)], scrollDimOneRadial1 a₁, (α.1 : ℂ),
        Submodule.subset_span (by simp), fun j ↦ ?_, Int.cast_ne_zero.2 h1, heul.1⟩
      rcases fin3_or j with rfl | rfl | rfl <;> simp [scrollDimOneRadial1_def]
    · have h2 : α.2 ≠ 0 := fun h2 ↦ hα_ne (Prod.ext (not_not.1 h1) h2)
      refine ⟨![0, 0, 1], scrollDimOneRadial2, (α.2 : ℂ), Submodule.subset_span (by simp),
        fun j ↦ ?_, Int.cast_ne_zero.2 h2, heul.2⟩
      rcases fin3_or j with rfl | rfl | rfl <;> simp [scrollDimOneRadial2_def]
  have hR_eq : R = ∑ j : Fin 3,
      (r j • (MvPolynomial.X j : MvPolynomial (Fin 3) ℂ)) • MvPolynomial.pderiv j :=
    MvPolynomial.derivation_ext fun k ↦ by
      rw [hR_coeff k, ← Derivation.coeFn_coe, Derivation.coe_sum_linearMap,
        LinearMap.sum_apply, Finset.sum_eq_single k]
      · rw [Derivation.coeFn_coe, smul_apply]; simp
      · intro j _ hjk
        rw [Derivation.coeFn_coe, smul_apply, MvPolynomial.pderiv_X_of_ne hjk.symm, smul_zero]
      · exact fun h ↦ (h (Finset.mem_univ k)).elim
  have hRf_sum : (∑ j : Fin 3, (r j • MvPolynomial.X j) * MvPolynomial.pderiv j f) = w • f := by
    rw [← hRf]; conv_rhs =>
      rw [hR_eq, ← Derivation.coeFn_coe, Derivation.coe_sum_linearMap, LinearMap.sum_apply]
    rfl
  have h0_jac : ∀ z : Fin 3 → ℂ,
      (∀ j : Fin 3, MvPolynomial.eval z (MvPolynomial.pderiv j f) = 0) → z = 0 := fun z hz ↦ by
    have hev := congrArg (MvPolynomial.eval z) hRf_sum
    rw [map_sum, Finset.sum_eq_zero fun j _ ↦ by rw [map_mul, hz j, mul_zero],
      Algebra.smul_def, map_mul, MvPolynomial.algebraMap_eq, MvPolynomial.eval_C] at hev
    by_contra hz0; exact hf_smooth z hz0 ((mul_eq_zero.1 hev.symm).resolve_left hw0) hz
  obtain ⟨g₀, hg₀⟩ := hinv
  have hXf_hom : (∑ j : Fin 3, P j • MvPolynomial.pderiv j) f ∈ 𝒜 (δ + α) := by
    rw [← Derivation.coeFn_coe, Derivation.coe_sum_linearMap, LinearMap.sum_apply]
    exact Submodule.sum_mem _ fun j _ ↦
      (by abel : (δ + scrollDimOneWeight a₁ j) + (α - scrollDimOneWeight a₁ j) = δ + α) ▸
        SetLike.mul_mem_graded (hP j) (scrollDimOne_pderiv_mem hhom j)
  let g : MvPolynomial (Fin 3) ℂ := (DirectSum.decompose 𝒜 g₀ δ : MvPolynomial (Fin 3) ℂ)
  have hg_hom : g ∈ 𝒜 δ := (DirectSum.decompose 𝒜 g₀ δ).2
  have hg_eq : (∑ j : Fin 3, P j * MvPolynomial.pderiv j f) = g * f := by
    have hdec : ∀ b : MvPolynomial (Fin 3) ℂ,
        (DirectSum.decompose 𝒜 (b * f) (δ + α) : MvPolynomial (Fin 3) ℂ) =
          (DirectSum.decompose 𝒜 b δ : MvPolynomial (Fin 3) ℂ) * f := fun b ↦ by
      induction b using DirectSum.Decomposition.inductionOn 𝒜 with
      | zero => simp
      | @homogeneous β u =>
        rcases u with ⟨u, hu⟩; have huf : u * f ∈ 𝒜 (β + α) := SetLike.mul_mem_graded hu hhom
        by_cases hβ : β = δ
        · subst hβ; rw [DirectSum.decompose_of_mem_same 𝒜 huf, DirectSum.decompose_of_mem_same 𝒜 hu]
        · rw [DirectSum.decompose_of_mem_ne 𝒜 huf fun h ↦ hβ (add_right_cancel h),
            DirectSum.decompose_of_mem_ne 𝒜 hu hβ, zero_mul]
      | add _ _ ih₁ ih₂ =>
        simp only [add_mul, DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add,
          ih₁, ih₂]
    have hlhs : ((∑ j : Fin 3, P j • MvPolynomial.pderiv j) f) =
        ∑ j : Fin 3, P j * MvPolynomial.pderiv j f := by
      rw [← Derivation.coeFn_coe, Derivation.coe_sum_linearMap, LinearMap.sum_apply]; rfl
    rw [← hlhs, (DirectSum.decompose_of_mem_same 𝒜 hXf_hom).symm, hg₀, hdec g₀]
  let c : Fin 3 → MvPolynomial (Fin 3) ℂ := fun j ↦ P j - (w⁻¹ • g) * (r j • MvPolynomial.X j)
  have hc_hom : ∀ j, c j ∈ 𝒜 ((δ + α) - (α - scrollDimOneWeight a₁ j)) := fun j ↦ by
    rw [show (δ + α) - (α - scrollDimOneWeight a₁ j) = δ + scrollDimOneWeight a₁ j by abel]
    exact Submodule.sub_mem _ (hP j) (SetLike.mul_mem_graded (Submodule.smul_mem _ w⁻¹ hg_hom)
      (Submodule.smul_mem _ (r j) (MvPolynomial.isWeightedHomogeneous_X ℂ _ j)))
  have hsum_c : ∑ j : Fin 3, c j * MvPolynomial.pderiv j f = 0 := by
    simp only [c, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, hg_eq, hRf_sum]
    rw [Algebra.mul_smul_comm, smul_mul_assoc, smul_smul, mul_inv_cancel₀ hw0, one_smul, sub_self]
  obtain ⟨Q, hQ_hom, -, hcoord⟩ :=
    MvPolynomial.exists_homogeneous_koszulFirstSyzygy_of_eval_eq_zero_imp_eq_zero 𝒜 h0_jac
      (fun j ↦ scrollDimOne_pderiv_mem hhom j) hc_hom hsum_c
  have hex_ne : ∃ i j : Fin 3, i < j ∧ Q i j ≠ 0 := by
    by_contra! hall
    have hc0 : ∀ l : Fin 3, c l = 0 := fun l ↦ by
      rw [hcoord l, Finset.sum_eq_zero fun i hi ↦ by rw [hall i l (Finset.mem_filter.1 hi).2,
        zero_mul], Finset.sum_eq_zero fun j hj ↦ by rw [hall l j (Finset.mem_filter.1 hj).2,
        zero_mul], sub_self]
    have hD_eq : (∑ j : Fin 3, P j • MvPolynomial.pderiv j) = (w⁻¹ • g) • R :=
      MvPolynomial.derivation_ext fun l ↦ by
        rw [← Derivation.coeFn_coe, Derivation.coe_sum_linearMap, LinearMap.sum_apply,
          Finset.sum_eq_single l]
        · rw [Derivation.coeFn_coe, smul_apply, smul_apply, sub_eq_zero.1 (hc0 l), hR_coeff l]; simp
        · intro j _ hjl
          rw [Derivation.coeFn_coe, smul_apply, MvPolynomial.pderiv_X_of_ne hjl.symm, smul_zero]
        · exact fun h ↦ (h (Finset.mem_univ l)).elim
    exact hX (hD_eq ▸ Submodule.smul_mem _ _ hR_mem)
  obtain ⟨i, j, hij, hQne⟩ := hex_ne
  obtain ⟨d, hd⟩ := MvPolynomial.support_nonempty.2 hQne
  have hdeg := hQ_hom i j (MvPolynomial.mem_support_iff.1 hd)
  rw [finsumm_scrollDimOneWeight] at hdeg
  have hdeg1 := congrArg Prod.fst hdeg; have hdeg2 := congrArg Prod.snd hdeg
  simp only [Prod.fst_sub, Prod.fst_add, Prod.snd_sub, Prod.snd_add] at hdeg1 hdeg2
  have hd2 : (0 : ℤ) ≤ d 2 := Nat.cast_nonneg _
  rcases fin3_or i with rfl | rfl | rfl <;> rcases fin3_or j with rfl | rfl | rfl <;>
    simp at hij <;>
    simp only [scrollDimOneWeight_zero, scrollDimOneWeight_one, scrollDimOneWeight_two]
      at hdeg1 hdeg2 <;>
    exact ⟨by omega, fun ha0 ↦ by rw [ha0] at hdeg1; omega,
      fun haneg ↦ by have := mul_nonpos_of_nonpos_of_nonneg haneg.le hd2; omega⟩

end RationalScrollApplications

/-! ### 3. Poincaré Bound and Fermat Foliation Family on `ℙ_{Δ(0,2,1)}` -/

section ToricSurfaceApplications

private lemma toricSurface021_coxRayWeight_eq (j : Fin 3) :
    toricSurface021ClassGroupEquiv
      (toricSurface021Fan.coxRayWeight (toricSurface021RayEquiv j)) =
      (1, match j with | 0 => 0 | 1 => 2 | 2 => 1) := by
  rcases fin3_or j with rfl | rfl | rfl
  · exact toricSurface021ClassGroupEquiv_coxRayWeight_zero
  · exact toricSurface021ClassGroupEquiv_coxRayWeight_one
  · exact toricSurface021ClassGroupEquiv_coxRayWeight_two

/-- **Poincaré Bound on `ℙ_{Δ(0,2,1)}`**: `deg(V)_1 ≤ deg(ℱ)_1 + 2`. -/
theorem toricSurface021_poincare {α δ : toricSurface021Fan.ToricClassGroup}
    {f : toricSurface021Fan.CoxRing ℂ}
    (hhom : f ∈ toricSurface021Fan.coxHomogeneousSubmodule ℂ α)
    (hf_nc : f ∉ Set.range (MvPolynomial.C : ℂ → toricSurface021Fan.CoxRing ℂ))
    (hf : IsQuasiSmoothHypersurface toricSurface021Fan f)
    {X : QuasiHomogeneousVectorField toricSurface021Fan δ}
    (hinv : IsFoliationInvariantHypersurface toricSurface021Fan X f)
    (hX : X.toDerivation ∉ toricSurface021Fan.radialModule ℂ) :
    (toricSurface021ClassGroupEquiv α).1 ≤ (toricSurface021ClassGroupEquiv δ).1 + 2 := by
  obtain ⟨j, k, -, hbound⟩ := poincare_problem_one_pair isComplete_toricSurface021Fan
    toricSurface021RayEquiv hhom hf_nc ((isQuasiSmoothHypersurface_toricSurface021_iff f).1 hf)
    hinv hX
  let deg1 : toricSurface021Fan.ToricClassGroup →+ ℤ :=
    { toFun := fun β ↦ (toricSurface021ClassGroupEquiv β).1, map_zero' := by simp,
      map_add' := fun _ _ ↦ by simp }
  have hle := hbound deg1 fun _ _ hP hP0 ↦ toricSurface021_fst_degree_nonneg hP hP0
  dsimp [deg1] at hle
  rw [toricSurface021_coxRayWeight_eq, toricSurface021_coxRayWeight_eq] at hle; omega

private theorem pow_mem_coxHomogeneous {N V : Type*} [AddCommGroup N] [AddCommGroup V]
    [Module ℝ V] {i : N →+ V} {Φ : Fan i} {α : Φ.ToricClassGroup} {p : Φ.CoxRing ℂ}
    (hp : p ∈ Φ.coxHomogeneousSubmodule ℂ α) (k : ℕ) :
    p ^ k ∈ Φ.coxHomogeneousSubmodule ℂ (k • α) := by
  induction k with
  | zero =>
    rw [pow_zero, zero_nsmul]
    simpa only [map_zero, ← MvPolynomial.one_def] using Φ.monomial_mem_coxHomogeneousSubmodule ℂ 0 1
  | succ k ih => rw [pow_succ, succ_nsmul]; exact SetLike.mul_mem_graded ih hp

private theorem X_toricSurface021_mem (j : Fin 3) :
    MvPolynomial.X (toricSurface021RayEquiv j) ∈ toricSurface021Fan.coxHomogeneousSubmodule ℂ
      (toricSurface021Fan.coxRayWeight (toricSurface021RayEquiv j)) := by
  rw [Fan.coxRayWeight_apply]
  exact toricSurface021Fan.X_mem_coxHomogeneousSubmodule ℂ (toricSurface021RayEquiv j)

private theorem tor2_monomial_mem (a b c : ℕ) :
    (MvPolynomial.X (toricSurface021RayEquiv 0) ^ a *
        MvPolynomial.X (toricSurface021RayEquiv 1) ^ b *
        MvPolynomial.X (toricSurface021RayEquiv 2) ^ c : toricSurface021Fan.CoxRing ℂ) ∈
      toricSurface021Fan.coxHomogeneousSubmodule ℂ
        (toricSurface021ClassGroupEquiv.symm
          ((a : ℤ) + (b : ℤ) + (c : ℤ), 2 * (b : ZMod 3) + (c : ZMod 3))) := by
  have hprod := SetLike.mul_mem_graded
    (SetLike.mul_mem_graded (pow_mem_coxHomogeneous (X_toricSurface021_mem 0) a)
      (pow_mem_coxHomogeneous (X_toricSurface021_mem 1) b))
    (pow_mem_coxHomogeneous (X_toricSurface021_mem 2) c)
  have hdeg : a • toricSurface021Fan.coxRayWeight (toricSurface021RayEquiv 0) +
      b • toricSurface021Fan.coxRayWeight (toricSurface021RayEquiv 1) +
      c • toricSurface021Fan.coxRayWeight (toricSurface021RayEquiv 2) =
      toricSurface021ClassGroupEquiv.symm
        ((a : ℤ) + (b : ℤ) + (c : ℤ), 2 * (b : ZMod 3) + (c : ZMod 3)) := by
    apply toricSurface021ClassGroupEquiv.injective
    rw [map_add, map_add, map_nsmul, map_nsmul, map_nsmul, AddEquiv.apply_symm_apply,
      toricSurface021ClassGroupEquiv_coxRayWeight_zero,
      toricSurface021ClassGroupEquiv_coxRayWeight_one,
      toricSurface021ClassGroupEquiv_coxRayWeight_two]
    ext <;> simp [nsmul_eq_mul, mul_comm]
  exact hdeg ▸ hprod

private theorem tor2_mem_of_eq {f : toricSurface021Fan.CoxRing ℂ} (a b c : ℕ)
    {d₁ : ℤ} {d₂ : ZMod 3}
    (hf : f = MvPolynomial.X (toricSurface021RayEquiv 0) ^ a *
      MvPolynomial.X (toricSurface021RayEquiv 1) ^ b *
      MvPolynomial.X (toricSurface021RayEquiv 2) ^ c)
    (hd₁ : (a : ℤ) + (b : ℤ) + (c : ℤ) = d₁)
    (hd₂ : 2 * (b : ZMod 3) + (c : ZMod 3) = d₂) :
    f ∈ toricSurface021Fan.coxHomogeneousSubmodule ℂ
      (toricSurface021ClassGroupEquiv.symm (d₁, d₂)) := by
  rw [hf, ← hd₁, ← hd₂]; exact tor2_monomial_mem a b c

/-- The Fermat Cox polynomial `z₁^m + z₂^m + z₃^m` on `ℙ_{Δ(0,2,1)}`. -/
noncomputable def tor2FermatPoly (m : ℕ) : toricSurface021Fan.CoxRing ℂ :=
  MvPolynomial.X (toricSurface021RayEquiv 0) ^ m +
    MvPolynomial.X (toricSurface021RayEquiv 1) ^ m +
    MvPolynomial.X (toricSurface021RayEquiv 2) ^ m
theorem tor2FermatPoly_def (m : ℕ) : tor2FermatPoly m =
    MvPolynomial.X (toricSurface021RayEquiv 0) ^ m +
      MvPolynomial.X (toricSurface021RayEquiv 1) ^ m +
      MvPolynomial.X (toricSurface021RayEquiv 2) ^ m := by rfl

/-- When `3 ∣ m`, `tor2FermatPoly m` is homogeneous of class-group degree `(m, 0)`. -/
theorem tor2FermatPoly_mem_coxHomogeneousSubmodule {m : ℕ} (hm3 : 3 ∣ m) :
    tor2FermatPoly m ∈ toricSurface021Fan.coxHomogeneousSubmodule ℂ
      (toricSurface021ClassGroupEquiv.symm (m, 0)) := by
  have hm0 : (m : ZMod 3) = 0 := (ZMod.natCast_eq_zero_iff m 3).2 hm3
  rw [tor2FermatPoly_def]
  exact Submodule.add_mem _
    (Submodule.add_mem _ (tor2_mem_of_eq m 0 0 (by ring) (by omega) (by simp))
      (tor2_mem_of_eq 0 m 0 (by ring) (by omega) (by simp [hm0])))
    (tor2_mem_of_eq 0 0 m (by ring) (by omega) (by simp [hm0]))

/-- For `0 < m`, `tor2FermatPoly m` is non-constant. -/
theorem tor2FermatPoly_notMem_range_C {m : ℕ} (hm_pos : 0 < m) :
    tor2FermatPoly m ∉ Set.range (MvPolynomial.C : ℂ → toricSurface021Fan.CoxRing ℂ) := by
  rintro ⟨c, hc⟩
  have h0 := congrArg (MvPolynomial.eval (0 : toricSurface021Fan.Ray → ℂ)) hc
  have h1 := congrArg (MvPolynomial.eval (fun ρ ↦
    if ρ = toricSurface021RayEquiv 0 then (1 : ℂ) else 0)) hc
  have h10 : toricSurface021RayEquiv 1 ≠ toricSurface021RayEquiv 0 :=
    toricSurface021RayEquiv.injective.ne (by decide)
  have h20 : toricSurface021RayEquiv 2 ≠ toricSurface021RayEquiv 0 :=
    toricSurface021RayEquiv.injective.ne (by decide)
  simp only [tor2FermatPoly_def, MvPolynomial.eval_C, map_add, map_pow, MvPolynomial.eval_X,
    Pi.zero_apply, zero_pow hm_pos.ne', add_zero, ↓reduceIte, h10, h20, one_pow] at h0 h1
  exact zero_ne_one (h0.symm.trans h1)

private theorem pderiv_tor2FermatPoly (m : ℕ) (j : Fin 3) :
    MvPolynomial.pderiv (toricSurface021RayEquiv j) (tor2FermatPoly m) =
      (m : ℂ) • MvPolynomial.X (toricSurface021RayEquiv j) ^ (m - 1) := by
  rw [tor2FermatPoly_def, map_add, map_add, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_pow,
    MvPolynomial.pderiv_pow, Algebra.smul_def, MvPolynomial.algebraMap_eq]
  have h10 : toricSurface021RayEquiv 1 ≠ toricSurface021RayEquiv 0 :=
    toricSurface021RayEquiv.injective.ne (by decide)
  have h20 : toricSurface021RayEquiv 2 ≠ toricSurface021RayEquiv 0 :=
    toricSurface021RayEquiv.injective.ne (by decide)
  have h21 : toricSurface021RayEquiv 2 ≠ toricSurface021RayEquiv 1 :=
    toricSurface021RayEquiv.injective.ne (by decide)
  rcases fin3_or j with rfl | rfl | rfl
  · simp [MvPolynomial.pderiv_X_of_ne h10, MvPolynomial.pderiv_X_of_ne h20]
  · simp [MvPolynomial.pderiv_X_of_ne h10.symm, MvPolynomial.pderiv_X_of_ne h21]
  · simp [MvPolynomial.pderiv_X_of_ne h20.symm, MvPolynomial.pderiv_X_of_ne h21.symm]

/-- For `0 < m`, `tor2FermatPoly m` defines a strongly quasi-smooth hypersurface on
`ℙ_{Δ(0,2,1)}`. -/
theorem isStronglyQuasiSmoothHypersurface_tor2FermatPoly {m : ℕ} (hm_pos : 0 < m) :
    IsStronglyQuasiSmoothHypersurface toricSurface021Fan (tor2FermatPoly m) := by
  rw [isStronglyQuasiSmoothHypersurface_def]; intro z hz0 _ hp
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hm_pos.ne'
  by_cases hm1 : m = 1
  · have hp0 := hp (toricSurface021RayEquiv 0)
    rw [pderiv_tor2FermatPoly, hm1] at hp0; simp at hp0
  · apply hz0; ext ρ
    obtain ⟨j, rfl⟩ := toricSurface021RayEquiv.surjective ρ
    have hpj := hp (toricSurface021RayEquiv j)
    rw [pderiv_tor2FermatPoly, Algebra.smul_def, map_mul, MvPolynomial.algebraMap_eq,
      MvPolynomial.eval_C, map_pow, MvPolynomial.eval_X] at hpj
    exact eq_zero_of_pow_eq_zero ((mul_eq_zero.1 hpj).resolve_left hm_ne)

/-- For `0 < m`, `tor2FermatPoly m` defines a quasi-smooth hypersurface on `ℙ_{Δ(0,2,1)}`. -/
theorem isQuasiSmoothHypersurface_tor2FermatPoly {m : ℕ} (hm_pos : 0 < m) :
    IsQuasiSmoothHypersurface toricSurface021Fan (tor2FermatPoly m) :=
  (isQuasiSmoothHypersurface_toricSurface021_iff _).2
    (isStronglyQuasiSmoothHypersurface_tor2FermatPoly hm_pos)

/-- Quasi-homogeneous vector field
`X = z₂^m ∂_{z₁} + z₁ (z₃^{m-1} - z₁^{m-2} z₂) ∂_{z₂} - z₁ z₂^{m-1} ∂_{z₃}` of degree `(m - 1, 0)`
on `ℙ_{Δ(0,2,1)}` for `0 < m` and `3 ∣ m`. -/
noncomputable def tor2VectorField (m : ℕ) (hm_pos : 0 < m) (hm3 : 3 ∣ m) :
    QuasiHomogeneousVectorField toricSurface021Fan
      (toricSurface021ClassGroupEquiv.symm ((m : ℤ) - 1, 0)) where
  coeff ρ := match toricSurface021RayEquiv.symm ρ with
    | 0 => MvPolynomial.X (toricSurface021RayEquiv 1) ^ m
    | 1 => MvPolynomial.X (toricSurface021RayEquiv 0) *
        (MvPolynomial.X (toricSurface021RayEquiv 2) ^ (m - 1) -
          MvPolynomial.X (toricSurface021RayEquiv 0) ^ (m - 2) *
            MvPolynomial.X (toricSurface021RayEquiv 1))
    | 2 => -(MvPolynomial.X (toricSurface021RayEquiv 0) *
        MvPolynomial.X (toricSurface021RayEquiv 1) ^ (m - 1))
  homogeneous ρ := by
    have hm_ge3 : 3 ≤ m := Nat.le_of_dvd hm_pos hm3
    have hm0 : (m : ZMod 3) = 0 := (ZMod.natCast_eq_zero_iff m 3).2 hm3
    have hw (j : Fin 3) : toricSurface021ClassGroupEquiv.symm ((m : ℤ) - 1, 0) +
        toricSurface021Fan.coxRayWeight (toricSurface021RayEquiv j) =
        toricSurface021ClassGroupEquiv.symm
          ((m : ℤ), match j with | 0 => 0 | 1 => 2 | 2 => 1) := by
      apply toricSurface021ClassGroupEquiv.injective
      rw [map_add, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply,
        toricSurface021_coxRayWeight_eq]
      rcases fin3_or j with rfl | rfl | rfl <;> exact Prod.ext (by dsimp; omega) (by simp)
    obtain ⟨j, rfl⟩ := toricSurface021RayEquiv.surjective ρ
    simp only [Equiv.symm_apply_apply]; rw [hw j]
    rcases fin3_or j with rfl | rfl | rfl
    · exact tor2_mem_of_eq 0 m 0 (by ring) (by omega) (by simp [hm0])
    · rw [mul_sub]; exact Submodule.sub_mem _
        (tor2_mem_of_eq 1 0 (m - 1) (by ring) (by omega)
          (by rw [Nat.cast_sub (by omega : 1 ≤ m), hm0]; decide))
        (tor2_mem_of_eq (1 + (m - 2)) 1 0 (by rw [pow_add]; ring) (by omega) (by decide))
    · exact Submodule.neg_mem _ (tor2_mem_of_eq 1 (m - 1) 0 (by ring) (by omega)
        (by rw [Nat.cast_sub (by omega : 1 ≤ m), hm0]; decide))

@[simp] theorem tor2VectorField_coeff_zero (m : ℕ) (hm_pos : 0 < m) (hm3 : 3 ∣ m) :
    (tor2VectorField m hm_pos hm3).coeff (toricSurface021RayEquiv 0) =
      MvPolynomial.X (toricSurface021RayEquiv 1) ^ m := by simp [tor2VectorField]
@[simp] theorem tor2VectorField_coeff_one (m : ℕ) (hm_pos : 0 < m) (hm3 : 3 ∣ m) :
    (tor2VectorField m hm_pos hm3).coeff (toricSurface021RayEquiv 1) =
      MvPolynomial.X (toricSurface021RayEquiv 0) *
        (MvPolynomial.X (toricSurface021RayEquiv 2) ^ (m - 1) -
          MvPolynomial.X (toricSurface021RayEquiv 0) ^ (m - 2) *
            MvPolynomial.X (toricSurface021RayEquiv 1)) := by simp [tor2VectorField]
@[simp] theorem tor2VectorField_coeff_two (m : ℕ) (hm_pos : 0 < m) (hm3 : 3 ∣ m) :
    (tor2VectorField m hm_pos hm3).coeff (toricSurface021RayEquiv 2) =
      -(MvPolynomial.X (toricSurface021RayEquiv 0) *
        MvPolynomial.X (toricSurface021RayEquiv 1) ^ (m - 1)) := by simp [tor2VectorField]

/-- **Explicit Normal Form 1 for `tor2VectorField`**: with `P₁₂ = -m⁻¹ z₂`, `P₁₃ = 0`, and
`P₂₃ = -m⁻¹ z₁`, `tor2VectorField` decomposes into Koszul Hamiltonian derivations. -/
theorem tor2_normal_form_one (m : ℕ) (hm_pos : 0 < m) (hm3 : 3 ∣ m) :
    let ρ₀ := toricSurface021RayEquiv 0
    let ρ₁ := toricSurface021RayEquiv 1
    let ρ₂ := toricSurface021RayEquiv 2
    let P₁₂ : toricSurface021Fan.CoxRing ℂ := -((m : ℂ)⁻¹ • MvPolynomial.X ρ₁)
    let P₁₃ : toricSurface021Fan.CoxRing ℂ := 0
    let P₂₃ : toricSurface021Fan.CoxRing ℂ := -((m : ℂ)⁻¹ • MvPolynomial.X ρ₀)
    (tor2VectorField m hm_pos hm3).toDerivation =
      P₁₂ • koszulHamiltonianDerivation (tor2FermatPoly m) ρ₀ ρ₁ +
        P₁₃ • koszulHamiltonianDerivation (tor2FermatPoly m) ρ₀ ρ₂ +
        P₂₃ • koszulHamiltonianDerivation (tor2FermatPoly m) ρ₁ ρ₂ ∧
    P₁₂ ∈ toricSurface021Fan.coxHomogeneousSubmodule ℂ
      (toricSurface021ClassGroupEquiv.symm (1, 2)) ∧
    P₂₃ ∈ toricSurface021Fan.coxHomogeneousSubmodule ℂ
      (toricSurface021ClassGroupEquiv.symm (1, 0)) ∧
    ((1 : ℤ), (2 : ZMod 3)) =
      ((m : ℤ) - 1, (0 : ZMod 3)) + (1, 0) + (1, 2) - ((m : ℤ), (0 : ZMod 3)) ∧
    ((1 : ℤ), (0 : ZMod 3)) =
      ((m : ℤ) - 1, (0 : ZMod 3)) + (1, 2) + (1, 1) - ((m : ℤ), (0 : ZMod 3)) := by
  classical
  intro ρ₀ ρ₁ ρ₂ P₁₂ P₁₃ P₂₃
  have hm_ge3 : 3 ≤ m := Nat.le_of_dvd hm_pos hm3
  have hcancel : (MvPolynomial.C (m : ℂ)⁻¹ * MvPolynomial.C (m : ℂ) :
      toricSurface021Fan.CoxRing ℂ) = 1 := by
    rw [← MvPolynomial.C_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 hm_pos.ne'), MvPolynomial.C_1]
  refine ⟨MvPolynomial.derivation_ext fun r ↦ ?_, ?_, ?_,
    Prod.ext (by simp) (by simp [sub_zero]),
    Prod.ext (by simp) (by dsimp; rw [sub_zero]; decide)⟩
  · obtain ⟨j, rfl⟩ := toricSurface021RayEquiv.surjective r
    rw [QuasiHomogeneousVectorField.toDerivation_X, add_apply, add_apply, smul_apply, smul_apply,
      smul_apply]
    simp only [P₁₂, P₁₃, P₂₃, smul_eq_mul, zero_mul, add_zero, koszulHamiltonianDerivation_X,
      toricSurface021RayEquiv.injective.eq_iff, ρ₀, ρ₁, ρ₂, pderiv_tor2FermatPoly,
      Algebra.smul_def, MvPolynomial.algebraMap_eq]
    rcases fin3_or j with rfl | rfl | rfl
    · simp only [show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide, ↓reduceIte,
        zero_sub, sub_self, mul_zero, add_zero, tor2VectorField_coeff_zero]
      have hexp : (MvPolynomial.X (toricSurface021RayEquiv 1) : toricSurface021Fan.CoxRing ℂ) ^ m =
          MvPolynomial.X (toricSurface021RayEquiv 1) *
            MvPolynomial.X (toricSurface021RayEquiv 1) ^ (m - 1) := by
        rw [← pow_succ', show m - 1 + 1 = m by omega]
      rw [hexp]; linear_combination -MvPolynomial.X (toricSurface021RayEquiv 1) *
        MvPolynomial.X (toricSurface021RayEquiv 1) ^ (m - 1) * hcancel
    · simp only [show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide, ↓reduceIte,
        sub_zero, zero_sub, tor2VectorField_coeff_one]
      have hexp : (MvPolynomial.X (toricSurface021RayEquiv 0) : toricSurface021Fan.CoxRing ℂ) ^
          (m - 1) = MvPolynomial.X (toricSurface021RayEquiv 0) *
            MvPolynomial.X (toricSurface021RayEquiv 0) ^ (m - 2) := by
        rw [← pow_succ', show m - 2 + 1 = m - 1 by omega]
      rw [hexp]
      linear_combination -MvPolynomial.X (toricSurface021RayEquiv 0) *
        (MvPolynomial.X (toricSurface021RayEquiv 2) ^ (m - 1) -
          MvPolynomial.X (toricSurface021RayEquiv 0) ^ (m - 2) *
            MvPolynomial.X (toricSurface021RayEquiv 1)) * hcancel
    · simp only [show (2 : Fin 3) ≠ 1 by decide, show (2 : Fin 3) ≠ 0 by decide, ↓reduceIte,
        sub_self, mul_zero, zero_add, sub_zero, tor2VectorField_coeff_two]
      linear_combination MvPolynomial.X (toricSurface021RayEquiv 0) *
        MvPolynomial.X (toricSurface021RayEquiv 1) ^ (m - 1) * hcancel
  · rw [toricSurface021ClassGroupEquiv.symm_apply_eq.2
      toricSurface021ClassGroupEquiv_coxRayWeight_one.symm]
    exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (X_toricSurface021_mem 1))
  · rw [toricSurface021ClassGroupEquiv.symm_apply_eq.2
      toricSurface021ClassGroupEquiv_coxRayWeight_zero.symm]
    exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (X_toricSurface021_mem 0))

/-- `tor2VectorField` annihilates `tor2FermatPoly m`, is not in `radialModule ℂ`, and satisfies
the strict Poincaré gap `m = (m - 1) + 1 < (m - 1) + 2`. -/
theorem tor2_invariance_notMem_radialModule_and_gap (m : ℕ) (hm_pos : 0 < m) (hm3 : 3 ∣ m) :
    (tor2VectorField m hm_pos hm3).toDerivation (tor2FermatPoly m) = 0 ∧
    IsFoliationInvariantHypersurface toricSurface021Fan
      (tor2VectorField m hm_pos hm3) (tor2FermatPoly m) ∧
    (tor2VectorField m hm_pos hm3).toDerivation ∉ toricSurface021Fan.radialModule ℂ ∧
    (m : ℤ) = ((m : ℤ) - 1) + 1 ∧ (m : ℤ) < ((m : ℤ) - 1) + 2 := by
  have hnf := (tor2_normal_form_one m hm_pos hm3).1
  have h0 : (tor2VectorField m hm_pos hm3).toDerivation (tor2FermatPoly m) = 0 := by
    rw [hnf, add_apply, add_apply, smul_apply, smul_apply, smul_apply,
      koszulHamiltonianDerivation_self_apply, koszulHamiltonianDerivation_self_apply,
      koszulHamiltonianDerivation_self_apply]; simp
  refine ⟨h0, (isFoliationInvariantHypersurface_def _ _ _).2 ⟨0, by rw [h0, zero_mul]⟩,
    ?_, by omega, by omega⟩
  rw [mem_radialModule_toricSurface021_iff]; rintro ⟨g, hg⟩
  have hX0 := Derivation.congr_fun hg (MvPolynomial.X (toricSurface021RayEquiv 0))
  rw [QuasiHomogeneousVectorField.toDerivation_X, tor2VectorField_coeff_zero,
    smul_apply, Fan.radialDerivation_X, one_smul, smul_eq_mul] at hX0
  have hev := congrArg (MvPolynomial.eval (fun ρ ↦
    if ρ = toricSurface021RayEquiv 1 then (1 : ℂ) else 0)) hX0
  simp [show toricSurface021RayEquiv 0 ≠ toricSurface021RayEquiv 1 from
    toricSurface021RayEquiv.injective.ne (by decide)] at hev

/-- Cox coordinate vector `(x₁, x₂, x₃)` on `toricSurface021Fan.Ray → ℂ`. -/
noncomputable def tor2Coord (x₁ x₂ x₃ : ℂ) : toricSurface021Fan.Ray → ℂ :=
  ![x₁, x₂, x₃] ∘ toricSurface021RayEquiv.symm
theorem tor2Coord_def (x₁ x₂ x₃ : ℂ) :
    tor2Coord x₁ x₂ x₃ = ![x₁, x₂, x₃] ∘ toricSurface021RayEquiv.symm := by rfl
@[simp] theorem tor2Coord_zero (x₁ x₂ x₃ : ℂ) :
    tor2Coord x₁ x₂ x₃ (toricSurface021RayEquiv 0) = x₁ := by simp [tor2Coord_def]
@[simp] theorem tor2Coord_one (x₁ x₂ x₃ : ℂ) :
    tor2Coord x₁ x₂ x₃ (toricSurface021RayEquiv 1) = x₂ := by simp [tor2Coord_def]
@[simp] theorem tor2Coord_two (x₁ x₂ x₃ : ℂ) :
    tor2Coord x₁ x₂ x₃ (toricSurface021RayEquiv 2) = x₃ := by simp [tor2Coord_def]

/-- Whenever `(x₁, x₂, x₃) ≠ (0, 0, 0)`, `tor2Coord x₁ x₂ x₃` lies in `coxRegularOpen ℂ`. -/
theorem tor2Coord_mem_coxRegularOpen {x₁ x₂ x₃ : ℂ} (hne : (x₁, x₂, x₃) ≠ (0, 0, 0)) :
    tor2Coord x₁ x₂ x₃ ∈ toricSurface021Fan.coxRegularOpen ℂ := by
  rw [Fan.mem_coxRegularOpen_iff, coxIrrelevantLocus_toricSurface021Fan, Set.mem_singleton_iff]
  intro h0; apply hne
  have h1 := congrFun h0 (toricSurface021RayEquiv 0)
  have h2 := congrFun h0 (toricSurface021RayEquiv 1)
  have h3 := congrFun h0 (toricSurface021RayEquiv 2)
  simp only [tor2Coord_zero, tor2Coord_one, tor2Coord_two, Pi.zero_apply] at h1 h2 h3
  simp [h1, h2, h3]

/-- Homogeneous Cox quotient point `[x₁ : x₂ : x₃] ∈ toricSurface021Fan.CoxQuotient ℂ`. -/
noncomputable def tor2Point (x₁ x₂ x₃ : ℂ) (hne : (x₁, x₂, x₃) ≠ (0, 0, 0)) :
    toricSurface021Fan.CoxQuotient ℂ :=
  Quotient.mk'' ⟨tor2Coord x₁ x₂ x₃, tor2Coord_mem_coxRegularOpen hne⟩
theorem tor2Point_def (x₁ x₂ x₃ : ℂ) (hne : (x₁, x₂, x₃) ≠ (0, 0, 0)) :
    tor2Point x₁ x₂ x₃ hne =
      Quotient.mk'' ⟨tor2Coord x₁ x₂ x₃, tor2Coord_mem_coxRegularOpen hne⟩ := by rfl

private noncomputable def tor2ScalarCoxGroup (t : ℂˣ) : toricSurface021Fan.CoxGroup ℂ :=
  Fan.CoxGroup.ofAddMonoidHom ((zmultiplesHom (Additive ℂˣ) (Additive.ofMul t)).comp
    { toFun := fun β ↦ (toricSurface021ClassGroupEquiv β).1, map_zero' := by simp,
      map_add' := fun _ _ ↦ by simp })

private theorem tor2ScalarCoxGroup_smul (t : ℂˣ) (z : toricSurface021Fan.Ray → ℂ)
    (ρ : toricSurface021Fan.Ray) : (tor2ScalarCoxGroup t • z) ρ = (t : ℂ) * z ρ := by
  obtain ⟨j, rfl⟩ := toricSurface021RayEquiv.surjective ρ; rw [Fan.smul_coxGroup_apply]
  simp only [tor2ScalarCoxGroup, Fan.CoxGroup.evalClass_ofAddMonoidHom, AddMonoidHom.comp_apply,
    AddMonoidHom.coe_mk, ZeroHom.coe_mk, toricSurface021_coxRayWeight_eq, zmultiplesHom_apply,
    one_zsmul, toMul_ofMul]

private theorem mk_eq_tor2Point_of_scale (z : toricSurface021Fan.coxRegularOpen ℂ)
    {x₁ x₂ x₃ : ℂ} (hne : (x₁, x₂, x₃) ≠ (0, 0, 0)) (t : ℂˣ)
    (h0 : z.1 (toricSurface021RayEquiv 0) = (t : ℂ) * x₁)
    (h1 : z.1 (toricSurface021RayEquiv 1) = (t : ℂ) * x₂)
    (h2 : z.1 (toricSurface021RayEquiv 2) = (t : ℂ) * x₃) :
    (Quotient.mk'' z : toricSurface021Fan.CoxQuotient ℂ) = tor2Point x₁ x₂ x₃ hne := by
  rw [tor2Point_def, Quotient.eq'']
  refine ⟨tor2ScalarCoxGroup t, Subtype.ext <| funext fun ρ ↦ ?_⟩
  obtain ⟨j, rfl⟩ := toricSurface021RayEquiv.surjective ρ
  change (tor2ScalarCoxGroup t • tor2Coord x₁ x₂ x₃) (toricSurface021RayEquiv j) =
    z.1 (toricSurface021RayEquiv j)
  rw [tor2ScalarCoxGroup_smul]
  rcases fin3_or j with rfl | rfl | rfl <;> [ (rw [h0]; simp); (rw [h1]; simp); (rw [h2]; simp) ]

/-- **Exact Singular Locus of `tor2VectorField`**: `Sing(ℱ)` consists of `[1 : 0 : 0]`,
`[0 : 0 : 1]`, and `[1 : a : -a⁻¹]` (`a ∈ ℂˣ`) with `a^{2m} + a^m - (-1)^{m - 1} = 0`. -/
theorem mem_toricFoliationSingularLocus_tor2_iff (m : ℕ) (hm_pos : 0 < m) (hm3 : 3 ∣ m)
    (q : toricSurface021Fan.CoxQuotient ℂ) :
    q ∈ toricFoliationSingularLocus toricSurface021Fan (tor2VectorField m hm_pos hm3) ↔
      q = tor2Point 1 0 0 (by simp) ∨
      q = tor2Point 0 0 1 (by simp) ∨
      ∃ a : ℂˣ, q = tor2Point 1 (a : ℂ) (-(a⁻¹ : ℂˣ) : ℂ) (by simp) ∧
        (a : ℂ) ^ (2 * m) + (a : ℂ) ^ m - (-1 : ℂ) ^ (m - 1) = 0 := by
  have hm_ge3 : 3 ≤ m := Nat.le_of_dvd hm_pos hm3
  rw [mem_toricFoliationSingularLocus_iff]; constructor
  · rintro ⟨z, R, hR, hEval, rfl⟩
    obtain ⟨c, rfl⟩ := mem_lieAlgebraSpan_toricSurface021_iff.1 hR
    have hz_ne : z.1 ≠ 0 := by
      have hz := z.2
      rwa [Fan.mem_coxRegularOpen_iff, coxIrrelevantLocus_toricSurface021Fan,
        Set.mem_singleton_iff] at hz
    have he0 := hEval (toricSurface021RayEquiv 0)
    have he1 := hEval (toricSurface021RayEquiv 1)
    have he2 := hEval (toricSurface021RayEquiv 2)
    rw [smul_apply, Fan.radialDerivation_X, one_smul] at he0 he1 he2
    simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul, MvPolynomial.eval_C,
      MvPolynomial.eval_X, tor2VectorField_coeff_zero, tor2VectorField_coeff_one,
      tor2VectorField_coeff_two, map_pow, map_sub, map_neg] at he0 he1 he2
    let z₁ := z.1 (toricSurface021RayEquiv 0)
    let z₂ := z.1 (toricSurface021RayEquiv 1)
    let z₃ := z.1 (toricSurface021RayEquiv 2)
    change c * z₁ = z₂ ^ m at he0
    change c * z₂ = z₁ * (z₃ ^ (m - 1) - z₁ ^ (m - 2) * z₂) at he1
    change c * z₃ = -(z₁ * z₂ ^ (m - 1)) at he2
    by_cases hz₁ : z₁ = 0
    · have hz₂ : z₂ = 0 := eq_zero_of_pow_eq_zero (by simpa [hz₁] using he0.symm)
      have hz₃ : z₃ ≠ 0 := fun h3 ↦ hz_ne <| funext fun ρ ↦ by
        obtain ⟨j, rfl⟩ := toricSurface021RayEquiv.surjective ρ
        rcases fin3_or j with rfl | rfl | rfl <;> assumption
      exact Or.inr (Or.inl (mk_eq_tor2Point_of_scale z _ (Units.mk0 z₃ hz₃)
        (by rw [mul_zero]; exact hz₁) (by rw [mul_zero]; exact hz₂) (by simp; rfl)))
    · by_cases hz₂ : z₂ = 0
      · have hc0 : c = 0 := by
          rw [hz₂, zero_pow hm_pos.ne'] at he0; exact (mul_eq_zero.1 he0).resolve_right hz₁
        have hz₃ : z₃ = 0 := by
          rw [hc0, hz₂, zero_mul, mul_zero, sub_zero] at he1
          exact eq_zero_of_pow_eq_zero ((mul_eq_zero.1 he1.symm).resolve_left hz₁)
        exact Or.inl (mk_eq_tor2Point_of_scale z _ (Units.mk0 z₁ hz₁)
          (by simp; rfl) (by rw [mul_zero]; exact hz₂) (by rw [mul_zero]; exact hz₃))
      · refine Or.inr (Or.inr ?_)
        let t₁ : ℂˣ := Units.mk0 z₁ hz₁; let t₂ : ℂˣ := Units.mk0 z₂ hz₂; let a : ℂˣ := t₂ * t₁⁻¹
        have ha_ne : (a : ℂ) ≠ 0 := Units.ne_zero a
        have hz₂_eq : z₂ = z₁ * (a : ℂ) := by
          change z₂ = z₁ * (z₂ * z₁⁻¹); rw [mul_comm z₂, ← mul_assoc, mul_inv_cancel₀ hz₁, one_mul]
        have hc_eq : c = z₁ ^ (m - 1) * (a : ℂ) ^ m := by
          have hpow : z₂ ^ m = (z₁ ^ (m - 1) * (a : ℂ) ^ m) * z₁ := by
            rw [hz₂_eq, mul_pow, mul_right_comm, ← pow_succ, show m - 1 + 1 = m by omega]
          exact mul_right_cancel₀ hz₁ (he0.trans hpow)
        have hz₃_eq : z₃ = z₁ * (-(a⁻¹ : ℂˣ) : ℂ) := by
          have hpow : z₂ ^ (m - 1) = z₁ ^ (m - 1) * (a : ℂ) ^ (m - 1) := by rw [hz₂_eq, mul_pow]
          have ha_m : (a : ℂ) ^ m = (a : ℂ) ^ (m - 1) * (a : ℂ) := by
            rw [← pow_succ, show m - 1 + 1 = m by omega]
          rw [hc_eq, ha_m, hpow] at he2
          have hcancel := mul_left_cancel₀ (mul_ne_zero (pow_ne_zero _ hz₁) (pow_ne_zero _ ha_ne))
            (show (z₁ ^ (m - 1) * (a : ℂ) ^ (m - 1)) * ((a : ℂ) * z₃) =
              (z₁ ^ (m - 1) * (a : ℂ) ^ (m - 1)) * (-z₁) by linear_combination he2)
          rw [Units.val_inv_eq_inv_val a]; apply mul_left_cancel₀ ha_ne
          rw [hcancel, ← mul_assoc, mul_comm (a : ℂ) z₁, mul_assoc, mul_neg,
            mul_inv_cancel₀ ha_ne]; ring
        refine ⟨a, mk_eq_tor2Point_of_scale z _ t₁ (by simp [t₁]; rfl)
          (by simpa [t₁] using hz₂_eq) (by simpa [t₁] using hz₃_eq), ?_⟩
        rw [hc_eq, hz₂_eq, hz₃_eq, Units.val_inv_eq_inv_val a, neg_eq_neg_one_mul] at he1
        have hz1a : z₁ ^ (m - 1) * z₁ = z₁ ^ m := by
          rw [← pow_succ, show m - 1 + 1 = m by omega]
        have hz1b : z₁ * z₁ ^ (m - 2) * z₁ = z₁ ^ m := by
          rw [← pow_succ', ← pow_succ, show m - 2 + 1 + 1 = m by omega]
        have hz1c : z₁ ^ (m - 1) * z₁ = z₁ ^ m := hz1a
        have he1' : z₁ ^ m * (a : ℂ) ^ (m + 1) =
            z₁ ^ m * ((-1 : ℂ) ^ (m - 1) * ((a : ℂ)⁻¹) ^ (m - 1) - (a : ℂ)) := by
          rw [mul_pow, mul_pow] at he1
          calc z₁ ^ m * (a : ℂ) ^ (m + 1)
              = z₁ ^ (m - 1) * z₁ * (a : ℂ) ^ m * (a : ℂ) := by
                  rw [hz1a, pow_succ]; ring
            _ = z₁ ^ (m - 1) * (a : ℂ) ^ m * (z₁ * (a : ℂ)) := by ring
            _ = z₁ * (z₁ ^ (m - 1) * ((-1 : ℂ) ^ (m - 1) * ((a : ℂ)⁻¹) ^ (m - 1)) -
                  z₁ ^ (m - 2) * (z₁ * (a : ℂ))) := he1
            _ = (z₁ ^ (m - 1) * z₁) * ((-1 : ℂ) ^ (m - 1) * ((a : ℂ)⁻¹) ^ (m - 1)) -
                  (z₁ * z₁ ^ (m - 2) * z₁) * (a : ℂ) := by ring
            _ = z₁ ^ m * ((-1 : ℂ) ^ (m - 1) * ((a : ℂ)⁻¹) ^ (m - 1) - (a : ℂ)) := by
                  rw [hz1c, hz1b]; ring
        have hmul := congrArg (· * (a : ℂ) ^ (m - 1)) (mul_left_cancel₀ (pow_ne_zero m hz₁) he1')
        change (a : ℂ) ^ (m + 1) * (a : ℂ) ^ (m - 1) =
          ((-1 : ℂ) ^ (m - 1) * ((a : ℂ)⁻¹) ^ (m - 1) - (a : ℂ)) * (a : ℂ) ^ (m - 1) at hmul
        have h2m : (a : ℂ) ^ (m + 1) * (a : ℂ) ^ (m - 1) = (a : ℂ) ^ (2 * m) := by
          rw [← pow_add, show m + 1 + (m - 1) = 2 * m by omega]
        have hm_pow : (a : ℂ) * (a : ℂ) ^ (m - 1) = (a : ℂ) ^ m := by
          rw [← pow_succ', show m - 1 + 1 = m by omega]
        have hinv_pow : ((a : ℂ)⁻¹) ^ (m - 1) * (a : ℂ) ^ (m - 1) = 1 := by
          rw [← mul_pow, inv_mul_cancel₀ ha_ne, one_pow]
        rw [h2m, sub_mul, mul_assoc, hinv_pow, mul_one, hm_pow] at hmul; linear_combination hmul
  · rintro (rfl | rfl | ⟨a, rfl, ha_eq⟩)
    · refine ⟨⟨tor2Coord 1 0 0, tor2Coord_mem_coxRegularOpen (by simp)⟩, 0,
        Submodule.zero_mem _, fun ρ ↦ ?_, rfl⟩
      obtain ⟨j, rfl⟩ := toricSurface021RayEquiv.surjective ρ
      rcases fin3_or j with rfl | rfl | rfl <;>
        [simp [zero_pow hm_pos.ne']; simp [zero_pow (by omega : m - 1 ≠ 0)];
         simp [zero_pow (by omega : m - 1 ≠ 0)]]
    · refine ⟨⟨tor2Coord 0 0 1, tor2Coord_mem_coxRegularOpen (by simp)⟩, 0,
        Submodule.zero_mem _, fun ρ ↦ ?_, rfl⟩
      obtain ⟨j, rfl⟩ := toricSurface021RayEquiv.surjective ρ
      rcases fin3_or j with rfl | rfl | rfl <;> [simp [zero_pow hm_pos.ne']; simp; simp]
    · refine ⟨⟨tor2Coord 1 (a : ℂ) (-(a⁻¹ : ℂˣ) : ℂ), tor2Coord_mem_coxRegularOpen (by simp)⟩,
        (a : ℂ) ^ m • toricSurface021Fan.radialDerivation (fun _ ↦ (1 : ℂ)),
        mem_lieAlgebraSpan_toricSurface021_iff.2 ⟨(a : ℂ) ^ m, rfl⟩, fun ρ ↦ ?_, rfl⟩
      have ha_ne : (a : ℂ) ≠ 0 := Units.ne_zero a
      have ha_inv : ((a⁻¹ : ℂˣ) : ℂ) = (a : ℂ)⁻¹ := Units.val_inv_eq_inv_val a
      obtain ⟨j, rfl⟩ := toricSurface021RayEquiv.surjective ρ
      rcases fin3_or j with rfl | rfl | rfl
      · rw [smul_apply, Fan.radialDerivation_X, one_smul]
        simp [Algebra.smul_def, MvPolynomial.algebraMap_eq]
      · rw [smul_apply, Fan.radialDerivation_X, one_smul]
        simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul, MvPolynomial.eval_C,
          MvPolynomial.eval_X, tor2Coord_zero, tor2Coord_one, tor2Coord_two,
          tor2VectorField_coeff_one, map_sub, map_pow, one_pow, one_mul, ha_inv]
        apply mul_right_cancel₀ (pow_ne_zero (m - 1) ha_ne)
        have h1 : (a : ℂ) ^ m * (a : ℂ) * (a : ℂ) ^ (m - 1) = (a : ℂ) ^ (2 * m) := by
          rw [← pow_succ, ← pow_add, show m + 1 + (m - 1) = 2 * m by omega]
        have h2 : (-(a : ℂ)⁻¹) ^ (m - 1) * (a : ℂ) ^ (m - 1) = (-1 : ℂ) ^ (m - 1) := by
          rw [← mul_pow, neg_mul, inv_mul_cancel₀ ha_ne]
        have h3 : (a : ℂ) * (a : ℂ) ^ (m - 1) = (a : ℂ) ^ m := by
          rw [← pow_succ', show m - 1 + 1 = m by omega]
        rw [h1, sub_mul, h2, h3]; linear_combination ha_eq
      · rw [smul_apply, Fan.radialDerivation_X, one_smul]
        simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul, MvPolynomial.eval_C,
          MvPolynomial.eval_X, tor2Coord_zero, tor2Coord_one, tor2Coord_two,
          tor2VectorField_coeff_two, map_neg, map_pow, one_mul, ha_inv]
        have hpow : (a : ℂ) ^ m = (a : ℂ) ^ (m - 1) * (a : ℂ) := by
          rw [← pow_succ, show m - 1 + 1 = m by omega]
        rw [hpow, mul_neg, mul_assoc, mul_inv_cancel₀ ha_ne, mul_one]

/-- Odd-`m` specialization of `mem_toricFoliationSingularLocus_tor2_iff`: when `Odd m`,
`(-1 : ℂ) ^ (m - 1) = 1`, recovering `a^{2m} + a^m - 1 = 0` on the open torus orbit. -/
theorem mem_toricFoliationSingularLocus_tor2_odd_iff {m : ℕ} (hm_pos : 0 < m) (hm3 : 3 ∣ m)
    (hodd : Odd m) (q : toricSurface021Fan.CoxQuotient ℂ) :
    q ∈ toricFoliationSingularLocus toricSurface021Fan (tor2VectorField m hm_pos hm3) ↔
      q = tor2Point 1 0 0 (by simp) ∨
      q = tor2Point 0 0 1 (by simp) ∨
      ∃ a : ℂˣ, q = tor2Point 1 (a : ℂ) (-(a⁻¹ : ℂˣ) : ℂ) (by simp) ∧
        (a : ℂ) ^ (2 * m) + (a : ℂ) ^ m - 1 = 0 := by
  have heven : Even (m - 1) := by obtain ⟨k, rfl⟩ := hodd; exact ⟨k, by omega⟩
  rw [mem_toricFoliationSingularLocus_tor2_iff, heven.neg_one_pow]

end ToricSurfaceApplications

end Papers.arxiv_1904_12229
